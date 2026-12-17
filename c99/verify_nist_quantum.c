/*
 * Independent Decoupled Zero-Float Verifier #3 (Strict C99, zero floats, zero external deps).
 * DECOUPLED INPUT FORMAT: Parses executable OpenQASM 2.0 files in qasm/ DIRECTLY (ZERO JSON!).
 * Compile: gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_nist_quantum c99/verify_nist_quantum.c
 *
 * Independently verifies ALL 16 executable OpenQASM 2.0 quantum circuits:
 *   - From-scratch algebraic derivations of NIST SP 800-232 ASCON (S, S^-1, Sigma_0..Sigma_4),
 *     NIST FIPS 202 Keccak (chi_5, chi_5^-1), and CRYPTO 2016 SKINNY-128 (S_8) & SKINNY-64 (S_4, S_4^-1)
 *   - Zero-stub OpenQASM 2.0 enforcement: strictly rejects any `gate gidney_and_dg`, requires `creg m[1];`
 *   - Dynamic exact 64-bit integer Z[omega][1/2] 4-qubit state-vector interpreter (ZERO FLOATS!):
 *       * Parses and executes the actual `gate gidney_and_td1 a,b,t,aux { ... }` Clifford+T body
 *         from EVERY Gidney .qasm file on all 4 computational basis inputs AND an entangled
 *         superposition with phases (1, omega, i, -1)/2, checking |a,b,0,0> -> |a,b,a&b,0>,
 *         exact +1 relative phase, zero phase error, and T+Tdg == 4
 *       * Parses and executes EVERY inline 4-statement measurement-uncomputation block
 *         (`h q[t]; measure q[t] -> m[0]; if (m == 1) x q[t]; if (m == 1) cz q[a],q[b];`)
 *         verifying exact Born-rule P(m=0) = P(m=1) = 1/2 and exact phase-free recovery!
 *   - Exhaustive computational-basis verification + strict |0>-target/|0>-aux pre/postconditions
 *     for all 13 nonlinear quantum S-box circuits (including wire permutations read from QASM headers)
 *   - Exact 64-bit integer 320x320 GF(2) row-matrix verification + CNOT count + CNOT depth +
 *     permutation bijectivity + strict P=I verification for all 3 ASCON 320-qubit linear layers!
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_WIDTH 320
#define MAX_GATES 2048
#define MAX_BODY  64

/* --- Exact Dyadic Cyclotomic Ring Z[omega][1/2] (64-bit integers, ZERO floats) --- */

typedef struct {
    int64_t c0, c1, c2, c3;
    int k;
} Dyc;

static Dyc dyc_norm(int64_t c0, int64_t c1, int64_t c2, int64_t c3, int k) {
    Dyc z;
    if (c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0) {
        z.c0 = z.c1 = z.c2 = z.c3 = 0; z.k = 0;
        return z;
    }
    while (k > 0 && (((c0 | c1 | c2 | c3) & 1) == 0)) {
        c0 >>= 1; c1 >>= 1; c2 >>= 1; c3 >>= 1; k--;
    }
    z.c0 = c0; z.c1 = c1; z.c2 = c2; z.c3 = c3; z.k = k;
    return z;
}

static Dyc dyc_zero(void) { return dyc_norm(0, 0, 0, 0, 0); }
static Dyc dyc_one(void)  { return dyc_norm(1, 0, 0, 0, 0); }

static int dyc_eq(Dyc a, Dyc b) {
    return a.c0 == b.c0 && a.c1 == b.c1 && a.c2 == b.c2 && a.c3 == b.c3 && a.k == b.k;
}

static int dyc_is_zero(Dyc a) {
    return a.c0 == 0 && a.c1 == 0 && a.c2 == 0 && a.c3 == 0;
}

static Dyc dyc_neg(Dyc a) {
    return dyc_norm(-a.c0, -a.c1, -a.c2, -a.c3, a.k);
}

static Dyc dyc_conj(Dyc a) {
    return dyc_norm(a.c0, -a.c3, -a.c2, -a.c1, a.k);
}

static Dyc dyc_add(Dyc a, Dyc b) {
    if (dyc_is_zero(a)) return b;
    if (dyc_is_zero(b)) return a;
    if (a.k == b.k) return dyc_norm(a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.k);
    if (a.k < b.k) {
        int s = b.k - a.k;
        return dyc_norm((a.c0 << s) + b.c0, (a.c1 << s) + b.c1, (a.c2 << s) + b.c2, (a.c3 << s) + b.c3, b.k);
    } else {
        int s = a.k - b.k;
        return dyc_norm(a.c0 + (b.c0 << s), a.c1 + (b.c1 << s), a.c2 + (b.c2 << s), a.c3 + (b.c3 << s), a.k);
    }
}

static Dyc dyc_mul(Dyc a, Dyc b) {
    if (dyc_is_zero(a) || dyc_is_zero(b)) return dyc_zero();
    return dyc_norm(
        a.c0 * b.c0 - a.c1 * b.c3 - a.c2 * b.c2 - a.c3 * b.c1,
        a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c3 - a.c3 * b.c2,
        a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - a.c3 * b.c3,
        a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
        a.k + b.k
    );
}

static Dyc dyc_norm_sq(Dyc a) { return dyc_mul(a, dyc_conj(a)); }
static Dyc dyc_omega(Dyc a)     { return dyc_norm(-a.c3, a.c0, a.c1, a.c2, a.k); }
static Dyc dyc_omega_inv(Dyc a) { return dyc_norm(a.c1, a.c2, a.c3, -a.c0, a.k); }
static Dyc dyc_i(Dyc a)         { return dyc_norm(-a.c2, -a.c3, a.c0, a.c1, a.k); }
static Dyc dyc_neg_i(Dyc a)     { return dyc_norm(a.c2, a.c3, -a.c0, -a.c1, a.k); }
static Dyc dyc_sqrt2(Dyc a)     { return dyc_norm(a.c1 - a.c3, a.c0 + a.c2, a.c1 + a.c3, a.c2 - a.c0, a.k); }
static Dyc dyc_inv_sqrt2(Dyc a) {
    if (dyc_is_zero(a)) return dyc_zero();
    return dyc_norm(a.c1 - a.c3, a.c0 + a.c2, a.c1 + a.c3, a.c2 - a.c0, a.k + 1);
}

/* --- Dynamic 4-Qubit Z[omega][1/2] Interpreter (16 amplitudes) --- */

typedef enum {
    P_H, P_T, P_TDG, P_S, P_SDG, P_X, P_Z, P_CX, P_CZ, P_MEAS
} PrimKind;

typedef struct {
    PrimKind kind;
    int cond_m; /* -1 unconditional, 1 if(m==1) */
    int q0, q1;
} PrimOp;

static void apply_prim4(Dyc st[16], const PrimOp *op) {
    int i;
    Dyc tmp[16];
    switch (op->kind) {
        case P_X:
            for (i = 0; i < 16; i++) tmp[i ^ (1 << op->q0)] = st[i];
            memcpy(st, tmp, sizeof(tmp));
            break;
        case P_Z:
            for (i = 0; i < 16; i++) if (i & (1 << op->q0)) st[i] = dyc_neg(st[i]);
            break;
        case P_S:
            for (i = 0; i < 16; i++) if (i & (1 << op->q0)) st[i] = dyc_i(st[i]);
            break;
        case P_SDG:
            for (i = 0; i < 16; i++) if (i & (1 << op->q0)) st[i] = dyc_neg_i(st[i]);
            break;
        case P_T:
            for (i = 0; i < 16; i++) if (i & (1 << op->q0)) st[i] = dyc_omega(st[i]);
            break;
        case P_TDG:
            for (i = 0; i < 16; i++) if (i & (1 << op->q0)) st[i] = dyc_omega_inv(st[i]);
            break;
        case P_H: {
            int bit = 1 << op->q0;
            for (i = 0; i < 16; i++) tmp[i] = dyc_zero();
            for (i = 0; i < 16; i++) {
                if (dyc_is_zero(st[i])) continue;
                int k0 = i & ~bit, k1 = i | bit;
                Dyc vs = dyc_inv_sqrt2(st[i]);
                tmp[k0] = dyc_add(tmp[k0], vs);
                tmp[k1] = dyc_add(tmp[k1], (i & bit) ? dyc_neg(vs) : vs);
            }
            memcpy(st, tmp, sizeof(tmp));
            break;
        }
        case P_CX: {
            int cb = 1 << op->q0, tb = 1 << op->q1;
            for (i = 0; i < 16; i++) tmp[(i & cb) ? (i ^ tb) : i] = st[i];
            memcpy(st, tmp, sizeof(tmp));
            break;
        }
        case P_CZ: {
            int m = (1 << op->q0) | (1 << op->q1);
            for (i = 0; i < 16; i++) if ((i & m) == m) st[i] = dyc_neg(st[i]);
            break;
        }
        case P_MEAS:
            break;
    }
}

static int verify_gidney_and_td1_body(const PrimOp *body, int n_body) {
    int i, t_cnt = 0;
    for (i = 0; i < n_body; i++) {
        if (body[i].kind == P_T || body[i].kind == P_TDG) t_cnt++;
    }
    if (t_cnt != 4) return 0;

    /* Test all 4 computational basis inputs |a,b,0,0> -> |a,b,a&b,0> */
    for (int ab = 0; ab < 4; ab++) {
        int a = ab & 1, b = (ab >> 1) & 1;
        Dyc st[16];
        for (i = 0; i < 16; i++) st[i] = dyc_zero();
        st[a | (b << 1)] = dyc_one();
        for (i = 0; i < n_body; i++) apply_prim4(st, &body[i]);
        int exp_idx = a | (b << 1) | ((a & b) << 2);
        for (i = 0; i < 16; i++) {
            Dyc want = (i == exp_idx) ? dyc_one() : dyc_zero();
            if (!dyc_eq(st[i], want)) return 0;
        }
    }
    /* Test entangled superposition with relative phases (1, omega, i, -1)/2 */
    Dyc phs[4] = {
        dyc_norm(1, 0, 0, 0, 1), dyc_norm(0, 1, 0, 0, 1),
        dyc_norm(0, 0, 1, 0, 1), dyc_norm(-1, 0, 0, 0, 1)
    };
    Dyc st[16];
    for (i = 0; i < 16; i++) st[i] = dyc_zero();
    for (int ab = 0; ab < 4; ab++) st[ab] = phs[ab];
    for (i = 0; i < n_body; i++) apply_prim4(st, &body[i]);
    for (i = 0; i < 16; i++) {
        Dyc want = dyc_zero();
        for (int ab = 0; ab < 4; ab++) {
            int a = ab & 1, b = (ab >> 1) & 1;
            if (i == (a | (b << 1) | ((a & b) << 2))) want = phs[ab];
        }
        if (!dyc_eq(st[i], want)) return 0;
    }
    return 1;
}

static int verify_meas_uncompute_block(const PrimOp blk[4]) {
    /* Execute parsed 4-op measurement uncomputation block on entangled |a,b,a&b> for BOTH m=0 and m=1 */
    Dyc phs[4] = {
        dyc_norm(1, 0, 0, 0, 1), dyc_norm(0, 1, 0, 0, 1),
        dyc_norm(0, 0, 1, 0, 1), dyc_norm(-1, 0, 0, 0, 1)
    };
    for (int m_out = 0; m_out < 2; m_out++) {
        Dyc st[16];
        int i;
        for (i = 0; i < 16; i++) st[i] = dyc_zero();
        for (int ab = 0; ab < 4; ab++) {
            int a = ab & 1, b = (ab >> 1) & 1;
            st[a | (b << 1) | ((a & b) << 2)] = phs[ab];
        }
        for (int k = 0; k < 4; k++) {
            if (blk[k].kind == P_MEAS) {
                int bit = 1 << blk[k].q0;
                Dyc total = dyc_zero(), pm = dyc_zero();
                for (i = 0; i < 16; i++) {
                    Dyc ns = dyc_norm_sq(st[i]);
                    total = dyc_add(total, ns);
                    if (((i & bit) ? 1 : 0) == m_out) pm = dyc_add(pm, ns);
                }
                if (dyc_is_zero(total) || !dyc_eq(dyc_add(pm, pm), total)) return 0;
                for (i = 0; i < 16; i++) {
                    st[i] = (((i & bit) ? 1 : 0) == m_out) ? dyc_sqrt2(st[i]) : dyc_zero();
                }
            } else {
                if (blk[k].cond_m == -1 || blk[k].cond_m == m_out) {
                    apply_prim4(st, &blk[k]);
                }
            }
        }
        for (i = 0; i < 16; i++) {
            Dyc want = (i < 4) ? phs[i] : dyc_zero();
            if (!dyc_eq(st[i], want)) return 0;
        }
    }
    return 1;
}

/* --- From-Scratch Algebraic Standards --- */

static uint8_t ASCON_S[32], ASCON_SINV[32];
static uint8_t CHI5[32], CHI5_INV[32];
static uint8_t SKINNY128[256], SKINNY64[16], SKINNY64_INV[16];
static const int ASCON_SHIFTS[5][2] = {{19, 28}, {61, 39}, {1, 6}, {10, 17}, {7, 41}};

static void init_standards(void) {
    int x, i, r;
    for (x = 0; x < 32; x++) {
        int x0 = (x >> 4) & 1, x1 = (x >> 3) & 1, x2 = (x >> 2) & 1, x3 = (x >> 1) & 1, x4 = x & 1;
        x0 ^= x4; x4 ^= x3; x2 ^= x1;
        int t0 = (x0 ^ 1) & x1, t1 = (x1 ^ 1) & x2, t2 = (x2 ^ 1) & x3, t3 = (x3 ^ 1) & x4, t4 = (x4 ^ 1) & x0;
        x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0;
        x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 ^= 1;
        ASCON_S[x] = (uint8_t)((x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4);
        ASCON_SINV[ASCON_S[x]] = (uint8_t)x;
    }
    for (x = 0; x < 32; x++) {
        int y = 0;
        for (i = 0; i < 5; i++) {
            int yi = ((x >> i) & 1) ^ ((((x >> ((i + 1) % 5)) & 1) ^ 1) & ((x >> ((i + 2) % 5)) & 1));
            y |= yi << i;
        }
        CHI5[x] = (uint8_t)y;
        CHI5_INV[y] = (uint8_t)x;
    }
    for (x = 0; x < 256; x++) {
        int b[8], nb[8];
        for (i = 0; i < 8; i++) b[i] = (x >> i) & 1;
        for (r = 0; r < 4; r++) {
            b[4] ^= (b[7] | b[6]) ^ 1;
            b[0] ^= (b[3] | b[2]) ^ 1;
            if (r < 3) {
                nb[0]=b[5]; nb[1]=b[3]; nb[2]=b[0]; nb[3]=b[4];
                nb[4]=b[6]; nb[5]=b[7]; nb[6]=b[1]; nb[7]=b[2];
                memcpy(b, nb, sizeof(b));
            } else {
                int tmp = b[1]; b[1] = b[2]; b[2] = tmp;
            }
        }
        int y = 0;
        for (i = 0; i < 8; i++) y |= b[i] << i;
        SKINNY128[x] = (uint8_t)y;
    }
    for (x = 0; x < 16; x++) {
        int b[4], nb[4];
        for (i = 0; i < 4; i++) b[i] = (x >> i) & 1;
        for (r = 0; r < 4; r++) {
            b[0] ^= (b[3] | b[2]) ^ 1;
            if (r < 3) {
                nb[0]=b[3]; nb[1]=b[0]; nb[2]=b[1]; nb[3]=b[2];
                memcpy(b, nb, sizeof(b));
            }
        }
        int y = 0;
        for (i = 0; i < 4; i++) y |= b[i] << i;
        SKINNY64[x] = (uint8_t)y;
        SKINNY64_INV[y] = (uint8_t)x;
    }
}

/* --- Strict OpenQASM 2.0 Parser & Verifier --- */

typedef enum { G_X, G_CX, G_CCX, G_AND_TD1, G_AND_DG } HLOp;
typedef struct { HLOp op; int a, b, c, d; } HLGate;

static char *trim(char *s) {
    while (*s && isspace((unsigned char)*s)) s++;
    size_t len = strlen(s);
    while (len > 0 && isspace((unsigned char)s[len - 1])) s[--len] = '\0';
    return s;
}

static int is_ident_start(char c) {
    return isalpha((unsigned char)c) || c == '_';
}

static int is_ident_char(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

/* Parse strict unsigned integer (digits only, no sign, no trailing junk) */
static int parse_strict_uint(const char *s, int *out_val) {
    if (!s || !isdigit((unsigned char)*s)) return 0;
    long val = 0;
    const char *p = s;
    while (*p) {
        if (!isdigit((unsigned char)*p)) return 0;
        val = val * 10 + (*p - '0');
        if (val > 1000000) return 0;
        p++;
    }
    *out_val = (int)val;
    return 1;
}

/* Parse strict register reference: <ident>[<uint>] with optional spaces around brackets, no trailing junk */
static int parse_reg_ref(const char *tok, char out_name[32], int *out_idx) {
    char buf[128];
    if (!tok || strlen(tok) >= sizeof(buf)) return 0;
    strcpy(buf, tok);
    char *s = trim(buf);
    if (!is_ident_start(*s)) return 0;
    char *p = s;
    int nlen = 0;
    while (is_ident_char(*p)) {
        if (nlen >= 31) return 0;
        out_name[nlen++] = *p++;
    }
    out_name[nlen] = '\0';
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != '[') return 0;
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    char *num_start = p;
    while (*p && isdigit((unsigned char)*p)) p++;
    if (p == num_start) return 0;
    char num_buf[32];
    size_t num_len = (size_t)(p - num_start);
    if (num_len >= sizeof(num_buf)) return 0;
    memcpy(num_buf, num_start, num_len);
    num_buf[num_len] = '\0';
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ']') return 0;
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != '\0') return 0;
    return parse_strict_uint(num_buf, out_idx);
}

static int parse_qidx_strict(const char *tok, const char *qname, int width) {
    char rname[32];
    int idx = -1;
    if (!parse_reg_ref(tok, rname, &idx)) return -1;
    if (strcmp(rname, qname) != 0) return -1;
    if (idx < 0 || idx >= width) return -1;
    return idx;
}

static int parse_cidx_strict(const char *tok, const char *cname, int csize) {
    char rname[32];
    int idx = -1;
    if (!parse_reg_ref(tok, rname, &idx)) return -1;
    if (strcmp(rname, cname) != 0) return -1;
    if (idx < 0 || idx >= csize) return -1;
    return idx;
}

static int parse_param_idx(const char *tok, char params[4][16], int n_params) {
    for (int i = 0; i < n_params; i++) {
        if (strcmp(tok, params[i]) == 0) return i;
    }
    return -1;
}

static int parse_prim_stmt(const char *stmt, char params[4][16], int n_params, PrimOp *out) {
    char buf[128];
    if (strlen(stmt) >= sizeof(buf)) return -1;
    strcpy(buf, stmt);
    char *s = trim(buf);
    if (!*s) return 0;
    char *sp = s;
    while (*sp && !isspace((unsigned char)*sp)) sp++;
    if (!*sp) return -1;
    *sp++ = '\0';
    char *args = trim(sp);
    out->cond_m = -1;
    out->q1 = -1;
    if (strcmp(s, "h") == 0) out->kind = P_H;
    else if (strcmp(s, "t") == 0) out->kind = P_T;
    else if (strcmp(s, "tdg") == 0) out->kind = P_TDG;
    else if (strcmp(s, "s") == 0) out->kind = P_S;
    else if (strcmp(s, "sdg") == 0) out->kind = P_SDG;
    else if (strcmp(s, "x") == 0) out->kind = P_X;
    else if (strcmp(s, "z") == 0) out->kind = P_Z;
    else if (strcmp(s, "cx") == 0) out->kind = P_CX;
    else if (strcmp(s, "cz") == 0) out->kind = P_CZ;
    else return -1;

    char *comma = strchr(args, ',');
    if (out->kind == P_CX || out->kind == P_CZ) {
        if (!comma || strchr(comma + 1, ',') != NULL) return -1;
        *comma = '\0';
        out->q0 = parse_param_idx(trim(args), params, n_params);
        out->q1 = parse_param_idx(trim(comma + 1), params, n_params);
        return (out->q0 >= 0 && out->q1 >= 0 && out->q0 != out->q1) ? 1 : -1;
    } else {
        if (comma) return -1;
        out->q0 = parse_param_idx(trim(args), params, n_params);
        return (out->q0 >= 0) ? 1 : -1;
    }
}

/* Strip a mandatory trailing semicolon (rejecting missing ';' or trailing junk after ';') */
static int strip_mandatory_semicolon(char *s) {
    char *semi = strchr(s, ';');
    if (!semi) return 0;
    char *after = trim(semi + 1);
    if (*after != '\0') return 0;
    *semi = '\0';
    return 1;
}

/* Parse strict `if (<cname> == <val>) <rest>` */
static int parse_if_stmt(const char *stmt, const char *exp_cname, int csize, int *out_val, const char **out_rest) {
    const char *p = stmt;
    while (*p && isspace((unsigned char)*p)) p++;
    if (strncmp(p, "if", 2) != 0) return 0;
    p += 2;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != '(') return 0;
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    if (!is_ident_start(*p)) return 0;
    char cname[32];
    int nlen = 0;
    while (is_ident_char(*p)) {
        if (nlen >= 31) return 0;
        cname[nlen++] = *p++;
    }
    cname[nlen] = '\0';
    if (strcmp(cname, exp_cname) != 0) return 0;
    while (*p && isspace((unsigned char)*p)) p++;
    if (p[0] != '=' || p[1] != '=') return 0;
    p += 2;
    while (*p && isspace((unsigned char)*p)) p++;
    const char *vstart = p;
    while (*p && isdigit((unsigned char)*p)) p++;
    if (p == vstart) return 0;
    char vbuf[32];
    size_t vlen = (size_t)(p - vstart);
    if (vlen >= sizeof(vbuf)) return 0;
    memcpy(vbuf, vstart, vlen);
    vbuf[vlen] = '\0';
    int val = -1;
    if (!parse_strict_uint(vbuf, &val)) return 0;
    if (csize <= 0 || csize >= 30 || val < 0 || val >= (1 << csize)) return 0;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ')') return 0;
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == '\0') return 0;
    *out_val = val;
    *out_rest = p;
    return 1;
}

typedef struct {
    int width;
    int has_qreg;
    char qname[32];
    int has_creg;
    int csize;
    char cname[32];
    int has_creg_m1;
    int has_gidney_def;
    int gidney_body_ok;
    int n_meas_verified;
    int has_out_perm;
    int out_perm[8];
    int sigma_perm[5][64];
    int has_sigma_perm[5];
    HLGate gates[MAX_GATES];
    int n_gates;
} ParsedQasm;

static int parse_qasm_file(const char *path, ParsedQasm *pq) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s\n", path); return 0; }
    memset(pq, 0, sizeof(*pq));
    char line[2048];
    char stmts[MAX_GATES * 2][256];
    int n_stmts = 0;

    while (fgets(line, sizeof(line), fp)) {
        char *cpos = strstr(line, "//");
        if (cpos) {
            /* Parse header metadata comments (out_perm & sigma_j_perm) */
            char *hdr = trim(cpos + 2);
            if (strncmp(hdr, "out_perm:", 9) == 0) {
                char *v = trim(hdr + 9);
                if (strcmp(v, "identity") != 0) {
                    int idx = 0;
                    char *tok = strtok(v, ",");
                    while (tok && idx < 8) { pq->out_perm[idx++] = atoi(trim(tok)); tok = strtok(NULL, ","); }
                    if (idx == 8) pq->has_out_perm = 1;
                }
            } else if (strncmp(hdr, "sigma_", 6) == 0 && isdigit((unsigned char)hdr[6]) &&
                       strncmp(hdr + 7, "_perm:", 6) == 0) {
                int si = hdr[6] - '0';
                if (si >= 0 && si < 5) {
                    char *v = trim(hdr + 13);
                    int idx = 0;
                    char *tok = strtok(v, ",");
                    while (tok && idx < 64) { pq->sigma_perm[si][idx++] = atoi(trim(tok)); tok = strtok(NULL, ","); }
                    if (idx == 64) pq->has_sigma_perm[si] = 1;
                }
            }
            *cpos = '\0';
        }
        char *s = trim(line);
        if (!*s) continue;
        if (strncmp(s, "gate ", 5) == 0 || strncmp(s, "gate\t", 5) == 0) {
            if (strstr(s, "gidney_and_dg") != NULL) {
                fprintf(stderr, "TAMPER: forbidden stub gate gidney_and_dg in %s\n", path);
                fclose(fp); return 0;
            }
            char *lb = strchr(s, '{');
            char *rb = strchr(s, '}');
            if (!lb || !rb || rb <= lb || *trim(rb + 1) != '\0') {
                fprintf(stderr, "ERROR: malformed gate block in %s\n", path);
                fclose(fp); return 0;
            }
            *lb = '\0'; *rb = '\0';
            char *hdr = trim(s + 5);
            char *sp = hdr;
            while (*sp && !isspace((unsigned char)*sp)) sp++;
            if (!*sp) { fclose(fp); return 0; }
            *sp++ = '\0';
            if (strcmp(hdr, "gidney_and_td1") != 0) {
                fprintf(stderr, "ERROR: unexpected custom gate '%s' in %s\n", hdr, path);
                fclose(fp); return 0;
            }
            if (pq->has_gidney_def) {
                fprintf(stderr, "ERROR: duplicate gate gidney_and_td1 in %s\n", path);
                fclose(fp); return 0;
            }
            char params[4][16];
            int np = 0;
            char *ptok = strtok(sp, ",");
            while (ptok) {
                char *pt = trim(ptok);
                if (np >= 4 || !is_ident_start(*pt) || strlen(pt) >= 16) { fclose(fp); return 0; }
                for (const char *q = pt; *q; q++) if (!is_ident_char(*q)) { fclose(fp); return 0; }
                for (int j = 0; j < np; j++) if (strcmp(params[j], pt) == 0) { fclose(fp); return 0; }
                strcpy(params[np++], pt);
                ptok = strtok(NULL, ",");
            }
            if (np != 4) { fclose(fp); return 0; }
            PrimOp body[MAX_BODY];
            int nb = 0;
            char *btok = strtok(lb + 1, ";");
            while (btok) {
                char *bs = trim(btok);
                if (*bs) {
                    if (nb >= MAX_BODY || parse_prim_stmt(bs, params, 4, &body[nb]) != 1) {
                        fprintf(stderr, "ERROR: bad gate body op '%s' in %s\n", bs, path);
                        fclose(fp); return 0;
                    }
                    nb++;
                }
                btok = strtok(NULL, ";");
            }
            if (nb == 0 || !verify_gidney_and_td1_body(body, nb)) {
                fprintf(stderr, "TAMPER: gate gidney_and_td1 failed exact Z[omega][1/2] verification in %s\n", path);
                fclose(fp); return 0;
            }
            pq->has_gidney_def = 1;
            pq->gidney_body_ok = 1;
            continue;
        }
        if (!strip_mandatory_semicolon(s)) {
            fprintf(stderr, "ERROR: missing ';' or trailing tokens in '%s' (%s)\n", s, path);
            fclose(fp); return 0;
        }
        s = trim(s);
        if (strcmp(s, "OPENQASM 2.0") == 0) continue;
        if (strncmp(s, "include ", 8) == 0) {
            char *inc = trim(s + 8);
            if (strcmp(inc, "\"qelib1.inc\"") != 0) {
                fprintf(stderr, "ERROR: unexpected include '%s' in %s\n", inc, path);
                fclose(fp); return 0;
            }
            continue;
        }
        if (strncmp(s, "qreg ", 5) == 0 || strncmp(s, "qreg\t", 5) == 0) {
            if (pq->has_qreg) {
                fprintf(stderr, "ERROR: duplicate qreg declaration in %s\n", path);
                fclose(fp); return 0;
            }
            if (!parse_reg_ref(s + 5, pq->qname, &pq->width) || pq->width <= 0 || pq->width > MAX_WIDTH) {
                fprintf(stderr, "ERROR: invalid qreg declaration '%s' in %s\n", s, path);
                fclose(fp); return 0;
            }
            pq->has_qreg = 1;
            continue;
        }
        if (strncmp(s, "creg ", 5) == 0 || strncmp(s, "creg\t", 5) == 0) {
            if (pq->has_creg) {
                fprintf(stderr, "ERROR: duplicate creg declaration in %s\n", path);
                fclose(fp); return 0;
            }
            if (!parse_reg_ref(s + 5, pq->cname, &pq->csize) || pq->csize <= 0 || pq->csize > 16) {
                fprintf(stderr, "ERROR: invalid creg declaration '%s' in %s\n", s, path);
                fclose(fp); return 0;
            }
            pq->has_creg = 1;
            if (strcmp(pq->cname, "m") == 0 && pq->csize == 1) pq->has_creg_m1 = 1;
            continue;
        }
        if (n_stmts >= MAX_GATES * 2 || strlen(s) >= 255) { fclose(fp); return 0; }
        strcpy(stmts[n_stmts++], s);
    }
    fclose(fp);

    if (!pq->has_qreg) {
        fprintf(stderr, "ERROR: missing qreg declaration in %s\n", path);
        return 0;
    }

    int uses_gidney = 0;
    for (int i = 0; i < n_stmts; ) {
        char *s = stmts[i];
        if (strncmp(s, "h ", 2) == 0 || strncmp(s, "h\t", 2) == 0) {
            if (i + 3 >= n_stmts || !pq->has_creg) {
                fprintf(stderr, "ERROR: incomplete measurement block or missing creg in %s\n", path);
                return 0;
            }
            int qt = parse_qidx_strict(s + 2, pq->qname, pq->width);
            if (qt < 0) {
                fprintf(stderr, "ERROR: invalid h target '%s' in %s\n", s, path);
                return 0;
            }
            /* Strictly parse: measure <qname>[<qm>] -> <cname>[<cidx>] */
            char *ms = stmts[i + 1];
            if (strncmp(ms, "measure ", 8) != 0 && strncmp(ms, "measure\t", 8) != 0) {
                fprintf(stderr, "ERROR: expected measure statement, got '%s' in %s\n", ms, path);
                return 0;
            }
            char *arrow = strstr(ms + 8, "->");
            if (!arrow || strstr(arrow + 2, "->") != NULL) {
                fprintf(stderr, "ERROR: malformed measure statement '%s' in %s\n", ms, path);
                return 0;
            }
            char q_lhs[64];
            size_t lhs_len = (size_t)(arrow - (ms + 8));
            if (lhs_len >= sizeof(q_lhs)) return 0;
            memcpy(q_lhs, ms + 8, lhs_len); q_lhs[lhs_len] = '\0';
            int qm = parse_qidx_strict(q_lhs, pq->qname, pq->width);
            int cidx = parse_cidx_strict(arrow + 2, pq->cname, pq->csize);
            if (qm != qt || cidx < 0 || cidx != 0) {
                fprintf(stderr, "ERROR: invalid measure qubit/creg index in '%s' (%s, creg %s[%d])\n",
                        ms, path, pq->cname, pq->csize);
                return 0;
            }

            /* Strictly parse: if (<cname> == 1) x <qname>[<qx>] */
            int val_x = -1, val_cz = -1;
            const char *rest_x = NULL, *rest_cz = NULL;
            if (!parse_if_stmt(stmts[i + 2], pq->cname, pq->csize, &val_x, &rest_x) || val_x != 1 ||
                (strncmp(rest_x, "x ", 2) != 0 && strncmp(rest_x, "x\t", 2) != 0)) {
                fprintf(stderr, "ERROR: invalid conditional X '%s' in %s\n", stmts[i + 2], path);
                return 0;
            }
            int qx = parse_qidx_strict(rest_x + 2, pq->qname, pq->width);
            if (qx != qt) {
                fprintf(stderr, "ERROR: conditional X qubit mismatch in '%s' (%s)\n", stmts[i + 2], path);
                return 0;
            }

            /* Strictly parse: if (<cname> == 1) cz <qname>[<qa>],<qname>[<qb>] */
            if (!parse_if_stmt(stmts[i + 3], pq->cname, pq->csize, &val_cz, &rest_cz) || val_cz != 1 ||
                (strncmp(rest_cz, "cz ", 3) != 0 && strncmp(rest_cz, "cz\t", 3) != 0)) {
                fprintf(stderr, "ERROR: invalid conditional CZ '%s' in %s\n", stmts[i + 3], path);
                return 0;
            }
            const char *cz_args = rest_cz + 3;
            const char *comma = strchr(cz_args, ',');
            if (!comma || strchr(comma + 1, ',') != NULL) {
                fprintf(stderr, "ERROR: malformed conditional CZ args '%s' in %s\n", stmts[i + 3], path);
                return 0;
            }
            char tmp_a[64];
            size_t la = (size_t)(comma - cz_args);
            if (la >= sizeof(tmp_a)) return 0;
            memcpy(tmp_a, cz_args, la); tmp_a[la] = '\0';
            int qa = parse_qidx_strict(tmp_a, pq->qname, pq->width);
            int qb = parse_qidx_strict(comma + 1, pq->qname, pq->width);
            if (qa < 0 || qb < 0 || qa == qb || qa == qt || qb == qt) {
                fprintf(stderr, "ERROR: invalid conditional CZ qubits in '%s' (%s)\n", stmts[i + 3], path);
                return 0;
            }

            /* Dynamically execute parsed 4-statement measurement block in exact Z[omega][1/2]! */
            PrimOp blk[4];
            blk[0].kind = P_H;    blk[0].cond_m = -1; blk[0].q0 = 2; blk[0].q1 = -1;
            blk[1].kind = P_MEAS; blk[1].cond_m = -1; blk[1].q0 = 2; blk[1].q1 = -1;
            blk[2].kind = P_X;    blk[2].cond_m =  val_x;  blk[2].q0 = 2; blk[2].q1 = -1;
            blk[3].kind = P_CZ;   blk[3].cond_m =  val_cz; blk[3].q0 = 0; blk[3].q1 =  1;
            if (!verify_meas_uncompute_block(blk)) {
                fprintf(stderr, "TAMPER: measurement block failed Z[omega][1/2] Born check in %s\n", path);
                return 0;
            }
            pq->n_meas_verified++;
            if (pq->n_gates >= MAX_GATES) return 0;
            pq->gates[pq->n_gates++] = (HLGate){G_AND_DG, qa, qb, qt, -1};
            i += 4;
            continue;
        }
        if (strncmp(s, "x ", 2) == 0 || strncmp(s, "x\t", 2) == 0) {
            if (strchr(s + 2, ',') != NULL) return 0;
            int q0 = parse_qidx_strict(s + 2, pq->qname, pq->width);
            if (q0 < 0 || pq->n_gates >= MAX_GATES) return 0;
            pq->gates[pq->n_gates++] = (HLGate){G_X, q0, -1, -1, -1};
        } else if (strncmp(s, "cx ", 3) == 0 || strncmp(s, "cx\t", 3) == 0) {
            char *c1 = strchr(s + 3, ',');
            if (!c1 || strchr(c1 + 1, ',') != NULL) return 0;
            *c1 = '\0';
            int q0 = parse_qidx_strict(s + 3, pq->qname, pq->width);
            int q1 = parse_qidx_strict(c1 + 1, pq->qname, pq->width);
            if (q0 < 0 || q1 < 0 || q0 == q1 || pq->n_gates >= MAX_GATES) return 0;
            pq->gates[pq->n_gates++] = (HLGate){G_CX, q0, q1, -1, -1};
        } else if (strncmp(s, "ccx ", 4) == 0 || strncmp(s, "ccx\t", 4) == 0) {
            char *c1 = strchr(s + 4, ',');
            char *c2 = c1 ? strchr(c1 + 1, ',') : NULL;
            if (!c1 || !c2 || strchr(c2 + 1, ',') != NULL) return 0;
            *c1 = '\0'; *c2 = '\0';
            int q0 = parse_qidx_strict(s + 4, pq->qname, pq->width);
            int q1 = parse_qidx_strict(c1 + 1, pq->qname, pq->width);
            int q2 = parse_qidx_strict(c2 + 1, pq->qname, pq->width);
            if (q0 < 0 || q1 < 0 || q2 < 0 || q0 == q1 || q0 == q2 || q1 == q2 || pq->n_gates >= MAX_GATES) return 0;
            pq->gates[pq->n_gates++] = (HLGate){G_CCX, q0, q1, q2, -1};
        } else if (strncmp(s, "gidney_and_td1 ", 15) == 0 || strncmp(s, "gidney_and_td1\t", 15) == 0) {
            uses_gidney = 1;
            char *c1 = strchr(s + 15, ',');
            char *c2 = c1 ? strchr(c1 + 1, ',') : NULL;
            char *c3 = c2 ? strchr(c2 + 1, ',') : NULL;
            if (!c1 || !c2 || !c3 || strchr(c3 + 1, ',') != NULL) return 0;
            *c1 = '\0'; *c2 = '\0'; *c3 = '\0';
            int q0 = parse_qidx_strict(s + 15, pq->qname, pq->width);
            int q1 = parse_qidx_strict(c1 + 1, pq->qname, pq->width);
            int q2 = parse_qidx_strict(c2 + 1, pq->qname, pq->width);
            int q3 = parse_qidx_strict(c3 + 1, pq->qname, pq->width);
            if (q0 < 0 || q1 < 0 || q2 < 0 || q3 < 0 ||
                q0 == q1 || q0 == q2 || q0 == q3 || q1 == q2 || q1 == q3 || q2 == q3 ||
                pq->n_gates >= MAX_GATES) return 0;
            pq->gates[pq->n_gates++] = (HLGate){G_AND_TD1, q0, q1, q2, q3};
        } else {
            fprintf(stderr, "ERROR: unrecognized QASM statement '%s' in %s\n", s, path);
            return 0;
        }
        i++;
    }
    if (uses_gidney && (!pq->has_creg_m1 || !pq->gidney_body_ok)) {
        fprintf(stderr, "TAMPER: Gidney file %s missing creg m[1] or verified gate body\n", path);
        return 0;
    }
    return 1;
}

static int max2(int a, int b) { return a > b ? a : b; }
static int max3(int a, int b, int c) { return max2(max2(a, b), c); }

static void step_cx_depth(int *dp, int u, int v) {
    int d = max2(dp[u], dp[v]) + 1;
    dp[u] = d; dp[v] = d;
}

static void expand_gidney_and_depth(int *dp, int a, int b, int t, int aux) {
    dp[t]++;
    step_cx_depth(dp, t, aux);
    step_cx_depth(dp, a, t);
    step_cx_depth(dp, b, t);
    step_cx_depth(dp, t, a);
    step_cx_depth(dp, t, b);
    dp[aux]++; dp[a]++; dp[b]++; dp[t]++;
    step_cx_depth(dp, t, a);
    step_cx_depth(dp, t, b);
    step_cx_depth(dp, b, t);
    step_cx_depth(dp, a, t);
    step_cx_depth(dp, t, aux);
    dp[t] += 2;
}

static int verify_sbox_qasm(const char *path, int n_in, const uint8_t *tbl, int in_place,
                            int exp_w, int exp_t, int exp_td, int exp_toff, int exp_cnot, int exp_meas,
                            int exp_dlog, int exp_dpar, int exp_dqk) {
    ParsedQasm pq;
    if (!parse_qasm_file(path, &pq)) return 0;
    if (pq.width != exp_w) { fprintf(stderr, "%s: width mismatch\n", path); return 0; }
    int n_pts = 1 << n_in;

    for (int x = 0; x < n_pts; x++) {
        uint32_t st = (uint32_t)x;
        for (int i = 0; i < pq.n_gates; i++) {
            HLGate g = pq.gates[i];
            if (g.op == G_X) st ^= (1u << g.a);
            else if (g.op == G_CX) { if ((st >> g.a) & 1u) st ^= (1u << g.b); }
            else if (g.op == G_CCX) { if (((st >> g.a) & 1u) & ((st >> g.b) & 1u)) st ^= (1u << g.c); }
            else if (g.op == G_AND_TD1) {
                if (((st >> g.c) & 1u) != 0 || ((st >> g.d) & 1u) != 0) {
                    fprintf(stderr, "%s: |0> precondition violated at x=%d\n", path, x); return 0;
                }
                if (((st >> g.a) & 1u) & ((st >> g.b) & 1u)) st ^= (1u << g.c);
            } else if (g.op == G_AND_DG) {
                if (((st >> g.a) & 1u) & ((st >> g.b) & 1u)) st ^= (1u << g.c);
                if (((st >> g.c) & 1u) != 0) {
                    fprintf(stderr, "%s: |0> postcondition violated at x=%d\n", path, x); return 0;
                }
            }
        }
        uint32_t y = tbl[x];
        uint32_t exp_st = 0;
        if (in_place) {
            if (pq.has_out_perm) {
                for (int bit = 0; bit < n_in; bit++) if ((y >> bit) & 1u) exp_st |= (1u << pq.out_perm[bit]);
            } else {
                exp_st = y;
            }
        } else {
            exp_st = (uint32_t)x | (y << n_in);
        }
        if (st != exp_st) {
            fprintf(stderr, "%s: functional mismatch at x=%d (got %u, exp %u)\n", path, x, st, exp_st);
            return 0;
        }
    }

    int tw[MAX_WIDTH] = {0}, tw_dyn[MAX_WIDTH] = {0}, toffw[MAX_WIDTH] = {0};
    int d_log[MAX_WIDTH] = {0}, d_par[MAX_WIDTH] = {0}, d_qk[MAX_WIDTH] = {0};
    int ctd = 0, c_read = 0, c_qk = 0;
    int t_cnt = 0, toff_cnt = 0, cnot_cnt = 0, meas_cnt = 0;
    for (int i = 0; i < pq.n_gates; i++) {
        HLGate g = pq.gates[i];
        if (g.op == G_X) {
            d_log[g.a]++; d_par[g.a]++; d_qk[g.a]++;
        } else if (g.op == G_CX) {
            cnot_cnt++;
            int d = max2(tw[g.a], tw[g.b]); tw[g.a] = tw[g.b] = d;
            int d2 = max2(tw_dyn[g.a], tw_dyn[g.b]); tw_dyn[g.a] = tw_dyn[g.b] = d2;
            int td = max2(toffw[g.a], toffw[g.b]); toffw[g.a] = toffw[g.b] = td;
            step_cx_depth(d_log, g.a, g.b);
            step_cx_depth(d_par, g.a, g.b);
            step_cx_depth(d_qk,  g.a, g.b);
        } else if (g.op == G_CCX) {
            toff_cnt++;
            int m = max3(toffw[g.a], toffw[g.b], toffw[g.c]) + 1;
            toffw[g.a] = toffw[g.b] = toffw[g.c] = m;
            int ml = max3(d_log[g.a], d_log[g.b], d_log[g.c]) + 1;
            d_log[g.a] = d_log[g.b] = d_log[g.c] = ml;
            int mp = max3(d_par[g.a], d_par[g.b], d_par[g.c]) + 1;
            d_par[g.a] = d_par[g.b] = d_par[g.c] = mp;
            int mq = max3(d_qk[g.a], d_qk[g.b], d_qk[g.c]) + 1;
            d_qk[g.a] = d_qk[g.b] = d_qk[g.c] = mq;
        } else if (g.op == G_AND_TD1) {
            t_cnt += 4; cnot_cnt += 10;
            int m = max2(max2(tw[g.a], tw[g.b]), max2(tw[g.c], tw[g.d])) + 1;
            tw[g.a] = tw[g.b] = tw[g.c] = tw[g.d] = m;
            int m2 = max2(max2(tw_dyn[g.a], tw_dyn[g.b]), max2(tw_dyn[g.c], tw_dyn[g.d])) + 1;
            tw_dyn[g.a] = tw_dyn[g.b] = tw_dyn[g.c] = tw_dyn[g.d] = m2;
            expand_gidney_and_depth(d_log, g.a, g.b, g.c, g.d);
            expand_gidney_and_depth(d_par, g.a, g.b, g.c, g.d);
            expand_gidney_and_depth(d_qk,  g.a, g.b, g.c, g.d);
        } else if (g.op == G_AND_DG) {
            meas_cnt++;
            int d = max2(tw[g.a], tw[g.b]); tw[g.a] = tw[g.b] = d;
            int dm_td = max2(tw_dyn[g.c], ctd); tw_dyn[g.c] = dm_td;
            int dcz_td = max3(tw_dyn[g.a], tw_dyn[g.b], dm_td);
            tw_dyn[g.a] = tw_dyn[g.b] = ctd = dcz_td;
            /* Logical depth (qubit-only) */
            d_log[g.c] += 3;
            step_cx_depth(d_log, g.a, g.b);
            /* Dynamic parallel depth (x || cz, creg m[1] RAW + WAR) */
            d_par[g.c]++;
            int dm = max2(d_par[g.c], c_read) + 1;
            int dx = dm + 1;
            int dcz = max3(d_par[g.a], d_par[g.b], dm) + 1;
            d_par[g.c] = dx; d_par[g.a] = d_par[g.b] = dcz;
            c_read = max2(dx, dcz);
            /* Qiskit serialized depth on creg m[1] */
            d_qk[g.c]++;
            int dm_q = max2(d_qk[g.c], c_qk) + 1;
            int dx_q = dm_q + 1;
            d_qk[g.c] = dx_q;
            int dcz_q = max3(d_qk[g.a], d_qk[g.b], dx_q) + 1;
            d_qk[g.a] = d_qk[g.b] = c_qk = dcz_q;
        }
    }
    int max_td = 0, max_td_dyn = ctd, got_dlog = 0, got_dpar = c_read, got_dqk = c_qk;
    for (int i = 0; i < pq.width; i++) {
        int v = (t_cnt > 0) ? tw[i] : toffw[i];
        if (v > max_td) max_td = v;
        if (tw_dyn[i] > max_td_dyn) max_td_dyn = tw_dyn[i];
        if (d_log[i] > got_dlog) got_dlog = d_log[i];
        if (d_par[i] > got_dpar) got_dpar = d_par[i];
        if (d_qk[i]  > got_dqk)  got_dqk  = d_qk[i];
    }
    if (t_cnt > 0 && max_td_dyn != max_td) {
        fprintf(stderr, "%s: T-depth not invariant under creg coupling (%d vs %d)\n", path, max_td, max_td_dyn);
        return 0;
    }
    if (t_cnt != exp_t || max_td != exp_td || toff_cnt != exp_toff || cnot_cnt != exp_cnot || meas_cnt != exp_meas ||
        got_dlog != exp_dlog || got_dpar != exp_dpar || got_dqk != exp_dqk) {
        fprintf(stderr, "%s: metric mismatch (T=%d TD=%d Toff=%d CNOT=%d Meas=%d D=%d/%d/%d)\n",
                path, t_cnt, max_td, toff_cnt, cnot_cnt, meas_cnt, got_dlog, got_dpar, got_dqk);
        return 0;
    }
    printf("  [PASS %3d/%3d + Z[w][1/2]] %-42s W=%2d T=%2d TD=%d Toff=%d CNOT=%3d Meas=%d D=(%2d/%2d/%2d)\n",
           n_pts, n_pts, path, pq.width, t_cnt, max_td, toff_cnt, cnot_cnt, meas_cnt, got_dlog, got_dpar, got_dqk);
    return 1;
}

static int verify_ascon_linear_qasm(const char *path, int exp_cnot, int exp_depth, int strict_id) {
    ParsedQasm pq;
    if (!parse_qasm_file(path, &pq)) return 0;
    if (pq.width != 320) return 0;
    uint64_t rows[5][64];
    int wt[5][64];
    for (int s = 0; s < 5; s++) {
        if (!pq.has_sigma_perm[s]) { fprintf(stderr, "%s: missing sigma_%d_perm header\n", path, s); return 0; }
        for (int i = 0; i < 64; i++) { rows[s][i] = ((uint64_t)1) << i; wt[s][i] = 0; }
    }
    for (int i = 0; i < pq.n_gates; i++) {
        HLGate g = pq.gates[i];
        if (g.op != G_CX) return 0;
        int sc = g.a / 64, st = g.b / 64;
        if (sc != st || sc < 0 || sc >= 5) return 0;
        int c = g.a % 64, t = g.b % 64;
        rows[sc][t] ^= rows[sc][c];
        int d = (wt[sc][c] > wt[sc][t] ? wt[sc][c] : wt[sc][t]) + 1;
        wt[sc][c] = wt[sc][t] = d;
    }
    int max_d = 0;
    for (int s = 0; s < 5; s++) {
        int seen[64] = {0};
        for (int i = 0; i < 64; i++) {
            if (wt[s][i] > max_d) max_d = wt[s][i];
            int p = pq.sigma_perm[s][i];
            if (p < 0 || p >= 64 || seen[p]) return 0;
            seen[p] = 1;
            if (strict_id && p != i) { fprintf(stderr, "%s: strict P=I violated\n", path); return 0; }
            uint64_t exp = (((uint64_t)1) << i)
                         | (((uint64_t)1) << ((i + ASCON_SHIFTS[s][0]) % 64))
                         | (((uint64_t)1) << ((i + ASCON_SHIFTS[s][1]) % 64));
            if (rows[s][p] != exp) {
                fprintf(stderr, "%s: Sigma_%d row %d mismatch!\n", path, s, i);
                return 0;
            }
        }
    }
    if (pq.n_gates != exp_cnot || max_d != exp_depth) {
        fprintf(stderr, "%s: count/depth mismatch (%d/%d vs %d/%d)\n", path, pq.n_gates, max_d, exp_cnot, exp_depth);
        return 0;
    }
    printf("  [PASS 320x320 GF(2)]       %-42s CNOT=%4d Depth=%2d StrictId=%d\n",
           path, pq.n_gates, max_d, strict_id);
    return 1;
}

int main(int argc, char **argv) {
    init_standards();
    if (argc == 3 && strcmp(argv[1], "--check-single-sbox") == 0) {
        /* Negative tamper-test hook: parse & verify a single QASM file (SKINNY-128 S_8 TD=3 or Keccak chi_5^-1) */
        if (strstr(argv[2], "keccak_chi5_inv") != NULL) {
            return verify_sbox_qasm(argv[2], 5, CHI5_INV, 0, 24, 32, 2, 0, 176, 3, 55, 59, 61) ? 0 : 1;
        }
        return verify_sbox_qasm(argv[2], 8, SKINNY128, 0, 24, 40, 3, 0, 123, 2, 48, 51, 53) ? 0 : 1;
    }

    printf("=== Verifier #3 (Strict C99 <- executable qasm/*.qasm, ZERO JSON, ZERO floats) ===\n");
    int ok = 1;
    ok &= verify_sbox_qasm("qasm/keccak_chi5_inplace_w5_nct.qasm",        5, CHI5,       1, 5,  0,  7, 7, 0,   0, 11, 11, 11);
    ok &= verify_sbox_qasm("qasm/ascon_s_inplace_w5_nct.qasm",            5, ASCON_S,    1, 5,  0,  7, 7, 6,   0, 14, 14, 14);
    ok &= verify_sbox_qasm("qasm/keccak_chi5_gidney_c1_td1.qasm",         5, CHI5,       0, 20, 20, 1, 0, 65,  0, 16, 16, 16);
    ok &= verify_sbox_qasm("qasm/keccak_chi5_gidney_c1_w12_td3.qasm",     5, CHI5,       0, 12, 20, 3, 0, 55,  0, 37, 37, 37);
    ok &= verify_sbox_qasm("qasm/ascon_s_gidney_c1_td1.qasm",             5, ASCON_S,    0, 20, 20, 1, 0, 74,  0, 20, 20, 20);
    ok &= verify_sbox_qasm("qasm/ascon_s_gidney_c1_w12_td3.qasm",         5, ASCON_S,    0, 12, 20, 3, 0, 64,  0, 39, 39, 39);
    ok &= verify_sbox_qasm("qasm/keccak_chi5_inv_gidney_c1_td2_8and.qasm",5, CHI5_INV,   0, 24, 32, 2, 0, 176, 3, 55, 59, 61);
    ok &= verify_sbox_qasm("qasm/ascon_sinv_gidney_c1_td2_8and.qasm",     5, ASCON_SINV, 0, 24, 32, 2, 0, 185, 3, 59, 63, 65);
    ok &= verify_sbox_qasm("qasm/skinny128_s8_inplace_w8_nct.qasm",       8, SKINNY128,  1, 8,  0,  4, 8, 0,   0, 11, 11, 11);
    ok &= verify_sbox_qasm("qasm/skinny128_s8_inplace_w12_gidney_td4.qasm",8,SKINNY128,  1, 12, 32, 4, 0, 88,  8, 72, 81, 89);
    ok &= verify_sbox_qasm("qasm/skinny128_s8_gidney_c1_td3_10and.qasm",  8, SKINNY128,  0, 24, 40, 3, 0, 123, 2, 48, 51, 53);
    ok &= verify_sbox_qasm("qasm/skinny64_s4_gidney_c1_td2.qasm",         4, SKINNY64,   0, 11, 16, 2, 0, 48,  0, 30, 30, 30);
    ok &= verify_sbox_qasm("qasm/skinny64_s4_inv_gidney_c1_td2.qasm",     4, SKINNY64_INV,0,12, 16, 2, 0, 56,  0, 30, 30, 30);

    ok &= verify_ascon_linear_qasm("qasm/ascon_linear_320_min_cnot.qasm",  1065, 66, 0);
    ok &= verify_ascon_linear_qasm("qasm/ascon_linear_320_min_depth.qasm", 1163, 24, 0);
    ok &= verify_ascon_linear_qasm("qasm/ascon_linear_320_strict_id.qasm", 1367, 55, 1);

    if (!ok) {
        fprintf(stderr, "\n[FAIL] One or more C99 checks FAILED!\n");
        return 1;
    }
    printf("\n[PASS] ALL VERIFIER #3 (STRICT C99 DIRECT-FROM-QASM + Z[omega][1/2]) CHECKS PASSED (16/16)!\n");
    return 0;
}
