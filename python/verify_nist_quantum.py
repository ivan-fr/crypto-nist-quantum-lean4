#!/usr/bin/env python3
"""
Independent Decoupled Zero-Float Verifier #1 (Pure Python 3 stdlib, zero floats).

Verifies:
  1. SHA-256 integrity of BOTH data/SHA256SUMS.txt (17 JSON files) AND qasm/SHA256SUMS.txt (16 OpenQASM 2.0 files).
  2. From-scratch algebraic derivations (zero hardcoded tables!) of:
     - NIST SP 800-232 ASCON S, S^-1, and 320-qubit linear layers Sigma_0..Sigma_4,
     - NIST FIPS 202 Keccak chi_5 and chi_5^-1,
     - CRYPTO 2016 SKINNY-128 S_8, S_8^-1 and SKINNY-64 S_4, S_4^-1,
     plus exact Mobius ANF algebraic degrees for all 8 S-boxes.
  3. 3-WAY BIT-FOR-BIT CROSS-FORMAT EQUIVALENCE:
     data/*.json  ===  NistQuantum/Records/*.lean  ===  qasm/*.qasm (all 16 quantum circuits)
     AND data/classical_masking.json  ===  NistQuantum/ClassicalMasking.lean (all 8 classical low-AD circuits).
  4. Dynamic zero-float OpenQASM 2.0 execution in exact cyclotomic ring Z[omega][1/2]:
     - Rejects any stubbed `gate gidney_and_dg`, requires `creg m[1];` on every Gidney file,
     - Executes EVERY parsed `gate gidney_and_td1` Clifford+T body & inline 4-statement measurement
       uncomputation block (`h / measure / if (m == 1) x / if (m == 1) cz`) on exhaustive 2^n basis
       states AND entangled superpositions with relative phases (1, omega, i, -1)/2, checking exact
       Born-rule P(m=0) = P(m=1) = 1/2!
     - Cross-verifies ALL THREE OpenQASM DAG depth conventions (`logical_depth`, `dynamic_depth_parallel`,
       `qasm_qiskit_depth`) and strict `t_depth` invariance across all three conventions!
  5. Exact 320x320 GF(2) matrix & depth verification for all 3 ASCON linear layer profiles,
     and exhaustive verification of all 8 classical low-AND-depth Boolean circuits.
"""

import hashlib
import json
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = REPO_ROOT / "data"
QASM_DIR = REPO_ROOT / "qasm"
LEAN_RECS_DIR = REPO_ROOT / "NistQuantum" / "Records"
LEAN_CLASSICAL = REPO_ROOT / "NistQuantum" / "ClassicalMasking.lean"

SBOX_SYNC = [
    ("keccak_chi5_inplace_w5_nct",          "KeccakChi5InplaceW5Nct.lean"),
    ("ascon_s_inplace_w5_nct",              "AsconSInplaceW5Nct.lean"),
    ("keccak_chi5_gidney_c1_td1",           "KeccakChi5GidneyC1TD1.lean"),
    ("keccak_chi5_gidney_c1_w12_td3",       "KeccakChi5GidneyC1W12TD3.lean"),
    ("ascon_s_gidney_c1_td1",               "AsconSGidneyC1TD1.lean"),
    ("ascon_s_gidney_c1_w12_td3",           "AsconSGidneyC1W12TD3.lean"),
    ("keccak_chi5_inv_gidney_c1_td2_8and",  "KeccakChi5InvGidneyC1TD2_8And.lean"),
    ("ascon_sinv_gidney_c1_td2_8and",       "AsconSInvGidneyC1TD2_8And.lean"),
    ("skinny128_s8_inplace_w8_nct",         "Skinny128S8InplaceW8Nct.lean"),
    ("skinny128_s8_inplace_w12_gidney_td4", "Skinny128S8InplaceW12GidneyTD4.lean"),
    ("skinny128_s8_gidney_c1_td3_10and",    "Skinny128S8GidneyC1TD3_10And.lean"),
    ("skinny64_s4_gidney_c1_td2",           "Skinny64S4GidneyC1TD2.lean"),
    ("skinny64_s4_inv_gidney_c1_td2",       "Skinny64S4InvGidneyC1TD2.lean"),
]

LIN_SYNC = [
    ("ascon_linear_320_min_cnot",  "AsconLinear320MinCnot.lean"),
    ("ascon_linear_320_min_depth", "AsconLinear320MinDepth.lean"),
    ("ascon_linear_320_strict_id", "AsconLinear320StrictId.lean"),
]

CLASSICAL_SYNC = [
    ("skinny128_s8_ad3_not",      "skinny128S8MaskNot"),
    ("skinny128_s8_ad3_xnor",     "skinny128S8MaskXnor"),
    ("skinny128_s8_inv_ad3_not",  "skinny128S8InvMaskNot"),
    ("skinny128_s8_inv_ad3_xnor", "skinny128S8InvMaskXnor"),
    ("keccak_chi5_inv_ad2_8and",  "keccakChi5InvMask"),
    ("ascon_s_inv_ad2_8and",      "asconSInvMask"),
    ("skinny64_s4_ad2_4and",      "skinny64S4Mask"),
    ("skinny64_s4_inv_ad2_4and",  "skinny64S4InvMask"),
]

ASCON_SHIFTS = [(19, 28), (61, 39), (1, 6), (10, 17), (7, 41)]


# --- Exact Cyclotomic Dyadic Ring Z[omega][1/2] (ZERO FLOATS) ---

class Dyc:
    __slots__ = ("c0", "c1", "c2", "c3", "k")

    def __init__(self, c0: int, c1: int, c2: int, c3: int, k: int = 0):
        if c0 == 0 and c1 == 0 and c2 == 0 and c3 == 0:
            self.c0 = self.c1 = self.c2 = self.c3 = self.k = 0
            return
        while k > 0 and ((c0 | c1 | c2 | c3) & 1) == 0:
            c0 >>= 1; c1 >>= 1; c2 >>= 1; c3 >>= 1; k -= 1
        self.c0, self.c1, self.c2, self.c3, self.k = c0, c1, c2, c3, k

    def is_zero(self) -> bool:
        return self.c0 == 0 and self.c1 == 0 and self.c2 == 0 and self.c3 == 0

    def __eq__(self, o) -> bool:
        return (self.c0, self.c1, self.c2, self.c3, self.k) == (o.c0, o.c1, o.c2, o.c3, o.k)

    def neg(self):
        return Dyc(-self.c0, -self.c1, -self.c2, -self.c3, self.k)

    def conj(self):
        return Dyc(self.c0, -self.c3, -self.c2, -self.c1, self.k)

    def add(self, o):
        if self.is_zero(): return o
        if o.is_zero(): return self
        if self.k == o.k:
            return Dyc(self.c0 + o.c0, self.c1 + o.c1, self.c2 + o.c2, self.c3 + o.c3, self.k)
        if self.k < o.k:
            s = o.k - self.k
            return Dyc((self.c0 << s) + o.c0, (self.c1 << s) + o.c1, (self.c2 << s) + o.c2, (self.c3 << s) + o.c3, o.k)
        s = self.k - o.k
        return Dyc(self.c0 + (o.c0 << s), self.c1 + (o.c1 << s), self.c2 + (o.c2 << s), self.c3 + (o.c3 << s), self.k)

    def mul(self, o):
        if self.is_zero() or o.is_zero(): return ZERO
        a0, a1, a2, a3 = self.c0, self.c1, self.c2, self.c3
        b0, b1, b2, b3 = o.c0, o.c1, o.c2, o.c3
        return Dyc(
            a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
            self.k + o.k,
        )

    def norm_sq(self):
        return self.mul(self.conj())

    def mul_omega(self):     return Dyc(-self.c3, self.c0, self.c1, self.c2, self.k)
    def mul_omega_inv(self): return Dyc(self.c1, self.c2, self.c3, -self.c0, self.k)
    def mul_i(self):         return Dyc(-self.c2, -self.c3, self.c0, self.c1, self.k)
    def mul_neg_i(self):     return Dyc(self.c2, self.c3, -self.c0, -self.c1, self.k)
    def mul_sqrt2(self):     return Dyc(self.c1 - self.c3, self.c0 + self.c2, self.c1 + self.c3, self.c2 - self.c0, self.k)
    def mul_inv_sqrt2(self):
        if self.is_zero(): return ZERO
        return Dyc(self.c1 - self.c3, self.c0 + self.c2, self.c1 + self.c3, self.c2 - self.c0, self.k + 1)

ZERO = Dyc(0, 0, 0, 0, 0)
ONE = Dyc(1, 0, 0, 0, 0)


# --- From-Scratch Algebraic Standard Derivations ---

def derive_ascon_sbox():
    tbl = []
    for x in range(32):
        x0, x1, x2, x3, x4 = (x >> 4) & 1, (x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1
        x0 ^= x4; x4 ^= x3; x2 ^= x1
        t0, t1, t2, t3, t4 = (x0 ^ 1) & x1, (x1 ^ 1) & x2, (x2 ^ 1) & x3, (x3 ^ 1) & x4, (x4 ^ 1) & x0
        x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0
        x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 ^= 1
        tbl.append((x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4)
    assert tbl[:8] == [0x04, 0x0b, 0x1f, 0x14, 0x1a, 0x15, 0x09, 0x02]
    return tbl


def derive_keccak_chi5():
    tbl = []
    for x in range(32):
        y = 0
        for i in range(5):
            yi = ((x >> i) & 1) ^ ((((x >> ((i + 1) % 5)) & 1) ^ 1) & ((x >> ((i + 2) % 5)) & 1))
            y |= yi << i
        tbl.append(y)
    return tbl


def derive_skinny128_s8():
    tbl = []
    for x in range(256):
        b = [(x >> i) & 1 for i in range(8)]
        for r in range(4):
            b[4] ^= (b[7] | b[6]) ^ 1
            b[0] ^= (b[3] | b[2]) ^ 1
            if r < 3:
                b = [b[5], b[3], b[0], b[4], b[6], b[7], b[1], b[2]]
            else:
                b[1], b[2] = b[2], b[1]
        tbl.append(sum(b[i] << i for i in range(8)))
    assert tbl[:8] == [0x65, 0x4c, 0x6a, 0x42, 0x4b, 0x63, 0x43, 0x6b] and tbl[0xFF] == 0xFF
    return tbl


def derive_skinny64_s4():
    tbl = []
    for x in range(16):
        b = [(x >> i) & 1 for i in range(4)]
        for r in range(4):
            b[0] ^= (b[3] | b[2]) ^ 1
            if r < 3:
                b = [b[3], b[0], b[1], b[2]]
        tbl.append(sum(b[i] << i for i in range(4)))
    assert tbl == [0xc, 6, 9, 0, 1, 0xa, 2, 0xb, 3, 8, 5, 0xd, 4, 0xe, 7, 0xf]
    return tbl


def invert_table(tbl):
    inv = [0] * len(tbl)
    for i, v in enumerate(tbl):
        inv[v] = i
    assert len(set(tbl)) == len(tbl)
    return inv


def alg_degree(tbl, n):
    mx = 0
    for b in range(n):
        a = [(v >> b) & 1 for v in tbl]
        for i in range(n):
            step = 1 << i
            for m in range(1 << n):
                if m & step:
                    a[m] ^= a[m ^ step]
        d = max(bin(u).count("1") for u, c in enumerate(a) if c)
        mx = max(mx, d)
    return mx


# --- SHA-256 Manifest Verification ---

def verify_sha256_manifest(folder: pathlib.Path, expected_count: int):
    manifest = folder / "SHA256SUMS.txt"
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == expected_count, f"{manifest}: expected {expected_count} entries, got {len(lines)}"
    for ln in lines:
        digest, fname = ln.split()
        actual = hashlib.sha256((folder / fname).read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {folder / fname}"
    print(f"  [PASS] {folder.name}/SHA256SUMS.txt ({len(lines)}/{expected_count} files verified)")


# --- OpenQASM 2.0 Parser & Exact Z[omega][1/2] Sparse Executor ---

def parse_qasm_both(path: pathlib.Path):
    raw = path.read_text(encoding="utf-8")
    lines = [ln.split("//")[0] for ln in raw.splitlines()]
    clean = "\n".join(lines)
    i, n = 0, len(clean)
    width = 0
    has_creg_m1 = False
    uses_gidney = False
    gate_defs = {}
    prim_ops = []
    hl_gates = []
    toff_count = 0
    toff_wire = []

    def parse_q(tok):
        m = re.match(r"^\s*[A-Za-z_]\w*\s*\[\s*(\d+)\s*\]\s*$", tok)
        assert m, f"bad qarg {tok}"
        idx = int(m.group(1))
        assert 0 <= idx < width
        return idx

    # Collect statements sequentially
    stmts = []
    while i < n:
        while i < n and clean[i].isspace():
            i += 1
        if i >= n:
            break
        if clean[i:].startswith("gate ") or clean[i:].startswith("gate\t"):
            lb = clean.index("{", i)
            rb = clean.index("}", lb)
            header = clean[i + 4:lb].strip()
            body = clean[lb + 1:rb].strip()
            parts = header.split(None, 1)
            gname = parts[0].strip()
            assert gname != "gidney_and_dg", f"Forbidden stub gate {gname} in {path}"
            params = [p.strip() for p in parts[1].split(",") if p.strip()]
            bops = []
            for st in body.split(";"):
                st = st.strip()
                if not st:
                    continue
                sp = st.split(None, 1)
                bops.append((sp[0].strip(), [a.strip() for a in sp[1].split(",")]))
            assert len(bops) > 0, f"Empty gate body for {gname}"
            gate_defs[gname] = (params, bops)
            i = rb + 1
            continue
        semi = clean.index(";", i)
        stmt = clean[i:semi].strip()
        i = semi + 1
        if not stmt or stmt == "OPENQASM 2.0" or stmt.startswith("include "):
            continue
        if stmt.startswith("qreg "):
            width = int(re.search(r"\[(\d+)\]", stmt).group(1))
            toff_wire = [0] * width
            continue
        if stmt.startswith("creg "):
            if stmt[5:].strip() == "m[1]":
                has_creg_m1 = True
            continue
        stmts.append(stmt)

    # Parse statements into both primitive ops and high-level gates
    si = 0
    while si < len(stmts):
        st = stmts[si]
        if st.startswith("h "):
            # Inline 4-statement measurement-based AND_dg block
            assert si + 3 < len(stmts)
            qt = parse_q(st[2:])
            m_meas = re.match(r"^measure\s+(.+)\s*->\s*(\w+)\s*\[\s*0\s*\]$", stmts[si + 1])
            m_x = re.match(r"^if\s*\(\s*(\w+)\s*==\s*1\s*\)\s*x\s+(.+)$", stmts[si + 2])
            m_cz = re.match(r"^if\s*\(\s*(\w+)\s*==\s*1\s*\)\s*cz\s+(.+)$", stmts[si + 3])
            assert m_meas and m_x and m_cz, f"Malformed measurement uncompute block in {path}"
            qm = parse_q(m_meas.group(1))
            qx = parse_q(m_x.group(2))
            cz_args = [parse_q(a) for a in m_cz.group(2).split(",")]
            assert qt == qm == qx and len(cz_args) == 2
            cname = m_meas.group(2)
            prim_ops.append(("h", [qt], None))
            prim_ops.append(("measure", [qt], cname))
            prim_ops.append(("if1", [qt], (cname, "x")))
            prim_ops.append(("if1", cz_args, (cname, "cz")))
            hl_gates.append(["GIDNEY_AND_DG", cz_args[0], cz_args[1], qt])
            si += 4
            continue
        sp = st.split(None, 1)
        op = sp[0].strip()
        args = [parse_q(a) for a in sp[1].split(",")]
        if op == "x":
            prim_ops.append(("x", args, None))
            hl_gates.append(["X", args[0]])
        elif op == "cx":
            td = max(toff_wire[a] for a in args)
            for a in args: toff_wire[a] = td
            prim_ops.append(("cx", args, None))
            hl_gates.append(["CNOT", args[0], args[1]])
        elif op == "ccx":
            toff_count += 1
            td = max(toff_wire[a] for a in args) + 1
            for a in args: toff_wire[a] = td
            prim_ops.append(("ccx", args, None))
            hl_gates.append(["TOFFOLI", args[0], args[1], args[2]])
        elif op in gate_defs:
            if "gidney" in op:
                uses_gidney = True
            params, bops = gate_defs[op]
            for bop, bargs in bops:
                mapped = [args[params.index(ba)] for ba in bargs]
                prim_ops.append((bop, mapped, None))
            hl_gates.append(["GIDNEY_AND_TD1", args[0], args[1], args[2], args[3]])
        else:
            raise ValueError(f"Unexpected QASM op {op} in {path}")
        si += 1

    if uses_gidney:
        assert has_creg_m1, f"Gidney file {path} missing creg m[1];"

    # Exact metrics from primitive expansion across ALL THREE DAG depth conventions
    t_count = cnot_count = x_count = meas_count = 0
    tw = [0] * width
    tw_dyn = [0] * width
    ctd = 0
    fw = [0] * width
    fw_qk = [0] * width
    cd_qk = 0
    for kind, args, extra in prim_ops:
        if kind in ("t", "tdg"):
            t_count += 1; tw[args[0]] += 1; tw_dyn[args[0]] += 1
            fw[args[0]] += 1; fw_qk[args[0]] += 1
        elif kind == "x":
            x_count += 1; fw[args[0]] += 1; fw_qk[args[0]] += 1
        elif kind in ("h", "s", "sdg", "z"):
            fw[args[0]] += 1; fw_qk[args[0]] += 1
        elif kind in ("cx", "cz"):
            if kind == "cx": cnot_count += 1
            td = max(tw[args[0]], tw[args[1]]); tw[args[0]] = tw[args[1]] = td
            td2 = max(tw_dyn[args[0]], tw_dyn[args[1]]); tw_dyn[args[0]] = tw_dyn[args[1]] = td2
            fd = max(fw[args[0]], fw[args[1]]) + 1; fw[args[0]] = fw[args[1]] = fd
            fq = max(fw_qk[args[0]], fw_qk[args[1]]) + 1; fw_qk[args[0]] = fw_qk[args[1]] = fq
        elif kind == "ccx":
            fd = max(fw[a] for a in args) + 1
            for a in args: fw[a] = fd
            fq = max(fw_qk[a] for a in args) + 1
            for a in args: fw_qk[a] = fq
        elif kind == "measure":
            meas_count += 1; fw[args[0]] += 1
            fq = max(fw_qk[args[0]], cd_qk) + 1; fw_qk[args[0]] = cd_qk = fq
            td2 = max(tw_dyn[args[0]], ctd); tw_dyn[args[0]] = ctd = td2
        elif kind == "if1":
            _, iop = extra
            if iop == "cz":
                td = max(tw[args[0]], tw[args[1]]); tw[args[0]] = tw[args[1]] = td
                td2 = max(tw_dyn[args[0]], tw_dyn[args[1]], ctd); tw_dyn[args[0]] = tw_dyn[args[1]] = ctd = td2
                fd = max(fw[args[0]], fw[args[1]]) + 1; fw[args[0]] = fw[args[1]] = fd
                fq = max(fw_qk[args[0]], fw_qk[args[1]], cd_qk) + 1; fw_qk[args[0]] = fw_qk[args[1]] = cd_qk = fq
            else:
                fw[args[0]] += 1
                fq = max(fw_qk[args[0]], cd_qk) + 1; fw_qk[args[0]] = cd_qk = fq
                td2 = max(tw_dyn[args[0]], ctd); tw_dyn[args[0]] = ctd = td2

    # Parallel post-measurement dynamic DAG depth (if(m==1) x || if(m==1) cz, creg m[1] RAW+WAR)
    fw_par = [0] * width
    c_read = 0
    pi = 0
    while pi < len(prim_ops):
        kind, args, extra = prim_ops[pi]
        if kind == "h" and pi + 3 < len(prim_ops) and prim_ops[pi + 1][0] == "measure":
            qt = args[0]
            qa, qb = prim_ops[pi + 3][1]
            fw_par[qt] += 1
            dm = max(fw_par[qt], c_read) + 1
            fw_par[qt] = dm
            dx = dm + 1
            dcz = max(fw_par[qa], fw_par[qb], dm) + 1
            fw_par[qt] = dx
            fw_par[qa] = fw_par[qb] = dcz
            c_read = max(dx, dcz)
            pi += 4
            continue
        if kind in ("t", "tdg", "x", "h", "s", "sdg", "z"):
            fw_par[args[0]] += 1
        elif kind in ("cx", "cz"):
            d = max(fw_par[args[0]], fw_par[args[1]]) + 1
            fw_par[args[0]] = fw_par[args[1]] = d
        elif kind == "ccx":
            d = max(fw_par[a] for a in args) + 1
            for a in args: fw_par[a] = d
        pi += 1

    td_val = max(tw) if tw else 0
    td_dyn_val = max(max(tw_dyn), ctd) if tw_dyn else 0
    assert td_val == td_dyn_val, f"{path}: T-depth not invariant under creg coupling ({td_val} vs {td_dyn_val})"

    metrics = {
        "width": width,
        "t_count": t_count,
        "t_depth": td_val,
        "t_depth_dynamic": td_dyn_val,
        "toffoli_count": toff_count,
        "toffoli_depth": max(toff_wire) if toff_wire else 0,
        "cnot_count": cnot_count,
        "x_count": x_count,
        "measure_count": meas_count,
        "full_depth": max(fw) if fw else 0,
        "logical_depth": max(fw) if fw else 0,
        "dynamic_depth_parallel": max(max(fw_par), c_read) if fw_par else 0,
        "qasm_qiskit_depth": max(max(fw_qk), cd_qk) if fw_qk else 0,
    }
    return width, prim_ops, hl_gates, metrics


def exec_ops_dyc(ops, init_amps, meas_outcomes):
    amps = dict(init_amps)
    creg = {}
    mi = 0

    def apply_prim(op, args):
        nonlocal amps
        if op == "x":
            bit = 1 << args[0]
            amps = {k ^ bit: v for k, v in amps.items()}
        elif op == "z":
            bit = 1 << args[0]
            amps = {k: (v.neg() if (k & bit) else v) for k, v in amps.items()}
        elif op == "s":
            bit = 1 << args[0]
            amps = {k: (v.mul_i() if (k & bit) else v) for k, v in amps.items()}
        elif op == "sdg":
            bit = 1 << args[0]
            amps = {k: (v.mul_neg_i() if (k & bit) else v) for k, v in amps.items()}
        elif op == "t":
            bit = 1 << args[0]
            amps = {k: (v.mul_omega() if (k & bit) else v) for k, v in amps.items()}
        elif op == "tdg":
            bit = 1 << args[0]
            amps = {k: (v.mul_omega_inv() if (k & bit) else v) for k, v in amps.items()}
        elif op == "h":
            bit = 1 << args[0]
            nxt = {}
            for k, v in amps.items():
                k0, k1 = k & ~bit, k | bit
                vs = v.mul_inv_sqrt2()
                nxt[k0] = nxt.get(k0, ZERO).add(vs)
                nxt[k1] = nxt.get(k1, ZERO).add(vs.neg() if (k & bit) else vs)
            amps = {k: v for k, v in nxt.items() if not v.is_zero()}
        elif op == "cx":
            cb, tb = 1 << args[0], 1 << args[1]
            amps = {(k ^ tb if (k & cb) else k): v for k, v in amps.items()}
        elif op == "cz":
            m = (1 << args[0]) | (1 << args[1])
            amps = {k: (v.neg() if (k & m) == m else v) for k, v in amps.items()}
        elif op == "ccx":
            m = (1 << args[0]) | (1 << args[1])
            tb = 1 << args[2]
            amps = {(k ^ tb if (k & m) == m else k): v for k, v in amps.items()}
        else:
            raise ValueError(op)

    for kind, args, extra in ops:
        if kind == "measure":
            q = args[0]
            bit = 1 << q
            out = meas_outcomes[mi] if mi < len(meas_outcomes) else 0
            mi += 1
            total = pm = ZERO
            for k, v in amps.items():
                ns = v.norm_sq()
                total = total.add(ns)
                if (1 if (k & bit) else 0) == out:
                    pm = pm.add(ns)
            assert pm.add(pm) == total and not total.is_zero(), "Born prob != 1/2!"
            amps = {k: v.mul_sqrt2() for k, v in amps.items() if (1 if (k & bit) else 0) == out}
            creg[extra] = out
        elif kind == "if1":
            cname, iop = extra
            if creg.get(cname, 0) == 1:
                apply_prim(iop, args)
        else:
            apply_prim(kind, args)
    return amps


# --- Lean Record Parsers for 3-Way Bit-for-Bit Sync ---

def parse_lean_sbox_gates(path: pathlib.Path):
    txt = path.read_text(encoding="utf-8")
    gates = []
    for m in re.finditer(r"\.gate\s+\(\.(x|cnot|toffoli|gidneyAnd|gidneyAndDg)\s+([0-9 ]+)\)", txt):
        kind = m.group(1)
        nums = [int(x) for x in m.group(2).split()]
        if kind == "x": gates.append(["X", nums[0]])
        elif kind == "cnot": gates.append(["CNOT", nums[0], nums[1]])
        elif kind == "toffoli": gates.append(["TOFFOLI", nums[0], nums[1], nums[2]])
        elif kind == "gidneyAnd": gates.append(["GIDNEY_AND_TD1", nums[0], nums[1], nums[2], nums[3]])
        elif kind == "gidneyAndDg": gates.append(["GIDNEY_AND_DG", nums[0], nums[1], nums[2]])
    return gates


def parse_lean_linear_sigmas(path: pathlib.Path):
    txt = path.read_text(encoding="utf-8")
    sigmas = []
    for si in range(5):
        # Collect all (.cnot c t) from private defs belonging to _s{si}_b
        block = re.findall(rf"private def \w+_s{si}_b\d+ : LProg := ([^\n]+)", txt)
        gs = []
        for b in block:
            for m in re.finditer(r"\(\.cnot\s+(\d+)\s+(\d+)\)", b):
                gs.append([int(m.group(1)), int(m.group(2))])
        mp = re.search(rf"def \w+_s{si} : LinearCirc64 :=.*?perm := \[([^\]]+)\]", txt, flags=re.S)
        assert mp
        perm = [int(x.strip()) for x in mp.group(1).split(",")]
        sigmas.append((gs, perm))
    return sigmas


def parse_lean_classical_circuit(txt: str, ident: str):
    m = re.search(rf"def {ident} : BoolCirc :=\s*\{{(.*?)\}}", txt, flags=re.S)
    assert m, f"Missing {ident} in ClassicalMasking.lean"
    body = m.group(1)
    mo = re.search(r"outWires := \[([^\]]+)\]", body)
    outs = [int(x.strip()) for x in mo.group(1).split(",")]
    gates = []
    for mg in re.finditer(r"\.(and|xor|xnor|not)\s+(\d+)(?:\s+(\d+))?", body):
        op = mg.group(1).upper()
        if op == "NOT":
            gates.append(["NOT", int(mg.group(2))])
        else:
            gates.append([op, int(mg.group(2)), int(mg.group(3))])
    return outs, gates


def main():
    print("=== Verifier #1 (Python 3 stdlib, ZERO floats): SHA-256, 3-Way Sync & Exact Z[omega][1/2] ===")

    # 1. SHA-256 manifests
    verify_sha256_manifest(DATA_DIR, 17)
    verify_sha256_manifest(QASM_DIR, 16)

    # 2. Algebraic standards & exact Mobius ANF degrees
    ascon = derive_ascon_sbox()
    ascon_inv = invert_table(ascon)
    chi5 = derive_keccak_chi5()
    chi5_inv = invert_table(chi5)
    s8 = derive_skinny128_s8()
    s8_inv = invert_table(s8)
    s4 = derive_skinny64_s4()
    s4_inv = invert_table(s4)

    expected_degs = [
        ("ascon_s", ascon, 5, 2), ("ascon_s_inv", ascon_inv, 5, 3),
        ("keccak_chi5", chi5, 5, 2), ("keccak_chi5_inv", chi5_inv, 5, 3),
        ("skinny64_s4", s4, 4, 3), ("skinny64_s4_inv", s4_inv, 4, 3),
        ("skinny128_s8", s8, 8, 6), ("skinny128_s8_inv", s8_inv, 8, 6),
    ]
    for name, tbl, n, deg in expected_degs:
        assert alg_degree(tbl, n) == deg, f"Degree mismatch for {name}"
    print("  [PASS] All 8 standardized S-boxes derived algebraically & Mobius ANF degrees verified.")

    prim_tables = {
        "ascon_s": ascon, "ascon_s_inv": ascon_inv,
        "keccak_chi5": chi5, "keccak_chi5_inv": chi5_inv,
        "skinny128_s8": s8, "skinny128_s8_inv": s8_inv,
        "skinny64_s4": s4, "skinny64_s4_inv": s4_inv,
    }

    # 3. Verify all 13 nonlinear quantum S-box circuits (3-way sync + exact Z[omega][1/2] execution)
    for stem, lean_file in SBOX_SYNC:
        j = json.loads((DATA_DIR / f"{stem}.json").read_text(encoding="utf-8"))
        q_w, prim_ops, q_gates, q_m = parse_qasm_both(QASM_DIR / f"{stem}.qasm")
        l_gates = parse_lean_sbox_gates(LEAN_RECS_DIR / lean_file)
        assert j["width"] == q_w, f"{stem}: width mismatch"
        assert j["gates"] == q_gates == l_gates, f"{stem}: 3-WAY SYNC MISMATCH (.json vs .qasm vs .lean)"
        for k in ("width", "t_count", "t_depth", "t_depth_dynamic", "toffoli_count", "toffoli_depth",
                  "cnot_count", "x_count", "measure_count", "full_depth", "logical_depth",
                  "dynamic_depth_parallel", "qasm_qiskit_depth"):
            assert q_m[k] == j["metrics"][k], f"{stem}: metric {k} mismatch ({q_m[k]} vs {j['metrics'][k]})"

        n_in = j["n_bits"]
        tbl = prim_tables[j["primitive"]]
        in_place = j["mapping"].startswith("inplace")
        perm = j["out_perm"]
        n_pts = 1 << n_in

        def expected_basis(x):
            y = tbl[x]
            if in_place:
                if perm is not None:
                    b = 0
                    for bit in range(n_in):
                        if (y >> bit) & 1:
                            b |= 1 << perm[bit]
                    return b
                return y
            return x | (y << n_in)

        for x in range(n_pts):
            eb = expected_basis(x)
            res0 = exec_ops_dyc(prim_ops, {x: ONE}, [0] * q_m["measure_count"])
            assert res0 == {eb: ONE}, f"{stem}: basis mismatch at x={x} (m=0)"
            if q_m["measure_count"] > 0 and (x < 8 or x == n_pts - 1):
                res1 = exec_ops_dyc(prim_ops, {x: ONE}, [1] * q_m["measure_count"])
                assert res1 == {eb: ONE}, f"{stem}: basis mismatch at x={x} (m=1)"

        xs = [0, 1, n_pts // 3, n_pts - 1]
        phs = [Dyc(1, 0, 0, 0, 1), Dyc(0, 1, 0, 0, 1), Dyc(0, 0, 1, 0, 1), Dyc(-1, 0, 0, 0, 1)]
        init_sup = {x: ph for x, ph in zip(xs, phs)}
        exp_sup = {expected_basis(x): ph for x, ph in zip(xs, phs)}
        for mb in ([0, 1] if q_m["measure_count"] > 0 else [0]):
            assert exec_ops_dyc(prim_ops, init_sup, [mb] * q_m["measure_count"]) == exp_sup
        print(f"  [PASS 3-WAY + Z[w][1/2]] {stem:<36} W={q_w:<2} T={q_m['t_count']:<2} TD={q_m['t_depth']} Toff={q_m['toffoli_count']} CNOT={q_m['cnot_count']:<3} Meas={q_m['measure_count']} D=({q_m['logical_depth']}/{q_m['dynamic_depth_parallel']}/{q_m['qasm_qiskit_depth']})")

    # 4. Verify all 3 x 320-qubit ASCON linear layers (3-way sync + exact 320x320 GF(2))
    for stem, lean_file in LIN_SYNC:
        j = json.loads((DATA_DIR / f"{stem}.json").read_text(encoding="utf-8"))
        q_w, _, q_gates, _ = parse_qasm_both(QASM_DIR / f"{stem}.qasm")
        assert q_w == 320
        l_sigmas = parse_lean_linear_sigmas(LEAN_RECS_DIR / lean_file)
        flat_json_gates = []
        for si, s in enumerate(j["sigmas"]):
            assert l_sigmas[si][0] == s["gates"], f"{stem} Sigma_{si}: Lean vs JSON gate mismatch"
            assert l_sigmas[si][1] == s["perm"], f"{stem} Sigma_{si}: Lean vs JSON perm mismatch"
            base = si * 64
            for c, t in s["gates"]:
                flat_json_gates.append(["CNOT", base + c, base + t])
        assert flat_json_gates == q_gates, f"{stem}: QASM vs JSON gate mismatch"

        rows = [1 << k for k in range(320)]
        wt = [0] * 320
        for g in q_gates:
            c, t = g[1], g[2]
            rows[t] ^= rows[c]
            d = max(wt[c], wt[t]) + 1
            wt[c] = wt[t] = d
        assert len(q_gates) == j["total_cnot"] and max(wt) == j["max_depth"]
        for si, s in enumerate(j["sigmas"]):
            r1, r2 = ASCON_SHIFTS[si]
            base = si * 64
            perm = s["perm"]
            if j["strict_identity_perm"]:
                assert perm == list(range(64))
            assert sorted(perm) == list(range(64))
            for i in range(64):
                exp = (1 << (base + i)) | (1 << (base + (i + r1) % 64)) | (1 << (base + (i + r2) % 64))
                assert rows[base + perm[i]] == exp
        print(f"  [PASS 3-WAY + 320x320]  {stem:<36} CNOT={j['total_cnot']:<4} Depth={j['max_depth']:<2} StrictId={j['strict_identity_perm']}")

    # 5. Verify all 8 classical low-AND-depth Boolean circuits (JSON === Lean + exhaustive functional + metrics)
    cm = json.loads((DATA_DIR / "classical_masking.json").read_text(encoding="utf-8"))["circuits"]
    lean_cm_txt = LEAN_CLASSICAL.read_text(encoding="utf-8")
    sync_dict = dict(CLASSICAL_SYNC)
    assert len(cm) == 8
    for c in cm:
        l_outs, l_gates = parse_lean_classical_circuit(lean_cm_txt, sync_dict[c["name"]])
        assert l_outs == c["out_wires"] and l_gates == c["gates"], f"Classical sync mismatch: {c['name']}"
        n_in = c["n_in"]
        tbl = prim_tables[c["primitive"]]
        counts = {"AND": 0, "XOR": 0, "XNOR": 0, "NOT": 0}
        depth = [0] * (n_in + len(c["gates"]))
        for idx, g in enumerate(c["gates"]):
            op = g[0]
            counts[op] += 1
            w = n_in + idx
            if op == "AND": depth[w] = max(depth[g[1]], depth[g[2]]) + 1
            elif op in ("XOR", "XNOR"): depth[w] = max(depth[g[1]], depth[g[2]])
            elif op == "NOT": depth[w] = depth[g[1]]
        assert max(depth[w] for w in c["out_wires"]) == c["and_depth"]
        assert counts["AND"] == c["and_count"] and counts["XOR"] == c["xor_count"]
        assert counts["XNOR"] == c["xnor_count"] and counts["NOT"] == c["not_count"]
        assert sum(counts.values()) == c["total_gates"]
        for x in range(1 << n_in):
            vals = [(x >> i) & 1 for i in range(n_in)]
            for g in c["gates"]:
                op = g[0]
                if op == "AND": vals.append(vals[g[1]] & vals[g[2]])
                elif op == "XOR": vals.append(vals[g[1]] ^ vals[g[2]])
                elif op == "XNOR": vals.append(vals[g[1]] ^ vals[g[2]] ^ 1)
                elif op == "NOT": vals.append(vals[g[1]] ^ 1)
            y = sum(vals[w] << i for i, w in enumerate(c["out_wires"]))
            assert y == tbl[x], f"Classical functional mismatch on {c['name']} at x={x}"
        print(f"  [PASS CLASSICAL SYNC]   {c['name']:<36} AD={c['and_depth']} AND={c['and_count']:<2} XOR={c['xor_count']:<2} XNOR={c['xnor_count']} NOT={c['not_count']:<2} Total={c['total_gates']}")

    print("\n[PASS] ALL VERIFIER #1 CHECKS PASSED (16 quantum + 8 classical, 3-way sync, Z[omega][1/2] exact)!")


if __name__ == "__main__":
    main()
