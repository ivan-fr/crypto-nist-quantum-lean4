#!/usr/bin/env julia
# Independent Decoupled Zero-Float Verifier #2 (Pure Julia stdlib, zero external packages, zero floats).
# DECOUPLED INPUT FORMAT: Parses NistQuantum/Records/*.lean & NistQuantum/ClassicalMasking.lean DIRECTLY
# (ZERO reads from data/*.json or qasm/*.qasm!).
# Independently derives ALL NIST SP 800-232 (ASCON S, S^-1, Sigma_0..Sigma_4), NIST FIPS 202
# (Keccak chi_5, chi_5^-1), and CRYPTO 2016 (SKINNY-128 S_8, S_8^-1 & SKINNY-64 S_4, S_4^-1)
# algebraically from scratch.
# Run: julia --startup-file=no julia/verify_nist_quantum.jl

const REPO_ROOT = dirname(@__DIR__)
const LEAN_RECS_DIR = joinpath(REPO_ROOT, "NistQuantum", "Records")
const LEAN_CLASSICAL = joinpath(REPO_ROOT, "NistQuantum", "ClassicalMasking.lean")

# --- 1. From-Scratch Algebraic Standard Derivations (Zero Lookup Tables) ---

function derive_ascon_sbox()::Vector{Int}
    tbl = Vector{Int}(undef, 32)
    for x in 0:31
        x0 = (x >> 4) & 1; x1 = (x >> 3) & 1; x2 = (x >> 2) & 1; x3 = (x >> 1) & 1; x4 = x & 1
        x0 = xor(x0, x4); x4 = xor(x4, x3); x2 = xor(x2, x1)
        t0 = xor(x0, 1) & x1
        t1 = xor(x1, 1) & x2
        t2 = xor(x2, 1) & x3
        t3 = xor(x3, 1) & x4
        t4 = xor(x4, 1) & x0
        x0 = xor(x0, t1); x1 = xor(x1, t2); x2 = xor(x2, t3); x3 = xor(x3, t4); x4 = xor(x4, t0)
        x1 = xor(x1, x0); x0 = xor(x0, x4); x3 = xor(x3, x2); x2 = xor(x2, 1)
        tbl[x + 1] = (x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4
    end
    @assert tbl[1:8] == [0x04, 0x0b, 0x1f, 0x14, 0x1a, 0x15, 0x09, 0x02]
    return tbl
end

function derive_keccak_chi5()::Vector{Int}
    tbl = Vector{Int}(undef, 32)
    for x in 0:31
        y = 0
        for i in 0:4
            yi = xor((x >> i) & 1, xor((x >> ((i + 1) % 5)) & 1, 1) & ((x >> ((i + 2) % 5)) & 1))
            y |= yi << i
        end
        tbl[x + 1] = y
    end
    return tbl
end

function derive_skinny128_s8()::Vector{Int}
    tbl = Vector{Int}(undef, 256)
    for x in 0:255
        b = [(x >> i) & 1 for i in 0:7]
        for r in 0:3
            b[5] = xor(b[5], xor(b[8] | b[7], 1))
            b[1] = xor(b[1], xor(b[4] | b[3], 1))
            if r < 3
                b = [b[6], b[4], b[1], b[5], b[7], b[8], b[2], b[3]]
            else
                b[2], b[3] = b[3], b[2]
            end
        end
        y = 0
        for i in 0:7
            y |= b[i + 1] << i
        end
        tbl[x + 1] = y
    end
    @assert tbl[1:8] == [0x65, 0x4c, 0x6a, 0x42, 0x4b, 0x63, 0x43, 0x6b]
    @assert tbl[256] == 0xff
    return tbl
end

function derive_skinny64_s4()::Vector{Int}
    tbl = Vector{Int}(undef, 16)
    for x in 0:15
        b = [(x >> i) & 1 for i in 0:3]
        for r in 0:3
            b[1] = xor(b[1], xor(b[4] | b[3], 1))
            if r < 3
                b = [b[4], b[1], b[2], b[3]]
            end
        end
        y = 0
        for i in 0:3
            y |= b[i + 1] << i
        end
        tbl[x + 1] = y
    end
    @assert tbl == [0xc, 6, 9, 0, 1, 0xa, 2, 0xb, 3, 8, 5, 0xd, 4, 0xe, 7, 0xf]
    return tbl
end

function invert_table(tbl::Vector{Int})::Vector{Int}
    inv = zeros(Int, length(tbl))
    for (i, v) in enumerate(tbl)
        inv[v + 1] = i - 1
    end
    @assert length(unique(tbl)) == length(tbl)
    return inv
end

# --- 2. Direct Lean 4 Record Parsers (Zero JSON!) ---

struct QGateRec
    op::Symbol
    a::Int
    b::Int
    c::Int
    d::Int
end

function parse_lean_qcircuit(path::String)
    txt = read(path, String)
    mw = match(r"width\s*:=\s*(\d+)", txt)
    @assert mw !== nothing "Missing width in $path"
    width = parse(Int, mw.captures[1])
    gates = QGateRec[]
    for m in eachmatch(r"\.gate\s+\(\.(x|cnot|toffoli|gidneyAnd|gidneyAndDg)\s+([0-9 ]+)\)", txt)
        op = Symbol(m.captures[1])
        ns = parse.(Int, split(strip(m.captures[2])))
        if op == :x
            push!(gates, QGateRec(op, ns[1], -1, -1, -1))
        elseif op == :cnot
            push!(gates, QGateRec(op, ns[1], ns[2], -1, -1))
        elseif op == :toffoli || op == :gidneyAndDg
            push!(gates, QGateRec(op, ns[1], ns[2], ns[3], -1))
        elseif op == :gidneyAnd
            push!(gates, QGateRec(op, ns[1], ns[2], ns[3], ns[4]))
        end
    end
    return width, gates
end

function step_cx!(dp::Vector{Int}, u::Int, v::Int)
    d = max(dp[u + 1], dp[v + 1]) + 1
    dp[u + 1] = d
    dp[v + 1] = d
end

function expand_gidney_and_depth!(dp::Vector{Int}, a::Int, b::Int, t::Int, aux::Int)
    dp[t + 1] += 1
    step_cx!(dp, t, aux)
    step_cx!(dp, a, t)
    step_cx!(dp, b, t)
    step_cx!(dp, t, a)
    step_cx!(dp, t, b)
    dp[aux + 1] += 1; dp[a + 1] += 1; dp[b + 1] += 1; dp[t + 1] += 1
    step_cx!(dp, t, a)
    step_cx!(dp, t, b)
    step_cx!(dp, b, t)
    step_cx!(dp, a, t)
    step_cx!(dp, t, aux)
    dp[t + 1] += 2
end

function verify_qcircuit(fname::String, n_in::Int, tbl::Vector{Int}, in_place::Bool,
                         out_perm::Union{Nothing, Vector{Int}},
                         exp_w::Int, exp_t::Int, exp_td::Int, exp_toff::Int, exp_cnot::Int, exp_meas::Int,
                         exp_dlog::Int, exp_dpar::Int, exp_dqk::Int)
    width, gates = parse_lean_qcircuit(joinpath(LEAN_RECS_DIR, fname))
    @assert width == exp_w "$fname: width $width != $exp_w"
    n_pts = 1 << n_in

    # Exhaustive basis simulation + strict |0> pre/postconditions
    for x in 0:(n_pts - 1)
        st = UInt32(x)
        for g in gates
            if g.op == :x
                st = xor(st, UInt32(1) << g.a)
            elseif g.op == :cnot
                if ((st >> g.a) & UInt32(1)) != 0
                    st = xor(st, UInt32(1) << g.b)
                end
            elseif g.op == :toffoli
                if (((st >> g.a) & UInt32(1)) & ((st >> g.b) & UInt32(1))) != 0
                    st = xor(st, UInt32(1) << g.c)
                end
            elseif g.op == :gidneyAnd
                @assert ((st >> g.c) & UInt32(1)) == 0 "$fname: AND target not |0> at x=$x"
                @assert ((st >> g.d) & UInt32(1)) == 0 "$fname: AND aux not |0> at x=$x"
                if (((st >> g.a) & UInt32(1)) & ((st >> g.b) & UInt32(1))) != 0
                    st = xor(st, UInt32(1) << g.c)
                end
            elseif g.op == :gidneyAndDg
                if (((st >> g.a) & UInt32(1)) & ((st >> g.b) & UInt32(1))) != 0
                    st = xor(st, UInt32(1) << g.c)
                end
                @assert ((st >> g.c) & UInt32(1)) == 0 "$fname: AND_dg target not uncomputed to |0> at x=$x"
            end
        end
        y = tbl[x + 1]
        exp_st = if in_place
            if out_perm !== nothing
                b = UInt32(0)
                for bit in 0:(n_in - 1)
                    if ((y >> bit) & 1) != 0
                        b |= UInt32(1) << out_perm[bit + 1]
                    end
                end
                b
            else
                UInt32(y)
            end
        else
            UInt32(x | (y << n_in))
        end
        @assert st == exp_st "$fname: state mismatch at x=$x: got $st, expected $exp_st"
    end

    # Exact metrics across all three DAG depth conventions + T-depth invariance
    tw = zeros(Int, width)
    tw_dyn = zeros(Int, width)
    ctd = 0
    toffw = zeros(Int, width)
    d_log = zeros(Int, width)
    d_par = zeros(Int, width); c_read = 0
    d_qk  = zeros(Int, width); c_qk = 0
    t_cnt = 0; toff_cnt = 0; cnot_cnt = 0; meas_cnt = 0
    for g in gates
        if g.op == :x
            d_log[g.a + 1] += 1
            d_par[g.a + 1] += 1
            d_qk[g.a + 1]  += 1
        elseif g.op == :cnot
            cnot_cnt += 1
            d = max(tw[g.a + 1], tw[g.b + 1]); tw[g.a + 1] = d; tw[g.b + 1] = d
            d2 = max(tw_dyn[g.a + 1], tw_dyn[g.b + 1]); tw_dyn[g.a + 1] = d2; tw_dyn[g.b + 1] = d2
            td = max(toffw[g.a + 1], toffw[g.b + 1]); toffw[g.a + 1] = td; toffw[g.b + 1] = td
            step_cx!(d_log, g.a, g.b)
            step_cx!(d_par, g.a, g.b)
            step_cx!(d_qk,  g.a, g.b)
        elseif g.op == :toffoli
            toff_cnt += 1
            td = max(toffw[g.a + 1], toffw[g.b + 1], toffw[g.c + 1]) + 1
            toffw[g.a + 1] = td; toffw[g.b + 1] = td; toffw[g.c + 1] = td
            for arr in (d_log, d_par, d_qk)
                m = max(arr[g.a + 1], arr[g.b + 1], arr[g.c + 1]) + 1
                arr[g.a + 1] = m; arr[g.b + 1] = m; arr[g.c + 1] = m
            end
        elseif g.op == :gidneyAnd
            t_cnt += 4
            cnot_cnt += 10
            d = max(tw[g.a + 1], tw[g.b + 1], tw[g.c + 1], tw[g.d + 1]) + 1
            tw[g.a + 1] = d; tw[g.b + 1] = d; tw[g.c + 1] = d; tw[g.d + 1] = d
            d2 = max(tw_dyn[g.a + 1], tw_dyn[g.b + 1], tw_dyn[g.c + 1], tw_dyn[g.d + 1]) + 1
            tw_dyn[g.a + 1] = d2; tw_dyn[g.b + 1] = d2; tw_dyn[g.c + 1] = d2; tw_dyn[g.d + 1] = d2
            expand_gidney_and_depth!(d_log, g.a, g.b, g.c, g.d)
            expand_gidney_and_depth!(d_par, g.a, g.b, g.c, g.d)
            expand_gidney_and_depth!(d_qk,  g.a, g.b, g.c, g.d)
        elseif g.op == :gidneyAndDg
            meas_cnt += 1
            d = max(tw[g.a + 1], tw[g.b + 1])
            tw[g.a + 1] = d; tw[g.b + 1] = d
            dm_td = max(tw_dyn[g.c + 1], ctd); tw_dyn[g.c + 1] = dm_td
            dcz_td = max(tw_dyn[g.a + 1], tw_dyn[g.b + 1], dm_td)
            tw_dyn[g.a + 1] = dcz_td; tw_dyn[g.b + 1] = dcz_td; ctd = dcz_td
            # Logical depth (qubit-only)
            d_log[g.c + 1] += 3
            step_cx!(d_log, g.a, g.b)
            # Parallel dynamic depth (x || cz, creg m[1] RAW+WAR)
            d_par[g.c + 1] += 1
            dm = max(d_par[g.c + 1], c_read) + 1
            dx = dm + 1
            dcz = max(d_par[g.a + 1], d_par[g.b + 1], dm) + 1
            d_par[g.c + 1] = dx; d_par[g.a + 1] = dcz; d_par[g.b + 1] = dcz
            c_read = max(dx, dcz)
            # Qiskit serialized depth on creg m[1]
            d_qk[g.c + 1] += 1
            dm_q = max(d_qk[g.c + 1], c_qk) + 1
            dx_q = dm_q + 1
            d_qk[g.c + 1] = dx_q
            dcz_q = max(d_qk[g.a + 1], d_qk[g.b + 1], dx_q) + 1
            d_qk[g.a + 1] = dcz_q; d_qk[g.b + 1] = dcz_q; c_qk = dcz_q
        end
    end
    td_eff = t_cnt > 0 ? maximum(tw) : maximum(toffw)
    if t_cnt > 0
        @assert maximum(tw) == max(maximum(tw_dyn), ctd) "$fname: T-depth not invariant under creg coupling!"
    end
    got_dlog = maximum(d_log)
    got_dpar = max(maximum(d_par), c_read)
    got_dqk  = max(maximum(d_qk),  c_qk)
    @assert t_cnt == exp_t && td_eff == exp_td && toff_cnt == exp_toff && cnot_cnt == exp_cnot && meas_cnt == exp_meas
    @assert got_dlog == exp_dlog && got_dpar == exp_dpar && got_dqk == exp_dqk "$fname: depth mismatch got=($got_dlog,$got_dpar,$got_dqk) exp=($exp_dlog,$exp_dpar,$exp_dqk)"
    println("  [PASS $(n_pts)/$(n_pts) LEAN] $(rpad(fname, 38)) W=$(lpad(width,2)) T=$(lpad(t_cnt,2)) TD=$(td_eff) Toff=$(toff_cnt) CNOT=$(lpad(cnot_cnt,3)) Meas=$(meas_cnt) D=($(got_dlog)/$(got_dpar)/$(got_dqk))")
    flush(stdout)
end

const ASCON_SHIFTS = [(19, 28), (61, 39), (1, 6), (10, 17), (7, 41)]

function verify_ascon_linear_lean(fname::String, exp_cnot::Int, exp_depth::Int, strict_id::Bool)
    txt = read(joinpath(LEAN_RECS_DIR, fname), String)
    total_cnot = 0
    max_depth = 0
    for si in 0:4
        # Parse all (.cnot c t) from private defs for sigma si
        r_def = Regex("private def \\w+_s$(si)_b\\d+ : LProg := ([^\\n]+)")
        rows = [UInt64(1) << i for i in 0:63]
        wt = zeros(Int, 64)
        cnot_cnt = 0
        for dm in eachmatch(r_def, txt)
            line = dm.captures[1]
            for gm in eachmatch(r"\(\.cnot\s+(\d+)\s+(\d+)\)", line)
                c = parse(Int, gm.captures[1])
                t = parse(Int, gm.captures[2])
                @assert 0 <= c < 64 && 0 <= t < 64 && c != t
                rows[t + 1] = xor(rows[t + 1], rows[c + 1])
                d = max(wt[c + 1], wt[t + 1]) + 1
                wt[c + 1] = d; wt[t + 1] = d
                cnot_cnt += 1
            end
        end
        mp = match(Regex("def \\w+_s$(si) : LinearCirc64 :=[\\s\\S]*?perm := \\[([^\\]]+)\\]"), txt)
        @assert mp !== nothing
        perm = parse.(Int, split(mp.captures[1], ","))
        @assert sort(perm) == collect(0:63)
        if strict_id
            @assert perm == collect(0:63) "$fname Sigma_$si not strict identity!"
        end
        r1, r2 = ASCON_SHIFTS[si + 1]
        for i in 0:63
            expected = (UInt64(1) << i) | (UInt64(1) << ((i + r1) % 64)) | (UInt64(1) << ((i + r2) % 64))
            actual = rows[perm[i + 1] + 1]
            @assert actual == expected "$fname Sigma_$si row $i mismatch"
        end
        total_cnot += cnot_cnt
        max_depth = max(max_depth, maximum(wt))
    end
    @assert total_cnot == exp_cnot && max_depth == exp_depth
    println("  [PASS 320x320 LEAN] $(rpad(fname, 33)) Total CNOT=$(lpad(total_cnot,4)) Depth=$(lpad(max_depth,2)) StrictId=$(strict_id)")
    flush(stdout)
end

function verify_classical_lean(txt::String, ident::String, n_in::Int, tbl::Vector{Int},
                               exp_ad::Int, exp_and::Int, exp_xor::Int, exp_xnor::Int, exp_not::Int)
    m = match(Regex("def $(ident) : BoolCirc :=\\s*\\{([\\s\\S]*?)\\}"), txt)
    @assert m !== nothing "Missing $ident"
    body = m.captures[1]
    mo = match(r"outWires := \[([^\]]+)\]", body)
    outs = parse.(Int, split(mo.captures[1], ","))
    gates = Tuple{Symbol, Int, Int}[]
    for gm in eachmatch(r"\.(and|xor|xnor|not)\s+(\d+)(?:\s+(\d+))?", body)
        op = Symbol(gm.captures[1])
        a = parse(Int, gm.captures[2])
        b = gm.captures[3] === nothing ? -1 : parse(Int, gm.captures[3])
        push!(gates, (op, a, b))
    end
    depth = zeros(Int, n_in + length(gates))
    c_and = 0; c_xor = 0; c_xnor = 0; c_not = 0
    for (idx, (op, a, b)) in enumerate(gates)
        w = n_in + idx
        if op == :and
            c_and += 1; depth[w] = max(depth[a + 1], depth[b + 1]) + 1
        elseif op == :xor
            c_xor += 1; depth[w] = max(depth[a + 1], depth[b + 1])
        elseif op == :xnor
            c_xnor += 1; depth[w] = max(depth[a + 1], depth[b + 1])
        elseif op == :not
            c_not += 1; depth[w] = depth[a + 1]
        end
    end
    ad = maximum(depth[w + 1] for w in outs)
    @assert ad == exp_ad && c_and == exp_and && c_xor == exp_xor && c_xnor == exp_xnor && c_not == exp_not
    for x in 0:((1 << n_in) - 1)
        vals = [(x >> i) & 1 for i in 0:(n_in - 1)]
        for (op, a, b) in gates
            if op == :and; push!(vals, vals[a + 1] & vals[b + 1])
            elseif op == :xor; push!(vals, xor(vals[a + 1], vals[b + 1]))
            elseif op == :xnor; push!(vals, xor(xor(vals[a + 1], vals[b + 1]), 1))
            elseif op == :not; push!(vals, xor(vals[a + 1], 1))
            end
        end
        y = 0
        for (i, w) in enumerate(outs)
            y |= vals[w + 1] << (i - 1)
        end
        @assert y == tbl[x + 1] "$ident mismatch at x=$x"
    end
    tot = c_and + c_xor + c_xnor + c_not
    println("  [PASS CLASSICAL]    $(rpad(ident, 33)) AD=$(ad) AND=$(lpad(c_and,2)) XOR=$(lpad(c_xor,2)) XNOR=$(c_xnor) NOT=$(lpad(c_not,2)) Total=$(tot)")
    flush(stdout)
end

function main()
    println("=== Verifier #2 (Pure Julia stdlib ← .lean directly, ZERO JSON, ZERO floats) ===")
    flush(stdout)
    ascon = derive_ascon_sbox()
    ascon_inv = invert_table(ascon)
    chi5 = derive_keccak_chi5()
    chi5_inv = invert_table(chi5)
    s8 = derive_skinny128_s8()
    s8_inv = invert_table(s8)
    s4 = derive_skinny64_s4()
    s4_inv = invert_table(s4)
    s8_perm = [2, 7, 6, 1, 3, 0, 4, 5]

    verify_qcircuit("KeccakChi5InplaceW5Nct.lean",        5, chi5,      true,  nothing, 5,  0,  7, 7, 0,   0, 11, 11, 11)
    verify_qcircuit("AsconSInplaceW5Nct.lean",            5, ascon,     true,  nothing, 5,  0,  7, 7, 6,   0, 14, 14, 14)
    verify_qcircuit("KeccakChi5GidneyC1TD1.lean",         5, chi5,      false, nothing, 20, 20, 1, 0, 65,  0, 16, 16, 16)
    verify_qcircuit("KeccakChi5GidneyC1W12TD3.lean",      5, chi5,      false, nothing, 12, 20, 3, 0, 55,  0, 37, 37, 37)
    verify_qcircuit("AsconSGidneyC1TD1.lean",             5, ascon,     false, nothing, 20, 20, 1, 0, 74,  0, 20, 20, 20)
    verify_qcircuit("AsconSGidneyC1W12TD3.lean",          5, ascon,     false, nothing, 12, 20, 3, 0, 64,  0, 39, 39, 39)
    verify_qcircuit("KeccakChi5InvGidneyC1TD2_8And.lean", 5, chi5_inv,  false, nothing, 24, 32, 2, 0, 176, 3, 55, 59, 61)
    verify_qcircuit("AsconSInvGidneyC1TD2_8And.lean",     5, ascon_inv, false, nothing, 24, 32, 2, 0, 185, 3, 59, 63, 65)
    verify_qcircuit("Skinny128S8InplaceW8Nct.lean",       8, s8,        true,  s8_perm, 8,  0,  4, 8, 0,   0, 11, 11, 11)
    verify_qcircuit("Skinny128S8InplaceW12GidneyTD4.lean",8, s8,        true,  s8_perm, 12, 32, 4, 0, 88,  8, 72, 81, 89)
    verify_qcircuit("Skinny128S8GidneyC1TD3_10And.lean",  8, s8,        false, nothing, 24, 40, 3, 0, 123, 2, 48, 51, 53)
    verify_qcircuit("Skinny64S4GidneyC1TD2.lean",         4, s4,        false, nothing, 11, 16, 2, 0, 48,  0, 30, 30, 30)
    verify_qcircuit("Skinny64S4InvGidneyC1TD2.lean",      4, s4_inv,    false, nothing, 12, 16, 2, 0, 56,  0, 30, 30, 30)

    verify_ascon_linear_lean("AsconLinear320MinCnot.lean",  1065, 66, false)
    verify_ascon_linear_lean("AsconLinear320MinDepth.lean", 1163, 24, false)
    verify_ascon_linear_lean("AsconLinear320StrictId.lean", 1367, 55, true)

    cm_txt = read(LEAN_CLASSICAL, String)
    verify_classical_lean(cm_txt, "skinny128S8MaskNot",     8, s8,        3, 10, 11, 0, 10)
    verify_classical_lean(cm_txt, "skinny128S8MaskXnor",    8, s8,        3, 10, 20, 7, 0)
    verify_classical_lean(cm_txt, "skinny128S8InvMaskNot",  8, s8_inv,    3, 10, 10, 0, 10)
    verify_classical_lean(cm_txt, "skinny128S8InvMaskXnor", 8, s8_inv,    3, 10, 19, 8, 0)
    verify_classical_lean(cm_txt, "keccakChi5InvMask",      5, chi5_inv,  2, 8,  23, 0, 4)
    verify_classical_lean(cm_txt, "asconSInvMask",          5, ascon_inv, 2, 8,  29, 0, 4)
    verify_classical_lean(cm_txt, "skinny64S4Mask",         4, s4,        2, 4,  4,  0, 5)
    verify_classical_lean(cm_txt, "skinny64S4InvMask",      4, s4_inv,    2, 4,  6,  0, 4)

    println("\n[PASS] ALL VERIFIER #2 (JULIA DIRECT-FROM-LEAN) CHECKS PASSED (16 quantum + 8 classical)!")
    flush(stdout)
end

main()
