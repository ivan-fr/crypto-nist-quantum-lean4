# Formally Verified Quantum and Low-AND-Depth Circuits for NIST SP 800-232 ASCON, NIST FIPS 202 Keccak, and SKINNY in Pure-Kernel Lean 4

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Version:** `v1.1.0`  
**Contact:** `b.ivan.fr@gmail.com`  
**Toolchain:** Lean `4.37.0` (`leanprover/lean4:v4.37.0`), **zero Mathlib**, zero `sorry`, zero `native_decide`, zero compiler warnings  
**Audit Status:** **113 / 113** theorems in [`NistQuantum/Audit.lean`](NistQuantum/Audit.lean) verified strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`  
**Manuscript:** [`paper/NIST_Quantum_Sbox_Lean4.pdf`](paper/NIST_Quantum_Sbox_Lean4.pdf) (AMS article)

---

## Highlights

This repository provides a self-contained, 100% pure-kernel Lean 4.37.0 formalization, four genuinely decoupled zero-float verifiers, an automated 8-case C99 OpenQASM 2.0 negative test suite, and a standalone C99 exhaustive-bounds reproducer certifying **16 executable OpenQASM 2.0 quantum circuits** and **8 classical low-AND-depth Boolean circuits (masking-friendly algebraic decompositions)** across **NIST SP 800-232 (ASCON)**, **NIST FIPS 202 (SHA-3 / Keccak)**, and **Beierle et al. (CRYPTO 2016) SKINNY-128 & SKINNY-64** (lightweight tweakable block cipher family, core primitive of NIST LWC finalist Romulus).

1. **NIST SP 800-232 ASCON 320-Qubit In-Place Linear Diffusion (`Σ₀…Σ₄`, 0 ancillas)** — proved universally across **all $2^{64}$ inputs per word ($2^{320}$ states)** in Lean 4 via `linear64_eq_of_basis`:
   - **Min-CNOT (`ascon_linear_320_min_cnot`)**: **1,065 CNOTs**, depth **66** (−33.2% CNOTs, −44.5% depth vs. Roy et al., *IACR ePrint 2023/617*: 1,595 CNOTs, depth 119).
   - **Min-Depth (`ascon_linear_320_min_depth`)**: **1,163 CNOTs**, depth **24** (−27.1% CNOTs, −79.8% depth, **4.96× shallower**).
   - **Strict Identity Permutation $P = I$ (`ascon_linear_320_strict_id`)**: **1,367 CNOTs**, depth **55** (−14.3% CNOTs, −53.8% depth, **zero wire relabeling**).
2. **Model-Minimal AD=2 / TD=2, 8-AND Keccak $\chi_5^{-1}$ and ASCON $S^{-1}$**:
   - **8 ANDs** (−20% vs. standard 10-AND cyclic construction) at exact depth 2: Gidney $C_1$ circuits with **$T = 32$**, **$\mathrm{TD} = 2$**, **$W_{\mathrm{CT}} = 24$**, $\mathrm{TD} \times W_{\mathrm{CT}} = 48$, and 3 inline measurement-based $\mathrm{AND}^\dagger$ uncomputations.
   - Independently reproduced in `< 0.5 s` by [`c99/verify_exhaustive_bounds.c`](c99/verify_exhaustive_bounds.c): scanning all $\binom{155}{2} = 11{,}935$ rank-1 quadratic pairs yields **0** 7-AND solutions in the affine-factor Layer-2 model, and scanning all $\binom{155}{3} = 608{,}685$ triples yields exactly **25** 8-AND solutions.
3. **SKINNY-128 $S_8 / S_8^{-1}$ Algebraic Depth Collapse (AD=3, TD=3, and In-Place $W_{\mathrm{CT}} = 12$)**:
   - **Classical low-AND-depth Boolean circuits (masking-friendly algebraic decompositions) at model-minimal AD=3**: cutting multiplicative depth by **−25% (`AD = 4 → 3`, attaining $\lceil \log_2 6 \rceil = 3$)** vs. the primary specification Beierle et al. (*CRYPTO 2016*, `AD = 4`, `8 NOR, 8 XOR`) for just **`+2` nonlinear gates (`8 → 10` ANDs) and `+3` / `+2` XORs (`8 → 11 / 10`)**: **31 gates** (`10 AND, 11 XOR, 10 NOT`) for $S_8$, **30 gates** (`10 AND, 10 XOR, 10 NOT`) for $S_8^{-1}$, and **37 total gates** each in the NOT-free basis `{AND, XOR, XNOR}`.
   - **Quantum Clifford+$T$**: model-minimal **$\mathrm{TD} = 3$** ($T = 40$, $W_{\mathrm{CT}} = 24$, $\mathrm{TD}\times W_{\mathrm{CT}} = 72$) AND a **true in-place unitary** $|x, 0^4\rangle \mapsto |P(S_8(x)), 0^4\rangle$ with **$W_{\mathrm{CT}} = 12$**, **$T = 32$**, **$\mathrm{TD} = 4$**, **$\mathrm{TD}\times W_{\mathrm{CT}} = 48$**, and 8 inline measurement $\mathrm{AND}^\dagger$ uncomputations.
4. **0-Ancilla $W=5$ In-Place Keccak $\chi_5$ & ASCON $S$, Forward Gidney Trade-Offs, and SKINNY-64 $S_4/S_4^{-1}$**:
   - Exact **7-Toffoli** $W=5$ in-place circuits (0 CNOT for $\chi_5$, 6 CNOT for ASCON $S$), with [`c99/verify_exhaustive_bounds.c`](c99/verify_exhaustive_bounds.c) reproducing the exact bidirectional MITM proof over all **732,261** states reachable in $\le 3$ polarity-CCX gates (`1 / 120 / 9,940 / 722,200`) across all `120` output wire permutations (`0` solutions with $\le 6$ pure polarity-CCX gates; positive depth-7 self-test confirmed).
   - Strict **$\mathrm{TD} = 1$** ($W_{\mathrm{CT}} = 20$) and compact **$W_{\mathrm{CT}} = 12$** ($\mathrm{TD} = 3$) Gidney circuits, plus 4-AND **$\mathrm{TD} = 2$ / $\mathrm{AD} = 2$** SKINNY-64 $S_4$ ($W_{\mathrm{CT}} = 11$, cf. Bilgin et al. *CCDS 2015* / Rasoolzadeh) and $S_4^{-1}$ ($W_{\mathrm{CT}} = 12$).
5. **Exact Complex-Amplitude Quantum Semantics, Explicit Dynamic DAG Depths & Width-Unbounded Lower Bounds (Zero Mathlib)**:
   - Formalized over $\mathbb{Z}[\omega][1/2] = \mathbb{Z}[1/\sqrt{2}, i]$ in [`NistQuantum/QuantumSemantics.lean`](NistQuantum/QuantumSemantics.lean), proving zero-phase-error Clifford+$T$ decompositions for 7-$T$ Toffoli, 13-gate Gidney Fig. 4 AND, and the exact 17-gate 4-qubit $T$-depth-1 `gidney_and_td1` emitted verbatim in `qasm/*.qasm`, plus Born-rule $P(m)=1/2$ measurement invariance and phase-free $\mathrm{AND}^\dagger$ recovery.
   - Formalized all **three OpenQASM DAG depth conventions** in [`NistQuantum/QCircuit.lean`](NistQuantum/QCircuit.lean) (`fullDepth` qubit-only logical depth, `dynamicDepthParallel` parallel post-measurement classical fan-out with `creg m[1]` dependencies, and `qasmQiskitDepth` serialized `creg m[1]` matching Qiskit 2.6.3 `QuantumCircuit.depth()` bit-for-bit across all 16 circuits) together with strict $T$-depth invariance (`tDepthDynamic = tDepth`).
   - Formalized Boolean Möbius transform in [`NistQuantum/LowerBounds.lean`](NistQuantum/LowerBounds.lean), proving exact algebraic degrees and **width-unbounded** depth lower bounds (`∀ W ≥ n`) for all 8 S-boxes.

> **Scope Note (Hardware Latency & Side-Channel Security):** All reported circuit depths (`logical_depth`, `dynamic_depth_parallel`, `qasm_qiskit_depth`, and `T-depth`) are abstract/OpenQASM DAG depth conventions and **not** physical hardware wall-clock durations (which depend on architecture-specific magic-state distillation and classical decoding latencies). Likewise, formal verification of functional equivalence and multiplicative depth $\mathrm{AD}$ for our 8 classical low-AND-depth Boolean circuits does **not** by itself establish physical side-channel security (such as $d$-th order probing or glitch-extended PINI security), which depends on the concrete Boolean sharing scheme, fresh randomness placement, and hardware implementation.

---

## Certified Catalog

### All 16 Executable OpenQASM 2.0 Quantum Circuits (`qasm/*.qasm`, `data/*.json`, `NistQuantum/Records/*.lean`)

| # | Circuit ID | Primitive | Model | $W$ | $T$ | TD | Toffoli | CNOT | $X$ | Meas | TD×W | DAG Depth (`log / par / Qiskit`) |
|---:|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ascon_linear_320_min_cnot` | ASCON $\Sigma_0\dots\Sigma_4$ | In-place CNOT | 320 | 0 | 0 | 0 | **1,065** | 0 | 0 | — | `66 / 66 / 66` |
| 2 | `ascon_linear_320_min_depth` | ASCON $\Sigma_0\dots\Sigma_4$ | In-place CNOT | 320 | 0 | 0 | 0 | **1,163** | 0 | 0 | — | **`24 / 24 / 24`** |
| 3 | `ascon_linear_320_strict_id` | ASCON $\Sigma_0\dots\Sigma_4$ | Strict $P=I$ CNOT | 320 | 0 | 0 | 0 | **1,367** | 0 | 0 | — | `55 / 55 / 55` |
| 4 | `keccak_chi5_inv_gidney_c1_td2_8and` | Keccak $\chi_5^{-1}$ | Gidney $C_1$ | 24 | **32** | **2** | 0 | 176 | 10 | 3 | 48 | `55 / 59 / 61` |
| 5 | `ascon_sinv_gidney_c1_td2_8and` | ASCON $S^{-1}$ | Gidney $C_1$ | 24 | **32** | **2** | 0 | 185 | 12 | 3 | 48 | `59 / 63 / 65` |
| 6 | `keccak_chi5_inplace_w5_nct` | Keccak $\chi_5$ | In-place NCT | 5 | 0 | 7 | 7 | 0 | 12 | 0 | 35 | `11 / 11 / 11` |
| 7 | `ascon_s_inplace_w5_nct` | ASCON $S$ | In-place NCT | 5 | 0 | 7 | 7 | 6 | 13 | 0 | 35 | `14 / 14 / 14` |
| 8 | `keccak_chi5_gidney_c1_td1` | Keccak $\chi_5$ | Gidney $C_1$ | 20 | 20 | **1** | 0 | 65 | 10 | 0 | 20 | `16 / 16 / 16` |
| 9 | `keccak_chi5_gidney_c1_w12_td3` | Keccak $\chi_5$ | Gidney $C_1$ | 12 | 20 | 3 | 0 | 55 | 10 | 0 | 36 | `37 / 37 / 37` |
| 10 | `ascon_s_gidney_c1_td1` | ASCON $S$ | Gidney $C_1$ | 20 | 20 | **1** | 0 | 74 | 11 | 0 | 20 | `20 / 20 / 20` |
| 11 | `ascon_s_gidney_c1_w12_td3` | ASCON $S$ | Gidney $C_1$ | 12 | 20 | 3 | 0 | 64 | 11 | 0 | 36 | `39 / 39 / 39` |
| 12 | `skinny128_s8_gidney_c1_td3_10and` | SKINNY-128 $S_8$ | Gidney $C_1$ | 24 | **40** | **3** | 0 | 123 | 28 | 2 | 72 | `48 / 51 / 53` |
| 13 | `skinny128_s8_inplace_w12_gidney_td4` | SKINNY-128 $S_8$ | In-place Gidney | **12** | **32** | **4** | 0 | 88 | 32 | 8 | **48** | `72 / 81 / 89` |
| 14 | `skinny128_s8_inplace_w8_nct` | SKINNY-128 $S_8$ | In-place NCT | 8 | 0 | 4 | 8 | 0 | 32 | 0 | 32 | `11 / 11 / 11` |
| 15 | `skinny64_s4_gidney_c1_td2` | SKINNY-64 $S_4$ | Gidney $C_1$ | 11 | 16 | **2** | 0 | 48 | 14 | 0 | 22 | `30 / 30 / 30` |
| 16 | `skinny64_s4_inv_gidney_c1_td2` | SKINNY-64 $S_4^{-1}$ | Gidney $C_1$ | 12 | 16 | **2** | 0 | 56 | 12 | 0 | 24 | `30 / 30 / 30` |

### All 8 Classical Low-AND-Depth Boolean Circuits (`data/classical_masking.json`, `NistQuantum/ClassicalMasking.lean`)

Masking-friendly algebraic decompositions compared strictly against verified primary specifications:

| Primitive | Gate Basis | AD | NL (AND/NOR) | XOR | XNOR | NOT | Total | Comparison vs. Primary Baseline |
|---|---|---:|---:|---:|---:|---:|---:|---|
| SKINNY-128 $S_8$ (CRYPTO 2016) | `{NOR, XOR}` | 4 | 8 | 8 | 0 | 0 | 16 | Beierle et al. (CRYPTO 2016) primary spec |
| **SKINNY-128 $S_8$** | `{AND, XOR, NOT}` | **3** | **10** | **11** | 0 | 10 | **31** | `AD = 4 → 3` (−25%), `+2` NL, `+3` XOR |
| **SKINNY-128 $S_8$** | `{AND, XOR, XNOR}` | **3** | **10** | 20 | 7 | **0** | **37** | `AD = 4 → 3` (−25%), NOT-free basis |
| **SKINNY-128 $S_8^{-1}$** | `{AND, XOR, NOT}` | **3** | **10** | **10** | 0 | 10 | **30** | `AD = 4 → 3` (−25%), `+2` NL, `+2` XOR |
| **SKINNY-128 $S_8^{-1}$** | `{AND, XOR, XNOR}` | **3** | **10** | 19 | 8 | **0** | **37** | `AD = 4 → 3` (−25%), NOT-free basis |
| **Keccak $\chi_5^{-1}$** | `{AND, XOR, NOT}` | **2** | **8** | 23 | 0 | 4 | 35 | −2 AND (−20%) vs. std. 10-AND cyclic |
| **ASCON $S^{-1}$** | `{AND, XOR, NOT}` | **2** | **8** | 29 | 0 | 4 | 41 | −2 AND (−20%) vs. std. 10-AND cyclic |
| **SKINNY-64 $S_4$** | `{AND, XOR, NOT}` | **2** | **4** | 4 | 0 | 5 | 13 | `AD = 4 → 2` (−50%, 0 extra NL; cf. Bilgin et al. 2015) |
| **SKINNY-64 $S_4^{-1}$** | `{AND, XOR, NOT}` | **2** | **4** | 6 | 0 | 4 | 14 | `AD = 4 → 2` (−50%, 0 extra NL) |

---

## Independent 4-Way Zero-Float Verification + Exhaustive-Bounds Reproducer

All four verification chains read distinct source formats and derive every cryptographic specification algebraically from scratch with zero floating-point arithmetic:

### 1. Pure-Kernel Lean 4.37.0 (113 Audited Theorems, Zero Mathlib)
```bash
lake build
lake env lean NistQuantum/Audit.lean
```

### 2. Pure-Stdlib Julia (Directly parses `NistQuantum/Records/*.lean` & `ClassicalMasking.lean`, ZERO JSON)
```bash
julia --startup-file=no julia/verify_nist_quantum.jl
```

### 3. Strict C99 (Direct OpenQASM 2.0 Parser + 8-Case Negative Suite + Standalone Exhaustive-Bounds Reproducer)
```bash
gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_nist_quantum c99/verify_nist_quantum.c
./c99/verify_nist_quantum
python3 python/test_c99_negative.py

gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_exhaustive_bounds c99/verify_exhaustive_bounds.c
./c99/verify_exhaustive_bounds
```

### 4. Python 3 Stdlib (Verifies `data/*.json`, both `SHA256SUMS.txt` manifests, 3-way `.json ≡ .lean ≡ .qasm` sync, all 3 DAG depths, algebraic degrees & sparse $\mathbb{Z}[\omega][1/2]$ state vectors)
```bash
python3 python/verify_nist_quantum.py
```

---

## Repository Layout

- `NistQuantum/` — Pure-kernel Lean 4.37.0 library (zero Mathlib):
  - `Standards.lean` — Algebraic specs & invariant proofs for ASCON, Keccak, SKINNY-128, SKINNY-64
  - `Linear64.lean` — Universal `∀ x : BitVec 64` basis-reduction linearity theorem & depth-6 evaluator
  - `ClassicalMasking.lean` — Bit-sliced formal proofs for all 8 classical low-AND-depth Boolean circuits
  - `QCircuit.lean` — Gate semantics, strict `|0⟩`-target/auxiliary preconditions, all 3 OpenQASM DAG depth conventions & `tDepthDynamic`
  - `QuantumSemantics.lean` — Exact $\mathbb{Z}[\omega][1/2]$ complex semantics, 17-gate `gidney_and_td1` proof, Born-rule $P(m)=1/2$ proof, lifting theorems
  - `LowerBounds.lean` — Boolean Möbius transform, exact algebraic degrees, width-unbounded depth lower bounds
  - `Records/` — All 16 synchronized Lean 4 circuit records
  - `Main.lean` & `Audit.lean` — All 13 superposition theorems, all 13 dynamic-depth theorems, frontier summaries, and 113-theorem `#print axioms` audit
- `qasm/` — 16 100% executable standard OpenQASM 2.0 circuits (zero stub gates) + `SHA256SUMS.txt`
- `data/` — 16 quantum circuit JSONs + `classical_masking.json` + `SHA256SUMS.txt`
- `c99/` — Strict C99 OpenQASM 2.0 verifier (`verify_nist_quantum.c`) & standalone exhaustive-bounds reproducer (`verify_exhaustive_bounds.c`)
- `julia/`, `python/` — Decoupled zero-float Julia & Python verifiers + automated 8-case C99 negative test suite (`python/test_c99_negative.py`)
- `paper/` — AMS LaTeX manuscript (`NIST_Quantum_Sbox_Lean4.tex` & `.pdf`), figure generator (`generate_figures.py`), and 3 quantitative vector PDF plots
- `.github/workflows/ci.yml` — 5-job CI pipeline (`python`, `c99` + negative tests + exhaustive bounds, `julia`, `lean`, `paper`)

## License

MIT License — see [`LICENSE`](LICENSE).
