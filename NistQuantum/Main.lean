import NistQuantum.QuantumSemantics
import NistQuantum.LowerBounds
import NistQuantum.ClassicalMasking
import NistQuantum.Records.KeccakChi5InplaceW5Nct
import NistQuantum.Records.AsconSInplaceW5Nct
import NistQuantum.Records.KeccakChi5GidneyC1TD1
import NistQuantum.Records.KeccakChi5GidneyC1W12TD3
import NistQuantum.Records.AsconSGidneyC1TD1
import NistQuantum.Records.AsconSGidneyC1W12TD3
import NistQuantum.Records.KeccakChi5InvGidneyC1TD2_8And
import NistQuantum.Records.AsconSInvGidneyC1TD2_8And
import NistQuantum.Records.Skinny128S8InplaceW8Nct
import NistQuantum.Records.Skinny128S8InplaceW12GidneyTD4
import NistQuantum.Records.Skinny128S8GidneyC1TD3_10And
import NistQuantum.Records.Skinny64S4GidneyC1TD2
import NistQuantum.Records.Skinny64S4InvGidneyC1TD2
import NistQuantum.Records.AsconLinear320MinCnot
import NistQuantum.Records.AsconLinear320MinDepth
import NistQuantum.Records.AsconLinear320StrictId

/-!
# Master Index of All 16 Quantum & 8 Classical Low-AND-Depth Circuits (v1.1.0)

Aggregates all pure-kernel Lean 4.37.0 theorems (zero Mathlib, zero `sorry`,
zero `native_decide`, strictly standard axioms across all 113 audited theorems):
1. Three 320-qubit NIST SP 800-232 ASCON in-place linear diffusion layers (`Σ₀..Σ₄`)
   universally verified across all $2^{64}$ inputs per word ($2^{320}$ states).
2. Thirteen nonlinear quantum S-box circuits across NIST FIPS 202 Keccak (`χ₅`, `χ₅⁻¹`),
   NIST SP 800-232 ASCON (`S`, `S⁻¹`), and Beierle et al. (CRYPTO 2016) SKINNY-128 (`S₈`)
   & SKINNY-64 (`S₄`, `S₄⁻¹`), each lifted to exact complex-amplitude superposition theorems over
   $\mathbb{Z}[\omega][1/2]$ with Born-rule $P(m) = 1/2$ measurement invariance and certified
   across all three OpenQASM DAG depth conventions (`fullDepth`, `dynamicDepthParallel`,
   `qasmQiskitDepth`) plus classical-register-coupled `tDepthDynamic` invariance.
3. Eight classical low-AND-depth Boolean circuits (masking-friendly algebraic decompositions,
   `AD = 2, 3`).
4. Exact algebraic degrees and width-unbounded depth lower bounds for all 8 S-boxes.
-/

namespace NistQuantum

/-! ### Full Complex-Amplitude Superposition Theorems (All 13 Nonlinear Quantum Circuits) -/

theorem keccakChi5InplaceW5Nct_quantum_superposition_exact (ms : List Bool) (ψ : QState 5)
    (hsupp : SupportedOn 5 (isInPlaceSubspace 5 5) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 5 keccakChi5InplaceW5Nct.prog.toList ms ψ (packInPlace 5 5 (keccakChi5Alg x)) = ψ (packInPlace 5 5 x)) ∧
    (∀ s' : BitVec 5, (∀ x : BitVec 5, s' ≠ packInPlace 5 5 (keccakChi5Alg x)) → evalGatesQuantum 5 keccakChi5InplaceW5Nct.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 5 keccakChi5InplaceW5Nct.prog.toList ms ψ :=
  liftInPlace_quantum 5 keccakChi5Alg keccakChi5InplaceW5Nct keccakChi5InplaceW5Nct_wf keccakChi5InplaceW5Nct_correct ms ψ hsupp

theorem asconSInplaceW5Nct_quantum_superposition_exact (ms : List Bool) (ψ : QState 5)
    (hsupp : SupportedOn 5 (isInPlaceSubspace 5 5) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 5 asconSInplaceW5Nct.prog.toList ms ψ (packInPlace 5 5 (asconSboxAlg x)) = ψ (packInPlace 5 5 x)) ∧
    (∀ s' : BitVec 5, (∀ x : BitVec 5, s' ≠ packInPlace 5 5 (asconSboxAlg x)) → evalGatesQuantum 5 asconSInplaceW5Nct.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 5 asconSInplaceW5Nct.prog.toList ms ψ :=
  liftInPlace_quantum 5 asconSboxAlg asconSInplaceW5Nct asconSInplaceW5Nct_wf asconSInplaceW5Nct_correct ms ψ hsupp

theorem keccakChi5GidneyC1TD1_quantum_superposition_exact (ms : List Bool) (ψ : QState 20)
    (hsupp : SupportedOn 20 (isC1Subspace 5 20) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 20 keccakChi5GidneyC1TD1.prog.toList ms ψ (packC1 5 20 x (keccakChi5Alg x)) = ψ (packC1 5 20 x 0#5)) ∧
    (∀ s' : BitVec 20, (∀ x : BitVec 5, s' ≠ packC1 5 20 x (keccakChi5Alg x)) → evalGatesQuantum 20 keccakChi5GidneyC1TD1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 20 keccakChi5GidneyC1TD1.prog.toList ms ψ :=
  liftC1_quantum 5 keccakChi5Alg keccakChi5GidneyC1TD1 keccakChi5GidneyC1TD1_wf keccakChi5GidneyC1TD1_correct ms ψ hsupp

theorem keccakChi5GidneyC1W12TD3_quantum_superposition_exact (ms : List Bool) (ψ : QState 12)
    (hsupp : SupportedOn 12 (isC1Subspace 5 12) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 12 keccakChi5GidneyC1W12TD3.prog.toList ms ψ (packC1 5 12 x (keccakChi5Alg x)) = ψ (packC1 5 12 x 0#5)) ∧
    (∀ s' : BitVec 12, (∀ x : BitVec 5, s' ≠ packC1 5 12 x (keccakChi5Alg x)) → evalGatesQuantum 12 keccakChi5GidneyC1W12TD3.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 12 keccakChi5GidneyC1W12TD3.prog.toList ms ψ :=
  liftC1_quantum 5 keccakChi5Alg keccakChi5GidneyC1W12TD3 keccakChi5GidneyC1W12TD3_wf keccakChi5GidneyC1W12TD3_correct ms ψ hsupp

theorem asconSGidneyC1TD1_quantum_superposition_exact (ms : List Bool) (ψ : QState 20)
    (hsupp : SupportedOn 20 (isC1Subspace 5 20) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 20 asconSGidneyC1TD1.prog.toList ms ψ (packC1 5 20 x (asconSboxAlg x)) = ψ (packC1 5 20 x 0#5)) ∧
    (∀ s' : BitVec 20, (∀ x : BitVec 5, s' ≠ packC1 5 20 x (asconSboxAlg x)) → evalGatesQuantum 20 asconSGidneyC1TD1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 20 asconSGidneyC1TD1.prog.toList ms ψ :=
  liftC1_quantum 5 asconSboxAlg asconSGidneyC1TD1 asconSGidneyC1TD1_wf asconSGidneyC1TD1_correct ms ψ hsupp

theorem asconSGidneyC1W12TD3_quantum_superposition_exact (ms : List Bool) (ψ : QState 12)
    (hsupp : SupportedOn 12 (isC1Subspace 5 12) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 12 asconSGidneyC1W12TD3.prog.toList ms ψ (packC1 5 12 x (asconSboxAlg x)) = ψ (packC1 5 12 x 0#5)) ∧
    (∀ s' : BitVec 12, (∀ x : BitVec 5, s' ≠ packC1 5 12 x (asconSboxAlg x)) → evalGatesQuantum 12 asconSGidneyC1W12TD3.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 12 asconSGidneyC1W12TD3.prog.toList ms ψ :=
  liftC1_quantum 5 asconSboxAlg asconSGidneyC1W12TD3 asconSGidneyC1W12TD3_wf asconSGidneyC1W12TD3_correct ms ψ hsupp

theorem keccakChi5InvGidneyC1TD2_8And_quantum_superposition_exact (ms : List Bool) (ψ : QState 24)
    (hsupp : SupportedOn 24 (isC1Subspace 5 24) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 24 keccakChi5InvGidneyC1TD2_8And.prog.toList ms ψ (packC1 5 24 x (keccakChi5Inv x)) = ψ (packC1 5 24 x 0#5)) ∧
    (∀ s' : BitVec 24, (∀ x : BitVec 5, s' ≠ packC1 5 24 x (keccakChi5Inv x)) → evalGatesQuantum 24 keccakChi5InvGidneyC1TD2_8And.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 24 keccakChi5InvGidneyC1TD2_8And.prog.toList ms ψ :=
  liftC1_quantum 5 keccakChi5Inv keccakChi5InvGidneyC1TD2_8And keccakChi5InvGidneyC1TD2_8And_wf keccakChi5InvGidneyC1TD2_8And_correct ms ψ hsupp

theorem asconSInvGidneyC1TD2_8And_quantum_superposition_exact (ms : List Bool) (ψ : QState 24)
    (hsupp : SupportedOn 24 (isC1Subspace 5 24) ψ) :
    (∀ x : BitVec 5, evalGatesQuantum 24 asconSInvGidneyC1TD2_8And.prog.toList ms ψ (packC1 5 24 x (asconSboxInv x)) = ψ (packC1 5 24 x 0#5)) ∧
    (∀ s' : BitVec 24, (∀ x : BitVec 5, s' ≠ packC1 5 24 x (asconSboxInv x)) → evalGatesQuantum 24 asconSInvGidneyC1TD2_8And.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 24 asconSInvGidneyC1TD2_8And.prog.toList ms ψ :=
  liftC1_quantum 5 asconSboxInv asconSInvGidneyC1TD2_8And asconSInvGidneyC1TD2_8And_wf asconSInvGidneyC1TD2_8And_correct ms ψ hsupp

theorem skinny128S8InplaceW8Nct_quantum_superposition_exact (ms : List Bool) (ψ : QState 8)
    (hsupp : SupportedOn 8 (isInPlaceSubspace 8 8) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 8 skinny128S8InplaceW8Nct.prog.toList ms ψ (packInPlace 8 8 ((fun x => skinny128OutPerm (skinny128S8Alg x)) x)) = ψ (packInPlace 8 8 x)) ∧
    (∀ s' : BitVec 8, (∀ x : BitVec 8, s' ≠ packInPlace 8 8 ((fun x => skinny128OutPerm (skinny128S8Alg x)) x)) → evalGatesQuantum 8 skinny128S8InplaceW8Nct.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 8 skinny128S8InplaceW8Nct.prog.toList ms ψ :=
  liftInPlace_quantum 8 (fun x => skinny128OutPerm (skinny128S8Alg x)) skinny128S8InplaceW8Nct skinny128S8InplaceW8Nct_wf skinny128S8InplaceW8Nct_correct ms ψ hsupp

theorem skinny128S8InplaceW12GidneyTD4_quantum_superposition_exact (ms : List Bool) (ψ : QState 12)
    (hsupp : SupportedOn 12 (isInPlaceSubspace 8 12) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 12 skinny128S8InplaceW12GidneyTD4.prog.toList ms ψ (packInPlace 8 12 ((fun x => skinny128OutPerm (skinny128S8Alg x)) x)) = ψ (packInPlace 8 12 x)) ∧
    (∀ s' : BitVec 12, (∀ x : BitVec 8, s' ≠ packInPlace 8 12 ((fun x => skinny128OutPerm (skinny128S8Alg x)) x)) → evalGatesQuantum 12 skinny128S8InplaceW12GidneyTD4.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 12 skinny128S8InplaceW12GidneyTD4.prog.toList ms ψ :=
  liftInPlace_quantum 8 (fun x => skinny128OutPerm (skinny128S8Alg x)) skinny128S8InplaceW12GidneyTD4 skinny128S8InplaceW12GidneyTD4_wf skinny128S8InplaceW12GidneyTD4_correct ms ψ hsupp

theorem skinny128S8GidneyC1TD3_10And_quantum_superposition_exact (ms : List Bool) (ψ : QState 24)
    (hsupp : SupportedOn 24 (isC1Subspace 8 24) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 24 skinny128S8GidneyC1TD3_10And.prog.toList ms ψ (packC1 8 24 x (skinny128S8Alg x)) = ψ (packC1 8 24 x 0#8)) ∧
    (∀ s' : BitVec 24, (∀ x : BitVec 8, s' ≠ packC1 8 24 x (skinny128S8Alg x)) → evalGatesQuantum 24 skinny128S8GidneyC1TD3_10And.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 24 skinny128S8GidneyC1TD3_10And.prog.toList ms ψ :=
  liftC1_quantum 8 skinny128S8Alg skinny128S8GidneyC1TD3_10And skinny128S8GidneyC1TD3_10And_wf skinny128S8GidneyC1TD3_10And_correct ms ψ hsupp

theorem skinny64S4GidneyC1TD2_quantum_superposition_exact (ms : List Bool) (ψ : QState 11)
    (hsupp : SupportedOn 11 (isC1Subspace 4 11) ψ) :
    (∀ x : BitVec 4, evalGatesQuantum 11 skinny64S4GidneyC1TD2.prog.toList ms ψ (packC1 4 11 x (skinny64S4Alg x)) = ψ (packC1 4 11 x 0#4)) ∧
    (∀ s' : BitVec 11, (∀ x : BitVec 4, s' ≠ packC1 4 11 x (skinny64S4Alg x)) → evalGatesQuantum 11 skinny64S4GidneyC1TD2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 11 skinny64S4GidneyC1TD2.prog.toList ms ψ :=
  liftC1_quantum 4 skinny64S4Alg skinny64S4GidneyC1TD2 skinny64S4GidneyC1TD2_wf skinny64S4GidneyC1TD2_correct ms ψ hsupp

theorem skinny64S4InvGidneyC1TD2_quantum_superposition_exact (ms : List Bool) (ψ : QState 12)
    (hsupp : SupportedOn 12 (isC1Subspace 4 12) ψ) :
    (∀ x : BitVec 4, evalGatesQuantum 12 skinny64S4InvGidneyC1TD2.prog.toList ms ψ (packC1 4 12 x (skinny64S4Inv x)) = ψ (packC1 4 12 x 0#4)) ∧
    (∀ s' : BitVec 12, (∀ x : BitVec 4, s' ≠ packC1 4 12 x (skinny64S4Inv x)) → evalGatesQuantum 12 skinny64S4InvGidneyC1TD2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 12 skinny64S4InvGidneyC1TD2.prog.toList ms ψ :=
  liftC1_quantum 4 skinny64S4Inv skinny64S4InvGidneyC1TD2 skinny64S4InvGidneyC1TD2_wf skinny64S4InvGidneyC1TD2_correct ms ψ hsupp

/-! ### Explicit Dynamic-Circuit & Qiskit-Matching OpenQASM DAG Depths (All 13 Nonlinear Circuits) -/

theorem keccakChi5InplaceW5Nct_dynamic_depth :
    keccakChi5InplaceW5Nct.fullDepth = 11 ∧
    keccakChi5InplaceW5Nct.dynamicDepthParallel = 11 ∧
    keccakChi5InplaceW5Nct.qasmQiskitDepth = 11 ∧
    keccakChi5InplaceW5Nct.tDepthDynamic = keccakChi5InplaceW5Nct.tDepth := by decide

theorem asconSInplaceW5Nct_dynamic_depth :
    asconSInplaceW5Nct.fullDepth = 14 ∧
    asconSInplaceW5Nct.dynamicDepthParallel = 14 ∧
    asconSInplaceW5Nct.qasmQiskitDepth = 14 ∧
    asconSInplaceW5Nct.tDepthDynamic = asconSInplaceW5Nct.tDepth := by decide

theorem keccakChi5GidneyC1TD1_dynamic_depth :
    keccakChi5GidneyC1TD1.fullDepth = 16 ∧
    keccakChi5GidneyC1TD1.dynamicDepthParallel = 16 ∧
    keccakChi5GidneyC1TD1.qasmQiskitDepth = 16 ∧
    keccakChi5GidneyC1TD1.tDepthDynamic = keccakChi5GidneyC1TD1.tDepth := by decide

theorem keccakChi5GidneyC1W12TD3_dynamic_depth :
    keccakChi5GidneyC1W12TD3.fullDepth = 37 ∧
    keccakChi5GidneyC1W12TD3.dynamicDepthParallel = 37 ∧
    keccakChi5GidneyC1W12TD3.qasmQiskitDepth = 37 ∧
    keccakChi5GidneyC1W12TD3.tDepthDynamic = keccakChi5GidneyC1W12TD3.tDepth := by decide

theorem asconSGidneyC1TD1_dynamic_depth :
    asconSGidneyC1TD1.fullDepth = 20 ∧
    asconSGidneyC1TD1.dynamicDepthParallel = 20 ∧
    asconSGidneyC1TD1.qasmQiskitDepth = 20 ∧
    asconSGidneyC1TD1.tDepthDynamic = asconSGidneyC1TD1.tDepth := by decide

theorem asconSGidneyC1W12TD3_dynamic_depth :
    asconSGidneyC1W12TD3.fullDepth = 39 ∧
    asconSGidneyC1W12TD3.dynamicDepthParallel = 39 ∧
    asconSGidneyC1W12TD3.qasmQiskitDepth = 39 ∧
    asconSGidneyC1W12TD3.tDepthDynamic = asconSGidneyC1W12TD3.tDepth := by decide

theorem keccakChi5InvGidneyC1TD2_8And_dynamic_depth :
    keccakChi5InvGidneyC1TD2_8And.fullDepth = 55 ∧
    keccakChi5InvGidneyC1TD2_8And.dynamicDepthParallel = 59 ∧
    keccakChi5InvGidneyC1TD2_8And.qasmQiskitDepth = 61 ∧
    keccakChi5InvGidneyC1TD2_8And.tDepthDynamic = keccakChi5InvGidneyC1TD2_8And.tDepth := by decide

theorem asconSInvGidneyC1TD2_8And_dynamic_depth :
    asconSInvGidneyC1TD2_8And.fullDepth = 59 ∧
    asconSInvGidneyC1TD2_8And.dynamicDepthParallel = 63 ∧
    asconSInvGidneyC1TD2_8And.qasmQiskitDepth = 65 ∧
    asconSInvGidneyC1TD2_8And.tDepthDynamic = asconSInvGidneyC1TD2_8And.tDepth := by decide

theorem skinny128S8InplaceW8Nct_dynamic_depth :
    skinny128S8InplaceW8Nct.fullDepth = 11 ∧
    skinny128S8InplaceW8Nct.dynamicDepthParallel = 11 ∧
    skinny128S8InplaceW8Nct.qasmQiskitDepth = 11 ∧
    skinny128S8InplaceW8Nct.tDepthDynamic = skinny128S8InplaceW8Nct.tDepth := by decide

theorem skinny128S8InplaceW12GidneyTD4_dynamic_depth :
    skinny128S8InplaceW12GidneyTD4.fullDepth = 72 ∧
    skinny128S8InplaceW12GidneyTD4.dynamicDepthParallel = 81 ∧
    skinny128S8InplaceW12GidneyTD4.qasmQiskitDepth = 89 ∧
    skinny128S8InplaceW12GidneyTD4.tDepthDynamic = skinny128S8InplaceW12GidneyTD4.tDepth := by decide

theorem skinny128S8GidneyC1TD3_10And_dynamic_depth :
    skinny128S8GidneyC1TD3_10And.fullDepth = 48 ∧
    skinny128S8GidneyC1TD3_10And.dynamicDepthParallel = 51 ∧
    skinny128S8GidneyC1TD3_10And.qasmQiskitDepth = 53 ∧
    skinny128S8GidneyC1TD3_10And.tDepthDynamic = skinny128S8GidneyC1TD3_10And.tDepth := by decide

theorem skinny64S4GidneyC1TD2_dynamic_depth :
    skinny64S4GidneyC1TD2.fullDepth = 30 ∧
    skinny64S4GidneyC1TD2.dynamicDepthParallel = 30 ∧
    skinny64S4GidneyC1TD2.qasmQiskitDepth = 30 ∧
    skinny64S4GidneyC1TD2.tDepthDynamic = skinny64S4GidneyC1TD2.tDepth := by decide

theorem skinny64S4InvGidneyC1TD2_dynamic_depth :
    skinny64S4InvGidneyC1TD2.fullDepth = 30 ∧
    skinny64S4InvGidneyC1TD2.dynamicDepthParallel = 30 ∧
    skinny64S4InvGidneyC1TD2.qasmQiskitDepth = 30 ∧
    skinny64S4InvGidneyC1TD2.tDepthDynamic = skinny64S4InvGidneyC1TD2.tDepth := by decide

/-! ### Master Frontier Summary Theorems -/

theorem ascon_linear_320_frontier_certified :
    (asconLinear320MinCnot.totalCnot = 1065 ∧ asconLinear320MinCnot.maxDepth = 66) ∧
    (asconLinear320MinDepth.totalCnot = 1163 ∧ asconLinear320MinDepth.maxDepth = 24) ∧
    (asconLinear320StrictId.totalCnot = 1367 ∧ asconLinear320StrictId.maxDepth = 55 ∧
     asconLinear320StrictId.isStrictIdentity = true) :=
  ⟨⟨asconLinear320MinCnot_metrics.2.2.1, asconLinear320MinCnot_metrics.2.2.2.1⟩,
   ⟨asconLinear320MinDepth_metrics.2.2.1, asconLinear320MinDepth_metrics.2.2.2.1⟩,
   ⟨asconLinear320StrictId_metrics.2.2.1, asconLinear320StrictId_metrics.2.2.2.1, asconLinear320StrictId_metrics.2.1⟩⟩

theorem keccak_ascon_quantum_frontier_certified :
    (keccakChi5InvGidneyC1TD2_8And.gidneyTCount = 32 ∧ keccakChi5InvGidneyC1TD2_8And.tDepth = 2 ∧ keccakChi5InvGidneyC1TD2_8And.width = 24) ∧
    (asconSInvGidneyC1TD2_8And.gidneyTCount = 32 ∧ asconSInvGidneyC1TD2_8And.tDepth = 2 ∧ asconSInvGidneyC1TD2_8And.width = 24) ∧
    (keccakChi5InplaceW5Nct.width = 5 ∧ keccakChi5InplaceW5Nct.countToffoli = 7 ∧ keccakChi5InplaceW5Nct.countPrimitiveCNOT = 0) ∧
    (asconSInplaceW5Nct.width = 5 ∧ asconSInplaceW5Nct.countToffoli = 7 ∧ asconSInplaceW5Nct.countPrimitiveCNOT = 6) :=
  ⟨⟨keccakChi5InvGidneyC1TD2_8And_metrics.2.1, keccakChi5InvGidneyC1TD2_8And_metrics.2.2.1, keccakChi5InvGidneyC1TD2_8And_metrics.1⟩,
   ⟨asconSInvGidneyC1TD2_8And_metrics.2.1, asconSInvGidneyC1TD2_8And_metrics.2.2.1, asconSInvGidneyC1TD2_8And_metrics.1⟩,
   ⟨keccakChi5InplaceW5Nct_metrics.1, keccakChi5InplaceW5Nct_metrics.2.2.2.1, keccakChi5InplaceW5Nct_metrics.2.2.2.2.2.2.2.1⟩,
   ⟨asconSInplaceW5Nct_metrics.1, asconSInplaceW5Nct_metrics.2.2.2.1, asconSInplaceW5Nct_metrics.2.2.2.2.2.2.2.1⟩⟩

theorem skinny_quantum_frontier_certified :
    (skinny128S8GidneyC1TD3_10And.width = 24 ∧ skinny128S8GidneyC1TD3_10And.gidneyTCount = 40 ∧ skinny128S8GidneyC1TD3_10And.tDepth = 3) ∧
    (skinny128S8InplaceW12GidneyTD4.width = 12 ∧ skinny128S8InplaceW12GidneyTD4.gidneyTCount = 32 ∧ skinny128S8InplaceW12GidneyTD4.tDepth = 4) ∧
    (skinny128S8InplaceW8Nct.width = 8 ∧ skinny128S8InplaceW8Nct.countToffoli = 8 ∧ skinny128S8InplaceW8Nct.toffoliDepth = 4) ∧
    (skinny64S4GidneyC1TD2.width = 11 ∧ skinny64S4GidneyC1TD2.gidneyTCount = 16 ∧ skinny64S4GidneyC1TD2.tDepth = 2) ∧
    (skinny64S4InvGidneyC1TD2.width = 12 ∧ skinny64S4InvGidneyC1TD2.gidneyTCount = 16 ∧ skinny64S4InvGidneyC1TD2.tDepth = 2) :=
  ⟨⟨skinny128S8GidneyC1TD3_10And_metrics.1, skinny128S8GidneyC1TD3_10And_metrics.2.1, skinny128S8GidneyC1TD3_10And_metrics.2.2.1⟩,
   ⟨skinny128S8InplaceW12GidneyTD4_metrics.1, skinny128S8InplaceW12GidneyTD4_metrics.2.1, skinny128S8InplaceW12GidneyTD4_metrics.2.2.1⟩,
   ⟨skinny128S8InplaceW8Nct_metrics.1, skinny128S8InplaceW8Nct_metrics.2.2.2.1, skinny128S8InplaceW8Nct_metrics.2.2.2.2.1⟩,
   ⟨skinny64S4GidneyC1TD2_metrics.1, skinny64S4GidneyC1TD2_metrics.2.1, skinny64S4GidneyC1TD2_metrics.2.2.1⟩,
   ⟨skinny64S4InvGidneyC1TD2_metrics.1, skinny64S4InvGidneyC1TD2_metrics.2.1, skinny64S4InvGidneyC1TD2_metrics.2.2.1⟩⟩

theorem classical_low_ad_masking_certified :
    (skinny128S8MaskNot.andDepth = 3 ∧ skinny128S8MaskNot.andCount = 10 ∧ skinny128S8MaskNot.totalGates = 31) ∧
    (skinny128S8MaskXnor.andDepth = 3 ∧ skinny128S8MaskXnor.andCount = 10 ∧ skinny128S8MaskXnor.totalGates = 37) ∧
    (skinny128S8InvMaskNot.andDepth = 3 ∧ skinny128S8InvMaskNot.andCount = 10 ∧ skinny128S8InvMaskNot.totalGates = 30) ∧
    (skinny128S8InvMaskXnor.andDepth = 3 ∧ skinny128S8InvMaskXnor.andCount = 10 ∧ skinny128S8InvMaskXnor.totalGates = 37) ∧
    (keccakChi5InvMask.andDepth = 2 ∧ keccakChi5InvMask.andCount = 8) ∧
    (asconSInvMask.andDepth = 2 ∧ asconSInvMask.andCount = 8) ∧
    (skinny64S4Mask.andDepth = 2 ∧ skinny64S4Mask.andCount = 4) ∧
    (skinny64S4InvMask.andDepth = 2 ∧ skinny64S4InvMask.andCount = 4) :=
  ⟨⟨skinny128S8MaskNot_correct.2.1, skinny128S8MaskNot_correct.2.2.1, skinny128S8MaskNot_correct.2.2.2.2.2.2.1⟩,
   ⟨skinny128S8MaskXnor_correct.2.1, skinny128S8MaskXnor_correct.2.2.1, skinny128S8MaskXnor_correct.2.2.2.2.2.2.1⟩,
   ⟨skinny128S8InvMaskNot_correct.2.1, skinny128S8InvMaskNot_correct.2.2.1, skinny128S8InvMaskNot_correct.2.2.2.2.2.2.1⟩,
   ⟨skinny128S8InvMaskXnor_correct.2.1, skinny128S8InvMaskXnor_correct.2.2.1, skinny128S8InvMaskXnor_correct.2.2.2.2.2.2.1⟩,
   ⟨keccakChi5InvMask_correct.2.1, keccakChi5InvMask_correct.2.2.1⟩,
   ⟨asconSInvMask_correct.2.1, asconSInvMask_correct.2.2.1⟩,
   ⟨skinny64S4Mask_correct.2.1, skinny64S4Mask_correct.2.2.1⟩,
   ⟨skinny64S4InvMask_correct.2.1, skinny64S4InvMask_correct.2.2.1⟩⟩

end NistQuantum
