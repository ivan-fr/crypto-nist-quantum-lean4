import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `keccak_chi5_gidney_c1_w12_td3`

- Primitive: `keccak_chi5`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `12`
- Synchronized bit-for-bit with `data/keccak_chi5_gidney_c1_w12_td3.json` and `qasm/keccak_chi5_gidney_c1_w12_td3.qasm`.
-/

namespace NistQuantum

private def keccakChi5GidneyC1W12TD3_b0 : QProg := (.seq (.seq (.seq (.gate (.x 1)) (.gate (.gidneyAnd 1 2 5 10))) (.seq (.gate (.x 1)) (.gate (.x 4)))) (.seq (.seq (.gate (.gidneyAnd 4 0 8 11)) (.gate (.x 4))) (.seq (.gate (.x 2)) (.gate (.gidneyAnd 2 3 6 10)))))
private def keccakChi5GidneyC1W12TD3_b1 : QProg := (.seq (.seq (.seq (.gate (.x 2)) (.gate (.x 0))) (.seq (.gate (.gidneyAnd 0 1 9 11)) (.gate (.x 0)))) (.seq (.seq (.gate (.x 3)) (.gate (.gidneyAnd 3 4 7 10))) (.seq (.gate (.x 3)) (.gate (.cnot 0 5)))))
private def keccakChi5GidneyC1W12TD3_b2 : QProg := (.seq (.seq (.gate (.cnot 1 6)) (.gate (.cnot 2 7))) (.seq (.gate (.cnot 3 8)) (.gate (.cnot 4 9))))

def keccakChi5GidneyC1W12TD3 : QCircuit :=
  { width := 12
    prog  := (.seq keccakChi5GidneyC1W12TD3_b0 (.seq keccakChi5GidneyC1W12TD3_b1 keccakChi5GidneyC1W12TD3_b2)) }

theorem keccakChi5GidneyC1W12TD3_wf : keccakChi5GidneyC1W12TD3.wf = true := by decide

theorem keccakChi5GidneyC1W12TD3_correct : ∀ x : BitVec 5,
    gidneyValidScalar 12 keccakChi5GidneyC1W12TD3.prog.toList (packC1 5 12 x 0#5) ∧
    evalGatesState 12 keccakChi5GidneyC1W12TD3.prog.toList (packC1 5 12 x 0#5) = packC1 5 12 x (keccakChi5Alg x) :=
  verifyC1_sound 5 keccakChi5Alg keccakChi5GidneyC1W12TD3 (by decide)

theorem keccakChi5GidneyC1W12TD3_metrics :
    keccakChi5GidneyC1W12TD3.width = 12 ∧
    keccakChi5GidneyC1W12TD3.gidneyTCount = 20 ∧
    keccakChi5GidneyC1W12TD3.tDepth = 3 ∧
    keccakChi5GidneyC1W12TD3.countToffoli = 0 ∧
    keccakChi5GidneyC1W12TD3.toffoliDepth = 3 ∧
    keccakChi5GidneyC1W12TD3.countAnd = 5 ∧
    keccakChi5GidneyC1W12TD3.countAndDg = 0 ∧
    keccakChi5GidneyC1W12TD3.countPrimitiveCNOT = 55 ∧
    keccakChi5GidneyC1W12TD3.countX = 10 ∧
    keccakChi5GidneyC1W12TD3.fullDepth = 37 := by
  decide

end NistQuantum
