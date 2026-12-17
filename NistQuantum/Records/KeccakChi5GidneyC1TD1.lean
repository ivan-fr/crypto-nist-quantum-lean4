import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `keccak_chi5_gidney_c1_td1`

- Primitive: `keccak_chi5`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `20`
- Synchronized bit-for-bit with `data/keccak_chi5_gidney_c1_td1.json` and `qasm/keccak_chi5_gidney_c1_td1.qasm`.
-/

namespace NistQuantum

private def keccakChi5GidneyC1TD1_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 10)) (.gate (.x 10))) (.seq (.gate (.cnot 1 11)) (.gate (.x 11)))) (.seq (.seq (.gate (.cnot 2 12)) (.gate (.x 12))) (.seq (.gate (.cnot 3 13)) (.gate (.x 13)))))
private def keccakChi5GidneyC1TD1_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 14)) (.gate (.x 14))) (.seq (.gate (.gidneyAnd 11 2 5 15)) (.gate (.gidneyAnd 12 3 6 16)))) (.seq (.seq (.gate (.gidneyAnd 13 4 7 17)) (.gate (.gidneyAnd 14 0 8 18))) (.seq (.gate (.gidneyAnd 10 1 9 19)) (.gate (.cnot 0 5)))))
private def keccakChi5GidneyC1TD1_b2 : QProg := (.seq (.seq (.seq (.gate (.x 10)) (.gate (.cnot 0 10))) (.seq (.gate (.cnot 1 6)) (.gate (.x 11)))) (.seq (.seq (.gate (.cnot 1 11)) (.gate (.cnot 2 7))) (.seq (.gate (.x 12)) (.gate (.cnot 2 12)))))
private def keccakChi5GidneyC1TD1_b3 : QProg := (.seq (.seq (.gate (.cnot 3 8)) (.seq (.gate (.x 13)) (.gate (.cnot 3 13)))) (.seq (.gate (.cnot 4 9)) (.seq (.gate (.x 14)) (.gate (.cnot 4 14)))))

def keccakChi5GidneyC1TD1 : QCircuit :=
  { width := 20
    prog  := (.seq (.seq keccakChi5GidneyC1TD1_b0 keccakChi5GidneyC1TD1_b1) (.seq keccakChi5GidneyC1TD1_b2 keccakChi5GidneyC1TD1_b3)) }

theorem keccakChi5GidneyC1TD1_wf : keccakChi5GidneyC1TD1.wf = true := by decide

theorem keccakChi5GidneyC1TD1_correct : ∀ x : BitVec 5,
    gidneyValidScalar 20 keccakChi5GidneyC1TD1.prog.toList (packC1 5 20 x 0#5) ∧
    evalGatesState 20 keccakChi5GidneyC1TD1.prog.toList (packC1 5 20 x 0#5) = packC1 5 20 x (keccakChi5Alg x) :=
  verifyC1_sound 5 keccakChi5Alg keccakChi5GidneyC1TD1 (by decide)

theorem keccakChi5GidneyC1TD1_metrics :
    keccakChi5GidneyC1TD1.width = 20 ∧
    keccakChi5GidneyC1TD1.gidneyTCount = 20 ∧
    keccakChi5GidneyC1TD1.tDepth = 1 ∧
    keccakChi5GidneyC1TD1.countToffoli = 0 ∧
    keccakChi5GidneyC1TD1.toffoliDepth = 1 ∧
    keccakChi5GidneyC1TD1.countAnd = 5 ∧
    keccakChi5GidneyC1TD1.countAndDg = 0 ∧
    keccakChi5GidneyC1TD1.countPrimitiveCNOT = 65 ∧
    keccakChi5GidneyC1TD1.countX = 10 ∧
    keccakChi5GidneyC1TD1.fullDepth = 16 := by
  decide

end NistQuantum
