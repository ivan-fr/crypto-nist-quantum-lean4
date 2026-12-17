import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `keccak_chi5_inv_gidney_c1_td2_8and`

- Primitive: `keccak_chi5_inv`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `24`
- Synchronized bit-for-bit with `data/keccak_chi5_inv_gidney_c1_td2_8and.json` and `qasm/keccak_chi5_inv_gidney_c1_td2_8and.qasm`.
-/

namespace NistQuantum

private def keccakChi5InvGidneyC1TD2_8And_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 13)) (.gate (.cnot 3 13))) (.seq (.gate (.cnot 0 14)) (.gate (.cnot 1 14)))) (.seq (.seq (.gate (.cnot 4 14)) (.gate (.cnot 0 15))) (.seq (.gate (.cnot 1 15)) (.gate (.cnot 2 15)))))
private def keccakChi5InvGidneyC1TD2_8And_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 15)) (.gate (.cnot 1 16))) (.seq (.gate (.cnot 4 16)) (.gate (.gidneyAnd 0 3 10 19)))) (.seq (.seq (.gate (.gidneyAnd 13 14 11 20)) (.gate (.gidneyAnd 15 16 12 21))) (.seq (.gate (.cnot 4 16)) (.gate (.cnot 1 16)))))
private def keccakChi5InvGidneyC1TD2_8And_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 15)) (.gate (.cnot 2 15))) (.seq (.gate (.cnot 1 15)) (.gate (.cnot 0 15)))) (.seq (.seq (.gate (.cnot 4 14)) (.gate (.cnot 1 14))) (.seq (.gate (.cnot 0 14)) (.gate (.cnot 3 13)))))
private def keccakChi5InvGidneyC1TD2_8And_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 13)) (.gate (.cnot 2 13))) (.seq (.gate (.cnot 4 13)) (.gate (.cnot 10 13)))) (.seq (.seq (.gate (.cnot 11 13)) (.gate (.cnot 0 14))) (.seq (.gate (.cnot 3 14)) (.gate (.cnot 10 14)))))
private def keccakChi5InvGidneyC1TD2_8And_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 14)) (.gate (.cnot 12 14))) (.seq (.gate (.cnot 4 15)) (.gate (.cnot 10 15)))) (.seq (.seq (.gate (.cnot 0 16)) (.gate (.cnot 2 16))) (.seq (.gate (.cnot 10 16)) (.gate (.cnot 11 16)))))
private def keccakChi5InvGidneyC1TD2_8And_b5 : QProg := (.seq (.seq (.seq (.gate (.cnot 12 16)) (.gate (.cnot 1 17))) (.seq (.gate (.cnot 3 17)) (.gate (.cnot 4 17)))) (.seq (.seq (.gate (.cnot 10 17)) (.gate (.cnot 1 18))) (.seq (.gate (.x 18)) (.gate (.cnot 2 0)))))
private def keccakChi5InvGidneyC1TD2_8And_b6 : QProg := (.seq (.seq (.seq (.gate (.x 0)) (.gate (.x 1))) (.seq (.gate (.x 2)) (.gate (.x 4)))) (.seq (.seq (.gate (.gidneyAnd 13 1 5 19)) (.gate (.gidneyAnd 14 2 6 20))) (.seq (.gate (.gidneyAnd 15 18 7 21)) (.gate (.gidneyAnd 16 4 8 22)))))
private def keccakChi5InvGidneyC1TD2_8And_b7 : QProg := (.seq (.seq (.seq (.gate (.gidneyAnd 17 0 9 23)) (.gate (.x 4))) (.seq (.gate (.x 2)) (.gate (.x 1)))) (.seq (.seq (.gate (.x 0)) (.gate (.cnot 2 0))) (.seq (.gate (.x 18)) (.gate (.cnot 1 18)))))
private def keccakChi5InvGidneyC1TD2_8And_b8 : QProg := (.seq (.seq (.seq (.gate (.cnot 10 17)) (.gate (.cnot 4 17))) (.seq (.gate (.cnot 3 17)) (.gate (.cnot 1 17)))) (.seq (.seq (.gate (.cnot 12 16)) (.gate (.cnot 11 16))) (.seq (.gate (.cnot 10 16)) (.gate (.cnot 2 16)))))
private def keccakChi5InvGidneyC1TD2_8And_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 16)) (.gate (.cnot 10 15))) (.seq (.gate (.cnot 4 15)) (.gate (.cnot 12 14)))) (.seq (.seq (.gate (.cnot 11 14)) (.gate (.cnot 10 14))) (.seq (.gate (.cnot 3 14)) (.gate (.cnot 0 14)))))
private def keccakChi5InvGidneyC1TD2_8And_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 13)) (.gate (.cnot 10 13))) (.seq (.gate (.cnot 4 13)) (.gate (.cnot 2 13)))) (.seq (.seq (.gate (.cnot 0 5)) (.gate (.cnot 1 6))) (.seq (.gate (.cnot 2 7)) (.gate (.cnot 11 7)))))
private def keccakChi5InvGidneyC1TD2_8And_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 8)) (.gate (.cnot 10 9))) (.seq (.gate (.cnot 11 9)) (.gate (.cnot 12 9)))) (.seq (.seq (.gate (.cnot 1 13)) (.gate (.cnot 3 13))) (.seq (.gate (.cnot 0 14)) (.gate (.cnot 1 14)))))
private def keccakChi5InvGidneyC1TD2_8And_b12 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 14)) (.gate (.cnot 0 15))) (.seq (.gate (.cnot 1 15)) (.gate (.cnot 2 15)))) (.seq (.seq (.gate (.cnot 3 15)) (.gate (.cnot 1 16))) (.seq (.gate (.cnot 4 16)) (.gate (.gidneyAndDg 0 3 10)))))
private def keccakChi5InvGidneyC1TD2_8And_b13 : QProg := (.seq (.seq (.seq (.gate (.gidneyAndDg 13 14 11)) (.gate (.gidneyAndDg 15 16 12))) (.seq (.gate (.cnot 4 16)) (.gate (.cnot 1 16)))) (.seq (.seq (.gate (.cnot 3 15)) (.gate (.cnot 2 15))) (.seq (.gate (.cnot 1 15)) (.gate (.cnot 0 15)))))
private def keccakChi5InvGidneyC1TD2_8And_b14 : QProg := (.seq (.seq (.gate (.cnot 4 14)) (.gate (.cnot 1 14))) (.seq (.gate (.cnot 0 14)) (.seq (.gate (.cnot 3 13)) (.gate (.cnot 1 13)))))

def keccakChi5InvGidneyC1TD2_8And : QCircuit :=
  { width := 24
    prog  := (.seq (.seq (.seq keccakChi5InvGidneyC1TD2_8And_b0 (.seq keccakChi5InvGidneyC1TD2_8And_b1 keccakChi5InvGidneyC1TD2_8And_b2)) (.seq (.seq keccakChi5InvGidneyC1TD2_8And_b3 keccakChi5InvGidneyC1TD2_8And_b4) (.seq keccakChi5InvGidneyC1TD2_8And_b5 keccakChi5InvGidneyC1TD2_8And_b6))) (.seq (.seq (.seq keccakChi5InvGidneyC1TD2_8And_b7 keccakChi5InvGidneyC1TD2_8And_b8) (.seq keccakChi5InvGidneyC1TD2_8And_b9 keccakChi5InvGidneyC1TD2_8And_b10)) (.seq (.seq keccakChi5InvGidneyC1TD2_8And_b11 keccakChi5InvGidneyC1TD2_8And_b12) (.seq keccakChi5InvGidneyC1TD2_8And_b13 keccakChi5InvGidneyC1TD2_8And_b14)))) }

theorem keccakChi5InvGidneyC1TD2_8And_wf : keccakChi5InvGidneyC1TD2_8And.wf = true := by decide

theorem keccakChi5InvGidneyC1TD2_8And_correct : ∀ x : BitVec 5,
    gidneyValidScalar 24 keccakChi5InvGidneyC1TD2_8And.prog.toList (packC1 5 24 x 0#5) ∧
    evalGatesState 24 keccakChi5InvGidneyC1TD2_8And.prog.toList (packC1 5 24 x 0#5) = packC1 5 24 x (keccakChi5Inv x) :=
  verifyC1_sound 5 keccakChi5Inv keccakChi5InvGidneyC1TD2_8And (by decide)

theorem keccakChi5InvGidneyC1TD2_8And_metrics :
    keccakChi5InvGidneyC1TD2_8And.width = 24 ∧
    keccakChi5InvGidneyC1TD2_8And.gidneyTCount = 32 ∧
    keccakChi5InvGidneyC1TD2_8And.tDepth = 2 ∧
    keccakChi5InvGidneyC1TD2_8And.countToffoli = 0 ∧
    keccakChi5InvGidneyC1TD2_8And.toffoliDepth = 2 ∧
    keccakChi5InvGidneyC1TD2_8And.countAnd = 8 ∧
    keccakChi5InvGidneyC1TD2_8And.countAndDg = 3 ∧
    keccakChi5InvGidneyC1TD2_8And.countPrimitiveCNOT = 176 ∧
    keccakChi5InvGidneyC1TD2_8And.countX = 10 ∧
    keccakChi5InvGidneyC1TD2_8And.fullDepth = 55 := by
  decide

end NistQuantum
