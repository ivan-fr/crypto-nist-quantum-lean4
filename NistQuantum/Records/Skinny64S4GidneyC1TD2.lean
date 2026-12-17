import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `skinny64_s4_gidney_c1_td2`

- Primitive: `skinny64_s4`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `11`
- Synchronized bit-for-bit with `data/skinny64_s4_gidney_c1_td2.json` and `qasm/skinny64_s4_gidney_c1_td2.qasm`.
-/

namespace NistQuantum

private def skinny64S4GidneyC1TD2_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 8)) (.gate (.x 8))) (.seq (.gate (.x 3)) (.gate (.x 2)))) (.seq (.seq (.gate (.x 1)) (.gate (.gidneyAnd 3 2 7 9))) (.seq (.gate (.gidneyAnd 8 1 6 10)) (.gate (.x 3)))))
private def skinny64S4GidneyC1TD2_b1 : QProg := (.seq (.seq (.seq (.gate (.x 2)) (.gate (.x 8))) (.seq (.gate (.cnot 2 8)) (.gate (.cnot 0 7)))) (.seq (.seq (.gate (.cnot 3 6)) (.gate (.cnot 7 8))) (.seq (.gate (.x 8)) (.gate (.x 7)))))
private def skinny64S4GidneyC1TD2_b2 : QProg := (.seq (.seq (.seq (.gate (.x 6)) (.gate (.gidneyAnd 1 8 5 9))) (.seq (.gate (.gidneyAnd 7 6 4 10)) (.gate (.x 1)))) (.seq (.seq (.gate (.x 6)) (.gate (.x 7))) (.seq (.gate (.x 8)) (.gate (.cnot 7 8)))))
private def skinny64S4GidneyC1TD2_b3 : QProg := (.seq (.gate (.cnot 2 5)) (.gate (.cnot 1 4)))

def skinny64S4GidneyC1TD2 : QCircuit :=
  { width := 11
    prog  := (.seq (.seq skinny64S4GidneyC1TD2_b0 skinny64S4GidneyC1TD2_b1) (.seq skinny64S4GidneyC1TD2_b2 skinny64S4GidneyC1TD2_b3)) }

theorem skinny64S4GidneyC1TD2_wf : skinny64S4GidneyC1TD2.wf = true := by decide

theorem skinny64S4GidneyC1TD2_correct : ∀ x : BitVec 4,
    gidneyValidScalar 11 skinny64S4GidneyC1TD2.prog.toList (packC1 4 11 x 0#4) ∧
    evalGatesState 11 skinny64S4GidneyC1TD2.prog.toList (packC1 4 11 x 0#4) = packC1 4 11 x (skinny64S4Alg x) :=
  verifyC1_sound 4 skinny64S4Alg skinny64S4GidneyC1TD2 (by decide)

theorem skinny64S4GidneyC1TD2_metrics :
    skinny64S4GidneyC1TD2.width = 11 ∧
    skinny64S4GidneyC1TD2.gidneyTCount = 16 ∧
    skinny64S4GidneyC1TD2.tDepth = 2 ∧
    skinny64S4GidneyC1TD2.countToffoli = 0 ∧
    skinny64S4GidneyC1TD2.toffoliDepth = 2 ∧
    skinny64S4GidneyC1TD2.countAnd = 4 ∧
    skinny64S4GidneyC1TD2.countAndDg = 0 ∧
    skinny64S4GidneyC1TD2.countPrimitiveCNOT = 48 ∧
    skinny64S4GidneyC1TD2.countX = 14 ∧
    skinny64S4GidneyC1TD2.fullDepth = 30 := by
  decide

end NistQuantum
