import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `skinny64_s4_inv_gidney_c1_td2`

- Primitive: `skinny64_s4_inv`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `12`
- Synchronized bit-for-bit with `data/skinny64_s4_inv_gidney_c1_td2.json` and `qasm/skinny64_s4_inv_gidney_c1_td2.qasm`.
-/

namespace NistQuantum

private def skinny64S4InvGidneyC1TD2_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 8)) (.gate (.cnot 2 8))) (.seq (.gate (.cnot 3 9)) (.gate (.x 9)))) (.seq (.seq (.gate (.x 3)) (.gate (.x 2))) (.seq (.gate (.gidneyAnd 3 2 5 10)) (.gate (.gidneyAnd 8 9 6 11)))))
private def skinny64S4InvGidneyC1TD2_b1 : QProg := (.seq (.seq (.seq (.gate (.x 3)) (.gate (.x 2))) (.seq (.gate (.x 9)) (.gate (.cnot 3 9)))) (.seq (.seq (.gate (.cnot 2 8)) (.gate (.cnot 0 8))) (.seq (.gate (.cnot 0 5)) (.gate (.cnot 1 6)))))
private def skinny64S4InvGidneyC1TD2_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 8)) (.gate (.cnot 5 8))) (.seq (.gate (.cnot 6 9)) (.gate (.x 9)))) (.seq (.seq (.gate (.x 6)) (.gate (.x 5))) (.seq (.gate (.gidneyAnd 6 5 7 10)) (.gate (.gidneyAnd 8 9 4 11)))))
private def skinny64S4InvGidneyC1TD2_b3 : QProg := (.seq (.seq (.seq (.gate (.x 6)) (.gate (.x 5))) (.seq (.gate (.x 9)) (.gate (.cnot 6 9)))) (.seq (.seq (.gate (.cnot 5 8)) (.gate (.cnot 2 8))) (.seq (.gate (.cnot 2 7)) (.gate (.cnot 3 4)))))

def skinny64S4InvGidneyC1TD2 : QCircuit :=
  { width := 12
    prog  := (.seq (.seq skinny64S4InvGidneyC1TD2_b0 skinny64S4InvGidneyC1TD2_b1) (.seq skinny64S4InvGidneyC1TD2_b2 skinny64S4InvGidneyC1TD2_b3)) }

theorem skinny64S4InvGidneyC1TD2_wf : skinny64S4InvGidneyC1TD2.wf = true := by decide

theorem skinny64S4InvGidneyC1TD2_correct : ∀ x : BitVec 4,
    gidneyValidScalar 12 skinny64S4InvGidneyC1TD2.prog.toList (packC1 4 12 x 0#4) ∧
    evalGatesState 12 skinny64S4InvGidneyC1TD2.prog.toList (packC1 4 12 x 0#4) = packC1 4 12 x (skinny64S4Inv x) :=
  verifyC1_sound 4 skinny64S4Inv skinny64S4InvGidneyC1TD2 (by decide)

theorem skinny64S4InvGidneyC1TD2_metrics :
    skinny64S4InvGidneyC1TD2.width = 12 ∧
    skinny64S4InvGidneyC1TD2.gidneyTCount = 16 ∧
    skinny64S4InvGidneyC1TD2.tDepth = 2 ∧
    skinny64S4InvGidneyC1TD2.countToffoli = 0 ∧
    skinny64S4InvGidneyC1TD2.toffoliDepth = 2 ∧
    skinny64S4InvGidneyC1TD2.countAnd = 4 ∧
    skinny64S4InvGidneyC1TD2.countAndDg = 0 ∧
    skinny64S4InvGidneyC1TD2.countPrimitiveCNOT = 56 ∧
    skinny64S4InvGidneyC1TD2.countX = 12 ∧
    skinny64S4InvGidneyC1TD2.fullDepth = 30 := by
  decide

end NistQuantum
