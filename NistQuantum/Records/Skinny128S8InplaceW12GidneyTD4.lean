import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `skinny128_s8_inplace_w12_gidney_td4`

- Primitive: `skinny128_s8`, Model: `gidney_and`, Mapping: `inplace_perm`, Width: `12`
- Synchronized bit-for-bit with `data/skinny128_s8_inplace_w12_gidney_td4.json` and `qasm/skinny128_s8_inplace_w12_gidney_td4.qasm`.
-/

namespace NistQuantum

private def skinny128S8InplaceW12GidneyTD4_b0 : QProg := (.seq (.seq (.seq (.gate (.x 7)) (.gate (.x 6))) (.seq (.gate (.x 3)) (.gate (.x 2)))) (.seq (.seq (.gate (.gidneyAnd 7 6 8 10)) (.gate (.gidneyAnd 3 2 9 11))) (.seq (.gate (.cnot 8 4)) (.gate (.cnot 9 0)))))
private def skinny128S8InplaceW12GidneyTD4_b1 : QProg := (.seq (.seq (.seq (.gate (.gidneyAndDg 7 6 8)) (.gate (.gidneyAndDg 3 2 9))) (.seq (.gate (.x 7)) (.gate (.x 6)))) (.seq (.seq (.gate (.x 3)) (.gate (.x 2))) (.seq (.gate (.x 2)) (.gate (.x 1)))))
private def skinny128S8InplaceW12GidneyTD4_b2 : QProg := (.seq (.seq (.seq (.gate (.x 4)) (.gate (.x 0))) (.seq (.gate (.gidneyAnd 2 1 8 10)) (.gate (.gidneyAnd 4 0 9 11)))) (.seq (.seq (.gate (.cnot 8 6)) (.gate (.cnot 9 5))) (.seq (.gate (.gidneyAndDg 2 1 8)) (.gate (.gidneyAndDg 4 0 9)))))
private def skinny128S8InplaceW12GidneyTD4_b3 : QProg := (.seq (.seq (.seq (.gate (.x 2)) (.gate (.x 1))) (.seq (.gate (.x 4)) (.gate (.x 0)))) (.seq (.seq (.gate (.x 0)) (.gate (.x 3))) (.seq (.gate (.x 6)) (.gate (.x 5)))))
private def skinny128S8InplaceW12GidneyTD4_b4 : QProg := (.seq (.seq (.seq (.gate (.gidneyAnd 0 3 8 10)) (.gate (.gidneyAnd 6 5 9 11))) (.seq (.gate (.cnot 8 1)) (.gate (.cnot 9 7)))) (.seq (.seq (.gate (.gidneyAndDg 0 3 8)) (.gate (.gidneyAndDg 6 5 9))) (.seq (.gate (.x 0)) (.gate (.x 3)))))
private def skinny128S8InplaceW12GidneyTD4_b5 : QProg := (.seq (.seq (.seq (.gate (.x 6)) (.gate (.x 5))) (.seq (.gate (.x 5)) (.gate (.x 4)))) (.seq (.seq (.gate (.x 1)) (.gate (.x 7))) (.seq (.gate (.gidneyAnd 5 4 8 10)) (.gate (.gidneyAnd 1 7 9 11)))))
private def skinny128S8InplaceW12GidneyTD4_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 8 3)) (.gate (.cnot 9 2))) (.seq (.gate (.gidneyAndDg 5 4 8)) (.gate (.gidneyAndDg 1 7 9)))) (.seq (.seq (.gate (.x 5)) (.gate (.x 4))) (.seq (.gate (.x 1)) (.gate (.x 7)))))

def skinny128S8InplaceW12GidneyTD4 : QCircuit :=
  { width := 12
    prog  := (.seq (.seq skinny128S8InplaceW12GidneyTD4_b0 (.seq skinny128S8InplaceW12GidneyTD4_b1 skinny128S8InplaceW12GidneyTD4_b2)) (.seq (.seq skinny128S8InplaceW12GidneyTD4_b3 skinny128S8InplaceW12GidneyTD4_b4) (.seq skinny128S8InplaceW12GidneyTD4_b5 skinny128S8InplaceW12GidneyTD4_b6))) }

theorem skinny128S8InplaceW12GidneyTD4_wf : skinny128S8InplaceW12GidneyTD4.wf = true := by decide

theorem skinny128S8InplaceW12GidneyTD4_correct : ∀ x : BitVec 8,
    gidneyValidScalar 12 skinny128S8InplaceW12GidneyTD4.prog.toList (packInPlace 8 12 x) ∧
    evalGatesState 12 skinny128S8InplaceW12GidneyTD4.prog.toList (packInPlace 8 12 x) = packInPlace 8 12 ((fun x => skinny128OutPerm (skinny128S8Alg x)) x) :=
  verifyInPlace_sound 8 (fun x => skinny128OutPerm (skinny128S8Alg x)) skinny128S8InplaceW12GidneyTD4 (by decide)

theorem skinny128S8InplaceW12GidneyTD4_metrics :
    skinny128S8InplaceW12GidneyTD4.width = 12 ∧
    skinny128S8InplaceW12GidneyTD4.gidneyTCount = 32 ∧
    skinny128S8InplaceW12GidneyTD4.tDepth = 4 ∧
    skinny128S8InplaceW12GidneyTD4.countToffoli = 0 ∧
    skinny128S8InplaceW12GidneyTD4.toffoliDepth = 4 ∧
    skinny128S8InplaceW12GidneyTD4.countAnd = 8 ∧
    skinny128S8InplaceW12GidneyTD4.countAndDg = 8 ∧
    skinny128S8InplaceW12GidneyTD4.countPrimitiveCNOT = 88 ∧
    skinny128S8InplaceW12GidneyTD4.countX = 32 ∧
    skinny128S8InplaceW12GidneyTD4.fullDepth = 72 := by
  decide

end NistQuantum
