import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `skinny128_s8_inplace_w8_nct`

- Primitive: `skinny128_s8`, Model: `unitary_nct`, Mapping: `inplace_perm`, Width: `8`
- Synchronized bit-for-bit with `data/skinny128_s8_inplace_w8_nct.json` and `qasm/skinny128_s8_inplace_w8_nct.qasm`.
-/

namespace NistQuantum

private def skinny128S8InplaceW8Nct_b0 : QProg := (.seq (.seq (.seq (.gate (.x 7)) (.gate (.x 6))) (.seq (.gate (.x 3)) (.gate (.x 2)))) (.seq (.seq (.gate (.toffoli 7 6 4)) (.gate (.toffoli 3 2 0))) (.seq (.gate (.x 7)) (.gate (.x 6)))))
private def skinny128S8InplaceW8Nct_b1 : QProg := (.seq (.seq (.seq (.gate (.x 3)) (.gate (.x 2))) (.seq (.gate (.x 2)) (.gate (.x 1)))) (.seq (.seq (.gate (.x 4)) (.gate (.x 0))) (.seq (.gate (.toffoli 2 1 6)) (.gate (.toffoli 4 0 5)))))
private def skinny128S8InplaceW8Nct_b2 : QProg := (.seq (.seq (.seq (.gate (.x 2)) (.gate (.x 1))) (.seq (.gate (.x 4)) (.gate (.x 0)))) (.seq (.seq (.gate (.x 0)) (.gate (.x 3))) (.seq (.gate (.x 6)) (.gate (.x 5)))))
private def skinny128S8InplaceW8Nct_b3 : QProg := (.seq (.seq (.seq (.gate (.toffoli 0 3 1)) (.gate (.toffoli 6 5 7))) (.seq (.gate (.x 0)) (.gate (.x 3)))) (.seq (.seq (.gate (.x 6)) (.gate (.x 5))) (.seq (.gate (.x 5)) (.gate (.x 4)))))
private def skinny128S8InplaceW8Nct_b4 : QProg := (.seq (.seq (.seq (.gate (.x 1)) (.gate (.x 7))) (.seq (.gate (.toffoli 5 4 3)) (.gate (.toffoli 1 7 2)))) (.seq (.seq (.gate (.x 5)) (.gate (.x 4))) (.seq (.gate (.x 1)) (.gate (.x 7)))))

def skinny128S8InplaceW8Nct : QCircuit :=
  { width := 8
    prog  := (.seq (.seq skinny128S8InplaceW8Nct_b0 skinny128S8InplaceW8Nct_b1) (.seq skinny128S8InplaceW8Nct_b2 (.seq skinny128S8InplaceW8Nct_b3 skinny128S8InplaceW8Nct_b4))) }

theorem skinny128S8InplaceW8Nct_wf : skinny128S8InplaceW8Nct.wf = true := by decide

theorem skinny128S8InplaceW8Nct_correct : ∀ x : BitVec 8,
    gidneyValidScalar 8 skinny128S8InplaceW8Nct.prog.toList (packInPlace 8 8 x) ∧
    evalGatesState 8 skinny128S8InplaceW8Nct.prog.toList (packInPlace 8 8 x) = packInPlace 8 8 ((fun x => skinny128OutPerm (skinny128S8Alg x)) x) :=
  verifyInPlace_sound 8 (fun x => skinny128OutPerm (skinny128S8Alg x)) skinny128S8InplaceW8Nct (by decide)

theorem skinny128S8InplaceW8Nct_metrics :
    skinny128S8InplaceW8Nct.width = 8 ∧
    skinny128S8InplaceW8Nct.gidneyTCount = 0 ∧
    skinny128S8InplaceW8Nct.tDepth = 0 ∧
    skinny128S8InplaceW8Nct.countToffoli = 8 ∧
    skinny128S8InplaceW8Nct.toffoliDepth = 4 ∧
    skinny128S8InplaceW8Nct.countAnd = 0 ∧
    skinny128S8InplaceW8Nct.countAndDg = 0 ∧
    skinny128S8InplaceW8Nct.countPrimitiveCNOT = 0 ∧
    skinny128S8InplaceW8Nct.countX = 32 ∧
    skinny128S8InplaceW8Nct.fullDepth = 11 := by
  decide

end NistQuantum
