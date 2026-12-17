import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `skinny128_s8_gidney_c1_td3_10and`

- Primitive: `skinny128_s8`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `24`
- Synchronized bit-for-bit with `data/skinny128_s8_gidney_c1_td3_10and.json` and `qasm/skinny128_s8_gidney_c1_td3_10and.qasm`.
-/

namespace NistQuantum

private def skinny128S8GidneyC1TD3_10And_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 17)) (.gate (.cnot 2 17))) (.seq (.gate (.cnot 3 18)) (.gate (.x 18)))) (.seq (.seq (.gate (.cnot 2 19)) (.gate (.x 19))) (.seq (.gate (.x 7)) (.gate (.x 6)))))
private def skinny128S8GidneyC1TD3_10And_b1 : QProg := (.seq (.seq (.seq (.gate (.x 3)) (.gate (.x 2))) (.seq (.gate (.x 1)) (.gate (.gidneyAnd 7 6 14 20)))) (.seq (.seq (.gate (.gidneyAnd 3 2 13 21)) (.gate (.gidneyAnd 19 1 10 22))) (.seq (.gate (.gidneyAnd 17 18 11 23)) (.gate (.x 7)))))
private def skinny128S8GidneyC1TD3_10And_b2 : QProg := (.seq (.seq (.seq (.gate (.x 6)) (.gate (.x 3))) (.seq (.gate (.x 2)) (.gate (.x 1)))) (.seq (.seq (.gate (.x 19)) (.gate (.cnot 2 19))) (.seq (.gate (.x 18)) (.gate (.cnot 3 18)))))
private def skinny128S8GidneyC1TD3_10And_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 17)) (.gate (.cnot 0 17))) (.seq (.gate (.cnot 4 14)) (.gate (.cnot 0 13)))) (.seq (.seq (.gate (.cnot 6 10)) (.gate (.cnot 1 11))) (.seq (.gate (.x 14)) (.gate (.x 13)))))
private def skinny128S8GidneyC1TD3_10And_b4 : QProg := (.seq (.seq (.seq (.gate (.x 11)) (.gate (.x 10))) (.seq (.gate (.gidneyAnd 14 13 15 20)) (.gate (.gidneyAnd 11 10 16 21)))) (.seq (.seq (.gate (.x 13)) (.gate (.cnot 5 15))) (.seq (.gate (.cnot 5 17)) (.gate (.cnot 13 17)))))
private def skinny128S8GidneyC1TD3_10And_b5 : QProg := (.seq (.seq (.seq (.gate (.cnot 15 18)) (.gate (.x 18))) (.seq (.gate (.x 7)) (.gate (.x 15)))) (.seq (.seq (.gate (.gidneyAnd 14 17 12 20)) (.gate (.gidneyAnd 11 7 19 21))) (.seq (.gate (.gidneyAnd 10 15 9 22)) (.gate (.gidneyAnd 16 18 8 23)))))
private def skinny128S8GidneyC1TD3_10And_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 12)) (.gate (.cnot 19 8))) (.seq (.gate (.cnot 2 8)) (.gate (.gidneyAndDg 11 7 19)))) (.seq (.seq (.gate (.gidneyAndDg 11 10 16)) (.gate (.x 7))) (.seq (.gate (.cnot 7 9)) (.gate (.x 15)))))
private def skinny128S8GidneyC1TD3_10And_b7 : QProg := (.seq (.seq (.gate (.x 14)) (.seq (.gate (.x 11)) (.gate (.x 10)))) (.seq (.seq (.gate (.x 18)) (.gate (.cnot 15 18))) (.seq (.gate (.cnot 13 17)) (.gate (.cnot 5 17)))))

def skinny128S8GidneyC1TD3_10And : QCircuit :=
  { width := 24
    prog  := (.seq (.seq (.seq skinny128S8GidneyC1TD3_10And_b0 skinny128S8GidneyC1TD3_10And_b1) (.seq skinny128S8GidneyC1TD3_10And_b2 skinny128S8GidneyC1TD3_10And_b3)) (.seq (.seq skinny128S8GidneyC1TD3_10And_b4 skinny128S8GidneyC1TD3_10And_b5) (.seq skinny128S8GidneyC1TD3_10And_b6 skinny128S8GidneyC1TD3_10And_b7))) }

theorem skinny128S8GidneyC1TD3_10And_wf : skinny128S8GidneyC1TD3_10And.wf = true := by decide

theorem skinny128S8GidneyC1TD3_10And_correct : ∀ x : BitVec 8,
    gidneyValidScalar 24 skinny128S8GidneyC1TD3_10And.prog.toList (packC1 8 24 x 0#8) ∧
    evalGatesState 24 skinny128S8GidneyC1TD3_10And.prog.toList (packC1 8 24 x 0#8) = packC1 8 24 x (skinny128S8Alg x) :=
  verifyC1_sound 8 skinny128S8Alg skinny128S8GidneyC1TD3_10And (by decide)

theorem skinny128S8GidneyC1TD3_10And_metrics :
    skinny128S8GidneyC1TD3_10And.width = 24 ∧
    skinny128S8GidneyC1TD3_10And.gidneyTCount = 40 ∧
    skinny128S8GidneyC1TD3_10And.tDepth = 3 ∧
    skinny128S8GidneyC1TD3_10And.countToffoli = 0 ∧
    skinny128S8GidneyC1TD3_10And.toffoliDepth = 3 ∧
    skinny128S8GidneyC1TD3_10And.countAnd = 10 ∧
    skinny128S8GidneyC1TD3_10And.countAndDg = 2 ∧
    skinny128S8GidneyC1TD3_10And.countPrimitiveCNOT = 123 ∧
    skinny128S8GidneyC1TD3_10And.countX = 28 ∧
    skinny128S8GidneyC1TD3_10And.fullDepth = 48 := by
  decide

end NistQuantum
