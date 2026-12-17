import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `ascon_s_gidney_c1_w12_td3`

- Primitive: `ascon_s`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `12`
- Synchronized bit-for-bit with `data/ascon_s_gidney_c1_w12_td3.json` and `qasm/ascon_s_gidney_c1_w12_td3.qasm`.
-/

namespace NistQuantum

private def asconSGidneyC1W12TD3_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 4)) (.gate (.cnot 1 0))) (.seq (.gate (.cnot 3 2)) (.gate (.x 3)))) (.seq (.seq (.gate (.gidneyAnd 3 2 9 10)) (.gate (.x 3))) (.seq (.gate (.x 0)) (.gate (.gidneyAnd 0 4 6 11)))))
private def asconSGidneyC1W12TD3_b1 : QProg := (.seq (.seq (.seq (.gate (.x 0)) (.gate (.x 2))) (.seq (.gate (.gidneyAnd 2 1 8 10)) (.gate (.x 2)))) (.seq (.seq (.gate (.x 4)) (.gate (.gidneyAnd 4 3 5 11))) (.seq (.gate (.x 4)) (.gate (.x 1)))))
private def asconSGidneyC1W12TD3_b2 : QProg := (.seq (.seq (.seq (.gate (.gidneyAnd 1 0 7 10)) (.gate (.x 1))) (.seq (.gate (.cnot 0 5)) (.gate (.cnot 1 6)))) (.seq (.seq (.gate (.cnot 2 7)) (.gate (.cnot 3 8))) (.seq (.gate (.cnot 4 9)) (.gate (.cnot 3 2)))))
private def asconSGidneyC1W12TD3_b3 : QProg := (.seq (.seq (.gate (.cnot 1 0)) (.seq (.gate (.cnot 0 4)) (.gate (.cnot 9 8)))) (.seq (.gate (.cnot 5 9)) (.seq (.gate (.cnot 7 6)) (.gate (.x 7)))))

def asconSGidneyC1W12TD3 : QCircuit :=
  { width := 12
    prog  := (.seq (.seq asconSGidneyC1W12TD3_b0 asconSGidneyC1W12TD3_b1) (.seq asconSGidneyC1W12TD3_b2 asconSGidneyC1W12TD3_b3)) }

theorem asconSGidneyC1W12TD3_wf : asconSGidneyC1W12TD3.wf = true := by decide

theorem asconSGidneyC1W12TD3_correct : ∀ x : BitVec 5,
    gidneyValidScalar 12 asconSGidneyC1W12TD3.prog.toList (packC1 5 12 x 0#5) ∧
    evalGatesState 12 asconSGidneyC1W12TD3.prog.toList (packC1 5 12 x 0#5) = packC1 5 12 x (asconSboxAlg x) :=
  verifyC1_sound 5 asconSboxAlg asconSGidneyC1W12TD3 (by decide)

theorem asconSGidneyC1W12TD3_metrics :
    asconSGidneyC1W12TD3.width = 12 ∧
    asconSGidneyC1W12TD3.gidneyTCount = 20 ∧
    asconSGidneyC1W12TD3.tDepth = 3 ∧
    asconSGidneyC1W12TD3.countToffoli = 0 ∧
    asconSGidneyC1W12TD3.toffoliDepth = 3 ∧
    asconSGidneyC1W12TD3.countAnd = 5 ∧
    asconSGidneyC1W12TD3.countAndDg = 0 ∧
    asconSGidneyC1W12TD3.countPrimitiveCNOT = 64 ∧
    asconSGidneyC1W12TD3.countX = 11 ∧
    asconSGidneyC1W12TD3.fullDepth = 39 := by
  decide

end NistQuantum
