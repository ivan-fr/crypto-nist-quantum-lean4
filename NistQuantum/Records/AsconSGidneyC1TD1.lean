import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `ascon_s_gidney_c1_td1`

- Primitive: `ascon_s`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `20`
- Synchronized bit-for-bit with `data/ascon_s_gidney_c1_td1.json` and `qasm/ascon_s_gidney_c1_td1.qasm`.
-/

namespace NistQuantum

private def asconSGidneyC1TD1_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 4)) (.gate (.cnot 1 0))) (.seq (.gate (.cnot 3 2)) (.gate (.cnot 0 10)))) (.seq (.seq (.gate (.x 10)) (.gate (.cnot 1 11))) (.seq (.gate (.x 11)) (.gate (.cnot 2 12)))))
private def asconSGidneyC1TD1_b1 : QProg := (.seq (.seq (.seq (.gate (.x 12)) (.gate (.cnot 3 13))) (.seq (.gate (.x 13)) (.gate (.cnot 4 14)))) (.seq (.seq (.gate (.x 14)) (.gate (.gidneyAnd 13 2 9 15))) (.seq (.gate (.gidneyAnd 12 1 8 16)) (.gate (.gidneyAnd 11 0 7 17)))))
private def asconSGidneyC1TD1_b2 : QProg := (.seq (.seq (.seq (.gate (.gidneyAnd 10 4 6 18)) (.gate (.gidneyAnd 14 3 5 19))) (.seq (.gate (.cnot 0 5)) (.gate (.x 10)))) (.seq (.seq (.gate (.cnot 0 10)) (.gate (.cnot 1 6))) (.seq (.gate (.x 11)) (.gate (.cnot 1 11)))))
private def asconSGidneyC1TD1_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 7)) (.gate (.x 12))) (.seq (.gate (.cnot 2 12)) (.gate (.cnot 3 8)))) (.seq (.seq (.gate (.x 13)) (.gate (.cnot 3 13))) (.seq (.gate (.cnot 4 9)) (.gate (.x 14)))))
private def asconSGidneyC1TD1_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 14)) (.gate (.cnot 3 2))) (.seq (.gate (.cnot 1 0)) (.gate (.cnot 0 4)))) (.seq (.seq (.gate (.cnot 9 8)) (.gate (.cnot 5 9))) (.seq (.gate (.cnot 7 6)) (.gate (.x 7)))))

def asconSGidneyC1TD1 : QCircuit :=
  { width := 20
    prog  := (.seq (.seq asconSGidneyC1TD1_b0 asconSGidneyC1TD1_b1) (.seq asconSGidneyC1TD1_b2 (.seq asconSGidneyC1TD1_b3 asconSGidneyC1TD1_b4))) }

theorem asconSGidneyC1TD1_wf : asconSGidneyC1TD1.wf = true := by decide

theorem asconSGidneyC1TD1_correct : ∀ x : BitVec 5,
    gidneyValidScalar 20 asconSGidneyC1TD1.prog.toList (packC1 5 20 x 0#5) ∧
    evalGatesState 20 asconSGidneyC1TD1.prog.toList (packC1 5 20 x 0#5) = packC1 5 20 x (asconSboxAlg x) :=
  verifyC1_sound 5 asconSboxAlg asconSGidneyC1TD1 (by decide)

theorem asconSGidneyC1TD1_metrics :
    asconSGidneyC1TD1.width = 20 ∧
    asconSGidneyC1TD1.gidneyTCount = 20 ∧
    asconSGidneyC1TD1.tDepth = 1 ∧
    asconSGidneyC1TD1.countToffoli = 0 ∧
    asconSGidneyC1TD1.toffoliDepth = 1 ∧
    asconSGidneyC1TD1.countAnd = 5 ∧
    asconSGidneyC1TD1.countAndDg = 0 ∧
    asconSGidneyC1TD1.countPrimitiveCNOT = 74 ∧
    asconSGidneyC1TD1.countX = 11 ∧
    asconSGidneyC1TD1.fullDepth = 20 := by
  decide

end NistQuantum
