import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `ascon_sinv_gidney_c1_td2_8and`

- Primitive: `ascon_s_inv`, Model: `gidney_and`, Mapping: `C1_out_of_place`, Width: `24`
- Synchronized bit-for-bit with `data/ascon_sinv_gidney_c1_td2_8and.json` and `qasm/ascon_sinv_gidney_c1_td2_8and.qasm`.
-/

namespace NistQuantum

private def asconSInvGidneyC1TD2_8And_b0 : QProg := (.seq (.seq (.seq (.gate (.x 2)) (.gate (.cnot 2 1))) (.seq (.gate (.cnot 0 4)) (.gate (.cnot 4 3)))) (.seq (.seq (.gate (.cnot 3 13)) (.gate (.cnot 1 13))) (.seq (.gate (.cnot 4 14)) (.gate (.cnot 3 14)))))
private def asconSInvGidneyC1TD2_8And_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 14)) (.gate (.cnot 4 15))) (.seq (.gate (.cnot 3 15)) (.gate (.cnot 2 15)))) (.seq (.seq (.gate (.cnot 1 15)) (.gate (.cnot 3 16))) (.seq (.gate (.cnot 0 16)) (.gate (.gidneyAnd 4 1 10 19)))))
private def asconSInvGidneyC1TD2_8And_b2 : QProg := (.seq (.seq (.seq (.gate (.gidneyAnd 13 14 11 20)) (.gate (.gidneyAnd 15 16 12 21))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 3 16)))) (.seq (.seq (.gate (.cnot 1 15)) (.gate (.cnot 2 15))) (.seq (.gate (.cnot 3 15)) (.gate (.cnot 4 15)))))
private def asconSInvGidneyC1TD2_8And_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 14)) (.gate (.cnot 3 14))) (.seq (.gate (.cnot 4 14)) (.gate (.cnot 1 13)))) (.seq (.seq (.gate (.cnot 3 13)) (.gate (.cnot 2 13))) (.seq (.gate (.cnot 0 13)) (.gate (.cnot 10 13)))))
private def asconSInvGidneyC1TD2_8And_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 13)) (.gate (.cnot 4 14))) (.seq (.gate (.cnot 1 14)) (.gate (.cnot 10 14)))) (.seq (.seq (.gate (.cnot 11 14)) (.gate (.cnot 12 14))) (.seq (.gate (.cnot 0 15)) (.gate (.cnot 10 15)))))
private def asconSInvGidneyC1TD2_8And_b5 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 16)) (.gate (.cnot 2 16))) (.seq (.gate (.cnot 10 16)) (.gate (.cnot 11 16)))) (.seq (.seq (.gate (.cnot 12 16)) (.gate (.cnot 3 17))) (.seq (.gate (.cnot 1 17)) (.gate (.cnot 0 17)))))
private def asconSInvGidneyC1TD2_8And_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 10 17)) (.gate (.cnot 3 18))) (.seq (.gate (.x 18)) (.gate (.cnot 2 4)))) (.seq (.seq (.gate (.x 4)) (.gate (.x 3))) (.seq (.gate (.x 2)) (.gate (.x 0)))))
private def asconSInvGidneyC1TD2_8And_b7 : QProg := (.seq (.seq (.seq (.gate (.gidneyAnd 13 3 9 19)) (.gate (.gidneyAnd 14 2 8 20))) (.seq (.gate (.gidneyAnd 15 18 7 21)) (.gate (.gidneyAnd 16 0 6 22)))) (.seq (.seq (.gate (.gidneyAnd 17 4 5 23)) (.gate (.x 0))) (.seq (.gate (.x 2)) (.gate (.x 3)))))
private def asconSInvGidneyC1TD2_8And_b8 : QProg := (.seq (.seq (.seq (.gate (.x 4)) (.gate (.cnot 2 4))) (.seq (.gate (.x 18)) (.gate (.cnot 3 18)))) (.seq (.seq (.gate (.cnot 10 17)) (.gate (.cnot 0 17))) (.seq (.gate (.cnot 1 17)) (.gate (.cnot 3 17)))))
private def asconSInvGidneyC1TD2_8And_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 12 16)) (.gate (.cnot 11 16))) (.seq (.gate (.cnot 10 16)) (.gate (.cnot 2 16)))) (.seq (.seq (.gate (.cnot 4 16)) (.gate (.cnot 10 15))) (.seq (.gate (.cnot 0 15)) (.gate (.cnot 12 14)))))
private def asconSInvGidneyC1TD2_8And_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 14)) (.gate (.cnot 10 14))) (.seq (.gate (.cnot 1 14)) (.gate (.cnot 4 14)))) (.seq (.seq (.gate (.cnot 11 13)) (.gate (.cnot 10 13))) (.seq (.gate (.cnot 0 13)) (.gate (.cnot 2 13)))))
private def asconSInvGidneyC1TD2_8And_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 9)) (.gate (.cnot 3 8))) (.seq (.gate (.cnot 2 7)) (.gate (.cnot 11 7)))) (.seq (.seq (.gate (.cnot 1 6)) (.gate (.cnot 10 5))) (.seq (.gate (.cnot 11 5)) (.gate (.cnot 12 5)))))
private def asconSInvGidneyC1TD2_8And_b12 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 13)) (.gate (.cnot 1 13))) (.seq (.gate (.cnot 4 14)) (.gate (.cnot 3 14)))) (.seq (.seq (.gate (.cnot 0 14)) (.gate (.cnot 4 15))) (.seq (.gate (.cnot 3 15)) (.gate (.cnot 2 15)))))
private def asconSInvGidneyC1TD2_8And_b13 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 15)) (.gate (.cnot 3 16))) (.seq (.gate (.cnot 0 16)) (.gate (.gidneyAndDg 4 1 10)))) (.seq (.seq (.gate (.gidneyAndDg 13 14 11)) (.gate (.gidneyAndDg 15 16 12))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 3 16)))))
private def asconSInvGidneyC1TD2_8And_b14 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 15)) (.gate (.cnot 2 15))) (.seq (.gate (.cnot 3 15)) (.gate (.cnot 4 15)))) (.seq (.seq (.gate (.cnot 0 14)) (.gate (.cnot 3 14))) (.seq (.gate (.cnot 4 14)) (.gate (.cnot 1 13)))))
private def asconSInvGidneyC1TD2_8And_b15 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 13)) (.gate (.cnot 4 3))) (.seq (.gate (.cnot 0 4)) (.gate (.cnot 2 1)))) (.seq (.seq (.gate (.x 2)) (.gate (.cnot 8 7))) (.seq (.gate (.cnot 6 5)) (.gate (.cnot 5 9)))))

def asconSInvGidneyC1TD2_8And : QCircuit :=
  { width := 24
    prog  := (.seq (.seq (.seq (.seq asconSInvGidneyC1TD2_8And_b0 asconSInvGidneyC1TD2_8And_b1) (.seq asconSInvGidneyC1TD2_8And_b2 asconSInvGidneyC1TD2_8And_b3)) (.seq (.seq asconSInvGidneyC1TD2_8And_b4 asconSInvGidneyC1TD2_8And_b5) (.seq asconSInvGidneyC1TD2_8And_b6 asconSInvGidneyC1TD2_8And_b7))) (.seq (.seq (.seq asconSInvGidneyC1TD2_8And_b8 asconSInvGidneyC1TD2_8And_b9) (.seq asconSInvGidneyC1TD2_8And_b10 asconSInvGidneyC1TD2_8And_b11)) (.seq (.seq asconSInvGidneyC1TD2_8And_b12 asconSInvGidneyC1TD2_8And_b13) (.seq asconSInvGidneyC1TD2_8And_b14 asconSInvGidneyC1TD2_8And_b15)))) }

theorem asconSInvGidneyC1TD2_8And_wf : asconSInvGidneyC1TD2_8And.wf = true := by decide

theorem asconSInvGidneyC1TD2_8And_correct : ∀ x : BitVec 5,
    gidneyValidScalar 24 asconSInvGidneyC1TD2_8And.prog.toList (packC1 5 24 x 0#5) ∧
    evalGatesState 24 asconSInvGidneyC1TD2_8And.prog.toList (packC1 5 24 x 0#5) = packC1 5 24 x (asconSboxInv x) :=
  verifyC1_sound 5 asconSboxInv asconSInvGidneyC1TD2_8And (by decide)

theorem asconSInvGidneyC1TD2_8And_metrics :
    asconSInvGidneyC1TD2_8And.width = 24 ∧
    asconSInvGidneyC1TD2_8And.gidneyTCount = 32 ∧
    asconSInvGidneyC1TD2_8And.tDepth = 2 ∧
    asconSInvGidneyC1TD2_8And.countToffoli = 0 ∧
    asconSInvGidneyC1TD2_8And.toffoliDepth = 2 ∧
    asconSInvGidneyC1TD2_8And.countAnd = 8 ∧
    asconSInvGidneyC1TD2_8And.countAndDg = 3 ∧
    asconSInvGidneyC1TD2_8And.countPrimitiveCNOT = 185 ∧
    asconSInvGidneyC1TD2_8And.countX = 12 ∧
    asconSInvGidneyC1TD2_8And.fullDepth = 59 := by
  decide

end NistQuantum
