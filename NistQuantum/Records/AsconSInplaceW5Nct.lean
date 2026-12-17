import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `ascon_s_inplace_w5_nct`

- Primitive: `ascon_s`, Model: `unitary_nct`, Mapping: `inplace_identity`, Width: `5`
- Synchronized bit-for-bit with `data/ascon_s_inplace_w5_nct.json` and `qasm/ascon_s_inplace_w5_nct.qasm`.
-/

namespace NistQuantum

private def asconSInplaceW5Nct_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 4)) (.gate (.cnot 1 0))) (.seq (.gate (.cnot 3 2)) (.gate (.x 3)))) (.seq (.seq (.gate (.x 1)) (.gate (.toffoli 3 2 4))) (.seq (.gate (.toffoli 1 0 2)) (.gate (.x 4)))))
private def asconSInplaceW5Nct_b1 : QProg := (.seq (.seq (.seq (.gate (.x 3)) (.gate (.toffoli 4 3 0))) (.seq (.gate (.x 2)) (.gate (.x 1)))) (.seq (.seq (.gate (.toffoli 2 1 3)) (.gate (.x 3))) (.seq (.gate (.x 2)) (.gate (.toffoli 3 2 4)))))
private def asconSInplaceW5Nct_b2 : QProg := (.seq (.seq (.seq (.gate (.x 4)) (.gate (.x 0))) (.seq (.gate (.toffoli 4 0 1)) (.gate (.x 0)))) (.seq (.seq (.gate (.toffoli 3 2 4)) (.gate (.x 3))) (.seq (.gate (.cnot 4 3)) (.gate (.cnot 0 4)))))
private def asconSInplaceW5Nct_b3 : QProg := (.seq (.gate (.cnot 2 1)) (.gate (.x 2)))

def asconSInplaceW5Nct : QCircuit :=
  { width := 5
    prog  := (.seq (.seq asconSInplaceW5Nct_b0 asconSInplaceW5Nct_b1) (.seq asconSInplaceW5Nct_b2 asconSInplaceW5Nct_b3)) }

theorem asconSInplaceW5Nct_wf : asconSInplaceW5Nct.wf = true := by decide

theorem asconSInplaceW5Nct_correct : ∀ x : BitVec 5,
    gidneyValidScalar 5 asconSInplaceW5Nct.prog.toList (packInPlace 5 5 x) ∧
    evalGatesState 5 asconSInplaceW5Nct.prog.toList (packInPlace 5 5 x) = packInPlace 5 5 (asconSboxAlg x) :=
  verifyInPlace_sound 5 asconSboxAlg asconSInplaceW5Nct (by decide)

theorem asconSInplaceW5Nct_metrics :
    asconSInplaceW5Nct.width = 5 ∧
    asconSInplaceW5Nct.gidneyTCount = 0 ∧
    asconSInplaceW5Nct.tDepth = 0 ∧
    asconSInplaceW5Nct.countToffoli = 7 ∧
    asconSInplaceW5Nct.toffoliDepth = 7 ∧
    asconSInplaceW5Nct.countAnd = 0 ∧
    asconSInplaceW5Nct.countAndDg = 0 ∧
    asconSInplaceW5Nct.countPrimitiveCNOT = 6 ∧
    asconSInplaceW5Nct.countX = 13 ∧
    asconSInplaceW5Nct.fullDepth = 14 := by
  decide

end NistQuantum
