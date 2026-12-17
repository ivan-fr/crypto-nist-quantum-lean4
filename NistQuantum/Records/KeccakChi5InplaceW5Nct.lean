import NistQuantum.QCircuit

/-!
# Verified Quantum Circuit Witness: `keccak_chi5_inplace_w5_nct`

- Primitive: `keccak_chi5`, Model: `unitary_nct`, Mapping: `inplace_identity`, Width: `5`
- Synchronized bit-for-bit with `data/keccak_chi5_inplace_w5_nct.json` and `qasm/keccak_chi5_inplace_w5_nct.qasm`.
-/

namespace NistQuantum

private def keccakChi5InplaceW5Nct_b0 : QProg := (.seq (.seq (.seq (.gate (.x 1)) (.gate (.x 3))) (.seq (.gate (.toffoli 1 2 0)) (.gate (.toffoli 3 4 2)))) (.seq (.seq (.gate (.x 0)) (.gate (.x 1))) (.seq (.gate (.toffoli 0 1 4)) (.gate (.x 2)))))
private def keccakChi5InplaceW5Nct_b1 : QProg := (.seq (.seq (.seq (.gate (.x 3)) (.gate (.toffoli 2 3 1))) (.seq (.gate (.x 1)) (.gate (.x 2)))) (.seq (.seq (.gate (.toffoli 1 2 0)) (.gate (.x 0))) (.seq (.gate (.x 4)) (.gate (.toffoli 0 4 3)))))
private def keccakChi5InplaceW5Nct_b2 : QProg := (.seq (.gate (.x 4)) (.seq (.gate (.toffoli 1 2 0)) (.gate (.x 1))))

def keccakChi5InplaceW5Nct : QCircuit :=
  { width := 5
    prog  := (.seq keccakChi5InplaceW5Nct_b0 (.seq keccakChi5InplaceW5Nct_b1 keccakChi5InplaceW5Nct_b2)) }

theorem keccakChi5InplaceW5Nct_wf : keccakChi5InplaceW5Nct.wf = true := by decide

theorem keccakChi5InplaceW5Nct_correct : ∀ x : BitVec 5,
    gidneyValidScalar 5 keccakChi5InplaceW5Nct.prog.toList (packInPlace 5 5 x) ∧
    evalGatesState 5 keccakChi5InplaceW5Nct.prog.toList (packInPlace 5 5 x) = packInPlace 5 5 (keccakChi5Alg x) :=
  verifyInPlace_sound 5 keccakChi5Alg keccakChi5InplaceW5Nct (by decide)

theorem keccakChi5InplaceW5Nct_metrics :
    keccakChi5InplaceW5Nct.width = 5 ∧
    keccakChi5InplaceW5Nct.gidneyTCount = 0 ∧
    keccakChi5InplaceW5Nct.tDepth = 0 ∧
    keccakChi5InplaceW5Nct.countToffoli = 7 ∧
    keccakChi5InplaceW5Nct.toffoliDepth = 7 ∧
    keccakChi5InplaceW5Nct.countAnd = 0 ∧
    keccakChi5InplaceW5Nct.countAndDg = 0 ∧
    keccakChi5InplaceW5Nct.countPrimitiveCNOT = 0 ∧
    keccakChi5InplaceW5Nct.countX = 12 ∧
    keccakChi5InplaceW5Nct.fullDepth = 11 := by
  decide

end NistQuantum
