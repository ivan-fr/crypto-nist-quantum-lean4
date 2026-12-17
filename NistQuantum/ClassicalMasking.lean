import NistQuantum.Standards

/-!
# Pure-Kernel Formalization of Classical Low-AND-Depth Boolean Circuits
  (Masking-Friendly Algebraic Decompositions)

Certifies exact functional equivalence (`∀ x : BitVec n`), strict DAG well-formedness,
and exact multiplicative depth (`AD`) and gate counts (`AND`, `XOR`, `XNOR`, `NOT`, total)
for all 8 classical low-AND-depth Boolean circuits across SKINNY-128 (`S₈`, `S₈⁻¹` in both
`{AND, XOR, NOT}` and NOT-free `{AND, XOR, XNOR}` bases at `AD = 3`), NIST FIPS 202
Keccak `χ₅⁻¹` (`8 AND`, `AD = 2`), NIST SP 800-232 ASCON `S⁻¹` (`8 AND`, `AD = 2`),
and SKINNY-64 (`S₄`, `S₄⁻¹`, `4 AND`, `AD = 2`).

Note: Formal verification of functional equivalence and multiplicative depth `AD` certifies
algebraic circuit structure only, not physical side-channel resistance (which depends on the
concrete Boolean sharing scheme, fresh randomness placement, and glitch-extended probing model).
-/

namespace NistQuantum

inductive BoolGate where
  | and  (a b : Nat)
  | xor  (a b : Nat)
  | xnor (a b : Nat)
  | not  (a : Nat)
  deriving Repr, DecidableEq, BEq

structure BoolCirc where
  nIn      : Nat
  gates    : List BoolGate
  outWires : List Nat
  deriving Repr, DecidableEq, BEq

/-- Strict topological DAG well-formedness: every gate reads strictly earlier wires,
    and every output wire lies within `nIn + gates.length`. -/
def BoolCirc.wf (c : BoolCirc) : Bool :=
  let rec go (w : Nat) : List BoolGate → Bool
    | [] => true
    | g :: gs =>
      let ok := match g with
        | .and a b  => a < w && b < w
        | .xor a b  => a < w && b < w
        | .xnor a b => a < w && b < w
        | .not a    => a < w
      ok && go (w + 1) gs
  let totalW := c.nIn + c.gates.length
  go c.nIn c.gates && c.outWires.length == c.nIn && c.outWires.all (fun w => w < totalW)

/-- Exact scalar evaluation of a `BoolCirc` on `x : BitVec n` (pure `List Bool` for clean proofs). -/
def evalBoolWires {n : Nat} (c : BoolCirc) (x : BitVec n) : List Bool :=
  let init : List Bool := (List.range n).map fun i => x.getLsbD i
  c.gates.foldl (fun vals g =>
    let v := match g with
      | .and a b  => vals.getD a false && vals.getD b false
      | .xor a b  => xor (vals.getD a false) (vals.getD b false)
      | .xnor a b => !(xor (vals.getD a false) (vals.getD b false))
      | .not a    => !(vals.getD a false)
    vals ++ [v]) init

def evalBoolCirc {n : Nat} (c : BoolCirc) (x : BitVec n) : BitVec n :=
  let vals := evalBoolWires c x
  bitVecOfFn n fun i => vals.getD (c.outWires.getD i 0) false

/-- Bit-sliced evaluation of a `BoolCirc` simultaneously across ALL `2^n` inputs in ONE pass! -/
private def initInputSlice (n i : Nat) : BitVec (2 ^ n) :=
  bitVecPow2OfFn n fun k => (BitVec.ofNat n k).getLsbD i

private def evalBoolWiresSlice (n : Nat) (c : BoolCirc) : List (BitVec (2 ^ n)) :=
  let init : List (BitVec (2 ^ n)) := (List.range n).map (initInputSlice n)
  c.gates.foldl (fun vals g =>
    let v : BitVec (2 ^ n) := match g with
      | .and a b  => vals.getD a 0#(2 ^ n) &&& vals.getD b 0#(2 ^ n)
      | .xor a b  => vals.getD a 0#(2 ^ n) ^^^ vals.getD b 0#(2 ^ n)
      | .xnor a b => ~~~(vals.getD a 0#(2 ^ n) ^^^ vals.getD b 0#(2 ^ n))
      | .not a    => ~~~(vals.getD a 0#(2 ^ n))
    vals ++ [v]) init

private def targetSlice (n : Nat) (f : BitVec n → BitVec n) (bit : Nat) : BitVec (2 ^ n) :=
  bitVecPow2OfFn n fun k => (f (BitVec.ofNat n k)).getLsbD bit

private def checkBoolCircSlice (n : Nat) (c : BoolCirc) (f : BitVec n → BitVec n) : Bool :=
  let vals := evalBoolWiresSlice n c
  (List.range n).all fun i =>
    vals.getD (c.outWires.getD i 0) 0#(2 ^ n) == targetSlice n f i

private theorem list_getD_append_single {α : Type} (l : List α) (v d : α) (idx : Nat) :
    (l ++ [v]).getD idx d =
      if idx < l.length then l.getD idx d
      else if idx = l.length then v else d := by
  induction l generalizing idx with
  | nil =>
    cases idx <;> simp [List.getD]
  | cons hd tl ih =>
    cases idx with
    | zero => simp [List.getD]
    | succ m =>
      simp only [List.cons_append, List.getD, List.length_cons, List.getElem?_cons_succ]
      have h := ih m
      simp only [List.getD] at h
      rw [h]
      by_cases hlt : m < tl.length
      · have h1 : m + 1 < tl.length + 1 := by omega
        simp [hlt, h1]
      · by_cases heq : m = tl.length
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte]
        · have h1 : ¬(m + 1 < tl.length + 1) := by omega
          have h2 : ¬(m + 1 = tl.length + 1) := by omega
          simp only [hlt, heq, h1, h2, ↓reduceIte]

private theorem evalBoolWiresSlice_sound {n : Nat} (c : BoolCirc) (x : BitVec n) :
    (evalBoolWiresSlice n c).length = (evalBoolWires c x).length ∧
    ∀ idx, (evalBoolWires c x).getD idx false =
      ((evalBoolWiresSlice n c).getD idx 0#(2 ^ n)).getLsbD x.toNat := by
  have hx : x.toNat < 2 ^ n := x.isLt
  have hstep : ∀ (gs : List BoolGate) (vs : List Bool) (bs : List (BitVec (2 ^ n))),
      bs.length = vs.length →
      (∀ idx, vs.getD idx false = (bs.getD idx 0#(2 ^ n)).getLsbD x.toNat) →
      let vs' := gs.foldl (fun vals g =>
        let v := match g with
          | .and a b  => vals.getD a false && vals.getD b false
          | .xor a b  => xor (vals.getD a false) (vals.getD b false)
          | .xnor a b => !(xor (vals.getD a false) (vals.getD b false))
          | .not a    => !(vals.getD a false)
        vals ++ [v]) vs
      let bs' := gs.foldl (fun vals g =>
        let v : BitVec (2 ^ n) := match g with
          | .and a b  => vals.getD a 0#(2 ^ n) &&& vals.getD b 0#(2 ^ n)
          | .xor a b  => vals.getD a 0#(2 ^ n) ^^^ vals.getD b 0#(2 ^ n)
          | .xnor a b => ~~~(vals.getD a 0#(2 ^ n) ^^^ vals.getD b 0#(2 ^ n))
          | .not a    => ~~~(vals.getD a 0#(2 ^ n))
        vals ++ [v]) bs
      bs'.length = vs'.length ∧
      ∀ idx, vs'.getD idx false = (bs'.getD idx 0#(2 ^ n)).getLsbD x.toNat := by
    intro gs
    induction gs with
    | nil => intro vs bs hlen heq; exact ⟨hlen, heq⟩
    | cons g rest ih =>
      intro vs bs hlen heq
      apply ih
      · simp [hlen]
      · intro idx
        rw [list_getD_append_single, list_getD_append_single, hlen]
        by_cases hlt : idx < vs.length
        · simp only [hlt, ↓reduceIte]
          exact heq idx
        · by_cases hidx : idx = vs.length
          · subst hidx
            simp only [Nat.lt_irrefl, ↓reduceIte]
            cases g with
            | and a b  => dsimp only; rw [BitVec.getLsbD_and, heq a, heq b]
            | xor a b  => dsimp only; rw [BitVec.getLsbD_xor, heq a, heq b]
            | xnor a b => dsimp only; rw [BitVec.getLsbD_not, BitVec.getLsbD_xor, heq a, heq b]; simp [hx]
            | not a    => dsimp only; rw [BitVec.getLsbD_not, heq a]; simp [hx]
          · simp only [hlt, hidx, ↓reduceIte, BitVec.getLsbD_zero]
  apply hstep
  · simp
  · intro idx
    by_cases hlt : idx < n
    · have h1 : ((List.range n).map fun i => x.getLsbD i).getD idx false = x.getLsbD idx := by
        simp [List.getD, hlt]
      have h2 : ((List.range n).map (initInputSlice n)).getD idx 0#(2 ^ n) = initInputSlice n idx := by
        simp [List.getD, hlt]
      rw [h1, h2, initInputSlice, bitVecPow2OfFn_getLsbD n _ x.toNat hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have h1 : ((List.range n).map fun i => x.getLsbD i).getD idx false = false := by
        simp [List.getD, hlt]
      have h2 : ((List.range n).map (initInputSlice n)).getD idx 0#(2 ^ n) = 0#(2 ^ n) := by
        simp [List.getD, hlt]
      rw [h1, h2]; simp

theorem checkBoolCircSlice_sound {n : Nat} (c : BoolCirc) (f : BitVec n → BitVec n)
    (h : checkBoolCircSlice n c f = true) :
    ∀ x : BitVec n, evalBoolCirc c x = f x := by
  intro x
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold evalBoolCirc
  rw [bitVecOfFn_getLsbD n _ i hi]
  rw [(evalBoolWiresSlice_sound c x).2]
  unfold checkBoolCircSlice at h
  rw [List.all_eq_true] at h
  have hi' := eq_of_beq (h i (List.mem_range.mpr hi))
  rw [hi', targetSlice, bitVecPow2OfFn_getLsbD n _ x.toNat x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Exact multiplicative (`AND`) depth of a `BoolCirc`. -/
def BoolCirc.andDepth (c : BoolCirc) : Nat :=
  let init : Array Nat := Array.replicate c.nIn 0
  let depths := c.gates.foldl (fun arr g =>
    let d := match g with
      | .and a b  => Nat.max (arr.getD a 0) (arr.getD b 0) + 1
      | .xor a b  => Nat.max (arr.getD a 0) (arr.getD b 0)
      | .xnor a b => Nat.max (arr.getD a 0) (arr.getD b 0)
      | .not a    => arr.getD a 0
    arr.push d) init
  c.outWires.foldl (fun acc w => Nat.max acc (depths.getD w 0)) 0

def BoolCirc.andCount (c : BoolCirc) : Nat :=
  c.gates.foldl (fun acc g => match g with | .and _ _ => acc + 1 | _ => acc) 0

def BoolCirc.xorCount (c : BoolCirc) : Nat :=
  c.gates.foldl (fun acc g => match g with | .xor _ _ => acc + 1 | _ => acc) 0

def BoolCirc.xnorCount (c : BoolCirc) : Nat :=
  c.gates.foldl (fun acc g => match g with | .xnor _ _ => acc + 1 | _ => acc) 0

def BoolCirc.notCount (c : BoolCirc) : Nat :=
  c.gates.foldl (fun acc g => match g with | .not _ => acc + 1 | _ => acc) 0

def BoolCirc.totalGates (c : BoolCirc) : Nat := c.gates.length

/-! ### 1. SKINNY-128 `S₈` at `AD = 3` (`{AND, XOR, NOT}`: 31 gates; `{AND, XOR, XNOR}`: 37 gates) -/

def skinny128S8MaskNot : BoolCirc :=
  { nIn := 8
    outWires := [38, 35, 18, 21, 30, 16, 14, 27]
    gates := [
      .not 7, .not 6, .not 3, .not 2, .not 1,
      .and 8 9, .xor 4 13,
      .and 10 11, .xor 0 15,
      .and 11 12, .xor 6 17,
      .xor 0 2, .and 19 10, .xor 1 20,
      .not 14, .not 16, .not 18, .not 21,
      .and 22 23, .xor 5 26,
      .xor 5 16, .and 22 28, .xor 3 29,
      .and 25 8,
      .and 25 24,
      .not 27,
      .and 24 33, .xor 7 34,
      .and 32 33, .xor 2 31, .xor 37 36
    ] }

theorem skinny128S8MaskNot_correct :
    skinny128S8MaskNot.wf = true ∧
    skinny128S8MaskNot.andDepth = 3 ∧
    skinny128S8MaskNot.andCount = 10 ∧
    skinny128S8MaskNot.xorCount = 11 ∧
    skinny128S8MaskNot.xnorCount = 0 ∧
    skinny128S8MaskNot.notCount = 10 ∧
    skinny128S8MaskNot.totalGates = 31 ∧
    ∀ x : BitVec 8, evalBoolCirc skinny128S8MaskNot x = skinny128S8Alg x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound skinny128S8MaskNot skinny128S8Alg (by decide)⟩

def skinny128S8MaskXnor : BoolCirc :=
  { nIn := 8
    outWires := [44, 40, 19, 23, 30, 15, 11, 27]
    gates := [
      .and 7 6, .xor 4 7, .xnor 6 8, .xor 9 10,
      .and 3 2, .xor 0 3, .xnor 2 12, .xor 13 14,
      .and 2 1, .xor 6 2, .xnor 1 16, .xor 17 18,
      .xor 0 2, .and 20 3, .xor 1 20, .xor 22 21,
      .xor 5 15,
      .and 11 15, .xnor 11 25, .xor 24 26,
      .and 11 24, .xor 3 24, .xor 29 28,
      .and 23 7, .xnor 23 7, .xor 31 32,
      .and 23 19, .xnor 23 19, .xor 34 35,
      .and 19 27, .xor 7 19, .xnor 27 37, .xor 38 39,
      .and 36 27, .xor 2 33, .xor 42 36, .xor 43 41
    ] }

theorem skinny128S8MaskXnor_correct :
    skinny128S8MaskXnor.wf = true ∧
    skinny128S8MaskXnor.andDepth = 3 ∧
    skinny128S8MaskXnor.andCount = 10 ∧
    skinny128S8MaskXnor.xorCount = 20 ∧
    skinny128S8MaskXnor.xnorCount = 7 ∧
    skinny128S8MaskXnor.notCount = 0 ∧
    skinny128S8MaskXnor.totalGates = 37 ∧
    ∀ x : BitVec 8, evalBoolCirc skinny128S8MaskXnor x = skinny128S8Alg x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound skinny128S8MaskXnor skinny128S8Alg (by decide)⟩

/-! ### 2. SKINNY-128 `S₈⁻¹` at `AD = 3` (`{AND, XOR, NOT}`: 30 gates; `{AND, XOR, XNOR}`: 37 gates) -/

def skinny128S8InvMaskNot : BoolCirc :=
  { nIn := 8
    outWires := [30, 28, 17, 15, 37, 21, 34, 19]
    gates := [
      .not 7, .not 6, .not 5, .not 3, .not 2, .not 1,
      .and 8 9, .xor 4 14,
      .and 11 13, .xor 0 16,
      .and 12 8, .xor 1 18,
      .and 9 10, .xor 7 20,
      .xor 1 7, .and 22 12,
      .not 15, .not 17, .not 19,
      .and 10 24, .xor 3 27,
      .and 25 24, .xor 5 29,
      .and 26 25,
      .not 28,
      .and 25 32, .xor 2 33,
      .and 31 32, .xor 6 23, .xor 36 35
    ] }

theorem skinny128S8InvMaskNot_correct :
    skinny128S8InvMaskNot.wf = true ∧
    skinny128S8InvMaskNot.andDepth = 3 ∧
    skinny128S8InvMaskNot.andCount = 10 ∧
    skinny128S8InvMaskNot.xorCount = 10 ∧
    skinny128S8InvMaskNot.xnorCount = 0 ∧
    skinny128S8InvMaskNot.notCount = 10 ∧
    skinny128S8InvMaskNot.totalGates = 30 ∧
    ∀ x : BitVec 8, evalBoolCirc skinny128S8InvMaskNot x = skinny128S8Inv x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound skinny128S8InvMaskNot skinny128S8Inv (by decide)⟩

def skinny128S8InvMaskXnor : BoolCirc :=
  { nIn := 8
    outWires := [33, 29, 15, 11, 44, 22, 40, 19]
    gates := [
      .xor 7 6,
      .and 7 6, .xnor 8 9, .xor 4 10,
      .and 3 1, .xor 0 3, .xnor 1 12, .xor 13 14,
      .and 2 7, .xor 1 2, .xnor 7 16, .xor 17 18,
      .and 6 5, .xnor 5 20, .xor 8 21,
      .xor 1 7, .and 23 2, .xor 23 24,
      .and 5 11, .xor 3 5, .xnor 11 26, .xor 27 28,
      .and 15 11, .xor 5 15, .xnor 11 30, .xor 31 32,
      .and 19 15, .xnor 19 15, .xor 34 35,
      .and 15 29, .xor 2 15, .xnor 29 37, .xor 38 39,
      .and 36 29, .xor 6 25, .xor 42 36, .xor 43 41
    ] }

theorem skinny128S8InvMaskXnor_correct :
    skinny128S8InvMaskXnor.wf = true ∧
    skinny128S8InvMaskXnor.andDepth = 3 ∧
    skinny128S8InvMaskXnor.andCount = 10 ∧
    skinny128S8InvMaskXnor.xorCount = 19 ∧
    skinny128S8InvMaskXnor.xnorCount = 8 ∧
    skinny128S8InvMaskXnor.notCount = 0 ∧
    skinny128S8InvMaskXnor.totalGates = 37 ∧
    ∀ x : BitVec 8, evalBoolCirc skinny128S8InvMaskXnor x = skinny128S8Inv x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound skinny128S8InvMaskXnor skinny128S8Inv (by decide)⟩

/-! ### 3. NIST FIPS 202 Keccak `χ₅⁻¹` & NIST SP 800-232 ASCON `S⁻¹` at `AD = 2` (`8 AND`) -/

def keccakChi5InvMask : BoolCirc :=
  { nIn := 5
    outWires := [24, 28, 32, 35, 39]
    gates := [
      .and 0 3,
      .xor 1 3, .xor 0 1, .xor 7 4,
      .and 6 8,
      .xor 7 2, .xor 10 3,
      .xor 1 4,
      .and 11 12,
      .xor 5 9,
      .xor 14 13,
      .not 1, .not 2, .not 4,
      .xor 0 2, .not 19,
      .xor 2 4, .xor 21 14,
      .and 22 16, .xor 23 0,
      .xor 0 3, .xor 25 15,
      .and 26 17, .xor 27 1,
      .xor 4 5, .and 29 16,
      .xor 30 2, .xor 31 9,
      .xor 19 15, .and 33 18, .xor 34 3,
      .xor 6 4, .xor 36 5,
      .and 37 20, .xor 38 15
    ] }

theorem keccakChi5InvMask_correct :
    keccakChi5InvMask.wf = true ∧
    keccakChi5InvMask.andDepth = 2 ∧
    keccakChi5InvMask.andCount = 8 ∧
    keccakChi5InvMask.xorCount = 23 ∧
    keccakChi5InvMask.xnorCount = 0 ∧
    keccakChi5InvMask.notCount = 4 ∧
    keccakChi5InvMask.totalGates = 35 ∧
    ∀ x : BitVec 5, evalBoolCirc keccakChi5InvMask x = keccakChi5Inv x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound keccakChi5InvMask keccakChi5Inv (by decide)⟩

def asconSInvMask : BoolCirc :=
  { nIn := 5
    outWires := [44, 38, 43, 31, 45]
    gates := [
      .xor 4 0, .xor 3 5, .not 2, .xor 1 7,
      .and 5 8, .xor 6 8, .xor 5 6, .xor 11 0,
      .and 10 12, .xor 11 7, .xor 14 8, .xor 6 0,
      .and 15 16, .xor 9 13, .xor 18 17, .not 6,
      .not 0, .xor 5 7, .not 22, .xor 7 0,
      .xor 24 18, .and 25 20, .xor 26 5, .xor 5 8,
      .xor 28 19, .and 29 2, .xor 30 6, .xor 0 9,
      .and 32 20, .xor 33 7, .xor 34 13, .xor 22 19,
      .and 36 21, .xor 37 8, .xor 10 0, .xor 39 9,
      .and 40 23, .xor 41 19,
      .xor 35 31, .xor 42 38, .xor 27 44
    ] }

theorem asconSInvMask_correct :
    asconSInvMask.wf = true ∧
    asconSInvMask.andDepth = 2 ∧
    asconSInvMask.andCount = 8 ∧
    asconSInvMask.xorCount = 29 ∧
    asconSInvMask.xnorCount = 0 ∧
    asconSInvMask.notCount = 4 ∧
    asconSInvMask.totalGates = 41 ∧
    ∀ x : BitVec 5, evalBoolCirc asconSInvMask x = asconSboxInv x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound asconSInvMask asconSboxInv (by decide)⟩

/-! ### 4. CRYPTO 2016 SKINNY-64 `S₄` & `S₄⁻¹` at `AD = 2` (`4 AND`) -/

def skinny64S4Mask : BoolCirc :=
  { nIn := 4
    outWires := [16, 14, 10, 8]
    gates := [
      .not 3, .not 2, .not 1,
      .and 4 5, .xor 0 7,
      .and 5 6, .xor 3 9,
      .not 8, .not 10,
      .and 6 11, .xor 2 13,
      .and 11 12, .xor 1 15
    ] }

theorem skinny64S4Mask_correct :
    skinny64S4Mask.wf = true ∧
    skinny64S4Mask.andDepth = 2 ∧
    skinny64S4Mask.andCount = 4 ∧
    skinny64S4Mask.xorCount = 4 ∧
    skinny64S4Mask.xnorCount = 0 ∧
    skinny64S4Mask.notCount = 5 ∧
    skinny64S4Mask.totalGates = 13 ∧
    ∀ x : BitVec 4, evalBoolCirc skinny64S4Mask x = skinny64S4Alg x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound skinny64S4Mask skinny64S4Alg (by decide)⟩

def skinny64S4InvMask : BoolCirc :=
  { nIn := 4
    outWires := [17, 7, 10, 14]
    gates := [
      .not 3, .not 2,
      .and 4 5, .xor 0 6,
      .xor 0 2, .and 8 4, .xor 1 9,
      .not 10, .not 7,
      .and 11 12, .xor 2 13,
      .xor 2 7, .and 15 11, .xor 3 16
    ] }

theorem skinny64S4InvMask_correct :
    skinny64S4InvMask.wf = true ∧
    skinny64S4InvMask.andDepth = 2 ∧
    skinny64S4InvMask.andCount = 4 ∧
    skinny64S4InvMask.xorCount = 6 ∧
    skinny64S4InvMask.xnorCount = 0 ∧
    skinny64S4InvMask.notCount = 4 ∧
    skinny64S4InvMask.totalGates = 14 ∧
    ∀ x : BitVec 4, evalBoolCirc skinny64S4InvMask x = skinny64S4Inv x :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   checkBoolCircSlice_sound skinny64S4InvMask skinny64S4Inv (by decide)⟩

end NistQuantum
