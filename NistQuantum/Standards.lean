/-!
# Standardized Cryptographic Primitives in Pure-Kernel Lean 4.37.0

Zero-Mathlib, pure-kernel algebraic specifications (with machine-checked lookup-table
equivalences, bijectivity/inverse proofs, official test vectors, and cryptographic invariants)
for three prominent symmetric cryptographic designs:
1. **NIST SP 800-232 — ASCON**: 5-bit S-box `asconSboxAlg`, exact inverse `asconSboxInv`,
   differential uniformity `δ = 8`, nonlinearity `NL = 8`, affine equivalence to Keccak `χ₅`,
   and the five 64-bit circulant linear diffusion layers `asconSigma0..asconSigma4`.
2. **NIST FIPS 202 — SHA-3 / Keccak**: 5-bit nonlinear map `keccakChi5Alg` and exact inverse
   `keccakChi5Inv`.
3. **Beierle et al. (CRYPTO 2016) — SKINNY-128 & SKINNY-64** (lightweight tweakable block cipher
   family, core primitive of NIST LWC finalist Romulus): 8-bit `skinny128S8Alg` / `skinny128S8Inv`
   and 4-bit `skinny64S4Alg` / `skinny64S4Inv`, derived directly from their iterated NOR+permutation
   round definitions and checked against official CRYPTO 2016 Table 15 test vectors.
-/

namespace NistQuantum

/-! ### Bit-level helpers & balanced `O(n)` universal-quantification kernel helper -/

/-- Balanced binary-tree universal check over `[lo, lo + 2^n)` for `O(n)` kernel reduction depth. -/
def allPow2 (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, f     => f lo
  | n + 1, f => allPow2 lo n f && allPow2 (lo + 2 ^ n) n f

theorem allPow2_sound (lo n : Nat) (f : Nat → Bool) (h : allPow2 lo n f = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ n → f k = true := by
  induction n generalizing lo with
  | zero =>
    intro k h1 h2
    have hkeq : k = lo := by omega
    subst hkeq
    exact h
  | succ m ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    intro k h1 h2
    by_cases hlt : k < lo + 2 ^ m
    · exact ih lo h.1 k h1 hlt
    · exact ih (lo + 2 ^ m) h.2 k (by omega) (by omega)

theorem forall_bitvec_of_allPow2 {n : Nat} (f : BitVec n → Bool)
    (h : allPow2 0 n (fun k => f (BitVec.ofNat n k)) = true) :
    ∀ x : BitVec n, f x = true := by
  intro x
  have h1 := allPow2_sound 0 n (fun k => f (BitVec.ofNat n k)) h x.toNat (Nat.zero_le _) (by simpa using x.isLt)
  simpa [BitVec.ofNat_toNat] using h1

/-- Balanced binary-tree bitwise OR over `[lo, lo + 2^d)` (`O(d)` kernel depth). -/
def orPow2 (lo : Nat) : Nat → (Nat → Nat) → Nat
  | 0, f     => f lo
  | d + 1, f => orPow2 lo d f ||| orPow2 (lo + 2 ^ d) d f

private theorem testBit_one_shiftLeft (k i : Nat) :
    (1 <<< k).testBit i = (i == k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i = k
  · subst h; simp
  · by_cases hge : k ≤ i
    · have hpos : 1 ≤ i - k := by omega
      have hlt : 1 < 2 ^ (i - k) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) hpos
      have htb : Nat.testBit 1 (i - k) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
      simp [h, hge, htb]
    · simp [h, hge]

private theorem orPow2_testBit_bit (lo d i : Nat) (f : Nat → Bool) :
    (orPow2 lo d (fun k => if f k then 1 <<< k else 0)).testBit i =
      if lo ≤ i ∧ i < lo + 2 ^ d then f i else false := by
  induction d generalizing lo with
  | zero =>
    simp only [orPow2, Nat.pow_zero]
    by_cases h : i = lo
    · subst h
      have h1 : i ≤ i ∧ i < i + 1 := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      cases f i <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        testBit_one_shiftLeft, beq_self_eq_true, h1, and_self]
    · have h1 : ¬(lo ≤ i ∧ i < lo + 1) := by omega
      have hne : (i == lo) = false := beq_eq_false_iff_ne.mpr h
      cases f lo <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        testBit_one_shiftLeft, hne, h1]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    simp only [orPow2, Nat.testBit_or, ih lo, ih (lo + 2 ^ m)]
    by_cases h1 : lo ≤ i ∧ i < lo + 2 ^ m
    · have h2 : ¬(lo + 2 ^ m ≤ i ∧ i < lo + 2 ^ m + 2 ^ m) := by omega
      have h3 : lo ≤ i ∧ i < lo + 2 ^ (m + 1) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : lo + 2 ^ m ≤ i ∧ i < lo + 2 ^ m + 2 ^ m
      · have h3 : lo ≤ i ∧ i < lo + 2 ^ (m + 1) := by omega
        simp [h2, h3]
      · have h3 : ¬(lo ≤ i ∧ i < lo + 2 ^ (m + 1)) := by omega
        simp [h1, h2, h3]

/-- Pure-kernel `O(d)`-depth construction of `BitVec (2^d)` from `f : Nat → Bool`. -/
def bitVecPow2OfFn (d : Nat) (f : Nat → Bool) : BitVec (2 ^ d) :=
  BitVec.ofNat (2 ^ d) (orPow2 0 d fun k => if f k then 1 <<< k else 0)

theorem bitVecPow2OfFn_getLsbD (d : Nat) (f : Nat → Bool) (i : Nat) (hi : i < 2 ^ d) :
    (bitVecPow2OfFn d f).getLsbD i = f i := by
  unfold bitVecPow2OfFn
  rw [BitVec.getLsbD_ofNat, orPow2_testBit_bit]
  simp [hi]

/-- Pure-kernel construction of a `BitVec n` from its bit predicate `f : Nat → Bool`. -/
def bitVecOfFnAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bitVecOfFnAux f k ||| (if f k then 1 <<< k else 0)

def bitVecOfFn (n : Nat) (f : Nat → Bool) : BitVec n :=
  BitVec.ofNat n (bitVecOfFnAux f n)

private theorem bitVecOfFnAux_testBit (f : Nat → Bool) (k i : Nat) :
    (bitVecOfFnAux f k).testBit i = if i < k then f i else false := by
  induction k with
  | zero => simp [bitVecOfFnAux]
  | succ m ih =>
    simp only [bitVecOfFnAux, Nat.testBit_or, ih]
    by_cases him : i < m
    · have hlt : i < m + 1 := by omega
      have hne : (i == m) = false := beq_eq_false_iff_ne.mpr (by omega)
      cases f m <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
        testBit_one_shiftLeft, hne, him, hlt, Bool.or_false]
    · by_cases heq : i = m
      · subst heq
        have hlt : i < i + 1 := Nat.lt_succ_self i
        have hself : ¬(i < i) := Nat.lt_irrefl i
        cases f i <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
          testBit_one_shiftLeft, beq_self_eq_true, hlt, hself, Bool.false_or]
      · have hnot : ¬(i < m + 1) := by omega
        have hne : (i == m) = false := beq_eq_false_iff_ne.mpr heq
        cases f m <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit,
          testBit_one_shiftLeft, hne, him, hnot, Bool.or_false]

theorem bitVecOfFn_getLsbD (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f i := by
  unfold bitVecOfFn
  rw [BitVec.getLsbD_ofNat, bitVecOfFnAux_testBit]
  simp [hi]

private def bitAt (n : Nat) (x : BitVec n) (i : Nat) : Bool :=
  x.getLsbD i

private def packBits4 (b0 b1 b2 b3 : Bool) : BitVec 4 :=
  BitVec.ofNat 4
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
     (if b2 then 4 else 0) + (if b3 then 8 else 0))

private def packBits5 (b0 b1 b2 b3 b4 : Bool) : BitVec 5 :=
  BitVec.ofNat 5
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
     (if b2 then 4 else 0) + (if b3 then 8 else 0) +
     (if b4 then 16 else 0))

private def packBits8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  BitVec.ofNat 8
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
     (if b2 then 4 else 0) + (if b3 then 8 else 0) +
     (if b4 then 16 else 0) + (if b5 then 32 else 0) +
     (if b6 then 64 else 0) + (if b7 then 128 else 0))

/-! ### 1. NIST FIPS 202 — Keccak / SHA-3 `χ₅` and `χ₅⁻¹` -/

/-- Exact NIST FIPS 202 Keccak 5-bit `χ₅` algebraic definition:
    `y[i] = x[i] ⊕ ((¬x[(i+1) mod 5]) ∧ x[(i+2) mod 5])`. -/
def keccakChi5Alg (x : BitVec 5) : BitVec 5 :=
  let b0 := bitAt 5 x 0
  let b1 := bitAt 5 x 1
  let b2 := bitAt 5 x 2
  let b3 := bitAt 5 x 3
  let b4 := bitAt 5 x 4
  packBits5
    (xor b0 ((!b1) && b2))
    (xor b1 ((!b2) && b3))
    (xor b2 ((!b3) && b4))
    (xor b3 ((!b4) && b0))
    (xor b4 ((!b0) && b1))

/-- Exact algebraic inverse `χ₅⁻¹` (degree 3 on every coordinate). -/
def keccakChi5Inv (y : BitVec 5) : BitVec 5 :=
  let y0 := bitAt 5 y 0
  let y1 := bitAt 5 y 1
  let y2 := bitAt 5 y 2
  let y3 := bitAt 5 y 3
  let y4 := bitAt 5 y 4
  let q0 := y0 && y3
  let q1 := (xor y1 y3) && (xor (xor y0 y1) y4)
  let q2 := (xor (xor (xor y0 y1) y2) y3) && (xor y1 y4)
  let x0 := xor (xor (xor (xor y2 y4) q0) q1 && !y1) y0
  let x1 := xor (xor (xor (xor (xor y0 y3) q0) q1) q2 && !y2) y1
  let x2 := xor (xor ((xor y4 q0) && !y1) y2) q1
  let x3 := xor (xor (xor (xor (xor y0 y2) q0) q1) q2 && !y4) y3
  let x4 := xor (xor (xor (xor (xor (xor y1 y3) y4) q0 && !(xor y0 y2)) q0) q1) q2
  packBits5 x0 x1 x2 x3 x4

theorem keccakChi5_inv_left : ∀ x : BitVec 5, keccakChi5Inv (keccakChi5Alg x) = x := by
  decide

theorem keccakChi5_inv_right : ∀ y : BitVec 5, keccakChi5Alg (keccakChi5Inv y) = y := by
  decide

/-! ### 2. NIST SP 800-232 — ASCON 5-Bit S-Box, Inverse & 64-Bit Circulant Linear Layer -/

/-- Exact NIST SP 800-232 ASCON 5-bit S-box algebraic bitslice definition
    (MSB = `x₀`, LSB = `x₄`, matching NIST SP 800-232 Table 2). -/
def asconSboxAlg (x : BitVec 5) : BitVec 5 :=
  let x0 := bitAt 5 x 4
  let x1 := bitAt 5 x 3
  let x2 := bitAt 5 x 2
  let x3 := bitAt 5 x 1
  let x4 := bitAt 5 x 0
  let x0 := xor x0 x4
  let x4 := xor x4 x3
  let x2 := xor x2 x1
  let t0 := (!x0) && x1
  let t1 := (!x1) && x2
  let t2 := (!x2) && x3
  let t3 := (!x3) && x4
  let t4 := (!x4) && x0
  let x0 := xor x0 t1
  let x1 := xor x1 t2
  let x2 := xor x2 t3
  let x3 := xor x3 t4
  let x4 := xor x4 t0
  let x1 := xor x1 x0
  let x0 := xor x0 x4
  let x3 := xor x3 x2
  let x2 := !x2
  packBits5 x4 x3 x2 x1 x0

/-- Official NIST SP 800-232 Table 2 ASCON S-box lookup table. -/
def asconSboxTable : Array (BitVec 5) :=
  #[0x04#5, 0x0b#5, 0x1f#5, 0x14#5, 0x1a#5, 0x15#5, 0x09#5, 0x02#5,
    0x1b#5, 0x05#5, 0x08#5, 0x12#5, 0x1d#5, 0x03#5, 0x06#5, 0x1c#5,
    0x1e#5, 0x13#5, 0x07#5, 0x0e#5, 0x00#5, 0x0d#5, 0x11#5, 0x18#5,
    0x10#5, 0x0c#5, 0x01#5, 0x19#5, 0x16#5, 0x0a#5, 0x0f#5, 0x17#5]

theorem asconSbox_eq_table : ∀ x : BitVec 5, asconSboxAlg x = asconSboxTable[x.toNat]! := by
  decide

/-- Affine pre-layer mapping ASCON bit order to Keccak `χ₅` input order. -/
def asconPreAffine (x : BitVec 5) : BitVec 5 :=
  let x0 := bitAt 5 x 4
  let x1 := bitAt 5 x 3
  let x2 := bitAt 5 x 2
  let x3 := bitAt 5 x 1
  let x4 := bitAt 5 x 0
  packBits5 (xor x0 x4) x1 (xor x2 x1) x3 (xor x4 x3)

/-- Affine post-layer mapping Keccak `χ₅` output order to ASCON bit order. -/
def asconPostAffine (v : BitVec 5) : BitVec 5 :=
  let v0 := bitAt 5 v 0
  let v1 := bitAt 5 v 1
  let v2 := bitAt 5 v 2
  let v3 := bitAt 5 v 3
  let v4 := bitAt 5 v 4
  let w1 := xor v1 v0
  let w0 := xor v0 v4
  let w3 := xor v3 v2
  let w2 := !v2
  packBits5 v4 w3 w2 w1 w0

/-- Inverse of `asconPreAffine`. -/
def asconPreAffineInv (u : BitVec 5) : BitVec 5 :=
  let u0 := bitAt 5 u 0
  let u1 := bitAt 5 u 1
  let u2 := bitAt 5 u 2
  let u3 := bitAt 5 u 3
  let u4 := bitAt 5 u 4
  let x1 := u1
  let x3 := u3
  let x2 := xor u2 x1
  let x4 := xor u4 x3
  let x0 := xor u0 x4
  packBits5 x4 x3 x2 x1 x0

/-- Inverse of `asconPostAffine`. -/
def asconPostAffineInv (w : BitVec 5) : BitVec 5 :=
  let w0 := bitAt 5 w 4
  let w1 := bitAt 5 w 3
  let w2 := bitAt 5 w 2
  let w3 := bitAt 5 w 1
  let w4 := bitAt 5 w 0
  let v4 := w4
  let v0 := xor w0 v4
  let v1 := xor w1 v0
  let v2 := !w2
  let v3 := xor w3 v2
  packBits5 v0 v1 v2 v3 v4

/-- Exact algebraic inverse of the NIST SP 800-232 ASCON S-box. -/
def asconSboxInv (y : BitVec 5) : BitVec 5 :=
  asconPreAffineInv (keccakChi5Inv (asconPostAffineInv y))

theorem asconSbox_affine_equiv_keccakChi5 :
    ∀ x : BitVec 5, asconSboxAlg x = asconPostAffine (keccakChi5Alg (asconPreAffine x)) := by
  decide

theorem asconSbox_inv_left : ∀ x : BitVec 5, asconSboxInv (asconSboxAlg x) = x := by
  decide

theorem asconSbox_inv_right : ∀ y : BitVec 5, asconSboxAlg (asconSboxInv y) = y := by
  decide

/-- Exact DDT entry count for any 5-bit S-box. -/
def ddtCount5 (f : BitVec 5 → BitVec 5) (dx dy : BitVec 5) : Nat :=
  (List.range 32).foldl
    (fun acc k =>
      let x := BitVec.ofNat 5 k
      if (f (x ^^^ dx) ^^^ f x) == dy then acc + 1 else acc) 0

theorem asconSbox_diff_uniformity_8 :
    ∀ dx dy : BitVec 5, dx ≠ 0#5 → ddtCount5 asconSboxAlg dx dy ≤ 8 := by
  decide

/-- Parity of the popcount of a 5-bit vector (exact `⟨a, b⟩` over `𝔽₂⁵`). -/
def dot5 (a b : BitVec 5) : Bool :=
  let c := a &&& b
  xor (bitAt 5 c 0) (xor (bitAt 5 c 1) (xor (bitAt 5 c 2) (xor (bitAt 5 c 3) (bitAt 5 c 4))))

/-- Absolute Walsh–Hadamard coefficient `|W_f(a, b)|` for a 5-bit S-box. -/
def walshAbs5 (f : BitVec 5 → BitVec 5) (a b : BitVec 5) : Nat :=
  let s : Int := (List.range 32).foldl
    (fun acc k =>
      let x := BitVec.ofNat 5 k
      if xor (dot5 a x) (dot5 b (f x)) then acc - 1 else acc + 1) 0
  s.natAbs

/-- Exact nonlinearity `NL(S_ASCON) = 2⁴ − ½ max |W| = 16 − 8 = 8` (i.e., `|W| ≤ 16`, attained at `(3, 1)`). -/
theorem asconSbox_nonlinearity_8 :
    (∀ a b : BitVec 5, b ≠ 0#5 → walshAbs5 asconSboxAlg a b ≤ 16) ∧
    walshAbs5 asconSboxAlg 3#5 1#5 = 16 := by
  refine ⟨?_, by decide⟩
  intro a b hb
  have hall : allPow2 0 5 (fun ka => allPow2 0 5 (fun kb =>
      decide (BitVec.ofNat 5 kb = 0#5 ∨ walshAbs5 asconSboxAlg (BitVec.ofNat 5 ka) (BitVec.ofNat 5 kb) ≤ 16))) = true := by
    decide
  have h1 := allPow2_sound 0 5 _ hall a.toNat (Nat.zero_le _) (by simpa using a.isLt)
  have h2 := allPow2_sound 0 5 _ h1 b.toNat (Nat.zero_le _) (by simpa using b.isLt)
  simp only [BitVec.ofNat_toNat, decide_eq_true_eq] at h2
  rcases h2 with h0 | hle
  · exact absurd h0 hb
  · exact hle

/-- Exact 64-bit circular right rotation `x ⋙ r` (`0 ≤ r < 64`). -/
def rotr64 (x : BitVec 64) (r : Nat) : BitVec 64 :=
  (x >>> r) ||| (x <<< (64 - r))

/-- NIST SP 800-232 ASCON circulant word diffusion `Σ(r1, r2)(x) = x ⊕ (x ⋙ r1) ⊕ (x ⋙ r2)`. -/
def asconSigma (r1 r2 : Nat) (x : BitVec 64) : BitVec 64 :=
  x ^^^ rotr64 x r1 ^^^ rotr64 x r2

def asconSigma0 (x : BitVec 64) : BitVec 64 := asconSigma 19 28 x
def asconSigma1 (x : BitVec 64) : BitVec 64 := asconSigma 61 39 x
def asconSigma2 (x : BitVec 64) : BitVec 64 := asconSigma 1 6 x
def asconSigma3 (x : BitVec 64) : BitVec 64 := asconSigma 10 17 x
def asconSigma4 (x : BitVec 64) : BitVec 64 := asconSigma 7 41 x

/-! ### 3. Beierle et al. (CRYPTO 2016) — SKINNY-128 (`S₈`, `S₈⁻¹`) and SKINNY-64 (`S₄`, `S₄⁻¹`) -/

private structure Bits8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool

private def unpackBits8 (x : BitVec 8) : Bits8 :=
  ⟨bitAt 8 x 0, bitAt 8 x 1, bitAt 8 x 2, bitAt 8 x 3,
   bitAt 8 x 4, bitAt 8 x 5, bitAt 8 x 6, bitAt 8 x 7⟩

private def packStruct8 (s : Bits8) : BitVec 8 :=
  packBits8 s.b0 s.b1 s.b2 s.b3 s.b4 s.b5 s.b6 s.b7

/-- One SKINNY-128 `S₈` NOR+XOR layer: `b₄ ⊕= ¬(b₇ ∨ b₆)`, `b₀ ⊕= ¬(b₃ ∨ b₂)`. -/
private def skinny128NorStep (s : Bits8) : Bits8 :=
  ⟨xor s.b0 !(s.b3 || s.b2), s.b1, s.b2, s.b3,
   xor s.b4 !(s.b7 || s.b6), s.b5, s.b6, s.b7⟩

/-- SKINNY-128 inter-round bit permutation `[b₅, b₃, b₀, b₄, b₆, b₇, b₁, b₂]`. -/
private def skinny128Perm (s : Bits8) : Bits8 :=
  ⟨s.b5, s.b3, s.b0, s.b4, s.b6, s.b7, s.b1, s.b2⟩

/-- Inverse of `skinny128Perm`. -/
private def skinny128PermInv (s : Bits8) : Bits8 :=
  ⟨s.b2, s.b6, s.b7, s.b1, s.b3, s.b0, s.b4, s.b5⟩

/-- Final swap of bits 1 and 2 in SKINNY-128 `S₈`. -/
private def skinny128FinalSwap (s : Bits8) : Bits8 :=
  ⟨s.b0, s.b2, s.b1, s.b3, s.b4, s.b5, s.b6, s.b7⟩

/-- Exact CRYPTO 2016 SKINNY-128 8-bit S-box `S₈` (4 iterated NOR+permutation rounds). -/
def skinny128S8Alg (x : BitVec 8) : BitVec 8 :=
  let s0 := unpackBits8 x
  let s1 := skinny128Perm (skinny128NorStep s0)
  let s2 := skinny128Perm (skinny128NorStep s1)
  let s3 := skinny128Perm (skinny128NorStep s2)
  packStruct8 (skinny128FinalSwap (skinny128NorStep s3))

/-- Exact algebraic inverse `S₈⁻¹` of SKINNY-128 `S₈`. -/
def skinny128S8Inv (y : BitVec 8) : BitVec 8 :=
  let s4 := unpackBits8 y
  let s3 := skinny128NorStep (skinny128FinalSwap s4)
  let s2 := skinny128NorStep (skinny128PermInv s3)
  let s1 := skinny128NorStep (skinny128PermInv s2)
  packStruct8 (skinny128NorStep (skinny128PermInv s1))

theorem skinny128S8_inv_left : ∀ x : BitVec 8, skinny128S8Inv (skinny128S8Alg x) = x := by
  intro x
  exact eq_of_beq (forall_bitvec_of_allPow2 (fun v => skinny128S8Inv (skinny128S8Alg v) == v) (by decide) x)

theorem skinny128S8_inv_right : ∀ y : BitVec 8, skinny128S8Alg (skinny128S8Inv y) = y := by
  intro y
  exact eq_of_beq (forall_bitvec_of_allPow2 (fun v => skinny128S8Alg (skinny128S8Inv v) == v) (by decide) y)

/-- Official CRYPTO 2016 Table 15 SKINNY-128 `S₈` test vectors. -/
theorem skinny128S8_test_vectors :
    skinny128S8Alg 0x00#8 = 0x65#8 ∧
    skinny128S8Alg 0x01#8 = 0x4c#8 ∧
    skinny128S8Alg 0x02#8 = 0x6a#8 ∧
    skinny128S8Alg 0x03#8 = 0x42#8 ∧
    skinny128S8Alg 0x04#8 = 0x4b#8 ∧
    skinny128S8Alg 0x05#8 = 0x63#8 ∧
    skinny128S8Alg 0x06#8 = 0x43#8 ∧
    skinny128S8Alg 0x07#8 = 0x6b#8 ∧
    skinny128S8Alg 0xff#8 = 0xff#8 := by
  decide

private structure Bits4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool

private def unpackBits4 (x : BitVec 4) : Bits4 :=
  ⟨bitAt 4 x 0, bitAt 4 x 1, bitAt 4 x 2, bitAt 4 x 3⟩

private def packStruct4 (s : Bits4) : BitVec 4 :=
  packBits4 s.b0 s.b1 s.b2 s.b3

/-- One SKINNY-64 `S₄` NOR+XOR step: `b₀ ⊕= ¬(b₃ ∨ b₂)`. -/
private def skinny64NorStep (s : Bits4) : Bits4 :=
  ⟨xor s.b0 !(s.b3 || s.b2), s.b1, s.b2, s.b3⟩

private def skinny64Rot (s : Bits4) : Bits4 :=
  ⟨s.b3, s.b0, s.b1, s.b2⟩

private def skinny64RotInv (s : Bits4) : Bits4 :=
  ⟨s.b1, s.b2, s.b3, s.b0⟩

/-- Exact CRYPTO 2016 SKINNY-64 4-bit S-box `S₄` (4 iterated NOR+rotation rounds). -/
def skinny64S4Alg (x : BitVec 4) : BitVec 4 :=
  let s0 := unpackBits4 x
  let s1 := skinny64Rot (skinny64NorStep s0)
  let s2 := skinny64Rot (skinny64NorStep s1)
  let s3 := skinny64Rot (skinny64NorStep s2)
  packStruct4 (skinny64NorStep s3)

/-- Exact algebraic inverse `S₄⁻¹` of SKINNY-64 `S₄`. -/
def skinny64S4Inv (y : BitVec 4) : BitVec 4 :=
  let s4 := unpackBits4 y
  let s3 := skinny64NorStep s4
  let s2 := skinny64NorStep (skinny64RotInv s3)
  let s1 := skinny64NorStep (skinny64RotInv s2)
  packStruct4 (skinny64NorStep (skinny64RotInv s1))

theorem skinny64S4_inv_left : ∀ x : BitVec 4, skinny64S4Inv (skinny64S4Alg x) = x := by
  intro x
  exact eq_of_beq (forall_bitvec_of_allPow2 (fun v => skinny64S4Inv (skinny64S4Alg v) == v) (by decide) x)

theorem skinny64S4_inv_right : ∀ y : BitVec 4, skinny64S4Alg (skinny64S4Inv y) = y := by
  intro y
  exact eq_of_beq (forall_bitvec_of_allPow2 (fun v => skinny64S4Alg (skinny64S4Inv v) == v) (by decide) y)

/-- Official CRYPTO 2016 SKINNY-64 `S₄` lookup-table verification. -/
def skinny64S4Table : Array (BitVec 4) :=
  #[0xc#4, 0x6#4, 0x9#4, 0x0#4, 0x1#4, 0xa#4, 0x2#4, 0xb#4,
    0x3#4, 0x8#4, 0x5#4, 0xd#4, 0x4#4, 0xe#4, 0x7#4, 0xf#4]

theorem skinny64S4_eq_table : ∀ x : BitVec 4, skinny64S4Alg x = skinny64S4Table[x.toNat]! := by
  decide

end NistQuantum
