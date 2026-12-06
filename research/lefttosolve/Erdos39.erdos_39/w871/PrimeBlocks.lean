import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Finite Erdős–Turán blocks

For an odd prime `p`, the integers `2*p*x + (x^2 % p)` with `x < p`
form a Sidon set. The placement lemma gives a lower bound for its intersection
with a dyadic interval from any certified collection of suitable indices.
-/

namespace SidonPrimeBlocks

def encode (p x : ℕ) : ℕ := 2 * p * x + x ^ 2 % p

private theorem highDigit {base x y a b : ℕ} (ha : a < base) (hb : b < base)
    (he : base * x + a = base * y + b) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have hle := Nat.mul_le_mul_left base (show x + 1 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  · exact h
  · have hle := Nat.mul_le_mul_left base (show y + 1 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega

/-- Adjacent occupied input indices are separated by more than a full
low-digit range. This bound is uniform across all indices. -/
theorem encode_gap {p x y : ℕ} (hp : 0 < p) (hxy : x < y) :
    encode p x + p < encode p y := by
  have hle := Nat.mul_le_mul_left (2 * p) (show x + 1 ≤ y by omega)
  rw [Nat.mul_add, Nat.mul_one] at hle
  have hr := Nat.mod_lt (x ^ 2) hp
  unfold encode
  omega

theorem encode_strictMono {p : ℕ} (hp : 0 < p) : StrictMono (encode p) := by
  intro x y hxy
  have h := encode_gap hp hxy
  omega

private theorem liftEqual {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hv

private theorem fieldPair {K : Type*} [Field K] (htwo : (2 : K) ≠ 0)
    {x y u v : K} (hs : x + y = u + v) (hq : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hprod : 2 * ((x - u) * (x - v)) = 0 := by
    linear_combination hq - (y + u + v - x) * hs
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left htwo) with hu | hv
  · have hx := sub_eq_zero.mp hu
    exact Or.inl ⟨hx, by linear_combination hs - hx⟩
  · have hx := sub_eq_zero.mp hv
    exact Or.inr ⟨hx, by linear_combination hs - hx⟩

theorem equalSums {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {x y u v : ℕ} (hx : x < p) (hy : y < p) (hu : u < p) (hv : v < p)
    (he : encode p x + encode p y = encode p u + encode p v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hp0 : 0 < p := by omega
  have residues (a b : ℕ) : a ^ 2 % p + b ^ 2 % p < 2 * p := by
    have ha := Nat.mod_lt (a ^ 2) hp0
    have hb := Nat.mod_lt (b ^ 2) hp0
    omega
  have expand (a b : ℕ) :
      2 * p * (a + b) + (a ^ 2 % p + b ^ 2 % p) = encode p a + encode p b := by
    unfold encode
    ring
  have digits : 2 * p * (x + y) + (x ^ 2 % p + y ^ 2 % p) =
      2 * p * (u + v) + (u ^ 2 % p + v ^ 2 % p) :=
    (expand x y).trans (he.trans (expand u v).symm)
  have hs := highDigit (residues x y) (residues u v) digits
  rw [hs] at digits
  have hq : x ^ 2 % p + y ^ 2 % p = u ^ 2 % p + v ^ 2 % p := by omega
  have fs : (x : ZMod p) + y = (u : ZMod p) + v := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hs
  have fq : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 =
      (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 := by
    simpa only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using
      congrArg (fun n : ℕ => (n : ZMod p)) hq
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hc : ((2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using hz
    have hzero : (2 : ℕ) = 0 := liftEqual hp hp0 hc
    omega
  rcases fieldPair htwo fs fq with h | h
  · exact Or.inl ⟨liftEqual hx hu h.1, liftEqual hy hv h.2⟩
  · exact Or.inr ⟨liftEqual hx hv h.1, liftEqual hy hu h.2⟩

theorem positiveDifference {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {x y u v : ℕ} (hx : x < p) (hy : y < p) (hu : u < p) (hv : v < p)
    (hxy : encode p y < encode p x) (huv : encode p v < encode p u)
    (he : encode p x - encode p y = encode p u - encode p v) : x = u ∧ y = v := by
  have hs : encode p x + encode p v = encode p u + encode p y := by omega
  rcases equalSums hp hx hv hu hy hs with h | h
  · exact ⟨h.1, h.2.symm⟩
  · have hbad := congrArg (encode p) h.1
    omega

def primeBlock (p : ℕ) : Finset ℕ := (Finset.range p).image (encode p)

theorem primeBlock_sidon {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    IsSidon (primeBlock p : Set ℕ) := by
  intro a ha b hb c hc d hd he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
  rcases equalSums hp (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
      (Finset.mem_range.mp hu) (Finset.mem_range.mp hv) he with h | h
  · exact Or.inl ⟨congrArg _ h.1, congrArg _ h.2⟩
  · exact Or.inr ⟨congrArg _ h.1, congrArg _ h.2⟩

/-- Any certified lower-digit index set supplies as many distinct points
in the requested interval. -/
theorem placed_card {p L : ℕ} (hp : 0 < p) (indices : Finset ℕ)
    (suitable : ∀ x ∈ indices, x < p ∧ L ≤ 2 * p * x ∧ 2 * p * x + p ≤ 2 * L) :
    indices.card ≤ (Finset.Ico L (2 * L) ∩ primeBlock p).card := by
  have sub : indices.image (encode p) ⊆ Finset.Ico L (2 * L) ∩ primeBlock p := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hxp, hlo, hhi⟩ := suitable x hx
    have hr := Nat.mod_lt (x ^ 2) hp
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_Ico.mpr ?_, Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hxp, rfl⟩⟩
    unfold encode
    omega
  simpa only [Finset.card_image_of_injective _ (encode_strictMono hp).injective] using
    Finset.card_le_card sub

end SidonPrimeBlocks
