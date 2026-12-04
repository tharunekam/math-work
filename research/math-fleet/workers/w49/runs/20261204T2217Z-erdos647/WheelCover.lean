module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.ModEq

/-!
# Exact shift adapter and finite divisor certificates for Erdős 647

These helpers retain the canonical supremum and divisor-count definitions.
They do not prove or refute the full existence question.
-/

@[expose] public section

namespace W49.FrontierWheelMath

open ArithmeticFunction.sigma

/-- The exact inequality in the canonical Erdős 647 existence question. -/
def Good (n : ℕ) : Prop :=
  (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2

/-- Reflecting `m < n` to the positive shift `k = n - m` preserves the full condition.
The equivalence also holds at zero, where both sides are vacuous. -/
theorem good_iff_shift (n : ℕ) :
    Good n ↔ ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2 := by
  rw [Good, ciSup_le_iff' (Set.finite_range _).bddAbove]
  constructor
  · intro h k hk hkn
    have hlt : n - k < n := by omega
    have hm := h ⟨n - k, hlt⟩
    change n - k + σ 0 (n - k) ≤ n + 2 at hm
    omega
  · intro h m
    have hk : 0 < n - (m : ℕ) := by omega
    have hkn : n - (m : ℕ) ≤ n := Nat.sub_le _ _
    have hm := h (n - (m : ℕ)) hk hkn
    have hsub : n - (n - (m : ℕ)) = (m : ℕ) := by omega
    rw [hsub] at hm
    omega

/-- A failed supremum inequality has one exact shifted witness. -/
theorem not_good_iff_exists_shift (n : ℕ) :
    ¬ Good n ↔ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ k + 2 < σ 0 (n - k) := by
  rw [good_iff_shift]
  simp only [not_forall, exists_prop, not_le]

/-- A finite set of divisors and its distinct complementary divisors give a lower bound. -/
theorem two_mul_card_le_divisors_card_of_disjoint
    {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ)
    (hdiv : ∀ d ∈ s, d ∣ m)
    (hdisjoint : Disjoint s (s.image fun d => m / d)) :
    2 * s.card ≤ m.divisors.card := by
  have hsubset : s ∪ s.image (fun d => m / d) ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_divisors.mpr ⟨hdiv d hd, hm⟩
    · rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdiv a ha), hm⟩
  have hcard : (s.image fun d => m / d).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hm (hdiv a ha) (hdiv b hb)).mp hab
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, hcard] at hle
  omega

/-- If all listed divisors are at most `B` and `B² < m`, their complements are
strictly above `B`, so every listed divisor contributes two distinct divisors. -/
theorem two_mul_card_le_divisors_card_of_sq_lt
    {m B : ℕ} (s : Finset ℕ) (hm : B ^ 2 < m)
    (hdiv : ∀ d ∈ s, d ∣ m) (hbound : ∀ d ∈ s, d ≤ B) :
    2 * s.card ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  apply two_mul_card_le_divisors_card_of_disjoint hm0 s hdiv
  apply Finset.disjoint_left.mpr
  intro d hd himage
  rcases Finset.mem_image.mp himage with ⟨a, ha, rfl⟩
  have hlarge : B < m / a := by
    apply (Nat.lt_div_iff_mul_lt' (hdiv a ha) B).mpr
    calc
      a * B ≤ B * B := Nat.mul_le_mul_right B (hbound a ha)
      _ < m := by simpa [pow_two] using hm
  exact (Nat.not_le_of_gt hlarge) (hbound (m / a) hd)

/-- A strict finite divisor certificate at one positive shift rules out `Good n`. -/
theorem not_good_of_shift_certificate
    {n k B : ℕ} (s : Finset ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (hsquare : B ^ 2 < n - k)
    (hdiv : ∀ d ∈ s, d ∣ n - k) (hbound : ∀ d ∈ s, d ≤ B)
    (hcard : k + 2 < 2 * s.card) :
    ¬ Good n := by
  intro hgood
  have hu := (good_iff_shift n).mp hgood k hk hkn
  have hl := two_mul_card_le_divisors_card_of_sq_lt s hsquare hdiv hbound
  rw [← ArithmeticFunction.sigma_zero_apply] at hl
  omega

/-- A divisibility condition at a backward shift lifts from a residue class. -/
theorem shift_divisor_of_modEq
    {n r q k d : ℕ} (hn : n ≡ r [MOD q]) (hd : d ∣ q)
    (hr : r ≡ k [MOD d]) :
    d ∣ n - k := by
  exact ((hn.of_dvd hd).trans hr).symm.dvd'

/-- A residue certificate excludes every sufficiently large member of its class.
This certifies one residue class; it makes no assumption that a finite cover exists. -/
theorem not_good_of_residue_certificate
    {n r q k B : ℕ} (s : Finset ℕ) (hn : n ≡ r [MOD q])
    (hk : 0 < k) (hkn : k ≤ n) (hsquare : B ^ 2 < n - k)
    (hmod : ∀ d ∈ s, d ∣ q) (hshift : ∀ d ∈ s, r ≡ k [MOD d])
    (hbound : ∀ d ∈ s, d ≤ B) (hcard : k + 2 < 2 * s.card) :
    ¬ Good n := by
  apply not_good_of_shift_certificate s hk hkn hsquare ?_ hbound hcard
  intro d hd
  exact shift_divisor_of_modEq hn (hmod d hd) (hshift d hd)

/- The preceding adapter and finite-set soundness proofs are copied from verified
ShiftCertificate.lean, SHA-256 c16eb39a557a766bc727a6d4b1a6c0d1410f20c67bd53261a65965ccd2765478. -/

/-- Soundness of one sieve hit: all divisors of k*p and their complements
exceed the budget once k and the prime p are coprime, both divide n-k,
and the common cutoff is strictly below the square root. -/
theorem not_good_of_prime_sieve_hit {n k p : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hp : p.Prime) (hcop : k.Coprime p)
    (hkdiv : k ∣ n-k) (hpdiv : p ∣ n-k)
    (hsquare : (k*p)^2 < n-k) (hmargin : k+2 < 4*k.divisors.card) :
    ¬ Good n := by
  have hmul : k*p ∣ n-k := hcop.mul_dvd_of_dvd_of_dvd hkdiv hpdiv
  apply not_good_of_shift_certificate (k := k) (B := k*p) (k*p).divisors
    hk hkn hsquare
  · intro d hd
    exact (Nat.dvd_of_mem_divisors hd).trans hmul
  · intro d hd
    exact Nat.le_of_dvd (Nat.mul_pos hk hp.pos) (Nat.dvd_of_mem_divisors hd)
  · rw [hcop.card_divisors_mul, hp.divisors, Finset.card_pair (Ne.symm hp.ne_one)]
    omega

/-- Multiples of a wheel rejected by one modular residue rule satisfy the
same exact canonical negation, independently of the other sieve rules. -/
theorem not_good_of_wheel_prime_residue {W t k p : ℕ}
    (hk : 0 < k) (hkn : k ≤ W*t) (hkw : k ∣ W)
    (hp : p.Prime) (hwp : W.Coprime p)
    (hres : W*t ≡ k [MOD p]) (hsquare : (k*p)^2 < W*t-k)
    (hmargin : k+2 < 4*k.divisors.card) : ¬ Good (W*t) := by
  apply not_good_of_prime_sieve_hit hk hkn hp (Nat.Coprime.of_dvd_left hkw hwp)
    (Nat.dvd_sub (hkw.trans (Nat.dvd_mul_right W t)) (dvd_refl k))
    hres.symm.dvd' hsquare hmargin

/-- Exact list used by the thirteen-shift sieve; each shift divides the
wheel and has enough distinct seeds before taking complementary divisors. -/
theorem thirteen_shift_margins :
    ∀ k ∈ ([1,2,3,4,6,12,8,24,5,9,10,18,20] : List ℕ),
      k ∣ 360360 ∧ k+2 < 4*k.divisors.card := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


end W49.FrontierWheelMath

/-! The preceding divisor lemmas are W13's `PrimeSieveSoundness.lean`, with a
local namespace. The following verifier proves the interpretation of a periodic
bit mask. The arithmetic data never enters the proof as a hypothesis. -/
namespace W49.WheelCover

abbrev shifts : List ℕ := [1,2,3,4,6,12,8,24,5,9,10,18,20]

/-- Arithmetic soundness of one sieve hit, uniformly on all the new interval. -/
theorem hit_excludes {t p k : ℕ} (hlarge : 10000000000000 < 360360*t)
    (hk : k ∈ shifts) (prime : p.Prime) (small : p ≤ 16381) (cop : Nat.Coprime 360360 p)
    (residue : 360360*t ≡ k [MOD p]) : ¬ W49.FrontierWheelMath.Good (360360*t) := by
  obtain ⟨div, margin⟩ := W49.FrontierWheelMath.thirteen_shift_margins k hk
  have bounds : 0 < k ∧ k ≤ 24 := by
    simp only [shifts, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have sq := Nat.pow_le_pow_left (Nat.mul_le_mul bounds.2 small) 2
  exact W49.FrontierWheelMath.not_good_of_wheel_prime_residue bounds.1 (by omega) div prime cop
    residue (by omega) margin

/-- Each bit asserts an explicit and independently checked congruence. The
supplied inverse only proposes a residue. A wrong inverse cannot certify a hit. -/
def rowBits (p inv : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks =>
      let r := k * inv % p
      let one := if (360360 * r) % p = k % p then 2^r else 0
      one ||| rowBits p inv ks

private theorem rowBits_sound {p inv i : ℕ} (ks : List ℕ)
    (hit : (rowBits p inv ks).testBit i = true) :
    ∃ k ∈ ks, 360360*i ≡ k [MOD p] := by
  induction ks with
  | nil => simp [rowBits] at hit
  | cons k ks ih =>
    simp only [rowBits, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with head | tail
    · by_cases eq : 360360 * (k * inv % p) % p = k % p
      · rw [if_pos eq, Nat.testBit_two_pow] at head
        have ind : k * inv % p = i := of_decide_eq_true head
        refine ⟨k, List.mem_cons_self, ?_⟩
        change (360360 * i) % p = k % p
        rw [← ind]
        exact eq
      · rw [if_neg eq] at head
        simp at head
    · obtain ⟨d, hd, hm⟩ := ih tail
      exact ⟨d, List.mem_cons_of_mem _ hd, hm⟩

/-- Double the length of a periodic pattern using a bitwise OR and a shift. -/
def tile (p base : ℕ) : ℕ → ℕ
  | 0 => base
  | h+1 => let previous := tile p base h; previous ||| (previous <<< (p * 2^h))

private theorem tile_sound {p base : ℕ} (h : ℕ) {i : ℕ}
    (hit : (tile p base h).testBit i = true) :
    ∃ r, base.testBit r = true ∧ i ≡ r [MOD p] := by
  induction h generalizing i with
  | zero => exact ⟨i, hit, rfl⟩
  | succ h ih =>
    simp only [tile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with left | ⟨le, right⟩
    · exact ih left
    · obtain ⟨r, hr, hc⟩ := ih right
      refine ⟨r, hr, ?_⟩
      have add : i - p*2^h + p*2^h = i := Nat.sub_add_cancel le
      calc
        i % p = (i - p * 2^h + p * 2^h) % p := congrArg (· % p) add.symm
        _ = (i - p * 2^h) % p := Nat.add_mul_mod_self_left _ _ _
        _ = r % p := hc

/-- A row is identified by its proposed prime and the inverse of 360360 modulo
that prime. Checking primality and coprimality makes the rule self-contained. -/
def primeMask (start width : ℕ) (rule : ℕ × ℕ) : ℕ :=
  let p := rule.1
  if p.Prime ∧ p ≤ 16381 ∧ Nat.Coprime 360360 p then
    tile p (rowBits p rule.2 shifts) ((width / p + 3).log2 + 1) >>> (start % p)
  else 0

private theorem primeMask_sound {start width i : ℕ} (rule : ℕ × ℕ)
    (large : 10000000000000 < 360360*(start+i))
    (hit : (primeMask start width rule).testBit i = true) :
    ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  obtain ⟨p, inv⟩ := rule
  by_cases ok : p.Prime ∧ p ≤ 16381 ∧ Nat.Coprime 360360 p
  · simp only [primeMask, if_pos ok, Nat.testBit_shiftRight] at hit
    obtain ⟨r, row, same⟩ := tile_sound _ hit
    obtain ⟨k, hk, eq⟩ := rowBits_sound shifts row
    have base : start ≡ start % p [MOD p] := by simp [Nat.ModEq]
    have adv : start+i ≡ r [MOD p] := (base.add_right i).trans same
    exact hit_excludes large hk ok.1 ok.2.1 ok.2.2 ((adv.mul_left 360360).trans eq)
  · simp [primeMask, ok] at hit

def unionMask (start width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | rule :: rules => primeMask start width rule ||| unionMask start width rules

private theorem unionMask_sound {start width i : ℕ} (rules : List (ℕ × ℕ))
    (large : 10000000000000 < 360360*(start+i))
    (hit : (unionMask start width rules).testBit i = true) :
    ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  induction rules with
  | nil => simp [unionMask] at hit
  | cons rule rules ih =>
    simp only [unionMask, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with head | tail
    · exact primeMask_sound rule large head
    · exact ih tail

/-- A kernel equality on one block certifies all its positive-wheel endpoints.
Excess high bits are ignored, so the final block may have arbitrary length. -/
theorem covered {start width : ℕ} (rules : List (ℕ × ℕ))
    (large : 10000000000000 < 360360*start)
    (mask : (unionMask start width rules) % 2^width = 2^width-1) :
    ∀ i < width, ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  intro i hi
  have bits := congrArg (fun x : ℕ => x.testBit i) mask
  have hit : (unionMask start width rules).testBit i = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
      Bool.true_and] using bits
  exact unionMask_sound rules (by omega) hit

#print axioms W49.WheelCover.hit_excludes
#print axioms W49.WheelCover.covered

end W49.WheelCover
