import Init

/-!
# A primitive depth-two input excluding the entire selected first root

The residue mask argument is adapted from W105's `OffsetCertificate.lean` at
math-work commit 22ba9b55f4c3bd4c92f6f13f2fe751698b636e6d. Small masks are
checked once. The finite exponent grid is evaluated by the kernel.
-/

namespace SunPrimitiveFinite

/-- Verify a supplied residue mask directly. Soundness holds for any modulus
that passes, with no extra primality or factorization assumption. -/
def validMask (p mask : Nat) : Bool :=
  decide (0 < p) && (List.range p).all fun i =>
    let r := i^2 % p
    mask.testBit r && (i == 0 || !(mask.testBit ((p-r) % p)))

private theorem neg_residue {s t p : Nat} (hs : s < p) (ht : t < p)
    (h : (s+t)%p = 0) : t = (p-s)%p := by
  by_cases hsmall : s+t < p
  · rw [Nat.mod_eq_of_lt hsmall] at h
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    simp [hs0, ht0]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    have hspos : 0 < s := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem coord_zero {p mask x y : Nat} (hmask : validMask p mask = true)
    (h : (x^2+y^2)%p = 0) : x%p = 0 := by
  have ⟨hp, all⟩ := Bool.and_eq_true_iff.mp hmask
  have hpos : 0 < p := of_decide_eq_true hp
  have hx := List.all_eq_true.mp all (x%p) (List.mem_range.mpr (Nat.mod_lt x hpos))
  have hy := List.all_eq_true.mp all (y%p) (List.mem_range.mpr (Nat.mod_lt y hpos))
  have := (Bool.and_eq_true_iff.mp hy).1
  have hx' := (Bool.and_eq_true_iff.mp hx).2
  change mask.testBit ((y%p)^2%p) = true at this
  change ((x%p == 0) || !(mask.testBit ((p-((x%p)^2%p))%p))) = true at hx'
  rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y] at h
  have hneg := neg_residue (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h
  rw [← hneg, this] at hx'
  simpa using hx'

/-- A modulus dividing a binary norm must divide both coordinates,
provided its certificate passes. -/
theorem dvd_coords {p mask x y : Nat} (hmask : validMask p mask = true)
    (h : (x^2+y^2)%p = 0) : p ∣ x ∧ p ∣ y := by
  exact ⟨Nat.dvd_of_mod_eq_zero (coord_zero hmask h),
         Nat.dvd_of_mod_eq_zero (coord_zero hmask (Nat.add_comm .. ▸ h))⟩

/-- Exclude a norm at m from a checked mask and exact divisibility at p. -/
theorem excludesNorm {p mask m : Nat} (hmask : validMask p mask = true)
    (hp : m % p = 0) (hpp : m % (p*p) ≠ 0) (x y : Nat) : m ≠ x^2 + y^2 := by
  intro h
  rw [h] at hp hpp
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_coords hmask hp
  apply hpp
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨a^2 + b^2, by simp [Nat.pow_two, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]⟩

def target : Nat := 36360291795869936842385267079543319118023385026001623040346035832580600191583895484198508262979389110883637325804954631701217159296003997346034422234150813170301092920050024842699437997599662796172622568418074005136483839188656181473078751

def witnessX : Nat := 190683748116796615589766511371277507701260426349148337437043654910886245033973163156381027646240891835371635891700126329

def witnessY : Nat := 135813806250686043750

private def masks : List (Nat × Nat) :=
  [(3, 3), (7, 23), (31, 303908791), (11, 571), (19, 199411),
   (43, 3678700564051), (47, 4626135339999)]

set_option maxRecDepth 100000 in
private theorem all_masks : masks.all (fun row => validMask row.1 row.2) = true := by
  decide +kernel

/-- An offset is congruent to the input modulo p, and differs modulo p². -/
private def obstructs (n s p : Nat) : Bool :=
  n % p == s % p && n % (p*p) != s % (p*p)

private def checkedOffset (n s : Nat) : Bool :=
  masks.any (fun row => obstructs n s row.1)

private theorem mod_diff {a b p : Nat} (hp : 0 < p) (h : (a+b)%p = a%p) :
    b%p = 0 := by
  rw [Nat.add_mod] at h
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  by_cases hsum : a%p + b%p < p
  · rw [Nat.mod_eq_of_lt hsum] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem checkedOffset_sound {n s : Nat} (hc : checkedOffset n s = true)
    (x y : Nat) : n ≠ s + (x^2+y^2) := by
  intro heq
  obtain ⟨⟨p, mask⟩, hmem, hrow⟩ := List.any_eq_true.mp hc
  have hv := List.all_eq_true.mp all_masks (p, mask) hmem
  change validMask p mask = true at hv
  have hp : 0 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp hrow
  have hmod : n%p = s%p := beq_iff_eq.mp hd
  have hmod2 : n%(p*p) ≠ s%(p*p) := bne_iff_ne.mp hs
  rw [heq] at hmod hmod2
  have hn := mod_diff hp hmod
  have hn₂ : (x^2+y^2)%(p*p) ≠ 0 := by
    intro hz
    apply hmod2
    simp [Nat.add_mod, hz]
  exact excludesNorm hv hn hn₂ x y rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked_grid : ∀ c : Fin 2, ∀ d : Fin 173,
    checkedOffset target (1 + 4^c.val * 25^d.val) = true := by decide +kernel

private theorem square_pow (p e : Nat) : (p ^ e)^2 = (p^2)^e := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]

private theorem square_mod_eight (x : Nat) :
    x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

/-- Once the first square is one, no second restricted square can work. -/
theorem excludes_first_root_one (c d x y : Nat) :
    target ≠ 1 + (2^c * 5^d)^2 + x^2 + y^2 := by
  intro h
  simp only [Nat.mul_pow, square_pow] at h
  change target = 1 + 4^c * 25^d + x^2 + y^2 at h
  have hc : c < 2 := by
    apply Decidable.byContradiction
    intro hnot
    have hlarge : 2 ≤ c := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlarge
    have hdiv : 8 ∣ 4^(2+k)*25^d :=
      ⟨2*4^k*25^d, by simp [Nat.pow_add, Nat.mul_assoc]; omega⟩
    have h8 := Nat.mod_eq_zero_of_dvd hdiv
    have ht : target % 8 = 7 := by decide
    rcases square_mod_eight x with hx | hx | hx <;>
      rcases square_mod_eight y with hy | hy | hy <;> omega
  have hd : d < 173 := by
    apply Decidable.byContradiction
    intro hnot
    have hlarge : 173 ≤ d := by omega
    have hpow := Nat.pow_le_pow_right (n:=25) (by decide) hlarge
    have hsmall := Nat.le_mul_of_pos_left (25^d) (Nat.pow_pos (a:=4) (n:=c) (by decide))
    have hbig : target < 25^173 := by decide
    omega
  have finite := checked_grid ⟨c,hc⟩ ⟨d,hd⟩
  change checkedOffset target (1 + 4^c * 25^d) = true at finite
  exact checkedOffset_sound finite x y (by omega)

set_option exponentiation.threshold 6250 in
/-- The input has maximal selector depth two and an explicit Sun witness
with restricted roots three and one. -/
theorem primitive_depth_two_certificate :
    target % 8 = 7 ∧ 9^250 ≤ target ∧ target < 9^6250 ∧
    (target-1)%3125 = 625 ∧
    target = (2^0 * 3^1)^2 + (2^0 * 5^0)^2 + witnessX^2 + witnessY^2 ∧
    ∀ c d x y : Nat, target ≠ 1 + (2^c * 5^d)^2 + x^2 + y^2 := by
  have monotone : 9^256 ≤ 9^6250 := Nat.pow_le_pow_right (n:=9) (by decide)
    (show 256 ≤ 6250 by decide)
  have upper := Nat.lt_of_lt_of_le (show target < 9^256 by decide) monotone
  exact ⟨by decide, by decide, upper, by decide, by decide, excludes_first_root_one⟩

#print axioms excludes_first_root_one
#print axioms primitive_depth_two_certificate

end SunPrimitiveFinite
