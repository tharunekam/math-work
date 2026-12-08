import Mathlib

namespace W13QuinticSupportBudget

-- Divisor-pairing proof copied from the verified W13 PrimeSieveSoundness module.
-- New bridge and residue tables below are drafts until a kernel verdict is obtained.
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

theorem two_mul_card_le_divisors_card_of_sq_lt
    {m B : ℕ} (s : Finset ℕ) (hm : B ^ 2 < m)
    (hdiv : ∀ d ∈ s, d ∣ m) (hbound : ∀ d ∈ s, d ≤ B) :
    2 * s.card ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  apply two_mul_card_le_divisors_card_of_disjoint hm0 s hdiv
  apply Finset.disjoint_left.mpr
  intro d hd himage
  rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
  have hlarge : B < m / a := by
    apply (Nat.lt_div_iff_mul_lt' (hdiv a ha) B).mpr
    calc
      a * B ≤ B * B := Nat.mul_le_mul_right B (hbound a ha)
      _ < m := by simpa [pow_two] using hm
  exact (Nat.not_le_of_gt hlarge) (hbound (m / a) hd)

def ShiftPass (n : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < n → (n-j).divisors.card ≤ j+2

theorem wheel_hit {n k p : ℕ}
    (hk : 0 < k) (hkn : k < n) (hp : 0 < p)
    (hkw : k ∣ 360360) (hw : 360360 ∣ n)
    (hcop : k.Coprime p) (hres : n ≡ k [MOD p])
    (hsquare : (k*p)^2 < n-k) (hmargin : k+2 < 2*(k*p).divisors.card) :
    ¬ ShiftPass n := by
  have hkd : k ∣ n-k := Nat.dvd_sub (hkw.trans hw) (dvd_refl k)
  have hpd : p ∣ n-k := hres.symm.dvd'
  have hmul : k*p ∣ n-k := hcop.mul_dvd_of_dvd_of_dvd hkd hpd
  have hl := two_mul_card_le_divisors_card_of_sq_lt (k*p).divisors hsquare
    (fun d hd => (Nat.dvd_of_mem_divisors hd).trans hmul)
    (fun d hd => Nat.le_of_dvd (Nat.mul_pos hk hp) (Nat.dvd_of_mem_divisors hd))
  intro hg
  have hu := hg k hk hkn
  omega

-- The three finite residue implications are supplied separately by Fermat.
-- In each absence case, the shift is an actual strict divisor-budget violation.
theorem q11_force_three {n B : ℕ} (hsize : 222^2+6 < n)
    (hw : 360360 ∣ n) (hg : ShiftPass n)
    (h17 : ¬ (17 ∣ B) → n ≡ 5 [MOD 17])
    (h19 : ¬ (19 ∣ B) → n ≡ 5 [MOD 19])
    (h37 : ¬ (37 ∣ B) → n ≡ 6 [MOD 37]) :
    17 ∣ B ∧ 19 ∣ B ∧ 37 ∣ B := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact (wheel_hit (k:=5) (p:=17) (by decide) (by omega) (by decide)
      (by decide) hw (by decide) (h17 h) (by omega) (by decide)) hg
  · by_contra h
    exact (wheel_hit (k:=5) (p:=19) (by decide) (by omega) (by decide)
      (by decide) hw (by decide) (h19 h) (by omega) (by decide)) hg
  · by_contra h
    exact (wheel_hit (k:=6) (p:=37) (by decide) (by omega) (by decide)
      (by decide) hw (by decide) (h37 h) (by omega) (by decide)) hg

-- All three selected primes must be absent in the q=7 free-prime case:
-- 29 and 41 are not +/-1 mod 9, while 17 fails the remaining mod13 table.
theorem q7_p17_mod13 : ∀ a : Fin 13,
    (a.val=4 ∨ a.val=6 ∨ a.val=10) →
    (7*(110*17*a.val)^4+2*a.val^5)%13 ≠ 2 := by decide

theorem q7_p29_p41_mod9 :
    29%9 ≠ 1 ∧ 29%9 ≠ 8 ∧ 41%9 ≠ 1 ∧ 41%9 ≠ 8 := by decide

theorem q11_force_residue_table :
    (11+2*2^5-2)%17=5 ∧ (2*2^5-2)%17=11 ∧
    (11+2*4^5-2)%19=5 ∧ (2*4^5-2)%19=13 ∧
    (11+2*5^5-2)%37=6 ∧ (2*5^5-2)%37=32 := by decide

theorem q11_six_support_impossible {S : Finset ℕ} {ell : ℕ}
    (hell : 37 < ell) (hcard : S.card ≤ 5)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (hl : ell ∈ S)
    (h17 : 17 ∈ S) (h19 : 19 ∈ S) (h37 : 37 ∈ S) : False := by
  let T : Finset ℕ := {2,3,17,19,37}
  have hnot : ell ∉ T := by
    simp [T]
    omega
  have ht : T.card = 5 := by decide
  have hs : insert ell T ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, T] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hnot, ht] at hc
  omega

#print axioms wheel_hit
#print axioms q11_force_three
#print axioms q7_p17_mod13
#print axioms q7_p29_p41_mod9
#print axioms q11_force_residue_table
#print axioms q11_six_support_impossible
end W13QuinticSupportBudget
