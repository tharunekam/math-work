import Mathlib

namespace W13FixedShiftBudget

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

-- Finite support bridge; modular/Fermat and factorization hypotheses
-- still need integration. This is NOT a root proof.
theorem forced_support_card {n k d : ℕ} {T S : Finset ℕ}
    (hk : 0 < k) (hkn : k < n)
    (hw : 360360 ∣ n) (hkw : k ∣ 360360)
    (hg : ShiftPass n) (hcard : S.card ≤ d)
    (hT : d < T.card)
    (hdata : ∀ p ∈ T, 0 < p ∧ k.Coprime p ∧
      (k*p)^2 < n-k ∧ k+2 < 2*(k*p).divisors.card)
    (hres : ∀ p ∈ T, p ∉ S → n ≡ k [MOD p]) : False := by
  have hsub : T ⊆ S := by
    intro p hp
    by_contra hnot
    obtain ⟨hp0, hcop, hsq, hmargin⟩ := hdata p hp
    exact (wheel_hit hk hkn hp0 hkw hw hcop (hres p hp hnot) hsq hmargin) hg
  have hc := Finset.card_le_card hsub
  omega

theorem q13_force_two {n B : ℕ} (hs : 29^2+1 < n)
    (hw : 360360 ∣ n) (hg : ShiftPass n)
    (h23 : ¬ (23 ∣ B) → n ≡ 1 [MOD 23])
    (h29 : ¬ (29 ∣ B) → n ≡ 1 [MOD 29]) :
    23 ∣ B ∧ 29 ∣ B := by
  constructor
  · by_contra h
    exact (wheel_hit (k:=1) (p:=23) (by decide) (by omega) (by decide)
      (by decide) hw (by decide) (h23 h) (by omega) (by decide)) hg
  · by_contra h
    exact (wheel_hit (k:=1) (p:=29) (by decide) (by omega) (by decide)
      (by decide) hw (by decide) (h29 h) (by omega) (by decide)) hg

theorem q13_seven_support_impossible {S : Finset ℕ}
    (hc : S.card ≤ 6)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (h7 : 7 ∈ S) (h11 : 11 ∈ S) (h23 : 23 ∈ S) (h29 : 29 ∈ S) :
    False := by
  let T : Finset ℕ := {2,3,5,7,11,23,29}
  have hT : T.card = 7 := by decide
  have hsub : T ⊆ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hh := Finset.card_le_card hsub
  omega

theorem roots23 : ∀ a : Fin 23,
    (a.val^6+5)%23=0 ↔ a.val=2 ∨ a.val=21 := by decide

theorem roots29 : ∀ a : Fin 29,
    (a.val^6+5)%29=0 ↔ a.val=6 ∨ a.val=23 := by decide

#print axioms forced_support_card
#print axioms q13_force_two
#print axioms q13_seven_support_impossible
#print axioms roots23
#print axioms roots29
end W13FixedShiftBudget
