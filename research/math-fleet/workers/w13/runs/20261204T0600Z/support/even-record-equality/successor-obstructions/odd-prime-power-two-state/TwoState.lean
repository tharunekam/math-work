import Mathlib

namespace W13OddTwoState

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


-- Draft: two-state endpoint exclusion, independent of support size.
theorem two_state_hit {n p j k : ℕ}
    (hw : 360360 ∣ n)
    (hp : 0 < p)
    (hj : 0 < j) (hk : 0 < k)
    (hjn : j < n) (hkn : k < n)
    (hjw : j ∣ 360360) (hkw : k ∣ 360360)
    (hcj : j.Coprime p) (hck : k.Coprime p)
    (hsj : (j*p)^2 < n-j) (hsk : (k*p)^2 < n-k)
    (hmj : j+2 < 2*(j*p).divisors.card)
    (hmk : k+2 < 2*(k*p).divisors.card)
    (hres : n ≡ j [MOD p] ∨ n ≡ k [MOD p]) :
    ¬ ShiftPass n := by
  rcases hres with hres | hres
  · exact wheel_hit hj hjn hp hjw hw hcj hres hsj hmj
  · exact wheel_hit hk hkn hp hkw hw hck hres hsk hmk

theorem odd_two_state_17 {n : ℕ}
    (hw : 360360 ∣ n) (hn : 1158 < n)
    (hres : n ≡ 1 [MOD 17] ∨ n ≡ 2 [MOD 17]) :
    ¬ ShiftPass n := by
  exact two_state_hit hw (by decide) (by decide) (by decide)
    (by omega) (by omega) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
    (by decide) (by decide) hres

theorem successor_position {r n T j : ℕ}
    (heq : n+2=r+T) (hj : 0<j) (hT : j+2<T) :
    r<n-j ∧ n-j<n := by omega

#print axioms two_state_hit
#print axioms odd_two_state_17
#print axioms successor_position
end W13OddTwoState
