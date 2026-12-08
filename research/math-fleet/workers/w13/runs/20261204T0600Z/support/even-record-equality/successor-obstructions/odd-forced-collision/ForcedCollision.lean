import Mathlib

namespace W13ForcedCollision
-- Pairing helper copied from earlier verified W13 divisor-certificate proof.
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

-- Generic joint collision certificate, with an explicit divisor and margin.
theorem joint_hit {n j D : ℕ}
    (hj : 0 < j) (hjn : j < n) (hD : 0 < D)
    (hd : D ∣ n-j) (hsq : D^2 < n-j)
    (hmargin : j+2 < 2*D.divisors.card) :
    ¬ ShiftPass n := by
  have hl := two_mul_card_le_divisors_card_of_sq_lt D.divisors hsq
    (fun d hm => (Nat.dvd_of_mem_divisors hm).trans hd)
    (fun d hm => Nat.le_of_dvd hD (Nat.dvd_of_mem_divisors hm))
  intro hg
  have hu := hg j hj hjn
  omega

-- For two distinct auxiliary primes, their product with the wheel divisor
-- divides n-j. This bridge needs no factorization of the endpoint itself.
theorem wheel_joint_hit {n j g p q : ℕ}
    (hj : 0 < j) (hjn : j < n)
    (hg : 0 < g) (hp : 0 < p) (hq : 0 < q)
    (hgw : g ∣ 360360) (hgj : g ∣ j) (hw : 360360 ∣ n)
    (hcp : g.Coprime p) (hcq : (g*p).Coprime q)
    (hresP : n ≡ j [MOD p]) (hresQ : n ≡ j [MOD q])
    (hsq : (g*p*q)^2 < n-j)
    (hmargin : j+2 < 2*(g*p*q).divisors.card) :
    ¬ ShiftPass n := by
  have hgd : g ∣ n-j := Nat.dvd_sub (hgw.trans hw) hgj
  have hpd : p ∣ n-j := hresP.symm.dvd'
  have hqd : q ∣ n-j := hresQ.symm.dvd'
  have hgp : g*p ∣ n-j := hcp.mul_dvd_of_dvd_of_dvd hgd hpd
  have hgpq : g*p*q ∣ n-j := hcq.mul_dvd_of_dvd_of_dvd hgp hqd
  exact joint_hit hj hjn (Nat.mul_pos (Nat.mul_pos hg hp) hq) hgpq hsq hmargin

-- The concrete obstruction uses no prime-support cardinality assumption.
-- This new module is a draft, pending compilation under the required pins.
theorem wheel_single_hit {n j p : ℕ}
    (hj : 0 < j) (hjn : j < n) (hp : 0 < p)
    (hjw : j ∣ 360360) (hw : 360360 ∣ n)
    (hc : j.Coprime p) (hr : n ≡ j [MOD p])
    (hsq : (j*p)^2 < n-j)
    (hm : j+2 < 2*(j*p).divisors.card) :
    ¬ ShiftPass n := by
  have hdj : j ∣ n-j := Nat.dvd_sub (hjw.trans hw) (dvd_refl j)
  have hdp : p ∣ n-j := hr.symm.dvd'
  have hd : j*p ∣ n-j := hc.mul_dvd_of_dvd_of_dvd hdj hdp
  exact joint_hit hj hjn (Nat.mul_pos hj hp) hd hsq hm

theorem forced_pair_31_37 {n : ℕ}
    (hw : 360360 ∣ n) (hn : (7*31*37)^2+7 < n)
    (h31 : n ≡ 6 [MOD 31] ∨ n ≡ 7 [MOD 31])
    (h37 : n ≡ 6 [MOD 37] ∨ n ≡ 7 [MOD 37]) :
    ¬ ShiftPass n := by
  rcases h31 with h31 | h31
  · exact wheel_single_hit (j := 6) (p := 31)
      (by decide) (by omega) (by decide) (by decide) hw
      (by decide) h31 (by omega) (by decide)
  rcases h37 with h37 | h37
  · exact wheel_single_hit (j := 6) (p := 37)
      (by decide) (by omega) (by decide) (by decide) hw
      (by decide) h37 (by omega) (by decide)
  · exact wheel_joint_hit (j := 7) (g := 7) (p := 31) (q := 37)
      (by decide) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) hw (by decide) (by decide) h31 h37
      (by omega) (by decide)

theorem successor_position {r n T j : ℕ}
    (heq : n+2=r+T) (hj : 0<j) (hT : j+2<T) :
    r<n-j ∧ n-j<n := by omega

#print axioms wheel_single_hit
#print axioms forced_pair_31_37
#print axioms successor_position
end W13ForcedCollision
