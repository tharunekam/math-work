import HyperBox
import ComponentMerge

namespace MO121687.TopBox
open MO121687.TopOrder MO121687.TopHinge MO121687.Full
open Finset

/-- Recover the conditional top-gap gain from its denominator-cleared integer. -/
theorem gap_scale {g d u v : ℕ} (hg : 0 < g) (hu : u ≤ g) (hv : v ≤ g) :
    (gap g d u v : ℚ) = (g : ℚ)^(d+2) * localGap g (2*u+v) d 0 u v := by
  have hgz : (g : ℚ) ≠ 0 := by positivity
  have hmiss : misses g = ((g : ℚ)-1)/g := by
    unfold misses hit
    field_simp [hgz]
  unfold gap localGap MO121687.TopHinge.gain
  rw [hmiss]
  simp only [binom_eq_choose, Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_sub (show 1 ≤ g by omega),Nat.cast_sub hu,Nat.cast_sub hv,Nat.cast_one]
  simp [Fintype.sum_prod_type,slots,fourMass,bernMass,div_pow,pow_add]
  field_simp [hgz]
  <;> ring

private theorem hyp_zero_outside {n s g u : ℕ} (hs : s ≤ n) (hg : g ≤ n)
    (hu : u ≤ g) (hn : ¬(u ≤ s ∧ s-u ≤ n-g)) : hyp n s g u = 0 := by
  by_cases h : u ≤ s
  · have hlt : n-s < g-u := by omega
    simp [hyp,Nat.choose_eq_zero_of_lt hlt]
  · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : s < u)]

private theorem grid_within {n s b g : ℕ} :
    grid (n-g) g s b ⊆ range (g+1) ×ˢ range (g+1) := by
  intro z hz
  obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp hz
  exact mem_product.mpr ⟨mem_range_succ_iff.mpr hu,mem_range_succ_iff.mpr hv⟩

theorem qZero_cert_of_hyper {n s b g : ℕ} (hs : s ≤ n) (hb : b ≤ n)
    (hg0 : 0 < g) (hg : g ≤ n)
    (hraw : ∀ d, 2 ≤ d → d ≤ 3*g →
      UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
        (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ))) :
    ComponentCertificate (n-g) g 0 s b := by
  intro d _
  by_cases hd : d < 2
  · intro t hts _
    apply sum_nonneg
    intro z hz
    rcases d with _ | d
    · simp [localGap_zero]
    · have : d = 0 := by omega
      subst d
      rw [totalSlots,localGap_one g 0 z.1 z.2 hg0,mul_zero]
  by_cases hdeg : d ≤ 3*g
  · have hsub := upperMass_support (hraw d (by omega) hdeg) (grid_within (n:=n) (s:=s) (b:=b))
      (by
        intro z hz hn
        obtain ⟨hi,hj⟩ := mem_product.mp hz
        rw [mem_range_succ_iff] at hi hj
        by_cases hx : z.1 ≤ s ∧ s-z.1 ≤ n-g
        · have hy : ¬(z.2 ≤ b ∧ b-z.2 ≤ n-g) := by
            intro hy
            exact hn (mem_grid.mpr ⟨⟨hx.1,hi,hx.2⟩,⟨hy.1,hj,hy.2⟩⟩)
          simp [hyp_zero_outside hb hg hj hy]
        · simp [hyp_zero_outside hs hg hi hx])
    let c : ℚ := (n.choose s : ℚ)*n.choose b /
      ((n.choose g : ℚ)^2*(g : ℚ)^(d+2))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    intro t hts ht
    have hsum := mul_nonneg hc (hsub t hts ht)
    rw [mul_sum] at hsum
    refine hsum.trans_eq (sum_congr rfl ?_)
    intro z hz
    obtain ⟨⟨hus,hug,_⟩,⟨hvb,hvg,_⟩⟩ := mem_grid.mp (hts hz)
    have hpos : (n.choose g : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hg).ne'
    have hgz : (g : ℚ) ≠ 0 := by positivity
    have h₁ : (n.choose s : ℚ)*(hyp n s g z.1 : ℚ) =
        (n.choose g : ℚ)*((g.choose z.1 : ℚ)*(n-g).choose (s-z.1)) := by
      exact_mod_cast hyp_normalization hs hg hus hug
    have h₂ : (n.choose b : ℚ)*(hyp n b g z.2 : ℚ) =
        (n.choose g : ℚ)*((g.choose z.2 : ℚ)*(n-g).choose (b-z.2)) := by
      exact_mod_cast hyp_normalization hb hg hvb hvg
    rw [gap_scale hg0 hug hvg]
    simp only [c,totalSlots,zero_mul,zero_add,gridWeight,layerWeight]
    field_simp [hpos,hgz]
    linear_combination (localGap g (2*z.1+z.2) d 0 z.1 z.2)*(n.choose b : ℚ)*(hyp n b g z.2 : ℚ) * h₁ +
      (localGap g (2*z.1+z.2) d 0 z.1 z.2)*(n.choose g : ℚ)*(g.choose z.1 : ℚ)*((n-g).choose (s-z.1) : ℚ) * h₂
  · intro t ht _
    apply sum_nonneg
    intro z hz
    obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp (ht hz)
    have hlt : 2*z.1+z.2 < d := by omega
    unfold localGap MO121687.TopHinge.gain
    simp only [totalSlots,zero_mul,zero_add,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,
      zero_mul,zero_sub]
    have hzero (j : Bool × Bool) : (2*z.1+z.2-slots 0 j).choose d = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

end MO121687.TopBox
