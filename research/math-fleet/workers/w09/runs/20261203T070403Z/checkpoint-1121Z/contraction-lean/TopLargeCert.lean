import TopMoments
import TopStrikeOne
import RoundedMixture

namespace MO121687.Full
open Finset
open MO121687.TopHinge

/-- Sufficient first-put and second-put scalar estimates on the true hypergeometric grid. -/
theorem qZero_cert_of_curves (k g n s : ℕ) (hn : k+g=n) (hg : 2≤g) (hn40 : 40≤n)
    (c : ℚ) (hcurve : FirstCurve g c) (hbounds : CallBounds g) (hc : c≤2-2/(n:ℚ)) (hs : s<n)
    (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  classical
  subst n
  let n := k+g
  let b := singletons n s
  have hn0 : 0<n := by dsimp [n]; omega
  have hbform : b=2*(n-1-s) := by
    have H := Nat.mod_add_div (baseSlots n s) n
    change (baseSlots n s)/n=0 at hq
    rw [hq, Nat.mul_zero, Nat.add_zero] at H
    exact H
  have hb : b≤n := (Nat.mod_lt _ hn0).le
  have hs' : s≤n := hs.le
  have hrel : (b:ℚ)/n = 2-2*((s:ℚ)/n)-2*(1/n) := by
    have H : b+2*s+2=2*n := by omega
    have H' : (b:ℚ)+2*s+2=2*n := by exact_mod_cast H
    field_simp
    linarith
  let I := layerSupport k g s
  let J := layerSupport k g b
  let w := layerProb k g s
  let v := layerProb k g b
  intro d _ T hT hUp
  change T⊆I×ˢJ at hT
  let f := fun x : ℕ×ℕ => if x∈T then (1:ℚ) else 0
  have hf : ∀ x ∈ I×ˢJ, 0≤f x := by intro x _; dsimp [f]; split <;> norm_num
  have hfm : MonotoneOn f (↑(I×ˢJ):Set (ℕ×ℕ)) := by
    intro x hx y hy hxy
    by_cases hx' : x∈T
    · rw [show f x=1 by simp [f,hx'], show f y=1 by simp [f,hUp hx' hy hxy]]
    · simpa [f,hx'] using hf y hy
  have hI (i : ℕ) (hi : i∈I) : i≤g := (mem_filter.mp hi).2.1
  have hJ (j : ℕ) (hj : j∈J) : j≤g := (mem_filter.mp hj).2.1
  have hy : (1:ℚ)/n≤1/40 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 40≤n by dsimp [n];omega)
  have H := qZero_grid_of_curves g d hg c hcurve hbounds I J w v ((s:ℚ)/n) ((b:ℚ)/n) (1/n)
    (by rw [hrel];
        have hc' : c≤2-2/(n:ℚ) := hc; simp only [div_eq_mul_inv] at hc' ⊢; linarith only [hc'])
    (by positivity) hy hrel
    (fun i _ => layerProb_nonneg k g s i) (fun j _ => layerProb_nonneg k g b j)
    (layerProb_mass _ _ _ hs') (layerProb_mass _ _ _ hb)
    (by simpa [I,w,n] using layerProb_mean k g s (by omega) hs')
    (by simpa [J,v,n] using layerProb_mean k g b (by omega) hb)
    hI hJ f hf hfm
  let term := fun x : ℕ×ℕ => w x.1*v x.2*localGap g (2*x.1+x.2) d 0 x.1 x.2
  have restrict :
      (∑ x ∈ I×ˢJ, w x.1*v x.2*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2) =
        ∑ x ∈ T, term x := by
    rw [←sum_subset hT]
    · apply sum_congr rfl
      intro x hx
      simp [f,hx,term]
    · intro x _ hx
      simp [f,hx]
  rw [restrict] at H
  have hn1 : (n.choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs').ne'
  have hn2 : (n.choose b:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  calc
    (0:ℚ) ≤ (∑ x ∈ T, term x)*((n.choose s:ℚ)*(n.choose b:ℚ)) :=
      mul_nonneg H (by positivity)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      change ((layerWeight k g s x.1/(n.choose s:ℚ))*(layerWeight k g b x.2/(n.choose b:ℚ))*
          localGap g (2*x.1+x.2) d 0 x.1 x.2)*((n.choose s:ℚ)*(n.choose b:ℚ)) =
        (layerWeight k g s x.1*layerWeight k g b x.2)*localGap g (totalSlots 0 g x.1 x.2) d 0 x.1 x.2
      simp only [totalSlots, Nat.zero_mul, Nat.zero_add]
      field_simp

theorem large_qZero_cert (k g n s : ℕ) (hn : k+g=n) (hg : 40≤g) (hs : s<n)
    (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  have hn40 : 40≤n := by omega
  have hy : (1:ℚ)/n≤1/40 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn40)
  apply qZero_cert_of_curves k g n s hn (by omega) hn40 (39/20)
    (large_first_curve g hg) (call_bounds g hg) _ hs hq
  rw [show (2:ℚ)/n=2*(1/n) by ring]
  linarith

end MO121687.Full

#print axioms MO121687.Full.large_qZero_cert
