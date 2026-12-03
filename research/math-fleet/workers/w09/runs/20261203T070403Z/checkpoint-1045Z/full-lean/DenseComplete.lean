import DenseMoments
import TopMoments

namespace MO121687.Full
open Finset

theorem layer_denseMoment (k g s : ℕ) (hg : 2≤g) (hs : 2≤s) : denseMoment k g s := by
  let n := k+g
  let W := layerWeight k g s
  let U := layerSupport k g s
  let H := (n-1).choose (s-1)
  let K := (n-2).choose (s-2)
  have h1 : (∑u∈U,W u*(u:ℚ)) = (g:ℚ)*H := by
    simpa only [Nat.choose_one_right] using (layerWeight_moment k g s 1 (by omega) (by omega))
  have h2 := layerWeight_moment k g s 2 hs hg
  have hQ : (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1)) = (g:ℚ)*(g-1)*K := by
    have hterm (u : ℕ) : W u*(u:ℚ)*((u:ℚ)-1) = (W u*(u.choose 2:ℚ))*2 := by
      cases u with
      | zero => simp
      | succ u => linear_combination -(W (u+1))*twice_choose (u+1) (by omega)
    simp_rw [hterm]
    change (∑ u∈layerSupport k g s,layerWeight k g s u*(u.choose 2:ℚ)*2) = _
    rw [←sum_mul,h2]
    linear_combination (K:ℚ)*twice_choose g (by omega)
  have hrat : ((n:ℚ)-1)*(K:ℚ) = (H:ℚ)*((s:ℚ)-1) := by
    have h := Nat.add_one_mul_choose_eq (n-2) (s-2)
    have hn : 2≤n := by dsimp [n]; omega
    rw [show n-2+1=n-1 by omega, show s-2+1=s-1 by omega] at h
    have hz : ((n-1:ℕ):ℚ)*(K:ℚ) = (H:ℚ)*((s-1:ℕ):ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 1≤s by omega),
      Nat.cast_one] using hz
  change (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑u∈U,W u*(u:ℚ))*((g:ℚ)-1)*((s:ℚ)-1)
  rw [hQ,h1]
  have hN : (n:ℚ) = (k:ℚ)+g := by simp [n]
  rw [←hN]
  linear_combination (g:ℚ)*((g:ℚ)-1)*hrat

theorem dense_zero_certificate {k g s b : ℕ} (hg : 2≤g) (hsmall : g<40)
    (hdensity : 31*(k+g-1) ≤ 34*(s-1)) : ComponentCertificate k g 0 s b := by
  have hs : 2≤s := by omega
  exact dense_component_cert k g s b hg hsmall (by omega) hdensity (layer_denseMoment k g s hg hs)

#print axioms dense_zero_certificate
end MO121687.Full
