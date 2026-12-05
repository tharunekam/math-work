import W34SmoothFibers
import W34ModularCubeRate

/-! # Finite smoothed difference energy of an actual B3 set -/

open scoped BigOperators

namespace W34SmoothedEnergy

open W34GroupSigned W34GroupSmooth W34SmoothFibers

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def diff (A : Finset G) (w : G → ℝ) : G → ℝ :=
  backward A (forward A w)

noncomputable def energy (A : Finset G) (w : G → ℝ) : ℝ :=
  ∑ x : G, (diff A w x)^2

noncomputable def overlap (A : Finset G) (w : G → ℝ) : ℝ :=
  ∑ x : G, diff A w x*w x

theorem overlap_sq (A : Finset G) (w : G → ℝ) :
    (overlap A w)^2 ≤ energy A w*(∑ x : G, (w x)^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (diff A w) w

theorem overlap_eq (A : Finset G) (w : G → ℝ) :
    overlap A w = ∑ x : G, forward A w x * forward A w x :=
  adjoint A (forward A w) w

variable [DecidableEq G]

theorem energy_budget {A : Finset G} (hB3 : IsB3 A) {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    energy A w ≤ 2*(A.card:ℝ)*(∑ x : G, w x)^2 +
      (2*(A.card:ℝ)-2)*overlap A w := by
  classical
  let v := forward A w
  let d := diff A w
  let S := ∑ x : G, w x
  let c : ℝ := 2*(A.card:ℝ)-2
  have hc (x : G) : forward A d x ≤ 2*S+c*v x := by
    change forward A (backward A (forward A w)) x ≤ _
    rw [← commute A w]
    exact weighted_cap hB3 hw x
  have hv : (∑ x : G, v x) = (A.card:ℝ)*S := sum_forward A w
  have hd : (∑ x : G, v x*v x) = overlap A w := (overlap_eq A w).symm
  calc
    _ = ∑ x : G, d x*d x := by simp only [energy, pow_two, d]
    _ = ∑ x : G, v x*forward A d x := adjoint A v d
    _ ≤ ∑ x : G, v x*(2*S+c*v x) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hc x) (forward_nonneg A hw x))
    _ = ∑ x : G, ((2*S)*v x+c*(v x*v x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (2*S)*(∑ x : G, v x)+c*(∑ x : G, v x*v x) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [hv,hd]; dsimp only [S,c]; ring

theorem smoothed_energy_bound {A : Finset G} (hB3 : IsB3 A) (hne : A.Nonempty)
    {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) :
    energy A w ≤
      (Real.sqrt (2*(A.card:ℝ)*(∑ x : G, w x)^2 +
        ((A.card:ℝ)-1)^2*(∑ x : G, (w x)^2)) +
        ((A.card:ℝ)-1)*Real.sqrt (∑ x : G, (w x)^2))^2 := by
  have hn : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hm : (1:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast hn
  apply W34ModularCubeRate.square_budget (D := overlap A w)
  · exact Finset.sum_nonneg (fun x _ => sq_nonneg (diff A w x))
  · exact Finset.sum_nonneg (fun x _ => sq_nonneg (w x))
  · positivity
  · linarith
  · nlinarith [energy_budget hB3 hw]
  · exact overlap_sq A w

end W34SmoothedEnergy
