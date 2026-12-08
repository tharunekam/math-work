import MixedDifferenceFaces

open scoped BigOperators
open Finset

namespace E138Regularity.OriginalMixedMark

variable {I G V : Type*} [DecidableEq I] [AddCommGroup G] [AddCommGroup V]

/-- The actual vertex in the original domain, with the mask specifying upper endpoints. -/
def corner (x h : I → G) (S : Finset I) (j : I) : G :=
  if j ∈ S then x j + h j else x j

def signedCornerSum (T : Finset I) (f : Finset I → V) : V :=
  ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T.card - S.card) • f S

theorem split_signed_corner_sum (T : Finset I) (i : I) (hi : i ∉ T)
    (f : Finset I → V) :
    signedCornerSum (insert i T) f =
      ∑ S ∈ T.powerset, (-1 : ℤ) ^ (T.card - S.card) • (f (insert i S) - f S) := by
  classical
  unfold signedCornerSum
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hST : S ⊆ T := Finset.mem_powerset.mp hS
  have hn : i ∉ S := fun h => hi (hST h)
  have hc : S.card ≤ T.card := Finset.card_le_card hST
  have hlow : (insert i T).card - S.card = (T.card - S.card) + 1 := by
    simp only [Finset.card_insert_of_notMem hi]
    omega
  have hupp : (insert i T).card - (insert i S).card = T.card - S.card := by
    simp [hi, hn]
  simp [hlow, hupp, pow_succ, sub_eq_add_neg, add_comm]

theorem corner_insert_update (x h : I → G) (S : Finset I) (i : I) :
    Function.update (corner x h S) i (x i + h i) = corner x h (insert i S) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [corner]
  · simp [corner, Function.update_of_ne hj, hj]

theorem matched_lower_update (x y h : I → G) (S : Finset I) (i : I)
    (hi : i ∉ S) (hxy : ∀ j, j ≠ i → x j = y j) :
    Function.update (corner x h S) i (y i) = corner y h S := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [corner, hi]
  · simp [corner, Function.update_of_ne hj, hxy j hj]

/-- Four genuine corners in one original coordinate fiber. -/
theorem original_edge_increment (A : Set (I → G)) (F : (I → G) → V)
    (hF : ∀ i w, IsAddFreimanHom 2 {u | Function.update w i u ∈ A}
      Set.univ (fun u => F (Function.update w i u)))
    (x y h : I → G) (i : I) (S : Finset I) (hi : i ∉ S)
    (hxy : ∀ j, j ≠ i → x j = y j)
    (hx : ∀ U, corner x h U ∈ A) (hy : ∀ U, corner y h U ∈ A) :
    F (corner x h (insert i S)) - F (corner x h S) =
      F (corner y h (insert i S)) - F (corner y h S) := by
  let w := corner x h S
  have hx0 : Function.update w i (x i) = corner x h S :=
    matched_lower_update x x h S i hi (fun _ _ => rfl)
  have hy0 : Function.update w i (y i) = corner y h S :=
    matched_lower_update x y h S i hi hxy
  have hx1 : Function.update w i (x i + h i) = corner x h (insert i S) :=
    corner_insert_update x h S i
  have hy1 : Function.update w i (y i + h i) = corner y h (insert i S) := by
    calc
      _ = Function.update (Function.update w i (y i)) i (y i + h i) := by simp
      _ = _ := by rw [hy0, corner_insert_update]
  have hh := (hF i w).add_eq_add
    (a := x i + h i) (b := y i) (c := y i + h i) (d := x i)
    (by change Function.update w i (x i + h i) ∈ A; rw [hx1]; exact hx _)
    (by change Function.update w i (y i) ∈ A; rw [hy0]; exact hy _)
    (by change Function.update w i (y i + h i) ∈ A; rw [hy1]; exact hy _)
    (by change Function.update w i (x i) ∈ A; rw [hx0]; exact hx _)
    (by abel)
  change F (Function.update w i (x i + h i)) + F (Function.update w i (y i)) =
    F (Function.update w i (y i + h i)) + F (Function.update w i (x i)) at hh
  rw [hx1, hy0, hy1, hx0] at hh
  exact sub_eq_sub_iff_add_eq_add.mpr hh

/-- Each mask in this derivative uses the value of the supplied original function. -/
def mixed [Fintype I] (F : (I → G) → V) (x h : I → G) : V :=
  signedCornerSum univ (fun S => F (corner x h S))

/-- This expression is exactly the mixed coefficient used in the registered face expansion. -/
theorem mixed_eq_original_faces [Fintype I] {Z : Type*}
    (F : (I → G) → Z → V) (x h : I → G) (z : Z) :
    mixed (fun w => F w z) x h = OMA.MixedDifferenceFaces.mixed F x (x+h) z := by
  classical
  have same (S : Finset I) : corner x h S=OMA.MixedDifferenceFaces.vertex S x (x+h) := by
    funext i
    rfl
  simp [mixed,signedCornerSum,OMA.MixedDifferenceFaces.mixed,OMA.MixedDifferenceFaces.term,same]

/-- The genuine full mixed mark is constant along every line of good origins. -/
theorem original_mixed_line_invariant [Fintype I]
    (A : Set (I → G)) (F : (I → G) → V)
    (hF : ∀ i w, IsAddFreimanHom 2 {u | Function.update w i u ∈ A}
      Set.univ (fun u => F (Function.update w i u)))
    (x y h : I → G) (i : I) (hxy : ∀ j, j ≠ i → x j = y j)
    (hx : ∀ U, corner x h U ∈ A) (hy : ∀ U, corner y h U ∈ A) :
    mixed F x h = mixed F y h := by
  classical
  let T : Finset I := univ.erase i
  have hi : i ∉ T := by simp [T]
  have hI : insert i T = univ := by simp [T]
  unfold mixed
  rw [← hI, split_signed_corner_sum T i hi, split_signed_corner_sum T i hi]
  apply Finset.sum_congr rfl
  intro S hS
  have hn : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
  exact congrArg (fun v : V => (-1 : ℤ) ^ (T.card - S.card) • v)
    (original_edge_increment A F hF x y h i S hn hxy hx hy)

end E138Regularity.OriginalMixedMark
