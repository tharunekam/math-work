import OrderTwo

namespace E138Regularity.Cubic
open Finset
open scoped BigOperators

private def booleanCube {G : Type*} [AddCommMonoid G] (f : G → ℝ) (n : ℕ)
    (x : G) (h : Fin n → G) : ℝ := ∏ w : Fin n → Bool, f (x + ∑ i, if w i then h i else 0)

private theorem booleanCube_succ {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (x v : G) (t : Fin n → G) :
    booleanCube f (n+1) x (Fin.cons v t) = booleanCube f n (x+v) t * booleanCube f n x t := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F,booleanCube,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,if_true,if_false,Bool.false_eq_true,zero_add,add_assoc]

private theorem booleanCube_zero {G : Type*} [AddCommMonoid G] (f : G → ℝ)
    (x : G) (h : Fin 0 → G) : booleanCube f 0 x h = f x := by simp [booleanCube]

private theorem sum_cons {G : Type*} [Fintype G] {n : ℕ} (F : (Fin (n+1) → G) → ℝ) :
    (∑ h, F h) = ∑ v : G, ∑ t : Fin n → G, F (Fin.cons v t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp F]
  exact Fintype.sum_prod_type _

theorem registered_cube_three (P : ℕ) (f : ZMod (P+1) → ℝ) :
    (∑ x : Fin (P+1), ∑ h : Fin 3 → Fin (P+1), ∏ J : Finset (Fin 3), f (x + ∑ i ∈ J, h i)) =
    ∑ x : ZMod (P+1), ∑ a : ZMod (P+1), ∑ b : ZMod (P+1), ∑ c : ZMod (P+1),
      f x * f (x+a) * f (x+b) * f (x+a+b) * f (x+c) * f (x+a+c) * f (x+b+c) * f (x+a+b+c) := by
  classical
  rw [← E138Regularity.OrderTwo.cube_vertex_transport (P:=P) (s:=3) f]
  apply sum_congr rfl
  intro x _
  change (∑ h : Fin 3 → ZMod (P+1), booleanCube f 3 x h) = _
  rw [sum_cons]
  apply sum_congr rfl
  intro a _
  rw [sum_cons]
  apply sum_congr rfl
  intro b _
  rw [sum_cons]
  apply sum_congr rfl
  intro c _
  simp only [booleanCube_succ,booleanCube_zero]
  simp [mul_assoc,mul_comm,mul_left_comm]

end E138Regularity.Cubic
