import CommonTrueOriginalAnchorCube
import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset MvPolynomial

theorem original_anchor_cube_mem {I : Type*} [DecidableEq I] {J : ℕ} {S : Finset (I → Fin J)}
    {w : I → Fin J} (labels : List (I × Fin J × Fin J)) (full : OriginalAnchorCube S labels w) : w∈S := by
  induction labels with
  | nil => exact full
  | cons a rest ih =>
    rcases a with ⟨i,s,t⟩
    exact ih full.1

/-- The explicit polynomial uses only original root evaluations. Every
axis appearing once contributes a single affine interpolation factor. -/
noncomputable def genuineAnchorPolynomial {I K : Type*} [DecidableEq I] [Field K] {J : ℕ}
    (c : Fin J → K) (g : (I → Fin J) → K) :
    List (I × Fin J × Fin J) → (I → Fin J) → MvPolynomial I K
  | [],w => C (g w)
  | (i,s,t)::rest,w =>
      C ((c t-c s)⁻¹)*((C (c t)-X i)*genuineAnchorPolynomial c g rest (Function.update w i s)+
        (X i-C (c s))*genuineAnchorPolynomial c g rest (Function.update w i t))

/-- When the labels cover all axes, all corner evaluations and hence the
entire coefficient polynomial are independent of the retained basepoint. -/
theorem genuine_anchor_polynomial_base_independent {I K : Type*} [DecidableEq I] [Field K] {J : ℕ}
    (c : Fin J → K) (g : (I → Fin J) → K) (labels : List (I × Fin J × Fin J)) (u v : I → Fin J)
    (agree : ∀ j, (∀ a∈labels, a.1≠j) → u j=v j) :
    genuineAnchorPolynomial c g labels u=genuineAnchorPolynomial c g labels v := by
  induction labels generalizing u v with
  | nil =>
    have same : u=v := funext (fun j => agree j (by simp))
    rw [same]
  | cons a rest ih =>
    rcases a with ⟨i,s,t⟩
    have later (b : Fin J) : ∀ j, (∀ a∈rest, a.1≠j) →
        Function.update u i b j=Function.update v i b j := by
      intro j absent
      by_cases eq : j=i
      · subst j
        simp only [Function.update_self]
      · rw [Function.update_of_ne eq,Function.update_of_ne eq]
        apply agree j
        intro a present
        rcases List.mem_cons.mp present with same|mem
        · subst a
          exact Ne.symm eq
        · exact absent a mem
    simp only [genuineAnchorPolynomial,ih _ _ (later s),ih _ _ (later t)]

/-- Evaluation of the interpolant sees only coordinates explicitly
occurring among its remaining axis labels. -/
theorem genuine_anchor_eval_agrees_on_axes {I K : Type*} [DecidableEq I] [Field K] {J : ℕ}
    (c : Fin J → K) (g : (I → Fin J) → K) (labels : List (I × Fin J × Fin J))
    (w : I → Fin J) (x y : I → K) (agree : ∀ a∈labels, x a.1=y a.1) :
    MvPolynomial.eval x (genuineAnchorPolynomial c g labels w)=
      MvPolynomial.eval y (genuineAnchorPolynomial c g labels w) := by
  induction labels generalizing w with
  | nil => simp [genuineAnchorPolynomial]
  | cons a rest ih =>
    rcases a with ⟨i,s,t⟩
    have atI : x i=y i := agree (i,s,t) List.mem_cons_self
    have inRest := fun a (ha : a∈rest) => agree a (List.mem_cons_of_mem _ ha)
    simp only [genuineAnchorPolynomial,map_mul,map_add,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,
      atI,ih (Function.update w i s) inRest,ih (Function.update w i t) inRest]

/-- A genuine row interpolation identity along every marked pair yields
pointwise equality with one polynomial on the positive family. The row
hypothesis is required only when all three of its sites are genuine. -/
theorem genuine_anchor_polynomial_exact {I K : Type*} [DecidableEq I] [Field K] {J : ℕ}
    (c : Fin J → K) (g : (I → Fin J) → K) (S : Finset (I → Fin J))
    (labels : List (I × Fin J × Fin J)) (w : I → Fin J)
    (separate : (labels.map Prod.fst).Nodup) (distinct : ∀ a∈labels, c a.2.1≠c a.2.2)
    (laws : ∀ a∈labels, ∀ u∈S, Function.update u a.1 a.2.1∈S → Function.update u a.1 a.2.2∈S →
      (c a.2.2-c a.2.1)*g u=
        (c a.2.2-c (u a.1))*g (Function.update u a.1 a.2.1)+
        (c (u a.1)-c a.2.1)*g (Function.update u a.1 a.2.2))
    (full : OriginalAnchorCube S labels w) :
    MvPolynomial.eval (fun i => c (w i)) (genuineAnchorPolynomial c g labels w)=g w := by
  induction labels generalizing w with
  | nil => simp [genuineAnchorPolynomial]
  | cons a rest ih =>
    rcases a with ⟨i,s,t⟩
    obtain ⟨kept,left,right⟩ := full
    have nz := sub_ne_zero.mpr (Ne.symm (distinct (i,s,t) List.mem_cons_self))
    have row := laws (i,s,t) List.mem_cons_self w (original_anchor_cube_mem rest kept)
      (original_anchor_cube_mem rest left) (original_anchor_cube_mem rest right)
    have sep := fun a (h : a∈rest) => distinct a (List.mem_cons_of_mem _ h)
    have further := fun a (h : a∈rest) => laws a (List.mem_cons_of_mem _ h)
    have distinctAxes : i∉rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
      List.nodup_cons.mp separate
    have evalAt (b : Fin J) (sites : OriginalAnchorCube S rest (Function.update w i b)) :
        MvPolynomial.eval (fun j => c (w j)) (genuineAnchorPolynomial c g rest (Function.update w i b))=
          g (Function.update w i b) := by
      apply Eq.trans _ (ih (Function.update w i b) distinctAxes.2 sep further sites)
      apply genuine_anchor_eval_agrees_on_axes
      intro a member
      have away : a.1≠i := by
        intro equal
        exact distinctAxes.1 (List.mem_map.mpr ⟨a,member,equal⟩)
      rw [Function.update_of_ne away]
    simp only [genuineAnchorPolynomial,map_mul,map_add,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,
      evalAt s left,evalAt t right]
    change (c t-c s)*g w=(c t-c (w i))*g (Function.update w i s)+(c (w i)-c s)*g (Function.update w i t) at row
    rw [←row,←mul_assoc,inv_mul_cancel₀ nz,one_mul]

end E138Regularity.PhysicalProbeSampling
