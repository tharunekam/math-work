prelude
import RamseyFieldEditDensity

namespace Erdos77FactorRigidity

open Lean.Grind Erdos77GaussianPivots Erdos77GreedyIndependence

def cliqueMatrix {V K : Type} [Field K] (C : V → Bool) (x y : V) : K :=
  if C x && C y then 1 else 0

theorem cliqueMatrix_rank_one {V K : Type} [Field K] (C : V → Bool) :
    FactorRankAtMost 1 (cliqueMatrix (K:=K) C) := by
  let v : V → Vec K 1 := fun x => (if C x then 1 else 0,())
  refine ⟨v,v,?_⟩
  intro x y
  cases a : C x <;> cases b : C y <;> simp [cliqueMatrix,dot,v,a,b] <;> grind

private theorem filter_mono {V : Type} (xs : List V) (a b : V → Bool)
    (h : ∀ x,a x=true → b x=true) : (xs.filter a).length≤(xs.filter b).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have q := h x
    cases A : a x <;> cases B : b x <;> simp [List.filter,A,B] at q ⊢ <;> omega

private theorem count_mono {V : Type} (xs : List V) (A B : V → V → Bool)
    (h : ∀ x y,A x y=true → B x y=true) : edges A xs≤edges B xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (filter_mono xs (A x) (B x) (h x)) ih

private theorem nonzero_mul {K : Type} [Field K] {a b : K} (ha : a≠0) (hb : b≠0) : a*b≠0 := by
  intro zero
  have p := congrArg (fun z => a⁻¹*z) zero
  change a⁻¹*(a*b)=a⁻¹*0 at p
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel ha,Semiring.one_mul,Semiring.mul_zero] at p
  exact hb p

/-- For unordered off-diagonal errors from a symmetric zero/one graph,
every field-valued rank-one approximation is dominated by the matrix of
one clique on a subset, whose complement vertices are isolated. -/
theorem rank_one_clique_replacement {V K : Type} [Field K]
    (R : V → V → Bool) (sym : ∀ x y,R x y=R y x) (M : V → V → K)
    (rank : FactorRankAtMost 1 M) :
    ∃ C : V → Bool, ∀ S : List V, errorCount R (cliqueMatrix (K:=K) C) S≤errorCount R M S := by
  classical
  obtain ⟨F,G,h⟩ := rank
  let f := fun x => (F x).1
  let g := fun x => (G x).1
  let C := fun x => decide (f x≠0 ∧ g x≠0)
  have product (x y) : M x y=f x*g y := by
    rw [h]
    change f x*g y+0=f x*g y
    grind
  have each (x y : V) (xy : M x y=if R x y then 1 else 0)
      (yx : M y x=if R y x then 1 else 0) :
      cliqueMatrix (K:=K) C x y=if R x y then 1 else 0 := by
    rw [product] at xy yx
    rw [sym y x] at yx
    cases color : R x y with
    | false =>
      simp only [color,Bool.false_eq_true,if_false] at xy yx ⊢
      by_cases red : (C x && C y) = true
      · have both := Bool.and_eq_true_iff.mp red
        have xn : f x≠0 ∧ g x≠0 := _root_.of_decide_eq_true both.1
        have yn : f y≠0 ∧ g y≠0 := _root_.of_decide_eq_true both.2
        exact False.elim (nonzero_mul xn.1 yn.2 xy)
      · exact if_neg red
    | true =>
      simp only [color,if_true] at xy yx ⊢
      have nz {a b : K} (one : a*b=1) : a≠0 ∧ b≠0 := by
        constructor
        · intro e
          rw [e,Semiring.zero_mul] at one
          exact Field.zero_ne_one one
        · intro e
          rw [e,Semiring.mul_zero] at one
          exact Field.zero_ne_one one
      have cx : C x=true := decide_eq_true ⟨(nz xy).1,(nz yx).2⟩
      have cy : C y=true := decide_eq_true ⟨(nz yx).1,(nz xy).2⟩
      simp [cliqueMatrix,cx,cy]
  refine ⟨C,?_⟩
  intro S
  apply count_mono
  intro x y wrong
  apply Classical.byContradiction
  intro clean
  have c : ¬(x=y ∨ M x y≠(if R x y then 1 else 0) ∨ M y x≠(if R y x then 1 else 0)) := by
    simpa [marked] using clean
  have ne : x≠y := fun e => c (Or.inl e)
  have hxy : M x y=if R x y then 1 else 0 := Classical.byContradiction (fun e => c (Or.inr (Or.inl e)))
  have hyx : M y x=if R y x then 1 else 0 := Classical.byContradiction (fun e => c (Or.inr (Or.inr e)))
  have a := each x y hxy hyx
  have b := each y x hyx hxy
  simp [marked,ne,a,b] at wrong

end Erdos77FactorRigidity

#print axioms Erdos77FactorRigidity.cliqueMatrix_rank_one
#print axioms Erdos77FactorRigidity.rank_one_clique_replacement
