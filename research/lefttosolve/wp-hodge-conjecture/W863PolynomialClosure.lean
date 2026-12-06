import W863PolynomialProjection
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Finite-coordinate operations on real polynomial sign descriptions -/

namespace W863PolynomialClosure

open W863PolynomialPullback MvPolynomial

variable {σ τ : Type*}

theorem preimage {A : (σ → ℝ) → Prop} (hA : Presented A)
    (v : σ → MvPolynomial τ ℝ) :
    Presented (fun x => A (fun i => eval x (v i))) := by
  obtain ⟨k, p, accept, h⟩ := hA
  refine ⟨k, fun i => bind₁ v (p i), accept, fun x => ?_⟩
  have comp (j : Fin k) : eval x (bind₁ v (p j)) = eval (fun i => eval x (v i)) (p j) :=
    eval₂Hom_bind₁ (RingHom.id ℝ) x v (p j)
  simpa only [comp] using h (fun i => eval x (v i))

theorem constant (b : Prop) : Presented (fun _ : σ → ℝ => b) :=
  ⟨0, Fin.elim0, fun _ => b, fun _ => Iff.rfl⟩

theorem negate {A : (σ → ℝ) → Prop} (h : Presented A) : Presented (fun x => ¬ A x) := by
  obtain ⟨k, p, a, h⟩ := h
  exact ⟨k, p, fun z => ¬ a z, fun x => not_congr (h x)⟩

theorem conjunction {A B : (σ → ℝ) → Prop} (ha : Presented A) (hb : Presented B) :
    Presented (fun x => A x ∧ B x) := by
  classical
  exact (negate (ha.imp (negate hb))).congr fun _ => by tauto

theorem disjunction {A B : (σ → ℝ) → Prop} (ha : Presented A) (hb : Presented B) :
    Presented (fun x => A x ∨ B x) := by
  classical
  exact ((negate ha).imp hb).congr fun _ => by tauto

theorem all_finset {ι : Type*} (s : Finset ι) (B : ι → (σ → ℝ) → Prop)
    (h : ∀ i ∈ s, Presented (B i)) : Presented (fun x => ∀ i ∈ s, B i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (constant True).congr fun _ => by simp
  | @insert i s hi ih =>
    exact (conjunction (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr fun _ => by simp

theorem all_finite {ι : Type*} [Fintype ι] (B : ι → (σ → ℝ) → Prop)
    (h : ∀ i, Presented (B i)) : Presented (fun x => ∀ i, B i x) :=
  (all_finset Finset.univ B (fun i _ => h i)).congr fun _ => by simp

theorem equal (p q : MvPolynomial σ ℝ) :
    Presented (fun x => eval x p = eval x q) := by
  refine ⟨1, fun _ => p - q, fun z => z 0 = 0, fun x => ?_⟩
  simp only [sign_eq_zero_iff, map_sub, sub_eq_zero]

theorem le (p q : MvPolynomial σ ℝ) :
    Presented (fun x => eval x p ≤ eval x q) := by
  refine ⟨1, fun _ => q - p, fun z => z 0 ≠ -1, fun x => ?_⟩
  simp only [map_sub]
  have hs : SignType.sign (eval x q - eval x p) = -1 ↔ eval x q < eval x p := by
    rw [sign_eq_neg_one_iff, sub_neg]
  exact not_lt.symm.trans (not_congr hs).symm

/-- Vary the coordinates in a finite set while fixing the others. -/
theorem exists_updates (s : Finset σ) {A : (σ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x => ∃ y, (∀ i ∉ s, y i = x i) ∧ A y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply hA.congr
    intro x
    constructor
    · exact fun hx => ⟨x, fun _ _ => rfl, hx⟩
    · rintro ⟨y, hy, ha⟩
      exact (funext fun i => hy i (by simp)) ▸ ha
  | @insert i s hi ih =>
    let v (j : σ) : MvPolynomial (Option σ) ℝ := if j = i then X none else X (some j)
    have one := W863PolynomialProjection.exists_coordinate (preimage ih v)
    apply one.congr
    intro x
    constructor
    · rintro ⟨b, y, hy, ha⟩
      refine ⟨y, fun j hj => ?_, ha⟩
      have hs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      have hji : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      simpa [v, hji] using hy j hs
    · rintro ⟨y, hy, ha⟩
      refine ⟨y i, y, fun j hj => ?_, ha⟩
      by_cases hji : j = i
      · subst j
        simp [v]
      · simpa [v, hji] using hy j (by simp [hji, hj])

/-- Existential projection of a whole arbitrary finite block of real coordinates. -/
theorem exists_finiteCoordinates [Fintype τ] {A : (σ ⊕ τ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∃ y : τ → ℝ, A (Sum.elim x y)) := by
  classical
  let s : Finset (σ ⊕ τ) := Finset.univ.image Sum.inr
  let v : σ ⊕ τ → MvPolynomial σ ℝ := Sum.elim X (fun _ => 0)
  apply (preimage (exists_updates s hA) v).congr
  intro x
  constructor
  · rintro ⟨u, hu, ha⟩
    refine ⟨fun j => u (.inr j), ?_⟩
    have fixed (i : σ) : u (.inl i) = x i := by
      simpa [v] using hu (.inl i) (by simp [s])
    have eqn : u = Sum.elim x (fun j => u (.inr j)) := by
      funext j
      cases j with
      | inl i => exact fixed i
      | inr _ => rfl
    exact eqn ▸ ha
  · rintro ⟨y, ha⟩
    refine ⟨Sum.elim x y, ?_, ha⟩
    intro j hj
    cases j with
    | inl i => simp [v]
    | inr i => exact False.elim (hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem forall_finiteCoordinates [Fintype τ] {A : (σ ⊕ τ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∀ y : τ → ℝ, A (Sum.elim x y)) := by
  classical
  apply (negate (exists_finiteCoordinates (negate hA))).congr
  intro x
  simp only [not_exists, not_not]

end W863PolynomialClosure
