module
prelude
public import CollisionResidualKernel
public import Init.Omega
public import Init.Data.List.Basic
public import Init.Data.Sum.Basic
public import Init.ByCases
public import Init.RCases
@[expose] public section
namespace Erdos41.CollisionResidualKernel

def total {ι : Type} (f : ι → Nat) : List ι → Nat
  | [] => 0
  | i :: s => f i + total f s

def mismatches {ι : Type} (L R : ι → Nat) : List ι → List ι
  | [] => []
  | i :: s => if L i = R i then mismatches L R s else i :: mismatches L R s

private def allDifferent {ι : Type} (L R : ι → Nat) : List ι → Prop
  | [] => True
  | i :: s => L i ≠ R i ∧ allDifferent L R s

private theorem all_mismatch {ι : Type} (L R : ι → Nat) (s : List ι) :
    allDifferent L R (mismatches L R s) := by
  induction s with
  | nil => trivial
  | cons i s ih => by_cases h : L i = R i <;> simp [mismatches, h, allDifferent, ih]

private theorem balance {ι : Type} (L R : ι → Nat) (s : List ι) :
    total L s + total R (mismatches L R s) = total R s + total L (mismatches L R s) := by
  induction s with
  | nil => rfl
  | cons i s ih => by_cases h : L i = R i <;> simp [mismatches, total, h] <;> omega

private theorem short {ι : Type} {A : Nat → Prop} (hA : ThreeMatch A)
    (L R : ι → Nat) (hL : ∀ i, A (L i)) (hR : ∀ i, A (R i))
    (hsep : ∀ i j, L i = R j → i = j) (s : List ι)
    (hs : total L s = total R s) (hd : allDifferent L R s) (hl : s.length ≤ 3) : s = [] := by
  cases s with
  | nil => rfl
  | cons i xs =>
    have hne : L i ≠ R i := hd.1
    cases xs with
    | nil => simp [total] at hs; exact (hne hs).elim
    | cons j ys =>
      cases ys with
      | nil =>
        have h := hA (L i) (L j) (R i) (R i) (R j) (R i)
          (hL i) (hL j) (hR i) (hR i) (hR j) (hR i) (by simp [total] at hs; omega)
        rcases h with e | e | e
        · exact (hne e).elim
        · have hij := hsep i j e
          subst j
          exact (hne e).elim
        · exact (hne e).elim
      | cons k zs =>
        cases zs with
        | nil =>
          have h := residual_three hA L R hL hR hsep i j k (by simp [total] at hs; omega)
          exact (hne h.1).elim
        | cons a tail =>
          simp only [List.length_cons] at hl
          omega

/-- Recovery for an arbitrary finite list of positions under three-term uniqueness. -/
theorem reconstruct {ι : Type} {A : Nat → Prop} (hA : ThreeMatch A)
    (s : List ι) (L R : ι → Nat) (hL : ∀ i, A (L i)) (hR : ∀ i, A (R i))
    (hsep : ∀ i j, L i = R j → i = j) (hs : total L s = total R s)
    (hshort : (mismatches L R s).length ≤ 3) : mismatches L R s = [] := by
  have h := balance L R s
  exact short hA L R hL hR hsep _ (by omega) (all_mismatch ..) hshort

/-- A zero mismatch list gives value agreement at every input position. -/
theorem at_slot {ι : Type} (s : List ι) (L R : ι → Nat) (h : mismatches L R s = []) :
    ∀ i, i ∈ s → L i = R i := by
  induction s with
  | nil => intro i hi; cases hi
  | cons j s ih =>
    by_cases h0 : L j = R j
    · simp only [mismatches, h0, ↓reduceIte] at h
      intro i hi
      cases hi with
      | head => exact h0
      | tail _ hi => exact ih h i hi
    · simp [mismatches, h0] at h

/-- For colored records of fixed imbalance the hypothesis on cross-side matches
follows from the disjoint colors and the absence of within-record cancellation. -/
theorem signed_separation {ι : Type} (c : Nat → ι) (u v u' v' : ι → Nat)
    (cu : ∀ i, c (u i) = i) (cv : ∀ i, c (v i) = i)
    (cu' : ∀ i, c (u' i) = i) (cv' : ∀ i, c (v' i) = i)
    (hne : ∀ i, u i ≠ v i) (hne' : ∀ i, u' i ≠ v' i) :
    ∀ i j : ι ⊕ ι, Sum.elim u v' i = Sum.elim u' v j → i = j := by
  intro a b he
  cases a with
  | inl i =>
    cases b with
    | inl j => change u i = u' j at he; exact congrArg Sum.inl (by simpa only [cu,cu'] using congrArg c he)
    | inr j =>
      change u i = v j at he
      have h : i = j := by simpa only [cu,cv] using congrArg c he
      subst j
      exact (hne i he).elim
  | inr i =>
    cases b with
    | inl j =>
      change v' i = u' j at he
      have h : i = j := by simpa only [cv',cu'] using congrArg c he
      subst j
      exact (hne' i he.symm).elim
    | inr j => change v' i = v j at he; exact congrArg Sum.inr (by simpa only [cv',cv] using congrArg c he)

/-- Any three unobserved oriented slots of two collision records are determined
by the remaining slots. For four colors this yields all 56 five-slot projections. -/
theorem collision_distance {ι : Type} {A : Nat → Prop} (hA : ThreeMatch A)
    (slots : List (ι ⊕ ι)) (c : Nat → ι) (u v u' v' : ι → Nat)
    (hu : ∀ i, A (u i)) (hv : ∀ i, A (v i)) (hu' : ∀ i, A (u' i)) (hv' : ∀ i, A (v' i))
    (cu : ∀ i, c (u i) = i) (cv : ∀ i, c (v i) = i)
    (cu' : ∀ i, c (u' i) = i) (cv' : ∀ i, c (v' i) = i)
    (hne : ∀ i, u i ≠ v i) (hne' : ∀ i, u' i ≠ v' i)
    (hs : total (Sum.elim u v') slots = total (Sum.elim u' v) slots)
    (hshort : (mismatches (Sum.elim u v') (Sum.elim u' v) slots).length ≤ 3) :
    ∀ i, i ∈ slots → Sum.elim u v' i = Sum.elim u' v i := by
  apply at_slot
  apply reconstruct hA slots (Sum.elim u v') (Sum.elim u' v)
  · intro i; cases i with | inl i => exact hu i | inr i => exact hv' i
  · intro i; cases i with | inl i => exact hu' i | inr i => exact hv i
  · exact signed_separation c u v u' v' cu cv cu' cv' hne hne'
  · exact hs
  · exact hshort

end Erdos41.CollisionResidualKernel
#print axioms Erdos41.CollisionResidualKernel.reconstruct
#print axioms Erdos41.CollisionResidualKernel.collision_distance
