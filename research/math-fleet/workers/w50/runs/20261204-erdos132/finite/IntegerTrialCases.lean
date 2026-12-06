import IntegerGramSoundness
import IntegerCasesCore

namespace Erdos132.IntegerHitting.Expr

private def partialSlots (f : Expr) (j : ℕ) : List ℕ :=
  (List.range j).foldl (fun prior i =>
    prior ++ [f.degree + f.majorant (boundsAt prior i f.degree) + 1]) []

private theorem snoc (f : Expr) (j : ℕ) :
    partialSlots f (j+1) = partialSlots f j ++
      [f.degree + f.majorant (boundsAt (partialSlots f j) j f.degree) + 1] := by
  simp only [partialSlots,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem length_partial (f : Expr) (j : ℕ) : (partialSlots f j).length=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [snoc,ih]

private theorem before {α : Type} {l : List α} {v z : α} {i : ℕ} (hi : i < l.length) :
    (l++[v]).getD i z=l.getD i z := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

private theorem last_getD {α : Type} (l : List α) (v z : α) :
    (l++[v]).getD l.length z=v := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

private theorem same_bounds (l : List ℕ) (v j d : ℕ) (hj : j ≤ l.length) :
    boundsAt (l++[v]) j d = boundsAt l j d := by
  funext i
  by_cases hi : i<j
  · simp only [boundsAt,if_pos hi,before (lt_of_lt_of_le hi hj)]
  · simp only [boundsAt,if_neg hi]

private theorem partial_gap (f : Expr) (j : ℕ) : ∀ i < j,
    f.degree + f.majorant (boundsAt (partialSlots f j) i f.degree) <
      (partialSlots f j).getD i 0 := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    rw [snoc]
    have hle : i ≤ (partialSlots f j).length := by rw [length_partial]; omega
    rw [same_bounds _ _ _ _ hle]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with beforeJ|rfl
    · rw [before (by simpa [length_partial] using beforeJ)]
      exact ih i beforeJ
    · have endval (v : ℕ) : (partialSlots f j ++ [v]).getD j 0 = v := by
        have hh := last_getD (partialSlots f j) v 0
        rwa [length_partial] at hh
      rw [endval]
      exact Nat.lt_succ_self _

theorem slots_separated (f : Expr) : f.separated f.slots=true := by
  change (decide (f.width ≤ (partialSlots f f.width).length) && _) = true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    rw [length_partial]
  · apply List.all_eq_true.mpr
    intro i hi
    apply decide_eq_true
    have hi' : i < (partialSlots f f.width).length := List.mem_range.mp hi
    rw [length_partial] at hi'
    exact partial_gap f f.width i hi'

/-- Completeness of the deterministic integer identity test. -/
theorem checked_iff (f : Expr) : f.checked=true ↔ ∀ x : ℕ → ℝ, f.real x=0 := by
  constructor
  · exact f.checked_sound
  · intro allX
    apply Bool.and_eq_true_iff.mpr
    refine ⟨slots_separated f,?_⟩
    apply beq_iff_eq.mpr
    let s : ℕ → ℤ := fun i => (f.slots.getD i 0 : ℤ)
    have h : ((f.integer s : ℤ) : ℝ) = 0 := (cast_integer f s).trans (allX _)
    exact_mod_cast h

end Erdos132.IntegerHitting.Expr

namespace Erdos132.IntegerGram
open Erdos132.ReflectedPattern (Certificate factorsValid)
open Erdos132.PlanarGram (Plane sqDist)

theorem checked_of_test {n k : ℕ} {s : Certificate} {slots : List ℕ}
    (ok : checkAt n k s slots=true) : checked n k s=true := by
  obtain ⟨v,z⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨v,(expression n k s).checked_iff.mpr
    (fun x => (expression n k s).test_sound slots z x)⟩

/-- Any recorded word in a kernel-accepted bank contradicts a realization. -/
theorem bank_excludes {n k : ℕ} [NeZero n] [NeZero k] (bank : List (CheckedCase n k))
    {word : ℕ} (mem : word ∈ bankWords bank) (p : Fin n → Plane)
    (pinj : Function.Injective p) (x : Fin k → ℝ) (xinj : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (label word i j))
    (hits : ∀ c, ∃ i j, i < j ∧ label word i j = c) : False := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact excludes_realization t.source (checked_of_test t.accepted) p pinj x xinj edge hits

end Erdos132.IntegerGram
#print axioms Erdos132.IntegerHitting.Expr.checked_iff
#print axioms Erdos132.IntegerGram.bank_excludes
