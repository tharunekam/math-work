import OrderedChordMismatch
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.CyclicChordRecurrence

open Finset Erdos132.OrderedChordMismatch
open scoped Classical

private theorem filtered_sort (A : Finset ℝ) (p : ℝ → Bool) :
    A.sort.filter p = (A.filter (fun x => p x = true)).sort := by
  apply (A.sortedLT_sort.pairwise.filter p).sortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
  intro x
  simp

/-- The merge count is precisely the cardinality of the actual symmetric
difference of the two finite spectra. -/
theorem finset_mismatch (X Y : Finset ℝ) {h a b : ℝ}
    (hx : Cadence h a X.sort) (hy : Cadence h b Y.sort) (pitch : h ≠ 1) (centers : a ≠ b) :
    X.card+Y.card ≤ 5*((X \ Y) ∪ (Y \ X)).card+4 := by
  classical
  let U := X ∪ Y
  let p : ℝ → Bool := fun d => decide (d ∈ X)
  let q : ℝ → Bool := fun d => decide (d ∈ Y)
  have ex : U.filter (fun d => p d = true) = X := by
    ext d
    by_cases x : d ∈ X <;> simp [U,p,x]
  have ey : U.filter (fun d => q d = true) = Y := by
    ext d
    by_cases y : d ∈ Y <;> simp [U,q,y]
  have ed : U.filter (fun d => (p d != q d) = true) = (X \ Y) ∪ (Y \ X) := by
    ext d
    by_cases x : d ∈ X <;> by_cases y : d ∈ Y <;> simp [U,p,q,x,y]
  have lx : U.sort.filter p = X.sort := (filtered_sort U p).trans (congrArg (fun S : Finset ℝ => S.sort) ex)
  have ly : U.sort.filter q = Y.sort := (filtered_sort U q).trans (congrArg (fun S : Finset ℝ => S.sort) ey)
  have hd := filtered_mismatch p q U.sort (lx.symm ▸ hx) (ly.symm ▸ hy) pitch centers
  simpa only [lx,ly,filtered_sort,ed,length_sort] using hd

/-- Three equally spaced angular samples recover the center of a list of
squared chord lengths by an affine second-order recurrence. -/
theorem cosine_triple (a b u θ : ℝ) :
    (a-b*Real.cos (u-θ))+(a-b*Real.cos (u+θ))-2*Real.cos θ*(a-b*Real.cos u) =
      2*(1-Real.cos θ)*a := by
  rw [Real.cos_sub,Real.cos_add]
  ring

def window (f : ℕ → ℝ) (j : ℕ) : ℕ → List ℝ
  | 0 => []
  | n+1 => f j::window f (j+1) n

theorem ofFn_window (f : ℕ → ℝ) (j n : ℕ) :
    List.ofFn (fun i : Fin n => f (j+i.val)) = window f j n := by
  induction n generalizing j with
  | zero => simp [window]
  | succ n ih =>
    simp only [List.ofFn_succ,Fin.val_zero,Nat.add_zero,window]
    congr 1
    rw [←ih (j+1)]
    apply congrArg List.ofFn
    funext i
    apply congrArg f
    change j+(i.val+1)=(j+1)+i.val
    omega

theorem cadence_window {f : ℕ → ℝ} {h a : ℝ}
    (localEq : ∀ j, f j + f (j+2) - 2*h*f (j+1) = 2*(1-h)*a) (j n : ℕ) :
    Cadence h a (window f j n) := by
  induction n generalizing j with
  | zero =>
    intro pre x y z post eq
    have len := congrArg List.length eq
    simp [window] at len
  | succ n ih =>
    intro pre x y z post eq
    cases pre with
    | cons v pre => exact ih (j+1) pre x y z post (List.cons.inj eq).2
    | nil =>
      cases n with
      | zero => simp [window] at eq
      | succ n =>
        cases n with
        | zero => simp [window] at eq
        | succ n =>
          simp only [window,List.nil_append,List.cons.injEq] at eq
          obtain ⟨ex,ey,ez,_⟩ := eq
          simpa only [ex,ey,ez] using localEq j

noncomputable def sample (a b φ θ : ℝ) (j : ℕ) : ℝ := a-b*Real.cos (φ+(j:ℝ)*θ)

theorem sample_cadence (a b φ θ : ℝ) (j n : ℕ) :
    Cadence (Real.cos θ) a (List.ofFn (fun i : Fin n => sample a b φ θ (j+i.val))) := by
  rw [ofFn_window]
  apply cadence_window
  intro k
  let u := φ+((k:ℝ)+1)*θ
  have left : φ+(k:ℝ)*θ = u-θ := by dsimp [u]; ring
  have right : φ+((k:ℝ)+2)*θ = u+θ := by dsimp [u]; ring
  unfold sample
  push_cast
  rw [left,right]
  exact cosine_triple a b u θ

/-- Arithmetic that turns the aligned-spectrum comparison into a uniform
bound in the unequal divisible case. -/
theorem divisible_case {n m R X Y D : ℕ} (small : 2*m ≤ n)
    (sizes : n/2 ≤ X) (_other : n/2 ≤ Y) (mismatch : X+Y ≤ 5*D+4) (rare : D ≤ R) :
    n+m ≤ 20*R+30 := by omega

/-- In the equal-order case there are k internal chords per polygon, at
most k+1 cross chords, and every internal chord outside the cross spectrum is rare. -/
theorem equal_case {n R O I U C D : ℕ}
    (outer : O=n/2) (inner : I=n/2) (unionCount : 2*U=O+I+D)
    (mismatch : O+I ≤ 5*D+4) (cross : C ≤ n/2+1) (rare : U ≤ C+R) :
    n+n ≤ 20*R+30 := by omega

end Erdos132.CyclicChordRecurrence
#print axioms Erdos132.CyclicChordRecurrence.finset_mismatch
#print axioms Erdos132.CyclicChordRecurrence.cosine_triple
#print axioms Erdos132.CyclicChordRecurrence.sample_cadence
#print axioms Erdos132.CyclicChordRecurrence.divisible_case
#print axioms Erdos132.CyclicChordRecurrence.equal_case
