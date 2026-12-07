import NineStarSlots
import IndexedOctalEncoding

namespace Erdos132.NineStarPhysical

open Finset
open Erdos132.ExtensionCensus (octalDigit occurrences occurrences_positions realized_counts Plane)
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.NineStarBudget (Test)
open Erdos132.NineStarSlots (internal spokes)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

theorem list_range_count (p : Nat → Bool) (n : Nat) :
    (List.range n).countP p = ((Finset.range n).filter (fun i => p i=true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,Finset.range_succ,List.countP_append,Finset.filter_insert]
    by_cases atLast : p n=true
    · simp [atLast,ih]
    · simp [atLast,ih]

theorem actual_count (word : Nat) (f : Vertex ↪ Plane) (length : Nat ↪ ℝ)
    (metric : ∀ i j : Vertex, i<j → dist (f i) (f j)=length (colour word i j))
    (label : Nat) :
    (List.range 78).countP (fun s => decide (octalDigit word s=label)) =
      pairMultiplicity (univ.map f) (length label) := by
  rw [list_range_count]
  simp only [decide_eq_true_eq]
  rw [←occurrences_positions]
  unfold pairMultiplicity
  rw [realized_counts word f length metric label]
  omega

def oldEdge (word k : Nat) (label : Nat → Nat) (q s : Nat) : Bool :=
  decide (q<k ∧ octalDigit word s=label q)

theorem physical_upper (word k : Nat) (f : Vertex ↪ Plane) (length : Nat ↪ ℝ)
    (metric : ∀ i j : Vertex, i<j → dist (f i) (f j)=length (colour word i j))
    (label cap : Nat → Nat)
    (upper : ∀ q<k, pairMultiplicity (univ.map f) (length (label q)) ≤ cap q)
    (q : Nat) :
    (List.range 78).countP (oldEdge word k label q) ≤ if q<k then cap q else 0 := by
  by_cases used : q<k
  · simp only [oldEdge,used,true_and,if_true]
    rw [actual_count word f length metric (label q)]
    exact upper q used
  · simp [oldEdge,used]

/-- Transfer a checked finite four-star obstruction to the canonical
pair multiplicities of a physically realized thirteen-site word. -/
theorem excludes {r : Test} {threshold : Nat} (valid : r.thresholdOK threshold=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<r.profiles.length)
    (word oldCount : Nat) (f : Vertex ↪ Plane) (length : Nat ↪ ℝ)
    (metric : ∀ a b : Vertex, a<b → dist (f a) (f b)=length (colour word a b))
    (label cap : Nat → Nat)
    (upper : ∀ q<oldCount, pairMultiplicity (univ.map f) (length (label q)) ≤ cap q)
    (room : ∀ q, 4*(if q<oldCount then cap q else 0) ≤ r.room.getD q 0)
    (h₀ : ∀ q, r.star i q=internal.countP (oldEdge word oldCount label q) +
      4*(spokes 0).countP (oldEdge word oldCount label q))
    (h₁ : ∀ q, r.star j q=internal.countP (oldEdge word oldCount label q) +
      4*(spokes 1).countP (oldEdge word oldCount label q))
    (h₂ : ∀ q, r.star k q=internal.countP (oldEdge word oldCount label q) +
      4*(spokes 2).countP (oldEdge word oldCount label q))
    (h₃ : ∀ q, r.star l q=internal.countP (oldEdge word oldCount label q) +
      4*(spokes 3).countP (oldEdge word oldCount label q)) : False :=
  Erdos132.NineStarSlots.encoded_threshold_rows valid ij jk kl last (oldEdge word oldCount label)
    (fun q => if q<oldCount then cap q else 0) (physical_upper word oldCount f length metric label cap upper)
    room h₀ h₁ h₂ h₃

end Erdos132.NineStarPhysical
#print axioms Erdos132.NineStarPhysical.actual_count
#print axioms Erdos132.NineStarPhysical.excludes
