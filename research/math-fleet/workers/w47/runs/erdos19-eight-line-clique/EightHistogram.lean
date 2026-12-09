import Mathlib.Data.Finset.Card
import EightMarkings
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos19.EightExtend

variable {V : Type*} [DecidableEq V]

def bucket (points : Finset V) (sig : V → Nat) (m : Nat) := points.filter (fun v => sig v=m)

def picked (points : Finset V) (sig : V → Nat) (on : V → Bool) (m : Nat) :=
  (bucket points sig m).filter (fun v => on v)

/-- The lower half of a promoted incidence histogram retains exactly the
unmarked points of each old type. Equality holds for the zero type as well. -/
theorem lower_bucket (points : Finset V) (sig : V → Nat) (bit m : Nat)
    (on : V → Bool) (below : m<bit) :
    bucket points (fun v => promote (sig v) bit (on v)) m =
      bucket points sig m \ picked points sig on m := by
  ext v
  by_cases member : v∈points
  · cases active : on v <;> simp [bucket,picked,promote,member,active] <;> omega
  · simp [bucket,picked,member]

/-- The upper half encodes every moved point and its original type. -/
theorem upper_bucket (points : Finset V) (sig : V → Nat) (bit m : Nat)
    (on : V → Bool) (range : ∀ v∈points,sig v<bit) :
    bucket points (fun v => promote (sig v) bit (on v)) (m+bit) =
      picked points sig on m := by
  ext v
  by_cases member : v∈points
  · have bounded:=range v member
    cases active : on v <;> simp [bucket,picked,promote,member,active] <;> omega
  · simp [bucket,picked,member]

/-- A new linear line selects at most one point with any fixed nonzero
signature. The zero signature can occur with arbitrary multiplicity. -/
theorem picked_nonzero_at_most_one (points : Finset V) (sig : V → Nat)
    (on : V → Bool) (separate : ∀ x∈points,∀ y∈points,x≠y →
      on x=true → on y=true → (sig x &&& sig y)=0) {m : Nat} (nonzero : m≠0) :
    (picked points sig on m).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  rcases Finset.mem_filter.mp hx with ⟨xb,chosenX⟩
  rcases Finset.mem_filter.mp hy with ⟨yb,chosenY⟩
  rcases Finset.mem_filter.mp xb with ⟨memberX,sameX⟩
  rcases Finset.mem_filter.mp yb with ⟨memberY,sameY⟩
  by_contra different
  have clash := separate x memberX y memberY different chosenX chosenY
  rw [sameX,sameY,Nat.and_self] at clash
  exact nonzero clash

/-- The possible nonzero old types on the added line have pairwise disjoint
old-line indices. This is the exact admissibility check in the rank-eight census. -/
theorem picked_types_disjoint (points : Finset V) (sig : V → Nat)
    (on : V → Bool) (separate : ∀ x∈points,∀ y∈points,x≠y →
      on x=true → on y=true → (sig x &&& sig y)=0) {m n : Nat} (diff : m≠n)
    (hm : (picked points sig on m).Nonempty) (hn : (picked points sig on n).Nonempty) :
    (m &&& n)=0 := by
  obtain ⟨x,hx⟩:=hm
  obtain ⟨y,hy⟩:=hn
  rcases Finset.mem_filter.mp hx with ⟨xb,chosenX⟩
  rcases Finset.mem_filter.mp hy with ⟨yb,chosenY⟩
  rcases Finset.mem_filter.mp xb with ⟨memberX,sameX⟩
  rcases Finset.mem_filter.mp yb with ⟨memberY,sameY⟩
  have different : x≠y := fun h => diff (sameX.symm.trans ((congrArg sig h).trans sameY))
  simpa only [sameX,sameY] using separate x memberX y memberY different chosenX chosenY

#print axioms lower_bucket
#print axioms upper_bucket
#print axioms picked_nonzero_at_most_one
#print axioms picked_types_disjoint
end Erdos19.EightExtend
