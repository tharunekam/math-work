import Mathlib.Data.Set.Countable
import Mathlib.Order.WellFounded

/-! Countable forward closures for directed set mappings on a well-order. -/

namespace OrdinalRay

universe u

variable {V : Type u}

/-- The vertices reached in exactly a given number of steps. -/
def forwardLayer (F : V → Set V) (x : V) : ℕ → Set V
  | 0 => {x}
  | n + 1 => ⋃ y ∈ forwardLayer F x n, F y

/-- The vertices reachable by a finite sequence of steps, including the starting vertex. -/
def forwardHull (F : V → Set V) (x : V) : Set V := ⋃ n, forwardLayer F x n

theorem mem_forwardHull_self (F : V → Set V) (x : V) : x ∈ forwardHull F x :=
  Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x⟩

theorem forwardHull_step (F : V → Set V) {x y z : V}
    (hy : y ∈ forwardHull F x) (hz : z ∈ F y) : z ∈ forwardHull F x := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hn, hz⟩⟩⟩

theorem countable_forwardHull (F : V → Set V) (small : ∀ x, (F x).Countable)
    (x : V) : (forwardHull F x).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.countable_singleton x
  | succ n ih => exact ih.biUnion (fun y _ => small y)

variable [LinearOrder V] [WellFoundedLT V]

/-- The least starting vertex whose forward hull contains the given vertex. -/
noncomputable def forwardLeader (F : V → Set V) (x : V) : V :=
  wellFounded_lt.min {i | x ∈ forwardHull F i} ⟨x, mem_forwardHull_self F x⟩

theorem mem_forwardHull_leader (F : V → Set V) (x : V) :
    x ∈ forwardHull F (forwardLeader F x) :=
  wellFounded_lt.min_mem {i | x ∈ forwardHull F i} ⟨x, mem_forwardHull_self F x⟩

theorem forwardLeader_le_of_step (F : V → Set V) {x y : V} (h : y ∈ F x) :
    forwardLeader F y ≤ forwardLeader F x := by
  exact wellFounded_lt.min_le (s := {i | y ∈ forwardHull F i})
    (forwardHull_step F (mem_forwardHull_leader F x) h)

theorem countable_forwardLeader_fiber (F : V → Set V) (small : ∀ x, (F x).Countable)
    (i : V) : {x | forwardLeader F x = i}.Countable := by
  apply (countable_forwardHull F small i).mono
  intro x hx
  change forwardLeader F x = i at hx
  exact hx ▸ mem_forwardHull_leader F x

end OrdinalRay

#print axioms OrdinalRay.mem_forwardHull_self
#print axioms OrdinalRay.forwardHull_step
#print axioms OrdinalRay.countable_forwardHull
#print axioms OrdinalRay.mem_forwardHull_leader
#print axioms OrdinalRay.forwardLeader_le_of_step
#print axioms OrdinalRay.countable_forwardLeader_fiber
