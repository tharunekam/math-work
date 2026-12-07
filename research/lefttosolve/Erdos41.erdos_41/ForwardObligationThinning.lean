prelude
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.ByCases
import Init.Omega

namespace Erdos41.ForwardObligationThinning

/-- Remove the first copy of a pending obligation. Other ranks keep their tickets. -/
private def consume (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: t => if x = a then t else a :: consume x t

private theorem consume_length (x : Nat) (t : List Nat) (h : x ∈ t) :
    (consume x t).length + 1 = t.length := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    by_cases e : x = a
    · simp [consume, e]
    · have hx : x ∈ t := (List.mem_cons.mp h).resolve_left e
      have ht := ih hx
      simp only [consume, if_neg e, List.length_cons]
      omega

private theorem consume_preserves {x y : Nat} (hxy : y ≠ x) (t : List Nat)
    (hy : y ∈ t) : y ∈ consume x t := by
  induction t with
  | nil => simp at hy
  | cons a t ih =>
    by_cases e : x = a
    · subst a
      simpa [consume] using (List.mem_cons.mp hy).resolve_left hxy
    · simp only [consume, if_neg e]
      rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (ih h)

def pending (next : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let t := pending next n
    if n ∈ t then consume n t else next n ++ t

def Chosen (next : Nat → List Nat) (n : Nat) : Prop := n ∉ pending next n

def tally (next : Nat → List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if n ∈ pending next n then tally next n else tally next n + 1

theorem zero_chosen (next : Nat → List Nat) : Chosen next 0 := by
  simp [Chosen, pending]

private theorem persists (next : Nat → List Nat) {u y : Nat}
    (hu : y ∈ pending next u) (v : Nat) (huv : u ≤ v) (hvy : v ≤ y) :
    y ∈ pending next v := by
  induction v with
  | zero =>
    have e : u = 0 := by omega
    simpa [e] using hu
  | succ v ih =>
    by_cases e : u = v + 1
    · simpa [e] using hu
    · have hv : y ∈ pending next v := ih (by omega) (by omega)
      simp only [pending]
      split
      · exact consume_preserves (by omega) _ hv
      · exact List.mem_append_right _ hv

theorem excludes (next : Nat → List Nat) {i j : Nat} (hi : Chosen next i)
    (hij : i < j) (h : j ∈ next i) : ¬ Chosen next j := by
  intro hj
  apply hj
  apply persists next (u := i + 1) (v := j) (huv := by omega) (hvy := by omega)
  simpa only [pending, if_neg (show i ∉ pending next i from hi)] using
    (List.mem_append_left (pending next i) h)

private theorem budget_step (next : Nat → List Nat) {n K bonus : Nat}
    (bound : (next n).length ≤ K)
    (old : n + (pending next n).length + bonus ≤ (K + 1) * tally next n) :
    (n + 1) + (pending next (n + 1)).length + bonus ≤ (K + 1) * tally next (n + 1) := by
  by_cases h : n ∈ pending next n
  · have L := consume_length n _ h
    simp only [pending, tally, if_pos h]
    omega
  · simp only [pending, tally, if_neg h, List.length_append, Nat.mul_add, Nat.mul_one]
    omega

theorem prefix_bound (next : Nat → List Nat) (K : Nat) (bound : ∀ n, (next n).length ≤ K)
    (n : Nat) : n + (pending next n).length ≤ (K + 1) * tally next n := by
  induction n with
  | zero => simp [pending, tally]
  | succ n ih => exact budget_step next (bonus := 0) (bound n) ih

theorem first_free_prefix_bound (next : Nat → List Nat) (K : Nat)
    (bound : ∀ n, (next n).length ≤ K) (free : next 0 = []) (n : Nat) :
    n + 1 + (pending next (n + 1)).length + K ≤ (K + 1) * tally next (n + 1) := by
  induction n with
  | zero => simp [pending, tally, free, Nat.add_comm]
  | succ n ih => exact budget_step next (bonus := K) (bound (n+1)) ih

theorem tally_counts (next : Nat → List Nat) (n : Nat) :
    tally next n = ((List.range n).filter (fun i => decide (i ∉ pending next i))).length := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    by_cases e : n ∈ pending next n
    · simp [tally, List.range_succ, List.filter_append, ih, e]
    · simp [tally, List.range_succ, List.filter_append, ih, e]

#print axioms tally_counts
#print axioms excludes
#print axioms prefix_bound
#print axioms first_free_prefix_bound

end Erdos41.ForwardObligationThinning
