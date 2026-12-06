import Ray
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace OrdinalRay

universe u v

/-- A serial construction that appends fresh adjacent vertices determines a simple ray. -/
theorem ray_of_fresh_transitions {V : Type u} {S : Type v} (G : SimpleGraph V)
    (start : S) (next : S → S) (tip : S → V) (seen : S → Finset V)
    (present : ∀ s, tip s ∈ seen s) (grows : ∀ s, seen s ⊆ seen (next s))
    (fresh : ∀ s, tip (next s) ∉ seen s) (edge : ∀ s, G.Adj (tip s) (tip (next s))) :
    HasRay G := by
  let state : ℕ → S := Nat.rec start (fun _ s => next s)
  have mono : Monotone (fun n => seen (state n)) :=
    monotone_nat_of_le_succ (fun n => grows (state n))
  have apart (i j : ℕ) (ij : i < j) : tip (state i) ≠ tip (state j) := by
    cases j with
    | zero => omega
    | succ k =>
      have old := mono (Nat.le_of_lt_succ ij) (present (state i))
      intro eq
      change tip (state i) = tip (next (state k)) at eq
      apply fresh (state k)
      rw [← eq]
      exact old
  refine ⟨fun n => tip (state n), ?_, fun n => edge (state n)⟩
  intro i j eq
  rcases lt_trichotomy i j with h | h | h
  · exact (apart _ _ h eq).elim
  · exact h
  · exact (apart _ _ h eq.symm).elim

private inductive Phase {V : Type u} (G : SimpleGraph V) (B : Set V)
    (tip : V) (seen : Finset V) where
  | center (active : tip ∈ B)
  | middle (dest : V) (active : dest ∈ B) (link : G.Adj tip dest) (fresh : dest ∉ seen)

private structure Trace {V : Type u} (G : SimpleGraph V) (B : Set V) where
  tip : V
  seen : Finset V
  present : tip ∈ seen
  phase : Phase G B tip seen

/-- An infinite family with infinite codegree on every two different vertices has
a ray, even if the family and all the common-neighbor sets overlap. -/
theorem ray_of_infinite_codegrees {V : Type u} (G : SimpleGraph V) (B : Set V)
    (large : B.Infinite) (codeg : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).Infinite) : HasRay G := by
  classical
  obtain ⟨v, hv⟩ := large.nonempty
  let start : Trace G B := ⟨v, {v}, Finset.mem_singleton_self _, .center hv⟩
  have extend (s : Trace G B) : ∃ t : Trace G B, s.seen ⊆ t.seen ∧
      t.tip ∉ s.seen ∧ G.Adj s.tip t.tip := by
    cases s.phase with
    | center active =>
      obtain ⟨z, hz, freshz⟩ := large.exists_notMem_finset s.seen
      have diff : s.tip ≠ z := by
        intro h
        exact freshz (h ▸ s.present)
      obtain ⟨m, hm, out⟩ := (codeg s.tip active z hz diff).exists_notMem_finset (insert z s.seen)
      have outm : m ∉ s.seen := fun h => out (Finset.mem_insert_of_mem h)
      have mz : m ≠ z := fun h => out (Finset.mem_insert.mpr (Or.inl h))
      have hz' : z ∉ insert m s.seen := fun h => (Finset.mem_insert.mp h).elim mz.symm freshz
      refine ⟨⟨m, insert m s.seen, Finset.mem_insert_self _ _, .middle z hz hm.2.symm hz'⟩,
        Finset.subset_insert _ _, outm, hm.1⟩
    | middle z hz link out =>
      exact ⟨⟨z, insert z s.seen, Finset.mem_insert_self _ _, .center hz⟩,
        Finset.subset_insert _ _, out, link⟩
  let next (s : Trace G B) := (extend s).choose
  exact ray_of_fresh_transitions G start next Trace.tip Trace.seen Trace.present
    (fun s => (extend s).choose_spec.1) (fun s => (extend s).choose_spec.2.1)
    (fun s => (extend s).choose_spec.2.2)

/-- At most finitely many vertices cover almost all of a positive reservoir, for
any downward-closed finite-union ideal containing the finite sets. -/
theorem finite_exceptional_reservoir {V : Type u} (G : SimpleGraph V) (hr : ¬ HasRay G)
    (small : Set V → Prop) (down : ∀ {A B : Set V}, A ⊆ B → small B → small A)
    (join : ∀ {A B : Set V}, small A → small B → small (A ∪ B))
    (finite : ∀ A : Set V, A.Finite → small A) (T : Set V) (positive : ¬ small T) :
    {v : V | small (T \ G.neighborSet v)}.Finite := by
  classical
  by_contra big
  apply hr
  apply ray_of_infinite_codegrees G _ big
  intro x hx y hy _
  change small (T \ G.neighborSet x) at hx
  change small (T \ G.neighborSet y) at hy
  intro hf
  apply positive
  apply down (B := ((T \ G.neighborSet x) ∪ (T \ G.neighborSet y)) ∪
    (G.neighborSet x ∩ G.neighborSet y))
  · intro v hv
    by_cases vx : v ∈ G.neighborSet x
    · by_cases vy : v ∈ G.neighborSet y
      · exact Or.inr ⟨vx,vy⟩
      · exact Or.inl (Or.inr ⟨hv,vy⟩)
    · exact Or.inl (Or.inl ⟨hv,vx⟩)
  · exact join (join hx hy) (finite _ hf)

/-- Finitely many obstructions suffice to protect an ordinary infinite set. -/
theorem finite_cofinite_neighbors {V : Type u} (G : SimpleGraph V) (hr : ¬ HasRay G)
    (T : Set V) (large : T.Infinite) : {v : V | (T \ G.neighborSet v).Finite}.Finite :=
  finite_exceptional_reservoir G hr Set.Finite (fun h fin => fin.subset h)
    (fun h k => h.union k) (fun _ h => h) T large

end OrdinalRay

#print axioms OrdinalRay.ray_of_fresh_transitions
#print axioms OrdinalRay.ray_of_infinite_codegrees
#print axioms OrdinalRay.finite_exceptional_reservoir
#print axioms OrdinalRay.finite_cofinite_neighbors
