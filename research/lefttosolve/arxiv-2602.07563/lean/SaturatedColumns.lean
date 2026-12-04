import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundSaturatedColumns

abbrev Matching (k m : ℕ) := (Fin k ↪ Fin m) × (Fin k ↪ Fin k)

def cost {k m : ℕ} (a : Fin m → Fin k → ℝ) (p : Matching k m) : ℝ :=
  ∑ i, a (p.1 i) (p.2 i)

theorem columnsPermute {k : ℕ} (col : Fin k ↪ Fin k) (u : Fin k → ℝ) :
    (∑ i, u (col i)) = ∑ j, u j := by
  let e := Equiv.ofBijective col ⟨col.injective, Finite.surjective_of_injective col.injective⟩
  exact Equiv.sum_comp e u

theorem costShift {k m : ℕ} (a : Fin m → Fin k → ℝ) (u : Fin k → ℝ)
    (p : Matching k m) :
    cost (fun r c => a r c + u c) p = cost a p + ∑ j, u j := by
  unfold cost
  rw [Finset.sum_add_distrib, columnsPermute p.2 u]

theorem rangeInfShift {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) (s : ℝ) :
    sInf (Set.range (fun j => f j + s)) = sInf (Set.range f) + s := by
  let g := fun j => f j + s
  obtain ⟨j, hj⟩ := (Set.range_nonempty f).csInf_mem (Set.finite_range f)
  obtain ⟨t, ht⟩ := (Set.range_nonempty g).csInf_mem (Set.finite_range g)
  change sInf (Set.range g) = sInf (Set.range f) + s
  apply le_antisymm
  · calc
      sInf (Set.range g) ≤ g j := csInf_le (Set.finite_range g).bddBelow ⟨j, rfl⟩
      _ = sInf (Set.range f) + s := by change f j + s = _; rw [hj]
  · calc
      sInf (Set.range f) + s ≤ f t + s :=
        add_le_add (csInf_le (Set.finite_range f).bddBelow ⟨t, rfl⟩) (le_refl s)
      _ = sInf (Set.range g) := ht

theorem costRange {k m : ℕ} (a : Fin m → Fin k → ℝ) :
    {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin k),
      v = ∑ i, a (row i) (col i)} = Set.range (cost a) := by
  ext v
  constructor
  · rintro ⟨r, c, h⟩
    exact ⟨(r, c), h.symm⟩
  · rintro ⟨⟨r, c⟩, h⟩
    exact ⟨r, c, h.symm⟩

theorem registeredColumnShift {k m : ℕ} (hkm : k ≤ m)
    (a : Fin m → Fin k → ℝ) (u : Fin k → ℝ) :
    sInf {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin k),
      v = ∑ i, (a (row i) (col i) + u (col i))} =
    sInf {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin k),
      v = ∑ i, a (row i) (col i)} + ∑ j, u j := by
  classical
  let inc : Fin k ↪ Fin m :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩, by
      intro i j h
      exact Fin.ext (congrArg (fun v : Fin m => v.val) h)⟩
  letI : Nonempty (Matching k m) := ⟨(inc, Function.Embedding.refl _)⟩
  rw [costRange (fun r c => a r c + u c), costRange a]
  have hfun : cost (fun r c => a r c + u c) =
      fun p => cost a p + ∑ j, u j := funext (costShift a u)
  rw [hfun]
  exact rangeInfShift (cost a) (∑ j, u j)

end WastlundSaturatedColumns
