import Mathlib

noncomputable section

open Set
open scoped BigOperators

namespace WastlundGhostEdge

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

/-- An ordinary row has capacity one. The ghost row, represented by none, has
unlimited capacity. Each column has capacity one. -/
structure Legal (s : Finset (Option R × C)) : Prop where
  col : ∀ {a b}, a ∈ s → b ∈ s → a.2 = b.2 → a = b
  row : ∀ {a b}, a ∈ s → b ∈ s → a.1 ≠ none → a.1 = b.1 → a = b

theorem Legal.mono {s t : Finset (Option R × C)} (hs : Legal s) (ht : t ⊆ s) : Legal t :=
  ⟨fun ha hb => hs.col (ht ha) (ht hb), fun ha hb => hs.row (ht ha) (ht hb)⟩

theorem Legal.insertGhost {s : Finset (Option R × C)} (hs : Legal s) (b : C)
    (avoid : ∀ a ∈ s, a.2 ≠ b) : Legal (insert (none, b) s) := by
  constructor
  · intro x y hx hy he
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · exact (avoid y hy he.symm).elim
    · exact (avoid x hx he).elim
    · exact hs.col hx hy he
  · intro x y hx hy hn he
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hn rfl).elim
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hn he).elim
    · exact hs.row hx hy hn he

def values (k : ℕ) (w : Option R × C → ℝ) (test : Finset (Option R × C) → Prop) : Set ℝ :=
  {v | ∃ s, Legal s ∧ s.card = k ∧ test s ∧ v = ∑ a ∈ s, w a}

/-- An enabled distinguished ghost edge gives exactly the old full costs or
the smaller costs (with that column deleted) plus its own cost. -/
theorem costFamilies (k : ℕ) (w : Option R × C → ℝ) (b : C) (x : ℝ) :
    values (k+1) (fun a => if a = (none,b) then x else w a) (fun _ => True) =
      values (k+1) w (fun s => (none,b) ∉ s) ∪
       (fun q => q + x) '' values k w (fun s => ∀ a ∈ s, a.2 ≠ b) := by
  classical
  let e : Option R × C := (none,b)
  have hw (s : Finset (Option R × C)) (hn : e ∉ s) :
      (∑ a ∈ s, if a = (none,b) then x else w a) = ∑ a ∈ s, w a := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    have h : a ≠ (none,b) := fun h => hn (show (none,b) ∈ s from h ▸ ha)
    simp [h]
  ext v
  constructor
  · rintro ⟨s, hs, hn, _, rfl⟩
    by_cases he : e ∈ s
    · right
      let t := s.erase e
      have hne : e ∉ t := Finset.notMem_erase _ _
      have hsub : t ⊆ s := Finset.erase_subset _ _
      have hav : ∀ a ∈ t, a.2 ≠ b := by
        intro a ha heq
        have hae : a = e := hs.col (hsub ha) he heq
        exact hne (hae ▸ ha)
      have hcard : t.card = k := by
        simp [t, Finset.card_erase_of_mem he, hn]
      refine ⟨∑ a ∈ t, w a, ⟨t, hs.mono hsub, hcard, hav, rfl⟩, ?_⟩
      have hi : insert e t = s := Finset.insert_erase he
      rw [← hi, Finset.sum_insert hne, hw t hne]
      simp [e, add_comm]
    · left
      exact ⟨s, hs, hn, he, hw s he⟩
  · rintro (⟨s, hs, hn, he, rfl⟩ | ⟨q, ⟨s, hs, hn, hav, rfl⟩, rfl⟩)
    · exact ⟨s, hs, hn, trivial, (hw s he).symm⟩
    · have hne : (none,b) ∉ s := fun he => hav _ he rfl
      refine ⟨insert (none,b) s, hs.insertGhost b hav, by simp [hne, hn], trivial, ?_⟩
      rw [Finset.sum_insert hne, hw s hne]
      simp [add_comm]

theorem leastEnabled {A B : Set ℝ} {p v : ℝ} (hp : IsLeast A p) (hv : IsLeast B v) (x : ℝ) :
    IsLeast (B ∪ (fun q => q+x) '' A) (min v (p+x)) := by
  constructor
  · rcases le_total v (p+x) with h | h
    · rw [min_eq_left h]
      exact Or.inl hv.1
    · rw [min_eq_right h]
      exact Or.inr ⟨p, hp.1, rfl⟩
  · rintro y (hy | ⟨q, hq, rfl⟩)
    · exact (min_le_left _ _).trans (hv.2 hy)
    · exact (min_le_right _ _).trans (add_le_add (hp.2 hq) (le_refl x))

theorem integrateEdge (p v t : ℝ) :
    (∫ x in (0:ℝ)..(v-p), t * Real.exp (t*(p+x))) =
      Real.exp (t*v) - Real.exp (t*p) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (t*(p+y)))
      (t * Real.exp (t*(p+x))) x := by
    convert (((hasDerivAt_id x).const_add p).const_mul t).exp using 1 <;> simp [id] <;> ring
  have hc : Continuous (fun x : ℝ => t * Real.exp (t*(p+x))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := v-p) (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have hpv : p + (v-p) = v := by ring
  simpa [hpv] using h

end WastlundGhostEdge
