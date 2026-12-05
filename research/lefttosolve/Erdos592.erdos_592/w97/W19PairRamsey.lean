/- SPDX-License-Identifier: Apache-2.0 -/
import Init

namespace W97PairRamsey
private def Cofinal (P : Nat → Prop) : Prop := ∀ n, ∃ j, n ≤ j ∧ P j

private theorem split {P : Nat → Prop} (h : Cofinal P) (Q : Nat → Prop) :
    Cofinal (fun j => P j ∧ Q j) ∨ Cofinal (fun j => P j ∧ ¬ Q j) := by
  classical
  by_cases yes : Cofinal (fun j => P j ∧ Q j)
  · exact Or.inl yes
  · right
    have bad : ∃ N, ∀ j, N ≤ j → P j → ¬ Q j := by
      apply Classical.byContradiction
      intro hn
      apply yes
      intro n
      apply Classical.byContradiction
      intro hb
      exact hn ⟨n,fun j hj hp hq => hb ⟨j,hj,hp,hq⟩⟩
    obtain ⟨N,hN⟩ := bad
    intro n
    obtain ⟨j,hj,hp⟩ := h (max n N)
    exact ⟨j,Nat.le_trans (Nat.le_max_left _ _) hj,hp,hN j
      (Nat.le_trans (Nat.le_max_right _ _) hj) hp⟩

private theorem strict_of_steps {f : Nat → Nat} (h : ∀ i, f i < f (i+1)) :
    ∀ {i j}, i < j → f i < f j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e | he
    · subst e; exact h _
    · exact Nat.lt_trans (ih he) (h j)

private theorem sequence {P : Nat → Prop} (h : Cofinal P) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧ ∀ i, P (f i) := by
  let pick (n : Nat) := Classical.choose (h n)
  have hp (n : Nat) : n ≤ pick n ∧ P (pick n) := Classical.choose_spec (h n)
  let f : Nat → Nat := Nat.rec (pick 0) (fun _ last => pick (last+1))
  have step (i : Nat) : f i < f (i+1) := (hp _).1
  refine ⟨f,fun _ _ hlt => strict_of_steps step hlt,?_⟩
  intro i
  cases i with
  | zero => exact (hp 0).2
  | succ i => exact (hp (f i+1)).2

private structure Stage where
  tail : Nat → Prop
  large : Cofinal tail

private noncomputable def point (s : Stage) := Classical.choose (s.large 0)
private theorem belongs (s : Stage) : s.tail (point s) := (Classical.choose_spec (s.large 0)).2

private theorem extend (E : Nat → Nat → Prop) (s : Stage) :
    ∃ t : Stage, (∀ y, t.tail y → s.tail y ∧ point s < y) ∧
      ((∀ y, t.tail y → E (point s) y) ∨ (∀ y, t.tail y → ¬ E (point s) y)) := by
  let P (y : Nat) := s.tail y ∧ point s < y
  have hp : Cofinal P := by
    intro n
    obtain ⟨y,hy,hs⟩ := s.large (max n (point s+1))
    exact ⟨y,Nat.le_trans (Nat.le_max_left _ _) hy,hs,Nat.le_trans (Nat.le_max_right _ _) hy⟩
  rcases split hp (E (point s)) with yes | no
  · exact ⟨⟨_,yes⟩,fun _ h => h.1,Or.inl (fun _ h => h.2)⟩
  · exact ⟨⟨_,no⟩,fun _ h => h.1,Or.inr (fun _ h => h.2)⟩

/-- Infinite two-color Ramsey for increasing pairs of natural numbers. -/
theorem homogeneous_pairs (E : Nat → Nat → Prop) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      ((∀ i j, i < j → E (f i) (f j)) ∨ (∀ i j, i < j → ¬ E (f i) (f j))) := by
  classical
  let s : Nat → Stage := Nat.rec ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,True.intro⟩⟩
    (fun _ prev => Classical.choose (extend E prev))
  have spec (n : Nat) := Classical.choose_spec (extend E (s n))
  have next (n y : Nat) (h : (s (n+1)).tail y) : (s n).tail y ∧ point (s n) < y :=
    (spec n).1 y h
  have inc : ∀ {i j}, i < j → point (s i) < point (s j) :=
    strict_of_steps (f := fun i => point (s i)) (fun n => (next n _ (belongs _)).2)
  have nested (i j : Nat) (hij : i ≤ j) : (s i).tail (point (s j)) := by
    have sub : ∀ n, i ≤ n → ∀ y, (s n).tail y → (s i).tail y := by
      intro n h
      induction h with
      | refl => exact fun _ hy => hy
      | step _ ih => exact fun y hy => ih y (next _ y hy).1
    exact sub j hij _ (belongs _)
  let good (n : Nat) := ∀ y, (s (n+1)).tail y → E (point (s n)) y
  have color (i j : Nat) (hij : i < j) : E (point (s i)) (point (s j)) ↔ good i := by
    have mem := nested (i+1) j hij
    constructor
    · intro h
      rcases (spec i).2 with yes | no
      · exact yes
      · exact (no _ mem h).elim
    · exact fun h => h _ mem
  have all : Cofinal (fun _ => True) := fun n => ⟨n,Nat.le_refl _,True.intro⟩
  rcases split all good with pos | neg
  · obtain ⟨f,hf,h⟩ := sequence pos
    exact ⟨fun i => point (s (f i)),fun i j hij => inc (hf i j hij),
      Or.inl (fun i j hij => (color _ _ (hf i j hij)).mpr (h i).2)⟩
  · obtain ⟨f,hf,h⟩ := sequence neg
    exact ⟨fun i => point (s (f i)),fun i j hij => inc (hf i j hij),
      Or.inr (fun i j hij e => (h i).2 ((color _ _ (hf i j hij)).mp e))⟩

end W97PairRamsey
