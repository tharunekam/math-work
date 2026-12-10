import Mathlib

/-!
# Overlap types of the first and seventh rungs of a forced strip
The two rail walks bound the sum of the heights of an intersection.
Once that sum is four and the endpoints are separate, degree three leaves
exactly the following four possible equality patterns.
Session sess-20261210-0059-a615.
-/
namespace Cage70.Strip
open Finset

variable {α : Type*}

/-- Two pairs of distinct neighbors at a cubic vertex must meet. -/
lemma neighbors_intersect (N : Finset α) (card : N.card ≤ 3)
    {a b c d : α} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hd : d ∈ N)
    (ab : a ≠ b) (cd : c ≠ d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra! q
  obtain ⟨ac,ad,bc,bd⟩ := q
  have sub : ({a,b,c,d} : Finset α) ⊆ N := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have four : ({a,b,c,d} : Finset α).card = 4 := by
    rw [card_insert_of_notMem (by simp [ab,ac,ad]),
      card_insert_of_notMem (by simp [bc,bd]),
      card_insert_of_notMem (by simp [cd]),card_singleton]
  have := card_le_card sub
  omega

def fit (left right : Bool) (p q : Fin 5) : Prop :=
  (left = true ∧ p = 1 ∧ q = 3) ∨
  ((left = true ∨ right = true) ∧ p = 2 ∧ q = 2) ∨
  (right = true ∧ p = 3 ∧ q = 1)

/-- At an interior position the two adjacent rung vertices are distinct
members of the neighbor set. This is exactly nonbacktracking. -/
def Interior (N : α → Finset α) (P : Fin 5 → α) : Prop :=
  ∀ i j k : Fin 5, i.val + 1 = j.val → j.val + 1 = k.val →
    P i ∈ N (P j) ∧ P k ∈ N (P j) ∧ P i ≠ P k

lemma intersection_forces_next (N : α → Finset α) (degree : ∀ x, (N x).card ≤ 3)
    {P Q : Fin 5 → α} (hp : Interior N P) (hq : Interior N Q)
    {a b c d e f : Fin 5}
    (ab : a.val + 1 = b.val) (bc : b.val + 1 = c.val)
    (de : d.val + 1 = e.val) (ef : e.val + 1 = f.val)
    (mid : P b = Q e) :
    P a = Q d ∨ P a = Q f ∨ P c = Q d ∨ P c = Q f := by
  obtain ⟨pa,pc,ne⟩ := hp a b c ab bc
  obtain ⟨qd,qf,ne'⟩ := hq d e f de ef
  rw [mid] at pa pc
  exact neighbors_intersect _ (degree _) pa pc qd qf ne ne'

theorem seven_overlap (N : α → Finset α) (degree : ∀ x, (N x).card ≤ 3)
    {P Q : Fin 5 → α} (hp : Interior N P) (hq : Interior N Q)
    (height : ∀ i j, P i = Q j → i.val + j.val = 4)
    (sep : P 0 ≠ Q 4) (sep' : P 4 ≠ Q 0) :
    ∃ left right : Bool, ∀ i j, P i = Q j ↔ fit left right i j := by
  classical
  have avoid (i j : Fin 5) (bad : i.val + j.val ≠ 4) : P i ≠ Q j :=
    fun e => bad (height i j e)
  have mid : P 2 = Q 2 ↔ P 1 = Q 3 ∨ P 3 = Q 1 := by
    constructor
    · intro h
      have z := intersection_forces_next N degree hp hq
        (a:=1) (c:=3) (d:=1) (f:=3) rfl rfl rfl rfl h
      exact Or.imp_right (fun u => u.resolve_right (avoid 3 3 (by decide)))
        (z.resolve_left (avoid 1 1 (by decide)))
    · rintro (h|h)
      · have z := intersection_forces_next N degree hp hq
          (a:=0) (c:=2) (d:=2) (f:=4) rfl rfl rfl rfl h
        exact (((z.resolve_left (avoid 0 2 (by decide))).resolve_left sep).resolve_right
          (avoid 2 4 (by decide)))
      · have z := intersection_forces_next N degree hp hq
          (a:=2) (c:=4) (d:=0) (f:=2) rfl rfl rfl rfl h
        exact (z.resolve_left (avoid 2 0 (by decide))).resolve_right
          (not_or.mpr ⟨sep',avoid 4 2 (by decide)⟩)
  refine ⟨decide (P 1 = Q 3),decide (P 3 = Q 1),?_⟩
  intro i j
  simp only [fit,decide_eq_true_eq]
  constructor
  · intro e
    have h := height i j e
    have cases : (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨
        (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (sep e).elim
    · exact Or.inl ⟨e,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨mid.mp e,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨e,rfl,rfl⟩)
    · exact (sep' e).elim
  · rintro (⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact e
    · exact mid.mpr e
    · exact e

end Cage70.Strip
#print axioms Cage70.Strip.seven_overlap
