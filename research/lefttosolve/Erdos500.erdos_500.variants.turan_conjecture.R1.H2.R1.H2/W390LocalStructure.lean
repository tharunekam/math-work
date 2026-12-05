import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

/-! The four-vertex cleanliness condition and the flexible-extension minority bound. -/

namespace W390Structure

variable {V : Type*} [DecidableEq V]

def Clean (G : Finset (Finset V)) : Prop :=
  ¬ G.ContainsCompleteHypergraph 3 4 ∧
    ∀ S : Finset V, S.card = 4 → (G.hypergraphInduce S).card ≠ 1

section FlexiblePairs

omit [DecidableEq V] in
private theorem count_if (s : Finset V) (P : V → Prop) [DecidablePred P] :
    (∑ x ∈ s, if P x then 1 else 0) = (s.filter P).card := by
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq V] in
/-- In a complete bipartite graph, if every edge is charged to at least one
endpoint and no vertex receives more than r charges, the smaller side has at
most 2r vertices. -/
theorem minority_from_charges (A B : Finset V) (P : V → V → Prop) (r : ℕ)
    [∀ x, DecidablePred (P x)]
    (hcover : ∀ x ∈ A, ∀ y ∈ B, P x y ∨ P y x)
    (ha : ∀ x ∈ A, (B.filter (P x)).card ≤ r)
    (hb : ∀ y ∈ B, (A.filter (P y)).card ≤ r) : min A.card B.card ≤ 2 * r := by
  classical
  let f (x y : V) : ℕ := if P x y then 1 else 0
  have ha' (x) (hx : x ∈ A) : (∑ y ∈ B, f x y) ≤ r := by
    simpa only [f, count_if] using ha x hx
  have hb' (y) (hy : y ∈ B) : (∑ x ∈ A, f y x) ≤ r := by
    simpa only [f, count_if] using hb y hy
  have hleft : (∑ x ∈ A, ∑ y ∈ B, f x y) ≤ A.card * r := by
    calc
      _ ≤ ∑ _x ∈ A, r := Finset.sum_le_sum ha'
      _ = _ := by simp
  have hright : (∑ x ∈ A, ∑ y ∈ B, f y x) ≤ B.card * r := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _y ∈ B, r := Finset.sum_le_sum hb'
      _ = _ := by simp
  have volume : (∑ _x ∈ A, ∑ _y ∈ B, (1 : ℕ)) = A.card * B.card := by simp
  have htotal : A.card * B.card ≤ A.card * r + B.card * r := by
    calc
      A.card * B.card = _ := volume.symm
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, (f x y + f y x) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        rcases hcover x hx y hy with h | h
        · simp [f, h]
        · simp [f, h]
      _ = (∑ x ∈ A, ∑ y ∈ B, f x y) + ∑ x ∈ A, ∑ y ∈ B, f y x := by
        simp_rw [Finset.sum_add_distrib]
      _ ≤ _ := Nat.add_le_add hleft hright
  by_contra hlarge
  have haLarge : 2 * r < A.card := lt_min_iff.mp (Nat.lt_of_not_ge hlarge) |>.1
  have hbLarge : 2 * r < B.card := lt_min_iff.mp (Nat.lt_of_not_ge hlarge) |>.2
  have h1 := Nat.mul_lt_mul_of_pos_right haLarge (show 0 < B.card by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right hbLarge (show 0 < A.card by omega)
  nlinarith only [htotal, h1, h2]

omit [DecidableEq V] in
/-- Fix two vertices of a triple system. For two candidate third vertices x,y,
the two pivot link counts have a common summand (the other two faces). Thus
oppositely colored flexible extensions cannot both have the ambiguous count
two when tested against one another. The minority has size at most 2r. -/
theorem flexible_extension_minority (A B : Finset V) (color : V → ℕ)
    (shared : V → V → ℕ) (hsymm : ∀ x y, shared x y = shared y x) (r : ℕ)
    (hzero : ∀ x ∈ A, color x = 0) (hone : ∀ y ∈ B, color y = 1)
    (ha : ∀ x ∈ A, (B.filter (fun y => color y + shared x y ≠ 2)).card ≤ r)
    (hb : ∀ y ∈ B, (A.filter (fun x => color x + shared y x ≠ 2)).card ≤ r) :
    min A.card B.card ≤ 2 * r := by
  apply minority_from_charges A B (fun x y => color y + shared x y ≠ 2) r _ ha hb
  intro x hx y hy
  rw [hzero x hx, hone y hy, hsymm y x]
  omega

end FlexiblePairs

end W390Structure
