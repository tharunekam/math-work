module
prelude
public import PrefixTransplant

@[expose] public section
namespace Erdos41.SymmetricTripleSpectrum
open PrefixTransplant

/-- Sum of the positive affine images of the entries of a list. -/
def cost (m : Nat) (l : List Nat) : Nat := m * l.sum + l.length

theorem cost_eq_affine_sum (m : Nat) (l : List Nat) :
    cost m l = (l.map (fun x => m*x+1)).sum := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    simp only [cost, List.sum_cons, List.length_cons, Nat.mul_add] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Two lists record positive and negative occurrences, respectively.
Equality of the two transported multisets is equality of the signed profile.
A size at most three permits indistinguishable zero slots to complete the row. -/
def SignedCore (P : Nat → Prop) (m : Nat) (size : Nat → Prop) : Prop :=
  ∀ p n u v : List Nat, Supported P p → Supported P n →
      Supported P u → Supported P v → size (p.length+n.length) →
      size (u.length+v.length) → cost m (p++v) = cost m (u++n) →
      (p++v).Perm (u++n)

private theorem join_support {P : Nat → Prop} {u v : List Nat}
    (hu : Supported P u) (hv : Supported P v) : Supported P (u++v) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hu _ h
  · exact hv _ h

private theorem shorter {P : Nat → Prop} (bh : B3 P) {u v : List Nat}
    (hu : Supported P u) (hv : Supported P v)
    (leq : u.length = v.length) (small : u.length ≤ 3) (same : u.sum = v.sum) :
    u.Perm v := by
  by_cases empty : u = []
  · subst u
    cases v <;> simp_all
  obtain ⟨a,ha⟩ : ∃ a, a ∈ u := by
    cases u with
    | nil => exact False.elim (empty rfl)
    | cons x xs => exact ⟨x, .head _⟩
  let pad := List.replicate (3-u.length) a
  have hpad : Supported P pad := by
    intro x hx
    have eq := List.eq_of_mem_replicate hx
    simpa [eq] using hu a ha
  apply (List.perm_append_left_iff pad).mp
  apply bh _ _ (join_support hpad hu) (join_support hpad hv)
  · simp only [pad, List.length_append, List.length_replicate]
    omega
  · simp only [pad, List.length_append, List.length_replicate]
    omega
  · simp [same]

private theorem zero_sum (u : List Nat) (h : u.length = 0) : u.sum = 0 := by
  cases u <;> simp_all

private theorem split_three (u v : List Nat)
    (total : u.length + v.length = 6) (eq : cost 3 u = cost 3 v) :
    u.length = v.length ∧ u.sum = v.sum := by
  unfold cost at eq
  by_cases hu : u.length = 0
  · have := zero_sum u hu
    omega
  by_cases hv : v.length = 0
  · have := zero_sum v hv
    omega
  have small : u.length=1 ∨ u.length=2 ∨ u.length=3 ∨ u.length=4 ∨ u.length=5 := by omega
  rcases small with h|h|h|h|h <;> omega

private theorem split_five (u v : List Nat)
    (total : u.length + v.length ≤ 6) (eq : cost 5 u = cost 5 v) :
    u.length = v.length ∧ u.sum = v.sum := by
  unfold cost at eq
  by_cases hu : u.length = 0
  · have := zero_sum u hu
    omega
  by_cases hv : v.length = 0
  · have := zero_sum v hv
    omega
  by_cases hs : u.sum < v.sum
  · omega
  by_cases ht : v.sum < u.sum
  · omega
  omega

theorem three_without_zero {P : Nat → Prop} (bh : B3 P) : SignedCore P 3 (· = 3) := by
  intro p n u v hp hn hu hv h₁ h₂ eq
  have total : (p++v).length + (u++n).length = 6 := by
    simp only [List.length_append]
    omega
  obtain ⟨lengths,sums⟩ := split_three _ _ total eq
  exact shorter bh (join_support hp hv) (join_support hu hn) lengths (by omega) sums

theorem five_with_zero {P : Nat → Prop} (bh : B3 P) : SignedCore P 5 (· ≤ 3) := by
  intro p n u v hp hn hu hv h₁ h₂ eq
  have total : (p++v).length + (u++n).length ≤ 6 := by
    simp only [List.length_append]
    omega
  obtain ⟨lengths,sums⟩ := split_five _ _ total eq
  exact shorter bh (join_support hp hv) (join_support hu hn) lengths (by omega) sums

theorem positive_half {P : Nat → Prop} (m : Nat) (size : Nat → Prop)
    (three : size 3) (core : SignedCore P m size) : B3 P := by
  intro u v hu hv lu lv eq
  have hn : Supported P [] := by simp [Supported]
  have same := core u [] v [] hu hn hv hn
    (by simpa [lu] using three) (by simpa [lv] using three)
    (by simp [cost,lu,lv,eq])
  simpa using same

theorem three_iff (P : Nat → Prop) : B3 P ↔ SignedCore P 3 (· = 3) :=
  ⟨three_without_zero, positive_half 3 _ rfl⟩

theorem five_iff (P : Nat → Prop) : B3 P ↔ SignedCore P 5 (· ≤ 3) :=
  ⟨five_with_zero, positive_half 5 _ (by decide : 3 ≤ 3)⟩

end Erdos41.SymmetricTripleSpectrum

#print axioms Erdos41.SymmetricTripleSpectrum.cost_eq_affine_sum
#print axioms Erdos41.SymmetricTripleSpectrum.three_iff
#print axioms Erdos41.SymmetricTripleSpectrum.five_iff
