import CubicObstruction
import StructuralUpstream

/-! A prescribed finite B₃ prefix gives a root-equivalent obstruction. -/

namespace Erdos41.PrefixSearch
open Set

private def BoundedSequence :=
  ∃ (D : ℕ) (f : ℕ → ℕ), StrictMono f ∧ (∀ i, f i ≤ D*(i+1)^3) ∧
    NtupleCondition (Set.range f) 3

private theorem root_iff_no_bounded : (type_of% @Erdos41.erdos_41) ↔ ¬ BoundedSequence := by
  classical
  rw [root_iff_finite_deadline_obstruction]
  constructor
  · rintro h ⟨D,f,hf,hc,hA⟩
    obtain ⟨n,hn⟩ := h D
    exact hn ((infinite_iff_all_prefixes _).mp ⟨f,hf,hc,hA⟩ n)
  · intro h D
    by_contra! hall
    obtain ⟨f,hf,hc,hA⟩ := (infinite_iff_all_prefixes _).mpr hall
    exact h ⟨D,f,hf,hc,hA⟩

/-- A single prescribed bounded B₃ prefix gives a complete test for the
original Erdős question. A counterexample would extend this *exact* prefix
and still contain a cubic-bounded increasing sequence. -/
theorem root_iff_prescribed_prefix (P : Set ℕ) (M : ℕ) (hP : NtupleCondition P 3)
    (p : ℕ) (hp : p ∈ P) (hM : ∀ x ∈ P, x ≤ M) :
    (type_of% @Erdos41.erdos_41) ↔
      ¬ ∃ (B : Set ℕ) (D : ℕ) (f : ℕ → ℕ), NtupleCondition B 3 ∧
        B ∩ Iic M = P ∧ StrictMono f ∧ range f ⊆ B ∧
        ∀ i, f i ≤ D*(i+1)^3 := by
  rw [root_iff_no_bounded]
  constructor
  · rintro h ⟨B,D,f,hB,_,hf,hs,hc⟩
    exact h ⟨D,f,hf,hc,b3_of_subset hB hs⟩
  · rintro h ⟨D,f,hf,hc,hB⟩
    let r := M*3+1
    let L := r*3+1
    have hr : M*3<r := by dsimp [r]; omega
    have hL : r*3<L := by dsimp [L]; omega
    have hm : M<r := by omega
    have hl : 0<L := by omega
    let B : Set ℕ := {z | PrefixTransplant.Graft (· ∈ P) (· ∈ range f) r L z}
    have hg : NtupleCondition B 3 := (list_B3_iff_upstream _).mp
      (PrefixTransplant.graft_B3 ((list_B3_iff_upstream _).mpr hP)
        ((list_B3_iff_upstream _).mpr hB) p (f 0) hp ⟨0,rfl⟩ hM hr hL)
    refine h ⟨B,r+L*D,fun i => r+L*f i,hg,?_,?_,?_,?_⟩
    · ext x
      constructor
      · rintro ⟨hx,hy⟩
        rcases hx with hu | ⟨t,_,ht⟩
        · exact hu
        · change x ≤ M at hy
          omega
      · intro hx
        exact ⟨Or.inl hx,hM _ hx⟩
    · intro i j hij
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (hf hij) hl) r
    · rintro x ⟨i,rfl⟩
      exact Or.inr ⟨f i,⟨i,rfl⟩,rfl⟩
    · intro i
      have h₁ := Nat.mul_le_mul_left L (hc i)
      have h₂ : r ≤ r*(i+1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
      rw [Nat.add_mul, Nat.mul_assoc]
      exact Nat.add_le_add h₂ h₁

#print axioms root_iff_prescribed_prefix
end Erdos41.PrefixSearch
