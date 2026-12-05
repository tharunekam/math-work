import SignedPacking
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Shell occurrence packing

Signed B₃ packing bounds the number of shell triples supporting disjoint
lag patterns at the specified bin width.
-/

namespace Erdos41

/-- The anchor precedes the shell. A lag within one bin width of the anchor
allows approximate additive relations between compatible anchor lags. -/
def ShellTriple (A : Set ℕ) (W : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
    ∃ T j d : ℕ, t.1 < T ∧ 0 < d ∧ d*W ≤ t.1+W ∧ t.1 ≤ d*W+W ∧
      T+j*W ≤ t.2.1 ∧ t.2.1 < T+(j+1)*W ∧
      T+(j+d)*W ≤ t.2.2 ∧ t.2.2 < T+(j+d+1)*W

/-- All approximately matched pairs in all later shells share one
signed-value budget. Each triple may use its own shell and lag. -/
theorem shell_triples_budget {A : Set ℕ} (hA : NtupleCondition A 3)
    (W : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (hS : ∀ t ∈ S, ShellTriple A W t) :
    S.card ≤ 4*W+1 := by
  have h := signed_triples_symmetric_window hA S (2*W) (by
    intro t ht
    obtain ⟨hx,hb,hc,T,j,d,ha,hd,hlow,hhigh,hbl,hbu,hcl,hcu⟩ := hS t ht
    have hstep : W ≤ d*W := by
      simpa using Nat.mul_le_mul_right W (show 1≤d by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hbu hcl hcu
    exact ⟨hx,hb,hc,by omega,by omega,by omega,by omega,by omega⟩)
  omega

/-- Counting all occurrences costs at most the maximum multiplicity of a triple.
The endpoints determine their lag within a shell. -/
theorem shell_occurrences_budget {α : Type*} {A : Set ℕ} (hA : NtupleCondition A 3)
    (W D : ℕ) (occ : Finset α) (tr : α → ℕ × ℕ × ℕ)
    (hs : ∀ i ∈ occ, ShellTriple A W (tr i))
    (hm : ∀ t ∈ occ.image tr, (occ.filter (fun i => tr i=t)).card ≤ D) :
    occ.card ≤ (4*W+1)*D := by
  classical
  have h := shell_triples_budget hA W (occ.image tr) (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hs i hi)
  calc
    occ.card = ∑ t ∈ occ.image tr, (occ.filter (fun i => tr i=t)).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _ ∈ occ.image tr, D := Finset.sum_le_sum hm
    _ = (occ.image tr).card*D := by simp
    _ ≤ (4*W+1)*D := Nat.mul_le_mul_right D h

end Erdos41
#print axioms Erdos41.shell_occurrences_budget
