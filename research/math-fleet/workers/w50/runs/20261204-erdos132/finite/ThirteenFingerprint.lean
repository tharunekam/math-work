import ThirteenDegreeMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace Erdos132.ThirteenFingerprint

open Finset

/-- Only equality between edge colours is used; no correspondence of palette names is assumed. -/
def Preserves (v w : ℕ) (σ : Equiv.Perm Vertex) : Prop :=
  ∀ i j a b : Vertex, i≠j → a≠b →
    (digit v i j=digit v a b ↔ digit w (σ i) (σ j)=digit w (σ a) (σ b))

private def rooted (w : ℕ) (i j : Vertex) : ℕ :=
  if i=j then 0 else (mass w (digit w i j))^2 * (degree w (digit w i j) i)^2

private theorem slot (w : ℕ) (i j : Vertex) :
    (∑ c : Colour, (mass w c)^2*(degree w c i)^2*mark w c i j) = rooted w i j := by
  by_cases ij : i=j
  · simp [mark,rooted,ij]
  · calc
      _ = (mass w (digit w i j))^2*(degree w (digit w i j) i)^2*mark w (digit w i j) i j := by
        apply Finset.sum_eq_single (digit w i j)
        · intro c _ ne
          simp [mark,ij,Ne.symm ne]
        · simp
      _ = rooted w i j := by simp [mark,rooted,ij]

private theorem expand (w : ℕ) : fingerprint w = ∑ i, ∑ j, rooted w i j := by
  calc
    fingerprint w = ∑ c, ∑ i, ∑ j, (mass w c)^2*(degree w c i)^2*mark w c i j := by
      unfold fingerprint
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum]
      change (mass w c)^2*(degree w c i)^3=(mass w c)^2*(degree w c i)^2*(degree w c i)
      ring
    _ = ∑ i, ∑ j, ∑ c, (mass w c)^2*(degree w c i)^2*mark w c i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact slot w i j

theorem invariant {v w : ℕ} {σ : Equiv.Perm Vertex} (h : Preserves v w σ) :
    fingerprint v=fingerprint w := by
  rw [expand,expand]
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  refine Fintype.sum_equiv σ _ _ ?_
  intro j
  by_cases ij : i=j
  · simp [rooted,ij]
  · have ij' := σ.injective.ne ij
    have one (a b : Vertex) :
        mark v (digit v i j) a b = mark w (digit w (σ i) (σ j)) (σ a) (σ b) := by
      by_cases ab : a=b
      · simp [mark,ab]
      · simp only [mark,if_neg ab,if_neg (σ.injective.ne ab)]
        have eq := h a b i j ab ij
        by_cases same : digit v a b = digit v i j
        · simp only [if_pos same,if_pos (eq.mp same)]
        · simp only [if_neg same,if_neg (fun x => same (eq.mpr x))]
    have locals (a : Vertex) :
        degree v (digit v i j) a = degree w (digit w (σ i) (σ j)) (σ a) :=
      Fintype.sum_equiv σ _ _ (one a)
    have whole : mass v (digit v i j) = mass w (digit w (σ i) (σ j)) :=
      Fintype.sum_equiv σ _ _ locals
    simp only [rooted,if_neg ij,if_neg ij',whole,locals]

end Erdos132.ThirteenFingerprint
#print axioms Erdos132.ThirteenFingerprint.invariant
