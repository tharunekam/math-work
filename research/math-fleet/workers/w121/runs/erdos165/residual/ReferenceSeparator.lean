import RamseyCriticalCutExpansion

namespace Erdos165.ReferenceSeparator

open Erdos165.CutExpansion

variable {V : Type*} [DecidableEq V]

/-- If an independent reference set T is disjoint and anticomplete to C,
the rank of C is at most the global rank bound minus the reference weight.
No assumption on edges outside T is needed. -/
theorem rank_bound_of_reference (E : V → V → Prop)
    (symm : ∀ u v, E u v → E v u)
    {W C T : Finset V} {a : ℕ}
    (hC : C ⊆ W) (hT : T ⊆ W) (hi : Independent E T)
    (hd : Disjoint T C)
    (hcross : ∀ u ∈ T, ∀ v ∈ C, ¬ E u v)
    (hmax : ∀ J ⊆ W, Independent E J → J.card ≤ a) :
    ∀ J ⊆ C, Independent E J → J.card ≤ a - T.card := by
  classical
  intro J hJ hj
  have hdj : Disjoint T J := by
    rw [Finset.disjoint_left]
    intro v hv hvj
    exact (Finset.disjoint_left.mp hd) hv (hJ hvj)
  have hsub : T ∪ J ⊆ W := Finset.union_subset hT (hJ.trans hC)
  have hind : Independent E (T ∪ J) := by
    intro u hu v hv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hi u hu v hv
    · exact hcross u hu v (hJ hv)
    · intro huv
      exact hcross v hv u (hJ hu) (symm u v huv)
    · exact hj u hu v hv
  have hbound := hmax _ hsub hind
  rw [Finset.card_union_of_disjoint hdj] at hbound
  omega

/-- Exact finite separator profile for a support graph punctured both on and
off its reference maximum set. A and B may have arbitrary actual cross
edges between their nonreference vertices. T and Q are the reference sets
on the two sides; the balance hypothesis allows at most r lost reference
vertices. The envelope U is an upper bound on the order at a given rank.
The comparison hcrit is the rank-upper-bound form of deletion-criticality. -/
theorem reference_separator_profile (E : V → V → Prop)
    (symm : ∀ u v, E u v → E v u) (f U : ℕ → ℝ)
    {W A B Z T Q : Finset V} {a r : ℕ}
    (hA : A ⊆ W) (hB : B ⊆ W) (hZ : Z ⊆ W)
    (hT : T ⊆ A) (hQ : Q ⊆ B)
    (hpart : W \ (A ∪ Z) = B) (hAB : Disjoint A B)
    (hiT : Independent E T) (hiQ : Independent E Q)
    (hcrossT : ∀ u ∈ T, ∀ v ∈ B, ¬ E u v)
    (hcrossQ : ∀ u ∈ Q, ∀ v ∈ A, ¬ E u v)
    (hbalance : a ≤ T.card + Q.card + r)
    (hmax : ∀ J ⊆ W, Independent E J → J.card ≤ a)
    (hcrit : ∀ D ⊆ W, ∀ b : ℕ,
      (∀ J ⊆ W \ D, Independent E J → J.card ≤ b) →
      f a ≤ (D.card : ℝ) + f b)
    (henv : ∀ C ⊆ W, ∀ b : ℕ,
      (∀ J ⊆ C, Independent E J → J.card ≤ b) → (C.card : ℝ) ≤ U b) :
    f a - f (a - T.card) ≤ (Z.card : ℝ) + U (T.card + r) := by
  classical
  have hTB : Disjoint T B := by
    rw [Finset.disjoint_left]
    intro v hv hBv
    exact (Finset.disjoint_left.mp hAB) (hT hv) hBv
  have hQA : Disjoint Q A := by
    rw [Finset.disjoint_left]
    intro v hv hAv
    exact (Finset.disjoint_left.mp hAB) hAv (hQ hv)
  have hBcap := rank_bound_of_reference E symm hB (hT.trans hA)
    hiT hTB hcrossT hmax
  have hAcap := rank_bound_of_reference E symm hA (hQ.trans hB)
    hiQ hQA hcrossQ hmax
  have hD : A ∪ Z ⊆ W := Finset.union_subset hA hZ
  have hdel := hcrit (A ∪ Z) hD (a - T.card) (by
    rw [hpart]
    exact hBcap)
  have hle : a - Q.card ≤ T.card + r := by omega
  have henvA := henv A hA (T.card + r)
    (fun J hJ hj => (hAcap J hJ hj).trans hle)
  have hcard : ((A ∪ Z).card : ℝ) ≤ (A.card : ℝ) + (Z.card : ℝ) := by
    have hnat : (A ∪ Z).card ≤ A.card + Z.card := by
      have h := Finset.card_union_add_card_inter A Z
      omega
    exact_mod_cast hnat
  linarith

end Erdos165.ReferenceSeparator

#print axioms Erdos165.ReferenceSeparator.rank_bound_of_reference
#print axioms Erdos165.ReferenceSeparator.reference_separator_profile
