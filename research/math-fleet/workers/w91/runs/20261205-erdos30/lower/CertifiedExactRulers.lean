import FormalConjecturesForMathlib.Combinatorics.Basic

/-! Two translated trace-one Bose rulers, from the archived prime rows
(p,t,n)=(11,4,2) and (13,11,7). Membership, cardinality and Sidonicity of
the explicit integer witnesses are checked independently of their derivation. -/

namespace W91.CertifiedExactRulers

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def rulerEleven : Finset ℕ := {1,4,11,12,17,26,44,46,63,67,93}
def rulerThirteen : Finset ℕ := {1,5,7,10,32,45,53,68,69,79,86,98,118}

theorem rulerEleven_spec :
    rulerEleven.card = 11 ∧ rulerEleven ⊆ Finset.Icc 1 93 ∧
      IsSidon (rulerEleven : Set ℕ) := by decide

theorem rulerThirteen_spec :
    rulerThirteen.card = 13 ∧ rulerThirteen ⊆ Finset.Icc 1 118 ∧
      IsSidon (rulerThirteen : Set ℕ) := by decide

private theorem interval_bound (A : Finset ℕ) (k N : ℕ)
    (h : A.card = k ∧ A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ)) :
    k ≤ (Finset.Icc 1 N : Finset ℕ).maxSidonSubsetCard := by
  rw [← h.1]
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.2.1,h.2.2⟩)

theorem eleven_le_h_ninety_three :
    11 ≤ (Finset.Icc 1 93 : Finset ℕ).maxSidonSubsetCard :=
  interval_bound rulerEleven 11 93 rulerEleven_spec

theorem thirteen_le_h_one_hundred_eighteen :
    13 ≤ (Finset.Icc 1 118 : Finset ℕ).maxSidonSubsetCard :=
  interval_bound rulerThirteen 13 118 rulerThirteen_spec

end W91.CertifiedExactRulers
