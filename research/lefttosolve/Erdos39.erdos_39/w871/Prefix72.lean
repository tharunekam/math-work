prelude
import CyclicPoints

namespace Erdos39.Prefix72

noncomputable def points (j : Nat) : List Nat := if j<42 then EarlyPrefix.points j else CyclicPoints.points j

theorem row_spec {j : Nat} (hj : j<72) : (points j).Nodup ∧ (points j).length=Arc123Arithmetic.quota j ∧
    ∀ x∈points j, 2^j≤x ∧ x<2^(j+1) ∧ x≤2^j+322000000000000 := by
  by_cases he : j<42
  · rw [points,if_pos he]
    obtain ⟨nd,sz,loc⟩ := EarlyPrefix.row_spec he
    refine ⟨nd,sz,?_⟩
    intro x hx
    have hh := loc x hx
    omega
  · rw [points,if_neg he]
    exact CyclicPoints.row_spec (by omega) hj

theorem diameter {j a b : Nat} (hj : j<72) (ha : a∈points j) (hb : b∈points j) :
    b-a≤322000000000000 := by
  have h₁ := ((row_spec hj).2.2 a ha).1
  have h₂ := ((row_spec hj).2.2 b hb).2.2
  omega

theorem gap_unique {j k a b c d : Nat} (hj : j<72) (hk : k<72)
    (ha : a∈points j) (hb : b∈points j) (hc : c∈points k) (hd : d∈points k)
    (hab : a<b) (hcd : c<d) (he : b-a=d-c) : j=k ∧ a=c ∧ b=d := by
  by_cases sj : j<42 <;> by_cases sk : k<42 <;>
    simp only [points,sj,sk,if_pos,if_false] at ha hb hc hd
  · exact EarlyPrefix.gap_unique sj sk ha hb hc hd hab hcd he
  · have h₁ := EarlyPrefix.gap_mem sj ha hb hab
    have h₂ := CyclicPoints.gap_not_forbidden (by omega) hk hc hd hcd
    exact False.elim (h₂ (he ▸ h₁))
  · have h₁ := EarlyPrefix.gap_mem sk hc hd hcd
    have h₂ := CyclicPoints.gap_not_forbidden (by omega) hj ha hb hab
    exact False.elim (h₂ (he.symm ▸ h₁))
  · exact CyclicPoints.gap_unique (by omega) hj (by omega) hk ha hb hc hd hab hcd he

end Erdos39.Prefix72
