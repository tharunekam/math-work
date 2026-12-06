import MathFleet.W114.LocalRule

/-! A one-level witness with a singleton pricing interval for TheBarLab's
canonical finite Erdős 1052 recurrence. Equal cutoff and horizon eliminate
all successor obligations. A composite endpoint eliminates all prime prices. -/

open Finset

namespace MathFleet.W406.SingletonWindow

open MathFleet.W114

theorem row {F : Family} {b c D e : ℕ} {X : Finset ℕ}
    (hb : 1 ≤ b) (he : 2 ≤ e) (composite : ¬ (b+1).Prime)
    (mersenne : ∀ k : Fin e, let q := 2^k.val-1
      q < b+1 ∨ ¬q.Prime ∨ q ∈ ({23,137,547} : Finset ℕ))
    (ratio : ((D : ℚ)/(3^(c+1)*(∏ f∈X,f) : ℕ))/2 ≤ 1)
    (budget : (1:ℚ)/(max 2097153 (b+1) : ℕ)+8/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*(2/(b:ℚ))+∑ _f∈X,(2/(b:ℚ))) <
      1-((D:ℚ)/(3^(c+1)*(∏ f∈X,f) : ℕ))/2-1/(2:ℚ)^100) : Row F b c D X := by
  refine Or.inr ⟨b+1,b+1,e,fun _ => 2/(b:ℚ),2/(b:ℚ),?_,?_⟩
  · refine ⟨he,by omega,ratio,?_,?_,mersenne,?_,?_,?_⟩
    · simp
    · intro f hf
      simp
    · intro j U hU
      dsimp only
      intro hj hlo hhi _ hp
      have lo : b+1 ≤ candidate 1 j U := by simpa only [min_self] using hlo
      have hi : candidate 1 j U ≤ b+1 := le_trans hhi (by omega)
      have eq := le_antisymm hi lo
      exact composite (eq ▸ hp)
    · intro k j U hU
      dsimp only
      intro hk hlo hhi hp _
      exact (composite ((le_antisymm hhi hlo) ▸ hp)).elim
    · have limit : min (b+1) (6*(b+1)-1) = b+1 := by omega
      simpa only [limit] using budget
  · intro k j U hU
    dsimp only
    intro hk hlo hhi
    omega

theorem derive {l b c D : ℕ} {X : Finset ℕ}
    (h : ∀ F : Family, Row F b c D X) : Derives (l+1) b c D X :=
  h (Derives l)

end MathFleet.W406.SingletonWindow
