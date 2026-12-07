import CubicInverseCore
import DifferenceLiftLaw

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators Pointwise ComplexConjugate
open Classical

noncomputable def twistedFiber {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p))
    (f:ZMod p→ZMod p) (u:AddChar (ZMod p) ℂ) (x:ZMod p) : ℂ :=
  if x∈S then u (f x) else 0

/-- The conditional row autocorrelation keeps *all* admissible origins
with their exact multiplicity. Only its phase changes under output modulation. -/
theorem all_output_modulations_preserve_origin_weights {p:ℕ} [Fact p.Prime]
    (S:Finset (ZMod p)) (f:ZMod p→ZMod p)
    (law:IsAddFreimanHom 6 (S:Set (ZMod p)) Set.univ f) :
    ∃ g:ZMod p→ZMod p, IsAddFreimanHom 3 ((S-S):Set (ZMod p)) Set.univ g ∧
      ∀ (u:AddChar (ZMod p) ℂ) (t:ZMod p),complexCorrelation (twistedFiber S f u) t=
        u (g t)*complexCorrelation (fun x=>(indicator S x:ℂ)) t := by
  classical
  obtain ⟨g,full,diff⟩:=freiman_difference_lift S f 3 (by decide) law
  refine ⟨g,full,?_⟩
  intro u t
  unfold complexCorrelation
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  by_cases hx:x∈S
  · by_cases xh:x+t∈S
    · have h:g t=f (x+t)-f x := by simpa using diff (x+t) xh x hx
      simp only [twistedFiber,indicator,if_pos hx,if_pos xh,Complex.ofReal_one,
        map_one,one_mul,mul_one,h,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
      ring
    · simp [twistedFiber,indicator,hx,xh]
  · simp [twistedFiber,indicator,hx]

theorem fiber_modulated_fourth_moment {p:ℕ} [Fact p.Prime]
    (S:Finset (ZMod p)) (f:ZMod p→ZMod p)
    (law:IsAddFreimanHom 6 (S:Set (ZMod p)) Set.univ f) (u:AddChar (ZMod p) ℂ) :
    (∑ ξ:AddChar (ZMod p) ℂ,Complex.normSq (fourierCoeff (twistedFiber S f u) ξ)^2)=
      ∑ ξ:AddChar (ZMod p) ℂ,(indicatorSpectrum S ξ)^2 := by
  obtain ⟨g,_,phase⟩:=all_output_modulations_preserve_origin_weights S f law
  rw [←correlation_fourth_moment]
  change _=∑ ξ:AddChar (ZMod p) ℂ,
    (Complex.normSq (fourierCoeff (fun x=>(indicator S x:ℂ)) ξ))^2
  rw [←correlation_fourth_moment]
  apply Finset.expect_congr rfl
  intro h _
  rw [phase,Complex.normSq_mul]
  have one:Complex.normSq (u (g h))=1 := by rw [Complex.normSq_eq_norm_sq,u.norm_apply];norm_num
  rw [one,one_mul]

end E138Regularity.Higher