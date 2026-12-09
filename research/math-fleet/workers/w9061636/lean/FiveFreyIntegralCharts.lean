import FreyClusterLifts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

open scoped BigOperators

namespace BealCM.FiveFibre

/-- The cyclotomic relation gives the entire fourth power of the uniformizer
dividing five, integrally, with its explicit coefficient. -/
theorem cyclotomic_five_uniformizer {R : Type*} [CommRing R] (z : R)
    (hz : z^4+z^3+z^2+z+1=0) :
    (5:R)=(z-1)^4*(1+z)*(1+z+z^2)*(1+z+z^2+z^3) := by
  linear_combination -(-4+3*z+z^3-2*z^5+z^6)*hz

private theorem geometric_diff {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (z-1)*(∑ j∈Finset.range n,z^j)=z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linear_combination ih

/-- For each actual Hensel lift r_j=βζʲ+5e_j, its integral normalized
difference from r_0 reduces to j β, in every characteristic-five residue
field of the splitting ring. -/
theorem matched_five_residues {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (red : R→+*k) (z b : R) (e : Fin 5→R) (hz : z^4+z^3+z^2+z+1=0) (hz₀ : red z=1) :
    let r : Fin 5→R := fun j => b*z^j.val+5*e j
    ∃ D : Fin 5→R, (∀ j, (z-1)*D j =r j-r 0) ∧
      (∀ j, red (D j)=red b*(j.val:k)) := by
  let w := (1+z)*(1+z+z^2)*(1+z+z^2+z^3)
  have h₅ : (5:R)=(z-1)^4*w := by simpa [w,mul_assoc] using cyclotomic_five_uniformizer z hz
  let D := fun j : Fin 5 => b*(∑ i∈Finset.range j.val,z^i)+(z-1)^3*w*(e j-e 0)
  refine ⟨D,?_,?_⟩
  · intro j
    dsimp [D]
    simp only [pow_zero,mul_one]
    linear_combination b*(geometric_diff z j.val) - (e j-e 0)*h₅
  · intro j
    simp [D,map_sum,hz₀,mul_comm]

/-- Pointing at one clustered root, both integral charts of the scaled
sextic follow by polynomial identities. The six-branch polynomial is
written as one separated root and five clustered roots. -/
theorem scaled_frey_chart {R : Type*} [CommRing R]
    (rₛ r₀ lambda γ μ : R) (r D : Fin 5→R)
    (hγ : (r₀-rₛ)*γ=lambda) (hμ : μ^2=lambda^5*(r₀-rₛ))
    (hD : ∀ j, lambda*D j=r j-r₀) (z : R) :
    (r₀+lambda*z-rₛ)*(Finset.univ.prod (fun j : Fin 5 => r₀ + lambda * z - r j))=
      μ^2*((1+γ*z)*(Finset.univ.prod (fun j : Fin 5 => z - D j))) := by
  have hr (j : Fin 5) : r₀+lambda*z-r j=lambda*(z-D j) := by linear_combination hD j
  have product : (Finset.univ.prod (fun j : Fin 5 => r₀ + lambda * z - r j)) =
      lambda ^ 5 * (Finset.univ.prod (fun j : Fin 5 => z - D j)) := by
    calc
      _ = Finset.univ.prod (fun j : Fin 5 => lambda * (z - D j)) :=
        Finset.prod_congr rfl (fun j _ => hr j)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [product, hμ]
  linear_combination -(lambda^5*z*(Finset.univ.prod (fun j : Fin 5 => z - D j)))*hγ

theorem scaled_infinity_chart {R : Type*} [CommRing R] (γ z t : R) (D : Fin 5→R) (ht : t*z=1) :
    (t+γ)*(Finset.univ.prod (fun j : Fin 5 => 1 - D j * t))=t^6*((1+γ*z)*(Finset.univ.prod (fun j : Fin 5 => z - D j))) := by
  have hf (j:Fin 5) : 1-D j*t=t*(z-D j) := by linear_combination -ht
  have product : (Finset.univ.prod (fun j : Fin 5 => 1 - D j * t)) = t ^ 5 * (Finset.univ.prod (fun j : Fin 5 => z - D j)) := by
    calc
      _ = Finset.univ.prod (fun j : Fin 5 => t * (z - D j)) :=
        Finset.prod_congr rfl (fun j _ => hf j)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [product]
  linear_combination -(t^5*γ*(Finset.univ.prod (fun j : Fin 5 => z - D j)))*ht

#print axioms cyclotomic_five_uniformizer
#print axioms matched_five_residues
#print axioms scaled_frey_chart
#print axioms scaled_infinity_chart
end BealCM.FiveFibre
