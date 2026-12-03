import SmallFour
import EndpointRepresentation
import ThreeCoefficients

namespace MO121687.Full
open Finset MvPolynomial
open MO121687.ThreeCoefficients (P3 tower_three linear)
open MO121687.CoefficientKernel (tower)

private abbrev degree (n : ℕ) := 2*n-2

noncomputable abbrev certRight (n : ℕ) (w : Array ℕ) : P3 :=
  ∑ i ∈ range 5, ∑ j ∈ range 5, C (weight w i j:ℚ)*tower 3 ![degree n-i-j,j,i]



private noncomputable def flipGap : Fin 3 → P3 := ![X 2,X 1,X 0]

private theorem flip_positive (i : Fin 3) : Positive (flipGap i) := by
  fin_cases i <;> simp only [flipGap]
    <;> exact Positive.var _

private theorem flip_right (n : ℕ) (w : Array ℕ) :
    aeval flipGap (certRight n w) =
      weightedThree n w (X 0) (X 0+X 1) (X 0+X 1+X 2) := by
  simp only [certRight,weightedThree,map_sum,map_mul,aeval_C]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [tower_three]
  simp [flipGap,monThree,degree,mul_comm,mul_assoc,add_comm,add_assoc]

private theorem flip_linear (n : ℕ) (hn : 2≤n) :
    aeval flipGap (linear (n-2:ℕ) (n-1:ℕ) n) =
      (shape3 n (X (0:Fin 3)) (X 1) (X 2)).sum := by
  simp [flipGap,linear,shape3,List.sum_replicate,nsmul_eq_mul]
  have h2 : ((n-2:ℕ):P3)+2=n := by exact_mod_cast (show n-2+2=n by omega)
  have h1 : ((n-2:ℕ):P3)+1=(n-1:ℕ) := by exact_mod_cast (show n-2+1=n-1 by omega)
  linear_combination (X (0:Fin 3))*h2.symm + (X (1:Fin 3))*h1.symm

/-- Transfer the executable bound on the reversed three-variable gap order to
the normalized endpoint required by the polynomial iteration. -/
theorem endpoint_of_positive_three (n D : ℕ) (w : Array ℕ) (hn : 5≤n)
    (hr : checkRepresentation n D w=true) (hc : Positive (C (2^n*(D:ℚ))*(linear (n-2:ℕ) (n-1:ℕ) n)^(degree n) -
      C ((n:ℚ)^(degree n))*certRight n w)) :
    Endpoint n := by
  let xs := shape3 n (X (0:Fin 3)) (X 1) (X 2)
  let r := degree n
  let K : ℚ := 2^n*(D:ℚ)
  have HD : 0<D := (of_decide_eq_true hr).1
  have hK : 0<K := by dsimp [K]; positivity
  have hN : 0<(n:ℚ)^r := by positivity
  have H := hc.subst flipGap flip_positive
  let φ : P3 →ₐ[ℚ] P3 := aeval flipGap
  change Positive (φ (C K*(linear (n-2:ℕ) (n-1:ℕ) n)^r -
    C ((n:ℚ)^r)*certRight n w)) at H
  simp only [map_sub φ,map_mul φ,map_pow φ] at H
  dsimp only [φ] at H
  simp only [aeval_C] at H
  rw [flip_right, flip_linear n (by omega)] at H
  have hrep := mixture_three_of_check n D w (X (0:Fin 3)) (X 0+X 1) (X 0+X 1+X 2) hn hr
  push_cast at hrep
  change C K*mixture n xs=_ at hrep
  rw [←hrep] at H
  change Below (mixture n xs) ((C (1/(n:ℚ))*xs.sum)^r)
  intro m
  change Positive (C K*xs.sum^r-C ((n:ℚ)^r)*(C K*mixture n xs)) at H
  have h := H m
  simp only [coeff_sub,coeff_C_mul] at h
  rw [mul_pow,←map_pow,coeff_C_mul,one_div,inv_pow]
  change 0≤K*(xs.sum^r).coeff m - (n:ℚ)^r*(K*(mixture n xs).coeff m) at h
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hN).mpr
  apply le_of_mul_le_mul_left _ hK
  linarith only [h]

/-- The three-level four-label endpoint follows by closing the final gap. -/
theorem four_terminal_endpoint : Endpoint 4 := by
  let f : Fin 4 → P3 := ![X 0,X 1,X 2,0]
  have hf (i : Fin 4) : Positive (f i) := by
    fin_cases i <;> simp [f] <;> first | exact Positive.var _ | exact Positive.zero
  have H := four_endpoint.subst f hf
  have hxs : fourList.map (aeval f) = shape3 4 (X 0) (X 1) (X 2) := by
    simp [fourList,shape3,f,List.replicate_succ]
  rw [mixture_subst,hxs,map_pow,map_mul,aeval_C,map_list_sum,hxs] at H
  exact H

end MO121687.Full

#print axioms MO121687.Full.endpoint_of_positive_three
#print axioms MO121687.Full.four_terminal_endpoint
