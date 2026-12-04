import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldReciprocalFactors
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem negative_gold_cubic_descent {K : Type*} [Field K] [CharP K 2]
    (S : K →+* K) (x : K) (h : (x+1)*S x=1 ∨ (S x+1)*x=1) :
    S (S (S x))=x := by
  rcases h with h|h
  · have h2:=congrArg S h
    simp only [map_mul,map_add,map_one] at h2
    have h3:=congrArg S h2
    simp only [map_mul,map_add,map_one] at h3
    exact moebius_three_edges h h2 h3
  · have h2:=congrArg S h
    simp only [map_mul,map_add,map_one] at h2
    have h3:=congrArg S h2
    simp only [map_mul,map_add,map_one] at h3
    exact (moebius_three_edges h3 h2 h).symm

end

end MathFleet.W23.A401119
