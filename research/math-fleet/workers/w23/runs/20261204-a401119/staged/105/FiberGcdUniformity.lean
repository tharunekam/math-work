import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberGcdScaling
import FleetResearch.W23.A401119.FiberGcdPolynomial
import FleetResearch.W23.A401119.FiberGcdCount
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem finite_field_exact_root_count {K : Type*} [Field K] [Fintype K] (B : K[X]) :
    Set.ncard {x : K | B.eval x=0} =
      (EuclideanDomain.gcd (X^(Fintype.card K)-X) B).natDegree := by
  classical
  let A : K[X]:=X^(Fintype.card K)-X
  let G:=EuclideanDomain.gcd A B
  have ha : A≠0:=FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hdiv : G ∣ A:=EuclideanDomain.gcd_dvd_left A B
  have hg : G≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hdiv))
  have hs : A.Splits:=by
    change (X^(Fintype.card K)-X : K[X]).Splits
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,←Finset.card_def,
      Finset.card_univ,FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  have hle:=Polynomial.roots.le_of_dvd ha hdiv
  change G.roots ≤ (X^(Fintype.card K)-X : K[X]).roots at hle
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  let S : Finset K:=⟨G.roots,Multiset.nodup_of_le hle Finset.univ.nodup⟩
  have eqs : {x : K | B.eval x=0}=(S:Set K) := by
    ext x
    change B.eval x=0 ↔ x∈G.roots
    rw [mem_roots hg]
    change B.eval x=0 ↔ G.eval x=0
    have ea : A.eval x=0:=by simp [A,FiniteField.pow_card]
    constructor
    · intro e
      dsimp [G]
      rw [EuclideanDomain.gcd_eq_gcd_ab,eval_add,eval_mul,eval_mul,ea,e,zero_mul,zero_mul,zero_add]
    · intro e
      obtain ⟨u,hu⟩:=EuclideanDomain.gcd_dvd_right A B
      change B=G*u at hu
      rw [hu,eval_mul,e,zero_mul]
  rw [eqs,Set.ncard_coe_finset]
  change G.roots.card=G.natDegree
  exact splits_iff_card_roots.mp (hs.of_dvd ha hdiv)

theorem fiber_gcd_degree_exact {n : ℕ} (hn : n≠0) (d : ℕ) (b : GaloisField 2 n) :
    (differenceFiber d 1 b).ncard=fiberGcdDegree n d b := by
  let K:=GaloisField 2 n
  let _ : Fintype K:=Fintype.ofFinite K
  let B : K[X]:=(X+1)^d+X^d-C b
  have hc : Fintype.card K=2^n := by
    simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
  have he : differenceFiber d 1 b={x : K | B.eval x=0} := by
    ext x
    change (x+1)^d+x^d=b ↔ B.eval x=0
    simp [B]
  rw [he,finite_field_exact_root_count,hc]
  rfl

theorem uniformity_eq_sup_fiber_gcd_degrees {n : ℕ} (hn : n≠0) (d : ℕ) :
    diffUnif n d=sSup (Set.range (fiberGcdDegree n d)) := by
  rw [diffUnif_eq_normalized]
  apply congrArg sSup
  ext u
  change (∃ b : GaloisField 2 n, u=(differenceFiber d 1 b).ncard) ↔ ∃ b, fiberGcdDegree n d b=u
  constructor
  · rintro ⟨b,e⟩
    exact ⟨b,(e.trans (fiber_gcd_degree_exact hn d b)).symm⟩
  · rintro ⟨b,e⟩
    exact ⟨b,e.symm.trans (fiber_gcd_degree_exact hn d b).symm⟩

end

end MathFleet.W23.A401119
