import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- Idempotents on the closed fibre of a complete domain lift by the
simple polynomial X²-X. The domain admits only the two trivial lifts. -/
theorem closed_idempotents_trivial {R:Type*} [CommRing R] [IsDomain R] (I:Ideal R)
    [IsAdicComplete I R] (e:R⧸I) (he:IsIdempotentElem e) : e=0 ∨ e=1 := by
  let q:=Ideal.Quotient.mk I
  obtain ⟨a,ha⟩:=Ideal.Quotient.mk_surjective e
  let P:R[X]:=X^2-X
  have sq:e^2=e:=by simpa only [pow_two] using he.eq
  have zero:P.eval a∈I:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [P,ha,sq]
  have unit:IsUnit (q (P.derivative.eval a)):=by
    have eq:q (P.derivative.eval a)=2*e-1:=by norm_num [P,q,ha,_root_.map_ofNat]
    rw [eq]
    exact isUnit_iff_dvd_one.mpr ⟨2*e-1,by linear_combination -(4:R⧸I)*sq⟩
  obtain ⟨b,hb,hba⟩:=HenselianRing.is_henselian (I:=I) P (by unfold P;monicity!) a zero unit
  have be:q b=e:=by
    have z:=Ideal.Quotient.eq_zero_iff_mem.mpr hba
    rwa [map_sub,ha,sub_eq_zero] at z
  have prod:b*(b-1)=0:=by
    have h:b^2-b=0:=by simpa [P,Polynomial.IsRoot.def] using hb
    linear_combination h
  rcases mul_eq_zero.mp prod with b0|b1
  · exact Or.inl (be.symm.trans (by rw [b0,map_zero]))
  · exact Or.inr (be.symm.trans (by rw [sub_eq_zero.mp b1,map_one]))

/-- An Artinian ring with no nontrivial idempotents has exactly one
maximal ideal. This uses the stock idempotent separating two primes. -/
theorem artinian_local_of_trivial_idempotents {A:Type*} [CommRing A] [Nontrivial A]
    [IsArtinianRing A] (trivial:∀e:A,IsIdempotentElem e→e=0 ∨ e=1) : IsLocalRing A := by
  obtain ⟨M,hM,_⟩:=Ideal.exists_le_maximal (⊥:Ideal A) bot_ne_top
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨M,hM,?_⟩
  intro N hN
  by_contra ne
  have:M.IsPrime:=hM.isPrime
  obtain ⟨e,em,idem,all⟩:=IsArtinianRing.exists_not_mem_forall_mem_of_ne M
  rcases trivial e idem with z|one
  · exact em (z ▸ M.zero_mem)
  · exact hN.ne_top (N.eq_top_iff_one.mpr (one ▸ all N hN.isPrime ne))

/-- A domain complete at an ideal with Artinian closed fibre is local.
No ramification uniqueness theorem is required. -/
theorem complete_domain_local {R:Type*} [CommRing R] [IsDomain R] (I:Ideal R)
    [IsAdicComplete I R] [IsArtinianRing (R⧸I)] : IsLocalRing R := by
  have hj:I≤Ideal.jacobson (⊥:Ideal R):=IsAdicComplete.le_jacobson_bot I
  have hn:I≠⊤:=by
    intro top
    exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp (top_le_iff.mp (top ▸ hj)))
  have:Nontrivial (R⧸I):=Ideal.Quotient.nontrivial_iff.mpr hn
  have:IsLocalRing (R⧸I):=artinian_local_of_trivial_idempotents (closed_idempotents_trivial I)
  let q:=Ideal.Quotient.mk I
  have:IsLocalHom q:=isLocalHom_of_le_jacobson_bot I hj
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (q x) with a|b
  · exact Or.inl ((isUnit_map_iff q x).mp a)
  · exact Or.inr ((isUnit_map_iff q (1-x)).mp (by simpa using b))

#print axioms closed_idempotents_trivial
#print axioms artinian_local_of_trivial_idempotents
#print axioms complete_domain_local
end
end BealCM.FiveFibre.Normalization
