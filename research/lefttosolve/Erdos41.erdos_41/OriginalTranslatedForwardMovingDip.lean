module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import TranslatedForwardMovingDip

@[expose] public section
namespace Erdos41.OriginalTranslatedForwardMovingDip
open FullForwardGapCount ForwardAnchorBands ForwardRayScalars

theorem shifted (A : Set Nat) (B : NtupleCondition A 3) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (q M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)+1)*s)^3 ∧
      M^3*a*(cumulative A (q+a+s^3)-cumulative A (q+a))^3<(s^3)^3 :=
  Erdos41.TranslatedForwardMovingDip.shifted A B p n floor q M s large sp

theorem family (A : Set Nat) (B : NtupleCondition A 3) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (Q : Finset Nat) (M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)*Q.card+1)*s)^3 ∧
      M^3*a*(∑ q ∈ Q,(cumulative A (q+a+s^3)-cumulative A (q+a)))^3<(s^3)^3 :=
  Erdos41.TranslatedForwardMovingDip.family A B p n floor Q M s large sp

theorem mixture (A : Set Nat) (B : NtupleCondition A 3) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (Q : Finset Nat) (weight : Nat → Nat) (weightPos : 0<∑ q ∈ Q,weight q) (M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)+1)*s)^3 ∧
      M^3*a*(∑ q ∈ Q,weight q*(cumulative A (q+a+s^3)-cumulative A (q+a)))^3<((∑ q ∈ Q,weight q)*s^3)^3 :=
  Erdos41.TranslatedForwardMovingDip.mixture A B p n floor Q weight weightPos M s large sp

theorem alternative (A : Set Nat) (B : NtupleCondition A 3) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
      ∀ M : Nat, ∃ L n : Nat, ∀ s : Nat,n≤s → 0<s →
        ∀ (Q : Finset Nat) (weight : Nat → Nat),0<∑ q ∈ Q,weight q →
          ∃ a∈A,s^3<a ∧ a≤L*s^3 ∧
            M^3*a*(∑ q ∈ Q,weight q*(cumulative A (q+a+s^3)-cumulative A (q+a)))^3<
              ((∑ q ∈ Q,weight q)*s^3)^3 :=
  Erdos41.TranslatedForwardMovingDip.alternative A B

end Erdos41.OriginalTranslatedForwardMovingDip
#print axioms Erdos41.OriginalTranslatedForwardMovingDip.shifted
#print axioms Erdos41.OriginalTranslatedForwardMovingDip.family
#print axioms Erdos41.OriginalTranslatedForwardMovingDip.mixture
#print axioms Erdos41.OriginalTranslatedForwardMovingDip.alternative
