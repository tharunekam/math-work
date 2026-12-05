module
prelude
public import GlobalRank11
public import GlobalCubicValue
public import FrontierExtremizer

@[expose] public section
namespace Erdos41.GlobalRank11

theorem optimizer : FrontierMinimax.numerator 256 11=119 :=
  GlobalCubicValue.exact (by decide) sharp

/-- Every globally minimizing eleven-term sequence begins at zero and contains
238 at its eighth coordinate. -/
theorem first_and_eighth (f : Fin 11 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,256*f i≤119*(i.val+1)^3) :
    f ⟨0,by decide⟩=0 ∧ f ⟨7,by decide⟩=238 := by
  exact ⟨FrontierExtremizer.first_eq_zero _ _ _ (by decide) (by decide) sharp.1 f strict hb bounds,
    FrontierExtremizer.forced_coordinate _ _ _ (by decide) ⟨7,by decide⟩ 238
      (by decide) (by decide) sharp.1 f strict hb bounds⟩

end Erdos41.GlobalRank11
#print axioms Erdos41.GlobalRank11.optimizer
#print axioms Erdos41.GlobalRank11.first_and_eighth
