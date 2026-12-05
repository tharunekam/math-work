module
prelude
public import GlobalRank9
public import GlobalCubicValue
public import FrontierExtremizer

@[expose] public section
namespace Erdos41.GlobalRank9

theorem optimizer : FrontierMinimax.numerator 729 9=278 :=
  GlobalCubicValue.exact (by decide) sharp

/-- Every globally minimizing nine-term sequence begins at zero and ends at
278. The remaining coordinates are constrained by the same sharp bound. -/
theorem endpoints (f : Fin 9 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,729*f i≤278*(i.val+1)^3) :
    f ⟨0,by decide⟩=0 ∧ f ⟨8,by decide⟩=278 := by
  exact ⟨FrontierExtremizer.first_eq_zero _ _ _ (by decide) (by decide) sharp.1 f strict hb bounds,
    FrontierExtremizer.forced_coordinate _ _ _ (by decide) ⟨8,by decide⟩ 278
      (by decide) (by decide) sharp.1 f strict hb bounds⟩

end Erdos41.GlobalRank9
#print axioms Erdos41.GlobalRank9.optimizer
#print axioms Erdos41.GlobalRank9.endpoints
