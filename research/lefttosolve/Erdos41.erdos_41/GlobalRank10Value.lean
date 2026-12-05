module
prelude
public import GlobalRank10
public import GlobalCubicValue
public import FrontierExtremizer

@[expose] public section
namespace Erdos41.GlobalRank10

theorem optimizer : FrontierMinimax.numerator 512 10=215 :=
  GlobalCubicValue.exact (by decide) sharp

/-- Every globally minimizing ten-term sequence begins at zero and contains
215 at its eighth coordinate. -/
theorem first_and_eighth (f : Fin 10 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,512*f i≤215*(i.val+1)^3) :
    f ⟨0,by decide⟩=0 ∧ f ⟨7,by decide⟩=215 := by
  exact ⟨FrontierExtremizer.first_eq_zero _ _ _ (by decide) (by decide) sharp.1 f strict hb bounds,
    FrontierExtremizer.forced_coordinate _ _ _ (by decide) ⟨7,by decide⟩ 215
      (by decide) (by decide) sharp.1 f strict hb bounds⟩

end Erdos41.GlobalRank10
#print axioms Erdos41.GlobalRank10.optimizer
#print axioms Erdos41.GlobalRank10.first_and_eighth
