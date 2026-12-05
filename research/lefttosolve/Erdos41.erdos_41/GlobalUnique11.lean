module
prelude
public import GlobalRank11Value
public import GlobalAnchored11

@[expose] public section
namespace Erdos41.GlobalRank11

/-- The indexed minimizer is unique without prescribing any coordinates. -/
theorem unique (f : Fin 11 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,256*f i≤119*(i.val+1)^3) :
    List.ofFn f=row := by
  obtain ⟨start,eighth⟩ := first_and_eighth f strict hb bounds
  exact GlobalAnchored11.specified f start eighth strict hb bounds

end Erdos41.GlobalRank11
#print axioms Erdos41.GlobalRank11.unique
