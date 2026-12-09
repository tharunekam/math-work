module
prelude
public import CompactObserverWalk
public import Init.Tactics
@[expose] public section
namespace Erdos132.CompactObservers

theorem divideBare (b : Board) (test : List Nat → Bool) (k : Nat)
    (all : ∀s∈b.stars,walk b test k [s] (b.base++rays s)=true) :
    walk b test (k+1) [] b.base=true := by
  apply List.all_eq_true.mpr
  intro s mem
  change walk b test k [s] (b.base++rays s++[])=true
  rw [List.append_nil]
  exact all s mem

end Erdos132.CompactObservers
#print axioms Erdos132.CompactObservers.divideBare
end
