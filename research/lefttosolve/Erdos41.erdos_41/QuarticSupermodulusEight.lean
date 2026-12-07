module
prelude
public import SparseTripleHash
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.QuarticSupermodulusEight

def base : Nat := 40739
def row : List Nat := [1406,25056,42403,66941,270636,286837,310229,327318]

def aliases (M : Nat) : Nat :=
  (row.filter (fun x => row.any (fun y => decide (x ≠ y ∧ x%M=y%M)))).length

theorem ordinary : PrefixTransplant.B3 (fun x => x∈row) :=
  SparseTripleHash.b3_of_pass row (fun s => s%745) (by decide +kernel)

theorem width : 327318-1406=8*base := by decide +kernel

theorem all_levels : ∀ d : Fin 8,
    aliases ((d.val+1)*base)=2*((8/(d.val+1)+1)/2) := by decide +kernel

end Erdos41.QuarticSupermodulusEight
#print axioms Erdos41.QuarticSupermodulusEight.ordinary
#print axioms Erdos41.QuarticSupermodulusEight.width
#print axioms Erdos41.QuarticSupermodulusEight.all_levels
