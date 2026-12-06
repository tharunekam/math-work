import W51SponsorSparseFast

/-! Distribute a finite population-bounded GE2 search over independently
checked blocks of seeds. The numerical tables only select the statements. -/
namespace W51.SponsorSparseChunks

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13 (wtH)

def children (budget m : Nat) (seeds : List Nat) : List Nat :=
  (seeds.flatMap (W51.SponsorSparseSearch.extend m)).filter (fun y =>
    W51.SponsorSparseFast.check (m+1) y && decide (wtH (2*(m+1)) y≤budget))

theorem append (budget m : Nat) (left right : List Nat) :
    children budget m (left++right)=children budget m left++children budget m right := by
  simp [children,List.flatMap_append,List.filter_append]

theorem glue {budget m : Nat} {a b c d : List Nat}
    (first : children budget m a=b) (second : children budget m c=d) :
    children budget m (a++c)=b++d := by rw [append,first,second]

theorem advance (budget m : Nat) {current next : List Nat}
    (at_depth : W51.SponsorSparseFast.frontier budget m=current)
    (step : children budget m current=next) :
    W51.SponsorSparseFast.frontier budget (m+1)=next := by
  change children budget m (W51.SponsorSparseFast.frontier budget m)=next
  rw [at_depth,step]

#print axioms append
#print axioms glue
#print axioms advance
end W51.SponsorSparseChunks
