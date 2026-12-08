module

public import SegmentSieveCore
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover

def divisorPage (page : Nat) : List Nat :=
  ((List.range 128).map (fun i => 128*page+i)).filter keepDivisor

def pagesTest (flags origin width qs : Nat) : Bool :=
  (List.range ((qs+127)/128)).all fun page => (divisorPage page).all (testPrime flags origin width)

theorem pages_sound {flags origin width qs : Nat} (h : pagesTest flags origin width qs = true) :
    (divisorsBelow qs).all (testPrime flags origin width) = true := by
  apply List.all_eq_true.mpr
  intro q mem
  obtain ⟨lt,keep⟩ := List.mem_filter.mp mem
  have hq := List.mem_range.mp lt
  have page : q / 128 ∈ List.range ((qs+127)/128) := List.mem_range.mpr (by omega)
  have included : q ∈ divisorPage (q / 128) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨q%128, List.mem_range.mpr (by omega), by omega⟩, keep⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ page) _ included

#print axioms pages_sound
end A154258.SegmentedPrimeCover
