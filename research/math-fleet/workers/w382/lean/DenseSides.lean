import ThreeParityCases
import CatalogueCNF

namespace Erdos142Interval90.Orientation
open FourTermInterval
open Erdos142Interval90.CatalogueCNF

/-- In any selector of at least forty points, both parity classes must lie below
the sharp 24-point fibers. Reflection applies the same fiber theorem to odd sites. -/
theorem sides_of_forty
    (extreme : ∀ v : Nat → Bool, Free v 90 → 24 ≤ count (part v 0) 0 45 → count v 0 90 ≤ 39)
    {s : Nat → Bool} (free : Free s 90) (large : 40 ≤ count s 0 90) :
    count (part s 0) 0 45 ≤ 23 ∧ count (part s 1) 0 45 ≤ 23 := by
  constructor
  · apply Nat.le_of_not_lt
    intro h
    have := extreme s free (by omega)
    omega
  · apply Nat.le_of_not_lt
    intro h
    have swap := reflected_even_count s 45
    change count (part (reflect 90 s) 0) 0 45 = count (part s 1) 0 45 at swap
    have upper := extreme (reflect 90 s) (free_reflect free) (by omega)
    have same := count_reflect s 90 0 90 (by omega)
    change count (reflect 90 s) 0 90 = count s 0 90 at same
    omega

/-- The full width-45 catalogue and its incompatibility table together rule out
a 46-point selection on 90 sites. Coverage is needed only at exactly 23 points. -/
theorem upper45_of_catalogue {words : List Nat}
    (extreme : ∀ v : Nat → Bool, Free v 90 → 24 ≤ count (part v 0) 0 45 → count v 0 90 ≤ 39)
    (cover : ∀ v : Nat → Bool, Free v 45 → count v 0 45 = 23 → ∃ m ∈ words, Contains v 45 m)
    (incompatible : ∀ {e o : Nat → Bool}, Mixed e o 45 → ∀ {m w : Nat}, m ∈ words → w ∈ words →
      Contains e 45 m → Contains o 45 w → False)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 45 := by
  apply Nat.le_of_not_lt
  intro high
  obtain ⟨ev,od⟩ := sides_of_forty extreme free (by omega)
  have sum := count_split s 0 45
  change count s 0 90 = count (part s 0) 0 45 + count (part s 1) 0 45 at sum
  obtain ⟨m,hm,he⟩ := cover _ (part_free (n:=45) (b:=0) free (by decide)) (by omega)
  obtain ⟨w,hw,ho⟩ := cover _ (part_free (n:=45) (b:=1) free (by decide)) (by omega)
  exact incompatible (mixed_of_free free) hm hw he ho

#print axioms sides_of_forty
#print axioms upper45_of_catalogue
end Erdos142Interval90.Orientation
