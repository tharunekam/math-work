import AnchorObstructions
import ReflectedSubwordSoundness

namespace Erdos132.AnchorObstructions

open Erdos132.ReflectedPattern (colour)
open Erdos132.PlanarGram (Plane sqDist)

theorem physical_exclusion {bank : List Obstruction} (ok : bank.all Obstruction.valid=true)
    (b : Obstruction) (hb : b∈bank) (a : Inclusion) (ha : a∈b.inclusions)
    [NeZero a.n] [NeZero b.m] [NeZero b.k] (arity : b.k≤8)
    (p : Fin a.n → Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ c, x c≠0)
    (seen : ∀ i j, i<j → sqDist (p i) (p j)=x (colour (k:=5) a.outer i j)) : False := by
  have valid := List.all_eq_true.mp ok b hb
  exact Erdos132.PackedSubword.excludes_superword arity b.cert (checked_of_valid b valid)
    a.outer a.sites a.colors (accepts_of_valid b valid a ha) p x inj positive seen

end Erdos132.AnchorObstructions
#print axioms Erdos132.AnchorObstructions.physical_exclusion
