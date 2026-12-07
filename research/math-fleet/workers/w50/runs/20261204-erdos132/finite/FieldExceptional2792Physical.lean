import FieldExceptional2792
import ReflectedGramSoundness
namespace Erdos132.FieldTables.Exceptional
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour excludes)
theorem obstruction2792 (p : Fin 6 → Plane) (x : Fin 4 → ℝ) (injective : Function.Injective x)
    (nonzero : ∀ c,x c≠0) (pattern : ∀ i j : Fin 6,i<j → sqDist (p i) (p j)=x (colour 10036416684104 i j)) :
    False := excludes (by decide) reduction2792 reduction2792_checked p x injective nonzero pattern
end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.obstruction2792
