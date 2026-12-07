import FieldExceptionalMeasured
import FieldExceptionalRadii
import FieldExceptionalRechart
import ReflectedGramSoundness

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (Certificate checked excludes colour)
open Erdos132.FieldTables
open Erdos132.FieldTables.Exceptional

def EmbeddingOf {d : Diagram} {s : Leaf} (fits : Fits d s) : Fin s.n ↪ Fin d.size :=
  ⟨fun i => ⟨s.site i.val,fits.1 i⟩,fun a b e => fits.2.1 a b (congrArg Fin.val e)⟩

/-- A signed Gram leaf checked on a small subset rules out the entire
physical root-star diagram. The positive palette is the original one on A. -/
theorem gram_forbids {A n x R} (ctx : ElevenCoreContext A n x R)
    {d : Diagram} (f : Fin d.size ↪ Plane) (actual : Actual d f R)
    {s : Leaf} [NeZero s.n] [NeZero s.k] (fits : Fits d s)
    (cert : Certificate) (word : cert.word=s.word) (hk : s.k≤8)
    (valid : checked s.n s.k cert=true) : False := by
  let j := EmbeddingOf fits
  let q : Fin s.k → Fin 5 := fun a => ⟨s.colour a.val,fits.2.2.1 a⟩
  have qi : Function.Injective q := fun a b h => fits.2.2.2.1 a b (congrArg Fin.val h)
  apply excludes hk cert valid (fun i => f (j i)) (fun a => (R (q a).val)^2)
    ((five_injective ctx).comp qi) (fun a => (pow_pos (radius_positive ctx (q a)) 2).ne')
  intro a b ab
  rw [actual _ _ (fun h => ab.ne (j.injective h))]
  apply congrArg (fun t => (R t)^2)
  rw [word]
  exact fits.2.2.2.2 a b ab

/-- A concrete retained leaf of maximum cardinality transfers to its already
excluded main root, with its actual permutation of shorter lengths. -/
theorem main_forbids {A n₀ x R} (ctx : ElevenCoreContext A n₀ x R)
    {d : Diagram} (f : Fin d.size ↪ Plane) (inA : ∀ i,f i∈A) (actual : Actual d f R)
    {n word sites cols : Nat} (fits : Fits d ⟨n,4,word,sites,cols⟩)
    (small : ∀ i : Fin 4,digit 3 cols i.val<4)
    (cap : ∀ C⊆A,avoids C (R 4) → C.card≤n) (bad : RootExcluded n word) : False := by
  let s : Leaf := ⟨n,4,word,sites,cols⟩
  let j := EmbeddingOf fits
  let q : Fin 4 → Fin 4 := fun a => ⟨s.colour a.val,small a⟩
  have qi : Function.Injective q := fun a b h => fits.2.2.2.1 a b (congrArg Fin.val h)
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective q ⟨qi,Finite.surjective_of_injective qi⟩
  apply excluded_replacement ctx cap (j.trans f) π (fun i => inA (j i)) ?_ bad
  intro a b ab
  change sqDist (f (j a)) (f (j b))=(R (π (colour (k:=4) word a b)).val)^2
  rw [actual _ _ (fun h => ab.ne (j.injective h))]
  exact congrArg (fun t => (R t)^2) (fits.2.2.2.2 a b ab)

end Erdos132.FieldTables.Exceptional.Leaves
#print axioms Erdos132.FieldTables.Exceptional.Leaves.five_injective
#print axioms Erdos132.FieldTables.Exceptional.Leaves.gram_forbids
#print axioms Erdos132.FieldTables.Exceptional.Leaves.main_forbids
