import FieldMaximalCore
import FieldGramNormalized

namespace Erdos132.FieldTables
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldQuota (Root)
open OMA.S_erdos_132 (pairMultiplicity)

theorem ElevenCoreContext.exclude {A : Finset Plane} {m : Model} {x : Nat → Plane} {R : Nat → ℝ} {q : Root}
    (c : ElevenCoreContext A m.n x R)
    (reg : Registered m q) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (four : m.palette.length=4) (sizes : m.n=6 ∨ m.n=7 ∨ m.n=8 ∨ m.n=9)
    (norm : NormalizedCore m x (fun k => (R k.val)^2)) : False :=
  exclude_maximal_physical A m q reg indexed x R norm four c.size sizes c.inSet c.distinct
    c.maximal c.nonneg c.top c.measured c.rare c.popular

def RootExcluded (n word : Nat) : Prop :=
  ∀ (A : Finset Plane) (x : Nat → Plane) (R : Nat → ℝ), ElevenCoreContext A n x R →
    (∀ i j : Fin n,i<j → sqDist (x i.val) (x j.val)=
      (R (colour (k:=4) word i j).val)^2) → False

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.ElevenCoreContext.exclude
