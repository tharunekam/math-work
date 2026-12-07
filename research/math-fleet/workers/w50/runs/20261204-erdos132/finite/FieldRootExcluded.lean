import FieldMaximalCore
import FieldGramNormalized

namespace Erdos132.FieldTables
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldQuota (Root)
open OMA.S_erdos_132 (pairMultiplicity)

/-- Geometric and frequency data before selecting a four-colour word. All
lengths are the original Euclidean distances. -/
structure ElevenCoreContext (A : Finset Plane) (n : Nat) (x : Nat → Plane) (R : Nat → ℝ) : Prop where
  size : A.card=11
  inSet : physicalCore n x⊆A
  distinct : ∀ i<n,∀ j<n,i≠j → x i≠x j
  maximal : MaximalAvoiding A (physicalCore n x) (R 4)
  nonneg : ∀ k≤4,0≤R k
  positive : ∀ k<4,0<R k
  injective : Function.Injective (fun k : Fin 4 => R k.val)
  top : ∀ k<4,R k<R 4
  measured : ∀ u∈A,∀ v∈A,u≠v → ∃ k≤4,dist u v=R k
  rare : pairMultiplicity A (R 4)≤7
  popular : ∀ k<4,12≤pairMultiplicity A (R k)

theorem ElevenCoreContext.square_injective {A n x R} (c : ElevenCoreContext A n x R) :
    Function.Injective (fun k : Fin 4 => (R k.val)^2) := by
  intro i j h
  exact c.injective ((sq_eq_sq₀ (c.positive i.val i.isLt).le (c.positive j.val j.isLt).le).mp h)

theorem ElevenCoreContext.square_positive {A n x R} (c : ElevenCoreContext A n x R) :
    ∀ k : Fin 4, 0<(R k.val)^2 := fun k => pow_pos (c.positive k.val k.isLt) _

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
#print axioms Erdos132.FieldTables.ElevenCoreContext.square_injective
#print axioms Erdos132.FieldTables.ElevenCoreContext.square_positive
#print axioms Erdos132.FieldTables.ElevenCoreContext.exclude
