import FieldCoreContext
import ReflectedGramSoundness

namespace Erdos132.CappedEleven
open Finset Erdos132.FieldTables
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open OMA.S_erdos_132 (pairMultiplicity)

structure Context (A : Finset Plane) (n : Nat) (x : Nat → Plane) (R : Nat → ℝ) : Prop where
  size : A.card=11
  inSet : physicalCore n x⊆A
  distinct : ∀ i<n,∀ j<n,i≠j → x i≠x j
  maximal : MaximalAvoiding A (physicalCore n x) (R 4)
  nonneg : ∀ k≤4,0≤R k
  positive : ∀ k<4,0<R k
  injective : Function.Injective (fun k : Fin 4 => R k.val)
  top : ∀ k<4,R k<R 4
  measured : ∀ u∈A,∀ v∈A,u≠v → ∃ k≤4,dist u v=R k
  capped : ∀d,pairMultiplicity A d≤13

theorem Context.square_injective {A n x R} (c : Context A n x R) :
    Function.Injective (fun k : Fin 4 => (R k.val)^2) := by
  intro i j h
  exact c.injective ((sq_eq_sq₀ (c.positive i.val i.isLt).le (c.positive j.val j.isLt).le).mp h)

theorem Context.square_positive {A n x R} (c : Context A n x R) :
    ∀ k : Fin 4, 0<(R k.val)^2 := fun k => pow_pos (c.positive k.val k.isLt) _

theorem core_card {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : Context A n x R) : (physicalCore n x).card=n := by
  classical
  unfold physicalCore
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi k hk eq
  by_contra ne
  exact c.distinct i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk) ne eq

def RootExcluded (n w : Nat) : Prop :=
  ∀ (A : Finset Plane) (x : Nat → Plane) (R : Nat → ℝ), Context A n x R →
    (∀i j : Fin n,i<j → sqDist (x i.val) (x j.val)=(R (colour (k:=4) w i j).val)^2) → False

end Erdos132.CappedEleven
#print axioms Erdos132.CappedEleven.Context.square_injective
#print axioms Erdos132.CappedEleven.Context.square_positive
#print axioms Erdos132.CappedEleven.core_card
