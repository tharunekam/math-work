import CappedObserverInputs
import CappedAxisMasks
import ObserverChordCriterion

namespace Erdos132.CappedStar
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CappedEleven (Context)
open Erdos132.ReflectedPattern (colour)
open Erdos132.ObserverChordCriterion (mixed)

def sparseShape : Kind → Erdos132.CappedSparseRows.Shape
  | .hex => .hex
  | .hept => .hept

private theorem same_modulus (c : Kind) :
    Erdos132.CappedSparseRows.modulus (sparseShape c) = modulus c := by cases c <;> rfl

private theorem same_edge (c : Kind) : ∀ i j : Fin 7,
    Erdos132.CappedSparseRows.edge (sparseShape c) i.val j.val = (base c i.val j.val).val := by
  cases c <;> decide +kernel

/-- The common square scale cancels from the mixed Gram identity. -/
private theorem common_scale (il jk ik jl ij kl s : ℝ) (hs : s ≠ 0) :
    (il/s+jk/s-(ik/s+jl/s))*(il/s+jk/s-(ik/s+jl/s)) = 4*(ij/s*(kl/s)) ↔
      (il+jk-ik-jl)^2 = 4*ij*kl := by
  have left : (il/s+jk/s-(ik/s+jl/s))*(il/s+jk/s-(ik/s+jl/s)) =
      (il+jk-ik-jl)^2/s^2 := by field_simp [hs] <;> ring
  have right : 4*(ij/s*(kl/s)) = (4*ij*kl)/s^2 := by field_simp [hs] <;> ring
  rw [left,right]
  constructor
  · intro h
    exact (div_left_inj' (pow_ne_zero 2 hs)).mp h
  · intro h
    rw [h]

/-- A coefficient comparison is equivalent to the exact physical
mixed Gram identity of the corresponding two planar chords. The entries
belong to a characteristic-zero number field with the specified real root. -/
theorem parallel_iff_measured (c : Kind) {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) (model c) i j).val)^2)
    (i j k l : Fin 7) :
    Erdos132.CappedAxisMasks.parallel (sparseShape c) i.val j.val k.val l.val ↔
      (mixed (x (reorder c i).val) (x (reorder c j).val)
        (x (reorder c k).val) (x (reorder c l).val))^2 =
      4 * sqDist (x (reorder c i).val) (x (reorder c j).val) *
          sqDist (x (reorder c k).val) (x (reorder c l).val) := by
  let B (a b : Fin 7) := base c a.val b.val
  let d := minus (plus (B i l) (B j k)) (plus (B i k) (B j l))
  let L := times d d
  let U := scaled 4 (times (B i j) (B k l))
  have chart : Erdos132.CappedAxisMasks.parallel (sparseShape c) i.val j.val k.val l.val ↔ L = U := by
    unfold Erdos132.CappedAxisMasks.parallel
    simp only [same_modulus, same_edge]
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  let t := rootParameter c R
  have root : equation (modulus c) t = 0 := (old_scale c ctx table).1
  have faithful : L = U ↔ ev t L = ev t U := by
    constructor
    · intro h; rw [h]
    · intro h
      exact Subtype.ext (eval_injective root (irreducible c) L.property U.property h)
  rw [chart,faithful]
  simp only [L,U,d,B,ev_times root,ev_scaled,ev_minus,ev_plus,t,old_pairs c ctx table,
    Int.cast_ofNat, mixed]
  exact common_scale _ _ _ _ _ _ _ (ctx.square_positive 0).ne'

end Erdos132.CappedStar

#print axioms Erdos132.CappedStar.parallel_iff_measured
