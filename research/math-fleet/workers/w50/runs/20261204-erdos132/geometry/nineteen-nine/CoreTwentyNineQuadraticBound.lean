import CoreTwentyNineQuadraticChart
import CoreTwentyNineQuadraticFiberPhysical
import SaturatedPhysicalPalette
import PhysicalCatalogueTransport

namespace Erdos132.CoreTwentyNineQuadraticBound

open Finset Erdos132.PlanarGram Erdos132.ReflectedPattern
open Erdos132.PhysicalCatalogueTransport
open scoped Classical

def pattern : Erdos132.PatternRestriction.Colouring 7 7 :=
  colour Erdos132.CoreTwentyNineQuadraticChart.word

def firstSix : Fin 6 ↪ Fin 7 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by
    intro i j equal
    exact Fin.ext (congrArg Fin.val equal)

private theorem core_agrees : ∀ i j : Fin 6, i < j →
    pattern (firstSix i) (firstSix j) =
      Erdos132.CoreTwentyNineQuadraticFiber.core i j := by decide +kernel

private theorem every_color : ∀ color : Fin 7, ∃ i j : Fin 7,
    i < j ∧ pattern i j = color := by decide +kernel

/-- The quadratic seven-site word cannot occur in a board of nine or more
sites using at most seven distances. -/
theorem card_le (board : Finset Plane)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (actual : Contains board pattern) : board.card ≤ 8 := by
  obtain ⟨p, x, injective, distinct, inside, measured⟩ := actual
  obtain ⟨scale, t, positive, root, chart⟩ :=
    Erdos132.CoreTwentyNineQuadraticChart.normalized p injective x distinct measured
  have converted (color : Fin 7) :
      x color = (scale / 3) * Erdos132.CoreTwentyNineQuadraticFiber.palette t color := by
    rw [chart color]
    fin_cases color <;>
      dsimp [Erdos132.CoreTwentyNineQuadraticChart.palette,
        Erdos132.CoreTwentyNineQuadraticFiber.palette] <;> ring
  have realized : ∀ color : Fin 7, ∃ a ∈ board, ∃ b ∈ board,
      a ≠ b ∧ sqDist a b = x color := by
    intro color
    obtain ⟨i, j, ordered, label⟩ := every_color color
    refine ⟨p i, inside i, p j, inside j, injective.ne ordered.ne, ?_⟩
    rw [measured i j ordered, label]
  let q : Fin 6 → Plane := fun i => p (firstSix i)
  have qInjective : Function.Injective q := injective.comp firstSix.injective
  have qInside : Finset.univ.image q ⊆ board := by
    intro z present
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp present
    exact inside (firstSix i)
  have qMeasured : ∀ i j : Fin 6, i < j →
      sqDist (q i) (q j) =
        (scale / 3) * Erdos132.CoreTwentyNineQuadraticFiber.palette t
          (Erdos132.CoreTwentyNineQuadraticFiber.core i j) := by
    intro i j ordered
    have ordered' : firstSix i < firstSix j := ordered
    exact (measured _ _ ordered').trans
      ((congrArg x (core_agrees i j ordered)).trans (converted _))
  have outside : ∀ z ∈ board \ Finset.univ.image q, ∀ i : Fin 6, ∃ color : Fin 7,
      sqDist z (q i) =
        (scale / 3) * Erdos132.CoreTwentyNineQuadraticFiber.palette t color := by
    intro z present i
    have hz := Finset.mem_sdiff.mp present
    have different : z ≠ q i := by
      intro equal
      apply hz.2
      rw [equal]
      exact Finset.mem_image_of_mem q (Finset.mem_univ i)
    obtain ⟨color, edge⟩ :=
      Erdos132.SaturatedPhysicalPalette.sqDist_mem board x distinct few realized
        z (q i) hz.1 (inside (firstSix i)) different
    exact ⟨color, edge.trans (converted color)⟩
  exact Erdos132.CoreTwentyNineQuadraticFiberPhysical.extension_bound q qInjective
    (scale / 3) t (div_ne_zero (ne_of_gt positive) (by norm_num))
    root qMeasured board qInside outside

theorem excludes_nine (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ¬ Contains board pattern := by
  intro actual
  have bound := card_le board few actual
  omega

end Erdos132.CoreTwentyNineQuadraticBound

#print axioms Erdos132.CoreTwentyNineQuadraticBound.card_le
#print axioms Erdos132.CoreTwentyNineQuadraticBound.excludes_nine
