import CoreTwentyNineQuarticChart
import CoreTwentyNineQuarticFiberPhysical
import SaturatedPhysicalPalette
import PhysicalCatalogueTransport

namespace Erdos132.CoreTwentyNineQuarticBound

open Finset Erdos132.PlanarGram Erdos132.ReflectedPattern
open Erdos132.PhysicalCatalogueTransport
open scoped Classical

def pattern : Erdos132.PatternRestriction.Colouring 7 7 :=
  colour Erdos132.CoreTwentyNineQuarticChart.word

def firstSix : Fin 6 ↪ Fin 7 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by
    intro i j equal
    exact Fin.ext (congrArg Fin.val equal)

private theorem core_agrees : ∀ i j : Fin 6, i < j →
    pattern (firstSix i) (firstSix j) =
      Erdos132.CoreTwentyNineQuarticFiber.core i j := by decide +kernel

private theorem every_color : ∀ color : Fin 7, ∃ i j : Fin 7,
    i < j ∧ pattern i j = color := by decide +kernel

/-- The quartic seven-site word cannot occur in a board of nine or more
sites using at most seven distances. -/
theorem card_le (board : Finset Plane)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (actual : Contains board pattern) : board.card ≤ 8 := by
  obtain ⟨p, x, injective, distinct, inside, measured⟩ := actual
  obtain ⟨scale, t, positive, root, chart⟩ :=
    Erdos132.CoreTwentyNineQuarticChart.normalized p injective x distinct measured
  have converted (color : Fin 7) :
      x color = (scale / 4) * Erdos132.CoreTwentyNineQuarticFiber.palette t color := by
    rw [chart color]
    fin_cases color <;>
      dsimp [Erdos132.CoreTwentyNineQuarticChart.palette,
        Erdos132.CoreTwentyNineQuarticFiber.palette] <;> ring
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
        (scale / 4) * Erdos132.CoreTwentyNineQuarticFiber.palette t
          (Erdos132.CoreTwentyNineQuarticFiber.core i j) := by
    intro i j ordered
    have ordered' : firstSix i < firstSix j := ordered
    exact (measured _ _ ordered').trans
      ((congrArg x (core_agrees i j ordered)).trans (converted _))
  have outside : ∀ z ∈ board \ Finset.univ.image q, ∀ i : Fin 6, ∃ color : Fin 7,
      sqDist z (q i) =
        (scale / 4) * Erdos132.CoreTwentyNineQuarticFiber.palette t color := by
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
  exact Erdos132.CoreTwentyNineQuarticFiberPhysical.extension_bound q qInjective
    (scale / 4) t (div_ne_zero (ne_of_gt positive) (by norm_num))
    root qMeasured board qInside outside

theorem excludes_nine (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ¬ Contains board pattern := by
  intro actual
  have bound := card_le board few actual
  omega

end Erdos132.CoreTwentyNineQuarticBound

#print axioms Erdos132.CoreTwentyNineQuarticBound.card_le
#print axioms Erdos132.CoreTwentyNineQuarticBound.excludes_nine
