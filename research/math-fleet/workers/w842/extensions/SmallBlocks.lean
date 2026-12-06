import IndexedRealized
import LayoutCompose
import MonoThreeFour
import AffineThreeFiveSix

namespace EricksonFamily.SmallBlocks
open Finset

/-- Colors used by edges with distinct endpoints in a finite set of anchors. -/
def palette {n k : Nat} (edge : Fin n → Fin n → Fin k) (S : Finset (Fin n)) : Finset (Fin k) :=
  ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2

theorem of_table {R : Nat → Nat → Prop} {n k : Nat} (color : Fin n → Fin n → Fin k)
    (symm : ∀ i j, color i j = color j i) (full : palette color univ = univ)
    (every : ∀ S, R S.card (palette color S).card) : Indexed.Realized R n k := by
  apply Indexed.of_fin
  refine ⟨{edge := fun i j => some (color i j), symm := fun i j => congrArg some (symm i j),
           colored := fun i j _ => ⟨color i j, rfl⟩, palette := palette color,
           mem := ?_, full := full, spec := every}⟩
  intro S z
  simp only [palette, mem_image, mem_filter, mem_product, Prod.exists, Option.some.injEq]
  aesop

def mono {n : Nat} (_ _ : Fin n) : Fin 1 := 0

/-- The first and second rows of the affine plane of order three. Color names
are vertical, horizontal, slope one, slope two. Diagonal entries are unused. -/
def planeTable : Array (Array (Fin 4)) := #[
  #[0,1,1,0,2,3], #[1,0,1,3,0,2], #[1,1,0,2,3,0],
  #[0,3,2,0,1,1], #[2,0,3,1,0,1], #[3,2,0,1,1,0]]

def affine {n : Nat} (i j : Fin n) : Fin 4 :=
  let row : Array (Fin 4) := getElem! planeTable i.val
  getElem! row j.val

end EricksonFamily.SmallBlocks
