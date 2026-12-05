import OMAStatements.S_mo_364725
import ScaledCramerCertificate

/-! Signed fifth-index witnesses from all five exceptional labeled families
of the nine-vertex middle boundary census. -/
namespace W112.FivePhysicalFamilies

open OMA.S_mo_364725 W112.ScaledCramerCertificate

set_option maxRecDepth 250000
set_option maxHeartbeats 12000000

abbrev Pattern := Fin 5
abbrev Index := Fin 11
abbrev Square := Matrix Index Index ℤ

def rows : Pattern → Index → Finset (Fin 9) :=
  ![![{2, 3, 4, 6}, {1, 3, 5, 6}, {2, 3, 5, 6}, {1, 2, 5, 7}, {0, 4, 5, 7}, {2, 4, 5, 7}, {1, 3, 6, 7}, {0, 4, 6, 7}, {3, 4, 6, 7}, {0, 5, 6, 7}, {1, 5, 6, 7}],
    ![{0, 3, 4, 7}, {1, 3, 5, 7}, {2, 4, 5, 7}, {3, 4, 5, 7}, {1, 2, 6, 7}, {0, 3, 6, 7}, {1, 3, 6, 7}, {0, 4, 6, 7}, {2, 4, 6, 7}, {1, 5, 6, 7}, {2, 5, 6, 7}],
    ![{1, 3, 4, 7}, {2, 3, 5, 7}, {0, 4, 5, 7}, {3, 4, 5, 7}, {1, 2, 6, 7}, {1, 3, 6, 7}, {2, 3, 6, 7}, {0, 4, 6, 7}, {2, 4, 6, 7}, {0, 5, 6, 7}, {1, 5, 6, 7}],
    ![{0, 4, 5, 7}, {0, 4, 6, 7}, {3, 4, 6, 7}, {1, 3, 6, 8}, {1, 5, 6, 8}, {2, 5, 6, 8}, {3, 4, 7, 8}, {2, 5, 7, 8}, {4, 5, 7, 8}, {2, 6, 7, 8}, {3, 6, 7, 8}],
    ![{3, 4, 5, 8}, {0, 4, 6, 8}, {2, 5, 6, 8}, {4, 5, 6, 8}, {1, 3, 7, 8}, {0, 4, 7, 8}, {3, 4, 7, 8}, {2, 5, 7, 8}, {3, 5, 7, 8}, {1, 6, 7, 8}, {2, 6, 7, 8}]]

def chambers : Pattern → Index → Finset (Fin 9) :=
  ![![{1, 3, 5, 6, 7}, {0, 4, 5, 6, 7}, {1, 2, 3, 5, 6}, {2, 3, 4, 5, 6}, {0, 2, 4, 5, 7}, {1, 2, 4, 5, 7}, {0, 3, 4, 6, 7}, {1, 3, 4, 6, 7}, {2, 3, 4, 6, 7}, {0, 1, 5, 6, 7}, {1, 2, 5, 6, 7}],
    ![{0, 3, 4, 6, 7}, {1, 2, 5, 6, 7}, {1, 3, 5, 6, 7}, {2, 4, 5, 6, 7}, {0, 3, 4, 5, 7}, {1, 3, 4, 5, 7}, {2, 3, 4, 5, 7}, {0, 1, 3, 6, 7}, {1, 2, 3, 6, 7}, {0, 2, 4, 6, 7}, {1, 2, 4, 6, 7}],
    ![{1, 2, 3, 6, 7}, {0, 4, 5, 6, 7}, {0, 3, 4, 5, 7}, {1, 3, 4, 5, 7}, {2, 3, 4, 5, 7}, {0, 2, 4, 6, 7}, {1, 2, 4, 6, 7}, {1, 3, 4, 6, 7}, {0, 1, 5, 6, 7}, {1, 2, 5, 6, 7}, {2, 3, 5, 6, 7}],
    ![{3, 4, 6, 7, 8}, {2, 5, 6, 7, 8}, {0, 3, 4, 6, 7}, {0, 4, 5, 6, 7}, {1, 2, 5, 6, 8}, {1, 3, 5, 6, 8}, {0, 4, 5, 7, 8}, {2, 4, 5, 7, 8}, {3, 4, 5, 7, 8}, {1, 3, 6, 7, 8}, {2, 3, 6, 7, 8}],
    ![{3, 4, 5, 7, 8}, {2, 5, 6, 7, 8}, {0, 4, 5, 6, 8}, {2, 4, 5, 6, 8}, {3, 4, 5, 6, 8}, {0, 3, 4, 7, 8}, {1, 3, 5, 7, 8}, {2, 3, 5, 7, 8}, {1, 2, 6, 7, 8}, {1, 3, 6, 7, 8}, {0, 4, 6, 7, 8}]]

def column (p : Pattern) (t : Finset (Fin 9)) : Index → ℤ :=
  fun i => bd (fun s => if s = t then 1 else 0) (rows p i)

def physical (p : Pattern) : Square := fun i j => column p (chambers p j) i

private def table : Pattern → Square :=
  ![![![0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0],
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
      ![0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]],
    ![![-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1],
      ![1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1],
      ![0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
      ![0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]],
    ![![0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0],
      ![0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
      ![0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]],
    ![![-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1],
      ![0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0]]]

private def numerator : Pattern → Square :=
  ![![![2, 2, 2, 1, -1, -1, 2, -2, -2, -1, -1],
      ![-1, -1, -1, 2, -2, -2, -1, 1, 1, -2, -2],
      ![2, -3, 2, 1, -1, -1, 2, -2, -2, -1, -1],
      ![-2, 3, 3, -1, 1, 1, -2, 2, 2, 1, 1],
      ![1, 1, 1, -2, -3, 2, 1, -1, -1, 2, 2],
      ![-1, -1, -1, 2, 3, 3, -1, 1, 1, -2, -2],
      ![-1, -1, -1, 2, -2, -2, -1, -4, 1, -2, -2],
      ![-2, -2, -2, -1, 1, 1, 3, 2, 2, 1, 1],
      ![3, 3, 3, -1, 1, 1, -2, 2, 2, 1, 1],
      ![1, 1, 1, -2, 2, 2, 1, -1, -1, -3, 2],
      ![-1, -1, -1, -3, 3, 3, -1, 1, 1, -2, -2]],
    ![![-1, 1, -1, -1, 2, 2, 2, -2, -2, 1, -1],
      ![-2, 2, -2, -2, -1, -1, -1, 1, 1, -3, 3],
      ![2, -2, 2, 2, 1, 1, 1, -1, -1, -2, -3],
      ![-2, 2, -2, -2, -1, -1, -1, 1, 1, -3, -2],
      ![-4, -1, 1, 1, -2, -2, -2, 2, 2, -1, 1],
      ![2, 3, 2, 2, 1, 1, 1, -1, -1, -2, -3],
      ![2, -2, -3, 2, 1, 1, 1, -1, -1, 3, 2],
      ![-1, 1, -1, -1, 2, -3, 2, -2, -2, 1, -1],
      ![1, -1, 1, 1, 3, -2, -2, -3, -3, -1, -4],
      ![1, -1, 1, 1, -2, -2, -2, -3, 2, -1, 1],
      ![1, -1, 1, 1, 3, 3, 3, 2, 2, 4, 1]],
    ![![-2, 2, -2, -2, 1, -2, 2, -1, -1, 1, 1],
      ![-1, 1, -1, -1, -2, -1, 1, 2, 2, -2, -2],
      ![1, -1, -4, 1, 2, 1, -1, -2, -2, 2, 2],
      ![-3, -2, 2, 2, -1, -3, -2, 1, 1, -1, -1],
      ![2, 3, 2, 2, -1, 2, 3, 1, 1, -1, -1],
      ![-1, 1, -1, -1, -2, -1, 1, -3, 2, -2, -2],
      ![1, -1, 1, 1, 2, 1, -1, 3, 3, 2, 2],
      ![-2, 2, -2, -2, 1, 3, 2, -1, -1, 1, 1],
      ![1, -1, 1, 1, 2, 1, -1, -2, -2, -3, 2],
      ![1, -1, 1, 1, 2, 1, -1, -2, -2, -3, -3],
      ![2, -2, 2, 2, -1, 2, 3, 1, 1, -1, -1]],
    ![![2, 2, 2, -1, -1, -1, 2, -2, -2, -1, -1],
      ![-1, -1, -1, -2, -2, -2, -1, 1, 1, -2, -2],
      ![-2, -2, 3, 1, 1, 1, -2, 2, 2, 1, 1],
      ![-2, 3, 3, 1, 1, 1, -2, 2, 2, 1, 1],
      ![-1, -1, -1, -2, -2, 3, -1, 1, 1, -2, -2],
      ![1, 1, 1, 2, -3, -3, 1, -1, -1, 2, 2],
      ![3, 3, 3, 1, 1, 1, -2, 2, 2, 1, 1],
      ![-1, -1, -1, -2, -2, -2, -1, -4, 1, -2, -2],
      ![-2, -2, -2, 1, 1, 1, 3, 2, 2, 1, 1],
      ![1, 1, 1, -3, -3, -3, 1, -1, -1, 2, 2],
      ![1, 1, 1, 2, 2, 2, 1, -1, -1, -3, 2]],
    ![![-2, 2, -2, -2, 1, 2, 2, -1, -1, 1, 1],
      ![-1, 1, -1, -1, -2, 1, 1, 2, 2, -2, -2],
      ![2, 3, 2, 2, -1, 3, 3, 1, 1, -1, -1],
      ![1, -1, -4, 1, 2, -1, -1, -2, -2, 2, 2],
      ![-3, -2, 2, 2, -1, -2, -2, 1, 1, -1, -1],
      ![2, -2, 2, 2, -1, -2, 3, 1, 1, -1, -1],
      ![-1, 1, -1, -1, 3, 1, 1, 2, 2, 3, 3],
      ![-1, 1, -1, -1, -2, 1, 1, -3, 2, -2, -2],
      ![-1, 1, -1, -1, -2, 1, 1, 2, 2, -2, 3],
      ![1, -1, 1, 1, 2, -1, -1, -2, -2, -3, -3],
      ![2, -2, 2, 2, -1, 3, 3, 1, 1, -1, -1]]]

private def inverseNeighbor : Pattern → Square :=
  ![![![2, 2, 2, 1, -1, -1, 2, -2, -2, -1, -1],
      ![-1, -1, -1, 0, 0, 0, -1, 1, 1, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 0, -1, 0, 1, -1, -1, 0, 0],
      ![-1, -1, -1, 0, 1, 1, -1, 1, 1, 0, 0],
      ![-1, -1, -1, 0, 0, 0, -1, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 1, 0, 0, 0, 1, -1, -1, -1, 0],
      ![1, 1, 1, 0, 0, 0, 1, -1, -1, -1, -1]],
    ![![1, -1, 1, 1, -2, -2, -2, 2, 2, -1, 1],
      ![0, 0, 0, 0, -1, -1, -1, 1, 1, -1, 1],
      ![0, 0, 0, 0, 1, 1, 1, -1, -1, 0, -1],
      ![0, 0, 0, 0, -1, -1, -1, 1, 1, -1, 0],
      ![0, -1, 1, 1, -2, -2, -2, 2, 2, -1, 1],
      ![0, 1, 0, 0, 1, 1, 1, -1, -1, 0, -1],
      ![0, 0, -1, 0, 1, 1, 1, -1, -1, 1, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1],
      ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0]],
    ![![-2, 2, -2, -2, 1, -2, 2, -1, -1, 1, 1],
      ![-1, 1, -1, -1, 0, -1, 1, 0, 0, 0, 0],
      ![1, -1, 0, 1, 0, 1, -1, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![-1, 1, -1, -1, 0, -1, 1, -1, 0, 0, 0],
      ![1, -1, 1, 1, 0, 1, -1, 1, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![1, -1, 1, 1, 0, 1, -1, 0, 0, -1, 0],
      ![1, -1, 1, 1, 0, 1, -1, 0, 0, -1, -1],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]],
    ![![-2, -2, -2, 1, 1, 1, -2, 2, 2, 1, 1],
      ![-1, -1, -1, 0, 0, 0, -1, 1, 1, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, -1, -1, 0, 0, 1, -1, 1, 1, 0, 0],
      ![1, 1, 1, 0, -1, -1, 1, -1, -1, 0, 0],
      ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, -1, -1, 0, 0, 0, -1, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![-1, -1, -1, 0, 0, 0, -1, 1, 1, 1, 1],
      ![1, 1, 1, 0, 0, 0, 1, -1, -1, -1, 0]],
    ![![-2, 2, -2, -2, 1, 2, 2, -1, -1, 1, 1],
      ![-1, 1, -1, -1, 0, 1, 1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0],
      ![1, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![1, -1, 1, 1, 0, -1, -1, 1, 1, 0, 0],
      ![-1, 1, -1, -1, 0, 1, 1, -1, 0, 0, 0],
      ![-1, 1, -1, -1, 0, 1, 1, 0, 0, 0, 1],
      ![1, -1, 1, 1, 0, -1, -1, 0, 0, -1, -1],
      ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]]]

private def anchor : Pattern → Index := ![3, 0, 4, 3, 4]
private def e (p : Pattern) (i : Index) : ℤ := if i = anchor p then 1 else 0
private def neighbor (p : Pattern) := (table p).updateCol 0 (e p)

theorem sizes : (∀ p i, (rows p i).card = 4) ∧
    (∀ p j, (chambers p j).card = 5) := by decide

theorem distinct : (∀ p, Function.Injective (rows p)) ∧
    (∀ p, Function.Injective (chambers p)) := by decide

private theorem true_entries (p : Pattern) : physical p = table p := by
  apply Matrix.ext
  exact (by decide : ∀ (q : Pattern) i j, physical q i j = table q i j) p

private theorem scaled (p : Pattern) : numerator p * physical p = (5 : ℤ) • (1 : Square) := by
  rw [true_entries]
  apply Matrix.ext
  exact (by decide : ∀ (q : Pattern) i j,
    (numerator q * table q) i j = ((5 : ℤ) • (1 : Square)) i j) p

private theorem anchor_unit (p : Pattern) : IsUnit ((physical p).updateCol 0 (e p)) := by
  rw [true_entries]
  change IsUnit (neighbor p)
  have right : neighbor p * inverseNeighbor p = 1 := Matrix.ext
    ((by decide : ∀ (q : Pattern) i j,
      (neighbor q * inverseNeighbor q) i j = (1 : Square) i j) p)
  have left : inverseNeighbor p * neighbor p = 1 := Matrix.ext
    ((by decide : ∀ (q : Pattern) i j,
      (inverseNeighbor q * neighbor q) i j = (1 : Square) i j) p)
  exact ⟨⟨neighbor p, inverseNeighbor p, right, left⟩, rfl⟩

theorem determinant_five (p : Pattern) : (physical p).det = 5 ∨ (physical p).det = -5 :=
  determinant_of_neighbor _ _ 5 (scaled p) (e p) 0 (anchor_unit p)
    ((by decide : ∀ q : Pattern, ((numerator q).mulVec (e q)) 0 = 1 ∨
      ((numerator q).mulVec (e q)) 0 = -1) p)

private def Classified (w : Index → ℤ) : Prop :=
  (∀ j, (5 : ℤ) ∣ w j) ∨ ∃ j, w j = 1 ∨ w j = -1

private def AllColumns (p : Pattern) : Prop :=
  ∀ t : Finset (Fin 9), t.card = 5 → Classified ((numerator p).mulVec (column p t))

private theorem checked (p : Pattern) : AllColumns p := by
  fin_cases p
  all_goals
    unfold AllColumns Classified
    decide

theorem all_physical_replacements (p : Pattern) (t : Finset (Fin 9)) (h : t.card = 5) :
    (∀ i, (5 : ℤ) ∣ ((physical p).updateCol i (column p t)).det) ∨
      ∃ i, ((physical p).updateCol i (column p t)).det = 1 ∨
        ((physical p).updateCol i (column p t)).det = -1 :=
  classification_of_scaled_inverse _ _ 5 (by decide) (scaled p) (determinant_five p) _
    (checked p t h)


/-- A signed coordinate column created by a chamber containing a new vertex. -/
def coordinate (r : Index) (s : ℤ) : Index → ℤ := fun i => if i = r then s else 0

private theorem neighbor_from_coordinate (B N : Square)
    (scaledB : N * B = (5 : ℤ) • (1 : Square))
    (detB : B.det = 5 ∨ B.det = -5) (b : Index → ℤ)
    (test : ∃ j, (N.mulVec b) j = 1 ∨ (N.mulVec b) j = -1) :
    ∃ j, (B.updateCol j b).det = 1 ∨ (B.updateCol j b).det = -1 := by
  obtain ⟨j, test⟩ := test
  refine ⟨j, ?_⟩
  have h := scaled_replacement B N 5 scaledB b j
  rcases detB with hp | hp <;> rcases test with hv | hv <;> rw [hp, hv] at h <;> omega

private theorem scaled_transpose (p : Pattern) :
    (numerator p).transpose * (physical p).transpose = (5 : ℤ) • (1 : Square) := by
  rw [true_entries]
  apply Matrix.ext
  exact (by decide : ∀ (q : Pattern) i j,
    ((numerator q).transpose * (table q).transpose) i j =
      ((5 : ℤ) • (1 : Square)) i j) p

private theorem det_transpose_five (p : Pattern) :
    (physical p).transpose.det = 5 ∨ (physical p).transpose.det = -5 := by
  simpa only [Matrix.det_transpose] using determinant_five p

/-- Every signed singleton at every original ridge gives a unit exchange. -/
theorem coordinate_column_unit (p : Pattern) (r : Index) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ j, ((physical p).updateCol j (coordinate r s)).det = 1 ∨
      ((physical p).updateCol j (coordinate r s)).det = -1 := by
  apply neighbor_from_coordinate _ (numerator p) (scaled p) (determinant_five p)
  rcases hs with rfl | rfl
  · exact (by decide : ∀ (q : Pattern) (i : Index), ∃ j,
      ((numerator q).mulVec (coordinate i 1)) j = 1 ∨
      ((numerator q).mulVec (coordinate i 1)) j = -1) p r
  · exact (by decide : ∀ (q : Pattern) (i : Index), ∃ j,
      ((numerator q).mulVec (coordinate i (-1))) j = 1 ∨
      ((numerator q).mulVec (coordinate i (-1))) j = -1) p r

/-- The analogous singleton exchange holds on the transposed physical block. -/
theorem coordinate_row_unit (p : Pattern) (r : Index) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ j, ((physical p).transpose.updateCol j (coordinate r s)).det = 1 ∨
      ((physical p).transpose.updateCol j (coordinate r s)).det = -1 := by
  apply neighbor_from_coordinate _ (numerator p).transpose (scaled_transpose p) (det_transpose_five p)
  rcases hs with rfl | rfl
  · exact (by decide : ∀ (q : Pattern) (i : Index), ∃ j,
      ((numerator q).transpose.mulVec (coordinate i 1)) j = 1 ∨
      ((numerator q).transpose.mulVec (coordinate i 1)) j = -1) p r
  · exact (by decide : ∀ (q : Pattern) (i : Index), ∃ j,
      ((numerator q).transpose.mulVec (coordinate i (-1))) j = 1 ∨
      ((numerator q).transpose.mulVec (coordinate i (-1))) j = -1) p r

/-- A literal row of simplex boundary coefficients on the eleven old chambers. -/
def ridgeVector (p : Pattern) (r : Finset (Fin 9)) : Index → ℤ :=
  fun j => bd (fun s => if s = chambers p j then 1 else 0) r

private def AllRidges (p : Pattern) : Prop :=
  ∀ r : Finset (Fin 9), r.card = 4 →
    Classified ((numerator p).transpose.mulVec (ridgeVector p r))

private theorem checkedRidges (p : Pattern) : AllRidges p := by
  fin_cases p
  all_goals
    unfold AllRidges Classified
    decide

/-- All actual nine-point rows satisfy the signed five-or-unit alternative. -/
theorem all_physical_row_replacements (p : Pattern) (r : Finset (Fin 9)) (hr : r.card = 4) :
    (∀ j, (5 : ℤ) ∣ ((physical p).transpose.updateCol j (ridgeVector p r)).det) ∨
      ∃ j, ((physical p).transpose.updateCol j (ridgeVector p r)).det = 1 ∨
        ((physical p).transpose.updateCol j (ridgeVector p r)).det = -1 :=
  classification_of_scaled_inverse _ _ 5 (by decide) (scaled_transpose p)
    (det_transpose_five p) _ (checkedRidges p r hr)

end W112.FivePhysicalFamilies
