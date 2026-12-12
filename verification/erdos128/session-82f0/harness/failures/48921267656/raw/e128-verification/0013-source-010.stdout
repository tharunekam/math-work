import E128Session82f0.Compact.Half
import VegaDonors

/-
Session sess-20261211-2255-82f0. Exact full-threshold domain bridge for the
alternate-heavy D1 donor. Graph, masks, and donor semantics retain the original
W9061604/W160/W17/@AmfixXx/@sanchan attribution. This draft proves only a
conditional bridge until a complete core certificate is supplied and checked.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace E128Session82f0.Compact

open scoped BigOperators
open W9061604VegaDonors

private def d1Tab {α : Type} (xs : List α) : Fin xs.length → α := fun i => xs.get i

def d1Adj : IMat := d1Tab [
  d1Tab [0,0,0,1,1,1,0,1,0,0,1,0,0],
  d1Tab [0,0,0,0,1,1,1,1,0,0,1,0,0],
  d1Tab [0,0,0,0,0,1,1,0,1,0,0,1,0],
  d1Tab [1,0,0,0,0,0,1,0,1,0,0,1,0],
  d1Tab [1,1,0,0,0,0,0,0,1,0,0,1,0],
  d1Tab [1,1,1,0,0,0,0,0,0,1,0,0,0],
  d1Tab [0,1,1,1,0,0,0,0,0,1,0,0,0],
  d1Tab [1,1,0,0,0,0,0,0,1,0,0,0,1],
  d1Tab [0,0,1,1,1,0,0,1,0,1,0,0,0],
  d1Tab [0,0,0,0,0,1,1,0,1,0,1,0,1],
  d1Tab [1,1,0,0,0,0,0,0,0,1,0,1,0],
  d1Tab [0,0,1,1,1,0,0,0,0,0,1,0,1],
  d1Tab [0,0,0,0,0,0,0,1,0,1,0,1,0]]

def d1Graph : Graph :=
  { adj := d1Adj
    symm := by decide +kernel
    diag := by decide +kernel }

/-- Original fourteen-coordinate independent masks, in the exact certificate
row order. Coordinate zero is absent from all of them. -/
def d1Set14 (r : Fin 20) (j : X) : Bool :=
  ((#[1038,1052,1336,2360,2416,2528,4544,4614,4738,4800,
      5126,5376,8206,8220,8710,8834,10296,10352,10464,10944] : Array Nat)[r.val]!).testBit j.val

def d1Set (r : Fin 20) (i : V) : Bool := d1Set14 r i.succ
def d1Heavy (i : V) : Bool := W9061604VegaDonors.selected (3 : Fin 4) i.succ

/-- The twenty independent-set inequalities use the full bound 2/5, followed
by the original heavy-set inequality. There are no path or ordering rows. -/
def d1BaseSystem : LinearSystem 21 where
  row j := if h : j.val < 20 then
      (fun i => if d1Set ⟨j.val, h⟩ i then -1 else 0)
    else (fun i => if d1Heavy i then 1 else 0)
  beta j := if j.val < 20 then -16 else 20

private def donorPick (w : X → ℝ) : W := fun i => w i.succ
private def donorInsert (t : W) : X → ℝ := Fin.cases 0 t

private theorem d1Set_independent : ∀ (r : Fin 20) (i j : X),
    d1Set14 r i = true → d1Set14 r j = true → ¬ donorRel true i j := by
  decide +kernel

private theorem d1Set_zero : ∀ r : Fin 20, d1Set14 r 0 = false := by
  decide +kernel

private theorem d1Adj_eq : ∀ i j : V,
    d1Adj i j = if donorRel true i.succ j.succ then 1 else 0 := by
  decide +kernel

private theorem d1Heavy_zero :
    W9061604VegaDonors.selected (3 : Fin 4) (0 : X) = false := by
  decide +kernel

private theorem donorPick_mass (w : X → ℝ) (hn : (∑ j, w j) = 1)
    (hz : ∀ j : X, occupied (3 : Fin 4) j = false → w j = 0) :
    mass (donorPick w) = 1 := by
  have z0 : w 0 = 0 := hz _ (by decide +kernel)
  rw [Fin.sum_univ_succ] at hn
  simpa only [z0, zero_add, mass, donorPick] using hn

private theorem donorInsert_mass (t : W) : (∑ j, donorInsert t j) = mass t := by
  rw [Fin.sum_univ_succ]
  simp [donorInsert, mass]

private theorem donorInsert_capacity (w : X → ℝ) (hw : ∀ j, 0 ≤ w j) (t : W)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ donorPick w i) :
    ∀ j, 0 ≤ donorInsert t j ∧ donorInsert t j ≤ w j := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact ⟨le_rfl, hw 0⟩
  · intro i
    exact ht i

private theorem donorInsert_energy (t : W) :
    W160Interpolation.edge (donorRel true) (donorInsert t) (donorInsert t) =
      energy d1Graph t := by
  calc
    W160Interpolation.edge (donorRel true) (donorInsert t) (donorInsert t) =
        ∑ i : V, ∑ j : V, if donorRel true i.succ j.succ then t i * t j else 0 := by
      unfold W160Interpolation.edge
      rw [Fin.sum_univ_succ]
      simp only [donorInsert, Fin.cases_zero, zero_mul, ite_self,
        Finset.sum_const_zero, zero_add, Fin.cases_succ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp
    _ = energy d1Graph t := by
      unfold energy quad
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (if donorRel true i.succ j.succ then t i * t j else 0) =
        (d1Adj i j : ℝ) * t i * t j
      rw [d1Adj_eq]
      by_cases h : donorRel true i.succ j.succ <;> simp [h]

private theorem d1Set_mass (r : Fin 20) (w : X → ℝ) :
    (∑ j, if d1Set14 r j then w j else 0) =
      ∑ i : V, if d1Set r i then donorPick w i else 0 := by
  rw [Fin.sum_univ_succ, d1Set_zero]
  simp [d1Set, donorPick, Fin.succ]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem d1Heavy_mass (w : X → ℝ) :
    (∑ j, if W9061604VegaDonors.selected (3 : Fin 4) j then w j else 0) =
      ∑ i : V, if d1Heavy i then donorPick w i else 0 := by
  rw [Fin.sum_univ_succ, d1Heavy_zero]
  simp [d1Heavy, donorPick, Fin.succ]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem lin_bool (b : V → Bool) (w : W) :
    lin (fun i => if b i then 1 else 0) w = ∑ i, if b i then w i else 0 := by
  unfold lin
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> simp [h]

private theorem lin_neg_bool (b : V → Bool) (w : W) :
    lin (fun i => if b i then -1 else 0) w = -(∑ i, if b i then w i else 0) := by
  unfold lin
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> simp [h]

private theorem d1BaseSystem_holds (w : X → ℝ) (hn : (∑ j, w j) = 1)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
        (∑ i, if a i then w i else 0) ≤ 2/5)
    (dom : ImageRegion (3 : Fin 4) w) : d1BaseSystem.Holds (donorPick w) := by
  have hm := donorPick_mass w hn dom.2
  intro j
  by_cases hj : j.val < 20
  · have hi := hind (d1Set14 ⟨j.val, hj⟩) (d1Set_independent ⟨j.val, hj⟩)
    rw [d1Set_mass] at hi
    dsimp only [LinearSystem.normal, d1BaseSystem]
    rw [dif_pos hj, if_pos hj, lin_affine40, lin_neg_bool, hm]
    norm_num
    linarith only [hi]
  · have hh := dom.1
    change (1/2 : ℝ) < (∑ k, if W9061604VegaDonors.selected (3 : Fin 4) k then w k else 0) at hh
    rw [d1Heavy_mass] at hh
    dsimp only [LinearSystem.normal, d1BaseSystem]
    rw [dif_neg hj, if_neg hj, lin_affine40, lin_bool, hm]
    norm_num
    linarith only [hh]

/-- Full 2/5 donor-semantic bridge. Its premise is the exact complete core
obligation; this bridge by itself does not assert that a certificate exists. -/
theorem d1Sparse_of_core
    (hcore : ∀ w : W, (∀ i, 0 ≤ w i) → d1BaseSystem.Holds w → Good d1Graph w) :
    SparseOn true (ImageRegion (3 : Fin 4)) := by
  intro w hw hn hind dom
  have hm := donorPick_mass w hn dom.2
  obtain ⟨t, ht, hmass, he⟩ := hcore (donorPick w) (fun i => hw i.succ)
    (d1BaseSystem_holds w hn hind dom)
  refine ⟨donorInsert t, donorInsert_capacity w hw t ht, ?_, ?_⟩
  · rw [donorInsert_mass, hmass, hm]
  · rw [donorInsert_energy]
    simpa [hm] using he

end E128Session82f0.Compact
