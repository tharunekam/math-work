import E128Session1a4f.Original.VegaDonors
import E128Session1a4f.Compact.Tree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
The exact first literal-core donor interface and its four-element symmetry.
Session sess-20261214-0603-1a4f; proof-body repair sess-20261214-0605-46fb.
The required original donor definitions are
extracted unchanged from W9061604 source cab699ae1168696a0bef6ff3be234429737df6b2.
The original D0 partition and orientation are due to W9061605/W9061604.
Only a concrete integer CheckTree proof remains as a parameter below.
-/

set_option autoImplicit false

namespace E128Session1a4f.Domain

open scoped BigOperators
open Compact

abbrev X := Fin 14
abbrev Rel := W9061604VegaDonors.donorRel false

def graph : Graph where
  adj i j := if Rel i j then 1 else 0
  symm := by decide +kernel
  diag := by decide +kernel

/-- This order is exactly the original search/checker enumeration. -/
def masks : Fin 18 → ℕ :=
  ![1336,2360,2416,2528,2752,4544,4615,4739,4801,5127,5376,8711,
    9223,9230,9244,9272,10296,10752]

def mask (k : Fin 18) (i : X) : Bool := (masks k).testBit i.val
def core (i : X) : Bool := (255 : ℕ).testBit i.val
def indicator (a : X → Bool) : IVec := fun i => if a i then 1 else 0
def selectedMass (a : X → Bool) (w : W) : ℝ := ∑ i, if a i then w i else 0

/-- Rows0..17 are negative maximal-independent indicators; row18 is the
original core; rows19..21 impose crown8 >= crown9,11,12. The betas are40
times the right-hand sides: -16,20,0 respectively. -/
def baseSystem : LinearSystem 22 where
  row j :=
    if h : j.val < 18 then fun i => -indicator (mask ⟨j.val, h⟩) i
    else if j.val = 18 then indicator core
    else if j.val = 19 then fun i => basis 8 i - basis 9 i
    else if j.val = 20 then fun i => basis 8 i - basis 11 i
    else fun i => basis 8 i - basis 12 i
  beta j := if j.val < 18 then -16 else if j.val = 18 then 20 else 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem masks_independent : ∀ (k : Fin 18) (i j : X),
    mask k i = true → mask k j = true → ¬Rel i j := by decide +kernel

theorem selected_zero (i : X) : W9061604VegaDonors.selected 0 i = core i := rfl

theorem lin_indicator (a : X → Bool) (w : W) :
    lin (indicator a) w = selectedMass a w := by
  unfold lin indicator selectedMass
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> simp

theorem lin_basis_sub (i j : X) (w : W) :
    lin (fun k => basis i k - basis j k) w = w i - w j := by
  rw [lin_sub, lin_basis, lin_basis]

theorem base_holds (w : W) (hm : mass w = 1)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬Rel i j) → selectedMass a w ≤ 2/5)
    (hc : 1/2 ≤ selectedMass core w)
    (o9 : w 9 ≤ w 8) (o11 : w 11 ≤ w 8) (o12 : w 12 ≤ w 8) :
    baseSystem.Holds w := by
  intro j
  unfold LinearSystem.normal
  rw [lin_affine40, hm]
  by_cases hj : j.val < 18
  · have hi := hind (mask ⟨j.val, hj⟩) (masks_independent ⟨j.val, hj⟩)
    simp only [baseSystem, dif_pos hj, if_pos hj, lin_neg, lin_indicator]
    norm_num
    linarith
  · by_cases h18 : j.val = 18
    · simp only [baseSystem, dif_neg hj, if_neg hj, if_pos h18, lin_indicator]
      norm_num
      linarith
    · by_cases h19 : j.val = 19
      · simp only [baseSystem, dif_neg hj, if_neg hj, if_neg h18, if_pos h19,
          lin_basis_sub]
        norm_num
        linarith
      · by_cases h20 : j.val = 20
        · simp only [baseSystem, dif_neg hj, if_neg hj, if_neg h18, if_neg h19,
            if_pos h20, lin_basis_sub]
          norm_num
          linarith
        · simp only [baseSystem, dif_neg hj, if_neg hj, if_neg h18, if_neg h19,
            if_neg h20, lin_basis_sub]
          norm_num
          linarith

/-- Core reflection and crown half-turn generate four involutions. -/
def perm : Fin 4 → X → X :=
  ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13],
    ![0,1,2,3,4,5,6,7,11,12,13,8,9,10],
    ![5,4,3,2,1,0,7,6,9,8,13,12,11,10],
    ![5,4,3,2,1,0,7,6,12,11,10,9,8,13]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem perm_involutive : ∀ (k : Fin 4) (i : X), perm k (perm k i) = i := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem perm_rel : ∀ (k : Fin 4) (i j : X),
    Rel (perm k i) (perm k j) ↔ Rel i j := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem perm_core : ∀ (k : Fin 4) (i : X), core (perm k i) = core i := by
  decide +kernel

theorem perm_bijective (k : Fin 4) : Function.Bijective (perm k) := by
  constructor
  · intro i j h
    have hp := congrArg (perm k) h
    simpa only [perm_involutive] using hp
  · intro i
    exact ⟨perm k i, perm_involutive k i⟩

theorem sum_perm (k : Fin 4) (f : X → ℝ) : (∑ i, f (perm k i)) = ∑ i, f i :=
  Fintype.sum_bijective (perm k) (perm_bijective k) _ _ (fun _ => rfl)

theorem mass_perm (k : Fin 4) (w : W) : mass (fun i => w (perm k i)) = mass w :=
  sum_perm k w

theorem core_mass_perm (k : Fin 4) (w : W) :
    selectedMass core (fun i => w (perm k i)) = selectedMass core w := by
  unfold selectedMass
  calc
    _ = ∑ i, if core (perm k i) then w (perm k i) else 0 := by
      simp only [perm_core]
    _ = _ := sum_perm k (fun i => if core i then w i else 0)

theorem independent_mass_perm (k : Fin 4) (w : W)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬Rel i j) → selectedMass a w ≤ 2/5) :
    ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬Rel i j) →
      selectedMass a (fun i => w (perm k i)) ≤ 2/5 := by
  intro a ha
  have hp : ∀ i j, a (perm k i) = true → a (perm k j) = true → ¬Rel i j := by
    intro i j hi hj hij
    exact ha (perm k i) (perm k j) hi hj ((perm_rel k i j).2 hij)
  have heq : selectedMass a (fun i => w (perm k i)) =
      selectedMass (fun i => a (perm k i)) w := by
    unfold selectedMass
    exact Fintype.sum_bijective (perm k) (perm_bijective k) _ _
      (fun i => by simp only [perm_involutive])
  rw [heq]
  exact hind _ hp

theorem energy_perm (k : Fin 4) (w : W) :
    energy graph (fun i => w (perm k i)) = energy graph w := by
  unfold energy quad
  calc
    _ = ∑ i, ∑ j, (graph.adj (perm k i) (perm k j) : ℝ) *
        w (perm k i) * w (perm k j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [graph, perm_rel]
    _ = ∑ i, ∑ j, (graph.adj (perm k i) j : ℝ) * w (perm k i) * w j := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_perm k (fun j => (graph.adj (perm k i) j : ℝ) * w (perm k i) * w j)
    _ = _ := sum_perm k (fun i => ∑ j, (graph.adj i j : ℝ) * w i * w j)

theorem good_of_perm (k : Fin 4) (w : W)
    (h : Good graph (fun i => w (perm k i))) : Good graph w := by
  obtain ⟨t, ht, hm, he⟩ := h
  refine ⟨fun i => t (perm k i), ?_, ?_, ?_⟩
  · intro i
    simpa only [perm_involutive] using ht (perm k i)
  · simpa only [mass_perm] using hm
  · rw [energy_perm]
    simpa only [mass_perm] using he

theorem exists_orientation (w : W) : ∃ k : Fin 4,
    w (perm k 9) ≤ w (perm k 8) ∧
    w (perm k 11) ≤ w (perm k 8) ∧
    w (perm k 12) ≤ w (perm k 8) := by
  rcases le_total (w 8) (w 11) with h1 | h1
  · rcases le_total (w 11) (w 9) with h2 | h2
    · rcases le_total (w 9) (w 12) with h3 | h3
      · refine ⟨3, ?_⟩
        change w 11 ≤ w 12 ∧ w 9 ≤ w 12 ∧ w 8 ≤ w 12
        exact ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨2, ?_⟩
        change w 8 ≤ w 9 ∧ w 12 ≤ w 9 ∧ w 11 ≤ w 9
        exact ⟨by linarith, by linarith, by linarith⟩
    · rcases le_total (w 11) (w 12) with h3 | h3
      · refine ⟨3, ?_⟩
        change w 11 ≤ w 12 ∧ w 9 ≤ w 12 ∧ w 8 ≤ w 12
        exact ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨1, ?_⟩
        change w 12 ≤ w 11 ∧ w 8 ≤ w 11 ∧ w 9 ≤ w 11
        exact ⟨by linarith, by linarith, by linarith⟩
  · rcases le_total (w 8) (w 9) with h2 | h2
    · rcases le_total (w 9) (w 12) with h3 | h3
      · refine ⟨3, ?_⟩
        change w 11 ≤ w 12 ∧ w 9 ≤ w 12 ∧ w 8 ≤ w 12
        exact ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨2, ?_⟩
        change w 8 ≤ w 9 ∧ w 12 ≤ w 9 ∧ w 11 ≤ w 9
        exact ⟨by linarith, by linarith, by linarith⟩
    · rcases le_total (w 8) (w 12) with h3 | h3
      · refine ⟨3, ?_⟩
        change w 11 ≤ w 12 ∧ w 9 ≤ w 12 ∧ w 8 ≤ w 12
        exact ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨0, ?_⟩
        change w 9 ≤ w 8 ∧ w 11 ≤ w 8 ∧ w 12 ≤ w 8
        exact ⟨by linarith, by linarith, by linarith⟩

theorem graph_energy (w : W) :
    energy graph w = W160Interpolation.edge Rel w w := by
  unfold energy quad W160Interpolation.edge
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : Rel i j <;> simp [graph, hij]

/-- All orientation assumptions are discharged by an actual graph symmetry.
The conclusion has exactly the original D0 donor interface. -/
theorem sparseOn_of_ordered
    (ordered : ∀ w : W, (∀ i, 0 ≤ w i) → baseSystem.Holds w → Good graph w) :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) := by
  intro w hw hm hind hregion
  have hm_mass : mass w = 1 := hm
  obtain ⟨k, o9, o11, o12⟩ := exists_orientation w
  have hi : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬Rel i j) → selectedMass a w ≤ 2/5 := hind
  have hc : 1/2 ≤ selectedMass core w := by
    have h : (1 : ℝ) / 2 < selectedMass core w := hregion.1
    exact le_of_lt h
  have hs : baseSystem.Holds (fun i => w (perm k i)) :=
    base_holds _ (by simpa only [mass_perm] using hm_mass)
      (independent_mass_perm k w hi) (by simpa only [core_mass_perm] using hc) o9 o11 o12
  have hg : Good graph w := good_of_perm k w (ordered _ (fun i => hw (perm k i)) hs)
  obtain ⟨t, ht, hmass, henergy⟩ := hg
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [mass, hm] using hmass
  · rw [← graph_energy]
    simpa only [mass, hm, one_pow, one_div] using henergy

/-- A complete exact integer tree closes the original D0 donor without any
extra mathematical hypothesis. The finite certificate is supplied separately. -/
theorem sparseOn_of_tree (tree : ProofTree 22)
    (checked : CheckTree baseSystem graph tree) :
    W9061604VegaDonors.SparseOn false (W9061604VegaDonors.ImageRegion 0) := by
  apply sparseOn_of_ordered
  intro w hw hs
  exact tree_sound tree baseSystem graph checked w hw hs

end E128Session1a4f.Domain
