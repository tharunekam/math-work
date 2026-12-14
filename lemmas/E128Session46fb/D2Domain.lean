import VegaDonors
import E128Session46fb.Reflection
import E128Session1a4f.Compact.Tree

/-!
# Exact D2 domain bridge for the dimension-fourteen certificate semantics

Session sess-20261214-0605-46fb. The donor graph and interface are the
unchanged W9061604/W160/W17 framework and its credited contributors.
Generic compact certificate semantics are due to session82f0; the preserved
dimension-fourteen adaptation is by session1a4f at commit054d3f13.

The system below has exactly the generator's twenty-one independent-set
rows, followed by the original selected-core row and one reflection
orientation. The final theorem retains an explicit complete CheckTree
premise. This module supplies no certificate witness and makes no claim
that the donor or registered Erdos128 target has been solved.
-/

set_option autoImplicit false

namespace E128Session46fb.D2Domain

open W9061604VegaDonors (X donorRel ImageRegion SparseOn)
open E128Session1a4f.Compact
open scoped BigOperators

/-- Original donor-two vertex order; index13 denotes original Vega16 label14. -/
def graphAdj (i j : X) : ℤ := if donorRel true i j then 1 else 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem graphAdj_symm : ∀ i j : X, graphAdj i j = graphAdj j i := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem graphAdj_diag : ∀ i : X, graphAdj i i = 0 := by
  decide +kernel

def graph : Graph where
  adj := graphAdj
  symm := graphAdj_symm
  diag := graphAdj_diag

/-- The compact energy and the original donor energy both count ordered edges. -/
theorem energy_eq_original (w : X → ℝ) :
    energy graph w = W160Interpolation.edge (donorRel true) w w := by
  unfold energy quad W160Interpolation.edge
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : donorRel true i j <;> simp [graph, graphAdj, h]

/-- Exact numerical-search order of the twenty-one independent-set masks. -/
def independentMask (k : Fin 21) : ℕ :=
  ![1038, 1052, 1336, 2360, 2416, 2528, 4544, 4615, 4739, 4801,
    5127, 5376, 8206, 8220, 8711, 8835, 8897, 10296, 10352, 10464, 10944] k

def independentSet (k : Fin 21) (i : X) : Bool :=
  (independentMask k).testBit i.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem independentSet_independent : ∀ (k : Fin 21) (i j : X),
    independentSet k i = true → independentSet k j = true →
      ¬ donorRel true i j := by
  decide +kernel

def boolIndicator (a : X → Bool) : IVec := fun i => if a i then 1 else 0

theorem lin_boolIndicator (a : X → Bool) (w : X → ℝ) :
    lin (boolIndicator a) w = ∑ i, if a i then w i else 0 := by
  unfold lin boolIndicator
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> simp

/-- Each independent-set inequality is -sum(mask) >= -2/5, with beta=-16. -/
def independentSystem : LinearSystem 21 where
  row k i := -(boolIndicator (independentSet k) i)
  beta _ := -16

/-- The original selected core is used directly; its strict premise is retained. -/
def heavyRow : IVec := boolIndicator (W9061604VegaDonors.selected (2 : Fin 4))

def orientationRow : IVec := fun i => basis (0 : X) i - basis (5 : X) i

def coreSystem : LinearSystem 22 := independentSystem.append heavyRow 20

/-- Exactly23 rows, in the same order as the original Fraction generator. -/
def baseSystem : LinearSystem 23 := coreSystem.append orientationRow 0

theorem heavyRow_lin (w : X → ℝ) :
    lin heavyRow w =
      ∑ i, if W9061604VegaDonors.selected (2 : Fin 4) i then w i else 0 :=
  lin_boolIndicator (W9061604VegaDonors.selected (2 : Fin 4)) w

theorem orientationRow_lin (w : X → ℝ) : lin orientationRow w = w 0 - w 5 := by
  change lin (fun i => basis (0 : X) i - basis (5 : X) i) w = w 0 - w 5
  rw [lin_sub, lin_basis, lin_basis]

theorem independentSystem_holds (w : X → ℝ) (hn : mass w = 1)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
      (∑ i, if a i then w i else 0) ≤ 2 / 5) :
    independentSystem.Holds w := by
  intro k
  have hk := hind (independentSet k) (independentSet_independent k)
  change 0 ≤ lin (affine40 (fun i => -(boolIndicator (independentSet k) i)) (-16)) w
  rw [lin_affine40, lin_neg, lin_boolIndicator, hn]
  norm_num
  linarith only [hk]

/-- Every original normalized D2 weighting in the chosen orientation satisfies
the exact integer system. No symmetry of the weights is assumed. -/
theorem baseSystem_holds (w : X → ℝ) (hn : (∑ i, w i) = 1)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
      (∑ i, if a i then w i else 0) ≤ 2 / 5)
    (hregion : ImageRegion (2 : Fin 4) w) (horder : w 5 ≤ w 0) :
    baseSystem.Holds w := by
  have hm : mass w = 1 := hn
  apply LinearSystem.append_holds coreSystem orientationRow 0 w
  · apply LinearSystem.append_holds independentSystem heavyRow 20 w
    · exact independentSystem_holds w hm hind
    · have hh : (1 : ℝ) / 2 <
          ∑ i, if W9061604VegaDonors.selected (2 : Fin 4) i then w i else 0 :=
        hregion.1
      rw [lin_affine40, heavyRow_lin, hm]
      norm_num
      linarith only [hh]
  · rw [lin_affine40, orientationRow_lin, hm]
    norm_num
    linarith only [horder]

/-- A semantic core proof for the exact base system gives the original oriented
donor theorem. This interface supports assembly from separately checked leaves. -/
theorem sparse_oriented_of_core
    (hcore : ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → baseSystem.Holds w → Good graph w) :
    SparseOn true (fun w => ImageRegion (2 : Fin 4) w ∧ w 5 ≤ w 0) := by
  intro w hw hn hind hregion
  have hm : mass w = 1 := hn
  have hs : baseSystem.Holds w := baseSystem_holds w hn hind hregion.1 hregion.2
  obtain ⟨t, ht, hmass, henergy⟩ := hcore w hw hs
  refine ⟨t, ht, ?_, ?_⟩
  · change mass t = (1 : ℝ) / 2
    simpa only [hm] using hmass
  · rw [energy_eq_original] at henergy
    simpa only [hm, one_pow] using henergy

/-- Reflection removes the orientation from a semantic base-system core.
The universal core premise is explicit; no unconditional core is supplied. -/
theorem sparse_of_core
    (hcore : ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → baseSystem.Holds w → Good graph w) :
    SparseOn true (ImageRegion (2 : Fin 4)) :=
  E128Session46fb.Reflection.sparse_of_oriented (sparse_oriented_of_core hcore)

/-- A complete checked tree yields the exact original oriented donor theorem.
The certificate-check premise is deliberately explicit and remains open. -/
theorem sparse_oriented_of_checked_tree (tree : ProofTree 23)
    (hcheck : CheckTree baseSystem graph tree) :
    SparseOn true (fun w => ImageRegion (2 : Fin 4) w ∧ w 5 ≤ w 0) := by
  intro w hw hn hind hregion
  have hm : mass w = 1 := hn
  have hs : baseSystem.Holds w := baseSystem_holds w hn hind hregion.1 hregion.2
  obtain ⟨t, ht, hmass, henergy⟩ := tree_sound tree baseSystem graph hcheck w hw hs
  refine ⟨t, ht, ?_, ?_⟩
  · change mass t = (1 : ℝ) / 2
    simpa only [hm] using hmass
  · rw [energy_eq_original] at henergy
    simpa only [hm, one_pow] using henergy

/-- Reflection discharges the orientation. The complete checked-tree premise
is the only certificate premise; no CheckTree witness is supplied here. -/
theorem sparse_of_checked_tree (tree : ProofTree 23)
    (hcheck : CheckTree baseSystem graph tree) :
    SparseOn true (ImageRegion (2 : Fin 4)) :=
  E128Session46fb.Reflection.sparse_of_oriented
    (sparse_oriented_of_checked_tree tree hcheck)

end E128Session46fb.D2Domain
