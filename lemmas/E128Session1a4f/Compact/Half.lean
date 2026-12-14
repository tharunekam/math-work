import E128Session1a4f.Compact.Capacity

set_option autoImplicit false

namespace E128Session1a4f.Compact

open scoped BigOperators

structure Graph where
  adj : IMat
  symm : ∀ i j, adj i j = adj j i
  diag : ∀ i, adj i i = 0

def energy (g : Graph) (w : W) : ℝ := quad g.adj w

def Good (g : Graph) (w : W) : Prop :=
  ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
    mass t = mass w / 2 ∧ energy g t ≤ (mass w)^2 / 25

structure Half where
  mask : ℕ
  pivot : V

def indicator (h : Half) : IVec := fun i => if h.mask.testBit i.val then 1 else 0
def selected (h : Half) (w : W) : W := fun i => (indicator h i : ℝ) * w i
noncomputable def remainder (h : Half) (w : W) : ℝ := mass w / 2 - lin (indicator h) w
noncomputable def takeHalf (h : Half) (w : W) : W :=
  fun i => selected h w i + remainder h w * (basis h.pivot i : ℝ)

def lowTarget (h : Half) : IVec := fun i => -indicator h i
def highTarget (h : Half) : IVec := fun i => indicator h i + basis h.pivot i

def CheckHalf {r : ℕ} (s : LinearSystem r) (h : Half) (lo hi : Dual r) : Prop :=
  h.mask.testBit h.pivot.val = false ∧
    CheckDual s lo (lowTarget h) (-20) ∧ CheckDual s hi (highTarget h) 20

instance {r : ℕ} (s : LinearSystem r) (h : Half) (lo hi : Dual r) :
    Decidable (CheckHalf s h lo hi) := by
  unfold CheckHalf
  infer_instance

theorem takeHalf_mass (h : Half) (w : W) : mass (takeHalf h w) = mass w / 2 := by
  have hb : (∑ i : V, (basis h.pivot i : ℝ)) = 1 := by
    simp [basis]
  calc
    mass (takeHalf h w) = lin (indicator h) w + remainder h w := by
      unfold mass takeHalf selected lin
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb]
      ring
    _ = mass w / 2 := by unfold remainder; ring

theorem takeHalf_capacity {r : ℕ} (s : LinearSystem r) (h : Half) (lo hi : Dual r)
    (hc : CheckHalf s h lo hi) (w : W) (hw : ∀ i, 0 ≤ w i) (hs : s.Holds w) :
    ∀ i, 0 ≤ takeHalf h w i ∧ takeHalf h w i ≤ w i := by
  have hlo := dual_sound s lo (lowTarget h) (-20) hc.2.1 w hw hs
  have hhi := dual_sound s hi (highTarget h) 20 hc.2.2 w hw hs
  rw [lin_affine40] at hlo hhi
  have hloEval : lin (lowTarget h) w = -lin (indicator h) w :=
    lin_neg (indicator h) w
  have hhiEval : lin (highTarget h) w = lin (indicator h) w + w h.pivot := by
    calc
      lin (highTarget h) w = lin (indicator h) w + lin (basis h.pivot) w :=
        lin_add (indicator h) (basis h.pivot) w
      _ = lin (indicator h) w + w h.pivot := by rw [lin_basis h.pivot w]
  rw [hloEval] at hlo
  rw [hhiEval] at hhi
  norm_num at hlo hhi
  have hrem : 0 ≤ remainder h w := by unfold remainder; linarith
  have hremcap : remainder h w ≤ w h.pivot := by unfold remainder; linarith
  intro i
  by_cases hip : i = h.pivot
  · subst i
    simpa [takeHalf, selected, indicator, hc.1, basis] using And.intro hrem hremcap
  · cases hb : h.mask.testBit i.val
    · simpa [takeHalf, selected, indicator, basis, hip, hb] using
        (show (0 : ℝ) ≤ 0 ∧ 0 ≤ w i from ⟨le_rfl, hw i⟩)
    · simpa [takeHalf, selected, indicator, basis, hip, hb] using
        (show 0 ≤ w i ∧ w i ≤ w i from ⟨hw i, le_rfl⟩)

def bilin (a : IMat) (x y : W) : ℝ := ∑ i, ∑ j, (a i j : ℝ) * x i * y j
def realBasis (p : V) : W := fun i => (basis p i : ℝ)

theorem bilin_add_left (a : IMat) (x y z : W) :
    bilin a (fun i => x i + y i) z = bilin a x z + bilin a y z := by
  simp [bilin, mul_add, add_mul, Finset.sum_add_distrib]

theorem bilin_add_right (a : IMat) (x y z : W) :
    bilin a x (fun i => y i + z i) = bilin a x y + bilin a x z := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

theorem bilin_smul_left (a : IMat) (c : ℝ) (x y : W) :
    bilin a (fun i => c * x i) y = c * bilin a x y := by
  unfold bilin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilin_smul_right (a : IMat) (c : ℝ) (x y : W) :
    bilin a x (fun i => c * y i) = c * bilin a x y := by
  unfold bilin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilin_symm (g : Graph) (x y : W) : bilin g.adj x y = bilin g.adj y x := by
  unfold bilin
  calc
    (∑ i, ∑ j, (g.adj i j : ℝ) * x i * y j) =
        ∑ i, ∑ j, (g.adj j i : ℝ) * y j * x i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [g.symm i j]
      ring
    _ = ∑ j, ∑ i, (g.adj j i : ℝ) * y j * x i := by rw [Finset.sum_comm]

theorem bilin_basis_right (a : IMat) (x : W) (p : V) :
    bilin a x (realBasis p) = ∑ i, (a i p : ℝ) * x i := by
  unfold bilin realBasis
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, (a i j : ℝ) * x i * (basis p j : ℝ)) =
        ∑ j, if j = p then (a i p : ℝ) * x i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = p
      · subst j
        simp [basis]
      · simp [basis, hj]
    _ = (a i p : ℝ) * x i := by simp

theorem bilin_basis_diag (g : Graph) (p : V) :
    bilin g.adj (realBasis p) (realBasis p) = 0 := by
  rw [bilin_basis_right]
  simp [realBasis, basis, g.diag]

def neighborVector (g : Graph) (h : Half) : IVec :=
  fun i => indicator h i * g.adj h.pivot i

def selectedMatrix (g : Graph) (h : Half) : IMat :=
  fun i j => g.adj i j * indicator h i * indicator h j

theorem bilin_selected_basis (g : Graph) (h : Half) (w : W) :
    bilin g.adj (selected h w) (realBasis h.pivot) = lin (neighborVector g h) w := by
  rw [bilin_basis_right]
  unfold lin neighborVector selected
  apply Finset.sum_congr rfl
  intro i _
  rw [g.symm i h.pivot]
  push_cast
  ring

theorem energy_selected (g : Graph) (h : Half) (w : W) :
    energy g (selected h w) = quad (selectedMatrix g h) w := by
  unfold energy quad selected selectedMatrix
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem energy_takeHalf (g : Graph) (h : Half) (w : W) :
    energy g (takeHalf h w) = energy g (selected h w) +
      2 * remainder h w * lin (neighborVector g h) w := by
  change bilin g.adj (takeHalf h w) (takeHalf h w) = _
  change bilin g.adj
      (fun i => selected h w i + remainder h w * realBasis h.pivot i)
      (fun i => selected h w i + remainder h w * realBasis h.pivot i) = _
  rw [bilin_add_left, bilin_add_right, bilin_add_right,
    bilin_smul_left, bilin_smul_right, bilin_smul_right,
    bilin_smul_left, bilin_basis_diag]
  rw [bilin_symm g (realBasis h.pivot) (selected h w)]
  simp only [bilin_selected_basis, mul_zero, add_zero]
  dsimp only [energy, quad, bilin]
  ring

/-- This is twice the symmetric energy matrix. All entries are integers. -/
def energy2 (g : Graph) (h : Half) : IMat := fun i j =>
  2 * selectedMatrix g h i j -
    2 * outer (indicator h) (neighborVector g h) i j -
    2 * outer (neighborVector g h) (indicator h) i j +
    outer (neighborVector g h) (fun _ => 1) i j +
    outer (fun _ => 1) (neighborVector g h) i j

theorem quad_energy2 (g : Graph) (h : Half) (w : W) :
    quad (energy2 g h) w = 2 * energy g (takeHalf h w) := by
  unfold energy2
  rw [quad_add, quad_add, quad_sub, quad_sub, quad_smul, quad_smul, quad_smul,
    quad_outer, quad_outer, quad_outer, quad_outer]
  simp only [lin_const, Int.cast_one, one_mul]
  rw [energy_takeHalf, energy_selected]
  norm_num only [Int.cast_ofNat]
  unfold remainder
  ring

end E128Session1a4f.Compact

-- Dimension-14 adaptation by sess-20261214-0603-1a4f.
-- Original compact semantics: sess-20261211-2255-82f0; original donor framework W9061604/W160/W17.
