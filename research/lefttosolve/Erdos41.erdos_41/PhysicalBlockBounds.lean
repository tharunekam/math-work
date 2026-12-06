module

prelude
public import PhysicalDenseCutoff

@[expose] public section
namespace Erdos41.PhysicalBlockBounds
open Set CubicLimitBins PhysicalCountModulus BilateralCountingEquivalence

def Blocks (A : Set ℕ) (D : ℕ) (ε : ℝ) (N : ℕ) : Prop :=
  ∃q x y : ℕ,(q=2 ∨ q=3) ∧ N≤D*x ∧ x≤D*N ∧ N≤D*y ∧ y≤D*N ∧
    ∀h : ℕ,D*h≤N →
      ε≤normalized A (q*(x+h))-normalized A (x+h) ∧
      normalized A (q*(y+h))-normalized A (y+h)≤ -ε

theorem normalized_nonneg (A : Set ℕ) (N : ℕ) : 0≤normalized A N :=
  div_nonneg (Nat.cast_nonneg _) (root_nonneg _)

private theorem root_scale (K z : ℕ) :
    root (K*z)≤(K:ℝ)*root z := by
  by_contra! bad
  have nn := mul_nonneg (Nat.cast_nonneg K : (0:ℝ)≤K) (root_nonneg z)
  have power : ((K:ℝ)*root z)^3<(root (K*z))^3 := by gcongr
  rw [mul_pow,root_cube,root_cube,Nat.cast_mul] at power
  have le : (K:ℝ)≤(K:ℝ)^3 := by exact_mod_cast (Nat.le_self_pow (by decide : (3:ℕ)≠0) K)
  have contradict := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg z : (0:ℝ)≤z)
  linarith

theorem compare_cutoffs (A : Set ℕ) (z M K : ℕ) (zp : 0<z)
    (order : z≤M) (nearby : M≤K*z) : normalized A z≤(K:ℝ)*normalized A M := by
  have rootbound := (root_mono nearby).trans (root_scale K z)
  have card : (prefix A z).card≤(prefix A M).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨a,b,c⟩ := member_prefix.mp ht
    exact member_prefix.mpr ⟨a,b,c.trans order⟩
  have raw : ((A∩Icc 1 z).ncard:ℝ)≤((A∩Icc 1 M).ncard:ℝ) := by
    rw [card_prefix,card_prefix] at card
    exact_mod_cast card
  have M₀ := root_pos (zp.trans_le order)
  have z₀ := root_pos zp
  change ((A∩Icc 1 z).ncard:ℝ)/root z≤(K:ℝ)*(((A∩Icc 1 M).ncard:ℝ)/root M)
  rw [←mul_div_assoc,div_le_div_iff₀ z₀ M₀]
  have s := mul_le_mul_of_nonneg_right raw M₀.le
  have t := mul_le_mul_of_nonneg_left rootbound
    (Nat.cast_nonneg (A∩Icc 1 M).ncard : (0:ℝ)≤(A∩Icc 1 M).ncard)
  nlinarith only [s,t]

/-- A single positive excursion supplies the converse for all sets. -/
theorem from_blocks (A : Set ℕ) (D N M : ℕ) (ε : ℝ) (np : 0<N)
    (early : (3*D)*N≤M) (late : M≤(6*D)*N) (blocks : Blocks A D ε N) :
    ε≤((6*D^2:ℕ):ℝ)*normalized A M := by
  obtain ⟨q,x,y,prime,nx,xn,_,_,both⟩ := blocks
  have qp : 0<q := by rcases prime with rfl|rfl <;> decide
  have qc : q≤3 := by rcases prime with rfl|rfl <;> decide
  have xp : 0<x := by
    by_contra! bad
    have eq : x=0 := by omega
    simp [eq] at nx
    omega
  have xx : x≤q*x := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (show 1≤q by omega)
  have qx : q*x≤M := calc
    q*x ≤ 3*x := Nat.mul_le_mul_right _ qc
    _ ≤ 3*(D*N) := Nat.mul_le_mul_left _ xn
    _ = (3*D)*N := by ring
    _ ≤ M := early
  have cover : M≤(6*D^2)*(q*x) := calc
    M ≤ (6*D)*N := late
    _ ≤ (6*D)*(D*x) := Nat.mul_le_mul_left _ nx
    _ = (6*D^2)*x := by ring
    _ ≤ (6*D^2)*(q*x) := Nat.mul_le_mul_left _ xx
  have estimate := compare_cutoffs A (q*x) M (6*D^2) (Nat.mul_pos qp xp) qx cover
  have large := (both 0 (by simp)).1
  simp only [Nat.add_zero] at large
  exact (show ε≤normalized A (q*x) by linarith [normalized_nonneg A x]).trans estimate

end Erdos41.PhysicalBlockBounds
#print axioms Erdos41.PhysicalBlockBounds.compare_cutoffs
#print axioms Erdos41.PhysicalBlockBounds.from_blocks
