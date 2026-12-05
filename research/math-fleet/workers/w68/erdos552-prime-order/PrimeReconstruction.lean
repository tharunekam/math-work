import Mathlib
import PrimeCirculant

namespace W68PrimeOrder

open Matrix

private theorem pow_on_vector {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) (k : F) (x : ι → F) (eigen : A.mulVec x = k • x) (m : ℕ) :
    (A^m).mulVec x = (k^m) • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' A, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, eigen, smul_smul, pow_succ k]

/-- A scalar Frobenius power of the square determines a zero-trace matrix
from its square whenever it has a nonzero eigenvector of nonzero eigenvalue. -/
theorem reconstructFromScalarSquare {p : ℕ} [Fact p.Prime]
    (odd : Odd p) (A : Matrix (Fin p) (Fin p) (ZMod p)) (k s : ZMod p)
    (nonzero_k : k ≠ 0) (trace_zero : A.trace = 0)
    (x : Fin p → ZMod p) (nonzero_x : x ≠ 0) (eigen : A.mulVec x = k • x)
    (scalar_square : (A^p)^2 = s • (1 : Matrix (Fin p) (Fin p) (ZMod p))) :
    A = k⁻¹ • (A^2)^((p+1)/2) := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro zero
    have divides := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa only [Nat.cast_ofNat] using zero)
    have le := Nat.le_of_dvd (by decide : 0 < 2) divides
    have lower := (Fact.out : p.Prime).two_le
    obtain ⟨h, hh⟩ := odd
    omega
  have action : ((A^p)^2).mulVec x = (k^2) • x := by
    rw [← pow_mul, pow_on_vector A k x eigen, pow_mul, ZMod.pow_card]
  have scalar : s = k^2 := by
    rw [scalar_square, Matrix.smul_mulVec, Matrix.one_mulVec] at action
    have diff : (s-k^2) • x = 0 := by rw [sub_smul, action, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_right nonzero_x)
  have coefficient : (k⁻¹)^2 * k^2 = 1 := by field_simp
  have frobenius : (((k⁻¹ • A)^p)^2) = 1 := by
    rw [smul_pow, ZMod.pow_card, smul_pow, scalar_square, scalar, smul_smul, coefficient, one_smul]
  have fixed : (k⁻¹ • A).mulVec x = x := by
    rw [Matrix.smul_mulVec, eigen, smul_smul, inv_mul_cancel₀ nonzero_k, one_smul]
  have tr : (k⁻¹ • A).trace = 0 := by rw [Matrix.trace_smul, trace_zero, smul_zero]
  have power := normalizedPrimePower (k⁻¹ • A) two tr frobenius x nonzero_x fixed
  rw [smul_pow, ZMod.pow_card] at power
  have exp : 2*((p+1)/2) = p+1 := by obtain ⟨h, hh⟩ := odd; omega
  have value : (A^2)^((p+1)/2) = A^p * A := by rw [← pow_mul, exp, pow_succ]
  rw [value, ← smul_mul_assoc, power, one_mul]

/-- For a matrix indexed by the p residues, a circulant square supplies
the scalar Frobenius hypothesis required by the reconstruction formula. -/
theorem reconstructPrimeMatrix {p : ℕ} [Fact p.Prime] [NeZero p]
    (odd : Odd p) (A : Matrix (Fin p) (Fin p) (ZMod p)) (k : ZMod p)
    (nonzero_k : k ≠ 0) (trace_zero : A.trace = 0)
    (x : Fin p → ZMod p) (nonzero_x : x ≠ 0) (eigen : A.mulVec x = k • x)
    (v : Fin p → ZMod p) (circulant : A*A = cyclicMatrix v) :
    A = k⁻¹ • (A^2)^((p+1)/2) := by
  have kill (a : Fin p) : p • a = 0 := by
    have h : Fintype.card (Fin p) • a = 0 := by simp
    simpa only [Fintype.card_fin] using h
  apply reconstructFromScalarSquare odd A k (∑ i, v i) nonzero_k trace_zero x nonzero_x eigen
  calc
    (A^p)^2 = (A^2)^p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm p 2]
    _ = (cyclicMatrix v)^p := by rw [pow_two A, circulant]
    _ = _ := circulantFrobenius kill v

/-- Translating both indices of a square matrix recovers it from its first column. -/
theorem cyclic_of_translations {p : ℕ} [Fact p.Prime] [NeZero p]
    (M : Matrix (Fin p) (Fin p) (ZMod p))
    (stable : ∀ d i j : Fin p, M (i+d) (j+d) = M i j) :
    M = cyclicMatrix (fun i => M i 0) := by
  ext i j
  rw [cyclic_entry]
  simpa only [sub_eq_add_neg, add_neg_cancel] using (stable (-j) i j).symm

/-- Every permutation preserving the input preserves an explicit scalar matrix power. -/
theorem symmetryOfFormula {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι K) (c : K) (m : ℕ) (formula : A = c • C^m)
    (σ : Equiv.Perm ι) (stable : ∀ i j, C (σ i) (σ j) = C i j) :
    ∀ i j, A (σ i) (σ j) = A i j := by
  let reindex := Matrix.reindexAlgEquiv K K σ.symm
  have invariant : reindex C = C := by ext i j; exact stable i j
  have same : reindex A = A := calc
    reindex A = reindex (c • C^m) := congrArg reindex formula
    _ = c • C^m := by rw [map_smul, map_pow, invariant]
    _ = A := formula.symm
  intro i j
  exact congrArg (fun B : Matrix ι ι K => B i j) same

/-- A regular zero-diagonal matrix on the p cycle recovers every symmetry of
its square once the square is invariant under cyclic translations. -/
theorem primeSquareSymmetry {p : ℕ} [Fact p.Prime] [NeZero p]
    (odd : Odd p) (A : Matrix (Fin p) (Fin p) (ZMod p)) (k : ZMod p)
    (nonzero_k : k ≠ 0) (trace_zero : A.trace = 0)
    (regular : A.mulVec (fun _ => 1) = k • (fun _ => 1))
    (translations : ∀ d i j : Fin p, (A^2) (i+d) (j+d) = (A^2) i j)
    (σ : Equiv.Perm (Fin p)) (stable : ∀ i j, (A^2) (σ i) (σ j) = (A^2) i j) :
    ∀ i j, A (σ i) (σ j) = A i j := by
  have ones : (fun _ : Fin p => (1 : ZMod p)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0, (Fact.out : p.Prime).pos⟩)
  have cyclic := cyclic_of_translations (A^2) translations
  rw [pow_two A] at cyclic
  have formula := reconstructPrimeMatrix odd A k nonzero_k trace_zero _ ones regular _ cyclic
  exact symmetryOfFormula A (A^2) k⁻¹ ((p+1)/2) formula σ stable

end W68PrimeOrder
