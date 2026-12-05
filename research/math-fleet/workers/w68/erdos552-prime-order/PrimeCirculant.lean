import Mathlib
import PrimeTrace

namespace W68PrimeOrder

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type*} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The permutation matrix for translation by a group element. -/
def shift (a : ι) : Matrix ι ι (ZMod p) :=
  fun i j => if i = j+a then 1 else 0

theorem shift_zero : shift (p:=p) (0 : ι) = 1 := by
  ext i j
  simp [shift, Matrix.one_apply]

theorem shift_mul (a b : ι) : shift (p:=p) a * shift b = shift (a+b) := by
  ext i j
  simp [Matrix.mul_apply, shift, mul_ite, add_assoc, add_left_comm, add_comm]

theorem shift_pow (a : ι) (m : ℕ) : (shift (p:=p) a)^m = shift (m • a) := by
  induction m with
  | zero => simp [shift_zero]
  | succ m ih => rw [pow_succ, ih, shift_mul, succ_nsmul]

/-- A linear combination of cyclic translations, with its first column as coefficients. -/
def cyclicMatrix (v : ι → ZMod p) : Matrix ι ι (ZMod p) := ∑ a, v a • shift a

theorem cyclic_entry (v : ι → ZMod p) (i j : ι) : cyclicMatrix v i j = v (i-j) := by
  classical
  have index (a : ι) : i = j+a ↔ a = i-j := by
    rw [eq_sub_iff_add_eq, add_comm a j]
    exact eq_comm
  simp [cyclicMatrix, Matrix.sum_apply, Matrix.smul_apply, shift, index, smul_eq_mul, mul_ite]

private theorem sum_powers {R : Type*} [Ring R] [CharP R p] {α : Type*}
    (s : Finset α) (f : α → R) (commuting : ∀ i j, Commute (f i) (f j)) :
    (∑ i ∈ s, f i)^p = ∑ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      add_pow_char_of_commute p (Commute.sum_right s f (f a) (fun j _ => commuting a j)), ih]

/-- In characteristic p, a circulant matrix over an elementary abelian p-group
has p-th power equal to the scalar row sum. -/
theorem circulantFrobenius (annihilates : ∀ a : ι, p • a = 0) (v : ι → ZMod p) :
    (cyclicMatrix v)^p = (∑ a, v a) • (1 : Matrix ι ι (ZMod p)) := by
  have commuting (a b : ι) : Commute (v a • shift (p:=p) a) (v b • shift b) := by
    change (v a • shift a) * (v b • shift b) = (v b • shift b) * (v a • shift a)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, shift_mul]
    rw [mul_comm (v a) (v b), add_comm a b]
  have term (a : ι) : (v a • shift (p:=p) a)^p = v a • (1 : Matrix ι ι (ZMod p)) := by
    rw [smul_pow, ZMod.pow_card, shift_pow, annihilates, shift_zero]
  calc
    (cyclicMatrix v)^p = ∑ a, (v a • shift (p:=p) a)^p :=
      sum_powers Finset.univ _ commuting
    _ = ∑ a, v a • (1 : Matrix ι ι (ZMod p)) := Finset.sum_congr rfl (fun a _ => term a)
    _ = (∑ a, v a) • (1 : Matrix ι ι (ZMod p)) := (Finset.sum_smul ..).symm

end W68PrimeOrder
