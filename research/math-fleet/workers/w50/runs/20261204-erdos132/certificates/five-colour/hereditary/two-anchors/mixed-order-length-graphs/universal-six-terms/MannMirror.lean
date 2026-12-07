import MannBlocks
import Mathlib.Data.Matrix.Notation

/-! The reciprocal cubic from a third site behind a mirror in an equilateral
chart. The two outer power fibers force reversal of the two lists. -/

open Finset
open scoped BigOperators Classical

namespace Erdos132.MannMirror

private theorem rows {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n) (L R : Fin 4 → K)
    (lr : ∀ i, L i ^ n = 1) (rr : ∀ j, R j ^ n = 1)
    (total : (∑ i, L i) = ∑ j, R j) (v : K) :
    (∑ i, if L i ^ 210 = v then L i else 0) =
    ∑ j, if R j ^ 210 = v then R j else 0 := by
  let x : Fin 4 ⊕ Fin 4 → K := Sum.elim L R
  let a : Fin 4 ⊕ Fin 4 → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)
  have roots (i) : x i ^ n = 1 := by cases i with
    | inl k => exact lr k
    | inr k => exact rr k
  have eq : (∑ i, (a i : K) * x i) = 0 := by
    simp [a,x,Fintype.sum_sum_type,total]
  have v8 := Mann.vanishing_fibers hn hz x roots a 8 v univ
    (by simp) eq
  have p8 : Mann.primeProduct 8 = 210 := by decide
  have neg (j : Fin 4) : (if R j ^ 210 = v then -R j else 0) =
      -(if R j ^ 210 = v then R j else 0) := by split <;> simp_all
  simp only [a,x,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Rat.cast_one,Rat.cast_neg,neg_one_mul,one_mul,p8,neg,Finset.sum_neg_distrib] at v8
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using v8)

/-- If the first seven powers are different, the two nonzero four-term rows
must have reversed pairing at the first two entries. -/
theorem reverse_pairs {K : Type*} [Field K] (X Y : K) (xn : X ≠ 0) (yn : Y ≠ 0)
    (L R : Fin 4 → K) (ln : ∀ i, L i ≠ 0)
    (inj : Function.Injective (fun i : Fin 7 => X ^ i.val))
    (eq : ∀ v, (∑ i : Fin 4, if X ^ i.val = v then L i else 0) =
        ∑ j : Fin 4, if Y / X ^ j.val = v then R j else 0) :
    L 0 = R 3 ∧ L 1 = R 2 := by
  have xi : Function.Injective (fun i : Fin 4 => X ^ i.val) := by
    intro i j h
    let a : Fin 7 := ⟨i, by omega⟩
    let b : Fin 7 := ⟨j, by omega⟩
    exact Fin.ext (congrArg Fin.val ((inj (show X ^ a.val = X ^ b.val from h) : a = b)))
  have yi : Function.Injective (fun j : Fin 4 => Y / X ^ j.val) := by
    intro i j h
    apply xi
    have cross := (div_eq_div_iff (pow_ne_zero _ xn) (pow_ne_zero _ xn)).mp h
    exact (mul_left_cancel₀ yn cross).symm
  have left (i : Fin 4) :
      (∑ k : Fin 4, if X ^ k.val = X ^ i.val then L k else 0) = L i := by
    simp only [show ∀ k : Fin 4, X ^ k.val = X ^ i.val ↔ k = i
      from fun _ => xi.eq_iff]
    simp
  have meet (i : Fin 4) : ∃ j : Fin 4, Y / X ^ j.val = X ^ i.val := by
    by_contra! no
    have rzero : (∑ j : Fin 4, if Y / X ^ j.val = X ^ i.val then R j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (no j)
    exact ln i ((left i).symm.trans ((eq (X ^ i.val)).trans rzero))
  have matchval (i j : Fin 4) (h : Y / X ^ j.val = X ^ i.val) : L i = R j := by
    rw [← left i, eq, ← h]
    simp only [show ∀ k : Fin 4, Y / X ^ k.val = Y / X ^ j.val ↔ k = j
      from fun _ => yi.eq_iff]
    simp
  obtain ⟨u,hu⟩ := meet 0
  obtain ⟨v,hv⟩ := meet 3
  have e0 : Y = X ^ u.val := by
    simpa using (div_eq_iff (pow_ne_zero _ xn)).mp hu
  have e3 : Y = X ^ (3 + v.val) := by
    simpa [pow_add] using (div_eq_iff (pow_ne_zero _ xn)).mp hv
  let a : Fin 7 := ⟨u.val, by omega⟩
  let b : Fin 7 := ⟨3 + v.val, by omega⟩
  have ij : a = b := inj (show X ^ a.val = X ^ b.val from e0.symm.trans e3)
  have uv : u.val = 3 + v.val := congrArg Fin.val ij
  have last : u.val = 3 := by omega
  have y3 : Y = X ^ 3 := last ▸ e0
  constructor
  · apply matchval
    rw [y3]
    simp [xn]
  · apply matchval
    apply (div_eq_iff (pow_ne_zero _ xn)).mpr
    rw [y3]
    norm_num <;> ring

def leftRow {K : Type*} [Field K] (s A : K) : Fin 4 → K :=
  ![-s,A,-(A^2),A^3]

def rightRow {K : Type*} [Field K] (s A eta : K) : Fin 4 → K :=
  ![-eta/s,eta/A,-eta/A^2,eta/A^3]

/-- The mirror cubic cannot have all seven distinct 210th-power slots.
The common-order inputs only require torsion of the actual row entries. -/
theorem cubic_bound {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n)
    (s A eta : K) (s6 : s^6 = 1) (strict : s ≠ 1) (an : A ≠ 0) (en : eta ≠ 0)
    (lr : ∀ i, (leftRow s A i)^n = 1) (rr : ∀ i, (rightRow s A eta i)^n = 1)
    (physical : (∑ i, leftRow s A i) = ∑ i, rightRow s A eta i) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧ A ^ (210*d) = 1 := by
  classical
  have s210 : s ^ 210 = 1 := by
    calc
      _ = (s ^ 6)^35 := by rw [← pow_mul]
      _ = 1 := by rw [s6,one_pow]
  have sn : s ≠ 0 := by intro e; simpa [e] using s6
  by_contra! no
  let X := A ^ 210
  let Y := eta ^ 210
  have xn : X ≠ 0 := pow_ne_zero _ an
  have yn : Y ≠ 0 := pow_ne_zero _ en
  have sep {i j : ℕ} (le : i < j) (hi : j ≤ 6) : X ^ i ≠ X ^ j := by
    intro eq
    apply no (j-i) (by omega) (by omega)
    rw [pow_mul]
    change X ^ (j - i) = 1
    apply mul_left_cancel₀ (pow_ne_zero i xn)
    rw [← pow_add, show i + (j - i) = j by omega, mul_one, eq]
  have inj : Function.Injective (fun i : Fin 7 => X ^ i.val) := by
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|same|gt
    · exact (sep lt (by omega) e).elim
    · exact same
    · exact (sep gt (by omega) e.symm).elim
  have ltg (i : Fin 4) : (leftRow s A i)^210 = X ^ i.val := by
    fin_cases i <;> norm_num [leftRow,X,s210,←pow_mul]
  have rtg (i : Fin 4) : (rightRow s A eta i)^210 = Y / X ^ i.val := by
    fin_cases i <;> norm_num [rightRow,X,Y,div_pow,s210,←pow_mul]
  have ln (i : Fin 4) : leftRow s A i ≠ 0 := by fin_cases i <;> simp [leftRow,sn,an]
  have e := reverse_pairs X Y xn yn (leftRow s A) (rightRow s A eta) ln inj
    (fun v => by simpa only [ltg,rtg] using rows hn hz _ _ lr rr physical v)
  have h0 : -s = eta / A^3 := e.1
  have h1 : A = -eta / A^2 := e.2
  field_simp [an] at h0 h1
  apply strict
  apply mul_right_cancel₀ (pow_ne_zero 3 an)
  linear_combination -h0-h1

end Erdos132.MannMirror

#print axioms Erdos132.MannMirror.reverse_pairs
#print axioms Erdos132.MannMirror.cubic_bound
