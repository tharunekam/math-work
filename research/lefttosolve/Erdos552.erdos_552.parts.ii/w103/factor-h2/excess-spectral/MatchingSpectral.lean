import MatchingCubic
import MatchingOdd
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real spectral theorem for the matching-leave obstruction, with casts
from the original Fin n adjacency calculation to genuine Mathlib matrices. -/
namespace Ramsey552.MatchingSpectral
open EdgePentagons RegularOrders HostDeletion
open scoped BigOperators

private theorem sum_native {n : ℕ} (f : Fin n → ℤ) : sumF f=∑ i,f i := by
  have total (m : ℕ) (g : ℕ → ℤ) : CutIncidence.total m g=∑ i : Fin m,g i.val := by
    induction m with
    | zero => simp [CutIncidence.total]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simpa only [CutIncidence.total,ih,Fin.val_castSucc,Fin.val_last]
  rw [sumF,total]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dif_pos i.isLt]

/-- Rectangular array cast to a real matrix; products and traces agree. -/
private def realMatrix {n : ℕ} (a : LeaveMatrix.Mat n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>(a i j : ℝ)

private theorem mul_cast {n : ℕ} (a b : LeaveMatrix.Mat n) :
    realMatrix (LeaveMatrix.mul a b)=realMatrix a*realMatrix b := by
  ext i j
  change ((sumF (fun u=>a i u*b u j):ℤ):ℝ)=_
  simp only [sum_native,Int.cast_sum,Int.cast_mul,Matrix.mul_apply,realMatrix]

/-- A cubic Hermitian matrix has trace r times an integer signed multiplicity. -/
theorem cubic_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (sym : A.IsHermitian) (r : ℝ)
    (cube : A*(A*A)=(r*r) • A) : ∃z:ℤ, A.trace=(z:ℝ)*r := by
  classical
  let e := Unitary.conjStarAlgAut ℝ _ (star sym.eigenvectorUnitary)
  have diag : e A=Matrix.diagonal sym.eigenvalues := by
    simpa [e,Function.comp_def] using sym.conjStarAlgAut_star_eigenvectorUnitary
  have cc := congrArg e cube
  simp only [map_mul,map_smul,diag,Matrix.diagonal_mul_diagonal] at cc
  have scalar (i : ι) : sym.eigenvalues i*(sym.eigenvalues i*sym.eigenvalues i)=
      r*r*sym.eigenvalues i := by
    have v := congrArg (fun H : Matrix ι ι ℝ=>H i i) cc
    simpa [Matrix.diagonal_apply] using v
  let sign := fun i : ι=>if sym.eigenvalues i=0 then (0:ℤ)
    else if sym.eigenvalues i=r then 1 else -1
  have each (i : ι) : sym.eigenvalues i=(sign i : ℝ)*r := by
    have prod : sym.eigenvalues i*(sym.eigenvalues i-r)*(sym.eigenvalues i+r)=0 := by
      nlinarith [scalar i]
    by_cases zero : sym.eigenvalues i=0
    · simp [sign,zero]
    · by_cases pos : sym.eigenvalues i=r
      · simp only [sign,if_neg zero,if_pos pos,Int.cast_one,one_mul]
        exact pos
      · have neg : sym.eigenvalues i= -r := by
          rcases mul_eq_zero.mp prod with first|last
          · rcases mul_eq_zero.mp first with first|second
            · contradiction
            · exact (pos (sub_eq_zero.mp second)).elim
          · linarith
        simp only [sign,if_neg zero,if_neg pos,Int.cast_neg,Int.cast_one,neg_one_mul]
        exact neg
  refine ⟨∑ i,sign i,?_⟩
  rw [sym.trace_eq_sum_eigenvalues,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>each i)

/-- The matching-coordinate polynomial excludes every even degree at least eight.
No quotient, labeled matching, or spectral data is assumed in the graph theorem. -/
theorem excluded {n k : ℕ} (G : Graph (Fin n)) (reg : Degree G k)
    (size : n+k=k*k+2) (even : k%2=0) (large : 7≤k) : False := by
  classical
  obtain ⟨mate,matchL⟩ := MatchingOrder.exists_matching G reg size
  let a := MatchingCubic.centered G k mate
  let A := realMatrix a
  have sym : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change star ((a j i:ℤ):ℝ)=((a i j:ℤ):ℝ)
    rw [star_trivial,MatchingCubic.symmetric reg matchL j i]
  have tr : A.trace= -2*(n:ℝ)*k := by
    have trI := MatchingCubic.trace reg matchL even
    rw [sum_native] at trI
    change (∑ i, ((a i i:ℤ):ℝ))=_
    exact_mod_cast trI
  let q : ℝ := Real.sqrt ((k:ℝ)-2)
  have kl : (7:ℝ)≤(k:ℝ) := by exact_mod_cast large
  have qq : q^2=(k:ℝ)-2 := Real.sq_sqrt (by linarith)
  have cu : A*(A*A)=(2*(n:ℝ)*q*(2*n*q)) • A := by
    change realMatrix a*(realMatrix a*realMatrix a)=_
    rw [←mul_cast,←mul_cast]
    ext i j
    have cast := congrArg (fun x : ℤ=>(x:ℝ)) (MatchingCubic.cubic reg matchL i j)
    change ((LeaveMatrix.mul a (LeaveMatrix.mul a a) i j:ℤ):ℝ)=
      2*(n:ℝ)*q*(2*n*q)*((a i j:ℤ):ℝ)
    push_cast at cast
    calc
      _=4*(n:ℝ)*n*((k:ℝ)-2)*((a i j:ℤ):ℝ) := cast
      _ = _ := by rw [←qq];ring
  obtain ⟨z,eq⟩ := cubic_trace A sym (2*n*q) cu
  rw [tr] at eq
  have kn : k≤k*k := by simpa using Nat.mul_le_mul_left k (show 1≤k by omega)
  have positive : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have rel : (2*(n:ℝ))*(-(k:ℝ))=(2*(n:ℝ))*((z:ℝ)*q) := by nlinarith only [eq]
  have cancel := mul_left_cancel₀ (show 2*(n:ℝ)≠0 by positivity) rel
  have sq : ((k:ℝ)-2+2)*((k:ℝ)-2+2)=((k:ℝ)-2)*((z:ℝ)*(z:ℝ)) := by
    calc
      _ = (-(k:ℝ))^2 := by ring
      _ = ((z:ℝ)*q)^2 := by rw [cancel]
      _ = _ := by rw [mul_pow,qq];ring
  apply PerfectLeave.no_trace_square ((k:ℤ)-2) z (by omega)
  exact_mod_cast sq

theorem except_six {n k : ℕ} (G : Graph (Fin n)) (reg : Degree G k)
    (size : n+k=k*k+2) (large : 1<k) (six : k≠6) : False := by
  by_cases mult : k%6=0
  · exact excluded G reg size (by omega) (by omega)
  · exact MatchingOdd.excluded_mod_six G reg size large mult

#print axioms except_six
#print axioms cubic_trace
#print axioms excluded
end Ramsey552.MatchingSpectral
