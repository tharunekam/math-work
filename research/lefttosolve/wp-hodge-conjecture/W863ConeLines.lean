import W863SegreClosed
import W863Macaulay
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A surviving nonzero homogeneous point gives a prime strictly below the
vertex in the coordinate ring. The prime is the kernel of restriction to
the line t ↦ t z. The evaluations at t=0 and t=1 certify containment and
strictness, including when the original homogeneous equations have degree zero. -/

namespace W863ConeLines

open W863Macaulay W863LinearPlanes
open scoped BigOperators

variable {n : ℕ}

noncomputable def restrictLine (z : Coordinates n) : Poly n →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))

theorem eval_line (z : Coordinates n) (t : ℂ) (f : Poly n) :
    (restrictLine z f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : Poly n} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : Coordinates n} (hz : MvPolynomial.eval z f = 0) : restrictLine z f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, W863SegreClosed.eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set (Poly n)) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : Coordinates n) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker (restrictLine z) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

noncomputable def linePrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) : Ideal (Poly n ⧸ I) :=
  RingHom.ker (Ideal.Quotient.lift I (restrictLine z).toRingHom (fun _ hf => along hf))

theorem linePrime_isPrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) : (linePrime I z along).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) (f : Poly n) :
    Ideal.Quotient.mk I f ∈ linePrime I z along ↔ restrictLine z f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal (Poly n)) (z : Coordinates n) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker (restrictLine z)) (m : Ideal (Poly n ⧸ I))
    (vertex : ∀ f : Poly n, Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    linePrime I z along < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

/-- A linear row annihilating z vanishes on the whole line, so its residue
class belongs to the line prime. -/
theorem row_mem_linePrime (I : Ideal (Poly n)) (z : Coordinates n)
    (along : I ≤ RingHom.ker (restrictLine z)) (v : Coordinates n)
    (h : ∑ i, v i * z i = 0) : Ideal.Quotient.mk I (linearForm v) ∈ linePrime I z along :=
  (mk_mem_linePrime I z along _).mpr (line_zero_of_homogeneous (linearForm_homogeneous v)
    ((eval_linearForm v z).trans h))

end W863ConeLines
