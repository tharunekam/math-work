import PhysicalMinorDivisors

/-! A descent test on actual one-chamber replacements; keeping columns on
the original board at each step yields an integral physical unit. -/
namespace W112.PhysicalIndexDescent

open W112.PhysicalMinorDivisors
open OMA.S_mo_364725 W112.DualShape W112.FinitePhysicalSelection
open W112.PhysicalIncidenceMatrix
open W112.DualPhysicalSurjectivity (fullDual)

variable {R C : Type*}

private theorem signs_of_abs_one (z : ℤ) (h : z.natAbs=1) : z=1 ∨ z= -1 := by
  cases z with
  | ofNat n =>
    change n=1 at h
    subst n
    exact Or.inl rfl
  | negSucc n =>
    change n+1=1 at h
    have hn : n=0 := by omega
    subst n
    exact Or.inr rfl

private theorem injective_of_nonzero [Fintype R] [DecidableEq R] (A : Matrix R C ℤ)
    (f : R → C) (nz : (A.submatrix id f).det ≠ 0) : Function.Injective f := by
  intro i j h
  by_contra diff
  apply nz
  apply Matrix.det_zero_of_column_eq diff
  intro v
  change A v (f i) = A v (f j)
  rw [h]

def Descent [Fintype R] [DecidableEq R] (A : Matrix R C ℤ) : Prop :=
  ∀ k : R ↪ C, 1 < (A.submatrix id k).det.natAbs →
    ∃ (t : C) (j : R),
      0 < (A.submatrix id (Function.update (k : R → C) j t)).det.natAbs ∧
        (A.submatrix id (Function.update (k : R → C) j t)).det.natAbs < (A.submatrix id k).det.natAbs

theorem unit_of_descent [Fintype R] [DecidableEq R] [Fintype C] (A : Matrix R C ℤ)
    (onto : Function.Surjective A.mulVec) (step : Descent A) :
    ∃ k : R ↪ C, (A.submatrix id k).det=1 ∨ (A.submatrix id k).det= -1 := by
  classical
  have solve (n : ℕ) : ∀ k : R ↪ C, (A.submatrix id k).det.natAbs=n → 0<n →
      ∃ u : R ↪ C,(A.submatrix id u).det=1 ∨ (A.submatrix id u).det= -1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k index pos
      by_cases one : n=1
      · exact ⟨k,signs_of_abs_one _ (index.trans one)⟩
      · have large : 1<(A.submatrix id k).det.natAbs := by omega
        obtain ⟨t,j,positive,lower⟩ := step k large
        let f := Function.update (k : R → C) j t
        have nz : (A.submatrix id f).det ≠ 0 := by
          intro zero
          change 0 < (A.submatrix id f).det.natAbs at positive
          rw [zero] at positive
          exact (Nat.lt_irrefl 0) positive
        let u : R ↪ C := ⟨f,injective_of_nonzero A f nz⟩
        exact ih (A.submatrix id f).det.natAbs (lower.trans_eq index) u rfl positive
  obtain ⟨k,nd⟩ := minor_avoiding_divisor A onto 0 (by norm_num)
  have nz : (A.submatrix id k).det≠0 := by
    intro zero
    apply nd
    rw [zero]
  apply solve _ k rfl
  exact Int.natAbs_pos.mpr nz

theorem extension_of_descent {m n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (hn : 0<n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v}∈X) (ax : Acyclic X) (step : Descent (matrix a (fullDual X) p)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s ∈ Y := by
  exact (board_extension_iff_ambient dim hn a cx dx vx).mpr
    (unit_of_descent _ (ambient_matrix_surjective dim a cx dx vx ax) step)

end W112.PhysicalIndexDescent
