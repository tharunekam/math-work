import OMAStatements.S_mo_364725

/-! A surjective physical restriction on seven vertices for which every choice
of twelve columns has a proper image. The ground, boundary signs, coordinates
and right inverse are explicit. -/
namespace W112.SharpRankTwelve

open OMA.S_mo_364725

abbrev Row := Fin 12
abbrev Col := Fin 13
abbrev Face := Finset (Fin 7)

def rows : Row → Face := ![{0, 2, 3}, {0, 1, 5}, {0, 3, 5}, {0, 4, 5}, {2, 4, 5}, {0, 1, 6}, {0, 2, 6}, {1, 3, 6}, {1, 4, 6}, {2, 4, 6}, {2, 5, 6}, {3, 5, 6}]
def chambers : Col → Face := ![{0, 2, 3, 5}, {0, 1, 3, 5}, {0, 1, 5, 6}, {0, 1, 2, 6}, {0, 2, 3, 6}, {2, 4, 5, 6}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 4, 6}, {1, 3, 4, 6}, {0, 3, 5, 6}, {1, 3, 5, 6}, {2, 3, 5, 6}]
def physical : Matrix Row Col ℤ := fun i j =>
  bd (fun t => if t = chambers j then 1 else 0) (rows i)

private def table : Matrix Row Col ℤ :=
  ![![-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]

private def rightInverse : Matrix Col Row ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1],
    ![2, 2, 1, 1, 1, 2, 2, -1, -1, -1, 1, 1],
    ![2, 1, 1, 1, 1, 2, 2, -1, -1, -1, 1, 1],
    ![-2, -1, -1, -1, -1, -1, -2, 1, 1, 1, -1, -1],
    ![-2, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1],
    ![-1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1],
    ![-1, -1, -1, -1, 0, -1, -1, 1, 1, 1, -1, -1],
    ![1, 1, 1, 0, 0, 1, 1, -1, -1, -1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, -1, -1, 0, 1, 1],
    ![-1, -1, -1, -1, -1, -1, -1, 1, 0, 0, -1, -1],
    ![-2, -2, -2, -2, -2, -2, -2, 1, 1, 1, -1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 1]]

private def modulus (j : Col) : ℤ := if j.val < 5 then 3 else 2

theorem genuine_faces : (∀ i, (rows i).card = 3) ∧
    (∀ j, (chambers j).card = 4) ∧ Function.Injective rows ∧ Function.Injective chambers := by
  decide

private theorem entries : physical = table := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem right_inverse : physical * rightInverse = 1 := by
  rw [entries]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem physical_surjective : Function.Surjective physical.mulVec := by
  intro x
  refine ⟨rightInverse.mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, right_inverse, Matrix.one_mulVec]

private theorem off_diagonal (j k : Col) (h : k ≠ j) :
    modulus j ∣ (rightInverse * physical) j k := by
  rw [entries]
  have tab : ∀ (r c : Col), c = r ∨ modulus r ∣ (rightInverse * table) r c := by
    intro r c
    fin_cases r <;> fin_cases c <;> decide
  exact (tab j k).resolve_left h

private theorem diagonal (j : Col) : ¬modulus j ∣ (rightInverse * physical) j j := by
  rw [entries]
  fin_cases j <;> decide

/-- Omitting any original chamber prevents representation of that chamber's
boundary, even when the chosen list has repetitions or arbitrary integral weights. -/
theorem omitted_boundary_not_spanned {I : Type*} [Fintype I] (k : I → Col)
    (j : Col) (omitted : ∀ i, k i ≠ j) (x : I → ℤ) :
    (physical.submatrix id k).mulVec x ≠ fun i => physical i j := by
  intro equal
  have h := congrFun (congrArg rightInverse.mulVec equal) j
  rw [Matrix.mulVec_mulVec] at h
  change (∑ t : I, (rightInverse * physical) j (k t) * x t) = (rightInverse * physical) j j at h
  have divisible : modulus j ∣ ∑ t : I, (rightInverse * physical) j (k t) * x t :=
    Finset.dvd_sum fun t _ => dvd_mul_of_dvd_left (off_diagonal j (k t) (omitted t)) _
  rw [h] at divisible
  exact diagonal j divisible

/-- No twelve actual columns generate the integral image of this signed
tetrahedron boundary restriction, although the full image is all twelve coordinates. -/
theorem no_twelve_columns (k : Row → Col) : ¬Function.Surjective (physical.submatrix id k).mulVec := by
  classical
  have missing : ∃ j : Col, ∀ i : Row, k i ≠ j := by
    by_contra! lookup
    have impossible := Fintype.card_le_of_surjective k lookup
    norm_num [Row, Col] at impossible
  obtain ⟨j, omitted⟩ := missing
  intro onto
  obtain ⟨x, hx⟩ := onto (fun i => physical i j)
  exact omitted_boundary_not_spanned k j omitted x hx

theorem strict_rank_twelve_example :
    Function.Surjective physical.mulVec ∧ ∀ k : Row → Col, ¬Function.Surjective (physical.submatrix id k).mulVec :=
  ⟨physical_surjective, no_twelve_columns⟩

/-- Primitive signed circuit, in the displayed chamber order. -/
def relation : Col → ℤ := ![-3, -3, -3, 3, 3, 2, 2, -2, -2, 2, 4, -2, -2]

private def dualWeight (k : Col) : ℤ := if k = 0 ∨ k = 5 then -1 else 0
private def outer : Matrix Col Col ℤ := fun j k => relation j * dualWeight k

private theorem projection : rightInverse * physical + outer = 1 := by
  rw [entries]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem relation_zero : physical.mulVec relation = 0 := by
  rw [entries]
  funext i
  fin_cases i <;> decide

theorem integral_kernel (x : Col → ℤ) :
    physical.mulVec x = 0 ↔ ∃ n : ℤ, x = fun i => relation i * n := by
  constructor
  · intro hx
    have h : (rightInverse * physical + outer).mulVec x = x := by
      rw [projection, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, zero_add] at h
    refine ⟨∑ k, dualWeight k * x k, ?_⟩
    funext j
    calc
      x j = (outer.mulVec x) j := congrFun h.symm j
      _ = relation j * ∑ k, dualWeight k * x k := by
        change (∑ k, (relation j * dualWeight k) * x k) = _
        rw [Finset.mul_sum]
        simp only [mul_assoc]
  · rintro ⟨n, rfl⟩
    funext i
    have h : (∑ j, physical i j * relation j) = 0 := congrFun relation_zero i
    calc
      (∑ j, physical i j * (relation j * n)) = (∑ j, physical i j * relation j) * n := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul]

/-- This obstruction cannot be generated by a consecutive simplex boundary.
Every kernel vector whose coordinates are all bounded by one vanishes. -/
theorem signed_kernel_trivial (x : Col → ℤ) (zero : physical.mulVec x = 0)
    (bound : ∀ j, -1 ≤ x j ∧ x j ≤ 1) : x = 0 := by
  obtain ⟨n, hn⟩ := (integral_kernel x).mp zero
  have h := bound 0
  rw [hn] at h
  change -1 ≤ (-3 : ℤ) * n ∧ (-3 : ℤ) * n ≤ 1 at h
  have eq : n = 0 := by omega
  rw [hn, eq]
  funext j
  exact mul_zero _

theorem no_signed_generators {I : Type*} [Fintype I] (D : Matrix Col I ℤ)
    (bound : ∀ i j, -1 ≤ D i j ∧ D i j ≤ 1)
    (chain : ∀ j, physical.mulVec (fun i => D i j) = 0) :
    ¬∃ y, D.mulVec y = relation := by
  have dz : D = 0 := by
    ext i j
    exact congrFun (signed_kernel_trivial (fun k => D k j) (chain j) (fun k => bound k j)) i
  rintro ⟨y, hy⟩
  rw [dz, Matrix.zero_mulVec] at hy
  have h := congrFun hy (0 : Col)
  change (0 : ℤ) = -3 at h
  omega

end W112.SharpRankTwelve
