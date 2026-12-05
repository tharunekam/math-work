import OMAStatements.S_mo_364725

/-! A genuine fifth-index minor on eight vertices, certified by integral
two-sided basis changes. Face and orientation conventions are the original
registered ones. -/
namespace W112.ElevenPhysicalWitness

open OMA.S_mo_364725

set_option maxRecDepth 250000
set_option maxHeartbeats 4000000

abbrev Index := Fin 11
abbrev Square := Matrix Index Index ℤ

def rows : Index → Finset (Fin 8) := ![{0,3,4,7},{1,3,5,7},{2,4,5,7},{3,4,5,7},{1,2,6,7},{0,3,6,7},{1,3,6,7},{0,4,6,7},{2,4,6,7},{1,5,6,7},{2,5,6,7}]
def chambers : Index → Finset (Fin 8) := ![{0,3,4,6,7},{1,2,5,6,7},{1,3,5,6,7},{2,4,5,6,7},{0,3,4,5,7},{1,3,4,5,7},{2,3,4,5,7},{0,1,3,6,7},{1,2,3,6,7},{0,2,4,6,7},{1,2,4,6,7}]

def physical : Square := fun i j => bd (fun s => if s=chambers j then 1 else 0) (rows i)

private def table : Square := ![![-1,0,0,0,-1,0,0,0,0,0,0],![0,0,-1,0,0,1,0,0,0,0,0],![0,0,0,-1,0,0,-1,0,0,0,0],![0,0,0,0,1,1,1,0,0,0,0],![0,1,0,0,0,0,0,0,1,0,1],![1,0,0,0,0,0,0,-1,0,0,0],![0,0,1,0,0,0,0,1,-1,0,0],![-1,0,0,0,0,0,0,0,0,-1,0],![0,0,0,1,0,0,0,0,0,1,1],![0,-1,-1,0,0,0,0,0,0,0,0],![0,1,0,-1,0,0,0,0,0,0,0]]

private def left : Square := ![![-1,0,0,0,0,0,0,0,0,0,0],![0,-1,0,0,0,0,0,0,0,0,0],![0,0,-1,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![1,0,0,1,0,1,0,0,0,0,0],![1,-1,0,1,0,1,-1,0,0,0,0],![0,0,0,0,0,-1,0,-1,0,0,0],![1,-1,1,1,0,-1,-1,-2,1,0,0],![0,0,0,0,-1,-1,-1,-1,0,-1,0],![1,-1,1,1,3,3,3,2,2,4,1]]

private def right : Square := ![![1,0,0,-1,0,1,0,1,0,-1,-1],![0,0,0,0,1,0,0,0,-1,3,3],![0,1,0,0,0,1,-1,-1,1,-2,-3],![0,0,1,0,0,0,-1,-2,1,-1,-2],![0,0,0,1,0,-1,0,-1,0,1,1],![0,0,0,0,0,1,-1,-1,1,-2,-3],![0,0,0,0,0,0,1,2,-1,1,2],![0,0,0,0,0,0,0,1,0,-1,-1],![0,0,0,0,0,0,0,0,1,-3,-4],![0,0,0,0,0,0,0,0,0,1,1],![0,0,0,0,0,0,0,0,0,0,1]]

private def inverseLeft : Square := ![![-1,0,0,0,0,0,0,0,0,0,0],![0,-1,0,0,0,0,0,0,0,0,0],![0,0,-1,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0],![1,0,0,-1,0,1,0,0,0,0,0],![0,1,0,0,0,1,-1,0,0,0,0],![-1,0,0,1,0,-1,0,-1,0,0,0],![0,0,1,0,0,0,-1,-2,1,0,0],![0,-1,0,0,-1,-1,1,1,0,-1,0],![0,0,-1,0,1,0,1,2,-2,4,1]]

private def inverseRight : Square := ![![1,0,0,0,1,0,0,0,0,0,0],![0,0,1,0,0,-1,0,0,0,0,0],![0,0,0,1,0,0,1,0,0,0,0],![0,0,0,0,1,1,1,0,0,0,0],![0,1,0,0,0,0,0,0,1,0,1],![0,0,0,0,0,1,1,-1,0,0,0],![0,0,0,0,0,0,1,-2,1,0,0],![0,0,0,0,0,0,0,1,0,1,0],![0,0,0,0,0,0,0,0,1,3,1],![0,0,0,0,0,0,0,0,0,1,-1],![0,0,0,0,0,0,0,0,0,0,1]]

private def diag : Square := Matrix.diagonal fun i : Index => if i=10 then 5 else 1

theorem face_sizes : (∀ i,(rows i).card=4) ∧ (∀ j,(chambers j).card=5) := by decide

theorem distinct_faces : Function.Injective rows ∧ Function.Injective chambers := by decide

private theorem entries : physical=table := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem certificate :
    left*inverseLeft=1 ∧ inverseLeft*left=1 ∧ right*inverseRight=1 ∧ inverseRight*right=1 ∧
    left*table*right=diag := by
  refine ⟨Matrix.ext ?_,Matrix.ext ?_,Matrix.ext ?_,Matrix.ext ?_,Matrix.ext ?_⟩
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem diag_det : diag.det=5 :=
  Matrix.det_diagonal.trans (by decide)

/-- The magnitude of the registered signed boundary determinant is five. -/
theorem physical_determinant_five : physical.det=5 ∨ physical.det= -5 := by
  obtain ⟨ll,il,rr,ir,smith⟩ := certificate
  have ul : IsUnit left := ⟨⟨left,inverseLeft,ll,il⟩,rfl⟩
  have ur : IsUnit right := ⟨⟨right,inverseRight,rr,ir⟩,rfl⟩
  have h : left.det*table.det*right.det=5 := by
    simpa only [Matrix.det_mul,diag_det] using congrArg Matrix.det smith
  rw [entries]
  rcases Int.isUnit_eq_one_or ((Matrix.isUnit_iff_isUnit_det left).mp ul) with hl | hl <;>
    rcases Int.isUnit_eq_one_or ((Matrix.isUnit_iff_isUnit_det right).mp ur) with hr | hr <;>
    rw [hl,hr] at h <;> omega

end W112.ElevenPhysicalWitness
