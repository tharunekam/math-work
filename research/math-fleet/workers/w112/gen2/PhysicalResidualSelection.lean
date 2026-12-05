import PhysicalApexPivots

/-! Complete every available through-apex pivot and select only the residual
nonapex chambers. Both coordinate types use the original finite board. -/
namespace W112.PhysicalResidualSelection

open OMA.S_mo_364725 W112.DualShape W112.FinitePhysicalSelection
open W112.PhysicalIncidenceMatrix W112.PhysicalApexPivots
open W112.DualPhysicalSurjectivity (fullDual)

variable {m : ℕ}

abbrev Available (a : Fin m) (Y : Family m) (p : ℕ) (r : Ridge a p) : Prop :=
  insert a r.val ∈ Y

abbrev Missing (a : Fin m) (Y : Family m) (p : ℕ) :=
  {r : Ridge a p // ¬Available a Y p r}

abbrev OffApex (a : Fin m) (Y : Family m) (p : ℕ) :=
  {t : Chamber Y p // a ∉ t.val}

def cone (a : Fin m) (Y : Family m) (p : ℕ) (r : {r // Available a Y p r}) :
    Chamber Y p :=
  ⟨insert a r.val.val,r.property,by rw [Finset.card_insert_of_notMem r.val.property.2,r.val.property.1]⟩

private theorem cone_injective (a : Fin m) (Y : Family m) (p : ℕ) :
    Function.Injective (cone a Y p) := by
  intro i j eq
  have h := congrArg (fun t : Chamber Y p => t.val.erase a) eq
  apply Subtype.ext
  apply Subtype.ext
  simpa [cone,i.val.property.2,j.val.property.2] using h

def completeSelection (a : Fin m) (Y : Family m) (p : ℕ)
    (k : Missing a Y p ↪ OffApex a Y p) : Ridge a p ↪ Chamber Y p where
  toFun r := if h : Available a Y p r then cone a Y p ⟨r,h⟩ else (k ⟨r,h⟩).val
  inj' := by
    intro i j eq
    by_cases hi : Available a Y p i <;> by_cases hj : Available a Y p j
    · rw [dif_pos hi,dif_pos hj] at eq
      exact congrArg Subtype.val (cone_injective a Y p eq)
    · rw [dif_pos hi,dif_neg hj] at eq
      exact False.elim ((k ⟨j,hj⟩).property (eq ▸ Finset.mem_insert_self a i.val))
    · rw [dif_neg hi,dif_pos hj] at eq
      exact False.elim ((k ⟨i,hi⟩).property (eq.symm ▸ Finset.mem_insert_self a j.val))
    · rw [dif_neg hi,dif_neg hj] at eq
      exact congrArg Subtype.val (k.injective (Subtype.ext eq))

def residualMatrix (a : Fin m) (Y : Family m) (p : ℕ) :
    Matrix (Missing a Y p) (OffApex a Y p) ℤ :=
  (matrix a Y p).submatrix Subtype.val Subtype.val

theorem residual_unit_extends {n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (hn : 0<n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (k : Missing a (fullDual X) p ↪ OffApex a (fullDual X) p)
    (unit : IsUnit (((residualMatrix a (fullDual X) p).submatrix id k).det)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  classical
  apply extension_of_prescribed_apex dim hn a cx dx vx
    (completeSelection a (fullDual X) p k) (Available a (fullDual X) p)
  · intro j
    simp [completeSelection,j.property,cone]
  · have eq (j : Missing a (fullDual X) p) :
        completeSelection a (fullDual X) p k j.val = (k j).val := by
      simp [completeSelection,j.property]
    simpa only [eq,residualMatrix,Matrix.submatrix_apply,Matrix.submatrix_submatrix,
      Function.comp_def,id_eq] using unit

end W112.PhysicalResidualSelection
