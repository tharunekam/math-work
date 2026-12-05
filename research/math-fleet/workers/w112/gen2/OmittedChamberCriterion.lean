import PhysicalColumnRelations
import PhysicalMinorDivisors

/-! Integral cancellation on the omitted physical chambers is equivalent
to selecting the retained chambers as a basis. -/
namespace W112.OmittedChamberCriterion

open OMA.S_mo_364725 W112.DualShape W112.FinitePhysicalSelection
open W112.PhysicalIncidenceMatrix W112.PhysicalColumnRelations
open W112.DualPhysicalSurjectivity (fullDual)

variable {R C H : Type*}

def PrescribesOmitted [Fintype H] (D : Matrix C H ℤ) (k : R ↪ C) : Prop :=
  ∀ f : C → ℤ, ∃ z, ∀ t : C, t ∉ Set.range k → D.mulVec z t=f t

theorem selected_sum {I : Type*} [Fintype R] [Fintype C] (A : Matrix I C ℤ)
    (k : R ↪ C) (v : C → ℤ) (zero : ∀ t, t∉Set.range k → v t=0) :
    (A.submatrix id k).mulVec (fun i => v (k i))=A.mulVec v := by
  classical
  funext r
  change (∑ i : R,A r (k i)*v (k i))=∑ t : C,A r t*v t
  calc
    _ = ∑ t ∈ Finset.univ.image k,A r t*v t := by
      rw [Finset.sum_image (fun _ _ _ _ h => k.injective h)]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro t _ out
      have missing : t ∉ Set.range k := by
        rintro ⟨i,rfl⟩
        exact out (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [zero t missing,mul_zero])

/-- Extend coefficients on an actual embedded column family by zero. -/
theorem lift_selected {I : Type*} [Fintype R] [Fintype C] (A : Matrix I C ℤ)
    (k : R ↪ C) (x : R → ℤ) :
    ∃ v : C → ℤ, (∀ t,t∉Set.range k → v t=0) ∧
      A.mulVec v=(A.submatrix id k).mulVec x := by
  classical
  let v (t : C) := if h : t∈Set.range k then x (Classical.choose h) else 0
  have on (i : R) : v (k i)=x i := by
    have mem : k i ∈ Set.range k := ⟨i,rfl⟩
    have eq : Classical.choose mem=i := k.injective (Classical.choose_spec mem)
    unfold v
    rw [dif_pos mem, eq]
  have off (t : C) (absent : t∉Set.range k) : v t=0 := by
    unfold v
    exact dif_neg absent
  refine ⟨v,off,?_⟩
  rw [←selected_sum A k v off,show (fun i => v (k i))=x from funext on]

theorem square_unit_iff_omitted [Fintype R] [Fintype C] [Fintype H] [DecidableEq R]
    (A : Matrix R C ℤ) (D : Matrix C H ℤ) (onto : Function.Surjective A.mulVec)
    (exactness : ∀ v : C → ℤ,A.mulVec v=0 ↔ ∃ z,D.mulVec z=v) (k : R ↪ C) :
    IsUnit (A.submatrix id k).det ↔ PrescribesOmitted D k := by
  classical
  rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro selected f
    obtain ⟨x,hx⟩ := selected (A.mulVec f)
    obtain ⟨v,off,extend⟩ := lift_selected A k x
    have value : A.mulVec v=A.mulVec f := extend.trans hx
    have kernel : A.mulVec (f-v)=0 := by rw [Matrix.mulVec_sub,value,sub_self]
    obtain ⟨z,hz⟩ := (exactness _).mp kernel
    refine ⟨z,fun t ht => ?_⟩
    rw [hz,Pi.sub_apply,off t ht,sub_zero]
  · intro prescribe b
    obtain ⟨v,hv⟩ := onto b
    obtain ⟨z,hz⟩ := prescribe v
    let w := v-D.mulVec z
    have off (t : C) (ht : t∉Set.range k) : w t=0 := by
      change v t-D.mulVec z t=0
      rw [hz t ht,sub_self]
    have kernel : A.mulVec (D.mulVec z)=0 := (exactness _).mpr ⟨z,rfl⟩
    refine ⟨fun i => w (k i),?_⟩
    rw [selected_sum A k w off]
    change A.mulVec (v-D.mulVec z)=b
    rw [Matrix.mulVec_sub,kernel,sub_zero,hv]

theorem extension_iff_omitted {m n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (hn : 0<n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X) :
    (∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s ∈ Y) ↔
      ∃ k : Ridge a p ↪ Chamber (fullDual X) p, PrescribesOmitted (nextMatrix (fullDual X) p) k := by
  rw [W112.PhysicalMinorDivisors.board_extension_iff_ambient dim hn a cx dx vx]
  have criterion := square_unit_iff_omitted (matrix a (fullDual X) p) (nextMatrix (fullDual X) p)
    (ambient_matrix_surjective dim a cx dx vx ax) (ambient_relations dim a cx dx vx ax)
  constructor
  · rintro ⟨k,h|h⟩
    · exact ⟨k,(criterion k).mp (by rw [h]; exact isUnit_one)⟩
    · exact ⟨k,(criterion k).mp (by rw [h]; exact isUnit_one.neg)⟩
  · rintro ⟨k,ok⟩
    exact ⟨k,Int.isUnit_eq_one_or ((criterion k).mpr ok)⟩

end W112.OmittedChamberCriterion
