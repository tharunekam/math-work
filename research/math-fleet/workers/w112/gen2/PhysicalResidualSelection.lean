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
    change (if h : Available a Y p i then cone a Y p ⟨i,h⟩ else (k ⟨i,h⟩).val) =
      (if h : Available a Y p j then cone a Y p ⟨j,h⟩ else (k ⟨j,h⟩).val) at eq
    by_cases hi : Available a Y p i <;> by_cases hj : Available a Y p j
    · rw [dif_pos hi,dif_pos hj] at eq
      exact congrArg Subtype.val (cone_injective a Y p eq)
    · rw [dif_pos hi,dif_neg hj] at eq
      have inside : a ∈ (cone a Y p ⟨i,hi⟩).val := Finset.mem_insert_self _ _
      rw [eq] at inside
      exact ((k ⟨j,hj⟩).property inside).elim
    · rw [dif_neg hi,dif_pos hj] at eq
      have inside : a ∈ (cone a Y p ⟨j,hj⟩).val := Finset.mem_insert_self _ _
      rw [←eq] at inside
      exact ((k ⟨i,hi⟩).property inside).elim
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
    change insert a j.val.val =
      (if h : Available a (fullDual X) p j.val then cone a (fullDual X) p ⟨j.val,h⟩
        else (k ⟨j.val,h⟩).val).val
    exact congrArg Subtype.val (dif_pos j.property).symm
  · have eq (j : Missing a (fullDual X) p) :
        completeSelection a (fullDual X) p k j.val = (k j).val := by
      change (if h : Available a (fullDual X) p j.val then cone a (fullDual X) p ⟨j.val,h⟩
        else (k ⟨j.val,h⟩).val) = (k j).val
      exact dif_neg j.property
    have matEq : (matrix a (fullDual X) p).submatrix
        (fun i : Missing a (fullDual X) p => i.val)
        (fun j : Missing a (fullDual X) p => completeSelection a (fullDual X) p k j.val) =
        (residualMatrix a (fullDual X) p).submatrix id k := by
      ext i j
      exact congrArg (matrix a (fullDual X) p i.val) (eq j)
    rw [matEq]
    exact unit

private theorem restricted_sum {C : Type*} [Fintype C] (P : C → Prop) [DecidablePred P]
    (g : C → ℤ) (zero : ∀ i, ¬P i → g i=0) :
    (∑ i : Subtype P,g i.val) = ∑ i,g i := by
  classical
  let e := Equiv.sumCompl P
  have vanish (j : {i // ¬P i}) : g j.val=0 := zero j.val j.property
  calc
    _ = (∑ i : Subtype P,g i.val) + ∑ j : {i // ¬P i},g j.val := by simp [vanish]
    _ = ∑ i : Subtype P ⊕ {i // ¬P i},g (e i) := by rw [Fintype.sum_sum_type]; rfl
    _ = ∑ i,g i := e.sum_comp g

theorem through_apex_zero (a : Fin m) (Y : Family m) (p : ℕ)
    (r : Missing a Y p) (t : Chamber Y p) (ha : a ∈ t.val) :
    matrix a Y p r.val t=0 := by
  apply missing_incidence
  intro sub
  have incl : insert a r.val.val ⊆ t.val := Finset.insert_subset ha sub
  have sz : t.val.card ≤ (insert a r.val.val).card := by
    rw [Finset.card_insert_of_notMem r.val.property.2,r.val.property.1,t.property.2]
  have eq := Finset.eq_of_subset_of_card_le incl sz
  apply r.property
  change insert a r.val.val ∈ Y
  rw [eq]
  exact t.property.1

/-- Every missing-row prescription is obtained integrally using just the
actual nonapex simplex columns. -/
theorem residual_surjective {n p : ℕ} {X : Family m} (dim : m=n+(p+1)+2)
    (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X) :
    Function.Surjective (residualMatrix a (fullDual X) p).mulVec := by
  classical
  intro f
  let Y := fullDual X
  let lift (r : Ridge a p) := if h : ¬Available a Y p r then f ⟨r,h⟩ else 0
  obtain ⟨z,hz⟩ := ambient_matrix_surjective dim a cx dx vx ax lift
  refine ⟨fun t => z t.val,?_⟩
  funext r
  have prescribed := congrFun hz r.val
  have val : lift r.val = f r := by
    have hr : ¬Available a Y p r.val := r.property
    change (if h : ¬Available a Y p r.val then f ⟨r.val,h⟩ else 0) = f r
    exact dif_pos hr
  calc
    _ = ∑ t : OffApex a Y p,matrix a Y p r.val t.val * z t.val := rfl
    _ = ∑ t : Chamber Y p,matrix a Y p r.val t * z t := by
      refine restricted_sum (fun t : Chamber Y p => a ∉ t.val)
        (fun t => matrix a Y p r.val t * z t) ?_
      intro t ht
      rw [through_apex_zero a Y p r t (Classical.byContradiction ht),zero_mul]
    _ = f r := prescribed.trans val

end W112.PhysicalResidualSelection
