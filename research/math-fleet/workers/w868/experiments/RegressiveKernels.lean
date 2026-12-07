import W868Draft.TriangleSplitting

set_option autoImplicit false
set_option warningAsError true

namespace W868.RegressiveKernels

open Filter

variable {I : Type*}

/-- Recursively give a point the opposite bit from its chosen ultrafilter
on predecessors. The same set works at every point where that kernel is regressive. -/
theorem diagonal_set {r : I → I → Prop} (wf : WellFounded r) (Q : I → Ultrafilter I) :
    ∃ A : Set I, ∀ z, {x | r x z} ∈ Q z → (z ∈ A ↔ A ∉ Q z) := by
  classical
  let step (z : I) (prev : ∀ x, r x z → Prop) : Prop :=
    {x | ∃ h : r x z, prev x h} ∉ Q z
  let A : Set I := {z | wf.fix (C := fun _ : I => Prop) step z}
  refine ⟨A, ?_⟩
  intro z before
  have recEq : (z ∈ A) ↔ ({x | ∃ _h : r x z, x ∈ A} ∉ Q z) :=
    Iff.of_eq (wf.fix_eq (C := fun _ : I => Prop) step z)
  have eqSet : {x | ∃ _h : r x z, x ∈ A} = {x | r x z} ∩ A := by
    ext x
    exact ⟨fun ⟨h,ha⟩ => ⟨h,ha⟩, fun ⟨h,ha⟩ => ⟨h,ha⟩⟩
  rw [recEq, eqSet]
  exact not_congr ⟨fun h => mem_of_superset h Set.inter_subset_right, fun h => inter_mem before h⟩

/-- No stationary ultrafilter exists for an almost surely regressive ultrafilter kernel. -/
theorem no_stationary_kernel {r : I → I → Prop} (wf : WellFounded r)
    (P : Ultrafilter I) (Q : I → Ultrafilter I)
    (regressive : {z | {x | r x z} ∈ Q z} ∈ P) :
    ¬ ∀ A : Set I, A ∈ P ↔ {z | A ∈ Q z} ∈ P := by
  classical
  obtain ⟨A,flip⟩ := diagonal_set wf Q
  intro same
  by_cases h : A ∈ P
  · obtain ⟨z,good,za,qa⟩ := Filter.nonempty_of_mem (inter_mem regressive (inter_mem h ((same A).mp h)))
    exact (flip z good).mp za qa
  · have noMix : {z | A ∈ Q z} ∉ P := fun u => h ((same A).mpr u)
    obtain ⟨z,good,za,qa⟩ := Filter.nonempty_of_mem (inter_mem regressive
      (inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr h) (Ultrafilter.compl_mem_iff_notMem.mpr noMix)))
    exact za ((flip z good).mpr qa)

open W868.TriangleSplitting

variable [LinearOrder I]

/-- A common triangle filter gives identical first and last vertex marginals. -/
theorem equal_endpoint_marginals (G : SimpleGraph I) (U : Ultrafilter (I × I × I))
    (all : ∀ p q : I → I → ℕ, agreement G p q ∈ U) (A : Set I) :
    {t : I × I × I | t.1 ∈ A} ∈ U ↔ {t : I × I × I | t.2.2 ∈ A} ∈ U := by
  classical
  let bit (x : I) : ℕ := if x ∈ A then 1 else 0
  have detects (x : I) : bit x = 1 ↔ x ∈ A := by
    by_cases h : x ∈ A <;> simp [bit,h]
  have aligned : {t : I × I × I | t.1 ∈ A ↔ t.2.2 ∈ A} ∈ U := by
    apply mem_of_superset (all (fun _ y => bit y) (fun _ x => bit x))
    rintro ⟨x,y,z⟩ ⟨_,_,_,_,_,left,right⟩
    change x ∈ A ↔ z ∈ A
    change bit x = bit y at right
    change bit y = bit z at left
    rw [← detects x, ← detects z, right.trans left]
  constructor
  · intro h
    exact mem_of_superset (inter_mem aligned h) (fun _ t => t.1.mp t.2)
  · intro h
    exact mem_of_superset (inter_mem aligned h) (fun _ t => t.1.mpr t.2)

/-- An ultrafilter witnessing all endpoint tests cannot be any sum of
proper pair ultrafilters over the greatest vertex of a well-ordered graph. -/
theorem no_maximum_disintegration (wf : WellFounded ((· < ·) : I → I → Prop))
    (G : SimpleGraph I) (U : Ultrafilter (I × I × I))
    (all : ∀ p q : I → I → ℕ, agreement G p q ∈ U)
    (P : Ultrafilter I) (K : I → Ultrafilter (I × I)) :
    ¬ ∀ A : Set (I × I × I), A ∈ U ↔
      {z | {p : I × I | (p.1,p.2,z) ∈ A} ∈ K z} ∈ P := by
  classical
  intro mixture
  let Q (z : I) : Ultrafilter I := Ultrafilter.map Prod.fst (K z)
  have lower : {t : I × I × I | t.1 < t.2.2} ∈ U := by
    apply mem_of_superset (all (fun _ _ => 0) (fun _ _ => 0))
    rintro ⟨x,y,z⟩ ⟨xy,yz,_⟩
    exact xy.trans yz
  have regressive : {z | {x | x < z} ∈ Q z} ∈ P :=
    (mixture {t | t.1 < t.2.2}).mp lower
  apply no_stationary_kernel wf P Q regressive
  intro A
  have outer : {t : I × I × I | t.2.2 ∈ A} ∈ U ↔ A ∈ P := by
    rw [mixture]
    change {z : I | {_p : I × I | z ∈ A} ∈ K z} ∈ P ↔ A ∈ P
    have h : {z : I | {_p : I × I | z ∈ A} ∈ K z} = A := by
      ext z
      by_cases hz : z ∈ A
      · simpa [hz] using (show (Set.univ : Set (I × I)) ∈ K z from Filter.univ_mem)
      · simp [hz]
    rw [h]
  exact outer.symm.trans ((equal_endpoint_marginals G U all A).symm.trans
    (mixture {t | t.1 ∈ A}))

end W868.RegressiveKernels

#print axioms W868.RegressiveKernels.diagonal_set
#print axioms W868.RegressiveKernels.no_stationary_kernel
#print axioms W868.RegressiveKernels.equal_endpoint_marginals
#print axioms W868.RegressiveKernels.no_maximum_disintegration
