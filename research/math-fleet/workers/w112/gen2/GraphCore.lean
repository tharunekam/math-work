import StoppingFamilies

/-! A nonempty stopping subfamily of missing ridges with a common codimension-two
face would contain a graph cut. Such a cut contradicts the actual integral
chain filling in a complex with a complete lower layer. -/
namespace W112.GraphCore
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- A binary lower cochain detecting one physical ridge must also detect an
old ridge, by filling the boundary of that ridge with the integral old chains. -/
theorem detect_old_ridge {m p : ℕ} {X : Family m} (hp : 2 ≤ p) (ac : Acyclic X)
    (lower : ∀ s : Face m, s.card=p-1 → s∈X) (z : Face m → ZMod 2)
    {e : Face m} (de : e.card=p) (detect : (∑ v∈e,z (e.erase v))≠0) :
    ∃ s∈X, s.card=p ∧ (∑ v∈s,z (s.erase v))≠0 := by
  classical
  by_contra none
  let b : Face m → ℤ := fun s => if e=s then 1 else 0
  have chain : IsChain X (p-2) (bd b) := by
    intro t ht
    have dt := (bd_unit_support ht).2
    exact ⟨lower t (by omega),by omega⟩
  obtain ⟨d,hd,fill⟩ := ac (p-2) (bd b) chain (bd_bd b)
  have pair : (∑ t : Face m,z t*(bd d t : ZMod 2)) =
      ∑ t : Face m,z t*(bd b t : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [fill]
  rw [pair_boundary, pair_boundary] at pair
  have left : (∑ s : Face m,(∑ v∈s,z (s.erase v))*(d s : ZMod 2))=0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases nz : d s=0
    · simp [nz]
    · obtain ⟨hs,ds⟩ := hd s nz
      have zero : (∑ v∈s,z (s.erase v))=0 := by
        by_contra ne
        exact none ⟨s,hs,by omega,ne⟩
      simp [zero]
  have right : (∑ s : Face m,(∑ v∈s,z (s.erase v))*(b s : ZMod 2)) = ∑v∈e,z (e.erase v) := by
    rw [Finset.sum_eq_single e]
    · simp [b]
    · intro s _ ne
      simp [b,ne.symm]
    · simp
  rw [left,right] at pair
  exact detect pair.symm

private theorem two_vertices {m p : ℕ} {F s : Face m} (df : F.card+2=p)
    (ds : s.card=p) (fs : F⊆s) :
    ∃ u v : Fin m, u≠v ∧ u∉F ∧ v∉F ∧ s=insert u (insert v F) := by
  classical
  have two : (s \ F).card=2 := by rw [Finset.card_sdiff_of_subset fs,ds];omega
  obtain ⟨u,v,uv,eq⟩ := Finset.card_eq_two.mp two
  have hu : u∈s \ F := eq ▸ Finset.mem_insert_self _ _
  have hv : v∈s \ F := by rw [eq];simp
  obtain ⟨us,uf⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨vs,vf⟩ := Finset.mem_sdiff.mp hv
  refine ⟨u,v,uv,uf,vf,Finset.Subset.antisymm ?_ (Finset.insert_subset us (Finset.insert_subset vs fs))⟩
  intro y hy
  by_cases yf : y∈F
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem yf)
  · have h := Finset.mem_sdiff.mpr ⟨hy,yf⟩
    rw [eq] at h
    rcases Finset.mem_insert.mp h with hu | hv
    · exact Finset.mem_insert.mpr (Or.inl hu)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hv)))

private noncomputable def cutCochain {m : ℕ} (F P : Face m) (t : Face m) : ZMod 2 :=
  if t∈P.image (fun v => insert v F) then 1 else 0

private theorem cut_value {m : ℕ} (F P : Face m) {v : Fin m} (vf : v∉F) :
    cutCochain F P (insert v F)=(if v∈P then 1 else 0) := by
  classical
  have yes : insert v F∈P.image (fun u => insert u F) ↔ v∈P := by
    constructor
    · intro h
      obtain ⟨u,up,eq⟩ := Finset.mem_image.mp h
      have vu : v∈insert u F := eq.symm ▸ Finset.mem_insert_self v F
      exact (Finset.mem_insert.mp vu).resolve_right vf ▸ up
    · intro vp
      exact Finset.mem_image.mpr ⟨v,vp,rfl⟩
  simp only [cutCochain,yes]

private theorem cut_edge {m : ℕ} (F P : Face m) {u v : Fin m}
    (uf : u∉F) (vf : v∉F) (uv : u≠v) :
    (∑ x∈insert u (insert v F),cutCochain F P ((insert u (insert v F)).erase x)) =
      (if v∈P then 1 else 0)+(if u∈P then 1 else 0) := by
  classical
  have uf' : u∉insert v F := by simp [uv,uf]
  have vf' : v∉insert u F := by simp [uv.symm,vf]
  have ev : (insert u (insert v F)).erase v=insert u F := by
    rw [Finset.insert_comm,Finset.erase_insert vf']
  have zero : (∑ x∈F,cutCochain F P ((insert u (insert v F)).erase x))=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have no : (insert u (insert v F)).erase x ∉ P.image (fun i => insert i F) := by
      intro h
      obtain ⟨i,_,ei⟩ := Finset.mem_image.mp h
      exact (Finset.notMem_erase x _) (ei ▸ Finset.mem_insert_of_mem (a:=i) hx)
    simp [cutCochain,no]
  rw [Finset.sum_insert uf',Finset.sum_insert vf,Finset.erase_insert uf',ev,zero,
    add_zero,cut_value F P vf,cut_value F P uf]

private theorem detects_core {m : ℕ} (F P s : Face m)
    (detect : (∑x∈s,cutCochain F P (s.erase x))≠0) : F⊆s := by
  classical
  by_contra ns
  apply detect
  apply Finset.sum_eq_zero
  intro x _
  have no : s.erase x∉P.image (fun i => insert i F) := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact ns ((Finset.subset_insert i F).trans (eq ▸ Finset.erase_subset x s))
  simp [cutCochain,no]

end W112.GraphCore
