import Regular14EqualityPhysical

namespace Erdos132.RegularFourteenEqualityClassification

open RegularFourteenOffsets RegularFourteenRows RegularFourteenPhysicalRows RegularFourteenSingleOrbit
open RegularFourteenNineteen RegularFourteenObservedLine RegularFourteenEqualityOrder
open RegularFourteenEqualityPhysical
open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open scoped Classical

private theorem units_inside (v : Bool) (b : ℝ) (unit : b^2=1) :
    grid 14∪orbit v b⊆grid 28 := by
  have base := RegularFourteenSharpCardinality.regular28.2.2
  have ep : (axis v)^28=1 := by
    unfold axis
    rw [←pow_mul,Nat.mul_comm _ 28,pow_mul,prim28.pow_eq_one,one_pow]
  have bp : (b:ℂ)^28=1 := by
    have e : (b:ℂ)^2=1 := by exact_mod_cast unit
    rw [show (28:ℕ)=2*14 by decide,pow_mul,e,one_pow]
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · exact base h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  exact (mem_grid (by decide : 0<28)).mpr (by
    simp only [mul_pow,ep,(mem_grid (by decide : 0<28)).mp (base hu),bp,one_mul])

theorem classification (A : Finset ℂ) (core : grid 14⊆A) (cap : (chords A).card≤14)
    (size : A.card=18) (outside : ¬A⊆grid 28) :
    ∃b : ℝ,∃i j k : Fin 14, i<j ∧ j<k ∧ (∃s : Fin 3,
      normal (i.val,j.val,k.val)=modelKey s ∧ b^2=(modelRadii s)^2) ∧
    A=insert 0 (grid 14∪({i,j,k} : Finset (Fin 14)).image (fun u => direction false u.val*(b:ℂ))) := by
  classical
  have gsize : (grid 14).card=14 := prim14.card_nthRootsFinset
  obtain ⟨z,za,zn,zo⟩ : ∃z∈A,z≠0 ∧ z∉grid 14 := by
    by_contra none
    have sub : A⊆insert 0 (grid 14) := by
      intro z za
      by_cases zero : z=0
      · exact Finset.mem_insert.mpr (Or.inl zero)
      · exact Finset.mem_insert_of_mem (by by_contra zo;exact none ⟨z,za,zero,zo⟩)
    have lim := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  obtain ⟨v,b,bn,row,all⟩ := cover core cap za zn zo
  have nonunit : b^2≠1 := by
    intro one
    have sub : A.erase 0⊆grid 28 := by
      intro u hu
      have mem := Finset.mem_erase.mp hu
      exact units_inside v b one ((Finset.mem_insert.mp (all mem.2)).resolve_left mem.1)
    have absent := center_block core cap sub (Finset.mem_erase.mpr ⟨zn,za⟩) zo
    exact outside (fun u hu => sub (Finset.mem_erase.mpr ⟨fun e => absent (e ▸ hu),hu⟩))
  let f := fun i : Fin 14 => direction v i.val*(b:ℂ)
  let S := Finset.univ.filter (fun i : Fin 14 => f i∈A)
  have sites : ∀i∈S,f i∈A := fun i hi => (Finset.mem_filter.mp hi).2
  have few3 : S.card≤3 := few core cap v b bn nonunit row S sites
  let U := grid 14∪S.image f
  have relocate : A⊆insert 0 U := by
    intro u ua
    rcases Finset.mem_insert.mp (all ua) with zero|both
    · exact Finset.mem_insert.mpr (Or.inl zero)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp both with base|secondary
    · exact Finset.mem_union_left _ base
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp secondary
    obtain ⟨k,small,phase⟩ := prim14.eq_pow_of_pow_eq_one ((mem_grid (by decide : 0<14)).mp hx)
    let k' : Fin 14 := ⟨k,small⟩
    have actual : f k'=u := by
      unfold f direction
      rw [pow_add,mul_comm (omega28^(2*k)) (omega28^(bit v)),pow_mul,phase]
      exact e
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k',Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,actual.symm ▸ ua⟩,actual⟩)
  have im : (S.image f).card≤S.card := Finset.card_image_le
  have u : U.card≤(grid 14).card+(S.image f).card := Finset.card_union_le _ _
  have atMost := (Finset.card_le_card relocate).trans (Finset.card_insert_le _ _)
  have sc : S.card=3 := by omega
  have center : (0:ℂ)∈A := by
    by_contra no
    have sub : A⊆U := fun x hx => (Finset.mem_insert.mp (relocate hx)).resolve_left (fun e => no (e ▸ hx))
    have c := Finset.card_le_card sub
    omega
  let seq := S.orderEmbOfFin sc
  let i := seq 0
  let j := seq 1
  let k := seq 2
  have ij : i<j := seq.strictMono (by decide : (0:Fin 3)<1)
  have jk : j<k := seq.strictMono (by decide : (1:Fin 3)<2)
  have ii : i∈S := S.orderEmbOfFin_mem sc 0
  have jj : j∈S := S.orderEmbOfFin_mem sc 1
  have kk : k∈S := S.orderEmbOfFin_mem sc 2
  have triple := physical_triplet core cap center v b bn nonunit i j k ij jk (sites i ii) (sites j jj) (sites k kk)
  obtain ⟨phase,shape⟩ := only_three bn nonunit triple
  have baseShape : A=insert 0 U := Finset.eq_of_subset_of_card_le relocate (by
    have co := Finset.card_insert_le (0:ℂ) U
    omega)
  have three : ({i,j,k}:Finset (Fin 14))=S := Finset.eq_of_subset_of_card_le (by simp [ii,jj,kk])
    (by simp [sc,ij.ne,jk.ne,(ij.trans jk).ne])
  refine ⟨b,i,j,k,ij,jk,shape,?_⟩
  rw [three,baseShape]
  subst v
  rfl

#print axioms classification

end Erdos132.RegularFourteenEqualityClassification
