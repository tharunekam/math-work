import Regular14SharpCardinality
import Regular14ObservedLine

namespace Erdos132.RegularFourteenNineteen

open RegularFourteenRows RegularFourteenPhysicalRows RegularFourteenOrbitAgreement RegularFourteenSingleOrbit
open RegularFourteenSharpCardinality RegularFourteenObservedLine PhysicalOddSpokes OddGridAxis OddGridSpectrum OddOrbitPure
open scoped Classical

private theorem mono {A B : Finset ℂ} (h : A⊆B) : chords A⊆chords B := by
  intro d hd
  obtain ⟨⟨x,y⟩,off,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨a,b,ne⟩ := Finset.mem_offDiag.mp off
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨h a,h b,ne⟩,rfl⟩

private theorem roots_sub : grid 14⊆grid 28 := by
  intro x hx
  apply (mem_grid (by decide : 0<28)).mpr
  rw [show (28:ℕ)=14*2 by decide,pow_mul,(mem_grid (by decide : 0<14)).mp hx,one_pow]

/-- A center cannot accompany even one half-step vertex when all
noncentral sites are unit 28th roots and at most fourteen distances occur. -/
theorem center_block {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14)
    (unit : A.erase 0⊆grid 28) {z : ℂ} (extra : z∈A.erase 0) (out : z∉grid 14) : (0:ℂ)∉A := by
  classical
  intro center
  let B := A.erase 0
  have coreB : grid 14⊆B := by
    intro x hx
    have nz := nonzero_of_unit (unit_of_root (by decide : 14≠0) ((mem_grid (by decide : 0<14)).mp hx))
    exact Finset.mem_erase.mpr ⟨nz,core hx⟩
  obtain ⟨v,k,e⟩ := grid_indices (unit extra)
  let D := (palette B).image Complex.re
  have s : direction v k*((1:ℝ):ℂ)∈B := by simpa [←e] using extra
  have n : direction v k*((1:ℝ):ℂ)∉grid 14 := by simpa [←e] using out
  have row := angular_in coreB v k 1 s n
  have dis := unit_fresh v k 1 (by norm_num) n
  have cov := Finset.card_le_card (Finset.union_subset row (old_in coreB))
  rw [Finset.card_union_of_disjoint dis,pCard v (by norm_num : (1:ℝ)≠0),oCard] at cov
  have d : 14≤(chords B).card := by
    have src := squared_card B
    cases v <;> simp at cov <;> omega
  have absent : (1:ℝ)∉chords B := fun h => radial_absent (mono unit h)
  have one : (1:ℂ)∈grid 14 := (mem_grid (by decide : 0<14)).mpr (one_pow 14)
  have old : (1:ℝ)∈chords A := Finset.mem_image.mpr ⟨(0,1),Finset.mem_offDiag.mpr
    ⟨center,core one,zero_ne_one⟩,by norm_num [dist_eq_norm]⟩
  have both := Finset.card_le_card (Finset.insert_subset old (mono (Finset.erase_subset 0 A)))
  rw [Finset.card_insert_of_notMem absent] at both
  omega

theorem nonunit_size {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14)
    (v : Bool) (b : ℝ) (bn : b≠0) (nu : b^2≠1) (row : P v b⊆(palette A).image Complex.re)
    (all : A⊆insert 0 (grid 14∪orbit v b)) : A.card≤18 := by
  classical
  let S := Finset.univ.filter (fun i : Fin 14 => direction v i.val*(b:ℂ)∈A)
  let V := S.image (fun i => direction v i.val*(b:ℂ))
  have size : S.card≤3 := few core cap v b bn nu row S (fun _ hi => (Finset.mem_filter.mp hi).2)
  have inside : A⊆insert 0 (grid 14∪V) := by
    intro z za
    rcases Finset.mem_insert.mp (all za) with e|h
    · exact Finset.mem_insert.mpr (Or.inl e)
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp h with old|out
    · exact Finset.mem_union_left _ old
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp out
    obtain ⟨i,hi,ie⟩ := prim14.eq_pow_of_pow_eq_one ((mem_grid (by decide : 0<14)).mp hu)
    have repr : direction v i*(b:ℂ)=z := by
      unfold direction
      rw [pow_add,mul_comm (omega28^(2*i)) (omega28^(bit v)),pow_mul,ie]
      exact eq
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,repr.symm ▸ za⟩,repr⟩)
  have a := (Finset.card_le_card inside).trans (Finset.card_insert_le _ _)
  have two := Finset.card_union_le (grid 14) V
  have sc : V.card≤S.card := Finset.card_image_le
  have base : (grid 14).card=14 := prim14.card_nthRootsFinset
  omega

/-- A regular fourteen-gon in a fourteen-distance set has only two possibilities:
all points lie in its 28-gon, or there are at most eighteen points. -/
theorem dichotomy {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14) :
    A⊆grid 28 ∨ A.card≤18 := by
  classical
  by_cases ex : ∃z∈A,z≠0 ∧ z∉grid 14
  · obtain ⟨z,za,zn,zo⟩ := ex
    obtain ⟨v,b,bn,row,all⟩ := cover core cap za zn zo
    by_cases nu : b^2≠1
    · exact Or.inr (nonunit_size core cap v b bn nu row all)
    · have eq : b^2=1 := not_ne_iff.mp nu
      have bp : (b:ℂ)^28=1 := by
        have e : (b:ℂ)^2=1 := by exact_mod_cast eq
        rw [show (28:ℕ)=2*14 by decide,pow_mul,e,one_pow]
      have tail : A.erase 0⊆grid 28 := by
        intro x hx
        obtain ⟨xn,xa⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_union.mp ((Finset.mem_insert.mp (all xa)).resolve_left xn) with h|h
        · exact roots_sub h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        have ap : (axis v)^28=1 := by
          unfold axis
          rw [←pow_mul,Nat.mul_comm _ 28,pow_mul,prim28.pow_eq_one,one_pow]
        exact (mem_grid (by decide : 0<28)).mpr (by
          simp only [mul_pow,ap,(mem_grid (by decide : 0<28)).mp (roots_sub hu),bp,one_mul])
      have zero := center_block core cap tail (Finset.mem_erase.mpr ⟨zn,za⟩) zo
      exact Or.inl (fun x hx => tail (Finset.mem_erase.mpr ⟨fun e => zero (e ▸ hx),hx⟩))
  · right
    have sub : A⊆insert 0 (grid 14) := by
      intro x hx
      by_cases z : x=0
      · exact Finset.mem_insert.mpr (Or.inl z)
      · exact Finset.mem_insert_of_mem (by by_contra out;exact ex ⟨x,hx,z,out⟩)
    have g : (grid 14).card=14 := prim14.card_nthRootsFinset
    have total := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega

#print axioms center_block
#print axioms nonunit_size
#print axioms dichotomy

end Erdos132.RegularFourteenNineteen
