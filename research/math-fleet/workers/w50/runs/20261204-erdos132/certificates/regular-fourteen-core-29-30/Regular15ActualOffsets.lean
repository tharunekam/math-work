import Regular15PaletteBudget

namespace Erdos132.RegularFifteenActualOffsets

open RegularFifteenCoreCounts RegularFifteenCoreCounts.Quartic RegularFifteenPhysicalBanks
open RegularFifteenPhysicalForcing OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure
open PuncturedOddGrid
open scoped Classical

noncomputable def indices (B : Finset ℂ) : Finset ℕ :=
  (Finset.range 15).filter (fun i => generator^i∈B)

theorem index_size {B : Finset ℂ} (sub : B⊆grid 15) : (indices B).card=B.card := by
  classical
  have inj : Set.InjOn (fun i : ℕ => generator^i) (↑(indices B) : Set ℕ) := by
    intro i hi j hj e
    exact primitive.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) e
  have onto : (indices B).image (fun i => generator^i)=B := by
    ext u
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · intro h
      obtain ⟨i,e⟩ := root_index (sub h)
      exact Finset.mem_image.mpr ⟨i.val,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.isLt,e.symm ▸ h⟩,e⟩
  rw [←Finset.card_image_of_injOn inj,onto]

private theorem folded_old (k : ℕ) (lo : 0<k) (hi : k<15) :
    value theta ((old[min k (15-k)-1]?).getD (constant 0))=2-realTrace (2*k) := by
  let j := min k (15-k)
  have pos : 0<j := by dsimp [j];omega
  have small : j≤7 := by dsimp [j];omega
  let i : Fin 7 := ⟨j-1,by dsimp [j] at *;omega⟩
  have next : i.val+1=j := by dsimp [i];omega
  have word := old_value i
  rw [next] at word
  change value theta ((old[i.val]?).getD (constant 0))=_
  rw [word]
  by_cases low : k≤7
  · have same : j=k := by dsimp [j];omega
    rw [same]
  · have sum : j+k=15 := by dsimp [j];omega
    have sumR : (j:ℝ)+(k:ℝ)=15 := by exact_mod_cast sum
    have arg : ((2*j:ℕ):ℝ)*phiAngle=2*Real.pi-((2*k:ℕ):ℝ)*phiAngle := by
      unfold phiAngle
      push_cast
      linear_combination (2*Real.pi/15)*sumR
    simp only [realTrace,arg,Real.cos_two_pi_sub]

theorem physical_offset {i j : ℕ} (hi : i<15) (lt : j<i) :
    sqd (generator^i) (generator^j)=evalCode ((old[min (i-j) (15-(i-j))-1]?).getD (constant 0)) := by
  have ni := PhysicalOddSpokes.nonzero_of_unit
    (PhysicalOddSpokes.unit_of_root (by decide : 15≠0) primitive.pow_eq_one)
  have quotient : generator^i/generator^j=generator^(i-j) := by
    apply (div_eq_iff (pow_ne_zero _ ni)).mpr
    rw [←pow_add,Nat.sub_add_cancel lt.le]
  have lower : 0<i-j := by omega
  have upper : i-j<15 := by omega
  rw [(grid_squared (by decide : 0<15) (index_root i) (index_root j)).1,quotient,power_trace]
  unfold evalCode
  rw [folded_old (i-j) lower upper]
  push_cast <;> rfl

theorem observed_excess {A B : Finset ℂ} {s : ℂ} (hs : s∈grid 15)
    (core : (grid 15).erase s⊆A) (cap : (OddGridSpectrum.palette A).card≤14)
    (base : B⊆grid 15) (b : ℝ) (bn : b≠0) (nu : b^2≠1)
    (inside : ∀ρ∈B,ρ*(b:ℂ)∈A) (outside : ∀ρ∈B,ρ*(b:ℂ)∉grid 15)
    (k : ℕ) (flag : Bool)
    (kind : (flag=true ∧ k=4) ∨ (flag=false ∧ k=6))
    (large : k≤B.card) (center : flag=true → (0:ℂ)∈A) : False := by
  classical
  have kinds : k=4 ∨ k=6 := kind.imp And.right And.right
  have four : 4≤B.card := by omega
  have candidates' := physical_candidate hs core cap base b bn nu four inside outside
  obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp candidates'
  have bound : indices B⊆Finset.range 15 := Finset.filter_subset _ _
  obtain ⟨mask,hm,wit⟩ := witnessed_mask bound kinds (show k≤(indices B).card by rwa [index_size base])
  have maskKind : (flag=true ∧ mask∈minimalFour) ∨ (flag=false ∧ mask∈minimalSix) := by
    rcases kind with ⟨e,rfl⟩|⟨e,rfl⟩
    · exact Or.inl ⟨e,hm⟩
    · exact Or.inr ⟨e,hm⟩
  have crossw (w : Quartic) (hw : w∈RegularFifteenCoreCounts.traces) :
      evalCode (sub (add (constant 1) (sq c)) (mul c w))∈radial 15 b := by
    apply (spoke_iff b _).mpr
    refine ⟨w,hw,?_⟩
    unfold evalCode
    apply congrArg Complex.ofReal
    simp only [value_sub,value_add,sq,value_mul theta_quartic,eq]
    have one : value theta (constant 1)=1 := by simp [value,constant]
    rw [one]
    ring
  apply RegularFifteenPaletteBudget.contradiction cap (List.mem_toFinset.mp hc) mask flag maskKind
  · intro w hw
    apply (PuncturedFifteenOrbit.old_bank primitive hs core).2
    rw [chord_set]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hw)
  · intro w hw
    exact radial_restored (by decide : 0<15) core base (by omega) b inside outside (crossw w hw)
  · intro w hw
    obtain ⟨i,hi,j,hj,lt,rfl⟩ := wit w hw
    obtain ⟨ir,ib⟩ := Finset.mem_filter.mp hi
    obtain ⟨jr,jb⟩ := Finset.mem_filter.mp hj
    have neq : generator^i*(b:ℂ)≠generator^j*(b:ℂ) := by
      intro e
      have ij := primitive.pow_inj (Finset.mem_range.mp ir) (Finset.mem_range.mp jr)
        (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr bn) e)
      omega
    refine Finset.mem_image.mpr ⟨(generator^i*(b:ℂ),generator^j*(b:ℂ)),
      Finset.mem_offDiag.mpr ⟨inside _ ib,inside _ jb,neq⟩,?_⟩
    change sqd (generator^i*(b:ℂ)) (generator^j*(b:ℂ))=evalCode _
    rw [scale_sqd,physical_offset (Finset.mem_range.mp ir) lt]
    unfold evalCode
    simp only [sq,value_mul theta_quartic,eq,Complex.ofReal_mul,pow_two]
  · intro f
    have centerA := center f
    have g : (grid 15).card=15 := primitive.card_nthRootsFinset
    have count : ((grid 15).erase s).card=14 := by rw [Finset.card_erase_of_mem hs,g]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<((grid 15).erase s).card by omega)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    have vG := Finset.mem_of_mem_erase hv
    have vn := PhysicalOddSpokes.nonzero_of_unit
      (PhysicalOddSpokes.unit_of_root (by decide : 15≠0) ((mem_grid (by decide : 0<15)).mp vG))
    have un := PhysicalOddSpokes.nonzero_of_unit
      (PhysicalOddSpokes.unit_of_root (by decide : 15≠0) ((mem_grid (by decide : 0<15)).mp (base hu)))
    constructor
    · refine Finset.mem_image.mpr ⟨(v,0),Finset.mem_offDiag.mpr ⟨core hv,centerA,vn⟩,?_⟩
      change sqd v 0=evalCode (constant 1)
      rw [center_first (by decide : 0<15) vG]
      simp [evalCode,value,constant]
    · refine Finset.mem_image.mpr ⟨(u*(b:ℂ),0),Finset.mem_offDiag.mpr
        ⟨inside _ hu,centerA,mul_ne_zero un (Complex.ofReal_ne_zero.mpr bn)⟩,?_⟩
      change sqd (u*(b:ℂ)) 0=evalCode (sq c)
      rw [center_second (by decide : 0<15) b (Finset.mem_image_of_mem _ (base hu))]
      simp only [evalCode,sq,value_mul theta_quartic,eq,Complex.ofReal_mul,pow_two]

#print axioms index_size
#print axioms physical_offset
#print axioms observed_excess

end Erdos132.RegularFifteenActualOffsets
