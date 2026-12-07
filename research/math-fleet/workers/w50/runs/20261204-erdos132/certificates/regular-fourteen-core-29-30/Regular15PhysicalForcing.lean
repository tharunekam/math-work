import Regular15CandidateForcing

namespace Erdos132.RegularFifteenPhysicalForcing

open OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure OddOrbitRows PuncturedOddGrid
open RegularFifteenCoreCounts RegularFifteenPhysicalBanks RegularFifteenCandidateForcing
open scoped Classical

noncomputable def offsets (B : Finset ℂ) : Finset ℝ :=
  B.offDiag.image (fun e => (sqd e.1 e.2).re)

private theorem ordinary (x y : ℂ) : (((sqd x y).re:ℝ):ℂ)=sqd x y := by simp [sqd]

private theorem dist_nonzero {x y : ℂ} (ne : x≠y) : sqd x y≠0 := by
  have pos : 0<dist x y := dist_pos.mpr ne
  unfold sqd
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 pos.ne')

theorem offsets_old {B : Finset ℂ} (base : B⊆grid 15) : offsets B⊆O := by
  intro x hx
  obtain ⟨⟨u,v⟩,mem,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu,hv,ne⟩ := Finset.mem_offDiag.mp mem
  have old : sqd u v∈(chordBank 15).erase 0 :=
    Finset.mem_erase.mpr ⟨dist_nonzero ne,grid_label (by decide : 0<15) (base hu) (base hv)⟩
  rw [chord_set] at old
  obtain ⟨w,hw,p⟩ := Finset.mem_image.mp old
  exact Finset.mem_image.mpr ⟨w,hw,congrArg Complex.re p⟩

theorem two_offsets {B : Finset ℂ} (base : B⊆grid 15) (four : 4≤B.card) : 1<(offsets B).card := by
  classical
  by_contra! small
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have erased : (B.erase v).card=B.card-1 := Finset.card_erase_of_mem hv
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(B.erase v).card by omega)
  have memb {x : ℂ} (hx : x∈B.erase v) : (sqd v x).re∈offsets B := Finset.mem_image.mpr
    ⟨(v,x),Finset.mem_offDiag.mpr ⟨hv,Finset.mem_of_mem_erase hx,Ne.symm (Finset.mem_erase.mp hx).1⟩,rfl⟩
  have inj : ∀x∈B.erase v,sqd v x=sqd v u := by
    intro x hx
    have same : (sqd v x).re=(sqd v u).re := Finset.card_le_one.mp small _ (memb hx) _ (memb hu)
    exact (ordinary v x).symm.trans ((congrArg Complex.ofReal same).trans (ordinary v u))
  have sub : B.erase v⊆(grid 15).filter (fun x => sqd v x=sqd v u) :=
    fun x hx => Finset.mem_filter.mpr ⟨base (Finset.mem_of_mem_erase hx),inj x hx⟩
  have nz := PhysicalOddSpokes.nonzero_of_unit (PhysicalOddSpokes.unit_of_root (by decide : 15≠0)
    ((mem_grid (by decide : 0<15)).mp (base hv)))
  have bound := (Finset.card_le_card sub).trans (two_neighbors (by decide : 0<15) nz (sqd v u))
  omega

/-- Up to three secondary sites require no algebraic classification. Four
actual sites force one of the twelve formally enumerated real scalars. -/
theorem physical_candidate {A B : Finset ℂ} {s : ℂ} (hs : s∈grid 15)
    (core : (grid 15).erase s⊆A) (cap : (palette A).card≤14)
    (base : B⊆grid 15) (b : ℝ) (bn : b≠0) (nu : b^2≠1) (four : 4≤B.card)
    (inside : ∀ρ∈B,ρ*(b:ℂ)∈A) (outside : ∀ρ∈B,ρ*(b:ℂ)∉grid 15) :
    b∈candidateValues := by
  classical
  let D := (palette A).image Complex.re
  have room : D.card≤14 := Finset.card_image_le.trans cap
  have oldD : O⊆D := by
    intro v hv
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hv
    have old : evalCode x∈(chordBank 15).erase 0 := by
      rw [chord_set]
      exact Finset.mem_image_of_mem _ hx
    exact Finset.mem_image.mpr ⟨evalCode x,(PuncturedFifteenOrbit.old_bank primitive hs core).2 old,e⟩
  have rowD : R b⊆D := by
    intro v hv
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hv
    obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp ht
    have yes : ((v:ℝ):ℂ)∈radial 15 b := (spoke_iff b _).mpr
      ⟨w,List.mem_toFinset.mp hw,congrArg Complex.ofReal (by rw [ew];exact e)⟩
    exact Finset.mem_image.mpr ⟨(v:ℂ),radial_restored (by decide : 0<15) core base
       (by omega) b inside outside yes,rfl⟩
  apply force D (offsets B) b bn nu room oldD rowD (offsets_old base) (two_offsets base four)
  intro i hi
  obtain ⟨⟨u,v⟩,mem,e⟩ := Finset.mem_image.mp hi
  obtain ⟨hu,hv,ne⟩ := Finset.mem_offDiag.mp mem
  have ne' : u*(b:ℂ)≠v*(b:ℂ) := fun eq => ne (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr bn) eq)
  have label : sqd (u*(b:ℂ)) (v*(b:ℂ))∈palette A :=
    Finset.mem_image.mpr ⟨(u*(b:ℂ),v*(b:ℂ)),Finset.mem_offDiag.mpr ⟨inside u hu,inside v hv,ne'⟩,rfl⟩
  refine Finset.mem_image.mpr ⟨_,label,?_⟩
  change (sqd (u*(b:ℂ)) (v*(b:ℂ))).re=i*b^2
  rw [scale_sqd,←e]
  simp [sqd,mul_comm]

#print axioms offsets_old
#print axioms two_offsets
#print axioms physical_candidate

end Erdos132.RegularFifteenPhysicalForcing
