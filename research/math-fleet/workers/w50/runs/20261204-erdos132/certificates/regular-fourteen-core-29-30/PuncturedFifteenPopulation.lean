import PuncturedFifteenOrbit

namespace Erdos132.PuncturedFifteenPopulation

open AmbientTrace OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit OddOrbitPure
open PuncturedOddGrid PuncturedFifteenOrbit CyclotomicPowerWitness
open scoped Classical

/-- The antipodal copy of an odd polygon contributes no primary chord. -/
theorem opposite_disjoint : Disjoint (radial 15 (-1)) (chordBank 15) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro d first second
  obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp first
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp second
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have xp := (mem_grid (by decide : 0<15)).mp hx
  have yp := (mem_grid (by decide : 0<15)).mp hy
  have xn := nonzero_of_unit (unit_of_root (by decide : 15≠0) xp)
  have yn := nonzero_of_unit (unit_of_root (by decide : 15≠0) yp)
  change 1+(((-1:ℝ):ℂ))^2+(-(((-1:ℝ):ℂ)))*trc x=d at eu
  change 2+(-1)*trc y=d at ev
  have sum : trc x= -trc y := by push_cast at eu;linear_combination eu-ev
  have same : trc x=trc (-y) := by rw [sum];simp [trc]
  have negative : (-y)^15=(-1:ℂ) := by rw [Odd.neg_pow (show Odd 15 from ⟨7,rfl⟩),yp]
  rcases trace_fiber xn (neg_ne_zero.mpr yn) same with e|e
  · rw [e,negative] at xp
    norm_num at xp
  · rw [e,inv_pow,negative] at xp
    norm_num at xp

/-- Eight occupied directions would realize every secondary chord and every
cross distance, giving at least sixteen labels in the nonunit case. -/
theorem sparse_directions {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) {A B : Finset ℂ} {s : ℂ}
    (hs : s∈grid 15) (core : (grid 15).erase s⊆A) (cap : (palette A).card≤14)
    (base : B⊆grid 15) (b : ℝ) (bn : b≠0) (inside : ∀ρ∈B,ρ*(b:ℂ)∈A)
    (outside : ∀ρ∈B,ρ*(b:ℂ)∉grid 15) : B.card≤7 := by
  classical
  by_contra! many
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have bo : b≠1 := by rintro rfl;exact outside v hv (by simpa using base hv)
  let D := palette A
  let R := radial 15 b
  let O := (chordBank 15).erase 0
  let Q := (scaled 15 b).erase 0
  obtain ⟨os,oi⟩ := old_bank hz hs core
  change 7≤O.card at os
  change O⊆D at oi
  have ri : R⊆D := radial_restored (by decide : 0<15) core base (by omega) b inside outside
  have qi : Q⊆D := dense_scaled (by decide : 0<15) hz base b bn inside (by omega)
  have nz := Complex.ofReal_ne_zero.mpr bn
  have sz := traces_degree (by decide : 0<15) hz
  have rs0 : R.card=(traces 15).card := bank_size _ (neg_ne_zero.mpr nz)
  have rs : 8≤R.card := by omega
  have qs0 : (scaled 15 b).card=(traces 15).card := bank_size _ (neg_ne_zero.mpr (pow_ne_zero _ nz))
  have incl : scaled 15 b⊆insert 0 Q := by
    intro x hx
    by_cases zero : x=0
    · exact Finset.mem_insert.mpr (Or.inl zero)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨zero,hx⟩)
  have qs' := (Finset.card_le_card incl).trans (Finset.card_insert_le _ _)
  have qs : 7≤Q.card := by omega
  change D.card≤14 at cap
  by_cases neg : b= -1
  · have dis : Disjoint R O := by
      change Disjoint (radial 15 b) ((chordBank 15).erase 0)
      rw [neg]
      exact opposite_disjoint.mono_right (Finset.erase_subset _ _)
    have zero : (R∩O).card=0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.card_empty]
    have bound := Finset.card_le_card (Finset.union_subset ri oi)
    have balance := Finset.card_union_add_card_inter R O
    omega
  have distinct : (b:ℂ)^2≠1 := by
    intro eq
    have real : b^2=1 := by exact_mod_cast eq
    have f : (b-1)*(b+1)=0 := by nlinarith
    rcases mul_eq_zero.mp f with f|f
    · exact bo (by linarith)
    · exact neg (by linarith)
  obtain ⟨σ,rule⟩ := physical_double hz (show Odd 15 from ⟨7,rfl⟩)
  let K := (circleField ζ).toSubfield
  let φ : K→+*K := σ.toRingEquiv.toRingHom
  have valid : ∀t∈traces 15, Trace K φ t := valid_traces (by decide : 0<15) K φ
    (fun x hx => root_mem hz ((mem_grid (by decide : 0<15)).mp hx)) rule
  have ro : (R∩O).card≤2 :=
    (cut_inter (show R⊆R from fun _ h => h) (Finset.erase_subset _ _)).trans (old_overlap K φ valid bn bo)
  have rs' : (R∩scaled 15 b).card≤2 := by
    apply banks_overlap K φ (traces 15) valid (neg_ne_zero.mpr nz) (neg_ne_zero.mpr (pow_ne_zero _ nz))
    rintro ⟨_,eq⟩
    have factor : (b:ℂ)*((b:ℂ)-1)=0 := by linear_combination eq
    have e := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left nz)
    apply bo
    exact_mod_cast e
  have rq : (R∩Q).card≤2 := (cut_inter (show R⊆R from fun _ h => h) (Finset.erase_subset _ _)).trans rs'
  have so : (scaled 15 b∩chordBank 15).card≤2 := by
    apply banks_overlap K φ (traces 15) valid (neg_ne_zero.mpr (pow_ne_zero _ nz)) (by norm_num)
    rintro ⟨_,eq⟩
    exact distinct (by linear_combination -eq)
  have qo : (Q∩O).card≤2 := (cut_inter (Finset.erase_subset _ _) (Finset.erase_subset _ _)).trans so
  have count := triple R Q O D ri qi oi
  omega

/-- A finite set with no more than fourteen squared distances and fourteen
vertices of a regular fifteen-gon has at most twenty-three sites. -/
theorem population {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) {A : Finset ℂ} {s : ℂ}
    (hs : s∈grid 15) (core : (grid 15).erase s⊆A) (cap : (palette A).card≤14) :
    A.card≤23 := by
  classical
  obtain ⟨b,cover⟩ := PuncturedFifteenOrbit.single_orbit hz hs core cap
  let G := grid 15
  let V := insert 0 G
  let B := G.filter (fun ρ => ρ*(b:ℂ)∈A ∧ ρ*(b:ℂ)∉V)
  have base : B⊆G := Finset.filter_subset _ _
  have inA : ∀ρ∈B,ρ*(b:ℂ)∈A := fun _ h => (Finset.mem_filter.mp h).2.1
  have out : ∀ρ∈B,ρ*(b:ℂ)∉G := fun _ h x => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_of_mem x)
  have seven : B.card≤7 := by
    by_cases bn : b=0
    · have empty : B=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro ρ h
        have ne := (Finset.mem_filter.mp h).2.2
        exact ne (by simp [V,bn])
      simp [empty]
    · exact sparse_directions hz hs core cap base b bn inA out
  have covered : A⊆V∪B.image (fun ρ => ρ*(b:ℂ)) := by
    intro x hx
    by_cases old : x∈V
    · exact Finset.mem_union_left _ old
    have xn : x≠0 := fun eq => old (Finset.mem_insert.mpr (Or.inl eq))
    have xo : x∉G := fun h => old (Finset.mem_insert_of_mem h)
    have ring := (Finset.mem_union.mp ((Finset.mem_insert.mp (cover hx)).resolve_left xn)).resolve_left xo
    obtain ⟨ρ,hr,eq⟩ := Finset.mem_image.mp ring
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨ρ,Finset.mem_filter.mpr ⟨hr,eq.symm ▸ hx,eq.symm ▸ old⟩,eq⟩)
  have bd := (Finset.card_le_card covered).trans (Finset.card_union_le _ _)
  have bc : (B.image (fun ρ => ρ*(b:ℂ))).card≤B.card := Finset.card_image_le
  have vc : V.card≤G.card+1 := Finset.card_insert_le 0 G
  have gc : G.card=15 := hz.card_nthRootsFinset
  omega

#print axioms opposite_disjoint
#print axioms sparse_directions
#print axioms population

end Erdos132.PuncturedFifteenPopulation
