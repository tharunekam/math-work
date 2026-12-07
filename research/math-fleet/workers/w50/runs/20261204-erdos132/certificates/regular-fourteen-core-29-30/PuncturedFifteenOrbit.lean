import PuncturedOddGrid
import CyclotomicPowerWitness

namespace Erdos132.PuncturedFifteenOrbit

open AmbientTrace OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit OddOrbitPure
open PuncturedOddGrid CyclotomicPowerWitness
open scoped Classical

/-- Three finite palettes in a common set, with their pairwise collisions counted. -/
theorem triple {α : Type*} [DecidableEq α] (P Q O D : Finset α)
    (p : P⊆D) (q : Q⊆D) (o : O⊆D) :
    P.card+Q.card+O.card≤D.card+(P∩Q).card+(P∩O).card+(Q∩O).card := by
  have a := Finset.card_union_add_card_inter P Q
  have b := Finset.card_union_add_card_inter (P∪Q) O
  have hi : (P∪Q)∩O⊆(P∩O)∪(Q∩O) := by
    intro x hx
    obtain ⟨pq,xo⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp pq with xp|xq
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨xp,xo⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨xq,xo⟩)
  have c := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  have d := Finset.card_le_card (Finset.union_subset (Finset.union_subset p q) o)
  omega

theorem cut_inter {α : Type*} [DecidableEq α] {P Q U V : Finset α}
    (p : P⊆U) (q : Q⊆V) : (P∩Q).card≤(U∩V).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨p a,q b⟩

theorem old_bank {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) {A : Finset ℂ} {s : ℂ}
    (hs : s∈grid 15) (sub : (grid 15).erase s⊆A) :
    7≤((chordBank 15).erase 0).card ∧ (chordBank 15).erase 0⊆palette A := by
  have rank := core_size 7 hz
  change 8≤(insert (1:ℂ) ((chordBank 15).erase 0)).card at rank
  have u := Finset.card_insert_le (1:ℂ) ((chordBank 15).erase 0)
  have sz : (grid 15).card=15 := hz.card_nthRootsFinset
  have es : ((grid 15).erase s).card=14 := by rw [Finset.card_erase_of_mem hs,sz]
  exact ⟨by omega,dense_chords (by decide) hz (Finset.erase_subset _ _) sub (by omega)⟩

theorem novel_room {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) {A : Finset ℂ} {s z : ℂ}
    (hs : s∈grid 15) (sub : (grid 15).erase s⊆A) (cap : (palette A).card≤14)
    (zA : z∈A) (outside : z∉grid 15) :
    (((grid 15).image (dist z))\insert 1 (chords (grid 15))).card≤8 := by
  classical
  let G := grid 15
  let R := G.image (dist z)\insert 1 (chords G)
  let O := (chordBank 15).erase 0
  let square := fun d : ℝ => ((d^2 : ℝ):ℂ)
  obtain ⟨os,oi⟩ := old_bank hz hs sub
  have room : (palette A\O).card≤7 := by rw [Finset.card_sdiff_of_subset oi];omega
  have nonneg {t : ℝ} (ht : t∈R) : 0≤t := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
    exact dist_nonneg
  have inj : Set.InjOn square (↑R : Set ℝ) := by
    intro a ha b hb eq
    exact (pow_left_inj₀ (nonneg ha) (nonneg hb) (by decide : (2:ℕ)≠0)).mp
      (Complex.ofReal_injective eq)
  have incl : R.image square⊆insert (sqd z s) (palette A\O) := by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨present,novel⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp present
    by_cases gone : x=s
    · subst x
      exact Finset.mem_insert.mpr (Or.inl (congrArg square ex.symm))
    apply Finset.mem_insert_of_mem
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr
      ⟨(z,x),Finset.mem_offDiag.mpr ⟨zA,sub (Finset.mem_erase.mpr ⟨gone,hx⟩),
          fun eq => outside (eq.symm ▸ hx)⟩,congrArg square ex⟩,?_⟩
    intro old
    obtain ⟨v,hv,e,v0⟩ := core_real (by decide : 0<15) _ (Finset.mem_insert_of_mem old)
    have hit : d=v := (pow_left_inj₀ (nonneg hd) v0 (by decide : (2:ℕ)≠0)).mp
      (Complex.ofReal_injective e)
    exact novel (hit.symm ▸ hv)
  have bound := (Finset.card_le_card incl).trans (Finset.card_insert_le _ _)
  rw [Finset.card_image_of_injOn inj] at bound
  change R.card≤8
  omega

theorem recorded_row {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) {A : Finset ℂ} {s ρ : ℂ}
    (sub : (grid 15).erase s⊆A) (pr : ρ∈grid 15) (b : ℝ) (bn : b≠0)
    (site : ρ*(b:ℂ)∈A) (out : ρ*(b:ℂ)∉grid 15) :
    7≤(radial 15 b∩palette A).card := by
  classical
  let d := sqd (ρ*(b:ℂ)) s
  let R := radial 15 b
  have bounds := radial_punctured (by decide : 0<15) sub pr b site out
  have rest : R⊆insert d (R∩palette A) := by
    intro x hx
    rcases Finset.mem_insert.mp (bounds hx) with eq|yes
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx,yes⟩)
  have size : R.card=(traces 15).card := bank_size _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr bn))
  have enough := traces_degree (by decide : 0<15) hz
  have total := (Finset.card_le_card rest).trans (Finset.card_insert_le _ _)
  change 7≤(R∩palette A).card
  omega

theorem old_overlap (K : Subfield ℂ) (σ : K→+*K)
    (valid : ∀t∈traces 15,Trace K σ t) {b : ℝ} (bn : b≠0) (bo : b≠1) :
    (radial 15 b∩chordBank 15).card≤2 := by
  apply banks_overlap K σ (traces 15) valid (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr bn)) (by norm_num)
  rintro ⟨_,eq⟩
  apply bo
  apply Complex.ofReal_injective
  change (b:ℂ)=1
  linear_combination -eq

theorem same_orbit {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) (K : Subfield ℂ) (σ : K→+*K)
    (valid : ∀t∈traces 15,Trace K σ t) {A : Finset ℂ} {s ρ τ : ℂ}
    (hs : s∈grid 15) (sub : (grid 15).erase s⊆A) (cap : (palette A).card≤14)
    (pr : ρ∈grid 15) (pt : τ∈grid 15) {b c : ℝ} (bn : b≠0) (cn : c≠0)
    (bA : ρ*(b:ℂ)∈A) (cA : τ*(c:ℂ)∈A) (bo : ρ*(b:ℂ)∉grid 15) (co : τ*(c:ℂ)∉grid 15) : b=c := by
  classical
  by_contra diff
  have bb : b≠1 := by rintro rfl;exact bo (by simpa using pr)
  have cc : c≠1 := by rintro rfl;exact co (by simpa using pt)
  let D := palette A
  let P := radial 15 b∩D
  let Q := radial 15 c∩D
  let O := (chordBank 15).erase 0
  obtain ⟨os,oi⟩ := old_bank hz hs sub
  have ps : 7≤P.card := recorded_row hz sub pr b bn bA bo
  have qs : 7≤Q.card := recorded_row hz sub pt c cn cA co
  have po : (P∩O).card≤2 := (cut_inter Finset.inter_subset_left (Finset.erase_subset _ _)).trans
    (old_overlap K σ valid bn bb)
  have qo : (Q∩O).card≤2 := (cut_inter Finset.inter_subset_left (Finset.erase_subset _ _)).trans
    (old_overlap K σ valid cn cc)
  have pair : (radial 15 b∩radial 15 c).card≤2 := by
    apply banks_overlap K σ (traces 15) valid
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr bn)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr cn))
    rintro ⟨_,eq⟩
    exact diff (Complex.ofReal_injective (neg_injective eq))
  have pq : (P∩Q).card≤2 := (cut_inter Finset.inter_subset_left Finset.inter_subset_left).trans pair
  have bound := triple P Q O D Finset.inter_subset_right Finset.inter_subset_right oi
  change 7≤O.card at os
  change D.card≤14 at cap
  omega

theorem single_orbit {ζ : ℂ} (hz : IsPrimitiveRoot ζ 15) {A : Finset ℂ} {s : ℂ}
    (hs : s∈grid 15) (sub : (grid 15).erase s⊆A) (cap : (palette A).card≤14) :
    ∃b : ℝ,A⊆insert 0 (grid 15∪ringSites 15 b) := by
  classical
  obtain ⟨σ,rule⟩ := physical_double hz (by decide : Odd 15)
  let K := (circleField ζ).toSubfield
  let φ : K→+*K := σ.toRingEquiv.toRingHom
  have inside : ∀x∈grid 15,x∈K := fun x hx => root_mem hz ((mem_grid (by decide : 0<15)).mp hx)
  have applyRule : ∀t : K,t^15=1 → φ t=t^2 := rule
  have choose {z : ℂ} (zA : z∈A) (zn : z≠0) (out : z∉grid 15) :
      ∃ρ∈grid 15,∃b : ℝ,z=ρ*(b:ℂ) :=
    axial_for (m:=7) (r:=8) (by decide) hz K φ inside applyRule z zn out (novel_room hz hs sub cap zA out)
  by_cases many : ∃z∈A,z≠0 ∧ z∉grid 15
  · obtain ⟨z,zA,zn,zo⟩ := many
    obtain ⟨ρ,hr,b,repr⟩ := choose zA zn zo
    have bn : b≠0 := by rintro rfl;exact zn (by simpa using repr)
    refine ⟨b,?_⟩
    intro x hx
    by_cases zero : x=0
    · exact Finset.mem_insert.mpr (Or.inl zero)
    by_cases old : x∈grid 15
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ old)
    obtain ⟨τ,ht,c,other⟩ := choose hx zero old
    have cn : c≠0 := by rintro rfl;exact zero (by simpa using other)
    have e := same_orbit hz K φ (valid_traces (by decide : 0<15) K φ inside applyRule) hs sub cap
      hr ht bn cn (repr ▸ zA) (other ▸ hx) (repr ▸ zo) (other ▸ old)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨τ,ht,by simpa [e] using other.symm⟩))
  · refine ⟨0,?_⟩
    intro x hx
    by_cases zero : x=0
    · exact Finset.mem_insert.mpr (Or.inl zero)
    have present : x∈grid 15 := by by_contra outside;exact many ⟨x,hx,zero,outside⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ present)

#print axioms triple
#print axioms novel_room
#print axioms same_orbit
#print axioms single_orbit

end Erdos132.PuncturedFifteenOrbit
