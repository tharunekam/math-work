import BareSpectrum
import OddSignedOrbit
import CyclotomicPowerWitness

namespace Erdos132.BareOddGeometry

open AmbientTrace OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit CyclotomicPowerWitness
open scoped Classical

theorem overlaps_old {q : ℕ} (K : Subfield ℂ) (σ : K→+*K)
    (valid : ∀t∈traces q,Trace K σ t) {b : ℝ} (nz : b≠0) (other : b≠1) :
    (radial q b∩BareSpectrum.original q).card≤2 := by
  classical
  have bn : (-(b:ℂ))≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr nz)
  have two : (radial q b∩chordBank q).card≤2 := by
    apply banks_overlap K σ (traces q) valid bn (by norm_num)
    rintro ⟨_,eq⟩
    apply other
    apply Complex.ofReal_injective
    change (b:ℂ)=1
    linear_combination -eq
  have incl : radial q b∩BareSpectrum.original q⊆radial q b∩chordBank q := by
    intro d hd
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hd
    exact Finset.mem_inter.mpr ⟨l,Finset.mem_of_mem_erase r⟩
  exact (Finset.card_le_card incl).trans two

private theorem incompatible {α : Type*} [DecidableEq α] (P Q O D : Finset α) (m r : ℕ) (large : r+4<2*m)
    (p : m+1≤P.card) (q : m+1≤Q.card) (po : (P∩O).card≤2) (qo : (Q∩O).card≤2)
    (pq : (P∩Q).card≤2) (pD : P⊆D) (qD : Q⊆D) (room : (D\O).card≤r) : False := by
  have ps := Finset.card_sdiff_add_card_inter P O
  have qs := Finset.card_sdiff_add_card_inter Q O
  have both := Finset.card_union_add_card_inter (P\O) (Q\O)
  have inter : (P\O)∩(Q\O)⊆P∩Q := by
    intro x hx
    obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hq).1⟩
  have uni : (P\O)∪(Q\O)⊆D\O := by
    intro x hx
    rcases Finset.mem_union.mp hx with hp|hq
    · exact Finset.mem_sdiff.mpr ⟨pD (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩
    · exact Finset.mem_sdiff.mpr ⟨qD (Finset.mem_sdiff.mp hq).1,(Finset.mem_sdiff.mp hq).2⟩
  have i := (Finset.card_le_card inter).trans pq
  have u := (Finset.card_le_card uni).trans room
  omega

theorem unique_radius {m r : ℕ} (large : r+4<2*m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    (K : Subfield ℂ) (σ : K→+*K) (valid : ∀t∈traces (2*m+1),Trace K σ t)
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (cap : (palette A).card≤m+r)
    {ρ τ : ℂ} (pr : ρ∈grid (2*m+1)) (pt : τ∈grid (2*m+1)) {b c : ℝ}
    (bn : b≠0) (cn : c≠0) (bA : ρ*(b:ℂ)∈A) (cA : τ*(c:ℂ)∈A)
    (bo : ρ*(b:ℂ)∉grid (2*m+1)) (co : τ*(c:ℂ)∉grid (2*m+1)) : b=c := by
  classical
  by_contra diff
  let q := 2*m+1
  have pos : 0<q := by dsimp [q];omega
  have bb : b≠1 := by rintro rfl;exact bo (by simpa using pr)
  have cc : c≠1 := by rintro rfl;exact co (by simpa using pt)
  have bs : (-(b:ℂ))≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr bn)
  have cs : (-(c:ℂ))≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr cn)
  have size : m+1≤(traces q).card := by have h := traces_degree pos hz;dsimp [q] at h ⊢;omega
  have cardb : (radial q b).card=(traces q).card := bank_size _ bs
  have cardc : (radial q c).card=(traces q).card := bank_size _ cs
  have pair : (radial q b∩radial q c).card≤2 := by
    apply banks_overlap K σ (traces q) valid bs cs
    rintro ⟨_,eq⟩
    exact diff (Complex.ofReal_injective (neg_injective eq))
  exact incompatible _ _ _ _ m r large (cardb.symm ▸ size) (cardc.symm ▸ size)
    (overlaps_old K σ valid bn bb) (overlaps_old K σ valid cn cc) pair
    (radial_in_palette pos sub pr b bA bo) (radial_in_palette pos sub pt c cA co)
    (BareSpectrum.new_room hz sub cap)

/-- Every outsider of a complete odd regular polygon, except its center, lies
in a single signed homothetic copy of the core. -/
theorem single_orbit_for {m r : ℕ} (large : r+4<2*m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    (K : Subfield ℂ) (σ : K→+*K) (infield : ∀t∈grid (2*m+1),t∈K)
    (rule : ∀t : K,t^(2*m+1)=1 → σ t=t^2) {A : Finset ℂ} (sub : grid (2*m+1)⊆A)
    (cap : (palette A).card≤m+r) :
    ∃b : ℝ,A⊆insert 0 (grid (2*m+1)∪(grid (2*m+1)).image (fun ρ => ρ*(b:ℂ))) := by
  classical
  let G := grid (2*m+1)
  have pos : 0<2*m+1 := by omega
  have choose {z : ℂ} (zA : z∈A) (zn : z≠0) (out : z∉G) :
      ∃ρ∈G,∃b : ℝ,z=ρ*(b:ℂ) := axial_for (r:=r) (by omega) hz K σ infield rule z zn out
        (BareSpectrum.outsider_room hz sub zA out cap)
  by_cases nonempty : ∃z∈A,z≠0 ∧ z∉G
  · obtain ⟨z,zA,zn,zo⟩ := nonempty
    obtain ⟨ρ,hr,b,repr⟩ := choose zA zn zo
    have bn : b≠0 := by rintro rfl;exact zn (by simpa using repr)
    refine ⟨b,?_⟩
    intro x hx
    by_cases zero : x=0
    · exact Finset.mem_insert.mpr (Or.inl zero)
    by_cases old : x∈G
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ old)
    obtain ⟨τ,ht,c,other⟩ := choose hx zero old
    have cn : c≠0 := by rintro rfl;exact zero (by simpa using other)
    have eq := unique_radius large hz K σ (valid_traces pos K σ infield rule) sub cap hr ht
      bn cn (repr ▸ zA) (other ▸ hx) (repr ▸ zo) (other ▸ old)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨τ,ht,by simpa [eq] using other.symm⟩))
  · refine ⟨0,?_⟩
    intro x hx
    by_cases zero : x=0
    · exact Finset.mem_insert.mpr (Or.inl zero)
    have present : x∈G := by by_contra outside;exact nonempty ⟨x,hx,zero,outside⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ present)


theorem geometry {m : ℕ} (large : 7≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (cap : (palette A).card+5≤3*m) :
    (∃b : ℝ,A⊆insert 0 (grid (2*m+1)∪(grid (2*m+1)).image (fun ρ => ρ*(b:ℂ)))) ∧
      A.card≤2*(2*m+1)+1 := by
  have pos : 0<2*m+1 := by omega
  letI : NeZero (2*m+1) := ⟨by omega⟩
  obtain ⟨σ,rule⟩ := physical_double hz (show Odd (2*m+1) from ⟨m,by omega⟩)
  obtain ⟨b,cover⟩ := single_orbit_for (r:=2*m-5) (by omega) hz (circleField ζ).toSubfield
    σ.toRingEquiv.toRingHom (fun t ht => root_mem hz ((mem_grid pos).mp ht)) rule sub (by omega)
  exact ⟨⟨b,cover⟩,population hz A b cover⟩

#print axioms overlaps_old
#print axioms unique_radius
#print axioms single_orbit_for
#print axioms geometry

end Erdos132.BareOddGeometry
