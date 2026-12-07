import CircleCenterPairs
import AngularChordMultiplicity

namespace Erdos132.OptionalCircleProfile
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical Pointwise

theorem palette {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (inhabited : B.Nonempty) :
    spectrum (insert o B)=insert r (spectrum B) := by
  classical
  have outside : o∉B := by
    intro h
    have zero:=circle o h
    rw [dist_self] at zero
    linarith
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    change dist x y=d at atD
    rcases mem_insert.mp hx with rfl|bx <;> rcases mem_insert.mp hy with rfl|by'
    · exact (ne rfl).elim
    · exact mem_insert.mpr (Or.inl (atD.symm.trans (circle y by')))
    · exact mem_insert.mpr (Or.inl (atD.symm.trans ((dist_comm x o).trans (circle x bx))))
    · exact mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨bx,by',ne⟩,atD⟩)
  · intro hd
    rcases mem_insert.mp hd with rfl|old
    · obtain ⟨x,hx⟩:=inhabited
      exact mem_image.mpr ⟨(o,x),mem_offDiag.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hx,
        fun e => outside (e.symm ▸ hx)⟩,circle x hx⟩
    · obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp old
      obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
      exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨mem_insert_of_mem hx,mem_insert_of_mem hy,ne⟩,atD⟩

/-- For every nonempty circular point set, regardless of regularity, only the
old multiplicity at its own radius is needed to compute the complete set of
rare labels after adjoining the center. -/
theorem rare_set {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (inhabited : B.Nonempty) :
    rareDistances (insert o B)=(spectrum B).erase r ∪
      (if pairMultiplicity B r≤1 then {r} else ∅) := by
  classical
  have outside : o∉B := by
    intro h
    have eq:=circle o h
    rw [dist_self] at eq
    linarith
  have edges:=CircleCenterPairs.insert_center outside circle
  have count:=card_insert_of_notMem outside
  have labels:=palette hr circle inhabited
  have atR : r∈spectrum (insert o B) := labels.symm ▸ mem_insert_self _ _
  have rtest : r∈rareDistances (insert o B) ↔ pairMultiplicity B r≤1 := by
    constructor
    · intro h
      have cap:=(mem_filter.mp h).2.2
      omega
    · intro h
      exact mem_filter.mpr ⟨atR,CollinearRare.realized_pos atR,by omega⟩
  ext d
  by_cases e : d=r
  · subst d
    rw [rtest]
    by_cases h : pairMultiplicity B r≤1 <;> simp [h]
  · have other : d∈rareDistances (insert o B) ↔ d∈(spectrum B).erase r := by
      constructor
      · intro hd
        have old:= (mem_filter.mp hd).1
        rw [labels] at old
        exact mem_erase.mpr ⟨e,(mem_insert.mp old).resolve_left e⟩
      · exact fun h => CircleSharpDefect.original_rare circle h
    rw [other]
    by_cases h : pairMultiplicity B r≤1 <;> simp [h,e]

/-- An asymmetric angular step already appearing on B has at least
2|B|−|B/B| unoriented physical presentations. -/
theorem many_radius_edges {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (old : r∈spectrum B) :
    2*B.card≤(units B o/units B o).card+pairMultiplicity B r := by
  classical
  obtain ⟨⟨x,y⟩,off,atR⟩:=mem_image.mp old
  change dist x y=r at atR
  obtain ⟨hx,hy,_⟩:=mem_offDiag.mp off
  let q:=encode o x/encode o y
  let X:=units B o
  have xmem : encode o x∈X := mem_image_of_mem _ hx
  have ymem : encode o y∈X := mem_image_of_mem _ hy
  have qq : q∈X/X := Finset.mem_div.mpr ⟨_,xmem,_,ymem,rfl⟩
  have ry := (RegularCoreRecognition.relative_norm o y).trans (circle y hy)
  have nz : RegularCoreRecognition.relative o y≠0 := fun h => by rw [h,norm_zero] at ry; linarith
  have factor : RegularCoreRecognition.relative o x-RegularCoreRecognition.relative o y=
      ((q:ℂ)-1)*RegularCoreRecognition.relative o y := by
    dsimp only [q]
    rw [Units.val_div_eq_div_val,value hr circle hx,value hr circle hy]
    field_simp [nz] <;> ring
  have len:=congrArg norm factor
  rw [RegularCoreRecognition.relative_chord,norm_mul,ry,atR] at len
  have unitChord : ‖(q:ℂ)-1‖=1 :=
    mul_right_cancel₀ hr.ne' (len.symm.trans (one_mul r).symm)
  have prim:=CircleOrderSix.equilateral_primitive (data_quotient hr circle qq).1 unitChord
  have asym : q≠q⁻¹ := by
    intro same
    have unitsTwo : q^2=1 := calc
      _=q*q := pow_two q
      _=q⁻¹*q := congrArg (fun a : ℂˣ => a*q) same
      _=1 := by simp
    have two : (q:ℂ)^2=1 := by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun u : ℂˣ => (u:ℂ)) unitsTwo
    have divides:=prim.dvd_of_pow_eq_one two
    omega
  have count:=CircleMajority.quotient_representations X xmem ymem
  have inject:=AngularChordMultiplicity.partners_le_pairs (subset_refl B) hr circle q asym
  have cardX : X.card=B.card := units_card hr circle
  change 2*X.card≤(X/X).card+(CircleMajority.partners X q).card at count
  rw [cardX] at count
  rw [unitChord,mul_one] at inject
  change 2*B.card≤(X/X).card+pairMultiplicity B r
  omega

theorem dense_count {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (inhabited : B.Nonempty)
    (rich : (units B o/units B o).card+2≤2*B.card) :
    (rareDistances (insert o B)).card=
      if r∈spectrum B then (spectrum B).card-1 else (spectrum B).card+1 := by
  classical
  by_cases yes : r∈spectrum B
  · have two:=many_radius_edges hr circle yes
    have enough : ¬pairMultiplicity B r≤1 := by omega
    simp only [rare_set hr circle inhabited,if_neg enough,union_empty,if_pos yes,card_erase_of_mem yes]
  · have cap : pairMultiplicity B r=0 := by
      unfold pairMultiplicity
      have none : (B.offDiag.filter (fun p => dist p.1 p.2=r))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact yes (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
      rw [none,card_empty] <;> rfl
    have allow : pairMultiplicity B r≤1 := by omega
    simp only [rare_set hr circle inhabited,if_pos allow,erase_eq_of_notMem yes,union_singleton,
      card_insert_of_notMem yes,if_neg yes]

end Erdos132.OptionalCircleProfile
#print axioms Erdos132.OptionalCircleProfile.palette
#print axioms Erdos132.OptionalCircleProfile.rare_set
#print axioms Erdos132.OptionalCircleProfile.many_radius_edges
#print axioms Erdos132.OptionalCircleProfile.dense_count
