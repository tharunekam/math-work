import RegularCircleWitness
import OptionalCircleProfile

namespace Erdos132.DenseRegularPolygon
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open RegularRingCoordinates (chart site rootValue internal_distance)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

private theorem members {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset G) (dense : Fintype.card G<2*I.card) (q : G) :
    ∃i∈I, ∃j∈I, i/j=q := by
  classical
  let f : G ↪ G := ⟨fun z=>q*z,fun _ _ h=>mul_left_cancel h⟩
  have meet : (I∩I.map f).Nonempty :=
    inter_nonempty_of_card_lt_card_add_card (subset_univ I) (subset_univ (I.map f))
      (by simpa only [card_univ,card_map,two_mul] using dense)
  obtain ⟨i,hi⟩:=meet
  obtain ⟨ii,im⟩:=mem_inter.mp hi
  obtain ⟨j,ij,eq⟩:=mem_map.mp im
  refine ⟨i,ii,j,ij,?_⟩
  change q*j=i at eq
  rw [←eq]
  simp

theorem spectrum_full {t : ℕ} (ht : 0<t) (o : Plane) {a : ℂ} (ha : a≠0)
    (B : Finset Plane) (sub : B⊆polygonOf t ht (chart.symm o) a ha)
    (dense : t<2*B.card) :
    spectrum B=spectrum (polygonOf t ht (chart.symm o) a ha) := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  letI : Fintype (rootsOfUnity t ℂ) := RegularRingCoordinates.rootsFintype t
  let f:=site t (chart.symm o) a ha
  let I:=(univ : Finset (rootsOfUnity t ℂ)).filter (fun j=>f j∈B)
  have image : I.map f=B := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=mem_map.mp h
      exact (mem_filter.mp hj).2
    · intro h
      obtain ⟨j,_,eq⟩:=mem_map.mp (sub h)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ h⟩,eq⟩
  have sizeI : I.card=B.card := by rw [←image,card_map]
  have st : Fintype.card (rootsOfUnity t ℂ)=t := by rw [←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  apply subset_antisymm
  · intro d hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,atD⟩
  · intro d hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    obtain ⟨i,_,rfl⟩:=mem_map.mp hx
    obtain ⟨j,_,rfl⟩:=mem_map.mp hy
    change dist (f i) (f j)=d at atD
    obtain ⟨u,hu,v,hv,ratio⟩:=members I (by omega) (i/j)
    have old : u≠v := by
      intro eq
      rw [eq,div_self] at ratio
      exact ne (congrArg f (div_eq_one.mp ratio.symm))
    have same : dist (f u) (f v)=dist (f i) (f j) := by
      dsimp only [f]
      rw [internal_distance,internal_distance,ratio]
    exact mem_image.mpr ⟨(f u,f v),mem_offDiag.mpr ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,
      f.injective.ne old⟩,same.trans atD⟩

theorem scaled_spectrum {t : ℕ} (ht : 0<t) (o : Plane) {a : ℂ} (ha : a≠0) :
    spectrum (polygonOf t ht (chart.symm o) a ha)=
      (spectrum (RegularCircleWitness.model t ht o)).image (fun d=>‖a‖*d) := by
  classical
  letI : NeZero t:=⟨ht.ne'⟩
  let f:=site t (chart.symm o) a ha
  let g:=site t (chart.symm o) 1 one_ne_zero
  have scale (x y : rootsOfUnity t ℂ) : dist (f x) (f y)=‖a‖*dist (g x) (g y) := by
    dsimp only [f,g]
    rw [internal_distance,internal_distance,norm_one,one_mul]
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    obtain ⟨i,_,rfl⟩:=mem_map.mp hx
    obtain ⟨j,_,rfl⟩:=mem_map.mp hy
    change dist (f i) (f j)=d at atD
    refine mem_image.mpr ⟨dist (g i) (g j),mem_image.mpr ⟨(g i,g j),mem_offDiag.mpr
      ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,mem_map.mpr ⟨j,mem_univ _,rfl⟩,
       g.injective.ne (fun eq=>ne (congrArg f eq))⟩,rfl⟩,(scale i j).symm.trans atD⟩
  · intro hd
    obtain ⟨l,obs,rfl⟩:=mem_image.mp hd
    obtain ⟨⟨x,y⟩,off,atL⟩:=mem_image.mp obs
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    obtain ⟨i,_,rfl⟩:=mem_map.mp hx
    obtain ⟨j,_,rfl⟩:=mem_map.mp hy
    change dist (g i) (g j)=l at atL
    refine mem_image.mpr ⟨(f i,f j),mem_offDiag.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,
      mem_map.mpr ⟨j,mem_univ _,rfl⟩,f.injective.ne (fun eq=>ne (congrArg g eq))⟩,?_⟩
    exact (scale i j).trans (congrArg (fun z : ℝ=>‖a‖*z) atL)

theorem number {t : ℕ} (ht : 0<t) (o : Plane) {a : ℂ} (ha : a≠0) :
    (spectrum (polygonOf t ht (chart.symm o) a ha)).card=t/2 := by
  classical
  rw [scaled_spectrum ht o ha,card_image_of_injective _ (fun _ _ eq=>mul_left_cancel₀ (norm_pos_iff.mpr ha).ne' eq)]
  have left:=RegularCircleWitness.regular_attains_half ht o
  have lower : (rareDistances (RegularCircleWitness.model t ht o)).card≤
      (spectrum (RegularCircleWitness.model t ht o)).card := card_le_card (filter_subset _ _)
  have upper:=RegularCircleWitness.spectrum_upper ht o
  omega

theorem radius_iff {t : ℕ} (ht : 0<t) (o : Plane) {a : ℂ} (ha : a≠0) :
    ‖a‖∈spectrum (polygonOf t ht (chart.symm o) a ha) ↔ 6∣t := by
  classical
  letI : NeZero t:=⟨ht.ne'⟩
  constructor
  · intro old
    obtain ⟨⟨x,y⟩,off,atR⟩:=mem_image.mp old
    obtain ⟨hx,hy,_⟩:=mem_offDiag.mp off
    obtain ⟨u,_,rfl⟩:=mem_map.mp hx
    obtain ⟨v,_,rfl⟩:=mem_map.mp hy
    change dist (site t (chart.symm o) a ha u) (site t (chart.symm o) a ha v)=‖a‖ at atR
    rw [internal_distance] at atR
    have chord : ‖rootValue (u/v)-1‖=1 :=
      mul_left_cancel₀ (norm_pos_iff.mpr ha).ne' (atR.trans (mul_one _).symm)
    have pr:=CircleOrderSix.equilateral_primitive (RegularRingCoordinates.root_norm (u/v)) chord
    exact pr.dvd_of_pow_eq_one ((mem_rootsOfUnity' t ((u/v:rootsOfUnity t ℂ):ℂˣ)).mp (u/v).property)
  · intro six
    have h1:=RegularCircleWitness.hex_in_model ht six o (1:Fin 6)
    have h2:=RegularCircleWitness.hex_in_model ht six o (2:Fin 6)
    have different:= (RegularCircleWitness.hex_injective o).ne (by decide : (1:Fin 6)≠2)
    have left : (1:ℝ)∈spectrum (RegularCircleWitness.model t ht o) := mem_image.mpr
      ⟨(RegularCircleWitness.hex o 1,RegularCircleWitness.hex o 2),mem_offDiag.mpr ⟨h1,h2,different⟩,
       RegularCircleWitness.sides (by decide) o⟩
    rw [scaled_spectrum ht o ha]
    exact mem_image.mpr ⟨1,left,mul_one _⟩

/-- The angular ratio of any two points in a regular t-gon is a t-th
root of unity. The quotient set of a subset therefore has size at most t. -/
theorem order_bound {t : ℕ} (ht : 0<t) (o : Plane) {a : ℂ} (ha : a≠0)
    (B : Finset Plane) (sub : B⊆polygonOf t ht (chart.symm o) a ha) :
    (units B o/units B o).card≤t := by
  classical
  letI : NeZero t:=⟨ht.ne'⟩
  letI : Fintype (rootsOfUnity t ℂ):=RegularRingCoordinates.rootsFintype t
  let T := (univ : Finset (rootsOfUnity t ℂ)).image (fun q=>(q:ℂˣ))
  have circle (x : Plane) (hx : x∈B) : dist o x=‖a‖ := by
    have h:=RegularRingCoordinates.polygon_circle t (chart.symm o) a ha x (sub hx)
    rw [chart.apply_symm_apply] at h
    exact (dist_comm o x).trans h
  have coordinate (i : rootsOfUnity t ℂ) (hi : site t (chart.symm o) a ha i∈B) :
      (encode o (site t (chart.symm o) a ha i):ℂ)=a*rootValue i := by
    rw [value (norm_pos_iff.mpr ha) circle hi]
    change chart.symm (chart (chart.symm o+a*rootValue i))-chart.symm o=a*rootValue i
    rw [chart.symm_apply_apply,add_sub_cancel_left]
  have included : units B o/units B o⊆T := by
    intro q hq
    obtain ⟨u,hu,v,hv,rfl⟩:=mem_div.mp hq
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    obtain ⟨i,_,rfl⟩:=mem_map.mp (sub hx)
    obtain ⟨j,_,rfl⟩:=mem_map.mp (sub hy)
    refine mem_image.mpr ⟨i/j,mem_univ _,Units.ext ?_⟩
    change rootValue (i/j)=((encode o _/encode o _:ℂˣ):ℂ)
    rw [RegularRingCoordinates.root_div,Units.val_div_eq_div_val,coordinate i hx,coordinate j hy]
    field_simp [ha,RegularRingCoordinates.root_ne_zero j] <;> ring
  have tcard : T.card≤t := by
    exact (card_image_le).trans (le_of_eq (by rw [card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]))
  exact (card_le_card included).trans tcard

/-- Every indicated circular label has the same rarity count throughout the
corresponding regular dense class. The erased-circle or centered formulas
hold for arbitrary subsets satisfying t+2≤2h. -/
theorem profile {t : ℕ} (ht : 0<t) (o : Plane) {a : ℂ} (ha : a≠0)
    (B : Finset Plane) (sub : B⊆polygonOf t ht (chart.symm o) a ha)
    (rich : t+2≤2*B.card) :
    (rareDistances B).card=t/2 ∧ (rareDistances (insert o B)).card=
      (if 6∣t then t/2-1 else t/2+1) := by
  classical
  letI : NeZero t:=⟨ht.ne'⟩
  have circle (x : Plane) (hx : x∈B) : dist o x=‖a‖ := by
    have h:=RegularRingCoordinates.polygon_circle t (chart.symm o) a ha x (sub hx)
    rw [chart.apply_symm_apply] at h
    exact (dist_comm o x).trans h
  have all : rareDistances B=spectrum B := by
    apply subset_antisymm (filter_subset _ _)
    intro d hd
    exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,
      TwoRingGeometry.multiplicity_on_circle B o ‖a‖ d (fun y hy=>(dist_comm y o).trans (circle y hy))⟩
  have pal:=spectrum_full ht o ha B sub (by omega)
  have card:=number ht o ha
  have bound:=order_bound ht o ha B sub
  have inserted:=OptionalCircleProfile.dense_count (norm_pos_iff.mpr ha) circle
    (card_pos.mp (by omega)) (by omega)
  rw [pal,card] at inserted
  simp only [radius_iff ht o ha] at inserted
  exact ⟨by rw [all,pal,card],inserted⟩

end Erdos132.DenseRegularPolygon
#print axioms Erdos132.DenseRegularPolygon.spectrum_full
#print axioms Erdos132.DenseRegularPolygon.scaled_spectrum
#print axioms Erdos132.DenseRegularPolygon.number
#print axioms Erdos132.DenseRegularPolygon.radius_iff
#print axioms Erdos132.DenseRegularPolygon.order_bound
#print axioms Erdos132.DenseRegularPolygon.profile
