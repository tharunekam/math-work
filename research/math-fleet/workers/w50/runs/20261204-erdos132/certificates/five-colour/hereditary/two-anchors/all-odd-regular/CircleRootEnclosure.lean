import RegularCoreRecognition
import CircleMajority

namespace Erdos132.CircleRootEnclosure
open Finset RegularCoreRecognition
open CircleIncidence (Plane)
open RegularRingCoordinates (chart polygon rootValue)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

/-- Translate the center to zero and regard a nonzero coordinate as a unit. -/
noncomputable def encode (o x : Plane) : ℂˣ :=
  if h : relative o x=0 then 1 else Units.mk0 (relative o x) h

noncomputable def units (B : Finset Plane) (o : Plane) : Finset ℂˣ := B.image (encode o)

private theorem nonzero {B : Finset Plane} {o x : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (hx : x∈B) : relative o x≠0 := by
  intro zero
  have n := (relative_norm o x).trans (circle x hx)
  rw [zero,norm_zero] at n
  linarith

private theorem value {B : Finset Plane} {o x : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (hx : x∈B) :
    (encode o x : ℂ)=relative o x := by
  simp [encode,nonzero positive circle hx]

theorem units_card {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) : (units B o).card=B.card := by
  apply card_image_iff.mpr
  intro x hx y hy h
  apply relative_inj o
  simpa only [value positive circle hx,value positive circle hy] using
    congrArg (fun z : ℂˣ => (z:ℂ)) h

theorem data_quotient {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) {q : ℂˣ}
    (hq : q∈units B o/units B o) :
    ‖(q:ℂ)‖=1 ∧ (q≠1 → r*‖(q:ℂ)-1‖∈spectrum B) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_div.mp hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have nx := (relative_norm o x).trans (circle x hx)
  have ny := (relative_norm o y).trans (circle y hy)
  constructor
  · rw [Units.val_div_eq_div_val,value positive circle hx,value positive circle hy,norm_div,nx,ny,
      div_self positive.ne']
  · intro ne
    have xy : x≠y := by rintro rfl;exact ne (div_self _)
    apply mem_image.mpr
    refine ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,xy⟩,?_⟩
    change dist x y=r*‖((encode o x/encode o y : ℂˣ):ℂ)-1‖
    rw [Units.val_div_eq_div_val,value positive circle hx,value positive circle hy,←relative_chord o x y]
    have fac : relative o x-relative o y=(relative o x/relative o y-1)*relative o y := by
      field_simp [nonzero positive circle hy] <;> ring
    rw [fac,norm_mul,ny,mul_comm]

private theorem same_chord {q s : ℂˣ} (nq : ‖(q:ℂ)‖=1) (ns : ‖(s:ℂ)‖=1)
    (distances : ‖(q:ℂ)-1‖=‖(s:ℂ)-1‖) : q=s ∨ q=s⁻¹ := by
  by_cases eq : q=s
  · exact Or.inl eq
  have pair := chord_pair (x:=1) (y:=(q:ℂ)) (z:=(s:ℂ)) one_ne_zero
    (fun h => eq (Units.ext h)) (by simpa only [norm_one] using nq) (by simpa only [norm_one] using ns)
    (by simpa only [norm_sub_rev (1:ℂ) (q:ℂ),norm_sub_rev (1:ℂ) (s:ℂ)] using distances)
  have product : q*s=1 := Units.ext (by simpa only [Units.val_mul,Units.val_one,one_pow] using pair)
  right
  calc
    q=q*s*s⁻¹ := by simp
    _ = s⁻¹ := by rw [product,one_mul]

/-- Each positive Euclidean chord length consumes at most two nonidentity
angular quotients. Identity is counted exactly once when the set is nonempty. -/
theorem quotient_card {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) :
    (units B o/units B o).card≤2*(spectrum B).card+1 := by
  classical
  let Q := units B o/units B o
  let tag (g : ℂˣ) := r*‖(g:ℂ)-1‖
  have covers (g : ℂˣ) (hg : g∈Q.erase 1) : tag g∈spectrum B :=
    (data_quotient positive circle (mem_erase.mp hg).2).2 (mem_erase.mp hg).1
  have count := card_eq_sum_card_fiberwise covers
  have cap (d : ℝ) : ((Q.erase 1).filter (fun g => tag g=d)).card≤2 := by
    let F := (Q.erase 1).filter (fun g => tag g=d)
    change F.card≤2
    rcases F.eq_empty_or_nonempty with empty | inhabited
    · rw [empty,card_empty];omega
    obtain ⟨s,hs⟩ := inhabited
    have only : F⊆{s,s⁻¹} := by
      intro q hq
      obtain ⟨qe,atQ⟩ := mem_filter.mp hq
      obtain ⟨se,atS⟩ := mem_filter.mp hs
      have eq : ‖(q:ℂ)-1‖=‖(s:ℂ)-1‖ := mul_left_cancel₀ positive.ne' (atQ.trans atS.symm)
      have pair := same_chord (data_quotient positive circle (mem_erase.mp qe).2).1
        (data_quotient positive circle (mem_erase.mp se).2).1 eq
      simpa only [mem_insert,mem_singleton] using pair
    exact (card_le_card only).trans card_le_two
  have upper : (Q.erase 1).card≤(spectrum B).card*2 := by
    rw [count]
    calc
      _ ≤ ∑_d∈spectrum B,(2:ℕ) := sum_le_sum (fun d _ => cap d)
      _ = _ := by simp
  change Q.card≤2*(spectrum B).card+1
  by_cases one : 1∈Q
  · rw [card_erase_of_mem one] at upper;omega
  · rw [erase_eq_of_notMem one] at upper;omega

/-- Explicit positive order keeps the finite regular set available outside
a local typeclass binder. -/
noncomputable def polygonOf (n : ℕ) (hn : 0<n) (c a : ℂ) (ha : a≠0) : Finset Plane :=
  @polygon n ⟨hn.ne'⟩ c a ha

theorem polygonOf_card (n : ℕ) (hn : 0<n) (c a : ℂ) (ha : a≠0) :
    (polygonOf n hn c a ha).card=n := @RegularRingCoordinates.polygon_card n ⟨hn.ne'⟩ c a ha

/-- A small quotient set in the nonzero complex numbers is exactly the
full group of complex units satisfying the indicated power equation. -/
theorem quotient_iff_pow (X : Finset ℂˣ) (inhabited : X.Nonempty)
    (small : 2*(X/X).card<3*X.card) (q : ℂˣ) :
    q∈X/X ↔ q^(X/X).card=1 := by
  classical
  let N := (X/X).card
  obtain ⟨v,hv⟩ := inhabited
  have hOne : (1:ℂˣ)∈X/X := Finset.mem_div.mpr ⟨v,hv,v,hv,div_self _⟩
  have positive : 0<N := card_pos.mpr ⟨1,hOne⟩
  letI : NeZero N := ⟨positive.ne'⟩
  letI : Fintype (rootsOfUnity N ℂ) := RegularRingCoordinates.rootsFintype N
  let H := CircleMajority.quotientSubgroup X ⟨v,hv⟩ small
  have order : Nat.card H=N := by
    change Nat.card ↥(X/X)=(X/X).card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have powers (t : ℂˣ) (ht : t∈X/X) : t^N=1 := by
    let h : H := ⟨t,ht⟩
    have p : h^(Nat.card H)=1 := pow_card_eq_one'
    rw [order] at p
    exact congrArg Subtype.val p
  let U := (univ : Finset (rootsOfUnity N ℂ)).image (fun t => (t:ℂˣ))
  have inc : X/X⊆U := by
    intro t ht
    let u : rootsOfUnity N ℂ := ⟨t,(mem_rootsOfUnity N t).mpr (powers t ht)⟩
    exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have cardU : U.card=N := by
    dsimp [U]
    rw [card_image_of_injective _ Subtype.val_injective,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  have exactSet : X/X=U := eq_of_subset_of_card_le inc (le_of_eq cardU)
  constructor
  · exact powers q
  · intro root
    rw [exactSet]
    let t : rootsOfUnity N ℂ := ⟨q,(mem_rootsOfUnity N q).mpr root⟩
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩

/-- An angular quotient subgroup of order N embeds all sites, physically,
in one rotated and scaled full regular N-gon about the original center. -/
theorem group_cover {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (nonempty : B.Nonempty)
    (small : 2*(units B o/units B o).card<3*(units B o).card) :
    ∃ hn : 0<(units B o/units B o).card, ∃ a : ℂ, ∃ ha : a≠0,
      ‖a‖=r ∧ B⊆polygonOf (units B o/units B o).card hn (chart.symm o) a ha := by
  classical
  let X := units B o
  obtain ⟨v,hv⟩ := nonempty
  have ev : encode o v∈X := mem_image_of_mem _ hv
  have contains_one : (1 : ℂˣ)∈X/X := Finset.mem_div.mpr ⟨_,ev,_,ev,div_self _⟩
  let N := (X/X).card
  have hn : 0<N := card_pos.mpr ⟨1,contains_one⟩
  have root (t : ℂˣ) (ht : t∈X/X) : t^N=1 :=
    (quotient_iff_pow X ⟨_,ev⟩ small t).mp ht
  let a := relative o v
  have ha : a≠0 := nonzero positive circle hv
  refine ⟨hn,a,ha,(relative_norm o v).trans (circle v hv),?_⟩
  intro y hy
  have ey : encode o y∈X := mem_image_of_mem _ hy
  let q := encode o y/encode o v
  have hq : q∈rootsOfUnity N ℂ := (mem_rootsOfUnity N q).mpr (root q (Finset.mem_div.mpr ⟨_,ey,_,ev,rfl⟩))
  let u : rootsOfUnity N ℂ := ⟨q,hq⟩
  apply mem_map.mpr
  refine ⟨u,mem_univ _,?_⟩
  change chart (chart.symm o+a*((encode o y/encode o v : ℂˣ):ℂ))=y
  rw [Units.val_div_eq_div_val,value positive circle hy,value positive circle hv]
  have scale : a*(relative o y/relative o v)=relative o y := by dsimp [a];field_simp [nonzero positive circle hv] <;> ring
  have translate : chart.symm o+relative o y=chart.symm y := by dsimp [relative];ring
  rw [scale,translate,chart.apply_symm_apply]

/-- A circle set with 4s+2 < 3n lies on an explicit regular polygon with
between n and 2s+1 vertices, where s is its number of physical lengths. -/
theorem regular_cover {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (few : 4*(spectrum B).card+2<3*B.card) :
    ∃ N : ℕ, ∃ hn : 0<N, B.card≤N ∧ N≤2*(spectrum B).card+1 ∧
      ∃ a : ℂ, ∃ ha : a≠0, B⊆polygonOf N hn (chart.symm o) a ha := by
  have rule := quotient_card positive circle
  have card := units_card positive circle
  have small : 2*(units B o/units B o).card<3*(units B o).card := by omega
  have inhabited : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨hn,a,ha,_,sub⟩ := group_cover positive circle inhabited small
  have low := card_le_card sub
  rw [polygonOf_card] at low
  exact ⟨_,hn,low,rule,a,ha,sub⟩

/-- A recovered polygon does not add any chord labels: every angular quotient
of its roots already occurs between two original sites. -/
theorem spectrum_full {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (nonempty : B.Nonempty)
    (small : 2*(units B o/units B o).card<3*(units B o).card)
    {N : ℕ} (hn : 0<N) (order : (units B o/units B o).card=N)
    {a : ℂ} (ha : a≠0) (scale : ‖a‖=r) (sub : B⊆polygonOf N hn (chart.symm o) a ha) :
    spectrum B=spectrum (polygonOf N hn (chart.symm o) a ha) := by
  classical
  letI : NeZero N := ⟨hn.ne'⟩
  apply subset_antisymm
  · intro d hd
    obtain ⟨⟨x,y⟩,pair,codes⟩ := mem_image.mp hd
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,codes⟩
  · intro d hd
    obtain ⟨⟨x,y⟩,pair,atD⟩ := mem_image.mp hd
    change dist x y=d at atD
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    obtain ⟨i,_,ei⟩ := mem_map.mp hx
    obtain ⟨j,_,ej⟩ := mem_map.mp hy
    let q : ℂˣ := ((i/j : rootsOfUnity N ℂ):ℂˣ)
    have distinct : i≠j := by
      intro h
      exact ne (ei.symm.trans ((congrArg (RegularRingCoordinates.site N (chart.symm o) a ha) h).trans ej))
    have nq : q≠1 := fun h => distinct (div_eq_one.mp (Subtype.ext h : (i/j : rootsOfUnity N ℂ)=1))
    have Xn : (units B o).Nonempty := by
      obtain ⟨u,hu⟩ := nonempty
      exact ⟨encode o u,mem_image_of_mem _ hu⟩
    have power : q^N=1 := (mem_rootsOfUnity N q).mp (i/j).property
    have inQ : q∈units B o/units B o :=
      (quotient_iff_pow _ Xn small q).mpr (by rw [order];exact power)
    have old := (data_quotient positive circle inQ).2 nq
    have eq := RegularRingCoordinates.internal_distance (chart.symm o) a ha i j
    change dist (RegularRingCoordinates.site N (chart.symm o) a ha i)
      (RegularRingCoordinates.site N (chart.symm o) a ha j)=‖a‖*‖(q:ℂ)-1‖ at eq
    rw [ei,ej,scale] at eq
    rw [←eq,atD] at old
    exact old

/-- Directly usable form for a large cocircular subset of a larger planar
configuration, retaining the radius, ambient cover, and every old chord. -/
theorem cover_with_full_spectrum {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (nonempty : B.Nonempty)
    (small : 2*(units B o/units B o).card<3*(units B o).card) :
    ∃ hn : 0<(units B o/units B o).card, ∃ a : ℂ, ∃ ha : a≠0,
      ‖a‖=r ∧ B⊆polygonOf (units B o/units B o).card hn (chart.symm o) a ha ∧
      spectrum B=spectrum (polygonOf (units B o/units B o).card hn (chart.symm o) a ha) := by
  obtain ⟨hn,a,ha,norm,sub⟩ := group_cover positive circle nonempty small
  exact ⟨hn,a,ha,norm,sub,spectrum_full positive circle nonempty small hn rfl ha norm sub⟩

/-- Every even concyclic minimizer is the whole regular n-gon or exactly
one vertex short of a regular (n+1)-gon, with the same geometric center. -/
theorem even_extremizer {m : ℕ} (hm : 2≤m) {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (size : B.card=2*m)
    (minimal : (spectrum B).card≤m) :
    ∃ a : ℂ, ∃ ha : a≠0,
      B=polygonOf (2*m) (by omega) (chart.symm o) a ha ∨
      ∃ x∈polygonOf (2*m+1) (by omega) (chart.symm o) a ha,
        B=(polygonOf (2*m+1) (by omega) (chart.symm o) a ha).erase x := by
  classical
  obtain ⟨N,hn,lo,hi,a,ha,sub⟩ := regular_cover positive circle (by omega)
  refine ⟨a,ha,?_⟩
  have orders : N=2*m ∨ N=2*m+1 := by omega
  rcases orders with rfl | rfl
  · left
    apply eq_of_subset_of_card_le sub
    rw [polygonOf_card,size]
  · right
    let P := polygonOf (2*m+1) hn (chart.symm o) a ha
    have cp : P.card=2*m+1 := polygonOf_card _ _ _ _ _
    have one : (P \ B).card=1 := by rw [card_sdiff_of_subset sub,cp,size];omega
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have outside : x∈P \ B := by rw [hx];exact mem_singleton_self _
    obtain ⟨inP,notB⟩ := mem_sdiff.mp outside
    refine ⟨x,inP,?_⟩
    apply Finset.ext
    intro z
    constructor
    · intro old
      exact mem_erase.mpr ⟨fun e => notB (e ▸ old),sub old⟩
    · intro kept
      obtain ⟨ne,zP⟩ := mem_erase.mp kept
      by_contra miss
      have diff : z∈P \ B := mem_sdiff.mpr ⟨zP,miss⟩
      rw [hx,mem_singleton] at diff
      exact ne diff

end Erdos132.CircleRootEnclosure
#print axioms Erdos132.CircleRootEnclosure.units_card
#print axioms Erdos132.CircleRootEnclosure.quotient_card
#print axioms Erdos132.CircleRootEnclosure.quotient_iff_pow
#print axioms Erdos132.CircleRootEnclosure.group_cover
#print axioms Erdos132.CircleRootEnclosure.regular_cover
#print axioms Erdos132.CircleRootEnclosure.spectrum_full
#print axioms Erdos132.CircleRootEnclosure.cover_with_full_spectrum
#print axioms Erdos132.CircleRootEnclosure.even_extremizer
