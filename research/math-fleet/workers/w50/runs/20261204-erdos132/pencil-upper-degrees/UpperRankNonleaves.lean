import ChargedCircleShell
import OMAStatements.S_erdos_132

namespace PinnedPencils.ArcIncidence
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

noncomputable def neighbours (A : Finset Point) (o : Point) (d : ℝ) :=
  A.filter (fun x=>dist x o=d)

noncomputable def nonleaves (A : Finset Point) (d : ℝ) :=
  A.filter (fun x=>1<(neighbours A x d).card)

/-- Every neighbour counted here has a second incident edge on the same
length, possibly anywhere in the original configuration. -/
theorem nonleaf_neighbours (A : Finset Point) (o : Point) {d : ℝ} {K : ℕ}
    (hd : d∈top K (lengthSpectrum A)) : (neighbours (nonleaves A d) o d).card≤4*K-2 := by
  classical
  have pos : 0<K := Nat.zero_lt_of_lt (mem_top.mp hd).2
  let P : Finset ℝ := {d}
  have topP : P⊆top K (lengthSpectrum A) := by
    intro x hx
    simpa only [mem_singleton.mp hx] using hd
  have incl : neighbours (nonleaves A d) o d ⊆ charged A A P o d := by
    intro x hx
    obtain ⟨member,xo⟩ := mem_filter.mp hx
    obtain ⟨xa,degree⟩ := mem_filter.mp member
    obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp degree
    have other : ∃z∈neighbours A x d,z≠o := by
      by_cases vo : v=o
      · exact ⟨w,hw,by intro wo; exact vw (vo.trans wo.symm)⟩
      · exact ⟨v,hv,vo⟩
    obtain ⟨z,hz,zo⟩ := other
    obtain ⟨zA,zx⟩ := mem_filter.mp hz
    have xz : dist x z=d := (dist_comm _ _).trans zx
    exact mem_filter.mpr ⟨xa,xo,z,zA,zo,mem_singleton.mpr xz,xz.le⟩
  have bound := (card_le_card incl).trans (charged_card A A (fun _ h=>h) P K topP o d)
  omega

private noncomputable def rect (X W : Finset Point) (d : ℝ) :=
  (X×ˢW).filter (fun p=>dist p.1 p.2=d)

private theorem rect_card (X W : Finset Point) (d : ℝ) :
    (rect X W d).card=∑x∈X,(neighbours W x d).card := by
  classical
  calc
    _=∑p∈X×ˢW,if dist p.1 p.2=d then (1:ℕ) else 0 := (sum_boole _ _).symm
    _=∑x∈X,∑w∈W,if dist x w=d then (1:ℕ) else 0 := sum_product _ _ _
    _=_ := sum_congr rfl (fun x _=>by
      simpa only [neighbours,dist_comm x] using sum_boole (fun w=>dist x w=d) W)

private theorem swap_rect (X W : Finset Point) (d : ℝ) :
    (rect X W d).card=(rect W X d).card := by
  classical
  have swap : (rect X W d).image Prod.swap=rect W X d := by
    ext p
    constructor
    · rintro h
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hxy,dd⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,(dist_comm y x).trans dd⟩
    · rintro hp
      obtain ⟨hxy,dd⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact mem_image.mpr ⟨(p.2,p.1),mem_filter.mpr
        ⟨mem_product.mpr ⟨hy,hx⟩,(dist_comm _ _).trans dd⟩,by cases p; rfl⟩
  rw [←swap,card_image_of_injective _ Prod.swap_injective]

/-- For any upper-ranked length, the leaf-sensitive coefficient applies
even when most centres lie away from the convex hull. -/
theorem multiplicity_nonleaves (A : Finset Point) {d : ℝ} {K : ℕ}
    (hd : d∈top K (lengthSpectrum A)) :
    pairMultiplicity A d≤A.card+(2*K-2)*(nonleaves A d).card := by
  classical
  let B := nonleaves A d
  let L := A\B
  let E := A.offDiag.filter (fun p=>dist p.1 p.2=d)
  have bA : B⊆A := filter_subset _ _
  have partition : B.card+L.card=A.card := by
    have c := card_sdiff_of_subset bA
    have le := card_le_card bA
    dsimp [L]
    omega
  have edges : E⊆rect B B d ∪ (rect L A d ∪ rect A L d) := by
    intro p hp
    obtain ⟨xy,dd⟩ := mem_filter.mp hp
    obtain ⟨xA,yA,_⟩ := mem_offDiag.mp xy
    by_cases xb : p.1∈B
    · by_cases yb : p.2∈B
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨xb,yb⟩,dd⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨xA,mem_sdiff.mpr ⟨yA,yb⟩⟩,dd⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨xA,xb⟩,yA⟩,dd⟩))
  have bb : (rect B B d).card≤(4*K-2)*B.card := by
    rw [rect_card]
    calc
      _≤∑_x∈B,(4*K-2) := sum_le_sum (fun x _=>nonleaf_neighbours A x hd)
      _=_ := by simp [Nat.mul_comm]
  have la : (rect L A d).card≤L.card := by
    rw [rect_card]
    calc
      _≤∑_x∈L,1 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨xa,off⟩ := mem_sdiff.mp hx
        exact le_of_not_gt (fun degree=>off (mem_filter.mpr ⟨xa,degree⟩))
      _=_ := by simp
  have al := (swap_rect A L d).le.trans la
  have total := (card_le_card edges).trans (card_union_le _ _)
  have both := card_union_le (rect L A d) (rect A L d)
  have bound : E.card≤(4*K-2)*B.card+2*L.card := by omega
  have pos : 0<K := Nat.zero_lt_of_lt (mem_top.mp hd).2
  have coeff : 4*K-2=2*(2*K-2)+2 := by omega
  have calcEq : (4*K-2)*B.card+2*L.card=2*(A.card+(2*K-2)*B.card) := by
    rw [coeff,←partition]
    ring
  rw [calcEq] at bound
  change E.card/2≤A.card+(2*K-2)*B.card
  omega

theorem multiplicity_upper_rank (A : Finset Point) {d : ℝ} {K : ℕ}
    (hd : d∈top K (lengthSpectrum A)) :
    pairMultiplicity A d≤(2*K-1)*A.card := by
  classical
  have cap := multiplicity_nonleaves A hd
  have sub : nonleaves A d⊆A := filter_subset _ _
  have h := Nat.mul_le_mul_left (2*K-2) (card_le_card sub)
  have pos : 0<K := Nat.zero_lt_of_lt (mem_top.mp hd).2
  rw [show 2*K-1=1+(2*K-2) by omega,Nat.add_mul,Nat.one_mul]
  exact cap.trans (Nat.add_le_add_left h A.card)

end PinnedPencils.ArcIncidence
#print axioms PinnedPencils.ArcIncidence.nonleaf_neighbours
#print axioms PinnedPencils.ArcIncidence.multiplicity_nonleaves
#print axioms PinnedPencils.ArcIncidence.multiplicity_upper_rank
