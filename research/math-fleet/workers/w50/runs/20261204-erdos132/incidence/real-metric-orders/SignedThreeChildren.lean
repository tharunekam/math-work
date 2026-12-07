import SignedThirdStructure
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedThreeChildren
open SignedColorCapacity SignedParentCounts
variable {I D k : Type*}

theorem three_labels (T : Finset I) (digit : I→k) (size : (T.image digit).card≤3) :
    ∃ tag : I→Fin 3,∀x∈T,∀y∈T,tag x=tag y→digit x=digit y := by
  classical
  let U := T.image digit
  let e := Fintype.equivFin ↥U
  have bound : Fintype.card ↥U≤3 := by simpa [U] using size
  let tag (x : I) : Fin 3 :=
    if hx : x∈T then Fin.castLE bound (e ⟨digit x,mem_image_of_mem digit hx⟩) else 0
  refine ⟨tag,?_⟩
  intro x hx y hy h
  simp only [tag,dif_pos hx,dif_pos hy] at h
  have v := congrArg Fin.val h
  exact congrArg Subtype.val (e.injective (Fin.ext v))

noncomputable def cross (T : Finset I) (tag : I→Fin 3) : Finset (I×I) :=
  (T.product T).filter (fun q => tag q.1≠tag q.2)

theorem cross_count (T : Finset I) (tag : I→Fin 3) :
    let s := fun i => (cell T tag i).card
    (cross T tag).card=2*(s 0*s 1+s 0*s 2+s 1*s 2) := by
  classical
  let f := fun q : I×I => (tag q.1,tag q.2)
  have all : ∀q∈cross T tag,f q∈(univ : Finset (Fin 3×Fin 3)) := fun _ _ => mem_univ _
  have part := card_eq_sum_card_fiberwise (f:=f) all
  have fiber (ij : Fin 3×Fin 3) :
      ((cross T tag).filter (fun q => f q=ij)).card =
      if ij.1=ij.2 then 0 else (cell T tag ij.1).card*(cell T tag ij.2).card := by
    rcases ij with ⟨i,j⟩
    by_cases equal : i=j
    · subst j
      rw [if_pos rfl]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ mem
      obtain ⟨e,both⟩ := mem_filter.mp mem
      obtain ⟨_,diff⟩ := mem_filter.mp e
      change (tag x,tag y)=(i,i) at both
      exact diff ((congrArg Prod.fst both).trans (congrArg Prod.snd both).symm)
    · rw [if_neg equal,←card_product]
      apply congrArg card
      ext q
      rcases q with ⟨x,y⟩
      simp only [f,cross,cell,mem_filter,mem_product,Prod.mk.injEq]
      constructor
      · exact fun h => ⟨⟨h.1.1.1,h.2.1⟩,⟨h.1.1.2,h.2.2⟩⟩
      · rintro ⟨⟨mx,tx⟩,my,ty⟩
        exact ⟨⟨⟨mx,my⟩,fun eq => equal (tx.symm.trans (eq.trans ty))⟩,tx,ty⟩
  dsimp only
  rw [part]
  simp_rw [fiber]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]
  all_goals ring

theorem sites_count (T : Finset I) (tag : I→Fin 3) :
    T.card=(cell T tag 0).card+(cell T tag 1).card+(cell T tag 2).card := by
  classical
  have all : ∀x∈T,tag x∈(univ : Finset (Fin 3)) := fun _ _ => mem_univ _
  have eq := card_eq_sum_card_fiberwise (f:=tag) all
  simp [Fin.sum_univ_succ,←add_assoc] at eq
  exact eq

/-- An unordered family of distinct labels using only cross-child pairs
is bounded by the complete tripartite graph on the three actual fibers. -/
theorem upper (T : Finset I) (tag : I→Fin 3) (color : I→I→D) (C : Finset D)
    (sym : ∀x y,color x y=color y x)
    (between : ∀x∈T,∀y∈T,x≠y→color x y∈C→tag x≠tag y) :
    let s := fun i => (cell T tag i).card
    (∑d∈C,pairCount T color d)≤s 0*s 1+s 0*s 2+s 1*s 2 := by
  classical
  let E := T.offDiag.filter (fun p => color p.1 p.2∈C)
  let f := fun p : I×I => color p.1 p.2
  have found : ∀p∈E,f p∈C := fun _ h => (mem_filter.mp h).2
  have part := card_eq_sum_card_fiberwise (f:=f) found
  have fiber (d : D) (hd : d∈C) : E.filter (fun q => f q=d)=ordered T color d := by
    ext p
    simp only [ordered,E,f,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.symm ▸ hd⟩,h.2⟩
  have sums : (∑d∈C,(ordered T color d).card)=E.card := by
    rw [part]
    exact sum_congr rfl (fun d hd => congrArg card (fiber d hd).symm)
  have sub : E⊆cross T tag := by
    rintro ⟨x,y⟩ h
    obtain ⟨off,co⟩ := mem_filter.mp h
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp off
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mx,my⟩,between x mx y my ne co⟩
  have bound := card_le_card sub
  rw [cross_count,←sums] at bound
  simp only [twice _ color _ sym,←Finset.mul_sum] at bound
  dsimp only
  omega

theorem rich_population (T : Finset I) (digit : I→k) (small : (T.image digit).card≤3)
    (color : I→I→D) (C : Finset D) (sym : ∀x y,color x y=color y x)
    (between : ∀x∈T,∀y∈T,x≠y→color x y∈C→digit x≠digit y)
    (high : C.card*T.card<∑d∈C,pairCount T color d) : 3*C.card<T.card := by
  obtain ⟨tag,inj⟩ := three_labels T digit small
  have bound := upper T tag color C sym
    (fun x mx y my ne co eq => between x mx y my ne co (inj x mx y my eq))
  have big := high.trans_le bound
  rw [sites_count T tag] at big ⊢
  exact SignedThirdStructure.rich_size _ _ _ _ big


/-- Actual third-level population in a single physical subparent for the
whole observed signed bank. With two colors this parent has at least seven
sites, with three at least ten; neither can exceed twelve. -/
theorem physical {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (S : Finset K) (color : K→K→D) {e : K} (ne : e≠0)
    (δ : SignedKrullLevel.Residue v) (nz : δ≠0) (char : (3:SignedKrullLevel.Residue v)=0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedKrullLevel.SignedRatio v (y-x) (b-a))
    (small : ∀p a,(SignedValuationLevel.child S (SignedKrullLevel.parent v e) (SignedKrullLevel.digit v e ne) p a).card≤4)
    (sym : ∀x y,color x y=color y x) (seen : (SignedBankLabels.labels v S color ne δ).Nonempty)
    (high : ∀d∈SignedBankLabels.labels v S color ne δ,S.card<pairCount S color d) :
    let C := SignedBankLabels.labels v S color ne δ
    let group := SignedValuationLevel.subparent (SignedKrullLevel.parent v e) (SignedKrullLevel.digit v e ne) δ
    ∃p∈S.image group,3*C.card<(cell S group p).card ∧ (cell S group p).card≤12 ∧
      C.card*(cell S group p).card<∑d∈C,pairCount (cell S group p) color d := by
  classical
  let C := SignedBankLabels.labels v S color ne δ
  let digit := SignedKrullLevel.digit v e ne
  let parent := SignedKrullLevel.parent v e
  let group := SignedValuationLevel.subparent parent digit δ
  obtain ⟨p,mp,richer⟩ := SignedRichParent.physical v S color ne δ nz char signed sym seen high
  let T := cell S group p
  have count : (T.image digit).card≤3 := by
    obtain ⟨u,_,eq⟩ := mem_image.mp mp
    change ((S.filter (fun x => group x=p)).image digit).card≤3
    rw [←eq]
    exact SignedValuationLevel.subparent_digits S parent digit δ u
  have distinct (x : K) (hx : x∈T) (y : K) (hy : y∈T) (ne' : x≠y)
      (d : color x y∈C) : digit x≠digit y := by
    have support := SignedBankLabels.support v S color ne δ nz signed
      (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne'.symm d
    intro eq
    have difference := support.2
    change digit y-digit x=δ ∨ digit y-digit x= -δ at difference
    rw [eq,sub_self] at difference
    exact difference.elim (fun x => nz x.symm) (fun x => nz (neg_eq_zero.mp x.symm))
  have upper := SignedThirdStructure.size S parent digit δ 4 small mp
  exact ⟨p,mp,rich_population T digit count color C sym distinct richer,upper,richer⟩

end Erdos132.SignedThreeChildren
#print axioms Erdos132.SignedThreeChildren.cross_count
#print axioms Erdos132.SignedThreeChildren.rich_population
#print axioms Erdos132.SignedThreeChildren.physical
