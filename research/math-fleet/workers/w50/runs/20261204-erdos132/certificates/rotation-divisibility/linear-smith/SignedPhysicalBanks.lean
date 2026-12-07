import SignedBankCounting
import SignedRectangles
import OMAStatements.S_erdos_132

namespace Erdos132.SignedPhysicalBanks

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical Pointwise

variable {G : Type*} [AddCommGroup G]

/-- Every physical length determines its endpoint difference up to sign. -/
def Compatible (A : Finset Plane) (f : Plane → G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, dist x y = dist z w →
    f x-f y = f z-f w ∨ f x-f y = f w-f z

/-- Every pair with distinct labels has a length whose canonical unordered
multiplicity exceeds the number of sites. -/
def Abundant (A : Finset Plane) (f : Plane → G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, f x ≠ f y → A.card < pairMultiplicity A (dist x y)

theorem bank_maxima (A : Finset Plane) (f : Plane → G)
    (compat : Compatible A f) (abund : Abundant A f) :
    (((A.image f)-(A.image f)).erase 0).card*(A.card+1) ≤
        2*(((A.image f).card-1)*A.card) := by
  classical
  let S := A.image f
  let C (i : G) := A.filter (fun x => f x=i)
  let vals (g : G) := (A.offDiag.filter (fun e => f e.1-f e.2=g)).image
    (fun e => dist e.1 e.2)
  let pick (g : G) := if h : (vals g).Nonempty then (vals g).max' h else 0
  have realize {g : G} (hg : g∈(S-S).erase 0) :
      ∃ x∈A, ∃ y∈A, f x-f y=g ∧ dist x y=pick g := by
    obtain ⟨gn,hd⟩ := mem_erase.mp hg
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have xy : x≠y := fun eq => gn (sub_eq_zero.mpr (congrArg f eq))
    have hvv : dist x y∈vals (f x-f y) := mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,hy,xy⟩,rfl⟩,rfl⟩
    have non := nonempty_of_mem hvv
    have best : pick (f x-f y) ∈ vals (f x-f y) := by
      simpa only [pick,dif_pos non] using max'_mem (vals (f x-f y)) non
    obtain ⟨⟨z,w⟩,hf,eq⟩ := mem_image.mp best
    obtain ⟨ha,step⟩ := mem_filter.mp hf
    obtain ⟨hz,hw,_⟩ := mem_offDiag.mp ha
    exact ⟨z,hz,w,hw,step,eq⟩
  have max_ge (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (ne : f x≠f y) : dist x y ≤ pick (f x-f y) := by
    have hv : dist x y ∈ vals (f x-f y) := mem_image.mpr ⟨(x,y), mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,hy,fun eq => ne (congrArg f eq)⟩,rfl⟩,rfl⟩
    have non := nonempty_of_mem hv
    simpa only [pick,dif_pos non] using (le_max' (vals (f x-f y)) _ hv)
  let E := A.offDiag.filter (fun e => f e.1≠f e.2 ∧ dist e.1 e.2=pick (f e.1-f e.2))
  have labels (e : Plane×Plane) (he : e∈E) : (f e.1,f e.2)∈S.offDiag := by
    obtain ⟨ha,hn,_⟩ := mem_filter.mp he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp ha
    exact mem_offDiag.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,hn⟩
  have lower (g : G) (hg : g∈(S-S).erase 0) :
      A.card+1 ≤ (E.filter (fun e => f e.1-f e.2=g)).card := by
    let F := E.filter (fun e => f e.1-f e.2=g)
    obtain ⟨x,hx,y,hy,step,hit⟩ := realize hg
    have gn := (mem_erase.mp hg).1
    have neq (a b : Plane) (eq : f a-f b=g) : f a≠f b :=
      fun h => gn (eq.symm.trans (sub_eq_zero.mpr h))
    have include_edge (a : Plane) (ha : a∈A) (b : Plane) (hb : b∈A)
        (diff : f a-f b=g) (d : dist a b=pick g) : (a,b)∈F := by
      have hn := neq a b diff
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨ha,hb,fun eq => hn (congrArg f eq)⟩,hn,by simpa only [diff] using d⟩,diff⟩
    have incl : A.offDiag.filter (fun e => dist e.1 e.2=pick g) ⊆ F∪F.image Prod.swap := by
      rintro ⟨a,b⟩ he
      obtain ⟨hab,distEq⟩ := mem_filter.mp he
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
      rcases compat a ha b hb x hx y hy (distEq.trans hit.symm) with direct|rev
      · exact mem_union_left _ (include_edge a ha b hb (direct.trans step) distEq)
      · have rev' : f b-f a=g := by
          calc f b-f a = -(f a-f b) := (neg_sub _ _).symm
               _ = -(f y-f x) := congrArg Neg.neg rev
               _ = f x-f y := neg_sub _ _
               _ = g := step
        exact mem_union_right _ (mem_image.mpr ⟨(b,a),include_edge b hb a ha rev'
          ((dist_comm _ _).trans distEq),rfl⟩)
    have bound := (card_le_card incl).trans (card_union_le _ _)
    have img : (F.image Prod.swap).card ≤ F.card := card_image_le
    have freq : A.card < pairMultiplicity A (pick g) := by
      rw [←hit]
      exact abund x hx y hy (neq x y step)
    change A.card < (A.offDiag.filter (fun e => dist e.1 e.2=pick g)).card/2 at freq
    change A.card+1 ≤ F.card
    omega
  have upper (p : G×G) (hp : p∈S.offDiag) :
      (E.filter (fun e => (f e.1,f e.2)=p)).card ≤ (C p.1).card+(C p.2).card := by
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp hp
    have ds : Disjoint (C p.1) (C p.2) := by
      apply disjoint_left.mpr
      intro x h1 h2
      exact ne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have diff : p.1-p.2 ∈ (S-S).erase 0 := mem_erase.mpr
      ⟨sub_ne_zero.mpr ne,mem_sub.mpr ⟨_,hu,_,hv,rfl⟩⟩
    obtain ⟨x,_,y,_,step,hit⟩ := realize diff
    have pos : 0 < pick (p.1-p.2) := by
      rw [←hit]
      apply dist_pos.mpr
      intro eq
      have z : f x-f y=0 := sub_eq_zero.mpr (congrArg f eq)
      exact (mem_erase.mp diff).1 (step.symm.trans z)
    apply le_trans _ (SignedRectangles.rectangular_max (C p.1) (C p.2) ds _ pos ?_)
    · apply card_le_card
      rintro ⟨a,b⟩ he
      obtain ⟨hE,eq⟩ := mem_filter.mp he
      have ea : f a=p.1 := congrArg Prod.fst eq
      have eb : f b=p.2 := congrArg Prod.snd eq
      obtain ⟨ho,_,hd⟩ := mem_filter.mp hE
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp ho
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨ha,ea⟩,mem_filter.mpr ⟨hb,eb⟩⟩,by simpa only [ea,eb] using hd⟩
    · intro a ha b hb
      obtain ⟨hA,ea⟩ := mem_filter.mp ha
      obtain ⟨hB,eb⟩ := mem_filter.mp hb
      have hn : f a≠f b := fun eq => ne (ea.symm.trans (eq.trans eb))
      simpa only [ea,eb] using max_ge a hA b hB hn
  exact SignedBankCounting.double_count E S (fun i => (C i).card) A.card
    (fun e => f e.1) (fun e => f e.2) labels (card_eq_sum_card_image f A).symm lower upper

theorem difference_cap (A : Finset Plane) (f : Plane → G)
    (compat : Compatible A f) (abund : Abundant A f) (many : 2 ≤ (A.image f).card) :
    (A.image f-A.image f).card+2 ≤ 2*(A.image f).card :=
  SignedBankCounting.strict_cap _ _ many (bank_maxima A f compat abund)

#print axioms bank_maxima
#print axioms difference_cap
end Erdos132.SignedPhysicalBanks
