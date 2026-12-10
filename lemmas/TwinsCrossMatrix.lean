import TwinsBounds
import ClassifierTwinsMatrix

/-! # From a normalized incidence pair to a six-by-six matrix
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

def slot (i : Fin 12) : I := ⟨i.val / 2,by omega⟩

def cross (b : Bool) (R : Inc) (s : Bool) (i j : I) : Bool :=
  decide (∃ k l, Meet b R s k l ∧ slot k = i ∧ slot l = j)

variable {b : Bool} {R : Inc} {s : Bool}

theorem cross_iff {i j : I} : cross b R s i j = true ↔
    ∃ k l, Meet b R s k l ∧ slot k = i ∧ slot l = j := decide_eq_true_iff

theorem cross_rev (b : Bool) (R : Inc) (s : Bool) (i j : I) :
    cross b R (!s) i j = cross b R s j i := by
  apply Bool.eq_iff_iff.mpr
  rw [cross_iff,cross_iff]
  constructor
  · rintro ⟨k,l,m,rfl,rfl⟩
    exact ⟨l,k,by simpa using m.rev,rfl,rfl⟩
  · rintro ⟨k,l,m,rfl,rfl⟩
    exact ⟨l,k,m.rev,rfl,rfl⟩

theorem same_slot {i j k l : Fin 12} (h : ValidInc 35 R) (t : Trees b R)
    (u : Meet b R s i j) (v : Meet b R s k l)
    (p : slot i = slot k) (q : (slot j).val / 2 = (slot l).val / 2) :
    i = k ∧ j = l := by
  have hi := u.siblings h t v
    ((show ∀ x y, slot x = slot y → parent x = parent y by decide) _ _ p)
    ((show ∀ x y, (slot x).val / 2 = (slot y).val / 2 → arm x = arm y by decide) _ _ q)
  subst k
  exact ⟨rfl,u.right_unique h t v⟩

theorem cross_siblings (h : ValidInc 35 R) (t : Trees b R) (s : Bool)
    (i j k : I) (ne : j ≠ k) (eq : j.val / 2 = k.val / 2)
    (e : cross b R s i j = true) : cross b R s i k = false := by
  by_contra! a
  obtain ⟨u,v,m,hu,hv⟩ := cross_iff.mp e
  obtain ⟨x,y,n,hx,hy⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ a)
  subst j k
  exact ne (congrArg slot (same_slot h t m n (hu.trans hx.symm) eq).2)

theorem cross_degree (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : I) :
    degree (cross b R s i) ≤ 2 := by
  let S := univ.filter fun k => slot k = i
  let T := univ.filter fun j => cross b R s i j = true
  have witnesses (j : I) (e : j ∈ T) : ∃ k ∈ S, ∃ l, Meet b R s k l ∧ slot l = j := by
    obtain ⟨k,l,m,hk,hl⟩ := cross_iff.mp (mem_filter.mp e).2
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,l,m,hl⟩
  choose! f hf hg using witnesses
  have inj : Set.InjOn f (T : Set I) := by
    intro j hj k hk eq
    obtain ⟨l,m,hl⟩ := hg j hj
    obtain ⟨v,n,hv⟩ := hg k hk
    rw [← eq] at n
    exact hl.symm.trans ((congrArg slot (m.right_unique h t n)).trans hv)
  have sub : T.image f ⊆ S := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact hf j hj
  have two : S.card = 2 :=
    (show ∀ j : I, (univ.filter fun k => slot k = j).card = 2 by decide) i
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans two.le)

theorem cross_sum (h : ValidInc 35 R) (t : Trees b R) (s : Bool) :
    (if b then 8 else 11) ≤ ∑ i, degree (cross b R s i) := by
  let S := univ.filter fun p : Fin 12 × Fin 12 => Meet b R s p.1 p.2
  let T := univ.filter fun p : I × I => cross b R s p.1 p.2 = true
  let f := fun p : Fin 12 × Fin 12 => (slot p.1,slot p.2)
  have inj : Set.InjOn f (S : Set (Fin 12 × Fin 12)) := by
    intro a ha d hd eq
    have z := same_slot h t (mem_filter.mp ha).2 (mem_filter.mp hd).2
      (congrArg Prod.fst eq)
      (congrArg (fun p : I × I => p.2.val / 2) eq)
    exact Prod.ext z.1 z.2
  have sub : S.image f ⊆ T := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,cross_iff.mpr
      ⟨q.1,q.2,(mem_filter.mp hq).2,rfl,rfl⟩⟩
  have marks : marked b R s ⊆ S.image Prod.snd := by
    intro j hj
    obtain ⟨i,m⟩ := (mem_filter.mp hj).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  calc
    _ ≤ (marked b R s).card := (marked_bounds h t s).1
    _ ≤ S.card := (card_le_card marks).trans card_image_le
    _ = (S.image f).card := (card_image_of_injOn inj).symm
    _ ≤ T.card := card_le_card sub
    _ = _ := by simp only [T,degree,card_filter,Fintype.sum_prod_type]

theorem cross_path (h : ValidInc 35 R) (t : Trees true R) (s : Bool) :
    (∀ j, cross true R s 0 j = false) ∧ (∀ i, cross true R s i 0 = false) ∧
      cross true R s 1 1 = false := by
  have e : ∀ x, active true x → slot x ≠ 0 := by decide
  refine ⟨?_,?_,?_⟩
  · intro j
    by_contra! q
    obtain ⟨k,l,m,hk,_⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ q)
    exact e _ m.1 hk
  · intro i
    by_contra! q
    obtain ⟨k,l,m,_,hl⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ q)
    exact e _ m.2.1 hl
  · by_contra! q
    obtain ⟨k,l,m,hk,hl⟩ := cross_iff.mp ((show ∀ z : Bool, z ≠ false → z = true by decide) _ q)
    exact m.short_edge h t (congrArg Fin.val hk) (congrArg Fin.val hl)

end Cage70.Twins
#print axioms Cage70.Twins.cross_degree
#print axioms Cage70.Twins.cross_siblings
#print axioms Cage70.Twins.cross_sum
#print axioms Cage70.Twins.cross_path
