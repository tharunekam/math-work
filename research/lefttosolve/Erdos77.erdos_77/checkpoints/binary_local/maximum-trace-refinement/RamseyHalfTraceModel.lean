import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Interval

namespace Erdos77HalfTrace

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def flip (I : Finset V) (p : Finset V × Finset W) : Finset V × Finset W :=
  (I \ p.1, p.2)

def paired (I : Finset V) (S : Finset (Finset V × Finset W)) :=
  S ∪ S.image (flip I)

private theorem flip_twice (I : Finset V) (p : Finset V × Finset W) (sub : p.1⊆I) :
    flip I (flip I p)=p := by
  refine Prod.ext ?_ rfl
  change I \ (I \ p.1)=p.1
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨inside,exclude⟩
    by_contra missing
    exact exclude ⟨inside,missing⟩
  · intro hp
    exact ⟨sub hp,fun h => h.2 hp⟩

private theorem flip_inj (I : Finset V) (S : Finset (Finset V × Finset W))
    (sub : ∀ p∈S,p.1⊆I) : Set.InjOn (flip I) (S : Set (Finset V × Finset W)) := by
  intro p hp q hq same
  exact (flip_twice I p (sub p hp)).symm.trans ((congrArg (flip I) same).trans (flip_twice I q (sub q hq)))

private theorem split_disjoint (I : Finset V) (S : Finset (Finset V × Finset W))
    (v : V) (pins : ∀ p∈S,v∈p.1) : Disjoint S (S.image (flip I)) := by
  apply Finset.disjoint_left.mpr
  intro p positive negative
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp negative
  exact (Finset.mem_sdiff.mp (pins _ positive)).2 (pins a ha)

theorem paired_card (I : Finset V) (S : Finset (Finset V × Finset W))
    (v : V) (pins : ∀ p∈S,v∈p.1) (sub : ∀ p∈S,p.1⊆I) :
    (paired I S).card=2*S.card := by
  rw [paired,Finset.card_union_of_disjoint (split_disjoint I S v pins),
    Finset.card_image_of_injOn (flip_inj I S sub),Nat.two_mul]

theorem paired_coordinate (I : Finset V) (S : Finset (Finset V × Finset W))
    (v : V) (pins : ∀ p∈S,v∈p.1) (sub : ∀ p∈S,p.1⊆I) (z : V) (inside : z∈I) :
    ((paired I S).filter (fun p => z∈p.1)).card=S.card := by
  let P := fun p : Finset V × Finset W => z∈p.1
  have same : (S.image (flip I)).filter P=(S.filter (fun p => ¬P p)).image (flip I) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hit⟩
      exact ⟨p,⟨hp,(Finset.mem_sdiff.mp hit).2⟩,rfl⟩
    · rintro ⟨p,⟨hp,miss⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,Finset.mem_sdiff.mpr ⟨inside,miss⟩⟩
  have dis : Disjoint (S.filter P) ((S.image (flip I)).filter P) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact Finset.disjoint_left.mp (split_disjoint I S v pins) (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1
  change ((paired I S).filter P).card=S.card
  rw [paired,Finset.filter_union,Finset.card_union_of_disjoint dis,same,
    Finset.card_image_of_injOn (flip_inj I _ (fun p h => sub p (Finset.mem_filter.mp h).1))]
  exact S.card_filter_add_card_filter_not P

/-- Simultaneously maximize every coordinate incidence with labeled half
traces while respecting the complete binomially bounded face profile. -/
theorem exists_labeled_profile (I : Finset V) (labels : Finset (Finset W)) (pin : V) (t D : ℕ)
    (positive : 0<t) (inI : pin∈I) (half : I.card=2*t)
    (budget : D≤(I.card-1).choose (t-1)*labels.card) :
    ∃ B : Finset (Finset V × Finset W), B.card=2*D ∧
      (∀ p∈B, p.1⊆I ∧ p.1.card=t ∧ p.2∈labels) ∧
      (∀ z∈I, (B.filter (fun p => z∈p.1)).card=D) ∧
      (∀ T : Finset V, (B.filter (fun p => p.1⊆T)).card≤T.card.choose t*labels.card) := by
  classical
  let reps := (I.powersetCard t).filter (fun A => pin∈A)
  have repCard : reps.card=(I.card-1).choose (t-1) := by
    simpa only [reps,Finset.singleton_subset_iff,Finset.card_singleton] using
      Finset.card_filter_powersetCard_subset ({pin} : Finset V) I t
        (Finset.singleton_subset_iff.mpr inI) (by simpa using positive)
  have enough : D≤(reps ×ˢ labels).card := by
    simpa only [Finset.card_product,repCard] using budget
  obtain ⟨S,hS,count⟩ := Finset.exists_subset_card_eq enough
  have info (p : Finset V × Finset W) (hp : p∈S) : pin∈p.1 ∧ p.1⊆I ∧ p.1.card=t ∧ p.2∈labels := by
    have h := Finset.mem_product.mp (hS hp)
    have h0 := Finset.mem_filter.mp h.1
    exact ⟨h0.2,(Finset.mem_powersetCard.mp h0.1).1,(Finset.mem_powersetCard.mp h0.1).2,h.2⟩
  have pins (p) (hp : p∈S) := (info p hp).1
  have subs (p) (hp : p∈S) := (info p hp).2.1
  let B := paired I S
  have trace (p : Finset V × Finset W) (hp : p∈B) : p.1⊆I ∧ p.1.card=t ∧ p.2∈labels := by
    rcases Finset.mem_union.mp hp with h | h
    · exact (info p h).2
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      have ins := (info y hy).2
      refine ⟨Finset.sdiff_subset,?_,ins.2.2⟩
      change (I \ y.1).card=t
      rw [Finset.card_sdiff_of_subset ins.1,half,ins.2.1]
      omega
  refine ⟨B,(paired_card I S pin pins subs).trans (congrArg (2*·) count),trace,?_,?_⟩
  · intro z hz
    exact (paired_coordinate I S pin pins subs z hz).trans count
  · intro T
    have subset : B.filter (fun p => p.1⊆T) ⊆ T.powersetCard t ×ˢ labels := by
      intro p hp
      have v := Finset.mem_filter.mp hp
      have data := trace p v.1
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨v.2,data.2.1⟩,data.2.2⟩
    simpa only [Finset.card_product,Finset.card_powersetCard] using Finset.card_le_card subset

theorem exists_profile (I : Finset V) (U : Finset W) (pin : V) (t D : ℕ)
    (positive : 0<t) (inI : pin∈I) (half : I.card=2*t)
    (budget : D≤(I.card-1).choose (t-1)*U.card.choose t) :
    ∃ B : Finset (Finset V × Finset W), B.card=2*D ∧
      (∀ p∈B, p.1⊆I ∧ p.1.card=t ∧ p.2∈U.powersetCard t) ∧
      (∀ z∈I, (B.filter (fun p => z∈p.1)).card=D) ∧
      (∀ T : Finset V, (B.filter (fun p => p.1⊆T)).card≤T.card.choose t*U.card.choose t) := by
  simpa only [Finset.card_powersetCard] using
    (exists_labeled_profile I (U.powersetCard t) pin t D positive inI half
      (by simpa only [Finset.card_powersetCard] using budget))

end Erdos77HalfTrace

#print axioms Erdos77HalfTrace.paired_card
#print axioms Erdos77HalfTrace.paired_coordinate
#print axioms Erdos77HalfTrace.exists_labeled_profile
#print axioms Erdos77HalfTrace.exists_profile
