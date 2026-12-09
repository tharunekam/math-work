import FormalConjectures.ErdosProblems.«595»
import Mathlib

/-!
# Countable triangle-free covers from incompatible finite supports

The finite overlap record of an edge is a countable colour. An odd
support difference supplies the incompatibility condition for these records.
-/

namespace W868.OddSupport

open SimpleGraph Finset

/-- An edge record fixes the two finite tables of labels and the local index pairs
of common coordinates. The enumeration of each support can be chosen independently. -/
private abbrev Table := Finset (ℕ × ℕ)
private abbrev Record := ℕ × ℕ × Table × Table × Table

private noncomputable def positions {X I : Type*} (s : X → Finset I) (x : X) (i : I) : ℕ := by
  classical
  exact if hi : i ∈ s x then ((Fintype.equivFin ↥(s x)) ⟨i,hi⟩).val else 0

private theorem pos_inj {X I : Type*} (s : X → Finset I) (x : X) {i j : I}
    (hi : i ∈ s x) (hj : j ∈ s x) (eq : positions s x i = positions s x j) : i=j := by
  classical
  unfold positions at eq
  simp [hi,hj] at eq
  exact congrArg Subtype.val ((Fintype.equivFin ↥(s x)).injective (Fin.ext eq))

/-- Any graph on finitely supported, countably labelled records has a countable
triangle-free edge cover when equal-sized supports agreeing on their intersection
cannot be adjacent. -/
theorem cover_of_incompatible_overlap {X I : Type*} [LinearOrder X] (G : SimpleGraph X)
    (s : X → Finset I) (label : X → I → ℕ)
    (incompatible : ∀ x y, G.Adj x y → (s x).card = (s y).card →
      (∀ i ∈ s x, i ∈ s y → label x i = label y i) → False) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let idx := positions s
  let table (x : X) : Table := (s x).image (fun i => (idx x i,label x i))
  let overlap (x y : X) : Table := ((s x) ∩ (s y)).image (fun i => (idx x i,idx y i))
  let record (x y : X) : Record := ((s x).card,(s y).card,table x,table y,overlap x y)
  let paint (x y : X) := Encodable.encode (record (min x y) (max x y))
  let H (n : ℕ) : SimpleGraph X := {
    Adj x y := G.Adj x y ∧ paint x y = n
    symm := ⟨by intro x y h; exact ⟨h.1.symm, by simpa only [paint,min_comm y x,max_comm y x] using h.2⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n t ht
    have impossible {x y z : X} (xy : x < y) (yz : y < z)
        (exy : (H n).Adj x y) (exz : (H n).Adj x z) (eyz : (H n).Adj y z) : False := by
      have colour {u v : X} (uv : u < v) (e : (H n).Adj u v) : Encodable.encode (record u v) = n := by
        simpa only [paint,min_eq_left uv.le,max_eq_right uv.le] using e.2
      have r₁ := Encodable.encode_injective ((colour xy exy).trans (colour (xy.trans yz) exz).symm)
      have r₂ := Encodable.encode_injective ((colour xy exy).trans (colour yz eyz).symm)
      have lengths : (s x).card = (s y).card := congrArg Prod.fst r₂
      have tables : table x = table y := congrArg (fun r : Record => r.2.2.1) r₂
      have o₁ : overlap x y = overlap x z := congrArg (fun r : Record => r.2.2.2.2) r₁
      have o₂ : overlap x y = overlap y z := congrArg (fun r : Record => r.2.2.2.2) r₂
      apply incompatible x y exy.1 lengths
      intro i ix iy
      have entry : (idx x i,idx y i) ∈ overlap x y := mem_image.mpr ⟨i,mem_inter.mpr ⟨ix,iy⟩,rfl⟩
      obtain ⟨j,hj,pj⟩ := mem_image.mp (o₁ ▸ entry : _ ∈ overlap x z)
      obtain ⟨k,hk,pk⟩ := mem_image.mp (o₂ ▸ entry : _ ∈ overlap y z)
      have ji : j=i := pos_inj s x (mem_inter.mp hj).1 ix (congrArg Prod.fst pj)
      subst j
      have ki : k=i := pos_inj s z (mem_inter.mp hk).2 (mem_inter.mp hj).2
        ((congrArg Prod.snd pk).trans (congrArg Prod.snd pj).symm)
      subst k
      have atX : (idx x i,label x i) ∈ table x := mem_image.mpr ⟨i,ix,rfl⟩
      obtain ⟨j,jy,eq⟩ := mem_image.mp (tables ▸ atX : _ ∈ table y)
      have ji : j=i := pos_inj s y jy iy ((congrArg Prod.fst eq).trans (congrArg Prod.fst pk).symm)
      subst j
      exact (congrArg Prod.snd eq).symm
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases lt_or_gt_of_ne xy.1.ne with a | a
    · rcases lt_or_gt_of_ne yz.1.ne with b | b
      · exact impossible a b xy xz yz
      · rcases lt_or_gt_of_ne xz.1.ne with c | c
        · exact impossible c b xz xy yz.symm
        · exact impossible c a xz.symm yz.symm xy
    · rcases lt_or_gt_of_ne xz.1.ne with c | c
      · exact impossible a c xy.symm yz xz
      · rcases lt_or_gt_of_ne yz.1.ne with b | b
        · exact impossible b c yz xy.symm xz.symm
        · exact impossible b a yz.symm xz.symm xy.symm
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro h
      exact ⟨paint x y,h,rfl⟩
    · rintro ⟨n,h⟩
      exact h.1


/-- With arbitrary basis cardinality and any countable additive group of
coefficients, odd support cardinality on every edge gives a countable cover. -/
theorem cover_of_odd_difference {X I D : Type*} [AddGroup D] [Countable D]
    (G : SimpleGraph X) (f : X → I →₀ D)
    (odd : ∀ x y, G.Adj x y → Odd ((f x - f y).support.card)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let _ : LinearOrder X := IsWellOrder.linearOrder (WellOrderingRel : X → X → Prop)
  let _ := Encodable.ofCountable D
  apply cover_of_incompatible_overlap G (fun x => (f x).support) (fun x i => Encodable.encode (f x i))
  intro x y xy same agree
  let A := (f x).support
  let B := (f y).support
  have k (i : I) (ix : i ∈ A) (iy : i ∈ B) : f x i = f y i :=
    Encodable.encode_injective (agree i ix iy)
  have support : (f x-f y).support = (A \ B) ∪ (B \ A) := by
    ext i
    by_cases ix : i ∈ A
    · by_cases iy : i ∈ B
      · simp [Finsupp.mem_support_iff,Finsupp.sub_apply,k i ix iy,Finset.mem_sdiff,ix,iy]
      · have vx := Finsupp.mem_support_iff.mp ix
        have vy : f y i = 0 := not_ne_iff.mp (fun ne => iy (Finsupp.mem_support_iff.mpr ne))
        simp [Finsupp.mem_support_iff,Finsupp.sub_apply,vy,vx,Finset.mem_sdiff,ix,iy]
    · have vx : f x i = 0 := not_ne_iff.mp (fun ne => ix (Finsupp.mem_support_iff.mpr ne))
      by_cases iy : i ∈ B
      · have vy := Finsupp.mem_support_iff.mp iy
        simp [Finsupp.mem_support_iff,Finsupp.sub_apply,vx,vy,Finset.mem_sdiff,ix,iy]
      · have vy : f y i = 0 := not_ne_iff.mp (fun ne => iy (Finsupp.mem_support_iff.mpr ne))
        simp [Finsupp.mem_support_iff,Finsupp.sub_apply,vx,vy,Finset.mem_sdiff,ix,iy]
  have dis : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1)
  have h₁ := Finset.card_sdiff_add_card_inter A B
  have h₂ := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h₂
  change A.card = B.card at same
  obtain ⟨n,h⟩ := odd x y xy
  rw [support,Finset.card_union_of_disjoint dis] at h
  omega

end W868.OddSupport

#print axioms W868.OddSupport.cover_of_incompatible_overlap

#print axioms W868.OddSupport.cover_of_odd_difference
