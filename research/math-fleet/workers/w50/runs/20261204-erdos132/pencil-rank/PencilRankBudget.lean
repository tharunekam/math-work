import PencilLongBudget
import OMAReductions.R_erdos_132_R2

namespace PinnedPencils.Linear

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

private theorem endpoint_of_noncentral {K : ℕ} {A : Finset Plane} {o b v u : Plane} {T : Finset ℝ}
    (lens : ∀ x ∈ A, dist b x ≤ dist o b) (hu : u ∈ A) (hv : v ∈ A)
    (huc : u ≠ o) (hr : dist o u ∈ T)
    (hvc : v ≠ o) (rank : dist v u ∈ top K (lengths A)) :
    u ∈ extremes K A o b T := by
  classical
  let S := shell A o (dist o u)
  have hus : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huc,hu⟩,rfl⟩
  have right : ∀ x ∈ S, ∀ y ∈ S, angleKey o b v ≤ angleKey o b x →
      angleKey o b x < angleKey o b y → dist v x < dist v y := by
    intro x hx y hy hxv hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact further_right hvc hxo (hxr.trans hyr.symm) (lens _ hv) (lens _ hxA) (lens _ hyA) hxv hxy
  have left : ∀ x ∈ S, ∀ y ∈ S, angleKey o b x ≤ angleKey o b v →
      angleKey o b y < angleKey o b x → dist v x < dist v y := by
    intro x hx y hy hxv hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact further_left hvc hxo (hxr.trans hyr.symm) (lens _ hv) (lens _ hxA) (lens _ hyA) hxv hxy
  have realises (x : Plane) (hx : x ∈ S) (hgt : dist v u < dist v x) :
      dist v x ∈ lengths A :=
    length_mem hv (shell_data hx).1 (dist_pos.mp (lt_of_le_of_lt dist_nonneg hgt))
  have injective : Set.InjOn (angleKey o b) (S : Set Plane) := by
    intro x hx y hy eq
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact angleKey_inj hxo (hxr.trans hyr.symm) (lens _ hxA) (lens _ hyA) eq
  apply Finset.mem_biUnion.mpr
  refine ⟨dist o u,hr,?_⟩
  exact mem_ends_of_top hus injective (fun x hx y hy hcy hxy => left y hy x hx hcy hxy)
    right realises rank


private noncomputable def row (A : Finset Plane) (d : ℝ) : Finset (Plane×Plane) :=
  A.offDiag.filter fun p=>dist p.1 p.2=d

/-- An upper-rank bound survives restriction to a subset, even when the
particular length does not occur there. Count ordered pairs throughout. -/
private theorem row_on_subset {A B : Finset Plane} {K : ℕ} {d : ℝ}
    (sub : B⊆A) (rank : d∈top K (lengths A)) :
    (row B d).card ≤ 2*(4*(K-1)+1)*B.card := by
  classical
  obtain ⟨present,fewer⟩ := mem_top.mp rank
  obtain ⟨p,hp,eq⟩ := mem_image.mp present
  have pos : 0<d := eq ▸ dist_pos.mpr (mem_offDiag.mp hp).2.2
  apply OMA.R_erdos_132_R2.offDiag_dist_card_le_of_upper_rank B.card B d (K-1) rfl pos
  have inclusion : (lengths B).filter (d<·) ⊆ (lengths A).filter (d<·) := by
    intro r hr
    obtain ⟨rb,less⟩ := mem_filter.mp hr
    obtain ⟨q,off,rfl⟩ := mem_image.mp rb
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp off
    exact mem_filter.mpr ⟨length_mem (sub x) (sub y) ne,less⟩
  have q := card_le_card inclusion
  change ((lengths B).filter (d<·)).card≤K-1
  omega

/-- Three frequent colours have more than six n ordered pairs altogether.
The ordered pairs through either distinguished vertex account for at most
four n. This leaves at least two n ordered pairs in the common support. -/
private theorem three_count {A B : Finset Plane} (a b : Plane) (U : Finset ℝ) (C : ℕ)
    (sz : U.card=3) (popular : ∀d∈U,A.card<pairMultiplicity A d)
    (cut : ∀d∈U,∀p∈row A d,p.1∈({a,b}:Finset Plane) ∨ p.2∈({a,b}:Finset Plane) ∨ p∈row B d)
    (bound : ∀d∈U,(row B d).card≤2*C) : A.card≤3*C := by
  classical
  let centres : Finset Plane := {a,b}
  let touch := (centres ×ˢ A) ∪ (A ×ˢ centres)
  have touchCard : touch.card≤4*A.card := by
    have pair := card_union_le (centres ×ˢ A) (A ×ˢ centres)
    rw [card_product,card_product] at pair
    have s : centres.card≤2 := card_le_two
    have first := Nat.mul_le_mul_right A.card s
    have last := Nat.mul_le_mul_left A.card s
    change ((centres ×ˢ A)∪(A ×ˢ centres)).card ≤ _
    omega
  have sub : U.biUnion (row A) ⊆ touch ∪ U.biUnion (row B) := by
    intro p hp
    obtain ⟨d,hd,edge⟩ := mem_biUnion.mp hp
    obtain ⟨pa,qa,_⟩ := mem_offDiag.mp (mem_filter.mp edge).1
    rcases cut d hd p edge with h|h|inside
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨h,qa⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨pa,h⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,inside⟩)
  have disj : (U : Set ℝ).PairwiseDisjoint (row A) := by
    intro d _ e _ different
    apply Finset.disjoint_left.mpr
    intro p dp ep
    exact different ((mem_filter.mp dp).2.symm.trans (mem_filter.mp ep).2)
  have lower : 3*(2*A.card+2)≤(U.biUnion (row A)).card := by
    rw [card_biUnion disj]
    calc
      _ = ∑ _d ∈ U, (2*A.card+2) := by simp [sz]
      _ ≤ ∑ d ∈ U,(row A d).card := by
        apply sum_le_sum
        intro d hd
        have h := popular d hd
        change A.card<(row A d).card/2 at h
        omega
  have uppB : (U.biUnion (row B)).card ≤ 3*(2*C) := by
    calc
      _ ≤ ∑ d∈U,(row B d).card := card_biUnion_le
      _ ≤ ∑ _d∈U,(2*C) := sum_le_sum bound
      _ = _ := by simp [sz]
  have rel := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- For arbitrary diametral pencils, a bounded number of rare values forces a
linear number of distinct radii in every covering palette. -/
theorem three_rank_budget {A : Finset Plane} {a b : Plane} {T : Finset ℝ}
    (size : 3≤A.card) (la : ∀ x∈A,dist b x≤dist a b) (lb : ∀x∈A,dist a x≤dist b a)
    (cover : ∀z∈A,dist a z∈T ∨ dist b z∈T) :
    A.card ≤ 1+12*(4*((rareDistances A).card+2)+1)*T.card*((rareDistances A).card+3) := by
  classical
  let R := (rareDistances A).card
  let K := R+3
  let c := 4*(R+2)+1
  change A.card≤1+12*c*T.card*K
  by_cases enough : K≤(lengths A).card
  · let V := top K (lengths A)
    have topCard : V.card=K := (card_top _ _).trans (Nat.min_eq_left enough)
    have three : 3≤(V \ rareDistances A).card := by
      have cut := le_card_sdiff (rareDistances A) V
      rw [topCard] at cut
      change (R+3)-R≤_ at cut
      omega
    obtain ⟨U,inU,sz⟩ := exists_subset_card_eq three
    have high {d : ℝ} (hd : d∈U) : d∈top K (lengths A) := (mem_sdiff.mp (inU hd)).1
    have popular (d : ℝ) (hd : d∈U) : A.card<pairMultiplicity A d := by
      by_contra! small
      have pr := (mem_top.mp (high hd)).1
      exact (mem_sdiff.mp (inU hd)).2 (mem_filter.mpr
        ⟨pr,OMA.R_erdos_132_R3_H2_R1.positive_mult pr,small⟩)
    let B := (extremes K A a b T ∪ extremes K A b a T) ∩ A
    have inA : B⊆A := inter_subset_right
    have bsize : B.card≤4*T.card*K := by
      have h := (card_le_card (inter_subset_left (s₁:=extremes K A a b T ∪ extremes K A b a T)
        (s₂:=A))).trans (card_union_le _ _)
      have amax := extremes_card K T la
      have bmax := extremes_card K T lb
      calc
        B.card ≤ T.card*(2*K)+T.card*(2*K) := h.trans (Nat.add_le_add amax bmax)
        _ = _ := by ring
    have endpointBound {z v : Plane} {d : ℝ} (zA : z∈A) (vA : v∈A)
        (zn : z∉({a,b}:Finset Plane)) (vn : v∉({a,b}:Finset Plane))
        (eq : dist v z=d) (hd : d∈U) : z∈B := by
      have za : z≠a := fun h=>zn (by simp [h])
      have zb : z≠b := fun h=>zn (by simp [h])
      have va : v≠a := fun h=>vn (by simp [h])
      have vb : v≠b := fun h=>vn (by simp [h])
      have rank : dist v z∈top K (lengths A) := by rw [eq]; exact high hd
      apply mem_inter.mpr
      refine ⟨?_,zA⟩
      rcases cover z zA with h|h
      · exact mem_union_left _ (endpoint_of_noncentral la zA vA za h va rank)
      · exact mem_union_right _ (endpoint_of_noncentral lb zA vA zb h vb rank)
    have cut (d : ℝ) (hd : d∈U) (p : Plane×Plane) (hp : p∈row A d) :
        p.1∈({a,b}:Finset Plane) ∨ p.2∈({a,b}:Finset Plane) ∨ p∈row B d := by
      by_cases first : p.1∈({a,b}:Finset Plane)
      · exact Or.inl first
      by_cases last : p.2∈({a,b}:Finset Plane)
      · exact Or.inr (Or.inl last)
      obtain ⟨off,eq⟩ := mem_filter.mp hp
      obtain ⟨pa,qa,ne⟩ := mem_offDiag.mp off
      exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨endpointBound pa qa first last ((dist_comm p.2 p.1).trans eq) hd,
         endpointBound qa pa last first eq hd,ne⟩,eq⟩))
    have card (d : ℝ) (hd : d∈U) : (row B d).card≤2*(c*B.card) := by
      have q := row_on_subset inA (high hd)
      have index : K-1=R+2 := by dsimp [K]; omega
      simpa only [index,c,Nat.mul_assoc] using q
    have total := three_count a b U (c*B.card) sz popular cut card
    calc
      A.card ≤ 3*(c*B.card) := total
      _ ≤ 3*(c*(4*T.card*K)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left c bsize)
      _ ≤ _ := by ring_nf; omega
  · have limited := spectrum_budget A a b T size cover
    have up := limited.trans (Nat.mul_le_mul_left (4*T.card) (le_of_lt (lt_of_not_ge enough)))
    have coefficient : 4≤12*c := by dsimp [c]; omega
    have times := Nat.mul_le_mul_right K (Nat.mul_le_mul_right T.card coefficient)
    omega

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.three_rank_budget
