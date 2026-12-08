import NearPerfectCenter
import NearPerfectCircle
import SmallCardinalities
import NineTenComplete

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (edges twice_multiplicity)

/-- Deleting one site preserves the multiplicity of a hue absent from all of its spokes. -/
theorem rare_of_absent_spokes {S T : Finset Plane} {X : Plane} {D c : ℝ}
    (sub : T⊆S) (split : ∀ z∈S, z∈T ∨ z=X) (absent : ∀ p∈T, dist p X≠c)
    (covered : ∀ p∈T, ∃ q∈T, dist p q=D) (cap : ∀ p∈T, ∀ q∈T, dist p q≤D)
    (inS : c∈spectrum S) : c∈rareDistances S := by
  classical
  have endpoint (p q : Plane) (pS : p∈S) (qS : q∈S) (ne : p≠q) (rad : dist p q=c) : p∈T := by
    rcases split p pS with pt|px
    · exact pt
    · subst p
      rcases split q qS with qt|qx
      · exact (absent q qt ((dist_comm q X).trans rad)).elim
      · exact (ne qx.symm).elim
  have edgeSub : edges S c ⊆ edges T c := by
    intro e he
    obtain ⟨off,rad⟩ := Finset.mem_filter.mp he
    obtain ⟨pS,qS,ne⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨endpoint _ _ pS qS ne rad,endpoint _ _ qS pS ne.symm ((dist_comm _ _).trans rad),ne⟩,rad⟩
  have inT : c∈spectrum T := by
    obtain ⟨e,off,rad⟩ := Finset.mem_image.mp inS
    have h : e∈edges S c := Finset.mem_filter.mpr ⟨off,rad⟩
    exact Finset.mem_image.mpr ⟨e,(Finset.mem_filter.mp (edgeSub h)).1,rad⟩
  have rareT : c∈rareDistances T := by rw [Erdos132.DiametralSites.rare_eq_spectrum cap covered]; exact inT
  have low := (Finset.mem_filter.mp rareT).2.2
  have twice := Finset.card_le_card edgeSub
  rw [twice_multiplicity S c,twice_multiplicity T c] at twice
  have cards := Finset.card_le_card sub
  exact Finset.mem_filter.mpr ⟨inS,Erdos132.CollinearRare.realized_pos inS,by omega⟩

theorem odd_matching_large (S : Finset Plane) (m : ℕ) (many : 5≤m) (size : S.card=2*m+1)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  classical
  by_contra! fail
  have scarce : (rareDistances S).card≤1 := by omega
  let T := ends a
  have sub : T⊆S := ends_subset inside
  have tsize : T.card=2*m := ends_card a
  have tcap : ∀ p∈T, ∀ q∈T, dist p q≤D := fun p hp q hq => upper p (sub hp) q (sub hq)
  have tcovered : ∀ p∈T, ∃ q∈T, dist p q=D := covered_ends pairs
  have diffSize : (S\T).card=1 := by rw [Finset.card_sdiff_of_subset sub,size,tsize]; omega
  obtain ⟨X,single⟩ := Finset.card_eq_one.mp diffSize
  have xin : X∈S\T := by rw [single]; simp
  obtain ⟨xS,xNot⟩ := Finset.mem_sdiff.mp xin
  have split (z : Plane) (zS : z∈S) : z∈T ∨ z=X := by
    by_cases zT : z∈T
    · exact Or.inl zT
    · have zD : z∈S\T := Finset.mem_sdiff.mpr ⟨zS,zT⟩
      rw [single,Finset.mem_singleton] at zD
      exact Or.inr zD
  by_cases xDiameter : ∃ y∈S, dist X y=D
  · have all (z : Plane) (zS : z∈S) : ∃ y∈S, dist z y=D := by
      rcases split z zS with zT|rfl
      · obtain ⟨y,yt,rad⟩ := tcovered z zT
        exact ⟨y,sub yt,rad⟩
      · exact xDiameter
    have bound := Erdos132.DiametralSites.linear_bound upper all
    omega
  · obtain ⟨budget,small⟩ := odd_budget many size D a inside pairs upper scarce
    obtain ⟨i,clean⟩ := clean_pins many D a inside pairs small
    obtain ⟨O,circle⟩ := common_circle D a inside pairs upper budget i clean
    let B := (spectrum S).erase D
    have bsize : B.card=m-1 := budget
    have allowed (p : Plane) (pt : p∈T) : dist p X∈B := by
      have ne : p≠X := fun eq => xNot (eq ▸ pt)
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr
        ⟨(p,X),Finset.mem_offDiag.mpr ⟨sub pt,xS,ne⟩,rfl⟩⟩
      exact fun eq => xDiameter ⟨p,sub pt,(dist_comm X p).trans eq⟩
    have center : X=O := by
      by_contra neq
      let squared := B.image (fun t : ℝ => t^2)
      have accept (p : Plane) (hp : p∈T) : dist p X^2 ∈ squared := Finset.mem_image_of_mem _ (allowed p hp)
      have limit := Erdos132.NearPerfectGeometry.circle_palette_capacity T O X (D/2) squared neq circle accept
      have n : squared.card≤B.card := Finset.card_image_le
      omega
    have alt : ∃ c∈B, c≠D/2 := by
      by_contra! every
      have subset : B⊆{D/2} := fun c hc => Finset.mem_singleton.mpr (every c hc)
      have card := Finset.card_le_card subset
      simp only [Finset.card_singleton] at card
      omega
    obtain ⟨c,hc,cr⟩ := alt
    obtain ⟨cd,old⟩ := Finset.mem_erase.mp hc
    have rc := rare_of_absent_spokes sub split (fun p hp hit => cr (hit.symm.trans (center.symm ▸ circle p hp))) tcovered tcap old
    have ne : a (i,false) ≠ a (i,true) := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
    have rd : D∈rareDistances S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩,
      (pairs i) ▸ dist_pos.mpr ne,Nat.div_le_of_le_mul
        (Erdos132.DiameterArc.diameter_edges S D ((pairs i) ▸ dist_pos.mpr ne) upper)⟩
    exact cd ((Finset.card_le_one.mp scarce) c rc D rd)

/-- The odd case, including the earlier physical theorems for cardinalities five, seven and nine. -/
theorem odd_matching (S : Finset Plane) (m : ℕ) (size : S.card=2*m+1) (many : 5≤S.card)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  by_cases large : 5≤m
  · exact odd_matching_large S m large size D a inside pairs upper
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S many small
  · exact Erdos132.NineTenComplete.nine_and_ten.1 S (by omega)

/-- The diameter graph may contain further edges beyond the indexed matching. -/
theorem floor_half_matching (S : Finset Plane) (many : 5≤S.card) (D : ℝ)
    (a : (Fin (S.card/2) × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  by_cases even : S.card=2*(S.card/2)
  · exact even_matching S _ even many D a inside pairs upper
  · exact odd_matching S _ (by omega) many D a inside pairs upper

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.rare_of_absent_spokes
#print axioms Erdos132.NearPerfectMatching.odd_matching_large
#print axioms Erdos132.NearPerfectMatching.odd_matching
#print axioms Erdos132.NearPerfectMatching.floor_half_matching
