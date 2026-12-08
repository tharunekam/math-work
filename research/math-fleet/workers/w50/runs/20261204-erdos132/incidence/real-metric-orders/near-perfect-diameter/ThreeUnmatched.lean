import NearPerfectComplete

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (edges twice_multiplicity)

/-- When fewer than m−1 sites lie outside m matched physical diameters, the
    minimum spectrum m already supplies a second rare distance. -/
theorem more_than_matching_spectrum (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (few : S.card+1<3*m) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (scarce : (rareDistances S).card≤1) :
    m<(spectrum S).card := by
  classical
  by_contra! small
  let i : Fin m := ⟨0,by omega⟩
  have ne : a (i,false)≠a (i,true) := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have dmem : D∈spectrum S := Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
  have sub := ends_subset inside
  have cap : ∀ p∈ends a, ∀ q∈ends a, dist p q≤D := fun p hp q hq => upper p (sub hp) q (sub hq)
  have cov := covered_ends pairs
  have lo := Erdos132.DiametralSites.linear_bound cap cov
  rw [Erdos132.DiametralSites.rare_eq_spectrum cap cov,ends_card] at lo
  have inc : spectrum (ends a)⊆spectrum S := by
    intro c hc
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨pt,qt,separate⟩ := Finset.mem_offDiag.mp pq
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub pt,sub qt,separate⟩,rfl⟩
  have hi := Finset.card_le_card inc
  obtain ⟨O,R,circle⟩ := extremal_even_circle (m:=m) (by omega) (ends a) (ends_card a)
    (covered_convexIndependent cap cov) (by omega)
  have drop := Finset.card_erase_of_mem dmem
  exact concyclic_short_budget_of_few_outside S m many few D a inside pairs upper O R circle (by omega) scarce

/-- With three unmatched sites each short hue has the baseline n+1 pairs plus
    part of the same three-pair surplus shared by all hues and extra diameters. -/
theorem three_unmatched_surplus (S : Finset Plane) (m : ℕ) (many : 5≤m) (size : S.card=2*m+3)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (scarce : (rareDistances S).card≤1) :
    (spectrum S).card=m+1 ∧ m≤pairMultiplicity S D ∧ pairMultiplicity S D≤m+3 ∧
    pairMultiplicity S D + (∑ c∈(spectrum S).erase D, (pairMultiplicity S c-(S.card+1)))=m+3 ∧
    ∀ c∈(spectrum S).erase D, S.card+1≤pairMultiplicity S c ∧ pairMultiplicity S c≤S.card+4 := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  have ne : a (i,false)≠a (i,true) := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr ne
  have dmem : D∈spectrum S := Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
  have dr : D∈rareDistances S := Finset.mem_filter.mpr ⟨dmem,dp,Nat.div_le_of_le_mul
    (Erdos132.DiameterArc.diameter_edges S D dp upper)⟩
  have lo := more_than_matching_spectrum S m many (by omega) D a inside pairs upper scarce
  have top := Erdos132.FrequencyBudget.distinct_lt_rare_add_half S (by omega)
  change (spectrum S).card<(rareDistances S).card+S.card/2 at top
  have count : (spectrum S).card=m+1 := by omega
  let B := (spectrum S).erase D
  have bsize : B.card=m := by dsimp only [B]; rw [Finset.card_erase_of_mem dmem,count]; omega
  have high (c : ℝ) (hc : c∈B) : S.card+1≤pairMultiplicity S c := by
    obtain ⟨neq,old⟩ := Finset.mem_erase.mp hc
    by_contra! low
    have cr : c∈rareDistances S := Finset.mem_filter.mpr ⟨old,Erdos132.CollinearRare.realized_pos old,by omega⟩
    exact neq ((Finset.card_le_one.mp scarce) c cr D dr)
  let excess := fun c : ℝ => pairMultiplicity S c-(S.card+1)
  let slack := ∑ c∈B, excess c
  have sum : (∑ c∈B, (edges S c).card) = 2*(B.card*(S.card+1)+slack) := by
    calc
      _ = ∑ c∈B, (2*(S.card+1)+2*excess c) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [twice_multiplicity]
        dsimp only [excess]
        have enough := high c hc
        omega
      _ = _ := by
        dsimp only [slack]
        rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum]
        simp only [nsmul_eq_mul]
        ring
  have all : S.offDiag.card=∑ c∈spectrum S, (edges S c).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem _ he)
  have split := Finset.sum_erase_add (spectrum S) (fun c => (edges S c).card) dmem
  change (∑ c∈B, (edges S c).card)+(edges S D).card=∑ c∈spectrum S, (edges S c).card at split
  rw [sum,twice_multiplicity S D,← all,bsize] at split
  have total : S.offDiag.card=(2*m+3)*(2*m+2) := by
    calc
      _ = S.card*(S.card-1) := by rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]
      _ = _ := by rw [size,show 2*m+3-1=2*m+2 by omega]
  rw [total,size] at split
  have result : pairMultiplicity S D+slack=m+3 := by nlinarith only [split]
  have md := matching_le_multiplicity a inside pairs dp
  refine ⟨count,md,by omega,result,?_⟩
  intro c hc
  have share : excess c≤slack := Finset.single_le_sum (fun d (_ : d∈B) => Nat.zero_le (excess d)) hc
  have base := high c hc
  dsimp only [excess] at share
  exact ⟨base,by omega⟩

/-- A one-rare configuration with only three unmatched sites and m≥7 has a
    matched pair with no extra diameter joining it to another matched pair. -/
theorem three_unmatched_clean_pair (S : Finset Plane) (m : ℕ) (many : 7≤m) (size : S.card=2*m+3)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (scarce : (rareDistances S).card≤1) :
    ∃ i, ∀ b (t : Fin m × Bool), t.1≠i → dist (a (i,b)) (a t)≠D := by
  obtain ⟨_,_,few,_,_⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
  exact clean_pins_of_double_lt_triple D a inside pairs (by omega)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.more_than_matching_spectrum
#print axioms Erdos132.NearPerfectMatching.three_unmatched_surplus
#print axioms Erdos132.NearPerfectMatching.three_unmatched_clean_pair
