import NearPerfectBudget

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (edges twice_multiplicity)

/-- Every matched endpoint gives a different first coordinate of a directed D-edge. -/
theorem matching_le_multiplicity {S : Finset Plane} {m : ℕ} {D : ℝ}
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D) (dp : 0<D) :
    m ≤ pairMultiplicity S D := by
  classical
  have sub := ends_subset inside
  have covers : ends a ⊆ (edges S D).image Prod.fst := by
    intro x hx
    obtain ⟨y,hy,e⟩ := covered_ends pairs x hx
    have ne : x≠y := by intro eq; rw [eq,dist_self] at e; linarith
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,e⟩,rfl⟩
  have bound := (Finset.card_le_card covers).trans (Finset.card_image_le)
  rw [ends_card,twice_multiplicity] at bound
  omega

/-- With two extra sites, m abundant short hues and m actual matching edges
    would already exceed the total number of pairs. -/
theorem two_extra_budget {S : Finset Plane} {m : ℕ} (many : 2≤m) (size : S.card=2*m+2)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (scarce : (rareDistances S).card≤1) :
    ((spectrum S).erase D).card=m-1 ∧ (spectrum S).card=m ∧ 0<D := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  have ne : a (i,false)≠a (i,true) := fun e => Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have dmem : D∈spectrum S := Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr ne
  have dr : D∈rareDistances S := Finset.mem_filter.mpr ⟨dmem,dp,Nat.div_le_of_le_mul
    (Erdos132.DiameterArc.diameter_edges S D dp upper)⟩
  have sub := ends_subset inside
  have tcap : ∀ p∈ends a, ∀ q∈ends a, dist p q≤D := fun p hp q hq => upper p (sub hp) q (sub hq)
  have tr := Erdos132.DiametralSites.linear_bound tcap (covered_ends pairs)
  rw [Erdos132.DiametralSites.rare_eq_spectrum tcap (covered_ends pairs),ends_card] at tr
  have sp : spectrum (ends a)⊆spectrum S := by
    intro c hc
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨pt,qt,distinct⟩ := Finset.mem_offDiag.mp pq
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub pt,sub qt,distinct⟩,rfl⟩
  have lo := Finset.card_le_card sp
  have subcount := Finset.card_erase_of_mem dmem
  have few : ((spectrum S).erase D).card < m := by
    by_contra! tooMany
    have all : S.offDiag.card=∑ c∈spectrum S, (edges S c).card :=
      Finset.card_eq_sum_card_fiberwise (fun e h => Finset.mem_image_of_mem _ h)
    have per (c : ℝ) (hc : c∈(spectrum S).erase D) : 2*(S.card+1)≤(edges S c).card := by
      obtain ⟨diff,old⟩ := Finset.mem_erase.mp hc
      have high : S.card<pairMultiplicity S c := by
        by_contra! low
        have cr : c∈rareDistances S := Finset.mem_filter.mpr ⟨old,Erdos132.CollinearRare.realized_pos old,low⟩
        exact diff ((Finset.card_le_one.mp scarce) c cr D dr)
      rw [twice_multiplicity]
      omega
    have sum : ((spectrum S).erase D).card*(2*(S.card+1)) ≤
        ∑ c∈(spectrum S).erase D, (edges S c).card := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum per
    have split := Finset.sum_erase_add (spectrum S) (fun c => (edges S c).card) dmem
    rw [← all,twice_multiplicity S D] at split
    have enough := Nat.mul_le_mul_right (2*(S.card+1)) tooMany
    have diameter := matching_le_multiplicity a inside pairs dp
    have cost := Nat.add_le_add (enough.trans sum) (Nat.mul_le_mul_left 2 diameter)
    rw [split] at cost
    have total : S.offDiag.card = (2*m+2)*(2*m+1) := by
      calc
        S.offDiag.card = S.card*(S.card-1) := by rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]
        _ = _ := by rw [size,show 2*m+2-1=2*m+1 by omega]
    rw [total,size] at cost
    nlinarith only [cost,many]
  exact ⟨by omega,by omega,dp⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.matching_le_multiplicity
#print axioms Erdos132.NearPerfectMatching.two_extra_budget
