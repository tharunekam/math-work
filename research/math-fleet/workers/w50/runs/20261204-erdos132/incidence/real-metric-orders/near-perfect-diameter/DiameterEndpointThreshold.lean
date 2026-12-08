import NearPerfectComplete
import SaturatedEven

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.DiametralSites (endpoints)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Counting directed diameters by their first endpoint bounds the number
of distinct covered vertices independently of any chosen matching. -/
theorem endpoint_count_le_twice {S : Finset Plane} {D : ℝ} (pos : 0<D) :
    (endpoints S D).card≤2*pairMultiplicity S D := by
  classical
  let E := Erdos132.PinnedIncidences.edges S D
  have sub : endpoints S D⊆E.image Prod.fst := by
    intro p hp
    obtain ⟨ps,q,qs,e⟩ := mem_filter.mp hp
    have ne : p≠q := by intro eq; rw [eq,dist_self] at e; linarith
    exact mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ps,qs,ne⟩,e⟩,rfl⟩
  exact (card_le_card sub).trans (Finset.card_image_le.trans_eq (Erdos132.PinnedIncidences.twice_multiplicity S D))

/-- With at most one rare length, a diameter graph on at least eight
vertices forces strictly more than half its cardinality (rounded down) in
distinct lengths, independently of the ambient number of sites. -/
theorem endpoint_spectrum_lower (S : Finset Plane) (D : ℝ) (eight : 8≤(endpoints S D).card)
    (pos : 0<D) (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    (endpoints S D).card/2<(spectrum S).card := by
  classical
  by_contra! upperPalette
  let E := endpoints S D
  have sub : E⊆S := filter_subset _ _
  have eightE : 8≤E.card := eight
  change (spectrum S).card≤E.card/2 at upperPalette
  have cap (p : Plane) (hp : p∈E) (q : Plane) (hq : q∈E) : dist p q≤D := upper p (sub hp) q (sub hq)
  have covered (p : Plane) (hp : p∈E) : ∃q∈E,dist p q=D := by
    obtain ⟨ps,q,qs,e⟩ := mem_filter.mp hp
    exact ⟨q,mem_filter.mpr ⟨qs,p,ps,(dist_comm q p).trans e⟩,e⟩
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<E.card)
  obtain ⟨q,hq,e⟩ := covered p hp
  have ne : p≠q := by intro eq; rw [eq,dist_self] at e; linarith
  have Dmem : D∈spectrum S := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨sub hp,sub hq,ne⟩,e⟩
  have dr : D∈rareDistances S := mem_filter.mpr ⟨Dmem,pos,Nat.div_le_of_le_mul
    (Erdos132.DiameterArc.diameter_edges S D pos upper)⟩
  have internalLow := Erdos132.DiametralSites.linear_bound cap covered
  rw [Erdos132.DiametralSites.rare_eq_spectrum cap covered] at internalLow
  have inc : spectrum E⊆spectrum S := by
    intro c hc
    obtain ⟨⟨z,v⟩,off,eq⟩ := mem_image.mp hc
    obtain ⟨ez,ev,neq⟩ := mem_offDiag.mp off
    exact mem_image.mpr ⟨(z,v),mem_offDiag.mpr ⟨sub ez,sub ev,neq⟩,eq⟩
  have pallet := card_le_card inc
  have exactCount : (spectrum E).card=E.card/2 := by omega
  have convex := covered_convexIndependent cap covered
  have shell : ∃ O : Plane,∃R : ℝ,∀z∈E,dist z O=R := by
    rcases Nat.even_or_odd E.card with even|odd
    · obtain ⟨u,hu⟩ := even
      exact extremal_even_circle (m:=E.card/2) (by omega) E (by omega) convex exactCount
    · have extreme (z : Plane) (hz : z∈E) : z∉convexHull ℝ (↑(E.erase z) : Set Plane) := by
        simpa only [Finset.coe_erase] using (convexIndependent_set_iff_notMem_convexHull_sdiff.mp convex) z hz
      exact arc_circle (E51.R_odd_regular E extreme odd (by omega) exactCount.le)
  obtain ⟨O,R,shell⟩ := shell
  have loss := card_erase_of_mem Dmem
  have strict : 2*((spectrum S).erase D).card<E.card := by omega
  have split (z : Plane) (hz : z∈S) : z∈E ∨ z=O := by
    by_cases ez : z∈E
    · exact Or.inl ez
    · exact Or.inr (uncovered_is_center sub shell covered strict z hz
        (fun v hv hit=>ez (mem_filter.mpr ⟨hz,v,hv,hit⟩)))
  obtain ⟨c,hc,different⟩ : ∃c∈(spectrum S).erase D,c≠R := by
    by_contra! only
    have h : (spectrum S).erase D⊆{R} := by intro v hv; exact mem_singleton.mpr (only v hv)
    have c := card_le_card h
    rw [card_singleton] at c
    omega
  have cr := rare_of_absent_spokes sub split (fun z hz eq=>different (eq.symm.trans (shell z hz)))
    covered cap (mem_erase.mp hc).2
  exact (mem_erase.mp hc).1 ((Finset.card_le_one.mp scarce) c cr D dr)

/-- Every matching of m≥4 disjoint physical diameters in a putative counterexample
forces more than m lengths for every ambient cardinality. -/
theorem matching_spectrum_unrestricted {S : Finset Plane} {m : ℕ} (many : 4≤m) (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D) (upper : ∀p∈S,∀q∈S,dist p q≤D)
    (scarce : (rareDistances S).card≤1) : m<(spectrum S).card := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  have diff : a (i,false)≠a (i,true) := fun eq=>Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have pos : 0<D := (pairs i) ▸ dist_pos.mpr diff
  have sub := ends_subset inside
  have cov := covered_ends pairs
  have inc : ends a⊆endpoints S D := by
    intro p hp
    obtain ⟨q,hq,hit⟩ := cov p hp
    exact mem_filter.mpr ⟨sub hp,q,sub hq,hit⟩
  have lo := card_le_card inc
  rw [ends_card] at lo
  have bigger := endpoint_spectrum_lower S D (by omega) pos upper scarce
  omega

/-- A configuration with at most one diameter-free site has two rare lengths.
In even cardinality at most two diameter-free sites suffice. The proof uses
the exact convex equality classifications and the measured diameter graph. -/
theorem large_diameter_endpoint_set (S : Finset Plane) (D : ℝ) (min : 5≤S.card)
    (pos : 0<D) (upper : ∀p∈S,∀q∈S,dist p q≤D)
    (close : S.card≤(endpoints S D).card+1 ∨ S.card%2=0 ∧ S.card≤(endpoints S D).card+2) :
    2≤(rareDistances S).card := by
  classical
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S min small
  by_cases nine : S.card=9
  · exact Erdos132.NineTenComplete.nine_and_ten.1 S nine
  by_cases ten : S.card=10
  · exact (Erdos132.NineTenComplete.nine_and_ten.2 S ten).2
  by_contra! failed
  have scarce : (rareDistances S).card≤1 := by omega
  let E := endpoints S D
  have closeE : S.card≤E.card+1 ∨ S.card%2=0 ∧ S.card≤E.card+2 := close
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<E.card)
  obtain ⟨ps,q,qs,e⟩ := mem_filter.mp hp
  have ne : p≠q := by intro eq; rw [eq,dist_self] at e; linarith
  have Dmem : D∈spectrum S := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨ps,qs,ne⟩,e⟩
  have dr : D∈rareDistances S := mem_filter.mpr ⟨Dmem,pos,Nat.div_le_of_le_mul
    (Erdos132.DiameterArc.diameter_edges S D pos upper)⟩
  have capS := Erdos132.FrequencyBudget.distinct_lt_rare_add_half S (by omega)
  change (spectrum S).card<(rareDistances S).card+S.card/2 at capS
  have number : E.card≤2*pairMultiplicity S D := endpoint_count_le_twice pos
  have upperPalette : (spectrum S).card≤E.card/2 := by
    by_cases even : S.card%2=0
    · have space : (spectrum S).card≠S.card/2 := by
        intro tight
        have single := (Erdos132.FrequencyBudget.even_saturated_counts S (S.card/2) (by omega)
          (by omega) tight D dr scarce).1
        omega
      omega
    · omega
  have bound := endpoint_spectrum_lower S D (by change 8≤E.card; omega) pos upper scarce
  exact (not_lt_of_ge upperPalette) bound

/-- Physical diameter-free sites required in any counterexample. -/
theorem diameter_free_cardinality (S : Finset Plane) (D : ℝ) (min : 5≤S.card)
    (pos : 0<D) (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    2≤(S\endpoints S D).card ∧ (S.card%2=0 → 3≤(S\endpoints S D).card) := by
  classical
  have sub : endpoints S D⊆S := filter_subset _ _
  have count := card_le_card sub
  have no : ¬(S.card≤(endpoints S D).card+1 ∨ S.card%2=0 ∧ S.card≤(endpoints S D).card+2) := by
    intro h
    have yes := large_diameter_endpoint_set S D min pos upper h
    omega
  rw [card_sdiff_of_subset sub]
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.endpoint_count_le_twice
#print axioms Erdos132.NearPerfectMatching.large_diameter_endpoint_set
#print axioms Erdos132.NearPerfectMatching.endpoint_spectrum_lower
#print axioms Erdos132.NearPerfectMatching.matching_spectrum_unrestricted
#print axioms Erdos132.NearPerfectMatching.diameter_free_cardinality
