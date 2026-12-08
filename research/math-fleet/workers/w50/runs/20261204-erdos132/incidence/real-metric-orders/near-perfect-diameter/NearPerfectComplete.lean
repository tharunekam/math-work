import NearPerfectConvex
import ConvexRigidityPublished

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

theorem arc_circle {N k : ℕ} {T : Finset Plane} (arc : E51.IsRegularArc N k T) :
    ∃ (O : Plane) (R : ℝ), ∀ p∈T, dist p O=R := by
  obtain ⟨O,R,phase,positive,coords⟩ := arc
  refine ⟨O,R,?_⟩
  intro p hp
  obtain ⟨j,_,hx,hy⟩ := (coords p).mp hp
  let angle := phase+2*Real.pi*j/N
  change p 0=O 0+R*Real.cos angle at hx
  change p 1=O 1+R*Real.sin angle at hy
  have sq : dist p O^2=R^2 := by
    rw [E51.ec_dist_sq,hx,hy]
    calc
      _ = R^2*((Real.sin angle)^2+(Real.cos angle)^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  have roots := congrArg Real.sqrt sq
  simpa only [Real.sqrt_sq (show 0≤dist p O from dist_nonneg),Real.sqrt_sq positive.le] using roots

/-- Fishburn's extremal even convex configuration is concyclic, via the independently
    authored canonical geometric proof checked into upstream main. -/
theorem extremal_even_circle {m : ℕ} (many : 4≤m) (T : Finset Plane) (size : T.card=2*m)
    (conv : ConvexIndependent ℝ ((↑) : (T : Set Plane) → Plane)) (hues : (spectrum T).card=m) :
    ∃ (O : Plane) (R : ℝ), ∀ p∈T, dist p O=R := by
  have extreme (p : Plane) (hp : p∈T) : p ∉ convexHull ℝ (↑(T.erase p) : Set Plane) := by
    simpa only [Finset.coe_erase] using (convexIndependent_set_iff_notMem_convexHull_sdiff.mp conv) p hp
  have even : Even T.card := ⟨m,by omega⟩
  have count : (T.offDiag.image (fun q => dist q.1 q.2)).card=T.card/2 := by
    change (spectrum T).card=T.card/2
    omega
  rcases E133.rEven T extreme even (by omega) count with regular|deleted
  · exact arc_circle regular
  · exact arc_circle deleted

/-- Every finite planar configuration with 2m+2 sites and m disjoint diameters
    has two actual rare distances. Other diameter edges are unrestricted. -/
theorem two_unmatched (S : Finset Plane) (m : ℕ) (size : S.card=2*m+2) (many : 5≤S.card)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  by_cases large : 5≤m
  · exact two_unmatched_of_extremal_concyclic S m large size D a inside pairs upper
      (extremal_even_circle (by omega))
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S many small
  · exact (Erdos132.NineTenComplete.nine_and_ten.2 S (by omega)).2

/-- An odd near-perfect matching also follows from the external convex classification,
    independently of the saturated-star proof. -/
theorem odd_matching_via_extremal_circle (S : Finset Plane) (m : ℕ) (large : 5≤m)
    (size : S.card=2*m+1) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  by_contra! fail
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨budget,_⟩ := odd_budget large size D a inside pairs upper scarce
  let i : Fin m := ⟨0,by omega⟩
  have ne : a (i,false)≠a (i,true) := fun e => Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have dmem : D∈spectrum S := Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
  have drop := Finset.card_erase_of_mem dmem
  have sub := ends_subset inside
  have cap : ∀ p∈ends a, ∀ q∈ends a, dist p q≤D := fun p hp q hq => upper p (sub hp) q (sub hq)
  have cov := covered_ends pairs
  have lower := Erdos132.DiametralSites.linear_bound cap cov
  rw [Erdos132.DiametralSites.rare_eq_spectrum cap cov,ends_card] at lower
  have inc : spectrum (ends a)⊆spectrum S := by
    intro c hc
    obtain ⟨⟨p,q⟩,off,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨pt,qt,sep⟩ := Finset.mem_offDiag.mp off
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub pt,sub qt,sep⟩,rfl⟩
  have higher := Finset.card_le_card inc
  obtain ⟨O,R,circle⟩ := extremal_even_circle (by omega) (ends a) (ends_card a)
    (covered_convexIndependent cap cov) (by omega)
  exact concyclic_short_budget S m large (by omega) D a inside pairs upper O R circle budget scarce

/-- A diameter matching covering all but at most two sites suffices, with either parity. -/
theorem matching_covers_all_but_two (S : Finset Plane) (m : ℕ) (many : 5≤S.card)
    (cover : S.card≤2*m+2) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  have lower := Finset.card_le_card (ends_subset inside)
  rw [ends_card] at lower
  by_cases zero : S.card=2*m
  · exact even_matching S m zero many D a inside pairs upper
  by_cases two : S.card=2*m+2
  · exact two_unmatched S m two many D a inside pairs upper
  have one : S.card=2*m+1 := by omega
  by_cases large : 5≤m
  · exact odd_matching_via_extremal_circle S m large one D a inside pairs upper
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S many small
  · exact Erdos132.NineTenComplete.nine_and_ten.1 S (by omega)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.arc_circle
#print axioms E133.rEven
#print axioms Erdos132.NearPerfectMatching.extremal_even_circle
#print axioms Erdos132.NearPerfectMatching.two_unmatched
#print axioms Erdos132.NearPerfectMatching.odd_matching_via_extremal_circle
#print axioms Erdos132.NearPerfectMatching.matching_covers_all_but_two
