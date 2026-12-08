import NearPerfectConvex
import ConvexRigidityPublished

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

private theorem arc_circle {N k : ℕ} {T : Finset Plane} (arc : E51.IsRegularArc N k T) :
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

/-- A diameter matching covering all but at most two sites suffices, with either parity. -/
theorem matching_covers_all_but_two (S : Finset Plane) (m : ℕ) (many : 5≤S.card)
    (cover : S.card≤2*m+2) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  have lower := Finset.card_le_card (ends_subset inside)
  rw [ends_card] at lower
  by_cases zero : S.card=2*m
  · exact even_matching S m zero many D a inside pairs upper
  by_cases one : S.card=2*m+1
  · exact odd_matching S m one many D a inside pairs upper
  exact two_unmatched S m (by omega) many D a inside pairs upper

end Erdos132.NearPerfectMatching
#print axioms E133.rEven
#print axioms Erdos132.NearPerfectMatching.extremal_even_circle
#print axioms Erdos132.NearPerfectMatching.two_unmatched
#print axioms Erdos132.NearPerfectMatching.matching_covers_all_but_two
