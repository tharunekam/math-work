import RankOneMiddle
import DegreeFourCharge
import SecondDistanceReduction

namespace Erdos132.SecondDistanceAssemblyConditional
open Erdos132.RankOneInner (Plane Inner neighbors upper)
open Erdos132.RankOneMiddle (det)

open scoped Classical

structure TopTwo (S : Finset Plane) (d D : ℝ) : Prop where
  positive : 0 < d
  strict : d < D
  diameter : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D
  larger : ∀ p ∈ S, ∀ q ∈ S, d < dist p q → dist p q = D

private theorem top_of_rank {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rankOne : (upper S d).card = 1) : ∃ D, TopTwo S d D := by
  classical
  obtain ⟨D, hD⟩ := Finset.card_eq_one.mp rankOne
  have hmem : D ∈ upper S d := hD.symm ▸ Finset.mem_singleton_self D
  have above : d < D := (Finset.mem_filter.mp hmem).2
  have unique (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S) (gt : d < dist x y) :
      dist x y = D := by
    have h := Erdos132.RankOneInner.realized_upper hx hy gt hd
    rw [hD, Finset.mem_singleton] at h
    exact h
  refine ⟨D, hd, above, ?_, unique⟩
  intro x hx y hy
  by_cases h : d < dist x y
  · exact (unique x hx y hy h).le
  · exact (le_of_not_gt h).trans above.le

/-- The entire canonical second-distance estimate reduces to the two local
plane facts, namely the inner-vertex leaf and strict chord order on three rays. -/
theorem of_inner_and_chords
    (max_four : ∀ {S : Finset Plane} {d D : ℝ}, TopTwo S d D →
      (∀ u ∈ S, 2 ≤ (neighbors S d u).card) →
      (∀ u ∈ S, Inner S u → (neighbors S d u).card ≤ 2) →
      ∀ u ∈ S, (neighbors S d u).card ≤ 4)
    (two_neighbors : ∀ {S : Finset Plane} {d D : ℝ}, TopTwo S d D →
      (∀ u ∈ S, 2 ≤ (neighbors S d u).card) →
      (∀ u ∈ S, Inner S u → (neighbors S d u).card ≤ 2) →
      (∀ {u a b c : Plane}, dist a u=d → dist b u=d → dist c u=d →
        0<det u a b → 0<det u a c → 0<det u b c →
        dist a b<dist a c ∧ dist b c<dist a c) →
      ∀ {u : Plane}, u ∈ S → (neighbors S d u).card=4 →
        ∃ b ∈ neighbors S d u, ∃ c ∈ neighbors S d u,
          b ≠ c ∧ (neighbors S d b).card=2 ∧ (neighbors S d c).card=2)
    (inside : ∀ {S : Finset Plane} {d : ℝ}, 0 < d → (upper S d).card ≤ 1 →
      (∀ z ∈ S, 2 ≤ (neighbors S d z).card) →
      ∀ {v}, v ∈ S → Inner S v → (neighbors S d v).card ≤ 2)
    (chords : ∀ {u a b c : Plane} {d : ℝ}, dist a u = d → dist b u = d → dist c u = d →
      0 < det u a b → 0 < det u a c → 0 < det u b c →
      dist a b < dist a c ∧ dist b c < dist a c) :
    OMA.R_erdos_132_R2_H1_R1.H1 := by
  classical
  apply Erdos132.SecondDistanceCore.second_distance_of_core
  intro S d hd rankOne coreMin _ _
  have eql (v : Plane) : Erdos132.SecondDistanceCore.neighbors
      (fun x y => dist x y = d) S v = neighbors S d v := by
    ext w
    simp only [Erdos132.SecondDistanceCore.neighbors, neighbors, Finset.mem_filter]
    rw [dist_comm v w]
  have minDeg (v : Plane) (hv : v ∈ S) : 2 ≤ (neighbors S d v).card := by
    simpa only [eql] using coreMin v hv
  have inner (v : Plane) (hv : v ∈ S) : Inner S v → (neighbors S d v).card ≤ 2 := inside hd (show (upper S d).card ≤ 1 from rankOne.le)
    minDeg hv
  obtain ⟨D, top⟩ := top_of_rank hd (show (upper S d).card = 1 from rankOne)
  let R (x y : Plane) := dist y x = d
  have symm (x : Plane) (_ : x ∈ S) (y : Plane) (_ : y ∈ S) (h : R x y) : R y x :=
    (dist_comm x y).trans h
  have bound := Erdos132.DegreeFourCharge.ordered_bound S R symm
    (max_four top minDeg inner) (by
      intro u hu four
      obtain ⟨b, hb, c, hc, hbc, db, dc⟩ := two_neighbors top
        minDeg inner chords hu four
      obtain ⟨bS, bu⟩ := Finset.mem_filter.mp hb
      obtain ⟨cS, cu⟩ := Finset.mem_filter.mp hc
      exact ⟨b, bS, c, cS, hbc, bu, cu, db, dc⟩)
  have flip : S.offDiag.filter (fun p => R p.1 p.2) =
      S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, R]
    rw [dist_comm y x]
  rw [flip] at bound
  exact bound

#print axioms Erdos132.SecondDistanceAssemblyConditional.of_inner_and_chords
end Erdos132.SecondDistanceAssemblyConditional
