module
public import DiameterArc
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases
public section

namespace Erdos132.DiameterArc
open Finset
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem dist_sq_coords (a b : Plane) :
    dist a b ^ 2 = (a 0-b 0)^2+(a 1-b 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Coordinate specification of a hull pin: the chosen support line is horizontal.
At any subdiameter radius there are at most two diameter endpoints in its fiber. -/
theorem horizontal_diameter_fiber (A : Finset Plane) (x : Plane) (d D : ℝ)
    (small : d < D) (support : ∀ y ∈ A, x 1 ≤ y 1)
    (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D) :
    (A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, dist y z = D)).card ≤ 2 := by
  classical
  let F := A.filter (fun y => dist x y = d ∧ ∃ z ∈ A, dist y z = D)
  change F.card ≤ 2
  obtain he|hn := F.eq_empty_or_nonempty
  · simp [he]
  let U := fun y : Plane => y 0-x 0
  let V := fun y : Plane => y 1-x 1
  have vu (y : Plane) (hy : y ∈ A) : 0 ≤ V y := sub_nonneg.mpr (support y hy)
  have coords (a b : Plane) : dist a b ^ 2 = (U a-U b)^2+(V a-V b)^2 := by
    rw [dist_sq_coords]
    dsimp [U,V]
    ring
  have circle (y : Plane) (hy : y ∈ F) : U y ^ 2 + V y ^ 2 = d^2 := by
    have eq := coords y x
    have hd := (mem_filter.mp hy).2.1
    rw [dist_comm y x,hd] at eq
    simpa [U,V] using eq.symm
  have ext (a b : Plane) (h : U a = U b) (k : V a = V b) : a=b := by
    have u : a 0 = b 0 := sub_left_inj.mp h
    have v : a 1 = b 1 := sub_left_inj.mp k
    ext i
    fin_cases i
    · exact u
    · exact v
  have inj : Set.InjOn U (F : Set Plane) := by
    intro a ha b hb eq
    have ra := circle a ha
    have rb := circle b hb
    rw [eq] at ra
    have ha0 := vu a (mem_filter.mp ha).1
    have hb0 := vu b (mem_filter.mp hb).1
    apply ext a b eq
    nlinarith only [ra,rb,ha0,hb0,sq_nonneg (V a - V b)]
  obtain ⟨a,ha,lo⟩ := F.exists_min_image U hn
  obtain ⟨c,hc,hi⟩ := F.exists_max_image U hn
  apply (card_le_card (t := {a,c}) ?_).trans card_le_two
  intro b hb
  by_contra bad
  have ba : b ≠ a := fun eq => bad (by simp [eq])
  have bc : b ≠ c := fun eq => bad (by simp [eq])
  have ab : U a < U b := (lo _ hb).lt_of_ne (fun eq => ba (inj ha hb eq).symm)
  have bc' : U b < U c := (hi _ hb).lt_of_ne (fun eq => bc (inj hb hc eq))
  obtain ⟨hbA,hbd,z,hz,hbz⟩ := mem_filter.mp hb
  have nz : U z ≠ 0 ∨ V z ≠ 0 := by
    by_contra! eq
    have zx : z=x := ext z x (by simpa [U] using eq.1) (by simpa [V] using eq.2)
    rw [zx,dist_comm,hbd] at hbz
    exact small.ne hbz
  have ra := circle a ha
  have rb := circle b hb
  have rc := circle c hc
  have hit := middle_not_farthest (U a) (V a) (U b) (V b) (U c) (V c) (U z) (V z)
    ab bc' (vu a (mem_filter.mp ha).1) (vu b hbA) (vu c (mem_filter.mp hc).1) (vu z hz) nz
    (ra.trans rb.symm) (rc.trans rb.symm)
  rw [←coords b z, ←coords a z, ←coords c z,hbz] at hit
  rcases hit with lt|lt
  · exact (not_lt_of_ge (sq_le_sq' (by linarith [upper a (mem_filter.mp ha).1 z hz,(dist_nonneg : 0 ≤ dist a z)]) (upper a (mem_filter.mp ha).1 z hz))) lt
  · exact (not_lt_of_ge (sq_le_sq' (by linarith [upper c (mem_filter.mp hc).1 z hz,(dist_nonneg : 0 ≤ dist c z)]) (upper c (mem_filter.mp hc).1 z hz))) lt

#print axioms horizontal_diameter_fiber
end Erdos132.DiameterArc
