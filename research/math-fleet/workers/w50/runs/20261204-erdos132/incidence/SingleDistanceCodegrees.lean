import PinnedIncidences
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Erdos132.SingleDistanceCodegrees

open Finset EuclideanGeometry
open Erdos132.CircleIncidence (Plane sitesOn overlap_le_two)
open Erdos132.PinnedIncidences (neighbors deg column twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- Count ordered pairs of different neighbors by their two endpoints. At
a fixed radius, the two endpoint circles have at most two common sites. -/
theorem ordered_wedges (A : Finset Plane) (d : ℝ) :
    (∑ x ∈ A, (neighbors A x d).offDiag.card) ≤ 2 * A.offDiag.card := by
  classical
  let near (x : Plane) := neighbors A x d
  let R (x : Plane) (p : Plane × Plane) := p.1 ∈ near x ∧ p.2 ∈ near x
  have contained (x : Plane) : near x ⊆ A := fun _ h =>
    mem_of_mem_erase (mem_filter.mp h).1
  have above (x : Plane) : A.offDiag.bipartiteAbove R x = (near x).offDiag := by
    ext p
    constructor
    · intro h
      have h' := mem_bipartiteAbove.mp h
      obtain ⟨left,right⟩ := h'.2
      exact mem_offDiag.mpr ⟨left,right,(mem_offDiag.mp h'.1).2.2⟩
    · intro h
      obtain ⟨left,right,distinct⟩ := mem_offDiag.mp h
      exact mem_bipartiteAbove.mpr ⟨mem_offDiag.mpr ⟨contained x left,contained x right,distinct⟩,
        left,right⟩
  have below (p : Plane × Plane) (hp : p ∈ A.offDiag) :
      (A.bipartiteBelow R p).card ≤ 2 := by
    let C : Sphere Plane := ⟨p.1,d⟩
    let D : Sphere Plane := ⟨p.2,d⟩
    have different : C ≠ D := fun eq => (mem_offDiag.mp hp).2.2
      (congrArg (fun circle : Sphere Plane => circle.center) eq)
    apply (card_le_card (t := sitesOn A C ∩ sitesOn A D) ?_).trans (overlap_le_two A different)
    intro x hx
    obtain ⟨inside, both⟩ := mem_bipartiteBelow.mp hx
    have left : p.1 ∈ near x := both.1
    have right : p.2 ∈ near x := both.2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨inside, EuclideanGeometry.mem_sphere.mpr (mem_filter.mp left).2⟩,
      mem_filter.mpr ⟨inside, EuclideanGeometry.mem_sphere.mpr (mem_filter.mp right).2⟩⟩
  calc
    (∑ x ∈ A, (neighbors A x d).offDiag.card) =
        ∑ x ∈ A, (A.offDiag.bipartiteAbove R x).card :=
      sum_congr rfl (fun x _ => congrArg Finset.card (above x).symm)
    _ = ∑ p ∈ A.offDiag, (A.bipartiteBelow R p).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _p ∈ A.offDiag, 2 := sum_le_sum below
    _ = _ := by simp [Nat.mul_comm]

private theorem square_card {α : Type*} [DecidableEq α] (S : Finset α) :
    S.card ^ 2 = S.offDiag.card + S.card := by
  rw [offDiag_card,pow_two,Nat.sub_add_cancel (Nat.le_mul_self _)]

/-- The squared form of the Kővári--Sós--Turán bound for a single distance. -/
theorem multiplicity_quadratic (A : Finset Plane) (d : ℝ) :
    4 * (pairMultiplicity A d)^2 ≤ 2 * A.card * pairMultiplicity A d +
      2 * A.card^2 * (A.card-1) := by
  classical
  have total := (column A d).trans (twice_multiplicity A d)
  have ambient : A.offDiag.card = A.card * (A.card-1) := by
    rw [offDiag_card, Nat.mul_sub]
    simp
  have second : (∑ x ∈ A, (deg A x d)^2) ≤
      2 * (A.card * (A.card-1)) + 2 * pairMultiplicity A d := by
    calc
      _ = (∑ x ∈ A, (neighbors A x d).offDiag.card) + ∑ x ∈ A, deg A x d := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun x _ => square_card (neighbors A x d))
      _ ≤ _ := by
        rw [total, ← ambient]
        exact Nat.add_le_add_right (ordered_wedges A d) _
  have cs : (2 * pairMultiplicity A d)^2 ≤ A.card * (∑ x ∈ A, (deg A x d)^2) := by
    simpa [total] using
      Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) (fun x => deg A x d)
  have bound := cs.trans (Nat.mul_le_mul_left A.card second)
  nlinarith only [bound]

/-- The positive root of the second-moment inequality, with the integer
square root taken after multiplication by n² to retain the exact rounding. -/
def absoluteCap (n : ℕ) : ℕ := (n + Nat.sqrt (n^2 * (8*(n-1)+1))) / 4

theorem cap_of_quadratic {n e : ℕ} (bound : 4*e^2 ≤ 2*n*e + 2*n^2*(n-1)) :
    e ≤ absoluteCap n := by
  unfold absoluteCap
  by_cases h : n ≤ 4*e
  · let k := 4*e-n
    have eq : k+n = 4*e := Nat.sub_add_cancel h
    have square : k^2 ≤ n^2 * (8*(n-1)+1) := by
      have a := congrArg (fun z : ℕ => z^2) eq
      have b := congrArg (fun z : ℕ => n*z) eq
      change (k+n)^2 = (4*e)^2 at a
      change n*(k+n) = n*(4*e) at b
      nlinarith only [bound,a,b]
    have small := Nat.le_sqrt'.mpr square
    omega
  · omega

theorem multiplicity_le_absoluteCap (A : Finset Plane) (d : ℝ) :
    pairMultiplicity A d ≤ absoluteCap A.card := cap_of_quadratic (multiplicity_quadratic A d)

end Erdos132.SingleDistanceCodegrees
#print axioms Erdos132.SingleDistanceCodegrees.ordered_wedges
#print axioms Erdos132.SingleDistanceCodegrees.multiplicity_quadratic
#print axioms Erdos132.SingleDistanceCodegrees.cap_of_quadratic
#print axioms Erdos132.SingleDistanceCodegrees.multiplicity_le_absoluteCap
