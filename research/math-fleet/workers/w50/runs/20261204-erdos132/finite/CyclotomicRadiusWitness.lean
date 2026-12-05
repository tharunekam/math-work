import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.CyclotomicRadiusWitness

open Finset Polynomial
open scoped Classical Polynomial

/-- A nonzero reduction of an integer polynomial certifies nonvanishing at
a complex primitive root. Only the indicated root of the reduced cyclotomic
polynomial is needed; the full number field is never reduced. -/
theorem nonzero_of_residue {n : ℕ} (hn : 0 < n) {z : ℂ} (prim : IsPrimitiveRoot z n)
    {S : Type*} [CommRing S] (w : S) (root : aeval w (cyclotomic n ℤ) = 0)
    (P : ℤ[X]) (test : aeval w P ≠ 0) : aeval z P ≠ 0 := by
  intro vanished
  have divides : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly prim hn]
    exact minpoly.isIntegrallyClosed_dvd (prim.isIntegral hn) vanished
  obtain ⟨Q,rfl⟩ := divides
  exact test (by simp only [map_mul,root,zero_mul])

/-- Vanishing can be checked with a polynomial divisibility identity. -/
theorem zero_of_multiple {n : ℕ} (hn : 0 < n) {z : ℂ} (prim : IsPrimitiveRoot z n)
    (P Q : ℤ[X]) (identity : P = cyclotomic n ℤ*Q) : aeval z P = 0 := by
  rw [identity,map_mul,cyclotomic_eq_minpoly prim hn,minpoly.aeval,zero_mul]

structure Form (K : Type*) where
  slope : K
  intercept : K

def Form.val {K : Type*} [CommRing K] (f : Form K) (r : K) : K := f.slope*r+f.intercept

/-- Reducing a quadratic distance polynomial at a first collision yields its linear form. -/
theorem reduce_quadratic {K : Type*} [CommRing K] (r c h A B C : K)
    (eq : r^2-c*r+h = 0) :
    A*r^2+B*r+C = (Form.mk (A*c+B) (C-A*h)).val r := by
  unfold Form.val
  linear_combination A*eq

/-- An equality of reduced lengths forces the resultant to vanish. -/
theorem resultant {K : Type*} [CommRing K] {r c h d v : K}
    (radius : r^2-c*r+h=0) (meeting : v*r=d) : d^2-c*d*v+h*v^2=0 := by
  rw [←meeting]
  linear_combination v^2*radius

/-- The residue or one of the three inadmissible radius ratios can exclude
a meeting between candidate forms. This condition is independent of r. -/
def Excluded {K : Type*} [Field K] (c h d v : K) : Prop :=
  d^2-c*d*v+h*v^2 ≠ 0 ∨ (v ≠ 0 ∧ (d=0 ∨ d=v ∨ d = -v))

theorem no_meeting {K : Type*} [Field K] {r c h : K} (f g : Form K)
    (radius : r^2-c*r+h=0) (r0 : r ≠ 0) (r1 : r ≠ 1) (rm : r ≠ -1)
    (cert : Excluded c h (g.intercept-f.intercept) (f.slope-g.slope)) :
    f.val r ≠ g.val r := by
  intro eq
  let d := g.intercept-f.intercept
  let v := f.slope-g.slope
  have meet : v*r=d := by
    dsimp [v,d]
    unfold Form.val at eq
    linear_combination eq
  change Excluded c h d v at cert
  rcases cert with nonzero|⟨vn,e0|e1|em⟩
  · exact nonzero (resultant radius meet)
  · exact mul_ne_zero vn r0 (meet.trans e0)
  · exact r1 (mul_left_cancel₀ vn ((meet.trans e1).trans (mul_one v).symm))
  · exact rm (mul_left_cancel₀ vn ((meet.trans em).trans (by ring : -v = v*(-1))))

/-- Sum of the multiplicities of sectors that merge into one distance. -/
noncomputable def weightAt {ι K : Type*} [DecidableEq K]
    (sectors : Finset ι) (weight : ι → ℕ) (value : ι → K) (d : K) : ℕ :=
  ∑ i ∈ sectors.filter (fun i => value i = d), weight i

theorem two_weights {ι K : Type*} [DecidableEq K] (sectors : Finset ι)
    (weight : ι → ℕ) (value : ι → K) (cap : ℕ) {i j : ι}
    (hi : i ∈ sectors) (hj : j ∈ sectors) (diff : value i ≠ value j)
    (A B : Finset ι)
    (coversA : ∀ k ∈ sectors, value k = value i → k ∈ A)
    (coversB : ∀ k ∈ sectors, value k = value j → k ∈ B)
    (boundA : ∑ k ∈ A, weight k ≤ cap) (boundB : ∑ k ∈ B, weight k ≤ cap) :
    2 ≤ ((sectors.image value).filter (fun d => weightAt sectors weight value d ≤ cap)).card := by
  classical
  let R := (sectors.image value).filter (fun d => weightAt sectors weight value d ≤ cap)
  have small (u : ι) (hu : u ∈ sectors) (T : Finset ι)
      (cover : ∀ k ∈ sectors, value k = value u → k ∈ T)
      (bound : ∑ k ∈ T, weight k ≤ cap) : value u ∈ R := by
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    have sub : sectors.filter (fun k => value k = value u) ⊆ T := fun k hk =>
      cover k (mem_filter.mp hk).1 (mem_filter.mp hk).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)).trans bound
  have si := small i hi A coversA boundA
  have sj := small j hj B coversB boundB
  have sub : ({value i,value j} : Finset K) ⊆ R := by
    intro x hx
    rcases mem_insert.mp hx with rfl|last
    · exact si
    · obtain rfl := mem_singleton.mp last
      exact sj
  simpa [diff] using card_le_card sub

end Erdos132.CyclotomicRadiusWitness
#print axioms Erdos132.CyclotomicRadiusWitness.nonzero_of_residue
#print axioms Erdos132.CyclotomicRadiusWitness.zero_of_multiple
#print axioms Erdos132.CyclotomicRadiusWitness.reduce_quadratic
#print axioms Erdos132.CyclotomicRadiusWitness.no_meeting
#print axioms Erdos132.CyclotomicRadiusWitness.two_weights
