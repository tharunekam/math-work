import CappedMobiles
import DensityElimination
import DisjointPairMass
import MobileDensity
import MobileFamily

open Finset

namespace Erdos19Packing

/-- Lower numerator for the incidence count at a minimum-rank line. -/
def densityNumerator (n t : ℕ) : ℕ :=
  ((t - 2) * n + t * t) *
    (n + 1 - ((n - 1) / (t - 1) + (t - 1) * (2 * t - 3)))

/-- The denominator after applying the bound for ordered pairs on the
points outside the deleted line. -/
def densityDenominator (n t : ℕ) : ℕ :=
  let T := t * (t - 1)
  T * T * ((n - t) * (n - t - 1)) + T * densityNumerator n t

/-- A failed deletion at minimum rank t forces quadratically many lines
for fixed t≥3. The ranks of the other lines have no prescribed upper bound. -/
theorem failed_minimum_density {n t : ℕ} (K : Finset (Finset (Fin n)))
    (x : Finset (Fin n)) (c : Finset (Fin n) → Fin n) (hx : x ∈ K)
    (rankX : x.card = t) (ht : 2 ≤ t) (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (bad : ¬ ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    densityNumerator n t * densityNumerator n t ≤
      (K.card - 1 - n) * densityDenominator n t := by
  classical
  let hits (A B : Finset (Fin n)) := (A ∩ B).Nonempty
  let B := (K.erase x).filter (hits x)
  let D := (K.erase x).filter (fun A => ¬ hits x A)
  obtain ⟨_, nt, S, sub, many, forced⟩ := mobile_family K x c hx old bad
  let Y := S.filter (fun A => A.card ≤ 2 * t - 2)
  have budget := weighted_blocker_capacity K hx linear
  rw [rankX] at budget
  have tn : t ≤ n := by simpa only [← rankX, Fintype.card_fin] using card_le_univ x
  have cap : (t - 2) * n + t * t ≤ (t - 1) * Y.card :=
    capped_mobile_count B S ht tn
      (fun A hA => size A (mem_of_mem_erase (mem_filter.mp hA).1)) sub many budget
  have geo := bounded_mobile_density_bound K Y hx ht size rankX
    (fun Y hY => (mem_filter.mp hY).2) linear (fun A hA =>
      mem_filter.mp (sub (mem_filter.mp hA).1)) c (by
      intro A hA i
      obtain ⟨Z,hZ,col,meet⟩ := (forced A (mem_filter.mp hA).1).1 i
      exact ⟨Z,hZ,meet,col⟩)
  let q := n + 1 - ((n - 1) / (t - 1) + (t - 1) * (2 * t - 3))
  let u := ∑ A ∈ D, A.card
  have pred : 2 * t - 2 - 1 = 2 * t - 3 := by omega
  rw [pred] at geo
  have qu : Y.card * q ≤ t * u := by
    change _ ≤ t * ∑ A ∈ D, A.card
    rw [Finset.mul_sum]
    exact geo
  have lower : densityNumerator n t ≤ (t * (t - 1)) * u := by
    calc
      _ ≤ ((t - 1) * Y.card) * q := Nat.mul_le_mul_right _ cap
      _ = (t - 1) * (Y.card * q) := Nat.mul_assoc _ _ _
      _ ≤ (t - 1) * (t * u) := Nat.mul_le_mul_left _ qu
      _ = _ := by ring
  have outside (A) (ha : A ∈ D) : Disjoint x A := by
    by_contra h
    exact (mem_filter.mp ha).2 (not_disjoint_iff_nonempty_inter.mp h)
  have inK (A) (ha : A ∈ D) := mem_of_mem_erase (mem_filter.mp ha).1
  have second := disjoint_pair_mass D x rankX outside
    (fun A hA Z hZ => linear A (inK A hA) Z (inK Z hZ))
  have mass := eliminate_incidence_mass lower second
  have split := card_filter_add_card_filter_not (s := K.erase x) (p := hits x)
  rw [card_erase_of_mem hx] at split
  have dc : D.card ≤ K.card - 1 - n := by
    change n ≤ B.card at nt
    change B.card + D.card = K.card - 1 at split
    omega
  exact mass.trans (Nat.mul_le_mul_right _ dc)

end Erdos19Packing
