import UniformCounts
import lemmas.RemoteAnnularPartitionL8f5

/-!
# Actual endpoint population in one remote annulus

Session `sess-20261211-2248-l8f5`.  This uses the unchanged W9061606
endpoint definitions and critical count estimate, together with c022's
finite Cauchy inequality.  It is a finite support result for the existing
Erdős 1191 argument and does not assert the registered H2.
-/

open scoped BigOperators

namespace Erdos1191.RemoteAnnularWindowL8f5

open Finset EndpointTriangle EndpointScale RemoteAnnularPartitionL8f5

/-- Restricting the actual outer prefix to an annulus gives precisely the
difference of the original two cumulative endpoint populations. -/
theorem annulus_card (b : ℕ → ℕ) (j u top : ℕ)
    (hju : j ≤ u) (hut : u ≤ top) :
    ((markPrefix b (4 ^ top)).filter
      (fun x => 4 ^ j < x ∧ x ≤ 4 ^ u)).card = count b u - count b j := by
  classical
  have powju : (4 : ℕ) ^ j ≤ 4 ^ u := Nat.pow_le_pow_right (by decide) hju
  have powut : (4 : ℕ) ^ u ≤ 4 ^ top := Nat.pow_le_pow_right (by decide) hut
  have sub : markPrefix b (4 ^ j) ⊆ markPrefix b (4 ^ u) := by
    intro x hx
    obtain ⟨⟨hxpos, hxj⟩, hxmark⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨hxpos, hxj.trans powju⟩, hxmark⟩
  have same : (markPrefix b (4 ^ top)).filter
      (fun x => 4 ^ j < x ∧ x ≤ 4 ^ u) =
      markPrefix b (4 ^ u) \ markPrefix b (4 ^ j) := by
    ext x
    simp only [mem_filter, mem_sdiff, in_prefix]
    constructor
    · rintro ⟨⟨⟨hxpos, _⟩, hxmark⟩, hxj, hxu⟩
      refine ⟨⟨⟨hxpos, hxu⟩, hxmark⟩, ?_⟩
      rintro ⟨⟨_, hxsmall⟩, _⟩
      omega
    · rintro ⟨⟨⟨hxpos, hxu⟩, hxmark⟩, hxnot⟩
      refine ⟨⟨⟨hxpos, hxu.trans powut⟩, hxmark⟩, ?_, hxu⟩
      by_contra bad
      exact hxnot ⟨⟨hxpos, by omega⟩, hxmark⟩
  rw [same, card_sdiff_of_subset sub]
  rfl

/-- A genuine doubled endpoint count forces a second-moment contribution
in the corresponding remote window of the original prefix. -/
theorem window_lower (b : ℕ → ℕ) (code : Consistent b)
    (m J k j u top : ℕ) (hkj : k ≤ j) (hju : j ≤ u)
    (hut : u ≤ top) (hupos : 1 ≤ u) (hJ : J ≤ u - 1)
    (lower : ∀ q ≥ J, 4 ^ q ≤ m * value b (4 ^ q))
    (doubling : 2 * count b j < count b u) :
    4 ^ k ≤ 16672 * m ^ 2 * top *
      energy (markPrefix b (4 ^ top)) (4 ^ k)
        (4 ^ (j - k)) (4 ^ (u - k)) := by
  classical
  let delta := count b u - count b j
  let Z := energy (markPrefix b (4 ^ top)) (4 ^ k)
    (4 ^ (j - k)) (4 ^ (u - k))
  have fill : u - 1 + 1 = u := by omega
  have critical := CodeEnergy.count_lower b code (u - 1) m (lower _ hJ)
  rw [fill] at critical
  have doubled : count b u ≤ 2 * delta := by dsimp [delta]; omega
  have square := Nat.pow_le_pow_left doubled 2
  have step : (4 : ℕ) ^ u = 4 * 4 ^ (u - 1) := by
    calc
      _ = 4 ^ (u - 1 + 1) := by rw [fill]
      _ = _ := by rw [pow_succ]; ring
  have critical_delta : 4 ^ u ≤ 16672 * m ^ 2 * u * delta ^ 2 := by
    calc
      _ = 4 * 4 ^ (u - 1) := step
      _ ≤ 4 * (1042 * m ^ 2 * u * (count b u) ^ 2) :=
        Nat.mul_le_mul_left 4 critical
      _ ≤ 4 * (1042 * m ^ 2 * u * (2 * delta) ^ 2) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ square)
      _ = _ := by ring
  have critical_top : 4 ^ u ≤ 16672 * m ^ 2 * top * delta ^ 2 :=
    critical_delta.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (16672 * m ^ 2) hut))
  have split (a : ℕ) (hka : k ≤ a) :
      (4 : ℕ) ^ (a - k) * 4 ^ k = 4 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hka]
  have hku : k ≤ u := hkj.trans hju
  have bins := annulus_sq_le (markPrefix b (4 ^ top))
    (4 ^ k) (4 ^ (j - k)) (4 ^ (u - k))
    (Nat.pow_pos (by decide))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hju k))
  rw [split j hkj, split u hku, annulus_card b j u top hju hut] at bins
  change delta ^ 2 ≤ (4 ^ (u - k) - 4 ^ (j - k)) * Z at bins
  have square_bound : delta ^ 2 ≤ 4 ^ (u - k) * Z :=
    bins.trans (Nat.mul_le_mul_right Z (Nat.sub_le _ _))
  have all := critical_top.trans (Nat.mul_le_mul_left (16672 * m ^ 2 * top) square_bound)
  have cancel : 4 ^ k * 4 ^ (u - k) ≤
      (16672 * m ^ 2 * top * Z) * 4 ^ (u - k) := by
    calc
      _ = 4 ^ u := by rw [Nat.mul_comm, split u hku]
      _ ≤ 16672 * m ^ 2 * top * (4 ^ (u - k) * Z) := all
      _ = _ := by ring
  change 4 ^ k ≤ 16672 * m ^ 2 * top * Z
  by_contra! bad
  exact (Nat.not_lt_of_ge cancel)
    (Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos (by decide)))

end Erdos1191.RemoteAnnularWindowL8f5

#print axioms Erdos1191.RemoteAnnularWindowL8f5.annulus_card
#print axioms Erdos1191.RemoteAnnularWindowL8f5.window_lower
