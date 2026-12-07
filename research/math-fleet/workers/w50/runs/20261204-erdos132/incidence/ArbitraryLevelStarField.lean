import ArbitraryLevelStar
import RadicalTowerValuation

namespace Erdos132.ArbitraryLevelStarField
open Erdos132.PlanarGram Erdos132.ArbitraryLevelStar
open Erdos132.RadicalTowerValuation
noncomputable section

def roots (L : ℕ) : List ℝ :=
  (List.range L).map (fun j => Real.sqrt (radicand L j : ℝ))

def K (L : ℕ) : Subfield ℝ := field (roots L)

theorem root_mem {L j : ℕ} (hj : j<L) : Real.sqrt (radicand L j : ℝ) ∈ K L :=
  generator_mem (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)

theorem excludes_sqrt_three (L : ℕ) : Real.sqrt 3 ∉ K L := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have units : ∀ s∈roots L, ∃ q : ℚ, q≠0 ∧ s^2=(q:ℝ) ∧ padicValRat 3 q=0 := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    have hj' := List.mem_range.mp hj
    have pos := radicand_pos hj'
    refine ⟨(radicand L j : ℚ),by exact_mod_cast pos.ne',?_,?_⟩
    · push_cast
      exact Real.sq_sqrt (by exact_mod_cast pos.le)
    · have mod := radicand_mod L j
      have nd : ¬ (3:ℤ) ∣ radicand L j := by
        intro h
        have heq := Int.emod_eq_zero_of_dvd h
        omega
      rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd] <;> norm_num
  intro h
  have ev := even_of_square 3 (roots L) units h (by norm_num : (3:ℚ)≠0)
    (by simpa using Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
  have val : padicValRat 3 (3:ℚ)=1 := by simpa using padicValRat.self (p:=3) (by decide)
  rw [val] at ev
  obtain ⟨k,hk⟩ := ev
  omega

def axis (z : ℤ) : Plane := !₂[(z:ℝ),0]

/-- The concrete real field contains every frozen category, and every
centre-leaf length is outside it with the prescribed dyadic multiplier. -/
theorem distance_categories (L : ℕ) :
    (∀ z w : ℤ, sqDist (axis z) (axis w) ∈ K L) ∧
    (∀ z : ℤ, sqDist centre (axis z) ∈ K L) ∧
    (∀ z : ℤ, ∀ j<L, sqDist (axis z) (leaf L j) ∈ K L) ∧
    (∀ i<L, ∀ j<L, sqDist (leaf L i) (leaf L j) ∈ K L) ∧
    (∀ j<L, sqDist centre (leaf L j) = (4:ℝ)^j*seed L ∧ sqDist centre (leaf L j) ∉ K L) := by
  refine ⟨fun z w => frozen _ ((K L).intCast_mem z) (K L).zero_mem
    ((K L).intCast_mem w) (K L).zero_mem,?_,?_,?_,?_⟩
  · intro z
    rw [sqDist_coords]
    change (0-(z:ℝ))^2+(Real.sqrt 3-0)^2 ∈ K L
    rw [zero_sub,neg_sq,sub_zero,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact (K L).add_mem ((K L).pow_mem ((K L).intCast_mem z) 2) ((K L).natCast_mem 3)
  · intro z j hj
    exact frozen _ ((K L).intCast_mem z) (K L).zero_mem (root_mem hj) ((K L).intCast_mem _)
  · intro i hi j hj
    exact frozen _ (root_mem hi) ((K L).intCast_mem _) (root_mem hj) ((K L).intCast_mem _)
  · intro j hj
    exact ⟨by simpa [level] using spoke hj, marked (K L) (excludes_sqrt_three L) hj⟩

end
end Erdos132.ArbitraryLevelStarField
#print axioms Erdos132.ArbitraryLevelStarField.root_mem
#print axioms Erdos132.ArbitraryLevelStarField.excludes_sqrt_three
#print axioms Erdos132.ArbitraryLevelStarField.distance_categories
