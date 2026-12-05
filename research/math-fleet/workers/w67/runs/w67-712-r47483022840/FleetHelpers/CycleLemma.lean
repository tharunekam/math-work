import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Int

/-! The unit-sum cycle lemma underlying Sidorenko's cyclic-colour construction.
A shift is good if every positive partial sum within one circuit is positive. -/

namespace FleetHelpers.CycleLemma

open Finset

def Good (n : ℕ) (height : ℕ → ℤ) (j : ℕ) : Prop :=
  j < n ∧ ∀ s : ℕ, 0 < s → s ≤ n → height j < height (j+s)

/-- An integer walk gaining one unit each circuit admits exactly one good starting index.
On a plateau of minimal height, take the last such index in the chosen circuit. -/
theorem exists_unique_good {n : ℕ} (hn : 0 < n) (height : ℕ → ℤ)
    (drift : ∀ i < n, height (n+i) = height i + 1) : ∃! j, Good n height j := by
  obtain ⟨a, ha, hmin⟩ := (range n).exists_min_image height ⟨0,mem_range.mpr hn⟩
  let L := (range n).filter fun i => height i = height a
  have ne : L.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let j := L.max' ne
  have hj : j ∈ L := max'_mem L ne
  have jn := mem_range.mp (mem_filter.mp hj).1
  have hja : height j = height a := (mem_filter.mp hj).2
  have good : Good n height j := by
    refine ⟨jn,?_⟩
    intro s hs sn
    by_cases before : j+s < n
    · have hlow := hmin (j+s) (mem_range.mpr before)
      by_contra! le
      have eq : height (j+s) = height a := by omega
      have mem : j+s ∈ L := mem_filter.mpr ⟨mem_range.mpr before,eq⟩
      have later : j+s ≤ j := le_max' L _ mem
      omega
    · let i := j+s-n
      have ilt : i < n := by dsimp [i]; omega
      have eq : j+s = n+i := by dsimp [i]; omega
      rw [eq,drift i ilt]
      have hlow := hmin i (mem_range.mpr ilt)
      omega
  refine ⟨j,good,?_⟩
  intro b hb
  have incompatible (u v : ℕ) (gu : Good n height u) (gv : Good n height v) (uv : u < v) : False := by
    obtain ⟨un,hu⟩ := gu
    obtain ⟨vn,hv⟩ := gv
    have up := hu (v-u) (by omega) (by omega)
    have down := hv (n+u-v) (by omega) (by omega)
    rw [show u+(v-u) = v by omega] at up
    rw [show v+(n+u-v) = n+u by omega,drift u un] at down
    omega
  rcases lt_trichotomy b j with lt | eq | gt
  · exact (incompatible b j hb good lt).elim
  · exact eq
  · exact (incompatible j b good hb gt).elim

end FleetHelpers.CycleLemma
