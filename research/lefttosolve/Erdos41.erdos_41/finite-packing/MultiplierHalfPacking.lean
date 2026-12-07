module

public import Init

@[expose] public section
namespace Erdos41.MultiplierHalfPacking

private theorem count_codes (row : List Nat) (distinct : row.Nodup)
    (f : Nat → Nat) (N : Nat) (inside : ∀ x∈row, f x < N)
    (recover : ∀ x∈row, ∀ y∈row, f x = f y → x=y) : row.length≤N := by
  have codes : (row.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro x y hx hy hne h
    exact hne (recover x hx y hy h)
  have covered : row.map f ⊆ List.range N := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (inside x hx)
  simpa only [List.length_map,List.length_range] using codes.length_le_of_subset covered

/-- A retained lower multiplier maps to its absent double in the upper half. -/
def priceSlot (K x : Nat) : Nat :=
  (if x≤K/2 then 2*x else x) - (K/2+1)

theorem upper_half (K : Nat) (row : List Nat) (distinct : row.Nodup)
    (upper : ∀ x∈row, x≤K) (lower : ∀ x∈row, K<4*x)
    (absent : ∀ x∈row, 2*x ∉ row) : row.length ≤ (K+1)/2 := by
  apply count_codes row distinct (priceSlot K) ((K+1)/2)
  · intro x hx
    have hu := upper x hx
    have hl := lower x hx
    by_cases h : x≤K/2
    · simp only [priceSlot,if_pos h]
      omega
    · simp only [priceSlot,if_neg h]
      omega
  · intro x hx y hy h
    have lx := lower x hx
    have ly := lower y hy
    by_cases ux : x≤K/2
    · by_cases uy : y≤K/2
      · simp only [priceSlot,if_pos ux,if_pos uy] at h
        omega
      · simp only [priceSlot,if_pos ux,if_neg uy] at h
        have he : 2*x=y := by omega
        exact False.elim (absent x hx (he.symm ▸ hy))
    · by_cases uy : y≤K/2
      · simp only [priceSlot,if_neg ux,if_pos uy] at h
        have he : 2*y=x := by omega
        exact False.elim (absent y hy (he.symm ▸ hx))
      · simp only [priceSlot,if_neg ux,if_neg uy] at h
        omega

theorem odd_half (K : Nat) (row : List Nat) (distinct : row.Nodup)
    (upper : ∀ x∈row, x≤K) (odd : ∀ x∈row, x%2=1) :
    row.length ≤ (K+1)/2 := by
  apply count_codes row distinct (fun x => x/2) ((K+1)/2)
  · intro x hx
    have hu := upper x hx
    have ho := odd x hx
    omega
  · intro x hx y hy h
    have ox := odd x hx
    have oy := odd y hy
    omega


private def localResidue (m x : Nat) : Nat :=
  if x < 2*m then x-m else x-2*m

private theorem residue_small {m x : Nat} (lo : m≤x) (hi : x<3*m) :
    localResidue m x < m := by
  by_cases h : x<2*m
  · simp only [localResidue,if_pos h]
    omega
  · simp only [localResidue,if_neg h]
    omega

private theorem residue_fiber {m x y : Nat} (lx : m≤x) (hx : x<3*m)
    (ly : m≤y) (hy : y<3*m) (same : localResidue m x=localResidue m y) :
    x=y ∨ x+m=y ∨ y+m=x := by
  by_cases a : x<2*m <;> by_cases b : y<2*m <;>
    simp [localResidue,a,b] at same <;> omega

/-- With at most one additive link at the smallest length, only one
residue class in the two-layer multiplier interval can be occupied twice. -/
theorem near_minimum (m b : Nat) (row : List Nat) (distinct : row.Nodup)
    (lo : ∀x∈row, m≤x) (hi : ∀x∈row, x<3*m)
    (oneLink : ∀x∈row, x+m∈row → x=b) : row.length≤m+1 := by
  let f := fun x => if x=b+m then m else localResidue m x
  apply count_codes row distinct f (m+1)
  · intro x hx
    have hs := residue_small (lo x hx) (hi x hx)
    by_cases h : x=b+m <;> simp [f,h] <;> omega
  · intro x hx y hy h
    have sx := residue_small (lo x hx) (hi x hx)
    have sy := residue_small (lo y hy) (hi y hy)
    by_cases a : x=b+m
    · by_cases c : y=b+m
      · omega
      · simp only [f,if_pos a,if_neg c] at h
        omega
    · by_cases c : y=b+m
      · simp only [f,if_neg a,if_pos c] at h
        omega
      · simp only [f,if_neg a,if_neg c] at h
        rcases residue_fiber (lo x hx) (hi x hx) (lo y hy) (hi y hy) h with eq|xy|yx
        · exact eq
        · have link := oneLink x hx (xy.symm ▸ hy)
          omega
        · have link := oneLink y hy (yx.symm ▸ hx)
          omega

#print axioms Erdos41.MultiplierHalfPacking.near_minimum

#print axioms Erdos41.MultiplierHalfPacking.upper_half
#print axioms Erdos41.MultiplierHalfPacking.odd_half
end Erdos41.MultiplierHalfPacking
