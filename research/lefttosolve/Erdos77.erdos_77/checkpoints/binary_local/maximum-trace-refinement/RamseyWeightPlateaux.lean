import RamseyWeightedTransfer

namespace Erdos77Inverse

open SimpleGraph Finset

theorem one_le_order (n : ℕ) (pos : 0<n) : 1≤guaranteedOrder n := by
  classical
  by_contra! h
  obtain ⟨G,red,_⟩ := avoiding_at_order n
  have z : guaranteedOrder n=0 := by omega
  rw [z] at red
  have empty : IsEmpty (Fin n) := SimpleGraph.cliqueFree_one.mp red
  exact empty.false ⟨0,pos⟩

/-- The entire finite uniform-weight condition is exactly the condition
at the right endpoints of the actual Ramsey plateaux. -/
theorem power_profile_iff_plateaux (t q : ℕ) :
    (∀ j≤t,j≤(guaranteedOrder j)^q) ↔
    ∀ k : ℕ,min t (diagonalRamsey (k+1)-1)≤k^q := by
  constructor
  · intro prof k
    let j := min t (diagonalRamsey (k+1)-1)
    have ambient : j≤t := min_le_left _ _
    have endp : j≤diagonalRamsey (k+1)-1 := min_le_right _ _
    have positive := Erdos77Bounds.le_diagonalRamsey (k+1)
    have d := (order_le_iff j k).mpr (by omega)
    exact (prof j ambient).trans (Nat.pow_le_pow_left d q)
  · intro cap j jt
    have upper := order_upper j
    exact (le_min jt (show j≤diagonalRamsey (guaranteedOrder j+1)-1 by omega)).trans
      (cap (guaranteedOrder j))

/-- A finite integer test with any supplied upper bound at each small
plateau; arbitrarily large guaranteed clique orders need no enumeration. -/
theorem power_profile_from_caps (t q K : ℕ) (size : t≤K^q)
    (cap : ∀ k : Fin K,2≤k.val → diagonalRamsey (k.val+1)-1≤k.val^q) :
    ∀ j≤t,j≤(guaranteedOrder j)^q := by
  intro j jt
  by_cases smallJ : j<2
  · by_cases z : j=0
    · exact z ▸ Nat.zero_le _
    · have one := one_le_order j (by omega)
      have power := Nat.pow_le_pow_left one q
      simp only [one_pow] at power
      omega
  · have d2 := two_le_order j (by omega)
    by_cases below : guaranteedOrder j<K
    · have bound := cap ⟨guaranteedOrder j,below⟩ d2
      have up := order_upper j
      change diagonalRamsey (guaranteedOrder j+1)-1≤guaranteedOrder j^q at bound
      omega
    · exact jt.trans (size.trans (Nat.pow_le_pow_left (by omega) q))

theorem weighted_from_pascal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (nonneg : ∀ v,0≤w v) (cap : HomogeneousWeightCap G w 1)
    (q K : ℕ) (q2 : 2≤q) (size : Fintype.card V≤K^q)
    (test : ∀ k : Fin K,2≤k.val → 4^(k.val+1)-1≤k.val^q) :
    (∑ v,w v^(q+2))≤1 := by
  apply canonical_weighted_power G w nonneg cap q q2
  apply power_profile_from_caps _ q K size
  intro k k2
  have upper := Erdos77Bounds.diagonalRamsey_le_four_pow (k.val+1)
  exact (Nat.sub_le_sub_right upper 1).trans (test k k2)

/-- Weight exponent eight is sufficient for every actual two-colouring
on at most 531441 vertices. -/
theorem weighted_eight_531441 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (nonneg : ∀ v,0≤w v) (cap : HomogeneousWeightCap G w 1)
    (size : Fintype.card V≤531441) : (∑ v,w v^8)≤1 :=
  weighted_from_pascal G w nonneg cap 6 9 (by decide) size (by decide +kernel)

theorem weighted_ten_2562890625 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (nonneg : ∀ v,0≤w v) (cap : HomogeneousWeightCap G w 1)
    (size : Fintype.card V≤2562890625) : (∑ v,w v^10)≤1 :=
  weighted_from_pascal G w nonneg cap 8 15 (by decide) size (by decide +kernel)

end Erdos77Inverse

#print axioms Erdos77Inverse.one_le_order
#print axioms Erdos77Inverse.power_profile_iff_plateaux
#print axioms Erdos77Inverse.power_profile_from_caps
#print axioms Erdos77Inverse.weighted_from_pascal
#print axioms Erdos77Inverse.weighted_eight_531441
#print axioms Erdos77Inverse.weighted_ten_2562890625
