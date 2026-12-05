import Rule30TwoFronts

/-! Sharp singleton fronts bound the first spatial discrepancies and give a sufficient criterion for temporal nonperiodicity. -/

namespace W51.TwoFronts

open W51.Rule30Strip

theorem right_exterior (t : ℕ) (i : ℤ) (outside : (t : ℤ) < i) :
    Rule30.state t i = false := by
  induction t generalizing i with
  | zero =>
    have hne : i ≠ 0 := by omega
    simp [hne]
  | succ t ih =>
    change xor (Rule30.state t (i-1)) (Rule30.state t i || Rule30.state t (i+1)) = false
    rw [ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    rfl

theorem right_edge (t : ℕ) : Rule30.state t (t : ℤ) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.state_succ, Rule30.step]
    have hl : ((t+1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
    rw [hl, ih, right_exterior t ((t+1 : ℕ) : ℤ) (by omega),
      right_exterior t (((t+1 : ℕ) : ℤ)+1) (by omega)]
    rfl

def FirstEast (T U d : ℕ) : Prop :=
  0 < d ∧ Rule30.state T (d : ℤ) ≠ Rule30.state U (d : ℤ) ∧
  ∀ j : ℕ, 0 < j → j < d → Rule30.state T (j : ℤ) = Rule30.state U (j : ℤ)

def FirstWest (T U d : ℕ) : Prop :=
  0 < d ∧ Rule30.state T (-(d : ℤ)) ≠ Rule30.state U (-(d : ℤ)) ∧
  ∀ j : ℕ, 0 < j → j < d → Rule30.state T (-(j : ℤ)) = Rule30.state U (-(j : ℤ))

/-- Both sharp fronts ensure that the two first spatial discrepancy
radii exist at any two distinct ages, with explicit bounds. -/
theorem both_radii (T U : ℕ) (ages : T < U) :
    ∃ e w : ℕ, e ≤ U ∧ w ≤ U ∧ FirstEast T U e ∧ FirstWest T U w := by
  classical
  let E (i : ℕ) := 0 < i ∧ Rule30.state T (i : ℤ) ≠ Rule30.state U (i : ℤ)
  let W (i : ℕ) := 0 < i ∧ Rule30.state T (-(i : ℤ)) ≠ Rule30.state U (-(i : ℤ))
  have endE : E U := by
    refine ⟨by omega, ?_⟩
    rw [right_exterior T (U : ℤ) (by omega), right_edge U]
    decide
  have endW : W U := by
    refine ⟨by omega, ?_⟩
    rw [left_exterior T (-(U : ℤ)) (by omega), left_edge U]
    decide
  have existE : ∃ i, E i := ⟨U,endE⟩
  have existW : ∃ i, W i := ⟨U,endW⟩
  obtain ⟨ep,ed⟩ := Nat.find_spec existE
  obtain ⟨wp,wd⟩ := Nat.find_spec existW
  refine ⟨Nat.find existE, Nat.find existW, Nat.find_min' existE endE,
    Nat.find_min' existW endW, ⟨ep,ed,?_⟩, ⟨wp,wd,?_⟩⟩
  · exact fun j hj hlt => Classical.byContradiction fun bad => Nat.find_min existE hlt ⟨hj,bad⟩
  · exact fun j hj hlt => Classical.byContradiction fun bad => Nat.find_min existW hlt ⟨hj,bad⟩

/-- When the nearest western distinction is strictly closer, the
center traces split within that many ticks. This reads the two starting
rows and does not assume any future center samples agree. -/
theorem strict_radii_force_center (T U e w : ℕ)
    (east : FirstEast T U e) (west : FirstWest T U w) (order : w < e) :
    ∃ k ≤ w, Rule30.centerColumn (T+k) ≠ Rule30.centerColumn (U+k) := by
  classical
  by_contra missing
  have hc (k : ℕ) (hk : k ≤ w) :
      Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) :=
    Classical.byContradiction fun h => missing ⟨k,hk,h⟩
  obtain ⟨j,hj,hb,bad⟩ := east_mismatch_of_west T U w hc west.2.1
  exact bad (east.2.2 j hj (by omega))

/-- Cofinal strict-radius witnesses for each proposed positive lag suffice
for the nonperiodicity conjecture. Existence of these witnesses is open. -/
theorem root_of_cofinal_strict_radii
    (witness : ∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ T e w : ℕ,
      N ≤ T ∧ FirstEast T (T+p) e ∧ FirstWest T (T+p) w ∧ w < e) :
    type_of% @Rule30.centerColumn_not_eventually_periodic := by
  rintro ⟨p,hp,N,hper⟩
  obtain ⟨T,e,w,hT,he,hw,ho⟩ := witness p hp N
  obtain ⟨k,_,bad⟩ := strict_radii_force_center T (T+p) e w he hw ho
  apply bad
  have eqn := (hper (T+k) (by omega)).symm
  simpa only [show (T+k)+p = (T+p)+k by omega] using eqn

end W51.TwoFronts
