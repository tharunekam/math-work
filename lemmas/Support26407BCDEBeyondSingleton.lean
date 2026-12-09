prelude
import Support26407BCDEBeyondSingletonBox

namespace Support26407BCDEBeyondSingleton
open Force8191Euler Support26407PackingPhysical Support26407PackingMass
open Support26407PredecessorForcing Support26407BCDEBeyondSecond
open Support26407BCDEBeyondSingletonBox

set_option maxHeartbeats 16000000

private theorem commute_num (n f q l : Nat) : n*q*f*l = n*f*q*l := by ac_rfl

private theorem commute_den (d f q l : Nat) : (2*d*f)*q*l = 2*(d*q)*f*l := by ac_rfl

private theorem distinct {p : Nat} (hp : p ∈ alternatives) : (enlarged p).Nodup := by
  simp only [alternatives, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

private theorem positive {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (q : Nat) (hq : q ∈ V) : 0 < q :=
  Nat.lt_trans Nat.zero_lt_one (h.ordinary q hq).1.1

/-- A putative singleton remainder cannot lie above the upper endpoint:
even its maximal allowed exceptional multiplier then falls short of balance. -/
theorem singleton_upper {V : List Nat} {u v seed p q : Nat} (h : Support V u v seed)
    (hp : p ∈ alternatives) (part : V.Perm (enlarged p ++ [q])) : q ≤ upper p := by
  apply Classical.byContradiction
  intro no
  have diff : 0 < scaledDen p - scaledNum p := Nat.sub_pos_of_lt (scaled_lt hp)
  have step : scaledNum p < (scaledDen p - scaledNum p)*q := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul diff).mp (Nat.lt_of_not_ge no)
  have sum : scaledNum p + (scaledDen p-scaledNum p) = scaledDen p := by
    have := scaled_lt hp
    omega
  have head : scaledNum p * (q+1) < scaledDen p * q := calc
    _ = scaledNum p*q + scaledNum p := Nat.mul_add_one _ _
    _ < scaledNum p*q + (scaledDen p-scaledNum p)*q := Nat.add_lt_add_left step _
    _ = scaledDen p*q := by rw [← Nat.add_mul, sum]
  have num : eulerNum (enlarged p ++ [q]) = eulerNum (enlarged p)*(q+1) := by simp [eulerNum]
  have den : (enlarged p ++ [q]).prod = (enlarged p).prod*q := by simp
  apply Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
    V (enlarged p ++ [q]) [] (positive h) (by simpa using part) (by decide) (fun _ => 0)
    (by simp) (by decide +kernel) _ h.balance
  rw [num, den, Nat.sub_zero]
  calc
    _ = (scaledNum p*(q+1))*L := commute_num _ _ _ _
    _ < (scaledDen p*q)*L := Nat.mul_lt_mul_of_pos_right head (by decide : 0<L)
    _ = _ := commute_den _ _ _ _

/-- Every actual selected alternative has at least two ordinary remainder
members: the only potential singleton would have a forbidden smooth successor. -/
theorem remainder_ne_singleton {V : List Nat} {u v seed p : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (hp : p ∈ alternatives) (pv : p ∈ V)
    (q : Nat) : remainder V (enlarged p) ≠ [q] := by
  intro singleton
  have laws := Support26407FactorSupport.laws_of_seed h.distinct (distinct hp)
    (add_known known pv) h.child h.unique h.seedExclusive h.binaryCongruence
  have mem : q ∈ remainder V (enlarged p) := by rw [singleton]; exact List.mem_cons_self
  have qv := Support26407FactorSupport.outside_mem laws mem
  have fresh := Support26407FactorSupport.out_not_core laws mem
  have lower := outside_bound h known hp pv qv fresh
  have upperBound := singleton_upper h hp (singleton ▸ laws.parts)
  have leaf : ∀ t ∈ remainder V (enlarged p), ¬ t ∣ q+1 := by
    rw [singleton]
    intro t ht dv
    obtain rfl := List.mem_singleton.mp ht
    have one : t ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_refl t)).mpr dv
    exact (Nat.not_le_of_lt (h.ordinary t qv).1.1) (Nat.le_of_dvd (by decide) one)
  obtain ⟨a, b, _, form⟩ := Support26407FactorForms.leaf_form laws h.ordinary h.squareFree mem leaf
  exact exclude_form hp lower upperBound form

/-- The three-way supplier alternative forces at least 37 distinct ordinary
support primes in the original physical balance. -/
theorem support_length {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V)
    (choice : 92594535421 ∈ V ∨ 137437872127 ∈ V ∨ 225618225631 ∈ V) :
    37 ≤ V.length := by
  obtain ⟨p, hp, pv⟩ : ∃ p ∈ alternatives, p ∈ V := by
    rcases choice with h₁ | h₂ | h₃
    · exact ⟨92594535421, by decide, h₁⟩
    · exact ⟨137437872127, by decide, h₂⟩
    · exact ⟨225618225631, by decide, h₃⟩
  have part := (split V (enlarged p) (distinct hp) (add_known known pv)).length_eq
  have card : (enlarged p).length = 35 := by
    simp [enlarged, Support26407BCDEBeyondFloor.core_length]
  rw [List.length_append, card] at part
  have ne := Support26407BCDEBeyondSecond.remainder_ne_nil h known hp pv
  have unique := remainder_ne_singleton h known hp pv
  cases eq : remainder V (enlarged p) with
  | nil => exact (ne eq).elim
  | cons q qs =>
    cases qs with
    | nil => exact (unique q eq).elim
    | cons q' rest =>
      rw [eq] at part
      simp only [List.length_cons] at part
      omega

#print axioms singleton_upper
#print axioms remainder_ne_singleton
#print axioms support_length
end Support26407BCDEBeyondSingleton
