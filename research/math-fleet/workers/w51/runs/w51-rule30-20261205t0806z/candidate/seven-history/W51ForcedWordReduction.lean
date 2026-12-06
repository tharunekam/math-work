import W51ForcedCompanion

/-! A purely arithmetic equivalent of both hypotheses in Hee-San's
upstream R2 reduction. The three quantified inputs are the positive
period, its finite nonzero bit word, and the arbitrary initial integer.
Both trajectories use explicit natural-number operations. -/
namespace W51.ForcedWordReduction
open W51.ForcedHalf W51.ForcedPacked W51.IsolatedDriver W51.ForcedCompanion

def H1 : Prop := ∀ (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat), 0 < p →
  (∀ t, w (t+p) = w t) → (∃ t, w t = true ∧ w (t+1) = true) →
  (∃ K, ∀ j, K ≤ j → X 0 j = false) →
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0 || w t)) →
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j)) →
  ∃ t, w t = true ∧ X t 0 = w (t+1)

def digit (p z t : Nat) := z.testBit (t%p)

def Arithmetic : Prop := ∀ p z n : Nat, 0<p → 0<z → z<2^p →
  ∃ t, rows (digit p z) n t≠companion (digit p z) n t

private theorem clock (p z t : Nat) : digit p z (t+p)=digit p z t := by
  simp only [digit,Nat.add_mod_right]

private theorem many {w : Nat → Bool} {p : Nat} (period : ∀ t, w (t+p)=w t)
    (a k : Nat) : w (a+k*p)=w a := by
  induction k with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]

private theorem word_recovers (w : Nat → Bool) (p : Nat) (positive : 0<p)
    (period : ∀ t, w (t+p)=w t) : digit p (W51.SevenHistory.pack w p 0)=w := by
  funext t
  change (W51.SevenHistory.pack w p 0).testBit (t%p)=w t
  rw [W51.SevenHistory.packed_value _ _ _ _ (Nat.mod_lt t positive),Nat.zero_add]
  have back := many period (t%p) (t/p)
  rw [show t%p+(t/p)*p=t by rw [Nat.mul_comm (t/p) p]; exact Nat.mod_add_div t p] at back
  exact back.symm

/-- Every nonwhite periodic driver has a nonzero word code below 2^p. -/
theorem encoded_nonwhite (w : Nat → Bool) (p : Nat) (positive : 0<p)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) :
    ∃ z, 0<z ∧ z<2^p ∧ digit p z=w := by
  let z := W51.SevenHistory.pack w p 0
  have size : z<2^p := W51.SevenHistory.packed_bound _ _ _
  have recovery : digit p z=w := word_recovers w p positive period
  have nonzero : 0<z := by
    apply Nat.pos_of_ne_zero
    intro empty
    obtain ⟨t,on⟩ := black
    have bit := (congrFun recovery t).trans on
    change z.testBit (t%p)=true at bit
    rw [empty,Nat.zero_testBit] at bit
    contradiction
  exact ⟨z,nonzero,size,recovery⟩

private theorem finite_model (w : Nat → Bool) (n : Nat) : FiniteRow (cells w n) := by
  refine ⟨n,?_⟩
  intro j high
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n))
    (Nat.pow_le_pow_of_le (by decide) high))

/-- The packed finite row realizes every later cell of an evolution
whose physical time-zero bits agree with the supplied natural seed. -/
theorem from_initial (w : Nat → Bool) (X : Nat → Nat → Bool) (n : Nat)
    (ex : Evolves w X) (initial : ∀ j, X 0 j=n.testBit j) : ∀ t j, X t j=cells w n t j := by
  have ey := physical w n
  intro t
  induction t with
  | zero => exact initial
  | succ t ih =>
    intro j
    cases j with
    | zero => rw [ex.1,ey.1,ih 0,ih 1]
    | succ j => rw [ex.2,ey.2,ih j,ih (j+1),ih (j+2)]

/-- The binary encoding represents every finite western row under
an arbitrary driver, including every later cell. -/
theorem represents (w : Nat → Bool) (X : Nat → Nat → Bool) (finite : FiniteRow X)
    (ex : Evolves w X) : ∃ n, ∀ t j, X t j=cells w n t j := by
  obtain ⟨K,endAt⟩ := finite
  let n := W51.SevenHistory.pack (X 0) K 0
  have size : n<2^K := W51.SevenHistory.packed_bound _ _ _
  have initial (j : Nat) : X 0 j=cells w n 0 j := by
    by_cases low : j<K
    · have e := W51.SevenHistory.packed_value (X 0) K 0 j low
      simpa only [cells,rows,n,Nat.zero_add] using e.symm
    · rw [endAt j (by omega)]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size
        (Nat.pow_le_pow_of_le (by decide) (by omega)))).symm
  exact ⟨n,from_initial w X n ex initial⟩

/-- A single existential discrepancy between two computable integer
sequences covers both driver classes in the original reduction. -/
theorem both_iff_arithmetic : H1 ∧ H2 ↔ Arithmetic := by
  classical
  constructor
  · rintro ⟨adjacent,separate⟩ p z n positive nonzero size
    let w := digit p z
    let X := cells w n
    have ex := physical w n
    have fin := finite_model w n
    have black : ∃ t, w t=true := by
      have small := (Nat.log2_lt (Nat.ne_of_gt nonzero)).mpr size
      refine ⟨z.log2,?_⟩
      change z.testBit (z.log2%p)=true
      rw [Nat.mod_eq_of_lt small,Nat.testBit_log2 (Nat.ne_of_gt nonzero)]
    apply (separation_iff w n).mpr
    by_cases pair : ∃ t, w t=true ∧ w (t+1)=true
    · exact adjacent w X p positive (clock p z) pair fin ex.1 ex.2
    · have isolated (t : Nat) (on : w t=true) : w (t+1)=false := by
        cases next : w (t+1) with
        | false => rfl
        | true => exact False.elim (pair ⟨t,on,next⟩)
      exact separate w X p positive (clock p z) black isolated fin ex.1 ex.2
  · intro arithmetic
    have all (w : Nat → Bool) (X : Nat → Nat → Bool) (p : Nat) (positive : 0<p)
        (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) (finite : FiniteRow X)
        (ex : Evolves w X) : Witness w X := by
      obtain ⟨n,same⟩ := represents w X finite ex
      obtain ⟨z,nonzero,size,recovery⟩ := encoded_nonwhite w p positive period black
      have separated := arithmetic p z n positive nonzero size
      rw [recovery] at separated
      obtain ⟨t,on,hit⟩ := (separation_iff w n).mp separated
      exact ⟨t,on,(same t 0).trans hit⟩
    constructor
    · intro w X p pos per pair finite boundary interior
      obtain ⟨t,on,_⟩ := pair
      exact all w X p pos per ⟨t,on⟩ finite ⟨boundary,interior⟩
    · intro w X p pos per black _ finite boundary interior
      exact all w X p pos per black finite ⟨boundary,interior⟩

#print axioms from_initial
#print axioms encoded_nonwhite
#print axioms represents
#print axioms both_iff_arithmetic
end W51.ForcedWordReduction
