import IntervalMonotone

namespace Erdos142Interval90.Survivors85
open FourTermInterval FourTermInterval.Endpoint

private def conflicts (m x code : Nat) : Prop :=
  let a := code % 128
  let d := code / 128
  0 < d ∧ a+3*d < 85 ∧
    ∀ j : Fin 4, a+j.val*d = x ∨ m.testBit (a+j.val*d) = true

private instance (m x c : Nat) : Decidable (conflicts m x c) := by
  unfold conflicts
  infer_instance

private theorem off {s : Nat → Bool} {m x c : Nat} (free : Free s 85)
    (inc : ∀ i < 85, m.testBit i = true → s i = true) (cert : conflicts m x c) : s x = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨hd,hi,sites⟩ := cert
  let a := c % 128
  let d := c / 128
  have chosen (j : Fin 4) : s (a+j.val*d) = true := by
    rcases sites j with atX | known
    · exact atX.symm ▸ yes
    · apply inc _ _ known
      have jbound := j.isLt
      change a+3*d < 85 at hi
      calc a+j.val*d ≤ a+3*d := Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a
           _ < 85 := hi
  apply free a d hd hi
  · simpa [a,d] using chosen 0
  · simpa [a,d] using chosen 1
  · exact chosen 2
  · exact chosen 3

private def safe (m : Nat) := ∀ a : Fin 85, ∀ d : Fin 29,
  0 < d.val → a.val+3*d.val < 85 →
    ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧
      m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)
private instance (m : Nat) : Decidable (safe m) := by unfold safe; infer_instance

private theorem safe_free {m : Nat} (h : safe m) : Free m.testBit 85 := by
  intro a d hd hi p q r t
  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨p,q,r,t⟩

def Outside (m : Nat) (s : Nat → Bool) : Prop :=
  ∀ i < 85, i < 40 ∨ 45 ≤ i → s i = m.testBit i

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem complete {m : Nat} {s : Nat → Bool} (free : Free s 85) (fringes : Outside m s)
    (empty : ∀ j : Fin 5, m.testBit (40+j.val) = false)
    (witnesses : ∀ j : Fin 5, ∃ c, conflicts m (40+j.val) c)
    (mass : count m.testBit 0 85 = 38) :
    count s 0 85 = 38 ∧ ∀ j : Fin 5, s (40+j.val) = false := by
  have inc (i : Nat) (hi : i < 85) (bit : m.testBit i = true) : s i = true := by
    by_cases out : i < 40 ∨ 45 ≤ i
    · rw [fringes i hi out,bit]
    · let j : Fin 5 := ⟨i-40,by omega⟩
      have impossible := empty j
      rw [show 40+j.val=i by dsimp [j]; omega,bit] at impossible
      contradiction
  have middle (j : Fin 5) : s (40+j.val) = false := by
    obtain ⟨c,hc⟩ := witnesses j
    exact off free inc hc
  refine ⟨?_,middle⟩
  rw [←mass]
  apply count_agree
  intro i _ hi
  by_cases out : i < 40 ∨ 45 ≤ i
  · exact fringes i hi out
  · let j : Fin 5 := ⟨i-40,by omega⟩
    have eq : 40+j.val = i := by dsimp [j]; omega
    rw [←eq,middle j,empty j]

theorem profile0 : Free (28019597930098301318464439 : Nat).testBit 85 ∧
    ∀ s, Free s 85 → Outside 28019597930098301318464439 s →
      count s 0 85 = 38 ∧ ∀ k : Fin 5, s (40+k.val) = false := by
  refine ⟨safe_free (by decide +kernel), ?_⟩
  intro s free fringes
  apply complete free fringes (by decide +kernel) _ (by decide +kernel)
  let codes : Array Nat := #[1415, 666, 1042, 555, 1669]
  have checked : ∀ k : Fin 5, conflicts 28019597930098301318464439 (40+k.val) (codes[k.val]?.getD 0) := by decide +kernel
  exact fun k => ⟨_,checked k⟩

#print axioms profile0
theorem profile1 : Free (27580776812229968521552311 : Nat).testBit 85 ∧
    ∀ s, Free s 85 → Outside 27580776812229968521552311 s →
      count s 0 85 = 38 ∧ ∀ k : Fin 5, s (40+k.val) = false := by
  refine ⟨safe_free (by decide +kernel), ?_⟩
  intro s free fringes
  apply complete free fringes (by decide +kernel) _ (by decide +kernel)
  let codes : Array Nat := #[1415, 797, 550, 547, 428]
  have checked : ∀ k : Fin 5, conflicts 27580776812229968521552311 (40+k.val) (codes[k.val]?.getD 0) := by decide +kernel
  exact fun k => ⟨_,checked k⟩

#print axioms profile1
theorem profile2 : Free (27580813129257363637232055 : Nat).testBit 85 ∧
    ∀ s, Free s 85 → Outside 27580813129257363637232055 s →
      count s 0 85 = 38 ∧ ∀ k : Fin 5, s (40+k.val) = false := by
  refine ⟨safe_free (by decide +kernel), ?_⟩
  intro s free fringes
  apply complete free fringes (by decide +kernel) _ (by decide +kernel)
  let codes : Array Nat := #[1415, 797, 550, 547, 428]
  have checked : ∀ k : Fin 5, conflicts 27580813129257363637232055 (40+k.val) (codes[k.val]?.getD 0) := by decide +kernel
  exact fun k => ⟨_,checked k⟩

#print axioms profile2
end Erdos142Interval90.Survivors85
