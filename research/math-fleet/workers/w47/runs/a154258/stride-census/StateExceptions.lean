module

public import StateEscape
public import Positive

public section

namespace A154258.Strides

/-- Every pair of forbidden residues leaves an allowed member of every
five-position segment at stride six. -/
def AllFiveSafe (p q : ℕ) : Prop :=
  ∀ (s : ℕ) (a : ZMod p) (b : ZMod q), ∃ i < 5,
    (Nat.fib (s+i*6) : ZMod p) ≠ a ∧ (Nat.fib (s+i*6) : ZMod q) ≠ b

private theorem safe_swap {p q : ℕ} (h : AllFiveSafe p q) : AllFiveSafe q p := by
  intro s a b
  obtain ⟨i,hi,hb,ha⟩ := h s b a
  exact ⟨i,hi,ha,hb⟩

private theorem fail_two (q : ℕ) : ¬AllFiveSafe 2 q := by
  intro h
  obtain ⟨i,hi,ha,_⟩ := h 0 0 0
  interval_cases i <;> exact ha (by decide)

private theorem fail_nineteen (q : ℕ) : ¬AllFiveSafe 19 q := by
  intro h
  obtain ⟨i,hi,ha,hb⟩ := h 15 2 (Nat.fib 27)
  interval_cases i <;> first | exact hb rfl | exact ha (by decide)

/-- The symmetric positions around a Fibonacci period give a two-residue
cover involving 3 and every possible positive partner modulus. -/
theorem fail_three (q : ℕ) (hq : 0 < q) : ¬AllFiveSafe 3 q := by
  obtain ⟨d,hd,per⟩ := A154258.fib_period_multiple (3*q) (Nat.mul_ne_zero (by decide) hq.ne')
  let s := 16*(d-1)+1
  have hT : s+15=d*16 := by dsimp [s]; omega
  have hperiod (m : ℕ) (hm : m ∣ 3*q) (j : ℕ) :
      (Nat.fib (s+15+j) : ZMod m) = (Nat.fib j : ZMod m) := by
    rw [hT, Nat.add_comm]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((per j 16).of_dvd hm)
  have reflect (m : ℕ) (hm : m ∣ 3*q) (j : ℕ) (hj : j % 2 = 1) (hle : j ≤ 15) :
      (Nat.fib (s+15-j) : ZMod m) = (Nat.fib j : ZMod m) := by
    have hspos : 0 < s := by dsimp [s]; omega
    have hcomp : s+15-j-1+1 = s+15-j := by omega
    have htotal : j+(s+15-j-1+1) = s+15 := by omega
    have h0 : (Nat.fib (s+15) : ZMod m) = 0 := by simpa using hperiod m hm 0
    have h1 : (Nat.fib (s+15+1) : ZMod m) = 1 := by simpa using hperiod m hm 1
    have he := (A154258.Lifting.odd_reflection_at_period (R := ZMod m) j (s+15-j-1) hj
      (by rw [htotal]; exact h0) (by rw [htotal]; exact h1)).1
    simpa only [hcomp] using he.symm
  have h3 : 3 ∣ 3*q := dvd_mul_right _ _
  have hq' : q ∣ 3*q := dvd_mul_left _ _
  have e0 : (Nat.fib (s+0*6) : ZMod 3) = 1 := calc
    _ = (Nat.fib 15 : ZMod 3) := by simpa using reflect 3 h3 15 (by decide) (by decide)
    _ = 1 := by decide
  have e1 : (Nat.fib (s+1*6) : ZMod 3) = 1 := calc
    _ = (Nat.fib 9 : ZMod 3) := by
      simpa only [show s+15-9 = s+1*6 by omega] using reflect 3 h3 9 (by decide) (by decide)
    _ = 1 := by decide
  have e2 : (Nat.fib (s+2*6) : ZMod q) = (Nat.fib 3 : ZMod q) := by
    simpa only [show s+15-3 = s+2*6 by omega] using reflect q hq' 3 (by decide) (by decide)
  have e3 : (Nat.fib (s+3*6) : ZMod q) = (Nat.fib 3 : ZMod q) := by
    simpa only [show s+15+3 = s+3*6 by omega] using hperiod q hq' 3
  have e4 : (Nat.fib (s+4*6) : ZMod 3) = 1 := calc
    _ = (Nat.fib 9 : ZMod 3) := by
      simpa only [show s+15+9 = s+4*6 by omega] using hperiod 3 h3 9
    _ = 1 := by decide
  intro h
  obtain ⟨i,hi,ha,hb⟩ := h s 1 (Nat.fib 3)
  interval_cases i
  · exact ha e0
  · exact ha e1
  · exact hb e2
  · exact hb e3
  · exact ha e4

/-- Complete prime-pair classification for simultaneous escape at stride six. -/
theorem all_five_safe_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    AllFiveSafe p q ↔
      (p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 19) ∧ (q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 19) := by
  have necessary (a b : ℕ) (hb : b.Prime) (h : AllFiveSafe a b) :
      a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 19 := by
    exact ⟨fun e => fail_two b (e ▸ h), fun e => fail_three b hb.pos (e ▸ h),
      fun e => fail_nineteen b (e ▸ h)⟩
  constructor
  · intro h
    exact ⟨necessary p q hq h, necessary q p hp (safe_swap h)⟩
  · rintro ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩
    exact two_six_escape p q hp hq a b c x y z

end A154258.Strides

#print axioms A154258.Strides.fail_three
#print axioms A154258.Strides.all_five_safe_iff
