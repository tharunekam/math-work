prelude
import PrimePathEndpointWords
import Init.Data.AC
import Init.Data.Nat.Dvd
import Init.Data.List.Notation

/-! The four possible scale/exponent pairs force the entire path from the
Euler product and primality of the terminal vertex alone. -/
namespace PrimePathWordEuler

open PrimePathEndpointWords

def numerator (p : Nat) : List Nat → Nat
  | [] => p+1
  | m::ms => (p+1)*numerator (m*p-1) ms

def denominator (p : Nat) : List Nat → Nat
  | [] => p
  | m::ms => p*denominator (m*p-1) ms

private def mass : List Nat → Nat
  | [] => 1
  | m::ms => m*mass ms

def terminalIsPrime (v : Nat) : Prop := ∀ d, 1 < d → d < v → ¬ d ∣ v

private theorem step_growth {p m : Nat} (hp : 1 < p) (hm : 2 ≤ m) : p < m*p-1 := by
  have scaled := Nat.mul_le_mul_right p hm
  omega

private theorem tail_ok {m : Nat} {ms : List Nat} (h : admissible (m::ms)) : admissible ms :=
  fun i hi => h i (List.Mem.tail _ hi)

private theorem positive (ms : List Nat) {p : Nat} (hp : 1 < p) (ok : admissible ms) :
    0 < denominator p ms ∧ 1 < terminal p ms := by
  induction ms generalizing p with
  | nil => exact ⟨by change 0 < p; omega, hp⟩
  | cons m ms ih =>
    have step := step_growth hp (ok m (List.Mem.head _))
    obtain ⟨hd, he⟩ := ih (Nat.lt_trans hp step) (tail_ok ok)
    exact ⟨Nat.mul_pos (Nat.lt_trans (by decide) hp) hd, he⟩

private theorem telescope (ms : List Nat) {p : Nat} (hp : 1 < p) (ok : admissible ms) :
    numerator p ms * terminal p ms = denominator p ms * ((p+1)*mass ms) := by
  induction ms generalizing p with
  | nil => simp [numerator,terminal,denominator,mass,Nat.mul_comm]
  | cons m ms ih =>
    have step := step_growth hp (ok m (List.Mem.head _))
    have restored : (m*p-1)+1 = m*p := by omega
    have tailEq :=  ih (Nat.lt_trans hp step) (tail_ok ok)
    change ((p+1)*numerator (m*p-1) ms)*terminal (m*p-1) ms =
      (p*denominator (m*p-1) ms)*((p+1)*(m*mass ms))
    rw [Nat.mul_assoc, tailEq, restored]
    ac_rfl

private theorem eliminate {A B p : Nat} (ms : List Nat) (hp : 1 < p) (ok : admissible ms)
    (identity : numerator p ms * A = denominator p ms * B) :
    terminal p ms * B = ((p+1)*mass ms)*A := by
  apply Nat.mul_left_cancel (positive ms hp ok).1
  calc
    _ = (denominator p ms * B) * terminal p ms := by ac_rfl
    _ = (numerator p ms * terminal p ms) * A := by rw [← identity]; ac_rfl
    _ = _ := by rw [telescope ms hp ok]; ac_rfl

private theorem prime_forces {p z : Nat} (ms : List Nat) (hp : 1 < p) (ok : admissible ms)
    (prime : terminalIsPrime (terminal p ms)) (hz : 1 < z) (dvd : z ∣ terminal p ms) :
    terminal p ms = z := by
  have pos := (positive ms hp ok).2
  have bound := Nat.le_of_dvd (by omega : 0 < terminal p ms) dvd
  by_cases same : terminal p ms = z
  · exact same
  · exact False.elim (prime z hz (by omega) dvd)

/-- An admissible path from three realizes 4/3 exactly for the empty word. -/
theorem at_three {ms : List Nat} (ok : admissible ms) (prime : terminalIsPrime (terminal 3 ms)) :
    numerator 3 ms * 9 = denominator 3 ms * 12 ↔ ms = [] := by
  constructor
  · intro eq
    have h := eliminate ms (by decide) ok eq
    change terminal 3 ms * 12 = (4*mass ms)*9 at h
    have d : 3 ∣ terminal 3 ms := ⟨mass ms, by omega⟩
    exact to_three ok (prime_forces ms (by decide) ok prime (by decide) d)
  · rintro rfl
    decide

/-- An admissible path from three realizes 16/11 exactly for the word [4]. -/
theorem at_five {ms : List Nat} (ok : admissible ms) (prime : terminalIsPrime (terminal 3 ms)) :
    numerator 3 ms * 33 = denominator 3 ms * 48 ↔ ms = [4] := by
  constructor
  · intro eq
    have h := eliminate ms (by decide) ok eq
    change terminal 3 ms * 48 = (4*mass ms)*33 at h
    have d : 11 ∣ terminal 3 ms := ⟨3*mass ms-terminal 3 ms, by omega⟩
    exact to_eleven ok (prime_forces ms (by decide) ok prime (by decide) d)
  · rintro rfl
    decide

/-- An admissible path from three realizes 64/43 exactly for [4,4]. -/
theorem at_seven {ms : List Nat} (ok : admissible ms) (prime : terminalIsPrime (terminal 3 ms)) :
    numerator 3 ms * 129 = denominator 3 ms * 192 ↔ ms = [4,4] := by
  constructor
  · intro eq
    have h := eliminate ms (by decide) ok eq
    change terminal 3 ms * 192 = (4*mass ms)*129 at h
    have d : 43 ∣ terminal 3 ms := ⟨3*terminal 3 ms-8*mass ms, by omega⟩
    exact to_fortythree ok (prime_forces ms (by decide) ok prime (by decide) d)
  · rintro rfl
    decide

/-- An admissible path from seven realizes 16/13 exactly for [2]. -/
theorem from_seven {ms : List Nat} (ok : admissible ms) (prime : terminalIsPrime (terminal 7 ms)) :
    numerator 7 ms * 65 = denominator 7 ms * 80 ↔ ms = [2] := by
  constructor
  · intro eq
    have h := eliminate ms (by decide) ok eq
    change terminal 7 ms * 80 = (8*mass ms)*65 at h
    have d : 13 ∣ terminal 7 ms := ⟨7*mass ms-terminal 7 ms, by omega⟩
    exact to_thirteen ok (prime_forces ms (by decide) ok prime (by decide) d)
  · rintro rfl
    decide

end PrimePathWordEuler
