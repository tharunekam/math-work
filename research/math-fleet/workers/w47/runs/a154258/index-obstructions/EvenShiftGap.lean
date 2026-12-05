module

public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace A154258.EvenShiftGap

private theorem succ_bound {n : Nat} (h : 0<n) : Nat.fib (n+1) ≤ 2*Nat.fib n := by
  cases n with
  | zero => omega
  | succ j =>
    change Nat.fib (j+2) ≤ 2*Nat.fib (j+1)
    rw [Nat.fib_add_two]
    have hmono : Nat.fib j ≤ Nat.fib (j+1) := Nat.fib_mono (Nat.le_succ _)
    omega

theorem endpoint_eq (i : Nat) :
    Nat.fib (2*i+4) = Nat.fib (2*i+2) + Nat.fib (i+2)^2 + Nat.fib (i+1)^2 := by
  rw [show 2*i+4=2*(i+1)+2 by omega, Nat.fib_two_mul_add_two (i+1),
      Nat.fib_two_mul_add_two i]
  change Nat.fib (i+2)*(2*Nat.fib (i+1)+Nat.fib (i+2)) =
    Nat.fib (i+1)*(2*Nat.fib i+Nat.fib (i+1))+Nat.fib (i+2)^2+Nat.fib (i+1)^2
  rw [Nat.fib_add_two]
  ring

theorem shift_gap (i s t : Nat) (hi : 0<i) (hs : 1<s) (ht : 1<t) :
    Nat.fib s + Nat.fib t ^ 2 ≤ Nat.fib (2*i+2) + Nat.fib (i+2)^2 ∨
    Nat.fib (2*i+4) < Nat.fib s + Nat.fib t ^ 2 := by
  let a := Nat.fib (i+1)
  let b := Nat.fib (i+2)
  let c := Nat.fib i
  have hb : b=c+a := Nat.fib_add_two
  have hpos : 0<c^2 := Nat.pow_pos (Nat.fib_pos.mpr hi)
  have hL : Nat.fib (2*i+2)=a*(2*c+a) := Nat.fib_two_mul_add_two i
  have hM : Nat.fib (2*i+3)=b^2+a^2 := by
    rw [show 2*i+3=2*(i+1)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+1)
  have hB : Nat.fib (2*i+4)=b*(2*a+b) := by
    rw [show 2*i+4=2*(i+1)+2 by omega]
    exact Nat.fib_two_mul_add_two (i+1)
  have hts : 0<Nat.fib t ^ 2 := Nat.pow_pos (Nat.fib_pos.mpr (by omega))
  have hss : 0<Nat.fib s := Nat.fib_pos.mpr (by omega)
  by_cases highS : 2*i+4 ≤ s
  · exact Or.inr (by have h := Nat.fib_mono highS; omega)
  by_cases highT : i+3 ≤ t
  · have sq : Nat.fib (i+3)^2 = Nat.fib (2*i+4)+a^2 := by
      have next : Nat.fib (i+3)=a+b := Nat.fib_add_two
      rw [next,hB]
      ring
    have m := Nat.pow_le_pow_left (Nat.fib_mono highT) 2
    exact Or.inr (by omega)
  by_cases lowS : s≤2*i+2
  · exact Or.inl (Nat.add_le_add (Nat.fib_mono lowS)
      (Nat.pow_le_pow_left (Nat.fib_mono (by omega : t≤i+2)) 2))
  have hs' : s=2*i+3 := by omega
  rw [hs',hM]
  by_cases td : t=i+2
  · have inner : b^2+a^2+b^2=Nat.fib (2*i+4)+c^2 := by rw [hB,hb]; ring
    rw [td]
    change _ ∨ Nat.fib (2*i+4)<b^2+a^2+b^2
    exact Or.inr (by omega)
  · have m : Nat.fib t^2≤a^2 := Nat.pow_le_pow_left (Nat.fib_mono (by omega : t≤i+1)) 2
    have hh : a≤2*c := succ_bound hi
    have aq : a*a ≤ a*(2*c) := Nat.mul_le_mul_left a hh
    have hsmall : b^2+a^2+a^2 ≤ a*(2*c+a)+b^2 := by
      rw [Nat.mul_add]
      simp only [Nat.pow_two] at *
      omega
    rw [hL]
    exact Or.inl ((Nat.add_le_add_left m _).trans hsmall)

theorem prime_lower_in_gap {i n p s t : Nat} (hi : 0<i) (hs : 1<s) (ht : 1<t)
    (top : n≤Nat.fib (2*i+4)) (w : p+Nat.fib s+Nat.fib t^2=n) :
    n+Nat.fib (i+1)^2 ≤ Nat.fib (2*i+4)+p := by
  have ends := endpoint_eq i
  rcases shift_gap i s t hi hs ht with le | gt
  · omega
  · omega

end A154258.EvenShiftGap
#print axioms A154258.EvenShiftGap.endpoint_eq
#print axioms A154258.EvenShiftGap.shift_gap
#print axioms A154258.EvenShiftGap.prime_lower_in_gap
