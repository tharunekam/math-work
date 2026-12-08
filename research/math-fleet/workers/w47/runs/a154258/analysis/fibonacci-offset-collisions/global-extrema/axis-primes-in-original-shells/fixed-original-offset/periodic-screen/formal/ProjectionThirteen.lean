import DoublingSteps

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling

private theorem period13 (n : ℕ) : fibR (ZMod 13) n = fibR (ZMod 13) (n%84) := by
  apply period_reduce (fibR (ZMod 13)) 84
  intro j
  have e := (shift_scalar (R:=ZMod 13) 84 1 (by decide +kernel) (by decide +kernel) j).1
  simpa only [Nat.add_comm j 84, one_mul] using e

private theorem ordinary13Table : ∀ j : Fin 84, j.val%3=0 →
    (3:ZMod 13)+2-fibR (ZMod 13) j.val≠1 := by decide +kernel

private theorem square13Table : ∀ j : Fin 84, j.val%3≠0 →
    (3:ZMod 13)+9-(fibR (ZMod 13) j.val)^2≠1 := by decide +kernel

theorem ordinary_ne_one_mod_thirteen (m : ZMod 13) (hm : m^2=3)
    (s : ℕ) (valid : s%3=0) : m^2+2-fibR (ZMod 13) s ≠ 1 := by
  rw [hm,period13 s]
  apply ordinary13Table ⟨s%84,Nat.mod_lt _ (by decide)⟩
  change s%84%3=0
  simpa only [Nat.mod_mod_of_dvd s (by decide : 3∣84)] using valid

theorem square_ne_one_mod_thirteen (m : ZMod 13) (hm : m^2=3)
    (t : ℕ) (valid : t%3≠0) : m^2+9-(fibR (ZMod 13) t)^2 ≠ 1 := by
  rw [hm,period13 t]
  apply square13Table ⟨t%84,Nat.mod_lt _ (by decide)⟩
  change t%84%3≠0
  simpa only [Nat.mod_mod_of_dvd t (by decide : 3∣84)] using valid

/-- A normalized Fibonacci matrix with trace zero and determinant one squares to minus I. -/
theorem trace_zero_square {R : Type*} [CommRing R] (a b : R)
    (trace : 2*a+b=0) (det : a^2+a*b-b^2=1) :
    a^2+b^2=(-1:R) ∧ 2*a*b+b^2=0 ∧ 5*b^2=(-4:R) := by
  constructor
  · linear_combination a*trace - det
  constructor
  · linear_combination b*trace
  · linear_combination (2*a+b)*trace - 4*det

#print axioms ordinary_ne_one_mod_thirteen
#print axioms square_ne_one_mod_thirteen
#print axioms trace_zero_square
end A154258.AxisDoubling
