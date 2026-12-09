import Repeated41Tail1913Lucas

namespace Repeated41Tail1913Certificates
open Repeated41Tail1913Lucas

/-- Binary modular exponentiation. Fuel is only a structural termination bound. -/
def powLoop (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1%m
  | fuel+1, e => if e=0 then 1%m else
      let r := powLoop m a fuel (e/2)
      (r*r*a^(e%2))%m

theorem powLoop_correct (m a fuel e : Nat) (he : e<2^fuel) : powLoop m a fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    simp [powLoop,hz]
  | succ f ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    · have hh : e/2 < 2^f := by rw [Nat.pow_succ] at he; omega
      rw [powLoop,if_neg hz,ih _ hh]
      have tw : (a^(e/2)%m*(a^(e/2)%m))%m=(a^(e/2)*a^(e/2))%m := by
        rw [Nat.mod_mul_mod,Nat.mul_mod_mod]
      rw [← Nat.mod_mul_mod _ (a^(e%2)) m,tw,Nat.mod_mul_mod,←Nat.pow_add,←Nat.pow_add]
      rw [show e/2+e/2+e%2=e by omega]


/-- Binary modular computations with an explicit 40-bit exponent bound. -/
theorem certify (p a : Nat) (fs : List (Nat × Nat)) (hp : 1 < p) (bound : p < 2^40)
    (factored : factorProduct fs = p-1) (ret : powLoop p a 40 (p-1) = 1)
    (known : ∀ f ∈ fs, ByDivisors f.1)
    (proper : fs.all (fun f => decide (powLoop p a 40 ((p-1)/f.1) ≠ 1)) = true) : ByDivisors p := by
  have small : p-1 < 2^40 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound
  apply scalarLucas p a hp ((powLoop_correct p a 40 (p-1) small).symm.trans ret)
  intro q prime divides
  obtain ⟨f, hf, eq⟩ := factorMember naturalFactorRules prime fs known (factored.symm ▸ divides)
  have neq := of_decide_eq_true ((List.all_eq_true.mp proper) f hf)
  have hdiv : (p-1)/f.1 < 2^40 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  rw [powLoop_correct _ _ _ _ hdiv,eq] at neq
  exact neq

theorem knownNil : ∀ f ∈ ([] : List (Nat × Nat)), ByDivisors f.1 := by simp

theorem knownCons {f : Nat × Nat} {fs : List (Nat × Nat)} (h : ByDivisors f.1)
    (hs : ∀ g ∈ fs, ByDivisors g.1) : ∀ g ∈ f::fs, ByDivisors g.1 := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | inTail
  · exact h
  · exact hs g inTail

end Repeated41Tail1913Certificates
