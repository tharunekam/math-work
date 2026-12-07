module

prelude
public import CofactorSieve
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.CofactorSieve

private theorem consecutive_even (m : Nat) : (m*(m+1))%2=0 := by
  rw [Nat.mul_mod,Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> rw [h] <;> decide

/-- In the last gap between consecutive squares, the only odd composite residual
at least two below the upper input that has no proper divisor below m is m². -/
theorem square_exception {m n r : Nat} (cap : n<(m+1)^2) (gap : r+2≤n)
    (hr : 1<r) (odd : r%2=1)
    (sieve : ∀ a b, r=a*b → 1<a → 1<b → m≤a) :
    PrimeByFactors r ∨ (r=m^2 ∧ PrimeByFactors m) := by
  rcases Classical.em (PrimeByFactors r) with prime|comp
  · exact Or.inl prime
  obtain ⟨a,b,ha,hb,eqr⟩:=split_composite hr comp
  have ma:=sieve a b eqr ha hb
  have mb:=sieve b a (by rw [eqr,Nat.mul_comm]) hb ha
  have classify (p q : Nat) (mp : m≤p) (pq : p≤q) (hp : 1<p) (eq : r=p*q) :
      r=m^2 ∧ PrimeByFactors m := by
    have pm : p=m := by
      apply Classical.byContradiction
      intro ne
      have z:=Nat.mul_le_mul (show m+1≤p by omega) (show m+1≤q by omega)
      rw [←Nat.pow_two,←eq] at z
      omega
    subst p
    have qm : q=m := by
      have notbig : ¬m+2≤q := by
        intro big
        have z:=Nat.mul_le_mul_left m big
        have sq : (m+1)^2=m*(m+2)+1 := by
          rw [Nat.pow_two]
          simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_succ,Nat.mul_zero]
          omega
        omega
      have notone : q≠m+1 := by
        intro e
        rw [eq,e,consecutive_even] at odd
        omega
      omega
    subst q
    have square : r=m^2 := eq.trans (Nat.pow_two _).symm
    refine ⟨square,?_⟩
    apply Classical.byContradiction
    intro nc
    obtain ⟨u,v,hu,hv,e⟩:=split_composite hp nc
    have small : u<m := by rw [e];exact (Nat.lt_mul_iff_one_lt_right (by omega)).2 hv
    have proper : 1<v*m := by
      have z:=Nat.mul_le_mul (show 2≤v by omega) (show 2≤m by omega)
      omega
    have low:=sieve u (v*m) (by calc
      r=m*m := eq
      _=(u*v)*m := by rw [←e]
      _=u*(v*m) := Nat.mul_assoc ..) hu proper
    omega
  rcases Nat.le_total a b with ab|ba
  · exact Or.inr (classify a b ma ab ha eqr)
  · exact Or.inr (classify b a mb ba hb (by rw [eqr,Nat.mul_comm]))

#print axioms square_exception
end A154258.CofactorSieve
