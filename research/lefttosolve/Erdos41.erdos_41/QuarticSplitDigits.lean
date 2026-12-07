module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.QuarticSplitDigits

def pack (B C K low middle remainder quotient : Nat) : Nat :=
  low+B*middle+C*remainder+K*quotient

private theorem split {B a c u v : Nat} (ha : a<B) (hc : c<B)
    (eq : a+B*u = c+B*v) : a=c ∧ u=v := by
  have same : a=c := by
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
      using congrArg (fun n => n%B) eq
  subst c
  exact ⟨rfl,Nat.mul_left_cancel (by omega) (Nat.add_left_cancel eq)⟩

/-- Mixed-radix totals identify all four constituent sums; K need not divide a power of B. -/
theorem recover {B C K a b c d u v w x : Nat}
    (sa : a<B) (su : u<B) (sab : a+B*b<C) (suv : u+B*v<C)
    (sabc : a+B*b+C*c<K) (suvw : u+B*v+C*w<K)
    (eq : pack B C K a b c d = pack B C K u v w x) : a=u ∧ b=v ∧ c=w ∧ d=x := by
  obtain ⟨three,last⟩ := split sabc suvw eq
  obtain ⟨two,third⟩ := split sab suv three
  obtain ⟨first,second⟩ := split sa su two
  exact ⟨first,second,third,last⟩

/-- When the lower digits agree, shifting a parameter by r*j gives exactly K*j. -/
theorem twin (B C K r lo mi x j : Nat) (hr : 0<r) :
    pack B C K lo mi ((x+r*j)%r) ((x+r*j)/r) =
      pack B C K lo mi (x%r) (x/r)+K*j := by
  have rem : (x+r*j)%r=x%r := Nat.add_mul_mod_self_left _ _ _
  have quo : (x+r*j)/r=x/r+j := Nat.add_mul_div_left _ _ hr
  simp only [pack,rem,quo,Nat.mul_add,Nat.add_assoc]

end Erdos41.QuarticSplitDigits
#print axioms Erdos41.QuarticSplitDigits.recover
#print axioms Erdos41.QuarticSplitDigits.twin
