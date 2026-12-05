module

prelude
public import DecimalBinaryLift
import Init.Data.Nat.Mod
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

public section
namespace A154258.Decimal

private theorem binary_lift_cases (x z d : Nat) (hd : 0<d) (h : x%d=z%d) :
    x%(d*2)=z%(d*2) ∨ (x+d)%(d*2)=z%(d*2) := by
  have hx : x%(d*2)=x%d+d*(x/d%2) := Nat.mod_mul
  have hz : z%(d*2)=z%d+d*(z/d%2) := Nat.mod_mul
  have hnext : (x+d)%(d*2)=x%d+d*((x/d+1)%2) := by
    rw [Nat.mod_mul, Nat.add_mod_right, Nat.add_div_right _ hd]
  rcases Nat.mod_two_eq_zero_or_one (x/d) with hx0 | hx1
  · rcases Nat.mod_two_eq_zero_or_one (z/d) with hz0 | hz1
    · exact Or.inl (by simp only [hx,hz,h,hx0,hz0])
    · have hnext1 : (x/d+1)%2=1 := by omega
      exact Or.inr (by simp only [hnext,hz,h,hnext1,hz1])
  · rcases Nat.mod_two_eq_zero_or_one (z/d) with hz0 | hz1
    · have hnext0 : (x/d+1)%2=0 := by omega
      exact Or.inr (by simp only [hnext,hz,h,hnext0,hz0])
    · exact Or.inl (by simp only [hx,hz,h,hx1,hz1])

private theorem odd_scalar_shift (x d : Nat) (hx : x%2=1) :
    ((1+d)*x)%(d*2) = (x+d)%(d*2) := by
  have decomp := Nat.div_add_mod x 2
  have repr : x=1+2*(x/2) := by omega
  have regroup : (1+d)*x=(x+d)+(d*2)*(x/2) := by
    calc
      (1+d)*x = x+d*x := by grind
      _ = x+d*(1+2*(x/2)) := congrArg (fun v => x+d*v) repr
      _ = (x+d)+(d*2)*(x/2) := by grind
  rw [regroup,Nat.add_mul_mod_self_left]

/-- Every odd residue class modulo 4·2^k occurs as a Fibonacci number. -/
theorem every_odd_binary_residue (k z : Nat) (hz : z%2=1) :
    ∃ n : Nat, (fibPair n).1%(4*2^k)=z%(4*2^k) := by
  induction k with
  | zero =>
    have h' : z%4%2=z%2 := Nat.mod_mul_right_mod z 2 2
    have bounds := Nat.mod_lt z (by decide : 0<4)
    have h : z%4=1 ∨ z%4=3 := by omega
    rcases h with h1 | h3
    · exact ⟨2, by simpa [h1] using binary_base.1⟩
    · exact ⟨4, by simpa [h3] using binary_base.2⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    let d := 4*2^k
    have hd : 0<d := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have d2 : d*2=8*2^k := by dsimp [d]; omega
    have ds : 4*2^(k+1)=d*2 := by simp [d,Nat.pow_succ,Nat.mul_assoc]
    have modulus (v : Nat) : v%d%2=v%2 := by
      have dv : d=2*(2*2^k) := by dsimp [d]; omega
      rw [dv,Nat.mod_mul_right_mod]
    have hn' : (fibPair n).1%2=1 := by
      rw [← modulus,hn,modulus,hz]
    rcases binary_lift_cases (fibPair n).1 z d hd hn with h | h
    · exact ⟨n, by rwa [ds]⟩
    · refine ⟨n+6*2^k, ?_⟩
      rw [ds,d2,binary_fibonacci_shift,← d2]
      exact (odd_scalar_shift (fibPair n).1 d hn').trans h

end A154258.Decimal

#print axioms A154258.Decimal.every_odd_binary_residue
