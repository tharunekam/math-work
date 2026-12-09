prelude
import Init.Omega
import Init.Data.Int.Pow

namespace Rule30ClockPadding

/-- An odd identity length and a dyadic identity length fill every later
clock time above the stated Frobenius bound. -/
theorem dyadic_odd_coin (L : Nat) (odd : L%2=1) (r : Nat) : ∀ n,
    (2^r-1)*(L-1)≤n → ∃ a b : Nat, n=a*L+b*2^r := by
  induction r with
  | zero =>
    intro n _
    exact ⟨0,n,by simp⟩
  | succ r ih =>
    intro n hn
    let e := n%2
    let N := (n-e*L)/2
    have pq : 0<2^r := Nat.two_pow_pos r
    have mul : (2^(r+1)-1)*(L-1) =
        2*((2^r-1)*(L-1))+(L-1) := by
      rw [Nat.pow_succ]
      have eq : 2^r*2-1=2*(2^r-1)+1 := by omega
      rw [eq,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    rw [mul] at hn
    have cases_e : e=0 ∨ e=1 := by dsimp [e]; omega
    have bound : (2^r-1)*(L-1)≤N := by
      rcases cases_e with he|he <;> dsimp [N] <;> rw [he] <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.sub_zero]
      · omega
      · have hnodd : n%2=1 := he
        omega
    have split : n=2*N+e*L := by
      rcases cases_e with he|he <;> dsimp [N] <;> rw [he] <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.sub_zero,Nat.add_zero]
      · have hnEven : n%2=0 := he
        omega
      · have hnOdd : n%2=1 := he
        omega
    obtain ⟨a,b,hab⟩ := ih N bound
    refine ⟨2*a+e,b,?_⟩
    calc n = 2*(a*L+b*2^r)+e*L := split.trans (congrArg (fun v => 2*v+e*L) hab)
         _ = (2*a+e)*L+b*2^(r+1) := by
          rw [Nat.mul_add,Nat.add_mul,Nat.pow_succ]
          have hh : 2*(b*2^r) = b*(2^r*2) := by
            rw [Nat.mul_comm 2 (b*2^r),Nat.mul_assoc]
          rw [hh,Nat.mul_assoc 2 a L]
          omega

#print axioms dyadic_odd_coin

end Rule30ClockPadding
