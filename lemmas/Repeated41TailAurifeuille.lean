import Init

namespace Repeated41TailAurifeuille

private def low (x : Nat) := x*x+(x-1)*(x-1)
private def high (x : Nat) := x*x+(x+1)*(x+1)

private theorem factors (x : Nat) (pos : 0 < x) :
    low x * high x = (2*x*x)^2+1 := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  simp only [low, high, Nat.succ_sub_one]
  grind

private theorem powMod (k : Nat) : 2^(4*k)%15=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

private theorem asSquare (m : Nat) : 4^(2*m+1) = (2*2^m*2^m)^2 := by
  have h : (4:Nat)=2^2 := by decide
  rw [h,← Nat.pow_mul,show 2*(2*m+1)=(1+m+m)*2 by omega,Nat.pow_mul]
  rw [Nat.pow_add,Nat.pow_add]

private theorem high_residue {x : Nat} (h : x%15=4) : high x % 15=11 := by
  have hs : (x+1)%15=5 := by omega
  rw [high,Nat.add_mod,Nat.mul_mod x x,Nat.mul_mod (x+1) (x+1),hs,h]

private theorem low_residue {x : Nat} (h : x%15=8) : low x % 15=8 := by
  have h' : (x-1)%15=7 := by omega
  rw [low,Nat.add_mod,Nat.mul_mod x x,Nat.mul_mod (x-1) (x-1),h',h]

/-- Each forbidden class has an explicit divisor of its binary seed that is
two modulo three and coprime to five. -/
theorem obstruction (d : Nat) (hd : d%8=5 ∨ d%8=7) :
    ∃ F : Nat, F ∣ 4^d+1 ∧ F%3=2 ∧ ¬ 5 ∣ F := by
  let k:= d/8
  rcases hd with h | h
  · let m:=4*k+2
    let x:=2^m
    have hm : d=2*m+1 := by dsimp [m,k]; omega
    have hx : x%15=4 := by
      dsimp [x,m]
      rw [Nat.pow_add,Nat.mul_mod,powMod]
    have hr:=high_residue hx
    refine ⟨high x,?_,by omega,by omega⟩
    rw [hm,asSquare,← factors x (Nat.two_pow_pos _)]
    exact Nat.dvd_mul_left _ _
  · let m:=4*k+3
    let x:=2^m
    have hm : d=2*m+1 := by dsimp [m,k]; omega
    have hx : x%15=8 := by
      dsimp [x,m]
      rw [Nat.pow_add,Nat.mul_mod,powMod]
    have hr:=low_residue hx
    refine ⟨low x,?_,by omega,by omega⟩
    rw [hm,asSquare,← factors x (Nat.two_pow_pos _)]
    exact Nat.dvd_mul_right _ _

/-- A product of factors congruent to one modulo three also has that residue. -/
theorem product_residue (P : List Nat) (h : ∀ q ∈ P, q%3=1) : P.prod%3=1 := by
  induction P with
  | nil => decide
  | cons a t ih =>
    rw [List.prod_cons,Nat.mul_mod,h a (by simp),ih (by intro p hp; exact h p (by simp [hp]))]

end Repeated41TailAurifeuille
