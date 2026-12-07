import RamseyEventualOffDiagonal

namespace Erdos77Traces

open SimpleGraph

/-- Persistent low off-diagonal ratios force a diagonal geometric
upper bound. All terms refer to the registered Ramsey number. -/
theorem diagonal_geometric_of_low_profile (p q a b u v s K₀ : ℕ)
    (pq : q<p) (qpos : 0<q) (bpos : 0<b) (rounding : 3*q≤2*p)
    (density : a*p<b*(p-q)) (margin : u*(q*b^(s+1))<v*(p*a^(s+1)))
    (low : ∀ k≥K₀,v*(classicalRamsey (k-(s+1)) (k+1)-1)<u*(diagonalRamsey k-1)) :
    ∃ K : ℕ, ∀ d : ℕ,q^d*diagonalRamsey (K+d)≤(2*p)^d*diagonalRamsey K := by
  obtain ⟨K₁,enforce⟩ := eventual_off_diagonal_profile p q a b u v s pq qpos bpos density margin
  let K := K₀+K₁+1
  have single (k : ℕ) (ks : K≤k) : q*diagonalRamsey (k+1)≤(2*p)*diagonalRamsey k := by
    let R := diagonalRamsey k
    let C := diagonalRamsey (k+1)
    let H := (C-2)/2
    have lower := Erdos77Bounds.le_diagonalRamsey k
    have pos : 0<R := by dsimp [R]; dsimp [K] at ks; omega
    have block : q*H<p*(R-1) := by
      by_contra! counter
      exact (Nat.not_lt_of_ge (enforce k (by dsimp [K] at ks; omega) counter))
        (low k (by dsimp [K] at ks; omega))
    have h1 := Nat.mul_le_mul_left q (show C≤2*H+3 by dsimp [H]; omega)
    rw [Nat.mul_add] at h1
    have eq1 : q*(2*H)=2*(q*H) := by ac_rfl
    have eq2 : q*3=3*q := Nat.mul_comm ..
    rw [eq1,eq2] at h1
    have gap : p*(R-1)+p=p*R := by
      calc
        _ = p*((R-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := by rw [show R-1+1=R by omega]
    change q*C≤(2*p)*R
    rw [Nat.mul_assoc]
    omega
  refine ⟨K,?_⟩
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have step := single (K+d) (by omega)
    have next := (Nat.mul_le_mul_left (q^d) step).trans
        (show q^d*((2*p)*diagonalRamsey (K+d))≤(2*p)*((2*p)^d*diagonalRamsey K) by
          calc
            _ = (2*p)*(q^d*diagonalRamsey (K+d)) := by ac_rfl
            _ ≤ _ := Nat.mul_le_mul_left _ ih)
    calc
      _ = q^d*(q*diagonalRamsey ((K+d)+1)) := by
        rw [Nat.pow_succ,show K+(d+1)=(K+d)+1 by omega,Nat.mul_assoc]
      _ ≤ (2*p)*((2*p)^d*diagonalRamsey K) := next
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

end Erdos77Traces

#print axioms Erdos77Traces.diagonal_geometric_of_low_profile
