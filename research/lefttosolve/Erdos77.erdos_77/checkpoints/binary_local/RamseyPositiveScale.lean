prelude
import RamseyPositiveFour

namespace Erdos77OneSided

open Erdos77Welch (dot four)

private theorem mul_mono {a b c d : Int} (ab : a≤b) (cd : c≤d) (c0 : 0≤c) (b0 : 0≤b) :
    a*c≤b*d := Int.le_trans (Int.mul_le_mul_of_nonneg_right ab c0) (Int.mul_le_mul_of_nonneg_left cd b0)

/-- The cubic one-sided obstruction applies on every integer scale in this
explicit quadratic range. All parameters are integer-valued. -/
theorem gap_on_band (S N D : Int) (dmin : 10≤D) (lb : 4*(D*D)≤S)
    (lo : S+S≤N) (hi : N≤S+S+S) :
    (S*S)*poly (D+D) D N+(S*S)*((S*S)*(D*(D+D)*(D+D))) <
      ((D+D)+(D+D)-D)*(N*((S*S)*(S*S))) := by
  let C:=D+D
  let M:=S*S
  let U:=C+C-D
  let B:=D*C*C
  have d0 : 0≤D := by omega
  have dd : D≤D*D := by
    have h:=Int.mul_le_mul_of_nonneg_right (show 1≤D by omega) d0
    simpa only [Int.one_mul] using h
  have s0 : 0<S := by omega
  have ss : 0<M := Int.mul_pos s0 s0
  have s3pos : 0<S*M := Int.mul_pos s0 ss
  have c0 : 0≤C := by dsimp only [C]; omega
  have cS : C≤S := by dsimp only [C]; omega
  have n0 : 0≤N := by omega
  have sum0 : 0≤N+C := by omega
  have c2 : C*C=4*(D*D) := by dsimp only [C]; rw [Int.add_mul]; simp only [Int.mul_add]; omega
  have b : B≤D*S := by
    change D*C*C≤D*S
    rw [Int.mul_assoc,c2]
    exact Int.mul_le_mul_of_nonneg_left lb d0
  have uq : U=3*D := by dsimp only [U,C]; omega
  have un : 6*(D*S)≤U*N := by
    have step:=Int.mul_le_mul_of_nonneg_left lo (show 0≤3*D by omega)
    rw [uq,Int.mul_add] at *
    have eq : 3*D*S=3*(D*S) := Int.mul_assoc _ _ _
    omega
  have gain : 5*(D*S)≤U*N-B := by omega
  have sq : (N+C)*(N+C)≤(4*S)*(4*S) := mul_mono (by omega) (by omega) sum0 (by omega)
  have bound : poly C D N≤3*S*((4*S)*(4*S)) :=
    mul_mono (by omega) sq (sq_nonneg _) (by omega)
  have p48 : 3*S*((4*S)*(4*S))=48*(S*M) := by
    change 3*S*((4*S)*(4*S))=(3*4*4)*(S*(S*S))
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have p50 : 48*(S*M)<(5*D)*(S*M) :=
    Int.mul_lt_mul_of_pos_right (by omega) s3pos
  have right : (5*D)*(S*M)=M*(5*(D*S)) := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have increase:=Int.mul_le_mul_of_nonneg_left gain (Int.le_of_lt ss)
  have gap : poly C D N<M*(U*N-B) := Int.lt_of_le_of_lt bound
    (p48 ▸ Int.lt_of_lt_of_le p50 (right ▸ increase))
  rw [Int.mul_sub] at gap
  have h : poly C D N+M*B<M*(U*N) := by omega
  have t:=Int.mul_lt_mul_of_pos_left h ss
  rw [Int.mul_add] at t
  have ord : M*(M*(U*N))=U*(N*(M*M)) := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [ord] at t
  exact t

theorem positive_four_at_large_order {s n : Nat} (hs : 0<s) (a : Nat → Nat → Int) (D : Int)
    (dmin : 10≤D) (lb : 4*(D*D)≤(s:Int)) (lo : 2*s≤n) (hi : n≤3*s)
    (sg : ∀i, i<2*s → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (pair : ∀i, i<2*s → ∀j, j<2*s → i≠j → dot n (a i) (a j)≤D) :
    ∃u, u<s ∧ ∃v, v<s ∧ ∃w, w<s ∧ ∃z, z<s ∧ u≠w ∧ v≠z ∧ D<four n a u (s+v) w (s+z) := by
  apply positive_four hs a (D+D) D (by omega) (Int.le_refl _) sg pair
  have h:=gap_on_band (s:Int) (n:Int) D dmin lb (by omega) (by omega)
  simpa only [Int.natCast_mul] using h

end Erdos77OneSided

#print axioms Erdos77OneSided.gap_on_band
#print axioms Erdos77OneSided.positive_four_at_large_order
