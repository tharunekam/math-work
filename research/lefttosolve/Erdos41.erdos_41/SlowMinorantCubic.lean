module
prelude
public import SlowMinorantConverse
public import Init.Grind

@[expose] public section
namespace Erdos41.SlowMinorantCubic
open SlowMinorant SlowMinorantRanks

/-- An integer formulation of convergence above the scale (Bn)^3. -/
def CubicRegular (a : Nat → Nat) (B : Nat) : Prop :=
  ∀q,∃N,∀n,N≤n → (B*n)^3≤a n ∧ q*(a n-(B*n)^3)≤n^3

theorem eventually_small_succ {d : Nat → Nat} (lag : Sublinear d) (q : Nat) :
    ∃N,∀n,N≤n → q*(d n+1)≤n := by
  obtain ⟨C,bound⟩ := lag (2*q)
  refine ⟨C+2*q,fun n hn => ?_⟩
  have h := bound n
  rw [Nat.mul_assoc] at h
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem cube_difference_bound (x d : Nat) : (x+d)^3≤x^3+3*(x+d)^2*d := by
  have polynomial : x^3+3*(x+d)^2*d=(x+d)^3+(3*x*d^2+2*d^3) := by grind only
  rw [polynomial]
  exact Nat.le_add_right _ _

/-- If the chosen cube-root heights are Bn plus sublinear error, the
underlying integer values converge cubically in the integer squeeze sense. -/
theorem promote {a t s : Nat → Nat} {B : Nat} (floor_lo : ∀j,(t j)^3≤a j)
    (floor_hi : ∀j,a j<(t j+1)^3) (target : ∀n,B*n≤t (s n))
    (lag : Sublinear (fun n => t (s n)-B*n)) : CubicRegular (fun n => a (s n)) B := by
  intro q
  let P := 3*q*(B+1)^2
  obtain ⟨N,hN⟩ := eventually_small_succ lag P
  obtain ⟨M,hM⟩ := eventually_small_succ lag 1
  refine ⟨N+M,fun n hn => ?_⟩
  let x := B*n
  let d := t (s n)-x+1
  let u := t (s n)+1
  have low := target n
  have decomposition : u=x+d := by dsimp [x,d,u]; omega
  have scaleUp : P*d≤n := hN n (by omega)
  have dsmall : d≤n := by
    have small := hM n (by omega)
    simpa only [Nat.one_mul] using small
  have usize : u≤(B+1)*n := by rw [decomposition,Nat.add_mul,Nat.one_mul]; dsimp [x]; omega
  have square := Nat.pow_le_pow_left usize 2
  have sq : u^2≤(B+1)^2*n^2 := by simpa only [Nat.mul_pow] using square
  have cube := cube_difference_bound x d
  rw [←decomposition] at cube
  have up : a (s n)≤u^3 := Nat.le_of_lt (floor_hi (s n))
  have surplus : a (s n)-x^3≤3*u^2*d := by omega
  have b := Nat.mul_le_mul_left q surplus
  have c := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 3 sq)
  have d1 := Nat.mul_le_mul_left q c
  have d2 := Nat.mul_le_mul_right (n^2) scaleUp
  have reorder : q*(3*((B+1)^2*n^2)*d)=(P*d)*n^2 := by dsimp only [P]; grind only
  rw [reorder] at d1
  have powid : n*n^2=n^3 := by grind only
  rw [powid] at d2
  exact ⟨Nat.le_trans (Nat.pow_le_pow_left low 3) (floor_lo _),Nat.le_trans b (Nat.le_trans d1 d2)⟩

theorem regular_subsequence {a t : Nat → Nat} {L : Nat} (mon : ∀j,t j≤t (j+1))
    (linear : LowerLinear t) (floor_lo : ∀j,(t j)^3≤a j) (floor_hi : ∀j,a j<(t j+1)^3)
    (lag : Sublinear (fun j => t j-envelope t L j)) :
    ∃s : Nat → Nat,(∀n,s n<s (n+1)) ∧ CubicRegular (fun n => a (s n)) (L+1) := by
  obtain ⟨s,inc,lo,hi⟩ := select mon linear lag
  exact ⟨s,inc,promote floor_lo floor_hi lo hi⟩

end Erdos41.SlowMinorantCubic
#print axioms Erdos41.SlowMinorantCubic.promote
#print axioms Erdos41.SlowMinorantCubic.regular_subsequence
