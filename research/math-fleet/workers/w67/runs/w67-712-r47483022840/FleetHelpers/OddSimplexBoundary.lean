import Mathlib

namespace FleetHelpers.OddSimplexBoundary

/-- At one more vertex than a simplex, the clique-face degrees are graph degrees.
    Handshaking then gives a positive total deficit in odd uniformity. -/
theorem positive_deficit (r e D : ℕ) (odd : Odd r)
    (count : 2*e + D = r*(r+2)) : 1 ≤ D := by
  rcases odd with ⟨s, hs⟩
  have same : r=2*s+1 := by omega
  rw [same] at count
  have p : (2*s+1)*(2*s+1+2) = 2*(2*s*s+4*s+1)+1 := by ring
  rw [p] at count
  omega

theorem square_sum_le {ι : Type*} (I : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ I, a i ^ 2 ≤ (∑ i ∈ I, a i) ^ 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    nlinarith [Nat.zero_le (a i * ∑ j ∈ I, a j)]

theorem local_loss {ι : Type*} (I : Finset ι) (d : ι → ℕ) (r D e : ℕ)
    (odd : Odd r) (bound : ∀ i ∈ I, d i ≤ r) (total : ∑ i ∈ I, d i = D)
    (degree : 2*e+D=r*(r+2)) :
    2*e ≤ r*(r+1) + ∑ i ∈ I, d i * (r-d i) := by
  classical
  have one := positive_deficit r e D odd degree
  let Q := ∑ i ∈ I, d i ^ 2
  let C := ∑ i ∈ I, d i * (r-d i)
  have account : C + Q = D*r := by
    dsimp [C,Q]
    rw [← Finset.sum_add_distrib, ← total, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : r-d i+d i=r := Nat.sub_add_cancel (bound i hi)
    calc
      d i*(r-d i)+d i^2 = d i*(r-d i+d i) := by ring
      _ = d i*r := by rw [eq]
  have sq : Q ≤ D^2 := by simpa [Q,total] using square_sum_le I d
  change 2*e ≤ r*(r+1)+C
  by_cases high : r ≤ D
  · nlinarith [Nat.zero_le C]
  · have dsub : D-1+1=D := by omega
    have rsub : r-D+(D-1)+1=r := by omega
    have poly (x y : ℕ) : (x+1)^2 + (y+x+1) ≤ (x+1)*(y+x+1)+(x+1) := by
      nlinarith [Nat.zero_le (x*y)]
    have prod : D^2+r ≤ D*r+D := by
      simpa only [dsub,rsub] using poly (D-1) (r-D)
    nlinarith

theorem density_polynomial (r p : ℝ) (boundary variance : ℝ) (rank : 0 < r)
    (var : 0 ≤ variance) (size : 0 < r+1) (den : 0 < r+2)
    (moment : r*(r+1)*p^2+r*(r+1)*variance+boundary=(r-1)*(r+1)*p)
    (oddBound : (r+2)*boundary ≥ (r+1)*((r+2)*p-r)) :
    (r+2)*r*p^2 ≤ (r+2)*(r-2)*p+r := by
  have positivity : 0 ≤ (r+2)*r*(r+1)*variance := by positivity
  have equality := congrArg (fun y : ℝ => (r+2)*y) moment
  have product : (r+1)*((r+2)*r*p^2-(r+2)*(r-2)*p-r) ≤ 0 := by
    dsimp at equality
    nlinarith [positivity]
  by_contra! neg
  have positive : 0 < (r+2)*r*p^2-(r+2)*(r-2)*p-r := by linarith
  exact (not_lt_of_ge product) (mul_pos size positive)

end FleetHelpers.OddSimplexBoundary
