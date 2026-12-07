import W51AdjacentLeading
import Mathlib.Tactic

namespace W51.AdjacentError
open W51.JointDrivers (Extra)

/-- A positive increment in the base of a power, bounded by the largest
summand of the telescoping difference times the number of summands. -/
private theorem increment (x k : Nat) :
    (x+1)^(k+1) ≤ x^(k+1)+(k+1)*(x+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := Nat.mul_le_mul_left x ih
    have b := Nat.mul_le_mul_left ((k+1)*(x+1)^k) (Nat.le_succ x)
    calc
      (x+1)^(k+1+1) = x*(x+1)^(k+1)+(x+1)^(k+1) := by rw [pow_succ (x+1) (k+1)]; ring
      _ ≤ x*(x^(k+1)+(k+1)*(x+1)^k)+(x+1)^(k+1) := Nat.add_le_add_right a _
      _ = x^(k+1+1)+(k+1)*(x+1)^k*x+(x+1)^(k+1) := by rw [pow_succ x (k+1)]; ring
      _ ≤ x^(k+1+1)+(k+1)*(x+1)^k*(x+1)+(x+1)^(k+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left b _) _
      _ = x^(k+1+1)+(k+1+1)*(x+1)^(k+1) := by rw [pow_succ (x+1) k]; ring

private theorem lower_power (x k : Nat) (hx : 0<x) :
    x^(k+1) ≤ (x-1)^(k+1)+(k+1)*x^k := by
  simpa only [show x-1+1=x by omega] using increment (x-1) k

private theorem upper_power (x k : Nat) (hx : 0<x) :
    (x+1)^(k+1) ≤ x^(k+1)+(k+1)*2^k*x^k := by
  have cap : (x+1)^k≤(2*x)^k := Nat.pow_le_pow_left (by omega) k
  calc
    (x+1)^(k+1) ≤ x^(k+1)+(k+1)*(x+1)^k := increment x k
    _ ≤ x^(k+1)+(k+1)*(2*x)^k := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
    _ = _ := by rw [mul_pow]; ring

/-- Both signs have explicit errors one full degree below the term
p · (2^m)^(p−2). Every quantity here is a finite natural cardinality. -/
theorem explicit_error (m p : Nat) (hm : 2≤m) (hp : 3≤p) :
    let x := 2^m
    let e := Nat.card (Extra m p)
    p*x^(p-2)≤e+(p*(p-1)+p*(p-2))*x^(p-3) ∧
      e≤p*x^(p-2)+p*(p-2)*2^(p-3)*x^(p-3) := by
  let x : Nat := 2^m
  let e := Nat.card (Extra m p)
  have positive : 0<x := Nat.two_pow_pos _
  obtain ⟨lo,hi⟩ := W51.AdjacentLeading.sandwich m p hm hp
  change p*(x-1)^(p-2)≤e+p*(p-1)*x^(p-3) at lo
  change e≤p*(x+1)^(p-2) at hi
  have span : p-3+1=p-2 := by omega
  have lower := lower_power x (p-3) positive
  have upper := upper_power x (p-3) positive
  rw [span] at lower upper
  constructor
  · calc
      p*x^(p-2) ≤ p*((x-1)^(p-2)+(p-2)*x^(p-3)) := Nat.mul_le_mul_left p lower
      _ = p*(x-1)^(p-2)+p*(p-2)*x^(p-3) := by ring
      _ ≤ (e+p*(p-1)*x^(p-3))+p*(p-2)*x^(p-3) := Nat.add_le_add_right lo _
      _ = _ := by ring
  · calc
      e ≤ p*(x+1)^(p-2) := hi
      _ ≤ p*(x^(p-2)+(p-2)*2^(p-3)*x^(p-3)) := Nat.mul_le_mul_left p upper
      _ = _ := by ring

private theorem small_power (x k : Nat) (small : 2*k≤x) : (x+1)^k≤2*x^k := by
  cases k with
  | zero => simp
  | succ k =>
    have rough := increment x k
    have coeff : 2*(k+1)≤x+1 := by omega
    have absorb := Nat.mul_le_mul_right ((x+1)^k) coeff
    have twice : 2*((k+1)*(x+1)^k)≤(x+1)^(k+1) := by
      calc
        _ = (2*(k+1))*(x+1)^k := by ring
        _ ≤ (x+1)*(x+1)^k := absorb
        _ = _ := by rw [pow_succ]; ring
    omega

/-- Uniform even for a growing period: the relative error in the extra
population's leading term is at most 2p/x whenever x=2^m is at least 2p. -/
theorem uniform_extra (m p : Nat) (hm : 2≤m) (hp : 3≤p) (scale : 2*p≤2^m) :
    let x := 2^m
    let e := Nat.card (Extra m p)
    p*x^(p-2)≤e+2*p^2*x^(p-3) ∧ e≤p*x^(p-2)+2*p^2*x^(p-3) := by
  let x : Nat := 2^m
  let e := Nat.card (Extra m p)
  have clock : 2*p≤x := scale
  have hi := (W51.AdjacentLeading.sandwich m p hm hp).2
  change e≤p*(x+1)^(p-2) at hi
  have lo := (explicit_error m p hm hp).1
  change p*x^(p-2)≤e+(p*(p-1)+p*(p-2))*x^(p-3) at lo
  have bound := small_power x (p-3) (by omega)
  have fit := increment x (p-3)
  rw [show p-3+1=p-2 by omega] at fit
  have each1 := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have each2 := Nat.mul_le_mul_left p (Nat.sub_le p 2)
  have coarse : p*(p-1)+p*(p-2)≤2*p^2 := by
    rw [pow_two]
    omega
  constructor
  · exact Nat.le_trans lo (Nat.add_le_add_left (Nat.mul_le_mul_right _ coarse) _)
  · calc
      e ≤ p*(x+1)^(p-2) := hi
      _ ≤ p*(x^(p-2)+(p-2)*(x+1)^(p-3)) := Nat.mul_le_mul_left _ fit
      _ ≤ p*(x^(p-2)+(p-2)*(2*x^(p-3))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)
      _ = p*x^(p-2)+(p*(p-2))*(2*x^(p-3)) := by ring
      _ ≤ p*x^(p-2)+(p*p)*(2*x^(p-3)) := Nat.add_le_add_left (Nat.mul_le_mul_right _ each2) _
      _ = _ := by ring

/-- After division by x^p this gives the uniform joint occupancy formula
(1−1/x)^p − p/x² with absolute error at most 2p²/x³. -/
theorem uniform_full (m p : Nat) (hm : 2≤m) (hp : 3≤p) (scale : 2*p≤2^m) :
    let x := 2^m
    let g := Nat.card (W51.JointDrivers.FullRows m p)
    g+p*x^(p-2)≤(x-1)^p+2*p^2*x^(p-3) ∧ (x-1)^p≤g+p*x^(p-2)+2*p^2*x^(p-3) := by
  obtain ⟨lower,upper⟩ := uniform_extra m p hm hp scale
  have part := W51.JointDrivers.partition m p (by omega)
  dsimp only at lower upper ⊢
  omega

#print axioms uniform_extra
#print axioms uniform_full
#print axioms explicit_error
end W51.AdjacentError
