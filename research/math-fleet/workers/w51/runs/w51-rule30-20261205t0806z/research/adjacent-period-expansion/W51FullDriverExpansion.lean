import W51AdjacentError
import Mathlib.Data.Nat.Choose.Basic

namespace W51.FullDriverExpansion
open W51.JointDrivers (FullRows Extra)

private def tail (y : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => y*tail y k+(k+3).choose 2*(y+1)^(k+1)

/-- The first three binomial terms with a nonnegative, sign-controlled
integer remainder. Writing x=y+1 avoids any truncated subtraction. -/
private theorem expansion (y k : Nat) :
    y^(k+3)+(k+3)*(y+1)^(k+2)+tail y k =
      (y+1)^(k+3)+(k+3).choose 2*(y+1)^(k+1) := by
  induction k with
  | zero => norm_num [tail] <;> ring
  | succ k ih =>
    have coeff : (k+4).choose 2 = (k+3)+(k+3).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k+3) 1
    change y^(k+4)+(k+4)*(y+1)^(k+3)+tail y (k+1)=
      (y+1)^(k+4)+(k+4).choose 2*(y+1)^(k+2)
    calc
      _ = y*(y^(k+3)+(k+3)*(y+1)^(k+2)+tail y k)
              +(y+1)^(k+3)+(k+3)*(y+1)^(k+2)+(k+3).choose 2*(y+1)^(k+1) := by
        rw [tail]
        simp only [pow_succ]
        ring
      _ = y*((y+1)^(k+3)+(k+3).choose 2*(y+1)^(k+1))
              +(y+1)^(k+3)+(k+3)*(y+1)^(k+2)+(k+3).choose 2*(y+1)^(k+1) := by rw [ih]
      _ = _ := by rw [coeff]; simp only [pow_succ]; ring

private theorem tail_bound (y k : Nat) : tail y k≤(k+3).choose 3*(y+1)^k := by
  induction k with
  | zero => norm_num [tail]
  | succ k ih =>
    have coeff : (k+4).choose 3=(k+3).choose 2+(k+3).choose 3 := Nat.choose_succ_succ (k+3) 2
    change tail y (k+1)≤(k+4).choose 3*(y+1)^(k+1)
    rw [tail,coeff]
    calc
      _ ≤ y*((k+3).choose 3*(y+1)^k)+(k+3).choose 2*(y+1)^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ (y+1)*((k+3).choose 3*(y+1)^k)+(k+3).choose 2*(y+1)^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
      _ = _ := by rw [pow_succ]; ring

/-- An explicit two-sided natural-number error for the full joint count.
After transposition, the coefficients of x^p, x^(p−1) and x^(p−2)
are respectively 1, −p and choose(p,2)−p. -/
theorem three_coefficients (m p : Nat) (hm : 2≤m) (hp : 3≤p) :
    let x := 2^m
    let g := Nat.card (FullRows m p)
    let predicted := x^p+p.choose 2*x^(p-2)
    let measured := g+p*x^(p-1)+p*x^(p-2)
    measured≤predicted+(p*(p-1)+p*(p-2))*x^(p-3) ∧
    predicted≤measured+(p*(p-2)*2^(p-3)+p.choose 3)*x^(p-3) := by
  let x : Nat := 2^m
  let g := Nat.card (FullRows m p)
  let e := Nat.card (Extra m p)
  have pos : 0<x := Nat.two_pow_pos _
  have step : x-1+1=x := by omega
  have degree3 : p-3+3=p := by omega
  have degree2 : p-3+2=p-1 := by omega
  have degree1 : p-3+1=p-2 := by omega
  have poly := expansion (x-1) (p-3)
  have err := tail_bound (x-1) (p-3)
  rw [step,degree3,degree2,degree1] at poly
  rw [step,degree3] at err
  have part : g+e=(x-1)^p := W51.JointDrivers.partition m p (by omega)
  have combined : g+e+p*x^(p-1)+tail (x-1) (p-3)=x^p+p.choose 2*x^(p-2) := by
    rwa [part]
  obtain ⟨lo,hi⟩ := W51.AdjacentError.explicit_error m p hm hp
  change p*x^(p-2)≤e+(p*(p-1)+p*(p-2))*x^(p-3) at lo
  change e≤p*x^(p-2)+p*(p-2)*2^(p-3)*x^(p-3) at hi
  change g+p*x^(p-1)+p*x^(p-2)≤(x^p+p.choose 2*x^(p-2))+(p*(p-1)+p*(p-2))*x^(p-3) ∧
    x^p+p.choose 2*x^(p-2)≤(g+p*x^(p-1)+p*x^(p-2))+(p*(p-2)*2^(p-3)+p.choose 3)*x^(p-3)
  rw [Nat.add_mul (p*(p-2)*2^(p-3)) (p.choose 3)]
  omega

#print axioms three_coefficients
end W51.FullDriverExpansion
