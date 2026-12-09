import Mathlib

namespace MathFleet.W104.QuadraticComplement

def weight : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => weight n (x/2) + x%2

def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x%2 = 0 then 1 + trailing n (x/2) else 0

theorem weight_complement (n x : Nat) (hx : x < 2^n) :
    weight n x + weight n (2^n-1-x) = n := by
  induction n generalizing x with
  | zero => simp [weight]
  | succ n ih =>
    have hx' : x < 2^n*2 := by simpa [pow_succ] using hx
    have hq : x/2 < 2^n := by omega
    have he : (2^(n+1)-1-x)/2 = 2^n-1-x/2 := by
      rw [pow_succ]
      omega
    have hm : (2^(n+1)-1-x)%2 + x%2 = 1 := by
      rw [pow_succ]
      omega
    have h := ih (x/2) hq
    simp only [weight, he]
    omega

theorem weight_prev (n x : Nat) (hp : 0 < x) (hx : x < 2^n) :
    weight n (x-1)+1 = weight n x+trailing n x := by
  induction n generalizing x with
  | zero =>
    simp at hx
    omega
  | succ n ih =>
    have hq : x/2 < 2^n := by rw [pow_succ] at hx; omega
    by_cases h : x%2 = 0
    · have hpq : 0 < x/2 := by omega
      have hdiv : (x-1)/2 = x/2-1 := by omega
      have hmod : (x-1)%2 = 1 := by omega
      have hh := ih (x/2) hpq hq
      simp only [weight, trailing, h, if_true, hdiv, hmod]
      omega
    · have hdiv : (x-1)/2 = x/2 := by omega
      have hm : (x-1)%2 = 0 := by omega
      have hmod : x%2 = 1 := by omega
      simp only [weight, trailing, h, if_false, hdiv, hm, hmod]
      omega

theorem weight_concat (a b hi lo : Nat) (hl : lo < 2^a) :
    weight (a+b) (2^a*hi+lo) = weight a lo+weight b hi := by
  induction a generalizing lo with
  | zero =>
    have hz : lo = 0 := by simp at hl; omega
    simp [weight, hz]
  | succ a ih =>
    have hq : lo/2 < 2^a := by rw [pow_succ] at hl; omega
    have he : 2^(a+1)*hi = 2*(2^a*hi) := by rw [pow_succ]; ring
    have hdiv : (2^(a+1)*hi+lo)/2 = 2^a*hi+lo/2 := by rw [he]; omega
    have hmod : (2^(a+1)*hi+lo)%2 = lo%2 := by rw [he]; omega
    have hh := ih (lo/2) hq
    rw [Nat.succ_add]
    simp only [weight, hdiv, hmod]
    omega

theorem two_blocks (b z : Nat) (hz : 0 < z) (hb : z < 2^b) :
    weight (b+b) (2^b*(z-1)+(2^b-1-z))+1 = b+trailing b z := by
  have hlo : 2^b-1-z < 2^b := by omega
  rw [weight_concat b b (z-1) (2^b-1-z) hlo]
  have h1 := weight_complement b z hb
  have h2 := weight_prev b z hz hb
  omega

-- Pure arithmetic helper; no statement about differential uniformity.
end MathFleet.W104.QuadraticComplement
