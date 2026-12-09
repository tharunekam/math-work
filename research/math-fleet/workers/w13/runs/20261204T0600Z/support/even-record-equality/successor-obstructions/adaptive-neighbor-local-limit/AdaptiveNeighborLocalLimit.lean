import Mathlib

namespace W13AdaptiveNeighborLocalLimit

/-- Algebraic identity underlying every parameter-neighbor shift. -/
def N (p : ℤ) : ℤ := 452 * (504 * p^2 + 1)^2 + 52

theorem neighbor_identity (p h : ℤ) :
    N p - N h = 455616 * (p-h) * (p+h) * (252*(p^2+h^2)+1) := by
  unfold N
  ring

def F (d h : ℤ) : ℤ := (d^2*h^2-1)*(252+d^2*(252*h^2+1))

theorem homogenized_neighbor (d h : ℤ) :
    F d h = -((1-d*h)*(1+d*h)*(252+d^2*(252*h^2+1))) := by
  unfold F
  ring

theorem default_content_size (h : ℤ) (hh : 1 ≤ h) :
    F 2 h ≤ (72*h^2)^2 := by
  have hs : 1 ≤ h^2 := by nlinarith [sq_nonneg (h-1)]
  have h4 : h^2 ≤ h^4 := by nlinarith [sq_nonneg (h^2-1)]
  unfold F
  nlinarith

/-- The logarithmic upper bound on exceptional prime-power content. -/
def f (l k : ℕ) : ℕ := (4*k+21)/l+1

def A (k : ℕ) : ℕ :=
  f 1 k * f 3 k * f 3 k * f 4 k * f 4 k * f 6 k * f 6 k * f 10 k * f 22 k

theorem scaled_mul {a b c d x y u v : ℕ}
    (hx : a*x ≤ b*y) (hu : c*u ≤ d*v) : (a*c)*(x*u) ≤ (b*d)*(y*v) := by
  calc
    (a*c)*(x*u) = (a*x)*(c*u) := by ring
    _ ≤ (b*y)*(d*v) := Nat.mul_le_mul hx hu
    _ = (b*d)*(y*v) := by ring

theorem A_step (k : ℕ) (hk : 14 ≤ k) : A (k+1) ≤ 3 * A k := by
  have h1 : 78 * f 1 (k+1) ≤ 82 * f 1 k := by unfold f; omega
  have h3 : 26 * f 3 (k+1) ≤ 28 * f 3 k := by unfold f; omega
  have h4 : 20 * f 4 (k+1) ≤ 21 * f 4 k := by unfold f; omega
  have h6 : 13 * f 6 (k+1) ≤ 14 * f 6 k := by unfold f; omega
  have h10 : 8 * f 10 (k+1) ≤ 9 * f 10 k := by unfold f; omega
  have h22 : 4 * f 22 (k+1) ≤ 5 * f 22 k := by unfold f; omega
  have h := scaled_mul (scaled_mul (scaled_mul (scaled_mul (scaled_mul
    (scaled_mul (scaled_mul (scaled_mul h1 h3) h3) h4) h4) h6) h6) h10) h22
  change 114061209600 * A (k+1) ≤ 250055890560 * A k at h
  omega

theorem A_base : 96768 * A 14 ≤ 452 * 504^2 * 4^14 := by
  norm_num [A, f]

theorem A_tail (k : ℕ) (hk : 14 ≤ k) :
    96768 * A k ≤ 452 * 504^2 * 4^k := by
  have h : ∀ t : ℕ, 96768 * A (14+t) ≤ 452 * 504^2 * 4^(14+t) := by
    intro t
    induction t with
    | zero => simpa using A_base
    | succ t ih =>
      have hs := A_step (14+t) (by omega)
      simp only [Nat.add_succ, pow_succ]
      omega
  have ht := h (k-14)
  rwa [show 14+(k-14)=k by omega] at ht

/-- Arithmetic bridge from the dyadic block estimate to the budget. -/
theorem tail_budget (h k b : ℕ) (hk : 14 ≤ k) (hh : 2^k ≤ h)
    (hb : b ≤ A k) :
    96768 * h^2 * b ≤ 452 * (504*h^2+1)^2+54 := by
  have hs : 4^k ≤ h^2 := by
    calc
      4^k = (2^2)^k := by norm_num
      _ = (2^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
      _ ≤ h^2 := by simpa only [pow_two] using Nat.mul_le_mul hh hh
  have ht := A_tail k hk
  have hm : 96768*b ≤ 452*504^2*h^2 := by
    calc
      96768*b ≤ 96768*A k := Nat.mul_le_mul_left _ hb
      _ ≤ 452*504^2*4^k := ht
      _ ≤ 452*504^2*h^2 := Nat.mul_le_mul_left _ hs
  calc
    96768*h^2*b = (96768*b)*h^2 := by ring
    _ ≤ (452*504^2*h^2)*h^2 := Nat.mul_le_mul_right _ hm
    _ ≤ 452*(504*h^2+1)^2+54 := by nlinarith

/-- Executable finite valuation count, capped at 128. The exact valuation
    bridge to the usual multiplicity and the CRT construction remain separate. -/
def vAux (q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if n % q = 0 then 1 + vAux q (n/q) t else 0

def Fn (d h : ℕ) : ℕ := (d^2*h^2-1)*(252+d^2*(252*h^2+1))

def E : List (ℕ × ℕ) :=
  [(2,3),(11,4),(13,4),(17,4),(19,4),(79,3),(127,3),(1619,3),(7290359,3)]

def exceptional (h : ℕ) : ℕ :=
  (E.map fun (q,d) => vAux q (Fn d h) 128 + 1).prod

def finiteCheck (h : ℕ) : Bool :=
  decide (96768*h^2*exceptional h ≤ 452*(504*h^2+1)^2+54)

-- The complete finite replay is recorded independently. These small kernel
-- obligations are intended as regression tests once pinned CI is available.
example : finiteCheck 1 = true := by decide
example : finiteCheck 3 = true := by decide
example : finiteCheck 16383 = true := by decide

#print axioms neighbor_identity
#print axioms default_content_size
#print axioms A_step
#print axioms A_tail
#print axioms tail_budget

end W13AdaptiveNeighborLocalLimit
