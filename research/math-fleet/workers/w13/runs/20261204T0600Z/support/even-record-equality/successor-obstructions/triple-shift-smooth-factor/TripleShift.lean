import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13TripleShift

def endpoint (P : ℕ) : ℕ := 452*(504*P^2+1)^2+52

theorem split (P : ℤ) :
    452*(504*P^2+1)^2+52-9205 =
      791*(12*P-1)*(12*P+1)*(1008*P^2+11) := by ring

-- Finite congruence obligations for the ordinary core-stripping argument.
theorem no_five_C : ∀ x : Fin 5, (1008*(x : ℕ)^2+11)%5 ≠ 0 := by decide
theorem C_mod_seven : ∀ x : Fin 7, (1008*(x : ℕ)^2+11)%7 = 4 := by decide
theorem no_square_C : ∀ x : Fin 8, (x : ℕ)^2%8 ≠ 3 := by decide
theorem no_cube_C : ∀ x : Fin 7, (x : ℕ)^3%7 ≠ 4 := by decide
theorem minus_core_parity : ∀ a b c : Fin 2,
    (5^(a : ℕ)*7^(b : ℕ)*113^(c : ℕ))%24 = 11 ↔
      (a : ℕ)=1 ∧ (b : ℕ)=1 ∧ (c : ℕ)=0 := by decide
theorem plus_core_parity : ∀ a b c : Fin 2,
    (5^(a : ℕ)*7^(b : ℕ)*113^(c : ℕ))%24 = 13 ↔
      (a : ℕ)=1 ∧ (b : ℕ)=0 ∧ (c : ℕ)=1 := by decide

-- Bridge with coprimality and nontrivial residual divisor counts exposed.
theorem three_group_lower {m D A B C : ℕ} (hm : m=D*A*B*C)
    (hDA : D.Coprime A) (hDAB : (D*A).Coprime B)
    (hDABC : (D*A*B).Coprime C)
    (ha : 2 ≤ A.divisors.card) (hb : 2 ≤ B.divisors.card)
    (hc : 2 ≤ C.divisors.card) :
    8*D.divisors.card ≤ m.divisors.card := by
  rw [hm,hDABC.card_divisors_mul,hDAB.card_divisors_mul,hDA.card_divisors_mul]
  calc
    8*D.divisors.card = ((D.divisors.card*2)*2)*2 := by ring
    _ ≤ ((D.divisors.card*A.divisors.card)*B.divisors.card)*C.divisors.card :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb) hc

theorem core_bound {T u v w : ℕ} (hu : 2≤u) (hv : 2≤v) (hw : 2≤w)
    (h : T*u*v*w ≤ 9207) : T ≤ 1150 := by
  by_contra! hT
  have hbig := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (show 1151≤T by omega) hu) hv) hw
  omega

theorem high_core_all_two {T u v w : ℕ} (hT : 768≤T)
    (hu : 2≤u) (hv : 2≤v) (hw : 2≤w) (h : T*u*v*w≤9207) :
    u=2 ∧ v=2 ∧ w=2 := by
  have bu : u≤2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT
      (show 3≤u by omega)) hv) hw
    omega
  have bv : v≤2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT hu)
      (show 3≤v by omega)) hw
    omega
  have bw : w≤2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hT hu) hv)
      (show 3≤w by omega)
    omega
  omega

theorem medium_core_classifier {T u v w : ℕ} (hT : 461≤T)
    (hu : 2≤u) (hv : 2≤v) (hw : 2≤w) (h : T*u*v*w≤9207)
    (hc3 : w≠3) (hab3 : ¬(u=3 ∧ v=3)) :
    (u=2 ∧ v=2 ∧ w=2) ∨
    (u=3 ∧ v=2 ∧ w=2) ∨ (u=2 ∧ v=3 ∧ w=2) ∨
    (u=4 ∧ v=2 ∧ w=2) ∨ (u=2 ∧ v=4 ∧ w=2) ∨
    (u=2 ∧ v=2 ∧ w=4) := by
  have hprod : u*v*w≤19 := by
    by_contra! hn
    have hh := Nat.mul_le_mul hT (show 20≤u*v*w by omega)
    have h' : T*(u*v*w)≤9207 := by simpa [Nat.mul_assoc] using h
    omega
  have bu : u≤4 := by
    by_contra! hn
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (show 5≤u by omega) hv) hw
    omega
  have bv : v≤4 := by
    by_contra! hn
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hu (show 5≤v by omega)) hw
    omega
  have bw : w≤4 := by
    by_contra! hn
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hu hv) (show 5≤w by omega)
    omega
  interval_cases u <;> interval_cases v <;> interval_cases w <;>
    norm_num at hprod hc3 hab3 ⊢ <;> omega

-- Exact finite certificates; no probable-prime tests or native_decide.
structure Row where
  minus : Bool
  a : ℕ
  b : ℕ
  c : ℕ
  kind : ℕ
  x : ℕ
  y : ℕ
  t : ℕ

def certificates : List Row := [
  ⟨true, 1, 1, 12, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 60, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 132, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 162, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 180, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 210, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 252, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 300, 0, 0, 3, 0⟩,
  ⟨true, 1, 1, 372, 0, 0, 3, 0⟩,
  ⟨true, 1, 5, 14, 0, 1, 1471, 0⟩,
  ⟨true, 1, 5, 56, 0, 1, 13, 0⟩,
  ⟨true, 1, 5, 104, 0, 0, 29, 0⟩,
  ⟨true, 1, 9, 10, 0, 1, 79, 0⟩,
  ⟨true, 1, 9, 28, 0, 1, 13, 0⟩,
  ⟨true, 1, 9, 58, 0, 0, 79, 0⟩,
  ⟨true, 1, 9, 100, 0, 0, 29, 0⟩,
  ⟨true, 1, 13, 24, 0, 0, 3, 0⟩,
  ⟨true, 1, 13, 54, 0, 0, 3, 0⟩,
  ⟨true, 1, 13, 72, 0, 0, 3, 0⟩,
  ⟨true, 1, 21, 40, 0, 0, 257, 0⟩,
  ⟨true, 1, 25, 36, 0, 0, 3, 0⟩,
  ⟨true, 1, 29, 8, 0, 1, 23, 0⟩,
  ⟨true, 1, 33, 4, 0, 0, 79, 0⟩,
  ⟨true, 1, 41, 20, 0, 0, 2833, 0⟩,
  ⟨true, 1, 45, 16, 0, 0, 79, 0⟩,
  ⟨true, 1, 49, 18, 0, 0, 3, 0⟩,
  ⟨true, 1, 53, 14, 0, 0, 4159, 0⟩,
  ⟨true, 1, 61, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 73, 12, 0, 0, 3, 0⟩,
  ⟨true, 1, 77, 8, 0, 0, 739, 0⟩,
  ⟨true, 1, 105, 4, 0, 0, 29, 0⟩,
  ⟨true, 1, 109, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 113, 2, 0, 0, 73, 0⟩,
  ⟨true, 1, 153, 4, 0, 0, 523, 0⟩,
  ⟨true, 1, 161, 2, 0, 0, 73, 0⟩,
  ⟨true, 1, 181, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 229, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 301, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 349, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 421, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 469, 0, 0, 0, 3, 0⟩,
  ⟨true, 1, 541, 0, 0, 0, 3, 0⟩,
  ⟨true, 3, 3, 28, 0, 0, 103, 0⟩,
  ⟨true, 3, 3, 76, 0, 0, 47, 0⟩,
  ⟨true, 3, 7, 0, 0, 0, 647, 0⟩,
  ⟨true, 3, 7, 30, 0, 0, 149, 0⟩,
  ⟨true, 3, 11, 26, 0, 0, 3, 0⟩,
  ⟨true, 3, 19, 12, 0, 0, 223, 0⟩,
  ⟨true, 3, 23, 8, 0, 0, 3, 0⟩,
  ⟨true, 3, 27, 10, 0, 0, 103, 0⟩,
  ⟨true, 3, 31, 6, 0, 0, 47, 0⟩,
  ⟨true, 3, 51, 4, 0, 0, 281, 0⟩,
  ⟨true, 3, 55, 0, 0, 1, 59, 0⟩,
  ⟨true, 3, 127, 0, 0, 1, 23, 0⟩,
  ⟨true, 3, 175, 0, 0, 1, 617, 0⟩,
  ⟨true, 3, 247, 0, 0, 1, 113, 0⟩,
  ⟨true, 5, 1, 0, 0, 1, 13, 0⟩,
  ⟨true, 5, 1, 48, 0, 1, 151, 0⟩,
  ⟨true, 5, 1, 120, 0, 0, 367, 0⟩,
  ⟨true, 5, 5, 2, 0, 0, 97, 0⟩,
  ⟨true, 5, 5, 44, 0, 0, 281, 0⟩,
  ⟨true, 5, 9, 16, 0, 0, 3, 0⟩,
  ⟨true, 5, 13, 12, 0, 1, 83, 0⟩,
  ⟨true, 5, 45, 4, 0, 0, 3, 0⟩,
  ⟨true, 5, 53, 2, 0, 1, 1009, 0⟩,
  ⟨true, 5, 73, 0, 0, 2, 1933, 0⟩,
  ⟨true, 5, 121, 0, 0, 2, 71, 0⟩,
  ⟨true, 7, 3, 16, 0, 1, 83, 0⟩,
  ⟨true, 7, 7, 18, 0, 0, 3, 0⟩,
  ⟨true, 7, 11, 14, 0, 0, 47, 0⟩,
  ⟨true, 7, 19, 0, 0, 0, 3, 0⟩,
  ⟨true, 7, 67, 0, 0, 0, 3, 0⟩,
  ⟨true, 7, 139, 0, 0, 0, 3, 0⟩,
  ⟨true, 9, 1, 36, 0, 2, 43, 0⟩,
  ⟨true, 9, 9, 4, 0, 0, 491, 0⟩,
  ⟨true, 9, 13, 0, 0, 0, 5347, 0⟩,
  ⟨true, 9, 85, 0, 0, 0, 29, 0⟩,
  ⟨true, 11, 3, 4, 0, 0, 3, 0⟩,
  ⟨true, 11, 7, 6, 0, 1, 239, 0⟩,
  ⟨true, 11, 11, 2, 0, 0, 71, 0⟩,
  ⟨true, 11, 31, 0, 0, 2, 8429, 0⟩,
  ⟨true, 11, 79, 0, 0, 0, 29, 0⟩,
  ⟨true, 13, 1, 24, 0, 0, 3, 0⟩,
  ⟨true, 13, 5, 20, 0, 0, 2833, 0⟩,
  ⟨true, 13, 21, 4, 0, 1, 13, 0⟩,
  ⟨true, 13, 25, 0, 0, 0, 3, 0⟩,
  ⟨true, 13, 29, 2, 0, 1, 23, 0⟩,
  ⟨true, 15, 11, 8, 0, 0, 3, 0⟩,
  ⟨true, 15, 15, 4, 0, 0, 103, 0⟩,
  ⟨true, 15, 43, 0, 0, 0, 257, 0⟩,
  ⟨true, 17, 1, 12, 0, 0, 97, 0⟩,
  ⟨true, 17, 5, 8, 0, 1, 23, 0⟩,
  ⟨true, 17, 13, 6, 0, 1, 71, 0⟩,
  ⟨true, 17, 37, 0, 0, 0, 1123, 0⟩,
  ⟨true, 19, 55, 0, 0, 0, 3, 0⟩,
  ⟨true, 21, 1, 0, 0, 1, 23, 0⟩,
  ⟨true, 21, 49, 0, 0, 0, 29, 0⟩,
  ⟨true, 23, 3, 16, 0, 0, 3, 0⟩,
  ⟨true, 25, 13, 0, 0, 0, 3, 0⟩,
  ⟨true, 27, 3, 4, 0, 2, 71, 0⟩,
  ⟨true, 27, 7, 0, 0, 1, 2467, 0⟩,
  ⟨true, 27, 11, 2, 0, 0, 3, 0⟩,
  ⟨true, 29, 25, 0, 0, 0, 29, 0⟩,
  ⟨true, 31, 19, 0, 0, 0, 3, 0⟩,
  ⟨true, 33, 9, 4, 0, 0, 29, 0⟩,
  ⟨true, 41, 1, 12, 0, 1, 23, 0⟩,
  ⟨true, 43, 7, 0, 0, 0, 3, 0⟩,
  ⟨true, 45, 1, 0, 0, 1, 1201, 0⟩,
  ⟨true, 47, 19, 0, 0, 1, 569, 0⟩,
  ⟨true, 49, 13, 0, 0, 0, 3, 0⟩,
  ⟨true, 51, 3, 4, 0, 1, 8237, 0⟩,
  ⟨true, 53, 1, 6, 0, 1, 13, 0⟩,
  ⟨true, 61, 1, 0, 0, 0, 3, 0⟩,
  ⟨true, 65, 13, 0, 0, 0, 79, 0⟩,
  ⟨true, 67, 3, 4, 0, 1, 227, 0⟩,
  ⟨true, 67, 7, 0, 0, 0, 3, 0⟩,
  ⟨true, 69, 1, 6, 0, 0, 73, 0⟩,
  ⟨true, 69, 5, 2, 0, 0, 3, 0⟩,
  ⟨true, 83, 7, 0, 0, 1, 23, 0⟩,
  ⟨true, 85, 1, 0, 0, 0, 3, 0⟩,
  ⟨true, 101, 1, 0, 0, 2, 239, 0⟩,
  ⟨true, 107, 7, 0, 0, 0, 293, 0⟩,
  ⟨true, 123, 7, 0, 1, 3, 69, 4⟩,
  ⟨true, 125, 1, 0, 0, 1, 419, 0⟩,
  ⟨true, 141, 1, 0, 0, 1, 2749, 0⟩,
  ⟨true, 165, 1, 0, 0, 0, 503, 0⟩,
  ⟨true, 181, 1, 0, 0, 0, 3, 0⟩,
  ⟨true, 205, 1, 0, 0, 0, 3, 0⟩,
  ⟨true, 221, 1, 0, 0, 0, 47, 0⟩,
  ⟨true, 245, 1, 0, 0, 0, 709, 0⟩,
  ⟨true, 261, 1, 0, 0, 0, 29, 0⟩,
  ⟨true, 285, 1, 0, 0, 1, 23, 0⟩,
  ⟨true, 301, 1, 0, 0, 0, 3, 0⟩,
  ⟨true, 325, 1, 0, 0, 0, 3, 0⟩,
  ⟨true, 341, 1, 0, 1, 1, 6133, 2⟩,
  ⟨true, 365, 1, 0, 0, 2, 499, 0⟩,
  ⟨true, 381, 1, 0, 0, 1, 83, 0⟩,
  ⟨false, 1, 2, 63, 0, 0, 23, 0⟩,
  ⟨false, 1, 2, 93, 0, 0, 37, 0⟩,
  ⟨false, 1, 2, 111, 0, 0, 47, 0⟩,
  ⟨false, 1, 2, 141, 0, 0, 2903, 0⟩,
  ⟨false, 1, 2, 183, 0, 2, 23, 0⟩,
  ⟨false, 1, 2, 231, 0, 0, 103, 0⟩,
  ⟨false, 1, 6, 35, 0, 0, 3, 0⟩,
  ⟨false, 1, 6, 107, 0, 0, 3, 0⟩,
  ⟨false, 1, 6, 137, 0, 0, 3, 0⟩,
  ⟨false, 1, 10, 31, 0, 0, 23, 0⟩,
  ⟨false, 1, 10, 79, 0, 0, 1069, 0⟩,
  ⟨false, 1, 14, 3, 0, 0, 487, 0⟩,
  ⟨false, 1, 14, 33, 0, 0, 37, 0⟩,
  ⟨false, 1, 18, 29, 0, 0, 3, 0⟩,
  ⟨false, 1, 18, 47, 0, 0, 3, 0⟩,
  ⟨false, 1, 22, 43, 0, 0, 43, 0⟩,
  ⟨false, 1, 26, 15, 0, 0, 2903, 0⟩,
  ⟨false, 1, 30, 11, 0, 0, 3, 0⟩,
  ⟨false, 1, 34, 13, 0, 0, 439, 0⟩,
  ⟨false, 1, 38, 9, 0, 2, 6217, 0⟩,
  ⟨false, 1, 42, 23, 0, 0, 3, 0⟩,
  ⟨false, 1, 58, 7, 0, 0, 41, 0⟩,
  ⟨false, 1, 62, 3, 0, 0, 139, 0⟩,
  ⟨false, 1, 106, 7, 0, 1, 461, 0⟩,
  ⟨false, 1, 134, 3, 0, 1, 131, 0⟩,
  ⟨false, 1, 142, 1, 0, 0, 43, 0⟩,
  ⟨false, 1, 182, 3, 0, 0, 23, 0⟩,
  ⟨false, 1, 190, 1, 0, 0, 43, 0⟩,
  ⟨false, 3, 0, 35, 0, 0, 1889, 0⟩,
  ⟨false, 3, 0, 65, 0, 1, 59, 0⟩,
  ⟨false, 3, 0, 83, 0, 2, 29, 0⟩,
  ⟨false, 3, 0, 113, 0, 2, 23, 0⟩,
  ⟨false, 3, 0, 155, 0, 0, 877, 0⟩,
  ⟨false, 3, 0, 203, 0, 2, 79, 0⟩,
  ⟨false, 3, 0, 275, 0, 2, 23, 0⟩,
  ⟨false, 3, 4, 7, 0, 0, 3, 0⟩,
  ⟨false, 3, 4, 79, 0, 0, 3, 0⟩,
  ⟨false, 3, 8, 3, 0, 1, 5471, 0⟩,
  ⟨false, 3, 8, 51, 0, 1, 193, 0⟩,
  ⟨false, 3, 12, 5, 0, 0, 131, 0⟩,
  ⟨false, 3, 16, 1, 0, 0, 3, 0⟩,
  ⟨false, 3, 16, 19, 0, 0, 3, 0⟩,
  ⟨false, 3, 20, 15, 0, 0, 569, 0⟩,
  ⟨false, 3, 52, 7, 0, 0, 3, 0⟩,
  ⟨false, 3, 60, 5, 0, 1, 71, 0⟩,
  ⟨false, 3, 80, 3, 0, 0, 23, 0⟩,
  ⟨false, 5, 2, 51, 0, 0, 3, 0⟩,
  ⟨false, 5, 2, 81, 0, 0, 3, 0⟩,
  ⟨false, 5, 6, 23, 0, 0, 23, 0⟩,
  ⟨false, 5, 10, 19, 0, 0, 107, 0⟩,
  ⟨false, 5, 14, 21, 0, 0, 3, 0⟩,
  ⟨false, 5, 18, 17, 0, 1, 349, 0⟩,
  ⟨false, 5, 26, 3, 0, 0, 3, 0⟩,
  ⟨false, 5, 34, 1, 0, 0, 73, 0⟩,
  ⟨false, 5, 74, 3, 0, 0, 3, 0⟩,
  ⟨false, 5, 82, 1, 0, 0, 73, 0⟩,
  ⟨false, 7, 0, 23, 0, 0, 3, 0⟩,
  ⟨false, 7, 0, 53, 0, 0, 3, 0⟩,
  ⟨false, 7, 0, 71, 0, 0, 3, 0⟩,
  ⟨false, 7, 0, 101, 0, 0, 3, 0⟩,
  ⟨false, 7, 16, 7, 0, 0, 43, 0⟩,
  ⟨false, 7, 20, 3, 0, 0, 47, 0⟩,
  ⟨false, 9, 2, 39, 1, 1, 47, 2⟩,
  ⟨false, 9, 6, 11, 1, 1, 499, 2⟩,
  ⟨false, 9, 10, 7, 0, 0, 3, 0⟩,
  ⟨false, 9, 14, 9, 0, 0, 9463, 0⟩,
  ⟨false, 9, 18, 5, 0, 0, 41, 0⟩,
  ⟨false, 9, 38, 3, 0, 0, 23, 0⟩,
  ⟨false, 11, 0, 11, 0, 0, 23, 0⟩,
  ⟨false, 11, 0, 41, 0, 1, 59, 0⟩,
  ⟨false, 11, 0, 59, 0, 0, 2557, 0⟩,
  ⟨false, 11, 0, 89, 0, 2, 2153, 0⟩,
  ⟨false, 11, 32, 3, 0, 0, 3, 0⟩,
  ⟨false, 11, 40, 1, 0, 0, 251, 0⟩,
  ⟨false, 13, 2, 27, 0, 0, 41, 0⟩,
  ⟨false, 15, 0, 29, 0, 0, 43, 0⟩,
  ⟨false, 15, 0, 47, 0, 0, 251, 0⟩,
  ⟨false, 17, 2, 15, 0, 0, 3, 0⟩,
  ⟨false, 19, 0, 17, 0, 0, 3, 0⟩,
  ⟨false, 19, 0, 35, 0, 0, 3, 0⟩,
  ⟨false, 19, 8, 3, 1, 1, 541, 2⟩,
  ⟨false, 19, 16, 1, 0, 0, 439, 0⟩,
  ⟨false, 21, 2, 3, 0, 0, 761, 0⟩,
  ⟨false, 23, 0, 5, 0, 0, 23, 0⟩,
  ⟨false, 23, 0, 23, 0, 0, 47, 0⟩,
  ⟨false, 25, 14, 3, 0, 0, 23, 0⟩,
  ⟨false, 25, 22, 1, 1, 1, 47, 2⟩,
  ⟨false, 27, 0, 11, 0, 0, 167, 0⟩,
  ⟨false, 27, 4, 7, 0, 0, 3, 0⟩,
  ⟨false, 29, 2, 9, 0, 0, 3, 0⟩,
  ⟨false, 31, 0, 29, 0, 0, 3, 0⟩,
  ⟨false, 35, 0, 17, 0, 1, 59, 0⟩,
  ⟨false, 37, 2, 3, 0, 1, 79, 0⟩,
  ⟨false, 39, 0, 5, 0, 1, 61, 0⟩,
  ⟨false, 39, 4, 1, 0, 0, 3, 0⟩,
  ⟨false, 43, 8, 3, 0, 0, 8623, 0⟩,
  ⟨false, 45, 2, 9, 0, 0, 41, 0⟩,
  ⟨false, 51, 0, 11, 0, 2, 191, 0⟩,
  ⟨false, 55, 4, 1, 0, 0, 569, 0⟩,
  ⟨false, 61, 2, 3, 0, 0, 103, 0⟩,
  ⟨false, 61, 10, 1, 0, 0, 23, 0⟩,
  ⟨false, 67, 0, 11, 0, 0, 3, 0⟩,
  ⟨false, 77, 2, 3, 0, 0, 3, 0⟩,
  ⟨false, 101, 2, 3, 0, 0, 3, 0⟩,
  ⟨false, 103, 0, 5, 0, 0, 3, 0⟩,
  ⟨false, 119, 0, 5, 0, 1, 263, 0⟩,
  ⟨false, 119, 4, 1, 0, 0, 167, 0⟩
]

def param (minus : Bool) (a b c : ℕ) : ℕ :=
  let M := 5^a*7^b*113^c
  if minus then (M+1)/12 else (M-1)/12

def chainValue (P i : ℕ) : ℕ :=
  if i=0 then P else if i=1 then (504*P^2+1)/13 else 252*P^2+1

def relevant (minus : Bool) (a b c : ℕ) : Bool :=
  let P := param minus a b c
  let N := endpoint P
  decide (a%2=1 ∧
    (if minus then b%2=1 ∧ c%2=0 else b%2=0 ∧ c%2=1) ∧
    113<P ∧ N%360360=0 ∧ (N%17=13 ∨ N%17=15))

def validRow (r : Row) : Bool :=
  let P := param r.minus r.a r.b r.c
  let N := endpoint P
  if r.kind=0 then
    let z := chainValue P r.x
    decide (r.x≤2 ∧ 2≤r.y ∧ r.y<z ∧ z%r.y=0)
  else
    decide (r.kind=1 ∧ 0<r.x ∧ r.x<N ∧
      r.y*r.y<N-r.x ∧ (N-r.x)%r.y=0 ∧
      r.t=r.y.divisors.card ∧ r.x+2<2*r.t)

def covered (minus : Bool) (a b c : ℕ) : Bool :=
  if relevant minus a b c then
    certificates.any (fun r =>
      r.minus==minus && r.a==a && r.b==b && r.c==c && validRow r)
  else true

def checkAll (minus : Bool) : Bool :=
  (List.range 574).all fun a0 =>
    let a := a0+1
    (List.range (2301/(2*(a+1))-1)).all fun b =>
      (List.range (2301/((a+1)*(b+2))-1)).all fun c =>
        covered minus a b c

-- Kernel check requested; if the whole reduction is too large, split by a0
-- and replace with a proof assembling the finite per-a0 certificates.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite_certificate_check : checkAll true = true ∧ checkAll false = true := by
  decide

-- At the only additional unselected prime <=21, one parameter residue works.
theorem local_nineteen :
    let P : ℕ := 1
    (P%19≠0) ∧ ((504*P^2+1)%19≠0) ∧ ((252*P^2+1)%19≠0) ∧
    ((336*P^2+1)%19≠0) ∧ ((1008*P^2+1)%19≠0) ∧
    ((12*P-1)%19≠0) ∧ ((12*P+1)%19≠0) ∧ ((1008*P^2+11)%19≠0) ∧
    ((endpoint P-1)%19≠0) ∧ ((endpoint P-3)%19≠0) := by decide

#print axioms local_nineteen
#print axioms split
#print axioms three_group_lower
#print axioms core_bound
#print axioms high_core_all_two
#print axioms medium_core_classifier
#print axioms finite_certificate_check
end W13TripleShift
