import RankFiveDirectModel

noncomputable section
open Polynomial
open scoped Polynomial
namespace WastlundRankFiveLattice
open WastlundRankFiveDirect WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic

theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (c : Dim → R) : f (horner x c) = horner (f x) (fun i => f (c i)) := by
  simp only [horner, map_add, map_mul]

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y u : R) :
    f (value (fun a : ℤ => (a:R)) x y u) = value (fun a : ℤ => (a:S)) (f x) (f y) (f u) := by
  simp only [value, map_horner, map_intCast]

theorem map_difference {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y t : R) : f (difference x y t) = difference (f x) (f y) (f t) := by
  unfold difference forwardNumerator horizon
  simp only [map_value, WastlundRankFiveCircuit.map_node_n55, map_add, map_sub, map_mul, map_ofNat, map_natCast, map_zero, map_one]

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

theorem zero_by_grid (d : ℕ) (p : ℂ[X]) (hd : p.natDegree ≤ d)
    (h : ∀ i : Fin (d+1), p.eval ((i.val : ℕ) : ℂ) = 0) (v : ℂ) : p.eval v = 0 := by
  have hf : Function.Injective (fun i : Fin (d+1) => ((i.val : ℕ) : ℂ)) := by
    intro i j hij
    change (i.val : ℂ) = (j.val : ℂ) at hij
    apply Fin.ext
    exact_mod_cast hij
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf h
    (by simpa using Nat.lt_succ_of_le hd)
  rw [hp, Polynomial.eval_zero]


/-- Coordinatewise interpolation transfers an integer 16 × 21 × 16 grid to
the complex zero polynomial, under the three separate univariate grades. -/
theorem interpolate
    (grid_zero : ∀ (i : Fin 16) (j : Fin 21) (k : Fin 16),
      difference (i.val : ℤ) (j.val : ℤ) (k.val : ℤ) = 0)
    (degree_m : ∀ n z : ℂ, (difference X (C n) (C z)).natDegree ≤ 15)
    (degree_n : ∀ m z : ℂ, (difference (C m) X (C z)).natDegree ≤ 20)
    (degree_z : ∀ m n : ℂ, (difference (C m) (C n) X).natDegree ≤ 15)
    (m n z : ℂ) : difference m n z = 0 := by
  have base (i : Fin 16) (j : Fin 21) (k : Fin 16) :
      difference (i.val : ℂ) (j.val : ℂ) (k.val : ℂ) = 0 := by
    have e := congrArg (Int.castRingHom ℂ) (grid_zero i j k)
    rw [map_difference] at e
    simpa using e
  have row (t : ℂ) (j : Fin 21) (k : Fin 16) :
      difference t (j.val : ℂ) (k.val : ℂ) = 0 := by
    let p : ℂ[X] := difference X (C (j.val : ℂ)) (C (k.val : ℂ))
    have e (v : ℂ) : p.eval v = difference v (j.val : ℂ) (k.val : ℂ) := by
      change (evalRingHom v) (difference X _ _) = _
      rw [map_difference]
      simp
    rw [← e]
    apply zero_by_grid 15 p (degree_m (j.val : ℂ) (k.val : ℂ))
    intro i
    rw [e]
    exact base i j k
  have sheet (t s : ℂ) (k : Fin 16) : difference t s (k.val : ℂ) = 0 := by
    let p : ℂ[X] := difference (C t) X (C (k.val : ℂ))
    have e (v : ℂ) : p.eval v = difference t v (k.val : ℂ) := by
      change (evalRingHom v) (difference _ X _) = _
      rw [map_difference]
      simp
    rw [← e]
    apply zero_by_grid 20 p (degree_n t (k.val : ℂ))
    intro j
    rw [e]
    exact row t j k
  let p : ℂ[X] := difference (C m) (C n) X
  have e (v : ℂ) : p.eval v = difference m n v := by
    change (evalRingHom v) (difference _ _ X) = _
    rw [map_difference]
    simp
  rw [← e]
  apply zero_by_grid 15 p (degree_z m n)
  intro k
  rw [e]
  exact sheet m n k

end WastlundRankFiveLattice
