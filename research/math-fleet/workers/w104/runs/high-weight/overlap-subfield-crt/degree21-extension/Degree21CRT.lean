import Mathlib

namespace MathFleet.W104.Degree21CRT

/-- General nonnegative weighted fibre-cap bound. -/
theorem weighted_bound (rows : List (ℕ × ℕ)) (K : ℕ) :
    (∀ p ∈ rows, p.2 ≤ K) →
    (rows.map (fun p => p.1 * p.2)).sum ≤ K * (rows.map Prod.fst).sum := by
  induction rows with
  | nil => simp
  | cons a t ih =>
    intro h
    have ha : a.2 ≤ K := h a (by simp)
    have ht := ih (fun p hp => h p (by simp [hp]))
    have hh : a.1 * a.2 ≤ K * a.1 := by
      calc
        a.1 * a.2 ≤ a.1 * K := Nat.mul_le_mul_left _ ha
        _ = K * a.1 := Nat.mul_comm _ _
    simpa [Nat.mul_add] using Nat.add_le_add hh ht

def rotate (n : ℕ) (reps : List ℕ) : List ℕ :=
  reps.flatMap (fun d => (List.range n).map (fun k => d * 2^k % (2^n-1)))

def A14 : List ℕ := rotate 14
  [5,13,17,65,205,241,319,979,1339,2773,2893,3277,8191]

def A21 : List ℕ := rotate 21
  [3,5,13,17,33,241,257,993,1025,1027,1055,2047,3071,8447,21867,63551,
    161339,169615,204007,225977,233131,300471,339373,370093,419431,699051,1048575]

def fibre (xs : List ℕ) (m r : ℕ) : ℕ :=
  (xs.filter (fun x => x % m == r)).length

def profiles21 : List ℕ :=
  (List.range 889).map (fibre A21 889)

def pairs14_21 (s : ℕ) : ℕ :=
  ((List.range 127).map (fun r =>
    fibre (A14.filter (fun x => x % 3 == s)) 127 r *
    fibre A21 127 r)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem A21_size : A21.length = 567 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem A14_sign_sizes :
    fibre A14 3 1 = 91 ∧ fibre A14 3 2 = 91 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem pair_counts :
    pairs14_21 1 = 693 ∧ pairs14_21 2 = 693 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem projection_profile :
    (profiles21.filter (fun x => x == 0)).length = 658 ∧
    (profiles21.filter (fun x => x == 1)).length = 21 ∧
    (profiles21.filter (fun x => x == 2)).length = 84 ∧
    (profiles21.filter (fun x => x == 3)).length = 126 := by decide +kernel

theorem overlap_arithmetic :
    Nat.gcd (2^14-1) (2^21-1) = 127 ∧
    Nat.gcd (2^6-1) (2^21-1) = 7 ∧
    Nat.gcd (2^6-1) (2^14-1) = 3 := by decide +kernel

theorem gain_arithmetic :
    693 * 10192 = 11 * (91 * 3 * 2352) := by decide +kernel

#print axioms weighted_bound
#print axioms A21_size
#print axioms A14_sign_sizes
#print axioms pair_counts
#print axioms projection_profile
#print axioms overlap_arithmetic
#print axioms gain_arithmetic

end MathFleet.W104.Degree21CRT
