import ConstantBand
import OrderedSupports

namespace Fleet687.Rosser

variable {ι : Type*}

/-- Positive transfer of retained prefixes against an arbitrary terminal payoff. -/
def forward (stop : Bool) (gate : Gate) (charge : ι → ℕ) (v : ι → ℝ)
    (finish : Bool → ℕ → ℝ) : List ι → Bool → ℕ → ℝ
  | [], parity, cost => finish parity cost
  | p :: rest, parity, cost => forward stop gate charge v finish rest parity cost +
      if !parity == stop && gate (cost+charge p) (charge p) then 0
      else v p * forward stop gate charge v finish rest (!parity) (cost+charge p)

def termPay (charge : ι → ℕ) (v : ι → ℝ) (finish : Bool → ℕ → ℝ) :
    List ι → Bool → ℕ → ℝ
  | [], parity, cost => finish parity cost
  | p :: rest, parity, cost => v p * termPay charge v finish rest (!parity) (cost+charge p)

/-- Processing consecutive bands separately gives the same transfer as processing
all their primes in the actual global order. -/
theorem forward_append (stop : Bool) (gate : Gate) (charge : ι → ℕ) (v : ι → ℝ)
    (finish : Bool → ℕ → ℝ) (xs ys : List ι) (parity : Bool) (cost : ℕ) :
    forward stop gate charge v finish (xs++ys) parity cost =
      forward stop gate charge v (forward stop gate charge v finish ys) xs parity cost := by
  induction xs generalizing parity cost with
  | nil => rfl
  | cons p rest ih => simp only [List.cons_append, forward, ih]

private theorem extend_pay (charge : ι → ℕ) (v : ι → ℝ) (finish : Bool → ℕ → ℝ)
    (p : ι) (ts : List (List ι)) (parity : Bool) (cost : ℕ) :
    ((ts.map (List.cons p)).map (fun t => termPay charge v finish t parity cost)).sum =
      v p * (ts.map (fun t => termPay charge v finish t (!parity) (cost+charge p))).sum := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    simp only [List.map_cons, List.sum_cons, termPay, ih, mul_add]

theorem forward_eq_terms (stop : Bool) (gate : Gate) (charge : ι → ℕ) (v : ι → ℝ)
    (finish : Bool → ℕ → ℝ) (ps : List ι) (parity : Bool) (cost : ℕ) :
    forward stop gate charge v finish ps parity cost =
      ((retained stop gate charge ps parity cost).map (fun t => termPay charge v finish t parity cost)).sum := by
  induction ps generalizing parity cost with
  | nil => simp [forward,retained,termPay]
  | cons p rest ih =>
    simp only [forward,retained,List.map_append,List.sum_append,ih]
    by_cases cut : (!parity == stop && gate (cost+charge p) (charge p))=true
    · simp [cut]
    · simp only [if_neg cut,extend_pay]

/-- On a constant-charge band the terminal state depends on the rank alone. -/
theorem termPay_constant (charge : ι → ℕ) (v : ι → ℝ) (finish : Bool → ℕ → ℝ)
    (c : ℕ) (ps : List ι) (flat : ∀ p ∈ ps, charge p=c) (parity : Bool) (cost : ℕ) :
    termPay charge v finish ps parity cost =
      prefixProduct v ps * finish (afterSelections parity ps.length) (cost+ps.length*c) := by
  induction ps generalizing parity cost with
  | nil => simp [termPay,prefixProduct,afterSelections]
  | cons p rest ih =>
    have hc := flat p (List.mem_cons_self ..)
    have tail : ∀ q ∈ rest, charge q=c := fun q h => flat q (List.mem_cons_of_mem _ h)
    have eql : cost+(rest.length+1)*c = (cost+c)+rest.length*c := by
      rw [Nat.succ_mul]
      omega
    simp only [termPay, List.length_cons, prefixProduct, afterSelections, hc, eql, ih tail, mul_assoc]

end Fleet687.Rosser

#print axioms Fleet687.Rosser.forward_append
#print axioms Fleet687.Rosser.forward_eq_terms
#print axioms Fleet687.Rosser.termPay_constant
