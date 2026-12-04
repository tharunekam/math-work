import BoundedCount

namespace HouZengPratt

def stepExponent (e : ℕ) (b : Bool) : ℕ :=
  if b then e + e + 1 else e + e

def stepValue {M : Type*} [Monoid M] (g x : M) (b : Bool) : M :=
  if b then x * x * g else x * x

theorem pow_step {M : Type*} [Monoid M] (g : M) (e : ℕ) (b : Bool) :
    g ^ stepExponent e b = stepValue g (g ^ e) b := by
  cases b <;> simp [stepExponent, stepValue, pow_add]

def finalExponent : ℕ → List (Bool × ℕ) → ℕ
  | e, [] => e
  | e, (b, _) :: rest => finalExponent (stepExponent e b) rest

def finalValue : ℕ → List (Bool × ℕ) → ℕ
  | r, [] => r
  | _, (_, v) :: rest => finalValue v rest

def chainOK (p g : ℕ) : ℕ → List (Bool × ℕ) → Bool
  | _, [] => true
  | r, (b, v) :: rest =>
      decide ((v : ZMod p) = stepValue (g : ZMod p) (r : ZMod p) b) && chainOK p g v rest

/-- Every entry supplies its residue; checking a large exponent requires one ring multiplication
or two per bit, without reducing the unreduced integral power. -/
theorem chain_sound (p g e r : ℕ) (steps : List (Bool × ℕ))
    (h : (g : ZMod p) ^ e = (r : ZMod p)) (hc : chainOK p g r steps = true) :
    (g : ZMod p) ^ finalExponent e steps = (finalValue r steps : ZMod p) := by
  induction steps generalizing e r with
  | nil => exact h
  | cons head rest ih =>
    rcases head with ⟨b, v⟩
    have hv : (v : ZMod p) = stepValue (g : ZMod p) (r : ZMod p) b := by
      by_contra hnot
      simp [chainOK, hnot] at hc
    have htail : chainOK p g v rest = true := by simpa [chainOK, hv] using hc
    apply ih (stepExponent e b) v ?_ htail
    rw [pow_step, h, ← hv]

end HouZengPratt
