import UpwardRounding

namespace Fleet687.Rosser.HornerBound

def exactTail (a b : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | i, n+1 => f i + exactTail a b f (i+1) n * ((a : ℝ)/(b*(i+1) : ℕ))

def integerTail (a b Q : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => Q
  | i, n+1 => g i + ceilRatio (integerTail a b Q g (i+1) n * a) (b*(i+1))

/-- Every nested integer update rounds the real factorial-polynomial tail
upward, at any starting rank and for every sequence of terminal-state payoffs. -/
theorem nested_rounds_up (a b Q : ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ)
    (bp : 0<b) (qp : 0<Q) (majorant : ∀ i, f i ≤ (g i:ℝ)/Q) (i n : ℕ) :
    exactTail a b f i n ≤ (integerTail a b Q g i n : ℝ) / Q := by
  induction n generalizing i with
  | zero => simp [exactTail,integerTail, (Nat.cast_pos.mpr qp : (0:ℝ)<Q).ne']
  | succ n ih =>
    have up := scaled_step (integerTail a b Q g (i+1) n) a (b*(i+1)) Q
      (Nat.mul_pos bp (Nat.succ_pos i)) (ih (i+1))
    simpa only [exactTail,integerTail,Nat.cast_add,add_div] using add_le_add (majorant i) up

def weightedTail (w f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | i, 0 => w i
  | i, n+1 => w i*f i + weightedTail w f (i+1) n

/-- Multiplying the Horner tail by its current weight expands it into the
successive factorial weights and the first-discard terminal monomial. -/
theorem expand (a b : ℕ) (w f : ℕ → ℝ)
    (step : ∀ i, w i*((a:ℝ)/(b*(i+1):ℕ)) = w (i+1)) (i n : ℕ) :
    w i * exactTail a b f i n = weightedTail w f i n := by
  induction n generalizing i with
  | zero => simp [exactTail,weightedTail]
  | succ n ih =>
    simp only [exactTail,weightedTail,mul_add,← ih (i+1),← step i]
    ring

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.nested_rounds_up
#print axioms Fleet687.Rosser.HornerBound.expand
