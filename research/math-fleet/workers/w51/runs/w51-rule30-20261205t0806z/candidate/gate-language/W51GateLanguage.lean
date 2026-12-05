import W51Word13Physical

/-!
The effective gate is the disjunction of the center and the first eastern
cell. Left permutivity recovers the western cell from this gate and the
next center cell. A model of a periodic center would therefore have an
aperiodic gate trace.
-/
namespace W51.GateLanguage

def Repeats (b : Nat → Bool) (A p : Nat) : Prop :=
  ∀ t, A ≤ t → b (t+p) = b t

def EventuallyPeriodic (b : Nat → Bool) : Prop :=
  ∃ A p, 0 < p ∧ Repeats b A p

private theorem multiple (b : Nat → Bool) (A p : Nat) (h : Repeats b A p)
    (k t : Nat) (late : A ≤ t) : b (t+p*k) = b t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h (t+p*k) (by omega), ih]

/-- Under a periodic center, the physical effective gate has no positive
eventual period of its own, including periods unrelated to the center clock. -/
theorem physical_gate_aperiodic (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (clock : EventuallyPeriodic (fun t => s t 0)) :
    ¬ EventuallyPeriodic (fun t => s t 0 || s t 1) := by
  rintro ⟨B,q,hq,g⟩
  obtain ⟨A,p,hp,c⟩ := clock
  let T := max A B
  have c' (t : Nat) (h : T ≤ t) : s (t+p*q) 0 = s t 0 :=
    multiple _ A p c q t (Nat.le_trans (Nat.le_max_left A B) h)
  have g' (t : Nat) (h : T ≤ t) :
      (s (t+p*q) 0 || s (t+p*q) 1) = (s t 0 || s t 1) := by
    rw [Nat.mul_comm p q]
    exact multiple _ B q g p t (Nat.le_trans (Nat.le_max_right A B) h)
  apply W51.Word13.no_west_pair s start update T (p*q) (Nat.mul_pos hp hq) _ c'
  intro t late
  have e := c' (t+1) (by omega)
  rw [show t+1+p*q=t+p*q+1 by omega, update (t+p*q) 0, update t 0] at e
  change xor (s (t+p*q) (-1)) (s (t+p*q) 0 || s (t+p*q) 1) =
    xor (s t (-1)) (s t 0 || s t 1) at e
  rw [g' t late] at e
  have cancel (a b c : Bool) (h : xor a c = xor b c) : a=b := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact cancel _ _ _ e

#print axioms physical_gate_aperiodic
end W51.GateLanguage
