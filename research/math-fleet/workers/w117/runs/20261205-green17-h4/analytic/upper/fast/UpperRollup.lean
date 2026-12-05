import UpperBase

/-! A uniform upper bound on the number of red indices in the Green 17 extension problem. -/

namespace Green17Upper

abbrev RedFree (r : Fin 278 → Bool) :=
  ∀ a d : Fin 278, 0 < d.val → a.val+2*d.val < 278 →
    ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val+t.val*d.val)) = true

def color (r : Fin 278 → Bool) (n : Nat) := r (Fin.ofNat 278 n)

theorem translate_noAP (r : Fin 278 → Bool) (hr : RedFree r) (s : Nat)
    (hs : s+23 ≤ 278) : NoAP (fun i => color r (s+i)) 23 := by
  intro x d dp lim ha hb hc
  apply hr ⟨s+x,by omega⟩ ⟨d,by omega⟩ dp (by dsimp; omega)
  intro t
  change color r (s+x+t.val*d) = true
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
  rcases ht with a | b | c
  · simpa [a] using ha
  · simpa [b,Nat.add_assoc] using hb
  · simpa [c,Nat.add_assoc] using hc

theorem shift_tally (f : Nat → Bool) (s i n : Nat) :
    tally (fun j => f (s+j)) i n = tally f (s+i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [tally]; rw [ih, Nat.add_assoc]

theorem join_tally (f : Nat → Bool) (i m n : Nat) :
    tally f i (m+n) = tally f i m + tally f (i+m) n := by
  induction m generalizing i with
  | zero => simp [tally]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [tally]
    rw [ih, show i+1+m=i+(m+1) by omega, Nat.add_assoc]

abbrev ShortBound := ∀ f : Nat → Bool, NoAP f 23 → tally f 0 23 ≤ 9

theorem first276 (nine : ShortBound) (r : Fin 278 → Bool) (hr : RedFree r) :
    tally (color r) 0 276 ≤ 108 := by
  have one (s : Nat) (hs : s+23 ≤ 278) : tally (color r) s 23 ≤ 9 := by
    have cert := nine _ (translate_noAP r hr s hs)
    rwa [shift_tally,Nat.add_zero] at cert
  have blocks (k : Nat) (hk : k ≤ 12) : tally (color r) 0 (23*k) ≤ 9*k := by
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      rw [Nat.mul_succ,join_tally]
      have a := ih (by omega)
      have b := one (23*k) (by omega)
      simp only [Nat.zero_add]; omega
  exact blocks 12 (by decide)

theorem max110 (nine : ShortBound) (r : Fin 278 → Bool) (hr : RedFree r) :
    tally (color r) 0 278 ≤ 110 := by
  have a := first276 nine r hr
  have b := tally_le (color r) 276 2
  have eq : tally (color r) 0 278 = tally (color r) 0 276 + tally (color r) 276 2 :=
    join_tally (color r) 0 276 2
  omega

theorem max108_blue_tail (nine : ShortBound) (r : Fin 278 → Bool) (hr : RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    tally (color r) 0 278 ≤ 108 := by
  have eq : tally (color r) 0 278 = tally (color r) 0 276 + tally (color r) 276 2 :=
    join_tally (color r) 0 276 2
  have emptyTail : tally (color r) 276 2 = 0 := by
    change (if r (Fin.ofNat 278 276) then 1 else 0) +
      ((if r (Fin.ofNat 278 277) then 1 else 0) + 0) = 0
    rw [last,penult]
    decide
  have a := first276 nine r hr
  omega

end Green17Upper
