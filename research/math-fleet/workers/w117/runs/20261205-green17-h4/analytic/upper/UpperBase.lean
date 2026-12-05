import Init

/-! A bounded exact search for red three-term-progression-free colorings of a short interval. -/

namespace Green17Upper

def tally (f : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if f i then 1 else 0) + tally f (i+1) n

theorem tally_le (f : Nat → Bool) (i n : Nat) : tally f i n ≤ n := by
  induction n generalizing i with
  | zero => simp [tally]
  | succ n ih => have := ih (i+1); cases h : f i <;> simp [tally,h] <;> omega

def safe (i m : Nat) :=
  !((List.range (i/2)).any (fun j =>
    m.testBit (i-2*(j+1)) && m.testBit (i-(j+1))))

def search : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, k => decide (k = 0)
  | n+1, i, m, k =>
    if k = 0 then true else if n+1 < k then false else
      search n (i+1) m k || (safe i m && search n (i+1) (m ||| 2^i) (k-1))

abbrev NoAP (f : Nat → Bool) (width : Nat) :=
  ∀ x d, 0 < d → x+2*d < width → f x = true →
    f (x+d) = true → f (x+2*d) = true → False

private theorem safe_of_red (f : Nat → Bool) (width : Nat) (free : NoAP f width)
    (i m : Nat) (limit : i < width) (hi : f i = true)
    (selected : ∀ j, m.testBit j = true → f j = true) : safe i m = true := by
  unfold safe
  cases h : (List.range (i/2)).any (fun j =>
    m.testBit (i-2*(j+1)) && m.testBit (i-(j+1))) with
  | false => rfl
  | true =>
    obtain ⟨j, hj, hs⟩ := List.any_eq_true.mp h
    have lj := List.mem_range.mp hj
    rw [Bool.and_eq_true] at hs
    let d := j+1
    have dp : 0 < d := by dsimp [d]; omega
    have le : 2*d ≤ i := by dsimp [d]; omega
    have a := selected _ hs.1
    have b := selected _ hs.2
    have xb : i-2*d + d = i-d := by omega
    have xc : i-2*d + 2*d = i := by omega
    exact False.elim (free (i-2*d) d dp (by omega) a (by rw [xb]; exact b) (by rw [xc]; exact hi))

private theorem mask_insert (f : Nat → Bool) (m i : Nat) (hi : f i = true)
    (holds : ∀ j, m.testBit j = true → f j = true) :
    ∀ j, (m ||| 2^i).testBit j = true → f j = true := by
  intro j h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with old | new
  · exact holds j old
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at new
    rwa [←new]

theorem complete (f : Nat → Bool) (width : Nat) (free : NoAP f width)
    (n i m k : Nat) (lim : i+n ≤ width)
    (selected : ∀ j, m.testBit j = true → f j = true)
    (bound : k ≤ tally f i n) : search n i m k = true := by
  induction n generalizing i m k with
  | zero =>
    simp only [tally] at bound
    simp [search,show k=0 by omega]
  | succ n ih =>
    cases k with
    | zero => simp [search]
    | succ k =>
      have cap := tally_le f i (n+1)
      have room : ¬ n+1 < k+1 := by omega
      rw [search]
      simp only [if_neg (Nat.succ_ne_zero _),if_neg room,Nat.add_sub_cancel] 
      rw [Bool.or_eq_true]
      cases color : f i with
      | false =>
        left
        have remain : k+1 ≤ tally f (i+1) n := by simpa [tally,color] using bound
        exact ih (i+1) m (k+1) (by omega) selected remain
      | true =>
        right
        rw [Bool.and_eq_true]
        refine ⟨safe_of_red f width free i m (by omega) color selected,?_⟩
        apply ih (i+1) (m ||| 2^i) k (by omega) (mask_insert f m i color selected)
        simp [tally,color] at bound
        omega

theorem short (n i m k : Nat) (h : n < k) : search n i m k = false := by
  cases n with
  | zero => simp [search,show k ≠ 0 by omega]
  | succ n => simp [search,show k ≠ 0 by omega,h]

theorem close (n i m k : Nat) (skip : search n (i+1) m (k+1) = false)
    (take : search n (i+1) (m ||| 2^i) k = false) : search (n+1) i m (k+1) = false := by
  rw [search]
  simp [skip,take]

end Green17Upper
