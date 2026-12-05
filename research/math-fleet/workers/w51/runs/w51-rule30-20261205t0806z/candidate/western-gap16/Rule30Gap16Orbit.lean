import Rule30Gap16Sound

/-! A finite packed return at U with opposite p-phases obstructs a p-return
at every time, including times before the exhibited 2p-cycle. -/

namespace W51.Gap16Packed

private theorem packed_lt (R t : Nat) : packed R t < 2^(R+1) := by
  cases t with
  | zero => exact Nat.one_lt_two_pow (by omega)
  | succ t =>
    have next : packed R (t+1)=advance (mask R) (packed R t) := ticks_add (mask R) t 1 1
    rw [next]
    unfold advance
    have bound : mask R=2^(R+1)-1 := by simp [mask,Nat.shiftLeft_eq,Nat.pow_succ]
    rw [bound,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem pack_ext {R t u : Nat}
    (h : ∀ j≤R, (packed R t).testBit j=(packed R u).testBit j) :
    packed R t=packed R u := by
  have trunc : packed R t % 2^(R+1)=packed R u % 2^(R+1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_mod_two_pow]
    by_cases inside : j<R+1
    · rw [h j (by omega)]
    · simp [inside]
  simpa only [Nat.mod_eq_of_lt (packed_lt R t),Nat.mod_eq_of_lt (packed_lt R u)] using trunc

private theorem move {R t u : Nat} (same : packed R t=packed R u) (n : Nat) :
    packed R (t+n)=packed R (u+n) := by
  change ticks (mask R) (t+n) 1=ticks (mask R) (u+n) 1
  rw [ticks_add (mask R) t n 1,ticks_add (mask R) u n 1]
  exact congrArg (ticks (mask R) n) same

private theorem repeat_cycle {R t q : Nat} (cycle : packed R t=packed R (t+q)) (k : Nat) :
    packed R t=packed R (t+k*q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ih.trans (by
      simpa only [show t+q+k*q=t+k*q+q by omega] using move cycle (k*q))

/-- A shared finite prefix of two rows stays shared after any equal number
of further updates. -/
theorem low_bits_later (rows : Nat → Nat) (start : rows 0=1)
    (tick : ∀ t, rows (t+1)=((rows t <<< 2) ^^^ ((rows t <<< 1) ||| rows t)))
    (R t u n : Nat) (same : ∀ j≤R, (rows t).testBit j=(rows u).testBit j) :
    ∀ j≤R, (rows (t+n)).testBit j=(rows (u+n)).testBit j := by
  have bits := agrees_with_rows R rows start tick
  have initial : packed R t=packed R u := pack_ext (fun j hj =>
    (bits t j hj).trans ((same j hj).trans (bits u j hj).symm))
  have after := move initial n
  intro j hj
  exact (bits (t+n) j hj).symm.trans
    ((congrArg (fun x : Nat => x.testBit j) after).trans (bits (u+n) j hj))

/-- The first failed p-return width is identified exactly. This statement
ranges over the entire unbounded evolution from the initial row. -/
theorem exact_word_cutoff (p R U : Nat) (positive : 0<p) (ok : verifies p R U=true)
    (rows : Nat → Nat) (start : rows 0=1)
    (tick : ∀ t, rows (t+1)=((rows t <<< 2) ^^^ ((rows t <<< 1) ||| rows t))) (r : Nat) :
    (∃ t, ∀ j≤r, (rows t).testBit j=(rows (t+p)).testBit j) ↔ r<R := by
  have faithful := agrees_with_rows R rows start tick
  obtain ⟨low,cycle,opposite⟩ := windows p R U ok
  constructor
  · rintro ⟨t,h⟩
    by_cases small : r<R
    · exact small
    · exfalso
      have large : R≤r := by omega
      have shorter : packed R t=packed R (t+p) := pack_ext (fun j hj =>
        (faithful t j hj).trans ((h j (by omega)).trans (faithful (t+p) j hj).symm))
      have two := pack_ext cycle
      let n := t*(2*p)
      have covered : t≤n := Nat.le_mul_of_pos_right t (by omega)
      have forward : packed R U=packed R (U+n) := repeat_cycle two t
      have across := move shorter (U+n-t)
      rw [show t+(U+n-t)=U+n by omega,show t+p+(U+n-t)=U+n+p by omega] at across
      have same := forward.trans (across.trans (move forward p).symm)
      exact opposite (congrArg (fun x : Nat => x.testBit R) same)
  · intro smaller
    refine ⟨U,fun j hj => ?_⟩
    exact (faithful U j (by omega)).symm.trans
      ((low j (by omega)).trans (faithful (U+p) j (by omega)))

#print axioms low_bits_later
#print axioms exact_word_cutoff
end W51.Gap16Packed
