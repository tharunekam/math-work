import Rule30Gap16Packed

/-! The packed computation agrees at every retained bit with the untruncated
Rule 30 row. The three conclusions expose exactly what the finite certificate
establishes, independently of the verification of its numerical input. -/

namespace W51.Gap16Packed

theorem ticks_add (mask a b row : Nat) :
    ticks mask (a+b) row = ticks mask b (ticks mask a row) := by
  induction a generalizing row with
  | zero => simp only [Nat.zero_add,ticks]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (advance mask row)

def mask (R : Nat) : Nat := (((1 : Nat) <<< R) <<< 1) - 1

def packed (R t : Nat) : Nat := ticks (mask R) t 1

private theorem mask_pow (R : Nat) : mask R = 2^(R+1)-1 := by
  simp [mask,Nat.shiftLeft_eq,Nat.pow_succ]

private theorem advance_bits {R j x y : Nat} (hj : j≤R)
    (same : ∀ i≤R, x.testBit i=y.testBit i) :
    (advance (mask R) x).testBit j =
      ((y <<< 2) ^^^ ((y <<< 1) ||| y)).testBit j := by
  simp only [advance,mask_pow,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [show decide (j<R+1)=true from decide_eq_true (by omega),Bool.and_true,
    same (j-2) (by omega),same (j-1) (by omega),same j hj]

/-- Soundness of truncation for every low bit and every time. -/
theorem agrees_with_rows (R : Nat) (rows : Nat → Nat) (start : rows 0=1)
    (tick : ∀ t, rows (t+1) = ((rows t <<< 2) ^^^ ((rows t <<< 1) ||| rows t))) :
    ∀ t j, j≤R → (packed R t).testBit j=(rows t).testBit j := by
  intro t
  induction t with
  | zero => intro j _; rw [start]; rfl
  | succ t ih =>
    intro j hj
    have next : packed R (t+1)=advance (mask R) (packed R t) := ticks_add (mask R) t 1 1
    rw [next,tick t]
    exact advance_bits hj ih

/-- A checked computation gives a p-return one bit below R, a 2p-return
through R, and opposite p-phases at exactly R. -/
theorem windows (p R U : Nat) (ok : verifies p R U=true) :
    (∀ j<R, (packed R U).testBit j=(packed R (U+p)).testBit j) ∧
    (∀ j≤R, (packed R U).testBit j=(packed R (U+2*p)).testBit j) ∧
    (packed R U).testBit R≠(packed R (U+p)).testBit R := by
  let x := packed R U
  let y := ticks (mask R) p x
  let z := ticks (mask R) p y
  change (((x % (1<<<R) == y % (1<<<R)) && (x==z)) &&
    (x.testBit R != y.testBit R))=true at ok
  have both := Bool.and_eq_true_iff.mp ok
  have halves := Bool.and_eq_true_iff.mp both.1
  have low : x % 2^R = y % 2^R := by
    have h : x % (1<<<R) = y % (1<<<R) := eq_of_beq halves.1
    simpa only [Nat.shiftLeft_eq,Nat.one_mul] using h
  have full : x=z := eq_of_beq halves.2
  have first : packed R (U+p)=y := ticks_add (mask R) U p 1
  have second : packed R (U+2*p)=z := by
    rw [show U+2*p=(U+p)+p by omega]
    change ticks (mask R) ((U+p)+p) 1 = z
    rw [ticks_add (mask R) (U+p) p 1]
    change ticks (mask R) p (packed R (U+p)) = z
    rw [first]
  rw [first,second]
  refine ⟨?_,fun j _ => congrArg (fun n : Nat => n.testBit j) full,?_⟩
  · intro j hj
    have h := congrArg (fun n : Nat => n.testBit j) low
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] using h
  · intro e
    have bad := both.2
    change (x.testBit R != y.testBit R)=true at bad
    change x.testBit R=y.testBit R at e
    rw [e] at bad
    have noSelf (b : Bool) : (b != b) ≠ true := by cases b <;> decide
    exact noSelf _ bad

#print axioms agrees_with_rows
#print axioms windows
end W51.Gap16Packed
