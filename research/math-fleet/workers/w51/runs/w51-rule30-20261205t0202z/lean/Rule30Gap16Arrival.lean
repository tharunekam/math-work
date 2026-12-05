import Rule30Gap16Spacetime

/-! Short simultaneous windows can certify many consecutive observations at
a fixed physical column. The initial observation occurs on the black edge. -/

namespace W51.Gap16Packed.Arrival

open W51.Gap16Packed.Spacetime

def trace (d r : Nat) : Bool := (rows (d+r)).testBit r
def Prefix (d e R : Nat) : Prop := ∀ r≤R, trace d r=trace e r
def Window (t u R : Nat) : Prop := ∀ j≤R, (rows t).testBit j=(rows u).testBit j

private theorem move {t u R : Nat} (h : Window t u R) (n : Nat) :
    Window (t+n) (u+n) R := low_bits_later rows rfl (fun _ => rfl) R t u n h

private theorem triangle (d e R : Nat) (h : Prefix d e R) : Window (d+R) (e+R) R := by
  induction R with
  | zero =>
    intro j hj
    obtain rfl : j=0 := by omega
    exact h 0 (Nat.le_refl _)
  | succ R ih =>
    have inner := ih (fun r hr => h r (by omega))
    intro j hj
    by_cases before : j≤R
    · exact move inner 1 j before
    · obtain rfl : j=R+1 := by omega
      exact h (R+1) (Nat.le_refl _)

/-- A common normalized prefix persists when both observers move equally far west. -/
theorem farther {d e R : Nat} (h : Prefix d e R) (n : Nat) : Prefix (d+n) (e+n) R := by
  intro r hr
  have row := triangle d e r (fun j hj => h j (by omega))
  have later := move row n r (Nat.le_refl _)
  change (rows (d+n+r)).testBit r=(rows (e+n+r)).testBit r
  simpa only [show d+r+n=d+n+r by omega,show e+r+n=e+n+r by omega] using later

def lowMatch (depth p b x : Nat) : Bool :=
  let cut := 1 <<< (b+1)
  (x % cut == (ticks (mask depth) p x) % cut)

def differs (depth p j x : Nat) : Bool :=
  x.testBit j != (ticks (mask depth) p x).testBit j

/-- A low window at time D+a certifies every later normalized observation
through age b, including ages strictly above a. -/
theorem segment (D p depth a b : Nat) (bound : b≤depth)
    (ok : lowMatch depth p b (packed depth (D+a))=true) (r : Nat) (lo : a≤r) (hi : r≤b) :
    trace D r=trace (D+p) r := by
  have f := agrees_with_rows depth rows rfl (fun _ => rfl)
  have step : packed depth (D+a+p)=ticks (mask depth) p (packed depth (D+a)) :=
    ticks_add (mask depth) (D+a) p 1
  have eq : packed depth (D+a) % 2^(b+1)=packed depth (D+a+p) % 2^(b+1) := by
    have h := eq_of_beq ok
    change (packed depth (D+a)) % (1<<<(b+1)) =
      ticks (mask depth) p (packed depth (D+a)) % (1<<<(b+1)) at h
    simpa only [Nat.shiftLeft_eq,Nat.one_mul,step] using h
  have low : Window (D+a) (D+a+p) b := by
    intro j hj
    have h := congrArg (fun x : Nat => x.testBit j) eq
    have bits : (packed depth (D+a)).testBit j=(packed depth (D+a+p)).testBit j := by
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true (show j<b+1 by omega),Bool.true_and] using h
    exact (f _ j (by omega)).symm.trans (bits.trans (f _ j (by omega)))
  have after := move low (r-a) r hi
  simpa only [trace,show D+a+(r-a)=D+r by omega,show D+a+p+(r-a)=D+p+r by omega] using after

theorem difference (D p depth r : Nat) (bound : r≤depth)
    (ok : differs depth p r (packed depth (D+r))=true) : trace D r ≠ trace (D+p) r := by
  have f := agrees_with_rows depth rows rfl (fun _ => rfl)
  have step : packed depth (D+r+p)=ticks (mask depth) p (packed depth (D+r)) :=
    ticks_add (mask depth) (D+r) p 1
  intro same
  change (rows (D+r)).testBit r=(rows (D+p+r)).testBit r at same
  rw [show D+p+r=D+r+p by omega] at same
  have bit := (f (D+r) r bound).trans (same.trans (f (D+r+p) r bound).symm)
  rw [step] at bit
  change ((packed depth (D+r)).testBit r != (ticks (mask depth) p (packed depth (D+r))).testBit r)=true at ok
  rw [bit] at ok
  have impossible (b : Bool) : (b != b) ≠ true := by cases b <;> decide
  exact impossible _ ok

#print axioms farther
#print axioms segment
#print axioms difference
end W51.Gap16Packed.Arrival
