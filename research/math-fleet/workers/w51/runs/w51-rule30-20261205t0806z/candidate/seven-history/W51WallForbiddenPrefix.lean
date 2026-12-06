import W51WallReverse
import W51ForcedPacked

/-! All sixteen leaves of the finite extremal tree start, when read from
the far western edge, with the binary word 11100111011110. Those first
fourteen bits alone exclude every finite predecessor. The first thirteen
bits occur in an actual one-step image. -/
namespace W51.WallForbiddenPrefix

open W51.ForcedHalf W51.WallReverse

private theorem segment (y : Nat → Bool) (w b : Bool) (d n word : Nat)
    (observe : ∀ i, i<n → y (d+i)=word.testBit i) :
    let st := recover y w b d
    recover y w b (d+n)=recover (fun i => word.testBit i) st.1 st.2 n := by
  dsimp only
  induction n with
  | zero =>
    change recover y w b d=((recover y w b d).1,(recover y w b d).2)
    rfl
  | succ n ih =>
    have old := ih (fun i hi => observe i (by omega))
    rw [show d+(n+1)=d+n+1 by omega,recover,old,observe n (by omega),recover]

theorem blocked : ∀ p q : Bool, (recover (fun i => (14814 : Nat).testBit i) p q 14).2=true := by
  decide +kernel

/-- No finite row under any forcing can produce a successor with
this fourteen-bit leading word. The d lower bits are wholly free. -/
theorem forbidden {w X} (ex : Evolves w X) (t d : Nat)
    (finite : ∃ K, ∀ j, K≤j → X t j=false)
    (high : ∀ i, i<14 → X (t+1) (d+i)=(14814 : Nat).testBit i)
    (tail : ∀ j, d+14≤j → X (t+1) j=false) : False := by
  apply no_finite_predecessor ex t (d+14) finite tail
  rw [segment (X (t+1)) (w t) (X t 0) d 14 14814 high]
  exact blocked _ _

theorem packed_forbidden {w X} (ex : Evolves w X) (t d n : Nat)
    (finite : ∃ K, ∀ j, K≤j → X t j=false)
    (output : ∀ j, X (t+1) j=n.testBit j) (top : n >>> d=14814) : False := by
  have high (i : Nat) : n.testBit (d+i)=(14814 : Nat).testBit i := by
    have e := congrArg (fun x : Nat => x.testBit i) top
    change (n >>> d).testBit i=(14814 : Nat).testBit i at e
    rw [Nat.testBit_shiftRight] at e
    exact e
  apply forbidden ex t d finite
  · intro i _
    rw [output,high]
  · intro j hj
    rw [output,show j=d+(j-d) by omega,high]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 14814<2^14)
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))

/-- Dropping the fourteenth leading bit admits a finite preimage
even with the wall fixed white. This is a witness for all thirteen
shorter prefixes as well. -/
theorem shorter_realized : W51.ForcedPacked.tick false 0x1089=0x39df ∧
    (0x39df : Nat) >>> 1=14814/2 := by decide +kernel

#print axioms blocked
#print axioms forbidden
#print axioms packed_forbidden
#print axioms shorter_realized
end W51.WallForbiddenPrefix
