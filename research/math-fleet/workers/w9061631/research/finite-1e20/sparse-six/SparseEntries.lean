import Init

/-! A certificate names individual bits and a witness for each. The final accumulator
must vanish. Repeated indices, unrelated witnesses, and empty certificates all obey
the same soundness theorem. -/

namespace SierpinskiSparseEntries

def verify (entry : Nat → Nat × Nat) (accepts : Nat → Nat → Bool) :
    Nat → Nat → Nat → Bool
  | 0, _, bits => bits == 0
  | fuel+1, index, bits =>
    if bits=0 then true else
      let e := entry index
      accepts e.1 e.2 && verify entry accepts fuel (index+1) (bits ^^^ (1 <<< e.1))

theorem sound (entry : Nat → Nat × Nat) (accepts : Nat → Nat → Bool)
    (fuel index bits t : Nat) (occupied : bits.testBit t=true)
    (checked : verify entry accepts fuel index bits=true) :
    ∃ w, accepts t w=true := by
  induction fuel generalizing index bits with
  | zero =>
    have empty : bits=0 := by simpa only [verify,beq_iff_eq] using checked
    simp [empty] at occupied
  | succ fuel ih =>
    have nonempty : bits≠0 := by
      intro zero
      simp [zero] at occupied
    let e := entry index
    have split : accepts e.1 e.2=true ∧
        verify entry accepts fuel (index+1) (bits ^^^ (1 <<< e.1))=true := by
      apply Bool.and_eq_true_iff.mp
      simpa only [verify,if_neg nonempty,e] using checked
    by_cases same : e.1=t
    · exact ⟨e.2, same ▸ split.1⟩
    · have survives : (bits ^^^ (1 <<< e.1)).testBit t=true := by
        simp [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,same,Ne.symm same,occupied]
      exact ih (index+1) _ survives split.2

#print axioms sound

end SierpinskiSparseEntries
