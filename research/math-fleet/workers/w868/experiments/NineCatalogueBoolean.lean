module
prelude
public import W868Draft.NineCatalogueCached

@[expose] public section
namespace W868.NineCatalogue

open W868.SevenFamily

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => every n f && f n

theorem every_sound {n : Nat} {f : Nat → Bool} (checked : every n f = true)
    (i : Nat) (bound : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have both : every n f = true ∧ f n = true := by
      simpa only [every,Bool.and_eq_true] using checked
    by_cases last : i = n
    · simpa only [last] using both.2
    · exact ih both.1 (by omega)

def rawExtension (n old m i j : Nat) : Bool :=
  if i = n then
    if j = n then false else m.testBit j
  else
    if j = n then m.testBit i else rawAdjacent old i j

def permutationValue (n w i : Nat) : Nat := ((w >>> (4*i)) % 16) % (n+1)

def colourValue (w i : Nat) : Nat := ((w >>> (2*i+2)) % 4) % 3

theorem bits_eq_raw {n : Nat} (E : Nat) (i j : Fin n) :
    bits E i j = rawAdjacent E i.val j.val := by
  have comparison : (i != j) = (i.val != j.val) :=
    Bool.eq_iff_iff.mpr
      (bne_iff_ne.trans ((not_congr Fin.ext_iff).trans bne_iff_ne.symm))
  unfold bits rawAdjacent
  rw [comparison]

theorem extension_eq_raw (n old m : Nat) (i j : Fin (n+1)) :
    extension n old m i j = rawExtension n old m i.val j.val := by
  unfold extension rawExtension
  rw [bits_eq_raw]

def permutationCheck (n old m new p inv : Nat) : Bool :=
  every (n+1) (fun i => permutationValue n p (permutationValue n inv i) == i) &&
  every (n+1) (fun i => every (n+1) (fun j =>
    rawExtension n old m (permutationValue n p i) (permutationValue n p j) ==
      rawAdjacent new i j))

theorem permutationCheck_sound {n old m new p inv : Nat}
    (checked : permutationCheck n old m new p inv = true) :
    PermutationOK n old m new p inv := by
  simp only [permutationCheck,Bool.and_eq_true] at checked
  obtain ⟨inverse,edges⟩ := checked
  constructor
  · intro x
    apply Fin.ext
    exact beq_iff_eq.mp (every_sound inverse x.val x.isLt)
  · intro i j
    rw [extension_eq_raw,bits_eq_raw]
    exact beq_iff_eq.mp (every_sound (every_sound edges i.val i.isLt) j.val j.isLt)

def terminalCheck (allowThree : Bool) (n old w : Nat) : Bool :=
  if w % 4 = 0 then
    let a := rawVertex w 0
    let b := rawVertex w 1
    let c := rawVertex w 2
    decide (a < n) && decide (b < n) && decide (c < n) &&
      rawAdjacent old a b && rawAdjacent old a c && rawAdjacent old b c
  else
    allowThree && every n (fun i => every n (fun j =>
      !(rawAdjacent old i j) || (colourValue w i != colourValue w j)))

theorem terminalCheck_sound {allowThree : Bool} {n old w : Nat}
    (checked : terminalCheck allowThree n old w = true) :
    TerminalValid allowThree n old w := by
  unfold terminalCheck at checked
  unfold TerminalValid
  split at checked
  next tag =>
    simp only [tag,ite_true]
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  next tag =>
    simp only [tag,ite_false]
    simp only [Bool.and_eq_true] at checked
    obtain ⟨allowed,edges⟩ := checked
    refine ⟨allowed,?_⟩
    intro i j adjacent same
    have h := every_sound (every_sound edges i.val i.isLt) j.val j.isLt
    have colours : colourValue w i.val = colourValue w j.val := congrArg Fin.val same
    have edge : rawAdjacent old i.val j.val = true :=
      (bits_eq_raw old i j).symm.trans adjacent
    simp [edge,colours] at h

def terminalFitsCheck (n m w : Nat) : Bool :=
  if w % 4 = 0 then
    m.testBit (rawVertex w 0) && m.testBit (rawVertex w 1) && m.testBit (rawVertex w 2)
  else
    every n (fun i => !(m.testBit i) || (colourValue w i != colourValue w n))

theorem terminalFitsCheck_sound {n m w : Nat}
    (checked : terminalFitsCheck n m w = true) : TerminalFits n m w := by
  unfold terminalFitsCheck at checked
  unfold TerminalFits
  split at checked
  next tag =>
    simp only [tag,ite_true]
    simpa only [Bool.and_eq_true,and_assoc] using checked
  next tag =>
    simp only [tag,ite_false]
    intro i adjacent same
    have h := every_sound checked i.val i.isLt
    have colours : colourValue w i.val = colourValue w n := congrArg Fin.val same
    simp [adjacent,colours] at h

def fastRowCheck (n old m last terminalLast : Nat) (next : Fin (last+1) → Nat)
    (terminals : Fin (terminalLast+1) → Nat) (w : Nat) : Bool :=
  if w % 4 = 0 then terminalFitsCheck n m (terminals (rowTarget terminalLast w))
  else permutationCheck n old m (next (rowTarget last w)) (rowPermutation w) (rowInverse w)

theorem fastRowCheck_sound {n old m last terminalLast : Nat}
    {next : Fin (last+1) → Nat} {terminals : Fin (terminalLast+1) → Nat} {w : Nat}
    (checked : fastRowCheck n old m last terminalLast next terminals w = true) :
    FastRowOK n old m last terminalLast next terminals w := by
  unfold fastRowCheck at checked
  unfold FastRowOK
  split at checked
  next tag =>
    simp only [tag,ite_true]
    exact terminalFitsCheck_sound checked
  next tag =>
    simp only [tag,ite_false]
    exact permutationCheck_sound checked

end W868.NineCatalogue

#print axioms W868.NineCatalogue.every_sound
#print axioms W868.NineCatalogue.permutationCheck_sound
#print axioms W868.NineCatalogue.terminalCheck_sound
#print axioms W868.NineCatalogue.terminalFitsCheck_sound
#print axioms W868.NineCatalogue.fastRowCheck_sound
