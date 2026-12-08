import PhysicalScoreCuts

namespace Erdos142Interval90.ExactPhysicalRight
open FourTermInterval Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- Occupied sites indexed from the right boundary, and the two compressed parity planes. -/
structure History where
  word : Nat
  even : Nat
  odd : Nat

def plane (h : History) (p : Nat) : Nat := if p = 0 then h.even else h.odd

def Valid (h : History) (s : Nat → Bool) : Prop :=
  (∀ r, h.word.testBit r = true → r < 90 ∧ s (89-r) = true) ∧
  (∀ p, p < 2 → ∀ m, (plane h p).testBit m = true →
    2*m+p < 90 ∧ s (89-(2*m+p)) = true)

def empty : History := ⟨0,0,0⟩

theorem valid_empty (s : Nat → Bool) : Valid empty s := by
  constructor
  · intro r hit
    simp [empty] at hit
  · intro p _ m hit
    by_cases e : p = 0 <;> simp [plane,empty,e] at hit

def insert (h : History) (j : Nat) : History :=
  let r := 89-j
  let physical := h.word ||| 2^r
  if r%2 = 0 then ⟨physical,h.even ||| 2^(r/2),h.odd⟩
  else ⟨physical,h.even,h.odd ||| 2^(r/2)⟩

theorem insert_word (h : History) (j : Nat) :
    (insert h j).word = h.word ||| 2^(89-j) := by
  by_cases e : (89-j)%2 = 0 <;> simp [insert,e]

theorem insert_plane (h : History) (j p : Nat) (small : p < 2) :
    plane (insert h j) p = if (89-j)%2 = p then plane h p ||| 2^((89-j)/2) else plane h p := by
  have only : p=0 ∨ p=1 := by omega
  rcases only with rfl | rfl
  · by_cases e : (89-j)%2 = 0 <;> simp [insert,plane,e]
  · by_cases e : (89-j)%2 = 0
    · have other : (89-j)%2 ≠ 1 := by omega
      simp [insert,plane,e,other]
    · have same : (89-j)%2 = 1 := by omega
      simp [insert,plane,e,same]

theorem valid_insert {s : Nat → Bool} {h : History} (valid : Valid h s)
    {j : Nat} (room : j < 90) (chosen : s j = true) : Valid (insert h j) s := by
  constructor
  · intro r hit
    simp only [insert_word,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
    rcases hit with old | same
    · exact valid.1 r old
    · subst r
      exact ⟨by omega,by simpa only [show 89-(89-j)=j by omega] using chosen⟩
  · intro p small m hit
    rw [insert_plane h j p small] at hit
    by_cases matches : (89-j)%2 = p
    · simp only [if_pos matches,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
      rcases hit with old | same
      · exact valid.2 p small m old
      · subst m
        exact ⟨by omega,by simpa only [show 89-(2*((89-j)/2)+p)=j by omega] using chosen⟩
    · rw [if_neg matches] at hit
      exact valid.2 p small m hit

def fromWord (word : Nat) : Nat → History
  | 0 => empty
  | n+1 => let old := fromWord word n; if word.testBit n then insert old n else old

theorem fromWord_valid {s : Nat → Bool} {word : Nat} (held : Known s word) (n : Nat) :
    Valid (fromWord word n) s := by
  induction n with
  | zero => exact valid_empty s
  | succ n ih =>
    cases hit : word.testBit n with
    | false => simpa [fromWord,hit] using ih
    | true =>
      simpa [fromWord,hit] using valid_insert ih (held n hit).1 (held n hit).2

/-- For each positive d, mark j+d if the history contains both j-d and j-2d. -/
def ahead (h : History) (j : Nat) : Nat :=
  let r := 89-j
  ((h.word >>> (r+1)) &&& (plane h (r%2) >>> (r/2+1))) <<< (j+1)

theorem ahead_clear {s : Nat → Bool} (free : Free s 90) {h : History} (history : Valid h s)
    {j i : Nat} (within : j < 90) (now : s j = true) (room : i < 90) (selected : s i = true) :
    (ahead h j).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [ahead,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_and,
    Nat.testBit_shiftRight] at hit
  obtain ⟨after,first,second⟩ := hit
  obtain ⟨beforeOne,one⟩ := history.1 _ first
  obtain ⟨beforeTwo,two⟩ := history.2 ((89-j)%2) (by omega) _ second
  have move (u v : Nat) (eq : u = v) (mem : s u = true) : s v = true := eq ▸ mem
  exact free (j-2*(i-j)) (i-j) (by omega) (by omega)
    (move _ _ (by omega) two) (move _ _ (by omega) one)
    (move _ _ (by omega) now) (move _ _ (by omega) selected)

def check : Nat → Nat → Nat → History → Bool
  | 0, _, board, _ => PhysicalScore.eitherCut board 18
  | fuel+1, on, board, h =>
    let j := pivot on board
    let next := on ||| 2^j
    let blocked := ahead h j
    PhysicalScore.eitherCut board 18 || (decide (j < 90) && check fuel on (board ^^^ 2^j) h &&
      check fuel next (board ^^^ (board &&& blocked)) (insert h j))

theorem checked {s : Nat → Bool} (free : Free s 90) (fuel on board : Nat) (h : History)
    (held : Known s on) (support : Supports s board) (hist : Valid h s)
    (ok : check fuel on board h = true) : count s 45 45 ≤ 18 := by
  induction fuel generalizing on board h with
  | zero => exact PhysicalScore.either_sound free support ok
  | succ n ih =>
    let j := pivot on board
    change (PhysicalScore.eitherCut board 18 || (decide (j < 90) && check n on (board ^^^ 2^j) h &&
      check n (on ||| 2^j) (board ^^^ (board &&& ahead h j)) (insert h j))) = true at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with leaf | ⟨⟨inside,no⟩,yes⟩
    · exact PhysicalScore.either_sound free support leaf
    · cases chosen : s j with
      | false =>
        apply ih on (board ^^^ 2^j) h held _ hist no
        intro i hi hit
        have different : j ≠ i := by
          intro same
          subst i
          exact Bool.noConfusion (hit.symm.trans chosen)
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne different,support i hi hit] <;> decide
      | true =>
        have extended : Known s (on ||| 2^j) := by
          intro i hit
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
          rcases hit with old | same
          · exact held i old
          · subst i
            exact ⟨inside,chosen⟩
        apply ih _ _ (insert h j) extended _ (valid_insert hist inside chosen) yes
        intro i hi hit
        simp only [Nat.testBit_xor,Nat.testBit_and,support i hi hit,ahead_clear free hist inside chosen hi hit] <;> decide

def good (word : Nat) : Bool := check 45 word (permitted word) (fromWord word 45)

theorem good_sound {s : Nat → Bool} {word : Nat} (free : Free s 90) (held : Known s word)
    (ok : good word = true) : count s 45 45 ≤ 18 :=
  checked free 45 word (permitted word) (fromWord word 45) held
    (ImplicitTwelve.supported free held) (fromWord_valid held 45) ok

#print axioms good_sound
end Erdos142Interval90.ExactPhysicalRight
