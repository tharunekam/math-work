import ExplicitWitness

namespace Green14Direct

structure AffineMarks where
  mirror : Nat
  twice : Nat
  evens : Nat
  odds : Nat
  blue : Nat

def tracks (c : Nat → Bool) (bits : Nat) (coords : Nat → Nat → Prop) : Prop :=
  ∀ i, bits.testBit i = true → ∃ a, a < 218 ∧ c a = true ∧ coords a i

structure AffineMarks.Valid (s : AffineMarks) (c : Nat → Bool) : Prop where
  mirror : tracks c s.mirror fun a i => a+i=218
  twice : tracks c s.twice fun a i => 2*a=i
  evens : tracks c s.evens fun a i => 2*i=a
  odds : tracks c s.odds fun a i => 2*i+1=a
  blue : ∀ q, q<218 → s.blue.testBit q=true → c q=false

private theorem newTrack {c : Nat → Bool} {bits : Nat} {coords : Nat → Nat → Prop}
    (old : tracks c bits coords) {p j : Nat} (bound : p<218) (red : c p=true)
    (index : coords p j) : tracks c (bits ||| (2^j)) coords := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with previous | fresh
  · exact old i previous
  · have same : j=i := by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using fresh
    exact ⟨p,bound,red,same ▸ index⟩

private theorem increasingImpossible {c : Nat → Bool} (nr : NoRedTriples c)
    {a m z : Nat} (bound : z<218) (mid : a+z=2*m) (ordered : a<z)
    (first : c a=true) (middle : c m=true) (last : c z=true) : False := by
  have d : a+(m-a)=m := by omega
  have e : a+2*(m-a)=z := by omega
  have veto := nr a (m-a) (by omega) (by omega)
  rw [d,e] at veto
  exact veto ⟨first,middle,last⟩

private theorem midImpossible {c : Nat → Bool} (nr : NoRedTriples c)
    {a m z : Nat} (ha : a<218) (hz : z<218) (mid : a+z=2*m) (distinct : a≠z)
    (first : c a=true) (middle : c m=true) (last : c z=true) : False := by
  by_cases ordered : a<z
  · exact increasingImpossible nr hz mid ordered first middle last
  · exact increasingImpossible nr ha (by omega) (by omega) last middle first

def affineBlue (s : AffineMarks) (p : Nat) : Nat :=
  let mid := (if p%2=0 then s.evens else s.odds) <<< (p/2+p%2)
  let ends := ((s.mirror <<< (2*p)) >>> 218) ||| (s.twice >>> p)
  (ends ||| mid) &&& ((2^218-1) ^^^ (2^p))

theorem affineBlue_sound {c : Nat → Bool} (nr : NoRedTriples c)
    {s : AffineMarks} (good : s.Valid c) {p q : Nat} (hp : p<218)
    (red : c p=true) (hq : q<218) (flag : (affineBlue s p).testBit q=true) : c q=false := by
  simp only [affineBlue,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,decide_eq_true_eq] at flag
  obtain ⟨hit,safe⟩ := flag
  have neq : q≠p := by
    intro same
    subst q
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,hp] at safe
  cases color : c q with
  | false => rfl
  | true =>
    apply False.elim
    rcases hit with (⟨enough,reflected⟩ | doubled) | ⟨enough,half⟩
    · obtain ⟨a,ha,ar,eq⟩ := good.mirror _ reflected
      exact midImpossible nr ha hq (by omega) (by omega) ar red color
    · obtain ⟨a,ha,ar,eq⟩ := good.twice _ doubled
      exact midImpossible nr hp hq (by omega) (by omega) red ar color
    · by_cases even : p%2=0
      · rw [if_pos even] at half
        obtain ⟨a,ha,ar,eq⟩ := good.evens _ half
        exact midImpossible nr hp ha (by omega) (by omega) red color ar
      · rw [if_neg even] at half
        obtain ⟨a,ha,ar,eq⟩ := good.odds _ half
        exact midImpossible nr hp ha (by omega) (by omega) red color ar

def affineRed (s : AffineMarks) (p : Nat) : AffineMarks :=
  ⟨s.mirror ||| (2^(218-p)),s.twice ||| (2^(2*p)),
   if p%2=0 then s.evens ||| (2^(p/2)) else s.evens,
   if p%2=0 then s.odds else s.odds ||| (2^(p/2)),
   s.blue ||| affineBlue s p⟩

theorem affineRed_valid {c : Nat → Bool} (nr : NoRedTriples c)
    {s : AffineMarks} (good : s.Valid c) {p : Nat} (hp : p<218)
    (red : c p=true) : (affineRed s p).Valid c := by
  constructor
  · exact newTrack good.mirror hp red (by dsimp; omega)
  · exact newTrack good.twice hp red rfl
  · change tracks c (if p%2=0 then _ else _) _
    split
    · exact newTrack good.evens hp red (by dsimp; omega)
    · exact good.evens
  · change tracks c (if p%2=0 then _ else _) _
    split
    · exact good.odds
    · exact newTrack good.odds hp red (by dsimp; omega)
  · intro q hq hit
    change (s.blue ||| affineBlue s p).testBit q=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (good.blue q hq) (affineBlue_sound nr good hp red hq)

#print axioms affineRed_valid
end Green14Direct
