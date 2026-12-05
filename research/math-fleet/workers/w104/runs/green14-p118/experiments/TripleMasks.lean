import RowExclusions

namespace Green14Packed.Sweep.RowExclusions

private abbrev OrderedAP (a b e : Nat) : Prop :=
  a < b ∧ e < 218 ∧ a+e=2*b

private abbrev Three (p x q : Nat) : Prop :=
  OrderedAP p x q ∨ OrderedAP p q x ∨ OrderedAP x p q ∨
  OrderedAP x q p ∨ OrderedAP q p x ∨ OrderedAP q x p

private theorem ordered_excludes {c : Nat → Bool} (nr : NoRedTriples c)
    {a b e : Nat} (h : OrderedAP a b e) (ra : c a = true)
    (rb : c b = true) (re : c e = true) : False := by
  obtain ⟨ab,below,sum⟩ := h
  have mid : a + (b-a) = b := by omega
  have last : a + 2*(b-a) = e := by omega
  have cut := nr a (b-a) (by omega) (by omega)
  rw [mid,last] at cut
  exact cut ⟨ra,rb,re⟩

private theorem any_order_excludes {c : Nat → Bool} (nr : NoRedTriples c)
    {p x q : Nat} (h : Three p x q) : TripleExcluded c p x q := by
  intro hp hx hq
  rcases h with a|a|a|a|a|a
  · exact ordered_excludes nr a hp hx hq
  · exact ordered_excludes nr a hp hq hx
  · exact ordered_excludes nr a hx hp hq
  · exact ordered_excludes nr a hx hq hp
  · exact ordered_excludes nr a hq hp hx
  · exact ordered_excludes nr a hq hx hp

private def maskCandidates (p x : Nat) : List Nat → Nat
  | [] => 0
  | q::qs =>
    if Three p x q then (1 <<< q) ||| maskCandidates p x qs
    else maskCandidates p x qs

private theorem candidates_sound {p x q : Nat} (xs : List Nat)
    (flag : (maskCandidates p x xs).testBit q = true) : Three p x q := by
  induction xs with
  | nil => simp [maskCandidates] at flag
  | cons r rs ih =>
    by_cases permitted : Three p x r
    · simp only [maskCandidates, permitted, if_true, Nat.testBit_or, Bool.or_eq_true] at flag
      rcases flag with first | rest
      · have same : r=q := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using first
        simpa [←same] using permitted
      · exact ih rest
    · simp only [maskCandidates, permitted, if_false] at flag
      exact ih flag

def geometricThirds (p x : Nat) : Nat :=
  maskCandidates p x [2*p-x,2*x-p,(p+x)/2]

theorem geometricThirds_sound {c : Nat → Bool} (nr : NoRedTriples c)
    (p x q : Nat) (mark : (geometricThirds p x).testBit q = true) : TripleExcluded c p x q :=
  any_order_excludes nr (candidates_sound _ mark)

def fixRed (graph : Nat → Nat) (x p : Nat) : Nat := graph p ||| geometricThirds p x

theorem fixRed_sound {c : Nat → Bool} (nr : NoRedTriples c)
    {graph : Nat → Nat} (edgeOK : ∀ p q, (graph p).testBit q = true → Incompatible c p q)
    {x : Nat} (red : c x = true) (p q : Nat) (h : (fixRed graph x p).testBit q = true) :
    Incompatible c p q := by
  rw [fixRed, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with old | new
  · exact edgeOK p q old
  · intro hp hq
    exact geometricThirds_sound nr p x q new hp red hq

#print axioms geometricThirds_sound
#print axioms fixRed_sound
end Green14Packed.Sweep.RowExclusions
