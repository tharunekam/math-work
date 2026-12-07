def Clause.maskedCut (a b : Clause) (m : Nat) : Clause :=
  if m &&& (m - 1) = 0 then
    ⟨(a.pos ^^^ m) ||| b.pos, a.neg ||| (b.neg ^^^ m)⟩
  else a

theorem Clause.holds_maskedCut {a b : Clause} {v} (m : Nat)
    (ha : a.Holds v) (hb : b.Holds v) : (a.maskedCut b m).Holds v := by
  unfold maskedCut
  split
  next hs =>
    by_cases hz : m = 0
    · subst m
      simpa [both] using (holds_both_left b ha)
    · obtain ⟨p, hp⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mp hs
      simpa only [hp, cut] using (holds_cut p ha hb)
  next => exact ha

def Clause.resolve (a b : Clause) : Clause :=
  if a.pos &&& b.neg = 0 then b.maskedCut a (b.pos &&& a.neg)
  else a.maskedCut b (a.pos &&& b.neg)

theorem Clause.holds_resolve {a b : Clause} {v} (ha : a.Holds v) (hb : b.Holds v) :
    (a.resolve b).Holds v := by
  unfold resolve
  split
  · exact holds_maskedCut _ hb ha
  · exact holds_maskedCut _ ha hb

