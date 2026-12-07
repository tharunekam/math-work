import Init

namespace E19MatchTwo

/-- Walk the sorted triangle codes. Only geometrically legal candidates consume
a certificate token. Reject leftover and missing records. -/
def walk (need : Nat → Bool) (accept : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], ws => ws.isEmpty
  | t :: ts, ws =>
    if need t then
      match ws with
      | [] => false
      | w :: rest => accept t w && walk need accept ts rest
    else walk need accept ts ws

theorem walk_hit (need : Nat → Bool) (accept : Nat → Nat → Bool) (ts ws : List Nat)
    (h : walk need accept ts ws = true) (t : Nat) (hm : t ∈ ts) (hn : need t = true) :
    ∃ w, accept t w = true := by
  induction ts generalizing ws t with
  | nil => simp at hm
  | cons a xs ih =>
    cases ha : need a with
    | false =>
      have htail : walk need accept xs ws = true := by simpa [walk,ha] using h
      rcases List.mem_cons.mp hm with eq | member
      · subst t
        simp only [ha, Bool.false_eq_true] at hn
      · exact ih ws htail t member hn
    | true =>
      cases ws with
      | nil => simp [walk,ha] at h
      | cons w rest =>
        have both : accept a w = true ∧ walk need accept xs rest = true := by
          simpa [walk,ha] using h
        rcases List.mem_cons.mp hm with eq | member
        · subst t
          exact ⟨w,both.1⟩
        · exact ih rest both.2 t member hn

end E19MatchTwo
