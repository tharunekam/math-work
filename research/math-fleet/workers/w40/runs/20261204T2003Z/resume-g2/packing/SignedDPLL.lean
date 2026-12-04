import Init

namespace W40SignedDPLL

/-- Zero marks a conflict leaf. For nonzero codes the low bit gives sign and the
remaining bits give the original DIMACS variable. Depth selects the prefix code. -/
def check {C S : Type} (next : Nat → C → Option (Nat × C))
    (assign : S → Nat → Bool → S) (close : S → Option S) : Nat → Nat → C → S → Option C
  | 0, _, _, _ => none
  | n + 1, depth, cursor, state =>
    match next depth cursor with
    | none => none
    | some (code, tail) =>
      match close state with
      | none => if code = 0 then some tail else none
      | some t =>
        if code = 0 then none else
        let first := code % 2 == 0
        let varId := code / 2
        match check next assign close n (depth+1) tail (assign t varId first) with
        | none => none
        | some right => check next assign close n (depth+1) right (assign t varId (!first))

/-- Successful replay refutes every model preserved by assignment and closure.
This applies to arbitrary token decoders, including ones supplied with malformed data. -/
theorem check_sound {C S : Type} (next : Nat → C → Option (Nat × C))
    (assign : S → Nat → Bool → S) (close : S → Option S)
    (v : Nat → Bool) (Models : S → Prop)
    (aSound : ∀ s i b, Models s → v i = b → Models (assign s i b))
    (cSound : ∀ s, Models s → ∃ t, close s = some t ∧ Models t) :
    ∀ n d q s r, check next assign close n d q s = some r → Models s → False := by
  intro n
  induction n with
  | zero => intro d q s r h; simp [check] at h
  | succ n ih =>
    intro d q s r h hm
    obtain ⟨t, hc, mt⟩ := cSound s hm
    cases hn : next d q with
    | none => simp [check, hn] at h
    | some z =>
      obtain ⟨code, tail⟩ := z
      by_cases hz : code = 0
      · simp [check, hn, hc, hz] at h
      · let i := code / 2
        let b := code % 2 == 0
        have h' :
            (match check next assign close n (d+1) tail (assign t i b) with
             | none => none
             | some right => check next assign close n (d+1) right (assign t i (!b))) = some r := by
          simpa only [check, hn, hc, if_neg hz] using h
        cases hl : check next assign close n (d+1) tail (assign t i b) with
        | none => simp only [hl, reduceCtorEq] at h'
        | some right =>
          have hr : check next assign close n (d+1) right (assign t i (!b)) = some r := by
            simpa only [hl] using h'
          by_cases hval : v i = b
          · exact ih (d+1) tail _ right hl (aSound t i b mt hval)
          · exact ih (d+1) right _ r hr (aSound t i (!b) mt (Bool.eq_not_of_ne hval))

end W40SignedDPLL
