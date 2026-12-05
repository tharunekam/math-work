import Init

/-! Checked four-coordinate coverage using bits for the last offset. -/

namespace Green17Packed

structure Box where
  x : Nat
  y : Nat
  z : Nat
  w : Nat

def covers (boxes : List Box) (a b c : Nat) : Nat :=
  boxes.foldr (fun t acc =>
    if t.x.testBit a && t.y.testBit b && t.z.testBit c then t.w ||| acc else acc) 0

theorem cover_sound {boxes : List Box} {a b c e : Nat}
    (h : (covers boxes a b c).testBit e = true) :
    ∃ t ∈ boxes, t.x.testBit a = true ∧ t.y.testBit b = true ∧
      t.z.testBit c = true ∧ t.w.testBit e = true := by
  induction boxes with
  | nil => simp [covers] at h
  | cons t ts ih =>
    change (if t.x.testBit a && t.y.testBit b && t.z.testBit c then
      t.w ||| covers ts a b c else covers ts a b c).testBit e = true at h
    split at h
    next mask =>
      simp only [Bool.and_eq_true] at mask
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with here | rest
      · exact ⟨t, .head _, mask.1.1, mask.1.2, mask.2, here⟩
      · obtain ⟨u,hu,hits⟩ := ih rest
        exact ⟨u, .tail _ hu, hits⟩
    next =>
      obtain ⟨u,hu,hits⟩ := ih h
      exact ⟨u, .tail _ hu, hits⟩

def point (v : Nat) := if 51 ≤ v ∧ v < 68 then 2^(v-51) else 0

theorem point_sound (v e : Nat) (h : (point v).testBit e = true) : 51+e = v := by
  unfold point at h
  split at h
  next h₁ => simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h; omega
  next => simp at h

def triple (a b c : Nat) :=
  let y := 17+b
  let z := 34+c
  if a+z = 2*y then 131071 else point (2*y-a) ||| point (2*z-a) ||| point (2*z-y)

theorem triple_sound (a b c e : Fin 17) (h : (triple a.val b.val c.val).testBit e.val = true) :
    a.val+(34+c.val) = 2*(17+b.val) ∨
    a.val+(51+e.val) = 2*(17+b.val) ∨
    a.val+(51+e.val) = 2*(34+c.val) ∨
    (17+b.val)+(51+e.val) = 2*(34+c.val) := by
  dsimp [triple] at h
  split at h
  next he => exact Or.inl he
  next =>
    simp only [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> have := point_sound _ _ h <;> omega

def all17 (f : Nat → Bool) : Bool := (List.range 17).all f
theorem all17_spec (f : Nat → Bool) (h : all17 f = true)
    (i : Fin 17) : f i.val = true :=
  (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)

private theorem full : ∀ e : Fin 17, (131071 : Nat).testBit e.val = true := by decide +kernel

theorem alternatives (boxes : List Box) (a b c e : Fin 17)
    (check : triple a.val b.val c.val ||| covers boxes a.val b.val c.val = 131071) :
    (triple a.val b.val c.val).testBit e.val = true ∨
    ∃ t ∈ boxes, t.x.testBit a.val = true ∧ t.y.testBit b.val = true ∧
       t.z.testBit c.val = true ∧ t.w.testBit e.val = true := by
  have hit := full e
  rw [← check, Nat.testBit_or, Bool.or_eq_true] at hit
  exact hit.imp_right cover_sound

end Green17Packed
