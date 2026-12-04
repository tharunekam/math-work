import Init

namespace W40RadixBoard
abbrev Lit := Nat × Bool

/-- A leaf retains the full literal, so even a key outside the 12-bit range is safe. -/
inductive Slots (α : Type) where
  | empty
  | value (x : α)
  | fork (left right : Slots α)
  deriving Inhabited

def Slots.get (fallback : α) : Nat → Nat → Slots α → α
  | _, _, .value x => x
  | n+1, k, .fork l r => if k % 2 = 0 then get fallback n (k/2) l else get fallback n (k/2) r
  | _, _, _ => fallback

def Slots.put : Nat → Nat → α → Slots α → Slots α
  | 0, _, x, _ => .value x
  | n+1, k, x, t =>
    let (l,r) := match t with | .fork a b => (a,b) | _ => (.empty,.empty)
    if k % 2 = 0 then .fork (put n (k/2) x l) r else .fork l (put n (k/2) x r)

def Slots.All (P : α → Prop) : Slots α → Prop
  | .empty => True
  | .value x => P x
  | .fork l r => l.All P ∧ r.All P

theorem Slots.get_all {P : α → Prop} {z : α} (hz : P z) (n k : Nat) (t : Slots α)
    (ht : t.All P) : P (t.get z n k) := by
  induction n generalizing k t with
  | zero => cases t <;> first | exact hz | exact ht
  | succ n ih =>
    cases t with
    | empty => exact hz
    | value _ => exact ht
    | fork l r =>
      simp only [get]
      split
      · exact ih _ l ht.1
      · exact ih _ r ht.2

theorem Slots.put_all {P : α → Prop} {x : α} (hx : P x) (n k : Nat) (t : Slots α)
    (ht : t.All P) : (t.put n k x).All P := by
  induction n generalizing k t with
  | zero => exact hx
  | succ n ih =>
    cases t with
    | empty | value =>
      simp only [put]
      split
      · exact ⟨ih _ .empty trivial, trivial⟩
      · exact ⟨trivial, ih _ .empty trivial⟩
    | fork l r =>
      simp only [put]
      split
      · exact ⟨ih _ l ht.1, ht.2⟩
      · exact ⟨ht.1, ih _ r ht.2⟩

abbrev Board := Slots (Lit × Nat)
def key (l : Lit) := 2*l.1 + if l.2 then 1 else 0
def neg (l : Lit) : Lit := (l.1, !l.2)
def col (a : Board) (l : Lit) : Nat :=
  let entry := a.get ((0,false),0) 12 (key l)
  if entry.1 == l then entry.2 else 0

def Good (v : Nat → Bool) (row : Nat) (a : Board) : Prop :=
  a.All fun e => e.2.testBit row = true → v e.1.1 = e.1.2

theorem col_good {v : Nat → Bool} {r : Nat} {a : Board} (hg : Good v r a) (l : Lit)
    (hb : (col a l).testBit r = true) : v l.1 = l.2 := by
  let e := a.get ((0,false),0) 12 (key l)
  have h := Slots.get_all (P := fun z : Lit × Nat => z.2.testBit r = true → v z.1.1 = z.1.2)
    (z := ((0,false),0)) (by simp) 12 (key l) a hg
  change (if e.1 == l then e.2 else 0).testBit r = true at hb
  split at hb
  next he =>
    have he' : e.1 = l := eq_of_beq he
    exact he' ▸ h hb
  next => simp at hb

def put (a : Board) (l : Lit) (rows : Nat) : Board :=
  if rows = 0 then a else
  let old := col a l
  let both := old ||| rows
  if both = old then a else a.put 12 (key l) (l, both)

theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (hr : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  unfold put
  split
  · exact hg
  · dsimp only
    split
    · exact hg
    · apply Slots.put_all (n := 12) (ht := hg)
      intro h
      change ((col a l ||| rows).testBit row) = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (col_good hg l) hr
end W40RadixBoard
