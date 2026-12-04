/- Finite subtrees of the archived branching certificate. Each leaf replays its
original bounded search, and each internal node replays the original split
or the row calculation that forces a red point. -/
private inductive Certificate where
  | terminal (index : Nat)
  | branch (point : Nat) (red blue : Certificate)
  | forced (start step point : Nat) (next : Certificate)
  | conflict (start step : Nat)

private def validates (checkLeaf : State → Nat → Bool) : Certificate → State → Bool
  | .terminal i, s => checkLeaf s i
  | .branch p left right, s =>
      validates checkLeaf left (choose s p) && validates checkLeaf right (erase s p)
  | .forced a d p next, s =>
      decide (rawAction s (some (a,d)) 0 false = .forced a d p) &&
        validates checkLeaf next (choose s p)
  | .conflict a d, s => decide (rawAction s (some (a,d)) 0 false = .conflict a d)

private theorem validates_sound (checkLeaf : State → Nat → Bool)
    (leafSound : ∀ s i, checkLeaf s i = true → Closed s)
    (cert : Certificate) (s : State) (ok : validates checkLeaf cert s = true) : Closed s := by
  induction cert generalizing s with
  | terminal i => exact leafSound s i ok
  | branch p left right ihLeft ihRight =>
      simp only [validates, Bool.and_eq_true] at ok
      exact splitClosed s p (ihLeft (choose s p) ok.1) (ihRight (erase s p) ok.2)
  | forced a d p next ih =>
      simp only [validates, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact forceClosed s a d p ok.1 (ih (choose s p) ok.2)
  | conflict a d =>
      simp only [validates, decide_eq_true_eq] at ok
      exact conflictClosed s a d ok

/- Each low two-bit tag identifies the node. Leaves carry 32-bit heap indices.
Branch points and row starts fit in eight bits, and row steps fit in four bits.
The checked prefix format consumes a left subtree before its right sibling. -/
private def unpack : Nat → Nat → Option (Certificate × Nat)
  | 0, _ => none
  | fuel + 1, bits =>
      match bits % 4 with
      | 0 => some (.terminal ((bits >>> 2) % 4294967296), bits >>> 34)
      | 1 => do
          let (left, rest) ← unpack fuel (bits >>> 10)
          let (right, rest) ← unpack fuel rest
          return (.branch ((bits >>> 2) % 256) left right, rest)
      | 2 => do
          let (next, rest) ← unpack fuel (bits >>> 22)
          return (.forced ((bits >>> 2) % 256) ((bits >>> 10) % 16)
            ((bits >>> 14) % 256) next, rest)
      | _ => some (.conflict ((bits >>> 2) % 256) ((bits >>> 10) % 16), bits >>> 14)

private def validatesPacked (checkLeaf : State → Nat → Bool) (fuel bits : Nat) (s : State) : Bool :=
  match unpack fuel bits with
  | some (cert, 0) => validates checkLeaf cert s
  | _ => false

private theorem validatesPacked_sound (checkLeaf : State → Nat → Bool)
    (leafSound : ∀ s i, checkLeaf s i = true → Closed s)
    (fuel bits : Nat) (s : State) (ok : validatesPacked checkLeaf fuel bits s = true) : Closed s := by
  cases h : unpack fuel bits with
  | none => simp [validatesPacked, h] at ok
  | some pair =>
      rcases pair with ⟨cert, rest⟩
      cases rest with
      | zero => exact validates_sound checkLeaf leafSound cert s (by simpa [validatesPacked, h] using ok)
      | succ k => simp [validatesPacked, h] at ok
