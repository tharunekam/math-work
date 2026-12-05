import LaneIteration

namespace Green14Packed.Sweep.Iteration

/-- Concatenate two strings of lane bits, masking the lower block to its specified width. -/
def catWords (width low high : Nat) : Nat :=
  (low &&& lowMask width) ||| (high <<< width)

theorem catWords_low {i w : Nat} (h : i < w) (lo hi : Nat) :
    (catWords w lo hi).testBit i = lo.testBit i := by
  simp [catWords, lowMask, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, h, Nat.not_le.mpr h]

theorem catWords_high (i w lo hi : Nat) :
    (catWords w lo hi).testBit (w+i) = hi.testBit i := by
  have le : w ≤ w+i := by omega
  have nl : ¬ w+i < w := by omega
  simp [catWords, lowMask, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, le, nl]

inductive Shape where
  | leaf
  | split (point : Fin 218) (red blue : Shape)

def Shape.width : Shape → Nat
  | .leaf => 1
  | .split _ t f => t.width + f.width

def Shape.rank (c : Nat → Bool) : Shape → Nat
  | .leaf => 0
  | .split p t f => if c p.val then t.rank c else t.width + f.rank c

theorem Shape.rank_lt (c : Nat → Bool) (tree : Shape) : tree.rank c < tree.width := by
  induction tree with
  | leaf => decide
  | split p t f ht hf =>
    cases h : c p.val <;> simp [rank,width,h] <;> omega

def remember (p q : Nat) (wanted chosen old : Bool) : Bool :=
  old || (decide (q=p) && decide (wanted=chosen))

theorem remember_sound {c : Nat → Bool} {p q : Nat} {wanted chosen old : Bool}
    (before : old = true → c q = wanted) (he : c p = chosen)
    (hit : remember p q wanted chosen old = true) : c q = wanted := by
  simp only [remember, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
  rcases hit with prev | ⟨same, color⟩
  · exact before prev
  · exact same ▸ color ▸ he

def Shape.word (q : Nat) (v : Bool) : Shape → Bool → Nat
  | .leaf, seed => if seed then 1 else 0
  | .split p t f, seed =>
    catWords t.width (t.word q v (remember p.val q v true seed))
      (f.word q v (remember p.val q v false seed))

theorem Shape.word_sound {c : Nat → Bool} (q : Nat) (v : Bool) (tree : Shape)
    (seed : Bool) (before : seed = true → c q = v)
    (hit : (tree.word q v seed).testBit (tree.rank c) = true) : c q = v := by
  induction tree generalizing seed with
  | leaf =>
    cases h : seed with
    | false => simp [word,rank,h] at hit
    | true => exact before h
  | split p t f it ifa =>
    cases h : c p.val with
    | true =>
      simp only [word,rank,h,if_true,catWords_low (t.rank_lt c)] at hit
      exact it _ (remember_sound before h) hit
    | false =>
      simp only [word,rank,h, Bool.false_eq_true,if_false,catWords_high] at hit
      exact ifa _ (remember_sound before h) hit

def packRows (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, rows => catWords w (rows 0) (packRows w n (fun i => rows (i+1)))

theorem packRows_bit {w l : Nat} (hl : l < w) (n p : Nat) (h : p < n) (rows : Nat → Nat) :
    (packRows w n rows).testBit (p*w+l) = (rows p).testBit l := by
  induction n generalizing p rows with
  | zero => omega
  | succ n ih =>
    cases p with
    | zero => simpa only [packRows, Nat.zero_mul,Nat.zero_add] using catWords_low hl (rows 0) _
    | succ p =>
      have index : (p+1)*w+l = w+(p*w+l) := by simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [packRows,index,catWords_high]
      exact ih p (by omega) (fun i => rows (i+1))

def Shape.packed (tree : Shape) (s : State) : State :=
  let w := tree.width
  let r := packRows w 218 (fun p => tree.word p true (s.red.testBit p))
  let b := packRows w 218 (fun p => tree.word p false (s.blue.testBit p))
  ⟨r &&& lowMask (218*w), b &&& lowMask (218*w), lowMask (1*w)⟩

theorem Shape.packed_realizes {c : Nat → Bool} (tree : Shape) (s : State) (real : Realizes 1 0 c s) :
    Realizes tree.width (tree.rank c) c (tree.packed s) := by
  let w := tree.width
  let l := tree.rank c
  have hl : l < w := tree.rank_lt c
  let r := packRows w 218 (fun p => tree.word p true (s.red.testBit p))
  let b := packRows w 218 (fun p => tree.word p false (s.blue.testBit p))
  have good : LaneCompatible w l c r b := by
    intro p hp
    constructor
    · intro hit
      have hrow := (packRows_bit hl 218 p hp (fun q => tree.word q true (s.red.testBit q))).symm.trans hit
      exact tree.word_sound p true _ (fun h => (real.1 p (by simpa using h)).2) hrow
    · intro hit
      have hrow := (packRows_bit hl 218 p hp (fun q => tree.word q false (s.blue.testBit q))).symm.trans hit
      exact tree.word_sound p false _ (fun h => (real.2.1 p (by simpa using h)).2) hrow
  obtain ⟨hr,hb⟩ := clip_planes hl good
  exact ⟨hr,hb,by simpa [packed,w,l] using lowMask_lane hl 0 1⟩

#print axioms Shape.packed_realizes

end Green14Packed.Sweep.Iteration
