import Init
namespace W386Resolution

structure Clause where
  pos : Nat
  neg : Nat
deriving DecidableEq, Repr, Inhabited

def Sat (v : Nat → Prop) (c : Clause) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i) ∨ (c.neg.testBit i = true ∧ ¬ v i)

def top : Clause := ⟨1,1⟩
def bottom : Clause := ⟨0,0⟩

theorem sat_top (v : Nat → Prop) : Sat v top := by
  by_cases h : v 0
  · exact ⟨0,Or.inl ⟨by decide,h⟩⟩
  · exact ⟨0,Or.inr ⟨by decide,h⟩⟩

theorem not_sat_bottom (v : Nat → Prop) : ¬ Sat v bottom := by
  rintro ⟨i,⟨e,_⟩ | ⟨e,_⟩⟩ <;> simp [bottom] at e

def pivot (a b : Clause) (k : Nat) : Clause :=
  ⟨(a.pos ^^^ (1 <<< k)) ||| b.pos, a.neg ||| (b.neg ^^^ (1 <<< k))⟩

theorem sat_pivot {v : Nat → Prop} {a b : Clause} (ha : Sat v a) (hb : Sat v b) (k : Nat) :
    Sat v (pivot a b k) := by
  by_cases vk : v k
  · rcases hb with ⟨i,⟨h,vi⟩ | ⟨h,vi⟩⟩
    · exact ⟨i,Or.inl ⟨by simp [pivot,Nat.testBit_or,h],vi⟩⟩
    · have different : k ≠ i := fun e => vi (e ▸ vk)
      exact ⟨i,Or.inr ⟨by simp [pivot,Nat.testBit_or,Nat.testBit_xor,Nat.one_shiftLeft,different,h],vi⟩⟩
  · rcases ha with ⟨i,⟨h,vi⟩ | ⟨h,vi⟩⟩
    · have different : k ≠ i := fun e => vk (e ▸ vi)
      exact ⟨i,Or.inl ⟨by simp [pivot,Nat.testBit_or,Nat.testBit_xor,Nat.one_shiftLeft,different,h],vi⟩⟩
    · exact ⟨i,Or.inr ⟨by simp [pivot,Nat.testBit_or,h],vi⟩⟩

def resolve (a b : Clause) : Clause :=
  let x := a.pos &&& b.neg
  if x != 0 then pivot a b x.log2 else
    let y := b.pos &&& a.neg
    if y != 0 then pivot b a y.log2 else a

theorem sat_resolve {v : Nat → Prop} {a b : Clause} (ha : Sat v a) (hb : Sat v b) :
    Sat v (resolve a b) := by
  unfold resolve
  dsimp only
  split
  · exact sat_pivot ha hb _
  · split
    · exact sat_pivot hb ha _
    · exact ha

structure Input where
  count : Nat
  base : Nat → Clause
  hints : Nat → List Nat

def read (s : Input) (m : Array Clause) (i : Nat) : Clause :=
  if i < s.count then s.base i else
    let j := i - s.count
    if h : j < m.size then m[j] else top

def Good (v : Nat → Prop) (m : Array Clause) := ∀ i (hi : i < m.size), Sat v m[i]

theorem read_good {v : Nat → Prop} {s : Input} (b : ∀ i, i < s.count → Sat v (s.base i))
    {m : Array Clause} (g : Good v m) (i : Nat) : Sat v (read s m i) := by
  unfold read
  split
  · exact b i (by assumption)
  · dsimp only
    split
    · exact g _ (by assumption)
    · exact sat_top _

def derive (s : Input) (m : Array Clause) : List Nat → Clause
  | [] => top
  | first::rest => rest.foldl (fun a i => resolve a (read s m i)) (read s m first)

theorem derive_good {v : Nat → Prop} {s : Input} (b : ∀ i, i < s.count → Sat v (s.base i))
    {m : Array Clause} (g : Good v m) (hints : List Nat) : Sat v (derive s m hints) := by
  cases hints with
  | nil => exact sat_top _
  | cons first rest =>
    have fold (l : List Nat) (a : Clause) (ha : Sat v a) :
        Sat v (l.foldl (fun z i => resolve z (read s m i)) a) := by
      induction l generalizing a with
      | nil => exact ha
      | cons i tail ih => exact ih _ (sat_resolve ha (read_good b g i))
    exact fold _ _ (read_good b g first)

theorem push_good {v : Nat → Prop} {m : Array Clause} {a : Clause}
    (g : Good v m) (h : Sat v a) : Good v (m.push a) := by
  intro i hi
  rw [Array.getElem_push]
  split
  · exact g _ (by assumption)
  · exact h

def run (s : Input) : Nat → Nat → Array Clause → Array Clause
  | 0, _, m => m
  | n+1, i, m => run s n (i+1) (m.push (derive s m (s.hints i)))

theorem run_good {v : Nat → Prop} {s : Input} (b : ∀ i, i < s.count → Sat v (s.base i))
    (n start : Nat) (m : Array Clause) (g : Good v m) : Good v (run s n start m) := by
  induction n generalizing start m with
  | zero => exact g
  | succ _ ih => exact ih _ _ (push_good g (derive_good b g _))

def finish (s : Input) (n last : Nat) : Clause := read s (run s n 0 #[]) last

theorem refute (s : Input) (n last : Nat) (e : finish s n last = bottom)
    (v : Nat → Prop) (b : ∀ i, i < s.count → Sat v (s.base i)) : False := by
  have empty : Good v #[] := by intro i hi; simp at hi
  have good : Sat v (finish s n last) := read_good b (run_good b n 0 #[] empty) last
  exact not_sat_bottom v (e ▸ good)

end W386Resolution
#print axioms W386Resolution.refute

