import Lean

/-! Finite certificates for fifteen labelled integer points and their oriented chains. -/

namespace W126Planar
abbrev Vertex := Fin 15
abbrev Points := Vertex → Int × Int

def det (p : Points) (a b c : Vertex) : Int :=
  let A := p a
  let B := p b
  let C := p c
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

def positive (p : Points) (a b c : Vertex) : Bool := decide (0 < det p a b c)

def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k+1) xs

theorem mem_choose_length {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    xs ∈ choose xs.length ys := by
  induction h with
  | slnil => simp [choose]
  | @cons xs ys x _ ih =>
    cases xs with
    | nil => simp [choose]
    | cons y rest => exact List.mem_append_right _ ih
  | cons_cons x h ih =>
    simp only [List.length_cons, choose, List.mem_append, List.mem_map]
    exact Or.inl ⟨_, ih, rfl⟩

def chain (g : Vertex → Vertex → Vertex → Bool) (color : Bool) : List Vertex → Bool
  | a :: b :: c :: rest => (g a b c == color) && chain g color (b :: c :: rest)
  | _ => true

def chainFree (p : Points) (color : Bool) (n : Nat) : Bool :=
  (choose n (List.finRange 15)).all (fun xs => !chain (positive p) color xs)

theorem no_chain {p : Points} {color : Bool} {n : Nat} (h : chainFree p color n = true)
    {xs : List Vertex} (hs : xs.Sublist (List.finRange 15)) (hn : xs.length = n) :
    chain (positive p) color xs = false := by
  have mem := mem_choose_length hs
  rw [hn] at mem
  have h' := List.all_eq_true.mp h xs mem
  simpa using h'

def packetRow (p : Points) : List Vertex → Bool
  | [a,b,c,d] =>
    let w := positive p a b c
    let x := positive p a b d
    let y := positive p a c d
    let z := positive p b c d
    ((w == x) && (x == y)) || ((w == x) && (y == z)) || ((x == y) && (y == z))
  | _ => false

def regularRow (p : Points) : List Vertex → Bool
  | [a,b,c] => decide (det p a b c ≠ 0)
  | _ => false

def reaches (p : Points) (color : Bool) (n : Nat) (a b : Vertex) : Bool :=
  let inner := (List.finRange 15).filter (fun x => a < x && x < b)
  (choose n inner).any (fun mid => chain (positive p) color (a :: mid ++ [b]))

def joinedFree (p : Points) : Bool :=
  (choose 2 (List.finRange 15)).all fun pt =>
    match pt with
    | [a,b] =>
      !((reaches p false 2 a b && reaches p true 2 a b) ||
        (reaches p false 3 a b && reaches p true 1 a b))
    | _ => false

def noCollinear (p : Points) : Bool := (choose 3 (List.finRange 15)).all (regularRow p)
def packets (p : Points) : Bool := (choose 4 (List.finRange 15)).all (packetRow p)


def negativeTriple (p : Points) : List Vertex → Bool
  | [a,b,c] => !positive p a b c
  | _ => false

def NegativeFive (p : Points) : Prop :=
  ∃ xs : List Vertex, xs.Sublist (List.finRange 15) ∧ xs.length = 5 ∧
    (choose 3 xs).all (negativeTriple p) = true

structure Realizes (p : Points) : Prop where
  ordered : (List.finRange 15).Pairwise (fun a b => (p a).1 < (p b).1)
  generalPosition : ∀ xs : List Vertex, xs.Sublist (List.finRange 15) → xs.length = 3 →
    regularRow p xs = true
  packet : ∀ xs : List Vertex, xs.Sublist (List.finRange 15) → xs.length = 4 →
    packetRow p xs = true
  noPositiveFive : ∀ xs : List Vertex, xs.Sublist (List.finRange 15) → xs.length = 5 →
    chain (positive p) true xs = false
  hasNegativeFive : NegativeFive p
  noNegativeSix : ∀ xs : List Vertex, xs.Sublist (List.finRange 15) → xs.length = 6 →
    chain (positive p) false xs = false
  noJoined : ∀ a b : Vertex, [a,b].Sublist (List.finRange 15) →
    ¬ ((reaches p false 2 a b = true ∧ reaches p true 2 a b = true) ∨
       (reaches p false 3 a b = true ∧ reaches p true 1 a b = true))

theorem everySubset {n : Nat} {f : List Vertex → Bool}
    (h : (choose n (List.finRange 15)).all f = true)
    {xs : List Vertex} (sub : xs.Sublist (List.finRange 15)) (len : xs.length = n) :
    f xs = true := by
  have mem := mem_choose_length sub
  rw [len] at mem
  exact List.all_eq_true.mp h xs mem

theorem realize {p : Points}
    (ordered : (List.finRange 15).Pairwise (fun a b => (p a).1 < (p b).1))
    (gen : noCollinear p = true) (pkt : packets p = true)
    (pos : chainFree p true 5 = true) (neg : NegativeFive p)
    (six : chainFree p false 6 = true) (joins : joinedFree p = true) : Realizes p := by
  refine ⟨ordered, fun xs sub len => ?_, fun xs sub len => ?_,
    fun xs sub len => no_chain pos sub len, neg, fun xs sub len => no_chain six sub len, ?_⟩
  · exact everySubset gen sub len
  · exact everySubset pkt sub len
  · intro a b sub
    have atPair := List.all_eq_true.mp joins [a,b] (mem_choose_length sub)
    intro configuration
    rcases configuration with ⟨first, second⟩ | ⟨first, second⟩ <;> simp [first, second] at atPair

def eraseIndex (hole v : Fin 16) : Vertex :=
  ⟨(if v < hole then v.val else v.val-1) % 15, Nat.mod_lt _ (by decide)⟩

def survivingSigns (p : Points) (hole : Fin 16) : Bool :=
  let correct (a b c : Fin 16) (bit : Bool) :=
    hole == a || hole == b || hole == c ||
      (positive p (eraseIndex hole a) (eraseIndex hole b) (eraseIndex hole c) == bit)
  correct 6 7 8 true && correct 7 8 9 false && correct 6 7 9 true &&
  correct 6 8 9 true && correct 3 4 5 false && correct 10 11 12 true && correct 7 9 10 true

end W126Planar
