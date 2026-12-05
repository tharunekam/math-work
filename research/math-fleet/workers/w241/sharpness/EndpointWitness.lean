import Std

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W241EndpointWitness

def choices : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | _ :: _, 0 => [[]]
  | a :: xs, n + 1 => (choices xs n).map (a :: ·) ++ choices xs (n + 1)

def colorBits : Nat := 25840528328744420758084471680214380081687587978232116107069481394782843749887030183664797791548930318013233309323127349744516923266383056438301798896529855139258260

def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

/-- Increasing triples are ranked lexicographically in the 560-bit witness. -/
def color (a b c : Nat) : Bool :=
  let i := (choose3 16 - choose3 (16 - a)) +
    (choose2 (15 - a) - choose2 (16 - b)) + (c - b - 1)
  colorBits.testBit i

def triple : List Nat → Bool
  | [a, b, c] => color a b c
  | _ => false

def packet : List Nat → Bool
  | [a, b, c, d] =>
      let u := color a b c
      let v := color a b d
      let w := color a c d
      let x := color b c d
      ((u == v) && (v == w)) || ((u == v) && (w == x)) || ((v == w) && (w == x))
  | _ => false

def mono (bit : Bool) (s : List Nat) : Bool :=
  (choices s 3).all (fun t => triple t == bit)

def chain (bit : Bool) : List Nat → Bool
  | a :: b :: c :: xs => (color a b c == bit) && chain bit (b :: c :: xs)
  | _ => true

def points : List Nat := List.range 16

/-- A bit at index 16p+q records the existence of a chain from p to q. -/
def endpoints (bit : Bool) (size : Nat) : Nat :=
  (choices points size).foldl (fun mask s =>
    if chain bit s then mask ||| (1 <<< (16 * s.headD 0 + s.getLastD 0)) else mask) 0

private theorem skip {xs s : List Nat} (a : Nat) (h : s ∈ choices xs s.length) :
    s ∈ choices (a :: xs) s.length := by
  cases s with
  | nil => simp [choices]
  | cons x tail =>
    simp only [List.length_cons, choices, List.mem_append]
    exact Or.inr h

theorem choices_complete {xs s : List Nat} (h : s.Sublist xs) :
    s ∈ choices xs s.length := by
  induction h with
  | slnil => simp [choices]
  | cons a _ ih => exact skip a ih
  | cons_cons a _ ih =>
    simp only [List.length_cons, choices, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem sevenSigns :
    [color 6 7 8, color 7 8 9, color 6 7 9, color 6 8 9,
     color 3 4 5, color 10 11 12, color 7 9 10] =
    [true, false, true, true, false, true, false] := by decide +kernel

theorem packets : (choices points 4).all packet = true := by decide +kernel

theorem avoidsTrueFive : (choices points 5).any (mono true) = false := by decide +kernel

theorem hasFalseFive : mono false [11, 12, 13, 14, 15] = true := by decide +kernel

theorem avoidsFalseSix : (choices points 6).any (mono false) = false := by decide +kernel

theorem noJoinedFourFour : (endpoints false 4 &&& endpoints true 4) = 0 := by decide +kernel

theorem onlyJoinedFiveThree :
    (endpoints false 5 &&& endpoints true 3) = 1 <<< (16 * 3 + 15) := by decide +kernel

theorem explicitChains :
    chain false [3, 4, 5, 8, 15] = true ∧ chain true [3, 7, 15] = true := by decide +kernel

#print axioms choices_complete
#print axioms sevenSigns
#print axioms packets
#print axioms avoidsTrueFive
#print axioms hasFalseFive
#print axioms avoidsFalseSix
#print axioms noJoinedFourFour
#print axioms onlyJoinedFiveThree
#print axioms explicitChains
end W241EndpointWitness
