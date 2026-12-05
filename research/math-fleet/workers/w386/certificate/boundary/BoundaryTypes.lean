import BoundaryData
namespace W386Boundary
abbrev Point := Fin 15
abbrev Model := Fin 48
abbrev Coloring := Point → Point → Point → Bool

def Packet (g : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

def Outcome (g : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false)

def pair (a b : Point) := b.val*(b.val-1)/2+a.val
def triple (a b c : Point) := c.val*(c.val-1)*(c.val-2)/6+pair a b
def yes (a b c : Point) := Data.signs (triple a b c)
def negWord (w : Nat) := (2^48-1) ^^^ w
def no (a b c : Point) := negWord (yes a b c)
def model (i : Model) : Coloring := fun a b c => (yes a b c).testBit i.val

def pos3 (a b : Point) := Data.cup3 (pair a b)
def pos4 (a b : Point) := Data.cup4 (pair a b)
def neg4 (a b : Point) := Data.cap4 (pair a b)
def neg5 (a b : Point) := Data.cap5 (pair a b)

def alternates (x y z : Nat) := (x &&& negWord y &&& z) ||| (negWord x &&& y &&& negWord z)
def packetBad (a b c d : Point) :=
  let x := yes a b c
  let y := yes a b d
  let z := yes a c d
  let w := yes b c d
  alternates x y z ||| alternates x y w ||| alternates x z w ||| alternates y z w

def pairBad (a b : Point) := (pos3 a b &&& neg5 a b) ||| (pos4 a b &&& neg4 a b)
def threeBad (a b c : Point) := yes a b c &&& negWord (pos3 a c)
def fourBad (a b c d : Point) := packetBad a b c d |||
  (yes a b c &&& yes b c d &&& negWord (pos4 a d)) |||
  (no a b c &&& no b c d &&& negWord (neg4 a d))
def fiveBad (a b c d e : Point) := (yes a b c &&& yes b c d &&& yes c d e) |||
  (no a b c &&& no b c d &&& no c d e &&& negWord (neg5 a e))
def sixBad (a b c d e f : Point) := no a b c &&& no b c d &&& no c d e &&& no d e f

theorem test_negWord (v : Nat) (i : Model) : (negWord v).testBit i = !(v.testBit i) := by
  rw [negWord, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [i.isLt]

end W386Boundary
