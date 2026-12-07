import TernarySignedDegree

namespace W102.BareCubic323
open W102.TernarySignedDegree

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

inductive Coordinate where | a | b | c | d | e | f | g
  deriving DecidableEq

abbrev Point := V Coordinate

def v7 (a b c d e f g : T) : Point
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f
  | .g => g

def origin : Point := fun _ => 0
def vertical : Point := v7 1 0 0 0 0 0 0
def axis (i : Coordinate) (a : T) : Point := fun j => if i=j then a else 0

structure Additive (L : Point → T) : Prop where
  zeroEq : L origin=0
  plusEq : ∀ u v, L (plus u v)=L u+L v
  negEq : ∀ u, L (neg u)=2*L u

structure Observation where
  start : Point
  baseValue : Point
  plusValue : Point
  minusValue : Point

def total (r : Observation) : Point := plus (plus r.baseValue r.plusValue) r.minusValue

/-- Physical differences 3, 4, 5 with signed outputs 1856, 734, 32. -/
def row3 : Observation := ⟨v7 0 1 0 0 0 0 0, v7 2 0 2 2 1 1 2, v7 2 1 0 0 0 0 1, v7 2 1 0 1 0 0 0⟩

/-- Physical differences 9, 10, 11 with signed outputs 1842, 92, 254. -/
def row9 : Observation := ⟨v7 0 0 1 0 0 0 0, v7 0 2 0 2 1 1 2, v7 2 0 1 0 1 0 0, v7 2 0 1 0 0 1 0⟩

/-- Physical differences 15, 16, 17 with signed outputs 255, 377, 742. -/
def row15 : Observation := ⟨v7 0 2 1 0 0 0 0, v7 0 1 1 0 0 1 0, v7 2 2 2 1 1 1 0, v7 1 1 1 0 0 0 1⟩

/-- Physical differences 27, 28, 29 with signed outputs 32, 108, 392. -/
def row27 : Observation := ⟨v7 0 0 0 1 0 0 0, v7 2 1 0 1 0 0 0, v7 0 0 0 1 1 0 0, v7 2 1 1 2 1 1 0⟩

/-- Physical differences 33, 34, 35 with signed outputs 393, 32, 112. -/
def row33 : Observation := ⟨v7 0 2 0 1 0 0 0, v7 0 2 1 2 1 1 0, v7 2 1 0 1 0 0 0, v7 1 1 0 1 1 0 0⟩

/-- Physical differences 45, 46, 47 with signed outputs 281, 1788, 765. -/
def row45 : Observation := ⟨v7 0 0 2 1 0 0 0, v7 2 0 1 1 0 1 0, v7 0 2 0 0 1 1 2, v7 0 0 1 1 0 0 1⟩

/-- Physical differences 81, 82, 83 with signed outputs 810, 92, 108. -/
def row81 : Observation := ⟨v7 0 0 0 0 1 0 0, v7 0 0 0 0 1 0 1, v7 2 0 1 0 1 0 0, v7 0 0 0 1 1 0 0⟩

/-- Physical differences 99, 100, 101 with signed outputs 92, 1925, 453. -/
def row99 : Observation := ⟨v7 0 0 2 0 1 0 0, v7 2 0 1 0 1 0 0, v7 2 2 0 2 2 1 2, v7 0 1 2 1 2 1 0⟩

structure Matches (p : List (Term Coordinate)) (L : Point → T) (r : Observation) : Prop where
  base : value p r.start=L r.baseValue
  negBase : value p (neg r.start)=L r.baseValue
  forward : value p (plus r.start vertical)=L r.plusValue
  negForward : value p (neg (plus r.start vertical))=L r.plusValue
  backward : value p (minus r.start vertical)=L r.minusValue
  negBackward : value p (neg (minus r.start vertical))=L r.minusValue

/-- The entire input is eight observed sign fibres, comprising 24 unoriented directions. -/
structure BareLabels (p : List (Term Coordinate)) (L : Point → T) : Prop where
  at3 : Matches p L row3
  at9 : Matches p L row9
  at15 : Matches p L row15
  at27 : Matches p L row27
  at33 : Matches p L row33
  at45 : Matches p L row45
  at81 : Matches p L row81
  at99 : Matches p L row99

theorem regroup : ∀ a b c : T, ((a+a)+(b+b))+(c+c)=((a+b)+c)+((a+b)+c) := by decide
theorem cancelTwice : ∀ a b : T, a+a=b+b → a=b := by decide
theorem vanishSub : ∀ a : T, a+(2*a)=0 := by decide
theorem addZero : ∀ a : T, a+0=a := by decide
theorem zeroAdd : ∀ a : T, 0+a=a := by decide
theorem trits : ∀ a : T, a=0 ∨ a=1 ∨ a=2 := by decide

theorem symObserved {p : List (Term Coordinate)} {L : Point → T} {r : Observation}
    (lin : Additive L) (obs : Matches p L r) :
    symFiber (value p) r.start vertical=L (total r)+L (total r) := by
  simp only [symFiber, sym, obs.base, obs.negBase, obs.forward, obs.negForward,
    obs.backward, obs.negBackward, total, lin.plusEq]
  exact regroup _ _ _

def delta (r : Observation) : Point := plus (total r) (neg (total row3))

def vectorSum : List Point → Point
  | [] => origin
  | h :: t => plus h (vectorSum t)

def witness0 : List Point := [delta row9, delta row9, delta row15, delta row15, delta row27, delta row45, delta row45, delta row81, delta row99]
theorem spans0 : vectorSum witness0=axis .a 1 := by
  funext i
  cases i <;> rfl

def witness1 : List Point := [delta row9, delta row15, delta row33, delta row33, delta row45, delta row81, delta row81, delta row99, delta row99]
theorem spans1 : vectorSum witness1=axis .b 1 := by
  funext i
  cases i <;> rfl

def witness2 : List Point := [delta row15, delta row33, delta row33, delta row45, delta row81, delta row99, delta row99]
theorem spans2 : vectorSum witness2=axis .c 1 := by
  funext i
  cases i <;> rfl

def witness3 : List Point := [delta row9, delta row15, delta row33, delta row33, delta row45]
theorem spans3 : vectorSum witness3=axis .d 1 := by
  funext i
  cases i <;> rfl

def witness4 : List Point := [delta row15, delta row45, delta row99]
theorem spans4 : vectorSum witness4=axis .e 1 := by
  funext i
  cases i <;> rfl

def witness5 : List Point := [delta row27, delta row33, delta row33, delta row45, delta row81, delta row99]
theorem spans5 : vectorSum witness5=axis .f 1 := by
  funext i
  cases i <;> rfl

def witness6 : List Point := [delta row15, delta row15, delta row27, delta row27, delta row81, delta row81]
theorem spans6 : vectorSum witness6=axis .g 1 := by
  funext i
  cases i <;> rfl

theorem axisZero (i : Coordinate) : axis i 0=origin := by
  funext j
  cases i <;> cases j <;> rfl

theorem axisTwo (i : Coordinate) : axis i 2=plus (axis i 1) (axis i 1) := by
  funext j
  cases i <;> cases j <;> rfl

theorem decomposition (x : Point) :
    vectorSum [axis .a (x .a), axis .b (x .b), axis .c (x .c), axis .d (x .d), axis .e (x .e), axis .f (x .f), axis .g (x .g)]=x := by
  funext i
  cases i <;> simp [axis, vectorSum, plus, origin]


end W102.BareCubic323
