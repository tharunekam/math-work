import Std

namespace MO515077.TerminalGap

structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq, Repr

/-- For positive sign these are S T^e and T^e S; for negative sign use their central negatives. -/
def rotated {R : Type} (z one : R) (neg : R → R) (left positive : Bool) (e : R) : Mat R :=
  let c := if positive then one else neg one
  let b := if positive then neg one else one
  let w := if positive then e else neg e
  if left then ⟨z,b,c,w⟩ else ⟨w,b,c,z⟩

def decode {R : Type} [DecidableEq R] (z one : R) (neg : R → R) (x : Mat R) :
    Bool × Bool × R :=
  let left := decide (x.a = z)
  let positive := decide (x.c = one)
  let w := if left then x.d else x.a
  (left, positive, if positive then w else neg w)

theorem decode_rotated {R : Type} [DecidableEq R] (z one : R) (neg : R → R)
    (hz : neg z = z) (invol : ∀ x, neg (neg x) = x) (hd : neg one ≠ one)
    (left positive : Bool) {e : R} (he : e ≠ z) :
    decode z one neg (rotated z one neg left positive e) = (left, positive, e) := by
  have hn : neg e ≠ z := fun h => he ((invol e).symm.trans ((congrArg neg h).trans hz))
  cases left <;> cases positive <;> simp [decode, rotated, he, hn, hd, invol]

theorem rotation_labels_injective {R : Type} [DecidableEq R] (z one : R) (neg : R → R)
    (hz : neg z = z) (invol : ∀ x, neg (neg x) = x) (hd : neg one ≠ one)
    (l p m q : Bool) {e f : R} (he : e ≠ z) (hf : f ≠ z)
    (h : rotated z one neg l p e = rotated z one neg m q f) :
    (l,p,e) = (m,q,f) :=
  (decode_rotated z one neg hz invol hd l p he).symm.trans
    ((congrArg (decode z one neg) h).trans (decode_rotated z one neg hz invol hd m q hf))

theorem disjoint_from_upper {R : Type} (z one : R) (neg : R → R)
    (hpos : one ≠ z) (hneg : neg one ≠ z) (l p : Bool) (e : R) (x : Mat R) (hx : x.c = z) :
    rotated z one neg l p e ≠ x := by
  intro h
  have hc := (congrArg (fun y : Mat R => y.c) h).trans hx
  cases l <;> cases p <;> simp [rotated,hpos,hneg] at hc

theorem preceding_population (P T s N preceding : Nat)
    (count_negative : 2*N = T+s) (opposites : 2 ≤ s) (four_marks : P+4*N ≤ preceding) :
    P+2*(T+2) ≤ preceding := by omega

inductive Letter where
  | S | s | T | t
deriving DecidableEq, Repr

def step (x : Mat Int) : Letter → Mat Int
  | .S => ⟨x.b,-x.a,x.d,-x.c⟩
  | .s => ⟨-x.b,x.a,-x.d,x.c⟩
  | .T => ⟨x.a,x.b+x.a,x.c,x.d+x.c⟩
  | .t => ⟨x.a,x.b-x.a,x.c,x.d-x.c⟩

def product (letters : List Letter) : Mat Int := letters.foldl step ⟨1,0,0,1⟩

def reduce1805 (x : Mat Int) : Mat Int := ⟨x.a%1805,x.b%1805,x.c%1805,x.d%1805⟩

def first : List Letter := [.s,.T,.T,.s,.t,.t,.t,.s,.T,.T,.s,.t,.t,.s,.T,.T,.T,.T,.T,.s,.t,.t,.t,.t,.t,.t,.t,.t,.s,.T,.T,.s,.t,.s,.T,.T,.s,.t,.t,.s,.T,.s,.t,.s,.T,.T,.T,.T,.s]

theorem first_gap_word : first.length = 49 ∧
    product first = ⟨-166059,36202,380855,-83029⟩ ∧ reduce1805 (product first) = ⟨1,102,0,1⟩ := by decide

def second : List Letter := [.s,.T,.T,.T,.T,.s,.t,.s,.T,.s,.t,.t,.s,.T,.T,.s,.t,.s,.T,.T,.s,.t,.t,.t,.t,.t,.t,.t,.t,.s,.T,.T,.T,.T,.T,.s,.t,.t,.s,.T,.T,.s,.t,.t,.t,.s,.T,.T,.s]

theorem second_gap_word : second.length = 49 ∧
    product second = ⟨-83029,36202,380855,-166059⟩ ∧ reduce1805 (product second) = ⟨1,102,0,1⟩ := by decide

theorem distinct_integral_products : product first ≠ product second := by decide

#print axioms decode_rotated
#print axioms rotation_labels_injective
#print axioms disjoint_from_upper
#print axioms preceding_population
#print axioms first_gap_word
#print axioms second_gap_word
#print axioms distinct_integral_products

end MO515077.TerminalGap
