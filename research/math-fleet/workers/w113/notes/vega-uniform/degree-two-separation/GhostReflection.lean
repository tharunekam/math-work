prelude
import Init.Prelude
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace VegaSharpGhosts
inductive Three where | red | green | blue
def row : Nat → Nat
  | 0 => 791308
  | 1 => 537356
  | 2 => 19507
  | 3 => 51251
  | 4 => 78028
  | 5 => 205004
  | 6 => 312112
  | 7 => 820016
  | 8 => 197827
  | 9 => 134339
  | 10 => 566020
  | 11 => 332300
  | 12 => 165907
  | 13 => 279602
  | 14 => 663628
  | 15 => 70856
  | 16 => 559408
  | 17 => 283424
  | 18 => 141505
  | 19 => 83075
  | _ => 0

def edge (i j : Nat) : Bool := Nat.beq (Nat.mod (Nat.div (row i) (Nat.pow 2 j)) 2) 1

def eq3 : Three → Three → Bool
  | .red,.red | .green,.green | .blue,.blue => true
  | _,_ => false


def T : Bool → Prop | true => True | false => False
def both : Bool → Bool → Bool | true,b => b | false,_ => false
def either : Bool → Bool → Bool | true,_ => true | false,b => b

theorem both_ok : (a b : Bool) → T a → T b → T (both a b)
 | true, _, _, h => h
 | false, _, h, _ => False.elim h
theorem left_ok : (a b : Bool) → T a → T (either a b)
 | true, _, _ => True.intro
 | false, _, h => False.elim h
theorem right_ok : (a b : Bool) → T b → T (either a b)
 | true, _, _ => True.intro
 | false, _, h => h

theorem eq_ok : (a b : Three) → T (eq3 a b) → Eq a b
 | .red,.red,_ => Eq.refl _
 | .green,.green,_ => Eq.refl _
 | .blue,.blue,_ => Eq.refl _
 | .red,.green,h => False.elim h
 | .red,.blue,h => False.elim h
 | .green,.red,h => False.elim h
 | .green,.blue,h => False.elim h
 | .blue,.red,h => False.elim h
 | .blue,.green,h => False.elim h

def step : Bool → Bool → Bool → Bool
 | true,true,_ => false
 | _,_,r => r
theorem step_ok : (a b r : Bool) → T r → (T a → T b → False) → T (step a b r)
 | true,true,_,_,hn => hn True.intro True.intro
 | false,_,_,hr,_ => hr
 | true,false,_,hr,_ => hr

inductive History where | empty | put (v : Nat) (c : Three) (previous : History)
def agrees (f : Nat → Three) : History → Prop
 | .empty => True
 | .put u d a => And (Eq (f u) d) (agrees f a)
def compatible (v : Nat) (c : Three) : History → Bool
 | .empty => true
 | .put u d a => step (edge v u) (eq3 c d) (compatible v c a)
def Proper (f : Nat → Three) : Prop := ∀ (u v : Nat), T (edge u v) → Eq (f u) (f v) → False

theorem compatible_ok (f : Nat → Three) (hp : Proper f) (v : Nat) :
    (a : History) → agrees f a → T (compatible v (f v) a)
 | .empty,_ => True.intro
 | .put u d a,h =>
   step_ok _ _ _ (compatible_ok f hp v a (And.right h))
     (fun he hc => hp v u he (Eq.trans (eq_ok (f v) d hc) (Eq.symm (And.left h))))

theorem pick (g : Three → Bool) : (c : Three) → T (g c) → T (either (g .red) (either (g .green) (g .blue)))
 | .red,h => left_ok _ _ h
 | .green,h => right_ok _ _ (left_ok _ _ h)
 | .blue,h => right_ok _ _ (right_ok _ _ h)

def vertex : Nat → Nat
 | 0 => 10
 | 1 => 15
 | 2 => 18
 | 3 => 11
 | 4 => 12
 | 5 => 17
 | 6 => 4
 | 7 => 13
 | 8 => 1
 | 9 => 16
 | 10 => 8
 | 11 => 6
 | 12 => 19
 | 13 => 14
 | _ => 0

def search : Nat → History → Bool
 | 0,_ => true
 | .succ n,a =>
   let v := vertex n
   let g := fun c => both (compatible v c a) (search n (.put v c a))
   either (g .red) (either (g .green) (g .blue))

theorem search_ok (f : Nat → Three) (hp : Proper f) :
    (n : Nat) → (a : History) → agrees f a → T (search n a)
 | 0, _, _ => True.intro
 | .succ n, a, h =>
   let v := vertex n
   let g := fun c => both (compatible v c a) (search n (.put v c a))
   pick g (f v) (both_ok _ _ (compatible_ok f hp v a h)
     (search_ok f hp n (.put v (f v) a) (And.intro (Eq.refl _) h)))

theorem search_closed : Eq (search 14 .empty) false := Eq.refl _
theorem false_T : (a : Bool) → Eq a false → T a → False
 | false,_,h => h
 | true,h,_ => nomatch h

theorem no_three_coloring (f : Nat → Three) (hp : Proper f) : False :=
  false_T _ search_closed (search_ok f hp 14 .empty True.intro)

def every : Nat → (Nat → Bool) → Bool
 | 0,_ => true
 | .succ n,p => both (p n) (every n p)
def inv : Bool → Bool | true => false | false => true
def color : Nat → Nat
 | 0 => 0
 | 1 => 0
 | 2 => 1
 | 3 => 1
 | 4 => 0
 | 5 => 0
 | 6 => 1
 | 7 => 1
 | 8 => 2
 | 9 => 2
 | 10 => 0
 | 11 => 0
 | 12 => 1
 | 13 => 1
 | 14 => 0
 | 15 => 2
 | 16 => 1
 | 17 => 3
 | 18 => 2
 | 19 => 2
 | _ => 0

theorem four_checked : Eq (every 20 (fun i => every 20 (fun j =>
  inv (both (edge i j) (Nat.beq (color i) (color j)))))) true := Eq.refl _
theorem triangle_free_checked : Eq (every 20 (fun i => every 20 (fun j => every 20 (fun k =>
  inv (both (edge i j) (both (edge j k) (edge k i))))))) true := Eq.refl _

#print axioms no_three_coloring
#print axioms four_checked
#print axioms triangle_free_checked
end VegaSharpGhosts
