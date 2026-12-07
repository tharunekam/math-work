prelude
import Init.Prelude

namespace Erdos132.BareLongPair

structure Signed where
  pos : Nat
  neg : Nat

def pos (n : Nat) : Signed := Signed.mk n 0
def neg (n : Nat) : Signed := Signed.mk 0 n
def plus (a b : Signed) : Signed :=
  Signed.mk (Nat.add a.pos b.pos) (Nat.add a.neg b.neg)
def times (a b : Signed) : Signed :=
  Signed.mk (Nat.add (Nat.mul a.pos b.pos) (Nat.mul a.neg b.neg))
    (Nat.add (Nat.mul a.pos b.neg) (Nat.mul a.neg b.pos))

def minus (a b : Signed) : Signed :=
  Signed.mk (Nat.add a.pos b.neg) (Nat.add a.neg b.pos)
def same (a b : Signed) : Prop :=
  Eq (Nat.add a.pos b.neg) (Nat.add b.pos a.neg)

inductive Word where
  | nil
  | cons (digit : Nat) (tail : Word)

def atDigit : Word → Nat → Nat
  | .nil, _ => 0
  | .cons h _, .zero => h
  | .cons _ t, .succ i => atDigit t i

def oldValue (palette word : Word) (i : Nat) : Signed := pos (atDigit palette (atDigit word i))
def rowStart (n : Nat) : Nat → Nat
  | .zero => 0
  | .succ i => Nat.add (rowStart n i) (Nat.sub (Nat.sub n 1) i)

def edge (n : Nat) (p w : Word) (i j : Nat) : Signed :=
  oldValue p w (Nat.add (rowStart n i) (Nat.sub (Nat.sub j i) 1))

def step (p u v : Word) (a b : Nat) : Signed :=
  minus (minus (oldValue p u a) (oldValue p v a)) (minus (oldValue p u b) (oldValue p v b))

def check (n a b c : Nat) (p root u v : Word) (predDet excess : Nat) : Prop :=
  let aa := edge n p root a b
  let cc := edge n p root a c
  let tt := minus (plus aa cc) (edge n p root b c)
  let gg := minus (times (pos 4) (times aa cc)) (times tt tt)
  let h := step p u v a b
  let k := step p u v a c
  let nn := plus (minus (times cc (times h h)) (times tt (times h k))) (times aa (times k k))
  And (same gg (pos (Nat.succ predDet))) (same nn (times gg (pos (Nat.add 9 (Nat.succ excess)))))

theorem witness_5361_0 :
    check 6 0 1 2
      (Word.cons 1 (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 0 (Word.cons 2 (Word.cons 4 Word.nil))))))
      (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 4 (Word.cons 3 (Word.cons 0 Word.nil)))))) 2 3 := And.intro rfl rfl
#print axioms witness_5361_0

theorem witness_5363_1 :
    check 6 0 1 2
      (Word.cons 1 (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 0 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 3 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 4 (Word.cons 0 Word.nil))))))
      (Word.cons 2 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 4 Word.nil)))))) 2 3 := And.intro rfl rfl
#print axioms witness_5363_1

theorem witness_5363_2 :
    check 6 0 1 2
      (Word.cons 1 (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 0 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 3 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 4 (Word.cons 2 Word.nil))))))
      (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 4 Word.nil)))))) 2 9 := And.intro rfl rfl
#print axioms witness_5363_2

theorem witness_5387_3 :
    check 6 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 3 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 3 (Word.cons 4 (Word.cons 2 (Word.cons 1 (Word.cons 0 Word.nil))))))
      (Word.cons 1 (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 0 Word.nil)))))) 47 6 := And.intro rfl rfl
#print axioms witness_5387_3

theorem witness_5387_4 :
    check 6 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 3 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))
      (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 4 (Word.cons 1 (Word.cons 0 Word.nil))))))
      (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 2 Word.nil)))))) 47 3 := And.intro rfl rfl
#print axioms witness_5387_4

theorem witness_5414_5 :
    check 6 0 1 2
      (Word.cons 3 (Word.cons 7 (Word.cons 1 (Word.cons 4 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 0 Word.nil)))))))))))))))
      (Word.cons 0 (Word.cons 4 (Word.cons 1 (Word.cons 0 (Word.cons 1 (Word.cons 1 Word.nil))))))
      (Word.cons 3 (Word.cons 2 (Word.cons 4 (Word.cons 1 (Word.cons 2 (Word.cons 3 Word.nil)))))) 47 3 := And.intro rfl rfl
#print axioms witness_5414_5

theorem witness_5427_6 :
    check 6 0 1 2
      (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 7 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 1 Word.nil)))))))))))))))
      (Word.cons 0 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 4 Word.nil))))))
      (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 4 (Word.cons 1 Word.nil)))))) 11 2 := And.intro rfl rfl
#print axioms witness_5427_6

theorem witness_5429_7 :
    check 6 0 1 2
      (Word.cons 3 (Word.cons 7 (Word.cons 1 (Word.cons 4 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 1 (Word.cons 1 (Word.cons 3 (Word.cons 0 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 4 (Word.cons 0 Word.nil))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 1 (Word.cons 0 (Word.cons 4 Word.nil)))))) 2 2 := And.intro rfl rfl
#print axioms witness_5429_7

theorem witness_5438_8 :
    check 6 0 1 2
      (Word.cons 7 (Word.cons 4 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 2 Word.nil)))))))))))))))
      (Word.cons 0 (Word.cons 0 (Word.cons 4 (Word.cons 2 (Word.cons 3 (Word.cons 1 Word.nil))))))
      (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 4 (Word.cons 0 (Word.cons 1 Word.nil)))))) 11 6 := And.intro rfl rfl
#print axioms witness_5438_8

theorem witness_5441_9 :
    check 6 0 1 2
      (Word.cons 3 (Word.cons 7 (Word.cons 4 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 1 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))
      (Word.cons 0 (Word.cons 4 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 2 Word.nil))))))
      (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 4 (Word.cons 2 (Word.cons 1 Word.nil)))))) 47 3 := And.intro rfl rfl
#print axioms witness_5441_9

theorem witness_5443_10 :
    check 6 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 2 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 4 (Word.cons 1 Word.nil))))))
      (Word.cons 1 (Word.cons 4 (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 3 Word.nil)))))) 11 6 := And.intro rfl rfl
#print axioms witness_5443_10

theorem witness_5443_11 :
    check 6 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 2 Word.nil)))))))))))))))
      (Word.cons 2 (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 3 (Word.cons 1 Word.nil))))))
      (Word.cons 4 (Word.cons 2 (Word.cons 2 (Word.cons 1 (Word.cons 1 (Word.cons 0 Word.nil)))))) 11 3 := And.intro rfl rfl
#print axioms witness_5443_11

theorem witness_5448_12 :
    check 6 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 2 (Word.cons 2 Word.nil)))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 1 (Word.cons 1 (Word.cons 4 (Word.cons 0 Word.nil))))))
      (Word.cons 1 (Word.cons 4 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 0 Word.nil)))))) 47 6 := And.intro rfl rfl
#print axioms witness_5448_12

theorem witness_5456_13 :
    check 6 0 1 2
      (Word.cons 1 (Word.cons 4 (Word.cons 7 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 0 Word.nil)))))))))))))))
      (Word.cons 0 (Word.cons 0 (Word.cons 2 (Word.cons 2 (Word.cons 4 (Word.cons 1 Word.nil))))))
      (Word.cons 4 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 3 Word.nil)))))) 11 3 := And.intro rfl rfl
#print axioms witness_5456_13

theorem witness_5460_14 :
    check 6 0 1 2
      (Word.cons 3 (Word.cons 1 (Word.cons 7 (Word.cons 4 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 1 (Word.cons 1 Word.nil)))))))))))))))
      (Word.cons 0 (Word.cons 4 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 Word.nil))))))
      (Word.cons 2 (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 0 (Word.cons 2 Word.nil)))))) 11 6 := And.intro rfl rfl
#print axioms witness_5460_14

theorem witness_5478_15 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 2 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 1 Word.nil)))))))
      (Word.cons 4 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 1 (Word.cons 0 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5478_15

theorem witness_5478_16 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 2 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 1 (Word.cons 3 Word.nil)))))))
      (Word.cons 4 (Word.cons 2 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 0 (Word.cons 1 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5478_16

theorem witness_5478_17 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 2 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 1 Word.nil)))))))
      (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 4 (Word.cons 1 (Word.cons 3 (Word.cons 2 Word.nil))))))) 47 2 := And.intro rfl rfl
#print axioms witness_5478_17

theorem witness_5478_18 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 2 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 1 (Word.cons 3 Word.nil)))))))
      (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 3 Word.nil))))))) 47 2 := And.intro rfl rfl
#print axioms witness_5478_18

theorem witness_5485_19 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 1 (Word.cons 7 (Word.cons 3 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 1 (Word.cons 1 (Word.cons 3 (Word.cons 1 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 1 (Word.cons 1 (Word.cons 1 (Word.cons 1 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 4 (Word.cons 0 Word.nil)))))))
      (Word.cons 2 (Word.cons 4 (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 0 Word.nil))))))) 47 2 := And.intro rfl rfl
#print axioms witness_5485_19

theorem witness_5492_20 :
    check 7 0 1 2
      (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))))))))
      (Word.cons 0 (Word.cons 4 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 1 (Word.cons 0 Word.nil)))))))
      (Word.cons 2 (Word.cons 3 (Word.cons 4 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 1 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5492_20

theorem witness_5492_21 :
    check 7 0 1 2
      (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))))))))
      (Word.cons 3 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 4 (Word.cons 2 (Word.cons 1 Word.nil)))))))
      (Word.cons 4 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 0 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5492_21

theorem witness_5499_22 :
    check 7 0 1 2
      (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))))))))
      (Word.cons 0 (Word.cons 4 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 1 (Word.cons 0 Word.nil)))))))
      (Word.cons 2 (Word.cons 3 (Word.cons 4 (Word.cons 0 (Word.cons 2 (Word.cons 0 (Word.cons 1 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5499_22

theorem witness_5499_23 :
    check 7 0 1 2
      (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))))))))
      (Word.cons 3 (Word.cons 2 (Word.cons 0 (Word.cons 4 (Word.cons 2 (Word.cons 0 (Word.cons 1 Word.nil)))))))
      (Word.cons 4 (Word.cons 0 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 1 (Word.cons 0 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5499_23

theorem witness_5501_24 :
    check 7 0 1 2
      (Word.cons 3 (Word.cons 7 (Word.cons 4 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 0 (Word.cons 0 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 2 Word.nil)))))))
      (Word.cons 3 (Word.cons 1 (Word.cons 4 (Word.cons 0 (Word.cons 1 (Word.cons 3 (Word.cons 2 Word.nil))))))) 47 2 := And.intro rfl rfl
#print axioms witness_5501_24

theorem witness_5503_25 :
    check 7 0 1 2
      (Word.cons 3 (Word.cons 4 (Word.cons 7 (Word.cons 1 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 (Word.cons 3 Word.nil)))))))))))))))))))))
      (Word.cons 0 (Word.cons 4 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 3 (Word.cons 0 Word.nil)))))))
      (Word.cons 2 (Word.cons 3 (Word.cons 3 (Word.cons 2 (Word.cons 2 (Word.cons 4 (Word.cons 1 Word.nil))))))) 11 3 := And.intro rfl rfl
#print axioms witness_5503_25

theorem witness_5504_26 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 7 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 2 Word.nil)))))))))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 4 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 3 Word.nil)))))))
      (Word.cons 3 (Word.cons 4 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 0 (Word.cons 2 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5504_26

theorem witness_5504_27 :
    check 7 0 1 2
      (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 7 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 3 (Word.cons 3 (Word.cons 1 (Word.cons 2 (Word.cons 0 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 2 Word.nil)))))))))))))))))))))
      (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 4 (Word.cons 0 (Word.cons 3 Word.nil)))))))
      (Word.cons 4 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 2 Word.nil))))))) 47 3 := And.intro rfl rfl
#print axioms witness_5504_27

theorem witness_5509_28 :
    check 8 0 1 2
      (Word.cons 1 (Word.cons 7 (Word.cons 3 (Word.cons 4 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 0 (Word.cons 0 Word.nil))))))))))))))))))))))))))))
      (Word.cons 1 (Word.cons 2 (Word.cons 4 (Word.cons 1 (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 2 Word.nil))))))))
      (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 0 (Word.cons 2 Word.nil)))))))) 2 2 := And.intro rfl rfl
#print axioms witness_5509_28

theorem witness_5509_29 :
    check 8 0 1 2
      (Word.cons 1 (Word.cons 7 (Word.cons 3 (Word.cons 4 (Word.cons 9 Word.nil)))))
      (Word.cons 0 (Word.cons 0 (Word.cons 1 (Word.cons 1 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 2 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 3 (Word.cons 2 (Word.cons 3 (Word.cons 1 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 2 (Word.cons 3 (Word.cons 0 (Word.cons 0 (Word.cons 0 (Word.cons 3 (Word.cons 0 (Word.cons 2 (Word.cons 0 (Word.cons 0 Word.nil))))))))))))))))))))))))))))
      (Word.cons 3 (Word.cons 0 (Word.cons 1 (Word.cons 4 (Word.cons 2 (Word.cons 0 (Word.cons 1 (Word.cons 3 Word.nil))))))))
      (Word.cons 3 (Word.cons 1 (Word.cons 0 (Word.cons 2 (Word.cons 4 (Word.cons 1 (Word.cons 0 (Word.cons 3 Word.nil)))))))) 2 2 := And.intro rfl rfl
#print axioms witness_5509_29

end Erdos132.BareLongPair
