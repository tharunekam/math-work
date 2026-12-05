import QuotaStep

namespace Green17Upper.Quota92

def program : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (width,k)::rest, l,b => walk (program rest) width l b k

theorem pass_band (rest : List (Nat × Nat)) (width q n l b : Nat)
    (h : walk (program rest) width (l<<<n) (b>>>n) q=false) :
    walk (program ((width,q)::rest)) n l b 0=false := by
  rw [walk_zero_jump]
  exact h

theorem branch (rest : List (Nat × Nat)) (n l b k : Nat)
    (no : walk (program rest) n (l<<<1) (b>>>1) (k+1)=false)
    (yes : walk (program rest) n ((l<<<1)|||2) ((b|||l)>>>1) k=false) :
    walk (program rest) (n+1) l b (k+1)=false := by
  rw [walk];simp [no,yes]

theorem forbidden (rest : List (Nat × Nat)) (n l b k : Nat) (bit : b.testBit 0=true)
    (no : walk (program rest) n (l<<<1) (b>>>1) (k+1)=false) :
    walk (program rest) (n+1) l b (k+1)=false := by
  rw [walk];simp [no,bit]

def triple (p q r : Nat) := program [(23,p),(23,q),(46,r)] 0 0

theorem three_complete (f : Nat → Bool) (free : NoAP f 92) (p q r : Nat)
    (left : p≤tally f 0 23) (middle : q≤tally f 23 23) (right : r≤tally f 46 46) :
    triple p q r=true := by
  apply walk_complete free (program [(23,q),(46,r)]) 23 0 0 0 p (by decide)
    (by intro j h;simp at h) (by intro j _ h;simp at h) left
  intro l b init behind
  apply walk_complete free (program [(46,r)]) 23 23 l b q (by decide) init behind middle
  intro l' b' init' behind'
  apply walk_complete free (program []) 46 46 l' b' r (by decide) init' behind' right
  intro _ _ _ _
  rfl

def RejectsThree (a b : Nat) := ∀ p, p≤9 → a-p≤9 → triple p (a-p) b=false

theorem crossing_three (nine : ShortBound) (a b : Nat) (closed : RejectsThree a b) :
    Segments.Excludes a b := by
  intro f free left right
  have cap (s : Nat) (hs : s+23≤92) : tally f s 23≤9 := by
    have q := nine _ (Pair.shift free s 23 hs)
    rwa [shift_tally,Nat.add_zero] at q
  let p := tally f 0 23
  have hp : p≤9 := cap 0 (by decide)
  have hm := cap 23 (by decide)
  have joined : tally f 0 46=p+tally f 23 23 := join_tally f 0 23 23
  have good := three_complete f free p (a-p) b (Nat.le_refl _) (by omega) right
  have bad := closed p hp (by omega)
  exact Bool.noConfusion (bad.symm.trans good)

#print axioms three_complete
#print axioms crossing_three
end Green17Upper.Quota92
