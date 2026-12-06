import Init

/-! A black left boundary drives an eighteen-cell Rule 30 strip. The right
boundary is chosen afresh and independently on every tick. The supplied
ranking certificate may be replaced by any function satisfying the same
four local inequalities. -/

namespace W51.ShieldRank

def step (w : Nat) (right : Bool) : Nat :=
  (((w <<< 1) ||| 1) ^^^ (w ||| ((w >>> 1) % 2^17) ||| (right.toNat <<< 17))) % 2^18

def good (w : Nat) : Bool := decide (w % 1024 = 682)

def lawful (rank : Nat → Nat) (w : Nat) : Bool :=
  decide (rank w ≤ 44 ∧ (rank w = 0 → good w = true) ∧
    rank (step w false) ≤ rank w - 1 ∧ rank (step w true) ≤ rank w - 1)

def orbit (w : Nat) (right : Nat → Bool) : Nat → Nat
  | 0 => w
  | t+1 => step (orbit w right t) (right t)

def allIn (f : Nat → Bool) : Nat → Nat → Bool
  | 0,a => f a
  | d+1,a => allIn f d a && allIn f d (a+2^d)

theorem allIn_merge {f : Nat → Bool} {d a : Nat} (left : allIn f d a = true)
    (right : allIn f d (a+2^d) = true) : allIn f (d+1) a = true := by
  change (allIn f d a && allIn f d (a+2^d))=true
  rw [left,right] <;> rfl

theorem allIn_elim (f : Nat → Bool) (d a n : Nat) (ok : allIn f d a = true)
    (lo : a ≤ n) (hi : n < a+2^d) : f n = true := by
  induction d generalizing a with
  | zero =>
    have eq : n=a := by simp only [Nat.pow_zero] at hi; omega
    simpa only [eq, allIn] using ok
  | succ d ih =>
    change (allIn f d a && allIn f d (a+2^d))=true at ok
    have halves : allIn f d a=true ∧ allIn f d (a+2^d)=true := by
      cases first : allIn f d a <;> cases second : allIn f d (a+2^d) <;> simp_all
    rw [Nat.pow_succ] at hi
    by_cases left : n<a+2^d
    · exact ih a halves.1 lo left
    · apply ih (a+2^d) halves.2 <;> omega

theorem orbit_bound (w : Nat) (right : Nat → Bool) (initial : w<2^18) (t : Nat) :
    orbit w right t < 2^18 := by
  cases t with
  | zero => exact initial
  | succ n => exact Nat.mod_lt _ (by decide)

theorem decay (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (w : Nat) (initial : w<2^18) (right : Nat → Bool) (t : Nat) :
    rank (orbit w right t) ≤ rank w-t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have law := of_decide_eq_true (check _ (orbit_bound w right initial t))
    change rank (step (orbit w right t) (right t)) ≤ rank w-(t+1)
    cases h : right t with
    | false => have cut := law.2.2.1; omega
    | true => have cut := law.2.2.2; omega

theorem settles (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (w : Nat) (initial : w<2^18) (right : Nat → Bool) (t : Nat) (late : 44≤t) :
    good (orbit w right t)=true := by
  have start := of_decide_eq_true (check w initial)
  have last := of_decide_eq_true (check _ (orbit_bound w right initial t))
  have bound := decay rank check w initial right t
  exact last.2.1 (by have h := start.1; omega)

#print axioms step
#print axioms good
#print axioms lawful
#print axioms orbit
#print axioms allIn_merge
#print axioms allIn_elim
#print axioms orbit_bound
#print axioms decay
#print axioms settles
end W51.ShieldRank
