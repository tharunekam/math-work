module
public import EisensteinTernary
public section

namespace Erdos132.EisensteinTriangleFamily

open Erdos132.EisensteinTernary

inductive Tip | origin | unit | negativeOmega
deriving DecidableEq

def point : Tip → Site
  | .origin => (0,0)
  | .unit => (1,0)
  | .negativeOmega => (0,-1)

def binary (b : Bool) : Int := if b then 1 else 0

/-- Prefix an Eisenstein digit, multiplying the remaining word by 1−ω. -/
def prepend (b : Bool) (z : Site) : Site :=
  (binary b + z.1 + z.2, 2*z.2-z.1)

def encode : List Bool → Tip → Site
  | [], t => point t
  | b :: bs, t => prepend b (encode bs t)

theorem prepend_digit (b : Bool) (z : Site) : digit (prepend b z)=binary b := by
  cases b <;> dsimp [digit,prepend,binary] <;> omega

theorem prepend_shift (b : Bool) (z : Site) : shift (prepend b z)=z := by
  apply Prod.ext <;> dsimp [shift] <;> rw [prepend_digit] <;> dsimp [prepend] <;> omega

private theorem stable_trit (k : Nat) {z : Site} (fixed : shift z = z) :
    tritAt k z=digit z := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [tritAt,fixed] using ih

theorem later_tip_digit (k : Nat) (t : Tip) : tritAt (k+1) (point t) ≠ 2 := by
  change tritAt k (shift (point t)) ≠ 2
  rw [stable_trit k (z := shift (point t)) (by cases t <;> decide)]
  cases t <;> decide

/-- Only the digit immediately after the binary prefix can take the value 2. -/
theorem outside_tip_omits_two (w : List Bool) (t : Tip) (k : Nat) (outside : k≠w.length) :
    tritAt k (encode w t) ≠ 2 := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => exact (outside rfl).elim
    | succ k => exact later_tip_digit k t
  | cons b w ih =>
    cases k with
    | zero => rw [encode,tritAt,prepend_digit]; cases b <;> decide
    | succ k =>
      change tritAt k (shift (prepend b (encode w t))) ≠ 2
      rw [prepend_shift]
      exact ih k (by simpa using outside)

/-- The 3·2^m sites indexed by binary words of length m and triangle tips
are all distinct. -/
theorem encode_unique (w v : List Bool) (s t : Tip) (same_length : w.length=v.length)
    (equal : encode w s=encode v t) : w=v ∧ s=t := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil =>
      refine ⟨rfl,?_⟩
      cases s <;> cases t <;> revert equal <;> decide
    | cons b v => simp at same_length
  | cons b w ih =>
    cases v with
    | nil => simp at same_length
    | cons c v =>
      have hb := congrArg digit equal
      change digit (prepend b (encode w s))=digit (prepend c (encode v t)) at hb
      rw [prepend_digit,prepend_digit] at hb
      have bc : b=c := by cases b <;> cases c <;> simp_all [binary]
      have hs := congrArg shift equal
      change shift (prepend b (encode w s))=shift (prepend c (encode v t)) at hs
      rw [prepend_shift,prepend_shift] at hs
      obtain ⟨wv,st⟩ := ih v (by simpa using same_length) hs
      exact ⟨by rw [bc,wv],st⟩

theorem prepend_norm (b : Bool) (x y : Site) :
    normSq (prepend b x) (prepend b y)=3*normSq x y := by
  dsimp [normSq,prepend]
  grind

theorem equilateral (w : List Bool) (s t : Tip) (distinct : s≠t) :
    normSq (encode w s) (encode w t)=3^w.length := by
  induction w with
  | nil => cases s <;> cases t <;> first | rfl | contradiction
  | cons b w ih =>
    rw [encode,encode,prepend_norm,ih,List.length_cons,Int.pow_succ]
    grind

end Erdos132.EisensteinTriangleFamily

#print axioms Erdos132.EisensteinTriangleFamily.encode_unique
#print axioms Erdos132.EisensteinTriangleFamily.outside_tip_omits_two
#print axioms Erdos132.EisensteinTriangleFamily.equilateral
