import Lean

namespace W117ShiftPaint

def NoTriple (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → f a = true → f (a+d) = true → f (a+2*d) = true → False

def Supported (mask : Nat) (p : Nat → Prop) : Prop := ∀ i, mask.testBit i = true → p i

structure State where
  reds : List Nat
  blue : Nat
  reverseRed : Nat
  doubleRed : Nat
  evenHalf : Nat
  oddHalf : Nat
deriving DecidableEq

structure OK (f : Nat → Bool) (s : State) : Prop where
  reds : ∀ y ∈ s.reds, f y = true
  blue : Supported s.blue (fun i => f i = false)
  reversed : Supported s.reverseRed (fun i => ∃ y, y≤278 ∧ 278-y=i ∧ f y = true)
  doubled : Supported s.doubleRed (fun i => ∃ y, 2*y=i ∧ f y=true)
  evens : Supported s.evenHalf (fun i => f (2*i)=true)
  odds : Supported s.oddHalf (fun i => f (2*i+1)=true)

def empty : State := ⟨[],0,0,0,0,0⟩

theorem empty_ok (f : Nat → Bool) : OK f empty := by
  constructor <;> simp [empty, Supported]

def thirdMask (s : State) (x : Nat) : Nat :=
  let reflected := (s.reverseRed <<< (2*x)) >>> 278
  let doubled := s.doubleRed >>> x
  let mid := if x%2=0 then s.evenHalf <<< (x/2) else s.oddHalf <<< (x/2+1)
  let combined := (reflected ||| doubled) ||| mid
  combined ^^^ (combined &&& (2^x))

def red (s : State) (x : Nat) : State :=
  ⟨x::s.reds,s.blue ||| thirdMask s x,
   if x≤278 then s.reverseRed ||| 2^(278-x) else s.reverseRed,
   s.doubleRed ||| 2^(2*x),
   if x%2=0 then s.evenHalf ||| 2^(x/2) else s.evenHalf,
   if x%2=0 then s.oddHalf else s.oddHalf ||| 2^(x/2)⟩

def blue (s : State) (x : Nat) : State := {s with blue := s.blue ||| 2^x}

private theorem include_bit {p : Nat → Prop} {m x : Nat} (h : Supported m p) (known : p x) :
    Supported (m ||| 2^x) p := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  rcases hi with old | rfl
  · exact h i old
  · exact known

private theorem triple {f : Nat → Bool} (avoids : NoTriple f) {a b c : Nat}
    (eqn : a+c=2*b) (different : a ≠ b) (ha : f a=true) (hb : f b=true) (hc : f c=true) : False := by
  by_cases h : a < b
  · apply avoids a (b-a) (by omega) ha
    · simpa only [show a+(b-a)=b by omega] using hb
    · simpa only [show a+2*(b-a)=c by omega] using hc
  · apply avoids c (b-c) (by omega) hc
    · simpa only [show c+(b-c)=b by omega] using hb
    · simpa only [show c+2*(b-c)=a by omega] using ha

private theorem shifted {m n i : Nat} (h : (m <<< n).testBit i = true) :
    n≤i ∧ m.testBit (i-n)=true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem third_safe {f : Nat → Bool} (avoids : NoTriple f) {s : State}
    (ok : OK f s) {x : Nat} (hx : f x=true) : Supported (thirdMask s x) (fun i => f i=false) := by
  intro i hi
  let a := ((s.reverseRed <<< (2*x)) >>> 278)
  let b := s.doubleRed >>> x
  let c := if x%2=0 then s.evenHalf <<< (x/2) else s.oddHalf <<< (x/2+1)
  let m := (a ||| b) ||| c
  change (m ^^^ (m &&& 2^x)).testBit i=true at hi
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hi
  have ne : i ≠ x := by
    intro e
    subst i
    cases hm : m.testBit x <;> simp [hm] at hi
  have hab : m.testBit i = true := by
    cases h : m.testBit i <;> simp_all
  apply Bool.eq_false_iff.mpr
  intro hr
  change ((a ||| b) ||| c).testBit i=true at hab
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true] at hab
  rcases hab with (h | h) | h
  · change ((s.reverseRed <<< (2*x)) >>> 278).testBit i=true at h
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨le,bit⟩ := shifted h
    obtain ⟨y,hy,ey,ry⟩ := ok.reversed _ bit
    exact triple avoids (show i+y=2*x by omega) ne hr hx ry
  · change (s.doubleRed >>> x).testBit i=true at h
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨y,eqn,ry⟩ := ok.doubled _ h
    exact triple avoids (show x+i=2*y by omega) (by omega) hx ry hr
  · by_cases he : x%2=0
    · have z : (s.evenHalf <<< (x/2)).testBit i=true := by simpa only [c,if_pos he] using h
      obtain ⟨fit,member⟩ := shifted z
      have ry := ok.evens _ member
      exact triple avoids (show x+2*(i-x/2)=2*i by omega) (by omega) hx hr ry
    · have z : (s.oddHalf <<< (x/2+1)).testBit i=true := by simpa only [c,if_neg he] using h
      obtain ⟨fit,member⟩ := shifted z
      have ry := ok.odds _ member
      exact triple avoids (show x+(2*(i-(x/2+1))+1)=2*i by omega) (by omega) hx hr ry

theorem red_ok {f : Nat → Bool} (avoids : NoTriple f) {s : State} (ok : OK f s)
    {x : Nat} (hx : f x = true) : OK f (red s x) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact ok.reds _ hy
  · intro i hi
    change (s.blue ||| thirdMask s x).testBit i=true at hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    exact hi.elim (ok.blue i) (third_safe avoids ok hx i)
  · by_cases h : x ≤ 278
    · simpa only [red,if_pos h] using include_bit ok.reversed (show ∃ y, y≤278 ∧ 278-y=278-x ∧ f y=true from ⟨x,h,rfl,hx⟩)
    · simpa only [red,if_neg h] using ok.reversed
  · exact include_bit ok.doubled ⟨x,rfl,hx⟩
  · by_cases h : x%2=0
    · have v : f (2*(x/2))=true := by simpa only [show 2*(x/2)=x by omega] using hx
      simpa only [red,if_pos h] using include_bit ok.evens v
    · simpa only [red,if_neg h] using ok.evens
  · by_cases h : x%2=0
    · simpa only [red,if_pos h] using ok.odds
    · have v : f (2*(x/2)+1)=true := by simpa only [show 2*(x/2)+1=x by omega] using hx
      simpa only [red,if_neg h] using include_bit ok.odds v

theorem blue_ok {f : Nat → Bool} {s : State} (ok : OK f s) {x : Nat} (hx : f x=false) :
    OK f (blue s x) := by
  exact ⟨ok.reds,include_bit ok.blue hx,ok.reversed,ok.doubled,ok.evens,ok.odds⟩

end W117ShiftPaint
#print axioms W117ShiftPaint.red_ok
#print axioms W117ShiftPaint.blue_ok
