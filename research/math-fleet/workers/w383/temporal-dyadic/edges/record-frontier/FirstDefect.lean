prelude
import Init.Data.Bool

namespace Rule30FirstDefect

/-- Two coincident alternating temporal columns followed by five genuine
arbitrary columns. The common alternating value is h. -/
structure Packet where
  h : Bool
  c1 : Bool
  c2 : Bool
  c3 : Bool
  c4 : Bool
  c5 : Bool

def tick (x : Packet) : Packet :=
  ⟨!x.h, x.c1 ^^ x.h, x.c2 ^^ (x.c1 || x.h),
    x.c3 ^^ (x.c2 || x.c1), x.c4 ^^ (x.c3 || x.c2), x.c5 ^^ (x.c4 || x.c3)⟩

def run : Nat → Packet → Packet
  | 0,x => x
  | n+1,x => tick (run n x)

def check (x : Packet) : Bool :=
  let a := run 2 x
  let b := run 4 x
  let c := run 8 x
  let d := run 16 x
  (a.h == x.h) && (a.c1 != x.c1) &&
  (b.h == x.h) && (b.c1 == x.c1) && (b.c2 != x.c2) &&
  (c.h == x.h) && (c.c1 == x.c1) && (c.c2 == x.c2) && (c.c3 == x.c3) && (c.c4 != x.c4) &&
  (d.h == x.h) && (d.c1 == x.c1) && (d.c2 == x.c2) && (d.c3 == x.c3) && (d.c4 == x.c4) && (d.c5 != x.c5)

/-- The four first differences occur at successor offsets 1, 2, 4, and 5,
independently of the five downstream initial bits. -/
theorem exact (x : Packet) : check x=true := by
  cases x with
  | mk h c1 c2 c3 c4 c5 =>
    cases h <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> rfl

def sample (R : Nat → Nat → Bool) (k t : Nat) : Packet :=
  ⟨R (k+1) t,R (k+2) t,R (k+3) t,R (k+4) t,R (k+5) t,R (k+6) t⟩

theorem sample_tick (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (k : Nat) (same : ∀t,R k t=R (k+1) t)
    (alt : ∀t,R (k+1) (t+1)= !R (k+1) t) (t : Nat) :
    sample R k (t+1)=tick (sample R k t) := by
  unfold sample tick
  rw [alt,rule k,rule (k+1),rule (k+2),rule (k+3),rule (k+4),same]
  cases R (k+1) t <;> rfl

theorem sample_run (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (k : Nat) (same : ∀t,R k t=R (k+1) t)
    (alt : ∀t,R (k+1) (t+1)= !R (k+1) t) (t n : Nat) :
    sample R k (t+n)=run n (sample R k t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sample R k ((t+n)+1)=tick (run n (sample R k t))
    rw [sample_tick R rule k same alt,ih]

end Rule30FirstDefect
#print axioms Rule30FirstDefect.exact
#print axioms Rule30FirstDefect.sample_tick
#print axioms Rule30FirstDefect.sample_run
