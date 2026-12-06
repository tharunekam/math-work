import W51WallCascade

/-! A four-tick one-stage reset ending at (true,false) permits the
next layer's first required symbol to be emitted immediately. This
removes the extra tick per layer in the basic construction. -/
namespace W51.WallCompactReset

open W51.WallCascade

def headWord := [false,true,false,true]
private def gate : Pair := (true,false)

private theorem head_resets : ∀ s : Pair, headRun headWord s=gate := by decide +kernel

private def send : List Bool → List Bool
  | [] => []
  | _::xs => program gate xs

def compact : Nat → List Bool
  | 0 => []
  | k+1 => headWord++send (compact k)

private theorem size_send (xs : List Bool) : (send xs).length=xs.length := by
  have size (s : Pair) (rs : List Bool) : (program s rs).length=rs.length+1 := by
    induction rs generalizing s with
    | nil => rfl
    | cons b rs ih => simp only [program,List.length_cons,ih]
  cases xs with
  | nil => rfl
  | cons h xs => exact size gate xs

theorem length_compact (k : Nat) : (compact k).length=4*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compact,List.length_append,size_send,ih,show headWord.length=4 by rfl]
    omega

private theorem emitted_compact (k : Nat) : emit (send (compact k)) gate=compact k := by
  cases k with
  | zero => rfl
  | succ k =>
    change emit (program gate (true::false::true::send (compact k))) gate=
      false::true::false::true::send (compact k)
    rw [emitted] <;> rfl

private theorem through (k : Nat) (s : Pair) (ss : List Pair) :
    run (compact (k+1)) (s::ss)=
      headRun (send (compact k)) gate::run (compact k) (run (emit headWord s) ss) := by
  rw [compact,append_run,peel,head_resets,peel,emitted_compact]

theorem closes (k : Nat) (a b : List Pair) (ha : a.length=k) (hb : b.length=k) :
    run (compact k) a=run (compact k) b := by
  induction k generalizing a b with
  | zero => cases a <;> cases b <;> simp_all
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        rw [through,through]
        apply congrArg (List.cons _)
        apply ih
        · rw [run_length]
          change a.length+1=k+1 at ha
          omega
        · rw [run_length]
          change b.length+1=k+1 at hb
          omega

#print axioms length_compact
#print axioms closes
end W51.WallCompactReset
