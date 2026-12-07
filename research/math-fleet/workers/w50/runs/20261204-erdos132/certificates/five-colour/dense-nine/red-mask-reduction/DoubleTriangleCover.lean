module
public import RedSpokeTrial
public section
namespace Erdos132.DoubleMatchingCover
open Erdos132.RedMask Erdos132.FiveColourRejection

structure Radial where
  word : Nat
  counts : Profile
  red : Nat
  blue : Nat

structure Sheet where
  anchor : Chart
  old : Profile
  rows : List Radial
  blocked : List (Nat×Nat×Nat)

@[expose] def position (w colour : Nat) : Nat :=
  ((List.range 6).find? (fun i => (digit5 w i).val==colour)).getD 6

@[expose] def validRow (r : Radial) : Bool :=
  decide (r.counts=radialProfile 6 r.word ∧ r.red=position r.word 4 ∧ r.blue=position r.word 3 ∧
      r.counts.red=1 ∧ r.counts.blue≤1)

@[expose] def separated (x y z : Radial) : Bool :=
  decide (x.word<y.word ∧ y.word<z.word ∧ x.red≠y.red ∧ x.red≠z.red ∧ y.red≠z.red ∧
    (x.blue=6 ∨ x.blue≠y.blue) ∧ (x.blue=6 ∨ x.blue≠z.blue) ∧ (y.blue=6 ∨ y.blue≠z.blue))

@[expose] def finish (x y z : Radial) (old : Profile) (a b c : Nat) : Bool :=
  let totals := joined (joined (joined (joined old x.counts) y.counts) z.counts) (profile [a,b,c])
  let blue (r : Radial) (i j : Nat) :=
    (if r.blue<6 then 1 else 0)+(if i=3 then 1 else 0)+(if j=3 then 1 else 0)
  decide (totals.a=10 ∧ totals.b=10 ∧ totals.c=10 ∧ totals.blue=3 ∧ totals.red=3 ∧
      blue x a b≤1 ∧ blue y a c≤1 ∧ blue z b c≤1)

@[expose] def covered (s : Sheet) (x y z : Radial) (a b c : Nat) : Prop :=
  (x.word,y.word,a)∈s.blocked ∨ (x.word,z.word,b)∈s.blocked ∨ (y.word,z.word,c)∈s.blocked

instance decCovered (s : Sheet) (x y z : Radial) (a b c : Nat) : Decidable (covered s x y z a b c) := by
  unfold covered
  infer_instance

@[expose] def tails (s : Sheet) (x y z : Radial) : Bool :=
  (List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
    !(finish x y z s.old a b c) || decide (covered s x y z a b c)

@[expose] def sweep (s : Sheet) : Bool :=
  s.rows.all fun x => s.rows.all fun y => s.rows.all fun z =>
    !(separated x y z) || tails s x y z

@[expose] def checked (s : Sheet) : Bool :=
  decide (s.old=anchorProfile s.anchor) && s.rows.all validRow && sweep s

theorem triple_hit (s : Sheet) (audited : sweep s=true)
    (x y z : Radial) (hx : x∈s.rows) (hy : y∈s.rows) (hz : z∈s.rows)
    (ordered : separated x y z=true) (a b c : Fin 4)
    (balanced : finish x y z s.old a.val b.val c.val=true) : covered s x y z a.val b.val c.val := by
  have fixed := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp audited x hx) y hy) z hz
  have all : tails s x y z=true := by simpa [ordered] using fixed
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all a.val
    (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt)) c.val (List.mem_range.mpr c.isLt)
  simpa [balanced] using h

end Erdos132.DoubleMatchingCover
#print axioms Erdos132.DoubleMatchingCover.triple_hit
