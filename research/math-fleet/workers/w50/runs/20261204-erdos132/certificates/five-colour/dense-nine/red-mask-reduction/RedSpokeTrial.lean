module
public import RedMaskReconstruction
public import NineSpokeWeight
public section

namespace Erdos132.RedMask
open Erdos132.Coverage Erdos132.FiveColourRejection Erdos132.NineSpokeWeight

structure Profile where
  a : Nat
  b : Nat
  c : Nat
  blue : Nat
  red : Nat
  deriving DecidableEq

@[expose] def profile (xs : List Nat) : Profile := ⟨xs.count 0,xs.count 1,xs.count 2,xs.count 3,xs.count 4⟩
@[expose] def joined (x y : Profile) : Profile := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.blue+y.blue,x.red+y.red⟩
@[expose] def distanceEdge (s : Chart) (i j : Nat) : Nat :=
  (s.frame.word/5^(edgePos (s.frame.old+1) (min i j) (max i j)))%5
@[expose] def anchorProfile (s : Chart) : Profile :=
  let n := s.frame.old+1
  profile ((List.range n).flatMap fun i => ((List.range n).filter (fun j => decide (i<j))).map fun j => distanceEdge s i j)
@[expose] def radialProfile (n word : Nat) : Profile :=
  profile ((List.range n).map fun j => (digit5 word j).val)

structure Trial where
  chart : Chart
  faceSize : Nat
  prior : Nat
  kind : Nat
  weights : Counts
  cutoff : Nat
  old : Profile
  first : Profile
  rows : List Nat
  keeps : List (Nat×Nat)

@[expose] def indexOK (t : Trial) : Bool :=
  decide (t.old = anchorProfile t.chart) && decide (t.first = radialProfile (t.chart.frame.old+1) t.prior) &&
  (t.faceSize == Erdos132.Coverage.Catalogue.sites ⟨t.chart.frame.source%5525,Nat.mod_lt _ (by decide)⟩)

@[expose] def blueCompatible (s : Chart) (w : Nat) : Bool :=
  let n := s.frame.old+1
  (List.range n).all fun i => (digit5 w i).val != 3 ||
    (List.range n).all fun j => i==j || distanceEdge s i j != 3

@[expose] def qualifies (t : Trial) (w hue : Nat) : Bool :=
  let spoke := radialProfile (t.chart.frame.old+1) w
  let seen := joined t.old spoke
  if t.kind=0 then
    decide (seen.blue+seen.red≤6 ∧ (10-seen.a)+(10-seen.b)+(10-seen.c)≤8 ∧
      t.cutoff≤score t.weights ⟨spoke.a,spoke.b,spoke.c⟩)
  else if t.kind=1 then
    let totals := joined (joined seen t.first) (profile [hue])
    decide (10≤totals.a ∧ 10≤totals.b ∧ 10≤totals.c ∧ 0<totals.blue ∧ 0<totals.red)
  else
    decide (spoke.red=1 ∧ spoke.blue≤1 ∧ (t.old.blue≠0 ∨ spoke.blue=1) ∧
      seen.a≤10 ∧ seen.b≤10 ∧ seen.c≤10) && blueCompatible t.chart w

@[expose] def rowPasses (t : Trial) (z : Nat) : Bool :=
  let word := reconstructed t.chart t.faceSize z
  (List.range (if t.kind=1 then 5 else 1)).all fun c =>
    !(qualifies t word c) || decide ((word,c)∈t.keeps)

@[expose] def complete (t : Trial) : Bool := indexOK t && t.rows.all (rowPasses t)

theorem projected_outcome (t : Trial) (finished : complete t=true) (z : Nat) (prior : z∈t.rows)
    (c : Nat) (bound : c < if t.kind=1 then 5 else 1)
    (yes : qualifies t (reconstructed t.chart t.faceSize z) c=true) :
    (reconstructed t.chart t.faceSize z,c)∈t.keeps := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp finished).2 z prior
  have one := List.all_eq_true.mp h c (List.mem_range.mpr bound)
  simpa [yes] using one

structure Selection where
  arity : Nat
  kind : Nat
  old : Profile
  first : Profile
  weights : Counts
  cutoff : Nat
  masks : List Nat

@[expose] def redCount (n mask : Nat) : Nat :=
  ((List.range n).filter fun i => (mask/2^i)%2==1).length

@[expose] def guard (g : Selection) (mask : Nat) : Bool :=
  let red := redCount g.arity mask
  let white := g.arity-red
  if g.kind=0 then decide (g.old.blue+g.old.red+red≤6 ∧ g.cutoff≤white*largest g.weights)
  else if g.kind=1 then
    let h := joined g.old g.first
    decide (h.blue+h.red+red≤6 ∧ (10-h.a)+(10-h.b)+(10-h.c)≤white+1)
  else decide (red=1)

@[expose] def selectionOK (g : Selection) : Bool :=
  (List.range (2^g.arity)).all fun m => !(guard g m) || decide (m∈g.masks)

theorem included_mask (g : Selection) (verified : selectionOK g=true)
    (m : Nat) (bound : m<2^g.arity) (active : guard g m=true) : m∈g.masks := by
  have h := List.all_eq_true.mp verified m (List.mem_range.mpr bound)
  simpa [active] using h

end Erdos132.RedMask
#print axioms Erdos132.RedMask.projected_outcome
#print axioms Erdos132.RedMask.included_mask
