import BitTransfer

/-! A weighted certificate for a lower band. Scan its seventeen rows. Each step chooses
the complete group of V pentominoes anchored in this row, carrying occupied cells in
the next two rows. Incoming and emitted digits belong to the two cut columns. -/
namespace CapDP.LowerBand
open CapDP.GeometryTransfer CapDP.BitTransfer

structure Stage where
  pool : List CapDP.GeometryTransfer.Group
  fixed : Nat

structure Mark where
  input : Nat
  output : Nat
  low : Nat
  high : Nat
  holes : Nat
  deriving DecidableEq

def FitsRow (lo hi d f : Nat) (g : Bits) : Prop :=
  (lo &&& g.x)=0 ∧ (hi &&& g.y)=0 ∧ ((d ||| f) &&& (lo ||| g.x))=0

instance (lo hi d f : Nat) (g : Bits) : Decidable (FitsRow lo hi d f g) := by
  unfold FitsRow
  infer_instance

def observe (width lo hi d f : Nat) (g : Bits) : Mark :=
  let filled := d ||| f ||| lo ||| g.x
  ⟨d,(filled / 2^width)%4,hi ||| g.y,g.z,
    ((List.range width).filter (fun c => !filled.testBit c)).length⟩

def choices (width lo hi : Nat) (s : Stage) : List Mark :=
  (List.range 4).flatMap fun d =>
    ((enumerate s.pool).filter (fun g => decide (FitsRow lo hi d s.fixed g))).map
      (observe width lo hi d s.fixed)

def Physical (width lo hi : Nat) (s : Stage) (a : Mark) : Prop :=
  ∃ d < 4, ∃ g ∈ groups s.pool, FitsRow lo hi d s.fixed (pack g) ∧
    observe width lo hi d s.fixed (pack g)=a

theorem choice_iff (width lo hi : Nat) (s : Stage) (a : Mark) :
    a ∈ choices width lo hi s ↔ Physical width lo hi s a := by
  constructor
  · intro h
    obtain ⟨d,hd,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hit
    obtain ⟨enum,fit⟩ := List.mem_filter.mp hb
    obtain ⟨g,hg,rfl⟩ := (enumerate_spec _ _).mp enum
    exact ⟨d,List.mem_range.mp hd,g,hg,of_decide_eq_true fit,eq⟩
  · rintro ⟨d,hd,g,hg,fit,rfl⟩
    exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,List.mem_map.mpr
      ⟨pack g,List.mem_filter.mpr ⟨(enumerate_spec ..).mpr ⟨g,hg,rfl⟩,decide_eq_true fit⟩,rfl⟩⟩

/-- Each nonzero wire stores 32 times a node identifier plus its nonnegative edge cost.
Identifier zero rejects and identifier one accepts at the end of a word. -/
/-- A random-access edge function. The kernel checks only queried wires; a
complete decoded array is not needed at every band transition. -/
abbrev Table := Nat → Nat → Nat

def tableOfArray (t : Array (Array Nat)) : Table := fun n d =>
  ((t[n]?).getD #[])[d]?.getD 0

def edge (t : Table) (n d : Nat) : Nat :=
  if n=0 then 0 else t n d

structure State where
  source : Nat
  target : Nat
  low : Nat
  high : Nat
  paid : Nat
  claimed : Nat
  deriving DecidableEq

def move (t : Table) (q : State) (a : Mark) : State :=
  let x := edge t q.source a.input
  let y := edge t q.target a.output
  ⟨x/32,y/32,a.low,a.high,q.paid+x%32+a.holes,q.claimed+y%32⟩

def initial (source target : Nat) : State :=
  ⟨source/32,target/32,0,0,source%32,target%32⟩

inductive RowsRun (t : Table) (w : Nat) : List Stage → State → State → Prop
  | stop (q : State) : RowsRun t w [] q q
  | step {s : Stage} {ss : List Stage} {q finish : State} {a : Mark}
      (physical : Physical w q.low q.high s a)
      (tail : RowsRun t w ss (move t q a) finish) : RowsRun t w (s::ss) q finish

theorem start_live {t w ss q f} (h : RowsRun t w ss q f) (live : f.source ≠ 0) :
    q.source ≠ 0 := by
  induction h with
  | stop => exact live
  | @step s ss q finish a valid tail ih =>
    have next : (move t q a).source ≠ 0 := by apply ih; assumption
    intro dead
    apply next
    simp [move,edge,dead]

theorem paid_mono {t w ss q f} (h : RowsRun t w ss q f) : q.paid ≤ f.paid := by
  induction h with
  | stop => exact le_rfl
  | @step s ss q finish a valid tail ih =>
    exact le_trans (show q.paid ≤ (move t q a).paid by
      change q.paid ≤ q.paid+_+_
      omega) ih

def checked (t : Table) (w cap : Nat) : List Stage → State → Bool
  | [], q => if q.source=0 ∨ cap<q.paid then true
      else decide (q.low≠0 ∨ q.high≠0 ∨ (q.target=1 ∧ q.claimed≤q.paid))
  | s::ss, q => if q.source=0 ∨ cap<q.paid then true
      else (choices w q.low q.high s).all fun a => checked t w cap ss (move t q a)

/-- For every compatible physical row group history, the target lower bound
covers the emitted word at a cost no larger than the source bound plus the
holes in the newly finalized columns. All accepting words end after both
carried rows have emptied. -/
theorem checked_sound {t w cap ss q f} (pass : checked t w cap ss q=true)
    (path : RowsRun t w ss q f) (accept : f.source=1) (budget : f.paid≤cap)
    (bottom : f.low=0) (flush : f.high=0) :
    f.target=1 ∧ f.claimed≤f.paid := by
  have live : f.source ≠ 0 := by omega
  induction path with
  | stop q =>
    have guard' : ¬ (q.source=0 ∨ cap<q.paid) := by omega
    simp only [checked,if_neg guard',decide_eq_true_eq] at pass
    rcases pass with bad | bad | answer
    · exact False.elim (bad bottom)
    · exact False.elim (bad flush)
    · exact answer
  | @step s ss q f a phys tail ih =>
    have full := RowsRun.step phys tail
    have source := start_live full live
    have low := (paid_mono full).trans budget
    have guard' : ¬ (q.source=0 ∨ cap<q.paid) := by omega
    simp only [checked,if_neg guard',List.all_eq_true] at pass
    apply ih <;> first | exact pass a ((choice_iff ..).mpr phys) | assumption

def stages (w : Nat) (incoming : List Nat) : List Stage :=
  (List.range 17).map fun r =>
    ⟨if r<15 then tilesAt w else [], (incoming[r]?.getD 0)⟩

end CapDP.LowerBand
