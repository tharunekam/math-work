import TernarySexticTrace
import BareCubicProjectionData323

namespace W102.Sextic323
open W102.TernarySignedDegree W102.TernarySexticTrace W102.BareCubic323

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

inductive H where | a | b | c | d | e | f
inductive Row where | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31 | r32 | r33 | r34 | r35

def h6 (a b c d e f : T) : V H
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f

structure Raw where
  x : V H
  at0 : Point
  at1 : Point
  at2 : Point

def data : Row → Raw
  | .r0 => ⟨h6 1 0 0 0 0 0, v7 2 0 2 2 1 1 2, v7 2 1 0 0 0 0 1, v7 2 1 0 1 0 0 0⟩
  | .r1 => ⟨h6 0 1 0 0 0 0, v7 0 2 0 2 1 1 2, v7 2 0 1 0 1 0 0, v7 2 0 1 0 0 1 0⟩
  | .r2 => ⟨h6 2 1 0 0 0 0, v7 0 1 1 0 0 1 0, v7 2 2 2 1 1 1 0, v7 1 1 1 0 0 0 1⟩
  | .r3 => ⟨h6 0 0 1 0 0 0, v7 2 1 0 1 0 0 0, v7 0 0 0 1 1 0 0, v7 2 1 1 2 1 1 0⟩
  | .r4 => ⟨h6 2 0 1 0 0 0, v7 0 2 1 2 1 1 0, v7 2 1 0 1 0 0 0, v7 1 1 0 1 1 0 0⟩
  | .r5 => ⟨h6 0 2 1 0 0 0, v7 2 0 1 1 0 1 0, v7 0 2 0 0 1 1 2, v7 0 0 1 1 0 0 1⟩
  | .r6 => ⟨h6 0 0 0 1 0 0, v7 0 0 0 0 1 0 1, v7 2 0 1 0 1 0 0, v7 0 0 0 1 1 0 0⟩
  | .r7 => ⟨h6 2 0 0 1 0 0, v7 1 0 2 2 2 1 2, v7 0 1 0 0 1 1 0, v7 1 1 0 1 1 0 0⟩
  | .r8 => ⟨h6 0 2 0 1 0 0, v7 2 0 1 0 1 0 0, v7 2 2 0 2 2 1 2, v7 0 1 2 1 2 1 0⟩
  | .r9 => ⟨h6 1 1 1 1 0 0, v7 1 1 1 1 1 2 0, v7 1 0 0 0 2 0 2, v7 0 1 1 1 2 2 0⟩
  | .r10 => ⟨h6 0 0 2 1 0 0, v7 1 1 0 1 1 0 0, v7 0 0 0 1 1 0 0, v7 1 1 1 2 2 1 0⟩
  | .r11 => ⟨h6 0 0 0 0 1 0, v7 2 0 1 0 0 1 0, v7 0 0 0 0 0 1 1, v7 1 1 1 1 1 2 0⟩
  | .r12 => ⟨h6 2 0 0 0 1 0, v7 0 1 1 0 0 1 0, v7 1 0 2 2 1 2 2, v7 0 1 0 0 1 1 0⟩
  | .r13 => ⟨h6 0 2 0 0 1 0, v7 0 1 1 0 0 1 0, v7 2 0 1 0 0 1 0, v7 2 0 1 1 0 1 0⟩
  | .r14 => ⟨h6 1 1 1 0 1 0, v7 1 1 1 2 2 1 0, v7 0 1 1 1 2 2 0, v7 0 1 2 1 2 1 0⟩
  | .r15 => ⟨h6 0 0 2 0 1 0, v7 0 0 0 1 0 1 1, v7 0 2 2 0 1 2 2, v7 2 0 1 1 0 1 0⟩
  | .r16 => ⟨h6 1 1 0 1 1 0, v7 0 2 1 2 1 1 0, v7 2 1 1 2 1 1 0, v7 1 1 1 2 2 1 0⟩
  | .r17 => ⟨h6 1 0 1 1 1 0, v7 2 2 2 1 1 1 0, v7 0 1 2 1 2 1 0, v7 1 1 2 1 1 1 1⟩
  | .r18 => ⟨h6 0 1 1 1 1 0, v7 0 2 1 2 1 1 0, v7 2 2 2 1 1 1 0, v7 0 2 1 1 1 1 1⟩
  | .r19 => ⟨h6 1 1 1 1 1 0, v7 2 1 1 2 1 1 0, v7 2 0 0 0 2 2 2, v7 1 1 1 1 1 2 0⟩
  | .r20 => ⟨h6 0 0 0 2 1 0, v7 2 0 0 0 1 1 1, v7 0 1 0 0 1 1 0, v7 0 1 1 1 2 2 0⟩
  | .r21 => ⟨h6 0 0 0 0 0 1, v7 0 0 0 0 1 0 1, v7 2 1 0 0 0 0 1, v7 0 0 0 0 0 1 1⟩
  | .r22 => ⟨h6 2 0 0 0 0 1, v7 2 1 0 0 0 0 1, v7 0 2 1 1 1 1 1, v7 1 1 1 0 0 0 1⟩
  | .r23 => ⟨h6 0 2 0 0 0 1, v7 1 1 1 0 0 0 1, v7 0 0 1 1 0 0 1, v7 1 1 2 1 1 1 1⟩
  | .r24 => ⟨h6 0 0 2 0 0 1, v7 0 0 0 1 0 1 1, v7 1 2 2 0 1 1 0, v7 0 0 1 1 0 0 1⟩
  | .r25 => ⟨h6 2 2 2 0 0 1, v7 2 0 0 0 2 2 2, v7 1 0 0 0 2 0 2, v7 2 0 0 0 2 2 0⟩
  | .r26 => ⟨h6 0 0 0 2 0 1, v7 0 0 0 0 1 0 1, v7 0 2 2 2 2 1 0, v7 2 0 0 0 1 1 1⟩
  | .r27 => ⟨h6 1 1 1 2 0 1, v7 1 0 0 0 2 0 2, v7 1 0 2 2 1 2 2, v7 0 2 2 0 1 2 2⟩
  | .r28 => ⟨h6 2 2 2 1 1 1, v7 2 0 0 0 2 2 0, v7 0 2 2 2 2 1 0, v7 1 2 2 0 1 1 0⟩
  | .r29 => ⟨h6 0 0 0 0 2 1, v7 0 0 0 1 0 1 1, v7 0 0 0 0 0 1 1, v7 2 0 0 0 1 1 1⟩
  | .r30 => ⟨h6 1 1 1 0 2 1, v7 2 2 0 2 2 1 2, v7 0 2 2 2 2 1 0, v7 1 0 2 2 2 1 2⟩
  | .r31 => ⟨h6 1 1 1 2 2 1, v7 0 2 0 2 1 1 2, v7 2 0 2 2 1 1 2, v7 2 0 0 0 2 2 2⟩
  | .r32 => ⟨h6 2 1 1 2 2 1, v7 1 0 2 2 1 2 2, v7 2 0 2 2 1 1 2, v7 1 0 2 2 2 1 2⟩
  | .r33 => ⟨h6 1 2 1 2 2 1, v7 0 2 0 2 1 1 2, v7 0 2 0 0 1 1 2, v7 2 2 0 2 2 1 2⟩
  | .r34 => ⟨h6 1 1 2 2 2 1, v7 1 2 2 0 1 1 0, v7 0 2 2 0 1 2 2, v7 0 2 0 0 1 1 2⟩
  | .r35 => ⟨h6 2 2 2 2 2 1, v7 1 1 2 1 1 1 1, v7 2 0 0 0 2 2 0, v7 0 2 1 1 1 1 1⟩

def output (r : Row) : Point := plus (plus (data r).at0 (data r).at1) (data r).at2
def x (r : Row) : V H := (data r).x

def outputSum : List Row → Point
  | [] => origin
  | r::rs => plus (output r) (outputSum rs)

theorem tally_output (L : Point → T) (lin : Additive L) (w : List Row) :
    tally w (fun r => L (output r))=L (outputSum w) := by
  induction w with
  | nil => exact lin.zeroEq.symm
  | cons z zs ih =>
    change L (output z)+tally zs (fun r => L (output r))=L (plus (output z) (outputSum zs))
    rw [ih, lin.plusEq]

structure Certificate (w : List Row) (axisIndex : Coordinate) : Prop where
  mass : tally w (fun _ => 1)=0
  quadratic : ∀ i j, tally w (fun r => x r i*x r j)=0
  image : outputSum w=axis axisIndex 1

structure SignedObservations (L : Point → T) (f : T → V H → T) : Prop where
  at0 : ∀ r, f 0 (x r)=L (data r).at0
  at1 : ∀ r, f 1 (x r)=L (data r).at1
  at2 : ∀ r, f 2 (x r)=L (data r).at2
  other0 : ∀ r, f 0 (neg (x r))=L (data r).at0
  other1 : ∀ r, f 2 (neg (x r))=L (data r).at1
  other2 : ∀ r, f 1 (neg (x r))=L (data r).at2

theorem observations_trace (L : Point → T) (lin : Additive L)
    (a b : V H → T) (p : List (Term H)) (obs : SignedObservations L (verticalModel a b p))
    (r : Row) :
    L (output r)+L (output r)=constantPart p+quadraticPart p (x r) := by
  have h := symmetric_vertical_trace a b p (x r)
  simp only [verticalSum,obs.at0,obs.at1,obs.at2,obs.other0,obs.other1,obs.other2] at h
  simp only [output, lin.plusEq]
  grind

theorem vanish_witness (L : Point → T) (lin : Additive L) (p : List (Term H))
    (fit : ∀ r, L (output r)+L (output r)=constantPart p+quadraticPart p (x r))
    (w : List Row) (i : Coordinate) (cert : Certificate w i) : L (axis i 1)=0 := by
  have h := (tally_congr w fit).trans (tally_quadratic_trace w x cert.mass cert.quadratic (constantPart p) p)
  rw [tally_add,tally_output L lin,cert.image] at h
  grind

end W102.Sextic323
