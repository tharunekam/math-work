import ParallelBranch
namespace Green14Packed.Sweep.Iteration

structure CounterPlanes where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  touched : Nat

def freezePlanes {α : Type} (t : CounterPlanes) (k : CounterPlanes → α) : α :=
  stage t.b0 fun b0 => stage t.b1 fun b1 => stage t.b2 fun b2 => stage t.b3 fun b3 =>
  stage t.touched fun hit => k ⟨b0,b1,b2,b3,hit⟩

def countWindow (w d r u : Nat) : Nat → CounterPlanes → CounterPlanes
  | 0,t => t
  | n+1,t => freezePlanes t fun v =>
    stage (n*d*w) fun offset =>
    stage (u >>> offset) fun x =>
    stage (v.b0 &&& x) fun carry1 =>
    stage (v.b1 &&& carry1) fun carry2 =>
    stage (v.b2 &&& carry2) fun carry3 =>
    countWindow w d r u n ⟨v.b0 ^^^ x, v.b1 ^^^ carry1, v.b2 ^^^ carry2, v.b3 ^^^ carry3,
      v.touched ||| (r >>> offset)⟩

def stackRows (w r u : Nat) : Nat → CounterPlanes → CounterPlanes
  | 0,z => z
  | n+1,z => freezePlanes z fun total =>
    freezePlanes (countWindow w (n+1) r u 15 ⟨0,0,0,0,0⟩) fun row =>
    stage (n*218*w) fun offset =>
    stage (removeBits (lowMask ((218-14*(n+1))*w)) row.touched) fun active =>
    stackRows w r u n ⟨total.b0 ||| (row.b0 <<< offset), total.b1 ||| (row.b1 <<< offset),
      total.b2 ||| (row.b2 <<< offset), total.b3 ||| (row.b3 <<< offset), total.touched ||| (active <<< offset)⟩

def upperWindow (w mask : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => stage (upperWindow w mask k x) fun y => y ||| ((y <<< (2^k*w)) &&& mask)

def preferRows (w mask bits live : Nat) : Nat :=
  stage (removeBits live bits) fun smaller =>
  stage (lowerWindow w 12 smaller &&& lowMask w) fun existsSmaller =>
  smaller ||| removeBits live (upperWindow w mask 12 existsSmaller)

def expandWinner (w board u winner : Nat) : Nat → Nat → Nat
  | 0,points => points
  | n+1,points => stage (board &&& (winner >>> (n*218*w))) fun anchors =>
    stage (points ||| (u &&& expand anchors ((n+1)*w))) fun next =>
    expandWinner w board u winner n next

def vectorRows (w : Nat) (s : State) : Nat :=
  stage (lowMask (218*w)) fun board =>
  stage (removeBits board (s.red ||| s.blue)) fun unknown =>
  stage (lowMask (3270*w)) fun rowMask =>
  freezePlanes (stackRows w s.red unknown 15 ⟨0,0,0,0,0⟩) fun t =>
  stage (preferRows w rowMask t.b3 t.touched) fun b3 =>
  stage (preferRows w rowMask t.b2 b3) fun b2 =>
  stage (preferRows w rowMask t.b1 b2) fun b1 =>
  stage (preferRows w rowMask t.b0 b1) fun b0 =>
  stage (removeBits b0 (upperWindow w rowMask 12 (b0 <<< w))) fun earliest =>
  expandWinner w board unknown earliest 15 0

theorem vectorRows_sound {w l : Nat} {c : Nat → Bool} (hl : l<w)
    (nr : NoRedTriples c) (nb : NoBlueRuns c) (broadcast : Nat → Nat)
    (sweeps depth : Nat) (s : State)
    (closed : parallelReject w broadcast (vectorRows w) sweeps depth s = true) :
    ¬ Realizes w l c s :=
  parallelReject_sound hl nr nb broadcast (vectorRows w) sweeps depth s closed
#print axioms vectorRows_sound
end Green14Packed.Sweep.Iteration
