import W51ForcedPhysicalBlackRun
import W51BlackWave

/-! Determine the first subsequent black tick after the eastern
white-black reset produced by nine black ticks. The nine-tick reset
is the sponsor's BlackRuns result. The scalar near-white and black
run orders on the singleton are in onebluecloud's RunReadoutFactors. -/
namespace W51.PhysicalRunPair

open W51.ForcedPacked W51.ForcedRunClock W51.InitialValuation W51.PhysicalBlackRun

def WhiteRun (s : Nat → Int → Bool) (T : Nat) (c : Int) (d : Nat) : Prop :=
  (∀ j, j≤d → s (T+j) c=false) ∧ s (T+(d+1)) c=true

private theorem center_next (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T t : Nat) (c : Int) : s (T+(t+1)) c=xor (west s T c t 0) (s (T+t) c || s (T+t) (c+1)) :=
  ev (T+t) c

private theorem east_stays (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (t : Nat) (c : Int) (white : s t c=false) (black : s t (c+1)=true) :
    s (t+1) (c+1)=true := by
  rw [ev,show c+1-1=c by omega,white,black] <;> rfl

/-- A white observed site with a black immediate eastern neighbor
has exactly d+1 consecutive whites, where d is the order of 3n+1. -/
theorem white_by_black (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (n d : Nat) (init : ∀ j, west s T c 0 j=n.testBit j)
    (white : s T c=false) (east : s T (c+1)=true) (val : Exact (3*n+1) d) :
    WhiteRun s T c d := by
  let w := drive s T c
  have obs := first_change true n d val.1 val.2
  have read (t : Nat) : west s T c t 0=(rows w n t).testBit 0 := west_rows s ev T c n init t 0
  have track (t : Nat) (low : t≤d) :
      s (T+t) c=false ∧ s (T+t) (c+1)=true ∧ rows w n t=rows (fun _ => false) n t := by
    induction t with
    | zero => exact ⟨white,east,rfl⟩
    | succ t ih =>
      obtain ⟨off,right,same⟩ := ih (by omega)
      have wall : west s T c t 0=true :=
        (read t).trans ((congrArg (fun v : Nat => v.testBit 0) same).trans (obs.1 t (by omega)))
      refine ⟨?_,east_stays s ev (T+t) c off right,?_⟩
      · rw [center_next s ev T t c,wall,off,right] <;> rfl
      · change tick (s (T+t) c) (rows w n t)=tick false (rows (fun _ => false) n t)
        rw [same,off]
  refine ⟨fun j hj => (track j hj).1,?_⟩
  obtain ⟨off,right,same⟩ := track d (Nat.le_refl _)
  have wall : west s T c d 0=false := by
    have neq : west s T c d 0≠true := fun eq =>
      obs.2 (((congrArg (fun v : Nat => v.testBit 0) same).symm.trans (read d).symm).trans eq)
    cases h : west s T c d 0 <;> simp_all
  rw [center_next s ev T d c,wall,off,right] <;> rfl

/-- When the two eastern cells reset to white and black, a black
western low bit ends the white run after one tick. Otherwise the
remaining white run is governed by the autonomous white-wall update. -/
theorem white_by_pair (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (n : Nat) (init : ∀ j, west s T c 0 j=n.testBit j)
    (white : s T c=false) (right : s T (c+1)=false) (two : s T (c+2)=true) :
    (n.testBit 0=true → WhiteRun s T c 0) ∧
      (n.testBit 0=false → ∀ e, Exact (3*tick false n+1) e → WhiteRun s T c (e+1)) := by
  have transition : s (T+1) c=n.testBit 0 := by
    have eq := center_next s ev T 0 c
    change s (T+1) c=xor (west s T c 0 0) (s T c || s T (c+1)) at eq
    rw [init,white,right] at eq
    simpa only [Bool.false_or,Bool.xor_false] using eq
  have rightNext : s (T+1) (c+1)=true := by
    rw [ev,show c+1-1=c by omega,show c+1+1=c+2 by omega,white,right,two] <;> rfl
  constructor
  · intro on
    refine ⟨?_,transition.trans on⟩
    intro j small
    rwa [show j=0 by omega,Nat.add_zero]
  · intro off e ord
    have nextSeed (j : Nat) : west s (T+1) c 0 j=(tick false n).testBit j := by
      have eq := west_rows s ev T c n init 1 j
      change west s (T+1) c 0 j=(tick (s T c) n).testBit j at eq
      rwa [white] at eq
    have next := white_by_black s ev (T+1) c (tick false n) e nextSeed (transition.trans off) rightNext ord
    constructor
    · intro j size
      cases j with
      | zero => exact white
      | succ j =>
        have eq := next.1 j (by omega)
        rwa [show T+1+j=T+(j+1) by omega] at eq
    · have found := next.2
      rwa [show T+1+(e+1)=T+(e+1+1) by omega] at found

/-- After any matched black run of at least nine ticks, the succeeding
white length is a function of d and q alone, for every eastern row. -/
theorem after_long_black (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (K d q : Nat) (finite : ∀ j, K≤j → west s T c 0 j=false)
    (active : s T c=true) (row : packed s T c K=W51.ForcedRunJump.lift d q)
    (long : 9≤d+1) :
    let B := T+(d+1)
    let n := W51.ForcedRunJump.burst d q
    (n.testBit 0=true → WhiteRun s B c 0) ∧
      (n.testBit 0=false → ∀ e, Exact (3*tick false n+1) e → WhiteRun s B c (e+1)) := by
  obtain ⟨run,westEnd⟩ := next_white_row s ev T c K d q finite active row
  have ended : W51.BlackWave.EndRun s T (d+1) c := by
    constructor
    · intro t lower upper
      have atTime := run.1 (t-T) (by omega)
      change s (T+(0+(t-T))) c=true at atTime
      rwa [show T+(0+(t-T))=t by omega] at atTime
    · simpa only [drive,Nat.zero_add,Nat.add_assoc] using run.2
  obtain ⟨right,two,_,_,_⟩ := W51.BlackWave.release s ev T (d+1) c ended long
  exact white_by_pair s ev (T+(d+1)) c _ westEnd ended.2 right two

#print axioms white_by_black
#print axioms white_by_pair
#print axioms after_long_black
end W51.PhysicalRunPair
