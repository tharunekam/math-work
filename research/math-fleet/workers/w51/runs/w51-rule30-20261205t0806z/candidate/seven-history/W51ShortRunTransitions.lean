import W51ShortBlackDistanceLimit
import W51EasternWhiteFront

/-! The same short-black distance spectrum holds for every fixed finite
western input in its black-run residue class. An eastern realization
can be pasted onto the requested western row because the black center
separates the two halves until release. This gives the full
two-consecutive-run relation as an autonomous western comparison. -/
namespace W51.ShortRunTransitions

open W51.SevenHistory W51.PhysicalBlackRun W51.PhysicalRunPair W51.ForcedRunJump
open W51.ShortBlackRelease W51.ShortBlackDistanceLimit W51.ForcedPacked

def Readout (n j k : Nat) : Prop :=
  (∀ i, i<k → cells (fun _ => false) n i 0=decide (j≤i)) ∧
    cells (fun _ => false) n k 0≠decide (j≤k)

private def paste (n : Nat) (east : Int → Bool) (x : Int) :=
  if x<0 then n.testBit ((-x-1).toNat) else if x=0 then true else east x

private def path (f : Int → Bool) : Nat → Int → Bool
  | 0,x => f x
  | t+1,x => xor (path f t (x-1)) (path f t x || path f t (x+1))

private theorem right_agrees (s u : Nat → Int → Bool) (a : Evolves s) (b : Evolves u)
    (r : Nat) (ini : ∀ x, 1≤x → s 0 x=u 0 x)
    (wall : ∀ i, i<r → s i 0=u i 0) :
    ∀ t, t≤r → ∀ x : Int, 1≤x → s t x=u t x := by
  intro t
  induction t with
  | zero => intro _ x pos; exact ini x pos
  | succ t ih =>
    intro early x pos
    have left : s t (x-1)=u t (x-1) := by
      by_cases edge : x=1
      · simpa only [edge,Int.sub_self] using wall t (by omega)
      · exact ih (by omega) (x-1) (by omega)
    rw [a,b,left,ih (by omega) x pos,ih (by omega) (x+1) (by omega)]

private theorem western (n : Nat) (e : Int → Bool) (j : Nat) :
    west (path (paste n e)) 0 0 0 j=n.testBit j := by
  change paste n e (0-((j+1 : Nat) : Int))=_
  rw [paste,if_pos (by omega)] <;> congr 1 <;> omega

private theorem encoded (s : Nat → Int → Bool) (n : Nat) (bits : ∀ j, west s 0 0 0 j=n.testBit j) :
    packed s 0 0 n=n ∧ ∀ j, n≤j → west s 0 0 0 j=false := by
  have bound : n<2^n := Nat.lt_two_pow_self
  have top (j : Nat) (large : n≤j) : n<2^j :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_of_le (by decide) large)
  constructor
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases inside : j<n
    · have eq := packed_value (west s 0 0 0) n 0 j inside
      simpa only [packed,Nat.zero_add,bits] using eq
    · have low := Nat.lt_of_lt_of_le (packed_bound (west s 0 0 0) n 0)
            (Nat.pow_le_pow_of_le (by decide) (by omega : n≤j))
      rw [packed,Nat.testBit_lt_two_pow low,Nat.testBit_lt_two_pow (top j (by omega))]
  · intro j large
    rw [bits,Nat.testBit_lt_two_pow (top j large)]

private theorem launch (s : Nat → Int → Bool) (ev : Evolves s) (d q : Nat) (active : s 0 0=true)
    (bits : ∀ i, west s 0 0 0 i=(lift d q).testBit i) :
    W51.BlackWave.EndRun s 0 (d+1) 0 ∧ ∀ i, west s (d+1) 0 0 i=(burst d q).testBit i := by
  obtain ⟨row,finite⟩ := encoded s (lift d q) bits
  obtain ⟨run,last⟩ := next_white_row s ev 0 0 (lift d q) d q finite active row
  constructor
  · constructor
    · intro t _ hi
      have eq := run.1 t (by omega)
      simpa only [drive,Nat.zero_add] using eq
    · simpa only [drive,Nat.zero_add] using run.2
  · intro i
    simpa only [west,Nat.zero_add,Nat.add_zero] using last i

/-- Every allowed eastern distance is physically attainable for
every western high part q. The output white-run test is valid for all
durations k on that single finite trajectory. -/
theorem realize (d q D : Nat) (short : d+1≤8) (positive : 0<D) (permitted : DistanceSet (d+1) D) :
    ∃ (s : Nat → Int → Bool) (B : Int), Evolves s ∧
      (∀ x, x < -(lift d q : Int)-1 ∨ B<x → s 0 x=false) ∧
      (∀ i, west s 0 0 0 i=(lift d q).testBit i) ∧ W51.BlackWave.EndRun s 0 (d+1) 0 ∧
      FirstEast s (d+1) 0 (D-1) ∧
      ∀ k, WhiteRun s (d+1) 0 k ↔ Readout (burst d q) (D-1) k := by
  obtain ⟨u,B,eu,empty,endU,eastU⟩ := (spectrum (d+1) D (by omega) short positive).mpr permitted
  have uOn : u 0 0=true := endU.1 0 (Nat.zero_le _) (by omega)
  have Bpos : 0≤B := by
    by_cases good : 0≤B
    · exact good
    · rw [empty 0 (Or.inr (by omega))] at uOn
      contradiction
  let n := lift d q
  let s := path (paste n (u 0))
  have es : Evolves s := fun _ _ => rfl
  have westS : ∀ i, west s 0 0 0 i=n.testBit i := western n (u 0)
  have start : s 0 0=true := rfl
  obtain ⟨endS,release⟩ := launch s es d q start westS
  have same := right_agrees s u es eu (d+1)
    (fun x pos => by change paste n (u 0) x=u 0 x; rw [paste,if_neg (by omega),if_neg (by omega)])
    (fun i hi => (endS.1 i (Nat.zero_le _) (by omega)).trans (endU.1 i (Nat.zero_le _) (by omega)).symm)
    (d+1) (Nat.le_refl _)
  have eastS : FirstEast s (d+1) 0 (D-1) := by
    refine ⟨fun i small => ?_,?_⟩
    · exact (same (0+((i+1 : Nat) : Int)) (by omega)).trans (eastU.1 i small)
    · exact (same (0+((D-1+1 : Nat) : Int)) (by omega)).trans eastU.2
  refine ⟨s,B,es,?_,westS,endS,eastS,?_⟩
  · intro x outside
    change paste n (u 0) x=false
    rcases outside with lo | hi
    · rw [paste,if_pos (by omega)]
      have size : n<2^((-x-1).toNat) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n))
        (Nat.pow_le_pow_of_le (by decide) (by change x < -(n : Int)-1 at lo; omega))
      exact Nat.testBit_lt_two_pow size
    · rw [paste,if_neg (by omega),if_neg (by omega)]
      exact empty x (Or.inr hi)
  · intro k
    have off : s (d+1) 0=false := by simpa only [Nat.zero_add] using endS.2
    exact W51.EasternWhiteFront.duration s es (d+1) 0 (burst d q) (D-1) k release eastS off

/-- Exact jointly realizable spatial and temporal transitions after a
black run shorter than nine: the original finite western integer is
fixed and the eastern finite configuration may vary. -/
theorem joint_iff (d q D k : Nat) (short : d+1≤8) (positive : 0<D) :
    (∃ (s : Nat → Int → Bool) (B : Int), Evolves s ∧
      (∀ x, x < -(lift d q : Int)-1 ∨ B<x → s 0 x=false) ∧
      (∀ i, west s 0 0 0 i=(lift d q).testBit i) ∧ W51.BlackWave.EndRun s 0 (d+1) 0 ∧
      FirstEast s (d+1) 0 (D-1) ∧ WhiteRun s (d+1) 0 k) ↔
      DistanceSet (d+1) D ∧ Readout (burst d q) (D-1) k := by
  constructor
  · rintro ⟨s,B,ev,_,bits,ended,near,white⟩
    have active : s 0 0=true := ended.1 0 (Nat.zero_le _) (by omega)
    have ready := (launch s ev d q active bits).2
    have off : s (d+1) 0=false := by simpa only [Nat.zero_add] using ended.2
    exact ⟨physical_distance s ev (d+1) D (by omega) short positive ended near,
      (W51.EasternWhiteFront.duration s ev (d+1) 0 (burst d q) (D-1) k ready near off).mp white⟩
  · rintro ⟨allowed,read⟩
    obtain ⟨s,B,ev,finite,bits,ended,near,clock⟩ := realize d q D short positive allowed
    exact ⟨s,B,ev,finite,bits,ended,near,(clock k).mpr read⟩

#print axioms realize
#print axioms joint_iff
end W51.ShortRunTransitions
