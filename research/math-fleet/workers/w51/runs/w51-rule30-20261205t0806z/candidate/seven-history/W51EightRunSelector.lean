import W51BlackPairDelay
import W51ForcedWhiteResetTemplate

/-! Exactly eight black ticks: the complete western row at release is
fixed, and seven bits of the original eastern row select one of two
white-run readouts. The seven exceptional residues are precisely those
already classified by W51.BlackPairDelay.worst for a nine-tick driver. -/
namespace W51.EightRunSelector

open W51.SevenHistory W51.PhysicalBlackRun W51.PhysicalRunPair
open W51.ForcedRunJump W51.ForcedRunClock W51.WhiteResetTemplate W51.BlackPairDelay

private theorem driver : ∀ t : Fin 9, (255 : Nat).testBit t.val=decide (t.val<8) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem release_table : ∀ x : Fin 1024,
    (east 255 x.val 8).testBit 0=decide (delay x.val=9) ∧
    (delay x.val≠9 → (east 255 x.val 8).testBit 1=true) := by decide +kernel

/-- The seven low eastern bits select the immediate eastern neighbor at
the first white tick. Whenever it is white, the second neighbor is black. -/
theorem release (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (run : W51.BlackWave.EndRun s T 8 c) :
    let x := pack (fun j => s T (c+((j+1 : Nat) : Int))) 10 0
    s (T+8) (c+1)=decide (delay x=9) ∧ (delay x≠9 → s (T+8) (c+2)=true) := by
  let f (j : Nat) := s T (c+((j+1 : Nat) : Int))
  let x := pack f 10 0
  have wall (j : Nat) (fit : j<9) : (255 : Nat).testBit j=s (T+j) c := by
    rw [driver ⟨j,fit⟩]
    by_cases early : j<8
    · rw [decide_eq_true early,run.1 _ (by omega) (by omega)]
    · rw [decide_eq_false early,show j=8 by omega,run.2]
  have initial (j : Nat) (small : j≤9) : x.testBit j=f j := by
    simpa only [x,Nat.zero_add] using packed_value f 10 0 j (by omega)
  have one := transfer s ev T c 9 255 x wall initial 8 0 (by decide)
  have two := transfer s ev T c 9 255 x wall initial 8 1 (by decide)
  have known := release_table ⟨x,packed_bound f 10 0⟩
  exact ⟨one.symm.trans known.1,fun no => two.symm.trans (known.2 no)⟩

private theorem unique (s : Nat → Int → Bool) (T : Nat) (c : Int) (a b : Nat)
    (one : WhiteRun s T c a) (two : WhiteRun s T c b) : a=b := by
  by_cases lo : a<b
  · have bad := one.2
    rw [two.1 (a+1) (by omega)] at bad
    contradiction
  · by_cases hi : b<a
    · have bad := two.2
      rw [one.1 (b+1) (by omega)] at bad
      contradiction
    · omega

def Readout (special : Bool) (n k : Nat) : Prop :=
  if special then Exact (3*n+1) k else W51.ForcedHalf.First (fun j => n.testBit j) pattern k

/-- Full physical readout for every finite western row of eight-tick
type. The first subsequent black occurs exactly k+1 ticks after release
if and only if the selected arithmetic/template condition holds. -/
theorem clock (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int) (K q k : Nat)
    (finite : ∀ j, K≤j → west s T c 0 j=false) (active : s T c=true)
    (row : packed s T c K=lift 7 q) :
    let x := pack (fun j => s T (c+((j+1 : Nat) : Int))) 10 0
    WhiteRun s (T+8) c k ↔ Readout (decide (delay x=9)) (burst 7 q) k := by
  let x := pack (fun j => s T (c+((j+1 : Nat) : Int))) 10 0
  let n := burst 7 q
  obtain ⟨run,westEnd⟩ := next_white_row s ev T c K 7 q finite active row
  have ended : W51.BlackWave.EndRun s T 8 c := by
    constructor
    · intro u lower upper
      have atTime := run.1 (u-T) (by omega)
      change s (T+(0+(u-T))) c=true at atTime
      rwa [show T+(0+(u-T))=u by omega] at atTime
    · simpa only [drive,Nat.zero_add,Nat.add_assoc] using run.2
  obtain ⟨one,two⟩ := release s ev T c ended
  change s (T+8) (c+1)=decide (delay x=9) at one
  change WhiteRun s (T+8) c k ↔ Readout (decide (delay x=9)) n k
  by_cases special : delay x=9
  · rw [decide_eq_true special] at one ⊢
    change WhiteRun s (T+8) c k ↔ Exact (3*n+1) k
    refine ⟨?_,white_by_black s ev (T+8) c n k westEnd ended.2 one⟩
    intro actual
    obtain ⟨i,ord⟩ := exact_order_exists (3*n+1) (by omega)
    have same := unique s (T+8) c i k (white_by_black s ev (T+8) c n i westEnd ended.2 one ord) actual
    exact same ▸ ord
  · rw [decide_eq_false special] at one ⊢
    exact white_iff_first s ev (T+8) c n k westEnd ended.2 one (two special)

private def seed (n e : Nat) (x : Int) : Bool :=
  if x<0 then n.testBit ((-x-1).toNat) else
  if x=0 then true else e.testBit (x.toNat-1)

private def full (n e : Nat) : Nat → Int → Bool
  | 0,x => seed n e x
  | t+1,x => xor (full n e t (x-1)) (full n e t x || full n e t (x+1))

private theorem bits_west (n e j : Nat) : west (full n e) 0 0 0 j=n.testBit j := by
  change seed n e (0-((j+1 : Nat) : Int))=_
  rw [seed,if_pos (by omega)] <;> congr 1 <;> omega

private theorem bits_east (n e j : Nat) : full n e 0 ((j+1 : Nat) : Int)=e.testBit j := by
  change seed n e ((j+1 : Nat) : Int)=_
  rw [seed,if_neg (by omega),if_neg (by omega)] <;> congr 1 <;> omega

private theorem code (f : Nat → Bool) (n K : Nat) (same : ∀ j, f j=n.testBit j)
    (small : n<2^K) : pack f K 0=n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases low : j<K
  · simpa only [Nat.zero_add,same] using packed_value f K 0 j low
  · have power : 2^K≤2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packed_bound f K 0) power),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small power)]

private theorem day_nine (q e : Nat) (small : e<1024) :
    let n := lift 7 q
    W51.BlackWave.EndRun (full n e) 0 8 0 ∧
      full n e 9 0=xor ((burst 7 q).testBit 0) (decide (delay e=9)) := by
  let n := lift 7 q
  let s := full n e
  have ev : Evolves s := fun _ _ => rfl
  have size : n<2^n := Nat.lt_two_pow_self
  have finite (j : Nat) (outside : n≤j) : west s 0 0 0 j=false := by
    rw [bits_west,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size
      (Nat.pow_le_pow_of_le (by decide) outside))]
  have row : packed s 0 0 n=lift 7 q := code _ n n (bits_west n e) size
  obtain ⟨run,left⟩ := next_white_row s ev 0 0 n 7 q finite rfl row
  have ended : W51.BlackWave.EndRun s 0 8 0 := by
    refine ⟨fun t _ ht => ?_,?_⟩
    · simpa only [drive,Nat.zero_add] using run.1 t (by omega)
    · simpa only [drive,Nat.zero_add] using run.2
  have near := (release s ev 0 0 ended).1
  have encode : pack (fun j => s 0 (0+((j+1 : Nat) : Int))) 10 0=e :=
    code _ e 10 (fun j => by simpa only [Int.zero_add] using bits_east n e j) small
  rw [encode] at near
  have dark : s 8 (-1)=(burst 7 q).testBit 0 := left 0
  have off : s 8 0=false := ended.2
  have right : s 8 1=decide (delay e=9) := near
  refine ⟨ended,?_⟩
  change s 9 0=_
  have update := ev 8 0
  change s 9 0=xor (s 8 (-1)) (s 8 0 || s 8 1) at update
  rwa [dark,off,Bool.false_or,right] at update

/-- At every western input of eight-tick type, the two fixed finite
eastern words 5 and 69 agree through the first six eastern cells, and
give opposite center colors at the following transition. Seven initial
eastern bits are therefore optimal for selecting the white duration. -/
theorem six_bits_insufficient (q : Nat) :
    let n := lift 7 q
    ∃ s u : Nat → Int → Bool, Evolves s ∧ Evolves u ∧
      (∀ j, west s 0 0 0 j=n.testBit j ∧ west u 0 0 0 j=n.testBit j) ∧
      (∀ j, j<6 → s 0 ((j+1 : Nat) : Int)=u 0 ((j+1 : Nat) : Int)) ∧
      W51.BlackWave.EndRun s 0 8 0 ∧ W51.BlackWave.EndRun u 0 8 0 ∧ s 9 0≠u 9 0 := by
  let n := lift 7 q
  obtain ⟨first,early⟩ := day_nine q 5 (by decide)
  obtain ⟨second,late⟩ := day_nine q 69 (by decide)
  have same : ∀ j : Fin 6, (5 : Nat).testBit j.val=(69 : Nat).testBit j.val := by decide
  refine ⟨full n 5,full n 69,fun _ _ => rfl,fun _ _ => rfl,
    fun j => ⟨bits_west _ _ j,bits_west _ _ j⟩,?_,first,second,?_⟩
  · intro j lo
    rw [bits_east,bits_east]
    exact same ⟨j,lo⟩
  · rw [early,late]
    have clean : decide (delay 5=9)=false := by decide +kernel
    have rare : decide (delay 69=9)=true := by decide +kernel
    rw [clean,rare]
    cases (burst 7 q).testBit 0 <;> decide

#print axioms six_bits_insufficient

#print axioms release
#print axioms clock
end W51.EightRunSelector
