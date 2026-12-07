import W51TripleItinerary
import W51BitParallel

/-! A transposed certificate for all bounded integer seeds simultaneously.
Each lane is one response code. The low-order block represents time zero
during reconstruction and spatial depth zero during forward evolution. -/
namespace W51.TriplePlanes
open W51.BitParallel (mask inputPlane mask_value variable_value)
open W51.ForcedHalf (Evolves)
open W51.ForcedPacked (tick rows cells physical)
open W51.TripleEscape (good sample freeThree Hit first_witness)
open W51.TripleItinerary (good_head)

private def side (p : Nat) := 2^p
private def read (p x i j : Nat) := x.testBit (j*side p+i)
private def merge (p low high : Nat) := (low &&& mask p) ||| (high <<< side p)

private theorem mask_high (p i j : Nat) : (mask p).testBit ((j+1)*side p+i)=false := by
  rw [mask,Nat.testBit_two_pow_sub_one]
  apply decide_eq_false
  change ¬((j+1)*2^p+i<2^p)
  rw [Nat.succ_mul]
  omega

private theorem read_right (p x i j : Nat) :
    read p (x >>> side p) i j=read p x i (j+1) := by
  simp only [read,Nat.testBit_shiftRight,Nat.succ_mul,
    show side p+(j*side p+i)=j*side p+side p+i by omega]

private theorem read_left_zero (p x i : Nat) (inside : i<side p) :
    read p (x <<< side p) i 0=false := by
  simp only [read,Nat.zero_mul,Nat.zero_add,Nat.testBit_shiftLeft,
    decide_eq_false (show ¬side p≤i by omega),Bool.false_and]

private theorem read_left_succ (p x i j : Nat) :
    read p (x <<< side p) i (j+1)=read p x i j := by
  simp only [read,Nat.testBit_shiftLeft,Nat.succ_mul]
  have high : side p≤j*side p+side p+i := by omega
  rw [decide_eq_true high,Bool.true_and,show j*side p+side p+i-side p=j*side p+i by omega]

private theorem merge_zero (p a b i : Nat) (inside : i<side p) :
    read p (merge p a b) i 0=read p a i 0 := by
  have shift := read_left_zero p b i inside
  change (b <<< side p).testBit i=false at shift
  simp only [read,merge,Nat.zero_mul,Nat.zero_add,Nat.testBit_or,Nat.testBit_and,
    mask_value p i inside,shift,Bool.and_true,Bool.or_false]

private theorem merge_succ (p a b i j : Nat) :
    read p (merge p a b) i (j+1)=read p b i j := by
  have shift := read_left_succ p b i j
  change (b <<< side p).testBit ((j+1)*side p+i)=_ at shift
  simp only [read,merge,Nat.testBit_or,Nat.testBit_and,mask_high,shift,Bool.and_false,Bool.false_or]

private def stack (p : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,t => merge p (f t) (stack p f n (t+1))

private theorem stack_value (p : Nat) (f : Nat → Nat) (n t i j : Nat)
    (inLane : i<side p) (before : j<n) : read p (stack p f n t) i j=(f (t+j)).testBit i := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [stack,merge_zero p _ _ i inLane] <;> rfl
    | succ j =>
      rw [stack,merge_succ,ih (t+1) j (by omega),show t+1+j=t+(j+1) by omega]

private def responseBit (p block bit : Nat) : Nat :=
  if bit<p then inputPlane p bit else if block.testBit (bit-p) then mask p else 0

private theorem response_value (p block bit i : Nat) (inLane : i<side p) :
    (responseBit p block bit).testBit i=(side p*block+i).testBit bit := by
  rw [show side p*block+i=2^p*block+i by rfl,Nat.testBit_two_pow_mul_add block inLane bit]
  by_cases small : bit<p
  · simp only [responseBit,if_pos small,variable_value p bit i inLane]
  · simp only [responseBit,if_neg small]
    cases h : block.testBit (bit-p)
    · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit]
    · simp only [if_true,mask_value p i inLane]

private def timeBlock (p block t : Nat) : Nat :=
  let bit := responseBit p block (t/3)
  if t%3=2 then mask p ^^^ bit else bit

private theorem time_value (p block t i : Nat) (inLane : i<side p) :
    (timeBlock p block t).testBit i =
      (if t%3=2 then !(side p*block+i).testBit (t/3) else (side p*block+i).testBit (t/3)) := by
  unfold timeBlock
  by_cases q : t%3=2
  · simp only [if_pos q,Nat.testBit_xor,mask_value p i inLane,response_value p block _ i inLane]
    cases (side p*block+i).testBit (t/3) <;> rfl
  · simp only [if_neg q,response_value p block _ i inLane]

private def west (p e c : Nat) := (c >>> side p) ^^^ (c ||| e)
private def recover (p : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,e,c => merge p c (recover p n c (west p e c))

private def eastern (X : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | j+1,t => X t j

private theorem inverse {X} (ev : Evolves (fun _ => false) X) (j t : Nat) :
    X t (j+1)=xor (X (t+1) j) (X t j || eastern X j t) := by
  have undo (a b : Bool) : a=xor (xor a b) b := by cases a <;> cases b <;> rfl
  cases j with
  | zero => rw [ev.1]; exact undo _ _
  | succ j => rw [ev.2]; exact undo _ _

private theorem recover_low {X} (ev : Evolves (fun _ => false) X) (p i n : Nat) (inLane : i<side p)
    (j e c : Nat) (observed : ∀ t,t<n →
      read p e i t=eastern X j t ∧ read p c i t=X t j)
    (d : Nat) (low : d<n) : read p (recover p n e c) i d=X 0 (j+d) := by
  induction n generalizing j e c d with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => rw [recover,merge_zero p _ _ i inLane]; exact (observed 0 (by omega)).2
    | succ d =>
      have deeper (t : Nat) (early : t<n) :
          read p c i t=eastern X (j+1) t ∧ read p (west p e c) i t=X t (j+1) := by
        have now := observed t (by omega)
        have next := observed (t+1) (by omega)
        refine ⟨now.2,?_⟩
        have shifted := read_right p c i t
        change (c >>> side p).testBit (t*side p+i)=_ at shifted
        change ((c >>> side p) ^^^ (c ||| e)).testBit (t*side p+i)=_
        rw [Nat.testBit_xor,Nat.testBit_or,shifted]
        change xor (read p c i (t+1)) (read p c i t || read p e i t)=_
        rw [next.2,now.2,now.1]
        exact (inverse ev j t).symm
      rw [recover,merge_succ,ih (j+1) c (west p e c) deeper d (by omega)]
      rw [show j+1+d=j+(d+1) by omega]

private theorem recover_high (p i n e c d : Nat) (past : n≤d) :
    read p (recover p n e c) i d=false := by
  induction n generalizing e c d with
  | zero => exact Nat.zero_testBit _
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d => rw [recover,merge_succ,ih _ _ _ (by omega)]

def witnessCode (n k : Nat) :=
  W51.SevenHistory.pack (fun j => decide (sample n j%8=1)) k 0

theorem code_value (n k j : Nat) (small : j<k) :
    (witnessCode n k).testBit j=decide (sample n j%8=1) := by
  simpa only [witnessCode,Nat.zero_add] using
    W51.SevenHistory.packed_value (fun j => decide (sample n j%8=1)) k 0 j small

def start (p block k : Nat) :=
  recover p (3*k) 0 (stack p (timeBlock p block) (3*k) 0)

private theorem reconstructed (p block k n i : Nat) (inLane : i<side p)
    (small : n<2^(3*k)) (code : side p*block+i=witnessCode n k)
    (stays : ∀ j,j<k → good (sample n j)=true) :
    ∀ j,read p (start p block k) i j=n.testBit j := by
  let X := cells (fun _ => false) n
  intro j
  by_cases low : j<3*k
  · have obs (t : Nat) (early : t<3*k) :
        read p 0 i t=eastern X 0 t ∧
        read p (stack p (timeBlock p block) (3*k) 0) i t=X t 0 := by
      refine ⟨Nat.zero_testBit _,?_⟩
      have smallq : t/3<k := by omega
      rw [stack_value p _ _ _ i t inLane early,Nat.zero_add,time_value p block t i inLane,
        code,code_value n k _ smallq]
      have signal := good_head n (t/3) (t%3) (stays _ smallq) (by omega)
      rw [show 3*(t/3)+t%3=t by omega] at signal
      exact signal.symm
    have value := recover_low (physical (fun _ => false) n) p i (3*k) inLane 0 0
      (stack p (timeBlock p block) (3*k) 0) obs j low
    simpa only [start,Nat.zero_add] using value
  · have bounds : n<2^j := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_of_le (by decide) (by omega))
    rw [start,recover_high _ _ _ _ _ _ (by omega),Nat.testBit_lt_two_pow bounds]

private def gridStep (p x : Nat) := (x >>> side p) ^^^ (x ||| (x <<< side p))
private def gridThree (p x : Nat) := gridStep p (gridStep p (gridStep p x))

private theorem grid_step (p i x n : Nat) (inLane : i<side p)
    (rep : ∀ j,read p x i j=n.testBit j) :
    ∀ j,read p (gridStep p x) i j=(tick false n).testBit j := by
  intro j
  have sides (d : Nat) : read p (gridStep p x) i d =
      xor (read p (x >>> side p) i d) (read p x i d || read p (x <<< side p) i d) := by
    simp only [gridStep,read,Nat.testBit_xor,Nat.testBit_or]
  cases j with
  | zero =>
    have wall := (physical (fun _ => false) n).1 0
    change (tick false n).testBit 0=xor (n.testBit 1) (n.testBit 0 || false) at wall
    rw [sides,read_right,read_left_zero p x i inLane,rep,rep,wall]
  | succ j =>
    have next := (physical (fun _ => false) n).2 0 j
    change (tick false n).testBit (j+1)=xor (n.testBit (j+2)) (n.testBit (j+1) || n.testBit j) at next
    rw [sides,read_right,read_left_succ,rep,rep,rep,next]

private theorem grid_three (p i x n : Nat) (inLane : i<side p)
    (rep : ∀ j,read p x i j=n.testBit j) :
    ∀ j,read p (gridThree p x) i j=(freeThree n).testBit j :=
  grid_step p i _ _ inLane (grid_step p i _ _ inLane (grid_step p i _ _ inLane rep))

private def keep (p grid prior : Nat) :=
  let mid := grid >>> side p
  prior &&& ((mask p ^^^ mid) &&& (grid ^^^ (mid >>> side p)))

private theorem single_bits (n : Nat) (stays : good n=true) :
    n.testBit 1=false ∧ xor (n.testBit 0) (n.testBit 2)=true := by
  have digit : n%8=1 ∨ n%8=4 := of_decide_eq_true stays
  have bit (j : Nat) (lower : j<3) : (n%8).testBit j=n.testBit j := by
    change (n%2^3).testBit j=n.testBit j
    rw [Nat.testBit_mod_two_pow,decide_eq_true lower,Bool.true_and]
  rw [←bit 0 (by decide),←bit 1 (by decide),←bit 2 (by decide)]
  rcases digit with h|h <;> rw [h] <;> decide

private theorem keep_bit (p i grid n prior : Nat) (inLane : i<side p)
    (rep : ∀ j,read p grid i j=n.testBit j) (alive : prior.testBit i=true)
    (stays : good n=true) : (keep p grid prior).testBit i=true := by
  obtain ⟨middle,opposite⟩ := single_bits n stays
  have one := read_right p grid i 0
  have two := (read_right p (grid >>> side p) i 0).trans (read_right p grid i 1)
  change (grid >>> side p).testBit i=read p grid i 1 at one
  change ((grid >>> side p) >>> side p).testBit i=read p grid i 2 at two
  have base : grid.testBit i=n.testBit 0 := rep 0
  simp only [keep,Nat.testBit_and,Nat.testBit_xor,alive,mask_value p i inLane,one,two,
    rep,base,middle,opposite] <;> rfl

private def advance (p : Nat) : Nat → Nat → Nat → Nat
  | 0,_,alive => alive
  | t+1,x,alive => advance p t (gridThree p x) (keep p x alive)

private theorem later (n j : Nat) : sample (freeThree n) j=sample n (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg freeThree ih

private theorem advance_bit (p i h x n alive : Nat) (inLane : i<side p)
    (rep : ∀ j,read p x i j=n.testBit j) (prior : alive.testBit i=true)
    (stays : ∀ j,j<h → good (sample n j)=true) :
    (advance p h x alive).testBit i=true := by
  induction h generalizing x n alive with
  | zero => exact prior
  | succ h ih =>
    apply ih (gridThree p x) (freeThree n) (keep p x alive)
    · exact grid_three p i x n inLane rep
    · exact keep_bit p i x n alive inLane rep prior (stays 0 (by omega))
    · intro j before
      rw [later]
      exact stays _ (by omega)

/-- Each set bit represents a bounded seed that survives all h complete
triples. The block fixes the high bits of the response code. -/
def survivors (p block k h : Nat) := advance p h (start p block k) (mask p)

def blocksOK (p k h : Nat) : Nat → Nat → Bool
  | _,0 => true
  | a,t+1 => decide (survivors p a k h=0) && blocksOK p k h (a+1) t

theorem block_sound (p k h a t b : Nat) (inside : a≤b ∧ b<a+t)
    (verified : blocksOK p k h a t=true) : survivors p b k h=0 := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    change (decide (survivors p a k h=0) && blocksOK p k h (a+1) t)=true at verified
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp verified
    by_cases same : b=a
    · rw [same]; exact of_decide_eq_true first
    · exact ih (a+1) (by constructor <;> omega) rest

theorem blocks_join (p k h a l r : Nat)
    (left : blocksOK p k h a l=true) (right : blocksOK p k h (a+l) r=true) :
    blocksOK p k h a (l+r)=true := by
  induction l generalizing a with
  | zero => exact right
  | succ l ih =>
    change (decide (survivors p a k h=0) && blocksOK p k h (a+1) l)=true at left
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp left
    rw [show l+1+r=(l+r)+1 by omega]
    change (decide (survivors p a k h=0) && blocksOK p k h (a+1) (l+r))=true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨first,ih (a+1) rest ?_⟩
    simpa only [show (a+1)+l=a+(l+1) by omega] using right

theorem present (p b k h n i : Nat) (time : k≤h)
    (valid : i<2^p) (small : n<2^(3*k)) (code : 2^p*b+i=witnessCode n k)
    (stays : ∀ j,j<h → good (sample n j)=true) :
    (survivors p b k h).testBit i=true :=
  advance_bit p i h (start p b k) n (mask p) valid
    (reconstructed p b k n i valid small code (fun j hj => stays j (by omega)))
    (mask_value p i valid) stays

/-- A zero mask in every code block excludes every initial integer
below the stated digit cutoff. All range and lane validity conditions
are discharged before examining a computed Boolean. -/
theorem escape_of_blocks (p k h num : Nat) (time : k≤h)
    (cover : 2^k≤num*2^p) (checked : blocksOK p k h 0 num=true)
    (n : Nat) (small : n<2^(3*k)) : ∃ j,j<h ∧ good (sample n j)=false := by
  classical
  by_contra no
  have stays (j : Nat) (before : j<h) : good (sample n j)=true := by
    cases e : good (sample n j) with
    | false => exact False.elim (no ⟨j,before,e⟩)
    | true => rfl
  let code := witnessCode n k
  let i := code%side p
  let b := code/side p
  have positive : 0<side p := Nat.two_pow_pos _
  have valid : i<side p := Nat.mod_lt _ positive
  have below : code<2^k := W51.SevenHistory.packed_bound _ _ _
  have index : b<num := (Nat.div_lt_iff_lt_mul positive).mpr (lt_of_lt_of_le below cover)
  have join : side p*b+i=witnessCode n k := Nat.div_add_mod _ _
  have rep := reconstructed p b k n i valid small join (fun j early => stays j (by omega))
  have alive := advance_bit p i h (start p b k) n (mask p) valid rep (mask_value p i valid) stays
  change (survivors p b k h).testBit i=true at alive
  rw [block_sound p k h 0 num b (by constructor <;> omega) checked,Nat.zero_testBit] at alive
  contradiction

theorem least_exit (n j : Nat) (bad : good (sample n j)=false) :
    ∃ k,k≤j ∧ (∀ i,i<k → good (sample n i)=true) ∧ good (sample n k)=false := by
  classical
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases earlier : ∃ i,i<j ∧ good (sample n i)=false
    · obtain ⟨i,lt,off⟩ := earlier
      obtain ⟨k,le,before,ex⟩ := ih i lt off
      exact ⟨k,by omega,before,ex⟩
    · refine ⟨j,Nat.le_refl _,?_,bad⟩
      intro i small
      cases e : good (sample n i) with
      | false => exact False.elim (earlier ⟨i,small,e⟩)
      | true => rfl

theorem deadline_of_blocks (p k h num : Nat) (time : k≤h)
    (cover : 2^k≤num*2^p) (checked : blocksOK p k h 0 num=true)
    (n : Nat) (small : n<2^(3*k)) : ∃ t,t≤3*h+1 ∧ Hit (4*n) t := by
  obtain ⟨j,early,bad⟩ := escape_of_blocks p k h num time cover checked n small
  obtain ⟨x,le,before,outside⟩ := least_exit n j bad
  have event := (first_witness n x before outside).1
  refine ⟨_,?_,event⟩
  change 3*x+W51.TripleEscape.delay (sample n x)≤3*h+1
  unfold W51.TripleEscape.delay
  split <;> omega

#print axioms present
#print axioms least_exit
#print axioms block_sound
#print axioms blocks_join
#print axioms escape_of_blocks
#print axioms deadline_of_blocks
end W51.TriplePlanes
