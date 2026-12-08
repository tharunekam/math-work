import H1Test

namespace OMA.Erdos142P21

namespace Erdos142Interval90.WindowFront
open FourTermInterval Erdos142Interval90.RankedTails Erdos142Interval90.PackedLeft

/-- Select the first `depth` decisions of the prefix tree; earlier successful prunings still apply. -/
def branch (p : Pool) (rows : Nat → List (Filter p)) (test : Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, n, front, k, live => visit p rows test n front k live
  | _+1, _, n, front, 0, live => visit p rows test n front 0 live
  | _+1, _, 0, _, _+1, _ => true
  | depth+1, path, n+1, front, k+1, live =>
    let board := ImplicitTwelve.permitted front
    let insert := front ||| 2^n
    live == 0 || (decide (upper (n+1) board < k+1) ||
      if path % 2 = 0 then branch p rows test depth (path/2) n front (k+1) live
      else !(board.testBit n) || branch p rows test depth (path/2) n insert k (filterRows insert (rows n) live))

theorem join (p : Pool) (rows : Nat → List (Filter p)) (test : Nat → Bool) (depth n front k live : Nat)
    (cert : ∀ path, path < 2^depth → branch p rows test depth path n front k live = true) :
    visit p rows test n front k live = true := by
  induction depth generalizing n front k live with
  | zero => exact cert 0 (by decide)
  | succ d ih =>
    cases k with
    | zero => exact cert 0 (Nat.two_pow_pos _)
    | succ k =>
      cases n with
      | zero => rfl
      | succ n =>
        by_cases e : live = 0
        · simp [visit,e]
        by_cases cut : upper (n+1) (ImplicitTwelve.permitted front) < k+1
        · simp [visit,cut]
        simp only [visit,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.and_eq_true]
        right; right; constructor
        · apply ih
          intro j hj
          have b : 2*j < 2^(d+1) := by rw [Nat.pow_succ]; omega
          have v := cert (2*j) b
          simpa [branch,e,cut] using v
        · by_cases blocked : (ImplicitTwelve.permitted front).testBit n = false
          · left; simp [blocked]
          · right; apply ih
            intro j hj
            have b : 2*j+1 < 2^(d+1) := by rw [Nat.pow_succ]; omega
            have v := cert (2*j+1) b
            have i : (2*j+1)/2=j := by omega
            have odd : (2*j+1)%2 ≠ 0 := by omega
            simpa [branch,e,cut,blocked,odd,i] using v

end Erdos142Interval90.WindowFront

namespace Erdos142Interval90.SuffixWindow
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns Erdos142Interval90.RankedTails
open Erdos142Interval90.PackedLeft Erdos142Interval90.PhysicalDecision

/-- Column j over the words with `n` low bits and fixed remaining bits `hiBits`. -/
def col (n hiBits j : Nat) : Nat :=
  if j < n then column n j else if hiBits.testBit (j-n) then 2^(2^n)-1 else 0

theorem col_at (n w j : Nat) : (col n (w >>> n) j).testBit (w % 2^n) = w.testBit j := by
  have small : w % 2^n < 2^n := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases lo : j < n
  · simp [col, lo, column_get n j _ lo small, Nat.testBit_mod_two_pow]
  · have h : n+(j-n)=j := by omega
    simp only [col,if_neg lo,Nat.testBit_shiftRight,h]
    cases w.testBit j <;> simp [Nat.testBit_two_pow_sub_one,small]

def blocked (c : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,d) :: rs => (((c a &&& c (a+d)) &&& c (a+2*d)) &&& c (a+3*d)) ||| blocked c rs

theorem blocked_clear {s : Nat → Bool} (free : Free s 23) (n : Nat) (rs : List (Nat × Nat))
    (legal : ∀ r ∈ rs, legalAP 23 r = true) :
    (blocked (col n (mask s 0 23 >>> n)) rs).testBit (mask s 0 23 % 2^n) = false := by
  induction rs with
  | nil => simp [blocked]
  | cons r rs ih =>
    obtain ⟨a,d⟩ := r
    have tail := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    obtain ⟨positive, last⟩ := of_decide_eq_true (legal (a,d) (by simp))
    have a0 : a < 23 := by omega
    have a1 : a+d < 23 := by omega
    have a2 : a+2*d < 23 := by omega
    simp only [blocked, Nat.testBit_or, Nat.testBit_and, tail, Bool.or_false, col_at,
      mask_testBit s 0 23 a a0, mask_testBit s 0 23 (a+d) a1,
      mask_testBit s 0 23 (a+2*d) a2, mask_testBit s 0 23 (a+3*d) last, Nat.zero_add]
    cases b0 : s a <;> cases b1 : s (a+d) <;> cases b2 : s (a+2*d) <;> cases b3 : s (a+3*d) <;>
      first | rfl | exact (free a d positive last b0 b1 b2 b3).elim

theorem col_count (s : Nat → Bool) (n a b : Nat) (room : a+b ≤ 23) :
    ((List.range' a b).map (col n (mask s 0 23 >>> n))).countP
      (fun c => c.testBit (mask s 0 23 % 2^n)) = count s a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have restCount := ih (a+1) (by omega)
    have here : a<23 := by omega
    simp only [List.range'_succ, List.map_cons, List.countP_cons, count, restCount, col_at,
      mask_testBit s 0 23 a here,Nat.zero_add]
    omega

def valid (n hiBits k : Nat) : Nat :=
  let c := col n hiBits
  let selected := select (2^(2^n)-1) (populations ((List.range' 0 23).map c)) k
  selected ^^^ (selected &&& blocked c (apRows 23))

theorem valid_mem {s : Nat → Bool} (free : Free s 23) {k : Nat} (size : count s 0 23 = k) (n : Nat) :
    (valid n (mask s 0 23 >>> n) k).testBit (mask s 0 23 % 2^n) = true := by
  let w := mask s 0 23
  have dom : (2^(2^n)-1).testBit (w % 2^n) = true := by
    simp [Nat.testBit_two_pow_sub_one, Nat.mod_lt w (Nat.two_pow_pos n)]
  have c := col_count s n 0 23 (by decide)
  have total := (population_at (w % 2^n) ((List.range' 0 23).map (col n (w >>> n)))).trans (c.trans size)
  have yes := select_keeps dom _ k total
  have no := blocked_clear free n (apRows 23) (fun _ h => (List.mem_filter.mp h).2)
  simp only [valid, Nat.testBit_xor, Nat.testBit_and,no,Bool.and_false,Bool.xor_false]
  exact yes

/-- Turn local indices back into physical suffix numbers, including every fixed upper bit. -/
def attach (bits : Nat) (p : Pool) : Pool where
  length := p.length
  word := fun i => p.word i ||| bits
  col := fun j => if bits.testBit j then 2^p.length-1 else p.col j
  correct := by
    intro i hi j
    cases hb : bits.testBit j <;> simp [hb,Nat.testBit_or,Nat.testBit_two_pow_sub_one,hi,p.correct i hi]

def pool (n hiBits k : Nat) := attach (hiBits <<< n) (PhysicalTailPool.decode n (valid n hiBits k))

theorem pool_contains {s : Nat → Bool} (free : Free s 23) {k : Nat} (size : count s 0 23 = k) (n : Nat) :
    Occurs (pool n (mask s 0 23 >>> n) k) (mask s 0 23) := by
  let w := mask s 0 23
  obtain ⟨i,inside,e⟩ := PhysicalTailPool.decode_contains n _ _ (Nat.mod_lt w (Nat.two_pow_pos n)) (valid_mem free size n)
  refine ⟨i,inside,?_⟩
  change _ ||| ((w >>> n) <<< n) = w
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases low : j < n
  · have high : ¬ j ≥ n := by omega
    simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,low,high]
  · have high : j ≥ n := by omega
    have sum : n+(j-n)=j := by omega
    simp [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,low,high,sum]

/-- Check one rank and one contiguous block of physical suffix words. -/
def checkWindow (test : Nat → Bool) (n hiBits k : Nat) : Bool :=
  let p := pool n hiBits k
  visit p (rules p) test 22 0 (21-k) (2^p.length-1)

private theorem joinedPhysical {s : Nat → Bool} {front suffix : Nat} (held : Known s front)
    (tail : suffix = mask s 22 23) : Known s (front ||| (suffix <<< 22)) := by
  intro i hit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with old | ⟨ge,bit⟩
  · exact held i old
  · rw [tail] at bit
    by_cases small : i-22 < 23
    · rw [mask_testBit s 22 23 (i-22) small] at bit
      exact ⟨by omega,by simpa only [show 22+(i-22)=i by omega] using bit⟩
    · have bound := mask_bounded s 22 23
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ i-22 by omega)))
      exact False.elim (Bool.noConfusion (bit.symm.trans zero))

private theorem onePool {s : Nat → Bool} (p : Pool) (test : Nat → Bool) {P : Prop}
    (free : Free s 90) (k id : Nat) (actual : count s 0 22 = 21-k) (inside : id < p.length)
    (tail : p.word id = mask s 22 23) (finish : ∀ w, Known s w → test w = true → P)
    (run : visit p (rules p) test 22 0 (21-k) (2^p.length-1) = true) : P := by
  have initial : Known s 0 := by intro i b; simp at b
  have member : (2^p.length-1).testBit id = true := by
    simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside
  exact visit_sound (s:=s) (p:=p) (id:=id) inside free tail (rules p) test
    (fun front held yes => finish _ (joinedPhysical held tail) yes)
    22 0 (21-k) (2^p.length-1) (by decide) initial actual member run

set_option maxHeartbeats 60000 in
theorem covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (n : Nat) (width : n ≤ 23) (test : Nat → Bool) {P : Prop}
    (finish : ∀ w, Known s w → test w = true → P)
    (checked : ∀ k, 8 ≤ k → k ≤ 14 → ∀ h, h < 2^(23-n) → checkWindow test n h k = true) : P := by
  let t := fun j => s (22+j)
  let k := count s 22 23
  let h := mask t 0 23 >>> n
  let p := pool n h k
  have legal : Free t 23 := by
    intro a d pos room b0 b1 b2 b3
    exact free (22+a) d pos (by omega) b0
      (by simpa only [t,Nat.add_assoc] using b1) (by simpa only [t,Nat.add_assoc] using b2)
      (by simpa only [t,Nat.add_assoc] using b3)
  have total : count t 0 23 = k := by simp only [t,k,count_translate,Nat.add_zero]
  have found : Occurs p (mask t 0 23) := pool_contains legal total n
  obtain ⟨id,inside,word⟩ := found
  have tail : p.word id = mask s 22 23 := by
    exact word.trans (by simp only [t,TwoBlockCensus.shift_mask,Nat.add_zero])
  have hbound : h < 2^(23-n) := by
    rw [show h = mask t 0 23 / 2^n from Nat.shiftRight_eq_div_pow _ _,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n),← Nat.pow_add]
    simpa only [Nat.sub_add_cancel width] using mask_bounded t 0 23
  have front : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
  have hi : k ≤ 14 := bound_sound ForwardCap44.all free 22 23 (by decide)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + k at split
  have run := checked k (by omega) hi h hbound
  exact onePool p test free k id (by omega) inside tail finish run


def cell (test : Nat → Bool) (n h k depth path : Nat) : Bool :=
  let p := pool n h k
  WindowFront.branch p (rules p) test depth path 22 0 (21-k) (2^p.length-1)

theorem assemble (n h k depth : Nat) (test : Nat → Bool)
    (checked : ∀ path, path < 2^depth → cell test n h k depth path = true) :
    checkWindow test n h k = true := by
  let p := pool n h k
  exact WindowFront.join p (rules p) test depth 22 0 (21-k) (2^p.length-1) checked

theorem opposite_of_cells {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (n : Nat) (width : n ≤ 23) (depth : Nat → Nat → Nat)
    (checked : ∀ k, 8 ≤ k → k ≤ 14 → ∀ h, h < 2^(23-n) → ∀ path, path < 2^(depth k h) →
      cell WholeRight21.rightOK n h k (depth k h) path = true) : count s 45 45 ≤ 19 :=
  covers free left n width WholeRight21.rightOK
    (fun _ held ok => ImplicitNineteen.good_sound ShortCapacity.upper free held ok)
    (fun k lo hi h bound => assemble n h k (depth k h) _ (checked k lo hi h bound))

#print axioms pool_contains
#print axioms WindowFront.join
#print axioms opposite_of_cells
end Erdos142Interval90.SuffixWindow
end OMA.Erdos142P21
