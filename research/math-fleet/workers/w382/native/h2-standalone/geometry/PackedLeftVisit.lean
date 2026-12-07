import PackedLeftFilters
import ImplicitTwelve

namespace Erdos142Interval90.PackedLeft
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.TwoBlockCensus
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns

abbrev caps : List Nat := [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23]

def upper (n board : Nat) : Nat := min (bound caps n) (count board.testBit 0 n)

def rules (p : Pool) (j : Nat) : List (Filter p) :=
  (List.range 15).filterMap fun d =>
    if h : 0 < d ∧ j+3*d < 45 ∧ 22 ≤ j+3*d then
      let r := compile p ⟨j,d,h.1,h.2.1⟩
      if r.rejected = 0 then none else some r
    else none

def visit (p : Pool) (rows : Nat → List (Filter p)) (test : Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | _, front, 0, live => scan (fun i => test (front ||| (p.word i <<< 22))) p.length live
  | 0, _, _+1, _ => true
  | n+1, front, k+1, live =>
    let board := ImplicitTwelve.permitted front
    let insert := front ||| 2^n
    live == 0 || (decide (upper (n+1) board < k+1) ||
      (visit p rows test n front (k+1) live &&
        (!(board.testBit n) || visit p rows test n insert k (filterRows insert (rows n) live))))

theorem visit_sound {s : Nat → Bool} {p : Pool} {id : Nat} (inside : id < p.length)
    (free : Free s 90) (tail : p.word id = mask s 22 23) (rows : Nat → List (Filter p))
    (test : Nat → Bool) {P : Prop}
    (finish : ∀ front, Known s front → test (front ||| (p.word id <<< 22)) = true → P)
    (n front k live : Nat) (small : n ≤ 22) (held : Known s front)
    (actual : count s 0 n = k) (member : live.testBit id = true)
    (ok : visit p rows test n front k live = true) : P := by
  induction n generalizing front k live with
  | zero =>
    cases k with
    | zero => exact finish front held (scan_member p.length live id member ok)
    | succ k => simp [count] at actual
  | succ n ih =>
    cases k with
    | zero => exact finish front held (scan_member p.length live id member ok)
    | succ k =>
      have valid : ImplicitTwelve.Supports s (ImplicitTwelve.permitted front) := ImplicitTwelve.supported free held
      have interval := bound_sound (show CapsValid caps from ForwardCap44.all) free 0 (n+1) (by omega)
      have population := count_mono (s := s) (t := (ImplicitTwelve.permitted front).testBit) 0 (n+1)
        (fun i _ hi selected => valid i (by omega) selected)
      have limited : k+1 ≤ upper (n+1) (ImplicitTwelve.permitted front) := by
        rw [←actual]
        exact Nat.le_min.mpr ⟨interval,population⟩
      simp only [visit,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.and_eq_true] at ok
      rcases ok with empty | cut | ⟨off,on⟩
      · subst live
        simp at member
      · omega
      · have split := count_append s 0 n 1
        cases chosen : s n with
        | false =>
          have zero : count s n 1 = 0 := by simp [count,chosen]
          rw [Nat.zero_add,zero] at split
          exact ih front (k+1) live (by omega) held (by omega) member off
        | true =>
          have one : count s n 1 = 1 := by simp [count,chosen]
          rw [Nat.zero_add,one] at split
          let next := front ||| 2^n
          have more : Known s next := by
            intro i b
            simp only [next,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at b
            rcases b with old | same
            · exact held i old
            · subst i
              exact ⟨by omega,chosen⟩
          have available := valid n (by omega) chosen
          have step : visit p rows test n next k (filterRows next (rows n) live) = true := by
            simpa [next,available] using on
          exact ih next k _ (by omega) more (by omega) (kept inside free more tail (rows n) live member) step

def runFamily (p : Pool) (k : Nat) (test : Nat → Bool) : Bool :=
  visit p (rules p) test 22 0 (22-k) (2^p.length-1)

private theorem joined_known {s : Nat → Bool} {front suffix : Nat} (held : Known s front)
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

theorem by_family (p : Pool) {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 22)
    (k : Nat) (size : count s 22 23 = k)
    (domain : ∀ t : Nat → Bool, Free t 23 → count t 0 23 = k → Occurs p (mask t 0 23))
    (covered : runFamily p k ImplicitTwelve.good = true) : count s 45 45 ≤ 18 := by
  let t := fun j => s (22+j)
  have legal : Free t 23 := by
    intro a d pos room h q r z
    exact free (22+a) d pos (by omega) h
      (by simpa only [t,Nat.add_assoc] using q) (by simpa only [t,Nat.add_assoc] using r)
      (by simpa only [t,Nat.add_assoc] using z)
  have total : count t 0 23 = k := by simpa only [t,count_translate,Nat.add_zero] using size
  obtain ⟨id,inside,word⟩ := domain t legal total
  have tail : p.word id = mask s 22 23 := by
    simpa only [t,TwoBlockCensus.shift_mask,Nat.add_zero] using word
  have countSum := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at countSum
  apply visit_sound inside free tail (rules p) ImplicitTwelve.good _ 22 0 (22-k) _ (by decide) _ (by omega) _ covered
  · intro front held yes
    apply ImplicitTwelve.from_list (words := [front ||| (p.word id <<< 22)]) _ (by simp) free (joined_known held tail)
    simpa only [List.all_cons,List.all_nil,Bool.and_true] using yes
  · intro i b
    simp at b
  · simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside

end Erdos142Interval90.PackedLeft
