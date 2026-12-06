import TruthSelections
import PrefixCatalogue

namespace Erdos142Interval90.TwoBlockCensus
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

def listed : List Nat → Nat
  | [] => 0
  | w::ws => 2^w ||| listed ws

theorem mem_of_listed {word : Nat} (ws : List Nat) (bit : (listed ws).testBit word = true) : word ∈ ws := by
  induction ws with
  | nil => simp [listed] at bit
  | cons w ws ih =>
    rw [listed,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with first | rest
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at first
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih rest))

theorem shift_mask (s : Nat → Bool) (base start width : Nat) :
    mask (fun i => s (base+i)) start width = mask s (base+start) width := by
  induction width generalizing start with
  | zero => rfl
  | succ n ih => simp only [mask,ih,Nat.add_assoc]

theorem whole_tail {s : Nat → Bool} (free : Free s 45) {k : Nat} (counted : count s 22 23 = k)
    (ws : List Nat) (complete : validMasks 23 k = listed ws) : mask s 22 23 ∈ ws := by
  let t : Nat → Bool := fun i => s (22+i)
  have legal : Free t 23 := by
    intro a d positive room p0 p1 p2 p3
    exact free (22+a) d positive (by omega) p0
      (by simpa only [t,Nat.add_assoc] using p1)
      (by simpa only [t,Nat.add_assoc] using p2)
      (by simpa only [t,Nat.add_assoc] using p3)
  have size : count t 0 23 = k := by simpa only [t,count_translate,Nat.add_zero] using counted
  have hit := valid_member legal size
  rw [complete] at hit
  apply mem_of_listed ws
  simpa only [t,shift_mask,Nat.add_zero] using hit

def site (w j : Nat) :=
  if j < 22 then column 22 j else if w.testBit (j-22) then 2^(2^22)-1 else 0

private theorem selectedColumnBit (length index : Nat) (hit : Bool) (inside : index < length) :
    (if hit then 2^length-1 else 0).testBit index = hit := by
  cases hit with
  | false => exact Nat.zero_testBit _
  | true =>
    change (2^length-1).testBit index = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true inside

theorem site_correct {s : Nat → Bool} {w : Nat} (tail : mask s 22 23 = w) (j : Nat) (room : j < 45) :
    (site w j).testBit (mask s 0 22) = s j := by
  by_cases early : j < 22
  · simpa only [site,if_pos early] using column_agrees s 22 j early
  · have actual : w.testBit (j-22) = s j := by
      rw [←tail,mask_testBit s 22 23 (j-22) (by omega)]
      rw [show 22+(j-22)=j by omega]
    have bounded := mask_bounded s 0 22
    rw [site,if_neg early]
    exact (selectedColumnBit (2^22) (mask s 0 22) (w.testBit (j-22)) bounded).trans actual

structure Row where
  start : Nat
  step : Nat
  positive : 0 < step
  room : start+3*step < 45

def blocked (word : Nat) : List Row → Nat
  | [] => 0
  | r::rs => (((site word r.start &&& site word (r.start+r.step)) &&&
      site word (r.start+2*r.step)) &&& site word (r.start+3*r.step)) ||| blocked word rs

theorem blocked_clear {s : Nat → Bool} (free : Free s 45) {w : Nat} (tail : mask s 22 23 = w)
    (rows : List Row) : (blocked w rows).testBit (mask s 0 22) = false := by
  induction rows with
  | nil => simp [blocked]
  | cons r rs ih =>
    have inside := r.room
    simp only [blocked,Nat.testBit_or,Nat.testBit_and,ih,Bool.or_false,site_correct tail r.start (by omega),
      site_correct tail (r.start+r.step) (by omega),site_correct tail (r.start+2*r.step) (by omega),
      site_correct tail (r.start+3*r.step) inside]
    apply Bool.eq_false_iff.mpr
    intro all
    obtain ⟨⟨⟨p0,p1⟩,p2⟩,p3⟩ := by simpa only [Bool.and_eq_true] using all
    exact free r.start r.step r.positive inside p0 p1 p2 p3

def viable (early word : Nat) (rows : List Row) :=
  let seeds := validMasks 22 early
  seeds ^^^ (seeds &&& blocked word rows)

theorem fibre {s : Nat → Bool} (free : Free s 45) {w early : Nat}
    (tail : mask s 22 23 = w) (size : count s 0 22 = early) (rows : List Row)
    (ws : List Nat) (same : viable early w rows = listed ws) : mask s 0 22 ∈ ws := by
  have front : Free s 22 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos (by omega) p0 p1 p2 p3
  have seed := valid_member front size
  have clear := blocked_clear free tail rows
  apply mem_of_listed ws
  rw [←same]
  simp [viable,Nat.testBit_xor,Nat.testBit_and,seed,clear]

theorem lift {s : Nat → Bool} {w : Nat} (tail : mask s 22 23 = w) (ws : List Nat) (found : mask s 0 22 ∈ ws) :
    mask s 0 45 ∈ ws.map (fun a => a+2^22*w) := by
  have eq := PrefixCatalogue.mask_append s 0 22 23
  change mask s 0 45 = mask s 0 22 + 2^22*mask s 22 23 at eq
  rw [eq,tail]
  exact List.mem_map.mpr ⟨_,found,rfl⟩

end Erdos142Interval90.TwoBlockCensus
