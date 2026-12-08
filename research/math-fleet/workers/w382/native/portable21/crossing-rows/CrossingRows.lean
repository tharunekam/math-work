import ImplicitNineteen

namespace Erdos142Interval90.CrossingRows
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision (Known)

def sites (a d : Nat) := [a,a+d,a+2*d,a+3*d]
def nearSites (a d : Nat) :=
  ((sites a d).filter (fun p => decide (45 ≤ p))).map (fun p => p-45)

def eligible (left a d : Nat) : Bool :=
  decide (0 < d ∧ a+3*d < 68) &&
    (sites a d).all (fun p => if p < 45 then left.testBit p else true)

private theorem miss (s : Nat → Bool) (xs : List Nat) (off : xs.all s = false) :
    ∃ p ∈ xs, s p = false := by
  induction xs with
  | nil => simp at off
  | cons x xs ih =>
    cases hx : s x with
    | false => exact ⟨x,by simp,hx⟩
    | true =>
      have rest : xs.all s = false := by simpa [hx] using off
      obtain ⟨p,hp,h⟩ := ih rest
      exact ⟨p,by simp [hp],h⟩

theorem missing_near {s : Nat → Bool} {left a d : Nat} (free : Free s 90)
    (known : Known s left) (valid : eligible left a d = true) :
    ∃ p ∈ nearSites a d, s (45+p) = false := by
  obtain ⟨geometry,prior⟩ := Bool.and_eq_true.mp valid
  obtain ⟨positive,room⟩ := of_decide_eq_true geometry
  let chosen := fun p => s (45+p)
  cases h : (nearSites a d).all chosen with
  | false => exact miss chosen _ h
  | true =>
    have included (i : Nat) (member : i ∈ sites a d) : s i = true := by
      by_cases before : i < 45
      · have on := List.all_eq_true.mp prior i member
        exact (known i (by simpa only [if_pos before] using on)).2
      · have after : 45 ≤ i := by omega
        have mapped : i-45 ∈ nearSites a d := List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨member,decide_eq_true after⟩,rfl⟩
        have on := List.all_eq_true.mp h (i-45) mapped
        simpa only [chosen,show 45+(i-45)=i by omega] using on
    exact False.elim (free a d positive (by omega)
      (included _ (by simp [sites])) (included _ (by simp [sites]))
      (included _ (by simp [sites])) (included _ (by simp [sites])))

def check (cap : Nat → Nat) (left : Nat) (choose : Nat → Option (Nat × Nat))
    (goal : Nat) : Nat → Nat → Bool
  | 0, word => decide (cap word ≤ goal)
  | k+1, word =>
    if cap word ≤ goal then true else
    match choose word with
    | none => false
    | some (a,d) =>
      eligible left a d && (nearSites a d).all (fun p =>
        let smaller := word ^^^ 2^p
        decide (smaller < word) && check cap left choose goal k smaller)

theorem bound {cap : Nat → Nat} (oracle : Oracle 23 cap) (left : Nat)
    (choose : Nat → Option (Nat × Nat)) (goal : Nat) {s : Nat → Bool}
    (free : Free s 90) (known : Known s left) (fuel word : Nat) (within : word < 2^23)
    (held : ∀ i < 23, s (45+i) = true → word.testBit i = true)
    (accepted : check cap left choose goal fuel word = true) : count s 45 23 ≤ goal := by
  have physical (m : Nat) (room : m < 2^23)
      (supports : ∀ i < 23, s (45+i) = true → m.testBit i = true) : count s 45 23 ≤ cap m := by
    have h := oracle m room (fun i => s (45+i)) (free_translate free (by decide)) supports
    simpa only [count_translate,Nat.add_zero] using h
  induction fuel generalizing word with
  | zero => exact Nat.le_trans (physical word within held) (of_decide_eq_true accepted)
  | succ fuel ih =>
    by_cases small : cap word ≤ goal
    · exact Nat.le_trans (physical word within held) small
    · cases picked : choose word with
      | none => simp [check,small,picked] at accepted
      | some pair =>
        obtain ⟨a,d⟩ := pair
        simp only [check,if_neg small,picked,Bool.and_eq_true] at accepted
        obtain ⟨p,hp,off⟩ := missing_near free known accepted.1
        obtain ⟨smaller,done⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp accepted.2 p hp)
        apply ih (word ^^^ 2^p) (Nat.lt_trans (of_decide_eq_true smaller) within) _ done
        intro i hi on
        have distinct : p ≠ i := by
          intro same
          subst i
          rw [off] at on
          contradiction
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne distinct,held i hi on]
        decide

example : check (fun w => count w.testBit 0 2) (2^43 ||| 2^44) (fun _ => some (43,1))
    1 1 3 = true := by decide

example : check (fun w => count w.testBit 0 3) (2^44) (fun _ => some (44,1))
    2 1 7 = true := by decide

#print axioms missing_near
#print axioms bound
end Erdos142Interval90.CrossingRows
