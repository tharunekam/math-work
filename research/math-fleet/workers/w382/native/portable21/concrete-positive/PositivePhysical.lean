import Positive22
import PhysicalMaskedDecision

namespace FourTermInterval.PositivePhysical
open Erdos142Interval90.PhysicalDecision (Known Certificate)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on check sound)

def allowed (on j : Nat) : Bool := (availableWord on 0).testBit (45+j)
def take (on j : Nat) := on ||| 2^(45+j)

private theorem known_take {s : Nat → Bool} {on j : Nat} (known : Known s on)
    (inside : 45+j < 90) (selected : s (45+j) = true) : Known s (take on j) := by
  intro i hit
  rw [take,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | same
  · exact known i old
  · subst i
    exact ⟨inside,selected⟩

theorem physical_route {s : Nat → Bool} (free : Free s 90) (n on low : Nat) (width : n ≤ 22)
    (inside : low < 2^n) (known : Known s on)
    (chosen : ∀ j, j < n → low.testBit j = true → s (45+j) = true) :
    Positive22.Permitted allowed take n on low := by
  induction n generalizing on low with
  | zero => trivial
  | succ n ih =>
    by_cases small : low < 2^n
    · rw [Positive22.Permitted,if_pos small]
      exact ih on low (by omega) small known (fun j hj bit => chosen j (by omega) bit)
    · rw [Positive22.Permitted,if_neg small]
      have high := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega : 2^n ≤ low) inside
      have site := chosen n (by omega) high
      have feasible : allowed on n = true := available_on free known (by simp) (by omega) site
      have rest : low-2^n < 2^n := by rw [Nat.pow_succ] at inside; omega
      have rebuild : 2^n+(low-2^n)=low := by omega
      refine ⟨feasible, ih (take on n) (low-2^n) (by omega) rest (known_take known (by omega) site) ?_⟩
      intro j hj bit
      have eq := Nat.testBit_two_pow_add_gt hj (low-2^n)
      rw [rebuild] at eq
      exact chosen j (by omega) (eq.trans bit)

theorem all_physical_members {s : Nat → Bool} (free : Free s 90) (on : Nat) (known : Known s on)
    (predicate : Nat → Bool) (checked : Positive22.allPermitted allowed take predicate on = true)
    {p : Nat} (member : Positive22.member p = true)
    (chosen : ∀ j, j < 22 → p.testBit j = true → s (45+j) = true) : predicate p = true := by
  have short : p < 2^22 := by
    by_contra! tooBig
    have no := Positive22.above tooBig
    simp [no] at member
  exact Positive22.all_permitted_members allowed take predicate on checked member
    (physical_route free 22 on p (by decide) short known chosen)

theorem known_positive {s : Nat → Bool} {w : Nat} (member : Positive22.member w = true)
    (inside : ∀ j, j < 22 → w.testBit j = true → s (45+j) = true) : Known s (w <<< 45) := by
  intro i bit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
  obtain ⟨lo,atSite⟩ := bit
  have small : w < 2^22 := by
    by_contra! large
    simp [Positive22.above large] at member
  have jlt : i-45 < 22 := by
    by_contra! high
    have no := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two high))
    exact Bool.noConfusion (atSite.symm.trans no)
  exact ⟨by omega,by simpa only [show 45+(i-45)=i by omega] using inside _ jlt atSite⟩

private theorem join_known {s : Nat → Bool} {a b : Nat} (ka : Known s a) (kb : Known s b) :
    Known s (a ||| b) := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ka i) (kb i)

def Reaches (s : Nat → Bool) (p : Nat) : Prop := Positive22.member p = true ∧
  ∀ j, j < 22 → p.testBit j = true → s (45+j) = true

theorem remaining_footprint {s : Nat → Bool} (free : Free s 90) (left : Nat) (held : Known s left)
    (many : 20 ≤ count s 45 45) (covered : ∃ p, Reaches s p)
    (plan : Nat → Certificate) (remains : Nat → Bool)
    (checked : Positive22.allPermitted allowed take (fun p =>
      check 19 (left ||| (p <<< 45)) 0 (plan p) || remains p) left = true) :
    ∃ p, Reaches s p ∧ remains p = true := by
  obtain ⟨p,member,contained⟩ := covered
  have trial := all_physical_members free left held _ checked member contained
  rcases Bool.or_eq_true.mp trial with certificate | keep
  · have bits := join_known held (known_positive member contained)
    have cap := sound free (plan p) 19 _ 0 bits (by simp) certificate
    omega
  · exact ⟨p,⟨member,contained⟩,keep⟩

theorem certified_left_upper {s : Nat → Bool} (free : Free s 90) (left : Nat) (held : Known s left)
    (coverage : 20 ≤ count s 45 45 → ∃ p, Reaches s p) (plan : Nat → Certificate)
    (checked : Positive22.allPermitted allowed take (fun p =>
      check 19 (left ||| (p <<< 45)) 0 (plan p) || false) left = true) :
    count s 45 45 ≤ 19 := by
  by_contra! above
  obtain ⟨_,_,impossible⟩ := remaining_footprint free left held (by omega) (coverage (by omega))
    plan (fun _ => false) checked
  contradiction

#print axioms remaining_footprint
#print axioms certified_left_upper
end FourTermInterval.PositivePhysical
