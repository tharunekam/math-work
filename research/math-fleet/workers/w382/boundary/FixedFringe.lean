import MaskCapacity

namespace Erdos142Interval90.FixedFringe
open FourTermInterval FourTermInterval.MaskCapacity

def triple (fixed start step : Nat) : Bool :=
  decide (0 < step ∧ start+3*step < 90) &&
    fixed.testBit (start+step) && fixed.testBit (start+2*step) && fixed.testBit (start+3*step)

theorem omitted {s : Nat → Bool} (free : Free s 90) {fixed start step : Nat}
    (present : ∀ j < 90, fixed.testBit j = true → s j = true) (hit : triple fixed start step = true) :
    s start = false := by
  obtain ⟨⟨⟨⟨pos,room⟩,p1⟩,p2⟩,p3⟩ := by
    simpa only [triple,Bool.and_eq_true,decide_eq_true_eq] using hit
  apply Bool.eq_false_iff.mpr
  exact fun on => free start step pos room on (present _ (by omega) p1) (present _ (by omega) p2)
    (present _ room p3)

def supportCheck (fixed available : Nat) (reason : Nat → Nat) :=
  (List.range 22).all (fun j => available.testBit j || triple fixed j (reason j))

theorem supported {s : Nat → Bool} (free : Free s 90) {fixed available : Nat} (reason : Nat → Nat)
    (present : ∀ j < 90, fixed.testBit j = true → s j = true)
    (checked : supportCheck fixed available reason = true) :
    ∀ j < 22, s j = true → available.testBit j = true := by
  intro j inside on
  have either := List.all_eq_true.mp checked j (List.mem_range.mpr inside)
  rcases Bool.or_eq_true_iff.mp either with yes | forced
  · exact yes
  · exact False.elim (Bool.noConfusion (on.symm.trans (omitted free present forced)))

def cost (available : Nat) := count available.testBit 0 22

def pointCheck (fixed available b j : Nat) :=
  if j < 22 then available.testBit j && decide (cost (available ^^^ 2^j) ≤ b) else fixed.testBit j

def boundCheck (fixed available b a d : Nat) :=
  decide (cost available ≤ b) || (decide (0 < d ∧ a+3*d < 90) &&
    [a,a+d,a+2*d,a+3*d].all (pointCheck fixed available b))

/-- Certified forbidden sites give a small support for the first 22 points.
If the support alone is too large, one more physical progression forces
one of its selected sites to be absent. -/
theorem early_bound {s : Nat → Bool} (free : Free s 90) (fixed available b a d : Nat)
    (reason : Nat → Nat) (present : ∀ j < 90, fixed.testBit j = true → s j = true)
    (availableOK : supportCheck fixed available reason = true)
    (checked : boundCheck fixed available b a d = true) : count s 0 22 ≤ b := by
  have sub := supported free reason present availableOK
  rcases Bool.or_eq_true_iff.mp checked with simple | useRow
  · exact Nat.le_trans (count_le_on 0 22 (fun j _ hj on => sub j (by omega) on)) (of_decide_eq_true simple)
  · apply Nat.le_of_not_lt
    intro high
    have pair := Bool.and_eq_true_iff.mp useRow
    obtain ⟨pos,room⟩ := of_decide_eq_true pair.1
    have on (j : Nat) (inside : j < 90) (member : j ∈ [a,a+d,a+2*d,a+3*d]) : s j = true := by
      have good := List.all_eq_true.mp pair.2 j member
      by_cases early : j < 22
      · have cert : available.testBit j = true ∧ cost (available ^^^ 2^j) ≤ b := by
          simpa only [pointCheck,if_pos early,Bool.and_eq_true,decide_eq_true_eq] using good
        cases actual : s j with
        | true => rfl
        | false =>
          have reduced (i : Nat) (_ : 0 ≤ i) (hi : i < 0+22) (chosen : s i = true) :
              (available ^^^ 2^j).testBit i = true := by
            have diff : j ≠ i := by
              intro eq
              subst i
              exact Bool.noConfusion (actual.symm.trans chosen)
            rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne diff,sub i (by omega) chosen]
            decide
          exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (count_le_on 0 22 reduced) cert.2)) high)
      · exact present j inside (by simpa only [pointCheck,if_neg early] using good)
    exact free a d pos room (on _ (by omega) (by simp)) (on _ (by omega) (by simp))
      (on _ (by omega) (by simp)) (on _ room (by simp))

structure Certificate where
  fixed : Nat
  available : Nat
  start : Nat
  step : Nat
  reason : Nat → Nat

def Certificate.check (b : Nat) (c : Certificate) :=
  supportCheck c.fixed c.available c.reason && boundCheck c.fixed c.available b c.start c.step

theorem family {s : Nat → Bool} (free : Free s 90) {cs : List Certificate} {b : Nat}
    (checked : cs.all (Certificate.check b) = true) {c : Certificate} (member : c ∈ cs)
    (present : ∀ j < 90, c.fixed.testBit j = true → s j = true) : count s 0 22 ≤ b := by
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c member)
  exact early_bound free c.fixed c.available b c.start c.step c.reason present ok.1 ok.2

def goodBoard (w : Nat) := (List.range 90).all (fun a => (List.range 90).all (fun d =>
  !(decide (0<d ∧ a+3*d<90) && w.testBit a && w.testBit (a+d) &&
    w.testBit (a+2*d) && w.testBit (a+3*d))))

theorem free_board {w : Nat} (cert : goodBoard w = true) : Free w.testBit 90 := by
  intro a d pos room p0 p1 p2 p3
  have checked := List.all_eq_true.mp (List.all_eq_true.mp cert a (List.mem_range.mpr (by omega))) d
    (List.mem_range.mpr (by omega))
  simp [pos,room,p0,p1,p2,p3] at checked

end Erdos142Interval90.FixedFringe
