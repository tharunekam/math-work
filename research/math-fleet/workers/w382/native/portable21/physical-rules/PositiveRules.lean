import PositivePhysical

namespace FourTermInterval.PositiveRules
open Erdos142Interval90.PhysicalDecision (Known)
open PositivePhysical (take)

structure Rule (j : Nat) where
  left : Nat
  other : Nat
  impossible : ∀ s, Free s 90 → Known s (left ||| other ||| 2^(45+j)) → False

/-- Check a physical progression once when making the table. -/
def ofProgression (j left other a d : Nat) (positive : 0 < d) (room : a+3*d < 90)
    (inside : let w := left ||| other ||| 2^(45+j)
      w.testBit a && w.testBit (a+d) && w.testBit (a+2*d) && w.testBit (a+3*d) = true) : Rule j where
  left := left
  other := other
  impossible := by
    intro s free known
    simp only [Bool.and_eq_true] at inside
    exact free a d positive room (known _ inside.1.1.1).2 (known _ inside.1.1.2).2
      (known _ inside.1.2).2 (known _ inside.2).2

private theorem subset_known {s : Nat → Bool} {core word : Nat} (known : Known s word)
    (sub : core &&& word = core) : Known s core := by
  intro i h
  have eq := congrArg (fun n : Nat => n.testBit i) sub
  change (core &&& word).testBit i = core.testBit i at eq
  rw [Nat.testBit_and,h] at eq
  exact known i (by simpa using eq)

private theorem union_known {s : Nat → Bool} {a b : Nat} (ha : Known s a) (hb : Known s b) :
    Known s (a ||| b) := by
  intro j h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha j) (hb j)

def enabled {j : Nat} (rs : List (Rule j)) (left : Nat) : List Nat :=
  (rs.filter (fun r => decide (r.left &&& left = r.left))).map Rule.other

def guard (active : Nat → List Nat) (on j : Nat) := (active j).all (fun n => decide (n &&& on ≠ n))

theorem selected_permitted {s : Nat → Bool} (free : Free s 90) {left on j : Nat}
    (held : Known s left) (known : Known s on) (room : 45+j < 90) (selected : s (45+j) = true)
    (rs : Nat → List Nat) (rules : List (Rule j)) (same : rs j = enabled rules left) :
    guard rs on j = true := by
  unfold guard
  rw [same]
  apply List.all_eq_true.mpr
  intro n mem
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp mem
  have left_ok := of_decide_eq_true (List.mem_filter.mp used).2
  apply decide_eq_true
  intro sub
  apply r.impossible s free
  apply union_known (union_known (subset_known held left_ok) (subset_known known sub))
  intro i hit
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hit
  subst i
  exact ⟨room,selected⟩

theorem guarded_route {s : Nat → Bool} (free : Free s 90) {left : Nat} (held : Known s left)
    (rules : (j : Nat) → List (Rule j)) (active : Nat → List Nat)
    (same : ∀ j < 22, active j = enabled (rules j) left)
    (n on p : Nat) (width : n ≤ 22) (bound : p < 2^n) (known : Known s on)
    (contained : ∀ j, j < n → p.testBit j = true → s (45+j) = true) :
    Positive22.Permitted (guard active) take n on p := by
  induction n generalizing on p with
  | zero => trivial
  | succ n ih =>
    by_cases low : p < 2^n
    · rw [Positive22.Permitted,if_pos low]
      exact ih on p (by omega) low known (fun j hj => contained j (by omega))
    · rw [Positive22.Permitted,if_neg low]
      have chosen := contained n (by omega)
        (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega : 2^n ≤ p) bound)
      have one : Known s (2^(45+n)) := by
        intro i bit
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
        subst i
        exact ⟨by omega,chosen⟩
      have next : Known s (take on n) := union_known known one
      have rest : p-2^n < 2^n := by rw [Nat.pow_succ] at bound; omega
      have total : 2^n+(p-2^n)=p := by omega
      refine ⟨selected_permitted free held known (by omega) chosen active (rules n) (same n (by omega)),
        ih (take on n) (p-2^n) (by omega) rest next ?_⟩
      intro j hj bit
      have h := Nat.testBit_two_pow_add_gt hj (p-2^n)
      rw [total] at h
      exact contained j (by omega) (h.trans bit)

theorem all_permitted {s : Nat → Bool} (free : Free s 90) {left : Nat} (held : Known s left)
    (rules : (j : Nat) → List (Rule j)) (active : Nat → List Nat)
    (same : ∀ j < 22, active j = enabled (rules j) left)
    (predicate : Nat → Bool) (checked : Positive22.allPermitted (guard active) take predicate 0 = true)
    {p : Nat} (member : Positive22.member p = true)
    (contained : ∀ j, j < 22 → p.testBit j = true → s (45+j) = true) : predicate p = true := by
  have bound : p < 2^22 := by
    by_contra! h
    simp [Positive22.above h] at member
  exact Positive22.all_permitted_members _ _ _ _ checked member
    (guarded_route free held rules active same 22 0 p (by decide) bound (by simp [Known]) contained)

#print axioms all_permitted
end FourTermInterval.PositiveRules
