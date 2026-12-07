import RemainingTargets

namespace W402.EndpointMasks

def removeLast (row used active : Nat) : Nat :=
  (active ^^^ (active &&& row)) ||| (active &&& used)

theorem removeLast_hit (row used active t : Nat) (before : active.testBit t = true)
    (gone : (removeLast row used active).testBit t = false) :
    row.testBit t = true ∧ used.testBit t = false := by
  simp only [removeLast, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, before] at gone
  cases rowBit : row.testBit t <;> cases usedBit : used.testBit t <;> simp_all

private theorem changed_by_target_fold {α : Type} (f : Nat → α → Nat) (xs : List α)
    (start target : Nat) (present : start.testBit target = true)
    (gone : (xs.foldl f start).testBit target = false) :
    ∃ x ∈ xs, ∃ before : Nat, before.testBit target = true ∧ (f before x).testBit target = false := by
  induction xs generalizing start with
  | nil =>
    change start.testBit target = false at gone
    rw [present] at gone
    contradiction
  | cons head tail ih =>
    change (tail.foldl f (f start head)).testBit target = false at gone
    cases step : (f start head).testBit target with
    | false => exact ⟨head, List.mem_cons_self, start, present, step⟩
    | true =>
      obtain ⟨x, inside, before, yes, no⟩ := ih (f start head) step gone
      exact ⟨x, List.mem_cons_of_mem _ inside, before, yes, no⟩


def sweepRows (neighbors : Nat → List Nat) (masks : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, active => if active.testBit v then active ^^^ 2^v else active
  | 1, v, used, active => removeLast (masks v) used active
  | k+2, v, used, active =>
    if (active &&& used) = active then active else
      (neighbors v).foldl (fun left w =>
        if used.testBit w || left == 0 then left else
          sweepRows neighbors masks (k+1) w (used ||| 2^w) left) active

theorem sweepRows_hit (neighbors : Nat → List Nat) (masks : Nat → Nat)
    (inside : ∀ v t, (masks v).testBit t = true → t ∈ neighbors v)
    (depth start used active target : Nat) (present : active.testBit target = true)
    (gone : (sweepRows neighbors masks depth start used active).testBit target = false) :
    (endpoints neighbors depth start used).testBit target = true := by
  induction depth generalizing start used active with
  | zero => exact sweep_hit neighbors 0 start used active target present gone
  | succ depth ih =>
    cases depth with
    | zero =>
      obtain ⟨near,unused⟩ := removeLast_hit (masks start) used active target present gone
      rw [endpoints, member_unionMasks]
      refine ⟨_, List.mem_map.mpr ⟨target, inside start target near, rfl⟩, ?_⟩
      simp [unused, endpoints, Nat.testBit_two_pow_self]
    | succ k =>
        by_cases finished : (active &&& used) = active
        · simp [sweepRows, finished, present] at gone
        · rw [sweepRows, if_neg finished] at gone
          obtain ⟨w, edge, before, yes, no⟩ := changed_by_target_fold _ _ _ _ present gone
          cases occupied : used.testBit w with
          | true => simp [occupied, yes] at no
          | false =>
            by_cases empty : before = 0
            · subst before
              simp at yes
            · have childGone : (sweepRows neighbors masks (k+1) w (used ||| 2^w) before).testBit target = false := by
                simpa [occupied, empty] using no
              have child := ih w (used ||| 2^w) before yes childGone
              rw [endpoints, member_unionMasks]
              refine ⟨_, List.mem_map.mpr ⟨w, edge, rfl⟩, ?_⟩
              simpa [occupied] using child

end W402.EndpointMasks

#print axioms W402.EndpointMasks.removeLast_hit
#print axioms W402.EndpointMasks.sweepRows_hit
