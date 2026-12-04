import W19NestFirstTrace

/-!
A separate AC-only last A cut, followed by an AB-only A cut. The latter
is legal precisely because AC and BC may now finish at C.
-/

namespace W19NestSlackClocks

open W19ClockTraps W19EventModel W19NestFirstClocks W19NestFirstTrace

def leadWord (bc ac : List (ℕ × ℕ)) (b c d : ℕ) : List Event :=
  ev .a true true 0 :: (bcBlock bc ++ bcHandoff b c d ++ acBlock ac)

def slackWord (bc ac ab : List (ℕ × ℕ)) (b c d finalA host : ℕ) : List Event :=
  leadWord bc ac b c d ++ [ev .a false true finalA, ev .a true false host] ++ abBlock ab

private theorem original (bc ac ab : List (ℕ × ℕ)) (b c d finalA : ℕ) :
    word bc ac ab b c d finalA =
      leadWord bc ac b c d ++ [ev .a true true finalA] ++ abBlock ab := rfl

attribute [local simp] ends ev Legal Ready Cuttable activeAB activeAC activeBC
  cDone advance bit zeroClocks

local macro "clock_step" : tactic => `(tactic| simp (disch := omega) <;> omega)

theorem split_finish (p q r last host : ℕ) :
    Segment (ends p q r) ⟨2,2+2*q,2*r+3⟩
      [ev .a false true last, ev .a true false host] ⟨3,2*q+3,2*r+3⟩ := by
  refine Segment.cons (t:=⟨2,2*q+3,2*r+3⟩) ?_ ?_
    (Segment.cons ?_ rfl (Segment.nil _ _))
  · clock_step
  · clock_step
  · clock_step

theorem slack_complete (bc ac ab : List (ℕ × ℕ)) (b c d finalA host : ℕ) :
    CompleteClocks (ends ab.length ac.length bc.length) (slackWord bc ac ab b c d finalA host) := by
  let p := ab.length
  let q := ac.length
  let r := bc.length
  have hbc : Segment (ends p q r) ⟨1,1,0⟩ (bcBlock bc) ⟨1,1,2*r⟩ := by
    simpa only [Nat.mul_zero, Nat.zero_add, r] using bcBlock_segment p q r bc 0 (by omega)
  have hac : Segment (ends p q r) ⟨2,2,2*r+3⟩ (acBlock ac) ⟨2,2+2*q,2*r+3⟩ := by
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, q] using
      acBlock_segment p q r ac 0 (by omega)
  have hab : Segment (ends p q r) ⟨3,2*q+3,2*r+3⟩ (abBlock ab) (ends p q r) := by
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_comm 3, p, ends] using
      abBlock_segment p q r ab 0 (by omega)
  have hpre := (hbc.append (bcHandoff_segment p q r b c d)).append hac
  exact Segment.cons (by clock_step) rfl ((hpre.append (split_finish p q r finalA host)).append hab)

private theorem trace_append (o : Owner) (u v : List Event) :
    ownerTrace o (u ++ v) = ownerTrace o u ++ ownerTrace o v := List.filter_append u v

private theorem suffix_traces (xs : List (ℕ × ℕ)) :
    ownerTrace .a (abBlock xs) = xs.map (fun v => ev .a true false v.2) ∧
    ownerTrace .b (abBlock xs) = xs.map (fun v => ev .b true false v.1) ∧
    ownerTrace .c (abBlock xs) = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v xs ih =>
    rcases v with ⟨b,a⟩
    exact ⟨congrArg (ev .a true false a :: ·) ih.1,
      congrArg (ev .b true false b :: ·) ih.2.1, ih.2.2⟩

theorem prefix_traces (bc ac : List (ℕ × ℕ)) (b c d : ℕ) :
    let pre := leadWord bc ac b c d
    ownerTrace .a pre = ev .a true true 0 :: ac.map (fun v => ev .a false true v.1) ∧
    ownerTrace .b pre = bc.map (fun v => ev .b false true v.1) ++
      [ev .b false true b, ev .b true true d] ∧
    ownerTrace .c pre = bc.map (fun v => ev .c false true v.2) ++
      [ev .c true true c] ++ ac.map (fun v => ev .c true false v.2) := by
  have h := word_traces bc ac [] b c d 0
  rw [original] at h
  simp only [abBlock, List.map_nil, List.append_nil, trace_append] at h
  have ha : ownerTrace .a [ev .a true true 0] = [ev .a true true 0] := rfl
  have hb : ownerTrace .b [ev .a true true 0] = [] := rfl
  have hc : ownerTrace .c [ev .a true true 0] = [] := rfl
  rw [ha, hb, hc] at h
  exact ⟨List.append_cancel_right h.1, (List.append_nil _).symm.trans h.2.1,
    (List.append_nil _).symm.trans h.2.2⟩

theorem slack_traces (bc ac ab : List (ℕ × ℕ)) (b c d finalA host : ℕ) :
    let w := slackWord bc ac ab b c d finalA host
    (ownerTrace .a w = ev .a true true 0 ::
      ((ac.map (fun v => ev .a false true v.1)) ++
        [ev .a false true finalA, ev .a true false host] ++ ab.map (fun v => ev .a true false v.2))) ∧
    (ownerTrace .b w = bc.map (fun v => ev .b false true v.1) ++
      [ev .b false true b, ev .b true true d] ++ ab.map (fun v => ev .b true false v.1)) ∧
    (ownerTrace .c w = bc.map (fun v => ev .c false true v.2) ++
      [ev .c true true c] ++ ac.map (fun v => ev .c true false v.2)) := by
  obtain ⟨pa,pb,pc⟩ := prefix_traces bc ac b c d
  obtain ⟨sa,sb,sc⟩ := suffix_traces ab
  simp only [slackWord, trace_append, pa,pb,pc,sa,sb,sc]
  simp [ownerTrace]

end W19NestSlackClocks
