/-! A one-sided certified endpoint search.  The interval/chord generator is
only a heuristic: every removed endpoint must pass an explicit route check. -/
namespace W402.EndpointMasks

private def routeCheck (neighbors : Nat → List Nat) : Nat → List Nat → Nat → Bool
  | u, [], v => u == v
  | u, w :: ws, v => decide (w ∈ neighbors u) && routeCheck neighbors w ws v

private theorem routeCheck_sound (neighbors : Nat → List Nat) (u : Nat) (tail : List Nat)
    (v : Nat) (ok : routeCheck neighbors u tail v = true) : Route neighbors u tail v := by
  induction tail generalizing u with
  | nil =>
    have same : u = v := by simpa [routeCheck] using ok
    subst v
    exact .stop u
  | cons w ws ih =>
    have both : w ∈ neighbors u ∧ routeCheck neighbors w ws v = true := by
      simpa only [routeCheck, Bool.and_eq_true_iff, decide_eq_true_eq] using ok
    exact .step both.1 (ih w both.2)

private def freshCheck : Nat → List Nat → Bool
  | _, [] => true
  | used, w :: ws => decide (used.testBit w = false) && freshCheck (used ||| 2^w) ws

private theorem freshCheck_sound (used : Nat) (tail : List Nat) (ok : freshCheck used tail = true) :
    tail.Nodup ∧ ∀ v ∈ tail, used.testBit v = false := by
  induction tail generalizing used with
  | nil => simp
  | cons w ws ih =>
    have pair : used.testBit w = false ∧ freshCheck (used ||| 2^w) ws = true := by
      simpa only [freshCheck, Bool.and_eq_true_iff, decide_eq_true_eq] using ok
    have rest := ih _ pair.2
    refine ⟨List.nodup_cons.mpr ⟨?_, rest.1⟩, ?_⟩
    · intro member
      exact ((clear_union _ _ _).mp (rest.2 w member)).2 rfl
    · intro v member
      rcases List.mem_cons.mp member with rfl | later
      · exact pair.1
      · exact ((clear_union _ _ _).mp (rest.2 v later)).1

private def witnessOK (neighbors : Nat → List Nat) (u v : Nat) (tail : List Nat) : Bool :=
  decide (tail.length = 3 ∨ tail.length = 7 ∨ tail.length = 15) &&
    (freshCheck (2^u) tail && routeCheck neighbors u tail v)

private theorem witnessOK_hit (neighbors : Nat → List Nat) (u v : Nat) (tail : List Nat)
    (ok : witnessOK neighbors u v tail = true) :
    (forbiddenEndpoints neighbors u).testBit v = true := by
  have info : (tail.length = 3 ∨ tail.length = 7 ∨ tail.length = 15) ∧
      freshCheck (2^u) tail = true ∧ routeCheck neighbors u tail v = true := by
    simpa only [witnessOK, Bool.and_eq_true_iff, decide_eq_true_eq] using ok
  have fresh := freshCheck_sound _ _ info.2.1
  have route := routeCheck_sound _ _ _ _ info.2.2
  simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
  rcases info.1 with three | seven | fifteen
  · exact Or.inl (Or.inl ((endpoints_iff _ _ _ _ _).mpr ⟨tail, three, fresh.1, fresh.2, route⟩))
  · exact Or.inl (Or.inr ((endpoints_iff _ _ _ _ _).mpr ⟨tail, seven, fresh.1, fresh.2, route⟩))
  · exact Or.inr ((endpoints_iff _ _ _ _ _).mpr ⟨tail, fifteen, fresh.1, fresh.2, route⟩)

private def clearChecked (neighbors : Nat → List Nat) (start active : Nat)
    (witness : Nat × List Nat) : Nat :=
  if active.testBit witness.1 && witnessOK neighbors start witness.1 witness.2 then
    active ^^^ 2^witness.1 else active

private theorem clearChecked_hit (neighbors : Nat → List Nat) (start active target : Nat)
    (witness : Nat × List Nat) (present : active.testBit target = true)
    (gone : (clearChecked neighbors start active witness).testBit target = false) :
    (forbiddenEndpoints neighbors start).testBit target = true := by
  by_cases valid : (active.testBit witness.1 && witnessOK neighbors start witness.1 witness.2) = true
  · have same : target = witness.1 := by
      by_contra different
      have removed : (active ^^^ 2^witness.1).testBit target = false := by
        simpa [clearChecked, valid] using gone
      have absent : (2^witness.1 : Nat).testBit target = false := by
        rw [Nat.testBit_two_pow]
        simp [different, Ne.symm different]
      rw [Nat.testBit_xor, present, absent] at removed
      contradiction
    rw [same]
    exact witnessOK_hit _ _ _ _ (Bool.and_eq_true_iff.mp valid).2
  · simp [clearChecked, valid, present] at gone

private theorem clearFold_hit (neighbors : Nat → List Nat) (start active target : Nat)
    (ws : List (Nat × List Nat)) (present : active.testBit target = true)
    (gone : (ws.foldl (clearChecked neighbors start) active).testBit target = false) :
    (forbiddenEndpoints neighbors start).testBit target = true := by
  obtain ⟨w, _, before, yes, no⟩ := changed_by_fold _ _ _ _ present gone
  exact clearChecked_hit neighbors start before target w yes no

/-- Every search generator is allowed to miss paths. It cannot remove an endpoint
without a checked witness. This separates the mathematical trust boundary from
all arithmetic interval pruning and from the choice of chord traversal order. -/
private def witnessSweep {S : Type} (neighbors : Nat → List Nat) (start : Nat)
    (emit : S → Nat → List (Nat × List Nat)) (next : S → List S)
    (stop : S → Nat → Bool) : Nat → S → Nat → Nat
  | 0, state, active => (emit state active).foldl (clearChecked neighbors start) active
  | fuel+1, state, active =>
    let mid := (emit state active).foldl (clearChecked neighbors start) active
    if stop state mid then mid else
      (next state).foldl (fun a s => if a = 0 then a else
        witnessSweep neighbors start emit next stop fuel s a) mid

private theorem witnessSweep_hit {S : Type} (neighbors : Nat → List Nat) (start : Nat)
    (emit : S → Nat → List (Nat × List Nat)) (next : S → List S) (stop : S → Nat → Bool)
    (fuel : Nat) (state : S) (active target : Nat) (present : active.testBit target = true)
    (gone : (witnessSweep neighbors start emit next stop fuel state active).testBit target = false) :
    (forbiddenEndpoints neighbors start).testBit target = true := by
  induction fuel generalizing state active with
  | zero =>
    exact clearFold_hit neighbors start active target (emit state active) present gone
  | succ fuel ih =>
    let mid := (emit state active).foldl (clearChecked neighbors start) active
    cases first : mid.testBit target with
    | false => exact clearFold_hit neighbors start active target (emit state active) present first
    | true =>
      change (if stop state mid then mid else (next state).foldl
        (fun a s => if a = 0 then a else witnessSweep neighbors start emit next stop fuel s a)
        mid).testBit target = false at gone
      cases finished : stop state mid with
      | true => simp [finished, first] at gone
      | false =>
        simp [finished] at gone
        obtain ⟨child, _, before, yes, no⟩ := changed_by_fold _ _ _ _ first gone
        by_cases empty : before = 0
        · simp [empty] at yes
        · exact ih child before yes (by simpa only [if_neg empty] using no)

private structure JumpState where
  vertex : Nat
  used : Nat
  steps : Nat
  tail : List Nat

private def jumpDistance (a b : Nat) : Nat := (a-b)+(b-a)

private def jumpRun (a b : Nat) : List Nat :=
  if a ≤ b then (List.range (b-a)).map (fun i => a+i+1)
  else (List.range (a-b)).map (fun i => a-(i+1))

private def jumpRunMask (a b : Nat) : Nat :=
  (2^(max a b+1)-2^(min a b)) ^^^ 2^a

private def jumpIndices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, bits =>
    if bits = 0 then [] else
      let top := bits.log2
      jumpIndices fuel (bits % 2^top) ++ [top]

private def jumpLookup : List Nat → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: rest, i+1 => jumpLookup rest i

private def jumpChordRows (neighbors : Nat → List Nat) (size : Nat) : List Nat :=
  (List.range size).map fun a => unionMasks ((neighbors a).map fun b =>
    if b < size ∧ 1 < jumpDistance a b then 2^b else 0)

private def jumpSources (rows : List Nat) (size : Nat) : Nat :=
  unionMasks ((List.range size).map fun a => if jumpLookup rows a = 0 then 0 else 2^a)

/-- The maximal unused consecutive run, restricted by the remaining edge budget.
The path checker above, not this calculation, justifies endpoint exclusions. -/
private def jumpAvailable (size : Nat) (state : JumpState) (budget : Nat) : Nat :=
  let v := state.vertex
  let left := state.used &&& (2^v-1)
  let right := state.used - (state.used &&& (2^(v+1)-1))
  let lo := max (if left = 0 then 0 else left.log2+1) (v-budget)
  let hi := min (if right = 0 then size-1 else (right &&& (2^size-right)).log2-1)
    (min (size-1) (v+budget))
  2^(hi+1)-2^lo

private def jumpEmit (size : Nat) (state : JumpState) (active : Nat) : List (Nat × List Nat) :=
  if active = 0 then [] else
    let avail := jumpAvailable size state (15-state.steps)
    [3,7,15].flatMap fun len =>
      if state.steps ≤ len then
        let r := len-state.steps
        let targets := if r = 0 then [state.vertex] else
          (if r ≤ state.vertex then [state.vertex-r] else []) ++ [state.vertex+r]
        targets.filterMap fun t =>
          if avail.testBit t && active.testBit t then some (t,state.tail ++ jumpRun state.vertex t)
          else none
      else []

private def jumpNext (size : Nat) (rows : List Nat) (sources : Nat) (state : JumpState) : List JumpState :=
  if state.steps < 15 then
    let avail := jumpAvailable size state (14-state.steps)
    (jumpIndices size (sources &&& avail)).flatMap fun a =>
      let occupied := state.used ||| jumpRunMask state.vertex a
      let row := jumpLookup rows a
      (jumpIndices size (row ^^^ (row &&& occupied))).map fun b =>
        ⟨b, occupied ||| 2^b, state.steps+jumpDistance state.vertex a+1,
          state.tail ++ jumpRun state.vertex a ++ [b]⟩
  else []

private def jumpStop (state : JumpState) (active : Nat) : Bool :=
  (active &&& state.used == active) || (state.steps == 15)

/-- Certified endpoint removal by consecutive runs and nonconsecutive chords.
On other diagrams it remains sound even when it finds fewer witnesses. -/
def jumpSweepAll (neighbors : Nat → List Nat) (size start active : Nat) : Nat :=
  let rows := jumpChordRows neighbors size
  witnessSweep neighbors start (jumpEmit size) (jumpNext size rows (jumpSources rows size))
    jumpStop 15 ⟨start,2^start,0,[]⟩ active

theorem jumpSweepAll_hit (neighbors : Nat → List Nat) (size start active target : Nat)
    (present : active.testBit target = true)
    (gone : (jumpSweepAll neighbors size start active).testBit target = false) :
    (endpoints neighbors 3 start (2^start)).testBit target = true ∨
    (endpoints neighbors 7 start (2^start)).testBit target = true ∨
    (endpoints neighbors 15 start (2^start)).testBit target = true := by
  unfold jumpSweepAll at gone
  have hit : (forbiddenEndpoints neighbors start).testBit target = true :=
    witnessSweep_hit neighbors start _ _ _ 15 _ active target present gone
  simpa only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff, or_assoc] using hit

end W402.EndpointMasks
