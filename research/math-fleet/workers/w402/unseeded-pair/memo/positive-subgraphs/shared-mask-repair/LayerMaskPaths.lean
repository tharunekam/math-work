import TargetPruning

/-! Remove endpoints of simple paths using only bit masks for the available neighbors.
All removals are justified by the existing path semantics on a specified neighbor list. -/
namespace W402.EndpointMasks

def withoutBits (bits excluded : Nat) : Nat := bits ^^^ (bits &&& excluded)

theorem withoutBits_bit (bits excluded vertex : Nat) :
    (withoutBits bits excluded).testBit vertex = (bits.testBit vertex && !excluded.testBit vertex) := by
  simp only [withoutBits, Nat.testBit_xor, Nat.testBit_and]
  cases bits.testBit vertex <;> cases excluded.testBit vertex <;> rfl

def scanRow (step : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, targets => targets
  | fuel+1, row, targets =>
    if row = 0 ∨ targets = 0 then targets else
      scanRow step fuel (eraseTarget row row.log2) (step row.log2 targets)

theorem scanRow_removed (step : Nat → Nat → Nat) (last : Nat)
    (closed : Nat → Prop) (one : ∀ vertex targets, targets.testBit last = true →
      (step vertex targets).testBit last = false → closed vertex)
    (fuel row targets : Nat) (present : targets.testBit last = true)
    (removed : (scanRow step fuel row targets).testBit last = false) :
    ∃ vertex, row.testBit vertex = true ∧ closed vertex := by
  induction fuel generalizing row targets with
  | zero =>
    change targets.testBit last = false at removed
    rw [present] at removed
    cases removed
  | succ fuel ih =>
    by_cases stopped : row = 0 ∨ targets = 0
    · have gone : targets.testBit last = false := by simpa only [scanRow, if_pos stopped] using removed
      rw [present] at gone
      cases gone
    · have tail : (scanRow step fuel (eraseTarget row row.log2) (step row.log2 targets)).testBit last =
          false := by simpa only [scanRow, if_neg stopped] using removed
      cases after : (step row.log2 targets).testBit last with
      | false =>
        exact ⟨row.log2, Nat.testBit_log2 (fun z => stopped (Or.inl z)), one _ _ present after⟩
      | true =>
        obtain ⟨v, hit, proof⟩ := ih _ _ after tail
        exact ⟨v, eraseTarget_keeps row row.log2 v hit, proof⟩

def pruneRows (rows : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, targets => eraseTarget targets v
  | depth+1, v, used, targets =>
    let choices := withoutBits (rows depth v) used
    if depth = 0 then withoutBits targets choices else
      scanRow (fun w pending => pruneRows rows depth w (used ||| 2^w) pending) 22 choices targets

theorem pruneRows_removed (rows : Nat → Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ d u v, (rows d u).testBit v = true → v ∈ neighbors u)
    (depth start used targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRows rows depth start used targets).testBit last = false) :
    (endpoints neighbors depth start used).testBit last = true := by
  induction depth generalizing start used targets with
  | zero =>
    have same := eraseTarget_removed targets start last present removed
    subst last
    exact Nat.testBit_two_pow_self
  | succ depth ih =>
    let choices := withoutBits (rows depth start) used
    have available (w : Nat) (hit : choices.testBit w = true) :
        w ∈ neighbors start ∧ used.testBit w = false := by
      change (withoutBits (rows depth start) used).testBit w = true at hit
      rw [withoutBits_bit] at hit
      have pair := Bool.and_eq_true_iff.mp hit
      have fresh : used.testBit w = false := by
        cases bit : used.testBit w with
        | false => rfl
        | true =>
          have no := pair.2
          rw [bit] at no
          cases no
      exact ⟨edge depth start w pair.1, fresh⟩
    apply (member_unionMasks _ last).mpr
    by_cases terminal : depth = 0
    · subst depth
      have lost : (withoutBits targets choices).testBit last = false := removed
      rw [withoutBits_bit, present, Bool.true_and] at lost
      have hit : choices.testBit last = true := by
        cases bit : choices.testBit last
        · rw [bit] at lost
          cases lost
        · rfl
      obtain ⟨mem, free⟩ := available last hit
      refine ⟨_, List.mem_map.mpr ⟨last, mem, rfl⟩, ?_⟩
      simpa only [free, Bool.false_eq_true, if_false, endpoints] using (Nat.testBit_two_pow_self (n := last))
    · let step := fun w pending => pruneRows rows depth w (used ||| 2^w) pending
      have gone : (scanRow step 22 choices targets).testBit last = false := by
        simpa only [pruneRows, if_neg terminal, step, choices] using removed
      let closed := fun w => (endpoints neighbors depth w (used ||| 2^w)).testBit last = true
      have one (w pending : Nat) (before : pending.testBit last = true)
          (after : (step w pending).testBit last = false) : closed w :=
        ih w (used ||| 2^w) pending before after
      obtain ⟨w, hit, found⟩ := scanRow_removed step last closed one 22 choices targets present gone
      obtain ⟨mem, free⟩ := available w hit
      refine ⟨_, List.mem_map.mpr ⟨w, mem, rfl⟩, ?_⟩
      simpa only [free, Bool.false_eq_true, if_false] using found

/-- Each 21-bit field lists the vertices that the guide permits at one remaining depth. -/
def layerMask (code depth : Nat) : Nat :=
  (code >>> (21 * depth)) &&& 0x1fffff

abbrev PhaseCodes := Nat → Nat
abbrev Guide := Nat → PhaseCodes

def scanPhase (rows : Nat → Nat) (code depth start targets : Nat) : Nat :=
  let mask := layerMask code 0
  let selected := targets &&& mask
  if selected = 0 then targets else
    withoutBits targets mask |||
      pruneRows (fun d v => rows v &&& layerMask code d) depth start (2^start) selected

theorem scanPhase_removed (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (code depth start targets last : Nat) (present : targets.testBit last = true)
    (removed : (scanPhase rows code depth start targets).testBit last = false) :
    (endpoints neighbors depth start (2^start)).testBit last = true := by
  let mask := layerMask code 0
  let selected := targets &&& mask
  let filtered := fun d v => rows v &&& layerMask code d
  let result := pruneRows filtered depth start (2^start) selected
  change (if selected = 0 then targets else withoutBits targets mask ||| result).testBit last = false at removed
  by_cases empty : selected = 0
  · rw [if_pos empty, present] at removed
    cases removed
  · rw [if_neg empty, Nat.testBit_or, withoutBits_bit, present, Bool.true_and] at removed
    cases active : mask.testBit last with
    | false => simp [active] at removed
    | true =>
      have before : selected.testBit last = true := by
        simp [selected, Nat.testBit_and, present, active]
      have after : result.testBit last = false := by simpa [active] using removed
      have subset (d u v : Nat) (hit : (filtered d u).testBit v = true) : v ∈ neighbors u := by
        change (rows u &&& layerMask code d).testBit v = true at hit
        rw [Nat.testBit_and] at hit
        exact edge u v (Bool.and_eq_true_iff.mp hit).1
      exact pruneRows_removed filtered neighbors subset depth start (2^start) selected last before after

def pruneRowCycles (codes : PhaseCodes) (rows : Nat → Nat) (start targets : Nat) : Nat :=
  let first := scanPhase rows (codes 0) 3 start targets
  let second := scanPhase rows (codes 1) 7 start first
  scanPhase rows (codes 2) 15 start second

private theorem threeCuts {P Q R : Prop} (long : Bool) (first second third : Nat → Nat)
    (targets last : Nat)
    (one : ∀ t, t.testBit last = true → (first t).testBit last = false → P)
    (two : ∀ t, t.testBit last = true → (second t).testBit last = false → Q)
    (three : ∀ t, t.testBit last = true → (third t).testBit last = false → R)
    (present : targets.testBit last = true)
    (removed : (if long then third (second (first targets)) else second (first targets)).testBit last = false) :
    P ∨ Q ∨ R := by
  cases a : (first targets).testBit last with
  | false => exact Or.inl (one _ present a)
  | true =>
    cases b : (second (first targets)).testBit last with
    | false => exact Or.inr (Or.inl (two _ a b))
    | true =>
      cases long with
      | false =>
        change (second (first targets)).testBit last = false at removed
        rw [b] at removed
        cases removed
      | true => exact Or.inr (Or.inr (three _ b removed))

set_option maxRecDepth 16384 in
theorem pruneRowCycles_removed (codes : PhaseCodes) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (edge : ∀ u v, (rows u).testBit v = true → v ∈ neighbors u)
    (start targets last : Nat) (present : targets.testBit last = true)
    (removed : (pruneRowCycles codes rows start targets).testBit last = false) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
    (endpoints neighbors 7 start (2^start)).testBit last = true ∨
    (endpoints neighbors 15 start (2^start)).testBit last = true := by
  exact threeCuts true
    (scanPhase rows (codes 0) 3 start) (scanPhase rows (codes 1) 7 start)
    (scanPhase rows (codes 2) 15 start) targets last
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 0) 3 start t last yes no)
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 1) 7 start t last yes no)
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 2) 15 start t last yes no)
    present removed

end W402.EndpointMasks

#print axioms W402.EndpointMasks.withoutBits_bit
#print axioms W402.EndpointMasks.scanRow_removed
#print axioms W402.EndpointMasks.pruneRows_removed
#print axioms W402.EndpointMasks.scanPhase_removed
#print axioms W402.EndpointMasks.pruneRowCycles_removed
