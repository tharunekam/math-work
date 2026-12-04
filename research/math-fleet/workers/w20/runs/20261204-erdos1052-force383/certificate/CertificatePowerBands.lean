import Mathlib
namespace FleetCertificate.PowerBands

structure Band where
  top : ℕ
  powers : List ℕ

/-- Every skipped exponent up to top has a proved compositeness witness. -/
def validBand (bad : ℕ → Bool) (d : ℕ) (b : Band) : Bool :=
  (List.range b.top).all (fun k => decide (k+1 ∈ b.powers) || bad (d * 2^(k+1)-1))

theorem power_mem (bad : ℕ → Bool) (sound : ∀ n, bad n = true → ¬ n.Prime)
    (d a : ℕ) (b : Band) (valid : validBand bad d b = true)
    (pos : 0 < a) (top : a ≤ b.top) (prime : (d*2^a-1).Prime) : a ∈ b.powers := by
  cases a with
  | zero => omega
  | succ k =>
    have hit := all_true_of_mem _ _ valid (List.mem_range.mpr (show k < b.top by omega))
    have h : decide (k+1 ∈ b.powers) = true ∨ bad (d*2^(k+1)-1) = true := by
      simpa only [Bool.or_eq_true] using hit
    exact h.elim of_decide_eq_true (fun x => False.elim (sound _ x prime))

inductive Table where
  | empty
  | node (d : ℕ) (b : Band) (l r : Table)

def valid (bad : ℕ → Bool) : Table → Bool
  | .empty => true
  | .node d b l r => validBand bad d b && valid bad l && valid bad r

def get (d : ℕ) : Table → Option Band
  | .empty => none
  | .node k b l r => if d < k then get d l else if k < d then get d r else some b

theorem get_valid (bad : ℕ → Bool) (d : ℕ) (tab : Table) (h : valid bad tab = true)
    (b : Band) (eq : get d tab = some b) : validBand bad d b = true := by
  induction tab with
  | empty => simp [get] at eq
  | node k c l r hl hr =>
    simp only [valid, Bool.and_eq_true] at h
    by_cases less : d < k
    · exact hl h.1.2 (by simpa only [get, if_pos less] using eq)
    · by_cases more : k < d
      · exact hr h.2 (by simpa only [get, if_neg less, if_pos more] using eq)
      · have same : d = k := by omega
        subst k
        have bc : c = b := Option.some.inj (by simpa only [get, if_neg less, if_neg more] using eq)
        simpa only [← bc] using h.1.1

def powersFor (tab : Table) (d N U : ℕ) : List Choice :=
  match get d tab with
  | none => choiceRange d N U exponentLimit 1
  | some b =>
    if U < d * 2^(b.top+1)-1 then
      (b.powers.filter (fun a => let r := d*2^a-1; decide (N ≤ r ∧ r ≤ U))).map (fun a => ⟨d,a⟩)
    else choiceRange d N U exponentLimit 1

theorem powersFor_complete (bad : ℕ → Bool) (sound : ∀ n, bad n = true → ¬ n.Prime)
    (t : Table) (h : valid bad t = true) (d a N U : ℕ)
    (pos : 0 < a) (bound : a ≤ exponentLimit) (lo : N ≤ d * 2^a - 1)
    (hi : d * 2^a - 1 ≤ U) (pp : (d * 2^a - 1).Prime) :
    (⟨d,a⟩ : Choice) ∈ powersFor t d N U := by
  have ordinary := choiceRange_complete d N U exponentLimit 1 a (by omega) (by omega) lo hi
  cases eq : get d t with
  | none => simpa only [powersFor, eq] using ordinary
  | some b =>
    by_cases use : U < d * 2^(b.top+1)-1
    · have fits : a ≤ b.top := by
        by_contra! contrary
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show b.top+1 ≤ a by omega)
        have cross := Nat.sub_le_sub_right (Nat.mul_le_mul_left d p) 1
        omega
      have inband := power_mem bad sound d a b (get_valid bad d t h b eq) pos fits pp
      simp only [powersFor, eq, if_pos use, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨inband, decide_eq_true ⟨lo, hi⟩⟩, rfl⟩
    · simpa only [powersFor, eq, if_neg use] using ordinary

def divisorPowers (t : Table) (s : State) : List Choice :=
  let U := cutoff s
  ((divisorList s.tokens).filter (boundedDivisorFit U)).eraseDups.flatMap (fun d =>
    powersFor t d s.lower U)

theorem divisorPowers_complete (bad : ℕ → Bool) (sound : ∀ n, bad n = true → ¬ n.Prime)
    (t : Table) (valid : PowerBands.valid bad t = true) (s : State) (d a : ℕ)
    (member : d ∈ divisorList s.tokens) (pos : 0 < a) (bound : a ≤ exponentLimit)
    (lo : s.lower ≤ d * 2^a - 1) (hi : d * 2^a - 1 ≤ cutoff s)
    (pp : (d * 2^a - 1).Prime) : (⟨d,a⟩ : Choice) ∈ divisorPowers t s := by
  have pow : 2^1 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by omega)
  have fit : boundedDivisorFit (cutoff s) d = true := by
    apply decide_eq_true
    change d * 2^1 - 1 ≤ cutoff s
    exact (Nat.sub_le_sub_right (Nat.mul_le_mul_left d pow) 1).trans hi
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, powersFor_complete bad sound t valid d a s.lower (cutoff s) pos bound lo hi pp⟩
  have inList : d ∈ (divisorList s.tokens).filter (boundedDivisorFit (cutoff s)) := List.mem_filter.mpr ⟨member,fit⟩
  simpa using inList

end FleetCertificate.PowerBands
