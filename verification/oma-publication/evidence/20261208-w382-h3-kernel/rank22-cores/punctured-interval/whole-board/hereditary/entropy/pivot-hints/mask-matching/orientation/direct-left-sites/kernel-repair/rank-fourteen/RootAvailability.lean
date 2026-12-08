module
prelude
public import LeftCoverage
public section

namespace OMA.Erdos142.Omission

def weight (missing : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if missing x then 1 else 0) + weight missing xs

def Free (s : Nat → Bool) (N : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+3*d<N →
    s a=true → s (a+d)=true → s (a+2*d)=true → s (a+3*d)=true → False

def physicalSites (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: physicalSites (start+1) n

theorem physicalSites_inside (start n : Nat) {x : Nat} (hx : x ∈ physicalSites start n) :
    start ≤ x ∧ x < start+n := by
  induction n generalizing start with
  | zero => simp [physicalSites] at hx
  | succ n ih =>
    rcases List.mem_cons.mp hx with first | later
    · omega
    · have h := ih (start+1) later
      omega

theorem useful_filter (s accept : Nat → Bool) (xs : List Nat)
    (kept : ∀ x ∈ xs, s x = true → accept x = true) :
    weight s (xs.filter accept) = weight s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => kept y (by simp [hy]))
    cases ha : accept x with
    | true => simp [List.filter_cons, ha, weight, tail]
    | false =>
      have absent : s x = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        have yes := kept x (by simp) on
        rw [ha] at yes
        contradiction
      simp [List.filter_cons, ha, weight, absent, tail]

def leftSites (w : Nat) : List Nat := (List.range 45).filter (fun j => w.testBit j)

/-- All 45 right positions are screened together against the occupied 45-site left word. -/
def maskCandidates (word : Nat) : List Nat :=
  let banned := _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision.forbidden
    (word % 2^45) 29
  (physicalSites 45 45).filter (fun j => !(banned.testBit j))

theorem maskCandidates_keeps {s : Nat → Bool} (free : Free s 90)
    (word : Nat) (held : ∀ j ∈ leftSites word, s j = true) :
    weight s (maskCandidates word) = weight s (physicalSites 45 45) := by
  have known : _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision.Known
      s (word % 2^45) := by
    intro j bit
    have small : j < 45 ∧ word.testBit j = true := by
      simpa only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] using bit
    exact ⟨by omega, held j (List.mem_filter.mpr ⟨List.mem_range.mpr small.1, small.2⟩)⟩
  unfold maskCandidates
  apply useful_filter
  intro j inside on
  have upper : j < 90 := by
    have bounds := physicalSites_inside 45 45 inside
    omega
  have clear := _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision.forbidden_clear
    free known upper on 29
  simp only [clear, Bool.not_false]

theorem example_right_sites : maskCandidates 32676235709899 =
    [65,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] := by decide +kernel

#print axioms maskCandidates_keeps
#print axioms example_right_sites
end OMA.Erdos142.Omission
