import W51CrossPrefix
import W51ResetLanguage

/-! A time-dependent Boolean lookup invariant rules out slow
finite block trajectories. Each comparison is between two
specified roots across one actual black-wall reset. -/
namespace W51.ResetDeficit
open W51.BlackPairDelay W51.MovingPair W51.ResetPathExact W51.WeightedPrefix W51.CrossPrefix

def deficit (word : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (9-delay word)+deficit (reset word) n

theorem elapsed_identity (word n : Nat) : deficit word n+elapsed word n=9*n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    have previous := ih (reset word)
    have limited := delay_le word
    rw [deficit,W51.ObservationGrowth.elapsed_uncons]
    omega

structure Monitor (horizon allowance : Nat) where
  diagram : Model
  root : Nat → Nat → Nat
  source_zero : diagram.a=0
  target_zero : diagram.b=0
  valid : ∀ t b, t≤horizon → b≤allowance → root t b<diagram.size
  start : ∀ word b, b≤allowance → diagram.value word (root 0 b)=1
  empty : ∀ word, diagram.value word (root horizon allowance)=0

def Checked {horizon allowance : Nat} (M : Monitor horizon allowance) : Prop :=
  ∀ t b p, t<horizon → b≤allowance → p<128 → 9≤b+delay p →
  block M.diagram (M.root (t+1) b) (M.root t (b+delay p-9)) p=true

theorem accepts {horizon allowance : Nat} (M : Monitor horizon allowance) (all : Checked M) (word n b : Nat)
    (length : n≤horizon) (budget : b≤allowance) (small : deficit word n≤b) :
    1≤M.diagram.value word (M.root n b) := by
  induction n generalizing word b with
  | zero => exact Nat.le_of_eq (M.start word b budget).symm
  | succ n ih =>
    let d := delay word
    have bound : d≤9 := delay_le _
    have pieces : (9-d)+deficit (reset word) n≤b := small
    have allowed : 9≤b+d := by omega
    have room : b+d-9≤allowance := by omega
    have past := ih (reset word) (b+d-9) (by omega) room (by omega)
    have same : delay (word%128)=d := (delay_mod word).symm
    have job := all n b (word%128) (by omega) budget (Nat.mod_lt _ (by decide))
      (by rw [same]; exact allowed)
    rw [same] at job
    have step := block_sound M.diagram (M.root (n+1) b) (M.root n (b+d-9)) word
      (M.valid _ _ length budget) (M.valid _ _ (by omega) room) job
    simp only [M.source_zero,M.target_zero,Nat.zero_mul,Nat.zero_add] at step
    exact Nat.le_trans past step

theorem excluded {horizon allowance : Nat} (M : Monitor horizon allowance) (all : Checked M)
    (word : Nat) : allowance<deficit word horizon := by
  by_cases more : allowance<deficit word horizon
  · exact more
  · have lower := accepts M all word horizon allowance (Nat.le_refl _) (Nat.le_refl _) (by omega)
    rw [M.empty] at lower
    omega

theorem nine_ten (M : Monitor 9 2) (all : Checked M) :
    W51.ResetExtremalCost.maximum 9=78 ∧ W51.ResetExtremalCost.maximum 10=87 := by
  apply W51.ResetLanguage.nine_ten_of_uniform
  intro word
  by_cases small : elapsed word 9≤78
  · exact small
  · have sum := elapsed_identity word 9
    have impossible := excluded M all word
    omega

#print axioms elapsed_identity
#print axioms Checked
#print axioms accepts
#print axioms excluded
#print axioms nine_ten
end W51.ResetDeficit
