import PositiveGramPacket
import GramConsequenceSoundness
import ReflectedGramSoundness
import Mathlib.Tactic.LinearCombination

namespace Erdos132.PositiveGramPacket
open Erdos132.ReflectedSparse
open Erdos132.GramConsequence
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.MixedGram (det3 entry minor_zero)
open Erdos132.ReflectedPattern (minor vertex eval_determinant)

private theorem scaled_minor_zero (X : Nat → ℝ) (d : Nat → Nat → Poly)
    (p : Nat → Plane) (s : ℝ)
    (edge : ∀ i j, eval X (d i j) = s * sqDist (p i) (p j)) (code : Nat) :
    eval X (minor d code) = 0 := by
  rw [minor,eval_determinant]
  have det := minor_zero (p (vertex code 0)) (fun i => p (vertex code (i.val+1)))
    (fun j => p (vertex code (j.val+4)))
  simp only [det3,entry] at det
  simp only [det3,eval_sub,eval_add,edge]
  linear_combination s^3 * det

/-- All recorded univariate goals specialize to zero for any labelled physical
realization of the word. Scaling the squared metric permits normalization at
the first edge without changing the rank-two Gram identities. -/
theorem physical_goal (packet : Packet) (good : valid packet = true)
    (X : Nat → ℝ) (sites : Nat → Plane) (scale : ℝ)
    (edge : ∀ i j, eval X (table packet.n packet.k packet.word i j) =
      scale * sqDist (sites i) (sites j))
    (nz : ∀ f ∈ allowed packet.k, eval X f ≠ 0)
    (index : Nat) (target : Poly) (member : (index,target) ∈ packet.goals) :
    eval X target = 0 := by
  obtain ⟨steps,goals⟩ := Bool.and_eq_true_iff.mp good
  have initial_zero : ∀ p ∈ initial packet, eval X p = 0 := by
    intro p hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    exact scaled_minor_zero X _ sites scale edge c
  have allzero := GramConsequence.sound X (allowed packet.k) nz (initial packet)
    packet.rows initial_zero steps
  have lookup (ps : List Poly) (i : Nat) (h : ∀ p ∈ ps, eval X p = 0) :
      eval X (read i ps) = 0 := by
    induction ps generalizing i with
    | nil => cases i <;> rfl
    | cons p ps ih =>
      cases i with
      | zero => exact h p (.head _)
      | succ i => exact ih i (fun q hq => h q (.tail _ hq))
  have identity := equal_of_checked X (List.all_eq_true.mp goals (index,target) member)
  exact identity.symm.trans (lookup _ index allzero)

end Erdos132.PositiveGramPacket
#print axioms Erdos132.PositiveGramPacket.physical_goal
