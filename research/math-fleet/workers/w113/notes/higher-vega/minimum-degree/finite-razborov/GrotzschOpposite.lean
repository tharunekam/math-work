import GrotzschFifteen

namespace W113.JinEndpoint

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-- Integral list weights for the five nonconsecutive pairs. -/
def oppositeWeights : Fin 5 → Fin 11 → Nat := ![
  ![25, 15, 25, 15, 15, 10, 10, 10, 20, 20, 20],
  ![15, 25, 15, 25, 15, 20, 10, 10, 10, 20, 20],
  ![15, 15, 25, 15, 25, 20, 20, 10, 10, 10, 20],
  ![25, 15, 15, 25, 15, 10, 20, 20, 10, 10, 20],
  ![15, 25, 15, 15, 25, 10, 10, 20, 20, 10, 20]]

def oppositeTally (k : Fin 5) (r : Fin 11 → Bool) : Nat :=
  (∑ j, oppositeWeights k j * (r j).toNat) +
    10 * (compatible r (ninePattern k)).toNat +
    10 * (compatible r (ninePattern (k+2))).toNat

def goodPairTally (r : Fin 11 → Bool) : Prop :=
  valid r → ∀ k : Fin 5, oppositeTally k r ≤ 70
instance (r : Fin 11 → Bool) : Decidable (goodPairTally r) := by
  unfold goodPairTally
  infer_instance

private theorem pair0 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false false false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair1 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false false false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair2 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false false true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair3 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false false true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair4 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false true false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair5 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false true false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair6 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false true true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair7 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile false true true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair8 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true false false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair9 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true false false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair10 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true false true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair11 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true false true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair12 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true true false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair13 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true true false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair14 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true true true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem pair15 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    goodPairTally (profile true true true true b4 b5 b6 b7 b8 b9 b10) := by decide

theorem opposite_row (r : Fin 11 → Bool) (h : valid r) (k : Fin 5) :
    oppositeTally k r ≤ 70 := by
  have hall : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool, goodPairTally (profile b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exact pair0
    · exact pair1
    · exact pair2
    · exact pair3
    · exact pair4
    · exact pair5
    · exact pair6
    · exact pair7
    · exact pair8
    · exact pair9
    · exact pair10
    · exact pair11
    · exact pair12
    · exact pair13
    · exact pair14
    · exact pair15
  have hvec : profile (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) = r := by
    funext j
    fin_cases j <;> rfl
  have v := hall (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10)
  rw [hvec] at v
  exact v h k

theorem opposite_own : ∀ k : Fin 5,
    oppositeTally k (fun j => (ninePattern k).testBit j.val) = 65 := by decide

theorem opposite_mass : ∀ k : Fin 5, (∑ j : Fin 11, oppositeWeights k j) = 185 := by decide

/-- Double count weighted incidences for an arbitrary finite family of original vertices. -/
theorem double_count_marks {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : I → V) (w : I → Nat) :
    (∑ x : V, ∑ i : I, w i * (decide (G.Adj x (m i))).toNat) =
      ∑ i : I, w i * (G.neighborSet (m i)).ncard := by
  have eb (b : Bool) : (if b then (1 : Nat) else 0) = b.toNat := by cases b <;> rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  exact congrArg (fun z => w i * z)
    (by simpa only [eb] using sum_adj_eq_neighborSet_ncard G (m i))

theorem opposite_impossible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (hmin : ∀ x : V, 14 * Fintype.card V ≤ 41 * (G.neighborSet x).ncard)
    (k : Fin 5) (q p : V)
    (hq : ∀ j : Fin 11, observed G v u w q j = (ninePattern k).testBit j.val)
    (hp : ∀ j : Fin 11, observed G v u w p j = (ninePattern (k+2)).testBit j.val) :
    False := by
  let h (x y : V) := (decide (G.Adj x y)).toNat
  let physical (x : V) := (∑ j, oppositeWeights k j * h x (mark v u w j)) +
    10 * h x q + 10 * h x p
  have eb (b : Bool) : (if b then (1 : Nat) else 0) = b.toNat := by cases b <;> rfl
  have alone (x y : V) (t : Fin 5)
      (ey : ∀ j, observed G v u w y j = (ninePattern t).testBit j.val) :
      h x y ≤ (compatible (observed G v u w x) (ninePattern t)).toNat := by
    by_cases e : G.Adj x y
    · have hc : compatible (observed G v u w x) (ninePattern t) = true := by
        apply decide_eq_true
        intro j hx
        obtain ⟨ex, wy⟩ := hx
        rw [← ey j] at wy
        have e1 : G.Adj x (mark v u w j) := of_decide_eq_true ex
        have e2 : G.Adj y (mark v u w j) := of_decide_eq_true wy
        exact not_adj_both hcf e1.symm e2.symm e
      simp [h, e, hc]
    · simp [h, e]
  have hmajor (x : V) : physical x ≤ oppositeTally k (observed G v u w x) := by
    have hq' := alone x q k hq
    have hp' := alone x p (k+2) hp
    change (∑ j, oppositeWeights k j * (observed G v u w x j).toNat) +
       10 * h x q + 10 * h x p ≤ (∑ j, oppositeWeights k j * (observed G v u w x j).toNat) +
       10 * (compatible (observed G v u w x) (ninePattern k)).toNat +
       10 * (compatible (observed G v u w x) (ninePattern (k+2))).toNat
    omega
  have hbound (x : V) : physical x ≤ 70 :=
    (hmajor x).trans (opposite_row _ (observed_valid G hcf v u w hg x) k)
  have strict : physical q < 70 := by
    have hq' := hmajor q
    rw [show observed G v u w q = fun j => (ninePattern k).testBit j.val from funext hq,
        opposite_own] at hq'
    omega
  have total : (∑ x : V, physical x) < ∑ _x : V, (70 : Nat) :=
    Finset.sum_lt_sum (fun x _ => hbound x) ⟨q, Finset.mem_univ _, strict⟩
  have he (y : V) : (∑ x : V, h x y) = (G.neighborSet y).ncard := by
    simpa only [h, eb] using sum_adj_eq_neighborSet_ncard G y
  have hm : (∑ x : V, ∑ j, oppositeWeights k j * h x (mark v u w j)) =
      ∑ j, oppositeWeights k j * (G.neighborSet (mark v u w j)).ncard :=
    double_count_marks G (mark v u w) (oppositeWeights k)
  simp only [physical, Finset.sum_add_distrib, hm, ← Finset.mul_sum, he, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at total
  have hs : (∑ j : Fin 11, oppositeWeights k j * (14 * Fintype.card V)) ≤
      ∑ j : Fin 11, oppositeWeights k j * (41 * (G.neighborSet (mark v u w j)).ncard) :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hmin (mark v u w i))
  have hright : (∑ j : Fin 11, oppositeWeights k j * (41 * (G.neighborSet (mark v u w j)).ncard)) =
      41 * ∑ j : Fin 11, oppositeWeights k j * (G.neighborSet (mark v u w j)).ncard := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Finset.sum_mul, opposite_mass, hright] at hs
  have hqmin := hmin q
  have hpmin := hmin p
  omega

#print axioms opposite_row
#print axioms opposite_impossible

end W113.JinEndpoint
