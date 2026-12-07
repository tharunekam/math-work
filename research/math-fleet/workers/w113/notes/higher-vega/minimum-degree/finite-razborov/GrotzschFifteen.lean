import GrotzschMarking

/-! A strict-one-third structural obstruction using fifteen actual positions in the graph. -/

namespace W113.JinEndpoint

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def ninePattern : Fin 5 → Nat := ![417, 834, 676, 360, 720]

def compatible (r : Fin 11 → Bool) (m : Nat) : Bool :=
  decide (∀ j : Fin 11, ¬ (r j = true ∧ m.testBit j.val = true))

def nonApexSeen (r : Fin 11 → Bool) : Nat :=
  ((r 0).toNat + (r 1).toNat + (r 2).toNat + (r 3).toNat + (r 4).toNat) +
  ((r 5).toNat + (r 6).toNat + (r 7).toNat + (r 8).toNat + (r 9).toNat)

def possibleWitnesses (r : Fin 11 → Bool) : Nat :=
  ∑ i : Fin 5, (compatible r (ninePattern i)).toNat

def tally (r : Fin 11 → Bool) : Nat := nonApexSeen r + possibleWitnesses r

def admissibleTally (r : Fin 11 → Bool) : Prop := valid r → tally r ≤ 5
instance (r : Fin 11 → Bool) : Decidable (admissibleTally r) := by
  unfold admissibleTally
  infer_instance

private theorem tally0 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false false false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally1 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false false false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally2 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false false true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally3 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false false true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally4 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false true false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally5 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false true false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally6 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false true true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally7 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile false true true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally8 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true false false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally9 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true false false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally10 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true false true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally11 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true false true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally12 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true true false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally13 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true true false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally14 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true true true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem tally15 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    admissibleTally (profile true true true true b4 b5 b6 b7 b8 b9 b10) := by decide

theorem five_position_row (r : Fin 11 → Bool) (h : valid r) : tally r ≤ 5 := by
  have hall : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool, admissibleTally (profile b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exact tally0
    · exact tally1
    · exact tally2
    · exact tally3
    · exact tally4
    · exact tally5
    · exact tally6
    · exact tally7
    · exact tally8
    · exact tally9
    · exact tally10
    · exact tally11
    · exact tally12
    · exact tally13
    · exact tally14
    · exact tally15
  have hvec : profile (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) = r := by
    funext j
    fin_cases j <;> rfl
  have hh := hall (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10)
  rw [hvec] at hh
  exact hh h

theorem nines_strict : ∀ i : Fin 5, tally (fun j => (ninePattern i).testBit j.val) = 4 := by decide

private theorem bool_nat (b : Bool) : (if b then (1 : Nat) else 0) = b.toNat := by
  cases b <;> rfl

private theorem group_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : Fin 5 → V) :
    (∑ x : V, ∑ i : Fin 5, (decide (G.Adj x (g i))).toNat) =
      ∑ i : Fin 5, (G.neighborSet (g i)).ncard := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [bool_nat] using sum_adj_eq_neighborSet_ncard G (g i)

theorem five_nines_impossible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (hmin : ∀ x : V, Fintype.card V ≤ 3 * (G.neighborSet x).ncard)
    (q : Fin 5 → V)
    (hq : ∀ i : Fin 5, ∀ j : Fin 11, observed G v u w (q i) j = (ninePattern i).testBit j.val) :
    False := by
  let hits (x : V) (g : Fin 5 → V) := ∑ i : Fin 5, (decide (G.Adj x (g i))).toNat
  let physical (x : V) := hits x v + hits x u + hits x q
  have blocked (x : V) (i : Fin 5) (h : G.Adj x (q i)) :
      compatible (observed G v u w x) (ninePattern i) = true := by
    apply decide_eq_true
    intro j hx
    obtain ⟨hx, hqj⟩ := hx
    have he : G.Adj x (mark v u w j) := of_decide_eq_true hx
    rw [← hq i j] at hqj
    have hf : G.Adj (q i) (mark v u w j) := of_decide_eq_true hqj
    exact not_adj_both hcf he.symm hf.symm h
  have bounds (x : V) : physical x ≤ tally (observed G v u w x) := by
    have hfirst : hits x v + hits x u = nonApexSeen (observed G v u w x) := by
      unfold hits
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      rfl
    unfold physical tally
    rw [hfirst]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    by_cases h : G.Adj x (q i)
    · simp only [decide_eq_true h, blocked x i h, le_refl]
    · simp [h]
  have hbound (x : V) : physical x ≤ 5 :=
    (bounds x).trans (five_position_row _ (observed_valid G hcf v u w hg x))
  have strict : physical (q 0) < 5 := by
    have e : observed G v u w (q 0) = fun j => (ninePattern 0).testBit j.val := funext (hq 0)
    have h := bounds (q 0)
    rw [e, nines_strict] at h
    omega
  have total : (∑ x : V, physical x) < ∑ _x : V, (5 : Nat) :=
    Finset.sum_lt_sum (fun x _ => hbound x) ⟨q 0, Finset.mem_univ _, strict⟩
  simp only [physical, hits, Finset.sum_add_distrib, group_count, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at total
  simp only [Fin.sum_univ_five] at total
  have v0 := hmin (v 0)
  have v1 := hmin (v 1)
  have v2 := hmin (v 2)
  have v3 := hmin (v 3)
  have v4 := hmin (v 4)
  have u0 := hmin (u 0)
  have u1 := hmin (u 1)
  have u2 := hmin (u 2)
  have u3 := hmin (u 3)
  have u4 := hmin (u 4)
  have q0 := hmin (q 0)
  have q1 := hmin (q 1)
  have q2 := hmin (q 2)
  have q3 := hmin (q 3)
  have q4 := hmin (q 4)
  omega

theorem missing_nine_signature {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (hmin : ∀ x : V, Fintype.card V ≤ 3 * (G.neighborSet x).ncard) :
    ∃ i : Fin 5, ∀ x : V,
      ¬ (∀ j : Fin 11, observed G v u w x j = (ninePattern i).testBit j.val) := by
  classical
  by_contra hn
  push_neg at hn
  choose q hq using hn
  exact five_nines_impossible G hcf v u w hg hmin q hq

#print axioms five_position_row
#print axioms nines_strict
#print axioms missing_nine_signature

end W113.JinEndpoint
