/- SPDX-License-Identifier: Apache-2.0
The finite word order and squareIndependent theorem are from the accepted
Erdős 591 proof by @aliuyar1234, OMA commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The dependent tower at the first limit and its simultaneous row shift are new.
-/
import W19TwoPart1
import W19LimitAlphabetSum
namespace W19OmegaRows
open Ordinal Set Erdos591Proof
noncomputable section

abbrev Nest (X : Type) : ℕ → Type
  | 0 => X
  | n+1 => Word (Nest X n)

abbrev rank (n : ℕ) : Ordinal.{0} := (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ (n : Ordinal.{0}))
abbrev target : Ordinal.{0} := (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0}))

private theorem rank_succ (n : ℕ) : rank (n+1) = (rank n) ^ (ω : Ordinal) := by
  simp only [rank,Nat.cast_add,Nat.cast_one,Ordinal.opow_add_one,Ordinal.opow_mul]

private theorem big (n : ℕ) : 2 ≤ rank n :=
  (Ordinal.natCast_lt_omega0 2).le.trans (by
    calc (ω : Ordinal) = ω ^ (1 : Ordinal) := (Ordinal.opow_one _).symm
         _ ≤ rank n := Ordinal.opow_le_opow_right Ordinal.omega0_pos
           (Order.one_le_iff_pos.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)))

private structure Ranked (X : Type) (n : ℕ) where
  [ord : LinearOrder X]
  [wf : WellFoundedLT X]
  ht : typeLT X = rank n

private def stage : (n : ℕ) → Ranked (Nest ℕ n) n
  | 0 => { ord := inferInstanceAs (LinearOrder ℕ), wf := inferInstanceAs (WellFoundedLT ℕ),
           ht := by simp [rank] }
  | n+1 => by
    let q := stage n
    letI := q.ord
    letI := q.wf
    letI : Fact (2 ≤ typeLT (Nest ℕ n)) := ⟨q.ht ▸ big n⟩
    exact {ord := inferInstanceAs (LinearOrder (Word (Nest ℕ n))),
           wf := inferInstanceAs (WellFoundedLT (Word (Nest ℕ n))),
           ht := Word.orderType.trans (by rw [q.ht,rank_succ])}

instance levelOrder (n : ℕ) : LinearOrder (Nest ℕ n) := (stage n).ord
instance levelWF (n : ℕ) : WellFoundedLT (Nest ℕ n) := (stage n).wf
instance levelCountable : (n : ℕ) → Countable (Nest ℕ n)
  | 0 => inferInstanceAs (Countable ℕ)
  | n+1 => letI := levelCountable n; inferInstanceAs (Countable (Word (Nest ℕ n)))
instance levelNonempty : (n : ℕ) → Nonempty (Nest ℕ n)
  | 0 => inferInstanceAs (Nonempty ℕ)
  | n+1 => inferInstanceAs (Nonempty (Word (Nest ℕ n)))

theorem level_type (n : ℕ) : typeLT (Nest ℕ n) = rank n := (stage n).ht

instance levelFact (n : ℕ) : Fact (2 ≤ typeLT (Nest ℕ n)) := ⟨(level_type n) ▸ big n⟩

abbrev Carrier := Σₗ n : ℕ, Nest ℕ n
abbrev height (v : Carrier) : ℕ := (ofLex v).1

def row (n : ℕ) (x : Nest ℕ n) : Carrier := toLex ⟨n,x⟩

theorem row_mono (n : ℕ) : StrictMono (row n) := by
  intro x y h
  exact Sigma.Lex.right _ _ h

theorem carrier_type : typeLT Carrier = target := by
  have norm : Order.IsNormal (fun b : Ordinal.{0} => (ω : Ordinal) ^ ((ω : Ordinal) ^ b)) :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  apply le_antisymm
  · apply W19PinningSuccessor.type_le_of_monotone_small_fibers _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
      (Ordinal.isPrincipal_add_omega0_opow _) height
    · intro x y h
      rcases Sigma.Lex.le_def.mp h with h|⟨h,_⟩
      · exact h.le
      · exact h.le
    · intro n
      change typeLT {v : Carrier | W19LimitAlphabetSum.key v = n} < target
      rw [W19LimitAlphabetSum.fiber,level_type]
      exact norm.strictMono (Ordinal.natCast_lt_omega0 n)
  · apply (norm.le_iff_forall_le Ordinal.isSuccLimit_omega0).mpr
    intro d hd
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hd
    exact (level_type n).ge.trans (RelEmbedding.ofMonotone _ (row_mono n)).ordinal_type_le

/-- Simultaneously thin all finite heights in the carrier of the first limit.
The image of row n lies in row n+1 and is independent. -/
theorem homogeneous_rows (G : SimpleGraph Carrier) (hg : G.CliqueFree 3) :
    ∃ e : Carrier ↪o Carrier, (∀ x, height (e x) = height x+1) ∧
      ∀ u v, height u=height v → ¬ G.Adj (e u) (e v) := by
  classical
  have solve (n : ℕ) : ∃ f : Nest ℕ n → Nest ℕ (n+1), StrictMono f ∧
      ∀ x y, ¬ G.Adj (row (n+1) (f x)) (row (n+1) (f y)) := by
    let e := OrderEmbedding.ofStrictMono _ (row_mono (n+1))
    have free := hg.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
    apply Erdos591Proof.squareIndependent (level_type n) _ (G.comap e) free
    rw [level_type n]
    apply le_trans _ (level_type (n+1)).ge
    rw [rank_succ]
    calc rank n * rank n = (rank n) ^ (2 : ℕ) := (pow_two _).symm
         _ ≤ (rank n) ^ (ω : Ordinal) := by
           rw [← Ordinal.opow_natCast]
           exact Ordinal.opow_le_opow_right (zero_lt_two.trans_le (big n)) (Ordinal.natCast_lt_omega0 2).le
  choose f hf hind using solve
  let emb (v : Carrier) : Carrier := row (height v+1) (f _ (ofLex v).2)
  have mono : StrictMono emb := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    cases h with
    | left _ _ h => exact Sigma.Lex.left _ _ (Nat.succ_lt_succ h)
    | right _ _ h => exact Sigma.Lex.right _ _ (hf _ h)
  refine ⟨OrderEmbedding.ofStrictMono _ mono,fun _ => rfl,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change i=j at h
  subst j
  exact hind i x y

/-- The positive relation at core omega reduces exactly to graphs with no
same-height edges on the finite-height nested-word carrier. -/
theorem ramsey_iff_distinct_rows : OrdinalCardinalRamsey target target 3 ↔
    ∀ G : SimpleGraph Carrier, G.CliqueFree 3 → (∀ x y, height x=height y → ¬ G.Adj x y) →
      ∃ S : Set Carrier, G.IsIndepSet S ∧ typeLT S = target := by
  have base := W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on target target 3 carrier_type
  refine (show OrdinalCardinalRamsey target target 3 ↔ _ from by simpa using base).trans ?_
  constructor
  · exact fun h G free _ => h G free
  · intro h G free
    obtain ⟨e,_,hi⟩ := homogeneous_rows G free
    have pull := free.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
    obtain ⟨S,hS,ht⟩ := h (G.comap e) pull hi
    obtain ⟨good,he⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e G hS
    exact ⟨e '' S,good,he.trans ht⟩
end
end W19OmegaRows
