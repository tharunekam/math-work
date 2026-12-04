/- SPDX-License-Identifier: Apache-2.0 -/
import W19ObstructionChain
import W19CountergraphNormalForm

/-! Independent block fusion on the first limit carrier. The residual keeps
all common non-neighbors of the entire chosen block. -/
namespace W19BlockResidual
open Ordinal Set W19OmegaRows
noncomputable section

def residual (g : SimpleGraph Carrier) (S B : Set Carrier) : Set Carrier :=
  {y | y ∈ S ∧ ∀ x ∈ B, ¬g.Adj x y}

theorem rank_lt_target (n : ℕ) : rank n < target :=
  ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono
    (natCast_lt_omega0 n)

theorem cofinal (a : Ordinal.{0}) (h : ∀ n, rank n ≤ a) : target ≤ a := by
  apply (((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).le_iff_forall_le
    isSuccLimit_omega0).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := lt_omega0.mp hi
  exact h n

private theorem sub_le {S T : Set Carrier} (h : S ⊆ T) : typeLT S ≤ typeLT T :=
  W19NeighborhoodPruning.monoBound (fun x : S => (⟨x.val, h x.property⟩ : T))
    (fun _ _ hlt => hlt)

theorem fuse (g : SimpleGraph Carrier) (S : Set Carrier) (hs : typeLT S = target)
    (step : ∀ R ⊆ S, typeLT R = target → ∀ n : ℕ, ∃ B ⊆ R,
      g.IsIndepSet B ∧ rank n ≤ typeLT B ∧ typeLT (residual g R B) = target) :
    ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target := by
  classical
  let Q := {R : Set Carrier // R ⊆ S ∧ typeLT R = target}
  have next (n : ℕ) (q : Q) := step q.val q.property.1 q.property.2 n
  choose block inside independent mass remaining using next
  let nextQ (n : ℕ) (q : Q) : Q :=
    ⟨residual g q.val (block n q), fun _ hy => q.property.1 hy.1, remaining n q⟩
  let q : ℕ → Q := Nat.rec ⟨S,Set.Subset.rfl,hs⟩ nextQ
  let B (n : ℕ) := block n (q n)
  have dec : Antitone (fun n => (q n).val) :=
    antitone_nat_of_succ_le (fun _ _ h => h.1)
  have cross {i j : ℕ} (lt : i < j) {x y : Carrier} (hx : x ∈ B i) (hy : y ∈ B j) :
      ¬g.Adj x y := by
    have inNext : y ∈ (q (i+1)).val := dec lt (inside j (q j) hy)
    exact inNext.2 x hx
  let I := ⋃ n, B n
  refine ⟨I,?_,?_,le_antisymm ((type_set_le I).trans_eq carrier_type) (cofinal _ ?_)⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (q n).property.1 (inside n (q n) hn)
  · intro x hx y hy hne
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy i j with h | rfl | h
    · exact cross h hi hj
    · exact independent i (q i) hi hj hne
    · exact fun adj => cross h hj hi adj.symm
  · intro n
    exact (mass n (q n)).trans (sub_le (Set.subset_iUnion B n))

/-- Any countergraph localizes to one full suborder and one finite rank.
Every independent block at least that large has a small common residual. -/
theorem localize (g : SimpleGraph Carrier) (S : Set Carrier) (hs : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ R ⊆ S, typeLT R = target ∧ ∃ n : ℕ, ∀ B ⊆ R,
      g.IsIndepSet B → rank n ≤ typeLT B → typeLT (residual g R B) < target := by
  by_contra! h
  obtain ⟨I,hI,hi,ht⟩ := fuse g S hs (by
    intro R hR hT n
    obtain ⟨B,hB,hi,hm,hr⟩ := h R hR hT n
    exact ⟨B,hB,hi,hm, le_antisymm ((type_set_le _).trans_eq carrier_type) hr⟩)
  exact noFull I hI hi ht

end
end W19BlockResidual
