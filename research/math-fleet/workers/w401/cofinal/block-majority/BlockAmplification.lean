import Mathlib

/-! # Majority amplification over disjoint blocks of uniform finite samples -/

namespace ClauseBlocks

open Finset

private theorem perm_bad_to_good {α : Type*} [Fintype α]
    (s : Finset α) (half : Fintype.card α ≤ 2 * s.card) :
    ∃ e : Equiv.Perm α, ∀ x, x ∉ s → e x ∈ s := by
  classical
  let b := sᶜ
  have hb : b.card ≤ s.card := by
    have total := Finset.card_add_card_compl s
    change (sᶜ).card ≤ s.card
    omega
  obtain ⟨t,ht,hsize⟩ := Finset.exists_subset_card_eq hb
  let e : b ≃ t := Finset.equivOfCardEq hsize.symm
  let e' : {x : α // x ∉ b} ≃ {x : α // x ∉ t} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl
      (fun x : α => x ∈ b) (fun x : α => x ∈ t) (Fintype.card_congr e))
  let left := Equiv.sumCompl (fun x : α => x ∈ b)
  let right := Equiv.sumCompl (fun x : α => x ∈ t)
  refine ⟨left.symm.trans ((e.sumCongr e').trans right),?_⟩
  intro x hx
  have bx : x ∈ b := by simpa [b] using hx
  change right ((e.sumCongr e') (left.symm x)) ∈ s
  have hx' : left.symm x = Sum.inl ⟨x,bx⟩ := Equiv.sumCompl_symm_apply_of_pos bx
  rw [hx']
  exact ht (e ⟨x,bx⟩).property

/-- If at least half the values are positive, at least half of all tuples have
at least as many positive coordinates as negative ones. The coordinates are
sampled independently with replacement, and ties are included. -/
theorem half_of_half {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (half : Fintype.card α ≤ 2 * s.card) (B : ℕ) :
    Fintype.card (Fin B → α) ≤ 2 * (Finset.univ.filter (fun u : Fin B → α =>
      B ≤ 2 * (Finset.univ.filter (fun i : Fin B => u i ∈ s)).card)).card := by
  classical
  obtain ⟨e,he⟩ := perm_bad_to_good s half
  let countSet (u : Fin B → α) := Finset.univ.filter (fun i : Fin B => u i ∈ s)
  let winners := Finset.univ.filter (fun u : Fin B → α => B ≤ 2 * (countSet u).card)
  have sends (u : Fin B → α) (hu : u ∉ winners) : (fun i => e (u i)) ∈ winners := by
    have small : ¬ B ≤ 2 * (countSet u).card := by simpa [winners] using hu
    have sub : (countSet u)ᶜ ⊆ countSet (fun i => e (u i)) := by
      intro i hi
      have hbad : u i ∉ s := by simpa [countSet] using hi
      simpa [countSet] using he (u i) hbad
    have hle := Finset.card_le_card sub
    have add := Finset.card_add_card_compl (countSet u)
    rw [Fintype.card_fin] at add
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by omega⟩
  let f : ↥(winnersᶜ) → ↥winners := fun u =>
    ⟨fun i => e (u.val i),sends u.val (Finset.mem_compl.mp u.property)⟩
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    exact e.injective (congrFun (congrArg Subtype.val h) i)
  have hle : winner(sᶜ).card ≤ winners.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have total := Finset.card_add_card_compl winners
  change Fintype.card (Fin B → α) ≤ 2 * winners.card
  omega

/-- A positive block certifies more than n/d failed clauses for every assignment.
Consequently a majority cannot be positive under the stated total error budget. -/
theorem sound_count {B d n : ℕ} (hB : 0 < B) (errs : Fin B → ℕ)
    (pos : Finset (Fin B)) (cert : ∀ j ∈ pos, n < d * errs j)
    (budget : 2 * d * (∑ j, errs j) ≤ B * n) : 2 * pos.card < B := by
  classical
  have cost : pos.card * (n+1) ≤ d * (∑ j, errs j) := by
    calc
      pos.card * (n+1) = ∑ _j ∈ pos, (n+1) := by simp
      _ ≤ ∑ j ∈ pos, d * errs j := Finset.sum_le_sum (fun j hj => cert j hj)
      _ ≤ ∑ j : Fin B, d * errs j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = d * (∑ j, errs j) := (Finset.mul_sum _ _ _).symm
  by_contra! h
  have hn := Nat.mul_le_mul_right n h
  have hp : 0 < pos.card := by omega
  nlinarith

/-- Split a flat ordered list into B contiguous blocks of width m. -/
def chunks {C : Type*} (B m : ℕ) :
    (Fin (B*m) → C) ≃ (Fin B → Fin m → C) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl C)).trans (Equiv.curry _ _ _)

/-- The complete-block assumption translates the finite product count literally
to the uniform distribution on ordered flat arrays. -/
theorem flat_half {C : Type*} [Fintype C] [DecidableEq C] (B m : ℕ)
    (s : Finset (Fin m → C)) (half : Fintype.card (Fin m → C) ≤ 2 * s.card) :
    Fintype.card (Fin (B*m) → C) ≤ 2 * (Finset.univ.filter (fun I : Fin (B*m) → C =>
      B ≤ 2 * (Finset.univ.filter (fun i : Fin B => chunks B m I i ∈ s)).card)).card := by
  classical
  let e := @chunks C B m
  let pred (u : Fin B → Fin m → C) := B ≤ 2 * (Finset.univ.filter (fun i => u i ∈ s)).card
  have card : (Finset.univ.filter (fun I : Fin (B*m) → C => pred (e I))).card =
      (Finset.univ.filter pred).card := by
    rw [Finset.card_filter, Finset.card_filter]
    simpa only [Nat.cast_id] using e.sum_comp (fun u => if pred u then (1:ℕ) else 0)
  change Fintype.card (Fin (B*m) → C) ≤ 2 * (Finset.univ.filter (fun I => pred (e I))).card
  rw [Fintype.card_congr e,card]
  exact half_of_half s half B

/-- Exact additivity of the loss for a fixed assignment on disjoint blocks.
The predicate can test any clause type, including ordered signed triples. -/
theorem flat_loss {C : Type*} (B m : ℕ) (bad : C → Bool) (I : Fin (B*m) → C) :
    (Finset.univ.filter (fun j : Fin (B*m) => bad (I j) = true)).card =
      ∑ i : Fin B, (Finset.univ.filter (fun j : Fin m => bad (chunks B m I i j) = true)).card := by
  classical
  have h := (@finProdFinEquiv B m).sum_comp
    (fun j : Fin (B*m) => if bad (I j) = true then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type] at h
  simp only [Finset.card_filter, Nat.cast_id]
  exact h.symm

end ClauseBlocks
