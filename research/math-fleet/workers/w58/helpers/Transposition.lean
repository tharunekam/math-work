import Mathlib

open scoped BigOperators Classical

namespace MathFleet.W58.Transposition

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev flip {n : ℕ} (v : Cube n) (i : Fin n) : Cube n := Function.update v i (!v i)

variable {n : ℕ}

abbrev edgeAt (H : SimpleGraph (Cube n)) (v : Cube n) (i : Fin n) : Prop :=
  H.Adj v (flip v i)

/-- A full coordinate square would consist of these four undirected edges. -/
def NoSquare (H : SimpleGraph (Cube n)) : Prop :=
  ∀ (v : Cube n) (i j : Fin n), i ≠ j →
    ¬ (edgeAt H v i ∧ edgeAt H v j ∧ edgeAt H (flip v i) j ∧ edgeAt H (flip v j) i)

def exchange (i j : Fin n) (v : Cube n) : Cube n :=
  fun k => if k = i then v j else if k = j then v i else v k

def DiagonalAgreement (H : SimpleGraph (Cube n)) (i j : Fin n) : Prop :=
  ∀ v : Cube n, v i = v j → (edgeAt H v i ↔ edgeAt H v j)

lemma agreement_of_exchange (H : SimpleGraph (Cube n)) {i j : Fin n} (hij : i ≠ j)
    (hs : ∀ x y, H.Adj x y ↔ H.Adj (exchange i j x) (exchange i j y)) :
    DiagonalAgreement H i j := by
  intro v h
  have hv : exchange i j v = v := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [exchange, h]
    · by_cases hl : k = j
      · subst k
        simp [exchange, hij.symm, h]
      · simp [exchange, hk, hl]
  have hn : exchange i j (flip v i) = flip v j := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [exchange, flip, hij, hij.symm, h]
    · by_cases hl : k = j
      · subst k
        simp [exchange, flip, hij, hij.symm, h]
      · simp [exchange, flip, hk, hl]
  have hs' := hs v (flip v i)
  rw [hv, hn] at hs'
  exact hs'

lemma flip_twice (v : Cube n) (i : Fin n) : flip (flip v i) i = v := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flip]
  · simp [flip, h]

lemma flips_commute (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    flip (flip v i) j = flip (flip v j) i := by
  funext k
  by_cases h : k = i
  · subst k
    simp [flip, hij, hij.symm]
  · by_cases h' : k = j
    · subst k
      simp [flip, hij, hij.symm]
    · simp [flip, h, h']

lemma reverse_edge (H : SimpleGraph (Cube n)) (v : Cube n) (i : Fin n) :
    edgeAt H (flip v i) i ↔ edgeAt H v i := by
  change H.Adj (flip v i) (flip (flip v i) i) ↔ H.Adj v (flip v i)
  rw [flip_twice]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

private lemma paired_face_bits (a b c d : Prop) (hn : ¬ (a ∧ b ∧ c ∧ d))
    (pairs : ((a ↔ b) ∧ (c ↔ d)) ∨ ((a ↔ c) ∧ (b ↔ d))) :
    bit a + bit b + bit c + bit d ≤ 2 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [bit]

theorem face_bound (H : SimpleGraph (Cube n)) (hfree : NoSquare H)
    {i j : Fin n} (hij : i ≠ j) (hs : DiagonalAgreement H i j) (v : Cube n) :
    bit (edgeAt H v i) + bit (edgeAt H v j) +
      bit (edgeAt H (flip v i) j) + bit (edgeAt H (flip v j) i) ≤ 2 := by
  apply paired_face_bits _ _ _ _ (hfree v i j hij)
  by_cases heq : v i = v j
  · left
    refine ⟨hs v heq, ?_⟩
    have hdiag : flip (flip v i) j i = flip (flip v i) j j := by
      simp [flip, hij, heq]
    have ho := hs (flip (flip v i) j) hdiag
    have h₁ : edgeAt H (flip (flip v i) j) i ↔ edgeAt H (flip v j) i := by
      rw [flips_commute v hij]
      exact reverse_edge H (flip v j) i
    have h₂ := reverse_edge H (flip v i) j
    exact h₂.symm.trans (ho.symm.trans h₁)
  · right
    have hb : (!v i) = v j := by
      cases hi : v i <;> cases hj : v j <;> simp_all
    have hc : v i = (!v j) := by
      cases hi : v i <;> cases hj : v j <;> simp_all
    have hai : flip v i i = flip v i j := by simp [flip, hij.symm, hb]
    have haj : flip v j i = flip v j j := by simp [flip, hij, hc]
    exact ⟨(reverse_edge H v i).symm.trans (hs (flip v i) hai),
      (reverse_edge H v j).symm.trans (hs (flip v j) haj).symm⟩

noncomputable def dirTotal (H : SimpleGraph (Cube n)) (i : Fin n) : ℕ :=
  ∑ v : Cube n, bit (edgeAt H v i)

private lemma sum_flip (i : Fin n) (f : Cube n → ℕ) :
    (∑ v : Cube n, f (flip v i)) = ∑ v : Cube n, f v := by
  let e : Equiv.Perm (Cube n) :=
    { toFun := fun v => flip v i
      invFun := fun v => flip v i
      left_inv := fun v => flip_twice v i
      right_inv := fun v => flip_twice v i }
  exact e.sum_comp f

theorem pair_bound (H : SimpleGraph (Cube n)) (hfree : NoSquare H)
    {i j : Fin n} (hij : i ≠ j) (hs : DiagonalAgreement H i j) :
    dirTotal H i + dirTotal H j ≤ Fintype.card (Cube n) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
    (fun v _ => face_bound H hfree hij hs v)
  simp only [Finset.sum_add_distrib] at h
  rw [sum_flip i (fun v => bit (edgeAt H v j)),
    sum_flip j (fun v => bit (edgeAt H v i))] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold dirTotal
  omega

/-- Twice the total directed incidences is at most the total number of ambient
directed edges. Each undirected cube edge contributes two incidences. -/
theorem incidence_count_le_half (H : SimpleGraph (Cube n)) (hfree : NoSquare H)
    (σ : Equiv.Perm (Fin n)) (hne : ∀ i, i ≠ σ i)
    (hs : ∀ i, DiagonalAgreement H i (σ i)) :
    2 * (∑ i : Fin n, dirTotal H i) ≤ n * 2 ^ n := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => pair_bound H hfree (hne i) (hs i))
  rw [Finset.sum_add_distrib, σ.sum_comp (dirTotal H)] at h
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard] at h
  omega

theorem exchange_invariant_half (H : SimpleGraph (Cube n)) (hfree : NoSquare H)
    (σ : Equiv.Perm (Fin n)) (hne : ∀ i, i ≠ σ i)
    (hs : ∀ i x y, H.Adj x y ↔ H.Adj (exchange i (σ i) x) (exchange i (σ i) y)) :
    2 * (∑ i : Fin n, dirTotal H i) ≤ n * 2 ^ n :=
  incidence_count_le_half H hfree σ hne
    (fun i => agreement_of_exchange H (hne i) (hs i))

theorem surplus_forces_mismatch (H : SimpleGraph (Cube n)) (hfree : NoSquare H)
    (σ : Equiv.Perm (Fin n)) (hne : ∀ i, i ≠ σ i)
    (hplus : n * 2 ^ n < 2 * (∑ i : Fin n, dirTotal H i)) :
    ∃ (i : Fin n) (v : Cube n), v i = v (σ i) ∧
      ¬ (edgeAt H v i ↔ edgeAt H v (σ i)) := by
  classical
  by_contra! h
  apply (Nat.not_le_of_lt hplus)
  apply incidence_count_le_half H hfree σ hne
  intro i v hv
  exact h i v hv

end MathFleet.W58.Transposition

#print axioms MathFleet.W58.Transposition.exchange_invariant_half
#print axioms MathFleet.W58.Transposition.surplus_forces_mismatch
