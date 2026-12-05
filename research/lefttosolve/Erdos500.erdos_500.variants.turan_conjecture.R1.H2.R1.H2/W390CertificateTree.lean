import W390FlipClauses

/-! A proof tree contains only face decisions and finite lower-bound witnesses.
Its kernel computation is independent of the procedure that selected the clauses. -/
namespace W390CertificateTree

open W390FlipClauses

inductive Cert (α κ : Type*) where
  | empty (clause : κ)
  | pack (witnesses : List (κ × α))
  | split (face : α) (yes no : Cert α κ)

variable {α κ : Type*} [DecidableEq α]

private instance (G P q : Finset α) : Decidable (legal G P q) := by
  unfold legal
  infer_instance

private abbrev lower {rows : List (κ × α)} (w : α → ℕ) (i : Fin rows.length) :=
  w (rows.get i).2

private abbrev faceSet {rows : List (κ × α)} (qs : κ → Finset α) (i : Fin rows.length) :=
  qs (rows.get i).1

private def packCheck (w : α → ℕ) (limit : ℕ) (G P Z : Finset α) (qs : κ → Finset α)
    (rows : List (κ × α)) : Bool :=
  let O := fun i : Fin rows.length => options w limit P Z (faceSet (rows := rows) qs i)
  decide ((∀ i : Fin rows.length, ¬ legal G P (faceSet (rows := rows) qs i)) ∧
    (∀ i : Fin rows.length, ∀ t : O i, lower (rows := rows) w i ≤ w t.val) ∧
    (∀ i j : Fin rows.length, i ≠ j → Disjoint (O i) (O j)) ∧
    limit ≤ weight w P + ∑ i : Fin rows.length, lower (rows := rows) w i)

def check (w : α → ℕ) (limit : ℕ) (G : Finset α) (qs : κ → Finset α) :
    Cert α κ → Finset α → Finset α → Bool
  | .empty q, P, Z => decide (¬ legal G P (qs q) ∧ options w limit P Z (qs q) = ∅)
  | .pack rows, P, Z => packCheck w limit G P Z qs rows
  | .split t yes no, P, Z =>
    check w limit G qs yes (insert t P) Z && check w limit G qs no P (insert t Z)

/-- Every accepted certificate gives the actual lower bound for each clean completion. -/
theorem sound (w : α → ℕ) (limit : ℕ) (G : Finset α) (Q : Finset (Finset α))
    (qs : κ → Finset α) (member : ∀ q, qs q ∈ Q) (c : Cert α κ) (P Z : Finset α)
    (ok : check w limit G qs c P Z = true) : Certified w limit G Q P Z := by
  induction c generalizing P Z with
  | empty q =>
    change decide (¬ legal G P (qs q) ∧ options w limit P Z (qs q) = ∅) = true at ok
    obtain ⟨bad, none⟩ := of_decide_eq_true ok
    intro X extendsFlips locked clean
    by_contra! cheap
    obtain ⟨t, ht, _⟩ := illegal_forces_hit w limit G P Z X (qs q) extendsFlips locked cheap bad
      (clean _ (member q))
    rw [none] at ht
    exact Finset.notMem_empty t ht
  | pack rows =>
    change packCheck w limit G P Z qs rows = true at ok
    unfold packCheck at ok
    obtain ⟨bad, floor, apart, enough⟩ := of_decide_eq_true ok
    apply budget_certificate w limit G Q P Z (fun i : Fin rows.length => faceSet (rows := rows) qs i)
      (fun i => member (rows.get i).1) bad apart (lower (rows := rows) w) _ enough
    exact fun i t ht => floor i ⟨t, ht⟩
  | split t yes no ihYes ihNo =>
    change (check w limit G qs yes (insert t P) Z && check w limit G qs no P (insert t Z)) = true at ok
    obtain ⟨okYes, okNo⟩ := Bool.and_eq_true_iff.mp ok
    intro X extendsFlips locked clean
    by_cases ht : t ∈ X
    · exact ihYes _ _ okYes X (Finset.insert_subset ht extendsFlips) locked clean
    · have locked' : Disjoint (insert t Z) X := by
        apply Finset.disjoint_left.mpr
        intro u hu hx
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ht hx
        · exact Finset.disjoint_left.mp locked hu hx
      exact ihNo _ _ okNo X extendsFlips locked' clean

end W390CertificateTree
