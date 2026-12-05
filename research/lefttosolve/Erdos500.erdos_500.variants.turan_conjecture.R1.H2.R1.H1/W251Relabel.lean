import W251Encode
import W251Order

/-! # Equivariance of the six-vertex mask under a permutation of sample slots -/

namespace W251Relabel

open W251Six W251Encode W251Order

private theorem testBit_digit (m i : ℕ) : (if m.testBit i then 1 else 0) = bit m i := by
  rw [bit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  cases m.testBit i <;> rfl

theorem relabel_eq_pack (m : ℕ) (p : List ℕ) :
    relabel m p = pack (p.map (bit m)) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change (if m.testBit i then 1 else 0) + 2 * relabel m p =
      bit m i + 2 * pack (p.map (bit m))
    rw [testBit_digit, ih]

private theorem indices_in_range :
    triples.all (fun (a, b, c) => decide
      ((toVertex a).val = a ∧ (toVertex b).val = b ∧ (toVertex c).val = c ∧
        (toVertex a) ≠ (toVertex b) ∧ (toVertex a) ≠ (toVertex c) ∧ (toVertex b) ≠ (toVertex c))) = true := by
  decide +kernel

private theorem digit_permute {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (if ({a, b, c} : Finset (Fin 6)) ∈ pattern H (s ∘ σ) then 1 else 0) =
      edge (encode (pattern H s)) (σ a).val (σ b).val (σ c).val := by
  have hab' := σ.injective.ne hab
  have hac' := σ.injective.ne hac
  have hbc' := σ.injective.ne hbc
  rw [edge_encode _ _ _ _ hab' hac' hbc']
  have h₁ : ({a, b, c} : Finset (Fin 6)).card = 3 := by simp [hab, hac, hbc]
  have h₂ : ({σ a, σ b, σ c} : Finset (Fin 6)).card = 3 := by simp [hab', hac', hbc']
  simp only [pattern, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, h₁, h₂, Finset.image_insert, Finset.image_singleton, Function.comp_apply]

private theorem orderList_get_fin (σ : Equiv.Perm (Fin 6)) (x : Fin 6) :
    (orderList σ)[x.val]! = (σ x).val := by
  simpa using orderList_get σ x.val x.isLt

/-- Pulling a host tuple back along a vertex permutation pulls its mask back
along the corresponding permutation of its twenty edge coordinates. -/
theorem encode_relabel {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) :
    encode (pattern H (s ∘ σ)) = relabel (encode (pattern H s)) (inducedBits (orderList σ)) := by
  rw [relabel_eq_pack]
  change pack (triples.map (edgeDigit (pattern H (s ∘ σ)))) = pack _
  apply congrArg pack
  unfold inducedBits
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨a, b, c⟩ ht
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ :=
    of_decide_eq_true (List.all_eq_true.mp indices_in_range (a, b, c) ht)
  have va : (orderList σ)[a]! = (σ (toVertex a)).val := by
    simpa only [ha] using orderList_get_fin σ (toVertex a)
  have vb : (orderList σ)[b]! = (σ (toVertex b)).val := by
    simpa only [hb] using orderList_get_fin σ (toVertex b)
  have vc : (orderList σ)[c]! = (σ (toVertex c)).val := by
    simpa only [hc] using orderList_get_fin σ (toVertex c)
  change (if ({(toVertex a), (toVertex b), (toVertex c)} : Finset (Fin 6)) ∈
    pattern H (s ∘ σ) then 1 else 0) =
    edge (encode (pattern H s)) (orderList σ)[a]! (orderList σ)[b]! (orderList σ)[c]!
  rw [va, vb, vc]
  exact digit_permute H s σ _ _ _ hab hac hbc

end W251Relabel
