import RamseyWeightedExponent

/-! One frequent cell label forces a doubled clique even when the coloring is
arbitrary between distinct labels. The alphabet may be infinite. -/

namespace Erdos77WeightedCells

open Finset Erdos77Rules Erdos77CellRules

theorem heavy_atom_forces_local_rule {Label : Type*} [DecidableEq Label] {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (a : Label) (table : Bool → Bool → Bool)
    (K : Color (Fin N × Fin N))
    (agree : ∀ x y, lab x = a → lab y = a → x ≠ y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (dense : N*N ≤ 2^(k/191) * ∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e ∧ (∀ z, lab (e z) = a) := by
  let q : ℕ := 2^(k/191)
  let l := (k+40)/41
  have huge : 1099511627776 ≤ k := big
  let f : Label → Label → Bool → Bool → Bool := fun _ _ => table
  obtain ⟨c,e,hit,inside⟩ := doubled_clique_in_label N k q l (by omega) (Nat.pow_pos (by decide))
    (by dsimp [l]; omega) ((weighted_exponential_certificate big (le_refl q)).trans size)
    G H gr gb hr hb lab f a dense
  refine ⟨c,e,?_,inside⟩
  intro i j ne
  rw [agree _ _ (inside i) (inside j) (fun eq => ne (e.injective eq))]
  exact hit i j ne

theorem local_rule_requires_sparse_atom {Label : Type*} [DecidableEq Label] {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (a : Label) (table : Bool → Bool → Bool)
    (K : Color (Fin N × Fin N))
    (agree : ∀ x y, lab x = a → lab y = a → x ≠ y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e) :
    2^(k/191) * (∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card) < N*N := by
  by_contra! dense
  obtain ⟨c,e,hit,_⟩ := heavy_atom_forces_local_rule big size G H gr gb hr hb lab a table K agree dense
  exact avoid c ⟨e,hit⟩

theorem exponentially_many_used_labels {Label : Type*} [DecidableEq Label] {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (table : Label → Bool → Bool → Bool)
    (K : Color (Fin N × Fin N))
    (agree : ∀ a x y, lab x = a → lab y = a → x ≠ y →
      K x y = gridRule (colorOf G) (colorOf H) (table a) x y)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e) :
    2^(k/191) < (univ.image lab).card := by
  classical
  let T := univ.image lab
  let freq (a : Label) := ∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card
  let Q : ℕ := 2^(k/191)
  have sparse (a : Label) : Q*freq a < N*N :=
    local_rule_requires_sparse_atom big size G H gr gb hr hb lab a (table a) K (agree a) avoid
  have column (w : Fin N) : (∑ a ∈ T, (univ.filter (fun v : Fin N => lab (v,w)=a)).card) = N := by
    have partition := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := T)
      (f := fun v => lab (v,w)) (fun v _ => mem_image_of_mem lab (mem_univ (v,w)))
    simpa only [card_univ, Fintype.card_fin] using partition.symm
  have total : ∑ a ∈ T, freq a = N*N := by
    calc
      _ = ∑ w : Fin N, ∑ a ∈ T, (univ.filter (fun v : Fin N => lab (v,w)=a)).card := sum_comm
      _ = ∑ _w : Fin N, N := sum_congr rfl (fun w _ => column w)
      _ = N*N := by simp
  have positive : 0 < N := (Nat.pow_pos (by decide : 0<2)).trans_le size
  let i : Fin N := ⟨0,positive⟩
  have inside : lab (i,i) ∈ T := mem_image_of_mem lab (mem_univ (i,i))
  have smaller : (∑ a ∈ T, Q*freq a) < ∑ _a ∈ T, N*N :=
    sum_lt_sum (fun a _ => (sparse a).le) ⟨lab (i,i),inside,sparse _⟩
  rw [← mul_sum, total] at smaller
  have right : (∑ _a ∈ T, N*N) = T.card*(N*N) := by simp
  rw [right] at smaller
  change Q < T.card
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right (N*N) bad)) smaller

theorem heavy_atom_forces_local_rule_from_26 {Label : Type*} [DecidableEq Label] {N k : ℕ}
    (big : 2^26 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (a : Label) (table : Bool → Bool → Bool)
    (K : Color (Fin N × Fin N))
    (agree : ∀ x y, lab x = a → lab y = a → x ≠ y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (dense : N*N ≤ 2^(k/191) * ∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e ∧ (∀ z, lab (e z) = a) := by
  let q : ℕ := 2^(k/191)
  let l := (k+40)/41
  have huge : 67108864 ≤ k := big
  let f : Label → Label → Bool → Bool → Bool := fun _ _ => table
  obtain ⟨c,e,hit,inside⟩ := doubled_clique_in_label N k q l (by omega) (Nat.pow_pos (by decide))
    (by dsimp [l]; omega) ((weighted_exponential_certificate_26 big (le_refl q)).trans size)
    G H gr gb hr hb lab f a dense
  refine ⟨c,e,?_,inside⟩
  intro i j ne
  rw [agree _ _ (inside i) (inside j) (fun eq => ne (e.injective eq))]
  exact hit i j ne

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.heavy_atom_forces_local_rule
#print axioms Erdos77WeightedCells.heavy_atom_forces_local_rule_from_26
#print axioms Erdos77WeightedCells.local_rule_requires_sparse_atom
#print axioms Erdos77WeightedCells.exponentially_many_used_labels
