import FleetHelpers.SteinerTriples
import Mathlib.Data.Fintype.EquivFin

/-! Affine lines over the three-element field give exact finite Turán numbers at all orders 3^s. -/

namespace FleetHelpers.AffineThree

open Finset FleetHelpers.CoveringDuality FleetHelpers.SteinerTriples

def third (x y : Fin 3) : Fin 3 := Fin.ofNat 3 (6-x.val-y.val)

private theorem identities :
    (∀ x : Fin 3, third x x = x) ∧ (∀ x y : Fin 3, third x y = third y x) ∧
    (∀ x y : Fin 3, third x (third x y) = y) := by decide +kernel

theorem exact_from_triples {n : ℕ} (hn : 3 ≤ n) (D : Family n) (du : D.IsUniform 3)
    (unique : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 2,
      (D.filter fun B => T ⊆ B).card = 1) :
    Hypergraph.cliqueExtremalNumber n (n-3) (n-2) = n.choose (n-3) - n.choose 2 / 3 := by
  have h2 : n-(n-2) = 2 := by omega
  have h3 : n-(n-3) = 3 := by omega
  have counts := FleetHelpers.SteinerDuality.incidence n 3 2 D du
  have total : n.choose 2 = D.card * 3 := by
    rw [sum_congr rfl unique] at counts
    simpa only [sum_const, smul_eq_mul, mul_one, card_powersetCard, card_univ, Fintype.card_fin,
      show Nat.choose 3 2 = 3 by decide] using counts
  have cap := FleetHelpers.SteinerDuality.extremal_of_unique_cover
    (show n-3 ≤ n-2 by omega) (Nat.sub_le n 2) D (h3.symm ▸ du) (h2.symm ▸ unique)
  have size : D.card = n.choose 2 / 3 := by omega
  simpa only [size] using cap

/-- Complementing the blocks of the affine Steiner triple system solves this infinite family
of finite extremal instances. The uniformity and forbidden clique order both vary with n. -/
theorem extremal_affine_three (s : ℕ) :
    let n := 3^(s+1)
    Hypergraph.cliqueExtremalNumber n (n-3) (n-2) = n.choose (n-3) - n.choose 2 / 3 := by
  let n := 3^(s+1)
  let V := Fin (s+1) → Fin 3
  have order : Fintype.card V = n := by simp [V,n]
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq order).symm
  let op := fun x y : Fin n => e.symm (fun i => third (e x i) (e y i))
  have idem (x : Fin n) : op x x = x := by
    apply e.injective
    funext i
    simp [op, identities.1]
  have sym (x y : Fin n) : op x y = op y x := by
    apply e.injective
    funext i
    simpa only [op,Equiv.apply_symm_apply] using identities.2.1 (e x i) (e y i)
  have cancel (x y : Fin n) : op x (op x y) = y := by
    apply e.injective
    funext i
    simp [op, identities.2.2]
  have hn : 3 ≤ n := by
    have pos : 0 < 3^s := Nat.pow_pos (by decide)
    dsimp [n]
    rw [pow_succ]
    omega
  exact exact_from_triples hn (lines op) (lines_uniform op idem sym cancel) (unique_line op sym cancel)

end FleetHelpers.AffineThree
