import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import FleetHelpers.CyclicThreeCount
import FleetHelpers.Density

namespace FleetHelpers.CyclicThree

private theorem rotation_has_no_fixed {q : ℕ} (hq : 2 ≤ q) (i : Fin q) : finRotate q i ≠ i := by
  cases q with
  | zero => omega
  | succ m =>
    intro h
    have eq := congrArg Fin.val h
    rw [coe_finRotate] at eq
    split at eq
    · rename_i hi
      subst i
      simp only [Fin.val_last] at eq
      omega
    · omega

/-- For every order, one coloring has at least the stated proportion of all
triples in its clique-free family. The integer form includes orders below three. -/
theorem cyclic_finite (q n : ℕ) (hq : 2 ≤ q) :
    q^3 * n.choose 3 ≤ q^3 * Hypergraph.cliqueExtremalNumber n 3 (q+1) +
      4*q*n.choose 3 := by
  let : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  let σ := finRotate q
  have pattern : q^3 ≤ (accepted σ).card + 4*q := by
    simpa only [Fintype.card_fin] using pattern_count (C := Fin q) σ
  have count : (accepted σ).card * n.choose 3 ≤ q^3 * Hypergraph.cliqueExtremalNumber n 3 (q+1) := by
    simpa only [Fintype.card_fin] using averaged σ (rotation_has_no_fixed hq) n
  calc
    _ ≤ ((accepted σ).card + 4*q)*n.choose 3 := Nat.mul_le_mul_right _ pattern
    _ = (accepted σ).card*n.choose 3 + 4*q*n.choose 3 := Nat.add_mul _ _ _
    _ ≤ _ := Nat.add_le_add_right count _

theorem cyclic_normalized {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    1 - 4 / (q : ℝ)^2 ≤ Erdos712.edgeDensity n (q+1) 3 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h : (q : ℝ)^3 * (n.choose 3 : ℝ) ≤
      (q : ℝ)^3 * (Hypergraph.cliqueExtremalNumber n 3 (q+1) : ℝ) + 4*q*(n.choose 3 : ℝ) := by
    exact_mod_cast cyclic_finite q n hq
  apply (le_div_iff₀ hc).mpr
  apply (le_of_mul_le_mul_left _ (show (0 : ℝ) < (q : ℝ)^3 by positivity))
  calc
    (q : ℝ)^3 * ((1 - 4/(q : ℝ)^2)*(n.choose 3 : ℝ)) =
        (q : ℝ)^3*(n.choose 3 : ℝ) - 4*q*(n.choose 3 : ℝ) := by
          field_simp
    _ ≤ _ := by linarith

/-- The density of clique-free triples for forbidden order `q+1` is at least
`1 - 4/q²`. At four forbidden vertices this is Turán's five-ninths bound. -/
theorem cyclic_density {q : ℕ} {d : ℝ} (hq : 2 ≤ q) (hd : Erdos712.HasDensity (q+1) 3 d) :
    1 - 4 / (q : ℝ)^2 ≤ d := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd
  exact Filter.eventually_atTop.mpr ⟨3, fun n hn => cyclic_normalized hq hn⟩

theorem density_lower_for_k {k : ℕ} {d : ℝ} (hk : 4 ≤ k) (hd : Erdos712.HasDensity k 3 d) :
    1 - 4 / ((k-1 : ℕ) : ℝ)^2 ≤ d := by
  cases k with
  | zero => omega
  | succ q => exact cyclic_density (by omega) hd

end FleetHelpers.CyclicThree
