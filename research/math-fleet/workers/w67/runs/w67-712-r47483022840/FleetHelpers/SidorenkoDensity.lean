import FleetHelpers.ColourAveraging
import FleetHelpers.ColourRestriction
import FleetHelpers.BlowupCount
import FleetHelpers.DensityError

/-! Sidorenko's lower bound for complete uniform hypergraphs via cyclic colour patterns.
The construction and the cycle-count argument are described in P. Keevash, Hypergraph
Turán problems, Surveys in Combinatorics 2011, section 9. -/

namespace FleetHelpers.SidorenkoDensity

open Finset Filter FleetHelpers.Erdos712 FleetHelpers.SidorenkoCover

theorem finite {m q : ℕ} (hm : 0 < m) (hq : m ≤ q) (n : ℕ) :
    q^(m+1)*n.choose (m+1) ≤ q^(m+1)*Hypergraph.cliqueExtremalNumber n (m+1) (q+1) +
      (q*m^m)*n.choose (m+1) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  letI : NeZero q := ⟨by omega⟩
  let T := (univ : Finset (Fin n)).powersetCard (m+1)
  have rows (χ : Fin n → Fin q) : (T.filter fun e => ¬ Missing (m+1) χ e).card ≤
      Hypergraph.cliqueExtremalNumber n (m+1) (q+1) := by
    have hu : (edges (m+1) χ).IsUniform (m+1) := fun e he =>
      (mem_powersetCard.mp (mem_filter.mp he).1).2
    have hf : ¬ (edges (m+1) χ).ContainsCompleteHypergraph (m+1) (q+1) := by
      simpa only [show m-1+2=m+1 by omega] using edges_free (m-1) (by omega : m-1+1 ≤ q) χ
    exact FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) (edges (m+1) χ) hu hf
  have bounds (e : Finset (Fin n)) (he : e ∈ T) :=
    FleetHelpers.ColourRestriction.bad_colourings_fraction hq e (mem_powersetCard.mp he).2
  have result := FleetHelpers.ColourAveraging.packing_bound T (fun (χ : Fin n → Fin q) e => Missing (m+1) χ e)
    (q^(m+1)) (q*m^m) _ rows bounds
  simpa only [T,card_powersetCard,card_univ,Fintype.card_fin] using result

theorem normalized {m q n : ℕ} (hm : 0 < m) (hq : m ≤ q) (hn : m+1 ≤ n) :
    1 - ((m : ℝ)/(q : ℝ))^m ≤ edgeDensity n (q+1) (m+1) := by
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have bp : 0 < (q : ℝ)^(m+1) := pow_pos qp _
  have den : 0 < (n.choose (m+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have cmp : (q : ℝ)^(m+1)*(n.choose (m+1) : ℝ) ≤
      (q : ℝ)^(m+1)*(Hypergraph.cliqueExtremalNumber n (m+1) (q+1) : ℝ) +
        ((q : ℝ)*(m : ℝ)^m)*(n.choose (m+1) : ℝ) := by exact_mod_cast finite hm hq n
  have coeff : (q : ℝ)^(m+1) * (1-((m : ℝ)/(q : ℝ))^m) = (q : ℝ)^(m+1)-(q : ℝ)*(m : ℝ)^m := by
    rw [div_pow,pow_succ]
    field_simp [qp.ne'] <;> ring
  unfold edgeDensity
  apply (le_div_iff₀ den).mpr
  by_contra! bad
  have scaled := mul_lt_mul_of_pos_left bad bp
  rw [← mul_assoc, coeff, sub_mul] at scaled
  linarith

theorem limit_bound {m q : ℕ} {d : ℝ} (hm : 0 < m) (hq : m ≤ q)
    (hd : HasDensity (q+1) (m+1) d) :
    1 - ((m : ℝ)/(q : ℝ))^m ≤ d := by
  apply ge_of_tendsto hd
  exact eventually_atTop.mpr ⟨m+1,fun _ hn => normalized hm hq hn⟩

theorem sidorenko_density {k r : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hd : HasDensity k r d) :
    1 - (((r-1 : ℕ) : ℝ)/((k-1 : ℕ) : ℝ))^(r-1) ≤ d := by
  apply limit_bound (by omega) (by omega)
  simpa only [show k-1+1=k by omega, show r-1+1=r by omega] using hd

end FleetHelpers.SidorenkoDensity
