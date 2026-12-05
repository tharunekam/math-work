import FleetHelpers.BlowupDensity
import FleetHelpers.MissingDensity

/-! Selecting one vertex from each missing edge leaves a clique. This gives a family of
upper bounds for the limiting density, one for every finite order. -/

namespace FleetHelpers.Alteration

open Finset FleetHelpers.Erdos712

/-- Every family of nonempty sets has a transversal of at most one vertex per set. -/
theorem transversal {α : Type*} [DecidableEq α] (M : Finset (Finset α))
    (hne : ∀ e ∈ M, e.Nonempty) :
    ∃ X : Finset α, X.card ≤ M.card ∧ ∀ e ∈ M, ∃ x ∈ X, x ∈ e := by
  classical
  let f := fun e : M => (hne e e.property).choose
  refine ⟨M.attach.image f, ?_, ?_⟩
  · simpa only [card_attach] using (card_image_le (s := M.attach) (f := f))
  · intro e he
    let a : M := ⟨e,he⟩
    exact ⟨f a,mem_image.mpr ⟨a,mem_attach _ _,rfl⟩,(hne e he).choose_spec⟩

theorem edges_add_defect_le {n r k : ℕ} (hpos : 0 < r) (hrk : r ≤ k) (hkn : k ≤ n) :
    Hypergraph.cliqueExtremalNumber n r k + (n+1-k) ≤ n.choose r := by
  classical
  obtain ⟨H,hu,hf,size⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n hrk
  let E := (univ : Finset (Fin n)).powersetCard r
  let M := E \ H
  have sub : H ⊆ E := fun e he => mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have ne (e : Finset (Fin n)) (he : e ∈ M) : e.Nonempty := by
    apply card_pos.mp
    rwa [(mem_powersetCard.mp (mem_sdiff.mp he).1).2]
  obtain ⟨X,hsize,hits⟩ := transversal M ne
  have small : Xᶜ.card < k := by
    by_contra! big
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr big
    obtain ⟨inside,sk⟩ := mem_powersetCard.mp hS
    apply hf
    refine ⟨S,sk,?_⟩
    intro e he
    obtain ⟨es,ec⟩ := mem_powersetCard.mp he
    by_contra hm
    have miss : e ∈ M := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,hm⟩
    obtain ⟨x,hx,xe⟩ := hits e miss
    exact (mem_compl.mp (inside (es xe))) hx
  rw [card_compl,Fintype.card_fin] at small
  have part : M.card + H.card = n.choose r := by
    simpa only [M, E, card_powersetCard, card_univ, Fintype.card_fin] using
      card_sdiff_add_card_eq_card sub
  omega

/-- Every test order m≥k bounds the deficit in the registered limiting density. -/
theorem density_upper {m r k : ℕ} {d : ℝ} (hpos : 0 < r) (hrk : r ≤ k)
    (hkm : k ≤ m) (hd : HasDensity k r d) :
    d ≤ 1 - ((m+1-k : ℕ) : ℝ) / m.choose r := by
  have count : (Hypergraph.cliqueExtremalNumber m r k : ℝ) + ((m+1-k : ℕ) : ℝ) ≤ m.choose r := by
    exact_mod_cast edges_add_defect_le hpos hrk hkm
  have denom : 0 < (m.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hrk.trans hkm))
  apply (density_le_finite (hrk.trans hkm) hd).trans
  change _ / _ ≤ 1 - _
  rw [le_sub_iff_add_le, ← add_div, div_le_one denom]
  exact count

/-- Taking m=2k makes the numerator grow linearly in k. -/
theorem density_upper_double {r k : ℕ} {d : ℝ} (hpos : 0 < r) (hrk : r ≤ k)
    (hd : HasDensity k r d) : d ≤ 1 - ((k+1 : ℕ) : ℝ) / (2*k).choose r := by
  simpa only [show 2*k+1-k = k+1 by omega] using
    density_upper hpos hrk (show k ≤ 2*k by omega) hd

end FleetHelpers.Alteration
