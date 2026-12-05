import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers

/-- Once there are at least `k` vertices, a clique-free family must omit an
`r`-edge from the complete family, whenever an admissible family exists. -/
theorem cliqueExtremalNumber_le_choose_sub_one {n r k : ℕ} (hk : k ≤ n) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r - 1 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter] at hH
  obtain ⟨hH, hfree⟩ := hH
  have hk' : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk'
  have hproper : H ⊂ (Finset.univ : Finset (Fin n)).powersetCard r := by
    refine ⟨Finset.mem_powerset.mp hH, ?_⟩
    intro hback
    exact hfree ⟨S, hcard, (Finset.powersetCard_mono hS).trans hback⟩
  have hlt : H.card < n.choose r := by
    simpa using Finset.card_lt_card hproper
  omega

/-- On exactly `k` vertices, deleting one edge is sufficient: the only
candidate vertex set for a `k`-clique is the entire ground set. -/
theorem cliqueExtremalNumber_on_clique_size (k r : ℕ) :
    Hypergraph.cliqueExtremalNumber k r k = k.choose r - 1 := by
  classical
  refine le_antisymm (cliqueExtremalNumber_le_choose_sub_one (le_refl k)) ?_
  by_cases hr : r ≤ k
  · let E := (Finset.univ : Finset (Fin k)).powersetCard r
    obtain ⟨e, he⟩ : E.Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hr)
    have hfree : ¬ (E.erase e).ContainsCompleteHypergraph r k := by
      rintro ⟨S, hcard, hcover⟩
      have hfull : S = Finset.univ := S.eq_univ_of_card (by simpa using hcard)
      rw [hfull] at hcover
      exact Finset.notMem_erase e E (hcover he)
    calc
      k.choose r - 1 = (E.erase e).card := by
        rw [Finset.card_erase_of_mem he]
        simp [E]
      _ ≤ Hypergraph.cliqueExtremalNumber k r k := by
        unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
        apply Finset.le_sup
        simp only [Finset.mem_filter]
        exact ⟨Finset.mem_powerset.mpr (Finset.erase_subset e E), hfree⟩
  · simp [Nat.choose_eq_zero_of_lt (show k < r by omega)]

/-- With fewer than `k` vertices, the complete family is admissible. -/
theorem cliqueExtremalNumber_of_lt {n r k : ℕ} (hn : n < k) :
    Hypergraph.cliqueExtremalNumber n r k = n.choose r := by
  classical
  let E := (Finset.univ : Finset (Fin n)).powersetCard r
  have hfree : ¬ E.ContainsCompleteHypergraph r k := by
    rintro ⟨S, hcard, _⟩
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    omega
  apply le_antisymm
  · unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    simp only [Finset.mem_filter] at hH
    have hsub := Finset.mem_powerset.mp hH.1
    simpa using Finset.card_le_card hsub
  · calc
      n.choose r = E.card := by simp [E]
      _ ≤ Hypergraph.cliqueExtremalNumber n r k := by
        unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
        apply Finset.le_sup
        simp only [Finset.mem_filter]
        exact ⟨Finset.mem_powerset_self E, hfree⟩

/-- A single edge already forms a complete hypergraph of its own uniformity. -/
theorem cliqueExtremalNumber_uniformity_eq_clique_size (n k : ℕ) :
    Hypergraph.cliqueExtremalNumber n k k = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter] at hH
  obtain ⟨hH, hfree⟩ := hH
  have hEmpty : H = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have hcard := (Finset.mem_powersetCard.mp ((Finset.mem_powerset.mp hH) he)).2
    apply hfree
    refine ⟨e, hcard, ?_⟩
    rw [← hcard, Finset.powersetCard_self]
    exact Finset.singleton_subset_iff.mpr he
  simp [hEmpty]

/-- If every edge has distinct colors from a palette of size `r`, then a
clique with more than `r` vertices cannot occur when `2 ≤ r`. -/
theorem not_containsCompleteHypergraph_of_color_injective
    {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r k : ℕ}
    (c : V → Fin r) (hH : ∀ e ∈ H, Set.InjOn c (e : Set V))
    (hr : 2 ≤ r) (hk : r < k) : ¬ H.ContainsCompleteHypergraph r k := by
  classical
  rintro ⟨S, hcard, hcomplete⟩
  have hinj : Set.InjOn c (S : Set V) := by
    intro x hx y hy hxy
    have hpair : ({x, y} : Finset V) ⊆ S := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    obtain ⟨U, hpairU, hUS, hcU⟩ := Finset.exists_subsuperset_card_eq
      hpair (Finset.card_le_two.trans hr) (show r ≤ S.card by omega)
    have hU : U ∈ H := hcomplete (Finset.mem_powersetCard.mpr ⟨hUS, hcU⟩)
    exact hH U hU (hpairU (by simp)) (hpairU (by simp)) hxy
  have hle : S.card ≤ r := calc
    S.card = (S.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ r := by simpa using (S.image c).card_le_univ
  omega

/-- On `r * m` vertices, divide the ground set into `r` classes of size
`m` and take every transversal. There are `m ^ r` such edges. -/
theorem pow_le_cliqueExtremalNumber_mul {r k : ℕ} (m : ℕ)
    (hr : 2 ≤ r) (hk : r < k) :
    m ^ r ≤ Hypergraph.cliqueExtremalNumber (r * m) r k := by
  classical
  let v : Fin r × Fin m ≃ Fin (r * m) := finProdFinEquiv
  let color (x : Fin (r * m)) : Fin r := (v.symm x).1
  let vertex (f : Fin r → Fin m) : Fin r ↪ Fin (r * m) :=
    ⟨fun i ↦ v (i, f i), fun i j hij ↦ congrArg Prod.fst (v.injective hij)⟩
  let edge (f : Fin r → Fin m) := Finset.univ.map (vertex f)
  have edge_injective : Function.Injective edge := by
    intro f g hfg
    funext i
    have hmem : vertex f i ∈ edge f :=
      Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hfg] at hmem
    obtain ⟨j, _, hji⟩ := Finset.mem_map.mp hmem
    have hpair : (j, g j) = (i, f i) := v.injective hji
    have hidx : j = i := congrArg Prod.fst hpair
    subst j
    exact (congrArg Prod.snd hpair).symm
  have edge_color (f : Fin r → Fin m) :
      Set.InjOn color (edge f : Set (Fin (r * m))) := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    change (v.symm (v (i, f i))).1 = (v.symm (v (j, f j))).1 at hxy
    simp only [Equiv.symm_apply_apply] at hxy
    subst j
    rfl
  let collection : (Fin r → Fin m) ↪ Finset (Fin (r * m)) := ⟨edge, edge_injective⟩
  let H := Finset.univ.map collection
  have hsub : H ⊆ (Finset.univ : Finset (Fin (r * m))).powersetCard r := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    change (edge f).card = r
    simp [edge]
  have hfree : ¬ H.ContainsCompleteHypergraph r k := by
    refine not_containsCompleteHypergraph_of_color_injective color ?_ hr hk
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
    exact edge_color f
  calc
    m ^ r = H.card := by simp [H]
    _ ≤ Hypergraph.cliqueExtremalNumber (r * m) r k := by
      unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
      apply Finset.le_sup
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr hsub, hfree⟩

end FleetHelpers
