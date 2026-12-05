import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers

/-- On one more vertex than the forbidden clique size, the complements of
the omitted edges must cover the ground set. Each has size `k + 1 - r`. -/
theorem cliqueExtremalNumber_one_more_le {k r : ℕ} (hr : r ≤ k) :
    Hypergraph.cliqueExtremalNumber (k + 1) r k ≤
      (k + 1).choose r - (k / (k + 1 - r) + 1) := by
  classical
  let U : Finset (Fin (k + 1)) := Finset.univ
  let E := U.powersetCard r
  let d := k + 1 - r
  have hd : 0 < d := by dsimp [d]; omega
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  obtain ⟨hH, hfree⟩ := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hH
  have hsub : H ⊆ E := Finset.mem_powerset.mp hH
  let M := E \ H
  have hmiss (v : Fin (k + 1)) : ∃ e ∈ M, v ∉ e := by
    by_contra! hall
    apply hfree
    refine ⟨U.erase v, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (by simp [U] : v ∈ U)]
      simp [U]
    · intro e he
      by_contra hnot
      have heE : e ∈ E := Finset.powersetCard_mono (Finset.erase_subset v U) he
      have heM : e ∈ M := Finset.mem_sdiff.mpr ⟨heE, hnot⟩
      exact (Finset.notMem_erase v U) ((Finset.mem_powersetCard.mp he).1 (hall e heM))
  have hcov : U ⊆ M.biUnion (fun e ↦ U \ e) := by
    intro v hv
    obtain ⟨e, he, hve⟩ := hmiss v
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_sdiff.mpr ⟨hv, hve⟩⟩
  have hsize (e : Finset (Fin (k + 1))) (he : e ∈ M) : (U \ e).card = d := by
    have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
    obtain ⟨heU, her⟩ := Finset.mem_powersetCard.mp heE
    rw [Finset.card_sdiff_of_subset heU, her]
    simp [U, d]
  have hcount : k + 1 ≤ M.card * d := calc
    k + 1 = U.card := by simp [U]
    _ ≤ (M.biUnion (fun e ↦ U \ e)).card := Finset.card_le_card hcov
    _ ≤ ∑ e ∈ M, (U \ e).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ M, d := Finset.sum_congr rfl hsize
    _ = M.card * d := by simp
  have hq : k / d < M.card := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  have hsizeM : M.card = (k + 1).choose r - H.card := by
    change (E \ H).card = _
    rw [Finset.card_sdiff_of_subset hsub]
    simp [E, U]
  have hsizeH : H.card ≤ (k + 1).choose r := by
    simpa [E, U] using Finset.card_le_card hsub
  change H.card ≤ (k + 1).choose r - (k / d + 1)
  omega

/-- Cover `k+1` points by `k/d+1` sets of size `d`. Group by quotient
on division by `d`, then enlarge the final short block if necessary. -/
private theorem exists_fin_cover (k d : ℕ) (hd : 0 < d) (hdn : d ≤ k + 1) :
    ∃ D : Fin (k / d + 1) → Finset (Fin (k + 1)),
      (∀ i, (D i).card = d) ∧ (∀ v, ∃ i, v ∈ D i) := by
  classical
  let U : Finset (Fin (k + 1)) := Finset.univ
  let B (i : Fin (k / d + 1)) := U.filter (fun x ↦ x.val / d = i.val)
  let res (x : Fin (k + 1)) : Fin d := ⟨x.val % d, Nat.mod_lt _ hd⟩
  have hsmall (i : Fin (k / d + 1)) : (B i).card ≤ d := by
    have hinj : Set.InjOn res (B i : Set (Fin (k + 1))) := by
      intro x hx y hy hxy
      have hxq : x.val / d = i.val := (Finset.mem_filter.mp hx).2
      have hyq : y.val / d = i.val := (Finset.mem_filter.mp hy).2
      have hmod : x.val % d = y.val % d := congrArg Fin.val hxy
      have hxsum := Nat.div_add_mod x.val d
      have hysum := Nat.div_add_mod y.val d
      rw [hxq] at hxsum
      rw [hyq] at hysum
      apply Fin.ext
      omega
    calc
      (B i).card = ((B i).image res).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ d := by simpa using ((B i).image res).card_le_univ
  have hbig (i : Fin (k / d + 1)) :
      ∃ D : Finset (Fin (k + 1)), B i ⊆ D ∧ D.card = d := by
    have hBU : B i ⊆ U := fun _ hx ↦ (Finset.mem_filter.mp hx).1
    obtain ⟨D, hBD, _, hc⟩ := Finset.exists_subsuperset_card_eq hBU (hsmall i)
      (show d ≤ U.card by simpa [U] using hdn)
    exact ⟨D, hBD, hc⟩
  choose D hBD hcard using hbig
  refine ⟨D, hcard, ?_⟩
  intro v
  have hvk : v.val ≤ k := Nat.le_of_lt_succ v.isLt
  let i : Fin (k / d + 1) := ⟨v.val / d, Nat.lt_succ_of_le (Nat.div_le_div_right hvk)⟩
  exact ⟨i, hBD i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩

/-- The exact extremal number on one more vertex than the forbidden clique
size. The subtracted integer is the ceiling of `(k+1)/(k+1-r)`. -/
theorem cliqueExtremalNumber_one_more {k r : ℕ} (hr : r ≤ k) :
    Hypergraph.cliqueExtremalNumber (k + 1) r k =
      (k + 1).choose r - (k / (k + 1 - r) + 1) := by
  classical
  refine le_antisymm (cliqueExtremalNumber_one_more_le hr) ?_
  let U : Finset (Fin (k + 1)) := Finset.univ
  let E := U.powersetCard r
  let d := k + 1 - r
  let q := k / d + 1
  obtain ⟨D, hD, hcov⟩ := exists_fin_cover k d (by dsimp [d]; omega) (Nat.sub_le _ _)
  let edge (i : Fin q) := U \ D i
  have hE (i : Fin q) : edge i ∈ E := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · exact fun _ hx ↦ (Finset.mem_sdiff.mp hx).1
    · change (U \ D i).card = r
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ (D i)), hD]
      simp only [Finset.card_fin]
      dsimp [d]
      omega
  let M := Finset.univ.image edge
  have hME : M ⊆ E := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hE i
  have hM : M.card ≤ q := by
    simpa [M] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := edge))
  let H := E \ M
  have hfree : ¬ H.ContainsCompleteHypergraph r k := by
    rintro ⟨S, hS, hall⟩
    have hone : (U \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hS]
      simp
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
    obtain ⟨i, hi⟩ := hcov v
    have hes : edge i ⊆ S := by
      intro x hx
      by_contra hnot
      have hxs : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hnot⟩
      rw [hv] at hxs
      have hxv : x = v := Finset.mem_singleton.mp hxs
      exact (Finset.mem_sdiff.mp hx).2 (hxv.symm ▸ hi)
    have heH : edge i ∈ H :=
      hall (Finset.mem_powersetCard.mpr ⟨hes, (Finset.mem_powersetCard.mp (hE i)).2⟩)
    exact (Finset.mem_sdiff.mp heH).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hcount : H.card = (k + 1).choose r - M.card := by
    change (E \ M).card = _
    rw [Finset.card_sdiff_of_subset hME]
    simp [E, U]
  have hle : H.card ≤ Hypergraph.cliqueExtremalNumber (k + 1) r k := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.le_sup
    exact (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
      ⟨Finset.mem_powerset.mpr (fun _ he ↦ (Finset.mem_sdiff.mp he).1), hfree⟩
  change (k + 1).choose r - q ≤ _
  omega

/-- In particular, seven triples is the sharp tetrahedron-free maximum on
five vertices. -/
theorem cliqueExtremalNumber_five_three_four :
    Hypergraph.cliqueExtremalNumber 5 3 4 = 7 := by
  exact cliqueExtremalNumber_one_more (k := 4) (r := 3) (by decide)

end FleetHelpers
