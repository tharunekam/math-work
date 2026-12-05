import FleetHelpers.CliqueRecursion
import Mathlib.Tactic.FieldSimp

/-! Starting and terminal values for de Caen's recurrence on average bad extensions. -/

namespace FleetHelpers.CliqueEndpoints

open Finset FleetHelpers.CliqueSwaps FleetHelpers.CliqueDegrees FleetHelpers.CliqueFaces FleetHelpers.CliqueRecursion

theorem full_of_lt {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ} {S : Finset V}
    (small : S.card < r) : Full H r S := by
  intro E he
  obtain ⟨sub,size⟩ := mem_powersetCard.mp he
  have le := card_le_card sub
  omega

theorem base_count {n : ℕ} (H : Finset (Finset (Fin n))) (a : ℕ) :
    count H (a+1) a = n.choose a := by
  have eq : cliques H (a+1) a = (univ : Finset (Fin n)).powersetCard a := by
    ext S
    constructor
    · intro hs
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_cliques.mp hs).1⟩
    · intro hs
      have sz := (mem_powersetCard.mp hs).2
      exact mem_cliques.mpr ⟨sz,full_of_lt (by omega)⟩
  simp only [count,eq,card_powersetCard,card_univ,Fintype.card_fin]

theorem edge_count {n r : ℕ} (H : Finset (Finset (Fin n))) (hu : H.IsUniform r) :
    count H r r = H.card := by
  have eq : cliques H r r = H := by
    ext S
    constructor
    · intro h
      obtain ⟨sz,full⟩ := mem_cliques.mp h
      exact full (mem_powersetCard.mpr ⟨Subset.rfl,sz⟩)
    · intro h
      refine mem_cliques.mpr ⟨hu S h,?_⟩
      intro E he
      obtain ⟨inside,sz⟩ := mem_powersetCard.mp he
      have eq : E = S := eq_of_subset_of_card_le inside (by rw [hu S h,sz])
      exact eq.symm ▸ h
  rw [count,eq]

theorem sum_partition {n : ℕ} (H : Finset (Finset (Fin n))) (r t : ℕ) :
    (t+1)*count H r (t+1) + failed H r t = count H r t * (n-t) := by
  change (t+1)*(cliques H r (t+1)).card + _ = _
  rw [← count_extensions]
  unfold failed
  rw [← sum_add_distrib]
  calc
    _ = ∑ _S ∈ cliques H r t, (n-t) := sum_congr rfl fun S hs => by
      simpa only [Fintype.card_fin,(mem_cliques.mp hs).1] using degree_partition H r S
    _ = _ := by simp [count]

theorem start {n a : ℕ} (ha : a ≤ n) (H : Finset (Finset (Fin n))) (hu : H.IsUniform (a+1)) :
    average H (a+1) a = ((n-a : ℕ) : ℝ) - ((a+1 : ℕ) : ℝ)*H.card/(n.choose a : ℝ) := by
  have part := sum_partition H (a+1) a
  rw [base_count,edge_count H hu] at part
  have hreal : ((a+1 : ℕ) : ℝ)*(H.card : ℝ) + (failed H (a+1) a : ℝ) =
      (n.choose a : ℝ)*((n-a : ℕ) : ℝ) := by exact_mod_cast part
  have pos : 0 < (n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  rw [average,base_count]
  apply (div_eq_iff pos.ne').mpr
  rw [sub_mul,div_mul_cancel₀ _ pos.ne']
  linarith

theorem largest {n a k : ℕ} (ha : a ≤ n) (H : Finset (Finset (Fin n)))
    (hf : ¬ H.ContainsCompleteHypergraph (a+1) k) :
    ∃ t, a ≤ t ∧ t < k ∧ (∀ s ≤ t, 0 < count H (a+1) s) ∧
      average H (a+1) t = ((n-t : ℕ) : ℝ) := by
  classical
  let P := (univ : Finset (Finset (Fin n))).filter (Full H (a+1))
  have empty : (∅ : Finset (Fin n)) ∈ P := mem_filter.mpr ⟨mem_univ _,full_of_lt (by simp)⟩
  obtain ⟨S,hs,maximal⟩ := P.exists_max_image Finset.card ⟨∅,empty⟩
  have full := (mem_filter.mp hs).2
  have bound (T : Finset (Fin n)) (hT : Full H (a+1) T) : T.card ≤ S.card :=
    maximal T (mem_filter.mpr ⟨mem_univ _,hT⟩)
  have al : a ≤ S.card := by
    obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr (show a ≤ (univ : Finset (Fin n)).card by simpa using ha)
    have size := (mem_powersetCard.mp hT).2
    simpa only [size] using bound T (full_of_lt (by omega))
  have small : S.card < k := by
    by_contra! h
    obtain ⟨T,ht⟩ := powersetCard_nonempty.mpr h
    obtain ⟨ts,sz⟩ := mem_powersetCard.mp ht
    exact hf ⟨T,sz,full_mono ts full⟩
  have positive (s : ℕ) (h : s ≤ S.card) : 0 < count H (a+1) s := by
    obtain ⟨T,ht⟩ := powersetCard_nonempty.mpr h
    obtain ⟨ts,sz⟩ := mem_powersetCard.mp ht
    exact card_pos.mpr ⟨T,mem_cliques.mpr ⟨sz,full_mono ts full⟩⟩
  refine ⟨S.card,al,small,positive,?_⟩
  have nextEmpty : cliques H (a+1) (S.card+1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨sz,hT⟩ := mem_cliques.mp ht
    have max := bound T hT
    omega
  have nextZero : count H (a+1) (S.card+1) = 0 := by rw [count,nextEmpty,card_empty]
  have part := sum_partition H (a+1) S.card
  rw [nextZero,Nat.mul_zero,Nat.zero_add] at part
  have pos : 0 < (count H (a+1) S.card : ℝ) := Nat.cast_pos.mpr (positive _ le_rfl)
  rw [average,part,Nat.cast_mul]
  exact (div_eq_iff pos.ne').mpr (mul_comm _ _)

end FleetHelpers.CliqueEndpoints
