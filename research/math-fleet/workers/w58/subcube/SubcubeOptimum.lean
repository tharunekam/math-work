import SubcubeBound
import SubcubeBreadth

/-! Relabel the explicit decision tree on a prescribed finite axis type, and
state its simultaneous optimality among all square-free conjunction rows. -/
namespace MathFleet.W58.Subcube.Tree
open scoped BigOperators symmDiff

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def reindex (e : I ≃ J) (r : I → Row I) (j : J) : Row J :=
  { enabled := (r (e.symm j)).enabled
    pos := (r (e.symm j)).pos.map e.toEmbedding
    neg := (r (e.symm j)).neg.map e.toEmbedding }

theorem reindex_holds (e : I ≃ J) (r : I → Row I) (i : I) (x : Finset J) :
    (reindex e r (e i)).Holds x ↔ (r i).Holds (restrict e.toEmbedding x) := by
  simp [reindex, Row.Holds, forall_map_lit]

theorem reindex_free (e : I ≃ J) (r : I → Row I) (hf : ∀ i, (r i).FreeAt i) :
    ∀ j, (reindex e r j).FreeAt j := by
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  simpa [reindex, Row.FreeAt] using hf i

theorem reindex_square (e : I ≃ J) (r : I → Row I) (hs : SquareFree r) :
    SquareFree (reindex e r) := by
  intro x k l hkl hk hl hkt hlt
  obtain ⟨i,rfl⟩ := e.surjective k
  obtain ⟨j,rfl⟩ := e.surjective l
  apply hs (restrict e.toEmbedding x) i j (fun he => hkl (congrArg e he))
  · exact (reindex_holds e r i x).mp hk
  · exact (reindex_holds e r j x).mp hl
  · simpa only [restrict_toggle] using (reindex_holds e r i (x ∆ {e j})).mp hkt
  · simpa only [restrict_toggle] using (reindex_holds e r j (x ∆ {e i})).mp hlt

noncomputable def pullVertex (e : I ≃ J) : Finset J ≃ Finset I where
  toFun x := restrict e.toEmbedding x
  invFun u := u.map e.toEmbedding
  left_inv x := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change e.toEmbedding i ∈ (restrict e.toEmbedding x).map e.toEmbedding ↔ _
    simp
  right_inv u := by
    ext i
    simp

theorem reindex_mass (e : I ≃ J) (r : I → Row I) : mass (reindex e r) = mass r := by
  classical
  have h (x : Finset J) :
      active (reindex e r) x = (active r (restrict e.toEmbedding x)).map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [mem_active, reindex_holds]
    change (r i).Holds _ ↔ e.toEmbedding i ∈ (active r _).map e.toEmbedding
    simp
  unfold mass
  calc
    _ = ∑ x : Finset J, (active r (pullVertex e x)).card := by
      apply Finset.sum_congr rfl
      intro x _
      change (active (reindex e r) x).card = (active r (restrict e.toEmbedding x)).card
      rw [h, Finset.card_map]
    _ = _ := Equiv.sum_comp (pullVertex e) (fun x => (active r x).card)

/-- On any fixed finite cube, an explicit reindexing of the filled tree
attains the sharp bound and dominates each competing square-free system. -/
theorem maximum (I : Type) [Fintype I] [DecidableEq I] (h k : ℕ)
    (hn : Fintype.card I + 1 = 2^h + k) (hk : k ≤ 2^h) :
    ∃ r : I → Row I, (∀ i, (r i).FreeAt i) ∧ SquareFree r ∧
      2^h * mass r = Fintype.card (Finset I) * (2^h * h + k) ∧
      ∀ s : I → Row I, SquareFree s → mass s ≤ mass r := by
  let w := breadth h k hk
  have ho := w.order
  let e : w.I ≃ I := Fintype.equivOfCardEq (by omega)
  have hc := Fintype.card_congr (pullVertex e)
  have he : 2^h * mass (reindex e w.row) = Fintype.card (Finset I) * (2^h * h+k) := by
    rw [reindex_mass, hc]
    exact w.degreeSum
  refine ⟨reindex e w.row, reindex_free _ _ w.ownFree, reindex_square _ _ w.square, he, ?_⟩
  intro s hs
  have hupper := subcube_degree_sum s hs h k hn
  change 2^h * mass s ≤ _ at hupper
  rw [← he] at hupper
  exact Nat.le_of_mul_le_mul_left hupper (by positivity)

/-- Logarithmic closed form with no numerical hypotheses. -/
theorem maximum_by_dimension (I : Type) [Fintype I] [DecidableEq I] :
    let h := Nat.log 2 (Fintype.card I + 1)
    let k := Fintype.card I + 1 - 2^h
    ∃ r : I → Row I, (∀ i, (r i).FreeAt i) ∧ SquareFree r ∧
      2^h * mass r = Fintype.card (Finset I) * (2^h * h + k) ∧
      ∀ s : I → Row I, SquareFree s → mass s ≤ mass r := by
  let n := Fintype.card I + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have lower := Nat.pow_log_le_self 2 hn
  have upper := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  rw [pow_succ] at upper
  change ∃ r : I → Row I, (∀ i, (r i).FreeAt i) ∧ SquareFree r ∧
    2^(Nat.log 2 n) * mass r = Fintype.card (Finset I) *
      (2^(Nat.log 2 n) * Nat.log 2 n + (n - 2^(Nat.log 2 n))) ∧
    ∀ s : I → Row I, SquareFree s → mass s ≤ mass r
  apply maximum I (Nat.log 2 n) (n - 2^(Nat.log 2 n))
  · change n = _
    omega
  · omega

#print axioms maximum
#print axioms maximum_by_dimension
end MathFleet.W58.Subcube.Tree
