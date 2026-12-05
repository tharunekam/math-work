import W251Limit
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Edge indicators for ordered samples of three vertices -/

noncomputable section

namespace W251EdgeAverage

/-- Exactly `k!` maps from `Fin k` have a prescribed image of size `k`. -/
theorem card_maps_with_image {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (e : Finset V) (he : e.card = k) :
    ((Finset.univ : Finset (Fin k → V)).filter (fun f => Finset.univ.image f = e)).card =
      k.factorial := by
  classical
  let F := (Finset.univ : Finset (Fin k → V)).filter (fun f => Finset.univ.image f = e)
  let toFiber : (Fin k ↪ ↥e) → ↥F := fun g =>
    ⟨fun i => (g i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact (g i).property
      · have hinj : Function.Injective (fun i => (g i).val) :=
          Subtype.val_injective.comp g.injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, he]⟩⟩
  have hI : Function.Injective toFiber := by
    intro f g h
    apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  have hS : Function.Surjective toFiber := by
    intro f
    have hf : Finset.univ.image f.val = e := (Finset.mem_filter.mp f.property).2
    have hcard : (Finset.univ.image f.val).card = (Finset.univ : Finset (Fin k)).card := by
      rw [hf, he, Finset.card_univ, Fintype.card_fin]
    have hinj : Function.Injective f.val := fun i j hij =>
      (Finset.card_image_iff.mp hcard) (Finset.mem_univ i) (Finset.mem_univ j) hij
    let g : Fin k ↪ ↥e :=
      ⟨fun i => ⟨f.val i, by
        rw [← hf]
        exact Finset.mem_image_of_mem f.val (Finset.mem_univ i)⟩,
       fun _ _ hh => hinj (congrArg Subtype.val hh)⟩
    exact ⟨g, Subtype.ext rfl⟩
  have h := (Fintype.card_congr (Equiv.ofBijective toFiber ⟨hI, hS⟩)).symm
  change F.card = k.factorial
  calc
    F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
    _ = Fintype.card (Fin k ↪ ↥e) := h
    _ = k.factorial := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, he, Nat.descFactorial_self]

/-- An ordered triple is accepted exactly when its image is an edge. -/
def edgeIndicator {n : ℕ} (H : Finset (Finset (Fin n))) (f : Fin 3 → Fin n) : ℝ :=
  if Finset.univ.image f ∈ H then 1 else 0

theorem edgeIndicator_eq {n : ℕ} (H : Finset (Finset (Fin n))) (f : Fin 3 → Fin n) :
    edgeIndicator H f = if ({f 0, f 1, f 2} : Finset (Fin n)) ∈ H then 1 else 0 := by
  simp [edgeIndicator, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]

theorem sum_edgeIndicator {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ f : Fin 3 → Fin n, edgeIndicator H f) = 6 * (H.card : ℝ) := by
  classical
  calc
    (∑ f : Fin 3 → Fin n, edgeIndicator H f) =
        ∑ f : Fin 3 → Fin n, ∑ e ∈ H, if Finset.univ.image f = e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      simp [edgeIndicator]
    _ = ∑ e ∈ H, ∑ f : Fin 3 → Fin n, if Finset.univ.image f = e then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ _e ∈ H, (6 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := card_maps_with_image e (Finset.mem_powersetCard.mp (hH he)).2
      rw [← Finset.sum_filter]
      simp [hc, Nat.factorial]
    _ = 6 * (H.card : ℝ) := by simp [mul_comm]

/-- Uniform ordered sampling with replacement yields the specified edge probability. -/
theorem average_edgeIndicator {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ f : Fin 3 → Fin n, edgeIndicator H f) / (n : ℝ) ^ 3 =
      W251Limit.orderedEdgeProbability H := by
  unfold W251Limit.orderedEdgeProbability
  rw [sum_edgeIndicator H hH]

end W251EdgeAverage
