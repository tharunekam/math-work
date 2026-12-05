import W390AggregateError
import W390PullInjective
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace W390Representatives

noncomputable section

/-- Exactly `k!` maps from `Fin k` have a prescribed image of size `k`. -/
private theorem card_maps_with_image {V : Type*} [Fintype V] [DecidableEq V]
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

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def edgeValue (G : Finset (Finset V)) (x y z : V) : ℝ :=
  if ({x,y,z} : Finset V) ∈ G then 1 else 0

omit [Fintype V] in
theorem edgeValue_interval (G : Finset (Finset V)) (x y z : V) :
    0 ≤ edgeValue G x y z ∧ edgeValue G x y z ≤ 1 := by
  unfold edgeValue
  split <;> norm_num

private def tupleEquiv (V : Type*) : LabelTriple V ≃ (Fin 3 → V) where
  toFun t := ![t.1,t.2.1,t.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private theorem sum_ordered_edges (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) :
    (∑ t : LabelTriple V, atTriple (edgeValue G) t) = 6 * (G.card : ℝ) := by
  classical
  let w := fun f : Fin 3 → V => if Finset.univ.image f ∈ G then (1 : ℝ) else 0
  calc
    _ = ∑ t : LabelTriple V, w (tupleEquiv V t) := by
      apply Finset.sum_congr rfl
      intro t _
      have atZero : tupleEquiv V t 0 = t.1 := rfl
      have atOne : tupleEquiv V t 1 = t.2.1 := rfl
      have atTwo : tupleEquiv V t 2 = t.2.2 := rfl
      have entire : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      change (if ({t.1, t.2.1, t.2.2} : Finset V) ∈ G then (1 : ℝ) else 0) =
        (if Finset.univ.image (tupleEquiv V t) ∈ G then 1 else 0)
      rw [entire, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        atZero, atOne, atTwo]
    _ = ∑ f : Fin 3 → V, w f := Equiv.sum_comp (tupleEquiv V) w
    _ = ∑ f : Fin 3 → V, ∑ e ∈ G, if Finset.univ.image f = e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      simp [w]
    _ = ∑ e ∈ G, ∑ f : Fin 3 → V, if Finset.univ.image f = e then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ _e ∈ G, (6 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := card_maps_with_image e (Finset.mem_powersetCard.mp (hG he)).2
      rw [← Finset.sum_filter]
      simp [hc, Nat.factorial]
    _ = 6 * (G.card : ℝ) := by simp [mul_comm]

/-- Every changed unordered triple contributes exactly six ordered disagreements. -/
theorem six_times_edits (G H : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    (∑ t : LabelTriple V, |atTriple (edgeValue G) t - atTriple (edgeValue H) t|) =
      6 * (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) := by
  classical
  let E := (G \ H) ∪ (H \ G)
  have uniform : E ⊆ Finset.univ.powersetCard 3 := by
    intro e h
    rcases Finset.mem_union.mp h with h | h
    · exact hG (Finset.mem_sdiff.mp h).1
    · exact hH (Finset.mem_sdiff.mp h).1
  have disj : Disjoint (G \ H) (H \ G) := Finset.disjoint_left.mpr
    (fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1)
  calc
    _ = ∑ t : LabelTriple V, atTriple (edgeValue E) t := by
      apply Finset.sum_congr rfl
      rintro ⟨x,y,z⟩ _
      by_cases h : ({x,y,z} : Finset V) ∈ G <;> by_cases k : ({x,y,z} : Finset V) ∈ H <;>
        simp [E, atTriple, edgeValue, h, k]
    _ = 6 * (E.card : ℝ) := sum_ordered_edges E uniform
    _ = _ := by rw [show E.card = _ from Finset.card_union_of_disjoint disj, Nat.cast_add]

/-- Evaluating an ordered triple in a pullback, including repeated inputs or images. -/
theorem edgeValue_pull (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (f : V → V) (x y z : V) :
    edgeValue (W390Clone.pull f G) x y z = edgeValue G (f x) (f y) (f z) := by
  classical
  let e : Finset V := {x,y,z}
  have hcap : e.card ≤ 3 := Finset.card_le_three
  have image_eq : e.image f = {f x,f y,f z} := by simp [e]
  have member : e ∈ W390Clone.pull f G ↔ e.image f ∈ G := by
    rw [W390Clone.mem_pull]
    constructor
    · exact And.right
    · intro hg
      have hcard := (Finset.mem_powersetCard.mp (hG hg)).2
      have hle : (e.image f).card ≤ e.card := Finset.card_image_le
      exact ⟨by omega, hg⟩
  change (if e ∈ W390Clone.pull f G then (1 : ℝ) else 0) =
    (if ({f x,f y,f z} : Finset V) ∈ G then 1 else 0)
  simp only [member, image_eq]

omit [Fintype I] [DecidableEq I] in
theorem orderedError_eq_edits (c : V → I) (G : Finset (Finset V))
    (hG : G ⊆ Finset.univ.powersetCard 3) (r : Choice c) :
    orderedError c (edgeValue G) r =
      6 * (((G \ W390Clone.pull (fun x => value r (c x)) G).card : ℝ) +
        ((W390Clone.pull (fun x => value r (c x)) G \ G).card : ℝ)) := by
  classical
  let f := fun x => value r (c x)
  calc
    _ = ∑ t : LabelTriple V, |atTriple (edgeValue G) t - atTriple (edgeValue (W390Clone.pull f G)) t| := by
      apply Finset.sum_congr rfl
      intro t _
      change |atTriple (edgeValue G) t - edgeValue G (f t.1) (f t.2.1) (f t.2.2)| =
        |atTriple (edgeValue G) t - edgeValue (W390Clone.pull f G) t.1 t.2.1 t.2.2|
      rw [edgeValue_pull G hG]
    _ = _ := six_times_edits G _ hG (W390Clone.pull_uniform f G)

theorem mean_edit_bound (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (M : ℕ) (hmax : ∀ i, Fintype.card (Fiber c i) ≤ M)
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) (table : I → I → I → ℝ) :
    (∑ r : Choice c, (((G \ W390Clone.pull (fun x => value r (c x)) G).card : ℝ) +
      ((W390Clone.pull (fun x => value r (c x)) G \ G).card : ℝ))) /
        (Fintype.card (Choice c) : ℝ) ≤
      (2 * originalTableError c (edgeValue G) table + ((3 * ((Fintype.card V)^2 * M) : ℕ) : ℝ)) / 6 := by
  have h := mean_orderedError_bound c hpos M hmax (edgeValue G) (edgeValue_interval G) table
  simp_rw [orderedError_eq_edits c G hG] at h
  rw [← Finset.mul_sum, mul_div_assoc] at h
  linarith only [h]

end

end W390Representatives
