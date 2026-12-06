import W390RobustTransport
import W390WeightedQuartets
import Mathlib.Data.Fin.Tuple.Basic

/-! Reorder a negative six-vertex deletion and extend that order to all seven vertices. -/

namespace W390SixCharts

open W390Clone W390WeightedQuartets W251Encode W251Order W251Six W251Complement

/-- Extend a chart to a permutation by appending its unique omitted vertex. -/
theorem extend_chart (f : Fin 6 ↪ Fin 7) :
    ∃ π : Equiv.Perm (Fin 7), ∀ i : Fin 6, π i.castSucc = f i := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin 7, x ∉ Set.range f := by
    by_contra! hall
    have surj : Function.Surjective f := fun y => hall y
    have contra := Fintype.card_le_of_surjective f surj
    norm_num at contra
  let g : Fin 7 → Fin 7 := Fin.snoc (f : Fin 6 → Fin 7) x
  have inj : Function.Injective g := Fin.snoc_injective_of_injective f.injective hx
  let π := Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨π, fun i => ?_⟩
  change Fin.snoc (f : Fin 6 → Fin 7) x i.castSucc = f i
  exact Fin.snoc_castSucc x f i

theorem pull_twice {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] (f : A → B) (hf : Function.Injective f) (g : B → C)
    (H : Finset (Finset C)) :
    pull f (pull g H) = pull (g ∘ f) H := by
  ext Q
  simp only [mem_pull, Finset.card_image_of_injective Q hf, Finset.image_image]
  tauto

theorem all_perm {V : Type*} [Fintype V] [DecidableEq V] (w : ℕ → ℤ)
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) (π : Equiv.Perm V) :
    all w (pull π G) = all w G := by
  have full : (Finset.univ : Finset V).image π = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    exact Finset.mem_image.mpr ⟨π.symm v, Finset.mem_univ _, π.apply_symm_apply v⟩
  unfold all
  rw [onSet_pull w G hG π.toEmbedding Finset.univ]
  rw [show Finset.univ.image π.toEmbedding = Finset.univ from full]

theorem least_order (X : Finset (Finset (Fin 6))) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ p : List ℕ, p.Perm (List.range 6) →
      let h := encode (complement (pull σ X))
      h ≤ relabel h (inducedBits p) := by
  classical
  let H := complement X
  let c (σ : Equiv.Perm (Fin 6)) := encode (W251Order.pattern H (σ : Fin 6 → Fin 6))
  obtain ⟨σ, _, minimal⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  let u := (σ : Fin 6 → Fin 6)
  have eq : W251Order.pattern H u = complement (pull σ X) :=
    W390RobustTransport.pattern_complement X σ
  refine ⟨σ, ?_⟩
  intro p hp
  change encode (complement (pull σ X)) ≤ relabel (encode (complement (pull σ X))) (inducedBits p)
  rw [← eq]
  obtain ⟨τ, rfl⟩ := exists_orderList hp
  rw [← W251Relabel.encode_relabel H u τ]
  exact minimal (τ.trans σ) (Finset.mem_univ _)

/-- If the seven-host total is negative, it admits a chart in which the first
six vertices have both negative weight and the least complement encoding. -/
theorem negative_least_deletion (w : ℕ → ℤ) (H : Finset (Finset (Fin 7)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (neg : all w H < 0) :
    ∃ π : Equiv.Perm (Fin 7),
      let G := pull (Fin.castSucc : Fin 6 → Fin 7) (pull π H)
      all w G < 0 ∧ ∀ p : List ℕ, p.Perm (List.range 6) →
        encode (complement G) ≤ relabel (encode (complement G)) (inducedBits p) := by
  obtain ⟨a, ha⟩ := negative_chart w H hH neg
  let X := pull a H
  have hX : X ⊆ Finset.univ.powersetCard 3 := pull_uniform a H
  obtain ⟨σ, least⟩ := least_order X
  let f := σ.toEmbedding.trans a
  obtain ⟨π, hπ⟩ := extend_chart f
  have comp : (π : Fin 7 → Fin 7) ∘ (Fin.castSucc : Fin 6 → Fin 7) =
      (a : Fin 6 → Fin 7) ∘ (σ : Fin 6 → Fin 6) := funext hπ
  have eq : pull (Fin.castSucc : Fin 6 → Fin 7) (pull π H) = pull σ X := by
    rw [pull_twice _ (Fin.castSucc_injective 6) π H, comp]
    exact (pull_twice _ σ.injective a H).symm
  refine ⟨π, ?_⟩
  change all w (pull (Fin.castSucc : Fin 6 → Fin 7) (pull π H)) < 0 ∧ _
  rw [eq]
  exact ⟨(all_perm w X hX σ).trans_lt ha, least⟩

end W390SixCharts
