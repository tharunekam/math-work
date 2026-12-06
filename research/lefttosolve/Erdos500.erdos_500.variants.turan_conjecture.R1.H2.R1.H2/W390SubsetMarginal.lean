import W390AcceptedRestricted
import W390PullInjective

/-! Exact marginal laws for the induced edge histogram on subsets of iid slots. -/

noncomputable section

namespace W390SubsetMarginal

open W251Sampling W251SlotProducts W251LocalEnergy

private def splitCoords {m k n : ℕ} (Q : Finset (Fin m)) (e : ↥Q ≃ Fin k) :
    (Fin m → Fin n) ≃ (Fin k → Fin n) × (↥(Qᶜ) → Fin n) where
  toFun s := (fun i => s (e.symm i).val, fun i => s i.val)
  invFun p i := if h : i ∈ Q then p.1 (e ⟨i, h⟩) else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv s := by
    funext i
    by_cases hi : i ∈ Q <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [(e.symm i).property]
    · funext i
      simp [Finset.mem_compl.mp i.property]

private theorem mean_first {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (w : A → ℝ) :
    mean (fun p : A × B => w p.1) = mean w := by
  calc
    _ = mean (fun a : A => mean (fun _b : B => w a)) := by
      unfold mean
      rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      rw [← Finset.sum_mul]
      ring
    _ = _ := by
      apply congrArg mean
      funext a
      exact mean_const (w a)

/-- An arbitrary fixed subset of independent uniform slots has the ordered iid law. -/
theorem mean_restrict {m k n : ℕ} (hn : 0 < n) (Q : Finset (Fin m)) (e : ↥Q ≃ Fin k)
    (w : (Fin k → Fin n) → ℝ) :
    extensionAverage m n (fun s => w (fun i => s (e.symm i).val)) =
      extensionAverage k n w := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let E := splitCoords (n := n) Q e
  let W := fun p : (Fin k → Fin n) × (↥(Qᶜ) → Fin n) => w p.1
  rw [extensionAverage_eq_mean, extensionAverage_eq_mean]
  calc
    _ = mean W := by
      change mean (fun s => W (E s)) = mean W
      unfold mean
      rw [E.sum_comp W, Fintype.card_congr E]
    _ = _ := mean_first w

private theorem image_enum {m k : ℕ} (Q : Finset (Fin m)) (e : ↥Q ≃ Fin k) :
    Finset.univ.image (fun i : Fin k => (e.symm i).val) = Q := by
  ext v
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (e.symm i).property
  · intro hv
    refine Finset.mem_image.mpr ⟨e ⟨v,hv⟩, Finset.mem_univ _, ?_⟩
    simp only [e.symm_apply_apply]

/-- Restricting to distinct slots and then inducing has exactly the original
edge count on the chosen subset, even when the host values coincide. -/
theorem induced_restriction {m k n : ℕ} (G : Finset (Finset (Fin n)))
    (s : Fin m → Fin n) (Q : Finset (Fin m)) (e : ↥Q ≃ Fin k) :
    ((W390Clone.pull s G).hypergraphInduce Q).card =
      (W390Clone.pull (fun i => s (e.symm i).val) G).card := by
  classical
  let j : Fin k → Fin m := fun i => (e.symm i).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.symm.injective
  have hcomp : W390Clone.pull j (W390Clone.pull s G) = W390Clone.pull (s ∘ j) G := by
    ext S
    simp only [W390Clone.mem_pull, Finset.card_image_of_injective _ hj, Finset.image_image]
    tauto
  have hu : (W390Clone.pull j (W390Clone.pull s G)).hypergraphInduce Finset.univ =
      W390Clone.pull j (W390Clone.pull s G) :=
    Finset.filter_eq_self.mpr (fun _ _ => Finset.subset_univ _)
  calc
    _ = ((W390Clone.pull s G).hypergraphInduce (Finset.univ.image j)).card := by
      rw [show Finset.univ.image j = Q from image_enum Q e]
    _ = ((W390Clone.pull j (W390Clone.pull s G)).hypergraphInduce Finset.univ).card :=
      (W390Clone.induced_card_of_injOn j _ (W390Clone.pull_uniform s G) _ hj.injOn).symm
    _ = _ := by
      rw [hu, hcomp]
      simp only [Function.comp_def, j]

/-- The same one-subset identity in induced-edge-count notation. -/
theorem mean_induced {m k n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (Q : Finset (Fin m)) (hQ : Q.card = k) (w : ℕ → ℝ) :
    extensionAverage m n (fun s => w (((W390Clone.pull s G).hypergraphInduce Q).card)) =
      extensionAverage k n (fun t => w (W390Clone.pull t G).card) := by
  let e : ↥Q ≃ Fin k := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hQ)
  calc
    _ = extensionAverage m n (fun s => w (W390Clone.pull (fun i => s (e.symm i).val) G).card) := by
      apply congrArg (extensionAverage m n)
      funext s
      rw [induced_restriction G s Q e]
    _ = _ := mean_restrict hn Q e (fun t => w (W390Clone.pull t G).card)

/-- Summing all size-k restrictions gives the binomial multiple of their common iid law. -/
theorem mean_histogram {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (m k : ℕ) (w : ℕ → ℝ) :
    extensionAverage m n (fun s =>
      ∑ Q ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        w (((W390Clone.pull s G).hypergraphInduce Q).card)) =
      (m.choose k : ℝ) * extensionAverage k n (fun t => w (W390Clone.pull t G).card) := by
  classical
  let Qs := (Finset.univ : Finset (Fin m)).powersetCard k
  calc
    _ = ∑ Q ∈ Qs, extensionAverage m n
        (fun s => w (((W390Clone.pull s G).hypergraphInduce Q).card)) := by
      unfold extensionAverage
      rw [Finset.sum_comm, Finset.sum_div]
    _ = ∑ _Q ∈ Qs, extensionAverage k n (fun t => w (W390Clone.pull t G).card) :=
      Finset.sum_congr rfl fun Q hQ => mean_induced hn G Q (Finset.mem_powersetCard.mp hQ).2 w
    _ = _ := by
      simp only [Qs, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]

end W390SubsetMarginal
