import GhostThreshold

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMarkedEdge

open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch WastlundGhostThreshold

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def marked (F : Set (Finset (Edge R C))) (b : C) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) : ℂ := by
  classical
  exact ∑ s : Finset (Edge R C), if uniqueBest F w x s ∧ (ghostColumns s).card=d ∧ (none,b)∈s then
    Complex.exp (z*(amount w x s:ℂ)) else 0

theorem atWinner (F : Set (Finset (Edge R C))) (b : C) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) (s : Finset (Edge R C)) (hs : uniqueBest F w x s) :
    marked F b w x z d =
      if (ghostColumns s).card=d ∧ (none,b)∈s then Complex.exp (z*(amount w x s:ℂ)) else 0 := by
  classical
  unfold marked
  rw [Finset.sum_eq_single s]
  · simp only [hs,true_and]
  · intro t _ ht
    exact if_neg (fun h => ht (uniqueEq h.1 hs))
  · simp

theorem afterInsert (p : Finset (Edge R C)) (b : C) :
    ghostColumns (insert (none,b) p) = insert b (ghostColumns p) := by
  classical
  ext j
  simp [ghostColumns]

theorem integrand (k : ℕ) (S : Set C) (b : C) (hb : b∉S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k S b) w x p)
    (hv : uniqueBest (family (k+1) S) w x v) (z : ℂ) (t : ℝ) (d : ℕ)
    (ht : t ≠ amount w x v - amount w x p) :
    marked (family (k+1) (insert b S)) b w (Function.update x b t) z (d+1) =
      if (ghostColumns p).card=d ∧ t < amount w x v - amount w x p then Complex.exp (z*((amount w x p:ℂ)+(t:ℂ))) else 0 := by
  classical
  let y := Function.update x b t
  have he (s : Finset (Edge R C)) (hs : enabled S s) : amount w y s=amount w x s :=
    samePrice S w y x (fun c hc => Function.update_of_ne (show c ≠ b from fun h => hb (h ▸ hc)) _ _) s hs
  have ps := he p hp.1.1.1.2.2
  have vs := he v hv.1.1.2.2
  have hp' := updateUnique (small k S b) S b hb (fun s hs => hs.1.2.2) w x t p hp
  have hv' := updateUnique (family (k+1) S) S b hb (fun s hs => hs.2.2) w x t v hv
  have yb : y b=t := Function.update_self _ _ _
  have pn : (none,b) ∉ p := fun h => hp.1.1.2 _ h rfl
  have pg : b ∉ ghostColumns p := by simpa [ghostColumns] using pn
  by_cases hlt : t < amount w x v-amount w x p
  · have cost : y b + amount w y p < amount w y v := by rw [yb,ps,vs]; linarith
    have hs := below k S b hb w y p v hp' hv' cost
    rw [atWinner _ b w y z _ _ hs,afterInsert,Finset.card_insert_of_notMem pg]
    by_cases hc : (ghostColumns p).card=d
    · rw [if_pos ⟨by omega,Finset.mem_insert_self _ _⟩,if_pos ⟨hc,hlt⟩,
        attachPrice w y p b pn,yb,ps]
      congr 2
      push_cast
      ring
    · rw [if_neg (fun h => hc (by omega)),if_neg (fun h => hc h.1)]
  · have hgt : amount w x v-amount w x p < t := lt_of_le_of_ne (le_of_not_gt hlt) ht.symm
    have cost : amount w y v < y b + amount w y p := by rw [yb,ps,vs]; linarith
    have hs := above k S b hb w y p v hp' hv' cost
    rw [if_neg (fun h => hlt h.2),atWinner _ b w y z _ _ hs,if_neg]
    intro h
    exact hb (hv.1.1.2.2 b h.2)

theorem integrate (k : ℕ) (S : Set C) (b : C) (hb : b∉S) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c,0≤w r c) (hx : ∀ c,0≤x c) (p v : Finset (Edge R C))
    (hp : uniqueBest (small k S b) w x p) (hv : uniqueBest (family (k+1) S) w x v)
    (B : ℝ) (hB : amount w x v ≤ B) (z : ℂ) (d : ℕ) :
    (∫ t in (0:ℝ)..B, z*marked (family (k+1) (insert b S)) b w (Function.update x b t) z (d+1)) =
      if (ghostColumns p).card=d then Complex.exp (z*(amount w x v:ℂ)) -
            Complex.exp (z*(amount w x p:ℂ)) else 0 := by
  classical
  let δ := amount w x v-amount w x p
  let g (t : ℝ) := z*Complex.exp (z*((amount w x p:ℂ)+(t:ℂ)))
  have h₀ : 0≤δ := sub_nonneg.mpr (smallerLe k S b w x hw hx p v hp.1 hv.1.1)
  have pp : 0 ≤ amount w x p := by
    apply Finset.sum_nonneg
    rintro ⟨o,c⟩ _
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  have h₁ : δ≤B := (sub_le_self _ pp).trans hB
  have hnull : ∀ᵐ t : ℝ ∂volume, t≠δ := by
    rw [ae_iff]
    simpa using (measure_singleton δ : (volume : Measure ℝ) {δ}=0)
  by_cases hc : (ghostColumns p).card=d
  · rw [if_pos hc]
    calc
      _ = ∫ t in (0:ℝ)..B, ({t : ℝ | t≤δ}.indicator g) t := by
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [ae_restrict_of_ae hnull] with t ht
        rw [integrand k S b hb w x p v hp hv z t d ht]
        by_cases he : t<δ
        · rw [if_pos ⟨hc,he⟩,Set.indicator_of_mem (show t ∈ {v : ℝ | v ≤ δ} from he.le)]
        · rw [if_neg (fun h => he h.2),Set.indicator_of_notMem (show t ∉ {v : ℝ | v ≤ δ} from fun h => he (lt_of_le_of_ne h ht))]
          simp
      _ = ∫ t in (0:ℝ)..δ, g t := intervalIntegral.integral_indicator (f := g) ⟨h₀,h₁⟩
      _ = _ := WastlundComplexGhostEdge.integrateEdge _ _ z
  · rw [if_neg hc]
    calc
      _ = ∫ _t in (0:ℝ)..B, (0:ℂ) := by
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [ae_restrict_of_ae hnull] with t ht
        rw [integrand k S b hb w x p v hp hv z t d ht,if_neg (fun h => hc h.1),mul_zero]
      _ = _ := by simp

end WastlundGhostMarkedEdge
