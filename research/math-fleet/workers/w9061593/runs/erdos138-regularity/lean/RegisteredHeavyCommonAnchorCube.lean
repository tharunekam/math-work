import RegisteredMultifreiman
import UniformOriginalAnchorThreshold

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical OMA.AP4Counting E138Regularity E138Regularity.Higher E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators

/-- Read actual prime-field coordinates as their finite representatives
independently on each physical axis. -/
noncomputable def originalFieldCoordinateEquiv (I : Type*) (p : ℕ) [NeZero p] :
    (I → ZMod p) ≃ (I → Fin p) where
  toFun w i := (ZMod.finEquiv p).symm (w i)
  invFun v i := ZMod.finEquiv p (v i)
  left_inv w := funext (fun i => (ZMod.finEquiv p).apply_symm_apply (w i))
  right_inv v := funext (fun i => (ZMod.finEquiv p).symm_apply_apply (v i))

/-- Failure of the actual registered cube bound in ANY order yields a
positive-density family of original directions with two fixed genuine
coordinates on every axis. Every one of the 3^(n+1) substitutions
(including all unchanged coordinates) has an actual certified heavy
Fourier mode on the same separately Freiman original domain. -/
theorem registered_heavy_true_anchor_cube {k n M P : ℕ} (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let δ := derivativeDelta k
    let d := trimmedMass (δ^8/2) (δ^8*(δ/2)^10000) (n+1)
    let f (x : ZMod (P+1)) := balanced χ M x.val
    let e := originalFieldCoordinateEquiv (Fin (n+1)) (P+1)
    originalAnchorThreshold d (n+1)≤P+1 →
    ∃ (ξ : (Fin (n+1) → ZMod (P+1)) → AddChar (ZMod (P+1)) ℂ)
      (B : Finset (Fin (n+1) → ZMod (P+1))) (labels : List (Fin (n+1) × Fin (P+1) × Fin (P+1)))
      (T : Finset (Fin (n+1) → Fin (P+1))),
      labels.map Prod.fst=List.ofFn (fun i : Fin (n+1) => i) ∧
      (∀ a∈labels, a.2.1≠a.2.2) ∧
      trueAnchorDensity d (n+1)*(Fintype.card (Fin (n+1) → Fin (P+1)):ℝ)≤T.card ∧
      (∀ i : Fin (n+1), FrequencyLines ξ (Equiv.swap 0 i) B) ∧
      ∀ w∈T, ∀ sw : Fin (n+1) → Option Bool,
        let actual := e.symm (performOriginalAnchorWord sw labels w)
        actual∈B ∧ δ^8/2≤Complex.normSq (fourierCoeff (fun x => (multiDerivative f actual x:ℂ)) (ξ actual)) := by
  classical
  intro inst δ d f e large
  let _ : Fact ((P+1).Prime) := inst
  obtain ⟨ξ,B,mass,laws,marks⟩ := registered_multifreiman_frequency_domain hn χ prime failure
  let S := B.map e.toEmbedding
  have card : Fintype.card (Fin (n+1) → ZMod (P+1))=Fintype.card (Fin (n+1) → Fin (P+1)) :=
    Fintype.card_congr e
  have smass : d*(Fintype.card (Fin (n+1) → Fin (P+1)):ℝ)≤S.card := by
    simpa only [S,Finset.card_map,card] using mass
  have dp : 0<d := by
    have δpos : 0<δ := (derivative_delta_bounds k).1
    exact trimmed_mass_pos (by positivity) (by positivity) _
  let axes := List.ofFn (fun i : Fin (n+1) => i)
  have count : axes.length=n+1 := List.length_ofFn
  obtain ⟨labels,shape,distinct,T,total,truth⟩ := common_true_original_anchor_cube axes S dp
    (Nat.zero_lt_succ P) smass (fun h hh => original_anchor_threshold_room dp large h (count ▸ hh))
  refine ⟨ξ,B,labels,T,shape,distinct,by simpa only [count] using total,laws,?_⟩
  intro w hw sw actual
  have present := all_original_anchor_assignments_marked sw labels w (truth w hw)
  obtain ⟨v,hv,back⟩ := Finset.mem_map.mp present
  change e v=performOriginalAnchorWord sw labels w at back
  have identity : actual=v := by change e.symm (performOriginalAnchorWord sw labels w)=v; rw [←back,Equiv.symm_apply_apply]
  exact identity.symm ▸ And.intro hv (marks v hv)

end E138Regularity.PhysicalProbeSampling
