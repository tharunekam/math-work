import GenuinePrimeModelOnOneSixthRows
import UniformOriginalAnchorThreshold

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial

/-- In every dimension, a separately sixth-Freiman original prime
frequency function with sufficiently populous nonempty physical fibers
agrees on a positive proportion of the ambient direction box with a
single multiaffine polynomial. The surviving density and the prime
threshold are explicit; no anchor cube or partial affine law is assumed. -/
theorem positive_original_multiaffine_model_of_one_sixth_fibers {p n : ℕ} [Fact p.Prime]
    (S : Finset (Fin n → Fin p)) (g : (Fin n → Fin p) → ZMod p) {d : ℝ} (dp : 0<d)
    (mass : d*(Fintype.card (Fin n → Fin p):ℝ)≤S.card) (threshold : originalAnchorThreshold d n≤p)
    (law : ∀ i (u : Fin n → Fin p), u∈S →
      IsAddFreimanHom 6 (physicalPrimeRow S u i : Set (ZMod p)) Set.univ
        (fun z => g (Function.update u i ((ZMod.finEquiv p).symm z))))
    (large : ∀ i (u : Fin n → Fin p), u∈S → 2*p+10<12*(physicalPrimeRow S u i).card) :
    ∃ (P : MvPolynomial (Fin n) (ZMod p)) (T : Finset (Fin n → Fin p)), T⊆S ∧
      (∀ i, P.degreeOf i≤1) ∧ trueAnchorDensity d n*(Fintype.card (Fin n → Fin p):ℝ)≤T.card ∧
      ∀ w∈T, MvPolynomial.eval (fun i => ZMod.finEquiv p (w i)) P=g w := by
  let axes := List.ofFn (fun i : Fin n => i)
  have length : axes.length=n := List.length_ofFn
  obtain ⟨labels,shape,distinct,T,keep,genuine⟩ := common_true_original_anchor_cube axes S dp
    (Fact.out : p.Prime).pos mass (fun k hk => original_anchor_threshold_room dp threshold k (length ▸ hk))
  have cover (i : Fin n) : i∈labels.map Prod.fst := by
    rw [shape]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have separate : (labels.map Prod.fst).Nodup := by
    rw [shape]
    exact List.nodup_ofFn_ofInjective Function.injective_id
  obtain ⟨P,degree,agreement⟩ := genuine_prime_model_on_one_sixth_rows S T g labels
    (fun _ => 0) cover separate distinct genuine law large
  exact ⟨P,T,fun _ hw => original_anchor_cube_mem labels (genuine _ hw),degree,length ▸ keep,agreement⟩

end E138Regularity.PhysicalProbeSampling
