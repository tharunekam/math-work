import PruneOneFifthOriginalAxes
import PositiveAllOrderOriginalPrimeModel

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial

/-- A global density constraint alone suffices in this all-order range.
After simultaneous row pruning the new marks choose genuine anchors;
each interpolation is justified by the original Freiman law on S. -/
theorem positive_original_multiaffine_of_global_density {p n : ℕ} [Fact p.Prime]
    (S : Finset (Fin n → Fin p)) (g : (Fin n → Fin p) → ZMod p) {d : ℝ}
    (mass : d*(Fintype.card (Fin n → Fin p):ℝ)≤S.card) (pb : 25≤p)
    (positive : 0<d-(n:ℝ)/4*(1-d))
    (threshold : originalAnchorThreshold (d-(n:ℝ)/4*(1-d)) n≤p)
    (law : ∀ i (u : Fin n → Fin p), u∈S →
      IsAddFreimanHom 6 (physicalPrimeRow S u i : Set (ZMod p)) Set.univ
        (fun z => g (Function.update u i ((ZMod.finEquiv p).symm z)))) :
    ∃ (P : MvPolynomial (Fin n) (ZMod p)) (T : Finset (Fin n → Fin p)), T⊆S ∧
      (∀ i, P.degreeOf i≤1) ∧
      trueAnchorDensity (d-(n:ℝ)/4*(1-d)) n*(Fintype.card (Fin n → Fin p):ℝ)≤T.card ∧
      ∀ w∈T, MvPolynomial.eval (fun i => ZMod.finEquiv p (w i)) P=g w := by
  classical
  let axes := List.ofFn (fun i : Fin n => i)
  have length : axes.length=n := List.length_ofFn
  obtain ⟨U,sub,massU,wide⟩ := prune_all_thin_original_axes S mass
  obtain ⟨labels,shape,distinct,T,keep,genuine⟩ := common_true_original_anchor_cube axes U positive
    (Fact.out : p.Prime).pos massU
    (fun k hk => original_anchor_threshold_room positive threshold k (length ▸ hk))
  have cover (i : Fin n) : i∈labels.map Prod.fst := by
    rw [shape]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have separate : (labels.map Prod.fst).Nodup := by
    rw [shape]
    exact List.nodup_ofFn_ofInjective Function.injective_id
  have rows (a : Fin n × Fin p × Fin p) (u : Fin n → Fin p) (hu : u∈U)
      (hs : Function.update u a.1 a.2.1∈U) (ht : Function.update u a.1 a.2.2∈U) :
      let c := ZMod.finEquiv p
      (c a.2.2-c a.2.1)*g u=(c a.2.2-c (u a.1))*g (Function.update u a.1 a.2.1)+
        (c (u a.1)-c a.2.1)*g (Function.update u a.1 a.2.2) := by
    have realSize : (p:ℝ)<5*((physicalPrimeRow S u a.1).card:ℝ) := by
      linarith only [wide u hu a.1]
    have natSize : p<5*(physicalPrimeRow S u a.1).card := by exact_mod_cast realSize
    exact true_prime_three_site_identity S g u a.1 a.2.1 a.2.2
      (sub hu) (sub hs) (sub ht) (law _ _ (sub hu)) (by omega)
  obtain ⟨P,degree,agree⟩ := global_model_from_genuine_anchor_rows (ZMod.finEquiv p) g U T
    labels (fun _ => 0) cover separate (fun a ha h => distinct a ha ((ZMod.finEquiv p).injective h))
    genuine (fun a _ u hu hs ht => rows a u hu hs ht)
  exact ⟨P,T,fun _ hw => sub (original_anchor_cube_mem labels (genuine _ hw)),
    degree,length ▸ keep,agree⟩

end E138Regularity.PhysicalProbeSampling
