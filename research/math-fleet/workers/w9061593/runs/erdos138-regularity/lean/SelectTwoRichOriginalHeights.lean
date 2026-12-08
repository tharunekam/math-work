import CoverActualMarkedRowsByHeightPairs
import OriginalPlanarPairRounding

namespace E138Regularity.PhysicalProbeSampling
open Finset
open scoped BigOperators

/-- One fixed pair of distinct original heights supports a positive
density of all three-dimensional marked sites, including both actual
reference heights of every surviving row. -/
theorem select_two_rich_original_heights {X : Type*} [Fintype X] [DecidableEq X] {J : ℕ}
    (S : Finset (X × Fin J)) {d : ℝ} (dp : 0<d) (xp : 0<Fintype.card X) (jp : 0<J)
    (mass : d*(Fintype.card X:ℝ)*J≤S.card)
    (heightRoom : 16≤d*(J:ℝ)) (areaRoom : 16≤d*(Fintype.card X:ℝ)*J)
    (pairRoom : 8192≤d^3*(Fintype.card X:ℝ)*J) :
    ∃ s t : Fin J, s≠t ∧ ∃ T : Finset (X × Fin J),
      (d^3/196608)*(Fintype.card X:ℝ)*J≤T.card ∧
      ∀ w ∈ T, w ∈ S ∧ (w.1,s) ∈ S ∧ (w.1,t) ∈ S := by
  classical
  let W := Fintype.card X
  letI : Nonempty (Fin J) := ⟨⟨0,jp⟩⟩
  let h := ⌊d*(J:ℝ)/8⌋₊+1
  let K := ⌊d*(W:ℝ)*J/8⌋₊
  let u := ⌊d^3*(W:ℝ)*J/4096⌋₊
  have limits := rounded_original_planar_pair_parameters (P:=W) dp xp jp (by omega) heightRoom areaRoom pairRoom
  obtain ⟨up,budget,loss,gain,_⟩ := limits
  obtain ⟨pairs,R,sub,small,_,floors,cover⟩ :=
    cover_actual_marked_rows_by_supported_height_pairs S h K u up (by simpa only [Fintype.card_fin] using budget)
  have rem : (R.card:ℝ)<S.card := by
    have a : (R.card:ℝ)<((W*(h-1)+K:ℕ):ℝ) := by exact_mod_cast small
    have pos : 0<d*(W:ℝ)*J := by positivity
    exact (a.trans_le loss).trans_le (by dsimp only [W] at *; linarith only [mass,pos])
  have missing : ¬S ⊆ R := fun hs => (Nat.not_le_of_gt (by exact_mod_cast rem : R.card<S.card)) (card_le_card hs)
  obtain ⟨w,hw,hr⟩ := Finset.not_subset.mp missing
  obtain ⟨a,ha,_,_,_⟩ := (cover w hw).resolve_left hr
  obtain ⟨ne,enough,_⟩ := floors a ha
  exact ⟨a.1,a.2,ne,S.filter (fun z => (z.1,a.1) ∈ S ∧ (z.1,a.2) ∈ S),
    gain.trans (by exact_mod_cast enough),fun z hz => mem_filter.mp hz⟩

end E138Regularity.PhysicalProbeSampling
