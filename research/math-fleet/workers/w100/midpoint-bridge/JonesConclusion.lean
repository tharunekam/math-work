import JonesAdapter
import EuclideanMidpointRigidity.Rigidity

/-! Applies JD Jones's prior rigidity theorem to the unmodified catalog type.
The mathematical rigidity theorem is due to JD Jones. -/

open OMA.S_arxiv_2609_07551
open MidpointCatalogBridge
open scoped ContDiff

theorem MidpointCatalogBridge.exact_rigidity : type_of% @OMA.S_arxiv_2609_07551.main := by
  intro d Ω B hΩ hconn hB hsym hmid
  obtain ⟨C,hC,hagree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    hB (fun x hx => symmetric_tensor (hsym x hx))
  have hcan := canonical_of_registered hΩ hB.continuousOn hC hagree hmid
  obtain ⟨c,hc⟩ := EuclideanMidpointRigidity.euclidean_midpoint_rigidity Ω C
    hΩ hconn.isPreconnected hC hcan
  intro x hx y hy
  exact (hagree x hx).symm.trans
    ((congrArg Subtype.val ((hc x hx).trans (hc y hy).symm)).trans (hagree y hy))
