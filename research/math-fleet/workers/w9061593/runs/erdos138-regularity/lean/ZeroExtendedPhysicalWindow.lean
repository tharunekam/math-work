import EveryDegreeWindowEnergy
import OriginalFixedDiagonal

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

/-- The initial integer interval in the new cyclic host. -/
noncomputable def initialResidues (p W:ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun z=>z.val<W

noncomputable def endpointResidueEquiv {p W:ℕ} [NeZero p] (fit:W≤p) :
    Fin W≃initialResidues p W where
  toFun i:=⟨(i.val:ZMod p),mem_filter.mpr ⟨mem_univ _,by
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le fit)]
    exact i.isLt⟩⟩
  invFun z:=⟨z.val.val,(mem_filter.mp z.property).2⟩
  left_inv i:=Fin.ext (ZMod.val_natCast_of_lt (i.isLt.trans_le fit))
  right_inv z:=Subtype.ext (ZMod.natCast_zmod_val z.val)

noncomputable def windowExtension {p:ℕ} (K:ℕ) (g:ℕ→ℂ) (x:ZMod p) : ℂ :=
  if x.val<K then g x.val else 0

theorem genuine_window_bound {p K:ℕ} {g:ℕ→ℂ} (bounded:∀ j,‖g j‖≤1)
    (x:ZMod p) : ‖windowExtension K g x‖≤1 := by
  unfold windowExtension
  split
  · exact bounded _
  · simp

/-- Every endpoint sum is read at its true integer index in the new host. -/
theorem endpoint_sum_unwrapped {p m W:ℕ} [NeZero p] (positive:0<m) (fit:m*W≤p)
    (g:ℕ→ℂ) (z:Fin m→Fin W) :
    windowExtension (p:=p) (m*W) g (∑i,((z i).val:ZMod p))=g (∑i,(z i).val) := by
  haveI : Nonempty (Fin m):=⟨⟨0,positive⟩⟩
  have h : (∑i,(z i).val)<m*W := by
    calc
      _ < ∑ _i:Fin m,W := sum_lt_sum_of_nonempty univ_nonempty (fun i _=>(z i).isLt)
      _ = _ := by simp
  unfold windowExtension
  rw [←Nat.cast_sum,ZMod.val_natCast_of_lt (h.trans_le fit),if_pos h]

private theorem box_reindex_samples {A B:Type*} {m:ℕ} (u:A→B)
    (F:(Fin m→Bool)→(Fin m→B)→ℂ) (l r:Fin m→A) :
    boxVertexProduct (fun v z=>F v (fun i=>u (z i))) l r=
      boxVertexProduct F (fun i=>u (l i)) (fun i=>u (r i)) := by
  unfold boxVertexProduct
  apply congrArg (signedVertexProduct m)
  funext v
  apply congrArg (F v)
  funext i
  cases h:v i <;> simp [endpointTuple,h]

/-- Repacking endpoints into the new group preserves the entire signed
box, including every boundary cell of the original window. -/
theorem genuine_window_transport {p m W:ℕ} [NeZero p] (positive:0<m) (fit:m*W≤p)
    (g:ℕ→ℂ) :
    endpointBoxAverage (fun (_:Fin m→Bool) (z:Fin m→Fin W)=>g (∑i,(z i).val))=
      𝔼 e:(Fin m→initialResidues p W)×(Fin m→initialResidues p W),
        boxVertexProduct (fun (_:Fin m→Bool) z=>windowExtension (m*W) g (∑i,z i))
          (fun i=>(e.1 i).val) (fun i=>(e.2 i).val) := by
  classical
  have width:W≤p:=(by simpa using Nat.mul_le_mul_right W positive : W≤m*W).trans fit
  let u:=endpointResidueEquiv width
  let f:ZMod p→ℂ:=windowExtension (m*W) g
  let E:(Fin m→Fin W)≃(Fin m→initialResidues p W):=Equiv.arrowCongr (Equiv.refl _) u
  unfold endpointBoxAverage
  apply Fintype.expect_equiv (E.prodCongr E)
  rintro ⟨l,r⟩
  have point (z:Fin m→Fin W) : g (∑i,(z i).val)=f (∑i,((z i).val:ZMod p)) :=
    (endpoint_sum_unwrapped positive fit g z).symm
  simp_rw [point]
  exact box_reindex_samples (fun a:Fin W=>(a.val:ZMod p))
    (fun (_:Fin m→Bool) z=>f (∑i,z i)) l r

/-- The ordinary cyclic energy of the genuine zero extension is bounded
below by its normalized original endpoint score. No wrapping occurs on
the zero-extended side, even when the original progression wraps. -/
theorem true_window_ordinary_energy {p n W:ℕ} [NeZero p] (side:0<W) (fit:(n+2)*W≤p)
    (g:ℕ→ℂ) (bounded:∀ j,‖g j‖≤1) {α:ℝ} (pos:0<α)
    (box:α≤‖endpointBoxAverage (fun (_:Fin (n+2)→Bool)
      (z:Fin (n+2)→Fin W)=>g (∑i,(z i).val))‖) :
    (((W:ℝ)/(p:ℝ))^(2*(n+2))*α)^(2^(n+2):ℕ)≤
      ‖𝔼 x:ZMod p,𝔼 h:Fin (n+2)→ZMod p,
        physicalCubeProduct (fun _ : Fin (n+2)→Bool=>windowExtension ((n+2)*W) g) x h‖ := by
  have width:W≤p:=(by simpa using Nat.mul_le_mul_right W (show 1≤n+2 by omega) : W≤(n+2)*W).trans fit
  let S:=initialResidues p W
  have card : S.card=W := by
    have e:=Fintype.card_congr (endpointResidueEquiv width)
    simpa only [Fintype.card_fin,Fintype.card_coe] using e.symm
  have present:S.Nonempty:=Finset.card_pos.mp (by simpa only [card] using side)
  rw [genuine_window_transport (by omega : 0<n+2) fit g] at box
  have h:=GeneralWindow.normalized_window_forces_cube (n:=n) S present
    (windowExtension ((n+2)*W) g) (genuine_window_bound bounded) pos box
  simpa only [card,ZMod.card] using h

end E138Regularity.Higher
