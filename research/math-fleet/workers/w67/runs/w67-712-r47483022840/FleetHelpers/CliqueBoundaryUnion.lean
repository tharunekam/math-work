import FleetHelpers.CliqueBoundaryFlags
import FleetHelpers.CliqueResidueLoss

namespace FleetHelpers.CliqueBoundaryUnion

open FleetHelpers.CliqueSwaps FleetHelpers.CliqueSwapLoss FleetHelpers.CliqueBoundaryFlags

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev UnionChoices (F : Finset (Finset V)) (r k : ℕ) :=
  (Q : ↥((Finset.univ : Finset V).powersetCard (k+2))) ×
    (↥(deletionPoints F r Q.val) × ↥(Q.val \ deletionPoints F r Q.val))

theorem deletion_mem {F : Finset (Finset V)} {r : ℕ} {Q : Finset V} {x : V} :
    x ∈ deletionPoints F r Q ↔ x ∈ Q ∧ Full F r (Q.erase x) := by
  classical
  simp [deletionPoints]

private theorem erase_exchange (Q : Finset V) {x y : V}
    (hx : x ∈ Q) (hxy : x ≠ y) :
    insert x ((Q.erase x).erase y) = Q.erase y := by
  ext a
  simp [Finset.mem_insert, Finset.mem_erase] <;> aesop

noncomputable def toUnion {F : Finset (Finset V)} {r k : ℕ} (f : SwapFlag F r k) :
    UnionChoices F r k := by
  classical
  let Q := insert f.outsider f.old
  have hx : f.outsider ∈ Q := Finset.mem_insert_self _ _
  have diff : f.outsider ≠ f.removed := fun h => f.outside (h.symm ▸ f.inside)
  have er : Q.erase f.outsider = f.old := Finset.erase_insert f.outside
  have bad : ¬ Full F r (Q.erase f.removed) := by
    rw [← erase_exchange Q hx diff, er]
    exact f.absent
  refine ⟨⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
    ⟨f.outsider, deletion_mem.mpr ⟨hx, er.symm ▸ f.present⟩⟩,
    ⟨f.removed, Finset.mem_sdiff.mpr ⟨Finset.mem_insert.mpr (Or.inr f.inside), ?_⟩⟩⟩
  · simp [Q, f.outside, f.card_old]
  · intro h
    exact bad (deletion_mem.mp h).2

noncomputable def fromUnion {F : Finset (Finset V)} {r k : ℕ} (w : UnionChoices F r k) :
    SwapFlag F r k := by
  classical
  let Q := w.1.val
  let x := w.2.1.val
  let y := w.2.2.val
  have good : x ∈ deletionPoints F r Q := w.2.1.property
  have hy := Finset.mem_sdiff.mp w.2.2.property
  have hx := (deletion_mem.mp good).1
  have xy : x ≠ y := fun hh => hy.2 (hh ▸ good)
  refine { old := Q.erase x, removed := y, outsider := x, card_old := ?_,
    inside := Finset.mem_erase.mpr ⟨Ne.symm xy, hy.1⟩, outside := by simp,
    present := (deletion_mem.mp good).2, absent := ?_ }
  · rw [Finset.card_erase_of_mem hx]
    have hq : Q.card = k+2 := (Finset.mem_powersetCard.mp w.1.property).2
    omega
  · rw [erase_exchange Q hx xy]
    exact fun hg => hy.2 (deletion_mem.mpr ⟨hy.1, hg⟩)

noncomputable def unionEquiv (F : Finset (Finset V)) (r k : ℕ) :
    SwapFlag F r k ≃ UnionChoices F r k where
  toFun := toUnion
  invFun := fromUnion
  left_inv f := by
    apply SwapFlag.ext <;> simp [toUnion, fromUnion, f.outside]
  right_inv w := by
    rcases w with ⟨⟨Q,hQ⟩, ⟨x,hx⟩, ⟨y,hy⟩⟩
    have h := (deletion_mem.mp hx).1
    simp [fromUnion, toUnion, Finset.insert_erase h]

theorem boundary_by_union (F : Finset (Finset V)) (r k : ℕ) :
    (∑ A : ↥((Finset.univ : Finset V).powersetCard k),
      (FleetHelpers.CliqueDegrees.yes F r A.val).card *
      (FleetHelpers.CliqueDegrees.no F r A.val).card) =
    ∑ Q : ↥((Finset.univ : Finset V).powersetCard (k+2)),
      (deletionPoints F r Q.val).card * (Q.val \ deletionPoints F r Q.val).card := by
  classical
  have eq := Fintype.card_congr (((faceEquiv F r k).symm.trans
    (boundaryEquiv F r k)).trans (unionEquiv F r k))
  simpa [FaceChoices, UnionChoices, Fintype.card_sigma, Fintype.card_prod] using eq

theorem defective_degree {F : Finset (Finset V)} {r : ℕ} {Q : Finset V}
    (bad : ¬ Full F r Q) : (deletionPoints F r Q).card ≤ r := by
  classical
  obtain ⟨e, he, missing⟩ : ∃ e ∈ Q.powersetCard r, e ∉ F := by
    by_contra! h
    apply bad
    intro e he
    exact h e he
  obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp he
  simpa only [size] using Finset.card_le_card (deletionPoints_subset size sub missing)

theorem full_deletion_points {F : Finset (Finset V)} {r : ℕ} {Q : Finset V}
    (full : Full F r Q) : deletionPoints F r Q = Q := by
  ext x
  rw [deletion_mem]
  exact ⟨And.left, fun hx => ⟨hx, full_mono (Finset.erase_subset x Q) full⟩⟩

theorem physical_residue (F : Finset (Finset V)) (r : ℕ) (hr : 0 < r)
    (D : Finset (Finset V)) (bad : ∀ Q ∈ D, ¬ Full F r Q) :
    FleetHelpers.CliqueResidueLoss.cost r (∑ Q ∈ D, (deletionPoints F r Q).card) ≤
    ∑ Q ∈ D, ((deletionPoints F r Q).card : ℤ) * ((r : ℤ) - (deletionPoints F r Q).card) := by
  exact FleetHelpers.CliqueResidueLoss.obstruction_residue D
    (fun Q => (deletionPoints F r Q).card) r hr (fun Q hQ => defective_degree (bad Q hQ))

end FleetHelpers.CliqueBoundaryUnion
