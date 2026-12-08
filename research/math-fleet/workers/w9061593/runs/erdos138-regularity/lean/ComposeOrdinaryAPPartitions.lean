import CoreDisjointFrozenRowCover
import Mathlib

namespace E138Regularity.Higher

/-- A finite partition of the original ordinary interval with the physical
start and stride of each cell recorded in its indexing equivalence. -/
structure OrdinaryAPPartition (N : ℕ) where
  Label : Type
  finite : Fintype Label
  start : Label → ℕ
  stride : Label → ℕ
  length : Label → ℕ
  index : ((i : Label) × Fin (length i)) ≃ Fin N
  value : ∀ i t, (index ⟨i,t⟩).val=start i+t.val*stride i

attribute [instance] OrdinaryAPPartition.finite

/-- Positive cell widths turn the verified original grid into the finite
index family used by the marked-density and Fourier arguments. -/
noncomputable def OrdinaryAPPartition.ofCore {N : ℕ}
    (R : E138Regularity.PhysicalProbeSampling.CorePhysicalGrid N) (positive : ∀ c, 0<R.length c) :
    OrdinaryAPPartition N := by
  let pick (c : R.Cell) := R.put ⟨c,⟨0,positive c⟩⟩
  have inj : Function.Injective pick := by
    intro i j eq
    have e : (⟨i,⟨0,positive i⟩⟩ : (c : R.Cell) × Fin (R.length c))=⟨j,⟨0,positive j⟩⟩ :=
      (R.get_put _).symm.trans ((congrArg R.get eq).trans (R.get_put _))
    exact congrArg Sigma.fst e
  exact { Label := R.Cell, finite := Fintype.ofInjective pick inj, start := R.start,
          stride := R.stride, length := R.length,
          index := { toFun := R.put, invFun := R.get, left_inv := R.get_put, right_inv := R.put_get },
          value := R.value }

/-- A prescribed residue step partitions all sites, absorbing the final
short tails into the last block of their respective residue classes. -/
theorem exists_ordinary_ap_partition {N q J : ℕ} (qp : 0<q) (jp : 0<J) (room : q*J≤N) :
    ∃ P : OrdinaryAPPartition N, ∀ i, P.stride i=q ∧ J≤P.length i ∧ P.length i<2*J := by
  classical
  obtain ⟨len,shape,inside,inj,onto⟩ := E138Regularity.PhysicalProbeSampling.core_inherited_residue_partition N q J qp jp room
  let chain (e : Fin q) := N/q+(if e.val<N%q then 1 else 0)
  let I := (e : Fin q) × Fin (chain e/J)
  let size (i : I) := len i.1 i.2
  let key : ((i : I) × Fin (size i)) ≃
      ((e : Fin q) × ((j : Fin (chain e/J)) × Fin (len e j))) :=
    Equiv.sigmaAssoc (fun e j => Fin (len e j))
  let position := fun z : (i : I) × Fin (size i) =>
    (⟨(key z).1.val+q*((key z).2.1.val*J+(key z).2.2.val),inside (key z)⟩ : Fin N)
  have bij : Function.Bijective position := by
    constructor
    · intro a b h
      exact key.injective (inj _ _ (congrArg Fin.val h))
    · intro t
      obtain ⟨z,h⟩ := onto t.val t.isLt
      refine ⟨key.symm z,Fin.ext ?_⟩
      change (key (key.symm z)).1.val + q*((key (key.symm z)).2.1.val*J+(key (key.symm z)).2.2.val)=t.val
      rw [key.apply_symm_apply]
      exact h
  let P : OrdinaryAPPartition N :=
    { Label := I, finite := inferInstance, length := size, stride := fun _ => q,
      start := fun i => i.1.val+q*(i.2.val*J), index := Equiv.ofBijective position bij,
      value := by
        rintro ⟨e,j⟩ t
        change e.val+q*(j.val*J+t.val)=e.val+q*(j.val*J)+t.val*q
        ring }
  exact ⟨P,fun i => ⟨rfl,(shape i.1 i.2).1,(shape i.1 i.2).2⟩⟩

/-- Refining each cell separately still gives a bijection to the original
interval. Physical strides multiply and physical origins compose. -/
noncomputable def OrdinaryAPPartition.refine {N : ℕ} (P : OrdinaryAPPartition N)
    (S : ∀ i, OrdinaryAPPartition (P.length i)) : OrdinaryAPPartition N where
  Label := (i : P.Label) × (S i).Label
  finite := inferInstance
  start := fun i => P.start i.1+(S i.1).start i.2*P.stride i.1
  stride := fun i => (S i.1).stride i.2*P.stride i.1
  length := fun i => (S i.1).length i.2
  index := (Equiv.sigmaAssoc (fun i j => Fin ((S i).length j))).trans
    ((Equiv.sigmaCongrRight fun i => (S i).index).trans P.index)
  value := by
    rintro ⟨i,j⟩ t
    change (P.index ⟨i,(S i).index ⟨j,t⟩⟩).val=_
    rw [P.value i,(S i).value j]
    ring

end E138Regularity.Higher
