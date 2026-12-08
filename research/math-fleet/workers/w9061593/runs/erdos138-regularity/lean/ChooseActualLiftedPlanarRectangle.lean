import SelectOriginalProductPartition
import EntireRebasedRectangleLift
import ComposeOrdinaryAPPartitions
import CoreCompletePartitionTailLengths

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A nonempty positive-density rectangle in the second prime lifts in
its entirety through an actual interior marked position. Its two
physical ordinary strides are exactly d and both side lengths lie in
[K,2K). Every returned local mark is an original surviving site. -/
theorem choose_actual_lifted_planar_rectangle {P W H d K R : ℕ} [NeZero P]
    (dp : 0<d) (kp : 0<K) (fit : W≤P) (vfit : d*K≤H)
    (len : Fin (P/K) → ℕ) (low : ∀ b, K≤len b) (cap : ∀ b, b.val*K+len b≤P)
    (drift : ∀ b (j : Fin (len b)), j.val*d≤R)
    (bij : Function.Bijective (fun z : (b : Fin (P/K)) × Fin (len b) =>
      (d:ZMod P)*((z.1.val*K+z.2.val:ℕ):ZMod P)))
    (S : Finset (Fin W × Fin H)) (inside : ∀ w ∈ S, R≤w.1.val ∧ w.1.val+R<W)
    {δ : ℝ} (positive : 0<δ) (mass : δ*((P*H:ℕ):ℝ)≤S.card) :
    ∃ (b : Fin (P/K)) (M start height : ℕ) (marks : Finset (Fin (len b) × Fin M)),
      K≤len b ∧ len b<2*K ∧ K≤M ∧ M<2*K ∧ marks.Nonempty ∧
      δ*((len b*M:ℕ):ℝ) ≤ marks.card ∧
      (∀ j : Fin (len b), start+j.val*d<W ∧
        ((d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)).val=start+j.val*d) ∧
      (∀ k : Fin M, height+k.val*d<H) ∧
      ∀ z ∈ marks, ∃ w ∈ S, w.1.val=start+z.1.val*d ∧ w.2.val=height+z.2.val*d := by
  classical
  let x (b : Fin (P/K)) (j : Fin (len b)) := (d:ZMod P)*((b.val*K+j.val:ℕ):ZMod P)
  let embed (w : Fin W × Fin H) : ZMod P × Fin H := ((w.1.val:ZMod P),w.2)
  have rep (w : Fin W) : ((w.val:ZMod P)).val=w.val := ZMod.val_natCast_of_lt (w.isLt.trans_le fit)
  have embInj : Function.Injective embed := by
    intro u v eq
    exact Prod.ext (Fin.ext ((rep u.1).symm.trans ((congrArg ZMod.val (congrArg Prod.fst eq)).trans (rep v.1))))
      (congrArg (fun z : ZMod P × Fin H => z.2) eq)
  let T := S.image embed
  have size : T.card=S.card := card_image_of_injective _ embInj
  have transformed : δ*((Fintype.card (ZMod P)*Fintype.card (Fin H):ℕ):ℝ)≤T.card := by
    simpa only [ZMod.card,Fintype.card_fin,size] using mass
  have hpos : 0<H := (Nat.mul_pos dp kp).trans_le vfit
  obtain ⟨V,vshape⟩ := exists_ordinary_ap_partition dp kp vfit
  obtain ⟨seedB,_⟩ := bij.surjective 0
  let _ : Nonempty (Fin (P/K)) := ⟨seedB.1⟩
  let _ : Nonempty V.Label := ⟨(V.index.symm ⟨0,hpos⟩).1⟩
  obtain ⟨b,v,nonempty,dense⟩ := select_original_product_partition len V.length
    (fun b => kp.trans_le (low b)) (fun v => kp.trans_le (vshape v).2.1)
    x (fun v k => V.index ⟨v,k⟩) bij V.index.bijective T positive transformed
  let marks := univ.filter (fun z : Fin (len b) × Fin (V.length v) => (x b z.1,V.index ⟨v,z.2⟩) ∈ T)
  have fromOriginal (z : Fin (len b) × Fin (V.length v)) (hz : z ∈ marks) :
      ∃ w ∈ S, w.1.val=(x b z.1).val ∧ w.2=V.index ⟨v,z.2⟩ := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp (mem_filter.mp hz).2
    exact ⟨w,hw,(rep w.1).symm.trans (congrArg ZMod.val (congrArg Prod.fst eq)),congrArg (fun z : ZMod P × Fin H => z.2) eq⟩
  have kept : marks.Nonempty := by
    obtain ⟨w,hw⟩ := nonempty
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩⟩
  have weight : δ*((len b*V.length v:ℕ):ℝ) ≤ marks.card := by
    convert dense using 1
    congr 1
    ext w
    simp [marks]
  obtain ⟨seed,hs⟩ := kept
  obtain ⟨w,hw,atX,_⟩ := fromOriginal seed hs
  let a := (d:ZMod P)*((b.val*K:ℕ):ZMod P)
  have form (j : Fin (len b)) : x b j=a+(d:ZMod P)*(j.val:ZMod P) := by
    dsimp only [x,a]
    push_cast
    ring
  obtain ⟨start,_,lift⟩ := lift_entire_child_from_interior a seed.1 fit (drift b)
    (by rw [←form,←atX]; exact (inside w hw).1)
    (by rw [←form,←atX]; exact (inside w hw).2)
  have upper := (core_complete_partition_tail_lengths kp (fun z : ℕ => (d:ZMod P)*(z:ZMod P))
    len low cap (fun _ _ eq => bij.injective eq) b).2
  have vertical (j : Fin (V.length v)) : (V.index ⟨v,j⟩).val=V.start v+j.val*d := by
    rw [V.value v j,(vshape v).1]
  refine ⟨b,V.length v,start,V.start v,marks,low b,upper,(vshape v).2.1,(vshape v).2.2,
    kept,weight,?_,?_,?_⟩
  · intro j
    exact ⟨(lift j).1,(congrArg ZMod.val (form j)).trans (lift j).2⟩
  · intro k
    rw [←vertical k]
    exact (V.index ⟨v,k⟩).isLt
  · intro z hz
    obtain ⟨w,hw,hx,hy⟩ := fromOriginal z hz
    exact ⟨w,hw,hx.trans ((congrArg ZMod.val (form z.1)).trans (lift z.1).2),
      (congrArg Fin.val hy).trans (vertical z.2)⟩

end E138Regularity.PhysicalProbeSampling
