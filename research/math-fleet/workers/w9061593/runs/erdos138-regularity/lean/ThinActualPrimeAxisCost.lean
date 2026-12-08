import ChargeThinOriginalRows
import GenuinePrimeModelOnOneSixthRows

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical

/-- All points in a thin physical fiber along a chosen original coordinate
are charged to the complement in the complete original direction box. -/
theorem thin_actual_prime_axis_cost {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (S : Finset (I → Fin p)) (i : I) (K : ℝ) (kn : 0≤K) :
    let bad := S.filter (fun u => ((physicalPrimeRow S u i).card:ℝ)≤K)
    ((p:ℝ)-K)*(bad.card:ℝ)≤K*((Fintype.card (I → Fin p):ℝ)-(S.card:ℝ)) := by
  classical
  intro bad
  let X := {j : I // j≠i} → Fin p
  let e : (I → Fin p) ≃ X × Fin p := (Equiv.funSplitAt i (Fin p)).trans (Equiv.prodComm _ _)
  let R := S.map e.toEmbedding
  have back (u : I → Fin p) : e u∈R ↔ u∈S := by
    constructor
    · intro mem
      obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp mem
      exact e.injective eq ▸ hw
    · intro mem
      exact Finset.mem_map.mpr ⟨u,mem,rfl⟩
  have updated (u : I → Fin p) (v : Fin p) : e (Function.update u i v)=((e u).1,v) := by
    apply Prod.ext
    · funext j
      exact Function.update_of_ne j.property v u
    · exact Function.update_self _ _ _
  have fibers (u : I → Fin p) : (physicalPrimeRow S u i).card=(originalAnchorRow R (e u).1).card := by
    let f := (ZMod.finEquiv p).toEquiv
    have same : (originalAnchorRow R (e u).1).map f.toEmbedding=physicalPrimeRow S u i := by
      ext y
      constructor
      · intro mem
        obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp mem
        change f v=y at eq
        subst y
        obtain ⟨_,site⟩ := Finset.mem_filter.mp hv
        rw [←updated] at site
        exact Finset.mem_filter.mpr ⟨mem_univ _,by simpa only [f,RingEquiv.symm_apply_apply] using (back _).mp site⟩
      · intro mem
        refine Finset.mem_map.mpr ⟨f.symm y,?_,f.apply_symm_apply y⟩
        apply Finset.mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [←updated]
        exact (back _).mpr (Finset.mem_filter.mp mem).2
    rw [←same,Finset.card_map]
  let C := R.filter (fun z => ((originalAnchorRow R z.1).card:ℝ)≤K)
  have sameBad : bad.map e.toEmbedding=C := by
    ext z
    constructor
    · intro mem
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp mem
      change e u=z at eq
      subst z
      obtain ⟨hs,small⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(back u).mpr hs,by simpa only [fibers u] using small⟩
    · intro mem
      obtain ⟨hz,small⟩ := Finset.mem_filter.mp mem
      obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hz
      change e u=z at eq
      subst z
      exact Finset.mem_map.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,by simpa only [fibers u] using small⟩,rfl⟩
  have counts : C.card=bad.card := by rw [←sameBad,Finset.card_map]
  have ambient : Fintype.card (I → Fin p)=Fintype.card X*p :=
    (Fintype.card_congr e).trans (by rw [Fintype.card_prod,Fintype.card_fin])
  have h : ((p:ℝ)-K)*(C.card:ℝ)≤K*((Fintype.card X:ℝ)*(p:ℝ)-(S.card:ℝ)) := by
    simpa only [C,R,Finset.card_map,Fintype.card_fin] using thin_original_row_cost R K kn
  simpa only [counts,ambient,Nat.cast_mul] using h

end E138Regularity.PhysicalProbeSampling
