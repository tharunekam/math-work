import OriginalPhysicalSpatialBox
import DenseGenuineOriginalHeightFibers

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- Project an actual spatial box to its first two axes. Every selected
plane point retains a full positive proportion of its original third
axis, even for a completely correlated three-dimensional marked set. -/
theorem original_spatial_box_heavy_projection {p B : ℕ} [Fact p.Prime]
    {A : Set (Fin 3 → ZMod p)} {d : ℝ} (C : OriginalPhysicalSpatialBox p B A d) (dp : 0<d) :
    ∃ (T : Finset (Fin (C.len 0) × Fin (C.len 1)))
      (U : (Fin (C.len 0) × Fin (C.len 1)) → Finset (Fin (C.len 2))),
      d/2*((C.len 0*C.len 1:ℕ):ℝ)≤T.card ∧
      (∀ z ∈ T, d/2*(C.len 2:ℝ)≤(U z).card) ∧
      ∀ z ∈ T, ∀ k ∈ U z,
        (![C.base 0+z.1.val • C.step,C.base 1+z.2.val • C.step,C.base 2+k.val • C.step] : Fin 3 → ZMod p) ∈ A := by
  classical
  let e := (originalSpatialTripleEquiv C.len).symm
  letI : Nonempty (Fin (C.len 2)) := ⟨⟨0,C.positive.trans_le (C.shape 2).1⟩⟩
  obtain ⟨T,mass,high⟩ := dense_genuine_original_height_fibers e C.marks dp C.mass
  refine ⟨T,frequencyFiber e C.marks,by simpa only [Fintype.card_prod,Fintype.card_fin] using mass,
    fun z hz => by simpa only [Fintype.card_fin] using high z hz,?_⟩
  intro z hz k hk
  have hit : e (z,k) ∈ C.marks := (mem_filter.mp hk).2
  have valid := C.actual (e (z,k)) hit
  have eq : (fun i => C.base i+(e (z,k) i).val • C.step)=
      (![C.base 0+z.1.val • C.step,C.base 1+z.2.val • C.step,C.base 2+k.val • C.step] : Fin 3 → ZMod p) := by
    funext i
    fin_cases i <;> rfl
  rwa [eq] at valid

/-- Package ordinary rectangular indices as the actual marked spatial
box. Its true points may form an arbitrary subset of the three axes. -/
theorem spatial_box_of_original_triples {p B K w h l : ℕ} [Fact p.Prime] (kp : 0<K) (wide : B≤K)
    (xs : K≤w ∧ w<2*K) (ys : K≤h ∧ h<2*K) (zs : K≤l ∧ l<2*K)
    (a b c q : ZMod p) (nz : q≠0) (drift : 48*(q.val*K)≤p)
    (S : Finset ((Fin w × Fin h) × Fin l)) {d : ℝ} (mass : d*(((w*h)*l:ℕ):ℝ)≤S.card)
    (A : Set (Fin 3 → ZMod p))
    (inside : ∀ u ∈ S, (![a+u.1.1.val • q,b+u.1.2.val • q,c+u.2.val • q] : Fin 3 → ZMod p) ∈ A) :
    Nonempty (OriginalPhysicalSpatialBox p B A d) := by
  classical
  let L : Fin 3 → ℕ := ![w,h,l]
  let e := originalSpatialTripleEquiv L
  let U := S.map e.symm.toEmbedding
  refine ⟨{ K := K, positive := kp, width := wide, len := L, base := ![a,b,c], step := q,
    nonzero := nz, drift := drift, marks := U, shape := ?_, mass := ?_, actual := ?_ }⟩
  · intro i
    fin_cases i
    · exact xs
    · exact ys
    · exact zs
  · have volume : Fintype.card ((i : Fin 3) → Fin (L i))=(w*h)*l := by
      exact (Fintype.card_congr e).trans (by simp [L,Fintype.card_prod])
    simpa only [volume,U,card_map] using mass
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    convert inside v hv using 2
    funext i
    fin_cases i <;> rfl

end E138Regularity.PhysicalProbeSampling
