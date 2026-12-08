import CubicInverseCore

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- Three kinds of Freiman charts can have different domains and different
vector codomains. One physical step straightens each chart on *every*
translate of its own domain, so the three translations remain independent. -/
theorem shared_freiman_step_all_translates {p:ℕ} [Fact p.Prime]
    {I:Type*} [Fintype I] {H:I→Type*} [∀ i,AddCommGroup (H i)]
    (A:I→Finset (ZMod p)) (non:∀ i,(A i).Nonempty)
    (F:∀ i,ZMod p→H i) (laws:∀ i,IsAddFreimanHom 6 (A i:Set (ZMod p)) Set.univ (F i))
    (r:I→ℕ) (rpos:∀ i,1≤r i) (dense:∀ i,1≤density (A i)*(4:ℝ)^(r i)) :
    ∃ (sets:I→Finset (AddChar (ZMod p) ℂ)) (joint:Finset (AddChar (ZMod p) ℂ)),
      (∀ i,(sets i).card≤⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2:ℕ):ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      joint.card≤∑ i,(sets i).card ∧
      ∀ m L:ℕ, 0 < m → (m+1)^(2*joint.card)<p →
        (∀ i,2*(L:ℝ)*(4/(m:ℝ))≤density (A i)/(8*max 1 ((sets i).card:ℝ))) →
        ∃ (q:ZMod p) (slope:∀ i,H i), q≠0 ∧
          ∀ i (a:ZMod p), ∃ b:H i, ∀ j<L, a+j • q∈A i →
            F i (a+j • q)=b+j • slope i := by
  classical
  choose sets ψ rank zero add diff using (fun i=>
    freiman_dyadic_bohr_extension (A i) (non i) (F i) (laws i) (r i) (rpos i) (dense i))
  let joint := (univ:Finset I).biUnion sets
  have count : joint.card≤∑ i,(sets i).card := Finset.card_biUnion_le
  refine ⟨sets,joint,rank,count,?_⟩
  intro m L hm size scale
  obtain ⟨q,hq,nz⟩ := exists_nonzero_complexBohr joint m hm (by simpa only [ZMod.card] using size)
  have small (i:I) : q∈complexBohr (sets i) (4/(m:ℝ)) := by
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro χ hχ
    exact (Finset.mem_filter.mp hq).2 χ (Finset.mem_biUnion.mpr ⟨i,mem_univ _,hχ⟩)
  refine ⟨q,fun i=>ψ i q,nz,?_⟩
  intro i a
  exact affine_on_translated_intersection (A i:Set (ZMod p)) (F i) (ψ i) (diff i) q L
    (locally_additive_differences_on_progression (sets i) _ _ (by positivity)
      (ψ i) (zero i) (add i) q (small i) L (scale i)) a

end E138Regularity.Higher