import W57InteriorTranslations
import W57ClearDiameter
import W57StrictBallHull

open Set Metric
open scoped Classical
namespace W57.OriginalDiameterCore
open W57.ActiveConnectivity

/-- A placement with a horizontal diameter-spanning unit path has an arbitrarily
small componentwise translation, fixing the original spanning unit component, after
which every diameter pair is internal to that component. -/
theorem clear_other_components {ι : Type*} [Fintype ι] (P : ι → ℂ) {D : ℝ}
    (hD : 0<D) (hsep : ∀ i j, i≠j → 1≤dist (P i) (P j))
    (hw : ∀ i j, dist (P i) (P j)≤D)
    {a d : ι} (ha : P a=0) (hd : P d=(D:ℂ)) (had : UnitReach P a d) :
    ∃ V : ι → ℂ, (∀ i j, UnitReach P i j → V i=V j) ∧
      (∀ i, V i=0 ↔ UnitReach P a i) ∧
      ∀ ε : ℝ, 0<ε → ∃ t : ℝ, 0<t ∧ t<ε ∧
        (∀ i j, i≠j → 1≤dist (P i+t • V i) (P j+t • V j)) ∧
        (∀ i j, dist (P i+t • V i) (P j+t • V j)≤D) ∧
        (∀ i j, dist (P i+t • V i) (P j+t • V j)=D → UnitReach P a i ∧ UnitReach P a j) := by
  classical
  have distinct : P a ≠ P d := by rw [ha,hd]; exact (Complex.ofReal_ne_zero.mpr hD.ne').symm
  have hdist : dist (P a) (P d)=D := by
    rw [ha,hd,dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
  have wide : ∀ x∈Set.range P, ∀ y∈Set.range P, dist x y≤D := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact hw i j
  obtain ⟨K,hsub,hk,hs,_,_,width⟩ := W57.StrictBallHull.exists_strict_container
    wide (Set.mem_range_self a) (Set.mem_range_self d) distinct hdist
  have site (i : ι) : P i∈K := hsub (Set.mem_range_self i)
  have zeroK : (0:ℂ)∈K := ha ▸ site a
  have DK : (D:ℂ)∈K := hd ▸ site d
  have inj : Function.Injective P := by
    intro i j he; by_contra hn
    have h := hsep i j hn
    rw [he,dist_self] at h; linarith
  let comp (i : ι) := Finset.univ.filter (fun j => UnitReach P i j)
  have mem (i j : ι) : j∈comp i ↔ UnitReach P i j := by simp [comp]
  have same {i j : ι} (h : UnitReach P i j) : comp i=comp j := by
    ext k
    rw [mem,mem]
    exact ⟨fun g => h.reverse.trans g,fun g => h.trans g⟩
  obtain ⟨F,hf,hfend⟩ := List.exists_isChain_cons_of_relationReflTransGen had
  have from_a : ∀ i∈a::F, UnitReach P a i :=
    hf.induction (UnitReach P a) (a::F) (fun _ _ h h' => h'.tail h) (fun _ => .refl)
  have translate (C : Finset ι) : ∃ s : ℝ,
      (C=comp a → s=0) ∧ (∀ i, C=comp i → ¬ UnitReach P a i → s≠0) ∧
      ∀ i, C=comp i → P i+s • Complex.I∈K := by
    by_cases h : ∃ w, C=comp w ∧ ¬UnitReach P a w
    · obtain ⟨w,rfl,hw'⟩ := h
      have no (i) (hi : i∈comp w) (h' : UnitReach P a i) : False :=
        hw' (h'.trans ((mem w i).mp hi).reverse)
      have hn0 (i : ι) (hi : i∈comp w) (h' : P i=0) : False := by
        apply no i hi
        simpa only [inj (h'.trans ha.symm)] using (Relation.ReflTransGen.refl : UnitReach P a a)
      have hnD (i : ι) (hi : i∈comp w) (h' : P i=(D:ℂ)) : False := by
        apply no i hi
        simpa only [inj (h'.trans hd.symm)] using had
      have visits (b : ι) (hb : b∈comp w) (e : ι) (he : e∈comp w) :
          ∃ M : List ι, (∀ i∈b::M, i∈comp w) ∧
            (b::M).IsChain (fun i j => dist (P i) (P j)=1) ∧ (b::M).getLast (by simp)=e := by
        obtain ⟨M,hm,hend⟩ := List.exists_isChain_cons_of_relationReflTransGen
          (((mem w b).mp hb).reverse.trans ((mem w e).mp he))
        refine ⟨M,?_,hm,hend⟩
        intro i hi
        exact (mem w i).mpr (hm.induction (UnitReach P w) (b::M) (fun _ _ h g => g.tail h)
          (fun _ => (mem w b).mp hb) i hi)
      obtain ⟨s,hsn,sinside⟩ := W57.InteriorTranslations.exists_interior_shift hk hs hD zeroK DK
        width P (comp w) ⟨w,(mem w w).mpr .refl⟩ site hn0 hnD ha hd F hf hfend
        (fun i hi j hj => hsep i j (fun e => no j hj (e ▸ from_a i hi))) visits
      refine ⟨s,?_,fun _ _ _ => hsn,?_⟩
      · intro hc
        exact (hw' ((mem a w).mp (by rw [← hc]; exact (mem w w).mpr .refl))).elim
      · intro i hc
        exact interior_subset (sinside i (by rw [hc]; exact (mem i i).mpr .refl))
    · refine ⟨0,fun _ => rfl,?_,?_⟩
      · intro i hc hn; exact (h ⟨i,hc,hn⟩).elim
      · intro i _; simpa using site i
  choose shift c0 cnz cfit using translate
  let V (i : ι) := shift (comp i) • Complex.I
  have vcomp (i j : ι) (h : UnitReach P i j) : V i=V j := by simp only [V,same h]
  have v0 (i : ι) : V i=0 ↔ UnitReach P a i := by
    constructor
    · intro h
      by_contra hn
      have hn' := cnz (comp i) i rfl hn
      exact (smul_ne_zero hn' Complex.I_ne_zero) h
    · intro h
      simp only [V,c0 (comp i) (same h).symm,zero_smul]
  refine ⟨V,vcomp,v0,?_⟩
  intro ε hε
  obtain ⟨t,ht,hte,sep,_,shrink,fit⟩ := W57.ClearDiameter.simultaneous hD hs width P V site
    (fun i => cfit (comp i) i rfl) hsep (fun i j h => vcomp i j (.single h)) ε hε
  refine ⟨t,ht,hte,sep,fun i j => width _ (fit i) _ (fit j),?_⟩
  intro i j hdij
  constructor
  · apply (v0 i).mp
    by_contra hn
    exact (shrink i hn j).ne hdij
  · apply (v0 j).mp
    by_contra hn
    exact (shrink j hn i).ne ((dist_comm _ _).trans hdij)

#print axioms clear_other_components
end W57.OriginalDiameterCore
