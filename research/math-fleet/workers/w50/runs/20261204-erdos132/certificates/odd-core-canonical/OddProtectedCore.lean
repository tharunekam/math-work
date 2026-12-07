import OddPlaneTransport
import OddExtendedRange

namespace Erdos132.OddProtectedCore

open OddGridAxis PhysicalOddSpokes OddGridSpectrum OddPrimaryGeometry MarkedCoreTransfer OddPlaneTransport
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable def marked (q : ℕ) : Finset Plane := model (insert 0 (grid q))

theorem repeat_arc {q : ℕ} (pos : 0<q) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    {d : ℝ} (hd : d∈spectrum (marked q)) : q≤(arcs (marked q) d).card := by
  classical
  obtain ⟨⟨v,w⟩,off,eq⟩ := Finset.mem_image.mp hd
  obtain ⟨va,wa,ne⟩ := Finset.mem_offDiag.mp off
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp va
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp wa
  have diff : x≠y := fun h => ne (congrArg e h)
  have old : dist x y=d := (e.dist_map x y).symm.trans eq
  have norm := unit_of_root pos.ne' hz.pow_eq_one
  have zn := nonzero_of_unit norm
  let f (i : Fin q) := (e (ζ^(i:ℕ)*x),e (ζ^(i:ℕ)*y))
  have inject : Function.Injective f := by
    intro i j he
    have identical : ζ^(i:ℕ)=ζ^(j:ℕ) := by
      by_cases xn : x=0
      · have yn : y≠0 := fun yz => diff (xn.trans yz.symm)
        exact mul_right_cancel₀ yn (e.injective (congrArg Prod.snd he))
      · exact mul_right_cancel₀ xn (e.injective (congrArg Prod.fst he))
    exact Fin.ext (hz.pow_inj i.isLt j.isLt identical)
  have stable (i : Fin q) {z : ℂ} (h : z∈insert 0 (grid q)) :
      e (ζ^(i:ℕ)*z)∈marked q := by
    apply Finset.mem_image_of_mem
    rcases Finset.mem_insert.mp h with zero|g
    · simp [zero]
    · apply Finset.mem_insert_of_mem
      apply (mem_grid pos).mpr
      rw [mul_pow,←pow_mul,Nat.mul_comm (i:ℕ) q,pow_mul,hz.pow_eq_one,one_pow,
        (mem_grid pos).mp g,one_mul]
  have incl : Finset.univ.image f⊆arcs (marked q) d := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have unequal := e.injective.ne (fun h => diff (mul_left_cancel₀ (pow_ne_zero _ zn) h))
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨stable i hx,stable i hy,unequal⟩,?_⟩
    change dist (e (ζ^(i:ℕ)*x)) (e (ζ^(i:ℕ)*y))=d
    rw [e.dist_map,dist_eq_norm,←mul_sub,norm_mul,norm_pow,norm,one_pow,one_mul,←dist_eq_norm,old]
  have bound := Finset.card_le_card incl
  simpa [Finset.card_image_of_injective _ inject] using bound

theorem decode {q : ℕ} {S : Finset Plane} (sub : marked q⊆S) :
    grid q⊆complexSites S ∧ (0:ℂ)∈complexSites S := by
  have lift {z : ℂ} (h : z∈insert 0 (grid q)) : z∈complexSites S := by
    have ez := sub (Finset.mem_image_of_mem e h)
    exact Finset.mem_image.mpr ⟨e z,ez,e.symm_apply_apply z⟩
  exact ⟨fun _ h => lift (Finset.mem_insert_of_mem h),lift (Finset.mem_insert_self _ _)⟩

/-- The canonical physical rare-distance conclusion on every extension
of the marked normalized polygon through 3q-13 sites, with q odd and q≥17. -/
theorem canonical {m : ℕ} (large : 8≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {S : Finset Plane} (sub : marked (2*m+1)⊆S) (endpoint : S.card+10≤6*m) :
    2≤(rareDistances S).card := by
  classical
  let q := 2*m+1
  have pos : 0<q := by dsimp [q];omega
  have size : (grid q).card=q := hz.card_nthRootsFinset
  have inside := (decode sub).1
  have n := Finset.card_le_card inside
  have recard := model_count (complexSites S)
  rw [model_inverse] at recard
  have two : 2≤S.card := by change (grid q).card≤(complexSites S).card at n;dsimp [q] at size;omega
  apply OddExtendedRange.odd_interval large sub two endpoint
  · intro d hd
    have lower := repeat_arc pos hz hd
    change 2≤(arcs (marked q) d).card/2
    dsimp [q] at lower ⊢
    omega
  · intro small
    obtain ⟨ig,c⟩ := decode sub
    have sm : (spectrum (model (complexSites S))).card+6≤3*m := by rwa [model_inverse]
    simpa [model_inverse] using OddPlaneTransport.capped large hz ig c sm
  · intro T keep cap
    obtain ⟨ig,c⟩ := decode keep
    have sp : (palette (complexSites T)).card≤(spectrum T).card := by
      rw [spectrum_image,model_inverse]
      exact Finset.card_image_le
    have capacity := (geometry large hz ig c (by omega)).2
    have eq := model_count (complexSites T)
    rw [model_inverse] at eq
    omega

#print axioms repeat_arc
#print axioms canonical

end Erdos132.OddProtectedCore
