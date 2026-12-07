import BareOddRare
import OddSimilarity

namespace Erdos132.BareOddCanonical

open OddGridAxis PhysicalOddSpokes OddGridSpectrum MarkedCoreTransfer OddPlaneTransport
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable def polygon (q : ℕ) : Finset Plane := model (grid q)

theorem repeat_arc {q : ℕ} (pos : 0<q) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    {d : ℝ} (hd : d∈spectrum (polygon q)) : q≤(arcs (polygon q) d).card := by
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
  have stable (i : Fin q) {z : ℂ} (h : z∈grid q) :
      e (ζ^(i:ℕ)*z)∈polygon q := by
    apply Finset.mem_image_of_mem
    apply (mem_grid pos).mpr
    rw [mul_pow,←pow_mul,Nat.mul_comm (i:ℕ) q,pow_mul,hz.pow_eq_one,one_pow,
      (mem_grid pos).mp h,one_mul]
  have incl : Finset.univ.image f⊆arcs (polygon q) d := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have unequal := e.injective.ne (fun h => diff (mul_left_cancel₀ (pow_ne_zero _ zn) h))
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨stable i hx,stable i hy,unequal⟩,?_⟩
    change dist (e (ζ^(i:ℕ)*x)) (e (ζ^(i:ℕ)*y))=d
    rw [e.dist_map,dist_eq_norm,←mul_sub,norm_mul,norm_pow,norm,one_pow,one_mul,←dist_eq_norm,old]
  have bound := Finset.card_le_card incl
  simpa [Finset.card_image_of_injective _ inject] using bound


theorem decode {q : ℕ} {S : Finset Plane} (sub : polygon q⊆S) : grid q⊆complexSites S := by
  intro z hz
  have ez := sub (Finset.mem_image_of_mem e hz)
  exact Finset.mem_image.mpr ⟨e z,ez,e.symm_apply_apply z⟩

theorem capped {m : ℕ} (large : 7≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (cap : (spectrum (model A)).card+5≤3*m) :
    2≤(rareDistances (model A)).card := by
  have bound : (palette A).card≤(spectrum (model A)).card := by rw [spectrum_image];exact Finset.card_image_le
  exact (BareOddRare.capped large hz sub (by omega)).trans (rare_bound A)

/-- A full regular odd polygon suffices. The circumcenter can be absent. -/
theorem canonical {m : ℕ} (large : 7≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {S : Finset Plane} (sub : polygon (2*m+1)⊆S) (endpoint : S.card+8≤6*m) :
    2≤(rareDistances S).card := by
  classical
  let q := 2*m+1
  have pos : 0<q := by dsimp [q];omega
  have size : (grid q).card=q := hz.card_nthRootsFinset
  have n := Finset.card_le_card (decode sub)
  have recard := model_count (complexSites S)
  rw [model_inverse] at recard
  have two : 2≤S.card := by change (grid q).card≤(complexSites S).card at n;dsimp [q] at size;omega
  apply OddExtendedRange.interval (limit:=3*m-5) (population:=2*q+1) sub two (by omega) (by dsimp [q];omega)
  · intro d hd
    have lower := repeat_arc pos hz hd
    change 2≤(arcs (polygon q) d).card/2
    dsimp [q] at lower ⊢
    omega
  · intro small
    have sm : (spectrum (model (complexSites S))).card+5≤3*m := by rw [model_inverse];omega
    simpa [model_inverse] using capped large hz (decode sub) sm
  · intro T keep cap
    have sp : (palette (complexSites T)).card≤(spectrum T).card := by
      rw [spectrum_image,model_inverse]
      exact Finset.card_image_le
    have capacity := (BareOddGeometry.geometry large hz (decode keep) (by omega)).2
    have eq := model_count (complexSites T)
    rw [model_inverse] at eq
    dsimp [q]
    omega

theorem similarity {m : ℕ} (large : 7≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    (S : Finset Plane) (f : Plane→Plane) (inj : Function.Injective f) {c : ℝ} (pos : 0<c)
    (length : ∀x y,dist (f x) (f y)=c*dist x y) (contains : polygon (2*m+1)⊆S.image f)
    (endpoint : S.card+8≤6*m) : 2≤(rareDistances S).card := by
  have size := Finset.card_image_of_injective S inj
  exact (canonical large hz contains (by omega)).trans (OddSimilarity.pullback S f inj pos length)

#print axioms repeat_arc
#print axioms capped
#print axioms canonical
#print axioms similarity

end Erdos132.BareOddCanonical
