import Regular14Rows

namespace Erdos132.RegularFourteenDoubleRing

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts
open RegularFourteenPinSound RegularFourteenRows
open scoped Classical

noncomputable def scaledOld (b : ℝ) := O.image (fun u => u*b^2)

private theorem lengths_nonzero : ∀i : Fin 7,(old i.val).norm≠0 := by decide +kernel

private theorem old_nz (i : Fin 7) : oldLength i.val≠0 :=
  value_ne_of_norm generator_cubic (lengths_nonzero i)

theorem internal_overlap (b : ℝ) (nu : b^2≠1) : (O∩scaledOld b).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨oa,sb⟩ := Finset.mem_inter.mp hx
  obtain ⟨oc,sd⟩ := Finset.mem_inter.mp hy
  obtain ⟨i,_,ie⟩ := Finset.mem_image.mp oa
  obtain ⟨u,_,ue⟩ := Finset.mem_image.mp oc
  obtain ⟨v,hv,ve⟩ := Finset.mem_image.mp sb
  obtain ⟨w,hw,we⟩ := Finset.mem_image.mp sd
  obtain ⟨j,_,je⟩ := Finset.mem_image.mp hv
  obtain ⟨k,_,ke⟩ := Finset.mem_image.mp hw
  have ij : oldLength i.val=oldLength j.val*b^2 := by rw [ie,je,ve]
  have uk : oldLength u.val=oldLength k.val*b^2 := by rw [ue,ke,we]
  have test := distinct_ratios i j
  unfold ratioOnlyOnce at test
  rcases of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp test u.val (List.mem_range.mpr u.isLt)) k.val (List.mem_range.mpr k.isLt)) with a|a|a|a
  · rw [a] at ij
    exact False.elim (nu (mul_left_cancel₀ (old_nz j)
      (show oldLength j.val*b^2=oldLength j.val*1 by simpa using ij.symm)))
  · rw [a] at uk
    exact False.elim (nu (mul_left_cancel₀ (old_nz k)
      (show oldLength k.val*b^2=oldLength k.val*1 by simpa using uk.symm)))
  · exact ie.symm.trans ((congrArg oldLength a.1).trans ue)
  · apply False.elim
    apply value_ne_of_norm generator_cubic a
    simp only [value_sub,value_mul generator_cubic]
    change oldLength i.val*oldLength k.val-oldLength j.val*oldLength u.val=0
    rw [ij,uk]
    ring

theorem secondary_overlap (v : Bool) (b : ℝ) (bn : b≠0) (nu : b^2≠1) :
    (P v b∩scaledOld b).card≤if v then 1 else 2 := by
  classical
  let S := P v b∩scaledOld b
  let f := fun x : ℝ => x*(b⁻¹)^2
  have nz : (b⁻¹)^2≠0 := pow_ne_zero _ (inv_ne_zero bn)
  have inj : Function.Injective f := fun _ _ e => mul_right_cancel₀ nz e
  have more : S.image f⊆P v b⁻¹∩O := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨pw,ow⟩ := Finset.mem_inter.mp hw
    obtain ⟨i,_,ie⟩ := Finset.mem_image.mp pw
    obtain ⟨d,hd,de⟩ := Finset.mem_image.mp ow
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩,?_⟩
    · rw [←ie]
      unfold spokeLength
      dsimp [f]
      field_simp [bn] <;> ring
    · have eq : f w=d := by rw [←de];dsimp [f];field_simp [bn]
      exact eq.symm ▸ hd
  have ni : (b⁻¹)^2≠1 := by simpa only [inv_pow,inv_eq_one] using nu
  have bound := (Finset.card_le_card more).trans (overlap v ni)
  rwa [Finset.card_image_of_injective _ inj] at bound

theorem three_budget {α : Type*} [DecidableEq α] (U V W D : Finset α)
    (u : U⊆D) (v : V⊆D) (w : W⊆D) :
    U.card+V.card+W.card≤D.card+(U∩V).card+(U∩W).card+(V∩W).card := by
  have c1 := Finset.card_union_add_card_inter U V
  have c2 := Finset.card_union_add_card_inter (U∪V) W
  have cut : (U∪V)∩W⊆(U∩W)∪(V∩W) := by
    intro x hx
    obtain ⟨uv,wx⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp uv with ux|vx
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ux,wx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨vx,wx⟩)
  have e := (Finset.card_le_card cut).trans (Finset.card_union_le _ _)
  have f := Finset.card_le_card (Finset.union_subset (Finset.union_subset u v) w)
  omega

/-- Full distinct-radius fourteen-gons with a common symmetry axis have
at least sixteen different squared distances, before adding their center. -/
theorem sixteen (D : Finset ℝ) (v : Bool) (b : ℝ) (bn : b≠0) (nu : b^2≠1)
    (o : O⊆D) (p : P v b⊆D) (s : scaledOld b⊆D) : 16≤D.card := by
  have so : (scaledOld b).card=7 := by
    unfold scaledOld
    rw [Finset.card_image_of_injective _ (fun _ _ e => mul_right_cancel₀ (pow_ne_zero 2 bn) e),oCard]
  have op := pCard v bn
  have a := overlap v nu
  have c := secondary_overlap v b bn nu
  have f := internal_overlap b nu
  have d := three_budget (P v b) O (scaledOld b) D p o s
  rw [oCard,so] at d
  cases v <;> simp at op a c <;> omega

/-- Two nonunit observer rows must share at least five of their entries
in every fourteen-label configuration containing the primary seven. -/
theorem collide (D : Finset ℝ) (v w : Bool) (b c : ℝ)
    (bn : b≠0) (cn : c≠0) (bu : b^2≠1) (cu : c^2≠1)
    (o : O⊆D) (p : P v b⊆D) (s : P w c⊆D) (cap : D.card≤14) :
    5≤(P v b∩P w c).card := by
  have d := three_budget (P v b) (P w c) O D p s o
  have ca := overlap v bu
  have cb := overlap w cu
  have pa := pCard v bn
  have pb := pCard w cn
  rw [oCard] at d
  cases v <;> cases w <;> simp at pa pb ca cb <;> omega

#print axioms internal_overlap
#print axioms secondary_overlap
#print axioms sixteen
#print axioms collide

end Erdos132.RegularFourteenDoubleRing
