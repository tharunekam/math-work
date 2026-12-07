import Regular14OffsetForcing

namespace Erdos132.RegularFourteenLineBudget

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts RegularFourteenPinSound
open RegularFourteenRows
open scoped Classical

private def ins (ys : List Cubic) (x : Cubic) :=
  if ys.any (fun y => decide (x=y)) then ys else x::ys

private theorem unique_ok (xs ys : List Cubic) (nd : ys.Nodup) :
    (xs.foldl ins ys).Nodup ∧ ∀x∈xs.foldl ins ys,x∈xs ∨ x∈ys := by
  induction xs generalizing ys with
  | nil => exact ⟨nd,fun x h => Or.inr h⟩
  | cons x xs ih =>
    by_cases present : x∈ys
    · have yes : ys.any (fun y => decide (x=y))=true := List.any_eq_true.mpr ⟨x,present,by simp⟩
      have step : ins ys x=ys := by simp [ins,yes]
      rw [List.foldl_cons,step]
      obtain ⟨n,all⟩ := ih ys nd
      exact ⟨n,fun w h => (all w h).imp (fun p => List.mem_cons_of_mem _ p) id⟩
    · have no : ys.any (fun y => decide (x=y))=false := by
        apply Bool.eq_false_iff.mpr
        rintro h
        obtain ⟨y,hy,e⟩ := List.any_eq_true.mp h
        exact present ((of_decide_eq_true e).symm ▸ hy)
      have step : ins ys x=x::ys := by simp [ins,no]
      rw [List.foldl_cons,step]
      obtain ⟨n,all⟩ := ih (x::ys) (List.nodup_cons.mpr ⟨present,nd⟩)
      refine ⟨n,?_⟩
      intro w hw
      rcases all w hw with h|h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl|h
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr h

private theorem by_ratio (v : Bool) (i j : Fin 7) (ne : i≠j) {L : List Nat} (line : L∈fano) :
    lineCheck v i.val j.val L=true := by
  have row : ratioRow v i.val=true := by
    cases v <;> fin_cases i <;> first |
      exact vertex_ratio_0 | exact vertex_ratio_1 | exact vertex_ratio_2 | exact vertex_ratio_3 |
      exact vertex_ratio_4 | exact vertex_ratio_5 | exact vertex_ratio_6 |
      exact edge_ratio_0 | exact edge_ratio_1 | exact edge_ratio_2 | exact edge_ratio_3 |
      exact edge_ratio_4 | exact edge_ratio_5 | exact edge_ratio_6
  have block := List.all_eq_true.mp row j.val (List.mem_range.mpr j.isLt)
  rcases Bool.or_eq_true_iff.mp block with e|good
  · exact False.elim (ne (Fin.ext (of_decide_eq_true e)))
  · exact List.all_eq_true.mp good L line

private theorem coeff_mem (v : Bool) (i : Index v) : vAt v i.val∈coefficients v := by
  cases v <;> exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

theorem fifteen_of_line (D : Finset ℝ) (v : Bool) (b : ℝ) (bn : b≠0)
    (i j : Fin 7) (ne : i≠j) (ratio : oldLength i.val=b^2*oldLength j.val)
    (L : List Nat) (line : L∈fano) (oldD : O⊆D) (rowD : P v b⊆D)
    (observed : ∀k∈L,oldLength k*b^2∈D) : 15≤D.card := by
  classical
  let x := old i.val
  let z := old j.val
  let a := scale v
  let C := coefficients v
  let original := oldList.map (mul z) ++ L.map (fun k => mul x (old k))
  let items := uniqueElements original
  let predicate := fun w : Cubic => C.any (possibleCross a x z w)
  let hits := items.filter predicate
  let V := value generator
  let E := D.image (fun w => V z*w)
  let N := (P v b).image (fun w => V z*w)
  let remaining := items.toFinset\hits.toFinset
  let recorded := remaining.image V
  have z0 : V z≠0 := value_ne_of_norm generator_cubic
    ((show ∀k : Fin 7,(old k.val).norm≠0 by decide +kernel) j)
  have xr : V x=b^2*V z := ratio
  have unique := unique_ok original [] (by simp)
  change items.Nodup ∧ ∀x∈items,x∈original ∨ x∈([]:List Cubic) at unique
  have checked := by_ratio v i j ne line
  let pairSep := items.all fun u => items.all fun w => decide (u=w ∨ (sub u w).norm≠0)
  change (pairSep && decide (15≤C.length+(items.length-hits.length)))=true at checked
  obtain ⟨separated,numeric⟩ := Bool.and_eq_true_iff.mp checked
  have sep' : Set.InjOn V (↑items.toFinset : Set Cubic) := by
    intro u hu w hw e
    have h := List.all_eq_true.mp (List.all_eq_true.mp separated u (List.mem_toFinset.mp hu)) w (List.mem_toFinset.mp hw)
    rcases of_decide_eq_true h with identical|nonzero
    · exact identical
    · exact False.elim (value_ne_of_norm generator_cubic nonzero (by rw [value_sub,e,sub_self]))
  have remInj : Set.InjOn V (↑remaining : Set Cubic) := fun _ hu _ hv e =>
    sep' (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 e
  have sc : recorded.card=remaining.card := Finset.card_image_of_injOn remInj
  have hic : hits.toFinset⊆items.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
  have ri : remaining.card=items.length-hits.toFinset.card := by
    rw [show remaining=items.toFinset\hits.toFinset from rfl,Finset.card_sdiff_of_subset hic,
      List.toFinset_card_of_nodup unique.1]
  have cost := List.toFinset_card_le hits
  have inj : Function.Injective (fun y : ℝ => V z*y) := fun _ _ e => mul_left_cancel₀ z0 e
  have nc : N.card=C.length := by
    rw [show N=(P v b).image (fun y => V z*y) from rfl,Finset.card_image_of_injective _ inj,pCard v bn]
    cases v <;> simp [C,coefficients]
  have ec : E.card=D.card := Finset.card_image_of_injective _ inj
  have nE : N⊆E := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (rowD hp)
  have rE : recorded⊆E := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have iw := List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1
    have raw : w∈original := (unique.2 w iw).resolve_right (by simp)
    rcases List.mem_append.mp raw with first|second
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp first
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      refine Finset.mem_image.mpr ⟨oldLength k,oldD (Finset.mem_image.mpr
        ⟨⟨k,List.mem_range.mp hk⟩,Finset.mem_univ _,rfl⟩),?_⟩
      exact (value_mul generator_cubic z (old k)).symm
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp second
      refine Finset.mem_image.mpr ⟨oldLength k*b^2,observed k hk,?_⟩
      change V z*(V (old k)*b^2)=value generator (mul x (old k))
      rw [value_mul generator_cubic,show value generator x=b^2*V z from xr]
      ring
  have dis : Disjoint N recorded := by
    apply Finset.disjoint_left.mpr
    intro y ny ry
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ry
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp ny
    obtain ⟨k,_,kr⟩ := Finset.mem_image.mp hr
    let t := vAt v k.val
    have sqe : (V z+V x-V w)^2=V x*V z*(V a*(V t)^2) := by
      rw [←eq,←kr,xr]
      change (V z+b^2*V z-V z*(1+b^2-b*H v*V t))^2=(b^2*V z)*V z*(V a*(V t)^2)
      rw [show V a=(H v)^2 from H_square v]
      ring
    have zero : (sub (sq (sub (add z x) w)) (mul (mul x z) (mul a (sq t)))).norm=0 := by
      by_contra nonzero
      apply value_ne_of_norm generator_cubic nonzero
      simp only [value_sub,value_sq generator_cubic,value_add,value_mul generator_cubic]
      exact sub_eq_zero.mpr sqe
    have pred : predicate w=true := List.any_eq_true.mpr ⟨t,coeff_mem v k,decide_eq_true zero⟩
    exact (Finset.mem_sdiff.mp hw).2 (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1,pred⟩))
  have dcar := Finset.card_le_card (Finset.union_subset nE rE)
  rw [Finset.card_union_of_disjoint dis,nc,sc,ri,ec] at dcar
  have recordedCount := of_decide_eq_true numeric
  omega

#print axioms fifteen_of_line

end Erdos132.RegularFourteenLineBudget
