import LorentzOrder
import CollinearRare

namespace Erdos132.LorentzRarity
open Finset
open Erdos132.CollinearRare (Plane)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- Equal actual distances have equal conjugate squared intervals.
The converse and a distance-preserving chart are unnecessary. -/
structure Model (A : Finset Plane) where
  left : Plane → ℝ
  right : Plane → ℝ
  positive : ∀ x ∈ A, ∀ y ∈ A, x≠y → 0<LorentzOrder.value left right x y
  equal : ∀ o ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist o a=dist o b →
    LorentzOrder.value left right o a=LorentzOrder.value left right o b

namespace Model
variable {A : Finset Plane} (M : Model A)

theorem left_injective : Set.InjOn M.left (A : Set Plane) := by
  intro x hx y hy same
  by_contra different
  exact LorentzOrder.first_ne (M.positive x hx y hy different) same

theorem right_unique {o a b : Plane} (ho : o∈A) (ha : a∈A) (hb : b∈A)
    (oa : M.left o<M.left a) (ob : M.left o<M.left b) (eq : dist o a=dist o b) : a=b := by
  have bad := M.equal o ho a ha b hb eq
  have rise {u v : Plane} (hu : u∈A) (hv : v∈A)
      (ou : M.left o<M.left u) (uv : M.left u<M.left v) :
      LorentzOrder.value M.left M.right o u < LorentzOrder.value M.left M.right o v := by
    exact LorentzOrder.strict_right ou uv
      (M.positive o ho u hu (fun same => ou.ne (congrArg M.left same)))
      (M.positive u hu v hv (fun same => uv.ne (congrArg M.left same)))
  rcases lt_trichotomy (M.left a) (M.left b) with ab | same | ba
  · exact False.elim ((rise ha hb oa ab).ne bad)
  · exact M.left_injective ha hb same
  · exact False.elim ((rise hb ha ob ba).ne bad.symm)

include M

/-- Orient every edge toward larger first null coordinate. At most one edge
of a fixed actual distance leaves any site, and none leaves the maximum. -/
theorem multiplicity_le_pred (d : ℝ) : pairMultiplicity A d≤A.card-1 := by
  classical
  obtain empty | nonempty := A.eq_empty_or_nonempty
  · simp [empty,pairMultiplicity]
  obtain ⟨m,hm,hmax⟩ := A.exists_max_image M.left nonempty
  let E := A.offDiag.filter fun p => dist p.1 p.2=d
  let T := (A.erase m) ×ˢ (Finset.univ : Finset Bool)
  let code (p : Plane × Plane) : Plane × Bool :=
    if M.left p.1 < M.left p.2 then (p.1,true) else (p.2,false)
  have facts {a b : Plane} (h : (a,b)∈E) :
      a∈A ∧ b∈A ∧ M.left a≠M.left b ∧ dist a b=d := by
    obtain ⟨edge,length⟩ := mem_filter.mp h
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp edge
    exact ⟨ha,hb,fun same => ne (M.left_injective ha hb same),length⟩
  have bound : E.card≤T.card := by
    apply card_le_card_of_injOn code
    · rintro ⟨a,b⟩ edge
      obtain ⟨ha,hb,ne,length⟩ := facts edge
      by_cases forward : M.left a<M.left b
      · have missing : a≠m := by rintro rfl; exact (not_lt_of_ge (hmax b hb)) forward
        have mapped : (a,true)∈T := mem_product.mpr ⟨mem_erase.mpr ⟨missing,ha⟩,mem_univ _⟩
        simpa only [code,if_pos forward] using mapped
      · have missing : b≠m := by
          rintro rfl
          exact forward (lt_of_le_of_ne (hmax a ha) ne)
        have mapped : (b,false)∈T := mem_product.mpr ⟨mem_erase.mpr ⟨missing,hb⟩,mem_univ _⟩
        simpa only [code,if_neg forward] using mapped
    · rintro ⟨a,b⟩ edge ⟨u,v⟩ edge' same
      obtain ⟨ha,hb,ne,len⟩ := facts edge
      obtain ⟨hu,hv,ne',len'⟩ := facts edge'
      by_cases ab : M.left a<M.left b <;> by_cases uv : M.left u<M.left v <;>
        simp [code,ab,uv] at same
      · subst u
        exact Prod.ext rfl (M.right_unique ha hb hv ab uv (len.trans len'.symm))
      · subst v
        have ba := lt_of_le_of_ne (le_of_not_gt ab) ne.symm
        have au := lt_of_le_of_ne (le_of_not_gt uv) ne'.symm
        have lengths : dist b a=dist b u := by simpa only [dist_comm b a,dist_comm b u] using len.trans len'.symm
        exact Prod.ext (M.right_unique hb ha hu ba au lengths) rfl
  have card : T.card=(A.card-1)*2 := by simp [T,card_erase_of_mem hm]
  change E.card/2≤_
  omega

theorem all_rare : rareDistances A=A.offDiag.image (fun e => dist e.1 e.2) := by
  classical
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,
    (M.multiplicity_le_pred d).trans (Nat.sub_le _ _)⟩

/-- The sites other than the least one give different distances to it. -/
theorem pred_card_le_rare : A.card-1≤(rareDistances A).card := by
  classical
  obtain empty | nonempty := A.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨o,ho,minimum⟩ := A.exists_min_image M.left nonempty
  rw [M.all_rare,←card_erase_of_mem ho]
  apply card_le_card_of_injOn (fun x => dist o x)
  · intro x hx
    obtain ⟨ne,belongs⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨(o,x),mem_offDiag.mpr ⟨ho,belongs,ne.symm⟩,rfl⟩
  · intro x hx y hy same
    obtain ⟨xo,hx'⟩ := mem_erase.mp hx
    obtain ⟨yo,hy'⟩ := mem_erase.mp hy
    have before {a : Plane} (ha : a∈A) (ne : a≠o) : M.left o<M.left a :=
      lt_of_le_of_ne (minimum a ha) (fun s => ne (M.left_injective ho ha s).symm)
    exact M.right_unique ho hx' hy' (before hx' xo) (before hy' yo) same

end Model
end Erdos132.LorentzRarity

#print axioms Erdos132.LorentzRarity.Model.left_injective
#print axioms Erdos132.LorentzRarity.Model.right_unique
#print axioms Erdos132.LorentzRarity.Model.multiplicity_le_pred
#print axioms Erdos132.LorentzRarity.Model.all_rare
#print axioms Erdos132.LorentzRarity.Model.pred_card_le_rare
