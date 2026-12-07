import HeptagonAxis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace Erdos132.HeptagonAxis
open Finset

private theorem two_overlaps {α : Type*} [DecidableEq α]
    (new : Fin 4 → α) (old : Fin 3 → α) (hn : Function.Injective new) (ho : Function.Injective old)
    (cap : ((univ.image new) ∪ (univ.image old)).card≤5) :
    ∃ i h : Fin 4, ∃ j l : Fin 3, i<h ∧ j≠l ∧ new i=old j ∧ new h=old l := by
  let A := univ.image new
  let B := univ.image old
  have ca : A.card=4 := by simp [A,card_image_of_injective _ hn]
  have cb : B.card=3 := by simp [B,card_image_of_injective _ ho]
  have sum := card_union_add_card_inter A B
  have combined : (A∪B).card≤5 := cap
  have many : 1<(A∩B).card := by omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
  obtain ⟨i,_,ia⟩ := mem_image.mp (mem_inter.mp ha).1
  obtain ⟨j,_,ja⟩ := mem_image.mp (mem_inter.mp ha).2
  obtain ⟨h,_,ih⟩ := mem_image.mp (mem_inter.mp hb).1
  obtain ⟨l,_,jl⟩ := mem_image.mp (mem_inter.mp hb).2
  have ne : i≠h := fun eq => ab (ia.symm.trans ((congrArg new eq).trans ih))
  have nd : j≠l := fun eq => ab (ja.symm.trans ((congrArg old eq).trans jl))
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,h,j,l,lt,nd,ia.trans ja.symm,ih.trans jl.symm⟩
  · exact ⟨h,i,l,j,gt,nd.symm,ih.trans jl.symm,ia.trans ja.symm⟩

variable {K : Type*} [Field K] [CharZero K]

private theorem periodic (z : K) (period : z^7=1) (n : Nat) : z^n=z^(n%7) := by
  calc z^n = z^(n%7+7*(n/7)) := congrArg (fun k : Nat => z^k) (Nat.mod_add_div n 7).symm
       _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

@[expose] def axisIndex (a b : Fin 7) : Fin 7 :=
  ⟨(4*(a.val+b.val))%7,Nat.mod_lt _ (by decide)⟩

private theorem axis_congruence : ∀ a b : Fin 7,
    (2*(axisIndex a b).val)%7=(a.val+b.val)%7 := by decide +kernel

private theorem midpoint_phase (z : K) (period : z^7=1) (a b : Fin 7) :
    (z^(axisIndex a b).val)^2=z^a.val*z^b.val := by
  rw [←pow_mul,←pow_add]
  let k := (axisIndex a b).val
  have e : (k*2)%7=(a.val+b.val)%7 := by simpa [k,Nat.mul_comm] using axis_congruence a b
  exact (periodic z period _).trans ((congrArg (fun n : Nat => z^n) e).trans (periodic z period _).symm)

private theorem trace_values (z : K) (nonzero : z≠0) (t : K)
    (defn : t=z+z⁻¹) (ht : t^3+t^2-2*t-1=0) (i : Fin 4) :
    eval t (angles i)=z^i.val+(z^i.val)⁻¹ := by
  have a : z^2+(z^2)⁻¹=t^2-2 := by rw [defn]; field_simp [nonzero]; ring
  have b : z^3+(z^3)⁻¹=t^3-3*t := by rw [defn]; field_simp [nonzero]; ring
  fin_cases i
  · norm_num [angles,eval]
  · simpa [angles,eval] using defn
  · norm_num [angles,eval] at *
    linear_combination -a
  · norm_num [angles,eval] at *
    linear_combination -b-ht

private theorem trace_injective (z t : K) (nonzero : z≠0) (period : z^7=1)
    (distinct : Function.Injective (fun i : Fin 7 => z^i.val))
    (defn : t=z+z⁻¹) (ht : t^3+t^2-2*t-1=0) :
    Function.Injective (fun i : Fin 4 => eval t (angles i)) := by
  intro i h equal
  have pi := pow_ne_zero i.val nonzero
  have ph := pow_ne_zero h.val nonzero
  rw [trace_values z nonzero t defn ht i,trace_values z nonzero t defn ht h] at equal
  have factor : (z^i.val-z^h.val)*(z^i.val*z^h.val-1)=0 := by
    field_simp [pi,ph] at equal
    linear_combination equal
  rcases mul_eq_zero.mp factor with same|prod
  · have e := sub_eq_zero.mp same
    have eq : (⟨i.val,by omega⟩ : Fin 7)=(⟨h.val,by omega⟩ : Fin 7) := distinct e
    exact Fin.ext (congrArg Fin.val eq)
  · have e := sub_eq_zero.mp prod
    rw [←pow_add] at e
    have eq : (⟨i.val+h.val,by omega⟩ : Fin 7)=0 := by
      apply distinct
      simpa using e
    have sum := congrArg Fin.val eq
    apply Fin.ext
    change i.val+h.val=0 at sum
    omega

/-- A noncentral point with at most five distances together with the seven old
    phases coincides with an old vertex. The two coordinates may be conjugate,
    but the field identity works without an involution. -/
theorem single_point [DecidableEq K] {z x y : K} (period : z^7=1)
    (distinct : Function.Injective (fun i : Fin 7 => z^i.val)) (hx : x≠0) :
    let t := z+z⁻¹
    let oldSet := univ.image (fun j : Fin 3 => 2-eval t (old j))
    let newSet := univ.image (fun i : Fin 7 => spoke x y (z^i.val))
    (oldSet ∪ newSet).card≤5 → ∃ q : Fin 7, x=z^q.val := by
  classical
  dsimp only
  intro cap
  let t := z+z⁻¹
  let W := fun i : Fin 7 => spoke x y (z^i.val)
  let O := fun j : Fin 3 => 2-eval t (old j)
  have cap' : ((univ.image O)∪(univ.image W)).card≤5 := cap
  have nz : z≠0 := by intro e; simp [e] at period
  have notOne : z≠1 := by
    intro e
    have eq : (0 : Fin 7)=1 := distinct (by simp [e])
    exact (by decide : (0 : Fin 7)≠1) eq
  have trace : z*t=z^2+1 := by dsimp [t]; field_simp [nz]; ring
  have ht := trace_seven z t period notOne trace
  have cols := trace_injective z t nz period distinct rfl ht
  have repeated : ¬Function.Injective W := by
    intro inj
    have all : (univ.image W).card=7 := by simp [card_image_of_injective _ inj]
    have sub : univ.image W ⊆ (univ.image O)∪(univ.image W) := subset_union_right
    have le := card_le_card sub
    omega
  obtain ⟨a,b,eq,ne⟩ : ∃ a b : Fin 7, W a=W b ∧ a≠b := by
    by_contra h
    apply repeated
    intro a b eq
    by_contra ne
    exact h ⟨a,b,eq,ne⟩
  let q := axisIndex a b
  let r := z^q.val
  let s := y*r
  have rn : r≠0 := pow_ne_zero q.val nz
  have equal := equal_spokes_axis (pow_ne_zero a.val nz) (pow_ne_zero b.val nz) (distinct.ne ne) eq
  have rr : r^2=z^a.val*z^b.val := midpoint_phase z period a b
  have xr : x=s*r := by
    calc x = y*(z^a.val*z^b.val) := by rw [equal]; ring
         _ = y*r^2 := by rw [rr]
         _ = s*r := by dsimp [s]; ring
  have yr : y=s/r := by dsimp [s]; field_simp [rn]
  have sn : s≠0 := by intro h; rw [h,zero_mul] at xr; exact hx xr
  let F := fun i : Fin 4 => 1+s^2-s*eval t (angles i)
  have new_inj : Function.Injective F := by
    intro i j eq
    apply cols
    dsimp [F] at eq
    apply mul_left_cancel₀ sn
    linear_combination -eq
  have old_inj : Function.Injective O := by
    intro i j eq
    have e : (⟨i.val+1,by omega⟩ : Fin 4)=(⟨j.val+1,by omega⟩ : Fin 4) := by
      apply cols
      dsimp [O,old] at eq
      linear_combination -eq
    apply Fin.ext
    have v := congrArg Fin.val e
    change i.val+1=j.val+1 at v
    omega
  have covered : univ.image F ⊆ univ.image W := by
    intro value member
    obtain ⟨i,_,rfl⟩ := mem_image.mp member
    let k : Fin 7 := ⟨(q.val+i.val)%7,Nat.mod_lt _ (by decide)⟩
    refine mem_image.mpr ⟨k,mem_univ _,?_⟩
    have root : z^k.val=r*z^i.val := (periodic z period _).symm.trans (pow_add z _ _)
    have power := pow_ne_zero i.val nz
    change spoke x y (z^k.val)=1+s^2-s*eval t (angles i)
    rw [xr,yr,on_axis s r (z^k.val) rn (pow_ne_zero k.val nz),root,trace_values z nz t rfl ht i]
    field_simp [rn,power]
    ring
  have bound : ((univ.image F)∪(univ.image O)).card≤5 := by
    apply (card_le_card (t:=((univ.image O)∪(univ.image W))) ?_).trans cap'
    intro v h
    rcases mem_union.mp h with h|h
    · exact mem_union_right _ (covered h)
    · exact mem_union_left _ h
  obtain ⟨i,h,j,l,ih,jl,one,two⟩ := two_overlaps F O new_inj old_inj bound
  have unique := two_distances_force_vertex t s ht i h j l ih jl (cols.ne (Ne.symm ih.ne)) one two
  exact ⟨q,by simpa [unique] using xr⟩

end Erdos132.HeptagonAxis
#print axioms Erdos132.HeptagonAxis.single_point
