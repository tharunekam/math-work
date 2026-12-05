import CutRidgeSimplex

/-! Graphic transfer for a physical common-core interface in the registered simplex. -/
namespace W112.CommonCoreTransfer
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.CutRidgeExactness

variable {m : ℕ} {J : Type*} [Fintype J]

/-- Change the orientation at the ridge obtained by adding a to r, then sum over
arbitrarily selected actual chambers of the higher simplex H. -/
noncomputable def transfer (select : J ↪ PhysicalFace m) (r H : PhysicalFace m) (a : Fin m) : ℤ :=
  if a∉r then sgn (insert a r) a *
    ∑ j,simplexEntry (insert a r) (select j) * simplexEntry (select j) H else 0

theorem total_zero (select : J ↪ PhysicalFace m) (r H : PhysicalFace m) :
    ∑ a,transfer select r H a=0 := by
  classical
  have column (t : PhysicalFace m) :
      ∑ a∈Finset.univ\r,sgn (insert a r) a * simplexEntry (insert a r) t=0 :=
    bd_bd (fun x => if t=x then (1 : ℤ) else 0) r
  unfold transfer
  rw [←Finset.sum_filter]
  have eq : Finset.univ.filter (fun a => a∉r)=Finset.univ\r := by ext a; simp
  rw [eq]
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [←Finset.sum_mul,column,zero_mul]

theorem unit_coefficients (select : J ↪ PhysicalFace m) (r H : PhysicalFace m) (a : Fin m) :
    transfer select r H a=0 ∨ transfer select r H a=1 ∨ transfer select r H a= -1 := by
  classical
  by_cases ha : a∈r
  · exact Or.inl (by simp [transfer,ha])
  have term := simplex_boundary_two_term select (insert a r) H
  have bound := side_eval_of_two_term
    (fun j => simplexEntry (insert a r) (select j) * simplexEntry (select j) H)
    (Function.Embedding.refl J) term
  change (∑ j,simplexEntry (insert a r) (select j) * simplexEntry (select j) H)=0 ∨
    (∑ j,simplexEntry (insert a r) (select j) * simplexEntry (select j) H)=1 ∨
    (∑ j,simplexEntry (insert a r) (select j) * simplexEntry (select j) H)= -1 at bound
  have sign : sgn (insert a r) a=1 ∨ sgn (insert a r) a= -1 := by
    have square := sgn_square (insert a r) a
    have zero : (sgn (insert a r) a-1)*(sgn (insert a r) a+1)=0 := by nlinarith only [square]
    rcases mul_eq_zero.mp zero with h | h <;> omega
  rcases sign with h | h <;> rcases bound with hval | hval | hval <;> simp [transfer,ha,h,hval]

theorem supported_outside_core (select : J ↪ PhysicalFace m) (r H : PhysicalFace m)
    (a : Fin m) (nonzero : transfer select r H a≠0) : a∈H\r := by
  classical
  have off : a∉r := by intro h; simp [transfer,h] at nonzero
  have hit : ∃ j,simplexEntry (insert a r) (select j) * simplexEntry (select j) H≠0 := by
    by_contra! zero
    simp [transfer,off,zero] at nonzero
  obtain ⟨j,hj⟩ := hit
  obtain ⟨left,right⟩ := mul_ne_zero_iff.mp hj
  have first := (bd_unit_support left).1
  have second := (bd_unit_support right).1
  exact Finset.mem_sdiff.mpr ⟨second (first (Finset.mem_insert_self _ _)),off⟩

private theorem two_term_small_support {α : Type*} [Fintype α] (f : α → ℤ) (S : Finset α) (small : S.card≤3)
    (contains : ∀ a,f a≠0 → a∈S) (balance : ∑ a,f a=0)
    (vals : ∀ a,f a=0 ∨ f a=1 ∨ f a= -1) : twoTerm f := by
  classical
  let P := Finset.univ.filter (fun a => f a=1)
  let N := Finset.univ.filter (fun a => f a= -1)
  have positive (a : α) : a∈P ↔ f a=1 := by simp [P]
  have negative (a : α) : a∈N ↔ f a= -1 := by simp [N]
  have showF (a : α) : f a=(if a∈P then 1 else 0)-(if a∈N then 1 else 0) := by
    rcases vals a with h|h|h <;> simp [positive,negative,h]
  have count (t : Finset α) : (∑ a,if a∈t then (1 : ℤ) else 0)=t.card := by
    rw [←Finset.sum_filter]
    simp
  have counts : (P.card : ℤ)-N.card=0 := calc
    _ = (∑ a,if a∈P then (1 : ℤ) else 0) - (∑ a,if a∈N then (1 : ℤ) else 0) := by rw [count,count]
    _ = ∑ a,f a := by rw [←Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun a _ => (showF a).symm)
    _ = 0 := balance
  have dis : Disjoint P N := Finset.disjoint_left.mpr fun a hp hn => by
    have one := (positive a).mp hp
    have neg := (negative a).mp hn
    omega
  have sub : P∪N⊆S := by
    intro a ha
    apply contains
    rcases Finset.mem_union.mp ha with hp|hn
    · rw [(positive a).mp hp]; decide
    · rw [(negative a).mp hn]; decide
  have bound := (Finset.card_le_card sub).trans small
  rw [Finset.card_union_of_disjoint dis] at bound
  have point (T : Finset α) (cap : T.card≤1) :
      ∃ mark : Option α,∀ a,mark=some a ↔ a∈T := by
    by_cases ne : T.Nonempty
    · obtain ⟨x,hx⟩ := ne
      refine ⟨some x,fun a => ?_⟩
      constructor
      · intro eq
        exact (Option.some.inj eq) ▸ hx
      · intro ha
        have eq : x=a := by
          by_contra no
          have hi := Finset.one_lt_card.mpr ⟨x,hx,a,ha,no⟩
          omega
        rw [eq]
    · exact ⟨none,fun a => by simp [Finset.not_nonempty_iff_eq_empty.mp ne]⟩
  obtain ⟨plus,hp⟩ := point P (by omega)
  obtain ⟨minus,hn⟩ := point N (by omega)
  refine ⟨plus,minus,fun a => ?_⟩
  change f a=(if plus=some a then (1 : ℤ) else 0)-(if minus=some a then 1 else 0)
  by_cases p : plus=some a <;> by_cases n : minus=some a
  · simpa [p,n,(hp a).mp p,(hn a).mp n] using showF a
  · have no : a∉N := fun h => n ((hn a).mpr h)
    simpa [p,n,(hp a).mp p,no] using showF a
  · have no : a∉P := fun h => p ((hp a).mpr h)
    simpa [p,n,no,(hn a).mp n] using showF a
  · have noP : a∉P := fun h => p ((hp a).mpr h)
    have noN : a∉N := fun h => n ((hn a).mpr h)
    simpa [p,n,noP,noN] using showF a

/-- Any single-top transfer over a common core is a signed directed-edge boundary.
Forgetting any of the exterior labels allows one endpoint or both to disappear. -/
theorem graphic_transfer (select : J ↪ PhysicalFace m) {r H : PhysicalFace m}
    (sub : r⊆H) (degree : H.card=r.card+3) : twoTerm (transfer select r H) := by
  classical
  apply two_term_small_support _ (H\r) _ (supported_outside_core select r H)
    (total_zero select r H) (unit_coefficients select r H)
  rw [Finset.card_sdiff_of_subset sub,degree]
  omega

/-- With arbitrary core and top labels the transfer is still a directed-edge
boundary: a nonzero entry forces the correct degree and containment. -/
theorem graphic_transfer_all (select : J ↪ PhysicalFace m) (r H : PhysicalFace m) :
    twoTerm (transfer select r H) := by
  classical
  by_cases hit : ∃ a,transfer select r H a≠0
  · obtain ⟨a,nonzero⟩ := hit
    have off := (Finset.mem_sdiff.mp (supported_outside_core select r H a nonzero)).2
    have pick : ∃ j,simplexEntry (insert a r) (select j) * simplexEntry (select j) H≠0 := by
      by_contra! zero
      simp [transfer,off,zero] at nonzero
    obtain ⟨j,hj⟩ := pick
    obtain ⟨l,u⟩ := mul_ne_zero_iff.mp hj
    obtain ⟨first,ds⟩ := bd_unit_support l
    obtain ⟨second,dt⟩ := bd_unit_support u
    apply graphic_transfer select ((Finset.subset_insert a r).trans (first.trans second))
    rw [Finset.card_insert_of_notMem off] at ds
    omega
  · refine ⟨none,none,fun a => ?_⟩
    have zero : transfer select r H a=0 := by
      by_contra ne
      exact hit ⟨a,ne⟩
    change transfer select r H a=(if none=some a then (1 : ℤ) else 0)-(if none=some a then 1 else 0)
    simp [zero]

#print axioms W112.CommonCoreTransfer.graphic_transfer
#print axioms W112.CommonCoreTransfer.graphic_transfer_all

end W112.CommonCoreTransfer
