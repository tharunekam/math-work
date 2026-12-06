import RamseyModuleRowDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Modules

private theorem rectangle_count {X : Type*} (M : Finset X) (p q : X → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑u∈M,∑v∈M,(if p u then 1 else 0)*(if q v then 1 else 0))=
      (M.filter p).card*(M.filter q).card := by
  simp only [←Finset.mul_sum,←Finset.sum_mul,←Finset.card_filter]

private noncomputable def pairBit {X : Type*} (A : SimpleGraph X) (x u v : X) : ℕ := by
  classical
  exact if ¬(A.Adj x u ↔ A.Adj x v) then 1 else 0

private theorem cut_separates {X : Type*} (A : SimpleGraph X) (M : Finset X) (x : X)
    (hit : Distinguishes A x M) :
    2*(M.card-1) ≤ ∑u∈M,∑v∈M,pairBit A x u v := by
  classical
  obtain ⟨u,hu,v,hv,yes,no⟩:=hit
  let R:=M.filter (A.Adj x)
  let B:=M.filter (fun y=>¬A.Adj x y)
  have rp : 0<R.card:=Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,yes⟩⟩
  have bp : 0<B.card:=Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,no⟩⟩
  have split : R.card+B.card=M.card:=Finset.card_filter_add_card_filter_not (A.Adj x)
  have growth : M.card-1≤R.card*B.card := by
    have a : R.card=(R.card-1)+1:=by omega
    have b : B.card=(B.card-1)+1:=by omega
    have prod : R.card*B.card=(R.card-1)*(B.card-1)+(R.card-1)+(B.card-1)+1 := by
      conv_lhs => rw [a,b]
      ring
    omega
  have term (y z : X) : pairBit A x y z=
      (if A.Adj x y then 1 else 0)*(if ¬A.Adj x z then 1 else 0)+
      (if ¬A.Adj x y then 1 else 0)*(if A.Adj x z then 1 else 0) := by
    by_cases hy : A.Adj x y <;> by_cases hz : A.Adj x z <;> simp [pairBit,hy,hz]
  calc
    _ ≤ 2*(R.card*B.card) := Nat.mul_le_mul_left 2 growth
    _ = R.card*B.card+B.card*R.card := by ring
    _ = _ := by
      simp_rw [term,Finset.sum_add_distrib]
      rw [rectangle_count,rectangle_count]

/-- Census of all exterior differences among rows of M. Each outside
distinguisher cuts M into two nonempty pieces of sizes r and b and hence
contributes 2rb≥2(|M|−1) ordered disagreements. -/
theorem average_disagreement_lower {X : Type*} [Fintype X]
    (A : SimpleGraph X) (M : Finset X) :
    2*(M.card-1)*(distinguishers A M).card≤
      ∑u∈M,∑v∈M,(rowDisagreements A u v).card := by
  classical
  let E:=distinguishers A M
  let W:=pairBit A
  have lower (x : X) (hx : x∈E) : 2*(M.card-1)≤∑u∈M,∑v∈M,W x u v :=
    cut_separates A M x (Finset.mem_filter.mp hx).2
  have upper (u : X) (hu : u∈M) (v : X) (hv : v∈M) :
      (∑x∈E,W x u v)≤(rowDisagreements A u v).card := by
    have sub : E.filter (fun x => ¬(A.Adj x u ↔ A.Adj x v))⊆rowDisagreements A u v := by
      intro x hx
      obtain ⟨he,diff⟩:=Finset.mem_filter.mp hx
      have outside : x∉M:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun e=>outside (e.symm ▸ hu),fun e=>outside (e.symm ▸ hv),?_⟩
      by_cases left : A.Adj x u <;> by_cases right : A.Adj x v <;> simp_all
    dsimp only [W,pairBit]
    rw [←Finset.card_filter]
    exact Finset.card_le_card sub
  calc
    _ = ∑_x∈E,2*(M.card-1) := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,E,Nat.mul_comm (distinguishers A M).card]
    _ ≤ ∑x∈E,∑u∈M,∑v∈M,W x u v := Finset.sum_le_sum lower
    _ = ∑u∈M,∑v∈M,∑x∈E,W x u v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun u hu=>Finset.sum_le_sum (upper u hu))

/-- Under a uniform exterior distance budget D the stronger unanchored bound
is 2|distinguishers|≤|M|D, including singleton and empty M. -/
theorem twice_distinguishers_le {X : Type*} [Fintype X] (A : SimpleGraph X) (M : Finset X)
    {D : ℕ} (bound : ∀u∈M,∀v∈M,u≠v→(rowDisagreements A u v).card≤D) :
    2*(distinguishers A M).card≤M.card*D := by
  classical
  by_cases small : M.card≤1
  · have empty : distinguishers A M=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨u,hu,v,hv,yes,no⟩:=(Finset.mem_filter.mp hx).2
      have e : u=v:=Finset.card_le_one.mp small u hu v hv
      exact no (e ▸ yes)
    simp [empty]
  have row (u : X) (hu : u∈M) :
      (∑v∈M,(rowDisagreements A u v).card)≤(M.card-1)*D := by
    have self : rowDisagreements A u u=∅:=by ext x;simp [rowDisagreements]
    have each (v : X) (hv : v∈M.erase u) : (rowDisagreements A u v).card≤D :=
      bound u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm
    have z:=Finset.sum_le_sum each
    rw [←Finset.sum_erase_add M (fun v=>(rowDisagreements A u v).card) hu,self,
      Finset.card_empty,Nat.add_zero]
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_erase_of_mem hu] using z
  have total:= (average_disagreement_lower A M).trans (Finset.sum_le_sum row)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at total
  by_contra! bad
  have scaled:=Nat.mul_lt_mul_of_pos_right bad (show 0<M.card-1 by omega)
  nlinarith only [total,scaled]

/-- Diameter of the exterior rows in a Ramsey-critical graph controls every
smaller diagonal number, with half the leading coefficient of an anchored
union bound. -/
theorem all_scale_diameter_obstruction {X : Type*} [Fintype X] (A : SimpleGraph X)
    {n s D : ℕ} (pos : 0<s) (small : s≤n)
    (critical : SimpleGraph.diagonalRamsey (n+1)≤Fintype.card X+1)
    (red : A.CliqueFree (n+1)) (blue : Aᶜ.CliqueFree (n+1)) (v : X)
    (bound : ∀u w,u≠w→(rowDisagreements A u w).card≤D) :
    2*SimpleGraph.diagonalRamsey (s+1)≤4*s+(2*s-1)*D := by
  obtain ⟨M,_,size,scale⟩:=every_vertex_all_scales A pos small critical red blue v
  have m:=twice_distinguishers_le A M (fun u _ w _ ne=>bound u w ne)
  have h:=Nat.mul_le_mul_right D size
  omega

end Erdos77Modules

#print axioms Erdos77Modules.average_disagreement_lower
#print axioms Erdos77Modules.twice_distinguishers_le
#print axioms Erdos77Modules.all_scale_diameter_obstruction
