module

public import EquitableClassWedges
import all EquitableClassWedges
import all ExteriorCoreNorm
import all ExteriorClassBalance

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem class_core_middle (F : Family p s q) {a b : Nat} (ab : a≠b) (weight : a+b=4*p-(q*q+q+1))
    (x : Fin s) (hx : coreNeighbors F x=a) :
    finiteSum (fun u => crossAdj F u x*finiteSum (fun y => crossAdj F u y*weightGroup F b y))=a := by
  have row (u : Fin (4*p)) :
      crossAdj F u x*finiteSum (fun y => crossAdj F u y*weightGroup F b y)=crossAdj F u x := by
    by_cases edge : F.adjacent (.inl u) (.inr x)=true
    · obtain ⟨v,w,ne,spec,sum⟩ := core_gives_pair F u
      rw [endpoints F ne spec]
      rcases (spec x).mp edge with rfl|rfl
      · have bw : coreNeighbors F w=b := by omega
        simp [weightGroup,hx,ab,bw]
      · have bv : coreNeighbors F v=b := by omega
        simp [weightGroup,hx,ab,bv]
    · simp [crossAdj,Bool.eq_false_iff.mpr edge]
  exact (sum_congr row).trans hx

/-- A pair of distinct exterior vertices can use one intermediate core
or one intermediate exterior vertex in total. -/
private theorem total_at_most_one (F : Family p s q) {x y : Fin s} (diff : x≠y) :
    finiteSum (fun u => crossAdj F u x*crossAdj F u y)+
    finiteSum (fun v => exteriorAdj F x v*exteriorAdj F v y)≤1 := by
  have eq : finiteSum (fun u => crossAdj F u x*crossAdj F u y)+
      finiteSum (fun v => exteriorAdj F x v*exteriorAdj F v y)=walks F (.inr x) (.inr y) := by
    unfold walks crossAdj exteriorAdj
    rw [sum_congr (fun u => congrArg (fun k => k*(F.adjacent (.inl u) (.inr y)).toNat)
      (congrArg Bool.toNat (F.symmetric (.inl u) (.inr x))))]
  rw [eq]
  by_cases c : ∃ v,F.adjacent (.inr x) v=true ∧ F.adjacent (.inr y) v=true
  · rw [unique_walk_count F (fun e => diff (Sum.inr.inj e)) c]
    omega
  · rw [no_walk_count F c]; omega

/-- From a low vertex, length-two walks to the high class through low and
high exterior vertices leave room for all of its distinct incidence partners. -/
theorem cross_class_wedge_bound (F : Family p s q) {a b α β δ : Nat} (different : a≠b)
    (weights : a+b=4*p-(q*q+q+1)) (x : Fin s) (hx : coreNeighbors F x=a)
    (self : classNeighbors F a x=α)
    (lohi : ∀ v,coreNeighbors F v=a → classNeighbors F b v=β)
    (hihi : ∀ v,coreNeighbors F v=b → classNeighbors F b v=δ) :
    a+α*β+β*δ≤weightCount F b := by
  let g := weightGroup F a
  let h := weightGroup F b
  let E := exteriorAdj F
  let B := crossAdj F
  let outer (v y : Fin s) := (E x v*(g v+h v))*(E v y*h y)
  let core (u : Fin (4*p)) (y : Fin s) := B u x*(B u y*h y)
  have gval (v) : g v=if coreNeighbors F v=a then 1 else 0 := rfl
  have hval (v) : h v=if coreNeighbors F v=b then 1 else 0 := rfl
  have amount (v) : (g v+h v)*classNeighbors F b v=g v*β+h v*δ := by
    by_cases ha : coreNeighbors F v=a
    · simp [gval,hval,ha,different,lohi v ha]
    · by_cases hb : coreNeighbors F v=b
      · simp [gval,hval,hb,Ne.symm different,hihi v hb]
      · simp [gval,hval,ha,hb]
  have step (v) : finiteSum (outer v)=β*(E x v*g v)+δ*(E x v*h v) := by
    rw [show finiteSum (outer v)=(E x v*(g v+h v))*classNeighbors F b v from sum_scale _ _,
      Nat.mul_assoc,amount]
    grind only
  have ex : finiteSum (fun v => finiteSum (outer v))=α*β+β*δ := by
    rw [sum_congr step,sum_add,sum_scale,sum_scale]
    change β*classNeighbors F a x+δ*classNeighbors F b x=_
    rw [self,lohi x hx,Nat.mul_comm β α,Nat.mul_comm δ β]
  have mid : finiteSum (fun u => finiteSum (core u))=a := by
    simp only [core,sum_scale]
    exact class_core_middle F different weights x hx
  have budget (y : Fin s) : finiteSum (fun u => core u y) + finiteSum (fun v => outer v y)≤h y := by
    by_cases hy : coreNeighbors F y=b
    · have ne : x≠y := fun e => different (hx.symm.trans ((congrArg (coreNeighbors F) e).trans hy))
      have right : h y=1 := if_pos hy
      have single (v : Fin s) : g v+h v≤1 := by
        by_cases ha : coreNeighbors F v=a
        · simp [gval,hval,ha,different]
        · by_cases hb : coreNeighbors F v=b <;> simp [gval,hval,ha,hb,Ne.symm different]
      have out (v : Fin s) : outer v y≤E x v*E v y := by
        have eq : outer v y=(E x v*E v y)*(g v+h v) := by simp only [outer,right,Nat.mul_one]; ac_rfl
        rw [eq]
        simpa using Nat.mul_le_mul_left (E x v*E v y) (single v)
      simp only [core,right,Nat.mul_one]
      exact Nat.le_trans (Nat.add_le_add_left (monotone out) _) (total_at_most_one F ne)
    · have right : h y=0 := if_neg hy
      simp [core,outer,right,sum_const]
  have all := monotone budget
  rw [sum_add,←sum_swap core,←sum_swap outer,mid,ex] at all
  simpa only [weightCount,h,Nat.add_assoc] using all

#print axioms cross_class_wedge_bound

end Erdos552.ExteriorGraph
