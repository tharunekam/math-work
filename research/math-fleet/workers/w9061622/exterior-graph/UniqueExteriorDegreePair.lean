module

public import IncidenceSpectralGap
public import ExteriorClassBalance
import all LowExteriorHosts

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The smaller endpoint weight of the exterior-incidence edge corresponding
to a core vertex. The definition is independent of the chosen first endpoint. -/
noncomputable def smallEndpointWeight (F : Family p s q) (u : Fin (4*p)) :=
  let w := (core_gives_pair F u).choose
  min (coreNeighbors F w) (4*p-(q*q+q+1)-coreNeighbors F w)

theorem small_weight_at_endpoint (F : Family p s q) {u : Fin (4*p)} {w : Fin s}
    (ed : F.adjacent (.inl u) (.inr w)=true) :
    smallEndpointWeight F u=min (coreNeighbors F w) (4*p-(q*q+q+1)-coreNeighbors F w) := by
  let x := (core_gives_pair F u).choose
  obtain ⟨y,_,row,mass⟩ := (core_gives_pair F u).choose_spec
  change coreNeighbors F x+coreNeighbors F y=4*p-(q*q+q+1) at mass
  change min (coreNeighbors F x) (4*p-(q*q+q+1)-coreNeighbors F x)=_
  rcases (row w).mp ed with h|rfl
  · change w=x at h
    rw [h]
  · omega

theorem single_endpoint_pair (F : Family p s q) (gap : q+4<4*p-(q*q+q+1)) (i j : Fin (4*p)) :
    smallEndpointWeight F i=smallEndpointWeight F j := by
  have h : IncidenceConstant F (fun u => (smallEndpointWeight F u : Int)) := by
    intro a b w e d
    dsimp only
    rw [small_weight_at_endpoint F e,small_weight_at_endpoint F d]
  exact Int.ofNat.inj (incidence_constants_are_constant F gap _ h i j)

private theorem positive_at (F : Family p s q) (w : Fin s) (pos : 0<coreNeighbors F w) :
    ∃ u : Fin (4*p), F.adjacent (.inl u) (.inr w)=true := by
  apply Classical.byContradiction
  intro none
  have zero (u : Fin (4*p)) : crossAdj F u w=0 := by
    simp [crossAdj,Bool.eq_false_iff.mpr (fun e => none ⟨u,e⟩)]
  have eq := sum_congr zero
  rw [sum_const,Nat.mul_zero] at eq
  change coreNeighbors F w=0 at eq
  omega

private theorem positive_on (F : Family p s q) {u : Fin (4*p)} {w : Fin s}
    (e : F.adjacent (.inl u) (.inr w)=true) : 0<coreNeighbors F w := by
  have le : crossAdj F u w≤finiteSum (fun i => crossAdj F i w) := by
    have go (l : List (Fin (4*p))) (h : u∈l) : crossAdj F u w≤onList (fun i => crossAdj F i w) l := by
      induction l with
      | nil => simp at h
      | cons a l ih =>
        rcases List.mem_cons.mp h with rfl|mem
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih mem) (Nat.le_add_left ..)
    exact go _ (List.mem_finRange _)
  change crossAdj F u w≤coreNeighbors F w at le
  have := show crossAdj F u w=1 by simp [crossAdj,e]
  omega

/-- Above the centered Gram bound, all positive exterior degrees lie in
one pair. At odd degree its distinct endpoint weights each divide the
number of core vertices, with the exact quotient equal to the class size. -/
theorem exterior_pair_divisors (F : Family p s q) (even : q%2=0) (gap : q+4<4*p-(q*q+q+1)) :
    ∃ a b : Nat, 0<a ∧ a<b ∧ a+b=4*p-(q*q+q+1) ∧
      (∀ w, coreNeighbors F w=0 ∨ coreNeighbors F w=a ∨ coreNeighbors F w=b) ∧
      a*finiteSum (weightGroup F a)=4*p ∧ b*finiteSum (weightGroup F b)=4*p := by
  let u : Fin (4*p) := ⟨0,by omega⟩
  obtain ⟨x,y,_,row,mass⟩ := core_gives_pair F u
  let a := min (coreNeighbors F x) (coreNeighbors F y)
  let b := max (coreNeighbors F x) (coreNeighbors F y)
  have ex := (row x).mpr (Or.inl rfl)
  have ey := (row y).mpr (Or.inr rfl)
  have xp := positive_on F ex
  have yp := positive_on F ey
  have small : smallEndpointWeight F u=a := by
    rw [small_weight_at_endpoint F ex]
    dsimp [a]
    omega
  have eprod : (q*q)%2=0 := by rw [Nat.mul_mod,even]
  have par : (q*q+q+1)%2=1 := by omega
  have ab : a<b := by dsimp [a,b]; omega
  have apos : 0<a := by dsimp [a]; omega
  have eq : a+b=4*p-(q*q+q+1) := by dsimp [a,b]; omega
  have classes (w) : coreNeighbors F w=0 ∨ coreNeighbors F w=a ∨ coreNeighbors F w=b := by
    by_cases z : coreNeighbors F w=0
    · exact Or.inl z
    obtain ⟨v,ed⟩ := positive_at F w (by omega)
    have same := single_endpoint_pair F gap v u
    rw [small,small_weight_at_endpoint F ed] at same
    have ub := positive_weight_below_sum F w (by omega)
    omega
  have count (w : Fin s) :
      a*weightGroup F a w+b*weightGroup F b w=coreNeighbors F w := by
    rcases classes w with h|h|h
    · simp [weightGroup,h,show (0:Nat)≠a by omega,show (0:Nat)≠b by omega]
    · simp [weightGroup,h,show a≠b by omega]
    · simp [weightGroup,h,show b≠a by omega]
  have total := sum_congr count
  rw [sum_add,sum_scale,sum_scale,total_core_neighbors] at total
  have balance := class_paired F a apos (by omega)
  rw [show 4*p-(q*q+q+1)-a=b by omega] at balance
  exact ⟨a,b,apos,ab,eq,classes,by omega,by omega⟩

#print axioms single_endpoint_pair
#print axioms exterior_pair_divisors

end Erdos552.ExteriorGraph
