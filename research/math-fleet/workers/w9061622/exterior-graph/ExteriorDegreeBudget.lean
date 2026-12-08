module
public import ExteriorWalkBounds
import all LowExteriorHosts
@[expose] public section
namespace Erdos552.ExteriorGraph
variable {p s q : Nat}

private def outerMixed (F : Family p s q) :=
  finiteSum (fun w => coreNeighbors F w * outerDegree F w)

private theorem mixed_sum (F : Family p s q) :
    (q+1)*(8*p)+outerMixed F = s*(4*p) := by
  have eq:=sum_congr (exterior_neighbor_equation F)
  rw [sum_add,sum_scale,total_core_neighbors,sum_outer_apply,sum_const] at eq
  exact eq

private theorem weighted_sum (F : Family p s q) :
    (q+1)*outerMixed F+finiteSum (fun w=>coreNeighbors F w*exteriorApply F (outerDegree F) w) =
      (4*p)*outerMass F := by
  have entry (w : Fin s) : (q+1)*(coreNeighbors F w*outerDegree F w)+
      outerDegree F w*exteriorApply F (coreNeighbors F) w = (4*p)*outerDegree F w := by
    have h:=congrArg (fun z => z*outerDegree F w) (exterior_neighbor_equation F w)
    grind only
  have eq:=sum_congr entry
  rw [sum_add,sum_scale,sum_scale,outer_symmetric_pairing] at eq
  exact eq

theorem exterior_mass_upper (F : Family p s q) (hp : 0<p) :
    outerMass F + 2*(q+1)*(q+2)+(4*p-(q*q+q+1))+2 ≤ (q+4)*s := by
  let P:=4*p
  let L:=4*p-(q*q+q+1)
  let t:=outerMixed F
  let m:=outerMass F
  let e:=finiteSum (fun w=>coreNeighbors F w*exteriorApply F (outerDegree F) w)
  have pair:=mixed_sum F
  change (q+1)*(8*p)+t=s*P at pair
  have mixed:=weighted_sum F
  change (q+1)*t+e=P*m at mixed
  have entry (w : Fin s) :
      (coreNeighbors F w)^2 + coreNeighbors F w*exteriorApply F (outerDegree F) w + coreNeighbors F w ≤
        s*coreNeighbors F w+coreNeighbors F w*outerDegree F w := by
    have bound:=Nat.mul_le_mul_left (coreNeighbors F w) (exterior_walk_budget F w)
    simpa only [Nat.mul_add,Nat.pow_two,Nat.mul_one,Nat.mul_comm s] using bound
  have bound:=sum_mono entry
  rw [sum_add,sum_add,sum_add,sum_scale,total_core_neighbors,exterior_degree_norm] at bound
  change P*L+e+8*p ≤ s*(8*p)+t at bound
  have step := Nat.add_le_add_right bound ((q+1)*t)
  have zL : P*L+e+8*p+(q+1)*t=P*L+P*m+8*p := by rw [←mixed]; grind only
  have zR : s*(8*p)+t+(q+1)*t=s*(8*p)+(q+2)*t := by grind only
  rw [zL,zR] at step
  have step' := Nat.add_le_add_right step ((q+2)*((q+1)*(8*p)))
  have left : P*L+P*m+8*p+(q+2)*((q+1)*(8*p))=(m+2*(q+1)*(q+2)+L+2)*P := by dsimp [P]; grind only
  have right : s*(8*p)+(q+2)*t+(q+2)*((q+1)*(8*p))=((q+4)*s)*P := by
    calc _=s*(8*p)+(q+2)*((q+1)*(8*p)+t) := by grind only
         _=_ := by rw [pair]; dsimp [P]; grind only
  rw [left,right] at step'
  exact Nat.le_of_mul_le_mul_right step' (by dsimp [P]; omega)

theorem exterior_mass_lower (F : Family p s q) (hp : 0<p) :
    (q+1)*s ≤ 2*(q+1)^2 + outerMass F := by
  have entry (w : Fin s) : (q+1)*(coreNeighbors F w*outerDegree F w) ≤ (4*p)*outerDegree F w := by
    have lim : (q+1)*coreNeighbors F w≤4*p := Nat.le.intro (exterior_neighbor_equation F w)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (outerDegree F w) lim
  have h := sum_mono entry
  rw [sum_scale,sum_scale] at h
  change (q+1)*outerMixed F≤(4*p)*outerMass F at h
  have mixed := mixed_sum F
  have step := Nat.add_le_add_left h ((q+1)*((q+1)*(8*p)))
  have left : (q+1)*((q+1)*(8*p))+(q+1)*outerMixed F = ((q+1)*s)*(4*p) := by
    rw [← Nat.mul_add,mixed]; grind only
  have right : (q+1)*((q+1)*(8*p))+(4*p)*outerMass F=(2*(q+1)^2+outerMass F)*(4*p) := by grind only
  rw [left,right] at step
  exact Nat.le_of_mul_le_mul_right step (by omega)

theorem exterior_absent_pairs (F : Family p s q) :
    8*p ≤ s*(s-1) := by
  have h:=exterior_wedge_moment F
  have each (u : Fin s) : outerDegree F u≤(outerDegree F u)^2 := Nat.le_self_pow (by decide) _
  have square:=sum_mono each
  change outerMass F ≤ _ at square
  cases s with
  | zero => simp at *; omega
  | succ n =>
    have id : (n+1)*(n+1)= (n+1)*n+(n+1) := by grind only
    rw [id] at h
    simp only [Nat.add_sub_cancel]
    omega

theorem exterior_wedge_bound (F : Family p s q) :
    outerMass F*(outerMass F-s) ≤ s*(s*(s-1)-8*p) := by
  have present:=exterior_absent_pairs F
  have sec:=exterior_wedge_moment F
  have cauchy:=vertex_sum_square (outerDegree F)
  change (outerMass F)^2 ≤ s*finiteSum (fun i => (outerDegree F i)^2) at cauchy
  have sz : s*(s-1)+s=s*s := by cases s <;> simp [Nat.mul_add]
  rw [←sz] at sec
  have cap : finiteSum (fun i=>(outerDegree F i)^2) ≤ outerMass F+(s*(s-1)-8*p) := by omega
  have total := Nat.le_trans cauchy (Nat.mul_le_mul_left s cap)
  rw [Nat.mul_add] at total
  by_cases le : s≤outerMass F
  · have split : outerMass F=s+(outerMass F-s) := by omega
    have square : (outerMass F)^2= s*outerMass F+outerMass F*(outerMass F-s) := by
      calc _=outerMass F*(s+(outerMass F-s)) := by rw [←split,Nat.pow_two]
           _=_ := by grind only
    rw [square] at total
    omega
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le)]

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.exterior_mass_upper
#print axioms Erdos552.ExteriorGraph.exterior_mass_lower
#print axioms Erdos552.ExteriorGraph.exterior_absent_pairs
#print axioms Erdos552.ExteriorGraph.exterior_wedge_bound
