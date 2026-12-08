module
public import ExteriorCoreNorm
public import LowExteriorHosts
import all ExteriorCoreNorm
import all LowExteriorHosts
@[expose] public section
namespace Erdos552.ExteriorGraph
variable {p s q : Nat}

def outerDegree (F : Family p s q) (v : Fin s) := finiteSum (exteriorAdj F v)
def outerMass (F : Family p s q) := finiteSum (outerDegree F)

theorem outer_symmetric_pairing (F : Family p s q) (x y : Fin s → Nat) :
    finiteSum (fun i => x i*exteriorApply F y i)=finiteSum (fun j => y j*exteriorApply F x j) := by
  have row (i : Fin s) : x i*exteriorApply F y i=finiteSum (fun j=> x i*(exteriorAdj F i j*y j)) :=
    (sum_scale _ _).symm
  rw [sum_congr row,sum_swap]
  apply sum_congr
  intro j
  unfold exteriorApply
  rw [← sum_scale]
  apply sum_congr
  intro i
  have h : exteriorAdj F i j=exteriorAdj F j i := congrArg Bool.toNat (F.symmetric (.inr i) (.inr j))
  rw [h]
  grind only

theorem sum_outer_apply (F : Family p s q) (x : Fin s → Nat) :
    finiteSum (exteriorApply F x) = finiteSum (fun j=> x j*outerDegree F j) := by
  have eq := outer_symmetric_pairing F (fun _ => 1) x
  simp only [Nat.one_mul] at eq
  refine eq.trans (sum_congr (fun j => ?_))
  have value : exteriorApply F (fun _ => 1) j = outerDegree F j := by
    unfold exteriorApply outerDegree
    exact sum_congr (fun v => Nat.mul_one (exteriorAdj F j v))
  rw [value]

private theorem diagonal_exterior_walk (F : Family p s q) (u : Fin s) :
    walks F (.inr u) (.inr u) = coreNeighbors F u+outerDegree F u := by
  have back (v : Vertex p s) : (F.adjacent (.inr u) v).toNat*(F.adjacent v (.inr u)).toNat =
      (F.adjacent v (.inr u)).toNat := by
    rw [F.symmetric (.inr u) v]; cases F.adjacent v (.inr u) <;> decide
  unfold walks
  rw [sum_congr (fun i => back (.inl i)),sum_congr (fun v => back (.inr v))]
  congr 1
  apply sum_congr
  intro v
  exact congrArg Bool.toNat (F.symmetric (.inr v) (.inr u))

private theorem exterior_walk_row (F : Family p s q) (u : Fin s) :
    finiteSum (fun v => walks F (.inr u) (.inr v)) =
      2*coreNeighbors F u + exteriorApply F (outerDegree F) u := by
  unfold walks
  rw [sum_add,sum_swap,sum_swap (fun (v : Fin s) (w : Fin s) =>
    (F.adjacent (.inr u) (.inr w)).toNat*(F.adjacent (.inr w) (.inr v)).toNat)]
  congr 1
  · have row (i : Fin (4*p)) : finiteSum (fun v : Fin s =>
        (F.adjacent (.inr u) (.inl i)).toNat*(F.adjacent (.inl i) (.inr v)).toNat) =
        2*crossAdj F i u := by
      rw [sum_scale,F.exteriorDegree i,F.symmetric (.inr u) (.inl i),Nat.mul_comm]
      rfl
    rw [sum_congr row,sum_scale]
    rfl
  · apply sum_congr
    intro v
    exact sum_scale _ _

/-- A marked core neighbor excludes an extra exterior endpoint from all
possible nonreturning exterior two-walks from u. -/
theorem exterior_walk_budget (F : Family p s q) (u : Fin s) :
    coreNeighbors F u+exteriorApply F (outerDegree F) u+1≤s+outerDegree F u := by
  have entries (v : Fin s) :
      walks F (.inr u) (.inr v)+(if v=u then 1 else 0) ≤
      1+(coreNeighbors F u+outerDegree F u)*(if v=u then 1 else 0) := by
    by_cases h : v=u
    · subst v
      simp [diagonal_exterior_walk,Nat.add_comm]
    · have ne : (Sum.inr u : Vertex p s) ≠ .inr v := by simpa using Ne.symm h
      by_cases hz : ∃ w,F.adjacent (.inr u) w=true ∧ F.adjacent (.inr v) w=true
      · simp [h,unique_walk_count F ne hz]
      · simp [h,no_walk_count F hz]
  have upper := sum_mono entries
  rw [sum_add,sum_add,sum_scale,sum_const,sum_delta,Nat.mul_one,Nat.mul_one,exterior_walk_row] at upper
  omega

private theorem two_product (a b : Nat) : 2*(a*b)≤a^2+b^2 := by
  rcases Nat.le_total a b with h|h
  · let t:=b-a
    have z : b=a+t := by omega
    have eq : a^2+b^2=2*(a*b)+t^2 := by rw [z]; grind only
    omega
  · let t:=a-b
    have z : a=b+t := by omega
    have eq : a^2+b^2=2*(a*b)+t^2 := by rw [z]; grind only
    omega

/-- Cauchy-Schwarz for the unweighted natural-valued vertex sum. -/
theorem vertex_sum_square {n : Nat} (f : Fin n → Nat) :
    (finiteSum f)^2 ≤ n*finiteSum (fun i => (f i)^2) := by
  let sq:=finiteSum (fun i => (f i)^2)
  have row (i : Fin n) : (2*f i)*finiteSum f ≤ n*(f i)^2 + sq := by
    have bound := sum_mono (fun j => two_product (f i) (f j))
    rw [sum_scale,sum_scale,sum_add,sum_const] at bound
    change _ ≤ _+sq at bound
    simpa only [Nat.mul_assoc] using bound
  have all := sum_mono row
  have left : finiteSum (fun i => 2*f i*finiteSum f) = 2*(finiteSum f)^2 := by
    calc
      _ = finiteSum (fun i => (2*finiteSum f)*f i) := sum_congr (fun _ => by grind only)
      _ = _ := by rw [sum_scale]; grind only
  rw [left,sum_add,sum_scale,sum_const] at all
  change 2*(finiteSum f)^2≤n*sq+n*sq at all
  change (finiteSum f)^2≤n*sq
  omega

/-- Global strengthened second-moment count on exterior degrees. -/
theorem exterior_wedge_moment (F : Family p s q) :
    finiteSum (fun w => (outerDegree F w)^2)+8*p+s ≤ s*s+outerMass F := by
  have h := sum_mono (exterior_walk_budget F)
  rw [sum_add,sum_add,sum_add,sum_const,sum_const,total_core_neighbors,sum_outer_apply] at h
  have sq := sum_congr (fun w : Fin s => (Nat.pow_two (outerDegree F w)).symm)
  rw [sq] at h
  change _ ≤ s*s+finiteSum (outerDegree F)
  omega

/-- The principal column inequality with exact integral scale. -/
theorem principal_mass_cauchy (F : Family p s q) (hp : 0<p) :
    16*p≤s*(4*p-(q*q+q+1)) := by
  have h := vertex_sum_square (coreNeighbors F)
  rw [total_core_neighbors,exterior_degree_norm] at h
  let L:=4*p-(q*q+q+1)
  have lhs : (8*p)^2=(16*p)*(4*p) := by grind only
  have rhs : s*(4*p*L)=(s*L)*(4*p) := by grind only
  change (8*p)^2≤s*(4*p*L) at h
  rw [lhs,rhs] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.exterior_walk_budget
#print axioms Erdos552.ExteriorGraph.exterior_wedge_moment
#print axioms Erdos552.ExteriorGraph.principal_mass_cauchy
