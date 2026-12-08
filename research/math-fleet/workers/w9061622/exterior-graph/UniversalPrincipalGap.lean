module

public import ExteriorClassBalance
public import ExteriorWalkBounds
import all ExteriorClassBalance
import all EquitableClassWedges
import all LowExteriorHosts

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem exterior_degree_square (F : Family p s q) (w : Fin s) :
    finiteSum (fun u => exteriorAdj F w u*exteriorAdj F u w)=outerDegree F w := by
  apply sum_congr
  intro u
  unfold exteriorAdj
  rw [F.symmetric (.inr u) (.inr w)]
  cases F.adjacent (.inr w) (.inr u) <;> decide

/-- A weighted row bound on the square of exterior adjacency, with no
restriction on the degrees of the exterior vertices. -/
theorem weighted_exterior_walk_bound (F : Family p s q) (w : Fin s) (g : Fin s→Nat) :
    exteriorApply F (exteriorApply F g) w≤finiteSum g+outerDegree F w*g w := by
  have expand : exteriorApply F (exteriorApply F g) w=
      finiteSum (fun v => finiteSum (fun u => exteriorAdj F w u*exteriorAdj F u v)*g v) := by
    unfold exteriorApply
    simp only [←sum_scale]
    rw [sum_swap]
    apply sum_congr
    intro v
    rw [Nat.mul_comm,←sum_scale]
    exact sum_congr (fun _ => by ac_rfl)
  have entry (v : Fin s) : finiteSum (fun u => exteriorAdj F w u*exteriorAdj F u v)*g v≤
      g v+(if v=w then outerDegree F w*g w else 0) := by
    by_cases eq : v=w
    · subst v; rw [exterior_degree_square,if_pos rfl]; omega
    · have h := Nat.mul_le_mul_right (g v) (outer_codegree F (Ne.symm eq))
      simpa [eq] using h
  have sum := sum_mono entry
  rwa [←expand,sum_add,weighted_single] at sum

private theorem neighbor_second_moment (F : Family p s q) (w : Fin s) :
    (q+1)*exteriorApply F (coreNeighbors F) w+
      exteriorApply F (exteriorApply F (coreNeighbors F)) w=4*p*outerDegree F w := by
  have h (v : Fin s) := congrArg (fun n => exteriorAdj F w v*n) (exterior_neighbor_equation F v)
  have eq (v : Fin s) : (q+1)*(exteriorAdj F w v*coreNeighbors F v)+
      exteriorAdj F w v*exteriorApply F (coreNeighbors F) v=4*p*exteriorAdj F w v := by
    specialize h v
    rw [Nat.mul_add] at h
    calc _ = exteriorAdj F w v*((q+1)*coreNeighbors F v)+exteriorAdj F w v*exteriorApply F (coreNeighbors F) v := by ac_rfl
         _ = _ := h.trans (Nat.mul_comm ..)
  have total := sum_congr eq
  rw [sum_add,sum_scale,sum_scale] at total
  exact total

/-- Every exterior vertex with positive core degree has at most q+2
neighbors in the exterior. The bound counts neighbors of all exterior weights. -/
theorem occupied_exterior_degree_bound (F : Family p s q) (qmin : 2≤q) (w : Fin s) (pos : 0<coreNeighbors F w) :
    outerDegree F w≤q+2 := by
  let M := 4*p
  let k := coreNeighbors F w
  let d := outerDegree F w
  let n := exteriorApply F (coreNeighbors F) w
  let t := exteriorApply F (exteriorApply F (coreNeighbors F)) w
  have first : (q+1)*k+n=M := exterior_neighbor_equation F w
  have second : (q+1)*n+t=M*d := neighbor_second_moment F w
  have upper := weighted_exterior_walk_bound F w (coreNeighbors F)
  rw [total_core_neighbors] at upper
  change t≤8*p+d*k at upper
  have doubled : 8*p=2*M := by dsimp [M]; omega
  rw [doubled] at upper
  have largeM : k≤M := by
    have lb := Nat.mul_le_mul_right k (show 1≤q+1 by omega)
    rw [Nat.one_mul] at lb
    omega
  change 0<k at pos
  change d≤q+2
  apply Classical.byContradiction
  intro no
  have dpos : q+3≤d := by omega
  have back : M*(q+3)+d*k≤M*d+(q+3)*k := by
    obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le largeM
    obtain ⟨z,f⟩ := Nat.exists_eq_add_of_le dpos
    rw [e,f]
    have eq : (k+h)*(q+3+z)+(q+3)*k=((k+h)*(q+3)+(q+3+z)*k)+h*z := by grind only
    omega
  have mulFirst := congrArg (fun v => (q+1)*v) first
  change (q+1)*((q+1)*k+n)=(q+1)*M at mulFirst
  have limit : (q+1)*(q+1)*k≤(q+3)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc] at mulFirst
    have exactForm : M*d+(q+1)*(q+1)*k≤M*(q+3)+d*k := by
      have id : M*(q+3)=(q+1)*M+2*M := by grind only
      omega
    omega
  have small := Nat.le_of_mul_le_mul_right limit pos
  have sq : (q+1)*(q+1)=q*q+2*q+1 := by grind only
  have square := Nat.mul_le_mul_right q qmin
  omega

private theorem exists_minimum {P : Nat→Prop} {t : Nat} (h : P t) :
    ∃ a, P a ∧ ∀ j, P j→a≤j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lower : ∃ j,j<t ∧ P j
    · obtain ⟨j,lt,v⟩ := lower
      exact ih j lt v
    · exact ⟨t,h,fun j v => Nat.le_of_not_gt (fun lt => lower ⟨j,lt,v⟩)⟩

/-- The principal exterior-incidence Gram eigenvalue strictly exceeds the
quotient degree, for every nonempty two-exterior family with q at least two. -/
theorem universal_principal_gap (F : Family p s q) (hp : 0<p) (qmin : 2≤q) :
    q<4*p-(q*q+q+1) := by
  let L := 4*p-(q*q+q+1)
  let M := 4*p
  let P := fun c : Nat => 0<c ∧ ∃ w, coreNeighbors F w=c
  let i : Fin (4*p) := ⟨0,by omega⟩
  obtain ⟨u,v,_,rows,_⟩ := core_gives_pair F i
  have populated : P (coreNeighbors F u) := ⟨positive_at_edge F ((rows u).mpr (Or.inl rfl)),u,rfl⟩
  obtain ⟨a,⟨apos,w,wa⟩,least⟩ := exists_minimum populated
  have cap (j : Fin s) : coreNeighbors F j≤L-a := by
    by_cases inactive : coreNeighbors F j=0
    · omega
    obtain ⟨i,ed⟩ := has_core_neighbor F j (by omega)
    obtain ⟨x,y,_,row,mass⟩ := core_gives_pair F i
    have xl := least _ ⟨positive_at_edge F ((row x).mpr (Or.inl rfl)),x,rfl⟩
    have yl := least _ ⟨positive_at_edge F ((row y).mpr (Or.inr rfl)),y,rfl⟩
    change coreNeighbors F x+coreNeighbors F y=L at mass
    rcases (row j).mp ed with eq|eq <;> rw [eq] <;> omega
  have neighbors : exteriorApply F (coreNeighbors F) w≤(L-a)*outerDegree F w := by
    unfold exteriorApply outerDegree
    rw [←sum_scale]
    exact sum_mono (fun v => by simpa only [Nat.mul_comm (L-a)] using Nat.mul_le_mul_left (exteriorAdj F w v) (cap v))
  have upper := occupied_exterior_degree_bound F qmin w (by omega)
  have actual := exterior_neighbor_equation F w
  rw [wa] at actual
  have covered := Nat.le_trans neighbors (Nat.mul_le_mul_left (L-a) upper)
  have pos := principal_positive F hp
  have decomp : q*q+q+1+L=4*p := by dsimp [L]; omega
  have aSmall : a≤L := by have ca := cap w; rw [wa] at ca; omega
  have val : (q+1)*a+(L-a)*(q+2)+a=L*(q+2) := by
    conv => rhs; rw [←Nat.sub_add_cancel aSmall]
    grind only
  have lb : q*q+q+1+a≤(q+1)*L := by
    have z : L*(q+2)=(q+1)*L+L := by grind only
    omega
  change q<L
  apply Classical.byContradiction
  intro no
  have smaller := Nat.mul_le_mul_left (q+1) (Nat.le_of_not_gt no)
  have mul : (q+1)*q=q*q+q := by grind only
  omega

#print axioms occupied_exterior_degree_bound
#print axioms universal_principal_gap

end Erdos552.ExteriorGraph
