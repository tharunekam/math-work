import TuranComparison

/-! A minimum degree forces the elementary order bound for a quadrilateral-free
graph. The statement applies to graphs with unequal degrees. -/
namespace Ramsey552.ApexMinimum
open EdgePentagons HostDeletion TuranComparison

private theorem total_lower (n : Nat) (f : Nat → Int) (d : Int)
    (h : ∀ i<n, d≤f i) : (n:Int)*d≤CutIncidence.total n f := by
  induction n with
  | zero => simp [CutIncidence.total]
  | succ n ih =>
    have left := ih (fun i hi => h i (by omega))
    have right := h n (by omega)
    simp only [CutIncidence.total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

/-- Count the directed edges of a graph of known minimum degree. -/
theorem directed_lower {n : Nat} (g : Graph (Fin n)) (d : Int)
    (h : ∀v,d≤nbr g v id) : (n:Int)*d≤directed g := by
  unfold directed edges sumF
  apply total_lower
  intro i hi
  simpa only [dif_pos hi,id_eq] using h ⟨i,hi⟩

/-- Any nonempty quadrilateral-free graph of minimum degree at least d
has at least d(d−1)+1 vertices. -/
theorem order {n : Nat} (g : Graph (Fin n)) {d : Int} (positive : 0<n) (one : 1≤d)
    (minimum : (n:Int)*d≤directed g) : d*(d-1)+1≤(n:Int) := by
  let E := directed g
  let N : Int := n
  have P : 0<N := by dsimp [N];omega
  have sq := inside g id (fun _ _ e => e)
  change E*E≤N*(E+N*(N-1)) at sq
  change N*d≤E at minimum
  have atLeast := Int.mul_le_mul_of_nonneg_left one (show 0≤N by omega)
  rw [Int.mul_one] at atLeast
  have monotone := Int.mul_nonneg (show 0≤E-N*d by omega)
    (show 0≤E+N*d-N by omega)
  have formula :
      (E-N*d)*(E+N*d-N)+N*N*(d*(d-1)-N+1)=E*E-N*(E+N*(N-1)) := by grind
  change d*(d-1)+1≤N
  by_cases bound : d*(d-1)+1≤N
  · exact bound
  · have bad := Int.mul_pos (Int.mul_pos P P) (show 0<d*(d-1)-N+1 by omega)
    omega

/-- On m+p+1 vertices below p²+p+1, minimum degree p+1 contradicts the
quadrilateral-free order bound. -/
theorem forces_low_degree {m p : Nat} (below : m<p*p)
    (g : Graph (Fin (m+p+1))) :
    ¬ ((m+p+1:Nat):Int)*(p+1)≤directed g := by
  intro large
  have bound := order g (d:=(p:Int)+1) (by omega) (by omega) large
  have cap : (m:Int)<(p:Int)*p := by exact_mod_cast below
  simp only [Int.natCast_add,Int.natCast_one] at bound
  rw [show (p:Int)+1-1=p by omega,Int.add_mul,Int.one_mul] at bound
  omega

#print axioms directed_lower
#print axioms order
#print axioms forces_low_degree
end Ramsey552.ApexMinimum
