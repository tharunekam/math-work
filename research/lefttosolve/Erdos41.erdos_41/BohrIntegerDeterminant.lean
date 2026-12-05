module
prelude
public import Init.Omega
public import Init.RCases
public import Init.Data.Int.Lemmas

@[expose] public section
namespace Erdos41.BohrIntegerDeterminant

/-- The integer residual for a rational rotation P/Q at the lattice
point (d,k). The scale Q need not be reduced. -/
def err (P Q d k : Int) := P*d-Q*k

private theorem small_multiple {Q n : Int} (pos : 0<Q)
    (lo : -Q<Q*n) (hi : Q*n<Q) : n=0 := by
  rcases Int.le_total n 0 with hn|hp
  · rcases Classical.em (n=0) with hz|hz
    · exact hz
    · have neg : n≤-1 := by omega
      have bound := Int.mul_le_mul_of_nonneg_left neg (show 0≤Q by omega)
      have e : Q*(-1) = -Q := by simp
      omega
  · rcases Classical.em (n=0) with hz|hz
    · exact hz
    · have one : 1≤n := by omega
      have bound := Int.mul_le_mul_of_nonneg_left one (show 0≤Q by omega)
      have e : Q*1=Q := by simp
      omega

/-- The cross-residual is Q times an integer determinant, so strict
confinement between -Q and Q forces exact collinearity. -/
theorem determinant_zero {P Q a b d k : Int} (pos : 0<Q)
    (lo : -Q < d*err P Q a b-a*err P Q d k)
    (hi : d*err P Q a b-a*err P Q d k < Q) : a*k=b*d := by
  have e : Q*(a*k-b*d)=d*err P Q a b-a*err P Q d k := by
    unfold err
    simp only [Int.mul_sub]
    have h1 : d*(P*a)=a*(P*d) := by simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    have h2 : d*(Q*b)=Q*(b*d) := by simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    have h3 : a*(Q*k)=Q*(a*k) := by simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  rw [← e] at lo hi
  have h := small_multiple pos lo hi
  omega

/-- Every collinear integer point is a multiple of a primitive
lattice vector. Its signed approximation error scales by the same
integer; this is the refinement to the physical-scale inverse theorem. -/
theorem primitive_index {P Q q p d k u v : Int} (certificate : u*q+v*p=1)
    (collinear : q*k=p*d) :
    ∃ j, d=q*j ∧ k=p*j ∧ err P Q d k=j*err P Q q p := by
  let j := u*d+v*k
  have hd : d=q*j := by
    calc
      d=d*(u*q+v*p) := by rw [certificate,Int.mul_one]
      _=q*(u*d)+v*(p*d) := by rw [Int.mul_add]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      _=q*(u*d)+v*(q*k) := by rw [collinear]
      _=q*j := by unfold j; rw [Int.mul_add]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have hk : k=p*j := by
    calc
      k=k*(u*q+v*p) := by rw [certificate,Int.mul_one]
      _=u*(q*k)+p*(v*k) := by rw [Int.mul_add]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      _=u*(p*d)+p*(v*k) := by rw [collinear]
      _=p*j := by unfold j; rw [Int.mul_add]; simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  refine ⟨j,hd,hk,?_⟩
  unfold err
  rw [hd,hk,Int.mul_sub]
  congr 1 <;> simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem short_arc_index {P Q q p d k u v : Int} (pos : 0<Q)
    (certificate : u*q+v*p=1)
    (lo : -Q < d*err P Q q p-q*err P Q d k)
    (hi : d*err P Q q p-q*err P Q d k < Q) :
    ∃ j, d=q*j ∧ k=p*j ∧ err P Q d k=j*err P Q q p :=
  primitive_index certificate (determinant_zero pos lo hi)

end Erdos41.BohrIntegerDeterminant
#print axioms Erdos41.BohrIntegerDeterminant.determinant_zero
#print axioms Erdos41.BohrIntegerDeterminant.primitive_index
#print axioms Erdos41.BohrIntegerDeterminant.short_arc_index
