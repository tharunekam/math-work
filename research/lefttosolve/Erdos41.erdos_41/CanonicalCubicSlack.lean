module
prelude
public import CanonicalDeletionPersistence

@[expose] public section
namespace Erdos41.CanonicalCubicSlack

/-- A multiplicative comparison at the start of a tail persists throughout
it when the original-rank slope on the left is no greater than the right. -/
theorem shift (r j t L Q : Nat) (slope : Q≤L) (start : Q*(r+t)≤L*(r+1)) :
    Q*(r+j+t)≤L*(r+j+1) := by
  calc
    Q*(r+j+t) = Q*(r+t)+Q*j := by rw [←Nat.mul_add]; ac_rfl
    _ ≤ L*(r+1)+L*j := Nat.add_le_add start (Nat.mul_le_mul_right j slope)
    _ = L*(r+j+1) := by rw [←Nat.mul_add]; ac_rfl

theorem cubic (a n N U V D L Q : Nat) (vp : 0<V) (qp : 0<Q)
    (price : V*a≤U*n^3) (width : Q*n≤L*N) (factor : U*L^3≤D*V*Q^3) :
    a≤D*N^3 := by
  have cubes := Nat.pow_le_pow_left width 3
  have inequality : (V*Q^3)*a≤(V*Q^3)*(D*N^3) := calc
    (V*Q^3)*a = (V*a)*Q^3 := by ac_rfl
    _ ≤ (U*n^3)*Q^3 := Nat.mul_le_mul_right _ price
    _ = U*(Q*n)^3 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ U*(L*N)^3 := Nat.mul_le_mul_left _ cubes
    _ = (U*L^3)*N^3 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (D*V*Q^3)*N^3 := Nat.mul_le_mul_right _ factor
    _ = (V*Q^3)*(D*N^3) := by ac_rfl
  by_cases yes : a≤D*N^3
  · exact yes
  · have gt := Nat.mul_lt_mul_of_pos_left (show D*N^3<a by omega)
        (Nat.mul_pos vp (Nat.pow_pos qp) : 0<V*Q^3)
    omega

/-- An integer cubic deadline with any rational margin tolerates an explicit
linear number of arbitrary deletions beyond the missing site's rank. -/
theorem resilient (D U V L Q : Nat)
    (s : FrontierCanonicalPath.Node (fun n => D*n^3)) (empty : s.row=[])
    (i x : Nat) (above : ∀j,j<i → FrontierCanonicalPath.seq s j<x)
    (gap : x<FrontierCanonicalPath.seq s i) (zs : List Nat) (later : ∀j∈zs,i≤j)
    (vp : 0<V) (qp : 0<Q) (slope : Q≤L) (factor : U*L^3≤D*V*Q^3)
    (margin : Q*(s.depth+i+1+zs.length)≤L*(s.depth+i+2))
    (price : ∀j,V*FrontierCanonicalPath.seq s (i+j)≤U*(s.depth+i+j+1)^3) :
    ¬PrefixTransplant.B3 (fun y => y=x ∨ ∃j,j∉zs ∧ FrontierCanonicalPath.seq s j=y) := by
  apply CanonicalDeletionPersistence.robust s empty i x above gap zs later
  intro j
  have sh := shift (s.depth+i+1) j zs.length L Q slope margin
  have one : s.depth+i+1+j+zs.length = s.depth+i+(j+zs.length)+1 := by omega
  have two : s.depth+i+1+j+1 = s.depth+i+j+2 := by omega
  rw [one,two] at sh
  have h := cubic _ _ _ U V D L Q vp qp (price (j+zs.length)) sh factor
  simpa only [Nat.add_assoc] using h

end Erdos41.CanonicalCubicSlack
#print axioms Erdos41.CanonicalCubicSlack.shift
#print axioms Erdos41.CanonicalCubicSlack.cubic
#print axioms Erdos41.CanonicalCubicSlack.resilient
