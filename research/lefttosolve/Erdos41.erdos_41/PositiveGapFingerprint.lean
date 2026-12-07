module
prelude
public import PositiveGapGeometry
public import Init.Omega

@[expose] public section
namespace Erdos41.PositiveGapFingerprint
open PositiveGapGeometry

private theorem pair_roles {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {u v w x p q : Nat} (hu : P u) (hv : P v) (hw : P w) (hx : P x)
    (hp : P p) (hq : P q) (uv : v<u) (wx : x<w) (pq : p≠q)
    (eq : w+v+q=x+u+p) :
    (u=w ∧ v=p ∧ x=q) ∨ (v=x ∧ u=q ∧ w=p) := by
  rcases old_adjacent hP hu hv hw hx hp hq (by omega) (by omega) pq eq with head|tail
  · have same := gap_unique hP hp hq hv hx pq (by omega)
    omega
  · have same := gap_unique hP hp hq hw hu pq (by omega)
    omega

/-- Three positive gap queries around a three-edge path fix all six
representing endpoints, including when the missing corner has equal endpoints. -/
theorem unique {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d u v w x y z : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hu : P u) (hv : P v) (hw : P w) (hx : P x) (hy : P y) (hz : P z)
    (ab : b<a) (ac : c<a) (db : b<d) (bc : b≠c) (da : d≠a)
    (uv : v<u) (wx : x<w) (yz : z<y)
    (horizontal : w+v+c=x+u+b) (vertical : y+v+a=z+u+d) :
    u=a ∧ v=b ∧ w=a ∧ x=c ∧ y=d ∧ z=b := by
  have l := pair_roles hP hu hv hw hx hb hc uv wx bc horizontal
  have r := pair_roles hP hu hv hy hz hd ha uv yz da vertical
  omega

end Erdos41.PositiveGapFingerprint
#print axioms Erdos41.PositiveGapFingerprint.unique
