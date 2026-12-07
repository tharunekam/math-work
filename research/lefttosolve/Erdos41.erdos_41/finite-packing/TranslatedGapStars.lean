module
prelude
public import PositiveGapWord
public import Init.Omega

@[expose] public section
namespace Erdos41.TranslatedGapStars
open PositiveGapGeometry PositiveGapWord

/-- An old displacement between two directed gap labels fixes their roles. -/
theorem roles {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {u v w x p q : Nat} (hu : P u) (hv : P v) (hw : P w) (hx : P x)
    (hp : P p) (hq : P q) (uv : u≠v) (wx : w≠x) (pq : p≠q)
    (eq : w+v+q=x+u+p) :
    (u=w ∧ v=p ∧ x=q) ∨ (v=x ∧ u=q ∧ w=p) := by
  rcases old_adjacent hP hu hv hw hx hp hq uv wx pq eq with head|tail
  · have h := gap_unique hP hp hq hv hx pq (by omega)
    omega
  · have h := gap_unique hP hp hq hw hu pq (by omega)
    omega

/-- Three distinct leaf labels on a signed star align the three translations exactly. -/
theorem three {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c u v w x y z : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hu : P u) (hv : P v)
    (hw : P w) (hx : P x) (hy : P y) (hz : P z)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) (wx : w≠x) (yz : y≠z)
    (second : w+v+b=x+u+a) (third : y+v+c=z+u+a) :
    v=a ∧ x=b ∧ z=c ∧ u=w ∧ u=y := by
  have l := roles hP hu hv hw hx ha hb uv wx ab second
  have r := roles hP hu hv hy hz ha hc uv yz ac third
  omega

/-- A nonzero old translation can only use the low end of one source row or
the high end of one source column, with the other endpoint outside both. -/
theorem native {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b u v i j : Nat} (ha : P a) (hb : P b) (hu : P u) (hv : P v)
    (hi : P i) (hj : P j) (ij : i≠j) (ab : b<a) (uv : v<u)
    (eq : (a:Int)-b+(j-i)=(u:Int)-v) :
    (a=i ∧ u=j ∧ v=b ∧ b<i ∧ b<j) ∨ (b=j ∧ v=i ∧ u=a ∧ i<a ∧ j<a) := by
  have h := roles hP ha hb hu hv hj hi (by omega) (by omega) (Ne.symm ij) (by omega)
  omega

/-- Any list of finite-source edges simultaneously shifted into the full true
gap set has at most twice the number of underlying source sites. -/
theorem finite_overlap {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    (sites : List Nat) (edges : List Edge) (distinct : edges.Nodup)
    (covered : ∀e∈edges,e.1∈sites ∧ e.2∈sites)
    (valid : ∀e∈edges,P e.1 ∧ P e.2 ∧ e.2<e.1)
    (s : Int) (nonzero : s≠0) (survives : ∀e∈edges,Occurs P ((e.1:Int)-e.2+s)) :
    edges.length≤2*sites.length := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨a,b,c,d,ab,ac,db,fixes⟩ := certificate hP sites edges distinct covered valid many
  exact nonzero (fixes s (survives _ ab) (survives _ ac) (survives _ db))

end Erdos41.TranslatedGapStars
#print axioms Erdos41.TranslatedGapStars.roles
#print axioms Erdos41.TranslatedGapStars.three
#print axioms Erdos41.TranslatedGapStars.native
#print axioms Erdos41.TranslatedGapStars.finite_overlap
