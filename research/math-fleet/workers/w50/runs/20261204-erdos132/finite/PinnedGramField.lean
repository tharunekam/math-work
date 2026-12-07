import PinnedGramCramer
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Ring.GrindInstances

namespace Erdos132.PinnedGramField
open Erdos132.PinnedGramCramer

variable {F : Type*} [Field F]

private theorem det_mem (K : Subfield F) {a b c d e f g h i : F}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) (he : e ∈ K)
    (hf : f ∈ K) (hg : g ∈ K) (hh : h ∈ K) (hi : i ∈ K) :
    det3 a b c d e f g h i ∈ K :=
  K.add_mem
    (K.sub_mem (K.mul_mem ha (K.sub_mem (K.mul_mem he hi) (K.mul_mem hf hh)))
      (K.mul_mem hb (K.sub_mem (K.mul_mem hd hi) (K.mul_mem hf hg))))
    (K.mul_mem hc (K.sub_mem (K.mul_mem hd hh) (K.mul_mem he hg)))

private theorem wedge_mem (K : Subfield F) {a b c d : F} (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) (hd : d ∈ K) : wedge a b c d ∈ K :=
  K.sub_mem (K.mul_mem ha hd) (K.mul_mem hb hc)

/-- A common nonzero value on three nonparallel vectors determines the
three normalized Gram coefficients in the field of these six coordinates.
No field-membership assumption is needed on the remaining sites. -/
theorem normalized (K : Subfield F) (x y u v w z p q r k : F)
    (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hz : z ∈ K)
    (uv : wedge x y u v≠0) (uw : wedge x y w z≠0) (vw : wedge u v w z≠0) (nz : k≠0)
    (one : p*x^2+q*(x*y)+r*y^2=k) (two : p*u^2+q*(u*v)+r*v^2=k)
    (three : p*w^2+q*(w*z)+r*z^2=k) : p/k ∈ K ∧ q/k ∈ K ∧ r/k ∈ K := by
  let D := wedge x y u v*wedge x y w z*wedge u v w z
  have nonzero : D≠0 := mul_ne_zero (mul_ne_zero uv uw) vw
  have coefficient : D ∈ K := K.mul_mem
    (K.mul_mem (wedge_mem K hx hy hu hv) (wedge_mem K hx hy hw hz)) (wedge_mem K hu hv hw hz)
  have extract {a n : F} (inside : n ∈ K) (row : D*a=k*n) : a/k ∈ K := by
    have eq : a/k=n/D := (div_eq_div_iff nz nonzero).mpr (by
      calc
        a*D = D*a := mul_comm _ _
        _ = k*n := row
        _ = n*k := mul_comm _ _)
    rw [eq]
    exact K.div_mem inside coefficient
  obtain ⟨left,middle,right⟩ := pinned x y u v w z p q r k one two three
  have x2 := K.pow_mem hx 2
  have y2 := K.pow_mem hy 2
  have u2 := K.pow_mem hu 2
  have v2 := K.pow_mem hv 2
  have w2 := K.pow_mem hw 2
  have z2 := K.pow_mem hz 2
  have xy := K.mul_mem hx hy
  have uv' := K.mul_mem hu hv
  have wz := K.mul_mem hw hz
  exact ⟨extract (det_mem K K.one_mem xy y2 K.one_mem uv' v2 K.one_mem wz z2) left,
    extract (det_mem K x2 K.one_mem y2 u2 K.one_mem v2 w2 K.one_mem z2) middle,
    extract (det_mem K x2 xy K.one_mem u2 uv' K.one_mem w2 wz K.one_mem) right⟩

end Erdos132.PinnedGramField

#print axioms Erdos132.PinnedGramField.normalized
