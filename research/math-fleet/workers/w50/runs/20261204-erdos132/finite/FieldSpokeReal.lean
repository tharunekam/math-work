import SmallFieldPullback
import FieldSpokeRecognition
import Mathlib.Tactic

namespace Erdos132.FieldSpoke
open Erdos132.FourCoefficient

/-- The coefficient tuple is reduced and its value at the chosen root is the measured number. -/
def Represents (m : Modulus) (t : ℝ) (v : V) (x : ℝ) : Prop :=
  Closed m v ∧ eval v t=x

namespace Represents
variable {m : Modulus} {t x y : ℝ} {u v : V}

theorem plus (h : Represents m t u x) (k : Represents m t v y) :
    Represents m t (add u v) (x+y) :=
  ⟨add_closed h.1 k.1,by rw [eval_add,h.2,k.2]⟩

theorem minus (h : Represents m t u x) (k : Represents m t v y) :
    Represents m t (sub u v) (x-y) :=
  ⟨sub_closed h.1 k.1,by rw [eval_sub,h.2,k.2]⟩

theorem times (root : equation m t=0) (h : Represents m t u x) (k : Represents m t v y) :
    Represents m t (mul m u v) (x*y) :=
  ⟨mul_closed m u v k.1,by rw [eval_mul root _ _ k.1,h.2,k.2]⟩

theorem scaled (c : ℤ) (h : Represents m t u x) :
    Represents m t (scale c u) ((c:ℝ)*x) :=
  ⟨scale_closed h.1 c,by rw [eval_scale,h.2]⟩

theorem congr {z : ℝ} (h : Represents m t u x) (e : x=z) : Represents m t u z :=
  ⟨h.1,h.2.trans e⟩

end Represents

/-- Numerator of the exterior point's first squared radius. -/
theorem represents_radius {r : Model} {f : Frame} {u v : V} {t A C T U V' : ℝ}
    (root : equation r.m t=0) (hA : Represents r.m t f.A A)
    (hC : Represents r.m t f.C C) (hT : Represents r.m t f.T T)
    (hu : Represents r.m t u U) (hv : Represents r.m t v V') :
    Represents r.m t (radiusNumerator r f u v) (C*U^2-T*U*V'+A*V'^2) := by
  apply Represents.congr (Represents.plus (Represents.minus
    (Represents.times root hC (Represents.times root hu hu))
    (Represents.times root hT (Represents.times root hu hv)))
    (Represents.times root hA (Represents.times root hv hv)))
  ring

/-- For any root-site row this is its squared distance from the new point, times the
common Gram determinant. No division is involved in the computed field numerator. -/
theorem represents_spoke {m : Modulus} {t G A C T U V' S Y W Z actual : ℝ}
    {a c tau u v s y w z : V}
    (root : equation m t=0)
    (ha : Represents m t a A) (hc : Represents m t c C) (ht : Represents m t tau T)
    (hu : Represents m t u U) (hv : Represents m t v V') (hs : Represents m t s S)
    (hy : Represents m t y (G*Y)) (hw : Represents m t w W) (hz : Represents m t z Z)
    (gram : S+G*Y-(2*C*U-T*V')*W-(2*A*V'-T*U)*Z=G*actual) :
    Represents m t
      (sub (sub (add s y) (mul m (sub (scale 2 (mul m c u)) (mul m tau v)) w))
        (mul m (sub (scale 2 (mul m a v)) (mul m tau u)) z)) (G*actual) := by
  apply Represents.congr (Represents.minus (Represents.minus (Represents.plus hs hy)
    (Represents.times root (Represents.minus
      (Represents.scaled 2 (Represents.times root hc hu)) (Represents.times root ht hv)) hw))
    (Represents.times root (Represents.minus
      (Represents.scaled 2 (Represents.times root ha hv)) (Represents.times root ht hu)) hz))
  convert gram using 1 <;> ring

/-- The real-radius test requires faithfulness only on reduced coefficients, exactly the
range supplied by the monic modulus. -/
theorem star_of_reduced_values {m : Modulus} {t D : ℝ} {radii ys : List V}
    (root : equation m t=0) (irr : Irreducible (modulusPoly m))
    (closed : ∀ v∈radii++ys, Closed m v)
    (disjoint : ∀ v∈ys, eval v t≠0)
    (fresh : D∉radii.map (fun v => eval v t))
    (attained : ∃ v∈ys, eval v t=D)
    (allowed : ∀ v∈ys, eval v t∈radii.map (fun w => eval w t) ∨ eval v t=D) :
    ∃ v∈ys, eval v t=D ∧ identify radii ys = .star (encode (labels radii ys)) v := by
  have notZero : zero∉ys := fun h => disjoint zero h (by simp [zero,constant,eval])
  apply identify_of_realization (fun v => eval v t) notZero fresh attained allowed
  intro u hu v hv equal
  exact eval_injective root irr (closed u (List.mem_append_right _ hu)) (closed v hv) equal

end Erdos132.FieldSpoke
#print axioms Erdos132.FieldSpoke.represents_radius
#print axioms Erdos132.FieldSpoke.represents_spoke
#print axioms Erdos132.FieldSpoke.star_of_reduced_values
