import SplitCircle

namespace Erdos132.SplitSpecialization

variable {R K L : Type*} [CommRing R] [Field K] [Field L]

structure Chart (R : Type*) where
  x : R
  y : R
  den : R

def point (φ : R →+* K) (a : Chart R) : K × K :=
  (φ a.x / φ a.den, φ a.y / φ a.den)

def distance (p q : K × K) : K := (p.1-q.1)*(p.2-q.2)

def site (φ : R →+* K) (u : R × R) : K × K := (φ u.1,φ u.2)

def cleared (a : Chart R) (u : R × R) : R :=
  (a.x-a.den*u.1)*(a.y-a.den*u.2)

theorem evaluate (φ : R →+* K) (a : Chart R) (u : R × R) (ok : φ a.den ≠ 0) :
    φ (cleared a u) = (φ a.den)^2 * distance (point φ a) (site φ u) := by
  simp only [cleared,map_mul,map_sub,distance,point,site]
  field_simp [ok] <;> ring

/-- A real/cyclotomic measurement to an old algebraic chord survives at a
good residue even though there is generally no map between the two fields. -/
theorem transfer_value (i : R →+* K) (j : R →+* L) (faithful : Function.Injective i)
    (a : Chart R) (u : R × R) (v : R) (hi : i a.den ≠ 0) (hj : j a.den ≠ 0)
    (measured : distance (point i a) (site i u) = i v) :
    distance (point j a) (site j u) = j v := by
  have exact_value : cleared a u = a.den^2*v := by
    apply faithful
    rw [evaluate i a u hi, measured,map_mul,map_pow]
  apply mul_left_cancel₀ (pow_ne_zero 2 hj)
  calc
    (j a.den)^2*distance (point j a) (site j u) = j (cleared a u) :=
      (evaluate j a u hj).symm
    _ = (j a.den)^2*j v := by rw [exact_value,map_mul,map_pow]

/-- A repeated measured label survives in the residue without requiring
its value to lie in the initial coefficient ring. -/
theorem transfer_equal (i : R →+* K) (j : R →+* L) (faithful : Function.Injective i)
    (a : Chart R) (u v : R × R) (hi : i a.den ≠ 0) (hj : j a.den ≠ 0)
    (same : distance (point i a) (site i u) = distance (point i a) (site i v)) :
    distance (point j a) (site j u) = distance (point j a) (site j v) := by
  have old : cleared a u = cleared a v := by
    apply faithful
    rw [evaluate i a u hi,evaluate i a v hi,same]
  apply mul_left_cancel₀ (pow_ne_zero 2 hj)
  calc
    (j a.den)^2*distance (point j a) (site j u) = j (cleared a u) :=
      (evaluate j a u hj).symm
    _ = j (cleared a v) := congrArg j old
    _ = (j a.den)^2*distance (point j a) (site j v) := evaluate j a v hj

/-- Three labelled ring-valued measurements choose the numerators and the
common denominator used for specialization, directly in the coefficient ring. -/
def ofThree (u v w : Rˣ) (a b c : R) : Chart R where
  x := (b-a)*((u:R)-(w:R))-(c-a)*((u:R)-(v:R))
  y := (((↑(u⁻¹):R)-(↑(v⁻¹):R))*(c-a))-
       (((↑(u⁻¹):R)-(↑(w⁻¹):R))*(b-a))
  den := ((↑(u⁻¹):R)-(↑(v⁻¹):R))*((u:R)-(w:R))-
         ((↑(u⁻¹):R)-(↑(w⁻¹):R))*((u:R)-(v:R))

theorem map_unit_inverse (φ : R →+* K) (u : Rˣ) :
    φ (↑(u⁻¹):R) = (φ (u:R))⁻¹ := by
  have h : φ (u:R)*φ (↑(u⁻¹):R)=1 := by
    rw [←map_mul]
    simp
  have nz : φ (u:R) ≠ 0 := (u.isUnit.map φ).ne_zero
  calc
    φ (↑(u⁻¹):R) = (φ (u:R))⁻¹ * (φ (u:R)*φ (↑(u⁻¹):R)) := by
      rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
    _ = (φ (u:R))⁻¹ := by rw [h,mul_one]

theorem map_den (φ : R →+* K) (u v w : Rˣ) (a b c : R) :
    φ (ofThree u v w a b c).den = Erdos132.SplitCircle.det
       (φ (u:R)) (φ (v:R)) (φ (w:R)) := by
  simp only [ofThree,Erdos132.SplitCircle.det,map_sub,map_mul,map_unit_inverse]

theorem three_measurements (φ : R →+* K) (p : K × K) (u v w : Rˣ) (a b c : R)
    (hvu : φ (v:R) ≠ φ (u:R)) (hwu : φ (w:R) ≠ φ (u:R)) (hvw : φ (v:R) ≠ φ (w:R))
    (ha : Erdos132.SplitCircle.square p (φ (u:R)) = φ a)
    (hb : Erdos132.SplitCircle.square p (φ (v:R)) = φ b)
    (hc : Erdos132.SplitCircle.square p (φ (w:R)) = φ c) :
    p = point φ (ofThree u v w a b c) := by
  have hu : φ (u:R) ≠ 0 := (u.isUnit.map φ).ne_zero
  have hv : φ (v:R) ≠ 0 := (v.isUnit.map φ).ne_zero
  have hw : φ (w:R) ≠ 0 := (w.isUnit.map φ).ne_zero
  obtain ⟨hx,hy⟩ := Erdos132.SplitCircle.recover p hu hv hw hvu hwu hvw
  rw [ha,hb,hc] at hx hy
  apply Prod.ext
  · simpa only [point,ofThree,map_sub,map_mul,map_unit_inverse,Erdos132.SplitCircle.det] using hx
  · simpa only [point,ofThree,map_sub,map_mul,map_unit_inverse,Erdos132.SplitCircle.det] using hy

#print axioms Erdos132.SplitSpecialization.transfer_value
#print axioms Erdos132.SplitSpecialization.transfer_equal
#print axioms Erdos132.SplitSpecialization.map_den
#print axioms Erdos132.SplitSpecialization.three_measurements
end Erdos132.SplitSpecialization
