import W96AffineFieldGraph

/-! Balanced triples produce integer determinants divisible by the field prime
of every affine exponential graph containing their marks. -/

namespace W96TripleFingerprint

open W96AffineFieldGraph (code pow_mod_period)

/-- Three natural-number marks, with their order retained for certificate input. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ

def Triple.total (r : Triple) : ℕ := r.a + r.b + r.c

def Triple.All (r : Triple) (P : ℕ → Prop) : Prop := P r.a ∧ P r.b ∧ P r.c

def Triple.pairs (r : Triple) : ℤ :=
  (r.a : ℤ) * r.b + (r.a : ℤ) * r.c + (r.b : ℤ) * r.c

def Triple.product (r : Triple) : ℤ := (r.a : ℤ) * r.b * r.c

def Triple.shifted {K : Type*} [CommSemiring K] (r : Triple) (t : K) : K :=
  ((r.a : K) + t) * ((r.b : K) + t) * ((r.c : K) + t)

/-- An equality between the ordinary integer sums of two triples. -/
structure Collision where
  left : Triple
  right : Triple
  balanced : left.total = right.total

def Collision.slope (r : Collision) : ℤ := r.left.pairs - r.right.pairs

def Collision.intercept (r : Collision) : ℤ := r.left.product - r.right.product

def Collision.det (r s : Collision) : ℤ := r.slope * s.intercept - s.slope * r.intercept

def Collision.All (r : Collision) (P : ℕ → Prop) : Prop := r.left.All P ∧ r.right.All P

/-- Expanding the shifted cubic products cancels both higher-degree terms. -/
theorem Collision.linear_of_shifted {K : Type*} [CommRing K] (r : Collision) (t : K)
    (hp : r.left.shifted t = r.right.shifted t) :
    (r.slope : K) * t + (r.intercept : K) = 0 := by
  have hs := congrArg (fun n : ℕ => (n : K)) r.balanced
  simp only [Triple.total, Nat.cast_add] at hs
  unfold Triple.shifted at hp
  unfold Collision.slope Collision.intercept Triple.pairs Triple.product
  push_cast
  linear_combination hp - t^2 * hs

/-- Exponent addition recovers the product for each checked triple. -/
theorem Triple.graph_product {p period inv shift : ℕ} (g : ZMod p) (one : g^period = 1)
    (r : Triple)
    (hr : r.All (fun x => (code inv shift x : ZMod p) = g^(code inv shift x % period))) :
    r.shifted (shift : ZMod p) * (inv : ZMod p)^3 = g^((r.total + 3*shift)*inv) := by
  have atMark (x : ℕ) (h : (code inv shift x : ZMod p) = g^(code inv shift x % period)) :
      (code inv shift x : ZMod p) = g^(code inv shift x) :=
    h.trans (pow_mod_period g one _)
  calc
    r.shifted (shift : ZMod p) * (inv : ZMod p)^3 =
        (code inv shift r.a : ZMod p) * (code inv shift r.b : ZMod p) *
          (code inv shift r.c : ZMod p) := by
      unfold Triple.shifted code
      push_cast
      ring
    _ = g^(code inv shift r.a + code inv shift r.b + code inv shift r.c) := by
      rw [atMark r.a hr.1, atMark r.b hr.2.1, atMark r.c hr.2.2]
      simp only [pow_add]
    _ = g^((r.total + 3*shift)*inv) := by
      apply congrArg (fun n : ℕ => g^n)
      unfold Triple.total code
      ring

/-- The affine graph's rotation is a common zero of every collision fingerprint. -/
theorem Collision.linear_of_regular {p period inv shift : ℕ} [Fact p.Prime] (g : ZMod p)
    (one : g^period = 1) (unitInv : (inv : ZMod p) ≠ 0) (r : Collision)
    (hr : r.All (fun x => (code inv shift x : ZMod p) = g^(code inv shift x % period))) :
    (r.slope : ZMod p) * (shift : ZMod p) + (r.intercept : ZMod p) = 0 := by
  apply r.linear_of_shifted
  apply mul_right_cancel₀ (pow_ne_zero 3 unitInv)
  rw [r.left.graph_product g one hr.1, r.right.graph_product g one hr.2, r.balanced]

/-- Two linear equations in the same rotation eliminate that rotation over the integers. -/
theorem Collision.dvd_det_of_linear (p : ℕ) (r s : Collision) (t : ZMod p)
    (hr : (r.slope : ZMod p) * t + (r.intercept : ZMod p) = 0)
    (hs : (s.slope : ZMod p) * t + (s.intercept : ZMod p) = 0) :
    (p : ℤ) ∣ r.det s := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  unfold Collision.det
  push_cast
  linear_combination (r.slope : ZMod p) * hs - (s.slope : ZMod p) * hr

/-- The same divisibility used by the explicit H10 and H15 group certificates. -/
theorem Collision.dvd_det_of_regular {p period inv shift : ℕ} [Fact p.Prime] (g : ZMod p)
    (one : g^period = 1) (unitInv : (inv : ZMod p) ≠ 0) (r s : Collision)
    (hr : r.All (fun x => (code inv shift x : ZMod p) = g^(code inv shift x % period)))
    (hs : s.All (fun x => (code inv shift x : ZMod p) = g^(code inv shift x % period))) :
    (p : ℤ) ∣ r.det s :=
  Collision.dvd_det_of_linear p r s (shift : ZMod p)
    (Collision.linear_of_regular g one unitInv r hr) (Collision.linear_of_regular g one unitInv s hs)

end W96TripleFingerprint
