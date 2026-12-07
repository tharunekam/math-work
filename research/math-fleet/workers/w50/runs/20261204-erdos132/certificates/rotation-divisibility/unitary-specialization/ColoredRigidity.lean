import CongruenceDiameter

namespace Erdos132.ColoredRigidity

open DiameterArc
open OMA.S_erdos_132 (rareDistances)

/-- A collision propagates to a specified edge of the unique rare distance as
soon as equal original distances preserve equality of the tags. -/
theorem forced_anchor {ι : Type*} (A : Finset Plane) (tag : Plane → ι)
    {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (rare : dist a b ∈ rareDistances A) (few : (rareDistances A).card ≤ 1)
    (closed : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
      dist x y = dist u v → tag u = tag v → tag x = tag y)
    (hit : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ tag x = tag y) : tag a = tag b := by
  let good (r : ℝ) := ∃ u ∈ A, ∃ v ∈ A, dist u v = r ∧ tag u = tag v
  have detects (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) (_ : x ≠ y) :
      good (dist x y) ↔ tag x = tag y := by
    constructor
    · rintro ⟨u, hu, v, hv, hdist, htag⟩
      exact closed x hx y hy u hu v hv hdist.symm htag
    · intro h
      exact ⟨x, hx, y, hy, rfl, h⟩
  obtain ⟨r, hr, hgood⟩ :=
    CongruenceDiameter.exists_rare_of_collision A tag good detects hit
  have eq := Finset.card_le_one.mp few r hr (dist a b) rare
  exact (detects a ha b hb hab).mp (eq ▸ hgood)

section Field

variable {K : Type*} [Field K]

/-- Coefficients are fixed for the entire system, including all placements. -/
def Fits (A : Finset Plane) (c : Plane → Plane → Plane → Plane → K)
    (Z : Plane → K) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
    Z x - Z y = c x y u v * (Z u - Z v)

theorem injective_of_pin (A : Finset Plane) (c : Plane → Plane → Plane → Plane → K)
    {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (rare : dist a b ∈ rareDistances A) (few : (rareDistances A).card ≤ 1)
    (Z : Plane → K) (fit : Fits A c Z) (pin : Z a ≠ Z b) :
    Set.InjOn Z (↑A : Set Plane) := by
  intro x hx y hy e
  by_contra ne
  apply pin
  apply forced_anchor A Z ha hb hab rare few _ ⟨x, hx, y, hy, ne, e⟩
  intro i hi j hj k hk l hl hdist etag
  exact sub_eq_zero.mp (by simpa only [etag, sub_self, mul_zero] using
    fit i hi j hj k hk l hl hdist)

theorem affine_fit (A : Finset Plane) (c : Plane → Plane → Plane → Plane → K)
    {Z W : Plane → K} (z : Fits A c Z) (w : Fits A c W) (s : K) :
    Fits A c (fun i => Z i + s * (W i - Z i)) := by
  intro x hx y hy u hu v hv hdist
  dsimp
  linear_combination (1-s) * z x hx y hy u hu v hv hdist
    + s * w x hx y hy u hu v hv hdist

theorem unique_pinned (A : Finset Plane) (c : Plane → Plane → Plane → Plane → K)
    {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (rare : dist a b ∈ rareDistances A) (few : (rareDistances A).card ≤ 1)
    {Z W : Plane → K} (z : Fits A c Z) (w : Fits A c W)
    (za : Z a = 0) (wa : W a = 0) (zb : Z b = 1) (wb : W b = 1) :
    Set.EqOn Z W (↑A : Set Plane) := by
  intro i hi
  by_contra ne
  have diff : W i - Z i ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  let s := -(Z i) / (W i - Z i)
  let V (j : Plane) := Z j + s * (W j - Z j)
  have va : V a = 0 := by simp [V, za, wa]
  have vb : V b = 1 := by simp [V, zb, wb]
  have vi : V i = 0 := by
    dsimp [V, s]
    field_simp [diff] <;> ring
  have inj := injective_of_pin A c ha hb hab rare few V (affine_fit A c z w s)
    (by rw [va, vb]; exact zero_ne_one)
  have ia : i = a := inj hi ha (vi.trans va.symm)
  exact ne (by rw [ia, za, wa])

/-- The coset of one nonzero image edge carries the normalized diameter. -/
theorem inverse_mem (A : Finset Plane) (c : Plane → Plane → Plane → Plane → K)
    (R : Subring K) {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (rare : dist a b ∈ rareDistances A) (few : (rareDistances A).card ≤ 1)
    (Z : Plane → K) (fit : Fits A c Z) (za : Z a = 0) (zb : Z b = 1)
    (coeff : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
      c x y u v ∈ R)
    {i j : Plane} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    (Z i - Z j)⁻¹ ∈ R := by
  classical
  let d := Z i - Z j
  have nz : d ≠ 0 := sub_ne_zero.mpr (fun eq =>
    hne (injective_of_pin A c ha hb hab rare few Z fit (by rw [za, zb]; exact zero_ne_one)
      hi hj eq))
  let C : Setoid K := {
    r := fun x y => (x-y)/d ∈ R
    iseqv := {
      refl := fun x => by simp
      symm := fun {x y} h => by
        have e : (y-x)/d = -((x-y)/d) := by ring
        rw [e]
        exact R.neg_mem h
      trans := fun {x y z} h k => by
        have e : (x-z)/d = (x-y)/d + (y-z)/d := by ring
        rw [e]
        exact R.add_mem h k } }
  let tag (x : Plane) := Quotient.mk C (Z x)
  have eqtag (x y : Plane) : tag x = tag y ↔ (Z x - Z y)/d ∈ R :=
    ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩
  have closed (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (u : Plane) (hu : u ∈ A) (v : Plane) (hv : v ∈ A)
      (len : dist x y = dist u v) (same : tag u = tag v) : tag x = tag y := by
    apply (eqtag x y).mpr
    rw [fit x hx y hy u hu v hv len, mul_div_assoc]
    exact R.mul_mem (coeff x hx y hy u hu v hv len) ((eqtag u v).mp same)
  have hit : tag i = tag j := (eqtag i j).mpr (by
    change d/d ∈ R
    rw [div_self nz]
    exact R.one_mem)
  have ba := forced_anchor A tag hb ha hab.symm (by rwa [dist_comm b a]) few closed
    ⟨i, hi, j, hj, hne, hit⟩
  simpa only [zb, za, sub_zero, one_div, d] using (eqtag b a).mp ba

end Field

#print axioms forced_anchor
#print axioms injective_of_pin
#print axioms affine_fit
#print axioms unique_pinned
#print axioms inverse_mem

end Erdos132.ColoredRigidity
