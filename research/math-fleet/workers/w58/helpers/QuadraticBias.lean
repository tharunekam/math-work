import Mathlib

/-!
# Signed bias and translations of a quadratic Boolean function

A Boolean function has degree at most two when translating each of its first
differences either preserves that difference or complements it everywhere.
The bias below is its unnormalized integer sign sum.
-/

open scoped BigOperators Classical

namespace MathFleet.W58.QuadraticBias

abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def shift (h x : Cube n) : Cube n := fun i => x i != h i

private theorem shift_comm (h x : Cube n) : shift h x = shift x h := by
  funext i
  change (x i != h i) = (h i != x i)
  cases x i <;> cases h i <;> rfl

private theorem shift_cancel (h x : Cube n) : shift h (shift h x) = x := by
  funext i
  change ((x i != h i) != h i) = x i
  cases x i <;> cases h i <;> rfl

private theorem shift_comp (h k x : Cube n) :
    shift h (shift k x) = shift (shift h k) x := by
  funext i
  change ((x i != k i) != h i) = (x i != (k i != h i))
  cases x i <;> cases k i <;> cases h i <;> rfl

private theorem shift_zero (h : Cube n) : shift h (fun _ => false) = h := by
  funext i
  change (false != h i) = h i
  cases h i <;> rfl

private def shiftEquiv (h : Cube n) : Cube n ≃ Cube n where
  toFun := shift h
  invFun := shift h
  left_inv := shift_cancel h
  right_inv := shift_cancel h

def sign (b : Bool) : ℤ := if b then -1 else 1

def signedSum (q : Cube n → Bool) : ℤ := ∑ x, sign (q x)

def translate (q : Cube n → Bool) (h : Cube n) : Cube n → Bool :=
  fun x => q (shift h x)

def derivative (q : Cube n → Bool) (h : Cube n) : Cube n → Bool :=
  fun x => q (shift h x) != q x

def Affine (f : Cube n → Bool) : Prop :=
  ∀ k : Cube n, ∃ b : Bool, ∀ x, f (shift k x) = (f x != b)

def Quadratic (q : Cube n → Bool) : Prop := ∀ h, Affine (derivative q h)

def Stabilizes (q : Cube n → Bool) (h : Cube n) : Prop :=
  ∀ x, q (shift h x) = q x

noncomputable def stabilizers (q : Cube n → Bool) : Finset (Cube n) :=
  Finset.univ.filter (Stabilizes q)

noncomputable def translates (q : Cube n → Bool) : Finset (Cube n → Bool) :=
  Finset.univ.image (translate q)

private theorem sign_difference (a b : Bool) : sign (a != b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private theorem sign_complement (a : Bool) : sign (a != true) = -(sign a) := by
  cases a <;> decide

private theorem keep_false (a : Bool) : (a != false) = a := by
  cases a <;> rfl

private theorem equal_of_difference_false (a b : Bool) :
    (a != b) = false → a = b := by
  cases a <;> cases b <;> decide

private theorem complement_of_difference_true (a b : Bool) :
    (a != b) = true → a = (b != true) := by
  cases a <;> cases b <;> decide

/-- Reindexing by a toggling translation pairs opposite signs. -/
theorem signedSum_of_toggle (f : Cube n → Bool) (k : Cube n)
    (hk : ∀ x, f (shift k x) = (f x != true)) : signedSum f = 0 := by
  have hreindex : (∑ x, sign (f (shift k x))) = signedSum f :=
    Equiv.sum_comp (shiftEquiv k) (fun x => sign (f x))
  have hneg : (∑ x, sign (f (shift k x))) = -(signedSum f) := by
    calc
      (∑ x, sign (f (shift k x))) = ∑ x, -(sign (f x)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hk x, sign_complement]
      _ = _ := by simp [signedSum]
  omega

/-- A nonzero signed sum of an affine Boolean function forces constancy. -/
theorem affine_constant (f : Cube n → Bool) (hf : Affine f)
    (hbiased : signedSum f ≠ 0) (x : Cube n) : f x = f (fun _ => false) := by
  obtain ⟨b, hb⟩ := hf x
  cases b with
  | false =>
    simpa only [shift_zero, keep_false] using hb (fun _ => false)
  | true =>
    exact False.elim (hbiased (signedSum_of_toggle f x hb))

/-- The square of the integer sign sum is the sum of signed autocorrelations. -/
theorem square_eq_derivative_sum (q : Cube n → Bool) :
    signedSum q ^ 2 = ∑ h, signedSum (derivative q h) := by
  unfold signedSum
  calc
    (∑ x, sign (q x)) ^ 2 = ∑ x, ∑ y, sign (q y) * sign (q x) := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
    _ = ∑ x, ∑ h, sign (q (shift h x)) * sign (q x) := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        (∑ y, sign (q y) * sign (q x)) =
            ∑ h, sign (q (shift x h)) * sign (q x) :=
          (Equiv.sum_comp (shiftEquiv x) (fun y => sign (q y) * sign (q x))).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro h _
          rw [shift_comm x h]
    _ = ∑ h, ∑ x, sign (q (shift h x)) * sign (q x) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro x _
      exact (sign_difference _ _).symm

private theorem derivative_sum (q : Cube n → Bool) (hq : Quadratic q)
    (hbiased : signedSum q ≠ 0) (h : Cube n) :
    signedSum (derivative q h) = if Stabilizes q h then (Fintype.card (Cube n) : ℤ) else 0 := by
  classical
  by_cases hs : Stabilizes q h
  · rw [if_pos hs]
    have hf (x : Cube n) : derivative q h x = false := by
      change (q (shift h x) != q x) = false
      rw [hs x]
      cases q x <;> rfl
    simp [signedSum, hf, sign]
  · rw [if_neg hs]
    by_contra hd
    have hc := affine_constant (derivative q h) (hq h) hd
    cases hz : derivative q h (fun _ => false) with
    | false =>
      apply hs
      intro x
      exact equal_of_difference_false _ _ ((hc x).trans hz)
    | true =>
      apply hbiased
      apply signedSum_of_toggle q h
      intro x
      exact complement_of_difference_true _ _ ((hc x).trans hz)

/-- At nonzero bias, the square of the integer sign sum is N times the
number of translations that fix the original function. -/
theorem quadratic_bias_square (q : Cube n → Bool) (hq : Quadratic q)
    (hbiased : signedSum q ≠ 0) :
    signedSum q ^ 2 = (Fintype.card (Cube n) : ℤ) * (stabilizers q).card := by
  classical
  rw [square_eq_derivative_sum]
  calc
    (∑ h, signedSum (derivative q h)) =
        ∑ h : Cube n, if Stabilizes q h then (Fintype.card (Cube n) : ℤ) else 0 :=
      Finset.sum_congr rfl (fun h _ => derivative_sum q hq hbiased h)
    _ = ∑ _h ∈ stabilizers q, (Fintype.card (Cube n) : ℤ) := by
      simp only [stabilizers, Finset.sum_filter]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private theorem mem_stabilizers (q : Cube n → Bool) (h : Cube n) :
    h ∈ stabilizers q ↔ Stabilizes q h := by
  classical
  simp [stabilizers]

private theorem translate_eq_iff (q : Cube n → Bool) (h k : Cube n) :
    translate q h = translate q k ↔ Stabilizes q (shift h k) := by
  constructor
  · intro he x
    have hx := congrFun he (shift k x)
    change q (shift h (shift k x)) = q (shift k (shift k x)) at hx
    rw [shift_cancel k x, shift_comp h k x] at hx
    exact hx
  · intro hs
    funext x
    have hx := hs (shift k x)
    rw [← shift_comp h k (shift k x), shift_cancel k x] at hx
    exact hx

/-- Counting all translates and their equal-sized fibers. -/
theorem orbit_mul_stabilizer (q : Cube n → Bool) :
    (translates q).card * (stabilizers q).card = Fintype.card (Cube n) := by
  classical
  let orbit (h : Cube n) : ↥(translates q) :=
    ⟨translate q h, Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩⟩
  have exists_rep (r : ↥(translates q)) : ∃ h, translate q h = r.val := by
    obtain ⟨h, _, he⟩ := Finset.mem_image.mp r.property
    exact ⟨h, he⟩
  let rep (r : ↥(translates q)) := Classical.choose (exists_rep r)
  have rep_eq (r : ↥(translates q)) : translate q (rep r) = r.val :=
    Classical.choose_spec (exists_rep r)
  let encode (x : Cube n) : ↥(translates q) × ↥(stabilizers q) :=
    (orbit x, ⟨shift (rep (orbit x)) x,
      (mem_stabilizers q _).mpr ((translate_eq_iff q _ _).mp (rep_eq (orbit x)))⟩)
  let decode (p : ↥(translates q) × ↥(stabilizers q)) : Cube n :=
    shift (rep p.1) p.2.val
  have left_inv (x : Cube n) : decode (encode x) = x :=
    shift_cancel (rep (orbit x)) x
  have right_inv (p : ↥(translates q) × ↥(stabilizers q)) : encode (decode p) = p := by
    rcases p with ⟨r, s⟩
    have hs : Stabilizes q (shift (shift (rep r) s.val) (rep r)) := by
      rw [shift_comm (shift (rep r) s.val) (rep r), shift_cancel]
      exact (mem_stabilizers q _).mp s.property
    have hr : orbit (shift (rep r) s.val) = r := by
      apply Subtype.ext
      exact ((translate_eq_iff q _ _).mpr hs).trans (rep_eq r)
    apply Prod.ext
    · exact hr
    · apply Subtype.ext
      change shift (rep (orbit (shift (rep r) s.val))) (shift (rep r) s.val) = s.val
      rw [hr, shift_cancel]
  let e : Cube n ≃ ↥(translates q) × ↥(stabilizers q) :=
    ⟨encode, decode, left_inv, right_inv⟩
  simpa using (Fintype.card_congr e).symm

/-- The normalized nonzero squared bias is the reciprocal orbit size,
expressed using only integers. -/
theorem quadratic_bias_orbit (q : Cube n → Bool) (hq : Quadratic q)
    (hbiased : signedSum q ≠ 0) :
    (translates q).card * signedSum q ^ 2 = (Fintype.card (Cube n) : ℤ) ^ 2 := by
  have hc : ((translates q).card : ℤ) * (stabilizers q).card = Fintype.card (Cube n) := by
    exact_mod_cast orbit_mul_stabilizer q
  rw [quadratic_bias_square q hq hbiased]
  calc
    _ = ((translates q).card * (stabilizers q).card : ℤ) * Fintype.card (Cube n) := by ring
    _ = _ := by rw [hc]; ring

end MathFleet.W58.QuadraticBias

#print axioms MathFleet.W58.QuadraticBias.signedSum_of_toggle
#print axioms MathFleet.W58.QuadraticBias.affine_constant
#print axioms MathFleet.W58.QuadraticBias.square_eq_derivative_sum
#print axioms MathFleet.W58.QuadraticBias.quadratic_bias_square
#print axioms MathFleet.W58.QuadraticBias.orbit_mul_stabilizer
#print axioms MathFleet.W58.QuadraticBias.quadratic_bias_orbit
