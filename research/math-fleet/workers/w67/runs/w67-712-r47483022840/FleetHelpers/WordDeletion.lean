prelude
import FleetHelpers.WordDensity
import FleetHelpers.SignedOrder16

namespace FleetHelpers.WordSampling
variable {C : Type}

/-- Sum a function over all single-position deletions, retaining multiplicities. -/
def eraseTotal (f : List C → Int) : List C → Int
  | [] => 0
  | a :: rest => f rest + eraseTotal (fun w => f (a :: w)) rest

theorem erase_add (f g : List C → Int) (w : List C) :
    eraseTotal (fun v => f v + g v) w = eraseTotal f w + eraseTotal g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons a rest ih =>
    simp only [eraseTotal, ih]
    omega

theorem erase_const (z : Int) (w : List C) :
    eraseTotal (fun _ => z) w = (w.length : Int) * z := by
  induction w with
  | nil => exact (Int.zero_mul z).symm
  | cons a rest ih =>
    simp only [eraseTotal, ih, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul]
    omega

/-- Each selected j-position subword survives exactly length(w)-j deletions. -/
theorem erase_subscore (j : Nat) (f : List C → Int) (w : List C) :
    eraseTotal (subscore j f) w =
      ((w.length : Int) - (j : Int)) * subscore j f w := by
  induction w generalizing j f with
  | nil =>
    cases j <;> simp only [eraseTotal, subscore, List.length_nil,
      Int.natCast_zero, Int.sub_self, Int.zero_mul, Int.mul_zero]
  | cons a rest ih =>
    cases j with
    | zero =>
      simp only [subscore, Int.natCast_zero, Int.sub_zero]
      have zero : subscore 0 f = fun _ => f [] := by
        funext v
        cases v <;> rfl
      rw [zero]
      exact erase_const (f []) (a :: rest)
    | succ j =>
      change subscore (j + 1) f rest +
        eraseTotal (fun v => subscore j (fun u => f (a :: u)) v + subscore (j + 1) f v) rest = _
      rw [erase_add, ih, ih]
      simp only [subscore, List.length_cons, Int.natCast_succ, Int.mul_add,
        Int.sub_mul, Int.add_mul, Int.one_mul]
      omega

theorem erase_le (f : List C → Int) (w : List C) (bound : Int)
    (upper : ∀ v, v.length + 1 = w.length → f v ≤ bound) :
    eraseTotal f w ≤ (w.length : Int) * bound := by
  induction w generalizing f with
  | nil => simp only [eraseTotal, List.length_nil, Int.natCast_zero, Int.zero_mul, Int.le_refl]
  | cons a rest ih =>
    have first := upper rest (by simp only [List.length_cons])
    have tail := ih (fun v => f (a :: v)) (by
      intro v length
      apply upper
      simp only [List.length_cons]
      omega)
    simp only [eraseTotal, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- The sixteen-position signed cap propagates to every longer word by exact deletion averaging. -/
theorem word_upper (f : List C → Int)
    (base : ∀ w, w.length = 16 → subscore 3 f w ≤ 312)
    (k : Nat) (w : List C) (length : w.length = 16 + k) :
    subscore 3 f w ≤ (SignedOrder16.bound k : Int) := by
  induction k generalizing w with
  | zero => exact base w (by omega)
  | succ k ih =>
    have deletion := erase_le (subscore 3 f) w (SignedOrder16.bound k : Int) (by
      intro v hv
      exact ih v (by omega))
    rw [erase_subscore, length] at deletion
    have leftCoefficient : ((16 + (k + 1) : Nat) : Int) - ((3 : Nat) : Int) = ((14 + k : Nat) : Int) := by omega
    have rightCoefficient : ((16 + (k + 1) : Nat) : Int) = ((17 + k : Nat) : Int) := by omega
    rw [leftCoefficient, rightCoefficient] at deletion
    by_cases negative : subscore 3 f w ≤ 0
    · omega
    · have castScore : ((subscore 3 f w).toNat : Int) = subscore 3 f w :=
        Int.toNat_of_nonneg (by omega)
      have naturalBound : (14 + k) * (subscore 3 f w).toNat ≤
          (17 + k) * SignedOrder16.bound k := by
        have castBound : (((14 + k) * (subscore 3 f w).toNat : Nat) : Int) ≤
            (((17 + k) * SignedOrder16.bound k : Nat) : Int) := by
          simpa only [Int.natCast_mul, castScore] using deletion
        omega
      have next := SignedOrder16.signed_step k (subscore 3 f w).toNat 0 (by
        simpa only [Nat.mul_zero, Nat.add_zero] using naturalBound)
      omega

/-- A common-denominator alphabet needs only the sixteen-position premise to obtain
the stronger density estimate produced by 4080 integer-rounded deletion steps. -/
theorem density_from_sixteen (A : List C) (f : List C → Int)
    (nonempty : 0 < A.length)
    (base : ∀ w, w.length = 16 → subscore 3 f w ≤ 312) :
    1430607360 * draw A 3 f ≤ 785941363 * ((A.length ^ 3 : Nat) : Int) := by
  apply density4096 A f nonempty
  intro w length
  have upper := word_upper f base 4080 w (by omega)
  rw [SignedOrder16.order4096] at upper
  exact upper

#print axioms erase_subscore
#print axioms word_upper
#print axioms density_from_sixteen
end FleetHelpers.WordSampling
