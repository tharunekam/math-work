import coordinates.FinitePoleEvaluation
import coordinates.AffineFactor
import assembly.NormalEquations
import generic.PencilBridge
import pencils.PencilComponents
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Convert
import Mathlib.Tactic.ByContra

/-!
# Euclidean distance degree for Möbius alignment

Source: https://arxiv.org/html/2402.00648, Conjecture 7.6(1).

For generic real input and target coordinates, count the complex critical
Möbius transformations of the sum of squared residuals. Matrices are
normalized by scaling their first nonzero coefficient to one. The critical
equations differentiate the rational evaluation in every matrix direction;
the scaling direction already has derivative zero.
-/

namespace OMA.S_arxiv_2402_00648

open scoped BigOperators

def IsCritical {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  let numerator := fun i => m 0 * (X i : ℂ) + m 1
  let denominator := fun i => m 2 * (X i : ℂ) + m 3
  (∃ j, m j = 1 ∧ ∀ k < j, m k = 0) ∧
    m 0 * m 3 ≠ m 1 * m 2 ∧
    (∀ i, denominator i ≠ 0) ∧
    ∀ v : Fin 4 → ℂ,
      ∑ i : Fin n, (numerator i / denominator i - (y i : ℂ)) *
        (((v 0 * (X i : ℂ) + v 1) * denominator i -
          numerator i * (v 2 * (X i : ℂ) + v 3)) / denominator i ^ 2) = 0

theorem main :
    ∀ n : ℕ, 4 ≤ n →
      ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℝ, p ≠ 0 ∧
        ∀ X y : Fin n → ℝ, p.eval (Sum.elim X y) ≠ 0 → Function.Injective X →
          Nonempty ({m : Fin 4 → ℂ // IsCritical X y m} ≃ Fin (3 * n - 8)) := by
  sorry

end OMA.S_arxiv_2402_00648

namespace OMA.S_arxiv_2402_00648

noncomputable section CoordImplementation

open scoped BigOperators

def coordNormalized (m : Fin 4 → ℂ) : Prop :=
  ∃ j, m j = 1 ∧ ∀ k < j, m k = 0

def coordDirectional {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  ∀ v : Fin 4 → ℂ,
    ∑ i, ((m 0 * (X i : ℂ) + m 1) / (m 2 * (X i : ℂ) + m 3) - y i) *
      (((v 0 * (X i : ℂ) + v 1) * (m 2 * (X i : ℂ) + m 3) -
        (m 0 * (X i : ℂ) + m 1) * (v 2 * (X i : ℂ) + v 3)) /
        (m 2 * (X i : ℂ) + m 3) ^ 2) = 0

def coordRegular {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  m 0 * m 3 ≠ m 1 * m 2 ∧ (∀ i, m 2 * (X i : ℂ) + m 3 ≠ 0) ∧ coordDirectional X y m

theorem coord_critical_iff {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) :
    IsCritical X y m ↔ coordNormalized m ∧ coordRegular X y m := Iff.rfl

def coordScale (k : ℂ) (m : Fin 4 → ℂ) (i : Fin 4) := k * m i

theorem coord_direction_scale {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (hmen : ∀ i, m 2 * (X i : ℂ) + m 3 ≠ 0)
    (h : coordDirectional X y m) : coordDirectional X y (coordScale k m) := by
  intro v
  convert h (coordScale k⁻¹ v) using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold coordScale
  have hden : k * m 2 * (X i : ℂ) + k * m 3 ≠ 0 := by
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero hk (hmen i)
  field_simp [hk, hden, hmen i]

theorem coord_regular_scale {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (h : coordRegular X y m) : coordRegular X y (coordScale k m) := by
  obtain ⟨hd, hm, hv⟩ := h
  refine ⟨?_, ?_, coord_direction_scale hk hm hv⟩
  · unfold coordScale
    intro he
    apply hd
    apply mul_left_cancel₀ (mul_ne_zero hk hk)
    linear_combination he
  · intro i
    unfold coordScale
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero hk (hm i)

def coordNormalize (m : Fin 4 → ℂ) : Fin 4 → ℂ :=
  coordScale (if m 0 = 0 then (m 1)⁻¹ else (m 0)⁻¹) m

theorem coord_normalize_factor_ne {m : Fin 4 → ℂ} (h : m 0 * m 3 ≠ m 1 * m 2) :
    (if m 0 = 0 then (m 1)⁻¹ else (m 0)⁻¹) ≠ 0 := by
  split <;> rename_i hz
  · apply inv_ne_zero
    intro hz'
    simp [hz, hz'] at h
  · exact inv_ne_zero hz

theorem coord_normalize_normalized {m : Fin 4 → ℂ} (h : m 0 * m 3 ≠ m 1 * m 2) :
    coordNormalized (coordNormalize m) := by
  by_cases h0 : m 0 = 0
  · have h1 : m 1 ≠ 0 := by intro he; simp [h0, he] at h
    refine ⟨1, by simp [coordNormalize, coordScale, h0, h1], ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    simp [hi0, coordNormalize, coordScale, h0]
  · exact ⟨0, by simp [coordNormalize, coordScale, h0], by intro i hi; omega⟩

theorem coord_normalize_critical {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ}
    (h : coordRegular X y m) : IsCritical X y (coordNormalize m) :=
  ⟨coord_normalize_normalized h.1, coord_regular_scale (coord_normalize_factor_ne h.1) h⟩

theorem coord_normalize_scale {m : Fin 4 → ℂ} {k : ℂ} (hk : k ≠ 0) :
    coordNormalize (coordScale k m) = coordNormalize m := by
  funext i
  by_cases h0 : m 0 = 0
  · simp only [coordNormalize, coordScale, h0, mul_zero, ite_true]
    by_cases h1 : m 1 = 0
    · simp [h1]
    · field_simp [hk, h1]
  · simp only [coordNormalize, coordScale, h0, mul_ne_zero hk h0, ite_false]
    field_simp [hk, h0]

theorem coord_normalize_fixed {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2)
    (hn : coordNormalized m) : coordNormalize m = m := by
  obtain ⟨j, hj, he⟩ := hn
  have hj' : j = 0 ∨ j = 1 := by
    by_contra! hp
    have z := he 0 (by omega)
    have o := he 1 (by omega)
    simp [z, o] at hd
  rcases hj' with rfl | rfl
  · funext i
    simp [coordNormalize, coordScale, hj]
  · have h0 := he 0 (by decide)
    funext i
    simp [coordNormalize, coordScale, h0, hj]

theorem coord_moments {n : ℕ} (r u w : Fin n → ℂ) :
    (∀ A B C : ℂ, ∑ i, r i * (A + B * u i + C * w i) = 0) ↔
      (∑ i, r i = 0) ∧ (∑ i, r i * u i = 0) ∧ (∑ i, r i * w i = 0) := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0 0, by simpa using h 0 1 0, by simpa using h 0 0 1⟩
  · rintro ⟨hr, hu, hw⟩ A B C
    calc
      _ = ∑ i, (A * r i + B * (r i * u i) + C * (r i * w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hr, hu, hw]

def coordFiniteMatrix (t a b : ℂ) : Fin 4 → ℂ := ![a, b - a * t, 1, -t]
def coordAffineMatrix (a b : ℂ) : Fin 4 → ℂ := ![b, a, 0, 1]

def coordFiniteEquations {n : ℕ} (X y : Fin n → ℝ) (t a b : ℂ) : Prop :=
  let u := fun i => ((X i : ℂ) - t)⁻¹
  let r := fun i => a + b * u i - (y i : ℂ)
  b ≠ 0 ∧ (∀ i, (X i : ℂ) ≠ t) ∧
    (∑ i, r i = 0) ∧ (∑ i, r i * u i = 0) ∧ (∑ i, r i * u i ^ 2 = 0)

def coordAffineEquations {n : ℕ} (X y : Fin n → ℝ) (a b : ℂ) : Prop :=
  let r := fun i => a + b * (X i : ℂ) - (y i : ℂ)
  b ≠ 0 ∧ (∑ i, r i = 0) ∧ (∑ i, r i * (X i : ℂ) = 0) ∧ (∑ i, r i * (X i : ℂ)^2 = 0)

private theorem coord_finite_value (x t a b : ℂ) (h : x ≠ t) :
    (a*x + (b-a*t)) / (x-t) = a+b*(x-t)⁻¹ := by
  field_simp [sub_ne_zero.mpr h]
  ring

private theorem coord_finite_variation (x t a b : ℂ) (v : Fin 4 → ℂ) (h : x ≠ t) :
    ((v 0*x+v 1)*(x-t)-(a*x+(b-a*t))*(v 2*x+v 3))/(x-t)^2 =
      (v 0-a*v 2) +
      (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*(x-t)⁻¹ +
      (-b*(v 2*t+v 3))*((x-t)⁻¹)^2 := by
  field_simp [sub_ne_zero.mpr h]
  ring

theorem coord_finite_regular_iff {n : ℕ} (X y : Fin n → ℝ) (t a b : ℂ) :
    coordRegular X y (coordFiniteMatrix t a b) ↔ coordFiniteEquations X y t a b := by
  let u : Fin n → ℂ := fun i => ((X i : ℂ)-t)⁻¹
  let r : Fin n → ℂ := fun i => a+b*u i-(y i : ℂ)
  have hreg : coordRegular X y (coordFiniteMatrix t a b) ↔
      b ≠ 0 ∧ (∀ i, (X i : ℂ) ≠ t) ∧ coordDirectional X y (coordFiniteMatrix t a b) := by
    unfold coordRegular
    simp only [coordFiniteMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
    have hdet : a * -t ≠ b - a * t ↔ b ≠ 0 := by
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    rw [hdet]
    simp only [← sub_eq_add_neg, sub_ne_zero]
  rw [hreg]
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ (∑ i, r i = 0) ∧ (∑ i, r i*u i = 0) ∧
    ∑ i, r i*(u i)^2 = 0
  rw [← coord_moments r u (fun i => (u i)^2)]
  apply and_congr_right
  intro hb
  apply and_congr_right
  intro hp
  have equ (v : Fin 4 → ℂ) :
      (∑ i, ((a*(X i : ℂ)+(b-a*t))/((X i : ℂ)-t)-(y i : ℂ)) *
        (((v 0*(X i : ℂ)+v 1)*((X i : ℂ)-t) -
          (a*(X i : ℂ)+(b-a*t))*(v 2*(X i : ℂ)+v 3)) / ((X i : ℂ)-t)^2)) =
      ∑ i, r i * ((v 0-a*v 2) +
        (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*u i +
        (-b*(v 2*t+v 3))*(u i)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_finite_value _ _ _ _ (hp i), coord_finite_variation _ _ _ _ v (hp i)]
  unfold coordDirectional
  simp only [coordFiniteMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, ← sub_eq_add_neg]
  constructor
  · intro h A B C
    specialize h ![A, B-A*t-a*C/b, 0, -C/b]
    rw [equ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add, sub_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hb]
    ring
  · intro h v
    rw [equ]
    apply h

private theorem coord_affine_variation (x a b : ℂ) (v : Fin 4 → ℂ) :
    v 0*x+v 1-(b*x+a)*(v 2*x+v 3) =
      (v 1-a*v 3)+(v 0-b*v 3-a*v 2)*x+(-b*v 2)*x^2 := by ring

theorem coord_affine_regular_iff {n : ℕ} (X y : Fin n → ℝ) (a b : ℂ) :
    coordRegular X y (coordAffineMatrix a b) ↔ coordAffineEquations X y a b := by
  let r : Fin n → ℂ := fun i => a+b*(X i : ℂ)-(y i : ℂ)
  change _ ↔ b ≠ 0 ∧ (∑ i, r i = 0) ∧ (∑ i, r i * (X i : ℂ) = 0) ∧
    ∑ i, r i * (X i : ℂ)^2 = 0
  rw [← coord_moments r (fun i => (X i : ℂ)) (fun i => (X i : ℂ)^2)]
  unfold coordRegular coordDirectional
  simp only [coordAffineMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, mul_zero, mul_one,
    one_pow, div_one]
  apply and_congr_right
  intro hb
  have he (v : Fin 4 → ℂ) :
      (∑ i, (b*(X i : ℂ)+a-y i) * (v 0*(X i : ℂ)+v 1 -
        (b*(X i : ℂ)+a)*(v 2*(X i : ℂ)+v 3))) =
      ∑ i, r i * ((v 1-a*v 3)+(v 0-b*v 3-a*v 2)*(X i : ℂ)+(-b*v 2)*(X i : ℂ)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_affine_variation, add_comm (b * _) a]
  constructor
  · rintro ⟨_,h⟩ A B C
    specialize h ![B-a*C/b,A,-C/b,0]
    rw [he] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hb]
    ring
  · intro h
    refine ⟨fun _ => one_ne_zero, ?_⟩
    intro v
    rw [he]
    apply h

abbrev CoordParam := (ℂ × ℂ × ℂ) ⊕ (ℂ × ℂ)

def coordEncode : CoordParam → (Fin 4 → ℂ)
  | .inl (t,a,b) => coordFiniteMatrix t a b
  | .inr (a,b) => coordAffineMatrix a b

noncomputable def coordDecode (m : Fin 4 → ℂ) : CoordParam :=
  if m 2 = 0 then .inr (m 1 / m 3, m 0 / m 3)
  else
    let t := -m 3 / m 2
    let a := m 0 / m 2
    .inl (t,a,m 1 / m 2 + a*t)

@[simp] theorem coord_decode_encode (p : CoordParam) :
    coordDecode (coordEncode p) = p := by
  rcases p with ⟨t,a,b⟩ | ⟨a,b⟩
  · simp [coordDecode, coordEncode, coordFiniteMatrix]
  · simp [coordDecode, coordEncode, coordAffineMatrix]

private theorem coord_div_scale (x y c : ℂ) (hc : c ≠ 0) :
    (c*x)/(c*y) = x/y := by
  rw [mul_div_mul_left _ _ hc]

theorem coord_decode_scale (m : Fin 4 → ℂ) {k : ℂ} (hk : k ≠ 0) :
    coordDecode (coordScale k m) = coordDecode m := by
  by_cases h2 : m 2 = 0 <;>
    simp [coordDecode, coordScale, h2, hk, ← mul_neg, coord_div_scale _ _ _ hk]

theorem coord_decode_normalize {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2) :
    coordDecode (coordNormalize m) = coordDecode m :=
  coord_decode_scale m (coord_normalize_factor_ne hd)

theorem coord_encode_decode {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2) :
    ∃ k : ℂ, k ≠ 0 ∧ coordEncode (coordDecode m) = coordScale k m := by
  by_cases h2 : m 2 = 0
  · have h3 : m 3 ≠ 0 := by
      intro he
      simp [h2,he] at hd
    refine ⟨(m 3)⁻¹, inv_ne_zero h3, ?_⟩
    funext i
    fin_cases i <;> simp [coordEncode, coordDecode, coordScale, coordAffineMatrix,
      h2, h3, div_eq_inv_mul]
  · refine ⟨(m 2)⁻¹, inv_ne_zero h2, ?_⟩
    funext i
    fin_cases i <;> simp [coordEncode, coordDecode, coordScale, coordFiniteMatrix,
      h2, div_eq_inv_mul]

abbrev CoordSolutions {n : ℕ} (X y : Fin n → ℝ) :=
  {p : ℂ × ℂ × ℂ // coordFiniteEquations X y p.1 p.2.1 p.2.2} ⊕
  {p : ℂ × ℂ // coordAffineEquations X y p.1 p.2}

def coordForget {n : ℕ} {X y : Fin n → ℝ} : CoordSolutions X y → CoordParam
  | .inl p => .inl p.val
  | .inr p => .inr p.val

theorem coord_forget_injective {n : ℕ} {X y : Fin n → ℝ} :
    Function.Injective (coordForget (X := X) (y := y)) := by
  intro p q h
  cases p <;> cases q <;> simp_all [coordForget, Subtype.ext_iff]

theorem coord_encode_regular {n : ℕ} {X y : Fin n → ℝ} (p : CoordSolutions X y) :
    coordRegular X y (coordEncode (coordForget p)) := by
  rcases p with ⟨⟨t,a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩
  · exact (coord_finite_regular_iff X y t a b).2 h
  · exact (coord_affine_regular_iff X y a b).2 h

noncomputable def coordToCritical {n : ℕ} {X y : Fin n → ℝ} (p : CoordSolutions X y) :
    {m : Fin 4 → ℂ // IsCritical X y m} :=
  ⟨coordNormalize (coordEncode (coordForget p)), coord_normalize_critical (coord_encode_regular p)⟩

theorem coord_toCritical_injective {n : ℕ} {X y : Fin n → ℝ} :
    Function.Injective (coordToCritical (X := X) (y := y)) := by
  intro p q h
  have hev := congrArg (fun v : {m : Fin 4 → ℂ // IsCritical X y m} => coordDecode v.val) h
  change coordDecode (coordNormalize (coordEncode (coordForget p))) =
    coordDecode (coordNormalize (coordEncode (coordForget q))) at hev
  rw [coord_decode_normalize (coord_encode_regular p).1,
    coord_decode_normalize (coord_encode_regular q).1, coord_decode_encode,
    coord_decode_encode] at hev
  exact coord_forget_injective hev

theorem coord_toCritical_surjective {n : ℕ} {X y : Fin n → ℝ} :
    Function.Surjective (coordToCritical (X := X) (y := y)) := by
  rintro ⟨m,hm⟩
  obtain ⟨hn,hr⟩ := (coord_critical_iff X y m).1 hm
  obtain ⟨k,hk,he⟩ := coord_encode_decode hr.1
  have hp : coordRegular X y (coordEncode (coordDecode m)) := by
    rw [he]
    exact coord_regular_scale hk hr
  have hm' : coordNormalize (coordEncode (coordDecode m)) = m := by
    rw [he, coord_normalize_scale hk, coord_normalize_fixed hr.1 hn]
  cases h : coordDecode m with
  | inl p =>
    rcases p with ⟨t,a,b⟩
    rw [h] at hp hm'
    have heq := (coord_finite_regular_iff X y t a b).1 hp
    exact ⟨.inl ⟨(t,a,b),heq⟩, Subtype.ext hm'⟩
  | inr p =>
    rcases p with ⟨a,b⟩
    rw [h] at hp hm'
    have heq := (coord_affine_regular_iff X y a b).1 hp
    exact ⟨.inr ⟨(a,b),heq⟩, Subtype.ext hm'⟩

noncomputable def coordCriticalEquiv {n : ℕ} (X y : Fin n → ℝ) :
    {m : Fin 4 → ℂ // IsCritical X y m} ≃ CoordSolutions X y :=
  (Equiv.ofBijective coordToCritical ⟨coord_toCritical_injective, coord_toCritical_surjective⟩).symm

end CoordImplementation

end OMA.S_arxiv_2402_00648

namespace MobiusAlignment

open scoped BigOperators

theorem affineObstruction_eq_zero_of_moments {K : Type*} [Field K] {n : ℕ}
    (x y : Fin n → K) (a b : K)
    (h : ((∑ i, (a+b*x i-y i)) = 0 ∧ (∑ i, (a+b*x i-y i)*x i) = 0 ∧
      (∑ i, (a+b*x i-y i)*x i^2) = 0)) : affineObstruction x y = 0 := by
  obtain ⟨h0,h1,h2⟩ := (residual_moments_iff x y a b).1 h
  simp only [Fintype.card_fin] at h0
  have hfirst : (n : K) * (∑ i, y i * x i) - (∑ i, y i) * (∑ i, x i) =
      b * ((n : K) * (∑ i, x i^2) - (∑ i, x i)^2) := by
    linear_combination (∑ i, x i) * h0 - (n : K) * h1
  have hsecond : (n : K) * (∑ i, y i * x i^2) - (∑ i, y i) * (∑ i, x i^2) =
      b * ((n : K) * (∑ i, x i^3) - (∑ i, x i) * (∑ i, x i^2)) := by
    linear_combination (∑ i, x i^2) * h0 - (n : K) * h2
  unfold affineObstruction
  rw [hfirst,hsecond]
  ring

theorem noAffine_of_affineFactor_eval_ne_zero {n : ℕ} {x y : Fin n → ℝ}
    (hF : MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0) (a b : ℂ) :
    ¬ OMA.S_arxiv_2402_00648.coordAffineEquations x y a b := by
  rintro ⟨_, h0, h1, h2⟩
  have he := affineObstruction_eq_zero_of_moments
    (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) a b ⟨h0,h1,h2⟩
  have hmap := map_affineObstruction Complex.ofRealHom x y
  simp only [Complex.ofRealHom_eq_coe] at hmap
  rw [← hmap] at he
  apply hF
  rw [eval_affineFactor]
  exact Complex.ofReal_eq_zero.mp he

end MobiusAlignment

namespace MobiusAlignment

open scoped BigOperators
open Polynomial
open OMA.S_arxiv_2402_00648

noncomputable section

variable {n : ℕ}

def poleAmplitude (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  poleA (poleU x t) y / poleC (poleU x t)

def poleIntercept (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  ((∑ i, y i) - poleAmplitude x y t * (∑ i, poleU x t i)) / (n : ℂ)

theorem regular_root_avoids {x y : Fin n → ℂ} (hr : RegularCriticalData x y)
    {t : ℂ} (ht : (criticalPoly x y).eval t = 0) :
    (nodePoly x).eval t ≠ 0 ∧ (centeredNumer x y).eval t ≠ 0 ∧ (gram x).eval t ≠ 0 := by
  have hf : (forbiddenPoly x y).eval t ≠ 0 := by
    intro hf
    obtain ⟨a, b, hab⟩ := hr.1.2.2
    have he := congrArg (fun p : ℂ[X] => p.eval t) hab
    simp only [eval_add, eval_mul, ht, hf, mul_zero, add_zero, eval_one] at he
    exact zero_ne_one he
  simpa only [forbiddenPoly, eval_mul, mul_ne_zero_iff, and_assoc] using hf

theorem node_ne_implies_input_ne {x : Fin n → ℂ} {t : ℂ}
    (hp : (nodePoly x).eval t ≠ 0) : ∀ i, x i ≠ t := by
  intro i hi
  apply hp
  rw [nodePoly_factor x i]
  simp [hi]

theorem finite_critical_is_root (X Y : Fin n → ℝ) (t a b : ℂ)
    (h : coordFiniteEquations X Y t a b) :
    (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0 := by
  obtain ⟨_, ht, h0, h1, h2⟩ := h
  have he := affineObstruction_eq_zero_of_moments
    (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) a b ⟨h0, h1, h2⟩
  rw [eval_criticalPoly_at_pole _ _ _ ht]
  have he' : poleA (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) *
        poleD (poleU (fun i => (X i : ℂ)) t) -
      poleE (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) *
        poleC (poleU (fun i => (X i : ℂ)) t) = 0 := by
    exact he
  rw [he', mul_zero]

theorem finite_parameters_unique (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)))
    (t a b : ℂ) (h : coordFiniteEquations X Y t a b) :
    a = poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t ∧
      b = poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t := by
  have hroot := finite_critical_is_root X Y t a b h
  have hav := regular_root_avoids hr hroot
  obtain ⟨_, ht, h0, h1, h2⟩ := h
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : poleC (poleU (fun i => (X i : ℂ)) t) ≠ 0 := by
    intro hC
    apply hav.2.2
    rw [eval_gram_at_pole _ _ ht, hC, mul_zero]
  have he := (residual_moments_iff_eliminated
    (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) a b
      (by simpa using hnC) (by simpa only [Fintype.card_fin, poleC] using hC)).mp ⟨h0, h1, h2⟩
  simpa only [poleIntercept, poleAmplitude, poleA, poleC, Fintype.card_fin] using
    And.intro he.1 he.2.1

theorem finite_of_root (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)))
    (t : ℂ) (hroot : (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0) :
    coordFiniteEquations X Y t
      (poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t)
      (poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t) := by
  let x : Fin n → ℂ := fun i => X i
  let y : Fin n → ℂ := fun i => Y i
  let u := poleU x t
  have hav := regular_root_avoids hr hroot
  have ht : ∀ i, x i ≠ t := node_ne_implies_input_ne hav.1
  have hC : poleC u ≠ 0 := by
    intro hC
    apply hav.2.2
    rw [eval_gram_at_pole _ _ ht]
    change (nodePoly x).eval t ^ 2 * poleC u = 0
    rw [hC, mul_zero]
  have hA : poleA u y ≠ 0 := by
    intro hA
    apply hav.2.1
    rw [eval_centeredNumer_at_pole _ _ _ ht]
    change -(nodePoly x).eval t * poleA u y = 0
    rw [hA, mul_zero]
  have hscalar : poleA u y * poleD u - poleE u y * poleC u = 0 := by
    have hh := hroot
    rw [eval_criticalPoly_at_pole _ _ _ ht] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hav.1)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨div_ne_zero hA hC, ht, ?_⟩
  apply (residual_moments_iff_eliminated u y _ _ (by simpa using hnC)
    (by simpa only [Fintype.card_fin, poleC] using hC)).mpr
  simp only [Fintype.card_fin]
  refine ⟨rfl, rfl, ?_⟩
  simpa only [poleA, poleC, poleD, poleE, Fintype.card_fin] using
    (sub_eq_zero.mp hscalar).symm

noncomputable def finiteCriticalEquivRoots (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))) :
    {p : ℂ × ℂ × ℂ // coordFiniteEquations X Y p.1 p.2.1 p.2.2} ≃
      {t : ℂ // (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0} where
  toFun p := ⟨p.1.1, finite_critical_is_root X Y p.1.1 p.1.2.1 p.1.2.2 p.2⟩
  invFun t := ⟨(t.1,
    poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t.1,
    poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t.1),
      finite_of_root hn X Y hr t.1 t.2⟩
  left_inv := by
    rintro ⟨⟨t, a, b⟩, h⟩
    apply Subtype.ext
    obtain ⟨ha, hb⟩ := finite_parameters_unique hn X Y hr t a b h
    change (t, poleIntercept _ _ t, poleAmplitude _ _ t) = (t, a, b)
    rw [← ha, ← hb]
  right_inv := by intro t; exact Subtype.ext rfl

end

end MobiusAlignment

namespace MobiusAlignment

open OMA.S_arxiv_2402_00648

noncomputable def discardEmptyRight (α β : Type*) [IsEmpty β] : (α ⊕ β) ≃ α where
  toFun := Sum.elim id isEmptyElim
  invFun := Sum.inl
  left_inv := by intro z; cases z with | inl a => rfl | inr b => exact isEmptyElim b
  right_inv := by intro a; rfl

noncomputable def criticalEquivFin {n : ℕ} (hn : 4 ≤ n) (x y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (x i : ℂ)) (fun i => (y i : ℂ)))
    (ha : MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0) :
    {m : Fin 4 → ℂ // IsCritical x y m} ≃ Fin (3 * n - 8) := by
  letI : IsEmpty {p : ℂ × ℂ // coordAffineEquations x y p.1 p.2} :=
    ⟨fun p => noAffine_of_affineFactor_eval_ne_zero ha p.1.1 p.1.2 p.2⟩
  exact (coordCriticalEquiv x y).trans <|
    (discardEmptyRight _ _).trans <|
      (finiteCriticalEquivRoots hn x y hr).trans <|
        (evalZeroEquivFin _ hr.1.2.1).trans (finCongr hr.1.1)

end MobiusAlignment

open MobiusAlignment

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00648.main := by
  intro n hn
  obtain ⟨p, hp, hgood⟩ := exists_real_certificate_of_witness hn
    (exists_regularCriticalData n hn)
  refine ⟨p * affineFactor n, mul_ne_zero hp (affineFactor_ne_zero hn), ?_⟩
  intro x y hxy _hx
  have hprod : MvPolynomial.eval (Sum.elim x y) p ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hxy
  exact ⟨criticalEquivFin hn x y (hgood x y hprod.1) hprod.2⟩
#print axioms OMA.solution
