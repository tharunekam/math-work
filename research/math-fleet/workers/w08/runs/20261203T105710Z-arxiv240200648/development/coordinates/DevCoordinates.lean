import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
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
  <;> ring

private theorem coord_finite_variation (x t a b : ℂ) (v : Fin 4 → ℂ) (h : x ≠ t) :
    ((v 0*x+v 1)*(x-t)-(a*x+(b-a*t))*(v 2*x+v 3))/(x-t)^2 =
      (v 0-a*v 2) +
      (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*(x-t)⁻¹ +
      (-b*(v 2*t+v 3))*((x-t)⁻¹)^2 := by
  field_simp [sub_ne_zero.mpr h]
  <;> ring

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
    <;> ring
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
    <;> ring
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
