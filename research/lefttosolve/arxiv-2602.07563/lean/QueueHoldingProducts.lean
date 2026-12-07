import QueueOccupationRow

noncomputable section
namespace WastlundQueueHoldingProducts

open WastlundQueueOccupationRow

/-- Each listed atom records its nonnegative mass separately from its holding scales. -/
structure Atom where
  weight : ℝ
  scales : List ℝ

def holding (a : ℝ) (u : ℂ) : ℂ := (1 - (a : ℂ)*u)⁻¹

def product (u : ℂ) : List ℝ → ℂ
  | [] => 1
  | a :: xs => holding a u * product u xs

def eval (u : ℂ) : List Atom → ℂ
  | [] => 0
  | p :: ps => (p.weight : ℂ) * product u p.scales + eval u ps

def push (b : ℝ) (ys : List ℝ) (ps : List Atom) : List Atom :=
  ps.map (fun p => ⟨b*p.weight, ys ++ p.scales⟩)

theorem product_append (u : ℂ) (xs ys : List ℝ) :
    product u (xs ++ ys) = product u xs * product u ys := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih => simp [product, ih, mul_assoc]

theorem eval_append (u : ℂ) (xs ys : List Atom) :
    eval u (xs ++ ys) = eval u xs + eval u ys := by
  induction xs with
  | nil => simp [eval]
  | cons a xs ih => simp [eval, ih, add_assoc]

theorem eval_push (u : ℂ) (b : ℝ) (ys : List ℝ) (ps : List Atom) :
    eval u (push b ys ps) = ((b : ℂ) * product u ys) * eval u ps := by
  induction ps with
  | nil => simp [push, eval]
  | cons p ps ih =>
    change (((b*p.weight : ℝ) : ℂ) * product u (ys ++ p.scales) + eval u (push b ys ps)) = _
    rw [Complex.ofReal_mul, product_append, ih, eval]
    ring

def base (nu r : ℕ) : ℝ := (nu : ℝ) + r + 1

def mark (nu r : ℕ) (c : ℝ) : ℝ := (((r : ℝ)+1)/base nu r)*c

theorem base_pos (nu r : ℕ) : 0 < base nu r := by
  unfold base
  positivity

/-- Identity also at a pole, using Lean's totalized reciprocal. -/
theorem scaled_holding (nu r : ℕ) (c : ℝ) (u : ℂ) :
    ((base nu r : ℝ) : ℂ)⁻¹ * holding (mark nu r c) u =
    (rate nu ((c : ℂ)*u) r)⁻¹ := by
  have hb : ((base nu r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (base_pos nu r).ne'
  have hfac : rate nu ((c : ℂ)*u) r =
      ((base nu r : ℝ) : ℂ) * (1 - (mark nu r c : ℂ)*u) := by
    unfold rate mark
    push_cast
    field_simp [hb]
    unfold base
    push_cast
    ring
  rw [hfac]
  unfold holding
  by_cases h : 1 - (mark nu r c : ℂ)*u = 0
  · simp [h]
  · field_simp [h, hb]

/-- Exact finite list for a row occupation. Each recursion consumes one holding. -/
def down (nu : ℕ) (c : ℝ) (incoming : ℕ → List Atom) : ℕ → ℕ → List Atom
  | 0, _ => []
  | len+1, r => push (base nu r)⁻¹ [mark nu r c]
      (incoming r ++ push ((r : ℝ)+1+1) [] (down nu c incoming len (r+1)))

theorem eval_down (nu : ℕ) (c : ℝ) (u : ℂ) (incoming : ℕ → List Atom) (len r : ℕ) :
    eval u (down nu c incoming len r) =
      descend nu ((c : ℂ)*u) (fun q => eval u (incoming q)) len r := by
  induction len generalizing r with
  | zero => rfl
  | succ len ih =>
    rw [down, eval_push, eval_append, eval_push, ih, descend]
    simp only [product, mul_one, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
    rw [scaled_holding]
    ring

/-- Endpoint zero is the last death. Positive endpoints multiply occupation by the horizon rate. -/
def row (n nu : ℕ) (c : ℝ) (incoming : ℕ → List Atom) : ℕ → List Atom
  | 0 => down nu c incoming n 0
  | r+1 => push (nu : ℝ) [] (down nu c incoming (n-r) r)

theorem eval_row (n nu : ℕ) (c : ℝ) (u : ℂ) (incoming : ℕ → List Atom) (r : ℕ) :
    eval u (row n nu c incoming r) =
      endpoint nu (occupations n nu ((c : ℂ)*u) (fun q => eval u (incoming q))) r := by
  cases r with
  | zero => simpa [row, endpoint, occupations] using eval_down nu c u incoming n 0
  | succ r =>
    rw [row, eval_push, eval_down]
    simp [endpoint, occupations, product]

/-- Evaluation at zero recovers the sum of the actual listed weights. -/
theorem eval_zero (ps : List Atom) : eval 0 ps = ((ps.map Atom.weight).sum : ℝ) := by
  have h (ss : List ℝ) : product 0 ss = 1 := by
    induction ss with
    | nil => rfl
    | cons a ss ih => simp [product, holding, ih]
  induction ps with
  | nil => simp [eval]
  | cons p ps ih => simp [eval, h, ih]

end WastlundQueueHoldingProducts
