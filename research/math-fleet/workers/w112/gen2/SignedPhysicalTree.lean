import TreeIncidenceWeight

/-! Integral basis change for literal signed edge rows and one weighted physical row. -/
namespace W112.SignedPhysicalTree

open W112.TreeIncidenceWeight

variable {I V E : Type*}

private def flipEquiv (a : I → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    (I → ℤ) ≃ (I → ℤ) where
  toFun f i := a i * f i
  invFun f i := a i * f i
  left_inv f := by funext i; rcases ha i with h | h <;> simp [h]
  right_inv f := by funext i; rcases ha i with h | h <;> simp [h]

/-- Independent row and column sign changes preserve an integral basis. -/
theorem bijective_of_signed_coordinates [Fintype I] [Fintype V]
    (a b : I → V → ℤ) (x : V → ℤ) (y : I → ℤ)
    (hx : ∀ v, x v = 1 ∨ x v = -1) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (commutes : ∀ i v, x v * a i v = y i * b i v)
    (basis : Function.Bijective (columns b)) : Function.Bijective (columns a) := by
  let s := flipEquiv y hy
  let t := flipEquiv x hx
  have eq (f : I → ℤ) : t (columns a f) = columns b (s f) := by
    funext v
    change x v * (∑ i, f i • a i) v = (∑ i, (y i * f i) • b i) v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      x v * (f i * a i v) = f i * (x v * a i v) := by ring
      _ = (y i * f i) * b i v := by rw [commutes]; ring
  constructor
  · intro f g h
    exact s.injective (basis.1 ((eq f).symm.trans ((congrArg t h).trans (eq g))))
  · intro z
    obtain ⟨f,h⟩ := basis.2 (t z)
    refine ⟨s.symm f,t.injective ?_⟩
    rw [eq,s.apply_symm_apply,h]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def signedRows (s t : E → V) (a b : E → ℤ) (w : V → ℤ) : E ⊕ Unit → V → ℤ :=
  Sum.elim (fun e v => a e * atom (s e) v + b e * atom (t e) v) (fun _ => w)

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem flip_atom (x : V → ℤ) (c : ℤ) (j v : V) :
    x v * (c * atom j v) = (x j * c) * atom j v := by
  by_cases h : j = v
  · subst v
    simp [atom]
  · simp [atom,h]

/-- A satisfied signed spanning tree and a single physical row of switched
sum +1 or −1 are a full integral basis in the original coordinates. -/
theorem signed_tree_unit (s t : E → V) (a b : E → ℤ) (w x : V → ℤ)
    (conn : EdgeConnected s t) (r : V) (card : Fintype.card E + 1 = Fintype.card V)
    (hx : ∀ v, x v = 1 ∨ x v = -1) (hb : ∀ e, b e = 1 ∨ b e = -1)
    (opposite : ∀ e, x (s e) * a e = -(x (t e) * b e))
    (unit : total (fun v => x v * w v) = 1 ∨ total (fun v => x v * w v) = -1) :
    Function.Bijective (columns (signedRows s t a b w)) := by
  let y : E ⊕ Unit → ℤ := Sum.elim (fun e => x (t e) * b e) (fun _ => 1)
  let regular : E ⊕ Unit → V → ℤ :=
    Sum.elim (incidenceColumn s t) (fun _ => fun v => x v * w v)
  have hy (i) : y i = 1 ∨ y i = -1 := by
    cases i with
    | inl e =>
      change x (t e) * b e = 1 ∨ x (t e) * b e = -1
      rcases hx (t e) with h | h <;> rcases hb e with k | k <;> norm_num [h,k]
    | inr u => exact Or.inl rfl
  apply bijective_of_signed_coordinates (signedRows s t a b w) regular x y hx hy
  · intro i v
    cases i with
    | inl e =>
      change x v * (a e * atom (s e) v + b e * atom (t e) v) =
        (x (t e) * b e) * (atom (t e) v - atom (s e) v)
      rw [mul_add,flip_atom,flip_atom,opposite]
      ring
    | inr u =>
      change x v * w v = 1 * (x v * w v)
      rw [one_mul]
  · exact weighted_bijective s t conn r card _ unit

end W112.SignedPhysicalTree
