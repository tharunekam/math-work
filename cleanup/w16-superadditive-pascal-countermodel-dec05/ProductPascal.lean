import Mathlib.Tactic

namespace RamseyProductClosure

def Additive (W : ℕ → ℕ → ℕ) : Prop :=
  (∀ a b y, W a y + W b y ≤ W (a+b) y) ∧
  (∀ x a b, W x a + W x b ≤ W x (a+b))

def Multiplicative (W : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b c d, W a b * W c d ≤ W (a*c) (b*d)

def PascalAt (W : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  W x y ≤ W (x-1) y + W x (y-1) + 1

private theorem mono_x {W : ℕ → ℕ → ℕ} (h : Additive W)
    (y : ℕ) {a b : ℕ} (hab : a ≤ b) : W a y ≤ W b y := by
  have hs := h.1 a (b-a) y
  rw [show a+(b-a)=b by omega] at hs
  omega

private theorem mono_y {W : ℕ → ℕ → ℕ} (h : Additive W)
    (x : ℕ) {a b : ℕ} (hab : a ≤ b) : W x a ≤ W x b := by
  have hs := h.2 x a (b-a)
  rw [show a+(b-a)=b by omega] at hs
  omega

private theorem product_pred (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    a*(c-1)+(a-1)=a*c-1 := by
  have h : a*(c-1)+a=a*c := by
    calc
      _ = a*((c-1)+1) := by ring
      _ = a*c := by rw [show (c-1)+1=c by omega]
  omega

/-- An exact Pascal bound at two factors suffices at their product when the
value is the product of the factor values. All boundary arguments are allowed. -/
theorem product_pascal {W : ℕ → ℕ → ℕ} (hs : Additive W)
    (hp : Multiplicative W) (a b c d : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hA : PascalAt W a b) (hB : PascalAt W c d) :
    W a b * W c d ≤ W (a*c-1) (b*d) + W (a*c) (b*d-1) + 1 := by
  have hbd : b ≤ b*d := by
    simpa using Nat.mul_le_mul_left b (show 1 ≤ d by omega)
  have hac : a ≤ a*c := by
    simpa using Nat.mul_le_mul_left a (show 1 ≤ c by omega)
  have hx := hs.1 (a*(c-1)) (a-1) (b*d)
  rw [product_pred a c ha hc] at hx
  have hy := hs.2 (a*c) (b*(d-1)) (b-1)
  rw [product_pred b d hb hd] at hy
  have hx' := hp a b (c-1) d
  have hy' := hp a b c (d-1)
  have hmx := mono_y hs (a-1) hbd
  have hmy := mono_x hs (b-1) hac
  have hl : W a b * W (c-1) d + W (a-1) b ≤ W (a*c-1) (b*d) := by
    omega
  have hr : W a b * W c (d-1) + W a (b-1) ≤ W (a*c) (b*d-1) := by
    omega
  unfold PascalAt at hA hB
  calc
    W a b * W c d ≤ W a b * (W (c-1) d + W c (d-1) + 1) :=
      Nat.mul_le_mul_left _ hB
    _ = W a b * W (c-1) d + W a b * W c (d-1) + W a b := by ring
    _ ≤ W (a*c-1) (b*d) + W (a*c) (b*d-1) + 1 := by omega

/-- A finite recursion that chooses either the base, a proper additive cut,
or a proper multiplicative split. The smaller-sum clauses are explicit. -/
def OptimalComposition (V W : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, 0 < x → 0 < y →
    W x y ≤ V x y ∨
    (∃ a b, 0<a ∧ 0<b ∧ a+b=x ∧ W x y = W a y + W b y) ∨
    (∃ a b, 0<a ∧ 0<b ∧ a+b=y ∧ W x y = W x a + W x b) ∨
    (∃ a b c d, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      a*c=x ∧ b*d=y ∧ a+b<x+y ∧ c+d<x+y ∧ W x y=W a b*W c d)

/-- Both additive joins and lexicographic products preserve the exact Pascal
upper inequality at an optimal-composition envelope. -/
theorem pascal_of_optimalComposition {V W : ℕ → ℕ → ℕ}
    (hv : ∀ x y, 0<x → 0<y → PascalAt V x y)
    (hVW : ∀ x y, V x y ≤ W x y)
    (hs : Additive W) (hp : Multiplicative W) (ho : OptimalComposition V W) :
    ∀ x y, 0<x → 0<y → PascalAt W x y := by
  have aux : ∀ n x y : ℕ, x+y≤n → 0<x → 0<y → PascalAt W x y := by
    intro n
    induction n with
    | zero =>
      intro x y hn hx hy
      omega
    | succ n ih =>
      intro x y hn hx hy
      unfold PascalAt
      rcases ho x y hx hy with h | ⟨a,b,ha,hb,hab,he⟩ |
          ⟨a,b,ha,hb,hab,he⟩ | ⟨a,b,c,d,ha,hb,hc,hd,hac,hbd,hs1,hs2,he⟩
      · have h0 := hv x y hx hy
        unfold PascalAt at h0
        have h1 := hVW (x-1) y
        have h2 := hVW x (y-1)
        omega
      · have h0 := ih a y (by omega) ha hy
        unfold PascalAt at h0
        have h1 := hs.1 (a-1) b y
        rw [show a-1+b=x-1 by omega] at h1
        have h2 := mono_x hs (y-1) (show a≤x by omega)
        omega
      · have h0 := ih x a (by omega) hx ha
        unfold PascalAt at h0
        have h1 := hs.2 x (a-1) b
        rw [show a-1+b=y-1 by omega] at h1
        have h2 := mono_y hs (x-1) (show a≤y by omega)
        omega
      · have h0 := ih a b (by omega) ha hb
        have h1 := ih c d (by omega) hc hd
        have hprod := product_pascal hs hp a b c d ha hb hc hd h0 h1
        rw [hac, hbd] at hprod
        exact he.trans_le hprod
  intro x y hx hy
  exact aux (x+y) x y (le_refl _) hx hy

#print axioms product_pred
#print axioms product_pascal
#print axioms pascal_of_optimalComposition

end RamseyProductClosure
