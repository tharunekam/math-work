prelude
import Init.Data.List.Lemmas
import Init.Omega

namespace PrimePaleyFactorization

universe u v w

structure Term (I : Type u) (J : Type v) (K : Type w) where
  left : I → K
  right : J → K

variable {I : Type u} {J : Type v} {K : Type w}
variable [OfNat K 0] [Add K] [Mul K]

/-- Exact evaluation of a finite sum of products of a row and a column function. -/
def value : List (Term I J K) → I → J → K
  | [], _, _ => 0
  | t :: ts, i, j => t.left i * t.right j + value ts i j

/-- For matrices over a field, this is factorization through at most r coordinates. -/
def WidthAtMost (M : I → J → K) (r : Nat) : Prop :=
  ∃ terms : List (Term I J K), terms.length ≤ r ∧ ∀ i j, M i j = value terms i j

variable {I' : Type u} {J' : Type v} [Neg K] [Sub K]

/-- Pull back the two consecutive submatrices and subtract their entries. -/
def delta (M : I → J → K) (r₁ r₀ : I' → I) (c₁ c₀ : J' → J) (i : I') (j : J') : K :=
  M (r₁ i) (c₀ j) - M (r₀ i) (c₁ j)

private def doubled (r₁ r₀ : I' → I) (c₁ c₀ : J' → J) :
    List (Term I J K) → List (Term I' J' K)
  | [] => []
  | t :: ts =>
      ⟨fun i => t.left (r₁ i),fun j => t.right (c₀ j)⟩ ::
      ⟨fun i => -t.left (r₀ i),fun j => t.right (c₁ j)⟩ ::
      doubled r₁ r₀ c₁ c₀ ts

omit [OfNat K 0] [Add K] [Mul K] [Sub K] in
private theorem doubled_length (r₁ r₀ : I' → I) (c₁ c₀ : J' → J)
    (ts : List (Term I J K)) :
    (doubled r₁ r₀ c₁ c₀ ts).length = 2*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [doubled,List.length_cons,ih]
    omega

private theorem doubled_value (zero : (0:K)-0=0)
    (expand : ∀ a b c d x y : K, (a*b+x)-(c*d+y)=a*b+((-c)*d+(x-y)))
    (r₁ r₀ : I' → I) (c₁ c₀ : J' → J) (ts : List (Term I J K)) (i : I') (j : J') :
    value ts (r₁ i) (c₀ j) - value ts (r₀ i) (c₁ j) = value (doubled r₁ r₀ c₁ c₀ ts) i j := by
  induction ts with
  | nil => exact zero
  | cons t ts ih =>
    simp only [value,doubled]
    rw [expand,ih]

/-- An explicit factorization of a displacement from a factorization of the matrix.
The zero and expansion identities recorded as hypotheses hold over every field. -/
theorem delta_width (zero : (0:K)-0=0)
    (expand : ∀ a b c d x y : K, (a*b+x)-(c*d+y)=a*b+((-c)*d+(x-y)))
    (M : I → J → K) (r : Nat) (fits : WidthAtMost M r)
    (r₁ r₀ : I' → I) (c₁ c₀ : J' → J) :
    WidthAtMost (delta M r₁ r₀ c₁ c₀) (2*r) := by
  cases fits with
  | intro ts h =>
    refine ⟨doubled r₁ r₀ c₁ c₀ ts,?_,?_⟩
    · rw [doubled_length]
      exact Nat.mul_le_mul_left 2 h.1
    · intro i j
      change M (r₁ i) (c₀ j) - M (r₀ i) (c₁ j) = _
      rw [h.2 (r₁ i) (c₀ j), h.2 (r₀ i) (c₁ j)]
      exact doubled_value zero expand r₁ r₀ c₁ c₀ ts i j

omit [OfNat K 0] [Mul K] [Neg K] in
/-- Equal shifted entries of a Hankel correction cancel from the displacement. -/
theorem hankel_cancels (cancel : ∀ a b c : K, (a+c)-(b+c)=a-b)
    (M H : I → J → K) (r₁ r₀ : I' → I) (c₁ c₀ : J' → J)
    (hankel : ∀ i j, H (r₁ i) (c₀ j) = H (r₀ i) (c₁ j)) :
    delta (fun i j => M i j + H i j) r₁ r₀ c₁ c₀ = delta M r₁ r₀ c₁ c₀ := by
  funext i j
  change (M (r₁ i) (c₀ j) + H (r₁ i) (c₀ j)) -
    (M (r₀ i) (c₁ j) + H (r₀ i) (c₁ j)) = _
  rw [hankel,cancel]
  rfl

omit [OfNat K 0] [Add K] [Mul K] [Neg K] in
/-- Compression by multiplication by a polynomial commutes with the displacement,
as soon as the long and short coefficient inclusions intertwine both shifts. -/
theorem delta_compression {L : Type u} {L' : Type u} {B : Type v} {B' : Type v}
    (M : I → J → K) (R : L → I) (C : B → J) (shortR : L' → I') (shortC : B' → J')
    (r₁ r₀ : I' → I) (c₁ c₀ : J' → J) (l₁ l₀ : L' → L) (b₁ b₀ : B' → B)
    (hr₁ : ∀ i, R (l₁ i) = r₁ (shortR i)) (hr₀ : ∀ i, R (l₀ i) = r₀ (shortR i))
    (hc₁ : ∀ j, C (b₁ j) = c₁ (shortC j)) (hc₀ : ∀ j, C (b₀ j) = c₀ (shortC j)) :
    delta (fun i j => M (R i) (C j)) l₁ l₀ b₁ b₀ =
      fun i j => delta M r₁ r₀ c₁ c₀ (shortR i) (shortC j) := by
  funext i j
  change M (R (l₁ i)) (C (b₀ j)) - M (R (l₀ i)) (C (b₁ j)) = _
  rw [hr₁,hr₀,hc₁,hc₀]
  rfl

/-- Any successful low-width edit would give a short expansion of the fixed displacement. -/
theorem hankel_width_obstruction (zero : (0:K)-0=0)
    (expand : ∀ a b c d x y : K, (a*b+x)-(c*d+y)=a*b+((-c)*d+(x-y)))
    (cancel : ∀ a b c : K, (a+c)-(b+c)=a-b)
    (M H : I → J → K) (r : Nat) (r₁ r₀ : I' → I) (c₁ c₀ : J' → J)
    (hankel : ∀ i j, H (r₁ i) (c₀ j) = H (r₀ i) (c₁ j))
    (large : ¬ WidthAtMost (delta M r₁ r₀ c₁ c₀) (2*r)) :
    ¬ WidthAtMost (fun i j => M i j + H i j) r := by
  intro fits
  have small := delta_width zero expand (fun i j => M i j + H i j) r fits r₁ r₀ c₁ c₀
  rw [hankel_cancels cancel M H r₁ r₀ c₁ c₀ hankel] at small
  exact large small

/-- Concrete specialization for integral factorizations. -/
theorem integer_hankel_width_obstruction (M H : I → J → Int) (r : Nat)
    (r₁ r₀ : I' → I) (c₁ c₀ : J' → J)
    (hankel : ∀ i j, H (r₁ i) (c₀ j) = H (r₀ i) (c₁ j))
    (large : ¬ WidthAtMost (delta M r₁ r₀ c₁ c₀) (2*r)) :
    ¬ WidthAtMost (fun i j => M i j + H i j) r := by
  apply hankel_width_obstruction (by decide) ?_ ?_ M H r r₁ r₀ c₁ c₀ hankel large
  · intro a b c d x y
    rw [Int.neg_mul]
    omega
  · intro a b c
    omega

end PrimePaleyFactorization


#print axioms PrimePaleyFactorization.delta_width
#print axioms PrimePaleyFactorization.hankel_cancels
#print axioms PrimePaleyFactorization.delta_compression
#print axioms PrimePaleyFactorization.hankel_width_obstruction
#print axioms PrimePaleyFactorization.integer_hankel_width_obstruction
