import Mathlib
import W868Draft.LocalHomeConflicts

/-! # Hilbert-space triangle-free covers
Signed coordinates and local home tags yield countable edge covers. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.HilbertCover
open SimpleGraph W868.LocalHomeConflicts

variable {V J : Type*}

/-- Point-countably supported real coordinates with an opposite-sign witness on
each edge give a countable triangle-free cover by the local home-colouring theorem. -/
theorem of_signed_coordinates (G : SimpleGraph V) (f : V → J → ℝ)
    (small : ∀ x, (Function.support (f x)).Countable)
    (witness : ∀ x y, G.Adj x y → ∃ i, f x i * f y i < 0) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let bad (x y : V) : Set J := {i | f x i * f y i < 0}
  let pick (s : Set J) : Option J := if h : s.Nonempty then some h.choose else none
  let home (x y : V) := pick (bad x y)
  have sym (x y : V) : home x y = home y x := by
    apply congrArg pick
    ext i
    exact (by simp [bad,mul_comm])
  have hit {x y : V} (e : G.Adj x y) : ∃ i, home x y = some i ∧ f x i * f y i < 0 := by
    have h : (bad x y).Nonempty := witness x y e
    exact ⟨h.choose,by simp [home,pick,h],h.choose_spec⟩
  have natcode (x : V) :
      ∃ u : Function.support (f x) → ℕ, Function.Injective u := by
    let : Countable (Function.support (f x)) := (small x).to_subtype
    exact Countable.exists_injective_nat _
  choose code inj using natcode
  let tag (x : V) (a : Option J) : ℕ := match a with
    | none => 0
    | some i => if h : i ∈ Function.support (f x) then code x ⟨i,h⟩ else 0
  have nz {a b : ℝ} (h : a * b < 0) : a ≠ 0 := by
    rintro rfl
    simp at h
  apply countable_cover G home tag (fun _ _ => 0) sym
  · intro x y z xy xz _ eq
    obtain ⟨i,hi,vi⟩ := hit xy
    obtain ⟨j,hj,vj⟩ := hit xz
    rw [hi,hj] at eq ⊢
    have ii : i ∈ Function.support (f x) := nz vi
    have jj : j ∈ Function.support (f x) := nz vj
    have t : code x ⟨i,ii⟩ = code x ⟨j,jj⟩ := by
      simpa only [tag,dif_pos ii,dif_pos jj] using eq
    exact congrArg some (congrArg Subtype.val (inj x t))
  · intro x y z xy xz yz e₁ e₂ _
    obtain ⟨i,hi,vi⟩ := hit xy
    obtain ⟨j,hj,vj⟩ := hit xz
    obtain ⟨k,hk,vk⟩ := hit yz
    rw [hi,hj] at e₁
    rw [hi,hk] at e₂
    have ij : i = j := Option.some.inj e₁
    have ik : i = k := Option.some.inj e₂
    subst j k
    rcases mul_neg_iff.mp vi with h|h <;> rcases mul_neg_iff.mp vj with l|l <;>
      rcases mul_neg_iff.mp vk with r|r <;> order

/-- No dimension, separability, or uniform angular gap is required. -/
theorem of_negative_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : SimpleGraph V) (v : V → E)
    (negative : ∀ x y, G.Adj x y → inner ℝ (v x) (v y) < 0) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  obtain ⟨J,b,_⟩ := exists_hilbertBasis ℝ E
  let f (x : V) (i : J) := inner ℝ (b i) (v x)
  apply of_signed_coordinates G f
  · intro x
    have h := (b.orthonormal.inner_products_summable (x := v x)).countable_support
    exact h.mono (fun i hi => by
      change ‖inner ℝ (b i) (v x)‖ ^ 2 ≠ 0
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hi))
  · intro x y xy
    by_contra! nonneg
    have expand := b.tsum_inner_mul_inner (v x) (v y)
    have h : 0 ≤ ∑' i, inner ℝ (v x) (b i) * inner ℝ (b i) (v y) := by
      apply tsum_nonneg
      intro i
      rw [real_inner_comm (b i) (v x)]
      exact nonneg i
    exact (negative x y xy).not_ge (expand ▸ h)

end W868.HilbertCover

#print axioms W868.HilbertCover.of_signed_coordinates
#print axioms W868.HilbertCover.of_negative_inner
