import W96SidonUnion
import W96FieldDifferences

/-! Assemble the four checked types of sums without a table of mixed sums. -/

namespace W96SparseUnionChecks

open W96AffineFieldGraph

def missesLift (p inv shift : ℕ) (lift : ℕ → ℕ) (x : ℕ) : Bool :=
  decide (lift (code inv shift x : ZMod p).val ≠ x + 1)

theorem missesLift_sound {p inv shift : ℕ} (lift : ℕ → ℕ) (R : Set ℕ)
    (lookup : ∀ x ∈ R, lift (code inv shift x : ZMod p).val = x + 1)
    {x : ℕ} (h : missesLift p inv shift lift x = true) : x ∉ R := by
  intro hx
  exact (of_decide_eq_true h) (lookup x hx)

/-- Only the within-E check stores a sorted list of sums. For the mixed/mixed
type we use gaps between exceptional marks; for the three-exceptional type the
putative regular mark is determined as an integer. -/
theorem sidon_of_type_checks (S E R : Set ℕ) (cover : S ⊆ E ∪ R)
    (exSidon : IsSidon E) (regSidon : IsSidon R)
    (sumReject gapReject absent : ℕ → Bool)
    (sumSound : ∀ t, sumReject t = true → ∀ x ∈ R, ∀ y ∈ R, t ≠ x + y)
    (gapSound : ∀ δ, 0 < δ → gapReject δ = true → ∀ y ∈ R, y + δ ∉ R)
    (absentSound : ∀ x, absent x = true → x ∉ R)
    (checkER : ∀ e ∈ E, ∀ r ∈ R, sumReject (e + r) = true)
    (checkEE : ∀ a ∈ E, ∀ b ∈ E, sumReject (a + b) = true)
    (checkGap : ∀ a ∈ E, ∀ b ∈ E, a < b → gapReject (b - a) = true)
    (checkThree : ∀ a ∈ E, ∀ b ∈ E, ∀ e ∈ E, e ≤ a + b → absent (a + b - e) = true) :
    IsSidon S := by
  have mixedOld (e : ℕ) (he : e ∈ E) (x : ℕ) (hx : x ∈ R)
      (a : ℕ) (ha : a ∈ E) (b : ℕ) (hb : b ∈ E) : e + x ≠ a + b := by
    intro eqn
    have off := absentSound _ (checkThree a ha b hb e he (by omega))
    have iden : a + b - e = x := by omega
    exact off (iden.symm ▸ hx)
  have united : IsSidon (E ∪ R) := by
    apply (W96SidonUnion.sidon_union_iff exSidon regSidon
      (fun e he hr => mixedOld e he e hr e he e he rfl) mixedOld
      (fun e he x hx => sumSound (e+x) (checkER e he x hx))).2
    constructor
    · intro a ha b hb x hx y hy ab xy gaps
      have miss := gapSound (b-a) (by omega) (checkGap a ha b hb ab) x hx
      have iden : x + (b-a) = y := by omega
      exact miss (iden.symm ▸ hy)
    · intro a ha b hb
      exact sumSound (a+b) (checkEE a ha b hb)
  intro a ha b hb c hc d hd eqn
  exact united a (cover ha) b (cover hb) c (cover hc) d (cover hd) eqn

end W96SparseUnionChecks
