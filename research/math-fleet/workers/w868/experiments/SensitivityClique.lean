import W868Draft.RowSensitivity
import W868Draft.CountablePairPartition

/-! # Consequences of homogeneous colourings for row sensitivity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.OnlineHistories
variable {I : Type*} [LinearOrder I]

/-- On every index subset larger than the continuum, any rule winning on
two-centre plays has an uncountable clique of sensitive rows. All baseline
edges have a single colour there. For every pair b<k in the trace, changing
the earlier row b either changes the response at b or changes the responses
at *all* trace indices a<b. The order need not be well-founded. -/
theorem hereditary_uncountable_sensitivity (r : Stage I → I → ℕ) (win : winsTwo r)
    (A : Set I) (large : ¬ Nonempty (A ↪ (ℕ → Bool))) :
    ∃ n : ℕ, ∃ U : Set A, ¬ U.Countable ∧
      U.Pairwise (fun b k => (dependency r).Adj b.val k.val) ∧
      (∀ b ∈ U, ∀ k ∈ U, b < k → r (oneRow k.val) b.val = n) ∧
      ∀ b ∈ U, ∀ k ∈ U, b < k →
        r (extraRow b.val k.val) b.val ≠ r (oneRow k.val) b.val ∨
        ∀ a ∈ U, a < b → r (extraRow b.val k.val) a.val ≠ r (oneRow k.val) a.val := by
  classical
  let col (a b : A) := if a < b then r (oneRow b.val) a.val else r (oneRow a.val) b.val
  have sym (a b : A) : col a b = col b a := by
    rcases lt_trichotomy a b with h | h | h
    · simp [col,h,h.not_gt]
    · subst b
      rfl
    · simp [col,h,h.not_gt]
  obtain ⟨n,T,big,mono⟩ := W868.CountablePairPartition.uncountable_monochromatic large col sym
  have base {a b : A} (ha : a ∈ T) (hb : b ∈ T) (ab : a < b) : r (oneRow b.val) a.val = n := by
    simpa [col,ab] using mono ha hb ab.ne
  let U : Set A := {b | b ∈ T ∧ ∃ a ∈ T, a < b}
  have tiny : (T \ U).Subsingleton := by
    intro x hx y hy
    by_contra ne
    rcases lt_or_gt_of_ne ne with xy | yx
    · exact hy.2 ⟨hy.1,x,hx.1,xy⟩
    · exact hx.2 ⟨hx.1,y,hy.1,yx⟩
  have unct : ¬ U.Countable := by
    intro small
    apply big
    apply (small.union tiny.countable).mono
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl hu
    · exact Or.inr ⟨hx,hu⟩
  have changes {a b k : A} (ha : a ∈ T) (hb : b ∈ T) (hk : k ∈ T) (ab : a < b) (bk : b < k) :=
    sensitive_pair r win (show a.val < b.val from ab) (show b.val < k.val from bk)
      (base ha hb ab) (base ha hk (ab.trans bk)) (base hb hk bk)
  have arc {b k : A} (hb : b ∈ U) (hk : k ∈ U) (bk : b < k) : affected r b.val k.val := by
    obtain ⟨a,ha,ab⟩ := hb.2
    rcases changes ha hb.1 hk.1 ab bk with h | h
    · exact ⟨a.val,ab.le,h⟩
    · exact ⟨b.val,le_rfl,h⟩
  refine ⟨n,U,unct,?_,?_,?_⟩
  · intro b hb k hk ne
    rcases lt_or_gt_of_ne ne with bk | kb
    · exact Or.inl ⟨bk,arc hb hk bk⟩
    · exact Or.inr ⟨kb,arc hk hb kb⟩
  · intro b hb k hk bk
    exact base hb.1 hk.1 bk
  · intro b hb k hk bk
    by_cases changed : r (extraRow b.val k.val) b.val ≠ r (oneRow k.val) b.val
    · exact Or.inl changed
    · refine Or.inr ?_
      intro a ha ab
      exact (changes ha.1 hb.1 hk.1 ab bk).resolve_right changed

#print axioms W868.OnlineHistories.hereditary_uncountable_sensitivity
end W868.OnlineHistories
