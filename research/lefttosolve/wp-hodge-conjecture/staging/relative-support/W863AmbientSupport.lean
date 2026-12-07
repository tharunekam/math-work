import Mathlib.Algebra.Group.Hom.Basic

/-! Research candidates for the relative homology obstruction in R2.H1.
The ambient-image criterion is weaker than splitting every class on the
singular support. All exactness and comparison hypotheses are explicit.
Native checking is pending. -/

namespace W863AmbientSupport

variable {A B S T R E P U X : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup S]
  [AddCommGroup T] [AddCommGroup R] [AddCommGroup E]
  [AddCommGroup P] [AddCommGroup U] [AddCommGroup X]

/-- With both outgoing exactness conditions, every joint-kernel element
is realized as the connecting boundary of a relative lift of an absolute
class. This is the converse to containment in the joint kernel. -/
theorem joint_kernel_iff_realized
    (r : B →+ R) (g : T →+ R) (d : T →+ E)
    (a : E →+ P) (e : E →+ U) (b : R →+ U)
    (ha : ∀ t, a (d t) = 0)
    (hb : ∀ y, b (r y) = 0)
    (hnatural : ∀ t, e (d t) = b (g t))
    (hexA : ∀ z, a z = 0 → ∃ t, d t = z)
    (hexR : ∀ v, b v = 0 → ∃ y, r y = v)
    (z : E) :
    (a z = 0 ∧ e z = 0) ↔ ∃ y t, g t = r y ∧ d t = z := by
  constructor
  · rintro ⟨haz, hez⟩
    obtain ⟨t, ht⟩ := hexA z haz
    have hbg : b (g t) = 0 := by
      rw [← hnatural t, ht, hez]
    obtain ⟨y, hy⟩ := hexR (g t) hbg
    exact ⟨y, t, hy.symm, ht⟩
  · rintro ⟨y, t, hgt, hdt⟩
    constructor
    · rw [← hdt]
      exact ha t
    · rw [← hdt, hnatural t, hgt]
      exact hb y

/-- Splitting after mapping to the ambient space is equivalent to the
obstruction of every class being removable by an ambient-null class. -/
theorem ambient_split_iff
    (f : A →+ B) (i : S →+ B) (j : B →+ X) (o : B →+ E)
    (hker : ∀ y, o y = 0 ↔ ∃ x s, y = f x + i s) :
    (∀ y, ∃ x s, j y = j (f x) + j (i s)) ↔
      (∀ y, ∃ z, j z = 0 ∧ o z = o y) := by
  constructor
  · intro h y
    obtain ⟨x, s, hs⟩ := h y
    have hk : o (f x + i s) = 0 := (hker _).2 ⟨x, s, rfl⟩
    refine ⟨y - (f x + i s), ?_, ?_⟩
    · rw [map_sub, map_add, ← hs, sub_self]
    · rw [map_sub, hk, sub_zero]
  · intro h y
    obtain ⟨z, hz, hzo⟩ := h y
    have hk : o (y - z) = 0 := by rw [map_sub, hzo, sub_self]
    obtain ⟨x, s, hxs⟩ := (hker _).1 hk
    refine ⟨x, s, ?_⟩
    calc
      j y = j (y - z) := by rw [map_sub, hz, sub_zero]
      _ = j (f x + i s) := congrArg j hxs
      _ = j (f x) + j (i s) := map_add j _ _

/-- If the obstruction has precisely the joint kernel as its image,
ambient splitting is equivalent to realizing that entire joint kernel
using ambient-null classes. No assertion of joint-kernel vanishing is needed. -/
theorem ambient_split_iff_joint_kernel
    (f : A →+ B) (i : S →+ B) (j : B →+ X) (o : B →+ E)
    (a : E →+ P) (e : E →+ U)
    (hker : ∀ y, o y = 0 ↔ ∃ x s, y = f x + i s)
    (himage : ∀ w, (a w = 0 ∧ e w = 0) ↔ ∃ y, o y = w) :
    (∀ y, ∃ x s, j y = j (f x) + j (i s)) ↔
      (∀ w, a w = 0 → e w = 0 → ∃ z, j z = 0 ∧ o z = w) := by
  rw [ambient_split_iff f i j o hker]
  constructor
  · intro h w haw hew
    obtain ⟨y, hy⟩ := (himage w).1 ⟨haw, hew⟩
    obtain ⟨z, hz, hoz⟩ := h y
    exact ⟨z, hz, hoz.trans hy⟩
  · intro h y
    obtain ⟨ha, he⟩ := (himage (o y)).2 ⟨y, rfl⟩
    exact h (o y) ha he

end W863AmbientSupport
