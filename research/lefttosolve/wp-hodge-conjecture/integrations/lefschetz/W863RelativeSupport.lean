import Mathlib.Algebra.Group.Hom.Basic

/-! An exact-sequence criterion for resolving a singular support modulo its
singular locus. This is an abstract research candidate, not a proof of the
registered geometric comparison. -/
namespace W863RelativeSupport

variable {A B S T R E P U : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup S]
  [AddCommGroup T] [AddCommGroup R] [AddCommGroup E]
  [AddCommGroup P] [AddCommGroup U]

/-- For a relative class t above the image of y, its connecting boundary
vanishes exactly when y is the sum of an absolute lift and a class from
the smaller support. The relative comparison must be injective. -/
theorem split_iff
    (f : A →+ B) (i : S →+ B) (q : A →+ T) (r : B →+ R)
    (g : T →+ R) (d : T →+ E)
    (hg : Function.Injective g)
    (hcomm : ∀ x, r (f x) = g (q x))
    (hqi : ∀ x, d (q x) = 0)
    (hri : ∀ s, r (i s) = 0)
    (hexT : ∀ t, d t = 0 → ∃ x, q x = t)
    (hexB : ∀ y, r y = 0 → ∃ s, i s = y)
    (y : B) (t : T) (ht : g t = r y) :
    d t = 0 ↔ ∃ x s, y = f x + i s := by
  constructor
  · intro hd
    obtain ⟨x, hx⟩ := hexT t hd
    have hf : r (f x) = r y := (hcomm x).trans ((congrArg g hx).trans ht)
    have hzero : r (y - f x) = 0 := by
      rw [map_sub, hf, sub_self]
    obtain ⟨s, hs⟩ := hexB (y - f x) hzero
    refine ⟨x, s, ?_⟩
    calc
      y = (y - f x) + f x := (sub_add_cancel _ _).symm
      _ = f x + (y - f x) := add_comm _ _
      _ = f x + i s := congrArg (fun z => f x + z) hs.symm
  · rintro ⟨x, s, hy⟩
    have htq : t = q x := hg (calc
      g t = r y := ht
      _ = r (f x + i s) := congrArg r hy
      _ = r (f x) := by rw [map_add, hri, add_zero]
      _ = g (q x) := hcomm x)
    rw [htq]
    exact hqi x

/-- Joint injectivity of the two maps out of the exceptional boundary group
suffices to lift every absolute class modulo the smaller support. Neither
map individually needs to be injective. -/
theorem split_of_joint_kernel_zero
    (f : A →+ B) (i : S →+ B) (q : A →+ T) (r : B →+ R)
    (g : T →+ R) (d : T →+ E) (a : E →+ P) (e : E →+ U) (b : R →+ U)
    (hg : Function.Bijective g)
    (hcomm : ∀ x, r (f x) = g (q x))
    (hqi : ∀ x, d (q x) = 0)
    (hri : ∀ s, r (i s) = 0)
    (hexT : ∀ t, d t = 0 → ∃ x, q x = t)
    (hexB : ∀ y, r y = 0 → ∃ s, i s = y)
    (ha : ∀ t, a (d t) = 0)
    (hb : ∀ y, b (r y) = 0)
    (hnatural : ∀ t, e (d t) = b (g t))
    (hjoint : ∀ z, a z = 0 → e z = 0 → z = 0)
    (y : B) : ∃ x s, y = f x + i s := by
  obtain ⟨t, ht⟩ := hg.2 (r y)
  have he : e (d t) = 0 := (hnatural t).trans ((congrArg b ht).trans (hb y))
  exact (split_iff f i q r g d hg.1 hcomm hqi hri hexT hexB y t ht).mp
    (hjoint (d t) (ha t) he)

end W863RelativeSupport
