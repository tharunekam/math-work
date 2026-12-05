import BoseQuarticInterval
import Mathlib.FieldTheory.Finite.Basic

namespace W91.BoseQuarticField

open W91.EmptyArcExtension W91.BoseQuarticBridge W91.BoseQuarticInterval

noncomputable section

/-- Frobenius on a field whose cardinality is the square of its finite
base field. The inverse here follows directly from its order dividing two. -/
def conjugation (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hsize : Fintype.card E=(Fintype.card F)^2) : E ≃+* E :=
  let f := FiniteField.frobeniusAlgHom F E
  let h : Function.Involutive f := by
    intro z
    change (z^(Fintype.card F))^(Fintype.card F)=z
    rw [← pow_mul, ← pow_two, ← hsize]
    exact FiniteField.pow_card z
  RingEquiv.ofBijective f.toRingHom h.bijective

theorem conjugation_apply (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hsize : Fintype.card E=(Fintype.card F)^2) (z : E) :
    conjugation F E hsize z=z^(Fintype.card F) := rfl

theorem conjugation_base (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hsize : Fintype.card E=(Fintype.card F)^2) (a : F) :
    conjugation F E hsize (algebraMap F E a)=algebraMap F E a :=
  (FiniteField.frobeniusAlgHom F E).commutes a

/-- The standard Frobenius, its fixed base field and the conjugate of
the primitive generator are supplied by the quadratic-field cardinality. -/
theorem quartic_interval_of_quadratic_field {M : ℕ} [NeZero M]
    (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (hsize : Fintype.card E=(Fintype.card F)^2) (e : ZMod M ≃+ Additive Eˣ)
    (q : ℕ) (hq : 5≤q) (hcard : Fintype.card F=q) (hM : M=q^2-1)
    (x : E) (hx : x=phase e 1)
    (hF : (x*x^q)*(x+x^q)^2-(x*x^q)^2-x*x^q-(x+x^q)=0)
    (start : ∃ t, avoids (ruler e (conjugation F E hsize)) (2*q-1) t) :
    q ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((q-1)^2-4)) := by
  let σ := conjugation F E hsize
  have hs (z : E) : σ z=z^q := by
    rw [← hcard]
    exact conjugation_apply F E hsize z
  have hsq : q*q=Fintype.card E := by rw [hsize,hcard,pow_two]
  have hy : σ (x^q)=x := by rw [hs, ← pow_mul, hsq]; exact FiniteField.pow_card x
  exact quartic_interval_bound F e σ (conjugation_base F E hsize) q hq hcard hM
    x (x^q) hx rfl (hs x) hy hF start

end

end W91.BoseQuarticField
