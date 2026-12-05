import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Erdos132.RingPhase

/-- All ordered pairs from two subgroups with the given angular quotient. -/
def Fiber {G : Type*} [CommGroup G] (H K : Subgroup G) (u : G) :=
  {p : H × K // (p.1 : G) = u*(p.2 : G)}

variable {G : Type*} [CommGroup G] {H K : Subgroup G} {u : G}

private theorem ratio (p q : Fiber H K u) :
    (p.val.1 : G) / q.val.1 = (p.val.2 : G) / q.val.2 := by
  rw [p.property,q.property]
  exact mul_div_mul_left_eq_div (p.val.2 : G) (q.val.2 : G) u

/-- Translation by one pair identifies every nonempty fiber with the intersection. -/
def fiberEquiv (base : Fiber H K u) : Fiber H K u ≃ ↥(H ⊓ K) where
  toFun p := ⟨(p.val.1 : G)/base.val.1, H.div_mem p.val.1.property base.val.1.property,
    by rw [ratio p base]; exact K.div_mem p.val.2.property base.val.2.property⟩
  invFun t :=
    ⟨(⟨(t:G)*base.val.1,H.mul_mem t.property.1 base.val.1.property⟩,
      ⟨(t:G)*base.val.2,K.mul_mem t.property.2 base.val.2.property⟩),
      by change (t:G)*(base.val.1:G)=u*((t:G)*(base.val.2:G))
         rw [base.property]; ac_rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (p.val.1:G)/(base.val.1:G)*(base.val.1:G)=(p.val.1:G)
      simp
    · apply Subtype.ext
      change (p.val.1:G)/(base.val.1:G)*(base.val.2:G)=(p.val.2:G)
      rw [ratio p base]
      simp
  right_inv t := by
    apply Subtype.ext
    change (t:G)*(base.val.1:G)/(base.val.1:G)=(t:G)
    simp

/-- Each angular difference attained by two full regular polygons is realized
by exactly gcd(n,m) ordered cross-ring pairs. -/
theorem exact_fiber {n m : ℕ} [NeZero n] (u : ℂˣ)
    (inhabited : Nonempty (Fiber (rootsOfUnity n ℂ) (rootsOfUnity m ℂ) u)) :
    Nat.card (Fiber (rootsOfUnity n ℂ) (rootsOfUnity m ℂ) u)=n.gcd m := by
  obtain ⟨base⟩ := inhabited
  have : NeZero (n.gcd m) := ⟨(Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne n))).ne'⟩
  rw [Nat.card_congr (fiberEquiv base),rootsOfUnity_inf_rootsOfUnity,Complex.card_rootsOfUnity]

theorem phase_bound {n m : ℕ} [NeZero n] (u : ℂˣ) :
    Nat.card (Fiber (rootsOfUnity n ℂ) (rootsOfUnity m ℂ) u) ≤ n.gcd m := by
  classical
  by_cases h : Nonempty (Fiber (rootsOfUnity n ℂ) (rootsOfUnity m ℂ) u)
  · exact (exact_fiber u h).le
  · have : IsEmpty (Fiber (rootsOfUnity n ℂ) (rootsOfUnity m ℂ) u) := ⟨fun p => h ⟨p⟩⟩
    simp

/-- Squared distance from (1,0) to the radius-r point in direction z. -/
def chordSq (r : ℝ) (z : ℂ) := (1-r*z.re)^2+(r*z.im)^2

theorem chord_formula (r : ℝ) (z : ℂ) (unit : z.re^2+z.im^2=1) :
    chordSq r z=1+r^2-2*r*z.re := by
  unfold chordSq
  linear_combination r^2*unit

theorem equal_chords {r : ℝ} (hr : r≠0) {z w : ℂ}
    (uz : z.re^2+z.im^2=1) (uw : w.re^2+w.im^2=1)
    (same : chordSq r z=chordSq r w) : z=w ∨ (z.re=w.re ∧ z.im = -w.im) := by
  rw [chord_formula r z uz,chord_formula r w uw] at same
  have prod : r*(z.re-w.re)=0 := by nlinarith only [same]
  have realpart : z.re=w.re := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hr)
  rw [realpart] at uz
  have sq : (z.im-w.im)*(z.im+w.im)=0 := by nlinarith only [uz,uw]
  rcases mul_eq_zero.mp sq with a|b
  · exact Or.inl (Complex.ext realpart (sub_eq_zero.mp a))
  · exact Or.inr ⟨realpart,by linarith⟩

end Erdos132.RingPhase
#print axioms Erdos132.RingPhase.fiberEquiv
#print axioms Erdos132.RingPhase.exact_fiber
#print axioms Erdos132.RingPhase.phase_bound
#print axioms Erdos132.RingPhase.chord_formula
#print axioms Erdos132.RingPhase.equal_chords
