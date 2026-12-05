import FleetHelpers.Row8984
import FleetHelpers.ConeSplit
namespace FleetHelpers.Row8984
open scoped BigOperators

def castRays (r : I → I → ℤ) (a i : I) : ℝ := (r a i : ℝ)
def added (r : I → I → ℤ) (p q a i : I) : ℤ :=
  if a=p then r p i + r q i else r a i

def Good (r : I → I → ℤ) : Prop :=
  ∀ (x : I → ℝ), ConeCertificates.generated (castRays r) x →
    (∑ i, x i = 1) →
    (∀ t, StationaryForms.slice tensor x t = CubicForms.score tensor x) →
    CubicForms.score tensor x ≤ 5/9

theorem good_cubic (r : I → I → ℤ)
    (cert : ∀ a b c, 0 ≤ contract (r a) (r b) (r c)) : Good r := by
  intro x hx hm _
  exact cubic_leaf r cert x hx hm

theorem good_signed (r : I → I → ℤ) (l : I → ℤ)
    (pos : 0 < ∑ t, l t)
    (checked : ∀ a b, 0 ≤ ∑ i, ∑ j,
      StationaryForms.mixture l tensor i j * r a i * r b j) : Good r := by
  intro x hx hm same
  exact StationaryForms.upper tensor l r x _ hx hm same pos checked

private theorem cast_added (r u : I → I → ℤ) (p q : I)
    (eqv : ∀ a i, u a i = added r p q a i) :
    castRays u = ConeSplit.replace (castRays r) p q := by
  funext a i
  by_cases ha : a=p
  · simp [castRays,eqv,added,ConeSplit.replace,ha]
  · simp [castRays,eqv,added,ConeSplit.replace,ha]

theorem good_split (r u v : I → I → ℤ) (p q : I) (different : p ≠ q)
    (left : ∀ a i, u a i = added r p q a i)
    (right : ∀ a i, v a i = added r q p a i)
    (hu : Good u) (hv : Good v) : Good r := by
  intro x hx hm hs
  rcases ConeSplit.covers (castRays r) p q different x hx with l|h
  · rw [← cast_added r u p q left] at l
    exact hu x l hm hs
  · rw [← cast_added r v q p right] at h
    exact hv x h hm hs
end FleetHelpers.Row8984
