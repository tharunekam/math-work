import Mathlib

namespace W163.ScalarRankSelection

/-- A new column block is independent of the old block if its nonzero
values avoid the old image. This is the rank-good extension criterion. -/
theorem extension_injective {A B G : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]
    (f : A →+ G) (g : B →+ G)
    (hf : Function.Injective f)
    (hsep : ∀ b : B, b ≠ 0 → ∀ a : A, g b ≠ f a) :
    Function.Injective (fun p : A × B => f p.1 + g p.2) := by
  intro x y h
  change f x.1 + g x.2 = f y.1 + g y.2 at h
  have hd : g (x.2 - y.2) = f (y.1 - x.1) := by
    rw [map_sub, map_sub]
    calc
      g x.2 - g y.2 =
          (f x.1 + g x.2) - (f x.1 + g y.2) := by abel
      _ = (f y.1 + g y.2) - (f x.1 + g y.2) := by rw [h]
      _ = f y.1 - f x.1 := by abel
  have h₂ : x.2 = y.2 := by
    by_contra hn
    exact hsep (x.2 - y.2) (sub_ne_zero.mpr hn) (y.1 - x.1) hd
  have h₁ : x.1 = y.1 := by
    apply hf
    exact add_right_cancel (show f x.1 + g y.2 = f y.1 + g y.2 by
      simpa only [h₂] using h)
  exact Prod.ext h₁ h₂

/-- The avoidance criterion is also necessary. -/
theorem extension_separation {A B G : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]
    (f : A →+ G) (g : B →+ G)
    (hi : Function.Injective (fun p : A × B => f p.1 + g p.2)) :
    ∀ b : B, b ≠ 0 → ∀ a : A, g b ≠ f a := by
  intro b hb a hab
  have he : ((0 : A), b) = (a, (0 : B)) := hi (by simp [hab])
  exact hb (congrArg Prod.snd he)

/-- Translated scalar preimages can be counted by a target value and a
kernel value. The section need only be a right inverse on the image. -/
theorem fiber_code_injective {A G : Type*}
    [AddCommGroup A] [AddCommGroup G]
    (f : A →+ G) (s : G → A) :
    Function.Injective (fun x : A => (f x, x - s (f x))) := by
  intro x y h
  have h₁ : f x = f y := congrArg Prod.fst h
  have h₂ : x - s (f x) = y - s (f y) := congrArg Prod.snd h
  rw [h₁] at h₂
  calc
    x = (x - s (f y)) + s (f y) := by abel
    _ = (y - s (f y)) + s (f y) := by rw [h₂]
    _ = y := by abel

theorem preimage_card_bound {A G : Type*}
    [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]
    [DecidableEq G]
    (f : A →+ G) (W : Finset G) (s : G → A)
    (hs : ∀ x : A, f (s (f x)) = f x) :
    Fintype.card {x : A // f x ∈ W} ≤
      Fintype.card {z : G // z ∈ W} * Fintype.card {x : A // f x = 0} := by
  let code : {x : A // f x ∈ W} →
      ({z : G // z ∈ W} × {u : A // f u = 0}) :=
    fun x => (⟨f x.val, x.property⟩,
      ⟨x.val - s (f x.val), by rw [map_sub, hs, sub_self]⟩)
  have hi : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply fiber_code_injective f s
    exact Prod.ext
      (congrArg (fun q => q.1.val) h)
      (congrArg (fun q => q.2.val) h)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective code hi

/-- Moving a kernel element between representatives does not change the
profile when the scalar map vanishes on that element. -/
theorem representative_invariance {A G : Type*}
    [AddCommGroup A] [AddCommGroup G]
    (f : A →+ G) (a k : A) (hk : f k = 0) :
    f (a + k) = f a := by simp [hk]

#print axioms extension_injective
#print axioms extension_separation
#print axioms fiber_code_injective
#print axioms preimage_card_bound
#print axioms representative_invariance

end W163.ScalarRankSelection
