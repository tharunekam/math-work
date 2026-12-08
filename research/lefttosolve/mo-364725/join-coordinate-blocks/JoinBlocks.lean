import Mathlib

namespace MO364725.Resume.JoinBlocks

variable {G H U V P Q : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup U]
variable [AddCommGroup V] [AddCommGroup P] [AddCommGroup Q]

/-- Two adjacent physical block selectors prove exactness directly. The lower
selected block is detected injectively; the upper block fills its complement. -/
theorem selected_exact (A : G × H →+ U × V) (D : P × Q →+ G × H)
    (hAD : ∀ x, A (D x) = 0)
    (hA : Function.Injective (fun g : G => (A (g, 0)).2))
    (hD : Function.Surjective (fun p : P => (D (p, 0)).2)) :
    ∀ x : G × H, A x = 0 ↔ ∃ p : P, D (p, 0) = x := by
  intro x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := hD x.2
    have hd : (x - D (p, 0)).2 = 0 := by
      change x.2 - (D (p, 0)).2 = 0
      rw [hp, sub_self]
    have he : x - D (p, 0) = ((x - D (p, 0)).1, 0) := Prod.ext rfl hd
    have hz : A (x - D (p, 0)) = 0 := by
      rw [map_sub, hx, hAD, sub_zero]
    have hg : (x - D (p, 0)).1 = 0 := by
      apply hA
      change (A ((x - D (p, 0)).1, 0)).2 = (A (0, 0)).2
      rw [← he, hz]
      simp
    have hdiff : x - D (p, 0) = 0 := Prod.ext hg hd
    exact ⟨p, (sub_eq_zero.mp hdiff).symm⟩
  · rintro ⟨p, rfl⟩
    exact hAD (p, 0)

/-- Injectivity of a projected physical column map implies injectivity
of the entire selected physical column map. -/
theorem selected_injective (D : P × Q →+ G × H)
    (hD : Function.Injective (fun p : P => (D (p, 0)).2)) :
    Function.Injective (fun p : P => D (p, 0)) := by
  intro p q h
  exact hD (congrArg Prod.snd h)

/-- A block diagonal function is bijective when each physical block is
bijective. The index type can include the empty face. -/
theorem pointwise_bijective {ι : Type*} {X Y : ι → Type*}
    (f : ∀ i, X i → Y i) (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (fun x : ∀ i, X i => fun i => f i (x i)) := by
  constructor
  · intro x y h
    funext i
    exact (hf i).1 (congrFun h i)
  · intro y
    classical
    let x : ∀ i, X i := fun i => Classical.choose ((hf i).2 (y i))
    refine ⟨x, ?_⟩
    funext i
    exact Classical.choose_spec ((hf i).2 (y i))

end MO364725.Resume.JoinBlocks
