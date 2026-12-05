import Init
namespace GaussianBoxTransport

structure Coordinates where
  re : Int
  im : Int

private theorem coordinates_ext {x y : Coordinates} (h₁ : x.re = y.re) (h₂ : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

theorem transport (n : Nat) (B : Int → Prop) (norm : Coordinates → Int)
    (bound : ∀ a b : Int, a ^ 2 + b ^ 2 = (n : Int) → B a)
    (coords : ∀ z : {z : Coordinates // norm z = (n : Int)}, z.1.re ^ 2 + z.1.im ^ 2 = (n : Int)) :
    ∃ f : {z : Coordinates // norm z = (n : Int)} → Subtype B × Subtype B,
      ∀ z w, f z = f w → z = w := by
  let F := {z : Coordinates // norm z = (n : Int)}
  let embed (z : F) : (Subtype B × Subtype B) :=
    (⟨z.1.re, bound z.1.re z.1.im (coords z)⟩,
     ⟨z.1.im, bound z.1.im z.1.re ((Int.add_comm (z.1.im ^ 2) (z.1.re ^ 2)).trans (coords z))⟩)
  refine ⟨embed, ?_⟩
  intro z w h
  apply Subtype.ext
  apply coordinates_ext
  · exact congrArg (fun p : Subtype B × Subtype B => (p.1 : Int)) h
  · exact congrArg (fun p : Subtype B × Subtype B => (p.2 : Int)) h
#print axioms transport
end GaussianBoxTransport
