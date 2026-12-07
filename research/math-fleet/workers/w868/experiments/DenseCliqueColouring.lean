import Mathlib
import W868Draft.TokenGraph
import FormalConjectures.ErdosProblems.«595»

set_option autoImplicit false
set_option warningAsError true

namespace W868.DenseCliqueColouring
universe u v
variable {X : Type u} {Q : Type v}

/-- An empty, singleton or two-vertex maximal clique in the sampled neighbourhood. -/
def Describes (G : SimpleGraph X) (sample : Q → X) (x : X) :
    Option (Q × Option Q) → Prop
  | none => ∀ y, ¬ G.Adj x y
  | some (a, none) => G.Adj x (sample a) ∧
      ∀ y, G.Adj x y → ¬ G.Adj (sample a) y
  | some (a, some b) =>
      G.Adj x (sample a) ∧ G.Adj x (sample b) ∧ G.Adj (sample a) (sample b)

theorem exists_description (G : SimpleGraph X) (s : Q → X)
    (hit : ∀ x y, G.Adj x y → ∃ a, G.Adj x (s a))
    (hit₂ : ∀ x a y, G.Adj x y → G.Adj (s a) y →
      ∃ b, G.Adj x (s b) ∧ G.Adj (s a) (s b)) (x : X) :
    ∃ m, Describes G s x m := by
  classical
  by_cases hx : ∃ y, G.Adj x y
  · obtain ⟨y,xy⟩ := hx
    obtain ⟨a,xa⟩ := hit x y xy
    by_cases h : ∃ z, G.Adj x z ∧ G.Adj (s a) z
    · obtain ⟨z,xz,az⟩ := h
      obtain ⟨b,xb,ab⟩ := hit₂ x a z xz az
      exact ⟨some (a,some b), xa, xb, ab⟩
    · exact ⟨some (a,none), xa, fun z xz az => h ⟨z,xz,az⟩⟩
  · exact ⟨none,fun y xy => hx ⟨y,xy⟩⟩

theorem independent_fibres (G : SimpleGraph X) (s : Q → X) (free : G.CliqueFree 4)
    {x y : X} {m : Option (Q × Option Q)} (hx : Describes G s x m)
    (hy : Describes G s y m) : ¬ G.Adj x y := by
  intro xy
  rcases m with _ | ⟨a, _ | b⟩
  · exact hx y xy
  · exact hx.2 y xy hy.1.symm
  · exact (W868.Token.hasFour_iff G).1
      ⟨x,y,s a,s b,xy,hx.1,hx.2.1,hy.1,hy.2.1,hx.2.2⟩ free

/-- Separate openness of neighbourhoods suffices. No separation axiom is required. -/
theorem dense_colouring [TopologicalSpace X] (G : SimpleGraph X) (Q₀ : Set X)
    (dense : Dense Q₀) (op : ∀ x, IsOpen {y | G.Adj x y}) (free : G.CliqueFree 4) :
    ∃ col : X → Option (Q₀ × Option Q₀), ∀ {x y}, G.Adj x y → col x ≠ col y := by
  let s : Q₀ → X := Subtype.val
  have hit (x y : X) (xy : G.Adj x y) : ∃ a : Q₀, G.Adj x (s a) := by
    obtain ⟨a,mem,adj⟩ := dense.exists_mem_open (op x) ⟨y,xy⟩
    exact ⟨⟨a,mem⟩,adj⟩
  have hit₂ (x : X) (a : Q₀) (y : X) (xy : G.Adj x y) (ay : G.Adj (s a) y) :
      ∃ b : Q₀, G.Adj x (s b) ∧ G.Adj (s a) (s b) := by
    obtain ⟨b,mem,adj⟩ := dense.exists_mem_open ((op x).inter (op (s a))) ⟨y,xy,ay⟩
    exact ⟨⟨b,mem⟩,adj⟩
  choose f hf using exists_description G s hit hit₂
  refine ⟨f,fun {x y} xy eq => ?_⟩
  exact independent_fibres G s free (hf x) (eq.symm ▸ hf y) xy

theorem bit_cover (G : SimpleGraph X) (f : X → ℕ → Bool)
    (proper : ∀ {x y}, G.Adj x y → f x ≠ f y) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let H (n : ℕ) : SimpleGraph X := {
    Adj := fun x y => G.Adj x y ∧ f x n ≠ f y n
    symm := ⟨fun {_ _} h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  refine ⟨H,?_,?_⟩
  · intro n
    by_contra h
    obtain ⟨a,b,c,ab,ac,bc⟩ := (W868.Token.hasThree_iff (H n)).2 h
    have hab : f a n ≠ f b n := ab.2
    have hac : f a n ≠ f c n := ac.2
    have hbc : f b n ≠ f c n := bc.2
    have incompatible : ∀ p q r : Bool, p ≠ q → p ≠ r → q ≠ r → False := by decide
    exact incompatible _ _ _ hab hac hbc
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro xy
      have h : ∃ n, f x n ≠ f y n := by
        by_contra! hn
        exact proper xy (funext hn)
      obtain ⟨n,ne⟩ := h
      exact ⟨n,xy,ne⟩
    · rintro ⟨n,h⟩
      exact h.1

theorem dense_cover [TopologicalSpace X] (G : SimpleGraph X) (Q₀ : Set X)
    (dense : Dense Q₀) (op : ∀ x, IsOpen {y | G.Adj x y}) (free : G.CliqueFree 4)
    (enc : Option (Q₀ × Option Q₀) ↪ (ℕ → Bool)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  obtain ⟨f,h⟩ := dense_colouring G Q₀ dense op free
  apply bit_cover G (fun x => enc (f x))
  exact fun {x y} xy eq => h xy (enc.injective eq)

end W868.DenseCliqueColouring
#print axioms W868.DenseCliqueColouring.exists_description
#print axioms W868.DenseCliqueColouring.independent_fibres
#print axioms W868.DenseCliqueColouring.dense_colouring
#print axioms W868.DenseCliqueColouring.bit_cover
#print axioms W868.DenseCliqueColouring.dense_cover
