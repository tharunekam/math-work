import FiveObstruction

namespace Erdos132.FiveColors

open Finset Erdos132.PlanarGram
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def two_regular (f : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 5, (((univ : Finset (Fin 5)).erase i).filter
    (fun j => f (edgeIndex i j) = true)).card = 2

def cycleWitness (f : Fin 10 → Bool) : Prop :=
  two_regular f ∨ witness f ∨ (occurs f .quad ∧ ∃ i : Fin 5, quadShape f i = .other)

instance (f : Fin 10 → Bool) : Decidable (two_regular f) :=
  inferInstanceAs (Decidable (∀ i : Fin 5, (((univ : Finset (Fin 5)).erase i).filter
    (fun j => f (edgeIndex i j) = true)).card = 2))
instance (f : Fin 10 → Bool) : Decidable (cycleWitness f) :=
  inferInstanceAs (Decidable (two_regular f ∨ witness f ∨
    (occurs f .quad ∧ ∃ i : Fin 5, quadShape f i = .other)))

private theorem block0 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, false, false, f, g, h, i, j] := by decide
private theorem block1 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, false, true, f, g, h, i, j] := by decide
private theorem block2 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, true, false, f, g, h, i, j] := by decide
private theorem block3 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, false, true, true, f, g, h, i, j] := by decide
private theorem block4 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, false, false, f, g, h, i, j] := by decide
private theorem block5 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, false, true, f, g, h, i, j] := by decide
private theorem block6 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, true, false, f, g, h, i, j] := by decide
private theorem block7 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, false, true, true, true, f, g, h, i, j] := by decide
private theorem block8 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, false, false, f, g, h, i, j] := by decide
private theorem block9 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, false, true, f, g, h, i, j] := by decide
private theorem block10 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, true, false, f, g, h, i, j] := by decide
private theorem block11 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, false, true, true, f, g, h, i, j] := by decide
private theorem block12 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, false, false, f, g, h, i, j] := by decide
private theorem block13 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, false, true, f, g, h, i, j] := by decide
private theorem block14 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, true, false, f, g, h, i, j] := by decide
private theorem block15 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![false, true, true, true, true, f, g, h, i, j] := by decide
private theorem block16 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, false, false, f, g, h, i, j] := by decide
private theorem block17 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, false, true, f, g, h, i, j] := by decide
private theorem block18 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, true, false, f, g, h, i, j] := by decide
private theorem block19 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, false, true, true, f, g, h, i, j] := by decide
private theorem block20 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, false, false, f, g, h, i, j] := by decide
private theorem block21 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, false, true, f, g, h, i, j] := by decide
private theorem block22 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, true, false, f, g, h, i, j] := by decide
private theorem block23 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, false, true, true, true, f, g, h, i, j] := by decide
private theorem block24 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, false, false, f, g, h, i, j] := by decide
private theorem block25 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, false, true, f, g, h, i, j] := by decide
private theorem block26 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, true, false, f, g, h, i, j] := by decide
private theorem block27 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, false, true, true, f, g, h, i, j] := by decide
private theorem block28 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, false, false, f, g, h, i, j] := by decide
private theorem block29 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, false, true, f, g, h, i, j] := by decide
private theorem block30 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, false, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, true, false, f, g, h, i, j] := by decide
private theorem block31 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, true, f, g, h, i, j] k = true)).card = 5 →
    cycleWitness ![true, true, true, true, true, f, g, h, i, j] := by decide

theorem cycle_exhaustive (f : Fin 10 → Bool)
    (hl : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card = 5) : cycleWitness f := by
  have cases10 (a b c d e f g h i j : Bool) :
      ((univ : Finset (Fin 10)).filter (fun k => ![a, b, c, d, e, f, g, h, i, j] k = true)).card = 5 →
      cycleWitness ![a, b, c, d, e, f, g, h, i, j] := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e
    · exact block0 f g h i j
    · exact block1 f g h i j
    · exact block2 f g h i j
    · exact block3 f g h i j
    · exact block4 f g h i j
    · exact block5 f g h i j
    · exact block6 f g h i j
    · exact block7 f g h i j
    · exact block8 f g h i j
    · exact block9 f g h i j
    · exact block10 f g h i j
    · exact block11 f g h i j
    · exact block12 f g h i j
    · exact block13 f g h i j
    · exact block14 f g h i j
    · exact block15 f g h i j
    · exact block16 f g h i j
    · exact block17 f g h i j
    · exact block18 f g h i j
    · exact block19 f g h i j
    · exact block20 f g h i j
    · exact block21 f g h i j
    · exact block22 f g h i j
    · exact block23 f g h i j
    · exact block24 f g h i j
    · exact block25 f g h i j
    · exact block26 f g h i j
    · exact block27 f g h i j
    · exact block28 f g h i j
    · exact block29 f g h i j
    · exact block30 f g h i j
    · exact block31 f g h i j
  have hfun : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := by funext i; fin_cases i <;> rfl
  rw [hfun] at hl ⊢
  exact cases10 _ _ _ _ _ _ _ _ _ _ hl


/-- Balanced two-distance colorings on five planar sites are 2-regular. -/
theorem cycle_of_five_light (p : Fin 5 → Plane) (hp : Function.Injective p)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : Fin 10 → Bool)
    (light : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card = 5)
    (lengths : ∀ k, dist (p (edgeAt k).1) (p (edgeAt k).2)^2 =
      if f k then b else a) : ∀ i : Fin 5, (((univ : Finset (Fin 5)).erase i).filter
      (fun j => f (edgeIndex i j) = true)).card = 2 := by
  let x := b/a
  have hx : 0<x := div_pos hb ha
  obtain ⟨noTwins,zero⟩ := geometric_facts p hp a b ha f lengths
  rcases cycle_exhaustive f light with reg | hw | ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · exact reg
  · exact (disprove_witness f x hx noTwins zero hw).elim
  · have hq := constr_of_zero (quadShape f i) x hx (zero i)
    rw [hi] at hq
    change x^2-4*x+1=0 at hq
    have hother := zero j
    rw [hj] at hother
    change -2*(x+1)*(x^2-3*x+1)=0 at hother
    have hp' := (mul_eq_zero.mp hother).resolve_left
      (mul_ne_zero (by norm_num) (by linarith))
    exfalso
    linarith

end Erdos132.FiveColors

#print axioms Erdos132.FiveColors.cycle_of_five_light
