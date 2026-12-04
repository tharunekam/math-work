import Reflection

/-! A compact Boolean condition certifies that every coloring or its reversal meets a retained leaf. -/
namespace W40Reflection
open W40Coloring

abbrev Triple := Point × Point × Point
abbrev Label := Triple × Bool
abbrev Cube := List Label

def value (h : Coloring) (x : Triple) : Bool := h x.1 x.2.1 x.2.2
def turn (t : Triple) : Triple := (flip t.2.2, flip t.2.1, flip t.1)

def Holds (h : Coloring) (p : Cube) : Prop := ∀ e ∈ p, value h e.1 = e.2

def incompatible (p q : Cube) : Bool :=
  q.any fun e => p.contains (turn e.1, !e.2)

theorem exclude {h : Coloring} {p q : Cube} (hp : Holds h p) (hq : Holds (mirror h) q)
    (disjoint : incompatible p q = true) : False := by
  obtain ⟨⟨t,b⟩, he, hmem⟩ := List.any_eq_true.mp disjoint
  have h1 := hp _ (List.contains_iff_mem.mp hmem)
  have h2 := hq _ he
  change value h (turn t) = !b at h1
  change value h (turn t) = b at h2
  rw [h2] at h1
  cases b <;> contradiction

inductive Plan where
  | leaf (use : Bool)
  | split (pivot : Triple) (pos neg : Plan)

def dropped : Plan → Cube → List Cube
  | .leaf true, _ => []
  | .leaf false, p => [p]
  | .split t a b, p => dropped a ((t,true)::p) ++ dropped b ((t,false)::p)

def Needed (goal : Coloring → Prop) : Plan → Cube → Prop
  | .leaf true, p => ∀ h, Holds h p → goal h
  | .leaf false, _ => True
  | .split t a b, p => Needed goal a ((t,true)::p) ∧ Needed goal b ((t,false)::p)

theorem classify (h : Coloring) (goal : Coloring → Prop) (t : Plan) (p : Cube)
    (proofs : Needed goal t p) (hp : Holds h p) :
    goal h ∨ ∃ q ∈ dropped t p, Holds h q := by
  induction t generalizing p with
  | leaf use =>
    cases use with
    | false => exact Or.inr ⟨p,List.mem_singleton_self _,hp⟩
    | true => exact Or.inl (proofs h hp)
  | split v yes no ihy ihn =>
    have extend (b : Bool) (eq : value h v = b) : Holds h ((v,b)::p) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact eq
      · exact hp e he
    cases hv : value h v with
    | false =>
      rcases ihn _ proofs.2 (extend false hv) with r | ⟨q,hq,tq⟩
      · exact Or.inl r
      · exact Or.inr ⟨q,List.mem_append_right _ hq,tq⟩
    | true =>
      rcases ihy _ proofs.1 (extend true hv) with r | ⟨q,hq,tq⟩
      · exact Or.inl r
      · exact Or.inr ⟨q,List.mem_append_left _ hq,tq⟩

def separated (cubes : List Cube) := cubes.all fun p => cubes.all (incompatible p)

theorem covered (goal : Coloring → Prop) (t : Plan) (proofs : Needed goal t [])
    (ok : separated (dropped t []) = true)
    (symm : ∀ h, goal (mirror h) → goal h) (h : Coloring) : goal h := by
  have emptyHolds (g : Coloring) : Holds g [] := by intro e he; cases he
  rcases classify h goal t [] proofs (emptyHolds h) with yes | ⟨p,hp,wp⟩
  · exact yes
  rcases classify (mirror h) goal t [] proofs (emptyHolds (mirror h)) with yes | ⟨q,hq,wq⟩
  · exact symm h yes
  exact False.elim (exclude wp wq (List.all_eq_true.mp (List.all_eq_true.mp ok p hp) q hq))

def Target (h : Coloring) : Prop := Packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 = true → h 8 9 10 = true → Outcome h

theorem target_mirror (h : Coloring) (k : Target (mirror h)) : Target h := by
  intro hp h67 h78 hl hr
  exact outcome_of_mirror (k (mirror_packet hp) h78 h67 hr hl)

def Conditions (h : Coloring) (goal : Prop) : Cube → Prop
  | [] => goal
  | x::xs => value h x.1 = x.2 → Conditions h goal xs

theorem supply (h : Coloring) (goal : Prop) (p : Cube)
    (f : Conditions h goal p) (a : Holds h p) : goal := by
  induction p with
  | nil => exact f
  | cons x xs ih =>
    exact ih (f (a x (List.mem_cons_self ..))) (fun y hy => a y (List.mem_cons_of_mem _ hy))

theorem need_leaf {p : Cube}
    (proof : ∀ h, Packet h → h 6 7 8 = false → h 7 8 9 = false →
      h 5 6 7 = true → h 8 9 10 = true → Conditions h (Outcome h) p.reverse) :
    Needed Target (.leaf true) p := by
  intro h a hp h67 h78 hl hr
  exact supply h (Outcome h) p.reverse (proof h hp h67 h78 hl hr)
    (fun x hx => a x (List.mem_reverse.mp hx))

end W40Reflection
#print axioms W40Reflection.covered
