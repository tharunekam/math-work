module
public import Init

@[expose] public section

namespace E19Twelve

/-- A point is the isolated point, the common hub, a crossing on a spoke, or
a private tip of a spoke. The distinguished spoke may have extra private tips. -/
inductive PencilPoint (J : Type) (T : J → Type) where
  | hole
  | hub
  | crossing (j : J)
  | tip (j : J) (t : T j)

/-- Abstract incidence data needed to construct the labeling of a pencil and
transversal. The codomain need not carry an order or a labeling. -/
structure PencilChart (J V : Type) (T : J → Type) where
  hole : V
  hub : V
  crossing : J → V
  tip : (j : J) → T j → V
  hole_hub : hole ≠ hub
  hole_crossing : ∀ j, hole ≠ crossing j
  hole_tip : ∀ j t, hole ≠ tip j t
  hub_crossing : ∀ j, hub ≠ crossing j
  hub_tip : ∀ j t, hub ≠ tip j t
  crossing_tip : ∀ j k t, crossing j ≠ tip k t
  crossing_injective : ∀ j k, crossing j = crossing k → j = k
  tip_spoke : ∀ j k a b, tip j a = tip k b → j = k
  tip_injective : ∀ j a b, tip j a = tip j b → a = b

def PencilChart.realize {J V : Type} {T : J → Type} (c : PencilChart J V T) :
    PencilPoint J T → V
  | .hole => c.hole
  | .hub => c.hub
  | .crossing j => c.crossing j
  | .tip j t => c.tip j t

theorem PencilChart.realize_injective {J V : Type} {T : J → Type}
    (c : PencilChart J V T) (a b : PencilPoint J T) :
    c.realize a = c.realize b → a = b := by
  cases a with
  | hole =>
    cases b with
    | hole => intro _; rfl
    | hub => intro h; exact False.elim (c.hole_hub h)
    | crossing k => intro h; exact False.elim (c.hole_crossing k h)
    | tip k t => intro h; exact False.elim (c.hole_tip k t h)
  | hub =>
    cases b with
    | hole => intro h; exact False.elim (c.hole_hub h.symm)
    | hub => intro _; rfl
    | crossing k => intro h; exact False.elim (c.hub_crossing k h)
    | tip k t => intro h; exact False.elim (c.hub_tip k t h)
  | crossing j =>
    cases b with
    | hole => intro h; exact False.elim (c.hole_crossing j h.symm)
    | hub => intro h; exact False.elim (c.hub_crossing j h.symm)
    | crossing k => intro h; exact congrArg PencilPoint.crossing (c.crossing_injective j k h)
    | tip k t => intro h; exact False.elim (c.crossing_tip j k t h)
  | tip j a =>
    cases b with
    | hole => intro h; exact False.elim (c.hole_tip j a h.symm)
    | hub => intro h; exact False.elim (c.hub_tip j a h.symm)
    | crossing k => intro h; exact False.elim (c.crossing_tip k j a h.symm)
    | tip k b =>
      intro h
      have eq : j = k := c.tip_spoke j k a b h
      subst k
      exact congrArg (PencilPoint.tip j) (c.tip_injective j a b h)

/-- The standard twelve-support configuration on thirteen points has five
crossings and six private tips. Point 12 is the unique isolated point. -/
def standardPencilPoint : Fin 13 → PencilPoint (Fin 5) (fun j => Fin (if j = 0 then 2 else 1))
  | ⟨0,_⟩ => .crossing 0
  | ⟨1,_⟩ => .crossing 1
  | ⟨2,_⟩ => .crossing 2
  | ⟨3,_⟩ => .crossing 3
  | ⟨4,_⟩ => .crossing 4
  | ⟨5,_⟩ => .hub
  | ⟨6,_⟩ => .tip 0 0
  | ⟨7,_⟩ => .tip 0 1
  | ⟨8,_⟩ => .tip 1 0
  | ⟨9,_⟩ => .tip 2 0
  | ⟨10,_⟩ => .tip 3 0
  | ⟨11,_⟩ => .tip 4 0
  | _ => .hole

def standardPencilIndex : PencilPoint (Fin 5) (fun j => Fin (if j = 0 then 2 else 1)) → Nat
  | .hole => 12
  | .hub => 5
  | .crossing j => j.val
  | .tip j t => if j = 0 then 6 + t.val else 7 + j.val

theorem standardPencilLeftInverse :
    ∀ x : Fin 13, standardPencilIndex (standardPencilPoint x) = x.val := by decide +kernel

theorem standardPencilInjection {V : Type}
    (c : PencilChart (Fin 5) V (fun j => Fin (if j = 0 then 2 else 1))) {x y : Fin 13}
    (h : c.realize (standardPencilPoint x) = c.realize (standardPencilPoint y)) : x = y := by
  have eq := congrArg standardPencilIndex (c.realize_injective _ _ h)
  exact Fin.ext ((standardPencilLeftInverse x).symm.trans (eq.trans (standardPencilLeftInverse y)))

#print axioms PencilChart.realize_injective
#print axioms standardPencilLeftInverse
#print axioms standardPencilInjection
end E19Twelve

namespace E19Twelve

/-- Row zero is the transversal. The other five rows are the pencil lines;
row one is the distinguished four-point line. -/
def PencilPoint.incident {T : Fin 5 → Type} (row : Fin 6) : PencilPoint (Fin 5) T → Bool
  | .hole => false
  | .hub => decide (row.val ≠ 0)
  | .crossing j => decide (row.val = 0 ∨ row.val = j.val + 1)
  | .tip j _ => decide (row.val = j.val + 1)

def standardPencilMask : Fin 6 → Nat
  | ⟨0,_⟩ => 31
  | ⟨1,_⟩ => 225
  | ⟨2,_⟩ => 290
  | ⟨3,_⟩ => 548
  | ⟨4,_⟩ => 1064
  | _ => 2096

theorem standardPencilIncidence : ∀ (row : Fin 6) (point : Fin 13),
    (standardPencilPoint point).incident row = (standardPencilMask row).testBit point.val := by
  decide +kernel

/-- The incidence chart gives the exact representative used in the rank-six
table, including the isolated point at position twelve. -/
theorem standardPencilGeometry {V : Type}
    (c : PencilChart (Fin 5) V (fun j => Fin (if j = 0 then 2 else 1)))
    (lines : Fin 6 → V → Prop)
    (layout : ∀ row p, lines row (c.realize p) ↔ p.incident row = true) :
    ∃ f : Fin 13 → V, (∀ x y, f x = f y → x = y) ∧
      ∀ row point, lines row (f point) ↔ (standardPencilMask row).testBit point.val = true := by
  refine ⟨fun i => c.realize (standardPencilPoint i), fun _ _ => standardPencilInjection c, ?_⟩
  intro r t
  rw [layout,standardPencilIncidence]

#print axioms standardPencilIncidence
#print axioms standardPencilGeometry
end E19Twelve
