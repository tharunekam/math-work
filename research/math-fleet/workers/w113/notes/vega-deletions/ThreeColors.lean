import Std

namespace Vega13Colors
def cycleNext (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5, Nat.mod_lt _ (by decide)⟩
def original (i : Fin 5) : Fin 13 := #[1,4,7,6,5][i.val]!
def clone (i : Fin 5) : Fin 13 := #[10,8,2,11,3][i.val]!
def exteriorAdj (a b : Nat) : Bool := decide (
  (a < 6 ∧ b < 6 ∧ ((a+1)%6=b ∨ (b+1)%6=a)) ∨
  (a=6 ∧ (b=0 ∨ b=4 ∨ b=2 ∨ b=7)) ∨ (b=6 ∧ (a=0 ∨ a=4 ∨ a=2 ∨ a=7)) ∨
  (a=7 ∧ (b=3 ∨ b=1 ∨ b=5 ∨ b=6)) ∨ (b=7 ∧ (a=3 ∨ a=1 ∨ a=5 ∨ a=6)))
def crossAdj (p t : Nat) : Bool := decide (((t=0 ∨ t=3) ∧ p<2) ∨
  ((t=4 ∨ t=1) ∧ 2≤p ∧ p<4) ∨ ((t=2 ∨ t=5) ∧ 4≤p))
def edge13 (x y : Fin 13) : Bool :=
  if x.val < 5 then
    if y.val < 5 then decide (2 ≤ (y.val+5-x.val)%5 ∧ (y.val+5-x.val)%5 ≤ 3)
    else crossAdj x.val (y.val-5)
  else if y.val < 5 then crossAdj y.val (x.val-5)
  else exteriorAdj (x.val-5) (y.val-5)

theorem mycielskiEdges : ∀ i : Fin 5,
    edge13 (original i) (original (cycleNext i)) = true ∧
    edge13 (original i) (clone (cycleNext i)) = true ∧
    edge13 (clone i) (original (cycleNext i)) = true ∧ edge13 (clone i) 9 = true := by decide

private def recolor (a b hub : Fin 3) := if a = hub then b else a
private theorem different (a a' b b' h : Fin 3) (hh : a ≠ a') (hu : a ≠ b') (hv : b ≠ a') :
    recolor a b h ≠ recolor a' b' h := by
  unfold recolor
  split <;> split <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem odd : ∀ h a b c d e : Fin 3,
    a ≠ h → b ≠ h → c ≠ h → d ≠ h → e ≠ h →
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
  intro h a b c d e ha hb hc hd he hab hbc hcd hde hea
  omega

theorem noThreeColoring (color : Fin 13 → Fin 3)
    (proper : ∀ x y, edge13 x y = true → color x ≠ color y) : False := by
  let f (i : Fin 5) := recolor (color (original i)) (color (clone i)) (color 9)
  have avoid (i : Fin 5) : f i ≠ color 9 := by
    have h := proper _ _ (mycielskiEdges i).2.2.2
    unfold f recolor
    split <;> assumption
  have cycle (i : Fin 5) : f i ≠ f (cycleNext i) :=
    different _ _ _ _ _ (proper _ _ (mycielskiEdges i).1) (proper _ _ (mycielskiEdges i).2.1)
      (proper _ _ (mycielskiEdges i).2.2.1)
  exact odd _ _ _ _ _ _ (avoid 0) (avoid 1) (avoid 2) (avoid 3) (avoid 4)
    (cycle 0) (cycle 1) (cycle 2) (cycle 3) (cycle 4)

-- Exterior hexagon colours are B,C,A,B,C,A. Inner block colours are A,B,C.
private def hexColor (t : Fin 6) : Fin 3 := ⟨(t.val+1)%3, Nat.mod_lt _ (by decide)⟩
private def block (d p : Nat) : Fin 3 := if p<d then 0 else if p<2*d then 1 else 2
abbrev Deleted (d : Nat) := Sum (Fin (3*d-1)) (Fin 6)
def lightColor (d : Nat) : Deleted d → Fin 3 := Sum.elim (fun p => block d p.val) hexColor

private def mixed (d p : Nat) (t : Fin 6) : Prop :=
  ((t.val=0 ∨ t.val=3) ∧ p<d) ∨ ((t.val=1 ∨ t.val=4) ∧ d≤p ∧ p<2*d) ∨
  ((t.val=2 ∨ t.val=5) ∧ 2*d≤p)
def apexDeletedEdge (d : Nat) (x y : Deleted d) : Prop :=
  match x,y with
  | .inl p, .inl q =>
    (d ≤ q.val-p.val ∧ q.val-p.val ≤ 2*d-1) ∨ (d ≤ p.val-q.val ∧ p.val-q.val ≤ 2*d-1)
  | .inl p, .inr t | .inr t, .inl p => mixed d p.val t
  | .inr t, .inr u => (t.val+1)%6 = u.val ∨ (u.val+1)%6 = t.val

private theorem hex_ne : ∀ t u : Fin 6, (t.val+1)%6 = u.val ∨ (u.val+1)%6 = t.val →
    hexColor t ≠ hexColor u := by decide
private theorem mixed_ne (d p : Nat) (t : Fin 6) (h : mixed d p t) : block d p ≠ hexColor t := by
  have h0 : ∀ z : Fin 6, (z.val=0 ∨ z.val=3) → (0:Fin 3) ≠ hexColor z := by decide
  have h1 : ∀ z : Fin 6, (z.val=1 ∨ z.val=4) → (1:Fin 3) ≠ hexColor z := by decide
  have h2 : ∀ z : Fin 6, (z.val=2 ∨ z.val=5) → (2:Fin 3) ≠ hexColor z := by decide
  rcases h with ⟨t0,hp⟩ | ⟨t1,hp,hq⟩ | ⟨t2,hp⟩
  · simpa [block, hp] using h0 t t0
  · simpa [block, Nat.not_lt_of_ge hp, hq] using h1 t t1
  · have hq : ¬ p<d := by omega
    simpa [block, hq, Nat.not_lt_of_ge hp] using h2 t t2

theorem properDeleted (d : Nat) (hd : 2 ≤ d) (x y : Deleted d) (adj : apexDeletedEdge d x y) :
    lightColor d x ≠ lightColor d y := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      change block d p.val ≠ block d q.val
      change (_ ∧ _) ∨ (_ ∧ _) at adj
      have hp := p.isLt
      have hq := q.isLt
      by_cases hp0 : p.val < d <;> by_cases hp1 : p.val < 2*d <;>
        by_cases hq0 : q.val < d <;> by_cases hq1 : q.val < 2*d <;>
        simp [block, hp0, hp1, hq0, hq1] <;> omega
    | inr t => exact mixed_ne d p.val t adj
  | inr t =>
    cases y with
    | inl p => exact Ne.symm (mixed_ne d p.val t adj)
    | inr u => exact hex_ne t u adj

theorem noHomToDeleted (d : Nat) (hd : 2 ≤ d) (f : Fin 13 → Deleted d)
    (hf : ∀ x y, edge13 x y = true → apexDeletedEdge d (f x) (f y)) : False :=
  noThreeColoring (fun x => lightColor d (f x)) (fun x y h => properDeleted d hd _ _ (hf x y h))
-- Verbatim adjacency from the checked root four-stratum reduction.
def registeredAdj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

def fromIndex (x : Fin 13) : Fin 5 ⊕ Fin 8 :=
  if h : x.val < 5 then .inl ⟨x.val, h⟩ else .inr ⟨x.val-5, by omega⟩

instance (a b : Fin 5 ⊕ Fin 8) : Decidable (registeredAdj a b) := by
  cases a <;> cases b <;> unfold registeredAdj <;> infer_instance

set_option maxHeartbeats 500000 in
theorem flatAdj (x y : Fin 13) : edge13 x y = true ↔ registeredAdj (fromIndex x) (fromIndex y) := by
  by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5 <;>
    simp [edge13, fromIndex, registeredAdj, crossAdj, exteriorAdj, hx, hy]

theorem noRegisteredHomToDeleted (d : Nat) (hd : 2 ≤ d)
    (f : (Fin 5 ⊕ Fin 8) → Deleted d)
    (hf : ∀ x y, registeredAdj x y → apexDeletedEdge d (f x) (f y)) : False :=
  noHomToDeleted d hd (fun x => f (fromIndex x)) (fun x y h => hf _ _ ((flatAdj x y).mp h))
end Vega13Colors
#print axioms Vega13Colors.noRegisteredHomToDeleted
