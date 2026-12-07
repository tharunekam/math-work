module
prelude
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Range
public import Init.Data.List.Lemmas
public section

namespace Erdos132.DoubleMatchingJoin

structure Link where
  x : Nat
  y : Nat
  colour : Nat
  deriving DecidableEq, Inhabited

structure Model where
  old : Nat
  links : List Link

@[expose] def occurrences (base word width c : Nat) : Nat :=
  ((List.range width).filter fun i => decide (word / base^i % base=c)).length

@[expose] def bump (c edge : Nat) : Nat := if edge=c then 1 else 0

/-- The three exterior spokes use six base-five digits each. The old six-site
word has fifteen two-bit digits. Three connecting edges complete all 36 pairs. -/
@[expose] def frequency (s : Model) (c : Nat) (p q r : Link) : Nat :=
  occurrences 4 s.old 15 c + occurrences 5 p.x 6 c + occurrences 5 p.y 6 c +
  occurrences 5 q.y 6 c + bump c p.colour + bump c q.colour + bump c r.colour

@[expose] def lacks_ten (s : Model) (p q r : Link) : Prop :=
  frequency s 0 p q r<10 ∨ frequency s 1 p q r<10 ∨ frequency s 2 p q r<10

instance (s : Model) (p q r : Link) : Decidable (lacks_ten s p q r) := by
  unfold lacks_ten; infer_instance

@[expose] def check (s : Model) : Bool :=
  s.links.all fun p => s.links.all fun q =>
    if p.x=q.x then s.links.all fun r =>
      if p.y=r.x ∧ q.y=r.y then decide (lacks_ten s p q r) else true
    else true

theorem small_colour (s : Model) (accepted : check s=true) (p q r : Link)
    (hp : p∈s.links) (hq : q∈s.links) (hr : r∈s.links)
    (source : p.x=q.x) (left : p.y=r.x) (right : q.y=r.y) : lacks_ten s p q r := by
  have one := List.all_eq_true.mp accepted p hp
  have two := List.all_eq_true.mp one q hq
  simp only [if_pos source] at two
  have three := List.all_eq_true.mp two r hr
  simp only [if_pos (And.intro left right)] at three
  exact of_decide_eq_true three

end Erdos132.DoubleMatchingJoin
#print axioms Erdos132.DoubleMatchingJoin.small_colour
