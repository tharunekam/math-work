prelude
import Init.Classical
import Init.Tactics

namespace Erdos132.FivePinCoverage

inductive Pin where
  | a | b | c | d | e

def Three (P : Pin → Prop) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P i ∧ P j ∧ P k

private theorem at_abc {P : Pin → Prop} (ha : P .a) (hb : P .b) (hc : P .c) : Three P :=
  ⟨.a, .b, .c, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ha, hb, hc⟩

private theorem at_abd {P : Pin → Prop} (ha : P .a) (hb : P .b) (hd : P .d) : Three P :=
  ⟨.a, .b, .d, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ha, hb, hd⟩

private theorem at_abe {P : Pin → Prop} (ha : P .a) (hb : P .b) (he : P .e) : Three P :=
  ⟨.a, .b, .e, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ha, hb, he⟩

private theorem at_acd {P : Pin → Prop} (ha : P .a) (hc : P .c) (hd : P .d) : Three P :=
  ⟨.a, .c, .d, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ha, hc, hd⟩

private theorem at_ace {P : Pin → Prop} (ha : P .a) (hc : P .c) (he : P .e) : Three P :=
  ⟨.a, .c, .e, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ha, hc, he⟩

private theorem at_ade {P : Pin → Prop} (ha : P .a) (hd : P .d) (he : P .e) : Three P :=
  ⟨.a, .d, .e, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), ha, hd, he⟩

private theorem at_bcd {P : Pin → Prop} (hb : P .b) (hc : P .c) (hd : P .d) : Three P :=
  ⟨.b, .c, .d, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), hb, hc, hd⟩

private theorem at_bce {P : Pin → Prop} (hb : P .b) (hc : P .c) (he : P .e) : Three P :=
  ⟨.b, .c, .e, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), hb, hc, he⟩

private theorem at_bde {P : Pin → Prop} (hb : P .b) (hd : P .d) (he : P .e) : Three P :=
  ⟨.b, .d, .e, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), hb, hd, he⟩

private theorem at_cde {P : Pin → Prop} (hc : P .c) (hd : P .d) (he : P .e) : Three P :=
  ⟨.c, .d, .e, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), hc, hd, he⟩

/-- Every cover of five probes by two predicates contains a triple in one. -/
theorem three_or_three {P Q : Pin → Prop} (h : ∀ i, P i ∨ Q i) : Three P ∨ Three Q :=
  match h .a, h .b, h .c, h .d, h .e with
  | .inl ha, .inl hb, .inl hc, _, _ => .inl (at_abc ha hb hc)
  | .inr ha, .inr hb, .inr hc, _, _ => .inr (at_abc ha hb hc)
  | .inl ha, .inl hb, _, .inl hd, _ => .inl (at_abd ha hb hd)
  | .inr ha, .inr hb, _, .inr hd, _ => .inr (at_abd ha hb hd)
  | .inl ha, .inl hb, _, _, .inl he => .inl (at_abe ha hb he)
  | .inr ha, .inr hb, _, _, .inr he => .inr (at_abe ha hb he)
  | .inl ha, _, .inl hc, .inl hd, _ => .inl (at_acd ha hc hd)
  | .inr ha, _, .inr hc, .inr hd, _ => .inr (at_acd ha hc hd)
  | .inl ha, _, .inl hc, _, .inl he => .inl (at_ace ha hc he)
  | .inr ha, _, .inr hc, _, .inr he => .inr (at_ace ha hc he)
  | .inl ha, _, _, .inl hd, .inl he => .inl (at_ade ha hd he)
  | .inr ha, _, _, .inr hd, .inr he => .inr (at_ade ha hd he)
  | _, .inl hb, .inl hc, .inl hd, _ => .inl (at_bcd hb hc hd)
  | _, .inr hb, .inr hc, .inr hd, _ => .inr (at_bcd hb hc hd)
  | _, .inl hb, .inl hc, _, .inl he => .inl (at_bce hb hc he)
  | _, .inr hb, .inr hc, _, .inr he => .inr (at_bce hb hc he)
  | _, .inl hb, _, .inl hd, .inl he => .inl (at_bde hb hd he)
  | _, .inr hb, _, .inr hd, .inr he => .inr (at_bde hb hd he)
  | _, _, .inl hc, .inl hd, .inl he => .inl (at_cde hc hd he)
  | _, _, .inr hc, .inr hd, .inr he => .inr (at_cde hc hd he)

/-- A site with at most one unnamed spoke color either lies at the
circumcenter (three equal spokes) or gives a three-named-spoke Cramer word. -/
theorem named_spokes_or_equidistant {C : Type} (spoke : Pin → C) (named : C → Prop)
    (one : ∀ i j, ¬ named (spoke i) → ¬ named (spoke j) → spoke i = spoke j) :
    Three (fun i => named (spoke i)) ∨ ∃ v, Three (fun i => spoke i = v) := by
  cases three_or_three (fun i => Classical.em (named (spoke i))) with
  | inl h => exact .inl h
  | inr h =>
    exact match h with
    | ⟨i,j,k,ij,ik,jk,hi,hj,hk⟩ => .inr ⟨spoke i,i,j,k,ij,ik,jk,rfl,one j i hj hi,one k i hk hi⟩

/-- Three distinct probe locations cannot all be among two excluded endpoints. -/
private theorem three_not_two {A : Type} {a b c x y : A}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) : False := by
  cases ha with
  | inl ax =>
    cases hb with
    | inl bx => exact ab (ax.trans bx.symm)
    | inr byy =>
      cases hc with
      | inl cx => exact ac (ax.trans cx.symm)
      | inr cy => exact bc (byy.trans cy.symm)
  | inr ay =>
    cases hb with
    | inr byy => exact ab (ay.trans byy.symm)
    | inl bx =>
      cases hc with
      | inl cx => exact bc (bx.trans cx.symm)
      | inr cy => exact ac (ay.trans cy.symm)

/-- Five distinct probes leave a triple disjoint from two given endpoints. -/
theorem three_unaffected {A : Type} (pin : Pin → A)
    (inj : ∀ i j, pin i = pin j → i = j) (x y : A) :
    Three (fun i => pin i ≠ x ∧ pin i ≠ y) := by
  have cover : ∀ i, (pin i ≠ x ∧ pin i ≠ y) ∨ (pin i = x ∨ pin i = y) := by
    intro i
    cases Classical.em (pin i = x) with
    | inl e => exact .inr (.inl e)
    | inr a =>
      cases Classical.em (pin i = y) with
      | inl e => exact .inr (.inr e)
      | inr b => exact .inl ⟨a,b⟩
  cases three_or_three cover with
  | inl h => exact h
  | inr h =>
    exact match h with
    | ⟨i,j,k,ij,ik,jk,hi,hj,hk⟩ => False.elim (three_not_two (fun e => ij (inj i j e)) (fun e => ik (inj i k e))
      (fun e => jk (inj j k e)) hi hj hk)

#print axioms three_or_three
#print axioms named_spokes_or_equidistant
#print axioms three_unaffected

end Erdos132.FivePinCoverage
