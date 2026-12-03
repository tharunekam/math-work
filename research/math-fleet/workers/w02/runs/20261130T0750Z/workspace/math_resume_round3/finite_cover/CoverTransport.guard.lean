namespace MathFleetColorCoverAudit

universe u_tg v_tg w_tg

theorem covers_iso
    {X : Type u_tg} {Y : Type v_tg} {A : Type w_tg}
    {F : _root_.SimpleGraph X} {K : _root_.SimpleGraph Y}
    (iso : _root_.SimpleGraph.Iso F K) (S : A → _root_.Set X) {q : _root_.Nat}
    (hS : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.Covers K (fun j => {y : Y | iso.symm y ∈ S j}) q :=
  _root_.MathFleetColorCover.covers_iso iso S hS

theorem independent_cover_iso
    {X : Type u_tg} {Y : Type v_tg} {A : Type w_tg}
    {F : _root_.SimpleGraph X} {K : _root_.SimpleGraph Y}
    (iso : _root_.SimpleGraph.Iso F K) (S : A → _root_.Set X)
    (hS : ∀ j, F.IsIndepSet (S j)) :
    ∀ j, K.IsIndepSet {y : Y | iso.symm y ∈ S j} :=
  _root_.MathFleetColorCover.independent_cover_iso iso S hS

theorem tau_le_card_index
    {X : Type u_tg} {A : Type v_tg} [_root_.Fintype A]
    (F : _root_.SimpleGraph X) (S : A → _root_.Set X) {q : _root_.Nat}
    (hstab : ∀ j, F.IsIndepSet (S j)) (hcovers : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.tau F q ≤ _root_.Fintype.card A :=
  _root_.MathFleetColorCover.tau_le_card_index F S hstab hcovers

theorem independent_neighborhoodsAt
    {X : Type u_tg} (F : _root_.SimpleGraph X) (v : X) (htri : F.CliqueFree 3) :
    ∀ j : _root_.MathFleetColorCover.CloneAt F v,
      (_root_.MathFleetColorCover.baseAt F v).IsIndepSet
        (_root_.MathFleetColorCover.neighborhoodsAt F v j) :=
  _root_.MathFleetColorCover.independent_neighborhoodsAt F v htri

theorem tau_base_le_card
    {X : Type u_tg} (F : _root_.SimpleGraph X) (v : X)
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt F v)] {q : _root_.Nat}
    (htri : F.CliqueFree 3) (hnc : ¬ F.Colorable q) :
    _root_.MathFleetColorCover.tau (_root_.MathFleetColorCover.baseAt F v) q ≤
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt F v) :=
  _root_.MathFleetColorCover.tau_base_le_card F v htri hnc

theorem attained_cover_extension
    {X : Type u_tg} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hq : 0 < q)
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.MathFleetColorCover.tau F q) → _root_.Set X,
      (_root_.MathFleetColorCover.extension F S).CliqueFree 3 ∧
      (_root_.MathFleetColorCover.extension F S).chromaticNumber = (q : ℕ∞) + 1 ∧
      _root_.Fintype.card (_root_.Sum X (_root_.Option (_root_.Fin
        (_root_.MathFleetColorCover.tau F q)))) =
        _root_.Fintype.card X + _root_.MathFleetColorCover.tau F q + 1 :=
  _root_.MathFleetColorCover.attained_cover_extension F htri hq hχ

theorem minimum_order_le_card_add_tau
    {X : Type u_tg} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hq : 0 < q)
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    _root_.InfSet.sInf {m : _root_.Nat | ∃ K : _root_.SimpleGraph (_root_.Fin m),
      K.CliqueFree 3 ∧ K.chromaticNumber = (q : ℕ∞) + 1} ≤
      _root_.Fintype.card X + _root_.MathFleetColorCover.tau F q + 1 :=
  _root_.MathFleetColorCover.minimum_order_le_card_add_tau F htri hq hχ

end MathFleetColorCoverAudit
