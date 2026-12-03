namespace MathFleetColorCoverAudit

universe u_rg

example (q c : _root_.Nat) :
    c ∈ _root_.MathFleetColorCover.baseCosts q ↔
      ∃ t : _root_.Nat, ∃ B : _root_.SimpleGraph (_root_.Fin t),
        B.CliqueFree 3 ∧ B.chromaticNumber = (q : ℕ∞) ∧
          c = t + _root_.MathFleetColorCover.tau B q := Iff.rfl

theorem exact_orders_nonempty (j : _root_.Nat) :
    ({t : _root_.Nat | ∃ B : _root_.SimpleGraph (_root_.Fin t),
      B.CliqueFree 3 ∧ B.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞)} :
      _root_.Set _root_.Nat).Nonempty :=
  _root_.MathFleetColorCover.exact_orders_nonempty j

theorem baseCosts_nonempty (j : _root_.Nat) :
    (_root_.MathFleetColorCover.baseCosts (j + 1)).Nonempty :=
  _root_.MathFleetColorCover.baseCosts_nonempty j

theorem baseAt_cliqueFree_three {Y : Type u_rg} (H : _root_.SimpleGraph Y) (v : Y)
    (hH : H.CliqueFree 3) : (_root_.MathFleetColorCover.baseAt H v).CliqueFree 3 :=
  _root_.MathFleetColorCover.baseAt_cliqueFree_three H v hH

theorem baseCost_min_le_card_add_tau {Y : Type u_rg} [_root_.Fintype Y]
    (B : _root_.SimpleGraph Y) (hB : B.CliqueFree 3) {q : _root_.Nat}
    (hexact : B.chromaticNumber = (q : ℕ∞)) :
    _root_.InfSet.sInf (_root_.MathFleetColorCover.baseCosts q) ≤
      _root_.Fintype.card Y + _root_.MathFleetColorCover.tau B q :=
  _root_.MathFleetColorCover.baseCost_min_le_card_add_tau B hB hexact

theorem order_min_le_one_add_baseCost_min (j : _root_.Nat) :
    _root_.InfSet.sInf {t : _root_.Nat | ∃ H : _root_.SimpleGraph (_root_.Fin t),
      H.CliqueFree 3 ∧ H.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) + 1} ≤
      1 + _root_.InfSet.sInf (_root_.MathFleetColorCover.baseCosts (j + 1)) :=
  _root_.MathFleetColorCover.order_min_le_one_add_baseCost_min j

theorem one_add_baseCost_min_le_order_min (j : _root_.Nat) (hj : 0 < j) :
    1 + _root_.InfSet.sInf (_root_.MathFleetColorCover.baseCosts (j + 1)) ≤
      _root_.InfSet.sInf {t : _root_.Nat | ∃ H : _root_.SimpleGraph (_root_.Fin t),
        H.CliqueFree 3 ∧ H.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) + 1} :=
  _root_.MathFleetColorCover.one_add_baseCost_min_le_order_min j hj

-- Both minima, orders and chromatic numbers are written explicitly in this final guard.
theorem minimum_cover_recurrence (j : _root_.Nat) (hj : 0 < j) :
    _root_.InfSet.sInf {t : _root_.Nat | ∃ H : _root_.SimpleGraph (_root_.Fin t),
      H.CliqueFree 3 ∧ H.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) + 1} =
      1 + _root_.InfSet.sInf {c : _root_.Nat |
        ∃ t : _root_.Nat, ∃ B : _root_.SimpleGraph (_root_.Fin t),
          B.CliqueFree 3 ∧ B.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) ∧
            c = t + _root_.MathFleetColorCover.tau B (j + 1)} :=
  _root_.MathFleetColorCover.minimum_cover_recurrence j hj

end MathFleetColorCoverAudit
