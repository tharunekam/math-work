namespace MathFleetColorCoverAudit

universe u_guard v_guard w_guard

theorem coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α, ∀ j : J, ∃ b : α,
        b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.coloring_exists_iff G I α

theorem not_coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    ¬ _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α, ∃ j : J, ∀ b : α,
        b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_coloring_exists_iff G I α

theorem colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∃ c : G.Coloring (_root_.Fin k), ∃ a : _root_.Fin k,
        ∀ j : J, ∃ b : _root_.Fin k,
          b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.colorable_iff G I k

theorem not_colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    ¬ (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_colorable_iff G I k

theorem colorable_succ
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).Colorable (k + 1) :=
  _root_.MathFleetColorCover.colorable_succ G I hk hc

theorem chromaticNumber_eq_succ_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.chromaticNumber_eq_succ_iff G I hk hc

theorem cliqueFree_three
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    (hG : G.CliqueFree 3) (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 :=
  _root_.MathFleetColorCover.cliqueFree_three G I hG hI

theorem cliqueFree_three_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) :=
  _root_.MathFleetColorCover.cliqueFree_three_iff G I

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_reverse_guard

theorem decomposition_iso
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    _root_.Nonempty (
      _root_.SimpleGraph.Iso
        (_root_.MathFleetColorCover.extension
          (_root_.MathFleetColorCover.baseAt G a)
          (_root_.MathFleetColorCover.neighborhoodsAt G a)) G) :=
  _root_.MathFleetColorCover.decomposition_iso G a hN

theorem colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    G.Colorable k ↔
      ∃ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∃ b : _root_.Fin k,
          ∀ j : _root_.MathFleetColorCover.CloneAt G a, ∃ d : _root_.Fin k,
            d ≠ b ∧ ∀ x : _root_.MathFleetColorCover.OriginalAt G a,
              x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j → c x ≠ d :=
  _root_.MathFleetColorCover.colorable_at_iff G a hN k

theorem not_colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    ¬ G.Colorable k ↔
      ∀ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∀ b : _root_.Fin k,
          ∃ j : _root_.MathFleetColorCover.CloneAt G a,
            ∀ d : _root_.Fin k, d ≠ b →
              ∃ x : _root_.MathFleetColorCover.OriginalAt G a,
                x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j ∧ c x = d :=
  _root_.MathFleetColorCover.not_colorable_at_iff G a hN k

theorem card_decomposition
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    [_root_.Fintype (_root_.MathFleetColorCover.OriginalAt G a)]
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt G a)] :
    _root_.Fintype.card V =
      _root_.Fintype.card (_root_.MathFleetColorCover.OriginalAt G a) +
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt G a) + 1 :=
  _root_.MathFleetColorCover.card_decomposition G a

theorem base_chromaticNumber_eq_of_vertex_critical
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a))
    {k : _root_.Nat} (hk : 0 < k)
    (hG : ¬ G.Colorable (k + 1))
    (hdelete : (G.induce {x : V | x ≠ a}).Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_vertex_critical
    G a hN hk hG hdelete

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_minimal_guard

theorem deletion_colorable_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    (k : _root_.Nat)
    (htriangle : G.CliqueFree 3)
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable k) :
    (G.induce {x : V | x ≠ a}).Colorable k :=
  _root_.MathFleetColorCover.deletion_colorable_of_order_minimality
    G a k htriangle hsmall

theorem base_chromaticNumber_eq_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_order_minimality
    G a hk htriangle hnot hsmall

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_exact_guard

theorem exists_exact_successor_subgraph
    {n : _root_.Nat}
    (G : _root_.SimpleGraph (_root_.Fin n))
    (k : _root_.Nat) (hk : 1 ≤ k)
    (hnot : ¬ G.Colorable k) :
    ∃ H : _root_.SimpleGraph (_root_.Fin n),
      H ≤ G ∧ H.chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.exists_exact_successor_subgraph G k hk hnot

theorem smaller_colorable_of_exact_order_bound
    (k M : _root_.Nat) (hk : 1 ≤ k)
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = (k : ℕ∞) + 1 → M ≤ n) :
    ∀ n : _root_.Nat, n < M →
      ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 → H.Colorable k :=
  _root_.MathFleetColorCover.smaller_colorable_of_exact_order_bound
    k M hk hbound

theorem base_chromaticNumber_eq_of_exact_order_minimality
    {V : Type u_exact_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1 →
            _root_.Fintype.card V ≤ n) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_exact_order_minimality
    G a hk htriangle hnot hbound

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_literal_guard

theorem base_chromaticNumber_eq_of_literal_minimum
    {V : Type u_literal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      _root_.Fintype.card V =
        _root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_literal_minimum
    G a hk htriangle hnot horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_ng v_ng w_ng

-- Fix the meanings of the three new definitions used in the theorem statements.
example {X : Type u_ng} {A : Type v_ng} (F : _root_.SimpleGraph X)
    (S : A → _root_.Set X) (q : _root_.Nat) :
    _root_.MathFleetColorCover.Covers F S q ↔
      ∀ paint : F.Coloring (_root_.Fin q), ∀ omitted : _root_.Fin q,
        ∃ a : A, ∀ d : _root_.Fin q, d ≠ omitted →
          ∃ x : X, x ∈ S a ∧ paint x = d := Iff.rfl

example {X : Type u_ng} (F : _root_.SimpleGraph X) (q m : _root_.Nat) :
    m ∈ _root_.MathFleetColorCover.coverSizes F q ↔
      ∃ S : _root_.Fin m → _root_.Set X,
        (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q := Iff.rfl

example {X : Type u_ng} (F : _root_.SimpleGraph X) (q : _root_.Nat) :
    _root_.MathFleetColorCover.tau F q =
      _root_.InfSet.sInf (_root_.MathFleetColorCover.coverSizes F q) := rfl

theorem full_neighborhood_cover
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q : _root_.Nat}
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∀ paint : F.Coloring (_root_.Fin q), ∀ omitted : _root_.Fin q,
      ∃ v : X, ∀ d : _root_.Fin q, d ≠ omitted →
        ∃ x : X, x ∈ F.neighborSet v ∧ paint x = d :=
  _root_.MathFleetColorCover.full_neighborhood_cover F hχ

theorem full_neighborhood_extension
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q : _root_.Nat}
    (hq : 0 < q) (hχ : F.chromaticNumber = (q : ℕ∞)) :
    (_root_.MathFleetColorCover.extension F (fun v : X => F.neighborSet v)).chromaticNumber =
      (q : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.full_neighborhood_extension F hq hχ

theorem covers_reindex
    {X : Type u_ng} {A : Type v_ng} {B : Type w_ng} (F : _root_.SimpleGraph X)
    (S : A → _root_.Set X) {q : _root_.Nat} (hS : _root_.MathFleetColorCover.Covers F S q)
    (p : B → A) (hp : _root_.Function.Surjective p) :
    _root_.MathFleetColorCover.Covers F (fun b : B => S (p b)) q :=
  _root_.MathFleetColorCover.covers_reindex F S hS p hp

theorem exists_finite_independent_cover
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.Fintype.card X) → _root_.Set X,
      (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q :=
  _root_.MathFleetColorCover.exists_finite_independent_cover F htri hχ

theorem coverSizes_nonempty
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    (_root_.MathFleetColorCover.coverSizes F q).Nonempty :=
  _root_.MathFleetColorCover.coverSizes_nonempty F htri hχ

theorem tau_attained
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.MathFleetColorCover.tau F q) → _root_.Set X,
      (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q :=
  _root_.MathFleetColorCover.tau_attained F htri hχ

theorem tau_le_of_cover
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q m : _root_.Nat}
    (S : _root_.Fin m → _root_.Set X) (hstab : ∀ j, F.IsIndepSet (S j))
    (hcovers : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.tau F q ≤ m :=
  _root_.MathFleetColorCover.tau_le_of_cover F S hstab hcovers

theorem tau_le_card
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    _root_.MathFleetColorCover.tau F q ≤ _root_.Fintype.card X :=
  _root_.MathFleetColorCover.tau_le_card F htri hχ

end MathFleetColorCoverAudit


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
