import AllC90Quartets

example : ∀ {S a b c d : Int}, _root_.ExactTileC90All.Eligible S a b c d →
    ∀ chosen : _root_.ExactTileC90All.Tile → Prop,
      ¬ _root_.ExactTileC90All.DegreeCover (_root_.ExactTileC90All.crossing S a b c d) chosen :=
  @_root_.ExactTileC90All.noEligibleDegreeCover

open ExactTileC90All

example {S a b c d : Int} (chosen : Tile → Prop)
    (odd : S % 2 = 1)
    (parity : ∀ x, x ∈ [a,b,c,d] → x % 2 = 0)
    (openSlots : ∀ x, x ∈ [a,b,c,d] → free [] true x = true ∧ free [] false (S-x) = true)
    (ordered : a < b ∧ b < c ∧ c < d)
    (cancels : neutral S a b c d = true)
    (nonzero : ∀ t, chosen t → t.scale ≠ 0)
    (legal : ∀ t, chosen t → fits (crossing S a b c d) t = true)
    (covers : ∀ outgoing u, free (crossing S a b c d) outgoing u = true →
      ∃ t, chosen t ∧ u ∈ slots t outgoing)
    (disjoint : ∀ x y, chosen x → chosen y → x ≠ y → ∀ outgoing u,
      ¬ (u ∈ slots x outgoing ∧ u ∈ slots y outgoing)) : False :=
  @_root_.ExactTileC90All.noEligibleDegreeCover S a b c d
    ⟨odd, parity, openSlots, ordered, cancels⟩ chosen ⟨nonzero, legal, covers, disjoint⟩

#print axioms _root_.ExactTileC90All.noEligibleDegreeCover
