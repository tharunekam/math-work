import EricksonAdjacentCandidate

example : ∀ c m : Nat, 10 < c → 3 ≤ m → 2*m < c → 2*c ≤ 5*m →
    ¬ _root_.OMA.S_opg_exact_colorings_of_graphs.P c m := by
  intro c m hc hm lower upper
  exact @_root_.EricksonAdjacent.avoid_of_strip c m hc hm lower upper

#print axioms EricksonAdjacent.avoid_of_strip
