theorem exact_source_guard (N D D₂ A : ℕ) (hN : 0 < N) (hD : 0 < D)
    (hD₂ : 0 < D₂) (hA : 0 < A)
    (h : ∀ u : ZMod N, ¬ _root_.MO518349.sourceEdge D D₂ A u u) :
    (_root_.MO518349.sourceGraph N D D₂ A h).IsBipartite :=
  _root_.MO518349.source_bipartite N D D₂ A hN hD hD₂ hA h
