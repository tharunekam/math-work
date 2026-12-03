namespace Erdos1013NormalizedAudit

-- Each declared type is checked separately against root-qualified definitions and theorem names.
theorem h3_le_card_of_le_chromaticNumber {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (G : _root_.SimpleGraph V) (htri : G.CliqueFree 3) (hchrom : (k : ℕ∞) ≤ G.chromaticNumber) :
    _root_.Erdos1013.h3 k ≤ Fintype.card V :=
  _root_.Erdos1013Normalized.h3_le_card_of_le_chromaticNumber hk G htri hchrom

theorem independent_delete_lower {N j : ℕ} (F : _root_.SimpleGraph (Fin N))
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (A : Finset (Fin N))
    (hstable : F.IsIndepSet (↑A : Set (Fin N))) :
    (j : ℕ∞) ≤ (F.induce (↑(Aᶜ) : Set (Fin N))).chromaticNumber :=
  _root_.Erdos1013Normalized.independent_delete_lower F hchrom A hstable

theorem h3_independent_set_bound {N j : ℕ} (hj : 0 < j) (F : _root_.SimpleGraph (Fin N)) (htri : F.CliqueFree 3)
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (A : Finset (Fin N))
    (hstable : F.IsIndepSet (↑A : Set (Fin N))) :
    _root_.Erdos1013.h3 j + A.card ≤ N :=
  _root_.Erdos1013Normalized.h3_independent_set_bound hj F htri hchrom A hstable

theorem h3_normalized_step : ∀ j : ℕ, 0 < j → (j + 1) * _root_.Erdos1013.h3 j ≤ j * _root_.Erdos1013.h3 (j + 1) :=
  _root_.Erdos1013Normalized.h3_normalized_step

theorem closed_neighborhood_delete_lower {N j : ℕ} (hj : 2 ≤ j) (F : _root_.SimpleGraph (Fin N)) (htri : F.CliqueFree 3)
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (x : Fin N) [Fintype (F.neighborSet x)] :
    (j : ℕ∞) ≤ (F.induce (↑((insert x (F.neighborFinset x))ᶜ) : Set (Fin N))).chromaticNumber :=
  _root_.Erdos1013Normalized.closed_neighborhood_delete_lower hj F htri hchrom x

theorem h3_closed_neighborhood_bound {N j : ℕ} (hj : 2 ≤ j) (F : _root_.SimpleGraph (Fin N)) (htri : F.CliqueFree 3)
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (x : Fin N) [Fintype (F.neighborSet x)] :
    _root_.Erdos1013.h3 j + F.degree x + 1 ≤ N :=
  _root_.Erdos1013Normalized.h3_closed_neighborhood_bound hj F htri hchrom x

theorem proper_induced_colorable (j : ℕ) (F : _root_.SimpleGraph (Fin (_root_.Erdos1013.h3 (j + 1)))) (htri : F.CliqueFree 3)
    (T : Finset (Fin (_root_.Erdos1013.h3 (j + 1)))) (ht : T.card < _root_.Erdos1013.h3 (j + 1)) :
    (F.induce (↑T : Set (Fin (_root_.Erdos1013.h3 (j + 1))))).Colorable j :=
  _root_.Erdos1013Normalized.proper_induced_colorable j F htri T ht

theorem h3_normalized_step_add : ∀ j : ℕ, 2 ≤ j → (j + 1) * _root_.Erdos1013.h3 j + j ≤ j * _root_.Erdos1013.h3 (j + 1) :=
  _root_.Erdos1013Normalized.h3_normalized_step_add

end Erdos1013NormalizedAudit

#print axioms Erdos1013Normalized.h3_le_card_of_le_chromaticNumber
#print axioms Erdos1013Normalized.independent_delete_lower
#print axioms Erdos1013Normalized.h3_independent_set_bound
#print axioms Erdos1013Normalized.h3_normalized_step
#print axioms Erdos1013Normalized.closed_neighborhood_delete_lower
#print axioms Erdos1013Normalized.h3_closed_neighborhood_bound
#print axioms Erdos1013Normalized.proper_induced_colorable
#print axioms Erdos1013Normalized.h3_normalized_step_add
#print axioms Erdos1013NormalizedAudit.h3_le_card_of_le_chromaticNumber
#print axioms Erdos1013NormalizedAudit.independent_delete_lower
#print axioms Erdos1013NormalizedAudit.h3_independent_set_bound
#print axioms Erdos1013NormalizedAudit.h3_normalized_step
#print axioms Erdos1013NormalizedAudit.closed_neighborhood_delete_lower
#print axioms Erdos1013NormalizedAudit.h3_closed_neighborhood_bound
#print axioms Erdos1013NormalizedAudit.proper_induced_colorable
#print axioms Erdos1013NormalizedAudit.h3_normalized_step_add
