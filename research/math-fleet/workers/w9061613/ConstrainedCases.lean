import SixCertificates

open OMA.S_oeis_a214294
namespace PentominoHoleExclusions

abbrev BoardHoles (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) :=
  (Finset.range n) ×ˢ (Finset.range n) \ F.biUnion id

def cornerCount (n : ℕ) (holes : Finset (ℕ × ℕ)) (s t : Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin 81 =>
    (if s then n-1-p.val/9 else p.val/9, if t then n-1-p.val%9 else p.val%9)
      ∈ holes)).card

/-- The two certified physical premises are retained even by the small-board
certificates, so no elementary corner lower bound has to be proved twice. -/
def ConstrainedExcluded (n h : ℕ) : Prop :=
  ∀ F, IsPacking n F → (BoardHoles n F).card=h →
    (∀ s t, 2 ≤ cornerCount n (BoardHoles n F) s t) →
    (18 ≤ n → ∃ s t, cornerCount n (BoardHoles n F) s t=2) → False

theorem combine_constrained
    (small9 : ∀ n ∈ ([17,18,22,23,27,28] : List ℕ), ConstrainedExcluded n 9)
    (large9 : ∀ n ≥ 30, ConstrainedExcluded n 9)
    (small10 : ∀ n ∈ ([20,25,30,35,40,45] : List ℕ), ConstrainedExcluded n 10)
    (large10 : ∀ n ≥ 50, ConstrainedExcluded n 10)
    (small11 : ∀ n ∈ ([19,21,24,26,29,31,34,36,39,41,44,46,49,51,54,56,59,61,64,66] :
      List ℕ), ConstrainedExcluded n 11)
    (large11 : ∀ n ≥ 68, ConstrainedExcluded n 11) : OMA.R_oeis_a214294_R2.H2 := by
  intro n hn F pack count each tight
  have ar : (BoardHoles n F).card + 5*F.card = n^2 := area pack
  rcases count with h | h | h
  · change (BoardHoles n F).card = 9 at h
    by_cases b : n < 30
    · rw [h] at ar
      exact small9 n (nine_small_sides n F.card hn b ar) F pack h each tight
    · exact large9 n (by omega) F pack h each tight
  · change (BoardHoles n F).card = 10 at h
    by_cases b : n < 50
    · rw [h] at ar
      exact small10 n (ten_small_sides n F.card hn b ar) F pack h each tight
    · exact large10 n (by omega) F pack h each tight
  · change (BoardHoles n F).card = 11 at h
    by_cases b : n < 68
    · rw [h] at ar
      exact small11 n (eleven_small_sides n F.card hn b ar) F pack h each tight
    · exact large11 n (by omega) F pack h each tight

end PentominoHoleExclusions

#print axioms PentominoHoleExclusions.combine_constrained
