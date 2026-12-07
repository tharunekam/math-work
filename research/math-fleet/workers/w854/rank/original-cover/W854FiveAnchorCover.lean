import W854OriginalCover
import W844AllEndpoints

/-! Bind the five original prime-count certificates to the first registered interval-cover
criterion. The lower-prefix option also uses the registered forward result for slopes 16 to 19. -/
namespace W854.OriginalCover

def fiveAnchors : Finset (ℕ × ℕ) :=
  {(0,0), (28006150079,1217243858), (204778727327,8190661670),
   (555157672301,21351698638), (11092009835083,382482495196),
   (30110134441897,1003670521508)}

theorem fiveAnchorValues : ∀ a ∈ fiveAnchors, Nat.primeCounting a.1 = a.2 := by
  intro a ha
  obtain ⟨h1,h2,h3,h4,h5⟩ := W844AllEndpoints.exact_counts
  simp only [fiveAnchors, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem original_intervals (k : ℕ) (hk : 0 < k) :
    ∀ b ∈ anchorBlocks k fiveAnchors, admissible k b :=
  anchor_valid hk fiveAnchorValues

theorem original_of_five (remaining : Residual fiveAnchors (fun _ => 1)) :
    OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  apply residual_suffices fiveAnchors fiveAnchorValues (fun _ => 1) _ remaining
  intro k
  refine ⟨∅, ?_, by simp⟩
  intro m hlo hhi
  omega

theorem original_of_five_and_four
    (forward_bound : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1)
    (remaining : Residual fiveAnchors milestone) : OMA.R_OeisA247824_conjecture_2_R1.H2 :=
  residual_suffices fiveAnchors fiveAnchorValues milestone (all_prefixes forward_bound) remaining

end W854.OriginalCover

#print axioms W854.OriginalCover.fiveAnchorValues
#print axioms W854.OriginalCover.original_intervals
#print axioms W854.OriginalCover.original_of_five
#print axioms W854.OriginalCover.original_of_five_and_four
