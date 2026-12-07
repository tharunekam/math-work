import Mathlib

/-! Conditional scalar implications only, not a proof of physical incidence geometry. -/
namespace MO364725.Resume.EighteenHighCoverage

theorem high_coverage_budget (c e l t A B : ℕ)
    (_rows : c+l+t=14) (_cols : A+B=9) (_coverage : 12≤c)
    (_inc : 16≤e) (_slots : e+2*A≤2*c+2*l) (_cofaces : B≤3*t) :
    c=12 ∧ l=0 ∧ t=2 ∧ (B=5 ∨ B=6) := by omega

theorem five_coface_saturation (e A : ℕ)
    (_a : A=4) (_lo : 16≤e) (_hi : e+2*A≤24) : e=16 := by omega

theorem nine_edges_eight_endpoints (edges endpoints slots : ℕ)
    (_edges : 9≤edges) (_endpoints : endpoints≤8)
    (_inc : 2*edges≤slots) (_cap : slots≤2*endpoints) : False := by omega

theorem one_extra_row_too_few_endpoints (n v : ℕ)
    (_n : n=11) (_v : v≤10) (_mustMeetForced : n≤v) : False := by omega

theorem one_shared_endpoint (i j q : ℕ)
    (_i : i≤3) (_j : j≤2) (_prod : q=i*j) (_union : 12-q=11) :
    i=1 ∧ j=1 := by
  have hq : q=1 := by omega
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with hi|hi|hi|hi <;> rcases hj with hj|hj|hj <;> simp_all

end MO364725.Resume.EighteenHighCoverage
