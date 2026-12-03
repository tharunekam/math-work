import R1Reduction
import DenseComplete
import TopLargeCert

namespace MO121687.Full

/-- Non-dense, small-top arithmetic. A partial cut is allowed below
40; at and above 40 every top group is covered. -/
def RemainingGrid : Prop :=
  ∀ k g n s : ℕ, 5≤n → k+g=n → (n<40 → 2≤k) → 2≤g → g<40 → s<n →
    baseline n s=0 → 34*(s-1)<31*(n-1) →
    ComponentCertificate k g 0 s (singletons n s)

private theorem zero_of_remaining (remaining : RemainingGrid) (k g n s : ℕ) (hn : 5≤n)
    (hng : k+g=n) (hcut : n<40 → 2≤k) (hg : 2≤g) (hs : s<n) (hq : baseline n s=0) :
    ComponentCertificate k g 0 s (singletons n s) := by
  by_cases hbig : 40≤g
  · exact large_qZero_cert k g n s hng hbig hs hq
  by_cases hdense : 31*(n-1)≤34*(s-1)
  · exact dense_zero_certificate hg (by omega) (by simpa only [hng] using hdense)
  exact remaining k g n s hn hng hcut hg (by omega) hs hq (by omega)

/-- Exact registered root after closing rectangular rounding, baseline-one,
large-top and dense-doubled cases. Remaining hypotheses are concrete
small-top upper-set weights and low-dimensional endpoint coefficients. -/
theorem root_from_remaining (four : EndpointFour)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n) (remaining : RemainingGrid) :
    OMA.R_mo_121687_R1.RootStatement := by
  refine root_from_certificates four ?_ ends ?_
  · intro n hn _ k g s hng hcut hg hs hq
    exact zero_of_remaining remaining k g n s hn hng (fun _=>hcut) hg hs hq
  · intro n hn k g s hng _ hg hs hq
    exact zero_of_remaining remaining k g n s (by omega) hng (by omega) hg hs hq

#print axioms root_from_remaining
end MO121687.Full
