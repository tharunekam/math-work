import ComponentBox
import TopRef3To5
import TopRef6To9
import TopRef10To10
import Mathlib.Tactic.IntervalCases

namespace MO121687.TopBox
open MO121687.Full

theorem ref_exists_2_10 {g : ℕ} (hlo : 2 ≤ g) (hhi : g ≤ 10) :
    ∃ us vs, RefOK 229 229 114 g (weight us) ∧ RefOK 229 3893 650 g (weight vs) ∧
      checkRef g us vs = true := by
  interval_cases g
  · exact ⟨#[13225,26220,12882],#[3505683,1405300,137150],by decide +kernel,by decide +kernel,checkRef_two⟩
  · exact ⟨refU3,refV3,by decide +kernel,by decide +kernel,checkRef_3⟩
  · exact ⟨refU4,refV4,by decide +kernel,by decide +kernel,checkRef_4⟩
  · exact ⟨refU5,refV5,by decide +kernel,by decide +kernel,checkRef_5⟩
  · exact ⟨refU6,refV6,by decide +kernel,by decide +kernel,checkRef_6⟩
  · exact ⟨refU7,refV7,by decide +kernel,by decide +kernel,checkRef_7⟩
  · exact ⟨refU8,refV8,by decide +kernel,by decide +kernel,checkRef_8⟩
  · exact ⟨refU9,refV9,by decide +kernel,by decide +kernel,checkRef_9⟩
  · exact ⟨refU10,refV10,by decide +kernel,by decide +kernel,checkRef_10⟩

/-- Actual raw-component certificates for every n ≥ 229 and every top size from 2
through 10 in the middle-density q=0 regime. -/
theorem largeN_cert_2_10 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 2 ≤ g) (hhi : g ≤ 10) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  obtain ⟨us,vs,hu,hv,href⟩ := ref_exists_2_10 hlo hhi
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  exact middle_hyper_upper hn hs hmid hdense (by omega) hd hdeg hu hv href

end MO121687.TopBox
