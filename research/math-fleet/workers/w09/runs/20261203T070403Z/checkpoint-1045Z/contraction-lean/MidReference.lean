import MidReference12
import MidReference13
import MidReference14
import Infinite11D2To33
import ComponentBox
import Mathlib.Tactic.IntervalCases
namespace MO121687.InfiniteGrid
open MO121687.TopBox MO121687.Full
theorem reference11_all (d : ℕ) (h0 : 2≤d) (h1 : d≤33) :
    certGap 11 d 0 0 12 12 c11_2_33U c11_2_33V = true := by
  interval_cases d
  · exact c11_2_33_d2
  · exact c11_2_33_d3
  · exact c11_2_33_d4
  · exact c11_2_33_d5
  · exact c11_2_33_d6
  · exact c11_2_33_d7
  · exact c11_2_33_d8
  · exact c11_2_33_d9
  · exact c11_2_33_d10
  · exact c11_2_33_d11
  · exact c11_2_33_d12
  · exact c11_2_33_d13
  · exact c11_2_33_d14
  · exact c11_2_33_d15
  · exact c11_2_33_d16
  · exact c11_2_33_d17
  · exact c11_2_33_d18
  · exact c11_2_33_d19
  · exact c11_2_33_d20
  · exact c11_2_33_d21
  · exact c11_2_33_d22
  · exact c11_2_33_d23
  · exact c11_2_33_d24
  · exact c11_2_33_d25
  · exact c11_2_33_d26
  · exact c11_2_33_d27
  · exact c11_2_33_d28
  · exact c11_2_33_d29
  · exact c11_2_33_d30
  · exact c11_2_33_d31
  · exact c11_2_33_d32
  · exact c11_2_33_d33
theorem reference12_all (d : ℕ) (h0 : 2≤d) (h1 : d≤36) :
    certGap 12 d 0 0 13 13 ref12U ref12V = true := by
  interval_cases d
  · exact ref12_d2
  · exact ref12_d3
  · exact ref12_d4
  · exact ref12_d5
  · exact ref12_d6
  · exact ref12_d7
  · exact ref12_d8
  · exact ref12_d9
  · exact ref12_d10
  · exact ref12_d11
  · exact ref12_d12
  · exact ref12_d13
  · exact ref12_d14
  · exact ref12_d15
  · exact ref12_d16
  · exact ref12_d17
  · exact ref12_d18
  · exact ref12_d19
  · exact ref12_d20
  · exact ref12_d21
  · exact ref12_d22
  · exact ref12_d23
  · exact ref12_d24
  · exact ref12_d25
  · exact ref12_d26
  · exact ref12_d27
  · exact ref12_d28
  · exact ref12_d29
  · exact ref12_d30
  · exact ref12_d31
  · exact ref12_d32
  · exact ref12_d33
  · exact ref12_d34
  · exact ref12_d35
  · exact ref12_d36
theorem reference13_all (d : ℕ) (h0 : 2≤d) (h1 : d≤39) :
    certGap 13 d 0 0 14 14 ref13U ref13V = true := by
  interval_cases d
  · exact ref13_d2
  · exact ref13_d3
  · exact ref13_d4
  · exact ref13_d5
  · exact ref13_d6
  · exact ref13_d7
  · exact ref13_d8
  · exact ref13_d9
  · exact ref13_d10
  · exact ref13_d11
  · exact ref13_d12
  · exact ref13_d13
  · exact ref13_d14
  · exact ref13_d15
  · exact ref13_d16
  · exact ref13_d17
  · exact ref13_d18
  · exact ref13_d19
  · exact ref13_d20
  · exact ref13_d21
  · exact ref13_d22
  · exact ref13_d23
  · exact ref13_d24
  · exact ref13_d25
  · exact ref13_d26
  · exact ref13_d27
  · exact ref13_d28
  · exact ref13_d29
  · exact ref13_d30
  · exact ref13_d31
  · exact ref13_d32
  · exact ref13_d33
  · exact ref13_d34
  · exact ref13_d35
  · exact ref13_d36
  · exact ref13_d37
  · exact ref13_d38
  · exact ref13_d39
theorem reference14_all (d : ℕ) (h0 : 2≤d) (h1 : d≤42) :
    certGap 14 d 0 0 15 15 ref14U ref14V = true := by
  interval_cases d
  · exact ref14_d2
  · exact ref14_d3
  · exact ref14_d4
  · exact ref14_d5
  · exact ref14_d6
  · exact ref14_d7
  · exact ref14_d8
  · exact ref14_d9
  · exact ref14_d10
  · exact ref14_d11
  · exact ref14_d12
  · exact ref14_d13
  · exact ref14_d14
  · exact ref14_d15
  · exact ref14_d16
  · exact ref14_d17
  · exact ref14_d18
  · exact ref14_d19
  · exact ref14_d20
  · exact ref14_d21
  · exact ref14_d22
  · exact ref14_d23
  · exact ref14_d24
  · exact ref14_d25
  · exact ref14_d26
  · exact ref14_d27
  · exact ref14_d28
  · exact ref14_d29
  · exact ref14_d30
  · exact ref14_d31
  · exact ref14_d32
  · exact ref14_d33
  · exact ref14_d34
  · exact ref14_d35
  · exact ref14_d36
  · exact ref14_d37
  · exact ref14_d38
  · exact ref14_d39
  · exact ref14_d40
  · exact ref14_d41
  · exact ref14_d42
theorem infinite_11_14 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 11 ≤ g) (hhi : g ≤ 14) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  interval_cases g
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) c11_2_33U_edges c11_2_33V_edges (reference11_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref12U_edges ref12V_edges (reference12_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref13U_edges ref13V_edges (reference13_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref14U_edges ref14V_edges (reference14_all d hd hdeg)
end MO121687.InfiniteGrid
#print axioms MO121687.InfiniteGrid.infinite_11_14
