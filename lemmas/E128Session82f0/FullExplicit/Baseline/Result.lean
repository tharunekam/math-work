import E128Session82f0.FullExplicit.Baseline.Assembly
import E128Session82f0.FullTransfer

/- Session sess-20261211-2255-82f0. Final four-row interface of the full
alternate-heavy donor certificate. This file becomes accepted only after
every leaf, every branch, the donor endpoint and this interface pass the
strict source-bound kernel gates. It does not assert the registered
16-vertex heavy-core theorem or the full Erdős128 result.
Original donor/map/lift/rounding credit: W9061604/W160/W17/@AmfixXx/@sanchan. -/

set_option autoImplicit false

namespace E128Session82f0.FullExplicit.Baseline.Result

open W160VegaRounding W9061604VegaDonors
open scoped BigOperators

theorem alternateHeavyRow
    (k : Fin 13) (hk : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → active k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 :=
  E128Session82f0.FullTransfer.alternateHeavyRow_of_sparse
    E128Session82f0.FullExplicit.Baseline.Assembly.donor k
    ((E128Session82f0.FullTransfer.alternateHeavyRows k).mpr hk)
    w hw hn hind hheavy support

end E128Session82f0.FullExplicit.Baseline.Result
