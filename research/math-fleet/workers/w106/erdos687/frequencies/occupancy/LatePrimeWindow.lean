import LatePrime
import LatePrimeCRT

namespace Fleet687.LatePrime
open scoped BigOperators

/-- Sum the excess above a threshold over the actual q lifted windows.
The right side uses only the two adjacent excesses for the old window. -/
theorem prime_window_threshold {q : ℕ} [NeZero q] (hq : q.Prime) (N a t : ℕ)
    (cop : N.Coprime q) (sites : Finset ℕ) (short : ∀ j ∈ sites, j < q) (ht : t < q) :
    let k := (sites.filter fun j => (j + a).Coprime N).card
    (∑ r : ZMod q, excess (sites.filter (fun j => (j + a + r.val * N).Coprime (N * q))).card t) =
      (q - (t + 1)) * excess k t + t * excess k (t + 1) := by
  let S := sites.filter (fun j => (j + a).Coprime N)
  have sub : S ⊆ Finset.range q := fun j hj => Finset.mem_range.mpr (short j (Finset.mem_filter.mp hj).1)
  have hk : S.card ≤ q := by simpa using Finset.card_le_card sub
  exact (prime_window_lift hq N a cop sites short (fun k => excess k t)).trans (lifted_eq q S.card t hk ht)

end Fleet687.LatePrime

#print axioms Fleet687.LatePrime.prime_window_threshold
