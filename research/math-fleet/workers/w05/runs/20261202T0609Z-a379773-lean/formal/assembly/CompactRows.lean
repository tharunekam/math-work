import BankCache

namespace A379773.FiniteBank

/-- The cached short-prime table agrees with the unrestricted value on this row. -/
def Row.CachedValid (r : Row) : Prop :=
  r.exponents.length ≤ 34 ∧ Admissible r.exponents ∧
  cachedValueFrom 0 r.exponents = r.amount ∧ score r.exponents = r.benefit

instance (r : Row) : Decidable (Row.CachedValid r) := by
  unfold Row.CachedValid
  infer_instance

theorem Row.valid_of_cached (r : Row) (hc : r.CachedValid) : r.Valid := by
  obtain ⟨hlen,ha,hv,hs⟩ := hc
  exact ⟨ha,(valueFrom_cached 0 _ (by simpa using hlen)).trans hv,hs⟩

end A379773.FiniteBank
