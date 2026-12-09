module
prelude
public import RealSupport
public import Force8191ForestBound
public import Force8191Reduced

@[expose] public section
namespace Force8191Adapter

open Force8191Supply Force8191ForestSupport

/-- The nine fixed primes have been removed from the finite support. The
unique-supplier law and the classification of its leaves bound the full
remaining reciprocal mass. -/
theorem mass_bound {n : ℕ} (s : OutsideData n) (absent : ¬8191 ∣ n) :
    1000000*((outside n).toList.map (fun p => denominator (outside n).toList/(p-1))).sum ≤
      175*denominator (outside n).toList := by
  classical
  let V := (outside n).toList
  have mem (p : ℕ) : p ∈ V ↔ p ∈ outside n := by simp [V]
  have inP {p : ℕ} (hp : p ∈ V) : p ∈ P n :=
    (Finset.mem_sdiff.mp ((mem p).mp hp)).1
  have nd : V.Nodup := by
    dsimp [V]
    exact (outside n).nodup_toList
  apply Force8191ForestBound.mass_bound V nd (fun p hp => s.large p ((mem p).mp hp))
  · exact fun hp => absent (s.ordinary 8191 (inP hp)).2.2.2
  · intro p hp d dpos dlt hzero
    have prime := (s.ordinary p (inP hp)).1
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hzero) with h | h <;> omega
  · exact fun q hq p hp r hr => s.unique_supplier q (inP hq) p (inP hp) r (inP hr)
  · exact fun p hp q hq => s.edge_bound p ((mem p).mp hp) q ((mem q).mp hq)
  · intro p hp leaf
    exact s.leaf_form p ((mem p).mp hp) (fun q hq => leaf q ((mem q).mpr hq))

end Force8191Adapter

namespace Force8191ForestRegistered

open Force8191Supply

theorem outside_residual {n : ℕ} (s : OutsideData n) (absent : ¬8191 ∣ n) :
    999825*Force8191Euler.eulerNum (outside n).toList ≤ 1000000*(outside n).toList.prod := by
  apply Force8191Reduced.residual _ (Force8191Adapter.mass_bound s absent)
  intro p hp
  have h : p ∈ outside n := by simpa using hp
  have := s.large p h
  omega

end Force8191ForestRegistered

#print axioms Force8191ForestRegistered.outside_residual
