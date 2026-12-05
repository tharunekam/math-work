import FormalConjectures.ErdosProblems.«470»

/-!
# Finite exclusion for primitive weird numbers

A weird number has a least weird divisor. A primitive weird number can have
no distinct weird divisor. Together these statements reduce infinitude of
primitive weird numbers to finding a weird witness avoiding each given finite
collection of primitive weird divisors.
-/

namespace W92.FiniteExclusion

open Erdos470

theorem exists_primitiveWeird_dvd {n : ℕ} (hn : n.Weird) :
    ∃ p : ℕ, PrimitiveWeird p ∧ p ∣ n := by
  classical
  have hex : ∃ d : ℕ, d.Weird ∧ d ∣ n := ⟨n, hn, dvd_rfl⟩
  let p := Nat.find hex
  have hp : p.Weird ∧ p ∣ n := Nat.find_spec hex
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2⟩
  intro d hd hw
  obtain ⟨hdp, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact (Nat.find_min hex hlt) ⟨hw, dvd_trans hdp hp.2⟩

theorem weird_divisor_eq_of_primitive {d n : ℕ} (hn : PrimitiveWeird n)
    (hd : d.Weird) (hdn : d ∣ n) : d = n := by
  by_contra hne
  have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn.1.pos hdn) hne
  exact hn.2 d (Nat.mem_properDivisors.mpr ⟨hdn, hlt⟩) hd

theorem avoid_finite_weird_of_infinite (hi : Set.Infinite PrimitiveWeird)
    (F : Finset ℕ) (hF : ∀ f ∈ F, f.Weird) :
    ∃ n : ℕ, PrimitiveWeird n ∧ ∀ f ∈ F, ¬ f ∣ n := by
  obtain ⟨n, hn, hnF⟩ := hi.exists_notMem_finset F
  refine ⟨n, hn, ?_⟩
  intro f hf hfn
  have heq : f = n := weird_divisor_eq_of_primitive hn (hF f hf) hfn
  exact hnF (heq ▸ hf)

theorem infinite_iff_finite_exclusion :
    Set.Infinite PrimitiveWeird ↔
      ∀ F : Finset ℕ, (∀ f ∈ F, PrimitiveWeird f) →
        ∃ n : ℕ, n.Weird ∧ ∀ f ∈ F, ¬ f ∣ n := by
  classical
  constructor
  · intro hi F hF
    obtain ⟨n, hn, havoid⟩ := avoid_finite_weird_of_infinite hi F (fun f hf => (hF f hf).1)
    exact ⟨n, hn.1, havoid⟩
  · intro h hfin
    have hF : ∀ f ∈ hfin.toFinset, PrimitiveWeird f := fun f hf => hfin.mem_toFinset.mp hf
    obtain ⟨n, hn, havoid⟩ := h hfin.toFinset hF
    obtain ⟨p, hp, hpn⟩ := exists_primitiveWeird_dvd hn
    exact havoid p (hfin.mem_toFinset.mpr hp) hpn

end W92.FiniteExclusion
