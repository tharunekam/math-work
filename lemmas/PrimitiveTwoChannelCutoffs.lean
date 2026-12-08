import lemmas.PrimitiveInertChains
import lemmas.PrimitiveChainTruncation
import lemmas.PrimitiveCrtBudget

/-! The two concrete selector paths, with one fixed valuation witness per
edge. The CRT row and the corresponding modulus estimate use that same witness. -/

namespace PrimitiveSelector
open Truncation

/-- Node zero is 3. The chosen infinite inert sequence follows it. -/
noncomputable def channelPrime (seed : InertPrime) : Nat → Nat :=
  fromThree (fun i => (inertChain seed i).val)

theorem channelEdge (seed : InertPrime) (start : InertPrimeEdge 3 seed.val) (i : Nat) :
    InertPrimeEdge (channelPrime seed i) (channelPrime seed (i+1)) := by
  cases i with
  | zero => exact start
  | succ i => exact chainEdge seed i

theorem channelPrime_prime (seed : InertPrime) (i : Nat) :
    PrimeByDivisors (channelPrime seed i) := by
  cases i with
  | zero =>
    change PrimeByDivisors 3
    refine ⟨by decide, fun d hd => ?_⟩
    have le := Nat.le_of_dvd (by decide : 0 < 3) hd
    have pos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 3)
    by_cases two : d = 2
    · subst d; exact False.elim ((by decide : ¬ 2 ∣ 3) hd)
    · omega
  | succ i => exact (inertChain seed i).property.1

noncomputable def edgeLevel {p q : Nat} (e : InertPrimeEdge p q) : Nat :=
  Classical.choose e.valuation

noncomputable def edgeCofactor {p q : Nat} (e : InertPrimeEdge p q) : Nat :=
  Classical.choose (Classical.choose_spec e.valuation)

theorem fixed_edge_witness {p q : Nat} (e : InertPrimeEdge p q) :
    q.Coprime (edgeCofactor e) ∧ 25^p = 1+q^(2*edgeLevel e+1)*edgeCofactor e ∧
      q^(2*edgeLevel e+2) ≤ 5^(2*p) :=
  Classical.choose_spec (Classical.choose_spec e.valuation)

/-- The positive prime power used as the local CRT modulus on edge i. -/
noncomputable def channelWeight (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (i : Nat) : Nat :=
  channelPrime seed (i+1) ^ (2*edgeLevel (channelEdge seed start i)+2)

/-- All inequalities refer to the same truncation and the same edge moduli. -/
structure ChannelCutoff (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (E t : Nat) : Prop where
  earlier : ∀ j, j ≤ t → primeProduct (channelPrime seed) j ≤ E+3
  crossing : E+3 < primeProduct (channelPrime seed) (t+1)
  length : E+3 < Sun.PrimitiveSelector.chainLcm 3 (segment (channelPrime seed) 1 (t+1))
  penultimate : 3*seed.val*channelPrime seed t ≤ E+3
  modulus : edgeProduct (channelWeight seed start) (t+1) ≤ 5^(4*channelPrime seed t)

theorem exists_channel_cutoff (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (which : seed.val = 7 ∨ seed.val = 31) {E : Nat} (depth : 6250 ≤ E) :
    ∃ t, ChannelCutoff seed start E t := by
  have growth := fun i => (channelEdge seed start i).growth
  have weight := fun i => (fixed_edge_witness (channelEdge seed start i)).2.2
  obtain ⟨t, h₀, h₁, h₂, h₃, h₄⟩ :=
    channel_cutoff (p:=channelPrime seed) (w:=channelWeight seed start)
      (channelPrime_prime seed) growth weight rfl rfl which depth
  exact ⟨t, h₀, h₁, h₂, h₃, h₄⟩

/-- Actual cutoffs for both paths and the strict size bound for the full
modulus, including 8, 9 and the 5-adic digit modulus. -/
theorem two_channel_cutoffs (k E : Nat) (depth : 6250 ≤ E) (budget : 100*(k+1) ≤ E) :
    ∃ t u, ChannelCutoff sevenSeed threeToSeven E t ∧
      ChannelCutoff thirtyOneSeed threeToThirtyOne E u ∧
      72*5^(2*k+1)*edgeProduct (channelWeight sevenSeed threeToSeven) (t+1)*
        edgeProduct (channelWeight thirtyOneSeed threeToThirtyOne) (u+1) < 3^E := by
  obtain ⟨t, h₀⟩ := exists_channel_cutoff sevenSeed threeToSeven (Or.inl rfl) depth
  obtain ⟨u, h₁⟩ := exists_channel_cutoff thirtyOneSeed threeToThirtyOne (Or.inr rfl) depth
  exact ⟨t, u, h₀, h₁,
    crt_budget budget h₀.penultimate h₁.penultimate (combined_modulus k h₀.modulus h₁.modulus)⟩

#print axioms channelEdge
#print axioms channelPrime_prime
#print axioms fixed_edge_witness
#print axioms exists_channel_cutoff
#print axioms two_channel_cutoffs

end PrimitiveSelector
