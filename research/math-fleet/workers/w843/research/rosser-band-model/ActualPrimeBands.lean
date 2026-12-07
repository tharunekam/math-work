import HornerEnvelope
import PrimeBands

namespace Fleet687.Rosser.HornerBound

/-- The genuine, truncated prime bands. The half-open endpoints make the
charge of every prime independent of a choice of its band. -/
def primeSet (b x j : ℕ) : Finset ℕ :=
  (Finset.Ioc (2^(j*b)) (min x (2^((j+1)*b)))).filter Nat.Prime

noncomputable def primeList (b x j : ℕ) : List ℕ := (primeSet b x j).toList

private theorem separated {b x p j k : ℕ} (left : p∈primeSet b x j)
    (right : p∈primeSet b x k) (lt : j<k) : False := by
  have earlier := (Finset.mem_Ioc.mp (Finset.mem_filter.mp left).1).2.trans (min_le_right _ _)
  have later := (Finset.mem_Ioc.mp (Finset.mem_filter.mp right).1).1
  have exponents : (j+1)*b≤k*b := Nat.mul_le_mul_right b lt
  have levels := Nat.pow_le_pow_right (by decide : 0<2) exponents
  omega

open Classical in
noncomputable def primeCharge (b x p : ℕ) : ℕ :=
  if h : ∃ j, p∈primeSet b x j then (Classical.choose h)+1 else 0

theorem primeCharge_of_mem {b x p j : ℕ} (mem : p∈primeSet b x j) :
    primeCharge b x p=j+1 := by
  have found : ∃ k, p∈primeSet b x k := ⟨j,mem⟩
  rw [primeCharge,dif_pos found]
  have unique : Classical.choose found=j := by
    rcases lt_trichotomy (Classical.choose found) j with below|same|above
    · exact (separated (Classical.choose_spec found) mem below).elim
    · exact same
    · exact (separated mem (Classical.choose_spec found) above).elim
  rw [unique]

/-- Extending reciprocal prime weights by zero at composite numbers supplies
the global positivity condition used by the finite sieve semantics. -/
noncomputable def primeWeight (p : ℕ) : ℝ := if p.Prime then (p:ℝ)⁻¹ else 0

theorem primeWeight_bounds (p : ℕ) : 0≤primeWeight p ∧ primeWeight p<1 := by
  by_cases prime : p.Prime
  · rw [primeWeight,if_pos prime]
    have hp : (1:ℝ)<p := by exact_mod_cast prime.one_lt
    constructor
    · positivity
    · rw [←one_div]
      exact (div_lt_iff₀ (by positivity : (0:ℝ)<p)).mpr (by simpa using hp)
  · simp [primeWeight,prime]

theorem actual_band_valid {b : ℕ} (large : 2500≤b) (x j : ℕ) (jmin : 3≤j) :
    ChargedBand.Valid false (levelGate 1229) (primeCharge b x) primeWeight
      (numericBand 1229 j (primeList b x j)) := by
  classical
  constructor
  · intro p member
    exact primeCharge_of_mem (Finset.mem_toList.mp member)
  · exact Finset.nodup_toList _
  · change (∑ p ∈ (primeSet b x j).toList.toFinset, primeWeight p) ≤ (139:ℝ)/(125*j:ℕ)
    rw [Finset.toList_toFinset]
    have identical : (∑ p ∈ primeSet b x j, primeWeight p) =
        ∑ p ∈ primeSet b x j, (p:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      exact if_pos (Finset.mem_filter.mp hp).2
    rw [identical]
    simpa only [primeSet,Nat.cast_mul,Nat.cast_ofNat] using
      prime_band_mass (b:=b) (j:=j) (X:=min x (2^((j+1)*b))) large (by omega) (min_le_right _ _)
  · change (139:ℝ)/(125*j:ℕ)<1
    have den : (0:ℝ)<(125*j:ℕ) := by positivity
    apply (div_lt_iff₀ den).mpr
    rw [one_mul]
    exact_mod_cast (show 139<125*j by omega)
  · intro p s
    exact original_first_rank 1229 (j+1) s (Nat.succ_pos _) p

private theorem prepended_valid {ι : Type*} (f : ℕ → ChargedBand ι)
    (good : ChargedBand ι → Prop) (js : List ℕ) (hs : ∀ j∈js, good (f j))
    (acc : List (ChargedBand ι)) (ha : ∀ a∈acc, good a) :
    ∀ a∈js.foldl (fun as j => f j :: as) acc, good a := by
  induction js generalizing acc with
  | nil => exact ha
  | cons j js ih =>
    apply ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)) (f j :: acc)
    intro a mem
    rcases List.mem_cons.mp mem with eq|old
    · subst a
      exact hs j (List.mem_cons_self ..)
    · exact ha a old

/-- Both normalized errors on the actual high primes, for unrestricted x
and every sufficiently large integer band width. The sole computational
premise is the fixed, finite identity from the separate ordinary kernel. -/
theorem actual_prime_band_errors {b : ℕ} (large : 2500≤b) (x : ℕ)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    let all := (highBands (primeList b x)).flatMap ChargedBand.primes
    let charge := primeCharge b x
    boundary false (levelGate 1229) charge primeWeight all false 0 /
      remaining primeWeight all ≤ (30358820:ℝ)/33554432 ∧
    boundary true (levelGate 1229) charge primeWeight all false 0 /
      remaining primeWeight all ≤ (25214538:ℝ)/33554432 := by
  refine two_numerical_bounds (primeList b x) (primeCharge b x) primeWeight primeWeight_bounds ?_ numbers
  apply prepended_valid
  · intro j member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact actual_band_valid large x (3+i) (by omega)
  · simp

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.primeCharge_of_mem
#print axioms Fleet687.Rosser.HornerBound.primeWeight_bounds
#print axioms Fleet687.Rosser.HornerBound.actual_band_valid
#print axioms Fleet687.Rosser.HornerBound.actual_prime_band_errors
