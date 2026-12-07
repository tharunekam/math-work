import PrimeFamily
import PrimeDensity
import BlockCanonical

namespace Fleet687.Rosser.HornerBound

open Fleet687.Bonferroni Finset

noncomputable def support (b x : ℕ) (low : SieveState ℕ) : Finset (Finset ℕ) :=
  joinFamilies (highFamily b x false) low.core ∪ joinFamilies (highFamily b x true) low.extra

theorem remaining_as_product (v : ℕ → ℝ) (ps : List ℕ) (unique : ps.Nodup) :
    remaining v ps = ∏ p∈ps.toFinset,(1-v p) := by
  induction ps with
  | nil => simp [remaining]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    simp [remaining,List.toFinset_cons,Finset.prod_insert,show p∉ps.toFinset by simpa using fresh,ih tail]

private theorem eval_support (b x : ℕ) (s : SieveState ℕ) (good : s.Valid)
    (sep : Disjoint (highPrimes b x).toFinset s.carrier) (v : ℕ → ℝ) :
    familySum (support b x s) v =
    truncated false (levelGate 1229) (primeCharge b x) v (highPrimes b x) false 0 * familySum s.core v +
    truncated true (levelGate 1229) (primeCharge b x) v (highPrimes b x) false 0 * familySum s.extra v := by
  rw [highFamily_value,highFamily_value]
  exact mixed_family_value _ _ _ _ _ _ sep good.2.2 (fun _ h => (highFamily_modulus b x false h).1)
    (fun _ h => (highFamily_modulus b x true h).1) good.1 good.2.1 v

/-- On every individual site this one signed squarefree family is a
minorant of the Boolean high-and-low survivor indicator. -/
theorem support_pointwise (b x : ℕ) (s : SieveState ℕ) (good : s.Valid)
    (sep : Disjoint (highPrimes b x).toFinset s.carrier) (v : ℕ → ℝ)
    (unit : ∀ p,0≤v p ∧ v p≤1)
    (sandwich : familySum s.core v + familySum s.extra v ≤ ∏ p∈s.carrier,(1-v p) ∧
      (∏ p∈s.carrier,(1-v p)) ≤ familySum s.core v) :
    familySum (support b x s) v ≤ ∏ p∈(highPrimes b x).toFinset∪s.carrier,(1-v p) := by
  rw [eval_support b x s good sep,Finset.prod_union sep,←remaining_as_product v _ (highPrimes_nodup b x)]
  have pair := truncated_bounds (levelGate 1229) (primeCharge b x) v unit (highPrimes b x)
  have high := remaining_nonneg v (fun p => (unit p).2) (highPrimes b x)
  have low := (Finset.prod_nonneg (fun p (_ : p∈s.carrier) => sub_nonneg.mpr (unit p).2)).trans sandwich.2
  have combined := mixed_lower high pair.1 pair.2 sandwich.1 sandwich.2 low
  linarith only [combined]

/-- For the independent reciprocal model, the same squarefree support keeps
the certified positive density. Its coefficients remain of absolute value one. -/
theorem support_density {b : ℕ} (large : 2500≤b) (x : ℕ) (s : SieveState ℕ)
    (good : s.Valid) (sep : Disjoint (highPrimes b x).toFinset s.carrier)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538))
    (core_nonneg : 0≤familySum s.core primeWeight)
    (extra_nonpos : familySum s.extra primeWeight≤0)
    (relative_gap : -familySum s.extra primeWeight≤familySum s.core primeWeight/32) :
    realQ b x*familySum s.core primeWeight/32 ≤ familySum (support b x s) primeWeight := by
  let C := familySum s.core primeWeight
  let E := familySum s.extra primeWeight
  have loss : C-(C+E)≤C/32 := by dsimp [C,E]; linarith
  have eq := actual_mixed_density large x numbers (l:=C+E) (u:=C) core_nonneg
    (by dsimp [C,E]; linarith) loss
  rw [eval_support b x s good sep]
  change realQ b x*C/32 ≤ side false b x*C+side true b x*E
  linarith only [eq]

theorem support_moduli {b x N : ℕ} (s : SieveState ℕ) (good : s.Valid)
    (sep : Disjoint (highPrimes b x).toFinset s.carrier)
    (low : ∀ T∈s.core∪s.extra,(∏ p∈T,p)≤N) {T : Finset ℕ} (live : T∈support b x s) :
    T⊆(highPrimes b x).toFinset∪s.carrier ∧ (∏ p∈T,p)≤2^(1229*b)*N := by
  have each (stop : Bool) (L : Finset (Finset ℕ)) (inside : ∀ A∈L,A⊆s.carrier)
      (small : ∀ A∈L,(∏ p∈A,p)≤N) (hit : T∈joinFamilies (highFamily b x stop) L) :
      T⊆(highPrimes b x).toFinset∪s.carrier ∧ (∏ p∈T,p)≤2^(1229*b)*N := by
    obtain ⟨⟨A,B⟩,pair,same⟩ := Finset.mem_image.mp hit
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp pair
    change A∪B=T at same
    subst T
    have ah := highFamily_modulus b x stop ha
    have bh := inside B hb
    have distinct := Finset.disjoint_left.mpr (fun p pa pb => Finset.disjoint_left.mp sep (ah.1 pa) (bh pb))
    exact ⟨Finset.union_subset_union ah.1 bh, (Finset.prod_union distinct).le.trans (Nat.mul_le_mul ah.2 (small B hb))⟩
  rcases Finset.mem_union.mp live with lower|upper
  · exact each false s.core good.1 (fun T ht => low T (Finset.mem_union_left _ ht)) lower
  · exact each true s.extra good.2.1 (fun T ht => low T (Finset.mem_union_right _ ht)) upper

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.support_pointwise
#print axioms Fleet687.Rosser.HornerBound.support_density
#print axioms Fleet687.Rosser.HornerBound.support_moduli
