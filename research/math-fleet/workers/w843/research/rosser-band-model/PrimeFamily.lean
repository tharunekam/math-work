import PrimeModuli
import BlockExtension
import BlockSupport

namespace Fleet687.Rosser.HornerBound

open Fleet687.Bonferroni

noncomputable def highFamily (b x : ℕ) (stop : Bool) : Finset (Finset ℕ) :=
  ((retained stop (levelGate 1229) (primeCharge b x) (highPrimes b x) false 0).map List.toFinset).toFinset

private theorem sign_term (v : ℕ → ℝ) (ps : List ℕ) (unique : ps.Nodup) :
    signedWeight v ps = ∏ p ∈ ps.toFinset, -v p := by
  induction ps with
  | nil => simp [signedWeight]
  | cons p ps ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp unique
    simp [signedWeight,List.toFinset_cons,Finset.prod_insert,show p∉ps.toFinset by simpa using out,ih tail]

private theorem total_as_family (v : ℕ → ℝ) (terms : List (List ℕ))
    (distinct : (terms.map List.toFinset).Nodup) (inside : ∀ t∈terms,t.Nodup) :
    totalWeight v terms = familySum (terms.map List.toFinset).toFinset v := by
  induction terms with
  | nil => simp [totalWeight,familySum]
  | cons t ts ih =>
    have fresh := List.nodup_cons.mp distinct
    have notThere : t.toFinset∉(ts.map List.toFinset).toFinset := by simpa using fresh.1
    rw [totalWeight,sign_term v t (inside t (List.mem_cons_self ..)),
      ih fresh.2 (fun a h => inside a (List.mem_cons_of_mem _ h))]
    simp only [List.map_cons,List.toFinset_cons,familySum,Finset.sum_insert notThere]

/-- The computed Rosser polynomial equals the unsigned collection of distinct
subsets evaluated with the Möbius sign coming from the product of negative
prime weights. This applies to reciprocal and site-indicator weights alike. -/
theorem highFamily_value (b x : ℕ) (stop : Bool) (v : ℕ → ℝ) :
    truncated stop (levelGate 1229) (primeCharge b x) v (highPrimes b x) false 0 =
      familySum (highFamily b x stop) v := by
  rw [truncated_eq_retained]
  apply total_as_family
  · exact retained_set_unique _ _ _ _ (highPrimes_nodup b x) _ _
  · intro t ht
    exact (highPrimes_nodup b x).sublist (retained_sublist _ _ _ _ _ _ ht)

private theorem natural_product (ps : List ℕ) (unique : ps.Nodup) :
    (∏ p ∈ ps.toFinset, p) = ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp unique
    simp [List.toFinset_cons,Finset.prod_insert,show p∉ps.toFinset by simpa using out,ih tail]

theorem highFamily_modulus (b x : ℕ) (stop : Bool) {T : Finset ℕ} (hT : T∈highFamily b x stop) :
    T⊆(highPrimes b x).toFinset ∧ (∏ p∈T,p) ≤ 2^(1229*b) := by
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
  have sub := retained_sublist _ _ _ _ _ _ mem
  constructor
  · intro p hp
    exact List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hp))
  · rw [natural_product t ((highPrimes_nodup b x).sublist sub)]
    exact retained_modulus stop mem

theorem highFamily_card (b x : ℕ) (stop : Bool) : (highFamily b x stop).card ≤ 2^(1229*b) := by
  apply prime_support_card_le
  · intro T live p hp
    exact ((mem_highPrimes b x p).mp (List.mem_toFinset.mp ((highFamily_modulus b x stop live).1 hp))).1
  · exact fun T live => (highFamily_modulus b x stop live).2

/-- The high lower sum pairs with the low upper support, and the high upper
sum pairs with the disjoint low extra support. Each union has exactly one
low projection, so every resulting squarefree coefficient stays a unit. -/
theorem mixed_family_value {ι : Type*} [DecidableEq ι] (P Q : Finset ι)
    (F G C E : Finset (Finset ι)) (split : Disjoint P Q) (separate : Disjoint C E)
    (f : ∀ A∈F,A⊆P) (g : ∀ A∈G,A⊆P) (c : ∀ A∈C,A⊆Q) (e : ∀ A∈E,A⊆Q)
    (v : ι → ℝ) :
    familySum (joinFamilies F C ∪ joinFamilies G E) v =
      familySum F v*familySum C v + familySum G v*familySum E v := by
  have different : Disjoint (joinFamilies F C) (joinFamilies G E) := by
    apply Finset.disjoint_left.mpr
    intro T left right
    exact Finset.disjoint_left.mp separate ((mem_joinFamilies_iff split f c).mp left).2.2
      ((mem_joinFamilies_iff split g e).mp right).2.2
  have sum : familySum (joinFamilies F C ∪ joinFamilies G E) v =
      familySum (joinFamilies F C) v + familySum (joinFamilies G E) v :=
    Finset.sum_union different
  rw [sum,familySum_join F C P Q split f c,familySum_join G E P Q split g e]

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.highFamily_value
#print axioms Fleet687.Rosser.HornerBound.highFamily_modulus
#print axioms Fleet687.Rosser.HornerBound.highFamily_card
#print axioms Fleet687.Rosser.HornerBound.mixed_family_value
