import Common53Successor
import OutsideSuccessorProduct
import OutsideSectorProduct
import OutsideCyclotomicDigit
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The distinct exponent labels forced by a hypothetical sector containing only
primes whose half-successor is a power of 53. -/
namespace OutsideSectorSelection

def RejectsPure (value : ℤ) : Prop :=
  ∀ exps : List ℕ, exps ≠ [] → exps.Nodup → (∀ j ∈ exps, 0 < j) →
    (exps.map (fun j => 2 * (53 : ℤ)^j - 1)).prod ≠ value

/-- A product of distinct primes allows a distinct label for every hypothetical
pure-power half-successor. -/
theorem sector_carrier {C : ℕ} (large : 1 < C) (sq : Squarefree C) (oddC : Odd C)
    (reject : RejectsPure C) :
    ∃ q ∈ C.primeFactors, ∀ j : ℕ, (q+1)/2 ≠ 53^j := by
  classical
  by_contra! no
  have existsLabel (q : ℕ) : ∃ j : ℕ, q ∈ C.primeFactorsList → (q+1)/2 = 53^j := by
    by_cases h : q ∈ C.primeFactorsList
    · obtain ⟨j,hj⟩ := no q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun yes => (h yes).elim⟩
  choose label labels using existsLabel
  have eqn (q : ℕ) (h : q ∈ C.primeFactorsList) : q + 1 = 2 * 53^(label q) := by
    have hp := Nat.prime_of_mem_primeFactorsList h
    have hq := Nat.dvd_of_mem_primeFactors (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h)
    have oddq := hp.odd_of_ne_two (fun e => oddC.not_two_dvd_nat (e ▸ hq))
    obtain ⟨k,hk⟩ := oddq
    have hlabel := labels q h
    omega
  have pos (q : ℕ) (h : q ∈ C.primeFactorsList) : 0 < label q := by
    have hd := eqn q h
    have hp := (Nat.prime_of_mem_primeFactorsList h).two_le
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at hd
    omega
  have distinct := sq.nodup_primeFactorsList.map_on (f := label)
    (fun x hx y hy he => by have ex := eqn x hx; have ey := eqn y hy; rw [he] at ex; omega)
  have allpos : ∀ j ∈ C.primeFactorsList.map label, 0 < j := by
    intro j mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact pos q hq
  have nonempty : C.primeFactorsList.map label ≠ [] := by
    simpa only [ne_eq, List.map_eq_nil_iff, Nat.primeFactorsList_eq_nil] using
      (by omega : ¬ (C=0 ∨ C=1))
  apply reject _ nonempty distinct allpos
  rw [List.map_map]
  conv_rhs => rw [← Nat.prod_primeFactorsList (by omega : C ≠ 0), Nat.cast_list_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  change 2 * (53 : ℤ) ^ label p - 1 = p
  have hd : (p : ℤ)+1 = 2*(53:ℤ)^label p := by exact_mod_cast eqn p hp
  omega

/-- A squarefree product of sectors forces distinct carrier primes. -/
theorem disjoint_carriers {D : Finset ℕ} {C q : ℕ → ℕ}
    (sq : Squarefree (∏ d ∈ D, C d))
    (inside : ∀ d ∈ D, q d ∈ (C d).primeFactors) : Set.InjOn q D := by
  intro d hd e he same
  by_contra ne
  have prime := Nat.prime_of_mem_primeFactors (inside d hd)
  have d1 := Nat.dvd_of_mem_primeFactors (inside d hd)
  have d2 : q d ∣ C e := same ▸ Nat.dvd_of_mem_primeFactors (inside e he)
  have pair : C d*C e ∣ ∏ d ∈ D, C d := by
    rw [← Finset.prod_pair ne]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
  exact Nat.squarefree_iff_prime_squarefree.mp sq (q d) prime ((Nat.mul_dvd_mul d1 d2).trans pair)

/-- An even cyclotomic factor excludes every product of pure half-successors. -/
theorem reject_cyclotomic
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    RejectsPure ((Polynomial.cyclotomic (2*d) ℤ).eval ((53:ℤ)^e)) := by
  obtain ⟨b,hb,c,v,hc,eqn⟩ := OutsideCyclotomicDigit.eval_first_digit hd he (53:ℤ)
  rw [eqn]
  intro exps ne nd pos
  exact OutsideSuccessorProduct.distinct_exponent_obstruction 53 (by decide) exps ne nd pos b hb c v hc

/-- Choose one distinct, non-pure half-successor carrier in every cyclotomic sector. -/
theorem choose_carriers {e t : ℕ} (epos : 0 < e) (oddT : Odd t)
    (Rodd : Odd (((53^e)^t+1)/2 : ℕ)) (Rsq : Squarefree (((53^e)^t+1)/2 : ℕ))
    (common : RejectsPure ((((53^e+1)/2 : ℕ) : ℤ)))
    :
    ∃ Q : ↥t.divisors → ℕ, Function.Injective Q ∧
      ∀ i, (Q i).Prime ∧ Q i ∣ ((53^e)^t+1)/2 ∧ ∀ j : ℕ, (Q i+1)/2 ≠ 53^j := by
  classical
  let X : ℕ := 53^e
  let C : ℕ → ℕ := OutsideSectorProduct.sector X
  have big : 3 ≤ X := Nat.le_trans (by decide : 3 ≤ 53^1)
    (Nat.pow_le_pow_right (by decide : 0 < 53) epos)
  have prod : (∏ d ∈ t.divisors, C d) = (X^t+1)/2 :=
    OutsideSectorProduct.sector_product (by omega) ((by decide : Odd (53 : ℕ)).pow) oddT
  have divides (d : ℕ) (hd : d ∈ t.divisors) : C d ∣ (X^t+1)/2 := by
    rw [← prod]
    exact Finset.dvd_prod_of_mem C hd
  have any (d : ℕ) : ∃ q, d ∈ t.divisors → q ∈ (C d).primeFactors ∧
      ∀ j : ℕ, (q+1)/2 ≠ 53^j := by
    by_cases hd : d ∈ t.divisors
    · have pos := Nat.pos_of_mem_divisors hd
      have rc : RejectsPure (C d) := by
        by_cases h : d=1
        · simpa only [C, OutsideSectorProduct.sector, if_pos h, X] using common
        · rw [show C d = OutsideSectorProduct.raw X d from if_neg h,
              OutsideSectorProduct.raw_int (by omega : 1 < X)]
          simpa only [X,Nat.cast_pow,Nat.cast_ofNat] using reject_cyclotomic pos epos
      obtain ⟨q,hq,hgood⟩ := sector_carrier (OutsideSectorProduct.one_lt_sector big pos)
        (Rsq.squarefree_of_dvd (divides d hd)) (Rodd.of_dvd_nat (divides d hd)) rc
      exact ⟨q, fun _ => ⟨hq,hgood⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose Q good using any
  have inj := disjoint_carriers (by rwa [prod] : Squarefree (∏ d ∈ t.divisors, C d))
    (fun d hd => (good d hd).1)
  refine ⟨fun i => Q i.val, fun i j h => Subtype.ext (inj i.property j.property h), ?_⟩
  intro i
  obtain ⟨inside,nonpower⟩ := good i.val i.property
  exact ⟨Nat.prime_of_mem_primeFactors inside,
    (Nat.dvd_of_mem_primeFactors inside).trans (divides i.val i.property), nonpower⟩

/-- The peer-verified common and cyclotomic obstructions give all carriers without
additional assumptions on either type of sector. -/
theorem choose_carriers_complete {e t : ℕ} (epos : 0 < e) (oddT : Odd t)
    (Rodd : Odd (((53^e)^t+1)/2 : ℕ)) (Rsq : Squarefree (((53^e)^t+1)/2 : ℕ)) :
    ∃ Q : ↥t.divisors → ℕ, Function.Injective Q ∧
      ∀ i, (Q i).Prime ∧ Q i ∣ ((53^e)^t+1)/2 ∧ ∀ j : ℕ, (Q i+1)/2 ≠ 53^j := by
  apply choose_carriers epos oddT Rodd Rsq
  intro exps _ _ pos equal
  apply Common53Successor.common_component_obstruction_int e epos exps pos
  rw [equal]
  have odd : Odd (53^e : ℕ) := (by decide : Odd (53:ℕ)).pow
  obtain ⟨k,hk⟩ := odd
  exact_mod_cast (by omega : 2*((53^e+1)/2)=53^e+1)

#print axioms choose_carriers_complete
#print axioms sector_carrier
#print axioms disjoint_carriers
#print axioms reject_cyclotomic
#print axioms choose_carriers
end OutsideSectorSelection
