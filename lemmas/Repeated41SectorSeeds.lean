module
prelude
public import Repeated41FactorizationCover
public import Repeated41SectorRoots
import Init.RCases
import Init.Omega

/-! Prime-factor seed lists for the five-stripped sector forest. -/
@[expose] public section
namespace Repeated41SectorSeeds

open Repeated41FactorizationCover Repeated41SectorCount Repeated41ForestSplit

private theorem mem_dvd_prod {q : Nat} {L : List Nat} (h : q ∈ L) : q ∣ L.prod := by
  induction L with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | hp
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hp) _

/-- A factor of a nonzero divisor occurs in the prime factor list of the multiple. -/
theorem factors_subset_of_dvd (F : Factorization) {x B : Nat}
    (hB : B ≠ 0) (hx : x ∣ B) : ∀ q ∈ F.factors x, q ∈ F.factors B := by
  obtain ⟨k,hk⟩ := hx
  have xne : x ≠ 0 := by intro h; apply hB; rw [hk,h,Nat.zero_mul]
  have kne : k ≠ 0 := by intro h; apply hB; rw [hk,h,Nat.mul_zero]
  have perm : (F.factors x ++ F.factors k).Perm (F.factors B) := by
    apply F.unique
    · rw [List.prod_append_nat,F.prod xne,F.prod kne,hk]
    · intro q h
      rcases List.mem_append.mp h with qx | qk
      · exact F.primeFactor qx
      · exact F.primeFactor qk
  intro q hq
  exact perm.mem_iff.mp (List.mem_append_left _ hq)

/-- Sector divisibility, nontriviality, and separation produce genuine prime lists. -/
theorem seed_conditions (F : Factorization) (prime_gt_one : ∀ p, F.prime p → 1 < p)
    {ids rootsB : List Nat} {B : Nat} (hB : B ≠ 0)
    (binary : ∀ q ∈ F.factors B, q ∈ rootsB) (val : Nat → Nat)
    (large : ∀ i ∈ ids, 1 < val i) (divides : ∀ i ∈ ids, val i ∣ B)
    (fiveFree : ∀ i ∈ ids, ¬5 ∣ val i)
    (separate : ∀ i ∈ ids, ∀ j ∈ ids, ∀ q, 1 < q → q ∣ val i → q ∣ val j → i = j) :
    (∀ i ∈ ids, ∀ q ∈ F.factors (val i), q ∈ rootsB) ∧
    (∀ i ∈ ids, ∃ q, q ∈ F.factors (val i)) ∧
    (∀ i ∈ ids, ∀ j ∈ ids, ∀ q ∈ F.factors (val i), q ∈ F.factors (val j) → i=j) ∧
    (∀ i ∈ ids, 5 ∉ F.factors (val i)) := by
  have ne (i) (hi : i ∈ ids) : val i ≠ 0 := Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (large i hi))
  have used (i) (hi : i ∈ ids) (q) (hq : q ∈ F.factors (val i)) : q ∣ val i := by
    have h := mem_dvd_prod hq
    rwa [F.prod (ne i hi)] at h
  refine ⟨fun i hi q hq => binary q (factors_subset_of_dvd F hB (divides i hi) q hq),?_,?_,?_⟩
  · intro i hi
    cases h : F.factors (val i) with
    | nil =>
      have e := F.prod (ne i hi)
      rw [h] at e
      exact False.elim (Nat.ne_of_gt (large i hi) e.symm)
    | cons q qs => exact ⟨q,List.mem_cons_self⟩
  · intro i hi j hj q qi qj
    exact separate i hi j hj q (prime_gt_one _ (F.primeFactor qi)) (used i hi q qi) (used j hj q qj)
  · intro i hi h5
    exact fiveFree i hi (used i hi 5 h5)

/-- The rooted count with all seed-list hypotheses supplied by the sector values. -/
theorem rooted_counts_of_factors (F : Factorization)
    (prime_gt_one : ∀ p, F.prime p → 1 < p)
    {P rootsB rootsR : List Nat} {children : Nat → List Nat}
    (nd : P.Nodup) (cover : P.Perm ((rootsB++rootsR)++P.flatMap children))
    (five : 5 ∈ rootsB) (known : ∀ p ∈ core10, p ∈ P)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (decreases : ∀ p ∈ P, ∀ q ∈ children p, q < p)
    (rs : List Nat) (distinct : rs.Nodup) {B : Nat} (hB : B ≠ 0)
    (binary : ∀ q ∈ F.factors B, q ∈ rootsB) (val : Nat → Nat)
    (large : ∀ i ∈ allIds rs, 1 < val i) (divides : ∀ i ∈ allIds rs, val i ∣ B)
    (fiveFree : ∀ i ∈ allIds rs, ¬5 ∣ val i)
    (separate : ∀ i ∈ allIds rs, ∀ j ∈ allIds rs, ∀ q, 1 < q → q ∣ val i → q ∣ val j → i=j) :
    ∃ source : Nat → Supplier,
      (∀ q ∈ rootsB, source q = .binary) ∧ (∀ q ∈ rootsR, source q = .repeated) ∧
      (∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p) ∧
      let seeds := fun i => F.factors (val i)
      let tag := owner P.sum source (rootLabel (allIds rs) seeds)
      (∀ i ∈ allIds rs, ∀ q ∈ seeds i, tag q = some i) ∧
      (∀ i ∈ allIds rs, ∃ q ∈ rootsB, tag q = some i) ∧
      ((allIds rs).filter (touches tag)).length ≤ 4 ∧
      2*rs.length-4 ≤ ((allIds rs).filter (fun i => !(touches tag i))).length ∧
      rs.length-4 ≤ ((noFiveIds rs).filter (fun i => !(touches tag i))).length := by
  obtain ⟨inBinary,inhabited,apart,strip⟩ :=
    seed_conditions F prime_gt_one hB binary val large divides fiveFree separate
  exact rooted_counts nd cover five known coreChild decreases rs distinct
    (fun i => F.factors (val i)) inBinary inhabited apart strip

end Repeated41SectorSeeds
#print axioms Repeated41SectorSeeds.factors_subset_of_dvd
#print axioms Repeated41SectorSeeds.seed_conditions
#print axioms Repeated41SectorSeeds.rooted_counts_of_factors
