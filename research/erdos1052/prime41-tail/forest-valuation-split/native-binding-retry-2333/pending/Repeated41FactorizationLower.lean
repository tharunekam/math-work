import Repeated41FactorizationRoots
import Repeated41CoverCutoff
import Repeated41RegisteredResidue
import Repeated41SectorSeeds

/-! Pending source-level composition. See native-retry.json for its exact check status. -/
namespace Repeated41FactorizationLower
open Repeated41FactorizationCover Repeated41ForestSplit

private theorem primeSingleton (F : Factorization) {p : Nat} (hp : F.prime p) :
    [p].Perm (F.factors p) := by
  apply F.unique
  · simp
  · intro q h
    simpa only [List.mem_singleton.mp h] using hp

private theorem primeOccurs (F : Factorization) {p n : Nat} (hp : F.prime p) (hn : n ≠ 0)
    (div : p ∣ n) : p ∈ F.factors n :=
  Repeated41SectorSeeds.factors_subset_of_dvd F hn div p
    ((primeSingleton F hp).mem_iff.mp (List.mem_cons_self ..))

private theorem primeLarge (F : Factorization) {p : Nat} (hp : F.prime p) : 1 < p := by
  have single := primeSingleton F hp
  cases p with
  | zero =>
    have double : [0,2].Perm (F.factors 0) := by
      apply F.unique
      · decide
      · intro q h
        rcases List.mem_cons.mp h with rfl | h
        · exact hp
        · simpa only [List.mem_singleton.mp h] using F.two
    have h := (single.trans double.symm).length_eq
    contradiction
  | succ p =>
    cases p with
    | zero =>
      have empty : ([] : List Nat).Perm (F.factors 1) := F.unique rfl (by intro q h; cases h)
      have h := (single.trans empty.symm).length_eq
      contradiction
    | succ p => omega

private theorem primeOdd (F : Factorization) {p : Nat} (hp : F.prime p) (h : p ≠ 2) :
    p % 2 = 1 := by
  have pos := Nat.lt_trans Nat.zero_lt_one (primeLarge F hp)
  have no : ¬ 2 ∣ p := by
    intro dv
    have mem := primeOccurs F F.two (Nat.ne_of_gt pos) dv
    exact h (List.mem_singleton.mp ((primeSingleton F hp).mem_iff.mpr mem)).symm
  omega

private theorem factorDivides (F : Factorization) {p n : Nat} (hn : n ≠ 0)
    (hp : p ∈ F.factors n) : p ∣ n := by
  have inProduct (L : List Nat) (h : p ∈ L) : p ∣ L.prod := by
    induction L with
    | nil => cases h
    | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | hh
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (ih hh) _
  simpa only [F.prod hn] using inProduct _ hp

private def fixedRow : Nat → List Nat
  | 3 => [2,2]
  | 5 => [2,3]
  | 7 => [2,2,2]
  | 13 => [2,7]
  | 127 => List.replicate 7 2
  | 3301 => [2,13,127]
  | 163 => [2,2,41]
  | 1303 => [2,2,2,163]
  | 3361 => [2,41,41]
  | 8191 => List.replicate 13 2
  | _ => []

private theorem fixedRows : ∀ p ∈ core10,
    (fixedRow p).prod = p+1 ∧ (fixedRow p).count 2 = Repeated41DyadicCutoff.v2 (p+1) ∧
    ∀ q ∈ fixedRow p, q ∈ (2::41::core10) := by
  have cert : core10.all (fun p => decide ((fixedRow p).prod = p+1 ∧
      (fixedRow p).count 2 = Repeated41DyadicCutoff.v2 (p+1) ∧
      (fixedRow p).all (fun q => decide (q ∈ (2::41::core10))) = true)) = true := by decide +kernel
  intro p hp
  obtain ⟨prod,ct,ins⟩ := of_decide_eq_true (List.all_eq_true.mp cert p hp)
  exact ⟨prod,ct,fun q hq => of_decide_eq_true (List.all_eq_true.mp ins q hq)⟩

private theorem knownPermutation (P : List Nat) (nd : P.Nodup)
    (inc : ∀ p ∈ core10, p ∈ P) : ∃ R, P.Perm (core10++R) := by
  let R := P.filter (fun p => decide (p ∉ core10))
  have memR {p : Nat} : p ∈ R ↔ p ∈ P ∧ p ∉ core10 := by simp [R]
  have nr : (core10++R).Nodup := List.nodup_append.mpr
    ⟨by decide, List.Pairwise.filter _ nd, fun _ hp _ hq eq => (memR.mp hq).2 (eq ▸ hp)⟩
  refine ⟨R,List.perm_iff_count.mpr (fun p => ?_)⟩
  rw [nd.count,nr.count]
  have iff' : p ∈ core10++R ↔ p ∈ P := by
    rw [List.mem_append,memR]
    by_cases h : p ∈ core10
    · exact ⟨fun _ => inc p h,fun _ => Or.inl h⟩
    · exact ⟨fun hp => hp.elim (fun hc => False.elim (h hc)) And.left,fun hp => Or.inr ⟨hp,h⟩⟩
  simp only [iff']

private theorem fiveDivides {a : Nat} (ha : a%4=2) : 5 ∣ 2^a+1 := by
  have periodic (k : Nat) : (2^(4*k+2))%5=4 := by
    induction k with
    | zero => decide
    | succ k ih => rw [show 4*(k+1)+2=(4*k+2)+4 by omega,Nat.pow_add,Nat.mul_mod,ih]
  have h := periodic (a/4)
  rw [show 4*(a/4)+2=a by omega] at h
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem descent {p q : Nat} (hp : p%2=1) (hq : q%2=1) (two : 2≤q) (div : q∣p+1) : q<p := by
  obtain ⟨k,hk⟩ := div
  have pos : 2 ≤ k := by
    cases k with
    | zero => simp at hk
    | succ k =>
      cases k with
      | zero => simp at hk; omega
      | succ k => omega
  have double := Nat.mul_le_mul_left q pos
  omega

theorem ten_prime_lower (F : Factorization) {a e : Nat} (P : List Nat) (nd : P.Nodup)
    (prime : ∀ p ∈ P, F.prime p) (exc : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 41)
    (known : ∀ p ∈ core10, p ∈ P) (residue : a%4=2)
    (balance : (2^a+1)*(1+41^e)*num P = 2^(a+1)*41^e*P.prod) : 3642 ≤ a := by
  obtain ⟨_,perm⟩ := knownPermutation P nd known
  have cp (p) (hp : p ∈ core10) : F.prime p := prime p (known p hp)
  have p5 := cp 5 (by decide)
  have no25 := no25_of_balance F p5 P nd prime exc balance
  have apos : 0 < a := by omega
  have positive (p) (hp : p ∈ P) : 0 < p := Nat.lt_trans Nat.zero_lt_one (primeLarge F (prime p hp))
  have height (p) (hp : p ∈ P) (q) (hq : q ∈ ordinaryFactors F (p+1)) : q < p := by
    obtain ⟨factor,ord⟩ := List.mem_filter.mp hq
    have qp := F.primeFactor factor
    have neq : q ≠ 2 := (of_decide_eq_true ord).1
    exact descent (primeOdd F (prime p hp) (exc p hp).1) (primeOdd F qp neq)
      (primeLarge F qp) (factorDivides F (Nat.succ_ne_zero p) factor)
  have twos (p) (hp : p ∈ core10) : (F.factors (p+1)).count 2=Repeated41DyadicCutoff.v2 (p+1) := by
    obtain ⟨prd,ct,ins⟩ := fixedRows p hp
    have rowPrime (q) (hq : q ∈ fixedRow p) : F.prime q := by
      have h := ins q hq
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | core
      · exact F.two
      · exact F.fortyOne
      · exact cp q core
    exact ((F.unique prd rowPrime).count_eq 2).symm.trans ct
  have child (p) (_hp : p ∈ core10) (q) (hq : q ∈ core10) (d : q ∣ p+1) :
      q ∈ ordinaryFactors F (p+1) := List.mem_filter.mpr
    ⟨primeOccurs F (cp q hq) (Nat.succ_ne_zero p) d,decide_eq_true (exc q (known q hq))⟩
  have five : 5 ∈ ordinaryFactors F (2^a+1) := List.mem_filter.mpr
    ⟨primeOccurs F p5 (Nat.succ_ne_zero _) (fiveDivides residue),by decide⟩
  have final := cover_cutoff nd (cover F P prime exc balance) perm positive
    (fun p _ => row F p) height (binary_product F a apos no25) (repeated_product F e)
    (by simpa only [Nat.add_comm 1 (41^e)] using balance) twos five child residue
  exact final.1

theorem registered_lower (F : Factorization) {a e : Nat} (P : List Nat) (nd : P.Nodup)
    (prime : ∀ p ∈ P, F.prime p) (exc : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 41)
    (known : ∀ p ∈ core10, p ∈ P) (residue : a%4=2) (no3 : ¬3 ∣ a)
    (balance : (2^a+1)*(1+41^e)*num P = 2^(a+1)*41^e*P.prod) : 3646 ≤ a :=
  no_three_cutoff (ten_prime_lower F P nd prime exc known residue balance) residue no3

end Repeated41FactorizationLower
#print axioms Repeated41FactorizationLower.ten_prime_lower
#print axioms Repeated41FactorizationLower.registered_lower
