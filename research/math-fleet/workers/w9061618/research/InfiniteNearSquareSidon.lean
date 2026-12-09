import NearOptimalSidonExtension
import PrimeCRTBlock
import SparseSidonCriterion
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat

/-!
Iterated positive Ruzsa blocks give one Sidon extension with a uniform
fourth-power estimate and cofinal square-root constants approaching 1/√2.
-/

namespace DenseSidon.NearSquareChain
open DenseSidon.Greedy DenseSidon.Sparse DenseSidon.Blocks
open DenseSidon.ExponentialBlock

/-- A prime at Bertrand scale supplies a compatible extension of a full
finite prefix, with its loss measured against the new prime. -/
theorem finite_extension (P : Finset ℕ) (D K : ℕ) (two : 2≤K)
    (old : ∀ x∈P, 0<x ∧ x≤D) (ps : Sidon (fun x => x∈P)) :
    ∃ (p : ℕ) (S : Finset ℕ), K*(D+1)<p ∧ p≤2*(K*(D+1)) ∧
      P⊆S ∧ (∀ x≤D, x∈S ↔ x∈P) ∧
      (∀ x∈S, 0<x ∧ x≤2*p^2) ∧ Sidon (fun x => x∈S) ∧ (K-1)*p≤K*S.card := by
  have pos : 0<K*(D+1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨p,prime,below,above⟩ := Nat.exists_prime_lt_and_le_two_mul _ pos.ne'
  obtain ⟨Q,card,bound,_,sidon⟩ := exists_positive_prime_block p prime
  have card' : Q.card+1=p := by have := prime.two_le; omega
  obtain ⟨S,sub,agree,bounded,ss,many⟩ := extend_by_near_square_block
    P Q D p K two below.le card' old (fun x hx => (bound x hx).2.le) ps sidon
  exact ⟨p,S,below,above,sub,agree,bounded,ss,many⟩

private structure Stage where
  pts : Finset ℕ
  cap : ℕ
  positive : 0<cap
  bound : ∀ x∈pts, 0<x ∧ x≤cap
  sidon : Sidon (fun x => x∈pts)

private noncomputable def primeAt (s : Stage) {K : ℕ} (two : 2≤K) : ℕ :=
  (finite_extension s.pts s.cap K two s.bound s.sidon).choose

private noncomputable def pointsAt (s : Stage) {K : ℕ} (two : 2≤K) : Finset ℕ :=
  (finite_extension s.pts s.cap K two s.bound s.sidon).choose_spec.choose

private theorem spec (s : Stage) {K : ℕ} (two : 2≤K) :
    let p := primeAt s two
    let S := pointsAt s two
    K*(s.cap+1)<p ∧ p≤2*(K*(s.cap+1)) ∧ s.pts⊆S ∧
      (∀ x≤s.cap, x∈S ↔ x∈s.pts) ∧ (∀ x∈S, 0<x ∧ x≤2*p^2) ∧
      Sidon (fun x => x∈S) ∧ (K-1)*p≤K*S.card :=
  (finite_extension s.pts s.cap K two s.bound s.sidon).choose_spec.choose_spec

private noncomputable def next (s : Stage) {K : ℕ} (two : 2≤K) : Stage := by
  obtain ⟨below,_,_,_,bounded,sidon,_⟩ := spec s two
  have pos : 0<primeAt s two := by omega
  exact ⟨pointsAt s two,2*(primeAt s two)^2,by positivity,bounded,sidon⟩

private noncomputable def stages (s : Stage) {K : ℕ} (two : 2≤K) : ℕ → Stage
  | 0 => s
  | n+1 => next (stages s two n) two

private def union (s : Stage) {K : ℕ} (two : 2≤K) (x : ℕ) : Prop :=
  ∃ n, x∈(stages s two n).pts

private theorem step_grows (s : Stage) {K : ℕ} (two : 2≤K) :
    s.cap < (next s two).cap := by
  let p := primeAt s two
  have lo : K*(s.cap+1)<p := (spec s two).1
  have mul := Nat.mul_le_mul_right (s.cap+1) (show 1≤K by omega)
  simp only [Nat.one_mul] at mul
  change s.cap < 2*p^2
  nlinarith [Nat.le_mul_self p]

private theorem cap_ge (s : Stage) {K : ℕ} (two : 2≤K) (n : ℕ) :
    n ≤ (stages s two n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have grow : (stages s two n).cap < (stages s two (n+1)).cap := step_grows _ two
    omega

private theorem persists (s : Stage) {K : ℕ} (two : 2≤K) {n m x : ℕ}
    (h : n≤m) (hx : x∈(stages s two n).pts) : x∈(stages s two m).pts := by
  induction h with
  | refl => exact hx
  | step i ih => exact (spec (stages s two i) two).2.2.1 ih

private theorem union_sidon (s : Stage) {K : ℕ} (two : 2≤K) : Sidon (union s two) := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ eq
  let n := i+j+k+l
  exact (stages s two n).sidon _ _ _ _
    (persists s two (by dsimp [n]; omega) hi) (persists s two (by dsimp [n]; omega) hj)
    (persists s two (by dsimp [n]; omega) hk) (persists s two (by dsimp [n]; omega) hl) eq

private theorem old_prefix (s : Stage) {K : ℕ} (two : 2≤K) {x : ℕ} (hx : x≤s.cap) :
    union s two x ↔ x∈s.pts := by
  have all (n : ℕ) : s.cap≤(stages s two n).cap := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (step_grows _ two).le
  constructor
  · rintro ⟨n,hn⟩
    induction n with
    | zero => exact hn
    | succ n ih =>
      exact ih (((spec (stages s two n) two).2.2.2.1 x (hx.trans (all n))).mp hn)
  · exact fun h => ⟨0,h⟩

private theorem counted (s : Stage) {K : ℕ} (two : 2≤K) (n N : ℕ)
    (fit : (stages s two n).cap≤N) :
    (stages s two n).pts.card≤count (union s two) N := by
  have sub : (stages s two n).pts ⊆ (points (union s two) N).toFinset := by
    intro x hx
    have alive : union s two x := ⟨n,hx⟩
    obtain ⟨pos,small⟩ := (stages s two n).bound x hx
    have le := small.trans fit
    simp [points,Nat.lt_succ_iff,le,pos,alive]
  have unique : (points (union s two) N).Nodup := List.nodup_range.filter _
  simpa only [List.toFinset_card_of_nodup unique,count] using Finset.card_le_card sub
private theorem bracket (D : ℕ → ℕ) (N n : ℕ)
    (lo : D 1≤N) (hi : N<D (n+2)) :
    ∃ k, D (k+1)≤N ∧ N<D (k+2) := by
  induction n with
  | zero => exact ⟨0,lo,hi⟩
  | succ n ih =>
    by_cases prior : N<D (n+2)
    · exact ih prior
    · exact ⟨n+1,Nat.le_of_not_gt prior,hi⟩

private theorem prime_le_twice_size (s : Stage) {K : ℕ} (two : 2≤K) :
    primeAt s two ≤ 2*(pointsAt s two).card := by
  let p := primeAt s two
  let c := (pointsAt s two).card
  have enough : (K-1)*p≤K*c := (spec s two).2.2.2.2.2.2
  have coef : K ≤ 2*(K-1) := by omega
  have lhs := Nat.mul_le_mul_right p coef
  have rhs := Nat.mul_le_mul_left 2 enough
  have cancel : K*p ≤ K*(2*c) := by
    calc
      K*p ≤ (2*(K-1))*p := lhs
      _ = 2*((K-1)*p) := by ring
      _ ≤ 2*(K*c) := rhs
      _ = K*(2*c) := by ring
  exact Nat.le_of_mul_le_mul_left cancel (by omega)

private theorem all_cutoffs (s : Stage) {K : ℕ} (two : 2≤K) (N : ℕ)
    (large : (stages s two 1).cap ≤ N) :
    N≤2048*K^2*(count (union s two) N)^4 := by
  have wide := cap_ge s two (N+2)
  obtain ⟨k,lower,upper⟩ := bracket (fun n => (stages s two n).cap) N N large (by omega)
  let X := stages s two k
  let Y := stages s two (k+1)
  let p := primeAt X two
  let q := primeAt Y two
  let C := count (union s two) N
  have co : Y.cap = 2*p^2 := rfl
  have cu : (stages s two (k+2)).cap = 2*q^2 := rfl
  have pc : p ≤ 2*C := (prime_le_twice_size X two).trans
    (Nat.mul_le_mul_left 2 (counted s two (k+1) N lower))
  have ds : Y.cap ≤ 8*C^2 := calc
    Y.cap = 2*p^2 := co
    _ ≤ 2*(2*C)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left pc 2)
    _ = 8*C^2 := by ring
  have yd := Y.positive
  have part : Y.cap+1≤2*Y.cap := by omega
  have qsmall : q ≤ 32*K*C^2 := calc
    q ≤ 2*(K*(Y.cap+1)) := (spec Y two).2.1
    _ ≤ 2*(K*(2*Y.cap)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K part)
    _ ≤ 2*(K*(2*(8*C^2))) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 ds))
    _ = 32*K*C^2 := by ring
  change N < (stages s two (k+2)).cap at upper
  calc
    N ≤ 2*q^2 := by omega
    _ ≤ 2*(32*K*C^2)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left qsmall 2)
    _ = 2048*K^2*C^4 := by ring

private theorem new_point (s : Stage) {K : ℕ} (two : 2≤K) :
    ∃ x∈(next s two).pts, s.cap<x := by
  let p := primeAt s two
  let c := (pointsAt s two).card
  have lo : K*(s.cap+1)<p := (spec s two).1
  have high : (K-1)*p≤K*c := (spec s two).2.2.2.2.2.2
  have mid : p≤(K-1)*p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1≤K-1 by omega)
  have large : s.cap+1≤c := Nat.le_of_mul_le_mul_left (lo.le.trans (mid.trans high)) (by omega)
  by_contra! absent
  have sub : (next s two).pts ⊆ Finset.Icc 1 s.cap := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨((next s two).bound x hx).1,absent x hx⟩
  have small := Finset.card_le_card sub
  change (pointsAt s two).card ≤ (Finset.Icc 1 s.cap).card at small
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at small
  change s.cap+1≤(pointsAt s two).card at large
  omega

/-- For each fixed K≥2, one extension has a uniform fourth-power bound and
cofinal normalized square-root height at least (K−1)/(K√2). The finite seed
may be specified exactly. -/
theorem seeded_near_square_peaks (P : Finset ℕ) (B K : ℕ)
    (two : 2≤K) (bounded : ∀ x∈P, 0<x ∧ x≤B)
    (ps : Sidon (fun x => x∈P)) :
    ∃ A : ℕ → Prop, (∀ x≤B, A x ↔ x∈P) ∧ Sidon A ∧ (∀ M, ∃ x, M<x ∧ A x) ∧
      (∃ T, ∀ N≥T, N≤2048*K^2*(count A N)^4) ∧
      ∀ M, ∃ N>M, (K-1)^2*N ≤ 2*K^2*(count A N)^2 := by
  let s : Stage := ⟨P,max 1 B,lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _),
    fun x hx => ⟨(bounded x hx).1,(bounded x hx).2.trans (le_max_right _ _)⟩,ps⟩
  refine ⟨union s two,fun x hx => old_prefix s two (hx.trans (le_max_right 1 B)),
    union_sidon s two,?_,⟨(stages s two 1).cap,all_cutoffs s two⟩,?_⟩
  · intro M
    obtain ⟨x,hx,large⟩ := new_point (stages s two M) two
    exact ⟨x,(cap_ge s two M).trans_lt large,M+1,hx⟩
  · intro M
    let X := stages s two M
    let Y := stages s two (M+1)
    let p := primeAt X two
    have co : Y.cap = 2*p^2 := rfl
    have large : M+1≤Y.cap := cap_ge s two (M+1)
    have enough : (K-1)*p ≤ K*count (union s two) Y.cap :=
      ((spec X two).2.2.2.2.2.2).trans (Nat.mul_le_mul_left K (counted s two (M+1) Y.cap le_rfl))
    refine ⟨Y.cap,by omega,?_⟩
    calc
      (K-1)^2*Y.cap = 2*((K-1)*p)^2 := by rw [co]; ring
      _ ≤ 2*(K*count (union s two) Y.cap)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left enough 2)
      _ = _ := by ring


private theorem weight_two (g : ℕ → ℕ) (s : Stage) : 2 ≤ g s.cap + 2 := by omega

private noncomputable def adaptive (s : Stage) (g : ℕ → ℕ) : ℕ → Stage
  | 0 => s
  | n+1 => next (adaptive s g n) (weight_two g _)

private def adaptiveUnion (s : Stage) (g : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ n, x ∈ (adaptive s g n).pts

private theorem adaptive_cap_ge (s : Stage) (g : ℕ → ℕ) (n : ℕ) :
    n ≤ (adaptive s g n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have grow : (adaptive s g n).cap < (adaptive s g (n+1)).cap := step_grows _ (weight_two g _)
    omega

private theorem adaptive_persists (s : Stage) (g : ℕ → ℕ) {n m x : ℕ}
    (h : n≤m) (hx : x∈(adaptive s g n).pts) : x∈(adaptive s g m).pts := by
  induction h with
  | refl => exact hx
  | step i ih => exact (spec (adaptive s g i) (weight_two g _)).2.2.1 ih

private theorem adaptive_sidon (s : Stage) (g : ℕ → ℕ) : Sidon (adaptiveUnion s g) := by
  rintro a b c d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ eq
  let n := i+j+k+l
  exact (adaptive s g n).sidon _ _ _ _
    (adaptive_persists s g (by dsimp [n]; omega) hi) (adaptive_persists s g (by dsimp [n]; omega) hj)
    (adaptive_persists s g (by dsimp [n]; omega) hk) (adaptive_persists s g (by dsimp [n]; omega) hl) eq

private theorem adaptive_prefix (s : Stage) (g : ℕ → ℕ) {x : ℕ} (hx : x≤s.cap) :
    adaptiveUnion s g x ↔ x∈s.pts := by
  have all (n : ℕ) : s.cap≤(adaptive s g n).cap := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (step_grows _ (weight_two g _)).le
  constructor
  · rintro ⟨n,hn⟩
    induction n with
    | zero => exact hn
    | succ n ih =>
      exact ih (((spec (adaptive s g n) (weight_two g _)).2.2.2.1 x (hx.trans (all n))).mp hn)
  · exact fun h => ⟨0,h⟩

private theorem adaptive_counted (s : Stage) (g : ℕ → ℕ) (n N : ℕ)
    (fit : (adaptive s g n).cap≤N) :
    (adaptive s g n).pts.card≤count (adaptiveUnion s g) N := by
  have sub : (adaptive s g n).pts ⊆ (points (adaptiveUnion s g) N).toFinset := by
    intro x hx
    have alive : adaptiveUnion s g x := ⟨n,hx⟩
    obtain ⟨pos,small⟩ := (adaptive s g n).bound x hx
    have le := small.trans fit
    simp [points,Nat.lt_succ_iff,le,pos,alive]
  have unique : (points (adaptiveUnion s g) N).Nodup := List.nodup_range.filter _
  simpa only [List.toFinset_card_of_nodup unique,count] using Finset.card_le_card sub
private theorem adaptive_cutoffs (s : Stage) (g : ℕ → ℕ) (incr : Monotone g) (N : ℕ)
    (large : (adaptive s g 1).cap ≤ N) :
    N≤2048*(g N+2)^2*(count (adaptiveUnion s g) N)^4 := by
  have wide := adaptive_cap_ge s g (N+2)
  obtain ⟨k,lower,upper⟩ := bracket (fun n => (adaptive s g n).cap) N N large (by omega)
  let X := adaptive s g k
  let Y := adaptive s g (k+1)
  let p := primeAt X (weight_two g X)
  let K := g Y.cap + 2
  let q := primeAt Y (weight_two g Y)
  let C := count (adaptiveUnion s g) N
  have co : Y.cap = 2*p^2 := rfl
  have cu : (adaptive s g (k+2)).cap = 2*q^2 := rfl
  have pc : p ≤ 2*C := (prime_le_twice_size X (weight_two g X)).trans
    (Nat.mul_le_mul_left 2 (adaptive_counted s g (k+1) N lower))
  have ds : Y.cap ≤ 8*C^2 := calc
    Y.cap = 2*p^2 := co
    _ ≤ 2*(2*C)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left pc 2)
    _ = 8*C^2 := by ring
  have yd := Y.positive
  have part : Y.cap+1≤2*Y.cap := by omega
  have qsmall : q ≤ 32*K*C^2 := calc
    q ≤ 2*(K*(Y.cap+1)) := (spec Y (weight_two g Y)).2.1
    _ ≤ 2*(K*(2*Y.cap)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K part)
    _ ≤ 2*(K*(2*(8*C^2))) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 ds))
    _ = 32*K*C^2 := by ring
  change N < (adaptive s g (k+2)).cap at upper
  calc
    N ≤ 2*q^2 := by omega
    _ ≤ 2*(32*K*C^2)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left qsmall 2)
    _ = 2048*K^2*C^4 := by ring
    _ ≤ 2048*(g N+2)^2*C^4 := by
      have leK : K ≤ g N+2 := Nat.add_le_add_right (incr lower) 2
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left leK 2))

/-- For any prescribed monotone unbounded growth allowance, a single Sidon
extension realizes peak coefficients arbitrarily close to 1/√2 and obeys
a fourth-power lower counting bound with that allowance at every large cutoff. -/
theorem seeded_adaptive_square_peaks (P : Finset ℕ) (B : ℕ) (g : ℕ → ℕ)
    (incr : Monotone g) (unbounded : ∀ L, ∃ m, L ≤ g m)
    (bounded : ∀ x∈P, 0<x ∧ x≤B) (ps : Sidon (fun x => x∈P)) :
    ∃ A : ℕ → Prop, (∀ x≤B, A x ↔ x∈P) ∧ Sidon A ∧ (∀ M, ∃ x, M<x ∧ A x) ∧
      (∃ T, ∀ N≥T, N≤2048*(g N+2)^2*(count A N)^4) ∧
      ∀ M L : ℕ, ∃ N>M, ∃ K≥L, 2≤K ∧ (K-1)^2*N ≤ 2*K^2*(count A N)^2 := by
  let s : Stage := ⟨P,max 1 B,lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _),
    fun x hx => ⟨(bounded x hx).1,(bounded x hx).2.trans (le_max_right _ _)⟩,ps⟩
  refine ⟨adaptiveUnion s g,fun x hx => adaptive_prefix s g (hx.trans (le_max_right 1 B)),
    adaptive_sidon s g,?_,⟨(adaptive s g 1).cap,adaptive_cutoffs s g incr⟩,?_⟩
  · intro M
    obtain ⟨x,hx,large⟩ := new_point (adaptive s g M) (weight_two g _)
    exact ⟨x,(adaptive_cap_ge s g M).trans_lt large,M+1,hx⟩
  · intro M L
    obtain ⟨m,hm⟩ := unbounded L
    let n := max m M
    let X := adaptive s g n
    let Y := adaptive s g (n+1)
    let K := g X.cap + 2
    let p := primeAt X (weight_two g X)
    have mn : m ≤ X.cap := (le_max_left m M).trans (adaptive_cap_ge s g n)
    have gain : L ≤ K := by
      have h := hm.trans (incr mn)
      dsimp [K]
      omega
    have co : Y.cap = 2*p^2 := rfl
    have large : M < Y.cap := (Nat.lt_succ_of_le (le_max_right m M)).trans_le (adaptive_cap_ge s g (n+1))
    have enough : (K-1)*p ≤ K*count (adaptiveUnion s g) Y.cap :=
      ((spec X (weight_two g X)).2.2.2.2.2.2).trans
        (Nat.mul_le_mul_left K (adaptive_counted s g (n+1) Y.cap le_rfl))
    refine ⟨Y.cap,large,K,gain,weight_two g X,?_⟩
    calc
      (K-1)^2*Y.cap = 2*((K-1)*p)^2 := by rw [co]; ring
      _ ≤ 2*(K*count (adaptiveUnion s g) Y.cap)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left enough 2)
      _ = _ := by ring

end DenseSidon.NearSquareChain

#print axioms DenseSidon.NearSquareChain.finite_extension
#print axioms DenseSidon.NearSquareChain.seeded_near_square_peaks

#print axioms DenseSidon.NearSquareChain.seeded_adaptive_square_peaks
