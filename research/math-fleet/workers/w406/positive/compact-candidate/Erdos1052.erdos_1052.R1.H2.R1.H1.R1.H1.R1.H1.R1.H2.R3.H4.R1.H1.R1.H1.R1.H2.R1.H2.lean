import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! A stable insertion sort with structural recursion for proof-by-reduction.
The Boolean comparison controls only the order. Permutation and membership
hold for every Boolean comparison, including a comparison on child keys. -/
namespace MathFleet.W406.ProofSort

def insert (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insert le x ys

def sort (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insert le x (sort le xs)

theorem insert_perm (le : α → α → Bool) (x : α) (xs : List α) :
    (insert le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    cases h : le x y with
    | false =>
      simpa only [insert, h, Bool.false_eq_true, if_false] using
        (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    | true => simp [insert, h]

theorem sort_perm (le : α → α → Bool) (xs : List α) : (sort le xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    exact (insert_perm le x (sort le xs)).trans (List.Perm.cons x ih)

@[simp] theorem mem_sort {le : α → α → Bool} {xs : List α} {x : α} :
    x ∈ sort le xs ↔ x ∈ xs := (sort_perm le xs).mem_iff

end MathFleet.W406.ProofSort

/- Positive-row arithmetic for the 19 → 31 → 43 continuation. TheBarLab
supplied the registered bounds; W114 constructed the prices and exact
certificate. The doubling check follows W114's PositiveArithmetic. -/
namespace MathFleet.W406.PositiveNat

structure Prices where
  cutoff : Nat
  horizon : Nat
  exponent : Nat
  denominator : Nat
  rateNum : Nat
  numerators : List Nat

abbrev Child := Nat × Nat × Nat × List Nat

def exponentAt (z : Nat) : Nat :=
  cond (Nat.ble z 127) 7
    (cond (Nat.ble z 8191) 13
      (cond (Nat.ble z 131071) 17
        (cond (Nat.ble z 524287) 19
          (cond (Nat.ble z 2147483647) 31 (cond (Nat.ble z 2305843009213693951) 61 89)))))

def chargeRun (comp : Nat → Bool) (z H M a : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, v =>
    let q := v-1
    if H < q then true
    else if 2*M ≤ a*(q-1) then true
    else if z ≤ q ∧ comp q = false then false
    else chargeRun comp z H M a fuel (2*v)

structure Selection where
  product : Nat
  charge : Nat
  used : Bool

def selections (cap : Nat) : List (Nat × Nat) → List Selection
  | [] => [⟨1,0,false⟩]
  | (x,a) :: xs =>
    let rest := selections cap xs
    rest ++ rest.filterMap fun t =>
      if x*t.product ≤ cap then some ⟨x*t.product,a+t.charge,true⟩ else none

/-- Clear positive denominators in the registered strict budget. -/
def budget (c D K : Nat) (p : Prices) : Bool :=
  let t := max 2097153 (min p.horizon (6*p.cutoff-1))
  let v := 3*(2^p.exponent-2)
  let m := p.denominator
  let w := 2^100
  let numerator := (v+8*t)*m + (c*p.rateNum+p.numerators.sum)*t*v
  let denominator := t*v*m
  decide (numerator*(2*K)*w + D*denominator*w + denominator*(2*K) < denominator*(2*K)*w)

def check (comp : Nat → Bool) (b c D : Nat) (xs : List Nat) (p : Prices) : Bool :=
  let z := p.cutoff
  let H := p.horizon
  let m := p.denominator
  let K := 3^(c+1)*xs.prod
  decide (xs.Nodup ∧ xs.length=p.numerators.length ∧ 0<m ∧ 2≤p.exponent ∧ 2≤H ∧ D≤2*K ∧
    44≤z ∧ p.exponent=exponentAt z ∧ 2*m≤p.rateNum*(H-1)) &&
  xs.all (fun f => decide (0<f)) &&
  p.numerators.all (fun a => decide (2*m≤a*(H-1))) &&
  budget c D K p &&
  let lim := max (z-1) H
  let labels := xs.zip p.numerators
  let ss := selections (lim+1) labels
  (List.range (c+2)).all (fun j => ss.all fun t =>
    let q := 2*3^j*t.product-1
    if 1≤j ∧ min (b+1) z≤q ∧ q≤lim ∧ q%2097152=1 then comp q else true) &&
  let ss := selections (H+1) labels
  (List.range (c+1)).all fun j => ss.all fun t =>
    if j=0 ∧ t.used=false then true
    else chargeRun comp z H m (j*p.rateNum+t.charge) ((H+1).log2+1) (2*(3^j*t.product))

/-- Product plus unused factors, as in W114's PositiveSelections. -/
def choices (cap : Nat) : List Nat → List (Nat × List Nat)
  | [] => [(1, [])]
  | x :: xs =>
    let rest := choices cap xs
    rest.map (fun a => (a.1, x :: a.2)) ++
      rest.filterMap (fun a => if x*a.1 ≤ cap then some (x*a.1, a.2) else none)

def children (comp : Nat → Bool) (b c D : Nat) (xs : List Nat) (z : Nat) : List Child :=
  let pairs := choices (z+1) xs
  let out := (List.range ((z+1).log2+1)).flatMap fun k =>
    if k = 0 then [] else (List.range (c+1)).flatMap fun j =>
      pairs.filterMap fun a =>
        let y := 2^k * 3^j * a.1 - 1
        if b < y ∧ y < z ∧ y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 ∧ comp y = false then
          some (y, c-j, D*2^k, ProofSort.sort Nat.ble (y :: a.2))
        else none
  ProofSort.sort (fun u v => Nat.ble u.1 v.1) out

end MathFleet.W406.PositiveNat

/- The local certificate relation from TheBarLab's merged reduction #94062,
with the initial state left as a parameter. -/
open Finset

namespace MathFleet.W114

def HasWitness (level lower remainingThree scale : ℕ) (primes : Finset ℕ) : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W level lower remainingThree scale primes ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

theorem target_iff_hasWitness :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 ↔
      HasWitness 46 43 2 16777216 {13, 19, 31, 43} := Iff.rfl

end MathFleet.W114

/- A finite derivation of the local rule gives the existential witness in #94062.
   The arithmetic and the list of outgoing edges can be checked independently.
   The bound and edge formulas below are the canonical ones of @TheBarLab. -/
open Finset

namespace MathFleet.W114

abbrev Family := ℕ → ℕ → ℕ → Finset ℕ → Prop

structure State where
  lower : ℕ
  threes : ℕ
  scale : ℕ
  factors : Finset ℕ
  deriving DecidableEq

def candidate (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k * 3^j * (∏ f ∈ U, f) - 1

def Bounds (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ) (rate : ℚ) : Prop :=
  let K := 3^(c+1)*(∏ f ∈ X, f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=candidate 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=candidate k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100

def Edges (F : Family) (b c D : ℕ) (X : Finset ℕ) (z : ℕ) : Prop :=
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=candidate k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   F y (c-j.val) (D*2^k.val) (insert y (X \ U))

def Row (F : Family) (b c D : ℕ) (X : Finset ℕ) : Prop :=
  2 * (3^(c+1) * (∏ f ∈ X, f)) ≤ D ∨
  ∃ z H e : ℕ, ∃ cost : ℕ → ℚ, ∃ rate : ℚ,
    Bounds b c D X z H e cost rate ∧ Edges F b c D X z

def Derives : ℕ → Family
  | 0 => fun _ _ _ _ => False
  | l + 1 => Row (Derives l)

theorem derives_hasWitness {l b c D : ℕ} {X : Finset ℕ}
    (h : Derives l b c D X) : HasWitness l b c D X := by
  refine ⟨Derives, h, ?_, ?_⟩
  · intro b c D X hzero
    exact hzero
  · intro l b c D X hrow
    change Row (Derives l) b c D X at hrow
    rcases hrow with terminal | ⟨z, H, e, cost, rate, bounds, edges⟩
    · exact Or.inl terminal
    · obtain ⟨he, hH, hD, hr, hc, hm, hx, hq, hbudget⟩ := bounds
      exact Or.inr ⟨z, H, e, cost, rate, he, hH, hD, hr, hc, hm, hx, hq, hbudget, edges⟩

theorem derive_terminal {l b c D : ℕ} {X : Finset ℕ}
    (h : 2 * (3^(c+1) * (∏ f ∈ X, f)) ≤ D) : Derives (l+1) b c D X :=
  Or.inl h

theorem derive_row {l b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (bounds : Bounds b c D X z H e cost rate)
    (rows : Finset State)
    (edges : Edges (fun b' c' D' X' => (State.mk b' c' D' X') ∈ rows) b c D X z)
    (child : ∀ s ∈ rows, Derives l s.lower s.threes s.scale s.factors) :
    Derives (l+1) b c D X := by
  refine Or.inr ⟨z, H, e, cost, rate, bounds, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hb hz hp hbad
  exact child _ (edges k j U hU hk hb hz hp hbad)

end MathFleet.W114

/- Product bounds for pruning the subset enumeration in the 43-case certificate. -/

open Finset

namespace MathFleet.W114

/-- Enumerate small products while constructing the subsets. -/
def smallSubsets (cap : ℕ) : List ℕ → Finset (Finset ℕ)
  | [] => {∅}
  | p :: ps =>
    let rest := smallSubsets cap ps
    rest ∪ (rest.image (insert p)).filter (fun U => (∏ f ∈ U, f) ≤ cap)

theorem smallSubsets_complete (cap : ℕ) (xs : List ℕ)
    (positive : ∀ p ∈ xs, 0 < p) {U : Finset ℕ}
    (hU : U ∈ xs.toFinset.powerset) (hcap : (∏ f ∈ U, f) ≤ cap) :
    U ∈ smallSubsets cap xs := by
  induction xs generalizing U with
  | nil => simpa [smallSubsets] using hU
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => positive q (by simp [hq])
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.mem_union] at hU
    change U ∈ smallSubsets cap ps ∪ _
    apply Finset.mem_union.mpr
    rcases hU with hU | hU
    · exact Or.inl (ih hps hU hcap)
    · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      apply Or.inr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨V, ih hps hV ?_, rfl⟩, hcap⟩
      refine le_trans ?_ hcap
      by_cases hp : p ∈ V
      · simp [hp]
      · rw [Finset.prod_insert hp]
        have hp1 : 1 ≤ p := positive p (by simp)
        simpa using Nat.mul_le_mul_right (∏ f ∈ V, f) hp1

theorem product_le_candidate_succ (k j : ℕ) (U : Finset ℕ) :
    (∏ f ∈ U, f) ≤ candidate k j U + 1 := by
  have hm : 1 ≤ 2^k * 3^j := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^k * 3^j)
  have h : (∏ f ∈ U, f) ≤ (2^k * 3^j) * (∏ f ∈ U, f) := by
    simpa using Nat.mul_le_mul_right (∏ f ∈ U, f) hm
  unfold candidate
  omega

theorem subset_of_candidate_le {xs : List ℕ} (positive : ∀ p ∈ xs, 0 < p)
    {U : Finset ℕ} (hU : U ∈ xs.toFinset.powerset) {k j H : ℕ}
    (h : candidate k j U ≤ H) : U ∈ smallSubsets (H+1) xs :=
  smallSubsets_complete _ _ positive hU
    (le_trans (product_le_candidate_succ _ _ _) (Nat.succ_le_succ h))

end MathFleet.W114

/- An induction on fuel converts a canonical witness into a finite derivation. -/

namespace MathFleet.W114

/-- A witness for the canonical rule yields a finite derivation at each of its states. -/
theorem hasWitness_derives {l b c D : ℕ} {X : Finset ℕ}
    (h : HasWitness l b c D X) : Derives l b c D X := by
  obtain ⟨W, root, zero, step⟩ := h
  suffices all : ∀ l b c D X, W l b c D X → Derives l b c D X from all _ _ _ _ _ root
  intro l
  induction l with
  | zero =>
    intro b c D X hw
    exact (zero b c D X hw).elim
  | succ l ih =>
    intro b c D X hw
    rcases step l b c D X hw with ht | ⟨z, H, e, cost, rate, he, hH, hD, hr, hc, hm, hx, hq, hbudget, edges⟩
    · exact Or.inl ht
    · refine Or.inr ⟨z, H, e, cost, rate, ⟨he, hH, hD, hr, hc, hm, hx, hq, hbudget⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hb hz hp hbad
      exact ih _ _ _ _ (edges k j U hU hk hb hz hp hbad)

end MathFleet.W114

/- SPDX-License-Identifier: Apache-2.0
Adapted from Julian Ibarz (@julianibarz), open-math-agents PR 172928, commit
89d6f683a622607ed3135d634b886070138c0233, Git blob ef22b1ea181f9362817a8bc9376345bd7408981a.
The original references below are retained. This adaptation exposes the generic
certificate interface and derives the W114 local recurrence for any c = 0 root.
-/

/- References:
- Parent reduction and exact H2 statement (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.lean
- Fermat little theorem (Pierre de Fermat, 1640), via Mathlib ZMod.pow_card_sub_one_eq_one, https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/Basic.html#ZMod.pow_card_sub_one_eq_one
- Kernel-friendly Nat.gcd primorial and 8-bit modular exponentiation pattern adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H4.lean
-/

/- Fast pruned verified certificate checker with greedy cost reconstruction for Erdos 1052 H2. -/

namespace MathFleet.W114.ZeroThree

open Finset

private def primList : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

private def PRIM : ℕ :=
  62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445

private def P100 : ℕ :=
  1267650600228229401496703205376

private def BOUND128 : ℕ :=
  340282366920938463463374607431768211456

private def MGREEDY : ℕ :=
  18446744073709551616

private def M2GREEDY : ℕ :=
  36893488147419103232

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 m
  | Nat.succ f, b, e =>
    cond (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (powMod m f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m)

private def isCompSlow (q : ℕ) : Bool :=
  cond (Nat.blt 1 q)
    (or (and (Nat.blt 499 q) (not (Nat.beq (Nat.gcd q PRIM) 1)))
      (and (Nat.blt q BOUND128)
        (and (or (Nat.ble q 499) (Nat.blt 249001 q))
        (or (and (Nat.blt 2 q) (not (Nat.beq (powMod q 16 2 (Nat.sub q 1)) 1)))
          (and (Nat.blt 3 q) (not (Nat.beq (powMod q 16 3 (Nat.sub q 1)) 1)))))))
    true

private def smallComp (q : ℕ) : Bool :=
  and (Nat.blt 13 q)
    (or (Nat.beq (Nat.mod q 3) 0)
    (or (Nat.beq (Nat.mod q 5) 0)
    (or (Nat.beq (Nat.mod q 7) 0)
    (or (Nat.beq (Nat.mod q 11) 0) (Nat.beq (Nat.mod q 13) 0)))))

/- Empirical hints only. A positive answer requires a proper gcd or the sound slow test.
   Missing a Bloom bit merely retains an additional potential prime. -/
private def w47FactorBins : Array ℕ := #[
    0x1,0xc35d6388de54bf9a5ec1074fb65d90a5fd,0x71de5149069f94857ed50c89c2312ab2572cdee22718987bdb,0x19150e3ac574bafef51b4f2350a4af,0x10ec177cf052f0d1c4aa8f1b,0xe3b8c0c49bd03705ba56505633768a55be4b66c43,0x2a0383b23260cd493f664518a97858df9bb530624b28315,0x15ae1a940e58ad514c987dcafa663f711ccb1bfe36a93,
    0x18cc566d031dafa1,0x7c5a1a80f3df4cb63fdd6ef80a54ae7236d372edb16e3,0x18945a095fc196724c99cb4e3,0x2547714febcc58f35a0525a7234851a4a06742b7aa395b,0x1225ddbaee5bd54ea814350b2a3423f,0x95ad7e014cbc0d45af23d5c284e3f,0x1d90994d24368a2ade5ec98011e3cb101df25fbd,0x9d50f2aa3b04f6f7a1e06ec62b61,
    0x206bb63ec5a732e62765377fb60a6824af7197cecb5760520e242a62f,0x62169123760f5426a5fc3a99d9cad5289decb5e244e88fcb65a9,0x484083da9789b8f8d27a4b7d952bc56e0cb97b5,0x1c52012d9a95ef4031457c1e451343daef,0x122ddaab0a77bb9a8feda16332b5e6b3112886baae25fa3,0xc42cf18bb861ab27085bf44e12afd2c001,0x28c816cf17395e347610ba22e40558804b,0x1c70bd5fc99abe42521d7894408c0dc266a596d7f1510a2520d7261ca55cfe303485,
    0x8d9c31af3f7973031aec34432e6ef400e1227f279ac0dd,0x9bdc32ef5fc0cade4074a01df763301f50e810ceb,0xff52fbe1802239087ff05aaf1b241d091bdd,0x2907d02405aa00c8d62f14eaeab7717b815bcd62233b4560e359,0x4856240cc02287e139fdbfd76e6681,0x1103cff116a028b00b1b870a94864718378667b,0x4b3cfe7274b247e1570f029838477,0x86859ec8f2f9c962c9d1ad3a2188751354e47f445,
    0x34e9ef95ed4f857e7f5e3bdfdd0a11ac3df601af81f86145,0x785fafdb025896c8d2756229790ab,0x56c0fb77ada8902627000c8fdfb5,0x38a10ea569014c9e6e617917692773aa819dbaf,0x17f1f5cc23adb76e4ec61a8b0866b3de7e051cfaaa47,0xbeb589a09815b67d2123060a13a3de310a8986967e10343a12bd9,0xfb078aeb336252bddc7e373132de7feee9afce5821a4a9dfe981df46e54971,0xca9ae8410403ea3b1eafd7199f02e4dcf3aba946df4a9fe151,
    0x446b7613b9d157f95ffd9,0x1bf0fe996f685a214e3dcff3989fe72564453c995ff,0x1b8c4ef4b9b05f4bcad82e72d814cec5788605b8268923ab7,0x23ae8836fe5bd95634d4a38d705dbab3a3,0x1ed140cb6da0a0883754849a86fd035bb9fc2844806c71586286d11f26eeb3,0x29e23212c1f0a2070dcc5f01bc015,0x36fd4e0eacdb82ad6d268403663842286d9,0x600117f3e1b97c67e227c1f6ef013575,
    0xb125d4ed188a4989f5eef66d,0x65eb2957a5d06fbc7705ca967,0xfc227478e97ff88a2300f7108200130a1c48bb,0x86ed3ba2955e7e9b343e12fc35db,0x38020b7b4f03f513e411ff8c2460cdb6eab87c49257cb0bf325e539a77382a770ef9cf,0x26189d93be476a7465f239020f4c471f,0x78588a9ae176e7412474acc303,0x8e0609729a8d4547efc57e974b1640d93a1a32f,
    0x51a069d88c3c9b0bcdeda3f0d361ac623613023f2e0ff9b59f,0x12301645b748131e355aac894caca2b,0x1e74086250132c84137d7bada1cd88c92cc2ce0c9cb0836747ac6585,0x1eb52d9eaa17c4763a8f055a252af535150b2a8f,0x8be4cf478c7a13adfbe45a679bd21ea981e018de3983,0x214469af4905ecc91531ffb5e971be3cfe56d53d272db7,0xb3155327a5fa8b39cd7c2eaeaa89,0x10e8f87a7f53fc7fde5c6efa3b8d1831a6f25cd37,
    0x31f8f02a8ab8613aa84884df,0xec045db6bc980ef28ad2f,0x1167a048ebf0ea88e51b433f88e56e9f79fc5cf0563,0x1344d34602576bf137f56d86536b0cdf9cbbf,0x213c115bbe8a137e59e2cc0b373f9ce6675c3,0x381cd38e6b43ee31d8a430987c4c68467dc7627,0x2bedacb8571e9e06bb66522ade1460138b27b3,0xa6f48ab04d7d2ef551e2696d56ee7c4bc9,
    0xa13067a7726a73a131a2b31,0x274ec1de1fc51ab059fbe26859b04caff467074ffb1bdf7,0x284d04320f36eba8e82b50ebf4cc24b7d1078aef9d7f0cd5,0x6c32f0e0e1a0cf9ea7d7b47961fd8745ed,0x163627c6da8cdbbc7cfb8aee6baf8ac6ef1b63,0x262bed68915a829765,0x1d9df09f7cbab26f74ee2e95167,0xb7e1f6e5c5ae8deffa69f6d36bd56cb3a8a03b8678a57b,
    0xd14e6abd21348c40a29d3d9dd4fad8bfc70f,0x11afefe8cb3ba094cbbe8a19a8735,0x3efdab98716f99dc79b633a42264fcb687cd9b,0x2dbc94bb6169e51bcde3fe114b73f84e083f2e872c416f,0x1c4a304ab0ee455c0f297aa9a679177afa2c7,0x1d4bd7d9b50fdae539d9ac08fe5,0x56f31481f25cb2ad1f5f3b7551294152c3d55ba61be3e5891c47ac29285efd0593a3,0x1b4b085b616e5c9a0d6c4caf865bbb55c7edb747f95edfd86d0365481e3,
    0x21020412ce6361a1178063be2c0be823496effb2f3c0ee3,0x208c875ad8b08eb32968a5d2751b4d6bfe558f4d190ad0ed2f1739692e587d973c4a8f,0x2227e456ecdf34a1eea5915e40b92b56b9f1041d55ba513,0x26459f2b7328a2929e218eb9bfc5bfdc9189adb8841,0x3e696a8a8fb203825961d3dd9ffd798903f5,0x2286d3eedea76367da8d2b5ddbe324e780cd,0xbf56d08d308868979c66e2938644ba3,0x4d9dab428f1d71e6e7695633cb9e45ba4d,
    0xc27dab6eb731764cc1195f1ef074c6d20cf3415da52388511a7,0x5ac8045a62cf20092f82e3acc79dec411117bf,0x2b14c709f70edf1ac7dd854bf24f65,0xe92758f8f246e0542aa26d39ce188488229f949850f5fb7,0x22c8e4f47d3c24af93edb0c805ad82dd60f98c5,0x8c3e943e3c7e034b024da8fb5caa6ca2f87f,0x332b5e800cf3ba9746635fc0ca35b81ce37d759279b550aaf,0x157f006d3ee9418fe17025b93c9,
    0x54fc6a879c634c9a80686a73d06e346f,0x15c6e639cb5b9b47c9eda254cfbb4a10725c31f,0x6c9091c611365,0x3d9b08f7bc057ce462f66dd328de5e02f2c3d19e6a0a8b,0x3b02a6e265a0b73e27e037a8151ff3465d,0x1b2a0fa48e5ea892f9758e28b00ac48378d9aed14a5b,0x422add5d802b6385f241fb79,0x189d1f467f9e36541,
    0x1a9c487ce11bc5e0f271b931d90d7a6caf3,0x5ca39d86b285532d6e52669cea31c8fcc6d41b6fa3707b,0x212c399242e739768186ea3b223b8513975,0xafbd276ebb2abc4e0a29504399f77c9e1e1602578ec17,0x2b1e956b73e9823db6741e99,0xbf6a2669c29886e410404a21b16ce23d,0x4066a431e4db7e2f5,0x158d25430da799b982c98405e4afc0d28bfa3844b,
    0x5d843f11ca6264accb2d5f1cfc4113dadb750104bcbb,0x618ca238ddabb3679a8a09ca5,0x17e8b1e8a682f553240533ad7d86e58c3edddc27996fc803d,0x18ae8f7503be0c7c15e0c9be9b40d41d4e7655,0x30cd9d326ce0d28396cceb2c7bb52482fccb62bbe6d317cff,0x67e898a2a89012de086b46d6b33588367,0x33736b7948fcd513e554add8cf,0x9bca98968ce666f4d415ea1469ae2b6a66e2a5ebd,
    0x56df1c175c77551990049,0x7ff65e0a3b8281481e1ffcbc23d28f,0x2ec774e796e711af9ff2d3a95e24d5bf1f0017b1cbb4da3e873,0x321debd3ab4467aacffc49623f6eb7df,0x157da952e03be0000982ce577d1bd83f8933b50acdcdb,0x98ceb5f19face966c87c8f1b36202441d84e5,0x55eecdb2d7d6acba9e33dabac0a1f9806ddd2d93,0x14e34c79670f8b5836a1bd9fd946f9,
    0x4096fb24b66a61e205fae1,0xc7da7448648dafb7a8e6fcd0ed6f93017c9b,0x158269663355cd5432ac817e0a7443556a068b,0x89cdcc4dff925a599a2faf9,0x1429b7cdcc6a1c51f,0x269504e072ca759,0x97db9d42f53361196fa055c8f6d119d9f12537,0x600fa41c3bd9e789dc04000d54e008c2452f739570ea26c63,
    0x17426f2297d1c0949d2268253f7a218690d675,0xe25eea044de8b6734f53541389721b1,0x106d03fe5f6726fea35af65,0x2275739c5412cbb51c9e93ddbf8f252c0b03,0x499722d0392bad894249a52b19052d52ec8d51,0xf7f323ebb4fd2a22b91d88085b,0xe9d9fdcf5aacef681a1f26e6480a57e81e4c4ade77,0x8a1c5b392883f0e2ff1f67eae0bbc5,
    0x1b2910e4ab0aa9a12affc39,0xbed8a2cf0789aa5371491cfc69bb4b9d62ae231655464eec159a65,0x190f9a541b4b0a29a19b533016c5106ef,0x5f6d7ea4bb3c1247ad814060f,0x12304b2f391c21cf40a9ac623926e77ebb5879baad142e5,0x12e54188fcd846918b087053807a19ad1,0x9a20f260f70e2dfca25392038faaaa75e284e0b,0x522fd80c82d6f9f5d97e53b41b,
    0x13ac4dbf8d1fd3139a39fa2ce37ec293765,0x753f5740c2d6ff21673b2ab18f772159,0xf4e47a733168c8e814d,0x3a8158d2ce34b885a843ed7bff175d14268a9adf,0x8dc71a0a83d77e0bca985cf94334568cd9e0849c88f5257c83d,0x6516c717681502fd93d2095efdbb2f2e68282d,0x12e1fdf7c746819fe43e346c2b00bb9df75699d5ef0d0fab3,0x4050e1c7be0a9a5cf2bd8b19e97714b92fffe3d58137,
    0x16389e175db74c342f03ccb096038fb18b9f35dd1b7ef30a91,0x27bf26f4edc660a05bc4de65eb26b1e25,0x9fc360ae2cb20e0be282face6f655ff8e9,0x2af1321407f1c47ca10a72729d784bb233e2d234ff,0x54409409fa66738733481a8c88a9efbb6846e1d4b99,0x616ac2243aee9a5711c3e43d4bac65ff9cf5d,0x507a76122846e60c4fd263531816318a9,0x309d21049db345b15a635b302263f93f1a835,
    0x25130062f99c98e4fb36ba8e0fa89d9,0x855b13fe5ee4ff21de5b09dec49,0x48378c7eebef02b2eff50b64c3a322f43,0xeda718d1c82977,0x51a250c58f786e37984f0cc363a1e4751493d,0x17a03928419690773f6f3aaa4bbd6b,0x1230103a6bdb59e3cacbe368be88bd855f1348c59ff84df77,0x1993285de6e7e37efbe1eedcfa4b4844c3,
    0x1fcd36b730d124e25e83078ae442918caa68f7519ed434864782b16b,0x4f4be34607989e32977f48deb6dcf84b5b,0x124cb274d08203aa3092e3d8d,0x3098d710313656cebec6a4bf4be7df2ca77ad,0x55ee68d1baa0f6b20c2df6ef7cb97adaa0019540b7b1ae81eb,0x2253774781dc4d632564ec97e4eec06ded2f,0x174fe38e86b9e40e5e87,0x26bd0df6fb26092a810ab76e574e91dd,
    0x1349537e756c33a6671d31447c5a6bb,0xb196feed90e6470ae3cf59f34e5fbe9d89741e521201296a88639d9,0xc07e65b162bc87d4cefc9a0ecf15558f8b23e7cad8cb608b5,0x8f4cb170bf21859ea4195250afae1,0x75b38e81b7f34c05fddce7c310e18ca3851,0x18a81b5e165f94027b41a41db7b3b,0xbcfaf2b7de1d08f36c6a911d7205e8e38741f5,0x2a535548da418cace7e6e55823b9d677ba3160f4e7c3,
    0x15ff4b4ccb6f15867a87c68731f5adaf0797f1,0x6a905124b88d713268fcdd7f822b331,0x90502326ff6bccd05f,0x24f51d374af54d882044e839aa1,0x3f4e00b0c70d6739457e910972e846d27d3a772b519,0x6ac7d8a047d18e7c5490137a02e5eecb81b,0xaf5d76720f3b75afee0857c9d4a87445c37b48926dd7d4dee1db,0x25b3593b8ce9,
    0x74f317f7fe04264efc724e86293597,0xbd9d8796c98ec5,0x62355e6b1ffd9ccb117e1,0x1bc027d60d26ecf740ceaedf80d9535e146466b85,0x3a85778dbbb20abe82542c614a89db6c9d9f21,0x1940eb30d27e639945a18b98778206eb5551cc42e44a24befb0d,0x1a9a8b441d501d1046de7f889469,0x25cbc1332de7988a6ae7a1a82652d,
    0x21c77f02312ab7c46c12b0d61c8280d01b,0x27ec0107b6349d88bf91156011773cd03ce827e8f10869c124b,0x3dd8603c7cf6f3875019d0ac8f4abb95,0x20106685978c5b8456fcf5a76c6b36bd3569b87914ebb1381b1c1195373c43,0x12287969663e144d36741b781b916f38ecf9b88861317,0x1635003e782260f22d52be31fc811de529f12f1,0x6e4cd68c7a67f08857aa33efdeaceaafc9,0x30552c6dca6dce0949842df164f75727f660b,
    0x4ccde67a0d26054391fbdb279d75391094df,0x6fe285ab1319be3f325ea6878929549,0x1d1294b7f0368733b6e7b9e9a3eb94331fd8af920488064f,0x4e38adc53915bf93cd16ed5592513ad28895f4dbef1ff51cd,0x35d2d855be6802b221e443ce9df78273c4f,0x12f4851fe86ec410e1b2a3db8772e96d5ab6823cb17,0x6359c61db83ec4e73f31840bc035b6acc125a8091d012b,0x1009ddfeec1e5cf81ad72ddbabf2ed142d8cb3e3b583f734e6b,
    0x10648a0f4ff2f10224b14af58a3f5951b1,0x385014432185c80829,0x123b309c33c53bf3dc90bf19edd676276cc972a6f,0x690518178e823e57d8c642aa16a15b,0x8fd847a998f5dc340e0c9be5c862b,0x6f5336e8409de99a2c635c67fab,0x146869845bacde4032b7befc9fc0e38431,0x11941944ccfa49357eafa3ea686b42a583101d7,
    0x1ab5d1b6bd811d00f518cfb66c4510c72f9f0fc221,0x40d36e7db8ad2e2f14b39f1a645cb0d4a79e93c8b8821c998ef973ac7,0xaf6b59af0ecd329366851245dceafa419,0x6abe746571903db8f8a5e6c7b6f4f0ef7a0c3a45033123e666e38d9d9,0x7a4801de2e48260eb32abeb1e058f62492d9,0x1015812eab5820e95aeebc33c23884b9782d97,0x12450daf321cf79d46c32a43b14f86e76433e55f258e5,0x5fa67e2073dfc2fffdf9a5b4d772a7249011641d007,
    0x64a5de41f357dc9e632ede439943eed866e167322d1772e143,0x2d85e3b687359ae53fa079bd2a95c37a2672ae282f,0x1]

private def w47BloomA : Array ℕ := #[
    0xb6285b9ba3d6b948f9f35f9008c9196,0xe29d503adf1ee8243a85db6cef489df7,0x71cd3ae0429c50806b4fa51d3c08a050,0x3505f4b49cc800bc30d939f5ba0038ba,0x3f140c012e834ca50693de2d16e3c010,0xa88b521caa04ac1c9f8d85989d646288,0x876aa98616810deac8e4d6292b80de4a,0x1424008e6c153f148edafd030a80f5a7,
    0x8b3be996b88f551c9370cc3252fe2cd1,0x8295744c792adaf47b6c167fc09927af,0x22893bbd72448c63c60f6b3ee2a67216,0xde63d0418c1a9414c44235f00d61c3b,0x1fd7aba5b02713975416fa0fe0b84582,0x477d001a1cd6f713b5f77996143a3bf,0xdd89b7898c03a44ea65ac049b311541e,0xa5092b5c91a26adaad57642401107103,
    0xb080711848d65e23882761456f0cd8d7,0x807e1995195255c804811680c3af2b28,0x50ad193400e6e869336b5547c0181fc5,0x117e154de282375610cab0888f022684,0x548aac145a210cba63ec80e5399830bf,0x84d51c18ff1b024497dc61098396023,0x28827fed96eddeb4ccf6cf06b490a887,0xe804f07a6c01c1888454e122a391a66,
    0x8631aa905070d241b975abf024956b40,0x2291fed6fb279a2abe4060f9018a56ea,0xe137c95727bfa163400085fe2ac95315,0xc1a100bf2121ce07147743cba7a0b744,0x1430512dc294c6161b518926212024cf,0xce7539fc16a0a7273ab059d90411fed8,0x518453ed09d64f041ef2c0fa1570a861,0x87793b4745a839c0fd8c61dd55ee17fd,
    0x1cb5a21858a0ed426cf6d191d1b64618,0x28e038272f3e23d85641ed2a94889ecc,0x61665e03676a916810831d605982f81c,0xea1a8111978599f0b472a0434caa703,0xe5f7beb054592460f942f3df00801a02,0x1c041c30059547212c1e8049593dc20,0x546a1b8bfb3e973157ca9e2c3295556e,0xb67b0fc2e6e1c2b374564fb52f9b9d65,
    0x42097cf12e9d1900c05304d877091430,0x184a0c6a927d8769c85e9581adba8db6,0x36a75896b819a0f92d02ed19551418a,0x22ae664303b5d90428a24f0514aa3233,0x3ffb3785cc502202847a66338b767696,0x3c74472e35bd21d9dd8a1c1b69fc13,0x7c012ed0b054cd689368b345c14a668d,0x5c74da035a6a5160951ade613cb01eb,
    0x40a460b650debad6341dabfc4221510d,0x80f37a03c1ad2b8bc9c4d32efa8ec595,0x45b9819c78d4a50ae679795105c5e2ff,0x214142cce4a9fc4c2d7f689494889006,0xf64c1fe8bbde6bc3fda28a7a83ce8c75,0x20ee8d1f16d3d969a20a9cc02c620612,0xaa9c362b0a4c99900dedc31bc149376e,0x5083125353c629e0d85944e91c61fd34,
    0xb74723ed0c4203528c931ecac35ea58a,0xdae5d12bae66f51189774968dcc99855,0xc0d33db6463868ca52654c8b047ee3b0,0xcdc98d74d30f85b5beb24f419e76867b,0x921083af9dcae6bc0c8d20d503114e0b,0x93b75891be87d31a848415b612f97054,0x4f1cfbc69bf94c317112287755265a46,0x4acaf554dd82f795c48ac82e4360b061,
    0x54c25469a06e49bc4604a6ded068156e,0x164e555e75fd5ecfb101b25e0a990900,0x1b3ca37bee358a260c64c3f57d3ba380,0x4e596415361d4c27691c2355ea194430,0xb6c0b8a0f14f08ac5a79ac8458f889b4,0x622c85dab8e73a09c70a4157c929c1c3,0x5572288b4d111c78295ab21515a53cda,0xc0a404cf511c7c18f056016807500475,
    0x685645d8bc15f2571cd3d5a84788f98a,0x63076d26a1f42c558f56edc9621f9ee4,0x18193d2eb2b4addd1662ced3c63a7eb6,0x8289283f0c9a06e3ead1068bc44d5790,0xf906fce7823b73a6ce92cdf86192d381,0xfe4ac5579ea8020817a6a23c9a67d60e,0xd8440663bd347b1e7e33eebc8723731c,0x68e079c8039410eee0642726dfa87ce,
    0xa40afd963bd893e1354f769e8d0842ad,0xbb8cb424d5e8068850d1889800f225d,0xca22e86eb22a5e5d4ca44ec660b04496,0xe9147a255420fd44fc418ddc38521d0,0xaf7d568cba9a873019a4e387657317fa,0xa2e4c6a12a02262317580d10d9ee086c,0x6dedc4640fc0e02aa48844f31aa29b28,0xe3ba551004404951e42e6292600902b0,
    0x21880d406b1445dd1896815c3434f950,0x5f20828a826b208a8660202d04b3d540,0x73a0afca1da0a0244967681ab92d8c3e,0x600059a70692a020688a9baa900b897c,0x8c2b28a6c0b836f12c2c52249329833,0x14249b22e0feedc279a80c1cb1551578,0x10c51ec3760c5894c6475de5d72a94a6,0x44eefef2fd941ca045e394416125835d,
    0x7a4c200316d8b10aba609880c0835200,0xc86e4291c99796aec2d47404a2a084b6,0xce37ace6dce08215952e8807f243a965,0xb7237122b726b7c09827fac0311ef577,0xc9c8164ac152b3814d6934dce7231bb3,0x9ece684326a49623d61e43c50dca4c48,0x603860aeb94042dd9c8eb8c0fe5c64c7,0x43cbe63caddc8bdc01a548fb0f917dd,
    0x7fa134c42f121180d6859ca8a0a58582,0x2248cb79a5bb67bff2c494869ca46a6a,0x463a7031bfb896278b51a305b68f556f,0x6c99d4b23a62e1bbdd0a566cb0827a68,0x56d031552dacdc139f592a9c29903448,0x1e43e1a094f07786d9e6655cdf791144,0x64cac7206040868bfa05c1a2443936ba,0xca0074035edd1fb52ad67fe5520af9e0,
    0xd3f8c42ea330ac1198812cb0a1a1d204,0x592f3f7341286434021b00b542908da7,0xea48600f457c4a85c1c264e1826944c3,0x386f56872e0b21a5389e122350e942b2,0x7977eaf176986e47577e7c4fe129956c,0x7fa60a06b08e408cce72ed266c12801d,0x919a79d406c00b6038e01727e0ea3c0e,0xea3062499734510a80958b5c492c327c,
    0x96e0a36889c3c2564c4aaadac437ed4,0x19afd784314e946c8e640b68608cc149,0xd20957d4441a47c98fa4300d6048bcb1,0x870d0177cd6a6b6ec1b7936b4525a376,0x8462934b66b9d8733e46c391bd223789,0x6ab621bfc42c4d6796af914b34760603,0x81db336fe61f41a80c67b105af2f2e1,0x2a74be120b1b462612ac7ffd2a091311,
    0x6d193933115009d1dce94901690105a2,0xd40eca5df619d2770f07410d4f8341df,0xa80ea21192445ae75d92340039c01801,0x72fbfd0e9754b96c0342207215e4a204,0x271169c22458ff07d5632562a5fc4a13,0x18f4dc9464545803ae699283829ccdd3,0x7a3a2dd05708e08a370804ca441f030c,0x473146d98aad27c9473c9cfb62ee4528,
    0xffa291c91e09bed057304208e60e7e05,0x22ebaa0bece7191a2564beeea0449982,0x34c6863600344d6887adade57d46cac1,0xaf30580b558dcd9a50baf7dc08b007cc,0xcd7654e411e3cb9f7599be384216219,0x6a20996ea04a89b0aa50c01d642aea91,0x37a947cc7083ac8908c6e58a9653e372,0x5092d7962a3244453091b808b1e54546,
    0x690e8377a02719040009b1ed2a007379,0x66e422c0701d1c8b0bfb1368f45d1002,0x50701eee53748b12ec49502c1a849177,0xa4b2cc8e9da5af4e7a46b9ac27224c19,0x43452dae9341cecc4b76bafa309271d3,0xc0f78413da50a28be9173a41acc8cf68,0x55a19010849a350e0d99895ba1941011,0x1325089f0ae725358ab687ff2000dc2,
    0x754b3719b35fd521986b94b3512aab04,0xd3a12c2c62ddc1c006c75fc097d9b901,0xac24358a8e8d90b09284e3008279d66e,0x34a5c410503be21014e9fd0b3184738a,0xdb2e6ac28db441e2f44157e2385b2ec1,0x6a11df942fc21e51452b972fd19e204d,0x21607be6b72acbc06332597c6da8a937,0xdadf400d29fb474c42163c858ac8da86,
    0xeed245d2e7252ede1b10b7c871451414,0xecaf76021c2c0f69b1f42c30791ea034,0x27154d3c6363b50a02db3cfa016762b1,0xc881011e43088d68167d3b7001d98308,0x628dcf2d1e0418ce1f0c244c8164315b,0xd451c0109b506f386055d85ec63f3426,0x7f294b825e387a80842d21701a61e9c9,0x50f9e528c22422694122fa5cacdaf35b,
    0xea9ad0937dca56c0a526c4b1d2a1f500,0x1011022cb93942c71a10574fe0402199,0x490c42687890754f03a7a14650586500,0xd146f4a89905c2181de058fa0cc47f90,0xc9544e8382d1d54b10d81148be570a93,0x31b084529fc4768409c8e820e8b0ef0f,0x3ae269ced1d4acbb092b08282e693161,0x827036fc78d2f059db022335aee4ea1e,
    0x7c230a23d6acd93b135c191cc118210e,0x858938094722431338401eae3d27e70c,0xdb29c84ac43242dc480d5d8093f89422,0xcf8e248a93fa80b123e24d4912083471,0xce20568664d4a5e75c8b97acce645b5c,0x23e9f53cd434ddc0f19640d8cb0febb0,0x1497d0a2a480b3c5e9e1ba69c9179a63,0xe73e8d9c91ca6a1d15c10890bc159e4,
    0x15e70c18ea09a715951ac9eb322d0d30,0x86a85d70aa87ded0ae156c3bed0590bd,0xc7a2a07508046b2d48c90e900987c0a6,0x1e11a105a0cbc514d0e0245e99ceb98f,0xb824438800983308f0485aec695ab141,0xe8979ff8d00e73f8886a503a913eafb3,0xe2c4eb7c1d76e1a7c3cb21e19bcc9fc1,0xa308ce5378c4d3993afa57232f748909,
    0x4d74e09e96007562d97cfa5044659951,0x4b175a062dc95b7bd5ba0639c296c2c4,0xf9460829f438280e9c6e9da193370ba5,0x20ae60b571e0a066530e68a185173737,0x6012b25da94cec86a45727223364b98d,0xac6459561af80082f80e06371ca5435a,0x318e6eaf19355ee0103a0fe509e5a683,0xbd0ab079b6506a5b74c21fe22006a0e9,
    0x6a04c128d56093484618c1056b0ae809,0x95c408435dab1aed82db5e180f19816,0x1441063f2ef5b11f492fa2e55ec52ee9,0x6b381b38fc320ccb6a03462b422ab4cd,0xe00b4510b584c6ffef9ae0780760d420,0xb03cd71dd9b1c33a88d5b403941052cb,0x70a48174d671afda8124b0155c7b564e,0xbc6eea50138931312fd0aab87fd85147,
    0xb6309447b6f5b02a29772005fc07b2a2,0x8b73a0c04f8647248481089a0b18200,0x37a0550420877ad75d06fc7aac3c0c4f,0x8f7f9b90f3542c6cae092b4d33d5f38d,0x6ef626889cd00d71be2449b144ab6804,0x17404979633dd32a21fd705c3ddc21d1,0x3ebec255bd84b82e8c7a7a8a24f8ab74,0xb060adeb834ebd919dc2b521c0eeac0a,
    0x60df64c0cf60b4e08bee3d7d1c9c98e0,0xa3e5bf34045ceb83fbe732d6d346172a,0x6ffdbea939245120e7479496bdc33f7,0xbd8a0503a3447a610f04c1bd5e289192,0xceb911ab03e173112944b5b01ea2ccf,0xe60f4f063c93854ed40e207169e094ac,0x77195586e49cae8189e0551320f4dd90,0x9d1f0899dd06439e5664b75dc57018e8,
    0xf8284bf1b967cef09380121817da6dd4,0xa91cc23370f04cb575cc5ca4e97f0012,0xb1028d652c4e326e10491b241a284df1,0x97247288e2f8f7a72006c973103615db,0x540cd37160184b84269e35306f69afa1,0x82e6cf5e11cd1c8a7129aa022c4420a0,0x5aa0056215521551bca4a03d53b599cb,0x93188677a9898a63d0f664b45a8d6435,
    0x367456b42030dc528acbfed3414eeb25,0x84004030e82b4e4ec44f968729eef511,0x30b9860a5b943d25183d59248824d6f0,0x58fc30baf0943583810890b2a075f63d,0xce2dc472881d0858e05c4db9af153980,0x409b61c8098489ca8831b29d4d902af,0x726b034d1661b6cb05b058d644ce259b,0x236be31369f0603444cc73428c0d8e33,
    0x9493545cfe3235fa26e02fc7d1d43d65,0x9cc4cfd0292b2e4962d4020040d4993d,0xcbc1ed19298354c56a0ba016ee346092,0x410e935d41abb8009c9bab7aa3c30a41,0x6b1adb8776784481372521831dab4ae6,0xc191ec8e91907e10fe3be34921aa2784,0x539b3926830360f5c013b331461d3d8a,0xc2c143f6cdd21d84e9c096490d3f1424,
    0x949862ab49569106bce284ebc8000767,0x6ce1445602628960c53adb2899ae51b2,0xf171b289ec29af1823098a4c76882715,0x519b0c381506c9874fb9008341b27681,0x82a14ab8f3a31424f2cae09bbac01d39,0x23174e936e883892d62394eac5b138de,0x2114283254c23a916936cecb3]

private def w47BloomB : Array ℕ := #[
    0x2b828bcea174eb838799990485aeb125,0xb49f972a1207f0e80f78688da92a2ab4,0xa79ca33058ac1d3e2295ab0490be2409,0x21d6a71659b763ec10d1c6a499a335a1,0x25a5f42ac3382ec90410a25b28cae608,0x33a912d4102991193b4da8467b63d51b,0x13796d94f07d71d423091f0b5933da19,0xa4c6a325a7f6db8009cfa49d8232a61b,
    0x80262b1b0c020742912e12d88c4f1b28,0x7e00d86201a6e7402d7516092158606e,0x1f191d54789198451432cace40175196,0x68aa8be370ffbbab5599241d84516825,0x1637949528dcb1f7d5ae18a844b11b1,0x10152a05dfcf51de2340f0e32aaf5c3f,0xabfe4c57b6f13460264ab396e0f12b68,0x6d599470f35df900d400ebe8ff316eec,
    0x3e8d5070bd99fc9a87e8c2f2655a10a4,0xc43c819562fc0b81a9c3d5916dd01782,0xeab477b38b292175a44a92a92d7cff45,0xf937a71294412bc34d29e04ca3689516,0xce3c8b462c72090c4d2582a03a07eb7d,0xde2c8a61c411ef87c400b8ed34bc75ed,0x8b12a3effd59094cc9365095a7c01441,0xbd450330016f42da78df22c6c0543051,
    0x1b5d0ad410843e4c5efd6661529a11c0,0xe4a1cab97157b205c81e3d8714e764dc,0x6ab8b6ee02ea046a13e5e3104ebee23c,0xbf42faaf2ec1dba5223100f44ae66d1b,0x362b1122235e860ce03d2563c9010e10,0x42014034f8040ce4a74c90afe919935b,0x2886551b6b84b37bba95781bbf1d7921,0xa7689443908632a053ccac4f21581e8c,
    0x6537748abd3a986400c631e51307727d,0xf85aff96f9c73c821b0078061a364387,0x806f192f82d03b17206cf9aaed31aa68,0xb506672d498c60015caa161ceb742d86,0x44753206781dd0cfa498eaa5c984585b,0x380768016098555229dae86694d89324,0x95ca5dc0764eb945228544570257d0aa,0x19b4a3d066cca261170008c2ec8b91d2,
    0x5c275f06ac4227e20b1c2adc082a9fb2,0x36749a5b5d2634fb12a7b3865b98d8a5,0x99acd3c44066510e41801d15d42cb561,0x8c1f72c6c9e81044910103cc1a7bf625,0xbd9d7a3c16da967860f265787cec126b,0x13ee06ecbc0e7528836a8324c8366036,0x701492cfeb62c101668ee0a62183bb64,0xe1b8082481bfcb0a8bcf05a89e4d2185,
    0x28b61b25d92825691e462323503d44bf,0x2d9b2b6007bc423ccb3fd9a2000345da,0x41a48b74363b363534421e46cfff474,0x6641f12727293205496d5a02d5aa0112,0xbee851c4dfc165c681061bd474f38f5c,0x5a8452a3a0e806ddbaf3a855ba99ab56,0x978a708c74bbdd5e4be1729a40da1258,0x16b216eb16c4064840000ae339a60620,
    0x632821a0d984d6cace30aaa75978e950,0x74b9d0ccc1e72c3d9ceeff82c398c241,0xa439e784cb471252a06259118995b108,0x2d1453e15f0162c13444b4cad4e17b66,0x209148d2738810055eda9d8cc2250e52,0x5236e046a5e5a8495409925062ecf441,0x398876114f5df34e732f7d5f309d5f44,0x5322b6150151917d0706a8d56d8a8d0,
    0x23b6ffb523eb58572f422511ce7da94d,0x6e63124052f8e21a6e4c364b9e7c900d,0x959f606cdb2c2471be7d586430bd4755,0xe2fdd910e87e58019e8965bda5862e88,0xdd5d95694c873087a334288e478c0686,0x2544f6226a08c6711a0e08ad8162380b,0x1963005ac8b35472aa3d68c08ae01609,0x2aeb580b86102a9a51dc172c00d2227e,
    0x2c57c2125f766c110dc1ba9937103157,0x53176e9e1841bc34157cecec7996bd22,0xa5ed04faf2a5c1aa84206692421a79d3,0xe232a3d9b8b994180ea0e21a1889a543,0x1d491d24650b864d12f5dc6e9376b988,0xc848afcb3fc9d824d760e540df63152e,0xc3e01d5c793a2423005a63d6135c017b,0xae504ad489ba694f002ad51d8be12734,
    0xb2a72026e0981a3ce4cb911c11a8c429,0xb451604915f0cc4cb6a3301aff53e641,0x9dc1cc048906bbd5aeb911825914692c,0x827895fd8535b30e1949b087a03f469d,0x344c1f44648401403954f3c6b48454a9,0x901924dd09c39e55852745486842c995,0xa1d68b7efdcf5d1297f26cdd460519de,0x68cc37b40ca5b6620c4852a54835f9d7,
    0x46499434088480c2b900852a72cb55,0x29d2c5841e83ca325ab27073c6bcc00b,0xb04543e1e9a82c1752882802eb47282d,0x5cd53540a594c80cbc74498bbe03e12e,0x54440c862152a8f080f42592d5094961,0x47cd005c00bca30fd84e51b113eb2e88,0x147d033ecf5bc21948d585f980ccf511,0x85e5a04a0c22508861299ceedf9dc2ea,
    0x48de3002e03cb5ba2ef9d023a1fffb57,0x6a1cf0a5c8c17c55e7970050212e8a35,0x1016e390577a758b1a326fcfd9209b40,0xbb4fbac0b16a998560d35d9559131111,0xa264306570a026070632926cce68e32e,0x659d0c86ebb3d505615212a09f66ce9e,0x4404254e4b040d0ebc6b18adc9401001,0x18f731a931ca0839490e6fa677c0ad98,
    0x1eb9401d2a782e960073e51648466081,0x7f484a50f6ae19c4f8153ec0d1ab2e71,0x5430699a7ab215b29812d89db54e28c6,0x84c6a489c60a655f737fd138aa54600,0x7922aa88491144a5701cc90b83aaaad1,0x662a89a4f8e09d46b435e5000db66a5b,0xb86401204b254b8ae22ab970949190ea,0x488e712b962a4cd933d4c6291524146e,
    0x913d3b7f7b5470a087121ef9c61a60bd,0x9dab0c1c89a794d211b98984bf2935cc,0x7b30e887e90f755fa54742c7015e9626,0x49050b1e48f992404578bf43c93dc86a,0xf9c6ccd4105b818d9c97098b0409cf20,0xe361168c4469cd770ad2fc0d5f678ca0,0x3b7f3b98610f5208e3340a205b173823,0x27245a15ffd4da2308ff42c407693f5e,
    0xde7503d6b4c2f8b071867b2f44093f08,0x8207da4a44350b6eaaadab132ef70596,0x56c8ae2ff0748c3127d4bb419db93db4,0xcfdc5505748e598e185d85293ae93d03,0x3d259e6ec4170224138847c6b53c028,0x71a4158ff4522920862879a1b394cea3,0xb508c5a84a4ff7612802a4124425118,0x44adf426c8823101750f4c7c10f74093,
    0x2070a800ac225dd7c010eb67690de231,0xc0f0c262a88f146709365528dc68100e,0x85eb82c80aac9abb2f27e05b4fd5a290,0x27f91349f7990e91272f71e80d50e044,0x421fff8f8ee1f4e46d4c3f66f60bb541,0x127da20b020e105656cb7fa52e25b183,0x9a95a3e9d88707089e64da651e0b81c9,0xff99140c38a14fb26d51197453942c1e,
    0xe261129873b46a10d96b348697f58080,0xc2e750045401ed220e916a18b35ad106,0x1ea95d005a9460db514161bd242609e2,0x766ca3c2a634fa325b45b02c78dcede8,0x7cf248cd2495f0429ddc6828a7784904,0xe689d97e134b353ca69c0bc72275374a,0x4c45464685c33aa95adfb3db72fb3894,0x2c54b7dc247bde694298bfa064f1ae87,
    0x3402d39f884004d04ba9741e8a4a8a8b,0xab1dc8ab174c365046993492f3263558,0x127c8abba6ba9820500e3a104a0d8236,0x1b94130a09ad8dedbb0222d8e1191709,0xad0cc5338aa66cb101d4948a227a7aa5,0x7c01ef390a619c3a4c1130d0eb8522ac,0x9210b0c0404079a1105914ccb42f0e0f,0xb2f776d76ff025f4b2ca00a26e1b04b3,
    0x25a7582ed6e5cc81e0d67c620625e514,0xb82e85b737f362b4ae518bb369069c96,0x8bb6b27490a229ccdca12883e1e507ad,0x9948fbfc39030468701f445a1637a047,0x55aa3ff4b87a3f2e66657f71cec8958,0x20d04108f4a4c142f5cc6fdc006cba98,0x5a6353b8805ffcdca106556881b5028c,0xa5cb0857066b42314030ad269a39d018,
    0x449bfdf4681624bddbd8d192feb4205e,0xf3d6e18184ab5596d89ea1583909e880,0x1a654903cae46b0f6f19eacf8c99f0a0,0xdc7753ee43352e2ee185e3e549a3e69c,0x44816650bc0872399fcd3c1f500ba1d,0xb0455b83a329402828d65957d302353,0x2e001700d1ed0b038d5c6a10500f2797,0x36af6a210f839373b98ad6579c5425e,
    0x4eaa833c18417044ba248aaa4be04f56,0x22328c9ed40e9be9322124f537407901,0x7f402870a94dde141132d1b6add5a137,0x600d919acdae591b88bb36556066b5c8,0x8923b427e2cbf423b63b60945163a22e,0xd106d462362d5a3e14f00a254688b4bf,0x599b0ee3b8b21ce7433d6012962cec87,0x386058c1fb58eca12955fff35e986ec7,
    0xbc12d6164f0332fee75c5c13958c3735,0xc0206b6a3433e9ad69c5b08704c190bb,0xcb044383e88ec8673e213935ce40b767,0xd49a420201d8476854834d5b4100cae6,0x8b565d110fcab14747032a7c846a2242,0x21a1147c066c52cb4f524b374c5a8573,0xe87b898c96852fab71820d01a42d4fa3,0x29e606a26fcf9106086a0e12152998b0,
    0xae10cd142d78e0aa8d0cab1b8ad24c,0x301f6750e63c394a05f405b4f464e896,0xcc46276119c145e786a865067176959d,0xd052036c9ccac3a667a98ab51c71e2e,0xffedd8eceecf34c6010a64e1b0586309,0x9e53623115d82d72b3f46104201ecac7,0x65d2c094ad00960e28317e022e5912b,0x83666699db956f317b70940e17902b62,
    0x902279d88300d62da7330f15e4533f4a,0x786e0bab9861168826e28763f3df0c15,0x4211b8062f68596e5df7287ea90194b8,0x633740f940975f05de75b553a78489c0,0xee8c91f3e8425dd4191c86dcdce65a95,0x599381ca718d427e483ab3ae7fb9c6c6,0x60b032b84b38c3306406002bc879406d,0xd40a00a5ebe3b9bdd4ddf6b5f4edd846,
    0xef131135013c42e192513b34414e07df,0xac9f9d7c12828e2ef444158c781010d2,0x8b8216b48dac90508cc4ad2828b99f08,0xcda901c058add36b5b9f6710a0a48ecd,0x8b0966c8238400cbdb48322a7c00650c,0xc407ad0a2e306ad9140cf647475668d8,0x759f5738f831b6218109605a9cf07cff,0x48013c9398c1f6ed0aecec4c4acf7aa7,
    0x817a4b559ec675c6381a80fb3d1f8b64,0x626185e98197a41733259eba8800c836,0x532991ea07ee7d5185fd7cb6e60e1500,0x5a7ffbb1ebf615a24229e78284f88fd0,0x18e7254a70ec307f68ad9b19caada0af,0x69e0619dfbb8835e03730c2dfa08b43c,0xe008e8436da885bad2f908562d0d4f32,0xa42b03612c042b5d7d89ed86a97de1aa,
    0x510de959d2036a47ed9d636b13ea9c0,0x52c8b53cb12e6336404540e4b86106ca,0x8a3d7f9a728b201ab4c4f8eedf213418,0xfc72460ec8da3bfe4725e7dbb36a843,0x283862096c5bb04a0920e343d7d880d4,0x84bd903124efc1e9fc5b805235a51ea8,0x52df90298444267270768700be938d7f,0x54aa5632b58cd2e5a6e0e641491f9230,
    0x42c4541b608642e601184ea3e8beec43,0x8d4f988a8aa0d6f801cf24f6f074c1a9,0xa3d94d1bd32a55028c3f81e65be9d7bc,0x9859910fa24865095bd238babde63514,0x2d6cd8d06c4428b25aa7ba38a122d0a9,0x7885597c05cf2e00984103b704b01bb2,0x5c04a4d0bd661441ca396dd820adbdf0,0x528aa9668c081ccadd30b1f894d3634c,
    0x84d8f1f31146f77f495220acf5af364e,0x63cd65054eeb6cb922044590890f0229,0x9a072d34fb00225918e5b8908a31375,0x96334f88b3cd4012640a7fc454fa2be,0x765a7e194632817c2327b2da88480ac1,0xbd2acd9a4d1f7127859a8a213eb102c4,0x717900e645618024c58c2018e589b015,0x9132a28fc0dabab959820b01d4b8d211,
    0x1db71acd22ee8343ed8d6dca920344d8,0xedc8a49c28205ed65636afdc8072e684,0x31505dc7837ac20c50013087219b738b,0x2a2a318f7f1a2c7fac9c5c916cca9a83,0x1efe2fe08f2855f8674446ad3360573a,0x69da0189a235ae1c79d92f2f302b81,0xc699bccc718875fa805c162ea2d7ae32,0x62e38d8be98b4ce24e8ec402b5829156,
    0x92d37817c0db13abd8360f4aaeac053e,0x166680db48c088cc2e9e718bcfbc4f7b,0x1869e1ca535416baa04c4218070056e0,0xbc0a401dbb19357ca4b82e8569643740,0x123748eca5013775806c72c50320070,0xd80433e6b]

private def w47Gcd (q : ℕ) : ℕ :=
  Nat.gcd q (Nat.mul PRIM ((w47FactorBins[q % 251]?).getD 1))

private def w47Bit (table : Array ℕ) (modulus q : ℕ) : Bool :=
  let k := q % modulus
  Nat.beq (Nat.mod (Nat.shiftRight ((table[k / 128]?).getD 0) (k % 128)) 2) 1

private def w47Residual (q : ℕ) : Bool :=
  let g := w47Gcd q
  or (and (Nat.blt 1 g) (Nat.blt g q))
    (and (or (Nat.ble q 1) (or (Nat.beq g q)
      (and (w47Bit w47BloomA 32611 q) (w47Bit w47BloomB 32423 q))))
      (isCompSlow q))

private def isComp (q : ℕ) : Bool := or (smallComp q) (w47Residual q)

private def eFor (z : ℕ) : ℕ :=
  cond (Nat.ble z 127) 7
    (cond (Nat.ble z 8191) 13
      (cond (Nat.ble z 131071) 17
        (cond (Nat.ble z 524287) 19
          (cond (Nat.ble z 2147483647) 31 (cond (Nat.ble z 2305843009213693951) 61 89)))))

private def eDen (z : ℕ) : ℕ :=
  cond (Nat.ble z 127) 378
    (cond (Nat.ble z 8191) 24570
      (cond (Nat.ble z 131071) 393210
        (cond (Nat.ble z 524287) 1572858
          (cond (Nat.ble z 2147483647) 6442450938
            (cond (Nat.ble z 2305843009213693951) 6917529027641081850 1856910058928070412348686330)))))

private def isExcluded (y : ℕ) : Bool :=
  or (Nat.beq y 23) (or (Nat.beq y 137) (Nat.beq y 547))

private def checkChargeLoop (z H M2 s : ℕ) : ℕ → ℕ → Bool
  | 0, v => Nat.blt H (Nat.sub v 1)
  | Nat.succ fuel, v =>
    let q := Nat.sub v 1
    cond (Nat.blt H q) true
      (cond (Nat.blt q z)
        (cond (Nat.blt (Nat.sub (Nat.mul 256 v) 1) z)
          (checkChargeLoop z H M2 s fuel (Nat.mul 256 v))
          (checkChargeLoop z H M2 s fuel (Nat.mul 2 v)))
        (cond (Nat.ble M2 (Nat.mul s (Nat.sub q 1)))
          true
          (and (isComp q) (checkChargeLoop z H M2 s fuel (Nat.mul 2 v)))))

private def checkChargesRec (z H M2 : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], [], p, s =>
    cond (Nat.blt 1 p) (checkChargeLoop z H M2 s 128 (Nat.mul 2 p)) true
  | f :: xs, cf :: a, p, s =>
    and (checkChargesRec z H M2 xs a p s)
      (let fp := Nat.mul f p
       cond (Nat.blt H (Nat.sub (Nat.mul 2 fp) 1)) true
         (cond (Nat.ble M2 (Nat.mul (Nat.add cf s)
             (Nat.sub (max z (Nat.sub (Nat.mul 2 fp) 1)) 1))) true
           (checkChargesRec z H M2 xs a fp (Nat.add cf s))))
  | _, _, _, _ => false

private def checkCongRec (lo hi : ℕ) : List ℕ → ℕ → Bool
  | [], p =>
    let q := Nat.sub (Nat.mul 6 p) 1
    or (Nat.blt q lo) (or (Nat.blt hi q) (or (not (Nat.beq (Nat.mod q 2097152) 1)) (isComp q)))
  | f :: xs, p =>
    and (checkCongRec lo hi xs p)
      (let fp := Nat.mul f p
       cond (Nat.blt hi (Nat.sub (Nat.mul 6 fp) 1)) true
         (checkCongRec lo hi xs fp))

private def checkCong (b z H : ℕ) (xs : List ℕ) : Bool :=
  let hi := max (Nat.sub z 1) H
  let lo := min (Nat.add b 1) z
  cond (and (Nat.blt hi 2097152) (Nat.blt 1 lo)) true
    (checkCongRec lo hi xs 1)

private def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => Nat.mul x (listProd xs)

private def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (listSum xs)

private def checkFloor (M2 H1 : ℕ) : List ℕ → Bool
  | [] => true
  | cf :: a => and (Nat.ble M2 (Nat.mul cf H1)) (checkFloor M2 H1 a)

private def checkNode (b D : ℕ) (xs : List ℕ) (z H M : ℕ) (a : List ℕ) : Bool :=
  let K2 := Nat.mul 6 (listProd xs)
  let M2 := Nat.mul 2 M
  let H1 := Nat.sub H 1
  let E := eDen z
  let cap := max 2097153 (min H (Nat.sub (Nat.mul 6 z) 1))
  let sx := listSum a
  let A := Nat.sub K2 D
  let lhs := Nat.add
    (Nat.mul (Nat.add (Nat.mul (Nat.mul E M) K2)
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 8 cap) M) K2)
        (Nat.mul (Nat.mul (Nat.mul sx cap) E) K2))) P100)
    (Nat.mul (Nat.mul (Nat.mul cap E) M) K2)
  let rhs := Nat.mul (Nat.mul (Nat.mul (Nat.mul A cap) E) M) P100
  and (Nat.ble 44 z)
  (and (Nat.blt z BOUND128)
  (and (Nat.ble 2 H)
  (and (Nat.blt 0 M)
  (and (Nat.beq xs.length a.length)
  (and (Nat.blt D K2)
  (and (checkFloor M2 H1 a)
  (and (Nat.blt lhs rhs)
  (and (checkCong b z H xs)
    (checkChargesRec z H M2 xs a 1 0)))))))))

private def genChildrenLoop (b z : ℕ) (vs : List ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | 0, _, _, acc => acc
  | Nat.succ fuel, D2, v, acc =>
    let y := Nat.sub v 1
    cond (Nat.ble z y) acc
      (cond (Nat.ble (Nat.sub (Nat.mul 256 v) 1) b)
        (genChildrenLoop b z vs fuel (Nat.mul 256 D2) (Nat.mul 256 v) acc)
        (let acc' :=
          cond (and (Nat.blt b y) (and (not (isExcluded y)) (not (isComp y))))
            ((y, D2, y :: vs) :: acc)
            acc
         genChildrenLoop b z vs fuel (Nat.mul 2 D2) (Nat.mul 2 v) acc'))

private def genChildrenRec (b D z : ℕ) : List ℕ → ℕ → List ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | [], p, vs, acc =>
    genChildrenLoop b z vs 128 (Nat.mul 2 D) (Nat.mul 2 p) acc
  | f :: xs, p, vs, acc =>
    let acc1 := genChildrenRec b D z xs p (f :: vs) acc
    let fp := Nat.mul f p
    cond (Nat.ble z (Nat.sub (Nat.mul 2 fp) 1)) acc1
      (genChildrenRec b D z xs fp vs acc1)

private def genChildren (b D : ℕ) (xs : List ℕ) (z : ℕ) : List (ℕ × ℕ × List ℕ) :=
  if z ≤ b+1 then [] else genChildrenRec b D z xs 1 [] []

-- Unverified greedy cost reconstructor (checked by checkNode!)
private def sumMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, m =>
    cond (Nat.beq (Nat.mod m 2) 1)
      (Nat.add x (sumMask xs (Nat.div m 2)))
      (sumMask xs (Nat.div m 2))

private def addAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, d, x :: xs => Nat.add x d :: xs
  | Nat.succ i, d, x :: xs => x :: addAt i d xs

private def greedyLoop (z H mask lastIdx : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | Nat.succ fuel, v, a =>
    let q := Nat.sub v 1
    cond (Nat.blt H q) a
      (cond (Nat.blt q z)
        (cond (Nat.blt (Nat.sub (Nat.mul 256 v) 1) z)
          (greedyLoop z H mask lastIdx fuel (Nat.mul 256 v) a)
          (greedyLoop z H mask lastIdx fuel (Nat.mul 2 v) a))
        (let s := sumMask a mask
         let q1 := Nat.sub q 1
         cond (Nat.ble M2GREEDY (Nat.mul s q1)) a
           (cond (isComp q)
             (greedyLoop z H mask lastIdx fuel (Nat.mul 2 v) a)
             (let need := Nat.div (Nat.sub (Nat.add M2GREEDY q1) 1) q1
              addAt lastIdx (Nat.sub need s) a))))

private def greedyRec (z H : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], _, _, p, mask, lastIdx, a =>
    cond (Nat.blt 1 p) (greedyLoop z H mask lastIdx 128 (Nat.mul 2 p) a) a
  | f :: xs, idx, bit, p, mask, lastIdx, a =>
    let a1 := greedyRec z H xs (Nat.add idx 1) (Nat.mul 2 bit) p mask lastIdx a
    let fp := Nat.mul f p
    cond (Nat.blt H (Nat.sub (Nat.mul 2 fp) 1)) a1
      (greedyRec z H xs (Nat.add idx 1) (Nat.mul 2 bit) fp (Nat.add mask bit) idx a1)

private def constList (val : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: xs => val :: constList val xs

private def greedyA (xs : List ℕ) (z H : ℕ) : List ℕ :=
  let H1 := Nat.sub H 1
  let lo := Nat.div (Nat.sub (Nat.add M2GREEDY H1) 1) H1
  greedyRec z H xs 0 1 1 0 0 (constList lo xs)

inductive Valid : ℕ → ℕ → ℕ → List ℕ → Prop
  | base {l b D xs} : 6 * xs.prod ≤ D → Valid (l + 1) b D xs
  | step {l b D xs z H M a}
      (hok : checkNode b D xs z H M a = true)
      (hch : ∀ s ∈ genChildren b D xs z, Valid l s.1 s.2.1 s.2.2) :
      Valid (l + 1) b D xs

abbrev State := ℕ × ℕ × ℕ × List ℕ

-- ==================== BRIDGE LEMMAS ====================

@[local simp] private lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
@[local simp] private lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
@[local simp] private lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
@[local simp] private lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
@[local simp] private lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
@[local simp] private lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
@[local simp] private lemma nbeq_t (a b : ℕ) : (Nat.beq a b = true) ↔ a = b := Iff.of_eq Nat.beq_eq
@[local simp] private lemma nbeq_f (a b : ℕ) : (Nat.beq a b = false) ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
@[local simp] private lemma nble_t (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Iff.of_eq Nat.ble_eq
@[local simp] private lemma nble_f (a b : ℕ) : (Nat.ble a b = false) ↔ ¬ a ≤ b := by
  rw [← Bool.not_eq_true, Nat.ble_eq]
@[local simp] private lemma nblt_t (a b : ℕ) : (Nat.blt a b = true) ↔ a < b := Iff.of_eq Nat.blt_eq
@[local simp] private lemma nblt_f (a b : ℕ) : (Nat.blt a b = false) ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

private lemma listProd_eq (xs : List ℕ) : listProd xs = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listProd, ih]

private lemma listSum_eq (xs : List ℕ) : listSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private lemma checkFloor_sound {M2 H1 : ℕ} {a : List ℕ} (h : checkFloor M2 H1 a = true) :
    ∀ cf ∈ a, M2 ≤ cf * H1 := by
  induction a with
  | nil => intro _ hc; cases hc
  | cons c cs ih =>
    simp only [checkFloor, Bool.and_eq_true, nble_t, nmul] at h
    intro cf hcf
    rcases List.mem_cons.mp hcf with rfl | hcf'
    · exact h.1
    · exact ih h.2 cf hcf'

private lemma prim_eq : PRIM = primList.prod := by decide +kernel

private lemma primList_bounds : ∀ p ∈ primList, 0 < p ∧ p ≤ 499 := by decide

private lemma dvd_list_prod_prime {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ p ∈ L, q ∣ p
  | [], h => by simp at h; exact absurd h hq.ne_one
  | a :: L, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hL
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨p, hp, hqp⟩ := dvd_list_prod_prime hq hL
      exact ⟨p, List.mem_cons_of_mem _ hp, hqp⟩

private lemma not_prime_of_gcd_prim {q : ℕ} (hq : 499 < q) (hg : Nat.gcd q PRIM ≠ 1) :
    ¬ q.Prime := by
  intro hp
  have hdvd : Nat.gcd q PRIM ∣ q := Nat.gcd_dvd_left q PRIM
  have heq : Nat.gcd q PRIM = q := ((Nat.dvd_prime hp).mp hdvd).resolve_left hg
  have hqp : q ∣ primList.prod := by
    rw [← prim_eq, ← heq]
    exact Nat.gcd_dvd_right q PRIM
  obtain ⟨p, hpL, hqdiv⟩ := dvd_list_prod_prime hp hqp
  obtain ⟨hppos, hple⟩ := primList_bounds p hpL
  have hqle : q ≤ p := Nat.le_of_dvd hppos hqdiv
  omega

private lemma powMod_eq (m f b e : ℕ) (he : e < 256 ^ f) :
    powMod m f b e = b ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powMod]
  | succ f ih =>
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : Nat.beq e 0 = false := (nbeq_f e 0).mpr he0
      rw [hbeq, cond_false]
      simp only [ndiv, nmod, nmul, npow]
      have hdiv : e / 256 < 256 ^ f := by
        rw [pow_succ'] at he
        exact Nat.div_lt_of_lt_mul he
      rw [ih (e / 256) hdiv]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
      congr 2
      omega

private lemma pow_mod_prime {q a : ℕ} (hq : q.Prime) (ha : a < q) (ha0 : a ≠ 0) :
    a ^ (q - 1) % q = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (a : ZMod q) ≠ 0 := by
    intro e
    have he : (a : ZMod q) = (↑(0 : ℕ) : ZMod q) := by simpa using e
    have hmod := (ZMod.natCast_eq_natCast_iff a 0 q).mp he
    change a % q = 0 % q at hmod
    exact ha0 (by simpa [Nat.mod_eq_of_lt ha] using hmod)
  have h := ZMod.pow_card_sub_one_eq_one hn
  have he : ((↑(a ^ (q - 1)) : ZMod q)) = (↑(1 : ℕ) : ZMod q) := by simpa using h
  have hh := (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 q).mp he
  change a ^ (q - 1) % q = 1 % q at hh
  simpa [Nat.mod_eq_of_lt hq.one_lt] using hh

private lemma bound128_eq : BOUND128 = 256 ^ 16 := by decide +kernel
private lemma bound128_pow2 : BOUND128 = 2 ^ 128 := by decide +kernel
private lemma p100_eq : P100 = 2 ^ 100 := by decide +kernel

private lemma not_prime_of_isCompSlow {q : ℕ} (h : isCompSlow q = true) : ¬ q.Prime := by
  unfold isCompSlow at h
  by_cases h1 : 1 < q
  · rw [(nblt_t 1 q).mpr h1, cond_true] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      nblt_t, nbeq_f, nsub] at h
    rcases h with ⟨h499, hgcd⟩ | ⟨hqb, _, hpow⟩
    · exact not_prime_of_gcd_prim h499 hgcd
    · intro hp
      have hq1 : q - 1 < 256 ^ 16 := by rw [← bound128_eq]; omega
      rcases hpow with ⟨h2, hne⟩ | ⟨h3, hne⟩
      · rw [powMod_eq q 16 2 (q - 1) hq1] at hne
        exact hne (pow_mod_prime hp h2 (by decide))
      · rw [powMod_eq q 16 3 (q - 1) hq1] at hne
        exact hne (pow_mod_prime hp h3 (by decide))
  · intro hp
    exact h1 hp.one_lt

private lemma compositeDivisor {q d : ℕ} (hd : 1 < d) (hlt : d < q)
    (hm : q % d = 0) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega

private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true) : ¬ q.Prime := by
  simp only [w47Residual, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1,hq⟩ | ⟨_,h⟩
  · have h1' : 1 < w47Gcd q := (nblt_t _ _).mp h1
    have hq' : w47Gcd q < q := (nblt_t _ _).mp hq
    intro hprime
    have hd : w47Gcd q ∣ q := Nat.gcd_dvd_left _ _
    rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
  · exact not_prime_of_isCompSlow h

private lemma not_prime_of_isComp {q : ℕ} (h : isComp q = true) : ¬ q.Prime := by
  simp only [isComp, Bool.or_eq_true] at h
  rcases h with hs | hs
  · simp only [smallComp, Bool.and_eq_true, Bool.or_eq_true, nblt_t, nbeq_t, nmod] at hs
    obtain ⟨hq, h | h | h | h | h⟩ := hs
    · exact compositeDivisor (d := 3) (by decide) (by omega) h
    · exact compositeDivisor (d := 5) (by decide) (by omega) h
    · exact compositeDivisor (d := 7) (by decide) (by omega) h
    · exact compositeDivisor (d := 11) (by decide) (by omega) h
    · exact compositeDivisor (d := 13) (by decide) (by omega) h
  · exact not_prime_of_w47Residual hs

private def factor (k : ℕ) : ℕ :=
  if k % 2 == 0 then 3 else if k % 3 == 0 then 7 else if k % 5 == 0 then 31
  else if k % 7 == 0 then 127 else if k % 11 == 0 && 11 < k then 2047
  else if k == 11 then 23 else if k == 23 then 47 else if k == 29 then 233
  else if k == 37 then 223 else if k == 41 then 13367 else if k == 43 then 431
  else if k == 47 then 2351 else if k == 53 then 6361 else if k == 59 then 179951
  else if k == 67 then 193707721 else if k == 71 then 228479 else if k == 73 then 439
  else if k == 79 then 2687 else if k == 83 then 167 else 1

private lemma mersenne_table (k : Fin 89) :
    let q := 2 ^ k.val - 1
    q < 44 ∨ k.val ∈ ([7, 13, 17, 19, 31, 61] : List ℕ) ∨
      (1 < factor k.val ∧ factor k.val < q ∧ factor k.val ∣ q) := by
  revert k
  decide +kernel

private lemma eFor_le_89 (z : ℕ) : eFor z ≤ 89 := by
  unfold eFor
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp
  cases Nat.ble z 2305843009213693951 <;> simp

private lemma two_le_eFor (z : ℕ) : 2 ≤ eFor z := by
  unfold eFor
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp
  cases Nat.ble z 2305843009213693951 <;> simp

private lemma eDen_eq (z : ℕ) : (eDen z : ℚ) = 3 * ((2 : ℚ) ^ (eFor z) - 2) := by
  unfold eDen eFor
  cases Nat.ble z 127 <;> simp <;> try norm_num
  cases Nat.ble z 8191 <;> simp <;> try norm_num
  cases Nat.ble z 131071 <;> simp <;> try norm_num
  cases Nat.ble z 524287 <;> simp <;> try norm_num
  cases Nat.ble z 2147483647 <;> simp <;> try norm_num
  cases Nat.ble z 2305843009213693951 <;> simp <;> norm_num

private lemma eDen_pos (z : ℕ) : 0 < eDen z := by
  unfold eDen
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp
  cases Nat.ble z 2305843009213693951 <;> simp

private lemma eFor_sound {z : ℕ} (hz : 44 ≤ z) (k : Fin (eFor z)) :
    let q := 2 ^ k.val - 1
    q < z ∨ ¬ q.Prime := by
  have h89 := eFor_le_89 z
  have hk := k.isLt
  change 2 ^ k.val - 1 < z ∨ ¬ Nat.Prime (2 ^ k.val - 1)
  rcases mersenne_table ⟨k.val, by omega⟩ with h | h | ⟨ha, hb, hd⟩
  · exact Or.inl (lt_of_lt_of_le h hz)
  · change k.val ∈ ([7, 13, 17, 19, 31, 61] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk ⊢
      have := (nble_f z 127).mp c1; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      have := (nble_f z 8191).mp c2; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      have := (nble_f z 131071).mp c3; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      have := (nble_f z 524287).mp c4; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      cases c5 : Nat.ble z 2147483647 <;> simp [c5] at hk
      have := (nble_f z 2147483647).mp c5; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      cases c5 : Nat.ble z 2147483647 <;> simp [c5] at hk
      cases c6 : Nat.ble z 2305843009213693951 <;> simp [c6] at hk
      have := (nble_f z 2305843009213693951).mp c6; omega
  · right
    intro hp
    have ht := (Nat.dvd_prime hp).mp hd
    change 1 < factor k.val at ha
    change factor k.val < 2 ^ k.val - 1 at hb
    change factor k.val = 1 ∨ factor k.val = 2 ^ k.val - 1 at ht
    omega

private def lookupNat (xs a : List ℕ) (f : ℕ) : ℕ :=
  ((xs.zip a).lookup f).getD 0

private lemma lookupNat_cons_eq (f cf : ℕ) (xs a : List ℕ) :
    lookupNat (f :: xs) (cf :: a) f = cf := by
  simp [lookupNat]

private lemma lookupNat_cons_ne {f g : ℕ} (hne : g ≠ f) (cf : ℕ) (xs a : List ℕ) :
    lookupNat (f :: xs) (cf :: a) g = lookupNat xs a g := by
  have hb : (g == f) = false := beq_false_of_ne hne
  simp [lookupNat, List.lookup, hb]

private lemma lookupNat_mem {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length)
    {f : ℕ} (hf : f ∈ xs) : lookupNat xs a f ∈ a := by
  induction xs generalizing a with
  | nil => simp at hf
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.nodup_cons] at hn
      rcases List.mem_cons.mp hf with rfl | hf'
      · rw [lookupNat_cons_eq]; exact List.mem_cons_self
      · have hne : f ≠ x := fun e => hn.1 (e ▸ hf')
        rw [lookupNat_cons_ne hne]
        exact List.mem_cons_of_mem _ (ih hn.2 (by simpa using hlen) hf')

private lemma sum_lookupNat_eq {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length) :
    (∑ f ∈ xs.toFinset, lookupNat xs a f) = a.sum := by
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.nodup_cons] at hn
      have hxnot : x ∉ xs.toFinset := by simpa using hn.1
      rw [List.toFinset_cons, Finset.sum_insert hxnot, lookupNat_cons_eq, List.sum_cons]
      congr 1
      have hcongr : ∑ f ∈ xs.toFinset, lookupNat (x :: xs) (c :: cs) f =
          ∑ f ∈ xs.toFinset, lookupNat xs cs f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : f ≠ x := fun e => hxnot (e ▸ hf)
        exact lookupNat_cons_ne hne c xs cs
      rw [hcongr]
      exact ih hn.2 (by simpa using hlen)

private lemma checkChargeLoop_sound {z H M2 s : ℕ} :
    ∀ {fuel v : ℕ}, 2 ≤ v → checkChargeLoop z H M2 s fuel v = true →
      ∀ j : ℕ, let q := 2 ^ j * v - 1
        z ≤ q → q ≤ H → q.Prime → M2 ≤ s * (q - 1)
  | 0, v, hv, hok, j => by
    intro q _ hqH _
    simp only [checkChargeLoop, nblt_t, nsub] at hok
    have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
    dsimp only [q] at hqH
    omega
  | Nat.succ fuel, v, hv, hok, j => by
    unfold checkChargeLoop at hok
    simp only [nsub, nmul] at hok
    by_cases hH : H < v - 1
    · intro q _ hqH _
      have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
      dsimp only [q] at hqH
      omega
    · rw [(nblt_f H (v - 1)).mpr hH, cond_false] at hok
      by_cases hz : v - 1 < z
      · rw [(nblt_t (v - 1) z).mpr hz, cond_true] at hok
        by_cases h256 : 256 * v - 1 < z
        · rw [(nblt_t (256 * v - 1) z).mpr h256, cond_true] at hok
          intro q hqz hqH hqp
          by_cases hj8 : j < 8
          · have hp8 : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
            have hle : 2 ^ j * v ≤ 128 * v := by
              have : 2 ^ 7 = 128 := by decide
              rw [this] at hp8
              exact Nat.mul_le_mul_right v hp8
            dsimp only [q] at hqz
            omega
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 256 * v) (by omega) hok j'
            have heq : 2 ^ (j' + 8) * v = 2 ^ j' * (256 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp
        · rw [(nblt_f (256 * v - 1) z).mpr h256, cond_false] at hok
          cases j with
          | zero =>
            intro q hqz _ _
            simp only [q, pow_zero, one_mul] at hqz
            omega
          | succ j' =>
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 2 * v) (by omega) hok j'
            intro q hqz hqH hqp
            have heq : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp
      · rw [(nblt_f (v - 1) z).mpr hz, cond_false] at hok
        by_cases hcut : M2 ≤ s * (v - 1 - 1)
        · intro q _ _ _
          have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
          have hsub : v - 1 - 1 ≤ q - 1 := by dsimp only [q]; omega
          exact hcut.trans (Nat.mul_le_mul_left s hsub)
        · rw [(nble_f M2 _).mpr hcut, cond_false, Bool.and_eq_true] at hok
          cases j with
          | zero =>
            intro q _ _ hqp
            simp only [q, pow_zero, one_mul] at hqp
            exact absurd hqp (not_prime_of_isComp hok.1)
          | succ j' =>
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 2 * v) (by omega) hok.2 j'
            intro q hqz hqH hqp
            have heq : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp

private lemma checkChargesRec_sound {z H M2 : ℕ} :
    ∀ {xs a : List ℕ} {p s : ℕ},
      xs.Nodup → xs.length = a.length → (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      checkChargesRec z H M2 xs a p s = true →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        let P := p * (∏ f ∈ U, f)
        let S := s + (∑ f ∈ U, lookupNat xs a f)
        1 < P →
        ∀ j : ℕ, let q := 2 ^ j * (2 * P) - 1
          z ≤ q → q ≤ H → q.Prime → M2 ≤ S * (q - 1)
  | [], [], p, s, _, _, _, hp, hok, U, hU => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro P S hP1 j q hqz hqH hqp
    have hP0 : P = p := by simp [P]
    have hS0 : S = s := by simp [S]
    have hq0 : q = 2 ^ j * (2 * p) - 1 := by simp [q, hP0]
    rw [hP0] at hP1
    rw [hq0] at hqz hqH hqp ⊢
    rw [hS0]
    unfold checkChargesRec at hok
    simp only [nmul] at hok
    rw [(nblt_t 1 p).mpr hP1, cond_true] at hok
    exact checkChargeLoop_sound (by omega) hok j hqz hqH hqp
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | f :: xs, cf :: a, p, s, hn, hlen, hgt, hp, hok, U, hU => by
    rw [List.nodup_cons] at hn
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hlen' : xs.length = a.length := by simpa using hlen
    unfold checkChargesRec at hok
    simp only [Bool.and_eq_true, nmul, nsub, nadd] at hok
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    have hsum_congr : ∑ g ∈ U.erase f, lookupNat (f :: xs) (cf :: a) g =
        ∑ g ∈ U.erase f, lookupNat xs a g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      exact lookupNat_cons_ne (Finset.mem_erase.mp hg).1 cf xs a
    by_cases hf : f ∈ U
    · intro P S hP1 j q hqz hqH hqp
      have hPeq : P = (f * p) * ∏ g ∈ U.erase f, g := by
        dsimp only [P]
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hSeq : S = (cf + s) + ∑ g ∈ U.erase f, lookupNat xs a g := by
        dsimp only [S]
        conv_lhs => rw [← Finset.insert_erase hf, Finset.sum_insert (by simp), lookupNat_cons_eq, hsum_congr]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      by_cases hprune : H < 2 * (f * p) - 1
      · have hle1 : f * p ≤ P := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        have hle2 : 2 * P ≤ 2 ^ j * (2 * P) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
        dsimp only [q] at hqH
        omega
      · have hok2 := hok.2
        rw [(nblt_f H (2 * (f * p) - 1)).mpr hprune, cond_false] at hok2
        by_cases hpaid : M2 ≤ (cf+s) * (max z (2*(f*p)-1)-1)
        · have hp_le : f*p ≤ P := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
          have hpow : 2*P ≤ 2^j*(2*P) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
          have hqlo : max z (2*(f*p)-1) ≤ q := by
            apply max_le hqz
            dsimp only [q]
            omega
          have hcost : cf+s ≤ S := by rw [hSeq]; omega
          exact hpaid.trans (Nat.mul_le_mul hcost (Nat.sub_le_sub_right hqlo 1))
        · rw [(nble_f M2 ((cf+s)*(max z (2*(f*p)-1)-1))).mpr hpaid, cond_false] at hok2
          have hfp_ge : 1 ≤ f * p := by nlinarith
          have hP1' : 1 < (f * p) * ∏ g ∈ U.erase f, g := hPeq ▸ hP1
          have hres := checkChargesRec_sound hn.2 hlen' hgt_xs hfp_ge hok2 hsub hP1' j
          simp only [← hPeq, ← hSeq] at hres
          exact hres hqz hqH hqp
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub hsum_congr
      intro P S hP1 j q hqz hqH hqp
      have hSeq : S = s + ∑ g ∈ U, lookupNat xs a g := by dsimp only [S]; rw [hsum_congr]
      have hres := checkChargesRec_sound hn.2 hlen' hgt_xs hp hok.1 hsub hP1 j
      rw [← hSeq] at hres
      exact hres hqz hqH hqp

private lemma checkCongRec_sound {lo hi : ℕ} :
    ∀ {xs : List ℕ} {p : ℕ},
      (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      checkCongRec lo hi xs p = true →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        let q := 6 * (p * (∏ f ∈ U, f)) - 1
        lo ≤ q → q ≤ hi → q % 2097152 = 1 → ¬ q.Prime
  | [], p, _, _, hok, U, hU => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro q hlo hhi hmod hqp
    dsimp only [q] at hlo hhi hmod hqp
    simp only [Finset.prod_empty, mul_one] at hlo hhi hmod hqp
    unfold checkCongRec at hok
    simp only [Bool.or_eq_true, nblt_t, Bool.not_eq_true', nbeq_f, nsub, nmul, nmod] at hok
    rcases hok with h1 | h2 | h3 | h4
    · omega
    · omega
    · exact h3 hmod
    · exact not_prime_of_isComp h4 hqp
  | f :: xs, p, hgt, hp, hok, U, hU => by
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    unfold checkCongRec at hok
    simp only [Bool.and_eq_true, nmul, nsub] at hok
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    by_cases hf : f ∈ U
    · intro q hlo hhi hmod hqp
      have hPeq : p * (∏ g ∈ U, g) = (f * p) * (∏ g ∈ U.erase f, g) := by
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      by_cases hprune : hi < 6 * (f * p) - 1
      · have hle : f * p ≤ p * (∏ g ∈ U, g) := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        dsimp only [q] at hhi
        omega
      · have hok2 := hok.2
        rw [(nblt_f hi (6 * (f * p) - 1)).mpr hprune, cond_false] at hok2
        have hfp_ge : 1 ≤ f * p := by nlinarith
        have hres := checkCongRec_sound hgt_xs hfp_ge hok2 hsub
        rw [← hPeq] at hres
        exact hres hlo hhi hmod hqp
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub
      exact checkCongRec_sound hgt_xs hp hok.1 hsub

private lemma mem_genChildrenLoop_of_mem {b z : ℕ} {vs : List ℕ} :
    ∀ {fuel D2 v : ℕ} {acc : List (ℕ × ℕ × List ℕ)} {x},
      x ∈ acc → x ∈ genChildrenLoop b z vs fuel D2 v acc
  | 0, _, _, _, _, hx => hx
  | Nat.succ fuel, D2, v, acc, x, hx => by
    unfold genChildrenLoop
    simp only [nsub, nmul]
    by_cases hzy : z ≤ v - 1
    · rw [(nble_t z (v - 1)).mpr hzy, cond_true]; exact hx
    · rw [(nble_f z (v - 1)).mpr hzy, cond_false]
      by_cases h256 : 256 * v - 1 ≤ b
      · rw [(nble_t (256 * v - 1) b).mpr h256, cond_true]
        exact mem_genChildrenLoop_of_mem hx
      · rw [(nble_f (256 * v - 1) b).mpr h256, cond_false]
        apply mem_genChildrenLoop_of_mem
        cases (Nat.blt b (v - 1) && (!isExcluded (v - 1) && !isComp (v - 1)))
        · simpa using hx
        · simpa using List.mem_cons_of_mem _ hx

private lemma genChildrenLoop_complete {b z : ℕ} {vs : List ℕ} :
    ∀ {fuel D2 v : ℕ} {acc : List (ℕ × ℕ × List ℕ)} {j : ℕ},
      j < fuel →
      let y := 2 ^ j * v - 1
      b < y → y < z → y.Prime → y ∉ ({23, 137, 547} : Finset ℕ) →
      (y, 2 ^ j * D2, y :: vs) ∈ genChildrenLoop b z vs fuel D2 v acc
  | 0, _, _, _, _, hj => by omega
  | Nat.succ fuel, D2, v, acc, j, hj => by
    intro y hby hyz hyp hyex
    have hnotz : ¬ z ≤ v - 1 := by
      have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
      dsimp only [y] at hyz
      omega
    unfold genChildrenLoop
    simp only [nsub, nmul]
    rw [(nble_f z (v - 1)).mpr hnotz, cond_false]
    by_cases h256 : 256 * v - 1 ≤ b
    · rw [(nble_t (256 * v - 1) b).mpr h256, cond_true]
      by_cases hj8 : j < 8
      · have hp8 : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hle : 2 ^ j * v ≤ 128 * v := by
          have : 2 ^ 7 = 128 := by decide
          rw [this] at hp8
          exact Nat.mul_le_mul_right v hp8
        dsimp only [y] at hby
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
        have heq1 : 2 ^ (j' + 8) * v = 2 ^ j' * (256 * v) := by ring
        have heq2 : 2 ^ (j' + 8) * D2 = 2 ^ j' * (256 * D2) := by ring
        rw [heq2]
        have hy' : y = 2 ^ j' * (256 * v) - 1 := by simp [y, heq1]
        rw [hy'] at hby hyz hyp hyex ⊢
        exact genChildrenLoop_complete (fuel := fuel) (by omega) hby hyz hyp hyex
    · rw [(nble_f (256 * v - 1) b).mpr h256, cond_false]
      cases j with
      | zero =>
        have hy_eq : y = v - 1 := by simp [y]
        have hcond1 : Nat.blt b (v - 1) = true := (nblt_t b (v - 1)).mpr (hy_eq ▸ hby)
        have hcond2 : isExcluded (v - 1) = false := by
          rw [← hy_eq]
          have hne : y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 := by
            simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hyex
          unfold isExcluded
          simp [hne.1, hne.2.1, hne.2.2]
        have hcond3 : isComp (v - 1) = false := by
          cases hc : isComp (v - 1) with
          | false => rfl
          | true => exact absurd (hy_eq ▸ hyp) (not_prime_of_isComp hc)
        apply mem_genChildrenLoop_of_mem
        rw [hcond1, hcond2, hcond3]
        simp only [Bool.not_false, Bool.and_self, cond_true, pow_zero, one_mul, ← hy_eq]
        exact List.mem_cons_self
      | succ j' =>
        have heq1 : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
        have heq2 : 2 ^ (j' + 1) * D2 = 2 ^ j' * (2 * D2) := by ring
        rw [heq2]
        have hy' : y = 2 ^ j' * (2 * v) - 1 := by simp [y, heq1]
        rw [hy'] at hby hyz hyp hyex ⊢
        exact genChildrenLoop_complete (fuel := fuel) (Nat.lt_of_succ_lt_succ hj) hby hyz hyp hyex

private lemma mem_genChildrenRec_of_mem {b D z : ℕ} :
    ∀ {xs : List ℕ} {p : ℕ} {vs : List ℕ} {acc : List (ℕ × ℕ × List ℕ)} {x},
      x ∈ acc → x ∈ genChildrenRec b D z xs p vs acc
  | [], _, _, _, _, hx => mem_genChildrenLoop_of_mem hx
  | f :: xs, p, vs, acc, x, hx => by
    unfold genChildrenRec
    simp only [nmul, nsub]
    have h1 := mem_genChildrenRec_of_mem (b := b) (D := D) (z := z) (xs := xs) (p := p) (vs := f :: vs) hx
    by_cases hpr : z ≤ 2 * (f * p) - 1
    · rw [(nble_t z (2 * (f * p) - 1)).mpr hpr, cond_true]; exact h1
    · rw [(nble_f z (2 * (f * p) - 1)).mpr hpr, cond_false]
      exact mem_genChildrenRec_of_mem (b := b) (D := D) (z := z) h1

private lemma genChildrenRec_complete {b D z : ℕ} (hz : z < BOUND128) :
    ∀ {xs : List ℕ} {p : ℕ} {vs : List ℕ} {acc : List (ℕ × ℕ × List ℕ)},
      xs.Nodup → vs.Nodup → (∀ x ∈ xs, x ∉ vs) → (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        ∀ {k : ℕ}, 1 ≤ k →
          let y := 2 ^ k * (p * (∏ f ∈ U, f)) - 1
          b < y → y < z → y.Prime → y ∉ ({23, 137, 547} : Finset ℕ) →
          ∃ vs', (y, D * 2 ^ k, y :: vs') ∈ genChildrenRec b D z xs p vs acc ∧
            vs'.toFinset = vs.toFinset ∪ (xs.toFinset \ U) ∧ vs'.Nodup
  | [], p, vs, acc, _, hnv, _, _, hp, U, hU, k, hk => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro y hby hyz hyp hyex
    have hy0 : y = 2 ^ k * p - 1 := by simp [y]
    rw [hy0] at hby hyz hyp hyex ⊢
    refine ⟨vs, ?_, by simp, hnv⟩
    unfold genChildrenRec
    simp only [nmul]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj128 : j < 128 := by
      by_contra hge
      have h128 : 128 ≤ j := by omega
      have hpow : 2 ^ 128 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h128
      have hbig : 2 ^ 128 ≤ 2 ^ (j + 1) * p - 1 := by
        have h1 : 2 ^ (j + 1) * p = 2 * (2 ^ j * p) := by ring
        rw [h1]
        have h2 : 2 ^ 128 ≤ 2 ^ j * p := hpow.trans (Nat.le_mul_of_pos_right _ hp)
        omega
      change 2 ^ (j + 1) * p - 1 < z at hyz
      rw [bound128_pow2] at hz
      omega
    have heq1 : 2 ^ (j + 1) * p = 2 ^ j * (2 * p) := by ring
    have heq2 : D * 2 ^ (j + 1) = 2 ^ j * (2 * D) := by ring
    rw [heq2, heq1]
    rw [heq1] at hby hyz hyp hyex
    exact genChildrenLoop_complete hj128 hby hyz hyp hyex
  | f :: xs, p, vs, acc, hnx, hnv, hdisj, hgt, hp, U, hU, k, hk => by
    rw [List.nodup_cons] at hnx
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hf_not_vs : f ∉ vs := hdisj f List.mem_cons_self
    have hdisj_xs : ∀ x ∈ xs, x ∉ vs := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    intro y hby hyz hyp hyex
    unfold genChildrenRec
    simp only [nmul, nsub]
    by_cases hf : f ∈ U
    · have hPeq : p * (∏ g ∈ U, g) = (f * p) * (∏ g ∈ U.erase f, g) := by
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      have hnotpr : ¬ z ≤ 2 * (f * p) - 1 := by
        have hle1 : f * p ≤ p * (∏ g ∈ U, g) := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        have hle2 : 2 ≤ 2 ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have hle3 : 2 * (f * p) ≤ 2 ^ k * (p * (∏ g ∈ U, g)) := Nat.mul_le_mul hle2 hle1
        dsimp only [y] at hyz
        omega
      rw [(nble_f z (2 * (f * p) - 1)).mpr hnotpr, cond_false]
      have hfp_ge : 1 ≤ f * p := by nlinarith
      have hy' : y = 2 ^ k * ((f * p) * (∏ g ∈ U.erase f, g)) - 1 := by simp [y, hPeq]
      rw [hy'] at hby hyz hyp hyex ⊢
      obtain ⟨vs', hmem, hset, hnodup⟩ :=
        genChildrenRec_complete hz hnx.2 hnv hdisj_xs hgt_xs hfp_ge hsub hk hby hyz hyp hyex
      refine ⟨vs', hmem, ?_, hnodup⟩
      rw [hset]
      ext x
      by_cases e : x = f
      · subst x; simp [hf, hf_not_vs, hnx.1]
      · simp [e]
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub
      have hnv' : (f :: vs).Nodup := List.nodup_cons.mpr ⟨hf_not_vs, hnv⟩
      have hdisj' : ∀ x ∈ xs, x ∉ f :: vs := by
        intro x hx hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hnx.1 hx
        · exact hdisj_xs x hx hmem'
      obtain ⟨vs', hmem, hset, hnodup⟩ :=
        genChildrenRec_complete hz hnx.2 hnv' hdisj' hgt_xs hp hsub hk hby hyz hyp hyex
      refine ⟨vs', ?_, ?_, hnodup⟩
      · by_cases hpr : z ≤ 2 * (f * p) - 1
        · rw [(nble_t z (2 * (f * p) - 1)).mpr hpr, cond_true]; exact hmem
        · rw [(nble_f z (2 * (f * p) - 1)).mpr hpr, cond_false]
          exact mem_genChildrenRec_of_mem hmem
      · rw [hset]
        ext x
        by_cases e : x = f
        · subst x; simp [hf]
        · simp [e]

private lemma budget_rat_of_nat {K D z H M sx : ℕ}
    (hK : 0 < K) (hD : D < 2 * K) (hM : 0 < M)
    (hlt :
      ((eDen z * M * (2 * K) + (8 * max 2097153 (min H (6 * z - 1)) * M * (2 * K) +
        sx * max 2097153 (min H (6 * z - 1)) * eDen z * (2 * K))) * P100 +
        max 2097153 (min H (6 * z - 1)) * eDen z * M * (2 * K)) <
      (2 * K - D) * max 2097153 (min H (6 * z - 1)) * eDen z * M * P100) :
    (1 : ℚ) / (max 2097153 (min H (6 * z - 1)) : ℕ) +
      8 / (3 * ((2 : ℚ) ^ (eFor z) - 2)) + ((sx : ℚ) / (M : ℚ)) <
      1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (2 : ℚ) ^ 100 := by
  set cap : ℕ := max 2097153 (min H (6 * z - 1))
  set E : ℕ := eDen z
  have hcap_pos : (0 : ℚ) < (cap : ℚ) := by
    have : 0 < cap := lt_of_lt_of_le (by decide : 0 < 2097153) (le_max_left _ _)
    exact_mod_cast this
  have hE_pos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast eDen_pos z
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hP_pos : (0 : ℚ) < (P100 : ℚ) := by
    have : 0 < P100 := by decide
    exact_mod_cast this
  rw [← eDen_eq z]
  have hP100 : (P100 : ℚ) = (2 : ℚ) ^ 100 := by
    rw [p100_eq]; push_cast; rfl
  rw [← hP100]
  have hltQ :
      (((E * M * (2 * K) + (8 * cap * M * (2 * K) + sx * cap * E * (2 * K))) * P100 +
        cap * E * M * (2 * K) : ℕ) : ℚ) <
      (((2 * K - D) * cap * E * M * P100 : ℕ) : ℚ) := by
    exact_mod_cast hlt
  have hsubQ : ((2 * K - D : ℕ) : ℚ) = 2 * (K : ℚ) - (D : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hD)]; push_cast; rfl
  push_cast at hltQ
  rw [hsubQ] at hltQ
  have hden : (0 : ℚ) < (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) * (P100 : ℚ) := by
    positivity
  have hdiff :
      (1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (P100 : ℚ)) -
        ((1 : ℚ) / (cap : ℚ) + 8 / (E : ℚ) + (sx : ℚ) / (M : ℚ)) =
      (((2 * (K : ℚ) - (D : ℚ)) * (cap : ℚ) * (E : ℚ) * (M : ℚ) * (P100 : ℚ)) -
        (((E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
          (8 * (cap : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
            (sx : ℚ) * (cap : ℚ) * (E : ℚ) * (2 * (K : ℚ)))) * (P100 : ℚ) +
          (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)))) /
      ((cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) * (P100 : ℚ)) := by
    field_simp [hcap_pos.ne', hE_pos.ne', hM_pos.ne', hK_pos.ne', hP_pos.ne']
    ring
  have hnum : (0 : ℚ) <
      ((2 * (K : ℚ) - (D : ℚ)) * (cap : ℚ) * (E : ℚ) * (M : ℚ) * (P100 : ℚ)) -
        (((E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
          (8 * (cap : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
            (sx : ℚ) * (cap : ℚ) * (E : ℚ) * (2 * (K : ℚ)))) * (P100 : ℚ) +
          (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ))) := by linarith
  have hpos : (0 : ℚ) <
      (1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (P100 : ℚ)) -
        ((1 : ℚ) / (cap : ℚ) + 8 / (E : ℚ) + (sx : ℚ) / (M : ℚ)) := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

private abbrev W (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  c = 0 ∧ ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = X ∧
    (∀ x ∈ xs, 1 < x ∧ x ≤ b) ∧ Valid l b D xs

theorem derive_of_valid {l b D : ℕ} {xs : List ℕ} (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, 1 < x ∧ x ≤ b) (hroot : Valid l b D xs) :
    MathFleet.W114.Derives l b 0 D xs.toFinset := by
  apply MathFleet.W114.hasWitness_derives
  refine ⟨W, ⟨rfl, xs, hn, rfl, hb, hroot⟩, ?_, ?_⟩
  · rintro b c D X ⟨_, xs, _, _, _, hv⟩
    cases hv
  rintro l b c D X ⟨rfl, xs, hn, rfl, hb, hv⟩
  dsimp only
  have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]
  have hgt : ∀ x ∈ xs, 1 < x := fun x hx => (hb x hx).1
  have hprod_pos : 0 < xs.prod := by
    rw [← hp]
    exact Finset.prod_pos fun f hf => by
      have := hgt f (List.mem_toFinset.mp hf)
      omega
  cases hv with
  | base hbase =>
    left
    rw [hp]
    omega
  | @step _ _ _ _ z H M a hok hch =>
    unfold checkNode at hok
    simp only [Bool.and_eq_true, nble_t, nblt_t, nbeq_t, nadd, nsub, nmul,
      listProd_eq, listSum_eq] at hok
    obtain ⟨hz44, hz72, hH2, hMpos, hlen, hDK, hfloor, hbud, hcong, hcharge⟩ := hok
    let cost : ℕ → ℚ := fun f => (lookupNat xs a f : ℚ) / (M : ℚ)
    right
    refine ⟨z, H, eFor z, cost, 2 / ((H : ℚ) - 1),
      two_le_eFor z, hH2, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]
      have hKpos : (0 : ℚ) < ((3 * xs.prod : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 3 * xs.prod)
      have hDKQ : (D : ℚ) ≤ 2 * ((3 * xs.prod : ℕ) : ℚ) := by
        have : D ≤ 2 * (3 * xs.prod) := by omega
        exact_mod_cast this
      have hdiv : (D : ℚ) / ((3 * xs.prod : ℕ) : ℚ) ≤ 2 := (div_le_iff₀ hKpos).mpr hDKQ
      linarith
    · intro f hf
      have hmem := lookupNat_mem hn hlen (List.mem_toFinset.mp hf)
      have hle : 2 * M ≤ lookupNat xs a f * (H - 1) := checkFloor_sound hfloor _ hmem
      have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hH1posQ : (0 : ℚ) < ((H : ℚ) - 1) := by
        have : (1 : ℚ) < (H : ℚ) := by exact_mod_cast (by omega : 1 < H)
        linarith
      have hleQ : (2 : ℚ) * (M : ℚ) ≤ (lookupNat xs a f : ℚ) * ((H : ℚ) - 1) := by
        have h1 : ((2 * M : ℕ) : ℚ) ≤ ((lookupNat xs a f * (H - 1) : ℕ) : ℚ) := by exact_mod_cast hle
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ H)] at h1
        simpa using h1
      change 2 / ((H : ℚ) - 1) ≤ (lookupNat xs a f : ℚ) / (M : ℚ)
      rw [div_le_div_iff₀ hH1posQ hMposQ]
      exact hleQ
    · intro k
      exact (eFor_sound hz44 k).imp_right Or.inl
    · intro j U hU hj hlo hhi hm hq
      have hj1 : j.val = 1 := by have := j.isLt; omega
      rw [hj1] at hlo hhi hm hq
      simp only [show (2 : ℕ) ^ 1 * 3 ^ 1 = 6 by decide] at hlo hhi hm hq
      unfold checkCong at hcong
      simp only [nadd, nsub] at hcong
      by_cases hfast : max (z - 1) H < 2097152 ∧ 1 < min (b + 1) z
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hhi hfast.1)] at hm
        omega
      · have hbf : (Nat.blt (max (z - 1) H) 2097152 && Nat.blt 1 (min (b + 1) z)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h1 : max (z - 1) H < 2097152
          · right; exact (nblt_f 1 (min (b + 1) z)).mpr (fun h2 => hfast ⟨h1, h2⟩)
          · left; exact (nblt_f (max (z - 1) H) 2097152).mpr h1
        rw [hbf, cond_false] at hcong
        have hres := checkCongRec_sound hgt le_rfl hcong (Finset.mem_powerset.mp hU)
        simp only [one_mul] at hres
        exact hres hlo hhi hm hq
    · intro k j U hU hk hlo hhi hq hnon
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hne : U.Nonempty := hnon.resolve_left (by simp)
      simp only [hj0, pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add] at hlo hhi hq ⊢
      have hp1 : 1 < ∏ f ∈ U, f := by
        obtain ⟨u0, hu0⟩ := hne
        have hu0gt : 1 < u0 := hgt u0 (List.mem_toFinset.mp (Finset.mem_powerset.mp hU hu0))
        have hrest : 1 ≤ ∏ f ∈ U.erase u0, f :=
          Finset.one_le_prod' fun f hf => by
            have := hgt f (List.mem_toFinset.mp (Finset.mem_powerset.mp hU (Finset.mem_of_mem_erase hf)))
            omega
        rw [← Finset.mul_prod_erase U _ hu0]
        nlinarith
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.val ≠ 0)
      rw [hj'] at hlo hhi hq ⊢
      have heq : 2 ^ (j' + 1) * (∏ f ∈ U, f) = 2 ^ j' * (2 * (1 * (∏ f ∈ U, f))) := by ring
      have hnat := checkChargesRec_sound hn hlen hgt le_rfl hcharge (Finset.mem_powerset.mp hU) (by simpa using hp1) j'
      simp only [heq] at hlo hhi hq
      have hMle := hnat hlo hhi hq
      simp only [zero_add, ← heq] at hMle hq
      set q := 2 ^ (j' + 1) * (∏ f ∈ U, f) - 1
      have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hq1 : 1 < q := hq.one_lt
      have hq1posQ : (0 : ℚ) < ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
        linarith
      have hsumQ : (∑ f ∈ U, cost f) = ((∑ f ∈ U, lookupNat xs a f : ℕ) : ℚ) / (M : ℚ) := by
        simp only [cost, ← Finset.sum_div, Nat.cast_sum]
      rw [hsumQ, div_le_div_iff₀ hq1posQ hMposQ]
      have hMleQ : ((2 * M : ℕ) : ℚ) ≤ (((∑ f ∈ U, lookupNat xs a f) * (q - 1) : ℕ) : ℚ) := by
        exact_mod_cast hMle
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at hMleQ
      simpa using hMleQ
    · rw [hp]
      have hsumQ : (∑ f ∈ xs.toFinset, cost f) = (a.sum : ℚ) / (M : ℚ) := by
        simp only [cost, ← Finset.sum_div, ← Nat.cast_sum, sum_lookupNat_eq hn hlen]
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_one, hsumQ]
      have hKpos : 0 < 3 * xs.prod := by omega
      have hDK' : D < 2 * (3 * xs.prod) := by omega
      have hbud' :
          ((eDen z * M * (2 * (3 * xs.prod)) +
            (8 * max 2097153 (min H (6 * z - 1)) * M * (2 * (3 * xs.prod)) +
              a.sum * max 2097153 (min H (6 * z - 1)) * eDen z * (2 * (3 * xs.prod)))) * P100 +
            max 2097153 (min H (6 * z - 1)) * eDen z * M * (2 * (3 * xs.prod))) <
          (2 * (3 * xs.prod) - D) * max 2097153 (min H (6 * z - 1)) * eDen z * M * P100 := by
        have h6 : 2 * (3 * xs.prod) = 6 * xs.prod := by ring
        rw [h6]
        exact hbud
      exact budget_rat_of_nat hKpos hDK' hMpos hbud'
    · intro k j U hU hk hlo hhi hq hex
      have hj0 : j.val = 0 := by have := j.isLt; omega
      simp only [hj0, Nat.sub_zero, pow_zero, mul_one] at hlo hhi hq hex ⊢
      set y := 2 ^ k.val * (∏ f ∈ U, f) - 1
      have hdisj : ∀ x ∈ xs, x ∉ ([] : List ℕ) := by simp
      have hy1 : y = 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := by simp [y]
      have hlo1 : b < 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := hy1 ▸ hlo
      have hhi1 : 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 < z := hy1 ▸ hhi
      have hq1 : (2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1).Prime := hy1 ▸ hq
      have hex1 : 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 ∉ ({23, 137, 547} : Finset ℕ) := hy1 ▸ hex
      obtain ⟨vs', hmem, hset, hnv⟩ :=
        genChildrenRec_complete hz72 hn List.nodup_nil hdisj hgt le_rfl
          (Finset.mem_powerset.mp hU) hk hlo1 hhi1 hq1 hex1
      rw [← hy1] at hmem
      have hset' : vs'.toFinset = xs.toFinset \ U := by simpa using hset
      have hvb : ∀ f ∈ vs', 1 < f ∧ f ≤ b := by
        intro f hf
        have hf' := List.mem_toFinset.mpr hf
        rw [hset'] at hf'
        exact hb f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf').1)
      have hgap : ¬ z ≤ b+1 := by omega
      refine ⟨rfl, y :: vs', ?_, ?_, ?_, hch _ (by
        simpa only [genChildren, if_neg hgap] using hmem)⟩
      · refine List.nodup_cons.mpr ⟨fun hy => ?_, hnv⟩
        exact (not_le_of_gt hlo) (hvb y hy).2
      · ext x
        simp [hset']
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨hq.one_lt, le_rfl⟩
        · obtain ⟨hgt', hle'⟩ := hvb f hf'
          exact ⟨hgt', hle'.trans hlo.le⟩


/-- The conservative candidate enumeration used by the soundness theorem. -/
abbrev successorList := genChildren

/-- Boolean compositeness test used to reconstruct numerical witnesses. -/
abbrev compositeTest := isComp

theorem compositeTest_sound {q : ℕ} (h : compositeTest q = true) : ¬ q.Prime :=
  not_prime_of_isComp h

/-- Certified exponent for Mersenne candidates below a streamed cutoff. -/
abbrev certExponent := eFor

theorem certExponent_sound {z : ℕ} (hz : 44 ≤ z) (k : Fin (certExponent z)) :
    2^k.val-1 < z ∨ ¬(2^k.val-1).Prime :=
  eFor_sound hz k

/-- Integer validation of one zero-three charge assignment. -/
abbrev nodeTest := checkNode

/-- Greedy dyadic prices originally implemented by Julian Ibarz. -/
abbrev reconstructedGreedy := greedyA

end MathFleet.W114.ZeroThree

/- Executable positive-three rows, using the canonical rational price and edge
obligations. A supplied child list is checked independently of its generation. -/

open Finset

namespace MathFleet.W114.PositiveCheck

structure Prices where
  cutoff : ℕ
  horizon : ℕ
  exponent : ℕ
  denominator : ℕ
  rateNum : ℕ
  numerators : List ℕ

abbrev Child := ℕ × ℕ × ℕ × List ℕ

def childState (t : Child) : State :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.toFinset⟩

def lookupNum : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, n :: ns, f => if x = f then n else lookupNum xs ns f
  | _, _, _ => 0

def cost (xs : List ℕ) (p : Prices) (f : ℕ) : ℚ :=
  (lookupNum xs p.numerators f : ℚ) / p.denominator

def rate (p : Prices) : ℚ := (p.rateNum : ℚ) / p.denominator

private abbrev comp := ZeroThree.compositeTest

def CheckedBounds (b c D : ℕ) (xs : List ℕ) (p : Prices) : Prop :=
  let X := xs.toFinset
  let z := p.cutoff
  let H := p.horizon
  let e := p.exponent
  let K := 3^(c+1)*(∏ f ∈ X, f)
  (∀ x ∈ xs, 0 < x) ∧
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate p ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost xs p f) ∧
  (44 ≤ z ∧ e = ZeroThree.certExponent z) ∧
  (∀ j : Fin (c+2), ∀ U ∈ smallSubsets (max (z-1) H + 1) xs, let q := candidate 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → comp q = true) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U ∈ smallSubsets (H+1) xs,
   let q := candidate k j U
   1 ≤ k.val → z ≤ q → q ≤ H → (j.val ≠ 0 ∨ U.Nonempty) →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate p+∑f∈U,cost xs p f ∨ comp q = true) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate p+∑f∈X,cost xs p f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100

private def bothDec {P Q : Prop} (p : Decidable P) (q : Decidable Q) : Decidable (P ∧ Q) := by
  letI := p
  letI := q
  infer_instance

private instance (b c D : ℕ) (xs : List ℕ) (p : Prices) :
    Decidable (CheckedBounds b c D xs p) := by
  unfold CheckedBounds
  dsimp only
  repeat' apply bothDec
  all_goals infer_instance

private def nextLabels (y : ℕ) (xs : List ℕ) (U : Finset ℕ) : List ℕ :=
  y :: xs.filter (fun x => decide (x ∉ U))

private theorem mem_nextLabels {x y : ℕ} {xs : List ℕ} {U : Finset ℕ} :
    x ∈ nextLabels y xs U ↔ x ∈ insert y (xs.toFinset \ U) := by
  simp [nextLabels]

/-- Compare scalar fields and label membership directly. Computing equality of
a structure with a field of type Finset is avoided in the certificate evaluator. -/
private def Seen (b c D : ℕ) (ys : List ℕ) (cs : List Child) : Prop :=
  ∃ t ∈ cs, t.1 = b ∧ t.2.1 = c ∧ t.2.2.1 = D ∧
    (∀ x ∈ ys, x ∈ t.2.2.2) ∧ (∀ x ∈ t.2.2.2, x ∈ ys)

private instance (b c D : ℕ) (ys : List ℕ) (cs : List Child) : Decidable (Seen b c D ys cs) := by
  unfold Seen
  infer_instance

private theorem seen_sound {y c D : ℕ} {xs : List ℕ} {U : Finset ℕ} {cs : List Child}
    (h : Seen y c D (nextLabels y xs U) cs) :
    State.mk y c D (insert y (xs.toFinset \ U)) ∈ (cs.map childState).toFinset := by
  obtain ⟨t, ht, hb, hc, hD, hl, hr⟩ := h
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨t, ht, ?_⟩
  have hf : t.2.2.2.toFinset = insert y (xs.toFinset \ U) := by
    ext x
    exact ⟨fun hx => mem_nextLabels.mp (hr x (List.mem_toFinset.mp hx)),
      fun hx => List.mem_toFinset.mpr (hl x (mem_nextLabels.mpr hx))⟩
  change State.mk t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset = _
  rw [hb, hc, hD, hf]

def CheckedEdges (b c D : ℕ) (xs : List ℕ) (z : ℕ) (cs : List Child) : Prop :=
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U ∈ smallSubsets (z+1) xs,
    let y := candidate k j U
    1 ≤ k.val → b < y → y < z → y ∉ ({23,137,547}:Finset ℕ) →
    Seen y (c-j.val) (D*2^k.val) (nextLabels y xs U) cs ∨ comp y = true

private instance (b c D : ℕ) (xs : List ℕ) (z : ℕ) (cs : List Child) :
    Decidable (CheckedEdges b c D xs z cs) := by
  unfold CheckedEdges
  infer_instance

def rowCheck (b c D : ℕ) (xs : List ℕ) (p : Prices) (cs : List Child) : Bool :=
  decide (CheckedBounds b c D xs p ∧ CheckedEdges b c D xs p.cutoff cs)

theorem derive_of_checked {l b c D : ℕ} {xs : List ℕ} {p : Prices} {cs : List Child}
    (ok : rowCheck b c D xs p cs = true)
    (sub : ∀ t ∈ cs, Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) b c D xs.toFinset := by
  have hok : CheckedBounds b c D xs p ∧ CheckedEdges b c D xs p.cutoff cs :=
    of_decide_eq_true ok
  obtain ⟨⟨pos, he, hH, hD, hr, hcost, hm, hx, hq, hbudget⟩, hedges⟩ := hok
  apply derive_row (z := p.cutoff) (H := p.horizon) (e := p.exponent)
    (cost := cost xs p) (rate := rate p) (rows := (cs.map childState).toFinset)
  · refine ⟨he,hH,hD,hr,hcost,?_,?_,?_,hbudget⟩
    · intro k
      have hk : k.val < ZeroThree.certExponent p.cutoff := k.isLt.trans_le hm.2.le
      rcases ZeroThree.certExponent_sound hm.1 ⟨k.val, hk⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro j U hU
      dsimp only
      intro hj hlo hhi hmod
      exact ZeroThree.compositeTest_sound
        (hx j U (subset_of_candidate_le pos hU hhi) hj hlo hhi hmod)
    · intro k j U hU
      dsimp only
      intro hk hlo hhi hp hlabel
      exact (hq k j U (subset_of_candidate_le pos hU hhi) hk hlo hhi hlabel).resolve_right
        (fun h => ZeroThree.compositeTest_sound h hp)
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hp hne
    apply seen_sound
    exact (hedges k j U (subset_of_candidate_le pos hU hhi.le) hk hlo hhi hne).resolve_right
      (fun h => ZeroThree.compositeTest_sound h hp)
  · intro state hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact sub t ht

/-- A subset product together with the unused factors, in their original order. -/
private def choices (cap : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | x :: xs =>
    let rest := choices cap xs
    rest.map (fun a => (a.1, x :: a.2)) ++
      rest.filterMap (fun a => if x*a.1 ≤ cap then some (x*a.1, a.2) else none)

/-- Enumerate possible prime successors in the same ascending order as the
certificate stream. Primality of an extra successor is unnecessary for soundness. -/
def children (b c D : ℕ) (xs : List ℕ) (z : ℕ) : List Child :=
  let pairs := choices (z+1) xs
  let out := (List.range ((z+1).log2+1)).flatMap fun k =>
    if k = 0 then [] else (List.range (c+1)).flatMap fun j =>
      pairs.filterMap fun a =>
        let y := 2^k * 3^j * a.1 - 1
        if b < y ∧ y < z ∧ y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 ∧ comp y = false then
          some (y, c-j, D*2^k, MathFleet.W406.ProofSort.sort Nat.ble (y :: a.2))
        else none
  MathFleet.W406.ProofSort.sort (fun u v => Nat.ble u.1 v.1) out

end MathFleet.W114.PositiveCheck

/- Exact coverage of the pruned product/complement representation for certificate
rows. Each admissible subset of distinct positive labels occurs with its precise
complement, even if different subsets happen to have the same product. -/

open Finset

namespace MathFleet.W114.PositiveSelections

def choices (cap : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | x :: xs =>
    let rest := choices cap xs
    rest.map (fun a => (a.1, x :: a.2)) ++
      rest.filterMap (fun a => if x*a.1 ≤ cap then some (x*a.1, a.2) else none)

theorem choices_complete {cap : ℕ} {xs : List ℕ} {U : Finset ℕ}
    (hn : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x)
    (hs : U ⊆ xs.toFinset) (hc : (∏ f ∈ U, f) ≤ cap) :
    ∃ ys, (∏ f ∈ U, f, ys) ∈ choices cap xs ∧ ys.toFinset = xs.toFinset \ U := by
  induction xs generalizing U with
  | nil =>
    have hu : U = ∅ := le_antisymm (by simpa only [List.toFinset_nil] using hs) (Finset.empty_subset _)
    subst U
    exact ⟨[], by simp [choices], by simp⟩
  | cons x xs ih =>
    have hnod := List.nodup_cons.mp hn
    have hxs : x ∉ xs.toFinset := fun h => hnod.1 (List.mem_toFinset.mp h)
    have hp' : ∀ f ∈ xs, 0 < f := fun f hf => hp f (List.mem_cons_of_mem _ hf)
    by_cases hx : x ∈ U
    · let V := U.erase x
      have hV : V ⊆ xs.toFinset := by
        intro f hf
        have hf' := List.mem_cons.mp (List.mem_toFinset.mp (hs (Finset.mem_of_mem_erase hf)))
        exact List.mem_toFinset.mpr (hf'.resolve_left (Finset.mem_erase.mp hf).1)
      have he : (∏ f ∈ U, f) = x*(∏ f ∈ V, f) := (Finset.mul_prod_erase U id hx).symm
      have hpositive : 1 ≤ x := hp x (by simp)
      have hcap : (∏ f ∈ V, f) ≤ cap := by
        have hle := Nat.mul_le_mul_right (∏ f ∈ V, f) hpositive
        rw [one_mul, ← he] at hle
        exact hle.trans hc
      obtain ⟨ys, hmem, hset⟩ := ih hnod.2 hp' hV hcap
      refine ⟨ys, ?_, ?_⟩
      · rw [he]
        apply List.mem_append_right
        apply List.mem_filterMap.mpr
        exact ⟨(∏ f ∈ V, f, ys), hmem, by simp [← he, hc]⟩
      · rw [hset]
        ext f
        by_cases hf : f = x
        · subst f
          simp [V, hx, hxs]
        · simp [V, hf]
    · have hU : U ⊆ xs.toFinset := by
        intro f hf
        have hf' := List.mem_cons.mp (List.mem_toFinset.mp (hs hf))
        exact List.mem_toFinset.mpr (hf'.resolve_left (fun h => hx (h ▸ hf)))
      obtain ⟨ys, hmem, hset⟩ := ih hnod.2 hp' hU hc
      refine ⟨x::ys, ?_, ?_⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨(∏ f ∈ U, f, ys), hmem, rfl⟩
      · rw [List.toFinset_cons, hset, List.toFinset_cons]
        ext f
        by_cases hf : f = x
        · subst f
          simp [hx]
        · simp [hf]

abbrev Child := ℕ × ℕ × ℕ × List ℕ

def children (comp : ℕ → Bool) (b c D : ℕ) (xs : List ℕ) (z : ℕ) : List Child :=
  let pairs := choices (z+1) xs
  let out := (List.range ((z+1).log2+1)).flatMap fun k =>
    if k = 0 then [] else (List.range (c+1)).flatMap fun j =>
      pairs.filterMap fun a =>
        let y := 2^k * 3^j * a.1 - 1
        if b < y ∧ y < z ∧ y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 ∧ comp y = false then
          some (y, c-j, D*2^k, MathFleet.W406.ProofSort.sort Nat.ble (y :: a.2))
        else none
  MathFleet.W406.ProofSort.sort (fun u v => Nat.ble u.1 v.1) out

theorem children_cover {comp : ℕ → Bool} {b c D z : ℕ} {xs : List ℕ}
    {k : Fin ((z+1).log2+1)} {j : Fin (c+1)} {U : Finset ℕ}
    (hn : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x) (hs : U ⊆ xs.toFinset)
    (hk : 1 ≤ k.val) :
    let y := 2^k.val * 3^j.val * (∏ f ∈ U, f)-1
    b < y → y < z → y ∉ ({23,137,547} : Finset ℕ) → comp y = false →
    ∃ vs, (y,c-j.val,D*2^k.val,vs) ∈ children comp b c D xs z ∧
      vs.toFinset = insert y (xs.toFinset \ U) := by
  dsimp only
  let y := 2^k.val * 3^j.val * (∏ f ∈ U, f)-1
  change b < y → y < z → y ∉ ({23,137,547} : Finset ℕ) → comp y = false → _
  intro hb hz he hc
  have hn23 : y ≠ 23 := fun h => he (by simp [h])
  have hn137 : y ≠ 137 := fun h => he (by simp [h])
  have hn547 : y ≠ 547 := fun h => he (by simp [h])
  have hcap : (∏ f ∈ U, f) ≤ z+1 := by
    have ha : 1 ≤ 2^k.val * 3^j.val := Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^k.val * 3^j.val)
    have hm := Nat.mul_le_mul_right (∏ f ∈ U, f) ha
    rw [one_mul] at hm
    dsimp only [y] at hz
    omega
  obtain ⟨vs, hv, hs'⟩ := choices_complete hn hp hs hcap
  let sorted := MathFleet.W406.ProofSort.sort Nat.ble (y::vs)
  refine ⟨sorted, ?_, ?_⟩
  · unfold children
    simp only [MathFleet.W406.ProofSort.mem_sort]
    apply List.mem_flatMap.mpr
    refine ⟨k.val, List.mem_range.mpr k.isLt, ?_⟩
    rw [if_neg (by omega : k.val ≠ 0)]
    apply List.mem_flatMap.mpr
    refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨(∏ f ∈ U, f, vs), hv, ?_⟩
    change (if b < y ∧ y < z ∧ y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 ∧ comp y = false then
      some (y, c-j.val, D*2^k.val, sorted) else none) = _
    rw [if_pos ⟨hb,hz,hn23,hn137,hn547,hc⟩]
  · change sorted.toFinset = insert y (xs.toFinset \ U)
    rw [← hs']
    ext f
    simp [sorted]

end MathFleet.W114.PositiveSelections

/- Finite arithmetic for the positive-three certificate. Prices share a
denominator. Along each doubling sequence, one sufficient price covers all
subsequent candidates, regardless of the primality screen. -/

open Finset

namespace MathFleet.W114.PositiveArithmetic

theorem charge_of_nat {q j r M : ℕ} {U : Finset ℕ} {a : ℕ → ℕ}
    (hq : 1 < q) (hM : 0 < M)
    (h : 2 * M ≤ (j * r + ∑ f ∈ U, a f) * (q - 1)) :
    2/((q:ℚ)-1) ≤ (j:ℚ) * ((r:ℚ)/M) + ∑ f ∈ U, (a f:ℚ)/M := by
  have hqQ : (0:ℚ) < (q:ℚ)-1 := by
    have : (1:ℚ) < (q:ℚ) := by exact_mod_cast hq
    linarith
  have hMQ : (0:ℚ) < (M:ℚ) := by exact_mod_cast hM
  have hsum : (j:ℚ) * ((r:ℚ)/M) + ∑ f ∈ U, (a f:ℚ)/M =
      ((j * r + ∑ f ∈ U, a f : ℕ):ℚ) / (M:ℚ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div,
      mul_div_assoc, Finset.sum_div]
  rw [hsum, div_le_div_iff₀ hqQ hMQ]
  have h' : ((2 * M : ℕ):ℚ) ≤ (((j*r + ∑ f ∈ U, a f) * (q-1) : ℕ):ℚ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at h'
  simpa using h'

/-- Check the successive values `v - 1, 2*v - 1, ...` up to a finite depth. -/
def chargeRun (comp : ℕ → Bool) (z H M a : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, v =>
    let q := v-1
    if H < q then true
    else if 2*M ≤ a*(q-1) then true
    else if z ≤ q ∧ comp q = false then false
    else chargeRun comp z H M a fuel (2*v)

private theorem le_dilate (k v : ℕ) : v ≤ 2^k * v := by
  have h : 1 ≤ 2^k := Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^k)
  simpa using Nat.mul_le_mul_right v h

theorem chargeRun_sound {comp : ℕ → Bool} {z H M a fuel v k : ℕ}
    (ok : chargeRun comp z H M a fuel v = true) (hk : k < fuel)
    (hz : z ≤ 2^k*v-1) (hH : 2^k*v-1 ≤ H) (hp : comp (2^k*v-1) = false) :
    2*M ≤ a*(2^k*v-1-1) := by
  induction fuel generalizing v k with
  | zero => omega
  | succ n ih =>
    have hv := le_dilate k v
    by_cases big : H < v-1
    · omega
    by_cases sufficient : 2*M ≤ a*(v-1-1)
    · exact sufficient.trans (Nat.mul_le_mul_left a (by omega))
    by_cases rejected : z ≤ v-1 ∧ comp (v-1) = false
    · simp [chargeRun, big, sufficient, rejected] at ok
    have tail : chargeRun comp z H M a n (2*v) = true := by
      simpa [chargeRun, big, sufficient, rejected] using ok
    cases k with
    | zero =>
      simp only [pow_zero, one_mul] at hz hp
      exact False.elim (rejected ⟨hz,hp⟩)
    | succ k =>
      have hshift : 2^(k+1)*v = 2^k*(2*v) := by rw [pow_succ, Nat.mul_assoc]
      rw [hshift] at hz hH hp ⊢
      exact ih tail (by omega) hz hH hp

/-- A repeated factor or a small factor may certify an underpriced candidate. -/
private def exampleComposite (q : ℕ) : Bool :=
  decide (1 < q ∧ (q % 3 = 0 ∧ 3 < q ∨ q % 5 = 0 ∧ 5 < q))

example : chargeRun exampleComposite 13 99 20 2 10 8 = true := by decide +kernel
example : chargeRun exampleComposite 13 99 20 1 10 8 = false := by decide +kernel

end MathFleet.W114.PositiveArithmetic

/- W114 proved coverage of positive selections with products and complements.
Here the same bounded induction preserves the sum of the prices as well. -/
open Finset
namespace MathFleet.W406.PositiveWeights
open MathFleet.W114
open MathFleet.W406.PositiveNat

theorem charges_eq (comp : ℕ → Bool) (z H m a fuel v : ℕ) :
    chargeRun comp z H m a fuel v = PositiveArithmetic.chargeRun comp z H m a fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih => simp only [chargeRun, PositiveArithmetic.chargeRun, ih]

theorem exponent_eq (z : ℕ) : exponentAt z = ZeroThree.certExponent z := rfl

theorem choices_eq (cap : ℕ) (xs : List ℕ) :
    choices cap xs = PositiveSelections.choices cap xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [choices, PositiveSelections.choices, ih]

theorem children_eq (comp : ℕ → Bool) (b c D : ℕ) (xs : List ℕ) (z : ℕ) :
    PositiveNat.children comp b c D xs z = PositiveSelections.children comp b c D xs z := by
  unfold PositiveNat.children PositiveSelections.children
  rw [choices_eq]

theorem zip_lookup {xs ns : List ℕ} (hn : xs.Nodup) (hl : xs.length = ns.length) :
    xs.zip ns = xs.map (fun x => (x, PositiveCheck.lookupNum xs ns x)) := by
  induction xs generalizing ns with
  | nil => simp
  | cons x xs ih =>
    cases ns with
    | nil => simp at hl
    | cons n ns =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      have tail := ih hxs (by simpa using hl : xs.length = ns.length)
      simp only [List.zip_cons_cons, List.map_cons]
      apply congrArg₂ List.cons
      · simp [PositiveCheck.lookupNum]
      · rw [tail]
        apply List.map_congr_left
        intro f hf
        have hne : x ≠ f := by
          intro e
          subst f
          exact hx hf
        simp [PositiveCheck.lookupNum, hne]

/-- Every canonical bounded subset appears in the scalar list with its actual
product and price. The Boolean records whether a label was selected. -/
theorem complete (price : ℕ → ℕ) {cap : ℕ} {xs : List ℕ} {U : Finset ℕ}
    (hn : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x)
    (hs : U ⊆ xs.toFinset) (hc : (∏ f ∈ U, f) ≤ cap) :
    ∃ t ∈ selections cap (xs.map (fun x => (x, price x))),
      t.product = (∏ f ∈ U, f) ∧ t.charge = (∑ f ∈ U, price f) ∧
      t.used = decide U.Nonempty := by
  induction xs generalizing U with
  | nil =>
    have hU : U = ∅ := le_antisymm (by simpa only [List.toFinset_nil] using hs) (Finset.empty_subset _)
    subst U
    exact ⟨⟨1,0,false⟩, by simp [selections], by simp, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have hp' : ∀ f ∈ xs, 0 < f := fun f hf => hp f (List.mem_cons_of_mem _ hf)
    by_cases h : x ∈ U
    · let V := U.erase x
      have hV : V ⊆ xs.toFinset := by
        intro f hf
        have hmem := List.mem_cons.mp (List.mem_toFinset.mp (hs (Finset.mem_of_mem_erase hf)))
        exact List.mem_toFinset.mpr (hmem.resolve_left (Finset.mem_erase.mp hf).1)
      have hprod : (∏ f ∈ U, f) = x * (∏ f ∈ V, f) := (Finset.mul_prod_erase U id h).symm
      have hcap : (∏ f ∈ V, f) ≤ cap := by
        calc
          (∏ f ∈ V, f) = 1 * (∏ f ∈ V, f) := (one_mul _).symm
          _ ≤ x * (∏ f ∈ V, f) := Nat.mul_le_mul_right _ (hp x (by simp))
          _ = ∏ f ∈ U, f := hprod.symm
          _ ≤ cap := hc
      obtain ⟨t, ht, pt, qt, _⟩ := ih hxs hp' hV hcap
      have bound : x*t.product ≤ cap := by simpa only [pt, ← hprod] using hc
      refine ⟨⟨x*t.product,price x+t.charge,true⟩, ?_, ?_, ?_, ?_⟩
      · apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨t, ht, by simp [bound]⟩
      · change x*t.product = _
        rw [pt]
        exact hprod.symm
      · change price x + t.charge = _
        rw [qt]
        exact Finset.add_sum_erase U price h
      · simp [show U.Nonempty from ⟨x,h⟩]
    · have hU : U ⊆ xs.toFinset := by
        intro f hf
        have hmem := List.mem_cons.mp (List.mem_toFinset.mp (hs hf))
        exact List.mem_toFinset.mpr (hmem.resolve_left (fun e => h (e ▸ hf)))
      obtain ⟨t, ht, pt, qt, ut⟩ := ih hxs hp' hU hc
      exact ⟨t, List.mem_append_left _ ht, pt, qt, ut⟩

/-- Every member of W114's bounded Finset enumeration has the advertised
product bound, including the always-retained empty subset. -/
theorem bounds {cap : ℕ} (h1 : 1 ≤ cap) {xs : List ℕ} {U : Finset ℕ}
    (hu : U ∈ smallSubsets cap xs) : U ⊆ xs.toFinset ∧ (∏ f ∈ U, f) ≤ cap := by
  induction xs generalizing U with
  | nil =>
    obtain rfl : U = ∅ := by simpa [smallSubsets] using hu
    simpa using h1
  | cons x xs ih =>
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨hs, hc⟩ := ih hu
      exact ⟨fun f hf => List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hs hf))), hc⟩
    · obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hu
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hi
      have hs := (ih hV).1
      exact ⟨by simpa only [List.toFinset_cons] using Finset.insert_subset_insert x hs, hc⟩

end MathFleet.W406.PositiveWeights

/- SPDX-License-Identifier: Apache-2.0
The common-denominator calculation and the lookup-sum induction follow
Julian Ibarz's Erdős 1052 proof (upstream PR 172928) as adapted by W114.
TheBarLab supplied the registered target in PR 94062. This version includes
the price of the remaining powers of three, and uses W406's integer budget. -/

open Finset

namespace MathFleet.W406.PositiveBudget

open MathFleet.W114.PositiveCheck

theorem sum_lookup {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length) :
    (∑ f ∈ xs.toFinset, lookupNum xs a f) = a.sum := by
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons w ws =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      have hx' : x ∉ xs.toFinset := by simpa using hx
      rw [List.toFinset_cons, Finset.sum_insert hx', List.sum_cons]
      have htail : (∑ f ∈ xs.toFinset, lookupNum (x::xs) (w::ws) f) =
          ∑ f ∈ xs.toFinset, lookupNum xs ws f := by
        apply Finset.sum_congr rfl
        intro f hf
        have hne : x ≠ f := by
          intro he
          subst f
          exact hx' hf
        simp [lookupNum, hne]
      rw [htail, ih hxs (by simpa using hlen)]
      simp [lookupNum]

/-- Recover the strict rational inequality after clearing the five positive
denominators in the budget. This applies to every natural-valued price. -/
theorem of_cleared {t v m k w d a : ℕ}
    (ht : 0 < t) (hv : 0 < v) (hm : 0 < m) (hk : 0 < k) (hw : 0 < w)
    (h : ((v + 8*t)*m + a*t*v)*(2*k)*w + d*(t*v*m)*w + (t*v*m)*(2*k) <
      (t*v*m)*(2*k)*w) :
    (1:ℚ)/(t:ℚ) + 8/(v:ℚ) + (a:ℚ)/(m:ℚ) < 1 - (d:ℚ)/(k:ℚ)/2 - 1/(w:ℚ) := by
  have ht' : (0:ℚ) < t := by exact_mod_cast ht
  have hv' : (0:ℚ) < v := by exact_mod_cast hv
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hw' : (0:ℚ) < w := by exact_mod_cast hw
  have hq :
      (((v:ℚ)+8*(t:ℚ))*(m:ℚ) + (a:ℚ)*(t:ℚ)*(v:ℚ))*(2*(k:ℚ))*(w:ℚ) +
        (d:ℚ)*((t:ℚ)*(v:ℚ)*(m:ℚ))*(w:ℚ) + ((t:ℚ)*(v:ℚ)*(m:ℚ))*(2*(k:ℚ)) <
        ((t:ℚ)*(v:ℚ)*(m:ℚ))*(2*(k:ℚ))*(w:ℚ) := by exact_mod_cast h
  have hden : (0:ℚ) < (t:ℚ)*(v:ℚ)*(m:ℚ)*(2*(k:ℚ))*(w:ℚ) := by positivity
  have hdiff :
      (1 - (d:ℚ)/(k:ℚ)/2 - 1/(w:ℚ)) - (1/(t:ℚ) + 8/(v:ℚ) + (a:ℚ)/(m:ℚ)) =
        (((t:ℚ)*(v:ℚ)*(m:ℚ))*(2*(k:ℚ))*(w:ℚ) -
          ((((v:ℚ)+8*(t:ℚ))*(m:ℚ) + (a:ℚ)*(t:ℚ)*(v:ℚ))*(2*(k:ℚ))*(w:ℚ) +
           (d:ℚ)*((t:ℚ)*(v:ℚ)*(m:ℚ))*(w:ℚ) + ((t:ℚ)*(v:ℚ)*(m:ℚ))*(2*(k:ℚ)))) /
          ((t:ℚ)*(v:ℚ)*(m:ℚ)*(2*(k:ℚ))*(w:ℚ)) := by
    field_simp [ht'.ne', hv'.ne', hm'.ne', hk'.ne', hw'.ne']
    ring
  apply sub_pos.mp
  rw [hdiff]
  exact div_pos (sub_pos.mpr hq) hden

def prices (p : PositiveNat.Prices) : Prices :=
  ⟨p.cutoff, p.horizon, p.exponent, p.denominator, p.rateNum, p.numerators⟩

/-- The precise budget appearing in the registered positive-three row. -/
theorem canonical {xs : List ℕ} {c D : ℕ} {p : PositiveNat.Prices}
    (hn : xs.Nodup) (hlen : xs.length = p.numerators.length)
    (hm : 0 < p.denominator) (he : 2 ≤ p.exponent)
    (hprod : 0 < xs.prod) (h : PositiveNat.budget c D (3^(c+1)*xs.prod) p = true) :
    (1:ℚ)/(max 2097153 (min p.horizon (6*p.cutoff-1)) : ℕ) +
      8/(3*((2:ℚ)^p.exponent-2)) +
      ((c:ℚ)*rate (prices p) + ∑ f ∈ xs.toFinset, cost xs (prices p) f) <
      1 - ((D:ℚ)/(3^(c+1)*(∏ f ∈ xs.toFinset, f) : ℕ))/2 - 1/(2:ℚ)^100 := by
  have hpow : 4 ≤ (2:ℕ)^p.exponent :=
    Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hv : 0 < 3*((2:ℕ)^p.exponent-2) := by omega
  have hk : 0 < 3^(c+1)*xs.prod := Nat.mul_pos (by positivity) hprod
  have ht : 0 < max 2097153 (min p.horizon (6*p.cutoff-1)) :=
    lt_of_lt_of_le (by decide : 0 < 2097153) (le_max_left _ _)
  have hsum : (∑ f ∈ xs.toFinset, cost xs (prices p) f) =
      (p.numerators.sum:ℚ)/p.denominator := by
    simp only [cost, prices, ← Finset.sum_div, ← Nat.cast_sum, sum_lookup hn hlen]
  have hvcast : ((3*((2:ℕ)^p.exponent-2):ℕ):ℚ) =
      3*((2:ℚ)^p.exponent-2) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ (2:ℕ)^p.exponent)]
    push_cast
    rfl
  have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]
  have hi := of_cleared (d := D) (a := c*p.rateNum+p.numerators.sum) ht hv hm hk (by decide : 0 < (2:ℕ)^100) (of_decide_eq_true h)
  rw [hvcast] at hi
  rw [hp, hsum]
  simpa only [prices, rate, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    add_div, mul_div_assoc] using hi

end MathFleet.W406.PositiveBudget

/- An optional fast adapter for the canonical positive-three row. It compares
integer prices along each doubling sequence and reuses the checked edges. -/

open Finset

namespace MathFleet.W114.PositiveFast

open PositiveCheck

private abbrev comp := ZeroThree.compositeTest

def FastBounds (b c D : ℕ) (xs : List ℕ) (p : Prices) : Prop :=
  let X := xs.toFinset
  let z := p.cutoff
  let H := p.horizon
  let e := p.exponent
  let K := 3^(c+1)*(∏ f ∈ X, f)
  (∀ x ∈ xs, 0 < x) ∧ 0 < p.denominator ∧
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate p ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost xs p f) ∧
  (44 ≤ z ∧ e = ZeroThree.certExponent z) ∧
  (∀ j : Fin (c+2), ∀ U ∈ smallSubsets (max (z-1) H + 1) xs, let q := candidate 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → comp q = true) ∧
  (∀ j : Fin (c+1), ∀ U ∈ smallSubsets (H+1) xs, (j.val ≠ 0 ∨ U.Nonempty) →
    PositiveArithmetic.chargeRun comp z H p.denominator
      (j.val * p.rateNum + ∑ f ∈ U, lookupNum xs p.numerators f)
      ((H+1).log2+1) (2*(3^j.val*(∏ f ∈ U, f))) = true) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate p+∑f∈X,cost xs p f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100

private def bothDec {P Q : Prop} (p : Decidable P) (q : Decidable Q) : Decidable (P ∧ Q) := by
  letI := p
  letI := q
  infer_instance

private instance (b c D : ℕ) (xs : List ℕ) (p : Prices) :
    Decidable (FastBounds b c D xs p) := by
  unfold FastBounds
  dsimp only
  repeat' apply bothDec
  all_goals infer_instance

def rowCheck (b c D : ℕ) (xs : List ℕ) (p : Prices) (cs : List Child) : Bool :=
  decide (FastBounds b c D xs p ∧ PositiveCheck.CheckedEdges b c D xs p.cutoff cs)

theorem implies_original {b c D : ℕ} {xs : List ℕ} {p : Prices} {cs : List Child}
    (ok : rowCheck b c D xs p cs = true) : PositiveCheck.rowCheck b c D xs p cs = true := by
  have all : FastBounds b c D xs p ∧ PositiveCheck.CheckedEdges b c D xs p.cutoff cs :=
    of_decide_eq_true ok
  obtain ⟨⟨pos, den, he, hH, hD, hr, hcost, hm, hx, hq, hbudget⟩, ed⟩ := all
  apply decide_eq_true
  refine ⟨⟨pos,he,hH,hD,hr,hcost,hm,hx,?_,hbudget⟩,ed⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hlabel
  cases hc : comp (candidate k j U) with
  | true => exact Or.inr hc
  | false =>
    left
    have qpos : 1 < candidate k j U := by
      have := hm.1
      omega
    apply PositiveArithmetic.charge_of_nat qpos den
    rcases k with ⟨n, hn⟩
    change 1 ≤ n at hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hshift : candidate (i+1) j U = 2^i*(2*(3^j.val*(∏ f ∈ U, f)))-1 := by
      unfold candidate
      rw [pow_succ]
      congr 1
      ring
    change p.cutoff ≤ candidate (i+1) j U at hlo
    change candidate (i+1) j U ≤ p.horizon at hhi
    change comp (candidate (i+1) j U) = false at hc
    change 2*p.denominator ≤ (j.val*p.rateNum + ∑ f ∈ U, lookupNum xs p.numerators f) *
      (candidate (i+1) j U - 1)
    rw [hshift] at hlo hhi hc ⊢
    exact PositiveArithmetic.chargeRun_sound (hq j U hU hlabel) (by omega) hlo hhi hc

theorem derive_of_checked {l b c D : ℕ} {xs : List ℕ} {p : Prices} {cs : List Child}
    (ok : rowCheck b c D xs p cs = true)
    (sub : ∀ t ∈ cs, Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) b c D xs.toFinset :=
  PositiveCheck.derive_of_checked (implies_original ok) sub

end MathFleet.W114.PositiveFast

/- For a generated child list, coverage is mathematical. The executable row
therefore checks the prices and distinctness once and reuses its successor list
for the recursive calls. -/

open Finset

namespace MathFleet.W114.PositiveGenerated

private theorem elements_of_small {cap : ℕ} {xs : List ℕ} {U : Finset ℕ}
    (h : U ∈ smallSubsets cap xs) : U ⊆ xs.toFinset := by
  induction xs generalizing U with
  | nil =>
    have hu : U = ∅ := by simpa [smallSubsets] using h
    subst U
    exact Finset.empty_subset _
  | cons x xs ih =>
    rw [List.toFinset_cons]
    rcases Finset.mem_union.mp h with h | h
    · exact fun _ hf => Finset.mem_insert.mpr (Or.inr (ih h hf))
    · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      intro f hf
      rcases Finset.mem_insert.mp hf with hx | hv
      · exact Finset.mem_insert.mpr (Or.inl hx)
      · exact Finset.mem_insert.mpr (Or.inr (ih hV hv))

abbrev children := PositiveSelections.children ZeroThree.compositeTest

theorem edges {b c D z : ℕ} {xs : List ℕ}
    (hn : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x) :
    PositiveCheck.CheckedEdges b c D xs z (children b c D xs z) := by
  intro k j U hU
  dsimp only
  intro hk hb hz he
  let y := candidate k j U
  cases hc : ZeroThree.compositeTest y with
  | true => exact Or.inr hc
  | false =>
    left
    obtain ⟨vs, hv, hs⟩ := PositiveSelections.children_cover
      (comp := ZeroThree.compositeTest) (b := b) (c := c) (D := D) (z := z)
      (k := k) (j := j) (U := U) hn hp (elements_of_small hU) hk hb hz he hc
    have hset : (y :: xs.filter (fun x => decide (x ∉ U))).toFinset = vs.toFinset := by
      rw [hs]
      ext f
      simp [y, candidate]
    refine ⟨(y,c-j.val,D*2^k.val,vs),hv,rfl,rfl,rfl,?_,?_⟩
    · intro f hf
      exact List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr hf)
    · intro f hf
      exact List.mem_toFinset.mp (hset.symm ▸ List.mem_toFinset.mpr hf)

def rowCheck (b c D : ℕ) (xs : List ℕ) (p : PositiveCheck.Prices) : Bool :=
  decide (xs.Nodup ∧ PositiveFast.FastBounds b c D xs p)

theorem derive_of_checked {l b c D : ℕ} {xs : List ℕ} {p : PositiveCheck.Prices}
    (ok : rowCheck b c D xs p = true)
    (sub : ∀ t ∈ children b c D xs p.cutoff, Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) b c D xs.toFinset := by
  obtain ⟨hn,hb⟩ : xs.Nodup ∧ PositiveFast.FastBounds b c D xs p := of_decide_eq_true ok
  apply PositiveFast.derive_of_checked (p := p) (cs := children b c D xs p.cutoff) ?_ sub
  apply decide_eq_true
  exact ⟨hb, edges hn hb.1⟩

end MathFleet.W114.PositiveGenerated

/- Soundness of the natural-number checker for TheBarLab's registered
positive-three recurrence. W114 supplied the pruned recurrence and the
doubling lemma. A true row and proofs of all its exact children suffice. -/
open Finset
namespace MathFleet.W406.PositiveReflection
open MathFleet.W114
open PositiveNat PositiveBudget PositiveWeights

private theorem floor_of_nat {H M a : ℕ} (hh : 2 ≤ H) (hm : 0 < M) (h : 2*M ≤ a*(H-1)) :
    2/((H:ℚ)-1) ≤ (a:ℚ)/M := by
  simpa using PositiveArithmetic.charge_of_nat (q := H) (M := M) (j := 1) (r := a)
    (U := ∅) (a := fun _ => 0) (by omega) hm (by simpa using h)

/-- The new evaluator implies the original fast positive-bound predicate. -/
theorem bounds {b c D : ℕ} {xs : List ℕ} {p : PositiveNat.Prices}
    (ok : check ZeroThree.compositeTest b c D xs p = true) :
    xs.Nodup ∧ PositiveFast.FastBounds b c D xs (prices p) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨⟨scalars, hpos⟩, hcost⟩, hbudget⟩, hres, hcharge⟩ := ok
  obtain ⟨hn, hlen, hm, he, hh, hD, hz, hMer, hrate⟩ := scalars
  refine ⟨hn, ?_⟩
  let weight := PositiveCheck.lookupNum xs p.numerators
  have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]
  have hprod : 0 < xs.prod := by
    rw [← hp]
    exact Finset.prod_pos fun f hf => hpos f (List.mem_toFinset.mp hf)
  have hk : (0:ℚ) < ((3^(c+1)*xs.prod : ℕ):ℚ) := by
    exact_mod_cast (Nat.mul_pos (by positivity) hprod : 0 < 3^(c+1)*xs.prod)
  have zip : xs.zip p.numerators = xs.map (fun x => (x, weight x)) := zip_lookup hn hlen
  unfold PositiveFast.FastBounds
  dsimp only [prices]
  refine ⟨hpos, hm, he, hh, ?_, floor_of_nat hh hm hrate, ?_, ⟨hz, hMer.trans (exponent_eq _)⟩,
    ?_, ?_, PositiveBudget.canonical hn hlen hm he hprod hbudget⟩
  · rw [hp, div_le_iff₀ (by norm_num : 0 < (2:ℚ)), div_le_iff₀ hk, one_mul]
    exact_mod_cast hD
  · intro f hf
    have hmem : (f,weight f) ∈ xs.zip p.numerators := by
      rw [zip]
      exact List.mem_map.mpr ⟨f,List.mem_toFinset.mp hf,rfl⟩
    exact floor_of_nat hh hm (hcost _ (List.of_mem_zip hmem).2)
  · intro j U hu
    dsimp only
    intro hj hlo hhi hmod
    obtain ⟨hsub, hcap⟩ := PositiveWeights.bounds (by omega) hu
    obtain ⟨s, hs, sp, _, _⟩ := complete weight hn hpos hsub hcap
    rw [← zip] at hs
    have htest := hres j.val j.isLt s hs
    rw [sp] at htest
    have hcondition : 1 ≤ j.val ∧ min (b+1) p.cutoff ≤ 2*3^j.val*(∏ f ∈ U, f)-1 ∧
        2*3^j.val*(∏ f ∈ U, f)-1 ≤ max (p.cutoff-1) p.horizon ∧
        (2*3^j.val*(∏ f ∈ U, f)-1)%2097152 = 1 := by
      simpa [candidate] using And.intro hj (And.intro hlo (And.intro hhi hmod))
    simpa only [if_pos hcondition, candidate, pow_one] using htest
  · intro j U hu hnon
    obtain ⟨hsub, hcap⟩ := PositiveWeights.bounds (by omega) hu
    obtain ⟨s, hs, sp, sa, su⟩ := complete weight hn hpos hsub hcap
    rw [← zip] at hs
    have htest := hcharge j.val j.isLt s hs
    have hkeep : ¬(j.val = 0 ∧ s.used = false) := by
      rintro ⟨hj, hfalse⟩
      rcases hnon with h | h
      · exact h hj
      · simp [su, h] at hfalse
    simpa only [if_neg hkeep, charges_eq, sp, sa] using htest

/-- A reflected price check and the recursively certified children derive the
actual W114 recurrence, at exactly one higher level. -/
theorem derive {l b c D : ℕ} {xs : List ℕ} {p : PositiveNat.Prices}
    (ok : check ZeroThree.compositeTest b c D xs p = true)
    (sub : ∀ t ∈ PositiveNat.children ZeroThree.compositeTest b c D xs p.cutoff,
      Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) b c D xs.toFinset := by
  apply PositiveGenerated.derive_of_checked (p := prices p)
  · exact decide_eq_true (bounds ok)
  · simpa only [PositiveGenerated.children, children_eq, prices] using sub

end MathFleet.W406.PositiveReflection

/- Compose independently verified chunks of the zero-three certificate. -/
namespace MathFleet.W114.ZeroThree

abbrev StateValid (s : State) : Prop := Valid s.1 s.2.1 s.2.2.1 s.2.2.2

structure Accepted where
  state : State
  proof : StateValid state

end MathFleet.W114.ZeroThree

/- Check a state-dependent stream of local witnesses and form a proof at the chunk root.
The decoder may choose any prices. Each choice is checked by the verified local rule.
The same successor enumeration drives both decoding and the soundness argument. -/
namespace MathFleet.W114.ZeroThree

structure LocalPrices where
  cutoff : ℕ
  horizon : ℕ
  denominator : ℕ
  numerators : List ℕ

abbrev Child := ℕ × ℕ × List ℕ
abbrev Policy (σ : Type) := State → ℕ → σ → LocalPrices × σ

def checkChildren {α σ : Type} (check : α → σ → Bool × σ) : List α → σ → Bool × σ
  | [], cursor => (true, cursor)
  | child :: rest, cursor =>
    match check child cursor with
    | (false, next) => (false, next)
    | (true, next) => checkChildren check rest next

theorem checkChildren_sound {α σ : Type} {check : α → σ → Bool × σ}
    {P : α → Prop} (sound : ∀ child cursor, (check child cursor).1 = true → P child)
    (children : List α) (cursor : σ) (ok : (checkChildren check children cursor).1 = true) :
    ∀ c ∈ children, P c := by
  induction children generalizing cursor with
  | nil => simp
  | cons c cs ih =>
    cases hv : check c cursor with
    | mk yes next =>
      cases yes with
      | false => simp [checkChildren, hv] at ok
      | true =>
        have hc : P c := sound c cursor (by simp [hv])
        have ht : (checkChildren check cs next).1 = true := by
          simpa only [checkChildren, hv] using ok
        intro t hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hc
        · exact ih next ht t hm

private def arrange (ordered : Bool) (children : List Child) : List Child :=
  if ordered then MathFleet.W406.ProofSort.sort (fun a b => Nat.ble a.1 b.1) children else children

private theorem mem_arrange (ordered : Bool) {c : Child} {cs : List Child} (h : c ∈ cs) :
    c ∈ arrange ordered cs := by
  cases ordered <;> simpa [arrange] using h

def checkPolicyWith {σ : Type} (ordered : Bool) (cuts : List State) (policy : Policy σ)
    (atCut : State → σ → σ) : ℕ → ℕ → ℕ → List ℕ → ℕ → σ → Bool × σ
  | 0, _, _, _, _, cursor => (false, cursor)
  | l+1, b, D, xs, prior, cursor =>
    if (l+1, b, D, xs) ∈ cuts then (true, atCut (l+1,b,D,xs) cursor)
    else if 6 * xs.prod ≤ D then (true, cursor)
    else
      let (r, next) := policy (l+1,b,D,xs) prior cursor
      if nodeTest b D xs r.cutoff r.horizon r.denominator r.numerators then
        checkChildren (fun child reader =>
          checkPolicyWith ordered cuts policy atCut l child.1 child.2.1 child.2.2 r.cutoff reader)
          (arrange ordered (successorList b D xs r.cutoff)) next
      else (false, next)

theorem checkPolicyWith_sound {σ : Type} (ordered : Bool) {cuts : List State}
    (cutValid : ∀ s ∈ cuts, StateValid s) (policy : Policy σ) (atCut : State → σ → σ) :
    ∀ l b D xs prior cursor,
    (checkPolicyWith ordered cuts policy atCut l b D xs prior cursor).1 = true → Valid l b D xs := by
  intro l
  induction l with
  | zero => simp [checkPolicyWith]
  | succ l ih =>
    intro b D xs prior cursor ok
    by_cases hc : (l+1,b,D,xs) ∈ cuts
    · exact cutValid _ hc
    by_cases ht : 6 * xs.prod ≤ D
    · exact Valid.base ht
    cases hp : policy (l+1,b,D,xs) prior cursor with
    | mk r next =>
      cases hj : nodeTest b D xs r.cutoff r.horizon r.denominator r.numerators with
      | false => simp [checkPolicyWith, hc, ht, hp, hj] at ok
      | true =>
        let check := fun (child : Child) (reader : σ) =>
          checkPolicyWith ordered cuts policy atCut l child.1 child.2.1 child.2.2 r.cutoff reader
        have pass : (checkChildren check (arrange ordered (successorList b D xs r.cutoff)) next).1 = true := by
          simpa [checkPolicyWith, hc, ht, hp, hj, check] using ok
        have sub := checkChildren_sound (P := fun t => Valid l t.1 t.2.1 t.2.2)
          (check := check) (fun t reader yes => ih _ _ _ _ _ yes) _ _ pass
        exact Valid.step hj (fun t hm => sub t (mem_arrange ordered hm))

abbrev checkPolicy {σ : Type} (cuts : List State) (policy : Policy σ) :=
  checkPolicyWith false cuts policy (fun _ cursor => cursor)

theorem checkPolicy_sound {σ : Type} {cuts : List State}
    (cutValid : ∀ s ∈ cuts, StateValid s) (policy : Policy σ) :
    ∀ l b D xs prior cursor,
    (checkPolicy cuts policy l b D xs prior cursor).1 = true → Valid l b D xs :=
  checkPolicyWith_sound false cutValid policy (fun _ cursor => cursor)

theorem verifyPolicyChunk {σ : Type} (s : State) (cuts : List Accepted)
    (policy : Policy σ) (prior : ℕ) (cursor : σ)
    (ok : (checkPolicy (cuts.map Accepted.state) policy s.1 s.2.1 s.2.2.1 s.2.2.2 prior cursor).1 = true) :
    StateValid s := by
  apply checkPolicy_sound (cuts := cuts.map Accepted.state) ?_ policy _ _ _ _ _ _ ok
  intro t ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact p.proof

theorem verifyOrderedChunk {σ : Type} (s : State) (cuts : List Accepted)
    (policy : Policy σ) (atCut : State → σ → σ) (prior : ℕ) (cursor : σ)
    (ok : (checkPolicyWith true (cuts.map Accepted.state) policy atCut
      s.1 s.2.1 s.2.2.1 s.2.2.2 prior cursor).1 = true) : StateValid s := by
  apply checkPolicyWith_sound true (cuts := cuts.map Accepted.state) ?_ policy atCut _ _ _ _ _ _ ok
  intro t ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact p.proof

end MathFleet.W114.ZeroThree

/- Reconstruct local integer charges from a cutoff and the factors at a state.
Only the first candidate of each subset can impose its largest charge. The
verified checker tests the resulting prices against every required candidate. -/
namespace MathFleet.W114.ZeroThree

def ceilQuot (a b : ℕ) : ℕ := (a+b-1)/b

def baseHorizon (b D : ℕ) (xs : List ℕ) : ℕ :=
  let twice := 6 * xs.prod
  max 1024 (max (4*(b+1)) (ceilQuot (128*(xs.length+1)*twice) (twice-D)))

def priceScale (D : ℕ) (xs : List ℕ) : ℕ :=
  let twice := 6 * xs.prod
  2 ^ (24 + (ceilQuot twice (twice-D)).log2)

private structure ChargeUse where
  q : ℕ
  mask : ℕ
  count : ℕ

private def firstUse (H target floorCharge : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, v =>
    let q := v-1
    if H < q || target ≤ floorCharge*(q-1) then 0
    else if compositeTest q then firstUse H target floorCharge fuel (2*v)
    else q

private def collectGroups (z H target lo : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → List ChargeUse → List ChargeUse
  | [], p, mask, _, count, acc =>
    if count=0 then acc
    else
      let v := 2*p
      let lower := v*2^((ceilQuot (z+1) v).log2)
      let q := (if lower ≤ z then 2*lower else lower)-1
      if H<q || target ≤ count*lo*(q-1) then acc else ⟨q,mask,count⟩::acc
  | x::xs, p, mask, bit, count, acc =>
    let rest := collectGroups z H target lo xs p mask (2*bit) count acc
    if H<2*p*x-1 then rest
    else collectGroups z H target lo xs (p*x) (mask+bit) (2*bit) (count+1) rest

private def totalAtMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, m => (if m%2=1 then x else 0) + totalAtMask xs (m/2)

private def raiseMask (amount : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs, m => (if m%2=1 then max amount x else x) :: raiseMask amount xs (m/2)

private def addMask (amount : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs, m => (if m%2=1 then x+amount else x) :: addMask amount xs (m/2)

private def extremeIndex (largest : Bool) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ) → ℕ
  | [], _, _, best => (best.getD (0,0)).2
  | x::xs, mask, i, best =>
    let take := mask%2=1 && match best with
      | none => true
      | some (y,_) => if largest then y<x else x<y
    extremeIndex largest xs (mask/2) (i+1) (if take then some (x,i) else best)

private def increaseAt (amount : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, x::xs => (x+amount) :: xs
  | i+1, x::xs => x :: increaseAt amount i xs

private structure Pending where
  first : List ChargeUse
  front : List ChargeUse
  back : List ChargeUse

private def nextGroup (p : Pending) : Option (ChargeUse × Pending) :=
  let (front,back) := if p.front.isEmpty then (p.back.reverse,[]) else (p.front,p.back)
  match p.first, front with
  | [], [] => none
  | g::gs, [] => some (g,⟨gs,[],back⟩)
  | [], g::gs => some (g,⟨[],gs,back⟩)
  | x::xs, y::ys =>
    if x.q ≤ y.q then some (x,⟨xs,front,back⟩) else some (y,⟨p.first,ys,back⟩)

/-- Doubling the lowest current candidate appends at the end of the advancement queue.
A covered support needs no further compositeness tests. -/
private def priceLoop (xs : List ℕ) (H target mode : ℕ) :
    ℕ → Pending → List ℕ → List ℕ
  | 0, _, a => a
  | fuel+1, pending, a =>
    match nextGroup pending with
    | none => a
    | some (g,rest) =>
      let paid := totalAtMask a g.mask
      if target ≤ paid*(g.q-1) then priceLoop xs H target mode fuel rest a
      else if compositeTest g.q then
        let q := 2*g.q+1
        let back := if H<q then rest.back else {g with q := q}::rest.back
        priceLoop xs H target mode fuel {rest with back := back} a
      else
        let updated := if mode=0 then raiseMask (ceilQuot target ((g.q-1)*g.count)) a g.mask
          else if mode=4 then addMask (ceilQuot (ceilQuot target (g.q-1)-paid) g.count) a g.mask
          else increaseAt (ceilQuot target (g.q-1) - paid)
            (extremeIndex (mode==3 || mode==5) xs g.mask 0 none) a
        priceLoop xs H target mode fuel rest updated

def recoverPrices (xs : List ℕ) (z H scale mode : ℕ) : List ℕ :=
  let target := 2*scale
  let lo := ceilQuot target (H-1)
  let floor := xs.map fun _ => lo
  if mode=1 then floor
  else
    let groups := MathFleet.W406.ProofSort.sort (fun a b => Nat.ble a.q b.q)
      (collectGroups z H target lo xs 1 0 1 0 [])
    priceLoop xs H target mode (128*groups.length+1) ⟨groups,[],[]⟩ floor

/-- First candidate and sparse vector primitives shared by positive-three charge recovery. -/
abbrev firstCandidate := firstUse
abbrev maskTotal := totalAtMask
abbrev maskRaise := raiseMask
abbrev maskAdd := addMask
abbrev maskExtreme := extremeIndex
abbrev addPrice := increaseAt

end MathFleet.W114.ZeroThree

/- State-dependent certificate for the zero-three descendants of 43 to 61. -/
namespace MathFleet.W114.ZeroThree.Branch61Compact
open MathFleet.W114.ZeroThree

private def cutoffs : Array ℕ := #[1048574,4194272,5350232,6749384,16777184,36803072,67108352,2147483648,255852512,536866808,4710218168,10957255808,21914511614,5557263872,16374560768,290258432,31981568,7995392,15990782,9432062,18864122,54001664,33554168,70155854,17290814,212762624,1073733344,2147477504,2322071552,8979949184,8588877824,255850592,511701182,2533340288,18576572408,594450317024,566912,90166184,633335072,721329464,549686607872,92341796864,68718952448,205881344,2046820352,704106179072,72555878,53995064,1048448,2096894,4716032,150912968,63963008,2046816224,524288,579584,699008,22368254,127926014,22368224,4636664,4716014,2358008,6230528,11184128,33292034,150912512,6380048288,4261412864,593492864,9288242144,2322060512,19316801408,8522760704,37152968192,72564392,1186985984,262112,341864,5469824,12766802,499712,524222,290257568,150912722,26162,31232,48674,52322,131072,24338,210944,167864,1983104,71882,23752424,13393928,49451768,98903534,75456488,428605664,1236728,1685504,2473454,5947244,33548288,9636572888,144953258,37224164,66572384,36238304,297793304,9233408,1914730898,101803454,148897664,25010144,2042610464,16340961632,137437872128,1204572098,314128658,628257314,1191172964,1163264,1994624,4425572,1191178928,102598472,53179304,214059008,212716958,255311744,9059552,36254254658,296863367168,579811328,4084987904,18553962464,1150563104,37107924992,32679903104,44957788424,400162472,19633184,5065660994,27399536768,120824005664,274842779714,1191032384,2863132544,30635702528,324161491328,876785176544,35184094183424,274842779648,18907603028,37815206054,45083264,80416936064,1017827144,532610822,297758948,289905632,283112,4727500832,37820006648,1132448,15584,390752,144272,97688,154592,2795522,1397762,5591042,357826688,48848,128,152,284,488,824,8192,16382,147074,1176584,147730424,968328632,295460864,18466304,18824264,6647624,24422,608,1214]
private def explicitPrices : Array (List ℕ) := #[[16406,2097157,956018,148964,4400583,651543,16406,524293],[16339,16339,4194339,2537303,1286716,286246,16339,116573],[26497,32769,26497,1048585,26497,1065097,11267693,26497],[3730310,24426,4194339,2537303,1286716,286246,24426,1048579],[29317,29317,224680,1348281,3186910,29683,8389649],[22201,1897077,22201,1550764,2411152,1319168,1048707],[2097161,17450,40722,448837,3838242,17450,3794154,524293,17450],[18622,40722,3838242,18622,3794154,524293,932578],[1865148,4194337,5660492,31418,31418,31418],[19797,1048585,841821,465662,6779283,19797,2097537,32769,19797],[20203,20203,105227,2916120,371092,20203,131073,20203,8388675],[13835,13835,16387,61933,13835,2113666,373830,186513,65537],[2097169,19832,2089864,760602,5531240,19832,19832,32769,275619],[2097169,25001,4194313,2732668,3559174,25001,25001,472599,275619],[19128,19128,19128,992142,1922705,99037,7462584,19128,19128],[21639,21639,21639,6779283,1301597,841821,1048585,21639],[2097169,17979,1887699,2307472,780478,17979,17979],[1048585,2204953,25412,1814445,2609340,4194825,238167]]

private def rowPolicy : Policy ℕ := fun s _ cursor =>
  let head := cursor % 2048
  let next := cursor / 2048
  let code := head % 256
  let mode := (head / 256) % 4
  let b := s.2.1
  let D := s.2.2.1
  let xs := s.2.2.2
  let z := if code = 0 then b+1 else (cutoffs[code-1]?).getD 0
  let H := baseHorizon b D xs * (if head < 1024 then 1 else 16)
  let scale := priceScale D xs
  if mode = 3 then
    (⟨z,H,scale,(explicitPrices[next%64]?).getD []⟩, next/64)
  else
    let a := recoverPrices xs z H scale (if mode = 0 then 0 else mode+1)
    (⟨z,H,scale,a⟩,next)

private def s0 : State := (36,524287,9903520314283042199192993792,[524287,71881,43,61,103,151,8191,131071])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v0 : StateValid s0 :=
  verifyPolicyChunk s0 [] rowPolicy 0 192646542785044805804619222798091517735850746739061596089380628457380634411162678135551307941733182772360884384839031354162294232057004351194087389595580462791874377290903506023423461316415883348778011417403649246607774369093834880320871687107693678113066481216349540493224613391154270532330271412266858800593283018520835939105339415896056876508160171140193814011883251106921228488550245103381031586286549890097306639279922504799823287573533004619338836031692533997136466595052254145756248477417066404172009473 (by decide +kernel)

private def s1 : State := (37,131071,18889465931478580854784,[131071,8191,151,103,61,43,71881])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v1 : StateValid s1 :=
  verifyPolicyChunk s1 [⟨s0,v0⟩] rowPolicy 0 1605076145465405659155585072161203734992152797361913918350454704939770641282973228178929590834259402110296761991014793045999961991727599701864712713491492637343590465908644965607092086751177984981005941464649777982726580560072349798607218857315296472104911982030872389840427685561440157206388869024018652654165449949024111838781396822021994926591682267186765764272869549788021110881342750886524694300338261003850102082923484311205925 (by decide +kernel)

private def s2 : State := (36,262111,618970019642690137449562112,[262111,131071,283,127,43,61,151,210943])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v2 : StateValid s2 :=
  verifyPolicyChunk s2 [] rowPolicy 0 3580247490518994907922085406979934661390749924537468738279155009406943159458782429948374238424481329466896952860602722483842177212200489839204639608660569483370954808422930012759214343487648223828168145049449248520861424975477707304738785435900314506900252557561363960388308935535958374489547488339892926135434690835300175748539430314908895444050851095610574988687840231638271459563288160103814985854543929551450838580778751503931092043698236891860079596251864490508606096510971179471075648675351580264228917052154306888268990913146718491613962587841805355226054875964024817562297380161807372812632821061620404636665080513525928658689580885193112213335114899763586938259829066032359804015232659451134007 (by decide +kernel)

private def s3 : State := (39,8191,72057594037927936,[8191,151,103,61,43,127,283])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v3 : StateValid s3 :=
  verifyPolicyChunk s3 [⟨s1,v1⟩,⟨s2,v2⟩] rowPolicy 0 119745716831599159599240282741865233691893610197078404500825898233786597693609809722697590372680639357773300238008433174629700458069621489650403643329431074485507954298394199179970103206398740915029874388910062981507585916432076070487182254153356183139197968940831194593799616400152303924645745467771283110302035549460508012453911736489565329062785677382139619777977560450878975386424942599628302172381924429497821759351756606121951548746550455048064539293258873018657569419161871171861033982738375819669928161156176066014827177148137756790551318957274867821178281275986153505875968649265991557339774603688886315196397253652367828843839933654719876013070116879684155706699344597901030934018947150 (by decide +kernel)

private def s4 : State := (40,283,8796093022208,[283,127,43,61,103,151])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v4 : StateValid s4 :=
  verifyPolicyChunk s4 [⟨s3,v3⟩] rowPolicy 0 373831170931071346350685919715504570485754488895185183037438506575007688406270724590166369616058995881286949617560537290536433391861037232356573244590018772826915025639326502686782432444221174029743812163116861184678109215416248715656796064324533192840193885597429331037031501362596059983661054374540895506204747360226873578974163343053746979725355433827509672349502387993439745096579059188761623347846598052548476311704676432452580980822 (by decide +kernel)

private def s5 : State := (33,524287,162259276829213363391578010288128,[524287,131071,823,71,43,127,487,16381,154591])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v5 : StateValid s5 :=
  verifyPolicyChunk s5 [] rowPolicy 0 2182448250383755874028726388726510026223325689731512977154337819624207945813778277095059801192608232517915467222720962175903873523609039060451734562451644541838508821900822621132656474968979628060582059334071763702976566767422088901386937428798174241799904826717488359344227213400606848252497730532817874698903778852104672235625537022263499699371733253372972952182923903418965962737258233743735958606621510599660287683932154115246225442556825116061913694387874932466875800486014122417055650052500637434208686138918850246119445089227682702364472806607977199642487126681901322488358740814809205551369590311775604529841668588412139281199745898710313416806 (by decide +kernel)

private def s6 : State := (34,262111,1208925819614629174706176,[262111,15583,127,43,71,823,154591])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v6 : StateValid s6 :=
  verifyPolicyChunk s6 [] rowPolicy 0 21570726502170914091025422750530781776436481269503667427452233822862887960884244869059579846484776752516118346579055062890993529516099667493973557828378823361020855048051383962232991260668550024499505653139779311424261598243169855548446931728069485821828449323748135485851534298760142204176982916862876509892194076835890825617108672677062171590081367168002411126038106852711451255281956189453868860290268388075899033433975451303786312454002189506431487132368956048454558012546281018001258071647805652485831368349908585901932779773220107932233880750237788824531781118406333350562210865057646911371784177559962219558102345752261823521531670199387300266355918221706478265995690552157315260639319400580644223132851900837479366243906752580324529528408159056852534245946706420996008211614085606300133125617877048862446146833035389 (by decide +kernel)

private def s7 : State := (33,524287,2596148429267413814265248164610048,[524287,131071,823,71,43,127,4831,15583,262111])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v7 : StateValid s7 :=
  verifyPolicyChunk s7 [] rowPolicy 0 36903865441410910276551931759841220653679198065103903692745470786038664130184298912319788365464556747893247692258696284667482419381872696807772698178748019410555816034813868196956973183108839855035764271485659565364385708830509992022775084136291587903762116779135100815575055417290363644831419444159045857405276892895026197566025713402580999864312208052034716165918757256349362134608897160608802588191827163882313441860799417696044643114187584094701418949461538239717251427613726448403949652606571920752492553782522893671840265251862205805320903761556764784586855 (by decide +kernel)

private def s8 : State := (34,262111,4951760157141521099596496896,[262111,15583,4831,127,43,71,823,131071])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v8 : StateValid s8 :=
  verifyPolicyChunk s8 [⟨s7,v7⟩] rowPolicy 0 6187900359033844499230303785625853021519283920162698233144567198484813433299543264614280029576965954080941233685243733159004297379472409386188536625716892776309172098186476454722030039983734029002014824141435902576603792063961089043471294306034302491610993688020661589646926305684209054007193660012355180341222687463295639263802324166622746780363103178420598909 (by decide +kernel)

private def s9 : State := (34,154591,4951760157141521099596496896,[154591,15583,127,43,71,823,8191,131071])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v9 : StateValid s9 :=
  verifyPolicyChunk s9 [] rowPolicy 0 19133781599230547586834060017358004217172788819111690480481165682212593724277849808368612321975981534584436175410349035728053615639782547019830092516518884761800743595337974637840936828755023406749707097112311424150765260476138774491648863189432505805293707246257376450678008243103984603096048049943877902829895771772516071640963131364810440305932311889641757396760913065121751606706555110101725631809322497228941244107209397227229287 (by decide +kernel)

private def s10 : State := (35,131071,154742504910672534362390528,[131071,8191,823,71,43,127,4831,15583])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v10 : StateValid s10 :=
  verifyPolicyChunk s10 [⟨s8,v8⟩,⟨s9,v9⟩] rowPolicy 0 13707544717508629197409554673205349467649248822761867669113373426834415142621243003687979948146845127270193123398910649438081232349578311658911073675225390588088593404674222102122532199104441958021652217669233055924652391647898295578923221579503297551910250520457095864190336626485755145047441089998417609652069553735924853373656454066137582658560806087771963293843477229700853024225633972097422688153772232018042856080292283990868996248904905844542476449025747289382016553885871513769512490992840690604487898521069869496296706777647161 (by decide +kernel)

private def s11 : State := (36,15583,1180591620717411303424,[15583,4831,127,43,71,823,8191])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v11 : StateValid s11 :=
  verifyPolicyChunk s11 [⟨s6,v6⟩,⟨s10,v10⟩] rowPolicy 0 92507767058927171010964858324695198344315478543339186653416143635051403498281454532659384280858678760698759171510847729073893480912703024690746910529435553143675733736163509939557365005805631113115636944647658267940043371437512022391324297670150173510088711578181939498826830724479377974375615166110154158633459492895303332654745508737139178043281059554693811035030573301677823384560581461080976753236585845172933922899330494937225499001744665769276957261686111347218373105953126679826855582393850773885260994784388059556797438783858204514662547293709777700962118376262668816952718995227631702095395932141338892418940550801690910835583530066808426353010002085 (by decide +kernel)

private def s12 : State := (38,4831,4503599627370496,[4831,487,127,43,71,823])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v12 : StateValid s12 :=
  verifyPolicyChunk s12 [⟨s5,v5⟩,⟨s11,v11⟩] rowPolicy 0 48619729696329387758043512113930574412377573602913057164145685087169899099064838267211261979049237498004922329946535737359235853220830000218288797464177436695643562064202334673927482685918015102151934642804501593047943691191543551068952749351486621624551012840261303609675024977786369852139169985277117804697067374789404443445882395048754368134519046362113421037323598529580211496648260283435063207603395259288322356029849459171690487688676231127709593014496406669691607071371723691427006983307878857695381673 (by decide +kernel)

private def s13 : State := (44,71,268435456,[13,19,43,61,71])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v13 : StateValid s13 :=
  verifyPolicyChunk s13 [⟨s4,v4⟩,⟨s12,v12⟩] rowPolicy 0 16976323182973799029805344547887668903295313792449235130246539232483913693102611759645105910399799184503263266067063428727130102293731110869741536700409576686990494617869382409040334728449213658554732412561178621448239884243018071133809755404616840325984723739951184398688232551171355152647879184681108470308635097781164194718334250765388270392032884692162215716191458832461900863480396649864634770497715 (by decide +kernel)

private def s14 : State := (40,257,35184372088832,[61,103,127,151,191,257])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v14 : StateValid s14 :=
  verifyPolicyChunk s14 [] rowPolicy 0 0 (by decide +kernel)

private def s15 : State := (40,383,2251799813685248,[43,61,103,127,151,191,383])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v15 : StateValid s15 :=
  verifyPolicyChunk s15 [] rowPolicy 0 0 (by decide +kernel)

private def s16 : State := (41,191,4398046511104,[43,61,103,113,127,191])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem v16 : StateValid s16 :=
  verifyPolicyChunk s16 [] rowPolicy 0 0 (by decide +kernel)

theorem closed_44_71_0_268435456_13_19_43_61_71 : MathFleet.W114.Derives 44 71 0 268435456 {13,19,43,61,71} := by
  have hs : Valid 44 71 268435456 [13,19,43,61,71] := v13
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_257_0_35184372088832_61_103_127_151_191_257 : MathFleet.W114.Derives 40 257 0 35184372088832 {61,103,127,151,191,257} := by
  have hs : Valid 40 257 35184372088832 [61,103,127,151,191,257] := v14
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_383_0_2251799813685248_43_61_103_127_151_191_383 : MathFleet.W114.Derives 40 383 0 2251799813685248 {43,61,103,127,151,191,383} := by
  have hs : Valid 40 383 2251799813685248 [43,61,103,127,151,191,383] := v15
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_41_191_0_4398046511104_43_61_103_113_127_191 : MathFleet.W114.Derives 41 191 0 4398046511104 {43,61,103,113,127,191} := by
  have hs : Valid 41 191 4398046511104 [43,61,103,113,127,191] := v16
  have heq : ([43,61,103,113,127,191] : List ℕ).toFinset = ({43,61,103,113,127,191} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

end MathFleet.W114.ZeroThree.Branch61Compact

/- Complete finite assembly of the 43-case once the 47 subtree is supplied. -/
namespace MathFleet.W114.SmallForest

open MathFleet.W114 MathFleet.W114.PositiveCheck

private abbrev Fits (l : ℕ) (s : Child) : Prop :=
  Derives l s.1 s.2.1 s.2.2.1 s.2.2.2.toFinset

private inductive Ready (l : ℕ) : List Child → Prop
  | nil : Ready l []
  | cons {s ss} : Fits l s → Ready l ss → Ready l (s::ss)

private theorem Ready.atMember {l : ℕ} {cs : List Child} (ready : Ready l cs) :
    ∀ s ∈ cs, Fits l s := by
  induction ready with
  | nil => simp
  | cons hv _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact hv
    · exact ih s h

private theorem finish {l : ℕ} (s : Child) (p : MathFleet.W406.PositiveNat.Prices)
    (cs : List Child)
    (ok : MathFleet.W406.PositiveNat.check ZeroThree.compositeTest s.1 s.2.1 s.2.2.1 s.2.2.2 p = true ∧
          MathFleet.W406.PositiveNat.children ZeroThree.compositeTest s.1 s.2.1 s.2.2.1 s.2.2.2 p.cutoff = cs)
    (ready : Ready l cs) : Fits (l+1) s := by
  apply MathFleet.W406.PositiveReflection.derive ok.1
  rw [ok.2]
  exact ready.atMember

private def s0 : Child := (257,0,35184372088832,[61,103,127,151,191,257])
private def s1 : Child := (383,0,2251799813685248,[43,61,103,127,151,191,383])
private def s2 : Child := (191,1,17592186044416,[43,61,103,127,151,191])
private def s3 : Child := (191,0,4398046511104,[43,61,103,113,127,191])
private def s4 : Child := (257,1,549755813888,[61,103,127,151,257])
private def s5 : Child := (383,1,35184372088832,[43,61,103,127,151,383])
private def s6 : Child := (127,1,68719476736,[43,61,103,113,127])
private def s7 : Child := (151,0,1099511627776,[31,43,71,103,127,151])
private def s8 : Child := (151,2,274877906944,[43,61,103,127,151])
private def s9 : Child := (191,1,2199023255552,[13,43,61,127,151,191])
private def s10 : Child := (191,1,137438953472,[43,61,103,151,191])
private def s11 : Child := (191,1,2199023255552,[19,43,61,103,127,191])
private def s12 : Child := (113,1,536870912,[43,61,103,113])
private def s13 : Child := (127,0,137438953472,[19,31,43,71,103,127])
private def s14 : Child := (127,1,8589934592,[13,43,61,113,127])
private def s15 : Child := (127,2,34359738368,[19,43,61,103,127])
private def s16 : Child := (151,2,137438953472,[31,43,103,127,151])
private def s17 : Child := (151,2,34359738368,[13,43,61,127,151])
private def s18 : Child := (151,2,2147483648,[43,61,103,151])
private def s19 : Child := (71,0,268435456,[13,19,43,61,71])
private def s20 : Child := (103,0,1073741824,[19,31,43,71,103])
private def s21 : Child := (103,2,268435456,[19,43,61,103])
private def s22 : Child := (113,1,268435456,[31,43,103,113])
private def s23 : Child := (113,1,67108864,[13,43,61,113])
private def s24 : Child := (127,0,17179869184,[13,19,31,43,71,127])
private def s25 : Child := (127,2,17179869184,[19,31,43,103,127])
private def s26 : Child := (127,2,4294967296,[13,19,43,61,127])
private def s27 : Child := (47,1,268435456,[13,19,31,43,47])
private def s28 : Child := (61,2,33554432,[13,19,43,61])
private def s29 : Child := (71,0,134217728,[13,19,31,43,71])
private def s30 : Child := (103,2,134217728,[19,31,43,103])
private def s31 : Child := (113,1,33554432,[13,31,43,113])
private def s32 : Child := (127,2,2147483648,[13,19,31,43,127])
private def s33 : Child := (43,2,16777216,[13,19,31,43])
private theorem v0 : Fits 40 s0 := by
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  change Derives 40 257 0 35184372088832 ([61,103,127,151,191,257] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_40_257_0_35184372088832_61_103_127_151_191_257

private theorem v1 : Fits 40 s1 := by
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  change Derives 40 383 0 2251799813685248 ([43,61,103,127,151,191,383] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_40_383_0_2251799813685248_43_61_103_127_151_191_383

set_option maxRecDepth 32768 in
private theorem v2 : Fits 41 s2 :=
  finish s2 ⟨384,82834,13,1073741824,2799711,[390310,4418691,2612511,25926,444614,25926]⟩ [s0,s1] (by decide +kernel) (.cons v0 (.cons v1 .nil))

private theorem v3 : Fits 41 s3 := by
  have heq : ([43,61,103,113,127,191] : List ℕ).toFinset = ({43,61,103,113,127,191} : Finset ℕ) := by decide
  change Derives 41 191 0 4398046511104 ([43,61,103,113,127,191] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_41_191_0_4398046511104_43_61_103_113_127_191

set_option maxRecDepth 32768 in
private theorem v4 : Fits 41 s4 :=
  finish s4 ⟨258,65483,13,1073741824,5621685,[4418691,2612511,32796,444614,522503]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v5 : Fits 41 s5 :=
  finish s5 ⟨384,68538,13,1073741824,2794303,[390310,4418691,2612511,31334,444614,1403585]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v6 : Fits 42 s6 :=
  finish s6 ⟨192,58439,13,1073741824,7998298,[390310,4418691,2612511,74241,36749]⟩ [s3] (by decide +kernel) (.cons v3 .nil)

set_option maxRecDepth 32768 in
private theorem v7 : Fits 42 s7 :=
  finish s7 ⟨152,1216,13,16777216,27617,[33894,27617,118988,40821,27617,27617]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v8 : Fits 42 s8 :=
  finish s8 ⟨384,58495,13,536870912,847313,[195155,2209346,1306256,565506,222307]⟩ [s2,s4,s5] (by decide +kernel) (.cons v2 (.cons v4 (.cons v5 .nil)))

set_option maxRecDepth 32768 in
private theorem v9 : Fits 42 s9 :=
  finish s9 ⟨192,46847,13,536870912,3878224,[646055,316080,2209346,22921,222307,22921]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v10 : Fits 42 s10 :=
  finish s10 ⟨192,44626,13,536870912,3999149,[195155,2209346,1306256,222307,24062]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v11 : Fits 42 s11 :=
  finish s11 ⟨192,54296,13,536870912,3999149,[1771852,195155,2209346,1306256,19777,19777]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v12 : Fits 43 s12 :=
  finish s12 ⟨128,33355,13,536870912,5651273,[195155,2209346,1306256,37121]⟩ [s6] (by decide +kernel) (.cons v6 .nil)

set_option maxRecDepth 32768 in
private theorem v13 : Fits 43 s13 :=
  finish s13 ⟨152,608,13,16777216,55280,[55371,55280,55280,118988,55280,55280]⟩ [s7] (by decide +kernel) (.cons v7 .nil)

set_option maxRecDepth 32768 in
private theorem v14 : Fits 43 s14 :=
  finish s14 ⟨128,36129,13,536870912,5651273,[766980,195155,2209346,37121,29721]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v15 : Fits 43 s15 :=
  finish s15 ⟨192,42721,13,536870912,2979219,[1771852,1215085,2209346,1306256,25135]⟩ [s8,s11] (by decide +kernel) (.cons v8 (.cons v11 .nil))

set_option maxRecDepth 32768 in
private theorem v16 : Fits 43 s16 :=
  finish s16 ⟨152,1216,13,16777216,176603,[33894,27617,40821,27617,27617]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v17 : Fits 43 s17 :=
  finish s17 ⟨192,37992,13,536870912,2817629,[646055,1376675,2209346,28264,222307]⟩ [s9] (by decide +kernel) (.cons v9 .nil)

set_option maxRecDepth 32768 in
private theorem v18 : Fits 43 s18 :=
  finish s18 ⟨192,35582,13,536870912,2810843,[1383461,2209346,1306256,222307]⟩ [s10] (by decide +kernel) (.cons v10 .nil)

private theorem v19 : Fits 44 s19 := by
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  change Derives 44 71 0 268435456 ([13,19,43,61,71] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_44_71_0_268435456_13_19_43_61_71

set_option maxRecDepth 32768 in
private theorem v20 : Fits 44 s20 :=
  finish s20 ⟨128,512,13,16777216,65665,[223697,65665,65665,118988,65665]⟩ [s13] (by decide +kernel) (.cons v13 .nil)

set_option maxRecDepth 32768 in
private theorem v21 : Fits 44 s21 :=
  finish s21 ⟨152,28359,13,536870912,5651273,[1771852,195155,2209346,1306256]⟩ [s12,s15,s18] (by decide +kernel) (.cons v12 (.cons v15 (.cons v18 .nil)))

set_option maxRecDepth 32768 in
private theorem v22 : Fits 44 s22 :=
  finish s22 ⟨114,1824,7,16777216,176603,[33894,18407,40821,18407]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v23 : Fits 44 s23 :=
  finish s23 ⟨128,23690,13,268435456,2825637,[383490,97578,1104673,22664]⟩ [s14] (by decide +kernel) (.cons v14 .nil)

set_option maxRecDepth 32768 in
private theorem v24 : Fits 44 s24 :=
  finish s24 ⟨128,1024,13,16777216,32801,[32801,223697,33894,32801,118988,32801]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v25 : Fits 44 s25 :=
  finish s25 ⟨152,608,13,16777216,176603,[55371,55280,55280,55280,55280]⟩ [s16] (by decide +kernel) (.cons v16 .nil)

set_option maxRecDepth 32768 in
private theorem v26 : Fits 44 s26 :=
  finish s26 ⟨152,30701,13,268435456,2825637,[383490,885926,97578,1104673,17488]⟩ [s17] (by decide +kernel) (.cons v17 .nil)

set_option maxRecDepth 32768 in
private theorem v28 : Fits 45 s28 :=
  finish s28 ⟨128,21904,13,268435456,2825637,[383490,3579140,97578,1104673]⟩ [s19,s21,s23,s26] (by decide +kernel) (.cons v19 (.cons v21 (.cons v23 (.cons v26 .nil))))

set_option maxRecDepth 32768 in
private theorem v29 : Fits 45 s29 :=
  finish s29 ⟨128,512,13,16777216,65665,[65665,223697,65665,65665,118988]⟩ [s20,s24] (by decide +kernel) (.cons v20 (.cons v24 .nil))

set_option maxRecDepth 32768 in
private theorem v30 : Fits 45 s30 :=
  finish s30 ⟨128,512,13,16777216,176603,[223697,65665,65665,65665]⟩ [s22,s25] (by decide +kernel) (.cons v22 (.cons v25 .nil))

set_option maxRecDepth 32768 in
private theorem v31 : Fits 45 s31 :=
  finish s31 ⟨114,912,7,16777216,176603,[36833,36833,36833,36833]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v32 : Fits 45 s32 :=
  finish s32 ⟨128,1024,13,16777216,176603,[32801,223697,33894,32801,32801]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v33 (proof47 : Fits 45 s27) : Fits 46 s33 :=
  finish s33 ⟨128,512,13,16777216,176603,[65665,223697,65665,65665]⟩ [s27,s28,s29,s30,s31,s32] (by decide +kernel) (.cons proof47 (.cons v28 (.cons v29 (.cons v30 (.cons v31 (.cons v32 .nil))))))

theorem finish43 (h : Derives 45 47 1 268435456 {13,19,31,43,47}) : Derives 46 43 2 16777216 {13,19,31,43} := by
  have a : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide
  have b : ([13,19,31,43] : List ℕ).toFinset = ({13,19,31,43} : Finset ℕ) := by decide
  have hh : Fits 45 s27 := by
    change Derives 45 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset
    rw [a]
    exact h
  rw [← b]
  exact v33 hh

end MathFleet.W114.SmallForest

/- Recover the cutoff after the requested number of eligible successors.
The first candidate of each factor group is sorted once. Doubling a popped
candidate generates an increasing queue of later candidates. -/
namespace MathFleet.W114.Stream47

private def firstAbove (b p : ℕ) : ℕ :=
  let v := 2*p
  let ratio := (b+1+v)/v
  let lower := v*2^(ratio.log2)
  (if lower ≤ b+1 then 2*lower else lower)-1

private def initial (b H : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], p, acc =>
    let q := firstAbove b p
    if q ≤ H then q::acc else acc
  | x::xs, p, acc =>
    let no := initial b H xs p acc
    if H<2*p*x-1 then no else initial b H xs (p*x) no

private def eligible (q : ℕ) : Bool :=
  q != 23 && q != 137 && q != 547 && !ZeroThree.compositeTest q

private def seek (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, _, _ => H
  | fuel+1, degree, base, pending, reverse =>
    let (front,back) := if pending.isEmpty then (reverse.reverse,[]) else (pending,reverse)
    let pick := match base, front with
      | [], [] => none
      | q::qs, [] => some (q, qs, [])
      | [], q::qs => some (q, [], qs)
      | q::qs, r::rs => if q ≤ r then some (q,qs,front) else some (r,base,rs)
    match pick with
    | none => H
    | some (q,bs,fs) =>
      let next := 2*q+1
      let append := if next ≤ H then next::back else back
      if eligible q then
        if degree ≤ 1 then q+1 else seek H fuel (degree-1) bs fs append
      else seek H fuel degree bs fs append

def cutoffAfter (b c H degree : ℕ) (xs : List ℕ) : ℕ :=
  if degree=0 then b+1
  else
    let groups := (List.range (c+1)).foldl (fun acc j => initial b H xs (3^j) acc) []
    seek H (128*(groups.length+1)) degree (MathFleet.W406.ProofSort.sort Nat.ble groups) [] []

end MathFleet.W114.Stream47

/- Decode the Huffman cutoff stream and the sparse integer price exceptions for 43 to 47.
The decoder supplies numerical witnesses to a separate proof checker. -/
namespace MathFleet.W114.Stream47

open MathFleet.W114.ZeroThree

structure Book where
  counts : List ℕ
  symbols : Array ℕ

inductive Bytes where
  | word (value : ℕ)
  | branch (even odd : Bytes)

private def getWord : Bytes → ℕ → ℕ
  | .word n, i => if i=0 then n else 0
  | .branch left right, i =>
    if i%2=0 then getWord left (i/2) else getWord right (i/2)

private def packetByte (s : Bytes) (offset : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (getWord s (offset/512)) (8*(offset%512))) 255

structure Packet where
  cut : Bytes
  sparse : Bytes
  sparseBytes : ℕ
  tagBook : Book

structure Position where
  bit : ℕ
  byte : ℕ
  index : ℕ
  next : ℕ
  deriving DecidableEq

def endIndex : ℕ := 2^128

private def readSymbol (s : Bytes) (book : Book) (p : ℕ) : ℕ × ℕ :=
  go book.counts p 0 0 0 (packetByte s (p/8)) (8-p%8)
where
  go : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | [], bit, _, _, _, _, _ => (0,bit)
    | count::rest, bit, priorCode, first, start, value, remaining =>
      let (bits,left) := if remaining=0 then (packetByte s (bit/8),8) else (value,remaining)
      let shift := left-1
      let code := 2*priorCode + Nat.land (Nat.shiftRight bits shift) 1
      if first ≤ code && code < first+count then
        ((book.symbols[start+code-first]?).getD 0,bit+1)
      else go rest (bit+1) code (2*(first+count)) (start+count) bits shift

private def varint (getByte : ℕ → ℕ) (start : ℕ) : ℕ × ℕ :=
  go 32 start 0 1
where
  go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, pos, acc, _ => (acc,pos)
    | fuel+1, pos, acc, power =>
      let v := getByte pos
      let total := acc+power*(v%128)
      if v<128 then (total,pos+1) else go fuel (pos+1) total (128*power)

private def readDeltas (getByte : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, pos => ([],pos)
  | n+1, mask, pos =>
    let (v,p) := if mask%2=1 then varint getByte pos else (0,pos)
    let (xs,q) := readDeltas getByte n (mask/2) p
    (v::xs,q)

private structure Extra where
  mode : ℕ
  horizonCode : ℕ
  literal : Option (List ℕ)

private def extra (packet : Packet) (length : ℕ) (p : Position) : Extra × Position :=
  if p.index ≠ p.next then (⟨0,0,none⟩,{ p with index := p.index+1 })
  else
    let read := packetByte packet.sparse
    let (op,i) := varint read p.byte
    let (mode,v,j) := if op%4=3 then
      let (mask,j) := varint read i
      let bound := 2^length
      if mask=bound then (4,none,j)
      else if mask=bound+1 then (5,none,j)
      else
        let (ds,k) := readDeltas read length mask j
        (3,some ds,k)
    else (op%4,none,i)
    let (next,k) := if j≥packet.sparseBytes then (endIndex,j)
      else
        let (distance,k) := varint read j
        (p.next+1+distance,k)
    (⟨mode, op/4, v⟩, ⟨p.bit,k,p.index+1,next⟩)

private def decodeZ (p : Packet) (b c prior H : ℕ) (xs : List ℕ) (bit : ℕ) : ℕ × ℕ :=
  let (tag,next) := readSymbol p.cut p.tagBook bit
  let z := if tag=0 then b+1 else if tag=1 then H else if tag=2 then prior
    else cutoffAfter b c H (tag-2) xs
  (z,next)

private def lookupPrice (f fallback : ℕ) : List ℕ → List ℕ → ℕ
  | x::xs, a::as => if f=x then a else lookupPrice f fallback xs as
  | _, _ => fallback

structure Charges where
  cutoff : ℕ
  horizon : ℕ
  exponent : ℕ
  denominator : ℕ
  rate : ℕ
  numerators : List ℕ

def exponent (z : ℕ) : ℕ :=
  if z ≤ 127 then 7 else if z ≤ 8191 then 13 else if z ≤ 131071 then 17
  else if z ≤ 524287 then 19 else if z ≤ 2147483647 then 31
  else if z ≤ 2305843009213693951 then 61 else 89

/-- Decode one nonterminal row. Positive-three greedy prices are supplied by the caller. -/
def rowWith (positive : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × List ℕ)
    (packet : Packet) (_l b c D : ℕ) (xs : List ℕ) (parentZ : ℕ) (pos : Position) :
    Charges × Position :=
  let twice := 2*3^(c+1)*xs.prod
  let gap := twice-D
  let (x,r) := extra packet (xs.length+(if c=0 then 0 else 1)) pos
  let h0 := max 1024 (max (4*(b+1)) (ceilQuot (128*(xs.length+c+1)*twice) gap))
  let H := h0 * (if x.horizonCode=0 then 1 else if x.horizonCode=1 then 16 else 256)
  let scale := 2^(24+(ceilQuot twice gap).log2)
  let (z,afterBit) := decodeZ packet b c parentZ H xs r.bit
  let floor := ceilQuot (2*scale) (H-1)
  let (rate,a) := match x.literal with
    | some ds =>
      let allPrices := ds.map (fun d => floor+d)
      let (rate,cs) := if c=0 then (floor,allPrices) else (allPrices.headD floor,allPrices.drop 1)
      let order := MathFleet.W406.ProofSort.sort Nat.ble xs
      (rate,xs.map fun f => lookupPrice f floor order cs)
    | none =>
      let mode := if x.mode=0 then 0 else if x.mode=1 then 3 else if x.mode=2 then 2 else x.mode
      if c=0 then (floor,recoverPrices xs z H scale mode) else positive xs c z H scale mode
  (⟨z,H,exponent z,scale,rate,a⟩,{r with bit := afterBit})

end MathFleet.W114.Stream47

/- Recover the contribution of the remaining powers of three in streamed charge vectors. -/
namespace MathFleet.W114.Stream47

open MathFleet.W114.ZeroThree

private structure Use where
  q : ℕ
  mask : ℕ
  factors : ℕ
  threes : ℕ

private def uses (z H target lo : ℕ) (j : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → List Use → List Use
  | [], p, mask, _, count, acc =>
    if count+j=0 then acc
    else
      let v := 2*p
      let lower := v * 2^((ceilQuot (z+1) v).log2)
      let q := firstCandidate H target ((count+j)*lo) 128 (if lower ≤ z then 2*lower else lower)
      if q=0 then acc else ⟨q,mask,count,j⟩::acc
  | x::xs, p, mask, bit, count, acc =>
    let rest := uses z H target lo j xs p mask (2*bit) count acc
    if H<2*p*x-1 then rest else uses z H target lo j xs (p*x) (mask+bit) (2*bit) (count+1) rest

private def raiseUsed (xs : List ℕ) (target mode : ℕ) (a : ℕ × List ℕ) (u : Use) :
    ℕ × List ℕ :=
  let paid := u.threes*a.1 + maskTotal a.2 u.mask
  let need := ceilQuot target (u.q-1)
  if need ≤ paid then a
  else if mode=0 then
    let amount := ceilQuot need (u.threes+u.factors)
    (if u.threes=0 then a.1 else max a.1 amount, maskRaise amount a.2 u.mask)
  else if mode=4 then
    let increment := ceilQuot (need-paid) (u.threes+u.factors)
    (if u.threes=0 then a.1 else a.1+increment,maskAdd increment a.2 u.mask)
  else if mode=5 && 0<u.threes then
    (a.1+ceilQuot (need-paid) u.threes,a.2)
  else if u.factors=0 then
    (a.1+ceilQuot (need-paid) u.threes,a.2)
  else
    let i := maskExtreme (mode==3 || mode==5) xs u.mask 0 none
    (a.1,addPrice (need-paid) i a.2)

def recoverWithThrees (xs : List ℕ) (c z H scale mode : ℕ) : ℕ × List ℕ :=
  let target := 2*scale
  let lo := ceilQuot target (H-1)
  let data := (List.range (c+1)).foldl
    (fun acc j => uses z H target lo j xs (3^j) 0 1 0 acc) []
  let ordered := MathFleet.W406.ProofSort.sort (fun a b => Nat.ble a.q b.q) data
  ordered.foldl (raiseUsed xs target mode) (lo,xs.map fun _ => lo)

def row := rowWith recoverWithThrees

def zeroPolicy (packet : Packet) : Policy Position := fun s parent pos =>
  let (r,next) := row packet s.1 s.2.1 0 s.2.2.1 s.2.2.2 parent pos
  (⟨r.cutoff,r.horizon,r.denominator,r.numerators⟩,next)

end MathFleet.W114.Stream47

/- Check a mixed positive-three/zero-three subtree with previously proved subtree
roots as boundaries. Readers resume at the recorded cursor after a boundary.
W406 uses its reflected natural arithmetic for W114's positive rows. The original
packet, the zero-three rule and the cut-based cursor induction are W114's. -/
open Finset

namespace MathFleet.W114.Forest47

open MathFleet.W114.Stream47
open MathFleet.W114.ZeroThree

structure Node where
  level : ℕ
  lower : ℕ
  threes : ℕ
  scale : ℕ
  factors : List ℕ
  deriving DecidableEq, BEq

abbrev Goal (n : Node) : Prop := Derives n.level n.lower n.threes n.scale n.factors.toFinset

structure ZeroCut where
  certified : Accepted
  after : Position

structure PositiveCut where
  root : Node
  proof : Goal root
  after : Position

private def zeroCuts (zs : List ZeroCut) := zs.map ZeroCut.certified

private def zeroJump (zs : List ZeroCut) (s : ZeroThree.State) (p : Position) : Position :=
  ((zs.find? (fun z => z.certified.state == s)).map ZeroCut.after).getD p

private structure PositiveAt (s : Node) where
  proof : Goal s
  after : Position

private def previousPositive (s : Node) : List PositiveCut → Option (PositiveAt s)
  | [] => none
  | cut :: rest =>
    if h : cut.root = s then some ⟨h ▸ cut.proof, cut.after⟩
    else previousPositive s rest

def runZero (s : ZeroThree.State) (zs : List ZeroCut) (packet : Packet)
    (prior : ℕ) (p : Position) : Bool × Position :=
  checkPolicyWith true ((zeroCuts zs).map Accepted.state) (zeroPolicy packet) (zeroJump zs)
    s.1 s.2.1 s.2.2.1 s.2.2.2 prior p

theorem verifyZeroChunk (s : ZeroThree.State) (zs : List ZeroCut) (packet : Packet)
    (prior : ℕ) (p : Position) (ok : (runZero s zs packet prior p).1 = true) : StateValid s :=
  verifyOrderedChunk s (zeroCuts zs) (zeroPolicy packet) (zeroJump zs) prior p ok

private abbrev positivePrices (r : Charges) : MathFleet.W406.PositiveNat.Prices :=
  ⟨r.cutoff,r.horizon,r.exponent,r.denominator,r.rate,r.numerators⟩

def runMixed (zs : List ZeroCut) (ps : List PositiveCut) (packet : Packet) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Position → Bool × Position
  | 0, _, _, _, _, _, p => (false,p)
  | l+1, b, c, D, xs, prior, p =>
    if c=0 then
      if xs.Nodup ∧ ∀ f ∈ xs, 1 < f ∧ f ≤ b then runZero (l+1,b,D,xs) zs packet prior p
      else (false,p)
    else
      match previousPositive ⟨l+1,b,c,D,xs⟩ ps with
      | some hit => (true,hit.after)
      | none =>
        if 2*(3^(c+1)*(∏ f ∈ xs.toFinset, f)) ≤ D then (true,p)
        else
          let (r,next) := row packet (l+1) b c D xs prior p
          let cs := MathFleet.W406.PositiveNat.children MathFleet.W114.ZeroThree.compositeTest b c D xs r.cutoff
          if MathFleet.W406.PositiveNat.check MathFleet.W114.ZeroThree.compositeTest b c D xs (positivePrices r) then
            checkChildren (fun t reader =>
              runMixed zs ps packet l t.1 t.2.1 t.2.2.1 t.2.2.2 r.cutoff reader) cs next
          else (false,next)

private theorem mixed_sound (zs : List ZeroCut) (ps : List PositiveCut) (packet : Packet) :
    ∀ l b c D xs prior p, (runMixed zs ps packet l b c D xs prior p).1 = true →
      Derives l b c D xs.toFinset := by
  intro l
  induction l with
  | zero => simp [runMixed]
  | succ l ih =>
    intro b c D xs prior p ok
    by_cases hz : c=0
    · subst c
      rw [runMixed, if_pos rfl] at ok
      by_cases hx : xs.Nodup ∧ ∀ f ∈ xs, 1 < f ∧ f ≤ b
      · rw [if_pos hx] at ok
        exact derive_of_valid hx.1 hx.2
          (verifyZeroChunk (l+1,b,D,xs) zs packet prior p ok)
      · rw [if_neg hx] at ok
        contradiction
    rw [runMixed, if_neg hz] at ok
    cases hc : previousPositive ⟨l+1,b,c,D,xs⟩ ps with
    | some hit => exact hit.proof
    | none =>
      rw [hc] at ok
      by_cases ht : 2*(3^(c+1)*(∏ f ∈ xs.toFinset, f)) ≤ D
      · exact derive_terminal ht
      rw [if_neg ht] at ok
      cases hr : row packet (l+1) b c D xs prior p with
      | mk r next =>
        rw [hr] at ok
        let cs := MathFleet.W406.PositiveNat.children MathFleet.W114.ZeroThree.compositeTest b c D xs r.cutoff
        let run := fun (t : MathFleet.W406.PositiveNat.Child) (reader : Position) =>
          runMixed zs ps packet l t.1 t.2.1 t.2.2.1 t.2.2.2 r.cutoff reader
        change (if MathFleet.W406.PositiveNat.check MathFleet.W114.ZeroThree.compositeTest b c D xs (positivePrices r) then
          checkChildren run cs next else (false,next)).1 = true at ok
        cases hj : MathFleet.W406.PositiveNat.check MathFleet.W114.ZeroThree.compositeTest b c D xs (positivePrices r) with
        | false =>
          rw [hj] at ok
          contradiction
        | true =>
          rw [hj] at ok
          apply MathFleet.W406.PositiveReflection.derive (xs := xs) (p := positivePrices r) hj
          exact checkChildren_sound (check := run)
            (P := fun t => Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset)
            (fun t reader yes => ih _ _ _ _ _ _ yes) _ _ ok

theorem verifyMixedChunk (s : Node) (zs : List ZeroCut) (ps : List PositiveCut)
    (packet : Packet) (prior : ℕ) (p : Position)
    (ok : (runMixed zs ps packet s.level s.lower s.threes s.scale s.factors prior p).1 = true) :
    Goal s :=
  mixed_sound zs ps packet _ _ _ _ _ _ _ ok

end MathFleet.W114.Forest47

/- Numeral blocks for the complete successor-rank and sparse-price streams. -/

namespace MathFleet.W114.Branch47Data
open MathFleet.W114.Stream47

private abbrev B := Bytes.branch
private abbrev W := Bytes.word

def packet : Packet :=
  ⟨(B (B (B (B (B (B (B (B (W 0xba753ebfefd77fa836285c67fffe09582a4020424b44a80d6009d617cfa7a2f5fc27eaa1ce9ff3cf3fbf7fff818a65834850b1a522a2a80804c49605a008950ed0597769022f9437016c019688006d59207d6d53146e898a805b8a26ea569c104503bde743c40250d4d8b70471702788adeff777082201cd12a0a86c09a229f2dbdeddbd1451144b22168896256aba106196c8698a4aa001624b8208bb25fb6e932816a0287ae942546d9d324591ef042034dba80002b6906ec1f52e54b7260451996f220a2a108426224a4d2a376e3e3f51108188449026a4311f80d050a1ea5eeaf3fb81ec7f3e642842b1540241d1ba437d29c99fdfe71b08aa58b6de0b15294a650a8aa522a200287a4b44d0b6ee3622604b100b140b69dbbb862012c4120891040b95a87ad3f9add97a8722450194ec1620886e6b0288856e0b4003892255076e20f63edfbd0b44b7dddd0e10c55613a20096858662091189220da4228840d552b60bb4e1b44d55400a8ad6960020b6a572bbe0c44ed09212b17c875aeae513452839c1ba3bdf058a9088fa22a40321402d5427d63bb451a0026dfe0ec9fbfe40844843504b519ab00181a5273d00d4429490294e500922815b02099134922851a513dfcfff7c828658a83fc4e6094a587e4324a8a6d77f7e8ac4fdfcf1faefa140405b589b48e4520275878a9e04a0ffe71660db12e53bfff9e77b7fef) (W 0x49142980de928296445b410b95062a6d697a8008b72e6112c6a401b184d213682c9fd4eff7fbda10b524154448dc4dde2142989848fff39def9d2062e9f3cf37dd298a00626b10004b995058881049414520960444b16d09806deb292208bad9b68448a4feef03a9288258968802f3db9282128ac0dade740a8a960a58dbecdbde9688a508a06d2305d0a008d00b51ecdeb72d04c5025422219eeffcd214442c40b56d2980d004e6976c88044b885492a82d442010612977289fe438f97c88f9a6432482886d8948000160dbba04ccbe34b91b0a2c11089020d314df3bad1ba8dffc10a14408b60820d1a5b13b90a22210aa85b6230dd0b200ac09409a7a03c016608910bdedbe27a29defc0422829524adf777e6f9785088a202822a2b6858a448977b36d4905248a007a2351a1dadb21defb4304424388c0966fca095115bb13d4e4f3dfe4b7850a802ab04e50c9c6293fdfd84b22001aa25b202222a02c10289208b68470420a27105b33b90702ca7a97800e44263f3ff9072a014b06b7ef5414451010425b3b99eab4ef62f7a964dffffcde404804906ab750942a00a0c2061a78a97edf01b6046c405d08da9682a879dc3fdfa102a45c6f22a2db1310b4654bb8341092a0da3d412ca46c8aa26d9da8dabfeffc40c1024b44d5430102816803a19088606d42158a80c5a50b8512d240825812c412c52624098562293076)) (W 0x11c225114b854b09aff30962a110890400db42a89293ef0193b6098835098835819808b62df5f740a94ae01e88042d897d278a44c84e98fffb7da82d15890e50a5dc77282ab0c6f981084468f9e0da93a13efff3fffdfb947a0a8a88a55a0758a2dd7beae414502cb894fbfd00412c150928446dbd148d812869cf07f6f989d643e4df1f6029a06d0b85900248a020dda9c97d80f834a7cf0f140908856e93bfdf43045b2aa220524bd4f0bb97aa92f935009122f200d100810a21dd0922514028d614502cb5072a842412b0044b68894a9b4f04d9f5fca9f2e77b0f012e5b224402b7de8104541a4a9b28811024bfd880cdf7fabfbf272241ec9b9fef8104349644908028972d292080b54b6d12b4e593248a850022010b00db3a50eb7d099450806e4201ea06c24ef54e7e67dd12a08a4625d98152106588c07aef778048046e2e2152b4ec3beb4ea0368058823af5764d5440d136df052051b19444f21d8ab83b51d59d4405882980aa14b02650d7dd4281182204c4029408206a590208e9da2e6c1122880d0d4003ddf31db7e71304502c104ba264bebb64a08826da61c3ba5340bd9d28a8a8582a882d726d88401745c01662818550a7f96e2208622196e84088bfa17e139f3fbfc92722948075eff99e8890021c8844034124a0620b15813612415f8875dba608b150b1a2f97c808a2d99288aaab6048d225a7b0972e7)) (B (B (W 0x122d542ec470fb6def12d586da8600b604552c8114095546e41d2a2c0b35354149436bfef410e99b20507506c8a9f3f981580a8a842214086988a5b01b08a26d5b82588a685b8ac8d72151dd7d7e6fa75a02a80548449a04b1ec3b000b840651ae6d2842d1de9e4008ac8100292ad2d200a9e4fc7cc0f7034bf9cffffef79f8800da96801245b444de6e02b5244441b12e21428988d6251151698214b94477ef09d6897c289022db13088a05d8d600b1046cebae8988d41029c05b6ab58965272a3dc0f2e743d5f90401cdb610799b0d15effcbd7ffe93a028aadb7b278aa5286529da402c8dfb0a20022090442ca1eff7db12952e4437c452d0da9defa9886aa9049b88f77c3e4091a022b94940ade96452de877fffa92802882de1db16a948b7100b458aa42988aa200a2260db1210222112b0251d60811069c218efdd0491226a6920916e5fb06f4b0a28a22037ee923b50b841a72a9382aa59dbdd50101b5b2aa8aa2544262a771f223210d23b9f868082c0525145808576830815a9a8d2c0966fa7bcb704d10b14e43b1141442c5b804001848a8402366502211e3e9fbf2d40046201162251da40825a020ba4da4e7780757b695351410420b02e448005524c13357c0f9138bfdb05ca062c0424aa25d046122d0ead09f9be4b04c0124d04b12d51f35d021522c5f4258825a0d89222aa4b7613a858a86853dba1929089) (W 0x4909aabb132d5160215ca7f28132b5ef10fb14c2e4fbfb0495b6eff387824844c0d644004b104b405b9a20421a22242c60bb132d11482c780f98ef10fb7ca0ed5484b843dc7b7ebf1f2828b6402c5113b27dfffb40212042ac0d1162ede49e88b654f781889471ebbfefe7f3218225a82db54ef7f9ee44454404d1eb6e09686c0485922850b1d00402008074dd050858524143b71bb4ba07226ab77c87924d13753a4b3401118bc97bba5d200eaa0805916cec85d8a0101df93d81088a85026bbbc09648b4b4f301b6ba407bd214b12c40406ce982f788142e41b100b1a5201281759b8622514bbb7b80c82dd5be43dc7782080d4568160a11a189221160098a25106c4b006c4b1141412c9520d6764b02a0972dbd0d5589220288c86e0b145ba240c893b67d21a06d0188880e1880a543a9444d39df44a408150b1489045b07d674f89ef8effef7211289002ce54043ac27f10ffff313f57d884c410402544eda40a234108aa448a6f3432cb010095a1a0815e97ebe1302b68522d1db13e05b2896509182a208588296766b7a8008d49c1cecdda5e7d33b0504c5b6a508041288a502b6ad89a8280d05446c4b206234bfeb52e61371bf3f114544a4986e5baa4a8962290a88962d41401b02da6d808050b44e4ec49fcf7f7bfdf726008ad0448a0828b62d45845bda1782d81201c5a2cd25cae499df96a2160aa8a2e4b68bbb)) (W 0x2244c284a51251ae27c8e5bb9ba02d64efdd0d2c25a0acf393dff7ee140491ecb6145e52006d4bd925f09628aaf785a2bc05221090e6be40805aa8b5b794b621c22ea57edf631205110a6b7b27a2d64d11b6a9a0ee1081db96887d9fa81000dbdad6cecfe77b0215094c11c5164c82a220a065dbb65441048a252836812a96105b35dd4d1340a22215046d4b43272a168025102294b48118001154a8247efe34b4a110441409d8baad277707b69e4e4114db362a8222902096000ba4306988545409b1104d77885034457713c4426cbda1826a692aa8a5f9fb99de92808d406c8188252a4510d2a6a0b4bb50733edf4b221241415edc04c036b76d229a283ac92730411114cbb605201505c1b62d741314cb462a200475a936d02d140b1021620b100bb1262028d62d549b04294211297a0389808a6da3c0e5bba52241f4424bf7f9dd294a9eee502c14cb8700620120d47f6f4d11011162893691c9bd5f031481b5bd6e9a088848a810842e2dc92468a110a1580a2241a2b48174fbd21d16800c1822022112b5b48972c7f9444002a86d491439d94ed0960924a82554f90ed1f3a13085fbfb400282e842df5ef2fbf3497e3e114540b8d72d45a5bc0d04d85203006d5b0a8890b96b6327be0792bd13110bc412223400b02dc10209965412a17c7e5b8858960e000b2c5d2af5a6969a0eb104048a02b7848adada9426652040))) (B (B (B (W 0x2d19f381ad2700b917db2c00b91887eaf9ad0d0124a22762098825a216ea7659802e9af83dbffef37fff81aa4425d45a5201145bf21eaabd1b8a449a58776a643785808a9436d57e9f881441a468f1e916aa0804b12c006589021534050591202262cdb6102d519b2613545459884cb1efee26a08044b3d05084a808444522088a2d116bb6452d6d2802b0ad48a858806d01c4b28dc5fbde2977a8002413450a42ac4d452dbf2920a447bf268a22288b7797500445a8bb75435524b720ec2d54afeddc7b272051c04209605d524a681d8850a6dcbbfafd04c5527d0fb140c40221120845d2d7042cbf25080145b1ad67db4215a1082282d8b600899606127809456d296aedde2e4bd06c51502eb901cab2364d00db620122b62d11b04451b5145529dfb0e50e04a80ad8a8f6da2d55b4012a605dbba58a7622285d2fd5f7bd0009604b034152106c4b540b6dc3969e82605ba25a681bb6e4f7290ae4864f9fdf9b209600b684224422daba29c242ae53548296149d0f653e3f45254aca7caaefef773754084a60b650a46d8844698844e9ece753440458020b24800582499bc8b4690301886d2122b026881495b60d41c4b6051201c5e2068ac5dd3b115b88046c098d95e4f75022620b91088448201daab266e2ee095aa0a5a6fa4e7e4f40049ab421960844ecef26f77ddf1351545045ec6d5b8804412cc002a148db8da4a2) (W 0x144409882d1122419464a2d882a2f575a810b1a5d1dabe04906828c24c27d20147f2a1910f3f7d7efe7b427b2f002c5104408840daa4ae4b588728168a404b00b0652e04eedd865aa22a722162a12205a6008205a26882a55a432c2cdf0b402196223a9442318afd7e4ff137d100b0fcfbbd438904d1408814044bb085752216a0755b1308b14ca4a12522e3ce27d8cabee7e7f3dd04c496c80762f9ee02384b82588204c402b125d83a50a9a2226c91a2c2be8544e70791a296549b529f9fd89da81215051021aa35553b456d778af46e0a68a9d64028126d60a135106ddddbbb072a54012a0b454b7b21822016080d912251ef64bba5f0ef94f31daa484033956f7e8782725baaa040d4ba85a20a15216add9ed837cbbe1b828aa0ba244144f5b6cd84081010a102a1d2035b3e900895fa36617b2f5510d575021782f57ae0f31b6f13544522aa3a29c82d14916c22883604addd3f9f360584a02ab6a4882042820a1152515154b8b625806da14ab7a9829a9e029688dab654095a88440416229414a5f7dd932843697f03b1d00840a54d54bb816217a06da32016df42b925ba045b9d7f3f9f802a42100bd12c810869b75d288a258804c51288163744b7a9001a22ccb650844854e26e02936c32dddb40a45ba0b4a1a87a4fa81044606d88f9fdfc1e0068b32c4441babd03844ada13c50758627fdf292a3adfbbb4897a52)) (W 0xee02b175ef6e08f39fef04516c34554404552c5b0822966d49050b6e494567d3262220ca96650b0154db961435098f9ba6201622a06ddb968a8880504903216aa9a1dedd5201e54e0a2262eb1e6f88580a6ac9dfbba908682762bf430d91dfe93bd052c59bef4e512e4b119804e5b88d77227bef13025808888d656b08b6768885620944a0581a2214a1253651e43edd108986949b0e05b525426f3a4104a22d61db102ed81b624b11417b4f109444b086829a2897fffc0488259aa058690242c402746ba7ca373f94cfdf272a0454db96880801c1b6edd74041015d675bca8420a8ae81f80d10406ca8f27b4f5195a02c514434ebeb504b94a108b0911411cb52c49214412ccd124593a24b132aeef1dedf1384aa02dd50a46023815852a48105aa088da4a8704b7aa1918668ba3fbf7b8825bcc027105b0262dbf88628965a7cf07d2895f3e1bfffdebb6d20961041b12d502c5004aa424541450114818062eb42b55d2096088aa5b6f4665b82650922c44adb2561964414d152760b844259f6f94eb9bb6d4200555b280a6049718754a7dceb14400b448820d49aa8254506b652a293e7efee0951e4f65000429ba0c42ef97b225a72dff76e0828b625a0d852042c8185209654408120b62d95bd4b97262a16a800122cdd52046d096fe94201e9624c532595378549547ba2d6bbdb865800620b55ba408d71ef7b6fa28014)) (B (B (W 0x14110b042244654db51728aa14e5ba54427d82caeff7f9fb508898100a620bc4120201822e1120b644024b248a20421b6069881029205adc97065294c0d2dd9d00886d299765491544825a12d42496cf2f215045b26bdc9d4421a05ab64088a208416c4b502f698826ec1a2ae8581b20969aea4414ef5228eaeb7c4f88586a7e08a0a55c1265420efc6ea1105e08b0b0b07cec000b2d34ef9840e9f9f93d90f8ee436c14442dc95e200104c940b0039108a1ac67e64304912829d84a8736a76621122551d2a0e427e707f3f9fb24084209624b04c596262812e4d205800558520e40328144104b110891100b150a8a6e818c1d685236bd8708a420a042b0755b68ab7b69020b04289685d2268804d5e38688bbaf0d6987089110b1441589000296a24b65b76c00eb01a8ed6d08968885589610a59b2adb216242c4129100eabf0dd0d8149520aae7e37c28a82d515341098258a2084548bb77ebde9e0f006c09002224f7d2406002c12196c4f874015c8222518bf3ed3a44002842cabd94bd71f2139188240241240aa0b244b6db2d05d51e0a60c9becf3744b4cd93dbc7f7fb815aa22a82966d8140240888de529a0211a8591376818029b27f1fc8a6dcf7e9ef272a8d502cc4badf819654ef00b1a54e4480402622412c2112224144954ba804d192ea6e1d2244260922912004da96d613111210616da8359120b7f98140ea) (W 0xb1e0b2b1b005b1b0f42520148922ed12b104012d12e0bd76a908484495b4ecba84f22edf366d1b28162201c59600c5960ad820168a28aa82f8fadf0265abb62588c0122802415b58970adad23b355c3af1fde929f5de4214512cdb525191da69a058dc21362822022299a025001b0b49e525a18ae9fb654b11d4256d6fd33655514500c4b684a8104b28aaa4225121a02e0b101411b12d91eedd2914ca96fade9735a108625d1620919735154140c496201211b5a56a9b2e41685002221322e30949ef6f812009806d81d842c277a770f23b01913c4337109188844404db52844bf0d689a0b654902f54956f221be29eb01bfe3e0189f406adfbfebe0752401209a0b6041035b65e42c1e2b678a97431c1f9144114d412d5ed42048885746b88c0d209543750da770a828876d7a56cdf075a42ae717f7f6f420500c4160b690344456ca002ba2413406c4b44515b82b214d5f01da2778258d3ee7c07587a9f6da988a0424445ef421120b60da810897009506952f6def710a9fa677ebe4b8089282212a11192289d28e989927c7e53af81184804101a0881123227885a5fdfb740225d8104296a84ecf73d547ebe4b524515144144d4b62d5b88502c054590b7ad9782c0b740d164db8158feb65d02c55250846abab740c83b80852e213ded69a80828dcb45b03c55210b450b1edad93de76630988258a82084114db5244a569)) (W 0xb10702956a8aaa86d2fe26b2fb7def5be2b3ef81405251918aa8b65404116e7e6912b0a58a2202b6ee0261bb5b096d8d7712d102b92600e802c452d9444424bb4104a5599cf86e870002a982d812b622aaa5f77a88b206604b4448584a3ec0426d2d2c51a0f73efffe7d8d0720b6445494d7e6e727583265a7cfdfcfeff94011a200b194a121448120624bb44b911014cb92882205244ad3108158a02228b6b7c4b6c9872a8828cb9602621d41b4f56e4b15d042ac8b4d932844498422b48600b6858a22b050508aa26859208dbdf5968462a1ba544440c316bcef108944b38144a8eff37bbc4941243b3d041289a25a295adc61072120720128697a8148d36d287fff1d03292a2248e02d45146d9d0f4488446902d402d5edfcfc408244adcd1fa22de6dfbf1f3f1404c5daa16c816a9f0f546c2d2170dbef876a501429aa486081ba44502412c50d6ccbbeefb849504d4f1050d5a9e07b5aca03a4fbcf4f54df28f9812214e952102b3782647e6fbb10505b224d4458a0a2a87a5b2043ee4d95b0f3dd04b514d4129a80aa76bef79e2851bef77d070a51608982506a77d0080025804424901ed6438990884488858826d18158621334f9044bc57b3fdf812dc0520e1bf2107f3f1074230145dbf77ffe7ebe5b28960a0a20c4069108a074b7b010db9dd0ba7402438a0450a4a2082ab6855828960fc436825822414b930f50)))) (B (B (B (B (W 0x82a06acdbc0d916fb77521a8753be03d045ba2eae2be27d0ff89fbba2762f944500515228a25b9b72d65130048ed966c2aa8d4f57d6abe078a222022121b21c69e5f8ac08bf76e4b11782f10b1eb76b1dbf3bffff3272a60a18a2a88a508886d0d440a88a5a0884ddababbbd25a2225255a4aa28288844502c1089d26ee95b8a7a436c509188c06529aa05227647d035ad9ebff636288804150b912ae852bda46da848444510d564976509285181587adf16a920684bdb2c1540b12c6ea07b69530541b12cc0826d170a0abc6d0b105b2a444dacbd6f9ca27c2f04506dcc2c5b8814c0524424a88570cbd2744f50a43cd3fb9b004204a293046cebfc04102244a2345424347b82cc529dbf8788b5a1a49b828508b51395da6ff2bb21b097ef6ed36d8158028885624925751722d1ee4c50c5464008022ca93250006509882d116c0996a86dba85888088dd1b8896885a202896a8edd6d9f7b60354b1100b05c49685084436b431ee3704118a14d1d2ae81aa586908df5853ef9d00169c78d797cade81040d22506ca1d8bef70608ad21c8506c81e24df74e31bf4341406c5b0290b201222444932a54244a280aaaeff321caf7e9a637e5b809458a4a8a4c88256a0712e99ecfeff6502c0405542428aa25946fbb2d445b0a8a8ab6a5226a6fda6d0410c9068a4441ddd610c542a5f31d2210bd54009032106209af89841277fe) (W 0x5b4fd0b6444484a08a00d4b6ad96aa28e24e55126cdd898848543b7f1f800494bf90c80f6c8b7d3e1171df7f9f2aa0ae4ba40a252a014b50176afaa6436c100dd1c99dbf09a2d842b100156980d458806e6321d0e6034451e92ec3f381edf37f1f2844506c6b8aa85a72bd342020970eb050830645288223659b0a17d6f50441db16484484a8400aa2b68d00b66c2e0d011409f2bd6d8b8020b25b8a3a5d22bf0b9188dc0da25b02c0b6a56e870814355a6c77391fa8408ad214554b448b8df7a12a90a274e6f7a14851ca6dcf3f41242a4d250a62295adbc0d24d44c9b5f1eef704150b106988162121b503457519f440446d2120e216b6f800100b6e01045b8cf79f9fcc0f0021628712055225e09e6f680b38f7e6e74f7dfdcf1f2215445210150b058422c1d26e83f20bdebd019688088a740b0b751ac27bdf3bf9f70310224429422c2c09b0456d690f2c914b8882da296a532526d87cb794888814c592decf0727051251248a142d69eec47e3fe42c95b2f729df07424080d8a24e012c91a2aa4048940920412db9779b0016daf560cf0fd4e49c9f4fb0ce3f501290b72448a4090ad512d09a04146e9328106d22b03df73f7fd8f2f30381881c08894802962d54105b1211658a70eb9d041a49948888aab4b601d040a8601a96a2046af74ed442ddf9f30bb5b84f421190a26b8aa8199c7c22028085b6d7106ea46801)) (W 0x5a8a4d84f502bc2adff84cf878ab27ba822c4922120ba0bb4e61371dfa128965449f93b4104d778078014dd12c801d1719fe4534f00154b51a34b82ea2640befbd7fffd1411c4422441b15024229136142962698722156e51b5d4a5f30bf510c4168a0d2a1680d0d4b604445b2f014b10778d9bf29d3f002ca589a06c1205a48248b0e7d7506736220216224442d9d0ff5bd26d0722d1355014dbd6933efffb405449f4e250043521da3420bfbf7ffe7d2a2a1628da82e916c52e81c8018840b4ad4b0150210300dbba7bdfeb1cf7149080e616800622cafcce3ef654f1eff3ef10c40251d5b6d806ac4ffe4e6c03115b201109951450c50629824411d0db521158ecb609aa8a4a804aacdd46455497a2aa7770ddfb44b1ee1d604b00a8d6b63bfc3e0505040168db488252011445046d5b2ac825ce815822b711b0254ad9d871ab1ea8aa28028a60cd7a68cbcf7fcfa708dc5215519702414ba5cb590a1bfefcb20fb1e06c2920b6446c81169b0af4f6298acaef53444d7622b044506c0b41b56da19ecfdf9f9f8a5a7dfdef1d8a4a512d558400b1e503c1b25efff7e7fff73d44c5422c01c54210dd1a62832268d9521140b8ad4bf8d5fb9c364191224d14b5753b45a5246cbe0b45885409512ea58fda93827c6f8890585291985051e53e1104891454677dbffef3091648440209284c887d43be2da12254254b91e4ddaa)) (B (B (W 0xa8aa2a2284314792760811069204499345004c4426c438492eddd6549510945a804d11abca138b1f321129471437162efd3a1becfefb22544cb96002a10628b442c01a189df9c8810eb7677a94409670b2542a402da425006d69d4fe5f34db9ed921041cbb2a5aa006209d63605048a05c8b6f906d6e45d0a084400125dda01baf303a1020852eddab8fb4e37144b15155514140144a2f4d66d0b54b1444140b45b80c2f4d6407444afdb24028208244a1b489414d3bb4b8aa7db4475d35da22de5162a2a0af736603d1d8a28b74e170a0b15219108002195874208884e554401c052b6982a5a529ea808d4b66869bea18aa48858b61441cd12e5da2515b1d492140bd146ed92aaa0d825a15812c5023536092214216223b0109425912e00de882d44f0b62920f50adc968a324b2c5e6c12d1962a2a96582ad9ec43d1b2e0a518efa6a2a564ecc79d3f451555db960a686389884d43510b416a5866fafd969484bd37d1ba2988a82db44db9030510451a2a36a0a22068db969e882a20b694dbb654d0005882882d295a02048a3a1ba0ea00d12d406c7471bec174278702e26e8952751ba2ad272220b624680b11d59644f4a60b4504b55ba2eab6218800d402514b43b1416dee5000b55b42044588e046db062a166a0d0011ada7ee7c3701029d808086422520165cda2351014460a5dd1af8de0d4088f4964401c49604c5e2) (W 0xd437dd100962092d747277b75410894827108a040a8a5cb7244428c22c45cb070862f7f7fb81122a426ca5a9cc679f3f0410dbb6555454b111446f2951b1cffe1e2224a2aa20d896a58022c88d6dd9522e44a2e29ee4db5054aca93a4184ca3e10e7f7fc040034111194d068ba03d06c2aafe4efb113d1c94f84fbf3f33d1f20104b104b887460898048842245452ded6da90894d080a22245281215c012b52152545254f25da2941db0f43415c042340962a968bd1344777720df4e1090221012627a2f4d14010b244a07cdf742c09aa24275f8eef9767b132222002210d2ae5b178005022c898a880042ba6d0b15a11254802d1548b0741b729b088a6d84025596a26aa9c8e43651a27cef0660b1bb3ba9880862db125114014ba4dd9608826d0b116221028934010b690249f7402849451527dfdb14508908625b80b56da2a2b604b025024811092c9d2d0958481b20b62d1545db9a9e6f8814692d3bdf092290aad2108912f70ec402e9ee8922c0162294940e5112d4d4bd924f39eff7e753044414dd1240c0b62d502c4104d20642496f1b4a44d112c492db868844ae21600bc0b6d614112cdb5254a672bb77a0a6a174bb1365215218b7a1e8899c7cbf9f0fb11405416c8174b7b04124a0a25e52de03bd3dbf13016b880024139102022d6920f9f0d20662a1c5bb13c412b04002a2ad4b1b60096209241262ba13c442)) (W 0xf9051a0444b74444db0a08824811b934344124a29614416c0dd0b284dbd3298878e0e7e73b4124df7782a036547bbf89a0ade7b34e9b05b60450db1a4841b1854a91228188105189768a74a877a7841200e58522b6407022425054bc1dbadff70441c46e4d072288961021ed5d4ed0b629a216e7a6a82aca00096a69e8f7f950e47b20bbb8074a158ba98a50456d4bb015086c812250840642a9f9de2103b5509dfff9cf1f0a242211a010012ddbb2a40a3a541081db16a8a0625ddb058ac0062c44454d9714815b4244b5de3d3d34086229db2e1f62291245a062892a4251db52336d005290262c09b4d4f0f7bd252076abd701621b45bdf750c8fb7bbb095200154b1015f77aa85e5385830848447a015109d225a17949fb1e88ce020960095254b39dda1424026a5ba025adf79d7f0864723b7f1f2282482c5d4095f20db9ad289aef8958c2edeb3f3f3fbf77aaa24a2055111444546ddb961014292262892aaa2828a84811b5b7bda5804051104d009605967607c256d40e612b6a0f3d7f8a313fbf27198055955e52f269600da4800d686b20948abd813afb7c0a0096a8dd968068a15dc8052abd1ba26deddbddd2541444226249542c50a408b72c89aa9262da4bba145191024a112cdb16284550cbb65414455442b1a52960f90bb52d11146bd7b6d3341489289604b125285294d84b02c5420044f78d2d5ba8484598))) (B (B (B (W 0x8296844024ba2434929cbf971aef2922c05214a158a20898a5095820028e62b3f59a80adc52d45c96e9be04b52524429aa8cbbe454951086a87edf7ca85808284b05c40241a49c2882620116da630d4580224482a5dd4612c4b68a20b6151009a8d8d225e8eb921ab5999cde9d6c00086229ca4300658908c4126209a885a8125104b42d15c4166e6ddb13d50399820855240a8820b6a50816370dd1e4bb85804ad7a4c910891028214a1a00678948840201c95d884049880410117d76b62444a800913649402d4425a2a86d8a882dd52609a25a08882635f0497e7742548888b0365184f959aa02608144b4b4db9a6089d6dd9d9f8a2a0200a4280f908808140bc57a0f1031448858820052efd91204ce0225f06d820867ebee0491025200105b37125251404850b00b61fb7b49450189df25df13c41241b12528b604150bc456a428e896868aa5889628b629a2258a6d3e140108244422762ad9674911107f0bc42750f9691211edb3a460ed82243f88509aa8e63787bf59359320607d01122109d142a2daf31b4884a42750e5f74094fc24888568597e7efe3e446021a0234540f4965000281214db084440229a74099650ac03b1eb78c98cef34ca6907d848c11280282a05bffcad9260012004628920621b88259b024224409872ec3d9048008a38d5bda7fcf7218058ea3b0ec052c4a7fcde13004ec5020922b6446913) (W 0xdfcffff79b82a25b778a2082d816a0d896ca0b4540090560299a068844131141ac01d62601811069887c2702b6780309a2506dcb3e1022292282c2030510396bc89dd87e2f50f0a1e89bfd100b1120244202d5ee7b9301529190482821dc6ee7e7efe77b0aa058172014690f10220db1104df6be8742f4fef900d150050a4bd0d69b9cef868a0882685d7a77278a8010a9ecb604118a64bbf50ed012418408fb9e7fdf215201b14482620b05a2fbf72f298858201a890604890841dbd2ee04c28430d0a0bc93145115adb71495f6de5002001ad2ad534059805aa0022402510bd0b6fcde064a2844e44e03b1c40294855affaf4d0a0b2ca6f3fb03b1d49ab47cfffefe7ba2109b4900c452990a62a308882d014ba2886a0be926aa9471df5ba04a0a4a9000625b286943105b8aa8b5214275ef40c042a4811049c402c5421122b44d514b35292ab6f7042c4422aa2da1a5a6132d35bd13b190867c7edf0410ebfb50fedd29aa66e79b00b06d218804b13490a0b1746d8271aabdef3dc5df9b9f882288441180885d880021d2a513b040883490882441422444a24822b692447aa004aa25d01209406c5b80d8d62424a9fe3e60166aa813df8f14fffc815024015b20096281d813624f93025ca04191bc9d88bcde84080428b53bd08900aa4293dde7036ea11c27206c00f5d6a4dcf9fd387e68012296e8be3ffffbef13912012)) (W 0x960ada4dd552557787df43c44ee085cff76e77a809c8104b8805da02ad5df7f714450a0a082214dbd9d6d413044181da85508728d42e843a00844608effb4008052142521e1a1583630fb47cfe0f9080d0a1516aa23c9efff7ff7b02a20b4477533e3f3f9f541440b11f402c44201469db6db74454100b114bc4ed6d898008b55ba28828b7406cdd6e82d82880e8a64091a0a5f77d0b4072c716aa4000425340080412482788a58708046a499b0f90209a2641c5421411b5786f8922a216f79afadefd046ccd77cabb0311b010db6d815812b56f8288029a76eb541401b12528ed2e448aa2a822c0020916d66e09d6de10f14e00204544b435a5626c3e11b5a511d87c3eb450edfccfe77bf2a14a046c5b02816a636b02d09c6da980a082b200a637ffb6a4b297000b2c4445110228092a60090201f2ef775d42954b659b28fb0558a0edfc627b8005224104b1db52d42a0d1d08506d4b6d80c21d5b16201660a9a012b075ba4b79a9aaa6a0026ae9f10d2c042d5b228ad0da105b4135bf767b60dda102629b01ca662a885efa4e0111a96853046c5d2702006221f40484743d01b110582852d27c825822882d895860095a2836054053e550af3b50a932744df593c2757e3f144a202214b25faa031d204221bf540742843ae67b70812aa8adebee3db86472423d9efffd1f80b6400b7c4338c9f7fef9f929f0523651a7a2f2)) (B (W 0x50e01211e71b886e930022519526e934891a9ab8c993a4a858882812145817da0662aa67813a0988c86d5b3b5d0a82d42ec5db14782196aab721580aa205886d096221122c4db8547760403e03f2d9effc4ed109d643be27df139108912096a4888a2d142928817cda243d11152952106ee950112050d492a247692a20b65135a9a8081290aa34df9b540414db9aa0b4f3e90d00942245f7369c2688e449e5365184a0625b4b4145808848f576a8d61da2f70e1175e80d145bbb13092210098808ac4d881495742812902641a4e94d042c342844d98bed421e5b2818f71303154bd09aa21a20f9fdfcf33db9273ebecff744450aaa2d4901909e6d4b11002c5b6213406c5bbb4418bec92605b5856aa35b9370e33d01d8669a4aca5d3b7c0f048990900051b60024220a1a3d1161970a6a69ce0788800c04092228512428c14e8e87f80f446cfb71fef713f4255817881af25068be83f78ea77c096209628a1a3a507d03b562a7ca9fa225cffffd1315fdfd7e810a62830862cbef4b6acdfd7d2205116be787000c10791f0277e092fb00050a892acfdf3fffe7ff407082e02422122a44a4a24b201020024944822445918824109288ec03255820418992a09104b1248a24b0002cb02e45d192a42842c59a8862c93e1f0848b40309620962698804b18458088274d72e69a7a848452a828058b62dc44640406e63495169a211) (W 0xa959044b8446d70a99f6fa80d11584853ef21c9f7ee12558a54d110108aa5b66e02ea1289a2eb50ac6bef37002953f54d2a1241de055244a2411b4b24d496be864811b1141114c596250288944da0374b418408491dbe374445db7ae2db0e910042b1e4261047812d2130146681402c0544a02490502422a26d6920016d4ba8ec43402c41a82dd042115aa2de63df370b4428f69e14a02244778194a1f8fbe727a2b2379008625b8222551081705d96442d415b2836b943841a7bbf0f8420100b2e0dd4161308d102ddf644b19f0fb1408448105b9ae806700db1402e444dd03b4455b47c7e02c5dd3b148058a24d11456d4bf8f9f929801682854a07903214a221f36f80340110eb42910410db12680492402c05041468efa4689d08a24b100d60dc1bf0b81d80d640893bb0b6e9f9400811530938b9f331d9097cfafcf7bf270822125b55eed2f94020214224b07528b0ed276881044b2045d5ee4e69bc4f4501b1e0dba268d9fd5ffffb03016cc9100904522648b0504b410b85d2a1689adc7b071285880620b403816aa9dd03d4c43d40ddcf7f7f00209044c407826443c452514421bf5ba2164a4d1540604db98962a4f7f7f7bf7ffe1e0a8ab098f026e7df4fc152110158134448412cbd14114bda40b12428965041016c6cdb424560a3a26281005b2a209635892041506c4b90ae0db176c97597a2c26d21122d5403))))) (B (B (B (B (B (W 0x2c1085d9525415c8b721b668a262232a5205414bf96f4915411148d79208d896042c1022b581506a2875b70932e49e04ac93cedf9b281060490451049565db42515b031b159132df9440e9c2af078a1451c5d2858a54451555d1d26849406c4b209680b6187a77aa3a81582704dcf7f47c771b0a042c5b2896880da022441a229654410d4815953410754d414da70702b005604b43a48248d01222452258bb5315c0b65bbebd43548b0945728df50e2488582051b60d84d440b5a4f640d4ee25606b7eef8b968522506c32b9f3f9f93d016c09604b808548a421d25252a9a743d23d45d0253f419aef090558960044aa2a884440224ed12dd5a10762a3aa06a5125449d5844aaa864c4835189c1449f6f3bde77baa280a5880a0b2a5341d8058209686a8965084e819b60280d86bdbeefb268825882545e4b24feeee1440c5425b2a828d2508da12ac7d4b01dde2ee0d9564dfee444540918b6ba022416b133ddfe137114572370555815a725fbe6d02502cd900110a62630b50b72455d10116a8824051106edb12b065298274818890bf9b44e9864c8888687b6bdb12015d2c54aa6c02b6f54ec012111a215d7e09dade10096249500b104b88ada6c3dae477aa8222542042240242eda5ed6da06d40dbd64b50cbb7778850114402b640004b8844a6dd166ad32d406ad350441140b86cdbb66c294a0541556c4baa28285204) (W 0xa8da520ba54d2a8854f23bdf53f4102c0915a1052c448ae13a44f2b75471db291210b5cebe27089028962028b614519b2e45b038c5779ba0589688a0dad676026221e2b41bbb89282290808866436de82e4409006589a825c1964e14a196ee104450044bec4e11b2c3f740a6b80763fef94e10892ade0eb51ea04899dffb04b535510048344504160849c4dea1a2f70beefcfc1e08114b2aaab069008814b9774ba680822d094271f7a6a0402096cab6f39da8f7092ab6254fbe1f81102a80120a1081b48114015b4842242a89d67b6fb70480b22d106009a4a1a09682122ed54d15b5147fef0b40a40c114820162201dfa509daba7b6d2a28bf3d4024888085581b604b22d892db097a7aa24420a44dc4e20ebf0f116289d8e6f33d104bc446c4d62e60892c3f51046281100945604935dd4d0042da4efefd0044ca3541a0f1ff7d28a0224505e59604105b9604c0d6057749d452c5e94e888d8aa06ad78d032ddf8977efa9a255fb9e2aa040c51628c22551a4a0251586c8ee1e6a9d22022c7d87481162a4ca772232f54494a9fc7e1c88bc7fdf2102c51222dcda54f3894a2212290245a0adbd81b6f60e6dbdeff901a4cc9fdf03a1e86d0f45a004c4de0efb7d7e53144545151404111b4bdbb66c494104244ab7055858ea2f14599b8ada8662a9a80022514004514911d49a268844d4d214b5b61344254554d3104bb5de)) (W 0x14d548938214396902aa44011114cbb2255541a47c2705b150a0a8b676a2bae942b18d321b09882d6ea1d210d4964c9e882488b204b184482840c9263162eff3efe98188dab28d5c220803043a40c2b6ef2fc152be3b11494448a4e6eb7fbfef34441040c5b66d2c5b100415db166289a2805820006c4b41d5a6ed16886d4444a0588aa262b7b4a1888880b6b8db9600ea5b2a289a288248df42ecbbf7260a8a44406c4b1114e94284d894bbdd25a2be0688004508df026edd40e874215cd2a26da2c06ddffc3e05506c6ca162f77b770b458aa0588058dc042ab9db50ec3b09145b285254005b5dc017dba6c8f71d22e47c872205145b2836bf77775b88100b054451246a774b8492dd9b68a3b61350b67cdf962d54b42c51da365052104b5200c5b61444a8684c53e92d84ed2d49401094a576db09685b9b654994001420126d2840a9da345b8848248825882541b174221289a06c89203cb72551b8740722124d448a90de1d828d04b0b12d29002f75d7a4c82694a008d1a61ee7139ff8fc7d8022db414e19f3f704f9bd03240a22105c1ad8584944efddf9f7408aef0e45c5ca850860216ddc651345dc3b11958562a3940dd1d8d9f39da4f72508da96005896bf2541b114d19228e90924883040291245baa148d4962241810808b6fabfdd52b48902627d0914b20b244a55b17bbf4fd1ef4341140b40a35ba296ef3d11)) (B (B (W 0x1e7ecfe71314b005a82e215204c542dad977bb21a2777e08488ea5f2eb3f44aa20021444b7250191a834a9e06fd78158425580626b69422520b6eec4f94fe60780d842dfc703b0142402b0856081282025df9dd87adb210209448296508492549e2258324412900b151baa25c4460245912252ac86e27f7fa0d0f6f9e987df1f20014484d0014274d70b24773b89623ecd3fff10412896ea7b1620a4a096f0f9ce4f44a25a53d504a1d4e7eff37ffefc7ba04a0a825892281602209604b150ec7637d9b489222222bd8dedf9041165d97a3e1014818a2d518458dac2d2447ba24834122aa26501429a826278cc4f029610640aa508ea1a3c319f9f8a6afbfc3e446ebef7a534009405eafcdf4e8522512c51bda98bbb9f504010d042a97097d49d68279bbfcfeffb008b294200c800d14d059048d0b483e8f57980a0d89288aabecd2182c0eb36b61041c4ec86224554a54e7eb70d8a8882620b7429bc26a0628922b0505496541411b525a225306e1b88850815db44298a25df2102294a5379ef7c03a488ca5fdc109fd8ed1451b1006c9b5b8a0ad7e07edfd8bb098a2d11908075af2d816bdb1d8804199b5fa2084810e4ea008486b6e47cb7ab52b73d1f0884041045519f2a88880411c5b2ad210a5124345b8228b65000db92100ba42228a27d314d41040bc1dadd422cbf0315cbdfe71311a4819688bd3bd5fddedd0281) (W 0xed7adf530544a2b44940487bb253852f0efbf3091e8a88741b29124488100dd169b754eebf0f44802d9622768840880442917420449a8800a837b0442adff704b0443cdf4304600077a03d79eeeff3f31f3040406c81d8923b114414b5ba2688a8eabaf7bf3f3fdf8150502c910e508408145b2852740401b12d45d4e2ed16aa481501d8162ae2f67c778058a0a0de966809dc4375be87f86f600b842222da96a52a7d3fdf400028a2eadbb6040472c8f36b6f1335102142244adb402c01556db137018148f10d91f86e53540f447b289f4f0296002868dbb690c96d3eff0e351415de1391800542a44d100b24aa124a321d2a02d5502152d5db60f84e008d1a719cdffb0e5121e743e5ef4324a2aa4c8844c035d4fb21128986dedfcfff7da0a20ab705923dd08920a0ddf6f91e22542222a08d6d5b421162019604406edb1201ee25859da08d5ab0f3bd49001608a5764b82105b109d4425aadb490044d09625c2b65d0f04b56d24df4305058408d57cda2d11b0055a20b64d11b9d0dba62255fb04397ffe01489928a0f6c0be3b44dea6fce7a71b6289628148516c00c516a29676092c01b185a27d697b494482021602628b2a88a5222025d3dd968a8622810b6d7bdb160812144b40516c592820b6106c2ded128236c2e2c66e43b283addb3610a08a2a429bd4001ba128b65044116cdbb2264111221fe8f9dd1d8252b1)) (W 0x2b64e0a680209d8f2032d2dfff87fef8982886d49140be042dbda406b130aa25813519349054db713150922b6b8842812690a28b6044b0984c052a594048658024b49884a9008b1c53ba9012034412d85327c0fb4506d7a6fa2ce7f28283a2004b18540521482b690927c277f00028558031100a2b664a7ba43e402a2f1fffb1e22b0941e80658128f3eb09886dc16dfb7cfe7e431051b535df89a0a08042049220e84ba4bb50e47bb285c46f0251b185424469ca377f138850a4a9080000a26d6c89a22062174adc5ba2dabb5db66d091044d7b6252a97805ba2720908aad8d6a96c9cee740848916e813551a4a212515baad23d7ff70e457eefa140ad22a409110b41c5b610c416480141c542545baa22b70e812222bd85099454345467f6291fe73bed9b1410b12db04491820a4111a28d84e27697140115814b765b0a608150a5daae4a724fda449102882d542cadb64b14ef1262a128206adb52d1de6d371045644345006bb785086a5be8daa4bfef1215054450eb6deba584d67aba218a250195254036368105224115b51e68e4ed0d6e2f04500102d9e1fb442488ad098a6d3f1f08a162062ac3a93e3ff5f77beffc0ec016442cb4860808625b8a80a5dc4beeef44ae21d2dcf7bdcbd25445054544db125044cadbe77bed1da85045a2e8d84311280210ca5d1aa26e21221154d99688f2dbd803fbbdd311b1d50384))) (B (B (B (W 0x5494b725d3e4272aa8a5b2e4031b1089a088a05808620b9120961495eceedeb6a5828088744bf56d331189487e97341551b8b5a44d052d9536109a80480074b68e25a122dd40104baca122b02545d49198ee44144b2a0214159a05a2000d54d004c04210a8087447082290a2d26ec9db8075b1535a02a00281401aef6d810ad9fc1a22889090e46f8185f67682209668bd897a4f35442488b2404c1204d12d511272c976df10b50928942e144ca02c94c60ea5f3eff31335090258971f801220901495f442b0e4ff3d95fffdf30b94225405c01226e643fb5b8222106c13df9b022a44de35017481866ebee3f9fb0ed10d45eaf321be2729280040432307820091206a5b539521826083e8d7657db1535001894802964020a1922809b1929ea8f17e0189d211c4425562fb9a4c48022a02c4b6d59a120a00444848a7504af27d0bb5ee36412eee54f38916a0f601085124a2ada91a2241694b02aa94a6684addf99ef6e7df77a0588220ba8b7582120824412c412c49d4eee7f710b48458a0c552442d105bb7279608844888a4288800416b3b946f9708e26ec9cfcf6f136c04516cb4dd041254458222a8dab6ad8980429128c9770908911451515d12726b529efcf69a0268101d6df64dc10204d47c7e778120404582685b539521021ad46dac2f760a62892052402221dd132c51e3f92db0f912415d6fa74cc8fe1e82e802) (W 0x5e8fc9fcfd102ca9bc8752a496fffcd34d4050dbb63440241ad80800ba10e9108174082058dc1414840811229569439144d45239d9bd53c4427409882d5128d6a6f8deefc4c7fb042deebda14824fe1e5f6b2842cb0f5184084542049674220289042ab69d10219288d412c57420c5bb87a2859900a9ea4cd45243158935b477cfe70fb0442091900e1114dba28820b66a5b7beb522480a043755f4f2002502c8546e50e50558818f71e680da58088a6ef5391880888aea7a8a0458adbebfdf901ca0255add60029da6320244851d052afffe707f889d8fbf9affffc298a0404db16220045cc0fec6f3a909bee86484120659ff7f9f3a980141045bdd912a870890d44db361129a00093be24bba44b4044cbb6d4b84dc096a005882d95012052400fb004112294a6e8cedfa62a0c15bf01d87a524ee03edf3b0401b12c9f2d11ac5d2802d456896acf12018162c9360562f1be774903d5521bbe07168058b650402cd1591be73b4482009672eb424541d026d9141151b175bb5088402041654984f47dbe87120121d22d448a281254c512084987921aeff7fc7d880440c426221031114b10ddbb0728114477136131447dbe07128175ad2fcf0712815a43e27c48bcdfef03657ee5f7038928aa7a0924662240fedd4389e1134aa28a6d1f72bcf76fa8f7874804910845583b51412d37412cc027b6f7508422ed3db04e7c7e20)) (W 0x168ad0365459ef5d37149d828aa5d6ebbd105b540551910aaa8048006c6b770db42615e56d9b00a8d8b21400ac6b2090dfb7af5301b074694369f21d6f531141891401c462828202584345d554cf772cac4d505140a84813918a2a4d1421ed9dbfad878058b604418d2d0b105b162210415bb640a2f476088a850869775f80e5bb0dc0622ff6eeeddebb412158222116a2826283225190888d20284291140585df92ee7a179620480d75a71af726b436dd6c5b52104b42b11005412c0bbddb92028a6d898888028822c49a8a8aa0252c2555a57412041188ad5d8a80589a20428814f9d2db24086859ca24f8a5a1bd77818d88604b4541d19620ac6ddb4d50a48828e7d3ed0b11451101106b886eb7001b1b691304b14420459110a9229ce94e10586a7b1620168814d45e424dde3b859b28104b394043f30d41c466f93d050546f8be760a48ddfb430590cb0265236d2052bea74d105b885054efdefcf94051503540a4085c7add75dff78bddb640a05c8a8858d66d13400200a80891a620557c082ab6a5222828a01120d97c2052149d40b1044b2a21cde7bb5952441150808ad02e518810802211c17a21db36154535730262c7d4f79ea6e87bdb02b191822836520505bda5340102d8dcb6682e0dd5da34416ca40220fa7aa18ac0b5437513a0a5749b0a6cee7cb79b729bfc0e4541a4088a65e942248a104b14c1b6a509)) (B (W 0x96322192dda3e4f30314e496e8fbf94401219ecff7fc7a9b6e0aa0b62d016d49c01234014412c496a09614954cf7ee10047a5310109182f5d6bbf3dd2528504453001bc0028180d06ea6364048b04459272ad97c3e69a87b7eb73494a208ca859adf22c452442354aa7782160aac6d8aaaf5c0f7de4044000c314feedfd7495424880502978676a04080a2d9f2fb7d1f22046c0102e9fbbecf278ae2a7a8be9322a80815b7a194db002d516e6307f39d4f04c4962202826d635b1a8a10c496a0082c51b42d354da2a82d51f0bae9a68880da168804e4926831a192c9ddf32b42d5b60b110a54106da10d449588442458686d88256a5001204e02ca267f3111a9124854ecc9fcf9767a02279c3edfa60e04886dac21520427a2b615d0b68a7b8ffb448c7cef4091406826425052bd4f8a537fdff30da4f47402206289a204f5b51d88bfcc4d406826fa92222012c4d61009166cda29c895053041f266dd347e07a2685bda46a008a26d4d1539fb5084ccbea73a9f82a8da5205150d41942d14aa1cea770f2c1072f74e11e1b67b7e3f45505c42d408d8e885ea69a2013401559d1d2242ac292242153bbd0f00b12cd44e13914c7dfe21fe7b82eabe9f9fa222806d090864aac9bd2c412c50b24b20620b0181a527080125146cbaf389885c4a7eef860222b62d119100624d4b55430462019a1ea27b2722011d1b08c042545bd6) (W 0x88a85e825837152528da098af6ce2f01cbe7f301084d116d298000255d1b2e4b95e0fa5241340962dfa1082db5dd7d3fe006f2fbfba4a8e5076221588854a50d145b20704b504505f41254e524d7fc7629004b3554e77780b24404706c4ba81245eb1085bbdf7f64db134540510314db2a020591a25228844819dc80f9fc7bbbd8fd5b2011015b0a68e07a21aab577bf77a10da2a7a10012d0814404624b908a9688d8126b1a31f97dbe0bc516600962090cd0840814290296c2deb6505da7707a227b37107d2c44449d6f824806dae47fa728bea10891fc9e201135350ef501600ba46b02d812c096442c4402455b285a2a8804753e3db94b375429b3becf9fbf0f012d5bc225824a37442c000b24d2a67def00100891046d2cd4a4a6e9bdc6f33d41b1c002507449ee2d05148a967617a23b10b0d435c4120545db020b76a922adbddd21024b50944dd1a148e5fbeef71d2265887600f8f901964af1e7efdf2722118122b874a16201b6a5029fef12822db8500044eac09280addd0b1574ebe9bb53d0022dde06f6dd138428db5214f12e0916686b4345119ba8f37b8702c446a88025c41241b110810815eb12e042dd2ded92222244201622b6095c6aa69b0e3d45292041d000489444a57bafd99a0a22c09220a27ab15b6812f174a26287ba7712151500b1650db04414b5c453ee761b80d896de2501b12d012c0b506c29)))) (B (B (B (B (W 0x452810b5951800629b5d3704deb50d1140b165a12562cbcf9628428e50a448117a2a5a12112dd1a3a836a85f7ea06c6b7ef9502c1404c4b6054ad45d03a67c17f8de3b148902f33b44ecd8f74f9508aa9682082d363d1b408c8608140bb0ae2189685b881d3b81b716ba0e44b408b06453edd8dd428c3640b1753dbf1fa037c2ade37c7720722252a4e8a408505862a1f542b1109b4b68090444d0029b9b20b6321ac8dbda098a8512f8fcf929311f4ae743c412c4129b82d8ce0f600a220a22795d9b88ca4b442d514a98ef793bc0d6f7a1002100944e540344250949f5e1f363be2f10c442214502022681f29dda8bdc7db277201148241122145e13509128ed09600b244a2f15b99d80886d0962be9b4f905d2208b726542252da4938a128ee00557288e8fface73ffffedf27f2893a50483410006089a6225cef89855afdcfffdf9f009a90488aaa01a209361208ea66f73dd6ff3e3f90021c54a44d1105b92640089d5022243aa902970000c4426b224110092216aad6de424941886221d726500402aa5b2ae6bb07d67c8a002065b75350b4138197bff703b45f4a31bf4f1521021135b625482c7c6fa042c04a6f0962cb7e27b34f1411eb4da6cf3f0144200680a6f0240238a90897f4108944d289220004502c0584404ffc04012c25ca16a101b1948758004291deba49278062d99a504a3dc5f6095454006ab39726) (W 0x20d10b6c192a811020412c09624b105b22221f8090d009112090502509e99d8005421a5808bfe74fa000b06413b04088344482a581409a30363f3f448688ea0ec66d4f5084351461017787a4bbefbfe707c004c546202a96a808d096829a361544b925486437d95440206de3dd1d97f2dd14414545aa325510c5124588252268dbd2a62880d8b614406c4b4450b605620916d8800e45a2e4dbb62196082a42b55b8804b02c51606d130d48fc5e22680d4486086aef80c377bed3a9087009e2bb29a020a4db4e402d41cbbea150e0cef7ee6e2a8a88a0d8b625a208d8b625a2851862898e78bf9b00425e58dcb721aa445154e9262a55d31da2022dfbee76205444240262db1a2aa2485011bba643144b44205211adde6902feb4295852100112b0247a9f825ca83781b6bf6f82081f2a2d6ef2dd21826e817e423d7cbe8720b62c51e30e40d32c4480253205d1e91444772f10104558b73420b14f1421d61345a8c6f6f3bf0f412cb0f5030620b0a10122c44207da0e052513259750747c0f4bb5442e1f88e04a156b72f8a58202105b6d3de47dfd879cfff9e7038902625b8208841041b1d0d68158aaa0d498fc08d2ffe2f9ef5daad68920f87dd79e0f15451589a8b626826221600bdf4020f17c17608166019620ea85dc364d504dbeeff7f7400860491401c4b2b1051255b2bb2541406c098a7067e9250541a42076df)) (W 0x2d4d28547a03910822442a5a773b44ef13f6fdfd90243f55b4f7fb81224595032c11042a53e75032f97c886afef3bfcf0758583e7c7c7f3ebfa4a04211110b552cd046a88a14a18a14012ddb12145b005a97a0a6dcb60d11d20e91289dfd26db0d14502c44b114c492a0150b14f92e09a0a2a0db16608175dda5ea69db402212298a84068d04d5261485aa37353d144a2254c5924902454123e81662211aa2ec760920116c4dba6e7e0fb1541128d442affb361191f37b7e20520e54a4020a9a22201622bf85d6a94a00d82051e804141b84a28c402c854b80a8fdf914706c7fbe5341785b447576298258827af12e012d5e9708dceef740052deb04001050221271a7a871beb35012454bb598f8e5b729b6db162a8058d63504cd62feda542db45f03404b055dddef440416a212bc74fb7bd9bfcf0728b5d400158908482f4b13448834a928225858774900996ea9e2e474aa88b6de0e91c6e39e22681badf33b505175270a9f80080850d1d60558dcb60b45285aa8a5ec4e44656d27a8b60d38c4df4bfde79f6f88620182680bd14275bb7409111b110b91225132995e88aaa6f30b10db709db817221525c452cde7031112453a100962a1628932d2ee442c50b110c5b6858a20886ddb122a88d8962d15152d29caa5b65d020d081da15454d2149450802a52512551e986da48154d005040b70440bb2d4b15a8d8a9d8bbde)) (B (B (W 0x100181405210d4efa1e703b1a7a2f47c7e20bf7ffe8102419a88580a025882a05d02487521604d7db71bca44246fa0a82a9d04b04e8848916efbde13d531fffc8988100988b2254402b6a41baa08b1001151de1291bf49012452a47a932210b936e2deefbfdf0fc44259421508100b10b437b640882520d6ae1d581a1251445010115e6388cd7ddf02f425b8789f408810092444b1141441b1d56d53132a6803a86da9b0df29ef1dd888d88448005d2810448a2a4d65d72603b1044b483a1513eaa1ef7fbf0f1110d4dbb6ce0722841411144b543bc4dae4cdf750144b1540aa0cb13450a93504c57aefef13c496324124dbfd4e10c5ba0014db426c1101b1042205340d11045bdbdb05e84b0254b6e096aa282a5adc4d232060d9b6f86b0a1250dad2dc37f5340980dab60410db1200288bdd10b050ba374448502cc41222b5b60988da852afafc262a3f219f4f55dddf291391f8ec4f010d0850a6064835946f08a2a1d5bd37140024604bc4f6440452a41d2245114a9bf8f91e088044032d5275933d11415b6a3d1f0a01684842353a14f24440020897a54a2809d3a46ad4244c629f7ffeef096a1d2012c86d2c3b3f7f3eb01e284213144b04946d89808832b56ea140082401406a6987c0b421a8e8d63d11096221164891864840bfac8a938a2ad4c9773e95bf1b08b60021429b218258c8b52197ea3d11291211b525c2) (W 0xc4126c0d91a025456c28a6bef7ee7d7b02a217effcf303118948844844116d4b209674a72282b62d05900ca4882a647a3711211022008420d644f440015114d00820169a08b644488f7b77038912c76fbe7b022a035518884417422c412c44829604adb3dd254890104b10209aca042992225425944b7a0f9485b43d10511a224a62211aeae9c006b58588aacd9a1021be2ffd244f3ec4742222c8b466ff3ec19aa0050cdd50513b9fbf7fdf941e28c5420b240210018a0516a06d327c07b70716a0cdf7c0ef7c0f79dfa11401a20281a2a0c84405406c89108185d836c096de051225add689e37ee33e4001a03905c4420a12855820421b484482626b22008188268825a225c1da0ec4920f2422b526124a1066130911882d44a284768894046b92cfdf070209112121422444225a1a22b424623b105a13c412334d547153cb3ed0d2a8356c51caefef431481adc379bef9fb3e41e42612440111b17429f7fda7bf0f00a10d4020000dd164cca73c1fc090dbfe3e104ad5e403501680c002456812c44222882dd11081d8122cc426c196a035c9f7ded713b4eefbf34f04c5160a84408a2209b644454bef1445c42e1075d66e03b005964484545344034188a43c944824822d44126581d8a15350fd9a442993ef10646844784fc47728d821b2e0fccfdfef710f518e88dc6dee13448296a6f9fd3e4044075244208858a808b5)) (W 0x88a402c01b18522deb70d10dbba40e06d0b0584c4ce270542d1a1d8fbfd9ba2a835f1fbee004408c0161240445b88ed10d1d6bde54304208804b0a50bb100b105621d4827e0fdf97c7702d842246869802d45518300672102379efff72fc41a2a8222eefcfdbe018848950ec4d62682a0675ba296b2f9040144209000e42e05a08442a11045a2e80622122482961a5a6a42c5fc3e1f8a142962ecde9ba8f65091a2a20012a55b52510089d22da92800b7b125a20db44944adfeef7fdf8948b0f47e1388ca7cfe0e11a8a804c512016c0bc412c442896d13c44211622142eeb68125806d45e94225709f770aa05b6da9de2992c97bef10011648d0d2a608b640e26ea788680b24ee7c0f11c412548bed42b136df49c0da7d02289625aac4e7db00b104257f62be2f44d4d609421405c5b6f6fc8e42258825932005095a680dc9762812907dbbc37aff3e04556c4dd9fc042c2952244051b744215802c8bb2d05501448045a62f3bddf5314753bb80e11209608d5a6207a6d687b3e448802686c43b48100c516eb50225adcceeff97c3e4010314b015b5b42f13a108840f4144008504dd012d5ad3bf9364074ce2f02147a52932016a09200224409781a62e37e534480a56c286cf8fc019648b144446dc9a6eabf0f412c01952d34426d4380483534de7bfefe7ca0b10041ac4b8258480fbdd329be2780d2f91d22049508694f))) (B (B (B (W 0x35dba82020b6a5a0b725a23544ec9ea6c2bb85b211d1baed869a2016eca92288502275258190844894a4a24a66bf8900581ada3d00edbf09ed5ffacd7e9fa8f79da80610a15843511240552c365551456d04b1d474bd6da1806297652baa0aaa8228b164f2f8be1bdb520bda5f00620bac2f81e876a9ee52b0511bb721a242b475d94605b144b9252d0d416c6df234157cb7559b285bbe2928dd9d4e5487a8584a02a0a2b654e43436041408b0446cedba2c1111bddedb20a06f5b081355be4b01df6b62eba4a28aa82820e297000889446f7789b06d531110d297dc434440cbf7fd3e5545b5d3bf0f458002d9ad4bb5a40a20840242dd96f64d799fbc9f6f8805aaaaa02aa0d8465105d444bdb76d5b8a0296222876dd6d14cc21f6bb0eb4e5bba1aa08917bef1da04a65a2b26c40222235d5811a414461e213d93bd1435011addd122551f92450e2e72788a26c648a08cd9f1f9c3f7d7e208a2202b62dee02156b6f315b70713e34a258a242a48a26414428c092eaadb41b6920212a0b49542c51106c2b2adb4210899a9eef422d4ea8082d016b3b44447efebef40425902269e9d420ba435ba4fff5fffb278a0011d12148240201885aef64fa122d950480d0a62aa02c89cd175e80889f54445b0905b525ee14b005dc1aea7c3c018a8a8a44442c894a14808ae8d48592afefdb54048448f76f424045906e414d6f026083) (W 0x7a028124224224d210497e77c1cd779ba2228880b26d098a80a82ddb02d40251d09a822062674b40131b804400166a43b5c4f4dec9dd21aa924888044b43343d44105b22dadaa6a83551dfe77707282222608150d206522424d3db2550055820449a20162241b13429aaf15ed9e7bb07a06c2196805812b8ee25022c21dae2f610015474895fa2f0ee3b09620bfbde8728fb04b11026e27b8844c4d4f1103fc4cf4f10296a49417e3e00248a24273afff79fef6ea212408a8854ade94224680120b6354428e4da365554b834ca44c4bbdbdddb04b12d025842d0962a2a5cdb4b4183021020d72d895c37111515406c216a2120b6846d43245abadb85588288ed0ed4f29d806dbdbb0050d14b05046cadc90962f9f44010154b1009408a22818450eaf4f7bb90f3a98858a288e8b7ad6d4b052589881b68a907220060ebb204012c8908c402b13444429116ba7b6f0db9108185005b13224208ca4250969443244402b1402c2102b0a568b321e95451bff50424d204a0016852402244a5b81ea2533e54b740acc7fcfdd07e0742084488a49c08851242a06aea4820084424211260086c53022d95a04825441a62f3f9ee8120900d98e87b4fc426a810df4bf13bfffdf32112c49200b6041295b051263d44224472a427a8bdefbf4f00b004c512d5b6b7448560eda6fcfcbd0922886d5b22a22802b18408aa5b00bad86d4311a8)) (W 0xf00900424aa24b15484402096c402b097a552045bd2be87ba4fc4426ca2a5160262038d4cad130a89606bbef3a700229aff5010fbf7e70f100d89285254e0efd413b050b154a00480252ae93d9fa8717f7d8acfff7c2061c7f35f0a0a16088158882458a2d88674efe6df07b22f49ee07ea4b62fe7d8044a93a407cf7f78ff9fdfb50fefbcfbf7f9fef290808508902d216dd2602b64048036dd596d4597cef6d1344005b20a4ed7a17086281400221e940a2a47bd99a2641b16c1444542802918096ad1b01c516ba40b12d21dc12c59e28f694ef8170599acfcf774b4100418005522d8ddd4020214994f0d977dd96a0058a2d948280dad6044445d4857cb7d47cdf7793f136a92802624bd1b3505414f91628b6019f4404c402b00558825066db0602992016d8121593a0c54ebe4f100b6c898a49b0d8c9f7fbbd40647a4727a074291962bd3b3f01412c4b412c41baa54ba4828a540494d33540106b2015f710dd6f1b5a120a226adb1662a3084a760b4bd44a40c4db757703c5b6d8a4c80eb141b47752052d528248b426bd540490824aba94b7f7de8d4902a2dcb22c112c74772900371688ad1bf2bd857277c781bcf5a4a2008a25a8a0d8022112028104429104d2432cffb60b458216aab75490e577e36e8885a282c64a972a10d1b68488b6c5c9b7a70d1445c09237dbf20d452c4b40f9929b22168222051122c1d2)) (B (W 0x2a124504458aa88265e9ba8458882891824880f6cff7dec51d62094488042d6da26d7d0a22454d53eb132d3f7fa12a02d4b651b74b3eed124453406c49c00204b1249a1414014b5150da97687add361394b20301009b2d10379028ddf7bd4311225483d82842a608886d81588880b7b43ddfa6dd09524545000b11202836b625454189ee1204b1054249a2f2dd6ebaa9a8ee1205515b52d4165853df6d03005b082a9602087dc13684db7ab227825a7e81e6434145502c4514f1edb6e0f92e01b11405550542a020a8db960e0582449b08c44224680955e2dd4d413b215241b425446589129b2211358fbb03c4b6a5121110db12148bdb448520126d2084909c7c43d0d8523b1faa2c542091a297eff17d3ec062b7a722721d224554a5cae23f3f10bd0d101bb8357c5b93f73e7d3e01c8950088104914e910c4927513c50254b121c452444088a6ee17dce3bd6f533645402a222842ed2d10bd406b1a227403f90edf43002594100900098908098ade9424a213588aa6ccfdfcfdfe0e1121529b22978858c0402882adf79eea7d3cd453e47dff7e0f44512c1fa882aa082e31de4d05d0faba4b105b88509b05802d5503b1b9cfdde71ba00a01362780652182202a160a2896a50844b07651ab5b2896fdb6655ba808b1140109aad235016c296081625b2042a40960092c854935e952502c51a4a0080821759ce2f7dd922042) (W 0xb7a1a26a1b22352e51e73b4554b144545100b184a897fd020908a95d6a6f430aa2a0422de92168f9bdb58922881004b16d5988c04688102abf873e7fbeaf814410992d4150758114819020e6fe06f3e7431000eb5203ebc99e803ace072a94cfdf0f2ce5bfcf779f22a816626b29d4cfdf1d2ab4604300b5086b1722c29280c5b74e51241202b604b175932002a148fb7a0f14a9a89c88b024f26ddf1345220196a2360988f5f2f9f94ed11640e49bc81029db77f309484048ed523b3fff2651053e28f23d298a442c112900a86dd996028ae097b2bd250dc502b525978680258140b1108136da508be9d002c4f7e17b77df405091a208685b962e0b44220215ea1a22416ca12600423acb52412c898025a25b226fdb537d77a01281a0b62d6b0a227eed00c44059626edcef9f6f202a5a6821b64a44feda3fdf29e804b104843b96882a88b6b42ed0c4b74dfc89effbf74011f6b12480b6b5edb2de1d088a20960228a2c571bedbda4040f4a643eedd52158a401435d5f99fef4ea7a88262a9202036b6406c24082ab644a60905054504cb966c2928026a5bb24414cb12b000b144e0b27581484540ad0bf97e690062a359c275dbc0421105bf6d81100b542820df050ad9d053f1ef7589c82788c04298f2bd3b204410684d13e9eebdfb7ca0855c3ec5e7db446c1411b8d82dc002144025882dc4422452c452b404aab09490)))))) (B (B (B (B (B (B (W 0x288a85ec25b65b8a52e574491504848ab6449358beb3444b44f2e9d20af8bda4022a8ba34b8014142192a202ad4e873a5050524e55e4dfbf270822a658960800d62d14a8a58ac4baa78ac43adf3b9f8042ac81422c542c448ac0ad03a4482210b9997fbe0301726d80d6ee10318ef7104b8c3bb0d44486fa103ff1f9157bfe9fdf13908246d750039894fbbba96c8848ef4d0a22c496cadd5032f1fb94eff7f97703054850acb7250804488084c024a0244488a427225100b6b144b3ec13844012450a8a74a248d1960404b1c012b4a5a8f8404544006ea1c2a522a8b6b601968808b6d44049512812c092a212226a4b446bf33b29200062db968802dd261088a50ca44a99100bd124efdd09882582d812c412c5761b8850524c9b6f208009a4815454698090131208502096ea123f112d812de3df27eceef91e08812505c49608625b88400bb54da810369ecfdf032ca49ba085267bdfcf078a255832a920526dc0752941ad9d887e3fbf3751a28900624de4ae27c196b8cf075a0222026b221225245484e814ad27f3f9de4dc31290ec2d408408817cf35b962d02b63807b1dba73cffbe074a204448a2840844522410728008811a4b88f48610a109b1e046124a046089dd8448440184082c41b174872200c5da116ab314d53644289404c0b6a50108628ba8ea81820a8a4444b5a5815a6ca05ae73b444411f56d21c2779d) (W 0x209600a820edd9d254044420cc161c85ef6da2fc16286f23881414853de36d8085a826459cdccbef349422a2d2868a4420814bf36d8a0882d81608d2798a088a855024a4006808b6344408b684220d8a926868f1ee9d4828a934b57c08b69444b434813dfcfcfcf90404bdaef7444169088a855024e4779a2142412a0a08144b9708c0962591d0f3df43952242415b02c5424b6869a0f7d47c53000b4488344d10b46da1086c8348d0d2000b2d15770742aba18ec7ef7bbf9f8208105b9a20dab6fc9e8a22124528d610b42522d426444aaa84ca627ba8e753ecfd52042c0bb0144522d640844813844894d06e3a5124684b2e0d11d846046d49c0964ca23621420bb143b1f7448d3bfd3e7cfe7ef253144410b5a5128262f78658efb625b9bf9f00886d5b2adafc808940c221aa203a4345aa22cabfd4535140584a533eb0ce7780080d51b104025044b15e209a2682ad5b3a51042adc599ba01ab485205245d1b5018268b6f55642b56201162228bd6d814899a0c67b13c4422410aaf1be0f912852d034040bb42de4523754849fb8efa196ca9dcf7ffe4003404395088aee10c1248a77dcdfff7d80a5025226a2203a534454cd120d2541105b2812dda53445b09512d1e2eede5eab294a4fd1fd44b40682a59282e687cf9fc40940841c624b014b238163523191f913981f7e7cff076aa9b97ffe5400512c55102192a094)) (W 0x9226a296250181ef660988908612b70944e21de26ea2f44ec17a0758d6d26468df89929fef9e885041546ba0224815292a1d20a0b16c0954417a2520a44d93db101b50b638408cde7780d8124836a14420840018e9361692aad6216221a196fade43f9fc3b7f1f2896201b224068028982ea7743e27e13d14e32797ebe032111a90062db9254c41680b6a5d29edf77df37940810444314114040df162065976c9b1444a8b64d41916cd32d945b02ca162a5fd703eed7298a2211453681fcb489f85d1448e100785241298a04801c081ed0010296080842104d9028d64401c5961089ee0780101042831265292241b14412095812459a0042b304b12ca92880d896657f3f40883554042ca1222116a2925dba0d2488a61c28442245825802888522900b65db2e4b4f40b14023411044b56d5b920058884048db2dcb9204451302625b5395f4ee54140b04301541a02c1409b150a2920a8a74a0a4802242045b201555ba47001696bf25dd9049efd27d2052512442010326d1844822168800b1b114d9a59256b597408e9492005ba058a0ccb6ee9200a8655b168a2211d5f625fb10542c412ca1a86a4b93bf7f2202412c54aca90808a2bfdb12a8b694a6930a2812055401dbb66c2c5daa20080a04154bb4db96852240118d2e14a01495400c848a285224a848115e28ba4daddb0e15510b75b7349b14f9ba13145151d4b62d4b)) (B (B (W 0x80a0d6057a971441a4a5a96e533745b8500405d7f5de1d8a20ba934436d8431400edb6bcdff3211c1012b024434422d12180122209624928d23b51104b52154009912608642016b42f45d210ebc43e00600225819210e981440805704aa222211688e0c574494141754bd25340590880adc996289605420122e324624902e4142122d408452ea907882854f27b82f24f50f9d74940c52de9a980121c8a984491a24951c51280024068074c395002100815a98a848a4482b645006ae6d73d095a424b8a628185c06da14625016c0bb12dc416626bb27b978492df03412d65884051446dd9121189aa20dc8986d8be7782b2edbb13205251259582d89c0ec548de1d08d80a0248a4eb408874dfd244800d224aa27a2fbdc90fd088448a40145b2070168a406ba0f5bedb12a2704ba7c807880a62692012c4928025502c14a1f8e4bd4d95787760f9f3df16a82dbe00b5d4c67b9a04b82d44844843844820249d9f04e90605b6df10eb6ea8d8a8a8aac80dd45645dcbb001495012820369620a0a25351042a019a521128a5268a02588025442c11a1db44c1b6146c8d77379028c1b87753110f9f9f6f884aa008c54eb4405588a220fefb03c0dfdfdff75021224244ad6b5354da0920b6de4075e7f7f90465ad9bc83700b6cdf92196a84023104b1172436c279177a210edde43445009c542d1844ab61345d51860eb0004d06c6d) (W 0xd016a8b4640365c944f13d42fd7dbef381a0620b042250b18469885a1ada93a010dd10b01089d244b1bb8780258a6defb4090a402c442096201622c4426c69d34444b42d89886a0b3114292a8962f23b54a4a2c825949374ef00b12cb9f30d4420412c21029504853d4d930222457aa102c542112822df7c0311b184a825aaf13e1fe213882582d8022192222094b0fc623a44484842d4023b13d17a1f2a640c45e7f77c27a0d85251251401a208b02d016cddfbfb0044fcfcbe4fb43f3f005b0242a4a1481101b46e4b02b6400bb5e9108912927c2780d8962aaaec13942dff7e021608459a7f3f44a012b0106b5394c9ef4d01b1c4be89c02508620962811469fb96145444426c51441211042d51a56cb32d1144ca096289802d2102b124df359f0208ad20583209049088840e242289402021122c09911e083442145596860811b465a9a0a56d694224225a96889640f8b66d82a5d526214265a9a44da004aa255120a02d6513c430a95395ba43a4a6a8f1ee404b245c88ce9e402d5413e0f26b4f423afb7dbe17aa7f2112c01622412c0d041248144988044b828534e909164a43d2e1c3cff7dea927a06c44112200d0a5814491a4a05882d81250b4695204c5b604b18558e83694543209d44285bca1767702a195041397a4e47b922480720bd442c56d4892a00424bb004443098420d5ebfc6e2810081d08b42de17b80)) (W 0x6b8a28d99d6f03c4b604c442bea122b4782700962d09621b500b04d2761cdf9f0f1422b69049bd3788e47c3edf7cdb2588221545055a1620a4be9e0aedfbf766099450b229288a0445209625c40215ebf6ba00b184a2200241db12db354bb0a66b288a2012c4926e4b11450a222a9706021b44d0b6858064b70055b791d34e45459459a840222211b4a5a8b86d606ba2a74c45450555a09e6fd309886ddd3b052c85a026ffa19a7fbe37104b502c412c211680da7a694305456e4b45c542506c4ba100c4ba0d146c2ce693a077bcf73b5096129bdfa40a4a086aeb2601b02591694f10b02d297069ef547af740a04ab089983beea122a172cb772896276a8b1efee73f1d8a815474500411b944406dd97ab7ad13b1506ca48a8a5400b0354504118a5091b65b82882d4191228a65899252da6e6988888814506c6917882622a0d83a016209aa5860a14811c4120ab43d4baa8ab44820968da4bb1341912a8aa5a9a2a09685a8d85244b25b4c534024600964c889201269baf70ec1b6ef25385b9a0a972d4979efe969a78a8a5400b03545041122b0a4ed9682882d41a4a2688bed968688882205c4967681688a888036b64e805802626381858a440944e5166a0dd1bb3b1144a8da304d551414d0be2d451451ab6d291029f34d4498298234145b7d43241204559a9a8258f77ca0122afff910894a3e94a8a8a05828c46e6ba2))) (B (B (B (W 0x1958a8261f80055214b0841dcf5f92f716a9682ae93b1095a213b5789f7f7e87b214a56e4300d05014c452c40b10a109620d890a154540b5b1403a2aee3b391d829654849268bfef2142f89e20962011c0569363271c01024544406cdb12020209118aa4038184084592028a2d104b14d14b03552c5491a2d8a69a4e88045525a19a693a51912a5b62ef15e48428af937c28524914c8c57cdf7f9fef9243d1a34082d8f6f940c096da9f1f4a45a02c2d8ee71708241048022192408824412c44c23401a50bd1a643244488da444b275ffff94484d8d83e05544255a2c24d9352ee0f0104022c4482d892584907da0d245a8ae94d41c67d3d101555baa508a0155af96529ba3755602188252aeb042c014b0296502c144b104b80a8fb6ae7bf9a0ff5fb89a0d60e45117fa08446522451f6cfff004075d742b71af77cc79ffffb89088893228a28df01c8777e88ec13542c345051020106e8de17729b72f7a628880ad6760bb08e1e683d9f3f65280401c4960815eb7820b6445822a02d4457db14d4b250e1329bbda7088cb2bfef0e5084448825caf02142c50284db5a9c04eee4fc4e1044eff9fb2928d21411214284e43b6512647eef7efe4011620d4502284b55eca44a250d05b0042544a1820628dad22ab6ed960282a4a04440f452f6165a2a02a0d8b62d008140da2588f51a4ad104c5122c098a5cb2ef0112a55bd4ba) (W 0x945014744b8028b17bbb0b957f9f0f84005b5c87288268db3a1f20169b9fcf3e0121d206020921015b026a42a9e90116287ae303d8a5e6f3df872002b144b0a5011622e4b6fbfef913846243a408da92806497021290beb41de7e70f959f40105b825405796b8a2082d81620b6a5f242114482581a8a04b504600d450702d47c96209a4ff3216a71df3b05b5c03ab038dff3810ab938df0db084fbf98648051162fb4b0a221608620bd4b258f78612d15a2702ba78fe3d51aa4c221214cb127f806036772014c9fbfef9f9a78888fff9f7a9a800a8625b932022ea65d996146c09a84015e1426d134c131501aad1a677890020b62c054528116ec011f2de4e134e832764ef1450740b6e6d2aaa64539b15e04ae44bdca981812528b6367fa768a27e0f248a04555b4cda504159121444808522b64d41bceb14959b8a36401113794b843c3d40246269f3f9a622f216a0c07d6b374f2000b42e01d8022cc112c5b6215214b7f9a110d0eb12e79f3f012d44a292aac9df0fbf1f280a0a04506ca184da6e222a82582802b15024db36792788044b7b37559926288822d2f54210ddaa66a328820c9fff5b57ba932842114468cd5200c47a278010b595405ddcdb4b042e444082856c7bc7fc4289d42495f93ffffbf781205210e92508c442a4099c2dfb5ef7dfe777885095a02e442200c5120d14aa0b0445956e3399eff2092074)) (W 0x9640b184224184221504b1244550e46d491414102c24bddeb65450a096a8aebb5028286ae94040825896ee7a1b7229824403b11491a6e67bdd44e63bb00df74e647e77da040b4595858280255b0a02962c544151c5b654101b411114dbb64450a4a24a97588225376daa088844a55ba2588262a108b124684b53455521f2dae92660c33411d0854024e866377937150e85259f0addef6e52101b098a2511458aa0b63441b160b661864db701cf965c22aa5e3c79a713980dd3e4b01ff27b773bc402412c4bc1524b1321625ba772370055b1a5a8206f1a77efb6098a2541b12500aa556aaab75414552c147b49545b9330447bdf7753505411c1b6b5fb52d65d125481d9962d4144b5a40d412c49853109b1d416a088441b88a8deb650b10b2869fb7c886281622f1522504b43f7f9bde7bb50248720a86ee9bad3a988926bdf9f825882481019db14ffd22d05111429283ae936882215950cf5de4d50214211486f5320452988a0b6644391224db99b883b44515ba22096f67dfe7c07421110db96282270db9282dad6298a05002400dadab5e902edf17da0a5cef77d170aa82d656bc39fe4de1d62a3888058162036126d006c89201722c1d2ed5201c116485469ed4494d69e041d77fafb49f17cb734a1e293a528a076a9a4dfa596760b11548832bf6c4b116c89a096cf12b1892242246049415b922825dd256a096209a5)) (B (W 0xf5044b7cbfff7d02892022e2bda50b50d4c27e9f2d0922c1d2258a40147d9785129bee404900e9923ded4e9efc00c40254ca1f4b601d22112d51bc6d2011c604d40b0517cf6fcaef4e0445639b04b54410a1d45144d0b6ad03116ca1c25e4977868010e97d888875e8e4fcfb094560db44ec032116dafac3efef13b1447b27400b1d4ddf218a0410c983bb03f11d80dce2de1350351491e39b4a9313c44222828d0d8920da537ee31e22a2ada9503490c8e707da873e5ffffbef4f548422902804116c0b5594f52551282280b835f5a58800db8aea4b250189a009b1b1044224e022f1fefce7d381d8081b005bef13825896206d5a7e770722b644d484882096b6137980620b11013210b9bb74f9bd1311b1e19b28225541f9a5927cbf0f402c044b601d2241c4b658608b1001b4655da8b66d200141880011c0b62528db4c9454ad1befdc0180620b2d714e448a28a8d29680d8b60db40791882842048a12dc3690a84aa852f9947b13b4de63321f204593b74054cbef0158a808a46e32e6874254a1b52f4088906b3be50f18c8844a846a5902107b5b229a277efe44c5e79fff7b872a52012514950460b14ba29204b5e40355a5c9de505484aab73bdf892028912096224141adb79bbc0d41b16d76b74031ba5104856a6bd3545110b0b500db7e21604ba06c543199a0927f3edf24028a3544452c9102885410bb97756d20) (W 0xd6f3818d040148432c9408bbb8efcf0f416cc9f7109408483454a80bca77db532804e1b60588ed9f0f5ffff9533d902282204043f50424482081402411eb019604a4131196fc04c196201241b46c6988044b12259f0060093ac0122448104b8af21e5822a208c59a2842b100b585d830216e77122528924d15d5d204d116a22508626b89507bdde096aa7b673304105d2288b5a1412df544fe27aacffffd53fffd7ffe4050b9258022d11444a8f6daa50e4465211458206ef3bb9b20b6cf4f640f5142a4812acddf1f22285b9602882d04db0291284d51820a8208d411dab6814811515b3a4dbd0d046edb022cd406b7d7438204b19086c0242203c0baf40458a0e842a9774b0758282828164a6c0e1188030a9180d812b025412cc142da046b3a44886d4ffdf90e242289489426104a7a7a37d41241d108e9868a5a1b9d4aefcdef09008835006b03a9f7c51e08b054caa6287b0f11144b285aa2b621224141d735457237953b0436c5f7df4fbe1fa8b24051a58248d85e973941f0db253e9feac0d23e010b00f9dd02412a224288b187d6f77c0240524002049220122820049485e685a8121488ea3645953bdf930fb950911275e7072005910805b115c0bfcfe71390a17281a04884e8f9f46082c0ed8d4d4489d89f9f683dc9253f9022505a1ba225f69007f9fb401572bc038942854a4ce6877a2aaa4f393f1040d0ece6)))) (B (B (B (B (W 0x9f88c8bf3dbf7b00228875db3a148ad812559114b10592bba82500197222f2f98568f33794084217c040d87bbf8982520f6cfbfc061680858a14406c29dc261511ae0b515bd3a62260dd96a22cb5387dfb104b54415014db5201942d11412cb154217b0f84244af2fc6e09b684688d89bba92a93a2484494cf377c7e9f4f044491061204de962e085812544b43243b0212846a80502a12122601aadfe7f3f93d550db00425160258a2ba0ed10e05588279c79d2842a68cf5fffd00a17b3e546a299080625b124453eb0985228ccfe7ef3d4480a5222204c576ec784f4488a062c11d4a3b149fcf876886ea3d7f3f002c452a12a403215454b1104b8adabaf3f3e7a70a882222203a5b2042a4d78622116d09da52130aeaad819020377fcf3750a1a58288258a2222289a6d0996100bb00dd30e2c4522524435c002095ada4082d8928aa2728976a7b7c94e14146d3a4005722441b578ef20db4ba82744b5781210db12a389d0a1f7f0f397f2fde4f93d98ff9e0491224500809804b0a55b824049bdc124daef044091685b6fc2fc021862a1085822aa98588a0ab78122625922dfc025e5540b6d50dc54da8bf57d0a7eb4c0efe7f7f7f31391a02569a1ba8df9f7f72193086a03a2dd0542110582dab62c01882545a553d109110a82442cad4d441b5882a5bae3dea9a2a5ee00e9cebf1fef505144884011d614406c81960035) (W 0x882a86ea1a8ad0d452214637760eb44c0b28508c5364504d402761762296ca0844044a8364054993a04ce638a6afdfc7e9353ef0928b610216d8082ea35544c50271abcbf71272272fd62c0f5f414b02502965c8acfbfd80416efa1fdc4ef1faa106df1be1f2054844e0551442c1100b79da8ad7b608112b96c29421888a54c20525009420e37430ae38626eafb403ae51f2294bd7788581a088460d912253f41e0d6f910242a225db42ddffda104c4b604886d09a40c01a968a8b49e609dec4082b2045cba48d419eb3f1f609d609f9c7f882aa14cf9fc7882286a59601dc09654ea50f9ef0fc4121441b1a54c5104c1b66d4b51451551764b1145d4b62c155059bc690808936edd000b846061ed36ef3d0591284904aaa48014911081054291042ddd89da4239e9f91382586009db9e80ad2744506c896821767b7aa2d6a69afd40100bb1f452a44844046c5baabf9fbf1f224111e8493abf0f4091085025ea6e1d02625b0a8a2502620bc442a456da406c9d8825aa6d6a45942627cacfe7530104adefe7f3074273fefd2902882d5042212842cbda1415e44987d8bbed1241546d4b1055d510d9defb425141ec86c26402e7f97d4a850a4cef7c27548485021122b044b5ee890ab1f50e94a514280b0562c91d2af3f3271edff7fd7d3ebd106c8948d10010936fa8a01928081a5bb23415512c89000adb5204b044458a2a)) (W 0x8268da268885f4766b08a24b146baa4c10b1f93db0ef0922628144c01608911415d3b1bb2e10906cd644b444cd6fdfa7be870a2852b90031ea744b104b19a260adff0422115b88f506588a02624b34108b7b3fd4efe71354dfde3bc442058a5450a4a2db0910156d97363954cc4205442a1788d0d21454432d949d8258323ff0f77b82f8dbcf272a444811451544b785200266e92588442cdd864aaab43b440815a18a44252852a5dda6a0a25d889e00916cb642eef400045bb6104090802da4ed85a088a54c11145b22a99692e613c44284aa08b02d22bad43454a4a225dda1464c5b2654e537e4763c7f6f8256201111c52e1051b12c0b51b1452888dab6414b5b69c0ad1b22967c53c5f77d8804b1842229684951b5ce9f1444022210c5b674c8f7026c36de6f53f512de937223887a2d6e43b14f51228844e996a82d7f9fefa988209622105b5004db02e96d096cc34bb5817d3741298091b681fcfd1e22d8b254623ebfef00545b0862094211c59620162a5251b42545d5121537dd36505240441224888548130a1491ae07162245114b9474122c440a2a42416d58ba9320d250a49322a8b204d492808aca5b035594b754445b54b077870a68972a6c3b65943b54548a58a7ca534e10221401b1f59632873cfffc408b87effd7d2242114a131031f9ad4f3a24f19efafcfd9e20088a6d5b80602903215226a0700db540)) (B (B (W 0xa44c14152dc4d26287586a88ca022124c8c47c2aedf7898a7f9f0f91a8962a8920a86b539defdd214a006f0224709bdc4b4424f47f92edfb9d12b4a6f8f92188855896258886a258aa4c880a88b65054dc650db1b1df3b01b1b100954ee3dbdb14c51214298844aaea365d5251458a60f92d11d542dd103dfb91edbd0112112038012011424f4408210211b0d3295c4ae57b4f148140ae71a713c0420c72dd4d2a02b150a7d313c4428a680cd4cbc7bd4324c8062a7f9f00a2d640c4b61001131a2a9f6fca3f90a85264eff7cf0f842e02ba64d303014248760244b5efeff3eb3f455150b1a48aa6a808a4884dc4da6e22684b108db70948d5944d5a114b54cfffe7ffd7fffe018840078058a23c8114b8d5404b361160430031059108b1046c554c94c826f0d0da1325963e7c7c3f51f21ea808d8b22d10886581256077531220412c9081d8163000b1543654223a2120d11411b505580252006c592276ea816ac9247243ecf7f7dd2112d578bb134022b44eb07472c79d1265c0009475f97ccaf59fff4020885ab615826d253cf1e3fdf389085084b409c040c03a01082cd5de005154f4e24375a8f87ca2bc9ffff91021a0850455a1a21209914843444d01ad29e1c3e7772086d3b59e889a82da8420402a0828b66621057197a8920f6c4465a1368888b6040496daee3b15c4568104b9251110b1514ed8e8ff867afefb00) (W 0x58a8d45043b0f53690288922e67bbf4d10894ea7bb502028966803242210e9402c104b2a8258284225602900b665a9764b13c0c602c496100150eb1dca61f98448fa1e5b2041b514a69d2645d07a5bef8920b6442005b1240554101ba96893809808882568e94204b636b60b1415299a022a952344741b15148174e92550142112b8646387a897eafca908178a50bbe7ef09ca252a4dfcef779300a848d1402c142977e9050ab1c552518508b72d44600136d62172fe36102150a40811620db026a8d6748844884ca9f4d0ee14015101db2d948d4001bb44118a8560a9dd43241245269fa87b4f44442c44a09ba8f904b1007469a2eddb3b810552444048ef0eb0b59ba81021ca947d70f237f94404280b15542c1509882d045514db12114b01c5962da020765ba26283200da4bb40825882bcc58648dca3f6ef095888ed9d22f44e54ada1ef6e535055b0458205ba25825813b0ded82e11a98280da9a6d04c442144ba2a06a5936692cd4742aa7bb041148a40d31dfc5a6bc5301d19a046b17808548105d1aaae4bd43041269a8c57b6f8085aa1b60b313118aa52112d4f23d9fe47c2751b925410b11a8ea420b5db79beca6f79a0242458a545028101211150ba4db524a6fa14044a08a2d544b8a7a098468c90642c9e7bb03214445c0966e5ba03696a2857a1bdbd8a9a2bc7c6fa05a80b6d4da760a628b5a8a7a7a430102)) (W 0x9a22d9bb2ca46c3e506c056c1411be754905b55d53412d4022120194aa162220b6ad106e6f8768ed1044aa7ea19cbfdd10115f4f26826d1d20d8885200145b0020168825e510211268a124452c45fe7e80d2dea7204224d5774ff9fe04452820448424da1e08324c0851cff70eadbd53142111c4962896443a142bddf9f9fbf99eaa0ada0202625d706f0350020508d842da8162095a1bd81c480165a1868e7b8a2ad9f9dedb502c402d15e49efc166fe3edbe098000b6108d401bd428a02251d66609352a20b6654911349622625952104b8825489714b5a45ad2dd1315558d85aab02645699b1e02d802a5045a8a2a05051488808a4091ec3a11c1d60588adbd7709d72ea15241456d4b02684b0029ba4d027c5bb10414eb91800845504151ba6e5b6803a1ecdef93615195cbddd3d5141b1d1020045d9db36a826686b37a9a8a8e206a8842034146d0b916c4f8000d1c9ef26a0ade113054b40d4562fb9efc78180100ba480a66b885050b945b60d1022442e292137768ab6fca2fb7dfef39feff93655541141c577db525050b4055244d02dc1621bdf8768bd58f9bd00b175b7043602886549000bb54b53009188ada17b7b17620b20de7a025b004194a9ab1029bb5fef102ca55351452a2008966d89922a88854e14f3ed4e4510e5a682328548d096ef4d051b05c4d6aee904c4426f9f9fef5444d42d44100bc11257ba))) (B (B (B (W 0x8d344ab32ab64817893b3d44a2acc493cf6f1344c042508e5454591a8a1411cb9260094b094b31dd0192936212519ff8f9e078efe1ef9b20162210d2362102624b40652932b9ed042c102a69884c221341ea3b296aa643245c122e38de8462f7def3f3dd21885044c0968668ba10010b458a60591aa2ac04dbdd172a010ba44843246849d042b1e97c37410442459aa0588a28962096100b2e6d02814a4201ec2693a016e86ca7ef43246009044a42244a3a010b2488dcd214abb22a65d3d9ef4ed0762095201622412c4df5fcfcfcb66529088a34b52d05015b9608d8b60044225e1d92ec13f57dbe4b10a12215d5d28e6403d13629aa04046ccb96086261db126d0bd1684cf9fcee4e4111e1b6258200ccb7ebba0728008a0800261261e924624b10810412c044222c092512013efb14000588e880c9a11091488408141504db16c4b6b577090155743712108a749b8a2116a2f97c2f9d22df4041b1640208a86b96a2e4ed62974001e69725130450ea2d81405db24301223601559740422c917abb7fa7a2f7925d02145b02448a805e12a51350bda58aaa544084b42162b7f3bb1d88220ad8a2962ab6db9608a8cd4d0340ba6da3e481dabe970060002228112a524588d812c14211c4d63550004b40204d2852d4684b28522581259ae8d07bfe7e63135557f6a9a058135534005b0944248a5059c234454c77e900140211) (W 0xb04d1b62d44bb9ef20e11a7efdd53116c09d85205b47572f7eeb41d820888b66d5ba020448844d4d2062036132c00c4d6a5b69d88220441b1a580e842c4d26871e7db25c205589c6f9b88280262db12b0f52e50046d09d8b62d016c2152115511c01648b72d4151eb9a808a08d8586055da6d0b10d20b91807580063adfbb0305010bc4b2452aaab4cb42b48928360242244488a4282a4b51894d14db211225514ca7f71608914022e9a14094aa6d8acabe03110b015bba51d456d281a86dfb818844082250d2064aefff4e148108250db42112b004161a3a3d500bd5389fcfef811009105b1204b12d0928b6100bd1a443edf7ef43542112052252005b527420114904024532a1424076370da4a27c9d265484d89a4d519d8492821cf226df3b11b04088266d029680ba1091b738dee9c4771b0a9545092dd438ddb30f105d2019a2a05554d90d504b1376e77c201982ca3650e41616ea6ecee7ef89a26a096aa8bb2a4eeff9f986a8087720162204b110b14d88543595f969132c014b4425c66913ed6dbe77be892201b125051150db96200295a0582a12b56913104b24a2c4ae0b4441b100b185224165895074db1451eb1209a8ade39d4e41a4722f01d15e3e15d1168a4e7a0a0874433544401b4bb8261a4af2f913fbfc7cdb00454c100b45aa2ac05dda50048a40255241a96c88de6dca09aa6221ca25446d139532de)) (W 0x9288a5a072e93d41104b2622515225442ddf3b012412a292b7e9402a9288f684b205dfbb4381a058882515146deb4e1029132c145bf5ee502a12a5b04da27280f44edec7ff3b5510a8588a0cb561b781dd05a8607e1f2ddf93aa673fbf0f019128e95b3b15059102522451bb43212fee04b16ebee71708624b944bd5da89aa802d9625b00566a12a80ca2f5059880cc44676a21ecfe797085af296a8164a7837d4fd7c5c1472a1f2f34d2280752dc17ea900101b89126059226a5d8aa2b62768a1d08df9decfbfefa62a14c4b250045852448472dd845a18a73b292280f59ab5a125b076f70e5465df1d4a10511111408434b5d9bdb7deb26da98a88252245b4444b146d72f76de68442402c402345442c4b178a05aa588a0a5c300511c0b62d01c1b685166ca077dbdb85a0c83511c4b2e45e37c4da2edd02416c0b54d8251550a5004bb0a416a99aca4ed410a040145d0003bdd38eeff3f3a9ef445184b4a150fb06281222e496f8c9f329689f7f9f209668a14450e9862a44754389bc8e3b9428882de5f6b0eedefcf90d0a8a6d341101168a252410b1258948144b01b12d0900155b285cba24151021502cbd100b1421444b2f292012451a08150988ea922801355c6a43fc060a92dfde740391a0a8bc34442858326b02eaf94e146dedbd4955d4b29ea0b22488444bb50db440eb6d52415154db422c40b8b7ba84a0680b)) (B (W 0x6c7f9fef0e9188222297ca6e02b104c54274495004b044505b12c412d44225dbf6752142458a2a5201416c815024debd6443244a3e6d1340170a3de4f3f9f90005b4db026488201622412c6d8844e9211265b2df37144448ba4d50a4885a52d4526dba379928995fa096bfdf818262634b4004d8026cf985c849cee7f39d8242244afee268e7ef1dda6f13448006d3447442a1f53ea22052006c4bb7060ad89670d3bb371189862813020421d12162212ab204b12c4184481050b45bd22e890862598862090a5a2088a5c336549b0045b4b8b385de0dc442415bda9628120140b1dbda121004b12c100b456b52be779b802564b2f9664b955001a86a5b7720360204698a22320b44243aa5034b14142968dbf9fd3b110922e50662dd7c3e1f02882d5b300d44c55204624bc04271bb4eb0744fa2d2717abee37c437427a25802c512406c4b2a820a05b0545204cbdaf98622ca7a20dffc92888a4404b12d018b9bbf4314c3efef10116128e6bba622df9d0228d6058048e84048fae2ee040d3bdf9d888a04b08548d9fc1d82a86b8a9eefee9aa8a8a2286a6b2a9a44446e6d17a2d816031035edee5d220aa82d0b913c4929994e41b52c2611d9a19a4e04b12d10881009d8d21029c2252112b1b48722c4424488f47c2760ebfcf4f9fc0284e844515144416c0b248a000b416e59db100112a432442a6021224deed2bd814424) (W 0x50249ba2b6095524aa8aa582aa2c55126ebb242a685b528bb6550945aa4d5175b913b620422ed89d3ebfef862a8258008adac64201b1f52c5d025b4545115150a0d66e09912288aea96c22aa43f9ee6e2168d9524500b194fa9a004bd0b68820244828957b0f9060abf3bd6f00a259d64074a162f97c7e97444010db52508da65b60810858c2d2d32528092a5104108aeeb12d45b4b843554995f33d142196cf7722eace37108185689a28fb35dfa5204204828448e14e54f77ed8c6dd44042e36408982ef2628f676be816249b025c8a6876821129506e2e6dbf91da055c5f60e04b125a0f5341141b105b6800091d66c68812d506289c67c6021e7be77a016bb09a0d12d508bddbd03844e05115b88586a80857060165afafcfcef004b040081a4bc6c216cf7fcc04200c1327e17004aca6e3725a8eef97b008835ddc0877eef81aa62f37b93828a852ad26501a0b66d05c43a09516d2941102c894a2f14ebbd7b17882a96a08a4401b185e81688bad0b64d00b1250105b72d5d87a05b0a514bde2ff37d859ddf018058b3501401d24940502c4b510504660b408a89a378e27d24524c8aa17cf768e2764b970404b12c4101002c44201a884e43ac89bbbb6c4b10b465095a0b14ebb8db2d1510216a89daf24b178a2e5d02114b94802236140b45a2484109882d05d1d66f6d1255a40a8048c01208c4924449f7422460699b))))) (B (B (B (B (B (W 0x220544dbd25e9a08001622f5bb05881069a05d881049502db5ed1441896529aa595255ef4dec1004ac8f62be0b50b1d09682588880a5acde896af7b4bda52288758bbb3745395412cfefb64b08625b12a50411812a02c03636d280b719aaa8d8ba4b1482a85802a26de950914cb0512a0244ca06968844a808b1016cc92da15849f702b10da00891a62888625b8a80b62c09882d2988a08a6adb160248dd022d6e03b044a48aa21658f86e9b2860c97ba9a83710eac6de1d2a26eadd7b2a8a44820d8a492196805888d49c7ca282b65074a27a7e6fdd0b851a79775300517589a02c796fb7d98922705b8216ea268a77ea0e14d4923adbbfef815004964c03d496508dbdf381d85802b6c44d00244a58127d490d5a4f03294aa2470b51ee7d7b7b82585219485191068ac51bf704620982d89600e8d892201294a509a26c8970bb019688805b6a539eefdd09280b0542a46c20110900d1e996e4a0a6bb2152846b1b0a2282ad776f2ba57522a2920d45a876f7fb50642212f9f9f38128722ca42182dbcf270aa008a0edd64b9420ca02e19676426c1400e48bdd4e01406a29dd252a36d0e2e6134586c829f70e450522932851e404bb278af81d2050acbbb8df7f9f20125114b52d51b424dc26eab601305d20cae444d0168058a7aaf775df3bf410d442f65d2051b9f9f77c0a2a081044b1a5b253540445b1858088252241b1) (W 0x15292ad95400b151b74d11c4b6010b75df3d554013a043f742cdeef7f90988da029528ca26c294772728de1a3e14416d4d94ce3f9f3f1001488a80d8d243448416dd360091681311b4406c6b00127f2913c036ba7bc784120145b06c4d11d19614268924df5d22120912816221b25dd7026ccd27229188166a3514ba291395eeff7d88f97c004203110980bb6d29800512d0d2746f4b00f16edab781044422628920114d4395046dbd97a0082c0075c9c66e50b4ddb64b004b45845ba027acbd5d9a2a8a6f02114bb584a2462a724d76df1d10a1968ffba4a8a140e7030bc5fb7cfe042c2d504c2f150a250585920848187b22a29e4029e59ea2a87ae8c92fc2255ac254139f44eed7534101b144a25abaa188d66e7efe5011d41276009b9f3c7f7f3f7f88008224aa3b44907681284242ad9b201662a920d8b22da18ee31e2280582fd17471035b2116ddbdef210214db22a922021aa95aa8ed96842a52155509d1b68d960428b691605b446e89ebc874800d822ac5dd8110a77ebf3f109444a581fdfef9f9a12812b17600020945a88a24100bd4581a608992a8750a6223b912629360890250b61410b5a5761d80cc02b1cd4bcd3d908894f60e35f4fb7460e343232aa160f2f3e73f5041245488e40a167b8a4c2890dc3b007f0d441ba050814084488a608904979214c58e1f48245152e5ef8948d03894f3f31ffaf3d77f)) (W 0xf2fb546ca9c8895093cf4f11606cd3b08900ec5e7af3cfbff74020168ac02544df04394d91dc0e1101b00b1105dddd0de59e87e2efd83b4581bd89729b32c012b1854834949a909b92f2b8efef7b8850a48aaa34544b88def7fd7e3f41505848144540b11405b166818a252822d8b6a5209a04b144a8cc37c5ef432cbfdf4d55db04458a60591a2a521124bb244526c49a4c8cc94907a8d896880220962545692fc406a482a654dbe900c5162896e6bb4b50b21bb28d87aeef7dd9b650546d2c1541918800a1481720b6484100ddb684a0da16bcb4a98aa2709dd8ed268aa8d81241b12c2116a02c45da85a2582ad28662dda6a1a8480541c5b2a5a1221551a4a02828807cb76d690a8a252a204285a2f35d2cd5b62505542c11b48428c2b75f6cd314146d4b51d09628d3b7298840f28bb74d3714892a5205542cb52da90aa8ba2488885cb7252a17a26e859b9e2aaa22a86529b74004d92e111532b8e5db0dd88dc33a44552074293fa9eef39da822d4628b0481f96d813ebc24a0da94c9f17ca06a6c3edf53454510bda5c85bd80875c387cff7bec4ae2702a8e89625db8520e410442cdb42a422886529801451544bcfd28558828044446b9a2a2a5254442ae25e222af40d415077ed4e5190a058165204441b4bc2f17689080860812d6083da4225dd26104bb0842ddd0d245a6972f27dba2e0150b1b13510c55e4a797e)) (B (B (W 0xa0911e6081446bc342840ebdf71495eef8fffdfd40441104a0508a00d154141048a0a4d0ddeb006c8608944bed068a6d21024040cbb26549b4e152d9f3fb00842201d7eefdf7002428949060894a486aa407025124aa02600bcda71ba0da854209112215d452dd71daf71445082ccd09d62e1f88bde9f30344688844aa7687a82d457828fb38a14311e70fb9cf3ffffcf9182010d196dc93c0fcf97b7e820a00087407a822d7edfb06600b242281a02c4d30de75dce73bc5fe1d22d6eefb0720b02e002448070209904b0d4491a1648048c510dfcfef4dc4d2fb814a405b88b6a43a148568272291bbcf7f7efed0a0a80a1001620b4577c8bd503450cbef1d2000229020963601a40c941441b485a47b8a88624b1489c24b138597947777afdd535029002036bd40f7cd677fa06d0b55ac172a2851795b4135ac37b9870a28ba6d006cdd4e40c291efa519f84e518d778a8a14090482624b4183ee6f3d7ffecffff7bf7fe25340602b2aaa5a9aa2604b001a62030845482a4914a777009a822a21a8b6448d216275ef8948111593ddf78908b66cc904ba374459804491100b01451da8ea1044f876029e9004a22a0d48d23e60ca0f1089f4fdfe818a0524e5131f2091ceef3f4318f0fd50fbc90349fea1f8ffffff9e2045500840a174ee2fc9ef890854b510b1ee6dbcef9f1faa5484a880aa4697792f8103886d8980d81622) (W 0x80b21009056c227bdd0962814aa8946988952482d896a8ce71ef29a22d0499fa9afa3e3f146221524009854c587720019d4d100b24515c7782a097a096cfefd37fbf4340887423a02c44fa42a480124a443689d6f9ed590265898a8d6a212a0524a2542c44aa0a22412c14296a498c94ee04b190ce7b3711448a4a43d1dd408874be2168eb0e010b2c84e8761340d08502c4068809d8badbf3fb9e4414582ad000824491ca54eeb600b0108a141505b02d45144b42457a1a28140d4088942937412c4402b11009589a22886d9d80d812608150a42112b0244488c0d2046c096aa136814442921e6021569a10290222a45b60835808776988404b6081044b1b08e9e40e3419f8dd9d80da12b104da06daee4431f64e205452341127344902b65442b4d026a7a7e238d1ef21c6f9be0f91a2d814134ffe3e010b24220d84482852444b3a440296042c10d224440a6209115812b5109b4ec01658886d02ea051b77022189989024f9000b849286489415a79308d6a59209b4a71ecfeff9efe7efbb8120090891104b142152692049822ddf032c10224d11b02d448850a4098a05600bb0906c9b4022126225e9011622514bb34f1308965c2044ca141101d812402f4d1190b704d550dd045224c449226a213644ec81ecf17c229d40d4fffcbef4141558822a205080a50212506c49145b770244ca408a802d240920b7442c016c60)) (W 0xc9f5eed286a8580a882a8a20885ab62d44d4962801eaf6eeb6251401028a2d406c211278960042da10ed6ddb2d4510b46d1b416c01424292ef9d3641c4b210c0b60e7dbfa4882a4210552c01c516882d448225882dd86d938a082a77215a6fa87b7717aa2882a06d0b45c0b625a049502cdf5d2812103a4148d8f906225149947cef6da2a80822aa6d0b918bdd89daf95e8a2a8a4a6ec2bda97c430bc0422dce87f2bb77a7800a22a06cdb42592852019d10bddb2d1031f62d2a8888636fdb00310b35bf09a8a2a208600975137aba6dcb521544916b1b206516e8b58140020991488a2451846487ea78ea7d3e4402625b12506d81a875216a6d93a02c5449a54951a0e338f9f9bdbb211628ca5294a058008a2d5051d4b604fa3febd8a05eaa6e5374a7820a8a2a96006a5b1c7e3765a226802e29919de406d1214274be937b1fda3b0100b12ddb121101acbbda4291a20928b62ea27ca7307d37b44e80ed9b0927b0916b9b1ff32120459186641b22e6eff3dd1454440415db960cb1102988226adbb6402c4011e98a5005100b91c274774b4404ad4bb92e04add736409861ee0d58986fc103b4acf7e910a12236517aa709588810b11021a2357662db2680f58448014bd4449d7cbe2101016dcd16289a25da90e63bc116107a6f9eef44d09608625bdc54f7297b078085857560012aba851aaa3d442efffe7d8aaa22a058))) (B (B (B (W 0x9a82522685b0244a20d41a46822c242e9ee9e00125da2628b4a40904ea9ef3701422001688025c01260a1d6de37a03620c0c21a08d55075be2fa60808900e244a3b9f0ff1dbf70f44aa6802b6d442e6bb89229108806d0b15816aa16d03440c118046b1d02842094211906dbba9306d6814eb1d8a62011390286aa9a870dda9922082884494d725b829eea14aea3eb6f39d082a5ba22501b1d03ad0fab87ba0aa5244aa258a6061a93bb677b089882dcb70bfef3dd05822425049402e894e00e9420520009e202724a4fb4da8240889802dc412b02544489b8222903b3db4fe032c05b1f40720db0f042a95313fbf87241f3a10217a44b0d825c016efa111eefb402068fff3ef1310019a1b4ba0d681a022554e505004e66f0b514b3644b575530440dbb6a5a828a85b2a0aead64345220a2228765b12de6e298048a417089114b9bf6f6081768722041160811262c9b44d05118aee34052e50ca22df14502f54493e11f9bb4301242054cd708fe1f3f3fb4415b8601b8a5a3bbfcf278a5003a18844d4928a9248261f684994440f44144b005b2090408aa45344d2f99e00b6d8048474878a54ba7df8fb1315a1229fbf4f40095488606bdb000bc4422c416c24372a2136023436546c3e410ba5a1b5e1eff7f90dc410a1001abed8a1f51445a7ea0eb48d107ac807a248b6890810cb42c986da8950f37c26953bfffefbfc1f) (W 0xa8da1d08ccf2db40604920b6c01aa2d33b45aa3115eef3df134428426549401abe31dd8d523cdf9d44c4d69b28118920a076b25d089628899e00aa6da105b761f2f936407409a285f87d42010891d04d10144ba0e0821ba74345d892def9ceef103400a23a65bb8502458a2e9408a0a3ba8970b729001244881029aab46d6fa9706b13558c77f77cef3d0405c016a0b2360bb026aa6d13c5ded7b68522445ba222016c24db0d512c442096284d51c5beb4eddd7737444010b46da1e8764b40ac21da1b5877a8b340778a0228d1758900d6fc0e3fdf131009086add2d4d51a4802d40d096addb402c818a20022c90682c6d9788886d6982a0d8166209458a0820b044bbc0128dd3268820b610a9b5cd4284a2f3bd8920413a51208810c4962042b168e9a8a5d30652504bdb10108aa5740b8448d4d27cbec3e77720962222b644048058ca2610a49c08d842acd304d425012192a8a47b774311a088cd1281142df9367ce77b8aa0d85204b07cb6040ba56d207441adf1f03d24eebddf01d81220b60444d8774b405b7237851209806d890088d852e558826e4b00b1542e204428a1daa8544b45450b98caefbb9d2036bc2be5c4bea5280060c9011648c442db44cbf750005214016c219240f6811081ad8158604bb064a077a7081d7a42c9cecf771b8a509a0424a0d2a4da00f12e402468e99e22f1fd77435074a19a0e902812)) (W 0xbb560ef001be0d6d78105605926f3f37b2a00b6402d810ab6f5fc85b6e4e75351d07ae6e79f1f2000a4ca0648652a4a885a6c8a40b4f05d4374fe7cb70d1541d49665298a2611a12209128a65608b9414c442b985a0aa2d3412e1f74d6ba746f8fcdf1044a042a4a0251114bb778313b07b0f2cc4924a007a9da0777e7e8000110d512115224237df6d0345b06497a8cb42d4a5696844881440b150a4eced0624f79ef89ea0581251c6a59f25eefbf94041dbd6f7f3135424288a5a005284eaf25fb29b344154073ebf2f05b50855ca6ba01191a292bd178a85de046ddf4d94225096b6fc4e15000bbd0d7cb7ee89024024c80d0de4434f54dfefef891295e7f789a0a4092251fadad0de872a41c482175a7b0128f65b8a0ed096f6010c2590ddef095a49f3094524a0a2aa6d6ba08a8582081148b07403b5e985b2f0ed862a6221126c21dddd16412c94a8886c93ef4e11d060a32120dd960d90ee9f9f08625b8a0000d556bb2cceb03450dbb6dc81807ff7dfbf4f505071d73b15d452b4da001b044b0d22446cbcf964ef043ddff97d1f608185a88840d4b6502ded298828ba54442ceddb80db92ec2622014bb154010996800a8424ca0941a408b675292ac49e1e1482b6ee4bcfc76e129550145ebc25822245506ce9521988a50a902a1a30e18e89eabd0908ac3ddfbd879a2012ae090af80d3914dbe7e7df298a144401)) (B (W 0x414b506ea7c8ef84201af28d9b60b1e7172800b4010824451192a814298a242041591a8082f2b7de66422cc412622196248a855a122241c542c54215a98202620ba4899adef369278aaa04b59b4404b1254520441192f204b1106a4994392cbf7c7e0991ebedd9f71e00424f1104d516089682967501201449053d10294cb2b760520d08f7fbef1fa09a20904424c4124b085aec92228844dd85880542416ea94d4008a178d709dab7547ec8de43b00434ba5e6e43d57ca042410091689ca8ba3b5491204204276d2812d112b54dd1d61311e7dfef44f1f7bf0fc53ac4968020dbb6c3b7e7e7fb7e280a4a4b2245b414b95402907bf17e7e7e82252222446c6d21280042a4c6bb0b540216c73b40b075b1f9de84a8db8fd8e79fbfb70404a240d16e82aa048900458a5812b111c4d6102debdd81149da074dab712ec9e0288d84582a0d816288844e9f6f297042c509904651222b6408aa0000bc5f6bd056249045bb729286be7370036dff3dd014804b125150150db02b0d025e14ba617806a5bb74b229624a02d0915785d608902ed5040b08568f7f9db7cf8f92920802a977c9744a9917ddf1b00c8a10140c014018a444f1184b71410cb02ac1bec6d12088a625ba2a8a56a8228480d4551250af3e3f9dedb9de453019802082052a408c4462012512c14a0660b44a92101b110a1741b3a7fbb09f22d106bb289d6dd0d10) (W 0xfb523482b776dd9788de5ba849c4d381856812402c5b086029d0f6100b792152be09a8f578c02598effbf303f5acfb3b51b10720b614f46ea04094685318f2bdef5fcff71e0a882d4b511485805820384931f4e944b1777bdbb4130a8a2ab62508882d5b8814445010095a4224b2a1f249f7dab6850082d8d2650b506c094408620b91a02d01539eef06885434146aeff3dd36150509828a6d6b970aa85843a4a8d0badd8608625d0f406c4bbed34d2852406c816289082cd1b64d00cb02c496288225b74d442096881444008a25d6b35089a0d8ba6da0502e406c092adabddb3651445b0a081001dbb640e4b6264488054211d204e19602d76d0f45e0b1d4f83e7fef85225142c47b802276cbf74e041b01c4b2750bb024a25802dbf20628b614106d422142a46869db83218a65f9dff704b163a902db0c559fefbd432482b604b5b62102b6da12340a48406c692045442c6de904b1441185e86e2928447781b0a8dcf36d3e418bf7dd6b8a08886569091144a85888b689a8057adb0441b12db0846fbb4d5483a1f7440141542c51b2296c27d98568ebd6fb7b03a50822880810f9a5e4a9f0847ca8258a40e13bffdb7efefc7701620b4041d70410314480ea92026289ba29c7debba722cf77efdee9fb10c4b22d2888a8dbb611d88a288825206a4b2e72ba2dc092825c8a78b74d10898282c0c46edb161aa1dcb64bc41245)))) (B (B (B (B (W 0x2e9088848a5549f8f9368988dda2b60485e826626d0f044124606b228ac44cbb6e0b4401a148a2deed1226a2d3f9fd3d01a840b4856a20994f7f7e7f1d884404140b912865dbb56da81622429140a84851b4b4dd937a8aa010d552b61768850625a40aa862830440b1051241b12562698885582a8085a22020b62d0391d7744b010b01b1ada84c2a90aa92efbd5045d552519159a7be0365815842757aefe45384a2965091225a52104d74dc3d1114dd7a9f800ae3bd343d142080d8b6252045406c4bc0b2c002815880c06d59da400462294b9a02b68440ef3614e1c61245a22d6d3b05b540e55bba3d05c4022142699b4028882d1636aadd408810692096444045004bd42edb9680aa124068b6d126a1420444a5db968825a05828e2e697002d14c446b004295aaab55d20908e68491555ba3b1420f6dd28aa4426729720166221d240d5f990f7a9797f82dd4311b02cb0c042bbe97b0242a4c9e7131451b3a50228962096a852b6bb40371111099636110996767b078a6d10bf0e5182521bec5d3e7fbf0fb10442415514c442446e891cc9f92568bd0d11a25a2ae2ee7408a0b285cada5ba252f47e609d0f04924844521011b0ad4b8880944d44c004c5ba3710808548943651ecf9ee80f1248a442c44883525100a4434096221526912c412d45a122822112645d07152ed049209adfb3ef1f90f450875229e7ffe3e0445) (W 0xee1450dbecf97cef44450005c4dcdd1688101d62a1ee14c0ef7ba284d252cf7f27082d11a44d8800b1ac312903a4dde7f7892276bf7f0fc4f277205cca9e8058a229e11e089132114471a742a45af29d7f7fbe5b3a5408c45241104b9644b08608f51d2292e9e6bfa18062cb5211515078cbb654411188484044c442dc86eeb66cdd1244404145b7a5209ab8431158881002601b5b22a2ed85b4dddd004528d2502482a85b4291145580e4eeeef904554b86dfe7e7f7d2101b1501452d8b9b008a0deab675178850d19db0e1bb6d888d202ae22e0b915bf29682a2a8d808c496ead7a5a482c0b72dd86e888828124991df5d0a28429136c1622701c442a5fbf43ddfe981100bb124551445228016bb545441046d4b98e4fb00e5f6ef860a914f135b92a0580020e404b1502c4550115baa08624940c5026d242ad9369020ca6c89d250e2bddba402585201946dd948544b10ed507737a10870b60029df5d225a20888dcd7fb7f7108192145451124a820258a0882262dbb640c53627a708288aa20ab76d0dd0888880d8b6a85abb50a4281212c5388648a41f45a8f909d842b0ce5ffef944b153042c34228aad0991a058020bb5a9512dde2762896257fe7e884424b0501b1a2dee13515b9f3fdf24f285667f1fe8f21d8ac02cc4db914bc0b20ddb24092252418434c6de0b108a101012855a5a42b4f64008d1d60341300927)) (W 0x5120d7ed0215015888401120d60d751b3bc456db06605902b66eb75da2481020b64469ec268900b65084484bdb04c542b0c490c77b03b10484223555042214bb09a0b6c59edf27a29622f91e886adf81882dbd07888548444b1b608108ee21dd1ba203251281102182b6aded4003c0b240b144756d2abfdf037445282adea53d14d0deed7d08625b2288364748bb0562b77809c00201a8d8966a1b60014209104b104b14db042cc436df3650b185720d140b552c248a44d492008920c2ba8448a607600b8448f24e80106913b4509aef00ac03a148ef006c897b9f20b6481135091401214d45b15034a67cd8f2f91e8825c27a4331ee09ca27449077b0534e3ffff90010dbb65054b7501041c5966822da3a51155500f9bd750381886d493e1fca039180254482a50958fa1208f4910051dd0950771ab2b2663f1f2a88042c81909074cfcf7f6f8082d8d8b25400402fd9742f2962c944442480a5634b0058422cb40da95062bddc3d647b221241d46e021ee7ef40c53642544bbd13c4daf3f710d412656b04d416caba0372125eef26502c892220b60562216297a7ef3d45418448947689ce87c8b43f1f20c09240616b4827eceebdef3d4480851440a5862250bf812d632842749bdfef01b69e4f04b1105beb4d14412511b4b544847d0bd98628620b2c513e892096709d4f44b0adf97d3021827bcfdfcf2702585244b9a5)) (B (B (W 0xfcde03d5ba53100b45ea764fa67cdf27221021540b24d8527d7ee787802224db2e5b7e8804040985442489480f4012d106acdd81888448a2888d25122088442468a44d100120b692b7a568d32d0536892ab4ee447c2f00041207028d281090b744bb5002a875977277a8a0a56d8126e7ef35c01a2ae00d2544223fb9bffe7b0016a236e6ddbe0f6c10446162f796c027eff3f32700922208e98940a14488846276680e8422441a4827806523458aa28a5a889481a20dc4d21d8aa5065240eaa689488462810a411962eda6b8e513056ba0039d7a9f58f313cebfcf87484174095c13604b0435ee25821a778a6f2892f3f3bd3bc092c8406052df004b2aaaf4046dfbfb10512c1114dbb22c413440d402b0a50958361320120085dd021036401808154b507aef5010b92d01b10e7627283ad8bd1391a8a52082a0d8b64404c0124dc4a4bc77ef065822b0d4bbf7e37d3e3f1ff23d016581044184163b0d71bb34408462c92142b154f53d412c509634c4f23ddf0d84820854490084d04d40446089440f0412482081120a4588444f8a0858da627e4b71319fef815822a8685b205491004b81054aeb4d51d4d29dc0c3f7de9d2062819228098282dd0eb4f5de5d82680bc4022dd44ed4dd7c025896082c104b437460090d62ed7ca2ee099180a2b22d810a52109d3a05d1a9f75004ecfcfc800180d09072272065968094090458) (W 0xdafa2229284df609a2098ae49de284fefe442577f6ef13e5fb7d77f29d14148158a28a54516d691b880562892a42ad029736c0021122dd16d880055808225aca0dac4a9ba5ae4b44225a8a0a450222354b82dfe24aa89fdf1014dd80dbb294f26e27886201227f6b7cb1bb4b41516d4ba29280cd50791b20e1fbee4444d152ed6280e4be3bb004be40021204751b085d279ccfef8407a4be13f5509eefdd21625b942e2d1011d6fce20d0123e7df0f5074a99afdf92fbd3bdfd080002112882de5812a16920845881410506cdb02292013d204911e0b159b8a6abd039188504411f9258ac8b72fb0857448ef2460098a25c082494511516c5b1225a058a28958125b693a54c864dcf77b20b085866e12b010192287727b4fe6f76e805244458988908258920828d214e92d5b28da12507f8834feae5314752120a4b344f4ee0304a272ea898010092de9440010912e4044daad8190de09c49216135074a1d8fcfb046d61a1dd1d4894499d28931294801a77df0323e213f5f9fbdf4f51a42554c740a8917c3e15548bb1272896a25b02d68b9dff0484864820cb8f858266215a176a894ef121cf4fbfdfe45400b1ac3d11514454b75021dbdbf5bef710058d1a2983075284be5fffbd811822e2422c898881002112d852de8100a148822de589084400038114450fa428c23e1f8c9bdf27a1981485a29330f9f4444482a52102)) (W 0x707a21a0280abbfd501101db12b0a5c2b6fb132db076efcfef4015ebee1e4a04d45234342a0808804c6813d07c6f02402cc43a114194aab62d4504b9b55b081a011190fcbeb0009180b204b42dd94d446d895aca4df19d3f540440dd025097f0b62902b7fcf998dff7406c21886d810a1440b1d064034568b27b6c89128aa0d8f28962dfe7d31301448804b1b45b886e2cc446d47a018a10a148db75124541244a9b20162a96a8d89ea0628988b6ae7b3f45118a44100dbb09d8f64d04c449036b5512010b6d27bbdb03244adcbd374584584a20aa08058a6da1164d90ea1d8a856ae586428a20d22d3f0511a46a13d136bb4f11956453a97a3f3ffbfb860891544544412cdb125110cb16a0ca009154141504b16c5b22aa581251c51215a9228805aa086017d872bb2d4d7782628904516c69a0828a042c2988d896a6286ab12c290ad8b214d0965010b64b69d33b554402aad8584291226259525150d4b685588822a875a1da858888d6a582da36d53621708b25a2456e091544b510141b94db968288f3f30dd5a0234111b454dc26803a96df1ecfef37540b44114189db0560a1ddd4f36d13826589022abd2d81a8c602c6bbc96d8296646302855bc7ddc9a7a28258805a70edb6101414c0d2fb5ea8465044b414b60196c009eabeabf37ddf2c8920c0764bb5a4324d8258422c40e4bb24684b4040829674d797a2721320))) (B (B (B (W 0xfeeb7fdf10115180d9d22d01cdef5fece67b0896a4c036453dbfe7030024a2878a20881415211251492a82589222ca126b826209b1405e122d25fb44a4884a4a69f243844845550a6223506c490220f484c84009085c6c774b882a028a2d10d5962aca841a77375000c5d62d14b7f94eb5008134c112a5f97c1708006f8b6d6b2f890820ba6d24101a288220285fd7e4268282e8b56b28aac5dd970405145b600be86e292aba1058882016888508244adb260a086920244541d57a4f11412cd16dded35d97dc9404911c4f9b4f4414109228e9a9441bd5c2daebbff712a0620b14cb467c62bb4b491536d424c44214054041daa55b28da521514503f0bad4d986e09d6c096ca7a0fd1f3a9a08fbc94fb2e500104b1654b619aa8801071df5ddc713ec042bb132ac112dfbbdf5001d4bac38bbd0d7df82621529150452816aa4840a84803255142ed8ebdbd912400508829d2104420a2752d406bdb25d0a001952820605937525045a296bf0db02d779389c2a1d8a2b6402089925f7e603ddf4b8a464529828a0011d4b6ad58aaaab0699700d852d44204c49620162244a5dbb61b895ac69d50a488961485e8b843ae5e220254f88d4d50b5f910c944e7f77c82d6f64e548144a584909dc23b9efffb4d4f454415fcb601046d812aaa6a4939015044a5130045e0b6a58aa2b56b13a0a222226a81d2067001a22d33dddedd9602) (W 0x54cdde86ecbd878ac4f90ed129438448022f81509b9638bf3f9da062ab44040540b12e5b284240d764d3299c7b5f80aaa743be5d288280a2365275cc776b03d0162097baefbb40eeee8d4b889680a83611b5b5efbb5315412c1b516c94b725cc526dc0465b2d5528b66a1b22110825dd2bc2b5f110b025a2929d500edf7b77284b1b058a6de542ed26bebb2705512c84289682605b08b644d4b4ed1450106cdb1215a128a06d0b452a5a8a2ab66d8225a968298d8913efe99d2a0a20b604b1698a168aa6dba52a0ac1b2540463db54046c4b5155c2bb2d12d0b604612f45b84082a2dcf9d077d389847560f9de13b06d00b42d052ede3491cac67b04108a85de2fdee2c97c4f45d452b4d864ef1e0a6a09148916d3e1c43b10a9d2849caedfa122aab8c589707fa2f2f7d096542df0d9e7f381aa242a9644298062db168a5404542420b610416c0b45880401d4b62ea148406c0bd042216a890888b0d0740944d75024624b08a2ee42946d88104ee49ddf7b77432412140b11b02d4b0a2220b66da1088a255cb25d88686b4304b1addd946da04804744bd09ae41e8a64ef3d40b105d8f649d00658dc075251257f9fef4950801021d226c0022c2112d02544d29d44018200910e5153ddeb0be421be0122d0145472437512786f3fbf1b0a152f516679937a4f77db868862db682220aa6d4b4024a220122cddb61445e1d67421)) (W 0x4284c8b80d00c0d6db029544842291f67d4feb018044a4a175d77b8a2842dba500a2ed00105ba0d8022577a9a0f16d1395cef7beef1338882d02b1344815a9a002e8dab62430140b2601b050918a82002211a10869f3ebb63491e810155b20224482ad2980aa97500808154014098408dab204b935bd05600912450ad15b1244970e6c400132104bc4d6bde9dd5d03b005d888685fa23698e57b2708912a7b121048285254d20b8422811222112d21d6834ab044eb044bb4de0ec5022dee8448544b802d54778748d98135797e1f80d01444c8fefefd04a108c5662852c0d62605e442f40672217aa7f303894802da022dd4263fffa5c12477276849500084748175eb924f0f04c5b22d1551b4445131797fbb85a22008822dded76d4b046da15822972227be01c2db16a805777f77438405b6288258a2d8f6d626d85a7177275580592228121410db96024291c0aaa4d7402c11b0259022899219edf47cf7369228026acb964c0501b12588945bc22d44224109503410c4f66d80ec02d960f21ba8ddfb7b3bba218a00cb4235a8fc96861001a0cb9688a82d100501956c9adc03cd2f104458032c91689ddf9b402c10d110158825a06ea94a1115a1aa8adbc0d67b880a08a845936ea1a4c0c3ef3ec47cfde74391a0fdcd8788f97d9bb04940480084787da1448044828ff950d046e5c97ca772fe7c87c8f750b2f95014d192)) (B (W 0x5c52dee7f321f20188b0e41061c97b8186580220ec7afe3e442896088a2a0bc4562a806d21aa6dbd14552354a428ca25c162a096d61b5820bd009422c4d24ee100e3cfe743f28105121411d1d6f39d0820b654e41bc2f9fdc00201aaee9d082a5291effef2048158883405110855a44d88000ba4286def3f11fffbbf1f8810700014d00b4502104407082240d4daa91199021662f9bd3740d040105a8a77b787e87ebfff3e1114506c6b8aa05822c1afa177138a82b6b6852a421044770bc442b82ed56eaa7df2f73d10aa4888628900da5baa0a806e1b4440554be56e09608944b95d8214bf9d6eea768a0a8a6521167bc909d5d2fc4404b550ad0948542202052ae80205a9a0a09825136201882d104bd476898888da12d592db1444ea36b050741d8a94133fdf7b204a0c6c50545bcb5f82588a501415132e51edfe9d0262178835105b0f24aa12639a0044b201168a40cefb36def9f309a8a8b12d1104767e8708a8cc92a2f4fc7c4f40b50dbbd79e0896cf278f1bd044d4f3f313851a410a2296c2cce77702725b229682f2db3c00258562337ffee74f14c07adb80468402764d3dfffe13010148798810c4f6fbfadfe7430b082245bb848068db92800a45a0620b45606dc0d7dd5d28512812d00295dc2f114b10a1926d826aed85b22cb0b59deade5211516dbd50d0789b408402104ba620096a124194f4ed2d6ce67b) (W 0x414ba284cf6f49100210824824224990229ae84e0250b68535767e0822d1002c5b08d200ac4b60a109628ba5441d58938896600912917497686de324ca0758e7df3f1f2821018125aa852288a22c0545445b532467f13e7cbef781a2f550efef039582200db54eb444b4402096885808dac29a227a87606bdb9e9cfafcf7f30db00f408908a17520e5fadfef060aa022d8982e90ba2128aada92ae0b6ca9890800d9b2501a0a50c4be6e2220ba8512aa0dc4529380de988e7bdfef0b91222a8a8860cbb26c4b3e5514106cdbe2a580402c4124a8a569032cc412d40231f1bd890249b57aef40144b01b98642a41c2a52e91e4824083593505d818a22c14620513731005bca7b089bdedf9f1f207280e412f27d204580140035f1f0f95e08af098aadf309c10214297c3e7fcd9f9fef0912c44224889c25410bc5a61b484090409084480f852214310b45d29da8aa034182401209502249045451d121aab41345a8521308692421a16a11f33d4e2a681b01e2bd04a82c14f14e7627e58428d112d52dd46e102054112ad975dfc74ed41065a192b284943d9477f7b3df9f2a0242a03642b13d4535df03d5eb14b2039d20546c3fd8fcefdfff3ebf3b2c1429880af6961010fc6297a8489120228aa06ddbd605208aa428a0d8962a8a822eb550f7b47ba10280b62d517721124477bbb113000142f2eb96820052a40be5b70b15dc))))))) (B (B (B (B (B (B (B (W 0xa8ee0014db582200b1b54b524505d0d217a26d0d44848a3510488ac8a537b1e4f39fef445444fcb610116d896a9bc066878a40506b527a70d7cf7780c884134cb613b8f50e8448a2886a010a48d0d266598a40b1b51e28a0b7b01158220842b1443a4105a98a486049b00e040ab125d244f7fcbfef818a87ef50d1032c3a80a56853fd7f7f7eef0f50042cb0400d753bd4eebd98884422d1f2f3e7f77d22228a6d0b24a862690882dab22528967c43344500c4b62d50092a42b1c0a5a194ef345004dd16a2ca82f9066f078a88002a448a6f0244b60d2ec94eab89ef7da8a89aa886ce4f444887f47e3f40100808914042694f2e10222112225a4fb929627f7c9f4fdf0364808508a158280050d6b9a1559b8a2a31fb00b01860811ac47ade89a8d64e2aaa85e5cf4f004197a0d6b2c5ef219680858dbf9fdfdffff09f3f1fa212416457db4045aa324551b5e67b094854599c3644481315a03642a44e7aa103dac6096cadf33b1151b525f3bd442c41b12cb0c0120809cc12a529773d14855bc26d2720b6106c016769539086e40edf1d582a03b1357d27aa30763ebf4f85eb3fff041130497607d20445dbfb3d1191885040ebb6505017dba9886e5a0515b15481addef9295a05b1b5df0f11d87ec04010db1600b6444402d816db2db4d9006ca1022d1582d6de6908684bc19636810a08b901422444480249041e85d64485) (W 0x2e44a284a058a86d815aa760a3710f95255abe1315bd2788b527dfa92e00a14850c5d204740b04db6a3301c442db9a284c8a4c1110a1748bf924208a65715d8a9aca5385cbef5344b42c95c5f3bf9f6ff6d77ffe404182881c4b280224be4b422da543043744488c3d44eafdcfdfa122506c0560db42b9212a806a5bf7028962eb7c6fef212a9282d848104b82224514a4b73454047089ca26bbdb04c596a842ef12446d81a8de88015a7bfe7bf81e7aa713804bb6a17b27289600c516a26209a896824891e0c7122545b6db9d88ada0d8c2ee364034286a2152446de9a074fa1a0020d6ad1d808a6561a3a189fd4022128a58525144654b422488b225f5df3b5104ac5ba0588202948825651351268af06e088a642afb778844056bd33b519e808548502ced8182a420418165493444e4d45e0020b6a5b59d408a5a026d2b53d412d8560029eb78be131a1488f8162a42add33acefef90e0005095178a714e5c125689d885a3eede7e7f3ef44046ced3644274800b1506c2eb01920802e6df6f3fbee00d1205a80d836fa1a00aaad1d48502cf9ef7bef4d44410154546ddbb214155111a2d8168a449102970662a3b62596f43d9f0a5a2c558aed7d1b2f044074b3f9760b512c908028ca8528ca4004c5b64009512522b74d40140d448452c9dd0da5a5362d3fdfa68880d89a080aa2ddba699b08a825158a5414518ba5a065)) (W 0x910228b68502a26d5b8a5a4b10cb92296fbe1bf2f37ca72060db46485151112def436c540174a05828525459da9ebfcf772f298200686c5b8a26a891208a255877aba1aabd7a27348810a8c525541128a2a5b65b288826ef05aa6cac3c2a2fc96f3b9f8220b62d44cfdf5350109ddf4da7a2006a21aa04c5124450118a1445be25c112c1bac9ddddb60054500d8448bbcb162096a062092290a0a5ed4d106c591c8ae3f1fcde2c05c5d6a6228090e63704c1426dbf042c10d240480321cd6f6f77bb04918a828820bab54b97208a2222dcb62dc22e11114174db52d0086cb60b54a4e87677090860a98ddad6008b177729ef2e042c90c0250d8484a413c442319adf1bef0311052cde3511c482eb8558bebb40a058128a248075a136797e5f7e372188144590fcb6451b02c8b744b0d594bd37040541b12cdb960a2a412cc4f2ed3505442c908a2a010b25ed7cdbee097ba772ba132842b1262852912e00b12da94a4c22685b6a3a40a16c4b00b4d4050211620dae0922b421da81480010bbe4e7f72e542c05445542b50b11924df9ee0588082c400301685b2a81c8db4d400505c52cd94409142d40724be466bf27880596a5f98e772aa02d40bb2a412c546ca8963fbf3b144202a8205000db924c2a08b6b84b15000e10b1c016442fa5ba038596a5a202880b25ff7c683d1fa2939bcaf71743140b450190a05822da12b14d)) (B (B (W 0xfebd7760a9f6008914115b02dab69ffffc035145444144a9059ac9be4cf624721354b4dd44402d100dd16da23211e5babb50eb408825a2b610a9d27dfefdc9f9f78120964cd016620196080a6da154634f8aca0d8548ddcdefd78922144b4310b176dca922000c9e1b6081658102d83af9fdf92644742411b16e42218a14816059aa12ca950ec57a0ac2a56c02868880020596406c5dc840220089e4547b22122545254151dbf6fbfc444b228a584a2012cdeff7eb7f7ee8e3fb0080c76c4d29196081b2b4fff3b34f45f6ef4f100b912d04b1240555b1516543554d021144b16d54408874248850a392a29ade13b0ce6f69028a6d737752502c8962a9c812a08809a84845b440456f512f21363ab0110aa88ab62c5554d804ec9688442211e9bded5211450921d7ddbba1d880085f628735d1ebffbe535155c05ff74e2a028aa58a220a22368810e9050281b481128ab6910075a8a7686befdd5b0088650b05d1adbb698a0882625d68502217d2be7529a822a2a26e0b6e14be5b12012dde64432dd16d53ec0d412d10b4ad97dcde6d8a28a028d0063620adddfbb66eaaa800a858b68017b729686b6db077be5341104d962a882212d5f62c0962fb4e97ae6ca808802d44a8822002294a8a42b4d3bd8508620bb0400ada96a6a0b68508197bdf2182a9def7eede25aa36d40622412d0116cabee777b710a10a80d86e8108c4) (W 0x9678efc042e80e2cd9250444aa6e7b0f2c147213e48e27d4ef43eb1acac2d6f3a9df87524e9e3cbf1f8a14954431c91380880d251320a6a853ee298cc9338c539e84fcf9f9dfa97c878825028a6d4b102c5ba7002054a4b7a508224151f4d20bb0002c014b02ca02c1a449104b0f8496246212c52424f9fb060869da13b47c0f91805808029182ee108110690a62815888384ba54dcbd91d60815812b144b2499ecacff76e298010e99626888d02801009b194272231dafb96080255524493d2bb1b2a51c437410142a48104354bf2ee96fcf7f950118aa588686b421404ad8dea10119028c1e9db6da8e6f7fb7c8288808a35db12c552442d1411b46d81587ecf6f4344c55291809a255410c3f4a4824876db4e44406cbd0491a237f6de0196128858438404c1b644500492c005bbebfcd29e04f2fb440144b56d405421020b9450c8047777a0baefe73b1404c5b6a50262a549764a2704446cb650802a42488a281339f5907c939b809022a05897f41250d19513b1550495cac62e812096604910cbef4404db1210ddd2ef3d10885090db589c2016aab4046d958aca7b0f9910a10cd17a28409548432c403453f4445214b5ee53f13d55797bfff3897c7efe87441105165ab74ba54e40457d934bd1fbaffffc7b0860598a8a9020625b2242802d81d812c012c412d096864811105b12b0059628d4db508cbb7b8248a42112)) (W 0xa62835ab7f5f2eff93b850d44d4b6f59e9e26a22a42d12252458a288258b6251f8a125211c5128a888a2d4b41b1004bd46e69434415cb428a2816a0588248112d4db7144955500505416cdb962a0aa2580a8a44a5690a0258aa36a4f9d916229059489b225a72ba4d1351b12c05116c5b5204918296068a85225189bb0db104406cc99e74a1881d228844e9b27c6f53114d3a2928168258422c41ba744b054500b12d9008a85b7a8baab685228580a5584edca9efed364911412ccb42145b8a82a0d81602da168a44c66dbb14050144ec6d5b086a0bc4025d88e4dd25b56d0a0ae8b650914cbcb74d502c81d8e21280589628aa96641ba2c266f1268a963c5401c41622115191dd12516117882dccb7a196f27d27caf7e5bb3b5540b1042db5690241c59622aa64d350acdb04b1848082aadbb6402c290a0ab73551dd262a8adc9610ad7b277787a06d21ea92daf01d0a6a4b1437f1e17b0f4500805882ea75f34bd94075c174db100d94a51394502cd4a649549d4feffb9e82a204441115db42bb54842205552c01a2dab644b9b49d2a2880d8b641aaa0a2028a54bb2d15545be24e53506d4b8a2877dc36516c14104b2202b78512d277dba5a0d848502c098a1411374dd452e1bb4d40635b0a4891008980bef6de9722f242e9b1773a4514a1ed4210a95d28ba30c4be4d01004ba2772720124420146903a4a2a8a82d5b1a))) (B (B (B (W 0x3b1062a180f2026b2f89aa8428008216dbdb42db2d558896b207709676b9878a1044740116c859cc374484ca9a88108212116953dea1b0a67a8860ed8150d293f938bf874884824b4b28d09b3fbfdff7a502a8d802d552ddbe00cb274aa9a800f0f3baf0a937df0365a105dae8f7f97c0aa210105b6c8a8208f0b6b604b5854e50a940348158887512b0dea7a78840a2925a49a592c93725e67f9f0822a8c59680eac5961c28121220b04e221221d613e87d7a8a48fb878058134459f3bfdf29e8ee034000884f840044e41e803411c012eddc2988ba044bb09086b928008268a84faa5374fffb0ff1f9039168980e6d3e945227a04211952da58a5c0a28481492778718f3f7eb1ed387cf4f405322c00445eccc124b34205c62f8bd440b2d51a9427aa7beefeff9f7fffb9f282a965424a2161a01489114717a9760df5367212002962e1009806d119bd0a98a88d8f3172a004ad9b32d5b82000b910696048952532758b2bdbf1e8ad49b845200c4b2109b0282ba055822d604b51077cf77a77a2fd496041105da02299cde1311b4140d9148882d4a7a7e07c81fad37743e4550092a966d09a28408624941b5ad030b04144bb1a61c28b61440aca396dc41d1d7242a5211b14578bf2d15414b30e5361100e1b254d96dd500dbea0ec0020960360d04324efb0891a8b8bb8e77ef29025a97a5a720aa024ab7956e0922d25403) (W 0xa5d40011fb5ea84d9488b644b525a296e8fbfcf34310e1bac5fceb3fdd40a4a18016eb1004d6404800b1ad04208844a2102112a5dd0e91ef6e25281214a19bba5d6a4911915b4c43912213bbf7ba9b4e040150a88508119a202a9022454444eb2d8589dd5d1a805813a220542545117971bf0e05512c45112422010b8434105816589a76021608698834514afbbd1b62a16249444e7ab74311b0050a2d94a24a84cb377fdf02b16c2c00b0b82102891262ba09248825100b01b0b436416b27d109887609e9fc000b84b4f3f9018a2d41d01602122c2bdda68048100b0bb1dd21020b8434448c1353f7fcbe3b0145d1d03ba004882690483a41690b6922939b9ebf9f9f20028434c096446bfe364110db52442458da4e542a457abcdf691f484442840290da244488509a60a1d824118105924d22262952ce06a2e3eeb9fffcfbb62c4541458aa4971040cb964000db56d9884a14b040a8281688dd6ca00a15455517586ab76d722f050504b1252260db920296b2e914144bd02d144b26451d7e6f03fb916f9a4fb4e8b65b0aa24811154044ca0608774239010bb17d02f1c92958cfef6549054405084252844a9c7c7ea1046c0e04d2768890fdda9bd2544585228a6d4d11c0dc066034a97d7f772908a21100b1f52e454125a5f7f63642514114de022110b2ffb64411012cb085d681761622bae6f744e936412c41b1e0b2)) (W 0xa80205d5b84d0a22282842242a890ab5a63b09683e11ebed6d8910bb4d6e7b826531dfdd040b514f923b145310a968698a4a5928168a2082882d54acb726448a882241eb5e3a1f60090ab493dfc97d9f2230513537f9f7ee50118a75ef3d45453480620bb1395210b100b02d50b124208a04425144545920167262f7b26d818865a92522140980740b7f7ec0c23a29a80405a85a9668d750897081d87ef17c0788255c13402c5e8a9262dfa1404b108168dcb1dd6caaf3df27f2bb3b41a52aa28aad9b740324224d5145082aca2c90488a02254521d2ec6d52d90fb1de7b17320d40458aa8b274d90810b16ca98058962a085a42d19b25545104051122b6592a2802a337d1a54b144bcb2551846aa1a697ee1401118a10006c630b514b690311d0b6a5b11b0824448258126c095ada7bcc6fba01b7502c9f2ec4b68448f44ed04289a82d41d1e6f77b88a5f7c0122d29498ef77b8a2a96a28a144402961451b1a44d41500404b1ad6ccbb62c44a858089650e3764905d06c89dc920aa89aa550f506a25b54d9a6d3a620882d15549162a9740d416ca92812d1ba44b42d5d2a88625b28882528f8516d63a55baa80a2d4b6d1ea166ad325220a205299bab7256023001261122d348288d86e038aa24d9f440b8d20ca6ec3f00935f7bf2f519b006ab3a5440450b3b086622544dfe7df50d13696520a103b9fffa1f8df9d8012be)) (B (B (W 0x4111510ab76c0d851252044420a4a19d2ea128162296000412412c4587488025281249513109e3f6c0b2ff3ebf847502d812144400e52d51bb6c2c211248444420b5432c2551256aff6e201048a408109a9e9744becff7b8633e14154511145b20452da9a2f2d2a7bb50f46e2920d63541408aa0be748b97d40958160a08b1104d8785c6fb4e60dc3bdf1340204844c0124d80054281a84ddb431065a14044b22112e17ac2e57b9b04acac747a2202ca026b205182aa4d43b1f31df77d2252148a8da4227ce7f31305a18a24a26229ef020e825822d144a25374bba5f536140111584804960f910869074224c112488f278e27e6f3df03b02c01ba5144b1b777c800218a206281404291209784289694249010c9e4b8ef03812408164ab354544922169610f3143dee81da909f4f04d5b579ec49d02f3dbf8708d80221a1a1d33b81a8d6fdfb14110220b6140541406c1b5091b2db0b91bde4bde3edb6908a545401c4449108d8962016582055a4212aa1a85254d56da2129954542bd3436488c03bdf21f2047d7eef0309964449a33589dff70444a209686c09d6e6430442a481462800b4ad1b80b63554ef3640e4042227ca93e23be07a7f1f086987dc8728aa6d29a226eade10dd9e4f10710880b604dad24b6d08c87da0f2f3edd2fcb40f910048032948411a8a4a8254104bc512c05244d9d640532c4c727e5f6aaaa8ec) (W 0x10079c90090274ad05848912896088d606301a80354a40a1245546c0b0511510111b0a5745b226cba6edbd203a14d512c910a622351240296100b15155b1aaa4815001b14450a8a2515543469b72d50101162295ad26d29a2a858520051b12d406c2c44042d5127ff2c5908624b5205445422f79db0bb4b10292a4d24b2f3df6e97100b5524081a118a00652142b004095a6adbb68118223480222241154b12912896a0b62611c9f71444c26b9b000b1128361628b608857ab724aa37dd298a10c994643a7c87485511d8255545ad0420b6258a5c2f5453d5a1ddf7bdf7ef4d01440a87d82042b040a854db04092a60a5b700118aedae0902ba05a25b80856a23d546efa07727be77ef52c0521101c5b6a500da96441105f4b6042d61db44e142ae7cdbdd6d4ba2a82852a408a20db1adfb62a980586f0780a05052dd16c004d8a2a6cadd7ca2a868ede57b4f990e41)) (W 0xc387fdf7005b82104824044f289b4f908d3b74bf1344042e91808000686b2a0a0868432eee6d729f9f1fa04214d0d604116abb045195a86d1d298de7eb3fff871f8a4a6d3f018188963851449e3fe5fdfff8ff8ef900047a21d2edfef3278a22dea5a004c512415b824ac4d27a4b5820c4c3f7a906d5a9ff76e8fcfe3e154110db9602284817082414298a80d89622a06559d221521029525110b46da928da928aa8b644b55029b7a988801021d640ef5e822888055a3a547abb6f3abd071254b1242245406ccb52b41488aedb2641b1043996541404d06e4b4144816bb750100becbbd8a600bb60ca0d86a8e9a1e5bb3b015b60a14d5195a202a82c44a2965477039510454b8a16a74320dedeefdd4c686b87efbdf74e408aa858a8226d0828b6041444deb6d8922620c8d5f92db604402c84489049440bf5f9bd2d292016629ba80a145b28b66e0ada02b0255149bd1def140121aa1444a250bb5d1ba0d8d694edefa69c28dfbd1b2a962082da3a96a2a5d04d89eaf0dd0d10005b8874dcd912c4265a1351446e5ba85025dfeb4e55de09046209a82536018aa06edb160802d8d66d5b878a34a242059188680b2ce5b659ef1d0052b07622a2daf6f965a1121b2ad914819bdee4f97c3e41598a88a228a5874ea4cfffb7a11a149b4d14c012bbf9fb1090eb3628108a8804b135951b602988402e0944f0db0294eee40bbdde)))) (B (B (B (B (W 0x146827a9820891e6bba7a01292fa3e7588851a2162a108c536b4100122166259031b116d59286a4be549ddc9f313d412e990bfef54391f8a8ddaf32120b62ded50a5a648f605a062a92982480105751b4b51cd6fbfdf07a018489010aa4435d91e584c443a4454860875b2f281acef074a62fef5fff99f2896822236104228dfbfdfdf7faa480f5400a1a8ce2ea128825abb001491b0c9a789d6a16d49408362db5206a8a20a68efd842910822d166775f4827dd544b6d9def9d0a80a515a9a2f90516a258a2c6464b8aedf6f7815fff4ffc40a4a09c801e2094c4f987fafefffb9f8844442c1150952ddb1a60a1480551b16ddb4051b5914455914002d842442da94b4184e8a4a08048512d5db624c4121545652136826e9271da2540b154115304c92e4b5414406c29a04ab269aacbf2016889a22f607eba9b444bf226c402b0ce25aa02adf72e514d825842c096ad290aa03c50d06bdccf3741b4930940202142d2f9fca4081191207a4944a47c9cf24d7693d7c9be9f0c7f7f8044882828ef660188428a141441b4d4a8a0d8f3dd2ed9a50720b6d03d1400a103a20824886549c4429aee2d91b706621b4444229222917643844820449adf3a518abeeffd4da10662ebfcd4efafff2102c516a80a45484541845d3b49408062d154e9522a3d14d0b6d81d8822dcb6b1442c550022449a8aa028b6444554db52540405105b) (W 0x8097504dc07d0facdb2e0d4560834254a156008d0c55944ab63bdf0be1926d9b8a0208a536146443988588dcf97649105b02c0002902365289b2e74304a05802589650f3fb448516c8d8f9fcbb2f004076a83691808aa8448a5010955ad2bd257b8885885eea1d485195aaf012d69850ece9def7db44542c0120b4a55244357b281409624b5409428814e54488006c6c81256adb006c011608258a50a48a4cecdec012a4aa30b99b204edfed04a1a5ba1018cfa77c273f508592d0a0ba34980560eb00bd3b0480b775a1680b4420d2761bdea728c5cf2788445e42832815e16e4ba25051f9763e407dfef3036b20b054114ae6ef076005089568a74875fefbf30f84406c098265099444e4f3f7f38102c000c0c6b605aac012c45d4305f5920f84c612541ba0c0db4614df810aa290c36d11f5409eff7e0196da0760e5cf4f14501291dff71ea0410dc45614bb7b4c0f50810af60e501df224e00008250214a18196742aa860a9a82202a121a02c51bb50dc166009f0cbf3f9cfa7ead082d77b87082016beb714105b88106a6ddc2f11d1d6bd0d0084722a8014e5a54b040c1114db02c4b20512118a34d5086a50f4e22c5c22a0e296a5a2aa2116225c3711f63e7f1f0a910810b590b4ee295f2253508458a2b8698aa096d985204249ba4dd0def9f321e2769f80cd215220b09ebf811441b14b0758608306c44284a0c6bb73)) (W 0x5110dd005b28444f7c3e9f72bed3162f4488aa89f0e9fef7f99038df9b8202451465bb25c82d0d0544dd12ad29a2024bd05ea2e0d76d20222add0b657b0222964e399fbf4f10c416581288250962492096aa0cb1412ce5b64024802d0d556c04b140aa223226be4b4215c18d062c85f81d80468fe7d3a124bc25506fd24315a9723b014b2094a225a1508b1091ef242a314e4f2e5089080db40328c0424bda7ebefb9ea02a4bec773e11c44291606943a400b6960450d2447b0142bea192def1dec986620397df1311086c13b036046c8114096f50dcef7b80eaeefb0301891008c525244087ef9ea8f4bf9e2811f90462a1088a6d1b05244a2881ba7bbe815024114b20b62694fc7ea0e527a8004bb7fcf3bffe1384226582580a0012b191264d8a0008696ab6854810d204a18486dd0916d2f49ea81440b12e41b46d09da752f01c41222c1d2bd5908d8b60802b62d412cde091612b20eedfc04b52e546d8c27dfef1d4800456f42c9f7008958d2040891403a14b5756df2134894a64e3c1f20a41b782762a12052402c440012c4d26d006dac4b43659da0a209154d6e5214b06e7ef740bb14c042242042a45d4b03547e49a2f1bb97508c3df9cfff402c440a022acb96000b043c36d240ca4652d174778a80d89666970062d902a1928a52a603c51280b066493639890a45a5caad01f01a6a721f8a20d43e05e57e3f81d0)) (B (B (W 0xb8d0062a1bb2103d114b4be3fb0540224d81a08690042033501ca671f8814d4b62c689d28dddaf550eff7102c0b4410eb541e410b25034005c4bfbff7fd0960032ad540b8d7f554dfdf3f45090eb538863f8160dda890ae0279008008088004004a30f9240202026122720a2eef27c094f2094b44e4e410ddf7251111550f9fa5063eff7feadf870062289150dc03b1514f542048fc217afe1465a07afc43fb004010a93b0491484aa708d70e1488daf5fd077022841221814012488220964c44949a00b92c15d7878082442dc1e621babfffdfff13c096c0112310022816ca06e543046c8962bb9480409044e5294c7e874844c01697a59b4a410492da1e4a1429a2baa4a804a0b285d61490082044022c4404e1b681124894b8efa6a88ff91031091608886e4b44115ad2d43618bbd54304a806130800b5a4c3ef075ff6f77c723e14f2e3f90f111a9fc88432de50aae898fcebff7e0242497b7e285f8280771d28a09adf5fff9f00d654d5f23fffcfcf074ab1105b1044a28f0001532401b5ed3e0168a808b19122884415e94250155b20aad8928a2080765ba2dc92882088ba75db04b64d9b2012942d96341514115e96655b524505d4050adaf5654b05444b209fef50c89d2208818085588875a8754f81edcfdf4b450660e353fced5d709bb63b4505416ca9a008946dc1972e54a428a26e49446ea9a4dd14406c0b45) (W 0x6221428434102d4b904da825e9dda65417002240cb12d8846a49774d9a28204412253d0181f5b0940fd8f3f70d45a874248010e900ad212788ad2728d0f67dfe9e80b209100511f69daa2020dd40b1606feb68ed1d08d837006d4a95b675825816f77b25b0a5fcf74da0144b44112dacdd10a1502501c452448275941081253b90483edfa11d20e2b6dd44916820882d41b1f1bb2e548422a9280aa008d5d28548b5db962a02ba24411154c5b625884444828a2d50915aba344d00b12d511114e1b632dd42c096a0a2f0168adbe434404803e94028bdbb0d010515cbb625880502b78d14545b72092c34d0e92608625b8248c0d24045228a108622c4f69ba84e9b266071b14941242adf54dfdd09628144695a4fdf3b100bb014b44db00edfa1c47def4e1089d210b00542d2770a7ba780267727809834148dbcd4846e2016a29d20168ad0d2400868a8447ca75384597e9f4f90fe5fb304c002b0e5da3d9fcfa72a22088aa068e96da6098474b750f8b25109d1e6069404412c6b3a4477a288daa52ae7271551012cc4dd2554a2b64b01814451912052515b9a829a3651b0a5a2087cab6e889bf2dd0452b0c6498748514b487a2720c096862026b443a51adf7713b1d01b0824b010c8b789031aa540d8e7cfcf0f0496929f1f80483400bde7772a7f20fffcfb1b4a1108379d2262238208c44682a02d44370980b66db1a1ea)) (W 0x6cf90e4541110d0591889626520140b12d4b6c724b2f45146e2982d6b84d05555c687cdb25f13becdda162a9082236960a022011e9022c05112a35548000d66d899e80a2dd8920165827012ceb44c0daf37b7793446c018958204420b3549bda5d204034b4a68452f8bdf7022194c2ef7c1a8aa2dcd62597ee7ff7854a010b148922dd024b50248a74898a100b45111a298a88a8d896a5178a22c0d9962d15416c89a8a2aaa58aaa4244c5162212a903054da9e77f6f178825a21a5ba29a8814d5eff97d0762a148b6ed6e9a046c4110cb168212cb962a0a628128962a71bb2d1d888d04b1042245507469a80855a532de6d82b6445e8af21295ef74531444b12d805042910e0442049136d5505609844888f4f8098d7c1310a82d3554aa3b10dc6e008aa8b6a628822e45d13504f9965fa2209a9a4fe603b485a068278058ef1baaf91e82a20d450311898834ee60a895fcfdbe53502050aaa6dcdebbf30122443a402a32d20b501588ec1ead2fdf404b811029a6dbe7bba12a4188402c699b10116cdb483689a2022a4b844d884eddffde29f3e70355a96ccf77371445682480dc964e1104e0b62550eba66c42240800b526801e7a0f1b7e0fe500a19a885062ab44eb4ed0cac47780224e17f7f9532012b49e08edf9e6cf0742868825aad955cfeffc7c825abe072213d1fcf3fb4ef5dda9800216b7501126e513f57c6fb2))) (B (B (B (W 0x699b0852fcf92605b4d89b9f808d0080d8b66d89702445d412a681105502b534040458201048db40a248288ebd3b5553258a4002a2ba9076df01d8468b3bd5beef2188350444b487baeffdc1c600dd04b1f45400b96debde1f30408a96a652a91211129d000458ef9b7b9f4f6202500114013612ac49a5bb852282b66da168afa1405b886ce703904874206e889098eff93d0114dbb625106c21b9c1f458aa068832010100287da811825822686b5f028a2d11145b8a88353f15a0d8d6f900248890d121524214b0adb13b5089cd2788d8e64384144195ad6d25e142058a05426af3c9f9501508b4e5e3f910bf4f94d8f9fd7e800080d812416c294fd57768c42ef0ed214f5479727f00b644406c4b44116d3515b56e0a608125446c9bccf7a6a88a6a139fbefb4f14e50db0106c0148749146c4bd7b5d4f7fff8758a0019050401291a882ba5b92282a428488806d0b2c10089106321054770c447dbf3b2116221429aa34de21e29d4e50d496a0f576131008a4cd0600db4284828d8dddc3f74e2a083cfc36351d8a0010db12046c2112b484a8b444a52677370d046c0b110a44bd616da042d4becd07ccbe37502c811e1ccf7727c24b131048c08580c04d19dc949f80b029839bf6f7a1fa3df1f99ec28d04a40b110fdf7b2788101114f577022242de71ff104bfbef0326ed77a04aa80201a24b044bf47a7a3e7f9fa0c092) (W 0xdd13242868db668a6801882e753711900058021622414bdb2c4b11448844512eedb6a4722f05d8429c4fde7b8a0042d0b674892088886d5b08624b412d45dddb4d450b44c4f3db860a912882625b8a020a10b06d9bcd1620b614a4a89b404b90db02b11444ba5084487b3b2958777703cb7753902a1480d0864824a8a020b76d09d8b6a56a1d022a42b474db80e8027409e854794f0f5455941a02825842d016e2b621dad26581061aa04834bfa7025aea6229820258aa7b3fff9e0828c176095822a8de507788e67b7e3e104bb144d4f2fbf981880c2430442c114b0eb0448002412cc1d62e104b5d1201c5426c13eec6240016489ba29b2428e536f9be0021d24088850815a25385ba7727937e37a1444414291a8a25a8a4220104b4dbe63bf6fc251111b55b9ba236ed4384aac90758a008a2461395a8c1560291d87ca7e3f92e94082837757ef7cfefe71ba0a22922dc52412c4189dc2d11f52d549a0a22da1235df1d220e4491527a3edf9ba2088aa55a60236c97f629682314db402528143144004ae80834c225100b75c349604bef85802d11542de5a6a99e364409b594493e14b004f696e7cfef4020908644eafd7e0f8474f37b88a8280a82ccb605aa62a10869db50d116ef09a0c4f9d91211516ab7401d1345105016b6fffe777edff78120b65084208890e6b310db4e90a2c85f01acb71441112a641b20440d60)) (W 0xc5d92668617189a24ceeed4d54a12228026b1375d73daaea74c2843a492a2a0028b66d5b0201459782a81622bb4d13d05a1211a2a576a335c1b2bf2116aaba65a052fededb5054545b2a20288aea9d4f82ef0d855204f036e0f5941cafdf7f28e480298f83f9fd7b4f826249452a28a228eab62d812a0148c442214142042a9676024348414800b6006d69602128021b693214556ca9088abbb404a2b6a520426d02128980b28508244a1b085492a0964c778a88b610292aa99dea3d21022c81866ec276878a94dd0116dafcee06d85a3a9fcf278a144145a85cba840891288aea96a688a0b62d10c4b62588c4f2b4bb015a72bb93228af0b61041ac0bb02d7c5301b1106b289640ca9bdf1d28882544efd47a4b6826f7f44e01a1014110141421fa8ce72477972d54a9f26e77c0448804582a2215046c0bb104502deb85aab9399dda2602168a886adb4250b9ad09aae802c49608220a14ed76ed164a99f24e0490a05852d92e4104447bdd406c717ef744242a62a920a225554441b36c54d8bd44494444880542000baca17580b513112251da713e51c2b8df07d888baf73a109ba24c5305c11204115803211280b684588826098072c9de6212b8d406683d4035ac97b27bf2819614d17d433e3f114487e8dd6d02b6a52a0a2211c416880558a0840211145ba24ddb36149b0988806d01b626826209aa25db40480da913aa)) (B (W 0x22298a84082a6b800500624be5de8522f242adfbba37406888502c692202450ad3d410e9dc0e148125280514dbca124811112255d1042102b02d6d8a8a04448a2896a0f805be6d2f15551a20c19230c6bd1708b6e06edb44eda14844c0b66d449da4a23c09c4124110db165a026c215a9bdcdd54aa24088aad211214c24b97502c454409eed36d2962f9fb07622102248a6d88e69bef107548eff9fb9b0648112c2cd4b73d10d0b6543ac6044485aad63d3f7fa94404c1b66c21d6f9448081f29610219282d812082445144b82c5a5d84087ba3b60c834f9408ac4521b8af27a3c9f9fa83cc0121f6289961e58a0343f7ff3fb1e584acae60309020828eb10101255309fdf0005084b174a41912e01150962abc51288b8d47bdfd8a9780c904877fef73b1029be03aa14aeef13110b2d2500204307b0f33f9f4c043e062228681385307fffefffbefe0340c0408493882201aa1011624df7a902582896250410db9604102988749702620bb04491a0588a284b9b882a1622114b52d05aa8a5e97603c49688a0d8961405516c59a2484150b625144b5049a64b6062430962811495fcee6d3a41b1848222bc755baa800042da2ef60615d4eb5031bf692a5a30366d9dee0e844801b1758804b1108958d23605145b826249285211414bee9284580212952e0189aa3454240a700b350111a225b75902aa48de27f6bedb54c0e22d) (W 0xc52d4d10b185289688906e43002c10682b556db704c43608d69b280245d4f221aafdbe0302c5168a0d2a42b14451b12f14f5a2de6e28f9fc10a1806d1bbf3b3d044110db6253040115a8de34db0215144b0a5abca94e0ad66920c4be4daa08925daa25148988a05a162add2f54dd44c56e806d54920a8885082c00310121428486da89164a104b2052444b14f3f9fb4e840262a1a6a2ce77805820513af9f3f7f940418940c45e88f67b3ebf863adf2162f33619622102d110092a886e09253d1022b044e34d94efb86f130015822d90822245d09644ebee042982b690764fdc3b44881445b4c4bd242a990e402413403ab674204442244482a86e02be903721e9f9102c9e0f11221122e0eb1041500ad4b61e1fef7b8258eefe3d05bd5008056c50e1112a412c412c891084a63241244a8ad624e266bff04b80041480449b4c49a7d2812d01898a4ca17e9f7df740c2498885a20901b09919d209d67d0f409100248158020911a84ad914540cb450bdef14fbfd13059588cddded2728e8ffacf33f3f11108a2460eb6c7d1f8050484014dda5a6a227c8cd8efbf3032c41ad7f1f8a0522046aa1e226ba03b1fc1b4af44020bf0758dc7b0262b7cfcff71e60092ca1082112492a2088082294a65d6a4b44ee691c82604b03b1f71006628748df43ec49beef8122d640156209820850b711d27681d802d5428d7bba100980581c))))) (B (B (B (B (B (W 0x406c236d97204488b4bb980a8854429dcfaf7703040269df9a1010428448ca0196c0026d12238996ca27285822dada9d387fdf1709886b3780461cc90ec51c8a79dc7b07120069228040524e406c09a08d2da14860bfa77e27018184480a2281084186160aa22d14c5422cc54db110d4deeeeef989bd8720430b14c442e42dbde5137b0a88de3f1fa089da7eaafc3d546ca3ece0fd4085826c22120d0444483bd9bd135159f689284b7e629fd8efdf6f22604bd012b26f20429489729b0012b4cd757d1f80228488588abc7d0a108262099690ee102192724f1011902812110839e4e90d94404988042d4d046c4bc016aa39db44b4446d3a108a4dd29f1f2201943621492cd1f5fd13115882588258badfbf3f441122422c84584f106809535151e0527e60ed095354042ee527f329793c45cee7dff77ca84450a9da5084608100ba6d4b9543a1a825a8f53621d84250918a2a89dcde1348548984a5d884687b004224517aef89a2800004f24fd4bfdf0f84643fc98720d69efffdfc12054b94082c5445a8224d0a4810546c0b111162a12ce942045475cb52d016a86a6c72b72120ef96a2da0e6c5028524554026c4bd43781886dba976a01bc2505b6ef3b55f41094c64d7d7b20a8d842c412918a2ad25401b1b5549a8adddd0d512c555114a12297ba281d8a05d89600b110a1d850c6bb7bca0db04e8288f9ded3ef7b8712) (W 0xfd0f944a5409912241145b02625b3a459188a520a0655b0a82b26d09c1164c3bc096a0d8855aaa248a68e9346f1aa0d81658a8d9cff71e5a4acd815882e8ceef3d44241aa24aa2622980d81620b6048944be691344ca06d812c47a43debe4f51a42896225a2cd1585240655b22685bf7f9f3df3fdf8488222096ea6e214a10406c4bd12e14012c90a0164b13546d81e825dc3189dfef07588296504b3dc2e7f7f7bd8b2d44280868db368208546e21a244506cf28668af6db7ad01628100b16c09ea92868a080262dbb644104041b72d4095a04811546d692852b02550048a0596946d1358520e1115b1cbf2bddb6d2280144d1110546ccb0245102152b0a5dd9650049160e91241b114c0b634504b0a604d22a2ee7b375131df211ac042a4129df6d26d135450e4b2a5a8a0dc52d0936cc352bbf74214147d29e3de006c01a02ddb96ef26224504b07649044480042c89ee40888448b024c112a521e9e4b72e1405d0b6a5a880e82d1dbe87fa7cbe2f01c5961014a022364105010228b66d4b481510506c6c4b4540b52dd4425f37910e01b114b45040d7ed464855506d8188224270f7b65071c9ed259220a2e4fb2e11502cadbb037befbd0962098a25001037db4628659b8a828a6d2100da962dc1e20db195402c2b8cbb9a7c7e0977f2de3b144a0002dab2d8406c0102624b8814018d2d51848a54daa6224ad4da04aa5a)) (W 0x9b4ab2db9e20524440b18468a96db7042a40881434d29d204528446c21d2935451a5032403a148216cbb8916aa64424a14ee1385fb7dbe8732f23dbf10d4c6b2a5a8502c4082629dcf27223f1011db422c44880404699a08b62588058a85489b7cf6e77b284aa2549058a2930a122dd129807d934491a2812082ae49377842016d0bb4045a3a15910810a262b397a012b4134188622168ddcaf664226a8bbd778a880f9f44402c51425bb60b01dd6d14112d5195bf2605d5120435b6456bd3a2ffd7266ffe6e40a200a8d8b60622155d8200dbd8cf1f48141155b70608b650dbe5cfbfefd23600c4b60841104544f65eba8d341062290a52d68448c4120a16a04aa409ca9029886d14091a7b9f2252f99e0fc012091533bef3f9f30b04b16ca9a06d2920048ad6c09fcf0742a8b090630f11b16ba052834ac9fef9fc6ece7702688a62491481624b8228b605081509a4228004b1a45b88058890a68a90ee92800ab92d10249626482c8922dff97488806d1b9082089184a2edf734b039052ca42f51820aaa4b14a10a28e6543dd4f3f7ae743ee9ebbf2f440258606bd209a8ac89090484282882e22f092a1620162210d2367cb713140bb154271021d61d02b6244a723e50517ea8bfcfcf872211010b84b41b3f44a20994adff4e412c010b84b409582051dafdbe5d88858a402a7aa72988587a21f2dddbdd2e41b144c442a8)) (B (B (W 0x448a58da268022d02112b0244124454499104b40b10444bb2c2182ba2d15511011455d77a912144b80b6d04d643e9f72fe5ddbe9251545d492e443a42280880258dc6d2302b666dbb62451910aa26d4954b55400844140764b971eaa9fbf443ff19b74a848144b002c01b12db47f09528988cd402081164a45d17b533bdffd364024a825512dd5f4f5109462a9f5a5e8fb76491150b56d0904b185588a802551f7ad6da25a1a80a005a8582096b53be5696302625bea9d54442e4150b57593be4f41508108efbd4035f9fd8996dfbf4d044288daf70d94f377a84084f7fcfdfe1e888a10446d5b880dd32ea5ea014209453ab850f7e73f4511a00860a158b6448488858296ac2162898270cb52016d6c84962802dad61793aac26d77b78104112120b6a57add0299828a024899aab70522ea9610bde95e8028281284c6d210893405416c0b45a2248120105b0cb4f650021105950e84d853f9907ddff77bf0eca190f750767e8050a4090ab054886ec13629a23680d8888522a058a2712f140b955f9b520354c4420525dd524459197d4d10c45020b60424585204d125d13b4480d862ea4e4451a51a28b6d4444bedff04abffef53002c90a058a23455dc7bd942c01222968810099650099f74db0d22104b0021905e6081b909110b844002d4d288bd07122189201a2a762f06f2ef2196f6e70381b2357cef812522e55e60a6) (W 0xdd0036b04e94df1d9a50f7d4cfa7779b80259494167996167dbe0d04b0400222b625110b114b91a648f2ee741788256a0991a02514e3ce77e2e703c11284229086224500b1455bb704105bb475a10a7782d6de3610d22488d85c281b0a1b0a2dddbdbd77bb1b0860a91c002902b65484d250ba4393ee1a5848d7b3054211096201967609962044200d11226259226209c542d5d66d1b5855492016220db114b87513a7b7f7de1aa000a40c2420625b12546c09806d21628922405b20b64a9b2802b485aa34445dc2c4dd1d8a54694b6dd27b098205626b28416ab50b91a02d819004166243b7efbb43406589a46ab67ba0aa1275eac3cf6f275004e416d22e8285229004b4055ab2eb5e20451110db12496ff21da0045a05a4a04780224442375d200a22016d49b090a68752397bdfdf2f453e5002443494aa20d896205d72df6980685508280b912e210815a92aa1fa286fdd3550828502414324c1b2df3b40149018cdef40b1d5fd4e95fc0ee4c9fb508212a9bc101145402408625bba6d00e904aefeb77c2288ada0207a0b41c1de9a8a088a14d0745b80650380a6bb00916e72f79d28008a2d012102b1b409882d11c49622600b8484a4db04b1004bb03490488889f710313ddfbb81ff1d6229222260db12c4028984980e11d3bb6b3e10c0b60db602b1d9445104a4db524424281648db149006327177f30158b654c012)) (W 0x82403721414fb0dedd05aa0edf97fdde292288a88828f242d15df86eb14baa281500b1252228b605205cbb150b15a9b84d4505c1b648ee5215eee4dd4dd10da4a2294091c09b31bfdf539482a2808aa5a282a06d91dc25b74b360114c9cdd8f37b02aaa82882926edbb2402001f31d28a16052d0e4f7f97cef0405d0b62dc40211bb44396e4241cb522453b6a125a6ec81d8f63d1f2ada92a14cdeef7b20143a5245c0e26e018275a1ce77e7cff70e018e650b90dadf7113052c09282820ddb6a4a234f0df93a06d2edf0696e2d3a68025408a06625ba220201662cd16a0b200e95b2892dd89a288f8f05d32d4be3d140ab1f6e4fb7c4f002c78fbde1e8aa280b65040fad6a60d45507befdff9c05205c1b2255155696b29b6641a5a00d5da9280ad884a11a8c506a8d802156e352ed4f55094e53b546976be773e00d416a0620bb1de50a5eebd3d5433bddfbb09c492088282a882a09c2544e092bb04d43a92f9862282f5da744b5576cb12b14d4405a010b48eb8df52ee10110ed14d2520fe0340249a56ff03a108e97efde72fe56d20228aa065dd466ca2208280d4bb65090ab74088d8da340121114b148922a900168a068065492958cfa7b1db420196c0d283884aa22f0d2492004488f4cee75304bdd1641244e4ba25e7bbcf072040d099f0960fd49c3f90806d0b82b60451a56b67ff4005500682cd6e40efeaebc012))) (B (B (B (W 0xca1411512c34886a8114549122880841b010a9a000a40fde9d126d1f4877b7355404368aa2c82d1091dbf7422c4451f42dbf041b8922e57b6a7edb0015d245055496a8402c45487b7f5b600908d61111c296df0b04582a22112d29dcfe6e5315c40650db1660dd968aa2168a25d816a2b78916e30e10284bf2fbbe0fb155fb10a128968a820891c8b44b45415d1244022a5dea36440cd93bade96e8085a2598a1220cc76f39da80822442a6d635f4a6dc3f7a50a520e74101df7f77bfe09e8f1affffa9f200889164951416d05b6d43bdf4491226ae968fe9fff09824e42b504882d5b7eef802912894445155b2a5210848620525104546e4bbac94445aa008a2dd417d31450b16e9b200228b66d4b6e3d5414d496b2257b53506c09882d4b202044ba049122cad234154550b11454945b08d8162fd5b62102b1a5802d11d4d65d4200c4b62d1401da52544b51edce7703c51241449076e912416dbd5394dda138dfbb4b14a180a86adb16a0d84204826221b6596c6f8180d8b61021882d6b2f054082a5d73651c9e743542c04d12d04d185da7c0a02b6c55b28eebd2702f06d8116daa60816282084d2a9f7e6bb37114be9fc0300011ca24aa20200420f1021447a897d020c2c892a8810128512a14941145b12105b928a80b625098d8a00446843895812814420d664878ff39d10e0b62e259d0410db92444104e1bb2514) (W 0x2201c596040209842489089192bdd214b4d8c0424d440bd9de10f9f944b50efb607e3f1f2042a4084588448804d5b2aab4f748270262db96a02d412c10d61021a14635e59e0ad1d3438448222a893b24d1f30152539c0416eab8432c016dbdcf7f7f7e3e0144a025db8580581728168825a2a6f34db90484347da7f3f9fc00452a88402c4091020285656912c046b30542b02c01222c14a1dd03445828423b455b3e1f0ab68d36df178a20625b82882d10482212224412c5f0ddbd019640608988db81c0121137c1c212cff70ec41262a1669a544d024b1188254a7c1b220591742a2055379e0f9182483a55359ef8fb4486e8fbe0c9eff38104b024a2be2611258a10b1a408da298878c3774f448908c1922268a7806ef80e2c4468b53905f2ad4e3f3fdf9b580f15a08ed62c25022879b7b7ed44f9efdfdf2611c412b450bcedd6892808d8baa50a60210221d2f626116cc13bbf0441a048e5fe4ea108b111c4fd258013a5373f3f512015111a500241028881588225051120b6d846f8f69eea4d1048442ad7d44d8000a10310224412114b7969ee9dc22d11c496081122819d86463a412c943451c5ee443189cf07938efb44956adff7000b905893280b116249b044b17187d81375be070211222927080912c22cf675ce87485104b82c24216209b545b450b4ee713a44e9b29440b16e9fa48fe7034b44a2750aa825d052)) (W 0x41cdb64ebd2728620b2dd84db4b1dfef1350630b1580524440a221d681d87a88446f7e60cd37e50e2c1148012ca94c24220404b15ec8a52968501515eda5a8869af936295822a82920ba11225feafbd0beb30f845822510420caa50a01e1baf7d4541154746b408416b6a50bea1dbc09251294604a7500aa1410b105880809e49212a86c111f7ebf0f91dac4307fe7032c045196df7b20912821d67d201822d8779f3f10d5543eff7c20b0409b5484484184244402b7944084944e55303d7c07a0edc4e41351777e02efef638050030500c9d01a2035056081120a0425c49eca7a0facf7fd7b937ddf092212208a6d0d456b1344b18e9d4c44d17d0f90dbf743d17eff01580096a208bb35042d50beeb09a01255846ae9c06b208029a4ee01a85201b110893685bd070249c96852f353014d807ffe7ec03d7f07360a918222242932bdfb04e1f97d012a2812916ca8b487ef50a5f3f92688488008e577e7c7f51f2a02629d01ca668a5cfa4e41448a2e51ae03d1e69f7f8afcfe811048b4e4130a8a546b08b3df9f7ffe7b08620915116cd99266bd9d8810112242140b516c4d05b14401c4b66d0b042c5b7a02624ba40858020b45b1a5092016a0b674895808886d23aa7521609ddc692a2860bf404fd7c99fcfcfcf4f1408289605628ba58a20a8d8588a82a2224aba6d4b15145124a2a8d84211ba0d4568237477e2f38128)) (B (W 0xb11afb46d4369efa7f20940391100fc163000014220894808c416c9efa12221362a2842ed9200d8b64ec7f77bf6012202014ba24812c50291ea3494109bdb74932220b6253236d9c3f705165a0782d8421140c45edb92b51345ce9f4f208825015251912609206a81962600d7d1d7934444a420963404b02c49000b2c4abb504d60810855b4912e1088055c03b1042c01020911128a2016585a373911bdc3efc4ef03a33ddf401060a1b6ef4d904a6f2024aa4ef51e6029965a22b65028092248c27b43c5f6b74f500201144b503414145bbabb02944023ed9d2814a1d3d31350b17df3f71e0889aa53fbde0d4420e521886d8144144b44b13405450a8874693a0191209684488748104b88056297b413c41222412c09b1504428d28520441a2201b10588e84291285cda6d888458201244402460e996b259ba845820124014886d29f74b1782b6102182b6258888bb1410d092dd4224802d2112b0249028450241422441226ac933414d7a22020b559aa02512d59d9edfdd890848822a6693f9bd40816cbabb00892281405204bf24a14afe3ed5e0d7f9f4de6d128a05220510dbd20522016e69885004aaa2b2054f08624950c5866e03f5dd0d118a5441ed130247d71d8ad09280c2dde6bb3ba1a8588800110d252208d896b6005d9b1010ebd80241db460a8a2d009128bd40244a27aa5209dae2fbee0d50554b1d8808c0) (W 0xa5001620b63590228a8aaa5df22982705d02e1f6f9c6bd21c2fcb67c978aa0582088da56b61a77534500c5924b65b7046b2216f2f4e2de101b108135a6fb1d165af79d82124459888402946c52444b5149a81a0925c82630f0bd9612f3f96fef06b708a0b6f0920ddd4441a51bf8d0ef74f20162214a088244116023115b267980a2680a0a524545c4121100002c9080a5ddd28d5da0aee9848a402a28960822c402b140488a4a37dd5b9a144580d802455b1a80d816822828f04dfc6e63a92d8114815451923b048ad45427be7b272205b570c9a6022041b14400e99626200221d22e012c90a05ada442c41aded402aaa84b0b79e5af9e4bb29c8efde0b94eeeefb102500054d882422502c105b9a8844b4b51d2880d896145040a4a44b2a52440a8804442cb0144468bda1be1d2ad4baefbb744940228aa06d0b450ab6b64d22a2d80215c1a54b0055b105968296a8ae698020b62d4143112988402c500bddee1a880580b62d0988055a374482a5a76fdf0d1115a1764b1454340ddd406bafdfed3d15412c105b820811d20608881089f096762f4b94e46e134488a5748920b64094a25c13144cdf306ef026a25e124488009d365101262244880454d340025888b40b84089176d26dec4284622160eb042d11448a8aed122d895c825abd7b2052d24413b02d9def7c87604b55e99d00aa9fb40db47d43c44022121151f596)))) (B (B (B (B (W 0x43448814697ea1d0d213a20f2a716f124a2458800d204452412d41fe90bfe96581d88613a2db501120447a070240270100d00958222442204501e9fb7d800512548ba5ed10011648512d0d1122611aa2ca1255dadde900818408918402114d9150a44a483b211642a91eca3bfd7e7e0116486daaed3df14d402c010b8150a41d48b02558d37c2041c49600b1a55c42c4f1ee7c209010a14813015b22604ba0585a4324822d216221921d717782ca9aefde53148162690d11221622d926a8acb743241280407630b4deb813607ac99daaf8fb04620bb12611056d4bb054eadd894abd9d40884074db21826d4f800562092c116da154ef4ed0428c7b42e513d1f6e713b450dc49f5d4df87f2fb40282a0904d1257702974c54ef9edaeaf7cffffc81104b005b280910529bcab71d229404967c0910d89a88f4867eef296a01620b04b23b40b63b416da1d6840844d41a5276e3268810df3b40e07b4f9eaffffb0902294324441281401a08a42188445301b1058a2d1f8a14d068d3fbfffe09580862815454699b9f00d22c514020412ca10845d23d51ecbe03d552a4847dcf7e7f7e0052541441b1056adbb60d575fba0f2c118805361b824a105482a07521bcf1de4174627f1f122ce43abfcfe7e70301b06c81b60663e7f32702c8009560290862dbda1dc8d01da8b97b005f5bca9b3f7f8042942142690a62012202ac134505) (W 0x7f1f20961a3251e9f9de77203696002220444212257f6f01a2fd16a2de06e8b7f514516280d6dee321a5fcefffde878225882505a408a0d8b650a42042d4a4f6b44910a1a825d54e1b8a44c0b604515b283651bd37dee9a480d81211b18548006c59803469db14406c4b4441117a0b548bdb844817e77b828258825888ed6521a2964050431def0bb0ee76ef540101620bc4122c408874bd6f9a0202b625d03685f33b514b35ee77278a44441441b125caecde4211db40094851699786e63b51f486a280625baa80ad12fd8e8762dcdf1b222202962856a5c9f6de5236042cb923860825604c807dfece0742906f45f2bdef10658205604951e90ed412d24e10282121d33a504242a6a58896df43e9fcf99d20206297a8200221d2d1eee5f3f353512a2016006203c5424582206adb2220c1928205ec4e6f59a802122c5d09c04284a22c69b45daadb868a045116480097ee3645f6a5ba0988beb477775336102201b12d4d5054c41401b12d05458a824a5468b72402b62d45b5490454eb96de21a06d29aac56d22286a5b825ca0ee701ba058a058025524eaed9dc0be8d0389482892df43a50452111aa8ffd7f2bdef80eef7f97ca0d842842221450021d6507ba162432d01722921840adbe713c99f8a12404b3271f2f7408580ee9b1c28e771fdefef03c49628a0d89608c0db96829a44c00221d2c07aefa620da02eb9e1f)) (W 0x4b010bd1d44b2228964022c40254c2ed02956aaac6f70f24126aa9a0b225a9fcdfe34e41b1542848f710dbe7274544650bb114d06b7a07280d442dbf002c501021450716e77b532550b1859adf9f8a7c3e6070fb1eeff3f7fbf9de4d01115b8208281111c4fab6e048e4422468cbb7dd162aca5b82ba04c1f20b05d06d9f6fbb541441412c5ba2700080642065f7de64bbad81122594a8a481d84811b086ea96004b4dd4a681d802c4b6040a150b3452baa108dfd876535104442282d8d20920d610890400dee26e4b8aa002826d7f5ba0b61411f6a56c7a4324a858a0b608c56ddb8158122112140bb4502002adbd2782624b502c800b55db442c5000ded6c5060ac06d5d0c05d114bfbb43a42d694b8ae9f9f9b621422c11224003ddded8a3e89228968a0d229128a8eb76dc9ba2db1d4a6eef408448a4a8d201b7c016050454421225b4f4fc42b4b910c5b62620944882247a3e1fa82c898190c89fff7d02c89796ca10898190c89fff3e0151df8112a814d900d55219a0dc3bd178e7f7e5f343114a516b3d14f39d0f6cfd7d82584291885a2a6c433179778ad649f9fcfd4e13401114cb1214cb1a2291eeeb9d00d8b2846289a848144b00b46d714b8802da96a48aa29349880d675211000b44c0b64471bb6e890691a0a589ad007415bf90dd0628144ba80a45412cdb3a4082440845587a881049116c29a296a4281251)) (B (B (W 0x12509622daa636f1fd4d2882b6a508dada40a18010897c4360a2f6f9fcf9e70742a0114820dda322976ca70301628105c804e4ad7704f235d929aa8934910e51f9fbf87e9fff1025ca12254a005240cb1248878022a4ea06baee6ea204908a04d24d00a948209d8025684b1101745b25dedebba10050966c00284b0628512694442ca126e2f7bd03502c9928b24b050920a26d8992b77bbe13855b2a0840b185b06e3bdf7b076220404868ea1da09632e5ed94b7f7a6a288ba2d04b9252c340d0150d62ca64e0494ba5f70f38980d617bbcf07a8daed5fff9ffff7436c5100910c918010891262bb4b1a4ae2dd9d804cbdbf89a2da7582582a8808154b810b3676227643b57da8e5273ebfeff313c45214c16f81e881b437b403105b6874214249f6cddfdf0344145b28367282584204b125a86a7177e8de01b60198040469028958430182a49c8862298a8a0abb84b3ee0958a28a0a6e8a106e8d7b4f01246a9b2592a24aedce276871168a408ae67ba0da08080d8414a5773e09a82ca5ee34e5268a808d8d04d104c0962a222211b5b5099af44250221114818d260ada52eaeb26a8698280da86c8b76d08521481940e91e47cece17ba92262017bbf2c147117a878503edf81a510bd042d013976f90ec50215bea9de0742208184220181ba17686b61a9360122515aa748d41e58a25afefbcf1f02da16521021d621422cdf) (W 0xb5512808b9db0d36d02052988c825261129d25445048d0008a00068d6408462bb4e510258225a42c4eede10a1ead20311eb7afefcb610a922808a6d09e8de855820620b4520022c90a0b5ed3614882dc4da2511c412216253c4cfbfbdbb0db10410110b1510946da9be09280151a460b66e68811495044222402ca187effbc012bfef7c20991a5888ede7bf01422019ba0f900c4483ce7be8fca6248242220501b12513144b02605b22882dc402b59bd22196a8b6072a0bb149406e99eabdef10145bfcbfc9542044f7045a2228160ad4bd21ba13145b130477efa15820e06f5b825c77e86223dbc94f411511004dd9b26d5b0020b65005b0b1fc16800e07007027dfbf44a09080d8422c1481a56c4304884e43402c9d0e048a7588daee71cf0728bab8f35d2a45d40941845b934d6cc91dc0c7ba14415b6f13805c284084368448089072019602620991002450a920cf52d54ea44c4f9422c152042c0d2cdd2581a810aa28088a6d5406428508b6364d502c51f64df904942220625d8058600102b135918248a53db00081d89a4841a4d2000b91a8246aa748c4e4e9a1ed7dbea708c8a4d20b51934a3ea1fdfc3d505488404224241efef4e7ff7e9f48c466f2fc2420968d72287760493f3f016c010844221aa85822d64e40daf940802ddf43400e14b1617a323f1f0818802d45373d101ba108605b808548104bb0b52112)) (W 0x882d4b41b9692826bf48e51b00d62d94ef5004a1085524eab669bb64bea7c24919a26a5b4f2a0ab1262096a06d64b7a7f2ec7b4f77210a22a8625d96100b05a148432488620bc542452a4a2ded14a4482aaa2cc442546b2f44addb84491331eededd504128d21089882d409485eaed5820fe92d24e41488a82fa12d52953eedd09a01a89d2855822b949b005885022c86e5bda51a8882853f6be897293822a1b4460eb17930a7c4d997212012c812515d9d39d82ecf93b900888d22dfdfcf0f9f9dd264404b16c4b2a0a2a2882b66c4b454140abdf122270d2ad9b8aa6df10299bfaa64b436092898208d6650928a8a020966d09a2589a8028b6544441b104c55aa7dbd2a98aa8d83e51c54645a4a8652389a051446c5920b6441122de25204db281683cdf3601455b424184489b32fd629b806509414b76b109b6540591b7d417ec3e9da245b0c64ba22574ba4f016c095862b704406cb16f4b10b52d4545056e4b883654b4d7d3d422cc4240cb12c59a2622203cbf29c83b407b13c002a9a4a108b121dd89964f01b174bf27a73c0ed5fafe3e446ca2cd4f011b2952814b12c4120096a0b6e4242a0d2551e1db502ce442a0f54e8a46a824b2e926c446c83bc17af2212abecfef1350504110db9600626b0228b61411101b0120f9a497a275bb74aa8862fb44c54611098ad6258988121068a976012812d1966e216222dc1a))) (B (B (B (W 0xea92ed928a8820520401c4b650912e550410db52609702601bed783781d84224a258a0484d952096f2dd2e50b6916b524511e196a06d03d116dab8b78728162216a84020728a844832df50dd8d5b62ddd0da40ba19221020113a698258a2169b04b12462ab6da8f3cfabf71395c2f6442c41de64774f51f226effcfb5022a8a822c86ddb5254242820dd166ad9d250106ddc3b5189dded9e4441a3020296df025b98f4f904104d00beee0284489b7c0f54b1d002f15bcf27cfef1255b154d12601c4b6855ab110b06ca122618844697753d0ee7d53141411e18a1014db4c032dee42b46d0ab6b876c99eca0e418960cb6e1708289685b22602b7906edf072a12dff33d402c34884a1404104dee9620da36162a12448814ed52be7553e56ea84d5420b0fccf4f01d04c544008a120dcb6100db105ae7b2a5a22eb49f3ef43340fb0c0020b4082231d58c09028b024044b90ae0160232200eb02de1e288ad08213a2aa435178ef7c6023d4ee13d5968804e0b6444b944c35df5740a5a875761fecfaefff1f80caa9a8fbfffc43032a510045ec8d14406c8b3644dbe66e3244952a8ada12512c4141049668ba40e36d207abdde508150f77d1f2a36df9f3f441101b02d6f592a80ec664d050528002cd1c62e34884a942801454445b566635ba22aa22020da17ea5dbb2c1b54b101000b11db046b7bdb52440b6ca918ef36144113) (W 0x20962d0050b16d0b540480d04e9ba228dc128124f9dbdd90df89288a402c218a20b65b2028d625b2b70d15816aa136b5f7428448743940042c5ba28980654b24222ad6c0a8f4de9d850211b16bbe7bb7dd50910a2aa0588a02884d28ba4b75db962220b62c1144080a804449efdbb6245a6913510b041a4910503e01e57b7eb75b2a201620124030e9a581881021d25e88905432e924a8b4546af3dd048a10b14ca4df260ad1e90b452f50b626ee261501546c59028aa068b6007409724b20da7cf74241045ac0b6016a0bddc016e8f42dd549b9034428bd2d15d506f6dd21026488c4f62112dbef67a96a12c412406c4b885055921009115828a6fd3effdeb64d2aaa800a45416bbb242816a8420545454120014befb604a22e013adea6db056a292a42b15004aa10151110b52d019020e6f9b6cb1211d5058ab66d8abc7837006d0b40d912c412c5521408b6f5b68188a2812842402740b43524df7b2011144bd06e53456e7ca7f27b275868c9f9f9544415d7bbbb1440154b45c0b6944b03554400c46deb863b111515111400629cc6db6deb121114bf25022c061291448818808aab4db609c73bd97bb7bd7b088a2d448a08b7842251a02711108a90264c8aa4cfafef3b81eb7d4f4354110262d9b21001c0962502d63469dcb6098a2d12441041cd2d1b542f5ba20ab0e5db44b4114391ef4414542c406b172006129140)) (W 0xc031b0102102b0a577df291114dba8a1020811a8a4881445d5920411621ba80b6e278810dbe005d3bb77b78da0a024a02c0b9425ae6d6f09224291c295f616880451b12c8142a4e865ffddf7524a88a041a14468b610a100a5086d8052842648a2efdd360b118a50a468277e070c101142c4ee001121113b1121115360d842159ddf7bf601224288d889082162222a4bb1b0aa69862211e707e7f778fe7c201608b62408918025416c1d800412918402902e342840c92e1480d264034493c9dd5000aa6cb20172c9e40ed8bd7748927c2090005b8a08055a10a1891288018acc4d428406620221822d95900e04d2bba72780660002c46e80080dc441c4002c7317222482b610b1a17402d21b0894ec0192ddbce7438444d0162236940e044af64e1853fa7c7edf8114454bb5a622c4521c77924009056c42096c02bb93283641c6c38728c53ffcf3f38112085102ba3d10a2404b0c204500b1d46ea15aa025947bdb7cef811025a06e2823cf87327e9fa8542754461039bf3f7fdf13416c21028e0080ce01001a28b43b09a0b600b5000d85aadb00d085a0c30d418753df9d1ea82468a1b69d806806a08884120194ef5ebe37400d88a44c41b42d3f1f882428da96cff7102510ee40b8277bdfe7438450a2000d40222a296f00802420512589a52224225214aa6d754a20412c89b004d8d952254a5149e5f7444d54d4ece7e7)) (B (W 0x20421401204422c5d3a1e6830b045557f7f77b082828a6ef13a47b27801a347e5f7eca37405bf0da1340b12d559f00712012c0125212446c69eb2152006d2c40ce3709a05b2551cd09508458588085d877bb0095d4de0490000269220a458e0f0eeef7f93709a67d212a02d6fcfd3e1f08da9af80e505b8436f50d012cb1c77a02889000d6641232c927d5bdeffe7c8200d1001b11adb7ae89484189440906a06d89da3aee7d4d2811415f03145054026d6d888ddc1d0821a06173822d41d4e5f4f9037d0f992051f20d2580da08c22de1b569ed1095f3fceb7f7e8a68848848145a52f5000b542c5512850825b24d54027827c4123412b4a5040c2522c80972db932042eb3dff024443d19b086aeb5efefe3e50022e89801411daeaded4a8f6fd1ea8350108416bef5b3e29caef8fffef9f2842b1b10f10a40b044d8a32495175492a92880850b18588a0d95c97a6bcd5f9bf7fa208c5021150631ba18380ca407713b4a4beef14114b205124542152505b9308628982622b821045408a4ab78d401182d812148bdb6e8622820ce1ee12640877be49a84845b035fbfdbe490aa20c442488852245556913c44224889a265848d37b5f7e4b0045a481580234543efc9e00a14827dae713e0168addb721a6f74b495240db02c1df2c417841fcf93b2988a58558a0a5cbf7929c9eef122201114a9788a08d740b9d76bee787580a) (W 0xd51250230db4211a2b6a482806e59204580105b583a81a293a05882d64ea7920b4420548b71772a0a48df7aa720f242e4ee3b9f28a02002b110a1444b1b4828128a14c1689a4f393f26a82d44604b0af885da3d056c4be125bb87d0f950a7f8fcf71315ccdf0fb000b114b52622540258600d11086920a4613d14a12a122a5251690f244a8748773ebe7ffef3e7272a52040022a275bd2588408834512cd1ba09d1f3edb61001c4b6854884da26822245a54b412d7f13d54db84bb93b51409f2e412debf68408258a2a9be89e881694dfa67c071732fffe9ea0a8e121f643d1f7ef0915ddf9f96e2a800d6adb124422512288444cd5bbc05209404bed3ea5406c3d10106191e9fb81854052408a48802dac071222810a6cc92922effb9fffb79d80d8f27b774f1504115b16021210512c89a862218a2220162254a482d8088a004b72d35dda6e0b41541410608104a91b8a4994dfefb62dfcdabda4822aa040b5ae176229aa504b82d6f3ed060ad4ba7cdb06288aa52a5390808d0a6a2182ad972812b03444b7bda6aa135820412c4190cbd22eb06d9f8880655b0a0a20b62d412422008a4409e9268825581225dfa52058ba8190c86f6049bd17db213a5d7717588880080189225dad2920a0d8022b4a53d244c50d3f9f887f4f0a20521968a1062a16aab622df7b092099828a629b374463a1a2a19004445eef105df7f37f)))))) (B (B (B (B (B (B (W 0xd1b6145444406d6c59fa6e215c6cd35045815b5244515b82b40d44106ba02dd1c249e563fede0d8d05d67487a0625b0a2a0a826d4b0a82d81602625b2852b56d822ae669aa80a262dfe4de3b100b753b15c402098aa5d8de04bd0d4428d906923b009d5eefa9c83d505dcf778a08f2964ef9a42012046d4b40b9a4a569b569a058a2a85ac840b1c4fc7a2aef042cd158727d89d67c07125024c036bd84a0d85224eafbfc7ca228c26d4b440141c0b66dbd36f526bef3a9284140407a81c056d467c9812290a2600b6be80ec50e144b4c7ebef9de9049442050b124f63394ce779388006002008982820840d0eb147cdf7b0f00240a0a2250add37aef2102555d82a25651b54bd152135b4d88406cf9f7f9403554a7e79b8058882e0b0b95685d2268f73d4124a258ba8ddc0922550095ecb6747f3edf5305558482544145ed361b8822b6a572dda6d85205bf3745002cdd58bb9ba25084220182a54b2510d466885042846800ea66270abcf4f27bcc37902096046c2128511bc20d9bcf7f9fa04c3d71cf07a212a5f2bb868800650b10ebda7cbcbf3755511580a8bf7609b12d4244cb062c01b6dddea50a7059484820f9de1b0840a5dbd62fee7c68f70e100b8422b436dbc73b55c04620aa754b51bd4de54d454d220205a0a1288aa83da1de53e9de04d1b2b044d51275df09886d1bb9092215942dcd9f3f9f0fb0b1d00258) (W 0x2cb56fa9a2541401a110a34902b6400b6d12b8980084243a90e840c8c8871e7ebfbf75db6e09b10425882d1114db1a20b604155b82102c24748a4a7a8a7af87d87e89d4f54d70d8512a01000b16db16db101a2088a6d5b0845c56fdb00881a8afd94f97402620b1101b1250262d9b6860891a058285214d0b634144bb14a7b8a0058b6624b50c5020554447a0bb101b3b3002c9028b55dd3265225e90102da42b1dd6d054437159da200afa1eefb549feff9104b0f04145b22c86d6b885004c4c6b2448b404b5bda448b7580826d5b51455b806503e82dd0c6db7b8a4491a0251188c066cfefe70364820c506c8140c5020091ca860ac4429b3b6d9a60df3b4101b46d734b4ea0edbb3b4504b06d8900b62520b6442c11c8b76d22806d4b11a140bb81cd0d10cb5214107b81622991a9d9f30d406c81b6a1268a7d4f101bf94224a02d7d9f8842b1e8f97d8a28157b3e9fbf4f5455970268d912b405880c44c8751d2241b42540d905eadafcfcfcfd001121b69b06c809026c21025949f21d2244ec869f0f1081a4176209bf0f78d9072fe5f7dfcf87125512012928168ab44b105340f559881cf9344510b3cb124510ebb6cd6e9a023005043a442c51840810db428300698a52ecd8bb53d0a0dd0d401122d96e2c1445114576a98a8735bfbb2dc9bb0321c085840ec5cd43455a8b04e592db1e2a7acf87289688004ba8489b)) (W 0x444600db0c0ba1b229120960011915f4cc63ddf005b022928122224fbf99ea2d6f3a9dae7ef21a02ca9a06a69a8b6225001b695d40b4401b5752090144448f27b82588a8008c506d53a55758a98dfef404810b2df37dd1022150db125950f85d8483e056c2ba97deff969a24a5011000b248a1a9b9ae1f78097dec9ddd8da29201489a22ded54142d0005546c674bd13644aa8a8448280060bdc54e65e753007137f7f7ddbd77a004021d58624920419e22002a20828a6e8960eb7629c26b8975130575bd77db96a2589a000b50b84aa8223579204541848a54953651a4805853364e4060490300a26baacd9fef3ddf24112c0980204224822eed12e0c6bab710bd6d4b94a6244181502c7422d812502c89f3dd2c490541a42028b68522295a9282a52411951400b55b5b0214010511b004944bf34db70496805828811040c40475691d3e40bd1041a44aaaf47e2748c4521aa22188a275efc1f3cfef05da026c2142242a906c420bb1251fa804175cf6f32f408408102244da8e9d4f9ba0487cb7eb7b02205549f46c83aa4d51994f8208b7408a0453b575a07dbe7d1f8ad8d650f400102112c0523b9e364142d9befef9f92645848a545445501444b484775ba028da8888b6355009b94d6e2f00018474dbf2ed96502c011108627d6dec962a006289d6fc9210c1b625d3f9245401416c218825eb5210096209b1402468e9)) (B (B (W 0xd858200311625d02489122608844a2930052b0744988058aa05baa7649105b204250b125a70365a9e8bd244591a2015211b92d5d5204b5441529aa9b7277012845118a25202202014ba40d114828eb44c96f806d8d71df690762b113441445dbb650e4ba7ba25aa8880d542cc042ed4045bbfe3b65caf309402c00b08d2d4b14014b31da5bea6ddc9714d09692fc406c8b4d51504fb86fdf2780801222a12229aaa896f478a2a0e0fcfb3b41cb52450061bfeee6f30112416c4ba4089502890622c492a2202aec6e091021d6764b09c626d11b2a0a22d5ed64234a4910b56ebc2722c04229122c2d015345209c1240281292de1241accd7e9fc81b7eef44446b002acd7a3a44e39da822e18be7e7effb500801705291139104b104154b134114db1205b150d0926d6900a22e4541912a28a81b0b55dbd21e08ca968a281205506c4b2a88aaa5f0346d5241c502415b226a09c26c812888eeeddb6e974e100522d16da98262a188624b506ca254bee9d25024220541b12d4d142982220524f34dba248844451a8a04101b3401407edb12b884089176a780f8f0a52b12c97717001265a5d7f7928aa2d8824af2ef67972a692852000928b62501a5a252b5660be56e22228891ea4e8875f7005be7bb09d15f43bf250922887509c412c412b4d85e22c0a4bdbba15f58f7a82ddddd098a25442c090541a4da6afbb685aa479ba058) (W 0xa488880d622142248825c002294ad35d8aa048b0746b031489868858280adcfcbb9f7fa729a02215c412c002092295e946da2d290a82c87659b6a408608150cd6c91760116485551128aa08a6d5bc016daa4082a0b942de1bb6b3a15c452150481b7d82cd5126c6902422444a224518c93cf770712114b55016da12e09d8d2cd261109026f5b40eb5234b04028122251d2f39d2a2062db800826a196c276f72d05b004587712c042158158a24b8885e85074ba0bc41a8a4dd4de3bdf43045d12b4860aa4a885166ad37bf7be14152220d27eb15ba0d88a10b10111226aa14d442e1431de43f7d4bd5b80502ad2442522c22d45ad0d5459706d6f0314a05de902100bc51a22d5e69b2002622112545bb60dc44224a2dcda75b70991a0a59b8085f09d208858f2fcb6a520baa985f6fb3d4488840a11b536149b602beebb4340130a109b00506d5b524345933a50e9d27b422460491144a274215aa23641eb9d22e3fcfefc0306801260dd89020196a8267702842250ac03b1501540da05a06d9dd2da7b8800e9ec0025706df79e0f10314470772801b144884ef610c41662311dea7c889e88aafbfdfdf70642452a2a2282b66d49918a084851baa520521041b44b7dd3144141742948f72e248875bedb14c0924ba0db4002a0a9a5ba006d53a1e940b1800b445b5af8ee9bb0de3b11e52d54e4e2b6a782ca65a925a058da930f)) (W 0xa20d91088ad4c3b78922aa2dcedffebde70340b96d23150576698a121180a158da2728df63fe02b1549d4f05005b082809ca2108df7d9a1041246a71e36f890426887c1368c92716728b130a13d57f3e90f951090860c9f37f000c04c5d6f9fbbfeff9ef4481a048d4ba5ba0462cb06fda909d4ff1f71d026a419aa01145450a282012a5812815c152105b1bb79b5e97a2d36e09b1515045a2d88aa00805c4b2b1050851b125828aada1a0b6004bdf3744ca267c5fba41b50522412c14298a46aaa4499b888a50b114e49674898aa502b7118a2802df4221ba6d02d2958268e7bbd410b140546c0914cb526d44d042c936d04636df89a8e69b720788bba17cef252a962a6a09c44d355459a24211812258cfdff74e99ef9d2a5a42b15410edb50344282dc0b2799b2888d47e6dfe6ea22210001b5b882d9e2410b1a6def905626d02b055eb5ef90011aa482228978a24c28d244a0dfa7f49decf5f20d6657c689f9fef5e882562812a001688404bb76da18a80b6506d01122d1d02b6ce6f5bba5045418422514da5bb0462dba83455506c0482624bd11041d916b6a1d889eabd07580808400804d2402029a2a4ef371125a840fe7e6f600b681b89004824a4e78f05082c4d7d719b28da068aa5088a509162da2df5f3e9df03815b8aa5898af8bd77b7812a82685b960a8862f73696868a000b44230541b56d6982a8d8962a01))) (B (B (B (W 0x2c01b13544824894a513a989b2c3febe97c0db920fa42028b7b0a5a14a42f67c0f9048405922412ca14851d492f69080468a34a122a460232928459497444b652445a698244cf201a00b00db928aca1304114b4183a82c50a28512058a2543912a60a32828012ca4db2d00442c9922c1baa788e3509fffde928888654b4505c096a588b650775b0042bad04dd981d842f9c5261414ed7dbe03016c0b80088484a4dbbb40c0d604b1de5011d27d375420901401db7edf3bdd810604442f658814957d6f0b44681211e492096acbf725444851a48800685baa2562f2be5b8a2a0d4111bea5dc8568ca8d218a9af8beef21b6c0864deea9a228a8bd71e7d33edf9ba2a00a082ab605684be156be6d8825a235ee866fd30db11089284468162250118ad0066c4b9ba26d828a85062a4a802210616a212750d49a0f14adfb7c438458207a9d80a24b4494ba547e1fa8855892cfefdd0450b6debd290ac810891441cb16489490d0526cefdd1211c442ac3d7aa0d67b2f89d20022963204889429201602b62d01406ca9a86ea92128b6251a957ab701fdda21da923d45259f4f15dd132cc00221539b08f137341411824821b635d4bacbefeffb12402ca12d0301db166adb508050acddb725140b142220121074d912221d5822961e62a9089688a6f6f40045446d89864a941eaad882be9d2814142145d096280acadb96a84d511262) (W 0x4804459722ee500911555ba7f229ece4fcbb7f7e0f11882d450045b474bb250a8a100922a61322f6b64d44d4d6edd6508508208266b36ddd16a0aa0528b600cb5239812782d8b294f96e0350b199600920eaa6ec926d135404145b283abf0da0420155bb262768bd9f4f0f5584373488a0d426ed7cbe21625b8058b37817882502a88a6d4b1011506c5b2282d8625b88a52f502cc49203155bd8a8bc01a82d104b044420960296aaed5e282290606943dc37c5770022d12e112df59e0f44280d50b82d505b3a805b7e9f0220b68580ea2677a8eef7f96e880490a29750022c8688c503d4b604c41622903615b70721420a5820b461a124241022444223b5438424a0a9f87cc3f70d17b7f2439dbfdf7d4f94a003a4a0ad7bf609201768893041a40888d8259402510158a01658aabdeff10462a9a61e0891680d2b6a75e7cf9f0f4428c1a408694fb0eee7f77713008bdbfb9210b154e2cf0f10845817225096a2862d415b74bbfb2e4085613e1f4cdabfef4e7a3e44845822aadd02aced361472a18700eb699fdf402412155227aab9ff6ea87c4f412022ee024140b5db4251756da76d8a800466e942b02d6cd082b29da8fcf9a1908000d8b62511144b1481b2146d17b25927d88000c087802e8110100788d036010310442021d1f3812548d89b245820b6004b4088501ad2098a2580a4bba607582222b0d0900e84c41d22)) (W 0x5896a0255515140b445104400292a058208992046b122ca489d6fc7e9f6da9dbb62520962005a420d62112c49626802dc012b10d2ca44db485629bcf7f000221425112a2a443246849acdf7f2fb9ddd240b1258a28028a28a2dab68d08d84225e3ce9f6edb02b15044b02cdb1662a1085ab6250a412c4b149b49104baa2a1344440bb085ee4dc66e824454544b10b940adc6dd3765b213410b5109b92d26dfd49d5414445b8a08a2655bcaa65aa27cdb144544bec0d62e54ef46d47b77bb4b11441b144ac0426e897d5b9700a0d8b6a568a0d808bd365491c2c4980472090808a35355cd6f3ef5f986e80d159d81a0b82f21f2fbee749728288220b66da900886d8488058258204820154987e892285211bdb9dd09802e5d53df9d8a02625b5211b924c49620ec25a85abc436e92c2f3f769aa205ab7e916008a48e5401541c516a8580a08b62c444b028a8d05589c25a2a59614d5c5de9dbc77db406c84588a58f0b244140514db16601b410412b4b40962a549a7a08a046c104b0d44a508625b6968eb21826dc93604b5506cbb1f2a44f3ef434443b1d4a14215cddff795eff6a6245cca3bc4e7373f41882a658aa2080d82d896444542140b11c4b60520126d8810096a49454154915410b52500da46f94ed325082cc4f25f282a09e4769b6e432c410408966d5b62bbf550a420aa2888a8252928f1ddedb6241f0a0262db)) (B (W 0x81a096b9810e0472b7e3e7df49d008118085580aa802dbbc408858eafbf99e6c805808806269a02d346f77ca003840c92eeee7e75310f5dd4395eaf91054a921c29afabef7c0425144b12ea48a545000a122b5db122228d6408098a0d81284420940b5b7da40b104914f28d6b637108809620b44846a032cc4b65350604b440202a9ea988844242210489b28b6aff79050b198ef4490a2806e69440964fee69724806509401b22d66d52e002154850579b6221f2f7fbfc14140081401a3b446b20f61e08221de77bdfe3fbee0424d22cc00201a0ad4d0115b740bbb70b2c550255c6ef3404105b2852df852a4544824a226da80211a4f4fde6132ac0124590aea97a3e11d1bad53dbd4f008988c0d22112140b69db4404d604e912452525078a05824099da10e424a242a448a4a7dae7cfe7ef1355201279ddfb7c034b501075bfeb06c202416d7ea8fdbe87422c2192092c5024aa7409848844826281502a6982d85828d0168046506c51095a220262ecbd76d9a7ec10506b20160a6c4b45c80ea57da7226487f2fb9eefa944aeef04ae7b0f112a52641a2a428185b60b519a5416224dd046eb49de132254812a9aa9700296e27b0036204a534e1045d0b6852e9f80605bea13b0141031985a733d3f10220210650b44593b102c9960c93d11f9ee10010bb10410db02b1106d933d010b11772220d2ad815024416cc9cf0f98) (W 0xa809e63b35964acd507def543b4101114cbaa422228a2d10a1748980d8020b004be1dd6b1aa858880662a9320145228810a34d072211c1b6743ae6bb2122a02d00de17bbb55b0aaa080d75078a2d109569ef6e4f11416c8144290860dbe69a701848045bda0df42682ec85222688ca10257b8af97c7a0f84508a440210116d5b0340ec7a0196c8f77d3f4063717e7f9f6a9f88045001edb644a581a058a265cb0b4410d1979a3a504b0008a4bcaff31d0258884d91dd6b778088229d221205440c256f26111150c2f92c64165a27a2e6e4f34b14c0b200198a740e116801129144209688402cc1d2266a5b07685bca2d015befefc3ef1009d89260ebf4006c89000b8434b04e104b007048a244202082b46b3ed5090568d44bc044804082928088216280483444a209c4422ca41d93a4ef0311a9f790f9039080fbde83c724c2909d7da0254448a89800b014f640485149cd9f4fb57c88909090e44020160af4f2fbc93e41406c36540924523fd413a213134f4ed01ff327809680a248b0ad032cdfbd24c72142841660ef94f68758f753fdf8ffde816c8248c016a810db0d506c815822a4ed402cc4f6defb3d442c000436bb8d10105b8a065cf34d4404db429ace2788a520b0106e6aca9da25aaaf33d112594a058022c2d51db5044020a11d55dd7442c81ecdd400462a9206221022d0dc56d032c44a2a1be074af75420f2)))) (B (B (B (B (W 0x2cb486811998f11d368a2a42e0a57d37d5060020b660d62911558048994800a45eaa4d4fb00440a2d6a9cadac65024f3f59f8a3fff09aa42b054141130b4f25e870ad4976243445191d2a63c9f3f442c501b94fc7dbefb275ca202b4b42e45a21622282112895449959070befef3dfa140d450cd05b55aca86f4fcf7500828a522016c59022a6289344b50c5b25491822880222a2f1a28d66d894411c1d6ee165a2504b12c44824841d32d2a9b5e8a2202b125122c011608d2de250510db168a0262db1290a025412ee5e96ddd044520162ac96db74284a27791209acfe79b9e28a18a1400d1504944b4a569f90da0444074cb2f4020022c816ed7178a8eaa7d02225d20440288c544044291b64324c8b1506b42c44209893bd4ee8908b635294124d81a68b35f963f0045b06e2ba8da4c0190a78058a08062d9f06d6b22884000c4b26dc002298888c5fcb28448014d2045dd5361723edf0bdb862812141b814444b481a82822022c412c4dc0d61e089144319d58e9fb8b09d66922604d6c2788802d44a2c4ddb740844802a2170ab67cca9b4ed4fb3d11b1f6fcfb502cb0402c05f84274d3148009461aea853ade503c79e23bf1fb5b804413112a42913641b150248a142d6d13446c89084bc212d3ed21022c0962099120961009684b12b0b1401ba18d96a627a0b2402554c834c1429a14c5e4ee3d01e55f8cebbf87cf) (W 0x36323d151182256081a8620b0574160cd4badba5a0429dcaf1decd132596800891109b5301b1501501b7406ddb44b0254ab076dd6da08aa858a2207aa1ef12df268a181245a248a2d89c8822550662a1081589701b446094e43b6d8a22dc42c5427c9a7293a228dc920022b03490082412cabebb50838805b640db50440b403df01df7f9860a045b6897daef290f45cf8722bf0fc4525004629b6912b840201d5536b051ef4e41c592a880820811a07469b72c00b16da30ae82d0d550453eb40ef6e53545104c4da65a140445214d9762f41880404dd2428d79d6c0310c90eda921b08010be94541ec2c0466a1ce4333fdfd379002c7f70f44eef70e006c8140b110ed4440ac73ef6e0081d8285a13b676a3b65440455d80dc42b577a972a1e8748242de1bd411aceb40517e0152860834415492c9efcef7044104164ab178770b105b204549bedf0414f1f76d828680d904e116d214dd7f0f542262a988ea98effd14bf4f4013d002b4033d9feff03d018df76ef7fd501044132142da6e0920221622a4f321a235fffe0e91082acd48fbf7fb3d00112a0148db86a0483494766b4340086289044b4f05842012d51a8a4c878ae17b27220e51a00411b4654b34112216024241044269b726b0136021164894b0557a9fefe4842280d8560832e4dd06a22e94a8369d240062a9ddb7851c4f40a4ea4bfe447effd00022d1264289)) (W 0xf9846873a4cde17b275040e4fb4e95bb1b220145a274211602d85822daa29635c94d30b61310215d5aa22a27088a6d45121b3f45c43a52a384a8a52016b300edf70962310bf4f9bdc4247e7fef4e45b14084eeb42901dfa60222346da87c7f9b8a2a1051590f409d6f4a7675e7432322d1000451ed160236886d5b8820c2f0dd29a0bb3ba920b696ee16620348115428f6b614b1b459f012a93c442c417469f7bebb0411745b3075da77830b24938f1b88a8446e4b2a1a620920132213e576815c88d609441521a017ead64e3fbf1f62a19640172efcce0f548a254a4d689d7ae7e7934fc442c0b2006cdb4241506cdb9202d81245aaa869b7a528e017a02812c5ba88925209c5279eefd977971005204442370124884428d2099a0d822d5e03a46bef0d90bd741b4a14220451a5a05808dab244942d747737406c894d14502cd429d6dd43946b0f44b544e004802016628b36111b41081122c4521a22046c0d059bae772011826d2172fee72758624b44111158a01197ef6c21a2880e25fef96bf7e7130511686c690a22a27b1335b5937b0f45e87efef30d414091a26a9702674b02886d0945377c1bbed30491a2f276008a6a5b0a20c0adcbd29676a7080881044b822de1f5de01427753acf30980188885a804c54231bf9b250515b34411886a0b540501e9b6e8ee00652136225800d61e48947c9bc23640150900162244)) (B (B (W 0x4b787bdd0958a0885f6c8074bfcf77770a8a04a4a0054a40989f4f6177a72051efbe5d0a1a86f02d412e44a092ea3b95860855a8a058fe26415004822294c4dd2d2122d81229ee4e11416c5b6fbe89082244da446e75be894c9e444e717ee7432da8b2442854ca1021d613b0442896c0506a077adfef870805d61065bdf79d2ae2f904d112a2aaa97ebe29d01e3e9f221210db16806d6c21b23f2dede7076a3450400ad27dbe07086221d25e882a004be31b008a85b41b2045c0227400b72d293273404bed09457bd927421b3d51c3e73fc01210db024b105b2014a9d2403a014b151514b56e01028ad06e6309912889d201965454698258584269010a25108a941d282260a3f3f7fcb8131089d0bb6342de7b3f44f8c64df47dcafdfd0f2cd096f2fbe7fff70381256ab203506281b644b17ba362cfbf0395960a1081582f542062ea3d8bf9e7131022d56c20c0021054a42208954f0029805a22122e4150eba615eff9de5428427aefdda9881044802d10aa484811b4a5228a5abb506d432d0920b635957b1fa86cc8fc1e82dabafc7ca008aa25f7ee04a0b6548902620b355480fe4f979edfbbfb01029662d952118804b15004166adb862215779b6a9d882d8a8088f602bf04c4528bfb9b50516d9f7f13e4e7f3212842050249450249241f30dd7ffebd1fc000a408427a0a2048281122a1981d1a9f881021d2403a416c) (W 0x5d8262ed80409a88086b20b4647a62bd3bee7b2842812a80d812d1daf6261b087cdd019625a2251093bbf97cdf075a0814484028928bf65073a81000d92c410baab0d83bdf042011d1810411a2801212111aeabe63a2fabe0772bc7b80442244cad847eb21283e50caef43e0b65431011ad0c47c882522d7f3298a0cf4f7f30940804080040225344345a2cd84486dd2e8fbff0005b024ba21aab0d1dc26dad27ffc3f7f7e60a102282402b725ad640fa5ee5d02922f80e17b9300b72d41b443ac27b4ef29880548441a8a006c6d43100d6e0948aeffe4bb812542094811454ad51d5a204525892012b452b627f7ce0792213ab0c49fffecfffcf9f7e9261501d125548420b6502480d8b214115144d4b26d4b1451a4a05aba541495b654142ea90862298ada6cbb1314a825d4d2ed9b6edb04105b9622228a88e8ecb62d1154248090f46cc374298270fb8558a0cabb6d2a6003962810b36c4b05d1288a908242d46d019644448892c0b463096a09d36968ddd912d12a340222421b086289a62000882d01551528b62402620bb0402a0a8805b7546f4b8288f60562c12dd50b2d699fcaf89d0e112036172adb50a54c79ef6ea288685b82a5950d4ed2efbbbba4801495402c35c45277dff2960800088aa8d8b22dc012b50996dcde2d145bc44e8090aa02b60462931041a4da025b87802d449c8af2dd7b3f3f4014c0b66c09)) (W 0x22a8bbb1344ec9adf01b684020089256f220270c9ae0bad3650d18552a458fef3a9886209b1a580522c015244f2f7f9e743816231f90440c0b665a3daed03b1d8a1aa0582e7ee0160c9140484ea38031450953e0210481922455114845b28a0bc5b28e8ad5301150b918044dd050a62614d512d76be9b806d03a21643a4225a7afb3ec036007a4048f7fc78fe14aa4854ee53406ca3df4f04b1840891a224422d692080a88dc8cedf847ae7e3fd36450440581aa0adbb81a8052212844429dd01d2c6f99d88dc66601d806d014800ea40141a4194d7fd9eecfbfc248a605d20044b60e6e47edf842288444f08184834bff7f5fffacf4f24e7f7f989283642140991884445521449142928bc253d104c12415bc285a24375723e5154a83141a8a432548ce69fef9da822459150a422968420b6106c0911084911118a14d034016dcdefd28b70db75a8b4a58a4d2894c79d0404b64c03446bd60445aab437056b125820b6407e89a0f19e39317cb20f653271febe53402a13445a2f818aca429b4a0612c412409784e9042d1022a4a140974ea4273d012d7bfef9eebb898a4a5529a25802554445a0a062d93a45406ccb872a448a42046ddb0800dbb64540b140a4dc21ffbe004b7eb7041b519500c0022ddd50140175ed3d9eef02145b2282aa2548f3ddd76ea0da8480604b1abf775ba0c0fada1d8220442896def77c3b15c0))) (B (B (B (W 0x2251141089d22dd82e6940a0426b8868a512154b2a5294879ebff33d146e0b6a7a270400c19a6d4b7503018a40d9ba402d157e27bb277c3e50d19bfefe10108912fbba057a9d4094940628036088624b0296a52991e7ef3186a23e1f27f2fdf30fc51210a8c0d6544bd4f42d818a088a6d4b111031bdb60b40548108ed0010588875884482d6ee543e89a83a7f13a85150744b088288dc7568fb2650a154cf077a5200044854b1ee14412c01d55214004b4d97100b65217a53a83bbdc95fff2196520050029610eb81806d699fdff313551140db9a7c17f7f3bffe030680989c8824220908943490a851444451db9608b6b55bda14c49210100462421e224000a248a443402f4d6102d0d62cbd03155baaee03042a9d809654848a822251ecedbaa1280aa865d91a822882620b05486d60b14d00db920d24eedebb4045d88ac88dbb34dbcfe703b150a4a8081111cadd16886a5bba215240b19e84a252f23db4451050097e09422c107f3e10a2fbce37a1c8e7d31300c5ba440045c4526d700b10cbc23ada25284221df42e4eec8a7772096886209882016221104c4b62d4111c4d240a848a84845b12445b14449294d314a4a319d14e3ec973644a228428448046c4b046c01162251b42e6d12b011d80042a5da2544515b2a8a9a6c52414d764d27caf79e220268dbd66e2096108150a4a14811b82c29c22c91a603a9482a12) (W 0x8536b5f742a4ca2108976497a5cc772f151481aa1051d00822bb2d45f86e808212b9402c11f3f96d0908050a6a691a80102952104d5150afe94401b0a57c270788483611146d1214c196324474beefa7872205d104d96ea0685bdfef0120d6eddd0d4414118408a409a0b64442a4a66eefded60df7402402c542812088854822100b450a929bdc268a14d444be095abd13356eb2f9be10105b209622ccdbd0184954f2e7d70658428448932052047a9f0602d8ba6d727e77289acca7284291a085002d65be6d2810115074fb25d8da50814a04d1ebdedd404b7a0f4528ed54e7070cc44224f4f2f7f714451045f22e11100a14d4d234002152248826aae944917180d842b0353fbd0364bb5d008a8562a99ea20845821642d1db86229436d57d821808118a344442df3ebf7728b608220405107bdb9654a55d88509fa5aae985a812016ccb6fdc438920b67dbb7b52402c046289a825aa6d3b0111b52d54a48258c22d442dd0208ae8ee26f86e28815e287a7aa722a0a56caa80d83a54fb76a9a2404be1db541494ba85bc090daa8420b0776d7b60eb3d456da120b603b1b5135062d3febea850770f5542b440a4e47b60c13d442de1f99487f8f7f9145114892228962d5d2a12114b0828b64414744b13458a88dc5215b9b8a1ee3609221449502c2182d896022a51506c2952d826406c0160cb520424d32dc442a408bd4d10)) (W 0x769752f20d00b11454250555e94dfb1e02e097759d80629d4f4014c44222620b6c2522b0643b9ebfdf2142402e4544418ddbee1da8e7b7b4544ddf717ecc878222aadb168a8d0a88a500166a13b44ea2e4de0b111384d9fceedfcf4f40440aa07a09054204556c5980044bdc60bce99a2217a29308b68d22a26d2146c2eff309205d88908674eff32f6d22d103db520ddb50048e4d44542d43100b2da1b99bad22005245a5dd427494504100f6b66d046d0b2c1082897a37f6408814dafb1e22102913b010091148692055e24e14db3b418808015b88a50d2c04b185684914626f771229e9000b11bbf43d40456a28f5f6bd530099400297142de5740364208aef1475ef402c014513105ba8223450d1d8531350410222705b48c28dfffc10690d100bcd7e1feaf9e7e7cff7c5891325f30fcb7fff7ebee7ef4e4550410404db962d5445aa282896887d4fd22e104b51295beadb0528b6650b0541105b2228162211d52e81204234e43b2152a8efbb54893ae98628842b89880841b06d1ba162892880347497a0da3af44ed0f504e93adf0b9022d0421320edf94ef16d2852190abe0961021687f0e40ec0121501140948d3f09f0f01cbf277a03ddf81000b10d2106df2bd218a25001468b72510044b60a109f45e5b804a487aaa20f24b1579bb045572fb4e999f3095f70148c0d2252211e9f9e7ef13010612840a96047859)) (B (W 0xda2501b537d84b3a512c0051744b84106b3b88906cdc9d2e18e36e777b8810b14491888588254b1b881069a28805a0ad2f4bc402cd4680808576d912556f88aa8d1d224013c096f5ee4e110922b62582624b54d4025ba26d802510ed6da19a40206a8122c11216d3a698bd0dd5774f1414bd7cef1d2a6aa188b625a8b5b703456d5b022c01b7859afcc052edf77ddf0d1094b26c1b098a625b600b50406c294311c596ee442c0465c90240d085805024d22e4dd1580a2adc42117b6f002c108922229ca8c450cacfef60fbd640a8750c8588d4442cf4bb1b10222112f67b8a20428588589b6e9d1faa5026402c14ede60444028a2dddbacf27801425d14d2152922241004b41ac13c412b424a8858a1b779c0fc016280a58028434504d833b41adf91eea3b05d125e27d809880b6400b6d3ec9e9fef7f3fb501bcbefef9eef7877031b812148110945286869d2de02a10bd80828288062db1251874e97258858a85828b700be8d04145b22022ab7def3dd104b14552c29a82d16a06201e83620aa6dbf2d44680942a9fb0ec0d6a67a2f44d142dd1e0aea7ad3ee164841402408a0755b028158825a402408d8b665df5b4204aa850a45a8dd4b50b0444459ba98efe4be6f82588854551441105b9640eb96aa8d94f95f9a8088096209880084347460636dfa9d5091aef950c4d271f309457572fb7487740062cbc23a917ba052) (W 0x772076bef7756b0800422414a8a2a1918669ba5d3754590222808522b9ed96685f2f50f389ef214a14f6624c84db3edf73277eb74d1515c01605b150044440ba75dbb62d551011c4de525140402c416db70520a289221075a188376df7baa608221504c4b62ddd809a6f0a0002016d4db50b1d2251ca5ff77bdd1d029a25208aaa6edb5a13045191aadcc5bdb6d305969690e7db001b810d2240642288146d43548844221121894a0aeaf4441105b0de965410f9842096a282d2ec7abe270404dbb62528962096404de2783efff99e6fa2802ab604b4b60b11b5502050096ccd37902a85fae7f3bb9b0a9beef4862a12e125ceefdd2e04516cdb0858a88a8d80aa5411042412d096bed86d1b40d1442cd088da7a4d1504146d92290042039008150bb064aa2899fcf985a24de142a1d8040ba4a8b45304add8162a49504bc32eec78df371045ada9efe1f7c1737e4b1101c4968888aad8b6258825145512152a282268ebb6855893a22a00b7e4b650d6544510d41682a29a6e4d040b91efe454987d3749155540b11450717b1b5de286484124d85a20510285f9fd120836a613c5f6ded7ad49b7a980624b454455112220b62c4b55402c1110ae4bd92d046d29779b762982a0dab6a5a0d84801e535896a81e81d82588225443a0120b6f7bb170acadd02cb462580106d062a51f79e76a2e27ca70a6a88bd3b5da2822d1b51b1))))) (B (B (B (B (B (W 0xfefb6e54e67b0700d8888427628b88589608208a2db004960622d104c542601620b614b02420c43adf3411104588a59d08da421531de4d0151a434402fb97ce8f9444174a1debd27802042ac2168962811d5b8939c6f13942520ca46a22cd8603751ec4eb3101bb54401b86da168dc211261bd87084994fc3e9f22e8858ab8ef7d13004545a840af9b28959a4fb4be6f20886d01b604e542be7d4311b510df0d8922544cf61ee8f99d226a0dd140494050b1542d5564dcbd251514dbf2e79f6fb624d8420504d21401655b02956d4d2211545b7e20ea92a8fd7e77094489ad37092a956d77a78800b100415409426c47fbf616024a80babd00250010516fc0bab963490202b23dce9f4e6ea0ecee36c1ba4b0541507b97284f13013435ed771345d1b650102112691351d5b61009886da996203ed9d36288800d88bbe5eff9388a27b1540720114831ee07f29e7f8ffb03a1014048b8f17b4a0042aaeafffe7b272a82a8b6004592fa9e80282051bab777b741414b51f8f9fcf2f59f0048209d400114dbb204c45211144b60a1a220620b11600996a6284204dad8e940b11089aa649b68c2dedd21126cc9a50d054555db02b181049dde06aa6ca994ef7d13dd8d4e41150862c904c512d0225140a9b62589a202551541b769ed92822862dd965c9208826e4b7aa720a0d8b6040a5084764b1104d04891365bb60415a1622988) (W 0xd812b06ce1ef7b6f8902c112411162bb00299a0028e6bb36b9ed0b091021f4760d84ed2620c4c242a94305854841a41abeefb7fa7c03180828b62d00ac09962024dd3554d82550080215443a0e5428a4a410ed26440f135d6a841053871830bf130862f91e8752f9a99e88b63fff0152419150a15a92122a424f68b4f4fadf9f226abecf4f0545364b5104905c20201169524d1429406cebdd013ba67e1f82349edf03b08d14102291b0a53ba9085860a921f6f98416a81139ff04aad2fdfd770002c4162214692828d650400a304084361d222241b135a141898085b55b024866a10004d606521489a0b4ad591391280b910bc43a45bd773710d502d06ebc1b882d90a2b6db53502041848448edde42a124022292887522205442a5d38980442411eb4440583a2188c0122c95046d09114a88649b38d013fa7fc9e7f3433ebf27a86c81d0403bdf89f6508abaef3d40a10422122211600902c6e86d49540491ecdeb6ee40a0522622d144444424aa58205584d822826d2b108a25db13c040b07c377a880400cbdcb6005888d4764baa23a812a27b5201c4d6f67d20446c2b092211df7625016c5b40248a5aba0596c8cdef3d511501b605b1d554545b873a1414096221426913dd814489f7decfef034102a1218288c012414d25112dd5b20f2cb4443d81d08d8408b0d0763f1f0849945009d5f689c781d27cfef98948c442)) (W 0xaaae5d72411442c156e812241450124604bb78e77690828b6105b4a01c536412c448296e6b736114b410b6c403cf4b7816ab1e79b10a5aaec291ba0d896f0f2f9fc52659cde810a92a0a8d8420041b125725bbb2d40d49b1025144bb594ae6d0a02da3a9670bedb0201b12522886d092a162241b1a40862630928160ac4e2de6e09110110d26edd529a6e9b8a02624b8246bbd096108b177bd2ef09506c01d89654896922a8625b805842b58d13dfbd032c44954450d9962852502c4bc09222088258b644b4a42a890ac1bafb7dbeaf4928888530db1662896a09c4cfefba4d414bdb211608a0d89a888a22aa6d8b5ad3852204c5168a8da28a6af826c11244931d7b20b6543ddf04552488ad506c5084cbec9228884002624bbb00b1050c1148ba13d142bb0d444b45115517886263a972bc137eef504a1422da12540b91a025f6ee25621b6587d69788100991900022605b422f141b8a0db584e5fce1eff381580adc52657b778200421320d6040b2142f7766f3701a82d11298a248825589a2802005daa5b300d2c6102b1859e4e51a1d63b9fef24773e3f5104821644c142af6e974e87a2a2a8c02d74db12c452817019db2d15815b28928ab0e4d2534489a26cbbeb4911606cd3b0298220c0527ca0749f4f04a4a260fd42dfbee47b9f0fd0568aaad98136a272bdef0eb522506c0952a6879c40b93889ea75bf43b02d)) (B (B (W 0x6e6a9d50a14ab0840891a058a027d9f680208084d8f486001262d313e4f91de77bfebea75c2a22c3371fc08904210488201281b6d47a0f10841a76c927e1a51e805860e99c7c2811089522018a54a3a16a4bd052f8de432800415211fc928a1ef79e1ea03601032952042045fbd91238f97c4210a042241a0aa06d812d1f8ae64304aa910465214def0026a73cdf8114c512c5b2fc7e8262bba7282704a448447d6d9d5a02a0a928e8eeef102111545b02b18408b444d04d13b4051289124850490a2a897c2a4175b54389682b7f3e09a288605bf39d1fa2a4c04dc0b700f8eedfcf7f0381106e6cec2691ef433dff3e056df18408d025db04910842bb44b437082a09084507f23d446021371cc8539dbf93f1fdfe5d9c8020022d441b88e0bb903799dfef3b04a1a9a202080848f583fb0ba42822880512105bda04145b20aa2510d88bf97cdbf7df9f9f824a1401b1ac6b00168aa56a3e002c5588d4763b10aac8079ae7f33b252a1524c2b80fb1cfc7f53fbf2108042a43ad070295a1160a7528df8cf87c3e2c543261a10be1bd03854495a072b113fd43ff787fa8a9707e47c4ef9fbfffea50f9a4680bd513004a241a20966d451d080189149d22d7a19a402214960ad524229ff8fc94f729a28014e9dd422191aa9220a400216a28a0f3a1c0fbfc4e1048082548020249c45204a1811489587e88d80281409a10211248) (W 0x5402d56259931a58d6a46e0321e90e84488854324911ea383d114459de17a26ecae3217f9fbf4f1414b08570032192a025f1bd13c412b00542241401d600eba413782162dd90f99e88680b91b221d21a3e7c0f55f2c4f790bfdfe71391a29288fd44fee6ef4324a885a8408824463bf4de898848b4ac8110a516a81ba2d402dde9818a2adc52b42ee5cf0f91a0d8023d40c51244667197c8b6cbcfcfef0e2502225244b104b12c011162e942246a43b0045d1302968ade84dbee10890045105b1ab2c90e950ad150c0ee938828d29a8005e3e0fe9ddcf3f9f9005134500196160722d11995ecef0d4b008ccd9f88bf0e919f1fa22dd9893abfdf0000152242ac4b14c012806b961029a6dd2622b0c0f740289228f9be4f04014ba1d2f65450ec7ebf1341042c51da66f924880862b5bb85d84a0768e921a2d6210a8a4d7e9f7c27a0b1045088da1211140bc4b2266a14109110218d7b2f451060a94cb148be17a000da16602162db1029825880250958881495260165016c7011df8624d45ed4f71e28a13829f03d44c28416f922be9bcfa7a8f9fbfb1490a2d2805b2892cdef9d08c2114084b4bb44101a69a477012211b06d8162eb102902960494056820dd9074a0846a522702ba0434d00d056cf70ee91e229590747b5acddfcf778080d81290a0a56b82004b65884088b42112109925115ba084125136895a2e2751db7b)) (W 0x250511b4b625684b05157d096c29a2aa978c379d8820b759a826e140f678770f152928023c04100d36d07bdfdd96a02d5550aaf6a5894cc2298a7c9b0262b5faa57a9222e2affde6f99e88aa599c789fef76b705155011a2d858bb05160a8aa5828816825aaa297eede22d412dfcb6952dc5f976a9028a8d75a122df0d542a016d9fbff33d514520620b110bb1406c0960814034408258bab50d844ab66d131541450280b6d86d01724bdb2d05014b88a28222c456aa34c042041124822dacbda9b7058850a48860dbd22ea180758005624af75d284211dbcbf76e89022244da751a284190485184366add136d0489a8a714bfefe9df7fdaa508a28222d0ee02b4a5bb059600a8d896802a369a2e510091a085da095a872adff74bd94850145b2870498a9bdd854801f4a494a4a254ecf321dc48ef1455ef44111514290aa86d590a2a12108b6baaf2bdf7d26d29a0588262898262290555a0162a24df389fbacb92a220287db72d4b00154111d26e5b52df4bdb40b114144b11512c452c5414818aa58016ba090451655baa00742354de51f9b6139da8c2757103412520449a88ddbb25a08a758920b644d0b654018990a8f3f97c13225429dbfcfbde248200a2650bc94deeb6406ced52da04450a682c89a0a26c0b11445414514191a83744d9ba0becbbc5a6820a2a96a280f46de05877c954801441ba4469831bd846e7f7))) (B (B (B (W 0x621b4dc4e648b044a9080143224468aaa1facfbf17a028aa5424bc8402a8cfcfe7dba16a0e94140d10090891a689b0e90210100d4420004d770242a4e940098908a91d3edf2152d5ed09d84295e4db21364a8aa840f77b2112be7412506c0928524ec04d20c63e9f20c1921ac036ff4e405bf303d02d8a252288df698244442c64ea76a98920ba894ad589d69d7fc9e70381103f20019520a25888141041b79e5c229688504b63cf0f4184486849f28d1be54f54204da2f71e82d8586223b8914c154472980528b6dd3c152dbd29a0aa543911dd2162336bbe8702105ba258020bb12ca1d808c45001b644448208042496d253783e402222d5820d744f230f402222920822c9df7f7e8a5087cf0f9510f57d3eb044dc01166abda7f20d0124021224002428b124a07bc1039d4f545722fe7e2a02bfef909913118200090211eb2405018aaaf50225a22622406c37449b9ff209114f9c44a42641554fed93df13d1c05234004d9059020b505da2f9f986a8622997a5f8002c940814656a1b2821bd444b22dc7748eef707a840a20394a927c24b91c8bb0bc7131148d092c0c6b5a9b6fcbfff44fcfdf3218865814cf925448834405968b710410bd11af7fc252204b494e43b9e9fc00611505b20d6c67b7e8908d8f321426117225124e1fbfd244a0f850adce5cfdf0f140b450288646f8116dba64801e9c8a56ae74ea375f7fc) (W 0xb424583a4bf507484412919088684b5409209adaf94e5481d27c4f51f8fc9e0fb04411b989dc5bf9ee408884488040d77c32bf0f45a8a6fd7efdefeff32128aa68db4211c0db1211512142fad6249b22820891766b5379778800625b0a118825880512b8b4096281441a4894907420a4c1c4f47e7f9b2a805820c192ee12c0d65bdcbb430404746c5ba2a8a029dc5d28ba89206a6ba82016dc96a0e9de098a65df1d20dab2801bd0dd042c9048dffe4e00c12fd5f71662dd530411ef1241226281b240bba51a8a04b544c0b24eaaf64ede09b2eff3f94441b154104b04502c1409320b4468cde793b6b117206d4512406c2942344477b7015d8a12ba8beda95afb7d0042718895ef2ebfddd6449180d89280d812222a8a288222412ce5f8eedb16586cb385a062212ab62640140b91c035b4b20d114ac83bde13016da227cf3e10baa838dfdb264a100b550422a44d0a9bb60922968a268828aa2d15502cc012260dbbdd0948693cdf66213645b15084d6891a4488c97f7777205431535454b5b88122051024106bbe2736a122414065ce379022040bb4b4b70958a86ef709b040419a80104b692adb4432df13b1daf3777752a2a02d41fb651fa2b6844bd49db4ef3d50a40822500225ed964a131114a880d88536bb0580d0861211eb0620045b82d61dbabb7c1a0a8454054528680d55b4375054b1658bf3dd4e824850966e)) (W 0x9d888222c446a222da9b04b0759af2de8922628108250212c056f425d1ba094836a102899aba9deffd292a8a8a68044a80080d152145b8107553dddd4400b12c11ae6d2172234017b0dd36052c89e842a5e92120d1ba04249be47dff7c22a820088a8aaadaba6d5b8730d0814002c907026b1258934c8a4a265131ee142993937fff0034510422104b60b64d34440b95ec78e7f3dff7095560a922249ba2f7928822414545521145b52ddd4085a84a54545b20a26dbfa41089c8b77628d6bd9ba25888a58a0455918a9aa68852df3594502d89a875bc6380b231885e7bef104060092c29c85982b6d0dd506dddf3898258605dec8d2a7f07225111848bed96209622a2fa7509f2bddffb4e8a08016c6c4b01009056765b00bab12c5010745b4bdd6d8aa2ec422c55012fe1426bbeb7439128c05012a90882162254e5bb2c94f7bd144103412c5554106cddd6f3db140449f6bee1842880b205ba2dd98d21b64f6841502e145520b6046d7d819483f82522412c14696fc04444100b2cb0ee442d81b8fbf90958028a2f5b60692c2d0b494ee5beefbf7f3ec0462a2008da964002482c4e543a24d57b87b2102982ba2c05104b116c5b5f6c68c96edfa66f1301004b90daa6868ad475c8de05021beda68040805450dde24405e5de7a288988b634137117bef710b144c5b7094484f56e272214a134402c6b208ad8fefd3d05d116)) (B (W 0x2d842244a287677a374b72428a06ddb280aa2582aa2e95b120a886d4b0445229a6e495100416bb6a48828a2b7109b9b2088b821e20eb09edf12c436ef764b11b000c402406c00622091f8de09226f08ef8424fb10406c0b40a5bb3fff8662ed02a5968825dbc4063626419153ef5b1340b1b421a22d01957a23f3bd8742d13d3d3d7f8008912688855cd605166249511122883551502c40324b40b1058a852588f56adb4940deb6041089066023dbc56688980095de43c1eecdf7d689a2221501620b1104014bb0d0d0dd292a996fb7a51d8805aa008984a8084a11b0c44adbb74e81147fef29a02ab63510658a80852254169a86df6f445414402cc468b72d010bb0750b049200d896fdfb3d05c442b44bb93d1fa812b544842a025bfc06888568b7ce773b09882d1554a452692ac205a8d8d2e3b409b0102192a2a2968da413056c4b2aa0b24ba6014a0484a492ee42105b82622182b6b0061a8aee6e5301458a5a1a6a5f886829aa4d54da13f50128004b0a22def496dfe77ba258082244206d53544d1722aa6d29bc04088154d2d6030b917abd0742a23d444feea1104b805227e8ca27efc93d7fff21120d5067178282c47e89aa582751b044448428d81a302477f7c51e008116804498044ad10655dba05421764b082ad40602846a7acc4f90ee7f9f8288ceef433a45ad629de5efbff743f9fdf743058825a0d8d214) (W 0x75dd74dba689a022521182886d8900b6a53d44c54240b12d1d41a3a42211c59200625b1aa21010a9326e2a120414a9320e144b5114298220b62d01168804c5d22d1d5214810d62814840400222459779af59ba25144945408258bac0029160e912628920162251da2582622102448420b6ac97088a100bd1241cefeed28622510904b104016c892688258220b62d059128d536c0da6d13512c05c492089704ec93268a77ca1d6071f7d4e2de7b822260eb2e04b10512a5437abe9d6a20422c148df99e1a22ed7b37298820c26ddb121122100b11db042e35d38920aa96c876a186a84ebe3b3d44f2f95445441182d842844800416cdbb6282016a24922dfdd4a22104b3edd76e9212a4111c4b254b44b110a1404b12dc4d2868a440a88402c5d2002c5d24445020a3f5b0008b19413410462810425814492caf706a885a8a6ebc00291bade402021522681eff9f99d8a80bad73654be986e13145b2a209602228ae46d9302886d5bf7d2292001100bb0108996b6810869bb6d6b204141910862a12214db268aed6db325a080250862a10481944d046c0924a02da9a2a2ba50a8418474b077a851d47ba70389a44589a8d8f2f41e60890811d206525125dd3dc012458a58bbc92528168825015b60c1b60df57edf43c402292acde79b8592ee1444a84a805893f3df7621022c098a22880aeade1201b110df09dc9b881a85eedd)))) (B (B (B (B (W 0x402d8d64904143481ca42919726a0b2a42013a1287e6f826209b1904bc2744f98ee3d418bc73b50411aa2dafac6bffefcfede4fd04214c4fc77fe3edf2142a48296768a02b685ec0b104bd4babb87c8ef098a2a05620b494501b5051688d07a43f4364074887cf39d224428500b9114415b0297242268290d911277aad850f00edee33d1fa825d293efa7a03626580a4f7e4f7ebe4bebf4000b05168a884441cbd24d441510c4120d9120162245544bdb44116009056d2120422451caee756fc2103ddd40a40012915046fea6e19bef04b184804449945e202451fa3e0b14b0450ad77d092d25144844120184744b365a88dca8072a88b20021d28548c09610f31d2254f8a6589ecf27432460d9e7d7ff3e9f2220a06d0b75bb045c1310052cb9a558a0d40542645363dfdd8160db526e7ecf4f10d54205b4ad04505b1210cb0214b114505b22412c4002d896f6de1d4a4420414b036e297e6f27002c11a1480441a4ddb42142b1ed9e60dbbabb3d94a0281a4a944488858880685bf7b6855c126281e85249e5f4448120966c8a002cd12828285100005b201622a44db026ef6eb7a522aa852889a2babb5d32540958c87bdf698a02886da1a02822b0dbb6545484a02254a8da2e548820168a2d320d696aa9e7db4d761ba85822650354f75943042a516e8840b12588444b9bfcfede545124a896100135bb6c0b5582050891) (W 0x5154001010d4db82bbdb962822d8ee7f4d930a8062db1628026a818504402ca47cbadeb789e4f3f70b446c091129805aaadb148d504b54bbdb1b8a08826d0b91ecdbc6021122054174b7b40910956e3e90f9edb64bb1540b04011ddbb606582044884cdbd5f4268aaa6b025a4134204203b0ad24bc7b5b20421b2291228825121011b56d59a8d84891370d45207a31ed54502df896a813440572bb7d4f4435b9f70722485059c0654d4526ef14d5fc49016d992d5595808add422d403531762242242a3db07d7ebff7f94e11d52d11150515d8da4e80cc52d4da8497686decee01229ad032a16834e10ed842ddcdefbe77aaa0d24b4541c5525441794b55b6e57befee10145b0296d822115b004b11a21a0980248a401b0bb14124684bc27d7769278000f6da54406c8948860809b1f30b24e8da207a7e0315cad8fda620442a58882a51c042aedd1074e89dcf2f1095b0f3bd4f54a4a0102958222842ed02b57ddf40a8d0810daa04adddf9ce9f0fe40a958cc3cfcfeff3dd92a00110221089a820121134b62d41ade9b6740d149482a84284056aa9f96e8abc4010458a5aba14b0d835055eafce776854154400c5b20570d9024480ad5da8946e60897aed7cef2e111522452a8aa80051b8bedbb65001375b228202c2c65e82d83a45c012a51d4aa2bb9b88ec760008dc8d0c15c8ad1baa4d51ef1da24a4b04661b444a722f)) (W 0xe1250584a892eda5821ac877bfdfdd068a14454b43055029b7db468a805822960001b18548945027efc4f71089f77d890808e9162051da765b0a4a543a7122f17b2f8114c0b644ad6aa16d8cd9a77e87a277282a168a44458825a2705b920a8a82b62d046d2902606b9b516d369d44542ca1587001e6d6939bc012d42d11ea4d2754842201b110c4562760cb16c8257abfbb49054522a728aaadb713753a416c49d42610485402290262218a258a946a53aa7728f65e0052a688b5f9e6139128f91e88858808c5629248eebdd5819ecf7728a2ec29605b2a28a87f6f42b1152244f2f904516ee4eff34d14b11410414b810022a42112a5db4e10cbf7ee104b5140a2e8f29d04b144b90588548dbd77a202154821be03a910bfe737e42d1114cd4f549180d014c90968acf9fabf1f6009d10d9ef0febd43b45010982c44422d4d10b1441192a0506bc8dd5da208e9a1d2bbf74011220d9460a9de0276893642040a43ebfd922aa85411ede6770a439dcfbf432c94af1343a1248a04a248144939058158a2a848454b930aaacbba811414894a9a5425494514cb12518140e2fcb735556dba0788225124450a02b144548c26c53a811414a92615492a208f6d09880a102dc16b5304128982d6857c77ef037d93400862592882d8b2842096a58220ccb6140458020b340dd1dd69d2a9a2820062d99682225001a4db779750bbd354)) (B (B (W 0xa5f201dacfdf8768cd872048a22d016c2c5bdba122515240362675f1fca62841b50596884aee5215dbfb02c012046e81853654784bb850d2f3a1485912d49adf0ff60e40039125889053f1eb7f274a109fa594772844940b91898828dfe707089028124208fb1021d0bd43456adc898a04b5250f4591b7104abd77aa753f144bc5fcfdc7ff03041008a58110c5921088982852152ddd402c118d80446369bf0f9fcf07121009966e81402ce02536241dbef309c8ed7b8a58ea7d275a426cfbe70f85d8422c098085a68058a20804116a3b769b808058a242b558b781c0d6ed9ddf168a902a60a168824804b46c6988cd0422146b220209624941b1401022a40862d94219f72dd8914e451050351ba2db9740242297f6dc4404402c8196a84dee2d810203eb4bb2bb00db42d3438928b700d0a5ab7bf7dd9e003109a2eccda52b8148c5e7df9d889088969a032d212288d842bba55c13458a82629bb787aaf97cf700c5b6a29277be0988880d140bd4ae68d1da44506c8904eb3a44842a4b5128422dd9de76a960aaf9fcbe872205d10eb4eebb4304b11440612a36ef05080a37052db5781324a27d097e1f22545241d1a910a148944088586a4dc09a7c277e7ffe7cbe27a8580220b02537106ca972d344d3db00c442a296f210894a58b7eff9eea9023b1d80582811a16af552f99ada4ea4804201015384d99200446209623d) (W 0x6fdb52041101812204902802b10e450295d87c43a408685be0b340b6dded044215a2fbee04d7031128966a3723288840fcbe87420458204411c49a4ca5f3bd1b0062eb424431dfc93b40d151dfbd6fbeb7844841240062b624a88a8065a1d8801440b0654b406ca9524daab8eec56e5ba0b42cb4e9a1050d80926802ca52841225512088259b1404b12dddbd40405988b58180b2106b208a648280a858682aa8a0a8b679db9610c5d693882a5245412c50b2dbd2252088652928b6680915eb441589020215118860db02eba1ec26005111439100b12558db9e80a8ddd60491606902806d63a96521c6dd045b02a22e440bb90941acf9f9d09dbf434404c5b6402c416b1b882db0446d206277df9ba02254ed6e2827385554bdbd5314d5b6225144450008886d0196ec524489f77c2045d1f9de0402622912c4421120b604621ba60d116849a5ed14509634d4e921f94004f5e7bf272228500095da7d80969fdf21a0a228d650a85aa2f67dfe0e383f3fdf0014db0275fb0eb0004b773e098a9074be3d05402c450aa296d874480f447fff5e825c6f02455f2822e4042c45885450a9b64e54a68754b9f7f27b0fb49120826d0b41a488a008dd81f50ec016a82c51dbf3f151454590ea04a9defb006c0bb0058a2d54f97df8ef5f0250224442b10e9128b63b1f22eafc37ee04108962db1303c51244b526526543a420b6042488)) (W 0x494422684b03900268c96de9500800ba2d41f4b5890aa04dde090488a65b00dfd6fb1ba6814a5451ae6d22221628b6445000a0d8362012516ef9de8558a0d225d14224c021205dbd2430810894044b504b751ae213e41d48030768cb7adb4381a8c2e47e3ff92136a21201c01a7ab76d0922761300a54b199fef214210d1b6259c06708b0d55a80854408a74e85e2837108850eb12dd1d825842b1904bd70e05b19a20baeff303b140395054b4de4350b1404121960441db3a15004b605bbb44d026b73d502c104bd85e0266db888aa2588aeab8e713451145c56fdb026ca3ae538a2243a4a80456a8e7e7e787d87afefc5028b60011b585d61005956d0bdd0484f4e4f31341407409a2bb50042dd52aff761ffefe89a2dd09964cc4e7130410089144e1d22142b55ddf374bd15228a5ea0eadced77ffe0942528527825cbefef77b89021412815024140915098552125149c05060892645158868695d9b840644115da20241865adb2494a81222146b08080ec4d67b93a80234285088a02d516c3b75f7368403e43b4911b1a400b725c4824bde240505625b025189685b0311eadd0050b56d4be55626f9292a422c81235d222a655314b56db3a1a5d6745311a9882510a409a02dc9d10b2d951444a2d6a9ba6c025041bd906e63205a8058b6641bf70e55b5de64f2c90f044a42241409001107221a00a21255ca4391220019))) (B (B (B (W 0xeff7f71ed64354458812c4160a94ea02949a888edd9d28092a954fbedff9efa60058821000eb109409444853bb5d0220b66d2142c116226ced6efa9d10c542500148580712b025542499f6fbde408032445b0311f7df010212b0242221015ba2341f884a750281f4fd501081b5f3094134b04093cf6f8048c09628b6e7f70912c01620c1d210292aabe2a4a8e49bef00b65eef292041406c81b6b914b14424376982481449c45651505d4c2a8a0202b6256aa9bc819a6fb7101bb0104400965c77a2f2bd4b14d058a2dd2545104059a068ef058a74be81821a0e93f77d3b4420b64098146d2b5a9358120551e553bedf87020145026bca7b0888d0e4f03d91e9c9d0f6efe787a2bfef215c8098506ca96852248885042d65881e7b4f54b9bf9fcf070855297e97e613118002118192484555aa742881372eb894df3d10ba89a81455aa897f3700a18902d9506b20a02dd1c0925304965cf3fbfc0e94204390273205b59e6f37051408412d10a176ed162a96a0488569b0f39b10b140850891796f03b14cd0520a3bd4fc374488402c405c6099b70796ce87d29322c02e55bea1cae72708140bb4d4966e77b4e6130d20920d042201168a35010b24ea8a34b004c41608da965adb10295c42c474aaf77c8085588225a08d4dee1415db7b22422534657ba8fef3a780b60334902013b9db4048de3d8101202484de3d992013f5be) (W 0x7071128b18aff4ec5f77f460034b625223b893a45c0d649ed139fdff93df95022828a258ab581a22a52341505b1b1502c554444ddb64484dbd222884ae3a601ca9620d9b4bb03554954b1244a40c5b6852211100b2c4504105bb66ccb5255345104b16c212a1662012a16808a75ed02401441b5d1541b9da8633ebfad59a2da40ad6ddb0d55a40a2a282adbb2a5826223086249400189d2a5d9924bb7a5a880741ba908628928760936a0b60d4448d7ea6e17a258724b0110c4b68508a4f35bdadbb66d525105b004162235e9928a8025b010a9ba74019625224244106c0b106da277a31aef66d91a2a4200dbd812b5a4c0a588088abe2d45c4b696a2e2b66d3714157621ba896a8adcdd4b282a42c54640826531edd2445524a88896a5da96628b2298208825f7dd84a25aa0a596bc53ee6e5354541541118804c4b6a5092a96805405416c4b7a20052c0911a29ddf87283682806d97852201d0ed4d506cdee97db7dd52445900da58b614dba6aa28aad812454185dbb2a582021112efab85c8eb2e41042a1415110b1136aa0158d6de4b91af1ba2465314b954ef6e8844a8026c6b27aac9874849be0376e41a17a79baa280022b2b7355bda121145851781587e2fcb968aa8056229802e406c89deb45d8a8258a82205b06c0902b625402c8d8d3bc48681e57bbe814025c69e1ef6dda5a21040045b8285ee7a6fdd0050b6)) (W 0x742c04c4c642546d591a82a835b4bb6b3ee4f701e8b105e350024844da50d121026c090809d9f77c7e3e14256fa2a00610b12d4582a01b4d15f99e6f88a2a0aa650991a06db6c9d7fbeea9bc038112f38928208065c1ada96f3e01b104b1108005026913b150b414ed0656da0e90883410110b11884a99ec50c984ea50cff70475bc2922455254b2ef81659f7f7e3f9f028a2d29886229281295a60bb110b17b4910cb422168b5db250501e16edb968222995e22878a802d101d8194ddbdaf3714d4963cde1328b610291384485509b144211244e03b77225af3db6e822a168a451036ddc42d329d2886d8f2ee066081ca9aa085927137d0a222b0100129822dddb62e4436df094a808a1021e586cee7bb85088009d0046c00d8e6fadfb71300114ddbed21422112b0104b11409128ec9de8b7f36d22b077535053ed7d22ce078a20b6042d11d0756a933b1469493ee6f72420b64e501241355a5da2011295061677a87bdf01620b45ecee28effd7d888d8805829608085bca74bfb5a14804760bd586747713248826db098822a2b6b7909d8662f7d01e88102b523ac4381fcaef4950ac1b20b6c0627754de7d2a0862095c1a882544ed6e47282228206ca4dbd6e57fbf4f51a24a422c0445bb2d4440d06e81581291e36da200e2742102a151a4e7f7406d4f406da14e8180620b6549d5f77ba004606bb073f73d056d5908ca)) (B (W 0x7b2705400134f666a94a6e68dd4e0005501245506c4b90a85045a2f00260ebde02d196446c36b005ebf56e2ad8886a7c2fa9aa0805d17409d240eddeddf97c0a288a254455b8058aa5ea8dfb6e2a964e405da8534f022ab644de09a822408810588050bac0920e4480d8d204b13437fc0e9020162251a3684bb07d5a540022edefcf2f502c09da12bcdf03c4025b076a714375ef501dfbf95e806877a87f43406deb70c798cafbf713458805968a8a44040dda92a040b6dba50258207993a004946caa004a4fb4298260dd022965a27ecfefb603f9868ac5ef6e2a2a5c3711d5022c1120a0b6a64ceeeb7c2f009148740860eecfbf6fe70321c0111add50cfe72722a885aa3501a14240412aa8005aa85bdb25d38108aa2f3114c4b6e00b2c44a85822a82c6e474a3d0144610222d080b8b70105bad1a1100dba2d51a150803d7c37b48d08d254a142ed442c44b06e0916939f7c7f9f20416b81744205df7cbe870611a8806da9d2404d4bb7095a727ee74f00060ad26d04db58a2622902da3615c152694901b5a5b28ff3f309422da409e1cbe79b0230db42cbf7fefd3b11b050882da309b16534903709b6e0529a806f023ef19d6e88128881004182820462ef04f794e6e73b01bd34f6f37b0a20525194a5a24aaab0a56d772002d8d8524d04155b2a90812a21753d11612142512c45c25039ff7ee8e7ef3bbf77aa131489) (W 0x2634fdff3fb4d45008402d00e0014a1105544f276f60ed10254908a281241b184a2c53641d5dad0422b52b953444bb5d03695cfafcea7802d5119bdf7d340148152f81e70802843adf3f7e6531065822841db5234d1b450cb1d0ab60ea443eba6b6b6cfcfe76f08828250905b2aa2436d1e976f92eaa77f3f042c000989484f1075892a2d01d81672032dff7e0f056402822a46bb40010ac40e406843a480b2a4a26aa13534366a42e70384404882b04b2209886d2420d6059a40555b4a2a6a09d016485429e21d8a94b44bbe27151110da2e04d512004bf30bc0967cf72610815820b64df9a4a844d082b7639313b1509a9ffd40508c44ad03b12d4525f09adc432c104b00d52d5130dfa6f86e22dc920cb11c1ab4f8f689f9cfdf27aa68c901129178e743ae279513a874a0bddf3f101291c0529122500b4da20811945ea209118ad89086643a945ac79d0f85b3d0424009c5be5d2244f8f0f9d813d0a0bc98ffe6f7894a1d2a57df437a22ba7cfe43150bb014895a2f05c0b6004b114b4d06586a21f33de61355ebcae48112912201329f9f1f08128a14118980685b939475071206aab537a92da22ca98758eae7bffee7072034406c0b4544accd4f442510042a659a0482a85a42b436d110c01608b1d0889d282cf6de3111d1dd81522cad0fe6df9f7f3e0081888402d866d24d11509680086bbba681258208b1a41722)))))))),
   (B (B (B (B (B (B (B (W 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301) (W 0xe1d91496ce01b4dfb301edb6f4019680ea538adf01af033e010186011001050204022a01fed4e5048ef368e7c2029fdaa533b1e009e9a501af030103a8a20fc9bc14ccb902ba85d014f8b70198dfac5f030302a0feb71ecdbc0780b809c1f701e7e9f25390f57e0306010d0180031202a0b2ac20eea10303000180030e03efa313bcfc01d3e08c02ca84cd2d0301022102ffef59cfd85897ae67c0b13fc0af01fcf16f0338020728d99501ae98877ff98c01e8bf8f470300028003019602030202bd021201380220027701000261028003010fe7e801ff83947dc2a21cae8814c09330bbb4019f031108e5f502b592867ef4bf07030f0101012a37e1cf01e78cd61ab901ea9c9147030901020109010101470180030c3f82d701c6ecc471a2b5779db31e031d27ace81bcc900181e9ca1903070101026402fba80185a18f13abf001adc2ef39d1a0018ae4847daa01df03430280033902019201018672bf39c8b929dce501cfc601d8c6ab0193cfdd77033102080201ba01220202c10480033702050218026002390480036f0273016302030215027d7ec8e6078fe1028ca48e1eea9e55b4cc6b031202050200020502240111020b022f06e4a02092d408dfcd04abd1be1fafae2f03351ebad17ebae10594dd0ebb80028bcf8029a4bd448bda09cafe02b8f5c503ff031a0201ab03fe81b301fe87a27ead65b8ab1b03070e91)) (W 0x5e885de3ec0182c5fa02afd4884d030201453eb1b60f969d018bd99a4aeffa01a4c68611f1d201d0eed17f036e4003140280030c02010123022203f5a12f899a42959301a7849e0381f27d9bae5f03007ee5a201d2f3ca07fcb26784f413afc801bdcbfb01db03053ebfe341d68921e8f411cecc4e839414a3bd03af8202d7949901ff0312013602010badf901a8b9a101e89fa001c4baaf2e03000208020102410201c102410690b07cf2e701c189a502fbbddd0f031e0184f5f26a82c1019dd0882a90db01bbb0ef2f037558bd3ed8c54fd2a80190cca73fd9c502bddab501dd031d0206021802800367028afca5018bc7d34adeb355b1f811e08b1f0300018003060102018003020112021103e4b0019dcaac0180c88d33a8b90280b73defde3f030f025002054003210101d60270021301080385fcf5028afec667e0d727e4bd35031e0100400302400302028003010180030202800304028003010180033b6aa9b808a6ed1ff69c60eaa62fd48003c98db701af0329021d028003080180030806e6cb01d6dff60fdcae43b5f0019386c330d9f852f9ef01df035002800302021a0221018003230281033401aac8f10ec7ba02bd8a80019a8ebe2b030801060180030008d7ac01b0b0c6039be7018ebdc06cfffe1f0300018003000280036119a2018d84c60184bf8702a18cb25cb39b57032d011f02bcffc001b5a2f001)) (B (B (W 0x601000209018003450281030002800308028003000281031701d6dbc70ee2b44684af0388f5a61b0304048003040280030003e3fe01d6a3840ea9f102cd89ef02d1febd019b030a02810326016a0281030019b2ec33da55d5cf01a582bc02e1c503f4bdd26f030f01810300199fe801c2939255c2cb02d3c5e6018fd9996d0342020c023a023501032a9ecc3ecdda7ecdd6019ef7b9028b99984cf3f501db03022aa5d87ed4e21ed4e2019efec5028ba0a44cfb8101bb03107e838801fe838002bed6c6019acfbf2d0301ed0100011102010201020a023243b9e322caf82785a20296ebbf02fbcf861f031f01039e0201024e1086af01a6a1dc01e6c9f2130327020b021f010255d2f67eb19141c3f402bf84cf019afdc86d0347020285020026be8a01acf7af0bf38b02b2a88601c4feb93b030e4003154103004103710181030b410313018003004edbf401f6d928dfa1028b92ae4bc3f801bd88e76f03010181031041032801810300028103290181032d4103350180030701800300038cac58b8820ccbf304c6bb7f97f7019e95852b828c7f030062eaaf04c9951fe97fb0b402d392d23b0301df0280035202800307038dec0dee65e560ddae04c7fb029c86019e96c501a880fd01ff031457f360cfbc04ba89028e94019e88d301a7f38b3f030101fee3fd2ff5a879df01ada7c67b3fd99552f3b77f032801adc9990f) (W 0xcebf29b5e50a840fb1a801f9d5ca01bf03019204800301a2088003565ea5bd08eeea0f82c50382c3158180018aeeaa02a5aeb804b7d605df030a0480030f01005de3be0ec0c602c0c414bf8103af98e40192ec9201bd030e01c7813ef0b70ef0af6fd6e202a9faa96d03030201020002120200021902e9f242819b01aa93a901feeff201e6fd4dccad01dd030c01d7e1b91edad109b59b0edb800185899b55fcc501e7f7d003ed031e0200023802019239c2ef14a7b81ef382028bcfb901adb68d5e033e022b02000229021101fec2bc02c29b01a9ebd201fec89b4da4d63d034a0202020102010225020b0209020b02100200022904800306021d024d021702000200020801380224048003018501060880030701e9c68c01d2a2b904ebdb0188ecf51b031809a78a0283fe02dbb2fa03cc8d8627031504d3c51ef4f140b96fdfd801adb8da01e5c4fd019f03051efaed7efafd09d5b70efb9c0185a9b7569ce119a1ec01e8b88807cf03410ab989028ba28001d1b2e402dcf0f102a50301ab7f8cc90199a001aab5ea7f8ec538e9cd01e903660480031b7f8dda6bd1867f8fd61c98eb14f68f4285b81cd38402df03057f86a2039ddc01d88b870180f6b62ad5983d988501bfa701df03030480031e020001fed18854a1d306fffd029dbabf55eef55febc01ecca201ef036d0201e20480030302150480030302180480030d)) (W 0xd7de1ef38001e0f59939fdde1f030a010801859aa801feefd914d0b71eebd901e0edf239f6b7029f03040114021b01858bbd01fee0ee14c1cc1edcee01e0df8739e7cc019f0302eb0202e7020a02070202020b023f0880030001fed8b403fc8d865080c313030104800317020301fec79f03fbeadc4fde991303060480032a01feccab03fbf4f439d3890b03019a0200020501040200020802000200023c0212023f022f021a020402585eb38a0f90924d82dd01ff949414f4f2329ec901be0319010d0205020d0880030c0201821ee6c70380807ee6d717af8402e6aa8701d0e0b803ab0366020402800301dd02480184f8aa73eaf101c3d2c902a7858d0187035302000220046254dc8541b9817ea1e8019ee30492e7e0570301b50200010a011a027e7ee8f901fee8f120b4bd0191b5c827ae77aea102bd0301d004800354020e0280037320a28002d6ac5ed9ab01abd5ce3291c101e30349026a02028e0243048003186bb8b81ef5887ef78805ebe120c0d65881a601ad9b9b32cef203f7036d0101014d048003090266010c0102840280030e01fe8494019dc2c901cbbdef41ef9e0af7f901a703631eba8f05ebd903a0d8a10184e8d537a7e80ea7e301af0300011405e0de2aed20c89902c5c7f44703057f94977f97870ff9f0628fd55896fe1beec5029f036302417f96ee1f96ee019e81ba3f98aa07c9de3de7d12b))) (B (B (B (W 0x484f49f13033502170200018003050204020a026c0466022701f694f201adafe648989915c0bc17030c0180030d021502360280030601b6b7dd03f3830598d203c7e4b20180cbe23d030402810300010f01010280033a42a4b601b1aaa3029a86d901be819a3303660280031268bce101acf9b603d1d90184dbae02bacbb93b032d2ade8b7f8d9565880b82a26ed8d201b399bf6f030c026d2aceb320c6f201d38be555b00af2ca01b389e75f035d1cee02c8e0229dbd03a081e601bbd5fa6703106fad05bfe65b90bc0185958f0283c6d65703360185929e1eecbf01d2fae729aac744b21facfe019eadb701ef0311028af28555c8b43ea6c704f6f801d6ae3fa7c702bda8b701f703002ac6ae1ef5b801d383e04dab1fb5f76ec0f5019eb6b001ef03027ebea3549fc901ee8240bf8801ddd59502bcc09e5f0301870180032b0206020702020208020301220207018003650185a1fe26b7b9569e916af8801f9cbc37032c028003013eb4f854e1dd37c3d84df8a95f958515d0d201e59a8901ef035a01fea8db02ecc6a037e9e814fcd23a0301940101e9021d011c0103c30236020a021402360201af0202024402019302671e85cf0685cb70bae9059ebdbb27030202440180030a3ec2e14eefb0019eecc053ef92028b8e9f5d0301bc1e82dd4eafb0019eacc053af9202db8ab0028ace9f3f031302150ee7a054949309) (W 0x2aecad103030b021d025e02800316021b02120107017e0480031601fddcbb01aa94a801b28d8f0b032020d8973f8dfd34bea854e2c718c69756afef01db0301fe01160101bf0203024f0100017b01f2f802d5c5aa01e1c5ec7bba8f470373020002080217020002110880030a02020200021204800300048003081f83db01d795f428f9c10281e9ac2b0324020401081ee88401d6dec602e58fbc28f9c10199030e01220209020302c6cf01a8bab912a0df0593c3ab17030639f1910f8bd901829a960b81b62fdcf55fdd9a7499fb46979b06fb031d022a3fa3f1049aad01a9f4ed05abf756c5de01999d9a019f03040185c4fe1f973781e558dfaa4dda7c8c01bd84a7069f031202210280031a028b939072f2c801d69dca75d4dc018b9ca501ab030e3f8c887ddbab5986c74a0301010f011c02800345024401b6990185ce03fcf8eb02e49a9e01c3976b030f05bc8008defd37e4f15097d802fbdad70197030186010a53f1ae02dba4b102b9bee735b1b4019898c33703150101010001220402020e02d5b28518d08b01f1bacc0d0331020101aa99e914d9800ba9f901d697884b033302290106010201310391aae601fcf2f501b28d8f1ac41b03100164048003000238021c0480030802800301020f01140880030c0200048003020100011074ef7ee8b457f1ea02fddcc717030402edc255f6a001fdaef501b28d8f02)) (W 0x3b030281021e0206020a01800302021601000100026e02018501800301ce02039c048003320255020469c9937ec08001fec5f00ff9a003f9ff0180c281019dc8c97f036d022619e3f70181cf1d82b21fa1ef0281ba913b03090201c0079e811eebec01e5c6cd01adaef758e4e004f2973f030501050209021d01fedd9c1eddda01e5b8bb58d6ce04e4853b0301c302010239028003110280030d06e48371dee603feb99655d2fb2badf001b4cb3f0309028003103ee5c60fcbbf01e5c18501ada9af58df9804eccf77034a7ebc8745b4db03faeb8101bcfbc335030501ada39601fee3af56f2d406c6df018db5e9670313018003150280030199023e7f85f52196309fba0185b3970596e817a3a301b6c5b701ef03121ebaf602d3efdd03b7b7028b88910181d388068ce001d7035b0205028003020481fa048a810fe9d201d0b8f701ceb5ea1f03700199a635d3028bded00281c5029af1991f036f02080ec19501fec5b326a9c108a6c501c3de8e72f0ee01cf030801fec8db0890d0019dea864caca4029affef019b0301010701ff81cd04bbdb019ea2f804c6d94ce59605dfe5019f031a01febff07ebbf909b0a402bcfede09c6a223b1dd2a9fef01df033e0480036d0213020f02230ef9ea06f9e879ec2bdde802dc88f66981cd01bd03183ebcd41ebccd06bcdc01b1cccd03a6dbe401b9030e0168018003113ea7a001)) (B (B (W 0x30d0184e58e02d3f18f2a88f102b2a1b92e8fdb6b03540280030069dc29b3ad0496a90199bc887fde9204d79601d7032702210200021d02063ed1d853fcd139a18e089ddd028b9bde01e287b96f03215490cb51d1d30183f3a20288cb88270312020c021501a9b08217f9e818ad9a01ac888c01e5cfcd0185bdad7e030e0280acf832ebc401a3d3a602f6ceea3ddb893d031001001b809b188af118cfac01e4d8a001e5cfcd0185dfbf7e030b0c8e8a02d480880197889606d6ad01a7c69f5d03160280030d0280030102d483f301978c8106da9801a7cdf51d030d0280030514f6d401a7f6fb5495c902b3aae80196c1bc3e03020223019f8534f98402fc9fd20fb39a0f03000480030403ef9c62e782729ebf02be8ce501f6f6a502ae0317018dadb501abd69a2d81c307030f30ef9e69febd6dd2f101acaab062ca991f036001e8d39501bfcad534b8a67eae862083ec70f68814b9ff7f03210280032d0180030101acdff42b98c624d3e001c59ce035030603ffdd62c4f0729ebf02bdead301f6f6a501ae031809d7963580e31fa1ef4294c001e1d1f11fe78e01cf031b020219f4c379fbb801c4f2ad2accde2ed4e950eff9019f0310020d020204800312020e1188b04db0bb51a2f32b87e701f1bedc018ebe5f0306229bf374f5a701c8c7da02d98dc301b299f94f03000ee5a421ffc202aef3f90e90a602d0d3d76d) (W 0xb001e7f3d502ed030002000200020402000201022902340260022402090210010008800303020c012a021d0396b542adde7f96c548adf07fb0ed0be8d267e2d105cf0310020d0480031302000185bba2038ccf14fc8254c3a365d7d11f030701858dea01fedfb71bbc01ffc6b51ddfe937036102800305048003006ac57edfea01aa85a201baf501c0b301bbfce101d2ecc201bf0317021602180203021f024d0280032a020308800302025d01ff8fbf1f8bb87f8bc829f5a409fff30a95f12481ac50efa3079f03760204048003090880031d7ee59601fee58e70d5f75688e957b8e054f3d732a4ff04ef03000880030302000200021802000219528604d28c03feda8e2a9eee78b6886b03003edc04bee203fec6e429f89a78b6883b03212ab67f858c1f85c65ab0d7109e9f54b4910eac8003db03000880032d02150126022f010602001f98db3ffffa2af5a654ebf55cd3a60d92ff01af031902170480031502250116021502150480030a020b020502110110023e022a0110012801bf9006e8c2028bc7f901fee8e20191d3911bf5b002f30321011b010803b1ad04c58c0f97ef01aab1b97c82c0079ff75998fe02df03120201014707a5a03ef2ab09ccde1ef2a42cde9a0f82b352fa8c02fedded07cf030b0185c1ed01aab9c740e28001d59084019303070185acad01aaa4877efab440ccc001d4e58402a703010185)) (W 0xd11ad7d11e96fb7f030a010c01d8968f0f8fd601b5bfc26ed38c04e9f902a703000ee4a2028bf8a225f49401f9a9ca07d3ff018dc3d53f030601d7fba80284afe51ef4c00ef4ef04b4ab6d0310010401180fe8dc7fba7f82ba13f9d002ea88a440fef402cf031201d892e617dafd0f8cad29f5ea01b5b8f004829001b7030102100280030c0160020a0201c03ed9e51edac301b502bbadbc01c8f1d64f032802151ee0e10ee19029cacd02ad9f8c019d8acc63ecd9019f031601a6aa1ecd837ecd930ecdb2028be1b2019cf6ee63d8fb3ffec203f7030302d0c903e8f101feb6c31eb781039ee49764f3f70182b5bf03b70302010a08800300011108800357021e020c01fef7ca02f7a901fefda905fca86d90e301cb0316088003011efda47efdb40efdd3028c91d329e79019a6da14d49b5ec4e403f7032101febbf9208e9d02febee10182bacc01a903190201020c021d0228010801110104021702c7e602fecaef7ec7f601fecde64daaa101b903380276021c020180015d0201ef03feb4b806b3f601a484d454d2df4fa5e202b30301cc02d5adc036e19e02a6809c07c28301930319022d014102040209020a0200024902d59cff36e19e02a5df9a07a1814b0302a80201cd02800301d5020e7eb697368709febc649a813ea5b23fc9de01bcf7c57f0301048003000155022f0480033d0280033c7f97946bdac009f1dc)))) (B (B (B (B (W 0x987f030b021e0be358cfd31f8be702bbd42addd42bb5d00181f2ef0192e3b501ff0316018497d67ef7901ef79002a6fd2ac8fd2ba0f90181de987f03010180030501800314025301a98f890194c10280bbd801f491cc1b03000237020c010302800369018003790201bd013a020b0226021d01eb96a91eb5f502dcdadd67a0ae53030a01fee8893fdf14d0df14fcdd01858dca019de9f334b0be7f03213eccd00486e60491e401d2898e3781b125afd002d3f7ab01bf0301e70180030a55d69002cd9bfd6ec4e307031a020115a84ebbef20c0f04e868e01adebd92f032601800336018103030288c89b01afa4af03030d02010280030004810300020801810348028003430481030802090210028103277f80eb0195f9a974b4a70187fcef27032701810305400320018103390180031f028003480281032b02810307028bcbd40af4b514e8c333fdfe018abdef018f031c02750201d2021702287edcbf1edcbf018097a205acff0afe1f9cfe028ba8817f034f17b5cd33bceb0289b2dc028adaf80185bec674dfe53f034e02000201800202ce026e0598de4dc6880388afa201a4bf2b031501800309020195021502430259018003001ef3e70ef49602bdb6dc398ddb3a83854ec1c801bd030512dc8402b9bc02c0e641fae2688ca433c3c03f0301014202430201b60180030802010181030b02fb830184fb83019dbbc433) (W 0x87f302e288e45703123cd201c5929301ede1d207030b0203048003040207010702800301b50480035d013e02000230020302120206e8020a02fefee536ddca090301e80277021754dafe06ad1997c60290f19c0f0308027c7eaa8b02dbb1d153fecc06c0fd029094ea6b03020202021c020002070204024b3de504ab8502fde067c2ca028ac78c018f032a0100022401110258020201000202c9020002180208024a3b8ebb2e9a8310eb9c55eabb2efa8503db9a9d5f0301e6020b02660201af0205023c0119010b02fed2c5029fcbe7018a96b40b0301a20203ce021a02fefd9506ecac6bdb9c4995d7170327021202281484ad02fedbb51d9fd12ee7e801919bfc6b03028a022229c4c816dbba67cc02a5afd30199e1fc6b0304010a0112028003000280033d7edcb716dd861cc29529c69474f3c7028a8ab801eb0324010b3ec3a77ec69f02d5928b01e47b89920184e9813f0362023d020a0201810480033002710243020e01470200023c020c0211026a0248021c02018802018741d6c619efed14ac920ec3d701a8b2e003d2b09201f603019b0202f4048003040280030c048003087f89bf0dd68116f28d06bff817a28e0198c6e501cf03477eeed440c6e003a8b88715030e0401021204800372020e048003018b1f8ba93f8ce501aab2db26bfc63dae9e1fcbe87d88b101ef03000104020b02033f95b80b89df0bc2)) (W 0x917703287efb8754f9f64290a8019e9abe2ac9fd269f837d0300028003010101981efdab3a9ed101aaff910185abf5569f9f0cb9fa3f031d1f879e01ab89840185b5e856a9920488cb4aa1b75f030f021b020f1bc6c702d5f9c4028ad38c01acb9e018ef962f031301070200022b010d02020103011f0180031202270201026001fefafa1ef6f701d3f18120a6b105d59e018f030702800377010101170100012c01feac8218b69303c70192e7f601a2e5e901d5f5ee019f032f0101010f0104021201003ec5d113bcb402c495fb07a38e40f28248f0fb6aaacf7f030602340111020902800309021120cbd346b1c30e90b102ec8ebb1d03170c99db5698e6309fcf01d5b7f50f0305021c020d19d7d7028b85b91ade0185a4e2199ddd028f03000bdff40289dbc70184eac703ac95961b03120206023e0206021b3ea9f70f8ede2691a3099d9301c3c5f001cfe9a801dc8fa901f703000180031e07a59114b4df02bdb5d95694d85492c23d03164003021ee0b514a2b002bda3aa5682a931dafd2f035f6cacae039785b102e58d9107030f0207021c0201df0101930123020701acd5b34dd0823febf601bcd4bd02a2d7855d035c02310235026a33c3aa35b627cab002b588a8689cf82f033c02019c02570125021d0207020010f0b209bad001d590b51303216defdc01cad7f80303620225020f7effae1effae3f80ea2ded)) (B (B (W 0x342028d9601d6c4830184f0be1693fc4095fa01cfb5b36f037f01770128026803fececd01fdfa0181b5950d030d0225022d022e0201b80fdbc301ab958a5385ca02850339022d02330219020e022201fef9ab428bfe11a9c12a80d313fce3730347029cdd7e9c9301fea283019da4dc028ae7c81989a15f030d0178024c0248010c0101ca06b4ef09a79f02fbc0d903c8cbbb33031e7eb6d301acdcd75eca9d14d5e413faa70397ce813f03650209020e30ddee34dfd00fe8018b86c101b3919e1ebea73f030034c1c02983a826a5b1028b90f401fb8aa35d030469e7dc06a5f8488d4dafbf04a3c3963d030906b2d201c6a4f701d6abfd0aa6b401a2b2e966ec967703066aa2870182b853c2a701b2d7ac24a602818cf95f030401810316400342020d02039559d09a2693ac4a9701fe8d8553b4fc1f037f078a8701cad97f8c9604c495019eeda16dfd9f01bb030f0180030141030d0481031902810301a00280030b0280032b0281030d0281030102800300028003480281030b0181030901810360018003017ee5f301a59503e58a09d88101cfc5853703050281032640030102064003374003240281031f018103330180030c018003330181030b0181033240030106ecc17eeed046feaf66cecc019df5b241ffb51fd285438bfb01ff0314078b9f05dbcd7f8dae04c5ad01a9c58a429e931ff0e37f033e7efd98718a) (W 0x99020a0201810218021f02019b0480031f02550209020604800336020a02020200022801ad9de45edcf87eda8901fedff920a5cb4dbcb4038f0336044d0219021d02070201d70880033001180200021f2eeae702d5bbf41ee9ac3eeae801839bdb57030013f1c32ebdee3caf3ebcb77ebfaf0fa29802dc8bcd02888af503df03070201ce44d43ec4dc7ec7d40faabd02dc93f202889bbf019f033202130223020402390201ae04c6c6028cc204fd9c0185bb8118c6cb37034302550bdfe5028be8d801d4fe9e0703040bc8bf028bdd8501d4e6f8070311088003010480030302040202a5020c020202112f808704e1be0185ad9208f1af18a0b42f030101dca12f80d904e2e20185ade418ac910197030201e4f62f89ae04f48c0185b6b918a0b401a703035ef4de0bac9b028bcef301aca7b030c0e94f03005fa3a40c89a7028bfdb930c0e92d030304dbc95fa4b90c8bd1028bfece339eaf01970309088003052ef7b204d0940185a4bd558dde18a0b44f03225f98ae028bf2c33cb4a41303055f8cc1028be6d63c9cca0b030d020a020d2ef0f601859e811ce3d01303240adb9703afcdac018589b20b030403affcb20185a0f514dae807030a01ad92b30acef803afb4ee0184fd93018b0301c2021c0200021f0880030e048003018c08cadc01bee4b402deb519faaa0395da9c37030108bac801bed4a019da820395da9c)) (W 0xd6a603fb03019301feabaf1ffdd301feb18e03e59d01b0b0fd52f3de01cf030405ef0fef8f04bffb7db79e42cbf601a9bfd84185ab01fd03200ac4fd01fec58101858f892a95eb01bc9c981ebc8077030316daf855fcd502fa89af130303028bfce8568aad18fd8465f1ce17036c14abce01adbdd33af9c122faef01c5b5d64f033d01acbbd801a9869e02fdfaf656c7aa390305020c02fe85bc03bcc202d49f924cff97170338028bbedc46d3a20ebabe03edf3d94b033202800300028bf09f55fde4148dd468d5c27ed5c03b030401022abcde07a0b51eebe854b2fb6b889e52d0e90288e9c301ef0361016a01040261010942838a01fede9f09d29d0286dbe71d0301a70180033c4003550205020a027a020102700203020f0212023a0201df0246026e7edaa82eabd502aaa0d9430343020541e0d903cbfa9d47bbf102bfd2069af437032c06e8ff03fcc2f91fc6b013030f020602020203eb0203840206c00203fb02190201a802160201f10201e002040202b140033b0201880101940200025d01feb2f33eb2f355d6ce17e9e803acb5e201b9032e02019e01276788b52ae99802f5e001add9ce019cbcd61f035501540200020a7ee69701d784f766875689ea57b9e127b2ed5f034402028a01fee1f402a197ce04a4923c9ad47ee4cb019703067ed7d201efed8020a39435babe0180d9d34db9fd6f0300010f7f84b4))) (B (B (B (W 0x8ae60197d1cc70dbd8038f03040280030c20aa865682c35e81ad01a9b5f853030001ad9aa001bd97f302d4818a23030042a0a056afa45eae8e01a9e2d901a30305020f01723f97e003b0ef04d1e701e090d73595ca1bbea702bd0300048003030fdcfc04b2af02f8a02dc1fd01e298c901c70300048103000480034102171fb3af01b69ec80df3b602e6e5830f030e0281030a028103240202020001988101febb9b01d6b2c201bbbbed708b8e03870311021809cbfc6ad3c86ad3c209a3ea038493f12f031002800329028103080281031a0281033b01d588a601e5eb900303080281030301810304048103000280035a02800307040301810300028103157f88a707bac570bee26b83fb38a6fb5b03041eeddd018593bb01adb1c469d9d9019ce68d01b303080181030102f2ec06d9d606d9b503a6c99202cc84d4018f0304048103020281031f048103150181030002800316028003000481030b028103030481030f0280032241dcff01ad8df976bd9e02d2c6f04b03001ffcdc55d5991795a80395c0bd02bafbff018f0314028103000181031c028003000480030104810316018003090181032b6a9a2aaec902ddcf69b9c501a5b38e019b0300018103030281030c028003050280030d0281033e0281037204800349025202810301cc02360281032b0281030402800303028003170281030a02800300028003030180) (W 0x6c02000200020002000200020002010200020302000203020302000200020602010218020002000215021b0201bc0202022329c78302fee8db01ac808531035e02100201028b95ce02d588cc01abb2f90b0312020502100228023c02020fbbcd01fed5f409b09b01ad99bd02cda6ed08c1f9770303ab0276025e025a0208178bcd038aee7b8cfd01adced8270301a4020f0119025c011720ca8501aaa7a9019ae1d43fbecf4cdeda0197031c020c020280015e0248088003290268022b0201af0212022a020229f581028bea92048fcd01fc888b33ef9a05c303080218022329eaac028bdfbd03faa301fc888b33d9f002e303010205020f0212020814c6d00185c19801bcebeb7fa48a198feb058703110205027f020102000206020002033ed9ed06d9f529c48b16c2c316f2c404f4edbd038f03029a29b0d5028ba5e601fecab301ff8f8039d19101ab030029e4a2028bd9b301fefe803a84de55033a01aaaefb3f86e201fa93c6150315020e01aab6963f8dfd01fa9ae1450333020a021d020608800313022808800300017a569a9c78ab028bd7de01aaa1c104f2be04febe019cbd9d05af0301aa02100ad49a54b4b83ee58a04cf8d3edff3029be7e301f9e9b403cf033c04fb9829eba73a93f201c9dd3a91a672b4db01c5f2fd61b5c3079f030354e5e702a7a2ac59f0b8128ef033030054c0fb3ef1cd3eecb6029bf4)) (W 0xc503e5fa02f3de9b02e9c3f402be03000107010b010d021202070235020301800340023d024e020a0216020102120203020a02410201b10216020502170200024d02010201c602ab9753ffe401a8a203d4f9d9028af6dc01a70302e90222020c0880032a01bd958a4f9532b88504bc8d912ca1b50593030029d1d3028bc7c403a6aca423031c0206020f020387043502710239018592f424a1c60491be02d6aff21703040234024a0201025102180235021402100f8de229f79f0185bbfd0a9de00985f701b39ff24eb0d77f03107ed0c00183adf10186d6bd38b8fc1703100447020201010118022a020c06dfdc02d5aebd41f6e91eaefa03dbe672f0830ca9f87f030101800367020a02c0f0f40196c5ea05031f011b021a018003018b0200020802500217022e02000201ea02477ed98058f047e5fc0fbed94e9d9c2a9ad202fdeeea02df030b02c09c7ec0ac01b0e6a301d1edcb01e69e9501858dce01af0348024401000280030d0f8b8714d2b903939df806d7ab0187030e0100019f9bba7eec8a34d0b4019df4d301b2a59d3e032b02440180033d020184026b027202337ee2b3018591807dc6e92ea4961d0308020188013b01160202020193021e0480031e02800319010186028003310480030017e4c302bbf7920193d2fc02e2b3860f034e048003083a9ab302a53f82a834a78e018fa0fd5881aa01d7030f0480)) (B (W 0x80d30183d4a0028c82d31aae975b030702040206020402050204020102080207020d027b0480032b028b81897eb5ca0197c7d43d9fe13ef6846df492019f0347020402050209020e02a4a7ad03f5b247cf8b0499f5cf530308010f028b96c87ecb9201fecb8a23dabe22fd9e7a95ca039b03057ed7be1ed7be228fdf028ba380029cd39f75030b0185c3c17f9de21f9de208d68f54ca971fdea11ac6984692ae05f703097eff8f29f4c001a9d7f10c80870686950185a4e11dcb9674e3c202ff032f01ff90e012ac9d54bcf755e8fc7ef89201b6030601fee29a489af7548eb155bab648acad01f6dd8502b70351048003050280031c0ffda37f98d72a81a401a9f1b90c808706b9a51df1c27589ee06bf0301cb020201d6f0874289fa72d3c3018ed0b017036c0480031e02200fcdd101fee8fd3ee8fd11d9d901a9c1e73fe9fd35b9e9018cd29504ff033a02031ec2f002c2f434c18b0fa7c805c99bc1028f032b020f026a021e02030200020f0880034404c3f30799a0019f8ca338f8cd01d7a193049e0301db020a0226020002019604800300088003030480030301060101010f010005d2981499eb24889b01b3a7ef028aa98601ebdf01cf030d1ed0ce0bf6e4298689028afbb20181c5ed73031601090254299b847fc5e9028b90ad0186036f020048b0ed7ff0957ce4cf43032d0217021a0201020018936b94d241c3) (W 0xd10218026401560100010708800302ba048003007f91b60591bd1f91a754e5f71487d903ffce20bbfd019ff4b503fd03110269011301fefd893efd8901e28ed33ffe8956030e021802018205c7dc01aa8cf101a4b5855e86c53fa48b01b603091f9eee01aac8900185e9810b939919ce980bab9928ceb425eef1079f03680795d54fac980ea3ce22d2c9028197d60196d1b17d03050480031302081080030810800303088003070200020f0a81f91080d31f8fcc08cfa002f2e1ec7fbbc508cc9a02fd030004d0840f96ee02cc9e0396f401b9dfe101d58cd93ed3e304fd030b0880030d0fc1d13bf401fedcbf029faefc0499fe02baf89002af03000200023c021207d0f87f9eaf018fd5d6018096c0019d9ca6048f0312059f9a0fa5850fa8a401c6bda202e8cc459201c4c7da08df032b023c1f99f30799ff06f0eb01da8e03a1e5d12f0303021f0480030002c1eae83de6f110c1d557e8950f030402c1eae83defe74286dd26b0be1b0331021334dac6049bba99019ec9c524919a47030003b0bf82028c90a54ebeae10bbe50187031754f5c242c5fa059b860c89ff05a78613f8d402879ed7059f030f025e01a9ecc843a25de69c5fa6a202b890b90387034e0224021602090480030d02040cb0c22ee9df01abf6d4289cba4b0300028003055f92da018fe041f2b702daebe20f0320020302055f948001918641f3dd02))))) (B (B (B (B (B (W 0xa3f6bc3d8bc6019703590180030906ccab7f87ff22f18410f9a6018092d803b3f2fe3f0301a1011301fee0fc60f41eefe903ac922bd8c80593aa3f0308020c1ea906dea401fedec423b8bb02c6f8a018a7dd01db03013ec3da01fec3fa0191acb72ffdad01e9ed970184e9bb02db03007ea5df47d9fd02d4c2b472fe8f01e8fb9c5b0301910203b104800300048003040180032d020702ebeaa05ef98a02f6931fa1ef2d036d01170280031b3f84852f85bc7f848154cb947e8fa34296ee01e703018402d2ae03fed2e80db2b901b494cd2586e101ab0301fa04800302fe01bebfcf3eb9d101feb9f10191a2ae2ff3a40184dfb201d703283ebab22ebbe902a48be861add5028b85f001c703028d3ef3ef01fef48f0191dccc30adc2018599d001ad030c0203b001acba01c9b8f3018af1e741a0c44703010b91cd119e48c5cd68cbe1028add8301e303028f0480036e02060215025303a4b901aa95b61f878902dc939b018b0302930880034d0480033504800314020f020b018003740157024a0280031a021102800301883ec7893ec7860294e29c02a497be1e0335020b02460132011702fca201f9ad11a9ad54968601a389a0028bc7e7019f032002000191d6a008bed901eac0e9018593a40f03050180030a6af18d01aaf8a5029288b008afa40185ff961f03290180031201858be229bfce55ef8d5db8e740b6bb3703) (W 0xf828e09f69a01e8d2b801aa9eb65390f503ee03023f98fa1f99d81581f0028bf68f358a9a29a8b501b703280214020102d7b2b03e9fd701f7f39306fe01b2c4df08b3d6019f030f0202020002050216048003000203021d02031483870abcc00aabc50497f49b01f987a05b0300020302087f9f7f829f56a3820fe5884de7e201d8dfeb3dd9c702ef031429b4dd7ed0c855f1ab0fb3b157a1a202fde3c25f03001494a73ee29d2ab2ce0793d12694fe02958ca801beabda01bf030e018003080201020202d4f5f9028be59803032102070205021e0280034701bebdf07ebfac55e08f0fa2954da4ef01a1b4ec5f031d0ed8d01edad00286d6f21986e201ffb9a363e0c4019f0302020002020203020001e9a68a1ed9920286d5b41985a40190f29b018f0303020a03d3bdf81ea0873bfeb735a1fa02a0b0ca01cb031602b9dab0029f9cff0198b48c07035101fcf7a3428ac502a092f702f7a401ee8e2f03021eabfd0184dac30480e8813dd1e147030904800302020b020b020202410490da04988ba601a9edd35df1dc02870318022a0481e2d93eccb90303080204021c020002150227028bdea554cfbc0181aa9f07030102020200022506ef94028bcca74cbdc70281c5e71703097ff4fc308a8101f596fc018a8f962ab6937fb3e352a0ce7f030001fef3fb01ffefbd1ea4ad13030c7ea6eb03ef83b401bfef800ba2ac)) (W 0x28103481eda84028bb7976ae19903ae9c17030e02800300028003181ee9e826f4a00eea97018598b2019d93d363f5e00189bf9601f7030b41034372af890184c5a001fe99e0018bbea64ad58611d6de3f030105adae7ec89d0ec68f0184f5ed4b9ff8018ab9d2289cba53f0e501ff03027ec5850ec2f70184f2d501d5d39a019defed53edcd03c7030502020ec9920184f8f03eca920184c19552b9b755dc9b19bb8f018fe98901ff030002800302020b020c02080204970231020183022a020d010a027d0202022b0201ab01fe9fa101c7ad08ec9a7fa09601e3bbcf3b0332048003317a92ad0294b809b9a55bd7fc31ef8909d8cc3f031e0206025b0257010801ff8aff13bfd9198fde0191cccb45efe73b0308020e01fed2c601a49bb1189eec01ff9fa60cf9ef3d030c1993a401a58fe9029eedb30703260103026c1f82eb60fad45ab9029d989e54c1cc3b03007ef0ea0b9ec30280f0ea519ce6018ee1922f030702c08603fecc8940dde773a3bb1b0323021402bf91f13380fc01c4fc8813030e02bee59601e3f0d901ccc3e938c5c82b03060180031b40030402097ef79d018c9df34bb4d312b6ab2703017eeceb11dade55fde6019ebfb95495b3018f03003ecfa4018bf7884b8de855e1ad128fc001d1aaad3f0318020202000203028003011ebdc82089962585d901ace3db0197f6f701a992f501af03000480)) (B (B (W 0x10480032a0200020901100110022a02000228048103000481032f0118022702110105011001260280030302810346028103190281033f04810300048103003f978618a9a201ff97a613888f27bee45ba7ae02d703020281030e028003010281031702810306048003000480037602140280033501450102010901290201c502fef1fb46ecd10eeef47595a80ef0f0670301ca0231020197025647908069ec0dced202bbb9f775bf8203cde9019f0320015919acff09dfde05d78f01ffd9a10acad10fb5c202afd5c603bd031509fd9a01d394f40692870280949915c9b004f1db57a29303bd03267ebbdd0de003ace5a501d1afff01a303150207048003220107010001140102010001fdb68f0ccce402fdb4f70d032101fcf4cb3eb8a20ccce42a899403dcef843d03104781ad5b990dbfff01d6d4973df7f86896a35f030401490153041501d2fac91a88fb01fef2e95bf7e8019503021aa4ca01ff8eb83f8aa85c93b72d030b013c01d89c8b01d2d5b206c9ca1ec9be39ddca018d8db516b1d17f03100201aa01fec2aa35d28d33e3935cfcf701b084d93703028e0201ff010401019302ba96ee0ebfa00482c3a235d0c73303018f025f012f7ecac202cabc5ac4da7acccb7ca2ee0184f09e3f030f040282019cabb23ebfd2028b8b8f06bfda6abc892a90c46c95db01df03090edad52695af01d6d3b355fcaa01da86d8) (W 0xd70289bc8c02a7031c020002000204020e020702220201020c0202020c0202d00244022d024902080248010b01fecbe53ecbc80288a9a40185032d0201020302101797b33f96dc029c9ecc01a3dce54b03000201020a178cef3f8c98029c948801a3c7dd2b0348021455ec9c5ecda501a0f901fd8ddd0d91028ba7bb3b9184039f030101311eb8d001acfcb729a2f40396dfad0184e7966aa1fa038f0313022802dbf0e3149ea101cbafd74280b234aaca028f0310020a022f011a03feb9d406b99213eea601cbafd741d0b709adb033cad401bf0301c3020c08800302022d020402120480037d012c0201c60280030039bced01feecc001cbafd74283c509e0be34b0f05f032902019a0201b03ee8e52eea9c7ee8e10fcec73eea9d149df002dbf0b412c1ab03bf0369020f7eeb9b2eecca01feeb9320b6df7eee8b29d5b101c892269ca803bf030301007f98e95f9bd820e4ad7f9bd92a82ff01f5e026c9f601bf0301fe02280200020280028003029a0101a5010612b38a01bee0ba1edabf02d5acf0018d9eb602ab030001090880033115858902ffa8cb48fadb04a180650305011d0133022f5ee7d341fbfd7ee4e401feead454b9a1049ee34dc78f02bf0301ac020396024102600eca900acabd3eca9102f0d7e501bbf3a93b030e0880031b010f21ed028bbf8e02dbe9be33e6ca12adc224f4f102eb0301c80201f301)) (W 0x32102800326018003380201b6021904800320026902018f02000201ec021002270201c6019ee001d898ec0bd7c201b2d2c367eddb3b030b01fed5d862a501d7dcb10bd7c201b1d9cd66f4e502f5032d0202ac038a927ef0e917af8402e6beab01d0f4dc7303060480030701ff81c1018e8e3f81b90bd7c201b2b19f02d1f067ccb705e70362048003200201aa7ee2b901d7e79e3ee0bd0bd7c241f7da01b1efa7678abf03f5030f7eeaee0ee8ea01d7efd33ee8f20bd7c242808f01b28091679ba905fb030201fed1d701d7d8b03ed1cf0bd7c241e8ec01b1d1cb66ece303db032154f98c01d7c5c93ebee801fec2e841d685729ed77b0301950201b30205fb15efbb01d886ee3f808d0bd7c201b2aec767c9df01eb03080202cb02c9917ec9a101c69c0493b6d2170301e404d9e03efdf67df33cfefa2ecfb002898e8001af030c022a0207026701d7fa923ef3b10bd7c2428ace01b2958f67b0a77b031802007eccce17af840184fb8802e5f5f50fd5b701d0aca67703018b02020200020c02300201bb0207021404800375020c01bed4d93ecedb2296ae01fecefb028babf01debc903b90301a1018cd70f94e33f8cdf08f6810182e8c101fa96e25f03510201020502020204138b1f938f01edbec81e9cb71fd3ce01d2aaa902dd03018602110201a102210200020102060203020002000208020102062eea8201fee8cb))) (B (B (B (W 0xf2a81281bc0185a3f554a8e201af0300028103050494980ee49501fee8b309d8b1018589fe40af9d01db031b0ee5833ee68301858aec40b08b01d1d7eb570300048103120480030a0481030902800301ba01800301fa027f0247048003010280030401800326010003ab81dd0afec51ebe9a19e18101e0c0b313c7e45f0300010803aaec980ae9801ea8d519cbbc01e0aaee13b29f3f031c048003080180030902800301b42ad08b1eff95019ea8eb02cbe5cd1fd6f60297031d5686ca7ee4e564d502be9ebd01858ab73faded03c7031a3f8fbf0fb73dfa019ec9b7028bdafd1fd6f6038f031f0201930480033e020002030200020a0eddb10386b514c5ee018ec6cf038ca8d170e5d25f03000185a33f85ab0cf0d901e2aa02b1ef800185ab8501be03020201ab0fa39301febed901e599f801ad82a258b88b04c5c25f0374010301262ac1ed1ef0f7019e8caf02cbc9911fd6f60197031e55f5be7ed3d902bdfca50184f9ab3faded01c703173f838831c3019eb0c9028bcec61fd6f6018f0362028003230218020c02100281032a021f02010223020d04800304028003050280031a04810300028103050281032c0280031306ea847eb7e626ce8102ffa99509abf43eb7d9298d8501fb03000280030a028103020281031004810301b1028003020281031003ca20cd831f83ce4fb0a1328d019eb1dd01e6afbf01f70301) (W 0x20f0201dd02080201a0020d02018702800366021a02016fbb20bb8f3eefc356939e02d5a39a5b032502020280031d04800321020d2f825ffb13d7c606a2bd29f39f03eabb36f1d27f03403f82917f828d12efb901aaac963f83c930cc2bc3c461aedf02ff030b06e2c601fee2e6019dcdc754b7cc41f9eb09d6e46d9c8001fe03130208020199020301fed6a402efca01ae3ed6874e8bc455f7f95ce8fc25baca01ff030901fed6de01e83ed6c114e69f6ef8ba55f8b347e9da01bf036c0280030d021502507ee4c902e4c301d4cbaf67a58515b1e41f032902581795b101e6e888028bd8e13e83e81e030002800301010f0101c814b7cf56a4b07f85bb039ff05885b201c2e4c801cf0356022c4defcd02baa50184ea807ebab501a9e3dc01ad81ec77eb9801fe030c02070208020802564da5c801eecbe5358ce5038bdf961703230101860180033d028003151eb6bf03e3d801acfaa60eb6bb02bc8cbe0aaaea0184e58501dba9b003df030001bed202dbefda06e884019dd38504e29b41ffa96da1be039f034f01051f94d37f94e3048ffe29febf0185c39d56b6c74f8adc01f703760228021c3ef9f078dce212e79843dce902b798d467030c048003040207020d0200020306ced954c0d503d690cb02dae5a101c5034f0480030002240101970230021e0106021d023e0201a20224021d02018f02280201e702180162)) (W 0x2030201022f02060101a77debbe7ec0967b9be55adb8601f089926703193f83be2ad5a754cacd7e8edc018ac3f9019e0301823ed6877bb1de01a9e4ae5af0ff01f09f8b11c4b63f03077ed3ca549ad27baf995aeeba01f09cc601ce0301ac024705dd923efab8158157bfce07ff892f030201018002410203020002010227021a0221024d02010238028be1d5169034cee401de8c3dc7bd02a703605483e101febcd13ebcd155e0ac01c5faf20184e2ab5c9bae03af030001b2bddb3efa9c569df70180cd8f5d96c45703650a919c05ecc99d0303650278428bd001fef8ff019cfa9b4cd3ff4b032d02000223022b048003053ef1ab039ce302bbf481019aa7e50287030c0e85a703bfa302bc96c1018cb3de0f0307020a0e888702bc99a1018cb2ae07031404800300020b18ab9e0287839673ca8d1303000f80fe0f868002c5a2c57ffa9a1b03060262021d0244020602120200023a03b8cd01febccc0ac1a60183c1cb0184e28d4087ab01e7031e02020201a306d7bc01fed7dc52f7b918a0f502c0b6855b0317024e0280031d020602100408021b020302000251021502800347020302510114010a020702010207021902dbe6d4028dafea03032202017f8a9e01d2e2f40284ee8e0b035c041a02130201b11fd48e0aec9c0293bdc7428af24b031b02610280031a016a020402000213021b021a55bcef7fec870497b0)) (B (B (W 0xd3b10297030a088003487ef8d00b88b56af4ff02d2949d33d684049b03140222088003160102b201640280032001040480030201dc939a0ae6e4019f849e41d69a2703000214021b020702090137022602004ce6e101ff9adc1a99cb569feb0b93f230d1e902e7030b020b03fecfa819cdf57bb30289d6bb2b0300021e048003000200020002010200020b020202030214020b021302357f80f44293d729f5b301a9d9d60c80870689df1dcdee74e69a02ff030e06eae101feb8d301d6b1b103c2a90282ac8501cb032c0203ca026f0209022601fed4d309a9fa089bac01d6cdb176e8ad7503030127026402110203028003070106011a021f0187822ad0c7468d9802b2fcd709d999308a9d02bd030955c8ee04d4ff9724fc8a01bced9f27031301a99bfe14a7ed0282d3ca01978798078aa53be6d46f030801edf33f98ca3596e168efb33683ca14969001c3a7c906af031707b1db09d4f47fad02bef4f472af873dee01db03018c04bdbc7f92e920dc926b8f9803a2c06ce8ea29efcc5690d607af0300010601fed8b441eb8701d6d1920481eb1ef8b468939e01d7031e20be9b40ffb97ff5e359e5c547034729d988419bcd018083ed0d978c018b032c0480030a020c0122020199010e0119088003020480031a022e12a4a514e19e3fd8b4019ab4ae1b036d2adb980190fd01d789fb1fb19d68cc87029b032260eddc2a) (W 0x5581bd09c5a83fea812cb8d90f03084ebf965692ee0ad6d940fbb26af4d201f2edb33f03242a94cb0fab97029fedc92e94ae01b9e1f03b030b01d7a3fc0fe89a2ed1b101ba9ef363030973999034fb9101858fb92eaad101b9f8933703001ff9c66aecf45dcbf402f4e6f91b0300568ffb20bd926bb0c05e8fc001b3f8ef3b032f011d55e8d52095ec6b899a5de89a019bf68901b3d1c97703060fdfbd35999452a2ec019cd3a101aa8ab4670320022901723ebea503d7dea101f4a1da03f7bd0f03000101947ef2f301aa9c9a01adbaaa1bacd501aaaea6370304ec020002180217010a017601030101d57f8b931f8b8f09e5db7f8d8f02e6855da9a86fed01d29bfc07bb0312088003393ee5a314)) (W 0x1b4f3f47c98963703100880031802fada9e079be525ff8301aadbf61b032b1f8fbd0a92a201b892e801c8d3e92d03321595ca4bb7c702d5a8fa1eb7bd72d5a002a19de201e70301013804800300020001acffde59c901fedde101a99e8d66dd07bfa86afb0185a1c503fb03000ef88554ccb503e9de5bb9db02ecb1b164a9f401db03140480030302030280030b028003000189f2b341ecb00d86ef759eb902a4d39910e1a05f03040880030e0480030801feffc904ace63effc93e8601e293d34080c904d3f426b0de05df0300048003190203d6023d0271020202038d02500280030e01bc93d602d5b9b903819601e3f90eb79c019195ad02bb0317021a022c011601250109048003480209026029f59301adb1827f8cf502c7a914bb920185e7c26f032d01d1a902c101fefee70ecbc6028d98ff4f82db01af031601120200078afa028badee519ea5230302010101ab9b01fed8d90e81eb028ccce30280e4f8018f031b02171ef2f942988154c7c47ef4f911fe974bead201adf0a526b89e03f7031502017f93c904beea0185dbdd26d3e56baf9973c4a101eb0308020b0101a8023502260201023a01125efbbb01b0a9b857f9a001aa99ae57cf9201b30306048003005eecb401b08baa57db9201aa99ae57c08b730344020f02050206023001220205026909d6f7028c90dc2cc7f522929b01c78feb790301a2012301)))) (B (B (B (B (W 0xd4ad04970333020902019329b4a702f7a25e8b02e8e1f704fc8302948d8402b703380212020c66a67ed9eb03cef28007abfa01bd9b990497035808800307020f018598d20ef2f0388fbb14dbad06faf801d284bc66b0ba02ef030501532a8af602b9fc6ab6c67fbafd01d183f90b9ed95487cf03af033202340201810223014c400301019ba7019c8c9c01e5ae950b031e0ec282069df402bcd3e45d84e301b08cc50197035903d29101acbb03dca001e4d1dd1703480180034c018003074003060edea903dfce0cee06c9d401baafbb0afe8801cfbfc97f032c0137012301160181030d0181030002bb8a019ecc8f03dc911dcfa82fa0fc03caa6d63f030b41030841031d41036f4103347eb4c9028afffe08b78a7edcd234b2ab72dcaa7d034c018103130200018103019841c8b801feb5e755d9aa02d3e09c0f031f40032409b91596ed6a859d419caa01eae3c602d1b4b83f030140030a020a01e682c44dcfcc019dccdc0289eebb0f031721030902ffaf0596840184a3f302b898b701cedfaa2f030441030401800301020740030f7f89db1f89d729b0ab04b992419eac01bdc2bb01d7030840030b028103000181030401800305018003004003667385b602d5db468f977ed5eb05b5b90180d7ec01afd0ce7f0329016502800302400308028103020181030802810300018003070181032240030616bcab03a3b1bb0b) (W 0xd5bc01af032a012001fecfdf54a0aa1ecbd809c0930eedb1019c9cde09d69101d286f94bc9cc03ff03181493eb5ed701bee09b5682ba4dc79a0295dfde01bb03230fe3c02a8d14e7dc02baa0f334d5f20198facf77030301fef6d31ef2cc07a4f909e78701e8b4925390f503d60304010402d595bb7ec2f3208ca82a94e037d9bb02838c8f01f60322010b014b01043fd355e3b67081cc0488bdb402a5962f032b0203020a0efaec02d5cda169b3e936ecf5019303010202010f01760ef701e5c92ae0e86bcec4028bdabd52d0e901d7034107ff54acdb02b9fa9401bbf4d64b030053f19602dbabd102b9becf02a0c701bafdcc2f032301018f021f02090111020d021001427f959c2ae78926c9b96bdb86018ad5db1692f701af037002452adba126bdd16bc3b601e1efd952d0e92f031101bec9b103f59255ebd04db0b00295c8f45b03001495ac02b9cec333b19203c492e129a8b52f031c01220280030214b4cb02b9ede214e0c90184f1b601f585b71f0339198b02ba8ba00198e4fc43030002dbbaea02b9cde81cf8980198a7c40f03151ebcb001879e028ae7940181b1cf470313028003090101f8023d01adc390019ccccf06a9bf01bcbbcc0f03330480030204800301a104800303028bcaa97ee329e98956a2c657d2bd5d9fe202d7030102800305023b02004fb9850ed7a202dd9dbf01bdc5c353030027b9be07)) (W 0xe6985f03250280030a0280034e01200480033c7ee4f7018fcffb0fc8d026cb9509d785129bdd3f0302011f0145015501029f0201d2020402220202f602320202ae01fefcc93efcc913cbf03ffdc97da9d0570315026f02800325020102020264020001d6bc8871ff0289d3b560cbb61703146bc734e088028bcad94dabef01adb1af02c70319088003346ab69b06c99e759292019cc3f502dbd8ea0197aca7019f0331022601d6b9ec6fe302e8cdcd01cce61703580207012306b9e90184f0aa0196fbd101a3e0d506c9e802fad79b3f031e021f02190212020902413ed7c402b7c3fc1498f234a0833fd8c46abcc25f035002800304026b026722bcb60184f3f502bd88a055e79f019a8cde3d03240262022b0feea8018ee4ef08c07f8bca0eaf8a01d3030005eb509101fed6a632d7c3530302023201fee78110e2b741fe96019e88ac4ccaca570301800480030555d9b437bf3eb7c7029df0a20f9da83fb8c702fdcdb902f703019004800379018eaef37ed2c801ad96ac4180834b0304020904800315010a010101717f95d31f95d3018ef28044921fd692019ed6cb770324048003700201d0020402050480031e020a021902140201b30274020002030200020c018edaef06febe7ec201fefede4295e30fb2d509f2dc7f030183020802fdd201ff81d601d78f917bfed841fe8b1f030204800304020302060216020302)) (B (B (W 0x3030280033b1eeece0eeeca01f6b419edc302d8b8b90189c48501af03490481030004800308010808800300088003080881030601fec5bf3ec5bf1ad93fc6bf03bbff8137030601ff8b8f04b5b30ea68b01f7e89a4703180480031308800301020f088003060281030a048103160480033b048103180281030a048103435f95c002be9a1a91ba11cbcb02d3cfe101a7032d048103221eef815feac102ef8533dbec0aaaf302c6ccd301e70302028103100480030102011791fc1f91dd1fed9855b5c301b1aaef37030d02180280031704810300028103080281031c028103050281030134c69201beb0b20282fcc601df9cd158d8cf5b031a01feeca2028aa6b53398ca0b03090281030e0288d20388cf1a87c07ee99002d3bbed37031d02010480033b021a0401020202030434020a0481030408810363088003001ef9e051d31fba9f02a3a6d202d39e9e018f03003edfe501fee08501e4bd02c1cc018eddbf02948ac3038f033c020202000b96dc0f96af04a3d001d2d9a801dcd0f155c18f0397031c0215020005998106e48617ce916aadba01fed9fd019703000113020f0210020002070202020f02110204021c020107edea6cbfaf0280f5fb01cb99d90f030f65af14a5c43ee5b75ac903adc0ce019c93ec03cb03130881030f08810300028003290280033c08800305021f02800305020302800302020102800303) (W 0xa240ba8e059b030b0185c3a901aabb837f95d040e3bc1cd8fe01b3030e0107010101c798be01ff9cf83aa3d60291035f028be48862c901ff88d566dcbe7103018c7f97fb0395f901aafffa019892cf02a30303012c021d14cbe816f20f97921fb792028295a57ddaaa03c7030201ecb10195e70192add31bf5b0558bd4019cdad9058f03000386d402ed9e0296d59a09c7d10f89ad02b9f78202af035b0101f202020206020008800313021502000185a698299ef208c7c92fd99b0280f8bf40c6ab02af03350101820200020302d5bcb2028bccfe1eedcb158ff701e6e702c703120208010301000209020b0103020402000107020741fbf621f0b90188abe529031202000e94028bedcb68bcaf0182adf001c303020201010a021302100185aea546cde401acc4df0290d7c9530308020310a2eb4495f202b998cd230302021b07b7ba02cdfe68a350bec92fbe9102dba1f202cf0306021f14dbfa0fce9903a18d61b9ea038783c901c703273af6219e8b0188abe501c4f5ad01d3e1c402c7030a01043fd0b853829602b288b17db88d0283d39306aef102db03290bbb9353cbb40efb9901acbdf90283d39301ab031f078def02dbaad31fefe77dd9c701870309059dbb019beb0192bba31bf5b004d99301e49cf65f033001ee83fa03fea3ae5bf0f404d4f91b0304569af401feeaf20191d7b14e91f822c3fb3703083287)) (W 0x7ee8af6ec7be10f8dc029f0360024f02120edcac3ed6d202d5aae53fd7d20182b4de3fb2ca3f031a3ecc9d02d5a0b001a5f8a30d030e02000f92df0192e154e7e30cc78134fdea0185e2c0019cd7d302fb0358021f7f87bf028187bf019fcec20d031902240226024c01096e920484d22284da6aa1ad3faed241e3e2019c989d01df03190588f17e9db47ea2c101daeaed0497f04f03170480034104800303119cfd01fee0df54b5c502e4c301c3ac8e019ca5b502e703010200088003120202c70198dbbb6588da7d8d02c9c317035b022703b0bdb60184f2936bacaa4303018b02018a01360201e00480030102703eff8e0ee7d303c0cb9b2a0313021e020702000106023a024808800332010401fee1a03ee1a051cff805f78920c1a60288d7f001af0307013f0480030308800307016002018202227eb5dd5dd8d15f98d703cfa6e94b0303026f1f83ee7f85ee5e8ad36fe501adaa8101a2e7ff02eb0307010801d7dfd70185a386148de427bfd70195f8844b939c7d03050ee2be01d7e9a70185acd62df7b4018fd3c844eee07d03000180031c01010ee39301d7e9fc0185adab14988954fd87019682a91deab67f03130258020b3eccf90185978902d59bea53eef969b0e81ecc807b03083f88e60185d2f614bdd427efc70196a7f402e0ca4bc38c01f703050f91b33f91bb0185dbcb2fc7e8018ee0fd02f1f443fc95))) (B (B (B (W 0xaed39261f447030402000204020802d1c214b9f301b19b01bda4b401b0aba93b0312018103060202028003010181030d0280031d0281031401fed7bf3ed7b706d7c72aa8a96199f822aaf315aef502e3bfda06f7036b0281033d048003019d02632ab1e83ee0f63ee2ae2addd501bdc39b02d2ecc2069b030204810307016701fedf8c05af9902deeb01fee4eb0498fa01aed28b01db8b06d6f803df032801bedcdc55fd917edbac589fb97ede9c56d4eb01f3032704810301010301320267020801337e81ce4b56a2c001d5f8e441d8800387030b02030480032904810305048003150280031a028103000480030402810301a70fd7b13ef4d201fef4f21ef5b03fa39e019ccd9a01d7031001febcef02bcce01fec2ce01aeafee5303140281032e1ee6d04be6c01de4ff26c8e20180c19502d2f7fe5f035f022c020a3eccf501fecd951ecdd314cba612bdfe02aa80bc72bcae02df030061fde93e8dd87e90d001a085b402efa7dd37033001800357011404810316011c0185b509f9cd35a10183ebd15e8bc157cefc7703460fc9c312c2a069c7f57fe5e8018b030035da01fea99b1286c868d0c57faa905b030920c89d01d5fa99028180e743032003848201d5d2a50280eced430303d7028003021ed59a0ed5964dcafd4fd4c41badaa19d48f03b1e5f701bf03033f8e801f8df9019cf9c74dafe1358bea0f9e88019f03) (W 0x6c3e21ec3d603af94c901e0c5ef528def019f0311020502000233088003070480030102020210059de501939eb707a3de22efb81b9cc30298f793099703200ed1e73d84a702dd8ac902b8ad9e0f0306020c02010213011d04e9bc01ad8d9703af9ffd06c9bc01c486c65d032b021f088003010480030e08800302f708800301bd0101cc020c3ee9bd0fcfb614e401fee9dd01adada634aba001cbe39c07a70302b1010602d5c0a63eeddc01a6bed12abece17a2d62787c202d70301c202050208020c02410205020f02140275088003160221020004800300020187020e0225022002390b8cf00cc104fda93f8cc454e18e0284adf301f50341020292022202300204020202019f0280030804800301bb0100011a0ed5ac0ad5d902d5aa02f2e6f90191a7e502a9dfba01d7030f54ab8356b63ed6be1282f804cda1b402ea031004050ec4a40ac4d102f2d5f1019185d502a9ceb26703530235088003380200021802777f96b90dd3d807ccb902bbbad00f037d023e0227021a0201021e020e02040880031e02370201021b02020201020002130201c52a86c9548a9c16b6ae35cf03febdd701a29c8803e9037114bafc6acf8814bb8137879001fcb1a84f03010105020902330201890280034014c0f70198a7d70297fdcd49ddee0a80821f030609d2f70af8dd02f3848901ddeacc1b032108800320011e3ecec102d59ff5)) (W 0x8e01060278011d7ef68801ac92a93fb6c27393c055034d021b02800311010b0480037008800301a201020105088003000101990201a3011a010f0101920201a8010101abe3d57eef8e019cc0844281ee4becf267036602010210028bdbd201908c3f909429eab24df8cf33d88202ed03010ee3f906e3f701abf0da02ba868301cee08a02ad0356568b9076da7ef6e001859cbc40c1da01cb03003eb6e503c4adbb5481f901aca1ac270331020402020102028003200180030802427edad714a99b7ce801aae1a50190ebe73b032c027702230217013d0480032b024e014301feb5b954efc553fee5019c869e028b80dd67b08501dd034002d8c2e102b8d9dc3298c10c87d02b037b020102220102010a020102d8ed850e87c376a5d129031202d8a6fe0ac3e002b7d502b5eac178dda65703020480034a02250480030813be13b2a1028a98e001edd0da6303107d8903dcb8458fe4069fa003d0cdf63b0303020f02767ed2d001abc7960bc2ff02a8d28511814f0301900280033f016a022502800309010d04800306022b016802029102130180035c0112025a1ee3da1602a0c0cc36effd08b9dc02fad0a402af03013ec3c804c2f9c26ddff912ec8d0187030602000b02ba88dd01a7d79b02ead50386b901bc91dd5f0304020802010201020302090237021401087ed0c504c393ac0ee0c51385f76bf5e3048f0334021801)) (B (W 0xf2af4aa21fb2ee028bbdf1019eb3a702af033102320211021c0135011f021c02000202025d0203020702360faf1f8fb354bbe839e0a562fcba01eac3a601af032b03fec89753f48c3998c961ed822b0305020e048003216281a603fe88e101d48bb14e89f61b033901c6b0ad3ebea2029b898a01ee893fbfa201b2e2d8770320018003050ed0886acbcc1ef08803c38e9717034b7f89df03a0f201a9e0d0019ea9964cebb401ad03090480032602d3efb702d3e2fe41d0be0183a2c61b03070480032a048003180f95c601a9eebb019eb78120defe02f7987d8ee602b7032904800301ec020302800301be0497c402d3edf102bcfefd019a83bb4d034102200280030501b5c5dc0183d89c0280d89a01b4b7de018703084da7ff038ab9c0030306021502ecceb509defb0193a3d225030409d1b302d3cca102bcddad0199e1eb4d0315021602323efc8950e7b702859ac70185a1ea21acc105aca15f031b028bc8e401e2e1c505030104800332020e023e0480030801ff88d11f84ca38978671f7834297ba37a2f303ad03490122028003017edde4028ba9a601e2a2c913035202800301950206014e02723ee18b55f39402f8bcb61baed31b0372028003000480037f0280035602090280030302800320028003160201021b08e89d3e92d901d68bd401feabb701cadea32f032702800340024702180180030f048003380480) (W 0x82a10187031e04bf900385e8319101bdcbdd018086e9019bd0ca01b70324021a02297f85a401dbee0385a85e8db701e9a601adabb301a3dac803eb03018001bee4a57edeb609b8f012b5fc0697ac0199b0ea01a38cd501f703019101bf889701ff82b914b7ad1f82f717a4e208eebe01bb030a02027ec1c601a9eaed01fec7b601bec175d2ae0180c3c73f033f022e028003063effe301ff808314b4f7019fc2b469c88101e50301837ecdf401a9f79b01fed3e401c79ef94db09f75030602800310025302180201f60280030602000222022d0480030601eacc06edc238b1a9049ae60283fff30f9baf0280efc3019bf1ac05df030006caef03f8930288a9d34787b20280ccf001d3ddaf02af030001dbf806deee38a2d5048c920283f19f0f8cdb0280e0ef019be2d802ff030020d9942cad8b04b4931bd2a7028188f001a8a8a402b70304020206b8e103e685028897c546e3960280bae201d3b99301af031204800303048003000280030902030211020c01510106025b020c021002000edd8b01aa86c002a9e799510353014908d5fe02d5bcc501d3ddcd04e3ed02fbd555be9f01bb0316022f0201f67edecd3edcd10185a6e101aa85e754f6bd22b88268c8d46ee1841de3ec03ff034129b6f83eccd7018596e701fed0d754e6c322a88868b8da6ed18a1dd3f203ff0302ad0201970202d708800316088003030383c4)))))) (B (B (B (B (B (B (W 0x232931ea5b853eccd7fa2e501accbcb01bcccb003a1f301ef03021e90d0028af08c53d7e54edd01acb6e33b033a02d5fb3ebcc501a9caf002db88ec270303028003018401030480032e0480030101010280037b0280031a048003070280036e6dd927e68403afe0fe070319028003090280031b02143ef9bc0fdfb501fef9dc08d6cb54b993018eabc426ddbc01ef030702e09401858fef7ee0a4019de8ed04e4aa01d6aaa101b703320219020412afeb01d7f0bf03033c01fed0f053bee073d1b901d98bb1018703003eb6cc3fb7cc02bdb8bc02c1919927030702050184e4802997ec3fd9cd0195dca301d2a7e20bea6f0320015409dbc51f82d37f82e3019eafee0185b19d38a4df2e85d3209b9903f7030102800302048003040280030a0200022302080480030029bae17ed7991ed7997ec19b1f97d802d8b2a934c9d801bf030c02010201c71ee5ae07989e54acc102859eb601beb0a7018088d35f0300023e02100104011102003ecdcf1bddcf7ecdcb019dc5d702b99ad134c08a01bb034b0fd0e202d8bbf532e7cb4303000f97b701fee5be02d7c99f32aea00187031020a4f70481b78f2ea9d4019593c4028703132092b4048192892e97910194eebe018703110205020b2982c87be6b81b97e701f8f09d69cfbc1f0329020042929e0280fcfb01aba8f318f9a10f03020280030502020203020c01859ffb54c3) (W 0x187032e0480030a011f02019429c2a263c19720a6df039e85926bc8954f030c428f8829ddaf02ada1c56bfeaf63030002160201a6021301d1d4a1109dfe0183fd8601c9d1a465030a0207022c010d01aa98c209ec842eb4ce42939005a29001f693d901ee030004800300011802060480031902190206020254a08506d1db02c89bea7cdfb02e030e0230024b020b0880032702160480036e025002800316020c01003eb497149d8d02b9d6a402d4edc533c0d40198b08001af0304048003040480032902020f8ee71491e402b9cafb02d4e29c33aa820198a4d76f031302210101015a0241021401010101a23ec3b3299df82b8ad122cfb001c584ad37030b0180036a013c018003018d3dfbe003c6ffcd3484e907033b011b06f0e5028bc5c60280eab4070340025f020002010201010201ff839f01aaf6b856fd8d01b88a0387831f03020106010a01feecd21ec29b01e384914283d719c6df1f0323020b02010207021b0201bf29ee8a5eb1860acfe1019edd9d2d033201fdbaf902e492e41ec8f14b8c9b4d030f7f82987cfad703809c1589cb20cdda019cd38e7abcf901848a01ff0316010701fea48202b9c5ef01ace7cb01989fcb5903010109048003040480037f0129010f048003090214020a021602180280032e02d5a7bd1ed8d601e0daef430353024a0105010401127f88ff54dcd33fc9b940c5a32b03581e)) (W 0x302028003000181030e7f82e10cd19b1f82dd20ceab01ada8f01bd1da01a9d88a02ef03040a88e90c9fd01ed1921aeec401e0b5e46b03060c8ab31ebbf52087c301ace2881ac48a01e0b5e401af030d02810313088103060481031701ff93921ab086019fdf3f938a1285dc58c7fc27b8fa01bf030801fef1811a8df57dce3ef0f911e3cb58a5eb2796e901aff7db02ff0328048003010202e00f85fa028187fa01c689ed0b03110202020302030205019a06d1893ed181298703c2d5b402d793bb01b70300020406bfc83ebfc017c603c2c3f302d6f1d3370308020a010101040102024f1ed3c20ca280028bb0e401e786c373d8a101ad03191ebefe0c8dbc028b9ca001e6f1ff73af995d03060480034b01fec59d658e01e5a0bc028ba29258becf04cc863f03220f94e43f94ec018f9ec31287be42ac893cb7ae58c9de27badc02ff035501fecaa61ec69f02dfd87ec6af029ed9dc71f3fe2bc38801c9e302ff0300048003360383fa7eead1029efdfe73f9ac2a869e03cf913f030a10ef8d3eedf407a0e701feee9401eaa4bd548cbc09d08703bd0301c20105028003070122010002b6be7e9d95029eb0c2019ce4d201d589b10193dfd377036803feceed02e887019dc7e438a4df01a9030f0114012a7ebca303febce36cc2ed01ecbb019fa1d167035701feb28301aaafe22493b00184dcc601b197f04ef9ec7b0342)) (B (B (W 0x1f0301dc14b48801fecfcf01ff99b801c5a2e14b03018102dd83fb01bc9baf03031d028af7bd0eac982bf801d6a4f655cded01d9d89b019f033d0255021e027502360201840480035401800300020702030212022e0201028003007f89c91f89c9019cf5ad02b9b638881fca880195e1c67f0341010001810319011a01800301a401547885428af83ef88d02c29df905d7e801d58c0198f2a602bf034a02800303ca011e015904800300010301077f98f627a39e56bada42abd612e2ad018ead833f03222ab4f03ee3fe7ee3fa019f8ddd028bafbc4d8a990397034e02800306020b01aaf37ecdf234cc9102cdec0397e58801caee02db0301ee3ecdee1f8ded3f8db5029c95a510a2dc5b030a020502172ab7f520b0b41ee6ff019f90e24d8d9e02d2f8dc02db030604800319012e012504019604800301048103000281030302810300028103000281034c0280030041f3d206e0e001d6d9f454e4e30ad4ea03a986a502af030d04810308048003206ad5f22984a201bd88e607030004800301028103000481030001d6e6de54feb702fa91cc07030002810300048103090281030002800329028003000281031d7ec78504b8d6e65de7d40703030210048003573ebbd30fa0ad01febbf34ed0c401acffbc25cee2029cee9503b7030006d3bf7ea1a226abca03fea9a155c38611ead9018cbddb01bf034b0201b60101a601) (W 0x901680101dc0780a301a4803ecdb12e9eeb55efa32efeed0493bf95069f030b0104029ab001aac6bf3dc0f202819fa7048e030102190ae6ac1a859e3b80db03e7e3a101a393c108c703080202021502380112010120cbc64ac5ac01fefffe5ee3e950ffc202a703230880030c0596a502d5eec307d88406c0a301c7fbd7088f0309020117dd03b5d6018ef6f502b9a1f153032202241cfb03c092039cfb018ef6f502b9a78f01b30300020013fb03ae92018ef6f502b99e8f5303000880032e08f60388f601928efd02b9938a4b03020191f79502b9849803030b03a60383a6019283dd02b98dba4b03670880031002330209023101050121020502018e0785e201fed38d3ed2f02ea4aa55f4e22f84ac0288b7f4069f0301b50201ac29aafb01ad84bd41d7fb7ec0e201fec6d201bddd0180c2e34da38d03df0301f701fee48501fee9e454b8b101e0ef20afb64dc69f029f030202240480031902441785ea039d8c01faa6fc64839620e8de49ffcf02cf032116fdc20394e401fa9ed463faee20e0b649f7a702cf030201e59301ff8ee134bedc0581b04f80d620da930193f1a901df030103e0df779a0497e103feeafd67adf302eabd37eeb103bd0308018bbb04ac826ac0f20bc69a019fc4e602a780f402cf03150480031d020f02b99aa81fdce924d2cd0281f2f901fe90d27c031201030214020001fecbc73ecbc77e)) (W 0x3ee8cb0fceac08add90288e39d02cf03140200020a020b020202010880036902170480030e0208022302270197d9a80196962ee7d3018fe7963eedf22f03019c016202019b0214020b0480030002310210021b048003203ed4a91ed4a2558ecc16bcff028bb1b50193d4830182f1ce02ef03070228020402000209021a021e020002010212020c0276020102450202028003040221028003267ed0a101cd9c0493c4d2070301e402050204021601bea498029e9a7e9eaa0491a80492e0e401c70330023a02260263022b020002ef957ed5ec17af8402e688b10fe7f301d0bee202d7031a0220026f0209020e027604800312028003593ef5d1019bd7c502b4a6be349cc8270310028bca811eecdf1eed9b01e694e47cb3cd01cb03018c01ff88a9039ddb7f84b206868903bc9310c4ff01e2c4e903b70302a33efafc02ff86f47efaf80fe0de01c98415dac0039b0321020401bf8d830787840185b5d71ba7f001b583ea01ab030702060205021302220271021602060150011d02090205020b0226024f020f024d03b5851f9bcc079bdb1bcb1784a9739ebc17b4aa0289c9b205df036802140215020c021703fecbd53ec3d501a2b6e10b03050103011103fedc9a2a9dd73ed49a01a2d7eb1b030801feff9814dff61efb9801e0fdb150ce8b370308010701ff83e914e4c71effe901e182823a8ac71f0304011a01fef78014))) (B (B (B (W 0xff3a70f8ecd27a4f601add2b64eb2ba01a8f5987703029c048003061efca23efca001b283ff2792c901adc0894e8de001bb0365010a01180104013b023002373eee827eedfe019fd79e1cbd028bb9c001ad03110280036b02000214024702018c1efea84faafb4dda9a50ccf7028bc9ea3b0301a72ab0943edfa27edf9e4f8bf13ffaff5dedfe028baae012e9b403df03033ebcae7ebcaa4ee8fd3fd88b5dcb8a028b87ec01e5d38403b703127eb4fa1eb4fa4ee1cd02dbbccd028b80bc1294ec5f030002113ef2bb09c7de4f9f8a408e9820f65e8197028bbdf901df0353028003000280036b02300230024e0481037402810329020a0480036104810322088003020881032c78c60ef8c40280fac401abe2c8330304048103083ecaa74aa41eeac401cb95f103cec9ba01a70315088003030480032f3f84c80f84c8279af126b2c101adc8b127ebef0185aaa92ff5d902ff03013ea6d64ed3a53fc2b302dbaea55db5b2028af29401be035e021e0280030301800350011702310181030a020c02810316400319021102190480030a021002110202027701126dd24280c53eedda53b3ee01cad902da9da60cc1b701ef030020bbbb1ef286289e8402dbf9d901adc0f705978d01cf03330157021b02060202020620cd9e01d682c601a5ab9413030f020314a0b41eb7fb029f87c503fb8de40293030102101ed895029fc7f9) (W 0x209020e02050231040e012f020802090214026101320280036902650109014a01020101a10208010002130ec69701a9efbe01fecab512a0a50798c02d8de901d9caf803cf036a54cbd701b9a192019cc8906cc5bc17035601092ea9bf02e2e50492a064f6c94b0333011e0db801add4fd04bac3019cdebc78bea94f030203d3c555ca830582d88e56f9fa4b03120206024b01040147010b0280033e01a9f8df3ed09226f3d002dbd6a952a4d93703003eb5c7548acb1eb6a502b9d7d401acf9b00198b1b001b70305020301020201020002030218020002150200020c022e0206021f023301170ee88f02d5cdb125abf038c6891b03007f98ce54edc402ceb401cc86d20ecf8a028f0307020d0107010802800305024002250880030501210104ac010e013402000201c90214020e70c6f83ed6fa01fed79a1ed7d809b1c11ad7de01ad9ae30181c68703fe03019802180104012e0203012e02019c04800300020c02170184f2cc2884fa41dbfc02daa1b901ff9bf6018f03223ef1bc02dbf98a23a68f0ef1b4018194e015cbc603d3030270a3c51f8f8819afa701f1bacc0498a45b0304913f8aa1018a9e54deeb1faabe01a7d2fc1f03780232020602020213020d0201020d020e02000f819c01ef87b701aaaab474a08e0f0301e301570201b4039eff56a7dd01b1cb01ec8298128fd701c49ce602ee0300014703ab8590)) (W 0x985bd4b40f03013ef1cc1f9129d49633dfdb0185a0b840b1d16f031b026f74bff601c6bf0ce58903b6f4f4470315022e018003000203020540037f20a7cf10efb802dbe5ed01a0f2a759030640036a0180033d64add601accb8128eae101e8f49302df9acf1f03010157018003080280031902800301911e9dca01f0b425ffdc028ae98c02e689df37036e02800301e201190202af02000270028003050202a70273018003019209c99801fe92bf1e92fd01fd9ed301afc3c81f0303020040030201fed2f501b78afa1eb1d050d7c42703011aa93e9b9f3ce3a101a3aa8f048ed2ed670301021c3eb8fe02d1c5ca5bea8f0184dedf0f03190217020002350202021802030206020302210211021101800300025501fda38c348aec038fd09012929a270302027802270205b802040201cd02210203027b01001fe6de0bf1825ea2d00184f7f1019df9e51f0355020c0201020c0201d90200026502010201c5020801febed602d88401fec2ce1480fc03f8e401d7b6d531ba9801fb030401fef4df14b78504aeed01d7ecde31f0a1019b032606ffe129d1d109c1a003b0bd8364c4893b030002019909b0c701fed3b37890c15e84f901ab8dbe5b034602040201b7024b020902080200021d02120211020f018003030202040602010214020a020d0204023f0208025d02030227020602ffc90effc30ef185028bdcd5028181c3)) (B (B (W 0x93ea2487e00281a6ea3eb5f73d030801051aaeb8148e7989cc1ab302ae80d104a2a001b703030880030302031aa49f09f57d97ba109a02a9deb176031e018b9b3fed9401bf8f01808c980ed69b029d030f010b013104800337020402000786ac0bafbd04838a9f178ac2028d031502160201020a02010208011301067f8ef701d2cace7bc4d923030834c9970d969102d3fcdb019dd7e902ccd1b818f9da77031a14a0d547c9d501cefe9a06e9a10af6aa3fb6875f0314020402341ccec77efe840cbdbb54aaac018180850184c1de770301018003080180035002019502300184cbd939c79e34a4960494b5a22d0301820200428bde1cc9c031a9bc01a9d1de02fcf101f2cf8201b703010245021b0180035c020a16eb911eebbb01feeb995e8201b083a53d033d4da3c404cc8ef9030301940185988d01bdb6f228baf60a93f904b69960ba842cbcf201f703590480030407b6fb1fd49401d7dbea559dd42cbcfe028f030604800301a301a9cea801859b9902f5bf028ac2c747b95a97d101bb030f02130efdc007afec3efec21ac78403d885993b03130104020545fc47fb8a0185878622c4e27fbab276ee8901db03260240022c7efe950cbdcc54aabd55d6c22fd2d6018598df5d9eac01ef0312021401eb99e332c6f416d3038ef0910f034c018003060180030e02130234020313d5f7028af6ae55bdf303f3a1c5018b) (W 0x9abc06ea9601bbf0db01dfda03a4b7f701db030007a9e67ef6fa29e1ac09eba56bbee606c1ef0292baeb7cf19c02ff031702dcfc01858cd77edd8c29c7bf0288f18a1cc1a80180df8d01df030c048003470179021801018c01e8f6f702d588dd01ecd7aa1d89e647033a03819e3ee7e8149d8106efa001bbf5e501dfda03a4b7f702fb03028b012b022401057ef4bd29def00284f2ab01f1b820eee90180f6be3f03029402800330025c0180030b011a01f3d79d02a5c8a1579bfb16032d023402200201d0019ca16bd2f61f8fc601e6947f91c601ecd101f28f01bcaebd3194b103ff032e02270880030004800301aa5f92a97f91cb1f91cb29fbf42ae3b801aaabb601db033b027708800304020c02500120028befa80f8ff3018ffa038ff907a69a40f9d873a4b802df031201a2bddf1aea8a03fedbae33efaa0adcf91f030c010b0200018a8d01bf8bd142a1fa3f8a9554dee856adf02bb1eb03cf033702018b02011ee7ee51c0a60398b5e331036d027a043302c9abdf06c9fb01e88de537c8b801bbd5b3028f030c04800301a7020b022b024c020b0201eb0f8adb01e1a7078ad90185b9ac02809db91ed2a903d3032b0480033c020020d2b007e1fb01aac78d0180a0d90180b39057030720c8e007d8ab01aabdbd0180978901809ff037034302000228020002090201020006dbb101858a8401fedbd10191b8ef1bf5)) (W 0x2c022901ada4f701bdc1ff7ffd8b35fbcc018b0310020102800302020602003ef3ba0389c74f840ae7e10affe103cfe2ba01e7030c02073eff8254d3d529c88e3dbf01e292c54beade26b09703bd030a03fed6f709b9a8098df901ca98c74703030200024629c09001fed5f701859fff01b6bf984afdc11ddd8a01e7030901307ec2db028bd6fa0280baf93cd1916303050283e1c17ea6ac028bbacb03d3bf3cb4e23d0301e301800301022d0480031303fec6ea06c6a801a9efc202caac1dc3ab01b503000180030a01d1dd8f7eefb73eefaa05b7b21f8fc703e1a25cbad801f7030878f63ef8fe3ff9fe01c2ac80028987ac01cb032001feb1b72083db0283ecb85485e30182b08a750300024303feab9641cfdf01a9d3ee02aed857cf826e0323010e01463ef78001feedd901a3bfa701830302027a028c948229e9fa3eece14db19d2b03420202028c92a229e89a198d814cdea447030741ee9b0dadcd01fec9b001a9f2aa47cfc60286c6f803b5033a0207027c02087e9cd2028bb0f103c9e501a5c58e01ffeee73cab8801eb03247ee4a502e4a94289a901aa8bd904b3be01ad8ab401b996c40ea7ee03ef031b7db701d7aaf81ea4900ea4bf028bb8bf019ccdfb63b0883cb2d601ff030202800300010201d7d1cc0ecb93028bdf9329b4d0019cf4cf63d6dc3cd9aa02f70300078ff00185d9f014c4ce0196aeee65a2)))) (B (B (B (B (W 0xb4b441cf84018cf3df2f031301fee1fc01d2dcae03de8e2a9dc136e59045c1b401af030441031340031f5e8ac41fd39b29dbd33ef39f04bc81ab37031e028003000181032501800320026e7ef9f455efbe5f96d601bdf59f3e80bf019703510204024701104003080222018103241edfe5028fd21fa0a4028baba702bce3fa1f03370104028003167ea28421f401bea3b87afdd35abcf401efeb806f0301c227e001bea9a43ea7e80587c355cbc30283f5f80295a8e701bf0341038dd31cd9d87f8de30ccd9a01add59a0ce8b578dfff01bf0301a4048003293ee39f7ee39b20acd004acf702bacdc169f4c501bb031d04800301eb018103020181031b0180031419e9da5aee41ede13edaf605bad13fdbf602bddce6749b9801ff032006ffc938e5883ecd9e02869c8001aaa3d738b2be01dd03130206020b2082980f81af068ae103b7c18c3303030201c60201022302800324021e02020203021c010e7eccb92095ee1eccb909f7fa2a9ea62af6a279b7ee02b4d4fb01ff0301bc41df847ecca102a3e885018cd5be1ae4a501a7033601fecdda41e0c53ecdda75b3b93fceda019495e628c1ef7f032701210481030b0180030f0481030004810331028103090180030b040707c49605b4e9bc01afd7b7070301018103000281030e016d0201a801800301a0010901237ec09e09bfc92ba2863ec09101d6b98c0eeae867fb) (W 0x88cd019be4da01ae88d75ee2e101a703090ee49402ddb7a301bdc5c313034406f49e04cce302ba96aa01f4858318bdd71ea5b301af0300149ad02ab7ae2699de02959188028bb1832d9c875f031b020601fec29b55e5f64daad60295c39a4de6882f03100480030204800301cb020402018d015c5fe6bf2aa78c02c3c08151a3d00f0302024401019202000207020102080180035c0245021102240174048003097ebbe629a5fc55dfb901d7d8d90295bcdd01a5a1d302b70301028bbabb7eef855692d84dd7b825adee01cb03000211021f02000201973f81bf2ad3a826b5d86bb3c401e1dfe752d0e902af03000126021201fefaea019ccbcf4bf8bc23030c01fee2c701ada9ed019cb3ac64a84be099018f03019f0100010c017a025701beda833ed8c755fca24dc1820295d9c66b037704800302020008800300088003010480030101feeb9c54bfc8019cbc810bf3dc01bc9ab067030e025909f2846af3f419e2f00285032a02140201b5023001420102cf0100010501280201023b02040207020701350110020501110100014901010880030298020e02130201b30222020b020e29c7cd1eddab03afceca01e0dfc4018b034f020d0122011c028003040480034b024b020c024a02230201ca02003e9aad54e1a00ee7c41facf301a7d5c5370318024f47a001c5a7af01edeca0070300088003236d8674c89702a7a350)) (W 0x4020502111edde01ee5d87ee1aa03e2e8f00f032e0189c73eea92088dd4029ea593038fd0f92f0304020202070215020402270203020102010214048003363ed1ee02e2f69901ffa9d57dfcf60f032c07ccf63ed0940184fddd7fd0947f8fa4019b034631f43fa3990185d0e20180a3990180b5ae5b030428c33f99e80185c7b1018099e80180a2cc3b031f10b3b97eb9f5028b95870280b9f50280d1e4029b030858ae1ed4f41edcec03e2e084170308020202027f8cba1f8cf442a3d93fccf43f91a63b032a02280205022c026f020702010200021a02080208020702067ef5970185a1df25cedc0281c8b3018703030217040b021f010206cdb4029e869658f3937dbbc201f8cfc10191ace43f030401150880030f029df4a910eba601c59fd43cace402c0cda91f0304010d021d01fedcc3028bb5d34d81e31303090ecbf70ecff3029e86b6028baae8118fc001f0d1bf3f0300020002010216028003070206018391da7f85d9329097028185d90cefd53703110221022e02028b0101c007f1a3028bc7ce0eeadb7eeaca33f9ee5e8b996f0313020c6384a17e9fa51feae732e3a4029e98e60296c3963f032c77e058ac028bb5bc0280daaa028192ce3b034d02000280035601010280031a01859ccc1eeec446dc9a11e4a2018db49101d8fcf001bd0306021b020b020501a2bb964889029e80e711efb70280ca872c99)) (B (B (W 0x8800302048103130481035e0881030a08800328048003140cc88f3ed2df01bd97d32ace991703170480030009e1f61f8d8b01e9972fcff20196bfc2158ae855f6f901fb0300023b048003010480031508800302088003485682019dbdd46db4ba01c785f3270355048003193fa1fa07a28230c1aa359fe420af9801b3b989059703000880030102500200021b0230020c0205021075b5d70194eebb01eaddf76ae5b81b030a02180201ba01e7cc3f81c41f81bd16ea9a0da7e834ffae02b1df8329cd9203df030801e8b13f82a90782b116eaff36f6c46a80a8028891f103de03300149020e0281030004810317020e048003000481030202800301a42ea2887ea0cd53cd8238f1bf028aec8f01e9d4c077031002000180032e3180b401d6facf019ec8880e96f9018703010216020c01d6df91019e918c02cbe7940dfbbb0f0312020c40030a0ac204fe9cf13acfca0b0318020302808809f5ae31bad701d7c201ecc682028ce099029f03010202020c02800322018003018307ca8834a49f7f97eb01e2d547f0ce01b9f4cb7703060202c42cdbc601d3b1ec1effd957cc1fc098019ec0d13f032d0180034b0298b26fce2ccbbd3eefd6029fbd3ff0d602bdf1c601df030f010e02112ccbcd01d3a1f31eefe047d31fb09f019eb0d86f03230180030e0108020a0107021d01013ebdb101d2eed00184e29a55cfba5cf9c167) (W 0x2a5dfcf37eae001aad9bd0f032102390280030301a4bed37f8df8489cd60dfad85dbdf2019703200200022118a2a704b4f79f73a5dc07031102027ef8a401adbfdb0180faa55d92ca67a68f4f032e048003018c088003626bd0c03f8d94078da401aab6aa42a4b12ade8673bbaf05ed031301fee4cd1ee58b028bc1c201ada8967e981f03007f90850f90a404bd980185bebf56b1e901a6b8c13f030601d7be80548bea7eb7a80eb7c70184e5e255d98c01e7b0de03ed031c29d6bf01adb08101feecb77dee9720b7e86e9801e70301010c022402d5a7f31ed5ab3ed6e701b4c1a703ea57d5a73f03029e02010200023d020a020d025a0200025f0122012c023614caef56b7d07f95eb5f98da7f98db27d7a401eb032b5687d37ee5ee2ee79d01fee5e67ee8de0fcbc72696fb03cf032402040110020b02000274020002010200020002260229020001adb38e7eefb301fef5a350b6a4028703030204020002210201021102060200020102010209020b020602010217020e020802300200023b01fed4805ed6de01fed9df4db69a01a3030e56b5a07f93bb5f96aa7f96ab0ff99426c4c801d70301dc0202a414b2da5f80c501fefdce3efdce7f80c601dacd27a6fa02bf03040203020702230201020302060265020c0215021702020238022602290238010d023d021202392f80b101fefefa3efefa7f81f226b08f4f0304)) (W 0x1f703000280034f048003000f91ff3f92870185dc9714c6f553eef90196b1951fd69c01fb03130201b50feff14ece9e7ec69a4594489443a2f601bad1977f031f0184cad101a9a7ef01bcc6af7f81bb1e031a0180032403b3d49153e4dc5db3fc13969154ad992f0333020e020702070200028003290179020a021606fca303fec89629b1ff04c0ec1cabf02ed79d7e034c014c0192aeda019db9b601a9f69c4c97db2d033c01d7f6bb1eefd37eefe326caa601b5809a12a1ee01f30300022f01fed1a94e86af02ebe3fb25b5c1330300028003030102e6011001750203022c022b01d7e09e01feddbd1ed9b67ed9c6019caabc12944bd7aa06db0301d54eb03eceb804b98d825b838a3fcfb84f0303022b021602100201020402030203088003030880031c08800304020061983ee1a04dc9db04abb8af4ea492049b031755d3039ba7870db28e78d1e92ab6a7670321020e0209012602040480036a1de3b201fedac352fb8a13e8f9028be8bc05b4de01b7030402017eedaa1eedaa029c8ccf2d87d21fade947ccc6019eaea204bf0310015f0480035703c39301f9d78103e8994fcfe63fb39d11a3a05f0335149cac01abfaa202c0d8c34903000180030054a78302bb90e20dd9e947a2f001bdb2b55b033501a8ae6fa09701a9da8f53e89d01e7d4ac7503030ed7a957ad20a9ed09cbc5019ed6ab0185e3bb5dafb10182))) (B (B (B (W 0x1a5bdd3edbe508cab97ededd02a6df56d5ac3fdce502ab9de401ff030e01200180030289010a010701030101da048103010281032d01320180033502420281030a04800305028103000281030a048103192795e50185a5a872aca70703073f8ba30990e220d4d30294b693470307028103027eaceb12b7ea04a982cd4503147e92c31fdcd0129dc204a8e8a53303020280030c0281030f028003063ebaa019b9e22083d004a3b1ce33030001800302018003010181030d01800310018103030281037c046b0219023b0481030504800300048003000480030e028003050185b0e00eb48a3f8b861a8ac801d8bcaa01f1031b0230048003000480031e01fec4cf6ac2d601c1b001f88ddd63030002810300028003020280030104800302048003000480032e023602dbcc8d34c2a903838402f0cac42703040480030e02dbccc41ec4f20184ead014f2ba5495c901deaebd03ad031902183ed6cf028ba28c69a8f40dcb9c029481bf0197030004800300048003286afecf0fe5833ef98c01bc89ec2b03000280030d04800314020202092bcb028ba2871fdefa01b5cada0d9fc801e5dbf202af03000185a5dc7f808a09f4986afbde5da2f033b8c003970328048103030281030304810300048003000281030104810301048103000881030020c8e709f3cd41cddc03c5c083330302088103060481030c11e901e8cb258bb50f) (W 0x4daffd01fecde006bae8139df601de031101230157023b028003018720d8a001bf91e454e0b44cfa9169030d2a81c917a34aeeff01bf9da06286925186fa039b030d021c0235022604f4c3d501beac84448dfd0189030a20bac132e10ba4c502dbf5dd3284e8018f030502350209020456bcee019af978f8f904d68106be890289c88904d703020233021a0200020402010203020e025154adc104879a8836ada56cb5ad4b03072ea30487c4dc36d7f96cb5ad048b03032dc70486b694018d9035c9b16dc2bd028f03010282ddc21aa79002d5c78e369ad61703001ef40487a5fe36b99b6cb5ad018b030202230282c1d41a8ba202d5b997369ad61703001fd90486b69471b435c9b16da6e1028f031902000217020b0250020002190225023c02070480030187020c288fc70490d17ee3b31ee3ed5e86a701ada7975fc6ad039f0303088003070880030102222ee88456b8bc7f98c901ff96e70197d113a89c04cf0307020a010102010117020e028dbe1efdb75effbc01fefdd6018eec9d2f031305a0a001ff84941f8094018dc48b3a8af2018f0300025902029701080272010196022a013c020602180200026302800311010301020101c5028003770101ac0201a201d7feb807aacc7ef7e004a4f35699c401a6a09c03ede203e703230201021e020702310200022c027b022a0216020e02000213020302050480033502)) (W 0x5201340880034a021201ace1dc259dc50f84e001e597c00193031d01feeab4018f90f77cba94018ff4b207d29b2f0302021f02060212010001fed1be519e69e8f952b58c7bb102dbd2d601af03120104021802180baed80691c6039e9bda3f94f378dda62f03220238013c06ded10482e2c519f9800b03123eeac60efb9001afc78f019aa4ac0eface31ede85191872e9ee502ff0334022901040241028bbcef0bab8e0295b0d406f9a913c7a5018f030701080480030502290280031f0101c834d6a50184eacd2e85e501b9d3a702d5dcfb570302cc01feb890018582984da0c3018fb6f124f6fa2f0301e30112400301e4013e02413ee9cc01ebeee108c7c3018294976af0da2fcab001cf031f015f7ef3a902b5e4a16afaaf16b0860e84ed029d03130254013f01019301710102ec010101010180030c02800300010001dcfdf601bcb487018fa5b315030001350280031202620201980213020e020102039f7ce402bdbbe9019ac0a707034641035a0202894103018d0102dc0203c002340201910224020302710201800280031b0101cd021e048003000270024c0201900241025e01100101800111020401481ed69b01aa80a43ed7d702cb93d952ac9e01e50321012e023202010201d102038a02010246022f0107010d010b2eada07edbf35be31edca554b0be13c2920397f3a10286d405bf03021eccb306ccbf1481)) (B (W 0x3053ede9c028e85028ba9da02bce2ad018b030201fefbb7538d29d1b103b5800185a0f8019dfda1770330020192020929a6ef06d0d4028b9c984dcea71b031a02000480030a02170207022e06e89d14d4e21ef08401e0f29d01e4b79b019b0301b103fea5ff25c119a4cc5690d5029498fd0197033602000aabc43eabc055bec20ed6d40396e29d0294f78d7703040a97a53e97a13e989a019faa9a02adf3ce01cae2f73f031008800306028b95b67eca8001fec9f805a9d305b7a141abe501bab5e606b7031f088003000206020f048003091ed7bb0efbdf028ba2fd1393fa02afe799670322028bd3e501889f3f88a705e8824089a7019982c001bb0300028bb4b568ef3ee8f711d9d301a9c1e13fe9f735b9e3018cd28f05ef0308088003100202020402018405db8f02ceb18702e6d2f90b0307020a0206020902023f98c11f98ba6b94f80fa8c901d79fe533f5fd04b70302b37eee951bf4ff07a0b33eee8801d6e7831f8ea568a98f03db0320088003018c7f8fb97ea0f534bac226b5a63303220480034e0201020a02400203022c088003080200020a0f88f4429be333ca0788f21a88814eb2e0028a90c77ce1ec07e7034902030212020d0205021e021d0880030c09d2019cdde00390a9019eb7e201be879d1f030002220206020302000201020801acfdc829aaf740bfab0184d6c50d978c019b030402dba5f454) (W 0x1aa92c23ee99e01fee9be019f95aa03918e69c88103b70300088003050232020a06ebca6cbef70193c569b0820486c3a3019703040210020e0201021002333ed7c204d7d1028bebe8029fe9844c91b003a3030001c5b501858fc1018ea7db048ec0fb02a3035202030265020e0211021f02110208021d07c7d861b89f7f938d01efd33fd3c732878e02af034402050216024a02330223020102150204010b023c0480030304800312020f020102040101cf02000201021f023001019402470203022402200210021a022702d5c8ad7496fb1ef5e56ff5ea1fb6a402a9fa77034e021f01000143010a0185928e09a2c102ccb6a101e98aac0dabae01a1d1d31085a07f0300011901180202014b02018c0880030608800302db024c0226188aec0ed4e801fed8ea01a088058fae2deda40482d8ea01fe031802730103fa088003110880030186023202019f011507b3bf03feffb214b4811ffeca0199037002170101c502090201b5012a020f020f3ed39c028be7c202dcd1fa4c88e402c303530f93c353c601aabcdb76a4a5019cd8b703870301d7020520a88409c7f002d5c70ed5c103a0d7cb02b8b4f36f0334020c039d9e05838d01ada98a3f83fc01ff83963a8ce8039703130991f509d79b02e4f201aa8eaf01aa8e84029bb2a36f0300022908800302d80202020901007ed38c54a7c903c5cf9b0180d58d02c32f0302))))) (B (B (B (B (B (W 0xb5861b033b018d8d7f808a0f80a924e5ae2a84e601b1e9ee4fcbea64f79e02ff0303020004800300010501fea8de1ea99c42dce702eb92e501a6d6dd370303021d015602800300048003029c020f023b029fd641c4d61a8bbc0980e501acc5e101eeaa8f7d0337024b026101898d7e9a8902acb502ac96b32b033026cecb01fec4a60de2ca549cbf01d68e92670345022e02281ec3820294f2ff26a0fc0197a5c80f031401800303020a4d9cc901f3fa02dbe6aa4fcba52703000224012b020b01310201b201fea6ea19b19529b2fb53e9e34396fe60db2094d77f032301477eecc53eeac93587d8558ba401a9f8f40188d3a903e6e342cedc01ff030181022f0201990280030401bec2ff01febda10191a5de54f59212ae8a0184e2e2019f03311ebbb87ebbc847efe602d4d89d73a9e101e9918502db03790201af0201020d02d4e0de41d6f00484239e9602c6ddfb01e303018702170ac0f30185b38501d2cd890f8da5078db32cab857b03030201a102600232024c0397d64cb416cd9301d5a0920289e8de7303150227020b020c021a021f0212020001bed3f70191b6d602cafffa45030e020c021c048003020201022c02000193d247e0fa058ee0c40b034e028003019104800350028003020204028003290200027c022c021e0241026c028003060280033904800377020202320200020101fea5a03ea5832df6bd02) (W 0xbd01c9dffd0ba1df01a2e7e6029f0305020f020e01fee6822eb79f0191c8d22f97a1028703510230014b013a01420101a2020202210110020e01080214028003030480030102010efbd101a5b0e9178fa6018f96ca02cbaa8a2f03010280030102020480031a08800311088003000eeeb301a5b0e916f4ea018efc8e02cb8fce2f030a04800311028003190480030a0280030005e0ca4dcb9b02fbf79a018995c117030f03aad0e53eda980197e0ee1a030e04800301023801022a88da3eb8e11edb8706b7e101bcfdd54ad7e101db0305021404cdcf01fed7bc1caee90184d5921ed3bc0283b6e001b3f3f304fb0304048003000880030004c1ce01fecbbb0184bd9002aadf830195030b014e0201830209020102097ee1bf61af7ee4af5685924dc9f20295e2b601f30301ce010d01592e98f201adadb301e2f7019cb6f21d0318258fc37ef9ed0ed68904b28908b1d501a4aaa201ba9cf001fb0301f0013614b8b7028be49d01a7efa65a87ed02a0890691e3029f0303028b9fde02dbcfb504babe01f1a28e0588e52f0301022d01febf865ec1e401ad86ac019c8feb77efd801c7031f0220020b7f99d501aab6d556bda804d3994e82883bf1fe1ac6039f037b017401670788bc5d9a02d6bdd92c9fa12b032c0f86b901d1cf8556a7fe6a9cfe178c894f03001e819002b9a2bf02d4b9e00197fc9b27033b1f81df039b98)) (W 0x1d3b6f76a808e7d034602090eb4f733c3c101feb99509a9930184dae05ceacd0186bd9f01f70350011f024c01410102010f028003040163020f19aca413c98801f8e09d0be1a40190c8b01f03070180030901127f95890f95a802f5bb14d6f401d483de71e5da6f033401220204e903febf9706f1f47ebf88018e95c259998e02d503050180035e011602054ba802fbd78f028ba8b85b9cbc17032502120201025f028003570251020b02080207012901018302120101c50101010a02f6ad7ef6bd01fefcad0cb79f0bdb8901a980fc5f0328044b0201021b020199025802360201f620aebf10b7f408aae009d599019afb03c4dcd83f0302b704200202f401810342020606fa8f7394ba7efc9e0185a8ea45cec12599f108dadd7f034701fefa834f8ed43986f035fd8751ef2bf5b33f030f012501220eb4e934ed028b929f018bddcd4af4ad55c7f211f68501a78e9801ff030572c88c0eaec52ec9028b8bfb2ab9eb01ac8bc6738d9e01fd0300048003160222022a020d011001018a026002010205020102110201a0048003040280030c02071f8db40db3028beac76b94c90f9dc332ead65f0313020102380201b8021a01810303019fa8b63f808f6d859d02aeeb58f5f21f03054edaa51ec692028ba2c91dc00188d98a25d8c301b5b9b97f0300010202affc01feb5fc038486b23eb4f251bcfe469df75f030f028003)) (B (B (W 0xa13cdfea6d97ed1d0307028003000281032b01770ed9aa01feddc80184ff9340a4b2270302a00219021b0201db023e028003070181030804800304020502800304048003000281030104800316028003020101010e7effdb01bde401e9a1f401b187e3018703000181030a028103120181030501800306018003033eef8a35d28d34c38f5ddcf301b0e4d5370303088003000481030a020b08800307048103010880030601feedc33eedbb2abead25f1a602e3ebe204cb030004800305020902200280030001130109048003020281030c02800325020d3f8efa7f8ef63182f902bee3508ee801b7dffd039703050480030f0281030002800312048103030481030004810301088003070280030b020b028103160881030002810303028103000281031501fec59203f4925996ad039ec8971703210480034d04800305048003260204020f026902190281030408810344088103070202870eebd9568dcc06ebd7029bc906929a01eab7e502cfc7eb0797036a0481032608810305048003010481033801ade2b4039ec976c202dac774edad01a7e3f6059703007f8ff9018fe91dc201ecf010ea39b7df02e492fd069f0300021b19af1f99b347f21fd9f2019edaab01e6c5a404af03090200020b0103011b020c7f96f70cd6b002b38bc80185033a020002010200020601b28bd65b957f83ac04bdab018185ad74b6d3029f03) (W 0x1b0326021501aaafad7f868d3ccfb101bea4109fa00197033c06df9d3edf9f02f0ecf3028aa1f32eade1018f036101ad968e5ed5a202d2a37ed2b301fed8a34ffca402e7030302018902432efeea7dab3efdb37f80ab02898ced6703011798a601aac0ed0f97c91f98a703b18101addbb24193d302df030201042af3c13fa2cf22c73fa48701e907d5bb0285dbd312fb9506df030d0201020402150205029c8901bdc79701839cba130304024e02000201020702190201021d020b02520250020102190203021d02040216159a3f959d2ee6d72fc6d90289bcce4f0320021b02010206020d020c020b020802040254020f02000201021202070205023502140213020b020901ad91bf01fecdf502cdd401fed3d401cadf18c7bf4ff38606af032e027e08800301048003078802018554dbeb07879801fb89880581af429ebd09fbb6058daf019ccc8e04ff0302b4021102200278020002510201cc04aa8c1ba601bdb5f27ff0fe518686018f030701fde37fa0e25ec3d63fe19c28a2900297033101ccf501fef08f7eeff45e92e85fd2ee088ad60397032e7ec7de09bbec3ec7d12e998b2093a02ef98d0493b3d505af035456ade2078bed01fb8ddd05868442a392059284019cd0e304df030a02032a87c87f9daf1f9da01785fd2aee9917b5fe01a3e9fb069f0301021a020c021d0209020402067f95881f94f916fdd617ad)) (W 0x1f099e207cf35e7a04de6df1f0304028ba4d912f8820ec08869cfcd01ff95950187dc8202af0324018b9229e8961efc9901d68c993fcbd2570312048003293f99ca01849dc00ed7f20ed889019d9fe701ede0db5f03020280032302800300020602081ec4da0da2b90da2c746c99f6ee9d901c8a6b2018ceab401bf030540031a0200020d028003160245020a01170102e601ad85860ec19b0a9d9c03f6f5a935f9d301ab0301fe3eb18f42d9fc0192a5c80381c8934b034e3edd8c2691a501d5d7b5029588cf47031a01060100024002477ee5eb65db18cefb049ff902b887f571b3965f030198020b021c01ad9f9206dba706dfcd02b9fdb319f29c3b032d02080228028bb9e017f6f427fef402ebb085170307010550ecce03fe8cd63199d401a389f701c7e237031101a4bbc07eebb422cfd87eabd048b7de3e03280280033102064003020180030306d6cd0dbd9c02afd4b401daa18b289ea84f030102073fc7c53da47df0b17fb1935addd92f03011e93b701eae7ae03ac999f1e92b117030006bce01eb1bf01eb85b602d7bf821eb0b93e031025ab32b97de5c601feabc01e0300018003020226020302040207010601007f86f80ccbaf03b9c10185b59d2fc48901cde59101b70302010601390205d2020d0201ab7ef8b05e9ba47ef3e236aabb270303048003663efbc07bbd2eccfa01d5fcc368ad896bb9da02af))) (B (B (B (W 0x304018003000281035f02800309028003370481030d02810308048003040280030b018103030181030001810308028003130f87cd09fbe901aba1ee01d4b0bd0187030d04810300048103000280030c0281031704800305028103190281030f028103010281030c02810300048103010481030202800301028003000281030e0180030102800301ea0480033504800328011414c1a703adaaf301fbb3da4303131eccd903ded9900184b7a707030e020302041ea6f303deb3aa0183ebdb01facfe40f030197022655c5f93efad77efdcf5b9bde0185a0b11f0301017402030202020191028003080181030106e49f1da0807eb28134b18503b0f8d479034c01810311018103290180030701810301018003000180030401800304018103060180030f018003110180030a4103004003017de8e733e7eb04f7fc9e19031f0180034a025202810315018103420206020f02187ee4a526eecd0ee4c456868901c39ef541f78512addc5a9e9701ff030008d6e402d4a214bcd301b3fb0fb8f2248acf01d79fe97f0304011c020c010f5ef7a13ea89402dbaeab2aa3bb02b3e32688ea01a898db7f03200180030f010101080142027002029b3ea0e21aa6a229f1d44e96f904debe8b01970301940204021101fe95f201b3e5e710aeb201d0b18d170302398af07ef6ad0ef49f11ede201859a884bfbbb01e703087f809a0efe8c09) (W 0xa601f9f5f701cd031301aabdc97f94bf01b5c4e71cd9a747032f2ec19502d5c28d1a9d8f01eed4b702c503000880034802510219020195012f0202c8020f7f8dc61f8db72ab6d501bdb0fe0f03070256528ea301aa8bd901bc8def01ac88f0018b0300021c02d591ed06bfb93fb83ac58c0385b9ff3cfffa7b030a02010201026b0101e20204026302210202023002290221023f022201a3dd9402feb8a732fb965ddaca4d032b02145698cc29e18051c7fe019093a901b7b7c75d032729e9f27effd90197d3880abfb214f2d1018181da4de28402df03018253f7dc01d5d0ac01ccb00190c3a502f4b5aa1f03510480031b02330b8fc42aa09d1ecfa703fed7ab74e4e86d03230237010a2aa0a54fab369a9304cda1e16a03050212022f0110010b01090101af04800303020b04addd0bc9c001adc4a23fc0f8019bc5ea1f030202dbbda37fb6cf03031304bb935eb0e801add1d85ff0ee27032e021409ccfa1a84f402fa94da2ec20297c39102c7032d020002131a819229bfa202fa94da26fe03bd0297b7eb02af031e023704aa835e9fd801adc0c8019bbeb627037314b4af01feffbb21f1fd04f9b209f3b934d6e601f3e3f201ef0334010a0480031f021a0278020602070280033c04800307020117c48f0ec3ee7ec3dd03d3f7dc1c88c54f031c0180037402190241021102150204020402000207020d010f021a0257)) (W 0x31f01fec9d62b93ab01b0f8d501f9c7ad73c38501970307010b01360200021d01500234011b37d37ead8c4dfbe553f2a101acd19f570341012205aab4f40184a18b03037b0101980201b90226021302220202010e0205020301800301a4010d01060130021b022d021d02050203021e014102fbb8a25cb9e80303160113012301320200022501fec5a401d7cbfd06c5ac2a968e01bc9cbb38a2fa01d7030701fef7903ef78806f7982ac7fa01bccea73986d203a703120201af0290dd13f98e5cfca4028adca70181a6e72f03171eedba079fe77eedca0eede9568fae02fa9c88058df203b7032f021002060213024f0204022202001fae8b01ada4844686b2018585fc01caf4f34f03010201ba0185a6c87f82e81e8bc201fcd8bb4d032a0116013d020f017801fef4db4287c60284ed53baef01d1da01aa83820acacc01ef0312023401282ac48101bccaae01e1c68f38fee00f036b0101fb0235012b02019902750216020502170215011a020f021a0235020402000203020502000201020102010205020c020002000205022502010201022e02000200010402800301c40256021a015e02800334020802100bf39302abdd7eade930cdb101afe78203fa859a3f03000280033902433f89b009a820d2e12adb9902a0a6e73ff2e515fb9703d7030c01020101840202860200020002350241012101170203020702000201)) (B (W 0x9801d79f9933f5d71f03110203011d011f023502166adbf514899f3590bd3ee5fe7390d00180cdd702ed030004800301be010a02447f86d8029e868125f1da2785c50f030508800301e002018c0ee784028bc28f3e87b901feface0fb6b916c799059e0301990201840201b5020a023a0201021002410480030002080201940265020f02170214020c08800316021706f28e729201fef2ae19f19d0282f6b218bbc73f030008800301a702030201024e04800301b002250231027e010807b9b17f87891f87c324a0c14a94af01b3c09502848505f50302011d011120f3927fabdc33dfd30281abdc0b9de504ad031020eba67fa3f033cffb0281a3f00b95f902ad036801720263020a024403959301a5b6a515933f969467cea074ecec7b03010204020008800316010102f4cd0181983ef5ce01a3f481028bc2a150c7a05e95ac01df0302022a013b02010119019fb5df01fedfde1edbde13e8e953e78a0293d6987d032c4fc3b57f98b50f96b509c5c029f3c57097c10189d3d201fd0358020c0205568cc902c0adc02ad5d801a7ce943c030902050201f2020c3f94900f94906c8629eaaa0fb4af0185b9f148d9dc019e969a03ef034402f8d202eddc01d5d7e5509a9e018593be0197034a02004099e206eafb01a1c3ff40ebe933035c0218388203feabf903e4cf24bfea01ca0318019feac77f90d254bcfa018192d306) (W 0xdaeeae1b03130207778c02dababa01ea9cef0b0303010d020027add901aee9cf01abbf9873add117030c021f0220020502037ef78b5e9d9d5fd6e772c0d319ecc7018f030702010208038ad45eadce67cb963fcb9472e7f12f030a06c9c701cfcacb01e6b8a007031337c00c9901bdd28c01808d9801e786821f03040203020c038df25eb0ec67ceb43fceb272eead1f03510293b70190b3b40196b00f96ae028198ae64e0dc02eefa04f7035c028003551e8ea106c2f101c1fda204d4a2940f0311011002183f83f3028c989954d8bc26e18b4cea9202cb031f02110204020e0101ae0128028003020280037454ecb542bced0591f90bf7cb06b7db12d5e5028795ca02df0367023a020c0218020b3ef7f802a2ba9d54ccc126c99526d8b601a7030701800303020a02070213048003020215048003060480030004c1972fbd89019af59f03f28201ff90a202b4e3800ad49f04ef031504d7af09b7bd2a88bf04b6c52ba5fd0280bed031b18304ef0309020102030204022414f2d316f6cf1f8eb401aab79301b891df5fa8fa06b5033344d847d504acf542beba01d7b3c90197caf2039b030154cdf409e6f50bbacc02ecb4af01aeb0a92f030e09a1f30eafe308d3b30480e3c96794b10197034401103eb59102d586cf02f0bbe958b8cf33031f09beef0eccdf54a18f04819dc16794b1019b031f06e9d029d3e801ffd5a2)))) (B (B (B (B (W 0xdbbc0183e4d001858d895dcf9f01e7034b024e023e3ec0fe13ec9202b8df8d06c8fe71b48e32bfe26f0304021740037c01800311022740033a020d0201e504800301e10184fab7019faed501a9adc31ed4d401e0d6ed019b0326012e1f8ba40185b187078ba01a8aaf01a9e4913d91d31ac0e439aecd03df0300018597ba06f1d319f0e201a9cac43cf8861aa79701eac3dd039f030c0101b406d6e501fed78519d5f401a9afd63cdd981a8ca901ea8e8102bf032001fef1ad19f09c01a9c9fe3cf7c03090e21f036b01fea2ee28f8e802abd6a00184c8af01c7ff1f0351020e02110200020002040201024a024b021b0100020406e1f00291e201fee29001a9bae13ce8a30181c9883f0301d83f92da0185b8b40f92d2019effb8079ada6bd48201be03260206021102000205021e010001040101021c0101020202070204020f02070200021202191f9dd601dbe3079dd20a80c001f99fdf01859ec401cf032c010402090176014a0204022f0101022b0213023f31e601d6eafa08fca413cc89039d87a93e032b026c020006e4d50294c701a9bdc63ceb8802bcf6881f0310015801050b9c7f84fd35839c02b18649d1ca6891ee34808601ef030601050110010c0fa4a66abc9454a18c7fc0cb01d18f9518d0a301af03000102db0232022302f9e702e8e4bc07b9e40291d4ad0f030b29c3820385fd02e8f0d207d2900291) (W 0x80d6ad019b03230104011c048ebb209de47dabe75986c77fd5ad5b030c010f0107013202320223022212b8e70497f5e201ada2c20b85fa41fadf5b033d1ffcfa01d5f0da68ddfb7fb4c37ed882570308020102011ff4a017e7b702e1fa8c29031a02230280031529d0d101adaa937ee6b8019cb7ae7ed0d31a88ce4be49b03cf032b011d0ec6fa41d9e902b9e98409bb9601ff95f70198c2e0038f03000efa95428d8402ba9c9f09eeb102fe970198f5fb02cf0308023f0f829954d6ea04c9f469c09a01fbc2c14bd2d505aee803cf030002460480032a02000222024c020d012d02010201020202030208040002040220022f020e01d387ba09d0b501d6fa9c018acbd92ec69a019b0300021402270204020355f68302b9f69a01ffb0a336a09a3d87f9028f0300020d02b9f2af01ffa8cd0198cc8b07031d0203020702070226048003150229048003005490eb03dce955de8d03c0dbbe5c9bac018f035001add1f60be4e278dda67ddbd14b030a0223020b7ea4e70891df02b297bb02f9d5a12b03230238048003350fd5e57de5a15986c7018503520102010101ad93f509aad47ed09a01fed68a019ca19020edb701bb031502000280030217899954ddd22ad9fb0290f3f02b033402800370011c01800309022302610102013501470280030f018003420210040302020180031101ff91911a9a8026e2299e0185b08040)) (W 0xb1b79903abe9c34903290102855e83118fc902da90de3e81a6170302880280034b3ef5d0028bc19676f6b706fdd05cf69401c7031e021341036f02042095e708c3fa01a6f653e6e52ff18d20cbf90281b1b77f030a7ed2cb22c9e402bd95b0019a99ee170321018003000203010006a1b47eefb00190929e44ea56a2f46b03017ee5ac26cbca09d7ba5dc79b0186ebc6548df401b703003ec7e55ffba77cdcf3018a97c913ad9c71beff770309018003027efce004aad526e2fe09eeee12b3c6018bf8f85f030605ebe87ee4e03795d601d0ee019adca93703093edcce7dddd3019dbba033965486a41f030128bfe44dbabd0388a3d70198f41703040684910efafb3efbfb26e3a709ef975df6d501abbfaa01fb030502800302028003020281030504800312018103010281030a0281030804800300028003080181030608800307048103050481030102810300021d048103010281031102810313048003021eccf82098c64e9dd114b5b101a9a2a51f033c0280030181021704b8890f88863f89860feded26f0b209fca212c0fa018c86ac01ff03157f908a1f908620dbd44ee0df2681ee02bf9601d6a0a202bf031701030281030c028103340180030e1ecadb2096a94e9bb425bcc30ad29901d5daf73f03007ef9811ef8fd7efafd4ec9d625eae502a88d01d6899902bf031f52b43ec5df019de7924ca9b005a3ff03ac)) (B (B (W 0x30a020d2fcba374c5d3028195cd39df25f1800b87d63f032f010b5f8cd30485dc0482a1a701e5e5a34bd88d1685ba3f0324010e088ba509c7bd01f6d7bf1699d44be4c452efcd01af03330280030b020219eb9f4febd402d49e8919eb9f0fd1825c979277032102140430010d023403f0e101daf9c534c3f002be8fef7ee6ec01ae03050180032f019ffe9c0184f29f4597c73f8cf8330318021d01800319022c0206028003110246024f0200021153f0e001a494d428d39503dcc0e5018b03040184c79601a8faa07dc6e102c5ec9c2da6973da3aa01eb03170211021f6a8c8725d2a3089f911fd8eb43848e02ffa8b45f031540030a0180030b41030134bbd30e9ff201fea4902cc19f0184c5db02a881d101e703030785bc7f87cb12f9d2168bd54298b072e292019480e803af0301dd0201820201c618f0c32eacae3eaaf755bdf91eabb203f3a1cb5f0302877ed6a401fd98a905a7c916bef234d48670e3c75f03029c0280032c04800359028103220280030e01800312018103050181030002800301ce0118048003030281034b02810303028103030280030002810308028003000281030b028103000280031f0280036c0880030001000481030504810301028103030481030001160481034b0881030508800301048103000100028103110207021f048103001786d505f61f85fa01d686e34e89f601d2b8b603c7) (W 0xb7ef01aaafc940d88201d4fc8801a30318028bd98502d5c8b9018299aa11cbec01a3031f028bcce902d5bc9d01828d8e11b3b45303310207010602060112088003080202020e020102031f88a804b5c10f88a426a2b101fff2b20790ac0ad0c301dd88f007af030182025c0203022a01ff88b542a09a3f88b556ac9057dc8738dff601ed03090245010001030204019bba018edf018fbed501929fc31bf5b05584cc019cd3d104df0300020102020100020403a9ea1f90b00390b456f2ba01c9f0dd0196eb6c918401df030d02000393ff1efac502fac976f8c901a9bef901af80d50782c9018180018c979306ff034207a6f83ef48306f48b019bb7f30f848b539d8202b791bb05af03001f89930389977be8bc01a4eca10791970ad2990187c4bb02df03001ec9d602c9da028fe8c10feda215aefe43d08528de9502b9d3be05bf030803acfe01f3ae0393c856f5ce01c9f3f10199ff6c9498039f030c0130038e9bc702de8baf4fb68115030301c6ddd901aed5cd01fee2930fd0b127aaf501ab0305010304bace02defcad309ad350a6ff01930334010002df868a22d6c330ae8d50b0dc27031d020c02460214025401e9b7ed0394b704a89602fb8102a5fa8d37eae003d3030102f5f20489d102dcbc02a5bd8337eae062f302b9e6a006cf0302020302140280032b0119020c08d6c7018599fb01aa91d57eeca20280ec)) (W 0x7f999005f9e73ae79404b4bc28f1de03ef0301af020301230f94cd01d89bb614c9ee0cda8476b4df09cfad52c9f102ef03018154dad518b323849a5e8bfd02c993823703030283c38c03fe87fb0cf9874ceaa51b030e010a013401d88fbf14bdf70cce8d76a8e809c3b652bdfa6f03160180032a020402800300027151efd201ff87ec54dcd034e7be29a8b5019b034301fedddb3eddd31492ec01fee1d30ca38275fddd0998ab5292ef07cf03353edee701a4aeef7edee301aa88ec6aee9422b6b652d0e903d703127ef0bd70ad01a4c0bb25dd8d01b2e4fa21f5bf2db1ea01ef033b01150201cd1f88c05fe1b80388bc01fddb9279b1e001b3036d5ece8302db99c93ecea5018596a914e18f2f0300020001becce52a94e67ecda93ecba9028bddb22af2ff5f030301bebdba7ebdfe028bce872ae3d4170317568bc301bef9fd7efac13ef8c1028b9561b5f201af030b01ada8c30eedee02b9b9bd070319021401beacc129f4c27ead853eab85028bbd8e2ad2db5f0307014302040201a50201811ef5b17ef5c129dff31a809e01edb5d413eaf101a5dffb05cf034c028003060480030c012f088003007ee7d429d28619f2b101eda7e713dd8401a5d28e01cf03243f8ee80ee001aab8ed0f93ec5cbaaa1482cc61e4d503af030c3f8eeb7f8ee701aab8f00ff7c35bd6da139efc1194a102df032d3ef2dd6df88701b2b0bd))) (B (B (B (W 0x85b00185b201ad8ba31a84bd1abaf249b3d001ef03019b01800300020c028003040280034a7ecd8a1ecd8a42ea9f01fcf707e9da2182831f8dc902b3c6e101c4f2c103ff032c0180031d01d6a1827ea9e646b9c56689e2019db0c841bacb1f8d9b42c79101ff030306f6ff04b18d019dfff04289f3019ec79101a9efc302cf0307028003140180030e0220021a0ef69101b7c17695159701859bfa01a7cfc03f030302800305028103020181032e3efa884fa6d73efbc0028bc5c6270301020a4103000181030701810300028003019541030010b10984c901c1bf02bdd38102d2e2a737031901320180031540033c02280201b601e6b70fee8c7e8aef7f89b63491f33fc9f001f3031204b2bd20c1e769ef837ff9af63031603ffa4208ece01fec5a16988d17fc69601d30301e601fda3ed6ac0850180a1f043030801fd9aac6aad83018098af23033301d6b7b302819fb403030601d6a3d5028195c503031901fccdc56993b57fcbc80183033a17e50e8aa901c8a3ee02819ae617030c15c00e888401c8a1c9028198c12703050af90dfdbd01c8978202818dfa17030f0dbc0e808001c899c5028190bd27032905eace6486857ffa97070302b62ac09702ef9d69dce17ff09e33031a7f98d43ed9a30198c442abb77f9bc401f5cb57929319c503ef037701839fcf01fdfeec01fe84cb01adf1eb33035a7de1b101fee5f201) (W 0x3b0c1bd3eb3ed0f99e601acf7d601ffa39c01d503320fe78a09dbd801adc4fa02cdd2aa08edb63703122080b102dbbc9203d3fb03fe8c89170356028003018e020201aaa1e201adbca70280acbe450301ac02200480031e0480033e022201add2cc12958b0588f806a5d902b2a0c3028f031904800317023a0119020f0102fd0176020b022e02800301ed0201bb02150235020f0880031c01feccc43eccbc01fed0bc38e2e62a9dae0184bc8139d79905b7030b08800358022d020b0480030c026f0201021302010274011c011e020b0204e25f8aa150e8a30186b09e01dfced5270301a102018e01feebab3eeba301aa94b901a6b9df2abc9517a2d62782d005b7030402130f99e13f99e901aac2ff01a796eb2aeadb17a2d627dfdc05b703470f9c8903b5c73f9c9101aac5a7019fa1bf2aed831f9cd21feab006f7030d3ee8e50fcede01fee98501adacce34a9f001cbe39c02e70302b3048003770280035903abc93f929301aabba9019f8dc32ae3851f9cd21fd6b401f70301e50200020102010203020102000216020404800300024b0254011b0101f801fec5f41eddee549aa50289eefe14cf8c50a9cc2d8ff501f703000480036b02000201020202000226027802000200027c0880031b54aceb06db01fed8b818c19936abe7018f88df3df1f60182b49107db035c0201020102020207020c02000201026b04e3e2)) (W 0xd8a5318801ff030440034e0280031402130117011902bda7aa26fad503dedeea07031501333df0bd2af2d40198ffff019ee9d5270376022e0108015e018003020101980144020e0214010d0119021e023f020002080106028003557f91ea4ddbbf1a99ec7093c401adb7f90aa3cf02b7030504800316010b0116011b014e011101050124020302800308027e01320204014f0115012d0180030e02031bb5d57efbd93ef9dd019ce3a234b3d77fce9c01f9030a01007f959b3f939f01b0ada2219cdb20dccf41ba8302db031a37b9b11ec1b27ec1c202bae2d368e7ae02bc8401fdfcc303db03057ed7fe03a193ce02e3ab41eade02e8fc01fdfcc302b703019701090124015d02000201db37ff8d1f878e7f879e01dad49c6199ef0e88fa02eb03039302190480030108800302a2010b015c05a3f93ed6ee0ed78b059156eb32f99f1ef78b0391f4ae7f83b803ff03260180034201220480031403c9c6dc02b0bc019c8cd847c4f801a5030802000190848e0f918c2f928f56a4966ce3cc19e5f937d3c801fe03171f979f7f97af019ce8a502f4ad018de642aa8f0183c88201df03001ee8d97ee8e902e1aebf42ea9030da41fbc90183c882039f0301985eb88a37a87eb7ae27e19c0397cec40396031402000201e3021b010902090230088003210fbbc201fed78802b9f8f506b9b002eca20198d2d16f030e011d02640201)) (B (W 0x9a83fe070301ab022002080200021b3aad3ebab5019f93dc01a9939f01a1d7d302a4d0e902eb03190200021e02030205020002040227020e021f3ea4d0019efdf701a8fdba01a1c1ee02a4bb846b032201febbfa0497a802d3efbf019ddda54da49201b903018201ff93a903acb03f93a1019eb4d4024ed2ee01dd030d07a5817ef2e402bdb5c90198c747a6c001b9f4cb77030607a6a97ef48c02bdb6f153eaea019ec0f36b031801ff8392039c993f838a019ea4bd2987bd22e6d05cfaa605d70302a30203028bcd8b3aa2e43480ec01add8e2028b03000200022c3ee4b075a6f669c4b602dcf4a2028b03660279022c04800311020f02800301b73aabf901b5fa967f8cd40f8ad45783ca6b030a020e02120254023401a99401fed3e92cafd03ed3e90283d03fd4e902bdd5d903b7030f0180034101ff8fbb5ac7953f8fbb02bfa24090bb2deff601d703010201927ec582208eb703fec5c21cf50aba8f01b2d1ac3f036c03b09f987ec18b359541d3eb019da5dc3b030b0209022d088003070480032a020c020442807f97ab1f97ab6f9e1fd7ea6ee2e8019ed8a301df030f0f81d30781d109d79f0cc18d5eaae001e1c7c401bcc7e803cf032e6d9b01c2ce3eeda3029d8a3feea301de849d02bdef93039f031d010602010211028b9ed701a8c43ed3990283803fd49902bdd58901af033502300207020002047ef2af1e) (W 0xc0028ba5c028fafd01aac4f902accfbc3c9fd73f030c7f819101aaaab21f818d5e859101a3d2a202b903170280030001fea68a78bc5cc6d301a293e43903150272023402cc802ba7a309a6c30d88a301c8b88c0482cffc3f0319020002b7ff2b93a20992c20cf4a201c8a48b0482bbfb3f030906f6d458ad9c14abda0392ceeb1e0303bb078ebe01e5917f90cd169dd901819db86192d52ad88222cfee03fb0301b60201ae025402019301ada1fa01aaa39a768ac143030002ca82e901aa8bba75f2e113a7e61b03180207020613b3b743b601aee7ce0b03410214020c028003192abdb201fef3b71ec13ef39a4ec7e61f93b77d0303010b010102fec101aaa8c60af2e8768fed01dfc1fc2f0301af0231021501fefefb14b48c22b992019bcac350e5db01ab0301987ecfce0ecfed4e80b202fdaaf901d6deb137036c020901fed88101fedde001b0ddcf43030e01450101a2048003370227028003230201d901bec4fb29a9a403a69ef30189b0ff2b032d021a02019f024102370df1d302ccd4845ea2bb07030001fed58437d2ec02c2d9f6430306020a020e04040b92b404bfaa05b4ea02afc4fd019be9926b03010202020002800305013f0216021101bd90f57fcc8101abc09a0703020211020002010201020a0245010306e1d601bda7ca7fe2d6079e800f032002240201020e0200010b011b2ab12ecdc42fadc602b9))))))),46351,⟨[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4],#[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44]⟩⟩

end MathFleet.W114.Branch47Data

/- A certificate for the 847-state zero subtree whose lower prime is 6007.
Each local proof checks at most 24 visited states. The bit and exception
readers use a single 512-byte word each. The soundness theorem for the zero
checker accepts any packet that supplies valid local prices. -/

namespace MathFleet.W406.SplitFirstCut

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree

private def packet : Packet :=
  ⟨.word 0xba753ebfefd77fa836285c67fffe09582a4020424b44a80d6009d617cfa7a2f5fc27eaa1ce9ff3cf3fbf7fff818a65834850b1a522a2a80804c49605a008950ed0597769022f9437016c019688006d59207d6d53146e898a805b8a26ea569c104503bde743c40250d4d8b70471702788adeff777082201cd12a0a86c09a229f2dbdeddbd1451144b22168896256aba106196c8698a4aa001624b8208bb25fb6e932816a0287ae942546d9d324591ef042034dba80002b6906ec1f52e54b7260451996f220a2a108426224a4d2a376e3e3f51108188449026a4311f80d050a1ea5eeaf3fb81ec7f3e642842b1540241d1ba437d29c99fdfe71b08aa58b6de0b15294a650a8aa522a200287a4b44d0b6ee3622604b100b140b69dbbb862012c4120891040b95a87ad3f9add97a8722450194ec1620886e6b0288856e0b4003892255076e20f63edfbd0b44b7dddd0e10c55613a20096858662091189220da4228840d552b60bb4e1b44d55400a8ad6960020b6a572bbe0c44ed09212b17c875aeae513452839c1ba3bdf058a9088fa22a40321402d5427d63bb451a0026dfe0ec9fbfe40844843504b519ab00181a5273d00d4429490294e500922815b02099134922851a513dfcfff7c828658a83fc4e6094a587e4324a8a6d77f7e8ac4fdfcf1faefa140405b589b48e4520275878a9e04a0ffe71660db12e53bfff9e77b7fef,
   .word 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301,
   46351, ⟨[0, 2, 3, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 4, 6, 4], #[0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 1, 23, 24, 25, 27, 32, 26, 28, 29, 30, 31, 39, 33, 35, 36, 44]⟩⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def state0 : State := (30, 536866807, 10633823966279326983230456482242756608, [536866807, 49209343, 499423, 28927, 43, 103, 1048447])
private def before0 : Position := ⟨2166, 169, 797, 819⟩
private def previous0 : List ZeroCut := []
private theorem check0 :
    (runZero state0 previous0 packet 536866808 before0).1 = true := by
  decide +kernel
private def cut0 : ZeroCut :=
  ⟨⟨state0, verifyZeroChunk state0 previous0 packet 536866808 before0 check0⟩, ⟨2198, 169, 810, 819⟩⟩

private def state1 : State := (32, 49209343, 2596148429267413814265248164610048, [49209343, 499423, 28927, 43, 103, 131071, 1048447])
private def before1 : Position := ⟨2143, 136, 789, 791⟩
private def previous1 : List ZeroCut := [cut0]
private theorem check1 :
    (runZero state1 previous1 packet 67108352 before1).1 = true := by
  decide +kernel
private def cut1 : ZeroCut :=
  ⟨⟨state1, verifyZeroChunk state1 previous1 packet 67108352 before1 check1⟩, ⟨2198, 169, 810, 819⟩⟩

private def state2 : State := (32, 54001663, 166153499473114484112975882535043072, [54001663, 499423, 28927, 43, 6007, 131071, 1048447])
private def before2 : Position := ⟨2198, 169, 810, 819⟩
private def previous2 : List ZeroCut := []
private theorem check2 :
    (runZero state2 previous2 packet 67108352 before2).1 = true := by
  decide +kernel
private def cut2 : ZeroCut :=
  ⟨⟨state2, verifyZeroChunk state2 previous2 packet 67108352 before2 check2⟩, ⟨2222, 171, 820, 835⟩⟩

private def state3 : State := (33, 1048447, 316912650057057350374175801344, [1048447, 131071, 6007, 103, 43, 28927, 499423])
private def before3 : Position := ⟨2131, 136, 787, 791⟩
private def previous3 : List ZeroCut := [cut1, cut2]
private theorem check3 :
    (runZero state3 previous3 packet 4194272 before3).1 = true := by
  decide +kernel
private def cut3 : ZeroCut :=
  ⟨⟨state3, verifyZeroChunk state3 previous3 packet 4194272 before3 check3⟩, ⟨2233, 171, 825, 835⟩⟩

private def state4 : State := (31, 21475231, 85070591730234615865843651857942052864, [21475231, 1048447, 131071, 6007, 103, 524287, 14810623])
private def before4 : Position := ⟨2300, 173, 841, 891⟩
private def previous4 : List ZeroCut := []
private theorem check4 :
    (runZero state4 previous4 packet 54001664 before4).1 = true := by
  decide +kernel
private def cut4 : ZeroCut :=
  ⟨⟨state4, verifyZeroChunk state4 previous4 packet 54001664 before4 check4⟩, ⟨2328, 173, 852, 891⟩⟩

private def state5 : State := (31, 39803551, 5316911983139663491615228241121378304, [39803551, 1048447, 131071, 15607, 6007, 103, 16777183])
private def before5 : Position := ⟨2370, 173, 867, 891⟩
private def previous5 : List ZeroCut := []
private theorem check5 :
    (runZero state5 previous5 packet 54001664 before5).1 = true := by
  decide +kernel
private def cut5 : ZeroCut :=
  ⟨⟨state5, verifyZeroChunk state5 previous5 packet 54001664 before5 check5⟩, ⟨2392, 173, 876, 891⟩⟩

private def state6 : State := (32, 14810623, 2658455991569831745807614120560689152, [14810623, 524287, 43, 103, 6007, 15607, 131071, 1048447])
private def before6 : Position := ⟨2279, 173, 836, 891⟩
private def previous6 : List ZeroCut := [cut4]
private theorem check6 :
    (runZero state6 previous6 packet 39803552 before6).1 = true := by
  decide +kernel
private def cut6 : ZeroCut :=
  ⟨⟨state6, verifyZeroChunk state6 previous6 packet 39803552 before6 check6⟩, ⟨2347, 173, 860, 891⟩⟩

private def state7 : State := (32, 16777183, 166153499473114484112975882535043072, [16777183, 28927, 43, 103, 6007, 15607, 131071, 1048447])
private def before7 : Position := ⟨2347, 173, 860, 891⟩
private def previous7 : List ZeroCut := [cut5]
private theorem check7 :
    (runZero state7 previous7 packet 39803552 before7).1 = true := by
  decide +kernel
private def cut7 : ZeroCut :=
  ⟨⟨state7, verifyZeroChunk state7 previous7 packet 39803552 before7 check7⟩, ⟨2407, 173, 883, 891⟩⟩

private def state8 : State := (31, 21475231, 1329227995784915872903807060280344576, [21475231, 1048573, 131071, 6007, 103, 8191, 14810623])
private def before8 : Position := ⟨2450, 177, 897, 932⟩
private def previous8 : List ZeroCut := []
private theorem check8 :
    (runZero state8 previous8 packet 54001664 before8).1 = true := by
  decide +kernel
private def cut8 : ZeroCut :=
  ⟨⟨state8, verifyZeroChunk state8 previous8 packet 54001664 before8 check8⟩, ⟨2465, 177, 903, 932⟩⟩

private def state9 : State := (31, 45083263, 5316911983139663491615228241121378304, [45083263, 1048573, 131071, 15607, 6007, 103, 14810623])
private def before9 : Position := ⟨2465, 177, 903, 932⟩
private def previous9 : List ZeroCut := []
private theorem check9 :
    (runZero state9 previous9 packet 54001664 before9).1 = true := by
  decide +kernel
private def cut9 : ZeroCut :=
  ⟨⟨state9, verifyZeroChunk state9 previous9 packet 54001664 before9 check9⟩, ⟨2493, 177, 915, 932⟩⟩

private def state10 : State := (32, 14810623, 41538374868278621028243970633760768, [14810623, 8191, 43, 103, 6007, 15607, 131071, 1048573])
private def before10 : Position := ⟨2434, 177, 893, 932⟩
private def previous10 : List ZeroCut := [cut8, cut9]
private theorem check10 :
    (runZero state10 previous10 packet 45083264 before10).1 = true := by
  decide +kernel
private def cut10 : ZeroCut :=
  ⟨⟨state10, verifyZeroChunk state10 previous10 packet 45083264 before10 check10⟩, ⟨2514, 177, 924, 932⟩⟩

private def state11 : State := (33, 925663, 1298074214633706907132624082305024, [925663, 131071, 15607, 6007, 103, 43, 8191, 524287])
private def before11 : Position := ⟨2249, 171, 830, 835⟩
private def previous11 : List ZeroCut := []
private theorem check11 :
    (runZero state11 previous11 packet 4194272 before11).1 = true := by
  decide +kernel
private def cut11 : ZeroCut :=
  ⟨⟨state11, verifyZeroChunk state11 previous11 packet 4194272 before11 check11⟩, ⟨2271, 171, 835, 835⟩⟩

private def state12 : State := (33, 1048447, 5192296858534827628530496329220096, [1048447, 131071, 15607, 6007, 103, 43, 28927, 524287])
private def before12 : Position := ⟨2271, 171, 835, 835⟩
private def previous12 : List ZeroCut := [cut6, cut7]
private theorem check12 :
    (runZero state12 previous12 packet 4194272 before12).1 = true := by
  decide +kernel
private def cut12 : ZeroCut :=
  ⟨⟨state12, verifyZeroChunk state12 previous12 packet 4194272 before12 check12⟩, ⟨2426, 175, 892, 892⟩⟩

private def state13 : State := (33, 1237441, 81129638414606681695789005144064, [1237441, 131071, 15607, 43, 8191, 28927, 524287])
private def before13 : Position := ⟨2537, 181, 935, 935⟩
private def previous13 : List ZeroCut := []
private theorem check13 :
    (runZero state13 previous13 packet 4194272 before13).1 = true := by
  decide +kernel
private def cut13 : ZeroCut :=
  ⟨⟨state13, verifyZeroChunk state13 previous13 packet 4194272 before13 check13⟩, ⟨2568, 183, 947, 976⟩⟩

private def state14 : State := (32, 2096893, 633825300114114700748351602688, [2096893, 925663, 43, 103, 6007, 15607, 131071])
private def before14 : Position := ⟨2615, 183, 964, 976⟩
private def previous14 : List ZeroCut := []
private theorem check14 :
    (runZero state14 previous14 packet 4194272 before14).1 = true := by
  decide +kernel
private def cut14 : ZeroCut :=
  ⟨⟨state14, verifyZeroChunk state14 previous14 packet 4194272 before14 check14⟩, ⟨2653, 185, 979, 998⟩⟩

private def state15 : State := (34, 524287, 40564819207303340847894502572032, [524287, 28927, 8191, 43, 103, 6007, 15607, 131071])
private def before15 : Position := ⟨2242, 171, 829, 835⟩
private def previous15 : List ZeroCut := [cut11, cut12, cut10, cut13]
private theorem check15 :
    (runZero state15 previous15 packet 1048448 before15).1 = true := by
  decide +kernel
private def cut15 : ZeroCut :=
  ⟨⟨state15, verifyZeroChunk state15 previous15 packet 1048448 before15 check15⟩, ⟨2570, 183, 948, 976⟩⟩

private def state16 : State := (34, 566911, 9903520314283042199192993792, [566911, 28927, 8191, 6007, 15607, 131071])
private def before16 : Position := ⟨2570, 183, 948, 976⟩
private def previous16 : List ZeroCut := []
private theorem check16 :
    (runZero state16 previous16 packet 1048448 before16).1 = true := by
  decide +kernel
private def cut16 : ZeroCut :=
  ⟨⟨state16, verifyZeroChunk state16 previous16 packet 1048448 before16 check16⟩, ⟨2594, 183, 957, 976⟩⟩

private def state17 : State := (34, 925663, 2475880078570760549798248448, [925663, 8191, 43, 103, 6007, 15607, 131071])
private def before17 : Position := ⟨2594, 183, 957, 976⟩
private def previous17 : List ZeroCut := [cut14]
private theorem check17 :
    (runZero state17 previous17 packet 1048448 before17).1 = true := by
  decide +kernel
private def cut17 : ZeroCut :=
  ⟨⟨state17, verifyZeroChunk state17 previous17 packet 1048448 before17 check17⟩, ⟨2663, 185, 984, 998⟩⟩

private def state18 : State := (34, 1048447, 9903520314283042199192993792, [1048447, 28927, 43, 103, 6007, 15607, 131071])
private def before18 : Position := ⟨2663, 185, 984, 998⟩
private def previous18 : List ZeroCut := []
private theorem check18 :
    (runZero state18 previous18 packet 1048448 before18).1 = true := by
  decide +kernel
private def cut18 : ZeroCut :=
  ⟨⟨state18, verifyZeroChunk state18 previous18 packet 1048448 before18 check18⟩, ⟨2693, 185, 996, 998⟩⟩

private def state19 : State := (33, 524287, 20282409603651670423947251286016, [524287, 210943, 15607, 6007, 43, 28927, 262111])
private def before19 : Position := ⟨2731, 189, 1010, 1010⟩
private def previous19 : List ZeroCut := []
private theorem check19 :
    (runZero state19 previous19 packet 925664 before19).1 = true := by
  decide +kernel
private def cut19 : ZeroCut :=
  ⟨⟨state19, verifyZeroChunk state19 previous19 packet 925664 before19 check19⟩, ⟨2756, 195, 1020, 1050⟩⟩

private def state20 : State := (34, 262111, 38685626227668133590597632, [262111, 28927, 43, 6007, 15607, 210943])
private def before20 : Position := ⟨2696, 185, 997, 998⟩
private def previous20 : List ZeroCut := [cut19]
private theorem check20 :
    (runZero state20 previous20 packet 524288 before20).1 = true := by
  decide +kernel
private def cut20 : ZeroCut :=
  ⟨⟨state20, verifyZeroChunk state20 previous20 packet 524288 before20 check20⟩, ⟨2758, 195, 1021, 1050⟩⟩

private def state21 : State := (34, 499423, 38685626227668133590597632, [499423, 28927, 8191, 43, 6007, 210943])
private def before21 : Position := ⟨2758, 195, 1021, 1050⟩
private def previous21 : List ZeroCut := []
private theorem check21 :
    (runZero state21 previous21 packet 524288 before21).1 = true := by
  decide +kernel
private def cut21 : ZeroCut :=
  ⟨⟨state21, verifyZeroChunk state21 previous21 packet 524288 before21 check21⟩, ⟨2795, 195, 1036, 1050⟩⟩

private def state22 : State := (30, 49209343, 10384593717069655257060992658440192, [49209343, 499423, 28927, 43, 103, 524221, 1048573])
private def before22 : Position := ⟨2834, 195, 1049, 1050⟩
private def previous22 : List ZeroCut := []
private theorem check22 :
    (runZero state22 previous22 packet 63926144 before22).1 = true := by
  decide +kernel
private def cut22 : ZeroCut :=
  ⟨⟨state22, verifyZeroChunk state22 previous22 packet 63926144 before22 check22⟩, ⟨2865, 197, 1062, 1165⟩⟩

private def state23 : State := (31, 1048573, 1267650600228229401496703205376, [1048573, 524221, 6007, 103, 43, 28927, 499423])
private def before23 : Position := ⟨2824, 195, 1047, 1050⟩
private def previous23 : List ZeroCut := [cut22]
private theorem check23 :
    (runZero state23 previous23 packet 1237442 before23).1 = true := by
  decide +kernel
private def cut23 : ZeroCut :=
  ⟨⟨state23, verifyZeroChunk state23 previous23 packet 1237442 before23 check23⟩, ⟨2887, 197, 1071, 1165⟩⟩

private def state24 : State := (33, 524287, 316912650057057350374175801344, [524287, 262111, 6007, 103, 43, 28927, 499423])
private def before24 : Position := ⟨2913, 197, 1082, 1165⟩
private def previous24 : List ZeroCut := []
private theorem check24 :
    (runZero state24 previous24 packet 566912 before24).1 = true := by
  decide +kernel
private def cut24 : ZeroCut :=
  ⟨⟨state24, verifyZeroChunk state24 previous24 packet 566912 before24 check24⟩, ⟨2950, 197, 1097, 1165⟩⟩

private def state25 : State := (34, 499423, 604462909807314587353088, [499423, 28927, 43, 103, 6007, 262111])
private def before25 : Position := ⟨2814, 195, 1044, 1050⟩
private def previous25 : List ZeroCut := [cut23, cut24]
private theorem check25 :
    (runZero state25 previous25 packet 524288 before25).1 = true := by
  decide +kernel
private def cut25 : ZeroCut :=
  ⟨⟨state25, verifyZeroChunk state25 previous25 packet 524288 before25 check25⟩, ⟨2952, 197, 1098, 1165⟩⟩

private def state26 : State := (34, 524221, 37778931862957161709568, [524221, 28927, 43, 103, 6007, 15607])
private def before26 : Position := ⟨2952, 197, 1098, 1165⟩
private def previous26 : List ZeroCut := []
private theorem check26 :
    (runZero state26 previous26 packet 524288 before26).1 = true := by
  decide +kernel
private def cut26 : ZeroCut :=
  ⟨⟨state26, verifyZeroChunk state26 previous26 packet 524288 before26 check26⟩, ⟨2995, 197, 1115, 1165⟩⟩

private def state27 : State := (35, 131071, 77371252455336267181195264, [131071, 15607, 6007, 103, 43, 8191, 28927])
private def before27 : Position := ⟨2117, 136, 785, 791⟩
private def previous27 : List ZeroCut := [cut3, cut15, cut16, cut17, cut18]
private theorem check27 :
    (runZero state27 previous27 packet 524288 before27).1 = true := by
  decide +kernel
private def cut27 : ZeroCut :=
  ⟨⟨state27, verifyZeroChunk state27 previous27 packet 524288 before27 check27⟩, ⟨2693, 185, 996, 998⟩⟩

private def state28 : State := (35, 210943, 1208925819614629174706176, [210943, 15607, 6007, 43, 8191, 28927])
private def before28 : Position := ⟨2693, 185, 996, 998⟩
private def previous28 : List ZeroCut := [cut20, cut21]
private theorem check28 :
    (runZero state28 previous28 packet 524288 before28).1 = true := by
  decide +kernel
private def cut28 : ZeroCut :=
  ⟨⟨state28, verifyZeroChunk state28 previous28 packet 524288 before28 check28⟩, ⟨2811, 195, 1043, 1050⟩⟩

private def state29 : State := (36, 28927, 590295810358705651712, [28927, 8191, 43, 103, 6007, 15607])
private def before29 : Position := ⟨2110, 136, 784, 791⟩
private def previous29 : List ZeroCut := [cut27, cut28, cut25, cut26]
private theorem check29 :
    (runZero state29 previous29 packet 77744 before29).1 = true := by
  decide +kernel
private def cut29 : ZeroCut :=
  ⟨⟨state29, verifyZeroChunk state29 previous29 packet 77744 before29 check29⟩, ⟨3034, 197, 1132, 1165⟩⟩

private def state30 : State := (30, 49209343, 170141183460469231731687303715884105728, [49209343, 7405303, 210943, 1951, 43, 131071, 33548287])
private def before30 : Position := ⟨3067, 197, 1142, 1165⟩
private def previous30 : List ZeroCut := []
private theorem check30 :
    (runZero state30 previous30 packet 72564392 before30).1 = true := by
  decide +kernel
private def cut30 : ZeroCut :=
  ⟨⟨state30, verifyZeroChunk state30 previous30 packet 72564392 before30 check30⟩, ⟨3103, 197, 1155, 1165⟩⟩

private def state31 : State := (31, 33548287, 20769187434139310514121985316880384, [33548287, 131071, 6007, 43, 1951, 210943, 7405303])
private def before31 : Position := ⟨3064, 197, 1141, 1165⟩
private def previous31 : List ZeroCut := [cut30]
private theorem check31 :
    (runZero state31 previous31 packet 67108352 before31).1 = true := by
  decide +kernel
private def cut31 : ZeroCut :=
  ⟨⟨state31, verifyZeroChunk state31 previous31 packet 67108352 before31 check31⟩, ⟨3131, 200, 1167, 1408⟩⟩

private def state32 : State := (33, 925663, 1267650600228229401496703205376, [925663, 131071, 16381, 6007, 43, 1951, 210943])
private def before32 : Position := ⟨3055, 197, 1139, 1165⟩
private def previous32 : List ZeroCut := [cut31]
private theorem check32 :
    (runZero state32 previous32 packet 3995648 before32).1 = true := by
  decide +kernel
private def cut32 : ZeroCut :=
  ⟨⟨state32, verifyZeroChunk state32 previous32 packet 3995648 before32 check32⟩, ⟨3167, 200, 1182, 1408⟩⟩

private def state33 : State := (31, 33548287, 1361129467683753853853498429727072845824, [33548287, 524287, 131071, 6007, 103, 43, 249727, 14810623])
private def before33 : Position := ⟨3189, 200, 1186, 1408⟩
private def previous33 : List ZeroCut := []
private theorem check33 :
    (runZero state33 previous33 packet 108003122 before33).1 = true := by
  decide +kernel
private def cut33 : ZeroCut :=
  ⟨⟨state33, verifyZeroChunk state33 previous33 packet 108003122 before33 check33⟩, ⟨3213, 200, 1195, 1408⟩⟩

private def state34 : State := (31, 49209343, 5444517870735015415413993718908291383296, [49209343, 524287, 131071, 16381, 103, 43, 249727, 14810623])
private def before34 : Position := ⟨3213, 200, 1195, 1408⟩
private def previous34 : List ZeroCut := []
private theorem check34 :
    (runZero state34 previous34 packet 108003122 before34).1 = true := by
  decide +kernel
private def cut34 : ZeroCut :=
  ⟨⟨state34, verifyZeroChunk state34 previous34 packet 108003122 before34 check34⟩, ⟨3240, 200, 1205, 1408⟩⟩

private def state35 : State := (31, 54001663, 348449143727040986586495598010130648530944, [54001663, 524287, 131071, 16381, 6007, 43, 249727, 14810623])
private def before35 : Position := ⟨3240, 200, 1205, 1408⟩
private def previous35 : List ZeroCut := []
private theorem check35 :
    (runZero state35 previous35 packet 108003122 before35).1 = true := by
  decide +kernel
private def cut35 : ZeroCut :=
  ⟨⟨state35, verifyZeroChunk state35 previous35 packet 108003122 before35 check35⟩, ⟨3278, 200, 1220, 1408⟩⟩

private def state36 : State := (31, 33548287, 85070591730234615865843651857942052864, [33548287, 131071, 6007, 103, 43, 28927, 249727, 16777183])
private def before36 : Position := ⟨3301, 200, 1228, 1408⟩
private def previous36 : List ZeroCut := []
private theorem check36 :
    (runZero state36 previous36 packet 67108352 before36).1 = true := by
  decide +kernel
private def cut36 : ZeroCut :=
  ⟨⟨state36, verifyZeroChunk state36 previous36 packet 67108352 before36 check36⟩, ⟨3336, 200, 1241, 1408⟩⟩

private def state37 : State := (31, 39803551, 1329227995784915872903807060280344576, [39803551, 131071, 16381, 6007, 103, 249727, 16777183])
private def before37 : Position := ⟨3336, 200, 1241, 1408⟩
private def previous37 : List ZeroCut := []
private theorem check37 :
    (runZero state37 previous37 packet 67108352 before37).1 = true := by
  decide +kernel
private def cut37 : ZeroCut :=
  ⟨⟨state37, verifyZeroChunk state37 previous37 packet 67108352 before37 check37⟩, ⟨3365, 200, 1252, 1408⟩⟩

private def state38 : State := (31, 49209343, 340282366920938463463374607431768211456, [49209343, 131071, 16381, 103, 43, 28927, 249727, 16777183])
private def before38 : Position := ⟨3365, 200, 1252, 1408⟩
private def previous38 : List ZeroCut := []
private theorem check38 :
    (runZero state38 previous38 packet 67108352 before38).1 = true := by
  decide +kernel
private def cut38 : ZeroCut :=
  ⟨⟨state38, verifyZeroChunk state38 previous38 packet 67108352 before38 check38⟩, ⟨3392, 200, 1263, 1408⟩⟩

private def state39 : State := (30, 49209343, 696898287454081973172991196020261297061888, [49209343, 33548287, 249727, 103, 131071, 524287, 39803551])
private def before39 : Position := ⟨3436, 200, 1282, 1408⟩
private def previous39 : List ZeroCut := []
private theorem check39 :
    (runZero state39 previous39 packet 67108352 before39).1 = true := by
  decide +kernel
private def cut39 : ZeroCut :=
  ⟨⟨state39, verifyZeroChunk state39 previous39 packet 67108352 before39 check39⟩, ⟨3480, 200, 1298, 1408⟩⟩

private def state40 : State := (32, 14810623, 664613997892457936451903530140172288, [14810623, 249727, 43, 103, 6007, 16381, 131071, 524287])
private def before40 : Position := ⟨3182, 200, 1185, 1408⟩
private def previous40 : List ZeroCut := [cut33, cut34, cut35]
private theorem check40 :
    (runZero state40 previous40 packet 49209344 before40).1 = true := by
  decide +kernel
private def cut40 : ZeroCut :=
  ⟨⟨state40, verifyZeroChunk state40 previous40 packet 49209344 before40 check40⟩, ⟨3294, 200, 1227, 1408⟩⟩

private def state41 : State := (32, 16777183, 41538374868278621028243970633760768, [16777183, 249727, 28927, 43, 103, 6007, 16381, 131071])
private def before41 : Position := ⟨3294, 200, 1227, 1408⟩
private def previous41 : List ZeroCut := [cut36, cut37, cut38]
private theorem check41 :
    (runZero state41 previous41 packet 49209344 before41).1 = true := by
  decide +kernel
private def cut41 : ZeroCut :=
  ⟨⟨state41, verifyZeroChunk state41 previous41 packet 49209344 before41 check41⟩, ⟨3407, 200, 1270, 1408⟩⟩

private def state42 : State := (32, 19799071, 41538374868278621028243970633760768, [19799071, 249727, 28927, 43, 16381, 131071, 524287])
private def before42 : Position := ⟨3407, 200, 1270, 1408⟩
private def previous42 : List ZeroCut := []
private theorem check42 :
    (runZero state42 previous42 packet 49209344 before42).1 = true := by
  decide +kernel
private def cut42 : ZeroCut :=
  ⟨⟨state42, verifyZeroChunk state42 previous42 packet 49209344 before42 check42⟩, ⟨3430, 200, 1280, 1408⟩⟩

private def state43 : State := (32, 33548287, 2658455991569831745807614120560689152, [33548287, 249727, 28927, 43, 103, 6007, 131071, 524287])
private def before43 : Position := ⟨3430, 200, 1280, 1408⟩
private def previous43 : List ZeroCut := [cut39]
private theorem check43 :
    (runZero state43 previous43 packet 49209344 before43).1 = true := by
  decide +kernel
private def cut43 : ZeroCut :=
  ⟨⟨state43, verifyZeroChunk state43 previous43 packet 49209344 before43 check43⟩, ⟨3503, 200, 1308, 1408⟩⟩

private def state44 : State := (33, 524287, 1298074214633706907132624082305024, [524287, 131071, 16381, 6007, 103, 43, 28927, 249727])
private def before44 : Position := ⟨3173, 200, 1184, 1408⟩
private def previous44 : List ZeroCut := [cut40, cut41, cut42, cut43]
private theorem check44 :
    (runZero state44 previous44 packet 1237442 before44).1 = true := by
  decide +kernel
private def cut44 : ZeroCut :=
  ⟨⟨state44, verifyZeroChunk state44 previous44 packet 1237442 before44 check44⟩, ⟨3522, 200, 1316, 1408⟩⟩

private def state45 : State := (30, 3995647, 170141183460469231731687303715884105728, [3995647, 925663, 6007, 16381, 131071, 566911, 1048573])
private def before45 : Position := ⟨3565, 200, 1332, 1408⟩
private def previous45 : List ZeroCut := []
private theorem check45 :
    (runZero state45 previous45 packet 7405304 before45).1 = true := by
  decide +kernel
private def cut45 : ZeroCut :=
  ⟨⟨state45, verifyZeroChunk state45 previous45 packet 7405304 before45 check45⟩, ⟨3588, 200, 1340, 1408⟩⟩

private def state46 : State := (33, 566911, 1298074214633706907132624082305024, [566911, 131071, 16381, 6007, 1951, 28927, 524287])
private def before46 : Position := ⟨3556, 200, 1329, 1408⟩
private def previous46 : List ZeroCut := [cut45]
private theorem check46 :
    (runZero state46 previous46 packet 1048574 before46).1 = true := by
  decide +kernel
private def cut46 : ZeroCut :=
  ⟨⟨state46, verifyZeroChunk state46 previous46 packet 1048574 before46 check46⟩, ⟨3621, 200, 1354, 1408⟩⟩

private def state47 : State := (34, 249727, 2475880078570760549798248448, [249727, 28927, 43, 103, 6007, 16381, 131071])
private def before47 : Position := ⟨3169, 200, 1183, 1408⟩
private def previous47 : List ZeroCut := [cut44]
private theorem check47 :
    (runZero state47 previous47 packet 566912 before47).1 = true := by
  decide +kernel
private def cut47 : ZeroCut :=
  ⟨⟨state47, verifyZeroChunk state47 previous47 packet 566912 before47 check47⟩, ⟨3553, 200, 1328, 1408⟩⟩

private def state48 : State := (35, 131071, 19342813113834066795298816, [131071, 16381, 6007, 103, 43, 1951, 28927])
private def before48 : Position := ⟨3047, 197, 1137, 1165⟩
private def previous48 : List ZeroCut := [cut32, cut47, cut46]
private theorem check48 :
    (runZero state48 previous48 packet 249728 before48).1 = true := by
  decide +kernel
private def cut48 : ZeroCut :=
  ⟨⟨state48, verifyZeroChunk state48 previous48 packet 249728 before48 check48⟩, ⟨3652, 200, 1367, 1408⟩⟩

private def state49 : State := (37, 13183, 36893488147419103232, [13183, 6007, 113, 43, 1951, 8191])
private def before49 : Position := ⟨2067, 136, 767, 791⟩
private def previous49 : List ZeroCut := []
private theorem check49 :
    (runZero state49 previous49 packet 28928 before49).1 = true := by
  decide +kernel
private def cut49 : ZeroCut :=
  ⟨⟨state49, verifyZeroChunk state49 previous49 packet 28928 before49 check49⟩, ⟨2107, 136, 783, 791⟩⟩

private def state50 : State := (38, 8191, 288230376151711744, [8191, 1951, 43, 103, 113, 6007])
private def before50 : Position := ⟨2063, 136, 766, 791⟩
private def previous50 : List ZeroCut := [cut49, cut29, cut48]
private theorem check50 :
    (runZero state50 previous50 packet 13184 before50).1 = true := by
  decide +kernel
private def cut50 : ZeroCut :=
  ⟨⟨state50, verifyZeroChunk state50 previous50 packet 13184 before50 check50⟩, ⟨3677, 200, 1379, 1408⟩⟩

private def state51 : State := (39, 6007, 35184372088832, [6007, 113, 103, 43, 1951])
private def before51 : Position := ⟨2060, 136, 765, 791⟩
private def previous51 : List ZeroCut := [cut50]
private theorem check51 :
    (runZero state51 previous51 packet 8192 before51).1 = true := by
  decide +kernel
private def cut51 : ZeroCut :=
  ⟨⟨state51, verifyZeroChunk state51 previous51 packet 8192 before51 check51⟩, ⟨3685, 200, 1383, 1408⟩⟩

theorem firstCut_valid :
    StateValid (39, 6007, 35184372088832, [6007, 113, 103, 43, 1951]) :=
  cut51.certified.proof

end MathFleet.W406.SplitFirstCut

/- Topologically ordered local derivations for the 369516-state 47 branch. -/

namespace MathFleet.W114.Branch47Upper

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree
open MathFleet.W114.Branch47Data

private def factors : Array ℕ := #[127,43,131071,61,751,47,8191,5503,13,524287,103,1951,16381,12241,154591,151,1663,4831,607,823,6007,1048573,19423,262111,9661,1048447,6143,383,15607,191,487,19,15583,391711,6121,783421,4194271,31231,499423,13183,249727,499711,6152191,3061,26161,2473453,770047,1236727,155383,1213,524221,1531,1397761,2795521,3571,7995391,3301,210943,388111,97927,24481,26407,1685503,52201,58367,572311,257,761,911,1117,4111,20983,24571,33023,48767,190753,33548287,33554167,67108351,113,563,617,1523,2063,8221,15493,52321,106291,116537,251263,699007,1572607,2096893,6267367,1031,6091,28387,66047,79103,101293,115823,147073,263071,374783,405781,3135487,3995647,12535807,16777183,31,281,2927,4937,4943,9011,9887,9931,26573,39503,39551,50647,52813,58271,98047,116447,154723,167863,183487,195967,233083,283111,288383,366787,457087,500953,566911,783487,786431,1178641,1566847,1568767,1994623,2113471,2289247,3145721,3340927,3405823,6681511,8999383,13394431,14941951,25161727,127860223,200555743,257239111]



private def encoded : Array ℕ := #[0x1a04ea400cd91b05fd0188108c40800b010a4f14052d0027,0x1e504805d0afe0404181606b801050a4f1e05240029,0x103de420a8e0810b902ed2c8b2f8080020b1b0005010186074c0025,0x53058402dc0da301149703af36992f8080020b1b0005011f2709095e0025,0x4b0dd904a624be120bca01e51f8f208080271f0105001b0b02084b0026,0x12068c02860ff0011a8e068d45d501ccb21b000a05011f1c07360027,0x5304dc250c9001fc2be809b674cf7ffdfe1939361b03020934087b0021,0x2fd0af7018b1c9a018e28e609996cce3fff803906361b000307020909730023,0x2704ed200cfb0142b00c8c01aeea03beb08015320207030a0036018c097b0020,0x3404a2370b85784e9b0d9101cdf901ffffe03202030a1b36093508700020,0x27099c018d17fb0149ae0cbb01c1a101b3cca809361b0a03023234086f0021,0x205b7310e8b029d34bd0aa4018ae0208080171b000a030702018508610023,0x10687280fb30239f40ad50198eb20808017361b000a07022908670023,0x2f00fd001a428d344249a098060b3208080020703001b36063908600024,0x1951fc303db528002f033ea0aa40189862080800207030a001b3617085a0024,0x4503e8690aa52520b1089756871bf3800636000a03077b074c0025,0x1389606a801928a2820ae089755f6408001030a001b3606300028,0x170586640da63a5c8a0f9801f1d52b80521e0a05011f062c0028,0x6805c25a0e9e0161b4109101ffd111cc1f0103005013062c0028,0x102ca360782140180bd14a002d1924bc3c2018709290216140007700122,0x1d04dc640cc4020185f115ad02dfc94bc3c21529021614000a01086a0122,0x46038a3608a50177a212e402b8cb2ad5803902161400030107540124,0x4e02dc42078d077da713de02c8e82ad58067021614000a0107540024,0x10b9002881dbd4e01808314a002cff52ad58029021614000a0107560124,0x204a26b0ad701018b9316a802edb22ad58009021614000a0301085c0124,0x1e18bc04ce40b701778012c902b7e11ec080021614000a030107490125,0x2103976e08ad140190a8179e02fabd1ec0803014000a0301063b0125,0x1104b0790bfe010196f519a8038be308e6a8561412030105350125,0x661ee905e3518e01759812c402b2fc03c7a01614000a030106380126,0x102bc5506b86601948118a703848a03c7a0471412000a05360126,0x5505dd01800fa61601a3c81bdf03adff2fff80803715301a04000a014d090181001f,0x2f0af0028a1d850201a1b81b8a03a89705aad08015301a04000a030124096d0021,0x404f15d0cc10601ada11d9803c7d405aad08015301a000a0301022a09750021,0x56159403b537bc03019fcd1b8303a3952080800201030a00041a3008540024,0x4b06991210971a01c3cc20d004819e03e880805b5601031202152a08770020,0x250ca3311ff54501c1a220bb03faf70880801a0412030156063d0025,0x7b1b8e04c146cd20019fb01b8303a2bd0397ea01030a00041a1607400026,0x803d94209dc0901bbf91fc803ece40397ea01030a00120448073d0026,0x4d05dc580f9c3001e08b25ca04cc8701ffffe01517023f27040003086f0121,0x14029c1405dc01a301e6e3278d04ddde2080800183023f27060003075d0023,0x202a42405f52301eb8427c104e8df20808067023f2706040007610023,0x904e1780cb20201eda827e504eed420808029023f2706040007630123,0x714d103ed36880101ddd324fc04c5bf1ec080023f270604000307560124,0x19f06a601de10ac4c01f48e28ff05809b208080022706040003010181085c0023,0x2502ac5006be6701d4d0239804adb00cdfa825270604120001074d0125,0x1904b0018d0bb70101d8f423ec04b9810cdfa84a270604120301074b0025,0x1910bcb02b71ebe0a01f3a328f504fdfc0cdfa87a27060400030107490025,0xc04e701ff0cfe13029ae930ac05e5b70fffd0800194372a24090c12070189011f,0xf04cf038a0c9b0302a0b832bb05f4bb0fffd0800195372a24090c120108018f011f,0x340de9069224ee0a0299b530a605e1bc0cefeb88372a24092c0c12010801860120,0x3912a1079e30c7520298ed30a605dfff06b1c4802a24092c0c12030108750121,0x40048a400ad227028ec12eb905c4f404b3a0800190022c0c0412030108640022,0x2804ac01a60bb1400292cb2ef905cfc604b3a080019109022c0c0403076a0122,0x1a2168407b63a9c0a029795309f05dbc404b3a08024092c0c0412030108680122,0x6604cb6f0bf4110288922daf05b48f438dc829022c0c041201075d0123,0x19b02bd7d06cc1102b789399106afb925e2c84b02250c120a0107590123,0x5503ec7e09ed0102bb9d3aa206babb25e2c83902250c0412000108630123,0x1e0c8f02c21fb60102b6ac398b06adc417ffb802250c0412000a0108580124,0x1a3048f01c70ad30402c7bb3cc706d9df1ebfff802a018e3900120c29154d09019e001c,0x828fc0aeb6bb4010288882cf905b3db0880802c0c04120301063f0125,0x104f401900d9e0802b18437e4069f8f088080750c04120003063f0025,0x1809c0029518ac0502c3953bf906ced5088080490c0412000a0307460025,0x402a93806870d02d4df40d306fc982080807e160604000a06480124,0x1a04cb1b0bef0102dcab41fa07908c71e790090103042c580219086f0021,0x43039b018308c40202e5aa438007a7a63080801730022c040301075c0122,0x404fa01e80cbc0102eb8a448807b6c03080802930022c06040107640122,0x5903976b089a0402f08445f007c2fc3080800930022c06040301086a0122,0x6f05d1260ed21102f3e346db07ccc720808017022c1604030107590123,0xf08e8019616d73702dbaa41e4078dc31394cc582c0604030106440024,0x4a15c7048737d40f02e49242fa07a49a1394cc022c160604030107540124,0x1f103934f08b7180380ad47df07edbe03e88080190300041657092408750020,0x70069a3410b301c10383f048ae07f6e701cfcce05716060400030215086a0021,0x6c0f9a01d528ac2702faf4478d07def61ec0805716060400030207560023,0x10059e01eb0dfd04038ec148fc0892cb2ad580026225160400011708690022,0x1cb04e801c00cda01039ea54bea08bbfe2ad5801739300225040001086f0121,0xc02e93907971a03a5aa4db808cec42080801730022504000a0108640122,0x130db102f0239201039b894b9708b3a516eff43002250604000a01085f0123,0x1c1079301f512f904038eb048fa08929d0cf0806225160604000107530024,0x1504ba220bb001c10395c34aef08a5960cf08058250604000a01074c0024,0x2079301ea12eb1e02d18c3fb706f2b208808047160604000a06450125,0x4122bb05ec59890202d89f41a107859d0880802c160604030106430125,0x3a1ea206ed4f8001038d8848e5088ecf08808025160604000a01074b0125,0x3e04af0a0bb13a03abaa4fd208ddcf08808049160604000a03074a0025,0x1068a01fd0fe80201cec52197049dbb0397ea7306041200030107420026,0xc2dc9099d77bb0101d4cf239404ada30397ea2706041200030107440126,0x210591280cf20c0282982cb105a4de0397ea550604120a01063e0126,0x149c312c001bfff020287c82cd905b2a70397ea0c0412000a0301073e0126,0x2618d11a301fcda0102d18b3f9906f2a60397ea160604000a030107420126,0x2ed05e201810ef21d03b4ae50da08f4d70397ea2c0604120301063e0126,0x3403a62008c3506bfe118d029aec0197e071041200030106340027,0x105cc760ec4346fa411ad02a3af0197e0070412000a0306370127,0x4429f808de6f860174f012a302b1f30197e01412000a030106330127,0x42efe05eb7ac244019ee81b8103a0f90197e01a0412000a0301073b0027,0x1d03840407e402d003baad51db09848b0197e07212000a030106320027,0x704ad300bd93603c3a6539f099c8522cd80020c010503431639085c0023,0x18009b26a199e0403c0e652fd0994f901f48043120a0305010c073b0026,0x103f07f0ad30d03d8b456f209d48d01ffffe0192e090225071312000901850121,0x103f801be0acf0103e2f759dd09f1827ffdfe341909022513120508780121,0x707ad01d013fb1c03d7ac56d709d19866f0802e0902250607131200097e0122,0x102865b05f60a03dee658bd09e5b566f08001890902250607131200050a01820022,0x106da02bd12880103e0ec599809ebab66f08019090225071312000509770122,0x6d14b206ad37861b03d5e9569f09cda153cab009022506071312000509700123,0x1417ce06ef3fa70203d4cf568909c9f72080800225060713120005085d0124,0x1e01bc2079349980303d4ce568909c9eb0887e825060713120005074c0125,0x1503c32e098e0903f1e75d9c0a979a0887e87606071200030507470025,0x123d807fe5e860103d4cd568509c9e1019aa80607131200030507430126,0x102ef01e107db0103ffb960c00abbaa0fffd0801a1312000305010c6c09600023,0x2e03b16f099b0403f8ef5ea30aa9bb01bbfbcc0c01050012131a2908550024,0x1606eb048a12aa2e03fca05f920ab2d601bbfbcc0c0105030012131a09095b0024,0x2903e601820a95060487f764cd0ad1fa0feffe821716010500131a023709730022,0x4b02f501a107e7090492a166f80aede62ce5fec409020613000501162901970a01890021,0x808ce02e81785010492a066e00aedd67ea8802916010500131a0602090a7d0022,0x2ba04c46d0bfa03049af369c80b84ea7ea88029160100131a06022e09780022,0x140595570dd71604a4e16bb90b9ed70397e7a82e02061a00030116093e0a01890021,0x75048b018a0adf0304b0bd6dbc0bbe856689908037191a1300050116154e0a0192001f,0x603bc4e09950c04ac926ce60bb2bb0fa0808015050300131a02190193097b0020,0x2607d2019914980604afce6db40bbbd00fa080801516010500131a0219370a01890020,0xc0687220fe2018604be8d6f960be1f71bedf8c06c1913000501165b374d0a019d001d,0x197049e019c0ba60104c6b56fd50bf7d605aad0803e0916010503001a025c0a01830020,0x1204e3440ca60704cbe370f10c85ff05aad0803e0916010503001a19240a01870020,0xc0de3029224b70d04ac916ce60bb2ae01ffffe019021a130003050116150a780021,0x30bed02831f9901ac04c5896fd10bf3fc01ffffe019021a0003050116093e0a01820021,0x3039901a008ad0b04d1fa71da0c95f601ffffe0021a130003050116095c0a780021,0x9049b570b8a0104dd9f758d0cb3c604b3f4a03e16010503001a0615240a01810020,0x2b03d4019209cc7904d6d073dd0ca28401ffffe01502061300030501165b0a790021,0xd298f06dd6c9a0104ac906cc90bb2a67ea880091601050300131a02190a770022,0x40cce0388218c0d04d59f73a60c9ec07ea8801601050300131a0602150a710022,0x2d03dd5209fb2c048de265f40ae1cb5ffe8002061a00030516018208600023,0xd10cb048c2bfe0204929f66e00aedce5ffe8002061a130005011629096a0023,0x63fd10bee01a7b90d04a2ea6aec0b99cc5ffe8002061a130003050116090a700023,0x3803a96308da5b04e3d577a00cc48f5ffe8002061a13000301162e096b0023,0x25058d640db42904ed8978d60cdd983fff8030061a13000305010909620023,0x260b713d601febb0204878d64b10acfd92080801601050300131a0602095d0024,0x1708ca018416f90304e9f178b80cd4ac20808001050300131a0630084f0024,0x2404a73d0ba701bd04f3fe7a970cefb42080801601050300131a1708510024,0x5e05a701ca0dea1804fd807be80d8792208080020612000301487d085c0023,0x4005aa600e935e0582a77db20d94fc208080020613120001487f08600023,0x570faa03b327f41904fcff7be80d878a11a3e8480105030012130602095a0024,0x30eaf068e26d31603f8dd5ea30aa8fc0397ea1a1312000305010c08480025,0x4471cf16bc02ac890304878c64b10acfcf0397ea061a130003050116084c0025,0xc039d6f08c34404f8db7aed0cfbd80397ea061a1312000547074a0025,0x105eb01890fa00203cbd953ff09b1fb798670120003050106300027,0x182797099b67d20103d1c4558809c19b798607131200030506360127,0x10197fb21e70391ac1803f8db5ea30aa8ed79861a131200030501073a0027,0x1d03e401ab09d60405a4a00184c40dedcf0fffe07c27060b000501074b0024,0x205b702b50de00105a8a00185ef0df7e90fffe00227060b3100050108570124,0x603a57908f70405aec701898a0e88810cf080491c0631000a05074a0024,0x1403d63809be0605b1ec018a830e90f80cf080771c063100050107490024,0x2d503d10e09ae1405b5c2018abb0e9ab60cf0804a1c06310a050107490024,0x2e05a2360def0505be93018cce0eb0e308e880490c0b31000a0507480024,0x50cf9058f21810105a1860183d40de5a702828027060b3100050107460125,0x400ea102e2258e0505adff0188e30e86a80282801c0631000a050107420125,0x2208cf028516e04005bca0018bc50eabb60282800c0b31000a050107400125,0x505ca0a0ec70105c6d8018dfe0ec6eb0282802c060b31050106400125,0x32cff0b8c74f801059fa50182fc0de0be79f8060b31000a0501073f0126,0x5905cf2b0ef0019805cd86018e9f0ed7ae01ccb25331000a03050c073f0025,0x1e732ec0ca10184a1010599cb0181fe0dd1c130800b31000a050106320127,0x804c8020bdd04ad05d990018f930ef78467800b120a05015f06350026,0xa02d28941db06f2e2016bfd10f5029ade16f00412000a030106300128,0x10d910197238a0a03be8652d0098dc016f043120a030501062d0028,0x301c9f22dd00494f90103cb9753e709b0ca16f0131200030501062f0128,0x10490260af6030595890181b70dc5c316f05e12000a0305062f0028,0xa09b15a18af0905d4f7018ed50eebf616f052120a030501062e0028,0x404c23d0bd80205e1ce018ff50f8d8701defa061f01510455063a0026,0x1029b1f06877605f1cf0192e80fb7892080801f010413064a28074e0024,0x1905d601f30f9b090681870196b20fe0a10feffe822a19020b13000115019609018b001f,0x909e803b91a9c0905fd920195850fd5e101ffffe01902400b130400011509760021,0x103d41309d62f0689830198c90ff5be01ffffe01902400b040001093e0901800021,0x8118303fb2d910a05fd910195850fd5da66f08009010004130b40021909750022,0x288049101880b820605f7820193fd0fc5ce3fff8002400b130400011708600023,0x501a8105ba44eb2605f6e20193fd0fc4ed208080010004130b064002085b0024,0x2af05d5019c0f9806069684019aa51097e366f080171f0004130b61020909720022,0x5205c20c0e9b6f069d99019bc110aae21ca3bc02640613040128075c0023,0x2706f601dd12bd0305efeb0192a00fb2a90fffe04a060b1304011f07470025,0x7109f401ba1ac4630693a3019a871090970fffe061060b1304001f07490025,0x3a09f82d19b871069d97019bc110aadb0fffe064060b13040106440025,0x305c502970dd60106a7c8019bee10c5a10fffe002060b130400011f08510125,0x1d3fcf0df101a6ee0105edef0191aa0facfd01defa060b130400011f07400126,0x1a503e72b0a981206aedd019fca10d6fa408053130400031f06320027,0x5059901ae0dc201a506b2c4019ff510e19240806f130400011f06320027,0x2c104c63b0bf101bd06c08201a3a61184a801ccb21c4404000a010c07450024,0x1be048d019e0af92006bbf401a28810f9ac7ffe06010004440b2707480025,0x270df501df24ad3e06babc01a28510f5cd2ef8010a0004440b06340027,0x1a6068d4a10a80306caf101a3f711a0bb79f8141f0a005e0b0607430025,0xc049d120af40406d4bc01a5a011b9e17ffe140b0a1f075f0c074c0022,0x3104841c0ac40805e9810190e10fa09d109043040a03011f062c0028,0x3f4db6118801cae83105ed850190fd0faae1109013040003011f062e0128,0x2f07e07313fc7806d1ac01a4c111b1d2109052040a03011f062d0028,0x38205ad0e0dc00106d9bb01a5c811c6c20fa0441300030501062e0028,0x208e101ce17aa2b58d20ec301e8a30bf41e000a05011f062a0129,0x20ac9641b880261b3109101ffcd0bf450000a03011f06290029,0x204f2bc7ebe0ce9f6026bfc10f5029ad50bf412000a030501062c0129,0x10ac801991bca0205deb8018fb30f84cb0bf451000305011f06280029,0x1870a314e802a5f00105e9800190cc0fa0950bf404000a03011f062b0129,0x28505d6280ecc0406e5e401a6c511e6b201f480540f0a03050c06370025,0x1ba0b9b01981d832406e2e701a5da11deb86780460f0a03050606350027,0x4003923108b03706fa9801a8ad129be80281aa800902141b0a03010e1909730021,0x1603fd2f0ac64006fdaa01a8de12a4980281aa8002141b0a0301060e15096d0021,0x3504e7019c0cfe160781a701a98d12aede0281aa800902141b0a0301062f096f0021,0x7211a002e02de83806fa9701a8ad129be04bc3c20e0601030a1b140209096c0022,0x4f03fa6a0a9b04078ca501ab8d12cbf74bc3c20e01030a1b14021908600022,0x5804b6220bc2020790ec01abf712d7cd20808002141b0301110639085f0023,0x7f04cd490c89580795a201ac9912e38f20808002141b0a0301111708590023,0x19d03c40a09a069079dd401ad9e12f9962080800e141b0a030117074d0023,0x3239d04d25ceb3106f7d301a8941294f9108ad0061101030a1b140208540024,0x4104f0670cf60107a3a001adaa1387cb05cbe61801031b04062707480024,0x2048c4c0ae10206f2b801a7991287974bbe11030a1b0407063a0026,0x32cda05c575c90206f6c401a7e51291f84bbe1101030a1b1406360026,0x303972208b81307aba301aefb139cb54080041b0f0a030706350027,0xe058b180dbd5007afa701afa413a7911ec0801807131b0305060208580023,0x1c04851b0ae24207bcfc01b0ce13cbc97ea8800e062b0a05010228150975001f,0x1b08dd3a17a40207b8ea01b0b313c0b52f80800e062b0a0501022808610021,0x802c06506c81b07c1c701b0ed13d7d92f80800e2b0a05010b0217085f0021,0xe11c502832e970f07b6d601afe113bab779f8110b01050a2b0607440024,0x1b05b5770e9f1407c9df01b1f913ecd279f8220b01050a0f0607400024,0x1ac04dc310c8b028e07d0df01b2f513ff8540800b01050a331106360026,0x18d04b9530bad2507dd9701b3df149fb401f4800d110305070627074f0021,0x190586250da801a007d5c701b3a6148bb37ffe060705030a221807480022,0x30fcc019528b701a307d5c401b3a6148ba74080110a03052b0706390025,0xc3cbd088a019f8c2f06f28901a7971285ff0fa001030a0f1b04062e0028,0x3930fb04fc7fe81307b6d201afe113baa40fa00105030a0f33062c0028,0x18705a6060db60f07f0f501b58114d2af2ef853041e0f0a052e0027,0x18704ad120bac3507e7d101b4dd14ba970888501e0f0a0105280028,0x1fc0a841619b75a07eeba01b4f814cbfb0888041e0f0a01052a0128,0x30f8401a027854606e1a401a5d611daaa06b8420f0a030505240029,0x3675c80dc602b4983006f28801a7971285fa06b81b0f0a030501062a0029,0x3d13cf3632b13607e7d001b4dd14ba9206b81e0f0a050105260129,0x1be06bc3110c1028f07fced01b5a114f0cb06b8510f03050105240029,0x4a02fa0507be01be0883a901b5d215818c06b8040f0a030105270129,0x4706d6a301a48e11bd83010b8001c81d9f04e0000a0305011f0627012a,0x4801a582108103aeac4706e1a301a5d611daa204e00f0a0305010523012a,0x1aa04ad390b99480886a501b5d71588ce04e01d0a0305011f0626002a,0x38058f01cd0ddd120895aa01b79a15afe76790881718010503001d1002090a700022,0x5002b70906af04089b8001b8e915befe67908817180103001d10022e096b0022,0x403ac0e08ff4308a6bc01baa315ddcb01bdc0f8090210030501183a1909760021,0xc02ba7606bc0408a9e801bab115e6ca01bdc0f8020610030501183a1509700021,0x10a88028d1adb0608a38e01b99e15d4ce47f8923a1801050310060209096f0022,0x120496270b8a0208b3e901bbda1680bf6790880902101d0005011829190a7f0021,0x29d05e3660f961808bdba01bcf91699e27ffdfe19180103001d10022e150a01810020,0x10483250ab21008b9b501bc9f168fa647f892091805031d1006025a09720022,0x690bb502ac1ec4010892d201b6c815a8af3fff8002101d000305011817095d0023,0x20ecd02bc26de018708a19601b98b15cfa53fff80020610030501183a085c0023,0x1109b45318d301a408b08001bbcc15f6cc3fff800206101d000501182909650023,0x1b108e029629c01108b9b401bc9f168f9f3fff800206101d0003050118090a6b0023,0x437bf089d019280290892aa01b6c815a7b920808018010503001d10060209580024,0x33ce608de019fd42a0892a901b6c815a7ae01a3f806101d000305011808470025,0x4e03830a0897028508d8eb01c0f116e0ce01bcbdd83d0b1d0f05010c021509690021,0x5c06e40189128a4508d5ec01bff616d8d301cea80b1d0f0501380c07410025,0x19a03fb2b0ab90408e2bd01c1bb16faac4bbdf83a0e06080507022809097f0020,0x1c048b3a0bba0d08edcf01c2ba1797d40298c3fa844e1908001d072e152d01980a01a7001a,0x140592030dc702ba08f3d701c3b717a8a60298c3fa844e19001d07282e15019a0901a1001a,0x170fa202c728ec0308edcb01c2b61797b47ffdfe190e08001d0702282e150a0191001e,0x29f148103ae35b90108ecbd01c29b1794c24bbdf8090e0608001d0702282e0a01890020,0x104c8540be6020982db01c5c917cfd44bbdf8090e0805001d070228190a01820020,0x5058f1f0dcb1808ddad01c19c16ecd93fff802802071d0005080e17096d0021,0x1f1eae04b850a32708e98401c1ff178bba3fff802802071d000508060e090a7b0021,0x7c0481490aca28098cbe01c6f417e9894bbdf83a0e08050b07021709097d0020,0x18a02934105d40309949c01c7dc17fdb255a8820902070b1d00080e322e0a0188001f,0x19802b73c06bb3209978701c89d1884ea55a88202070b1d0005080e32150a7b001f,0x3407ae6413a70193098abc01c6db17e3dc2f80801702070b05080e3a086a0021,0x2b09c401b518fa340991ea01c7bf17f7832f808002070b1d0005080e3209670021,0x19d04da000bfd05f709a58101ca8218a8c73ffffe090e06050b023a41087b0020,0x6817b403803cf84f0987e601c6b917dcd622f7980e0805001d0b07021709660022,0x5f905e5490eed68099f9a01c9b91899ce22f7980e0608001d0702018408630022,0x1c08c91d15c005f909a4ff01ca8218a8bb22f7980e0608050b07023a08650022,0x1a950ce09f601d2a30108ddab01c0ff16ecca17d89002070b1d000508060e09610023,0x3557850adf01e2aa0308dda901c0ff16ecbc79f8070b1d0005081106084b0025,0x18b0486000adc059109bedf01ccae18e9e101dde41c0600077460064d0023,0x1865cc90af601f0d10508dda701c0ff16ecb440800b1d000501081107370027,0x1909e73919d1018609b9f001cbf518dd8540800b1d0f0005080707390027,0x74189098501aae00208928701b6c215a6d32b80010503000f1d1007340028,0x1fe05aa560de14709c7fa01ce9a19829b408010030042041106380026,0x2405fa01da0fe31909cff201cef61996de409e460f00080b1406380025,0x1f039e0808b70b09dfcc01d19119c0a94bbdf866020304063d0e090875001e,0x29106a103108f01f109e5ae01d19e19cfba409d8029025404063d0e09087d001e,0x1f2069e0d10b84809df8f01d19119beff3fff800e3d06040302660762001f,0x1c412dc1830a801ac09dcc501d18c19b8b80fffe03d06040311540207580021,0x2d016d81f3ad91609dba901d18819b58c4bbe11380304460606430024,0x401cc0404a8b0609d7d101d0e719ab972ef838030f044605310026,0x70a9a01f71aed01ec09cdb601cef01990a72ef804420f00080b06310027,0x10687190fcc2a09f6a701d1dc19fae40fa003000f6e4505290028,0x103fb3a0aa90e09fcde01d1f81a8bb220808020040801001b110208500024,0x1704fc01b20cf7010a86f001d4ed1aa6a92080800e06101e00050102018009690021,0x3504f4480d82010a9a9a01d9ca1ad7fb208080020805001e2b07181709640020,0x3059002960cff040a93f101d78b1ac7e84bbe071e000508112207410023,0x40048d450ae7250aa3cf01daa11af0e07ea8800e3c06080105001e02090a72001e,0x1f02a8018206832f0ab0de01dd831b93c43ffffe09021e0508113c175a0979001d,0x21078901ef12c6010aaee401dce41b8ec131bb80173c11080105001e02090a72001e,0x1308b101d116ae260aa3ce01daa11af0d42ad580021e00050108063c0e095f001f,0x1b05ab01890de1560ab6ee01df851ba3be0fffe03c06080105001e0e084e0020,0x3205c8350ea6150ac0db01e0ba1bbce42ad5801702010500630e21086c001c,0x170b90711c961c0abd9e01e0941bb3ea0880800d000501110678074b0021,0x1704db01be0c82020acaa201e18a1bd4fa2fe98002202200050108110c090a71001f,0xe24f306e45fee300aa3c401daa11af0a77ffe0611080105001e0d08480022,0x210af303eb1bd10e0ac8b701e1851bd0957ffe0611080105002220084c0022,0x18405d001d10eda280ad4a901e58b1beed75fd180020d000501081820090965001f,0x1d33d90ad70185cd01d10a9fd501da991ae6a25fd2221e00050108110608470023,0x19203ff5a0adc0d0aded901e8851c89e72f80803b0f0005080720170857001f,0x29d03802e0888080ae6d501e9f61c9eec55a882210200050706205909097f001d,0x5103d70509a7130aecd401eaa81caecc3fff805920060705000d0209097a001e,0x704f003a30dc4010af19601eab31cba9e79df803220070805000f0221090a7e001c,0x502e6019407a1020afbb701eebd1cd5f101ffffe023020f000508072017150a7f001b,0x1f05db02e40fa7390b819f01f0d31ce59a01ffffe023020f000508071709018d0a0185001b,0x4d0cbc0591218b030afbb601eebd1cd5e8018bdce0091720070805000f02230a7e001c,0x209b203f019a6010af19501eaaf1cba9555a88221020f000508072032096b001d,0x610c805d72bdf020afac701ee9f1cd3bb55a88221020f000508072017090a7d001d,0x1b604e37f0cc9650b91bf01f49b1d8ff4018bdce009200708000f0d02322e0a0187001c,0x19904ac1d0ba501b60b96a201f59a1d9cbd018bdce020070805000f0d0232150a7a001c,0x1cd1db309d44df43f0af0bd01eaad1cb8a12f80801720070805000f0221096a001e,0x3bf0ec801c425f3160b8fa701f4811d89fd2f808020070805000f0d02320966001e,0x303be31099a5b0ba5b001f5e91dc38445eeae41212006000f02092e090189001c,0x4905924a0dcf0b0baef501f6d01ddbe07ffdfe192e200708000f0223150a018f001a,0x3606f75c128a5c0ba5af01f5e91dc2ff3ffffe09020f000506202141097b001d,0x3f05bb060ddf02b40bb6c101f88d1defc73ffffe09020f000508070620230a79001d,0x2416e902aa3aeb5d0ba5ae01f5e91dc2f82fe8be212006070805000f02090a78001e,0x400ca501942083180ae49701e9991c989722f798020d0005070620590867001f,0x6830fe0b9a0180d5400af0bc01eaad1cb89a22f798020d0f0005080720170965001f,0x1f558e90fda01e7c7010ae49601e8fc1c989017f4a02006070805000f0d0209600020,0x5c03d22b09bd030bc3af01faae1e90cf01c5ec80093b1e0f05080c02340973001d,0x408ec029617bc300bbef401f8d81e84c155a882020c070805000f1e3b090a72001e,0x604bb01a50bff1d0bcbc101fbe31ea5fb55a88209650c0708050002230976001c,0x2808f301c917e5280bcaf601fbdf1ea49d2f8080650c0708050002210862001e,0x300dad01fa238d2a0bcaf401fbdf1ea4930fab800c070805000f1e0d02095c0020,0x3804d86a0cc93f0bda8a01fdf31ecbf73fff80020f000507063c63090973001d,0x1a62c811a50280fb030adc9201e7b11c82f1038bd80d0f000508070620084f0021,0x2319d4058343d31a0bbeda01f8d61e83ec038bd80d1e0f000508070c084b0021,0x805bd6d0ddd03bc0be0d101fefe1edda5038bd80d1e0008070660074c0021,0x7489f10a601baff060a93ef01d78b1ac7e22fea2b1e000501081107390025,0x2d018c90199902edce070adc8e01e7b11c82e12fea2b1e0f00050807073b0025,0x4603fa110ab80c0bed820280f51efcdc0880800611330507207907560020,0x370af301fd1cc4090a84f801d4ad1aa0f325e0330105000f1e10073a0026,0x1409813c17b51e0be8ad0280ca1ef0d225e03301050f1e3806340026,0x3607f002b514db1109fcdb01d1f81a8b9a19e61e1b0f0001080407350027,0x21048c018a0b9a010bf5f40281a91f94907986224503000f140607470022,0x303da1e09eb01880bf29802818b1f8a9f40802b4503000411063b0024,0xa04e15a0cbe030c838e0283e91fb78d5ef2ae022201000f04101c0909690020,0x2805d8019d0f98030c88970284da1fc4b279f8070b3300101114074f0022,0x1203d25d09d6010c97ac02879a1fed8209aea8a0690c140b01001011240977001e,0x206ec019112af490c94ad0286e81fe4e5039cc0a002111000010b140c690972001f,0x20cb503b120ff0b0c93940286e01fe1d12080800c140b33010010110209670020,0xc03ed630aa6190c8fa60285fd1fd7a402fee0061110000133141c08580021,0x513d1068a34a81b0c8fa40285fd1fd79d4bbe11100001330b1407480023,0x508c4029516d10f0bffd10282c51fadd92ef80b01000f04102b07410024,0x1a0588690da4080ca488028cbb208ecd2ef80b33000f04100707470024,0x2305ac01e10df4400cada3028df420a6d120808055221110040706020868001f,0x6905bb190eb4600cbcca02918520cf8614bec3802a2f070300100c246b09018d001a,0x28e03fc3f0ad0018c0cb4fc0290aa20bae903e88080020703000410220c2d0971001c,0x5f08ed3f1795210cbc810290ec20cdc003e880802f0703000410220c240975001c,0x1a0481530aea020cc5d70291c120e6dc03e8808002030410220c0e35086f001c,0x310db01b22bf5010cb4fb02908f20bae001ffffe00c221004000307022f0970001d,0xa19a202cc42b9110cb4b0028fdb20b993208080020703000410220c0e096d001e,0x1d50492510add080cd7ff0292ee2196e301ffffe009021803041021340875001c,0x1bd08b9761689020cd3f00292c9218bf155a8822110040003071802090974001d,0x5cc0c8b01831fab6f0cd3830292c92189d747f89202180703000410210861001e,0x1ab10b901832ab27c0cd2f60292c92189b317f4a00d10040003071802085c001f,0x2723d004ce5d9f420cada1028df420a6c75fd2221110040003070608560021,0x43048a500ac2140ca996028da4209c824080072b0300101114074b0022,0x2f04fd210cf3050cf3b40294f121de970bd282a0240614010010110d09370a018d001c,0x105d02a0ef1050ced9c0294c121cde10698c380090d1100030114060201920a0182001d,0x7808dc6416de010cf2ec0294eb21dcd20698c380090d11100003011406240a7c001d,0x5513e801ec348d030ce8830293e321bff4018ff29802061401030010110d090a77001e,0x6104db7f0cbf790cfd9a0295e521f7dc018ff298021401030010110d19096b001e,0x104bc3a0bd8020d85d50296f9228ea301bde2de090d10000301140e190972001d,0x3c0a9101dd1ad6680d84ef0296f9228c8e4bbdf80e0614010300100d09096b001e,0x69058c01a00dd4020d90cf0299a522ab842080801714010300101121085d001e,0x551cdc038e4bca3d0ce5a50293d621b8ec2080800d11100003011406020964001f,0x1f0eb102c12684550d82810296e42284b62080800d1000030114060e0858001f,0x604f401a10d84030da7fd029fa022e8d00fffd0805d02100001180c2a3709018a0019,0x204d801b50ca3020da2a5029dc822d9d303e88080231004000301180c24096e001b,0x1208fb02a017c4020da7a9029eff22e6e203e88080230210000301180c2a0976001b,0x1911cf04d02e9e010d9fa3029cf722d1cc01cff0800c18010300041002230969001c,0x5003cf018c09e3030db3aa02a2ab2386a605aad080090d10040001180c29240a0188001b,0x11038e2c08ac1f0dbde802a3f623a1de01ffffe05a02100403180c09018b090184001b,0x5405e2370f872c0dc2bf02a4a523ae8601ffffe015020d100400010c018a0978001b,0x10ab8018e1bca2d0dc2be02a4a523adfe01bde2de0c1801030004100d02150a77001c,0x409c301f41985120db1dc02a1cd2381f047f892020d10040001180c290970001d,0x1e13a8029632e4040dbb9f02a3c1239af547f892020d1004000301180c090a76001d,0x4a5348909b70188c8620d9ba9029ca922c79f05cbe60d1004000301180c0852001f,0x4103e40009d804a50dcfb202a5e023cfe705cbe60d0610040018470754001f,0x80594018f0dc8060dd3d102a5e023dada7ffe061110040003010d08500021,0x13c8c06ae019cd6150ca995028da4209bff408011100400032b0707480023,0xc349008bf0189ab010ce5a10293d221b8d5408011100003012b1407440023,0x1a201b2b41ab903d3da170ca993028da4209bf72b8010040f0003012b073c0025,0x803fc0a0aa54a0de1f702a88124809701cea80d1101040b3d06450020,0x508f82a1796390ddcfe02a7e123f3ac4bbe1101040b382206410022,0x1503ed01960a9c1c0deab602a8a124969601cea806070f040b223d07530020,0xb05df01bf0f88520df2dc02aa8d24abea01bfa20d010f040b380c074b0020,0x1908ef01ad17a1070de6b702a88f248be62fea380b040f2b0706420023,0x18202c80a06df340dfb8702abf324c1dc2080803b1104000807061c02096c001d,0xa04a101930b9e020e84e302acc824dbbe4bbdf8210204000807061c0e090a0186001b,0x1805dd01900fb9070e89de02ade324e8da4bbdf80204000807061c0e230974001b,0x19603f7480ae93c0e928802aefe24fee155a88268020d040007060e09090182001b,0x7d05ad01940e8a020e9cd102b0d8259ba702f7c08019260d040008070e09240a01920019,0x7908df029d179b240e99a302afcf25929f01bde2de090e070800040d0226190a018d001a,0x4905bb600ed6790ea28202b1ec25a9ba01bde2de0e06070800040d0226150a0187001a,0xb068c27108f490ea7bd02b2cc25b89001bde2de0906070800040d02262f0a0189001a,0x6704dd5c0cae030eb3ba02b3a425d7bc0196fbee2f26020d04081934087e0019,0x1e818f703bf42801a0e98db02afcd2590d655a88226020d04000807060e090a0186001b,0x10994019617ee020eb3b802b38c25d7b255a88226020d040008070e19097a001b,0xe05e1100fa6020ec2f702b4d826809e02f7c0802f1c070800040d02155c0a018d0018,0x209bf019719c2150ec1c602b4c825fca501bde2de15020d040008071c192f0a018c0019,0x5705977f0dd0060ed38d02b7ec26ab9e02f7c0802d09020d04081c193509018e0017,0x60ab801e61bab040ecfcc02b79526a1f601bde2de2f09020d04081c193409018c0019,0x50e8602cd25d1160ec1c502b4c825fc9e018bdce0190e1c070800040d02150a0189001a,0x3a03e30d09dc6c0ee1d002b9fa26d0d60cb18b8035151c06080d022d2a0901950016,0x311ccb04df4ba8170ec1c402b4c825fc9755a88209020d040008071c0e190a0188001b,0x18808ee7f16e4310ede8f02b9a726c7bf55a882020d04000807061c0e150a0182001b,0x102c42906eb1e0e81e002ac9924d3a54bbdf80e1c070800040d02170973001c,0x3d0de302bc24cc010e84a402acc224da904bbdf80e1c060708000402210973001c,0x1259504f36281010e98da02afcb2590cf4bbdf80e06070800040d02260973001c,0x702ad705f66fcf010ebdef02b4be25f2d04bbdf80e1c06070800040d02090a0181001c,0x77059a260dca010eeeba02bae026f1b82fe8be261707080004110221090a018b001a,0x2106b401b810da010ef4ca02bb862781aa2fe8be321c07080004110221090a0187001a,0x1e004d03d0c956a0efba802bcc82792e822f798210211040008071c17090a0186001b,0x204dc5b0c87020f81d602bd8527a3ae2080801707080004110d02260973001c,0xc049b1e0aeb360f8dab02beaf27c1993fff80090607080004110226230a0187001a,0x2f3049d150afc018b0f86d102be9a27affc2080802106070004110268086f001c,0x367de0e9b0291a2290e81d502ac9924d2fe208080020d04000807061c0e096e001d,0x18c1ad003d544eb020eec8002bac526eb8e208080020d11040008071c17096e001d,0x1403f30b0aa50c0f979b02beff27dad622f798210e040008071726086c001b,0x18208a74b15c1010f95f402bef727d7a5208080171c070800040e210867001c,0x203fd0a0aac090f91f602beed27ccf62080800e0d0807061c4b075e001d,0xa0190a112d402f9f82a0e81d402ac9924d2f717f4a01c0607080004110d020969001e,0x6112a702802edf0a0f91f502beed27ccef17f4a01c06070800040d0e085d001e,0x805c901a20ed0010fa6ea02c1952882a522f798020c070800040b113b090a7d001c,0x103bc5b09b3010fafd002c3942899a601f3f0800e0c07080b0d024b15090181001a,0x1db03ce01ea09de010fbccd02c69228bbcf1fdfa0e024070800040d28152d4c0a019b0016,0x3907dc01f114ab060fbcc802c69228bbbd01ffffe00c070800040d0228152d0a018b0018,0x1f604da390cb0120fc4cb02c88328d0c701bde2de1528020d04080c0e340901880019,0x1e705a8570df0010fccc702c8bf28e5b002f7c0802d28020d04080c093509018c0017,0x209bc7918b2020fccc602c8bf28e5ad01ffffe034090c08040d02282d09018b0018,0x30e9e01b924d4018d0fca8e02c8bc28deff018bdce0090c070800040d02282f0a0189001a,0x4a20b40493548b0e0fb8cc02c5e528b1914bbdf828020d040008070c0e090a0186001b,0x303942c08c5620fdc8502ca9a298d934bbdf84121020b04000c0e150901880019,0x3703cd5e0999020fe9b302cccf29b0ba17bbfff82a2d150708000b23244c0a01a70014,0x550595000dc105ea0ff2c402cdd629c7ff79f880804d2d15070800040b4c01990a01a50012,0x107bf018013a1010fe8df02ccb429aee705cbb78824230b0008070c152d2a0a019c0015,0x4a03ef420a8d010ffa9c02ce8229dbee1fdfa0e05d242f000807156a2a4c0a01b40013,0x3204af0d0bac010fe29502cbd5299dd402f7c0802f23020b04000c15018f09018e0017,0x17138301fe3197320fe6c402cbe229a98002f7c08023020b040008070c152d0a018a0017,0x1f05fb480fa502851088e802d29e2a82ce05cbb78824230b080c0e15352a09019a0015,0x10ae802c21ca75910849902d0a429f69402fec3e835150e0c08040b232409018d0016,0x1010d204ac2bd4011080b202cf8929ebfd01f3f080150e0c08040b0223340901870018,0x1ad04b60c0bc5031097f102d3f52aa9fd5fd0f9e05d350b080c092d2a4e0901a40013,0x4a08a93b15ed011094e102d3c62aa1c306bfff983523020b080c092d2a0901980015,0x370cb85d20da2610919f02d3b72a989e02fec3e82d090c08040b02233509018b0016,0x2a304a6410ba21c109df202d4942ab9b902fec3e82d090c08040223346a0901950016,0x804c47c0bc90310a6a402d4ee2acf9801ffffe023020b04080c092f3509018a0017,0x381b8302cf46a32910919c02d3b72a988b018bdce023020b040008070c092f0a01880019,0x30788018212e5280fd9cc02c9fa2986da4bbdf8090e0c00040b022141090187001a,0x264bdd0b8a01c599030fe0d402cafc2999bf4bbdf8090e0c070800040b02230a0185001a,0x18006f702b912d2040fafb602c38c2898d82080800e0c07080b0d024b086d001c,0x557b50cea01e3e12a0fd9ca02c9fa2986d32080800e0c070800040b02210971001c,0x60a93028a1ac101880fa5a102c18227fe8f0f9f800c070800040b113b0859001e,0x18901aa9b158f03bcbb360dfb8502abf324c1cd05fd880d1104000807061c0858001f,0xe02b9ca2bc406b1fa530df9e002abee24be904080070800040b112207470022,0x5503d601d409c30110bcec02dafc2b89ec0ffffdf82409180001081426196b0a01940019,0x902de01f507ab0110b5af02d8a82af5ea01ffffe009021800010814062601880a0184001b,0x2509a604b018b24d10bbc302dae22b869c01ffffe0090218220001081426190a0184001b,0xc059501f20dd32510c4e902df922b9ece01ffffe0021822000108140626150a7e001b,0xa16d108f43bdb0310b5ad02d8a82af5d93da9c8021822000108140626096a001d,0x29058501c10da80a10cbfe02e19c2bb1b43da9c802182200010814061c090a78001d,0x1a6068e01d9108f3810d39702e38e2bc4a00f9f800c140801000b2218020963001e,0x2903b05809927810dfc402e5a02be59c2690d81702140801003b0e260977001a,0x6e09c301cb19880810dcfc02e4f22bde9809b7e01c0614080100113b0857001e,0x80ed201da26b401a210d9a902e4e72bd4b87ffe06140801000b110d08510020,0x434cf0f8f018add0810b3b002d7b22af0985fd222110b000108140608500021,0x103c97109b10110eedd02e6fc2c8cbe208080173c070f00081402260972001b,0x61ced03ef4b8c01960ddbd302a7dd23eff02ef82b010f040b38063b0024,0x1b808f101c8179701da10eaa102e6de2c80e72ef82b08000f040b0707410024,0x5405fb290f9404c610f6a902e8b52ca08c7ffe0614110338070d0754001f,0x1b0399d940cd08ade301980ddbd102a7dd23efe825e0330801000f040b07390026,0x120e9101bf25a3050bf1bd0281861f88a90fa0041b0f00034506330027,0x601f4e22f8e04fd901209fcda01d1f81a8b950bfc080105000f1b1e07310028,0x701b3fd168e03d5ef01c90890c001b6c215a2dc05f01d0f0003050108072d0029,0x530d604ea7f8f0709c4bd01ccd018f8cb05f0420f0003050806280029,0x10780e90196ea12a6fb1309fcd901d1f81a8b9105f01b0f0003050108072e0029,0x204b6190b9e07088c8801b6931597ae01c04f03050108051e002b,0x10fee002ea8e2cb582020001000005016d1f08051c012d]

private def readNat (s : ℕ) : ℕ × ℕ := go 32 s 0 1
where
  go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, s, v, _ => (v,s)
    | n+1, s, v, power =>
      let b := s%256
      let w := v + b%128*power
      if b < 128 then (w,s/256) else go n (s/256) w (128*power)

private def numbers : ℕ → ℕ → List ℕ × ℕ
  | 0, s => ([],s)
  | n+1, s =>
    let (v,s) := readNat s
    let (rest,s) := numbers n s
    (v::rest,s)

private structure Spec where
  root : Node
  prior : ℕ
  before : Position
  after : Position

private def mkPos (bit offset index next : ℕ) : Position :=
  ⟨bit,offset,index,if next=0 then endIndex else index+next-1⟩

private def decode (i : ℕ) : Spec :=
  let s := (encoded[i]?).getD 0
  let (l,j) := readNat s
  let (c,j) := readNat j
  let (e,j) := readNat j
  let (len,j) := readNat j
  let (ids,j) := numbers len j
  let xs := ids.map fun k => (factors[k]?).getD 0
  let (prior,j) := readNat j
  let (b,j) := readNat j
  let (o,j) := readNat j
  let (t,j) := readNat j
  let (nx,j) := readNat j
  let (db,j) := readNat j
  let (doff,j) := readNat j
  let (dt,j) := readNat j
  let (dn,_) := readNat j
  ⟨⟨l,xs.foldl max 0,c,2^e,xs⟩,prior,mkPos b o t nx,mkPos (b+db) (o+doff) (t+dt) dn⟩

private structure Z where
  root : ZeroThree.State
  cuts : List ZeroCut
  prior : ℕ
  before : Position
  after : Position

private structure M where
  root : Node
  zeros : List ZeroCut
  positives : List PositiveCut
  prior : ℕ
  before : Position
  after : Position


private def z (i : ℕ) (zs : List ZeroCut) : Z :=
  let s := decode i
  ⟨(s.root.level,s.root.lower,s.root.scale,s.root.factors),zs,s.prior,s.before,s.after⟩

private def m (i : ℕ) (zs : List ZeroCut) (ps : List PositiveCut) : M :=
  let s := decode i
  ⟨s.root,zs,ps,s.prior,s.before,s.after⟩

private abbrev Z.ok (x : Z) : Prop := (runZero x.root x.cuts packet x.prior x.before).1 = true

private abbrev M.ok (x : M) : Prop :=
  (runMixed x.zeros x.positives packet x.root.level x.root.lower x.root.threes
    x.root.scale x.root.factors x.prior x.before).1 = true

private def Z.cut (x : Z) (h : x.ok) : ZeroCut :=
  ⟨⟨x.root, verifyZeroChunk _ x.cuts packet x.prior x.before h⟩, x.after⟩

private def M.cut (x : M) (h : x.ok) : PositiveCut :=
  ⟨x.root, verifyMixedChunk _ x.zeros x.positives packet x.prior x.before h, x.after⟩

private theorem compute {b : Bool} (h : b = true := by
    set_option maxRecDepth 32768 in
      set_option maxHeartbeats 10000000 in decide +kernel) : b = true := h

private def firstZeroCut : ZeroCut :=
  ⟨⟨(39, 6007, 35184372088832, [6007, 113, 103, 43, 1951]),
    MathFleet.W406.SplitFirstCut.firstCut_valid⟩, ⟨3685, 200, 1383, 1408⟩⟩
private def v1 := z 1 []
private theorem h1 : v1.ok := compute
private def v2 := z 2 []
private theorem h2 : v2.ok := compute
private def v3 := z 3 []
private theorem h3 : v3.ok := compute
private def v4 := z 4 [v2.cut h2,v3.cut h3]
private theorem h4 : v4.ok := compute
private def v5 := z 5 []
private theorem h5 : v5.ok := compute
private def v6 := z 6 []
private theorem h6 : v6.ok := compute
private def v7 := z 7 [v6.cut h6]
private theorem h7 : v7.ok := compute
private def v8 := z 8 []
private theorem h8 : v8.ok := compute
private def v9 := z 9 []
private theorem h9 : v9.ok := compute
private def v10 := z 10 [v9.cut h9]
private theorem h10 : v10.ok := compute
private def v11 := z 11 []
private theorem h11 : v11.ok := compute
private def v12 := z 12 []
private theorem h12 : v12.ok := compute
private def v13 := z 13 [v7.cut h7]
private theorem h13 : v13.ok := compute
private def v14 := z 14 [v11.cut h11,v12.cut h12,v8.cut h8,v10.cut h10]
private theorem h14 : v14.ok := compute
private def v15 := z 15 []
private theorem h15 : v15.ok := compute
private def v16 := z 16 [v15.cut h15,v13.cut h13,v14.cut h14]
private theorem h16 : v16.ok := compute
private def v17 := z 17 []
private theorem h17 : v17.ok := compute
private def v18 := z 18 []
private theorem h18 : v18.ok := compute
private def v19 := m 19 [] []
private theorem h19 : v19.ok := compute
private def v20 := m 20 [] []
private theorem h20 : v20.ok := compute
private def v21 := m 21 [] []
private theorem h21 : v21.ok := compute
private def v22 := z 22 []
private theorem h22 : v22.ok := compute
private def v23 := m 23 [] [v19.cut h19,v20.cut h20]
private theorem h23 : v23.ok := compute
private def v24 := m 24 [] []
private theorem h24 : v24.ok := compute
private def v25 := m 25 [v22.cut h22] [v21.cut h21,v23.cut h23,v24.cut h24]
private theorem h25 : v25.ok := compute
private def v26 := m 26 [] []
private theorem h26 : v26.ok := compute
private def v27 := m 27 [] []
private theorem h27 : v27.ok := compute
private def v28 := m 28 [] [v25.cut h25,v26.cut h26]
private theorem h28 : v28.ok := compute
private def v29 := m 29 [] []
private theorem h29 : v29.ok := compute
private def v30 := z 30 []
private theorem h30 : v30.ok := compute
private def v31 := z 31 [v30.cut h30]
private theorem h31 : v31.ok := compute
private def v32 := z 32 []
private theorem h32 : v32.ok := compute
private def v33 := z 33 [v31.cut h31,v32.cut h32]
private theorem h33 : v33.ok := compute
private def v34 := z 34 []
private theorem h34 : v34.ok := compute
private def v35 := z 35 [v34.cut h34]
private theorem h35 : v35.ok := compute
private def v36 := z 36 [v33.cut h33]
private theorem h36 : v36.ok := compute
private def v37 := z 37 []
private theorem h37 : v37.ok := compute
private def v38 := m 38 [] []
private theorem h38 : v38.ok := compute
private def v39 := z 39 []
private theorem h39 : v39.ok := compute
private def v40 := z 40 []
private theorem h40 : v40.ok := compute
private def v41 := m 41 [] []
private theorem h41 : v41.ok := compute
private def v42 := m 42 [v39.cut h39,v40.cut h40] [v38.cut h38,v41.cut h41]
private theorem h42 : v42.ok := compute
private def v43 := z 43 []
private theorem h43 : v43.ok := compute
private def v44 := m 44 [] []
private theorem h44 : v44.ok := compute
private def v45 := z 45 []
private theorem h45 : v45.ok := compute
private def v46 := z 46 [v43.cut h43]
private theorem h46 : v46.ok := compute
private def v47 := m 47 [] []
private theorem h47 : v47.ok := compute
private def v48 := m 48 [] []
private theorem h48 : v48.ok := compute
private def v49 := m 49 [] [v47.cut h47,v48.cut h48]
private theorem h49 : v49.ok := compute
private def v50 := m 50 [] [v49.cut h49]
private theorem h50 : v50.ok := compute
private def v51 := z 51 []
private theorem h51 : v51.ok := compute
private def v52 := m 52 [] []
private theorem h52 : v52.ok := compute
private def v53 := m 53 [] [v50.cut h50]
private theorem h53 : v53.ok := compute
private def v54 := m 54 [] []
private theorem h54 : v54.ok := compute
private def v55 := m 55 [] []
private theorem h55 : v55.ok := compute
private def v56 := m 56 [] []
private theorem h56 : v56.ok := compute
private def v57 := m 57 [] [v55.cut h55,v56.cut h56]
private theorem h57 : v57.ok := compute
private def v58 := z 58 []
private theorem h58 : v58.ok := compute
private def v59 := m 59 [v51.cut h51] [v54.cut h54,v52.cut h52,v53.cut h53]
private theorem h59 : v59.ok := compute
private def v60 := z 60 []
private theorem h60 : v60.ok := compute
private def v61 := z 61 [v58.cut h58]
private theorem h61 : v61.ok := compute
private def v62 := m 62 [] []
private theorem h62 : v62.ok := compute
private def v63 := z 63 []
private theorem h63 : v63.ok := compute
private def v64 := m 64 [] []
private theorem h64 : v64.ok := compute
private def v65 := m 65 [] []
private theorem h65 : v65.ok := compute
private def v66 := m 66 [] []
private theorem h66 : v66.ok := compute
private def v67 := m 67 [] []
private theorem h67 : v67.ok := compute
private def v68 := z 68 [v63.cut h63]
private theorem h68 : v68.ok := compute
private def v69 := m 69 [] [v64.cut h64,v65.cut h65,v66.cut h66,v67.cut h67]
private theorem h69 : v69.ok := compute
private def v70 := z 70 []
private theorem h70 : v70.ok := compute
private def v71 := z 71 []
private theorem h71 : v71.ok := compute
private def v72 := z 72 [v70.cut h70,v71.cut h71]
private theorem h72 : v72.ok := compute
private def v73 := z 73 []
private theorem h73 : v73.ok := compute
private def v74 := m 74 [] []
private theorem h74 : v74.ok := compute
private def v75 := m 75 [] []
private theorem h75 : v75.ok := compute
private def v76 := m 76 [] [v74.cut h74,v75.cut h75]
private theorem h76 : v76.ok := compute
private def v77 := z 77 [v73.cut h73]
private theorem h77 : v77.ok := compute
private def v78 := z 78 []
private theorem h78 : v78.ok := compute
private def v79 := m 79 [] [v62.cut h62]
private theorem h79 : v79.ok := compute
private def v80 := m 80 [v68.cut h68] [v69.cut h69]
private theorem h80 : v80.ok := compute
private def v81 := m 81 [v77.cut h77,v78.cut h78] [v76.cut h76]
private theorem h81 : v81.ok := compute
private def v82 := z 82 []
private theorem h82 : v82.ok := compute
private def v83 := z 83 []
private theorem h83 : v83.ok := compute
private def v84 := m 84 [v45.cut h45,v46.cut h46] [v44.cut h44,v42.cut h42]
private theorem h84 : v84.ok := compute
private def v85 := m 85 [] []
private theorem h85 : v85.ok := compute
private def v86 := m 86 [v60.cut h60,v61.cut h61] [v59.cut h59,v57.cut h57]
private theorem h86 : v86.ok := compute
private def v87 := m 87 [v72.cut h72,v82.cut h82] [v79.cut h79,v80.cut h80,v81.cut h81]
private theorem h87 : v87.ok := compute
private def v88 := m 88 [] []
private theorem h88 : v88.ok := compute
private def v89 := z 89 []
private theorem h89 : v89.ok := compute
private def v90 := m 90 [] []
private theorem h90 : v90.ok := compute
private def v91 := m 91 [] [v28.cut h28,v29.cut h29,v27.cut h27]
private theorem h91 : v91.ok := compute
private def v92 := z 92 [v36.cut h36,v37.cut h37,v35.cut h35]
private theorem h92 : v92.ok := compute
private def v93 := z 93 []
private theorem h93 : v93.ok := compute
private def v94 := z 94 []
private theorem h94 : v94.ok := compute
private def v95 := z 95 [v94.cut h94]
private theorem h95 : v95.ok := compute
private def v96 := m 96 [] []
private theorem h96 : v96.ok := compute
private def v97 := m 97 [] []
private theorem h97 : v97.ok := compute
private def v98 := m 98 [] [v96.cut h96]
private theorem h98 : v98.ok := compute
private def v99 := z 99 []
private theorem h99 : v99.ok := compute
private def v100 := m 100 [] [v97.cut h97]
private theorem h100 : v100.ok := compute
private def v101 := m 101 [v99.cut h99] [v98.cut h98,v100.cut h100]
private theorem h101 : v101.ok := compute
private def v102 := m 102 [] [v101.cut h101]
private theorem h102 : v102.ok := compute
private def v103 := m 103 [] [v102.cut h102]
private theorem h103 : v103.ok := compute
private def v104 := z 104 []
private theorem h104 : v104.ok := compute
private def v105 := m 105 [v104.cut h104] [v103.cut h103]
private theorem h105 : v105.ok := compute
private def v106 := z 106 []
private theorem h106 : v106.ok := compute
private def v107 := z 107 []
private theorem h107 : v107.ok := compute
private def v108 := z 108 [v106.cut h106]
private theorem h108 : v108.ok := compute
private def v109 := z 109 []
private theorem h109 : v109.ok := compute
private def v110 := z 110 []
private theorem h110 : v110.ok := compute
private def v111 := z 111 [v110.cut h110]
private theorem h111 : v111.ok := compute
private def v112 := z 112 []
private theorem h112 : v112.ok := compute
private def v113 := z 113 []
private theorem h113 : v113.ok := compute
private def v114 := z 114 []
private theorem h114 : v114.ok := compute
private def v115 := z 115 []
private theorem h115 : v115.ok := compute
private def v116 := z 116 [v114.cut h114]
private theorem h116 : v116.ok := compute
private def v117 := z 117 []
private theorem h117 : v117.ok := compute
private def v118 := z 118 []
private theorem h118 : v118.ok := compute
private def v119 := z 119 []
private theorem h119 : v119.ok := compute
private def v120 := z 120 [v115.cut h115,v116.cut h116]
private theorem h120 : v120.ok := compute
private def v121 := z 121 [v118.cut h118,v119.cut h119]
private theorem h121 : v121.ok := compute
private def v122 := z 122 []
private theorem h122 : v122.ok := compute
private def v123 := z 123 []
private theorem h123 : v123.ok := compute
private def v124 := z 124 []
private theorem h124 : v124.ok := compute
private def v125 := z 125 [v120.cut h120,v117.cut h117,v121.cut h121,v122.cut h122]
private theorem h125 : v125.ok := compute
private def v126 := z 126 [v124.cut h124,v123.cut h123]
private theorem h126 : v126.ok := compute
private def v127 := z 127 []
private theorem h127 : v127.ok := compute
private def v128 := z 128 [v111.cut h111,v112.cut h112]
private theorem h128 : v128.ok := compute
private def v129 := z 129 [v113.cut h113,v125.cut h125,v126.cut h126]
private theorem h129 : v129.ok := compute
private def v130 := z 130 []
private theorem h130 : v130.ok := compute
private def v131 := z 131 []
private theorem h131 : v131.ok := compute
private def v132 := z 132 [v109.cut h109,v127.cut h127,v128.cut h128,v129.cut h129,v130.cut h130]
private theorem h132 : v132.ok := compute
private def v133 := z 133 [v131.cut h131]
private theorem h133 : v133.ok := compute
private def v134 := z 134 []
private theorem h134 : v134.ok := compute
private def v135 := z 135 []
private theorem h135 : v135.ok := compute
private def v136 := z 136 []
private theorem h136 : v136.ok := compute
private def v137 := z 137 [v135.cut h135,v136.cut h136]
private theorem h137 : v137.ok := compute
private def v138 := z 138 [v107.cut h107,v108.cut h108]
private theorem h138 : v138.ok := compute
private def v139 := z 139 [v132.cut h132,v133.cut h133,v134.cut h134]
private theorem h139 : v139.ok := compute
private def v140 := z 140 []
private theorem h140 : v140.ok := compute
private def v141 := z 141 []
private theorem h141 : v141.ok := compute
private def v142 := m 142 [] [v105.cut h105]
private theorem h142 : v142.ok := compute
private def v143 := z 143 [v138.cut h138,v139.cut h139,v140.cut h140,v137.cut h137]
private theorem h143 : v143.ok := compute
private def v144 := z 144 []
private theorem h144 : v144.ok := compute
private def v145 := m 145 [] []
private theorem h145 : v145.ok := compute
private def v146 := z 146 []
private theorem h146 : v146.ok := compute
private def v147 := z 147 []
private theorem h147 : v147.ok := compute
private def v148 := z 148 []
private theorem h148 : v148.ok := compute
private def v149 := z 149 []
private theorem h149 : v149.ok := compute
private def v150 := m 150 [v144.cut h144] [v145.cut h145]
private theorem h150 : v150.ok := compute
private def v151 := m 151 [v146.cut h146,v147.cut h147,v148.cut h148] []
private theorem h151 : v151.ok := compute
private def v152 := m 152 [v149.cut h149] []
private theorem h152 : v152.ok := compute
private def v153 := m 153 [] []
private theorem h153 : v153.ok := compute
private def v154 := m 154 [] [v150.cut h150,v151.cut h151,v152.cut h152,v153.cut h153]
private theorem h154 : v154.ok := compute
private def v155 := z 155 []
private theorem h155 : v155.ok := compute
private def v156 := m 156 [] [v154.cut h154]
private theorem h156 : v156.ok := compute
private def v157 := z 157 []
private theorem h157 : v157.ok := compute
private def v158 := m 158 [v89.cut h89,v92.cut h92,v83.cut h83,v93.cut h93] [v90.cut h90,v91.cut h91,v84.cut h84,v85.cut h85,v86.cut h86,v87.cut h87,v88.cut h88]
private theorem h158 : v158.ok := compute
private def v159 := z 159 [v95.cut h95]
private theorem h159 : v159.ok := compute
private def v160 := m 160 [v141.cut h141,v143.cut h143] [v142.cut h142]
private theorem h160 : v160.ok := compute
private def v161 := z 161 []
private theorem h161 : v161.ok := compute
private def v162 := z 162 [v157.cut h157]
private theorem h162 : v162.ok := compute
private def v163 := z 163 []
private theorem h163 : v163.ok := compute
private def v164 := z 164 []
private theorem h164 : v164.ok := compute
private def v165 := z 165 []
private theorem h165 : v165.ok := compute
private def v166 := z 166 [v165.cut h165]
private theorem h166 : v166.ok := compute
private def v167 := z 167 []
private theorem h167 : v167.ok := compute
private def v168 := z 168 [v166.cut h166,v167.cut h167]
private theorem h168 : v168.ok := compute
private def v169 := z 169 []
private theorem h169 : v169.ok := compute
private def v170 := z 170 [v169.cut h169,v168.cut h168]
private theorem h170 : v170.ok := compute
private def v171 := z 171 []
private theorem h171 : v171.ok := compute
private def v172 := z 172 []
private theorem h172 : v172.ok := compute
private def v173 := z 173 [v164.cut h164]
private theorem h173 : v173.ok := compute
private def v174 := z 174 [v171.cut h171]
private theorem h174 : v174.ok := compute
private def v175 := z 175 [v172.cut h172]
private theorem h175 : v175.ok := compute
private def v176 := m 176 [] []
private theorem h176 : v176.ok := compute
private def v177 := m 177 [v173.cut h173,v170.cut h170,v174.cut h174,v175.cut h175] [v176.cut h176]
private theorem h177 : v177.ok := compute
private def v178 := z 178 []
private theorem h178 : v178.ok := compute
private def v179 := z 179 []
private theorem h179 : v179.ok := compute
private def v180 := z 180 []
private theorem h180 : v180.ok := compute
private def v181 := z 181 []
private theorem h181 : v181.ok := compute
private def v182 := z 182 [v181.cut h181,v180.cut h180]
private theorem h182 : v182.ok := compute
private def v183 := z 183 []
private theorem h183 : v183.ok := compute
private def v184 := z 184 []
private theorem h184 : v184.ok := compute
private def v185 := z 185 []
private theorem h185 : v185.ok := compute
private def v186 := m 186 [v178.cut h178,v179.cut h179] [v177.cut h177]
private theorem h186 : v186.ok := compute
private def v187 := z 187 [v184.cut h184]
private theorem h187 : v187.ok := compute
private def v188 := z 188 []
private theorem h188 : v188.ok := compute
private def v189 := m 189 [v17.cut h17] []
private theorem h189 : v189.ok := compute
private def v190 := z 190 [v18.cut h18]
private theorem h190 : v190.ok := compute
private def v191 := m 191 [v159.cut h159,v161.cut h161,v155.cut h155,v162.cut h162] [v158.cut h158,v160.cut h160,v156.cut h156]
private theorem h191 : v191.ok := compute
private def v192 := z 192 [v163.cut h163]
private theorem h192 : v192.ok := compute
private def v193 := m 193 [v185.cut h185,v182.cut h182,v183.cut h183,v187.cut h187] [v186.cut h186]
private theorem h193 : v193.ok := compute
private def v194 := z 194 []
private theorem h194 : v194.ok := compute
private def v195 := z 195 [v194.cut h194]
private theorem h195 : v195.ok := compute
private def v196 := z 196 []
private theorem h196 : v196.ok := compute
private def v197 := z 197 []
private theorem h197 : v197.ok := compute
private def v198 := z 198 []
private theorem h198 : v198.ok := compute
private def v199 := z 199 [v196.cut h196,v197.cut h197,v198.cut h198]
private theorem h199 : v199.ok := compute
private def v200 := z 200 []
private theorem h200 : v200.ok := compute
private def v201 := z 201 []
private theorem h201 : v201.ok := compute
private def v202 := z 202 []
private theorem h202 : v202.ok := compute
private def v203 := z 203 []
private theorem h203 : v203.ok := compute
private def v204 := z 204 [v199.cut h199,v200.cut h200,v201.cut h201,v202.cut h202]
private theorem h204 : v204.ok := compute
private def v205 := z 205 []
private theorem h205 : v205.ok := compute
private def v206 := z 206 []
private theorem h206 : v206.ok := compute
private def v207 := z 207 [v204.cut h204,v203.cut h203]
private theorem h207 : v207.ok := compute
private def v208 := z 208 []
private theorem h208 : v208.ok := compute
private def v209 := z 209 []
private theorem h209 : v209.ok := compute
private def v210 := z 210 []
private theorem h210 : v210.ok := compute
private def v211 := z 211 [v210.cut h210]
private theorem h211 : v211.ok := compute
private def v212 := z 212 []
private theorem h212 : v212.ok := compute
private def v213 := z 213 [v211.cut h211,v212.cut h212]
private theorem h213 : v213.ok := compute
private def v214 := z 214 []
private theorem h214 : v214.ok := compute
private def v215 := z 215 []
private theorem h215 : v215.ok := compute
private def v216 := z 216 []
private theorem h216 : v216.ok := compute
private def v217 := z 217 []
private theorem h217 : v217.ok := compute
private def v218 := z 218 [v217.cut h217,v216.cut h216]
private theorem h218 : v218.ok := compute
private def v219 := z 219 [v206.cut h206,v207.cut h207,v205.cut h205,v208.cut h208]
private theorem h219 : v219.ok := compute
private def v220 := z 220 [v213.cut h213,v214.cut h214,v215.cut h215,v218.cut h218]
private theorem h220 : v220.ok := compute
private def v221 := z 221 []
private theorem h221 : v221.ok := compute
private def v222 := z 222 []
private theorem h222 : v222.ok := compute
private def v223 := m 223 [v221.cut h221] []
private theorem h223 : v223.ok := compute
private def v224 := z 224 [v195.cut h195]
private theorem h224 : v224.ok := compute
private def v225 := z 225 [v219.cut h219,v209.cut h209,v220.cut h220]
private theorem h225 : v225.ok := compute
private def v226 := m 226 [v222.cut h222] [v223.cut h223]
private theorem h226 : v226.ok := compute
private def v227 := z 227 []
private theorem h227 : v227.ok := compute
private def v228 := m 228 [] []
private theorem h228 : v228.ok := compute
private def v229 := m 229 [v4.cut h4,v5.cut h5,v16.cut h16,v190.cut h190,v192.cut h192,v188.cut h188] [v189.cut h189,v191.cut h191,v193.cut h193]
private theorem h229 : v229.ok := compute
private def v230 := m 230 [v224.cut h224,v225.cut h225,v227.cut h227] [v226.cut h226,v228.cut h228]
private theorem h230 : v230.ok := compute
private def v231 := z 231 []
private theorem h231 : v231.ok := compute
private def v232 := z 232 []
private theorem h232 : v232.ok := compute
private def v233 := z 233 []
private theorem h233 : v233.ok := compute
private def v234 := z 234 []
private theorem h234 : v234.ok := compute
private def v235 := z 235 []
private theorem h235 : v235.ok := compute
private def v236 := z 236 [v234.cut h234,v235.cut h235]
private theorem h236 : v236.ok := compute
private def v237 := z 237 []
private theorem h237 : v237.ok := compute
private def v238 := z 238 []
private theorem h238 : v238.ok := compute
private def v239 := z 239 []
private theorem h239 : v239.ok := compute
private def v240 := z 240 [v232.cut h232,v233.cut h233]
private theorem h240 : v240.ok := compute
private def v241 := z 241 [v236.cut h236]
private theorem h241 : v241.ok := compute
private def v242 := z 242 [v237.cut h237]
private theorem h242 : v242.ok := compute
private def v243 := z 243 [v239.cut h239,v238.cut h238]
private theorem h243 : v243.ok := compute
private def v244 := z 244 [v240.cut h240,v241.cut h241,v242.cut h242,v243.cut h243]
private theorem h244 : v244.ok := compute
private def v245 := z 245 [v244.cut h244]
private theorem h245 : v245.ok := compute
private def v246 := z 246 []
private theorem h246 : v246.ok := compute
private def v247 := z 247 [v246.cut h246]
private theorem h247 : v247.ok := compute
private def v248 := z 248 []
private theorem h248 : v248.ok := compute
private def v249 := z 249 []
private theorem h249 : v249.ok := compute
private def v250 := z 250 []
private theorem h250 : v250.ok := compute
private def v251 := z 251 [v249.cut h249,v250.cut h250]
private theorem h251 : v251.ok := compute
private def v252 := z 252 [v251.cut h251]
private theorem h252 : v252.ok := compute
private def v253 := z 253 []
private theorem h253 : v253.ok := compute
private def v254 := z 254 []
private theorem h254 : v254.ok := compute
private def v255 := z 255 [v252.cut h252,v253.cut h253]
private theorem h255 : v255.ok := compute
private def v256 := z 256 []
private theorem h256 : v256.ok := compute
private def v257 := z 257 []
private theorem h257 : v257.ok := compute
private def v258 := z 258 []
private theorem h258 : v258.ok := compute
private def v259 := z 259 [v256.cut h256]
private theorem h259 : v259.ok := compute
private def v260 := z 260 [v257.cut h257,v258.cut h258]
private theorem h260 : v260.ok := compute
private def v261 := z 261 []
private theorem h261 : v261.ok := compute
private def v262 := z 262 [v259.cut h259,v260.cut h260]
private theorem h262 : v262.ok := compute
private def v263 := z 263 []
private theorem h263 : v263.ok := compute
private def v264 := z 264 [v261.cut h261]
private theorem h264 : v264.ok := compute
private def v265 := z 265 [v254.cut h254,v248.cut h248,v255.cut h255,v262.cut h262,v263.cut h263,v264.cut h264]
private theorem h265 : v265.ok := compute
private def v266 := z 266 [v265.cut h265]
private theorem h266 : v266.ok := compute
private def v267 := z 267 []
private theorem h267 : v267.ok := compute
private def v268 := z 268 [v266.cut h266]
private theorem h268 : v268.ok := compute
private def v269 := z 269 [v267.cut h267]
private theorem h269 : v269.ok := compute
private def v270 := z 270 [v245.cut h245]
private theorem h270 : v270.ok := compute
private def v271 := z 271 []
private theorem h271 : v271.ok := compute
private def v272 := z 272 []
private theorem h272 : v272.ok := compute
private def v273 := z 273 []
private theorem h273 : v273.ok := compute
private def v274 := z 274 []
private theorem h274 : v274.ok := compute
private def v275 := z 275 [v273.cut h273]
private theorem h275 : v275.ok := compute
private def v276 := z 276 [v275.cut h275,v274.cut h274]
private theorem h276 : v276.ok := compute
private def v277 := z 277 [v276.cut h276]
private theorem h277 : v277.ok := compute
private def v278 := z 278 [v277.cut h277]
private theorem h278 : v278.ok := compute
private def v279 := z 279 [v272.cut h272]
private theorem h279 : v279.ok := compute
private def v280 := z 280 []
private theorem h280 : v280.ok := compute
private def v281 := z 281 []
private theorem h281 : v281.ok := compute
private def v282 := z 282 []
private theorem h282 : v282.ok := compute
private def v283 := z 283 []
private theorem h283 : v283.ok := compute
private def v284 := z 284 []
private theorem h284 : v284.ok := compute
private def v285 := z 285 []
private theorem h285 : v285.ok := compute
private def v286 := z 286 []
private theorem h286 : v286.ok := compute
private def v287 := z 287 [v286.cut h286]
private theorem h287 : v287.ok := compute
private def v288 := z 288 [v285.cut h285]
private theorem h288 : v288.ok := compute
private def v289 := z 289 []
private theorem h289 : v289.ok := compute
private def v290 := z 290 []
private theorem h290 : v290.ok := compute
private def v291 := z 291 [v290.cut h290]
private theorem h291 : v291.ok := compute
private def v292 := z 292 []
private theorem h292 : v292.ok := compute
private def v293 := z 293 [v288.cut h288,v287.cut h287,v289.cut h289,v291.cut h291]
private theorem h293 : v293.ok := compute
private def v294 := z 294 [v292.cut h292]
private theorem h294 : v294.ok := compute
private def v295 := z 295 []
private theorem h295 : v295.ok := compute
private def v296 := z 296 [v293.cut h293,v294.cut h294]
private theorem h296 : v296.ok := compute
private def v297 := z 297 []
private theorem h297 : v297.ok := compute
private def v298 := z 298 []
private theorem h298 : v298.ok := compute
private def v299 := z 299 []
private theorem h299 : v299.ok := compute
private def v300 := z 300 []
private theorem h300 : v300.ok := compute
private def v301 := z 301 []
private theorem h301 : v301.ok := compute
private def v302 := z 302 []
private theorem h302 : v302.ok := compute
private def v303 := z 303 [v301.cut h301,v302.cut h302]
private theorem h303 : v303.ok := compute
private def v304 := z 304 [v300.cut h300]
private theorem h304 : v304.ok := compute
private def v305 := z 305 [v303.cut h303]
private theorem h305 : v305.ok := compute
private def v306 := z 306 []
private theorem h306 : v306.ok := compute
private def v307 := z 307 []
private theorem h307 : v307.ok := compute
private def v308 := z 308 [v304.cut h304,v305.cut h305]
private theorem h308 : v308.ok := compute
private def v309 := z 309 [v306.cut h306,v307.cut h307]
private theorem h309 : v309.ok := compute
private def v310 := z 310 []
private theorem h310 : v310.ok := compute
private def v311 := z 311 []
private theorem h311 : v311.ok := compute
private def v312 := z 312 [v310.cut h310]
private theorem h312 : v312.ok := compute
private def v313 := z 313 []
private theorem h313 : v313.ok := compute
private def v314 := z 314 [v312.cut h312,v311.cut h311,v313.cut h313]
private theorem h314 : v314.ok := compute
private def v315 := z 315 [v298.cut h298,v299.cut h299]
private theorem h315 : v315.ok := compute
private def v316 := z 316 [v308.cut h308,v309.cut h309]
private theorem h316 : v316.ok := compute
private def v317 := z 317 [v315.cut h315,v316.cut h316,v314.cut h314]
private theorem h317 : v317.ok := compute
private def v318 := z 318 []
private theorem h318 : v318.ok := compute
private def v319 := z 319 [v318.cut h318]
private theorem h319 : v319.ok := compute
private def v320 := z 320 []
private theorem h320 : v320.ok := compute
private def v321 := z 321 [v320.cut h320]
private theorem h321 : v321.ok := compute
private def v322 := z 322 [v321.cut h321]
private theorem h322 : v322.ok := compute
private def v323 := z 323 []
private theorem h323 : v323.ok := compute
private def v324 := z 324 [v297.cut h297,v317.cut h317]
private theorem h324 : v324.ok := compute
private def v325 := z 325 [v319.cut h319,v322.cut h322]
private theorem h325 : v325.ok := compute
private def v326 := z 326 []
private theorem h326 : v326.ok := compute
private def v327 := z 327 [v284.cut h284,v283.cut h283,v296.cut h296,v295.cut h295]
private theorem h327 : v327.ok := compute
private def v328 := z 328 [v324.cut h324,v325.cut h325,v323.cut h323,v326.cut h326]
private theorem h328 : v328.ok := compute
private def v329 := z 329 []
private theorem h329 : v329.ok := compute
private def v330 := z 330 [v282.cut h282]
private theorem h330 : v330.ok := compute
private def v331 := z 331 [v329.cut h329]
private theorem h331 : v331.ok := compute
private def v332 := z 332 [v281.cut h281]
private theorem h332 : v332.ok := compute
private def v333 := z 333 []
private theorem h333 : v333.ok := compute
private def v334 := z 334 []
private theorem h334 : v334.ok := compute
private def v335 := z 335 []
private theorem h335 : v335.ok := compute
private def v336 := z 336 []
private theorem h336 : v336.ok := compute
private def v337 := z 337 []
private theorem h337 : v337.ok := compute
private def v338 := z 338 [v337.cut h337]
private theorem h338 : v338.ok := compute
private def v339 := z 339 [v338.cut h338]
private theorem h339 : v339.ok := compute
private def v340 := z 340 []
private theorem h340 : v340.ok := compute
private def v341 := z 341 [v340.cut h340,v339.cut h339]
private theorem h341 : v341.ok := compute
private def v342 := z 342 [v335.cut h335]
private theorem h342 : v342.ok := compute
private def v343 := z 343 []
private theorem h343 : v343.ok := compute
private def v344 := z 344 []
private theorem h344 : v344.ok := compute
private def v345 := z 345 []
private theorem h345 : v345.ok := compute
private def v346 := z 346 []
private theorem h346 : v346.ok := compute
private def v347 := z 347 [v345.cut h345]
private theorem h347 : v347.ok := compute
private def v348 := z 348 []
private theorem h348 : v348.ok := compute
private def v349 := z 349 [v346.cut h346,v347.cut h347]
private theorem h349 : v349.ok := compute
private def v350 := z 350 [v349.cut h349,v348.cut h348]
private theorem h350 : v350.ok := compute
private def v351 := z 351 []
private theorem h351 : v351.ok := compute
private def v352 := z 352 [v351.cut h351]
private theorem h352 : v352.ok := compute
private def v353 := z 353 [v352.cut h352]
private theorem h353 : v353.ok := compute
private def v354 := z 354 [v353.cut h353]
private theorem h354 : v354.ok := compute
private def v355 := z 355 [v344.cut h344,v350.cut h350]
private theorem h355 : v355.ok := compute
private def v356 := z 356 []
private theorem h356 : v356.ok := compute
private def v357 := z 357 []
private theorem h357 : v357.ok := compute
private def v358 := z 358 []
private theorem h358 : v358.ok := compute
private def v359 := z 359 [v357.cut h357]
private theorem h359 : v359.ok := compute
private def v360 := z 360 [v358.cut h358,v359.cut h359]
private theorem h360 : v360.ok := compute
private def v361 := z 361 []
private theorem h361 : v361.ok := compute
private def v362 := z 362 []
private theorem h362 : v362.ok := compute
private def v363 := z 363 [v362.cut h362]
private theorem h363 : v363.ok := compute
private def v364 := z 364 []
private theorem h364 : v364.ok := compute
private def v365 := z 365 [v360.cut h360,v361.cut h361]
private theorem h365 : v365.ok := compute
private def v366 := z 366 [v363.cut h363]
private theorem h366 : v366.ok := compute
private def v367 := z 367 []
private theorem h367 : v367.ok := compute
private def v368 := z 368 []
private theorem h368 : v368.ok := compute
private def v369 := z 369 [v367.cut h367]
private theorem h369 : v369.ok := compute
private def v370 := z 370 [v368.cut h368,v369.cut h369]
private theorem h370 : v370.ok := compute
private def v371 := z 371 []
private theorem h371 : v371.ok := compute
private def v372 := z 372 []
private theorem h372 : v372.ok := compute
private def v373 := z 373 []
private theorem h373 : v373.ok := compute
private def v374 := z 374 [v373.cut h373]
private theorem h374 : v374.ok := compute
private def v375 := z 375 [v371.cut h371]
private theorem h375 : v375.ok := compute
private def v376 := z 376 [v372.cut h372,v374.cut h374]
private theorem h376 : v376.ok := compute
private def v377 := z 377 [v370.cut h370,v375.cut h375,v376.cut h376]
private theorem h377 : v377.ok := compute
private def v378 := z 378 []
private theorem h378 : v378.ok := compute
private def v379 := z 379 []
private theorem h379 : v379.ok := compute
private def v380 := z 380 [v356.cut h356,v355.cut h355,v354.cut h354]
private theorem h380 : v380.ok := compute
private def v381 := z 381 [v365.cut h365,v366.cut h366,v364.cut h364]
private theorem h381 : v381.ok := compute
private def v382 := z 382 [v380.cut h380,v381.cut h381,v377.cut h377,v378.cut h378,v379.cut h379]
private theorem h382 : v382.ok := compute
private def v383 := z 383 []
private theorem h383 : v383.ok := compute
private def v384 := z 384 [v383.cut h383]
private theorem h384 : v384.ok := compute
private def v385 := z 385 []
private theorem h385 : v385.ok := compute
private def v386 := z 386 []
private theorem h386 : v386.ok := compute
private def v387 := z 387 [v385.cut h385]
private theorem h387 : v387.ok := compute
private def v388 := z 388 []
private theorem h388 : v388.ok := compute
private def v389 := z 389 []
private theorem h389 : v389.ok := compute
private def v390 := z 390 []
private theorem h390 : v390.ok := compute
private def v391 := z 391 []
private theorem h391 : v391.ok := compute
private def v392 := z 392 []
private theorem h392 : v392.ok := compute
private def v393 := z 393 [v392.cut h392]
private theorem h393 : v393.ok := compute
private def v394 := z 394 []
private theorem h394 : v394.ok := compute
private def v395 := z 395 []
private theorem h395 : v395.ok := compute
private def v396 := z 396 []
private theorem h396 : v396.ok := compute
private def v397 := z 397 [v393.cut h393,v394.cut h394,v395.cut h395]
private theorem h397 : v397.ok := compute
private def v398 := z 398 [v396.cut h396]
private theorem h398 : v398.ok := compute
private def v399 := z 399 []
private theorem h399 : v399.ok := compute
private def v400 := z 400 [v399.cut h399]
private theorem h400 : v400.ok := compute
private def v401 := z 401 []
private theorem h401 : v401.ok := compute
private def v402 := z 402 [v401.cut h401]
private theorem h402 : v402.ok := compute
private def v403 := z 403 [v400.cut h400]
private theorem h403 : v403.ok := compute
private def v404 := z 404 []
private theorem h404 : v404.ok := compute
private def v405 := z 405 [v403.cut h403,v402.cut h402]
private theorem h405 : v405.ok := compute
private def v406 := z 406 [v404.cut h404]
private theorem h406 : v406.ok := compute
private def v407 := z 407 []
private theorem h407 : v407.ok := compute
private def v408 := z 408 [v389.cut h389,v390.cut h390]
private theorem h408 : v408.ok := compute
private def v409 := z 409 [v397.cut h397,v398.cut h398]
private theorem h409 : v409.ok := compute
private def v410 := z 410 [v405.cut h405,v406.cut h406]
private theorem h410 : v410.ok := compute
private def v411 := z 411 []
private theorem h411 : v411.ok := compute
private def v412 := z 412 []
private theorem h412 : v412.ok := compute
private def v413 := z 413 []
private theorem h413 : v413.ok := compute
private def v414 := z 414 []
private theorem h414 : v414.ok := compute
private def v415 := z 415 []
private theorem h415 : v415.ok := compute
private def v416 := z 416 []
private theorem h416 : v416.ok := compute
private def v417 := z 417 [v407.cut h407,v408.cut h408,v391.cut h391,v409.cut h409,v410.cut h410]
private theorem h417 : v417.ok := compute
private def v418 := z 418 [v411.cut h411,v412.cut h412,v413.cut h413,v414.cut h414]
private theorem h418 : v418.ok := compute
private def v419 := z 419 []
private theorem h419 : v419.ok := compute
private def v420 := z 420 [v419.cut h419]
private theorem h420 : v420.ok := compute
private def v421 := z 421 []
private theorem h421 : v421.ok := compute
private def v422 := z 422 [v417.cut h417,v418.cut h418,v416.cut h416,v415.cut h415]
private theorem h422 : v422.ok := compute
private def v423 := z 423 [v421.cut h421,v420.cut h420]
private theorem h423 : v423.ok := compute
private def v424 := z 424 []
private theorem h424 : v424.ok := compute
private def v425 := z 425 []
private theorem h425 : v425.ok := compute
private def v426 := z 426 []
private theorem h426 : v426.ok := compute
private def v427 := z 427 [v426.cut h426]
private theorem h427 : v427.ok := compute
private def v428 := z 428 []
private theorem h428 : v428.ok := compute
private def v429 := z 429 []
private theorem h429 : v429.ok := compute
private def v430 := z 430 [v429.cut h429]
private theorem h430 : v430.ok := compute
private def v431 := z 431 [v430.cut h430]
private theorem h431 : v431.ok := compute
private def v432 := z 432 [v427.cut h427,v428.cut h428,v431.cut h431]
private theorem h432 : v432.ok := compute
private def v433 := z 433 []
private theorem h433 : v433.ok := compute
private def v434 := z 434 []
private theorem h434 : v434.ok := compute
private def v435 := z 435 []
private theorem h435 : v435.ok := compute
private def v436 := z 436 [v434.cut h434]
private theorem h436 : v436.ok := compute
private def v437 := z 437 []
private theorem h437 : v437.ok := compute
private def v438 := z 438 []
private theorem h438 : v438.ok := compute
private def v439 := z 439 [v436.cut h436,v435.cut h435]
private theorem h439 : v439.ok := compute
private def v440 := z 440 []
private theorem h440 : v440.ok := compute
private def v441 := z 441 [v440.cut h440]
private theorem h441 : v441.ok := compute
private def v442 := z 442 [v441.cut h441]
private theorem h442 : v442.ok := compute
private def v443 := z 443 []
private theorem h443 : v443.ok := compute
private def v444 := z 444 [v443.cut h443]
private theorem h444 : v444.ok := compute
private def v445 := z 445 [v444.cut h444]
private theorem h445 : v445.ok := compute
private def v446 := z 446 []
private theorem h446 : v446.ok := compute
private def v447 := z 447 []
private theorem h447 : v447.ok := compute
private def v448 := z 448 [v445.cut h445,v446.cut h446,v447.cut h447]
private theorem h448 : v448.ok := compute
private def v449 := z 449 [v433.cut h433]
private theorem h449 : v449.ok := compute
private def v450 := z 450 [v438.cut h438,v439.cut h439,v437.cut h437,v442.cut h442,v448.cut h448]
private theorem h450 : v450.ok := compute
private def v451 := z 451 [v425.cut h425]
private theorem h451 : v451.ok := compute
private def v452 := z 452 [v449.cut h449,v450.cut h450]
private theorem h452 : v452.ok := compute
private def v453 := z 453 [v424.cut h424]
private theorem h453 : v453.ok := compute
private def v454 := z 454 [v388.cut h388,v422.cut h422,v423.cut h423]
private theorem h454 : v454.ok := compute
private def v455 := z 455 [v454.cut h454,v453.cut h453,v451.cut h451,v432.cut h432,v452.cut h452]
private theorem h455 : v455.ok := compute
private def v456 := z 456 []
private theorem h456 : v456.ok := compute
private def v457 := z 457 []
private theorem h457 : v457.ok := compute
private def v458 := z 458 [v456.cut h456]
private theorem h458 : v458.ok := compute
private def v459 := z 459 []
private theorem h459 : v459.ok := compute
private def v460 := z 460 [v457.cut h457,v458.cut h458,v459.cut h459]
private theorem h460 : v460.ok := compute
private def v461 := z 461 []
private theorem h461 : v461.ok := compute
private def v462 := z 462 []
private theorem h462 : v462.ok := compute
private def v463 := z 463 []
private theorem h463 : v463.ok := compute
private def v464 := z 464 [v463.cut h463]
private theorem h464 : v464.ok := compute
private def v465 := z 465 [v464.cut h464]
private theorem h465 : v465.ok := compute
private def v466 := z 466 [v460.cut h460,v461.cut h461,v462.cut h462,v465.cut h465]
private theorem h466 : v466.ok := compute
private def v467 := z 467 []
private theorem h467 : v467.ok := compute
private def v468 := z 468 [v384.cut h384,v387.cut h387,v386.cut h386]
private theorem h468 : v468.ok := compute
private def v469 := z 469 [v467.cut h467]
private theorem h469 : v469.ok := compute
private def v470 := z 470 []
private theorem h470 : v470.ok := compute
private def v471 := z 471 [v468.cut h468,v455.cut h455,v466.cut h466,v469.cut h469]
private theorem h471 : v471.ok := compute
private def v472 := z 472 [v334.cut h334,v333.cut h333]
private theorem h472 : v472.ok := compute
private def v473 := z 473 [v332.cut h332,v330.cut h330,v327.cut h327,v328.cut h328,v331.cut h331]
private theorem h473 : v473.ok := compute
private def v474 := z 474 [v270.cut h270,v247.cut h247,v268.cut h268,v269.cut h269]
private theorem h474 : v474.ok := compute
private def v475 := z 475 [v271.cut h271,v279.cut h279,v278.cut h278]
private theorem h475 : v475.ok := compute
private def v476 := z 476 [v473.cut h473,v472.cut h472,v342.cut h342,v336.cut h336,v341.cut h341,v343.cut h343,v382.cut h382,v471.cut h471,v470.cut h470]
private theorem h476 : v476.ok := compute
private def v477 := z 477 []
private theorem h477 : v477.ok := compute
private def v478 := m 478 [v1.cut h1,firstZeroCut,v231.cut h231,v477.cut h477,v474.cut h474,v475.cut h475,v280.cut h280,v476.cut h476] [v229.cut h229,v230.cut h230]
private theorem h478 : v478.ok := compute

theorem closed_45_47_1_268435456_13_19_31_43_47 :
    MathFleet.W114.Derives 45 47 1 268435456 {13,19,31,43,47} := by
  have h := (v478.cut h478).proof
  change MathFleet.W114.Derives 45 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset at h
  have e : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide
  exact e ▸ h

end MathFleet.W114.Branch47Upper

/- The finite witness for the 19 to 31 to 43 branch in TheBarLab's reduction #94062. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply MathFleet.W114.target_iff_hasWitness.mpr
  apply MathFleet.W114.derives_hasWitness
  exact MathFleet.W114.SmallForest.finish43
    MathFleet.W114.Branch47Upper.closed_45_47_1_268435456_13_19_31_43_47
