import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  decide (xs.Nodup ∧ xs.length=p.numerators.length ∧ 0 < m ∧ 2≤p.exponent ∧ 2≤H ∧ D≤2*K ∧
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
    0xb6285b9ba3d6b948f9f35f9008cb196,0xe29d503adf1ee8243a85db6cef489df7,0x71cd3ae0429c50806b4fa51d3c08a050,0x3505f4b49cc800bc30d939f5ba0038ba,0x3f140c012e834ca50693de2d16e3c010,0xa88b521caa04ac1c9f8d85989d646289,0x876aa98616810deac8e4d6292b80de4a,0x1424008e6c153f148edafd030a80f5a7,
    0x8b3be996b88f551c9370cc3252fe2cd1,0x8295744c792adaf47b6c167fc09927af,0x22893bbd72448c63c60f6b3ee2a6721e,0xde63d0418c1a9414c44235f00d61c3b,0x1fd7aba5b02713975416fa0fe0b84582,0x477d001a1cd6f713b5f77996143a3bf,0xdd89b7898c03a44ea65ac049b311541e,0xa5092b5c91a26adaad57642401107103,
    0xb080711848d65e23882761456f0cd8d7,0x807e1995195255c804811680c3af2b28,0x50ad193400e6e869336b5547c0181fc5,0x917e154de282375610cab0888f022684,0x548aac145a210cba63ec80e5399830bf,0x84d51c18ff1b024497dc61098396823,0x28827fed96eddeb4ccf6cf06b490a887,0xe804f07a6c01c1888454e122a391a66,
    0x8631aa905070d241b97dabf024956b40,0x2291fed6fb279a2abe4060f9018a56ea,0xe137c95727bfa163400085fe2ac95315,0xc1a100bf2121ce07147743cba7a0b744,0x1430512dc294c6161b518926212024cf,0xce7539fc16a0a7273ab059d90411fed8,0x518453ed09d64f041ef2c0fa1570a861,0x87793b4745a839c0fd8c61dd55ee17fd,
    0x1cb5a61858a0ed426cf6d191d1b64618,0x28e038272f3e23d85641ed2a94889ecc,0x61665e03676a916810831d605982f81c,0xea1a8111978599f0b472a0434caa703,0xe5f7beb054592560f942f3df00801a02,0x1c041c30059547212c1e8049593dc20,0x546a1b8bfb3e973157ca9e2c3295556e,0xb67b0fc2e6e1c2b374564fb52f9b9d65,
    0x42097cf12e9d1900c05304d877091430,0x184a0c6a927d8769cc5e9581adba8db6,0x36a75896b819a0f92d02ed19551418a,0x22ae664303b5d90428a24f0514aa3233,0x3ffb3785cc502202847a66338b767696,0x3c74472e35bd21d9dd8a1e1b69fc13,0x7c012ed0b054cd689368b345c14a668d,0x5c74da035aea5160951ade613cb01eb,
    0x40a460b652debad6341dabfc4221512d,0x80f37a03c1ad2b8bc9c4d32efa8ec595,0x45b9819c78d4a50ae679795105c5e2ff,0x214142cce4a9fc4c2d7f689494889006,0xf64c1fe8bbde6bc3fda28a7a83ce8c75,0x20ee8d1f16d3d969a20a9cc02c620612,0xaa9c362b0a4c99900dedc31bc149376e,0x5083125353c629e0d85944e91c61fd34,
    0xb74723ed0c4203528c931ecac35ea5aa,0xdae5d12bae66f51189774968dcc99855,0xc0d33db6463868ca52654c8b047ee3b0,0xcdc98d74d30f87b5beb24f419e76867b,0x921083af9dcae6bc0c8d20d503114e0b,0x93b75891be87d31a848c15b612f97054,0x4f1cfbc69bf94c317112287755265a46,0x4acaf554dd82f795c48ac82e4360b061,
    0x54c25469a06e49bc4604a6ded068156e,0x164e555e75fd5ecfb101b25e0a990900,0x1b3ca37bee358a260c64c3f57d3ba380,0x4e596415361d4c27691c2355ea194430,0xb6c0b8a0f14f08ac5a79ac8459f889b4,0x622c85dab8e73a09c70a4157c929c1c3,0x5572288b4d111c78295ab21515a53cda,0xc0a404cf511c7c18f056016807500475,
    0x685645d8bc15f2571cd3d5a84788f98a,0x63076d26a1f42c558f56edc9621f9ee4,0x18193d2eb2b4addd1662ced3c63a7eb6,0x8289283f0c9a06e3ead1069bc44d5790,0xf906fce7823b73a6ce92cdf86192d381,0xfe4ac5579ea8020817a6a23c9a67d60e,0xd8440663bd347b1e7e33eebc8723731c,0x6ce079c8039410eee0642726dfa87ce,
    0xa40afd967bd893e1354f769e8d0842ad,0xbb8cb424d5e8068850d1889800f225d,0xca22e86eb22a5e5d4ca44ec660b04496,0xe9147a255420fd44fc418ddc38521d0,0xaf7d568cba9a873019a4e387657317fa,0xa2e4c6a12a02262317580d10d9ee086c,0x6dedc4640fc0e02aa48844f31aa29b28,0xe3ba551004404951e42e6292600902b0,
    0x21880d406b1445dd1896815c3434f950,0x5f20828a826b208a8660202d04b3d540,0x73a0afca1da0a0244967681ab92d8c3e,0x600059a70692a020688a9baa900b897c,0x8c2b28a6c0b836f12c2c52249329833,0x14249b22e0feedc279a80c1cb1551578,0x10c51ec3760c5894c6475de5d72a94a6,0x44eefef2fd941ca045e394416125835d,
    0x7a4c200316d8b10aba609880c0835600,0xc86e4291c99796aec2d47404a2a084b6,0xce37ace6dce08215952e8807f243a965,0xb7237122b726b7c09827fac0311ef577,0xcdc8164ac152b3814d6934dce7231bb3,0x9ece684326a49623d61e43c50dca4c48,0x603860aeb96042dd9c8eb8c0fe5c64c7,0x43cbe63caddc8bdc01a548fb0f917dd,
    0x7fa134c42f121180d6859ca8a0a58582,0x2248cb79a5bb67bff2c494869ca46a6a,0x463a7031bfb896278b51a305b68f556f,0x6c9dd4b23a62e1bbdd0a566cb0827a68,0x56d031552dacdc139f592a9c29903448,0x1e43e1a094f07786d9ee655cdf7b1144,0x64cac7206040868bfa05c1a2443936ba,0xca0074035edd1fb52ad67fe5520af9e0,
    0xd3f8c42ea330ac1198812cb0a1a1d204,0x592f3f7341296434021b00b542908da7,0xea48600f457c4a85c1c264e1826944c3,0x386f56872e0b21a5389e122350e942b2,0x7977eaf176986e47577e7c4fe129956c,0x7fa60a06b08e408cce72ed266c12801d,0x919a79d406c00b6038e01727e0ea3c0e,0xea3062499734510a80958b5c492c327c,
    0x96e0a36889c3c2564c4aaadac437ed4,0x19afd784314e946c8e640b68608cc149,0xd20957d4441a47c98fa4300d6048bcb1,0x870d0177cd6a6b6ec1b7936b4525a376,0x8462934b66b9d8733e46c391bd223789,0x6ab621bfc42c4d6796af914b34760603,0x81db336fe61f41a80c67b105af2f2e1,0x2a74be120b1b462612ac7ffd2a091311,
    0x6d193933115009d1dee94911690105a2,0xd40eca5df619d2770f07414d4f8341df,0xa80ea21192445ae75d92340039c01801,0x72fbfd0e9754b96c0342207215e4a204,0x271169c22458ff07d5632562a5fc4a13,0x1cf4dc9464545a03ae699283829ccdd3,0x7a3a2dd05708e08a370804ca441f030c,0x473146d99aad27c9473c9cfb62ee4528,
    0xffa291c91e09bed057304208e60e7e05,0x22ebaa0bece7191a2564beeea0449982,0x34c6863600344d6887adade57d46cac1,0xaf30580b558dcd9a50baf7dc08b007cc,0xcd7654e411e3cb9f7599be384216219,0x6a20996ea04a89b0aa50c01d642aea91,0x37a947cc7083ac8908c6e58a9653e372,0x5092d7962a3244453091b808b1e54546,
    0x690e8377e02719040009b1ed2a007379,0x66e422c0701d1c8b0bfb1368f45d1002,0x50701eee53748b12ec49502c1a849177,0xa4b2cc8e9da5af4e7a46b9ac27224c19,0x43452dae9341cecc4b76bafa309271d3,0xc0f78413da50a28be9173a41accccf68,0x55a19010849a350e0d99895ba1941011,0x1325089f0ae725358ab687ff2000dc2,
    0x754b3719b35fd521986b94b3512aab04,0xd3a12c2c62ddc1c006c75fc097d9b901,0xac24358a8e8d90b09284e3008279d66e,0x34a5c410503be21014e9fd0b31a4738a,0xdb2e6ac28db441e2f44157e2385b2ec1,0x6a11df942fc21e51652b972fd19e204d,0x21607be6b72acbc063325b7c6da8a937,0xdadf400d29fb474c42163c858ac8da86,
    0xeed245d2e7252ede1b10b7c871451414,0xecaf76021c2c0f69b1f42c30791ea034,0x27154d3c6363b50a02db3cfa016762b1,0xc881011e43088d68167d3b7001d98308,0x628dcf2d1e0418ce3f0c244c8164315b,0xd451c0109b506f386055d85ec63f3426,0x7f294b825e387a80842d21701a61e9c9,0x50f9e528c22422694122fa5cacdaf35b,
    0xea9ad0937dca56c0a526c5b9d2a1f500,0x1011022cb93942c71a10574fe0402199,0x490c42687890754f03a7a14650586500,0xd146f4a89905c2181de058fa0cc47f90,0xc9544e8382d1d54b10d81148be570a93,0x31b084529fc4768409c8e820e8b0ef0f,0x3ae269ced1d4acbb092b08282e693161,0x827036fc78d2f059db022335aee4ea1e,
    0x7c230b23d6ecd93b135c191cc118210e,0x858938094722431338401eae3d27e70c,0xdb29c84ac43242dc480d5d8093f89422,0xcf8e248a93fa80b123e24d4912083471,0xce20568664d4a5e75c8b97acce645b5c,0x23e9f53cd434ddc0f19640d8cb0febb0,0x1497d0a2a480b3c5e9e1ba69c9179a63,0xe73e8d9c91ca6a1d15c10890bc159e4,
    0x15e70c18ea09a715951ac9eb322d0d30,0x86a85d70aa87ded0ae156c3bed0590bd,0xc7a2a07508046b2d48c90e900987c0a6,0x1e11a105a0cbc514d0e0245e99ceb98f,0xb8244388009c3308f0485aec695ab141,0xe8979ff8d00e73f8886a503a913eafb3,0xe2c4eb7c1d76e1a7c3cb21e19bcc9fc1,0xa308ce5378c4d3993afa57232f748909,
    0x4d74e09e96007562d97cfa5044659951,0x4b175a062dc95b7bd5ba0639c296c2c4,0xf9460829f438280e9c6e9da193370ba5,0x20ae60b571e0a066530e68a185173737,0x6032b25da94cec86a45727223364b98d,0xac6459561af80082f80e06371ca5435a,0x318e6eaf19355ee0103a0fe509e5a683,0xbd0ab079b6506a5b74c21fe22006a0e9,
    0x6a04c128d56093484618c1056b0ae809,0x95c408435dab1aed82db5e180f19816,0x1441063f2ef5b11f492fa2e55ec52ee9,0x6b381b38fc330ccb6a03462b422ab4cd,0xe00b4510b584c6ffef9ae0780760d420,0xb03cd71dd9b1c33a88d5b403941052cb,0x70a4c174d671afda8124b0155c7b564e,0xbc6eea50138931312fd0aab87fd85547,
    0xb6309447b7f5b02a29772005fc07b2a2,0x8b73a0c04f8647248481089a0b18200,0x37a0550420877ad75d06fc7aac3c0c4f,0x8f7f9b90f3542c6cae092b4d33d5f38d,0x6ef626889cd00d71be2449b144ab6804,0x17404979633dd32a21fd705c3ddc21d1,0x3ebec255bd84b82e8c7a7a8a24f8ab74,0xb060adeb834ebd91ddc2b521c0eeac0a,
    0x60df64c0cf60b4e08bee3d7d1c9c98e0,0xa3e5bf34045ceb83fbe732d6d346172a,0x6ffdbea93d245120e7479496bdc33f7,0xbd8a0503a3447a610f04c1bd5e289192,0xceb911ab03e173512944b5b01ea2ccf,0xe60f4f063c93854ed40e207169e094ac,0x77195586e49cae8189e0551320f4dd90,0x9d1f0899dd06439e5664b75dc57018e8,
    0xf8284bf1b967cef09380121817da6dd4,0xa91cc23370f04cb575cc5ca4e97f0012,0xb1028d652c4e326e10491b241a284df1,0x97247288e2f8f7a72006c973103615db,0x540cd37160184b84269e35306f69afa1,0x82e6cf5e11cd1c8a7129aa022c4420a0,0x5aa0056215521551bca4a03d53b599cb,0x93188677a9898a63d0f664b45a8d6435,
    0x367456b42030dc528acbfed3414eeb25,0x84004030e82b4e4ec44f968729eef511,0x30b9860a5b943d25183d59248824d6f0,0x58fc30baf0943583810890b2a075f63d,0xce2dc472881d0858e05c4db9af353980,0x409b61c8098489ca8831b29d4d902af,0x726b034d1661b6cb05b058d644ce259b,0x236be31369f0603444cc73428c0d8e33,
    0x9493545cfe3235fa26e02fc7d1d43d65,0x9cc4cfd0292b2e4962d4020040d4993d,0xcbc1ed39298354c56a0ba016ee346092,0x410e935d41abb8009c9bab7aa3c30a41,0x6b1adb8776784481372521831dab4ae6,0xc191ec8e91907e10fe3be34921aa2784,0x539b3926830360f5c013b331461d3d8a,0xc2c143f6cdd21d84e9c096490d3f1424,
    0x949862ab49569106bce284ebc8000767,0x6ce1445602628960c53adb2899ae51b2,0xf171b289ec29af1823098a4c76882715,0x519b0c381506c9874fb9008341b27681,0x82a14ab8f3a31424f2cae09bbac01d39,0x23174e936e883892d62394eac5b138de,0x2114283254c23a916936cecb3]

private def w47BloomB : Array ℕ := #[
    0x2b828bcea174eb838799990485aeb125,0xb49f972a1207f0e80f78688da92a2ab4,0xa79ca33058ac1d3e2295ab0490be240d,0x21d6a71659b763ec10d1c6a499a335a1,0x25a5f42ac3382ec90410a25b28cae608,0x33a912d4102991193b4da8467b63d51b,0x13796d94f07d71d423091f0b5933da19,0xa4c6a325a7f6db8009cfa49d8232a61b,
    0x80a62b1b0c020742912e12d88c4f1b38,0x7e00d86201a6e7402d7516092158606e,0x1f191d54789198651432cace40175196,0x68aa8be370ffbbab5599241d84516825,0x1637949528dcb1f7d5ae18a844b11b1,0x10152a05dfcf51de2340f0e32aaf5c3f,0xabfe4c57b6f13460264ab396e0f12b68,0x6d599470f35df900d400ebe8ff316eec,
    0x3e8d5070bd99fcda87e8c2f2655a10a4,0xc43c819562fc0b81a9c3d5916dd01782,0xeab477b38b292175a44a92a92dfcff45,0xf937a71294412bc34d29e04ca3689516,0xce3c8b462c72090c4d2582a03a07eb7d,0xde2c8a61c411ef87c400b8ed34bc75ed,0x8b12a3effd59094cc9365095a7c01441,0xbd450330016f42da78df22c6c0543051,
    0x1b5d0ad410843e4c5efd6661529a11e0,0xe4a1cab97157b205c81e3d8714e764dc,0x6ab8b6ee02ea046a13e5e3104ebee23c,0xbf42faaf2ec1dba5223100f44ae66d1b,0x362b1122235e860ce03d2563c9010e10,0x42014034f8240ce4a74c90afe919935b,0x2886551b6b84b37bba95781bbf1d7921,0xa7689443908632a053ccac4f21581e8c,
    0x653f748abd3a986400c6b1e51307727d,0xf85aff96f9c73c821b0078061a364387,0x806f192f82d03b17206cf9aaed31aa68,0xb506672d498c60015caa161ceb742d86,0x44753206781dd0cfa498eaa5c984585b,0x380768016098555229dae86694d89324,0x95ca5dc0764eb945228544570257d0aa,0x19b4a3d066cca261170008c2ec8b91d2,
    0x5c275f06ac4227e20b1c2adc082a9fb2,0x36749a5b5d2634fb12a7b3865b98d8a5,0x99acd3c44066510e41801d15d42cb561,0x8c1f72c6c9e81044910103cc1a7bf625,0xbd9d7a3c16da967860f265787cec326b,0x13ee06fcbc0e7528836a8324c8366036,0x701492cfebe2c101668ee0a62183bb64,0xe1b8082481bfcb0a8bcf85a89e4d2185,
    0x28b61b25d92825691e462323503d44bf,0x2d9b2b6007bc423ccb3fd9a2000345da,0x41a48b74363b363534421e46cfff474,0x6641f32727293205496d5a02d5aa0112,0xbee851c4dfc165c681061bd474f38f5c,0x5a8452a3a0e806ddbaf3a855ba99ab56,0x978a708c74bbdd5e4be1729a40da1258,0x16b216eb16c4064840000ae339a60620,
    0x632821a0d984d6cace30aaa75978e950,0x74bdd0ccc1e72c3d9ceeff82c398c241,0xa439e784cb471252a06259198995b108,0x2d1453e15f0162c13444b4cad6e17b66,0x209148d2738810055eda9d8cc2250e52,0x5236e046a5e5a8495409925062ecf441,0x398876114f5df34e732f7d5f309d5f44,0x5322b6950151917d0706a8d56d8a8d0,
    0x23b6ffb523eb58572f422511ce7da94d,0x6e63124052f8e21a6e4c364b9e7c900d,0x959f606cdb2c2471be7d586430bd4755,0xe2fdd910e8fe58019e8965bda5862e88,0xdd5d95694c873087a334288e478c0686,0x2544f6226a08c6711a0e08ad8162380b,0x1963205ac8b35472aa3d68c08ae01609,0x2aeb580b86102a9a51dc172c00d2227e,
    0x2c57c2125f766c110dc1ba9937103157,0x53176e9e1841bc34157cecec7996bd22,0xe5ed04faf2a5c1aa84206692421a79d3,0xe232a3d9b8b994180ea0e21a1889a543,0x1d491d24650b864d12f5dc6e9376b988,0xc848afcb3fc9d824d760e540df63152e,0xc3e01d5c793a2423005a63d6135c017b,0xae504ad489ba694f002ad51d8be12734,
    0xb2a72026e0989a3ce4cb911c11a8c429,0xb451604915f0cc4cb6a3301aff53e651,0x9dc1cc048906bbd5aeb911825914692c,0x827895fd8535b70e1949b087a03f469d,0x344c1f44648401403954f3c6b48454a9,0x901924dd09c39e55c52745486842c995,0xa1d68b7efdcf5d1297f26cdd460519de,0x68cc37b40ca5b6620c4c52e54835f9d7,
    0x46499434088480c2b900852a72cb55,0x29d2c5841e83ca325ab27073c6bcc00b,0xb04543e1e9a82c1752882802eb47282d,0x5cd53540a594c80cbc74498bbe03e12e,0x54440c862952a8f080f42592d5094961,0x47cd005c00bca30fd84e51b113eb2ec8,0x147d033ecf5bc21948d585f980ccf511,0x85e5a04a0c26508861299ceedf9dc2ea,
    0x48de3002e03cb5ba2ef9d023a1fffb57,0x6a1cf0a5c8c17c55e7970050212e8a35,0x1016e390577a758b1a326fcfd9209b40,0xbb4fbac0b16a998560d35d9559131111,0xa264306570a026070632926cce68e32e,0x659d0c86ebb3d505615212a09f66ce9e,0x4404254e4b040d0ebc6b18adc9401001,0x18f731a931ca0839490e6fa677c0ad98,
    0x1eb9401d2a782e960073e51648466081,0x7f484a50f6ae19ccf8153ec0d1ab2e71,0x5430699afab215b29812d89db54e28c6,0x84c6a489c60a655f737fd138aa54600,0x7922aa88491144a5701cc90b83aaaad1,0x662a89a4f8e09d46b435e5000db66a5b,0xb86401204b254b8ee22ab970949190ea,0x488e712b962a4cd933d4c6291524146e,
    0x913d3b7f7b5470a087121ef9c61a60bd,0x9dab0c1c89a794d211b98984bf2935cc,0x7b30e887e90f755fa54742c7015e9626,0x49050b1e48f992404578bf43c93dc86a,0xf9c6ccd4105b818d9c97098b0409cf20,0xe361168c4469cd770ad2fc0d5f678ca0,0x3b7f3b98614f5208e3340a205b173823,0x27245a15ffd4da2308ff42c407693f5e,
    0xde7503d6b4c2f8b071867b2f44093f08,0x8207da4a44750b6eaaadab132ef70596,0x56c8ae2ff0748c3127d4fb419db93db4,0xcfdc5505748e598e185d85293ae93d03,0x3d259e6ec4170224138847c6b53c028,0x71a4158ff452292086a879a1b394cea3,0xb508c5a84a4ff7612802a4124425118,0x44adf426c8823101750f4c7c10f74093,
    0x2070a800ac225dd7c010eb67690de231,0xc0f0c262a88f146709365528dc68100e,0x85eb82c80aac9abb2f27e05b4fd5a290,0x27f91349f7998e91272f71e80d50e044,0x421fff8f8ee1f4e46d4c3f66f64bb541,0x127da20b020e105656cb7fa52e25b183,0x9a95a3e9d88707089e64da651e0b81c9,0xff99540c38a14fb26d51197453942c1e,
    0xe261139873b46a10d96b348697f58080,0xc2e750045401ed220e916a18b35ad106,0x1ea95d005a9460db514161bd242609e2,0x766ca3c2a634fa325b45b02c78dcede8,0x7cf248cd2497f0429ddc6828e7784904,0xe689d97e134b353ca69c0bc72275374a,0x4c45464685c33aa95adfb3db72fb3894,0x2c54b7dc247bde694298bfa064f1ae87,
    0x3402d39f884004d04ba9741e8a4a8a8b,0xab1dc8ab174c365046993492f3263558,0x127c8abba6ba9820500e3a104a0d8236,0x1b94130a09ad8dedbb0222d8e1191709,0xad0cc5338aa66cb101d4948a227a7aa5,0x7c01ef390a619c3a4c1130d0eb8522ac,0x9210b0c0404079a1105914ccb42f0e8f,0xb2f776d76ff025f4b2ca00a26e1b04b3,
    0x25a7582ed6e5cc81e0d67c620625e514,0xb82e85b737f362b4ae518bb369069c96,0x8bb6b27490a229ccdca12883e1e507ad,0x9948fbfc39030468701f445a1637a047,0x55aa3ff4b87a3f2e66657f71cec8958,0x20d04108f4a4c142f5cc6fdc006cba98,0x5a6353b8805ffcdca106556881b5028c,0xa5cb0857066b42314030ad269a39d018,
    0x449bfdf4681624bddbd8d192feb4205e,0xf3d6e18184ab5596d89ea1583909e884,0x1a654903cae46b0f6f19eacf8c99f0a0,0xdc7753ee43352e2ee187e3e549a3e69c,0x44816650bc0872399fcd3c1f500ba1d,0xb0455b83a329402828d65957d302353,0x2e081700d1ed0b038d5c6a10500f2797,0x36af6a210f839373b98ad6579c5425e,
    0x4eaa833c18417044ba248aaa4be04f56,0x22328c9ed40e9be9322124f537407901,0x7f402870a94dde141132d1b6add5a137,0x600d919acdae591b88bb36556066b5c8,0x8923b427e2cbf423b63b60945163a22e,0xd106d462362d5a3e14f00a25c688b4bf,0x599b0ee3b8b21ce7433d6012962cec87,0x386058c1fb58eca12955fff35e986ec7,
    0xbc12d6164f0332fee75c5c13958c3735,0xc0206b6ab433e9ad69c5b08704c190bb,0xcb044383e88ec8773e213935ce40b767,0xd49a420201d8476854834d5b4100dae6,0x8b565d110fcab14747032a7c846a2242,0x21a1147c066c52cb4f524b374c5a8573,0xe87b898c96852fab71820d01a42d4fa3,0x29e606a26fcf9106086a0e12152998b0,
    0xae10cd142d78e0aa8d0cab1b8ad24c,0x301f6750e63c394a05f405b4f464e896,0xcc46276119c345e786a865067176959d,0xd052036c9ccac3a667a9cab51c71e2e,0xffedd8eceecf34c6010a64e1b0586309,0x9e53623115d82d72b3f46104201ecac7,0x65d2c094ad00960e28317e022e5912b,0x83666699db956f317b70940e17902b62,
    0x902279d88300d62da7330f15e4533f4a,0x786e0bab9861168826e28763f3df0c15,0x4211b8062f68596e5df7287ea90194b8,0x633740f940975f05de75b553a78489c0,0xee8c91f3e8425dd4191c86dcdce65a95,0x599381ca718d427e483ab3ae7fb9c6c6,0x60b832b84b38c3306406002bc879406d,0xd40a00a5ebe3b9bdd4ddf6b5f4edd846,
    0xef131135013c42e192513b34414e07df,0xac9f9d7c12828e2ef444158c781010d2,0x8b8216b48dac90508cc4ad2828b99f08,0xcda901c058add36b5b9f6710a0a48ecd,0x8b0966c8238400cbdb48322a7c00650c,0xc407ad0a2e306ad9140cf647475668d8,0x759f5738f831b6218109605a9cf07cff,0x48013c9398c1f6ed0aecec4c4acf7aa7,
    0x817a4b559ec675c6381a80fb3d1f8b64,0x626185e98197a41733259eba8800c836,0x532991ea07ee7d5185fd7cb6e60e1500,0x5a7ffbb1ebf615a24229e78284f88fd0,0x18e7254a70ec307f68ad9b19caada0af,0x69e0619dfbb8835e03730c2dfa08b43c,0xe008e8436da885bad2f908562d0d4f32,0xa42b03e12c042b5d7d89ed86a97de1aa,
    0x510de959d2036a47ed9d6b6b13ea9c0,0x52c8b53cb12e6336404540e4b86106ca,0x8a3d7f9a728b201ab4c4f8eedf213458,0xfc72460ec8da3bfe4725e7dbb36a843,0x283862096c5bb04a0920e343d7d880d4,0x84bd903124efc1e9fc5b8052b5a51ea8,0x52df90298444267270768700be938d7f,0x54aa5632b58cd6e5a6e0e641491f9230,
    0x42c4541b608642e601184ea3e8beec43,0x8d4f988a8aa0d6f801cf24f6f074c1a9,0xa3d94d1bd32a55028c3f81e65be9d7bc,0x9859910fa24865095bd238babde63514,0x2d6cd8d06c4428b25aa7ba38a122d0a9,0x7885597c05cf2e00984103b704b01bb2,0x5c04a4d0bd661441ca396dd820adbdf0,0x528aa9668c081ccadd30b1f894d3634c,
    0x84d8f1f31146f77f495220acf5af764e,0x63cd65054eeb6cb922044590890f0229,0x9a072d34fb00225918e5b8908a31375,0x96334f88b3cd4012640a7fc454fa2be,0x765a7e194632817c2327b2da88480ac1,0xbd2acd9a4f1f7127859a8a213eb102c4,0x717900e645618024c58c2018e589b015,0x9132a28fc0dabab959820b01d4b8d211,
    0x1db71aed22ee8343ed8d6dca920344d8,0xedc8a49c28205ed65636afdc8072e684,0x31505dc7837ac20c50013087219b738b,0x2a2a318f7f1a2c7fac9c5c916cca9a83,0x1efe2fe08f2855f8674446ad3360573a,0x69da0189a235ae1c79d92f2f302b81,0xc699bccc718875fa805c162ea2d7ae32,0x62e38d8be98b4ce24e8ec402b5829156,
    0x92d37817c0db13abd8360f4aaeac053e,0x166680db48c088cc2e9e718bcfbc4f7b,0x1869e1ca535416baa04c4218070056e0,0xbc0a401dbb19357ca4b82e85696437c0,0x123748eca5013775806c72c50320070,0xd80433e6b]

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

/- Explicit verified prices for the zero-three descendants of the 44/71 state.
The original W114 mathematical node and successor predicates perform every check. -/
private def explicitPolicy (rows : Array LocalPrices) : Policy ℕ := fun _ _ i =>
  ((rows[i]?).getD ⟨0,0,0,[]⟩, i+1)

private def aState0 : State := (33,7995391,1298074214633706907132624082305024,[7995391,524287,48673,13183,151,127,4194271])
private def aPrices0 : Array LocalPrices := #[
  ⟨49451767,202285852,1073741824,[11,11,41,11,11,11,11]⟩,
  ⟨505620781,505620781,536870912,[3,3,3,3,3,3,3]⟩,
  ⟨505620781,1324497840,8589934592,[17,13,13,29,13,13,13]⟩,
  ⟨98903533,70870698524,1099511627776,[22235,32,32,1721,32,32]⟩,
  ⟨255852511,354829138,4294967296,[25,25,25,25,25,25,34]⟩,
  ⟨255852511,2585985075,34359738368,[65,269,27,115,27,27,27]⟩,
  ⟨255852511,624817463,2147483648,[7,17,7,7,7,7]⟩,
  ⟨255852511,1359865315,8589934592,[13,13,13,13,13,68]⟩,
  ⟨255852511,497918412,4294967296,[21,18,18,18,18,34]⟩,
  ⟨2147483647,7324887736,17179869184,[5,5,5,5,5,5]⟩,
  ⟨2147483647,14542272772,34359738368,[5,5,5,5,5,5]⟩,
  ⟨9658432327,17389286539,34359738368,[4,4,4,4,5,4]⟩,
  ⟨9658432327,153993637576,2199023255552,[29,29,449,85,29,29,29]⟩,
  ⟨49451767,423854227,4294967296,[21,174,21,21,21,21,34]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid0 : StateValid aState0 :=
  verifyPolicyChunk aState0 []
    (explicitPolicy aPrices0) 0 0 (by decide +kernel)

private def aState1 : State := (34,4716031,158456325028528675187087900672,[4716031,131071,127,13183,48673,524287])
private def aPrices1 : Array LocalPrices := #[
  ⟨16777183,108074181,1073741824,[20,33,43,20,20,129]⟩,
  ⟨33292033,114076307,1073741824,[29,19,19,19,33,33]⟩,
  ⟨33292033,608008785,8589934592,[114,257,346,29,29,29]⟩,
  ⟨67108351,266626930,4294967296,[33,129,33,33,33,114]⟩,
  ⟨75456487,268382959,2147483648,[17,57,17,17,17]⟩,
  ⟨75456487,294860142,2147483648,[44,57,15,15,15]⟩,
  ⟨75456487,968450902,8589934592,[33,18,18,228,174]⟩,
  ⟨150912967,451093556,2147483648,[29,10,10,10,10,10]⟩,
  ⟨150912967,1854620956,17179869184,[19,19,19,19,228]⟩,
  ⟨2147483647,2147483647,2147483648,[3,3,3,3,3]⟩,
  ⟨2147483647,5305241532,34359738368,[13,13,13,13,13]⟩,
  ⟨536866807,2680565546228,35184372088832,[131074,27,27,27,27]⟩,
  ⟨2147483647,2147483647,2147483648,[3,3,3,3,3]⟩,
  ⟨2147483647,4678030699,34359738368,[15,15,15,15,15]⟩,
  ⟨150912967,1375788111,17179869184,[65,25,25,25,25,228]⟩,
  ⟨67108351,357421221,4294967296,[25,129,25,25,114]⟩,
  ⟨428605663,744416985,4294967296,[12,12,12,12,21]⟩,
  ⟨2147483647,2787125439,17179869184,[15,13,13,13,13]⟩,
  ⟨2147483647,8710544708,17179869184,[4,4,4,4,15]⟩,
  ⟨2147483647,4476867792,2147483648,[1,1,1,1,1]⟩,
  ⟨2147483647,33173755667,274877906944,[17,17,114,17,17]⟩,
  ⟨4829215231,8652963463,4294967296,[1,1,2,1,1]⟩,
  ⟨4829215231,18277384910,137438953472,[16,16,16,57,16,16]⟩,
  ⟨150912967,1254270107,8589934592,[114,14,14,14,41]⟩,
  ⟨428605663,15026624091,274877906944,[1025,1283,37,37,37]⟩,
  ⟨2147483647,4532881864,2147483648,[1,1,1,1,1]⟩,
  ⟨2147483647,64243097933,274877906944,[9,9,10,9,9]⟩,
  ⟨2147483647,16650677322,137438953472,[17,17,17,17,17]⟩,
  ⟨16777183,263518905,4294967296,[33,513,33,129,33]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid1 : StateValid aState1 :=
  verifyPolicyChunk aState1 []
    (explicitPolicy aPrices1) 0 0 (by decide +kernel)

private def aState2 : State := (35,524287,309485009821345068724781056,[524287,48673,13183,151,61,127,131071])
private def aPrices2 : Array LocalPrices := #[
  ⟨13393927,60694294,268435456,[33,9,32,9,20,9,9]⟩,
  ⟨16777183,61514237,268435456,[9,9,11,9,9,33]⟩,
  ⟨23752423,168109864,1073741824,[13,33,90,13,13,13]⟩,
  ⟨67108351,1411152772,17179869184,[135,25,25,25,513,25]⟩,
  ⟨31981567,605244223,8589934592,[29,29,29,538,257,29]⟩,
  ⟨67108351,240927798,1073741824,[9,9,33,9,9]⟩,
  ⟨15990781,311053832,4294967296,[538,129,171,28,28,28,513]⟩,
  ⟨16777183,78965911,536870912,[14,65,14,14,17,14]⟩,
  ⟨16777183,174802105,2147483648,[25,65,25,25,257,25]⟩,
  ⟨23752423,109143621,1073741824,[65,21,68,20,20,24,20]⟩,
  ⟨23752423,3346167330,68719476736,[321,42,1489,42,4298,4097]⟩,
  ⟨33554167,326087034,4294967296,[27,257,27,27,27,27]⟩,
  ⟨428605663,428605663,134217728,[1,1,1,1,1]⟩,
  ⟨428605663,464520990,4294967296,[19,19,19,21,19]⟩,
  ⟨428605663,428605663,134217728,[1,1,1,1,1,1]⟩,
  ⟨428605663,428605663,536870912,[3,3,3,3,3,3]⟩,
  ⟨603651967,727506690,1073741824,[4,3,3,3,3,3]⟩,
  ⟨137437872127,137437872127,17179869184,[1,1,1,1,1]⟩,
  ⟨49451767,319859575,2147483648,[14,14,85,14,14,14]⟩,
  ⟨1266669841,1266669841,536870912,[1,1,1,1,1,1]⟩,
  ⟨49451767,14008915304,68719476736,[129,2772,10,10,10,10]⟩,
  ⟨23752423,2878355731,34359738368,[24,1277,24,24,2149,113,2049]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid2 : StateValid aState2 :=
  verifyPolicyChunk aState2 [⟨aState1,aValid1⟩,⟨aState0,aValid0⟩]
    (explicitPolicy aPrices2) 0 0 (by decide +kernel)

private def aState3 : State := (38,24337,2251799813685248,[24337,127,61,151,13183])
private def aPrices3 : Array LocalPrices := #[
  ⟨131071,2810472,8388608,[6,6,57,6,6]⟩,
  ⟨524287,2374773,16777216,[15,15,15,15,15]⟩,
  ⟨2358007,2358007,1048576,[1,1,1,1]⟩,
  ⟨1048573,3844254,67108864,[129,35,39,35,57]⟩,
  ⟨524287,4195334,8388608,[4,5,4,4,4]⟩,
  ⟨3348481,8360551,134217728,[65,80,57,33,33,33]⟩,
  ⟨13393927,43885665,536870912,[25,25,59,25,25,25]⟩,
  ⟨63963007,464715184,4294967296,[19,129,19,19,135]⟩,
  ⟨33554167,3880108749,34359738368,[2049,1379,18,18,18,1075]⟩,
  ⟨63963007,301770286,2147483648,[15,68,15,15,15]⟩,
  ⟨150912721,485346215,4294967296,[18,57,18,18,21]⟩,
  ⟨428605663,743978235,4294967296,[12,21,12,12,12]⟩,
  ⟨428605663,2343611792,17179869184,[15,33,15,15,81]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid3 : StateValid aState3 :=
  verifyPolicyChunk aState3 [⟨aState2,aValid2⟩]
    (explicitPolicy aPrices3) 0 0 (by decide +kernel)

private def aState4 : State := (37,524287,302231454903657293676544,[524287,8191,151,43,127,283,50263])
private def aPrices4 : Array LocalPrices := #[
  ⟨1048573,8469016,33554432,[65,8,8,8,8,10,8]⟩,
  ⟨2096893,8692042,67108864,[65,16,25,16,16,16,16]⟩,
  ⟨2096893,41670388,536870912,[26,38,26,83,159,26,513]⟩,
  ⟨5469823,6417178,67108864,[21,21,25,21,21,21]⟩,
  ⟨5469823,13505859,33554432,[5,5,13,5,5,5]⟩,
  ⟨5469823,42983422,536870912,[25,49,25,196,25,65]⟩,
  ⟨22368223,63115966,1073741824,[35,97,35,35,35,35]⟩,
  ⟨2147477503,2147477503,67108864,[1,1,1,1,1]⟩,
  ⟨2147477503,2147477503,134217728,[1,1,1,1,1]⟩,
  ⟨5469823,13504066,33554432,[5,5,13,5,5,5]⟩,
  ⟨4636663,9487054,67108864,[29,15,15,15,15,15,15]⟩,
  ⟨16777183,38549720,268435456,[25,33,14,14,14,14]⟩,
  ⟨16777183,378620808,4294967296,[23,23,23,23,513,385]⟩,
  ⟨4636663,43881123,536870912,[25,65,25,25,83,25,232]⟩,
  ⟨11184127,63484610,536870912,[17,17,17,83,17,17,65]⟩,
  ⟨16777183,127504423,1073741824,[17,129,17,17,17,31,17]⟩,
  ⟨22368253,194444274,2147483648,[193,23,23,23,23,23]⟩,
  ⟨593492863,593492863,67108864,[1,1,1,1,1,1]⟩,
  ⟨593492863,593492863,134217728,[1,1,1,1,1,1]⟩,
  ⟨16777183,2798272393,34359738368,[673,25,309,25,4097,116]⟩,
  ⟨4636663,33942510,67108864,[4,4,4,4,11,4,29]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid4 : StateValid aState4 :=
  verifyPolicyChunk aState4 []
    (explicitPolicy aPrices4) 0 0 (by decide +kernel)

private def aState5 : State := (36,294751,9444732965739290427392,[294751,71881,43,8191,210943])
private def aPrices5 : Array LocalPrices := #[
  ⟨1048447,14000277,268435456,[228,39,39,513,39]⟩,
  ⟨2358007,20015917,268435456,[33,27,27,27,27,228]⟩,
  ⟨36803071,36803071,16777216,[1,1,1,1,1,1]⟩,
  ⟨45083263,235516411,2147483648,[19,19,37,59,19,19]⟩,
  ⟨45083263,1076981780,536870912,[1,1,24,1,1,1]⟩,
  ⟨16777183,29988925,134217728,[9,9,9,9,9,17]⟩,
  ⟨150912511,798732784,4294967296,[11,11,30,11,11,57]⟩,
  ⟨150912511,2177826960,4294967296,[4,57,4,4,4]⟩,
  ⟨2147483647,2836652149,34359738368,[25,25,25,25,25,25]⟩,
  ⟨2147483647,8207050454,68719476736,[17,17,17,17,17]⟩,
  ⟨72564391,203329972,1073741824,[11,11,30,11,11,11]⟩,
  ⟨290257567,634708946,2147483648,[7,7,7,15,7,7]⟩,
  ⟨2147483647,2147483647,536870912,[1,1,1,1,1]⟩,
  ⟨72564391,386387081,4294967296,[23,23,118,23,23,23]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid5 : StateValid aState5 :=
  verifyPolicyChunk aState5 []
    (explicitPolicy aPrices5) 0 0 (by decide +kernel)

private def aState6 : State := (36,294751,147573952589676412928,[294751,71881,43,103,262111])
private def aPrices6 : Array LocalPrices := #[
  ⟨2358007,2773886,33554432,[29,25,25,25,25]⟩,
  ⟨2358007,4418161,33554432,[16,16,16,29]⟩,
  ⟨2358007,6210440,33554432,[11,11,11,11,29]⟩,
  ⟨36803071,36803071,8388608,[1,1,1,1]⟩,
  ⟨36803071,51099402,268435456,[11,11,15,11]⟩,
  ⟨16777183,32342782,268435456,[33,17,17,17,17,17]⟩,
  ⟨54001663,649289337,8589934592,[27,27,319,27,27,27]⟩,
  ⟨108003121,1057575098,8589934592,[17,153,17,17,17,17]⟩,
  ⟨2147483647,2147483647,2147483648,[3,3,3,3,3,3]⟩,
  ⟨2358007,7589353,33554432,[9,9,9,9,9,29]⟩,
  ⟨2358007,20605836,268435456,[27,228,27,27,27,27]⟩,
  ⟨16777183,18935260,268435456,[29,29,29,29,33]⟩,
  ⟨16777183,435641843,8589934592,[40,1025,40,467,60]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid6 : StateValid aState6 :=
  verifyPolicyChunk aState6 []
    (explicitPolicy aPrices6) 0 0 (by decide +kernel)

private def aState7 : State := (34,67108351,2475880078570760549798248448,[67108351,262111,43,103,151,35077927])
private def aPrices7 : Array LocalPrices := #[
  ⟨212762623,4363717000,34359738368,[129,16,271,16,53,16]⟩,
  ⟨721329463,6664696175,68719476736,[191,21,21,21,21]⟩,
  ⟨2147483647,4836679427,34359738368,[15,15,15,15,15]⟩,
  ⟨2147483647,11345969249,137438953472,[25,25,25,25,25]⟩,
  ⟨2322071551,7408446993,68719476736,[19,19,54,19,19,19]⟩,
  ⟨2322071551,15315951162,68719476736,[9,9,59,9,16]⟩,
  ⟨8979949183,13287846472,137438953472,[21,31,21,21,21,21]⟩,
  ⟨8979949183,21794826829,137438953472,[15,13,13,31,13]⟩,
  ⟨8979949183,52232546654,549755813888,[22,22,49,22,22,123]⟩,
  ⟨549686607871,549686607871,137438953472,[1,1,1,1,1]⟩,
  ⟨549686607871,2210742481371,8796093022208,[30,8,33,8,8]⟩,
  ⟨92341796863,6676682267793,140737488355328,[92,43,43,69,3049,513,43]⟩,
  ⟨2322071551,14401930677,68719476736,[10,10,10,59,10,10,16]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid7 : StateValid aState7 :=
  verifyPolicyChunk aState7 []
    (explicitPolicy aPrices7) 0 0 (by decide +kernel)

private def aState8 : State := (34,36803071,162259276829213363391578010288128,[36803071,262111,43,103,151,131071,31981567])
private def aPrices8 : Array LocalPrices := #[
  ⟨2533340287,16889572706,137438953472,[17,17,17,17,105,17,17]⟩,
  ⟨18576430687,18576430687,8589934592,[1,1,1,1,1,1]⟩,
  ⟨18576572407,37769112008,274877906944,[30,15,15,15,15]⟩,
  ⟨18576430687,58080425432,549755813888,[19,19,19,42,19,19,28]⟩,
  ⟨2533340287,34002329504,549755813888,[60,33,322,113,33,33]⟩,
  ⟨9510007758847,9510007758847,4398046511104,[1,1,1,1,1,1]⟩,
  ⟨19292979485761,19292979485761,8796093022208,[1,1,1,1,1]⟩,
  ⟨83012494426111,83012494426111,35184372088832,[1,1,1,1,1,1]⟩,
  ⟨2533340287,82384775597,1099511627776,[27,82,78,791,27,92,27,27]⟩,
  ⟨9658433233,31472905947,137438953472,[15,9,9,29,9,9,9]⟩,
  ⟨18576572407,64093452459,274877906944,[9,9,9,9,9,30]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid8 : StateValid aState8 :=
  verifyPolicyChunk aState8 []
    (explicitPolicy aPrices8) 0 0 (by decide +kernel)

private def aState9 : State := (35,36803071,309485009821345068724781056,[36803071,131071,151,103,61,43,262111])
private def aPrices9 : Array LocalPrices := #[
  ⟨205881343,761528354,8589934592,[23,23,27,23,83,55,23]⟩,
  ⟨212762623,3502563286,34359738368,[129,20,270,34,20,54,20]⟩,
  ⟨721329463,5200169603,68719476736,[191,27,27,27,68,27]⟩,
  ⟨2147483647,15610686142,68719476736,[9,9,9,9,9]⟩,
  ⟨248704662343,248704662343,68719476736,[1,1,1,1,1]⟩,
  ⟨248704662343,248704662343,8589934592,[1,1,1,1,1]⟩,
  ⟨248704662343,248704662343,68719476736,[1,1,1,1,1,1]⟩,
  ⟨2046820351,4210777494,34359738368,[17,34,17,17,17,17]⟩,
  ⟨2046820351,8412590957,68719476736,[17,17,17,17,68,17]⟩,
  ⟨536866807,1448459182,8589934592,[12,12,14,12,12,33]⟩,
  ⟨536866807,2793215561,34359738368,[25,129,25,25,25]⟩,
  ⟨255850591,2768967561,34359738368,[25,54,25,162,25,108,25]⟩,
  ⟨2046820351,53819061212,549755813888,[21,21,431,21,538,21]⟩,
  ⟨2533340287,10685282181,68719476736,[13,13,13,53,13,13]⟩,
  ⟨2533340287,20695911038,274877906944,[27,27,217,27,27,27]⟩,
  ⟨2533340287,237818454057,2199023255552,[19,19,19,1673,65,19,19]⟩,
  ⟨2533340287,20007053930,137438953472,[14,15,52,57,14,14,14]⟩,
  ⟨2147483647,36148397341,137438953472,[8,8,15,8,8]⟩,
  ⟨654739794411,654739794411,4294967296,[1,1,1,1,1]⟩,
  ⟨1266746613687,1266746613687,8589934592,[1,1,1,1,1,1]⟩,
  ⟨17959898647,56641687137,137438953472,[5,15,5,5,5]⟩,
  ⟨2046820351,2046820351,4294967296,[5,5,5,5,5,5]⟩,
  ⟨511701181,34480953062,68719476736,[269,4,4,4,4]⟩,
  ⟨205881343,1083203969,8589934592,[24,67,17,27,16,16]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid9 : StateValid aState9 :=
  verifyPolicyChunk aState9 []
    (explicitPolicy aPrices9) 0 0 (by decide +kernel)

private def aState10 : State := (35,35077927,4835703278458516698824704,[35077927,131071,151,103,43,262111])
private def aPrices10 : Array LocalPrices := #[
  ⟨90166183,2021404505,17179869184,[17,54,17,17,356,26]⟩,
  ⟨212762623,1457094691,4294967296,[6,6,27,6,14,6]⟩,
  ⟨721329463,5547022463,68719476736,[191,54,25,25,25]⟩,
  ⟨721329463,35120364372,549755813888,[32,123,32,1525]⟩,
  ⟨212762623,5415543314,34359738368,[13,13,216,108,13,13]⟩,
  ⟨2533340287,8526149493,68719476736,[17,17,54,17,17]⟩,
  ⟨68718952447,68718952447,17179869184,[1,1,1,1,1]⟩,
  ⟨5198370525183,5198370525183,34359738368,[1,1,1,1]⟩,
  ⟨68718952447,946819153477,8796093022208,[19,103,257,19,19,19]⟩,
  ⟨1967794036846,1967794036846,17179869184,[1,1,1,1]⟩,
  ⟨2533340287,17350840167,34359738368,[4,4,27,4,4,4]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid10 : StateValid aState10 :=
  verifyPolicyChunk aState10 [⟨aState7,aValid7⟩]
    (explicitPolicy aPrices10) 0 0 (by decide +kernel)

private def aState11 : State := (34,7995391,166153499473114484112975882535043072,[7995391,524287,71881,151,8191,131071,566911])
private def aPrices11 : Array LocalPrices := #[
  ⟨67108351,292455089,2147483648,[17,15,15,15,15,65,15]⟩,
  ⟨290258431,2384295333,17179869184,[15,119,54,15,15,15,15]⟩,
  ⟨4710218167,14875274561,137438953472,[19,19,58,25,19,19,19]⟩,
  ⟨4710218167,37398066539,274877906944,[15,15,49,20,15,98,15,15]⟩,
  ⟨290258431,1458233780,2147483648,[3,15,7,3,3,3,3]⟩,
  ⟨2147483647,5191206617,34359738368,[14,14,15,14,14,14,14]⟩,
  ⟨2147483647,14921812057,137438953472,[19,19,19,21,19,38,19]⟩,
  ⟨5557263871,603292781603,4398046511104,[15,15,15,15,1580,15,15]⟩,
  ⟨150726981343,150726981343,34359738368,[1,1,1,1,1,1]⟩,
  ⟨150726981343,150726981343,68719476736,[1,1,1,1,1]⟩,
  ⟨150726981343,200404846266,1099511627776,[11,15,11,11,11]⟩,
  ⟨4710218167,30884349011,137438953472,[9,9,21,12,38,17,9]⟩,
  ⟨9658432327,81945483591,1099511627776,[27,27,135,27,94,27,27,60]⟩,
  ⟨16374560767,254645603553,2199023255552,[18,119,18,18,269,18,18]⟩,
  ⟨37153079167,97488070300,1099511627776,[23,60,23,23,23,23,23]⟩,
  ⟨37153079167,416818641064,4398046511104,[22,22,22,22,237,59]⟩,
  ⟨37153079167,173547596341,1099511627776,[13,13,13,13,13,60,15]⟩,
  ⟨511705021,1478523306,4294967296,[17,6,10,6,6,6,6]⟩,
  ⟨511705021,3263636781,34359738368,[22,22,108,22,22,22,135]⟩,
  ⟨67108351,2486979604,17179869184,[14,119,513,14,14,14,135]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid11 : StateValid aState11 :=
  verifyPolicyChunk aState11 []
    (explicitPolicy aPrices11) 0 0 (by decide +kernel)

private def aState12 : State := (32,7995391,10633823966279326983230456482242756608,[7995391,2096893,524287,71881,43,103,151,4194271])
private def aPrices12 : Array LocalPrices := #[
  ⟨36803071,170440651,1073741824,[13,13,13,59,13,40,13,13]⟩,
  ⟨36803071,2228356399,34359738368,[31,31,317,1273,31,1868,31,31]⟩,
  ⟨54001663,408567909,2147483648,[11,11,11,11,19,80,11,11]⟩,
  ⟨54001663,6567185216,68719476736,[21,21,640,2546,21,21,21,129]⟩,
  ⟨54001663,14054545015,68719476736,[10,10,10,544,2546,103,10,10]⟩,
  ⟨212762623,1112895328,2147483648,[4,4,4,19,4,4,4,4]⟩,
  ⟨1266669841,5281263688,68719476736,[29,27,27,27,108,27,27,27]⟩,
  ⟨137437872127,137437872127,8589934592,[1,1,1,1,1,1,1]⟩,
  ⟨137437872127,137437872127,17179869184,[1,1,1,1,1,1,1,1]⟩,
  ⟨212762623,1410512335,17179869184,[33,25,152,25,25,25,25,25]⟩,
  ⟨2147483647,12963721302,137438953472,[36,22,60,22,25,49,22,22]⟩,
  ⟨2533046743,13080701425,68719476736,[11,11,54,30,11,11,11,11]⟩,
  ⟨2533046743,20566743141,274877906944,[27,71,27,119,27,49,99,27,27]⟩,
  ⟨54001663,210316966,2147483648,[21,21,21,80,21,21,21,21]⟩,
  ⟨54001663,403750760,2147483648,[11,17,11,11,19,80,11,11]⟩,
  ⟨212762623,351516316,4294967296,[25,25,38,25,25,25,34,25]⟩,
  ⟨212762623,663179528,4294967296,[13,13,34,13,38,13,13,13]⟩,
  ⟨54001663,357365509,4294967296,[25,34,25,35,160,25,25,25]⟩,
  ⟨36803071,285797071,4294967296,[31,40,160,31,234,31,31,34]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid12 : StateValid aState12 :=
  verifyPolicyChunk aState12 []
    (explicitPolicy aPrices12) 0 0 (by decide +kernel)

private def aState13 : State := (32,5350231,649037107316853453566312041152512,[5350231,2096893,524287,71881,61,4194271])
private def aPrices13 : Array LocalPrices := #[
  ⟨35077927,211453810,2147483648,[21,21,21,119,21,21]⟩,
  ⟨2046820351,2046820351,134217728,[1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,1073741824,[3,3,3,3,3,3]⟩,
  ⟨2147483647,2147483647,268435456,[1,1,1,1,1]⟩,
  ⟨2147483647,2147483647,2147483648,[3,3,3,3,3]⟩,
  ⟨2147483647,2147483647,536870912,[1,1,1,1,1,1]⟩,
  ⟨2046820351,2046820351,268435456,[1,1,1,1,1,1]⟩,
  ⟨36803071,519725621,4294967296,[17,17,234,17,17,17]⟩,
  ⟨1073733343,1073733343,134217728,[1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,1073741824,[3,3,3,3,3,3]⟩,
  ⟨35077927,489942588,2147483648,[9,9,117,9,9,9]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid13 : StateValid aState13 :=
  verifyPolicyChunk aState13 []
    (explicitPolicy aPrices13) 0 0 (by decide +kernel)

private def aState14 : State := (33,31981567,1329227995784915872903807060280344576,[31981567,1048447,131071,151,103,43,71881,1048573])
private def aPrices14 : Array LocalPrices := #[
  ⟨212762623,826908998,4294967296,[11,11,11,37,11,11,11,11]⟩,
  ⟨536866807,1725516101,4294967296,[17,5,5,5,5,5,5,5]⟩,
  ⟨536866807,3242053573,34359738368,[22,22,22,22,22,33,129]⟩,
  ⟨633335071,2613575578,34359738368,[27,33,27,27,108,27,27,27]⟩,
  ⟨2147477503,3719422707,34359738368,[19,19,19,19,19,33,19]⟩,
  ⟨2533340287,14696456437,137438953472,[19,19,19,19,105,19,33,19]⟩,
  ⟨2533340287,31219354682,137438953472,[9,9,33,9,105,9,9,9]⟩,
  ⟨8588877823,19516269780,274877906944,[30,29,57,29,65,29,29]⟩,
  ⟨8588877823,31715464906,274877906944,[18,18,18,65,18,30]⟩,
  ⟨8588877823,26808961734,274877906944,[21,21,21,21,48,21,65,21,21]⟩,
  ⟨9658433233,53669664284,549755813888,[60,21,114,21,21,21,21,21]⟩,
  ⟨9658433233,112589353049,1099511627776,[20,20,20,227,33,20,20,119]⟩,
  ⟨18576572407,235162706484,2199023255552,[19,19,19,33,19,19,237]⟩,
  ⟨17083776950385,17083776950385,137438953472,[1,1,1,1,1,1,1]⟩,
  ⟨594450317023,5174853111069,17592186044416,[60,7,7,7,7,7,7]⟩,
  ⟨8588877823,46146136449,137438953472,[6,6,11,33,6,6,6,6]⟩,
  ⟨2533340287,20789402045,274877906944,[30,27,65,161,57,27,27]⟩,
  ⟨8588877823,1696039048580,17592186044416,[21,1323,4097,21,382,21,21]⟩,
  ⟨2533340287,36422461646,549755813888,[31,31,129,31,419,32,31,31,31]⟩,
  ⟨8588877823,23804763026,274877906944,[30,24,24,57,24,65,24,24]⟩,
  ⟨8588877823,38763174714,549755813888,[29,29,29,129,29,29,60]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid14 : StateValid aState14 :=
  verifyPolicyChunk aState14 []
    (explicitPolicy aPrices14) 0 0 (by decide +kernel)

private def aState15 : State := (33,35077927,20282409603651670423947251286016,[35077927,1048447,131071,151,103,43,1048573])
private def aPrices15 : Array LocalPrices := #[
  ⟨212762623,627215624,2147483648,[7,7,7,19,7,7,7]⟩,
  ⟨212762623,1717714468,17179869184,[21,21,108,21,54,21,21]⟩,
  ⟨212762623,9349199302,137438953472,[513,129,1288,30,30,33,30]⟩,
  ⟨2147483647,89535980363,1099511627776,[245,257,25,924,25,25,25]⟩,
  ⟨2322071551,10267146448,137438953472,[27,27,118,27,27,33,31]⟩,
  ⟨2322071551,25838464076,274877906944,[22,62,65,22,231,22,22,22]⟩,
  ⟨8588877823,31524665324,274877906944,[18,18,25,18,18,65,62]⟩,
  ⟨13822725247,49415425694,549755813888,[23,23,42,23,38,23,23]⟩,
  ⟨13822725247,100241890285,549755813888,[11,11,12,72,11,11,11]⟩,
  ⟨21914550271,79134072204,274877906944,[7,7,25,7,7,7,7]⟩,
  ⟨21914550271,193722800306,2199023255552,[23,23,153,23,48,23,23]⟩,
  ⟨8979949183,126344479379,1099511627776,[119,245,18,18,18,18]⟩,
  ⟨18576572407,60832785482,549755813888,[19,19,19,19,19,60]⟩,
  ⟨18576572407,147992993862,1099511627776,[15,119,15,15,15,15]⟩,
  ⟨13822725247,58399719587,274877906944,[10,10,21,10,19,10,10,10]⟩,
  ⟨13822725247,120239989609,1099511627776,[19,19,19,24,144,19,19,19]⟩,
  ⟨21914550271,91257672745,1099511627776,[25,25,25,100,25,25,25,25]⟩,
  ⟨21914550271,230094570061,549755813888,[5,5,38,5,12,5,5,5]⟩,
  ⟨212762623,8583692758,137438953472,[33,129,862,431,33,33,33]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid15 : StateValid aState15 :=
  verifyPolicyChunk aState15 []
    (explicitPolicy aPrices15) 0 0 (by decide +kernel)

private def aState16 : State := (34,2096893,2535301200456458802993406410752,[2096893,524287,71881,43,61,103,151,131071])
private def aPrices16 : Array LocalPrices := #[
  ⟨7589863,284293204,8589934592,[61,1025,467,73,2149,319,61,257]⟩,
  ⟨16777183,65868184,1073741824,[33,33,68,59,129,33]⟩,
  ⟨16777183,1504296732,34359738368,[269,46,4097,1868,1025,46]⟩,
  ⟨36803071,123786595,1073741824,[18,18,33,59,18,18]⟩,
  ⟨36803071,648037545,8589934592,[27,27,467,257,27,27]⟩,
  ⟨16777183,89095751,2147483648,[49,65,80,49,117,257,49]⟩,
  ⟨36803071,106006997,2147483648,[57,41,41,117,41,80,65]⟩,
  ⟨36803071,246387745,4294967296,[57,129,160,35,234,35,35]⟩,
  ⟨36803071,1057721415,17179869184,[33,513,637,33,934,33,456]⟩,
  ⟨54001663,385405813,4294967296,[57,23,23,23,160,129,23]⟩,
  ⟨67108351,333878448,2147483648,[13,13,65,13,13,13,29]⟩,
  ⟨67108351,758724703,8589934592,[23,114,23,23,257,23,23]⟩,
  ⟨31981567,113878849,1073741824,[65,19,40,68,19,59,19,19]⟩,
  ⟨33554167,184646685,1073741824,[12,12,12,59,12,65]⟩,
  ⟨36803071,225677690,1073741824,[10,10,10,59,10,10]⟩,
  ⟨36803071,608627982,8589934592,[29,29,29,467,29,29]⟩,
  ⟨54001663,285307934,4294967296,[31,31,31,31,31,160,31]⟩,
  ⟨603651967,616686955,2147483648,[7,7,7,7,7,7,8]⟩,
  ⟨603651967,3442256700,8589934592,[5,29,5,5,5,5,5]⟩,
  ⟨54001663,715899495,1073741824,[3,3,40,3,3,3,4]⟩,
  ⟨54001663,870148690,4294967296,[10,160,10,10,10,10,15]⟩,
  ⟨108003121,2103654899,34359738368,[33,114,33,609,33,33,65]⟩,
  ⟨603651967,2444814068,34359738368,[29,65,29,29,29,114,29]⟩,
  ⟨33554167,140885183,2147483648,[31,31,31,117,31,129]⟩,
  ⟨33554167,1675485394,17179869184,[21,1025,21,934,21,21]⟩,
  ⟨33554167,2573748853,34359738368,[27,2049,27,1868,27,27]⟩,
  ⟨36803071,2083564519,17179869184,[17,17,934,25,17,17]⟩,
  ⟨1073733343,1073733343,268435456,[1,1,1,1,1,1]⟩,
  ⟨1073733343,2106977763,17179869184,[17,17,17,17,17,33]⟩,
  ⟨33554167,110438543,536870912,[10,10,10,30,10,10,33]⟩,
  ⟨33554167,261948497,2147483648,[17,129,19,17,117,17,17]⟩,
  ⟨31981567,626859450,17179869184,[55,55,934,155,1075,637,55,1025]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid16 : StateValid aState16 :=
  verifyPolicyChunk aState16 [⟨aState13,aValid13⟩,⟨aState12,aValid12⟩]
    (explicitPolicy aPrices16) 0 0 (by decide +kernel)

private def aState17 : State := (35,1048447,1267650600228229401496703205376,[1048447,131071,151,103,61,43,71881,524287])
private def aPrices17 : Array LocalPrices := #[
  ⟨4716031,38906074,268435456,[14,14,90,14,68,14,15,33]⟩,
  ⟨7589863,34102147,134217728,[9,17,8,8,34,8,8,8]⟩,
  ⟨7995391,51000981,1073741824,[43,43,269,59,129,65]⟩,
  ⟨9432061,68068107,2147483648,[456,64,80,64,117,257,129]⟩,
  ⟨67108351,1313304037,17179869184,[27,27,158,166,27,27,513,27]⟩,
  ⟨205881343,929671539,8589934592,[19,19,19,81,19,67,19,19]⟩,
  ⟨511703623,1327953200,8589934592,[33,26,13,13,13,13,13,13]⟩,
  ⟨511703623,2066582662,17179869184,[17,17,17,17,52,17,65]⟩,
  ⟨536866807,1629684663,8589934592,[11,11,11,11,11,11,33]⟩,
  ⟨536866807,3362144090,34359738368,[21,129,33,21,21,21]⟩,
  ⟨255850591,2628929484,34359738368,[27,33,27,161,27,108,27,27]⟩,
  ⟨511703623,2418374136,34359738368,[29,29,29,29,103,33,29]⟩,
  ⟨2147477503,2995682242,17179869184,[12,12,17,12,12,12]⟩,
  ⟨2147477503,6002260867,34359738368,[12,12,12,12,33,12]⟩,
  ⟨212762623,516722433,4294967296,[17,17,21,39,17,17,17,17]⟩,
  ⟨212762623,1172503176,8589934592,[33,26,15,79,15,15,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid17 : StateValid aState17 :=
  verifyPolicyChunk aState17 [⟨aState16,aValid16⟩,⟨aState15,aValid15⟩,⟨aState14,aValid14⟩]
    (explicitPolicy aPrices17) 0 0 (by decide +kernel)

private def aState18 : State := (36,262111,604462909807314587353088,[262111,71881,43,61,103,151,131071])
private def aPrices18 : Array LocalPrices := #[
  ⟨90166183,331491251,2147483648,[34,13,14,17,13,13,13]⟩,
  ⟨90166183,19715378455,137438953472,[14,393,42,14,2874,14,176]⟩,
  ⟨536866807,1554700424,17179869184,[65,23,23,23,23,23,23]⟩,
  ⟨2147483647,10029538429,34359738368,[7,7,13,7,7,7]⟩,
  ⟨5557263871,10173416451,34359738368,[7,7,8,7,7,7]⟩,
  ⟨5557263871,25082011695,137438953472,[11,11,50,11,11,11,11]⟩,
  ⟨5557263871,17765927364,137438953472,[16,32,16,19,16,16]⟩,
  ⟨9658433233,51851218339,274877906944,[11,11,33,25,11,11,11]⟩,
  ⟨26352811207,65955335529,549755813888,[17,17,42,17,17,17]⟩,
  ⟨536866807,2793196175,34359738368,[25,25,25,25,25,129]⟩,
  ⟨633335071,2355388925,17179869184,[15,15,15,15,54,15,15]⟩,
  ⟨2147483647,3217506654,17179869184,[11,11,11,11,11,11]⟩,
  ⟨90166183,993764897,8589934592,[18,59,18,18,180,18,18]⟩,
  ⟨212762623,849293562,8589934592,[33,21,21,68,21,21,21]⟩,
  ⟨536866807,1230517536,4294967296,[12,7,7,7,7,17]⟩,
  ⟨90166183,977819550,8589934592,[33,18,76,18,180,18,18]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid18 : StateValid aState18 :=
  verifyPolicyChunk aState18 [⟨aState10,aValid10⟩,⟨aState9,aValid9⟩,⟨aState8,aValid8⟩]
    (explicitPolicy aPrices18) 0 0 (by decide +kernel)

private def aState19 : State := (36,294751,604462909807314587353088,[294751,71881,43,103,8191,131071])
private def aPrices19 : Array LocalPrices := #[
  ⟨6749383,60198105,268435456,[9,15,9,68,12,9]⟩,
  ⟨72555877,383570589,4294967296,[23,23,115,23,23,23]⟩,
  ⟨72555877,933050117,8589934592,[33,19,234,19,19,19]⟩,
  ⟨67108351,3140403790,17179869184,[11,11,11,513,11]⟩,
  ⟨2147483647,2147483647,536870912,[1,1,1,1,1]⟩,
  ⟨2147483647,7427555937,68719476736,[19,19,19,19,19]⟩,
  ⟨806183715566,806183715566,8589934592,[1,1,1,1,1]⟩,
  ⟨1839929532129,1839929532129,17179869184,[1,1,1,1,1,1]⟩,
  ⟨67108351,1668003559,17179869184,[21,21,21,21,513,21]⟩,
  ⟨72555877,46326634876,274877906944,[12,7318,12,249,12,12]⟩,
  ⟨2147483647,2147483647,2147483648,[3,3,3,3,3]⟩,
  ⟨2147205121,2147205121,2147483648,[3,3,3,3,3,3]⟩,
  ⟨290223511,1788802120,17179869184,[65,20,104,20,20,20]⟩,
  ⟨2147483647,7252368695,17179869184,[5,5,5,5]⟩,
  ⟨917380198119,917380198119,8589934592,[1,1,1,1]⟩,
  ⟨3310666042254,3310666042254,34359738368,[1,1,1,1,1]⟩,
  ⟨33554167,110588388,2147483648,[129,95,80,39,117,39]⟩,
  ⟨53995063,167565797,1073741824,[40,15,13,13,13]⟩,
  ⟨53995063,451256988,8589934592,[39,39,39,114,319]⟩,
  ⟨53995063,554526572,4294967296,[16,16,16,57,160]⟩,
  ⟨150912511,391075896,2147483648,[11,11,29,11,11]⟩,
  ⟨150912511,2150438259,8589934592,[8,17,8,114,8]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid19 : StateValid aState19 :=
  verifyPolicyChunk aState19 []
    (explicitPolicy aPrices19) 0 0 (by decide +kernel)

private def aState20 : State := (36,499711,154742504910672534362390528,[499711,71881,43,103,151,8191,131071])
private def aPrices20 : Array LocalPrices := #[
  ⟨4194271,10958761,134217728,[25,25,25,45,25,25,65]⟩,
  ⟨63963007,200135360,1073741824,[11,33,11,11,11,34]⟩,
  ⟨63963007,573681596,4294967296,[15,135,15,15,129,30]⟩,
  ⟨5350231,23650713,134217728,[12,12,45,12,12,12,12]⟩,
  ⟨36803071,36803071,268435456,[15,15,15,15,15,15,15]⟩,
  ⟨36803071,47608670,536870912,[23,23,30,23,23]⟩,
  ⟨33554167,569126162,17179869184,[1025,155,637,61,934,538,61]⟩,
  ⟨2147483647,2147483647,536870912,[1,1,1,1,1]⟩,
  ⟨2046816223,98165935634,1099511627776,[1075,23,23,23,23]⟩,
  ⟨5350231,42492596,536870912,[33,26,30,181,26,26,26]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid20 : StateValid aState20 :=
  verifyPolicyChunk aState20 []
    (explicitPolicy aPrices20) 0 0 (by decide +kernel)

private def aState21 : State := (37,210943,295147905179352825856,[210943,8191,151,61,43,71881])
private def aPrices21 : Array LocalPrices := #[
  ⟨1048447,2407235,8388608,[7,17,7,7,7,7]⟩,
  ⟨4716031,4716031,33554432,[15,15,15,15,15,15]⟩,
  ⟨4716031,15525556,67108864,[9,9,12,17,9,9]⟩,
  ⟨36803071,36803071,8388608,[1,1,1,1,1,1]⟩,
  ⟨4716031,19242354,67108864,[9,7,12,17,7,7,7]⟩,
  ⟨72564391,233400381,2147483648,[19,19,19,59,19,19,19]⟩,
  ⟨72564391,313524963,2147483648,[14,15,14,45,14,14]⟩,
  ⟨72564391,756242151,2147483648,[6,6,6,59,6,6]⟩,
  ⟨72564391,367112683,2147483648,[12,15,12,12,45,12,12]⟩,
  ⟨72564391,421324387,4294967296,[21,29,21,90,21,21,21]⟩,
  ⟨90166183,2682264854,17179869184,[13,17,25,357,13,13,13]⟩,
  ⟨1266520351,1266520351,536870912,[1,1,1,1,1,1]⟩,
  ⟨1048447,5095353,67108864,[27,27,27,129,27]⟩,
  ⟨16777183,16777183,4194304,[1,1,1,1,1,1]⟩,
  ⟨36803071,36803071,8388608,[1,1,1,1,1,1]⟩,
  ⟨16777183,16777183,67108864,[9,9,9,9,9,9]⟩,
  ⟨16777183,35735524,536870912,[31,65,31,31,31,31]⟩,
  ⟨1048447,4095108,33554432,[17,17,17,17,65,17]⟩,
  ⟨1048573,16181115,134217728,[257,17,17,17,17,17,17]⟩,
  ⟨2096893,14702600,134217728,[129,19,19,19,19,19,19]⟩,
  ⟨36803071,36803071,8388608,[1,1,1,1,1,1,1]⟩,
  ⟨36803071,36803071,16777216,[1,1,1,1,1,1,1]⟩,
  ⟨1048447,18205243,134217728,[257,15,15,56,15,257,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid21 : StateValid aState21 :=
  verifyPolicyChunk aState21 [⟨aState5,aValid5⟩]
    (explicitPolicy aPrices21) 0 0 (by decide +kernel)

private def aState22 : State := (37,131071,18889465931478580854784,[131071,8191,151,103,61,43,71881])
private def aPrices22 : Array LocalPrices := #[
  ⟨1048447,8488634,134217728,[65,257,45,32,34,32,32]⟩,
  ⟨4194271,7878221,134217728,[35,35,57,35,35,65]⟩,
  ⟨4194271,29575464,536870912,[37,257,94,135,37,37]⟩,
  ⟨4716031,50877508,536870912,[22,22,30,227,22,22]⟩,
  ⟨7995391,113920873,1073741824,[65,19,269,59,19,19]⟩,
  ⟨33554167,64726390,536870912,[17,17,17,30,33]⟩,
  ⟨36803071,177145766,2147483648,[57,25,117,25,25]⟩,
  ⟨150912967,169036922,1073741824,[15,13,13,13,13]⟩,
  ⟨150912967,330431807,2147483648,[13,13,15,13,29]⟩,
  ⟨150912967,374166501,2147483648,[12,12,15,12,29]⟩,
  ⟨290258431,1815848261,17179869184,[19,19,19,119,33]⟩,
  ⟨1073733343,2193255289,8589934592,[8,17,8,8,8]⟩,
  ⟨1073733343,11191127729,137438953472,[25,25,25,257,25]⟩,
  ⟨75456487,143740931,1073741824,[15,15,15,15,29]⟩,
  ⟨75456487,242984925,1073741824,[9,29,9,9,9]⟩,
  ⟨4194271,210801415,4294967296,[41,234,1265,41,41,2049]⟩,
  ⟨4194271,12630839,134217728,[22,22,22,42,35,22,22,65]⟩,
  ⟨4716031,35443377,536870912,[31,31,31,94,137,135,31,31]⟩,
  ⟨5350231,939066430,17179869184,[1025,934,740,4298,5660,37,37,37]⟩,
  ⟨9432061,40438923,536870912,[114,27,27,27,27,30,33]⟩,
  ⟨9432061,126505144,2147483648,[80,129,117,34,34,456]⟩,
  ⟨31981567,170840935,2147483648,[26,65,26,26,135,117,26]⟩,
  ⟨35077927,264580386,4294967296,[33,234,95,33,33,129,33]⟩,
  ⟨36803071,524129437,8589934592,[33,60,257,33,33,467,33]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid22 : StateValid aState22 :=
  verifyPolicyChunk aState22 [⟨aState18,aValid18⟩,⟨aState19,aValid19⟩,⟨aState20,aValid20⟩,⟨aState11,aValid11⟩,⟨aState17,aValid17⟩]
    (explicitPolicy aPrices22) 0 0 (by decide +kernel)

private def aState23 : State := (37,262111,4611686018427387904,[262111,151,103,61,43,71881])
private def aPrices23 : Array LocalPrices := #[
  ⟨566911,2797767,4194304,[3,3,15,3,3,3]⟩,
  ⟨566911,5364254,33554432,[13,13,118,14,13,13]⟩,
  ⟨1048573,7190037,67108864,[129,23,19,19,19,19,19]⟩,
  ⟨4716031,6915923,33554432,[10,10,10,15,10,10]⟩,
  ⟨4716031,13071472,134217728,[21,24,34,21,21,21]⟩,
  ⟨36803071,36803071,2097152,[1,1,1,1,1]⟩,
  ⟨36803071,36803071,2097152,[1,1,1,1,1]⟩,
  ⟨16777183,16777183,67108864,[9,9,9,9,9,9]⟩,
  ⟨1048573,14434537,134217728,[257,19,19,19,19,19]⟩,
  ⟨566911,5585698,67108864,[25,25,235,25,25,25]⟩,
  ⟨5350231,5350231,2097152,[1,1,1,1,1,1]⟩,
  ⟨36803071,36803071,4194304,[1,1,1,1,1]⟩,
  ⟨5350231,8975077,67108864,[15,15,15,23,15,15,15]⟩,
  ⟨5350231,23673988,134217728,[12,12,45,12,12,12,12]⟩,
  ⟨36803071,572635582,8589934592,[60,31,31,467,269,31]⟩,
  ⟨63963007,1090553594,4294967296,[8,135,8,8,8,30]⟩,
  ⟨150912721,55975491743,274877906944,[10,1895,10,3640,10,10]⟩,
  ⟨2046816223,2447358560,34359738368,[34,29,29,29,29,29]⟩,
  ⟨2046816223,8785274107,17179869184,[4,4,4,4,4,17]⟩,
  ⟨1048573,7636167,33554432,[65,9,11,9,9,9,9]⟩,
  ⟨16777183,16777183,4194304,[1,1,1,1,1,1]⟩,
  ⟨36803071,36803071,8388608,[1,1,1,1,1,1]⟩,
  ⟨1048573,3565916,33554432,[65,19,19,19,19,19,19]⟩,
  ⟨1048573,5540296,67108864,[25,25,25,25,25,129]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid23 : StateValid aState23 :=
  verifyPolicyChunk aState23 [⟨aState6,aValid6⟩]
    (explicitPolicy aPrices23) 0 0 (by decide +kernel)

private def aState24 : State := (29,67108351,5575186299632655785383929568162090376495104,[67108351,4636663,294751,210943,43,127,524221,16777183])
private def aPrices24 : Array LocalPrices := #[
  ⟨593492863,5800431513,8589934592,[3,29,3,3,3,8,3,3]⟩,
  ⟨593492863,33044382378,274877906944,[17,17,130,130,17,17,17,927]⟩,
  ⟨4261412863,23136530640,137438953472,[15,12,12,65,43,12,12,12]⟩,
  ⟨6380048287,22289900808,274877906944,[25,25,81,25,25,25,29]⟩,
  ⟨6380048287,1091067749031,17592186044416,[33,1822,33,5501,33,33,33,33]⟩,
  ⟨6380048287,30180817318,274877906944,[19,19,81,19,19,19,19,19,29]⟩,
  ⟨6380048287,60296475174,549755813888,[19,57,19,19,172,19,19,19,19]⟩,
  ⟨2130434143,4890812911,68719476736,[29,29,33,33,29,29,29]⟩,
  ⟨2130434143,25390482043,137438953472,[11,11,11,129,11,11,30]⟩,
  ⟨2130434143,44133883664,549755813888,[25,25,25,513,25,25,119]⟩,
  ⟨4261412863,35551812006,137438953472,[8,30,8,8,65,8,8]⟩,
  ⟨9288242143,34587584783,17179869184,[1,1,1,1,4,1]⟩,
  ⟨11692837693570,11692837693570,137438953472,[1,1,1,1,1,1,1]⟩,
  ⟨9288242143,46650409119,68719476736,[3,3,3,3,3,3,15,3]⟩,
  ⟨9288242143,167080227349,2199023255552,[27,27,474,27,27,27,27,27]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid24 : StateValid aState24 :=
  verifyPolicyChunk aState24 []
    (explicitPolicy aPrices24) 0 0 (by decide +kernel)

private def aState25 : State := (31,4636663,340282366920938463463374607431768211456,[4636663,524287,294751,210943,43,127,131071,524221])
private def aPrices25 : Array LocalPrices := #[
  ⟨67108351,1716284964,34359738368,[116,41,456,943,41,41,1025,41]⟩,
  ⟨290257567,1205865900,8589934592,[15,15,15,15,59,15,15,29]⟩,
  ⟨593492863,3487455348,8589934592,[8,29,5,8,5,5,5]⟩,
  ⟨2322060511,9914212945,34359738368,[7,7,7,7,17,7,30]⟩,
  ⟨2322060511,9914717427,34359738368,[7,30,7,7,7,7]⟩,
  ⟨2322060511,19879428788,68719476736,[7,8,7,7,7,60,7]⟩,
  ⟨4261412863,53544007270,549755813888,[21,30,259,21,21,21,57]⟩,
  ⟨8522760703,287830293305,4398046511104,[31,456,31,33,1029,31,31]⟩,
  ⟨19316801407,794910075627,17592186044416,[45,45,513,129,45,1822,45]⟩,
  ⟨19316801407,48344629439,549755813888,[23,57,23,23,30,23]⟩,
  ⟨19316801407,68539812623,549755813888,[17,57,17,17,17,17,30,17]⟩,
  ⟨19316801407,140608787076,274877906944,[4,4,15,4,4,29,4]⟩,
  ⟨37152968191,359789406548,4398046511104,[25,25,237,129,33,25,25,25]⟩,
  ⟨68718952447,382827518656,4398046511104,[23,23,23,33,129,23,23,23]⟩,
  ⟨68718952447,1891935738081,17592186044416,[19,19,19,513,129,19,19,19]⟩,
  ⟨2322060511,19877569756,137438953472,[14,119,14,65,14,14,14,15]⟩,
  ⟨290257567,2824995323,34359738368,[25,116,222,25,32,25,25,25]⟩,
  ⟨72564391,1747579134,4294967296,[5,5,118,5,57,5,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid25 : StateValid aState25 :=
  verifyPolicyChunk aState25 [⟨aState24,aValid24⟩]
    (explicitPolicy aPrices25) 0 0 (by decide +kernel)

private def aState26 : State := (32,579583,42535295865117307932921825928971026432,[579583,524221,131071,127,43,210943,294751,524287])
private def aPrices26 : Array LocalPrices := #[
  ⟨16777183,130837563,1073741824,[17,17,64,17,30,17,17,129]⟩,
  ⟨72564391,821301997,4294967296,[11,11,57,118,11,11,11,11]⟩,
  ⟨150912511,2132490695,34359738368,[65,58,33,33,235,33,456,33]⟩,
  ⟨1073733343,1073733343,8589934592,[17,17,17,17,17,17,17]⟩,
  ⟨1073733343,2448036789,34359738368,[29,65,58,29,29,29,30]⟩,
  ⟨91608668191,108451486866,1099511627776,[21,21,21,21,24,21,21,21]⟩,
  ⟨22368253,132324410,2147483648,[193,33,33,33,65,33,33]⟩,
  ⟨22368253,1060366284,17179869184,[33,33,33,513,33,228,1537]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid26 : StateValid aState26 :=
  verifyPolicyChunk aState26 [⟨aState25,aValid25⟩]
    (explicitPolicy aPrices26) 0 0 (by decide +kernel)

private def aState27 : State := (33,524287,20769187434139310514121985316880384,[524287,294751,210943,43,127,283,131071,524221])
private def aPrices27 : Array LocalPrices := #[
  ⟨2358007,105884232,2147483648,[257,1822,41,70,315,620,1025,41]⟩,
  ⟨4194271,100246164,1073741824,[22,22,513,310,158,35,22,22]⟩,
  ⟨6230527,49926780,268435456,[11,11,86,11,11,11,11,11]⟩,
  ⟨6230527,417479465,4294967296,[21,21,21,255,614,21,765,21]⟩,
  ⟨67108351,67108351,67108864,[3,3,3,3,3,3,3]⟩,
  ⟨67108351,74521464,536870912,[15,15,15,17,15,15,15]⟩,
  ⟨11184127,69686668,536870912,[33,16,16,16,54,43,16,16]⟩,
  ⟨33554167,114606712,1073741824,[19,19,30,19,19,19,65]⟩,
  ⟨33554167,74244832,536870912,[15,15,15,15,15,15,33]⟩,
  ⟨24922111,237200018,4294967296,[37,37,319,37,37,37,37,257]⟩,
  ⟨33554167,317820800,1073741824,[7,65,7,7,7,7,7]⟩,
  ⟨2147477503,2147477503,134217728,[1,1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨2130434143,2130434143,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨2130434143,7289766414,68719476736,[19,19,19,64,19,65,44]⟩,
  ⟨2130434143,21805011419,549755813888,[51,345,513,259,259,51,51]⟩,
  ⟨16777183,30507153,134217728,[13,9,9,9,9,9,17]⟩,
  ⟨16777183,113111143,1073741824,[65,129,19,19,19,19,97]⟩,
  ⟨22368223,259297371,2147483648,[17,17,17,17,65,17,193]⟩,
  ⟨67108351,176551474,2147483648,[25,25,25,65,25,25,25]⟩,
  ⟨67108351,411960490,4294967296,[21,21,21,21,129,21,21]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid27 : StateValid aState27 :=
  verifyPolicyChunk aState27 [⟨aState26,aValid26⟩]
    (explicitPolicy aPrices27) 0 0 (by decide +kernel)

private def aState28 : State := (33,579583,21267647932558653966460912964485513216,[579583,294751,210943,43,127,131071,262111,524287])
private def aPrices28 : Array LocalPrices := #[
  ⟨2358007,76536104,2147483648,[927,1822,57,376,57,1025,57,257]⟩,
  ⟨4636663,93437144,1073741824,[97,129,23,33,23,23,464]⟩,
  ⟨16777183,35775077,536870912,[33,31,31,31,31,65,49]⟩,
  ⟨16777183,224187965,4294967296,[39,385,513,39,39,57,257]⟩,
  ⟨16777183,85815248,1073741824,[26,26,26,33,26,129,97]⟩,
  ⟨22368223,953232426,17179869184,[37,1537,37,37,513,37,37]⟩,
  ⟨67108351,285351942,4294967296,[31,31,31,129,31,31,31]⟩,
  ⟨1186985983,1186985983,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨536866807,928582641,8589934592,[33,19,19,19,19,19,19]⟩,
  ⟨22368223,2049389157,17179869184,[58,1537,17,17,513,17,17]⟩,
  ⟨67108351,308477850,1073741824,[7,7,7,33,7,7,7]⟩,
  ⟨593492863,593492863,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨536866807,1483917333,8589934592,[33,12,12,12,12,29,12]⟩,
  ⟨33554167,272067870,536870912,[33,4,4,4,4,4,4]⟩,
  ⟨1186985983,1186985983,134217728,[1,1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨1186985983,1186985983,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨1186985983,2539274354,8589934592,[7,7,7,7,15,7,7]⟩,
  ⟨1073733343,1073733343,1073741824,[3,3,3,3,3,3,3]⟩,
  ⟨4194271,71067505,1073741824,[31,31,513,165,31,31,31,464]⟩,
  ⟨4716013,58272898,536870912,[228,19,19,80,19,19,19,19]⟩,
  ⟨11184127,34738843,67108864,[4,4,4,4,11,4,4,4]⟩,
  ⟨11184127,63620146,536870912,[17,17,80,17,17,17,17,17]⟩,
  ⟨11184127,36689834,268435456,[17,15,15,41,15,15,15,15]⟩,
  ⟨11184127,106246935,1073741824,[21,21,21,192,21,21,21,65]⟩,
  ⟨33554167,187270069,2147483648,[23,129,23,23,23,59,23,23]⟩,
  ⟨33554167,3606161018,68719476736,[39,232,39,39,65,4097,39]⟩,
  ⟨593492863,600864607,4294967296,[15,15,15,15,15,15,15]⟩,
  ⟨11184127,103123145,1073741824,[21,21,21,192,21,21,21,65]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid28 : StateValid aState28 :=
  verifyPolicyChunk aState28 []
    (explicitPolicy aPrices28) 0 0 (by decide +kernel)

private def aState29 : State := (34,524221,10141204801825835211973625643008,[524221,131071,283,127,43,151,210943,499711])
private def aPrices29 : Array LocalPrices := #[
  ⟨699007,7553474,33554432,[9,17,12,96,9,9,9,9]⟩,
  ⟨4194271,5139261,67108864,[29,27,27,27,27,27,33,27]⟩,
  ⟨4194271,9297576,67108864,[15,15,33,15,15,15,29]⟩,
  ⟨1048573,24370760,536870912,[1025,45,45,45,45,79,155,257,45]⟩,
  ⟨4194271,12071516,134217728,[23,23,65,49,23,23,23,23]⟩,
  ⟨4194271,298513755,4294967296,[29,135,29,1563,29,2049,29,385]⟩,
  ⟨4194271,23043831,268435456,[116,24,129,42,24,24,24,24,33]⟩,
  ⟨22368223,108819370,536870912,[49,10,17,10,10,17,10,10]⟩,
  ⟨22368223,263340771,4294967296,[33,33,33,129,33,33,135,385]⟩,
  ⟨150912721,3685533032,34359738368,[19,58,19,455,19,19,19,19]⟩,
  ⟨1266669841,11006438311,68719476736,[68,13,13,13,108,13,13,13]⟩,
  ⟨1266669841,37129395544,274877906944,[15,423,15,15,15,15,15,269]⟩,
  ⟨150912721,548880086,1073741824,[4,4,4,15,4,4,4,4]⟩,
  ⟨150912721,1797903229,17179869184,[65,20,20,227,20,20,20,58]⟩,
  ⟨127926013,3358864027,34359738368,[538,21,21,21,107,21,21,116]⟩,
  ⟨536866807,3241117348,17179869184,[65,58,11,11,11,11,11,17]⟩,
  ⟨593492863,221425136280,1099511627776,[135,10,10,10,45,10,3706,10]⟩,
  ⟨2147483647,9466007589,68719476736,[15,22,15,15,15,15,15,15]⟩,
  ⟨2147483647,177339487344,2199023255552,[25,269,25,25,25,93,25,25]⟩,
  ⟨4636663,307711935,4294967296,[28,135,28,28,639,131,129,28,1853]⟩,
  ⟨11184127,55971559,268435456,[17,10,10,41,10,10,10,10,10]⟩,
  ⟨33554167,83950855,536870912,[13,13,17,13,13,13,13,13,33]⟩,
  ⟨33554167,137532501,536870912,[8,33,8,8,8,17,8,8]⟩,
  ⟨33554167,251194382,4294967296,[35,35,35,135,35,35,35,257]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid29 : StateValid aState29 :=
  verifyPolicyChunk aState29 []
    (explicitPolicy aPrices29) 0 0 (by decide +kernel)

private def aState30 : State := (35,341863,4951760157141521099596496896,[341863,210943,61,43,127,131071,262111])
private def aPrices30 : Array LocalPrices := #[
  ⟨699007,3996783,33554432,[17,17,17,96,17,17,17]⟩,
  ⟨699007,14236449,134217728,[19,19,65,382,19,19,19]⟩,
  ⟨4194271,7196916,67108864,[19,19,19,19,19,33,19]⟩,
  ⟨4194271,23953247,268435456,[25,23,129,23,23,23]⟩,
  ⟨11184127,63536366,536870912,[65,17,17,82,17,17,17,17]⟩,
  ⟨16777183,2384806259,68719476736,[4097,58,65,790,1105,58,2149,8193]⟩,
  ⟨33554167,166934336,1073741824,[13,13,34,13,13,13,65]⟩,
  ⟨33554167,522388849,4294967296,[17,257,17,17,17,135,17]⟩,
  ⟨33554167,1952868823,8589934592,[9,513,9,9,9,269,9]⟩,
  ⟨63963007,561648341,4294967296,[16,135,16,16,16,16,16]⟩,
  ⟨1073733343,1073733343,1073741824,[3,3,3,3,3,3,3]⟩,
  ⟨1073733343,1489132915,8589934592,[12,12,12,12,12,12,17]⟩,
  ⟨1073733343,9782918795,137438953472,[29,257,29,29,29,29,29]⟩,
  ⟨4194271,8303095,67108864,[17,17,17,17,17,33,17,17]⟩,
  ⟨4194271,17010036,67108864,[8,8,8,33,11,8,8,8]⟩,
  ⟨4194271,35341704,536870912,[49,31,31,257,31,31,65]⟩,
  ⟨2147477503,2147477503,2147483648,[3,3,3,3,3,3,3]⟩,
  ⟨699007,14417519,134217728,[19,65,382,19,34,19,19]⟩,
  ⟨2664967,9582862,134217728,[29,29,29,77,29,29,65,29]⟩,
  ⟨2664967,39173602,268435456,[14,14,129,128,14,68,14,14]⟩,
  ⟨4194271,75957148,2147483648,[193,57,1025,538,57,57,257]⟩,
  ⟨31981567,1320373847,17179869184,[27,27,27,1075,513,27,27]⟩,
  ⟨67108351,445734001,2147483648,[10,10,65,10,10,10,10]⟩,
  ⟨2147477503,2147477503,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨536866807,1256138860,4294967296,[17,7,7,7,7,7,7]⟩,
  ⟨1048573,7733451,134217728,[257,35,65,65,35,35,35,35]⟩,
  ⟨1048573,75748741,2147483648,[193,57,57,538,1025,57,4097]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid30 : StateValid aState30 :=
  verifyPolicyChunk aState30 []
    (explicitPolicy aPrices30) 0 0 (by decide +kernel)

private def aState31 : State := (35,294751,19807040628566084398385987584,[294751,210943,43,127,283,131071,262111])
private def aPrices31 : Array LocalPrices := #[
  ⟨699007,4935563,67108864,[57,28,28,172,28,33,28]⟩,
  ⟨2358007,4232147,16777216,[8,8,9,8,8,8,15]⟩,
  ⟨2358007,8041154,67108864,[17,57,17,33,17,29]⟩,
  ⟨2358007,4487157,33554432,[15,17,15,15,15,15,29]⟩,
  ⟨2358007,31443962,536870912,[232,456,35,94,35,257,35]⟩,
  ⟨4636663,39170575,134217728,[13,7,7,7,7,58]⟩,
  ⟨22368223,26212825,268435456,[21,21,21,21,21,25]⟩,
  ⟨22368223,56054735,536870912,[20,49,20,20,20,33]⟩,
  ⟨22368223,44916822,134217728,[6,6,6,6,6,13]⟩,
  ⟨22368223,779376958,17179869184,[45,1537,45,513,45,45]⟩,
  ⟨22368223,1631502949,34359738368,[116,3073,43,1025,43,43]⟩,
  ⟨33554167,227890986,2147483648,[129,19,19,19,19,19]⟩,
  ⟨1186985983,1186985983,134217728,[1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,268435456,[1,1,1,1,1,1]⟩,
  ⟨2358007,8144807,67108864,[17,57,17,17,33,17]⟩,
  ⟨1048573,61384266,1073741824,[2049,35,513,310,158,35,35,911]⟩,
  ⟨2358007,9952727,67108864,[14,57,14,14,33,14,14]⟩,
  ⟨2358007,140419405,2147483648,[31,31,1025,31,31,1822,193]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid31 : StateValid aState31 :=
  verifyPolicyChunk aState31 [⟨aState27,aValid27⟩,⟨aState28,aValid28⟩]
    (explicitPolicy aPrices31) 0 0 (by decide +kernel)

private def aState32 : State := (36,262111,618970019642690137449562112,[262111,131071,283,127,43,61,151,210943])
private def aPrices32 : Array LocalPrices := #[
  ⟨579583,4897286,16777216,[7,9,58,48,7,7,7,7]⟩,
  ⟨699007,3560672,8388608,[5,5,5,5,5,24,5,5]⟩,
  ⟨699007,7127128,67108864,[29,33,191,19,28,19,19,19]⟩,
  ⟨1048573,5563120,67108864,[129,33,25,25,25,37,25,25,25]⟩,
  ⟨2664967,6250583,33554432,[15,11,11,11,20,11,11,17,11]⟩,
  ⟨4194271,12557876,67108864,[11,11,33,29,11,11,11,29]⟩,
  ⟨4636663,26524163,268435456,[21,116,21,21,47,68,21,25]⟩,
  ⟨4636663,299251877,4294967296,[257,385,1814,29,29,29,1853,29]⟩,
  ⟨2664967,10619397,67108864,[13,33,21,13,29,13,13,13,29]⟩,
  ⟨1048573,15853753,134217728,[17,17,17,17,74,49,65,257]⟩,
  ⟨579583,5217779,33554432,[13,13,13,13,116,17,13]⟩,
  ⟨4194271,4194271,33554432,[17,17,17,17,17,17]⟩,
  ⟨4194271,12408201,67108864,[11,11,11,11,33,11]⟩,
  ⟨4194271,14660499,134217728,[19,19,19,19,65,19,19]⟩,
  ⟨33292033,34250406,16777216,[1,1,1,1,1,1,1]⟩,
  ⟨33554167,82562502,1073741824,[65,27,27,27,27,27,27]⟩,
  ⟨579583,82538880,1073741824,[27,513,3706,27,27,27,27]⟩,
  ⟨4194271,8642002,67108864,[16,16,16,16,16,25,33,16]⟩,
  ⟨4194271,24039277,268435456,[23,23,129,116,23,23,23,23]⟩,
  ⟨4636663,153478079,536870912,[232,7,30,7,7,7,7,65]⟩,
  ⟨16777183,46990715,536870912,[33,65,23,23,23,23,23,23]⟩,
  ⟨16777183,186581693,2147483648,[24,24,24,24,24,24,257,129]⟩,
  ⟨1048573,7734053,134217728,[257,35,65,58,35,35,35,35]⟩,
  ⟨4194271,8074759,67108864,[29,17,17,17,17,33,17,17]⟩,
  ⟨4194271,18248706,134217728,[15,15,65,15,15,15,15,58]⟩,
  ⟨579583,64410725,536870912,[17,17,17,1530,17,1853,257,17]⟩,
  ⟨1048573,5426010,67108864,[129,25,33,25,25,25,25,25,25]⟩,
  ⟨1048573,23696530,268435456,[116,23,23,23,47,23,129,23,513]⟩,
  ⟨4194271,10985945,134217728,[25,25,25,65,25,25,25,58]⟩,
  ⟨4194271,60900776,536870912,[18,232,18,18,18,257,18,49]⟩,
  ⟨1048573,10745161,134217728,[25,25,25,49,25,65,25,257]⟩,
  ⟨699007,8949749,67108864,[129,15,15,37,15,191,24,33,15]⟩,
  ⟨1048573,4965537,33554432,[15,14,17,14,14,14,14,14,65]⟩,
  ⟨1048573,9023447,67108864,[15,129,15,15,17,33,15,29]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid32 : StateValid aState32 :=
  verifyPolicyChunk aState32 [⟨aState30,aValid30⟩,⟨aState31,aValid31⟩,⟨aState29,aValid29⟩]
    (explicitPolicy aPrices32) 0 0 (by decide +kernel)

private def aState33 : State := (36,294751,9671406556917033397649408,[294751,131071,283,127,43,103,262111])
private def aPrices33 : Array LocalPrices := #[
  ⟨566911,3429852,16777216,[15,10,58,10,59,10,10]⟩,
  ⟨566911,58554605,2147483648,[74,1469,6109,74,7411,1025,1822]⟩,
  ⟨1048573,3446765,16777216,[33,15,10,10,10,10,10,10]⟩,
  ⟨1048573,6996559,134217728,[58,39,39,39,39,65,114,257]⟩,
  ⟨2358007,5167267,33554432,[13,13,29,17,13,13,15]⟩,
  ⟨2358007,10661511,67108864,[13,29,13,13,33,57,13]⟩,
  ⟨1048573,4724240,67108864,[29,29,36,29,33,57,129]⟩,
  ⟨1048573,5543619,67108864,[25,25,29,25,33,57,129]⟩,
  ⟨2358007,6302527,67108864,[29,22,57,33,22,22,22]⟩,
  ⟨2358007,17245100,134217728,[16,16,16,16,65,114,58]⟩,
  ⟨699007,3478737,33554432,[65,20,20,20,86,20,20,29]⟩,
  ⟨1048573,2815569,16777216,[12,15,12,12,12,12,33]⟩,
  ⟨1048573,4906816,67108864,[29,129,28,28,33,57,28]⟩,
  ⟨699007,32889855,536870912,[232,456,257,1530,33,33,33,1025]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid33 : StateValid aState33 :=
  verifyPolicyChunk aState33 []
    (explicitPolicy aPrices33) 0 0 (by decide +kernel)

private def aState34 : State := (37,210943,19342813113834066795298816,[210943,8191,151,61,43,127,283,131071])
private def aPrices34 : Array LocalPrices := #[
  ⟨579583,2410720,8388608,[7,17,7,7,24,7,29,7]⟩,
  ⟨699007,2253775,16777216,[15,15,15,43,15,33,15]⟩,
  ⟨699007,4111929,67108864,[33,33,129,191,33,33,57]⟩,
  ⟨1048447,3792250,33554432,[65,18,65,18,18,18,18,29]⟩,
  ⟨1048447,6332409,134217728,[43,114,65,43,257,43,257]⟩,
  ⟨1048447,33277955,1073741824,[464,911,513,174,65,2049,65,2049]⟩,
  ⟨1048573,8317673,134217728,[33,257,33,33,65,114,58]⟩,
  ⟨2096893,8039128,67108864,[65,29,57,33,17,17,17]⟩,
  ⟨2358007,10334693,67108864,[13,13,13,33,57,29,13]⟩,
  ⟨2358007,22504297,134217728,[12,58,114,65,12,13,12]⟩,
  ⟨699007,2170994,8388608,[8,8,24,8,8,17,8]⟩,
  ⟨699007,3472362,16777216,[10,10,33,48,10,10,10]⟩,
  ⟨1048447,6088262,134217728,[257,45,65,45,45,257,45,45]⟩,
  ⟨1048447,26484340,536870912,[49,41,41,1025,257,41,1025]⟩,
  ⟨699007,10891944,268435456,[513,50,513,68,765,50,129,50]⟩,
  ⟨579583,2482337,8388608,[7,7,29,7,7,17,7]⟩,
  ⟨1048447,2233036,33554432,[31,31,65,31,31,31]⟩,
  ⟨1048447,10850019,134217728,[257,25,65,25,257,25,25]⟩,
  ⟨579583,65803371,1073741824,[2049,33,2049,33,33,3706,513,33]⟩,
  ⟨579583,4156933,67108864,[33,33,232,191,33,33,129,33]⟩,
  ⟨699007,5178172,33554432,[65,13,65,13,13,86,13,17,13]⟩,
  ⟨1048447,4431666,67108864,[31,31,33,31,31,31,129,31,129]⟩,
  ⟨1048447,7737567,134217728,[35,257,35,257,35,65,35,58]⟩,
  ⟨699007,3083855,16777216,[33,11,11,48,11,11,11,33,11]⟩,
  ⟨699007,5298263,134217728,[58,51,257,51,51,383,51,65,257]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid34 : StateValid aState34 :=
  verifyPolicyChunk aState34 [⟨aState32,aValid32⟩]
    (explicitPolicy aPrices34) 0 0 (by decide +kernel)

private def aState35 : State := (38,131071,9444732965739290427392,[131071,283,127,43,61,103,151,8191])
private def aPrices35 : Array LocalPrices := #[
  ⟨524287,3034670,33554432,[23,116,23,118,23,23,23,65]⟩,
  ⟨524287,2320940,16777216,[15,33,15,15,48,15,15]⟩,
  ⟨524287,5375893,67108864,[25,33,25,235,25,129,25]⟩,
  ⟨341863,6308490,134217728,[43,257,323,43,43,464,65]⟩,
  ⟨566911,1484804,16777216,[23,33,23,48,23,58,23]⟩,
  ⟨566911,38619963,1073741824,[2049,513,3706,56,3749,56,2049,911]⟩,
  ⟨524287,6259595,134217728,[43,257,43,94,381,43,464,65]⟩,
  ⟨524287,7643657,134217728,[36,36,93,36,381,36,464,65]⟩,
  ⟨566911,2697082,16777216,[13,13,58,13,59,13,13,13]⟩,
  ⟨566911,56941011,2147483648,[4097,374,1466,538,6111,76,7411,1025,76]⟩,
  ⟨524287,6344328,67108864,[22,33,22,235,22,22,22]⟩,
  ⟨566911,2227523,1048576,[1,1,1,3,1,1,1]⟩,
  ⟨566911,3803930,16777216,[9,9,9,9,59,9,9]⟩,
  ⟨1048573,4854816,16777216,[33,7,7,7,7,9,7,7]⟩,
  ⟨1048573,11520969,134217728,[24,24,24,65,24,24,257]⟩,
  ⟨1048573,8462264,33554432,[8,8,8,17,8,8,65]⟩,
  ⟨566911,10978047,134217728,[257,25,65,25,469,25,25,25]⟩,
  ⟨566911,2191629,1048576,[1,1,1,3,1,1,1]⟩,
  ⟨566911,10477530,134217728,[257,26,65,26,469,34,26,26]⟩,
  ⟨524287,6394813,67108864,[21,33,232,21,21,21,21]⟩,
  ⟨524287,4857922,16777216,[7,7,7,7,9,7]⟩,
  ⟨524287,38004439,536870912,[29,29,257,29,29,29]⟩,
  ⟨579583,2451762,8388608,[7,7,7,7,29,7,7]⟩,
  ⟨579583,10074812,134217728,[257,27,65,464,27,27,27,27]⟩,
  ⟨566911,2747273,33554432,[25,25,116,25,118,25,25,25]⟩,
  ⟨566911,3809450,16777216,[9,9,12,48,9,58,9,9]⟩,
  ⟨699007,4301745,33554432,[65,16,17,17,86,16,16,16,16]⟩,
  ⟨699007,20279143,268435456,[116,27,27,27,766,27,129,27,513]⟩,
  ⟨579583,39648252,536870912,[28,28,28,28,1853,257,28,1025]⟩,
  ⟨566911,20979314,268435456,[513,26,26,184,764,26,927,129,26]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid35 : StateValid aState35 :=
  verifyPolicyChunk aState35 [⟨aState34,aValid34⟩,⟨aState33,aValid33⟩]
    (explicitPolicy aPrices35) 0 0 (by decide +kernel)

private def aState36 : State := (38,50263,576460752303423488,[50263,283,127,43,151,8191])
private def aPrices36 : Array LocalPrices := #[
  ⟨699007,36213146,268435456,[15,95,764,15,15,513]⟩,
  ⟨1048447,17153704,268435456,[32,513,32,43,32]⟩,
  ⟨22368223,22368223,4194304,[1,1,1,1]⟩,
  ⟨22368223,61437507,268435456,[9,9,9,25]⟩,
  ⟨11184127,22119983,268435456,[33,25,37,25,25,25]⟩,
  ⟨1048447,6569044,67108864,[29,129,21,21,21,21]⟩,
  ⟨4636663,4947790,16777216,[7,7,7,7,8]⟩,
  ⟨4636663,9768699,33554432,[7,15,7,7,7]⟩,
  ⟨4636663,19048936,134217728,[15,15,15,15,58]⟩,
  ⟨4600447,8295225,67108864,[17,17,17,17,20,17]⟩,
  ⟨22368223,51738692,536870912,[49,21,21,21,21]⟩,
  ⟨2147483647,2147483647,67108864,[1,1,1,1]⟩,
  ⟨2147483647,2147483647,134217728,[1,1,1,1]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid36 : StateValid aState36 :=
  verifyPolicyChunk aState36 [⟨aState4,aValid4⟩]
    (explicitPolicy aPrices36) 0 0 (by decide +kernel)

private def aState37 : State := (39,8191,72057594037927936,[8191,151,103,61,43,127,283])
private def aPrices37 : Array LocalPrices := #[
  ⟨294751,936782,4194304,[9,12,9,17,12,9,15]⟩,
  ⟨499711,4466776,67108864,[257,232,31,234,269,31,31]⟩,
  ⟨499711,2518970,33554432,[27,27,135,95,27,129]⟩,
  ⟨341863,1878334,16777216,[18,41,18,18,58,65]⟩,
  ⟨524221,2450113,33554432,[29,28,95,28,116,129]⟩,
  ⟨294751,19768191,1073741824,[109,3706,1386,1687,4710,2577,2049]⟩,
  ⟨524221,6240654,33554432,[129,11,11,95,11,116,11]⟩,
  ⟨524287,6828484,33554432,[29,10,116,95,10,10]⟩,
  ⟨579583,1772298,16777216,[19,48,19,58,19,19]⟩,
  ⟨579583,20206180,268435456,[513,228,27,927,763,27,27]⟩,
  ⟨524221,4507190,33554432,[15,15,95,15,15,129]⟩,
  ⟨524287,2912118,4194304,[3,3,12,3,3,3]⟩,
  ⟨524287,5956771,67108864,[23,23,23,191,23,23]⟩,
  ⟨524221,7013817,134217728,[39,39,464,39,39,513]⟩,
  ⟨524221,4891950,16777216,[7,65,7,7,7]⟩,
  ⟨524287,3349371,33554432,[21,21,116,96,21,21,21]⟩,
  ⟨524287,8426200,8388608,[2,2,24,2,29,2,2]⟩,
  ⟨524287,21003416,268435456,[26,938,107,26,26,513]⟩,
  ⟨524287,6999605,67108864,[20,129,20,20,20]⟩,
  ⟨566911,2874543,33554432,[29,65,118,24,24]⟩,
  ⟨1048447,4828921,33554432,[65,14,14,14,65,29]⟩,
  ⟨1048573,4416962,67108864,[31,57,31,31,129]⟩,
  ⟨2096893,4417549,67108864,[65,31,31,57,31]⟩,
  ⟨2096893,10189022,134217728,[27,27,114,27,129]⟩,
  ⟨566911,2339220,16777216,[15,33,15,59,15,15]⟩,
  ⟨1048447,3092016,16777216,[33,11,11,11,11,33,11]⟩,
  ⟨1048447,4743385,67108864,[29,29,129,29,29,129]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid37 : StateValid aState37 :=
  verifyPolicyChunk aState37 [⟨aState36,aValid36⟩,⟨aState21,aValid21⟩,⟨aState23,aValid23⟩,⟨aState22,aValid22⟩,⟨aState35,aValid35⟩]
    (explicitPolicy aPrices37) 0 0 (by decide +kernel)

private def aState38 : State := (39,13183,1125899906842624,[13183,151,61,43,127,283])
private def aPrices38 : Array LocalPrices := #[
  ⟨71881,385353,2097152,[11,11,13,11,49,11]⟩,
  ⟨167863,23016949,268435456,[3199,1554,144,24,24]⟩,
  ⟨524287,1884566,8388608,[9,9,9,9]⟩,
  ⟨21486463,21486463,1048576,[1,1,1,1]⟩,
  ⟨16777183,16777183,4194304,[1,1,1,1,1]⟩,
  ⟨21486463,21486463,4194304,[1,1,1,1,1]⟩,
  ⟨4194271,4863974,16777216,[9,7,7,7,7]⟩,
  ⟨16777183,28076765,134217728,[17,10,10,10,10,10]⟩,
  ⟨16777183,118128593,2147483648,[129,37,37,37,117,257]⟩,
  ⟨341863,1719851,8388608,[10,10,21,10,29,10]⟩,
  ⟨524287,12938166,134217728,[21,464,78,21,21,65]⟩,
  ⟨524287,6283116,67108864,[22,33,39,22,22]⟩,
  ⟨579583,2819344,8388608,[9,29,6,6,6]⟩,
  ⟨1983103,2350917,16777216,[15,15,15,17]⟩,
  ⟨1983103,9056880,67108864,[15,68,30,15,15]⟩,
  ⟨4534951,10820579,67108864,[13,13,29,13,13]⟩,
  ⟨4534951,25985844,134217728,[11,59,11,11,11]⟩,
  ⟨1048573,4204972,16777216,[33,8,8,8,8,17]⟩,
  ⟨1983103,4758599,33554432,[15,34,15,15,15,15]⟩,
  ⟨1983103,11700614,134217728,[23,59,23,23,136,58]⟩,
  ⟨131071,812737,8388608,[21,49,21,21,21,21]⟩,
  ⟨131071,2173469,1048576,[1,1,1,1,1]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid38 : StateValid aState38 :=
  verifyPolicyChunk aState38 [⟨aState3,aValid3⟩]
    (explicitPolicy aPrices38) 0 0 (by decide +kernel)

private def aState39 : State := (32,1163263,41538374868278621028243970633760768,[1163263,131071,487,127,823,5503,154591,1048573])
private def aPrices39 : Array LocalPrices := #[
  ⟨1685503,13243399,134217728,[21,65,21,21,160,21,21,21]⟩,
  ⟨2795521,14299119,134217728,[97,19,19,19,19,65,19]⟩,
  ⟨2795521,64611118,536870912,[17,17,257,17,17,17,385]⟩,
  ⟨2473453,22619860,67108864,[55,6,6,6,6,6,33,6]⟩,
  ⟨4194271,19072660,268435456,[29,29,129,29,29,29,29]⟩,
  ⟨5591041,28443292,268435456,[97,19,19,19,19,19,19]⟩,
  ⟨5591041,67340419,268435456,[17,8,8,8,8,8,97]⟩,
  ⟨4194271,257364640,2147483648,[17,17,17,17,1025,29,97]⟩,
  ⟨44728351,90641902,536870912,[12,25,12,17,12,12,12]⟩,
  ⟨67108351,67108351,268435456,[9,9,9,9,9,9,9]⟩,
  ⟨67108351,418243049,4294967296,[21,21,21,21,21,129,58]⟩,
  ⟨357826687,2475449438,17179869184,[14,14,21,17,14,14,97]⟩,
  ⟨1204572097,5037043679,34359738368,[14,14,57,33,14,14,14]⟩,
  ⟨2147477503,17291189444,68719476736,[8,34,8,8,65,8,8]⟩,
  ⟨2147477503,39909890937,137438953472,[7,7,129,7,7,7]⟩,
  ⟨4085219953,11470732889,17179869184,[3,3,9,3,3,3,3]⟩,
  ⟨137437872127,137437872127,8589934592,[1,1,1,1,1,1]⟩,
  ⟨137437872127,137437872127,17179869184,[1,1,1,1,1,1]⟩,
  ⟨137437872127,137437872127,34359738368,[1,1,1,1,1,1,1]⟩,
  ⟨4085219953,16603727754,137438953472,[17,53,17,17,17,17,17]⟩,
  ⟨4085219953,64108062253,274877906944,[9,9,9,131,9,9,9,9]⟩,
  ⟨4085219953,19079668222,137438953472,[15,51,15,15,15,17,15,15]⟩,
  ⟨4194271,45507297,268435456,[12,12,12,12,129,12,13]⟩,
  ⟨5591041,1026763581,8589934592,[3073,116,257,17,17,17,17]⟩,
  ⟨33554167,98499711,536870912,[33,11,11,11,11,11,13]⟩,
  ⟨148897663,1768728676,4294967296,[5,58,5,5,5,5,5]⟩,
  ⟨4194271,18831104,134217728,[15,15,65,15,15,15,15,15]⟩,
  ⟨4194271,36973990,268435456,[15,15,15,15,15,129,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid39 : StateValid aState39 :=
  verifyPolicyChunk aState39 []
    (explicitPolicy aPrices39) 0 0 (by decide +kernel)

private def aState40 : State := (36,131071,75557863725914323419136,[131071,4831,487,127,71,823,5503])
private def aPrices40 : Array LocalPrices := #[
  ⟨524287,2718360,16777216,[13,13,13,24,29,20,13]⟩,
  ⟨1236727,3959453,33554432,[55,42,40,17,17,17,17]⟩,
  ⟨1236727,8491442,134217728,[32,65,32,191,160,32,218]⟩,
  ⟨1397761,8049425,67108864,[17,33,17,96,17,80,17,17]⟩,
  ⟨1397761,22900255,268435456,[24,24,328,319,24,57,24,129]⟩,
  ⟨2473453,9265816,67108864,[55,33,15,15,15,15,15,15]⟩,
  ⟨2795521,13458307,67108864,[49,10,10,10,10,33,10]⟩,
  ⟨2795521,49301610,268435456,[11,11,129,11,11,11,193]⟩,
  ⟨4194271,23560074,268435456,[23,23,23,23,23,129,23]⟩,
  ⟨5591041,40110888,536870912,[193,27,29,27,27,27,27]⟩,
  ⟨5591041,535442262,8589934592,[513,33,33,33,33,33,3073]⟩,
  ⟨2795521,26266256,268435456,[21,129,21,21,21,21,193]⟩,
  ⟨2473453,17214664,134217728,[16,16,16,29,16,16,65,109]⟩,
  ⟨1397761,24121686,536870912,[45,45,765,638,45,45,257,65]⟩,
  ⟨1685503,47212151,536870912,[435,65,257,23,23,638,23,23]⟩,
  ⟨2795521,12143504,134217728,[97,23,23,23,65,23,23]⟩,
  ⟨2795521,44660059,1073741824,[49,49,129,513,49,49,769]⟩,
  ⟨4194271,20830224,134217728,[13,13,13,13,65,17,13]⟩,
  ⟨5591041,36301785,268435456,[97,15,33,15,15,15,15]⟩,
  ⟨16777183,31264864,134217728,[9,9,9,9,17,9,9]⟩,
  ⟨16777183,57481218,536870912,[19,19,65,19,19,19,33]⟩,
  ⟨2795521,22408058,268435456,[24,33,129,24,24,24,193]⟩,
  ⟨1685503,9292181,67108864,[55,15,80,15,15,15,33,15]⟩,
  ⟨2473453,9435029,134217728,[97,29,65,29,29,29,109]⟩,
  ⟨2473453,27287220,536870912,[40,435,40,40,257,65,385]⟩,
  ⟨1685503,2436717,8388608,[7,7,10,7,7,7]⟩,
  ⟨1048573,24571326,268435456,[513,129,22,22,319,22,22]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid40 : StateValid aState40 :=
  verifyPolicyChunk aState40 [⟨aState39,aValid39⟩]
    (explicitPolicy aPrices40) 0 0 (by decide +kernel)

private def aState41 : State := (31,1236727,2596148429267413814265248164610048,[1236727,131071,823,71,43,127,487,16381,1048573])
private def aPrices41 : Array LocalPrices := #[
  ⟨4194271,25323872,134217728,[11,65,11,25,20,11,11,11,11]⟩,
  ⟨4194271,783923404,8589934592,[22,22,513,22,261,1276,1601,22,4097]⟩,
  ⟨5947243,37467933,536870912,[29,29,33,29,29,80,101,29,29]⟩,
  ⟨5947243,705736101,17179869184,[1025,49,3207,2557,516,49,1025,49,49]⟩,
  ⟨9233407,394448859,4294967296,[22,129,220,57,712,22,257,22,22]⟩,
  ⟨33554167,706881948,17179869184,[1025,79,49,274,49,243,159,49,49]⟩,
  ⟨33554167,8326449316,137438953472,[34,34,103,2848,363,34,129,34,8193]⟩,
  ⟨1191172963,1191172963,268435456,[1,1,1,1,1,1,1,1]⟩,
  ⟨2147483647,21405893137,137438953472,[13,40,13,13,28,22,13,13]⟩,
  ⟨2147483647,115457544600,2199023255552,[39,39,195,263,39,39,39]⟩,
  ⟨9636572887,14570321438,137438953472,[19,19,19,29,19,19,19]⟩,
  ⟨9636572887,32677267661,274877906944,[17,17,17,55,17,17,17,17]⟩,
  ⟨4085219953,12074623694,68719476736,[12,12,12,33,12,12,12]⟩,
  ⟨4085219953,20810900483,274877906944,[27,27,79,27,57,27,27,27]⟩,
  ⟨2147483647,321630053982,4398046511104,[28,421,28,272,2090,28,65,28]⟩,
  ⟨2147483647,16182349753,137438953472,[17,17,17,17,28,22,17,17]⟩,
  ⟨9636572887,11787499263,17179869184,[3,3,3,3,3,3,3,3]⟩,
  ⟨9636572887,28382834256,68719476736,[5,5,5,15,5,5,5]⟩,
  ⟨9636572887,5448560513674,35184372088832,[13,13,13,7034,270,13,13,13]⟩,
  ⟨9636572887,19580369891,274877906944,[29,29,29,57,43,29,29,29]⟩,
  ⟨9636572887,56675892141,137438953472,[5,5,13,28,9,5,5,5,5]⟩,
  ⟨9636572887,22604559917,274877906944,[25,25,25,25,57,43,25,25,25]⟩,
  ⟨2147483647,121541633725,1099511627776,[19,19,220,19,19,19,19]⟩,
  ⟨2147483647,33277441964,274877906944,[17,27,55,17,17,17,17,17]⟩,
  ⟨212716957,15421871041,137438953472,[18,1105,188,65,18,129,18,18]⟩,
  ⟨2147477503,3208913894,17179869184,[11,11,17,11,11,11,11]⟩,
  ⟨33292033,134641038,1073741824,[16,16,16,65,33,33,16]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid41 : StateValid aState41 :=
  verifyPolicyChunk aState41 []
    (explicitPolicy aPrices41) 0 0 (by decide +kernel)

private def aState42 : State := (31,1132447,10384593717069655257060992658440192,[1132447,131071,71,127,487,16381,154591,1048573])
private def aPrices42 : Array LocalPrices := #[
  ⟨4194271,23380565,134217728,[12,65,29,12,12,12,12,12]⟩,
  ⟨33292033,44914178,134217728,[6,6,6,9,6,6,6,8]⟩,
  ⟨33554167,404744949,8589934592,[513,475,256,43,43,43,43,116]⟩,
  ⟨33554167,508029567,4294967296,[17,58,17,17,17,17,238,257]⟩,
  ⟨9233407,68898426,1073741824,[32,32,65,32,33,201,33,60]⟩,
  ⟨66572383,1852589284,17179869184,[19,19,513,19,515,19,19,19]⟩,
  ⟨67108351,1934534917,8589934592,[9,9,9,9,23,9,257,9]⟩,
  ⟨1191178927,1191178927,536870912,[1,1,1,1,1,1,1]⟩,
  ⟨536866807,1838809244,17179869184,[65,19,26,19,19,19,19]⟩,
  ⟨297793303,1741088430,4294967296,[29,5,5,5,5,5,5]⟩,
  ⟨9636572887,17595233199,68719476736,[8,8,8,15,8,8]⟩,
  ⟨9636572887,48629927788,549755813888,[23,23,85,30,23,23]⟩,
  ⟨9636572887,59436175713,549755813888,[19,19,48,67,19,19,19]⟩,
  ⟨66572383,3372561279,34359738368,[231,33,1017,21,21,21,21]⟩,
  ⟨1191178927,1191178927,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨1191178927,1720423339,4294967296,[5,5,5,5,5,5,5]⟩,
  ⟨1191178927,1388722085,8589934592,[13,13,13,13,13,13,13]⟩,
  ⟨67108351,3149253197,34359738368,[22,33,22,91,26,1025,22,22]⟩,
  ⟨297793303,2512064801,8589934592,[58,7,7,7,7,9,7]⟩,
  ⟨590938111,1812997162,17179869184,[19,19,19,51,19,19,19,19]⟩,
  ⟨33548287,192957379,2147483648,[129,119,23,23,23,129,23,23]⟩,
  ⟨33554167,1543773939,34359738368,[45,49,45,45,45,1897,2049]⟩,
  ⟨36238303,343835086,2147483648,[13,13,119,13,13,13,13]⟩,
  ⟨36238303,2185318060,34359738368,[65,32,53,33,32,1897,32]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid42 : StateValid aState42 :=
  verifyPolicyChunk aState42 []
    (explicitPolicy aPrices42) 0 0 (by decide +kernel)

private def aState43 : State := (30,1236727,664613997892457936451903530140172288,[1236727,781567,16381,487,127,823,131071,1048573])
private def aPrices43 : Array LocalPrices := #[
  ⟨66572383,726929526,4294967296,[12,12,48,12,82,12,129,12]⟩,
  ⟨101803453,737325889,4294967296,[12,12,12,51,28,12,12,12]⟩,
  ⟨1204572097,2363335799,17179869184,[15,19,15,15,15,17,15]⟩,
  ⟨214059007,1479505113,17179869184,[65,28,24,24,151,24,24,24]⟩,
  ⟨536866807,1369901600,8589934592,[13,13,13,13,13,33]⟩,
  ⟨1204572097,1204572097,536870912,[1,1,1,1,1,1,1]⟩,
  ⟨536866807,19001082784,274877906944,[1025,29,257,29,452,29,29]⟩,
  ⟨1204572097,2610102976,34359738368,[27,27,33,27,27,27,33,27]⟩,
  ⟨2042610463,4751693732,34359738368,[15,15,33,15,15,21,15]⟩,
  ⟨2042610463,24412470830,274877906944,[23,23,262,23,23,257,23]⟩,
  ⟨2042610463,20321591584,137438953472,[14,14,129,133,14,14,14]⟩,
  ⟨2147477503,16035746735,137438953472,[18,18,18,129,18,18]⟩,
  ⟨101803453,474857256,4294967296,[19,19,19,51,27,19,19,19]⟩,
  ⟨101803453,1454325051,8589934592,[33,12,12,14,155,12,12,12]⟩,
  ⟨1204572097,1204572097,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨1204572097,1204572097,536870912,[1,1,1,1,1,1,1]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid43 : StateValid aState43 :=
  verifyPolicyChunk aState43 []
    (explicitPolicy aPrices43) 0 0 (by decide +kernel)

private def aState44 : State := (31,1236727,332306998946228968225951765070086144,[1236727,524287,131071,823,127,487,16381,781567])
private def aPrices44 : Array LocalPrices := #[
  ⟨4194271,33742366,268435456,[16,33,129,16,16,16,17,22]⟩,
  ⟨16777183,32334817,268435456,[17,22,17,17,17,17,17,33]⟩,
  ⟨16777183,154352364,2147483648,[129,257,40,28,28,129,172,28]⟩,
  ⟨16777183,65456328,536870912,[17,43,33,17,17,17,65,17]⟩,
  ⟨33548287,173293557,2147483648,[129,25,25,25,25,129,25,25]⟩,
  ⟨33548287,1043450127,8589934592,[17,17,17,513,17,43,17,513]⟩,
  ⟨33554167,3113875730,68719476736,[45,4097,103,2053,45,45,45,45]⟩,
  ⟨314128657,314128657,134217728,[1,1,1,1,1,1,1,1]⟩,
  ⟨314128657,471103769,4294967296,[19,19,26,19,19,19,19,19]⟩,
  ⟨33548287,366863638,2147483648,[12,12,129,12,12,12,12,129]⟩,
  ⟨2042610463,2042610463,268435456,[1,1,1,1,1,1,1,1]⟩,
  ⟨2147483647,5283130482,68719476736,[27,27,27,27,27,27,27]⟩,
  ⟨536866807,1104676602,2147483648,[9,4,4,4,4,4,4,4]⟩,
  ⟨2042610463,2042610463,536870912,[1,1,1,1,1,1,1]⟩,
  ⟨2147483647,5089617914,17179869184,[7,7,7,7,7,7,7]⟩,
  ⟨2147483647,13425378633,137438953472,[21,21,21,21,33,21,21]⟩,
  ⟨2042610463,7561245018,68719476736,[19,19,19,66,33,19,19,19]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid44 : StateValid aState44 :=
  verifyPolicyChunk aState44 []
    (explicitPolicy aPrices44) 0 0 (by decide +kernel)

private def aState45 : State := (31,1236727,166153499473114484112975882535043072,[1236727,524287,131071,823,71,487,16381,699007])
private def aPrices45 : Array LocalPrices := #[
  ⟨4194271,89751595,1073741824,[24,129,513,24,24,24,65,97]⟩,
  ⟨16777183,56463848,1073741824,[39,97,65,39,39,39,39,129]⟩,
  ⟨22368223,512693555,4294967296,[257,17,17,17,17,257,385,17]⟩,
  ⟨33548287,240498990,1073741824,[9,9,9,65,9,9,9,65]⟩,
  ⟨33548287,1534571955,17179869184,[23,1025,23,23,23,1025,23,23]⟩,
  ⟨22368223,114561550,1073741824,[19,97,65,19,26,33,19,19]⟩,
  ⟨1191172963,1191172963,268435456,[1,1,1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,4294967296,[9,9,9,9,9,9,9,9]⟩,
  ⟨1191172963,1191172963,536870912,[1,1,1,1,1,1,1,1]⟩,
  ⟨1204572097,17614911510,137438953472,[97,16,16,181,16,16,48,16]⟩,
  ⟨2147483647,8840702430,68719476736,[16,16,17,16,16,16,49]⟩,
  ⟨2147483647,16231402224,137438953472,[17,97,17,17,17,17]⟩,
  ⟨22368223,632055952,8589934592,[28,28,459,28,28,513,769,28]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid45 : StateValid aState45 :=
  verifyPolicyChunk aState45 []
    (explicitPolicy aPrices45) 0 0 (by decide +kernel)

private def aState46 : State := (32,1048573,324518553658426726783156020576256,[1048573,154591,16381,487,127,43,71,823,131071])
private def aPrices46 : Array LocalPrices := #[
  ⟨4194271,10699349,67108864,[13,13,13,13,13,13,13,13,33]⟩,
  ⟨4194271,23956234,268435456,[23,129,23,44,23,23,23,23,23]⟩,
  ⟨11184127,31702259,268435456,[17,17,17,17,17,39,17,17,17]⟩,
  ⟨11184127,78967261,536870912,[33,14,96,14,14,33,14,14,14]⟩,
  ⟨11184127,61503397,268435456,[9,9,17,9,48,9,9,9,9]⟩,
  ⟨66572383,1220562102,17179869184,[160,231,513,29,29,495,29,29,29]⟩,
  ⟨148897663,347566787,2147483648,[13,13,13,13,20,13,29,13]⟩,
  ⟨148897663,1440427562,2147483648,[3,3,29,3,20,3,3,3]⟩,
  ⟨1914730897,156138207619,2199023255552,[29,2049,29,1146,2281,1008,29,29]⟩,
  ⟨85104223,659447937,8589934592,[27,27,27,161,80,27,27,116,27]⟩,
  ⟨148897663,933596735,8589934592,[33,80,116,19,19,76,19,19,19]⟩,
  ⟨148897663,832496064,8589934592,[21,21,21,81,116,21,33]⟩,
  ⟨148897663,618888130,2147483648,[7,7,7,7,29,7,9]⟩,
  ⟨33548287,114531980,1073741824,[65,19,19,19,19,19,65,19,19]⟩,
  ⟨33548287,339014333,2147483648,[13,13,13,129,13,13,29,129]⟩,
  ⟨33554167,275669227,1073741824,[8,65,15,8,8,8,8,8]⟩,
  ⟨33554167,775391585,8589934592,[23,23,23,23,23,116,513,23]⟩,
  ⟨4194271,18149004,134217728,[15,65,25,20,15,15,15,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid46 : StateValid aState46 :=
  verifyPolicyChunk aState46 [⟨aState41,aValid41⟩,⟨aState42,aValid42⟩]
    (explicitPolicy aPrices46) 0 0 (by decide +kernel)

private def aState47 : State := (32,1163263,2658455991569831745807614120560689152,[1163263,154591,16381,487,127,43,823,131071,524287])
private def aPrices47 : Array LocalPrices := #[
  ⟨1685503,49085467,536870912,[22,22,33,22,78,22,638,257,65]⟩,
  ⟨4194271,19997724,268435456,[27,33,129,27,44,27,27,27,27]⟩,
  ⟨4194271,59121302,1073741824,[37,37,65,37,184,37,37,513,129]⟩,
  ⟨11184127,27882360,134217728,[10,10,10,10,23,10,10,17,10]⟩,
  ⟨11184127,56488960,1073741824,[65,39,129,187,39,39,65,39,39]⟩,
  ⟨11184127,171848132,4294967296,[50,513,129,639,131,50,257,58,50]⟩,
  ⟨33548287,170995464,2147483648,[129,26,29,129,26,26,29,26,26]⟩,
  ⟨33554167,271009407,1073741824,[8,8,8,8,8,15,8,65]⟩,
  ⟨33554167,5448427067,34359738368,[13,2049,13,462,13,13,13,13]⟩,
  ⟨148897663,429529459,1073741824,[5,5,5,5,15,5,5,5]⟩,
  ⟨148897663,2951386641,17179869184,[33,12,12,231,12,12,12,12]⟩,
  ⟨148897663,306409109,4294967296,[29,29,29,58,29,29,29,29]⟩,
  ⟨148897663,717542191,1073741824,[3,3,3,3,3,15,3,3]⟩,
  ⟨148897663,717710976,1073741824,[3,3,3,3,15,3,3,3]⟩,
  ⟨1073733343,4011611968,34359738368,[65,18,18,18,18,18,18,18]⟩,
  ⟨9636572887,103259410348,549755813888,[11,11,11,110,11,11,11,11]⟩,
  ⟨148897663,2403752527,17179869184,[15,15,15,15,231,15,15,15]⟩,
  ⟨33554167,739620943,4294967296,[12,257,12,58,12,12,12,12]⟩,
  ⟨33554167,317147381,4294967296,[28,28,59,128,28,28,58,28,257]⟩,
  ⟨33554167,442432623,4294967296,[20,257,20,58,41,20,59,20,20]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid47 : StateValid aState47 :=
  verifyPolicyChunk aState47 []
    (explicitPolicy aPrices47) 0 0 (by decide +kernel)

private def aState48 : State := (32,699007,20769187434139310514121985316880384,[699007,154591,16381,487,71,823,131071,524287])
private def aPrices48 : Array LocalPrices := #[
  ⟨4194271,13157735,134217728,[21,21,21,21,21,21,65,21]⟩,
  ⟨4194271,211030234,4294967296,[58,513,2049,41,41,257,41,385]⟩,
  ⟨22368223,239784925,2147483648,[18,193,18,129,18,65,18,29]⟩,
  ⟨33548287,160747287,2147483648,[27,29,65,27,129,27,27,27]⟩,
  ⟨33548287,461293488,4294967296,[19,19,19,257,19,129,58,19]⟩,
  ⟨148897663,3028853558,34359738368,[39,23,23,23,23,23,23,462]⟩,
  ⟨1204572097,5135494578,34359738368,[14,22,14,15,57,14,14,14]⟩,
  ⟨1204572097,39123967956,549755813888,[29,514,29,29,400,571,29,29]⟩,
  ⟨4194271,28746345,268435456,[19,33,129,19,19,19,19,25]⟩,
  ⟨4194271,154378260,1073741824,[14,513,14,14,14,65,14,97]⟩,
  ⟨33548287,465518470,4294967296,[19,19,19,257,19,103,129,19]⟩,
  ⟨37224163,381688449,4294967296,[23,23,228,23,23,23,23,23]⟩,
  ⟨37224163,1514951133,17179869184,[23,23,23,23,412,513,23,23]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid48 : StateValid aState48 :=
  verifyPolicyChunk aState48 [⟨aState45,aValid45⟩]
    (explicitPolicy aPrices48) 0 0 (by decide +kernel)

private def aState49 : State := (32,1132447,5192296858534827628530496329220096,[1132447,154591,16381,487,127,71,131071,524287])
private def aPrices49 : Array LocalPrices := #[
  ⟨4194271,9061472,67108864,[15,15,15,15,15,15,33,15]⟩,
  ⟨4194271,18902360,268435456,[29,33,129,58,29,29,29,29]⟩,
  ⟨4194271,111131034,2147483648,[39,119,129,39,462,39,1025,257]⟩,
  ⟨4194271,17724652,268435456,[31,33,129,31,31,31,31,31]⟩,
  ⟨16777183,35557462,536870912,[31,31,33,31,31,31,65,31]⟩,
  ⟨36238303,280031687,4294967296,[31,58,31,129,128,31,31,238]⟩,
  ⟨66572383,380423785,4294967296,[23,23,128,23,23,129,58,23]⟩,
  ⟨67108351,422395849,4294967296,[21,21,58,129,21,21,21,21]⟩,
  ⟨67108351,699216475,8589934592,[25,25,25,257,116,25,25]⟩,
  ⟨67108351,455289614,4294967296,[19,19,58,129,19,19,19,19]⟩,
  ⟨148897663,487457764,2147483648,[9,9,9,9,9,29,9,9]⟩,
  ⟨148897663,984616033,4294967296,[17,9,9,58,9,9,9,9]⟩,
  ⟨36238303,116461417123,1099511627776,[19,219,14769,19,19,60683,19]⟩,
  ⟨148897663,456565758,2147483648,[10,10,10,10,29,10,10]⟩,
  ⟨148897663,8286816442,68719476736,[17,17,17,924,17,17,17]⟩,
  ⟨36238303,181270843,268435456,[3,15,3,3,3,4,3]⟩,
  ⟨36238303,353361215,4294967296,[25,25,58,25,25,238,25]⟩,
  ⟨36238303,350624844,4294967296,[25,238,25,25,129,25,58,25]⟩,
  ⟨16777183,630475124,17179869184,[1025,231,2049,91,55,1025,949,55]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid49 : StateValid aState49 :=
  verifyPolicyChunk aState49 []
    (explicitPolicy aPrices49) 0 0 (by decide +kernel)

private def aState50 : State := (33,283111,2475880078570760549798248448,[283111,131071,71,127,487,16381,154591])
private def aPrices50 : Array LocalPrices := #[
  ⟨4194271,16413719,134217728,[30,65,29,17,17,17,17]⟩,
  ⟨9059551,33406452,268435456,[17,17,17,17,17,17,60]⟩,
  ⟨9059551,265644603,4294967296,[257,949,33,33,257,33,58]⟩,
  ⟨9059551,43747397,536870912,[25,33,25,25,101,25,119]⟩,
  ⟨33292033,71202382,1073741824,[31,31,62,31,31,31,65]⟩,
  ⟨33292033,202864155,2147483648,[22,129,22,22,22,115,22]⟩,
  ⟨67108351,373284795,2147483648,[12,12,65,12,12,15]⟩,
  ⟨289905631,456330111,2147483648,[10,15,10,10,10,10]⟩,
  ⟨289905631,1368936832,17179869184,[65,26,26,26,119,26]⟩,
  ⟨66572383,1290658718,17179869184,[28,460,27,57,27,60,27]⟩,
  ⟨579811327,2100966978,34359738368,[65,33,119,101,33,33,33]⟩,
  ⟨579811327,1609961211,8589934592,[11,11,30,15,15,11,11]⟩,
  ⟨33548287,114821931,1073741824,[19,65,19,33,19,19]⟩,
  ⟨9233407,86303305,1073741824,[65,25,227,25,25,65,25]⟩,
  ⟨33548287,53791834,268435456,[10,10,17,10,10,10,17]⟩,
  ⟨33548287,87753180,1073741824,[25,65,25,65,25,25]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid50 : StateValid aState50 :=
  verifyPolicyChunk aState50 []
    (explicitPolicy aPrices50) 0 0 (by decide +kernel)

private def aState51 : State := (34,154591,309485009821345068724781056,[154591,16381,487,127,43,71,823,131071])
private def aPrices51 : Array LocalPrices := #[
  ⟨1236727,6696018,67108864,[109,21,21,21,21,21,80,33]⟩,
  ⟨1236727,136856078,4294967296,[385,2049,5097,63,63,257,6946]⟩,
  ⟨1685503,10914342,134217728,[25,25,25,25,160,65,25]⟩,
  ⟨2473453,18497241,134217728,[109,15,65,15,15,15,15]⟩,
  ⟨4194271,16115668,134217728,[17,17,17,17,65,17,17]⟩,
  ⟨4194271,32829351,536870912,[33,49,257,33,33,33,33]⟩,
  ⟨1236727,25664106,268435456,[22,129,319,21,21,21,435]⟩,
  ⟨1163263,59351276,2147483648,[119,1025,3693,73,73,129,3473]⟩,
  ⟨1236727,14669327,268435456,[37,129,319,47,37,37,37,435]⟩,
  ⟨1685503,10966623,134217728,[25,65,160,25,25,25,25,25,25]⟩,
  ⟨4194271,11698242,67108864,[12,12,12,12,12,12,33,12]⟩,
  ⟨4194271,21253887,134217728,[13,17,65,13,13,13,13,13]⟩,
  ⟨4194271,46318673,536870912,[24,257,24,24,24,33,24,43]⟩,
  ⟨25010143,103268647,1073741824,[21,86,21,65,21,33,33,21]⟩,
  ⟨66572383,695579264,4294967296,[13,13,129,13,13,13,13,13]⟩,
  ⟨1073733343,1073733343,1073741824,[3,3,3,3,3,3,3,3]⟩,
  ⟨1073733343,1932087577,8589934592,[9,9,9,9,9,9,17]⟩,
  ⟨2147477503,2147477503,536870912,[1,1,1,1,1,1,1,1]⟩,
  ⟨2147477503,2147477503,2147483648,[3,3,3,3,3,3,3,3]⟩,
  ⟨97439517127,313588420973,4398046511104,[29,65,29,90,29,29,29]⟩,
  ⟨81374381947580,81374381947580,549755813888,[1,1,1,1,1,1]⟩,
  ⟨239904373072650,239904373072650,2199023255552,[1,1,1,1,1,1]⟩,
  ⟨2473453,17010066,134217728,[109,16,16,16,20,25,16,65,17]⟩,
  ⟨4194271,15239218,67108864,[9,9,33,13,10,9,9,9,9]⟩,
  ⟨4194271,31021158,536870912,[35,35,35,35,80,100,257,65,35]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid51 : StateValid aState51 :=
  verifyPolicyChunk aState51 [⟨aState50,aValid50⟩,⟨aState46,aValid46⟩,⟨aState49,aValid49⟩,⟨aState44,aValid44⟩,⟨aState43,aValid43⟩,⟨aState47,aValid47⟩,⟨aState48,aValid48⟩]
    (explicitPolicy aPrices51) 0 0 (by decide +kernel)

private def aState52 : State := (31,1048573,2535301200456458802993406410752,[1048573,524221,154591,823,71,43,127,15583])
private def aPrices52 : Array LocalPrices := #[
  ⟨4425571,42097050,268435456,[13,13,13,13,117,46,13,13]⟩,
  ⟨102598471,131706685,1073741824,[17,17,17,17,17,17,17,17]⟩,
  ⟨102598471,487529443,2147483648,[9,9,9,42,9,9,9]⟩,
  ⟨1191178927,9480635148,68719476736,[15,15,15,58,15,15,65]⟩,
  ⟨102598471,1425550929,17179869184,[25,25,25,314,25,25,25]⟩,
  ⟨562047643,562047643,134217728,[1,1,1,1,1,1,1]⟩,
  ⟨562047643,562047643,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨9233407,156382735,536870912,[7,7,116,20,7,7,7,7]⟩,
  ⟨53179303,134870741,268435456,[4,4,4,7,4,4,4]⟩,
  ⟨2147477503,2147477503,268435456,[1,1,1,1,1,1]⟩,
  ⟨53179303,676730714,4294967296,[58,47,13,161,37,13,13,13]⟩,
  ⟨9233407,73241873,536870912,[15,116,20,15,15,15,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid52 : StateValid aState52 :=
  verifyPolicyChunk aState52 []
    (explicitPolicy aPrices52) 0 0 (by decide +kernel)

private def aState53 : State := (31,1236727,10141204801825835211973625643008,[1236727,524221,823,71,43,127,15583,524287])
private def aPrices53 : Array LocalPrices := #[
  ⟨4425571,32368706,268435456,[17,17,17,117,47,17,17,33]⟩,
  ⟨9233407,39250661,134217728,[7,17,7,29,7,7,7,7]⟩,
  ⟨11184127,68358887,268435456,[8,8,8,46,8,33,8]⟩,
  ⟨9233407,88220030,1073741824,[25,129,25,232,25,25,25,25]⟩,
  ⟨16777183,90660061,268435456,[6,6,6,6,6,33,6]⟩,
  ⟨22368253,126025003,1073741824,[97,18,18,18,18,18]⟩,
  ⟨22368253,413685749,4294967296,[21,21,21,21,21,385]⟩,
  ⟨144953257,200226464,1073741824,[11,11,11,15,11,11,11,11]⟩,
  ⟨2147483647,4621486620,34359738368,[15,15,15,15,29,15,15]⟩,
  ⟨144953257,696594848,8589934592,[25,39,25,25,81,25,25,25]⟩,
  ⟨9233407,54227394,134217728,[5,17,29,5,5,5,5,5]⟩,
  ⟨16777183,271586789,1073741824,[10,8,8,8,8,8,129,9]⟩,
  ⟨212716957,212716957,1073741824,[11,11,11,11,11,11,11]⟩,
  ⟨255311743,1463655394,2147483648,[3,3,3,3,3,17,3]⟩,
  ⟨425433913,1485374809,4294967296,[21,6,6,6,6,6]⟩,
  ⟨425433913,2984678579,17179869184,[12,12,12,12,12,81]⟩,
  ⟨255311743,255311743,268435456,[3,3,3,3,3,3,3]⟩,
  ⟨255311743,319545313,1073741824,[7,7,7,7,7,7,9]⟩,
  ⟨255311743,487610041,2147483648,[9,9,9,9,9,17,9]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid53 : StateValid aState53 :=
  verifyPolicyChunk aState53 []
    (explicitPolicy aPrices53) 0 0 (by decide +kernel)

private def aState54 : State := (31,1132447,40564819207303340847894502572032,[1132447,524221,154591,71,127,15583,524287])
private def aPrices54 : Array LocalPrices := #[
  ⟨4425571,26133721,268435456,[21,21,21,121,21,21,33]⟩,
  ⟨16777183,453257602,4294967296,[19,513,19,19,19,19,238]⟩,
  ⟨36238303,267743342,4294967296,[33,238,33,33,33,33]⟩,
  ⟨2147483647,2147483647,268435456,[1,1,1,1,1,1]⟩,
  ⟨2147483647,2147483647,536870912,[1,1,1,1,1,1]⟩,
  ⟨36238303,136056684,67108864,[1,1,1,1,1,1,4]⟩,
  ⟨36238303,444854658,2147483648,[10,119,10,10,10,10,29]⟩,
  ⟨9233407,79464233,1073741824,[28,129,232,28,28,28,60]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid54 : StateValid aState54 :=
  verifyPolicyChunk aState54 []
    (explicitPolicy aPrices54) 0 0 (by decide +kernel)

private def aState55 : State := (32,524287,1267650600228229401496703205376,[524287,15583,127,43,71,823,154591,524221])
private def aPrices55 : Array LocalPrices := #[
  ⟨1994623,22106247,268435456,[33,270,58,25,25,25,25,25]⟩,
  ⟨16777183,44920479,268435456,[25,12,12,12,12,12,33]⟩,
  ⟨16777183,349960661,4294967296,[25,513,25,25,25,385]⟩,
  ⟨16777183,27777995,134217728,[11,10,10,10,10,10,17]⟩,
  ⟨2130434143,2130434143,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨25010143,515185854,4294967296,[34,17,33,17,17,17,344]⟩,
  ⟨214059007,274252174,1073741824,[8,8,8,8,10,8,9]⟩,
  ⟨214059007,8233724333,68719476736,[17,539,510,133,17,17,17]⟩,
  ⟨11184127,18577027,134217728,[15,15,15,15,24,15,15,17]⟩,
  ⟨16777183,145798571,1073741824,[15,129,15,15,15,15,15,15]⟩,
  ⟨22368253,694111601,8589934592,[769,116,25,166,25,25,25]⟩,
  ⟨102598471,236645705,2147483648,[19,19,42,19,19,29,19]⟩,
  ⟨102598471,3577211898,17179869184,[10,231,10,334,10,10,10]⟩,
  ⟨11184127,79574630,1073741824,[27,129,27,153,40,27,27,27]⟩,
  ⟨11184127,49873301,268435456,[11,33,39,11,11,11,11,11]⟩,
  ⟨4425571,20844688,134217728,[13,13,13,61,24,13,13,17]⟩,
  ⟨9233407,29366654,268435456,[19,33,58,19,19,19,19,19]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid55 : StateValid aState55 :=
  verifyPolicyChunk aState55 [⟨aState52,aValid52⟩,⟨aState54,aValid54⟩,⟨aState53,aValid53⟩]
    (explicitPolicy aPrices55) 0 0 (by decide +kernel)

private def aState56 : State := (32,699007,309485009821345068724781056,[699007,15583,71,823,154591,524221])
private def aPrices56 : Array LocalPrices := #[
  ⟨1994623,8509559,16777216,[4,17,4,4,4,4]⟩,
  ⟨1994623,24938663,134217728,[11,11,11,11,135,13]⟩,
  ⟨22368223,22368223,67108864,[7,7,7,7,7,7]⟩,
  ⟨22368223,54560179,134217728,[5,5,5,5,5,13]⟩,
  ⟨22368223,99758181,536870912,[11,11,11,11,49,11]⟩,
  ⟨22368223,1963747368,17179869184,[18,231,18,18,1537,18]⟩,
  ⟨22368223,22368223,8388608,[1,1,1,1,1,1]⟩,
  ⟨22368223,35155739,268435456,[16,16,16,16,25,16]⟩,
  ⟨1994623,15252562,67108864,[9,9,9,9,68,9]⟩,
  ⟨2473453,38343778,1073741824,[869,57,57,469,57,97]⟩,
  ⟨4425571,22281752,268435456,[25,25,121,25,25,25]⟩,
  ⟨22368223,30474756,134217728,[9,9,9,9,13,9]⟩,
  ⟨255311743,255311743,536870912,[5,5,5,5,5,5]⟩,
  ⟨255311743,726204014,1073741824,[3,9,3,3,3,3]⟩,
  ⟨22368223,24320139,268435456,[23,23,23,23,25,23]⟩,
  ⟨22368223,37557529,268435456,[15,15,25,15,15]⟩,
  ⟨2473453,84292375,536870912,[13,49,13,13,13,435]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid56 : StateValid aState56 :=
  verifyPolicyChunk aState56 []
    (explicitPolicy aPrices56) 0 0 (by decide +kernel)

private def aState57 : State := (31,1236727,1267650600228229401496703205376,[1236727,283111,127,15583,262111,1163263])
private def aPrices57 : Array LocalPrices := #[
  ⟨9059551,39865929,134217728,[7,30,7,7,7,7]⟩,
  ⟨148897663,148897663,67108864,[1,1,1,1,1,1]⟩,
  ⟨4727500831,204912790674,1099511627776,[11,406,11,11,60,11]⟩,
  ⟨36254254657,55508275728,137438953472,[5,5,8,5,5,5]⟩,
  ⟨296863367167,504218342164,2199023255552,[9,9,9,9,9,9,15]⟩,
  ⟨549686607871,9218023060975,140737488355328,[31,238,31,513,31,31]⟩,
  ⟨10293363703807,10293363703807,2199023255552,[1,1,1,1,1,1]⟩,
  ⟨10293363703807,10293363703807,35184372088832,[7,7,7,7,7,7]⟩,
  ⟨314128657,3747590940,34359738368,[19,19,19,218,119,19]⟩,
  ⟨579811327,2239899272,4294967296,[4,4,15,4,4,4]⟩,
  ⟨628257313,4176566738,34359738368,[110,17,17,17,17]⟩,
  ⟨628257313,31454800324,137438953472,[15,9,9,9,438]⟩,
  ⟨579811327,5438252894,68719476736,[26,26,238,33,26,34]⟩,
  ⟨2147483647,4356455957,8589934592,[4,5,4,4,4]⟩,
  ⟨2147483647,16168811403,274877906944,[35,35,35,35,135]⟩,
  ⟨2147483647,22375070111,274877906944,[30,25,25,135,25]⟩,
  ⟨18553962463,19160600419,137438953472,[15,15,15,15,15]⟩,
  ⟨18553962463,37152772554,274877906944,[15,30,15,15,15]⟩,
  ⟨80416936063,97849204806,1099511627776,[23,23,23,23,23,28]⟩,
  ⟨80416936063,178306753160,1099511627776,[13,28,13,13,13,13]⟩,
  ⟨1150563103,1299519814685,35184372088832,[2154,129,59264,1897,55,55]⟩,
  ⟨549686607871,1604327837881,8796093022208,[11,11,11,33,11]⟩,
  ⟨4261412863,11699421626,34359738368,[6,6,6,17,6,6]⟩,
  ⟨4261412863,27496317890,68719476736,[5,5,5,33,5,5,8]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid57 : StateValid aState57 :=
  verifyPolicyChunk aState57 []
    (explicitPolicy aPrices57) 0 0 (by decide +kernel)

private def aState58 : State := (31,1048573,162259276829213363391578010288128,[1048573,154591,823,71,15583,262111,699007])
private def aPrices58 : Array LocalPrices := #[
  ⟨1994623,43007420,536870912,[25,25,25,25,539,25,49]⟩,
  ⟨4425571,292355926,2147483648,[15,193,15,968,15,15,15]⟩,
  ⟨22368223,115322940,1073741824,[19,19,21,19,19,19,97]⟩,
  ⟨22368223,1313719164,17179869184,[135,27,27,27,27,1537,27]⟩,
  ⟨1191032383,1191032383,536870912,[1,1,1,1,1,1,1]⟩,
  ⟨4425571,42153657,268435456,[13,25,13,121,13,13,13]⟩,
  ⟨22368223,57874416,536870912,[19,19,19,19,19,49,19]⟩,
  ⟨22368223,29161520,268435456,[19,25,19,19,19,19,19]⟩,
  ⟨148897663,288905559,2147483648,[17,15,15,15,15,15,29]⟩,
  ⟨255311743,1611879882,8589934592,[11,11,11,17,11,11,68]⟩,
  ⟨1017827143,1653147892,8589934592,[11,11,11,17,11,11,11]⟩,
  ⟨1017827143,3413982713,68719476736,[41,49,41,135,41,65,41]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid58 : StateValid aState58 :=
  verifyPolicyChunk aState58 []
    (explicitPolicy aPrices58) 0 0 (by decide +kernel)

private def aState59 : State := (32,1048573,1267650600228229401496703205376,[1048573,262111,15583,127,43,71,823,154591])
private def aPrices59 : Array LocalPrices := #[
  ⟨1685503,30056905,134217728,[9,9,135,29,9,9,160,9]⟩,
  ⟨1994623,15828336,134217728,[17,17,29,17,135,17,17]⟩,
  ⟨4425571,16466616,134217728,[17,17,17,32,17,29,17]⟩,
  ⟨4425571,49624401,268435456,[11,15,121,11,11,11,11]⟩,
  ⟨9233407,30775747,134217728,[9,9,29,9,9,9,9]⟩,
  ⟨36238303,68767390,33554432,[1,1,1,1,1,2,1]⟩,
  ⟨36238303,126275000,536870912,[9,9,30,9,9,9]⟩,
  ⟨36238303,36238303,8388608,[1,1,1,1,1,1,1]⟩,
  ⟨36238303,36238303,16777216,[1,1,1,1,1,1,1]⟩,
  ⟨36238303,55955354,134217728,[5,8,5,5,5,5,5]⟩,
  ⟨1994623,17359545,16777216,[2,2,2,3,2,17,2,2]⟩,
  ⟨2473453,84768659,536870912,[435,13,13,13,86,13,13,13]⟩,
  ⟨11184127,31063428,134217728,[9,9,9,23,9,9,9,9]⟩,
  ⟨11184127,148750083,1073741824,[15,15,15,169,24,15,15,15]⟩,
  ⟨11184127,38100676,536870912,[29,29,94,29,29,29,29,29]⟩,
  ⟨90166183,217968324,536870912,[5,5,5,5,5,8,8,5]⟩,
  ⟨2147483647,27711700884,68719476736,[5,5,5,5,5,5,34]⟩,
  ⟨4084987903,10513352350,137438953472,[27,68,27,27,27,27,27]⟩,
  ⟨4084987903,18791026337,137438953472,[15,15,15,15,15,15,68,15]⟩,
  ⟨90166183,96336193,1073741824,[23,23,23,23,23,23,23,23]⟩,
  ⟨148897663,163171934,2147483648,[27,27,29,27,27,27,27]⟩,
  ⟨148897663,345798683,2147483648,[13,13,13,13,13,29,13]⟩,
  ⟨1994623,78533293,536870912,[14,14,14,539,78,19,14,14]⟩,
  ⟨2473453,18981683,268435456,[218,29,118,47,29,29,29,29]⟩,
  ⟨4425571,15384980,67108864,[9,9,9,27,11,9,9,9]⟩,
  ⟨9233407,20128330,67108864,[7,7,7,7,11,7,7,7]⟩,
  ⟨9233407,48274691,536870912,[23,23,23,23,116,23,23,23]⟩,
  ⟨4425571,33343743,536870912,[33,242,96,33,33,33,33,33]⟩,
  ⟨2473453,28115183,134217728,[10,10,10,29,10,10,10,109]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid59 : StateValid aState59 :=
  verifyPolicyChunk aState59 []
    (explicitPolicy aPrices59) 0 0 (by decide +kernel)

private def aState60 : State := (32,699007,81129638414606681695789005144064,[699007,262111,15583,71,823,154591,524287])
private def aPrices60 : Array LocalPrices := #[
  ⟨1994623,10054994,33554432,[7,7,34,7,7,7,7]⟩,
  ⟨1994623,38311265,536870912,[29,65,29,29,539,29,49]⟩,
  ⟨16777183,23452796,268435456,[23,25,23,23,23,33,23]⟩,
  ⟨16777183,127989046,1073741824,[17,17,129,21,17,17,97]⟩,
  ⟨22368223,117654877,1073741824,[19,19,19,19,19,97,19]⟩,
  ⟨22368223,292326777,2147483648,[15,15,193,15,15,29,17]⟩,
  ⟨22368223,2325659646,17179869184,[15,231,15,15,15,1537,15]⟩,
  ⟨148897663,330225742,4294967296,[27,27,27,27,27,58,27]⟩,
  ⟨2147483647,2147483647,2147483648,[3,3,3,3,3,3,3]⟩,
  ⟨2147483647,4400764760,8589934592,[4,4,4,4,4,4,7]⟩,
  ⟨16777183,17258662,33554432,[4,4,4,4,4,5,4]⟩,
  ⟨16777183,54747548,268435456,[10,10,33,10,10,25,10]⟩,
  ⟨1994623,18393972,134217728,[15,17,15,15,135,15,15]⟩,
  ⟨2473453,135791442,4294967296,[3473,513,64,1871,71,64,385]⟩,
  ⟨4425571,30551494,268435456,[18,25,18,121,18,33,18]⟩,
  ⟨16777183,44179671,536870912,[25,25,65,25,25,49,25]⟩,
  ⟨255311743,255311743,1073741824,[9,9,9,9,9,9,9]⟩,
  ⟨255311743,845623595,8589934592,[21,68,21,21,21,21,21]⟩,
  ⟨1191032383,1814928869,17179869184,[19,19,29,19,19,19,19]⟩,
  ⟨1191032383,3707470678,34359738368,[19,19,19,19,56,19,19]⟩,
  ⟨16777183,32321678,268435456,[17,33,17,17,17,25,17]⟩,
  ⟨16777183,70499107,1073741824,[31,31,97,31,129,31]⟩,
  ⟨16777183,16777183,67108864,[9,9,9,9,9,9,9]⟩,
  ⟨16777183,25769153,268435456,[21,33,21,21,21,25,21]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid60 : StateValid aState60 :=
  verifyPolicyChunk aState60 [⟨aState58,aValid58⟩]
    (explicitPolicy aPrices60) 0 0 (by decide +kernel)

private def aState61 : State := (33,524287,633825300114114700748351602688,[524287,154591,823,71,43,127,15583,262111])
private def aPrices61 : Array LocalPrices := #[
  ⟨1685503,8538353,16777216,[4,4,20,4,4,4,17,4]⟩,
  ⟨1994623,11978277,134217728,[109,23,135,29,23,23,23,23]⟩,
  ⟨1994623,36917999,536870912,[30,65,30,30,87,539,30,435]⟩,
  ⟨1994623,7189327,67108864,[19,19,68,19,19,19,19]⟩,
  ⟨1994623,13036216,134217728,[21,21,21,21,135,21,21]⟩,
  ⟨2473453,41393516,268435456,[218,15,13,13,13,33,13]⟩,
  ⟨16777183,21746562,134217728,[13,13,17,13,13,13,13]⟩,
  ⟨16777183,66529155,1073741824,[33,60,33,33,129,33,33]⟩,
  ⟨2473453,13606066,67108864,[55,10,31,10,10,10,10]⟩,
  ⟨2473453,20967537,134217728,[13,13,13,29,13,17,109]⟩,
  ⟨1685503,158718347,4294967296,[344,55,4307,55,5097,55,513]⟩,
  ⟨2473453,15172886,67108864,[55,9,9,9,9,9,9]⟩,
  ⟨2473453,168356669,1073741824,[13,86,13,13,13,129,869]⟩,
  ⟨16777183,27492919,134217728,[10,10,17,10,10,11,10]⟩,
  ⟨16777183,2787862332,34359738368,[25,25,2748,25,25,4097,270]⟩,
  ⟨2473453,59676462,536870912,[18,43,18,18,18,65,435]⟩,
  ⟨1994623,26149421,268435456,[21,21,21,21,270,21,22]⟩,
  ⟨25010143,25010143,33554432,[3,3,3,3,3,3,3]⟩,
  ⟨25010143,49156241,268435456,[11,11,11,11,11,11,22]⟩,
  ⟨25010143,75093607,536870912,[15,15,15,15,15,43,15]⟩,
  ⟨25010143,150151631,1073741824,[15,15,15,15,15,86,15]⟩,
  ⟨25010143,25010143,8388608,[1,1,1,1,1,1,1]⟩,
  ⟨25010143,34598020,33554432,[2,2,2,2,2,3,2]⟩,
  ⟨1685503,21594095,268435456,[25,25,270,40,25,319,25,33]⟩,
  ⟨2473453,11981555,134217728,[109,23,23,24,23,23,23,23]⟩,
  ⟨2473453,27176990,134217728,[10,10,10,10,22,10,17,109]⟩,
  ⟨11184127,18401129,134217728,[15,15,17,24,15,15,15,15]⟩,
  ⟨11184127,38065963,536870912,[29,29,29,29,85,29,65,29]⟩,
  ⟨2473453,22009653,268435456,[25,25,25,43,25,25,33,218]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid61 : StateValid aState61 :=
  verifyPolicyChunk aState61 [⟨aState59,aValid59⟩,⟨aState60,aValid60⟩]
    (explicitPolicy aPrices61) 0 0 (by decide +kernel)

private def aState62 : State := (33,283111,9671406556917033397649408,[283111,154591,71,127,15583,262111])
private def aPrices62 : Array LocalPrices := #[
  ⟨1994623,9974366,134217728,[30,27,29,27,135,27]⟩,
  ⟨4425571,10611349,67108864,[13,13,16,13,15,15]⟩,
  ⟨4425571,32552771,268435456,[17,60,121,17,17,17]⟩,
  ⟨9059551,21768334,268435456,[25,60,57,25,25,25]⟩,
  ⟨9059551,1182309355,17179869184,[30,30,3704,30,3793,135]⟩,
  ⟨1994623,3081670979,34359738368,[462,23,34453,23,23,7586]⟩,
  ⟨9233407,262101940,2147483648,[17,17,464,17,17,17]⟩,
  ⟨579811327,579811327,134217728,[1,1,1,1,1]⟩,
  ⟨289905631,289905631,67108864,[1,1,1,1,1,1]⟩,
  ⟨289905631,289905631,134217728,[1,1,1,1,1]⟩,
  ⟨16777183,88764835,1073741824,[129,25,25,25,25,25,25]⟩,
  ⟨579811327,579811327,134217728,[1,1,1,1,1,1]⟩,
  ⟨16777183,284309003,4294967296,[31,31,31,31,31,513]⟩,
  ⟨16777183,374196754,4294967296,[30,23,23,23,23,23,513]⟩,
  ⟨289905631,289905631,134217728,[1,1,1,1,1,1]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid62 : StateValid aState62 :=
  verifyPolicyChunk aState62 [⟨aState57,aValid57⟩]
    (explicitPolicy aPrices62) 0 0 (by decide +kernel)

private def aState63 : State := (27,148897663,87112285931760246646623899502532662132736,[148897663,1236727,1048573,127,283111,1048447,1994623])
private def aPrices63 : Array LocalPrices := #[
  ⟨579811327,11802745537,274877906944,[47,47,257,130,949,65,135]⟩,
  ⟨2147477503,5918444499,34359738368,[12,17,12,12,33,12]⟩,
  ⟨2147483647,13235786177,137438953472,[21,21,21,21,33,68]⟩,
  ⟨2147483647,50876486486,549755813888,[22,270,129,30,22,22]⟩,
  ⟨2147483647,16605828586,137438953472,[17,17,17,33,68,17]⟩,
  ⟨4084987903,7311822078,34359738368,[10,10,17,10,10,10]⟩,
  ⟨4084987903,12987291397,68719476736,[11,11,11,17,34,11,11]⟩,
  ⟨4084987903,70097986238,1099511627776,[32,539,257,32,32,119]⟩,
  ⟨8588877823,62374383473,274877906944,[9,30,9,65,9,9]⟩,
  ⟨18553962463,81310367607,274877906944,[7,7,7,7,30,7]⟩,
  ⟨80416936063,106025404581,549755813888,[11,11,11,11,14,11]⟩,
  ⟨80416936063,207459960248,1099511627776,[11,11,28,11,11,11]⟩,
  ⟨137422045183,857024075743,8796093022208,[21,21,21,129,21,21,21]⟩,
  ⟨137422045183,5164417922374,17592186044416,[7,7,7,7,257,7,7]⟩,
  ⟨8588877823,77967217101,1099511627776,[29,119,29,29,257,29,29]⟩,
  ⟨18553962463,98321442212,1099511627776,[23,28,23,23,23,119,23]⟩,
  ⟨80416936063,125301236483,549755813888,[9,9,9,9,9,14,9]⟩,
  ⟨80416936063,245174154995,1099511627776,[9,9,28,9,9,9,9]⟩,
  ⟨2147477503,14354705262,274877906944,[39,65,39,130,257,39,39]⟩,
  ⟨2147477503,48616277668,549755813888,[23,23,23,513,129,34]⟩,
  ⟨4260888607,10452622204,137438953472,[27,27,27,27,65,33,27]⟩,
  ⟨4260888607,17912485177,137438953472,[16,16,33,65,16,16,16]⟩,
  ⟨8588877823,25189167254,137438953472,[11,15,11,11,11,33,11,11]⟩,
  ⟨18553962463,25273675624,137438953472,[11,11,11,11,11,15,11]⟩,
  ⟨8588877823,46289484087,274877906944,[12,12,17,65,12,12,30,12]⟩,
  ⟨4260888607,21457336124,137438953472,[13,13,33,65,13,13,13,15]⟩,
  ⟨32679903103,38904133596,274877906944,[15,15,15,15,15,17]⟩,
  ⟨32679903103,73505977923,549755813888,[15,34,30,15,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid63 : StateValid aState63 :=
  verifyPolicyChunk aState63 []
    (explicitPolicy aPrices63) 0 0 (by decide +kernel)

private def aState64 : State := (29,1236727,5316911983139663491615228241121378304,[1236727,1048573,127,15583,283111,1048447,1163263])
private def aPrices64 : Array LocalPrices := #[
  ⟨9059551,47057776,67108864,[3,3,3,3,15,3,3]⟩,
  ⟨148897663,148897663,1073741824,[15,15,15,15,15,15,15]⟩,
  ⟨4260888607,149106789348,1099511627776,[15,15,517,59,257,15,15]⟩,
  ⟨8588877823,133694131157,1099511627776,[17,17,60,257,17,17,17]⟩,
  ⟨37820006647,96005272757,274877906944,[15,6,6,6,6,6]⟩,
  ⟨296863367167,296863367167,137438953472,[1,1,1,1,1,1]⟩,
  ⟨296863367167,467268504946,2199023255552,[10,15,10,10,10,10]⟩,
  ⟨36254254657,120953896169,1099511627776,[19,19,61,19,19,19]⟩,
  ⟨36254254657,142965235385,1099511627776,[16,16,61,17,16,16,16]⟩,
  ⟨296863367167,487768853770,4398046511104,[19,19,19,19,19,30,19]⟩,
  ⟨296863367167,61302346013686,562949953421312,[19,19,3793,19,19,19]⟩,
  ⟨8588877823,160599604377,549755813888,[7,7,30,129,7,7,7,7]⟩,
  ⟨37820006647,113459535222,274877906944,[15,5,5,5,5,5,5]⟩,
  ⟨296863367167,296863367167,137438953472,[1,1,1,1,1,1,1]⟩,
  ⟨296863367167,552197002456,274877906944,[1,2,1,1,1,1,1]⟩,
  ⟨36254254657,143006079838,549755813888,[8,8,8,31,8,8,8]⟩,
  ⟨36254254657,168385259747,2199023255552,[27,27,27,121,33,27,27,27]⟩,
  ⟨296863367167,562783738447,274877906944,[1,1,1,1,1,1,2,1]⟩,
  ⟨1187453468671,2386028338924,17592186044416,[15,15,30,15,15,15,15]⟩,
  ⟨8796067856383,8796067856383,2199023255552,[1,1,1,1,1,1,1]⟩,
  ⟨314128657,5330046426,34359738368,[17,13,13,119,218,33,13]⟩,
  ⟨579811327,2519638583,8589934592,[7,7,9,7,30,7,7]⟩,
  ⟨628257313,5838481758,34359738368,[110,12,12,12,33,12]⟩,
  ⟨2147477503,3675485422,34359738368,[19,19,33,19,19,19]⟩,
  ⟨2147477503,7359202695,68719476736,[19,19,19,65,19,19]⟩,
  ⟨148897663,672702073,4294967296,[13,58,15,13,28,13,13]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid64 : StateValid aState64 :=
  verifyPolicyChunk aState64 [⟨aState63,aValid63⟩]
    (explicitPolicy aPrices64) 0 0 (by decide +kernel)

private def aState65 : State := (32,1048447,20282409603651670423947251286016,[1048447,283111,15583,127,71,154591,524287])
private def aPrices65 : Array LocalPrices := #[
  ⟨1994623,9971937,134217728,[129,30,135,29,27,27,27]⟩,
  ⟨2096893,10605821,67108864,[13,13,13,13,13,15,65]⟩,
  ⟨2473453,33727544,268435456,[218,16,60,16,16,33,16]⟩,
  ⟨9059551,17950587,134217728,[15,15,17,15,15,30,15]⟩,
  ⟨9059551,47356119,536870912,[23,119,23,23,65,23,23]⟩,
  ⟨9059551,18651027,134217728,[15,15,17,15,30,15,15]⟩,
  ⟨9059551,80891518,1073741824,[27,27,238,27,129,27,27]⟩,
  ⟨148897663,191862555,2147483648,[23,23,29,23,23,23,23]⟩,
  ⟨255311743,849984135,8589934592,[21,29,30,21,21,68,21]⟩,
  ⟨255311743,2462483991,8589934592,[7,7,68,32,30,7,7]⟩,
  ⟨9059551,52563900,536870912,[21,21,119,21,65,21,21]⟩,
  ⟨2096893,21146891,268435456,[26,257,60,26,26,33,26]⟩,
  ⟨2473453,11238242,67108864,[55,12,31,12,12,15,12]⟩,
  ⟨2473453,16457059,134217728,[17,17,30,29,17,17,109]⟩,
  ⟨9059551,12763059,67108864,[11,11,11,15,11,15,11]⟩,
  ⟨9059551,24497490,134217728,[11,11,30,29,11,17,11]⟩,
  ⟨2473453,23242558,536870912,[47,119,129,47,115,65,435]⟩,
  ⟨2096893,17677889,268435456,[31,31,121,31,31,60,257]⟩,
  ⟨4425571,13636314,67108864,[10,10,15,16,10,15,10]⟩,
  ⟨4425571,40678204,536870912,[27,27,242,27,27,119,27]⟩,
  ⟨4425571,56380480,536870912,[20,20,242,20,20,119,20]⟩,
  ⟨9059551,279996536,4294967296,[31,949,31,927,31,31,31]⟩,
  ⟨9059551,384581386,4294967296,[23,23,23,23,949,23]⟩,
  ⟨9059551,26569750,268435456,[21,21,57,21,60,21,21]⟩,
  ⟨9233407,78795842,268435456,[7,7,7,58,7,7,7]⟩,
  ⟨9233407,225816569,2147483648,[20,20,20,453,20,20,20]⟩,
  ⟨9059551,1357328881,17179869184,[26,26,3793,3622,100,26,135]⟩,
  ⟨2096893,154361941,1073741824,[15,1025,238,14,14,14,14]⟩,
  ⟨9059551,22991721,33554432,[3,3,3,3,8,3,3]⟩,
  ⟨9059551,120890532,536870912,[9,9,119,9,9,9,9]⟩,
  ⟨2096893,39753980,536870912,[28,513,119,115,28,28,28]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid65 : StateValid aState65 :=
  verifyPolicyChunk aState65 [⟨aState64,aValid64⟩]
    (explicitPolicy aPrices65) 0 0 (by decide +kernel)

private def aState66 : State := (34,524287,19807040628566084398385987584,[524287,15583,127,43,71,823,8191,154591])
private def aPrices66 : Array LocalPrices := #[
  ⟨1132447,4903175,67108864,[28,68,28,39,116,80,28,109]⟩,
  ⟨1132447,15323378,268435456,[36,435,36,430,462,45,36,270]⟩,
  ⟨1163263,12200768,268435456,[45,435,45,319,462,270,45]⟩,
  ⟨1236727,19012746,536870912,[513,65,539,57,638,869,57]⟩,
  ⟨1685503,8380740,134217728,[33,33,33,160,33,135,129]⟩,
  ⟨1994623,13559381,134217728,[109,129,135,20,20,20,20]⟩,
  ⟨2096893,14308229,134217728,[19,19,19,60,19,129,109]⟩,
  ⟨2096893,19712256,134217728,[14,109,129,14,14,14,14]⟩,
  ⟨1685503,68499039,1073741824,[32,1025,1077,1275,32,97,32]⟩,
  ⟨2096893,13727461,67108864,[55,10,10,10,10,65,10]⟩,
  ⟨2096893,93109537,2147483648,[47,47,2049,47,193,47,1737]⟩,
  ⟨2473453,19759812,67108864,[7,55,7,7,7,7,7]⟩,
  ⟨2473453,134593856,536870912,[8,8,8,49,8,435,8]⟩,
  ⟨2096893,46388034,1073741824,[47,47,1025,47,97,47,869]⟩,
  ⟨1685503,7742697,67108864,[18,18,18,80,68,18,65]⟩,
  ⟨1994623,11886914,134217728,[109,129,23,135,23,23,23]⟩,
  ⟨2096893,9628379,33554432,[7,7,7,7,7,33,28]⟩,
  ⟨2096893,16784336,134217728,[16,109,129,17,16,16,16]⟩,
  ⟨1236727,6680452,67108864,[21,68,21,80,21,109,21]⟩,
  ⟨1236727,19450595,134217728,[14,14,218,14,160,135,14]⟩,
  ⟨1048573,13566625,268435456,[40,435,40,319,40,270,513]⟩,
  ⟨1236727,12908445,134217728,[129,21,135,21,160,218,21]⟩,
  ⟨1685503,7400582,134217728,[37,37,37,160,37,135,129]⟩,
  ⟨1994623,11099188,134217728,[109,129,135,25,25,25,25]⟩,
  ⟨1994623,60869957,1073741824,[36,36,86,36,1077,1025,869]⟩,
  ⟨1236727,5011533,67108864,[65,109,80,27,27,27,68,27]⟩,
  ⟨1163263,18489189,536870912,[59,65,539,59,924,869,513]⟩,
  ⟨1236727,9302937,134217728,[29,29,135,29,29,160,218,129]⟩,
  ⟨1236727,10399962,134217728,[26,135,28,26,26,160,218,129]⟩,
  ⟨1236727,7601471,67108864,[18,65,109,18,18,68,18]⟩,
  ⟨1236727,32249578,268435456,[17,17,270,17,435,257,17]⟩,
  ⟨1685503,6826988,33554432,[10,33,10,40,10,10,34,10]⟩,
  ⟨1994623,9121045,67108864,[55,15,68,15,15,15,65,15]⟩,
  ⟨1994623,19689619,268435456,[28,28,257,47,28,270,28,218]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid66 : StateValid aState66 :=
  verifyPolicyChunk aState66 []
    (explicitPolicy aPrices66) 0 0 (by decide +kernel)

private def aState67 : State := (34,262111,1208925819614629174706176,[262111,15583,127,43,71,823,154591])
private def aPrices67 : Array LocalPrices := #[
  ⟨1236727,5012137,33554432,[14,34,14,14,14,40,55]⟩,
  ⟨1685503,7225833,67108864,[19,19,80,19,19,19,68]⟩,
  ⟨1994623,9847234,67108864,[55,68,15,14,14,14,14]⟩,
  ⟨1994623,25304755,268435456,[22,22,22,22,47,270,218]⟩,
  ⟨1994623,6084037,67108864,[23,68,23,23,23,23]⟩,
  ⟨1994623,11011790,134217728,[25,25,25,25,135,25]⟩,
  ⟨2473453,27996938,134217728,[109,10,10,10,10,10]⟩,
  ⟨36238303,36238303,8388608,[1,1,1,1,1,1]⟩,
  ⟨36238303,39666480,134217728,[7,8,7,7,7,7]⟩,
  ⟨2473453,11127703,134217728,[109,25,61,25,25,25]⟩,
  ⟨2473453,16196396,134217728,[17,17,29,17,17,109]⟩,
  ⟨1685503,40060356,536870912,[43,539,27,638,27,27]⟩,
  ⟨2473453,12841984,67108864,[55,11,11,11,11,11]⟩,
  ⟨2473453,50160087,268435456,[11,22,11,11,11,218]⟩,
  ⟨25010143,25010143,33554432,[3,3,3,3,3,3]⟩,
  ⟨25010143,83609940,536870912,[13,13,43,13,13,13]⟩,
  ⟨2473453,32516704,268435456,[17,22,17,17,17,218]⟩,
  ⟨1685503,16602987,268435456,[33,270,40,33,319,33,33]⟩,
  ⟨1994623,121403403,1073741824,[869,18,18,187,18,1077,18]⟩,
  ⟨2473453,21198859,134217728,[13,13,13,23,13,13,109]⟩,
  ⟨11184127,15887828,134217728,[17,17,17,24,17,17,17]⟩,
  ⟨11184127,29183147,268435456,[19,19,19,45,19,19,19]⟩,
  ⟨1236727,18612472,268435456,[29,435,319,29,270,29]⟩,
  ⟨1685503,7744154,33554432,[9,9,34,40,9,9]⟩,
  ⟨1994623,11890359,134217728,[109,23,23,135,23,23]⟩,
  ⟨1994623,173276482,2147483648,[25,29,25,2154,193,1737]⟩,
  ⟨1236727,12914495,134217728,[21,218,160,21,135,21]⟩,
  ⟨1163263,18274718,134217728,[15,218,231,15,135,15]⟩,
  ⟨1236727,9305290,134217728,[29,218,160,29,29,135,29]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid67 : StateValid aState67 :=
  verifyPolicyChunk aState67 [⟨aState56,aValid56⟩,⟨aState55,aValid55⟩,⟨aState62,aValid62⟩,⟨aState61,aValid61⟩]
    (explicitPolicy aPrices67) 0 0 (by decide +kernel)

private def aState68 : State := (33,1048447,77371252455336267181195264,[1048447,144271,823,43,15583,154591])
private def aPrices68 : Array LocalPrices := #[
  ⟨2096893,17387489,67108864,[65,8,8,8,8,8]⟩,
  ⟨36238303,36238303,8388608,[1,1,1,1,1]⟩,
  ⟨36238303,46699405,67108864,[3,3,3,3,4]⟩,
  ⟨36238303,41717772,268435456,[13,13,13,13,15]⟩,
  ⟨53179303,53179303,8388608,[1,1,1,1,1,1]⟩,
  ⟨53179303,53179303,16777216,[1,1,1,1,1,1]⟩,
  ⟨53179303,271760800,1073741824,[8,8,26,15,8,9]⟩,
  ⟨53179303,53179303,16777216,[1,1,1,1,1,1]⟩,
  ⟨2096893,113834118,1073741824,[19,38,19,19,19,1025]⟩,
  ⟨102598471,102598471,8388608,[1,1,1,1,1,1]⟩,
  ⟨102598471,102598471,16777216,[1,1,1,1,1,1]⟩,
  ⟨255311743,255311743,33554432,[1,1,1,1,1,1]⟩,
  ⟨144953257,144953257,33554432,[1,1,1,1,1,1]⟩,
  ⟨102598471,102598471,33554432,[1,1,1,1,1,1]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid68 : StateValid aState68 :=
  verifyPolicyChunk aState68 []
    (explicitPolicy aPrices68) 0 0 (by decide +kernel)

private def aState69 : State := (34,154591,604462909807314587353088,[154591,15583,43,823,8191,144271])
private def aPrices69 : Array LocalPrices := #[
  ⟨1685503,27422255,134217728,[10,135,10,160,10,10]⟩,
  ⟨2473453,11914281,134217728,[109,23,23,23,23,23]⟩,
  ⟨2473453,33173076,268435456,[17,17,17,17,17,218]⟩,
  ⟨45083263,45083263,16777216,[1,1,1,1,1,1]⟩,
  ⟨45083263,47527944,67108864,[3,3,3,3,3,3]⟩,
  ⟨2473453,25774038,268435456,[21,21,21,21,21,218]⟩,
  ⟨1994623,13516941,33554432,[5,5,5,34,5]⟩,
  ⟨36238303,36238303,8388608,[1,1,1,1,1]⟩,
  ⟨36238303,36238303,16777216,[1,1,1,1,1]⟩,
  ⟨36238303,36238303,16777216,[1,1,1,1,1]⟩,
  ⟨2147483647,28078024966,68719476736,[5,5,5,5,34]⟩,
  ⟨16777183,24165506,268435456,[33,23,23,23,23,23,23]⟩,
  ⟨45083263,257077396,2147483648,[17,17,17,94,17,17,17]⟩,
  ⟨144953257,571507120,4294967296,[16,16,16,59,16,16,16]⟩,
  ⟨2147483647,2147483647,536870912,[1,1,1,1,1,1]⟩,
  ⟨425434423,812518315,4294967296,[21,11,11,11,11,11]⟩,
  ⟨16777183,1003063132,17179869184,[135,35,756,35,35,35,2049]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid69 : StateValid aState69 :=
  verifyPolicyChunk aState69 [⟨aState68,aValid68⟩]
    (explicitPolicy aPrices69) 0 0 (by decide +kernel)

private def aState70 : State := (31,1994623,664613997892457936451903530140172288,[1994623,524221,131071,823,71,43,127,4831,524287])
private def aPrices70 : Array LocalPrices := #[
  ⟨19633183,195867411,1073741824,[11,11,56,11,11,11,109,11,11]⟩,
  ⟨44606594047,407845838293,4398046511104,[65,22,113,22,118,71,22,33,22]⟩,
  ⟨91608668191,605030116138,8796093022208,[30,33,65,191,30,30,129]⟩,
  ⟨74216112127,465462344337,4398046511104,[19,19,24,96,19,19,65]⟩,
  ⟨137437872127,812733825403,4398046511104,[11,65,11,11,30,11,11]⟩,
  ⟨137437872127,1010558970012,8796093022208,[18,18,18,129,18]⟩,
  ⟨137437872127,1670283692190,17592186044416,[22,22,22,22,257,22]⟩,
  ⟨137437872127,1415718814321,8796093022208,[13,13,13,13,13,129,13]⟩,
  ⟨67108351,160678654,1073741824,[14,14,14,14,14,33,14,14]⟩,
  ⟨67108351,435647259,2147483648,[10,17,10,65,10,10,10,10]⟩,
  ⟨37224163,146703311,1073741824,[15,15,15,26,15,33,15,15]⟩,
  ⟨37224163,337356984,2147483648,[13,17,13,114,13,13,13,13]⟩,
  ⟨37224163,556255613,2147483648,[8,17,8,114,8,8,8,8]⟩,
  ⟨67108351,3951692313,68719476736,[35,35,53,35,2049,35,539,35]⟩,
  ⟨255311743,7066869526,34359738368,[231,10,270,10,10,10,10]⟩,
  ⟨19633183,1473308147,17179869184,[24,1595,156,24,47,24,877,24,135]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid70 : StateValid aState70 :=
  verifyPolicyChunk aState70 []
    (explicitPolicy aPrices70) 0 0 (by decide +kernel)

private def aState71 : State := (32,524287,5192296858534827628530496329220096,[524287,15583,4831,127,43,71,823,131071,524221])
private def aPrices71 : Array LocalPrices := #[
  ⟨9233407,36077061,268435456,[33,15,15,48,15,15,15,15,15]⟩,
  ⟨11184127,54449794,268435456,[10,10,10,10,21,28,10,33]⟩,
  ⟨33292033,210094870,2147483648,[27,21,123,21,21,21,21,21,21]⟩,
  ⟨144953257,683621004,4294967296,[13,13,13,13,59,13,13,13]⟩,
  ⟨144953257,3061520363,34359738368,[129,426,23,49,23,23,23,23]⟩,
  ⟨67108351,629009491,2147483648,[7,7,7,7,7,65,7,7]⟩,
  ⟨2147483647,2147483647,4294967296,[5,5,5,5,5,5,5,5]⟩,
  ⟨297793303,617896949,2147483648,[15,7,7,7,7,7,7]⟩,
  ⟨37224163,470648530,4294967296,[19,19,19,59,103,129,19,19]⟩,
  ⟨33292033,1821486374,17179869184,[19,19,19,122,235,19,911,19,19]⟩,
  ⟨144953257,711331960,8589934592,[25,107,25,25,25,25,25,25]⟩,
  ⟨1372301311,2122431660,17179869184,[17,17,25,17,17,17,17]⟩,
  ⟨1372301311,5081419770,17179869184,[15,7,7,7,25,7,7]⟩,
  ⟨2147483647,13219762387,68719476736,[11,11,11,11,11,11]⟩,
  ⟨144953257,22714416616,274877906944,[1025,25,25,3783,221,25,25,25]⟩,
  ⟨9233407,124924643,2147483648,[129,35,41,83,35,383,35,35,257]⟩,
  ⟨19633183,113540337,1073741824,[19,19,100,19,19,19,19,65]⟩,
  ⟨19633183,282899953,4294967296,[31,257,31,31,31,436,31,31]⟩,
  ⟨22368253,374378613,4294967296,[385,257,23,23,23,23,23]⟩,
  ⟨33554167,210431022,2147483648,[21,21,21,21,21,129,21]⟩,
  ⟨33554167,798582920,4294967296,[11,257,11,11,11,11,11]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid71 : StateValid aState71 :=
  verifyPolicyChunk aState71 [⟨aState70,aValid70⟩]
    (explicitPolicy aPrices71) 0 0 (by decide +kernel)

private def aState72 : State := (32,781567,2535301200456458802993406410752,[781567,15583,4831,127,823,131071,524221])
private def aPrices72 : Array LocalPrices := #[
  ⟨4194271,15525424,67108864,[9,9,9,9,9,33,9]⟩,
  ⟨4194271,50462424,536870912,[22,22,257,22,54,22,43]⟩,
  ⟨4194271,111379177,1073741824,[20,20,513,108,20,20,86]⟩,
  ⟨19633183,123482927,2147483648,[35,172,154,66,65,35,35]⟩,
  ⟨255311743,539223980,1073741824,[4,4,4,4,4,4,9]⟩,
  ⟨1073733343,40512537399,549755813888,[1025,270,28,28,511,28,28]⟩,
  ⟨3176288287,43756671706,274877906944,[17,13,13,170,13,13,13]⟩,
  ⟨32679903103,32679903103,68719476736,[5,5,5,5,5,5]⟩,
  ⟨120824005663,691621085288,4398046511104,[13,13,13,73,13,13,13]⟩,
  ⟨4183027597183,4183027597183,4398046511104,[3,3,3,3,3,3,3]⟩,
  ⟨120824005663,711748637532,8796093022208,[25,145,25,25,65,25,25]⟩,
  ⟨876785176543,10281463273592,70368744177664,[161,14,27,14,14,14]⟩,
  ⟨35184094183423,35184094183423,35184372088832,[3,3,3,3,3]⟩,
  ⟨1596345864330247,1596345864330247,281474976710656,[1,1,1,1,1,1]⟩,
  ⟨1596345864330247,1640400074195254,9007199254740992,[11,11,12,11,11,11]⟩,
  ⟨274842779647,8773813609907,140737488355328,[68,33,1025,33,33,33,33]⟩,
  ⟨4183027597183,14291674488781,35184372088832,[5,5,5,5,5,17]⟩,
  ⟨8522758417,55797736414,274877906944,[10,45,10,10,20,10,10,17]⟩,
  ⟨32679903103,106406892087,1099511627776,[21,68,21,21,21,21,21]⟩,
  ⟨32679903103,75901080310,549755813888,[15,34,15,15,15,15,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid72 : StateValid aState72 :=
  verifyPolicyChunk aState72 []
    (explicitPolicy aPrices72) 0 0 (by decide +kernel)

private def aState73 : State := (26,90166183,713623846352979940529142984724747568191373312,[90166183,19633183,1994623,1048573,823,1163263,33554167])
private def aPrices73 : Array LocalPrices := #[
  ⟨2147483647,17180072046,17179869184,[2,2,9,2,2,2,2]⟩,
  ⟨4084987903,20457401601,68719476736,[7,7,7,7,7,34,7]⟩,
  ⟨1767365082577,1767365082577,34359738368,[1,1,1,1,1,1,1]⟩,
  ⟨4084987903,94766986462,274877906944,[6,6,135,6,6,6]⟩,
  ⟨5066388562411,5066388562411,34359738368,[1,1,1,1,1,1]⟩,
  ⟨5790114738577,5790114738577,68719476736,[1,1,1,1,1,1,1]⟩,
  ⟨4084987903,75568503774,549755813888,[15,15,270,15,15,15,15]⟩,
  ⟨1960684439551,1960684439551,34359738368,[1,1,1,1,1,1,1,1]⟩,
  ⟨4084987903,88162558246,549755813888,[13,13,270,13,13,13,13,13]⟩,
  ⟨2147483647,46116069406,68719476736,[3,3,3,3,34,3,3]⟩,
  ⟨2147483647,48323501421,274877906944,[12,12,12,135,12,12]⟩,
  ⟨4084987903,10886439418,68719476736,[13,13,13,34,13,13]⟩,
  ⟨4084987903,22720840453,274877906944,[25,25,25,135,25,25,25]⟩,
  ⟨4084987903,12221476074,137438953472,[23,23,23,23,68,23,23]⟩,
  ⟨4084987903,19225517023,137438953472,[15,15,15,68,15,15]⟩,
  ⟨4084987903,104727660696,1099511627776,[21,21,539,21,21,21]⟩,
  ⟨6161634890812,6161634890812,68719476736,[1,1,1,1,1,1,1]⟩,
  ⟨4084987903,125671542537,549755813888,[9,9,9,270,9,9,9]⟩,
  ⟨4084987903,20785679471,68719476736,[7,7,7,34,7,7,7]⟩,
  ⟨4084987903,94110467620,137438953472,[3,3,3,3,68,3,3,3]⟩,
  ⟨4084987903,23983428229,34359738368,[3,3,3,17,3,3,3,3]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid73 : StateValid aState73 :=
  verifyPolicyChunk aState73 []
    (explicitPolicy aPrices73) 0 0 (by decide +kernel)

private def aState74 : State := (30,1994623,10889035741470030830827987437816582766592,[1994623,1048573,262111,4831,127,43,823,131071,1163263])
private def aPrices74 : Array LocalPrices := #[
  ⟨11184127,118025418,1073741824,[19,19,19,19,169,24,19,33,19]⟩,
  ⟨90166183,285315585,4294967296,[31,58,39,95,31,31,31,31,34]⟩,
  ⟨90166183,1208284935,17179869184,[33,135,29,380,29,159,29,29,231]⟩,
  ⟨1914730897,9027248286,137438953472,[31,68,129,31,31,139,31,31]⟩,
  ⟨32679903103,32679903103,8589934592,[1,1,1,1,1,1,1,1]⟩,
  ⟨32679903103,32679903103,137438953472,[9,9,9,9,9,9,9]⟩,
  ⟨137437872127,295235693784,2199023255552,[15,15,33,15,15,15,15]⟩,
  ⟨137437872127,937469435733,8796093022208,[19,19,19,33,19,129,19]⟩,
  ⟨137437872127,340646869261,2199023255552,[13,13,33,13,13,13,13,13]⟩,
  ⟨137437872127,1279306532211,8796093022208,[14,14,14,27,33,14,129,14]⟩,
  ⟨32679903103,32679903103,137438953472,[9,9,9,9,9,9,9,9]⟩,
  ⟨44957788423,448869963649,2199023255552,[10,10,33,98,60,10,10,10,10]⟩,
  ⟨73636292167,348238292527,2199023255552,[13,13,60,13,13,13,13,33,13]⟩,
  ⟨73636292167,603771325485,4398046511104,[15,15,65,119,17,15,15,15]⟩,
  ⟨32679903103,34591055916,34359738368,[2,2,2,2,2,2,2,2,3]⟩,
  ⟨148897663,659719437,8589934592,[27,68,27,27,27,27,116,27]⟩,
  ⟨148897663,1427538957,17179869184,[48,25,231,25,25,135,25]⟩,
  ⟨400162471,2502148398,17179869184,[33,85,14,14,14,17,14,14]⟩,
  ⟨1073733343,4869032224,68719476736,[29,29,34,65,29,29,29,129]⟩,
  ⟨2147477503,19617772043,274877906944,[29,29,29,29,29,257,29,29]⟩,
  ⟨2147483647,22420442959,137438953472,[13,13,13,13,13,13,13,13]⟩,
  ⟨2147483647,85935469999,549755813888,[13,34,13,46,13,13,13,13]⟩,
  ⟨400162471,30937638910,274877906944,[18,18,257,18,1092,18,283,513]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid74 : StateValid aState74 :=
  verifyPolicyChunk aState74 [⟨aState73,aValid73⟩]
    (explicitPolicy aPrices74) 0 0 (by decide +kernel)

private def aState75 : State := (31,1163263,85070591730234615865843651857942052864,[1163263,131071,823,43,127,4831,15583,262111,1048573])
private def aPrices75 : Array LocalPrices := #[
  ⟨4194271,92726000,1073741824,[24,513,24,85,108,24,24,24,24]⟩,
  ⟨11184127,4949176545,68719476736,[28,65,28,28,28,10791,1499,2049,924]⟩,
  ⟨2147483647,26555425666,274877906944,[21,21,23,130,21,21,21,21,21]⟩,
  ⟨4261412863,11914795427,34359738368,[6,6,6,6,6,6,17,6]⟩,
  ⟨4261412863,18277787729,274877906944,[31,31,130,31,31,31,31,31]⟩,
  ⟨4261412863,46297801047,68719476736,[3,3,3,3,3,3,33,3,3]⟩,
  ⟨4261412863,20714794443,137438953472,[14,14,65,14,14,14,14,14,14]⟩,
  ⟨4261412863,12918813425,68719476736,[11,11,11,11,11,33,11,11]⟩,
  ⟨4261412863,20751863614,137438953472,[14,14,14,65,14,14,14,14]⟩,
  ⟨4261412863,67628721653,549755813888,[17,17,17,17,24,259,17,17,17]⟩,
  ⟨4261412863,23518737964,34359738368,[3,3,3,17,3,3,3,3,3]⟩,
  ⟨2147483647,353562690812,4398046511104,[25,25,267,25,25,2065,115,230,65]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid75 : StateValid aState75 :=
  verifyPolicyChunk aState75 [⟨aState74,aValid74⟩]
    (explicitPolicy aPrices75) 0 0 (by decide +kernel)

private def aState76 : State := (31,1685503,680564733841876926926749214863536422912,[1685503,524287,131071,71,4831,15583,262111,699007])
private def aPrices76 : Array LocalPrices := #[
  ⟨16777183,33386487,536870912,[33,65,33,33,33,33,33,49]⟩,
  ⟨16777183,101024392,1073741824,[65,97,22,22,22,22,129,22]⟩,
  ⟨22368223,7253605124,68719476736,[19,19,22,19,19,6145,4097]⟩,
  ⟨33554167,377434750,4294967296,[23,257,23,23,23,23,23]⟩,
  ⟨2147483647,2147483647,134217728,[1,1,1,1,1,1,1]⟩,
  ⟨1073733343,1073733343,1073741824,[3,3,3,3,3,3,3]⟩,
  ⟨16777183,62248376,536870912,[18,49,18,18,18,65,18]⟩,
  ⟨37224163,205355848,2147483648,[21,21,21,21,52,65,21,21]⟩,
  ⟨37224163,1081543731,2147483648,[4,4,4,113,4,4,4,17]⟩,
  ⟨67108351,599564776,8589934592,[29,29,257,29,29,29,29,68]⟩,
  ⟨255311743,585218156,4294967296,[29,34,15,15,15,15,15]⟩,
  ⟨255311743,1947336216,8589934592,[9,68,15,9,9,9,9,9]⟩,
  ⟨2147483647,24912612200,274877906944,[23,23,23,23,23,23,135,193]⟩,
  ⟨4084987903,23892912144,34359738368,[3,3,17,3,3,3,3,3]⟩,
  ⟨4084987903,57071605935,274877906944,[10,10,15,10,10,10,135,10]⟩,
  ⟨732961931263,732961931263,34359738368,[1,1,1,1,1,1,1]⟩,
  ⟨732961931263,732961931263,137438953472,[1,1,1,1,1,1,1]⟩,
  ⟨4084987903,138588542421,274877906944,[4,4,15,4,4,4,135,4,4]⟩,
  ⟨30635702527,65217497818,549755813888,[17,17,17,17,17,36,17,17,17]⟩,
  ⟨30635702527,621738611668,8796093022208,[29,29,29,461,115,29,33,29,49]⟩,
  ⟨2863132543,11787042986,68719476736,[12,49,34,12,12,12,12]⟩,
  ⟨2863132543,27262096843,274877906944,[21,21,21,21,21,135,193,21]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid76 : StateValid aState76 :=
  verifyPolicyChunk aState76 []
    (explicitPolicy aPrices76) 0 0 (by decide +kernel)

private def aState77 : State := (32,781567,664613997892457936451903530140172288,[781567,262111,15583,4831,127,823,131071,524287])
private def aPrices77 : Array LocalPrices := #[
  ⟨4194271,17922010,134217728,[15,15,15,15,15,15,65,17]⟩,
  ⟨4194271,172465678,2147483648,[25,257,1025,25,216,25,25,172]⟩,
  ⟨16777183,24944732,134217728,[11,17,11,14,11,11,11,11]⟩,
  ⟨16777183,54543964,536870912,[33,43,20,20,55,20,65,20]⟩,
  ⟨19633183,163517807,2147483648,[27,172,27,154,66,65,27,27]⟩,
  ⟨255311743,616402935,2147483648,[7,7,7,7,7,7,7,17]⟩,
  ⟨1073733343,17533014032,549755813888,[1025,270,89,63,213,259,63,63]⟩,
  ⟨3176288287,118003556273,1099511627776,[68,19,432,677,19,19,19,19]⟩,
  ⟨27399536767,94217315282,137438953472,[3,3,3,3,10,3,3,9]⟩,
  ⟨32679903103,819587715212,4398046511104,[11,270,11,11,17,11,11]⟩,
  ⟨549686607871,549686607871,137438953472,[1,1,1,1,1,1]⟩,
  ⟨549686607871,967313403737,17592186044416,[37,37,65,37,37,41]⟩,
  ⟨120824005663,569443973680,2199023255552,[8,8,8,8,37,11,8,8]⟩,
  ⟨274842779713,1780118220780,4398046511104,[5,5,5,22,5,11,5,5]⟩,
  ⟨549686607871,4522283003014,35184372088832,[16,16,16,16,129,16,17]⟩,
  ⟨4183027597183,4411817675408,8796093022208,[4,5,4,4,4,4]⟩,
  ⟨5065660993,408109822185,2199023255552,[11,359,11,11,861,158,11,11,135]⟩,
  ⟨32679903103,43080657202,274877906944,[13,17,13,13,13,13,13,13]⟩,
  ⟨32679903103,80054825821,274877906944,[7,7,7,7,7,17,7]⟩,
  ⟨5065660993,571313077787,8796093022208,[31,539,31,33,3441,33,31,31,31]⟩,
  ⟨25010143,192399892,2147483648,[23,23,129,23,23,23,172,23]⟩,
  ⟨25010143,235396452,2147483648,[19,19,172,19,65,19,19]⟩,
  ⟨19633183,59547260,536870912,[19,19,19,55,19,19,19,43]⟩,
  ⟨25010143,952404976,17179869184,[1025,1374,37,183,37,37,153,37]⟩,
  ⟨33554167,266296709,4294967296,[33,33,83,33,33,33,257]⟩,
  ⟨102598471,214448354,2147483648,[21,21,21,42,21,21,21]⟩,
  ⟨102598471,399798144,2147483648,[11,11,11,42,11,11,11]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid77 : StateValid aState77 :=
  verifyPolicyChunk aState77 []
    (explicitPolicy aPrices77) 0 0 (by decide +kernel)

private def aState78 : State := (32,699007,332306998946228968225951765070086144,[699007,262111,15583,4831,71,823,131071,524287])
private def aPrices78 : Array LocalPrices := #[
  ⟨4194271,209230985,2147483648,[193,21,966,21,21,21,1025,257]⟩,
  ⟨16777183,27315677,134217728,[10,17,10,10,10,10,10,13]⟩,
  ⟨16777183,56288242,1073741824,[65,97,39,39,39,39,129,39]⟩,
  ⟨16777183,99419895,1073741824,[22,129,33,22,22,22,22,97]⟩,
  ⟨33554167,523610042,4294967296,[257,17,17,83,17,17,17,58]⟩,
  ⟨102598471,344811813,2147483648,[13,29,13,42,13,13,13,13]⟩,
  ⟨102598471,1581884872,8589934592,[17,11,167,11,11,11,116,11]⟩,
  ⟨102598471,549560184,1073741824,[4,15,21,4,4,4,4,4]⟩,
  ⟨1914730897,1914730897,2147483648,[3,3,3,3,3,3,3,3]⟩,
  ⟨2147483647,4924369233,17179869184,[7,7,7,7,7,7,13]⟩,
  ⟨2147483647,2764312194,17179869184,[13,13,13,13,13,13,13,13]⟩,
  ⟨148897663,1093546140,2147483648,[5,4,4,4,4,4,29,4]⟩,
  ⟨148897663,5330779724,34359738368,[13,13,462,13,13,13,65]⟩,
  ⟨22368223,115717665,1073741824,[19,57,21,19,19,19,19,97]⟩,
  ⟨1191032383,1191032383,536870912,[1,1,1,1,1,1,1,1]⟩,
  ⟨1191032383,1191032383,8589934592,[15,15,15,15,15,15,15]⟩,
  ⟨67108351,3823883484,17179869184,[9,9,9,9,9,513,17]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid78 : StateValid aState78 :=
  verifyPolicyChunk aState78 [⟨aState76,aValid76⟩]
    (explicitPolicy aPrices78) 0 0 (by decide +kernel)

private def aState79 : State := (32,1048573,5192296858534827628530496329220096,[1048573,262111,15583,4831,127,43,71,823,131071])
private def aPrices79 : Array LocalPrices := #[
  ⟨4194271,20870538,134217728,[13,13,53,13,22,13,13,13,65]⟩,
  ⟨4194271,28820689,268435456,[19,129,19,19,19,43,19,19,19]⟩,
  ⟨4425571,64126051,536870912,[30,17,242,54,17,17,17,17]⟩,
  ⟨9233407,48559299,536870912,[33,23,23,23,23,116,23,30]⟩,
  ⟨19633183,74044674,536870912,[15,30,55,15,15,15,33]⟩,
  ⟨19633183,110251869,536870912,[10,10,10,51,10,10,29,30]⟩,
  ⟨36238303,101746092,536870912,[11,30,17,11,11,11,11]⟩,
  ⟨255311743,258982767,2147483648,[17,17,17,17,17,17,17,17]⟩,
  ⟨255311743,496373064,2147483648,[9,17,9,9,9,9,9,9]⟩,
  ⟨590938111,1824979993,17179869184,[19,51,19,19,19,19,19,33]⟩,
  ⟨590938111,4316681245,68719476736,[32,129,65,32,32,119,115,32]⟩,
  ⟨255311743,464442256,4294967296,[19,34,19,19,19,19,19,19]⟩,
  ⟨255311743,1258394244,4294967296,[7,34,7,7,8,7,7]⟩,
  ⟨4425571,29474607,268435456,[19,19,121,22,27,19,19,19,19]⟩,
  ⟨4425571,69143841,1073741824,[65,32,32,423,32,170,32,63,32]⟩,
  ⟨9233407,41816244,268435456,[13,13,13,13,45,13,14,13,13]⟩,
  ⟨9233407,243610800,2147483648,[129,18,128,47,338,18,18,18,18]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid79 : StateValid aState79 :=
  verifyPolicyChunk aState79 [⟨aState75,aValid75⟩]
    (explicitPolicy aPrices79) 0 0 (by decide +kernel)

private def aState80 : State := (33,524221,9903520314283042199192993792,[524221,131071,823,71,43,127,4831,15583])
private def aPrices80 : Array LocalPrices := #[
  ⟨1994623,11841476,134217728,[23,65,23,23,23,24,23,135]⟩,
  ⟨4194271,12272030,67108864,[11,23,11,11,11,33,11]⟩,
  ⟨4194271,17600944,134217728,[16,16,65,16,16,16,16]⟩,
  ⟨4194271,37070204,268435456,[15,15,129,27,15,15,15]⟩,
  ⟨19633183,42474722,268435456,[13,15,20,13,13,13,13]⟩,
  ⟨33554167,283308553,4294967296,[257,58,31,31,31,238,34]⟩,
  ⟨36238303,217460164,1073741824,[10,10,60,10,15,10]⟩,
  ⟨148897663,168501888,1073741824,[13,15,13,13,13,13]⟩,
  ⟨148897663,281808883,2147483648,[16,16,17,16,29,16]⟩,
  ⟨1994623,38418293,134217728,[7,135,7,29,7,7,65,7]⟩,
  ⟨1994623,249332699,4294967296,[58,4307,35,755,35,35,2049,35]⟩,
  ⟨4194271,22407972,67108864,[6,6,33,6,7,6,6,6]⟩,
  ⟨11184127,30330080,134217728,[9,9,9,23,9,9,9,9]⟩,
  ⟨11184127,54398789,268435456,[17,10,10,21,28,10,10,10]⟩,
  ⟨4194271,53172204,1073741824,[97,483,41,41,41,513,41]⟩,
  ⟨4194271,98330784,536870912,[11,11,257,11,11,11,49]⟩,
  ⟨22368223,51862567,536870912,[21,21,21,21,21,21,49]⟩,
  ⟨33554167,423835814,4294967296,[257,21,83,21,21,21,58]⟩,
  ⟨102598471,293408401,2147483648,[15,29,15,42,15,15,15]⟩,
  ⟨102598471,1310580222,17179869184,[33,334,27,27,27,231,27]⟩,
  ⟨4425571,585379445,4294967296,[15,15,129,1936,15,15,385]⟩,
  ⟨22368223,49806257,268435456,[17,25,11,11,11,11,11]⟩,
  ⟨22368223,6806670724,68719476736,[21,21,21,21,6145,4097]⟩,
  ⟨37224163,174385233,2147483648,[25,25,25,52,65,25,25]⟩,
  ⟨37224163,993677262,4294967296,[9,9,9,228,9,9,34]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid80 : StateValid aState80 :=
  verifyPolicyChunk aState80 [⟨aState72,aValid72⟩,⟨aState71,aValid71⟩]
    (explicitPolicy aPrices80) 0 0 (by decide +kernel)

private def aState81 : State := (33,283111,39614081257132168796771975168,[283111,131071,71,127,4831,15583,262111])
private def aPrices81 : Array LocalPrices := #[
  ⟨4425571,39870477,268435456,[60,14,121,27,14,14,14]⟩,
  ⟨9059551,33667025,134217728,[9,8,8,8,29,8,30]⟩,
  ⟨9059551,42249840,536870912,[26,119,55,26,26,33]⟩,
  ⟨19633183,901706936,34359738368,[462,77,77,2461,1041,1025,119]⟩,
  ⟨148897663,376492763,2147483648,[15,12,12,12,12,12,29]⟩,
  ⟨289905631,809500093,4294967296,[11,11,11,11,11,30]⟩,
  ⟨289905631,1513552166,17179869184,[23,119,23,23,23,23]⟩,
  ⟨148897663,770144544,8589934592,[33,116,23,23,23,23,60]⟩,
  ⟨2147483647,35206319178,17179869184,[1,1,1,1,1,1]⟩,
  ⟨9059551,184827626,4294967296,[47,47,47,434,498,129,949]⟩,
  ⟨19633183,96818200,1073741824,[65,23,23,109,23,23,23]⟩,
  ⟨33554167,123711291,536870912,[9,9,9,9,9,9,33]⟩,
  ⟨33554167,192491651,2147483648,[23,129,23,23,23,23]⟩,
  ⟨255311743,255311743,536870912,[5,5,5,5,5,5]⟩,
  ⟨255311743,519167122,4294967296,[17,30,34,17,17,17]⟩,
  ⟨33554167,102765822,1073741824,[21,21,21,21,21,65]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid81 : StateValid aState81 :=
  verifyPolicyChunk aState81 []
    (explicitPolicy aPrices81) 0 0 (by decide +kernel)

private def aState82 : State := (28,9059551,11150372599265311570767859136324180752990208,[9059551,1994623,4831,127,131071,524287,1163263,2096893])
private def aPrices82 : Array LocalPrices := #[
  ⟨255311743,1340199426,8589934592,[60,68,13,32,13,13,13,13]⟩,
  ⟨532610821,2632706438,34359738368,[129,113,27,27,27,27,27,27]⟩,
  ⟨536866807,51882421918,1099511627776,[43,43,539,422,517,43,43,4097]⟩,
  ⟨2147483647,15939167040,274877906944,[35,35,35,107,130,35,135,35]⟩,
  ⟨4084987903,334899127210,4398046511104,[27,27,2154,1726,2065,27,27,238]⟩,
  ⟨4261412863,254882067173,2199023255552,[18,119,18,865,1033,18,18,18,18]⟩,
  ⟨5065660993,53053155758,549755813888,[21,21,21,217,21,21,21,30,21]⟩,
  ⟨5065660993,328014853893,2199023255552,[14,14,119,14,867,14,14,14,14]⟩,
  ⟨4084987903,20903241293,274877906944,[33,27,135,108,27,27,27]⟩,
  ⟨5065660993,28759463580,274877906944,[20,20,20,109,20,20,20,33]⟩,
  ⟨5065660993,71667151767,1099511627776,[31,130,31,433,31,31,60,31]⟩,
  ⟨2147483647,18531947011,137438953472,[15,15,15,54,65,15,15,15]⟩,
  ⟨4261412863,258068556514,4398046511104,[35,35,35,1729,2065,35,35,270]⟩,
  ⟨5065660993,296637577660,2199023255552,[15,135,15,867,15,15,15,15,15]⟩,
  ⟨32679903103,74528510464,549755813888,[15,15,15,15,15,15,15,34,15]⟩,
  ⟨32679903103,385054077025,2199023255552,[12,12,135,12,15,12,12,12]⟩,
  ⟨5065660993,24411631540,274877906944,[33,23,23,108,23,23,23]⟩,
  ⟨17043546271,40060585799,137438953472,[7,9,7,7,7,7,7,17]⟩,
  ⟨17043546271,79300372986,274877906944,[7,33,7,7,7,17,7]⟩,
  ⟨2147483647,4351192665,8589934592,[4,4,4,4,5,4,4]⟩,
  ⟨2147483647,12664077567,68719476736,[11,11,11,34,27,11,11]⟩,
  ⟨532610821,68148298383,1099511627776,[68,33,416,4111,33,33,33,4097]⟩,
  ⟨2147483647,3692704379,34359738368,[19,19,19,19,19,19,19,19]⟩,
  ⟨2147483647,6359307740,34359738368,[11,11,14,17,11,11,11,11]⟩,
  ⟨2147483647,5288072533,34359738368,[13,13,14,13,13,13,13]⟩,
  ⟨2147483647,17743187130,137438953472,[16,16,16,49,16,16,17]⟩,
  ⟨532610821,57206651496,1099511627776,[60,539,415,4110,39,39,39,4097]⟩,
  ⟨255311743,6580074104,68719476736,[21,226,23,21,33,21,539,475]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid82 : StateValid aState82 :=
  verifyPolicyChunk aState82 []
    (explicitPolicy aPrices82) 0 0 (by decide +kernel)

private def aState83 : State := (30,2096893,332306998946228968225951765070086144,[2096893,283111,15583,4831,127,71,131071,1048573])
private def aPrices83 : Array LocalPrices := #[
  ⟨9059551,143350053,1073741824,[15,238,15,15,109,125,33,15]⟩,
  ⟨19633183,63459484,536870912,[17,17,17,55,17,17,17]⟩,
  ⟨19633183,124430673,2147483648,[35,35,154,66,65,35,35]⟩,
  ⟨9233407,973539166,8589934592,[513,18,991,871,18,18,30,18]⟩,
  ⟨33554167,852752319,8589934592,[21,21,30,21,21,21,513]⟩,
  ⟨579811327,579811327,268435456,[1,1,1,1,1,1]⟩,
  ⟨37107924991,37107924991,8589934592,[1,1,1,1,1,1]⟩,
  ⟨8796067856383,8796067856383,137438953472,[1,1,1,1,1,1]⟩,
  ⟨1187453599711,1187453599711,274877906944,[1,1,1,1,1,1]⟩,
  ⟨37107924991,37107924991,17179869184,[1,1,1,1,1,1]⟩,
  ⟨18626859713239,18626859713239,137438953472,[1,1,1,1,1,1,1]⟩,
  ⟨1187453599711,1187453599711,274877906944,[1,1,1,1,1,1,1]⟩,
  ⟨37107924991,37107924991,17179869184,[1,1,1,1,1,1,1]⟩,
  ⟨19633183,469898354,4294967296,[30,19,19,423,19,19,19,257]⟩,
  ⟨33554167,652374637,8589934592,[27,513,27,27,27,27,60]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid83 : StateValid aState83 :=
  verifyPolicyChunk aState83 []
    (explicitPolicy aPrices83) 0 0 (by decide +kernel)

private def aState84 : State := (31,1048573,166153499473114484112975882535043072,[1048573,131071,71,127,4831,15583,283111,1048447])
private def aPrices84 : Array LocalPrices := #[
  ⟨4425571,49859288,268435456,[11,11,121,27,11,11,60,11]⟩,
  ⟨9059551,40064142,536870912,[33,27,119,27,27,114,27,27]⟩,
  ⟨9059551,54260519,536870912,[20,20,55,20,119,20,33]⟩,
  ⟨19633183,1258562734,34359738368,[462,55,119,55,2461,1041,1025,55]⟩,
  ⟨148897663,439957020,1073741824,[8,5,5,5,5,5,5,15]⟩,
  ⟨289905631,933911725,8589934592,[19,19,19,19,19,19,60]⟩,
  ⟨289905631,1710755172,17179869184,[21,119,21,21,21,21,21]⟩,
  ⟨148897663,915337159,8589934592,[33,116,19,19,19,19,19,60]⟩,
  ⟨2147483647,26490183634,274877906944,[21,21,65,21,21,21,21]⟩,
  ⟨8588877823,10346276134,68719476736,[14,14,14,14,17,14,14]⟩,
  ⟨8588877823,18332449171,137438953472,[15,15,15,33,15,15,15,15]⟩,
  ⟨9059551,243947129,2147483648,[18,18,475,18,217,249,65,18]⟩,
  ⟨255311743,446680051,1073741824,[5,5,5,5,5,5,5,9]⟩,
  ⟨297793303,5427929160,137438953472,[924,68,475,51,512,129,51]⟩,
  ⟨532610821,1948808355,8589934592,[9,29,9,9,9,30,9]⟩,
  ⟨532610821,93058382809,2199023255552,[1847,7586,48,8212,2049,48,135]⟩,
  ⟨579811327,1377551456,8589934592,[13,13,30,13,13,13,13]⟩,
  ⟨579811327,2619083544,34359738368,[27,27,57,27,27,119,27]⟩,
  ⟨255311743,965845419,4294967296,[17,34,15,9,16,9,9,9]⟩,
  ⟨19633183,114146117,1073741824,[65,19,19,109,19,19,19,19]⟩,
  ⟨33554167,121075759,536870912,[9,9,9,9,9,9,33]⟩,
  ⟨33554167,142295163,2147483648,[31,31,31,31,31,31,31,129]⟩,
  ⟨33554167,227265254,2147483648,[19,129,19,19,19,19,19]⟩,
  ⟨255311743,255311743,1073741824,[9,9,9,9,9,9,9]⟩,
  ⟨255311743,622637865,2147483648,[7,15,17,7,7,7,7]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid84 : StateValid aState84 :=
  verifyPolicyChunk aState84 [⟨aState83,aValid83⟩]
    (explicitPolicy aPrices84) 0 0 (by decide +kernel)

private def aState85 : State := (32,1048447,83076749736557242056487941267521536,[1048447,283111,15583,4831,127,71,131071,524287])
private def aPrices85 : Array LocalPrices := #[
  ⟨4194271,12379801,67108864,[11,15,23,11,11,11,33,11]⟩,
  ⟨4194271,68249061,1073741824,[32,129,513,483,107,32,32,238]⟩,
  ⟨4194271,17788557,268435456,[31,33,129,32,31,31,60,31]⟩,
  ⟨9059551,21702685,268435456,[25,60,25,27,32,25,33,25]⟩,
  ⟨9059551,52160633,536870912,[33,21,65,63,54,21,119,21]⟩,
  ⟨4194271,53356848,1073741824,[41,129,513,108,41,41,238,41]⟩,
  ⟨9059551,57611404,536870912,[19,19,119,39,19,19,65,19]⟩,
  ⟨33292033,204486478,1073741824,[11,15,11,61,11,11,11,11]⟩,
  ⟨67108351,435752088,2147483648,[10,17,10,10,10,65,29,10]⟩,
  ⟨148897663,7287879879,68719476736,[19,19,924,19,238,539,19]⟩,
  ⟨536866807,2373256198,17179869184,[65,15,15,60,15,15,15]⟩,
  ⟨536866807,15234175621,274877906944,[37,37,37,37,949,37,1025]⟩,
  ⟨579811327,9183884419,68719476736,[15,15,15,238,34,15,15]⟩,
  ⟨2147483647,10867097709,68719476736,[13,13,13,13,13,13,13]⟩,
  ⟨32679903103,32679903103,8589934592,[1,1,1,1,1,1,1]⟩,
  ⟨32679903103,52136579700,274877906944,[11,17,11,15,11,11,11,11]⟩,
  ⟨18553962463,18553962463,8589934592,[1,1,1,1,1,1,1]⟩,
  ⟨18553962463,39578188304,137438953472,[7,9,7,7,7,7,7,15]⟩,
  ⟨2147483647,4556917102,34359738368,[16,16,17,16,16,16,16]⟩,
  ⟨2147483647,10572889428,68719476736,[13,13,13,13,34,13,13]⟩,
  ⟨148897663,438851544,2147483648,[10,10,29,10,10,17,10]⟩,
  ⟨67108351,269478410,1073741824,[8,9,8,33,8,15,8]⟩,
  ⟨16777183,123470613,1073741824,[65,18,129,109,18,18,18,18]⟩,
  ⟨19633183,132617500,1073741824,[17,17,17,109,17,17,17,65]⟩,
  ⟨19633183,771555549,17179869184,[45,1025,231,1744,45,45,135,119]⟩,
  ⟨9059551,51414394,536870912,[21,119,21,39,21,21,65,21]⟩,
  ⟨16777183,97006804,1073741824,[65,23,129,109,23,23,23,23]⟩,
  ⟨19633183,104749688,1073741824,[21,21,21,106,21,21,21,65]⟩,
  ⟨19633183,223735372,2147483648,[20,129,29,218,20,20,20,20]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid85 : StateValid aState85 :=
  verifyPolicyChunk aState85 [⟨aState82,aValid82⟩,⟨aState84,aValid84⟩]
    (explicitPolicy aPrices85) 0 0 (by decide +kernel)

private def aState86 : State := (32,1685503,81129638414606681695789005144064,[1685503,15583,127,43,71,8191,131071,1236727])
private def aPrices86 : Array LocalPrices := #[
  ⟨9233407,49084163,268435456,[11,11,37,12,22,11,11,11]⟩,
  ⟨11184127,174457223,2147483648,[25,25,65,25,320,66,25]⟩,
  ⟨11184127,1644972785,17179869184,[1025,21,21,21,2971,102,21,21]⟩,
  ⟨33554167,247943432,2147483648,[18,18,18,95,18,18,129]⟩,
  ⟨144953257,837147015,8589934592,[21,118,53,21,21,21,21]⟩,
  ⟨314128657,1809824273,17179869184,[19,19,80,31,19,19]⟩,
  ⟨1124095033,6111214572,68719476736,[23,23,23,23,122,23,23]⟩,
  ⟨1124095033,9078891909,137438953472,[31,181,31,65,31,31,31]⟩,
  ⟨2147483647,16599744066,137438953472,[17,17,17,17,17,17]⟩,
  ⟨80416936063,80416936063,17179869184,[1,1,1,1,1,1]⟩,
  ⟨92341796863,2094456933187,17592186044416,[17,28,17,382,17,17,17]⟩,
  ⟨1159995265951,1159995265951,549755813888,[1,1,1,1,1,1,1]⟩,
  ⟨1159995265951,2597612864398,8796093022208,[7,7,14,7,7,7,7]⟩,
  ⟨92341796863,92341796863,8589934592,[1,1,1,1,1,1]⟩,
  ⟨92341796863,92341796863,17179869184,[1,1,1,1,1,1,1]⟩,
  ⟨45083263,661713513,4294967296,[13,129,132,13,59,13,13,13]⟩,
  ⟨45083263,855998635,8589934592,[58,21,21,21,380,21,21]⟩,
  ⟨45083263,799406701,4294967296,[11,11,11,190,11,11,11]⟩,
  ⟨2147205121,3832748392,17179869184,[9,9,9,9,16,9,9]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid86 : StateValid aState86 :=
  verifyPolicyChunk aState86 []
    (explicitPolicy aPrices86) 0 0 (by decide +kernel)

private def aState87 : State := (32,1236727,5070602400912917605986812821504,[1236727,15583,127,43,71,823,131071,1048447])
private def aPrices87 : Array LocalPrices := #[
  ⟨33292033,200168660,1073741824,[11,21,14,11,11,11,51,11]⟩,
  ⟨102598471,520645845,4294967296,[17,28,17,84,17,17,17]⟩,
  ⟨2147483647,4431657842,2147483648,[1,1,1,1,1,1,1]⟩,
  ⟨9528286303,9528286303,68719476736,[15,15,15,15,15,15]⟩,
  ⟨9528286303,17178370627,137438953472,[17,17,17,17,17,17,29]⟩,
  ⟨297793303,793871141,4294967296,[29,11,11,11,11,11]⟩,
  ⟨297793303,1924924958,8589934592,[9,9,9,9,58]⟩,
  ⟨102598471,3968880681,68719476736,[257,35,1335,446,35,35,35]⟩,
  ⟨102598471,1339554987,8589934592,[13,13,13,157,13,13,13]⟩,
  ⟨536866807,1280600370,8589934592,[33,14,14,14,14,14,14]⟩,
  ⟨536866807,29581040060,549755813888,[38,38,129,155,38,2049]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid87 : StateValid aState87 :=
  verifyPolicyChunk aState87 []
    (explicitPolicy aPrices87) 0 0 (by decide +kernel)

private def aState88 : State := (32,1685503,1298074214633706907132624082305024,[1685503,154591,15583,127,43,71,131071,1048447])
private def aPrices88 : Array LocalPrices := #[
  ⟨9233407,132559640,2147483648,[33,53,33,356,33,110,65,33]⟩,
  ⟨33292033,406521263,2147483648,[11,11,126,81,11,11,11]⟩,
  ⟨67108351,1986752924,17179869184,[18,18,18,513,18,18]⟩,
  ⟨33554167,1443380981,17179869184,[1025,66,51,643,24,24,24,24]⟩,
  ⟨1372301311,2780029332,17179869184,[13,13,13,23,13,13,13]⟩,
  ⟨8588877823,29717405004,274877906944,[19,19,65,19,19,19]⟩,
  ⟨137422045183,137422045183,137438953472,[3,3,3,3,3,3,3]⟩,
  ⟨137437872127,516223599329,8796093022208,[35,35,129,61,35,35,35]⟩,
  ⟨297758947,739066111,1073741824,[3,3,3,3,7,3,3]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid88 : StateValid aState88 :=
  verifyPolicyChunk aState88 []
    (explicitPolicy aPrices88) 0 0 (by decide +kernel)

private def aState89 : State := (32,1132447,20282409603651670423947251286016,[1132447,154591,15583,127,71,131071,1048447])
private def aPrices89 : Array LocalPrices := #[
  ⟨37224163,2103367299,34359738368,[33,33,33,33,823,1025,33]⟩,
  ⟨297758947,446901307,1073741824,[5,5,5,5,5,5,5]⟩,
  ⟨297793303,8072953236,137438953472,[924,35,35,65,35,35]⟩,
  ⟨297758947,1107645659,4294967296,[17,8,8,8,28,8,8]⟩,
  ⟨297758947,439706794,1073741824,[5,8,5,5,5,5]⟩,
  ⟨2147483647,2455546347,8589934592,[7,7,7,7,7,7]⟩,
  ⟨2147483647,5156402150,17179869184,[7,7,7,7,7]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid89 : StateValid aState89 :=
  verifyPolicyChunk aState89 []
    (explicitPolicy aPrices89) 0 0 (by decide +kernel)

private def aState90 : State := (33,1048447,633825300114114700748351602688,[1048447,131071,823,71,43,127,15583,154591])
private def aPrices90 : Array LocalPrices := #[
  ⟨4425571,39108468,134217728,[7,7,7,59,20,7,7,7]⟩,
  ⟨9233407,54638131,134217728,[5,5,5,20,5,10,5,5]⟩,
  ⟨11184127,426803277,8589934592,[41,257,41,1277,261,41,41]⟩,
  ⟨33554167,102945044,1073741824,[65,21,21,40,21,21,21,21]⟩,
  ⟨33554167,5102126577,68719476736,[27,27,119,1323,2467,27,4097]⟩,
  ⟨1017827143,8963839139,68719476736,[16,16,135,119,16,16,16]⟩,
  ⟨1017827143,10334185696,68719476736,[14,14,135,14,14,14]⟩,
  ⟨2147483647,46298569043,68719476736,[3,3,3,3,3,3]⟩,
  ⟨33554167,182164235,536870912,[6,6,6,10,6,6,33]⟩,
  ⟨33554167,817848108,8589934592,[22,513,166,22,22,22,22]⟩,
  ⟨9233407,32082850,268435456,[17,17,17,57,17,17,17,17]⟩,
  ⟨11184127,46413529,268435456,[12,12,12,46,12,12,17]⟩,
  ⟨67108351,399737202,4294967296,[58,22,46,22,22,39,129,22]⟩,
  ⟨102598471,333403249,2147483648,[13,13,13,42,13,13,29]⟩,
  ⟨102598471,485544335,4294967296,[18,58,46,18,39,18,21]⟩,
  ⟨102598471,466907734,4294967296,[19,19,78,19,19,19,58]⟩,
  ⟨148897663,486013300,2147483648,[11,29,9,9,9,9]⟩,
  ⟨148897663,749094492,8589934592,[23,23,23,116,41]⟩,
  ⟨9233407,61252088,268435456,[9,10,48,9,11,9,9,9]⟩,
  ⟨33554167,125935365,1073741824,[65,18,18,18,40,18,18,18]⟩,
  ⟨53179303,227121017,2147483648,[19,19,81,19,19,19,19]⟩,
  ⟨53179303,490081979,2147483648,[9,9,9,77,9,17,9]⟩,
  ⟨33554167,242636826,1073741824,[9,9,9,9,9,9,65]⟩,
  ⟨255311743,255311743,536870912,[5,5,5,5,5,5,5]⟩,
  ⟨255311743,413079743,2147483648,[11,17,11,14,11,11,11]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid90 : StateValid aState90 :=
  verifyPolicyChunk aState90 [⟨aState89,aValid89⟩,⟨aState88,aValid88⟩,⟨aState87,aValid87⟩]
    (explicitPolicy aPrices90) 0 0 (by decide +kernel)

private def aState91 : State := (33,1236727,39614081257132168796771975168,[1236727,131071,8191,823,71,43,127,15583])
private def aPrices91 : Array LocalPrices := #[
  ⟨4425571,27156300,67108864,[5,5,5,5,30,10,5,5]⟩,
  ⟨9233407,29350326,268435456,[19,19,37,19,22,19,19,19]⟩,
  ⟨11184127,44171663,536870912,[25,25,25,25,80,25,25]⟩,
  ⟨9233407,71554387,1073741824,[65,39,31,50,31,183,31,31]⟩,
  ⟨33554167,97964599,536870912,[11,11,11,24,11,11,33]⟩,
  ⟨33554167,158333728,536870912,[7,33,7,7,7,7]⟩,
  ⟨33554167,440098902,2147483648,[10,10,10,10,10,129]⟩,
  ⟨4425571,50968919,1073741824,[65,399,146,47,87,43,43,43]⟩,
  ⟨9233407,36975972,268435456,[15,37,15,22,15,15,15,15]⟩,
  ⟨9233407,1081521441,8589934592,[513,16,376,16,330,16,1531,68]⟩,
  ⟨33292033,142138131,536870912,[8,29,19,8,8,8,8,8]⟩,
  ⟨67108351,311699228,2147483648,[14,17,20,14,14,65,14]⟩,
  ⟨67108351,556933760,4294967296,[16,16,129,16,34,16]⟩,
  ⟨37224163,279481696,4294967296,[31,34,103,31,31,129,31]⟩,
  ⟨67108351,913817172,8589934592,[19,19,257,19,19,19,68]⟩,
  ⟨255311743,925449964,8589934592,[58,68,19,19,19,19]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid91 : StateValid aState91 :=
  verifyPolicyChunk aState91 [⟨aState86,aValid86⟩]
    (explicitPolicy aPrices91) 0 0 (by decide +kernel)

private def aState92 : State := (33,1163263,81129638414606681695789005144064,[1163263,131071,8191,823,43,127,15583,154591])
private def aPrices92 : Array LocalPrices := #[
  ⟨4194271,36759776,268435456,[15,129,15,15,48,15,15,15]⟩,
  ⟨11184127,51477383,536870912,[21,21,21,73,24,21,21,21]⟩,
  ⟨33554167,131317523,1073741824,[65,17,17,48,17,17,17,17]⟩,
  ⟨33554167,257204190,2147483648,[17,17,17,17,17,29,129]⟩,
  ⟨148897663,225784505,1073741824,[10,10,15,10,10,10,10]⟩,
  ⟨148897663,440266639,1073741824,[5,5,5,5,5,15,5]⟩,
  ⟨11184127,39479284,134217728,[7,7,19,7,7,7,7,7]⟩,
  ⟨11184127,254117877,2147483648,[129,29,17,17,368,17,17,17]⟩,
  ⟨33292033,91434651,536870912,[12,12,17,24,12,12,17,12]⟩,
  ⟨67108351,125096532,1073741824,[18,18,33,18,21,18,18]⟩,
  ⟨67108351,271644360,2147483648,[16,16,42,16,16,65,29]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid92 : StateValid aState92 :=
  verifyPolicyChunk aState92 []
    (explicitPolicy aPrices92) 0 0 (by decide +kernel)

private def aState93 : State := (33,1132447,158456325028528675187087900672,[1132447,131071,8191,71,127,15583,154591])
private def aPrices93 : Array LocalPrices := #[
  ⟨4425571,24355616,268435456,[23,23,23,121,23,23,23]⟩,
  ⟨4425571,37046145,536870912,[33,29,128,29,116,29,30]⟩,
  ⟨33292033,269042140,2147483648,[29,16,16,66,16,65,119]⟩,
  ⟨9233407,42627491,268435456,[13,13,13,51,13,13,15]⟩,
  ⟨33554167,71929721,536870912,[33,30,15,15,15,15,15]⟩,
  ⟨33554167,176486421,2147483648,[25,25,25,25,119,129]⟩,
  ⟨33292033,116929049,1073741824,[19,19,19,19,19,58,60]⟩,
  ⟨36238303,804265968,8589934592,[22,475,257,22,22,22]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid93 : StateValid aState93 :=
  verifyPolicyChunk aState93 []
    (explicitPolicy aPrices93) 0 0 (by decide +kernel)

private def aState94 : State := (34,524287,81129638414606681695789005144064,[524287,15583,4831,127,43,71,823,8191,131071])
private def aPrices94 : Array LocalPrices := #[
  ⟨1132447,6390115,134217728,[43,135,43,43,78,231,160,43,65]⟩,
  ⟨1132447,22081515,536870912,[49,257,49,903,924,49,51,49,539]⟩,
  ⟨1163263,16929438,268435456,[32,129,32,319,462,32,270,33]⟩,
  ⟨1685503,28413201,1073741824,[1025,129,1077,76,76,1275,513,97]⟩,
  ⟨1994623,17520229,268435456,[31,31,129,31,31,31,270,257]⟩,
  ⟨2096893,18562326,268435456,[29,257,121,29,29,129,29,29]⟩,
  ⟨2096893,24757585,268435456,[22,22,25,129,22,22,257,22]⟩,
  ⟨2096893,16919570,67108864,[8,65,8,8,8,33,8,8]⟩,
  ⟨2096893,65261725,1073741824,[33,33,97,513,33,33,1025,33]⟩,
  ⟨2096893,149944870,2147483648,[29,29,193,1025,29,29,2049,29]⟩,
  ⟨4194271,23024411,134217728,[12,12,12,12,65,13,12,12]⟩,
  ⟨4194271,147988493,1073741824,[15,15,15,97,513,15,15,15]⟩,
  ⟨1994623,15168438,134217728,[18,18,65,18,18,135,18,129]⟩,
  ⟨2096893,11573792,67108864,[12,65,12,12,12,33,12,12]⟩,
  ⟨2096893,21534673,268435456,[25,25,25,129,25,33,257,25]⟩,
  ⟨1685503,8283192,134217728,[33,135,33,33,160,33,65,33]⟩,
  ⟨1685503,23482724,268435456,[23,25,129,23,319,23,270,23]⟩,
  ⟨1048573,18910774,268435456,[29,129,29,319,29,29,270,513]⟩,
  ⟨1685503,16688932,268435456,[257,33,270,33,33,319,129,33]⟩,
  ⟨1994623,14025270,268435456,[39,39,129,39,39,39,270,257]⟩,
  ⟨2096893,11045383,134217728,[25,129,25,25,25,65,25,25]⟩,
  ⟨2096893,19038562,268435456,[29,29,29,129,29,29,257,29]⟩,
  ⟨1685503,6191477,33554432,[33,17,40,11,11,11,11,34,11]⟩,
  ⟨1163263,36764060,1073741824,[60,129,1077,101,59,1847,513,1025]⟩,
  ⟨1685503,11435216,134217728,[24,24,135,24,24,24,160,65,129]⟩,
  ⟨1685503,13586214,268435456,[40,270,40,57,40,40,319,129,257]⟩,
  ⟨1994623,9444029,134217728,[29,129,65,29,29,29,135,29]⟩,
  ⟨1994623,44839670,536870912,[24,24,539,53,24,257,513,30]⟩,
  ⟨1994623,10954067,134217728,[25,129,65,25,25,25,25,135,25]⟩,
  ⟨1994623,25650484,268435456,[21,21,270,21,46,21,129,257,21]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid94 : StateValid aState94 :=
  verifyPolicyChunk aState94 []
    (explicitPolicy aPrices94) 0 0 (by decide +kernel)

private def aState95 : State := (34,262111,4951760157141521099596496896,[262111,15583,4831,127,43,71,823,131071])
private def aPrices95 : Array LocalPrices := #[
  ⟨1685503,6192236,33554432,[11,34,11,11,11,11,40,17]⟩,
  ⟨1685503,23745150,536870912,[49,257,638,46,46,539,46]⟩,
  ⟨1994623,15173494,67108864,[9,9,68,9,9,33,9]⟩,
  ⟨1994623,1556272608,34359738368,[45,3073,16385,45,34453,45,462]⟩,
  ⟨1685503,16696553,268435456,[33,129,319,33,33,270,33]⟩,
  ⟨1163263,27276228,536870912,[40,257,924,51,40,539,40]⟩,
  ⟨1685503,11438073,67108864,[12,33,80,12,12,12,68,12]⟩,
  ⟨1994623,13823343,134217728,[20,65,20,20,20,22,20,135,20]⟩,
  ⟨4194271,14505476,134217728,[19,19,45,19,19,19,65,19]⟩,
  ⟨4194271,21294122,268435456,[26,33,129,32,27,26,26,26]⟩,
  ⟨4194271,75715170,1073741824,[29,129,513,108,29,29,29,60]⟩,
  ⟨16777183,77377366,1073741824,[28,60,28,77,33,33,129,28]⟩,
  ⟨33554167,373756074,4294967296,[257,58,23,23,23,23,238,34]⟩,
  ⟨36238303,459750156,4294967296,[19,34,238,19,19,19,58,19]⟩,
  ⟨148897663,365627235,1073741824,[6,6,15,6,6,9,6]⟩,
  ⟨255311743,885694591,2147483648,[5,5,17,5,5,5,5]⟩,
  ⟨255311743,1669645499,17179869184,[21,21,21,21,135,21,33]⟩,
  ⟨148897663,3268054339,17179869184,[11,11,135,11,231,11,11]⟩,
  ⟨148897663,261567250,2147483648,[17,29,17,17,17,17,17,17]⟩,
  ⟨148897663,541621561,1073741824,[4,4,9,4,4,4,15,4]⟩,
  ⟨36238303,268209716,4294967296,[33,34,238,33,33,58,33]⟩,
  ⟨36238303,55076291310,549755813888,[1025,7385,20,20,30342,4307,20]⟩,
  ⟨1994623,67573857,536870912,[16,16,539,16,115,16,16,257,65]⟩,
  ⟨4194271,13855061,67108864,[10,10,10,10,11,10,10,33,10]⟩,
  ⟨4194271,23437868,268435456,[23,33,129,23,23,27,23,23,23]⟩,
  ⟨4194271,28058433,536870912,[39,65,257,43,54,39,39,39,39]⟩,
  ⟨11184127,38403364,134217728,[7,7,7,7,22,7,7,17,7]⟩,
  ⟨11184127,131209984,2147483648,[129,33,257,167,218,33,33,33,33]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid95 : StateValid aState95 :=
  verifyPolicyChunk aState95 [⟨aState80,aValid80⟩,⟨aState81,aValid81⟩,⟨aState79,aValid79⟩,⟨aState77,aValid77⟩,⟨aState78,aValid78⟩]
    (explicitPolicy aPrices95) 0 0 (by decide +kernel)

private def aState96 : State := (34,154591,4951760157141521099596496896,[154591,15583,127,43,71,823,8191,131071])
private def aPrices96 : Array LocalPrices := #[
  ⟨1994623,102869062,1073741824,[21,1077,230,45,21,21,21,513]⟩,
  ⟨22368223,36341110,268435456,[25,15,15,15,15,15,15]⟩,
  ⟨22368223,150122399,2147483648,[129,29,39,29,29,29,193]⟩,
  ⟨1017827143,3038643780,34359738368,[23,23,23,41,27,23]⟩,
  ⟨22368223,76920158,536870912,[14,14,14,14,17,49]⟩,
  ⟨4194271,1468748007,17179869184,[1374,8193,24,315,24,24,24]⟩,
  ⟨2147205121,2147205121,268435456,[1,1,1,1,1,1,1]⟩,
  ⟨536866807,1589369549,8589934592,[33,11,11,11,11,11,11]⟩,
  ⟨33292033,197459068,1073741824,[11,11,33,11,11,33,11]⟩,
  ⟨33292033,1335229602,8589934592,[13,448,13,13,69,13,68]⟩,
  ⟨4194271,64780159,536870912,[17,257,17,242,95,17,17,17]⟩,
  ⟨4194271,371639639,8589934592,[68,47,1849,370,47,47,4097,47]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid96 : StateValid aState96 :=
  verifyPolicyChunk aState96 [⟨aState91,aValid91⟩,⟨aState93,aValid93⟩,⟨aState92,aValid92⟩,⟨aState90,aValid90⟩]
    (explicitPolicy aPrices96) 0 0 (by decide +kernel)

private def aState97 : State := (34,144271,2475880078570760549798248448,[144271,15583,4831,43,823,8191,131071])
private def aPrices97 : Array LocalPrices := #[
  ⟨4194271,14380013,134217728,[19,19,19,19,19,19,65]⟩,
  ⟨4194271,30396893,134217728,[9,65,9,9,9,9,9]⟩,
  ⟨36238303,36238303,16777216,[1,1,1,1,1,1]⟩,
  ⟨33554167,47546768,536870912,[33,23,23,23,23,30]⟩,
  ⟨67108351,660646542,8589934592,[68,27,27,27,257,27]⟩,
  ⟨255311743,665682420,4294967296,[13,13,13,13,13,34]⟩,
  ⟨536866807,1727862442,4294967296,[17,5,5,5,5,5]⟩,
  ⟨536866807,7531586152,68719476736,[19,19,19,97,19,257]⟩,
  ⟨4194271,38930813,134217728,[7,65,7,7,7,7,7]⟩,
  ⟨45083263,46501023,67108864,[3,3,3,3,3,3,3]⟩,
  ⟨45083263,194948713,2147483648,[23,23,67,30,23,23,23]⟩,
  ⟨45083263,563194562,2147483648,[8,17,8,8,95,8,8]⟩,
  ⟨67108351,67108351,16777216,[1,1,1,1,1,1,1]⟩,
  ⟨794067583,2802143389,34359738368,[25,47,25,25,40,25,25]⟩,
  ⟨33554167,74436857,536870912,[33,15,15,15,15,15,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid97 : StateValid aState97 :=
  verifyPolicyChunk aState97 []
    (explicitPolicy aPrices97) 0 0 (by decide +kernel)

private def aState98 : State := (35,144271,18889465931478580854784,[144271,8191,823,43,4831,15583])
private def aPrices98 : Array LocalPrices := #[
  ⟨1048447,1721872,8388608,[10,17,15,10,10,10]⟩,
  ⟨1132447,3122623,16777216,[11,17,11,11,20,11]⟩,
  ⟨1132447,19515904,134217728,[14,14,237,14,14,135]⟩,
  ⟨1994623,45951061,268435456,[33,270,12,12,12,12,12]⟩,
  ⟨102598471,102598471,16777216,[1,1,1,1,1,1,1]⟩,
  ⟨16777183,26902683,67108864,[5,5,5,5,5,9]⟩,
  ⟨255311743,264110561,2147483648,[17,17,17,17,17,17]⟩,
  ⟨255311743,692818247,4294967296,[13,13,13,13,13,34]⟩,
  ⟨16777183,19073175,268435456,[29,29,29,29,29,29,33]⟩,
  ⟨16777183,61984714,268435456,[9,33,9,9,9,9,9]⟩,
  ⟨1994623,15456958,134217728,[30,18,18,135,18]⟩,
  ⟨1132447,26173758,268435456,[33,21,470,21,21,270,21]⟩,
  ⟨1685503,103727973,1073741824,[21,21,1077,21,21,1275,21]⟩,
  ⟨1994623,25219287,134217728,[11,11,11,135,11,11]⟩,
  ⟨1048447,2834061,16777216,[12,17,12,33,12]⟩,
  ⟨1048573,18888542,268435456,[513,29,29,29,270,60]⟩,
  ⟨1994623,15448196,268435456,[257,60,270,35,35,35]⟩,
  ⟨2096893,18249484,134217728,[15,15,15,15,30,129]⟩,
  ⟨9059551,11714504,16777216,[3,3,4,3,3,3]⟩,
  ⟨9059551,22441464,33554432,[3,3,3,3,8,3]⟩,
  ⟨1048447,10198376,268435456,[513,270,53,156,319,513,53]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid98 : StateValid aState98 :=
  verifyPolicyChunk aState98 [⟨aState69,aValid69⟩]
    (explicitPolicy aPrices98) 0 0 (by decide +kernel)

private def aState99 : State := (35,154591,37778931862957161709568,[154591,8191,823,71,43,127,15583])
private def aPrices99 : Array LocalPrices := #[
  ⟨781567,2893584,67108864,[109,129,80,133,47,47,68]⟩,
  ⟨1163263,4485428,33554432,[15,34,15,58,15,55]⟩,
  ⟨1236727,5059965,67108864,[65,109,27,27,68,27]⟩,
  ⟨1236727,16686305,536870912,[65,119,539,65,869,513]⟩,
  ⟨1236727,7956743,67108864,[17,109,17,17,17,68,17]⟩,
  ⟨1994623,6473772,33554432,[11,11,34,11,11,11,11]⟩,
  ⟨1994623,11097131,134217728,[25,25,25,25,135,30,25]⟩,
  ⟨2473453,28612310,268435456,[218,19,60,19,19,19,19]⟩,
  ⟨9059551,18516278,134217728,[15,15,15,15,30,15,15]⟩,
  ⟨9059551,40426132,134217728,[7,7,30,7,7,7,7]⟩,
  ⟨2473453,11236724,67108864,[55,12,31,12,12,15,12]⟩,
  ⟨2473453,16453401,134217728,[17,17,30,29,17,17,109]⟩,
  ⟨1236727,46969206,536870912,[23,119,539,23,23,869,65]⟩,
  ⟨1048447,4789381,134217728,[57,135,231,160,257,218]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid99 : StateValid aState99 :=
  verifyPolicyChunk aState99 [⟨aState67,aValid67⟩,⟨aState65,aValid65⟩,⟨aState66,aValid66⟩]
    (explicitPolicy aPrices99) 0 0 (by decide +kernel)

private def aState100 : State := (36,16381,73786976294838206464,[16381,4831,487,127,43,71,823])
private def aPrices100 : Array LocalPrices := #[
  ⟨283111,1781232,16777216,[19,19,19,19,99,29,20]⟩,
  ⟨699007,1415346,4194304,[7,6,8,12,6,6,6]⟩,
  ⟨524287,41072276,1073741824,[238,65,53,53,1847,1737]⟩,
  ⟨699007,3647581,67108864,[129,37,37,136,57,116,80,109]⟩,
  ⟨524287,2171940,8388608,[8,15,8,8,8,8]⟩,
  ⟨524287,3268765,33554432,[21,21,21,21,21]⟩,
  ⟨1132447,3274465,33554432,[55,21,21,21,40,21]⟩,
  ⟨1236727,29079500,268435456,[60,19,19,19,435]⟩,
  ⟨16777183,90423515,536870912,[65,12,33,12,12,12]⟩,
  ⟨33548287,102001921,536870912,[11,11,11,33,11,11]⟩,
  ⟨33548287,212591124,2147483648,[21,21,129,21,21,21]⟩,
  ⟨1132447,55461926,1073741824,[129,39,1889,39,39,65,1737]⟩,
  ⟨1685503,8238971,67108864,[17,17,17,17,17,80,17]⟩,
  ⟨2473453,11086330,134217728,[109,25,25,25,25,25,25]⟩,
  ⟨2473453,21786372,134217728,[13,13,13,13,13,13,109]⟩,
  ⟨1236727,56271593,1073741824,[60,39,39,65,1737,39]⟩,
  ⟨699007,1992453,16777216,[17,20,29,47,17,17,17,17]⟩,
  ⟨1163263,2211098,8388608,[8,8,8,8,8,15,8]⟩,
  ⟨1048573,5988455,67108864,[129,33,116,23,23,23,23,23]⟩,
  ⟨1132447,4178221,33554432,[17,17,17,17,20,40,17]⟩,
  ⟨4194271,28928741,268435456,[60,129,19,19,19,19]⟩,
  ⟨1132447,92720771,2147483648,[257,1025,3783,47,47,47,129,47]⟩,
  ⟨4194271,13005183,134217728,[21,21,21,21,21,21,21,65]⟩,
  ⟨4194271,45239612,268435456,[15,129,12,12,17,12,12]⟩,
  ⟨4194271,25210412,134217728,[11,65,11,11,11,11,11,11]⟩,
  ⟨699007,5323181,134217728,[257,51,51,51,272,113,231,160,65]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid100 : StateValid aState100 :=
  verifyPolicyChunk aState100 [⟨aState51,aValid51⟩]
    (explicitPolicy aPrices100) 0 0 (by decide +kernel)

private def aState101 : State := (37,8191,36893488147419103232,[8191,823,71,43,127,487,4831])
private def aPrices101 : Array LocalPrices := #[
  ⟨131071,307815,4194304,[33,29,47,28,28,28,55]⟩,
  ⟨131071,464326,8388608,[37,109,37,37,37,65]⟩,
  ⟨131071,1231919,16777216,[28,218,28,99,28,129]⟩,
  ⟨524287,1775370,16777216,[19,19,34,19,29,20,33]⟩,
  ⟨524287,2703273,33554432,[25,65,58,25,25,34]⟩,
  ⟨524287,416514469,8589934592,[42,10193,14769,23716,863,42,8614]⟩,
  ⟨699007,1753973,8388608,[10,10,10,17,10,15,10]⟩,
  ⟨781567,4343263,67108864,[129,80,133,39,31,31,68,31]⟩,
  ⟨1048573,6631770,134217728,[41,41,135,41,231,160,257]⟩,
  ⟨524287,20894951,134217728,[30,135,13,13,231,13]⟩,
  ⟨1163263,2378013,16777216,[15,29,15,15,17,15]⟩,
  ⟨1163263,5528942,67108864,[25,25,68,25,25,116,25]⟩,
  ⟨1163263,10676146,134217728,[26,26,231,26,26,135,30]⟩,
  ⟨781567,4342100,67108864,[33,129,80,133,39,31,31,68]⟩,
  ⟨1163263,5838899,67108864,[23,68,23,23,116,23,33]⟩,
  ⟨1994623,6597346,67108864,[65,33,21,21,21,68,21]⟩,
  ⟨1994623,22425259,536870912,[48,119,539,52,48,257,513]⟩,
  ⟨1994623,9527944,134217728,[29,65,29,29,29,29,135,30]⟩,
  ⟨4194271,12378297,67108864,[11,15,23,11,11,11,11,33]⟩,
  ⟨4194271,17785932,268435456,[31,129,31,32,31,31,60,31]⟩,
  ⟨4194271,38133131,536870912,[29,257,29,54,29,29,119,29]⟩,
  ⟨9059551,42870405,268435456,[13,13,60,20,13,13,13,13]⟩,
  ⟨19633183,64151292,536870912,[33,17,17,55,17,17,17,17]⟩,
  ⟨19633183,132459594,1073741824,[17,17,17,109,17,17,17,65]⟩,
  ⟨1994623,93430086,1073741824,[23,238,1077,106,23,23,513,129]⟩,
  ⟨1048447,8742199,268435456,[62,270,62,462,319,513,129]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid101 : StateValid aState101 :=
  verifyPolicyChunk aState101 [⟨aState100,aValid100⟩,⟨aState99,aValid99⟩,⟨aState98,aValid98⟩,⟨aState95,aValid95⟩,⟨aState85,aValid85⟩,⟨aState97,aValid97⟩,⟨aState96,aValid96⟩,⟨aState94,aValid94⟩]
    (explicitPolicy aPrices101) 0 0 (by decide +kernel)

private def aState102 : State := (37,9661,9007199254740992,[9661,823,71,43,127,487])
private def aPrices102 : Array LocalPrices := #[
  ⟨36067,465503,8388608,[37,58,444,37,37,37]⟩,
  ⟨390751,1377105,16777216,[86,25,25,25,25]⟩,
  ⟨1685503,1730690,4194304,[5,5,5,5,5]⟩,
  ⟨1048573,5922057,67108864,[129,23,23,80,23,23]⟩,
  ⟨524287,4034144,33554432,[17,17,40,17,17,17]⟩,
  ⟨1685503,2124698,4194304,[4,4,4,5,4,4]⟩,
  ⟨1048573,16461208,268435456,[513,129,33,319,33,33,172]⟩,
  ⟨144271,773539,4194304,[11,51,25,11,11,11]⟩,
  ⟨1132447,1825409,16777216,[19,19,29,19,19]⟩,
  ⟨1994623,3217369,16777216,[11,17,11,11]⟩,
  ⟨9059551,9059551,4194304,[1,1,1,1,1]⟩,
  ⟨9059551,60207902,536870912,[18,119,18,18,59]⟩,
  ⟨9059551,13961612,67108864,[10,15,10,10,10]⟩,
  ⟨1132447,3477397,8388608,[5,9,5,10,5,5]⟩,
  ⟨1132447,7572716,33554432,[9,9,9,58,9,34]⟩,
  ⟨524287,1244367,4194304,[7,7,7,7,7]⟩,
  ⟨1685503,2233325,16777216,[16,17,16,20,16,16]⟩,
  ⟨1685503,5039382,67108864,[27,27,27,80,27,68,33]⟩,
  ⟨1685503,10131037,134217728,[27,65,135,27,160,27,27]⟩,
  ⟨283111,744533,8388608,[23,23,36,23,24,23,23]⟩,
  ⟨283111,1239550,4194304,[7,7,25,7,7,7]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid102 : StateValid aState102 :=
  verifyPolicyChunk aState102 []
    (explicitPolicy aPrices102) 0 0 (by decide +kernel)

private def aState103 : State := (32,524287,41538374868278621028243970633760768,[524287,131071,15583,5503,151,823,36067,262111])
private def aPrices103 : Array LocalPrices := #[
  ⟨18824263,258691121,2147483648,[17,65,226,17,17,17,17,17]⟩,
  ⟨67108351,163888811,2147483648,[27,27,27,42,27,27,27,65]⟩,
  ⟨67108351,758317363,8589934592,[117,257,167,23,23,23,23,23]⟩,
  ⟨147730423,1118410774,4294967296,[8,8,8,8,8,8,59]⟩,
  ⟨536866807,1856552431,17179869184,[65,19,19,19,19,19,19]⟩,
  ⟨2147483647,3730189950,34359738368,[19,19,19,19,19,24,19]⟩,
  ⟨2147483647,7505834199,68719476736,[19,48,19,19,19,19,19]⟩,
  ⟨67108351,273967334,536870912,[4,17,4,4,4,4,4]⟩,
  ⟨102598471,722023164,2147483648,[6,6,15,42,6,6,6]⟩,
  ⟨237465127,682622931,4294967296,[17,13,13,13,30,13,13]⟩,
  ⟨295460863,1296658588,17179869184,[27,27,27,117,27,65]⟩,
  ⟨67108351,153914750,536870912,[8,7,11,7,7,7,17,7]⟩,
  ⟨67108351,276101209,1073741824,[8,8,33,8,8,8,15]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid103 : StateValid aState103 :=
  verifyPolicyChunk aState103 []
    (explicitPolicy aPrices103) 0 0 (by decide +kernel)

private def aState104 : State := (33,524287,1298074214633706907132624082305024,[524287,36067,8191,823,151,5503,15583,131071])
private def aPrices104 : Array LocalPrices := #[
  ⟨1685503,9123802,67108864,[15,15,15,80,20,15,68,33]⟩,
  ⟨1994623,9135541,67108864,[15,33,68,20,15,15,15,15]⟩,
  ⟨1994623,17665255,268435456,[31,31,31,80,31,270,129,31]⟩,
  ⟨1994623,295882352,8589934592,[8194,4097,8614,2539,59,59,931,1025]⟩,
  ⟨2096893,16238050,134217728,[17,17,17,40,17,17,65,129]⟩,
  ⟨4194271,11652328,67108864,[12,12,33,20,12,12,12,12]⟩,
  ⟨4194271,19915751,268435456,[27,27,33,30,81,27,129,27]⟩,
  ⟨2096893,45942200,536870912,[24,59,24,160,24,24,257,513]⟩,
  ⟨4194271,16576063,134217728,[17,17,65,17,27,17,17,17]⟩,
  ⟨4194271,99758859,1073741824,[22,22,117,322,22,22,513,22]⟩,
  ⟨4194271,129553264,1073741824,[17,17,117,322,17,513,17,17]⟩,
  ⟨6647623,161002706,2147483648,[27,27,65,645,27,233,27,27]⟩,
  ⟨18466303,112497857,1073741824,[65,20,20,117,20,20,20,20]⟩,
  ⟨33554167,171252325,1073741824,[13,13,13,13,13,13,65]⟩,
  ⟨147730423,190333208,2147483648,[30,23,23,23,23,23,23]⟩,
  ⟨147730423,334559600,2147483648,[13,13,13,13,13,17,30]⟩,
  ⟨4194271,16755048,268435456,[33,33,129,81,33,33,33,33]⟩,
  ⟨4194271,53495958,1073741824,[41,41,117,41,321,41,513,41]⟩,
  ⟨1994623,7675387,33554432,[9,17,34,9,9,9,9]⟩,
  ⟨2096893,20508808,536870912,[513,65,59,53,53,257,53]⟩,
  ⟨4194271,22932326,134217728,[12,12,65,12,12,15,12]⟩,
  ⟨18466303,28470843,268435456,[19,19,30,19,19,19,19]⟩,
  ⟨67108351,164529003,2147483648,[27,27,34,65,27,27,27]⟩,
  ⟨127255423,377751800,4294967296,[59,34,23,23,68,23,23]⟩,
  ⟨127255423,1185396811,17179869184,[65,29,29,271,29,135,233]⟩,
  ⟨18466303,62459908,536870912,[33,18,18,18,59,18,18]⟩,
  ⟨18466303,27104739,67108864,[5,8,5,5,5,5,5]⟩,
  ⟨18466303,55241287,268435456,[17,10,10,10,10,30,10]⟩,
  ⟨4194271,12905437,134217728,[21,21,65,21,21,21,21]⟩,
  ⟨4194271,26135965,268435456,[21,33,30,21,129,21,21]⟩,
  ⟨1994623,22535228,134217728,[12,15,12,12,135,65,12]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid104 : StateValid aState104 :=
  verifyPolicyChunk aState104 []
    (explicitPolicy aPrices104) 0 0 (by decide +kernel)

private def aState105 : State := (36,16381,295147905179352825856,[16381,5503,487,127,71,151,823])
private def aPrices105 : Array LocalPrices := #[
  ⟨144271,743687,8388608,[23,23,108,99,23,23,23]⟩,
  ⟨524287,1147735,8388608,[15,15,15,15,15,15]⟩,
  ⟨524287,4029393,33554432,[58,17,17,40,17]⟩,
  ⟨524287,7391855,134217728,[65,37,37,37,111,160,37]⟩,
  ⟨1685503,17715871,268435456,[31,31,319,31,31,129]⟩,
  ⟨4194271,12768320,67108864,[11,33,11,11,11,11]⟩,
  ⟨4194271,55725568,1073741824,[39,117,39,65,513,39]⟩,
  ⟨16777183,807550887,17179869184,[2049,513,1025,43,43,1861,43]⟩,
  ⟨33554167,425004604,4294967296,[257,21,30,21,21,21,21]⟩,
  ⟨147730423,482108886,2147483648,[30,9,9,9,9,9,9]⟩,
  ⟨968328631,1335605488,8589934592,[13,13,18,13,13,13,13]⟩,
  ⟨968328631,4077640290,34359738368,[17,17,24,71,17,17,17]⟩,
  ⟨968328631,1377540301,8589934592,[17,18,13,13,13,13,13]⟩,
  ⟨968328631,10158994190,137438953472,[28,28,28,96,283,28,257]⟩,
  ⟨237465127,239541894,1073741824,[9,9,9,9,9,9,9]⟩,
  ⟨237465127,461006673,4294967296,[19,19,30,19,19,19,19]⟩,
  ⟨237465127,460920865,4294967296,[19,19,19,19,30,19,19]⟩,
  ⟨949860511,2562945304,8589934592,[7,7,7,7,14,7,7]⟩,
  ⟨2147483647,5774053197,8589934592,[3,3,6,3,3,3]⟩,
  ⟨968328631,17066690669,274877906944,[33,33,191,566,33,33,33]⟩,
  ⟨949860511,9231964497,137438953472,[257,225,231,59,96,30,30]⟩,
  ⟨2147483647,5759191063,8589934592,[3,3,3,6,3,3]⟩,
  ⟨2147483647,10644014672,68719476736,[13,13,48,13,13,13]⟩,
  ⟨1073733343,12677711993,68719476736,[11,11,11,48,11,11,129]⟩,
  ⟨2147483647,6410223887,34359738368,[11,11,24,11,11,11]⟩,
  ⟨2147483647,13103616724,68719476736,[11,11,11,11,48,11]⟩,
  ⟨144271,3243982,33554432,[21,40,455,420,46,21,21,21]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid105 : StateValid aState105 :=
  verifyPolicyChunk aState105 []
    (explicitPolicy aPrices105) 0 0 (by decide +kernel)

private def aState106 : State := (38,4831,4503599627370496,[4831,487,127,43,71,823])
private def aPrices106 : Array LocalPrices := #[
  ⟨36067,72608,524288,[15,15,15,15,19,15]⟩,
  ⟨36067,165348,1048576,[13,13,56,13,13,14]⟩,
  ⟨24421,1359095,16777216,[1375,25,25,25,218]⟩,
  ⟨131071,379026,4194304,[23,55,23,23,23]⟩,
  ⟨131071,697310,8388608,[25,25,25,109,25]⟩,
  ⟨524287,1098034,524288,[1,1,1,1,1]⟩,
  ⟨1236727,1281225,16777216,[28,27,27,27,27]⟩,
  ⟨1048573,4625430,67108864,[129,30,80,30,68,109]⟩,
  ⟨1685503,1787693,16777216,[19,19,19,19,20,19]⟩,
  ⟨4194271,17615819,134217728,[16,16,16,16,16,65]⟩,
  ⟨33292033,42151838,268435456,[13,15,13,13,13,13]⟩,
  ⟨33554167,1936829401,17179869184,[1025,18,332,106,18,18]⟩,
  ⟨4194271,349099638,4294967296,[25,2049,25,25,25,25]⟩,
  ⟨67108351,1532650335,17179869184,[135,23,23,23,513,23]⟩,
  ⟨255311743,1226774651,17179869184,[29,29,29,29,135]⟩,
  ⟨4194271,86818210,1073741824,[25,513,25,25,25,25]⟩,
  ⟨1048573,6592834,134217728,[257,41,160,41,41,135,65]⟩,
  ⟨524287,851038,2097152,[5,5,5,5,5,5]⟩,
  ⟨524287,1319799,8388608,[13,13,13,13,13]⟩,
  ⟨1236727,1683252,4194304,[7,5,5,5,5]⟩,
  ⟨1048573,17401065,268435456,[513,31,31,319,31,435]⟩,
  ⟨524287,1687729,8388608,[14,10,12,15,10,10]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid106 : StateValid aState106 :=
  verifyPolicyChunk aState106 [⟨aState102,aValid102⟩,⟨aState40,aValid40⟩,⟨aState101,aValid101⟩]
    (explicitPolicy aPrices106) 0 0 (by decide +kernel)

private def aState107 : State := (39,823,140737488355328,[823,151,71,43,127,487])
private def aPrices107 : Array LocalPrices := #[
  ⟨12211,66294,524288,[16,16,29,58,16,68]⟩,
  ⟨15583,340619,4194304,[25,539,224,25,25,25]⟩,
  ⟨36067,907888,8388608,[65,19,113,455,19,19,19]⟩,
  ⟨144271,651666,4194304,[13,13,50,13,13,13,33]⟩,
  ⟨524287,1961123,33554432,[35,65,59,35,35,35]⟩,
  ⟨524287,4857735,16777216,[7,17,7,14,20,7]⟩,
  ⟨994183,1891595,8388608,[9,9,15,9,9,9]⟩,
  ⟨994183,7723863,134217728,[257,135,35,111,160,35,35]⟩,
  ⟨994183,12178291,536870912,[257,539,89,443,638,1025,89]⟩,
  ⟨1994623,48244458,1073741824,[45,117,45,319,45,1077,513]⟩,
  ⟨18824263,220040924,1073741824,[10,33,114,10,10,10,10]⟩,
  ⟨102598471,593516980,4294967296,[15,30,84,15,15,15]⟩,
  ⟨237465127,567171559,8589934592,[33,31,31,31,59,31]⟩,
  ⟨295460863,1042456930,8589934592,[17,17,59,17,33]⟩,
  ⟨67108351,130541348,1073741824,[17,21,17,17,17,33,17]⟩,
  ⟨67108351,227189819,2147483648,[19,19,65,19,19,30]⟩,
  ⟨4194271,18923904,268435456,[29,129,29,29,30,29]⟩,
  ⟨18466303,24108206,268435456,[23,23,30,23,23,23]⟩,
  ⟨18466303,51199881,536870912,[33,21,21,59,21,21]⟩,
  ⟨4194271,14037333,134217728,[20,65,20,27,20,20,20]⟩,
  ⟨4194271,103812380,1073741824,[21,21,117,321,21,513,21]⟩,
  ⟨144271,1764847,33554432,[39,257,60,39,420,47,39,39]⟩,
  ⟨16381,97612,524288,[65,11,11,11,19,11,11]⟩,
  ⟨16381,417277,8388608,[41,56,41,445,41,41,1025]⟩,
  ⟨24421,103647,1048576,[86,21,21,21,21,21]⟩,
  ⟨24421,277039,4194304,[31,33,31,31,31,344]⟩,
  ⟨97687,274259,524288,[4,11,4,4,4,4]⟩,
  ⟨131071,697886,8388608,[25,25,25,25,25,25]⟩,
  ⟨24421,296127,4194304,[29,54,29,29,29,344]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid107 : StateValid aState107 :=
  verifyPolicyChunk aState107 [⟨aState106,aValid106⟩,⟨aState105,aValid105⟩,⟨aState103,aValid103⟩,⟨aState104,aValid104⟩]
    (explicitPolicy aPrices107) 0 0 (by decide +kernel)

private def aState108 : State := (41,151,2199023255552,[151,103,71,61,43,127])
private def aPrices108 : Array LocalPrices := #[
  ⟨1951,4588,32768,[15,15,15,34,15,15]⟩,
  ⟨1951,19426,262144,[27,27,96,269,27,109]⟩,
  ⟨31231,228933,4194304,[107,37,37,269,40,37]⟩,
  ⟨48673,905303,16777216,[690,38,559,110,38]⟩,
  ⟨52321,1661439,33554432,[1283,221,41,41]⟩,
  ⟨131071,554130,262144,[1,1,1,1]⟩,
  ⟨524287,845440,2097152,[5,5,5,5]⟩,
  ⟨524287,4112551,33554432,[17,17,17,17,17]⟩,
  ⟨524287,740008,1048576,[3,3,3,3]⟩,
  ⟨524287,3046020,33554432,[23,23,23,23,41]⟩,
  ⟨131071,317013,1048576,[7,7,7,7]⟩,
  ⟨294751,391977,2097152,[11,15,11,11]⟩,
  ⟨294751,750324,8388608,[23,23,24,34,23]⟩,
  ⟨48673,2133020,8388608,[8,8,80,8,345]⟩,
  ⟨131071,171026,1048576,[13,13,13,13,13]⟩,
  ⟨131071,551578,524288,[2,5,2,2]⟩,
  ⟨210943,1016354,8388608,[17,17,17,80]⟩,
  ⟨524287,1307787,8388608,[13,13,13,13,13]⟩,
  ⟨524287,3354001,33554432,[21,21,34,21,21]⟩,
  ⟨52321,169272,2097152,[81,25,25,25,25]⟩,
  ⟨52321,507950,4194304,[17,24,17,17,161]⟩,
  ⟨71881,149710,2097152,[29,29,29,47,29]⟩,
  ⟨131071,220781,2097152,[19,19,19,25]⟩,
  ⟨131071,673263,8388608,[25,100,25,29]⟩,
  ⟨4831,17821,262144,[34,30,96,30,40,109]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid108 : StateValid aState108 :=
  verifyPolicyChunk aState108 [⟨aState38,aValid38⟩,⟨aState37,aValid37⟩,⟨aState107,aValid107⟩]
    (explicitPolicy aPrices108) 0 0 (by decide +kernel)

private def aState109 : State := (44,71,268435456,[13,19,43,61,71])
private def aPrices109 : Array LocalPrices := #[
  ⟨151,1928,32768,[47,437,35,135,233]⟩,
  ⟨283,3087,65536,[160,465,270,43,217]⟩,
  ⟨487,1394,4096,[6,6,17,6,10]⟩,
  ⟨487,6926,131072,[38,319,540,48,55]⟩,
  ⟨607,2043,32768,[33,109,33,34,33,80]⟩,
  ⟨607,3990,32768,[17,80,17,17,109,17]⟩,
  ⟨823,2892,32768,[23,80,34,23,23,23]⟩,
  ⟨823,5516,8192,[3,3,3,3,20,3]⟩,
  ⟨1213,12033,65536,[109,11,11,24,11,11]⟩,
  ⟨5503,9279,131072,[29,29,29,48,29,29]⟩,
  ⟨5503,43823,131072,[6,6,48,6,17,6]⟩,
  ⟨1213,4073,65536,[109,33,33,68,33,33]⟩,
  ⟨1213,12384,262144,[43,43,269,96,43,433]⟩,
  ⟨283,1300,16384,[26,117,68,26,55,26]⟩,
  ⟨487,1208,4096,[7,7,7,17,7,7]⟩,
  ⟨487,2066,4096,[4,4,17,4,5,4]⟩
]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem aValid109 : StateValid aState109 :=
  verifyPolicyChunk aState109 [⟨aState108,aValid108⟩]
    (explicitPolicy aPrices109) 0 0 (by decide +kernel)

private def s13 : State := (44,71,268435456,[13,19,43,61,71])
private theorem v13 : StateValid s13 := aValid109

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

theorem child61 : Derives 45 61 2 33554432 {13,19,43,61} := by
  have h : Derives 45 61 2 33554432 ([13,19,43,61] : List ℕ).toFinset := v28
  have e : ([13,19,43,61] : List ℕ).toFinset = ({13,19,43,61} : Finset ℕ) := by decide
  exact e ▸ h

end MathFleet.W114.SmallForest

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  change MathFleet.W114.HasWitness 45 61 2 33554432 {13,19,43,61}
  exact MathFleet.W114.derives_hasWitness MathFleet.W114.SmallForest.child61
