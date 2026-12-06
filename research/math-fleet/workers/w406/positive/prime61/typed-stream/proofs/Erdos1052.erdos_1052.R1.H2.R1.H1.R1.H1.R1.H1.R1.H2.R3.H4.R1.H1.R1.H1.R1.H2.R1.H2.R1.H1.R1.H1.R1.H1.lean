import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @tharunekam integrated and checked the finite certificate.
-- TheBarLab supplied the registered reduction, Julian Ibarz the zero-three
-- checker, and the W43, W36 and W114 contributors the numerical certificate.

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
  · intro j U hu hj hlo hhi hmod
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


namespace MathFleet.W406.StreamSubtree
open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree

private abbrev B := Bytes.branch
private abbrev W := Bytes.word

private def packet : Packet :=
  ⟨(B (B (B (B (B (B (B (B (W 0xba753ebfefd77fa836285c67fffe09582a4020424b44a80d6009d617cfa7a2f5fc27eaa1ce9ff3cf3fbf7fff818a65834850b1a522a2a80804c49605a008950ed0597769022f9437016c019688006d59207d6d53146e898a805b8a26ea569c104503bde743c40250d4d8b70471702788adeff777082201cd12a0a86c09a229f2dbdeddbd1451144b22168896256aba106196c8698a4aa001624b8208bb25fb6e932816a0287ae942546d9d324591ef042034dba80002b6906ec1f52e54b7260451996f220a2a108426224a4d2a376e3e3f51108188449026a4311f80d050a1ea5eeaf3fb81ec7f3e642842b1540241d1ba437d29c99fdfe71b08aa58b6de0b15294a650a8aa522a200287a4b44d0b6ee3622604b100b140b69dbbb862012c4120891040b95a87ad3f9add97a8722450194ec1620886e6b0288856e0b4003892255076e20f63edfbd0b44b7dddd0e10c55613a20096858662091189220da4228840d552b60bb4e1b44d55400a8ad6960020b6a572bbe0c44ed09212b17c875aeae513452839c1ba3bdf058a9088fa22a40321402d5427d63bb451a0026dfe0ec9fbfe40844843504b519ab00181a5273d00d4429490294e500922815b02099134922851a513dfcfff7c828658a83fc4e6094a587e4324a8a6d77f7e8ac4fdfcf1faefa140405b589b48e4520275878a9e04a0ffe71660db12e53bfff9e77b7fef) (W 0)) (W 0x11c225114b854b09aff30962a110890400db42a89293ef0193b6098835098835819808b62df5f740a94ae01e88042d897d278a44c84e98fffb7da82d15890e50a5dc77282ab0c6f981084468f9e0da93a13efff3fffdfb947a0a8a88a55a0758a2dd7beae414502cb894fbfd00412c150928446dbd148d812869cf07f6f989d643e4df1f6029a06d0b85900248a020dda9c97d80f834a7cf0f140908856e93bfdf43045b2aa220524bd4f0bb97aa92f935009122f200d100810a21dd0922514028d614502cb5072a842412b0044b68894a9b4f04d9f5fca9f2e77b0f012e5b224402b7de8104541a4a9b28811024bfd880cdf7fabfbf272241ec9b9fef8104349644908028972d292080b54b6d12b4e593248a850022010b00db3a50eb7d099450806e4201ea06c24ef54e7e67dd12a08a4625d98152106588c07aef778048046e2e2152b4ec3beb4ea0368058823af5764d5440d136df052051b19444f21d8ab83b51d59d4405882980aa14b02650d7dd4281182204c4029408206a590208e9da2e6c1122880d0d4003ddf31db7e71304502c104ba264bebb64a08826da61c3ba5340bd9d28a8a8582a882d726d88401745c01662818550a7f96e2208622196e84088bfa17e139f3fbfc92722948075eff99e8890021c8844034124a0620b15813612415f8875dba608b150b1a2f97c808a2d99288aaab6048d225a7b0972e7)) (B (B (W 0x122d542ec470fb6def12d586da8600b604552c8114095546e41d2a2c0b35354149436bfef410e99b20507506c8a9f3f981580a8a842214086988a5b01b08a26d5b82588a685b8ac8d72151dd7d7e6fa75a02a80548449a04b1ec3b000b840651ae6d2842d1de9e4008ac8100292ad2d200a9e4fc7cc0f7034bf9cffffef79f8800da96801245b444de6e02b5244441b12e21428988d6251151698214b94477ef09d6897c289022db13088a05d8d600b1046cebae8988d41029c05b6ab58965272a3dc0f2e743d5f90401cdb610799b0d15effcbd7ffe93a028aadb7b278aa5286529da402c8dfb0a20022090442ca1eff7db12952e4437c452d0da9defa9886aa9049b88f77c3e4091a022b94940ade96452de877fffa92802882de1db16a948b7100b458aa42988aa200a2260db1210222112b0251d60811069c218efdd0491226a6920916e5fb06f4b0a28a22037ee923b50b841a72a9382aa59dbdd50101b5b2aa8aa2544262a771f223210d23b9f868082c0525145808576830815a9a8d2c0966fa7bcb704d10b14e43b1141442c5b804001848a8402366502211e3e9fbf2d40046201162251da40825a020ba4da4e7780757b695351410420b02e448005524c13357c0f9138bfdb05ca062c0424aa25d046122d0ead09f9be4b04c0124d04b12d51f35d021522c5f4258825a0d89222aa4b7613a858a86853dba1929089) (W 0)) (W 0))) (B (B (B (W 0x2d19f381ad2700b917db2c00b91887eaf9ad0d0124a22762098825a216ea7659802e9af83dbffef37fff81aa4425d45a5201145bf21eaabd1b8a449a58776a643785808a9436d57e9f881441a468f1e916aa0804b12c006589021534050591202262cdb6102d519b2613545459884cb1efee26a08044b3d05084a808444522088a2d116bb6452d6d2802b0ad48a858806d01c4b28dc5fbde2977a8002413450a42ac4d452dbf2920a447bf268a22288b7797500445a8bb75435524b720ec2d54afeddc7b272051c04209605d524a681d8850a6dcbbfafd04c5527d0fb140c40221120845d2d7042cbf25080145b1ad67db4215a1082282d8b600899606127809456d296aedde2e4bd06c51502eb901cab2364d00db620122b62d11b04451b5145529dfb0e50e04a80ad8a8f6da2d55b4012a605dbba58a7622285d2fd5f7bd0009604b034152106c4b540b6dc3969e82605ba25a681bb6e4f7290ae4864f9fdf9b209600b684224422daba29c242ae53548296149d0f653e3f45254aca7caaefef773754084a60b650a46d8844698844e9ece753440458020b24800582499bc8b4690301886d2122b026881495b60d41c4b6051201c5e2068ac5dd3b115b88046c098d95e4f75022620b91088448201daab266e2ee095aa0a5a6fa4e7e4f40049ab421960844ecef26f77ddf1351545045ec6d5b8804412cc002a148db8da4a2) (W 0)) (W 0xee02b175ef6e08f39fef04516c34554404552c5b0822966d49050b6e494567d3262220ca96650b0154db961435098f9ba6201622a06ddb968a8880504903216aa9a1dedd5201e54e0a2262eb1e6f88580a6ac9dfbba908682762bf430d91dfe93bd052c59bef4e512e4b119804e5b88d77227bef13025808888d656b08b6768885620944a0581a2214a1253651e43edd108986949b0e05b525426f3a4104a22d61db102ed81b624b11417b4f109444b086829a2897fffc0488259aa058690242c402746ba7ca373f94cfdf272a0454db96880801c1b6edd74041015d675bca8420a8ae81f80d10406ca8f27b4f5195a02c514434ebeb504b94a108b0911411cb52c49214412ccd124593a24b132aeef1dedf1384aa02dd50a46023815852a48105aa088da4a8704b7aa1918668ba3fbf7b8825bcc027105b0262dbf88628965a7cf07d2895f3e1bfffdebb6d20961041b12d502c5004aa424541450114818062eb42b55d2096088aa5b6f4665b82650922c44adb2561964414d152760b844259f6f94eb9bb6d4200555b280a6049718754a7dceb14400b448820d49aa8254506b652a293e7efee0951e4f65000429ba0c42ef97b225a72dff76e0828b625a0d852042c8185209654408120b62d95bd4b97262a16a800122cdd52046d096fe94201e9624c532595378549547ba2d6bbdb865800620b55ba408d71ef7b6fa28014)) (B (B (W 0x14110b042244654db51728aa14e5ba54427d82caeff7f9fb508898100a620bc4120201822e1120b644024b248a20421b6069881029205adc97065294c0d2dd9d00886d299765491544825a12d42496cf2f215045b26bdc9d4421a05ab64088a208416c4b502f698826ec1a2ae8581b20969aea4414ef5228eaeb7c4f88586a7e08a0a55c1265420efc6ea1105e08b0b0b07cec000b2d34ef9840e9f9f93d90f8ee436c14442dc95e200104c940b0039108a1ac67e64304912829d84a8736a76621122551d2a0e427e707f3f9fb24084209624b04c596262812e4d205800558520e40328144104b110891100b150a8a6e818c1d685236bd8708a420a042b0755b68ab7b69020b04289685d2268804d5e38688bbaf0d6987089110b1441589000296a24b65b76c00eb01a8ed6d08968885589610a59b2adb216242c4129100eabf0dd0d8149520aae7e37c28a82d515341098258a2084548bb77ebde9e0f006c09002224f7d2406002c12196c4f874015c8222518bf3ed3a44002842cabd94bd71f2139188240241240aa0b244b6db2d05d51e0a60c9becf3744b4cd93dbc7f7fb815aa22a82966d8140240888de529a0211a8591376818029b27f1fc8a6dcf7e9ef272a8d502cc4badf819654ef00b1a54e4480402622412c2112224144954ba804d192ea6e1d2244260922912004da96d613111210616da8359120b7f98140ea) (W 0)) (W 0)))) (B (B (B (B (W 0x82a06acdbc0d916fb77521a8753be03d045ba2eae2be27d0ff89fbba2762f944500515228a25b9b72d65130048ed966c2aa8d4f57d6abe078a222022121b21c69e5f8ac08bf76e4b11782f10b1eb76b1dbf3bffff3272a60a18a2a88a508886d0d440a88a5a0884ddababbbd25a2225255a4aa28288844502c1089d26ee95b8a7a436c509188c06529aa05227647d035ad9ebff636288804150b912ae852bda46da848444510d564976509285181587adf16a920684bdb2c1540b12c6ea07b69530541b12cc0826d170a0abc6d0b105b2a444dacbd6f9ca27c2f04506dcc2c5b8814c0524424a88570cbd2744f50a43cd3fb9b004204a293046cebfc04102244a2345424347b82cc529dbf8788b5a1a49b828508b51395da6ff2bb21b097ef6ed36d8158028885624925751722d1ee4c50c5464008022ca93250006509882d116c0996a86dba85888088dd1b8896885a202896a8edd6d9f7b60354b1100b05c49685084436b431ee3704118a14d1d2ae81aa586908df5853ef9d00169c78d797cade81040d22506ca1d8bef70608ad21c8506c81e24df74e31bf4341406c5b0290b201222444932a54244a280aaaeff321caf7e9a637e5b809458a4a8a4c88256a0712e99ecfeff6502c0405542428aa25946fbb2d445b0a8a8ab6a5226a6fda6d0410c9068a4441ddd610c542a5f31d2210bd54009032106209af89841277fe) (W 0)) (W 0x5a8a4d84f502bc2adff84cf878ab27ba822c4922120ba0bb4e61371dfa128965449f93b4104d778078014dd12c801d1719fe4534f00154b51a34b82ea2640befbd7fffd1411c4422441b15024229136142962698722156e51b5d4a5f30bf510c4168a0d2a1680d0d4b604445b2f014b10778d9bf29d3f002ca589a06c1205a48248b0e7d7506736220216224442d9d0ff5bd26d0722d1355014dbd6933efffb405449f4e250043521da3420bfbf7ffe7d2a2a1628da82e916c52e81c8018840b4ad4b0150210300dbba7bdfeb1cf7149080e616800622cafcce3ef654f1eff3ef10c40251d5b6d806ac4ffe4e6c03115b201109951450c50629824411d0db521158ecb609aa8a4a804aacdd46455497a2aa7770ddfb44b1ee1d604b00a8d6b63bfc3e0505040168db488252011445046d5b2ac825ce815822b711b0254ad9d871ab1ea8aa28028a60cd7a68cbcf7fcfa708dc5215519702414ba5cb590a1bfefcb20fb1e06c2920b6446c81169b0af4f6298acaef53444d7622b044506c0b41b56da19ecfdf9f9f8a5a7dfdef1d8a4a512d558400b1e503c1b25efff7e7fff73d44c5422c01c54210dd1a62832268d9521140b8ad4bf8d5fb9c364191224d14b5753b45a5246cbe0b45885409512ea58fda93827c6f8890585291985051e53e1104891454677dbffef3091648440209284c887d43be2da12254254b91e4ddaa)) (B (B (W 0xa8aa2a2284314792760811069204499345004c4426c438492eddd6549510945a804d11abca138b1f321129471437162efd3a1becfefb22544cb96002a10628b442c01a189df9c8810eb7677a94409670b2542a402da425006d69d4fe5f34db9ed921041cbb2a5aa006209d63605048a05c8b6f906d6e45d0a084400125dda01baf303a1020852eddab8fb4e37144b15155514140144a2f4d66d0b54b1444140b45b80c2f4d6407444afdb24028208244a1b489414d3bb4b8aa7db4475d35da22de5162a2a0af736603d1d8a28b74e170a0b15219108002195874208884e554401c052b6982a5a529ea808d4b66869bea18aa48858b61441cd12e5da2515b1d492140bd146ed92aaa0d825a15812c5023536092214216223b0109425912e00de882d44f0b62920f50adc968a324b2c5e6c12d1962a2a96582ad9ec43d1b2e0a518efa6a2a564ecc79d3f451555db960a686389884d43510b416a5866fafd969484bd37d1ba2988a82db44db9030510451a2a36a0a22068db969e882a20b694dbb654d0005882882d295a02048a3a1ba0ea00d12d406c7471bec174278702e26e8952751ba2ad272220b624680b11d59644f4a60b4504b55ba2eab6218800d402514b43b1416dee5000b55b42044588e046db062a166a0d0011ada7ee7c3701029d808086422520165cda2351014460a5dd1af8de0d4088f4964401c49604c5e2) (W 0)) (W 0))) (B (B (B (W 0x8296844024ba2434929cbf971aef2922c05214a158a20898a5095820028e62b3f59a80adc52d45c96e9be04b52524429aa8cbbe454951086a87edf7ca85808284b05c40241a49c2882620116da630d4580224482a5dd4612c4b68a20b6151009a8d8d225e8eb921ab5999cde9d6c00086229ca4300658908c4126209a885a8125104b42d15c4166e6ddb13d50399820855240a8820b6a50816370dd1e4bb85804ad7a4c910891028214a1a00678948840201c95d884049880410117d76b62444a800913649402d4425a2a86d8a882dd52609a25a08882635f0497e7742548888b0365184f959aa02608144b4b4db9a6089d6dd9d9f8a2a0200a4280f908808140bc57a0f1031448858820052efd91204ce0225f06d820867ebee0491025200105b37125251404850b00b61fb7b49450189df25df13c41241b12528b604150bc456a428e896868aa5889628b629a2258a6d3e140108244422762ad9674911107f0bc42750f9691211edb3a460ed82243f88509aa8e63787bf59359320607d01122109d142a2daf31b4884a42750e5f74094fc24888568597e7efe3e446021a0234540f4965000281214db084440229a74099650ac03b1eb78c98cef34ca6907d848c11280282a05bffcad9260012004628920621b88259b024224409872ec3d9048008a38d5bda7fcf7218058ea3b0ec052c4a7fcde13004ec5020922b6446913) (W 0)) (W 0)) (B (W 0x50e01211e71b886e930022519526e934891a9ab8c993a4a858882812145817da0662aa67813a0988c86d5b3b5d0a82d42ec5db14782196aab721580aa205886d096221122c4db8547760403e03f2d9effc4ed109d643be27df139108912096a4888a2d142928817cda243d11152952106ee950112050d492a247692a20b65135a9a8081290aa34df9b540414db9aa0b4f3e90d00942245f7369c2688e449e5365184a0625b4b4145808848f576a8d61da2f70e1175e80d145bbb13092210098808ac4d881495742812902641a4e94d042c342844d98bed421e5b2818f71303154bd09aa21a20f9fdfcf33db9273ebecff744450aaa2d4901909e6d4b11002c5b6213406c5bbb4418bec92605b5856aa35b9370e33d01d8669a4aca5d3b7c0f048990900051b60024220a1a3d1161970a6a69ce0788800c04092228512428c14e8e87f80f446cfb71fef713f4255817881af25068be83f78ea77c096209628a1a3a507d03b562a7ca9fa225cffffd1315fdfd7e810a62830862cbef4b6acdfd7d2205116be787000c10791f0277e092fb00050a892acfdf3fffe7ff407082e02422122a44a4a24b201020024944822445918824109288ec03255820418992a09104b1248a24b0002cb02e45d192a42842c59a8862c93e1f0848b40309620962698804b18458088274d72e69a7a848452a828058b62dc44640406e63495169a211) (W 0))))) (B (B (B (B (B (W 0x2c1085d9525415c8b721b668a262232a5205414bf96f4915411148d79208d896042c1022b581506a2875b70932e49e04ac93cedf9b281060490451049565db42515b031b159132df9440e9c2af078a1451c5d2858a54451555d1d26849406c4b209680b6187a77aa3a81582704dcf7f47c771b0a042c5b2896880da022441a229654410d4815953410754d414da70702b005604b43a48248d01222452258bb5315c0b65bbebd43548b0945728df50e2488582051b60d84d440b5a4f640d4ee25606b7eef8b968522506c32b9f3f9f93d016c09604b808548a421d25252a9a743d23d45d0253f419aef090558960044aa2a884440224ed12dd5a10762a3aa06a5125449d5844aaa864c4835189c1449f6f3bde77baa280a5880a0b2a5341d8058209686a8965084e819b60280d86bdbeefb268825882545e4b24feeee1440c5425b2a828d2508da12ac7d4b01dde2ee0d9564dfee444540918b6ba022416b133ddfe137114572370555815a725fbe6d02502cd900110a62630b50b72455d10116a8824051106edb12b065298274818890bf9b44e9864c8888687b6bdb12015d2c54aa6c02b6f54ec012111a215d7e09dade10096249500b104b88ada6c3dae477aa8222542042240242eda5ed6da06d40dbd64b50cbb7778850114402b640004b8844a6dd166ad32d406ad350441140b86cdbb66c294a0541556c4baa28285204) (W 0)) (W 0x14d548938214396902aa44011114cbb2255541a47c2705b150a0a8b676a2bae942b18d321b09882d6ea1d210d4964c9e882488b204b184482840c9263162eff3efe98188dab28d5c220803043a40c2b6ef2fc152be3b11494448a4e6eb7fbfef34441040c5b66d2c5b100415db166289a2805820006c4b41d5a6ed16886d4444a0588aa262b7b4a1888880b6b8db9600ea5b2a289a288248df42ecbbf7260a8a44406c4b1114e94284d894bbdd25a2be0688004508df026edd40e874215cd2a26da2c06ddffc3e05506c6ca162f77b770b458aa0588058dc042ab9db50ec3b09145b285254005b5dc017dba6c8f71d22e47c872205145b2836bf77775b88100b054451246a774b8492dd9b68a3b61350b67cdf962d54b42c51da365052104b5200c5b61444a8684c53e92d84ed2d49401094a576db09685b9b654994001420126d2840a9da345b8848248825882541b174221289a06c89203cb72551b8740722124d448a90de1d828d04b0b12d29002f75d7a4c82694a008d1a61ee7139ff8fc7d8022db414e19f3f704f9bd03240a22105c1ad8584944efddf9f7408aef0e45c5ca850860216ddc651345dc3b11958562a3940dd1d8d9f39da4f72508da96005896bf2541b114d19228e90924883040291245baa148d4962241810808b6fabfdd52b48902627d0914b20b244a55b17bbf4fd1ef4341140b40a35ba296ef3d11)) (B (B (W 0x1e7ecfe71314b005a82e215204c542dad977bb21a2777e08488ea5f2eb3f44aa20021444b7250191a834a9e06fd78158425580626b69422520b6eec4f94fe60780d842dfc703b0142402b0856081282025df9dd87adb210209448296508492549e2258324412900b151baa25c4460245912252ac86e27f7fa0d0f6f9e987df1f20014484d0014274d70b24773b89623ecd3fff10412896ea7b1620a4a096f0f9ce4f44a25a53d504a1d4e7eff37ffefc7ba04a0a825892281602209604b150ec7637d9b489222222bd8dedf9041165d97a3e1014818a2d518458dac2d2447ba24834122aa26501429a826278cc4f029610640aa508ea1a3c319f9f8a6afbfc3e446ebef7a534009405eafcdf4e8522512c51bda98bbb9f504010d042a97097d49d68279bbfcfeffb008b294200c800d14d059048d0b483e8f57980a0d89288aabecd2182c0eb36b61041c4ec86224554a54e7eb70d8a8882620b7429bc26a0628922b0505496541411b525a225306e1b88850815db44298a25df2102294a5379ef7c03a488ca5fdc109fd8ed1451b1006c9b5b8a0ad7e07edfd8bb098a2d11908075af2d816bdb1d8804199b5fa2084810e4ea008486b6e47cb7ab52b73d1f0884041045519f2a88880411c5b2ad210a5124345b8228b65000db92100ba42228a27d314d41040bc1dadd422cbf0315cbdfe71311a4819688bd3bd5fddedd0281) (W 0)) (W 0))) (B (B (B (W 0x5494b725d3e4272aa8a5b2e4031b1089a088a05808620b9120961495eceedeb6a5828088744bf56d331189487e97341551b8b5a44d052d9536109a80480074b68e25a122dd40104baca122b02545d49198ee44144b2a0214159a05a2000d54d004c04210a8087447082290a2d26ec9db8075b1535a02a00281401aef6d810ad9fc1a22889090e46f8185f67682209668bd897a4f35442488b2404c1204d12d511272c976df10b50928942e144ca02c94c60ea5f3eff31335090258971f801220901495f442b0e4ff3d95fffdf30b94225405c01226e643fb5b8222106c13df9b022a44de35017481866ebee3f9fb0ed10d45eaf321be2729280040432307820091206a5b539521826083e8d7657db1535001894802964020a1922809b1929ea8f17e0189d211c4425562fb9a4c48022a02c4b6d59a120a00444848a7504af27d0bb5ee36412eee54f38916a0f601085124a2ada91a2241694b02aa94a6684addf99ef6e7df77a0588220ba8b7582120824412c412c49d4eee7f710b48458a0c552442d105bb7279608844888a4288800416b3b946f9708e26ec9cfcf6f136c04516cb4dd041254458222a8dab6ad8980429128c9770908911451515d12726b529efcf69a0268101d6df64dc10204d47c7e778120404582685b539521021ad46dac2f760a62892052402221dd132c51e3f92db0f912415d6fa74cc8fe1e82e802) (W 0)) (W 0x168ad0365459ef5d37149d828aa5d6ebbd105b540551910aaa8048006c6b770db42615e56d9b00a8d8b21400ac6b2090dfb7af5301b074694369f21d6f531141891401c462828202584345d554cf772cac4d505140a84813918a2a4d1421ed9dbfad878058b604418d2d0b105b162210415bb640a2f476088a850869775f80e5bb0dc0622ff6eeeddebb412158222116a2826283225190888d20284291140585df92ee7a179620480d75a71af726b436dd6c5b52104b42b11005412c0bbddb92028a6d898888028822c49a8a8aa0252c2555a57412041188ad5d8a80589a20428814f9d2db24086859ca24f8a5a1bd77818d88604b4541d19620ac6ddb4d50a48828e7d3ed0b11451101106b886eb7001b1b691304b14420459110a9229ce94e10586a7b1620168814d45e424dde3b859b28104b394043f30d41c466f93d050546f8be760a48ddfb430590cb0265236d2052bea74d105b885054efdefcf94051503540a4085c7add75dff78bddb640a05c8a8858d66d13400200a80891a620557c082ab6a5222828a01120d97c2052149d40b1044b2a21cde7bb5952441150808ad02e518810802211c17a21db36154535730262c7d4f79ea6e87bdb02b191822836520505bda5340102d8dcb6682e0dd5da34416ca40220fa7aa18ac0b5437513a0a5749b0a6cee7cb79b729bfc0e4541a4088a65e942248a104b14c1b6a509)) (B (W 0x96322192dda3e4f30314e496e8fbf94401219ecff7fc7a9b6e0aa0b62d016d49c01234014412c496a09614954cf7ee10047a5310109182f5d6bbf3dd2528504453001bc0028180d06ea6364048b04459272ad97c3e69a87b7eb73494a208ca859adf22c452442354aa7782160aac6d8aaaf5c0f7de4044000c314feedfd7495424880502978676a04080a2d9f2fb7d1f22046c0102e9fbbecf278ae2a7a8be9322a80815b7a194db002d516e6307f39d4f04c4962202826d635b1a8a10c496a0082c51b42d354da2a82d51f0bae9a68880da168804e4926831a192c9ddf32b42d5b60b110a54106da10d449588442458686d88256a5001204e02ca267f3111a9124854ecc9fcf9767a02279c3edfa60e04886dac21520427a2b615d0b68a7b8ffb448c7cef4091406826425052bd4f8a537fdff30da4f47402206289a204f5b51d88bfcc4d406826fa92222012c4d61009166cda29c895053041f266dd347e07a2685bda46a008a26d4d1539fb5084ccbea73a9f82a8da5205150d41942d14aa1cea770f2c1072f74e11e1b67b7e3f45505c42d408d8e885ea69a2013401559d1d2242ac292242153bbd0f00b12cd44e13914c7dfe21fe7b82eabe9f9fa222806d090864aac9bd2c412c50b24b20620b0181a527080125146cbaf389885c4a7eef860222b62d119100624d4b55430462019a1ea27b2722011d1b08c042545bd6) (W 0)))) (B (B (B (B (W 0x452810b5951800629b5d3704deb50d1140b165a12562cbcf9628428e50a448117a2a5a12112dd1a3a836a85f7ea06c6b7ef9502c1404c4b6054ad45d03a67c17f8de3b148902f33b44ecd8f74f9508aa9682082d363d1b408c8608140bb0ae2189685b881d3b81b716ba0e44b408b06453edd8dd428c3640b1753dbf1fa037c2ade37c7720722252a4e8a408505862a1f542b1109b4b68090444d0029b9b20b6321ac8dbda098a8512f8fcf929311f4ae743c412c4129b82d8ce0f600a220a22795d9b88ca4b442d514a98ef793bc0d6f7a1002100944e540344250949f5e1f363be2f10c442214502022681f29dda8bdc7db277201148241122145e13509128ed09600b244a2f15b99d80886d0962be9b4f905d2208b726542252da4938a128ee00557288e8fface73ffffedf27f2893a50483410006089a6225cef89855afdcfffdf9f009a90488aaa01a209361208ea66f73dd6ff3e3f90021c54a44d1105b92640089d5022243aa902970000c4426b224110092216aad6de424941886221d726500402aa5b2ae6bb07d67c8a002065b75350b4138197bff703b45f4a31bf4f1521021135b625482c7c6fa042c04a6f0962cb7e27b34f1411eb4da6cf3f0144200680a6f0240238a90897f4108944d289220004502c0584404ffc04012c25ca16a101b1948758004291deba49278062d99a504a3dc5f6095454006ab39726) (W 0)) (W 0x2d4d28547a03910822442a5a773b44ef13f6fdfd90243f55b4f7fb81224595032c11042a53e75032f97c886afef3bfcf0758583e7c7c7f3ebfa4a04211110b552cd046a88a14a18a14012ddb12145b005a97a0a6dcb60d11d20e91289dfd26db0d14502c44b114c492a0150b14f92e09a0a2a0db16608175dda5ea69db402212298a84068d04d5261485aa37353d144a2254c5924902454123e81662211aa2ec760920116c4dba6e7e0fb1541128d442affb361191f37b7e20520e54a4020a9a22201622bf85d6a94a00d82051e804141b84a28c402c854b80a8fdf914706c7fbe5341785b447576298258827af12e012d5e9708dceef740052deb04001050221271a7a871beb35012454bb598f8e5b729b6db162a8058d63504cd62feda542db45f03404b055dddef440416a212bc74fb7bd9bfcf0728b5d400158908482f4b13448834a928225858774900996ea9e2e474aa88b6de0e91c6e39e22681badf33b505175270a9f80080850d1d60558dcb60b45285aa8a5ec4e44656d27a8b60d38c4df4bfde79f6f88620182680bd14275bb7409111b110b91225132995e88aaa6f30b10db709db817221525c452cde7031112453a100962a1628932d2ee442c50b110c5b6858a20886ddb122a88d8962d15152d29caa5b65d020d081da15454d2149450802a52512551e986da48154d005040b70440bb2d4b15a8d8a9d8bbde)) (B (B (W 0x100181405210d4efa1e703b1a7a2f47c7e20bf7ffe8102419a88580a025882a05d02487521604d7db71bca44246fa0a82a9d04b04e8848916efbde13d531fffc8988100988b2254402b6a41baa08b1001151de1291bf49012452a47a932210b936e2deefbfdf0fc44259421508100b10b437b640882520d6ae1d581a1251445010115e6388cd7ddf02f425b8789f408810092444b1141441b1d56d53132a6803a86da9b0df29ef1dd888d88448005d2810448a2a4d65d72603b1044b483a1513eaa1ef7fbf0f1110d4dbb6ce0722841411144b543bc4dae4cdf750144b1540aa0cb13450a93504c57aefef13c496324124dbfd4e10c5ba0014db426c1101b1042205340d11045bdbdb05e84b0254b6e096aa282a5adc4d232060d9b6f86b0a1250dad2dc37f5340980dab60410db1200288bdd10b050ba374448502cc41222b5b60988da852afafc262a3f219f4f55dddf291391f8ec4f010d0850a6064835946f08a2a1d5bd37140024604bc4f6440452a41d2245114a9bf8f91e088044032d5275933d11415b6a3d1f0a01684842353a14f24440020897a54a2809d3a46ad4244c629f7ffeef096a1d2012c86d2c3b3f7f3eb01e284213144b04946d89808832b56ea140082401406a6987c0b421a8e8d63d11096221164891864840bfac8a938a2ad4c9773e95bf1b08b60021429b218258c8b52197ea3d11291211b525c2) (W 0)) (W 0))) (B (B (B (W 0x35dba82020b6a5a0b725a23544ec9ea6c2bb85b211d1baed869a2016eca92288502275258190844894a4a24a66bf8900581ada3d00edbf09ed5ffacd7e9fa8f79da80610a15843511240552c365551456d04b1d474bd6da1806297652baa0aaa8228b164f2f8be1bdb520bda5f00620bac2f81e876a9ee52b0511bb721a242b475d94605b144b9252d0d416c6df234157cb7559b285bbe2928dd9d4e5487a8584a02a0a2b654e43436041408b0446cedba2c1111bddedb20a06f5b081355be4b01df6b62eba4a28aa82820e297000889446f7789b06d531110d297dc434440cbf7fd3e5545b5d3bf0f458002d9ad4bb5a40a20840242dd96f64d799fbc9f6f8805aaaaa02aa0d8465105d444bdb76d5b8a0296222876dd6d14cc21f6bb0eb4e5bba1aa08917bef1da04a65a2b26c40222235d5811a414461e213d93bd1435011addd122551f92450e2e72788a26c648a08cd9f1f9c3f7d7e208a2202b62dee02156b6f315b70713e34a258a242a48a26414428c092eaadb41b6920212a0b49542c51106c2b2adb4210899a9eef422d4ea8082d016b3b44447efebef40425902269e9d420ba435ba4fff5fffb278a0011d12148240201885aef64fa122d950480d0a62aa02c89cd175e80889f54445b0905b525ee14b005dc1aea7c3c018a8a8a44442c894a14808ae8d48592afefdb54048448f76f424045906e414d6f026083) (W 0)) (W 0)) (B (W 0x2a124504458aa88265e9ba8458882891824880f6cff7dec51d62094488042d6da26d7d0a22454d53eb132d3f7fa12a02d4b651b74b3eed124453406c49c00204b1249a1414014b5150da97687add361394b20301009b2d10379028ddf7bd4311225483d82842a608886d81588880b7b43ddfa6dd09524545000b11202836b625454189ee1204b1054249a2f2dd6ebaa9a8ee1205515b52d4165853df6d03005b082a9602087dc13684db7ab227825a7e81e6434145502c4514f1edb6e0f92e01b11405550542a020a8db960e0582449b08c44224680955e2dd4d413b215241b425446589129b2211358fbb03c4b6a5121110db12148bdb448520126d2084909c7c43d0d8523b1faa2c542091a297eff17d3ec062b7a722721d224554a5cae23f3f10bd0d101bb8357c5b93f73e7d3e01c8950088104914e910c4927513c50254b121c452444088a6ee17dce3bd6f533645402a222842ed2d10bd406b1a227403f90edf43002594100900098908098ade9424a213588aa6ccfdfcfdfe0e1121529b22978858c0402882adf79eea7d3cd453e47dff7e0f44512c1fa882aa082e31de4d05d0faba4b105b88509b05802d5503b1b9cfdde71ba00a01362780652182202a160a2896a50844b07651ab5b2896fdb6655ba808b1140109aad235016c296081625b2042a40960092c854935e952502c51a4a0080821759ce2f7dd922042) (W 0)))))) (B (B (B (B (B (B (W 0x288a85ec25b65b8a52e574491504848ab6449358beb3444b44f2e9d20af8bda4022a8ba34b8014142192a202ad4e873a5050524e55e4dfbf270822a658960800d62d14a8a58ac4baa78ac43adf3b9f8042ac81422c542c448ac0ad03a4482210b9997fbe0301726d80d6ee10318ef7104b8c3bb0d44486fa103ff1f9157bfe9fdf13908246d750039894fbbba96c8848ef4d0a22c496cadd5032f1fb94eff7f97703054850acb7250804488084c024a0244488a427225100b6b144b3ec13844012450a8a74a248d1960404b1c012b4a5a8f8404544006ea1c2a522a8b6b601968808b6d44049512812c092a212226a4b446bf33b29200062db968802dd261088a50ca44a99100bd124efdd09882582d812c412c5761b8850524c9b6f208009a4815454698090131208502096ea123f112d812de3df27eceef91e08812505c49608625b88400bb54da810369ecfdf032ca49ba085267bdfcf078a255832a920526dc0752941ad9d887e3fbf3751a28900624de4ae27c196b8cf075a0222026b221225245484e814ad27f3f9de4dc31290ec2d408408817cf35b962d02b63807b1dba73cffbe074a204448a2840844522410728008811a4b88f48610a109b1e046124a046089dd8448440184082c41b174872200c5da116ab314d53644289404c0b6a50108628ba8ea81820a8a4444b5a5815a6ca05ae73b444411f56d21c2779d) (W 0)) (W 0x9226a296250181ef660988908612b70944e21de26ea2f44ec17a0758d6d26468df89929fef9e885041546ba0224815292a1d20a0b16c0954417a2520a44d93db101b50b638408cde7780d8124836a14420840018e9361692aad6216221a196fade43f9fc3b7f1f2896201b224068028982ea7743e27e13d14e32797ebe032111a90062db9254c41680b6a5d29edf77df37940810444314114040df162065976c9b1444a8b64d41916cd32d945b02ca162a5fd703eed7298a2211453681fcb489f85d1448e100785241298a04801c081ed0010296080842104d9028d64401c5961089ee0780101042831265292241b14412095812459a0042b304b12ca92880d896657f3f40883554042ca1222116a2925dba0d2488a61c28442245825802888522900b65db2e4b4f40b14023411044b56d5b920058884048db2dcb9204451302625b5395f4ee54140b04301541a02c1409b150a2920a8a74a0a4802242045b201555ba47001696bf25dd9049efd27d2052512442010326d1844822168800b1b114d9a59256b597408e9492005ba058a0ccb6ee9200a8655b168a2211d5f625fb10542c412ca1a86a4b93bf7f2202412c54aca90808a2bfdb12a8b694a6930a2812055401dbb66c2c5daa20080a04154bb4db96852240118d2e14a01495400c848a285224a848115e28ba4daddb0e15510b75b7349b14f9ba13145151d4b62d4b)) (B (B (W 0x80a0d6057a971441a4a5a96e533745b8500405d7f5de1d8a20ba934436d8431400edb6bcdff3211c1012b024434422d12180122209624928d23b51104b52154009912608642016b42f45d210ebc43e00600225819210e981440805704aa222211688e0c574494141754bd25340590880adc996289605420122e324624902e4142122d408452ea907882854f27b82f24f50f9d74940c52de9a980121c8a984491a24951c51280024068074c395002100815a98a848a4482b645006ae6d73d095a424b8a628185c06da14625016c0bb12dc416626bb27b978492df03412d65884051446dd9121189aa20dc8986d8be7782b2edbb13205251259582d89c0ec548de1d08d80a0248a4eb408874dfd244800d224aa27a2fbdc90fd088448a40145b2070168a406ba0f5bedb12a2704ba7c807880a62692012c4928025502c14a1f8e4bd4d95787760f9f3df16a82dbe00b5d4c67b9a04b82d44844843844820249d9f04e90605b6df10eb6ea8d8a8a8aac80dd45645dcbb001495012820369620a0a25351042a019a521128a5268a02588025442c11a1db44c1b6146c8d77379028c1b87753110f9f9f6f884aa008c54eb4405588a220fefb03c0dfdfdff75021224244ad6b5354da0920b6de4075e7f7f90465ad9bc83700b6cdf92196a84023104b1172436c279177a210edde43445009c542d1844ab61345d51860eb0004d06c6d) (W 0)) (W 0))) (B (B (B (W 0x1958a8261f80055214b0841dcf5f92f716a9682ae93b1095a213b5789f7f7e87b214a56e4300d05014c452c40b10a109620d890a154540b5b1403a2aee3b391d829654849268bfef2142f89e20962011c0569363271c01024544406cdb12020209118aa4038184084592028a2d104b14d14b03552c5491a2d8a69a4e88045525a19a693a51912a5b62ef15e48428af937c28524914c8c57cdf7f9fef9243d1a34082d8f6f940c096da9f1f4a45a02c2d8ee71708241048022192408824412c44c23401a50bd1a643244488da444b275ffff94484d8d83e05544255a2c24d9352ee0f0104022c4482d892584907da0d245a8ae94d41c67d3d101555baa508a0155af96529ba3755602188252aeb042c014b0296502c144b104b80a8fb6ae7bf9a0ff5fb89a0d60e45117fa08446522451f6cfff004075d742b71af77cc79ffffb89088893228a28df01c8777e88ec13542c345051020106e8de17729b72f7a628880ad6760bb08e1e683d9f3f65280401c4960815eb7820b6445822a02d4457db14d4b250e1329bbda7088cb2bfef0e5084448825caf02142c50284db5a9c04eee4fc4e1044eff9fb2928d21411214284e43b6512647eef7efe4011620d4502284b55eca44a250d05b0042544a1820628dad22ab6ed960282a4a04440f452f6165a2a02a0d8b62d008140da2588f51a4ad104c5122c098a5cb2ef0112a55bd4ba) (W 0)) (W 0x9640b184224184221504b1244550e46d491414102c24bddeb65450a096a8aebb5028286ae94040825896ee7a1b7229824403b11491a6e67bdd44e63bb00df74e647e77da040b4595858280255b0a02962c544151c5b654101b411114dbb64450a4a24a97588225376daa088844a55ba2588262a108b124684b53455521f2dae92660c33411d0854024e866377937150e85259f0addef6e52101b098a2511458aa0b63441b160b661864db701cf965c22aa5e3c79a713980dd3e4b01ff27b773bc402412c4bc1524b1321625ba772370055b1a5a8206f1a77efb6098a2541b12500aa556aaab75414552c147b49545b9330447bdf7753505411c1b6b5fb52d65d125481d9962d4144b5a40d412c49853109b1d416a088441b88a8deb650b10b2869fb7c886281622f1522504b43f7f9bde7bb50248720a86ee9bad3a988926bdf9f825882481019db14ffd22d05111429283ae936882215950cf5de4d50214211486f5320452988a0b6644391224db99b883b44515ba22096f67dfe7c07421110db96282270db9282dad6298a05002400dadab5e902edf17da0a5cef77d170aa82d656bc39fe4de1d62a3888058162036126d006c89201722c1d2ed5201c116485469ed4494d69e041d77fafb49f17cb734a1e293a528a076a9a4dfa596760b11548832bf6c4b116c89a096cf12b1892242246049415b922825dd256a096209a5)) (B (W 0xf5044b7cbfff7d02892022e2bda50b50d4c27e9f2d0922c1d2258a40147d9785129bee404900e9923ded4e9efc00c40254ca1f4b601d22112d51bc6d2011c604d40b0517cf6fcaef4e0445639b04b54410a1d45144d0b6ad03116ca1c25e4977868010e97d888875e8e4fcfb094560db44ec032116dafac3efef13b1447b27400b1d4ddf218a0410c983bb03f11d80dce2de1350351491e39b4a9313c44222828d0d8920da537ee31e22a2ada9503490c8e707da873e5ffffbef4f548422902804116c0b5594f52551282280b835f5a58800db8aea4b250189a009b1b1044224e022f1fefce7d381d8081b005bef13825896206d5a7e770722b644d484882096b6137980620b11013210b9bb74f9bd1311b1e19b28225541f9a5927cbf0f402c044b601d2241c4b658608b1001b4655da8b66d200141880011c0b62528db4c9454ad1befdc0180620b2d714e448a28a8d29680d8b60db40791882842048a12dc3690a84aa852f9947b13b4de63321f204593b74054cbef0158a808a46e32e6874254a1b52f4088906b3be50f18c8844a846a5902107b5b229a277efe44c5e79fff7b872a52012514950460b14ba29204b5e40355a5c9de505484aab73bdf892028912096224141adb79bbc0d41b16d76b74031ba5104856a6bd3545110b0b500db7e21604ba06c543199a0927f3edf24028a3544452c9102885410bb97756d20) (W 0)))) (B (B (B (B (W 0x9f88c8bf3dbf7b00228875db3a148ad812559114b10592bba82500197222f2f98568f33794084217c040d87bbf8982520f6cfbfc061680858a14406c29dc261511ae0b515bd3a62260dd96a22cb5387dfb104b54415014db5201942d11412cb154217b0f84244af2fc6e09b684688d89bba92a93a2484494cf377c7e9f4f044491061204de962e085812544b43243b0212846a80502a12122601aadfe7f3f93d550db00425160258a2ba0ed10e05588279c79d2842a68cf5fffd00a17b3e546a299080625b124453eb0985228ccfe7ef3d4480a5222204c576ec784f4488a062c11d4a3b149fcf876886ea3d7f3f002c452a12a403215454b1104b8adabaf3f3e7a70a882222203a5b2042a4d78622116d09da52130aeaad819020377fcf3750a1a58288258a2222289a6d0996100bb00dd30e2c4522524435c002095ada4082d8928aa2728976a7b7c94e14146d3a4005722441b578ef20db4ba82744b5781210db12a389d0a1f7f0f397f2fde4f93d98ff9e0491224500809804b0a55b824049bdc124daef044091685b6fc2fc021862a1085822aa98588a0ab78122625922dfc025e5540b6d50dc54da8bf57d0a7eb4c0efe7f7f7f31391a02569a1ba8df9f7f72193086a03a2dd0542110582dab62c01882545a553d109110a82442cad4d441b5882a5bae3dea9a2a5ee00e9cebf1fef505144884011d614406c81960035) (W 0)) (W 0x8268da268885f4766b08a24b146baa4c10b1f93db0ef0922628144c01608911415d3b1bb2e10906cd644b444cd6fdfa7be870a2852b90031ea744b104b19a260adff0422115b88f506588a02624b34108b7b3fd4efe71354dfde3bc442058a5450a4a2db0910156d97363954cc4205442a1788d0d21454432d949d8258323ff0f77b82f8dbcf272a444811451544b785200266e92588442cdd864aaab43b440815a18a44252852a5dda6a0a25d889e00916cb642eef400045bb6104090802da4ed85a088a54c11145b22a99692e613c44284aa08b02d22bad43454a4a225dda1464c5b2654e537e4763c7f6f8256201111c52e1051b12c0b51b1452888dab6414b5b69c0ad1b22967c53c5f77d8804b1842229684951b5ce9f1444022210c5b674c8f7026c36de6f53f512de937223887a2d6e43b14f51228844e996a82d7f9fefa988209622105b5004db02e96d096cc34bb5817d3741298091b681fcfd1e22d8b254623ebfef00545b0862094211c59620162a5251b42545d5121537dd36505240441224888548130a1491ae07162245114b9474122c440a2a42416d58ba9320d250a49322a8b204d492808aca5b035594b754445b54b077870a68972a6c3b65943b54548a58a7ca534e10221401b1f59632873cfffc408b87effd7d2242114a131031f9ad4f3a24f19efafcfd9e20088a6d5b80602903215226a0700db540)) (B (B (W 0xa44c14152dc4d26287586a88ca022124c8c47c2aedf7898a7f9f0f91a8962a8920a86b539defdd214a006f0224709bdc4b4424f47f92edfb9d12b4a6f8f92188855896258886a258aa4c880a88b65054dc650db1b1df3b01b1b100954ee3dbdb14c51214298844aaea365d5251458a60f92d11d542dd103dfb91edbd0112112038012011424f4408210211b0d3295c4ae57b4f148140ae71a713c0420c72dd4d2a02b150a7d313c4428a680cd4cbc7bd4324c8062a7f9f00a2d640c4b61001131a2a9f6fca3f90a85264eff7cf0f842e02ba64d303014248760244b5efeff3eb3f455150b1a48aa6a808a4884dc4da6e22684b108db70948d5944d5a114b54cfffe7ffd7fffe018840078058a23c8114b8d5404b361160430031059108b1046c554c94c826f0d0da1325963e7c7c3f51f21ea808d8b22d10886581256077531220412c9081d8163000b1543654223a2120d11411b505580252006c592276ea816ac9247243ecf7f7dd2112d578bb134022b44eb07472c79d1265c0009475f97ccaf59fff4020885ab615826d253cf1e3fdf389085084b409c040c03a01082cd5de005154f4e24375a8f87ca2bc9ffff91021a0850455a1a21209914843444d01ad29e1c3e7772086d3b59e889a82da8420402a0828b66621057197a8920f6c4465a1368888b6040496daee3b15c4568104b9251110b1514ed8e8ff867afefb00) (W 0)) (W 0))) (B (B (B (W 0x8d344ab32ab64817893b3d44a2acc493cf6f1344c042508e5454591a8a1411cb9260094b094b31dd0192936212519ff8f9e078efe1ef9b20162210d2362102624b40652932b9ed042c102a69884c221341ea3b296aa643245c122e38de8462f7def3f3dd21885044c0968668ba10010b458a60591aa2ac04dbdd172a010ba44843246849d042b1e97c37410442459aa0588a28962096100b2e6d02814a4201ec2693a016e86ca7ef43246009044a42244a3a010b2488dcd214abb22a65d3d9ef4ed0762095201622412c4df5fcfcfcb66529088a34b52d05015b9608d8b60044225e1d92ec13f57dbe4b10a12215d5d28e6403d13629aa04046ccb96086261db126d0bd1684cf9fcee4e4111e1b6258200ccb7ebba0728008a0800261261e924624b10810412c044222c092512013efb14000588e880c9a11091488408141504db16c4b6b577090155743712108a749b8a2116a2f97c2f9d22df4041b1640208a86b96a2e4ed62974001e69725130450ea2d81405db24301223601559740422c917abb7fa7a2f7925d02145b02448a805e12a51350bda58aaa544084b42162b7f3bb1d88220ad8a2962ab6db9608a8cd4d0340ba6da3e481dabe970060002228112a524588d812c14211c4d63550004b40204d2852d4684b28522581259ae8d07bfe7e63135557f6a9a058135534005b0944248a5059c234454c77e900140211) (W 0)) (W 0)) (B (W 0x6c7f9fef0e9188222297ca6e02b104c54274495004b044505b12c412d44225dbf6752142458a2a5201416c815024debd6443244a3e6d1340170a3de4f3f9f90005b4db026488201622412c6d8844e9211265b2df37144448ba4d50a4885a52d4526dba379928995fa096bfdf818262634b4004d8026cf985c849cee7f39d8242244afee268e7ef1dda6f13448006d3447442a1f53ea22052006c4bb7060ad89670d3bb371189862813020421d12162212ab204b12c4184481050b45bd22e890862598862090a5a2088a5c336549b0045b4b8b385de0dc442415bda9628120140b1dbda121004b12c100b456b52be779b802564b2f9664b955001a86a5b7720360204698a22320b44243aa5034b14142968dbf9fd3b110922e50662dd7c3e1f02882d5b300d44c55204624bc04271bb4eb0744fa2d2717abee37c437427a25802c512406c4b2a820a05b0545204cbdaf98622ca7a20dffc92888a4404b12d018b9bbf4314c3efef10116128e6bba622df9d0228d6058048e84048fae2ee040d3bdf9d888a04b08548d9fc1d82a86b8a9eefee9aa8a8a2286a6b2a9a44446e6d17a2d816031035edee5d220aa82d0b913c4929994e41b52c2611d9a19a4e04b12d10881009d8d21029c2252112b1b48722c4424488f47c2760ebfcf4f9fc0284e844515144416c0b248a000b416e59db100112a432442a6021224deed2bd814424) (W 0))))) (B (B (B (B (B (W 0x220544dbd25e9a08001622f5bb05881069a05d881049502db5ed1441896529aa595255ef4dec1004ac8f62be0b50b1d09682588880a5acde896af7b4bda52288758bbb3745395412cfefb64b08625b12a50411812a02c03636d280b719aaa8d8ba4b1482a85802a26de950914cb0512a0244ca06968844a808b1016cc92da15849f702b10da00891a62888625b8a80b62c09882d2988a08a6adb160248dd022d6e03b044a48aa21658f86e9b2860c97ba9a83710eac6de1d2a26eadd7b2a8a44820d8a492196805888d49c7ca282b65074a27a7e6fdd0b851a79775300517589a02c796fb7d98922705b8216ea268a77ea0e14d4923adbbfef815004964c03d496508dbdf381d85802b6c44d00244a58127d490d5a4f03294aa2470b51ee7d7b7b82585219485191068ac51bf704620982d89600e8d892201294a509a26c8970bb019688805b6a539eefdd09280b0542a46c20110900d1e996e4a0a6bb2152846b1b0a2282ad776f2ba57522a2920d45a876f7fb50642212f9f9f38128722ca42182dbcf270aa008a0edd64b9420ca02e19676426c1400e48bdd4e01406a29dd252a36d0e2e6134586c829f70e450522932851e404bb278af81d2050acbbb8df7f9f20125114b52d51b424dc26eab601305d20cae444d0168058a7aaf775df3bf410d442f65d2051b9f9f77c0a2a081044b1a5b253540445b1858088252241b1) (W 0)) (W 0xf2fb546ca9c8895093cf4f11606cd3b08900ec5e7af3cfbff74020168ac02544df04394d91dc0e1101b00b1105dddd0de59e87e2efd83b4581bd89729b32c012b1854834949a909b92f2b8efef7b8850a48aaa34544b88def7fd7e3f41505848144540b11405b166818a252822d8b6a5209a04b144a8cc37c5ef432cbfdf4d55db04458a60591a2a521124bb244526c49a4c8cc94907a8d896880220962545692fc406a482a654dbe900c5162896e6bb4b50b21bb28d87aeef7dd9b650546d2c1541918800a1481720b6484100ddb684a0da16bcb4a98aa2709dd8ed268aa8d81241b12c2116a02c45da85a2582ad28662dda6a1a8480541c5b2a5a1221551a4a02828807cb76d690a8a252a204285a2f35d2cd5b62505542c11b48428c2b75f6cd314146d4b51d09628d3b7298840f28bb74d3714892a5205542cb52da90aa8ba2488885cb7252a17a26e859b9e2aaa22a86529b74004d92e111532b8e5db0dd88dc33a44552074293fa9eef39da822d4628b0481f96d813ebc24a0da94c9f17ca06a6c3edf53454510bda5c85bd80875c387cff7bec4ae2702a8e89625db8520e410442cdb42a422886529801451544bcfd28558828044446b9a2a2a5254442ae25e222af40d415077ed4e5190a058165204441b4bc2f17689080860812d6083da4225dd26104bb0842ddd0d245a6972f27dba2e0150b1b13510c55e4a797e)) (B (B (W 0xa0911e6081446bc342840ebdf71495eef8fffdfd40441104a0508a00d154141048a0a4d0ddeb006c8608944bed068a6d21024040cbb26549b4e152d9f3fb00842201d7eefdf7002428949060894a486aa407025124aa02600bcda71ba0da854209112215d452dd71daf71445082ccd09d62e1f88bde9f30344688844aa7687a82d457828fb38a14311e70fb9cf3ffffcf9182010d196dc93c0fcf97b7e820a00087407a822d7edfb06600b242281a02c4d30de75dce73bc5fe1d22d6eefb0720b02e002448070209904b0d4491a1648048c510dfcfef4dc4d2fb814a405b88b6a43a148568272291bbcf7f7efed0a0a80a1001620b4577c8bd503450cbef1d2000229020963601a40c941441b485a47b8a88624b1489c24b138597947777afdd535029002036bd40f7cd677fa06d0b55ac172a2851795b4135ac37b9870a28ba6d006cdd4e40c291efa519f84e518d778a8a14090482624b4183ee6f3d7ffecffff7bf7fe25340602b2aaa5a9aa2604b001a62030845482a4914a777009a822a21a8b6448d216275ef8948111593ddf78908b66cc904ba374459804491100b01451da8ea1044f876029e9004a22a0d48d23e60ca0f1089f4fdfe818a0524e5131f2091ceef3f4318f0fd50fbc90349fea1f8ffffff9e2045500840a174ee2fc9ef890854b510b1ee6dbcef9f1faa5484a880aa4697792f8103886d8980d81622) (W 0)) (W 0))) (B (B (B (W 0x9a82522685b0244a20d41a46822c242e9ee9e00125da2628b4a40904ea9ef3701422001688025c01260a1d6de37a03620c0c21a08d55075be2fa60808900e244a3b9f0ff1dbf70f44aa6802b6d442e6bb89229108806d0b15816aa16d03440c118046b1d02842094211906dbba9306d6814eb1d8a62011390286aa9a870dda9922082884494d725b829eea14aea3eb6f39d082a5ba22501b1d03ad0fab87ba0aa5244aa258a6061a93bb677b089882dcb70bfef3dd05822425049402e894e00e9420520009e202724a4fb4da8240889802dc412b02544489b8222903b3db4fe032c05b1f40720db0f042a95313fbf87241f3a10217a44b0d825c016efa111eefb402068fff3ef1310019a1b4ba0d681a022554e505004e66f0b514b3644b575530440dbb6a5a828a85b2a0aead64345220a2228765b12de6e298048a417089114b9bf6f6081768722041160811262c9b44d05118aee34052e50ca22df14502f54493e11f9bb4301242054cd708fe1f3f3fb4415b8601b8a5a3bbfcf278a5003a18844d4928a9248261f684994440f44144b005b2090408aa45344d2f99e00b6d8048474878a54ba7df8fb1315a1229fbf4f40095488606bdb000bc4422c416c24372a2136023436546c3e410ba5a1b5e1eff7f90dc410a1001abed8a1f51445a7ea0eb48d107ac807a248b6890810cb42c986da8950f37c26953bfffefbfc1f) (W 0)) (W 0)) (B (W 0x414b506ea7c8ef84201af28d9b60b1e7172800b4010824451192a814298a242041591a8082f2b7de66422cc412622196248a855a122241c542c54215a98202620ba4899adef369278aaa04b59b4404b1254520441192f204b1106a4994392cbf7c7e0991ebedd9f71e00424f1104d516089682967501201449053d10294cb2b760520d08f7fbef1fa09a20904424c4124b085aec92228844dd85880542416ea94d4008a178d709dab7547ec8de43b00434ba5e6e43d57ca042410091689ca8ba3b5491204204276d2812d112b54dd1d61311e7dfef44f1f7bf0fc53ac4968020dbb6c3b7e7e7fb7e280a4a4b2245b414b95402907bf17e7e7e82252222446c6d21280042a4c6bb0b540216c73b40b075b1f9de84a8db8fd8e79fbfb70404a240d16e82aa048900458a5812b111c4d6102debdd81149da074dab712ec9e0288d84582a0d816288844e9f6f297042c509904651222b6408aa0000bc5f6bd056249045bb729286be7370036dff3dd014804b125150150db02b0d025e14ba617806a5bb74b229624a02d0915785d608902ed5040b08568f7f9db7cf8f92920802a977c9744a9917ddf1b00c8a10140c014018a444f1184b71410cb02ac1bec6d12088a625ba2a8a56a8228480d4551250af3e3f9dedb9de453019802082052a408c4462012512c14a0660b44a92101b110a1741b3a7fbb09f22d106bb289d6dd0d10) (W 0)))) (B (B (B (B (W 0x2e9088848a5549f8f9368988dda2b60485e826626d0f044124606b228ac44cbb6e0b4401a148a2deed1226a2d3f9fd3d01a840b4856a20994f7f7e7f1d884404140b912865dbb56da81622429140a84851b4b4dd937a8aa010d552b61768850625a40aa862830440b1051241b12562698885582a8085a22020b62d0391d7744b010b01b1ada84c2a90aa92efbd5045d552519159a7be0365815842757aefe45384a2965091225a52104d74dc3d1114dd7a9f800ae3bd343d142080d8b6252045406c4bc0b2c002815880c06d59da400462294b9a02b68440ef3614e1c61245a22d6d3b05b540e55bba3d05c4022142699b4028882d1636aadd408810692096444045004bd42edb9680aa124068b6d126a1420444a5db968825a05828e2e697002d14c446b004295aaab55d20908e68491555ba3b1420f6dd28aa4426729720166221d240d5f990f7a9797f82dd4311b02cb0c042bbe97b0242a4c9e7131451b3a50228962096a852b6bb40371111099636110996767b078a6d10bf0e5182521bec5d3e7fbf0fb10442415514c442446e891cc9f92568bd0d11a25a2ae2ee7408a0b285cada5ba252f47e609d0f04924844521011b0ad4b8880944d44c004c5ba3710808548943651ecf9ee80f1248a442c44883525100a4434096221526912c412d45a122822112645d07152ed049209adfb3ef1f90f450875229e7ffe3e0445) (W 0)) (W 0x5120d7ed0215015888401120d60d751b3bc456db06605902b66eb75da2481020b64469ec268900b65084484bdb04c542b0c490c77b03b10484223555042214bb09a0b6c59edf27a29622f91e886adf81882dbd07888548444b1b608108ee21dd1ba203251281102182b6aded4003c0b240b144756d2abfdf037445282adea53d14d0deed7d08625b2288364748bb0562b77809c00201a8d8966a1b60014209104b104b14db042cc436df3650b185720d140b552c248a44d492008920c2ba8448a607600b8448f24e80106913b4509aef00ac03a148ef006c897b9f20b6481135091401214d45b15034a67cd8f2f91e8825c27a4331ee09ca27449077b0534e3ffff90010dbb65054b7501041c5966822da3a51155500f9bd750381886d493e1fca039180254482a50958fa1208f4910051dd0950771ab2b2663f1f2a88042c81909074cfcf7f6f8082d8d8b25400402fd9742f2962c944442480a5634b0058422cb40da95062bddc3d647b221241d46e021ee7ef40c53642544bbd13c4daf3f710d412656b04d416caba0372125eef26502c892220b60562216297a7ef3d45418448947689ce87c8b43f1f20c09240616b4827eceebdef3d4480851440a5862250bf812d632842749bdfef01b69e4f04b1105beb4d14412511b4b544847d0bd98628620b2c513e892096709d4f44b0adf97d3021827bcfdfcf2702585244b9a5)) (B (B (W 0xfcde03d5ba53100b45ea764fa67cdf27221021540b24d8527d7ee787802224db2e5b7e8804040985442489480f4012d106acdd81888448a2888d25122088442468a44d100120b692b7a568d32d0536892ab4ee447c2f00041207028d281090b744bb5002a875977277a8a0a56d8126e7ef35c01a2ae00d2544223fb9bffe7b0016a236e6ddbe0f6c10446162f796c027eff3f32700922208e98940a14488846276680e8422441a4827806523458aa28a5a889481a20dc4d21d8aa5065240eaa689488462810a411962eda6b8e513056ba0039d7a9f58f313cebfcf87484174095c13604b0435ee25821a778a6f2892f3f3bd3bc092c8406052df004b2aaaf4046dfbfb10512c1114dbb22c413440d402b0a50958361320120085dd021036401808154b507aef5010b92d01b10e7627283ad8bd1391a8a52082a0d8b64404c0124dc4a4bc77ef065822b0d4bbf7e37d3e3f1ff23d016581044184163b0d71bb34408462c92142b154f53d412c509634c4f23ddf0d84820854490084d04d40446089440f0412482081120a4588444f8a0858da627e4b71319fef815822a8685b205491004b81054aeb4d51d4d29dc0c3f7de9d2062819228098282dd0eb4f5de5d82680bc4022dd44ed4dd7c025896082c104b437460090d62ed7ca2ee099180a2b22d810a52109d3a05d1a9f75004ecfcfc800180d09072272065968094090458) (W 0)) (W 0))) (B (B (B (W 0xfeeb7fdf10115180d9d22d01cdef5fece67b0896a4c036453dbfe7030024a2878a20881415211251492a82589222ca126b826209b1405e122d25fb44a4884a4a69f243844845550a6223506c490220f484c84009085c6c774b882a028a2d10d5962aca841a77375000c5d62d14b7f94eb5008134c112a5f97c1708006f8b6d6b2f890820ba6d24101a288220285fd7e4268282e8b56b28aac5dd970405145b600be86e292aba1058882016888508244adb260a086920244541d57a4f11412cd16dded35d97dc9404911c4f9b4f4414109228e9a9441bd5c2daebbff712a0620b14cb467c62bb4b491536d424c44214054041daa55b28da521514503f0bad4d986e09d6c096ca7a0fd1f3a9a08fbc94fb2e500104b1654b619aa8801071df5ddc713ec042bb132ac112dfbbdf5001d4bac38bbd0d7df82621529150452816aa4840a84803255142ed8ebdbd912400508829d2104420a2752d406bdb25d0a001952820605937525045a296bf0db02d779389c2a1d8a2b6402089925f7e603ddf4b8a464529828a0011d4b6ad58aaaab0699700d852d44204c49620162244a5dbb61b895ac69d50a488961485e8b843ae5e220254f88d4d50b5f910c944e7f77c82d6f64e548144a584909dc23b9efffb4d4f454415fcb601046d812aaa6a4939015044a5130045e0b6a58aa2b56b13a0a222226a81d2067001a22d33dddedd9602) (W 0)) (W 0)) (B (W 0x5c52dee7f321f20188b0e41061c97b8186580220ec7afe3e442896088a2a0bc4562a806d21aa6dbd14552354a428ca25c162a096d61b5820bd009422c4d24ee100e3cfe743f28105121411d1d6f39d0820b654e41bc2f9fdc00201aaee9d082a5291effef2048158883405110855a44d88000ba4286def3f11fffbbf1f8810700014d00b4502104407082240d4daa91199021662f9bd3740d040105a8a77b787e87ebfff3e1114506c6b8aa05822c1afa177138a82b6b6852a421044770bc442b82ed56eaa7df2f73d10aa4888628900da5baa0a806e1b4440554be56e09608944b95d8214bf9d6eea768a0a8a6521167bc909d5d2fc4404b550ad0948542202052ae80205a9a0a09825136201882d104bd476898888da12d592db1444ea36b050741d8a94133fdf7b204a0c6c50545bcb5f82588a501415132e51edfe9d0262178835105b0f24aa12639a0044b201168a40cefb36def9f309a8a8b12d1104767e8708a8cc92a2f4fc7c4f40b50dbbd79e0896cf278f1bd044d4f3f313851a410a2296c2cce77702725b229682f2db3c00258562337ffee74f14c07adb80468402764d3dfffe13010148798810c4f6fbfadfe7430b082245bb848068db92800a45a0620b45606dc0d7dd5d28512812d00295dc2f114b10a1926d826aed85b22cb0b59deade5211516dbd50d0789b408402104ba620096a124194f4ed2d6ce67b) (W 0))))))) (B (B (B (B (B (B (B (W 0xa8ee0014db582200b1b54b524505d0d217a26d0d44848a3510488ac8a537b1e4f39fef445444fcb610116d896a9bc066878a40506b527a70d7cf7780c884134cb613b8f50e8448a2886a010a48d0d266598a40b1b51e28a0b7b01158220842b1443a4105a98a486049b00e040ab125d244f7fcbfef818a87ef50d1032c3a80a56853fd7f7f7eef0f50042cb0400d753bd4eebd98884422d1f2f3e7f77d22228a6d0b24a862690882dab22528967c43344500c4b62d50092a42b1c0a5a194ef345004dd16a2ca82f9066f078a88002a448a6f0244b60d2ec94eab89ef7da8a89aa886ce4f444887f47e3f40100808914042694f2e10222112225a4fb929627f7c9f4fdf0364808508a158280050d6b9a1559b8a2a31fb00b01860811ac47ade89a8d64e2aaa85e5cf4f004197a0d6b2c5ef219680858dbf9fdfdffff09f3f1fa212416457db4045aa324551b5e67b094854599c3644481315a03642a44e7aa103dac6096cadf33b1151b525f3bd442c41b12cb0c0120809cc12a529773d14855bc26d2720b6106c016769539086e40edf1d582a03b1357d27aa30763ebf4f85eb3fff041130497607d20445dbfb3d1191885040ebb6505017dba9886e5a0515b15481addef9295a05b1b5df0f11d87ec04010db1600b6444402d816db2db4d9006ca1022d1582d6de6908684bc19636810a08b901422444480249041e85d64485) (W 0)) (W 0x910228b68502a26d5b8a5a4b10cb92296fbe1bf2f37ca72060db46485151112def436c540174a05828525459da9ebfcf772f298200686c5b8a26a891208a255877aba1aabd7a27348810a8c525541128a2a5b65b288826ef05aa6cac3c2a2fc96f3b9f8220b62d44cfdf5350109ddf4da7a2006a21aa04c5124450118a1445be25c112c1bac9ddddb60054500d8448bbcb162096a062092290a0a5ed4d106c591c8ae3f1fcde2c05c5d6a6228090e63704c1426dbf042c10d240480321cd6f6f77bb04918a828820bab54b97208a2222dcb62dc22e11114174db52d0086cb60b54a4e87677090860a98ddad6008b177729ef2e042c90c0250d8484a413c442319adf1bef0311052cde3511c482eb8558bebb40a058128a248075a136797e5f7e372188144590fcb6451b02c8b744b0d594bd37040541b12cdb960a2a412cc4f2ed3505442c908a2a010b25ed7cdbee097ba772ba132842b1262852912e00b12da94a4c22685b6a3a40a16c4b00b4d4050211620dae0922b421da81480010bbe4e7f72e542c05445542b50b11924df9ee0588082c400301685b2a81c8db4d400505c52cd94409142d40724be466bf27880596a5f98e772aa02d40bb2a412c546ca8963fbf3b144202a8205000db924c2a08b6b84b15000e10b1c016442fa5ba038596a5a202880b25ff7c683d1fa2939bcaf71743140b450190a05822da12b14d)) (B (B (W 0xfebd7760a9f6008914115b02dab69ffffc035145444144a9059ac9be4cf624721354b4dd44402d100dd16da23211e5babb50eb408825a2b610a9d27dfefdc9f9f78120964cd016620196080a6da154634f8aca0d8548ddcdefd78922144b4310b176dca922000c9e1b6081658102d83af9fdf92644742411b16e42218a14816059aa12ca950ec57a0ac2a56c02868880020596406c5dc840220089e4547b22122545254151dbf6fbfc444b228a584a2012cdeff7eb7f7ee8e3fb0080c76c4d29196081b2b4fff3b34f45f6ef4f100b912d04b1240555b1516543554d021144b16d54408874248850a392a29ade13b0ce6f69028a6d737752502c8962a9c812a08809a84845b440456f512f21363ab0110aa88ab62c5554d804ec9688442211e9bded5211450921d7ddbba1d880085f628735d1ebffbe535155c05ff74e2a028aa58a220a22368810e9050281b481128ab6910075a8a7686befdd5b0088650b05d1adbb698a0882625d68502217d2be7529a822a2a26e0b6e14be5b12012dde64432dd16d53ec0d412d10b4ad97dcde6d8a28a028d0063620adddfbb66eaaa800a858b68017b729686b6db077be5341104d962a882212d5f62c0962fb4e97ae6ca808802d44a8822002294a8a42b4d3bd8508620bb0400ada96a6a0b68508197bdf2182a9def7eede25aa36d40622412d0116cabee777b710a10a80d86e8108c4) (W 0)) (W 0))) (B (B (B (W 0x3b1062a180f2026b2f89aa8428008216dbdb42db2d558896b207709676b9878a1044740116c859cc374484ca9a88108212116953dea1b0a67a8860ed8150d293f938bf874884824b4b28d09b3fbfdff7a502a8d802d552ddbe00cb274aa9a800f0f3baf0a937df0365a105dae8f7f97c0aa210105b6c8a8208f0b6b604b5854e50a940348158887512b0dea7a78840a2925a49a592c93725e67f9f0822a8c59680eac5961c28121220b04e221221d613e87d7a8a48fb878058134459f3bfdf29e8ee034000884f840044e41e803411c012eddc2988ba044bb09086b928008268a84faa5374fffb0ff1f9039168980e6d3e945227a04211952da58a5c0a28481492778718f3f7eb1ed387cf4f405322c00445eccc124b34205c62f8bd440b2d51a9427aa7beefeff9f7fffb9f282a965424a2161a01489114717a9760df5367212002962e1009806d119bd0a98a88d8f3172a004ad9b32d5b82000b910696048952532758b2bdbf1e8ad49b845200c4b2109b0282ba055822d604b51077cf77a77a2fd496041105da02299cde1311b4140d9148882d4a7a7e07c81fad37743e4550092a966d09a28408624941b5ad030b04144bb1a61c28b61440aca396dc41d1d7242a5211b14578bf2d15414b30e5361100e1b254d96dd500dbea0ec0020960360d04324efb0891a8b8bb8e77ef29025a97a5a720aa024ab7956e0922d25403) (W 0)) (W 0xa80205d5b84d0a22282842242a890ab5a63b09683e11ebed6d8910bb4d6e7b826531dfdd040b514f923b145310a968698a4a5928168a2082882d54acb726448a882241eb5e3a1f60090ab493dfc97d9f2230513537f9f7ee50118a75ef3d45453480620bb1395210b100b02d50b124208a04425144545920167262f7b26d818865a92522140980740b7f7ec0c23a29a80405a85a9668d750897081d87ef17c0788255c13402c5e8a9262dfa1404b108168dcb1dd6caaf3df27f2bb3b41a52aa28aad9b740324224d5145082aca2c90488a02254521d2ec6d52d90fb1de7b17320d40458aa8b274d90810b16ca98058962a085a42d19b25545104051122b6592a2802a337d1a54b144bcb2551846aa1a697ee1401118a10006c630b514b690311d0b6a5b11b0824448258126c095ada7bcc6fba01b7502c9f2ec4b68448f44ed04289a82d41d1e6f77b88a5f7c0122d29498ef77b8a2a96a28a144402961451b1a44d41500404b1ad6ccbb62c44a858089650e3764905d06c89dc920aa89aa550f506a25b54d9a6d3a620882d15549162a9740d416ca92812d1ba44b42d5d2a88625b28882528f8516d63a55baa80a2d4b6d1ea166ad325220a205299bab7256023001261122d348288d86e038aa24d9f440b8d20ca6ec3f00935f7bf2f519b006ab3a5440450b3b086622544dfe7df50d13696520a103b9fffa1f8df9d8012be)) (B (B (W 0x4111510ab76c0d851252044420a4a19d2ea128162296000412412c4587488025281249513109e3f6c0b2ff3ebf847502d812144400e52d51bb6c2c211248444420b5432c2551256aff6e201048a408109a9e9744becff7b8633e14154511145b20452da9a2f2d2a7bb50f46e2920d63541408aa0be748b97d40958160a08b1104d8785c6fb4e60dc3bdf1340204844c0124d80054281a84ddb431065a14044b22112e17ac2e57b9b04acac747a2202ca026b205182aa4d43b1f31df77d2252148a8da4227ce7f31305a18a24a26229ef020e825822d144a25374bba5f536140111584804960f910869074224c112488f278e27e6f3df03b02c01ba5144b1b777c800218a206281404291209784289694249010c9e4b8ef03812408164ab354544922169610f3143dee81da909f4f04d5b579ec49d02f3dbf8708d80221a1a1d33b81a8d6fdfb14110220b6140541406c1b5091b2db0b91bde4bde3edb6908a545401c4449108d8962016582055a4212aa1a85254d56da2129954542bd3436488c03bdf21f2047d7eef0309964449a33589dff70444a209686c09d6e6430442a481462800b4ad1b80b63554ef3640e4042227ca93e23be07a7f1f086987dc8728aa6d29a226eade10dd9e4f10710880b604dad24b6d08c87da0f2f3edd2fcb40f910048032948411a8a4a8254104bc512c05244d9d640532c4c727e5f6aaaa8ec) (W 0)) (W 0)))) (B (B (B (B (W 0x146827a9820891e6bba7a01292fa3e7588851a2162a108c536b4100122166259031b116d59286a4be549ddc9f313d412e990bfef54391f8a8ddaf32120b62ded50a5a648f605a062a92982480105751b4b51cd6fbfdf07a018489010aa4435d91e584c443a4454860875b2f281acef074a62fef5fff99f2896822236104228dfbfdfdf7faa480f5400a1a8ce2ea128825abb001491b0c9a789d6a16d49408362db5206a8a20a68efd842910822d166775f4827dd544b6d9def9d0a80a515a9a2f90516a258a2c6464b8aedf6f7815fff4ffc40a4a09c801e2094c4f987fafefffb9f8844442c1150952ddb1a60a1480551b16ddb4051b5914455914002d842442da94b4184e8a4a08048512d5db624c4121545652136826e9271da2540b154115304c92e4b5414406c29a04ab269aacbf2016889a22f607eba9b444bf226c402b0ce25aa02adf72e514d825842c096ad290aa03c50d06bdccf3741b4930940202142d2f9fca4081191207a4944a47c9cf24d7693d7c9be9f0c7f7f8044882828ef660188428a141441b4d4a8a0d8f3dd2ed9a50720b6d03d1400a103a20824886549c4429aee2d91b706621b4444229222917643844820449adf3a518abeeffd4da10662ebfcd4efafff2102c516a80a45484541845d3b49408062d154e9522a3d14d0b6d81d8822dcb6b1442c550022449a8aa028b6444554db52540405105b) (W 0)) (W 0x5110dd005b28444f7c3e9f72bed3162f4488aa89f0e9fef7f99038df9b8202451465bb25c82d0d0544dd12ad29a2024bd05ea2e0d76d20222add0b657b0222964e399fbf4f10c416581288250962492096aa0cb1412ce5b64024802d0d556c04b140aa223226be4b4215c18d062c85f81d80468fe7d3a124bc25506fd24315a9723b014b2094a225a1508b1091ef242a314e4f2e5089080db40328c0424bda7ebefb9ea02a4bec773e11c44291606943a400b6960450d2447b0142bea192def1dec986620397df1311086c13b036046c8114096f50dcef7b80eaeefb0301891008c525244087ef9ea8f4bf9e2811f90462a1088a6d1b05244a2881ba7bbe815024114b20b62694fc7ea0e527a8004bb7fcf3bffe1384226582580a0012b191264d8a0008696ab6854810d204a18486dd0916d2f49ea81440b12e41b46d09da752f01c41222c1d2bd5908d8b60802b62d412cde091612b20eedfc04b52e546d8c27dfef1d4800456f42c9f7008958d2040891403a14b5756df2134894a64e3c1f20a41b782762a12052402c440012c4d26d006dac4b43659da0a209154d6e5214b06e7ef740bb14c042242042a45d4b03547e49a2f1bb97508c3df9cfff402c440a022acb96000b043c36d240ca4652d174778a80d89666970062d902a1928a52a603c51280b066493639890a45a5caad01f01a6a721f8a20d43e05e57e3f81d0)) (B (B (W 0xb8d0062a1bb2103d114b4be3fb0540224d81a08690042033501ca671f8814d4b62c689d28dddaf550eff7102c0b4410eb541e410b25034005c4bfbff7fd0960032ad540b8d7f554dfdf3f45090eb538863f8160dda890ae0279008008088004004a30f9240202026122720a2eef27c094f2094b44e4e410ddf7251111550f9fa5063eff7feadf870062289150dc03b1514f542048fc217afe1465a07afc43fb004010a93b0491484aa708d70e1488daf5fd077022841221814012488220964c44949a00b92c15d7878082442dc1e621babfffdfff13c096c0112310022816ca06e543046c8962bb9480409044e5294c7e874844c01697a59b4a410492da1e4a1429a2baa4a804a0b285d61490082044022c4404e1b681124894b8efa6a88ff91031091608886e4b44115ad2d43618bbd54304a806130800b5a4c3ef075ff6f77c723e14f2e3f90f111a9fc88432de50aae898fcebff7e0242497b7e285f8280771d28a09adf5fff9f00d654d5f23fffcfcf074ab1105b1044a28f0001532401b5ed3e0168a808b19122884415e94250155b20aad8928a2080765ba2dc92882088ba75db04b64d9b2012942d96341514115e96655b524505d4050adaf5654b05444b209fef50c89d2208818085588875a8754f81edcfdf4b450660e353fced5d709bb63b4505416ca9a008946dc1972e54a428a26e49446ea9a4dd14406c0b45) (W 0)) (W 0))) (B (B (B (W 0x699b0852fcf92605b4d89b9f808d0080d8b66d89702445d412a681105502b534040458201048db40a248288ebd3b5553258a4002a2ba9076df01d8468b3bd5beef2188350444b487baeffdc1c600dd04b1f45400b96debde1f30408a96a652a91211129d000458ef9b7b9f4f6202500114013612ac49a5bb852282b66da168afa1405b886ce703904874206e889098eff93d0114dbb625106c21b9c1f458aa068832010100287da811825822686b5f028a2d11145b8a88353f15a0d8d6f900248890d121524214b0adb13b5089cd2788d8e64384144195ad6d25e142058a05426af3c9f9501508b4e5e3f910bf4f94d8f9fd7e800080d812416c294fd57768c42ef0ed214f5479727f00b644406c4b44116d3515b56e0a608125446c9bccf7a6a88a6a139fbefb4f14e50db0106c0148749146c4bd7b5d4f7fff8758a0019050401291a882ba5b92282a428488806d0b2c10089106321054770c447dbf3b2116221429aa34de21e29d4e50d496a0f576131008a4cd0600db4284828d8dddc3f74e2a083cfc36351d8a0010db12046c2112b484a8b444a52677370d046c0b110a44bd616da042d4becd07ccbe37502c811e1ccf7727c24b131048c08580c04d19dc949f80b029839bf6f7a1fa3df1f99ec28d04a40b110fdf7b2788101114f577022242de71ff104bfbef0326ed77a04aa80201a24b044bf47a7a3e7f9fa0c092) (W 0)) (W 0)) (B (W 0x22298a84082a6b800500624be5de8522f242adfbba37406888502c692202450ad3d410e9dc0e148125280514dbca124811112255d1042102b02d6d8a8a04448a2896a0f805be6d2f15551a20c19230c6bd1708b6e06edb44eda14844c0b66d449da4a23c09c4124110db165a026c215a9bdcdd54aa24088aad211214c24b97502c454409eed36d2962f9fb07622102248a6d88e69bef107548eff9fb9b0648112c2cd4b73d10d0b6543ac6044485aad63d3f7fa94404c1b66c21d6f9448081f29610219282d812082445144b82c5a5d84087ba3b60c834f9408ac4521b8af27a3c9f9fa83cc0121f6289961e58a0343f7ff3fb1e584acae60309020828eb10101255309fdf0005084b174a41912e01150962abc51288b8d47bdfd8a9780c904877fef73b1029be03aa14aeef13110b2d2500204307b0f33f9f4c043e062228681385307fffefffbefe0340c0408493882201aa1011624df7a902582896250410db9604102988749702620bb04491a0588a284b9b882a1622114b52d05aa8a5e97603c49688a0d8961405516c59a2484150b625144b5049a64b6062430962811495fcee6d3a41b1848222bc755baa800042da2ef60615d4eb5031bf692a5a30366d9dee0e844801b1758804b1108958d23605145b826249285211414bee9284580212952e0189aa3454240a700b350111a225b75902aa48de27f6bedb54c0e22d) (W 0))))) (B (B (B (B (B (W 0x406c236d97204488b4bb980a8854429dcfaf7703040269df9a1010428448ca0196c0026d12238996ca27285822dada9d387fdf1709886b3780461cc90ec51c8a79dc7b07120069228040524e406c09a08d2da14860bfa77e27018184480a2281084186160aa22d14c5422cc54db110d4deeeeef989bd8720430b14c442e42dbde5137b0a88de3f1fa089da7eaafc3d546ca3ece0fd4085826c22120d0444483bd9bd135159f689284b7e629fd8efdf6f22604bd012b26f20429489729b0012b4cd757d1f80228488588abc7d0a108262099690ee102192724f1011902812110839e4e90d94404988042d4d046c4bc016aa39db44b4446d3a108a4dd29f1f2201943621492cd1f5fd13115882588258badfbf3f441122422c84584f106809535151e0527e60ed095354042ee527f329793c45cee7dff77ca84450a9da5084608100ba6d4b9543a1a825a8f53621d84250918a2a89dcde1348548984a5d884687b004224517aef89a2800004f24fd4bfdf0f84643fc98720d69efffdfc12054b94082c5445a8224d0a4810546c0b111162a12ce942045475cb52d016a86a6c72b72120ef96a2da0e6c5028524554026c4bd43781886dba976a01bc2505b6ef3b55f41094c64d7d7b20a8d842c412918a2ad25401b1b5549a8adddd0d512c555114a12297ba281d8a05d89600b110a1d850c6bb7bca0db04e8288f9ded3ef7b8712) (W 0)) (W 0x9b4ab2db9e20524440b18468a96db7042a40881434d29d204528446c21d2935451a5032403a148216cbb8916aa64424a14ee1385fb7dbe8732f23dbf10d4c6b2a5a8502c4082629dcf27223f1011db422c44880404699a08b62588058a85489b7cf6e77b284aa2549058a2930a122dd129807d934491a2812082ae49377842016d0bb4045a3a15910810a262b397a012b4134188622168ddcaf664226a8bbd778a880f9f44402c51425bb60b01dd6d14112d5195bf2605d5120435b6456bd3a2ffd7266ffe6e40a200a8d8b60622155d8200dbd8cf1f48141155b70608b650dbe5cfbfefd23600c4b60841104544f65eba8d341062290a52d68448c4120a16a04aa409ca9029886d14091a7b9f2252f99e0fc012091533bef3f9f30b04b16ca9a06d2920048ad6c09fcf0742a8b090630f11b16ba052834ac9fef9fc6ece7702688a62491481624b8228b605081509a4228004b1a45b88058890a68a90ee92800ab92d10249626482c8922dff97488806d1b9082089184a2edf734b039052ca42f51820aaa4b14a10a28e6543dd4f3f7ae743ee9ebbf2f440258606bd209a8ac89090484282882e22f092a1620162210d2367cb713140bb154271021d61d02b6244a723e50517ea8bfcfcf872211010b84b41b3f44a20994adff4e412c010b84b409582051dafdbe5d88858a402a7aa72988587a21f2dddbdd2e41b144c442a8)) (B (B (W 0x448a58da268022d02112b0244124454499104b40b10444bb2c2182ba2d15511011455d77a912144b80b6d04d643e9f72fe5ddbe9251545d492e443a42280880258dc6d2302b666dbb62451910aa26d4954b55400844140764b971eaa9fbf443ff19b74a848144b002c01b12db47f09528988cd402081164a45d17b533bdffd364024a825512dd5f4f5109462a9f5a5e8fb76491150b56d0904b185588a802551f7ad6da25a1a80a005a8582096b53be5696302625bea9d54442e4150b57593be4f41508108efbd4035f9fd8996dfbf4d044288daf70d94f377a84084f7fcfdfe1e888a10446d5b880dd32ea5ea014209453ab850f7e73f4511a00860a158b6448488858296ac2162898270cb52016d6c84962802dad61793aac26d77b78104112120b6a57add0299828a024899aab70522ea9610bde95e8028281284c6d210893405416c0b45a2248120105b0cb4f650021105950e84d853f9907ddff77bf0eca190f750767e8050a4090ab054886ec13629a23680d8888522a058a2712f140b955f9b520354c4420525dd524459197d4d10c45020b60424585204d125d13b4480d862ea4e4451a51a28b6d4444bedff04abffef53002c90a058a23455dc7bd942c01222968810099650099f74db0d22104b0021905e6081b909110b844002d4d288bd07122189201a2a762f06f2ef2196f6e70381b2357cef812522e55e60a6) (W 0)) (W 0))) (B (B (B (W 0xca1411512c34886a8114549122880841b010a9a000a40fde9d126d1f4877b7355404368aa2c82d1091dbf7422c4451f42dbf041b8922e57b6a7edb0015d245055496a8402c45487b7f5b600908d61111c296df0b04582a22112d29dcfe6e5315c40650db1660dd968aa2168a25d816a2b78916e30e10284bf2fbbe0fb155fb10a128968a820891c8b44b45415d1244022a5dea36440cd93bade96e8085a2598a1220cc76f39da80822442a6d635f4a6dc3f7a50a520e74101df7f77bfe09e8f1affffa9f200889164951416d05b6d43bdf4491226ae968fe9fff09824e42b504882d5b7eef802912894445155b2a5210848620525104546e4bbac94445aa008a2dd417d31450b16e9b200228b66d4b6e3d5414d496b2257b53506c09882d4b202044ba049122cad234154550b11454945b08d8162fd5b62102b1a5802d11d4d65d4200c4b62d1401da52544b51edce7703c51241449076e912416dbd5394dda138dfbb4b14a180a86adb16a0d84204826221b6596c6f8180d8b61021882d6b2f054082a5d73651c9e743542c04d12d04d185da7c0a02b6c55b28eebd2702f06d8116daa60816282084d2a9f7e6bb37114be9fc0300011ca24aa20200420f1021447a897d020c2c892a8810128512a14941145b12105b928a80b625098d8a00446843895812814420d664878ff39d10e0b62e259d0410db92444104e1bb2514) (W 0)) (W 0)) (B (W 0xb11afb46d4369efa7f20940391100fc163000014220894808c416c9efa12221362a2842ed9200d8b64ec7f77bf6012202014ba24812c50291ea3494109bdb74932220b6253236d9c3f705165a0782d8421140c45edb92b51345ce9f4f208825015251912609206a81962600d7d1d7934444a420963404b02c49000b2c4abb504d60810855b4912e1088055c03b1042c01020911128a2016585a373911bdc3efc4ef03a33ddf401060a1b6ef4d904a6f2024aa4ef51e6029965a22b65028092248c27b43c5f6b74f500201144b503414145bbabb02944023ed9d2814a1d3d31350b17df3f71e0889aa53fbde0d4420e521886d8144144b44b13405450a8874693a0191209684488748104b88056297b413c41222412c09b1504428d28520441a2201b10588e84291285cda6d888458201244402460e996b259ba845820124014886d29f74b1782b6102182b6258888bb1410d092dd4224802d2112b0249028450241422441226ac933414d7a22020b559aa02512d59d9edfdd890848822a6693f9bd40816cbabb00892281405204bf24a14afe3ed5e0d7f9f4de6d128a05220510dbd20522016e69885004aaa2b2054f08624950c5866e03f5dd0d118a5441ed130247d71d8ad09280c2dde6bb3ba1a8588800110d252208d896b6005d9b1010ebd80241db460a8a2d009128bd40244a27aa5209dae2fbee0d50554b1d8808c0) (W 0)))) (B (B (B (B (W 0x43448814697ea1d0d213a20f2a716f124a2458800d204452412d41fe90bfe96581d88613a2db501120447a070240270100d00958222442204501e9fb7d800512548ba5ed10011648512d0d1122611aa2ca1255dadde900818408918402114d9150a44a483b211642a91eca3bfd7e7e0116486daaed3df14d402c010b8150a41d48b02558d37c2041c49600b1a55c42c4f1ee7c209010a14813015b22604ba0585a4324822d216221921d717782ca9aefde53148162690d11221622d926a8acb743241280407630b4deb813607ac99daaf8fb04620bb12611056d4bb054eadd894abd9d40884074db21826d4f800562092c116da154ef4ed0428c7b42e513d1f6e713b450dc49f5d4df87f2fb40282a0904d1257702974c54ef9edaeaf7cffffc81104b005b280910529bcab71d229404967c0910d89a88f4867eef296a01620b04b23b40b63b416da1d6840844d41a5276e3268810df3b40e07b4f9eaffffb0902294324441281401a08a42188445301b1058a2d1f8a14d068d3fbfffe09580862815454699b9f00d22c514020412ca10845d23d51ecbe03d552a4847dcf7e7f7e0052541441b1056adbb60d575fba0f2c118805361b824a105482a07521bcf1de4174627f1f122ce43abfcfe7e70301b06c81b60663e7f32702c8009560290862dbda1dc8d01da8b97b005f5bca9b3f7f8042942142690a62012202ac134505) (W 0)) (W 0x4b010bd1d44b2228964022c40254c2ed02956aaac6f70f24126aa9a0b225a9fcdfe34e41b1542848f710dbe7274544650bb114d06b7a07280d442dbf002c501021450716e77b532550b1859adf9f8a7c3e6070fb1eeff3f7fbf9de4d01115b8208281111c4fab6e048e4422468cbb7dd162aca5b82ba04c1f20b05d06d9f6fbb541441412c5ba2700080642065f7de64bbad81122594a8a481d84811b086ea96004b4dd4a681d802c4b6040a150b3452baa108dfd876535104442282d8d20920d610890400dee26e4b8aa002826d7f5ba0b61411f6a56c7a4324a858a0b608c56ddb8158122112140bb4502002adbd2782624b502c800b55db442c5000ded6c5060ac06d5d0c05d114bfbb43a42d694b8ae9f9f9b621422c11224003ddded8a3e89228968a0d229128a8eb76dc9ba2db1d4a6eef408448a4a8d201b7c016050454421225b4f4fc42b4b910c5b62620944882247a3e1fa82c898190c89fff7d02c89796ca10898190c89fff3e0151df8112a814d900d55219a0dc3bd178e7f7e5f343114a516b3d14f39d0f6cfd7d82584291885a2a6c433179778ad649f9fcfd4e13401114cb1214cb1a2291eeeb9d00d8b2846289a848144b00b46d714b8802da96a48aa29349880d675211000b44c0b64471bb6e890691a0a589ad007415bf90dd0628144ba80a45412cdb3a4082440845587a881049116c29a296a4281251)) (B (B (W 0x12509622daa636f1fd4d2882b6a508dada40a18010897c4360a2f6f9fcf9e70742a0114820dda322976ca70301628105c804e4ad7704f235d929aa8934910e51f9fbf87e9fff1025ca12254a005240cb1248878022a4ea06baee6ea204908a04d24d00a948209d8025684b1101745b25dedebba10050966c00284b0628512694442ca126e2f7bd03502c9928b24b050920a26d8992b77bbe13855b2a0840b185b06e3bdf7b076220404868ea1da09632e5ed94b7f7a6a288ba2d04b9252c340d0150d62ca64e0494ba5f70f38980d617bbcf07a8daed5fff9ffff7436c5100910c918010891262bb4b1a4ae2dd9d804cbdbf89a2da7582582a8808154b810b3676227643b57da8e5273ebfeff313c45214c16f81e881b437b403105b6874214249f6cddfdf0344145b28367282584204b125a86a7177e8de01b60198040469028958430182a49c8862298a8a0abb84b3ee0958a28a0a6e8a106e8d7b4f01246a9b2592a24aedce276871168a408ae67ba0da08080d8414a5773e09a82ca5ee34e5268a808d8d04d104c0962a222211b5b5099af44250221114818d260ada52eaeb26a8698280da86c8b76d08521481940e91e47cece17ba92262017bbf2c147117a878503edf81a510bd042d013976f90ec50215bea9de0742208184220181ba17686b61a9360122515aa748d41e58a25afefbcf1f02da16521021d621422cdf) (W 0)) (W 0))) (B (B (B (W 0xea92ed928a8820520401c4b650912e550410db52609702601bed783781d84224a258a0484d952096f2dd2e50b6916b524511e196a06d03d116dab8b78728162216a84020728a844832df50dd8d5b62ddd0da40ba19221020113a698258a2169b04b12462ab6da8f3cfabf71395c2f6442c41de64774f51f226effcfb5022a8a822c86ddb5254242820dd166ad9d250106ddc3b5189dded9e4441a3020296df025b98f4f904104d00beee0284489b7c0f54b1d002f15bcf27cfef1255b154d12601c4b6855ab110b06ca122618844697753d0ee7d53141411e18a1014db4c032dee42b46d0ab6b876c99eca0e418960cb6e1708289685b22602b7906edf072a12dff33d402c34884a1404104dee9620da36162a12448814ed52be7553e56ea84d5420b0fccf4f01d04c544008a120dcb6100db105ae7b2a5a22eb49f3ef43340fb0c0020b4082231d58c09028b024044b90ae0160232200eb02de1e288ad08213a2aa435178ef7c6023d4ee13d5968804e0b6444b944c35df5740a5a875761fecfaefff1f80caa9a8fbfffc43032a510045ec8d14406c8b3644dbe66e3244952a8ada12512c4141049668ba40e36d207abdde508150f77d1f2a36df9f3f441101b02d6f592a80ec664d050528002cd1c62e34884a942801454445b566635ba22aa22020da17ea5dbb2c1b54b101000b11db046b7bdb52440b6ca918ef36144113) (W 0)) (W 0)) (B (W 0x20421401204422c5d3a1e6830b045557f7f77b082828a6ef13a47b27801a347e5f7eca37405bf0da1340b12d559f00712012c0125212446c69eb2152006d2c40ce3709a05b2551cd09508458588085d877bb0095d4de0490000269220a458e0f0eeef7f93709a67d212a02d6fcfd3e1f08da9af80e505b8436f50d012cb1c77a02889000d6641232c927d5bdeffe7c8200d1001b11adb7ae89484189440906a06d89da3aee7d4d2811415f03145054026d6d888ddc1d0821a06173822d41d4e5f4f9037d0f992051f20d2580da08c22de1b569ed1095f3fceb7f7e8a68848848145a52f5000b542c5512850825b24d54027827c4123412b4a5040c2522c80972db932042eb3dff024443d19b086aeb5efefe3e50022e89801411daeaded4a8f6fd1ea8350108416bef5b3e29caef8fffef9f2842b1b10f10a40b044d8a32495175492a92880850b18588a0d95c97a6bcd5f9bf7fa208c5021150631ba18380ca407713b4a4beef14114b205124542152505b9308628982622b821045408a4ab78d401182d812148bdb6e8622820ce1ee12640877be49a84845b035fbfdbe490aa20c442488852245556913c44224889a265848d37b5f7e4b0045a481580234543efc9e00a14827dae713e0168addb721a6f74b495240db02c1df2c417841fcf93b2988a58558a0a5cbf7929c9eef122201114a9788a08d740b9d76bee787580a) (W 0)))))) (B (B (B (B (B (B (W 0xd1b6145444406d6c59fa6e215c6cd35045815b5244515b82b40d44106ba02dd1c249e563fede0d8d05d67487a0625b0a2a0a826d4b0a82d81602625b2852b56d822ae669aa80a262dfe4de3b100b753b15c402098aa5d8de04bd0d4428d906923b009d5eefa9c83d505dcf778a08f2964ef9a42012046d4b40b9a4a569b569a058a2a85ac840b1c4fc7a2aef042cd158727d89d67c07125024c036bd84a0d85224eafbfc7ca228c26d4b440141c0b66dbd36f526bef3a9284140407a81c056d467c9812290a2600b6be80ec50e144b4c7ebef9de9049442050b124f63394ce779388006002008982820840d0eb147cdf7b0f00240a0a2250add37aef2102555d82a25651b54bd152135b4d88406cf9f7f9403554a7e79b8058882e0b0b95685d2268f73d4124a258ba8ddc0922550095ecb6747f3edf5305558482544145ed361b8822b6a572dda6d85205bf3745002cdd58bb9ba25084220182a54b2510d466885042846800ea66270abcf4f27bcc37902096046c2128511bc20d9bcf7f9fa04c3d71cf07a212a5f2bb868800650b10ebda7cbcbf3755511580a8bf7609b12d4244cb062c01b6dddea50a7059484820f9de1b0840a5dbd62fee7c68f70e100b8422b436dbc73b55c04620aa754b51bd4de54d454d220205a0a1288aa83da1de53e9de04d1b2b044d51275df09886d1bb9092215942dcd9f3f9f0fb0b1d00258) (W 0)) (W 0x444600db0c0ba1b229120960011915f4cc63ddf005b022928122224fbf99ea2d6f3a9dae7ef21a02ca9a06a69a8b6225001b695d40b4401b5752090144448f27b82588a8008c506d53a55758a98dfef404810b2df37dd1022150db125950f85d8483e056c2ba97deff969a24a5011000b248a1a9b9ae1f78097dec9ddd8da29201489a22ded54142d0005546c674bd13644aa8a8448280060bdc54e65e753007137f7f7ddbd77a004021d58624920419e22002a20828a6e8960eb7629c26b8975130575bd77db96a2589a000b50b84aa8223579204541848a54953651a4805853364e4060490300a26baacd9fef3ddf24112c0980204224822eed12e0c6bab710bd6d4b94a6244181502c7422d812502c89f3dd2c490541a42028b68522295a9282a52411951400b55b5b0214010511b004944bf34db70496805828811040c40475691d3e40bd1041a44aaaf47e2748c4521aa22188a275efc1f3cfef05da026c2142242a906c420bb1251fa804175cf6f32f408408102244da8e9d4f9ba0487cb7eb7b02205549f46c83aa4d51994f8208b7408a0453b575a07dbe7d1f8ad8d650f400102112c0523b9e364142d9befef9f92645848a545445501444b484775ba028da8888b6355009b94d6e2f00018474dbf2ed96502c011108627d6dec962a006289d6fc9210c1b625d3f9245401416c218825eb5210096209b1402468e9)) (B (B (W 0xd858200311625d02489122608844a2930052b0744988058aa05baa7649105b204250b125a70365a9e8bd244591a2015211b92d5d5204b5441529aa9b7277012845118a25202202014ba40d114828eb44c96f806d8d71df690762b113441445dbb650e4ba7ba25aa8880d542cc042ed4045bbfe3b65caf309402c00b08d2d4b14014b31da5bea6ddc9714d09692fc406c8b4d51504fb86fdf2780801222a12229aaa896f478a2a0e0fcfb3b41cb52450061bfeee6f30112416c4ba4089502890622c492a2202aec6e091021d6764b09c626d11b2a0a22d5ed64234a4910b56ebc2722c04229122c2d015345209c1240281292de1241accd7e9fc81b7eef44446b002acd7a3a44e39da822e18be7e7effb500801705291139104b104154b134114db1205b150d0926d6900a22e4541912a28a81b0b55dbd21e08ca968a281205506c4b2a88aaa5f0346d5241c502415b226a09c26c812888eeeddb6e974e100522d16da98262a188624b506ca254bee9d25024220541b12d4d142982220524f34dba248844451a8a04101b3401407edb12b884089176a780f8f0a52b12c97717001265a5d7f7928aa2d8824af2ef67972a692852000928b62501a5a252b5660be56e22228891ea4e8875f7005be7bb09d15f43bf250922887509c412c412b4d85e22c0a4bdbba15f58f7a82ddddd098a25442c090541a4da6afbb685aa479ba058) (W 0)) (W 0))) (B (B (B (W 0x2c01b13544824894a513a989b2c3febe97c0db920fa42028b7b0a5a14a42f67c0f9048405922412ca14851d492f69080468a34a122a460232928459497444b652445a698244cf201a00b00db928aca1304114b4183a82c50a28512058a2543912a60a32828012ca4db2d00442c9922c1baa788e3509fffde928888654b4505c096a588b650775b0042bad04dd981d842f9c5261414ed7dbe03016c0b80088484a4dbbb40c0d604b1de5011d27d375420901401db7edf3bdd810604442f658814957d6f0b44681211e492096acbf725444851a48800685baa2562f2be5b8a2a0d4111bea5dc8568ca8d218a9af8beef21b6c0864deea9a228a8bd71e7d33edf9ba2a00a082ab605684be156be6d8825a235ee866fd30db11089284468162250118ad0066c4b9ba26d828a85062a4a802210616a212750d49a0f14adfb7c438458207a9d80a24b4494ba547e1fa8855892cfefdd0450b6debd290ac810891441cb16489490d0526cefdd1211c442ac3d7aa0d67b2f89d20022963204889429201602b62d01406ca9a86ea92128b6251a957ab701fdda21da923d45259f4f15dd132cc00221539b08f137341411824821b635d4bacbefeffb12402ca12d0301db166adb508050acddb725140b142220121074d912221d5822961e62a9089688a6f6f40045446d89864a941eaad882be9d2814142145d096280acadb96a84d511262) (W 0)) (W 0x5896a0255515140b445104400292a058208992046b122ca489d6fc7e9f6da9dbb62520962005a420d62112c49626802dc012b10d2ca44db485629bcf7f000221425112a2a443246849acdf7f2fb9ddd240b1258a28028a28a2dab68d08d84225e3ce9f6edb02b15044b02cdb1662a1085ab6250a412c4b149b49104baa2a1344440bb085ee4dc66e824454544b10b940adc6dd3765b213410b5109b92d26dfd49d5414445b8a08a2655bcaa65aa27cdb144544bec0d62e54ef46d47b77bb4b11441b144ac0426e897d5b9700a0d8b6a568a0d808bd365491c2c4980472090808a35355cd6f3ef5f986e80d159d81a0b82f21f2fbee749728288220b66da900886d8488058258204820154987e892285211bdb9dd09802e5d53df9d8a02625b5211b924c49620ec25a85abc436e92c2f3f769aa205ab7e916008a48e5401541c516a8580a08b62c444b028a8d05589c25a2a59614d5c5de9dbc77db406c84588a58f0b244140514db16601b410412b4b40962a549a7a08a046c104b0d44a508625b6968eb21826dc93604b5506cbb1f2a44f3ef434443b1d4a14215cddff795eff6a6245cca3bc4e7373f41882a658aa2080d82d896444542140b11c4b60520126d8810096a49454154915410b52500da46f94ed325082cc4f25f282a09e4769b6e432c410408966d5b62bbf550a420aa2888a8252928f1ddedb6241f0a0262db)) (B (W 0x81a096b9810e0472b7e3e7df49d008118085580aa802dbbc408858eafbf99e6c805808806269a02d346f77ca003840c92eeee7e75310f5dd4395eaf91054a921c29afabef7c0425144b12ea48a545000a122b5db122228d6408098a0d81284420940b5b7da40b104914f28d6b637108809620b44846a032cc4b65350604b440202a9ea988844242210489b28b6aff79050b198ef4490a2806e69440964fee69724806509401b22d66d52e002154850579b6221f2f7fbfc14140081401a3b446b20f61e08221de77bdfe3fbee0424d22cc00201a0ad4d0115b740bbb70b2c550255c6ef3404105b2852df852a4544824a226da80211a4f4fde6132ac0124590aea97a3e11d1bad53dbd4f008988c0d22112140b69db4404d604e912452525078a05824099da10e424a242a448a4a7dae7cfe7ef1355201279ddfb7c034b501075bfeb06c202416d7ea8fdbe87422c2192092c5024aa7409848844826281502a6982d85828d0168046506c51095a220262ecbd76d9a7ec10506b20160a6c4b45c80ea57da7226487f2fb9eefa944aeef04ae7b0f112a52641a2a428185b60b519a5416224dd046eb49de132254812a9aa9700296e27b0036204a534e1045d0b6852e9f80605bea13b0141031985a733d3f10220210650b44593b102c9960c93d11f9ee10010bb10410db02b1106d933d010b11772220d2ad815024416cc9cf0f98) (W 0)))) (B (B (B (B (W 0x2cb486811998f11d368a2a42e0a57d37d5060020b660d62911558048994800a45eaa4d4fb00440a2d6a9cadac65024f3f59f8a3fff09aa42b054141130b4f25e870ad4976243445191d2a63c9f3f442c501b94fc7dbefb275ca202b4b42e45a21622282112895449959070befef3dfa140d450cd05b55aca86f4fcf7500828a522016c59022a6289344b50c5b25491822880222a2f1a28d66d894411c1d6ee165a2504b12c44824841d32d2a9b5e8a2202b125122c011608d2de250510db168a0262db1290a025412ee5e96ddd044520162ac96db74284a27791209acfe79b9e28a18a1400d1504944b4a569f90da0444074cb2f4020022c816ed7178a8eaa7d02225d20440288c544044291b64324c8b1506b42c44209893bd4ee8908b635294124d81a68b35f963f0045b06e2ba8da4c0190a78058a08062d9f06d6b22884000c4b26dc002298888c5fcb28448014d2045dd5361723edf0bdb862812141b814444b481a82822022c412c4dc0d61e089144319d58e9fb8b09d66922604d6c2788802d44a2c4ddb740844802a2170ab67cca9b4ed4fb3d11b1f6fcfb502cb0402c05f84274d3148009461aea853ade503c79e23bf1fb5b804413112a42913641b150248a142d6d13446c89084bc212d3ed21022c0962099120961009684b12b0b1401ba18d96a627a0b2402554c834c1429a14c5e4ee3d01e55f8cebbf87cf) (W 0)) (W 0xf9846873a4cde17b275040e4fb4e95bb1b220145a274211602d85822daa29635c94d30b61310215d5aa22a27088a6d45121b3f45c43a52a384a8a52016b300edf70962310bf4f9bdc4247e7fef4e45b14084eeb42901dfa60222346da87c7f9b8a2a1051590f409d6f4a7675e7432322d1000451ed160236886d5b8820c2f0dd29a0bb3ba920b696ee16620348115428f6b614b1b459f012a93c442c417469f7bebb0411745b3075da77830b24938f1b88a8446e4b2a1a620920132213e576815c88d609441521a017ead64e3fbf1f62a19640172efcce0f548a254a4d689d7ae7e7934fc442c0b2006cdb4241506cdb9202d81245aaa869b7a528e017a02812c5ba88925209c5279eefd977971005204442370124884428d2099a0d822d5e03a46bef0d90bd741b4a14220451a5a05808dab244942d747737406c894d14502cd429d6dd43946b0f44b544e004802016628b36111b41081122c4521a22046c0d059bae772011826d2172fee72758624b44111158a01197ef6c21a2880e25fef96bf7e7130511686c690a22a27b1335b5937b0f45e87efef30d414091a26a9702674b02886d0945377c1bbed30491a2f276008a6a5b0a20c0adcbd29676a7080881044b822de1f5de01427753acf30980188885a804c54231bf9b250515b34411886a0b540501e9b6e8ee00652136225800d61e48947c9bc23640150900162244)) (B (B (W 0x4b787bdd0958a0885f6c8074bfcf77770a8a04a4a0054a40989f4f6177a72051efbe5d0a1a86f02d412e44a092ea3b95860855a8a058fe26415004822294c4dd2d2122d81229ee4e11416c5b6fbe89082244da446e75be894c9e444e717ee7432da8b2442854ca1021d613b0442896c0506a077adfef870805d61065bdf79d2ae2f904d112a2aaa97ebe29d01e3e9f221210db16806d6c21b23f2dede7076a3450400ad27dbe07086221d25e882a004be31b008a85b41b2045c0227400b72d293273404bed09457bd927421b3d51c3e73fc01210db024b105b2014a9d2403a014b151514b56e01028ad06e6309912889d201965454698258584269010a25108a941d282260a3f3f7fcb8131089d0bb6342de7b3f44f8c64df47dcafdfd0f2cd096f2fbe7fff70381256ab203506281b644b17ba362cfbf0395960a1081582f542062ea3d8bf9e7131022d56c20c0021054a42208954f0029805a22122e4150eba615eff9de5428427aefdda9881044802d10aa484811b4a5228a5abb506d432d0920b635957b1fa86cc8fc1e82dabafc7ca008aa25f7ee04a0b6548902620b355480fe4f979edfbbfb01029662d952118804b15004166adb862215779b6a9d882d8a8088f602bf04c4528bfb9b50516d9f7f13e4e7f3212842050249450249241f30dd7ffebd1fc000a408427a0a2048281122a1981d1a9f881021d2403a416c) (W 0)) (W 0))) (B (B (B (W 0x2251141089d22dd82e6940a0426b8868a512154b2a5294879ebff33d146e0b6a7a270400c19a6d4b7503018a40d9ba402d157e27bb277c3e50d19bfefe10108912fbba057a9d4094940628036088624b0296a52991e7ef3186a23e1f27f2fdf30fc51210a8c0d6544bd4f42d818a088a6d4b111031bdb60b40548108ed0010588875884482d6ee543e89a83a7f13a85150744b088288dc7568fb2650a154cf077a5200044854b1ee14412c01d55214004b4d97100b65217a53a83bbdc95fff2196520050029610eb81806d699fdff313551140db9a7c17f7f3bffe030680989c8824220908943490a851444451db9608b6b55bda14c49210100462421e224000a248a443402f4d6102d0d62cbd03155baaee03042a9d809654848a822251ecedbaa1280aa865d91a822882620b05486d60b14d00db920d24eedebb4045d88ac88dbb34dbcfe703b150a4a8081111cadd16886a5bba215240b19e84a252f23db4451050097e09422c107f3e10a2fbce37a1c8e7d31300c5ba440045c4526d700b10cbc23ada25284221df42e4eec8a7772096886209882016221104c4b62d4111c4d240a848a84845b12445b14449294d314a4a319d14e3ec973644a228428448046c4b046c01162251b42e6d12b011d80042a5da2544515b2a8a9a6c52414d764d27caf79e220268dbd66e2096108150a4a14811b82c29c22c91a603a9482a12) (W 0)) (W 0)) (B (W 0xda2501b537d84b3a512c0051744b84106b3b88906cdc9d2e18e36e777b8810b14491888588254b1b881069a28805a0ad2f4bc402cd4680808576d912556f88aa8d1d224013c096f5ee4e110922b62582624b54d4025ba26d802510ed6da19a40206a8122c11216d3a698bd0dd5774f1414bd7cef1d2a6aa188b625a8b5b703456d5b022c01b7859afcc052edf77ddf0d1094b26c1b098a625b600b50406c294311c596ee442c0465c90240d085805024d22e4dd1580a2adc42117b6f002c108922229ca8c450cacfef60fbd640a8750c8588d4442cf4bb1b10222112f67b8a20428588589b6e9d1faa5026402c14ede60444028a2dddbacf27801425d14d2152922241004b41ac13c412b424a8858a1b779c0fc016280a58028434504d833b41adf91eea3b05d125e27d809880b6400b6d3ec9e9fef7f3fb501bcbefef9eef7877031b812148110945286869d2de02a10bd80828288062db1251874e97258858a85828b700be8d04145b22022ab7def3dd104b14552c29a82d16a06201e83620aa6dbf2d44680942a9fb0ec0d6a67a2f44d142dd1e0aea7ad3ee164841402408a0755b028158825a402408d8b665df5b4204aa850a45a8dd4b50b0444459ba98efe4be6f82588854551441105b9640eb96aa8d94f95f9a8088096209880084347460636dfa9d5091aef950c4d271f309457572fb7487740062cbc23a917ba052) (W 0))))) (B (B (B (B (B (W 0xfefb6e54e67b0700d8888427628b88589608208a2db004960622d104c542601620b614b02420c43adf3411104588a59d08da421531de4d0151a434402fb97ce8f9444174a1debd27802042ac2168962811d5b8939c6f13942520ca46a22cd8603751ec4eb3101bb54401b86da168dc211261bd87084994fc3e9f22e8858ab8ef7d13004545a840af9b28959a4fb4be6f20886d01b604e542be7d4311b510df0d8922544cf61ee8f99d226a0dd140494050b1542d5564dcbd251514dbf2e79f6fb624d8420504d21401655b02956d4d2211545b7e20ea92a8fd7e77094489ad37092a956d77a78800b100415409426c47fbf616024a80babd00250010516fc0bab963490202b23dce9f4e6ea0ecee36c1ba4b0541507b97284f13013435ed771345d1b650102112691351d5b61009886da996203ed9d36288800d88bbe5eff9388a27b1540720114831ee07f29e7f8ffb03a1014048b8f17b4a0042aaeafffe7b272a82a8b6004592fa9e80282051bab777b741414b51f8f9fcf2f59f0048209d400114dbb204c45211144b60a1a220620b11600996a6284204dad8e940b11089aa649b68c2dedd21126cc9a50d054555db02b181049dde06aa6ca994ef7d13dd8d4e41150862c904c512d0225140a9b62589a202551541b769ed92822862dd965c9208826e4b7aa720a0d8b6040a5084764b1104d04891365bb60415a1622988) (W 0)) (W 0xaaae5d72411442c156e812241450124604bb78e77690828b6105b4a01c536412c448296e6b736114b410b6c403cf4b7816ab1e79b10a5aaec291ba0d896f0f2f9fc52659cde810a92a0a8d8420041b125725bbb2d40d49b1025144bb594ae6d0a02da3a9670bedb0201b12522886d092a162241b1a40862630928160ac4e2de6e09110110d26edd529a6e9b8a02624b8246bbd096108b177bd2ef09506c01d89654896922a8625b805842b58d13dfbd032c44954450d9962852502c4bc09222088258b644b4a42a890ac1bafb7dbeaf4928888530db1662896a09c4cfefba4d414bdb211608a0d89a888a22aa6d8b5ad3852204c5168a8da28a6af826c11244931d7b20b6543ddf04552488ad506c5084cbec9228884002624bbb00b1050c1148ba13d142bb0d444b45115517886263a972bc137eef504a1422da12540b91a025f6ee25621b6587d69788100991900022605b422f141b8a0db584e5fce1eff381580adc52657b778200421320d6040b2142f7766f3701a82d11298a248825589a2802005daa5b300d2c6102b1859e4e51a1d63b9fef24773e3f5104821644c142af6e974e87a2a2a8c02d74db12c452817019db2d15815b28928ab0e4d2534489a26cbbeb4911606cd3b0298220c0527ca0749f4f04a4a260fd42dfbee47b9f0fd0568aaad98136a272bdef0eb522506c0952a6879c40b93889ea75bf43b02d)) (B (B (W 0x6e6a9d50a14ab0840891a058a027d9f680208084d8f486001262d313e4f91de77bfebea75c2a22c3371fc08904210488201281b6d47a0f10841a76c927e1a51e805860e99c7c2811089522018a54a3a16a4bd052f8de432800415211fc928a1ef79e1ea03601032952042045fbd91238f97c4210a042241a0aa06d812d1f8ae64304aa910465214def0026a73cdf8114c512c5b2fc7e8262bba7282704a448447d6d9d5a02a0a928e8eeef102111545b02b18408b444d04d13b4051289124850490a2a897c2a4175b54389682b7f3e09a288605bf39d1fa2a4c04dc0b700f8eedfcf7f0381106e6cec2691ef433dff3e056df18408d025db04910842bb44b437082a09084507f23d446021371cc8539dbf93f1fdfe5d9c8020022d441b88e0bb903799dfef3b04a1a9a202080848f583fb0ba42822880512105bda04145b20aa2510d88bf97cdbf7df9f9f824a1401b1ac6b00168aa56a3e002c5588d4763b10aac8079ae7f33b252a1524c2b80fb1cfc7f53fbf2108042a43ad070295a1160a7528df8cf87c3e2c543261a10be1bd03854495a072b113fd43ff787fa8a9707e47c4ef9fbfffea50f9a4680bd513004a241a20966d451d080189149d22d7a19a402214960ad524229ff8fc94f729a28014e9dd422191aa9220a400216a28a0f3a1c0fbfc4e1048082548020249c45204a1811489587e88d80281409a10211248) (W 0)) (W 0))) (B (B (B (W 0x621b4dc4e648b044a9080143224468aaa1facfbf17a028aa5424bc8402a8cfcfe7dba16a0e94140d10090891a689b0e90210100d4420004d770242a4e940098908a91d3edf2152d5ed09d84295e4db21364a8aa840f77b2112be7412506c0928524ec04d20c63e9f20c1921ac036ff4e405bf303d02d8a252288df698244442c64ea76a98920ba894ad589d69d7fc9e70381103f20019520a25888141041b79e5c229688504b63cf0f4184486849f28d1be54f54204da2f71e82d8586223b8914c154472980528b6dd3c152dbd29a0aa543911dd2162336bbe8702105ba258020bb12ca1d808c45001b644448208042496d253783e402222d5820d744f230f402222920822c9df7f7e8a5087cf0f9510f57d3eb044dc01166abda7f20d0124021224002428b124a07bc1039d4f545722fe7e2a02bfef909913118200090211eb2405018aaaf50225a22622406c37449b9ff209114f9c44a42641554fed93df13d1c05234004d9059020b505da2f9f986a8622997a5f8002c940814656a1b2821bd444b22dc7748eef707a840a20394a927c24b91c8bb0bc7131148d092c0c6b5a9b6fcbfff44fcfdf3218865814cf925448834405968b710410bd11af7fc252204b494e43b9e9fc00611505b20d6c67b7e8908d8f321426117225124e1fbfd244a0f850adce5cfdf0f140b450288646f8116dba64801e9c8a56ae74ea375f7fc) (W 0)) (W 0)) (B (W 0x2d842244a287677a374b72428a06ddb280aa2582aa2e95b120a886d4b0445229a6e495100416bb6a48828a2b7109b9b2088b821e20eb09edf12c436ef764b11b000c402406c00622091f8de09226f08ef8424fb10406c0b40a5bb3fff8662ed02a5968825dbc4063626419153ef5b1340b1b421a22d01957a23f3bd8742d13d3d3d7f8008912688855cd605166249511122883551502c40324b40b1058a852588f56adb4940deb6041089066023dbc56688980095de43c1eecdf7d689a2221501620b1104014bb0d0d0dd292a996fb7a51d8805aa008984a8084a11b0c44adbb74e81147fef29a02ab63510658a80852254169a86df6f445414402cc468b72d010bb0750b049200d896fdfb3d05c442b44bb93d1fa812b544842a025bfc06888568b7ce773b09882d1554a452692ac205a8d8d2e3b409b0102192a2a2968da413056c4b2aa0b24ba6014a0484a492ee42105b82622182b6b0061a8aee6e5301458a5a1a6a5f886829aa4d54da13f50128004b0a22def496dfe77ba258082244206d53544d1722aa6d29bc04088154d2d6030b917abd0742a23d444feea1104b805227e8ca27efc93d7fff21120d5067178282c47e89aa582751b044448428d81a302477f7c51e008116804498044ad10655dba05421764b082ad40602846a7acc4f90ee7f9f8288ceef433a45ad629de5efbff743f9fdf743058825a0d8d214) (W 0)))) (B (B (B (B (W 0x402d8d64904143481ca42919726a0b2a42013a1287e6f826209b1904bc2744f98ee3d418bc73b50411aa2dafac6bffefcfede4fd04214c4fc77fe3edf2142a48296768a02b685ec0b104bd4babb87c8ef098a2a05620b494501b5051688d07a43f4364074887cf39d224428500b9114415b0297242268290d911277aad850f00edee33d1fa825d293efa7a03626580a4f7e4f7ebe4bebf4000b05168a884441cbd24d441510c4120d9120162245544bdb44116009056d2120422451caee756fc2103ddd40a40012915046fea6e19bef04b184804449945e202451fa3e0b14b0450ad77d092d25144844120184744b365a88dca8072a88b20021d28548c09610f31d2254f8a6589ecf27432460d9e7d7ff3e9f2220a06d0b75bb045c1310052cb9a558a0d40542645363dfdd8160db526e7ecf4f10d54205b4ad04505b1210cb0214b114505b22412c4002d896f6de1d4a4420414b036e297e6f27002c11a1480441a4ddb42142b1ed9e60dbbabb3d94a0281a4a944488858880685bf7b6855c126281e85249e5f4448120966c8a002cd12828285100005b201622a44db026ef6eb7a522aa852889a2babb5d32540958c87bdf698a02886da1a02822b0dbb6545484a02254a8da2e548820168a2d320d696aa9e7db4d761ba85822650354f75943042a516e8840b12588444b9bfcfede545124a896100135bb6c0b5582050891) (W 0)) (W 0xe1250584a892eda5821ac877bfdfdd068a14454b43055029b7db468a805822960001b18548945027efc4f71089f77d890808e9162051da765b0a4a543a7122f17b2f8114c0b644ad6aa16d8cd9a77e87a277282a168a44458825a2705b920a8a82b62d046d2902606b9b516d369d44542ca1587001e6d6939bc012d42d11ea4d2754842201b110c4562760cb16c8257abfbb49054522a728aaadb713753a416c49d42610485402290262218a258a946a53aa7728f65e0052a688b5f9e6139128f91e88858808c5629248eebdd5819ecf7728a2ec29605b2a28a87f6f42b1152244f2f904516ee4eff34d14b11410414b810022a42112a5db4e10cbf7ee104b5140a2e8f29d04b144b90588548dbd77a202154821be03a910bfe737e42d1114cd4f549180d014c90968acf9fabf1f6009d10d9ef0febd43b45010982c44422d4d10b1441192a0506bc8dd5da208e9a1d2bbf74011220d9460a9de0276893642040a43ebfd922aa85411ede6770a439dcfbf432c94af1343a1248a04a248144939058158a2a848454b930aaacbba811414894a9a5425494514cb12518140e2fcb735556dba0788225124450a02b144548c26c53a811414a92615492a208f6d09880a102dc16b5304128982d6857c77ef037d93400862592882d8b2842096a58220ccb6140458020b340dd1dd69d2a9a2820062d99682225001a4db779750bbd354)) (B (B (W 0xa5f201dacfdf8768cd872048a22d016c2c5bdba122515240362675f1fca62841b50596884aee5215dbfb02c012046e81853654784bb850d2f3a1485912d49adf0ff60e40039125889053f1eb7f274a109fa594772844940b91898828dfe707089028124208fb1021d0bd43456adc898a04b5250f4591b7104abd77aa753f144bc5fcfdc7ff03041008a58110c5921088982852152ddd402c118d80446369bf0f9fcf07121009966e81402ce02536241dbef309c8ed7b8a58ea7d275a426cfbe70f85d8422c098085a68058a20804116a3b769b808058a242b558b781c0d6ed9ddf168a902a60a168824804b46c6988cd0422146b220209624941b1401022a40862d94219f72dd8914e451050351ba2db9740242297f6dc4404402c8196a84dee2d810203eb4bb2bb00db42d3438928b700d0a5ab7bf7dd9e003109a2eccda52b8148c5e7df9d889088969a032d212288d842bba55c13458a82629bb787aaf97cf700c5b6a29277be0988880d140bd4ae68d1da44506c8904eb3a44842a4b5128422dd9de76a960aaf9fcbe872205d10eb4eebb4304b11440612a36ef05080a37052db5781324a27d097e1f22545241d1a910a148944088586a4dc09a7c277e7ffe7cbe27a8580220b02537106ca972d344d3db00c442a296f210894a58b7eff9eea9023b1d80582811a16af552f99ada4ea4804201015384d99200446209623d) (W 0)) (W 0))) (B (B (B (W 0xeff7f71ed64354458812c4160a94ea02949a888edd9d28092a954fbedff9efa60058821000eb109409444853bb5d0220b66d2142c116226ced6efa9d10c542500148580712b025542499f6fbde408032445b0311f7df010212b0242221015ba2341f884a750281f4fd501081b5f3094134b04093cf6f8048c09628b6e7f70912c01620c1d210292aabe2a4a8e49bef00b65eef292041406c81b6b914b14424376982481449c45651505d4c2a8a0202b6256aa9bc819a6fb7101bb0104400965c77a2f2bd4b14d058a2dd2545104059a068ef058a74be81821a0e93f77d3b4420b64098146d2b5a9358120551e553bedf87020145026bca7b0888d0e4f03d91e9c9d0f6efe787a2bfef215c8098506ca96852248885042d65881e7b4f54b9bf9fcf070855297e97e613118002118192484555aa742881372eb894df3d10ba89a81455aa897f3700a18902d9506b20a02dd1c0925304965cf3fbfc0e94204390273205b59e6f37051408412d10a176ed162a96a0488569b0f39b10b140850891796f03b14cd0520a3bd4fc374488402c405c6099b70796ce87d29322c02e55bea1cae72708140bb4d4966e77b4e6130d20920d042201168a35010b24ea8a34b004c41608da965adb10295c42c474aaf77c8085588225a08d4dee1415db7b22422534657ba8fef3a780b60334902013b9db4048de3d8101202484de3d992013f5be) (W 0)) (W 0)) (B (W 0x7b2705400134f666a94a6e68dd4e0005501245506c4b90a85045a2f00260ebde02d196446c36b005ebf56e2ad8886a7c2fa9aa0805d17409d240eddeddf97c0a288a254455b8058aa5ea8dfb6e2a964e405da8534f022ab644de09a822408810588050bac0920e4480d8d204b13437fc0e9020162251a3684bb07d5a540022edefcf2f502c09da12bcdf03c4025b076a714375ef501dfbf95e806877a87f43406deb70c798cafbf713458805968a8a44040dda92a040b6dba50258207993a004946caa004a4fb4298260dd022965a27ecfefb603f9868ac5ef6e2a2a5c3711d5022c1120a0b6a64ceeeb7c2f009148740860eecfbf6fe70321c0111add50cfe72722a885aa3501a14240412aa8005aa85bdb25d38108aa2f3114c4b6e00b2c44a85822a82c6e474a3d0144610222d080b8b70105bad1a1100dba2d51a150803d7c37b48d08d254a142ed442c44b06e0916939f7c7f9f20416b81744205df7cbe870611a8806da9d2404d4bb7095a727ee74f00060ad26d04db58a2622902da3615c152694901b5a5b28ff3f309422da409e1cbe79b0230db42cbf7fefd3b11b050882da309b16534903709b6e0529a806f023ef19d6e88128881004182820462ef04f794e6e73b01bd34f6f37b0a20525194a5a24aaab0a56d772002d8d8524d04155b2a90812a21753d11612142512c45c25039ff7ee8e7ef3bbf77aa131489) (W 0)))))))),(B (B (B (B (B (B (B (W 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301) (W 0)) (W 0x5e885de3ec0182c5fa02afd4884d030201453eb1b60f969d018bd99a4aeffa01a4c68611f1d201d0eed17f036e4003140280030c02010123022203f5a12f899a42959301a7849e0381f27d9bae5f03007ee5a201d2f3ca07fcb26784f413afc801bdcbfb01db03053ebfe341d68921e8f411cecc4e839414a3bd03af8202d7949901ff0312013602010badf901a8b9a101e89fa001c4baaf2e03000208020102410201c102410690b07cf2e701c189a502fbbddd0f031e0184f5f26a82c1019dd0882a90db01bbb0ef2f037558bd3ed8c54fd2a80190cca73fd9c502bddab501dd031d0206021802800367028afca5018bc7d34adeb355b1f811e08b1f0300018003060102018003020112021103e4b0019dcaac0180c88d33a8b90280b73defde3f030f025002054003210101d60270021301080385fcf5028afec667e0d727e4bd35031e0100400302400302028003010180030202800304028003010180033b6aa9b808a6ed1ff69c60eaa62fd48003c98db701af0329021d028003080180030806e6cb01d6dff60fdcae43b5f0019386c330d9f852f9ef01df035002800302021a0221018003230281033401aac8f10ec7ba02bd8a80019a8ebe2b030801060180030008d7ac01b0b0c6039be7018ebdc06cfffe1f0300018003000280036119a2018d84c60184bf8702a18cb25cb39b57032d011f02bcffc001b5a2f001)) (B (B (W 0x601000209018003450281030002800308028003000281031701d6dbc70ee2b44684af0388f5a61b0304048003040280030003e3fe01d6a3840ea9f102cd89ef02d1febd019b030a02810326016a0281030019b2ec33da55d5cf01a582bc02e1c503f4bdd26f030f01810300199fe801c2939255c2cb02d3c5e6018fd9996d0342020c023a023501032a9ecc3ecdda7ecdd6019ef7b9028b99984cf3f501db03022aa5d87ed4e21ed4e2019efec5028ba0a44cfb8101bb03107e838801fe838002bed6c6019acfbf2d0301ed0100011102010201020a023243b9e322caf82785a20296ebbf02fbcf861f031f01039e0201024e1086af01a6a1dc01e6c9f2130327020b021f010255d2f67eb19141c3f402bf84cf019afdc86d0347020285020026be8a01acf7af0bf38b02b2a88601c4feb93b030e4003154103004103710181030b410313018003004edbf401f6d928dfa1028b92ae4bc3f801bd88e76f03010181031041032801810300028103290181032d4103350180030701800300038cac58b8820ccbf304c6bb7f97f7019e95852b828c7f030062eaaf04c9951fe97fb0b402d392d23b0301df0280035202800307038dec0dee65e560ddae04c7fb029c86019e96c501a880fd01ff031457f360cfbc04ba89028e94019e88d301a7f38b3f030101fee3fd2ff5a879df01ada7c67b3fd99552f3b77f032801adc9990f) (W 0)) (W 0))) (B (B (B (W 0x484f49f13033502170200018003050204020a026c0466022701f694f201adafe648989915c0bc17030c0180030d021502360280030601b6b7dd03f3830598d203c7e4b20180cbe23d030402810300010f01010280033a42a4b601b1aaa3029a86d901be819a3303660280031268bce101acf9b603d1d90184dbae02bacbb93b032d2ade8b7f8d9565880b82a26ed8d201b399bf6f030c026d2aceb320c6f201d38be555b00af2ca01b389e75f035d1cee02c8e0229dbd03a081e601bbd5fa6703106fad05bfe65b90bc0185958f0283c6d65703360185929e1eecbf01d2fae729aac744b21facfe019eadb701ef0311028af28555c8b43ea6c704f6f801d6ae3fa7c702bda8b701f703002ac6ae1ef5b801d383e04dab1fb5f76ec0f5019eb6b001ef03027ebea3549fc901ee8240bf8801ddd59502bcc09e5f0301870180032b0206020702020208020301220207018003650185a1fe26b7b9569e916af8801f9cbc37032c028003013eb4f854e1dd37c3d84df8a95f958515d0d201e59a8901ef035a01fea8db02ecc6a037e9e814fcd23a0301940101e9021d011c0103c30236020a021402360201af0202024402019302671e85cf0685cb70bae9059ebdbb27030202440180030a3ec2e14eefb0019eecc053ef92028b8e9f5d0301bc1e82dd4eafb0019eacc053af9202db8ab0028ace9f3f031302150ee7a054949309) (W 0)) (W 0x3b030281021e0206020a01800302021601000100026e02018501800301ce02039c048003320255020469c9937ec08001fec5f00ff9a003f9ff0180c281019dc8c97f036d022619e3f70181cf1d82b21fa1ef0281ba913b03090201c0079e811eebec01e5c6cd01adaef758e4e004f2973f030501050209021d01fedd9c1eddda01e5b8bb58d6ce04e4853b0301c302010239028003110280030d06e48371dee603feb99655d2fb2badf001b4cb3f0309028003103ee5c60fcbbf01e5c18501ada9af58df9804eccf77034a7ebc8745b4db03faeb8101bcfbc335030501ada39601fee3af56f2d406c6df018db5e9670313018003150280030199023e7f85f52196309fba0185b3970596e817a3a301b6c5b701ef03121ebaf602d3efdd03b7b7028b88910181d388068ce001d7035b0205028003020481fa048a810fe9d201d0b8f701ceb5ea1f03700199a635d3028bded00281c5029af1991f036f02080ec19501fec5b326a9c108a6c501c3de8e72f0ee01cf030801fec8db0890d0019dea864caca4029affef019b0301010701ff81cd04bbdb019ea2f804c6d94ce59605dfe5019f031a01febff07ebbf909b0a402bcfede09c6a223b1dd2a9fef01df033e0480036d0213020f02230ef9ea06f9e879ec2bdde802dc88f66981cd01bd03183ebcd41ebccd06bcdc01b1cccd03a6dbe401b9030e0168018003113ea7a001)) (B (B (W 0x30d0184e58e02d3f18f2a88f102b2a1b92e8fdb6b03540280030069dc29b3ad0496a90199bc887fde9204d79601d7032702210200021d02063ed1d853fcd139a18e089ddd028b9bde01e287b96f03215490cb51d1d30183f3a20288cb88270312020c021501a9b08217f9e818ad9a01ac888c01e5cfcd0185bdad7e030e0280acf832ebc401a3d3a602f6ceea3ddb893d031001001b809b188af118cfac01e4d8a001e5cfcd0185dfbf7e030b0c8e8a02d480880197889606d6ad01a7c69f5d03160280030d0280030102d483f301978c8106da9801a7cdf51d030d0280030514f6d401a7f6fb5495c902b3aae80196c1bc3e03020223019f8534f98402fc9fd20fb39a0f03000480030403ef9c62e782729ebf02be8ce501f6f6a502ae0317018dadb501abd69a2d81c307030f30ef9e69febd6dd2f101acaab062ca991f036001e8d39501bfcad534b8a67eae862083ec70f68814b9ff7f03210280032d0180030101acdff42b98c624d3e001c59ce035030603ffdd62c4f0729ebf02bdead301f6f6a501ae031809d7963580e31fa1ef4294c001e1d1f11fe78e01cf031b020219f4c379fbb801c4f2ad2accde2ed4e950eff9019f0310020d020204800312020e1188b04db0bb51a2f32b87e701f1bedc018ebe5f0306229bf374f5a701c8c7da02d98dc301b299f94f03000ee5a421ffc202aef3f90e90a602d0d3d76d) (W 0)) (W 0)))) (B (B (B (B (W 0x987f030b021e0be358cfd31f8be702bbd42addd42bb5d00181f2ef0192e3b501ff0316018497d67ef7901ef79002a6fd2ac8fd2ba0f90181de987f03010180030501800314025301a98f890194c10280bbd801f491cc1b03000237020c010302800369018003790201bd013a020b0226021d01eb96a91eb5f502dcdadd67a0ae53030a01fee8893fdf14d0df14fcdd01858dca019de9f334b0be7f03213eccd00486e60491e401d2898e3781b125afd002d3f7ab01bf0301e70180030a55d69002cd9bfd6ec4e307031a020115a84ebbef20c0f04e868e01adebd92f032601800336018103030288c89b01afa4af03030d02010280030004810300020801810348028003430481030802090210028103277f80eb0195f9a974b4a70187fcef27032701810305400320018103390180031f028003480281032b02810307028bcbd40af4b514e8c333fdfe018abdef018f031c02750201d2021702287edcbf1edcbf018097a205acff0afe1f9cfe028ba8817f034f17b5cd33bceb0289b2dc028adaf80185bec674dfe53f034e02000201800202ce026e0598de4dc6880388afa201a4bf2b031501800309020195021502430259018003001ef3e70ef49602bdb6dc398ddb3a83854ec1c801bd030512dc8402b9bc02c0e641fae2688ca433c3c03f0301014202430201b60180030802010181030b02fb830184fb83019dbbc433) (W 0)) (W 0x917703287efb8754f9f64290a8019e9abe2ac9fd269f837d0300028003010101981efdab3a9ed101aaff910185abf5569f9f0cb9fa3f031d1f879e01ab89840185b5e856a9920488cb4aa1b75f030f021b020f1bc6c702d5f9c4028ad38c01acb9e018ef962f031301070200022b010d02020103011f0180031202270201026001fefafa1ef6f701d3f18120a6b105d59e018f030702800377010101170100012c01feac8218b69303c70192e7f601a2e5e901d5f5ee019f032f0101010f0104021201003ec5d113bcb402c495fb07a38e40f28248f0fb6aaacf7f030602340111020902800309021120cbd346b1c30e90b102ec8ebb1d03170c99db5698e6309fcf01d5b7f50f0305021c020d19d7d7028b85b91ade0185a4e2199ddd028f03000bdff40289dbc70184eac703ac95961b03120206023e0206021b3ea9f70f8ede2691a3099d9301c3c5f001cfe9a801dc8fa901f703000180031e07a59114b4df02bdb5d95694d85492c23d03164003021ee0b514a2b002bda3aa5682a931dafd2f035f6cacae039785b102e58d9107030f0207021c0201df0101930123020701acd5b34dd0823febf601bcd4bd02a2d7855d035c02310235026a33c3aa35b627cab002b588a8689cf82f033c02019c02570125021d0207020010f0b209bad001d590b51303216defdc01cad7f80303620225020f7effae1effae3f80ea2ded)) (B (B (W 0x342028d9601d6c4830184f0be1693fc4095fa01cfb5b36f037f01770128026803fececd01fdfa0181b5950d030d0225022d022e0201b80fdbc301ab958a5385ca02850339022d02330219020e022201fef9ab428bfe11a9c12a80d313fce3730347029cdd7e9c9301fea283019da4dc028ae7c81989a15f030d0178024c0248010c0101ca06b4ef09a79f02fbc0d903c8cbbb33031e7eb6d301acdcd75eca9d14d5e413faa70397ce813f03650209020e30ddee34dfd00fe8018b86c101b3919e1ebea73f030034c1c02983a826a5b1028b90f401fb8aa35d030469e7dc06a5f8488d4dafbf04a3c3963d030906b2d201c6a4f701d6abfd0aa6b401a2b2e966ec967703066aa2870182b853c2a701b2d7ac24a602818cf95f030401810316400342020d02039559d09a2693ac4a9701fe8d8553b4fc1f037f078a8701cad97f8c9604c495019eeda16dfd9f01bb030f0180030141030d0481031902810301a00280030b0280032b0281030d0281030102800300028003480281030b0181030901810360018003017ee5f301a59503e58a09d88101cfc5853703050281032640030102064003374003240281031f018103330180030c018003330181030b0181033240030106ecc17eeed046feaf66cecc019df5b241ffb51fd285438bfb01ff0314078b9f05dbcd7f8dae04c5ad01a9c58a429e931ff0e37f033e7efd98718a) (W 0)) (W 0))) (B (B (B (W 0x8ae60197d1cc70dbd8038f03040280030c20aa865682c35e81ad01a9b5f853030001ad9aa001bd97f302d4818a23030042a0a056afa45eae8e01a9e2d901a30305020f01723f97e003b0ef04d1e701e090d73595ca1bbea702bd0300048003030fdcfc04b2af02f8a02dc1fd01e298c901c70300048103000480034102171fb3af01b69ec80df3b602e6e5830f030e0281030a028103240202020001988101febb9b01d6b2c201bbbbed708b8e03870311021809cbfc6ad3c86ad3c209a3ea038493f12f031002800329028103080281031a0281033b01d588a601e5eb900303080281030301810304048103000280035a02800307040301810300028103157f88a707bac570bee26b83fb38a6fb5b03041eeddd018593bb01adb1c469d9d9019ce68d01b303080181030102f2ec06d9d606d9b503a6c99202cc84d4018f0304048103020281031f048103150181030002800316028003000481030b028103030481030f0280032241dcff01ad8df976bd9e02d2c6f04b03001ffcdc55d5991795a80395c0bd02bafbff018f0314028103000181031c028003000480030104810316018003090181032b6a9a2aaec902ddcf69b9c501a5b38e019b0300018103030281030c028003050280030d0281033e0281037204800349025202810301cc02360281032b0281030402800303028003170281030a02800300028003030180) (W 0)) (W 0xc503e5fa02f3de9b02e9c3f402be03000107010b010d021202070235020301800340023d024e020a0216020102120203020a02410201b10216020502170200024d02010201c602ab9753ffe401a8a203d4f9d9028af6dc01a70302e90222020c0880032a01bd958a4f9532b88504bc8d912ca1b50593030029d1d3028bc7c403a6aca423031c0206020f020387043502710239018592f424a1c60491be02d6aff21703040234024a0201025102180235021402100f8de229f79f0185bbfd0a9de00985f701b39ff24eb0d77f03107ed0c00183adf10186d6bd38b8fc1703100447020201010118022a020c06dfdc02d5aebd41f6e91eaefa03dbe672f0830ca9f87f030101800367020a02c0f0f40196c5ea05031f011b021a018003018b0200020802500217022e02000201ea02477ed98058f047e5fc0fbed94e9d9c2a9ad202fdeeea02df030b02c09c7ec0ac01b0e6a301d1edcb01e69e9501858dce01af0348024401000280030d0f8b8714d2b903939df806d7ab0187030e0100019f9bba7eec8a34d0b4019df4d301b2a59d3e032b02440180033d020184026b027202337ee2b3018591807dc6e92ea4961d0308020188013b01160202020193021e0480031e02800319010186028003310480030017e4c302bbf7920193d2fc02e2b3860f034e048003083a9ab302a53f82a834a78e018fa0fd5881aa01d7030f0480)) (B (W 0x80d30183d4a0028c82d31aae975b030702040206020402050204020102080207020d027b0480032b028b81897eb5ca0197c7d43d9fe13ef6846df492019f0347020402050209020e02a4a7ad03f5b247cf8b0499f5cf530308010f028b96c87ecb9201fecb8a23dabe22fd9e7a95ca039b03057ed7be1ed7be228fdf028ba380029cd39f75030b0185c3c17f9de21f9de208d68f54ca971fdea11ac6984692ae05f703097eff8f29f4c001a9d7f10c80870686950185a4e11dcb9674e3c202ff032f01ff90e012ac9d54bcf755e8fc7ef89201b6030601fee29a489af7548eb155bab648acad01f6dd8502b70351048003050280031c0ffda37f98d72a81a401a9f1b90c808706b9a51df1c27589ee06bf0301cb020201d6f0874289fa72d3c3018ed0b017036c0480031e02200fcdd101fee8fd3ee8fd11d9d901a9c1e73fe9fd35b9e9018cd29504ff033a02031ec2f002c2f434c18b0fa7c805c99bc1028f032b020f026a021e02030200020f0880034404c3f30799a0019f8ca338f8cd01d7a193049e0301db020a0226020002019604800300088003030480030301060101010f010005d2981499eb24889b01b3a7ef028aa98601ebdf01cf030d1ed0ce0bf6e4298689028afbb20181c5ed73031601090254299b847fc5e9028b90ad0186036f020048b0ed7ff0957ce4cf43032d0217021a0201020018936b94d241c3) (W 0))))) (B (B (B (B (B (W 0xa3f6bc3d8bc6019703590180030906ccab7f87ff22f18410f9a6018092d803b3f2fe3f0301a1011301fee0fc60f41eefe903ac922bd8c80593aa3f0308020c1ea906dea401fedec423b8bb02c6f8a018a7dd01db03013ec3da01fec3fa0191acb72ffdad01e9ed970184e9bb02db03007ea5df47d9fd02d4c2b472fe8f01e8fb9c5b0301910203b104800300048003040180032d020702ebeaa05ef98a02f6931fa1ef2d036d01170280031b3f84852f85bc7f848154cb947e8fa34296ee01e703018402d2ae03fed2e80db2b901b494cd2586e101ab0301fa04800302fe01bebfcf3eb9d101feb9f10191a2ae2ff3a40184dfb201d703283ebab22ebbe902a48be861add5028b85f001c703028d3ef3ef01fef48f0191dccc30adc2018599d001ad030c0203b001acba01c9b8f3018af1e741a0c44703010b91cd119e48c5cd68cbe1028add8301e303028f0480036e02060215025303a4b901aa95b61f878902dc939b018b0302930880034d0480033504800314020f020b018003740157024a0280031a021102800301883ec7893ec7860294e29c02a497be1e0335020b02460132011702fca201f9ad11a9ad54968601a389a0028bc7e7019f032002000191d6a008bed901eac0e9018593a40f03050180030a6af18d01aaf8a5029288b008afa40185ff961f03290180031201858be229bfce55ef8d5db8e740b6bb3703) (W 0)) (W 0x28103481eda84028bb7976ae19903ae9c17030e02800300028003181ee9e826f4a00eea97018598b2019d93d363f5e00189bf9601f7030b41034372af890184c5a001fe99e0018bbea64ad58611d6de3f030105adae7ec89d0ec68f0184f5ed4b9ff8018ab9d2289cba53f0e501ff03027ec5850ec2f70184f2d501d5d39a019defed53edcd03c7030502020ec9920184f8f03eca920184c19552b9b755dc9b19bb8f018fe98901ff030002800302020b020c02080204970231020183022a020d010a027d0202022b0201ab01fe9fa101c7ad08ec9a7fa09601e3bbcf3b0332048003317a92ad0294b809b9a55bd7fc31ef8909d8cc3f031e0206025b0257010801ff8aff13bfd9198fde0191cccb45efe73b0308020e01fed2c601a49bb1189eec01ff9fa60cf9ef3d030c1993a401a58fe9029eedb30703260103026c1f82eb60fad45ab9029d989e54c1cc3b03007ef0ea0b9ec30280f0ea519ce6018ee1922f030702c08603fecc8940dde773a3bb1b0323021402bf91f13380fc01c4fc8813030e02bee59601e3f0d901ccc3e938c5c82b03060180031b40030402097ef79d018c9df34bb4d312b6ab2703017eeceb11dade55fde6019ebfb95495b3018f03003ecfa4018bf7884b8de855e1ad128fc001d1aaad3f0318020202000203028003011ebdc82089962585d901ace3db0197f6f701a992f501af03000480)) (B (B (W 0x10480032a0200020901100110022a02000228048103000481032f0118022702110105011001260280030302810346028103190281033f04810300048103003f978618a9a201ff97a613888f27bee45ba7ae02d703020281030e028003010281031702810306048003000480037602140280033501450102010901290201c502fef1fb46ecd10eeef47595a80ef0f0670301ca0231020197025647908069ec0dced202bbb9f775bf8203cde9019f0320015919acff09dfde05d78f01ffd9a10acad10fb5c202afd5c603bd031509fd9a01d394f40692870280949915c9b004f1db57a29303bd03267ebbdd0de003ace5a501d1afff01a303150207048003220107010001140102010001fdb68f0ccce402fdb4f70d032101fcf4cb3eb8a20ccce42a899403dcef843d03104781ad5b990dbfff01d6d4973df7f86896a35f030401490153041501d2fac91a88fb01fef2e95bf7e8019503021aa4ca01ff8eb83f8aa85c93b72d030b013c01d89c8b01d2d5b206c9ca1ec9be39ddca018d8db516b1d17f03100201aa01fec2aa35d28d33e3935cfcf701b084d93703028e0201ff010401019302ba96ee0ebfa00482c3a235d0c73303018f025f012f7ecac202cabc5ac4da7acccb7ca2ee0184f09e3f030f040282019cabb23ebfd2028b8b8f06bfda6abc892a90c46c95db01df03090edad52695af01d6d3b355fcaa01da86d8) (W 0)) (W 0))) (B (B (B (W 0xf2a81281bc0185a3f554a8e201af0300028103050494980ee49501fee8b309d8b1018589fe40af9d01db031b0ee5833ee68301858aec40b08b01d1d7eb570300048103120480030a0481030902800301ba01800301fa027f0247048003010280030401800326010003ab81dd0afec51ebe9a19e18101e0c0b313c7e45f0300010803aaec980ae9801ea8d519cbbc01e0aaee13b29f3f031c048003080180030902800301b42ad08b1eff95019ea8eb02cbe5cd1fd6f60297031d5686ca7ee4e564d502be9ebd01858ab73faded03c7031a3f8fbf0fb73dfa019ec9b7028bdafd1fd6f6038f031f0201930480033e020002030200020a0eddb10386b514c5ee018ec6cf038ca8d170e5d25f03000185a33f85ab0cf0d901e2aa02b1ef800185ab8501be03020201ab0fa39301febed901e599f801ad82a258b88b04c5c25f0374010301262ac1ed1ef0f7019e8caf02cbc9911fd6f60197031e55f5be7ed3d902bdfca50184f9ab3faded01c703173f838831c3019eb0c9028bcec61fd6f6018f0362028003230218020c02100281032a021f02010223020d04800304028003050280031a04810300028103050281032c0280031306ea847eb7e626ce8102ffa99509abf43eb7d9298d8501fb03000280030a028103020281031004810301b1028003020281031003ca20cd831f83ce4fb0a1328d019eb1dd01e6afbf01f70301) (W 0)) (W 0x2030201022f02060101a77debbe7ec0967b9be55adb8601f089926703193f83be2ad5a754cacd7e8edc018ac3f9019e0301823ed6877bb1de01a9e4ae5af0ff01f09f8b11c4b63f03077ed3ca549ad27baf995aeeba01f09cc601ce0301ac024705dd923efab8158157bfce07ff892f030201018002410203020002010227021a0221024d02010238028be1d5169034cee401de8c3dc7bd02a703605483e101febcd13ebcd155e0ac01c5faf20184e2ab5c9bae03af030001b2bddb3efa9c569df70180cd8f5d96c45703650a919c05ecc99d0303650278428bd001fef8ff019cfa9b4cd3ff4b032d02000223022b048003053ef1ab039ce302bbf481019aa7e50287030c0e85a703bfa302bc96c1018cb3de0f0307020a0e888702bc99a1018cb2ae07031404800300020b18ab9e0287839673ca8d1303000f80fe0f868002c5a2c57ffa9a1b03060262021d0244020602120200023a03b8cd01febccc0ac1a60183c1cb0184e28d4087ab01e7031e02020201a306d7bc01fed7dc52f7b918a0f502c0b6855b0317024e0280031d020602100408021b020302000251021502800347020302510114010a020702010207021902dbe6d4028dafea03032202017f8a9e01d2e2f40284ee8e0b035c041a02130201b11fd48e0aec9c0293bdc7428af24b031b02610280031a016a020402000213021b021a55bcef7fec870497b0)) (B (B (W 0xd3b10297030a088003487ef8d00b88b56af4ff02d2949d33d684049b03140222088003160102b201640280032001040480030201dc939a0ae6e4019f849e41d69a2703000214021b020702090137022602004ce6e101ff9adc1a99cb569feb0b93f230d1e902e7030b020b03fecfa819cdf57bb30289d6bb2b0300021e048003000200020002010200020b020202030214020b021302357f80f44293d729f5b301a9d9d60c80870689df1dcdee74e69a02ff030e06eae101feb8d301d6b1b103c2a90282ac8501cb032c0203ca026f0209022601fed4d309a9fa089bac01d6cdb176e8ad7503030127026402110203028003070106011a021f0187822ad0c7468d9802b2fcd709d999308a9d02bd030955c8ee04d4ff9724fc8a01bced9f27031301a99bfe14a7ed0282d3ca01978798078aa53be6d46f030801edf33f98ca3596e168efb33683ca14969001c3a7c906af031707b1db09d4f47fad02bef4f472af873dee01db03018c04bdbc7f92e920dc926b8f9803a2c06ce8ea29efcc5690d607af0300010601fed8b441eb8701d6d1920481eb1ef8b468939e01d7031e20be9b40ffb97ff5e359e5c547034729d988419bcd018083ed0d978c018b032c0480030a020c0122020199010e0119088003020480031a022e12a4a514e19e3fd8b4019ab4ae1b036d2adb980190fd01d789fb1fb19d68cc87029b032260eddc2a) (W 0)) (W 0)))) (B (B (B (B (W 0xd4ad04970333020902019329b4a702f7a25e8b02e8e1f704fc8302948d8402b703380212020c66a67ed9eb03cef28007abfa01bd9b990497035808800307020f018598d20ef2f0388fbb14dbad06faf801d284bc66b0ba02ef030501532a8af602b9fc6ab6c67fbafd01d183f90b9ed95487cf03af033202340201810223014c400301019ba7019c8c9c01e5ae950b031e0ec282069df402bcd3e45d84e301b08cc50197035903d29101acbb03dca001e4d1dd1703480180034c018003074003060edea903dfce0cee06c9d401baafbb0afe8801cfbfc97f032c0137012301160181030d0181030002bb8a019ecc8f03dc911dcfa82fa0fc03caa6d63f030b41030841031d41036f4103347eb4c9028afffe08b78a7edcd234b2ab72dcaa7d034c018103130200018103019841c8b801feb5e755d9aa02d3e09c0f031f40032409b91596ed6a859d419caa01eae3c602d1b4b83f030140030a020a01e682c44dcfcc019dccdc0289eebb0f031721030902ffaf0596840184a3f302b898b701cedfaa2f030441030401800301020740030f7f89db1f89d729b0ab04b992419eac01bdc2bb01d7030840030b028103000181030401800305018003004003667385b602d5db468f977ed5eb05b5b90180d7ec01afd0ce7f0329016502800302400308028103020181030802810300018003070181032240030616bcab03a3b1bb0b) (W 0)) (W 0xe6985f03250280030a0280034e01200480033c7ee4f7018fcffb0fc8d026cb9509d785129bdd3f0302011f0145015501029f0201d2020402220202f602320202ae01fefcc93efcc913cbf03ffdc97da9d0570315026f02800325020102020264020001d6bc8871ff0289d3b560cbb61703146bc734e088028bcad94dabef01adb1af02c70319088003346ab69b06c99e759292019cc3f502dbd8ea0197aca7019f0331022601d6b9ec6fe302e8cdcd01cce61703580207012306b9e90184f0aa0196fbd101a3e0d506c9e802fad79b3f031e021f02190212020902413ed7c402b7c3fc1498f234a0833fd8c46abcc25f035002800304026b026722bcb60184f3f502bd88a055e79f019a8cde3d03240262022b0feea8018ee4ef08c07f8bca0eaf8a01d3030005eb509101fed6a632d7c3530302023201fee78110e2b741fe96019e88ac4ccaca570301800480030555d9b437bf3eb7c7029df0a20f9da83fb8c702fdcdb902f703019004800379018eaef37ed2c801ad96ac4180834b0304020904800315010a010101717f95d31f95d3018ef28044921fd692019ed6cb770324048003700201d0020402050480031e020a021902140201b30274020002030200020c018edaef06febe7ec201fefede4295e30fb2d509f2dc7f030183020802fdd201ff81d601d78f917bfed841fe8b1f030204800304020302060216020302)) (B (B (W 0x3030280033b1eeece0eeeca01f6b419edc302d8b8b90189c48501af03490481030004800308010808800300088003080881030601fec5bf3ec5bf1ad93fc6bf03bbff8137030601ff8b8f04b5b30ea68b01f7e89a4703180480031308800301020f088003060281030a048103160480033b048103180281030a048103435f95c002be9a1a91ba11cbcb02d3cfe101a7032d048103221eef815feac102ef8533dbec0aaaf302c6ccd301e70302028103100480030102011791fc1f91dd1fed9855b5c301b1aaef37030d02180280031704810300028103080281031c028103050281030134c69201beb0b20282fcc601df9cd158d8cf5b031a01feeca2028aa6b53398ca0b03090281030e0288d20388cf1a87c07ee99002d3bbed37031d02010480033b021a0401020202030434020a0481030408810363088003001ef9e051d31fba9f02a3a6d202d39e9e018f03003edfe501fee08501e4bd02c1cc018eddbf02948ac3038f033c020202000b96dc0f96af04a3d001d2d9a801dcd0f155c18f0397031c0215020005998106e48617ce916aadba01fed9fd019703000113020f0210020002070202020f02110204021c020107edea6cbfaf0280f5fb01cb99d90f030f65af14a5c43ee5b75ac903adc0ce019c93ec03cb03130881030f08810300028003290280033c08800305021f02800305020302800302020102800303) (W 0)) (W 0))) (B (B (B (W 0xaed39261f447030402000204020802d1c214b9f301b19b01bda4b401b0aba93b0312018103060202028003010181030d0280031d0281031401fed7bf3ed7b706d7c72aa8a96199f822aaf315aef502e3bfda06f7036b0281033d048003019d02632ab1e83ee0f63ee2ae2addd501bdc39b02d2ecc2069b030204810307016701fedf8c05af9902deeb01fee4eb0498fa01aed28b01db8b06d6f803df032801bedcdc55fd917edbac589fb97ede9c56d4eb01f3032704810301010301320267020801337e81ce4b56a2c001d5f8e441d8800387030b02030480032904810305048003150280031a028103000480030402810301a70fd7b13ef4d201fef4f21ef5b03fa39e019ccd9a01d7031001febcef02bcce01fec2ce01aeafee5303140281032e1ee6d04be6c01de4ff26c8e20180c19502d2f7fe5f035f022c020a3eccf501fecd951ecdd314cba612bdfe02aa80bc72bcae02df030061fde93e8dd87e90d001a085b402efa7dd37033001800357011404810316011c0185b509f9cd35a10183ebd15e8bc157cefc7703460fc9c312c2a069c7f57fe5e8018b030035da01fea99b1286c868d0c57faa905b030920c89d01d5fa99028180e743032003848201d5d2a50280eced430303d7028003021ed59a0ed5964dcafd4fd4c41badaa19d48f03b1e5f701bf03033f8e801f8df9019cf9c74dafe1358bea0f9e88019f03) (W 0)) (W 0)) (B (W 0xf2af4aa21fb2ee028bbdf1019eb3a702af033102320211021c0135011f021c02000202025d0203020702360faf1f8fb354bbe839e0a562fcba01eac3a601af032b03fec89753f48c3998c961ed822b0305020e048003216281a603fe88e101d48bb14e89f61b033901c6b0ad3ebea2029b898a01ee893fbfa201b2e2d8770320018003050ed0886acbcc1ef08803c38e9717034b7f89df03a0f201a9e0d0019ea9964cebb401ad03090480032602d3efb702d3e2fe41d0be0183a2c61b03070480032a048003180f95c601a9eebb019eb78120defe02f7987d8ee602b7032904800301ec020302800301be0497c402d3edf102bcfefd019a83bb4d034102200280030501b5c5dc0183d89c0280d89a01b4b7de018703084da7ff038ab9c0030306021502ecceb509defb0193a3d225030409d1b302d3cca102bcddad0199e1eb4d0315021602323efc8950e7b702859ac70185a1ea21acc105aca15f031b028bc8e401e2e1c505030104800332020e023e0480030801ff88d11f84ca38978671f7834297ba37a2f303ad03490122028003017edde4028ba9a601e2a2c913035202800301950206014e02723ee18b55f39402f8bcb61baed31b0372028003000480037f0280035602090280030302800320028003160201021b08e89d3e92d901d68bd401feabb701cadea32f032702800340024702180180030f048003380480) (W 0)))))) (B (B (B (B (B (B (W 0x232931ea5b853eccd7fa2e501accbcb01bcccb003a1f301ef03021e90d0028af08c53d7e54edd01acb6e33b033a02d5fb3ebcc501a9caf002db88ec270303028003018401030480032e0480030101010280037b0280031a048003070280036e6dd927e68403afe0fe070319028003090280031b02143ef9bc0fdfb501fef9dc08d6cb54b993018eabc426ddbc01ef030702e09401858fef7ee0a4019de8ed04e4aa01d6aaa101b703320219020412afeb01d7f0bf03033c01fed0f053bee073d1b901d98bb1018703003eb6cc3fb7cc02bdb8bc02c1919927030702050184e4802997ec3fd9cd0195dca301d2a7e20bea6f0320015409dbc51f82d37f82e3019eafee0185b19d38a4df2e85d3209b9903f7030102800302048003040280030a0200022302080480030029bae17ed7991ed7997ec19b1f97d802d8b2a934c9d801bf030c02010201c71ee5ae07989e54acc102859eb601beb0a7018088d35f0300023e02100104011102003ecdcf1bddcf7ecdcb019dc5d702b99ad134c08a01bb034b0fd0e202d8bbf532e7cb4303000f97b701fee5be02d7c99f32aea00187031020a4f70481b78f2ea9d4019593c4028703132092b4048192892e97910194eebe018703110205020b2982c87be6b81b97e701f8f09d69cfbc1f0329020042929e0280fcfb01aba8f318f9a10f03020280030502020203020c01859ffb54c3) (W 0)) (W 0x302028003000181030e7f82e10cd19b1f82dd20ceab01ada8f01bd1da01a9d88a02ef03040a88e90c9fd01ed1921aeec401e0b5e46b03060c8ab31ebbf52087c301ace2881ac48a01e0b5e401af030d02810313088103060481031701ff93921ab086019fdf3f938a1285dc58c7fc27b8fa01bf030801fef1811a8df57dce3ef0f911e3cb58a5eb2796e901aff7db02ff0328048003010202e00f85fa028187fa01c689ed0b03110202020302030205019a06d1893ed181298703c2d5b402d793bb01b70300020406bfc83ebfc017c603c2c3f302d6f1d3370308020a010101040102024f1ed3c20ca280028bb0e401e786c373d8a101ad03191ebefe0c8dbc028b9ca001e6f1ff73af995d03060480034b01fec59d658e01e5a0bc028ba29258becf04cc863f03220f94e43f94ec018f9ec31287be42ac893cb7ae58c9de27badc02ff035501fecaa61ec69f02dfd87ec6af029ed9dc71f3fe2bc38801c9e302ff0300048003360383fa7eead1029efdfe73f9ac2a869e03cf913f030a10ef8d3eedf407a0e701feee9401eaa4bd548cbc09d08703bd0301c20105028003070122010002b6be7e9d95029eb0c2019ce4d201d589b10193dfd377036803feceed02e887019dc7e438a4df01a9030f0114012a7ebca303febce36cc2ed01ecbb019fa1d167035701feb28301aaafe22493b00184dcc601b197f04ef9ec7b0342)) (B (B (W 0x1f0301dc14b48801fecfcf01ff99b801c5a2e14b03018102dd83fb01bc9baf03031d028af7bd0eac982bf801d6a4f655cded01d9d89b019f033d0255021e027502360201840480035401800300020702030212022e0201028003007f89c91f89c9019cf5ad02b9b638881fca880195e1c67f0341010001810319011a01800301a401547885428af83ef88d02c29df905d7e801d58c0198f2a602bf034a02800303ca011e015904800300010301077f98f627a39e56bada42abd612e2ad018ead833f03222ab4f03ee3fe7ee3fa019f8ddd028bafbc4d8a990397034e02800306020b01aaf37ecdf234cc9102cdec0397e58801caee02db0301ee3ecdee1f8ded3f8db5029c95a510a2dc5b030a020502172ab7f520b0b41ee6ff019f90e24d8d9e02d2f8dc02db030604800319012e012504019604800301048103000281030302810300028103000281034c0280030041f3d206e0e001d6d9f454e4e30ad4ea03a986a502af030d04810308048003206ad5f22984a201bd88e607030004800301028103000481030001d6e6de54feb702fa91cc07030002810300048103090281030002800329028003000281031d7ec78504b8d6e65de7d40703030210048003573ebbd30fa0ad01febbf34ed0c401acffbc25cee2029cee9503b7030006d3bf7ea1a226abca03fea9a155c38611ead9018cbddb01bf034b0201b60101a601) (W 0)) (W 0))) (B (B (B (W 0xff3a70f8ecd27a4f601add2b64eb2ba01a8f5987703029c048003061efca23efca001b283ff2792c901adc0894e8de001bb0365010a01180104013b023002373eee827eedfe019fd79e1cbd028bb9c001ad03110280036b02000214024702018c1efea84faafb4dda9a50ccf7028bc9ea3b0301a72ab0943edfa27edf9e4f8bf13ffaff5dedfe028baae012e9b403df03033ebcae7ebcaa4ee8fd3fd88b5dcb8a028b87ec01e5d38403b703127eb4fa1eb4fa4ee1cd02dbbccd028b80bc1294ec5f030002113ef2bb09c7de4f9f8a408e9820f65e8197028bbdf901df0353028003000280036b02300230024e0481037402810329020a0480036104810322088003020881032c78c60ef8c40280fac401abe2c8330304048103083ecaa74aa41eeac401cb95f103cec9ba01a70315088003030480032f3f84c80f84c8279af126b2c101adc8b127ebef0185aaa92ff5d902ff03013ea6d64ed3a53fc2b302dbaea55db5b2028af29401be035e021e0280030301800350011702310181030a020c02810316400319021102190480030a021002110202027701126dd24280c53eedda53b3ee01cad902da9da60cc1b701ef030020bbbb1ef286289e8402dbf9d901adc0f705978d01cf03330157021b02060202020620cd9e01d682c601a5ab9413030f020314a0b41eb7fb029f87c503fb8de40293030102101ed895029fc7f9) (W 0)) (W 0x985bd4b40f03013ef1cc1f9129d49633dfdb0185a0b840b1d16f031b026f74bff601c6bf0ce58903b6f4f4470315022e018003000203020540037f20a7cf10efb802dbe5ed01a0f2a759030640036a0180033d64add601accb8128eae101e8f49302df9acf1f03010157018003080280031902800301911e9dca01f0b425ffdc028ae98c02e689df37036e02800301e201190202af02000270028003050202a70273018003019209c99801fe92bf1e92fd01fd9ed301afc3c81f0303020040030201fed2f501b78afa1eb1d050d7c42703011aa93e9b9f3ce3a101a3aa8f048ed2ed670301021c3eb8fe02d1c5ca5bea8f0184dedf0f03190217020002350202021802030206020302210211021101800300025501fda38c348aec038fd09012929a270302027802270205b802040201cd02210203027b01001fe6de0bf1825ea2d00184f7f1019df9e51f0355020c0201020c0201d90200026502010201c5020801febed602d88401fec2ce1480fc03f8e401d7b6d531ba9801fb030401fef4df14b78504aeed01d7ecde31f0a1019b032606ffe129d1d109c1a003b0bd8364c4893b030002019909b0c701fed3b37890c15e84f901ab8dbe5b034602040201b7024b020902080200021d02120211020f018003030202040602010214020a020d0204023f0208025d02030227020602ffc90effc30ef185028bdcd5028181c3)) (B (B (W 0x93ea2487e00281a6ea3eb5f73d030801051aaeb8148e7989cc1ab302ae80d104a2a001b703030880030302031aa49f09f57d97ba109a02a9deb176031e018b9b3fed9401bf8f01808c980ed69b029d030f010b013104800337020402000786ac0bafbd04838a9f178ac2028d031502160201020a02010208011301067f8ef701d2cace7bc4d923030834c9970d969102d3fcdb019dd7e902ccd1b818f9da77031a14a0d547c9d501cefe9a06e9a10af6aa3fb6875f0314020402341ccec77efe840cbdbb54aaac018180850184c1de770301018003080180035002019502300184cbd939c79e34a4960494b5a22d0301820200428bde1cc9c031a9bc01a9d1de02fcf101f2cf8201b703010245021b0180035c020a16eb911eebbb01feeb995e8201b083a53d033d4da3c404cc8ef9030301940185988d01bdb6f228baf60a93f904b69960ba842cbcf201f703590480030407b6fb1fd49401d7dbea559dd42cbcfe028f030604800301a301a9cea801859b9902f5bf028ac2c747b95a97d101bb030f02130efdc007afec3efec21ac78403d885993b03130104020545fc47fb8a0185878622c4e27fbab276ee8901db03260240022c7efe950cbdcc54aabd55d6c22fd2d6018598df5d9eac01ef0312021401eb99e332c6f416d3038ef0910f034c018003060180030e02130234020313d5f7028af6ae55bdf303f3a1c5018b) (W 0)) (W 0)))) (B (B (B (B (W 0xb4b441cf84018cf3df2f031301fee1fc01d2dcae03de8e2a9dc136e59045c1b401af030441031340031f5e8ac41fd39b29dbd33ef39f04bc81ab37031e028003000181032501800320026e7ef9f455efbe5f96d601bdf59f3e80bf019703510204024701104003080222018103241edfe5028fd21fa0a4028baba702bce3fa1f03370104028003167ea28421f401bea3b87afdd35abcf401efeb806f0301c227e001bea9a43ea7e80587c355cbc30283f5f80295a8e701bf0341038dd31cd9d87f8de30ccd9a01add59a0ce8b578dfff01bf0301a4048003293ee39f7ee39b20acd004acf702bacdc169f4c501bb031d04800301eb018103020181031b0180031419e9da5aee41ede13edaf605bad13fdbf602bddce6749b9801ff032006ffc938e5883ecd9e02869c8001aaa3d738b2be01dd03130206020b2082980f81af068ae103b7c18c3303030201c60201022302800324021e02020203021c010e7eccb92095ee1eccb909f7fa2a9ea62af6a279b7ee02b4d4fb01ff0301bc41df847ecca102a3e885018cd5be1ae4a501a7033601fecdda41e0c53ecdda75b3b93fceda019495e628c1ef7f032701210481030b0180030f0481030004810331028103090180030b040707c49605b4e9bc01afd7b7070301018103000281030e016d0201a801800301a0010901237ec09e09bfc92ba2863ec09101d6b98c0eeae867fb) (W 0)) (W 0x4020502111edde01ee5d87ee1aa03e2e8f00f032e0189c73eea92088dd4029ea593038fd0f92f0304020202070215020402270203020102010214048003363ed1ee02e2f69901ffa9d57dfcf60f032c07ccf63ed0940184fddd7fd0947f8fa4019b034631f43fa3990185d0e20180a3990180b5ae5b030428c33f99e80185c7b1018099e80180a2cc3b031f10b3b97eb9f5028b95870280b9f50280d1e4029b030858ae1ed4f41edcec03e2e084170308020202027f8cba1f8cf442a3d93fccf43f91a63b032a02280205022c026f020702010200021a02080208020702067ef5970185a1df25cedc0281c8b3018703030217040b021f010206cdb4029e869658f3937dbbc201f8cfc10191ace43f030401150880030f029df4a910eba601c59fd43cace402c0cda91f0304010d021d01fedcc3028bb5d34d81e31303090ecbf70ecff3029e86b6028baae8118fc001f0d1bf3f0300020002010216028003070206018391da7f85d9329097028185d90cefd53703110221022e02028b0101c007f1a3028bc7ce0eeadb7eeaca33f9ee5e8b996f0313020c6384a17e9fa51feae732e3a4029e98e60296c3963f032c77e058ac028bb5bc0280daaa028192ce3b034d02000280035601010280031a01859ccc1eeec446dc9a11e4a2018db49101d8fcf001bd0306021b020b020501a2bb964889029e80e711efb70280ca872c99)) (B (B (W 0x8800302048103130481035e0881030a08800328048003140cc88f3ed2df01bd97d32ace991703170480030009e1f61f8d8b01e9972fcff20196bfc2158ae855f6f901fb0300023b048003010480031508800302088003485682019dbdd46db4ba01c785f3270355048003193fa1fa07a28230c1aa359fe420af9801b3b989059703000880030102500200021b0230020c0205021075b5d70194eebb01eaddf76ae5b81b030a02180201ba01e7cc3f81c41f81bd16ea9a0da7e834ffae02b1df8329cd9203df030801e8b13f82a90782b116eaff36f6c46a80a8028891f103de03300149020e0281030004810317020e048003000481030202800301a42ea2887ea0cd53cd8238f1bf028aec8f01e9d4c077031002000180032e3180b401d6facf019ec8880e96f9018703010216020c01d6df91019e918c02cbe7940dfbbb0f0312020c40030a0ac204fe9cf13acfca0b0318020302808809f5ae31bad701d7c201ecc682028ce099029f03010202020c02800322018003018307ca8834a49f7f97eb01e2d547f0ce01b9f4cb7703060202c42cdbc601d3b1ec1effd957cc1fc098019ec0d13f032d0180034b0298b26fce2ccbbd3eefd6029fbd3ff0d602bdf1c601df030f010e02112ccbcd01d3a1f31eefe047d31fb09f019eb0d86f03230180030e0108020a0107021d01013ebdb101d2eed00184e29a55cfba5cf9c167) (W 0)) (W 0))) (B (B (B (W 0x1a5bdd3edbe508cab97ededd02a6df56d5ac3fdce502ab9de401ff030e01200180030289010a010701030101da048103010281032d01320180033502420281030a04800305028103000281030a048103192795e50185a5a872aca70703073f8ba30990e220d4d30294b693470307028103027eaceb12b7ea04a982cd4503147e92c31fdcd0129dc204a8e8a53303020280030c0281030f028003063ebaa019b9e22083d004a3b1ce33030001800302018003010181030d01800310018103030281037c046b0219023b0481030504800300048003000480030e028003050185b0e00eb48a3f8b861a8ac801d8bcaa01f1031b0230048003000480031e01fec4cf6ac2d601c1b001f88ddd63030002810300028003020280030104800302048003000480032e023602dbcc8d34c2a903838402f0cac42703040480030e02dbccc41ec4f20184ead014f2ba5495c901deaebd03ad031902183ed6cf028ba28c69a8f40dcb9c029481bf0197030004800300048003286afecf0fe5833ef98c01bc89ec2b03000280030d04800314020202092bcb028ba2871fdefa01b5cada0d9fc801e5dbf202af03000185a5dc7f808a09f4986afbde5da2f033b8c003970328048103030281030304810300048003000281030104810301048103000881030020c8e709f3cd41cddc03c5c083330302088103060481030c11e901e8cb258bb50f) (W 0)) (W 0x5201340880034a021201ace1dc259dc50f84e001e597c00193031d01feeab4018f90f77cba94018ff4b207d29b2f0302021f02060212010001fed1be519e69e8f952b58c7bb102dbd2d601af03120104021802180baed80691c6039e9bda3f94f378dda62f03220238013c06ded10482e2c519f9800b03123eeac60efb9001afc78f019aa4ac0eface31ede85191872e9ee502ff0334022901040241028bbcef0bab8e0295b0d406f9a913c7a5018f030701080480030502290280031f0101c834d6a50184eacd2e85e501b9d3a702d5dcfb570302cc01feb890018582984da0c3018fb6f124f6fa2f0301e30112400301e4013e02413ee9cc01ebeee108c7c3018294976af0da2fcab001cf031f015f7ef3a902b5e4a16afaaf16b0860e84ed029d03130254013f01019301710102ec010101010180030c02800300010001dcfdf601bcb487018fa5b315030001350280031202620201980213020e020102039f7ce402bdbbe9019ac0a707034641035a0202894103018d0102dc0203c002340201910224020302710201800280031b0101cd021e048003000270024c0201900241025e01100101800111020401481ed69b01aa80a43ed7d702cb93d952ac9e01e50321012e023202010201d102038a02010246022f0107010d010b2eada07edbf35be31edca554b0be13c2920397f3a10286d405bf03021eccb306ccbf1481)) (B (W 0x3053ede9c028e85028ba9da02bce2ad018b030201fefbb7538d29d1b103b5800185a0f8019dfda1770330020192020929a6ef06d0d4028b9c984dcea71b031a02000480030a02170207022e06e89d14d4e21ef08401e0f29d01e4b79b019b0301b103fea5ff25c119a4cc5690d5029498fd0197033602000aabc43eabc055bec20ed6d40396e29d0294f78d7703040a97a53e97a13e989a019faa9a02adf3ce01cae2f73f031008800306028b95b67eca8001fec9f805a9d305b7a141abe501bab5e606b7031f088003000206020f048003091ed7bb0efbdf028ba2fd1393fa02afe799670322028bd3e501889f3f88a705e8824089a7019982c001bb0300028bb4b568ef3ee8f711d9d301a9c1e13fe9f735b9e3018cd28f05ef0308088003100202020402018405db8f02ceb18702e6d2f90b0307020a0206020902023f98c11f98ba6b94f80fa8c901d79fe533f5fd04b70302b37eee951bf4ff07a0b33eee8801d6e7831f8ea568a98f03db0320088003018c7f8fb97ea0f534bac226b5a63303220480034e0201020a02400203022c088003080200020a0f88f4429be333ca0788f21a88814eb2e0028a90c77ce1ec07e7034902030212020d0205021e021d0880030c09d2019cdde00390a9019eb7e201be879d1f030002220206020302000201020801acfdc829aaf740bfab0184d6c50d978c019b030402dba5f454) (W 0))))) (B (B (B (B (B (W 0xb5861b033b018d8d7f808a0f80a924e5ae2a84e601b1e9ee4fcbea64f79e02ff0303020004800300010501fea8de1ea99c42dce702eb92e501a6d6dd370303021d015602800300048003029c020f023b029fd641c4d61a8bbc0980e501acc5e101eeaa8f7d0337024b026101898d7e9a8902acb502ac96b32b033026cecb01fec4a60de2ca549cbf01d68e92670345022e02281ec3820294f2ff26a0fc0197a5c80f031401800303020a4d9cc901f3fa02dbe6aa4fcba52703000224012b020b01310201b201fea6ea19b19529b2fb53e9e34396fe60db2094d77f032301477eecc53eeac93587d8558ba401a9f8f40188d3a903e6e342cedc01ff030181022f0201990280030401bec2ff01febda10191a5de54f59212ae8a0184e2e2019f03311ebbb87ebbc847efe602d4d89d73a9e101e9918502db03790201af0201020d02d4e0de41d6f00484239e9602c6ddfb01e303018702170ac0f30185b38501d2cd890f8da5078db32cab857b03030201a102600232024c0397d64cb416cd9301d5a0920289e8de7303150227020b020c021a021f0212020001bed3f70191b6d602cafffa45030e020c021c048003020201022c02000193d247e0fa058ee0c40b034e028003019104800350028003020204028003290200027c022c021e0241026c028003060280033904800377020202320200020101fea5a03ea5832df6bd02) (W 0)) (W 0x1d3b6f76a808e7d034602090eb4f733c3c101feb99509a9930184dae05ceacd0186bd9f01f70350011f024c01410102010f028003040163020f19aca413c98801f8e09d0be1a40190c8b01f03070180030901127f95890f95a802f5bb14d6f401d483de71e5da6f033401220204e903febf9706f1f47ebf88018e95c259998e02d503050180035e011602054ba802fbd78f028ba8b85b9cbc17032502120201025f028003570251020b02080207012901018302120101c50101010a02f6ad7ef6bd01fefcad0cb79f0bdb8901a980fc5f0328044b0201021b020199025802360201f620aebf10b7f408aae009d599019afb03c4dcd83f0302b704200202f401810342020606fa8f7394ba7efc9e0185a8ea45cec12599f108dadd7f034701fefa834f8ed43986f035fd8751ef2bf5b33f030f012501220eb4e934ed028b929f018bddcd4af4ad55c7f211f68501a78e9801ff030572c88c0eaec52ec9028b8bfb2ab9eb01ac8bc6738d9e01fd0300048003160222022a020d011001018a026002010205020102110201a0048003040280030c02071f8db40db3028beac76b94c90f9dc332ead65f0313020102380201b8021a01810303019fa8b63f808f6d859d02aeeb58f5f21f03054edaa51ec692028ba2c91dc00188d98a25d8c301b5b9b97f0300010202affc01feb5fc038486b23eb4f251bcfe469df75f030f028003)) (B (B (W 0xa13cdfea6d97ed1d0307028003000281032b01770ed9aa01feddc80184ff9340a4b2270302a00219021b0201db023e028003070181030804800304020502800304048003000281030104800316028003020101010e7effdb01bde401e9a1f401b187e3018703000181030a028103120181030501800306018003033eef8a35d28d34c38f5ddcf301b0e4d5370303088003000481030a020b08800307048103010880030601feedc33eedbb2abead25f1a602e3ebe204cb030004800305020902200280030001130109048003020281030c02800325020d3f8efa7f8ef63182f902bee3508ee801b7dffd039703050480030f0281030002800312048103030481030004810301088003070280030b020b028103160881030002810303028103000281031501fec59203f4925996ad039ec8971703210480034d04800305048003260204020f026902190281030408810344088103070202870eebd9568dcc06ebd7029bc906929a01eab7e502cfc7eb0797036a0481032608810305048003010481033801ade2b4039ec976c202dac774edad01a7e3f6059703007f8ff9018fe91dc201ecf010ea39b7df02e492fd069f0300021b19af1f99b347f21fd9f2019edaab01e6c5a404af03090200020b0103011b020c7f96f70cd6b002b38bc80185033a020002010200020601b28bd65b957f83ac04bdab018185ad74b6d3029f03) (W 0)) (W 0))) (B (B (B (W 0x304018003000281035f02800309028003370481030d02810308048003040280030b018103030181030001810308028003130f87cd09fbe901aba1ee01d4b0bd0187030d04810300048103000280030c0281031704800305028103190281030f028103010281030c02810300048103010481030202800301028003000281030e0180030102800301ea0480033504800328011414c1a703adaaf301fbb3da4303131eccd903ded9900184b7a707030e020302041ea6f303deb3aa0183ebdb01facfe40f030197022655c5f93efad77efdcf5b9bde0185a0b11f0301017402030202020191028003080181030106e49f1da0807eb28134b18503b0f8d479034c01810311018103290180030701810301018003000180030401800304018103060180030f018003110180030a4103004003017de8e733e7eb04f7fc9e19031f0180034a025202810315018103420206020f02187ee4a526eecd0ee4c456868901c39ef541f78512addc5a9e9701ff030008d6e402d4a214bcd301b3fb0fb8f2248acf01d79fe97f0304011c020c010f5ef7a13ea89402dbaeab2aa3bb02b3e32688ea01a898db7f03200180030f010101080142027002029b3ea0e21aa6a229f1d44e96f904debe8b01970301940204021101fe95f201b3e5e710aeb201d0b18d170302398af07ef6ad0ef49f11ede201859a884bfbbb01e703087f809a0efe8c09) (W 0)) (W 0x31f01fec9d62b93ab01b0f8d501f9c7ad73c38501970307010b01360200021d01500234011b37d37ead8c4dfbe553f2a101acd19f570341012205aab4f40184a18b03037b0101980201b90226021302220202010e0205020301800301a4010d01060130021b022d021d02050203021e014102fbb8a25cb9e80303160113012301320200022501fec5a401d7cbfd06c5ac2a968e01bc9cbb38a2fa01d7030701fef7903ef78806f7982ac7fa01bccea73986d203a703120201af0290dd13f98e5cfca4028adca70181a6e72f03171eedba079fe77eedca0eede9568fae02fa9c88058df203b7032f021002060213024f0204022202001fae8b01ada4844686b2018585fc01caf4f34f03010201ba0185a6c87f82e81e8bc201fcd8bb4d032a0116013d020f017801fef4db4287c60284ed53baef01d1da01aa83820acacc01ef0312023401282ac48101bccaae01e1c68f38fee00f036b0101fb0235012b02019902750216020502170215011a020f021a0235020402000203020502000201020102010205020c020002000205022502010201022e02000200010402800301c40256021a015e02800334020802100bf39302abdd7eade930cdb101afe78203fa859a3f03000280033902433f89b009a820d2e12adb9902a0a6e73ff2e515fb9703d7030c01020101840202860200020002350241012101170203020702000201)) (B (W 0x9801d79f9933f5d71f03110203011d011f023502166adbf514899f3590bd3ee5fe7390d00180cdd702ed030004800301be010a02447f86d8029e868125f1da2785c50f030508800301e002018c0ee784028bc28f3e87b901feface0fb6b916c799059e0301990201840201b5020a023a0201021002410480030002080201940265020f02170214020c08800316021706f28e729201fef2ae19f19d0282f6b218bbc73f030008800301a702030201024e04800301b002250231027e010807b9b17f87891f87c324a0c14a94af01b3c09502848505f50302011d011120f3927fabdc33dfd30281abdc0b9de504ad031020eba67fa3f033cffb0281a3f00b95f902ad036801720263020a024403959301a5b6a515933f969467cea074ecec7b03010204020008800316010102f4cd0181983ef5ce01a3f481028bc2a150c7a05e95ac01df0302022a013b02010119019fb5df01fedfde1edbde13e8e953e78a0293d6987d032c4fc3b57f98b50f96b509c5c029f3c57097c10189d3d201fd0358020c0205568cc902c0adc02ad5d801a7ce943c030902050201f2020c3f94900f94906c8629eaaa0fb4af0185b9f148d9dc019e969a03ef034402f8d202eddc01d5d7e5509a9e018593be0197034a02004099e206eafb01a1c3ff40ebe933035c0218388203feabf903e4cf24bfea01ca0318019feac77f90d254bcfa018192d306) (W 0)))) (B (B (B (B (W 0xdbbc0183e4d001858d895dcf9f01e7034b024e023e3ec0fe13ec9202b8df8d06c8fe71b48e32bfe26f0304021740037c01800311022740033a020d0201e504800301e10184fab7019faed501a9adc31ed4d401e0d6ed019b0326012e1f8ba40185b187078ba01a8aaf01a9e4913d91d31ac0e439aecd03df0300018597ba06f1d319f0e201a9cac43cf8861aa79701eac3dd039f030c0101b406d6e501fed78519d5f401a9afd63cdd981a8ca901ea8e8102bf032001fef1ad19f09c01a9c9fe3cf7c03090e21f036b01fea2ee28f8e802abd6a00184c8af01c7ff1f0351020e02110200020002040201024a024b021b0100020406e1f00291e201fee29001a9bae13ce8a30181c9883f0301d83f92da0185b8b40f92d2019effb8079ada6bd48201be03260206021102000205021e010001040101021c0101020202070204020f02070200021202191f9dd601dbe3079dd20a80c001f99fdf01859ec401cf032c010402090176014a0204022f0101022b0213023f31e601d6eafa08fca413cc89039d87a93e032b026c020006e4d50294c701a9bdc63ceb8802bcf6881f0310015801050b9c7f84fd35839c02b18649d1ca6891ee34808601ef030601050110010c0fa4a66abc9454a18c7fc0cb01d18f9518d0a301af03000102db0232022302f9e702e8e4bc07b9e40291d4ad0f030b29c3820385fd02e8f0d207d2900291) (W 0)) (W 0xb1b79903abe9c34903290102855e83118fc902da90de3e81a6170302880280034b3ef5d0028bc19676f6b706fdd05cf69401c7031e021341036f02042095e708c3fa01a6f653e6e52ff18d20cbf90281b1b77f030a7ed2cb22c9e402bd95b0019a99ee170321018003000203010006a1b47eefb00190929e44ea56a2f46b03017ee5ac26cbca09d7ba5dc79b0186ebc6548df401b703003ec7e55ffba77cdcf3018a97c913ad9c71beff770309018003027efce004aad526e2fe09eeee12b3c6018bf8f85f030605ebe87ee4e03795d601d0ee019adca93703093edcce7dddd3019dbba033965486a41f030128bfe44dbabd0388a3d70198f41703040684910efafb3efbfb26e3a709ef975df6d501abbfaa01fb030502800302028003020281030504800312018103010281030a0281030804800300028003080181030608800307048103050481030102810300021d048103010281031102810313048003021eccf82098c64e9dd114b5b101a9a2a51f033c0280030181021704b8890f88863f89860feded26f0b209fca212c0fa018c86ac01ff03157f908a1f908620dbd44ee0df2681ee02bf9601d6a0a202bf031701030281030c028103340180030e1ecadb2096a94e9bb425bcc30ad29901d5daf73f03007ef9811ef8fd7efafd4ec9d625eae502a88d01d6899902bf031f52b43ec5df019de7924ca9b005a3ff03ac)) (B (B (W 0x30a020d2fcba374c5d3028195cd39df25f1800b87d63f032f010b5f8cd30485dc0482a1a701e5e5a34bd88d1685ba3f0324010e088ba509c7bd01f6d7bf1699d44be4c452efcd01af03330280030b020219eb9f4febd402d49e8919eb9f0fd1825c979277032102140430010d023403f0e101daf9c534c3f002be8fef7ee6ec01ae03050180032f019ffe9c0184f29f4597c73f8cf8330318021d01800319022c0206028003110246024f0200021153f0e001a494d428d39503dcc0e5018b03040184c79601a8faa07dc6e102c5ec9c2da6973da3aa01eb03170211021f6a8c8725d2a3089f911fd8eb43848e02ffa8b45f031540030a0180030b41030134bbd30e9ff201fea4902cc19f0184c5db02a881d101e703030785bc7f87cb12f9d2168bd54298b072e292019480e803af0301dd0201820201c618f0c32eacae3eaaf755bdf91eabb203f3a1cb5f0302877ed6a401fd98a905a7c916bef234d48670e3c75f03029c0280032c04800359028103220280030e01800312018103050181030002800301ce0118048003030281034b02810303028103030280030002810308028003000281030b028103000280031f0280036c0880030001000481030504810301028103030481030001160481034b0881030508800301048103000100028103110207021f048103001786d505f61f85fa01d686e34e89f601d2b8b603c7) (W 0)) (W 0))) (B (B (B (W 0x85b00185b201ad8ba31a84bd1abaf249b3d001ef03019b01800300020c028003040280034a7ecd8a1ecd8a42ea9f01fcf707e9da2182831f8dc902b3c6e101c4f2c103ff032c0180031d01d6a1827ea9e646b9c56689e2019db0c841bacb1f8d9b42c79101ff030306f6ff04b18d019dfff04289f3019ec79101a9efc302cf0307028003140180030e0220021a0ef69101b7c17695159701859bfa01a7cfc03f030302800305028103020181032e3efa884fa6d73efbc0028bc5c6270301020a4103000181030701810300028003019541030010b10984c901c1bf02bdd38102d2e2a737031901320180031540033c02280201b601e6b70fee8c7e8aef7f89b63491f33fc9f001f3031204b2bd20c1e769ef837ff9af63031603ffa4208ece01fec5a16988d17fc69601d30301e601fda3ed6ac0850180a1f043030801fd9aac6aad83018098af23033301d6b7b302819fb403030601d6a3d5028195c503031901fccdc56993b57fcbc80183033a17e50e8aa901c8a3ee02819ae617030c15c00e888401c8a1c9028198c12703050af90dfdbd01c8978202818dfa17030f0dbc0e808001c899c5028190bd27032905eace6486857ffa97070302b62ac09702ef9d69dce17ff09e33031a7f98d43ed9a30198c442abb77f9bc401f5cb57929319c503ef037701839fcf01fdfeec01fe84cb01adf1eb33035a7de1b101fee5f201) (W 0)) (W 0)) (B (W 0x9a83fe070301ab022002080200021b3aad3ebab5019f93dc01a9939f01a1d7d302a4d0e902eb03190200021e02030205020002040227020e021f3ea4d0019efdf701a8fdba01a1c1ee02a4bb846b032201febbfa0497a802d3efbf019ddda54da49201b903018201ff93a903acb03f93a1019eb4d4024ed2ee01dd030d07a5817ef2e402bdb5c90198c747a6c001b9f4cb77030607a6a97ef48c02bdb6f153eaea019ec0f36b031801ff8392039c993f838a019ea4bd2987bd22e6d05cfaa605d70302a30203028bcd8b3aa2e43480ec01add8e2028b03000200022c3ee4b075a6f669c4b602dcf4a2028b03660279022c04800311020f02800301b73aabf901b5fa967f8cd40f8ad45783ca6b030a020e02120254023401a99401fed3e92cafd03ed3e90283d03fd4e902bdd5d903b7030f0180034101ff8fbb5ac7953f8fbb02bfa24090bb2deff601d703010201927ec582208eb703fec5c21cf50aba8f01b2d1ac3f036c03b09f987ec18b359541d3eb019da5dc3b030b0209022d088003070480032a020c020442807f97ab1f97ab6f9e1fd7ea6ee2e8019ed8a301df030f0f81d30781d109d79f0cc18d5eaae001e1c7c401bcc7e803cf032e6d9b01c2ce3eeda3029d8a3feea301de849d02bdef93039f031d010602010211028b9ed701a8c43ed3990283803fd49902bdd58901af033502300207020002047ef2af1e) (W 0))))))),46351,⟨[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4],#[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44]⟩⟩

private def factors : Array ℕ := #[19,43,47,61,103,113,127,151,191,257,281,383,487,563,607,617,751,761,823,911,1031,1213,1523,1531,1811,1951,2063,2251,2467,2927,3061,3571,3643,4111,4127,4831,4933,4937,4943,5503,6007,6091,6121,6143,7243,7283,8191,8221,9007,9011,9661,9871,9887,11467,12241,13183,15493,15583,15607,16381,16447,18047,19423,20983,24251,24481,24571,26161,26573,28387,28537,28927,29131,31231,32887,33023,34403,37087,39503,39551,42787,46831,48767,48991,50263,52201,52321,53147,56773,57073,57853,58271,58367,65983,66047,72031,79087,79103,91621,92957,97007,97927,98047,106291,115823,116447,116537,125897,131063,131071,132071,144061,144103,144167,144383,154591,154723,155383,156691,156971,167863,183487,185683,190753,193757,194911,195071,195967,196583,207517,208807,210943,212161,212587,233083,249727,262111,262127,263071,263503,283111,288383,294751,296551,308101,309823,313381,313931,315967,316031,316391,335743,342347,366787,366973,374771,374783,391711,393143,417271,418303,435661,453643,454183,456607,457087,463291,466303,493123,499423,499711,500167,500953,524221,524287,528127,528383,550447,566911,576031,576671,576703,618823,622477,626761,684037,699007,732967,749543,770047,780287,783421,783487,786271,786431,913063,926581,932303,932863,1000333,1026667,1048447,1048573,1052287,1132447,1153343,1153531,1155071,1178641,1236727,1237441,1237783,1244953,1253521,1265657,1369183,1397761,1495231,1568767,1572607,1674271,1685503,1700563,1742647,1816831,1853161,1863151,1864591,1864703,1983103,1994623,2069503,2096893,2104567,2112511,2113471,2473453,2474881,2478403,2511043,2511407,2664967,2795521,2929603,2942503,3079627,3100127,3120643,3121087,3145327,3145721,3340927,3348481,3401311,3729181,3995647,4194271,4216063,4226297,4499863,4534471,4534951,5591041,5863807,5996527,6152191,6291437,6433303,6681511,6697087,6749383,7109183,7313407,7401091,7995391,8377087,8454143,8999383,9059551,9228287,9239071,9431761,9489631,9943873,9960217,10022611,10039123,10098943,10108927,10124287,10659871,11184127,11737183,11961847,11992703,12474367,12581357,12867583,13363711,13393927,13394431,13605247,13605863,14218123,14626813,14810623,14915203,14941951,15990781,16426687,16777183,16900087,16907767,18285307,18863521,18932503,18957823,19799071,19886533,22368223,22368253,23923693,25100287,25161727,26612527,26726047,26726911,26788351,29833471,31981567,33292033,33548287,33554167,33816511,36238303,36829951,39845887,40356223,44728351,45083263,47080063,47964541,47970751,49209343,49217527,49930303,50145301,50200543,50200573,53452093,54001663,54420991,58379263,58424383,59301247,63463423,63926143,63963007,64121983,66572383,67108351,67631071,73731967,73813951,73924511,81001471,89456671,90166183,93945667,98435053,98554111,100646911,100650623,100663097,106450111,108829387,108841951,119319203,119535607,127860223,127926013,135244201,144953257,147847807,157878271,191389543,191888863,195591937,196870111,197096191,200800771,212900221,213807007,214059007,255850591,255852511,262779067,270488401,289905631,290257567,316874563,318184543,383766527,427616767,435372031,468058111,511442941,511703623,511705021,525653761,529793023,532610821,536866807,541048567,552351511,579811327,590610431,636452863,636484417,721329463,751566847,796926007,805304831,1023279391,1023410041,1024339207,1059584671,1073733343,1262961151,1272750343,1272815743,1272971263,1275065983,1374913543,1442576383,1506561841,1534865407,1574961151,1577046271,1610283007,1714552831,1909145983,2030764543,2045763583,2046816223,2046820351,2147205121,2147477503,2147483647,2164194271,2885156863,3153539071,3154110403,3406403551,3421110271,3482753023,3825139711,4091543551,4261412863,4328456191,10103689207,10280062201,32732348413,68718952447,203166912511,441843891487,549686607871,883687782973]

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

private def decode (s : ℕ) : Spec :=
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

private def state (p : Spec) : MathFleet.W114.ZeroThree.State :=
  (p.root.level,p.root.lower,p.root.scale,p.root.factors)

private abbrev ZeroPassed (s : ℕ) (cuts : List ZeroCut) : Prop :=
  (runZero (state (decode s)) cuts packet (decode s).prior (decode s).before).1 = true

private abbrev runM (p : Spec) (zs : List ZeroCut) (ps : List PositiveCut) : Bool × Position :=
  runMixed zs ps packet p.root.level p.root.lower p.root.threes p.root.scale p.root.factors p.prior p.before

private structure CheckedZero (s : ℕ) where
  cuts : List ZeroCut
  passed : PLift (ZeroPassed s cuts)

private structure CheckedMixed (s : ℕ) where
  zs : List ZeroCut
  ps : List PositiveCut
  passed : PLift ((runM (decode s) zs ps).1 = true)

private def C (s : ℕ) (cuts : List ZeroCut)
    (ok : PLift (ZeroPassed s cuts) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : CheckedZero s := ⟨cuts,ok⟩

private def M (s : ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : PLift ((runM (decode s) zs ps).1 = true) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : CheckedMixed s := ⟨zs,ps,ok⟩

private def Z {s : ℕ} (h : CheckedZero s) : ZeroCut :=
  ⟨⟨state (decode s),verifyZeroChunk _ h.cuts packet (decode s).prior (decode s).before h.passed.down⟩,(decode s).after⟩

private def P {s : ℕ} (h : CheckedMixed s) : PositiveCut :=
  ⟨(decode s).root,verifyMixedChunk _ h.zs h.ps packet (decode s).prior (decode s).before h.passed.down,(decode s).after⟩

noncomputable section

private def a0 := C 0x303c0201a70101882f03b901b2e7c42e010204053901ca074a0025 []
private def a1 := C 0x12f0701901b592802a901b2e7c401ae010204053901c907500025 []
private def a2 := C 0x51470301ba1202dc6f07f622cd806d0c0402015a018807500024 []
private def a3 := C 0x1501980303812702c76f07bb0fffe05a2e0102040c6d074b0025 [Z a2]
private def a4 := C 0x301b12d03fc0c4d1a01f402cbf82e010204053906360027 [Z a1,Z a0]
private def a5 := C 0x2471b01c50301fe4705f002cbf8010204050c3b06320027 []
private def a6 := C 0xd470201d20305181d79e00c05040227052b0028 []
private def a7 := C 0x188500001d001d80491750bbc2080806d28042747018706540023 []
private def a8 := C 0x9440001a84d059c750ea520808001886d05102737018701ae08750021 []
private def a9 := C 0x21018e1302e2018004e9750d9d79f827100504192e063e0026 [Z a8]
private def a10 := C 0x13904019b0106c301ab11df01ffffe001ae470104283a6d01c908700021 []
private def a11 := C 0x1d770c02c80706bd01ab11c23fff806d3a2804012e4701ae08690022 [Z a10]
private def a12 := C 0x72b2376060692018810cc3fff806d2804012e4701a9075b0022 []
private def a13 := C 0x2d4e0201c608089301c315fb208080470104283a0188064a0023 []
private def a14 := C 0x301d33104c0070691018810c5208080472e0104283a6d07560023 [Z a12,Z a11]
private def a15 := C 0x18b2b007101b609cb01c819de17bbc0806d3b28040147018702b608730020 []
private def a16 := C 0x1b62a007001e009a101c818ee17bbc08001ae6d3b280401018702b108770020 []
private def a17 := C 0x51019100038001e2099f01c818e122cd806d3b280401470187075b0022 [Z a16,Z a15]
private def a18 := C 0x2a01e60304dd1d08f101c517e70f9f8047190104283b6d07540023 [Z a17]
private def a19 := C 0x1f02e03d07a509068f018810bb01e2802e010405283a063d0025 [Z a14,Z a13]
private def a20 := C 0xc06f15311f101e50484750b9406b8010304051005250029 [Z a7,Z a9,Z a19,Z a18]
private def a21 := C 0x1b300001854b0b9101e51df53ed4ec6619060201003701ae08550025 []
private def a22 := C 0x185421c01b2010bdd01f51fd501ffffe0018737000102066d01da085e0024 []
private def a23 := C 0x523300018101850c9f0291218701ffffe001873700060b6d01e7075c0024 []
private def a24 := C 0x521c154a020da2029123d701ccb082018f3701060b6d01bd075c0024 []
private def a25 := C 0x2534170185010ee402bc27ed07ffffe001ae6d0b0601003702a408650023 []
private def a26 := C 0x12a00722b0eba02bc26fb07ffffe001ae6d0b0037019902a3076b0023 []
private def a27 := C 0x1501992d03a8010e8f02a625f05fe0800199370001060b6d01ae08600024 [Z a26,Z a25]
private def a28 := C 0x1b3600018c5110ec02f12dc407ffffd08001ca0102060b6d02e6039608790020 []
private def a29 := C 0x522c0401800210bf02ed2cbc01fcd0808002e61906020101ca038607690021 []
private def a30 := C 0xb470001c65211df02f52fe65fdff48401ca01ac0102060b1902e808690022 []
private def a31 := C 0x4e300201822512cc0397329907eacdc001da01ac0102061901ae028008700022 []
private def a32 := C 0x801ec08058a0410bd02ed2ca801ffffe06d190b06020101ac01ca08600023 [Z a29,Z a28,Z a30]
private def a33 := C 0x455c2401fb0812a902f531b201ffffe001ae6d1906020101ac01da086b0023 [Z a31]
private def a34 := C 0x25200055451385039933ad01ffffe001ae6d190b0601ac01e707690023 []
private def a35 := C 0x2b039f2e08f00710ba02ed2c925fe08001ac0102060b196d01ae085f0024 [Z a32,Z a33,Z a34]
private def a36 := C 0x23829019b0214fd04a438d70f9f80808002ea190601003702cc03bf087e001f []
private def a37 := C 0x1318024d0114d404a237d90f9f80808002ea190601003701ca03ab0878001f []
private def a38 := C 0x38018c6d038f0314d1049137c405aad08001ca370001061901b3028008690022 [Z a37,Z a36]
private def a39 := C 0x33728019716149a03e936ad05aad08001ca370001066d01b301ff086f0022 []
private def a40 := C 0x19f28006601c716ff05b93dfe17f7ffe001da01bd6d19010001ca02ab087c0021 []
private def a41 := C 0x66620001fd01c816fe05b93df30294e5a801ca37000106196d01bd01da09790022 [Z a40]
private def a42 := C 0x1430007544188205b940ca0294e5a801ca370001060b6d01bd01ff09780022 []
private def a43 := C 0x1480201bf0a16b4059c3ca95fe08001ae3700020b196d01ba08650024 []
private def a44 := C 0x2401e33f04c20116fc059e3de85fe08001ae370001060b196d01bd096c0024 [Z a41,Z a42]
private def a45 := C 0x1201fe01c805bc02149803d036a05fe08001ae37000106196d01b308630024 [Z a39,Z a38]
private def a46 := C 0xa1e044d12169605983bdc5fe08001ae370106196d01b9075f0024 []
private def a47 := C 0x24a0401c5020fbb02d329ca2f80806d190b06023701a007540025 []
private def a48 := C 0x235d1501ee140d90029123a42f80806d0b06020137018f074e0025 [Z a24]
private def a49 := C 0x201ce2d04b8230ded02a625922f80806d0b060100370199074d0025 [Z a27]
private def a50 := C 0x103de420a8e0810b902ed2c8b2f80806d190b06020101ac074c0025 [Z a35]
private def a51 := C 0x1d01ab1e03c0010bdc01f31fc92f80806d0b0602010037018708520025 [Z a22,Z a23]
private def a52 := C 0x53058402dc0da301149703af36992f80806d190b060201003701ae095e0025 [Z a45,Z a46,Z a43,Z a44]
private def a53 := C 0x834167c02108502d72b8f2f80806d190b013701a2064d0025 []
private def a54 := C 0x3360001873919b5068b43fb20808037000102060b018707410026 []
private def a55 := C 0x4b0dd904a624be120bca01e51f8f20808037000102060b196d084b0026 [Z a51,Z a48,Z a49,Z a47,Z a53,Z a50,Z a52]
private def a56 := C 0x1b3a0801a2321cc707a14cbf07ffffd08002cc01ca000101a901bd02de03a5080197001c []
private def a57 := C 0x47018c0c02f4341cc507a14cb340aab5a002cc01ca0001066601a901bd02de090191001e [Z a56]
private def a58 := C 0x1460001b0471dd107ad4fa740aab5a002cc01ca000104066601bd02e4090185001e []
private def a59 := C 0x102941e05d1031c8707954b8e1ebddf8001bd01a9660604010001ca02cc097e001f [Z a57,Z a58]
private def a60 := C 0x18502e12d079c021bee07914ac405aad08001ca000104066601a901bd0280097b0020 [Z a59]
private def a61 := C 0x7103af4e08ed011bb406f049a23ffffe01ae6d000104066601a901bd09750022 [Z a60]
private def a62 := C 0x460482670abb211b8c06d748b52ad5806d00010204066601a908540024 [Z a61]
private def a63 := C 0x213c0e019f0b1ad006c947962ad5806d3a01046601a206510024 []
private def a64 := C 0x3016233b081a9506a645f52ad5806d3a00010206660183085a0024 []
private def a65 := C 0x28059c019a0dd7051a9006a445e11ebde06606040201003a6d084f0025 [Z a64,Z a63,Z a62]
private def a66 := C 0x3423e01a6041fd407c254960cf0803a00010204060b6d08470026 []
private def a67 := C 0x10f8b04c1289b020b8301cc1dba01ccb2190b0602010037073a0027 [Z a21,Z a55,Z a54]
private def a68 := C 0x11380201910221d208de59de0adfe0808002906627030406018803bf087b0020 []
private def a69 := C 0x2d18024a12218f08dc58a00adfe0808066270306018801ca03b307710020 []
private def a70 := C 0x5018d04038818218908dc588308d386a001ca01880604032766029008700021 [Z a69,Z a68]
private def a71 := C 0x301d22004c201218808c457fb0294e1c866270304061f018801ca08650022 [Z a70]
private def a72 := C 0x51028e3205e302218708c457f620808001881f060403276601ae08640023 [Z a71]
private def a73 := C 0x43b00019f3f23a708f65e8520808066270304062e01a507530024 []
private def a74 := C 0x5102c05f06e80120d5089756f120808066270304061f018807510024 [Z a72]
private def a75 := C 0x12300632420b20897568e208080662703061f2e018307570024 []
private def a76 := C 0x2f480201ba1f24bf0980619f01ffffe001886d2703061f018301da08710022 []
private def a77 := C 0x251a004a3f25ec098464eb01ffffe001d801a56d030b018301e807700020 []
private def a78 := C 0x9510001e65a25d1098464987ffdfe01c901830b036d01a501d8076f0021 [Z a77]
private def a79 := C 0x28c390501983127af099469821ffffc8002db01aa27061f2e018302b602e809019f001e []
private def a80 := C 0x1fd01810902db1c26f6099067e41bf2c89a01da01aa6d27061f2e018302b60901910020 [Z a79]
private def a81 := C 0x1b325006101d8289c09996b9a01ffffe001d801aa6d0b1f018301e807760020 []
private def a82 := C 0x1ed01c20f048e0226c5098a66d555a88201aa6d27060b1f2e018301ae0901800022 [Z a80]
private def a83 := C 0x353f1201a02029d409996eff0ff080808003bf02b401da01c9018306276d039503c00a01d4001b []
private def a84 := C 0x128026a132ab509ab70f40df9bffff8039501ca6d2706018301c901da02b403c00a01c9001c []
private def a85 := C 0x6a01a61803b03029c409996ecb03e8808001da01c901831f06276d01ca0292090198001f [Z a83,Z a84]
private def a86 := C 0x1430001bc442b9009b172e30bfc8080029001ca6d27060b018301e80292090198001e []
private def a87 := C 0x282760502c1682aec09b1728101ffffe001ca6d2703060b1f018301e8097c0020 [Z a86]
private def a88 := C 0x6a01ce18049958299c09996de201ffffe001ca6d2703061f018301c901da0901870020 [Z a85]
private def a89 := C 0x57440001b4019b2cc909b676d503e8808001da01c901831f0301ae01d8028008018c001f []
private def a90 := C 0x19b2c007501c72c9d09b675e003e8808001da01c901831f036d01ae01f2080188001f []
private def a91 := C 0x39d1f2555092ddb09b679d707ffffe001f201ae6d030b018301e80290080188001e []
private def a92 := C 0x2a6490001b702ef2ea809db7ba207ffffe0028001d801ae030b018301e8029008018c001e []
private def a93 := C 0x2fb522501dd1a2dca09b679a503beb08001e801831f0b036d01ae01f2087d001f [Z a91]
private def a94 := C 0x1ae490001bc01f72fa009db7dcc03e88080028001ae030b1f018301c90286080182001e []
private def a95 := C 0x7001940002f602842f9309db7da903beb08001f201c901831f0b0301ae0280080181001f [Z a94]
private def a96 := C 0x1c83300018301fb2be909b674d601ffffe001d801ae6d1f018301c901d90701810020 []
private def a97 := C 0x2e019a00039401c82c9c09b675d901ffffe001d801ae6d031f018301c901da0801870020 [Z a90,Z a89]
private def a98 := C 0x5304dc250c9001fc2be809b674cf7ffdfe01c901831f0b036d01ae01d8087b0021 [Z a96,Z a97,Z a93,Z a92,Z a95]
private def a99 := C 0x1fc03801d07f5018c28e809996cda7ffdfe01c901831f0b0603276d01ca097b0021 [Z a88,Z a87]
private def a100 := C 0x5a400001a6019a329809f40184f803beb08001da01ca01832e1f0301d80280080186001f []
private def a101 := C 0x4601810002d001c731eb09f401848101ffffe001d86d031f2e018301ca01da0801810020 [Z a100]
private def a102 := C 0x1c7450001af028c31a609f40182d201ffffe001d86d1f2e018301ca01d9077b0020 []
private def a103 := C 0x28e08bd5b15f6018d28e709996cd35fe08001ae6d2703060b1f018301c9097a0022 [Z a99,Z a98]
private def a104 := C 0x2302941505c6028e31a409f40182c95fe0806d2703060b1f2e018301ca09740022 [Z a102,Z a101]
private def a105 := C 0x3018f0803880125b5098263ca3fff8001832e0b0603276d01a508670023 [Z a78]
private def a106 := C 0x18e02a20f05fc0326c4098a66d23fff8001832e1f0b06276d01aa086d0023 [Z a82,Z a81]
private def a107 := C 0x27740202b243249b098060ba3fff8001831f0b0603276d018808650023 [Z a76]
private def a108 := C 0x29f3800019202d734830aa40189ca55a88201a16d2704060b018801ae086e0022 []
private def a109 := C 0x61530001d601b435a60aa4018cf501ffffe001a56d03040b01ad01f207640020 []
private def a110 := C 0xa490001bb5336870aa4018ef208d386a0028001880b060301a501ca0284087d001f []
private def a111 := C 0x26450001b86b37ea0aa90193cd33bffeb2029201f201ae01880b01a5028002de08019f001d []
private def a112 := C 0x56381601900938cc0aa90195ce0ffffdf8028001a503040b018801f202b6080180001e []
private def a113 := C 0x4301c3160486018137d40aa90193870691b08001f201ae01880b040301a50280087b001f [Z a111,Z a112]
private def a114 := C 0x182420001b001c437910aa90191d201ffffe001d801a56d0304018801ae01da0801810020 []
private def a115 := C 0x1602d82c078701cd37880aa90191b401ffffe001ae01880b04036d01a501d808750021 [Z a114,Z a113]
private def a116 := C 0x1d4480001bc029c34be0aa4018ae455a88201a56d2704060b018801aa086e0022 []
private def a117 := C 0x503ed310a835636840aa4018ee155a88201a56d270304060b018801ae09740022 [Z a110,Z a115]
private def a118 := C 0x4a3902019c1539f90ad901998019e0808001d801aa041f01ad01da02cc077d001e []
private def a119 := C 0x3471201b6143ae80adb019b9501ffffe001aa6d040b1f01ad01f2076a0020 []
private def a120 := C 0x2ed430001ab03b03bba0afa019cf01ebfff8001da01881f042701aa01ca02ca080188001f []
private def a121 := C 0x2bf730002aa03b23bb80afa019ce30294e1c801ca01aa6d2704061f018801da0901870020 [Z a120]
private def a122 := C 0x1c5400001ad02853ce50afa01a0a619e0808001d801aa041f018801ae01da02cc08018f001e []
private def a123 := C 0x5e4000019b019e3dcc0afa01a2ac07ffffe001da01ae0188046d01aa01d80290080192001f []
private def a124 := C 0x3a4000019d7a3f820afd01a5ff0bfc808001f201ae01880b0401aa028002b008018d001d []
private def a125 := C 0x18e4a0301c2463ea40afa01a48a07ffffe0028001aa040b1f018801ae0286080182001e []
private def a126 := C 0x1001df0304b35d3e8d0afa01a3c901ffffe001aa6d040b1f018801ae01f2087c0020 [Z a125,Z a124]
private def a127 := C 0x903930307ff028a3ce00afa01a08d5fe08001ae01881f0b046d01aa01d8087b0021 [Z a122,Z a123,Z a126]
private def a128 := C 0x101c11c03ed0139f50ad50198ee55a88201aa6d2704060b1f01ad08680022 [Z a118,Z a119]
private def a129 := C 0x19c1b18530140940bc401a8fc1ffffc8002d21f04036d01ad01ca02dc080186001d []
private def a130 := C 0x6d531a01ec01408b0bc201a8df1ffffc8002c201ca01ad6d03041f02d2080185001e [Z a129]
private def a131 := C 0x1601ac1a03cb0340890bc201a8d515aa80a001d81f04036d01ad01ca02c2080180001f [Z a130]
private def a132 := C 0x221c00483e41f10bf701adcf0ff0808080038101ca01ad6d2704061f03c009019b001c []
private def a133 := C 0x2673002980341c80bdc01acd008d386a01f0604276d01ad01ca02a50878001f [Z a132]
private def a134 := C 0x26500001d17642ea0c9401b09305ceb19eb202db06042701ad01ca0290038a080190001d []
private def a135 := C 0x101930402fe1942cc0c9001afbe1ffffc80029001ca01ad6d2703040602db09018b001e [Z a134]
private def a136 := C 0x341d024b0f44ff0ca001b5ee11a68cc080039502db060401ad01ca029202e803c20901be001b []
private def a137 := C 0x59410201af1d45ff0ca601b8cd0ff0808080039c02db1f06042701ad01ca029203c00a01bc001b []
private def a138 := C 0x1d3104018a0245ce0ca201b7c30ff0808080039c02db1f06042701ad029203bf0901a8001b []
private def a139 := C 0x26490201cc2d44e10ca001b58c088080808002e8029201ca01ad27040602db03950901ab001c [Z a136]
private def a140 := C 0x3e01fc0805b92f44df0ca001b5811ffffc80029201ca01ad6d2704061f02db090191001e [Z a139,Z a138,Z a137]
private def a141 := C 0xc320001873e46db0ca801baba1ffffc80029201ca01ad6d27061f01da02de09019f001e []
private def a142 := C 0x6c01f11204f00142b10c8e01aef314bec38001da060403276d01ad01ca0290090186001f [Z a135]
private def a143 := C 0x44e0401d30147cb0cb201bcdf0ffffdf8029201f4062701ad01ca028002c2080198001d []
private def a144 := C 0x265c0001ea018248ad0cbb01bee603e88080028401ca01ad03060b02800290080182001e []
private def a145 := C 0x2704ed200cfb0142b00c8c01aeea03beb08001ca01ad6d270304061f01da097b0020 [Z a142,Z a140,Z a141]
private def a146 := C 0x522005c27479d0cac01bbe503beb08001ca01ad6d2704060b01df08720020 []
private def a147 := C 0xb01880502d401489c0cb601beb803beb08001ca01ad270304060b1f028009740020 [Z a144]
private def a148 := C 0x2d320f01853149cd0cbf01c28205da8bf801d901ae1f0401ad01d80280077a001f []
private def a149 := C 0x14f1501ca014ae90cda01c59c2ad480a001f201ad6d03041f01ae02db080181001e []
private def a150 := C 0x12a04690f4abf0cd601c4b32ad480a001f201ad6d0301ae01da02d4070183001e []
private def a151 := C 0x1037000193474c960d8a01c8e00ffffdf8028001d801ad041f01ae01da0292080191001e []
private def a152 := C 0x232027d014cdc0d8a01ca970ffffdf8028001d801ad03041f01da02b6080185001e []
private def a153 := C 0x4570001e05b4d960d8e01cba70691b08001da01ae04036d01ad01d80290080186001f []
private def a154 := C 0x1101bc2503e3014aad0cd001c3fa0691b08001da01ae1f04036d01ad01f2087c001f [Z a150,Z a149]
private def a155 := C 0x13e0001a73f4ff80dad01d2cc0bfc80800292028001ad040b1f028602b608018c001c []
private def a156 := C 0x6f351a0193044f930d9301d0bc07ffffe0028601ae0b040301ad02800290080181001d []
private def a157 := C 0x5e440001b301a250d50dc601d4c30bfc80800292028001ad040b01ae01f202b0080192001c []
private def a158 := C 0xa01a60003a401b050c70dc601d4990691b080028001ad03040b01ae01f20290080180001e [Z a157]
private def a159 := C 0x1b001b53503e2014f920d9101d0b70691b080028001ad03040b1f01ae02860876001e [Z a156,Z a155]
private def a160 := C 0x25520001d9774e9c0d9101cdfe03beb08001f201ae0b036d01ad01f40773001f []
private def a161 := C 0x77038c370884254eee0d9101cfd703beb08001f201ae1f0b040301ad02800875001f [Z a159,Z a158]
private def a162 := C 0x27d1102cb4f49af0cbf01c1a801ffffe001d801ad6d041f01ae01d907750020 [Z a148]
private def a163 := C 0x1a003c74109a2024aac0cd001c3f301ffffe001d801ad6d03041f01ae01da087b0020 [Z a154,Z a151,Z a152,Z a153]
private def a164 := C 0x3404a2370b85784e9b0d9101cdf901ffffe001ad6d03040b1f01ae01f208700020 [Z a160,Z a161]
private def a165 := C 0x109b1019018f9023ffd0bab01a8a801b3cca81f0b060403276d01ad01ca096f0021 [Z a131,Z a133,Z a145,Z a146,Z a143,Z a147]
private def a166 := C 0x112f502cb31d6013ffb0afd01a89e2080801f0b060403276d01ad085b0023 [Z a165,Z a162,Z a163,Z a164]
private def a167 := C 0x10687280fb30239f40ad50198eb20808001881f0b0604276d01aa08670023 [Z a128,Z a121,Z a127]
private def a168 := C 0x1953d3701920152f00dc801d9f420808001881f0b060403276d01ae096d0023 []
private def a169 := C 0x2e460001b87453ce0dff01dbe201ffffe001c901aa6d040b01a501ca01f2080186001e []
private def a170 := C 0x7e4b0501bc1754ab0dff01ddd91ffffc80028401aa6d0601a501ca01e802db080199001c []
private def a171 := C 0x6901cf05049e018653bc0dff01dbad5fe08001c901aa6d2704060b01a501ca0901840020 [Z a169,Z a170]
private def a172 := C 0x2f00fd001a428d344249a098060b32080806d2703060b1f2e018308600024 [Z a107,Z a105,Z a106,Z a103,Z a104]
private def a173 := C 0x1951fc303db528002f033ea0aa40189862080806d270304060b1f0188085a0024 [Z a108,Z a116,Z a109,Z a117,Z a167,Z a166,Z a168]
private def a174 := C 0x1102ab0505fc018a53b80dff01dba12080806d270304060b2e01a5085c0024 [Z a171]
private def a175 := C 0xb600201e94755f50ea201e1c91ec08001832703060b1f018807540024 []
private def a176 := C 0x4503e8690aa52520b1089756871bf3802e1f0604032766074c0025 [Z a75,Z a74,Z a73]
private def a177 := C 0x30530201ce5157c20ebd01e5c706b1c08802803b060b37780290076c0020 []
private def a178 := C 0x1e01ab0203b0019756fc0ebd01e48e0a9fb83f371f0b063b6d07590023 [Z a177]
private def a179 := C 0x1389606a801928a2820ae089755f64080010304060b1f06300028 [Z a176,Z a172,Z a173,Z a174,Z a175,Z a178]
private def a180 := C 0x1a560201e02a59f50ef001ec882f80803b000204060c1401ae084e0025 []
private def a181 := C 0x2a421001b00a5b8c0f8601ef9001ffffe001bd6d43000c5d01ae01c9087a0021 []
private def a182 := C 0x4201801202d0145b820f8601eef40880804300020c2e5d06410025 [Z a181]
private def a183 := C 0xd01900403882859c80eee01eafe0483c0140c060402003b073b0026 [Z a180]
private def a184 := C 0x282829780259a00ec501ea860483c02e140604020039073f0026 []
private def a185 := C 0xc480201c01c5ca80f9801f2a479e02900020c2737063c0025 []
private def a186 := C 0x6340001833a5cfe0fb101f4950294e5a87d3b370201006d01e608650020 []
private def a187 := C 0x1fb290373075dc10fb301f5bb0294e5a87d3b3701006d01f307600020 []
private def a188 := C 0x372700655e5f870fb601f9d801f4cdc801ca01ac3b29016d01f30770001e []
private def a189 := C 0x306a00029b019a5ecb0fb601f8b301bbfbcc6d390102293b01ac01ca086e001f [Z a188]
private def a190 := C 0x291e0054475ff60fbe01fbf879df8001b76d390102293701ca086e001f []
private def a191 := C 0x1d590601e8015fe50fba01fbca45f29401ae37290201396d01b7086d0020 [Z a190]
private def a192 := C 0x101ae0003cf01af5eb60fb601f7f62f80806d390102293b01ac075a0021 [Z a189]
private def a193 := C 0x1db018d0502f63b5cfd0fb101f48b2f80806d39000102373b7d085e0021 [Z a186,Z a187]
private def a194 := C 0x1af2c007501db5e8a0fb601f7812f80806d390229373b01a007620021 []
private def a195 := C 0x190497620b82055cf70f9a01f3f54080000102040c29062e0027 [Z a193,Z a194,Z a192,Z a191]
private def a196 := C 0x44b0201ce2a58d30ec301e8af2b80130c06040201062e0028 []
private def a197 := C 0x3a02ec5307d804599e0ec501e9fd2b80140c06040200062d0028 [Z a184,Z a183,Z a182]
private def a198 := C 0x1823500019301b761be109801fff066f0804d120d06276d01ca075d0023 []
private def a199 := C 0x1520001c85362a210980281f802cea4270306125005350026 []
private def a200 := C 0x1a3a02019d1163a8109a0284d22080803812015001ad05420023 []
private def a201 := C 0x523025a12659110d00289ba66f08001ae6d3b12060101aa01d708720021 []
private def a202 := C 0x5238000190018a65c510d5028abd66f08001ba6d3b12035001ca07680021 []
private def a203 := C 0x18c670702830364dc10ce0288b32ad5806d3b1206015001aa075a0023 [Z a201]
private def a204 := C 0xf01fc0704fd1b64c410ce0287ef02cea43b1206030150063c0025 [Z a203,Z a202]
private def a205 := C 0x101880402e94462f5109a0283c501f4802e00010d1238063a0026 [Z a200]
private def a206 := C 0xf02c33706be0163fd109e0286ae01f480000103060d123b073a0026 [Z a204]
private def a207 := C 0x101bf0503ea0961b5109301ffd646b0120d0603002706330027 [Z a198,Z a199]
private def a208 := C 0x1f73600018d02ad688010ee0290eb01ffffe001ae6f37002e6d01a901d8087e001d []
private def a209 := C 0x1f301850302dc2967b510eb028fa53fff8001a96d2e000627376f01ae097d001e [Z a208]
private def a210 := C 0x1df01c603048b56678810eb028ea72080806f372706002e6d01a9086a001f [Z a209]
private def a211 := C 0x1ac3300018901df68ce10ee0292b22080806f27062e3a6d01ac0766001f []
private def a212 := C 0x4b440001ae018f699e10ee0294811fffbe01885f372706006d01a9086e001f []
private def a213 := C 0x2b03850307f56166fd10eb028e840fffe05f372706002e3a6d08640021 [Z a210,Z a211,Z a212]
private def a214 := C 0x473800018e7f6aaf10f10296e825ff8e01876d3b06276f01ac076b001e []
private def a215 := C 0x4f01850702c4036aaa10ee0296d97ffe37271906001b3b074c0023 [Z a214]
private def a216 := C 0x123d0001964f6baf10f502999d7ffe2e1b000406273a07470024 []
private def a217 := C 0x405840a0ce26866f610eb028def11cc000104060d19062e0028 [Z a213,Z a215,Z a216]
private def a218 := C 0x6430007901946dce11ab029faf0ffffdf802920280062601ae028902c60701850020 []
private def a219 := C 0x467d0002ce01c36d9f11ab029e9d06a9a2ae02800306265501ae0289076b0022 [Z a218]
private def a220 := C 0x1ca4a0501be296cce11a6029cca02f7c08001ae5510036d01ef065b0023 []
private def a221 := C 0x14c0001c74d6c81118d029afe2080806d0610265501aa06530024 []
private def a222 := C 0x404f0201c0196ec911ab02a1d30bd2a20103060e106006380026 []
private def a223 := M 0x13717018b136fc511ad02a4aa108fd08002ac01ae01aa6d27100e07720122 [] []
private def a224 := M 0x3d7d1f02c6206fb811ad02a3fc30808001aa6d4327100e06560124 [] [P a223]
private def a225 := M 0x1901d023049f2f6fa911ad02a3d01ec0806d4327100e0306490125 [] [P a224]
private def a226 := M 0x131c074d0171ec11d802aab220808001ab7b6d492705550123 [] []
private def a227 := M 0x47470801ab0172e611f802acf720808001ae01836d4927100e06086f0123 [] []
private def a228 := C 0x52f00018134719811d402a8cb2080806e6d49100e060407540024 []
private def a229 := M 0x27511c01dc0171cb11d402a9d52080807b6d49270e0406520124 [] [P a226]
private def a230 := M 0x476b1002900172c211f002ac9220808001836d4927100e06075c0124 [] [P a227]
private def a231 := C 0x126006127729c11f002abb12080807e6d4927100e04075a0024 []
private def a232 := M 0x102e93a07a935719711d402a8c311cd806d4927100e060407510125 [Z a228,Z a231] [P a229,P a230]
private def a233 := M 0x3103884f07ff01719111d002a8a90880804927100e060406400126 [] [P a232]
private def a234 := M 0x101ec2304ed336fa511ad02a3bc0880804327100e0305380126 [] [P a225]
private def a235 := C 0x65430001b101a875d912c902b4bc71e790010406286a01aa01ca075a0022 []
private def a236 := C 0xb3f0001994a76b712c902b6af2ad58001030406286a01ae074c0024 []
private def a237 := C 0x1c321005701e4759d12c902b39e2ad580010306286a018306440024 []
private def a238 := C 0x11e11550177ad12fe02b98504da9d84800306283e6d01c2038f076b0022 []
private def a239 := C 0x50480001c7019878e0139802bce023999fc0029201063e018301cd02cc07730020 []
private def a240 := C 0x4b590201e52a79ce139802bf8101a2d48801d66d3e2806030107550023 []
private def a241 := C 0x5571501f60b77a312fe02b8d701a2d48801c201836d3e2806030108660023 [Z a238]
private def a242 := C 0x2a019000038101ba78be139802bc8001a2d48801cd01836d3e060301075a0023 [Z a239]
private def a243 := C 0x67450401b9427ab0139a02c18307ffffe001ae01893e280403028007650022 []
private def a244 := C 0x139040196017bec13a402c59104da9d8480028a01973e280604039c0771001f []
private def a245 := M 0x28771c02c8017bdb139e02c4c601bffffa01ca01976d3e28060407640122 [Z a244] []
private def a246 := C 0x11a00481b7bc1139e02c3fe01bffffa01c501ae01976d28060407670022 []
private def a247 := C 0x41e025b167db713fb02c9ab19e08080028801ca01063e028002bd0776001f []
private def a248 := C 0x445c0001e201a07e88149b02cb8a0bd282a00280019c28060401ca028c07700020 []
private def a249 := C 0x1a0562001f21b7db213fb02c9980bd282a002803e2806040101ca028808710020 [Z a247]
private def a250 := C 0x55550501dd017fa7149b02ce8a01ffffe001ae019c6d3e060101d207680022 []
private def a251 := C 0x5122025f050180cc14a002d1c55ffffcc006283e6d01b201fa02e507780020 []
private def a252 := M 0x4111033010181d014ac02d4b8018ce5808002e502cc02b601b23e2806070184011e [] []
private def a253 := M 0x14351001950a01829714c402d5f42ec8898002d702b6028001b201aa3e06070187011f [] []
private def a254 := M 0xa481801c4020181cf14ac02d4b02ec8898002cc02b601b201aa3e2806077d011f [] [P a252]
private def a255 := C 0x8350201932e01819114a202d2ff17bbc08002ae028001ae01aa3e280607780020 []
private def a256 := M 0x301f53405962f01819014a202d2fa06beb7e8028001b201ae01aa3e280607750121 [Z a255] [P a254,P a253]
private def a257 := C 0x1894c1601c7180183a714f002d8f70ffffdf8028001b401aa3e06040102b608780020 []
private def a258 := C 0x18560001d46e01848e158602daff01ffffe001fa01ba01aa6d3e280407710021 []
private def a259 := C 0x15460801b51001859815a502dde501ffffe0010406286d01aa01c501ca086e0021 []
private def a260 := C 0x1a130057b0801868f15b102e0c207ffffd08002e501cd01ca06040102cc03a108018e001d []
private def a261 := C 0x6b3600018701a10186bf15b602e1bd07ffffd08002e501cd01ca3e06040103ab080184001d []
private def a262 := C 0x3560001d25901878715b602e2ef23999fc002cc0104063e01aa01ca02eb087e001e []
private def a263 := C 0x301e80504e2220185f515b102dfdf1ebfff8001cd01ca01aa3e06040102cc0878001f [Z a260,Z a261,Z a262]
private def a264 := C 0x2102983305f6240185f315b102dfd205aad0800104063e01aa01ca01cd028008750020 [Z a263]
private def a265 := M 0x6a580001de01c201898a168d02e8a119bebabe02cc02c501d201ca01aa060678011e [] []
private def a266 := M 0x1eb2a0d760a0188b7168002e6c20ffffdf802a3028001d201ca01aa3e067b011f [] []
private def a267 := C 0x7520001d7590189f3168d02eaa504848080028a01d201aa6d3e0601076c0020 []
private def a268 := M 0x5029c2905e8010188ab15e402e69801ffffe001d201ca01aa6d3e0601076b0121 [Z a267] [P a266,P a265]
private def a269 := C 0x6f01863002e40101838714d602d8944bc3c201b401ae01aa6d3e060401086e0022 [Z a257]
private def a270 := M 0x102ca360782140180bd14a002d1924bc3c201b201ae01aa6d3e280607700122 [Z a251] [P a256]
private def a271 := C 0x143800018c4c01808514a002d0864bc3c201b001ae01aa6d3e28060408750022 []
private def a272 := M 0x1d04dc640cc4020185f115ad02dfc94bc3c201ca01aa6d3e28060401086a0122 [Z a264] [P a268]
private def a273 := C 0x111c1f4b010184fb158602dd974bc3c201c201ae01aa6d3e28060401097b0022 []
private def a274 := M 0x290ae702881cda4d01808414a002cffd38f3d001ae01aa6d3e2806040108690123 [Z a271,Z a269,Z a258,Z a273,Z a259] [P a270,P a272]
private def a275 := C 0x34580001db018c018bad16ad02edff1ffffc8001ed01ca6d3e060302cd0771001f []
private def a276 := C 0x49470001b30190018dae16e302f39017bbc080029201ca01c23e2804028002bf080191001e []
private def a277 := C 0x2b01991c038601018cfa16c702f2834bc3c20304283e6d01ba01c201ca08760021 [Z a276]
private def a278 := C 0x301c21c03ea02018cf916c702f2804bc3c201c201ba01ae6d3e28040308750022 [Z a277]
private def a279 := M 0x8611a01f627018c9216ad02eff93ffffe01b201ae6d3e28060307630123 [] []
private def a280 := M 0x16028438058803018cf816c702f1fb3ffffe01ba01ae6d3e28040307630123 [Z a278] []
private def a281 := M 0x701e84004f91d7bbf139e02c3ef2ad58001976d3e28060406500124 [Z a246] [P a245]
private def a282 := M 0x46038a3608a50177a212e402b8cb2ad58001836d3e2806030107540124 [Z a241,Z a242,Z a240] []
private def a283 := M 0x204a26b0ad701018b9316a802edb22ad58001ae6d3e2806040301085c0124 [Z a275] [P a279,P a280]
private def a284 := C 0x4e02dc42078d077da713de02c8e82ad580019c6d3e2806040107540024 [Z a249,Z a248,Z a250]
private def a285 := C 0x22018e0402f3467aac139a02c0f02ad58001896d3e280403064d0024 [Z a243]
private def a286 := C 0x121005e22778112e402b7ed2ad5807e6d3e2804030107520024 []
private def a287 := C 0x2d2d05018201018fe2179902f8ff2080800103063e71018306460024 []
private def a288 := C 0xf450201b4020190bf17a002fb8a4bc3c201030428757e01ae07570023 []
private def a289 := M 0x224e1401cb0101919217a202fceb4d9ffa01ae0183752806030107590123 [] []
private def a290 := M 0x1592101e4010192c817bc0380bc2ad58001aa752806040106480124 [] []
private def a291 := M 0xb6b14029e0701918c17a202fccf2ad5800183752806030106460124 [] [P a289]
private def a292 := C 0x762040285120190aa179e02faca2ad5807e752804030106440024 [Z a288]
private def a293 := C 0x121a02440b0191f717b602feed2ad580018975280403053f0024 []
private def a294 := M 0x2103976e08ad140190a8179e02fabd1ec080752806040301063b0125 [Z a292,Z a293] [P a291,P a290]
private def a295 := C 0x19670702991e018fbc179702f8981ec080713e06040301063b0025 [Z a287]
private def a296 := C 0x901dc0004b501e5759c12c902b3971ec0806a280604030106390025 [Z a237,Z a235,Z a236]
private def a297 := M 0x1e18bc04ce40b701778012c902b7e11ec0806d3e280604030107490125 [Z a286,Z a285,Z a284] [P a282,P a281,P a274,P a283]
private def a298 := M 0x13561a01d90201958f18a90387997a8ea001ca786d280e0604075e0122 [] []
private def a299 := M 0x601a02303a40e0194d918a70385fc208080786d280e0604064a0124 [] [P a298]
private def a300 := C 0x143e0001a45201949518a70384cb208080716d3f0e0604064a0024 []
private def a301 := M 0x1002864905ae5301949418a70384c40cf0806d3f280e060406470125 [Z a300] [P a299]
private def a302 := M 0x114d0001c75e0197f819d6038ef40ce383ff8003c002c702926d280e01077f0121 [] []
private def a303 := M 0x1871e12650c0197b119c4038daa0ce383ff8003af02c702926d280106750121 [] []
private def a304 := M 0x101a51203c50d0197b019c4038d9c1ffffc8002c702926d280e0106600122 [] [P a303,P a302]
private def a305 := M 0x30330a0189010198d519d60390e11ffffc8002d702926d560e0106640122 [] []
private def a306 := M 0x33028b3205e20e0197af19c4038d950fa0808002926d56280e0106570123 [] [P a304,P a305]
private def a307 := M 0x172f197e010196f719ab038bfc0fa08080028d6d280e0301064d0123 [] []
private def a308 := C 0x1320005d330199ba19f60392f70fa0808002946d56280e0306560023 []
private def a309 := M 0x16490301ce41019a9c19f90394f6208080018256280304380124 [] []
private def a310 := M 0x5d038a4e08c0020196f619ab038bec2080806d56280e030106460124 [Z a308] [P a307,P a306]
private def a311 := C 0x253402018921019bb91aa30398a307ffffe001ae0128435b6d0292076e0022 []
private def a312 := C 0x1d7c0602d010019ba61aa10397e51ec080010328435b6d064a0024 [Z a311]
private def a313 := M 0x1104b0790bfe010196f519a8038be308e6a856280e030105350125 [] [P a310,P a309]
private def a314 := M 0x1371701990a0196be1991038aca08e6a85543280304350125 [] []
private def a315 := M 0x594d1401cb03019d981ac7039cf00bf4805549280604053d0125 [] []
private def a316 := C 0x33100018634019ce71ac7039bea0bf4805249280e040106430025 []
private def a317 := C 0xa3000783a019e841adb039f8c0bf4805b492806040106410025 []
private def a318 := M 0x661ee905e3518e01759812c402b2fc03c7a03e280604030106380126 [Z a296,Z a295] [P a297,P a294]
private def a319 := M 0x1201fe2d059b01019ccd1ac3039b9c03c7a049280e060401063c0126 [Z a316,Z a317] [P a315]
private def a320 := M 0x4240f700274f112b502b28003c7a038280e040105340126 [] []
private def a321 := M 0x102bc5506b86601948118a703848a03c7a03f280e060405360126 [] [P a301]
private def a322 := C 0x443f0301af01019fcf1b8303a3a402f7c08001970406102b75028007600022 []
private def a323 := C 0x231f004c4201a1cc1ba403a8db07ffffd0800289752b06040102800397087d001f []
private def a324 := C 0x3d330601910f01a2951bc103aa9c0ff080808002c302800104067501ca029203b509019f001e []
private def a325 := C 0x32916740c01a2f91bc703aca70ff080808002c302800104061075029203bf090195001e []
private def a326 := C 0x1e1e02510301a3a21bdd03ad9b0ff080808002c30280010406107501ca029203c00a01a9001e []
private def a327 := C 0x3f1c00565b01a4971bf703aff618c5bff9c803b502cc0104067501ca029202f303c00a01c3001c []
private def a328 := C 0x93426018e0d01a5a31bfb03b2f012fbee808003bf02cc0104061075029202f303c00a01b9001c []
private def a329 := C 0x29a4d0301c80b01a6881ca303b4f612fbee808002f3029201ca751006040102cc03c00a01ae001d []
private def a330 := C 0x1e570002817501a3fd1bf703afa012fbee808002f3029201ca7506040102cc03b50901a4001d [Z a327]
private def a331 := C 0x753318018c1401a3ca1bdf03ae9412fbee808002f3029201ca751006040103ab090194001d []
private def a332 := C 0xb662802890e01a5a21bfb03b2ed12fbee808002f30292751006040102cc03bf09019a001d [Z a328]
private def a333 := C 0x1c2504620301a4ef1bf703b1e812fbee808002f3029201ca75100102cc03b80801a0001d []
private def a334 := C 0x584b3901be1801a8d71ca603bbe003ffffbde001ca752b1006040102cc0398090187001d []
private def a335 := C 0x524b0001c9019d01a7d21ca603b98779ffffe002cc0406102b01ca02920388080186001e []
private def a336 := C 0x288039e4708e11501a3c91bdf03ae8879ffffe002cc010406107501ca029202f309018f001e [Z a331,Z a330,Z a333,Z a332,Z a329]
private def a337 := C 0x5501883902d55201a89d1ca603bad079ffffe002cc010406102b7501ca038b090186001e [Z a334]
private def a338 := C 0x1e1270068028801a6e71ca603b6e979ffffe002cc06107501ca029202f7070183001e []
private def a339 := C 0x5505dd01800fa61601a3c81bdf03adff2fff8080029201ca752b1006040102cc090181001f [Z a336,Z a338,Z a335,Z a337]
private def a340 := C 0x1601b41e03f01001a2941bc103aa8f2fff8080029201ca7510060401028002c309018a001f [Z a324,Z a325,Z a326]
private def a341 := C 0xc380001994401a9b61cdf03bdd02fff8080029201ca752b100601028002de090191001f []
private def a342 := C 0x52e00793301aac61cf703c0ea088080808001ca752b10040302c003ab080181001d []
private def a343 := C 0x3f641502863701aac21cf703c0d42fff808002c00304102b7501ca02cc087c001e [Z a342]
private def a344 := C 0x26018f1502fc4901aab01cf703c09919e0808001ca752b100403028002c00879001f [Z a343]
private def a345 := C 0x2001d61904b74a01aaaf1cf703c0920ffffdf802800304102b7501ca02a308780020 [Z a344]
private def a346 := C 0x15a1c01e60101a1b91b8a03a8a10ffffdf80280010304062b7501ca0289097a0020 [Z a323]
private def a347 := C 0x4a25165f0101aa8a1ce103bfb30ffffdf8028004102b7501ca02a207720020 []
private def a348 := C 0x10480401b30801accf1d9403c6890fa0808002836d102b7501ca0292077c0020 []
private def a349 := C 0xf470001b05601adc81d9a03c8cd3d86d68802a30289042b7501ca029202e808019a001e []
private def a350 := C 0xe462001bc0e01aecc1da003cba62fff808002d801ca752b06016d02b402de09019d001d []
private def a351 := C 0x1018f3002f21301aec71da003cb961ffffc8002b46d0104062b7501ca02d809018a001e [Z a350]
private def a352 := C 0x901e93e04e10101ae9d1d9a03ca9e19e0808001ca752b0604016d028902b4090187001f [Z a351]
private def a353 := C 0x17a0202bc0401ada31d9803c7e219e08080029201ca752b046d028902a3080191001f [Z a349]
private def a354 := C 0x1e5e0001ee7c01b19a1df503d1ea0fa0808001ca752b04036d028902c0080181001f []
private def a355 := C 0x1c303b15d08dd0501ada21d9803c7db0bffe08002896d0104062b7501ca02920901860020 [Z a353,Z a352]
private def a356 := C 0x901880002d8019101b1851df503d1b20bffe08002896d03042b7501ca02a30801800020 [Z a354]
private def a357 := C 0x2f0af0028a1d850201a1b81b8a03a89705aad08001ca752b10060403010280096d0021 [Z a346,Z a340,Z a339,Z a341,Z a347,Z a345]
private def a358 := C 0x20480201c13501a0d21b8803a68a05aad08001ca752b10046d01f1076b0021 []
private def a359 := C 0x404f15d0cc10601ada11d9803c7d405aad08001ca752b060403016d028909750021 [Z a355,Z a356]
private def a360 := C 0xc730402a92f01aca81d9403c59c05aad08001ca752b10036d0283076b0021 [Z a348]
private def a361 := C 0x22802662801b3a71e9503d7980ffffdf8028901db750401ae0280029202c008019e001d []
private def a362 := C 0x45f0601f41101b2f31e9303d69007ffffe00292028001ae047501db028902a308019d001e [Z a361]
private def a363 := C 0x2e01ac1003af1301b2f11e9303d68605aad080028001ae010304067501db02890901810020 [Z a362]
private def a364 := C 0x2201f21204dd0101b2b71e9103d4f302f7c08001db75100604030101ae028009740021 [Z a363]
private def a365 := C 0x1311d4038b2ec10101a0d11b8603a68101ffffe06d01030406102b7501ca09680022 [Z a358,Z a357,Z a360,Z a359]
private def a366 := C 0x22e00753001a0a21b8603a5842ad580752b100604016d01aa08610023 []
private def a367 := C 0x713f4039d34940201a0d01b8603a5f92ad580752b10060403016d01ae09670023 [Z a365,Z a364]
private def a368 := C 0x1330007d4301b6ca1ee903dfaf1ffffc8001832b10066d01aa01ca02dd080183001f []
private def a369 := C 0x674d0001bd01b401b5d91ee903dd971ebfff8001ca01aa6d0106103e018302c30901890020 []
private def a370 := C 0x19c4e1801c20801b7e91fa703e2c607ffffe0028901ae0183066d01aa01db028c080194001f []
private def a371 := C 0x9490201c02b01b79f1fa503e1830397e7a801db01aa0106103e018301ae02800901890020 []
private def a372 := C 0x2c01c75903f90101b5d71ecc03dd8701ffffe001833e2b1006016d01aa01ca097d0021 [Z a369,Z a368]
private def a373 := C 0xb560001d56101b8f21fbf03e59a02f7c08001ca03102b3e018301ba0280087c0020 []
private def a374 := C 0x32014600201b5b51eb803dc9f2ad58001833e2b10066d019707630023 []
private def a375 := C 0x3530001ca5601b4e11eb803dad12080806d0103042b3e7b07520024 []
private def a376 := C 0x1e204a3018c0af50301b5b41eb803dc9b2080806d010306102b3e0183085c0024 [Z a374,Z a372,Z a371,Z a370,Z a373]
private def a377 := C 0x1cd1aa004c144b204019fcc1b8303a38e0cf0803e2b10060403016d08510025 [Z a322,Z a366,Z a367,Z a375,Z a376]
private def a378 := C 0x189440001ab01cd01b9ec1fc403e7c00cf0802b10060403017507430025 []
private def a379 := C 0x2b5c0401ec3e01bafb1fc403eaaa208080782b100e066d0183075d0023 []
private def a380 := C 0x1301b00403bf7a01babf1fc403e98f0bd2a23f2b100e06046d074f0025 [Z a379]
private def a381 := C 0x7c420901ad0701bbfb1fc803ecf12080805401060e10426d07510024 []
private def a382 := C 0xc4e0001d85a01bcdf1fd103ef851ffffc8001c1030406106d02c6075d0022 []
private def a383 := C 0x4d370201913501bde01fec03f1dc2080805503061042018306490024 []
private def a384 := C 0x343c0201982401bec01fee03f3e02ad5806d420e0601620183075a0023 []
private def a385 := C 0x101900202ec4501be9f1fee03f3800cdfa8420e06040162063e0025 [Z a384]
private def a386 := C 0x4501c31d04955d01bcdc1fd103eeeb0cdfa8421006040355063e0025 [Z a382,Z a383]
private def a387 := C 0x662e000182019401c08320a303f7db088080808001ca43100301db02c603ab070180001d []
private def a388 := C 0x46750002c001bb01bfdc20a303f6e90ffffdf8028001ca43100301db02c60778001f [Z a387]
private def a389 := C 0x4501ca3104a30201bfd8208a03f6d42080806d432b10035501ae07610023 [Z a388]
private def a390 := C 0x411a00515b01c1f720cd03fcf90ce383ff8002c7028001ca0301db02aa03b5070196001d []
private def a391 := C 0x1323005f3601c29c20cd03fdea0ce383ff8002c7028001ca1001db02aa03bd07019a001d []
private def a392 := C 0x6b01850302ec5c01c1f620cd03fcf025bcc29e02aa01db031001ca028002c7070181001e [Z a390,Z a391]
private def a393 := C 0x1a4450501b73601c3f520d204829966989fe002d801ca0e030101db028d02e808018a001d []
private def a394 := C 0x5c480001bc01a401c4ba20d70483d066989fe001ca6d0e030101db028d02f1080182001d []
private def a395 := C 0x3726026a1801c3ce20d00481aa40bed3aa028d01db010e6d01ca028902c9080191001e []
private def a396 := C 0x2b1a044c0301c6a720db0488ba2ffeffc080039802d801db010e6d01ca02c703c00901b9001a []
private def a397 := C 0x2eb420001af03ad01c78320e2048ab704df80808002c7028901ca0e029202e8038d07019c001b []
private def a398 := C 0x28e4d0001c502db01c7d520e2048c8f07ffffd08002e801db010e01ca02c7038403980801a5001a []
private def a399 := C 0x1e8750002aa02dd01c7d320e2048c8879ffffe002e8029201db010e01ca02c7038408019f001c [Z a398]
private def a400 := C 0x3bf6209028e0601c68f20d90487ed40bed3aa02c701ca6d0e0101db029202d8080194001d [Z a396]
private def a401 := C 0x6c410001a101ad01c98320e2048fc42ef7ffee02d801ca0e015601db029202e8080194001d []
private def a402 := C 0x1d002d20907820701c68e20d90487ea1ffffc80029201db010e6d01ca028902c7080191001e [Z a400,Z a397,Z a399]
private def a403 := C 0x731027d0101c5dd20d70486ed1ffffc8001db56010e6d01ca028902b4080189001e []
private def a404 := C 0x2028f0705c31901c3cd20d00481a30ce38480028901ca6d0e030101db028d087e001f [Z a395,Z a393,Z a394]
private def a405 := C 0x4b06991210971a01c3cc20d004819e03e8808001db5601030e6d01ca028908770020 [Z a404,Z a403,Z a402,Z a401]
private def a406 := C 0x3401be0303fd5e01c1f420cd03fce403e8808001db5601030e1001ca0280086f0020 [Z a392]
private def a407 := C 0x252600634b01c9e520e20491b503e8808001db01030e106d01ca028d08710020 []
private def a408 := C 0x1b24b0301bf1301cad820e60493e617bbfff8029201dc2b6d01ca028902aa07018e001e []
private def a409 := C 0x17370401911301ca9d20e20492c803e8808001dc01030e102b01ca0280086c0020 []
private def a410 := C 0x1a5c0001e57601cbdf20e90496bf03e88080028001ca2b035601fb0289077b001f []
private def a411 := C 0x7b01ca07048d2001ca9020e20492a402f7c08001ca6d2b100e030101dc08670021 [Z a409,Z a408]
private def a412 := C 0x2008b02716820701c1e020bb03fca202f7c08001ca6d100e03015601db086a0021 [Z a406,Z a405,Z a407]
private def a413 := C 0x38570001d2018f01ccdb20ec0498ed01cbf58001ae5601030e106d01db08690022 []
private def a414 := C 0x310bdb311eb90901c1de20bb03fc975ffe806d2b100e03015601ae08610023 [Z a412,Z a411,Z a410,Z a413]
private def a415 := C 0x1e0dfa6224bb0801bfd2208a03f6c00397ea01030e102b43063c0026 [Z a389,Z a414]
private def a416 := C 0x20470201bb43019ee91b8103a1820397ea01040e102b38063c0026 []
private def a417 := C 0x803d94209dc0901bbf91fc803ece40397ea010304060e1042073d0026 [Z a381,Z a386,Z a385]
private def a418 := C 0x82700652f01ce9620fd049cbb01f4800103102d4305330026 []
private def a419 := C 0x773a05018e2901d0a721c004a2a407cffffe0292028001060e2e028902a10801800021 []
private def a420 := C 0x5c018b1102e11401cff121b404a19405aad0800289342e0e06010280029208760022 [Z a419]
private def a421 := C 0x1d01cb1103ff1501cff021b404a18f04e9f88002800103060e2e34028908650023 [Z a420]
private def a422 := C 0x593a13019a2d01cec7219b049dd203e880806d2e100e060301de07550024 []
private def a423 := C 0x23a0401933401cfa621ae049fd203e880806d342e10060301fb075a0024 []
private def a424 := C 0x342500665901cf8121ae049eec03e880806d342e100e01f106560024 []
private def a425 := C 0x583d26019f2601d1ff22ac04a6bd3fff807b342e0e030101ae07560024 []
private def a426 := C 0x284f1601d00901d38b22d204a9ab208080018834100e060101aa07540024 []
private def a427 := C 0x2b3817018c2801d3da22e804aafb20808034100e06030101ad07480024 []
private def a428 := C 0xb4b0001c55601d2be22d204a7e02080800306102e34018206450025 []
private def a429 := C 0x3503aa019508c40101cec62197049dc62080800103060e102e346d08530025 [Z a422,Z a424,Z a423,Z a421]
private def a430 := C 0x1201b54203d80b01d38922d204a9a52080800103060e1034018807470025 [Z a426,Z a427]
private def a431 := M 0x1b4a0001ca6501d4d2239804adc705dbfd80028901ba49372e0e06610123 [] []
private def a432 := M 0xd3219018c0101d68923b604b1c402f7c08001e84937100e060107550123 [] []
private def a433 := C 0x9451201c11301d5a4239804afa401cbf58001bc372e100e060107500024 []
private def a434 := M 0x3722502b30101d68423b204b1ae01cbf58001c94937100e060107540124 [] [P a432]
private def a435 := C 0x3b2900706401d7a423ea04b4e903ebe68c01c9030e104b01ae01fc07670022 []
private def a436 := C 0x5d27026b1701d7f123ea04b6b203ebe68c01ca03060e102e3701eb08660022 []
private def a437 := C 0x186b0202a01c01d78523e804b48b01ccb08201ae4b37100e060301c908660023 [Z a435]
private def a438 := C 0x401ed0404f41d01d78423e804b4873fff8003060e102e374b01ae085f0024 [Z a437,Z a436]
private def a439 := C 0x4c4f2a01d50201d9eb248a04bbe55defffe00289010e37526d01ae01e802e5090198001e []
private def a440 := C 0x2b018d3a03810c01d9ce23fa04bb8c02f7c08001aa010e1037526d01ae01e80901840020 [Z a439]
private def a441 := C 0x243b0201982b01dadb24b404be8d02f7c08001c901aa010e10376d01ae01f80901890020 []
private def a442 := C 0x5524025c0101dbcd24e704c0af02f7c08001f8372e100e0101aa01ca0280090188001f []
private def a443 := C 0xc01813302c30101dbb924b604bffa01ffffe06d52372e100e0101aa01ca097d0021 [Z a442]
private def a444 := C 0x202f96f07d60f01d9cb23fa04bafd2080806d52372e100e0101aa08690023 [Z a440,Z a441,Z a443]
private def a445 := C 0x1a330c790201dcc424e904c2d32080806d52372e100e030101ae096f0023 []
private def a446 := C 0x1a03ee01830a860201d98923f204b9c614bf8001030e102e37526d085c0024 [Z a444,Z a445]
private def a447 := C 0x1f480201bd1601dea0258804c79402f7c0807e6d5537100301e807670021 []
private def a448 := C 0x332600655901dfb0259404ca8d02f7c080061037556d01880288076a0021 []
private def a449 := M 0x23361c018d0101e0dd25e604ce8b79fff0e002f101ca01886d55370603080180011e [] []
private def a450 := M 0xb410401aa4101e1d7268604d0c22fff9d8002e8028901ca018855370603080185011f [] []
private def a451 := M 0x412c04700b01e1ab268204cfd22fff9d8002e3028901ca01886d5537070189011f [] []
private def a452 := M 0xf533001e20101e0d425d204cde72fff9d8002d801ca01886d55370603087f011f [] [P a449]
private def a453 := C 0x392200545b01e2e7269004d3c6088080808003a002c6028b01ca01886d0607018d001e []
private def a454 := M 0x185d0001f47501e2cd269004d2f71ffffc8002c6028b01ca01886d1006077b011f [Z a453] []
private def a455 := C 0xd1800472501e3ec269404d6b20ff0808080039c02f402c601ca37100603a80801a30019 []
private def a456 := C 0x2e5a0401f62601e3eb269404d6ab0880808080039806103701ca02c602f4039c0801a2001a [Z a455]
private def a457 := C 0x4b01aa0603ba2701e3ea269404d6a405ef80808002f402e802c601ca371006039808019f001b [Z a456]
private def a458 := M 0x1b02830a05a40101e3c1269004d5ab0cdfa480029201ca01886d553710060801800120 [Z a457] []
private def a459 := M 0x701f440058c1301e0a825ca04cce80cdfa480028901ca01886d55370603087c0120 [] [P a452,P a451,P a450]
private def a460 := M 0x131c00552f01e08c25ca04cc930cdfa480028701ca01886d55370607760120 [] []
private def a461 := C 0xf2202560701e29c268a04d1f40cdfa480028a01886d553710060308700020 []
private def a462 := M 0x4d05dc580f9c3001e08b25ca04cc8701ffffe001ca01886d5537100603086f0121 [Z a461] [P a460,P a459,P a454,P a458]
private def a463 := C 0x13e1b01992c01e68826a204dc8301ffffe001fa01886d5537100603086f0021 []
private def a464 := M 0x1a806d401e111d50101e08a25ac04cbff438dc801ae01886d5537100603086e0122 [Z a463] [P a462]
private def a465 := C 0x27570201e31f01df8b259204c9ab438dc8019c01886d5537100607660022 [Z a448]
private def a466 := C 0x94100019f4a01e7bc278d04dfdb03e8808001c903063755018d01ae0280087c0020 []
private def a467 := C 0x4a320001897c01e78a278d04ded203e8808001c903556d018d01ae01fc07780020 []
private def a468 := C 0x1b470001b26201e8b127a104e1f801ccb08201ae6d55372e060301ce08720021 []
private def a469 := C 0x1a02871405a7019401e6f2278d04de853fff8003062e37556d018d01ae08700022 [Z a467,Z a466,Z a468]
private def a470 := C 0xc4e0001ce5a01ea8327a904e69c0cdfa480028906556d019601ae01e80292080192001e []
private def a471 := C 0x673d0601a52201e9b927a304e4d506a9a2ae01e801ae01965510060302800879001f []
private def a472 := C 0x2301ce1e04992501e9b627a304e4c62080800306102e556d019601ae086c0022 [Z a471,Z a470]
private def a473 := C 0xb3d0401ab2a01ebea27c504eaeb01ffffdff802e8028901ca370601c902c603820801a4001b []
private def a474 := C 0x4401840802e63901ebdb27c504eabf02f7c08001ca6d5537100601c90288080180001f [Z a473]
private def a475 := C 0x394c0401be1801eb8f27c104e98102f7c08001ca019c5537100601c90280080181001f []
private def a476 := C 0x1802e007d01ae01ee9927ea04f18717bbfff8028901c201aa6d55370601e802b60901a2001d []
private def a477 := C 0x562a0069018001eec727ea04f28417bbfff8028901c201ae01aa6d370601e802c60901a6001d []
private def a478 := C 0x4901900002ff01d901edee27ea04f08b02f7c08001c201ae01aa6d5537100601e8090190001f [Z a476,Z a477]
private def a479 := M 0x703e0001a401ae01efe128a304f59205fff3ee028901fc01e801ca01aa6d5507018d011d [] []
private def a480 := M 0x214c2e01c80c01f18328a304f8bb0ffffdf802ab0289028001e801ca01aa55070194011c [] []
private def a481 := C 0x19450001b25e01f0b128a304f6ea0ffffdf802a80289028001ca01aa553706080192001c []
private def a482 := M 0x202a65006800101efc8288104f4ca01ffffe001e801ca01aa6d55371006087f011f [Z a481] [P a479,P a480]
private def a483 := C 0x201d90004bc01db01edec27ea04f0833ffffe01c201ae01aa6d55372e10060901880021 [Z a478]
private def a484 := C 0x1db420001a8029d01edaa27ea04eedb3ffffe01be01ae01aa6d55372e100801810021 []
private def a485 := M 0x184a0801c50d01ddd4258004c5c72080807b6d55372e0306570123 [] []
private def a486 := C 0x202a42405f52301eb8427c104e8df208080019c6d55372e100607610023 [Z a475,Z a474]
private def a487 := M 0x1a307d901ff14bc0101df8a258e04c9a220808001886d5537100603075b0123 [Z a465] [P a464]
private def a488 := C 0x2302852005a51401e8ff27a104e3ba20808001966d552e10060307590023 [Z a472]
private def a489 := C 0x16802028d1801de9e258804c78c2080807e6d55372e1003075f0023 [Z a447]
private def a490 := M 0x714d103ed36880101ddd324fc04c5bf1ec0806d55372e10060307560124 [Z a489,Z a469,Z a488,Z a486,Z a484,Z a483] [P a485,P a487,P a482]
private def a491 := M 0xc410601a00701f2a428e904fbc71ec0807b55372e0305460124 [] []
private def a492 := M 0x12e037e1801dda524f904c4c11ec0806255372e0605460124 [] []
private def a493 := C 0x1460001b84701f49328ff0580b102f7c08001886d100301018601fc07620021 []
private def a494 := C 0x34410001a97501f5bc29c10583e605aad080028001aa2e1006018601ae0285080184001f []
private def a495 := C 0x693b00019f01a401f6b929da0586a407ffffe001c901ae371003018601ba0280080182001f []
private def a496 := C 0x13c00019f3d01f7a029da0588b001ffffe001ba018603102e376d01ca08770020 []
private def a497 := C 0xd441f01b20101f7e029f40589e505aad08001e80186010306103701ca0280097d001e []
private def a498 := C 0x5d3805019c0101f8b02a93058bb705aad08001e80186010306376d01ca0289090185001e []
private def a499 := C 0x15f0201ed4001f9852a98058d9902f7c08001ca6d100301018601c901fc0878001f []
private def a500 := C 0x6342d01820101f9e42a9a058f8602f7c08001ca3710060301018601c90280097c001f []
private def a501 := C 0x1a502d1018106e90301f7dd29dc0589d13ffffe01ae6d3710060301018601c909760021 [Z a497,Z a498,Z a499,Z a500]
private def a502 := C 0x1a701901d02ea1201f5a629bd0583ac2ad58001860106102e376d01aa08690022 [Z a494]
private def a503 := C 0x2701823e02cf4b01f48f28ff0580a02ad580018601030610376d018808610022 [Z a493]
private def a504 := C 0x4d3a0001a2018701facc2add05919706b1c08801ca01aa6d5b3706010188028909018d001f []
private def a505 := C 0x3c330c01802001fc952b9b0595d85defffe0029d01ca01ad370603028902e808018c001d []
private def a506 := C 0x3b633e02841d01fbe62ae90594d60fa0808002890306376d01ad01ca029d080183001e [Z a505]
private def a507 := C 0x5e2502620301fd812ba70597f30fa0808002890106376d01ad01ca02af080183001e []
private def a508 := C 0x5c01c344048b0101fbe52ae50594ce06b1c08801ca01ad6d5b370603010289090181001f [Z a506,Z a507]
private def a509 := C 0x12600732701fbac2add0593a806b1c08801ca01ad5b371006030102800979001f []
private def a510 := C 0x1a02bf4c06de2801fbab2add05939e0294e5a801030610375b6d01ad01ca09740020 [Z a509,Z a508]
private def a511 := C 0x2a65000298018f01fac42add0590fc2080800188010610375b6d01aa086c0022 [Z a504]
private def a512 := C 0x19f06a601de10ac4c01f48e28ff05809b2080806d372e100603010186085c0023 [Z a503,Z a502,Z a495,Z a496,Z a501]
private def a513 := C 0x4c460601b80b01f3c828f904fee32080806d5b372e03017b075b0023 []
private def a514 := C 0x1e20ad602b31c940c01f3c728f904fedc0fffe0010306102e375b6d085a0024 [Z a513,Z a512,Z a511,Z a510]
private def a515 := C 0x1b82a006801e201fe9d2bac059af00fffe001032e375b7b064a0024 []
private def a516 := C 0xf350001824401ffbb2bac059dfd02f7c08001ca01ad060e375e6d01aa0289090192001e []
private def a517 := C 0x67d0002b6018301fefc2bac059cdc0bd2a203060e102e375e6d085e0024 [Z a516]
private def a518 := M 0x294b0001c4740280c62bb105a0d820808001826d62372e0606590123 [] []
private def a519 := M 0x836080182290281912bb105a29c20808001886d62370e0601075b0123 [] []
private def a520 := M 0x301e11104b70101fffe2bac059f9e0cdfa862372e0e060106450125 [] [P a518,P a519]
private def a521 := C 0x1910bcb02b71ebe0a01f3a328f504fdfc0cdfa85b372e1006030107490025 [Z a514,Z a515]
private def a522 := C 0x1904b0018d0bb70101d8f423ec04b9810cdfa852372e100e0301074b0025 [Z a446]
private def a523 := M 0x2502ac5006be6701d4d0239804adb00cdfa849372e100e0601074d0125 [Z a433] [P a431,P a434]
private def a524 := M 0xa15ff03fc39c41901dda424f904c4b80cdfa855372e10060306450125 [] [P a492,P a490,P a491]
private def a525 := C 0x28d32157d2302839b2cb605a7ca01c2e68601ae6d4b100e04018801e508760021 []
private def a526 := C 0x1d5721502a12b0283932cb605a7ae7985800188040e10384b6d01ae086f0022 [Z a525]
private def a527 := C 0x19530007701c50284952ccb05a9ff01ffffe001c901ae6d4b1001c701e5077c001f []
private def a528 := C 0x666600028801cc02848e2ccb05a9e60180ffc001c710384b6d01ae01c907750020 [Z a527]
private def a529 := C 0x1401bb0003d601cf02848b2ccb05a9dc25e2c86d4b382e1001ab065a0023 [Z a528]
private def a530 := C 0x1cf01b21503c7650282d92cb605a69525e2c86d4b38100e040188075c0023 [Z a526]
private def a531 := C 0x6403c31a08fc050282a42cb305a5850fffe0040e102e384b6d07570024 [Z a530,Z a529]
private def a532 := C 0x322d026d1c0286af2ccd05afb30cf08063552e100405400024 []
private def a533 := M 0x673020294360286952ccd05aef208808055382e1004053f0125 [Z a532] []
private def a534 := M 0x1c570801d60a0288f32db505b6a106b1c480028901fb01aa6d433b06710121 [] []
private def a535 := C 0x201f004c3f0289f22dbf05b8ef108ffffc0e4301aa02800289029402cb07018a001f []
private def a536 := M 0x33d1701a020028ab12dc305ba890ffffdf802be02950289028001aa0573011f [] []
private def a537 := M 0x3d4b0801ca29028b9e2dfa05bca30ffffdf802ac02aa0289028001aa3b060181011f [] []
private def a538 := M 0x18f451c01b037028bef2e8205bdfa0fffd08002ac0289028001aa3b0e0107780120 [] []
private def a539 := C 0x1570201e30d0289d92dbd05b8a30fffd08002940289028001aa433b0e077f0020 [Z a535]
private def a540 := M 0x7203836107ea180289ce2dbd05b88004b3a080028001aa433b100e0107620122 [Z a539] [P a536,P a537,P a538]
private def a541 := C 0x2a260466060288ad2db105b4e504b3a08001f601aa6d433b0e06620022 []
private def a542 := C 0x273d0001a664028cdf2e9e05c09707ffffe001033b436d01ae01e40289087a0021 []
private def a543 := C 0x2729006850028def2ea405c3aa0fffd080028001f6433b0e0302b607720020 []
private def a544 := C 0x5b510301d314028ed42eb905c5b90fffd080028001fa3b100e030295076c0020 []
private def a545 := C 0x2b2d046e220290c82ef005caca0197dcb8e002e8010e3b01fa028902ac038b080199001d []
private def a546 := C 0x2a5a1401ec1002909c2ee005c9ce5ffffcc002ac028901fa3b0e01029202e8080194001e [Z a545]
private def a547 := C 0x1e62a0572250290fb2ef405cbc517bbfff8010e3b436d01fa028902b4080183001f []
private def a548 := C 0x257e3802d503028ffd2ebc05c8f017bbfff80292010e3b6d01fa028902ac08018b001f [Z a546]
private def a549 := C 0x1c201e83d04ea1f028fe12ebc05c8a409bde3c6028901fa6d433b0e0102920801820020 [Z a548,Z a547]
private def a550 := C 0x1932f007001c20291c92ef905cd8e09bde3c6028901fa6d3b0e03029507740020 []
private def a551 := C 0x2a01850302e017028ed12eb905c5a606afd48001030e103b4301fa028008690021 [Z a544]
private def a552 := C 0x5a02d13d06ea20028fe02ebc05c89d06afd48001030e3b436d01fa028908710021 [Z a549,Z a550]
private def a553 := M 0x1633100189010293b32f9d05d1fe2cdeb08002cc02b602ac01fb3b1003070180011e [] []
private def a554 := M 0x106130028b0202938b2efd05d18a0ffffdf802b602ac028001fb3b1003077d011f [] [P a553]
private def a555 := M 0x92a0072330292d82ef905cff80fffd0800292028001fb01ae433b100701800120 [] []
private def a556 := M 0x1301905603870102938a2ef905d1850fffd08002ac028001fb01ae3b100307780120 [] [P a554]
private def a557 := M 0x2f31000184600295a52ff705d6f71ffffc8002cb02b60292028901fb6d43070198011e [] []
private def a558 := M 0x1f3f1001a50a0294bd2fdf05d4e4138efbf402ac0292028901fb01ae6d3b070191011f [] []
private def a559 := M 0x201c71804840b0294bc2fdf05d4df0fa080800292028901fb01ae6d433b0701880120 [] [P a558,P a557]
private def a560 := M 0x1a02933c05bc0c0294bb2fdf05d4da06b1c480028901fb01ae6d433b0307770121 [] [P a559]
private def a561 := M 0x201e85a04fc3f0292cc2ef905cfcd06b1c480028001fb01ae433b1003076f0121 [] [P a555,P a556]
private def a562 := C 0x19024005f01b40297b830a205dcb20ffffdf802890282028001ae430e02c9070189001f []
private def a563 := C 0x656b03029b0302979c309f05dbe407ffffe0030e4301ae02800282028907760020 [Z a562]
private def a564 := C 0x6a470401c33e0299cb30a805e28517bbfff80e4301ae028002890292029402cb0801a1001e []
private def a565 := C 0x27430001ba6a029a9230ac05e3c817bbfff80e3b4301ae02890292029402cc080199001e []
private def a566 := M 0x113a0401a50c029af030ac05e5d802fffff480038402b40295028001ae3b0e07018f011d [] []
private def a567 := M 0x2372e018e01029ce330f305eaec088080808003a802cc02cb0295028901ae0e07019e011a [] []
private def a568 := M 0x9774202b80e029cc030eb05ea8679ffffe0038b02cc02cb0295028901ae0e07019c011c [] [P a567]
private def a569 := M 0x2512d01dc09029db731ad05ecbe2ddffff402d802cb02950292028001ae0e070197011d [] []
private def a570 := M 0x163b0001a151029ebc329005efb9088080808003a802f102cc029501ae3b0e0701970119 [] []
private def a571 := M 0x397f2902de01029ea4328205eeea0197dcb8e0038b02f102cc029501ae3b0e070195011b [] [P a570]
private def a572 := M 0x133923019b08029bc130b405e7b517bbfff802b602950292028902803b0e07018e011e [] []
private def a573 := M 0xf01c451049201029e8931da05ee9c17bbfff802cc02950292028901ae3b0e07018c011e [] [P a571]
private def a574 := M 0x101fa7f059708029c8f30db05e98517bbfff802cb029502920289028001ae0e070194011e [] [P a568,P a569]
private def a575 := M 0x331087b01029ff632af05f3970ffffdf802b602aa029202890280433b070194011e [] []
private def a576 := M 0xb3922018f0102a0e532d005f5bc01b6ffffb8038402cc02b402ac01ae3b0e01080198011c [] []
private def a577 := C 0x8450201b60b02a1b6338305f78f5defffe002f502cb02ac0292028902800e010801a0001c []
private def a578 := M 0x294a018401c30902a38433be05fbb70197dcb8e0038b038402cc02b602ac3b0e010801a1011b [] []
private def a579 := C 0x2e3c0001a26a02a29333bc05f98479ffffe002f502cc02ac029202893b0e01080198001c []
private def a580 := C 0x131b004b2e02a2cf33bc05faa679ffffe002f902cc02b602ac0292028901070199001c []
private def a581 := M 0x101ee01b404f60102a28933a505f8e62ffffeba02cc02b602ac029202893b0e01080197011d [Z a579,Z a580] [P a578]
private def a582 := M 0x202f301f607dd0e02a1b3338305f6fe0ffffdf802b602ac0292028902803b0e01080194011e [Z a577] [P a581]
private def a583 := M 0xe7a4802be0202a0b932bb05f4c00ffffdf802b402ac0289028001ae3b0e01080190011e [] [P a576]
private def a584 := M 0x12b14790202a4a634f905fedb0ffffdf802be02ac02920289028001ae01070190011e [] []
private def a585 := M 0x1590601e82a02a5a835da0681b717bbfff802cc02b602b40289433b0e0108018f011d [] []
private def a586 := M 0xf521b01cf3002a6ad368d0684910ffffdf802be02b6029202890280430107018c011e [] []
private def a587 := M 0x3101a54803b70f02a58735c50680d60fffd08002b40289028001ae433b0e01080187011f [] [P a585]
private def a588 := M 0xc04e701ff0cfe13029ae930ac05e5b70fffd080029502920289028001ae3b0e070189011f [] [P a566,P a572,P a574,P a573]
private def a589 := M 0x3681002860c029fd032ab05f2b50fffd08002aa02920289028001ae433b07018f011f [] [P a575]
private def a590 := C 0x1301b30603f3090299b630a605e1c40fffd080029402920289028001ae433b0e080196001f [Z a564,Z a565]
private def a591 := C 0x21c024c0402a7ce36b80687c317bbfff802b6030e3b0289029402ac02cc080196001d []
private def a592 := C 0x63550401f23202a7a036b80686b9108ffffc02ac0294028902803b0e0302b6080193001e [Z a591]
private def a593 := C 0x352700715c02a7fc36bc0688bc108ffffc02ac02940289028001ae0302be07018f001e []
private def a594 := C 0xe1b004e2902a8af36bc0689ce108ffffc02ac02940289028001ae3b0e02c90801a1001e []
private def a595 := C 0x22480001ae6a02a8eb36be068af20fffd080030e3b4302800289029402b608018a001f []
private def a596 := C 0x702b00606b43402a79e36b80686aa0cefeb8802940289028001ae433b0e030801850020 [Z a592,Z a593,Z a594,Z a595]
private def a597 := M 0x3513001d20702a9ce36be068cde0cefeb8802950289028001ae3b0e0307780120 [] []
private def a598 := C 0xa470001b4510298ee30a605e0880cefeb88028f0289028001ae433b01077b0020 []
private def a599 := M 0x340de9069224ee0a0299b530a605e1bc0cefeb8802920289028001ae433b0e010801860120 [Z a590] [P a588,P a589,P a583,P a582,P a584,P a587,P a586]
private def a600 := M 0x2464201b40302aa9f36ee068eb00cefeb8802aa0289028001ae433b03077e0120 [] []
private def a601 := C 0x1a4a0201bb2e02ab9937c40690e307ffffe002940292028001ae433b100e0801890020 []
private def a602 := C 0x22b00652d02ac8337ca0692f707ffffe002970292028001ae433b0e010801850020 []
private def a603 := M 0x1d701cc1104862f02ab9837c40690db06b1c4800292028001ae433b100e0108790121 [Z a601,Z a602] []
private def a604 := C 0x3b019b03039d09029796309f05dbce06b1c4800282028001ae43100e0307690021 [Z a563]
private def a605 := M 0x523c0401943b0298b130a205deeb06b1c4800287028001ae433b0e01076f0121 [] []
private def a606 := M 0x1a2168407b63a9c0a029795309f05dbc404b3a080028001ae433b100e030108680122 [Z a604,Z a598,Z a596] [P a605,P a599,P a597,P a600,P a603]
private def a607 := C 0x276915029867028dd82ea405c2dc04b3a08001f601ae6d433b0e0307680022 [Z a543]
private def a608 := C 0x59490001b301a202ad9937d50695e004b3a080028201ae6d43100e0307640022 []
private def a609 := M 0x1530001c65402ade737d506979e04b3a080028901ae6d433b0e030108700122 [] []
private def a610 := C 0x677a0602cc65028cde2e9e05c09004b3a08001e401ae6d433b100301086d0022 [Z a542]
private def a611 := C 0x40048a400ad227028ec12eb905c4f404b3a08001fa6d433b100e030108640022 [Z a551,Z a552]
private def a612 := M 0x2804ac01a60bb1400292cb2ef905cfc604b3a08001fb01ae6d433b1003076a0122 [] [P a561,P a560]
private def a613 := C 0x1a95f0001e9028802aed437de0699a30fffd0800292028001b03b0e028902ac070188001f []
private def a614 := M 0x6604cb6f0bf4110288922daf05b48f438dc801aa6d433b100e01075d0123 [Z a541] [P a534,P a540]
private def a615 := M 0x421f109bd598e66028cdd2e9e05c083438dc801ae6d433b100e030108630123 [Z a610,Z a607,Z a611,Z a608] [P a612,P a606,P a609]
private def a616 := M 0x42f00793302b0a937de069db020808001aa0182433b10054f0123 [] []
private def a617 := M 0x7027e30acc68a9010288892d9205b3e81ec0806d433b100e030107500124 [Z a613] [P a614,P a615]
private def a618 := M 0x21690402926902aff337de069ca11ec0800182433b100305420124 [] [P a616]
private def a619 := C 0x2f0360001a003a602b1e038b606a19101cfcd808002be028906446d01ca038b070188001e []
private def a620 := C 0x1bd3500019201f202b39438b606a59a01cfcd808002e8029201ca440e0602cb038408019b001d []
private def a621 := C 0x28f430001be02d202b2b438b606a3885defffe002cb060e446d01ca029202d8080190001e []
private def a622 := C 0x18401820002db028602b38038b606a4dd5defffe002cb0289060e4401ca029202e8080196001e [Z a620]
private def a623 := C 0x22c1c750302b58338b606aa8f01ffffdff8038b02e801ca3b0e0602f103940801a2001b []
private def a624 := C 0x307e3e02c13b02b4cb38b606a8fe2ef7ffee02d8060e3b4401ca029202e808018e001e [Z a623]
private def a625 := C 0x2e01c43e04807f02b48738b606a7c31ffffc80029201ca6d443b0e0602d8080185001f [Z a624]
private def a626 := C 0x2ee5f00028b03cd02b1b938b606a0aa1ffffc80029201ca6d4406028902be070183001f [Z a619]
private def a627 := C 0xb04b73e0bfb03cf02b1b738b606a09b03e8808001ca6d443b0e0603028908710021 [Z a626,Z a621,Z a622,Z a625]
private def a628 := C 0x18410201a30102b6c1398f06ae8504e595c001ae77493b100e01028008720021 []
private def a629 := C 0x45490401cc0102b7d639c406b19407ffffe001040e3b7b01ae01bc028008740020 []
private def a630 := M 0x3532d01d30102b8e339c806b49001bffffa01ca7b6d493b0e0401086d0121 [] []
private def a631 := M 0x1a601f06505850102b7cb39a906b0e930808001ae7b6d493b0e0401086c0122 [Z a629] [P a630]
private def a632 := C 0x53a00018f3f02baa23a8e06b7ff01cbf5807e6d493b100e040101ca09750021 []
private def a633 := C 0x38500401cb1702bbf53abe06bcb71ffffc8002b6060e3b496d0183028902cd09019a001e []
private def a634 := C 0x2901a70603a82c02bbe03abe06bbf707ffffe0060e3b496d018301ae01b0028909018f0020 [Z a633]
private def a635 := C 0x25430001b16802be873b8206c1e906afd480028001d601ca493b0e0601028909018a001e []
private def a636 := M 0x6401823d02ca0f02bdf83ae306c1bf01bd9be001ca01836d493b100e060109770121 [Z a635] []
private def a637 := M 0x282d087d2702bd893ac406bfa301bd9be001ba01ae01836d493b100e087d0121 [] []
private def a638 := C 0x232e17722802bdb63acc06c0a001bd9be001bc01ae01836d3b100e060109790021 []
private def a639 := M 0x5d03bd7a08f00402bbc43aa606bba730808001ae01836d493b100e060109760122 [Z a634,Z a638] [P a637,P a636]
private def a640 := C 0x44c0001ca5002c0ac3ba306c7c63ffffe01ae0106103b6d019b01c708710020 []
private def a641 := C 0x34320001856602c1c03bab06cac73ffffe01bc01ba01ae01ab6d3b1007780020 []
private def a642 := C 0x84d0001c35502bf893ba006c4a825e2c801896d493b100e04075c0023 []
private def a643 := M 0x19b02bd7d06cc1102b789399106afb925e2c87b6d493b0e040107590123 [] [P a631]
private def a644 := C 0x17f0002cc018002b9e13a8e06b6ca25e2c87e6d493b100e040108610023 [Z a632]
private def a645 := C 0x60460301b30802bfd63ba006c5eb25e2c8018d6d493b0e060401085f0023 []
private def a646 := M 0x13d1401a50102bae03a8e06b99625e2c801826d493b100604075b0123 [] []
private def a647 := M 0x5503ec7e09ed0102bb9d3aa206babb25e2c801836d493b100e060108630123 [] [P a639]
private def a648 := M 0x16c0402970102c1b93ba706cab025e2c801ab6d493b100601075b0123 [Z a641] []
private def a649 := C 0x12e00702f02c18b3ba706c9c025e2c8019e6d49100e060401085b0023 []
private def a650 := C 0x115c0201e91502b6ad398f06add025e2c8776d493b100e01075a0023 [Z a628]
private def a651 := M 0x1e0c8f02c21fb60102b6ac398b06adc417ffb86d493b100e06040108580124 [Z a650,Z a644,Z a642,Z a645,Z a640,Z a649] [P a643,P a646,P a647,P a648]
private def a652 := C 0xb2702681b02b5fb398906acc417ffb861493b100e0601074f0024 []
private def a653 := M 0x32b0c701b02c2be3bcd06cd8017ffb87b493b0e040106480124 [] []
private def a654 := C 0x9460001bd4f02c49e3c9c06d1b42080807b033b4b6d01ab065b0022 []
private def a655 := C 0x763b13019b3902c3bc3c8906cfbc2080807b030e3b4b6d018307630022 []
private def a656 := C 0x1b429006901dd02c5e23cc706d5c507ffffd08002cb01ca01aa0e060183028902cc039d0901b10019 []
private def a657 := C 0x1de4a0001ba02a802c5973cc706d4844ba4908002cc028901eb0183060e01ca02cb02e50901b0001a []
private def a658 := C 0x225a0001e67c02c6c33cc706d7b2209fefe002cb028001ca01aa0e06018301eb02d80901a9001b []
private def a659 := C 0xb1f00582a02c7bf3cd306d9f607ffffd08002f101eb063b01ca02cc02e503a90801ac0018 []
private def a660 := C 0x341f16601802c8c93da106dcdf07ffffd08002f10183060e3b01aa01ca02cc039d0901aa0018 []
private def a661 := C 0x17734c02b00202c7bd3cc706d9e72ef7ffee02d801eb0183060e3b01ca02cc02e50901a8001a [Z a659]
private def a662 := C 0x1de6941029f0202c8c53d9306dccb2ef7ffee02d80183060e3b01aa01ca02cc02e90901a6001a [Z a660]
private def a663 := C 0x19831007c01c902c9c33dd406dfaa07ffffd08002e902e5028901ca02cc02e703a90701b20018 []
private def a664 := C 0x14c0001be4d02cabf3dd406e1e004df808080038402e902cc01ca06018302fc03910801b50017 []
private def a665 := C 0x62790002b801db02c9b13dd406def13cfffdfe02e5028901eb01830e01ca02cc02e70801aa001a [Z a663]
private def a666 := C 0x1a702963a05bb01dc02c9b03dd406deee209fefe002cc01ca3b0e06018301eb028902e50901a5001b [Z a665,Z a664]
private def a667 := C 0x49580001da01a102cbcc3e8e06e4b82ef7ffee02e501eb01830e01ca028002d802e70801aa001a []
private def a668 := C 0x402a60005e302aa02c5953cc706d3fc1ebfff80028901eb0183060e01aa01ca028002cb0901a6001c [Z a657,Z a656,Z a658]
private def a669 := C 0x2b12010591a02c4ee3cb706d3901ebfff8002890183060e3b01aa01ca028002b809019e001c []
private def a670 := C 0x2707df01f213e80602c4e73c9c06d2f71ec3c86d4b3b100e0603018308620023 [Z a669,Z a668,Z a661,Z a662,Z a666,Z a667]
private def a671 := C 0x1e0995028517bf3b02c3ba3c8906cfb40cf0800304060e103b4b6d08570024 [Z a655,Z a654,Z a670]
private def a672 := C 0x3390301a72602cdad3e9206e8e30cdfa8010e103b525406480024 []
private def a673 := C 0x3e3c0001997a02ced33eb206eca845edcc01c26d55543b100607650022 []
private def a674 := M 0x27700402a20102ceb63eae06ebd50bd2a255543b100605420124 [Z a673] []
private def a675 := C 0x27570401dd1802ccd53e8e06e7810880804f3b100e06030107450025 []
private def a676 := M 0xd573301da0b02cfd73ec106eeee088080553b10060403063f0125 [] []
private def a677 := M 0x13f2001a8010287c92cd905b2b30880803f3b100e060406410125 [] []
private def a678 := C 0x101890902f02702cdac3e9206e8de088080523b100e04030107450025 [Z a672]
private def a679 := C 0x104f401900d9e0802b18437e4069f8f088080443b100e0603063f0025 [Z a627]
private def a680 := M 0x50d9d038522a80102b5f838f406acad088080493b100e06040107470125 [Z a652] [P a651,P a653]
private def a681 := C 0x10380801870302d0b83ef406f0e00880805b3b100604030107430025 []
private def a682 := M 0xb01a22603a00102ceb53e9b06ebce088080543b100e060106410125 [] [P a674]
private def a683 := M 0x828fc0aeb6bb4010288882cf905b3db088080433b100e0301063f0125 [] [P a617,P a618]
private def a684 := C 0x22420001ab6402d2ed3feb06f79902f7c08001c26d3f3e10060401e808700021 []
private def a685 := M 0x5592901e30102d1d63fbb06f4933fff8001ae6d3f3e2e10060408690123 [] []
private def a686 := C 0x662a0069019002d2c13feb06f6aa3fff8001be6d3f3e2e100407610023 []
private def a687 := C 0x256a1b028c6602d2eb3feb06f7933fff8001c26d3f3e2e10060408680023 [Z a684]
private def a688 := M 0x33362001920e02d48340b306faa330808001ae753f2e100604075b0123 [] []
private def a689 := C 0x36590001e3018f02d5bd40d806fea214aaaf92028904063e7801c201c902b6080186001f []
private def a690 := C 0x1a13d0001a001de02d4ee40d806fcd23ffffe01be01ae783e2e100407660022 []
private def a691 := C 0x14018d0002e401a102d5ab40d806fdf23ffffe01c201ae783e2e100604086d0022 [Z a689]
private def a692 := M 0x13028e3805be0102d4eb40d306fcc238f3d001ae783e2e100604075b0123 [Z a690,Z a691] []
private def a693 := M 0x202a56205f50202d1d53fbb06f4872080806d3f3e2e10060407560124 [Z a686,Z a687] [P a685]
private def a694 := C 0x22e0401810302d1a73fb706f3862080806b3e2e10060406460024 []
private def a695 := M 0x6350701830102d7e4419607848d20808001883f3e100604064a0124 [] []
private def a696 := M 0x12b086d0102d7b9418e0783a020808001833f3e2e100606500124 [] []
private def a697 := M 0x284a3601d40202d3fa409d06f9fc208080753f2e10060406480124 [] [P a688]
private def a698 := M 0x402a93806870d02d4df40d306fc98208080783e2e10060406480124 [] [P a692]
private def a699 := C 0x31a00481d02d18d3fb706f2be2080806a3f2e10060406460024 []
private def a700 := C 0xd1b00482802d4c440d306fbd0208080773f3e2e1005470024 []
private def a701 := C 0x4c1e00566a02d8ca41c30786ab04e591bc01032e3e01f0028906550022 []
private def a702 := C 0x1d500001da6d02d8c741c30786a00398e18001f03e2e10030106480023 [Z a701]
private def a703 := M 0x6d260b690102d8a141b80785b70398e18001dc3e2e10030106490123 [] []
private def a704 := M 0x4d31007a7e02dae341e4078c9620a080018862433e0105490123 [] []
private def a705 := M 0x1a41f005b01c302da9e41e4078ad220a0806d62433e2e0106550123 [] []
private def a706 := C 0x392a026d1b02dbc641e4078e9402f7c0806d6a43100101aa01e8076a0020 []
private def a707 := C 0x39f34057f3202dd9d428e0792ce0fa0808002896d43030101ae01e802c8080185001e []
private def a708 := C 0x2c52d007302f202ddfe42930794c707ffffe002926d6a43100101e802b6080186001e []
private def a709 := C 0x2c5560001e5039b02ddd542930793d507ffffe001e801ae0110436a6d0292080181001f [Z a708]
private def a710 := C 0x39b5a1301eb0502dcfb42800791ea07ffffe001e801ae0103436a6d0289087d001f [Z a707]
private def a711 := C 0x1ba440001ad01fe02def242930796f00ffffdf80295028901c901ae0280029202c807019d001c []
private def a712 := C 0x61480001c201a902dfc742930798c90ffffdf802b6029202800101c9028902ac02c80801a8001b []
private def a713 := C 0x47720002a801b902dfb7429307989f07ffffe00292028001ae016a01c9028902ac08019b001d [Z a712]
private def a714 := C 0x2501f20004f2029702ded942930796a807ffffe0028901c96a430101ae02800292080192001e [Z a711,Z a713]
private def a715 := C 0x14400401a92002dcac41fc07909302f7c08001c96d4310030101ae01e308730020 []
private def a716 := C 0x29e01e61304d91402dcec42800791bc02f7c0806d6a4310030101ae01e808700020 [Z a710,Z a709]
private def a717 := C 0x1032087e2102e1a242a9079d8f1ffffc8001ca6d432e030101e302d8087d001e []
private def a718 := C 0xb5c1c02841302e0fd4295079c9306b1c48001e301032e436d01ca0289087a001f [Z a717]
private def a719 := C 0x34490001b77d02e2d642b607a0d60ffffdf802ac028901ca2e010280029202c808019d001c []
private def a720 := C 0x194550001d601e902e1ea42b6079ec40e9cf280029202802e6a01ca0289029507018f001d []
private def a721 := C 0x901e60304bc0102e1e442b3079eb302f7c08001ca6a432e1003010280086e0020 [Z a720,Z a719]
private def a722 := C 0x407bd7e13ab0202dcaa41fa0790893fff806d6a432e10030101ae08680022 [Z a715,Z a716,Z a714,Z a718,Z a721]
private def a723 := C 0x3608c0019615f53602dbab41e4078dc71ec0800103102e436a6d07550023 [Z a706,Z a722]
private def a724 := C 0x3c520601d00302e49e42fa07a4ca02f7c080010310436d7501f9075e0021 []
private def a725 := C 0x1f2602621e02e68b43b307a9c9088080808003a603a3756d431003077e001e []
private def a726 := M 0x146b3502932a02e5ff43b307a9a607d080808003a301ae756d4310030775011f [Z a725] []
private def a727 := C 0x322100555302e5d643b307a8be07d080808003a002ef01ae756d4303070184001f []
private def a728 := M 0x101cb4504900102e5bd43af07a7f479fff0e002ef01ae756d43100307720120 [Z a727] [P a726]
private def a729 := C 0x83800019a4002e78f43f807ac9679fff0e002f401ae756d4310030108760020 []
private def a730 := C 0x4a580001d601a202e7e6448307ae8401bd9be001c20188756d43100301086e0021 []
private def a731 := M 0x1029c6305f10102e5bc439907a7e301bd9be001ae0188756d43100301086f0121 [Z a729] [P a728]
private def a732 := C 0x6410001b24702eac4448807b58401ffffe0019c756d432e100101ca08760020 []
private def a733 := M 0x213f3f01a40202ec9544d207b9b70cefeb880295028001e801ae01aa7510070187011d [] []
private def a734 := M 0x422c246f0902ecec459107bb9c0cefeb8802ac028001e801ae01aa75100108018d011d [] []
private def a735 := M 0x743d1901991102edc945b507bd8607ffffe00295028901e801ae01aa756d07018f011d [] []
private def a736 := C 0x112800643902eda145b507bca207ffffe00294028901e801ae01aa756d4308019c001d []
private def a737 := M 0x3201a81903a33a02eda045b507bc9d05fff3ee028901e801ae01aa756d430108018c011e [Z a736] [P a735]
private def a738 := M 0x3a018f6302f70602ec9144d207b9a605fff3ee028001e801ae01aa75431001080184011e [] [P a733,P a734]
private def a739 := C 0x2f470401b02102eed945ce07bfe302f7c08001fa01c901aa756d431001087f001f []
private def a740 := M 0x2502f1018b07b41102ebe444c307b8a702f7c08001e801ae01aa756d431001087f011f [] [P a738,P a737]
private def a741 := C 0x1570001d85802eb8c44bf07b6c801bd9be001c201ae01aa756d432e10010901890020 []
private def a742 := M 0x1704e601cd0c8b0102eb8b44a307b6c330808001ae01aa756d432e100108770121 [Z a741,Z a739] [P a740]
private def a743 := C 0x1a43000018601d402f0b4468807c490108fffc0028901e8037501ae01b0028002ac080199001c []
private def a744 := C 0x4f3a00018e018902f0ff468807c5d807ffffe0028001b001ae75431001e80292080194001d []
private def a745 := C 0x1701c80003fb01df02f0a9468807c3ec01ffffe001b001ae756d43100301e8087e001f [Z a743,Z a744]
private def a746 := C 0x93800018d4102f2a946a507c8ff02f7c08001ca010310437501c201c90280090189001e []
private def a747 := C 0xb01f81805800302f08545f007c3813ffffe01b001ae756d432e100308760021 [Z a745]
private def a748 := C 0x226e3502a10b02f1fd468807c8813ffffe01c201ae756d432e100301097c0021 [Z a746]
private def a749 := M 0x17530001d06a02e9d5448607b2de3080800197756d432e10065e0122 [] []
private def a750 := C 0x1b6440301ba4302e8c5448307afea308080018d756d432e0301075e0022 []
private def a751 := C 0x6a4c0001ba01b602e989448607b1a43080800193756d2e10030107590022 []
private def a752 := M 0x43039b018308c40202e5aa438007a7a63080800188756d43100301075c0122 [Z a730] [P a731]
private def a753 := C 0x2018d0602e30402e49d42fa07a4c33080800180756d43100301075a0022 [Z a724]
private def a754 := C 0x1620202921702eaa8448607b4ae308080019c756d432e100107620022 [Z a732]
private def a755 := C 0x38f3200018403c102f49d46e007cdf201ffffe001ae013e436d018801aa01ce080182001f []
private def a756 := C 0x2c33100018202f402f4ea46e007cfc407ffffe001ce01ad6d433e0101ae0292080187001e []
private def a757 := C 0x38d660502960902f3eb46db07cce4208080013e436d0188018d01aa076d0021 [Z a755]
private def a758 := C 0x4d5c0001e601a902f6b546e007d3db0ffffdf8029201ca01ad01933e100102cc080189001c []
private def a759 := C 0x4901a10003a601ea02f5f446e007d2a50397e7a801ca01ad01933e10030102800875001e [Z a758]
private def a760 := C 0x199460301af3a02f8c446fe07d9840397e7a801ca01c201ad01aa6d433e01028909019a001d []
private def a761 := C 0x2201fa000586029c02f5c246e007d1a2208080019301886d3e100301075b0022 [Z a759]
private def a762 := M 0x7a01991d03861902f89046e407d7f720808001aa01886d433e100107660122 [Z a760] []
private def a763 := C 0x29c01de0504d81002f3e446db07ccca208080018d01886d433e030107600022 [Z a757,Z a756]
private def a764 := M 0x2c410401a22202f7bc46e007d6a8208080019701886d433e1006600122 [] []
private def a765 := M 0x570f8a03e126f70e02e49342fa07a4a3208080756d432e10030107570123 [Z a753,Z a750,Z a751,Z a754,Z a747,Z a748] [P a752,P a749,P a742]
private def a766 := C 0x1b3c0001965702f39d46db07cb9a2080807c6d433e2e0306550023 []
private def a767 := M 0x8470401af3402f9ef478107dca81ec08001887543100301064b0123 [] []
private def a768 := M 0x1f701ca43049b0102d8a041a10785a71394cc563e2e10030106440124 [Z a702] [P a703]
private def a769 := M 0x37018f00038201c602da9b41e4078ac11394cc62433e2e0105440124 [] [P a705,P a704]
private def a770 := M 0x4a15c7048737d40f02e49242fa07a49a1394cc6d433e2e10030107540124 [Z a766,Z a763,Z a761] [P a765,P a764,P a762]
private def a771 := C 0x1c631007f01f702d9ea41e40789c21394cc5e433e2e1003064c0024 []
private def a772 := C 0x524b0501c11802fcaa47b807e38105ef8080800306103e6701ae01e8039c087d001e []
private def a773 := C 0x182800684002fc8247b807e29905ef80808002e803103e6701ae039b077b001e []
private def a774 := C 0x3450601c00202fb9c47aa07dff667e6b08001e801ae3e1006036d02df087a001f []
private def a775 := C 0x22500652702fdd747bf07e6c533f397e002d801fd01ae3e060301c902e808018e001d []
private def a776 := C 0x42610202852d02fdd147bf07e6b333f397e001c96d03063e01ae01fd02d8080185001e [Z a775]
private def a777 := C 0x251d004b4202feb247c107e8b833f397e0028901c96d3e01ae01fd02e307018f001e []
private def a778 := C 0x23d02019e0102ffe847c507ec8f0196c7a18002f801c96d06103e02b6038b080195001c []
private def a779 := C 0x183d0001a25502ff9447c507eab079ffffe002b601fd3e100601c9029202e8080194001d []
private def a780 := C 0x1d01b81e03e10402fef047c107e9d207ffffe001fd01ae3e10066d01c90292080186001f [Z a779,Z a778]
private def a781 := C 0x401b70403e50e02fdb947bd07e5ed07ffffe001fd01ae3e06036d01c90289080182001f [Z a776,Z a777]
private def a782 := C 0x1db391301a03703819047eb07efdd03ffffbde002cc01c903063e6702b6038408018f001c []
private def a783 := C 0x1a2731302bd3803818f47eb07efd51ea1c08002b6673e060301c9028902cc08018a001d [Z a782]
private def a784 := C 0x6901b41303f34003818747eb07efb717bbfff8028901c903063e67028002b6080187001e [Z a783]
private def a785 := C 0x40460c01bb040380c147df07edfc17bbfff8028901c903063e01ae028002ad080189001e []
private def a786 := C 0x2f3a000196690382bb47fe07f3aa17bbfff8028901c9063e6701ae028002c9080195001e []
private def a787 := C 0x502df1f07b4050380c047df07edf507ffffe0028001ae673e060301c90289080182001f [Z a785,Z a784,Z a786]
private def a788 := C 0x2e01fe1705ac0102fb9b47a607dfea03e880806d0306103e6701ae01e808710020 [Z a774,Z a773,Z a772]
private def a789 := C 0x1f103934f08b7180380ad47df07edbe03e8808001c90306103e6701ae028008750020 [Z a787]
private def a790 := C 0xd3a000197470384ea48ae07f9b833f397e002d801fd3e2e060301ca02e8080188001d []
private def a791 := C 0x5e34180188020385bf48b007fb9833f397e002d83e2e06036d01ca02f8080184001d []
private def a792 := C 0x5e01991a0394570384da48ae07f98c33f397e001ca6d03062e3e01fd02d8087f001e [Z a790,Z a791]
private def a793 := C 0x342a00715e0385f348c807fca033f397e0028901ca6d2e3e01fd02e3070189001e []
private def a794 := C 0x72d006e3403869d48c807fd9133f397e0028901ca03062e3e01fd02e8080185001e []
private def a795 := C 0x51420301b9030386ce48c807fe8817bbd18801ca6d06102e3e01fd02b4080181001e []
private def a796 := C 0x1823d00019e01bf0383f248ae07f6f105c69a9a01fd3e2e066d01ca02870776001f []
private def a797 := C 0x18f461201b8410387a048cb07ffed5defffe002ad02803e2e060301ca02d8080186001d []
private def a798 := C 0x28570001df7f0387f648dd0881ce17bbfff8028901ca062e3e67028002c908018f001e []
private def a799 := C 0x1ad420001a901ef03898b48e20884d10ffffdf8029201ca06102e3e028002ad080187001e []
private def a800 := C 0x1f001ec1704eb4303879e48cb07ffe306beb3800280673e2e060301ca0289087c001f [Z a797,Z a798]
private def a801 := C 0x4703a91d08ea01c00383f148ae07f6ec03e8808001ca6d0306102e3e01fd086f0020 [Z a796,Z a792,Z a793,Z a794,Z a795]
private def a802 := C 0x1c108d601a117840102fb9a478d07dfe301cfcce001ae673e1006036d01c908700021 [Z a788,Z a781,Z a780,Z a789]
private def a803 := C 0x6e0ef301d527be0202fb99478d07dfe03fff806d0306102e3e6701ae08690022 [Z a802,Z a801,Z a800,Z a799]
private def a804 := C 0x15570001db6c038a8e48e20887a21ec080672e1006037506480023 []
private def a805 := C 0x1f430037c15038ae548e20888fd1ec080673e2e037b05460023 []
private def a806 := C 0x435e0001ec01a1038be848e5088bc91ffffc8001e86d4410067501ca02e5080187001d []
private def a807 := C 0x3601b00003b401e6038ba348e5088a9b0fffe06d442e1006037507570023 [Z a806]
private def a808 := C 0x1e710af01d82ba72802faf3478d07def10bd2a20306102e3e6706450024 [Z a803,Z a804,Z a805]
private def a809 := C 0x25400001ad65038dcf48fa08909c0fffe00406102e3e495e6d08650023 []
private def a810 := C 0x83a24019f1d038ee549970893c01ebfec988203ac01ad6d49100102ed03c008019c001e []
private def a811 := C 0x3701804102d801038ec448fc0892e309d3fdffe002ed0110496d01ad03ac077d001f [Z a810]
private def a812 := C 0x383a02019628038fd349bd0895e109d3fdffe002ed01063e496d01ad03b5080189001f []
private def a813 := C 0x136110192100391d04a88089b890ff080808003b501ae6d3e01018802ed03ba0801a4001e []
private def a814 := C 0x12372601a70e0390cd49d60898a109d3fdffe002ed0188010610496d01ae03a1090195001f []
private def a815 := C 0x16460c01b11203918449fc0899c809d3fdffe002ed01880110496d01ae03ac08018f001f []
private def a816 := C 0x143502018f280392cf4acf089dd805ef80808006103e49616d01ae03a3080182001f []
private def a817 := C 0x167020294470392b04acf089cff71a7c0c401ae6d61493e100602ef087f0020 [Z a816]
private def a818 := C 0x1002895a05bd03038ec248fc0892ce2ad5800106103e49616d01ad086a0021 [Z a811,Z a812]
private def a819 := C 0x10470001b3570393984ae7089f952ad5800188103e49616d01ba07700021 []
private def a820 := C 0x37460001bd7d03948a4aea08a1c017bbfff802bf01c93e496101ca028902cc0801a0001b []
private def a821 := C 0xd01980303910d0393e24ae708a0d101ffffe001c9103e49616d01ba01ca080186001f [Z a820]
private def a822 := C 0x10059e01eb0dfd04038ec148fc0892cb2ad5806d61493e100601018808690022 [Z a818,Z a814,Z a815,Z a813,Z a817,Z a819]
private def a823 := C 0x52c0072310395884aec08a4810fffe00106102e49617507560023 []
private def a824 := C 0x8430001ad4b0396b94aef08a7cc01ffffe001ae6d6a4910018301ba01e808018a001e []
private def a825 := C 0x3b4c0001c401870397c34b8308aaa901ffffe001c90183010610496d01ca01fe090188001d []
private def a826 := C 0x1a301891402dd6603969e4aef08a7843ffffe01ae6d6a492e10018301ba0801820020 [Z a824]
private def a827 := C 0x203906018d060398ee4b8508adee71e79001040610496a6d01ad01ca0977001f []
private def a828 := C 0x1e1f0261130398b74b8308acce71e79001ae0106496a6d01ad01b60879001f []
private def a829 := C 0x16018c0802f6250398a54b8308ac9c25e2c801040610496a6d01ad08630021 [Z a828,Z a827]
private def a830 := C 0x2602af140680018f0395f54aef08a69925e2c86d6a492e100601018308680022 [Z a826,Z a825]
private def a831 := C 0x18f30007801bf0395c54aef08a5a125e2c86d6a492e04017b075e0022 []
private def a832 := C 0x37530201d1130399ff4b9108b0cd2080806d6c492e10047507620022 []
private def a833 := M 0x53604019021039bde4bca08b5b83d86d68802e801ca01887b75490401080182011e [] []
private def a834 := M 0x2c782702ca01039bbc4bab08b4c930808001ae01887b756d49040108780120 [] [P a833]
private def a835 := M 0x424086a17039b924b9f08b3c622cd8001837b756d492e01076b0121 [] []
private def a836 := C 0x27340a018003039ef84bf208bde001e3cea801c201ad0183756d49100601090182001f []
private def a837 := C 0x32b046802039ecd4bee08bcf801e3cea801be01ad0183756d491001087b001f []
private def a838 := C 0x14460001b55a03a1f64d8e08c5ee018ab3f5a002cc02a601ca0188018375060103840901a4001a []
private def a839 := M 0x66371001a10303a1b34cfe08c4a00ffffdf802a30289028001ca0188018375490801a0011c [] []
private def a840 := C 0x6600002826603a1ea4d8e08c5c10ffffdf802a60289028001ca0188018375060109019c001c [Z a838]
private def a841 := M 0x1f401e95b04f60103a0fb4ccf08c38802ffffee028001ca018801837549100601090188011e [Z a840] [P a839]
private def a842 := C 0x2491201bd02039fdd4c9b08bfe901e3cea801be01ae01880183756d49100109018d001f []
private def a843 := C 0x1380a01910203a0a64cad08c1a601e3cea801c201ae01880183756d491006010a0194001f []
private def a844 := M 0x1e902917305e00103a0de4cb708c2b701e3cea801ca01880183756d49100601090183011f [] [P a841]
private def a845 := M 0x1d803c901ae09c71c039fb74bfc08bef630808001ae01880183756d491006010901820120 [Z a842,Z a843] [P a844]
private def a846 := C 0x34b0201ce4603a4924daa08cbb33ffffe01ae019b0183756d10060101c9090186001f []
private def a847 := M 0x1cb04e801c00cda01039ea54bea08bbfe2ad58001880183756d49100601086f0121 [Z a837,Z a836] [P a845]
private def a848 := C 0x61410001af01a203a3b64daa08c9b92ad580018d0183756d492e060108710021 []
private def a849 := M 0x2490801bb0103a4df4dac08cd852ad58001ae0183756d492e100601097d0121 [] []
private def a850 := M 0x21500801ca0103a6ef4dc408d2c53ffffe01b201ae01ad756d491006087f011f [] []
private def a851 := C 0x1500601cb1503a6994dba08d0e325e2c8019b0188756d1006040108660021 []
private def a852 := C 0x3f440201af1903a5ab4db808cecc25e2c801890188756d49100407680021 []
private def a853 := M 0x101922902f40103a6e94dc008d2ae25e2c801ad756d491006040108650121 [] [P a850]
private def a854 := C 0x54d0801cd01039d8a4bda08b8e22080807e756d492e10040108680022 []
private def a855 := C 0x14d0401c805039dd74be208baaf2080800180756d491006040108620022 []
private def a856 := M 0x1a078601d212cd01039ea44be608bbf72080800183756d492e100601086a0122 [Z a848,Z a846] [P a847,P a849]
private def a857 := M 0x1601e53f04f201039b904b9b08b3bc2080807b756d492e040107600122 [] [P a835,P a834]
private def a858 := M 0xc02e93907971a03a5aa4db808cec42080800188756d491006040108640122 [Z a852,Z a851] [P a853]
private def a859 := M 0xa422501b20103a8cc4e8708d6e420808001837b6d493e2e0107680122 [] []
private def a860 := M 0x130db102f0239201039b894b9708b3a516eff4756d492e10060401085f0123 [Z a854,Z a855] [P a857,P a856,P a858]
private def a861 := M 0xc412901a11f03a9c94ec008d9a616eff401836d493e2e10060108670123 [] []
private def a862 := M 0xe2e26720103aaa94f8608db980fffe07b75492e0401064f0123 [] []
private def a863 := M 0x10f9d03e027ee01039b884b9308b39c0cf0806d493e2e10060401085c0124 [] [P a860,P a859,P a861]
private def a864 := C 0x1504ba220bb001c10395c34aef08a5960cf0806a492e10060401074c0024 [Z a831,Z a830,Z a829]
private def a865 := M 0x96f5702920103aaa54ef308db8a0cf08075492e10060401074e0124 [] [P a862]
private def a866 := C 0x1018b0202d6150399fd4b9108b0c60cf0806c493e2e1004064e0024 [Z a832]
private def a867 := C 0x1c1079301f512f904038eb048fa08929d0cf08061493e2e10060107530024 [Z a822,Z a821,Z a823]
private def a868 := C 0x18128006501a9038d8b48fa088ee50cf08052493e2e10040107520024 []
private def a869 := C 0x46200028666038dce48fa0890970cf0805e493e2e10060407540024 [Z a809]
private def a870 := C 0x19b4d0301c40c03abd84fd208decf0fffe0624b3e2e06046d075c0023 []
private def a871 := C 0x290550701dc0e03adb24fd508e38c2080807503044b6d7b01ad07650020 []
private def a872 := C 0x1c470001bc6303acdd4fd508e1a32080807b6d4b2e03750183076a0021 []
private def a873 := C 0x1993a00019f01d303aec44fdc08e68b02f7c08001ca01ad01836d4b0603750289090190001d []
private def a874 := C 0x18701810002da028803ae8f4fdc08e4f91ec080750306102e4b6d018308690022 [Z a873]
private def a875 := C 0x5802e50707ad6603acda4fd508e1970cf080030406102e3e4b6d085b0024 [Z a872,Z a871,Z a874]
private def a876 := C 0x6601830302cc0d03abd74fd208decb0cf08004062e3e4b62064b0024 [Z a870]
private def a877 := C 0x393c0001967503b09a4fed08eaa009bdf801102e3e5254064c0024 []
private def a878 := M 0x4122bb05ec59890202d89f41a107859d088080433e2e10030106430125 [Z a771,Z a723] [P a768,P a769,P a770,P a767]
private def a879 := C 0x112ae01d830a94102fada478d07dea6088080443e2e10060306430025 [Z a808,Z a807]
private def a880 := C 0x3e04af0a0bb13a03abaa4fd208ddcf0880804b3e2e10060403074a0025 [Z a876,Z a875]
private def a881 := M 0x2079301ea12eb1e02d18c3fb706f2b20880803f3e2e10060406450125 [Z a699,Z a694,Z a700] [P a693,P a697,P a698,P a696,P a695]
private def a882 := M 0x3a1ea206ed4f8001038d8848e5088ecf088080493e2e10060401074b0125 [Z a868,Z a869,Z a867,Z a864,Z a866] [P a863,P a865]
private def a883 := C 0x764011019c3e03afd94fdc08e9800880804f3e2e1006030107490025 []
private def a884 := C 0x29790202a77603b0994fed08ea9c088080523e2e1004030107490025 [Z a877]
private def a885 := M 0x3f3217762903b1924fef08ecc3088080543e2e10060106450125 [] []
private def a886 := M 0x24d0c01ce0203b2cb50bf08f0986698a001c901ae563f100e065c0122 [] []
private def a887 := M 0x2c01881002f13303b29a50bf08ef8c0a9fb8563f2e100e05420124 [] [P a886]
private def a888 := M 0x1450801ab0103b3cd50cf08f2eb0a9fb86d433f2e100e06520124 [] []
private def a889 := M 0x19f4c1901c50103b6c2518908fabd0198f7d401ca018801826d5649100775011f [] []
private def a890 := M 0x292d08770103b5ed518108f8e230808001ad01826d56491006620120 [] []
private def a891 := M 0x19901b02103c80a03b5e4518108f8c7208080018801826d56491006610121 [] [P a890,P a889]
private def a892 := C 0x2b2c006f5703b7d651a208fdad208080018d01886d56490e0107650021 []
private def a893 := M 0x5801f22504e60103b5e350fd08f8c420808001826d56492e10065c0122 [] [P a891]
private def a894 := C 0x13600018c3703b5ad50fd08f7b820808001806d5649100e01075c0022 []
private def a895 := M 0xe03a82d08b34503b59f50fd08f7900fffe06d56492e100e0107590123 [Z a894,Z a892] [P a893]
private def a896 := M 0x1381f01930103b4ca50da08f5aa0880805549432e1005480124 [] []
private def a897 := M 0xc03d93809b40103b58250f908f6bd08808056492e100e0106480124 [] [P a895]
private def a898 := C 0x5f1c004e7b03b8ec51c80980a00180ffc001ae0e2e4b566d01bb076f0020 []
private def a899 := C 0x1b620002917d03b8ea51c8098097208080620e2e4b566d06590022 [Z a898]
private def a900 := M 0x18004b86e0bb01c03b4af50da08f4de04848049432e100e0106470125 [] [P a896,P a897]
private def a901 := M 0x210591280cf20c0282982cb105a4de0397ea382e100e0401063e0126 [Z a531] [P a533]
private def a902 := M 0xc2dc9099d77bb0101d4cf239404ada30397ea372e100e06030107440126 [Z a438,Z a522,Z a521,Z a517] [P a523,P a524,P a520]
private def a903 := M 0x149c312c001bfff020287c82cd905b2a70397ea3b100e06040301073e0126 [Z a679,Z a671,Z a675,Z a678,Z a681] [P a677,P a683,P a680,P a682,P a676]
private def a904 := M 0x1d02961e05d70203b29850bc08ef800397ea3f2e100e060406400126 [] [P a887,P a888]
private def a905 := M 0x2618d11a301fcda0102d18b3f9906f2a60397ea3e2e100604030107420126 [Z a879,Z a880,Z a883,Z a884] [P a881,P a878,P a882,P a885]
private def a906 := M 0x2ed05e201810ef21d03b4ae50da08f4d70397ea432e100e0301063e0126 [Z a899] [P a900]
private def a907 := C 0x1068a01fd0fe80201cec52197049dbb0397ea342e100e06030107420026 [Z a429,Z a425,Z a428,Z a430]
private def a908 := C 0x43570001d8019a03bbe351db0987f803e8808001b501033e5601ae028007680020 []
private def a909 := C 0x19c430001b601df03bb9e51db0986b82399c06d01313e5601aa06570022 []
private def a910 := C 0xb01d90004ac01e403bb9951db0986a70388d83e3103014305380025 [Z a909,Z a908]
private def a911 := C 0x29b3400018702cf03baae51db09849201f4800103060e313706390026 []
private def a912 := C 0x70284000598028b03baf251db0985c301f48001030406313e06370026 [Z a910]
private def a913 := M 0x105cc760ec4346fa411ad02a3af0197e027100e06040306370127 [] [P a234,P a233]
private def a914 := C 0x42efe05eb7ac244019ee81b8103a0f90197e02b100e06040301073b0027 [Z a416,Z a377,Z a378,Z a380,Z a417,Z a415]
private def a915 := M 0x4429f808de6f860174f012a302b1f30197e0280e0604030106330127 [Z a312] [P a320,P a318,P a321,P a314,P a313,P a319]
private def a916 := C 0x1d03840407e402d003baad51db09848b0197e0310e0604030106320027 [Z a911,Z a912]
private def a917 := C 0x3403a62008c3506bfe118d029aec0197e026100e06030106340027 [Z a221,Z a220,Z a219,Z a222]
private def a918 := M 0x2d001ebe930de04e6dc0101cec420fd049daf0197e02e100e06040301073d0127 [Z a907] [P a902,P a901,P a903,P a905,P a904,P a906]
private def a919 := C 0x15e1101f40401cde620ec049bbb0197e02d100604030106320027 [Z a418]
private def a920 := C 0x1c53229018f0d03bef352d40990820ffffdf802802711033e018301bd02b60801800020 []
private def a921 := C 0x1a2642902991c03bee452d4098fd22080806d271103023e018307550024 [Z a920]
private def a922 := C 0x4c2a046d0603be8a52d0098ddb2080806d271104030275074d0024 []
private def a923 := C 0x19501cc2d04b50703be8952d0098dd412f4c03e02030411276d074a0025 [Z a922,Z a921]
private def a924 := C 0x752b02018b2703c1e653830998830ffffdf802803b02030475029307610021 []
private def a925 := C 0x27340201910e03c1b253810996f20ffffdf802803b01020411750292086a0021 []
private def a926 := C 0x2401b10403e70f03c1b153810996e805eefbe87511040302013b028008590022 [Z a925,Z a924]
private def a927 := C 0xf2800743703c18953810995f405eefbe875110403016d01f507560022 []
private def a928 := C 0x42e02792403c2e25385099acf05eefbe875110402013b6d029208650022 []
private def a929 := C 0xa2c15700403c3d8539f099d8f1ffffc8001aa6d0102113e018302cb08740021 []
private def a930 := C 0x192b027f0a03c58053ba09a0e605f8ffe89c039801833e11020101ae02cb039c09019d001c []
private def a931 := C 0x1b3591101fd1903c4f153ba09a0b702afbe808002cb01ae0102113e018302e8039809019a001d [Z a930]
private def a932 := C 0x19001981303ad0703c4d553b8099fde22ccfda802cb01ae0102113e0183029202e8090194001f [Z a931]
private def a933 := C 0x6301f31505970103c4a753b6099ee71ffffc80029201833e1102016d01ae02cb09018b0020 [Z a932]
private def a934 := C 0x132a007e3d03c6c053cb09a4de0fa0808001ae6d3b02033e0183029308770021 []
private def a935 := C 0x3d02a21506950a03c49e53b6099ec90fa0808001ae6d3b0102113e018302920901800021 [Z a933]
private def a936 := C 0x1039e1908ea0103c48d53b4099e9201b5aac001833e110302013b6d01ae096f0022 [Z a935,Z a934]
private def a937 := C 0x1631501fe3203c3aa539f099c9401b5aac001833e1102013b6d01aa08690022 [Z a929]
private def a938 := C 0x4602ad2206c50103c0e952fd09959122cd806d3b01020304117508540023 [Z a927,Z a926,Z a928]
private def a939 := C 0x7340401830703c7d353cf09a7de22cd806d3b0103113e019107570023 []
private def a940 := C 0x704ad300bd93603c3a6539f099c8522cd806d3b010203113e0183085c0023 [Z a937,Z a936]
private def a941 := C 0x17440201c03203c8c553e109a9ff208080753b010203110183074e0023 []
private def a942 := C 0x4107ce6414c90203c0e852fd0995881ec0803e11040302013b6d08510024 [Z a938,Z a940,Z a939]
private def a943 := C 0x5408dd6817cb0303c0e752fd0994fe0397ea3b01020304113e07400025 [Z a942,Z a941]
private def a944 := C 0x36470001ae7d03ca9b53e709aea10fffe06d0204112e3f7507560023 []
private def a945 := C 0x4560001d95a03c09052fd0993a001f4802e110e0302013707410026 []
private def a946 := C 0x18009b26a199e0403c0e652fd0994f901f480110e040302013b073b0026 [Z a943]
private def a947 := C 0x80b906a1dc96a03c08052fd0992f26780010203040e112e073a0027 [Z a945,Z a946,Z a944]
private def a948 := C 0x232408720b03cc83549909b3842f808055020306252e01ae07510024 []
private def a949 := C 0x4a353301880203ccc854a109b4cb20808001886d01060e790194075f0022 []
private def a950 := C 0x1ff481701c40203cdf354d809b8823ffffe01ae01946d01060e019a01c908750020 []
private def a951 := C 0x1f5018a1b02f00c03cdbb54d409b6ec208080792e0e06016d0194075a0023 [Z a950]
private def a952 := C 0xc743302a40303ccc754a109b4c820808079250e06016d018807590023 [Z a949]
private def a953 := C 0x1a44a0001c501ee03cecc54ef09b9ed2080800182250603026d018807560023 []
private def a954 := C 0x19430001b35c03cfde54ef09bce73ffffe01ba01ad01946d0e01aa01ae01bd08018f001e []
private def a955 := C 0x5e019e1903917103cfc954ef09bcae1ec0806d010203060e25018808530024 [Z a954]
private def a956 := C 0x717e0002c501ef03cecb54ef09b9e91ec0806d020306252e018207510024 [Z a953]
private def a957 := C 0x204f0e01f30203cbdb549309b2890fffe02e2506030255063e0025 [Z a948]
private def a958 := C 0x2305c801890eca0103cbda53ff09b2800197e0010203060e252e073d0026 [Z a957,Z a952,Z a951,Z a956,Z a955]
private def a959 := C 0x2e2828760103d2c155bf09c4af12f1c7e8c001dd2b270e06030201ca03c0097f0022 []
private def a960 := C 0x11e025c0c03d2a355bd09c3d312f1c7e8c001dd2b270e06030203bf086b0022 []
private def a961 := C 0x61f004e2503d2f255e709c5be12f1c7e8c001dd2b0e06030201ca03c208730022 []
private def a962 := C 0xe0400161203d28555ae09c2e912f1c7e8c001dd2b2706030201ca03af08750022 []
private def a963 := C 0x10a001e0b03d29755ba09c3b012f1c7e8c001dd2b270e060201ca03bd08790022 []
private def a964 := C 0x4f400001a2018f03d3bf568509c6ff01aad08201d802030e2b01ae01dd07600023 []
private def a965 := C 0x101a53f03ef1403d28355ae09c2d366f0802b27120e06030201ca08550024 [Z a962,Z a963,Z a960,Z a959,Z a961]
private def a966 := C 0x297d1802bf0103d3a855ed09c6c266f08001ae2b120e030201d807550024 [Z a964]
private def a967 := C 0x1e02ce7907a40603d1e2558c09c1f755a8820203060e12272b01ae08540025 [Z a965,Z a966]
private def a968 := C 0x18d2d007001ba03d68e56d709ce9103ffffbde002f202cc01ca271202d60380070195001c []
private def a969 := C 0x536c1e028d0403d68956b909cdfe66f08002060e12272e6d01bc01ca09740021 [Z a968]
private def a970 := C 0x20330001845303d6f556d709d08b66f080020e122e6d01ae01bc01d808740021 []
private def a971 := C 0x412f06018a0203d8bf56f209d4b36689908002e801fa01c94927120e0383080190001e []
private def a972 := C 0x303f0401b41903d9b3579509d7920ff0808080060e12274901c902b602ec03ab09019c001c []
private def a973 := C 0xc24006a3003d9f2579909d8c60ff08080800612274901c902b602cc02ec03af0901ac001c []
private def a974 := C 0x3223105d0c03da96579909d9b00ff0808080060e1201c902b602cc02ec03b108019a001c []
private def a975 := C 0x163e2001af3a03db8857b909dbd06689908002f502cc01c901bd4927120e06090193001d []
private def a976 := C 0x3a01d62404c81a03d9b2579509d7886689908002ec02cc02b601c94927120e06090197001d [Z a972,Z a973,Z a974]
private def a977 := M 0x302e77307cd0103d9b056fa09d6f80ffffdf802b6028001c901bd4927120e0609018f011f [Z a976,Z a975] []
private def a978 := C 0x1d5d0602820c03d8b556f209d49705dbfd8001fa01c901bd6d4927120e060901860020 [Z a971]
private def a979 := C 0x361e00535403dcb057f509df9807ffffd0800392029b028001ca01bd271206080191001e []
private def a980 := M 0x3250c5c0d03dcf757f509e0d107ffffd08003ae028001ca01bd4927120608018c011e [] []
private def a981 := M 0x1e018a1c02ec5e03dca657f509def00ffffdf8029b028001ca01bd49271206080185011f [Z a979] [P a980]
private def a982 := C 0xd541901de0103d7e056d909d2af01ffffe001c201bd01ae6d492e27120e060a01900021 []
private def a983 := M 0x1430801b41903ddf8589709e39701ffffe001d801bd01ae6d492e120e087f0121 [] []
private def a984 := C 0x13302018e1b03d7ad56d709d1a101ffffe001be01bd01ae6d492e27120e0901890021 []
private def a985 := M 0x2d01c02604860103dca457f109dee001ffffe001ca01bd6d492e27120e06097f0121 [] [P a981]
private def a986 := M 0x103f07f0ad30d03d8b456f209d48d01ffffe001c901bd01ae6d4927120e060901850121 [Z a978] [P a977]
private def a987 := C 0x102206650b03df8458d009e6a10adfe0808002cc020612274901c201ca03ae090193001d []
private def a988 := C 0x22206630203dfbf58da09e7ca0adfe0808002cc020612274901c2029b03bf090197001d []
private def a989 := C 0xb13023e0103def158ce09e5e30adfe08080020612274901c201ca029b03ab090191001d []
private def a990 := C 0x84e1c01d21503e09758fc09e9ca01ffffe001c201ae6d492e120e0201f20901840020 []
private def a991 := C 0x1018a2503970403deec58bd09e5c866f08002060e12272e496d01c201ca0a01830021 [Z a989,Z a987,Z a988]
private def a992 := M 0x1f460401b80103e0ee59c509ebbc02fff9fa01dd01ca01c96d49270e06020901830120 [] []
private def a993 := C 0x353b0a01ad1003e28859d309eed40299fffc01e801cf01ae4927120e06028009018a001f []
private def a994 := M 0x143429018c0103e3cb5a8809f387088080808003ab039002b601d801c9490e070197011b [] []
private def a995 := M 0x161d12570e03e39959f609f1f404df808080038c02cc02b601dd01c9490e070192011c [] []
private def a996 := M 0x101a55603bf0f03e39859f609f1e926c9ffd002cc02b601dd01d801c9490e02080190011d [] [P a995,P a994]
private def a997 := M 0x2301d5018804c31b03e2fd59e309f19e05dbfd80028001dd01d801c901ae490e02080188011f [] [P a996]
private def a998 := M 0xa461801b40103e5a25aef09f7b80fffc08c02b601f201e86d49120e02087f011e [] []
private def a999 := M 0x96b18029d2503e4fe5aef09f6d103bde28001f201e801ae6d49120e02087a011f [] [P a998]
private def a1000 := M 0x7520c01d83003e6975b8f09f9eb01ffffe001f201c901ae6d49120e0208790120 [] []
private def a1001 := M 0x38019b2403a20103e4f45aeb09f6b501ffffe001e801d801ae6d49120e0208790120 [] [P a999]
private def a1002 := C 0x1b01830c02ee0903e1da59d109edd27ffdfe01cf01c901ae6d4927120e060901840021 [Z a993]
private def a1003 := M 0x84f3601cf0103e6ef5b9b09fbd17ffdfe01dd01c901ae6d49270e06020901820121 [] []
private def a1004 := M 0x103f801be0acf0103e2f759dd09f1827ffdfe01d801c901ae6d49120e0208780121 [] [P a997,P a1001,P a1000]
private def a1005 := C 0x1a2f0001864903e7db5be309fdf915aa80a002a6028001dd01d801ca2e0e02080189001e []
private def a1006 := M 0x13d25019b0103e8e35bff0a80dc01ffffe001f201ca6d492e120e0208730120 [] []
private def a1007 := M 0x2b5c1c01fe0103e7d95bdf09fdea01ffffe001dd01d801ca6d492e0e02087d0120 [Z a1005] []
private def a1008 := M 0x106da02bd12880103e0ec599809ebab66f08001c901ae6d4927120e060209770122 [Z a1002] [P a992,P a1004,P a1003]
private def a1009 := M 0x4b01e45b04dc0103e7c65bd509fdb366f08001ca6d492e27120e060209710122 [] [P a1007,P a1006]
private def a1010 := C 0x102865b05f60a03dee658bd09e5b566f08001c201ae6d492e27120e06020a01820022 [Z a991,Z a990]
private def a1011 := C 0x113a0001954b03e9aa5cb00a828f66f08001cf01ae6d492e27120e06097d0022 []
private def a1012 := M 0x707ad01d013fb1c03d7ac56d709d19866f08001bd01ae6d492e27120e06097e0122 [Z a984,Z a982] [P a986,P a985,P a983]
private def a1013 := C 0x1c01c23803ee1a03d5ea569f09cdaa66f08001bc01ae6d2e27120e060209730022 [Z a969,Z a970]
private def a1014 := M 0x474f2401c80a03eafe5ccc0a869d55a88201c901bd6d4927120e0608720122 [] []
private def a1015 := C 0x29440001a66d03ea9b5ccc0a84a753cab001bc6d2e27120e060208600023 []
private def a1016 := M 0x6d14b206ad37861b03d5e9569f09cda153cab001ae6d492e27120e060209700123 [Z a1013,Z a1010,Z a1011] [P a1012,P a1008,P a1009]
private def a1017 := M 0xe2b127d0103d4d0568909ca8453cab001886d4927120e060208620123 [] []
private def a1018 := C 0x2d2202561e03d5b5569d09cc9d53cab0019b6d2e27120e0602085f0023 []
private def a1019 := M 0x42732402a32903eadf5ccc0a85cd53cab001bd6d492e27120e06086b0123 [] [P a1014]
private def a1020 := M 0x192908612503ebef5cf00a88b353cab001c96d4927120e060208640123 [] []
private def a1021 := C 0x381602400403d585569b09cb9c53cab001956d492e270e060208640023 []
private def a1022 := C 0x1e1a00413803d59b569d09cbdc53cab001986d492e271206075f0023 []
private def a1023 := C 0x1893c0001a101c503ecbb5cfb0a89ea239ffc060e12272e497201ae08690023 []
private def a1024 := M 0x92a106b0a03edf65cfb0a8dd74bc69801c901ae7449270e0607680122 [] []
private def a1025 := M 0x237a1402b15103edaf5cfb0a8ca63fff8001ae74492e270e0607610123 [] [P a1024]
private def a1026 := M 0x2814b0901b60203efa45d930a90ff20808001ad4927120e060207520123 [] []
private def a1027 := C 0xa2200532c03eefa5d930a909a208080019b018827120e060207530023 []
private def a1028 := M 0x1417ce06ef3fa70203d4cf568909c9f72080806d492e27120e0602085d0124 [Z a1021,Z a1022,Z a1018,Z a1015] [P a1017,P a1016,P a1019,P a1020]
private def a1029 := M 0x1801ac1403bd7803ed885cfb0a8bb220808074492e270e06064e0124 [] [P a1025]
private def a1030 := M 0x1f401b10d03ad0103eecb5d8f0a8fa720808001884927120e060207510124 [Z a1027] [P a1026]
private def a1031 := C 0x1cc1703391403ec9d5cf80a899e2080806e492e120e0602074f0024 []
private def a1032 := C 0x703800019201a803f0c85d9c0a949366f08001c9060e12276d01b101ca08750020 []
private def a1033 := C 0x1801920002ee01aa03f0c65d9c0a948c3fff8001ae060e12272e6d01b1086d0022 [Z a1032]
private def a1034 := C 0x1d33b17019d0603f1ea5d9c0a97a420808079060e274e6d018807630022 []
private def a1035 := C 0x4f3a00019c018903f2ef5db30a99fc55a88201ae01aa6d4e270e0601ad01bd09018c001f []
private def a1036 := C 0x18d3900019901c603f3f95dca0a9cf3088080808003a7028001bd4e01ca02ee03af0701a60019 []
private def a1037 := C 0x4501871702e10503f3f35db30a9cdc01aad08180028001bd01ad4e0e0301ca02ee08018c001b [Z a1036]
private def a1038 := C 0xc01800002cf018c03f2ec5db30a99f3208080018802060e274e6d01aa086a0022 [Z a1035]
private def a1039 := C 0x18d01821702cf0703f1e95d9c0a97a12080806d4e2e270e0679075e0023 [Z a1034]
private def a1040 := C 0x1c1470301c82a03f6985dcd0aa2c4208080740306276d018601ad07630020 []
private def a1041 := C 0x1a301820302e64703f5fb5dcd0aa1f020808001866d27060374018807620021 [Z a1040]
private def a1042 := C 0x22550001cb7703f7a95dd00aa5c30fffe06d5b2e27120679075f0023 []
private def a1043 := C 0x901d700049701e003f0905d9c0a93830887e84c2e27120e0606450025 [Z a1033]
private def a1044 := C 0x4b4d0301ba1503f5aa5dca0aa0a80887e8522e27120e0302074a0025 []
private def a1045 := C 0x102a80305f74b03f5f75dcd0aa1e20887e85b2e271206030207480025 [Z a1041,Z a1042]
private def a1046 := M 0x1e01bc2079349980303d4ce568909c9eb0887e8492e27120e0602074c0125 [Z a1031,Z a1023] [P a1028,P a1029,P a1030]
private def a1047 := M 0x123d807fe5e860103d4cd568509c9e1019aa82e27120e06030207430126 [Z a1043,Z a1039,Z a1038,Z a1037,Z a1044,Z a1045] [P a1046]
private def a1048 := C 0x403857908b32303d1c5558c09c1a3019aa82b27120e06030207410026 [Z a967]
private def a1049 := C 0xd29007d3603f9cf5ed60aabf93cfffdfd8003c002f3120e060102fc03c3080196001f []
private def a1050 := C 0x72f067e1d03faaf5ed80aae803cfffdfd8003c002f3120e02013b02fc03ca0901a3001f []
private def a1051 := C 0x243002790d03f9f85ed60aacf63cfffdfd8003c002f31206023b02fc03c608019b001f []
private def a1052 := C 0x2401ac0a03de4303f9c25ed60aabc40ff080808002fc3b0102060e1202f303c009018a0020 [Z a1049,Z a1051,Z a1050]
private def a1053 := C 0x4c1c164d0503f99d5ec00aaade0ff080808002fc3b0102061202f303af0801800020 []
private def a1054 := C 0x1101ff3b05ba0103f99c5ea70aaad101fcd0808002f3120e0602013b02fc086b0021 [Z a1053,Z a1052]
private def a1055 := C 0x502aa3f06ac0203f99b5ea70aaac96689908002e53b0102060e1202f3086a0022 [Z a1054]
private def a1056 := C 0x602ff5208890f03f98e5ea70aaaa132e199c02b120e0602013b02e5085c0023 [Z a1055]
private def a1057 := C 0x252904640f03fcbf5f920ab3bd088080808002923b010206122b03a2086d0022 []
private def a1058 := C 0x102d19710103feba5fcf0ab8ec0bdfffcfc402b612060302013b03b908690021 []
private def a1059 := C 0x415003a1903fea25fcf0ab8aa0bdfffcfc402b61206030202b203b2076d0021 []
private def a1060 := C 0x501813202d80c03fe8a5fcd0ab7d916b3808002b23b010203061202b608620022 [Z a1059,Z a1058]
private def a1061 := C 0x9501901d907048094618d0abdad32e199c0120e0602013b02b602d508670021 []
private def a1062 := C 0x1383001990103ffdb60c80abc8f1fdfa0e002b601020306122b02be08610022 []
private def a1063 := C 0xd2b007f3804819661c00ac0881fdfa0e002b63b03060e2b02c407640022 []
private def a1064 := C 0x382a1a6e010480ec61a60abf9a1fdfa0e002b63b010203060e1202c3096c0022 []
private def a1065 := C 0x12d3672010481cd61c00ac1a21fdfa0e002b63b0102060e122b02c909730022 []
private def a1066 := C 0x121045b0303ffba60c40abbb41fdfa0e002b63b010206122b02bc08690022 []
private def a1067 := C 0x6660402882d03fca15f920ab2e50fffd08001ae2b120e0602013b0292096c0023 [Z a1057]
private def a1068 := C 0x102ef01e107db0103ffb960c00abbaa0fffd0802b120e060302013b02b609600023 [Z a1066,Z a1062,Z a1061,Z a1064,Z a1063,Z a1065]
private def a1069 := C 0x5380401930603fd875f960ab4ed0fffd08001ae120e0603013b029808600023 []
private def a1070 := C 0x13404018d0103fdd25fb20ab6b80fffd08001ae2b120603023b02aa08640023 []
private def a1071 := C 0xa281d73010482b862b70ac3ab0fffd08001ae2b120603020102be085c0023 []
private def a1072 := C 0x3019e018803aa0103fe865fb60ab7c50fffd08001ae12060302013b02b2085d0023 [Z a1060]
private def a1073 := C 0x115023b0303ffa460be0abaef0fffd08001ae2b120e033b02b507610023 []
private def a1074 := C 0x10f182a0103fdc35f9a0ab68e0fffd08001ae2b120e03023b02a308660023 []
private def a1075 := C 0x12451501c01504838c639c0ac58703e8808001ba2b0e03023b01dd075a0023 []
private def a1076 := C 0x84d0001c8550484d463ea0ac9bf088080808003a80e063b01dd02f303aa07018c001d []
private def a1077 := C 0x1b01924302f3100484c363d00ac98e0197dcb8e002f301dd3b01060e01bd038b0801850020 [Z a1076]
private def a1078 := C 0x1a01c74504821c04848f63ce0ac88179ffffe0029201bd0e06013b01dd02f30801800021 [Z a1077]
private def a1079 := C 0x201f84705882104848a63ce0ac7eb0fa0808001dd3b01060e2b01bd029208720022 [Z a1078]
private def a1080 := C 0x10f04340904868a64970acd8a0fa0808001dd3b030e2b01bd02a3076c0022 []
private def a1081 := C 0x1602c85106e42204848963ce0ac7e001cbf58001bd2b0e0603013b01dd08610023 [Z a1079,Z a1080]
private def a1082 := C 0x2e03b16f099b0403f8ef5ea30aa9bb01bbfbcc3b0102060e122b01aa08550024 [Z a1056]
private def a1083 := C 0x1606eb048a12aa2e03fca05f920ab2d601bbfbcc3b010203060e122b01ae095b0024 [Z a1067,Z a1069,Z a1074,Z a1070,Z a1072,Z a1073,Z a1068,Z a1071]
private def a1084 := C 0xc02f96e07eb010483e263b10ac6ef01bbfbcc3b0103060e122b01bd08560024 [Z a1081]
private def a1085 := C 0x41100301503f8de5ea30aa98b01bbfbcc3b060e122b01a8064a0024 []
private def a1086 := C 0x1e1c00443a0487c364cd0ad1810bdfe7e280028c6d2b120602018803bd087e0021 []
private def a1087 := C 0x5521801d54b0489c065970ad6b601ffffdff82b120602013e018802e80398090182001f []
private def a1088 := C 0x1a22c2e79060488bd64e90ad3d201fcd0808002e801883e01020612029202f309018a0020 []
private def a1089 := C 0x5a7f1c02c87304899865970ad5ce01fcd0808002e801883e010206122b038b0901810020 [Z a1087]
private def a1090 := C 0x731d005001900488fb65970ad4fe01fcd0808002e801883e01022b029203890801870020 []
private def a1091 := C 0x243100018455048a9c65b30ad8a279ffffe002ef3e0206126d029202f30801840020 []
private def a1092 := C 0x51410001ae0192048af465cf0ada8379ffffe002f301883e066d029202f60701870020 []
private def a1093 := C 0x5601f14c058b050488aa64e70ad3946689908002922b120602013e018802e8097c0021 [Z a1088,Z a1090,Z a1089]
private def a1094 := C 0xf1d0258050487f864cd0ad2866689908002926d1202013e018802d908790021 []
private def a1095 := C 0x193581c01e156048a9b65b30ad89f6689908002926d2b1206023e02ef08760021 [Z a1091]
private def a1096 := C 0x6680202852d04878f64cb0acff50feffe820188020306122b6d028c08650022 [Z a1086]
private def a1097 := C 0x23481501c803048cc165d90adeac0feffe8201883e0203122b6d02a3086d0022 []
private def a1098 := C 0x293e0a01b829048bdd65cf0adc8f0feffe8201883e010306126d029808670022 []
private def a1099 := C 0x2903e601820a95060487f764cd0ad1fa0feffe8201883e010206122b6d029209730022 [Z a1094,Z a1093,Z a1095,Z a1092]
private def a1100 := C 0x326006529048c9b65d90addc70feffe8201883e02122b6d02a207670022 []
private def a1101 := C 0x463900019d7f048e9566910ae2ee17e7c0c00292018c3e02062e028002c30801820020 []
private def a1102 := C 0x21470001af68048ff366a50ae7cb03ffffbde002f202c306033e02cc038e070186001d []
private def a1103 := C 0xd018a0302e201048fc466a20ae6c51ea1c08002963e0203062e028002c308760020 [Z a1102]
private def a1104 := C 0x1e400201ad0d0490ce66a50ae9a71ea1c08002963e02062b2e028002c9087d0020 []
private def a1105 := C 0x3101852c02e101048e8f65f60ae2d60fa0808002802e2b06023e018c029208760021 [Z a1101]
private def a1106 := C 0x603a13508d202048e8e65f60ae2cf04a8f9e0018c3e0203062b2e028008650022 [Z a1105,Z a1103,Z a1104]
private def a1107 := C 0x12c0279170492dd67910aefae088080808003a102c3010206122e6d01ae03bc0a01a4001e []
private def a1108 := C 0x14b1f01d4010492c467870aeee207ffef808202e501ae6d2e1206020102c303a10a019f001f [Z a1107]
private def a1109 := C 0x122f046e0f0493b967a80af19c07ffef808202e501ae6d2e12020102c303ac090199001f []
private def a1110 := C 0x10f0031100492b567870aeeb107ffef808202e501ae6d2e12063e02c3039a0901a2001f []
private def a1111 := C 0xb13022f120493e867ac0af28a07ffef808202e501ae6d1206020102c303ad090193001f []
private def a1112 := C 0x2328416c0d0494a867c40af3b505eff4a08001ae2e120602013e01aa02c3039c0a0195001f []
private def a1113 := C 0x1f01e73f04e6020492af67850aee946689908002c33e010206122e6d01ae02e50a01900020 [Z a1110,Z a1108,Z a1109,Z a1111]
private def a1114 := C 0x114c4101d11f04949667c40af2fa6689908002c301aa3e010206122e01ae02e80a01920020 [Z a1112]
private def a1115 := C 0x82200592a0495b768990af6b22fff808001aa0206122b2e6d01ae02dd0901830020 []
private def a1116 := C 0x54e0c01d60c04968468a90af88b2fff808002ca3e0102122b2e01ae02e50901850020 []
private def a1117 := C 0x1a440001af5e04979368b80afb8f3cfffdfe02e501ae6d1206023e02d302f3090199001f []
private def a1118 := C 0xb3f1101ad020498d768c20aff8d6689908002f202e53e01061201ae02e802f30901a3001e []
private def a1119 := C 0x4b420001b4018d0499c869990b81b66689908002f302e53e062e01ae02e802f60801a1001e []
private def a1120 := C 0x1713a02aa030498d668c20aff893cfffdfe02e801ae2b1206013e02e502f2090195001f [Z a1118]
private def a1121 := C 0x1018e0002f7018f0496e268b80afa862ce5fec401ae6d2b1206023e01aa02d30901840021 [Z a1117]
private def a1122 := C 0x802916c05c5050498d468c20aff812ce5fec401ae6d2e2b120602013e02e50a01840021 [Z a1120,Z a1119]
private def a1123 := C 0x4b02f501a107e7090492a166f80aede62ce5fec401ae6d2e120602013e01aa02c30a01890021 [Z a1113,Z a1114]
private def a1124 := C 0x154b1001db310495b068990af6952ce5fec401ae6d2e2b12060201aa02c50901820021 [Z a1115]
private def a1125 := C 0x5390601980604989b68bc0afde92ce5fec401ae6d2e2b12060101aa02e10901830021 []
private def a1126 := C 0x62b046c010497f068b80afcfd2ce5fec401ae6d2e1202013e01aa02d90901830021 []
private def a1127 := C 0x43702018f20049b946a880b85d92ffeffc08002e801db3e01122e01bd02e503ca0901a9001e []
private def a1128 := C 0x83900019741049c986a960b88ab6689908002e501bd6d2e12063e02fd080188001f []
private def a1129 := C 0x412f02780b049be96a940b87b36689908001bd6d2e1206013e01db02fc090188001f []
private def a1130 := C 0x2730187c04049cd56a960b89ca40bed3aa01db01aa3e0106122e01bd02e80901890020 []
private def a1131 := C 0x672004630d049d9f6aae0b8b9407cfffdfe002c301bd2e06013e01dd02e5039c0901a2001d []
private def a1132 := C 0x20700402b116049d966aae0b8af71ffffc8002c301bd6d2e06013e01dd02e5090196001f [Z a1131]
private def a1133 := C 0x399450301b413049e936ab20b8dc71ffffc8001dd01aa062b2e6d01bd02c50801880020 []
private def a1134 := C 0x2d833000180038b049ee66ab50b8f9e1ffffc8001dd01aa3e062b6d01bd02d308018a0020 []
private def a1135 := C 0x2402946605db02049af469c80b84f101ffffe001bd6d2e1206013e01aa01db0901800021 [Z a1127,Z a1129,Z a1128,Z a1130]
private def a1136 := C 0x604c0001ca01ac04a0c56ab50b93db0ffffdf8028001c92b060201aa01dd028c080184001f []
private def a1137 := C 0x13410001a75404a19d6ab50b95c30ffffdf8028001c92b023e01aa01dd02a308018c001f []
private def a1138 := C 0x7381801930304a1ee6ab50b979001ffffe001c96d2b12063e01aa01e7087b0021 []
private def a1139 := C 0x1eb3500018302a0049fd16ab50b91ad01ffffe001c96d2b06023e01aa01cc08760021 []
private def a1140 := C 0x301be0003f301c104a0b06ab50b939d01ffffe001c96d2b0602013e01aa01dd097c0021 [Z a1136,Z a1137]
private def a1141 := C 0x1c12a006d01eb04a0866ab50b92b001ffffe001c96d120602013e01aa01db09790021 []
private def a1142 := C 0x808ce02e81785010492a066e00aedd67ea88001aa3e010206122b2e6d01ae0a7d0022 [Z a1123,Z a1124,Z a1116,Z a1121,Z a1126,Z a1125,Z a1122]
private def a1143 := C 0x2ba04c46d0bfa03049af369c80b84ea7ea88001aa3e0106122b2e6d01bd09780022 [Z a1135,Z a1132,Z a1133,Z a1134]
private def a1144 := C 0xa03893507fd02a1049fd06ab50b91a67ea88001aa3e010206122b6d01c909710022 [Z a1139,Z a1141,Z a1140,Z a1138]
private def a1145 := C 0x184c1801c80b04a2ec6aec0b99db03e8808001ba6d2e2b03023e01ae01dd0901820021 []
private def a1146 := C 0x93a0401920104a4906bb10b9d911ea1c08002b601bd6d2e1206013e01db02c90a019e001f []
private def a1147 := C 0x212e1b01871004a4e76bb90b9ef965f9e9e0028c01bd2e2b060301ae01dd02e8090195001f []
private def a1148 := C 0x1a2200563c04a5df6bd80ba1cf088080808002c301dd01ae3e062e6d029203aa0901ab001e []
private def a1149 := C 0x78460001af01be04a7906bdb0ba5af79ffffe002f3029201bd2e063e01ae02e802fe0901b2001d []
private def a1150 := C 0xd540001e16104a5ba6bd80ba0e42fff8080029201bd6d2e06013e01ae01dd02c30a01a6001f [Z a1148]
private def a1151 := C 0x3a01860002c801c004a78e6bdb0ba5a92fff8080029201bd2e2b06013e01ae01dd02e80a01a3001f [Z a1149]
private def a1152 := C 0x1e32b0078028e04a6c06bdb0ba3cf2fff8080029201bd6d2b063e01ae01dd02d30901a1001f []
private def a1153 := C 0x1c023006201e304a6eb6bdb0ba4c72fff8080029201bd6d2e013e01ae01dd02d90901a0001f []
private def a1154 := C 0x3d24165b0304a9856be10baa9c15bfd58002b601bd6d2e0603013e01dd02c30a019a001f []
private def a1155 := C 0xb771a02a90104a8e46bdd0ba9c50fa0808001dd3e0103062b2e6d01bd02b60a018e0020 [Z a1154]
private def a1156 := C 0x3802dd03079a6204a5b96bd80ba0db0fa0808001dd01ae3e01062b2e6d01bd02920a019a0020 [Z a1150,Z a1152,Z a1153,Z a1151]
private def a1157 := C 0x1380201962204a8ac6bdb0ba8af0fa0808001dd01ae3e032b2e6d01bd02a30901940020 []
private def a1158 := C 0x62571f01fa1504a4e26bb90b9ee10fa0808001dd01ae03062b2e6d01bd028c09018c0020 [Z a1147]
private def a1159 := C 0x1601822102cf0a04a3df6b980b9c880397e7a801bd6d2e120603013e01ae01db0a01860021 [Z a1146]
private def a1160 := C 0x140595570dd71604a4e16bb90b9ed70397e7a801bd6d2e2b0603013e01ae01dd0a01890021 [Z a1158,Z a1156,Z a1157,Z a1155]
private def a1161 := C 0xe411201bb0304aafd6ca20baf967da9d601c86d2e2b12033e01ca08730021 []
private def a1162 := C 0x3420001bb4504aabb6ca20baddb7da9d601c86d2b12033e01ae01c908790021 []
private def a1163 := C 0x83f1501a70204abca6cb40bb0ef7da9d601c86d2e2b033e01ae01dd087d0021 []
private def a1164 := C 0x1e2a006d4804adc96ce90bb6be0ff080808003bd028c01c92b120601ca03b603c00901bb001d []
private def a1165 := C 0x125b0001ed6d04ada46ce90bb5d90bdffec3fe03b601ca06122b01c9028c03bd08019c001e [Z a1164]
private def a1166 := C 0x24d0001c24f04aebe6d820bb8e70b99c08080028c01c96d2b12060201ca03bd090194001f []
private def a1167 := C 0x1be3500019701f304ac9e6ce90bb2ed0b99c08080028c01c96d2b120601ca03a408018d001f []
private def a1168 := C 0x4f019b1903926e04ada36ce90bb5d50b99c08080028c01c92b12060301ca03b6080183001f [Z a1165]
private def a1169 := C 0x6e2f000180019d04acf46ce90bb4d50b99c08080028c01c96d12060201ca03b4080187001f []
private def a1170 := C 0x113832018d0204af8b6d820bbaa90b99c08080028c01c96d2b1206030203bf090186001f []
private def a1171 := C 0x63390401942d04b0f96df60bbfb1088080808002f3029201c912020101ca02e803ac0901a9001d []
private def a1172 := C 0x9572a01e51f04b3d26dfe0bc6b703e7fffefa039801ca3e010206122b01c9039c0a019b001c []
private def a1173 := C 0x801af4803c90104b3876dfc0bc4f302afbe808001c92b120602013e01ca02e803980a0198001d [Z a1172]
private def a1174 := C 0x7c02874a05ac4e04b2ba6dfc0bc3a901ffffdff802e801ca3e010206122b01c9038b0a0197001e [Z a1173]
private def a1175 := C 0x4e01893e02eb0204b0be6dbc0bbe8d01ffffdff802e801ca3e0102061201c9029202f30a01a0001e [Z a1171]
private def a1176 := C 0x103e0001a44e04b1c76dfa0bc0f801ffffdff802e801ca3e062b01c9029202f6080198001e []
private def a1177 := C 0x3b370001907204b4cb6ec60bc8f207ffffd080038702f301ca066d01c9029203a10801ad001c []
private def a1178 := C 0x21460401c50f04b5ae6ec60bcb821fffbfc08003a802f301ca3e066d01c903c50801a9001a []
private def a1179 := C 0x19b29036a1304b6826eca0bcce60cd8a6afe0039802f601c96d01ca02f303ac0701ac001b []
private def a1180 := C 0x6601b80703ed1504b5a86ec60bcae202afbe808002f601c96d063e01ca02f3038b0801a2001d [Z a1178,Z a1179]
private def a1181 := C 0x25490601cb0504afcf6db40bbbdb66899080029201c96d1202013e01ca02d909018f001f []
private def a1182 := C 0x4002be0706c67504b4c86ec60bc8e466899080029201c96d120602013e01ca02f30a0197001f [Z a1177,Z a1180]
private def a1183 := C 0x75048b018a0adf0304b0bd6dbc0bbe8566899080029201c92b120602013e01ca02e80a0192001f [Z a1175,Z a1176,Z a1174]
private def a1184 := C 0x63450001b901a804b89b6ed80bd2c62fff808002c001ca3e0203122b01c902e809018d001e []
private def a1185 := C 0x1440001bb4504b7d06ed10bd0ea0fa0808001ca3e02122b6d01c902a2087d0020 []
private def a1186 := C 0x23018c0702f40104b8946ed10bd2a50fa0808001ca3e0203122b6d01c902a30901830020 [Z a1184]
private def a1187 := C 0x603bc4e09950c04ac926ce60bb2bb0fa0808001ca020306122b6d01c9028c097b0020 [Z a1167,Z a1169,Z a1168,Z a1166,Z a1170]
private def a1188 := C 0x2607d2019914980604afce6db40bbbd00fa0808001ca3e010206122b6d01c902920a01890020 [Z a1181,Z a1183,Z a1182]
private def a1189 := C 0x45300401822604b7a06ecd0bcfe80fa0808001ca3e010306126d01c90298097d0020 []
private def a1190 := C 0x1570001e05804bacb6f800bd8f279ffffe002ce01c96d2b06023e02b6038b09019c001d []
private def a1191 := C 0x1780402c90304baaa6efc0bd8892fff808002b63e02062b6d01c9029202ce090197001e [Z a1190]
private def a1192 := C 0x43380001877b04bbbd6f830bdb9a2fff808002b601cc3e02062b01c9029202e809019b001e []
private def a1193 := C 0x4201e10704d71804ba956efc0bd7cc1bedf8c0029201c96d2b06023e01cc02b6090192001f [Z a1191,Z a1192]
private def a1194 := C 0x25029e0b05f90b04b9f56ef80bd6ee0fa0808001cc01ae3e02062b6d01c9029209018d0020 [Z a1193]
private def a1195 := C 0x352900695e04beb56f960be2e806ac9397e80387029201db3e0601c902b603ab0801a9001a []
private def a1196 := C 0x6c420301b32904beea6f960be3f80cd8a6afe002f602b601c9063e01db02cc03a80801aa0019 []
private def a1197 := C 0x25018c0302fb2c04bee76f960be3e502afbe808002f602b601c9063e01db02cc038b0801a8001b [Z a1196]
private def a1198 := C 0x5c470301b70904c08f6f990be7b10bdfffcfc4038d02b601c91206023e038b03ab0901a90019 []
private def a1199 := C 0x5a531901d22004c1926f9c0bea810bdfffcfc403a102cc02061201c902b602fd03a80901b40018 []
private def a1200 := C 0x1b1420301aa1204c2ad6fb50bed9e25d1e89ff803c003ab02fd02b601c9120203a803cc0901d50015 []
private def a1201 := C 0x1862b006c01b104c2ef6fb80beec8108fd4eaa003ac03a81201c902fd03ab03c40701b50016 []
private def a1202 := C 0x5701bc0303e53204c28d6fb50becc3088080808003a83e02061201c902b602fd03ab0901aa0018 [Z a1200,Z a1201]
private def a1203 := C 0x4302cd1c06de2204c1906f9c0be9f803ffffbde002cc3e02061201c902b602fd03980901a4001a [Z a1199,Z a1202]
private def a1204 := C 0x3e03d51f09bc0b04c08d6f990be7a50196c7a18002fd02b601c91206023e02cc038b0901a3001b [Z a1198,Z a1203]
private def a1205 := C 0x2201e80304ea018504be8e6f960be1fc79ffffe002cc029201db3e0601c902b602f60801a3001c [Z a1195,Z a1197]
private def a1206 := C 0xc0687220fe2018604be8d6f960be1f71bedf8c002b601c9120602013e01db029202cc0a019d001d [Z a1205,Z a1204]
private def a1207 := C 0x4570801e40204bd826f8b0bdf910ffffdf801db01ae3e0102061201c9028002b40a0196001e []
private def a1208 := C 0x607a03112ee0404bd806f8b0bdf850cd8a6b0028001c9120602013e01ae01db02920a0195001f [Z a1207,Z a1206]
private def a1209 := C 0x1e2d10780604c4a06fbc0bf1f30cd8a6b0028001c912023e01ae01db02a2080189001f []
private def a1210 := C 0x1bd089a4615ae2604bcde6f8b0bdea503e8808001db01ae3e010203061201c902800a01840020 [Z a1208,Z a1209]
private def a1211 := C 0x11490001c25a04c5db6fd10bf5ed04da9d848002f301e701c906033e01ae01dd039c0901a6001d []
private def a1212 := C 0x1019d0003a7019e04c5976fd10bf4ad2fff808001e701c92b06033e01ae01dd02e8090195001f [Z a1211]
private def a1213 := C 0x231d02520a04c6c36fec0bf89204da9d848002c901ae3e01062b6d01e80390090198001e []
private def a1214 := C 0x1420e01b21404c7f9708e0bfbfc458f9faa02e101dd01ae0103062b01e802e8090192001e []
private def a1215 := C 0x2540e01e30104c9ab709e0bffd401ffffdff802f301e80603023e01ae02e802fe09019b001d []
private def a1216 := C 0x16c0402a81704c6b66fec0bf7e52fff808001e86d2b0602013e01ae01dd02c90a0196001f [Z a1213]
private def a1217 := C 0x401ac4a03bc0a04c9a2709e0bffb52fff808001e82b060302013e01ae01dd02e80a018c001f [Z a1215]
private def a1218 := C 0xa3e0001a04804c8e4709e0bfe952fff808001e86d2b02013e01ae01dd02e3090190001f []
private def a1219 := C 0x48701202a90104c7f4708c0bfbec2fff808001e86d2b06030101ae01dd02e1090189001f [Z a1214]
private def a1220 := C 0x11e16570104c7d66ff60bfb952fff808001e86d0302013e01ae01dd02d9090189001f []
private def a1221 := C 0x27400001ae6704cb8370f10c848702afbe808002b601f701c96d02013e01dd038b09019f001d []
private def a1222 := C 0x1c9490901c10304cbe770f10c86950ffffdf8028c01dd0203062b01c9028002b609018f001e []
private def a1223 := C 0x4b510001d0019c04ccdd70fa0c88ca0196c7a18002cc01dd01ae3e010601c90298038b0901a5001c []
private def a1224 := C 0x5c620c01f11f04ce9f718f0c8cc70ffffdf8029201dd3e0102062b01c9028002b60a019d001e []
private def a1225 := C 0x11390001954a04cdaf70fa0c8a9c0ffffdf8029201dd01ae3e022b01c9028002a30901a3001e []
private def a1226 := C 0x26301501851104cde870fa0c8bb10ffffdf801dd01ae3e0102062b01c9028002b40a0199001e []
private def a1227 := C 0x1c370001915304cf8a719b0c8ecd0bffe080028001c90603013e01ae01dd029809018c001f []
private def a1228 := C 0x2c421801a20304cfea719d0c90c50bffe080028001c92b03023e01ae01dd02a3090192001f []
private def a1229 := C 0x5302cc2106d701bb04ccbe70fa0c87f60bffe080028001c92b0602013e01ae01dd02920a0198001f [Z a1223,Z a1225,Z a1226,Z a1224]
private def a1230 := C 0x1204e3440ca60704cbe370f10c85ff05aad08001dd01ae3e010203062b01c902800a01870020 [Z a1222,Z a1229,Z a1227,Z a1228]
private def a1231 := C 0x701850002e7018c04cade70f10c839805aad08001dd01ae3e0102036d01c901f70901840020 [Z a1221]
private def a1232 := C 0x197049e019c0ba60104c6b56fd50bf7d605aad08001dd01ae3e010203062b6d01e80a01830020 [Z a1216,Z a1220,Z a1219,Z a1218,Z a1217]
private def a1233 := C 0x4b420601b70104d0f871d40c939f0fa0808001e86d2b12063e01ae01e70292090193001f []
private def a1234 := C 0x19d341401980204d28371da0c969707ffffe001f7120302013e01ae01e80280097f001f []
private def a1235 := C 0x15370001864c04d38871ee0c998b0ffffdf8029202802b12060201e8028c02b6090196001d []
private def a1236 := C 0x2b4a0801c01d04d3d4728b0c9ac307ffffe0029201e801ae3e01061202800298090193001e []
private def a1237 := C 0x1b01925102f60104d3d371ee0c9ac007ffffe002802b120602013e01ae01e802920a018e001f [Z a1236]
private def a1238 := C 0x17100029f7204d2e271ee0c98a107ffffe002802b1206030201ae01e8028c090180001f [Z a1235]
private def a1239 := C 0x7d551401ef0304d28271da0c969204b3f4a001e801ae3e010203126d01f7097a0020 [Z a1234]
private def a1240 := C 0xc0de3029224b70d04ac916ce60bb2ae01ffffe001c96d2b12060302013e01ca0a780021 [Z a1187,Z a1188,Z a1189,Z a1185,Z a1186]
private def a1241 := C 0x30bed02831f9901ac04c5896fd10bf3fc01ffffe001c96d2b060302013e01ae01dd0a01820021 [Z a1212,Z a1232,Z a1231,Z a1230]
private def a1242 := C 0xb01840602e10304d0f671d40c939501ffffe001c96d2b1206033e01ae01e70901810021 [Z a1233]
private def a1243 := C 0x3039901a008ad0b04d1fa71da0c95f601ffffe06d2b12060302013e01ae01e80a780021 [Z a1239,Z a1238,Z a1237]
private def a1244 := C 0x3c02d41307840c04b9f46ef80bd6e501ffffe001c96d2b0603023e01ae01cc097c0021 [Z a1194]
private def a1245 := C 0x21471801b13c04d5e573c10ca0801bedf8c0029201ca6d2e06023e01cc02c3090193001f []
private def a1246 := C 0xa01a23303970b04d5a173a60c9ecf0fa0808001cc3e02062b2e6d01ca02920901870020 [Z a1245]
private def a1247 := C 0x8270e650904d7df73e30ca59a07ffffd08002f202b401ca12060101db02cc03a10901aa001b []
private def a1248 := C 0xe3406790f04d8ea74bf0ca89607ffffd080038d3e0206122e01ca02b403ab09019a001a []
private def a1249 := C 0xb6922028d0204d8cb74a50ca7b603ffffbde002b401ca2e1206023e02cc038d090195001b [Z a1248]
private def a1250 := C 0x9573e01e40d04d7bc73dd0ca4ba0196c7a18002cc01db3e01061201ca02b402f209019b001c [Z a1247]
private def a1251 := C 0x43028f6e05c30e04d7bb73dd0ca4b32effa28002b401ca2e120602013e01db02cc0a0193001d [Z a1250,Z a1249]
private def a1252 := C 0x1320001843304d9da74cb0caa980ffffdf8029201db0206122e01ca028002c5090194001e []
private def a1253 := C 0x90385018a07f63f04d78a73dd0ca3ac0cdf9da0028001ca2e120602013e01db02920a018f001f [Z a1251,Z a1252]
private def a1254 := C 0x48420601b22e04dae674f30cad9404def2c28802f301ca2e033e01dd02e8039908019e001d []
private def a1255 := C 0x13350001894804dba874f90caec604def2c28802f301e701ca2e06033e01dd039c0901a0001d []
private def a1256 := C 0x101a50a03b90504daca74ef0cacbd2fff808001e701ca2e2b06033e01dd02e809018f001f [Z a1254,Z a1255]
private def a1257 := C 0x4a441001bf0104dc9274fd0cb0d31ffffc8001dd3e01022e6d01ca01f702b4090190001e []
private def a1258 := C 0x3018c1002f40204dc9174fd0cb0ce0cdf9da001f701ca6d2e02013e01dd029209018f001f [Z a1257]
private def a1259 := C 0x1ce2e007601fc04ddf975ac0cb5c003ffffbde0038b029801ca2e0601dd02cc03930801a8001b []
private def a1260 := C 0x19f6b00028f028a04ddeb75ac0cb5990196c7a18002cc01dd3e01062e01ca0298038b09019f001c [Z a1259]
private def a1261 := C 0x8470001ae4f04dfa675ac0cb9821bedf8c002a301ca2e2b023e01dd029202cc0901a0001d []
private def a1262 := C 0x6c2f000184019b04deda75ac0cb7b31bedf8c0028001ca2e2b023e01dd029202c009019e001d []
private def a1263 := C 0x3281f730404dff175ac0cbabe17e7c0c002b4028001ca2e0602013e01dd02c30a019f001d []
private def a1264 := C 0x19c019c1b038e0404ddbd75910cb4a00ffffdf8029201dd3e01062e01ca02800298090197001e [Z a1260]
private def a1265 := C 0x5f542e01e90704dfee75ac0cbab20ffffdf801dd3e0102062b2e01ca028002b40a0193001e [Z a1263]
private def a1266 := C 0x3103b44908f00504ddbc75910cb4990bffe080028001ca2e2b0602013e01dd02920a0192001f [Z a1264,Z a1262,Z a1261,Z a1265]
private def a1267 := C 0x22f0001883104e0f075da0cbd890bffe080028001ca2e0603013e01dd0298090186001f []
private def a1268 := C 0x9049b570b8a0104dd9f758d0cb3c604b3f4a001dd3e010203062b2e01ca02800a01810020 [Z a1266,Z a1267]
private def a1269 := C 0x2301cb0e04a12a04daa574ef0cabd704b3f4a001dd3e03062b2e6d01ca01e70901860020 [Z a1256]
private def a1270 := C 0x2b03d4019209cc7904d6d073dd0ca28401ffffe001ca6d2e12060302013e01db0a790021 [Z a1253]
private def a1271 := C 0x1c07a701ab13a72b04daa474ef0cabd001ffffe001ca6d2e2b060302013e01dd0a7c0021 [Z a1269,Z a1258,Z a1268]
private def a1272 := C 0x4606dc018a11d70b04a3de6b980b9bff7ea88001ae3e010306122b2e6d01bd0a7e0022 [Z a1159,Z a1160]
private def a1273 := C 0xd298f06dd6c9a0104ac906cc90bb2a67ea88001ae3e01020306122b6d01c90a770022 [Z a1240,Z a1244,Z a1210,Z a1241,Z a1242,Z a1243]
private def a1274 := C 0x40cce0388218c0d04d59f73a60c9ec07ea8803e01020306122b2e6d01ca0a710022 [Z a1246,Z a1270,Z a1271]
private def a1275 := C 0x12822610104e28776b40cc0897ea88001ae3e01020306122e6d01db0a780022 []
private def a1276 := C 0x5d591501db0404e2fa778b0cc2b05ffe8001ba3e0203122b6d01c9086b0022 []
private def a1277 := C 0x17391901a10104e4af77a00cc68302afbe808001e801bd3e03066d01dd02fd080187001e []
private def a1278 := C 0x45400001a8018504e5be77d40cc98b02afbe808001e801db01bd3e010601dd038a08018b001e []
private def a1279 := C 0x1a2408611704e4e877b90cc7a402afbe808001e801db01bd3e03066d02fe080187001e []
private def a1280 := C 0x3d01d83404ce0204e4ae77a00cc5f603e8808001dd6d0603013e01bd01db01e8090186001f [Z a1277,Z a1279,Z a1278]
private def a1281 := C 0x4550001d35904e3d777a00cc49a01bebc8401c96d2b06033e01bd01cc08770021 []
private def a1282 := C 0x3102973605ea0404e4ac77a00cc5ed01bebc8401c96d120603013e01bd01db097a0021 [Z a1280]
private def a1283 := C 0x63fd10bee01a7b90d04a2ea6aec0b99cc5ffe806d2e2b12060302013e01ae0a700023 [Z a1145,Z a1272,Z a1162,Z a1161,Z a1163,Z a1273,Z a1274,Z a1275]
private def a1284 := C 0x2c06d401c311e60104878e64b10acfe55ffe806d2b12060302013e018809620023 [Z a1096,Z a1099,Z a1098,Z a1100,Z a1097]
private def a1285 := C 0x2d03dd5209fb2c048de265f40ae1cb5ffe806d2e2b0603023e018c08600023 [Z a1106]
private def a1286 := C 0x5b019a46038a0604e2bb76da0cc1855ffe806d2e2b1203023e01ba08640023 [Z a1276]
private def a1287 := C 0x232180188040491ed66c80aecc65ffe806d2e2b12063e01a8075f0023 []
private def a1288 := C 0x3803a96308da5b04e3d577a00cc48f5ffe806d2e2b120603013e01bd096b0023 [Z a1281,Z a1282]
private def a1289 := C 0x42e0201802d0491bf66c60aebc65ffe806d2e2b1206023e019708640023 []
private def a1290 := C 0xd10cb048c2bfe0204929f66e00aedce5ffe806d2e2b120602013e01aa096a0023 [Z a1142,Z a1143,Z a1144]
private def a1291 := C 0x1431501b72804e8e878930cd1ce7ffdfe01ca3e0103062b01c901d3086c0020 []
private def a1292 := C 0x22d007e2f04e8b9788f0cd0c94bc69801ae3e032b2e7401ba07680022 []
private def a1293 := C 0x304b0201bf3a04e7ed788d0ccf863fff80742e2b06013e01aa075b0023 []
private def a1294 := C 0xa01b22903d83004e8b8788f0cd0c53fff80742e2b0603013e01ae08610023 [Z a1292,Z a1291]
private def a1295 := C 0x121f00563104ea9a78ba0cd5bb2affa7a801bd752b120601018802c908750021 []
private def a1296 := C 0x94f0201e70104e9f378b80cd4bf7ea8800188010306122b7501bd08620022 [Z a1295]
private def a1297 := C 0x3c1a00415604ebe978c60cd9fd40bed3aa01dd01ae752e060101db02f0080184001f []
private def a1298 := C 0x1d590801ec0204ebc978be0cd99c7ea88001ae752e1206020101aa01db09770021 [Z a1297]
private def a1299 := C 0x1601830802e32504eba678be0cd8b55ffe8001aa010206122b2e7501ae096f0022 [Z a1298]
private def a1300 := C 0x572310650704ecb878c60cdbbc5ffe8001aa0106122b2e7501bd086a0022 []
private def a1301 := C 0x32410201ab2404ed8e78d60cddac66f08001ba752b12030201ae01c908700021 []
private def a1302 := C 0x3a590001e4019304ee8b78dd0ce08c2fff808001ca01bd751206030101c902c3090184001f []
private def a1303 := C 0x101a30503b20704edfa78d80cdfd001bebc8401c9010306122b7501bd01ca09780020 [Z a1302]
private def a1304 := C 0x201f81705900804edf978d80cdfc966f08001bd752b1206030101ae01c909770021 [Z a1303]
private def a1305 := C 0x93b0201a73504f0f379900ce7a701a2d48801db75120603020101ca01e80973001f []
private def a1306 := C 0x1c018c1702f80904f0e0798c0ce6f17ea88001c9752b120603020101ca096a0021 [Z a1305]
private def a1307 := C 0x1490001b94a04f09678f50ce5b366f08001ae03122b2e7501c807640022 []
private def a1308 := C 0x96e0202a62804ed8a78d60cdda066f08001ae0203122b2e7501ba08690022 [Z a1301]
private def a1309 := C 0x25058d640db42904ed8978d60cdd983fff80752e2b120603020101ae09620023 [Z a1308,Z a1304,Z a1307,Z a1306]
private def a1310 := C 0x2901e41804ea2604eba578be0cd8ae3fff80752e2b1206020101aa085c0023 [Z a1299,Z a1300]
private def a1311 := C 0x422a00716c04eadf78be0cd6ee3fff80752e2b060302018c07520023 []
private def a1312 := C 0x6c6d0602b90204e9f278b80cd4b53fff80752b1206030201018808540023 [Z a1296]
private def a1313 := C 0x13c2401a70604f2fd79de0cece666f08001ae2b1206013e019a01c9086d0021 []
private def a1314 := C 0x24714602b20104f2e779be0ceca62ad5802e2b1206013e019a07530023 [Z a1313]
private def a1315 := C 0x161602431604f2bc79bc0cebaa2ad580792b1206013e018807570023 []
private def a1316 := C 0x18f2c007401bb04f4807a970cefbf2f8080018c3e02062b018801aa07610022 []
private def a1317 := C 0x19325006601b804f5f47a9e0cf4d01ebfff8001dd01aa3e01062b01ad01bd02b6090190001e []
private def a1318 := C 0x546500029401b904f5f37a9e0cf4c801bebc8401bd01ad2b06013e01aa01ae01dd09018b001f [Z a1317]
private def a1319 := C 0x52019c0303aa0104f5be7a9b0cf3b666f08001ae01aa3e0106122b01ad01bd0901800020 [Z a1318]
private def a1320 := C 0x101f107058a0104f5ba7a970cf3a42f808001aa3e010206122b01ad085f0022 [Z a1319]
private def a1321 := C 0x4b710002a701bc04f3ff7a970cefbb2ad58001882b0603023e018c07540023 [Z a1316]
private def a1322 := C 0xe3d0001a04b04f4f07a970cf1e22ad58001882b1206023e019707580023 []
private def a1323 := C 0x1451c01ae0204f7d47aa20cf9922ad5802b12060302013e01ad08520023 []
private def a1324 := C 0x1708ca018416f90304e9f178b80cd4ac20808001020306122b2e75084f0024 [Z a1312,Z a1311,Z a1310,Z a1309]
private def a1325 := C 0x260b713d601febb0204878d64b10acfd92080803e01020306122b2e6d095d0024 [Z a1284,Z a1285,Z a1289,Z a1287,Z a1290,Z a1283,Z a1286,Z a1288]
private def a1326 := C 0x1bd01c35b048f1704f2bb79bc0ceba52080803e0106122b2e7907520024 [Z a1315,Z a1314]
private def a1327 := C 0x2404a73d0ba701bd04f3fe7a970cefb42080803e01020306122b018808510024 [Z a1321,Z a1322,Z a1320,Z a1323]
private def a1328 := C 0x302ad3106980204e7c478870cce942080803e0103062b2e74074e0024 [Z a1293,Z a1294]
private def a1329 := C 0x13c1401a31604f9897aed0cfcde01ffffe001c96d2b0e06027801dd08700021 []
private def a1330 := C 0x1f431601b62104fa817baa0cff9f2f80803f02060e122b6d01ad08610022 []
private def a1331 := C 0x22018c3d02fc2b04f8f47aed0cfca02f80806d2e2b120e060278085e0023 [Z a1329]
private def a1332 := C 0x1502a96906984304f8dc7aed0cfbdd0fffe03f02060e122b2e6d085b0024 [Z a1331,Z a1330]
private def a1333 := C 0x314e0601cd1504fb857bd60d81f50fffe03f060e2b2e74064c0024 []
private def a1334 := C 0x201e04550104fc877be00d84d766f08001ae020306122e5501c108620022 []
private def a1335 := C 0x20590a01f00204fc827bdc0d84c13fff80552e120603024201ae085d0023 [Z a1334]
private def a1336 := C 0x33431f01aa0104fe8e7bee0d8a894bc69801ad74420103060e6d01ae09750020 []
private def a1337 := C 0x243e0a01a70105808d7cfa0d8fbe07ffffe0028001c101880e060101ae01d30292090192001d []
private def a1338 := C 0x13f3501a80104ffbc7cab0d8ddc01cbf58001c101886d0e0603017401ca097a001f []
private def a1339 := C 0x2320601930d04ff897ca50d8cc54bc69801ae7442030e6d018801ba087b0020 []
private def a1340 := C 0x401f96305a20e04ff887ca50d8cc12ffee001886d0e060301427401ae09740021 [Z a1339,Z a1338,Z a1337]
private def a1341 := C 0xe7b3702bc0204fe8d7bee0d8a852ffee06d0e060301427401ad08620021 [Z a1336]
private def a1342 := C 0xd4f0401ca1704fd817be80d87992ad580744203062e6d0182075f0022 []
private def a1343 := C 0x6d03b501af09890d04fdd07bec0d88e32ad58074420103060e6d018808610022 [Z a1341,Z a1340]
private def a1344 := C 0x2d400001a16d0581857d9b0d91ec2ad5807442060e2e6d019707630022 []
private def a1345 := C 0x1804017019e2d0581c57d9b0d938d2ad580744201060e2e6d01aa08690022 []
private def a1346 := C 0x1232170189020583857db40d978366f080019a4201060e126d018801ae09790020 []
private def a1347 := C 0x54d0201d13f0584a47dec0d9aad3ffffe01ae79420e126d018801ba087f0020 []
private def a1348 := C 0x40511d01d2070583d27dcf0d98d82ad5806d120e0601427901ad08660021 []
private def a1349 := C 0x7661d02a3190582ec7db20d96b52ad58001886d120e060142019a08660021 [Z a1346]
private def a1350 := C 0x7230007801a20585a67e860d9d8801ffffe0018c6d2e0e0642019a01ca0878001f []
private def a1351 := C 0x1420001b4430586857e860d9f880ad59fdf8002e801ca0e12019a01c902bf03b70801a1001a []
private def a1352 := C 0x2001840a02f1550585f37e860d9ec97ffdfe01c901ba019a6d120e01c101ca080188001d [Z a1351]
private def a1353 := C 0x4a01d90c04c05a0585ee7e860d9eb92ad5804201060e122e6d019a08610022 [Z a1352]
private def a1354 := C 0x5a6f16029c060584ff7df00d9c9d2ad5807942060e2e6d018c07630022 [Z a1350]
private def a1355 := C 0x2b320001805d0582a87db20d95832ad580794206122e6d018207630022 []
private def a1356 := C 0x5390001963e0587d37e920da3962f808001886d12060242018201aa086f0021 []
private def a1357 := C 0x2201840202d33f0587d27e920da392208080018242020306126d018808620022 [Z a1356]
private def a1358 := C 0x431270190020588f67e940da6b804a8f9e001bd01ad018c0e064201aa01ae0280090196001d []
private def a1359 := C 0x1a5540001cf01f90589d67ebe0da8cb07cfffdfe002e5028002060e01ad01c102b6039f0901a4001a []
private def a1360 := C 0x6e018f0002e601fd0589d27ebe0da8b701ffffe001ae01aa02060e6d018c01ad01c1090188001e [Z a1359]
private def a1361 := C 0x5702862a05aa060588f27e940da6a9208080018c6d0e060242018801aa086f0021 [Z a1358,Z a1360]
private def a1362 := C 0x180345d7c03058bcc7ebe0dada12080800188420102060e126d01aa096c0022 []
private def a1363 := C 0x82b006833058b9c7ebe0dacad20808001884202060e126d019708660022 []
private def a1364 := C 0x6c03a4018708a9080588f07e940da6a32080806d120e06030201420188095f0023 [Z a1361,Z a1363,Z a1362]
private def a1365 := C 0x4005aa600e935e0582a77db20d94fc2080806d2e120e0601427908600023 [Z a1355,Z a1349,Z a1348,Z a1347,Z a1354,Z a1353]
private def a1366 := C 0x570faa03b327f41904fcff7be80d878a11a3e842010203060e122e6d095a0024 [Z a1342,Z a1343,Z a1344,Z a1345,Z a1365,Z a1357,Z a1364]
private def a1367 := C 0x1901860c02e70b04fbf97bdc0d84a311a3e842020306122e55074a0024 [Z a1335]
private def a1368 := C 0x2532007c57058ca97f9b0daefe11a3e8420103060e2e74074b0024 []
private def a1369 := C 0x4450c01b002058dc17fc70db2860cdfa48001c9552b1206496d01bd02b609018f001f []
private def a1370 := C 0x183440301c01b058ef07ff80db5d001bebc8401c96d4902062b5501ae01dd0901870020 []
private def a1371 := C 0x2018f1202fb10058db37fc70db1d866f08001ae552e2b1206496d01bd0901830021 [Z a1369]
private def a1372 := C 0x6e02973405ef11058db27fc70db1d33fff806d490206122b2e5501ae09750022 [Z a1371,Z a1370]
private def a1373 := C 0x2102f74a07e004058d9f7fb10db19c0397ea2e2b120e0602014908500025 [Z a1372]
private def a1374 := C 0x30eaf068e26d31603f8dd5ea30aa8fc0397ea2b120e060302013b08480025 [Z a1085,Z a1082,Z a1083,Z a1075,Z a1084]
private def a1375 := C 0x411a703d52d810c04fbf87bdc0d849b0397ea2e120e060302014208490025 [Z a1367,Z a1366,Z a1368]
private def a1376 := C 0x1f0197bc21d803908c1703f8dc5ea30aa8f401bffc010203060e122b2e08470026 [Z a1374,Z a1325,Z a1328,Z a1324,Z a1326,Z a1327,Z a1332,Z a1333,Z a1375,Z a1373]
private def a1377 := C 0x43900018e3d0591aa0180a00dbbfb01f4802e12060302014807400025 []
private def a1378 := C 0x3d1d004e5a05918d0180a00dbbad01f4802e2d1206023f06410025 []
private def a1379 := M 0x15551c01dd010591e90180bc0dbd9e02fd803e3b3512060106440124 [] []
private def a1380 := C 0x24310601830105938f0180de0dc0d77985806d4b3b3812027501ca0873001f []
private def a1381 := C 0xe780802b6170592de0180dc0dbfd60880804b3e3b381202064b0023 [Z a1380]
private def a1382 := C 0x1470201b61e0593f60181870dc2d501f4803d3b120e06030107440025 []
private def a1383 := M 0x501872502d8010593f50181830dc2ce019aa83b120e06030201073d0126 [Z a1382] []
private def a1384 := M 0x203a1019408b0010591e60180a00dbd8f79862e120e06030201073c0127 [Z a1381] [P a1379,P a1383]
private def a1385 := C 0x101901602f6010590d601808a0dba9979862d120603020106310027 [Z a1378,Z a1377]
private def a1386 := M 0x182797099b67d20103d1c4558809c19b798627120e06030206360127 [Z a1048] [P a1047]
private def a1387 := C 0x10197fb21e70391ac1803f8db5ea30aa8ed79862b120e06030201073a0027 [Z a1376]
private def a1388 := C 0x22900642b03cbb053ff09b197798622120e06030206340027 []
private def a1389 := C 0x5a2e047c030595b20181cd0dc6c02080806d140e06023a018307530024 []
private def a1390 := C 0x701820402d3040595b10181cd0dc6b91ebde03a0204060e146d07480025 [Z a1389]
private def a1391 := C 0x76570001de01cd0596c40181d40dc9c22080806d3e0204065d018707570023 []
private def a1392 := C 0x1b4c0201c5450597cc0181d40dcc9b0f9f805d190604027506420024 []
private def a1393 := C 0xd37000194440598c60181db0dcee505f590c46d190e025d028d06540022 []
private def a1394 := C 0x501fc080589020596b80181d10dc99701ccb219140604023e06390026 [Z a1391,Z a1392]
private def a1395 := C 0x66004028d050598b40181d90dcea001ccb219140e024305350026 [Z a1393]
private def a1396 := C 0x13c00019e3d0599f80182960dd2dc05aacfaad601ae601506016d01bd0396087e0020 []
private def a1397 := C 0x1e6508028e450599f00182960dd2bb01f3f08001ae60191506016d01bd086c0022 [Z a1396]
private def a1398 := C 0x5423176601059af201829e0dd59601f3f0806019150602016d01ca085f0022 []
private def a1399 := C 0x3c01be1f0481460599ef0182960dd2b43ed4ec6d01020615196001ae085e0023 [Z a1397,Z a1398]
private def a1400 := C 0x2c01ef1f0586670599ce0182960dd1d52080806019150602016d074b0024 [Z a1399]
private def a1401 := M 0x2c3511018a1f059be90182ca0dd7cd0887e84327191502053a0125 [] []
private def a1402 := C 0x754a0001c401bf059ccd0182de0dd9d42f808001876d0102420183019007630021 []
private def a1403 := C 0x26019a00038c01c0059ccc0182de0dd9cf208080018342150602016d018708620022 [Z a1402]
private def a1404 := C 0x1132027d01059e8b0182de0dddb62080806d010204061542018708570023 []
private def a1405 := C 0x1490201c337059edc0182fa0ddefb01ccb2010215192b43063e0025 []
private def a1406 := C 0x125026e02059fce0183c70de1d31bcface88003c0020615192e02b603c70801880020 []
private def a1407 := C 0x2540a01e70e059fc20183c70de1ae12e786808002b62e1915060201de03c0087d0021 [Z a1406]
private def a1408 := C 0x5901822302e601059fac0183b10de0e603e3f8a001ae2e1915060201de07590023 [Z a1407]
private def a1409 := C 0x2d01af3b03dc01059fab0183990de0de3fff8001020615192e3401ae08570024 [Z a1408]
private def a1410 := C 0x373312018e2405a1a90183ef0de697208080010215193752018807520023 []
private def a1411 := C 0x2421005d4505a1880183ef0de5ba2080800102152e3752018707540023 []
private def a1412 := C 0x10431801a70305a2e801849a0dea8e2f80806d5e372e1915060201ae09730022 []
private def a1413 := C 0x391d00525605a29501849a0de8b52f80806d5e372e150602018708670022 []
private def a1414 := C 0xf01981803895705a29401849a0de8ae16b1c4020615192e375e6d08600023 [Z a1413,Z a1412]
private def a1415 := C 0x6b410001a901ac05a4ed0184e80def9f0294e5a801bd01886d370601018701ae01e209018d001e []
private def a1416 := C 0x1340001893505a5e40184e80df1cf7ea880018701020637696d018801ca097c001f []
private def a1417 := C 0x601c91e048a0105a4d50184e50deedb2f808001886d6937060201018701ae097b0020 [Z a1415,Z a1416]
private def a1418 := C 0x4b432201a83705a6a40185990df2f32ad58001870102062e37696d01ae09760021 []
private def a1419 := C 0x2460001b94805a6ea0185bb0df4a32ad5800188010637696d019907630021 []
private def a1420 := C 0x2f01893402dc4905a6e90185bb0df49f2080806d693719060201018808610022 [Z a1419]
private def a1421 := C 0x2e1314201860805a9a80186a60dfae002afa080800188010615376d018701ca02ff09018b001c []
private def a1422 := C 0x2b432901b30405a8a40185f30df7ff239ffc018801376d7201870190076e0020 []
private def a1423 := C 0x1fc530001d702cf05a9eb0186e80dfc8f239ffc0190012e376d72018701ae087c0020 []
private def a1424 := C 0x2d001c77504920505a8a30185f30df7fa2080800187726d371506010188086d0021 [Z a1422,Z a1421]
private def a1425 := C 0x63490001b501ac05ab8e0186e80dffa52080800188726d371906019f07690021 []
private def a1426 := C 0x4f01890002ce01d805aae20186e80dfebb20808001061519376d72018808660022 [Z a1425]
private def a1427 := M 0xe664701fb0105acbb0186ea0e82cb16b1c401876d372e15060201085e0123 [] []
private def a1428 := C 0xb370001894205abf80186e80e81a516b1c47e6d372e1915020108600023 []
private def a1429 := C 0x4203d77509b30705a8a10185f30df7f216b1c4726d372e1915060108610023 [Z a1424,Z a1423,Z a1426]
private def a1430 := C 0x1d03e401ab09d60405a4a00184c40dedcf0fffe069372e19060201074b0024 [Z a1417,Z a1418,Z a1420]
private def a1431 := C 0x3a01d72a04a35805a29301849a0de8a90fffe05e372e19150602074f0024 [Z a1414]
private def a1432 := M 0x205b702b50de00105a8a00185ef0df7e90fffe06d372e191506020108570124 [Z a1429,Z a1428] [P a1427]
private def a1433 := C 0x58018c2b02f64605a1870183ef0de5b30fffe052372e19150201074d0024 [Z a1411,Z a1410]
private def a1434 := C 0x4360001833a05a3ea0184c40deccc0fffe064372e191506064a0024 []
private def a1435 := C 0x1431201b70c05afd90189c20e8bae0fefe080a002e901c9020406153a02cc03c0090194001d []
private def a1436 := C 0x38361201970105aef70189b00e89980fefe080a002e901c9020406153a03ab087a001d []
private def a1437 := C 0x502a2d670105b09c0189d40e8ce50fefe080a001c9020406153a02cc03c1087a001d []
private def a1438 := C 0x4e01d26504c20105aef601899c0e898e01bdbba0c402cc3a1506040201c902e90875001e [Z a1436,Z a1435,Z a1437]
private def a1439 := C 0x3502997706840305aec801898a0e8888208080020406152e3a4b6d085b0023 [Z a1438]
private def a1440 := C 0x193f0001a25805b19a018a830e8faa20808002042e3a4b0190064b0023 []
private def a1441 := C 0x581f02531b05b0fb018a810e8ed7208080020406153a4b0188074f0023 []
private def a1442 := C 0x12f00793005b29a018a9c0e92932affa7a801ca018801063a4f6d02e0087d001f []
private def a1443 := C 0x1a63a19018e0105b2c9018a9c0e938c2affa7a801ca0188010206153a4f02e8097c001f []
private def a1444 := C 0x41a00441e05b48b018ab50e96f43ffffe01ae6d4f2e150201a901ba08790020 []
private def a1445 := C 0x4a530001d4019d05b38c018ab50e94ae2ad5806d4f3a2e02010190075b0022 []
private def a1446 := C 0x19d019e3203aa0405b1ee018a830e91842ad5806d4f3a150602010188085f0022 [Z a1442,Z a1443]
private def a1447 := C 0x65680602842005b489018ab50e96ec2ad5806d4f2e1506020101a9085f0022 [Z a1444]
private def a1448 := C 0x4c039d3808ad0505b1ed018a830e90fd1ebde0010206152e3a4f6d085a0023 [Z a1446,Z a1445,Z a1447]
private def a1449 := C 0x184460901c10205b5d4018abb0e9af42f808001886d523a150201018301ae097d0020 []
private def a1450 := C 0x1e3f0001a05d05b6c1018ac40e9d9920808001830102152e526d01a9086a0021 []
private def a1451 := C 0x3c14d0001c2048e05b7da018ac90ea0a0208080018801020415526d01a908640021 []
private def a1452 := C 0x1d29026b1405b78a018ac40e9ed0208080018801153a526d019107650021 []
private def a1453 := C 0x1501c509048b1205b5c4018abb0e9ac22080806d523a2e150201018308650022 [Z a1449,Z a1450]
private def a1454 := C 0x3af01b00503c01505b789018ac40e9ecd2080806d523a150402010188085f0022 [Z a1452,Z a1451]
private def a1455 := C 0x1ff400001a402bf05b9a9018ac90ea4a12080800185022e3a6d019006580021 []
private def a1456 := C 0x1ab4b0001bf01f605b9f2018ac90ea5da1ebde06d573a1506020188075a0022 []
private def a1457 := M 0x14372701a00405ae800188e30e86b50cf080433a2e15020106430124 [] []
private def a1458 := C 0x2d503d10e09ae1405b5c2018abb0e9ab60cf080523a2e1504020107490024 [Z a1453,Z a1454]
private def a1459 := C 0x2e550001cd018305bae5018ac90ea7f60cf0805e3a2e15060402074b0024 []
private def a1460 := C 0x18301d200049202d505b993018ac90ea3e40cf080573a2e15060206440024 [Z a1455,Z a1456]
private def a1461 := C 0x603a57908f70405aec701898a0e88810cf0804b3a2e15060402074a0024 [Z a1439,Z a1441,Z a1440]
private def a1462 := C 0x1403d63809be0605b1ec018a830e90f80cf0804f3a2e1506020107490024 [Z a1448]
private def a1463 := M 0x22c626a0305bbee018acb0eaabf0cf0806d3a2e150604020108530124 [] []
private def a1464 := C 0x1d29006b4605bd98018bfc0eaea706b1c480028a01bd433b19150107640020 []
private def a1465 := M 0x15a1c01f60105bd84018be40eade246c08001bd01ae433b19150107620122 [Z a1464] []
private def a1466 := M 0x1a01930186038f0105bceb018bc80ead9e30808001ae433b1915020107540123 [] [P a1465]
private def a1467 := M 0x12403631905bcc7018bc50eacbb308080019f433b190205440123 [] []
private def a1468 := C 0x413500018b7605bedb018cd10eb2c002afa0808002e91506040187028003850778001e []
private def a1469 := C 0x2e6500028d019305bebe018cd10eb1eb3cfbfc8002800187020406153b02e90870001f [Z a1468]
private def a1470 := C 0x6835000192019d05c0be018cf70eb7a55da1fe8202cb01bd1915060401ca02b802e8090198001c []
private def a1471 := C 0x25360001875b05c180018cf70eb8d51ffffc8002b801ca0615193b6d01bd02de090197001d []
private def a1472 := C 0x5b612002850105c09f018cd70eb6d01ffffc8002b801ca040615196d01bd02cb09018f001d [Z a1470]
private def a1473 := C 0x522508630c05c1e1018cf90ebac81ffffc8002bb01ca04066d01bd01eb02cb08018f001d []
private def a1474 := C 0x1f5e0801f21205c1db018cf90ebab71fdfa0e001eb01bd6d3b060401ca02bb080184001e [Z a1473]
private def a1475 := C 0x1201c82204900d05c093018cd70eb6a71fdfa0e001bd6d3b1915060401ca02b8090184001e [Z a1472,Z a1471]
private def a1476 := C 0x11400601ae0205bfcf018cd10eb4e72f80806d4b3b1506040199075b0022 []
private def a1477 := C 0x1d019f0303b10305be95018cce0eb0ef2f80806d4b3b15060402018708600022 [Z a1469]
private def a1478 := C 0x6202f22d07bd1105c08f018cd70eb6952f80806d4b3b191506040201ae096c0022 [Z a1475,Z a1474]
private def a1479 := C 0x2e05a2360def0505be93018cce0eb0e308e8804b3b191506040207480024 [Z a1477,Z a1476,Z a1478]
private def a1480 := C 0x294f0601c52e05c3b5018d840ebed208e8804f3b191506020107470024 []
private def a1481 := M 0x1201e4018904f53e05bca2018bc50eabc908e880433b1915020106410124 [] [P a1467,P a1466]
private def a1482 := C 0x1e2e02712905c484018d8a0ec09708e880523b191504020107470024 []
private def a1483 := C 0x2510401d21d05c4f4018dca0ec2b03fff806d0115192e3d4301ae086b0022 []
private def a1484 := C 0x1ca470001c4029105c7bd018e830ec8ff0180ffc001c90187564b15026d01ca087c001e []
private def a1485 := C 0x186018c0002fb029205c7bc018e830ec8fb6698a001ae6d02154b56018701c9087b001f [Z a1484]
private def a1486 := C 0x7f01c500049302c405c78a018e830ec7f33fff800187564b2e15026d01ae08740020 [Z a1485]
private def a1487 := C 0x29d3f0501a40305c9cb018e830eceda209fefe002b601eb01ad0215195602cc080186001b []
private def a1488 := C 0x1c53800019601fd05caaa018e880ed0cc0ffffdf8028001ae19150201ad01eb02c7080187001c []
private def a1489 := C 0x1e4c0001c96a05c8e4018e830eccc207ffffe001eb01ad6d02155601ae01ff080184001d []
private def a1490 := C 0x1af02950505d86b05c8e3018e830eccbe01ffffe001ae561915026d01ad01eb0879001e [Z a1489,Z a1487,Z a1488]
private def a1491 := C 0x4b4a0001b7019505cb92018e880ed2d42f80800188564b1915026d01ae08720020 []
private def a1492 := C 0x7501fd0005a502f205c6dc018e830ec6f82080806d02152e4b56018707610021 [Z a1486]
private def a1493 := C 0x1005be050ea902f505c6d9018e830ec6ee0484804b432e19150206480024 [Z a1492,Z a1490,Z a1491]
private def a1494 := C 0x701a03203a32205c4ef018dca0ec2960282803d2e191506040107460025 [Z a1483]
private def a1495 := C 0x1490201b20705c68f018dfc0ec5b9028280402e1915060406410025 []
private def a1496 := M 0x2208cf028516e04005bca0018bc50eabb60282803b19150604020107400125 [Z a1479,Z a1480,Z a1482] [P a1481]
private def a1497 := M 0x400ea102e2258e0505adff0188e30e86a80282803a2e150604020107420125 [Z a1461,Z a1462,Z a1458,Z a1460,Z a1459] [P a1457,P a1463]
private def a1498 := M 0x50cf9058f21810105a1860183d40de5a7028280372e191506020107460125 [Z a1433,Z a1431,Z a1434,Z a1430] [P a1432]
private def a1499 := M 0x32cff0b8c74f801059fa50182fc0de0be79f82e191506040201073f0126 [Z a1409,Z a1494,Z a1495,Z a1493] [P a1498,P a1497,P a1496]
private def a1500 := C 0x102dd21078302059cc80182db0dd9bb79f82b191506040201073d0026 [Z a1403,Z a1404,Z a1405]
private def a1501 := C 0x1029c3305fa010599cc0182820dd1c979f826191506020106360026 [Z a1400]
private def a1502 := C 0x13702018c0105ce9d018e9f0edada2ce5fec401dc6d1a15023b01ca02e5087f001d []
private def a1503 := C 0x13000783105cded018e9f0ed9e22ce5fec401dc6d1a3b01aa01ca02e0070182001d []
private def a1504 := C 0x1953d0301983805cef6018ea30edcce0fffd0806d15023b5601aa01ca02b7080180001d []
private def a1505 := C 0x5f320079019105cfb7018ea60eddef01ffffe001ca01aa56151a6d01f50775001e []
private def a1506 := C 0x5d02930705cd4605cdd8018e9f0ed99f01bbfbcc6d1a15023b5601aa01ca0873001f [Z a1503,Z a1502,Z a1504,Z a1505]
private def a1507 := C 0x4802d90707877705cda7018e9f0ed8976698a001aa563b02151a6d01ae08720020 [Z a1506]
private def a1508 := C 0x451a044c1105d0d3018ea80ee1840ffffdf802c7028001af153b01bd02b602c90801a1001b []
private def a1509 := C 0x1e510601e20505d0c3018ea60ee0d50fa08080028001af15033b5601bd02b6080185001d [Z a1508]
private def a1510 := C 0x9350201861505d19d018eac0ee2cb04c2898001bd01ae3b03156d01af028d080182001e []
private def a1511 := C 0x19e371c01940205d1d9018eae0ee3e101bbfbcc01af6d1503023b5601ca086e001f []
private def a1512 := C 0x19a01f824059e2c05d09c018ea60edfe06698a001ae563b0203156d01af086d0020 [Z a1509,Z a1510,Z a1511]
private def a1513 := C 0x74029f2406832d05d09b018ea60edfdc2f80806d1a1503023b5601ae08650021 [Z a1512]
private def a1514 := C 0x5d05c52b0ed3019205cd8c018e9f0ed7c30880801a1503023b5606410023 [Z a1507,Z a1513]
private def a1515 := C 0x19821005501b905cce5018e9f0ed6d901ccb22e1a15040238063f0025 []
private def a1516 := C 0x3430201b13305d2fb018eca0ee78220808037271d1506026d01ad08630021 []
private def a1517 := C 0x2b3e00019d6905d3dc018ecf0ee8f801ccb2020406151d273b07460024 []
private def a1518 := C 0x697e0502c45005d2de018eca0ee6b401ccb22e0206151d2737074c0024 [Z a1516]
private def a1519 := C 0x5306a42b10c901e705ccb7018e9f0ed5e230801a150604030206310027 [Z a1515,Z a1514]
private def a1520 := M 0x1e732ec0ca10184a1010599cb0181fe0dd1c1308019150604020106320127 [Z a1501,Z a1500] [P a1401,P a1499]
private def a1521 := C 0x1310a01801205999a0181f40dd0c13080161504030201062f0027 []
private def a1522 := C 0x321f005b5105d58d018ed90eecd60adfe0808002fb3727020e162e01ae03ab09018f001d []
private def a1523 := C 0x446602029e5205d58c018ed90eecce02afbff6c202cc01ae2e160e02273702fb09018a001e [Z a1522]
private def a1524 := C 0x301b30403f30c05d580018ed70eec9c3fff8001873727020e162e6d01ae09790021 [Z a1523]
private def a1525 := C 0x572914700405d7cd018ee50ef3a003bde28001ae19160e02273701880280097c0020 []
private def a1526 := C 0x567d1a02cf1c05d6fa018edf0ef1c30197a2c401883727020e16196d01ae09770021 [Z a1525]
private def a1527 := C 0x5001b71a03e35005d6c6018edf0ef0bd2f80806d19160e022737018808640022 [Z a1526]
private def a1528 := C 0x1203bd2409a30205d4fe018ed50eec930fffe03727020e16192e6d085f0023 [Z a1524,Z a1527]
private def a1529 := C 0x3a13d0001a403de05d9df018f930ef8e401ffffe001ca55190229376d01e80877001e []
private def a1530 := C 0x2eb750002b203e005d9dd018f930ef8db45f29401ae55190229376d01c908750020 [Z a1529]
private def a1531 := C 0x2e0019f00039903ff05d9be018f930ef88e3fff806d372902192e5501ae086e0021 [Z a1530]
private def a1532 := C 0x2904a0001c002da05dae3018f930efbb416b1c4552e1902377d064f0022 []
private def a1533 := C 0x1f002ba0006b104aa05d993018f930ef7920cdfa8372902192e55064a0023 [Z a1531,Z a1532]
private def a1534 := C 0x4a420001b0018c05dcb1018f930effc21ebde07d5504023a6d018807610020 []
private def a1535 := C 0x4101880002e101c905dbf4018f930efea512f4c06d3a02042e557d075c0021 [Z a1534]
private def a1536 := C 0x401c800048101cc05dbf1018f930efe990197e02e0e040201293a07450024 [Z a1535]
private def a1537 := C 0x4ad04973e0b870705d4f9018ed50eebfd678019160e040227063a0026 [Z a1528]
private def a1538 := C 0xa461801ac0805ddd8018f950f82e1678019160e0402012e07400026 []
private def a1539 := M 0xa02d28941db06f2e2016bfd10f5029ade16f0100e0604030106300128 [Z a917,Z a914,Z a919,Z a916] [P a913,P a915,P a918]
private def a1540 := M 0x93bde0cf8019bbd010599990181dd0dd0b916f0150604030201062d0128 [Z a1521,Z a1519,Z a1518,Z a1517] [P a1520]
private def a1541 := C 0xa09b15a18af0905d4f7018ed50eebf616f0160e04030201062e0028 [Z a1537,Z a1533,Z a1536,Z a1538]
private def a1542 := M 0x301c9f22dd00494f90103cb9753e709b0ca16f0120e06030201062f0128 [Z a1388,Z a958,Z a1387,Z a1385] [P a1386,P a1384]
private def a1543 := C 0x10490260af6030595890181b70dc5c316f0140e06040302062f0028 [Z a1390,Z a1394,Z a1395]
private def a1544 := C 0x472c02700f05debb018fc70f84dc02a1e027000f103805340026 []
private def a1545 := C 0x29470201bd2305dfe5018fd30f88a905aad080331006012e4d028007580023 []
private def a1546 := C 0xe01830402e22405dfe4018fd30f88a02080804d2e010610336d07530024 [Z a1545]
private def a1547 := C 0x25440a01bb0f05df9f018fc90f86e10bd2a233100601002e4907460025 []
private def a1548 := C 0x2401bf0604822505dfe3018fd30f889c0bd2a2331006012e4d06420025 [Z a1546]
private def a1549 := C 0x2a490201bb1005e2bd01908e0f8fcb17bbfff802a001ae3b000101e5028902cc080189001e []
private def a1550 := C 0x1d6f04029f0305e2a401908c0f8f870ffffdf8028901e501003b01ae028002a0080186001f [Z a1549]
private def a1551 := C 0xe01a30e03a60605e2a101908c0f8ef907ffffe0028001ae3b00010f01e5028908780020 [Z a1550]
private def a1552 := C 0x2601d92104b20705e2a001908c0f8ef203c4c0f001e5100f01003b01ae0280086b0021 [Z a1551]
private def a1553 := C 0x5402af38068c2305e1f4018ff70f8dfa4af2fe6d38100f01003b01ae085f0023 [Z a1552]
private def a1554 := C 0x2b02fa3807d44505e1d2018ff70f8d9a1befa03b00010f10386d074c0024 [Z a1553]
private def a1555 := C 0xd590001de6605e5ae0190b20f96ee09d28059380f012e6d064d0023 []
private def a1556 := C 0x18803bd3d098c0105e1cf018ff50f8d8a01defa38100f01003b063b0025 [Z a1554]
private def a1557 := C 0x6350001843b05e7810190c60f9b860880800103060f3b59063c0024 []
private def a1558 := C 0x67441401ab0305e6910190b20f98e302a1e03b100f06003f063d0025 []
private def a1559 := C 0x3401ae1603bd0405e6900190b20f98df01defa000103060f103b073a0026 [Z a1558,Z a1557]
private def a1560 := C 0x404c23d0bd80205e1ce018ff50f8d8701defa2e00010f1038063a0026 [Z a1556,Z a1555]
private def a1561 := C 0x1e560201de1005deba018fc70f84d54d90100f0603002706330027 [Z a1544]
private def a1562 := C 0x573b0401a10305e7ef0190c80f9d9a7ffe2e1f0601243a06420023 []
private def a1563 := C 0x327c0402d61f05e7d30190c80f9ccf40801f1906012405320025 [Z a1562]
private def a1564 := C 0x220997019517f80105deb9018fb30f84ce13a4000103060f10062c0028 [Z a1561,Z a1547,Z a1548,Z a1560,Z a1559]
private def a1565 := C 0x123000018f4205e9ff0190e60fa3871ec9d98001ca01ac0188276d01aa02b9070184001d []
private def a1566 := C 0x1924c0001bf01de05eac30190e90fa4c420808001aa6d271100283701ad086e0020 []
private def a1567 := C 0x1c370001835305ebce0190e90fa7ad1ffffc8002926d27112801ad01ca02e608018e001c []
private def a1568 := C 0x1018e0002e2018f05eb920190e90fa6892080800188280311276d01ac07610021 [Z a1567]
private def a1569 := C 0x4f430001be019205e9af0190e60fa1a02080806d2e270028377a075d0022 []
private def a1570 := C 0xe039b0908b4019405e9ad0190e60fa19401f4802e271103002837074a0024 [Z a1569,Z a1565,Z a1566,Z a1568]
private def a1571 := C 0x3703d51a09c90305e9aa0190e30fa18b408000030410112706330027 [Z a1570]
private def a1572 := C 0x32c006c2f05ed870190fd0faaf720808000031016018c05330026 []
private def a1573 := C 0x33f2a01a41005eedc0191ce0fafc617bbfff8000106194e01ae01e802d8086f0020 []
private def a1574 := C 0x6018e5002f61405eebe0191ca0faeea01b2ede201ae4e191006010001c9085e0023 [Z a1573]
private def a1575 := C 0xc01d05804a20105ee920191c80fadf33fff8000010610192e4e01ae08570024 [Z a1574]
private def a1576 := C 0x22506651005f0ae0192bf0fb3ee0398c08001f800011012192e028008630022 []
private def a1577 := C 0x92d02760105efed0192a00fb2be02f7c0806d522e1910010001dd08630023 []
private def a1578 := C 0x25a2301ed0105f0a90192a40fb3dc02f7c0806d2e191210010001f8085e0023 [Z a1576]
private def a1579 := C 0x12e19760205f1830192c70fb5c902f7c0806d522e1210010001ff08630023 []
private def a1580 := C 0x42431901bf1c05f2a90192e80fb99101bebfc001c90187521210010001ca08690021 []
private def a1581 := C 0x1929006c4205f2ec0193810fbad001bebfc001c9018752100001ae01cc076d0021 []
private def a1582 := C 0x701bd1f03fe1e05f2a70192e80fb9833fff800187522e1210010001ae08610023 [Z a1580,Z a1581]
private def a1583 := C 0x4e2700717505f1d00192e80fb7903fff8001875212100100018807530023 []
private def a1584 := C 0xb381b01981605f4b60193930fbee920808052191210010001ad074d0023 []
private def a1585 := C 0x1e371b018f0b05f4ee0193ae0fc081208080018852191210010001ae085f0023 []
private def a1586 := C 0x21506430205f48901938b0fbde220808001885219121001a006550023 []
private def a1587 := C 0x48531801d30205f5c10193c90fc1d6208080018c522e19100001ae075d0023 []
private def a1588 := C 0x1e01bb4204800105f3ea0193870fbd902080800001101219520188074c0024 [Z a1586,Z a1584,Z a1585]
private def a1589 := C 0x1029b1f06877605f1cf0192e80fb789208080000110122e520187074e0024 [Z a1583,Z a1582]
private def a1590 := C 0x7601e34804d80205efec0192a00fb2b120808000011012192e526d08580024 [Z a1577,Z a1578,Z a1579]
private def a1591 := C 0x1e2a006a4805f6940193e10fc3a92080800110122e52018f064a0024 []
private def a1592 := C 0x11b19470105f7bc01949a0fc7821fdffbf29202cc0188010610125c03c9087d0020 []
private def a1593 := C 0x1ac383001910205f9ab0194d20fcc93668990806d19120601018802b302f10879001f []
private def a1594 := C 0x1b3513018e2305f8dd0194bf0fcac66689908002d819120601018802b302e8080181001f []
private def a1595 := C 0x63310078019405f9fb0195820fcdeb79f8808002ef02b306121902e80384070186001e []
private def a1596 := C 0x2b780002ad01a305f9ec0195820fcdb938ffeff802b3018801061219028902e8087e0020 [Z a1595]
private def a1597 := C 0x243506018e0a05f8a70194b90fc9b138ffeff802b30188011219028902ca07760020 []
private def a1598 := C 0x1d02cc4906da0b05f8a60194b90fc9ac17bbfff802896d19120601018802b308750021 [Z a1597,Z a1594,Z a1593,Z a1596]
private def a1599 := C 0x3a4f2101e20e05f7a80194980fc6bc069082c8018801061012195c028008650022 [Z a1592]
private def a1600 := C 0x1803804907f33a05f7f70194b90fc89e069082c80188010612195c6d0289086d0022 [Z a1598]
private def a1601 := C 0x1974b0001bc01e205fbb90195850fd1b505cbb78802805c2e1906018c028907700021 []
private def a1602 := C 0x4630007f7605fca50195850fd3c602f7c08001ba6d5c2e191001ae01dd0801800021 []
private def a1603 := C 0x123804018c1605fdb40195870fd6ca0880808080039c01ff01c95c12060101ca03b50901a2001d []
private def a1604 := C 0x34d1e01cc0705ffaa01968a0fdbde1fdffbf29202cc01ca010610121901c903c809018e001e []
private def a1605 := C 0xb3420018f0105fef20195ea0fdac01fdffbf29202cc01ca01061012195c01c903c00a019d001e []
private def a1606 := C 0x43b2c01961305fe910195a50fd8c21fdffbf29202cc01ca010612195c01c903b5090193001e []
private def a1607 := C 0x64350a7d0305fff70196a80fddaa1fdffbf29202cc01ca010610125c01c903c9090193001e []
private def a1608 := C 0x243d0601ac0506818b0196b20fe0b61fffbfc08003bf02ca028901c919120102fa03c00901b9001b []
private def a1609 := C 0x2450001bd470682d401979d0fe4d1078ffdff8002e802b301ca0601c902d8039e07019a001c []
private def a1610 := C 0x14c1501c6010683c70197b10fe79f01ffffe0808002fa01c96d12060102f103bf03ce0901b50019 []
private def a1611 := C 0x133140189050684ea0197d80feada05aad080808003ce03c002f101ca01061201c902fa03cf0a01dc0018 []
private def a1612 := C 0x17f3802ce010684e90197d60fead302d88080808002fa01c96d12060101ca02f103c003ce0a01c90019 [Z a1611]
private def a1613 := C 0x13310601800106849b0197cc0fe8fd718de08e9203c002f101ca0612196d01c903cd0901b2001a []
private def a1614 := C 0x27d1b02d42b06839d0197b10fe6a01fffbfc08002fa01c96d1912060102f103bf09019d001b [Z a1610]
private def a1615 := C 0x18201da5904c60206849a0197cc0fe8f41fffbfc08002fa01c96d1912060101ca02f103c00a01b1001b [Z a1613,Z a1612]
private def a1616 := C 0x2d01857702f4010682960196ba0fe39e6689908002d801c91912060101ca02b302e8090197001d [Z a1609]
private def a1617 := C 0x2018d0802f4080681880196b20fe0a538ffeff802b301ca01121901c9028902ca08018c001e [Z a1608]
private def a1618 := C 0x4004a101eb0bc6020682950196ba0fe39938ffeff802b301ca010612196d01c902d809018e001e [Z a1616,Z a1614,Z a1615]
private def a1619 := C 0x2730007e570680b90196b20fdec90feffe82028901c96d19120601ca029e080185001f []
private def a1620 := C 0x5802ae019106a70305fe8a0195a10fd89b069082c801ca01061012195c01c90280097b0020 [Z a1606,Z a1605,Z a1604,Z a1607]
private def a1621 := C 0x1806a601f310fc580680b80196b20fdec2069082c801ca010612195c6d01c902890901830020 [Z a1619,Z a1617,Z a1618]
private def a1622 := C 0x3771c02b00805fd930195850fd5eb069082c801ca010610125c6d01c901ff0901810020 [Z a1603]
private def a1623 := C 0x2c3d0001ad690687950198c60ff0d10ffffdf8028001c919100601ae01cc02b3080187001f []
private def a1624 := C 0x6a4f0301cf050687f90198c60ff2e638ffeff802ce02b3061901c9028902b602e80801a2001c []
private def a1625 := C 0x3a019d030393230687db0198c60ff292078ffe8001cc01ae06195c6d01c902890801870020 [Z a1624]
private def a1626 := C 0x1cc470d01c50d0689d40198cd0ff7ae088080808002fa02b601e81910060101dd039c09019d001b []
private def a1627 := C 0x1c8701102b5030689af0198c90ff6c701fdfbfe8602e801dd0106101901e802b602fa09019a001c [Z a1626]
private def a1628 := C 0x18301b81103f2060689ac0198c90ff6b907ffffe001e86d1910060101ae01dd02b3090189001f [Z a1627]
private def a1629 := C 0x2e3400018862068bf60198dc0ffda907ffffe0028901dd01ae195c01c9028002a308019d001e []
private def a1630 := C 0x27740202b02a068bbd0198da0ffc9005cbb788028001c95c19060101ae01dd0289090192001f [Z a1629]
private def a1631 := C 0x2b450001b070068af70198da0ffad905aad08001dd01ae0106105c6d01c901ff09018b0020 []
private def a1632 := C 0x18101e21104e92e0689840198c90ff5c605aad08001dd01ae010610195c6d01e80901810020 [Z a1628]
private def a1633 := C 0xc510601ca3a068db50198f610818102f7c08001e801ae01061012195c0280097b0020 []
private def a1634 := C 0x3a3916018f01068cfc0198e00ffff202f7c08001e801ae010610125c6d01ff0901810020 []
private def a1635 := C 0x2f02890b05c1090686fa0198be0feffd01ffffe001c96d5c19100601ae01cc087a0021 [Z a1623,Z a1625]
private def a1636 := C 0x103d41309d62f0689830198c90ff5be01ffffe001c96d5c1910060101ae01dd0901800021 [Z a1632,Z a1631,Z a1630]
private def a1637 := C 0x4a27007771068eaa0199931083b217bbd18802b301cc0610192e01ca02cc080184001e []
private def a1638 := C 0x22520001ec74068ea70199931083a505cbb78801cc0610192e5c01ca028008790020 [Z a1637]
private def a1639 := C 0x14e0001ce4f068fdd01999810878602f7c08001dd010610192e5c01ca0280097f0020 []
private def a1640 := C 0x501931f02fd01068f9a0199931085db01ffffe001ca6d5c2e1910060101dd097a0021 [Z a1639]
private def a1641 := C 0x8118303fb2d910a05fd910195850fd5da66f08001ae01061012195c6d01c909750022 [Z a1622,Z a1620,Z a1621,Z a1635,Z a1636,Z a1634,Z a1633]
private def a1642 := C 0xa6d00029b7705fca40195850fd3bf66f08001ae1012192e5c6d01ba08750022 [Z a1602]
private def a1643 := C 0x288049101880b820605f7820193fd0fc5ce3fff806d5c1912100601018808600023 [Z a1599,Z a1600]
private def a1644 := C 0x7801900002ea028805fb930195850fd0d03fff806d5c2e191006018c075e0023 [Z a1601]
private def a1645 := C 0x79149704b235bc7805fca30195850fd3ba3fff806d5c2e191210060101ae096e0023 [Z a1642,Z a1641,Z a1638,Z a1640]
private def a1646 := C 0x12600642706918c0199b7108ac52080807b5c2e19018c054e0023 []
private def a1647 := C 0x1e510201da0c06928a0199ee108d8b20808001875c2e1006018c06540023 []
private def a1648 := C 0xc502301cf2c0691ba0199cb108bbc20808001875c12100601018807560023 []
private def a1649 := C 0x501a8105ba44eb2605f6e20193fd0fc4ed20808001061012192e5c6d085b0024 [Z a1643,Z a1644,Z a1645]
private def a1650 := C 0x663e17019b170692e20199f0108ef520808001061012195c0188074f0024 []
private def a1651 := C 0x3b390201a4080693fe019a871092a90ff080808003bb01ae5e120600028903be08018f001f []
private def a1652 := C 0x242c0077500693b6019a871090e80df7cffba00289018706122e5e6d03b00801880020 []
private def a1653 := C 0x101bc0203fd510693b5019a871090db0feffe8201ae6d5e2e120600018702890901810021 [Z a1652,Z a1651]
private def a1654 := C 0x134000190350697d0019acc109cb8209ff880808003d102d05e19100602cc03c003d20901cd001b []
private def a1655 := C 0x82b0270010698ab019adc109eaf209ff880808002d05e191006018802cc03c003d30901b9001b []
private def a1656 := C 0x18381d018c010698dd019ade109faf1ebe8080808003c002cc061012195e02b602d003d20a01c8001c []
private def a1657 := C 0x1018e1202fe360697cf019acc109cb11ebe8080808003c002cc01880610195e02d003d10901b8001c [Z a1654,Z a1655]
private def a1658 := C 0x81d02581d069787019ac8109ae71ebe8080808003c002cc018806121902b602d003d00901bf001c []
private def a1659 := C 0x4825126b070699bb019b8f10a19b108ffbffff8003cb02d01910018802cc03ca03d10801c2001b []
private def a1660 := C 0x402a333068e1e069786019ac8109ad8108ffc808002d002b65e19121006018802cc03c00a01b3001d [Z a1658,Z a1657,Z a1656]
private def a1661 := C 0x2103825908951f069785019ac8109acf6689908002cc0188061012195e02b602d0090194001e [Z a1660,Z a1659]
private def a1662 := C 0x2103b3780990010696ff019aaf109ab90ffffdf80280018800061012195e02b6097c0020 [Z a1661]
private def a1663 := C 0x144a0001c35e069ae5019bab10a4d107ffffe002890612195e6d01ae029c0801800020 []
private def a1664 := C 0xb01950603881a069ab9019ba710a3da069082c801ae6d5e1912060001880289097f0021 [Z a1663]
private def a1665 := C 0x1a03f37a0aba1b0696c6019aad1099a0069082c801ae5e19121006000188028009770021 [Z a1662]
private def a1666 := C 0x2af05d5019c0f9806069684019aa51097e366f080018800061012195e6d01ae09720022 [Z a1665,Z a1664]
private def a1667 := C 0x63d1601a7010695c7019a8f1096bc66f08000061012195e6d01ad08600022 []
private def a1668 := C 0x1801fd0805a9530693b3019a871090cd2080806d5e2e12100600018708610023 [Z a1653]
private def a1669 := C 0x1bc470001ba0283069c85019bc110a7ea2080806d5e2e19120601a4075f0023 []
private def a1670 := C 0x2832b006d02ae069bda019bc110a6fd2080806d5e2e121006018f075d0023 []
private def a1671 := C 0x1b009b401ba19a6620693a4019a8710909c128ce800061012192e5e6d085a0024 [Z a1668,Z a1667,Z a1666,Z a1670,Z a1669]
private def a1672 := C 0x3929006b62069da6019bc110ab87458fa001a601870110126d018801ae08760020 []
private def a1673 := C 0x95f0001f568069da0019bc110aaf520808001886d121001018701a607630021 [Z a1672]
private def a1674 := C 0x2a82a006e02d2069ee0019bc610aef01ffffc8001c901a6018710018c01ae02e8070184001e []
private def a1675 := C 0x1f530007f02a5069f8d019bc610afeb3cfbfc8001ca0187102e6d018c02e2077c001e []
private def a1676 := C 0x1cd5b0001f502a8069f8a019bc610afde01ffffe0018c6d2e10018701a601ca0775001f [Z a1675]
private def a1677 := C 0x78530001c801cb069fe7019bc610b1d73fff800187102e6d018c01c406620020 []
private def a1678 := C 0x1c14b0701c61106a1a1019bc610b5ad7ffdfe01ca01c46d1001018701c901dd080185001d []
private def a1679 := C 0x113f0001ac5006a0e2019bc610b4817ffdfe01ca01c46d10018701c901cc077f001d []
private def a1680 := C 0x6701e60704d75206a0e0019bc610b3f9458fa001c46d121001018701ae01c90879001f [Z a1679,Z a1678]
private def a1681 := C 0x5502a70305f905069eb6019bc310adf72080800187102e686d018c065f0022 [Z a1674,Z a1676,Z a1677]
private def a1682 := C 0x28a410301a82b06a382019bcd10b9f205cbb78801ca01a60188196d018c0289070180001e []
private def a1683 := C 0x1f67a0302c65006a2dd019bcd10b984208080018c6d1910018801a6065f0021 [Z a1682]
private def a1684 := C 0x1f3f0001aa5e06a4ef019bd010bed101ffffe001cc01ae6d191001ad01e10777001d []
private def a1685 := C 0x5530201ce0206a5cb019bd010c0be718dea01c401ad0110196d01ae01dd087c001e []
private def a1686 := C 0x5f500001d001af06a49e019bd010bcfd718dea01c401ad011012196d01ca0872001e []
private def a1687 := C 0x1b301be0303ee5106a2dc019bcd10b98120808001881019686d018c065d0022 [Z a1683]
private def a1688 := C 0x5205c20c0e9b6f069d99019bc110aae21ca3bc6d682e1210010187075c0023 [Z a1673,Z a1681,Z a1680]
private def a1689 := C 0x2403ea0709e85206a2db019bcd10b8fd1ca3bc6d68191210010188075a0023 [Z a1687,Z a1686,Z a1684,Z a1685]
private def a1690 := M 0x62b04690b06a8b9019bf810c7c820808001a0018801877b6d1206670121 [] []
private def a1691 := M 0x282400594c06a7ed019bf410c68a208080018c018801877b6d0006610121 [] []
private def a1692 := M 0xd440801b10f06a98b019cc210c9901fffbe018c01887b6d1900065a0122 [] []
private def a1693 := M 0x1019f3803894e06a7eb019bf410c68019c48001877b6d2e12010007590123 [] [P a1691,P a1690]
private def a1694 := C 0x39610301f01806aa8e019d8710cbd4128ce8000110122e6d7e018708610023 []
private def a1695 := M 0x1692a02830206abe6019da110cfe213a58001876d2e121006010008580124 [] []
private def a1696 := M 0xa02bb7806912106a7c9019bf210c5ab13a5807b6d2e1912010007520124 [] [P a1693,P a1692]
private def a1697 := C 0x1019a2002fb0106aa8d019cea10cbd013a5807e6d2e1912100100085a0024 [Z a1694]
private def a1698 := M 0x23113763006abb5019d8e10ceec13a58001816d2e19121006520124 [] []
private def a1699 := M 0x305c502970dd60106a7c8019bee10c5a10fffe06d2e19121006010008510125 [Z a1697] [P a1696,P a1698,P a1695]
private def a1700 := C 0x3a09f82d19b871069d97019bc110aadb0fffe0682e1912100106440025 [Z a1688,Z a1689]
private def a1701 := C 0x631cc2068a4bb12705f6e10193fd0fc4e60fffe05c2e1912100601074a0025 [Z a1649,Z a1646,Z a1648,Z a1647,Z a1650]
private def a1702 := C 0x2706f601dd12bd0305efeb0192a00fb2a90fffe0522e191210010007470025 [Z a1590,Z a1589,Z a1588,Z a1587,Z a1591]
private def a1703 := C 0x7109f401ba1ac4630693a3019a871090970fffe05e2e191210060007490025 [Z a1671]
private def a1704 := C 0x301fb5a059d1c05edf00191c60fad8c0fffe04e2e191006010007440025 [Z a1575]
private def a1705 := C 0x13900018e3a06a78f019bee10c4930fffe06c2e1912100006430025 []
private def a1706 := C 0xe470001ac5506ae86019fc710d5aa04848052463a1201053e0024 []
private def a1707 := M 0x4721b029d0106ade5019fac10d4cf01defa3a121006010006360126 [Z a1706] []
private def a1708 := M 0x1d3fcf0df101a6ee0105edef0191aa0facfd01defa2e19121006010007400126 [Z a1704,Z a1702,Z a1701,Z a1703,Z a1700,Z a1705] [P a1699]
private def a1709 := C 0x162f00018c4506af95019fe010d89601ffffe001ae6d0006122801aa01ea08700022 []
private def a1710 := C 0x1ca410501b50206afd8019fe010d9da01ffffe001af6d0003062801ae01dd086c0022 []
private def a1711 := C 0x712e0073019f06b0c4019fe510dc8074b88201ae1a1206036d01c3075c0023 []
private def a1712 := C 0x5901b40503de0406afd6019fe010d9cb37dda86d000306121a2801ae08590024 [Z a1710,Z a1711]
private def a1713 := C 0x1f23e1001ad2a06b1b9019fe510dead3fff80592e1a12060301ae07540023 []
private def a1714 := C 0x1c201891002f64506b19e019fe510ddd802a1e02e1a1206034606400025 [Z a1713]
private def a1715 := C 0x4602bf1b06d61106aede019fca10d6fd7986000306121a2806350026 [Z a1709,Z a1712]
private def a1716 := C 0x1590001de5a06b38f019ff510e2d655a882000610121d276d01ad01ca09710020 []
private def a1717 := C 0x1501b80203ca01a306b2c6019ff510e1984080271d121006002e07460025 [Z a1716]
private def a1718 := C 0x492602690106b5fd01a0ba10eaa417bbc080028001dd512806010001e802b6090187001d []
private def a1719 := C 0x56d0202a60406b5fa01a0ba10ea957ffdfe01c96d000106285101ae01dd097c0020 [Z a1718]
private def a1720 := C 0xa3904019c1f06b5bb01a0b610e8ea7ffdfe01c96d0006285101ae01cc08760020 []
private def a1721 := C 0x101e13304e40406b58a01a08910e7e166f08001ae5128120601006d01c909710021 [Z a1720,Z a1719]
private def a1722 := C 0x2a2600675006b4be01a08910e69a66f08001ae512812002e6d01ba08710021 []
private def a1723 := C 0x1802d63707935106b4bd01a08910e6933fff806d2e00010612285101ae096a0022 [Z a1722,Z a1721]
private def a1724 := C 0x622a12711106b482019ff710e4f73fff806d0001061228510188085c0022 []
private def a1725 := C 0x903db01ac09ea1506b3fe019ff710e4e24080000106121d2806350026 [Z a1724,Z a1723]
private def a1726 := C 0x1d530001d77006b8d301a1b810f18301bffc0003061227282b2e08500024 []
private def a1727 := C 0xc550201d30506b9c701a1d010f3a840802b27121006030007400026 []
private def a1728 := C 0x2460001b04806b88a01a1a510efca4080251006030100062f0027 []
private def a1729 := M 0x1240ef0ea401aa870105edee0191a60facf3408019121006010006330127 [] [P a1708,P a1707]
private def a1730 := C 0x10592901e13005ed860190fd0faaeb408016121003010006300027 [Z a1572]
private def a1731 := C 0x482d02760506b7dd01a1a310eed4408022121006030006330027 []
private def a1732 := M 0x301d52d04970206b8d001a1a510f0fa408027121006030006350127 [Z a1726,Z a1727] []
private def a1733 := C 0x19a3a03019b3a06bac001a28510f5df38f8806d27061013193701ae08660023 []
private def a1734 := C 0x243d2601a41006bcae01a29010fad501ccb08201c601a93710060101ae01c908740020 []
private def a1735 := C 0xe01805702d11406bcaa01a29010fac82ad5802e010610133701a907500023 [Z a1734]
private def a1736 := C 0x19d3d0501a01406bdf001a2ef10fee05defffe0028901c63b011901fc02e8077b001f []
private def a1737 := C 0x2b470001c27206bed801a2f41180f406b1c0880280371906013b01c6028908760020 []
private def a1738 := C 0x198600501ff3206bdd201a2ef10fe8b02f7c08001c63b0110196d01fc07650021 [Z a1736]
private def a1739 := C 0x102800905a80106bdc901a2eb10fdef01ffffe06d37191006013b01c608640022 [Z a1738,Z a1737]
private def a1740 := C 0x901cc6304a01f06bbf501a28810f9af7ffe37131006012e3a074b0024 [Z a1735]
private def a1741 := C 0x662e0072019406c0ab01a3a611859a20808001836d3a10063b7601ae08760020 []
private def a1742 := C 0x684a1701cb1306c1ac01a3a61188801fdfa0e002893b04063a6d01b802b6087f001d []
private def a1743 := C 0x222c006c4e06c29001a3bd118a8d1fdfa0e0028901ae04063a6d01b802cb080185001d []
private def a1744 := C 0x501cb3204912c06c19301a3a61187b8019982a801ae3b0406103a6d01b8086d001f [Z a1742,Z a1743]
private def a1745 := C 0x333200018e6506c0da01a3a611869026a0ca01926d1006043b01a9075e0020 []
private def a1746 := C 0x3202ae3406a06606c0d901a3a611868c2080803b0406103a6d019207590021 [Z a1745,Z a1744]
private def a1747 := C 0x66530001d401b906c08601a3a61184b8208080763b06103a6d018307630021 [Z a1741]
private def a1748 := C 0xf31027a0d06c3ac01a3da118d8c2080806d3a1304013b7b07570022 []
private def a1749 := C 0x2ca400001aa038a06c3ff01a3e1118eda1390a6763a10063b018306520022 []
private def a1750 := C 0x1f2270066029906c4f001a3e111918b26a0ca0192563a106d018801ae0772001e []
private def a1751 := C 0x1ea520001db02bc06c4cd01a3e11190a920808001886d103a560192065f001f [Z a1750]
private def a1752 := C 0x5d420001b3019f06c5ea01a3e11193ca01ffffe001c901ae6d105601a901d5077b001b []
private def a1753 := C 0x1f019800038c01b706c5d201a3e11193896698a001b801a956106d01ae01c9077a001c [Z a1752]
private def a1754 := C 0x1a901de0304c201b806c5d101a3e11193853ffffe01ae6d2e105601a901b80773001d [Z a1753]
private def a1755 := C 0x5a02b003068701bb06c5ce01a3e11192fc1ebde0563a102e6d0192065a0020 [Z a1754]
private def a1756 := C 0x2c104c63b0bf101bd06c08201a3a61184a801ccb23a13100604013b07450024 [Z a1747,Z a1746,Z a1748,Z a1749]
private def a1757 := C 0x1be048d019e0af92006bbf401a28810f9ac7ffe2e01061013193707480025 [Z a1740,Z a1739]
private def a1758 := C 0x4308943e159301be06c08101a3a61184a57ffe2e01040610133a07440025 [Z a1756,Z a1751,Z a1755]
private def a1759 := C 0x213e0001a25f06bbb501a28810f887678019130604012806370026 []
private def a1760 := C 0x13430001b15606c98801a3e9119bf755a88201ae27040620284901c9086b0021 []
private def a1761 := C 0x583b05019d0d06c8cb01a3e4119ad23fff8049280604272e01a707580022 []
private def a1762 := C 0x5f01b90703f32306c8b501a3e4119a8b0880802e27040620284907510023 [Z a1761,Z a1760]
private def a1763 := C 0xf028b0705c12506c8b301a3e4119a804080270304062028063b0025 [Z a1762]
private def a1764 := C 0x270df501df24ad3e06babc01a28510f5cd2ef801040610131906340027 [Z a1733,Z a1759,Z a1757,Z a1758]
private def a1765 := C 0x1ab27006e01d206cbca01a3fe11a2ac40b7f08001fc01ca28005d018701e802e808018e001b []
private def a1766 := C 0x18421006701a506cbf701a3fe11a3ac1390cba0028001ca28005d018701e802ab08018c001b []
private def a1767 := C 0x32740002be01a606cbf601a3fe11a3a506b1c08801e801875d0600283701ca0280090189001c [Z a1766]
private def a1768 := C 0x2b01e90304f31206cb8801a3fb11a0ff37dda801875d2e060028376d01ae097b0020 [Z a1765,Z a1767]
private def a1769 := C 0xc600401f42306ce8a01a49811a99140b7f08001ca01ad37280006195d02e8090184001d []
private def a1770 := C 0x51421a01b00206cd9a01a3fe11a6ea40b7f08001ca01ad6d372806195d02d0090190001d []
private def a1771 := C 0x301e42004db0806cd9401a3fe11a6ca2080805d19060028376d01ad08670020 [Z a1770,Z a1769]
private def a1772 := C 0x804ae2d0bc20106caf301a3f711a0c308808037280006192e5d07500023 [Z a1768,Z a1771]
private def a1773 := C 0x13320e018d0206cfa901a4a611aca03ffffe01ae4314002801a901c907660020 []
private def a1774 := C 0xc410201a70106d09f01a4bc11aef406b1c4803b28001419430280075b0021 []
private def a1775 := C 0x56412029b0606cfa301a4a411ac8901ccb22e14060400283a07460024 [Z a1773]
private def a1776 := C 0x1a306914a10b20406caf001a3f711a0b8678019140604002806360026 [Z a1772,Z a1775,Z a1774]
private def a1777 := C 0x3a2d0401821b06d28901a4c111b3d04bc3c26d2e0427293a01c307620020 []
private def a1778 := C 0x1b30007d4b06d1d901a4c111b2d34bc3c26d2e28040027293a01ae09720020 []
private def a1779 := C 0x4b25005f7006d1b401a4c111b1f44bc3c26d2e280400272901a908640020 []
private def a1780 := C 0x3b550001d1019006d2fa01a4da11b6812080807d2e2804002701a907580020 []
private def a1781 := C 0x101bc0403f57106d1b301a4c111b1eb2080803a29270004282e6d085f0021 [Z a1779,Z a1778,Z a1777]
private def a1782 := C 0x22d2a710206d48801a4da11b8e02080803a2927000428018807530021 []
private def a1783 := C 0x93e0001a44706d5bf01a5a311bcca0fffd080029a01ae2804273b028002a7080188001c []
private def a1784 := C 0x3301850402db5006d5b601a5a311bcaa05f9b08001ae280427293b018f02800878001e [Z a1783]
private def a1785 := C 0x6a510001d501bb06d78e01a5ac11c0da0294e1c801d4281904272901ca02800878001c []
private def a1786 := C 0x4d019c0503960e06d6e001a5a711bfe03ffffe01ae29270419286d01b70871001f [Z a1785]
private def a1787 := C 0x181470301b50206d4be01a5a011b9ed25ff8e6d28190400273b7d08620020 []
private def a1788 := C 0x5229006b7b06d58b01a5a311bbb525ff8e6d28040027293b018708640020 []
private def a1789 := C 0x3903d30c09be0306d4bd01a5a011b9e6128ce83b2927000419286d085d0021 [Z a1787,Z a1788,Z a1784,Z a1786]
private def a1790 := C 0x4038a5f07fd7206d1b201a4c111b1e47ffe2e28040027293a074e0022 [Z a1781,Z a1780,Z a1782]
private def a1791 := C 0x507b171138a7506d1af01a4c111b1db4080270004161928063c0025 [Z a1790,Z a1789]
private def a1792 := M 0x3f4db6118801cae83105ed850190fd0faae11090121006030100062e0128 [Z a1730,Z a1715,Z a1714,Z a1717,Z a1725,Z a1731,Z a1728] [P a1729,P a1732]
private def a1793 := C 0x3104841c0ac40805e9810190e10fa09d1090111004030100062c0028 [Z a1571]
private def a1794 := C 0x610b301f22ae93f06babb01a28510f5c91090131006040301062f0028 [Z a1764,Z a1763]
private def a1795 := C 0x2f07e07313fc7806d1ac01a4c111b1d21090161004030100062d0028 [Z a1791]
private def a1796 := C 0x1b1460701c10306dab501a5ca11c99753d0a001ad6d13120602273a01ae09740020 []
private def a1797 := C 0x4470001c04b06d9ed01a5ca11c7d338f880018827020612136d01a908650021 []
private def a1798 := C 0x44530001c4019706db9501a5d111cb9338f88001883a27020612136d01ae09730021 []
private def a1799 := C 0x9330001843c06dbf001a5d111ccec3ffffe01bd01a92706122e6d01ae01c609018b001f []
private def a1800 := C 0x5a05b0501e93d06dbef01a5d111cce93ffffe01ae6d2e1312062701a901bd0901810020 [Z a1799]
private def a1801 := C 0x4c801b50503c53f06dbed01a5d111cce22f80806d2e131206022701a908600022 [Z a1800]
private def a1802 := C 0x4c2900717506d9c301a5ca11c6dd2f80806d2e1306273a74075d0022 []
private def a1803 := C 0x3ef3d00019704ac06ddbe01a5d611d0e71ebde03a2706132e74064c0023 []
private def a1804 := C 0x388590001d903e106de8901a5d611d29d7ffe1913120602273b07480024 []
private def a1805 := C 0x28b4b0001bf02d606df9401a5d611d4fc2080806d2e27121f2901a907620020 []
private def a1806 := C 0x1d0300076028006dfea01a5d611d6d51bf3803a1f12272e7d06510021 []
private def a1807 := C 0x73480001c101bb06e0af01a5d611d7fe1bf3806d2719121f3b7d07600020 []
private def a1808 := C 0x59029a0005d402f306def701a5d611d4a62b80191612011f05330026 [Z a1805,Z a1806,Z a1807]
private def a1809 := C 0x38205ad0e0dc00106d9bb01a5c811c6c20fa0131206030201062e0028 [Z a1802,Z a1797,Z a1796,Z a1798,Z a1801,Z a1803,Z a1804]
private def a1810 := M 0x208e101ce17aa2b58d20ec301e8a30bf40c0604020100062a0129 [Z a196,Z a197,Z a185,Z a195] []
private def a1811 := C 0x2b4dd10cf701caf8040b8101cc1dab0bf40b060403020100072e0029 [Z a67,Z a65,Z a66,Z a179]
private def a1812 := M 0x204f2bc7ebe0ce9f6026bfc10f5029ad50bf40e0604030201062c0129 [Z a923,Z a947,Z a1543,Z a1541] [P a1539,P a1542,P a1540]
private def a1813 := M 0x1870a314e802a5f00105e9800190cc0fa0950bf4100604030100062b0129 [Z a1793,Z a1794,Z a1776,Z a1795] [P a1792]
private def a1814 := C 0x20ac9641b880261b3109101ffcd0bf40d060403010006290029 [Z a207,Z a205,Z a206,Z a217]
private def a1815 := C 0x10ac801991bca0205deb8018fb30f84cb0bf40f060302010006280029 [Z a1564,Z a1563]
private def a1816 := C 0x4f2e027e0406e28e01a5d811dcce1ec0804a230203376d06480024 []
private def a1817 := C 0x276a0202961806e1fa01a5d811dc9b0280f8230203213705340026 [Z a1816]
private def a1818 := C 0x41b004e1f06e48c01a5f711e28e0280f48001ca2f033701c901e006600021 []
private def a1819 := C 0x14b0a01d12106e48a01a5f711e2830197a2c401c9370203072f01ca07580022 [Z a1818]
private def a1820 := C 0x532027e0106e4d501a68111e3d40197a2c401c93702030701ae01cb075e0022 []
private def a1821 := C 0x1d01b62303d92206e48901a5f711e1fc409d8001ae2f0703023701c907570023 [Z a1819,Z a1820]
private def a1822 := C 0x201fa4005890106e3e401a5ef11e19c3fff80372e0203072f01ae07500024 [Z a1821]
private def a1823 := C 0x1330201863306e3b101a5ed11e0963fff80372e02072f01aa064a0024 []
private def a1824 := C 0x12302602106e2ea01a5da11decc3fff80370203072f018806420024 []
private def a1825 := C 0x36590001e6018f06e5ec01a6db11e6d40481e7e001ae793b04076d01e907690020 []
private def a1826 := C 0x1d3d00019c5a06e79501a6df11ea970481e7e001ca018a0703023b018302800871001f []
private def a1827 := C 0x1d72f0078028606e89101a6e211ecd403e8808001e06d033b018301ae01e90776001f []
private def a1828 := C 0x2877e0302ca5d06e79201a6df11ea8601ffffe001833b0203076d018a01ca086c0020 [Z a1826]
private def a1829 := C 0x19a6d000293028706e89001a6e211ecd001ffffe001ae01833b036d018a01e007730020 [Z a1827]
private def a1830 := C 0x2b470001b57206e9a501a6e211efc020808001833b022f6d018e06580022 []
private def a1831 := C 0x7202ab0705fb0106e6fa01a6db11e9c520808001833b0203076d018a07580022 [Z a1828,Z a1829]
private def a1832 := C 0x5360001923b06ead301a6e811f2f9208080018a3b03076d019106530022 []
private def a1833 := C 0x2af730502b57106ea9d01a6e811f1e71ec0806d070403023b018a074d0023 [Z a1832]
private def a1834 := C 0x201931603800206e5e601a6c511e6c11ec0806d2f07043b79064e0023 [Z a1825]
private def a1835 := C 0x3a5a0001de019406ecab01a6ed11f7a91087a06d2e032f58018306550022 []
private def a1836 := C 0x1c53f0001a2028406ebbb01a6ed11f582088080452e042f4905410024 []
private def a1837 := C 0x28505d6280ecc0406e5e401a6c511e6b201f4802f070403023b06370025 [Z a1834,Z a1831,Z a1830,Z a1833]
private def a1838 := C 0x2301e20004be028506ebba01a6ed11f4fe01f4802f04032e4505380025 [Z a1836,Z a1835]
private def a1839 := C 0x220ab501931b812306e2e801a5da11debd01dde42e020304072f06360026 [Z a1824,Z a1823,Z a1822,Z a1837,Z a1838]
private def a1840 := C 0x1c73f05019d0906edb601a6ed11fa8101dde42e0203072137063c0026 []
private def a1841 := C 0x24019d0403a22006e1ca01a5d611db9667802104030223052d0027 [Z a1817]
private def a1842 := C 0x24330001815706eee501a6f211fdca01bbfbcc6d3b0204323c01aa01ca08700020 []
private def a1843 := C 0x215f0001f9018006eebc01a6f211fcd82f80806d3b0204323c01aa075c0022 [Z a1842]
private def a1844 := C 0x6a01a90403b701a406ee9801a6f211fbf812f4c03c320403023b6d074f0023 [Z a1843]
private def a1845 := C 0x2c2b006d5706efd401a6f611ffda0180c02e0409233505380026 []
private def a1846 := C 0x802980405d401b106ee8b01a6f211fbcf4080020304092305290028 [Z a1844,Z a1845]
private def a1847 := C 0x1b10cc2019c20be2106e1c901a5d611db914080020304072105280028 [Z a1841,Z a1839,Z a1840]
private def a1848 := C 0x524b0c01c12206f19b01a78b1283ea7ffe2e0a0704273a06400025 []
private def a1849 := C 0x39019d0c03955b06f0e201a78b1282d12b800104070a1905290028 [Z a1848]
private def a1850 := C 0x5f2511670406f3e601a7b5128b8408d386a0028927040301e80291065e0021 []
private def a1851 := C 0x15701102a10506f3e501a7b5128afd04bfc8e001e82303040b270289075c0022 [Z a1850]
private def a1852 := C 0xc01af1403c53406f3af01a7b21289ec02f7c08027100b04032301e8074f0023 [Z a1851]
private def a1853 := C 0x34380401960106f2f701a7ae1288d602f7c08001c9271004032301da075a0023 []
private def a1854 := C 0x402ac1d06993406f2c401a7ae1287c35fe0802303040b102701c9074e0024 [Z a1853,Z a1852]
private def a1855 := C 0x59351201800806f59c01a7d1128edb03e8808002803203106601ae0284076f0020 []
private def a1856 := C 0x1601841202c61406f59001a7d1128eb30cf08032030410276606430024 [Z a1855]
private def a1857 := C 0x32602680d06f69d01a7e312918e01f48027100b03233706410025 []
private def a1858 := C 0x533d08019f0b06f6f401a88c129388208080662804030123018807500023 []
private def a1859 := C 0xb2702681606f6cd01a88a1292a020808066280301232e018307560023 []
private def a1860 := C 0x3f3f0601ab0106f88301a89412969b1ffffc8001c97301040b6d01aa02d7087a0020 []
private def a1861 := C 0x190481301be0a06f8f701a89a1298ca01ffffe001aa6d280b04012e01d108690021 []
private def a1862 := C 0x3b510001c6018c06f9c301a8ad129a9401ffffe001aa6d2804012e7301da08720021 []
private def a1863 := C 0x13d0d01a00106fbdc01a8c112a08f1ffffc8001c973010304286d02b602dc090189001e []
private def a1864 := C 0x27f2302d92506fbb601a8b3129f9d19ade7a802b66d280403017301c902c2090188001f [Z a1863]
private def a1865 := C 0x303b02019f0e06faf001a8b1129de217bbc08001c973010b286d01ae02a9087e0020 []
private def a1866 := C 0x463c0401993606fce801a8da12a2f117bbc08001c973010304286d01ae02c20901830020 []
private def a1867 := C 0x102600673606fa9901a8ad129bf517bbc08001c97301040b286d01ae02920901840020 []
private def a1868 := C 0x4901aa2703c23006fbab01a8b3129f8117bbc08001c9730103040b286d02b609780020 [Z a1864]
private def a1869 := C 0x95b0201e71206fdee01a8e212a5e001fc9fd0802804012e7301ca03860398080186001d []
private def a1870 := C 0xd410001b84e06ffb301a8f612a9e719ade7a802a96d28012e7301ca02c2080188001f []
private def a1871 := C 0x401a80a03b93f06fdab01a8de12a4a417bbc08001ca732e01040b286d0292097e0020 [Z a1869]
private def a1872 := C 0x235b0001e67e0780bf01a98d12acdb17bbc08001ca732e010304286d02c2097d0020 []
private def a1873 := C 0x153c0801a51206fee101a8ea12a88317bbc08001ca732e0103286d029f08750020 []
private def a1874 := C 0x7e2715610107809801a8f812abfa17bbc08001ca732e01030b6d02bd08720020 []
private def a1875 := C 0x1660202974f06ffb201a8f612a9e317bbc08001ca732e010b286d02a908780020 [Z a1870]
private def a1876 := C 0xe4d1b01cc010781bf01a98f12afb933bffeb201ae280b0403012e01d102cc0977001f []
private def a1877 := C 0x3c2708730307829701a9aa12b1a333bffeb2028001ae0b0403012e01d102d7090181001f []
private def a1878 := C 0x373402018f0807839001a9b412b3f70fa08080028e6d280b030101d102b60877001f []
private def a1879 := C 0x11292572100783eb01a9b612b5f017bbc08002b401d12e01040b286d02b6090186001e []
private def a1880 := C 0x428026f080784ef01aa9212b8cf1ffffc8002c202926d04012e01d102b602d70901a2001d []
private def a1881 := C 0x15690602962b0784cc01aa9212b7f215bfd58002926d280b04012e01d102b6090185001f [Z a1880]
private def a1882 := C 0x2b625c0287110783ea01a9b612b5eb15bfd58001ae6d280b04012e01d102b4090181001f [Z a1879]
private def a1883 := C 0x193d0201a8380782c201a9b212b29e0bfc808001d12e0304286d01ae028108770020 []
private def a1884 := C 0x38019a2503b4150781a801a98d12aeea0bfc808001d12e0103040b2801ae028009740020 [Z a1876,Z a1877]
private def a1885 := C 0x215b0201f4190782ff01a9b412b3c60bfc808001d101030b286d01ae028e08720020 [Z a1878]
private def a1886 := C 0x7601f3730586210783da01a9b612b5ba0bfc808001d12e01040b286d01ae02920901800020 [Z a1882,Z a1881]
private def a1887 := C 0x22500201c40c0786b701aaa912bcd107ffffe001d2732e010b6d01ae0292087e0020 []
private def a1888 := C 0x2937000197600787af01aab512bf9617bbc080732e01042801ae028002c1087b001e []
private def a1889 := C 0x12720a02c31e07878b01aaab12be9e05da8bf801d9732e01042801ae028008770020 [Z a1888]
private def a1890 := C 0x26460401a91c07898e01aaf812c48217f7ffe0029201da732e01042801ae02cc090191001e []
private def a1891 := C 0x253d1301a2290788c801aae512c2c817f7ffe0029201da732e010428028002b6090193001e []
private def a1892 := C 0x352b0001816007889101aae512c1980ffffdf8028001ae2803017301da028e080180001f []
private def a1893 := C 0x1101ad1703c2350788bc01aae512c2990ffffdf8028001ae2804012e7301da029209018e001f [Z a1891,Z a1890]
private def a1894 := C 0x129026302078ab501ab8012c7950ffffdf80280280403012e7301da02b6090182001f []
private def a1895 := C 0x4202d62506fa6107889001aae512c19005cbd6e001da732e0103042801ae0280097d0020 [Z a1892,Z a1893,Z a1894]
private def a1896 := C 0x4003923108b03706fa9801a8ad129be80281aa8001ae6d280b0403017301c909730021 [Z a1867,Z a1865,Z a1868,Z a1866]
private def a1897 := C 0x7c039e4408a60107888f01aac912c18b0281aa8001ae6d280403012e7301da09780021 [Z a1895]
private def a1898 := C 0x3504e7019c0cfe160781a701a98d12aede0281aa8001ae6d280b0403012e01d1096f0021 [Z a1884,Z a1883,Z a1885,Z a1886]
private def a1899 := C 0x1603fd2f0ac64006fdaa01a8de12a4980281aa806d280b0403012e7301ca096d0021 [Z a1871,Z a1873,Z a1875,Z a1874,Z a1872]
private def a1900 := C 0xc3900019545078be401ab8d12cad203e8808001d12e030b2801b2028007680020 []
private def a1901 := C 0x124f0001ca61078dc001aba312cfa00fa0808001ec0104286d01c901da0292080181001e []
private def a1902 := C 0x3231007763078ec901abcf12d2870ffffdf8028001e82804030101ec02c2087a001d []
private def a1903 := C 0x2b580001e50183078ea901abcf12d1a904e8b28001ec0103040b2801e80280086a001e [Z a1902]
private def a1904 := C 0x1883903019d14078ce001aba012cd9b01ffffe001d10104286d01c901d907690020 []
private def a1905 := C 0x143913019802078ca701ab8d12cc8301ffffe001d101030b6d01c901d207640020 []
private def a1906 := C 0x3019c2c038f02078ea701abb712d1a101ffffe001d10103040b286d01e808640020 [Z a1903]
private def a1907 := C 0x55490001b4019e078fd001abf712d4d07ffdfe01c96d0b03017301d207610021 []
private def a1908 := C 0x7211a002e02de83806fa9701a8ad129be04bc3c2732e0103040b286d01ae096c0022 [Z a1896,Z a1899,Z a1898,Z a1887,Z a1889,Z a1897]
private def a1909 := C 0x3802981905e00506f7ff01a8941296804bc3c2732e01040b286d01aa08660022 [Z a1860,Z a1861,Z a1862]
private def a1910 := C 0x4f03fa6a0a9b04078ca501ab8d12cbf74bc3c2730103040b286d01c908600022 [Z a1905,Z a1904,Z a1901,Z a1906,Z a1907]
private def a1911 := C 0x46e0002af72078bb701ab8d12c9c84bc3c2732e030b286d01b207600022 [Z a1900]
private def a1912 := C 0x7480001b04f07909f01abf712d6924bc3c22e0103040b286d01d1085c0022 []
private def a1913 := C 0x23f0a01a5300790f501abfb12d7f101ffffe001886d28030123018301da08700021 []
private def a1914 := C 0x142000533407928201ac8d12daea22ccfda801ca28030123018301c901da02cc09018e001d []
private def a1915 := C 0x5e33007d01910793e401ac9612dfb91bd6bad2029201e8018323010b2801ca02cc090194001c []
private def a1916 := C 0x1b84d0001c302850792f001ac9612dd8c0fa08080028001ca280301018301e80291080182001d []
private def a1917 := C 0x5c5c0001eb01b80793bd01ac9612decf0fa08080028001ca280b0123018301e80292090191001d [Z a1915]
private def a1918 := C 0x2e01d80004ab02860792ef01ac9612dd8503e8808001e801832301030b2801ca0280090180001e [Z a1916,Z a1917]
private def a1919 := C 0x16f0202a73a0791fc01ac8d12dace01ffffe001ca6d28030123018301c901da090186001f [Z a1914]
private def a1920 := C 0x18303840e07f1010791f301ac8b12dab3018ff29801c901832301030b286d01ca097a0020 [Z a1919,Z a1918]
private def a1921 := C 0x5a03af0e08e1030791f101ac8b12daaa3fff8001832e2301030b286d01ae09720022 [Z a1920]
private def a1922 := C 0xa491b01bd020795fb01ac9b12e4f94bc3c201aa6d280b040123018801ae09790021 []
private def a1923 := C 0x2f3000795f0797d801acdb12e9e109b8b8a001da230104286d01ad01ca029209018b001e []
private def a1924 := C 0x20351f01970507978301acb812e7ed0281aa8001ca01ad6d0b03012301d2086f001f []
private def a1925 := C 0x1b2a006a450798e401acdf12ecba01ffffe001ad6d0b03012301ae01ed086f001f []
private def a1926 := C 0x6390201a0050796c901acb612e6c6018ff29801ae23030b286d01ad01b208740020 []
private def a1927 := C 0x101b42303de0607978201acb812e7e6018ff298230103040b286d01ad01ca096e0020 [Z a1924,Z a1923]
private def a1928 := C 0x180520301d30d07999c01acdf12edc322cd800188230103040b286d01ae096c0022 []
private def a1929 := C 0xd02d5290787070796c701acb612e6bc22cd80230103040b286d01ad085a0022 [Z a1926,Z a1927,Z a1925]
private def a1930 := C 0x272a006f510795a901ac9912e3a622cd80018823040b286d019707600022 []
private def a1931 := C 0x463800019a7e0799f001ace212ef9b208080018b2e2304286d01aa07650022 []
private def a1932 := C 0x5804b6220bc2020790ec01abf712d7cd2080806d280b0301232e0183085f0023 [Z a1913,Z a1921]
private def a1933 := C 0x2199803e342cd3006f7d401a8941295802080806d280b0403012e7308590023 [Z a1909,Z a1908,Z a1911,Z a1910,Z a1912]
private def a1934 := C 0x7f04cd490c89580795a201ac9912e38f2080806d280b04030123018808590023 [Z a1930,Z a1922,Z a1929,Z a1928]
private def a1935 := C 0x6491601c001079ba701acf012f38b4bbdf8018873280b0301018301ae086b0021 []
private def a1936 := C 0x151c044f01079af301ace812f1f54bbdf8018873280b01018301aa07650021 []
private def a1937 := C 0x695a0a01e302079cfa01ad9412f7b320808001832e01030b287301ae08660022 []
private def a1938 := C 0x24b0601c307079caf01ad8e12f5f020808001832e010b287301aa07600022 []
private def a1939 := C 0x2e019628039501079af201ace612f1ee208080018301030b2873018807580022 [Z a1936,Z a1935]
private def a1940 := C 0x5b470301c908079eb501ad9e12fba15fe08001aa73280b040101ad01ca086f001f []
private def a1941 := C 0x1c3c0201942c079fab01ada112fdde4bbdf801aa73280b0401018801ae086d0021 []
private def a1942 := C 0x1e9490301c73607a08301ada512ffbd4bc3c201ca01ad280b04030101d10865001f []
private def a1943 := C 0x1b701930502fd18079feb01ada312fefb22cd800103040b287301ad074e0022 [Z a1942]
private def a1944 := C 0xb3600019141079dfc01ad9e12fa8322cd800188040b2873019706540022 []
private def a1945 := C 0x1801b90503e70b079eb201ad9e12fb9422cd80018801040b287301aa075a0022 [Z a1940,Z a1941]
private def a1946 := C 0x19d03c40a09a069079dd401ad9e12f99620808073280b0403010188074d0023 [Z a1944,Z a1945,Z a1943]
private def a1947 := C 0x6902e33807ab02079af101ace612f1eb20808073280b03012e018307530023 [Z a1939,Z a1938,Z a1937]
private def a1948 := C 0x4207834212ac03079af001ace612f1e4108ad02e0103040b287307480024 [Z a1947,Z a1946]
private def a1949 := C 0x3239d04d25ceb3106f7d301a8941294f9108ad02e230103040b286d08540024 [Z a1933,Z a1932,Z a1934,Z a1931]
private def a1950 := C 0x31018d1a02f30206f6c601a7fa129286108ad02e230103042866074b0024 [Z a1859,Z a1858]
private def a1951 := C 0x293e00019c6707a2ba01adaa1385c80a9fb83f280b23376d06510023 []
private def a1952 := C 0x152bdb05c373820106f6c501a7e51291fc01a3f8280b040301232e07430025 [Z a1950,Z a1949,Z a1948]
private def a1953 := C 0x44e0201c11d07a3ad01adbb13888403e8808001883201030b370289075a0022 []
private def a1954 := C 0x183900018d5107a4ba01adda138af115bfd580028901aa32010b2e3702b6087a0020 []
private def a1955 := C 0x19c461201bd2707a5f401ade2138ee30bfc8080029201ca32013701c9028902c2080191001e []
private def a1956 := C 0x112c007a3d07a59c01adde138cf203e8808001ca32030b1001c9028507660020 []
private def a1957 := C 0x19801a51803c50207a59901addc138ce30281aa8001c937100b03013201ca08630021 [Z a1956,Z a1955]
private def a1958 := C 0x103800019a4807a78e01adf41391f60281aa8001c9371003013201ae01da086e0021 []
private def a1959 := C 0x5f2c0077018b07a6cb01adf41390c80281aa8001c937100b0101ae01d007630021 []
private def a1960 := C 0x102bf1a06dd0307a59801addc138cdc5fe08001ae3201030b103701c908620022 [Z a1957,Z a1959,Z a1958]
private def a1961 := C 0x401871d02db0207a49001adbf1389fa3fff80372e100b013201aa07550023 [Z a1954]
private def a1962 := C 0x4a02f03507d70407a59701addc138cd53fff80372e100b03013201ae085b0023 [Z a1960]
private def a1963 := C 0x1d580801de1907a8b801ae911395b4108ad03b100403013266074a0023 []
private def a1964 := C 0x1927006b4007a89101ae911394c9108ad03b0b0401326206430023 []
private def a1965 := C 0x57570001da01ae07a9c701aec813989805cbe632040b102e3f06440024 []
private def a1966 := C 0x4104f0670cf60107a3a001adaa1387cb05cbe63201030b102e3707480024 [Z a1953,Z a1961,Z a1962]
private def a1967 := C 0x7570201d94b07aaaa01aec8139a902080806d3b100b0137497308670021 []
private def a1968 := C 0x520784019e12b80207a39f01adaa1387c47ffe2e100b0403013207410025 [Z a1966,Z a1964,Z a1963,Z a1965]
private def a1969 := C 0x2048c4c0ae10206f2b801a7991287974bbe2303040b1027063a0026 [Z a1854,Z a1856,Z a1857]
private def a1970 := C 0x32cda05c575c90206f6c401a7e51291f84bbe230103040b2806360026 [Z a1952,Z a1951]
private def a1971 := C 0x112204580807ac8601af81139efe1ffffc8001ae2804272e6d01da02ba080180001f []
private def a1972 := C 0x19630e02810f07abff01af81139ee00debcca001da6d2e27042801ae0299087f0020 [Z a1971]
private def a1973 := C 0x1f3802019c3307abb701aeff139d8b0395dec801ae490b07272e6d01d208730021 []
private def a1974 := C 0x201e61604e90107abb601aefd139d844bc3c26d2e2704070b284901ae09720022 [Z a1973,Z a1972]
private def a1975 := C 0x602b51e06b10107abb501aefb139cfd20808049280b0704272e6d085f0023 [Z a1974]
private def a1976 := C 0x2a02ed2207cf1007aba601aefb139cc20880802e2704070b2849074e0024 [Z a1975]
private def a1977 := C 0x12d00018d2e06f28a01a7971286864080100b0704011906330027 []
private def a1978 := C 0xc1502430d07b0a901afb013aa9066f08001ae6d030b122732018801bd097e0020 []
private def a1979 := C 0x19f640702970e07b0a801afb013aa895fe08001883227120b03026d01ae09700021 [Z a1978]
private def a1980 := C 0xb3c0801a42e07afc901afa413a7fe5fe08001883227120b026d01aa086a0021 []
private def a1981 := C 0x4d2d00747a07b1b101afb713acff66f08001bd01aa3227120b6d01ae01c909018d001f []
private def a1982 := C 0x6d390301920d07b29e01afb713afa609b7cee98601da01c93227026d01ca01dd03bc0901a3001b []
private def a1983 := C 0x3701870302e22507b28601afb713aeda66f08001c901aa3227120b026d01ca090180001f [Z a1982]
private def a1984 := C 0x2a530201d10107b3c301afba13b2be3ffffe01ae3227120b032e6d01bd09790021 []
private def a1985 := C 0x18401df1304ea2f07afc801afa413a7f62f80806d02030b1227320188085d0022 [Z a1980,Z a1979]
private def a1986 := C 0x2101fc03058f018407b1a701afb713ace02f80806d2e020b12273201aa08650022 [Z a1981,Z a1983]
private def a1987 := C 0x1501880202d12107b3a301afba13b1ef2f80806d2e02030b12273201ae096b0022 [Z a1984]
private def a1988 := C 0x5033000189018307aef401afa413a6881ec08032271203022e66074f0023 []
private def a1989 := C 0x3e350d01890e07b4b201afbc13b4ce1ec08032270b032e7406490023 []
private def a1990 := C 0xe058b180dbd5007afa701afa413a7911ec0803227120b03022e6d08580023 [Z a1985,Z a1986,Z a1987]
private def a1991 := C 0x3a2b02751407b5e201afdd13b88609b7e049230212273b6607580022 []
private def a1992 := C 0x1c06b23710ef018407aef301afa413a68001f4802e02030b12273207470024 [Z a1988,Z a1990,Z a1989]
private def a1993 := C 0x163b0201911c07b5a501afdb13b6ef01f4802e230b12273506480024 []
private def a1994 := C 0x1607df3d14a8018707aef001afa413a5f62b80120b0302012306320027 [Z a1992,Z a1993,Z a1991]
private def a1995 := C 0x3470001c24a07b7ef01b09d13bdf601ffffe001836d1901021e2e01ae01ec097c001e []
private def a1996 := C 0x204b1a01d33707b6e601afe513bafa7ea88001ae731e0201196d018301c9097f001f []
private def a1997 := C 0x4d3b1e019f2007b7b101afff13bccd7ea880732e1e0201196d018301ca0979001f []
private def a1998 := C 0x463300018c7907b8fa01b0b813c0f125e9808001870102041e73018802cc086e001e []
private def a1999 := C 0x42500001d7019207bacd01b0c513c5ab19e0808001c901870102041e7301ca02cc090184001c []
private def a2000 := C 0x222000564207bb9d01b0c513c78219e08080028001c9018701047301ca02cf080189001c []
private def a2001 := C 0x773d03019f2b07bc8a01b0cb13c9a933bffeb201ec01c901870102041e01ae02e8090188001c []
private def a2002 := C 0x6901870902e71107bbce01b0c513c8800199f99801c901876d0102041e01ae01d1097e001e [Z a2001]
private def a2003 := C 0x1101a30703b90107baab01b0be13c4c70199f99801c901876d0102041e7301ca097c001e [Z a1999,Z a2000]
private def a2004 := C 0x3d350001827207bdfc01b0e213ceb665b79b9e02da0402016d01ca01ec02fb080183001b []
private def a2005 := C 0x36370201960107beed01b0e213d0e665b79b9e02de2e1e02016d01ca01ec02fb090195001b []
private def a2006 := C 0x5d2c03750407bfd601b0e413d38065b79b9e02e81e0401018701ca01ec02f208018a001b []
private def a2007 := C 0x154a1201cb2207bd9c01b0ce13ccab3cfbfc8001ec01ca01876d01022e02d1080180001c []
private def a2008 := C 0x22700202bb2607bec801b0e213cff03cfbfc8001ec01ca01876d01021e2e02de09018c001c [Z a2005]
private def a2009 := C 0x32750302b22207bfb801b0e413d2ab3cfbfc8001ec01ca01870102041e2e02e8090182001c [Z a2006]
private def a2010 := C 0x265d0201ed1007bdeb01b0e013ce833cfbfc8001ec01ca01876d01020402da087a001c [Z a2004]
private def a2011 := C 0x2103c01909b34007bcfe01b0ce13cbd1039bf9c82e1e0402016d018701ca01ec0979001d [Z a2007,Z a2010,Z a2008,Z a2009]
private def a2012 := C 0x1c04851b0ae24207bcfc01b0ce13cbc97ea880732e1e0402016d018701ca0975001f [Z a2011]
private def a2013 := C 0x23a06019b0307b9f001b0b813c3a77ea88001ae732e1e04016d018701bd090182001f []
private def a2014 := C 0x107b43113e00b07b9e801b0b813c38c3fff8001876d0102041e2e7301ae09740020 [Z a2013,Z a2003,Z a2002,Z a2012]
private def a2015 := C 0x1e6a0502a00107b8eb01b0b313c0bc3fff8001876d0102041e73018808660020 [Z a1998]
private def a2016 := C 0x44422e01ab2207c1ec01b0ef13d8c37ea88001ad731e040201196d01ae0973001f []
private def a2017 := C 0x54e0201cf0a07c2e801b19d13db877ea88001ae731e0401196d018801bd090180001f []
private def a2018 := C 0x26018d3502f21607c2dc01b19d13dae54bbdf801886d190102041e7301ae09720020 [Z a2017]
private def a2019 := C 0x16712e02a72307c1eb01b0ef13d8be4bbdf86d190102041e7301ad08600020 [Z a2016]
private def a2020 := C 0x1a94a0301bd0807c48701b1d213dea12f8080732e1e01196d019107600021 []
private def a2021 := C 0x5f4a0001b901a907c4d101b1d513dfde2f8080732e1e04016d0199075c0021 []
private def a2022 := C 0x802c06506c81b07c1c701b0ed13d7d92f8080731e040201196d0188085f0021 [Z a2019,Z a2018]
private def a2023 := C 0xb540001d25f07c59b01b1d513e1972f8080732e1e040201196d01ae096d0021 []
private def a2024 := C 0x202915205e70c07b6d901afe113bace2f8080732e1e0201196d018308650021 [Z a1996,Z a1997,Z a1995]
private def a2025 := C 0x7480601be0707c5f301b1d513e2f320808001832e1e0201236d018708670021 []
private def a2026 := C 0x80f9a01f428aa0d07b6d801afe113bac62080806d190102041e2e73085a0022 [Z a2024,Z a2015,Z a2014,Z a2022,Z a2020,Z a2021,Z a2023]
private def a2027 := C 0x5c470701b50d07c78601b1dd13e5e216b1c4731901021e2e018307540022 []
private def a2028 := C 0xe10ae01fc2b9e0e07b6d701afe113babf0fffe02e1e04020119236d08550023 [Z a2026,Z a2025]
private def a2029 := C 0xe11c502832e970f07b6d601afe113bab779f823190102041e2e07440024 [Z a2028,Z a2027]
private def a2030 := C 0x1a30047e0e07c8b601b1e813e9a12f80802a07040227018706410023 []
private def a2031 := C 0x1b510201d00407c98701b1f713eaf079f827190204071e2e07460024 []
private def a2032 := C 0x1321301821107cb8201b2a013f0983ffffe01ae07040201193b01c0085b0021 []
private def a2033 := C 0xf6d2f02970107caca01b29e13ef892f80803b2a190102040701ae08540022 [Z a2032]
private def a2034 := C 0x152302610d07c9f501b29613ed9b2f80803b2a190102070183074c0022 []
private def a2035 := C 0x45470401b83f07ccbd01b2d513f49605fd908001ca01a32e0401192a02800870001d []
private def a2036 := C 0xe2c02760507cdc401b2d913f6ec3ffffe01ae582e0401196d01c0086e001f []
private def a2037 := C 0x29019a0803990b07cc8601b2d113f2f92fe9806d2a1901042e01a307570020 [Z a2035]
private def a2038 := C 0xb23005b2e07cbe301b2d113f29e2fe9806d2a19010458018807590020 []
private def a2039 := C 0x302b90e06bc0407cbc201b2cd13f1be208080582e0401192a6d07540021 [Z a2038,Z a2037,Z a2036]
private def a2040 := C 0x83a1301960307cdfb01b2db13f7fa208080582e01192a0183064e0021 []
private def a2041 := C 0x2503c92309a40507cbc101b2cd13f1b70cf0802a1901042e5806430022 [Z a2039,Z a2040]
private def a2042 := C 0x601cc5004a10107c9f401b1fd13ed9301dde407040201192a3b07410023 [Z a2034,Z a2033]
private def a2043 := C 0x2c8490301c50907cfdc01b2f213fcb922cd806d040119415801ae075c001f []
private def a2044 := C 0x2327026a1407cf9b01b2f013fb8501dde436070402013a06370023 []
private def a2045 := C 0x2b501a40503b81b07cf9401b2f013faf179f819010204073606340024 [Z a2044,Z a2043]
private def a2046 := C 0x29f06f07c12901507c9de01b1f913ecce678007040201192a06330025 [Z a2042,Z a2041,Z a2045]
private def a2047 := C 0x1501b41103d81a07c8aa01b1e813e8f667801e070402192706390025 [Z a2030,Z a2031]
private def a2048 := C 0x7f3100018001b007d1bd01b2f51481862080807f6d3727023a7301880876001e []
private def a2049 := C 0x1c350001835107d29c01b2f51482f51ebde0733a170227376d0188086f001f []
private def a2050 := C 0xf01a400039801b307d1ba01b2f51480fd0bfb803a2e23170227376d08650021 [Z a2048,Z a2049]
private def a2051 := C 0xa332601880407d39d01b2fb1485c41bdbe280028023021927375301ae02cb09018b001d []
private def a2052 := C 0x16d2c02a80107d2ec01b2f51484b816b1c45337271902233b6d08680020 [Z a2051]
private def a2053 := C 0x301d300049501d607d19701b2f514809c02fee037270217232e3a07540022 [Z a2050]
private def a2054 := C 0x1d54100019d029607d4d101b3a614899920808073532702043b6d01a9086e001e []
private def a2055 := C 0x1cd01920002ef02df07d48801b3a61487d70cf080533a270204233b6d08640020 [Z a2054]
private def a2056 := C 0x1d73400018a028b07d0e201b2f513ff8f7ffe2e170402192732074b0023 []
private def a2057 := C 0x1ac04dc310c8b028e07d0df01b2f513ff85408019010204172306360026 [Z a2056,Z a2053,Z a2052,Z a2055]
private def a2058 := C 0x114b0001be5c07d68b01b3a6148d8a07ffffe001c901ae32033601bd02840774001d []
private def a2059 := C 0x7c4b0001c401c707d6e701b3bc148ef303e8808001ca32032e3601bd0284076e001d []
private def a2060 := C 0x133f0001a45207d7dc01b3bc14919c488c9401ae32040302273601c90863001f []
private def a2061 := C 0x4c02aa1a06825f07d68801b3a6148cf93fff80362e270203043201ae085c0020 [Z a2058,Z a2059,Z a2060]
private def a2062 := C 0x6d260069019307d5d401b3a6148be93fff802e2702030432019d074e0020 []
private def a2063 := C 0x33508018e0207d8fc01b3c01494c547f8926d322a03272e3701bd086e001f []
private def a2064 := C 0x2320001833407d8ca01b3c01493c247f8926d322a0302272e3701ae0973001f []
private def a2065 := C 0x463c000198018207d9e401b3cb1496d4208080372702032a32018807540020 []
private def a2066 := C 0x3a01e80b04e43a07d8c401b3c01493a501f480322a0302272e37074f0021 [Z a2064,Z a2063,Z a2065]
private def a2067 := C 0x3a02fc1a07ed019f07d5c801b3a6148bb801f48032040302272e3607490021 [Z a2062,Z a2061]
private def a2068 := C 0xc310a01840207dba601b3cd149ada3fff80019d6d3504272e7301ae0878001d []
private def a2069 := C 0x31f005d2207db8601b3cd1499fa20808073362704356d01880765001e []
private def a2070 := C 0x2501a00e03ad3007daf801b3cd1499d017f4a06d3504272e36730760001f [Z a2069,Z a2068]
private def a2071 := C 0x383902018b3007dccb01b3dd149dfd0cf080362e27043573064f0020 []
private def a2072 := C 0x3001d41004b13107daf701b3cd1499cc0cf080362e270423356d075b0020 [Z a2070]
private def a2073 := C 0x30263a5e0107deb301b3f114a3800bdfe7e280028001ca0188372702036501d103c00a01a80018 []
private def a2074 := C 0x1b5e4201f30107de9001b3e914a29a4bbdf87365030227376d018801ca090181001b [Z a2073]
private def a2075 := C 0x1c2106690307ddb901b3df14a09f2f808001886d372702657301aa087a001c []
private def a2076 := C 0x4701d14e04b20407ddb801b3df14a09b2080807365030227376d0188086d001d [Z a2075,Z a2074]
private def a2077 := C 0x5420001a44707df8901b4ad14a4cd208080736502272e376d01aa0875001d []
private def a2078 := C 0x2de02e05307981d07dd9f01b3df149fd40b99c065230302272e376d0863001f [Z a2076,Z a2077]
private def a2079 := C 0x1df590001dc02b807e0a501b4b214a7c617f4a0796d3627377301880770001d []
private def a2080 := C 0x19701a400038e02bb07e0a201b4b214a7bd09b7e0372e27020323366d08600020 [Z a2079]
private def a2081 := C 0x728006d2f07e2ae01b4b214acee02fec3e801ca6d2704234901bf01f5087f001a []
private def a2082 := C 0x19e750302b04107e29c01b4b214acba2080806d3b2702042349019d0868001e [Z a2081]
private def a2083 := C 0x48530001ce019b07e39401b4b514aef012f4c049360402273b730757001f []
private def a2084 := C 0x4202880305aa7807e1e501b4b214aba00880803b27020423364907520020 [Z a2082,Z a2083]
private def a2085 := C 0x1f02c00306be018d07e1d001b4b214aae101f4803623040302273b07490021 [Z a2084]
private def a2086 := C 0x2602c91406d51907dacd01b3cb1498db7ffe2e2704232a3506490022 [Z a2072,Z a2071]
private def a2087 := C 0x13078656128c2607dd9601b3df149fb07ffe2e27020304233607480022 [Z a2078,Z a2080,Z a2085]
private def a2088 := C 0x17450201b52d07e4b701b4b914b1fc5fd22a0403022732063b0023 []
private def a2089 := C 0x262300594907e5b501b4d214b4ce0294e5a86d3b0332374101e70766001d []
private def a2090 := C 0x125005e2607e5d801b4d214b5a70294e5a86d3b0301324101ee075e001d []
private def a2091 := C 0x647e1c02cb0107e5b401b4bd14b4c42080804137320102033b6d085c001e [Z a2089,Z a2090]
private def a2092 := C 0x3401b41c03e50707e5ae01b4bd14b4aa01f4803732010203363b074a0020 [Z a2091]
private def a2093 := C 0x1102842005a80107e59201b4bb14b3e567802e040302012a3207410023 [Z a2092]
private def a2094 := C 0x30fcc019528b701a307d5c401b3a6148ba74080230403021e2706390025 [Z a2067,Z a2066,Z a2086,Z a2087,Z a2088]
private def a2095 := C 0x3d128701b72ee301a507d5c201b3a6148ba125e007040302011e062d0027 [Z a2094,Z a2093]
private def a2096 := C 0xc3cbd088a019f8c2f06f28901a7971285ff0fa0010304070b10062e0028 [Z a1977,Z a1969,Z a1970,Z a1968,Z a1967,Z a1976]
private def a2097 := C 0x3930fb04fc7fe81307b6d201afe113baa40fa0010203040717062c0028 [Z a2029,Z a2047,Z a2046,Z a2057,Z a2095]
private def a2098 := C 0x18b560501df0e07e7f801b4dd14bb8a18bf883227040c0d2e6d07530023 []
private def a2099 := C 0x14b0001c04c07e98d01b4e214be912080806d322e013039018307600021 []
private def a2100 := C 0x7001a70403a85907e98001b4e214bde77ffe300c04012e32063f0024 [Z a2099]
private def a2101 := C 0x5b019d05039c2507e7e101b4dd14bac44bbe230d0c042705340026 [Z a2098]
private def a2102 := C 0x1c93709019d1207eb8501b4e614c389068fdab201ca7037070c273b02800876001d []
private def a2103 := C 0x19d6909029a1807eaff01b4e614c2f7018cde37070c27303b06480023 [Z a2102]
private def a2104 := C 0x18d01a00903a93f07ead801b4e614c28c408004070c0d27052f0027 [Z a2103]
private def a2105 := C 0x353400018f6907ec9c01b4ef14c6a02f8080392702071c018806470023 []
private def a2106 := C 0x574b0701c10507ed8001b4ef14c8a86ef2806d1c0c0702273b01ae08620022 []
private def a2107 := C 0x277d0702c40707ecfe01b4ef14c89d01dde41c0c0702273b063e0024 [Z a2106]
private def a2108 := C 0xe01fb0705896c07ec9901b4ef14c69340801c0c07022705300026 [Z a2105,Z a2107]
private def a2109 := C 0x62400622a07eeea01b4f814cd8701ffffe001ae392c0410276d01c908720020 []
private def a2110 := C 0x74740702b62d07eee701b4f814ccf67ffe2e2710042c3906470023 [Z a2109]
private def a2111 := C 0x22e007a3007f09f01b4ff14d0d67ffe2e2804012c3906430023 []
private def a2112 := C 0x186f02029c5207effd01b4ff14cffe408001040c1828052f0026 [Z a2111]
private def a2113 := C 0x2972f007302c607f1ff01b58414d5a74bbdf801ae7339281a6d018301c9080183001e []
private def a2114 := C 0x28e550001d902e307f1e201b58414d4d63fff8001836d2e1a28397301ae087c001f [Z a2113]
private def a2115 := C 0x18e33007c01c107f38401b58414d7fd4bc3c201ae6d1a04283901ad01d1087a001d []
private def a2116 := C 0x1877b0002bd028207f2c301b58414d6cc4bbdf801ad733928041a6d01ae0877001e [Z a2115]
private def a2117 := C 0x3201d200048a028407f2c101b58414d6c6209e80733928041a6d018807630020 [Z a2116]
private def a2118 := C 0x302fa0007bb02fd07f1c801b58414d4827ffe2e231a04283906480023 [Z a2114,Z a2117]
private def a2119 := C 0x2d603d406099c0c07f0f801b58114d2b8678028040c1a232e06430024 [Z a2118]
private def a2120 := C 0x1e74e0001c802b507f4ed01b58714dcb80180f88001c96d37101a3201ae01e6087f001e []
private def a2121 := C 0x1b501910002f802c607f4dc01b58714dc843fff806d372e101a323901ae08710020 [Z a2120]
private def a2122 := C 0x53530301d41807f78a01b58714e2807ffe2e2b28270c043207520022 []
private def a2123 := M 0x2201a80303a63c07f6e601b58714e1a040802723100c0405360126 [Z a2122] []
private def a2124 := M 0x401f70304e86d07f6b501b58714e0a32ef823100c0401052f0127 [] [P a2123]
private def a2125 := C 0xf02ac0906884b07eec901b4f814cca72ef818100c0401052c0027 [Z a2110,Z a2112]
private def a2126 := C 0x18705a6060db60f07f0f501b58114d2af2ef81a100c0704052e0027 [Z a2119,Z a2121]
private def a2127 := C 0x19720005401b707f98301b58e14e78b01b2e7c46d390207125d018801ca086e0020 []
private def a2128 := C 0x6c560001e201c207f8f801b58e14e6e666f08001885d120702396d01ae086d0021 [Z a2127]
private def a2129 := C 0x2a380001876207f9d801b58e14e8dd2f80806d390207122e5d01ae08680022 []
private def a2130 := C 0xe01d90004b001e707f8d301b58e14e5f801dde42e1412070239063e0025 [Z a2128,Z a2129]
private def a2131 := C 0x1802ab02068401e807f8d201b58e14e5f579e002070c12142e06390026 [Z a2130]
private def a2132 := C 0x5a02bc0906b8018707ebfe01b4ef14c5c308880f0c07020105270028 [Z a2108]
private def a2133 := C 0x18704ad120bac3507e7d101b4dd14ba9708880d0c07040105280028 [Z a2101,Z a2100,Z a2104]
private def a2134 := M 0x3e02e005078f01fc07f8be01b58e14e5b20888120c07020105290128 [Z a2131] []
private def a2135 := C 0x2b54f0001ca038407fbf801b5a114eeab7ffe321901121b3b06430022 []
private def a2136 := C 0x2ab01a00e039c2b07fbb101b59314ecf14bbe231901121b2e06410024 [Z a2135]
private def a2137 := C 0x69480001b401b107fdcb01b5a114f2d27ffe2319101c273b06490022 []
private def a2138 := C 0xf2d00703c07fec001b5a114f5803fff8001846d2e283a7301ae0771001e []
private def a2139 := C 0x7a4e0901c60a07fef201b5a114f5fb20808001886d011c287301a90767001e []
private def a2140 := C 0xb560001db6107fe9b01b5a114f49d208080733a282e6d0184065e001f [Z a2138]
private def a2141 := C 0x2002810905856307fe9901b5a114f4960cf9c23a281c01232e6d07580021 [Z a2140,Z a2139]
private def a2142 := C 0x2e02d90b06e16607fe9601b5a114f48c40802319011c2805370024 [Z a2141]
private def a2143 := C 0x6601880002e001ee07fd8e01b5a114f1ac40802319101c27053b0024 [Z a2137]
private def a2144 := C 0x2eb4d2401ca010881af01b5ae14fc9902f7c0806d2e2407102701a901ca0871001e []
private def a2145 := C 0x2944f0001cf02e308828401b5d214fdf52080806d2e240710273a01ae086b0020 []
private def a2146 := C 0x1ff01f12604f3260880f701b5ac14fb802ef8100701192405300025 [Z a2144,Z a2145]
private def a2147 := C 0x1d9069f310ffd028d07fcef01b5a114f0d125e0100f070119052d0027 [Z a2143,Z a2142,Z a2146]
private def a2148 := C 0x6d450001b501b20883b501b5d21581b50fffe05d2e1210233a6d075e0021 []
private def a2149 := C 0x36550201d5190884ce01b5d21584bd208080735d1912103b6d01ae0874001f []
private def a2150 := C 0x2301910002f001b40883b301b5d21581ae7ffe2e141210233a06470023 [Z a2148]
private def a2151 := C 0x7f410301ab2c0885ad01b5d41586a64080191412072805350025 []
private def a2152 := C 0x3001e02104cb0306f0a801a6f61281af06b80a0704030105240029 [Z a1849]
private def a2153 := M 0x4a02fa0507be01be0883a901b5d215818c06b8100704030105270129 [Z a2150,Z a2149,Z a2151] []
private def a2154 := M 0x3d13cf3632b13607e7d001b4dd14ba9206b80c0704020105260129 [Z a2133,Z a2132,Z a2125,Z a2126] [P a2124,P a2134]
private def a2155 := C 0x30f8401a027854606e1a401a5d611daaa06b8090704030205240029 [Z a1847,Z a1846]
private def a2156 := C 0x3675c80dc602b4983006f28801a7971285fa06b80b0704030201062a0029 [Z a2096,Z a1994,Z a2097]
private def a2157 := C 0x2b371401870208889401b5dd158ddb1ffffc8002b6018819120801156d02d7090183001e []
private def a2158 := C 0x2901841602d4390887c901b5db158c92139892806d281501081219018802b60976001f [Z a2157]
private def a2159 := C 0x1e01cb180490550887ad01b5db158bbe66f08001881912080115286d01ae09710020 [Z a2158]
private def a2160 := C 0x1b028c1a05c43e0886ef01b5d9158a902080806d2815010812190188085e0021 [Z a2159]
private def a2161 := C 0x14440201b2190889bf01b68b1590ff2080806d280812192e019f075c0021 []
private def a2162 := C 0x19441801ab1b0888fb01b5f3158fd42080806d281508192e018c075c0021 []
private def a2163 := C 0x103cd3609b0240886c901b5d71589ae19bbf82e1912080115286d08590022 [Z a2160,Z a2162,Z a2161]
private def a2164 := C 0x1b31007b4c088bb001b6901595db408015100c01122a063b0022 []
private def a2165 := C 0x1aa04ad390b99480886a501b5d71588ce04e00804030201000626002a [Z a2163]
private def a2166 := C 0x1750002a976088b8601b6901594e604e00b04030201000627002a [Z a2164]
private def a2167 := M 0x4801a582108103aeac4706e1a301a5d611daa204e007040302010523012a [Z a2155,Z a2152,Z a2156,Z a2136,Z a2147] [P a2154,P a2153]
private def a2168 := M 0x4706d6a301a48e11bd83010b8001c81d9f04e00604030201000627012a [Z a1811,Z a1814,Z a1815,Z a1809,Z a1808] [P a1810,P a1812,P a1813]
private def a2169 := C 0x10afd01b01d8d0503181204e005040302010521002a [Z a6,Z a4,Z a5,Z a3,Z a20]
private def a2170 := M 0x7088c8601b5fb1597a50602180901c004030201000520012b [Z a2169,Z a2165,Z a2166] [P a2168,P a2167]

theorem witness : MathFleet.W114.HasWitness 43 103 1 4294967296 {19,43,47,61,103} := by
  have derived : MathFleet.W114.Derives 43 103 1 4294967296 ([19,43,47,61,103] : List ℕ).toFinset := (P a2170).proof
  have e : ([19,43,47,61,103] : List ℕ).toFinset = ({19,43,47,61,103} : Finset ℕ) := by decide
  exact e ▸ MathFleet.W114.derives_hasWitness derived
end

end MathFleet.W406.StreamSubtree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  change MathFleet.W114.HasWitness 43 103 1 4294967296 {19,43,47,61,103}
  exact MathFleet.W406.StreamSubtree.witness
