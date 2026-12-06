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
  ⟨(B (B (B (B (B (B (B (B (W 0) (W 0x49142980de928296445b410b95062a6d697a8008b72e6112c6a401b184d213682c9fd4eff7fbda10b524154448dc4dde2142989848fff39def9d2062e9f3cf37dd298a00626b10004b995058881049414520960444b16d09806deb292208bad9b68448a4feef03a9288258968802f3db9282128ac0dade740a8a960a58dbecdbde9688a508a06d2305d0a008d00b51ecdeb72d04c5025422219eeffcd214442c40b56d2980d004e6976c88044b885492a82d442010612977289fe438f97c88f9a6432482886d8948000160dbba04ccbe34b91b0a2c11089020d314df3bad1ba8dffc10a14408b60820d1a5b13b90a22210aa85b6230dd0b200ac09409a7a03c016608910bdedbe27a29defc0422829524adf777e6f9785088a202822a2b6858a448977b36d4905248a007a2351a1dadb21defb4304424388c0966fca095115bb13d4e4f3dfe4b7850a802ab04e50c9c6293fdfd84b22001aa25b202222a02c10289208b68470420a27105b33b90702ca7a97800e44263f3ff9072a014b06b7ef5414451010425b3b99eab4ef62f7a964dffffcde404804906ab750942a00a0c2061a78a97edf01b6046c405d08da9682a879dc3fdfa102a45c6f22a2db1310b4654bb8341092a0da3d412ca46c8aa26d9da8dabfeffc40c1024b44d5430102816803a19088606d42158a80c5a50b8512d240825812c412c52624098562293076)) (W 0)) (B (B (W 0) (W 0x4909aabb132d5160215ca7f28132b5ef10fb14c2e4fbfb0495b6eff387824844c0d644004b104b405b9a20421a22242c60bb132d11482c780f98ef10fb7ca0ed5484b843dc7b7ebf1f2828b6402c5113b27dfffb40212042ac0d1162ede49e88b654f781889471ebbfefe7f3218225a82db54ef7f9ee44454404d1eb6e09686c0485922850b1d00402008074dd050858524143b71bb4ba07226ab77c87924d13753a4b3401118bc97bba5d200eaa0805916cec85d8a0101df93d81088a85026bbbc09648b4b4f301b6ba407bd214b12c40406ce982f788142e41b100b1a5201281759b8622514bbb7b80c82dd5be43dc7782080d4568160a11a189221160098a25106c4b006c4b1141412c9520d6764b02a0972dbd0d5589220288c86e0b145ba240c893b67d21a06d0188880e1880a543a9444d39df44a408150b1489045b07d674f89ef8effef7211289002ce54043ac27f10ffff313f57d884c410402544eda40a234108aa448a6f3432cb010095a1a0815e97ebe1302b68522d1db13e05b2896509182a208588296766b7a8008d49c1cecdda5e7d33b0504c5b6a508041288a502b6ad89a8280d05446c4b206234bfeb52e61371bf3f114544a4986e5baa4a8962290a88962d41401b02da6d808050b44e4ec49fcf7f7bfdf726008ad0448a0828b62d45845bda1782d81201c5a2cd25cae499df96a2160aa8a2e4b68bbb)) (W 0x2244c284a51251ae27c8e5bb9ba02d64efdd0d2c25a0acf393dff7ee140491ecb6145e52006d4bd925f09628aaf785a2bc05221090e6be40805aa8b5b794b621c22ea57edf631205110a6b7b27a2d64d11b6a9a0ee1081db96887d9fa81000dbdad6cecfe77b0215094c11c5164c82a220a065dbb65441048a252836812a96105b35dd4d1340a22215046d4b43272a168025102294b48118001154a8247efe34b4a110441409d8baad277707b69e4e4114db362a8222902096000ba4306988545409b1104d77885034457713c4426cbda1826a692aa8a5f9fb99de92808d406c8188252a4510d2a6a0b4bb50733edf4b221241415edc04c036b76d229a283ac92730411114cbb605201505c1b62d741314cb462a200475a936d02d140b1021620b100bb1262028d62d549b04294211297a0389808a6da3c0e5bba52241f4424bf7f9dd294a9eee502c14cb8700620120d47f6f4d11011162893691c9bd5f031481b5bd6e9a088848a810842e2dc92468a110a1580a2241a2b48174fbd21d16800c1822022112b5b48972c7f9444002a86d491439d94ed0960924a82554f90ed1f3a13085fbfb400282e842df5ef2fbf3497e3e114540b8d72d45a5bc0d04d85203006d5b0a8890b96b6327be0792bd13110bc412223400b02dc10209965412a17c7e5b8858960e000b2c5d2af5a6969a0eb104048a02b7848adada9426652040))) (B (B (B (W 0) (W 0x144409882d1122419464a2d882a2f575a810b1a5d1dabe04906828c24c27d20147f2a1910f3f7d7efe7b427b2f002c5104408840daa4ae4b588728168a404b00b0652e04eedd865aa22a722162a12205a6008205a26882a55a432c2cdf0b402196223a9442318afd7e4ff137d100b0fcfbbd438904d1408814044bb085752216a0755b1308b14ca4a12522e3ce27d8cabee7e7f3dd04c496c80762f9ee02384b82588204c402b125d83a50a9a2226c91a2c2be8544e70791a296549b529f9fd89da81215051021aa35553b456d778af46e0a68a9d64028126d60a135106ddddbbb072a54012a0b454b7b21822016080d912251ef64bba5f0ef94f31daa484033956f7e8782725baaa040d4ba85a20a15216add9ed837cbbe1b828aa0ba244144f5b6cd84081010a102a1d2035b3e900895fa36617b2f5510d575021782f57ae0f31b6f13544522aa3a29c82d14916c22883604addd3f9f360584a02ab6a4882042820a1152515154b8b625806da14ab7a9829a9e029688dab654095a88440416229414a5f7dd932843697f03b1d00840a54d54bb816217a06da32016df42b925ba045b9d7f3f9f802a42100bd12c810869b75d288a258804c51288163744b7a9001a22ccb650844854e26e02936c32dddb40a45ba0b4a1a87a4fa81044606d88f9fdfc1e0068b32c4441babd03844ada13c50758627fdf292a3adfbbb4897a52)) (W 0)) (B (B (W 0) (W 0xb1e0b2b1b005b1b0f42520148922ed12b104012d12e0bd76a908484495b4ecba84f22edf366d1b28162201c59600c5960ad820168a28aa82f8fadf0265abb62588c0122802415b58970adad23b355c3af1fde929f5de4214512cdb525191da69a058dc21362822022299a025001b0b49e525a18ae9fb654b11d4256d6fd33655514500c4b684a8104b28aaa4225121a02e0b101411b12d91eedd2914ca96fade9735a108625d1620919735154140c496201211b5a56a9b2e41685002221322e30949ef6f812009806d81d842c277a770f23b01913c4337109188844404db52844bf0d689a0b654902f54956f221be29eb01bfe3e0189f406adfbfebe0752401209a0b6041035b65e42c1e2b678a97431c1f9144114d412d5ed42048885746b88c0d209543750da770a828876d7a56cdf075a42ae717f7f6f420500c4160b690344456ca002ba2413406c4b44515b82b214d5f01da2778258d3ee7c07587a9f6da988a0424445ef421120b60da810897009506952f6def710a9fa677ebe4b8089282212a11192289d28e989927c7e53af81184804101a0881123227885a5fdfb740225d8104296a84ecf73d547ebe4b524515144144d4b62d5b88502c054590b7ad9782c0b740d164db8158feb65d02c55250846abab740c83b80852e213ded69a80828dcb45b03c55210b450b1edad93de76630988258a82084114db5244a569)) (W 0xb10702956a8aaa86d2fe26b2fb7def5be2b3ef81405251918aa8b65404116e7e6912b0a58a2202b6ee0261bb5b096d8d7712d102b92600e802c452d9444424bb4104a5599cf86e870002a982d812b622aaa5f77a88b206604b4448584a3ec0426d2d2c51a0f73efffe7d8d0720b6445494d7e6e727583265a7cfdfcfeff94011a200b194a121448120624bb44b911014cb92882205244ad3108158a02228b6b7c4b6c9872a8828cb9602621d41b4f56e4b15d042ac8b4d932844498422b48600b6858a22b050508aa26859208dbdf5968462a1ba544440c316bcef108944b38144a8eff37bbc4941243b3d041289a25a295adc61072120720128697a8148d36d287fff1d03292a2248e02d45146d9d0f4488446902d402d5edfcfc408244adcd1fa22de6dfbf1f3f1404c5daa16c816a9f0f546c2d2170dbef876a501429aa486081ba44502412c50d6ccbbeefb849504d4f1050d5a9e07b5aca03a4fbcf4f54df28f9812214e952102b3782647e6fbb10505b224d4458a0a2a87a5b2043ee4d95b0f3dd04b514d4129a80aa76bef79e2851bef77d070a51608982506a77d0080025804424901ed6438990884488858826d18158621334f9044bc57b3fdf812dc0520e1bf2107f3f1074230145dbf77ffe7ebe5b28960a0a20c4069108a074b7b010db9dd0ba7402438a0450a4a2082ab6855828960fc436825822414b930f50)))) (B (B (B (B (W 0) (W 0x5b4fd0b6444484a08a00d4b6ad96aa28e24e55126cdd898848543b7f1f800494bf90c80f6c8b7d3e1171df7f9f2aa0ae4ba40a252a014b50176afaa6436c100dd1c99dbf09a2d842b100156980d458806e6321d0e6034451e92ec3f381edf37f1f2844506c6b8aa85a72bd342020970eb050830645288223659b0a17d6f50441db16484484a8400aa2b68d00b66c2e0d011409f2bd6d8b8020b25b8a3a5d22bf0b9188dc0da25b02c0b6a56e870814355a6c77391fa8408ad214554b448b8df7a12a90a274e6f7a14851ca6dcf3f41242a4d250a62295adbc0d24d44c9b5f1eef704150b106988162121b503457519f440446d2120e216b6f800100b6e01045b8cf79f9fcc0f0021628712055225e09e6f680b38f7e6e74f7dfdcf1f2215445210150b058422c1d26e83f20bdebd019688088a740b0b751ac27bdf3bf9f70310224429422c2c09b0456d690f2c914b8882da296a532526d87cb794888814c592decf0727051251248a142d69eec47e3fe42c95b2f729df07424080d8a24e012c91a2aa4048940920412db9779b0016daf560cf0fd4e49c9f4fb0ce3f501290b72448a4090ad512d09a04146e9328106d22b03df73f7fd8f2f30381881c08894802962d54105b1211658a70eb9d041a49948888aab4b601d040a8601a96a2046af74ed442ddf9f30bb5b84f421190a26b8aa8199c7c22028085b6d7106ea46801)) (W 0)) (B (B (W 0) (W 0xd437dd100962092d747277b75410894827108a040a8a5cb7244428c22c45cb070862f7f7fb81122a426ca5a9cc679f3f0410dbb6555454b111446f2951b1cffe1e2224a2aa20d896a58022c88d6dd9522e44a2e29ee4db5054aca93a4184ca3e10e7f7fc040034111194d068ba03d06c2aafe4efb113d1c94f84fbf3f33d1f20104b104b887460898048842245452ded6da90894d080a22245281215c012b52152545254f25da2941db0f43415c042340962a968bd1344777720df4e1090221012627a2f4d14010b244a07cdf742c09aa24275f8eef9767b132222002210d2ae5b178005022c898a880042ba6d0b15a11254802d1548b0741b729b088a6d84025596a26aa9c8e43651a27cef0660b1bb3ba9880862db125114014ba4dd9608826d0b116221028934010b690249f7402849451527dfdb14508908625b80b56da2a2b604b025024811092c9d2d0958481b20b62d1545db9a9e6f8814692d3bdf092290aad2108912f70ec402e9ee8922c0162294940e5112d4d4bd924f39eff7e753044414dd1240c0b62d502c4104d20642496f1b4a44d112c492db868844ae21600bc0b6d614112cdb5254a672bb77a0a6a174bb1365215218b7a1e8899c7cbf9f0fb11405416c8174b7b04124a0a25e52de03bd3dbf13016b880024139102022d6920f9f0d20662a1c5bb13c412b04002a2ad4b1b60096209241262ba13c442)) (W 0xf9051a0444b74444db0a08824811b934344124a29614416c0dd0b284dbd3298878e0e7e73b4124df7782a036547bbf89a0ade7b34e9b05b60450db1a4841b1854a91228188105189768a74a877a7841200e58522b6407022425054bc1dbadff70441c46e4d072288961021ed5d4ed0b629a216e7a6a82aca00096a69e8f7f950e47b20bbb8074a158ba98a50456d4bb015086c812250840642a9f9de2103b5509dfff9cf1f0a242211a010012ddbb2a40a3a541081db16a8a0625ddb058ac0062c44454d9714815b4244b5de3d3d34086229db2e1f62291245a062892a4251db52336d005290262c09b4d4f0f7bd252076abd701621b45bdf750c8fb7bbb095200154b1015f77aa85e5385830848447a015109d225a17949fb1e88ce020960095254b39dda1424026a5ba025adf79d7f0864723b7f1f2282482c5d4095f20db9ad289aef8958c2edeb3f3f3fbf77aaa24a2055111444546ddb961014292262892aaa2828a84811b5b7bda5804051104d009605967607c256d40e612b6a0f3d7f8a313fbf27198055955e52f269600da4800d686b20948abd813afb7c0a0096a8dd968068a15dc8052abd1ba26deddbddd2541444226249542c50a408b72c89aa9262da4bba145191024a112cdb16284550cbb65414455442b1a52960f90bb52d11146bd7b6d3341489289604b125285294d84b02c5420044f78d2d5ba8484598))) (B (B (B (W 0) (W 0xdfcffff79b82a25b778a2082d816a0d896ca0b4540090560299a068844131141ac01d62601811069887c2702b6780309a2506dcb3e1022292282c2030510396bc89dd87e2f50f0a1e89bfd100b1120244202d5ee7b9301529190482821dc6ee7e7efe77b0aa058172014690f10220db1104df6be8742f4fef900d150050a4bd0d69b9cef868a0882685d7a77278a8010a9ecb604118a64bbf50ed012418408fb9e7fdf215201b14482620b05a2fbf72f298858201a890604890841dbd2ee04c28430d0a0bc93145115adb71495f6de5002001ad2ad534059805aa0022402510bd0b6fcde064a2844e44e03b1c40294855affaf4d0a0b2ca6f3fb03b1d49ab47cfffefe7ba2109b4900c452990a62a308882d014ba2886a0be926aa9471df5ba04a0a4a9000625b286943105b8aa8b5214275ef40c042a4811049c402c5421122b44d514b35292ab6f7042c4422aa2da1a5a6132d35bd13b190867c7edf0410ebfb50fedd29aa66e79b00b06d218804b13490a0b1746d8271aabdef3dc5df9b9f882288441180885d880021d2a513b040883490882441422444a24822b692447aa004aa25d01209406c5b80d8d62424a9fe3e60166aa813df8f14fffc815024015b20096281d813624f93025ca04191bc9d88bcde84080428b53bd08900aa4293dde7036ea11c27206c00f5d6a4dcf9fd387e68012296e8be3ffffbef13912012)) (W 0x960ada4dd552557787df43c44ee085cff76e77a809c8104b8805da02ad5df7f714450a0a082214dbd9d6d413044181da85508728d42e843a00844608effb4008052142521e1a1583630fb47cfe0f9080d0a1516aa23c9efff7ff7b02a20b4477533e3f3f9f541440b11f402c44201469db6db74454100b114bc4ed6d898008b55ba28828b7406cdd6e82d82880e8a64091a0a5f77d0b4072c716aa4000425340080412482788a58708046a499b0f90209a2641c5421411b5786f8922a216f79afadefd046ccd77cabb0311b010db6d815812b56f8288029a76eb541401b12528ed2e448aa2a822c0020916d66e09d6de10f14e00204544b435a5626c3e11b5a511d87c3eb450edfccfe77bf2a14a046c5b02816a636b02d09c6da980a082b200a637ffb6a4b297000b2c4445110228092a60090201f2ef775d42954b659b28fb0558a0edfc627b8005224104b1db52d42a0d1d08506d4b6d80c21d5b16201660a9a012b075ba4b79a9aaa6a0026ae9f10d2c042d5b228ad0da105b4135bf767b60dda102629b01ca662a885efa4e0111a96853046c5d2702006221f40484743d01b110582852d27c825822882d895860095a2836054053e550af3b50a932744df593c2757e3f144a202214b25faa031d204221bf540742843ae67b70812aa8adebee3db86472423d9efffd1f80b6400b7c4338c9f7fef9f929f0523651a7a2f2)) (B (W 0) (W 0xa959044b8446d70a99f6fa80d11584853ef21c9f7ee12558a54d110108aa5b66e02ea1289a2eb50ac6bef37002953f54d2a1241de055244a2411b4b24d496be864811b1141114c596250288944da0374b418408491dbe374445db7ae2db0e910042b1e4261047812d2130146681402c0544a02490502422a26d6920016d4ba8ec43402c41a82dd042115aa2de63df370b4428f69e14a02244778194a1f8fbe727a2b2379008625b8222551081705d96442d415b2836b943841a7bbf0f8420100b2e0dd4161308d102ddf644b19f0fb1408448105b9ae806700db1402e444dd03b4455b47c7e02c5dd3b148058a24d11456d4bf8f9f929801682854a07903214a221f36f80340110eb42910410db12680492402c05041468efa4689d08a24b100d60dc1bf0b81d80d640893bb0b6e9f9400811530938b9f331d9097cfafcf7bf270822125b55eed2f94020214224b07528b0ed276881044b2045d5ee4e69bc4f4501b1e0dba268d9fd5ffffb03016cc9100904522648b0504b410b85d2a1689adc7b071285880620b403816aa9dd03d4c43d40ddcf7f7f00209044c407826443c452514421bf5ba2164a4d1540604db98962a4f7f7f7bf7ffe1e0a8ab098f026e7df4fc152110158134448412cbd14114bda40b12428965041016c6cdb424560a3a26281005b2a209635892041506c4b90ae0db176c97597a2c26d21122d5403))))) (B (B (B (B (B (W 0) (W 0xa8da520ba54d2a8854f23bdf53f4102c0915a1052c448ae13a44f2b75471db291210b5cebe27089028962028b614519b2e45b038c5779ba0589688a0dad676026221e2b41bbb89282290808866436de82e4409006589a825c1964e14a196ee104450044bec4e11b2c3f740a6b80763fef94e10892ade0eb51ea04899dffb04b535510048344504160849c4dea1a2f70beefcfc1e08114b2aaab069008814b9774ba680822d094271f7a6a0402096cab6f39da8f7092ab6254fbe1f81102a80120a1081b48114015b4842242a89d67b6fb70480b22d106009a4a1a09682122ed54d15b5147fef0b40a40c114820162201dfa509daba7b6d2a28bf3d4024888085581b604b22d892db097a7aa24420a44dc4e20ebf0f116289d8e6f33d104bc446c4d62e60892c3f51046281100945604935dd4d0042da4efefd0044ca3541a0f1ff7d28a0224505e59604105b9604c0d6057749d452c5e94e888d8aa06ad78d032ddf8977efa9a255fb9e2aa040c51628c22551a4a0251586c8ee1e6a9d22022c7d87481162a4ca772232f54494a9fc7e1c88bc7fdf2102c51222dcda54f3894a2212290245a0adbd81b6f60e6dbdeff901a4cc9fdf03a1e86d0f45a004c4de0efb7d7e53144545151404111b4bdbb66c494104244ab7055858ea2f14599b8ada8662a9a80022514004514911d49a268844d4d214b5b61344254554d3104bb5de)) (W 0)) (B (B (W 0) (W 0xed7adf530544a2b44940487bb253852f0efbf3091e8a88741b29124488100dd169b754eebf0f44802d9622768840880442917420449a8800a837b0442adff704b0443cdf4304600077a03d79eeeff3f31f3040406c81d8923b114414b5ba2688a8eabaf7bf3f3fdf8150502c910e508408145b2852740401b12d45d4e2ed16aa481501d8162ae2f67c778058a0a0de966809dc4375be87f86f600b842222da96a52a7d3fdf400028a2eadbb6040472c8f36b6f1335102142244adb402c01556db137018148f10d91f86e53540f447b289f4f0296002868dbb690c96d3eff0e351415de1391800542a44d100b24aa124a321d2a02d5502152d5db60f84e008d1a719cdffb0e5121e743e5ef4324a2aa4c8844c035d4fb21128986dedfcfff7da0a20ab705923dd08920a0ddf6f91e22542222a08d6d5b421162019604406edb1201ee25859da08d5ab0f3bd49001608a5764b82105b109d4425aadb490044d09625c2b65d0f04b56d24df4305058408d57cda2d11b0055a20b64d11b9d0dba62255fb04397ffe01489928a0f6c0be3b44dea6fce7a71b6289628148516c00c516a29676092c01b185a27d697b494482021602628b2a88a5222025d3dd968a8622810b6d7bdb160812144b40516c592820b6106c2ded128236c2e2c66e43b283addb3610a08a2a429bd4001ba128b65044116cdbb2264111221fe8f9dd1d8252b1)) (W 0x2b64e0a680209d8f2032d2dfff87fef8982886d49140be042dbda406b130aa25813519349054db713150922b6b8842812690a28b6044b0984c052a594048658024b49884a9008b1c53ba9012034412d85327c0fb4506d7a6fa2ce7f28283a2004b18540521482b690927c277f00028558031100a2b664a7ba43e402a2f1fffb1e22b0941e80658128f3eb09886dc16dfb7cfe7e431051b535df89a0a08042049220e84ba4bb50e47bb285c46f0251b185424469ca377f138850a4a9080000a26d6c89a22062174adc5ba2dabb5db66d091044d7b6252a97805ba2720908aad8d6a96c9cee740848916e813551a4a212515baad23d7ff70e457eefa140ad22a409110b41c5b610c416480141c542545baa22b70e812222bd85099454345467f6291fe73bed9b1410b12db04491820a4111a28d84e27697140115814b765b0a608150a5daae4a724fda449102882d542cadb64b14ef1262a128206adb52d1de6d371045644345006bb785086a5be8daa4bfef1215054450eb6deba584d67aba218a250195254036368105224115b51e68e4ed0d6e2f04500102d9e1fb442488ad098a6d3f1f08a162062ac3a93e3ff5f77beffc0ec016442cb4860808625b8a80a5dc4beeef44ae21d2dcf7bdcbd25445054544db125044cadbe77bed1da85045a2e8d84311280210ca5d1aa26e21221154d99688f2dbd803fbbdd311b1d50384))) (B (B (B (W 0) (W 0x5e8fc9fcfd102ca9bc8752a496fffcd34d4050dbb63440241ad80800ba10e9108174082058dc1414840811229569439144d45239d9bd53c4427409882d5128d6a6f8deefc4c7fb042deebda14824fe1e5f6b2842cb0f5184084542049674220289042ab69d10219288d412c57420c5bb87a2859900a9ea4cd45243158935b477cfe70fb0442091900e1114dba28820b66a5b7beb522480a043755f4f2002502c8546e50e50558818f71e680da58088a6ef5391880888aea7a8a0458adbebfdf901ca0255add60029da6320244851d052afffe707f889d8fbf9affffc298a0404db16220045cc0fec6f3a909bee86484120659ff7f9f3a980141045bdd912a870890d44db361129a00093be24bba44b4044cbb6d4b84dc096a005882d95012052400fb004112294a6e8cedfa62a0c15bf01d87a524ee03edf3b0401b12c9f2d11ac5d2802d456896acf12018162c9360562f1be774903d5521bbe07168058b650402cd1591be73b4482009672eb424541d026d9141151b175bb5088402041654984f47dbe87120121d22d448a281254c512084987921aeff7fc7d880440c426221031114b10ddbb0728114477136131447dbe07128175ad2fcf0712815a43e27c48bcdfef03657ee5f7038928aa7a0924662240fedd4389e1134aa28a6d1f72bcf76fa8f7874804910845583b51412d37412cc027b6f7508422ed3db04e7c7e20)) (W 0)) (B (W 0) (W 0x88a85e825837152528da098af6ce2f01cbe7f301084d116d298000255d1b2e4b95e0fa5241340962dfa1082db5dd7d3fe006f2fbfba4a8e5076221588854a50d145b20704b504505f41254e524d7fc7629004b3554e77780b24404706c4ba81245eb1085bbdf7f64db134540510314db2a020591a25228844819dc80f9fc7bbbd8fd5b2011015b0a68e07a21aab577bf77a10da2a7a10012d0814404624b908a9688d8126b1a31f97dbe0bc516600962090cd0840814290296c2deb6505da7707a227b37107d2c44449d6f824806dae47fa728bea10891fc9e201135350ef501600ba46b02d812c096442c4402455b285a2a8804753e3db94b375429b3becf9fbf0f012d5bc225824a37442c000b24d2a67def00100891046d2cd4a4a6e9bdc6f33d41b1c002507449ee2d05148a967617a23b10b0d435c4120545db020b76a922adbddd21024b50944dd1a148e5fbeef71d2265887600f8f901964af1e7efdf2722118122b874a16201b6a5029fef12822db8500044eac09280addd0b1574ebe9bb53d0022dde06f6dd138428db5214f12e0916686b4345119ba8f37b8702c446a88025c41241b110810815eb12e042dd2ded92222244201622b6095c6aa69b0e3d45292041d000489444a57bafd99a0a22c09220a27ab15b6812f174a26287ba7712151500b1650db04414b5c453ee761b80d896de2501b12d012c0b506c29)))) (B (B (B (B (W 0) (W 0x20d10b6c192a811020412c09624b105b22221f8090d009112090502509e99d8005421a5808bfe74fa000b06413b04088344482a581409a30363f3f448688ea0ec66d4f5084351461017787a4bbefbfe707c004c546202a96a808d096829a361544b925486437d95440206de3dd1d97f2dd14414545aa325510c5124588252268dbd2a62880d8b614406c4b4450b605620916d8800e45a2e4dbb62196082a42b55b8804b02c51606d130d48fc5e22680d4486086aef80c377bed3a9087009e2bb29a020a4db4e402d41cbbea150e0cef7ee6e2a8a88a0d8b625a208d8b625a2851862898e78bf9b00425e58dcb721aa445154e9262a55d31da2022dfbee76205444240262db1a2aa2485011bba643144b44205211adde6902feb4295852100112b0247a9f825ca83781b6bf6f82081f2a2d6ef2dd21826e817e423d7cbe8720b62c51e30e40d32c4480253205d1e91444772f10104558b73420b14f1421d61345a8c6f6f3bf0f412cb0f5030620b0a10122c44207da0e052513259750747c0f4bb5442e1f88e04a156b72f8a58202105b6d3de47dfd879cfff9e7038902625b8208841041b1d0d68158aaa0d498fc08d2ffe2f9ef5daad68920f87dd79e0f15451589a8b626826221600bdf4020f17c17608166019620ea85dc364d504dbeeff7f7400860491401c4b2b1051255b2bb2541406c098a7067e9250541a42076df)) (W 0)) (B (B (W 0) (W 0xc4126c0d91a025456c28a6bef7ee7d7b02a217effcf303118948844844116d4b209674a72282b62d05900ca4882a647a3711211022008420d644f440015114d00820169a08b644488f7b77038912c76fbe7b022a035518884417422c412c44829604adb3dd254890104b10209aca042992225425944b7a0f9485b43d10511a224a62211aeae9c006b58588aacd9a1021be2ffd244f3ec4742222c8b466ff3ec19aa0050cdd50513b9fbf7fdf941e28c5420b240210018a0516a06d327c07b70716a0cdf7c0ef7c0f79dfa11401a20281a2a0c84405406c89108185d836c096de051225add689e37ee33e4001a03905c4420a12855820421b484482626b22008188268825a225c1da0ec4920f2422b526124a1066130911882d44a284768894046b92cfdf070209112121422444225a1a22b424623b105a13c412334d547153cb3ed0d2a8356c51caefef431481adc379bef9fb3e41e42612440111b17429f7fda7bf0f00a10d4020000dd164cca73c1fc090dbfe3e104ad5e403501680c002456812c44222882dd11081d8122cc426c196a035c9f7ded713b4eefbf34f04c5160a84408a2209b644454bef1445c42e1075d66e03b005964484545344034188a43c944824822d44126581d8a15350fd9a442993ef10646844784fc47728d821b2e0fccfdfef710f518e88dc6dee13448296a6f9fd3e4044075244208858a808b5)) (W 0x88a402c01b18522deb70d10dbba40e06d0b0584c4ce270542d1a1d8fbfd9ba2a835f1fbee004408c0161240445b88ed10d1d6bde54304208804b0a50bb100b105621d4827e0fdf97c7702d842246869802d45518300672102379efff72fc41a2a8222eefcfdbe018848950ec4d62682a0675ba296b2f9040144209000e42e05a08442a11045a2e80622122482961a5a6a42c5fc3e1f8a142962ecde9ba8f65091a2a20012a55b52510089d22da92800b7b125a20db44944adfeef7fdf8948b0f47e1388ca7cfe0e11a8a804c512016c0bc412c442896d13c44211622142eeb68125806d45e94225709f770aa05b6da9de2992c97bef10011648d0d2a608b640e26ea788680b24ee7c0f11c412548bed42b136df49c0da7d02289625aac4e7db00b104257f62be2f44d4d609421405c5b6f6fc8e42258825932005095a680dc9762812907dbbc37aff3e04556c4dd9fc042c2952244051b744215802c8bb2d05501448045a62f3bddf5314753bb80e11209608d5a6207a6d687b3e448802686c43b48100c516eb50225adcceeff97c3e4010314b015b5b42f13a108840f4144008504dd012d5ad3bf9364074ce2f02147a52932016a09200224409781a62e37e534480a56c286cf8fc019648b144446dc9a6eabf0f412c01952d34426d4380483534de7bfefe7ca0b10041ac4b8258480fbdd329be2780d2f91d22049508694f))) (B (B (B (W 0) (W 0x7a028124224224d210497e77c1cd779ba2228880b26d098a80a82ddb02d40251d09a822062674b40131b804400166a43b5c4f4dec9dd21aa924888044b43343d44105b22dadaa6a83551dfe77707282222608150d206522424d3db2550055820449a20162241b13429aaf15ed9e7bb07a06c2196805812b8ee25022c21dae2f610015474895fa2f0ee3b09620bfbde8728fb04b11026e27b8844c4d4f1103fc4cf4f10296a49417e3e00248a24273afff79fef6ea212408a8854ade94224680120b6354428e4da365554b834ca44c4bbdbdddb04b12d025842d0962a2a5cdb4b4183021020d72d895c37111515406c216a2120b6846d43245abadb85588288ed0ed4f29d806dbdbb0050d14b05046cadc90962f9f44010154b1009408a22818450eaf4f7bb90f3a98858a288e8b7ad6d4b052589881b68a907220060ebb204012c8908c402b13444429116ba7b6f0db9108185005b13224208ca4250969443244402b1402c2102b0a568b321e95451bff50424d204a0016852402244a5b81ea2533e54b740acc7fcfdd07e0742084488a49c08851242a06aea4820084424211260086c53022d95a04825441a62f3f9ee8120900d98e87b4fc426a810df4bf13bfffdf32112c49200b6041295b051263d44224472a427a8bdefbf4f00b004c512d5b6b7448560eda6fcfcbd0922886d5b22a22802b18408aa5b00bad86d4311a8)) (W 0xf00900424aa24b15484402096c402b097a552045bd2be87ba4fc4426ca2a5160262038d4cad130a89606bbef3a700229aff5010fbf7e70f100d89285254e0efd413b050b154a00480252ae93d9fa8717f7d8acfff7c2061c7f35f0a0a16088158882458a2d88674efe6df07b22f49ee07ea4b62fe7d8044a93a407cf7f78ff9fdfb50fefbcfbf7f9fef290808508902d216dd2602b64048036dd596d4597cef6d1344005b20a4ed7a17086281400221e940a2a47bd99a2641b16c1444542802918096ad1b01c516ba40b12d21dc12c59e28f694ef8170599acfcf774b4100418005522d8ddd4020214994f0d977dd96a0058a2d948280dad6044445d4857cb7d47cdf7793f136a92802624bd1b3505414f91628b6019f4404c402b00558825066db0602992016d8121593a0c54ebe4f100b6c898a49b0d8c9f7fbbd40647a4727a074291962bd3b3f01412c4b412c41baa54ba4828a540494d33540106b2015f710dd6f1b5a120a226adb1662a3084a760b4bd44a40c4db757703c5b6d8a4c80eb141b47752052d528248b426bd540490824aba94b7f7de8d4902a2dcb22c112c74772900371688ad1bf2bd857277c781bcf5a4a2008a25a8a0d8022112028104429104d2432cffb60b458216aab75490e577e36e8885a282c64a972a10d1b68488b6c5c9b7a70d1445c09237dbf20d452c4b40f9929b22168222051122c1d2)) (B (W 0) (W 0xb7a1a26a1b22352e51e73b4554b144545100b184a897fd020908a95d6a6f430aa2a0422de92168f9bdb58922881004b16d5988c04688102abf873e7fbeaf814410992d4150758114819020e6fe06f3e7431000eb5203ebc99e803ace072a94cfdf0f2ce5bfcf779f22a816626b29d4cfdf1d2ab4604300b5086b1722c29280c5b74e51241202b604b175932002a148fb7a0f14a9a89c88b024f26ddf1345220196a2360988f5f2f9f94ed11640e49bc81029db77f309484048ed523b3fff2651053e28f23d298a442c112900a86dd996028ae097b2bd250dc502b525978680258140b1108136da508be9d002c4f7e17b77df405091a208685b962e0b44220215ea1a22416ca12600423acb52412c898025a25b226fdb537d77a01281a0b62d6b0a227eed00c44059626edcef9f6f202a5a6821b64a44feda3fdf29e804b104843b96882a88b6b42ed0c4b74dfc89effbf74011f6b12480b6b5edb2de1d088a20960228a2c571bedbda4040f4a643eedd52158a401435d5f99fef4ea7a88262a9202036b6406c24082ab644a60905054504cb966c2928026a5bb24414cb12b000b144e0b27581484540ad0bf97e690062a359c275dbc0421105bf6d81100b542820df050ad9d053f1ef7589c82788c04298f2bd3b204410684d13e9eebdfb7ca0855c3ec5e7db446c1411b8d82dc002144025882dc4422452c452b404aab09490)))))) (B (B (B (B (B (B (W 0) (W 0x209600a820edd9d254044420cc161c85ef6da2fc16286f23881414853de36d8085a826459cdccbef349422a2d2868a4420814bf36d8a0882d81608d2798a088a855024a4006808b6344408b684220d8a926868f1ee9d4828a934b57c08b69444b434813dfcfcfcf90404bdaef7444169088a855024e4779a2142412a0a08144b9708c0962591d0f3df43952242415b02c5424b6869a0f7d47c53000b4488344d10b46da1086c8348d0d2000b2d15770742aba18ec7ef7bbf9f8208105b9a20dab6fc9e8a22124528d610b42522d426444aaa84ca627ba8e753ecfd52042c0bb0144522d640844813844894d06e3a5124684b2e0d11d846046d49c0964ca23621420bb143b1f7448d3bfd3e7cfe7ef253144410b5a5128262f78658efb625b9bf9f00886d5b2adafc808940c221aa203a4345aa22cabfd4535140584a533eb0ce7780080d51b104025044b15e209a2682ad5b3a51042adc599ba01ab485205245d1b5018268b6f55642b56201162228bd6d814899a0c67b13c4422410aaf1be0f912852d034040bb42de4523754849fb8efa196ca9dcf7ffe4003404395088aee10c1248a77dcdfff7d80a5025226a2203a534454cd120d2541105b2812dda53445b09512d1e2eede5eab294a4fd1fd44b40682a59282e687cf9fc40940841c624b014b238163523191f913981f7e7cff076aa9b97ffe5400512c55102192a094)) (W 0)) (B (B (W 0) (W 0xd016a8b4640365c944f13d42fd7dbef381a0620b042250b18469885a1ada93a010dd10b01089d244b1bb8780258a6defb4090a402c442096201622c4426c69d34444b42d89886a0b3114292a8962f23b54a4a2c825949374ef00b12cb9f30d4420412c21029504853d4d930222457aa102c542112822df7c0311b184a825aaf13e1fe213882582d8022192222094b0fc623a44484842d4023b13d17a1f2a640c45e7f77c27a0d85251251401a208b02d016cddfbfb0044fcfcbe4fb43f3f005b0242a4a1481101b46e4b02b6400bb5e9108912927c2780d8962aaaec13942dff7e021608459a7f3f44a012b0106b5394c9ef4d01b1c4be89c02508620962811469fb96145444426c51441211042d51a56cb32d1144ca096289802d2102b124df359f0208ad20583209049088840e242289402021122c09911e083442145596860811b465a9a0a56d694224225a96889640f8b66d82a5d526214265a9a44da004aa255120a02d6513c430a95395ba43a4a6a8f1ee404b245c88ce9e402d5413e0f26b4f423afb7dbe17aa7f2112c01622412c0d041248144988044b828534e909164a43d2e1c3cff7dea927a06c44112200d0a5814491a4a05882d81250b4695204c5b604b18558e83694543209d44285bca1767702a195041397a4e47b922480720bd442c56d4892a00424bb004443098420d5ebfc6e2810081d08b42de17b80)) (W 0x6b8a28d99d6f03c4b604c442bea122b4782700962d09621b500b04d2761cdf9f0f1422b69049bd3788e47c3edf7cdb2588221545055a1620a4be9e0aedfbf766099450b229288a0445209625c40215ebf6ba00b184a2200241db12db354bb0a66b288a2012c4926e4b11450a222a9706021b44d0b6858064b70055b791d34e45459459a840222211b4a5a8b86d606ba2a74c45450555a09e6fd309886ddd3b052c85a026ffa19a7fbe37104b502c412c211680da7a694305456e4b45c542506c4ba100c4ba0d146c2ce693a077bcf73b5096129bdfa40a4a086aeb2601b02591694f10b02d297069ef547af740a04ab089983beea122a172cb772896276a8b1efee73f1d8a815474500411b944406dd97ab7ad13b1506ca48a8a5400b0354504118a5091b65b82882d4191228a65899252da6e6988888814506c6917882622a0d83a016209aa5860a14811c4120ab43d4baa8ab44820968da4bb1341912a8aa5a9a2a09685a8d85244b25b4c534024600964c889201269baf70ec1b6ef25385b9a0a972d4979efe969a78a8a5400b03545041122b0a4ed9682882d41a4a2688bed968688882205c4967681688a888036b64e805802626381858a440944e5166a0dd1bb3b1144a8da304d551414d0be2d451451ab6d291029f34d4498298234145b7d43241204559a9a8258f77ca0122afff910894a3e94a8a8a05828c46e6ba2))) (B (B (B (W 0) (W 0x945014744b8028b17bbb0b957f9f0f84005b5c87288268db3a1f20169b9fcf3e0121d206020921015b026a42a9e90116287ae303d8a5e6f3df872002b144b0a5011622e4b6fbfef913846243a408da92806497021290beb41de7e70f959f40105b825405796b8a2082d81620b6a5f242114482581a8a04b504600d450702d47c96209a4ff3216a71df3b05b5c03ab038dff3810ab938df0db084fbf98648051162fb4b0a221608620bd4b258f78612d15a2702ba78fe3d51aa4c221214cb127f806036772014c9fbfef9f9a78888fff9f7a9a800a8625b932022ea65d996146c09a84015e1426d134c131501aad1a677890020b62c054528116ec011f2de4e134e832764ef1450740b6e6d2aaa64539b15e04ae44bdca981812528b6367fa768a27e0f248a04555b4cda504159121444808522b64d41bceb14959b8a36401113794b843c3d40246269f3f9a622f216a0c07d6b374f2000b42e01d8022cc112c5b6215214b7f9a110d0eb12e79f3f012d44a292aac9df0fbf1f280a0a04506ca184da6e222a82582802b15024db36792788044b7b37559926288822d2f54210ddaa66a328820c9fff5b57ba932842114468cd5200c47a278010b595405ddcdb4b042e444082856c7bc7fc4289d42495f93ffffbf781205210e92508c442a4099c2dfb5ef7dfe777885095a02e442200c5120d14aa0b0445956e3399eff2092074)) (W 0)) (B (W 0) (W 0xd6f3818d040148432c9408bbb8efcf0f416cc9f7109408483454a80bca77db532804e1b60588ed9f0f5ffff9533d902282204043f50424482081402411eb019604a4131196fc04c196201241b46c6988044b12259f0060093ac0122448104b8af21e5822a208c59a2842b100b585d830216e77122528924d15d5d204d116a22508626b89507bdde096aa7b673304105d2288b5a1412df544fe27aacffffd53fffd7ffe4050b9258022d11444a8f6daa50e4465211458206ef3bb9b20b6cf4f640f5142a4812acddf1f22285b9602882d04db0291284d51820a8208d411dab6814811515b3a4dbd0d046edb022cd406b7d7438204b19086c0242203c0baf40458a0e842a9774b0758282828164a6c0e1188030a9180d812b025412cc142da046b3a44886d4ffdf90e242289489426104a7a7a37d41241d108e9868a5a1b9d4aefcdef09008835006b03a9f7c51e08b054caa6287b0f11144b285aa2b621224141d735457237953b0436c5f7df4fbe1fa8b24051a58248d85e973941f0db253e9feac0d23e010b00f9dd02412a224288b187d6f77c0240524002049220122820049485e685a8121488ea3645953bdf930fb950911275e7072005910805b115c0bfcfe71390a17281a04884e8f9f46082c0ed8d4d4489d89f9f683dc9253f9022505a1ba225f69007f9fb401572bc038942854a4ce6877a2aaa4f393f1040d0ece6)))) (B (B (B (B (W 0) (W 0x882a86ea1a8ad0d452214637760eb44c0b28508c5364504d402761762296ca0844044a8364054993a04ce638a6afdfc7e9353ef0928b610216d8082ea35544c50271abcbf71272272fd62c0f5f414b02502965c8acfbfd80416efa1fdc4ef1faa106df1be1f2054844e0551442c1100b79da8ad7b608112b96c29421888a54c20525009420e37430ae38626eafb403ae51f2294bd7788581a088460d912253f41e0d6f910242a225db42ddffda104c4b604886d09a40c01a968a8b49e609dec4082b2045cba48d419eb3f1f609d609f9c7f882aa14cf9fc7882286a59601dc09654ea50f9ef0fc4121441b1a54c5104c1b66d4b51451551764b1145d4b62c155059bc690808936edd000b846061ed36ef3d0591284904aaa48014911081054291042ddd89da4239e9f91382586009db9e80ad2744506c896821767b7aa2d6a69afd40100bb1f452a44844046c5baabf9fbf1f224111e8493abf0f4091085025ea6e1d02625b0a8a2502620bc442a456da406c9d8825aa6d6a45942627cacfe7530104adefe7f3074273fefd2902882d5042212842cbda1415e44987d8bbed1241546d4b1055d510d9defb425141ec86c26402e7f97d4a850a4cef7c27548485021122b044b5ee890ab1f50e94a514280b0562c91d2af3f3271edff7fd7d3ebd106c8948d10010936fa8a01928081a5bb23415512c89000adb5204b044458a2a)) (W 0)) (B (B (W 0) (W 0x58a8d45043b0f53690288922e67bbf4d10894ea7bb502028966803242210e9402c104b2a8258284225602900b665a9764b13c0c602c496100150eb1dca61f98448fa1e5b2041b514a69d2645d07a5bef8920b6442005b1240554101ba96893809808882568e94204b636b60b1415299a022a952344741b15148174e92550142112b8646387a897eafca908178a50bbe7ef09ca252a4dfcef779300a848d1402c142977e9050ab1c552518508b72d44600136d62172fe36102150a40811620db026a8d6748844884ca9f4d0ee14015101db2d948d4001bb44118a8560a9dd43241245269fa87b4f44442c44a09ba8f904b1007469a2eddb3b810552444048ef0eb0b59ba81021ca947d70f237f94404280b15542c1509882d045514db12114b01c5962da020765ba26283200da4bb40825882bcc58648dca3f6ef095888ed9d22f44e54ada1ef6e535055b0458205ba25825813b0ded82e11a98280da9a6d04c442144ba2a06a5936692cd4742aa7bb041148a40d31dfc5a6bc5301d19a046b17808548105d1aaae4bd43041269a8c57b6f8085aa1b60b313118aa52112d4f23d9fe47c2751b925410b11a8ea420b5db79beca6f79a0242458a545028101211150ba4db524a6fa14044a08a2d544b8a7a098468c90642c9e7bb03214445c0966e5ba03696a2857a1bdbd8a9a2bc7c6fa05a80b6d4da760a628b5a8a7a7a430102)) (W 0x9a22d9bb2ca46c3e506c056c1411be754905b55d53412d4022120194aa162220b6ad106e6f8768ed1044aa7ea19cbfdd10115f4f26826d1d20d8885200145b0020168825e510211268a124452c45fe7e80d2dea7204224d5774ff9fe04452820448424da1e08324c0851cff70eadbd53142111c4962896443a142bddf9f9fbf99eaa0ada0202625d706f0350020508d842da8162095a1bd81c480165a1868e7b8a2ad9f9dedb502c402d15e49efc166fe3edbe098000b6108d401bd428a02251d66609352a20b6654911349622625952104b8825489714b5a45ad2dd1315558d85aab02645699b1e02d802a5045a8a2a05051488808a4091ec3a11c1d60588adbd7709d72ea15241456d4b02684b0029ba4d027c5bb10414eb91800845504151ba6e5b6803a1ecdef93615195cbddd3d5141b1d1020045d9db36a826686b37a9a8a8e206a8842034146d0b916c4f8000d1c9ef26a0ade113054b40d4562fb9efc78180100ba480a66b885050b945b60d1022442e292137768ab6fca2fb7dfef39feff93655541141c577db525050b4055244d02dc1621bdf8768bd58f9bd00b175b7043602886549000bb54b53009188ada17b7b17620b20de7a025b004194a9ab1029bb5fef102ca55351452a2008966d89922a88854e14f3ed4e4510e5a682328548d096ef4d051b05c4d6aee904c4426f9f9fef5444d42d44100bc11257ba))) (B (B (B (W 0) (W 0xb04d1b62d44bb9ef20e11a7efdd53116c09d85205b47572f7eeb41d820888b66d5ba020448844d4d2062036132c00c4d6a5b69d88220441b1a580e842c4d26871e7db25c205589c6f9b88280262db12b0f52e50046d09d8b62d016c2152115511c01648b72d4151eb9a808a08d8586055da6d0b10d20b91807580063adfbb0305010bc4b2452aaab4cb42b48928360242244488a4282a4b51894d14db211225514ca7f71608914022e9a14094aa6d8acabe03110b015bba51d456d281a86dfb818844082250d2064aefff4e148108250db42112b004161a3a3d500bd5389fcfef811009105b1204b12d0928b6100bd1a443edf7ef43542112052252005b527420114904024532a1424076370da4a27c9d265484d89a4d519d8492821cf226df3b11b04088266d029680ba1091b738dee9c4771b0a9545092dd438ddb30f105d2019a2a05554d90d504b1376e77c201982ca3650e41616ea6ecee7ef89a26a096aa8bb2a4eeff9f986a8087720162204b110b14d88543595f969132c014b4425c66913ed6dbe77be892201b125051150db96200295a0582a12b56913104b24a2c4ae0b4441b100b185224165895074db1451eb1209a8ade39d4e41a4722f01d15e3e15d1168a4e7a0a0874433544401b4bb8261a4af2f913fbfc7cdb00454c100b45aa2ac05dda50048a40255241a96c88de6dca09aa6221ca25446d139532de)) (W 0x9288a5a072e93d41104b2622515225442ddf3b012412a292b7e9402a9288f684b205dfbb4381a058882515146deb4e1029132c145bf5ee502a12a5b04da27280f44edec7ff3b5510a8588a0cb561b781dd05a8607e1f2ddf93aa673fbf0f019128e95b3b15059102522451bb43212fee04b16ebee71708624b944bd5da89aa802d9625b00566a12a80ca2f5059880cc44676a21ecfe797085af296a8164a7837d4fd7c5c1472a1f2f34d2280752dc17ea900101b89126059226a5d8aa2b62768a1d08df9decfbfefa62a14c4b250045852448472dd845a18a73b292280f59ab5a125b076f70e5465df1d4a10511111408434b5d9bdb7deb26da98a88252245b4444b146d72f76de68442402c402345442c4b178a05aa588a0a5c300511c0b62d01c1b685166ca077dbdb85a0c83511c4b2e45e37c4da2edd02416c0b54d8251550a5004bb0a416a99aca4ed410a040145d0003bdd38eeff3f3a9ef445184b4a150fb06281222e496f8c9f329689f7f9f209668a14450e9862a44754389bc8e3b9428882de5f6b0eedefcf90d0a8a6d341101168a252410b1258948144b01b12d0900155b285cba24151021502cbd100b1421444b2f292012451a08150988ea922801355c6a43fc060a92dfde740391a0a8bc34442858326b02eaf94e146dedbd4955d4b29ea0b22488444bb50db440eb6d52415154db422c40b8b7ba84a0680b)) (B (W 0) (W 0x50249ba2b6095524aa8aa582aa2c55126ebb242a685b528bb6550945aa4d5175b913b620422ed89d3ebfef862a8258008adac64201b1f52c5d025b4545115150a0d66e09912288aea96c22aa43f9ee6e2168d9524500b194fa9a004bd0b68820244828957b0f9060abf3bd6f00a259d64074a162f97c7e97444010db52508da65b60810858c2d2d32528092a5104108aeeb12d45b4b843554995f33d142196cf7722eace37108185689a28fb35dfa5204204828448e14e54f77ed8c6dd44042e36408982ef2628f676be816249b025c8a6876821129506e2e6dbf91da055c5f60e04b125a0f5341141b105b6800091d66c68812d506289c67c6021e7be77a016bb09a0d12d508bddbd03844e05115b88586a80857060165afafcfcef004b040081a4bc6c216cf7fcc04200c1327e17004aca6e3725a8eef97b008835ddc0877eef81aa62f37b93828a852ad26501a0b66d05c43a09516d2941102c894a2f14ebbd7b17882a96a08a4401b185e81688bad0b64d00b1250105b72d5d87a05b0a514bde2ff37d859ddf018058b3501401d24940502c4b510504660b408a89a378e27d24524c8aa17cf768e2764b970404b12c4101002c44201a884e43ac89bbbb6c4b10b465095a0b14ebb8db2d1510216a89daf24b178a2e5d02114b94802236140b45a2484109882d05d1d66f6d1255a40a8048c01208c4924449f7422460699b))))) (B (B (B (B (B (W 0) (W 0x15292ad95400b151b74d11c4b6010b75df3d554013a043f742cdeef7f90988da029528ca26c294772728de1a3e14416d4d94ce3f9f3f1001488a80d8d243448416dd360091681311b4406c6b00127f2913c036ba7bc784120145b06c4d11d19614268924df5d22120912816221b25dd7026ccd27229188166a3514ba291395eeff7d88f97c004203110980bb6d29800512d0d2746f4b00f16edab781044422628920114d4395046dbd97a0082c0075c9c66e50b4ddb64b004b45845ba027acbd5d9a2a8a6f02114bb584a2462a724d76df1d10a1968ffba4a8a140e7030bc5fb7cfe042c2d504c2f150a250585920848187b22a29e4029e59ea2a87ae8c92fc2255ac254139f44eed7534101b144a25abaa188d66e7efe5011d41276009b9f3c7f7f3f7f88008224aa3b44907681284242ad9b201662a920d8b22da18ee31e2280582fd17471035b2116ddbdef210214db22a922021aa95aa8ed96842a52155509d1b68d960428b691605b446e89ebc874800d822ac5dd8110a77ebf3f109444a581fdfef9f9a12812b17600020945a88a24100bd4581a608992a8750a6223b912629360890250b61410b5a5761d80cc02b1cd4bcd3d908894f60e35f4fb7460e343232aa160f2f3e73f5041245488e40a167b8a4c2890dc3b007f0d441ba050814084488a608904979214c58e1f48245152e5ef8948d03894f3f31ffaf3d77f)) (W 0)) (B (B (W 0) (W 0x80b21009056c227bdd0962814aa8946988952482d896a8ce71ef29a22d0499fa9afa3e3f146221524009854c587720019d4d100b24515c7782a097a096cfefd37fbf4340887423a02c44fa42a480124a443689d6f9ed590265898a8d6a212a0524a2542c44aa0a22412c14296a498c94ee04b190ce7b3711448a4a43d1dd408874be2168eb0e010b2c84e8761340d08502c4068809d8badbf3fb9e4414582ad000824491ca54eeb600b0108a141505b02d45144b42457a1a28140d4088942937412c4402b11009589a22886d9d80d812608150a42112b0244488c0d2046c096aa136814442921e6021569a10290222a45b60835808776988404b6081044b1b08e9e40e3419f8dd9d80da12b104da06daee4431f64e205452341127344902b65442b4d026a7a7e238d1ef21c6f9be0f91a2d814134ffe3e010b24220d84482852444b3a440296042c10d224440a6209115812b5109b4ec01658886d02ea051b77022189989024f9000b849286489415a79308d6a59209b4a71ecfeff9efe7efbb8120090891104b142152692049822ddf032c10224d11b02d448850a4098a05600bb0906c9b4022126225e9011622514bb34f1308965c2044ca141101d812402f4d1190b704d550dd045224c449226a213644ec81ecf17c229d40d4fffcbef4141558822a205080a50212506c49145b770244ca408a802d240920b7442c016c60)) (W 0xc9f5eed286a8580a882a8a20885ab62d44d4962801eaf6eeb6251401028a2d406c211278960042da10ed6ddb2d4510b46d1b416c01424292ef9d3641c4b210c0b60e7dbfa4882a4210552c01c516882d448225882dd86d938a082a77215a6fa87b7717aa2882a06d0b45c0b625a049502cdf5d2812103a4148d8f906225149947cef6da2a80822aa6d0b918bdd89daf95e8a2a8a4a6ec2bda97c430bc0422dce87f2bb77a7800a22a06cdb42592852019d10bddb2d1031f62d2a8888636fdb00310b35bf09a8a2a208600975137aba6dcb521544916b1b206516e8b58140020991488a2451846487ea78ea7d3e4402625b12506d81a875216a6d93a02c5449a54951a0e338f9f9bdbb211628ca5294a058008a2d5051d4b604fa3febd8a05eaa6e5374a7820a8a2a96006a5b1c7e3765a226802e29919de406d1214274be937b1fda3b0100b12ddb121101acbbda4291a20928b62ea27ca7307d37b44e80ed9b0927b0916b9b1ff32120459186641b22e6eff3dd1454440415db960cb1102988226adbb6402c4011e98a5005100b91c274774b4404ad4bb92e04add736409861ee0d58986fc103b4acf7e910a12236517aa709588810b11021a2357662db2680f58448014bd4449d7cbe2101016dcd16289a25da90e63bc116107a6f9eef44d09608625bdc54f7297b078085857560012aba851aaa3d442efffe7d8aaa22a058))) (B (B (B (W 0) (W 0xa8da1d08ccf2db40604920b6c01aa2d33b45aa3115eef3df134428426549401abe31dd8d523cdf9d44c4d69b28118920a076b25d089628899e00aa6da105b761f2f936407409a285f87d42010891d04d10144ba0e0821ba74345d892def9ceef103400a23a65bb8502458a2e9408a0a3ba8970b729001244881029aab46d6fa9706b13558c77f77cef3d0405c016a0b2360bb026aa6d13c5ded7b68522445ba222016c24db0d512c442096284d51c5beb4eddd7737444010b46da1e8764b40ac21da1b5877a8b340778a0228d1758900d6fc0e3fdf131009086add2d4d51a4802d40d096addb402c818a20022c90682c6d9788886d6982a0d8166209458a0820b044bbc0128dd3268820b610a9b5cd4284a2f3bd8920413a51208810c4962042b168e9a8a5d30652504bdb10108aa5740b8448d4d27cbec3e77720962222b644048058ca2610a49c08d842acd304d425012192a8a47b774311a088cd1281142df9367ce77b8aa0d85204b07cb6040ba56d207441adf1f03d24eebddf01d81220b60444d8774b405b7237851209806d890088d852e558826e4b00b1542e204428a1daa8544b45450b98caefbb9d2036bc2be5c4bea5280060c9011648c442db44cbf750005214016c219240f6811081ad8158604bb064a077a7081d7a42c9cecf771b8a509a0424a0d2a4da00f12e402468e99e22f1fd77435074a19a0e902812)) (W 0xbb560ef001be0d6d78105605926f3f37b2a00b6402d810ab6f5fc85b6e4e75351d07ae6e79f1f2000a4ca0648652a4a885a6c8a40b4f05d4374fe7cb70d1541d49665298a2611a12209128a65608b9414c442b985a0aa2d3412e1f74d6ba746f8fcdf1044a042a4a0251114bb778313b07b0f2cc4924a007a9da0777e7e8000110d512115224237df6d0345b06497a8cb42d4a5696844881440b150a4eced0624f79ef89ea0581251c6a59f25eefbf94041dbd6f7f3135424288a5a005284eaf25fb29b344154073ebf2f05b50855ca6ba01191a292bd178a85de046ddf4d94225096b6fc4e15000bbd0d7cb7ee89024024c80d0de4434f54dfefef891295e7f789a0a4092251fadad0de872a41c482175a7b0128f65b8a0ed096f6010c2590ddef095a49f3094524a0a2aa6d6ba08a8582081148b07403b5e985b2f0ed862a6221126c21dddd16412c94a8886c93ef4e11d060a32120dd960d90ee9f9f08625b8a0000d556bb2cceb03450dbb6dc81807ff7dfbf4f505071d73b15d452b4da001b044b0d22446cbcf964ef043ddff97d1f608185a88840d4b6502ded298828ba54442ceddb80db92ec2622014bb154010996800a8424ca0941a408b675292ac49e1e1482b6ee4bcfc76e129550145ebc25822245506ce9521988a50a902a1a30e18e89eabd0908ac3ddfbd879a2012ae090af80d3914dbe7e7df298a144401)) (B (W 0) (W 0xfb523482b776dd9788de5ba849c4d381856812402c5b086029d0f6100b792152be09a8f578c02598effbf303f5acfb3b51b10720b614f46ea04094685318f2bdef5fcff71e0a882d4b511485805820384931f4e944b1777bdbb4130a8a2ab62508882d5b8814445010095a4224b2a1f249f7dab6850082d8d2650b506c094408620b91a02d01539eef06885434146aeff3dd36150509828a6d6b970aa85843a4a8d0badd8608625d0f406c4bbed34d2852406c816289082cd1b64d00cb02c496288225b74d442096881444008a25d6b35089a0d8ba6da0502e406c092adabddb3651445b0a081001dbb640e4b6264488054211d204e19602d76d0f45e0b1d4f83e7fef85225142c47b802276cbf74e041b01c4b2750bb024a25802dbf20628b614106d422142a46869db83218a65f9dff704b163a902db0c559fefbd432482b604b5b62102b6da12340a48406c692045442c6de904b1441185e86e2928447781b0a8dcf36d3e418bf7dd6b8a08886569091144a85888b689a8057adb0441b12db0846fbb4d5483a1f7440141542c51b2296c27d98568ebd6fb7b03a50822880810f9a5e4a9f0847ca8258a40e13bffdb7efefc7701620b4041d70410314480ea92026289ba29c7debba722cf77efdee9fb10c4b22d2888a8dbb611d88a288825206a4b2e72ba2dc092825c8a78b74d10898282c0c46edb161aa1dcb64bc41245)))) (B (B (B (B (W 0) (W 0xee1450dbecf97cef44450005c4dcdd1688101d62a1ee14c0ef7ba284d252cf7f27082d11a44d8800b1ac312903a4dde7f7892276bf7f0fc4f277205cca9e8058a229e11e089132114471a742a45af29d7f7fbe5b3a5408c45241104b9644b08608f51d2292e9e6bfa18062cb5211515078cbb654411188484044c442dc86eeb66cdd1244404145b7a5209ab8431158881002601b5b22a2ed85b4dddd004528d2502482a85b4291145580e4eeeef904554b86dfe7e7f7d2101b1501452d8b9b008a0deab675178850d19db0e1bb6d888d202ae22e0b915bf29682a2a8d808c496ead7a5a482c0b72dd86e888828124991df5d0a28429136c1622701c442a5fbf43ddfe981100bb124551445228016bb545441046d4b98e4fb00e5f6ef860a914f135b92a0580020e404b1502c4550115baa08624940c5026d242ad9369020ca6c89d250e2bddba402585201946dd948544b10ed507737a10870b60029df5d225a20888dcd7fb7f7108192145451124a820258a0882262dbb640c53627a708288aa20ab76d0dd0888880d8b6a85abb50a4281212c5388648a41f45a8f909d842b0ce5ffef944b153042c34228aad0991a058020bb5a9512dde2762896257fe7e884424b0501b1a2dee13515b9f3fdf24f285667f1fe8f21d8ac02cc4db914bc0b20ddb24092252418434c6de0b108a101012855a5a42b4f64008d1d60341300927)) (W 0)) (B (B (W 0) (W 0xdafa2229284df609a2098ae49de284fefe442577f6ef13e5fb7d77f29d14148158a28a54516d691b880562892a42ad029736c0021122dd16d880055808225aca0dac4a9ba5ae4b44225a8a0a450222354b82dfe24aa89fdf1014dd80dbb294f26e27886201227f6b7cb1bb4b41516d4ba29280cd50791b20e1fbee4444d152ed6280e4be3bb004be40021204751b085d279ccfef8407a4be13f5509eefdd21625b942e2d1011d6fce20d0123e7df0f5074a99afdf92fbd3bdfd080002112882de5812a16920845881410506cdb02292013d204911e0b159b8a6abd039188504411f9258ac8b72fb0857448ef2460098a25c082494511516c5b1225a058a28958125b693a54c864dcf77b20b085866e12b010192287727b4fe6f76e805244458988908258920828d214e92d5b28da12507f8834feae5314752120a4b344f4ee0304a272ea898010092de9440010912e4044daad8190de09c49216135074a1d8fcfb046d61a1dd1d4894499d28931294801a77df0323e213f5f9fbdf4f51a42554c740a8917c3e15548bb1272896a25b02d68b9dff0484864820cb8f858266215a176a894ef121cf4fbfdfe45400b1ac3d11514454b75021dbdbf5bef710058d1a2983075284be5fffbd811822e2422c898881002112d852de8100a148822de589084400038114450fa428c23e1f8c9bdf27a1981485a29330f9f4444482a52102)) (W 0x707a21a0280abbfd501101db12b0a5c2b6fb132db076efcfef4015ebee1e4a04d45234342a0808804c6813d07c6f02402cc43a114194aab62d4504b9b55b081a011190fcbeb0009180b204b42dd94d446d895aca4df19d3f540440dd025097f0b62902b7fcf998dff7406c21886d810a1440b1d064034568b27b6c89128aa0d8f28962dfe7d31301448804b1b45b886e2cc446d47a018a10a148db75124541244a9b20162a96a8d89ea0628988b6ae7b3f45118a44100dbb09d8f64d04c449036b5512010b6d27bbdb03244adcbd374584584a20aa08058a6da1164d90ea1d8a856ae586428a20d22d3f0511a46a13d136bb4f11956453a97a3f3ffbfb860891544544412cdb125110cb16a0ca009154141504b16c5b22aa581251c51215a9228805aa086017d872bb2d4d7782628904516c69a0828a042c2988d896a6286ab12c290ad8b214d0965010b64b69d33b554402aad8584291226259525150d4b685588822a875a1da858888d6a582da36d53621708b25a2456e091544b510141b94db968288f3f30dd5a0234111b454dc26803a96df1ecfef37540b44114189db0560a1ddd4f36d13826589022abd2d81a8c602c6bbc96d8296646302855bc7ddc9a7a28258805a70edb6101414c0d2fb5ea8465044b414b60196c009eabeabf37ddf2c8920c0764bb5a4324d8258422c40e4bb24684b4040829674d797a2721320))) (B (B (B (W 0) (W 0x54cdde86ecbd878ac4f90ed129438448022f81509b9638bf3f9da062ab44040540b12e5b284240d764d3299c7b5f80aaa743be5d288280a2365275cc776b03d0162097baefbb40eeee8d4b889680a83611b5b5efbb5315412c1b516c94b725cc526dc0465b2d5528b66a1b22110825dd2bc2b5f110b025a2929d500edf7b77284b1b058a6de542ed26bebb2705512c84289682605b08b644d4b4ed1450106cdb1215a128a06d0b452a5a8a2ab66d8225a968298d8913efe99d2a0a20b604b1698a168aa6dba52a0ac1b2540463db54046c4b5155c2bb2d12d0b604612f45b84082a2dcf9d077d389847560f9de13b06d00b42d052ede3491cac67b04108a85de2fdee2c97c4f45d452b4d864ef1e0a6a09148916d3e1c43b10a9d2849caedfa122aab8c589707fa2f2f7d096542df0d9e7f381aa242a9644298062db168a5404542420b610416c0b45880401d4b62ea148406c0bd042216a890888b0d0740944d75024624b08a2ee42946d88104ee49ddf7b77432412140b11b02d4b0a2220b66da1088a255cb25d88686b4304b1addd946da04804744bd09ae41e8a64ef3d40b105d8f649d00658dc075251257f9fef4950801021d226c0022c2112d02544d29d44018200910e5153ddeb0be421be0122d0145472437512786f3fbf1b0a152f516679937a4f77db868862db682220aa6d4b4024a220122cddb61445e1d67421)) (W 0x4284c8b80d00c0d6db029544842291f67d4feb018044a4a175d77b8a2842dba500a2ed00105ba0d8022577a9a0f16d1395cef7beef1338882d02b1344815a9a002e8dab62430140b2601b050918a82002211a10869f3ebb63491e810155b20224482ad2980aa97500808154014098408dab204b935bd05600912450ad15b1244970e6c400132104bc4d6bde9dd5d03b005d888685fa23698e57b2708912a7b121048285254d20b8422811222112d21d6834ab044eb044bb4de0ec5022dee8448544b802d54778748d98135797e1f80d01444c8fefefd04a108c5662852c0d62605e442f40672217aa7f303894802da022dd4263fffa5c12477276849500084748175eb924f0f04c5b22d1551b4445131797fbb85a22008822dded76d4b046da15822972227be01c2db16a805777f77438405b6288258a2d8f6d626d85a7177275580592228121410db96024291c0aaa4d7402c11b0259022899219edf47cf7369228026acb964c0501b12588945bc22d44224109503410c4f66d80ec02d960f21ba8ddfb7b3bba218a00cb4235a8fc96861001a0cb9688a82d100501956c9adc03cd2f104458032c91689ddf9b402c10d110158825a06ea94a1115a1aa8adbc0d67b880a08a845936ea1a4c0c3ef3ec47cfde74391a0fdcd8788f97d9bb04940480084787da1448044828ff950d046e5c97ca772fe7c87c8f750b2f95014d192)) (B (W 0) (W 0x414ba284cf6f49100210824824224990229ae84e0250b68535767e0822d1002c5b08d200ac4b60a109628ba5441d58938896600912917497686de324ca0758e7df3f1f2821018125aa852288a22c0545445b532467f13e7cbef781a2f550efef039582200db54eb444b4402096885808dac29a227a87606bdb9e9cfafcf7f30db00f408908a17520e5fadfef060aa022d8982e90ba2128aada92ae0b6ca9890800d9b2501a0a50c4be6e2220ba8512aa0dc4529380de988e7bdfef0b91222a8a8860cbb26c4b3e5514106cdbe2a580402c4124a8a569032cc412d40231f1bd890249b57aef40144b01b98642a41c2a52e91e4824083593505d818a22c14620513731005bca7b089bdedf9f1f207280e412f27d204580140035f1f0f95e08af098aadf309c10214297c3e7fcd9f9fef0912c44224889c25410bc5a61b484090409084480f852214310b45d29da8aa034182401209502249045451d121aab41345a8521308692421a16a11f33d4e2a681b01e2bd04a82c14f14e7627e58428d112d52dd46e102054112ad975dfc74ed41065a192b284943d9477f7b3df9f2a0242a03642b13d4535df03d5eb14b2039d20546c3fd8fcefdfff3ebf3b2c1429880af6961010fc6297a8489120228aa06ddbd605208aa428a0d8962a8a822eb550f7b47ba10280b62d517721124477bbb113000142f2eb96820052a40be5b70b15dc))))))) (B (B (B (B (B (B (B (W 0) (W 0x2e44a284a058a86d815aa760a3710f95255abe1315bd2788b527dfa92e00a14850c5d204740b04db6a3301c442db9a284c8a4c1110a1748bf924208a65715d8a9aca5385cbef5344b42c95c5f3bf9f6ff6d77ffe404182881c4b280224be4b422da543043744488c3d44eafdcfdfa122506c0560db42b9212a806a5bf7028962eb7c6fef212a9282d848104b82224514a4b73454047089ca26bbdb04c596a842ef12446d81a8de88015a7bfe7bf81e7aa713804bb6a17b27289600c516a26209a896824891e0c7122545b6db9d88ada0d8c2ee364034286a2152446de9a074fa1a0020d6ad1d808a6561a3a189fd4022128a58525144654b422488b225f5df3b5104ac5ba0588202948825651351268af06e088a642afb778844056bd33b519e808548502ced8182a420418165493444e4d45e0020b6a5b59d408a5a026d2b53d412d8560029eb78be131a1488f8162a42add33acefef90e0005095178a714e5c125689d885a3eede7e7f3ef44046ced3644274800b1506c2eb01920802e6df6f3fbee00d1205a80d836fa1a00aaad1d48502cf9ef7bef4d44410154546ddbb214155111a2d8168a449102970662a3b62596f43d9f0a5a2c558aed7d1b2f044074b3f9760b512c908028ca8528ca4004c5b64009512522b74d40140d448452c9dd0da5a5362d3fdfa68880d89a080aa2ddba699b08a825158a5414518ba5a065)) (W 0)) (B (B (W 0) (W 0x9678efc042e80e2cd9250444aa6e7b0f2c147213e48e27d4ef43eb1acac2d6f3a9df87524e9e3cbf1f8a14954431c91380880d251320a6a853ee298cc9338c539e84fcf9f9dfa97c878825028a6d4b102c5ba7002054a4b7a508224151f4d20bb0002c014b02ca02c1a449104b0f8496246212c52424f9fb060869da13b47c0f91805808029182ee108110690a62815888384ba54dcbd91d60815812b144b2499ecacff76e298010e99626888d02801009b194272231dafb96080255524493d2bb1b2a51c437410142a48104354bf2ee96fcf7f950118aa588686b421404ad8dea10119028c1e9db6da8e6f7fb7c8288808a35db12c552442d1411b46d81587ecf6f4344c55291809a255410c3f4a4824876db4e44406cbd0491a237f6de0196128858438404c1b644500492c005bbebfcd29e04f2fb440144b56d405421020b9450c8047777a0baefe73b1404c5b6a50262a549764a2704446cb650802a42488a281339f5907c939b809022a05897f41250d19513b1550495cac62e812096604910cbef4404db1210ddd2ef3d10885090db589c2016aab4046d958aca7b0f9910a10cd17a28409548432c403453f4445214b5ee53f13d55797bfff3897c7efe87441105165ab74ba54e40457d934bd1fbaffffc7b0860598a8a9020625b2242802d81d812c012c412d096864811105b12b0059628d4db508cbb7b8248a42112)) (W 0xa62835ab7f5f2eff93b850d44d4b6f59e9e26a22a42d12252458a288258b6251f8a125211c5128a888a2d4b41b1004bd46e69434415cb428a2816a0588248112d4db7144955500505416cdb962a0aa2580a8a44a5690a0258aa36a4f9d916229059489b225a72ba4d1351b12c05116c5b5204918296068a85225189bb0db104406cc99e74a1881d228844e9b27c6f53114d3a2928168258422c41ba744b054500b12d9008a85b7a8baab685228580a5584edca9efed364911412ccb42145b8a82a0d81602da168a44c66dbb14050144ec6d5b086a0bc4025d88e4dd25b56d0a0ae8b650914cbcb74d502c81d8e21280589628aa96641ba2c266f1268a963c5401c41622115191dd12516117882dccb7a196f27d27caf7e5bb3b5540b1042db5690241c59622aa64d350acdb04b1848082aadbb6402c290a0ab73551dd262a8adc9610ad7b277787a06d21ea92daf01d0a6a4b1437f1e17b0f4500805882ea75f34bd94075c174db100d94a51394502cd4a649549d4feffb9e82a204441115db42bb54842205552c01a2dab644b9b49d2a2880d8b641aaa0a2028a54bb2d15545be24e53506d4b8a2877dc36516c14104b2202b78512d277dba5a0d848502c098a1411374dd452e1bb4d40635b0a4891008980bef6de9722f242e9b1773a4514a1ed4210a95d28ba30c4be4d01004ba2772720124420146903a4a2a8a82d5b1a))) (B (B (B (W 0) (W 0xa5d40011fb5ea84d9488b644b525a296e8fbfcf34310e1bac5fceb3fdd40a4a18016eb1004d6404800b1ad04208844a2102112a5dd0e91ef6e25281214a19bba5d6a4911915b4c43912213bbf7ba9b4e040150a88508119a202a9022454444eb2d8589dd5d1a805813a220542545117971bf0e05512c45112422010b8434105816589a76021608698834514afbbd1b62a16249444e7ab74311b0050a2d94a24a84cb377fdf02b16c2c00b0b82102891262ba09248825100b01b0b436416b27d109887609e9fc000b84b4f3f9018a2d41d01602122c2bdda68048100b0bb1dd21020b8434448c1353f7fcbe3b0145d1d03ba004882690483a41690b6922939b9ebf9f9f20028434c096446bfe364110db52442458da4e542a457abcdf691f484442840290da244488509a60a1d824118105924d22262952ce06a2e3eeb9fffcfbb62c4541458aa4971040cb964000db56d9884a14b040a8281688dd6ca00a15455517586ab76d722f050504b1252260db920296b2e914144bd02d144b26451d7e6f03fb916f9a4fb4e8b65b0aa24811154044ca0608774239010bb17d02f1c92958cfef6549054405084252844a9c7c7ea1046c0e04d2768890fdda9bd2544585228a6d4d11c0dc066034a97d7f772908a21100b1f52e454125a5f7f63642514114de022110b2ffb64411012cb085d681761622bae6f744e936412c41b1e0b2)) (W 0)) (B (B (W 0) (W 0x10079c90090274ad05848912896088d606301a80354a40a1245546c0b0511510111b0a5745b226cba6edbd203a14d512c910a622351240296100b15155b1aaa4815001b14450a8a2515543469b72d50101162295ad26d29a2a858520051b12d406c2c44042d5127ff2c5908624b5205445422f79db0bb4b10292a4d24b2f3df6e97100b5524081a118a00652142b004095a6adbb68118223480222241154b12912896a0b62611c9f71444c26b9b000b1128361628b608857ab724aa37dd298a10c994643a7c87485511d8255545ad0420b6258a5c2f5453d5a1ddf7bdf7ef4d01440a87d82042b040a854db04092a60a5b700118aedae0902ba05a25b80856a23d546efa07727be77ef52c0521101c5b6a500da96441105f4b6042d61db44e142ae7cdbdd6d4ba2a82852a408a20db1adfb62a980586f0780a05052dd16c004d8a2a6cadd7ca2a868ede57b4f990e41)) (W 0xc387fdf7005b82104824044f289b4f908d3b74bf1344042e91808000686b2a0a0868432eee6d729f9f1fa04214d0d604116abb045195a86d1d298de7eb3fff871f8a4a6d3f018188963851449e3fe5fdfff8ff8ef900047a21d2edfef3278a22dea5a004c512415b824ac4d27a4b5820c4c3f7a906d5a9ff76e8fcfe3e154110db9602284817082414298a80d89622a06559d221521029525110b46da928da928aa8b644b55029b7a988801021d640ef5e822888055a3a547abb6f3abd071254b1242245406ccb52b41488aedb2641b1043996541404d06e4b4144816bb750100becbbd8a600bb60ca0d86a8e9a1e5bb3b015b60a14d5195a202a82c44a2965477039510454b8a16a74320dedeefdd4c686b87efbdf74e408aa858a8226d0828b6041444deb6d8922620c8d5f92db604402c84489049440bf5f9bd2d292016629ba80a145b28b66e0ada02b0255149bd1def140121aa1444a250bb5d1ba0d8d694edefa69c28dfbd1b2a962082da3a96a2a5d04d89eaf0dd0d10005b8874dcd912c4265a1351446e5ba85025dfeb4e55de09046209a82536018aa06edb160802d8d66d5b878a34a242059188680b2ce5b659ef1d0052b07622a2daf6f965a1121b2ad914819bdee4f97c3e41598a88a228a5874ea4cfffb7a11a149b4d14c012bbf9fb1090eb3628108a8804b135951b602988402e0944f0db0294eee40bbdde)))) (B (B (B (B (W 0) (W 0x8097504dc07d0facdb2e0d4560834254a156008d0c55944ab63bdf0be1926d9b8a0208a536146443988588dcf97649105b02c0002902365289b2e74304a05802589650f3fb448516c8d8f9fcbb2f004076a83691808aa8448a5010955ad2bd257b8885885eea1d485195aaf012d69850ece9def7db44542c0120b4a55244357b281409624b5409428814e54488006c6c81256adb006c011608258a50a48a4cecdec012a4aa30b99b204edfed04a1a5ba1018cfa77c273f508592d0a0ba34980560eb00bd3b0480b775a1680b4420d2761bdea728c5cf2788445e42832815e16e4ba25051f9763e407dfef3036b20b054114ae6ef076005089568a74875fefbf30f84406c098265099444e4f3f7f38102c000c0c6b605aac012c45d4305f5920f84c612541ba0c0db4614df810aa290c36d11f5409eff7e0196da0760e5cf4f14501291dff71ea0410dc45614bb7b4c0f50810af60e501df224e00008250214a18196742aa860a9a82202a121a02c51bb50dc166009f0cbf3f9cfa7ead082d77b87082016beb714105b88106a6ddc2f11d1d6bd0d0084722a8014e5a54b040c1114db02c4b20512118a34d5086a50f4e22c5c22a0e296a5a2aa2116225c3711f63e7f1f0a910810b590b4ee295f2253508458a2b8698aa096d985204249ba4dd0def9f321e2769f80cd215220b09ebf811441b14b0758608306c44284a0c6bb73)) (W 0)) (B (B (W 0) (W 0x6221428434102d4b904da825e9dda65417002240cb12d8846a49774d9a28204412253d0181f5b0940fd8f3f70d45a874248010e900ad212788ad2728d0f67dfe9e80b209100511f69daa2020dd40b1606feb68ed1d08d837006d4a95b675825816f77b25b0a5fcf74da0144b44112dacdd10a1502501c452448275941081253b90483edfa11d20e2b6dd44916820882d41b1f1bb2e548422a9280aa008d5d28548b5db962a02ba24411154c5b625884444828a2d50915aba344d00b12d511114e1b632dd42c096a0a2f0168adbe434404803e94028bdbb0d010515cbb625880502b78d14545b72092c34d0e92608625b8248c0d24045228a108622c4f69ba84e9b266071b14941242adf54dfdd09628144695a4fdf3b100bb014b44db00edfa1c47def4e1089d210b00542d2770a7ba780267727809834148dbcd4846e2016a29d20168ad0d2400868a8447ca75384597e9f4f90fe5fb304c002b0e5da3d9fcfa72a22088aa068e96da6098474b750f8b25109d1e6069404412c6b3a4477a288daa52ae7271551012cc4dd2554a2b64b01814451912052515b9a829a3651b0a5a2087cab6e889bf2dd0452b0c6498748514b487a2720c096862026b443a51adf7713b1d01b0824b010c8b789031aa540d8e7cfcf0f0496929f1f80483400bde7772a7f20fffcfb1b4a1108379d2262238208c44682a02d44370980b66db1a1ea)) (W 0x6cf90e4541110d0591889626520140b12d4b6c724b2f45146e2982d6b84d05555c687cdb25f13becdda162a9082236960a022011e9022c05112a35548000d66d899e80a2dd8920165827012ceb44c0daf37b7793446c018958204420b3549bda5d204034b4a68452f8bdf7022194c2ef7c1a8aa2dcd62597ee7ff7854a010b148922dd024b50248a74898a100b45111a298a88a8d896a5178a22c0d9962d15416c89a8a2aaa58aaa4244c5162212a903054da9e77f6f178825a21a5ba29a8814d5eff97d0762a148b6ed6e9a046c4110cb168212cb962a0a628128962a71bb2d1d888d04b1042245507469a80855a532de6d82b6445e8af21295ef74531444b12d805042910e0442049136d5505609844888f4f8098d7c1310a82d3554aa3b10dc6e008aa8b6a628822e45d13504f9965fa2209a9a4fe603b485a068278058ef1baaf91e82a20d450311898834ee60a895fcfdbe53502050aaa6dcdebbf30122443a402a32d20b501588ec1ead2fdf404b811029a6dbe7bba12a4188402c699b10116cdb483689a2022a4b844d884eddffde29f3e70355a96ccf77371445682480dc964e1104e0b62550eba66c42240800b526801e7a0f1b7e0fe500a19a885062ab44eb4ed0cac47780224e17f7f9532012b49e08edf9e6cf0742868825aad955cfeffc7c825abe072213d1fcf3fb4ef5dda9800216b7501126e513f57c6fb2))) (B (B (B (W 0) (W 0xdd13242868db668a6801882e753711900058021622414bdb2c4b11448844512eedb6a4722f05d8429c4fde7b8a0042d0b674892088886d5b08624b412d45dddb4d450b44c4f3db860a912882625b8a020a10b06d9bcd1620b614a4a89b404b90db02b11444ba5084487b3b2958777703cb7753902a1480d0864824a8a020b76d09d8b6a56a1d022a42b474db80e8027409e854794f0f5455941a02825842d016e2b621dad26581061aa04834bfa7025aea6229820258aa7b3fff9e0828c176095822a8de507788e67b7e3e104bb144d4f2fbf981880c2430442c114b0eb0448002412cc1d62e104b5d1201c5426c13eec6240016489ba29b2428e536f9be0021d24088850815a25385ba7727937e37a1444414291a8a25a8a4220104b4dbe63bf6fc251111b55b9ba236ed4384aac90758a008a2461395a8c1560291d87ca7e3f92e94082837757ef7cfefe71ba0a22922dc52412c4189dc2d11f52d549a0a22da1235df1d220e4491527a3edf9ba2088aa55a60236c97f629682314db402528143144004ae80834c225100b75c349604bef85802d11542de5a6a99e364409b594493e14b004f696e7cfef4020908644eafd7e0f8474f37b88a8280a82ccb605aa62a10869db50d116ef09a0c4f9d91211516ab7401d1345105016b6fffe777edff78120b65084208890e6b310db4e90a2c85f01acb71441112a641b20440d60)) (W 0xc5d92668617189a24ceeed4d54a12228026b1375d73daaea74c2843a492a2a0028b66d5b0201459782a81622bb4d13d05a1211a2a576a335c1b2bf2116aaba65a052fededb5054545b2a20288aea9d4f82ef0d855204f036e0f5941cafdf7f28e480298f83f9fd7b4f826249452a28a228eab62d812a0148c442214142042a9676024348414800b6006d69602128021b693214556ca9088abbb404a2b6a520426d02128980b28508244a1b085492a0964c778a88b610292aa99dea3d21022c81866ec276878a94dd0116dafcee06d85a3a9fcf278a144145a85cba840891288aea96a688a0b62d10c4b62588c4f2b4bb015a72bb93228af0b61041ac0bb02d7c5301b1106b289640ca9bdf1d28882544efd47a4b6826f7f44e01a1014110141421fa8ce72477972d54a9f26e77c0448804582a2215046c0bb104502deb85aab9399dda2602168a886adb4250b9ad09aae802c49608220a14ed76ed164a99f24e0490a05852d92e4104447bdd406c717ef744242a62a920a225554441b36c54d8bd44494444880542000baca17580b513112251da713e51c2b8df07d888baf73a109ba24c5305c11204115803211280b684588826098072c9de6212b8d406683d4035ac97b27bf2819614d17d433e3f114487e8dd6d02b6a52a0a2211c416880558a0840211145ba24ddb36149b0988806d01b626826209aa25db40480da913aa)) (B (W 0) (W 0xc52d4d10b185289688906e43002c10682b556db704c43608d69b280245d4f221aafdbe0302c5168a0d2a42b14451b12f14f5a2de6e28f9fc10a1806d1bbf3b3d044110db6253040115a8de34db0215144b0a5abca94e0ad66920c4be4daa08925daa25148988a05a162add2f54dd44c56e806d54920a8885082c00310121428486da89164a104b2052444b14f3f9fb4e840262a1a6a2ce77805820513af9f3f7f940418940c45e88f67b3ebf863adf2162f33619622102d110092a886e09253d1022b044e34d94efb86f130015822d90822245d09644ebee042982b690764fdc3b44881445b4c4bd242a990e402413403ab674204442244482a86e02be903721e9f9102c9e0f11221122e0eb1041500ad4b61e1fef7b8258eefe3d05bd5008056c50e1112a412c412c891084a63241244a8ad624e266bff04b80041480449b4c49a7d2812d01898a4ca17e9f7df740c2498885a20901b09919d209d67d0f409100248158020911a84ad914540cb450bdef14fbfd13059588cddded2728e8ffacf33f3f11108a2460eb6c7d1f8050484014dda5a6a227c8cd8efbf3032c41ad7f1f8a0522046aa1e226ba03b1fc1b4af44020bf0758dc7b0262b7cfcff71e60092ca1082112492a2088082294a65d6a4b44ee691c82604b03b1f71006628748df43ec49beef8122d640156209820850b711d27681d802d5428d7bba100980581c))))) (B (B (B (B (B (W 0) (W 0xfd0f944a5409912241145b02625b3a459188a520a0655b0a82b26d09c1164c3bc096a0d8855aaa248a68e9346f1aa0d81658a8d9cff71e5a4acd815882e8ceef3d44241aa24aa2622980d81620b6048944be691344ca06d812c47a43debe4f51a42896225a2cd1585240655b22685bf7f9f3df3fdf8488222096ea6e214a10406c4bd12e14012c90a0164b13546d81e825dc3189dfef07588296504b3dc2e7f7f7bd8b2d44280868db368208546e21a244506cf28668af6db7ad01628100b16c09ea92868a080262dbb644104041b72d4095a04811546d692852b02550048a0596946d1358520e1115b1cbf2bddb6d2280144d1110546ccb0245102152b0a5dd9650049160e91241b114c0b634504b0a604d22a2ee7b375131df211ac042a4129df6d26d135450e4b2a5a8a0dc52d0936cc352bbf74214147d29e3de006c01a02ddb96ef26224504b07649044480042c89ee40888448b024c112a521e9e4b72e1405d0b6a5a880e82d1dbe87fa7cbe2f01c5961014a022364105010228b66d4b481510506c6c4b4540b52dd4425f37910e01b114b45040d7ed464855506d8188224270f7b65071c9ed259220a2e4fb2e11502cadbb037befbd0962098a25001037db4628659b8a828a6d2100da962dc1e20db195402c2b8cbb9a7c7e0977f2de3b144a0002dab2d8406c0102624b8814018d2d51848a54daa6224ad4da04aa5a)) (W 0)) (B (B (W 0) (W 0xdd0036b04e94df1d9a50f7d4cfa7779b80259494167996167dbe0d04b0400222b625110b114b91a648f2ee741788256a0991a02514e3ce77e2e703c11284229086224500b1455bb704105bb475a10a7782d6de3610d22488d85c281b0a1b0a2dddbdbd77bb1b0860a91c002902b65484d250ba4393ee1a5848d7b3054211096201967609962044200d11226259226209c542d5d66d1b5855492016220db114b87513a7b7f7de1aa000a40c2420625b12546c09806d21628922405b20b64a9b2802b485aa34445dc2c4dd1d8a54694b6dd27b098205626b28416ab50b91a02d819004166243b7efbb43406589a46ab67ba0aa1275eac3cf6f275004e416d22e8285229004b4055ab2eb5e20451110db12496ff21da0045a05a4a04780224442375d200a22016d49b090a68752397bdfdf2f453e5002443494aa20d896205d72df6980685508280b912e210815a92aa1fa286fdd3550828502414324c1b2df3b40149018cdef40b1d5fd4e95fc0ee4c9fb508212a9bc101145402408625bba6d00e904aefeb77c2288ada0207a0b41c1de9a8a088a14d0745b80650380a6bb00916e72f79d28008a2d012102b1b409882d11c49622600b8484a4db04b1004bb03490488889f710313ddfbb81ff1d6229222260db12c4028984980e11d3bb6b3e10c0b60db602b1d9445104a4db524424281648db149006327177f30158b654c012)) (W 0x82403721414fb0dedd05aa0edf97fdde292288a88828f242d15df86eb14baa281500b1252228b605205cbb150b15a9b84d4505c1b648ee5215eee4dd4dd10da4a2294091c09b31bfdf539482a2808aa5a282a06d91dc25b74b360114c9cdd8f37b02aaa82882926edbb2402001f31d28a16052d0e4f7f97cef0405d0b62dc40211bb44396e4241cb522453b6a125a6ec81d8f63d1f2ada92a14cdeef7b20143a5245c0e26e018275a1ce77e7cff70e018e650b90dadf7113052c09282820ddb6a4a234f0df93a06d2edf0696e2d3a68025408a06625ba220201662cd16a0b200e95b2892dd89a288f8f05d32d4be3d140ab1f6e4fb7c4f002c78fbde1e8aa280b65040fad6a60d45507befdff9c05205c1b2255155696b29b6641a5a00d5da9280ad884a11a8c506a8d802156e352ed4f55094e53b546976be773e00d416a0620bb1de50a5eebd3d5433bddfbb09c492088282a882a09c2544e092bb04d43a92f9862282f5da744b5576cb12b14d4405a010b48eb8df52ee10110ed14d2520fe0340249a56ff03a108e97efde72fe56d20228aa065dd466ca2208280d4bb65090ab74088d8da340121114b148922a900168a068065492958cfa7b1db420196c0d283884aa22f0d2492004488f4cee75304bdd1641244e4ba25e7bbcf072040d099f0960fd49c3f90806d0b82b60451a56b67ff4005500682cd6e40efeaebc012))) (B (B (B (W 0) (W 0x2201c596040209842489089192bdd214b4d8c0424d440bd9de10f9f944b50efb607e3f1f2042a4084588448804d5b2aab4f748270262db96a02d412c10d61021a14635e59e0ad1d3438448222a893b24d1f30152539c0416eab8432c016dbdcf7f7f7e3e0144a025db8580581728168825a2a6f34db90484347da7f3f9fc00452a88402c4091020285656912c046b30542b02c01222c14a1dd03445828423b455b3e1f0ab68d36df178a20625b82882d10482212224412c5f0ddbd019640608988db81c0121137c1c212cff70ec41262a1669a544d024b1188254a7c1b220591742a2055379e0f9182483a55359ef8fb4486e8fbe0c9eff38104b024a2be2611258a10b1a408da298878c3774f448908c1922268a7806ef80e2c4468b53905f2ad4e3f3fdf9b580f15a08ed62c25022879b7b7ed44f9efdfdf2611c412b450bcedd6892808d8baa50a60210221d2f626116cc13bbf0441a048e5fe4ea108b111c4fd258013a5373f3f512015111a500241028881588225051120b6d846f8f69eea4d1048442ad7d44d8000a10310224412114b7969ee9dc22d11c496081122819d86463a412c943451c5ee443189cf07938efb44956adff7000b905893280b116249b044b17187d81375be070211222927080912c22cf675ce87485104b82c24216209b545b450b4ee713a44e9b29440b16e9fa48fe7034b44a2750aa825d052)) (W 0x41cdb64ebd2728620b2dd84db4b1dfef1350630b1580524440a221d681d87a88446f7e60cd37e50e2c1148012ca94c24220404b15ec8a52968501515eda5a8869af936295822a82920ba11225feafbd0beb30f845822510420caa50a01e1baf7d4541154746b408416b6a50bea1dbc09251294604a7500aa1410b105880809e49212a86c111f7ebf0f91dac4307fe7032c045196df7b20912821d67d201822d8779f3f10d5543eff7c20b0409b5484484184244402b7944084944e55303d7c07a0edc4e41351777e02efef638050030500c9d01a2035056081120a0425c49eca7a0facf7fd7b937ddf092212208a6d0d456b1344b18e9d4c44d17d0f90dbf743d17eff01580096a208bb35042d50beeb09a01255846ae9c06b208029a4ee01a85201b110893685bd070249c96852f353014d807ffe7ec03d7f07360a918222242932bdfb04e1f97d012a2812916ca8b487ef50a5f3f92688488008e577e7c7f51f2a02629d01ca668a5cfa4e41448a2e51ae03d1e69f7f8afcfe811048b4e4130a8a546b08b3df9f7ffe7b08620915116cd99266bd9d8810112242140b516c4d05b14401c4b66d0b042c5b7a02624ba40858020b45b1a5092016a0b674895808886d23aa7521609ddc692a2860bf404fd7c99fcfcfcf4f1408289605628ba58a20a8d8588a82a2224aba6d4b15145124a2a8d84211ba0d4568237477e2f38128)) (B (W 0) (W 0xa5001620b63590228a8aaa5df22982705d02e1f6f9c6bd21c2fcb67c978aa0582088da56b61a77534500c5924b65b7046b2216f2f4e2de101b108135a6fb1d165af79d82124459888402946c52444b5149a81a0925c82630f0bd9612f3f96fef06b708a0b6f0920ddd4441a51bf8d0ef74f20162214a088244116023115b267980a2680a0a524545c4121100002c9080a5ddd28d5da0aee9848a402a28960822c402b140488a4a37dd5b9a144580d802455b1a80d816822828f04dfc6e63a92d8114815451923b048ad45427be7b272205b570c9a6022041b14400e99626200221d22e012c90a05ada442c41aded402aaa84b0b79e5af9e4bb29c8efde0b94eeeefb102500054d882422502c105b9a8844b4b51d2880d896145040a4a44b2a52440a8804442cb0144468bda1be1d2ad4baefbb744940228aa06d0b450ab6b64d22a2d80215c1a54b0055b105968296a8ae698020b62d4143112988402c500bddee1a880580b62d0988055a374482a5a76fdf0d1115a1764b1454340ddd406bafdfed3d15412c105b820811d20608881089f096762f4b94e46e134488a5748920b64094a25c13144cdf306ef026a25e124488009d365101262244880454d340025888b40b84089176d26dec4284622160eb042d11448a8aed122d895c825abd7b2052d24413b02d9def7c87604b55e99d00aa9fb40db47d43c44022121151f596)))) (B (B (B (B (W 0) (W 0x7f1f20961a3251e9f9de77203696002220444212257f6f01a2fd16a2de06e8b7f514516280d6dee321a5fcefffde878225882505a408a0d8b650a42042d4a4f6b44910a1a825d54e1b8a44c0b604515b283651bd37dee9a480d81211b18548006c59803469db14406c4b4441117a0b548bdb844817e77b828258825888ed6521a2964050431def0bb0ee76ef540101620bc4122c408874bd6f9a0202b625d03685f33b514b35ee77278a44441441b125caecde4211db40094851699786e63b51f486a280625baa80ad12fd8e8762dcdf1b222202962856a5c9f6de5236042cb923860825604c807dfece0742906f45f2bdef10658205604951e90ed412d24e10282121d33a504242a6a58896df43e9fcf99d20206297a8200221d2d1eee5f3f353512a2016006203c5424582206adb2220c1928205ec4e6f59a802122c5d09c04284a22c69b45daadb868a045116480097ee3645f6a5ba0988beb477775336102201b12d4d5054c41401b12d05458a824a5468b72402b62d45b5490454eb96de21a06d29aac56d22286a5b825ca0ee701ba058a058025524eaed9dc0be8d0389482892df43a50452111aa8ffd7f2bdef80eef7f97ca0d842842221450021d6507ba162432d01722921840adbe713c99f8a12404b3271f2f7408580ee9b1c28e771fdefef03c49628a0d89608c0db96829a44c00221d2c07aefa620da02eb9e1f)) (W 0)) (B (B (W 0) (W 0xb5512808b9db0d36d02052988c825261129d25445048d0008a00068d6408462bb4e510258225a42c4eede10a1ead20311eb7afefcb610a922808a6d09e8de855820620b4520022c90a0b5ed3614882dc4da2511c412216253c4cfbfbdbb0db10410110b1510946da9be09280151a460b66e68811495044222402ca187effbc012bfef7c20991a5888ede7bf01422019ba0f900c4483ce7be8fca6248242220501b12513144b02605b22882dc402b59bd22196a8b6072a0bb149406e99eabdef10145bfcbfc9542044f7045a2228160ad4bd21ba13145b130477efa15820e06f5b825c77e86223dbc94f411511004dd9b26d5b0020b65005b0b1fc16800e07007027dfbf44a09080d8422c1481a56c4304884e43402c9d0e048a7588daee71cf0728bab8f35d2a45d40941845b934d6cc91dc0c7ba14415b6f13805c284084368448089072019602620991002450a920cf52d54ea44c4f9422c152042c0d2cdd2581a810aa28088a6d5406428508b6364d502c51f64df904942220625d8058600102b135918248a53db00081d89a4841a4d2000b91a8246aa748c4e4e9a1ed7dbea708c8a4d20b51934a3ea1fdfc3d505488404224241efef4e7ff7e9f48c466f2fc2420968d72287760493f3f016c010844221aa85822d64e40daf940802ddf43400e14b1617a323f1f0818802d45373d101ba108605b808548104bb0b52112)) (W 0x882d4b41b9692826bf48e51b00d62d94ef5004a1085524eab669bb64bea7c24919a26a5b4f2a0ab1262096a06d64b7a7f2ec7b4f77210a22a8625d96100b05a148432488620bc542452a4a2ded14a4482aaa2cc442546b2f44addb84491331eededd504128d21089882d409485eaed5820fe92d24e41488a82fa12d52953eedd09a01a89d2855822b949b005885022c86e5bda51a8882853f6be897293822a1b4460eb17930a7c4d997212012c812515d9d39d82ecf93b900888d22dfdfcf0f9f9dd264404b16c4b2a0a2a2882b66c4b454140abdf122270d2ad9b8aa6df10299bfaa64b436092898208d6650928a8a020966d09a2589a8028b6544441b104c55aa7dbd2a98aa8d83e51c54645a4a8652389a051446c5920b6441122de25204db281683cdf3601455b424184489b32fd629b806509414b76b109b6540591b7d417ec3e9da245b0c64ba22574ba4f016c095862b704406cb16f4b10b52d4545056e4b883654b4d7d3d422cc4240cb12c59a2622203cbf29c83b407b13c002a9a4a108b121dd89964f01b174bf27a73c0ed5fafe3e446ca2cd4f011b2952814b12c4120096a0b6e4242a0d2551e1db502ce442a0f54e8a46a824b2e926c446c83bc17af2212abecfef1350504110db9600626b0228b61411101b0120f9a497a275bb74aa8862fb44c54611098ad6258988121068a976012812d1966e216222dc1a))) (B (B (B (W 0) (W 0x20962d0050b16d0b540480d04e9ba228dc128124f9dbdd90df89288a402c218a20b65b2028d625b2b70d15816aa136b5f7428448743940042c5ba28980654b24222ad6c0a8f4de9d850211b16bbe7bb7dd50910a2aa0588a02884d28ba4b75db962220b62c1144080a804449efdbb6245a6913510b041a4910503e01e57b7eb75b2a201620124030e9a581881021d25e88905432e924a8b4546af3dd048a10b14ca4df260ad1e90b452f50b626ee261501546c59028aa068b6007409724b20da7cf74241045ac0b6016a0bddc016e8f42dd549b9034428bd2d15d506f6dd21026488c4f62112dbef67a96a12c412406c4b885055921009115828a6fd3effdeb64d2aaa800a45416bbb242816a8420545454120014befb604a22e013adea6db056a292a42b15004aa10151110b52d019020e6f9b6cb1211d5058ab66d8abc7837006d0b40d912c412c5521408b6f5b68188a2812842402740b43524df7b2011144bd06e53456e7ca7f27b275868c9f9f9544415d7bbbb1440154b45c0b6944b03554400c46deb863b111515111400629cc6db6deb121114bf25022c061291448818808aab4db609c73bd97bb7bd7b088a2d448a08b7842251a02711108a90264c8aa4cfafef3b81eb7d4f4354110262d9b21001c0962502d63469dcb6098a2d12441041cd2d1b542f5ba20ab0e5db44b4114391ef4414542c406b172006129140)) (W 0xc031b0102102b0a577df291114dba8a1020811a8a4881445d5920411621ba80b6e278810dbe005d3bb77b78da0a024a02c0b9425ae6d6f09224291c295f616880451b12c8142a4e865ffddf7524a88a041a14468b610a100a5086d8052842648a2efdd360b118a50a468277e070c101142c4ee001121113b1121115360d842159ddf7bf601224288d889082162222a4bb1b0aa69862211e707e7f778fe7c201608b62408918025416c1d800412918402902e342840c92e1480d264034493c9dd5000aa6cb20172c9e40ed8bd7748927c2090005b8a08055a10a1891288018acc4d428406620221822d95900e04d2bba72780660002c46e80080dc441c4002c7317222482b610b1a17402d21b0894ec0192ddbce7438444d0162236940e044af64e1853fa7c7edf8114454bb5a622c4521c77924009056c42096c02bb93283641c6c38728c53ffcf3f38112085102ba3d10a2404b0c204500b1d46ea15aa025947bdb7cef811025a06e2823cf87327e9fa8542754461039bf3f7fdf13416c21028e0080ce01001a28b43b09a0b600b5000d85aadb00d085a0c30d418753df9d1ea82468a1b69d806806a08884120194ef5ebe37400d88a44c41b42d3f1f882428da96cff7102510ee40b8277bdfe7438450a2000d40222a296f00802420512589a52224225214aa6d754a20412c89b004d8d952254a5149e5f7444d54d4ece7e7)) (B (W 0) (W 0xd51250230db4211a2b6a482806e59204580105b583a81a293a05882d64ea7920b4420548b71772a0a48df7aa720f242e4ee3b9f28a02002b110a1444b1b4828128a14c1689a4f393f26a82d44604b0af885da3d056c4be125bb87d0f950a7f8fcf71315ccdf0fb000b114b52622540258600d11086920a4613d14a12a122a5251690f244a8748773ebe7ffef3e7272a52040022a275bd2588408834512cd1ba09d1f3edb61001c4b6854884da26822245a54b412d7f13d54db84bb93b51409f2e412debf68408258a2a9be89e881694dfa67c071732fffe9ea0a8e121f643d1f7ef0915ddf9f96e2a800d6adb124422512288444cd5bbc05209404bed3ea5406c3d10106191e9fb81854052408a48802dac071222810a6cc92922effb9fffb79d80d8f27b774f1504115b16021210512c89a862218a2220162254a482d8088a004b72d35dda6e0b41541410608104a91b8a4994dfefb62dfcdabda4822aa040b5ae176229aa504b82d6f3ed060ad4ba7cdb06288aa52a5390808d0a6a2182ad972812b03444b7bda6aa135820412c4190cbd22eb06d9f8880655b0a0a20b62d412422008a4409e9268825581225dfa52058ba8190c86f6049bd17db213a5d7717588880080189225dad2920a0d8022b4a53d244c50d3f9f887f4f0a20521968a1062a16aab622df7b092099828a629b374463a1a2a19004445eef105df7f37f)))))) (B (B (B (B (B (B (W 0) (W 0x2cb56fa9a2541401a110a34902b6400b6d12b8980084243a90e840c8c8871e7ebfbf75db6e09b10425882d1114db1a20b604155b82102c24748a4a7a8a7af87d87e89d4f54d70d8512a01000b16db16db101a2088a6d5b0845c56fdb00881a8afd94f97402620b1101b1250262d9b6860891a058285214d0b634144bb14a7b8a0058b6624b50c5020554447a0bb101b3b3002c9028b55dd3265225e90102da42b1dd6d054437159da200afa1eefb549feff9104b0f04145b22c86d6b885004c4c6b2448b404b5bda448b7580826d5b51455b806503e82dd0c6db7b8a4491a0251188c066cfefe70364820c506c8140c5020091ca860ac4429b3b6d9a60df3b4101b46d734b4ea0edbb3b4504b06d8900b62520b6442c11c8b76d22806d4b11a140bb81cd0d10cb5214107b81622991a9d9f30d406c81b6a1268a7d4f101bf94224a02d7d9f8842b1e8f97d8a28157b3e9fbf4f5455970268d912b405880c44c8751d2241b42540d905eadafcfcfcfd001121b69b06c809026c21025949f21d2244ec869f0f1081a4176209bf0f78d9072fe5f7dfcf87125512012928168ab44b105340f559881cf9344510b3cb124510ebb6cd6e9a023005043a442c51840810db428300698a52ecd8bb53d0a0dd0d401122d96e2c1445114576a98a8735bfbb2dc9bb0321c085840ec5cd43455a8b04e592db1e2a7acf87289688004ba8489b)) (W 0)) (B (B (W 0) (W 0xa488880d622142248825c002294ad35d8aa048b0746b031489868858280adcfcbb9f7fa729a02215c412c002092295e946da2d290a82c87659b6a408608150cd6c91760116485551128aa08a6d5bc016daa4082a0b942de1bb6b3a15c452150481b7d82cd5126c6902422444a224518c93cf770712114b55016da12e09d8d2cd261109026f5b40eb5234b04028122251d2f39d2a2062db800826a196c276f72d05b004587712c042158158a24b8885e85074ba0bc41a8a4dd4de3bdf43045d12b4860aa4a885166ad37bf7be14152220d27eb15ba0d88a10b10111226aa14d442e1431de43f7d4bd5b80502ad2442522c22d45ad0d5459706d6f0314a05de902100bc51a22d5e69b2002622112545bb60dc44224a2dcda75b70991a0a59b8085f09d208858f2fcb6a520baa985f6fb3d4488840a11b536149b602beebb4340130a109b00506d5b524345933a50e9d27b422460491144a274215aa23641eb9d22e3fcfefc0306801260dd89020196a8267702842250ac03b1501540da05a06d9dd2da7b8800e9ec0025706df79e0f10314470772801b144884ef610c41662311dea7c889e88aafbfdfdf70642452a2a2282b66d49918a084851baa520521041b44b7dd3144141742948f72e248875bedb14c0924ba0db4002a0a9a5ba006d53a1e940b1800b445b5af8ee9bb0de3b11e52d54e4e2b6a782ca65a925a058da930f)) (W 0xa20d91088ad4c3b78922aa2dcedffebde70340b96d23150576698a121180a158da2728df63fe02b1549d4f05005b082809ca2108df7d9a1041246a71e36f890426887c1368c92716728b130a13d57f3e90f951090860c9f37f000c04c5d6f9fbbfeff9ef4481a048d4ba5ba0462cb06fda909d4ff1f71d026a419aa01145450a282012a5812815c152105b1bb79b5e97a2d36e09b1515045a2d88aa00805c4b2b1050851b125828aada1a0b6004bdf3744ca267c5fba41b50522412c14298a46aaa4499b888a50b114e49674898aa502b7118a2802df4221ba6d02d2958268e7bbd410b140546c0914cb526d44d042c936d04636df89a8e69b720788bba17cef252a962a6a09c44d355459a24211812258cfdff74e99ef9d2a5a42b15410edb50344282dc0b2799b2888d47e6dfe6ea22210001b5b882d9e2410b1a6def905626d02b055eb5ef90011aa482228978a24c28d244a0dfa7f49decf5f20d6657c689f9fef5e882562812a001688404bb76da18a80b6506d01122d1d02b6ce6f5bba5045418422514da5bb0462dba83455506c0482624bd11041d916b6a1d889eabd07580808400804d2402029a2a4ef371125a840fe7e6f600b681b89004824a4e78f05082c4d7d719b28da068aa5088a509162da2df5f3e9df03815b8aa5898af8bd77b7812a82685b960a8862f73696868a000b44230541b56d6982a8d8962a01))) (B (B (B (W 0) (W 0x4804459722ee500911555ba7f229ece4fcbb7f7e0f11882d450045b474bb250a8a100922a61322f6b64d44d4d6edd6508508208266b36ddd16a0aa0528b600cb5239812782d8b294f96e0350b199600920eaa6ec926d135404145b283abf0da0420155bb262768bd9f4f0f5584373488a0d426ed7cbe21625b8058b37817882502a88a6d4b1011506c5b2282d8625b88a52f502cc49203155bd8a8bc01a82d104b044420960296aaed5e282290606943dc37c5770022d12e112df59e0f44280d50b82d505b3a805b7e9f0220b68580ea2677a8eef7f96e880490a29750022c8688c503d4b604c41622903615b70721420a5820b461a124241022444223b5438424a0a9f87cc3f70d17b7f2439dbfdf7d4f94a003a4a0ad7bf609201768893041a40888d8259402510158a01658aabdeff10462a9a61e0891680d2b6a75e7cf9f0f4428c1a408694fb0eee7f77713008bdbfb9210b154e2cf0f10845817225096a2862d415b74bbfb2e4085613e1f4cdabfef4e7a3e44845822aadd02aced361472a18700eb699fdf402412155227aab9ff6ea87c4f412022ee024140b5db4251756da76d8a800466e942b02d6cd082b29da8fcf9a1908000d8b62511144b1481b2146d17b25927d88000c087802e8110100788d036010310442021d1f3812548d89b245820b6004b4088501ad2098a2580a4bba607582222b0d0900e84c41d22)) (W 0)) (B (W 0) (W 0xa809e63b35964acd507def543b4101114cbaa422228a2d10a1748980d8020b004be1dd6b1aa858880662a9320145228810a34d072211c1b6743ae6bb2122a02d00de17bbb55b0aaa080d75078a2d109569ef6e4f11416c8144290860dbe69a701848045bda0df42682ec85222688ca10257b8af97c7a0f84508a440210116d5b0340ec7a0196c8f77d3f4063717e7f9f6a9f88045001edb644a581a058a265cb0b4410d1979a3a504b0008a4bcaff31d0258884d91dd6b778088229d221205440c256f26111150c2f92c64165a27a2e6e4f34b14c0b200198a740e116801129144209688402cc1d2266a5b07685bca2d015befefc3ef1009d89260ebf4006c89000b8434b04e104b007048a244202082b46b3ed5090568d44bc044804082928088216280483444a209c4422ca41d93a4ef0311a9f790f9039080fbde83c724c2909d7da0254448a89800b014f640485149cd9f4fb57c88909090e44020160af4f2fbc93e41406c36540924523fd413a213134f4ed01ff327809680a248b0ad032cdfbd24c72142841660ef94f68758f753fdf8ffde816c8248c016a810db0d506c815822a4ed402cc4f6defb3d442c000436bb8d10105b8a065cf34d4404db429ace2788a520b0106e6aca9da25aaaf33d112594a058022c2d51db5044020a11d55dd7442c81ecdd400462a9206221022d0dc56d032c44a2a1be074af75420f2)))) (B (B (B (B (W 0) (W 0x36323d151182256081a8620b0574160cd4badba5a0429dcaf1decd132596800891109b5301b1501501b7406ddb44b0254ab076dd6da08aa858a2207aa1ef12df268a181245a248a2d89c8822550662a1081589701b446094e43b6d8a22dc42c5427c9a7293a228dc920022b03490082412cabebb50838805b640db50440b403df01df7f9860a045b6897daef290f45cf8722bf0fc4525004629b6912b840201d5536b051ef4e41c592a880820811a07469b72c00b16da30ae82d0d550453eb40ef6e53545104c4da65a140445214d9762f41880404dd2428d79d6c0310c90eda921b08010be94541ec2c0466a1ce4333fdfd379002c7f70f44eef70e006c8140b110ed4440ac73ef6e0081d8285a13b676a3b65440455d80dc42b577a972a1e8748242de1bd411aceb40517e0152860834415492c9efcef7044104164ab178770b105b204549bedf0414f1f76d828680d904e116d214dd7f0f542262a988ea98effd14bf4f4013d002b4033d9feff03d018df76ef7fd501044132142da6e0920221622a4f321a235fffe0e91082acd48fbf7fb3d00112a0148db86a0483494766b4340086289044b4f05842012d51a8a4c878ae17b27220e51a00411b4654b34112216024241044269b726b0136021164894b0557a9fefe4842280d8560832e4dd06a22e94a8369d240062a9ddb7851c4f40a4ea4bfe447effd00022d1264289)) (W 0)) (B (B (W 0) (W 0x5d8262ed80409a88086b20b4647a62bd3bee7b2842812a80d812d1daf6261b087cdd019625a2251093bbf97cdf075a0814484028928bf65073a81000d92c410baab0d83bdf042011d1810411a2801212111aeabe63a2fabe0772bc7b80442244cad847eb21283e50caef43e0b65431011ad0c47c882522d7f3298a0cf4f7f30940804080040225344345a2cd84486dd2e8fbff0005b024ba21aab0d1dc26dad27ffc3f7f7e60a102282402b725ad640fa5ee5d02922f80e17b9300b72d41b443ac27b4ef29880548441a8a006c6d43100d6e0948aeffe4bb812542094811454ad51d5a204525892012b452b627f7ce0792213ab0c49fffecfffcf9f7e9261501d125548420b6502480d8b214115144d4b26d4b1451a4a05aba541495b654142ea90862298ada6cbb1314a825d4d2ed9b6edb04105b9622228a88e8ecb62d1154248090f46cc374298270fb8558a0cabb6d2a6003962810b36c4b05d1288a908242d46d019644448892c0b463096a09d36968ddd912d12a340222421b086289a62000882d01551528b62402620bb0402a0a8805b7546f4b8288f60562c12dd50b2d699fcaf89d0e112036172adb50a54c79ef6ea288685b82a5950d4ed2efbbbba4801495402c35c45277dff2960800088aa8d8b22dc012b50996dcde2d145bc44e8090aa02b60462931041a4da025b87802d449c8af2dd7b3f3f4014c0b66c09)) (W 0x22a8bbb1344ec9adf01b684020089256f220270c9ae0bad3650d18552a458fef3a9886209b1a580522c015244f2f7f9e743816231f90440c0b665a3daed03b1d8a1aa0582e7ee0160c9140484ea38031450953e0210481922455114845b28a0bc5b28e8ad5301150b918044dd050a62614d512d76be9b806d03a21643a4225a7afb3ec036007a4048f7fc78fe14aa4854ee53406ca3df4f04b1840891a224422d692080a88dc8cedf847ae7e3fd36450440581aa0adbb81a8052212844429dd01d2c6f99d88dc66601d806d014800ea40141a4194d7fd9eecfbfc248a605d20044b60e6e47edf842288444f08184834bff7f5fffacf4f24e7f7f989283642140991884445521449142928bc253d104c12415bc285a24375723e5154a83141a8a432548ce69fef9da822459150a422968420b6106c0911084911118a14d034016dcdefd28b70db75a8b4a58a4d2894c79d0404b64c03446bd60445aab437056b125820b6407e89a0f19e39317cb20f653271febe53402a13445a2f818aca429b4a0612c412409784e9042d1022a4a140974ea4273d012d7bfef9eebb898a4a5529a25802554445a0a062d93a45406ccb872a448a42046ddb0800dbb64540b140a4dc21ffbe004b7eb7041b519500c0022ddd50140175ed3d9eef02145b2282aa2548f3ddd76ea0da8480604b1abf775ba0c0fada1d8220442896def77c3b15c0))) (B (B (B (W 0) (W 0x8536b5f742a4ca2108976497a5cc772f151481aa1051d00822bb2d45f86e808212b9402c11f3f96d0908050a6a691a80102952104d5150afe94401b0a57c270788483611146d1214c196324474beefa7872205d104d96ea0685bdfef0120d6eddd0d4414118408a409a0b64442a4a66eefded60df7402402c542812088854822100b450a929bdc268a14d444be095abd13356eb2f9be10105b209622ccdbd0184954f2e7d70658428448932052047a9f0602d8ba6d727e77289acca7284291a085002d65be6d2810115074fb25d8da50814a04d1ebdedd404b7a0f4528ed54e7070cc44224f4f2f7f714451045f22e11100a14d4d234002152248826aae944917180d842b0353fbd0364bb5d008a8562a99ea20845821642d1db86229436d57d821808118a344442df3ebf7728b608220405107bdb9654a55d88509fa5aae985a812016ccb6fdc438920b67dbb7b52402c046289a825aa6d3b0111b52d54a48258c22d442dd0208ae8ee26f86e28815e287a7aa722a0a56caa80d83a54fb76a9a2404be1db541494ba85bc090daa8420b0776d7b60eb3d456da120b603b1b5135062d3febea850770f5542b440a4e47b60c13d442de1f99487f8f7f9145114892228962d5d2a12114b0828b64414744b13458a88dc5215b9b8a1ee3609221449502c2182d896022a51506c2952d826406c0160cb520424d32dc442a408bd4d10)) (W 0x769752f20d00b11454250555e94dfb1e02e097759d80629d4f4014c44222620b6c2522b0643b9ebfdf2142402e4544418ddbee1da8e7b7b4544ddf717ecc878222aadb168a8d0a88a500166a13b44ea2e4de0b111384d9fceedfcf4f40440aa07a09054204556c5980044bdc60bce99a2217a29308b68d22a26d2146c2eff309205d88908674eff32f6d22d103db520ddb50048e4d44542d43100b2da1b99bad22005245a5dd427494504100f6b66d046d0b2c1082897a37f6408814dafb1e22102913b010091148692055e24e14db3b418808015b88a50d2c04b185684914626f771229e9000b11bbf43d40456a28f5f6bd530099400297142de5740364208aef1475ef402c014513105ba8223450d1d8531350410222705b48c28dfffc10690d100bcd7e1feaf9e7e7cff7c5891325f30fcb7fff7ebee7ef4e4550410404db962d5445aa282896887d4fd22e104b51295beadb0528b6650b0541105b2228162211d52e81204234e43b2152a8efbb54893ae98628842b89880841b06d1ba162892880347497a0da3af44ed0f504e93adf0b9022d0421320edf94ef16d2852190abe0961021687f0e40ec0121501140948d3f09f0f01cbf277a03ddf81000b10d2106df2bd218a25001468b72510044b60a109f45e5b804a487aaa20f24b1579bb045572fb4e999f3095f70148c0d2252211e9f9e7ef13010612840a96047859)) (B (W 0) (W 0x772076bef7756b0800422414a8a2a1918669ba5d3754590222808522b9ed96685f2f50f389ef214a14f6624c84db3edf73277eb74d1515c01605b150044440ba75dbb62d551011c4de525140402c416db70520a289221075a188376df7baa608221504c4b62ddd809a6f0a0002016d4db50b1d2251ca5ff77bdd1d029a25208aaa6edb5a13045191aadcc5bdb6d305969690e7db001b810d2240642288146d43548844221121894a0aeaf4441105b0de965410f9842096a282d2ec7abe270404dbb62528962096404de2783efff99e6fa2802ab604b4b60b11b5502050096ccd37902a85fae7f3bb9b0a9beef4862a12e125ceefdd2e04516cdb0858a88a8d80aa5411042412d096bed86d1b40d1442cd088da7a4d1504146d92290042039008150bb064aa2899fcf985a24de142a1d8040ba4a8b45304add8162a49504bc32eec78df371045ada9efe1f7c1737e4b1101c4968888aad8b6258825145512152a282268ebb6855893a22a00b7e4b650d6544510d41682a29a6e4d040b91efe454987d3749155540b11450717b1b5de286484124d85a20510285f9fd120836a613c5f6ded7ad49b7a980624b454455112220b62c4b55402c1110ae4bd92d046d29779b762982a0dab6a5a0d84801e535896a81e81d82588225443a0120b6f7bb170acadd02cb462580106d062a51f79e76a2e27ca70a6a88bd3b5da2822d1b51b1))))) (B (B (B (B (B (W 0) (W 0xd812b06ce1ef7b6f8902c112411162bb00299a0028e6bb36b9ed0b091021f4760d84ed2620c4c242a94305854841a41abeefb7fa7c03180828b62d00ac09962024dd3554d82550080215443a0e5428a4a410ed26440f135d6a841053871830bf130862f91e8752f9a99e88b63fff0152419150a15a92122a424f68b4f4fadf9f226abecf4f0545364b5104905c20201169524d1429406cebdd013ba67e1f82349edf03b08d14102291b0a53ba9085860a921f6f98416a81139ff04aad2fdfd770002c4162214692828d650400a304084361d222241b135a141898085b55b024866a10004d606521489a0b4ad591391280b910bc43a45bd773710d502d06ebc1b882d90a2b6db53502041848448edde42a124022292887522205442a5d38980442411eb4440583a2188c0122c95046d09114a88649b38d013fa7fc9e7f3433ebf27a86c81d0403bdf89f6508abaef3d40a10422122211600902c6e86d49540491ecdeb6ee40a0522622d144444424aa58205584d822826d2b108a25db13c040b07c377a880400cbdcb6005888d4764baa23a812a27b5201c4d6f67d20446c2b092211df7625016c5b40248a5aba0596c8cdef3d511501b605b1d554545b873a1414096221426913dd814489f7decfef034102a1218288c012414d25112dd5b20f2cb4443d81d08d8408b0d0763f1f0849945009d5f689c781d27cfef98948c442)) (W 0)) (B (B (W 0) (W 0x5402d56259931a58d6a46e0321e90e84488854324911ea383d114459de17a26ecae3217f9fbf4f1414b08570032192a025f1bd13c412b00542241401d600eba413782162dd90f99e88680b91b221d21a3e7c0f55f2c4f790bfdfe71391a29288fd44fee6ef4324a885a8408824463bf4de898848b4ac8110a516a81ba2d402dde9818a2adc52b42ee5cf0f91a0d8023d40c51244667197c8b6cbcfcfef0e2502225244b104b12c011162e942246a43b0045d1302968ade84dbee10890045105b1ab2c90e950ad150c0ee938828d29a8005e3e0fe9ddcf3f9f9005134500196160722d11995ecef0d4b008ccd9f88bf0e919f1fa22dd9893abfdf0000152242ac4b14c012806b961029a6dd2622b0c0f740289228f9be4f04014ba1d2f65450ec7ebf1341042c51da66f924880862b5bb85d84a0768e921a2d6210a8a4d7e9f7c27a0b1045088da1211140bc4b2266a14109110218d7b2f451060a94cb148be17a000da16602162db1029825880250958881495260165016c7011df8624d45ed4f71e28a13829f03d44c28416f922be9bcfa7a8f9fbfb1490a2d2805b2892cdef9d08c2114084b4bb44101a69a477012211b06d8162eb102902960494056820dd9074a0846a522702ba0434d00d056cf70ee91e229590747b5acddfcf778080d81290a0a56b82004b65884088b42112109925115ba084125136895a2e2751db7b)) (W 0x250511b4b625684b05157d096c29a2aa978c379d8820b759a826e140f678770f152928023c04100d36d07bdfdd96a02d5550aaf6a5894cc2298a7c9b0262b5faa57a9222e2affde6f99e88aa599c789fef76b705155011a2d858bb05160a8aa5828816825aaa297eede22d412dfcb6952dc5f976a9028a8d75a122df0d542a016d9fbff33d514520620b110bb1406c0960814034408258bab50d844ab66d131541450280b6d86d01724bdb2d05014b88a28222c456aa34c042041124822dacbda9b7058850a48860dbd22ea180758005624af75d284211dbcbf76e89022244da751a284190485184366add136d0489a8a714bfefe9df7fdaa508a28222d0ee02b4a5bb059600a8d896802a369a2e510091a085da095a872adff74bd94850145b2870498a9bdd854801f4a494a4a254ecf321dc48ef1455ef44111514290aa86d590a2a12108b6baaf2bdf7d26d29a0588262898262290555a0162a24df389fbacb92a220287db72d4b00154111d26e5b52df4bdb40b114144b11512c452c5414818aa58016ba090451655baa00742354de51f9b6139da8c2757103412520449a88ddbb25a08a758920b644d0b654018990a8f3f97c13225429dbfcfbde248200a2650bc94deeb6406ced52da04450a682c89a0a26c0b11445414514191a83744d9ba0becbbc5a6820a2a96a280f46de05877c954801441ba4469831bd846e7f7))) (B (B (B (W 0) (W 0xb424583a4bf507484412919088684b5409209adaf94e5481d27c4f51f8fc9e0fb04411b989dc5bf9ee408884488040d77c32bf0f45a8a6fd7efdefeff32128aa68db4211c0db1211512142fad6249b22820891766b5379778800625b0a118825880512b8b4096281441a4894907420a4c1c4f47e7f9b2a805820c192ee12c0d65bdcbb430404746c5ba2a8a029dc5d28ba89206a6ba82016dc96a0e9de098a65df1d20dab2801bd0dd042c9048dffe4e00c12fd5f71662dd530411ef1241226281b240bba51a8a04b544c0b24eaaf64ede09b2eff3f94441b154104b04502c1409320b4468cde793b6b117206d4512406c2942344477b7015d8a12ba8beda95afb7d0042718895ef2ebfddd6449180d89280d812222a8a288222412ce5f8eedb16586cb385a062212ab62640140b91c035b4b20d114ac83bde13016da227cf3e10baa838dfdb264a100b550422a44d0a9bb60922968a268828aa2d15502cc012260dbbdd0948693cdf66213645b15084d6891a4488c97f7777205431535454b5b88122051024106bbe2736a122414065ce379022040bb4b4b70958a86ef709b040419a80104b692adb4432df13b1daf3777752a2a02d41fb651fa2b6844bd49db4ef3d50a40822500225ed964a131114a880d88536bb0580d0861211eb0620045b82d61dbabb7c1a0a8454054528680d55b4375054b1658bf3dd4e824850966e)) (W 0x9d888222c446a222da9b04b0759af2de8922628108250212c056f425d1ba094836a102899aba9deffd292a8a8a68044a80080d152145b8107553dddd4400b12c11ae6d2172234017b0dd36052c89e842a5e92120d1ba04249be47dff7c22a820088a8aaadaba6d5b8730d0814002c907026b1258934c8a4a265131ee142993937fff0034510422104b60b64d34440b95ec78e7f3dff7095560a922249ba2f7928822414545521145b52ddd4085a84a54545b20a26dbfa41089c8b77628d6bd9ba25888a58a0455918a9aa68852df3594502d89a875bc6380b231885e7bef104060092c29c85982b6d0dd506dddf3898258605dec8d2a7f07225111848bed96209622a2fa7509f2bddffb4e8a08016c6c4b01009056765b00bab12c5010745b4bdd6d8aa2ec422c55012fe1426bbeb7439128c05012a90882162254e5bb2c94f7bd144103412c5554106cddd6f3db140449f6bee1842880b205ba2dd98d21b64f6841502e145520b6046d7d819483f82522412c14696fc04444100b2cb0ee442d81b8fbf90958028a2f5b60692c2d0b494ee5beefbf7f3ec0462a2008da964002482c4e543a24d57b87b2102982ba2c05104b116c5b5f6c68c96edfa66f1301004b90daa6868ad475c8de05021beda68040805450dde24405e5de7a288988b634137117bef710b144c5b7094484f56e272214a134402c6b208ad8fefd3d05d116)) (B (W 0) (W 0x75dd74dba689a022521182886d8900b6a53d44c54240b12d1d41a3a42211c59200625b1aa21010a9326e2a120414a9320e144b5114298220b62d01168804c5d22d1d5214810d62814840400222459779af59ba25144945408258bac0029160e912628920162251da2582622102448420b6ac97088a100bd1241cefeed28622510904b104016c892688258220b62d059128d536c0da6d13512c05c492089704ec93268a77ca1d6071f7d4e2de7b822260eb2e04b10512a5437abe9d6a20422c148df99e1a22ed7b37298820c26ddb121122100b11db042e35d38920aa96c876a186a84ebe3b3d44f2f95445441182d842844800416cdbb6282016a24922dfdd4a22104b3edd76e9212a4111c4b254b44b110a1404b12dc4d2868a440a88402c5d2002c5d24445020a3f5b0008b19413410462810425814492caf706a885a8a6ebc00291bade402021522681eff9f99d8a80bad73654be986e13145b2a209602228ae46d9302886d5bf7d2292001100bb0108996b6810869bb6d6b204141910862a12214db268aed6db325a080250862a10481944d046c0924a02da9a2a2ba50a8418474b077a851d47ba70389a44589a8d8f2f41e60890811d206525125dd3dc012458a58bbc92528168825015b60c1b60df57edf43c402292acde79b8592ee1444a84a805893f3df7621022c098a22880aeade1201b110df09dc9b881a85eedd)))) (B (B (B (B (W 0) (W 0x5154001010d4db82bbdb962822d8ee7f4d930a8062db1628026a818504402ca47cbadeb789e4f3f70b446c091129805aaadb148d504b54bbdb1b8a08826d0b91ecdbc6021122054174b7b40910956e3e90f9edb64bb1540b04011ddbb606582044884cdbd5f4268aaa6b025a4134204203b0ad24bc7b5b20421b2291228825121011b56d59a8d84891370d45207a31ed54502df896a813440572bb7d4f4435b9f70722485059c0654d4526ef14d5fc49016d992d5595808add422d403531762242242a3db07d7ebff7f94e11d52d11150515d8da4e80cc52d4da8497686decee01229ad032a16834e10ed842ddcdefbe77aaa0d24b4541c5525441794b55b6e57befee10145b0296d822115b004b11a21a0980248a401b0bb14124684bc27d7769278000f6da54406c8948860809b1f30b24e8da207a7e0315cad8fda620442a58882a51c042aedd1074e89dcf2f1095b0f3bd4f54a4a0102958222842ed02b57ddf40a8d0810daa04adddf9ce9f0fe40a958cc3cfcfeff3dd92a00110221089a820121134b62d41ade9b6740d149482a84284056aa9f96e8abc4010458a5aba14b0d835055eafce776854154400c5b20570d9024480ad5da8946e60897aed7cef2e111522452a8aa80051b8bedbb65001375b228202c2c65e82d83a45c012a51d4aa2bb9b88ec760008dc8d0c15c8ad1baa4d51ef1da24a4b04661b444a722f)) (W 0)) (B (B (W 0) (W 0x6fdb52041101812204902802b10e450295d87c43a408685be0b340b6dded044215a2fbee04d7031128966a3723288840fcbe87420458204411c49a4ca5f3bd1b0062eb424431dfc93b40d151dfbd6fbeb7844841240062b624a88a8065a1d8801440b0654b406ca9524daab8eec56e5ba0b42cb4e9a1050d80926802ca52841225512088259b1404b12dddbd40405988b58180b2106b208a648280a858682aa8a0a8b679db9610c5d693882a5245412c50b2dbd2252088652928b6680915eb441589020215118860db02eba1ec26005111439100b12558db9e80a8ddd60491606902806d63a96521c6dd045b02a22e440bb90941acf9f9d09dbf434404c5b6402c416b1b882db0446d206277df9ba02254ed6e2827385554bdbd5314d5b6225144450008886d0196ec524489f77c2045d1f9de0402622912c4421120b604621ba60d116849a5ed14509634d4e921f94004f5e7bf272228500095da7d80969fdf21a0a228d650a85aa2f67dfe0e383f3fdf0014db0275fb0eb0004b773e098a9074be3d05402c450aa296d874480f447fff5e825c6f02455f2822e4042c45885450a9b64e54a68754b9f7f27b0fb49120826d0b41a488a008dd81f50ec016a82c51dbf3f151454590ea04a9defb006c0bb0058a2d54f97df8ef5f0250224442b10e9128b63b1f22eafc37ee04108962db1303c51244b526526543a420b6042488)) (W 0x494422684b03900268c96de9500800ba2d41f4b5890aa04dde090488a65b00dfd6fb1ba6814a5451ae6d22221628b6445000a0d8362012516ef9de8558a0d225d14224c021205dbd2430810894044b504b751ae213e41d48030768cb7adb4381a8c2e47e3ff92136a21201c01a7ab76d0922761300a54b199fef214210d1b6259c06708b0d55a80854408a74e85e2837108850eb12dd1d825842b1904bd70e05b19a20baeff303b140395054b4de4350b1404121960441db3a15004b605bbb44d026b73d502c104bd85e0266db888aa2588aeab8e713451145c56fdb026ca3ae538a2243a4a80456a8e7e7e787d87afefc5028b60011b585d61005956d0bdd0484f4e4f31341407409a2bb50042dd52aff761ffefe89a2dd09964cc4e7130410089144e1d22142b55ddf374bd15228a5ea0eadced77ffe0942528527825cbefef77b89021412815024140915098552125149c05060892645158868695d9b840644115da20241865adb2494a81222146b08080ec4d67b93a80234285088a02d516c3b75f7368403e43b4911b1a400b725c4824bde240505625b025189685b0311eadd0050b56d4be55626f9292a422c81235d222a655314b56db3a1a5d6745311a9882510a409a02dc9d10b2d951444a2d6a9ba6c025041bd906e63205a8058b6641bf70e55b5de64f2c90f044a42241409001107221a00a21255ca4391220019))) (B (B (B (W 0) (W 0x7071128b18aff4ec5f77f460034b625223b893a45c0d649ed139fdff93df95022828a258ab581a22a52341505b1b1502c554444ddb64484dbd222884ae3a601ca9620d9b4bb03554954b1244a40c5b6852211100b2c4504105bb66ccb5255345104b16c212a1662012a16808a75ed02401441b5d1541b9da8633ebfad59a2da40ad6ddb0d55a40a2a282adbb2a5826223086249400189d2a5d9924bb7a5a880741ba908628928760936a0b60d4448d7ea6e17a258724b0110c4b68508a4f35bdadbb66d525105b004162235e9928a8025b010a9ba74019625224244106c0b106da277a31aef66d91a2a4200dbd812b5a4c0a588088abe2d45c4b696a2e2b66d3714157621ba896a8adcdd4b282a42c54640826531edd2445524a88896a5da96628b2298208825f7dd84a25aa0a596bc53ee6e5354541541118804c4b6a5092a96805405416c4b7a20052c0911a29ddf87283682806d97852201d0ed4d506cdee97db7dd52445900da58b614dba6aa28aad812454185dbb2a582021112efab85c8eb2e41042a1415110b1136aa0158d6de4b91af1ba2465314b954ef6e8844a8026c6b27aac9874849be0376e41a17a79baa280022b2b7355bda121145851781587e2fcb968aa8056229802e406c89deb45d8a8258a82205b06c0902b625402c8d8d3bc48681e57bbe814025c69e1ef6dda5a21040045b8285ee7a6fdd0050b6)) (W 0x742c04c4c642546d591a82a835b4bb6b3ee4f701e8b105e350024844da50d121026c090809d9f77c7e3e14256fa2a00610b12d4582a01b4d15f99e6f88a2a0aa650991a06db6c9d7fbeea9bc038112f38928208065c1ada96f3e01b104b1108005026913b150b414ed0656da0e90883410110b11884a99ec50c984ea50cff70475bc2922455254b2ef81659f7f7e3f9f028a2d29886229281295a60bb110b17b4910cb422168b5db250501e16edb968222995e22878a802d101d8194ddbdaf3714d4963cde1328b610291384485509b144211244e03b77225af3db6e822a168a451036ddc42d329d2886d8f2ee066081ca9aa085927137d0a222b0100129822dddb62e4436df094a808a1021e586cee7bb85088009d0046c00d8e6fadfb71300114ddbed21422112b0104b11409128ec9de8b7f36d22b077535053ed7d22ce078a20b6042d11d0756a933b1469493ee6f72420b64e501241355a5da2011295061677a87bdf01620b45ecee28effd7d888d8805829608085bca74bfb5a14804760bd586747713248826db098822a2b6b7909d8662f7d01e88102b523ac4381fcaef4950ac1b20b6c0627754de7d2a0862095c1a882544ed6e47282228206ca4dbd6e57fbf4f51a24a422c0445bb2d4440d06e81581291e36da200e2742102a151a4e7f7406d4f406da14e8180620b6549d5f77ba004606bb073f73d056d5908ca)) (B (W 0) (W 0x2634fdff3fb4d45008402d00e0014a1105544f276f60ed10254908a281241b184a2c53641d5dad0422b52b953444bb5d03695cfafcea7802d5119bdf7d340148152f81e70802843adf3f7e6531065822841db5234d1b450cb1d0ab60ea443eba6b6b6cfcfe76f08828250905b2aa2436d1e976f92eaa77f3f042c000989484f1075892a2d01d81672032dff7e0f056402822a46bb40010ac40e406843a480b2a4a26aa13534366a42e70384404882b04b2209886d2420d6059a40555b4a2a6a09d016485429e21d8a94b44bbe27151110da2e04d512004bf30bc0967cf72610815820b64df9a4a844d082b7639313b1509a9ffd40508c44ad03b12d4525f09adc432c104b00d52d5130dfa6f86e22dc920cb11c1ab4f8f689f9cfdf27aa68c901129178e743ae279513a874a0bddf3f101291c0529122500b4da20811945ea209118ad89086643a945ac79d0f85b3d0424009c5be5d2244f8f0f9d813d0a0bc98ffe6f7894a1d2a57df437a22ba7cfe43150bb014895a2f05c0b6004b114b4d06586a21f33de61355ebcae48112912201329f9f1f08128a14118980685b939475071206aab537a92da22ca98758eae7bffee7072034406c0b4544accd4f442510042a659a0482a85a42b436d110c01608b1d0889d282cf6de3111d1dd81522cad0fe6df9f7f3e0081888402d866d24d11509680086bbba681258208b1a41722)))))))),(B (B (B (B (B (B (B (W 0) (W 0xe1d91496ce01b4dfb301edb6f4019680ea538adf01af033e010186011001050204022a01fed4e5048ef368e7c2029fdaa533b1e009e9a501af030103a8a20fc9bc14ccb902ba85d014f8b70198dfac5f030302a0feb71ecdbc0780b809c1f701e7e9f25390f57e0306010d0180031202a0b2ac20eea10303000180030e03efa313bcfc01d3e08c02ca84cd2d0301022102ffef59cfd85897ae67c0b13fc0af01fcf16f0338020728d99501ae98877ff98c01e8bf8f470300028003019602030202bd021201380220027701000261028003010fe7e801ff83947dc2a21cae8814c09330bbb4019f031108e5f502b592867ef4bf07030f0101012a37e1cf01e78cd61ab901ea9c9147030901020109010101470180030c3f82d701c6ecc471a2b5779db31e031d27ace81bcc900181e9ca1903070101026402fba80185a18f13abf001adc2ef39d1a0018ae4847daa01df03430280033902019201018672bf39c8b929dce501cfc601d8c6ab0193cfdd77033102080201ba01220202c10480033702050218026002390480036f0273016302030215027d7ec8e6078fe1028ca48e1eea9e55b4cc6b031202050200020502240111020b022f06e4a02092d408dfcd04abd1be1fafae2f03351ebad17ebae10594dd0ebb80028bcf8029a4bd448bda09cafe02b8f5c503ff031a0201ab03fe81b301fe87a27ead65b8ab1b03070e91)) (W 0)) (B (B (W 0) (W 0xcebf29b5e50a840fb1a801f9d5ca01bf03019204800301a2088003565ea5bd08eeea0f82c50382c3158180018aeeaa02a5aeb804b7d605df030a0480030f01005de3be0ec0c602c0c414bf8103af98e40192ec9201bd030e01c7813ef0b70ef0af6fd6e202a9faa96d03030201020002120200021902e9f242819b01aa93a901feeff201e6fd4dccad01dd030c01d7e1b91edad109b59b0edb800185899b55fcc501e7f7d003ed031e0200023802019239c2ef14a7b81ef382028bcfb901adb68d5e033e022b02000229021101fec2bc02c29b01a9ebd201fec89b4da4d63d034a0202020102010225020b0209020b02100200022904800306021d024d021702000200020801380224048003018501060880030701e9c68c01d2a2b904ebdb0188ecf51b031809a78a0283fe02dbb2fa03cc8d8627031504d3c51ef4f140b96fdfd801adb8da01e5c4fd019f03051efaed7efafd09d5b70efb9c0185a9b7569ce119a1ec01e8b88807cf03410ab989028ba28001d1b2e402dcf0f102a50301ab7f8cc90199a001aab5ea7f8ec538e9cd01e903660480031b7f8dda6bd1867f8fd61c98eb14f68f4285b81cd38402df03057f86a2039ddc01d88b870180f6b62ad5983d988501bfa701df03030480031e020001fed18854a1d306fffd029dbabf55eef55febc01ecca201ef036d0201e20480030302150480030302180480030d)) (W 0xd7de1ef38001e0f59939fdde1f030a010801859aa801feefd914d0b71eebd901e0edf239f6b7029f03040114021b01858bbd01fee0ee14c1cc1edcee01e0df8739e7cc019f0302eb0202e7020a02070202020b023f0880030001fed8b403fc8d865080c313030104800317020301fec79f03fbeadc4fde991303060480032a01feccab03fbf4f439d3890b03019a0200020501040200020802000200023c0212023f022f021a020402585eb38a0f90924d82dd01ff949414f4f2329ec901be0319010d0205020d0880030c0201821ee6c70380807ee6d717af8402e6aa8701d0e0b803ab0366020402800301dd02480184f8aa73eaf101c3d2c902a7858d0187035302000220046254dc8541b9817ea1e8019ee30492e7e0570301b50200010a011a027e7ee8f901fee8f120b4bd0191b5c827ae77aea102bd0301d004800354020e0280037320a28002d6ac5ed9ab01abd5ce3291c101e30349026a02028e0243048003186bb8b81ef5887ef78805ebe120c0d65881a601ad9b9b32cef203f7036d0101014d048003090266010c0102840280030e01fe8494019dc2c901cbbdef41ef9e0af7f901a703631eba8f05ebd903a0d8a10184e8d537a7e80ea7e301af0300011405e0de2aed20c89902c5c7f44703057f94977f97870ff9f0628fd55896fe1beec5029f036302417f96ee1f96ee019e81ba3f98aa07c9de3de7d12b))) (B (B (B (W 0) (W 0x2aecad103030b021d025e02800316021b02120107017e0480031601fddcbb01aa94a801b28d8f0b032020d8973f8dfd34bea854e2c718c69756afef01db0301fe01160101bf0203024f0100017b01f2f802d5c5aa01e1c5ec7bba8f470373020002080217020002110880030a02020200021204800300048003081f83db01d795f428f9c10281e9ac2b0324020401081ee88401d6dec602e58fbc28f9c10199030e01220209020302c6cf01a8bab912a0df0593c3ab17030639f1910f8bd901829a960b81b62fdcf55fdd9a7499fb46979b06fb031d022a3fa3f1049aad01a9f4ed05abf756c5de01999d9a019f03040185c4fe1f973781e558dfaa4dda7c8c01bd84a7069f031202210280031a028b939072f2c801d69dca75d4dc018b9ca501ab030e3f8c887ddbab5986c74a0301010f011c02800345024401b6990185ce03fcf8eb02e49a9e01c3976b030f05bc8008defd37e4f15097d802fbdad70197030186010a53f1ae02dba4b102b9bee735b1b4019898c33703150101010001220402020e02d5b28518d08b01f1bacc0d0331020101aa99e914d9800ba9f901d697884b033302290106010201310391aae601fcf2f501b28d8f1ac41b03100164048003000238021c0480030802800301020f01140880030c0200048003020100011074ef7ee8b457f1ea02fddcc717030402edc255f6a001fdaef501b28d8f02)) (W 0)) (B (B (W 0) (W 0xb001e7f3d502ed030002000200020402000201022902340260022402090210010008800303020c012a021d0396b542adde7f96c548adf07fb0ed0be8d267e2d105cf0310020d0480031302000185bba2038ccf14fc8254c3a365d7d11f030701858dea01fedfb71bbc01ffc6b51ddfe937036102800305048003006ac57edfea01aa85a201baf501c0b301bbfce101d2ecc201bf0317021602180203021f024d0280032a020308800302025d01ff8fbf1f8bb87f8bc829f5a409fff30a95f12481ac50efa3079f03760204048003090880031d7ee59601fee58e70d5f75688e957b8e054f3d732a4ff04ef03000880030302000200021802000219528604d28c03feda8e2a9eee78b6886b03003edc04bee203fec6e429f89a78b6883b03212ab67f858c1f85c65ab0d7109e9f54b4910eac8003db03000880032d02150126022f010602001f98db3ffffa2af5a654ebf55cd3a60d92ff01af031902170480031502250116021502150480030a020b020502110110023e022a0110012801bf9006e8c2028bc7f901fee8e20191d3911bf5b002f30321011b010803b1ad04c58c0f97ef01aab1b97c82c0079ff75998fe02df03120201014707a5a03ef2ab09ccde1ef2a42cde9a0f82b352fa8c02fedded07cf030b0185c1ed01aab9c740e28001d59084019303070185acad01aaa4877efab440ccc001d4e58402a703010185)) (W 0xd11ad7d11e96fb7f030a010c01d8968f0f8fd601b5bfc26ed38c04e9f902a703000ee4a2028bf8a225f49401f9a9ca07d3ff018dc3d53f030601d7fba80284afe51ef4c00ef4ef04b4ab6d0310010401180fe8dc7fba7f82ba13f9d002ea88a440fef402cf031201d892e617dafd0f8cad29f5ea01b5b8f004829001b7030102100280030c0160020a0201c03ed9e51edac301b502bbadbc01c8f1d64f032802151ee0e10ee19029cacd02ad9f8c019d8acc63ecd9019f031601a6aa1ecd837ecd930ecdb2028be1b2019cf6ee63d8fb3ffec203f7030302d0c903e8f101feb6c31eb781039ee49764f3f70182b5bf03b70302010a08800300011108800357021e020c01fef7ca02f7a901fefda905fca86d90e301cb0316088003011efda47efdb40efdd3028c91d329e79019a6da14d49b5ec4e403f7032101febbf9208e9d02febee10182bacc01a903190201020c021d0228010801110104021702c7e602fecaef7ec7f601fecde64daaa101b903380276021c020180015d0201ef03feb4b806b3f601a484d454d2df4fa5e202b30301cc02d5adc036e19e02a6809c07c28301930319022d014102040209020a0200024902d59cff36e19e02a5df9a07a1814b0302a80201cd02800301d5020e7eb697368709febc649a813ea5b23fc9de01bcf7c57f0301048003000155022f0480033d0280033c7f97946bdac009f1dc)))) (B (B (B (B (W 0) (W 0x87f302e288e45703123cd201c5929301ede1d207030b0203048003040207010702800301b50480035d013e02000230020302120206e8020a02fefee536ddca090301e80277021754dafe06ad1997c60290f19c0f0308027c7eaa8b02dbb1d153fecc06c0fd029094ea6b03020202021c020002070204024b3de504ab8502fde067c2ca028ac78c018f032a0100022401110258020201000202c9020002180208024a3b8ebb2e9a8310eb9c55eabb2efa8503db9a9d5f0301e6020b02660201af0205023c0119010b02fed2c5029fcbe7018a96b40b0301a20203ce021a02fefd9506ecac6bdb9c4995d7170327021202281484ad02fedbb51d9fd12ee7e801919bfc6b03028a022229c4c816dbba67cc02a5afd30199e1fc6b0304010a0112028003000280033d7edcb716dd861cc29529c69474f3c7028a8ab801eb0324010b3ec3a77ec69f02d5928b01e47b89920184e9813f0362023d020a0201810480033002710243020e01470200023c020c0211026a0248021c02018802018741d6c619efed14ac920ec3d701a8b2e003d2b09201f603019b0202f4048003040280030c048003087f89bf0dd68116f28d06bff817a28e0198c6e501cf03477eeed440c6e003a8b88715030e0401021204800372020e048003018b1f8ba93f8ce501aab2db26bfc63dae9e1fcbe87d88b101ef03000104020b02033f95b80b89df0bc2)) (W 0)) (B (B (W 0) (W 0x99020a0201810218021f02019b0480031f02550209020604800336020a02020200022801ad9de45edcf87eda8901fedff920a5cb4dbcb4038f0336044d0219021d02070201d70880033001180200021f2eeae702d5bbf41ee9ac3eeae801839bdb57030013f1c32ebdee3caf3ebcb77ebfaf0fa29802dc8bcd02888af503df03070201ce44d43ec4dc7ec7d40faabd02dc93f202889bbf019f033202130223020402390201ae04c6c6028cc204fd9c0185bb8118c6cb37034302550bdfe5028be8d801d4fe9e0703040bc8bf028bdd8501d4e6f8070311088003010480030302040202a5020c020202112f808704e1be0185ad9208f1af18a0b42f030101dca12f80d904e2e20185ade418ac910197030201e4f62f89ae04f48c0185b6b918a0b401a703035ef4de0bac9b028bcef301aca7b030c0e94f03005fa3a40c89a7028bfdb930c0e92d030304dbc95fa4b90c8bd1028bfece339eaf01970309088003052ef7b204d0940185a4bd558dde18a0b44f03225f98ae028bf2c33cb4a41303055f8cc1028be6d63c9cca0b030d020a020d2ef0f601859e811ce3d01303240adb9703afcdac018589b20b030403affcb20185a0f514dae807030a01ad92b30acef803afb4ee0184fd93018b0301c2021c0200021f0880030e048003018c08cadc01bee4b402deb519faaa0395da9c37030108bac801bed4a019da820395da9c)) (W 0xd6a603fb03019301feabaf1ffdd301feb18e03e59d01b0b0fd52f3de01cf030405ef0fef8f04bffb7db79e42cbf601a9bfd84185ab01fd03200ac4fd01fec58101858f892a95eb01bc9c981ebc8077030316daf855fcd502fa89af130303028bfce8568aad18fd8465f1ce17036c14abce01adbdd33af9c122faef01c5b5d64f033d01acbbd801a9869e02fdfaf656c7aa390305020c02fe85bc03bcc202d49f924cff97170338028bbedc46d3a20ebabe03edf3d94b033202800300028bf09f55fde4148dd468d5c27ed5c03b030401022abcde07a0b51eebe854b2fb6b889e52d0e90288e9c301ef0361016a01040261010942838a01fede9f09d29d0286dbe71d0301a70180033c4003550205020a027a020102700203020f0212023a0201df0246026e7edaa82eabd502aaa0d9430343020541e0d903cbfa9d47bbf102bfd2069af437032c06e8ff03fcc2f91fc6b013030f020602020203eb0203840206c00203fb02190201a802160201f10201e002040202b140033b0201880101940200025d01feb2f33eb2f355d6ce17e9e803acb5e201b9032e02019e01276788b52ae99802f5e001add9ce019cbcd61f035501540200020a7ee69701d784f766875689ea57b9e127b2ed5f034402028a01fee1f402a197ce04a4923c9ad47ee4cb019703067ed7d201efed8020a39435babe0180d9d34db9fd6f0300010f7f84b4))) (B (B (B (W 0) (W 0x6c02000200020002000200020002010200020302000203020302000200020602010218020002000215021b0201bc0202022329c78302fee8db01ac808531035e02100201028b95ce02d588cc01abb2f90b0312020502100228023c02020fbbcd01fed5f409b09b01ad99bd02cda6ed08c1f9770303ab0276025e025a0208178bcd038aee7b8cfd01adced8270301a4020f0119025c011720ca8501aaa7a9019ae1d43fbecf4cdeda0197031c020c020280015e0248088003290268022b0201af0212022a020229f581028bea92048fcd01fc888b33ef9a05c303080218022329eaac028bdfbd03faa301fc888b33d9f002e303010205020f0212020814c6d00185c19801bcebeb7fa48a198feb058703110205027f020102000206020002033ed9ed06d9f529c48b16c2c316f2c404f4edbd038f03029a29b0d5028ba5e601fecab301ff8f8039d19101ab030029e4a2028bd9b301fefe803a84de55033a01aaaefb3f86e201fa93c6150315020e01aab6963f8dfd01fa9ae1450333020a021d020608800313022808800300017a569a9c78ab028bd7de01aaa1c104f2be04febe019cbd9d05af0301aa02100ad49a54b4b83ee58a04cf8d3edff3029be7e301f9e9b403cf033c04fb9829eba73a93f201c9dd3a91a672b4db01c5f2fd61b5c3079f030354e5e702a7a2ac59f0b8128ef033030054c0fb3ef1cd3eecb6029bf4)) (W 0)) (B (W 0) (W 0xd10218026401560100010708800302ba048003007f91b60591bd1f91a754e5f71487d903ffce20bbfd019ff4b503fd03110269011301fefd893efd8901e28ed33ffe8956030e021802018205c7dc01aa8cf101a4b5855e86c53fa48b01b603091f9eee01aac8900185e9810b939919ce980bab9928ceb425eef1079f03680795d54fac980ea3ce22d2c9028197d60196d1b17d03050480031302081080030810800303088003070200020f0a81f91080d31f8fcc08cfa002f2e1ec7fbbc508cc9a02fd030004d0840f96ee02cc9e0396f401b9dfe101d58cd93ed3e304fd030b0880030d0fc1d13bf401fedcbf029faefc0499fe02baf89002af03000200023c021207d0f87f9eaf018fd5d6018096c0019d9ca6048f0312059f9a0fa5850fa8a401c6bda202e8cc459201c4c7da08df032b023c1f99f30799ff06f0eb01da8e03a1e5d12f0303021f0480030002c1eae83de6f110c1d557e8950f030402c1eae83defe74286dd26b0be1b0331021334dac6049bba99019ec9c524919a47030003b0bf82028c90a54ebeae10bbe50187031754f5c242c5fa059b860c89ff05a78613f8d402879ed7059f030f025e01a9ecc843a25de69c5fa6a202b890b90387034e0224021602090480030d02040cb0c22ee9df01abf6d4289cba4b0300028003055f92da018fe041f2b702daebe20f0320020302055f948001918641f3dd02))))) (B (B (B (B (B (W 0) (W 0xf828e09f69a01e8d2b801aa9eb65390f503ee03023f98fa1f99d81581f0028bf68f358a9a29a8b501b703280214020102d7b2b03e9fd701f7f39306fe01b2c4df08b3d6019f030f0202020002050216048003000203021d02031483870abcc00aabc50497f49b01f987a05b0300020302087f9f7f829f56a3820fe5884de7e201d8dfeb3dd9c702ef031429b4dd7ed0c855f1ab0fb3b157a1a202fde3c25f03001494a73ee29d2ab2ce0793d12694fe02958ca801beabda01bf030e018003080201020202d4f5f9028be59803032102070205021e0280034701bebdf07ebfac55e08f0fa2954da4ef01a1b4ec5f031d0ed8d01edad00286d6f21986e201ffb9a363e0c4019f0302020002020203020001e9a68a1ed9920286d5b41985a40190f29b018f0303020a03d3bdf81ea0873bfeb735a1fa02a0b0ca01cb031602b9dab0029f9cff0198b48c07035101fcf7a3428ac502a092f702f7a401ee8e2f03021eabfd0184dac30480e8813dd1e147030904800302020b020b020202410490da04988ba601a9edd35df1dc02870318022a0481e2d93eccb90303080204021c020002150227028bdea554cfbc0181aa9f07030102020200022506ef94028bcca74cbdc70281c5e71703097ff4fc308a8101f596fc018a8f962ab6937fb3e352a0ce7f030001fef3fb01ffefbd1ea4ad13030c7ea6eb03ef83b401bfef800ba2ac)) (W 0)) (B (B (W 0) (W 0xd70289bc8c02a7031c020002000204020e020702220201020c0202020c0202d00244022d024902080248010b01fecbe53ecbc80288a9a40185032d0201020302101797b33f96dc029c9ecc01a3dce54b03000201020a178cef3f8c98029c948801a3c7dd2b0348021455ec9c5ecda501a0f901fd8ddd0d91028ba7bb3b9184039f030101311eb8d001acfcb729a2f40396dfad0184e7966aa1fa038f0313022802dbf0e3149ea101cbafd74280b234aaca028f0310020a022f011a03feb9d406b99213eea601cbafd741d0b709adb033cad401bf0301c3020c08800302022d020402120480037d012c0201c60280030039bced01feecc001cbafd74283c509e0be34b0f05f032902019a0201b03ee8e52eea9c7ee8e10fcec73eea9d149df002dbf0b412c1ab03bf0369020f7eeb9b2eecca01feeb9320b6df7eee8b29d5b101c892269ca803bf030301007f98e95f9bd820e4ad7f9bd92a82ff01f5e026c9f601bf0301fe02280200020280028003029a0101a5010612b38a01bee0ba1edabf02d5acf0018d9eb602ab030001090880033115858902ffa8cb48fadb04a180650305011d0133022f5ee7d341fbfd7ee4e401feead454b9a1049ee34dc78f02bf0301ac020396024102600eca900acabd3eca9102f0d7e501bbf3a93b030e0880031b010f21ed028bbf8e02dbe9be33e6ca12adc224f4f102eb0301c80201f301)) (W 0x32102800326018003380201b6021904800320026902018f02000201ec021002270201c6019ee001d898ec0bd7c201b2d2c367eddb3b030b01fed5d862a501d7dcb10bd7c201b1d9cd66f4e502f5032d0202ac038a927ef0e917af8402e6beab01d0f4dc7303060480030701ff81c1018e8e3f81b90bd7c201b2b19f02d1f067ccb705e70362048003200201aa7ee2b901d7e79e3ee0bd0bd7c241f7da01b1efa7678abf03f5030f7eeaee0ee8ea01d7efd33ee8f20bd7c242808f01b28091679ba905fb030201fed1d701d7d8b03ed1cf0bd7c241e8ec01b1d1cb66ece303db032154f98c01d7c5c93ebee801fec2e841d685729ed77b0301950201b30205fb15efbb01d886ee3f808d0bd7c201b2aec767c9df01eb03080202cb02c9917ec9a101c69c0493b6d2170301e404d9e03efdf67df33cfefa2ecfb002898e8001af030c022a0207026701d7fa923ef3b10bd7c2428ace01b2958f67b0a77b031802007eccce17af840184fb8802e5f5f50fd5b701d0aca67703018b02020200020c02300201bb0207021404800375020c01bed4d93ecedb2296ae01fecefb028babf01debc903b90301a1018cd70f94e33f8cdf08f6810182e8c101fa96e25f03510201020502020204138b1f938f01edbec81e9cb71fd3ce01d2aaa902dd03018602110201a102210200020102060203020002000208020102062eea8201fee8cb))) (B (B (B (W 0) (W 0x20f0201dd02080201a0020d02018702800366021a02016fbb20bb8f3eefc356939e02d5a39a5b032502020280031d04800321020d2f825ffb13d7c606a2bd29f39f03eabb36f1d27f03403f82917f828d12efb901aaac963f83c930cc2bc3c461aedf02ff030b06e2c601fee2e6019dcdc754b7cc41f9eb09d6e46d9c8001fe03130208020199020301fed6a402efca01ae3ed6874e8bc455f7f95ce8fc25baca01ff030901fed6de01e83ed6c114e69f6ef8ba55f8b347e9da01bf036c0280030d021502507ee4c902e4c301d4cbaf67a58515b1e41f032902581795b101e6e888028bd8e13e83e81e030002800301010f0101c814b7cf56a4b07f85bb039ff05885b201c2e4c801cf0356022c4defcd02baa50184ea807ebab501a9e3dc01ad81ec77eb9801fe030c02070208020802564da5c801eecbe5358ce5038bdf961703230101860180033d028003151eb6bf03e3d801acfaa60eb6bb02bc8cbe0aaaea0184e58501dba9b003df030001bed202dbefda06e884019dd38504e29b41ffa96da1be039f034f01051f94d37f94e3048ffe29febf0185c39d56b6c74f8adc01f703760228021c3ef9f078dce212e79843dce902b798d467030c048003040207020d0200020306ced954c0d503d690cb02dae5a101c5034f0480030002240101970230021e0106021d023e0201a20224021d02018f02280201e702180162)) (W 0)) (B (B (W 0) (W 0x5581bd09c5a83fea812cb8d90f03084ebf965692ee0ad6d940fbb26af4d201f2edb33f03242a94cb0fab97029fedc92e94ae01b9e1f03b030b01d7a3fc0fe89a2ed1b101ba9ef363030973999034fb9101858fb92eaad101b9f8933703001ff9c66aecf45dcbf402f4e6f91b0300568ffb20bd926bb0c05e8fc001b3f8ef3b032f011d55e8d52095ec6b899a5de89a019bf68901b3d1c97703060fdfbd35999452a2ec019cd3a101aa8ab4670320022901723ebea503d7dea101f4a1da03f7bd0f03000101947ef2f301aa9c9a01adbaaa1bacd501aaaea6370304ec020002180217010a017601030101d57f8b931f8b8f09e5db7f8d8f02e6855da9a86fed01d29bfc07bb0312088003393ee5a314)) (W 0x1b4f3f47c98963703100880031802fada9e079be525ff8301aadbf61b032b1f8fbd0a92a201b892e801c8d3e92d03321595ca4bb7c702d5a8fa1eb7bd72d5a002a19de201e70301013804800300020001acffde59c901fedde101a99e8d66dd07bfa86afb0185a1c503fb03000ef88554ccb503e9de5bb9db02ecb1b164a9f401db03140480030302030280030b028003000189f2b341ecb00d86ef759eb902a4d39910e1a05f03040880030e0480030801feffc904ace63effc93e8601e293d34080c904d3f426b0de05df0300048003190203d6023d0271020202038d02500280030e01bc93d602d5b9b903819601e3f90eb79c019195ad02bb0317021a022c011601250109048003480209026029f59301adb1827f8cf502c7a914bb920185e7c26f032d01d1a902c101fefee70ecbc6028d98ff4f82db01af031601120200078afa028badee519ea5230302010101ab9b01fed8d90e81eb028ccce30280e4f8018f031b02171ef2f942988154c7c47ef4f911fe974bead201adf0a526b89e03f7031502017f93c904beea0185dbdd26d3e56baf9973c4a101eb0308020b0101a8023502260201023a01125efbbb01b0a9b857f9a001aa99ae57cf9201b30306048003005eecb401b08baa57db9201aa99ae57c08b730344020f02050206023001220205026909d6f7028c90dc2cc7f522929b01c78feb790301a2012301)))) (B (B (B (B (W 0) (W 0xd5bc01af032a012001fecfdf54a0aa1ecbd809c0930eedb1019c9cde09d69101d286f94bc9cc03ff03181493eb5ed701bee09b5682ba4dc79a0295dfde01bb03230fe3c02a8d14e7dc02baa0f334d5f20198facf77030301fef6d31ef2cc07a4f909e78701e8b4925390f503d60304010402d595bb7ec2f3208ca82a94e037d9bb02838c8f01f60322010b014b01043fd355e3b67081cc0488bdb402a5962f032b0203020a0efaec02d5cda169b3e936ecf5019303010202010f01760ef701e5c92ae0e86bcec4028bdabd52d0e901d7034107ff54acdb02b9fa9401bbf4d64b030053f19602dbabd102b9becf02a0c701bafdcc2f032301018f021f02090111020d021001427f959c2ae78926c9b96bdb86018ad5db1692f701af037002452adba126bdd16bc3b601e1efd952d0e92f031101bec9b103f59255ebd04db0b00295c8f45b03001495ac02b9cec333b19203c492e129a8b52f031c01220280030214b4cb02b9ede214e0c90184f1b601f585b71f0339198b02ba8ba00198e4fc43030002dbbaea02b9cde81cf8980198a7c40f03151ebcb001879e028ae7940181b1cf470313028003090101f8023d01adc390019ccccf06a9bf01bcbbcc0f03330480030204800301a104800303028bcaa97ee329e98956a2c657d2bd5d9fe202d7030102800305023b02004fb9850ed7a202dd9dbf01bdc5c353030027b9be07)) (W 0)) (B (B (W 0) (W 0xa240ba8e059b030b0185c3a901aabb837f95d040e3bc1cd8fe01b3030e0107010101c798be01ff9cf83aa3d60291035f028be48862c901ff88d566dcbe7103018c7f97fb0395f901aafffa019892cf02a30303012c021d14cbe816f20f97921fb792028295a57ddaaa03c7030201ecb10195e70192add31bf5b0558bd4019cdad9058f03000386d402ed9e0296d59a09c7d10f89ad02b9f78202af035b0101f202020206020008800313021502000185a698299ef208c7c92fd99b0280f8bf40c6ab02af03350101820200020302d5bcb2028bccfe1eedcb158ff701e6e702c703120208010301000209020b0103020402000107020741fbf621f0b90188abe529031202000e94028bedcb68bcaf0182adf001c303020201010a021302100185aea546cde401acc4df0290d7c9530308020310a2eb4495f202b998cd230302021b07b7ba02cdfe68a350bec92fbe9102dba1f202cf0306021f14dbfa0fce9903a18d61b9ea038783c901c703273af6219e8b0188abe501c4f5ad01d3e1c402c7030a01043fd0b853829602b288b17db88d0283d39306aef102db03290bbb9353cbb40efb9901acbdf90283d39301ab031f078def02dbaad31fefe77dd9c701870309059dbb019beb0192bba31bf5b004d99301e49cf65f033001ee83fa03fea3ae5bf0f404d4f91b0304569af401feeaf20191d7b14e91f822c3fb3703083287)) (W 0x7ee8af6ec7be10f8dc029f0360024f02120edcac3ed6d202d5aae53fd7d20182b4de3fb2ca3f031a3ecc9d02d5a0b001a5f8a30d030e02000f92df0192e154e7e30cc78134fdea0185e2c0019cd7d302fb0358021f7f87bf028187bf019fcec20d031902240226024c01096e920484d22284da6aa1ad3faed241e3e2019c989d01df03190588f17e9db47ea2c101daeaed0497f04f03170480034104800303119cfd01fee0df54b5c502e4c301c3ac8e019ca5b502e703010200088003120202c70198dbbb6588da7d8d02c9c317035b022703b0bdb60184f2936bacaa4303018b02018a01360201e00480030102703eff8e0ee7d303c0cb9b2a0313021e020702000106023a024808800332010401fee1a03ee1a051cff805f78920c1a60288d7f001af0307013f0480030308800307016002018202227eb5dd5dd8d15f98d703cfa6e94b0303026f1f83ee7f85ee5e8ad36fe501adaa8101a2e7ff02eb0307010801d7dfd70185a386148de427bfd70195f8844b939c7d03050ee2be01d7e9a70185acd62df7b4018fd3c844eee07d03000180031c01010ee39301d7e9fc0185adab14988954fd87019682a91deab67f03130258020b3eccf90185978902d59bea53eef969b0e81ecc807b03083f88e60185d2f614bdd427efc70196a7f402e0ca4bc38c01f703050f91b33f91bb0185dbcb2fc7e8018ee0fd02f1f443fc95))) (B (B (B (W 0) (W 0x6c3e21ec3d603af94c901e0c5ef528def019f0311020502000233088003070480030102020210059de501939eb707a3de22efb81b9cc30298f793099703200ed1e73d84a702dd8ac902b8ad9e0f0306020c02010213011d04e9bc01ad8d9703af9ffd06c9bc01c486c65d032b021f088003010480030e08800302f708800301bd0101cc020c3ee9bd0fcfb614e401fee9dd01adada634aba001cbe39c07a70302b1010602d5c0a63eeddc01a6bed12abece17a2d62787c202d70301c202050208020c02410205020f02140275088003160221020004800300020187020e0225022002390b8cf00cc104fda93f8cc454e18e0284adf301f50341020292022202300204020202019f0280030804800301bb0100011a0ed5ac0ad5d902d5aa02f2e6f90191a7e502a9dfba01d7030f54ab8356b63ed6be1282f804cda1b402ea031004050ec4a40ac4d102f2d5f1019185d502a9ceb26703530235088003380200021802777f96b90dd3d807ccb902bbbad00f037d023e0227021a0201021e020e02040880031e02370201021b02020201020002130201c52a86c9548a9c16b6ae35cf03febdd701a29c8803e9037114bafc6acf8814bb8137879001fcb1a84f03010105020902330201890280034014c0f70198a7d70297fdcd49ddee0a80821f030609d2f70af8dd02f3848901ddeacc1b032108800320011e3ecec102d59ff5)) (W 0x8e01060278011d7ef68801ac92a93fb6c27393c055034d021b02800311010b0480037008800301a201020105088003000101990201a3011a010f0101920201a8010101abe3d57eef8e019cc0844281ee4becf267036602010210028bdbd201908c3f909429eab24df8cf33d88202ed03010ee3f906e3f701abf0da02ba868301cee08a02ad0356568b9076da7ef6e001859cbc40c1da01cb03003eb6e503c4adbb5481f901aca1ac270331020402020102028003200180030802427edad714a99b7ce801aae1a50190ebe73b032c027702230217013d0480032b024e014301feb5b954efc553fee5019c869e028b80dd67b08501dd034002d8c2e102b8d9dc3298c10c87d02b037b020102220102010a020102d8ed850e87c376a5d129031202d8a6fe0ac3e002b7d502b5eac178dda65703020480034a02250480030813be13b2a1028a98e001edd0da6303107d8903dcb8458fe4069fa003d0cdf63b0303020f02767ed2d001abc7960bc2ff02a8d28511814f0301900280033f016a022502800309010d04800306022b016802029102130180035c0112025a1ee3da1602a0c0cc36effd08b9dc02fad0a402af03013ec3c804c2f9c26ddff912ec8d0187030602000b02ba88dd01a7d79b02ead50386b901bc91dd5f0304020802010201020302090237021401087ed0c504c393ac0ee0c51385f76bf5e3048f0334021801)) (B (W 0) (W 0x82a10187031e04bf900385e8319101bdcbdd018086e9019bd0ca01b70324021a02297f85a401dbee0385a85e8db701e9a601adabb301a3dac803eb03018001bee4a57edeb609b8f012b5fc0697ac0199b0ea01a38cd501f703019101bf889701ff82b914b7ad1f82f717a4e208eebe01bb030a02027ec1c601a9eaed01fec7b601bec175d2ae0180c3c73f033f022e028003063effe301ff808314b4f7019fc2b469c88101e50301837ecdf401a9f79b01fed3e401c79ef94db09f75030602800310025302180201f60280030602000222022d0480030601eacc06edc238b1a9049ae60283fff30f9baf0280efc3019bf1ac05df030006caef03f8930288a9d34787b20280ccf001d3ddaf02af030001dbf806deee38a2d5048c920283f19f0f8cdb0280e0ef019be2d802ff030020d9942cad8b04b4931bd2a7028188f001a8a8a402b70304020206b8e103e685028897c546e3960280bae201d3b99301af031204800303048003000280030902030211020c01510106025b020c021002000edd8b01aa86c002a9e799510353014908d5fe02d5bcc501d3ddcd04e3ed02fbd555be9f01bb0316022f0201f67edecd3edcd10185a6e101aa85e754f6bd22b88268c8d46ee1841de3ec03ff034129b6f83eccd7018596e701fed0d754e6c322a88868b8da6ed18a1dd3f203ff0302ad0201970202d708800316088003030383c4)))))) (B (B (B (B (B (B (W 0) (W 0x187032e0480030a011f02019429c2a263c19720a6df039e85926bc8954f030c428f8829ddaf02ada1c56bfeaf63030002160201a6021301d1d4a1109dfe0183fd8601c9d1a465030a0207022c010d01aa98c209ec842eb4ce42939005a29001f693d901ee030004800300011802060480031902190206020254a08506d1db02c89bea7cdfb02e030e0230024b020b0880032702160480036e025002800316020c01003eb497149d8d02b9d6a402d4edc533c0d40198b08001af0304048003040480032902020f8ee71491e402b9cafb02d4e29c33aa820198a4d76f031302210101015a0241021401010101a23ec3b3299df82b8ad122cfb001c584ad37030b0180036a013c018003018d3dfbe003c6ffcd3484e907033b011b06f0e5028bc5c60280eab4070340025f020002010201010201ff839f01aaf6b856fd8d01b88a0387831f03020106010a01feecd21ec29b01e384914283d719c6df1f0323020b02010207021b0201bf29ee8a5eb1860acfe1019edd9d2d033201fdbaf902e492e41ec8f14b8c9b4d030f7f82987cfad703809c1589cb20cdda019cd38e7abcf901848a01ff0316010701fea48202b9c5ef01ace7cb01989fcb5903010109048003040480037f0129010f048003090214020a021602180280032e02d5a7bd1ed8d601e0daef430353024a0105010401127f88ff54dcd33fc9b940c5a32b03581e)) (W 0)) (B (B (W 0) (W 0x901680101dc0780a301a4803ecdb12e9eeb55efa32efeed0493bf95069f030b0104029ab001aac6bf3dc0f202819fa7048e030102190ae6ac1a859e3b80db03e7e3a101a393c108c703080202021502380112010120cbc64ac5ac01fefffe5ee3e950ffc202a703230880030c0596a502d5eec307d88406c0a301c7fbd7088f0309020117dd03b5d6018ef6f502b9a1f153032202241cfb03c092039cfb018ef6f502b9a78f01b30300020013fb03ae92018ef6f502b99e8f5303000880032e08f60388f601928efd02b9938a4b03020191f79502b9849803030b03a60383a6019283dd02b98dba4b03670880031002330209023101050121020502018e0785e201fed38d3ed2f02ea4aa55f4e22f84ac0288b7f4069f0301b50201ac29aafb01ad84bd41d7fb7ec0e201fec6d201bddd0180c2e34da38d03df0301f701fee48501fee9e454b8b101e0ef20afb64dc69f029f030202240480031902441785ea039d8c01faa6fc64839620e8de49ffcf02cf032116fdc20394e401fa9ed463faee20e0b649f7a702cf030201e59301ff8ee134bedc0581b04f80d620da930193f1a901df030103e0df779a0497e103feeafd67adf302eabd37eeb103bd0308018bbb04ac826ac0f20bc69a019fc4e602a780f402cf03150480031d020f02b99aa81fdce924d2cd0281f2f901fe90d27c031201030214020001fecbc73ecbc77e)) (W 0x3ee8cb0fceac08add90288e39d02cf03140200020a020b020202010880036902170480030e0208022302270197d9a80196962ee7d3018fe7963eedf22f03019c016202019b0214020b0480030002310210021b048003203ed4a91ed4a2558ecc16bcff028bb1b50193d4830182f1ce02ef03070228020402000209021a021e020002010212020c0276020102450202028003040221028003267ed0a101cd9c0493c4d2070301e402050204021601bea498029e9a7e9eaa0491a80492e0e401c70330023a02260263022b020002ef957ed5ec17af8402e688b10fe7f301d0bee202d7031a0220026f0209020e027604800312028003593ef5d1019bd7c502b4a6be349cc8270310028bca811eecdf1eed9b01e694e47cb3cd01cb03018c01ff88a9039ddb7f84b206868903bc9310c4ff01e2c4e903b70302a33efafc02ff86f47efaf80fe0de01c98415dac0039b0321020401bf8d830787840185b5d71ba7f001b583ea01ab030702060205021302220271021602060150011d02090205020b0226024f020f024d03b5851f9bcc079bdb1bcb1784a9739ebc17b4aa0289c9b205df036802140215020c021703fecbd53ec3d501a2b6e10b03050103011103fedc9a2a9dd73ed49a01a2d7eb1b030801feff9814dff61efb9801e0fdb150ce8b370308010701ff83e914e4c71effe901e182823a8ac71f0304011a01fef78014))) (B (B (B (W 0) (W 0x209020e02050231040e012f020802090214026101320280036902650109014a01020101a10208010002130ec69701a9efbe01fecab512a0a50798c02d8de901d9caf803cf036a54cbd701b9a192019cc8906cc5bc17035601092ea9bf02e2e50492a064f6c94b0333011e0db801add4fd04bac3019cdebc78bea94f030203d3c555ca830582d88e56f9fa4b03120206024b01040147010b0280033e01a9f8df3ed09226f3d002dbd6a952a4d93703003eb5c7548acb1eb6a502b9d7d401acf9b00198b1b001b70305020301020201020002030218020002150200020c022e0206021f023301170ee88f02d5cdb125abf038c6891b03007f98ce54edc402ceb401cc86d20ecf8a028f0307020d0107010802800305024002250880030501210104ac010e013402000201c90214020e70c6f83ed6fa01fed79a1ed7d809b1c11ad7de01ad9ae30181c68703fe03019802180104012e0203012e02019c04800300020c02170184f2cc2884fa41dbfc02daa1b901ff9bf6018f03223ef1bc02dbf98a23a68f0ef1b4018194e015cbc603d3030270a3c51f8f8819afa701f1bacc0498a45b0304913f8aa1018a9e54deeb1faabe01a7d2fc1f03780232020602020213020d0201020d020e02000f819c01ef87b701aaaab474a08e0f0301e301570201b4039eff56a7dd01b1cb01ec8298128fd701c49ce602ee0300014703ab8590)) (W 0)) (B (B (W 0) (W 0x9abc06ea9601bbf0db01dfda03a4b7f701db030007a9e67ef6fa29e1ac09eba56bbee606c1ef0292baeb7cf19c02ff031702dcfc01858cd77edd8c29c7bf0288f18a1cc1a80180df8d01df030c048003470179021801018c01e8f6f702d588dd01ecd7aa1d89e647033a03819e3ee7e8149d8106efa001bbf5e501dfda03a4b7f702fb03028b012b022401057ef4bd29def00284f2ab01f1b820eee90180f6be3f03029402800330025c0180030b011a01f3d79d02a5c8a1579bfb16032d023402200201d0019ca16bd2f61f8fc601e6947f91c601ecd101f28f01bcaebd3194b103ff032e02270880030004800301aa5f92a97f91cb1f91cb29fbf42ae3b801aaabb601db033b027708800304020c02500120028befa80f8ff3018ffa038ff907a69a40f9d873a4b802df031201a2bddf1aea8a03fedbae33efaa0adcf91f030c010b0200018a8d01bf8bd142a1fa3f8a9554dee856adf02bb1eb03cf033702018b02011ee7ee51c0a60398b5e331036d027a043302c9abdf06c9fb01e88de537c8b801bbd5b3028f030c04800301a7020b022b024c020b0201eb0f8adb01e1a7078ad90185b9ac02809db91ed2a903d3032b0480033c020020d2b007e1fb01aac78d0180a0d90180b39057030720c8e007d8ab01aabdbd0180978901809ff037034302000228020002090201020006dbb101858a8401fedbd10191b8ef1bf5)) (W 0x2c022901ada4f701bdc1ff7ffd8b35fbcc018b0310020102800302020602003ef3ba0389c74f840ae7e10affe103cfe2ba01e7030c02073eff8254d3d529c88e3dbf01e292c54beade26b09703bd030a03fed6f709b9a8098df901ca98c74703030200024629c09001fed5f701859fff01b6bf984afdc11ddd8a01e7030901307ec2db028bd6fa0280baf93cd1916303050283e1c17ea6ac028bbacb03d3bf3cb4e23d0301e301800301022d0480031303fec6ea06c6a801a9efc202caac1dc3ab01b503000180030a01d1dd8f7eefb73eefaa05b7b21f8fc703e1a25cbad801f7030878f63ef8fe3ff9fe01c2ac80028987ac01cb032001feb1b72083db0283ecb85485e30182b08a750300024303feab9641cfdf01a9d3ee02aed857cf826e0323010e01463ef78001feedd901a3bfa701830302027a028c948229e9fa3eece14db19d2b03420202028c92a229e89a198d814cdea447030741ee9b0dadcd01fec9b001a9f2aa47cfc60286c6f803b5033a0207027c02087e9cd2028bb0f103c9e501a5c58e01ffeee73cab8801eb03247ee4a502e4a94289a901aa8bd904b3be01ad8ab401b996c40ea7ee03ef031b7db701d7aaf81ea4900ea4bf028bb8bf019ccdfb63b0883cb2d601ff030202800300010201d7d1cc0ecb93028bdf9329b4d0019cf4cf63d6dc3cd9aa02f70300078ff00185d9f014c4ce0196aeee65a2)))) (B (B (B (B (W 0) (W 0x88cd019be4da01ae88d75ee2e101a703090ee49402ddb7a301bdc5c313034406f49e04cce302ba96aa01f4858318bdd71ea5b301af0300149ad02ab7ae2699de02959188028bb1832d9c875f031b020601fec29b55e5f64daad60295c39a4de6882f03100480030204800301cb020402018d015c5fe6bf2aa78c02c3c08151a3d00f0302024401019202000207020102080180035c0245021102240174048003097ebbe629a5fc55dfb901d7d8d90295bcdd01a5a1d302b70301028bbabb7eef855692d84dd7b825adee01cb03000211021f02000201973f81bf2ad3a826b5d86bb3c401e1dfe752d0e902af03000126021201fefaea019ccbcf4bf8bc23030c01fee2c701ada9ed019cb3ac64a84be099018f03019f0100010c017a025701beda833ed8c755fca24dc1820295d9c66b037704800302020008800300088003010480030101feeb9c54bfc8019cbc810bf3dc01bc9ab067030e025909f2846af3f419e2f00285032a02140201b5023001420102cf0100010501280201023b02040207020701350110020501110100014901010880030298020e02130201b30222020b020e29c7cd1eddab03afceca01e0dfc4018b034f020d0122011c028003040480034b024b020c024a02230201ca02003e9aad54e1a00ee7c41facf301a7d5c5370318024f47a001c5a7af01edeca0070300088003236d8674c89702a7a350)) (W 0)) (B (B (W 0) (W 0x2a5dfcf37eae001aad9bd0f032102390280030301a4bed37f8df8489cd60dfad85dbdf2019703200200022118a2a704b4f79f73a5dc07031102027ef8a401adbfdb0180faa55d92ca67a68f4f032e048003018c088003626bd0c03f8d94078da401aab6aa42a4b12ade8673bbaf05ed031301fee4cd1ee58b028bc1c201ada8967e981f03007f90850f90a404bd980185bebf56b1e901a6b8c13f030601d7be80548bea7eb7a80eb7c70184e5e255d98c01e7b0de03ed031c29d6bf01adb08101feecb77dee9720b7e86e9801e70301010c022402d5a7f31ed5ab3ed6e701b4c1a703ea57d5a73f03029e02010200023d020a020d025a0200025f0122012c023614caef56b7d07f95eb5f98da7f98db27d7a401eb032b5687d37ee5ee2ee79d01fee5e67ee8de0fcbc72696fb03cf032402040110020b02000274020002010200020002260229020001adb38e7eefb301fef5a350b6a4028703030204020002210201021102060200020102010209020b020602010217020e020802300200023b01fed4805ed6de01fed9df4db69a01a3030e56b5a07f93bb5f96aa7f96ab0ff99426c4c801d70301dc0202a414b2da5f80c501fefdce3efdce7f80c601dacd27a6fa02bf03040203020702230201020302060265020c0215021702020238022602290238010d023d021202392f80b101fefefa3efefa7f81f226b08f4f0304)) (W 0x1f703000280034f048003000f91ff3f92870185dc9714c6f553eef90196b1951fd69c01fb03130201b50feff14ece9e7ec69a4594489443a2f601bad1977f031f0184cad101a9a7ef01bcc6af7f81bb1e031a0180032403b3d49153e4dc5db3fc13969154ad992f0333020e020702070200028003290179020a021606fca303fec89629b1ff04c0ec1cabf02ed79d7e034c014c0192aeda019db9b601a9f69c4c97db2d033c01d7f6bb1eefd37eefe326caa601b5809a12a1ee01f30300022f01fed1a94e86af02ebe3fb25b5c1330300028003030102e6011001750203022c022b01d7e09e01feddbd1ed9b67ed9c6019caabc12944bd7aa06db0301d54eb03eceb804b98d825b838a3fcfb84f0303022b021602100201020402030203088003030880031c08800304020061983ee1a04dc9db04abb8af4ea492049b031755d3039ba7870db28e78d1e92ab6a7670321020e0209012602040480036a1de3b201fedac352fb8a13e8f9028be8bc05b4de01b7030402017eedaa1eedaa029c8ccf2d87d21fade947ccc6019eaea204bf0310015f0480035703c39301f9d78103e8994fcfe63fb39d11a3a05f0335149cac01abfaa202c0d8c34903000180030054a78302bb90e20dd9e947a2f001bdb2b55b033501a8ae6fa09701a9da8f53e89d01e7d4ac7503030ed7a957ad20a9ed09cbc5019ed6ab0185e3bb5dafb10182))) (B (B (B (W 0) (W 0x4daffd01fecde006bae8139df601de031101230157023b028003018720d8a001bf91e454e0b44cfa9169030d2a81c917a34aeeff01bf9da06286925186fa039b030d021c0235022604f4c3d501beac84448dfd0189030a20bac132e10ba4c502dbf5dd3284e8018f030502350209020456bcee019af978f8f904d68106be890289c88904d703020233021a0200020402010203020e025154adc104879a8836ada56cb5ad4b03072ea30487c4dc36d7f96cb5ad048b03032dc70486b694018d9035c9b16dc2bd028f03010282ddc21aa79002d5c78e369ad61703001ef40487a5fe36b99b6cb5ad018b030202230282c1d41a8ba202d5b997369ad61703001fd90486b69471b435c9b16da6e1028f031902000217020b0250020002190225023c02070480030187020c288fc70490d17ee3b31ee3ed5e86a701ada7975fc6ad039f0303088003070880030102222ee88456b8bc7f98c901ff96e70197d113a89c04cf0307020a010102010117020e028dbe1efdb75effbc01fefdd6018eec9d2f031305a0a001ff84941f8094018dc48b3a8af2018f0300025902029701080272010196022a013c020602180200026302800311010301020101c5028003770101ac0201a201d7feb807aacc7ef7e004a4f35699c401a6a09c03ede203e703230201021e020702310200022c027b022a0216020e02000213020302050480033502)) (W 0x5201340880034a021201ace1dc259dc50f84e001e597c00193031d01feeab4018f90f77cba94018ff4b207d29b2f0302021f02060212010001fed1be519e69e8f952b58c7bb102dbd2d601af03120104021802180baed80691c6039e9bda3f94f378dda62f03220238013c06ded10482e2c519f9800b03123eeac60efb9001afc78f019aa4ac0eface31ede85191872e9ee502ff0334022901040241028bbcef0bab8e0295b0d406f9a913c7a5018f030701080480030502290280031f0101c834d6a50184eacd2e85e501b9d3a702d5dcfb570302cc01feb890018582984da0c3018fb6f124f6fa2f0301e30112400301e4013e02413ee9cc01ebeee108c7c3018294976af0da2fcab001cf031f015f7ef3a902b5e4a16afaaf16b0860e84ed029d03130254013f01019301710102ec010101010180030c02800300010001dcfdf601bcb487018fa5b315030001350280031202620201980213020e020102039f7ce402bdbbe9019ac0a707034641035a0202894103018d0102dc0203c002340201910224020302710201800280031b0101cd021e048003000270024c0201900241025e01100101800111020401481ed69b01aa80a43ed7d702cb93d952ac9e01e50321012e023202010201d102038a02010246022f0107010d010b2eada07edbf35be31edca554b0be13c2920397f3a10286d405bf03021eccb306ccbf1481)) (B (W 0) (W 0x1aa92c23ee99e01fee9be019f95aa03918e69c88103b70300088003050232020a06ebca6cbef70193c569b0820486c3a3019703040210020e0201021002333ed7c204d7d1028bebe8029fe9844c91b003a3030001c5b501858fc1018ea7db048ec0fb02a3035202030265020e0211021f02110208021d07c7d861b89f7f938d01efd33fd3c732878e02af034402050216024a02330223020102150204010b023c0480030304800312020f020102040101cf02000201021f023001019402470203022402200210021a022702d5c8ad7496fb1ef5e56ff5ea1fb6a402a9fa77034e021f01000143010a0185928e09a2c102ccb6a101e98aac0dabae01a1d1d31085a07f0300011901180202014b02018c0880030608800302db024c0226188aec0ed4e801fed8ea01a088058fae2deda40482d8ea01fe031802730103fa088003110880030186023202019f011507b3bf03feffb214b4811ffeca0199037002170101c502090201b5012a020f020f3ed39c028be7c202dcd1fa4c88e402c303530f93c353c601aabcdb76a4a5019cd8b703870301d7020520a88409c7f002d5c70ed5c103a0d7cb02b8b4f36f0334020c039d9e05838d01ada98a3f83fc01ff83963a8ce8039703130991f509d79b02e4f201aa8eaf01aa8e84029bb2a36f0300022908800302d80202020901007ed38c54a7c903c5cf9b0180d58d02c32f0302))))) (B (B (B (B (B (W 0) (W 0xbd01c9dffd0ba1df01a2e7e6029f0305020f020e01fee6822eb79f0191c8d22f97a1028703510230014b013a01420101a2020202210110020e01080214028003030480030102010efbd101a5b0e9178fa6018f96ca02cbaa8a2f03010280030102020480031a08800311088003000eeeb301a5b0e916f4ea018efc8e02cb8fce2f030a04800311028003190480030a0280030005e0ca4dcb9b02fbf79a018995c117030f03aad0e53eda980197e0ee1a030e04800301023801022a88da3eb8e11edb8706b7e101bcfdd54ad7e101db0305021404cdcf01fed7bc1caee90184d5921ed3bc0283b6e001b3f3f304fb0304048003000880030004c1ce01fecbbb0184bd9002aadf830195030b014e0201830209020102097ee1bf61af7ee4af5685924dc9f20295e2b601f30301ce010d01592e98f201adadb301e2f7019cb6f21d0318258fc37ef9ed0ed68904b28908b1d501a4aaa201ba9cf001fb0301f0013614b8b7028be49d01a7efa65a87ed02a0890691e3029f0303028b9fde02dbcfb504babe01f1a28e0588e52f0301022d01febf865ec1e401ad86ac019c8feb77efd801c7031f0220020b7f99d501aab6d556bda804d3994e82883bf1fe1ac6039f037b017401670788bc5d9a02d6bdd92c9fa12b032c0f86b901d1cf8556a7fe6a9cfe178c894f03001e819002b9a2bf02d4b9e00197fc9b27033b1f81df039b98)) (W 0)) (B (B (W 0) (W 0x1b0326021501aaafad7f868d3ccfb101bea4109fa00197033c06df9d3edf9f02f0ecf3028aa1f32eade1018f036101ad968e5ed5a202d2a37ed2b301fed8a34ffca402e7030302018902432efeea7dab3efdb37f80ab02898ced6703011798a601aac0ed0f97c91f98a703b18101addbb24193d302df030201042af3c13fa2cf22c73fa48701e907d5bb0285dbd312fb9506df030d0201020402150205029c8901bdc79701839cba130304024e02000201020702190201021d020b02520250020102190203021d02040216159a3f959d2ee6d72fc6d90289bcce4f0320021b02010206020d020c020b020802040254020f02000201021202070205023502140213020b020901ad91bf01fecdf502cdd401fed3d401cadf18c7bf4ff38606af032e027e08800301048003078802018554dbeb07879801fb89880581af429ebd09fbb6058daf019ccc8e04ff0302b4021102200278020002510201cc04aa8c1ba601bdb5f27ff0fe518686018f030701fde37fa0e25ec3d63fe19c28a2900297033101ccf501fef08f7eeff45e92e85fd2ee088ad60397032e7ec7de09bbec3ec7d12e998b2093a02ef98d0493b3d505af035456ade2078bed01fb8ddd05868442a392059284019cd0e304df030a02032a87c87f9daf1f9da01785fd2aee9917b5fe01a3e9fb069f0301021a020c021d0209020402067f95881f94f916fdd617ad)) (W 0x1f099e207cf35e7a04de6df1f0304028ba4d912f8820ec08869cfcd01ff95950187dc8202af0324018b9229e8961efc9901d68c993fcbd2570312048003293f99ca01849dc00ed7f20ed889019d9fe701ede0db5f03020280032302800300020602081ec4da0da2b90da2c746c99f6ee9d901c8a6b2018ceab401bf030540031a0200020d028003160245020a01170102e601ad85860ec19b0a9d9c03f6f5a935f9d301ab0301fe3eb18f42d9fc0192a5c80381c8934b034e3edd8c2691a501d5d7b5029588cf47031a01060100024002477ee5eb65db18cefb049ff902b887f571b3965f030198020b021c01ad9f9206dba706dfcd02b9fdb319f29c3b032d02080228028bb9e017f6f427fef402ebb085170307010550ecce03fe8cd63199d401a389f701c7e237031101a4bbc07eebb422cfd87eabd048b7de3e03280280033102064003020180030306d6cd0dbd9c02afd4b401daa18b289ea84f030102073fc7c53da47df0b17fb1935addd92f03011e93b701eae7ae03ac999f1e92b117030006bce01eb1bf01eb85b602d7bf821eb0b93e031025ab32b97de5c601feabc01e0300018003020226020302040207010601007f86f80ccbaf03b9c10185b59d2fc48901cde59101b70302010601390205d2020d0201ab7ef8b05e9ba47ef3e236aabb270303048003663efbc07bbd2eccfa01d5fcc368ad896bb9da02af))) (B (B (B (W 0) (W 0xa601f9f5f701cd031301aabdc97f94bf01b5c4e71cd9a747032f2ec19502d5c28d1a9d8f01eed4b702c503000880034802510219020195012f0202c8020f7f8dc61f8db72ab6d501bdb0fe0f03070256528ea301aa8bd901bc8def01ac88f0018b0300021c02d591ed06bfb93fb83ac58c0385b9ff3cfffa7b030a02010201026b0101e20204026302210202023002290221023f022201a3dd9402feb8a732fb965ddaca4d032b02145698cc29e18051c7fe019093a901b7b7c75d032729e9f27effd90197d3880abfb214f2d1018181da4de28402df03018253f7dc01d5d0ac01ccb00190c3a502f4b5aa1f03510480031b02330b8fc42aa09d1ecfa703fed7ab74e4e86d03230237010a2aa0a54fab369a9304cda1e16a03050212022f0110010b01090101af04800303020b04addd0bc9c001adc4a23fc0f8019bc5ea1f030202dbbda37fb6cf03031304bb935eb0e801add1d85ff0ee27032e021409ccfa1a84f402fa94da2ec20297c39102c7032d020002131a819229bfa202fa94da26fe03bd0297b7eb02af031e023704aa835e9fd801adc0c8019bbeb627037314b4af01feffbb21f1fd04f9b209f3b934d6e601f3e3f201ef0334010a0480031f021a0278020602070280033c04800307020117c48f0ec3ee7ec3dd03d3f7dc1c88c54f031c0180037402190241021102150204020402000207020d010f021a0257)) (W 0)) (B (W 0) (W 0xdaeeae1b03130207778c02dababa01ea9cef0b0303010d020027add901aee9cf01abbf9873add117030c021f0220020502037ef78b5e9d9d5fd6e772c0d319ecc7018f030702010208038ad45eadce67cb963fcb9472e7f12f030a06c9c701cfcacb01e6b8a007031337c00c9901bdd28c01808d9801e786821f03040203020c038df25eb0ec67ceb43fceb272eead1f03510293b70190b3b40196b00f96ae028198ae64e0dc02eefa04f7035c028003551e8ea106c2f101c1fda204d4a2940f0311011002183f83f3028c989954d8bc26e18b4cea9202cb031f02110204020e0101ae0128028003020280037454ecb542bced0591f90bf7cb06b7db12d5e5028795ca02df0367023a020c0218020b3ef7f802a2ba9d54ccc126c99526d8b601a7030701800303020a02070213048003020215048003060480030004c1972fbd89019af59f03f28201ff90a202b4e3800ad49f04ef031504d7af09b7bd2a88bf04b6c52ba5fd0280bed031b18304ef0309020102030204022414f2d316f6cf1f8eb401aab79301b891df5fa8fa06b5033344d847d504acf542beba01d7b3c90197caf2039b030154cdf409e6f50bbacc02ecb4af01aeb0a92f030e09a1f30eafe308d3b30480e3c96794b10197034401103eb59102d586cf02f0bbe958b8cf33031f09beef0eccdf54a18f04819dc16794b1019b031f06e9d029d3e801ffd5a2)))) (B (B (B (B (W 0) (W 0x80d6ad019b03230104011c048ebb209de47dabe75986c77fd5ad5b030c010f0107013202320223022212b8e70497f5e201ada2c20b85fa41fadf5b033d1ffcfa01d5f0da68ddfb7fb4c37ed882570308020102011ff4a017e7b702e1fa8c29031a02230280031529d0d101adaa937ee6b8019cb7ae7ed0d31a88ce4be49b03cf032b011d0ec6fa41d9e902b9e98409bb9601ff95f70198c2e0038f03000efa95428d8402ba9c9f09eeb102fe970198f5fb02cf0308023f0f829954d6ea04c9f469c09a01fbc2c14bd2d505aee803cf030002460480032a02000222024c020d012d02010201020202030208040002040220022f020e01d387ba09d0b501d6fa9c018acbd92ec69a019b0300021402270204020355f68302b9f69a01ffb0a336a09a3d87f9028f0300020d02b9f2af01ffa8cd0198cc8b07031d0203020702070226048003150229048003005490eb03dce955de8d03c0dbbe5c9bac018f035001add1f60be4e278dda67ddbd14b030a0223020b7ea4e70891df02b297bb02f9d5a12b03230238048003350fd5e57de5a15986c7018503520102010101ad93f509aad47ed09a01fed68a019ca19020edb701bb031502000280030217899954ddd22ad9fb0290f3f02b033402800370011c01800309022302610102013501470280030f018003420210040302020180031101ff91911a9a8026e2299e0185b08040)) (W 0)) (B (B (W 0) (W 0xb7ef01aaafc940d88201d4fc8801a30318028bd98502d5c8b9018299aa11cbec01a3031f028bcce902d5bc9d01828d8e11b3b45303310207010602060112088003080202020e020102031f88a804b5c10f88a426a2b101fff2b20790ac0ad0c301dd88f007af030182025c0203022a01ff88b542a09a3f88b556ac9057dc8738dff601ed03090245010001030204019bba018edf018fbed501929fc31bf5b05584cc019cd3d104df0300020102020100020403a9ea1f90b00390b456f2ba01c9f0dd0196eb6c918401df030d02000393ff1efac502fac976f8c901a9bef901af80d50782c9018180018c979306ff034207a6f83ef48306f48b019bb7f30f848b539d8202b791bb05af03001f89930389977be8bc01a4eca10791970ad2990187c4bb02df03001ec9d602c9da028fe8c10feda215aefe43d08528de9502b9d3be05bf030803acfe01f3ae0393c856f5ce01c9f3f10199ff6c9498039f030c0130038e9bc702de8baf4fb68115030301c6ddd901aed5cd01fee2930fd0b127aaf501ab0305010304bace02defcad309ad350a6ff01930334010002df868a22d6c330ae8d50b0dc27031d020c02460214025401e9b7ed0394b704a89602fb8102a5fa8d37eae003d3030102f5f20489d102dcbc02a5bd8337eae062f302b9e6a006cf0302020302140280032b0119020c08d6c7018599fb01aa91d57eeca20280ec)) (W 0x7f999005f9e73ae79404b4bc28f1de03ef0301af020301230f94cd01d89bb614c9ee0cda8476b4df09cfad52c9f102ef03018154dad518b323849a5e8bfd02c993823703030283c38c03fe87fb0cf9874ceaa51b030e010a013401d88fbf14bdf70cce8d76a8e809c3b652bdfa6f03160180032a020402800300027151efd201ff87ec54dcd034e7be29a8b5019b034301fedddb3eddd31492ec01fee1d30ca38275fddd0998ab5292ef07cf03353edee701a4aeef7edee301aa88ec6aee9422b6b652d0e903d703127ef0bd70ad01a4c0bb25dd8d01b2e4fa21f5bf2db1ea01ef033b01150201cd1f88c05fe1b80388bc01fddb9279b1e001b3036d5ece8302db99c93ecea5018596a914e18f2f0300020001becce52a94e67ecda93ecba9028bddb22af2ff5f030301bebdba7ebdfe028bce872ae3d4170317568bc301bef9fd7efac13ef8c1028b9561b5f201af030b01ada8c30eedee02b9b9bd070319021401beacc129f4c27ead853eab85028bbd8e2ad2db5f0307014302040201a50201811ef5b17ef5c129dff31a809e01edb5d413eaf101a5dffb05cf034c028003060480030c012f088003007ee7d429d28619f2b101eda7e713dd8401a5d28e01cf03243f8ee80ee001aab8ed0f93ec5cbaaa1482cc61e4d503af030c3f8eeb7f8ee701aab8f00ff7c35bd6da139efc1194a102df032d3ef2dd6df88701b2b0bd))) (B (B (B (W 0) (W 0x3b0c1bd3eb3ed0f99e601acf7d601ffa39c01d503320fe78a09dbd801adc4fa02cdd2aa08edb63703122080b102dbbc9203d3fb03fe8c89170356028003018e020201aaa1e201adbca70280acbe450301ac02200480031e0480033e022201add2cc12958b0588f806a5d902b2a0c3028f031904800317023a0119020f0102fd0176020b022e02800301ed0201bb02150235020f0880031c01feccc43eccbc01fed0bc38e2e62a9dae0184bc8139d79905b7030b08800358022d020b0480030c026f0201021302010274011c011e020b0204e25f8aa150e8a30186b09e01dfced5270301a102018e01feebab3eeba301aa94b901a6b9df2abc9517a2d62782d005b7030402130f99e13f99e901aac2ff01a796eb2aeadb17a2d627dfdc05b703470f9c8903b5c73f9c9101aac5a7019fa1bf2aed831f9cd21feab006f7030d3ee8e50fcede01fee98501adacce34a9f001cbe39c02e70302b3048003770280035903abc93f929301aabba9019f8dc32ae3851f9cd21fd6b401f70301e50200020102010203020102000216020404800300024b0254011b0101f801fec5f41eddee549aa50289eefe14cf8c50a9cc2d8ff501f703000480036b02000201020202000226027802000200027c0880031b54aceb06db01fed8b818c19936abe7018f88df3df1f60182b49107db035c0201020102020207020c02000201026b04e3e2)) (W 0xd8a5318801ff030440034e0280031402130117011902bda7aa26fad503dedeea07031501333df0bd2af2d40198ffff019ee9d5270376022e0108015e018003020101980144020e0214010d0119021e023f020002080106028003557f91ea4ddbbf1a99ec7093c401adb7f90aa3cf02b7030504800316010b0116011b014e011101050124020302800308027e01320204014f0115012d0180030e02031bb5d57efbd93ef9dd019ce3a234b3d77fce9c01f9030a01007f959b3f939f01b0ada2219cdb20dccf41ba8302db031a37b9b11ec1b27ec1c202bae2d368e7ae02bc8401fdfcc303db03057ed7fe03a193ce02e3ab41eade02e8fc01fdfcc302b703019701090124015d02000201db37ff8d1f878e7f879e01dad49c6199ef0e88fa02eb03039302190480030108800302a2010b015c05a3f93ed6ee0ed78b059156eb32f99f1ef78b0391f4ae7f83b803ff03260180034201220480031403c9c6dc02b0bc019c8cd847c4f801a5030802000190848e0f918c2f928f56a4966ce3cc19e5f937d3c801fe03171f979f7f97af019ce8a502f4ad018de642aa8f0183c88201df03001ee8d97ee8e902e1aebf42ea9030da41fbc90183c882039f0301985eb88a37a87eb7ae27e19c0397cec40396031402000201e3021b010902090230088003210fbbc201fed78802b9f8f506b9b002eca20198d2d16f030e011d02640201)) (B (W 0) (W 0xc0028ba5c028fafd01aac4f902accfbc3c9fd73f030c7f819101aaaab21f818d5e859101a3d2a202b903170280030001fea68a78bc5cc6d301a293e43903150272023402cc802ba7a309a6c30d88a301c8b88c0482cffc3f0319020002b7ff2b93a20992c20cf4a201c8a48b0482bbfb3f030906f6d458ad9c14abda0392ceeb1e0303bb078ebe01e5917f90cd169dd901819db86192d52ad88222cfee03fb0301b60201ae025402019301ada1fa01aaa39a768ac143030002ca82e901aa8bba75f2e113a7e61b03180207020613b3b743b601aee7ce0b03410214020c028003192abdb201fef3b71ec13ef39a4ec7e61f93b77d0303010b010102fec101aaa8c60af2e8768fed01dfc1fc2f0301af0231021501fefefb14b48c22b992019bcac350e5db01ab0301987ecfce0ecfed4e80b202fdaaf901d6deb137036c020901fed88101fedde001b0ddcf43030e01450101a2048003370227028003230201d901bec4fb29a9a403a69ef30189b0ff2b032d021a02019f024102370df1d302ccd4845ea2bb07030001fed58437d2ec02c2d9f6430306020a020e04040b92b404bfaa05b4ea02afc4fd019be9926b03010202020002800305013f0216021101bd90f57fcc8101abc09a0703020211020002010201020a0245010306e1d601bda7ca7fe2d6079e800f032002240201020e0200010b011b2ab12ecdc42fadc602b9))))))),46351,⟨[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4],#[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44]⟩⟩

private def factors : Array ℕ := #[13,19,43,47,61,127,151,191,257,281,383,487,751,1117,1123,1531,1663,1951,3061,3301,4111,4831,5503,6007,6121,8191,8221,9661,9931,12241,15493,15583,15607,16381,16447,19861,20983,24481,26407,28387,31231,39103,39727,48991,50647,52813,56773,71551,91621,97927,98047,101293,115363,131071,143743,147073,154591,167863,183487,190753,195967,202591,249727,251263,262111,263071,312643,335743,366787,366973,388111,391711,405157,405781,420367,454183,499423,499711,524221,524287,567943,571903,572311,624727,625663,699007,770047,776221,783421,783487,810343,810367,811561,851863,933607,1004743,1026667,1048447,1048573,1052287,1144621,1149943,1176583,1178641,1236727,1270531,1397761,1554733,1566847,1568767,1620631,1620733,1689607,1816831,1911961,1983103,1994623,2069503,2096893,2104567,2271001,2288287,2289247,2357527,2473453,2482741,2546101,2664967,2795521,2930401,3079627,3088087,3104887,3109213,3135487,3241471,3405823,3995647,4194271,4209151,4216063,4578493,5591041,6152191,6176173,6209773,6267367,6647623,6758431,7928863,7995391,8037943,8038783,8421463,9084007,9087103,9193741,9429127,9430111,9432061,9995647,10738303,10800997,11184127,11721607,12534271,12535807,12984703,13520383,13631383,14534647,15990781,16075903,16077463,16777183,18824263,18860221,19633183,20368423,21475231,22368223,22368253,23895847,24412447,25970047,27257983,29063107,31975711,31981567,32142463,33292033,33548287,33554167,33640447,36612607,40738021,44728351,45083263,49209343,49217527,50138623,53179303,54493183,58039633,58138621,63918661,63926143,63963007,66572383,67108351,67268671,73225213,79152991,81314047,81476041,89456671,90166183,93945667,98435053,99356287,99356671,100278271,103068373,108161023,109038487,109051903,127860223,128620543,134537341,147099871,150602623,150880693,159860863,187794703,195591937,196870111,200555743,236535421,236593141,255311743,255721471,257239111,293023231,301732351,314128657,357826687,375067423,391183873,414881791,415547287,436204183,436206367,473070841,473186281,511442941,511705021,514478221,514478431,514586623,532610821,536866807,588315907,633335071,650511871,651802111,687082567,721329463,802193407,802224127,831041503,865599487,872413567,928782727,930047353,1023410041,1028956441,1073733343,1176702847,1266520351,1266669841,1293429721,1431308287,1574961151,1577046271,1604445943,1604452351,1701791743,1744827031,1889718091,1892747551,2045763583,2057912881,2147205121,2147477503,2147483647,2863132543,2885156863,3154110403,3209166847,3489654271,4084987903,4261412863,4305195007,5497648297,137422045183,137437872127]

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

private def a0 := C 0x596c00028e01c50890c401b6c215a2f70fffe0340d0504031935074e0025 []
private def a1 := C 0xd442b01be0108948f01b6eb15acd11ea1c0804e07050403021b018801c00971001f []
private def a2 := C 0x18792d02ca0808948801b6eb15acb5039cc0a04e3507050403021b018809690021 [Z a1]
private def a3 := C 0x33290272270893b401b6e915aacd039cc0a04e35070504031b7908630021 []
private def a4 := C 0x82a0073320893de01b6eb15abc2039cc0a04e351005041b018307610021 []
private def a5 := C 0x214b1401cc0e0896d401b7e615b3c107ffffe0401b040510354f019008740020 []
private def a6 := C 0x153f0201b4010897f401b7fe15b7863d94828001c001881b030405074f01d8090186001e []
private def a7 := C 0xa7f0602e7010897bf01b7fa15b5ea2affa7a84f07050403021b40018801c00a0183001f [Z a6]
private def a8 := C 0xe531801ce0e0898d301b88215b98407ffffe00188401b02030507354f01960a018c0020 []
private def a9 := C 0x53414b019e0f0899dd01b89c15bbe707ffffe0018a401b02030507104f01960a01860020 []
private def a10 := C 0x17553301ea100895f601b7b315b1b703e880804f35070504031b407909750021 []
private def a11 := C 0x10441901b10a0895b201b79a15b08603e880804f35100705041b4075097a0021 []
private def a12 := C 0x3f01814d02c7030899b101b89a15baec03e880804f1007050403021b40018a0a750021 [Z a9]
private def a13 := C 0x302802005b30f0897b101b7fa15b5b903e880804f3507050403021b4001880a7b0021 [Z a7,Z a8]
private def a14 := C 0x1be610301f60d089be801b8ef15c1a20ffffdf8018a5605021b40690196080183001f []
private def a15 := C 0x6501bb0303e10e089be701b8ef15c19d03e8808069401b02040556018a08720020 [Z a14]
private def a16 := C 0x223e0201a203089b8101b8e915bf8501cff0805635100705024067086c0021 []
private def a17 := C 0x11431b01b2010892d801b6ca15a8c9679088401b0203050710354d096a0022 []
private def a18 := C 0x12028f3505ec1108939b01b6e515a9fb6790881b020304050710354e095e0022 [Z a3,Z a4,Z a2]
private def a19 := C 0x5002b70906af04089b8001b8e915befe679088401b02040507103556096b0022 [Z a16,Z a15]
private def a20 := C 0x4470201ba38089ab901b8e715bdc4679088401b03040710355508640022 []
private def a21 := C 0x38058f01cd0ddd120895aa01b79a15afe7679088401b020304050710354f0a700022 [Z a11,Z a10,Z a5,Z a13,Z a12]
private def a22 := C 0x2420201b818089ed801b8f415c8db01a2d4884f35070504021b426109740021 []
private def a23 := C 0x21260c6902089f9a01b8f615ca9301a2d4883519070504021b4262096e0021 []
private def a24 := C 0x293e0001ab67089e8901b8f415c6ff47f892421b0204193546075e0022 []
private def a25 := C 0x5301a21003b919089ed701b8f415c8d447f892421b0204050719354f096d0022 [Z a22,Z a23]
private def a26 := C 0x43521301d61e08a1ff01b98b15d1d401cff080461b020310354d7608710020 []
private def a27 := C 0xe019f1303ae3608a1e701b98b15d18f01bdc0f84d351003021b466108700021 [Z a26]
private def a28 := C 0x484e2a01d90708a39d01b9a015d58003e88080561b02041019354f01840901800020 []
private def a29 := C 0x20570001e77708a58301b9f915d9eb07ffffe001884f190403021b57018a090180001f []
private def a30 := C 0x44452a01b50408a5f601b9f915dc9403e88080571b02030410194f018a09750020 []
private def a31 := C 0x7830087c0408a4d201b9f115d8ec03e88080571b030419354f7908750020 []
private def a32 := C 0x18430601af0508a7f501baa715e1d803e88080764f100403021b46018a097c001f []
private def a33 := C 0x3c3e0201a40208a8f201baaf15e49902fb81ee01844f350403021b610188090184001f []
private def a34 := C 0x15018c0802f31f08a7af01baa515e09a01ffffe0461b02030410354f7609770020 [Z a32]
private def a35 := C 0xa380001a64208a6bd01baa315ddd301ffffe06146020310354f6708770020 []
private def a36 := C 0x1f3a0201a10a08a6f501baa315def901ffffe061461b0410354f750801800020 []
private def a37 := C 0x3360201891508a8bb01baad15e38d01ffffe061461b0304354f79087b0020 []
private def a38 := C 0x12e0201840208a9ea01bab115e6db47f891806735190302466201ca080180001f []
private def a39 := C 0x1a2a13720108aa9801bab315e7df47f891806719100302466201d1087a001f []
private def a40 := C 0x115d5101eb0308abc001bad615eb9001ffffe0621b020304101935018409730020 []
private def a41 := C 0x201a12103b00308a9e901bab115e6d101ffffe0624602031019356708710020 [Z a38,Z a39]
private def a42 := C 0x14610401f60c08aca201bba715ed8601bdc0f84f3519100302466708700021 []
private def a43 := C 0x201a53003bb0508a38f01b99e15d4d601bdc0f84f35191004021b4656097d0021 [Z a28]
private def a44 := C 0xc02ba7606bc0408a9e801bab115e6ca01bdc0f83519100403021b466209700021 [Z a41,Z a40]
private def a45 := C 0x4302885505ba0208a4b401b9ce15d89101bdc0f84f3519100403021b5709700021 [Z a31,Z a29,Z a30]
private def a46 := C 0x2b480001c57308adcf01bbc215f0c501cff08057021019355667076c0020 []
private def a47 := C 0x63580301e12808ae9a01bbc215f29047f89256351004021b466108710021 []
private def a48 := C 0x5b01e41a04da0108ad9601bbab15efa947f892461b020410193556086a0022 [Z a46,Z a47]
private def a49 := C 0x601da1304d76908a1b401b98b15cff747f892461b02031019354d08690022 [Z a27]
private def a50 := C 0x10a88028d1adb0608a38e01b99e15d4ce47f892461b0203041019354f096f0022 [Z a43,Z a45,Z a35,Z a36,Z a34,Z a37,Z a33,Z a44,Z a42]
private def a51 := C 0x1a410001a55b08aefa01bbc515f48347f8921b02030410193557085d0022 []
private def a52 := C 0x1f4b0001cd6a08b0ba01bbcc15f7f001cff080554d1b0307101935620901800020 []
private def a53 := C 0x2d3000765d08b1e101bbcf15fbaa1ebfff8001ae564d1b0510356101c109019e001e []
private def a54 := C 0x17d0802b47408b1ca01bbcf15faef11bad4806135100705021b4d5601ae0a0192001f [Z a53]
private def a55 := C 0x4d4d0001c8019a08b2d101bbda15fdb701cff080564d1b020507101935620a01870020 []
private def a56 := C 0xc20005a2c08b4b001bbde1682a909d8e0bfe001d5350503021b4d7602a5090194001d []
private def a57 := C 0x1a5c0601ef0c08b4ee01bbe41683d252dae29a761b02050710356201d9090183001e []
private def a58 := C 0xc670602a15508b48701bbde1681b152dae29a764d1b020305356201d5090189001e [Z a56]
private def a59 := C 0x101fb1c05aa5608b48601bbde1681a301ffffe0623510070503021b4d760a0181001f [Z a58,Z a57]
private def a60 := C 0x561b00547108b3eb01bbde1680cf01ffffe062351007051b4d617509018a001f []
private def a61 := C 0x186480501be3808b6c301bbfc1687ef01cff080614d1b020305354f690901810020 []
private def a62 := C 0x3802d92207a80108b3ea01bbda1680c701cff080614d1b020305071035620a01800020 [Z a60,Z a59]
private def a63 := C 0x4a3c000194018608b78b01bc811689ad01cff080614d1b020307354f700901820020 []
private def a64 := C 0x19101ab0303c301a208b08201bbcc15f6d66790884f35191007031b4d55097f0021 [Z a52]
private def a65 := C 0x1b5c0201f31208b7ff01bc81168bc9679088351910070503021b4d620a790021 []
private def a66 := C 0x1c02a20b05e2019108b1ad01bbcf15fa996790884f3519100705021b4d560a01860021 [Z a54,Z a55]
private def a67 := C 0x1608df3716f901a308b08101bbcc15f6cf3fff804d1b020305071019354f0a780022 [Z a64,Z a66,Z a62,Z a61,Z a63,Z a65]
private def a68 := C 0x83f0601ad0c08b9b901bc9f168fbc0ad59fe076564f1b04071055018a09018d001e []
private def a69 := C 0x1c101920d03820e08b9b701bc9f168fae01cff080564f1b0407103555610901870020 [Z a68]
private def a70 := C 0x48330001827b08bb8f01bcac1693f003ffffbde001c0696103556201f307018d001c []
private def a71 := C 0x4019804038b018608bb8401bcac1693c901cff08062553504031b6169087c001f [Z a70]
private def a72 := C 0x7601c41803ff018b08baff01bcac1693ba7ffdfe611b03040710355562097a0020 [Z a71]
private def a73 := C 0x2e028d1805b2018c08bafe01bcac1693b647f8925535100704031b4f6109790021 [Z a72]
private def a74 := C 0x3b2c067c0108bdf001bda7169b9411bad4808080019d6102050710566202b1090199001c []
private def a75 := C 0x11e14560108bdd201bd93169abe11bad4808080019d020507105662018a02b009019b001c []
private def a76 := C 0x2701863802f80108bdd101bcf9169aae1085a080018a62561007050261019d09018a001d [Z a75,Z a74]
private def a77 := C 0x2a2300501822308bfb801bdcf169fae03ffffbde001c062021b616901ea01ff0801a30019 []
private def a78 := C 0x1f66e0502a33508bfa601bdcf169ef479ffffe001c062021b6169019601ea08019d001b [Z a77]
private def a79 := C 0x29560001df7f08c18b01bdd416a3c707d080808001c0611b04566201b502870801a0001a []
private def a80 := C 0x16018e0002f901a408c0e601bdd416a2d90fa08080018a6256041b616901a3080193001d [Z a79]
private def a81 := C 0x1502d20506eb3808bfa301bdcf169ee903e8808069611b0204055662018a090188001e [Z a78,Z a80]
private def a82 := C 0x2d9570701e60208c28a01bdd816a68601ffffe0761b04050735566279090187001e []
private def a83 := C 0x201c13804961708bdbb01bcf91699ea01cff080625635100705026167090182001f [Z a76]
private def a84 := C 0x2a4018d0b02e70108c28901bdd416a68201cff08062563510070504021b760a0182001f [Z a82]
private def a85 := C 0x1b9630001f9029c08c39e01bddf16a8fd01cff08067563505024f6169080183001f []
private def a86 := C 0x29d05e3660f961808bdba01bcf91699e27ffdfe611b02040507103556620a01810020 [Z a83,Z a81,Z a84]
private def a87 := C 0x4b3e000198018908c4b101bddf16abe57ffdfe614f1b0204053556690901820020 []
private def a88 := C 0x13e00019d3f08c4fb01bddf16ad9947f89256351910070504021b620a7a0021 []
private def a89 := C 0x7d3800019501b508c5e101bdf716afa37ffdfe626035041b61690777001f []
private def a90 := C 0x35390001926e08c6a801bdf716b0db7ffdfe614f071035606707750020 []
private def a91 := C 0x1983007760108c7f401bdfb16b4f103ffffbde001c06202030576019d028708018b001a []
private def a92 := C 0x19001880702dd5108c7a401bdfb16b39c0ffffdf8018a696202030576019d087f001c [Z a91]
private def a93 := C 0x4601df0704b65e08c79701bdfb16b2f37ffdfe62020305071035616709740020 [Z a92]
private def a94 := C 0x101d90004a901da08c5bc01bdf716aebc47f8924f1b040710193560086d0022 [Z a89,Z a90]
private def a95 := C 0x10483250ab21008b9b501bc9f168fa647f8924f1b0304071019355509720022 [Z a69,Z a73]
private def a96 := C 0x102a60b05ea0108c79501bdf716b2e547f8924f1b02030405071035610a720022 [Z a93]
private def a97 := C 0x602bf1006d969089e8701b8f415c6f33fff803519070504021b42085a0023 [Z a24,Z a25]
private def a98 := C 0x187500701d90608a0c601b98415cdcc3fff803519100705031b43085f0023 []
private def a99 := C 0x690bb502ac1ec4010892d201b6c815a8af3fff80351007050403021b40095d0023 [Z a17,Z a18,Z a21,Z a20,Z a19]
private def a100 := C 0x1109b45318d301a408b08001bbcc15f6cc3fff80351910070503021b4d09650023 [Z a67]
private def a101 := C 0x20ecd02bc26de018708a19601b98b15cfa53fff803519100403021b46085c0023 [Z a49,Z a50,Z a48,Z a51]
private def a102 := C 0x1b108e029629c01108b9b401bc9f168f9f3fff8035191007050403021b4f0a6b0023 [Z a95,Z a86,Z a85,Z a87,Z a88,Z a94,Z a96]
private def a103 := C 0x127006c280892ab01b6c815a7c33fff803519100705021b3a085e0023 []
private def a104 := C 0x7380601ab0208c9eb01bee516b9c12ad580401b020507104507530022 []
private def a105 := C 0x5420201b34208cace01beef16bbdb2ad580451b0210194606520022 []
private def a106 := C 0x43630a029c0308c9ea01bee516b9bc2080803a100705021b4007520023 [Z a104]
private def a107 := C 0x155b0001e47008cbd701bef516beb9208080421b0204404606520022 []
private def a108 := C 0x103c04019d1908cdc701bf8316c3962f8080461b020304104e07510022 []
private def a109 := C 0x301910602f61208ccff01bf8116c1db20808040100403021b4607500023 [Z a108]
private def a110 := C 0x22018b0802da7b08cbcc01bef516be9c20808040070504021b42074e0023 [Z a107]
private def a111 := C 0x5302f43107a97c08cbcb01bef516be992080801b02030405071040084c0024 [Z a110,Z a109]
private def a112 := C 0x437bf089d019280290892aa01b6c815a7b92080801b020304050710193509580024 [Z a103,Z a99,Z a97,Z a98,Z a101,Z a100,Z a102]
private def a113 := C 0x7c01e21004e00408c9e901bee516b9b92080801b02050710193a074d0024 [Z a106,Z a105]
private def a114 := C 0x16540601e20108d0a901bfb616caa820808010070503152139074d0023 []
private def a115 := C 0x12500601d40208cfa001bfac16c7af2080802410070503152135085b0023 []
private def a116 := C 0x303e00019c6e08d1be01bfbf16cdad4bbdf84235210228384662080180001e []
private def a117 := C 0x19901f41305960308cf9f01bfac16c7a801f48021150305071024074a0024 [Z a115,Z a114]
private def a118 := C 0x2038c13088f0408cf9e01bfac16c7a501a3f8100705040302152108470025 [Z a117,Z a116]
private def a119 := C 0x1408308fb01a88d010892a801b6c415a7a94bbe150203040507101908460026 [Z a112,Z a113,Z a111,Z a118]
private def a120 := C 0x15f0401ef0108d2ae01bfc116cfbd408010070605040316073b0027 []
private def a121 := C 0x3350201972208d4cf01bfdc16d5b42080804002030607264c07500022 []
private def a122 := C 0x23551101e64408d3f901bfcb16d3cb208080261907060302203508570023 []
private def a123 := C 0xf01db2704d34508d3f801bfcb16d3c40785a42002030607192607460024 [Z a122,Z a121]
private def a124 := C 0x3e2702720108d6f701c09516dbd607ffffe001894f260706022156018a090186001f []
private def a125 := C 0x4d332901880608d7dc01c0ad16dde207ffffe0018a4f1107062156019a087e001f []
private def a126 := C 0x2400001b04208d6b601c09516daa2058fb5805635210607114f7808770020 []
private def a127 := C 0x4018c5502e80108d7db01c09716ddde058fb580562102060711264f018a097b0020 [Z a125]
private def a128 := C 0x1aa3400018e01de08d99201c0f116e1c306f78ff871261107022162018a0876001f []
private def a129 := C 0x54f0001cf5408db9001c0f516e6f402f8fbae01832611062162018a0771001f []
private def a130 := C 0x75018f000382028408d8ec01c0f116e0d501ffffe0623521020711267108710020 [Z a128]
private def a131 := C 0x284d0001dd7508d9fb01c0f116e3d701ffffe0623521060711267508730020 []
private def a132 := C 0x4e03830a0897028508d8eb01c0f116e0ce01bcbdd826110706030221356209690021 [Z a130,Z a131,Z a129]
private def a133 := C 0xb430001b04e08dbee01c0fb16e8e501bcbdd84f2611070221357108700021 []
private def a134 := C 0x6d069e018910d21008d6a101bff616d9e216b1c4261107060302213508550023 [Z a126,Z a124,Z a127,Z a132,Z a133]
private def a135 := C 0x9530001cf5c08dcd001c0ff16eadd01cea81911070603022607430025 []
private def a136 := C 0x909ad01b418ef4708d3f601bfcb16d3bd79f81302030607111907400026 [Z a123,Z a134,Z a135]
private def a137 := C 0x475b0201e92b08d39b01bfc916d1d479f8130306071116063a0026 []
private def a138 := C 0x1f6440301ae2b08ddde01c1a016ee901084f0a08001e27c56160705004001d102a60a01b0001b []
private def a139 := C 0x4b3f0001a1018a08df8e01c1a316f1d807cfbfc08001d1400507163e56029308018d001a []
private def a140 := C 0x14019b00039401af08dee901c1a316f0ee0298c3fa8401d1400507163e5601f108018b001c [Z a139]
private def a141 := C 0x1af3800018e01e708deb101c1a316efe00298c3fa8401d1400007163e7c01ea080189001c []
private def a142 := C 0x3a410201ad1008e08801c1a316f48b3cfbfc807c563e3505004001d2080185001d []
private def a143 := C 0x1002c50706d60208ddc301c19c16edb53cfbfc807c563e160705004001d1090188001d [Z a138,Z a141,Z a140]
private def a144 := C 0x202700634708e1fa01c1bb16f98301cfffe598018a3e070340018001f1077b001b []
private def a145 := C 0x1a761402c01c08e1b101c1a716f7b401aad0826a40000307353e7c0872001e [Z a144]
private def a146 := C 0x3303da0b09d80508ddc001c19c16eda055a882403800050716353e56097b0020 [Z a143,Z a142]
private def a147 := C 0x7b580501ec0208e3a301c1c116fcc807ffffe001915638190016353e01ae090196001c []
private def a148 := C 0x19e640902842508e5d001c1dd1782d9018bdce04f3e35160300194668090182001f []
private def a149 := C 0x77661702815e08e49801c1c616ff83018bdce04f3e35160300384661090186001f []
private def a150 := C 0x13540601d90308e2be01c1bb16fab4018bdce04f3e350319384652080182001f []
private def a151 := C 0x25520001d57708e4fe01c1dd178184018bdce03e3516030019384662090180001f []
private def a152 := C 0x222e00755008e7e501c1f91788ae4bbdf8563e351600384661080181001f []
private def a153 := C 0x4f4b0001cc019a08e6b801c1e61784e54bbdf846381903353e52076f0020 []
private def a154 := C 0xf400001a54f08e78301c1e61786b14bbdf846381916353e5407760020 []
private def a155 := C 0x19a03fb2b0ab90408e2bd01c1bb16faac4bbdf8463819000316353e4f097f0020 [Z a150,Z a147,Z a149,Z a151,Z a148]
private def a156 := C 0x4a3d06019a1108e8a401c1f91789cb4bbdf83819000316353e57086d0020 []
private def a157 := C 0x1de4a1601c60108e9aa01c1ff178ca701fdfbfe8601c0625207057601ba01e208019a0019 []
private def a158 := C 0x19b019c1603931008e99b01c1ff178bfd45eeae523e35070503384f61090185001f [Z a157]
private def a159 := C 0x3e3e0001a57c08ead601c295178fde55a882614f050716353e546809018f001e []
private def a160 := C 0x17550201e50508ebd201c2991792ac01aad08180018068543507196201e2080194001b []
private def a161 := C 0x75f0201f65908ece801c2b41795b355a8825d4f050716353e566809018f001e []
private def a162 := C 0x19260401801f08eec401c2d7179ad12ed0ff818002a801e26256006101d102a002ad0901d50017 []
private def a163 := C 0x9721b02d10208ee8801c2c01799a5138bffcc8002a001d1610005566201e202a80901bc0018 [Z a162]
private def a164 := C 0x1b28026e0308efb001c2dd179d952ed0ff818002a601e27c5605006101d102a502ae0a01dd0017 []
private def a165 := C 0x7530201e71a08ef9901c2dd179ccd1fffbfc08002a501d16100050716567c01e202a60b01d10018 [Z a164]
private def a166 := C 0x7a401101ac0708f0bc01c2e317a0851fffbfc08002a601d16100050756627c01e202a80b01d90018 []
private def a167 := C 0x801a30603b81b08ef9801c2dd179cc41084f0a08001e27c56160705006101d102a50a01b20019 [Z a165]
private def a168 := C 0x1b01a91f03f30108edef01c2be1798d11084f0a08001e262561605006101d102a00901a90019 [Z a163]
private def a169 := C 0x11b04610808edd401c2ba1797f01084f0a08001e27c625607006101d102990901b20019 []
private def a170 := C 0x13212018a0108f1f501c2f417a3e00adfe0808001f701d161000716627c02a20901ad0018 []
private def a171 := C 0x2c46b0b028c2508f2e201c3ac17a68307cfbfc08001ea7c623e1607006102840901a20019 []
private def a172 := C 0x38743802be1b08f1db01c2f417a39507cfbfc0807c623e1607006101d101f70901a00019 [Z a170]
private def a173 := C 0x1be3f0001a301fd08f49401c3b717a9df0bf7ffb8b00284563e16070561028002a50901b00017 []
private def a174 := C 0x2c23b03019d1108f68001c3b717aede0ff080808002a362561607056101d102a202a60a01d00015 []
private def a175 := C 0x2a2018f0302fe4508f5cc01c3b717adcb0adfe0808002a201d161050716566202a30901b10016 [Z a174]
private def a176 := C 0x1b8540001d7028c08f6f101c3ba17b0fd088080808062563e1607056101d102a30901a40017 []
private def a177 := C 0x1a9018f00038502b808f3d901c3b717a8b208808080800280610507163e566202840901a50018 [Z a173]
private def a178 := C 0x6c3d0001b101a908f4e801c3b717abb70880808080028001d16105163e6202850801a40018 []
private def a179 := C 0x475d0001ea01a408f7d901c3ba17b388088080808002846105163e6201f102850801a60018 []
private def a180 := C 0x1a50480030ad602b908f3d801c3b717a8ab07cfbfc08062563e1607056101d102800901a20019 [Z a177,Z a178,Z a175,Z a176]
private def a181 := C 0x1c048b3a0bba0d08edcf01c2ba1797d40298c3fa8401d1610005071656627c01e20a01a7001a [Z a169,Z a168,Z a167,Z a166]
private def a182 := C 0x44a3801c70408f8f901c3ba17b6987ad4d0c801d26100053556627c01e20901a4001a []
private def a183 := C 0x7495101be0408f9c301c3f217b7df7ad4d0c8610005353e56627c01e409019c001a []
private def a184 := C 0x101f401a105800508f8f801c3ba17b6913cfbfc807c62563e3505006101d209019b001b [Z a182,Z a183]
private def a185 := C 0x45b1e01e40108fbd501c4dd17bda33cfbfc807c625635160705006101e20a019e001b []
private def a186 := C 0x50baa01801ec60e08edce01c2ba1797cb3cfbfc807c62563e160705006101d10a019e001b [Z a181,Z a172,Z a171,Z a180,Z a179]
private def a187 := C 0x3e2c027a0108faec01c4db17bb913cfbfc807c62563e3516006101dc0901a1001b []
private def a188 := C 0x450ef302c727ef0208edcc01c2b61797bb019b988062563e351607050061680a0194001d [Z a186,Z a184,Z a187,Z a185]
private def a189 := C 0x2c2d0201840808fddd01c58717c2ed06bfffe59801e2018a610007566801ae01f50901af0018 []
private def a190 := C 0xa01840802ec0108fdc601c58517c29e06bfff98018068563e07004f61018a09019a001b [Z a189]
private def a191 := C 0x401db1004e00f08fcf501c4fd17c0b8019b988068563e3507004f616a090194001d [Z a190]
private def a192 := C 0x1f02ba1206d81708fced01c4fd17c0a07ffdfe614f00050716353e56680a0193001e [Z a191]
private def a193 := C 0x1d522001da1f08ffca01c59117c7d30196fbee68563e35070019626a09018e001d []
private def a194 := C 0x2311fc02db30980408edca01c2b61797af4bbdf8563e3516070500384f610a0190001f [Z a188,Z a192]
private def a195 := C 0x4b3800019601830981da01c5c917cd8671fbce614f0516353e5e68080188001e []
private def a196 := C 0x2e01870002e001b50981a801c5c917cc854bbdf85e3e351605384f61080185001f [Z a195]
private def a197 := C 0x2c2c007a580983fd01c68b17d393088080808001e20180620307617c01fa08019a0018 []
private def a198 := C 0x5e490601bc1e0985c101c69317d79101facdc1bc01f16203073e61018a01f50801980018 []
private def a199 := C 0x6a018d2e02fc020983e801c5e517d2d001cffff6a0018a7c6107030062018001e20901970019 [Z a197]
private def a200 := C 0x23f0001a2410983a901c5e517d1ae01cffff6a0018a7c613e070362018001e10901a50019 []
private def a201 := C 0x1f330001885209858d01c69317d68601cffff6a0018a7c61070062018001e90801920019 []
private def a202 := C 0x2a03b63408f96209838801c5e517d0cf01aad0826a62000307353e617c090188001c [Z a200,Z a199,Z a201,Z a198]
private def a203 := C 0x1048b500acf010982dc01c5c917cfd955a882613e35160705030038620a0183001f [Z a202]
private def a204 := C 0x1b669000287029f0980be01c5c917c9fb4bbdf84f3803050716353e5d097e0020 []
private def a205 := C 0x101ef0604fb018408eace01c295178fc74bbdf84f3819050716353e540901850020 [Z a159,Z a160]
private def a206 := C 0x29f148103ae35b90108ecbd01c29b1794c24bbdf84f381900050716353e560a01890020 [Z a161,Z a194,Z a193]
private def a207 := C 0x104c8540be6020982db01c5c917cfd44bbdf84f380003050716353e610a01820020 [Z a203]
private def a208 := C 0x201b40003d201b60981a701c5c917cc824bbdf84f38190516353e5e087e0020 [Z a196]
private def a209 := C 0x5058f1f0dcb1808ddad01c19c16ecd93fff803e3516070503003840096d0021 [Z a146,Z a145]
private def a210 := C 0x2706c84411960508e2bc01c1bb16faa43fff803e35160300193846086c0021 [Z a155,Z a153,Z a154,Z a152,Z a156]
private def a211 := C 0x1b3480701bc0b0989d401c6d417e1d455a8824f4035160705004468097e001f []
private def a212 := C 0x162040281010988b401c6b917dea94bbdf8443800050716354e08690020 []
private def a213 := C 0x1a001991e03940109899601c6bd17e0aa4bbdf844380005071635404f097b0020 [Z a211]
private def a214 := C 0xd400001b24d098b8201c6db17e599018bdce04e351103384652076e001f []
private def a215 := C 0x4d440001af0191098abe01c6db17e3ea018bdce04e351611030038464f097e001f []
private def a216 := C 0x2e400801a520098bf801c6ec17e7d6018bdce04e35161103004668086e001f []
private def a217 := C 0x173300018c4a098d9501c6f817eaf50ffffdf8018a4f4011465201ba070187001d []
private def a218 := C 0x9500a01dd05098e9c01c78217ede401ffffe05738031135404f7a080183001e []
private def a219 := C 0x43702018909098fc201c7b017f19801bdc0f86846031135404f7a080185001e []
private def a220 := C 0x15018b0402f527098cbf01c6f417e990018bdce04f40351103384652080180001f [Z a217]
private def a221 := C 0x64b0a01c60f098dd001c6f817ec99018bdce04f403516110038465609018b001f []
private def a222 := C 0xa4f2401c603098ef201c78c17efcf018bdce0403516110300384662097e001f []
private def a223 := C 0x23590001e77c0990bf01c7bd17f3d34bbdf846380311354052076d0020 []
private def a224 := C 0x7c0481490aca28098cbe01c6f417e9894bbdf846380003111635404f097d0020 [Z a220,Z a221,Z a218,Z a222,Z a219]
private def a225 := C 0x2802811905a60192098abd01c6db17e3e34bbdf8463800031116354e086b0020 [Z a215,Z a214,Z a216]
private def a226 := C 0x6e590301e52a0991f401c7bf17f7b701ffffdff801d1524e380305076201f0090198001c []
private def a227 := C 0x31019d030399310991ed01c7bf17f79901ffffe0524e38030507113562097e001e [Z a226]
private def a228 := C 0xd5a1a01ea030993b801c7c217fbaf01f3f080544e05071116354f68090187001e []
private def a229 := C 0x53b000197400994e101c7e217fefa01ffffe04f3516110705004e567c0a018c001d []
private def a230 := C 0x1925e2d01f80a0995c901c7f01880fc019b9880564e38000711354f6a090189001e []
private def a231 := C 0x44400601ae0209949d01c7dc17fdb9019b9880564e38000507111635620a0189001e []
private def a232 := C 0x5f4f0501d0150997a401c89d1885d001cffff6a0018a680703004e626a01f0090195001b []
private def a233 := C 0x3101960503942e09978b01c89d1884ff01ffffe06835110703004e626a097f001d [Z a232]
private def a234 := C 0x19b491801c4420998f201c8c11889db019b9880624e3800030711356a097c001e []
private def a235 := C 0x37530001dc018a0999cc01c8d9188bcc01f3f0806a4f35110703004e7c097f001d []
private def a236 := C 0x32580001e4018a0996af01c89d18838655a8824f35161105384e5e087d001f []
private def a237 := C 0x19802b73c06bb3209978701c89d1884ea55a88235161107050300384e620a7b001f [Z a233,Z a234]
private def a238 := C 0x18a02934105d40309949c01c7dc17fdb255a8824f351611070500384e560a0188001f [Z a231,Z a229,Z a230]
private def a239 := C 0x801900002f301980999be01c8d9188ba555a8824f351611070503004e680a7d001f [Z a235]
private def a240 := C 0xd08eb01b317a0330991eb01c7bf17f78a4bbdf84e38000305071116354f0a7a0020 [Z a227,Z a228,Z a238,Z a236,Z a237,Z a239]
private def a241 := C 0x19a3605018f0c099be201c8f81891814bbdf8524035110705033862097d001f []
private def a242 := C 0x272a006751099ce101c8fd1893d104e2fff080685440110762018e02840801960019 []
private def a243 := C 0x6a650b028501099db101c8fd18959055a882564035161107050038620a0188001f []
private def a244 := C 0x201900002e90192099ca001c8fd1892a34bbdf84f38050711163540540901830020 [Z a242]
private def a245 := C 0x14a0001b34b099eb501c9881897de4bbdf84f3805111635405e087c0020 []
private def a246 := C 0x703e52e09c22b099bae01c8f4188ffd2f80804035161107050300384f0a790021 [Z a241,Z a244,Z a243,Z a245]
private def a247 := C 0x19302d52206ff4e0987e701c6b917dcdd2f8080403516070500384408680021 [Z a212,Z a213]
private def a248 := C 0x3407ae6413a70193098abc01c6db17e3dc2f80804035161103003846086a0021 [Z a225,Z a224,Z a223]
private def a249 := C 0xd1b004628099fda01c9b9189b8401bdc0f852461935444f68070180001e []
private def a250 := C 0x3450601b708099ffa01c9b9189bd64bbdf85738001635444f61080182001e []
private def a251 := C 0x35620001fa019709a19001c9d6189eec01ffffdff801d1614616446201f1070192001a []
private def a252 := C 0x1c018f0002fc01ab09a0fc01c9d6189ea801bdc0f86244351600466168080185001d [Z a251]
private def a253 := C 0x2803b00019e02bb09a2b801c9e718a29601bdc0f8684f443516004676080185001d []
private def a254 := C 0x2bc01bc1103ee01ac09a0fb01c9d6189ea4018bdce06146380016354462080182001e [Z a252]
private def a255 := C 0xb5a0001f165099f9d01c9b91899dd4bbdf84f443519384652077d001f [Z a249]
private def a256 := C 0x1cc02ad11069501ad09a0fa01c9d6189ea04bbdf84f44351600384661080181001f [Z a254,Z a253]
private def a257 := C 0x1c56b1d02980b099ff701c9b9189bce4bbdf84f44351600193857087b001f [Z a250]
private def a258 := C 0x59480001af01a109a3d201c9e718a5a23fff80463819354452066a0020 []
private def a259 := C 0x4305952e0db267099f9b01c9b91899d122f7984435160019384607670021 [Z a255,Z a257,Z a256,Z a258]
private def a260 := C 0x49b500001c804eb09a68d01ca8218abc501bdc0f861524635114f5668080193001d []
private def a261 := C 0x59b5a0001eb05f509a58301ca8218a8d14bbdf8564f38191135525708018a001e []
private def a262 := C 0x49301880002e4059b09a5dd01ca8218aabc4bbdf8564f381135465261080190001e [Z a260]
private def a263 := C 0x2fa5a0001eb03d409a7a401ca8218aeba7ffdfe6152351103385762080184001d []
private def a264 := C 0x1e2590001e102bb09a8bd01ca8218b1bf4bbdf86138031135465262080183001e []
private def a265 := C 0x2bc019a00038a03d609a7a201ca8218aeb245eeae5235110319384f57087c001f [Z a263]
private def a266 := C 0x3d602a00005e605f609a58201ca8218a8cc45eeae5246351119384f56080189001f [Z a261,Z a262]
private def a267 := C 0x4b510001cd019c09a9dc01ca8218b4c73ffffe5435161119384f57080183001f []
private def a268 := C 0x725f0301f01d09aadb01ca8218b7864bbdf8574f3800111635566109018e001e []
private def a269 := C 0x1915b0301e25609abd601ca8518b9b97ffdfe61380011163546566209018e001e []
private def a270 := C 0x19d04da000bfd05f709a58101ca8218a8c73ffffe4f38190311354652087b0020 [Z a266,Z a265,Z a264]
private def a271 := C 0x7401ff0604f52909aacf01ca8218b6e73ffffe4f38190011163546560901860020 [Z a268,Z a269]
private def a272 := C 0x3908890614a605f809a58001ca8218a8c02fb09e46351611030019384f09780021 [Z a270,Z a267,Z a271]
private def a273 := C 0x4f2aba059d70851908ddac01c19c16ecd122f79838190003050716353e09680022 [Z a209,Z a210,Z a158,Z a205,Z a206,Z a204,Z a208,Z a207]
private def a274 := C 0x6817b403803cf84f0987e601c6b917dcd622f79838000305071116354009660022 [Z a247,Z a248,Z a240,Z a246]
private def a275 := C 0x5f905e5490eed68099f9a01c9b91899ce22f798381900050716354408630022 [Z a259]
private def a276 := C 0x553800018e018d09ae9501caf518bfc401bdc0f48001d1564e1600153e4f01db09019f001b []
private def a277 := C 0xa01840002e0018e09ae9401caf518bfbf3cfbfc80574f3e1500164e5601d1090198001c [Z a276]
private def a278 := C 0x5001d90604b901a509adfd01caf518befb2f80804e35160300153e464f090180001f [Z a277]
private def a279 := C 0x2a402c43a06bf01a809adfa01caf518bef02080803e150003050716354009680022 [Z a278]
private def a280 := C 0x1a950ce09f601d2a30108ddab01c0ff16ecca17d89035161107050300193809610023 [Z a273,Z a274,Z a275,Z a272]
private def a281 := C 0x603d0001a3019d09b1c501cbaf18c7fb3ffffe4f463e16384e54077e001e []
private def a282 := C 0x22018e0002ea01b009b1b201cbaf18c7c42f8080463e000316384e07610020 [Z a281]
private def a283 := C 0x1bf01f42f04e701b209b1b001cbaf18c7bc2080803e00030507163840085c0022 [Z a282]
private def a284 := C 0x4d570001cf01a409b3bf01cbde18cce117d890381611070503004008550023 []
private def a285 := C 0x1b454840ab001daf00208ddaa01c0ff16ecc50fffe0191500030507111635095c0024 [Z a280,Z a279]
private def a286 := C 0x544e0001d701a209b5e701cbe518d2d52ad58035190705021b294c08640021 []
private def a287 := C 0x4501a00003a501e509b5a401cbe518d1a91ebde0291b020507192035085f0022 [Z a286]
private def a288 := C 0x3a570301db0109b78901cbe718d68e3ed4ec4c2a1b02030519354f09750020 []
private def a289 := C 0x662e02722a09b7f001cbea18d88c2f80803520190503021b2a4f09700021 []
private def a290 := C 0x4a01cd07048a1c09b6ed01cbe518d5b208808020190503021b2a074c0023 [Z a288,Z a289]
private def a291 := C 0x1e73f0501b62809b4e301cbe018cfea7ffe1b02030511191c07470024 []
private def a292 := C 0xd5e0601e63009b8d401cbec18d9f97ffe1b0002030507112108460024 []
private def a293 := C 0x257b90adf01e3ab0408dda801c0ff16ecb84dcc15000305071116073e0026 [Z a285,Z a283,Z a284]
private def a294 := C 0x104dd140c990209b4e101cbde18cfe34dcc150002030507111908440026 [Z a291,Z a287,Z a290,Z a292]
private def a295 := C 0x273800019b5f09ba9701cbf518ddfc0199faea211c160305064c6208650020 []
private def a296 := C 0xb4002019e1209bae401cbf518dfce0199faea4f211c03064c6a07650020 []
private def a297 := C 0x2701ba0603ed018109b9f501cbf518dd982f8080211c160305064c07510022 [Z a295,Z a296]
private def a298 := C 0x142e007e4209bc9d01cc9518e3ad01ffffe04f40231605354c71080182001e []
private def a299 := C 0x743e1401a40209bcdd01cc9518e4d901ffffe0231603050620354e620977001e []
private def a300 := C 0x401811602e01e09bbda01cbff18e1f12f8080402316030506354c08670020 [Z a298]
private def a301 := C 0x387c1402c10409bcdb01cc9518e4d12f8080231603050620354e08630020 [Z a299]
private def a302 := C 0x59c4f0501c70a09be8501cca918e880208080351906050316234c08620021 []
private def a303 := C 0x4c3450001bf058809bee801ccae18ea8955a8822e2005161c354e0765001f []
private def a304 := C 0x3b5450001b703fa09bff601ccae18ed8c3fff804b1905161c354c0767001f []
private def a305 := C 0x2945a0001ec02ee09c18201ccae18f08455a8824f351c16052e4c61087e001e []
private def a306 := C 0x3fb019300039d058e09bee201ccae18e9ec208080351c1605202e4007640020 [Z a303]
private def a307 := C 0x2f0018b0002f403fb09bff501ccae18ed89208080351c160519204b07620020 [Z a304]
private def a308 := C 0x1b103de0009fb058f09bee101ccae18e9e81ebde02e201905161c35075f0021 [Z a306,Z a307,Z a305]
private def a309 := C 0x59103882f07fa2109bbd701cbff18e1e701dde420190605031623074c0023 [Z a300,Z a301,Z a302]
private def a310 := C 0x2d5e0001ee018b09c2e501ccae18f4bd019b961c16030506112107490024 []
private def a311 := C 0x1909e73919d1018609b9f001cbf518dd8540801107060503001607390027 [Z a297,Z a309,Z a308,Z a310]
private def a312 := C 0x1370cd0ce702a5b10708d39001bfc716d1b32b800002030506071107320028 [Z a137,Z a136,Z a293,Z a294,Z a311]
private def a313 := C 0x2520401c71309c3dd01ccae18f6e42b80020304060713062e0028 []
private def a314 := C 0x201c60003ef01c80890c101b6c215a2e42b8003040506070d062e0028 [Z a0]
private def a315 := C 0x5501701d51a09c5bc01cdbf18fbcd2f8080190b08050300154f08500025 []
private def a316 := C 0x12e65018e0209c4f501ccd818f9f42f80800b08050300154007420025 []
private def a317 := C 0x6019e019403c80109c4f301ccd618f9e40180c015000305080b19073d0026 [Z a316,Z a315]
private def a318 := C 0x701cf01a704d10209c4f201ccd618f9e079e00b080503001506300027 [Z a317]
private def a319 := C 0x5d520501d80a09c79201ce9519808e7986140605041017063a0025 []
private def a320 := C 0x134f1501d21a09c8a701ce9a19839001f48017100405152206410024 []
private def a321 := C 0x7500601e10e09c8fb01ceaf1984f93fff80351b08051019304f086b0021 []
private def a322 := C 0x1af541201d90409cab801cec81988ee208080351004081b3b4e075e0020 []
private def a323 := C 0x1e630001f0018109cbba01ceda198bb810888035100405080c1b40085c0022 []
private def a324 := C 0x1a02911205ab2c09ca9001cec81988870fffe01b0c08050410193508570023 [Z a322,Z a323]
private def a325 := C 0x291621601fd0c09ccaf01ceda198dd30180c0100405080c152107460024 []
private def a326 := C 0x28504a6410b881209c8f701ceaf1984e47986150c080504101907450025 [Z a321,Z a324,Z a325]
private def a327 := C 0x47019a1903991f09c6e001ce8118ff824080100405060c1406370026 [Z a319]
private def a328 := C 0x2a400001a36a09ceb801cef01992fc208080350c080619264c075b0021 []
private def a329 := C 0x1a01940002ee01ae09cdf401cef01991d501cea81906080c132006420024 [Z a328]
private def a330 := C 0x2d01eb0604da01af09cdf301cef01991d179f8130c08061119063f0025 [Z a329]
private def a331 := C 0x15c3001f72009d19401cfc2199aa107ffffe0764f140605001117018a0976001f []
private def a332 := C 0x2382401920809d0a801cefc19988707ffffe0764f1406050017350189097c001f []
private def a333 := C 0x1ff01ef01b704f60a09d0a601cefc1997fb01f3f0804f140605001117356109700021 [Z a332,Z a331]
private def a334 := C 0x1de02c201bd06d51709cff401cef61996e9208080191406050011173508560023 [Z a333]
private def a335 := C 0x441d004c6109d3b301d0b319a0903cfbfc803e1a0605001701d1075a0021 []
private def a336 := C 0x194b1901c30309d4d601d0b519a3cc01ffffe06235171100057d075f0020 []
private def a337 := C 0x101a01903a94009d49901d0b519a29d2690d83517110005061a4f085d0022 [Z a336]
private def a338 := C 0x3e4f0001df018d09d38701d0b3199f892690d835170005061a3e07510022 [Z a335]
private def a339 := C 0x5502b51d06c6018e09d38601d0b3199f841087a01a060500111735074a0023 [Z a338,Z a337]
private def a340 := C 0x18f039201bd089e1809cff301cef61996e179f81711000506141907450024 [Z a334]
private def a341 := C 0x191381701ab0209d68e01d0d019a7950180c01b0805001720063d0023 []
private def a342 := C 0x10600001eb7009d6e701d0e719a9944bbe150c080500111907430025 []
private def a343 := C 0x906a701da10d22b09cfe001cef61996af4080110005060c1406350026 [Z a340,Z a339]
private def a344 := C 0x2b02a906068301eb09cdb701cef01990ac40801106080c1305320026 [Z a330]
private def a345 := C 0xd521501d90109d88501d0e919acaa208080401513041417354f086f0020 []
private def a346 := C 0x19201931c03800209d7d501d0e719abab0fffe01915130414173507570022 [Z a345]
private def a347 := C 0x67470301ca2509d9d501d18319b0d104bfc8e077151304174f018a076b001e []
private def a348 := C 0x3f01a00303ae5609d9a401d18319afcc20808035170413154106500021 [Z a347]
private def a349 := C 0x31420201b53709dacc01d18619b38d1087a01a13041738053f0022 []
private def a350 := C 0x6501c11c03f50309d7d401d0e719aba301f48017140413151906460023 [Z a346]
private def a351 := C 0x1d42d007b028109dbf001d18c19b6db208080301a192638054d0020 []
private def a352 := C 0x7c650001f601e109ddf601d19119bc8c0280f4804f38260c041a40018a087a001d []
private def a353 := C 0x1a4d0001bd6709dd8a01d18c19b9f94bbdf8351a040c26384e0763001e []
private def a354 := C 0x67420001b101a909dcc801d18c19b8c84bbdf840351a0c26384d076f001e []
private def a355 := C 0x71260065019709e0b201d19419c2ca0ffffdf8770c1926384f018a01ab08018f001a []
private def a356 := C 0x4f5b0001fd01aa09e09f01d19419c29007ffffe0018a4f3826190c77019608018e001b [Z a355]
private def a357 := C 0x6c3d00019601a909e1e001d19919c69a33c9dff801ae0196771938018f01a801d10801ad0018 []
private def a358 := C 0x57018e0502eb2509e1a401d19419c4f507ffffe00196773519384f018f01a808019f001a [Z a357]
private def a359 := C 0x2901a20003b201cb09dffe01d19419c1b903e8808077040c1926384f018a087d001c [Z a356]
private def a360 := C 0x1cc300301850a09dfcd01d19119c0b002f7c0804f26190c043541680878001d []
private def a361 := C 0x3b73d00019e03f409e3ab01d19e19ca9c03e8808076260c044168018a0772001b []
private def a362 := C 0x2ed3500019303a209e3fd01d19e19cbee02f7c0807761260c04357c0770001b []
private def a363 := C 0x3a301900503831d09e2ec01d19919c8e701ffffe0684135040c2676076d001c [Z a361]
private def a364 := C 0x2853f0001a602c409e4db01d19e19cde501ffffe04135040c26617c076d001c []
private def a365 := C 0xb3c0001a64709df9001d19119bf834bbdf841350c1926384d076f001e []
private def a366 := C 0x1f702be0506cb1f09e2ea01d19919c8e04bbdf84135040c2638610769001e [Z a363,Z a362,Z a364]
private def a367 := C 0x19d500001cb01ed09e5b201d19e19cfcf1ffffc806861351a0c266201cf08018f001a []
private def a368 := C 0x6c01820002d801ee09e5b101d19e19cfc70280f48062260c1a354d6168080188001b [Z a367]
private def a369 := C 0x5ff520301cf1009e78f01d19e19d48801ffffe0634f38260c354d7608018c001b []
private def a370 := C 0x59b2a006c05c509e89b01d1a119d6f902f7c080764d350c264f68018b080191001a []
private def a371 := C 0x4b5630001ff059809e8c801d1a119d7ec02f7c0807c614d1a0c264f018a08018d001a []
private def a372 := C 0x3dd01bc0003dd059909e8c701d1a119d7e90280f4804f260c1a354d617c080188001b [Z a371]
private def a373 := C 0x1e01d100049d01ef09e5b001d19e19cfc27ffdfe614d351a0c263862080185001c [Z a368]
private def a374 := C 0x2cf6700028803b609eaaa01d1a119dcaa4bbdf8624d351a0c192668080181001c []
private def a375 := C 0x3d204df030c9f01f009e5af01d19e19cfbe4bbdf84f38260c1a354d61080184001d [Z a373,Z a369,Z a370,Z a372]
private def a376 := C 0x1ad560001e1028309ebdd01d1a119dfec01ffffe0686235040c266376080183001a []
private def a377 := C 0x28806ab0310a601f209e5ad01d19e19cfb73fff803826190c1a354d076a001f [Z a375,Z a374]
private def a378 := C 0x4802c80506be01aa09dcc701d18c19b8c13fff8038260c041a35400762001f [Z a354,Z a353,Z a352]
private def a379 := C 0x5701b10003bf028809ebd801d1a119dfdd3fff803826190c041a354f0870001f [Z a376]
private def a380 := C 0x2ed29036e1109edcf01d1a119e4d906b99c8077351504264e62018f080187001a []
private def a381 := C 0x1e84c0001bd02b409eeb101d1a419e6d302f7c080624e260c041541018a087c001b []
private def a382 := C 0x1d701d50304a12709edb901d1a119e495208080413515040c264e0763001e [Z a380,Z a381]
private def a383 := C 0x5510c5152ae401ab09dcc601d18c19b8bc1ec080351a040c192638075d0020 [Z a378,Z a365,Z a360,Z a359,Z a358,Z a366,Z a377,Z a379]
private def a384 := C 0x18c3500018a01c109efa401d1a419e8e920808041380c26404d0663001e []
private def a385 := C 0x1ac6c00029f029809dbd901d18c19b6990fffe02619151a3005480021 [Z a351]
private def a386 := C 0x4e760002b101c409efa101d1a419e8e00fffe026190c041a38064c0021 [Z a384]
private def a387 := C 0x1c412dc1830a801ac09dcc501d18c19b8b80fffe026190c04151a3507580021 [Z a383,Z a382]
private def a388 := C 0x9420001a54b09f09a01d1a419eb9705cbe61a15130c1928064d0022 []
private def a389 := C 0x39f4b0001c403ea09f0e701d1a719ecd80280f81b040c14192606470022 []
private def a390 := C 0x715b41c37b01509dbaa01d18819b59001cea8190c0413151a06440023 [Z a385,Z a387,Z a386,Z a388]
private def a391 := C 0x2d016d81f3ad91609dba901d18819b58c4bbe1513040c141906430024 [Z a390,Z a389]
private def a392 := C 0x1603d62109ee0409d7d301d0e719ab9e4bbe151304141705390024 [Z a350,Z a348,Z a349]
private def a393 := C 0x18c470001b801d309f2fe01d1a719f2b5409d8035281a1706192d4f0873001e []
private def a394 := C 0x1d7520001e102a909f2a801d1a719f0c601f4801a171304062106430022 []
private def a395 := C 0x4301e90004df02ac09f2a501d1a719f0bd4080140604131705340025 [Z a394,Z a393]
private def a396 := C 0x131cee404afa0709d7d001d0e719ab942ef80c08060413052d0027 [Z a392,Z a391,Z a395]
private def a397 := C 0x1ec06d76f11aa2009c6df01ce8118fefd2ef80c080605041006330027 [Z a327,Z a320,Z a326]
private def a398 := C 0x16441301a61309f4be01d1a719f68e2ef80c060504001406300027 []
private def a399 := C 0x2102a001b106a70609c4be01ccd018f8cf0fa000030506080b062b0028 [Z a318]
private def a400 := C 0x49470d01bc2109f5c101d1cf19f8df40801306090b1605330026 []
private def a401 := C 0x1c03e0301a01e09f6fa01d1de19fcd74697f84c36050d353861076e001e []
private def a402 := C 0x5a3d000197019709f7e101d1e119fee34697f84f3620050d353861087c001e []
private def a403 := C 0x1ba7d0502d11009f6c101d1dc19fbb345a2983835190d05364c0767001f [Z a401]
private def a404 := C 0x497100029d01ba09f7be01d1e119fe8445a2983835190d0520364f0875001f [Z a402]
private def a405 := C 0x6c6b0a02880409f8f401d1e11a81ca0fffe035190d050e2038075b0021 []
private def a406 := C 0x6903b50f08e32409f6ad01d1dc19faf509b7e020150e050d193507560022 [Z a403,Z a404,Z a405]
private def a407 := C 0x63390401931f09faac01d1eb1a858e4bbdf8513e362105353862080184001c []
private def a408 := C 0x3e480601cd1f09fba901d1ef1a87da4bbdf8623e21050d353865087e001c []
private def a409 := C 0x376604028e2009faab01d1eb1a858b4697f84f38350521363e51080183001d [Z a407]
private def a410 := C 0x402860a05b22609faa501d1eb1a84f87ffe110d050e152106430023 [Z a409,Z a408]
private def a411 := C 0x2a01932203850409f59401d1ba19f7df0fa000020506090b062b0028 [Z a400]
private def a412 := C 0x333a0001936d09fda701d1fd1a8d8b0feffe82743505020c6d0198076a0021 []
private def a413 := C 0x96f1102a46e09fda601d1fd1a8d8102f7c0806d0c00020515357408630022 [Z a412]
private def a414 := C 0x42500401d22209fede01d2901a90e705aad080018a150a05026e018f07650021 []
private def a415 := C 0x49360201861d09ffd301d2941a939703ead380018a1505000c74018c07640021 []
private def a416 := C 0x201961c02f23309ffbd01d2941a92db01ffffe035150a0502000c7408570023 [Z a415]
private def a417 := C 0x3f01a91303bc7c09fd9801d1fd1a8cd301ffffe035150502000c1f6d085c0023 [Z a413]
private def a418 := C 0x337c0402cc3f09fec101d2901a908f01ffffe035150a05020c6e07530023 [Z a414]
private def a419 := C 0x125b1501f1010a80da01d2c51a95e45fe080380a0502000c1f4f08570023 []
private def a420 := C 0x2b441401b1020a829601d2ff1a99d55fe0800a0502000c1f6807470023 []
private def a421 := C 0x3227256c080a81bf01d2da1a97f15fe080380a000c1f55064b0023 []
private def a422 := C 0x103fb3a0aa90e09fcde01d1f81a8bb22080801f0c0002050a153508500024 [Z a417,Z a418,Z a416]
private def a423 := C 0x2802846105b2010a80d901d2b21a95db2080801f0c0002050a3807440024 [Z a419,Z a421,Z a420]
private def a424 := C 0x323a0001a06c0a83db01d3fb1a9dda25df8ee0018f74322106052f01c0080184001d []
private def a425 := C 0xc018d1a02fa050a83ae01d3e11a9cd6088080210a06050c1f2f074f0023 [Z a424]
private def a426 := C 0x63c0001a2420a85cf01d4e91aa3867ea8804f2b1502050b10405609770020 []
private def a427 := C 0x417a1a02d8030a85b601d4d31aa2b52f808040100b050302152b4f09690021 [Z a426]
private def a428 := C 0x3d01a61a03d92b0a858e01d4d31aa1bd2ad5802b150203050b104008560022 [Z a427]
private def a429 := C 0x1d563501e2010a878101d4ef1aa6dd6790884e3c350203050b10384f0a0182001e []
private def a430 := C 0x28401401a5010a899501d5db1aacc601cff0805640100b0502353c4f680a0192001d []
private def a431 := C 0x24c1601cd050a88a501d5ac1aaa966790884f3c35030b10384055090188001e []
private def a432 := C 0x1a83615018e040a89f901d5ef1aaec66790883c350203050b103840620a0182001e []
private def a433 := C 0x601a43d03b9020a878001d4ef1aa6d63ed4ec38100b050302353c4e096f001f [Z a429]
private def a434 := C 0x199029a5805ea060a88a401d5ac1aaa8f3ed4ec4038100b050302353c4f0a0181001f [Z a431,Z a430,Z a432]
private def a435 := C 0x2f590001dd01880a8acf01d6841ab09e2ad5803c3502050b193842086b0020 []
private def a436 := C 0x3a450401ac050a8cab01d6a11ab4cb4bbdf842380b05020f354e62097e001d []
private def a437 := C 0x1a01a30603a0160a8bed01d69f1ab3a320808040350f02050b384208690020 [Z a436]
private def a438 := C 0x1704fc01b20cf7010a86f001d4ed1aa6a92080803819100b050302353c09690021 [Z a433,Z a434,Z a435]
private def a439 := C 0x301ef400593020a84ff01d4ad1aa18f0bfb8019100b050302152b08510023 [Z a428]
private def a440 := C 0x556a00029201bf0a8ee301d6aa1abae320808027160f050b10354e08670020 []
private def a441 := C 0x5201c500048802970a8e8b01d6aa1ab8f30bfb8027160f050b10193508610022 [Z a440]
private def a442 := C 0x2b108f401fd17a1040a84fd01d4ad1aa1844080100b0503020f15073f0025 [Z a439,Z a438,Z a437]
private def a443 := C 0x12d026f2a0a8ff801d6aa1abde34bbdf84f351f02122638560879001e []
private def a444 := C 0x262a026d030a91df01d6ed1ac2ac3ffffe4f0203060b18266108600020 []
private def a445 := C 0x1801851402d3030a919201d6db1ac0e3088080190203060b182607460022 [Z a444]
private def a446 := C 0x4033000183730a92d801d7891ac4de01dde41d0203060b26063a0022 []
private def a447 := C 0x22430201b33b0a939001d7891ac5ed01cea818060302131f063b0023 []
private def a448 := C 0x1f02c63006ce050a919001d6db1ac0d84080130203060b1806360024 [Z a445,Z a446,Z a447]
private def a449 := C 0x2f793102ad350a8fed01d6aa1abdbf40801302030b1215063a0024 [Z a443]
private def a450 := C 0x1f591901e4080a93f601d7911ac891348080806818000305161f01d10868001e []
private def a451 := C 0x1b6312a0180110a94f801d7ae1acae501b2e7c438160503001835740863001f []
private def a452 := C 0x185a0001e6720a95ed01d7d81acd8b45eeae52351815051f4f56087b001e []
private def a453 := C 0x1522301c6010a96f201d7da1acfd73ffffe4f1f160500151835560978001f []
private def a454 := C 0x1a701c44d048c010a93f401d78b1ac7fb2f80803518000305161f38085c0020 [Z a450,Z a451]
private def a455 := C 0x13e0001993f0a97fa01d8cc1ad2a33ffffe4f1f05031838520761001f []
private def a456 := C 0xc03e101bf09cf020a93f301d78b1ac7f42080801f1605030015183508570021 [Z a454,Z a452,Z a453]
private def a457 := C 0x21541201db4e0a99a601d9b81ad5d37ffdfe613d1b161205033562097f001d []
private def a458 := C 0x1d38000196550a9ac901d9cd1ad9864be3ce82544e050b12161b4f01d109018b001c []
private def a459 := C 0x16610201fb160a9b8801d9cd1adab407d59980564e00050b12161b4f018a0a018b001c []
private def a460 := C 0x14e1e01c8020a9c8901d9d51add80018bdce04f1b120b0300354e6a0979001d []
private def a461 := C 0x3302bc2806c301820a9a9c01d9cd1ad8873da9c84e350003050b12161b4f0a78001e [Z a458,Z a459,Z a460]
private def a462 := C 0x2c3a0201a72b0a9da901d9f91ae09655a88256401b161205354f5b09018c001d []
private def a463 := C 0x12f087c010a9e8e01d9fb1ae2ae55a88256401b16120b050035620a0186001d []
private def a464 := C 0x512f0d01840f0a9ec301da851ae3b83ffffe4f35030512161b405b097e001e []
private def a465 := C 0xf019b0c03a62c0a9da801d9f91ae0923ffffe4f3500050b12161b40560a0185001e [Z a462,Z a463]
private def a466 := C 0x102ef2807c201830a9a9b01d9cd1ad8802f80801b16120b050300354e0965001f [Z a461]
private def a467 := C 0x10196120387700a998401d9b81ad4f42080803519030512161b3d08640020 [Z a457]
private def a468 := C 0x906b77110f5010a998301d9a11ad4f10fffe01b16120b0503001935095f0021 [Z a467,Z a466,Z a465,Z a464]
private def a469 := C 0x3059002960cff040a93f101d78b1ac7e84bbe160b050300151807410023 [Z a456,Z a455]
private def a470 := C 0x715d0001f701ce0a9fd801da991ae6b0208080291902050b181b35085f0020 []
private def a471 := C 0x6239030193100aa1cd01da9b1aebc13ffffe4f19020305181b5a0862001e []
private def a472 := C 0x2c32027d270aa0ff01da991ae9fb3ffffe4f190205181b3356086d001e []
private def a473 := C 0x5101bd0503f14c0aa0da01da991ae98c31bae8331b18050302194f085f001f [Z a472,Z a471]
private def a474 := C 0x704d0301cb310aa2b701da9e1aedc72f8080351b180503022c400861001f []
private def a475 := C 0x3b02ed0807b05a0aa0cc01da991ae8de0880801b18050302192c074b0021 [Z a473,Z a474]
private def a476 := C 0x1e3430001b602a60aa59a01dac11af58a0dedefc438251900030b354f01b5097e001c []
private def a477 := C 0x2a6441001af220aa4d601dab11af3db0dedefc401a338251900030b3501ae090182001c []
private def a478 := C 0x4f3400018301830aa6bd01dac11af8cb28caace001ae350b0503001901a501c9090183001b []
private def a479 := C 0x18c1c004b01a80aa69801dac11af7ea28caace001ae0b030200193801a501be090181001b []
private def a480 := C 0x2101a10003a201c20aa5fe01dac11af79819ade7a801a53819000203050b3501ae0a0180001c [Z a479,Z a478]
private def a481 := C 0x1e101cc12049f090aa49301daaf1af2a50dedefc44f350b030019253801a3097d001d [Z a477,Z a476]
private def a482 := C 0x1101d000049a01e10aa5df01dac11af6c40dedefc44f350b05030200193801a50a7b001d [Z a480]
private def a483 := C 0x9240e60050aa3ef01daa11af1c50dedefc44f350b03192538019b0879001d []
private def a484 := C 0x16431b01ae020aa8cc01dafd1afdf701ffffe0350503021925386f0867001d []
private def a485 := C 0x36210054570aaaad01dbae1b82e30ffffdf8018a610b0300256801a30879001b []
private def a486 := C 0xf591d01ef580aaaac01dbae1b82dc05fd84806825000203050b61018a096e001c [Z a485]
private def a487 := C 0x101992d039b110aa9fa01db9e1b81d001ffffe061350b0503020025680969001d [Z a486]
private def a488 := C 0x40048d450ae7250aa3cf01daa11af0e07ea880382519000203050b354f0a72001e [Z a483,Z a481,Z a482]
private def a489 := C 0x3301e65404e9120aa9f901db9e1b81c97ea8803825000203050b35610966001e [Z a487]
private def a490 := C 0x1235040196080aa9c401db9a1b80b37ea880382519000b35600761001e []
private def a491 := C 0xf782e02c1160aa89e01daea1afcf67ea880382519020305355b0866001e [Z a484]
private def a492 := C 0x82e027c0f0aa99601db981affb77ea88038250203050b355d0862001e []
private def a493 := C 0x151e004c330aabdf01dbf21b86b27ea8802519000203050b35680962001e []
private def a494 := C 0xa3f3101a60e0aace501dbf41b899a7ea8804f3505030215253d610979001d []
private def a495 := C 0x383a02019a110aac8101dbf21b87907ea8804f35031519253d550879001d []
private def a496 := C 0x73e0a01a5010aadd301dcd61b8bb93ed4ec4e350b0503020015254f0a73001d []
private def a497 := C 0x18234030188100aafd701dd801b90f707ffffd08001fc54050b6201c0028a07018d0016 []
private def a498 := C 0x447f0302c61d0aafca01dd801b90d002d7fabab801d854050b6201c001ed0701890018 [Z a497]
private def a499 := C 0x3501e80304cd770aaef001dd801b8eea28caace05440251502050b6201c0090185001a [Z a498]
private def a500 := C 0x6e627e01fd010ab1d501dd871b9688138bffcc8001fc56350b004001ae02a708019a0017 []
private def a501 := C 0x15a0401e6120ab0fb01dd831b94a2138bffcc8001fc01b456350b004001ae02a60901b20017 []
private def a502 := C 0x5101f5018205802e0ab0df01dd831b93c801c5ec8055402515000b354f56090187001c [Z a501,Z a500]
private def a503 := C 0x1b3381501a11d0ab38801de851b99d107ffffe05b4f050215254056018a09018c001b []
private def a504 := C 0x5d3b0001a101980ab3db01de9a1b9bb503ead3806235050215254056018709018a001b []
private def a505 := C 0xf5b0401f5180ab4db01de9a1b9e8e01ffffe062350503021525406f097b001b []
private def a506 := C 0x2a01c31504911f0ab38601de851b99c73ffffe4f350b050200152540560a0180001d [Z a503,Z a504]
private def a507 := C 0x3501903902ff2a0ab4c901de9a1b9dd83ffffe4f350503021525405b0979001d [Z a505]
private def a508 := C 0x1019226038f010aadd201dcbe1b8bb231bb802515000203050b354e0960001e [Z a496]
private def a509 := C 0x21078901ef12c6010aaee401dce41b8ec131bb80402515000203050b354f0a72001e [Z a499,Z a502,Z a506,Z a507]
private def a510 := C 0x5a5d3201e6010ab68d01ded31ba1d02ad580350b050302001519254f0a6d001f []
private def a511 := C 0x1308b101d116ae260aa3ce01daa11af0d42ad580350b05030200192538095f001f [Z a488,Z a491,Z a492,Z a490,Z a489,Z a493]
private def a512 := C 0x1401c04c03fe130aabff01dbf21b87822ad580350503021519253d085f001f [Z a495,Z a494]
private def a513 := C 0x162708630c0ab7b801df851ba5904bbdf84f38050302253d61086d001d []
private def a514 := C 0xe6e08029f4b0ab6f901df851ba3e73fff803d2519020305384f0866001e [Z a513]
private def a515 := C 0xc32040189240ab89d01dfa71ba79d4be3d04f25020305384e5b086e001c []
private def a516 := C 0x61742802bd350ab88c01dfa71ba6e93ed4ec4e380b05030200254f0967001d [Z a515]
private def a517 := C 0x18537050190080ab9fd01dfe91babe33ffffe4f380b0300254055086d001d []
private def a518 := C 0x322d00775f0abada01dfee1badd23ffffe4f3805030225405b086d001d []
private def a519 := C 0x101d53e04b2010ab88b01df911ba6e231bb8025000203050b384e0854001e [Z a516]
private def a520 := C 0x2201b71f03db010ab9e001dfcf1bab9431bb804025000203050b384f0966001e [Z a517,Z a518]
private def a521 := C 0x1f5d2001dd010abbb801dfee1bafba2ad580380b0503020019254f0961001f []
private def a522 := C 0x1b05ab01890de1560ab6ee01df851ba3be0fffe02519000203050b38084e0020 [Z a514,Z a519,Z a520,Z a521]
private def a523 := C 0x2d580201e02f0abcb501e0921bb1e109b7e029191502050b3107510020 []
private def a524 := C 0x1c43b2101af170abda301e0941bb3ff4bbdf838331902030531354f0978001c []
private def a525 := C 0x5b3e00019901990abe8901e0b51bb69b4bbdf8381902030531355a0868001c []
private def a526 := C 0x1ba500501d13c0abee601e0b51bb7ff2ad58035310503021533400865001d []
private def a527 := C 0x6b3f0001a101aa0abfc601e0ba1bb9f72f80803302030531384e075a001c []
private def a528 := C 0x1ac02a32605fd190abda101e0941bb3f30fffe033191502030531350860001e [Z a524,Z a525,Z a526]
private def a529 := C 0x1d525005e01fa0ac19f01e0bd1bbe9a7ea880584e35020305384f5a0901840018 []
private def a530 := C 0x19f5c0001f601fb0ac19e01e0bd1bbe954bbdf84f3833050302354e580901810019 [Z a529]
private def a531 := C 0x293280364120ac0de01e0ba1bbcf54bbdf84f47383303354e550801870019 []
private def a532 := C 0x6101db0304bb130ac0dd01e0ba1bbcee31bae84e350203053338474f090180001a [Z a531,Z a530]
private def a533 := C 0x434b1101c9440ac2d501e0bd1bc1ef31bae84e35020533384756087b001a []
private def a534 := C 0x530020187070ac4b901e0d81bc6c502fec3e8584f40350205565a7c0901950016 []
private def a535 := C 0x1c001881702eb330ac48d01e0d81bc5d14bbdf8584f4035020538565a0901910018 [Z a534]
private def a536 := C 0x354d0a01c7250ac3be01e0ce1bc4843ffffe4f40350333384755080186001a []
private def a537 := C 0x5a4d0001b701a70ac5ae01e0ef1bc8f73ffffe4f4035020305333858090180001a []
private def a538 := C 0x2602e1140794140ac0dc01e0ba1bbce92fe8be473833050302354e086d001b [Z a532,Z a533]
private def a539 := C 0x1c65c1601df320ac6a301e0ef1bcb8a2ad580350203051d33384e0868001c []
private def a540 := C 0x45690001f701ae0ac79701e1851bcda12ad58038330503021935470867001d []
private def a541 := C 0x2d07c04b12f4180ac0d801e0ba1bbcda09b7e0331d050302151935085d001f [Z a538,Z a536,Z a535,Z a537,Z a539,Z a540]
private def a542 := C 0x170b90711c961c0abd9e01e0941bb3ea0880801d05030215192c074b0021 [Z a528,Z a527,Z a541]
private def a543 := C 0x3018ef05f141af2f0aa3c501daa11af0af0880800b0503020015192508490021 [Z a511,Z a512,Z a508,Z a509,Z a510,Z a522]
private def a544 := C 0x351c0046510ac8d201e1871bd0ec01bbfbcc4f3518050215214856090180001d []
private def a545 := C 0x6c7d0502bf0a0ac8bb01e1851bd0aa2fe98048211502030518354f0972001e [Z a544]
private def a546 := C 0xa300201811c0accb601e1ad1bdac23480808001b4621f030015215901c009018d0019 []
private def a547 := C 0x147e1002d4020acc8701e1a51bd9bd01bbfbcc59211500031f355562090180001c [Z a546]
private def a548 := C 0x3591701e50b0acbad01e18e1bd7d379df8055351f180015214f56090186001d []
private def a549 := C 0x18420201b7020acdfe01e2801bdeb801ffffe06259350015216074080182001b []
private def a550 := C 0xc480001b0540acae401e18e1bd69e5ef2ae4f21150205181f3554097b001e []
private def a551 := C 0x544104019c010acaa301e18a1bd5825ef2ae4f211503181f35500874001e []
private def a552 := C 0x1028e3a05c00c0acbac01e18e1bd7ce5ef2ae4f21150003181f35550978001e [Z a548,Z a547]
private def a553 := C 0xb7a0c02c00f0acdf101e2801bde935ef2ae4f2115000203051f35590a78001e [Z a549]
private def a554 := C 0x25c0001f05e0ac9c601e18a1bd38a2fe980351f180515214a0762001f []
private def a555 := C 0x12f027a070acfa301e2e01be1e44bbdf84f381805022148560874001d []
private def a556 := C 0xb632001fe3b0ad1c501e2fa1be7b44bbdf84f210003181f3855086c001e []
private def a557 := C 0x5f460401ab390ad0db01e2f61be5af4bbdf84f2103181f38500768001e []
private def a558 := C 0x3b24005a5f0ad1a101e2fa1be6da4bbdf84f210205181f3854086f001e []
private def a559 := C 0x7901892e02da020acf9201e2c81be1b42fe980381805030221480753001f [Z a555]
private def a560 := C 0x1c02b001db05f53a0ad0da01e2f61be5a72fe980381f1805030200214f0965001f [Z a557,Z a558,Z a556]
private def a561 := C 0x306d801c3118d0c0ac8b901e1851bd09f208080211500020305181f35095e0020 [Z a545,Z a554,Z a551,Z a550,Z a552,Z a553]
private def a562 := C 0x210af303eb1bd10e0ac8b701e1851bd0957ffe191500020305181f084c0022 [Z a561,Z a559,Z a560]
private def a563 := C 0xa3c000196460ad69701e5ca1bf3e22fe8c08001ae561d0502001b7401d1090188001b []
private def a564 := C 0x17c1002b6020ad5e001e5ba1bf2d60feffe82741b0002051d355601ae097f001c [Z a563]
private def a565 := C 0x301ca3d048e010ad59301e58f1bf1800297c08056351d0502001b4f74097a001d [Z a564]
private def a566 := C 0x3f531801d01b0ad78c01e5db1bf68c01ffffe05f351d0503024f74086f001d []
private def a567 := C 0x8270464010ad8e801e6d11bfacb01ffffe062351d050302001b74096d001d []
private def a568 := C 0x1d16f5202a7030ad8bd01e68a1bf9cf01b2e7c41f1b000203051d35620966001e [Z a567]
private def a569 := C 0x33c1701a01d0ad88101e5f31bf8af01b2e7c44f1f1b001d35600767001e []
private def a570 := C 0x23a02019a010ad4d801e58d1befde01b2e7c44f1f1b00031d3555086c001e []
private def a571 := C 0x1d018a1802e1300ad6f701e5db1bf5ce01b2e7c44f1f0203051d355f0868001e [Z a566]
private def a572 := C 0x12c0273250ad4ac01e58b1beeeb01b2e7c44f1f1b02051d3554086f001e []
private def a573 := C 0x1963600018601cc0ad9b101e6dc1bfc8201b2e7c44f1f1b00020305356c096c001e []
private def a574 := C 0x3f470201c5090ad3cb01e5891becd15fd18035050302001b1f470857001f []
private def a575 := C 0x18405d001d10eda280ad4a901e58b1beed75fd180351d050302001b1f4f0965001f [Z a572,Z a570,Z a565,Z a571,Z a569,Z a568,Z a573]
private def a576 := C 0x272b006c520adaab01e6dc1bfeb45fd180351d03001b1f550759001f []
private def a577 := C 0x521e0055700ada8d01e6dc1bfddf5fd180351d05021b1f54075c001f []
private def a578 := C 0x3107b9029113c5010ad3ca01e4f01becc72080801f1b000203051d3508520020 [Z a574,Z a575,Z a577,Z a576]
private def a579 := C 0x3408a102ac15d31b0ad3b001e4f01bebf6038bd81d050302001b1f07410021 [Z a578]
private def a580 := C 0x1d33d90ad70185cd01d10a9fd501da991ae6a25fd2180b05030200151908470023 [Z a470,Z a475,Z a543,Z a523,Z a542,Z a562]
private def a581 := C 0x225b1601f1020adcc601e7ec1c84932effa28001c01f19160003050601c80974001c []
private def a582 := C 0x4430007c740addf201e8851c87e079df8031050316191f3f62086d001d []
private def a583 := C 0x356c0002a001a10addc501e8851c86e03fff803f1f19160305314f086c001e [Z a582]
private def a584 := C 0x2460001b2480adf8801e8991c8af46ef2804e310603001f6a0759001d []
private def a585 := C 0x4521085c040ae0a601e89f1c8ea8348080807462400003063101c40878001a []
private def a586 := C 0x206108028b1f0ae08b01e89f1c8dd301f5b0806a310603004062740873001b [Z a585]
private def a587 := C 0x5400401b11c0ae1c601e8d61c91cc01aad0826a401f00314f710773001c []
private def a588 := C 0x2b01af3703e3220ae08801e89f1c8dc279df803106050300161f4062096b001d [Z a586]
private def a589 := C 0xb7d0602c9290ae1b901e8d61c91aa79df804f310603001f406a086b001d [Z a587]
private def a590 := C 0x1a902ec4407d8010adfd501e89b1c8cb555a882401f1600030506314f096a001e [Z a588,Z a589]
private def a591 := C 0x7761d029e500ae39a01e8df1c95e52f8080310605030016191f4f0965001f []
private def a592 := C 0x1a301af5403d4010adc9401e7b11c83812f8080310605030016191f350963001f [Z a581]
private def a593 := C 0x19203ff5a0adc0d0aded901e8851c89e72f80803106050300161f400857001f [Z a584,Z a590]
private def a594 := C 0x50420001a201920ae2d801e8df1c94c32f8080310605031619480753001f []
private def a595 := C 0x2e3140018c010ae4ca01e99b1c99c116accfb1bc01dd018a3f0305407401ae02a80901b00018 []
private def a596 := C 0x3c01855702e9020ae4c901e99b1c99b701f5aff08001ae74400503163f018a01dd09019d0019 [Z a595]
private def a597 := C 0x1701c9590499050ae4aa01e9991c98dd7ad7f840351d0503161f3f4f097f001d [Z a596]
private def a598 := C 0x3832040180170ae5f301e9f21c9cf67ad7f840351d05161f3f56087a001d []
private def a599 := C 0x232c047c0b0ae78201e9fc1c9ff50adfe08080028256470516194f7402940901ac0017 []
private def a600 := C 0x187a0c02c8030ae6da01e9f61c9f817ad7f85647350516193f4f74090194001b [Z a599]
private def a601 := C 0x3e451f01c20b0ae7e101ea821ca1e87ad7f84f3f1f191603053558090180001c []
private def a602 := C 0x38b410301b93e0ae8a601eaa11ca3aa7ad7f84f3f1f160305354761090186001c []
private def a603 := C 0x2a03a00019002da0ae99801eaa41ca5dd7ad7f84f3f1f190335476a080180001c []
private def a604 := C 0x1d04c0001c5029c0ae9d601eaa41ca6f755a882563f1f1916053558087b001c []
private def a605 := C 0x5c400001a9019c0aead601eaa41ca9c701b2e7c46a583f03356174077c001a []
private def a606 := C 0x1701860002dd019d0aead501eaa41ca9c27ffdfe6135031f3f586a0775001b [Z a605]
private def a607 := C 0x2d01e70404d6019f0aead301eaa41ca9bb55a88235050316191f3f58086d001d [Z a606]
private def a608 := C 0x29d03802e0888080ae6d501e9f61c9eec55a8824735050316191f3f4f097f001d [Z a600,Z a601,Z a602,Z a603]
private def a609 := C 0x3c8520501d3050aece201eaa81caf817ffdfe62563f1f160535616c090197001a []
private def a610 := C 0x2dc5d0001ee03b90aedc301eaad1cb0fa7ad7f8614f351d1f3f566a080190001b []
private def a611 := C 0x2ca01dc0504bd110aecd601eaa81caed579df80563f1f16051d354f6109018f001c [Z a609,Z a610]
private def a612 := C 0x1b8590001e102910aeeeb01eaad1cb4a27ffdfe6a613f1f0335626c08018a001a []
private def a613 := C 0x5f01b50003be02940aeee801eaad1cb49555a8824f351d0503161f3f61090181001d [Z a612]
private def a614 := C 0x902bc5d06cb170ae49801e9991c989c3fff803f1f1603051d3540086c001e [Z a597,Z a598]
private def a615 := C 0x130680320fe5090ae6d401e9f61c9ee73fff803f1f191603053547086c001e [Z a608,Z a604,Z a607]
private def a616 := C 0xe460201bc3a0af0c201eaad1cb8b96ef2804840160305063558086c001c []
private def a617 := C 0x13d2501a1010af1de01eb941cbc9228f1b2dad8029447060500161f4e02a90901920017 []
private def a618 := C 0x44b1401d0400af3fb01ecb21cc29a0ff080808001c04e1f1600030501ae02a10901900018 []
private def a619 := C 0x85e3a01f1160af4ea01ecf01cc4cd0ff080808001c04e1f16000305064701ae02a60b01aa0018 []
private def a620 := C 0x1d01816502d9010af1dd01eafd1cbc850ff08080804e1f16000305064701ae02940a01900018 [Z a617]
private def a621 := C 0xf212962010af1ae01ead41cbaf80ff080808001c04e1f160003050601ae028c0a01960018 []
private def a622 := C 0x72f1101821d0af2de01ebe21cbede0ff080808001c04e1f16030601ae029808018c0018 []
private def a623 := C 0x1a27286c010af3a401ebf71cc0aa0ff080808001c04e1f0003054701ae029e0901960018 []
private def a624 := C 0x402313620d0af3d801ec9f1cc1b80ff080808001c04e1f1603050647029f09018e0018 []
private def a625 := C 0x117044a070af38d01ebf31cbfe00ff080808001c04e1f0003064701ae02990901960018 []
private def a626 := C 0x204aa02f60bfa030af1ac01ead41cbae40ffffdf8018a4e1f16000305064701ae0a0188001a [Z a621,Z a620,Z a622,Z a625,Z a623,Z a624,Z a618,Z a619]
private def a627 := C 0xd480001bf550af89901ee941ccdc45fd0f9e0018a0500164e74019201cc0801880017 []
private def a628 := C 0x1e01852202d7020af7f701edfa1cccea0395dec8744e160003050658018a0978001a [Z a627]
private def a629 := C 0x68490601c0010af6c801edf41cc99c01ffffe058350603001f4e6a086d001b []
private def a630 := C 0x1901b72203de2f0af7ca01edfa1ccbef01ffffe0583506050300164e740973001b [Z a628]
private def a631 := C 0x19632030180190af98101ee9c1ccfcd01ffffe058350605031f4e7a0871001b []
private def a632 := C 0x22460001aa680af9e101ee9f1cd1c401b2e7c46a4735001f4e710774001b []
private def a633 := C 0x704f003a30dc4010af19601eab31cba9e79df804e1f160003050635474f0a7e001c [Z a626]
private def a634 := C 0x18702fe2b07e6050af6c401edf41cc98b79df804e1f16000305063558096c001c [Z a629,Z a630,Z a631]
private def a635 := C 0x5331c0188070af69101edd81cc88379df804e1f160005063547560979001c []
private def a636 := C 0x134000186350afbec01eed01cd7a20adfe0808001ee3503161f4062028e0801930019 []
private def a637 := C 0xd36000183430afcbb01eed41cd8e60adfe0808001ee0500161f4062029b0801880019 []
private def a638 := C 0x38261165080afbc301eebf1cd6b50adfe0808035050300161f406201fd0901810019 []
private def a639 := C 0x3001e53004cd100afbbb01eebf1cd68e04dbf6a2a062401f160003053501ee090180001a [Z a638,Z a636,Z a637]
private def a640 := C 0x135370188010afdcf01eeef1cdbd004dbf6a2a0624016030506355801f809018a001a []
private def a641 := C 0x54b3a01c60b0aff9401effb1cdfef5fd0f9e001ae6a401f000306019201d10901900018 []
private def a642 := C 0xa766202bc020afeee01efd71cdf8415aa80a00192350603001f406a01ae0901870019 [Z a641]
private def a643 := C 0x1400201b9210afea201efd31cdda707ffffe06a4f401f00030658018a090184001a []
private def a644 := C 0xe533401da010b83ec01f1e91cecc62697fb89f402ac02a6019240000306018a01ae02a802ad0b01e80014 []
private def a645 := C 0x901b4019703d80e0b83cc01f1cf1cebe90f9beff08001ae018a06050300164074019202a60b01b10017 [Z a644]
private def a646 := C 0x11492501c7130b81ed01f0ef1ce6fe0f9beff08001ae018a0503001674019202960901970017 []
private def a647 := C 0x14320201891a0b839401f1cd1cead10f9beff080018a0605031640740192029f0901950017 []
private def a648 := C 0x1a26136f030b82ee01f1ba1ce9e20f9beff08001ae018a05030040740192029e09019d0017 []
private def a649 := C 0x1162046110b82b601f1941ce8c50f9beff08001ae050300164074019202970901930017 []
private def a650 := C 0x54f0001d3540b85b801f3831cf0d05fd0f9e0018a050016404f74019201cc09019a0017 []
private def a651 := C 0x6903bb029409b8180b81e801f0ef1ce6e00ffffdf8019274401600030506018a01ae0a01920018 [Z a646,Z a649,Z a648,Z a647,Z a645]
private def a652 := C 0x32410001aa730b86a601f3b71cf2ec07ffffe0018a58050300404f74019309018d0019 []
private def a653 := C 0x8400201aa380b81a001f0d31ce59f0395dec8744f4003050635587a09018a001a []
private def a654 := C 0x6a5b1701ee1f0b86fa01f3b71cf4c101ffffe058350605031f404f7a090183001b []
private def a655 := C 0x49028f6e05dc010afea101efd11cdd9e01ffffe058350603001f404f6a097f001b [Z a643,Z a642]
private def a656 := C 0x502e6019407a1020afbb701eebd1cd5f101ffffe0583506050300161f40620a7f001b [Z a639,Z a640]
private def a657 := C 0x1f05db02e40fa7390b819f01f0d31ce59a01ffffe058350605030016404f740a0185001b [Z a653,Z a651,Z a650,Z a652]
private def a658 := C 0x39431401ad1d0b80dc01f0bf1ce3ed01ffffe058350500161f404f71090186001b []
private def a659 := C 0x13a00019a3b0b888401f3ce1cf7b201ffffe06a4000030635476274090186001a []
private def a660 := C 0x2ac6a2402aa480b87f701f3ce1cf78301b2e7c46247350603001f406a097f001b [Z a659]
private def a661 := C 0x2c6d00029001990b89f401f3f21cfc9f01b2e7c46a4735001f404f71080186001b []
private def a662 := C 0x1501cc00048101e10b89ac01f3f21cfae4018bdce04f401f00030635476a097e001c [Z a661]
private def a663 := C 0x3531801dc0c0afae301eea51cd48c018bdce04f401f160005063547560a018b001c []
private def a664 := C 0x4d0cbc0591218b030afbb601eebd1cd5e8018bdce04f401f160003050635580a7e001c [Z a656,Z a655,Z a658,Z a657,Z a654]
private def a665 := C 0x1e401b72403eb4d0b87f201f3ce1cf6f3018bdce0401f16000305063547620a7e001c [Z a660]
private def a666 := C 0x2c9600501f63e0b8c9401f3fc1d81f155a88256401f1600050635580979001c []
private def a667 := C 0x1d17300029a02c40b8cf901f4811d83f255a8823506050300161f4058096b001d []
private def a668 := C 0x209b203f019a6010af19501eaaf1cba9555a882473506050300161f4e096b001d [Z a633,Z a635,Z a634,Z a632]
private def a669 := C 0x1b430401b0060b8b8f01f3f61cff9a55a88247350605031f4052086d001d []
private def a670 := C 0x3f410201a41b0b8bd201f3fa1d80ca55a88247350605161f40540874001d []
private def a671 := C 0x45380001957d0b8ec001f4811d87ee6ef28040160305061d354862097a001c []
private def a672 := C 0x1b780002c401930b8eaa01f4811d87ae55a88248351d06050316404f0979001d [Z a671]
private def a673 := C 0x2882a006b02b20b8ff201f49b1d8bdf0feffe8274524e351d057101ae0801900019 []
private def a674 := C 0x1e2770002b702d90b8fcb01f49b1d8af301bde2de524e351d051f4f71080184001b [Z a673]
private def a675 := C 0x19b29007101c40b90e001f49b1d8df701bde2de544e351d0605161f62090184001b []
private def a676 := C 0x10520001d5620b91c201f49b1d908c70e8c7806e564e350605166201dd0901980019 []
private def a677 := C 0x1cd451a01ad340b92f101f4d31d93e202adffdaa001804f00061d354e5601ef0901970018 []
private def a678 := C 0x180410001a901c10b93c201f4ed1d95ac06bfff9874564e1d06004f6a018a0901940019 []
private def a679 := C 0x1470001bd480b94bb01f4ed1d97e90ffffdf8018e564e1d004f018a01af0801920017 []
private def a680 := C 0x4f01841402db7f0b948401f4ed1d96d701f5b0804f1f00061d354e560180090189001a [Z a679]
private def a681 := C 0x2938160193160b95c101f5811d9ac901ffffe06c4f16000506354e56740a0195001a []
private def a682 := C 0x4d02d36206fb170b92b701f49f1d92bb01bde2de564e351d06001f4f6a090188001b [Z a677,Z a678,Z a680]
private def a683 := C 0x20781602bb4d0b958a01f5811d99b601bde2de564e35060500161f4f6c0a018e001b [Z a681]
private def a684 := C 0x4b570001e501a20b96b601f59a1d9d8201ffffe06c624e350603006a740901890019 []
private def a685 := C 0x64f0201d14b0b978d01f59a1d9ee701ffffe06c624e350603001f01800901830019 []
private def a686 := C 0x465b0001f001a10b988701f59f1da1ad01ffffe071624e351d001f01800801840019 []
private def a687 := C 0x104a0201b4420b98e601f59f1da3a601b2e7c46a0003061d354e6274090182001a []
private def a688 := C 0x6f03980908b101ae0b96aa01f59a1d9cd501b2e7c4624e351d0603001f6a097b001b [Z a684,Z a685,Z a686,Z a687]
private def a689 := C 0x38370001896f0b99c201f5a31da58601b2e7c4624e3506050300161f6c0a0181001b []
private def a690 := C 0x3265020282640b9b8301f5b71da8ef01dde3fe716a4e35004f6c740801900019 []
private def a691 := C 0x652e007801930b9ad401f5b71da7f401b2e7c46c4f0306354e6a6e080184001a []
private def a692 := C 0x1b3b00019d560b9ccb01f5bc1dacdc01aad0826a4e351d001f4f71080182001b []
private def a693 := C 0x1502ba05069c01950b9ad201f5b71da7ea018bdce04f1f0003061d354e6a097a001c [Z a691,Z a690,Z a692]
private def a694 := C 0x19904ac1d0ba501b60b96a201f59a1d9cbd018bdce01f16000305061d354e620a7a001c [Z a688,Z a689]
private def a695 := C 0x1b604e37f0cc9650b91bf01f49b1d8ff4018bdce04f1f160005061d354e560a0187001c [Z a676,Z a682,Z a683]
private def a696 := C 0x1c501b61a03e5140b8fa901f4811d8a8d018bdce04f1f0305061d354e52097c001c [Z a674]
private def a697 := C 0x3fa0e8c01c424df150b8fa801f4811d8a845fd1804e351d06050300161f4f0a79001d [Z a696,Z a675,Z a695,Z a694,Z a693]
private def a698 := C 0x2d5560001de03ab0b9e8301f5c51db0b779deff8001c07456060540526201dd0901a60017 []
private def a699 := C 0x1cd540001de02a10b9f8d01f5c51db38d6ef28052401f0305061d3562097c001c []
private def a700 := C 0x1b3028b0005b103be0b9df001f5c51daff75fd1804f351d0605031f4052097b001d [Z a698,Z a699]
private def a701 := C 0x23530001c4760ba0b801f5c51db6bd5fd1804f351d060500161f40560a0186001d []
private def a702 := C 0x6f03c40208ef03bf0b9def01f5c51daff02f8080401f16000305061d354f0a78001e [Z a700,Z a701]
private def a703 := C 0x1cd1db309d44df43f0af0bd01eaad1cb8a12f8080401f16000305063547096a001e [Z a616,Z a668,Z a663,Z a664,Z a665,Z a662,Z a669,Z a670,Z a666,Z a667]
private def a704 := C 0x1601b70003e801cd0b8df001f4811d86952f808040160305061d35480866001e [Z a672]
private def a705 := C 0x15520201db1a0ba2c801f5e41dbbeb7ffdfe614f03063548586a080182001a []
private def a706 := C 0x1a591d01e7330ba1ef01f5c71dba847ffdfe611603050635485862090182001a []
private def a707 := C 0x1f25b0001f002cd0ba3be01f5e91dbe9e6ef280621903063548586a087c001a []
private def a708 := C 0x1be02e022078f350ba1ed01f5c71db9fd3ffffe4f1916030506354858097a001c [Z a706,Z a705,Z a707]
private def a709 := C 0x3530000180650ba1bd01f5c71db8fd3ffffe4f4719160506354856090187001c []
private def a710 := C 0x59440901cd090ba68201f5e91dc4df07ffffe074520506354f5661019209019b0018 []
private def a711 := C 0x16410001ab570ba6c801f5f21dc6b107ffffe07658521f05064f56018a0901970018 []
private def a712 := C 0x58019409039e580ba5b301f5e91dc39001ffffe061564f3506055258740901980019 [Z a710]
private def a713 := C 0x31622602800d0ba7de01f5f41dc9b35da1fe82625606051952587401c009019a0017 []
private def a714 := C 0x1002a90b069e590ba5b201f5e91dc38b79df8058521f0506354f5661090191001a [Z a712,Z a711]
private def a715 := C 0x1a3a02019d050ba98d01f69e1dccf801b2e7c4625835051f52617108018c0019 []
private def a716 := C 0x75c0601f30c0baa9801f6b81dcfe801ffffe074030506354f58647609018c0018 []
private def a717 := C 0x183570301d7450bab8201f6c21dd1fa7ffdfe61521f05354f587108018b001a []
private def a718 := C 0x1201871c02e5010ba8f001f69a1dcca77ffdfe61521f030506355862090184001a [Z a715]
private def a719 := C 0x5d03912b088e030ba8ee01f69a1dcc9e45eeae521f19030506354f58097c001c [Z a718,Z a716,Z a717]
private def a720 := C 0x1a45c0901f00d0bad8001f6c71dd6ed01aad0826a584f35065461740801920019 []
private def a721 := C 0xe560201d7330baca901f6c51dd5937ffdfe61541f16050635586209018b001a []
private def a722 := C 0xb2a000182350bafb601f6e01ddda670e8bff60180561f000658627601d109019b0016 []
private def a723 := C 0x43b02019d0b0bb0ad01f6ea1ddff65fd0f9e001c00192018062566101af01e10801b60013 []
private def a724 := C 0x436e0802a70c0bb08601f6e61ddf8701ffffe061561f000635586201800901910018 [Z a723]
private def a725 := C 0x62d080181090baef701f6d01ddbec01ffffe06a6156063558626e0801930018 []
private def a726 := C 0x113e08019e020bb2b501f78a1de5ae05fd87cdf801ef01c0620056019301ec02830801b20011 []
private def a727 := C 0x65019f22038f240bb1f501f6f41de48a79deff8001c0766205005674019301ec0901aa0013 [Z a726]
private def a728 := C 0x5b028028058f190bb19e01f6ee1de2a00395dec8018a745616000506627601920a019f0016 [Z a727]
private def a729 := C 0x3f02821e05d20a0baef601f6d01ddbe5018bdce062583506001f56616a0901900019 [Z a725,Z a722,Z a724]
private def a730 := C 0x2502be2806a9210bb19601f6ee1de288018bdce0625835060500165661740a01960019 [Z a728]
private def a731 := C 0xb5e1e01ff260bb4df01f7c21deb8f1ed68080019201807456000676018a01ae0901a50014 []
private def a732 := C 0xf01ab4803c30f0bb4c101f79a1deabe01aad0826a584f3506005661740901960019 [Z a731]
private def a733 := C 0x4905924a0dcf0b0baef501f6d01ddbe07ffdfe61561f160005063558620a018f001a [Z a729,Z a730]
private def a734 := C 0x17079201b812e20c0baef401f6d01ddbdb55a882584f35060500161f56610a018e001b [Z a733,Z a732]
private def a735 := C 0x2d507ee01bd14cd4e0baeb201f6d01ddaae3ffffe561f1916000506354f580a0187001c [Z a734]
private def a736 := C 0x76410301b01f0bb8d601f88d1df59e79deff8001d101927662007401aa01d70801a70012 []
private def a737 := C 0x3601820302cf200bb8d501f88d1df5993480808001aa018074006276019201d10801a20013 [Z a736]
private def a738 := C 0x2201e30304d06d0bb88801f88d1df3c501dde3fe746a3500586271760801920017 [Z a737]
private def a739 := C 0x6f5e0001e801cd0bb7a801f88d1df1d701aad0826a6135060358626e0801850019 []
private def a740 := C 0x1f202c30606bc6f0bb88601f88d1df3bf01aad0826a6135001f58627108018a0019 [Z a738]
private def a741 := C 0x18e048c060aaf01d40bb7a101f88d1df1bf79df80613506050300161f58620a0181001b [Z a739,Z a740]
private def a742 := C 0x1d55e0001ec02b30bb6c201f88d1defcc55a882581f16030506354f5d097c001c []
private def a743 := C 0x3606f75c128a5c0ba5af01f5e91dc2ff3ffffe4f35060503191f4752097b001d [Z a714,Z a713,Z a719]
private def a744 := C 0x4f028b0b05a2360baca601f6c51dd5893ffffe4f35060516191f4754090182001d [Z a721,Z a720]
private def a745 := C 0x3f05bb060ddf02b40bb6c101f88d1defc73ffffe4f350605030016191f580a79001d [Z a742,Z a741]
private def a746 := C 0x5d03f3220a82670ba1bb01f5c71db8f62fe8be47191603050635480866001e [Z a709,Z a708]
private def a747 := C 0x411b8202ed45cb680ba1ba01f5c71db8ef22f798350605030016191f470965001f [Z a746,Z a743,Z a744,Z a735,Z a745]
private def a748 := C 0x400ca501942083180ae49701e9991c989722f798351d050316191f3f0867001f [Z a614,Z a615,Z a611,Z a613]
private def a749 := C 0x6830fe0b9a0180d5400af0bc01eaad1cb89a22f798351d06050300161f400965001f [Z a703,Z a704,Z a697,Z a702]
private def a750 := C 0x7f4c0001ba01cb0bbda901f8d61e80c33ffffe4f3f0503161f4e580875001b []
private def a751 := C 0x4e01a700039901f50bbcff01f8d61dffd717f4a01f191603051d3f07560020 [Z a750]
private def a752 := C 0x1088301cb1597020adc9301e7b11c82f917f4a01f1916000305063108520020 [Z a592,Z a583,Z a593,Z a594,Z a591]
private def a753 := C 0x2430201af2e0bbef601f8d81e84d70ecb93a056352100050b314f0193090183001c []
private def a754 := C 0x4b3802019b2f0bbfd601f8f21e86d20caedfe05b2116030506314f018a097e001c []
private def a755 := C 0x34250271070bc1d401f98a1e8c8f0880808080018a621605060b01820288080183001a []
private def a756 := C 0x52202581a0bc29301f98c1e8dcb0880808080018a621600050b310291087b001a []
private def a757 := C 0x1a1a004b340bc1f901f98c1e8d800880808080018a6216060b310182028e08018d001a []
private def a758 := C 0x101b101a203e4020bc1d201f9881e8bfd0395dec86235160005060b3101820975001c [Z a755,Z a757,Z a756]
private def a759 := C 0x41e125d030bc0d601f8f41e89a70395dec86235211600050b3171097b001c []
private def a760 := C 0x3c240261040bc0f401f9861e8a840395dec862352116030531720874001c []
private def a761 := C 0x33590401f11f0bc5b501fab91e96850fffd080018a210003060b314f018e097a001a []
private def a762 := C 0x2b4e0001c6790bc4db01fab91e949c06bfff9801804f31060321350187087d001b []
private def a763 := C 0x2019c06039a200bc5b401fab91e95fd06bfff9801804f310b06030021018a0979001b [Z a761]
private def a764 := C 0x7f02b92006ab01af0bc4a501fab91e938c01ffffe035210003060b314f01800974001c [Z a762,Z a763]
private def a765 := C 0x1af4a0501be020bc3db01fab41e91ce01ffffe06a352103060b4f7e0874001c []
private def a766 := C 0x602d701ba07ab040bc0d501f8f41e899e01c5ec80310b06050300162135620a73001d [Z a759,Z a760,Z a758]
private def a767 := C 0x5c03d22b09bd030bc3af01faae1e90cf01c5ec804f310b06030021356a0973001d [Z a765,Z a764]
private def a768 := C 0xd4f0001ce5c0bc78101fad91e9a8c01c5ec804f310b050016213571097a001d []
private def a769 := C 0x401800202d5300bbfd501f8f21e86c901c5ec804f310605031621355b0979001d [Z a754]
private def a770 := C 0x3e4d0001d4018b0bc8e801fba71e9ed401aad0826a35210306316f0768001c []
private def a771 := C 0x18d543501d5010bc89201faf21e9cf955a8823521160005060b3156096d001e []
private def a772 := C 0x2018b0002f0018d0bc8e601fba71e9ece55a882352116030506315b0866001e [Z a770]
private def a773 := C 0x408ec029617bc300bbef401f8d81e84c155a882352116000305060b314f0a72001e [Z a753,Z a769,Z a766,Z a767,Z a768]
private def a774 := C 0x20280064480bcaac01fbc41ea2e355a8824f310503001621660865001d []
private def a775 := C 0xb6d0002a0780bc9fc01fbc41ea1d720808031050300162137074f001f [Z a774]
private def a776 := C 0x113e1a01a4180bcdaf01fca91eab955fd0f9e001d10192050316216601ae01e10901a10017 []
private def a777 := C 0x2461201b6230bccb901fc951ea8de47e8878001ae661600030535019201bf09018c0018 []
private def a778 := C 0x30771e02ba190bcdae01fca91eab9047e8878001ae662116000305019201d109018a0018 [Z a776]
private def a779 := C 0x192f027c020bccff01fca71eaa9447e8878001ae6616000335019201d00801860018 []
private def a780 := C 0x1302c53c06e91c0bcbfd01fc8b1ea7a307ffffe0664f2116000305350192097c001a [Z a777,Z a779,Z a778]
private def a781 := C 0x353c3f01a5060bcecf01fcc71eaeaf06bfff984f37210003355801800878001a []
private def a782 := C 0x29018b4102fa070bcece01fcc71eaeaa01ffffe05835030021374f6a0877001b [Z a781]
private def a783 := C 0xe02f86407f20f0bcbcf01fbe31ea6a601ffffe0583505030016214f660979001b [Z a780]
private def a784 := C 0x1f400001a95f0bd0c301fd8b1eb3ae018bdce0624735030021376a0877001b []
private def a785 := C 0x1b9501501e4010bd1bc01fd8d1eb5ff02fec3f08001c04f21000347018e01e608018a0016 []
private def a786 := C 0x19001aa1703db170bd18b01fd8b1eb4ea018bdce06647350300214f6a0879001b [Z a785]
private def a787 := C 0x1a018c0302e9060bcffc01fd881eb1fa55a8823721160003053547620976001c [Z a784]
private def a788 := C 0x1d36040196130bcb8b01fbdf1ea4e555a8824f3721160005354756090183001c []
private def a789 := C 0x18607c801c314b7270bcaf701fbdf1ea4a447e88847350503001621374f0975001d [Z a788,Z a783,Z a782,Z a787,Z a786]
private def a790 := C 0x134a0201bd390bd38c01fda21eba9947e88847350500162137560870001d []
private def a791 := C 0xc3f0201a5130bd3fe01fda81ebcc001bde2de625221051d355666080185001a []
private def a792 := C 0x63019e07039c260bd3eb01fda81ebc8a47e888523721051d354f56080181001c [Z a791]
private def a793 := C 0x1450001aa460bd5a601fdaf1ebfec47e8884f351d0516213754087a001d []
private def a794 := C 0x2808f301c917e5280bcaf601fbdf1ea49d2f808037211600030535470862001e [Z a789,Z a790]
private def a795 := C 0x15e0001ee5f0bd6d901fdc41ec3a23ffffe4f3d21160305063558097a001c []
private def a796 := C 0x3f570001e401960bd7bb01fdd91ec598208080351d0b050316213f0863001f []
private def a797 := C 0xf0bbd01d41ea6290bcaf501fbdf1ea498208080351d050300162137085d001f [Z a794,Z a792,Z a793]
private def a798 := C 0x2a0c8203891fe0020bbef201f8d61e84b30fab802116000305060b31084e0020 [Z a773,Z a771,Z a772,Z a775]
private def a799 := C 0x1a9501a01c2010bd8d001fdd91ec8a531bb80270b05001619254f0860001f []
private def a800 := C 0x190453001b6180bdbc101fea81ecff70ffffdf8018a5a060319256a01ae0801810019 []
private def a801 := C 0x18301a03803aa020bdaf301fea01ecea001ffffe05a35060319254f6a0877001b [Z a800]
private def a802 := C 0x82f160182290bdaa001fdf31eccbe01ffffe05a3506050316254f61097d001b []
private def a803 := C 0x82500652d0bdce901fed81ed3af01ffffe04f3325030635610180087c001a []
private def a804 := C 0x65a0001f5600bdcb601fed81ed2a37ffdfe6135060325334f6a087b001b [Z a803]
private def a805 := C 0x6d540301e0120bddd901feda1ed5dd05fd84800180620603192533018a087b0019 []
private def a806 := C 0x2e01960203916f0bdca701fed81ed1fc55a8824f3325160305063561097a001c [Z a804]
private def a807 := C 0x6f02886505c32a0bda9f01fdf31eccb955a8824f251916030506355a0976001c [Z a802,Z a801]
private def a808 := C 0x5601870302ec2e0bddbd01feda1ed58d55a8823325191603050635620974001c [Z a805]
private def a809 := C 0x18a440301b7170bdf8301fedd1ed9a101ffffe05625160506355a760879001a []
private def a810 := C 0x36430001a5790bdfd801fee01edaff3fff80350605031619255a0863001d []
private def a811 := C 0x3804d86a0cc93f0bda8a01fdf31ecbf73fff8035060503161925334f0973001d [Z a807,Z a806,Z a808]
private def a812 := C 0x2e06a66d10e54c0bd9fd01fdf31ecbd120808033251916030506350860001e [Z a811,Z a809,Z a810]
private def a813 := C 0x4e590001e001a70bd9a201fdf31ec9eb08808025191605060b2907510020 []
private def a814 := C 0x2f132007a03a30be0ea01fefe1eddf32080802e16051d2c400655001e []
private def a815 := C 0x1cf4c0001c9029b0be1f201fefe1ee0ba20808040332716053547076b001c []
private def a816 := C 0x7501a70003b0029c0be1f101fefe1ee0b7208080351d05162733400766001d [Z a815]
private def a817 := C 0x1a028400058e029e0be1ef01fefe1ee0b10880801d05161927330650001f [Z a816]
private def a818 := C 0x2c5750002a803ba0be0d301fefe1eddac0880802c1d0516192e0650001f [Z a814]
private def a819 := C 0x28444001ba120be3fb01fefe1ee5d42080803d3116052e3540076b001c []
private def a820 := C 0x1e580201dc030be4e401ffbe1ee7e720808040311600050b354b0869001c []
private def a821 := C 0x101f85404f3150be3f801fefe1ee5ca0caee02e0b05001619310750001f [Z a819,Z a820]
private def a822 := C 0x1a62c811a50280fb030adc9201e7b11c82f1038bd81d0605030016191f084f0021 [Z a752,Z a748,Z a749,Z a747,Z a751]
private def a823 := C 0x2319d4058343d31a0bbeda01f8d61e83ec038bd81d0b060503001621084b0021 [Z a798,Z a797,Z a795,Z a796]
private def a824 := C 0x3bc08a301a515e6230bd8ae01fdd91ec7bf038bd80b06050300161925084b0021 [Z a799,Z a813,Z a812]
private def a825 := C 0x505c0001ed01ac0be69e0280941eebb779df8021160005181f27620865001e []
private def a826 := C 0x501aa1103b5030be69b0280831eeba72fe980271f18050016214f0864001f [Z a825]
private def a827 := C 0xd01fb4c04ff030be69301ffeb1eeb8c7ffe191600030506181f084e0022 [Z a826]
private def a828 := C 0x7489f10a601baff060a93ef01d78b1ac7e22fea120b050302001507390025 [Z a469,Z a468,Z a580,Z a579]
private def a829 := C 0x2d018c90199902edce070adc8e01e7b11c82e12fea120b0605030016073b0025 [Z a822,Z a823,Z a824,Z a818,Z a817,Z a821,Z a827]
private def a830 := C 0x622d130182110be99d0280d81ef39001ffffe07462210f031316357c090188001a []
private def a831 := C 0x10191150385010be99a0280d61ef38179df80351f1613030f213862097d001d [Z a830]
private def a832 := C 0x1510c01d9020be8c90280ca1ef1a879df804f351f16130f21385609018a001d []
private def a833 := C 0x46520201c9280bebf60280f31efa8d79df804f2b1f16032635406809018b001b []
private def a834 := C 0x4501a80403ad090beba10280f11ef8ab2f808040352603161f2b384f090188001c [Z a833]
private def a835 := C 0x4001eb0404cf470beae30280f11ef7932f8080382b1f16032635400875001d [Z a834]
private def a836 := C 0x25520601d1200bee890280fb1effc94bbdf84f2d1f160319353c68090189001b []
private def a837 := C 0x4d3302018b1f0beda90280f91efdcf4bbdf84f382d1f1603353c6109018d001b []
private def a838 := C 0x2501d20c04a5050bed890280f51efcf53fff803c351903161f2d384f090186001c [Z a837,Z a836]
private def a839 := C 0x28b3200018d02bd0bef850281861f829002998ac0684e2d16030f354f7409018f0019 []
private def a840 := C 0x1d9750502d10c0beef40281811f81d64bbdf84e382d1f16030f354f090185001b [Z a839]
private def a841 := C 0x7b01d50504c60e0beef20281811f81d0208080382d1f16030f35400871001d [Z a840]
private def a842 := C 0x4603fa110ab80c0bed820280f51efcdc08808019150f03161f2d07560020 [Z a838,Z a841]
private def a843 := C 0x4306ad1510ba580bead20280f11ef6e002fee01f16030f15192607550021 [Z a835,Z a842]
private def a844 := C 0x1808fc3c17aa1d0be8ae0280ca1ef0d52b80130b03020f1506390025 [Z a832,Z a831,Z a843]
private def a845 := C 0x1e01d8c22aa004b39b370a8feb01d6aa1abdb725e000020305060b1207340026 [Z a449,Z a448,Z a828,Z a829]
private def a846 := C 0x3607f002b514db1109fcdb01d1f81a8b9a19e60b0a060502000c07350027 [Z a422,Z a423,Z a425]
private def a847 := C 0xe01ecbd2cd904e7a60a0a84f701d4ad1aa0ef19e60b06050302000f07330027 [Z a442,Z a441,Z a845,Z a844]
private def a848 := C 0x1893d03019d0b0bf1da0281881f88fe4080110d05060c0f1907470024 []
private def a849 := C 0x2c35000189610bf2bf02818b1f8b9745a298470d04050c154f07550020 []
private def a850 := C 0x2e5c1701e9030bf3d802818f1f8eb922f4801d150c05040d4f07500021 []
private def a851 := C 0x33c0401a8040bf39c02818b1f8d9122f4801d150c050d4d064a0021 []
private def a852 := C 0x1d480001b3650bf5900281a91f92950bd2a21b0c05040d121935085a0021 []
private def a853 := C 0xd029c1b05f8670bf2b902818b1f8af84bbe150c05040d18063c0023 [Z a849,Z a851,Z a850]
private def a854 := C 0x5019b0303960d0bf4d50281a61f90f04bbe150c05040d121907480023 [Z a852]
private def a855 := C 0x1440401b5010bf6ae0281ab1f95bf5ef2ae4f1706050d184d61086e001f []
private def a856 := C 0x28371401aa0a0bf7f60281db1f99d422f3ff80019f611805175101ae0779001c []
private def a857 := C 0xa711c02cc0d0bf7f30281db1f99c35ef2ae5117060504184f61086a001f [Z a856]
private def a858 := C 0xe01c53f04b8020bf7d80281cc1f98f73ffffe4f1804050617195108630020 [Z a857]
private def a859 := C 0x101ab1f03bf030bf6ac0281ab1f95b42fe980191706050d184d07540021 [Z a855]
private def a860 := C 0x2d029d69069d010bf7d70281ca1f98f32fe98019170605040d184f085a0021 [Z a858]
private def a861 := C 0x502a0479010bfaa00282b31fa08145a2984f351706050d2858086e001d []
private def a862 := C 0x8730402ac020bfa9f0282b31f9ffd2fe8be47280d050617354f086d001e [Z a861]
private def a863 := C 0x1801cb080490100bfa910282b31f9fdb05fd881d1706050d2806440021 [Z a862]
private def a864 := C 0x21048c018a0b9a010bf5f40281a91f94907986180d040506171907470022 [Z a859,Z a860]
private def a865 := C 0x1ff5d0501f30b0bfbe90282bb1fa48f22f480351e0d060c3140075f001e []
private def a866 := C 0x7c3f00019b01bb0bfd8a0282c01fa7ab0bd2a2210d0405060c3107490020 []
private def a867 := C 0x18437050195200bfea50282c01faaaf66b3a6280c06050d25354e62097a001b []
private def a868 := C 0x23440001af670bfdde0282c01fa8f62080803525190d06283b0761001e []
private def a869 := C 0x2c01d90504a56a0bfddb0282c01fa8ed01f4800c0605040d192507460021 [Z a868,Z a867]
private def a870 := C 0x2503d80a09a6110bfbe30282bb1fa3fb40800d0405060c1806370024 [Z a865,Z a866,Z a869]
private def a871 := C 0x240da501ba238801890bf29702818b1f8a9b2ef80c0605040d1206360025 [Z a853,Z a854,Z a864,Z a863,Z a870]
private def a872 := C 0x1411301ab010bffe00282c91fae942ec889803502050610122001c608650020 []
private def a873 := C 0x20196510391010bffdf0282c51fae85208080201210060502173508580021 [Z a872]
private def a874 := C 0x74260567020c81b80283e21fb2e55ef2ad80018f6b02064c018801d1077d001c []
private def a875 := C 0x282f007b570c81fb0283e71fb49a19fe8080018f6b0206104c01c00771001c []
private def a876 := C 0x704f0901e91c0c81930283de1fb1ec02f7c0806b3502060c4c01880767001e [Z a874]
private def a877 := C 0xe3d02019d0c0c82c60283e71fb5d801ffffe04c0c0602183570075e001f []
private def a878 := C 0xf5d0f01f4590c83910284821fb7a95b8db79e018a200c060502186201ca097e001d []
private def a879 := C 0x4420001bf460c848d0284971fb9f65defffe001a6623502050620018f01ca090191001c []
private def a880 := C 0x9370e0192110c85960284991fbcea1ffffc8001b362351805018f01bd070183001c []
private def a881 := C 0x1201890202f5470c848c0284971fb9ee19fe8080018f2010060502356201a6090182001d [Z a879]
private def a882 := C 0x1701402a6120c85950284991fbce319fe8080018f10060518356201b3087c001d [Z a880]
private def a883 := C 0xa02b42206b0060c84820284951fb9cc05fd90806235180205061020018f0977001e [Z a881,Z a882]
private def a884 := C 0x20600001ef01800c86ea0284bb1fc18601ffffe04f20100c0602356b086a001f []
private def a885 := C 0x18003db5209f1020c838f0283e91fb79501ffffe020100c060502183562096a001f [Z a878,Z a883]
private def a886 := C 0x302840b05be250c818a0283de1fb1cf5ef2ae35180205060c104c085b0020 [Z a876,Z a875,Z a877]
private def a887 := C 0x8078b7c12e1280c81870283de1fb1c14080100c060502111807420023 [Z a886,Z a885,Z a884]
private def a888 := C 0x19226006901b80c88e50285991fc6ab2091e8a801b1100f11163501ae01c608018a001d []
private def a889 := C 0x5d5c0001f901b90c88e40285991fc6a41ffffc8001ae3516110f101701b1087d001e [Z a888]
private def a890 := C 0x2e2f007c5d0c89c00285991fc89d1ffffc8001ae35161105151701b2087b001e []
private def a891 := C 0x2001f00a04f301ba0c88e30285991fc69b17bbc080171510050f11163501ae0978001f [Z a889,Z a890]
private def a892 := C 0x1ba492201ce100c889a0284f71fc4cd17bbc0804f1715100f163501950878001f []
private def a893 := C 0x2f460201ce340c8bbc0285d71fcd9b03e3f8a06238161105101701860873001e []
private def a894 := C 0x244c1001c8180c8c990285d91fcfab03e3f8a016110f0510174f7c086b001e []
private def a895 := C 0x6622005e01880c8d8f0285f71fd1d801cff0804f17100f11386a0768001f []
private def a896 := C 0x5c02812005c2360c8bba0285d71fcd8c55a8823816110f0510174f08670020 [Z a893,Z a894,Z a895]
private def a897 := C 0x3703a17d08cd020c88980284da1fc4ba0f9f80171510050f11163508600021 [Z a892,Z a891]
private def a898 := C 0x55550601e3020c8e950285f71fd4ac1ebde020160f050c101b3508610020 []
private def a899 := C 0x1c01900602f7040c8e930285f71fd4a479f816110f050c101b074d0022 [Z a898]
private def a900 := C 0x4c591401e8020c8fc90286811fd89607ffffe0614c15100502174f0186090182001d []
private def a901 := C 0x13500401dc4c0c90a20286951fd9fe07ffffe0614c1505020f174f0188090182001d []
private def a902 := C 0x1b25005e400c918702869b1fdca52ec889800186170515194c6201c2080185001c []
private def a903 := C 0x33750402b70b0c90fa0286991fdbf205aad080624c1915100502170186097c001d [Z a902]
private def a904 := C 0x1702e82007c5040c8fc70286811fd8873fff804c19151005020f174f0970001f [Z a900,Z a901,Z a903]
private def a905 := C 0xd38250189030c92da0286bb1fe0bf2ad58020170f02051015194f096b0020 []
private def a906 := C 0x2f310401810f0c93a70286e21fe2971ffffc807021110f02153501c60877001e []
private def a907 := C 0x9550401e1470c94af0286e81fe4fa55a880820188351505021121018601c609018a001d []
private def a908 := C 0x332f067c0a0c95ab0286ee1fe7c655a880820188150502111721018601d1090186001d []
private def a909 := C 0x63f1401bd2c0c96920286f61fe9df1ffffc800189351510050217018601bf090188001d []
private def a910 := C 0x17230460060c96d102878a1feb9c1ffffc8001893515051721018601c2080186001d []
private def a911 := C 0x1894a1901d2050c97e30287b41feea42ec8898001bf018617110205101501c0090185001c []
private def a912 := C 0x50572601dd040c99c90287cf1ff3922febffe001c0018621171102051501ca090189001c []
private def a913 := C 0x44a0201c5370c98ff0287cd1ff1cd2febffe001c0018621110205101501c6090187001c []
private def a914 := C 0x3601e22804ce5e0c98d80287cd1ff0e01ebda4c615100502111721018601c0097a001d [Z a913,Z a912]
private def a915 := C 0x5e761902c3060c97e20287b41fee9d1ebda4c6018a151005021117018601bf090182001d [Z a911]
private def a916 := C 0xa2c0070360c9aba0287f51ff5ae1ebda4c6018a1505111721018601c2080180001d []
private def a917 := C 0x101b92604841a0c95f30286f41fe8fe09aea8a00186211702051015350189097d001e [Z a909,Z a910]
private def a918 := C 0x1203d25d09d6010c97ac02879a1fed8209aea8a0018621171102051015018a0977001e [Z a915,Z a914,Z a916]
private def a919 := C 0x1a01c50c0491480c94ae0286e81fe4ed09aea8a00186211711020515350188097d001e [Z a907,Z a908]
private def a920 := C 0x164a1601cf020c9c8a0288cc1ff9c917bbc08001b101882117110f0201c0087f001c []
private def a921 := C 0x17531401d60f0c9d940288f01ffccd0bfb80808001b70188110f021501bf029408018f001a []
private def a922 := C 0x24280e72130c9cd70288e21ffb9e17bbc080018a1505021721018801b6087a001d []
private def a923 := C 0x13792b02c3040c9bde0288b71ff8db17bbc080018a020f111721018801b1087c001d [Z a920]
private def a924 := C 0x47b1402bc240c9cff0288f01ffc9017bbc080018a15020f1121018801b7087c001d [Z a921]
private def a925 := C 0x5202d201980784010c9bd702889d1ff8ba05aad08001882117110f020515018a0977001e [Z a923,Z a922,Z a924]
private def a926 := C 0x2b1e0055490c9eb20289b51fffd717bbc080018a15100f1721018901a3080182001d []
private def a927 := C 0x1701845c02d24b0c9eb00289b51fffcc039cc0a035151005020f172101890972001f [Z a926]
private def a928 := C 0x69780802b90a0c93950286e01fe1db039cc0a03515020f11172170086a001f [Z a906]
private def a929 := C 0x4b039701bc08b8020c9b990287f91ff794039cc0a0351505020f11172101880972001f [Z a925]
private def a930 := C 0x1531901d9070ca0ab028aac2084d701cff0802117110f0205107c085f001e []
private def a931 := C 0x1481701be010c9fca028a912082d801bfb08038100f111721550762001f []
private def a932 := C 0x5472201c5090ca195028b8f2086f005aad080623c1505021117210188097c001d []
private def a933 := C 0x114e2401d5050ca1dc028bb12088b505aad080623c1510050217210189097c001d []
private def a934 := C 0x20cb503b120ff0b0c93940286e01fe1d12080802117110f020510153509670020 [Z a928,Z a919,Z a917,Z a918,Z a929,Z a927]
private def a935 := C 0xc03ed630aa6190c8fa60285fd1fd7a402fee019151005020f172008580021 [Z a904,Z a905]
private def a936 := C 0x2d13a8068a33b91a0c8fa50285fd1fd7a079f817110f020510151908550022 [Z a935,Z a934,Z a931,Z a930,Z a932,Z a933]
private def a937 := C 0x64310f018b2d0ca2fb028cac208bdb2ad5803c02050c101b214c0863001e []
private def a938 := C 0xb018f3402ff040ca2f6028c87208bc879f819110f02050c101b08530022 [Z a937]
private def a939 := C 0x1b078e01a312ef040c88960284da1fc4ae4bbe15100c050f1116074c0023 [Z a897,Z a896,Z a899]
private def a940 := C 0x55a0001ee5f0ca4a6028cbd208fac0bfafc80018a170510192b4c0193087d001c []
private def a941 := C 0x332a00735d0ca5a4028cbf2091f8039cc0a04f2b1916060517203501880a018e001d []
private def a942 := C 0x1e571a01ed060ca687028cd82093fa01cff080612b10061720356a0878001d []
private def a943 := C 0x5e019504038f020ca48e028cbb208ee155a882351705061016192b4c0975001e [Z a940]
private def a944 := C 0x1ec4b3201c7090ca6f3028cf22096981ebde02b161006051720400864001f []
private def a945 := C 0x3d510001d3018e0ca89c028da42099ce02d5a08201803e2b10061721018a087c001b []
private def a946 := C 0x2901b70003d401e00ca7ca028da42097fc208080352117050610162b3e0975001e [Z a945]
private def a947 := C 0x1d0584690d9b070ca489028cbb208ed04080161006050f1117074a0023 [Z a943,Z a941,Z a942,Z a944,Z a946]
private def a948 := C 0xc36000193420ca9db028dd0209dde1bd6bad26a4d21171510123501ae090190001b []
private def a949 := C 0x2691802825f0cab9b028dd520a1bd01cff08021171510041235620180090180001b []
private def a950 := C 0x184019e050395450ca9d8028dd0209dce20808035161205101517214d0977001e [Z a948]
private def a951 := C 0x19530001d76c0caca8028df220a49b55a8824f1612051017214d68090181001c []
private def a952 := C 0x4703c62408f4470ca9d6028dd0209dc801f480161204051015172108590020 [Z a950,Z a949,Z a951]
private def a953 := C 0x4503fa500a8d060ca9a4028da4209cb34bbe171510050412161908580021 [Z a952]
private def a954 := C 0x9440801c3030cae91028ec720a8fd51a7bbf6018f591610151e4f6101d109019f001a []
private def a955 := C 0x133080185170caefd028ef620abb30adfe0808001c7621e1510165902a40801940019 []
private def a956 := C 0x10194710380050caed9028ecf20aacf51a7bbf65935191610151e6201c7090193001a [Z a955]
private def a957 := C 0x1a04c0b01bf040cb088028fc620ae9251a7bbf6018f59191610151e6201d1090199001a []
private def a958 := C 0x77a5b02d4060caddd028df420a7f001cff0805935160c10151e4f61090189001c [Z a954]
private def a959 := C 0x553400018501890cb0eb028fd120b08b02f7c080621815100c1635617309018a001b []
private def a960 := C 0x201880002dc018a0cb0ea028fd120b08601cff0806135160c1015181e62090183001c [Z a959]
private def a961 := C 0x3501d4040499018b0cb0e9028fd120b0827985804f1e1815100c163561090182001d [Z a960]
private def a962 := C 0x8370001923f0cada4028df420a6d63fff8035160c1015181e40086d001e []
private def a963 := C 0x1f3d0201ae100cb2e2028fd520b4fa4bbdf84f1e100c161938590876001d []
private def a964 := C 0xc0194040386230cb2cf028fd520b4c52080801e18100c161938075c001f [Z a963]
private def a965 := C 0x4b270067720cb5960290aa20bbce1ed2e69aa60292350510217c01e502a80801a10016 []
private def a966 := C 0x186f0002a701870cb5810290aa20bb8b0ff080808001e57c2110051635029208018e0017 [Z a965]
private def a967 := C 0x8600001fd680cb6a20290b020beab0adfe0808001e87c211805163502920801900017 []
private def a968 := C 0x1a3a0d01a70c0cb7a20290b820c0fd1ffffc80019c35160405107c01bf087d001a []
private def a969 := C 0x2dc1a0546010cb8900290e420c3bc1fdfa0e001a6351604050c107c01bf090187001a []
private def a970 := C 0x802980a05db018b0cb4fd0290aa20baf514bec3807c2118100c0516350196090182001b [Z a966,Z a967]
private def a971 := C 0x2ac5c0d01ee010cb7fe0290dc20c38814bec3807c21100c0504163501a6097c001b [Z a969]
private def a972 := C 0x9612802a5080cb7950290b420c0d014bec3807c211005041635019c0872001b [Z a968]
private def a973 := C 0x19c410001b001dd0cb9a90290e920c6d401a2d0a3e801a6018821051635018f01e70801940019 []
private def a974 := C 0x5e01800002de01de0cb9a80290e920c6c91fdfa0e0018f683516040521018801a6090193001a [Z a973]
private def a975 := C 0x2034007d540cbab20290e920c9be1fdfa0e0018f683516051821018801bc09019b001a []
private def a976 := C 0x6e028d0305b901df0cb9a70290e920c6c005fd9080018821180504163568018f090188001b [Z a974,Z a975]
private def a977 := C 0x2f3f0001a66e0cbbb40290ec20cbf905fd9080018821180c05163568019609018c001b []
private def a978 := C 0x15480001cb5d0cbccd02918520cf990f9fd29f8001a610051668018f01bb029408019a0017 []
private def a979 := C 0x6480001bd4e0cbde502918820d2a619fe808001bb68160510018a01a601c70801950018 []
private def a980 := C 0x585d0401fb010cbecf02918a20d4bb1fdfa0e001bc018f681605102101a601c00901a30018 []
private def a981 := C 0xc4c0401c4010cc0e002919620daa1088080808001da68160405102101a602940901990016 []
private def a982 := C 0x1e01aa0803c12c0cc0b402919420d99819fe808001a6211005041668018f01c00901900019 [Z a981]
private def a983 := C 0x2c570601e2270cbfdd02918e20d7b619fe808001a6018a1005041668018f01bf0901980019 []
private def a984 := C 0x2701ac0603cb020cbeb102918820d3eb19fe808001a6018a2110051668018f01bc0901a00019 [Z a980]
private def a985 := C 0x201e60304dd5f0cbccb02918520cf8e19fe808001a6018a10051668018f01bb0801920019 [Z a978,Z a979]
private def a986 := C 0x2b3d00019e680cc28602919e20ddbd17bbfff801a7018a18051668018f01bf0801940019 []
private def a987 := C 0x60321901830a0cbc980290ec20ce8314bec380018f681605101821018a0196090193001a []
private def a988 := C 0x6905bb190eb4600cbcca02918520cf8614bec380018f681604051021018a01a609018d001a [Z a985,Z a984,Z a983,Z a982]
private def a989 := C 0x43f0001a2430cc3de0291a520e1ea0fffd08001966816051021018a019c080187001a []
private def a990 := C 0x18107893912ca0b0cbc970290ec20cdfb0698c380018a21181005041668018f090182001b [Z a987,Z a988,Z a986]
private def a991 := C 0x443d0001a101810cc3a00291a520e0c50698c380018a21180c0416680194087a001b []
private def a992 := C 0x5f08ed3f1795210cbc810290ec20cdc003e88080681604050c101821018a0975001c [Z a990,Z a991,Z a989]
private def a993 := C 0x15b0001e35c0cc4f10291ab20e4db03e880806835160405101821018f097d001c []
private def a994 := C 0x210389030887028e0cb8f80290e920c5b903e8808068351604050c18210188097b001c [Z a976,Z a977]
private def a995 := C 0x112e170181010cc5fd0291c320e7dc2ad480a0040c10182138018001c00877001a []
private def a996 := C 0x18123005a01a40cc7ea0291fc20ecec2ad480a001a6018038210435018f01ca0801960019 []
private def a997 := C 0x1bf1b004901da0cc7b40291fc20ebdb2ad480a001a6018038100435018f01bf0801920019 []
private def a998 := C 0x7801830002e901fb0cc7930291fc20eaf317bbfff8018f3504102138018001a6080187001a [Z a997,Z a996]
private def a999 := C 0x26601801fa220cc8ec0291fc20efb20698c3800180382118100c350196080180001b []
private def a1000 := C 0x2874b1e01cb010cc6bc0291de20e9880698c380382118100c0435018e0870001b []
private def a1001 := C 0x2201da0004c601fc0cc7920291fc20eaec0698c3800180382118100435018f087c001b [Z a998]
private def a1002 := C 0x2ff620301f8120cc9fb0292a420f2a905fd9080018838211804356a018f080186001b []
private def a1003 := C 0x2a13c0001a302dd0ccaff0292a720f4fc15aa80a00196018a3821106a018f01a608019c0019 []
private def a1004 := C 0x1c2019c00039202de0ccafe0292a720f4f70fffd080018f6a10182138018a0196080191001a [Z a1003]
private def a1005 := C 0x1a0481530aea020cc5d70291c120e6dc03e8808035040c101821380180086f001c [Z a995,Z a1000,Z a1001,Z a999]
private def a1006 := C 0x7101f50004ee02e60ccaf60292a720f4dc03e880806a040c10182138018a0873001c [Z a1004]
private def a1007 := C 0x14a3401c4100cb4b1028fdb20b99c01ffffe03821100c05041635590974001d []
private def a1008 := C 0x67079f66138c030cc5d60291c120e6d501ffffe0382118100c04356a086e001d [Z a1005,Z a1002,Z a1006]
private def a1009 := C 0x2d3a000196670cccf50292a720f9e101ffffe03821100c0416356b086e001d []
private def a1010 := C 0x4e560301e4010ccddb0292a720fbe42fe9803b211815100416354f097c001d []
private def a1011 := C 0x960110281430ccebc0292aa20fde602d5a082018062350c15214d59018809019d0018 []
private def a1012 := C 0x19501ca180482460cceb90292aa20fddd55a882594d2115100c051635620a0190001b [Z a1011]
private def a1013 := C 0xa19a202cc42b9110cb4b0028fdb20b993208080351604050c10182138096d001e [Z a1007,Z a970,Z a972,Z a971,Z a994,Z a992,Z a993,Z a1008,Z a1009]
private def a1014 := C 0x2d5a0001dd01870cd0910292c22181fd0bd2a22118100c05041638085c001f []
private def a1015 := C 0x12420201ab020cb3ed028fd920b7e40bd2a2211815100516300758001f []
private def a1016 := C 0x306ca01e51193410cada2028df420a6cc01f48019160c1015181e07570020 [Z a962,Z a958,Z a956,Z a957,Z a961,Z a964]
private def a1017 := C 0x1bc440501c00d0cd1f20292c42186db02f7c080311b040c104f01800763001c []
private def a1018 := C 0x2a3e0201b4010cd1970292c22184db01cff080100c0504161b31620862001d []
private def a1019 := C 0x18101db0704d3020cd1960292c22184d647f892311b1604050c104f0861001e [Z a1018,Z a1017]
private def a1020 := C 0x7430001a64a0cd3a80292c9218ac102f7c0806a47100c1b4d018a0774001b []
private def a1021 := C 0x1ec32007f029e0cd58c0292e8218fa95b9396980194624704161b018f01d10801900019 []
private def a1022 := C 0x6d410001a701ae0cd5fc0292e82191cc2ef7ffee01c71b1605104762019601d109019f0018 []
private def a1023 := C 0x2b410001a46c0cd6be0292e82192f51ffffc800196624705161b35018f01ca0901a20019 []
private def a1024 := C 0x2a01c10003f101eb0cd5bf0292e82190aa0feffe82018f351b16051047620196090193001a [Z a1022,Z a1023]
private def a1025 := C 0x2502a7050685010cd4de0292e3218ea203e880806247100504161b35018f090182001b [Z a1021,Z a1024]
private def a1026 := C 0x13400018a350cd4880292df218cc003e8808062470c0504161b350188090180001b []
private def a1027 := C 0x21470601b60b0cd79f0292e82194f304bfc1886747100c05164f018a087a001b []
private def a1028 := C 0x2133130190080cd8e20292f62198f82ef7ffee01c701804f351b044701ca0801950018 []
private def a1029 := C 0x162190286090cd8e10292f62198f41ffffc804710041b354f018001c70801860019 [Z a1028]
private def a1030 := C 0x18650001fd7d0cd9e70293a9219bcf07ffffe001804f351b0c10470196080187001a []
private def a1031 := C 0x7d01aa3703bf010cd8bd0292f221989007ffffe001804f351b041047018f080183001a [Z a1029]
private def a1032 := C 0x1e9610301f3610cdb9c0293bc219f9e07ffffe0018a4f1b0410476a018f080187001a []
private def a1033 := C 0x66471301bb140cdad00293a9219dd502f7c0806a470c041b354f0188080180001b []
private def a1034 := C 0x1d50492510add080cd7ff0292ee2196e301ffffe04f351b040c10476a0875001c [Z a1031,Z a1030,Z a1033,Z a1032]
private def a1035 := C 0x1103920908a7360cd4870292df218cb801ffffe0351b1604050c1047620975001c [Z a1026,Z a1025]
private def a1036 := C 0x6d4e0001d001bb0cdcab0293bf21a28302f7c08067100c35586a0664001b []
private def a1037 := C 0x6db340d01811b0cddcb0293bf21a5ab02fec3e801880c041b3558018e07700019 []
private def a1038 := C 0x6ba7c0d02bd420cdda40293bf21a4bf02f7c080018058351b040c0188076f001a [Z a1037]
private def a1039 := C 0x5da01de0d04ab440cdda20293bf21a4b701cff08058351b040c106a0763001c [Z a1038]
private def a1040 := C 0x1bd08b9761689020cd3f00292c9218bf155a88247100c0504161b354f0974001d [Z a1035,Z a1027,Z a1034]
private def a1041 := C 0x4de420001aa05a00cdfba0293cc21aa8201ffffe0624d1d0c161b3570080180001b []
private def a1042 := C 0x3e834000184049c0ce0be0293cc21acd602f7c0806c4f1b0c104d6a018a080189001a []
private def a1043 := C 0x2f94e0001c703c70ce1930293cc21aeaf07ffffe0018a01804f1b1d4d0188018f08019b0018 []
private def a1044 := C 0x2ca019c00038803e60ce0f40293cc21adde01cff0804d1d100c1b354f0180087e001b [Z a1043]
private def a1045 := C 0x4c901810002d305ca0cdf900293cc21a98a01bde2de351b16050c101d4d62097d001c [Z a1041]
private def a1046 := C 0x1d6620001f302b80ce2a20293cc21b18f5fd180623516050c101d670871001c []
private def a1047 := C 0x5cc0c8b01831fab6f0cd3830292c92189d747f892351b1604050c10470861001e [Z a1020,Z a1040,Z a1036,Z a1039]
private def a1048 := C 0x2ba039200088705cc0cdf8e0293cc21a98247f892351b16050c101d4d0869001e [Z a1045,Z a1042,Z a1044]
private def a1049 := C 0x1ab10b901832ab27c0cd2f60292c92189b317f4a01d100c0504161b35085c001f [Z a1047,Z a1048,Z a1046]
private def a1050 := C 0x18d12dc018a30c9270cd0f10292c22183e65fd218100c0504161b074a0021 [Z a1019,Z a1049]
private def a1051 := C 0x44490001b3018d0ce3cd0293cc21b4af5fd215100c0504161d074a0021 []
private def a1052 := C 0x332020189220ce4b80293cc21b6cd4c9d9180211b16120c101e6201c0090185001a []
private def a1053 := C 0x1018b0602f3440ce4960293cc21b5e24080161204050c10151908550022 [Z a1052]
private def a1054 := C 0x58420001b2019a0ce6dc0293dd21bcd01bd6bad24d1d15101719018a01b5080182001b []
private def a1055 := C 0x207b0002bf019b0ce6db0293dd21bccb0ffffdf8018a191710151d4d01a3080181001c [Z a1054]
private def a1056 := C 0x15e0201ee010ce5e10293d621ba8c039cc0a04d1d1505021719350188097c001d []
private def a1057 := C 0x401c30b03f8010ce6bf0293d821bbfa039cc0a04d1d151005021719018a0976001d [Z a1055]
private def a1058 := C 0x41593601f0020ce8890293e521c0a32fe8c08001ae1d15050417197901d109018a001b []
private def a1059 := C 0x7d460001b301c30ce9c50294b321c4ac2fe8c08001ae1d10050217197b01d1090188001b []
private def a1060 := C 0x786e1802ae010ce9a202949b21c3bd1ffffc807b3519170205101d01ae097f001c [Z a1059]
private def a1061 := C 0x720025f030ceb850294b321c89a1ffffc800196151002171935018501ae09018e001b []
private def a1062 := C 0x2d25025c070ceba50294b521c8f91ffffc8001964f15171935018501c2080192001b []
private def a1063 := C 0x3401ac0803c0180ceaf00294b321c7d70fa0808001853519170210154f0196090189001c [Z a1061,Z a1062]
private def a1064 := C 0x314f0201d4340cec9c0294bb21cb970fa08080018535191702104f019e087d001c []
private def a1065 := C 0x8330001863b0cee840294cb21d08d11bad3f5a001dd01ab018835190205154f01c602a60b01cd0018 []
private def a1066 := C 0x6631402800a0cede50294c921cfbb2ec8898001ab018835190205151d4f01c60a01a1001a [Z a1065]
private def a1067 := C 0x2540001d0560cefdb0294e421d4cc79ffffe001d101961505021719018801ae01dd0a01ae0019 []
private def a1068 := C 0x18337030191060ceef70294e121d2c52fe8c08001ae0188351902051d019601cb090199001a []
private def a1069 := C 0x1101d70504b7200ceedd0294e121d1f01bd6bad201961d150502171935018801ae0a0198001b [Z a1068,Z a1067]
private def a1070 := C 0x2001a21c03a8030cedbb0294c521cec81bd6bad24f1d150502171935018801ab0a0194001b [Z a1066]
private def a1071 := C 0x290290570110cf0b40294e621d6a71bd6bad201964f1d02171935018801b1090198001b []
private def a1072 := C 0x1c52a007401ef0cf0fe0294eb21d7f115bfd580019e1d0502171935018801ae09018c001b []
private def a1073 := C 0x1f503db2a09ef040ced9d0294c121cdea0fa0808001883519170205151d4f01960a0193001c [Z a1070,Z a1069,Z a1071]
private def a1074 := C 0x2c3d00019d690cf2840294eb21dacd0fa08080018835191704151d4f01a309018d001c []
private def a1075 := C 0x19a5b0001f801f50cf0f80294eb21d7d90fa08080018835191702051d4f019e090187001c [Z a1072]
private def a1076 := C 0xc3b020194110cf3d20294f921def21bd6bad201a3191710151d4f019601c009019b001a []
private def a1077 := C 0x2d24066c080cf4990294fd21e0a719fe808001ab018a1917020510151d01ae0a0193001a []
private def a1078 := C 0x674a0001b901b10cf6bb02958e21e6b02ec8898001c001961d1505171901ae01c209019e0019 []
private def a1079 := C 0x1fb550001dd02d00cf59c02958e21e38d19fe808001ae018a191702101d019601b1090197001a []
private def a1080 := C 0x1b2490001bf01fb0cf5f102958e21e4ea19fe808001ae018a190210151d019601b7090197001a []
private def a1081 := C 0x101831002e7010cf4980294fb21e09f15bfd5804f1d151005021719018a01ab0a018e001b [Z a1077]
private def a1082 := C 0x4302d10506da010cf59b02958b21e38615bfd58001961d151005021719018a01ae0a0192001b [Z a1079,Z a1080,Z a1078]
private def a1083 := C 0xf34000183430cf7ec02959021e9e015bfd58001964f1d10021719018a01b1090192001b []
private def a1084 := C 0x7c410301c5070cf8d902959221ec8215bfd58001ae018a19170205101d01b0090187001a []
private def a1085 := C 0x826006e2e0cf8b202959221eb8f0ffffdf8019e4f1d101719018a01a308018c001b []
private def a1086 := C 0x364b0d01bd270cfaaf02959921f0ba0fa0808001a31d1510041719018a01ae09018c001b []
private def a1087 := C 0x5470201bc020cf2ed0294ef21dcdb0bd282a0018a19170204151d4f0194090181001c []
private def a1088 := C 0x2d01b80303fc2f0cf8b102959221eb8a0bd282a0018a19170205101d4f019e090181001c [Z a1085,Z a1084]
private def a1089 := C 0x2f04fd210cf3050cf3b40294f121de970bd282a0018a1917020510151d4f01960a018d001c [Z a1076,Z a1081,Z a1082,Z a1083]
private def a1090 := C 0x2b7f1102c3100cfa8602959521efce0bd282a0018a19170410151d4f01a3090187001c [Z a1086]
private def a1091 := C 0x2019d3803b1020ce8840293e321c0810698c3804f1d15050417193579097c001d [Z a1058]
private def a1092 := C 0x105d02a0ef1050ced9c0294c121cde10698c3804f1d1505040217193501880a0182001d [Z a1073,Z a1075,Z a1074]
private def a1093 := C 0x7808dc6416de010cf2ec0294eb21dcd20698c3804f1d15100504021719018a0a7c001d [Z a1087,Z a1089,Z a1088,Z a1090]
private def a1094 := C 0x2901be1803f7020ce9a102949b21c3b20698c3804f1d1005021719357b097a001d [Z a1060]
private def a1095 := C 0x1530001e9540cfbec0295cf21f48501cff080551d1510041735610872001d []
private def a1096 := C 0x11900461a0cfdf90295e521f9fb17bbc080018a6c170204107601b1087d001a []
private def a1097 := C 0x18b17053a010cfe9f0295e721fae217bbc080018a6c17020510157601bc09018b001a []
private def a1098 := C 0x74750702c33b0cfdd80295e521f98f05cbd6e0761510050402176c018a0978001b [Z a1096,Z a1097]
private def a1099 := C 0x3b310001836c0cfda70295e521f88c05cbd6e0761505040217356c0188097e001b []
private def a1100 := C 0xa3400018f3e0cff830295ec21fcd601ffffe06c351704051561790877001c []
private def a1101 := C 0x13604018a0f0cffd202968f21feac01ffffe06c351702040515610188097d001c []
private def a1102 := C 0xb530401de3d0d80e40296ab2281a601ffffe07635170205101d7b086f001c []
private def a1103 := C 0x19502f14607db780cfd9b0295e521f7e401cff08061151005040217356c0972001d [Z a1099,Z a1098,Z a1100,Z a1101]
private def a1104 := C 0x75019c3903915c0d80c50296ab2280d901cff0801d1510050402173576096c001d [Z a1102]
private def a1105 := C 0x7901af1603db550cfbeb0295cf21f481018ff2983519170410151d55086b001e [Z a1095]
private def a1106 := C 0x5513e801ec348d030ce8830293e321bff4018ff29835191702040510151d4f0a77001e [Z a1091,Z a1094,Z a1063,Z a1064,Z a1092,Z a1093]
private def a1107 := C 0x6104db7f0cbf790cfd9a0295e521f7dc018ff298351702040510151d61096b001e [Z a1103,Z a1104]
private def a1108 := C 0x284e0401d21e0d82dd0296e62286bc0bd282a06819170205104701960871001c []
private def a1109 := C 0x254e0201c84e0d82880296e42284da01cff08047100504021738610864001d []
private def a1110 := C 0x714d0d01c4170d84990296ec228ab601cff08019170205101d4d7c0869001c []
private def a1111 := C 0x31370201960b0d83c80296ea2288d7018bd5a04d1d100502173861086c001d []
private def a1112 := C 0xf570001e7660d84f10296f9228c9f0ad59fe055381917101d4f0196080183001c []
private def a1113 := C 0x1031000187410d85db0296fb228ecd2ec8898001ae6138020405106c01c609018b001a []
private def a1114 := C 0x31711202bc420d85da0296fb228ec419ade7a86c1005040217386101ae097e001b [Z a1113]
private def a1115 := C 0x6734000188019b0d88c00297952295fc1fa4b68601ae761d10050238019601c60901960019 []
private def a1116 := C 0x420197050382080d88820297902294db19ade7a8019638170205101d7601ae090189001a [Z a1115]
private def a1117 := C 0x3801da0504ac410d87c90297902293c70bd282a0764f1d10050217380196090184001b [Z a1116]
private def a1118 := C 0x1002a80d05f2530d87b7029790229392039cc0a03817020405101d4f760973001c [Z a1117]
private def a1119 := C 0x533b00019a018e0d86fc0297902291f8039cc0a061381702041d4f700875001c []
private def a1120 := C 0x18e01a61703cc010d85d60296f9228eac039cc0a0613817020405104f6c0979001c [Z a1114]
private def a1121 := C 0x1514c01dd010d8a920297ca229a8201cff08062381917020405106c0973001c []
private def a1122 := C 0x36460001b27c0d8bd20298b9229e9b15bfd58001966819170205106c01ae09018b001a []
private def a1123 := C 0x2d6c00029e01990d8bb50298b9229dc20bd282a06c4f1005021719680196090186001b [Z a1122]
private def a1124 := C 0x13d0001a03e0d8d850298d322a1ee0fa080800185191702104f7c0196080181001a []
private def a1125 := C 0x795c0001ea01d50d8de70298d622a3eb05aad0807c4f1d05040217190188097a001b []
private def a1126 := C 0x5e01e31504ca0a0d8cfb0298c122a1cb01cff0801917020405101d4f7c096f001c [Z a1124,Z a1125]
private def a1127 := C 0x3301a60803bb01a20d8bac0298b9229da201cff080681917020405104f6c0975001c [Z a1123]
private def a1128 := C 0x1019a018103a0010d8a910297b32299fb01bde2de1d1005040217193862096c001d [Z a1121]
private def a1129 := C 0x4803c92209ae010d8bab0298b4229d9b01bde2de4f1d10050402171968096e001d [Z a1127,Z a1126]
private def a1130 := C 0x1f503401db0a0d8fbc0298d822a8860196fbee681702040510616c0869001c []
private def a1131 := C 0x3c0a9101dd1ad6680d84ef0296f9228c8e4bbdf8381917020405101d4f096b001e [Z a1112,Z a1120,Z a1119,Z a1118,Z a1128,Z a1129]
private def a1132 := C 0x23a0001993c0d8f800298d622a6e44bbdf838191704101d55075f001e []
private def a1133 := C 0x6801ac0f03c9100d83c30296ea2288c54bbdf83819170205101d4d0865001e [Z a1111,Z a1110]
private def a1134 := C 0x5e470201ba340d91930299e222acca03e880805815050402174e0188086a001b []
private def a1135 := C 0x2801901502ff010d91800299cf22ac8c018bd5a04e17020405101558085f001c [Z a1134]
private def a1136 := C 0x13a06019f0a0d92f10299fb22b1ae09aea8a001884f4017020405150192097f001a []
private def a1137 := C 0x1873407018d010d93ab029a8122b2cd09aea8a001884f401702051558019609018d001a []
private def a1138 := C 0x184c0201c0400d94a6029a8822b5a007ffffe001924f4017020510150196090185001a []
private def a1139 := C 0x2d01962703855c0d948a029a8822b4ca05aad080151005040217404f01920974001b [Z a1138]
private def a1140 := C 0x5c019a0d03a40b0d92f00299fb22b1a605aad080581505040217404f0188097c001b [Z a1136,Z a1137]
private def a1141 := C 0x1702ff4b0885010d92b70299e422affc018ff2984f40170204051015580971001c [Z a1140,Z a1139]
private def a1142 := C 0x7403be6109b0260d92920299e422af8f2fe8be47151005040217404f0970001d [Z a1141]
private def a1143 := C 0x63a000192400d9684029ac522b9cb05aad0804f4d1d150502174e0188090184001b []
private def a1144 := C 0x3b552b01e7020d96d5029ac922bb922080801702040510151d4e0859001e []
private def a1145 := C 0x27a0402ba690d95db029ac522b8d82080804017020510151d4d0865001e [Z a1143]
private def a1146 := C 0x69058c01a00dd4020d90cf0299a522ab842080804017020405101547085d001e [Z a1135,Z a1142]
private def a1147 := C 0x1f444c01a6020d97e3029af422be862ad580471917020510154d0865001e []
private def a1148 := C 0x1f0eb102c12684550d82810296e42284b62080801d100504021719380858001f [Z a1109,Z a1108,Z a1133,Z a1131,Z a1132,Z a1130]
private def a1149 := C 0x551cdc038e4bca3d0ce5a50293d621b8ec2080801d15100504021719350964001f [Z a1056,Z a1057,Z a1106,Z a1105,Z a1107]
private def a1150 := C 0x150189018502d4030d97e2029af422be8320808015100504021719470858001f [Z a1147]
private def a1151 := C 0x933d308a30188903e0ce5a40293d621b8e201f480191702040510151d08530020 [Z a1149,Z a1148,Z a1146,Z a1145,Z a1144,Z a1150]
private def a1152 := C 0x352c0a0184060d99b7029c9122c2a001ffffe03519100c021b1e6c086a001d []
private def a1153 := C 0x2b32080189050d9a93029c9b22c49d20808040100c021b1e47075c001d []
private def a1154 := C 0x33a040193040d9aec029ca322c6862080801e1b020c1019470757001e []
private def a1155 := C 0x19520201d3470d9bc4029ca922c7fe0698c38055211b041031018f0769001c []
private def a1156 := C 0x138140192010d9dc6029cb322cdab19fe808001b4100c041b47018a01bf0801840019 []
private def a1157 := C 0x2e601101ed020d9e96029ce622cef70fa08080018f47211b103555019608018d001a []
private def a1158 := C 0x401921a02fc470d9d80029cb322cbf00698c38055100c041b2147018a0874001b [Z a1156]
private def a1159 := C 0x120115d150d9fec029cfd22d3a31ffffc80018f58350504021b018801bf09018c0019 []
private def a1160 := C 0x17510a01d5010da18d029db622d6d11ffffc800192350c0504021b018801bf0901820019 []
private def a1161 := C 0x201aa1e03c2440da0c9029da222d59705c69a9a0188211b0204050c3501920977001a [Z a1160]
private def a1162 := C 0x446c2502a6240d9fdd029cfd22d2f105c69a9a0188211b0204053558018f090181001a [Z a1159]
private def a1163 := C 0x1a5a1201e80b0da3b1029e8e22dce419fe808001bf1b0204051058018f01c00901890018 []
private def a1164 := C 0xc4e1c01cf050da2e2029df222db9017bbfff8018f581005021b21018a01bc09018e0019 []
private def a1165 := C 0x2537040186010da4a4029ea022df8817bbfff8018f58100504021b2101c0097e0019 []
private def a1166 := C 0x51e0053230da2c4029df222dabd17bbfff8018f581005021b018a01bb0801800019 []
private def a1167 := C 0x1490601be020da5cd029eaa22e2bd19fe80800192100c0504021b018a01bf097c0019 []
private def a1168 := C 0x2340401800a0da599029ea622e1bd19fe80800192100c05021b21018a01bc0901840019 []
private def a1169 := C 0x2201c826048c130da4ed029ea422e0b80698c380018a211b0204050c1001920971001a [Z a1168,Z a1167]
private def a1170 := C 0x1302b84b06b5010da2b5029dd922da830698c380018a211b0204051058018f097b001a [Z a1166,Z a1164,Z a1163,Z a1165]
private def a1171 := C 0x83e1401b1230da8a8029fc422e9dc79ffffe001ca0196018f1b02053501bf01ec0901a90016 []
private def a1172 := C 0x1e3c0401a3030da8eb029fd822eb995defffe001bf01921005021b018f019601d109019e0017 []
private def a1173 := C 0x44a2c01ba030daa9a029fe422eee85defffe0019235051b21018f019601d30801940017 []
private def a1174 := C 0x242a02731b0da9aa029fdc22ecc55defffe001c2019235051b21019601c70801960017 []
private def a1175 := C 0x4461f01cb020daae602a09022f0a82ef7ffee01c701923505021b21019601ca09019c0017 []
private def a1176 := C 0x6301af3103ca030daae502a09022f0a41ffffc800196211b02051035019201c709018d0018 [Z a1175]
private def a1177 := C 0x11520001cd630dac9402a0c122f3ee1ffffc800196018f211b020535019201ca0901990018 []
private def a1178 := C 0x301bc3403e41c0da9a9029fdc22ecc01ffffc800196018f211b0535019201c20801930018 [Z a1174,Z a1173]
private def a1179 := C 0x1f300201831b0dadd302a0da22f7dd1ffffc8001b501923510041b2101c70801880017 []
private def a1180 := C 0x30741b02be080dadb202a0d422f6fd19fe8080018f211b041035019201b50801850018 [Z a1179]
private def a1181 := C 0x3520601e1160da7ab029f9a22e6ef0fffd08001923504021b21018f0194087e0019 []
private def a1182 := C 0xd01d32d04b10f0dadab02a0d422f6e40fffd08001923510041b21018f01a30801840019 [Z a1180]
private def a1183 := C 0x604f401a10d84030da7fd029fa022e8d00fffd0800192351005021b21018f019609018a0019 [Z a1171,Z a1172,Z a1178,Z a1176,Z a1177]
private def a1184 := C 0x30882029d1596010da7aa029eff22e6e705aad080018f211b020405103501920979001a [Z a1181,Z a1183,Z a1182]
private def a1185 := C 0x1c4a0001b6660dafd002a19f22fcd905aad080018f211b02051035580196090187001a []
private def a1186 := C 0x204d801b50ca3020da2a5029dc822d9d303e8808058100c0504021b21018a096e001b [Z a1170,Z a1169]
private def a1187 := C 0x20472801b5120db0a402a19f22fea603e8808035100c0504021b210192096c001b []
private def a1188 := C 0x202d94d0793110d9fcc029cfb22d2c003e8808058350c0504021b2101880974001b [Z a1162,Z a1161]
private def a1189 := C 0x1208fb02a017c4020da7a9029eff22e6e203e880805835100504021b21018f0976001b [Z a1184,Z a1185]
private def a1190 := C 0x1911cf04d02e9e010d9fa3029cf722d1cc01cff080211b0204050c1035580969001c [Z a1188,Z a1186,Z a1189,Z a1187]
private def a1191 := C 0x18640601f9190db0f202a1c722ffea01cff080472102050c1035670869001c []
private def a1192 := C 0x204d2a01d00f0db1df02a1cd23828519fe808001854d211b020c103501ae090189001a []
private def a1193 := C 0x6533201e00b0db2d402a1f92384bf0fffd08001884d211b02050c1d3501ae0a0193001a []
private def a1194 := C 0x13315018e030db3b102a2c82386cd19fdff988801c7018a4d211b0205101d4f02a60b01b70018 []
private def a1195 := C 0x1001886302ef010db3ac02a2ab2386b755a880824f1d1005021b214d018a01c70a01980019 [Z a1194]
private def a1196 := C 0x3390e019e020db4c202a38e2389cc55a88082018f4f1d1005021b21018a01cf0a019c0019 []
private def a1197 := C 0x5c4a1101d02a0db5d202a3a2238cd719fe80804f1d100c1b214d018a01b50901940019 []
private def a1198 := C 0x340189110381410db5bb02a3a2238c8d0ffffdf8018a4d211b0c101d4f01a3090193001a [Z a1197]
private def a1199 := C 0x5401fd7705af020db3ab02a2ab2386ad0ffffdf8018a4d211b0205101d4f018f0a0195001a [Z a1195,Z a1196]
private def a1200 := C 0x9440001af4d0db6fc02a3b72390941ffffc8001ae018f4d1b021d35019401bf0901a50018 []
private def a1201 := C 0x104b0201ca440db8c902a3bc2394a71ebfff8001b5351d101b214d01ae01c70901a40017 []
private def a1202 := C 0x1f801a60503b701880db88502a3bc2392f019fe808001ae018f4d211b101d3501b50901a10018 [Z a1201]
private def a1203 := C 0x183029d0505d9018a0db88302a3bc2392e90feffe82018f4d211b101d354f01a309019b001a [Z a1202]
private def a1204 := C 0x7203b80a08dd500db6f902a3b723908905aad0804f351d1005021b214d018f0a0190001b [Z a1200,Z a1203]
private def a1205 := C 0x5003cf018c09e3030db3aa02a2ab2386a605aad0804f1d100c05021b214d018a0a0188001b [Z a1199,Z a1198]
private def a1206 := C 0x14580001de6c0dbab702a3c12398f301ffffe05535100c1b214d6c087e001b []
private def a1207 := C 0x126b06029a460dbc9402a3ea239db92fe8c08062211b040c1d355501ca09018d001a []
private def a1208 := C 0x463a040197010dbbda02a3e6239ca22fe8c080621b040c101d355501bf090189001a []
private def a1209 := C 0x5f3a00019d01990dbf9602a4a023a5de19fe808001966c4f211b1035018f01b40901a70018 []
private def a1210 := C 0x3f7f1b02e9080dbef102a48523a4e00fa08080018f5535101b214f6c01960901a20019 [Z a1209]
private def a1211 := C 0x31500201c1290dc08602a4a023a7ff0fa08080018f553510041b216c01ae0901960019 []
private def a1212 := C 0x73502019e1e0dbde902a3f623a1e507ffffe06c4f211b040c3555018809018f001a []
private def a1213 := C 0x114a0d01c3070dbe9e02a3f823a38307ffffe06c4f211b040c1055018a090189001a []
private def a1214 := C 0x4d6800028101b50dc1b602a4a523abb50fffd0800196018a551d1b210188018f01ae0901b00017 []
private def a1215 := C 0x3301c20303e7110dc0f602a4a223aa8a01ffffe055351d0c041b214f0188090188001b [Z a1214]
private def a1216 := C 0x1501f2310581020dbba102a3c1239b8201ffffe055351d100c041b2162097e001b [Z a1208,Z a1207]
private def a1217 := C 0x1f550401db150dbd9302a3f223a08301ffffe055351d100c214f67087e001b []
private def a1218 := C 0x2c552101ea020dc2e902a4a523aef704bfc1887962351d052167018f08018a0019 []
private def a1219 := C 0x3c4e0201ce110dc3d902a4c623b1ad04bfc188018562100c022167018a087e0019 []
private def a1220 := C 0x3844d0001d203d10dc5a402a4dc23b5bd0fffd080018f67211d3562018801a308019b0018 []
private def a1221 := C 0x795e0001f001d70dc79e02a4dc23bac80ffffdf8018a621d102167018f01b50801960017 []
private def a1222 := C 0x1d8640001fc02bc0dc6b902a4dc23b8c90ffffdf8018f210205101d62018a019d09018d0018 []
private def a1223 := C 0x5b02a10005dd02fc0dc5f902a4dc23b7a0039cc0a0672102050c101d62018a097d001a [Z a1222,Z a1221]
private def a1224 := C 0x2fc01a51403ab0f0dc4d402a4c823b3f5039cc0a0672102050c1d35620188090183001a [Z a1220]
private def a1225 := C 0xf018f020385250dc3c502a4c623b0f0039cc0a06721020c10356201850879001a [Z a1219]
private def a1226 := C 0x23382b019b350dc8c002a4dc23bdf803e8808070623504021b216c018f09018e0019 []
private def a1227 := C 0x1815b1f01f5190dc98202a58723bfad03e8808079620c05041b216c018a0901880019 []
private def a1228 := C 0x2f3304018b2f0dcade02a5a823c48911bad3f5a001ff01eb01886205021b216c018a02a60b01d60013 []
private def a1229 := C 0x1601820602e4360dcaa802a5a623c2ea0ffffdf8018f01886205021b216c018a01960a01ac0017 [Z a1228]
private def a1230 := C 0x18801c80d04ad370dcaa702a5a623c2e305c69a9a018a6c211b020405620188018f0a019b0018 [Z a1229]
private def a1231 := C 0x1a5f2b0295530dc8a202a4dc23bd9402f7c0806c211b02040c356270090181001a [Z a1226]
private def a1232 := C 0x4a028d0d05d23e0dcaa002a5a623c2cb02f7c0806c211b0204050c356201880a0189001a [Z a1230]
private def a1233 := C 0x3e270064650dc9f902a5a623c1e702f7c0806c211b0c1035627f080181001a []
private def a1234 := C 0x1c04ba570bfc540dc8a102a4dc23bd8d01ffffe06235100c0504021b216c0a7e001b [Z a1231,Z a1227,Z a1233,Z a1232]
private def a1235 := C 0x45490001b4018e0dcdd702a5d723cbcd02f7c0806c4f2102050c35670188090189001a []
private def a1236 := C 0x1c02d057d0e0dccf802a5d223c9d202f7c0806c4f21020c356770080181001a []
private def a1237 := C 0x10ab8018e1bca2d0dc2be02a4a523adfe01bde2de211b0204050c101d35620a77001c [Z a1218,Z a1225,Z a1224,Z a1223,Z a1234]
private def a1238 := C 0x2901c62403f8010dccf602a5b323c9c801bde2de4f2102050c101d35670977001c [Z a1236,Z a1235]
private def a1239 := C 0x12158b059c3785050d9cd1029cb122caeb47f89235100c0504021b21470968001d [Z a1158,Z a1157,Z a1190,Z a1191]
private def a1240 := C 0x409c301f41985120db1dc02a1cd2381f047f892351d100c05021b214d0970001d [Z a1192,Z a1193,Z a1205,Z a1204,Z a1206]
private def a1241 := C 0x16329309a60183bf1a0d9cbc029cb122caac208080211b0204050c101d350963001e [Z a1239,Z a1240,Z a1216,Z a1217,Z a1212,Z a1213,Z a1210,Z a1211,Z a1215,Z a1237,Z a1238]
private def a1242 := C 0xc4f0601cd160dcecf02a5d723cdeb208080211b0204101d3b0753001e []
private def a1243 := C 0x3db470001be04a20dcfb502a5e023cff3208080351b050c10193139086b001c []
private def a1244 := C 0x1eb3900019002a40dd1b302a5e023d59007ffffe0584e3510051b394f018f0901940017 []
private def a1245 := C 0x1ba7b0002c902b50dd1a202a5e023d4d501cff0804f391b050c10354e580901870018 [Z a1244]
private def a1246 := C 0x6b01ce00049602b90dd19e02a5e023d4c817f4a0391b050c101d3540086d001c [Z a1245]
private def a1247 := C 0x4f02b200068d03810dd0d602a5e023d3910bd2a2241b050c10191d350865001e [Z a1246]
private def a1248 := C 0x38101a30003a504a40dcfb302a5e023cfec0bd2a2241b050c1019310757001e [Z a1243]
private def a1249 := C 0x6201f418058e080d99b5029c9122c29105cbe61d19100c021b1e0752001f [Z a1152,Z a1153,Z a1154]
private def a1250 := C 0x4a5348909b70188c8620d9ba9029ca922c79f05cbe61d100c0504021b210852001f [Z a1155,Z a1241,Z a1242]
private def a1251 := C 0x33c0001ac3f0dd4a702a5ea23dcd117bbfff8018f4f1e15022135018801a50901980019 []
private def a1252 := C 0xd430601a82c0dd68a02a6a223e1c117bbfff801ae210210151e25018f01c00901910018 []
private def a1253 := C 0x17a0c02b5010dd5df02a69c23e0d30ffffdf8018f251e15100221018a01ae09018e0019 [Z a1252]
private def a1254 := C 0x2018c32038f070dd49e02a5e823dcb102f7c0804f251e150c0221350188090182001b [Z a1251]
private def a1255 := C 0x301d51c04a3020dd5aa02a69a23dfc002f7c0804f251e15100c0221018a097c001b [Z a1253]
private def a1256 := C 0x48520601d2010dd7d302a6e923e5b97985804f251e100c022168086e001b []
private def a1257 := C 0x203b158098b020dd3d502a5e023dae709b7e0251e15100c0221350864001d [Z a1254,Z a1255]
private def a1258 := C 0x4004db018f0cbe050dd3d202a5e023dade01bfa21d020c1015191e07510020 [Z a1257,Z a1256]
private def a1259 := C 0x63a9e09cf0198d30a0d99b3029c9122c2877ffe19100c050402181b08500021 [Z a1249,Z a1250,Z a1248,Z a1247]
private def a1260 := C 0x13c8c06ae019cd6150ca995028da4209bff408015100c0504121607480023 [Z a953,Z a1016,Z a1015,Z a1013,Z a1010,Z a1012,Z a1014,Z a1050,Z a1051,Z a1053]
private def a1261 := C 0xc349008bf0189ab010ce5a10293d221b8d540801510050402121707440023 [Z a1151]
private def a1262 := C 0x64f1501d1020dd98802a78323e99301bde2de4f1d161006051728610978001d []
private def a1263 := C 0x23441101b9060dd9d702a79823eae401bde2de1d16100605171928620972001d []
private def a1264 := C 0x3c01e63704e9030dd98702a78323e98c55a882281917050610161d4f0971001e [Z a1262,Z a1263]
private def a1265 := C 0x1002bd6506d8040dd8f002a6f123e8bc5fd2181610060504171908540021 [Z a1264]
private def a1266 := C 0x1729c30adf6ea2100bffd00282c51fadd52b80100c0605020f1107400025 [Z a873,Z a887,Z a939,Z a936,Z a938,Z a947]
private def a1267 := C 0x132020183300ddcb902a7dd23f1ff018ace9a19151202111726620867001e []
private def a1268 := C 0x3036000186660ddeab02a7e723f78005fd90804f261811021540018f0876001d []
private def a1269 := C 0x1c7d0202be2f0dddf802a7e523f5f52fe9804015020c1118264f0869001e [Z a1268]
private def a1270 := C 0x5b4b0401c6360ddd8102a7e123f3be2fe98026180c0215193e0758001f []
private def a1271 := C 0x183104018f080de0f602a7f523fdbc4bbdf83820130c023547620874001b []
private def a1272 := C 0x64f0401ce360ddff002a7ed23fae52fe8be4735020c13384c0765001c []
private def a1273 := C 0x701c90c0491370ddfef02a7ed23fae22080803820130c0235470760001d [Z a1272,Z a1271]
private def a1274 := C 0x5402801405a2390ddfed02a7ed23fadc09b7e020130c02151d350756001f [Z a1273]
private def a1275 := C 0x1973900018f01d00de2f202a8862482f840a0aba0018f623811022d018a01c808018e0017 []
private def a1276 := C 0x79018a0502e9020de2bf02a8812481e808d4eef8018a2d0211313862018f0801850018 [Z a1275]
private def a1277 := C 0x33700019c3a0de28702a8812480c702f7c0806238310c022d350189087e0019 []
private def a1278 := C 0x1e500201d4450de3fd02a8862485d202f7c08031110c022d354f7c08760019 []
private def a1279 := C 0x653c030198110de4da02a8882487cb02f7c08068310c022d354f01890801800019 []
private def a1280 := C 0x2601d90504ae460de3fc02a8862485cb01ffffe04f352d020c1131680875001a [Z a1278,Z a1279]
private def a1281 := C 0x803fc0a0aa54a0de1f702a88124809701cea81d15020c112606450020 [Z a1277,Z a1276,Z a1280]
private def a1282 := C 0x1c02a90a0681380ddcff02a7e123f3b079f81813110c021519074e0021 [Z a1270,Z a1269]
private def a1283 := C 0x508f82a1796390ddcfe02a7e123f3ac4bbe15020c11131806410022 [Z a1282,Z a1274,Z a1281]
private def a1284 := C 0x39750402b3600ddc8902a7dd23f0f94bbe15120211131706430022 [Z a1267]
private def a1285 := C 0x93f0401a0050de5f602a88b248ac24bbe1512020c111319074d0022 []
private def a1286 := C 0x295b0001e701840de6dd02a892248cd201cea81916120611172607550020 []
private def a1287 := C 0x6b2f0375020de99302a89c2492f917bbfff8019321181311018f01c0077a001b []
private def a1288 := C 0x25400001ac650de9c802a89f2493fb09b7e3d8018f1606111321018a01a6087f001c []
private def a1289 := C 0x3500601d20f0de89102a8942490a30395dec83516060c1318210189086d001e []
private def a1290 := C 0x601c60503fc030de8e102a89a2491f50395dec816060c11131821018a0867001e [Z a1287,Z a1288]
private def a1291 := C 0x72591b01e8010debc202a8c12499a25defffe001ae76591106162d018f01d10901a20017 []
private def a1292 := C 0x3621c0281010dead102a8a12496ed05cbb7887659110c06162d4f018a09018c0019 []
private def a1293 := C 0x2a02943b05d6030deacf02a8a12496df01f3f0805935110c06162d4f61090186001b [Z a1292,Z a1291]
private def a1294 := C 0xb460201d3010ded9202a8f6249dae0395dec87635180c06162d62018909018c0019 []
private def a1295 := C 0x2d03be019609a2050deacd02a8a12496d82fe9803518110c0616192d4f0978001d [Z a1293,Z a1294]
private def a1296 := C 0x25400201a3260de7bb02a892248ec201cea81916060c13182007530020 []
private def a1297 := C 0x49520501d9140deea402a9b724a0b501cea81d16060c132006470020 []
private def a1298 := C 0x1506e901a511f4270de7ba02a892248ebe79f81813110c06161907500021 [Z a1296,Z a1289,Z a1290,Z a1295]
private def a1299 := C 0x2801810302d2060de6b802a88f248be9408016120611131706450022 [Z a1286]
private def a1300 := C 0x16441101b6030defe002a9be24a49e0880801d170206202d0647001e []
private def a1301 := C 0x1e0195350389080defdb02a9be24a49079f813110602171d06400021 [Z a1300]
private def a1302 := C 0x75b0201ec0b0df18302a9f324a7ce2fe8be472102060c264c075b001c []
private def a1303 := C 0x6801c51a03f20d0df18102a9f324a7c405fd88211d02060c20260751001e [Z a1302]
private def a1304 := C 0x3416003b4a0df2e402aa8d24ac94088080808001992d0c1121620286077d0018 []
private def a1305 := C 0x9570401e83c0df4d902aabb24b19a33c9d08001a42d250206216201d10801810018 []
private def a1306 := C 0x223c00019c5e0df5c802aac324b3c879f8808001bf6235110c060201a501df0901940017 []
private def a1307 := C 0x1263000282750df6d902aafb24b6c265ba808001d162110c022d01a501d408018c0017 []
private def a1308 := C 0x762a1f70020df6ae02aadc24b5ce30a9bc9801a52d02060c356201cd087f0018 []
private def a1309 := C 0x3500001d8530df3c702aaa624ae8b0fffd0806235210c06252d01a1087c0019 []
private def a1310 := C 0x6d01a21d03b4030df49702aaa624afe30fffd0806235210602252d01a408780019 [Z a1305]
private def a1311 := C 0x53641902834b0df2e302aa8d24ac880fffd080623521110c062d019908780019 [Z a1304]
private def a1312 := C 0x302923805cd6d0df5b902aac324b3970fffd080623521110c06022d01a5097e0019 [Z a1306,Z a1308,Z a1307]
private def a1313 := C 0xa391c018a020df7f502ab9a24b9cb02959bde4f2d2502060c21350189097f001a []
private def a1314 := C 0x607cc01d913db1a0df0f402a9f324a7a12fea13110c060218063c0023 [Z a1303,Z a1311,Z a1309,Z a1310,Z a1312,Z a1313]
private def a1315 := C 0x1a01ce37049a190defa602a9bc24a3872fea131106021217063e0023 [Z a1301]
private def a1316 := C 0x70ae3321bf201950ddbd402a7dd23eff42fea13110c02121506400023 [Z a1284,Z a1283,Z a1285]
private def a1317 := C 0x1491c01b9010df8e702abce24bbe43ffffe4f35160005171b3e59097d001c []
private def a1318 := C 0x7f460501b93d0df9f602abee24bede05fd90801b18110c0521018d075c001d []
private def a1319 := C 0x487e0502cc3e0df9f502abee24bed603e3f8a021050c11181b7a075b001e [Z a1318]
private def a1320 := C 0x7e210056019f0dfbcb02abf824c3ae5defffe0018f3115051620357601e10901980019 []
private def a1321 := C 0x624f0501de020dfbb902abf324c2ef0cb18b807635201600051531018f090181001a [Z a1320]
private def a1322 := C 0x2618004a3e0dfcac02abf824c5a302f7c0806131150c0520357a0878001b []
private def a1323 := C 0x187610501ec010dfce902abf824c6c5019bb3b6352019000c15316a086d001c []
private def a1324 := C 0x101b20503e6040dfbb702abf324c2df019bb3b635201600050c1531610973001c [Z a1321,Z a1322]
private def a1325 := C 0x13d0001943e0dfefb02ac8124cc9a7ffdfe61310c0020386a0768001b []
private def a1326 := C 0x1e480001c7660dfdeb02abfd24c9924bbdf83820191600050c314f0973001c []
private def a1327 := C 0x1b6906028b010dfed002abfd24cba54bbdf838201600050c31610867001c [Z a1325]
private def a1328 := C 0x2540401d6020e809902ac9124cfa9208080401600050c15314c0865001c []
private def a1329 := C 0x202830605b101820dfdcf02abfd24c8bb208080310c0500161920380860001d [Z a1326,Z a1327]
private def a1330 := C 0x5501a1080390130e808802ac9124cf8020808031150c05001620400860001d [Z a1328]
private def a1331 := C 0x13360e0194020dffd202ac8324cdec2080803115001619203b075c001d []
private def a1332 := C 0x1139190199030e829802ac9d24d4ca02f7c080201600050c1d35407c0977001a []
private def a1333 := C 0x143d0001a9510e839902acbe24d7b22ad480a0018f0180401d00203801c008018a0017 []
private def a1334 := C 0x1f0192040387760e82f402acbe24d6c401ffffe03820000c1d354001800875001a [Z a1333]
private def a1335 := C 0x201872102ee1d0e81e102ac9924d3af01bde2de40351d0c05001620680976001b [Z a1332]
private def a1336 := C 0x204c1c01d10a0e868702acf424df8c02fec3f08001f401ae201916000c47028409019b0016 []
private def a1337 := C 0xa2e000180380e85d902acf424de8c02fec3f08001f401ae1916004701d101f608019d0016 []
private def a1338 := C 0x2b01b44303e4010e85d802ace324de8902fec3f08001d1470c0016192001ae01f40901980017 [Z a1337,Z a1336]
private def a1339 := C 0x1af02887805bd020e85d702ace324de823480808001ae20191600050c476801d10a01970018 [Z a1338]
private def a1340 := C 0x1a902d87807984c0e858d02ace324dcb517bbd1886847350c050016192001ae0a018e0019 [Z a1339]
private def a1341 := C 0x6d03bd01930998010e84e402acc824dbc701ffffe04f20191600050c3547680a0189001a [Z a1340]
private def a1342 := C 0x3c310001826d0e88a102addb24e4df01ffffe04f382019000c35476a090187001a []
private def a1343 := C 0x8370201980f0e89a602ade124e7c001ffffe0522019050c3547680879001a []
private def a1344 := C 0x62800722e0e8aeb02ae8d24ec83088080808001ec018f610516203801fa0801980015 []
private def a1345 := C 0x3b6206028a2f0e8aea02ae8d24ebfc01cfffe598018a382016000561018f01ec0901950016 [Z a1344]
private def a1346 := C 0x2e019019038d1c0e8ac902adfa24eb9602fec3e8610c050016203858018a0901800019 [Z a1345]
private def a1347 := C 0x4f3c1601af080e8bff02ae9324ef93088080808001c00c051619587c028d08018c0015 []
private def a1348 := C 0x22019531039a0c0e8bfb02ae9324eefc02fec3e8350c0500161920587c09780019 [Z a1347]
private def a1349 := C 0xa5b1301ee020e8df102aeda24f49c0cb18b80018a0c0019203801800192087e0017 []
private def a1350 := C 0x101ae2903cf0b0e8da702aec424f2d002fec3e8018058382019000c018a087b0018 [Z a1349]
private def a1351 := C 0x164c1501db060e89df02ade324e8e10197adba58382016050c355d0877001a []
private def a1352 := C 0x1e02902f05bc0d0e8da502aec424f2c90197adba58382019000c356a0875001a [Z a1350]
private def a1353 := C 0x2b3d0201a2040e8ff402aef724f9ac01ffffe06847350c0500162076097e0019 []
private def a1354 := C 0x301860402dc030e8fd302aef524f8d27ffdfe61201600050c354768097d001a [Z a1353]
private def a1355 := C 0x1805dd01900fb9070e89de02ade324e8da4bbdf8350c050016192038580974001b [Z a1351,Z a1346,Z a1348,Z a1352]
private def a1356 := C 0x3d560001d401930e91b102aefe24fd884bbdf847350c0500161920680976001b []
private def a1357 := C 0x19301df0b04b9010e8fd202aef324f8cf4bbdf847350c050016203861097a001b [Z a1354]
private def a1358 := C 0x23902019a060e84aa02acc624daa44bbdf847350c05001619384c0978001b []
private def a1359 := C 0xa04a101930b9e020e84e302acc824dbbe4bbdf847350c0500161920384f0a0186001b [Z a1341,Z a1342]
private def a1360 := C 0x24490201c7010e92c302aefe25808901ffffdff801d14f38160c1d6101de0801930018 []
private def a1361 := C 0x321b00574d0e93e702afb12583de0adfe0808001de621d16193801d1029a0801a20017 []
private def a1362 := C 0x72002581f0e949502afb12584ed0adfe0808001de1d0c16193801d102a50801980017 []
private def a1363 := C 0x1441e01c2180e939802af802581f401ffffdff801d1381916050c496201dd0901990018 []
private def a1364 := C 0x2b401cf4604d41e0e939202af802581dd01ffffe0381916050c1d354962090183001a [Z a1363,Z a1361,Z a1362]
private def a1365 := C 0x1e01890202f43b0e928902aefe24fee901ffffe04f3816050c1d354961090189001a [Z a1360]
private def a1366 := C 0x1ac480001b901f40e95a102afc62587dd01ffffe04f38190c1d35496a080183001a []
private def a1367 := C 0x274a0001c4710e96a402afc6258aad5fd1805c1916050c1d35680873001a []
private def a1368 := C 0x6d3f03019e160e97af02afc8258da501bde2de6849351d0c051676087a0019 []
private def a1369 := C 0x666a0502960a0e978b02afc6258cbe7ffdfe6116050c1d3549680879001a [Z a1368]
private def a1370 := C 0x19603f7480ae93c0e928802aefe24fee155a88249351d0c051619384f090182001b [Z a1365,Z a1364,Z a1366]
private def a1371 := C 0xb018b0002f001960e95ff02afc62589ca55a882351d0c051619385c0870001b [Z a1367]
private def a1372 := C 0x3101a00503a00b0e978a02afc6258cba55a88249351d0c051638610876001b [Z a1369]
private def a1373 := C 0x2c2b166f260e99ea02afd12594871fdffc848002a6764f3800050c354c01dd02a80b01cd0016 []
private def a1374 := C 0x273802019a160e99b102afcf2592e50ff080808001dd4c35050016384f76029a0a01b00017 []
private def a1375 := C 0x1704c02a2270e99e902afd12593ff0ff080808001dd4c350c050016384f7602a60b01ba0017 [Z a1373]
private def a1376 := C 0x113e38019b010e9ad902b09d2596a10ff080808001dd4c350c0500384f7602a80a01ae0017 []
private def a1377 := C 0x5123005b740e9bdf02b0d82598fd0b96e2838801e14c351d0516384f76029a0a01ba0017 []
private def a1378 := C 0x19513003901a80e9bab02b0d82597f50b96e2838801e14c351d05164f7602900901a80017 []
private def a1379 := C 0x1f018a0002e601a90e9baa02b0d82597ec01fdfbfe86764f3816050c1d354c01e10a01a50018 [Z a1378,Z a1377]
private def a1380 := C 0xd36000182430e9d8b02b0f3259cce0adfe0808001dd018a38160561018f01ce029f0901bb0014 []
private def a1381 := C 0x202a046e0b0e9ea602b181259fe01fdffbf29202a601da610500384f01c001ce01dd02a80b01ec0011 []
private def a1382 := C 0x6211055020e9eee02b18525a1aa1fdffbf29202a601da610016384f01c001ce01dd02ad0b01f20011 []
private def a1383 := C 0x2a01812202dd0c0e9ea502b181259fd819ad9bea8801dd01ce01c04f381600056101da02a60b01d90012 [Z a1381,Z a1382]
private def a1384 := C 0x1a922005d01cb0ea0a102b1cb25a58517f4a08080029401da611d0516384f01ce01e102a60b01e80011 []
private def a1385 := C 0x1855b0001f501e00ea08c02b1cb25a4c50adfe0808001e101ce4f3816051d6101da02940a01c90012 [Z a1384]
private def a1386 := C 0x29b01c650049f010e9e8b02b0fb259f863480808001da61050016384f01c001ce01dd0a01ba0013 [Z a1383]
private def a1387 := C 0x1e13a00019b029b0e9fd102b1cb25a3a53480808001da1d0516384f01c001ce01e00901b00013 []
private def a1388 := C 0x34f0001c9520ea19a02b1cb25a7b93480808001ce01c04f381600056101c701dd0a01b90014 []
private def a1389 := C 0x1019b06038a720e9cdc02b0f3259bc817bbfff8018f614c1d05001638018a01ae0a01a40017 [Z a1380]
private def a1390 := C 0x7d05ad01940e8a020e9cd102b0d8259ba702f7c080614c1d0c050016384f018a0a01920019 [Z a1389,Z a1386,Z a1387,Z a1385,Z a1388]
private def a1391 := C 0x1e0391018908ac230e99a402afcf2592a802f7c0804c351d0c050016384f760a018e0019 [Z a1374,Z a1375,Z a1376,Z a1379]
private def a1392 := C 0x1461901c1010ea3c602b28d25addb0ff080808001dd01ce01c0381916000501da02a50a01bf0012 []
private def a1393 := C 0x62c060180090ea39302b28525acc40ff080808001dd01ce38191600056201da02940a01b90012 []
private def a1394 := C 0x1851b004c01a00ea4de02b2c225b1800ff0808080029401da1d0516193801ce01e102a50a01ce0011 []
private def a1395 := C 0x5061030290010ea4cd02b2bf25b0c609b7cc90c201e101ce381916051d6201da02940a01c30012 [Z a1394]
private def a1396 := C 0x13300018b340ea5ca02b2c225b39c09b7cc90c201e101ce01c0381916056201da029d0a01cf0012 []
private def a1397 := C 0x5c01eb0704fa020ea4cc02b2bf25b0bf01cffff6a001da621d0516193801c001ce01e10a01be0013 [Z a1395,Z a1396]
private def a1398 := C 0x11480001c2590ea6ba02b2c625b5c309b7cc90c201e101ce381916056201c701dd02940a01cf0012 []
private def a1399 := C 0x5b03a7560983020ea39102b1f025acb83480808001ce01c038191600051d6201da0a01a70014 [Z a1393,Z a1392,Z a1397]
private def a1400 := C 0xb04bd5c0c8a060ea2f502b1ec25abef1ebddf80018f624c1d050016193801c00a019c0017 [Z a1399,Z a1398]
private def a1401 := C 0x105825c0db6410ea2ba02b1ec25aad802f7c080624c1d0c0500161938018a0a018c0019 [Z a1400]
private def a1402 := C 0x1e82d0374140ea8d102b2ce25bbbe0cfffeb08001eb4c351d0516197c029f0901a40015 []
private def a1403 := C 0x1a52e007101d30ea99302b2d125bce50cfffeb08001eb4c351d050016197c01ae02a60b01c00015 []
private def a1404 := C 0x141d004f310ea8b402b2ce25baef0cfffeb08001eb4c35050016197c01ae029d0a01b20015 []
private def a1405 := C 0x55490001cd019e0ea9c802b2d125bdea0880808080018f4c351d05161901ae02800901a00015 []
private def a1406 := C 0x19f01bb0303e9590ea88c02b2ce25b9fa039ce0808001ae7c191600051d354c01eb0a01a10016 [Z a1404,Z a1402,Z a1403]
private def a1407 := C 0x1b5b1701f3010eab8f02b2d525c1fd7ad4d0c801d17c4f191600051d01ce01da0a01ab0014 []
private def a1408 := C 0x69560501db0a0eac9502b2ee25c4dd2fe8c08001ce351d050016194f7c01da0a01a20015 []
private def a1409 := C 0x4702811e0594040eab8c02b2d525c1f31ffffc804c351d050016194f7c01c70a019a0017 [Z a1407,Z a1408]
private def a1410 := C 0xf350401921a0eaacc02b2d125c0c61ffffc80018f4c1d0016194f7c01be0901980017 []
private def a1411 := C 0x370594250dcb5c0ea88902b2ce25b9e202f7c0804c351d0c050016194f7c0a018a0019 [Z a1406,Z a1405,Z a1410,Z a1409]
private def a1412 := C 0x5c4b0201ca480ea7be02b2cc25b89802f7c080684c351d0c05194f7a09018e0019 []
private def a1413 := C 0xc5a0201dd070eaeb102b38525cac617bbd188018a4c1d0c001938018001ae0901920017 []
private def a1414 := C 0x15630201f8010eaf9602b38725ccca5defffe001ce018e350019384f018f01dd0901aa0015 []
private def a1415 := C 0x2e701c10503ef050eaf9202b38725ccb507ffffe0018e4c351d0019384f018f0901960017 [Z a1414]
private def a1416 := C 0x2a603890707e62d0eae8b02b38525c9d902f7c0804c351d0c0019384f01800901880019 [Z a1413,Z a1415]
private def a1417 := C 0x29f03d21909b10b0eadc902b2f325c89f01bde2de4f3819000c1d354c6a090187001a [Z a1416]
private def a1418 := C 0x24470201c0190e98dc02afcd2590df01bde2de4f3816050c1d354c5d090189001a []
private def a1419 := C 0x4905bb600ed6790ea28202b1ec25a9ba01bde2de38191600050c1d354c620a0187001a [Z a1401]
private def a1420 := C 0x7908df029d179b240e99a302afcf25929f01bde2de4f381600050c1d354c610a018d001a [Z a1391,Z a1390]
private def a1421 := C 0x18b30007b01bb0eb1ff02b38c25d3d901bde2de5219050c1d354c680879001a []
private def a1422 := C 0x394e0001c801870eb2b302b38c25d4dd5fd1805d16050c1d354c680879001a []
private def a1423 := C 0x23b0001923d0eb3bd02b3a625d7cd1ebddf80018f6a61354c6801c30701930016 []
private def a1424 := C 0x2f531301de100eb4bd02b3ae25da8c2fe8c0800180000c1d35687601ce0801870016 []
private def a1425 := C 0x5520001d1570eb6cc02b3d425dfeb2fe8c08001c06a61001d7c018f01ce08019b0014 []
private def a1426 := C 0x573c0001ad01930eb69002b3d425debe2fe8c08001c06a61001d4c7c01c70801970014 []
private def a1427 := C 0x13406018a020eb7a102b3d425e1c31ebddf80018f7c4c1d0061018a01c40801960015 []
private def a1428 := C 0x5029c1305f30b0eb5d802b3cf25dda301ffffe06a61000c1d354c7c087f0018 [Z a1426,Z a1425,Z a1427]
private def a1429 := C 0xb019d2103a3120eb4bb02b3ae25da8001ffffe06a000c1d354c6876087f0018 [Z a1424]
private def a1430 := C 0x3636020193360eb8c802b48025e4f93480808001c016054c6876018f01c308019b0014 []
private def a1431 := C 0xb01920e0387390eb8c502b48025e4ee02f7c08076684c0c0500166c018a09018a0017 [Z a1430]
private def a1432 := C 0x443c02019a040ebaa002b49225e9af0297b9be7a684c1d0c0576018a0801880017 []
private def a1433 := C 0x6704dd5c0cae030eb3ba02b3a425d7bc0196fbee684c351d0c00616a087e0019 [Z a1423,Z a1429,Z a1428]
private def a1434 := C 0x401de1004cf670eb89702b48025e3ea0196fbee684c350c050016616c0901840019 [Z a1431]
private def a1435 := C 0x33780402b6040eb9f502b49025e8b90196fbee684c351d0c05001676097e0019 [Z a1432]
private def a1436 := C 0x1a4f0601d4090ebb9702b49425ebd602f7c080764c350c00386c01800801840017 []
private def a1437 := C 0x1101a80e03ae0c0ebb9402b49425ebcd018bdce06138000c1d354c6a087b001a [Z a1436]
private def a1438 := C 0x44450001b801890ebce702b4be25eff10ffffdf8018a7c4c00196c0180018f0801920015 []
private def a1439 := C 0x1e818f703bf42801a0e98db02afcd2590d655a8824c351d0c05001619384f0a0186001b [Z a1418,Z a1420,Z a1419,Z a1412,Z a1411,Z a1417]
private def a1440 := C 0x301a11c03ac010ebccc02b4a225efa055a8824c351d0c05001619680976001b [Z a1438]
private def a1441 := C 0x1886000028401e80eb1d202b38c25d2d655a8824c351d0c051938520876001b [Z a1421]
private def a1442 := C 0x201860002d801880eb2b202b38c25d4da55a8824c351d0c0516385d0876001b [Z a1422]
private def a1443 := C 0x305d0201ed150ebf8802b4c125f5f301bde2de522019050c1d354f68090187001a []
private def a1444 := C 0x55570001e001ac0ebdf102b4c125f2de01bde2de523820050c1d354f6109018b001a []
private def a1445 := C 0x71590501e8040ec09102b4c325f8d301bde2de62351d0c20385d6a0801860019 []
private def a1446 := C 0x29450001ad6e0ec0ed02b4c825fac15fd1805d2016050c1d354f68090187001a []
private def a1447 := C 0x1480001c7490ec28f02b4d225fe8401b2eca6a06a62351d0c20616801e10901a40017 []
private def a1448 := C 0x2927026e250ec39102b4da268180088080808001dd76620c051620018a02810901a40015 []
private def a1449 := C 0x1962a036f290ec3b802b4dc2681ee088080808001dd620c00162068018a02830901a00015 []
private def a1450 := C 0x7422005601960ec3e202b4df2682dd088080808001dd76620c050068018a02890901a20015 []
private def a1451 := C 0x6e3602018f310ec4c702b4df2684f207ffffd08001e1621d0c162068018a02830901aa0015 []
private def a1452 := C 0x31018c0202f74a0ec4ae02b4df26849f01f5a9a2e0018a682016050c1d627601e10a01a90016 [Z a1451]
private def a1453 := C 0x4a01b50503f03d0ec2f902b4da2680af01f5a9a2e0018a68201600050c627601dd0a019f0016 [Z a1448,Z a1449,Z a1450]
private def a1454 := C 0x523a00018f018c0ec78002b4e6268bb805fd88808001da6816051d627601b802840901b10012 []
private def a1455 := C 0x4401800002cd01c40ec6c802b4e6268a9b0195e4f29201d101b876621d05166801da0901ae0013 [Z a1454]
private def a1456 := C 0x201d40004aa01d60ec6b602b4e62689df1ffffc8001b87662351d05166801c70901a40015 [Z a1455]
private def a1457 := C 0x1e43e0501ad010ec5ea02b4e126888b1ffffc80018f682016051d627601a909019d0016 []
private def a1458 := C 0x1002ed0707bd020ec5e902b4e1268883038ca2e07662351d0500162068018f0a019a0017 [Z a1457,Z a1456]
private def a1459 := C 0x23c2d01bc010ec8e602b4ea268ff20880808080018561000c35627c02890801910016 []
private def a1460 := C 0x25610001ef01860ec9f902b5db269388038ca2e07c62351d0500162061018f0a019a0017 []
private def a1461 := C 0x101910c03a0140ec1c702b4c825fcad02f7c080686120000c1d35626a09018d0018 [Z a1447]
private def a1462 := C 0x2401f7730598020ec8e402b4e8268fe102f7c08061201600050c1d35627c0a018d0018 [Z a1459,Z a1460]
private def a1463 := C 0xe05e1100fa6020ec2f702b4d826809e02f7c08068201600050c1d3562760a018d0018 [Z a1453,Z a1452,Z a1458]
private def a1464 := C 0x10420801bb130eccc302b5e92699ed01aad0818001c7621d0020386101c001d70901a80013 []
private def a1465 := C 0x4436901b2100ecd8502b5f1269ba801aad081800180621d0020386101c001da0901a40013 []
private def a1466 := C 0x201db018104cc150eccc102b5e92699e12ad480a0018f0180621d0020386101c00901a00015 [Z a1464,Z a1465]
private def a1467 := C 0x502af018b06ac010ecc8402b5e72698b807d5a598018a613820001d620180018f09019d0016 [Z a1466]
private def a1468 := C 0x8440201a9260ecb9e02b5e12696b401ffffe06a3820000c1d35627609018b0018 []
private def a1469 := C 0x2c4c1d01d3300eced802b6f8269fb901bde2de62350c0500162038616c0a01900019 []
private def a1470 := C 0x3003d3019909d2020ecb8502b5df2695e701bde2de62351d0c002038616a09018a0019 [Z a1468,Z a1467]
private def a1471 := C 0x209bf019719c2150ec1c602b4c825fca501bde2de62351d0c0500162061680a018c0019 [Z a1461,Z a1463,Z a1462]
private def a1472 := C 0x343c2601ad020ecfce02b79526a28206bfff986c684f0c0020616a018a0901980017 []
private def a1473 := C 0x125f0001ef710ed18e02b7e626a69a01b2eca6a001d16a200c1d7601ae01f108019f0014 []
private def a1474 := C 0xb01a32903b40a0ed0d102b7bd26a4e415aa80a07c6a20000c1d357601ae0901930016 [Z a1473]
private def a1475 := C 0x1b510201d8140ed2a702b7ea26a99607ffffe0018a6a20001d4f6876018f09019f0016 []
private def a1476 := C 0x2b5e0001ef01890ed4f402b8b826b09805fd8880800284018e4f1d0c206102930801a00011 []
private def a1477 := C 0x34572901e1210ed3e802b88a26ada601ffffdff801d161200c1d4f7c018e01e10901af0014 []
private def a1478 := C 0xc4c1c01d1030ed39002b7ec26abb401ffffdff801d16120000c4f7c018e01dd0901a50014 []
private def a1479 := C 0xa02e44c07a7040ed38f02b7ec26abad34808080018e7c4f1d0c00206101d10901980015 [Z a1478,Z a1477,Z a1476]
private def a1480 := C 0x133d00019e500ed6e502b8d326b5953480808001806120001d354f7c01da09019f0014 []
private def a1481 := C 0x22c047a1e0ed69302b8ba26b3b13480808001c701806120001d4f7c01d10901a70014 []
private def a1482 := C 0x6c5e1801e9040ed7b102b8d326b6d42fe8c080018f7c4f1d002061018001d10901a40015 []
private def a1483 := C 0x4019f1903aa1f0ed69202b8ba26b3aa2fe8c0807c4f351d002061018001c709019e0015 [Z a1481,Z a1480]
private def a1484 := C 0x34c0001c24f0ed8ac02b8eb26b98915aa80a001ae018a6a611d7c018f01b80801ab0014 []
private def a1485 := C 0x5705977f0dd0060ed38d02b7ec26ab9e02f7c0807c4f351d0c002061018009018e0017 [Z a1479,Z a1483,Z a1482]
private def a1486 := C 0x9550601d6050ed9ac02b8f526bbc501ffffe06120000c1d354f68018009018d0018 []
private def a1487 := C 0x702c52f06da140ed0c702b7bd26a4c101ffffe06a20000c1d354f687609018d0018 [Z a1474,Z a1475]
private def a1488 := C 0x147a2802c6030ecfcd02b79526a1fb01ffffe06a6120000c354f686c0901930018 [Z a1472]
private def a1489 := C 0x205d0e01ec050eda8502b8fb26bda601ffffe06c201600050c354f68760a01930018 []
private def a1490 := C 0x5e560201d2360edb8b02b98b26bff601bde2de684f351d0c05001620760a018c0019 []
private def a1491 := C 0x60ab801e61bab040ecfcc02b79526a1f601bde2de684f351d0c0020616a09018c0019 [Z a1488,Z a1487,Z a1485,Z a1484,Z a1486]
private def a1492 := C 0x6600001f2660edcd102b99d26c3f207d5a59801806c382000354f76018f09019f0016 []
private def a1493 := C 0x201ab1003c3350edc8a02b98d26c2a902f7c080764f350c0020386c01800901920017 [Z a1492]
private def a1494 := C 0x380cbc01f820b1050ecfcb02b79526a1ef018bdce061201600050c1d354f680a018b001a [Z a1491,Z a1489,Z a1490]
private def a1495 := C 0xb01f81604fa380edc8702b98d26c2a0018bdce0613820000c1d354f6a090189001a [Z a1493]
private def a1496 := C 0x1ac2d1e70010edfba02b9d326cb9117bbfef39801dd018e7c0c0019206201d102a60a01be0013 []
private def a1497 := C 0x19d590901e24d0ee0c602b9f126ce8307ffffd0800284018e1d0c192062029308019a0011 []
private def a1498 := C 0x7701ba0903db01880ee08b02b9f126cce301cffff6a001d16220190c1d018e01f10801950014 [Z a1497]
private def a1499 := C 0x7302b85106a8030edf9102b9a926ca9f34808080018e7c1d0c0019206201d10901920015 [Z a1496,Z a1498]
private def a1500 := C 0x19d4e0001c001eb0ee3c002ba8526d5db01aad0818001da351d192062018001f108019c0013 []
private def a1501 := C 0x24c0201ca2b0ee2ca02ba8026d3a43480808001c7622019001d357c01d709019d0014 []
private def a1502 := C 0x2b3d0601a82f0ee28d02b9fa26d1fc3480808001c70180622019001d7c01d10901a10014 []
private def a1503 := C 0x2e410001a96f0ee4bc02ba8526d88a5defffe001d1622019001d7c018f01d70901a30014 []
private def a1504 := C 0x7002af0b068f300ee28c02b9fa26d1f72fe8c0807c351d00192062018001c70901980015 [Z a1502,Z a1501,Z a1500]
private def a1505 := C 0x303b00019a6b0ee1d102b9fa26d0dd2fe8c080018f7c351d1962018001b808019c0015 []
private def a1506 := C 0x3a03e30d09dc6c0ee1d002b9fa26d0d60cb18b800180622019001d357c018f0901950016 [Z a1505,Z a1504,Z a1503]
private def a1507 := C 0x255d0201f02e0ede9202b9a726c7cd01ffffe06a622019000c35686c09018d0018 []
private def a1508 := C 0x506f95e11f6250edeef02b9a926c9bd01ffffe06a622019000c1d357c0901870018 [Z a1499,Z a1506]
private def a1509 := C 0x1b089c78159a2f0ede9102b9a726c7c901bde2de68351d0c001920626a0901860019 [Z a1507,Z a1508]
private def a1510 := C 0x8580001e9600ee7a502baa626df8e07ffffe0018a7c4f0019206c0180018f0901a00015 []
private def a1511 := C 0x7201c70e03f801880ee6fd02baa626dea355a8824f351d0c0500161920680a0184001b [Z a1510]
private def a1512 := C 0x2d01f802058f01ad0ebdf002b4c125f2d755a8824f351d0c0519203852090184001b [Z a1444,Z a1443]
private def a1513 := C 0x18808ee7f16e4310ede8f02b9a726c7bf55a882351d0c050016192038620a0182001b [Z a1509]
private def a1514 := C 0x1701dc0504b12d0ebfe802b4c325f7e655a8824f351d0c051620385d090184001b [Z a1445,Z a1446]
private def a1515 := C 0x3d0de302bc24cc010e84a402acc224da904bbdf83820191600050c35470973001c [Z a1358,Z a1359,Z a1343,Z a1355,Z a1357,Z a1356]
private def a1516 := C 0x27490001af700ee8c602bab426e29f4bbdf8382019050c1d35520871001c []
private def a1517 := C 0x702ad705f66fcf010ebdef02b4be25f2d04bbdf83820191600050c1d354f0a0181001c [Z a1512,Z a1514,Z a1471,Z a1470,Z a1469,Z a1494,Z a1495,Z a1513,Z a1511]
private def a1518 := C 0x1259504f36281010e98da02afcb2590cf4bbdf838191600050c1d354c0973001c [Z a1439,Z a1441,Z a1442,Z a1433,Z a1434,Z a1435,Z a1437,Z a1440]
private def a1519 := C 0x102c42906eb1e0e81e002ac9924d3a54bbdf838201600050c1d35400973001c [Z a1335,Z a1334]
private def a1520 := C 0x1b13609018e080eea9b02babc26e6ca2fe8be473515001619203b4f090182001b []
private def a1521 := C 0x19f7c0902cb3c0ee9e702babc26e5bc22f7983b20191600153547086f001c [Z a1520]
private def a1522 := C 0x25540001d5790eeb8902bac526e8e522f7983b191600151d354c086f001c []
private def a1523 := C 0x3c33080195020ee9b402bab426e4a722f7983b201600151d3540086f001c []
private def a1524 := C 0x1db3600018a02910eecaa02bae026ec8531c4aa494016050c1535580875001a []
private def a1525 := C 0x155b0001e3700eedcb02bae026efa702f7c08001804e47150c004c018a0801800017 []
private def a1526 := C 0x725f0001f701d10eecea02bae026edaa018bdce04e35150c0500164c58097a0019 []
private def a1527 := C 0x773e0001a501b50eeee002bafe26f2ac17bbfff8018f3515050016404c5801ae0a019e0017 []
private def a1528 := C 0x53530001d701a60ef0ad02bb8126f6d05fd0f9e001d101ae4016050c019201ce01e30901af0014 []
private def a1529 := C 0x15350001904a0eefcb02bafe26f4c51ffffc8001ae4c4016000c15019201be0901950016 []
private def a1530 := C 0x4501ce0304a1550eefc002bafe26f4a507ffffe04c401600050c15354f01920a018f0018 [Z a1529,Z a1528]
private def a1531 := C 0x1ff460001b602c50ef28602bb8626fb823daab08001c04c400015474f018001c70901a50014 []
private def a1532 := C 0x1c601a30003a002e90ef1e202bb8626fa9f07ffffe0018a4c400015474f0180018f09019f0016 [Z a1531]
private def a1533 := C 0x7b01fd00058602f80ef1d302bb8626f9f4018bdce04f4735150c00404c6a09018c0019 [Z a1532]
private def a1534 := C 0x3d02db06079b0d0eeebb02bafb26f1bd018bdce04f35150c050016404c580a018c0019 [Z a1527,Z a1530]
private def a1535 := C 0x14620001f8760ef3d502bb8626ff8545eeae5235150c05404c58087c0019 []
private def a1536 := C 0x77059a260dca010eeeba02bae026f1b82fe8be4c401600050c1535474f0a018b001a [Z a1534,Z a1533]
private def a1537 := C 0x2372d0190020ef5ee02bbb12784ff0ff0808080028401c74f15050016204e019202a60b01c60013 []
private def a1538 := C 0x2f743d02b9060ef5c002bba92783f8088080808001924e20160005154f01c702840a01a70014 [Z a1537]
private def a1539 := C 0x433b18019d120ef6ea02bbec2787c0088080808001ec4f351505004e01da02890901a40013 []
private def a1540 := C 0x5c01a42a03ae060ef6e402bbea2787a55fd0f9e04f3515050016204e019201da0a019c0015 [Z a1539]
private def a1541 := C 0x8431701aa010ef4fb02bb922782bd3daab08001924e201600154f018f01be0901990016 []
private def a1542 := C 0x4a02dc6b0799080ef5be02bba92783e73daab08001924e2016000515354f01c70a019b0016 [Z a1538,Z a1540]
private def a1543 := C 0x1a03ec01a00a8a020ef4fa02bb922782b309aea8a0018f4f3515050016204e01920a01980017 [Z a1541,Z a1542]
private def a1544 := C 0x6004a401a40b9b030ef4f902bb922782ac06bfff98584e2016000515354f018f0a01950018 [Z a1543]
private def a1545 := C 0x2d33000189600ef99d02bcb6278dc706bfff984e201600050c15354f01920a018b0018 []
private def a1546 := C 0x1c5d0001ec790ef9ff02bcbc278fc602f7c08001804f47150c00204e018a09018e0017 []
private def a1547 := C 0x29058901ac0da90f0ef4cb02bb8a2781af018bdce04f35150c050016204e580a01880019 [Z a1544,Z a1545]
private def a1548 := C 0x2106b401b810da010ef4ca02bb862781aa2fe8be4e201600050c1535474f0a0187001a [Z a1547,Z a1546]
private def a1549 := C 0x1b719004d01d00efcbc02bce82795f407ffffd08058150c204062018001fa0801920015 []
private def a1550 := C 0x48490001c001910efcfb02bce82797af1ffffc80018f5835154062018001b808019e0015 []
private def a1551 := C 0x43a0001983e0efdce02bce827998a1ffffc800192150c204062018001a90801900015 []
private def a1552 := C 0x1a5562001fd010efc9102bcc82794f303ead3800180624020000c1558018a09018f0016 [Z a1549]
private def a1553 := C 0x292300604c0efefd02bcee279ccf3daab0800192018a62402000156a01c70901a10014 []
private def a1554 := C 0xd01840202da450efeb802bcec279b9903ead380018a6240200015586a018f09019b0016 [Z a1553]
private def a1555 := C 0x1703c02e09b6030efc8f02bcc82794e801ffffe0624020000c1535586a0901890018 [Z a1552,Z a1550,Z a1551,Z a1554]
private def a1556 := C 0x5640001f6690efba902bcc82792eb3ffffe4f4020050c15354752090189001a []
private def a1557 := C 0x1d36603028b070eec8202badd26eb9622f7984735150c051640490874001b [Z a1524]
private def a1558 := C 0x207e126148601d30eece802bae026eda122f7984735150c050016404c0978001b [Z a1526,Z a1525,Z a1536,Z a1535]
private def a1559 := C 0x188520001d301da0efffe02bd85279f8d5fd1804f351d150c05164e5c0901840019 []
private def a1560 := C 0x3c01a000039901dc0efffc02bd85279f8631c4aa49351d150c05164e0870001b [Z a1559]
private def a1561 := C 0x334b0401c4060f82ac02bda027a59a02f7c0804c351d150c004e62018009018a0017 []
private def a1562 := C 0x190520001da01e20f83fc02bda927a9ad1ebddf80018f01804e00154c4f6c01c00901a50014 []
private def a1563 := C 0x5e01a10003a801ff0f83df02bda927a8da03ead38001804e000c154c4f6c018a0901950016 [Z a1562]
private def a1564 := C 0x28201b20903bf080f82aa02bda027a591018bdce04c351d150c0500164e620a01880019 [Z a1561]
private def a1565 := C 0x1028100059602820f83dc02bda927a8d0018bdce04f4c351d150c004e6a0901880019 [Z a1563]
private def a1566 := C 0x104943d0ad4010f81d702bd8527a3b122f7984c351d150c0500164e0974001b [Z a1564,Z a1565]
private def a1567 := C 0x1dd13fa02c033f2010eec8102bac526eb9120808040201600050c1535470973001c [Z a1557,Z a1558,Z a1548,Z a1556,Z a1555]
private def a1568 := C 0x204dc5b0c87020f81d602bd8527a3ae208080401600050c151d354c0973001c [Z a1566]
private def a1569 := C 0x4d3800019601850f86d702be9a27b09002fec3e8625c16050c1535587609018d0016 []
private def a1570 := C 0x7532030182050f87d702be9a27b2ec02fec3e8615835150c4f5c018e08018e0015 []
private def a1571 := C 0x3a018f0302f3270f87b502be9a27b28f7ffdfe615835150c4f5c6a08018c0017 [Z a1570]
private def a1572 := C 0x4964c0001c404e20f88ff02beaf27b69d02fec3e8018062583515195c018f0801940015 []
private def a1573 := C 0x48f018a1202e7360f88c802be9d27b58a55a8825c1916050c153558620901850018 [Z a1572]
private def a1574 := C 0x3ab600001fc048b0f89d602beaf27b7f93ffffe584935150c05164f6109018a0019 []
private def a1575 := C 0x2f90496150aec018a0f86d202be9a27afff31c4aa4935150c051619474f090182001b [Z a1569,Z a1571,Z a1573,Z a1574]
private def a1576 := C 0x2925b0001e802ed0f8af402beaf27bb8e02fec3e86258050c154c5261018a0901970016 []
private def a1577 := C 0x1c301ab0003ae02ee0f8af302beaf27bb8901ffffe061524c35150c0558620901920017 [Z a1576]
private def a1578 := C 0x7401fb00058202ef0f8af202beaf27bb8545eeae584f050c15354c52610901910018 [Z a1577]
private def a1579 := C 0x724f0801d6040f8ddd02beaf27c2a25fd0f9e001c0018e000c156276019201ce0901a50010 []
private def a1580 := C 0x6e2608620c0f8f9202beb727c68f5fd0f9e001ce019276621500018f01c001d70901b6000f []
private def a1581 := C 0x25700802970d0f8f9102beb727c68a5defffe001c0018f018000156276019201ce0901b10010 [Z a1580]
private def a1582 := C 0x4b5d0a01f0080f909e02bebf27c8e62ad480a00192018a76624c1500018001c70901aa0011 []
private def a1583 := C 0x3b02aa1206803d0f8ee102beb727c4fc03ead380018a7662584c15000180018f0901a40013 [Z a1581,Z a1582]
private def a1584 := C 0x3603d11a09ba220f8dbf02beaf27c1cd02fec3e80180000c154c586276018a0901970014 [Z a1579,Z a1583]
private def a1585 := C 0xc049b1e0aeb360f8dab02beaf27c1993fff804f191600050c15354c580a0187001a [Z a1584]
private def a1586 := C 0x367de0e9b0291a2290e81d502ac9924d2fe208080351d0c050016192038096e001d [Z a1519,Z a1515,Z a1370,Z a1371,Z a1372,Z a1518,Z a1517,Z a1516]
private def a1587 := C 0xb0b944f1ccf018c0f86d002be9a27aff920808035150c050016192047096e001d [Z a1575,Z a1578,Z a1585]
private def a1588 := C 0x18c1ad003d544eb020eec8002bac526eb8e208080351d150c0500162040096e001d [Z a1567,Z a1560,Z a1568]
private def a1589 := C 0xe1f00572d0f928802beef27cdb04bbdf840381d00163b4c0768001b []
private def a1590 := C 0xc30007f3c0f93cb02bef427d1c73ffffe4f3b2019160038580877001a []
private def a1591 := C 0x4b470001c201920f92f502bef427cfd42fe8be47380016193b4c0768001b []
private def a1592 := C 0x1db5e0301fa4b0f93bc02bef427d1962fe8be4738001619203b4f0876001b [Z a1590]
private def a1593 := C 0x355f0001ed01940f94e102bef727d4bb22f7983b1916001d384c0763001c []
private def a1594 := C 0x1ab65070296080f91f702beed27ccfd22f7983b2016001d38400763001c [Z a1589]
private def a1595 := C 0x1be01db0304c201ab0f92dc02bef427cf9322f7983b2019160038470763001c [Z a1591,Z a1592]
private def a1596 := C 0x533b04019e0b0f969902befb27d88d4bbdf84f380c0516404958087c0019 []
private def a1597 := C 0x2b640402840c0f969802befb27d88931c4aa494016050c38474f087b001a [Z a1596]
private def a1598 := C 0x2a73f0001aa02e60f97bf02bf8227dbb7018bdce0584c1600050c4e6808710018 []
private def a1599 := C 0x1e101860002e402e70f97be02bf8227dbb44bbdf84e380c0500164c58086e0019 [Z a1598]
private def a1600 := C 0x55b0001f6600f99c502bf8227e0f5018bdce0584c40000c384f6a0801810018 []
private def a1601 := C 0x201a80003c501aa0f98fb02bf8227dfac4bbdf84f380c050016404c580901800019 [Z a1600]
private def a1602 := C 0x1aa2a007501d40f98d102bf8227deb74bbdf84f47380c05404c520801820019 []
private def a1603 := C 0x1c029e0605fb01d50f98d002bf8227deb32fe8be4c401600050c38474f097f001a [Z a1602,Z a1601]
private def a1604 := C 0x4520201cd170f9bc802bfa327e699018bdce0584e20000c384f6a087d0018 []
private def a1605 := C 0x27b1b02bc010f9ba102bf8a27e5ae4bbdf84f380c050016204e58097c0019 [Z a1604]
private def a1606 := C 0x503500018c01850f9d8602bfb027e9f1038ca2e0624020000c587c018e0801830014 []
private def a1607 := C 0x18901941202fa018b0f9d8002bfb027e9de3ffffe4f40201600050c3858097b001a [Z a1606]
private def a1608 := C 0x1a801d526049a140f9b8e02bf8a27e4fb22f79847380c050016204e0868001b [Z a1605]
private def a1609 := C 0x1403f30b0aa50c0f979b02beff27dad622f79847380c050016404c086c001b [Z a1599,Z a1603]
private def a1610 := C 0xc01a60403ac2f0f95f502befb27d7aa22f79847380c051640490768001b [Z a1597]
private def a1611 := C 0x275a0001df01810f9e9c02bfc227ece931c4aa49381d0c05164e0764001b []
private def a1612 := C 0x2d4f2501c1360f9fbe02bfc627effa55a8824c381d0c0500164e62097c0019 []
private def a1613 := C 0x101ab3f03ab010f9f9c02bfc227efa42080804c381d0c0500164e0868001b [Z a1612]
private def a1614 := C 0x201800002bb01820f9e9b02bfc227ece62080804016050c1d38490763001c [Z a1611]
private def a1615 := C 0x7a31007c01ab0fa1b702c09227f4eb55a88261580c05164f5c680801820017 []
private def a1616 := C 0x66760002ab01dc0fa18602c09227f3ea3ffffe58380c0516194f5c08780019 [Z a1615]
private def a1617 := C 0x1a630201f90f0fa2d302c09227f7e63ffffe524c380c05194f58087e0019 []
private def a1618 := C 0x1201cd0003fb01df0fa18302c09227f3e1208080471916050c38490763001c [Z a1616]
private def a1619 := C 0x203fd0a0aac090f91f602beed27ccf6208080381d001619203b075e001d [Z a1594,Z a1595,Z a1593]
private def a1620 := C 0x1e00b8f019b1cbc020f95f302bef727d7a2208080381d0c05001620400862001d [Z a1610,Z a1609,Z a1608,Z a1607,Z a1614,Z a1613]
private def a1621 := C 0x1a26b150281610fa49c02c0ed27fbce17f4a020191600151d3b0759001e []
private def a1622 := C 0x2a06ce2611a2350dfb8602abf324c1d517f4a020191600050c1531085b001e [Z a1324,Z a1323,Z a1329,Z a1331,Z a1330]
private def a1623 := C 0xa0190a112d402f9f82a0e81d402ac9924d2f717f4a020191600050c151d350969001e [Z a1586,Z a1523,Z a1521,Z a1522,Z a1588,Z a1587]
private def a1624 := C 0x6112a702802edf0a0f91f502beed27ccef17f4a020191600050c1d38085d001e [Z a1619,Z a1620,Z a1618,Z a1617]
private def a1625 := C 0x31491301b6380fa5f102c18227fffd02f7c0807e35211605153e018f087f001a []
private def a1626 := C 0x553000018501850fa5a402c18227fe9f02f7c0803e31150c0521357a0876001b []
private def a1627 := C 0x181474101be040fa6ed02c1b32882b91ffffc806215110c0521355201c809018a0019 []
private def a1628 := C 0x124f0001d2610fa7d402c1f42884c201ffffe03521050c1115314f64090181001a []
private def a1629 := C 0x130040191070faaa202c288288bbf2ad480a0018f01893115002162018001c00901a00015 []
private def a1630 := C 0x7250471070fa9fd02c284288ace2ad480a0018f0189311500620180018a01bf0901a80015 []
private def a1631 := C 0xd5a0401e7010fa99d02c2802888d20cffd980018a6221000c15310189018e0901910016 []
private def a1632 := C 0x201e9180581010fa99c02c1fe2888ce02f7c080018931150c0021620180018a0901900017 [Z a1631,Z a1630,Z a1629]
private def a1633 := C 0x94c1501bb430fabbc02c2a0288ed402f7c08001806221000c111531018a0901850018 []
private def a1634 := C 0xc4e0201cb210fa8b902c1f82886cb01ffffe06a15110c2135627e0801800019 []
private def a1635 := C 0x1903eb3f0a89230fa8b702c1f82886c255a8823115110c0500162135620a7e001b [Z a1634,Z a1632,Z a1633]
private def a1636 := C 0x101c713048e01860fa5a302c18227fe9722f79835211600050c15313e0971001c [Z a1626,Z a1625]
private def a1637 := C 0xc500201c91d0faccb02c2bb2891b955a8823e310c05001621680868001b []
private def a1638 := C 0x5d37150191010fada602c2bd28939e4bbdf8523821050c1131620875001a []
private def a1639 := C 0x1c550601df180faea202c2d22895e201f3f0807c31110c002162018008780017 []
private def a1640 := C 0x601f63704fb030fada402c2bd28939822f79838211600050c11314f0971001c [Z a1638,Z a1639]
private def a1641 := C 0x6079301b512e701870fa5a202c18227fe920f9f803115110c0500162135096a001d [Z a1636,Z a1627,Z a1628,Z a1635]
private def a1642 := C 0x763a0501a20d0fb0ca02c3e5289c9107ffffd080018a3816001d3b6201bf01fe0901a30016 []
private def a1643 := C 0x7d520501e13c0fb1be02c3ea289ec807ffffd080382116001d3b6201c001fe09019b0016 []
private def a1644 := C 0x3501a50503b8470fb1b302c3ea289ea603ffffbde001c0623b1d0016213801f009019a0017 [Z a1643]
private def a1645 := C 0x4801810502e2260fb0b102c3e5289bbb2fe8c080018a381600111d3b6201bf0901910018 [Z a1642]
private def a1646 := C 0x202fa0a07f7460fb09102c3e5289ae006bfff98623b1d1100162138018a0901860019 [Z a1645,Z a1644]
private def a1647 := C 0x13536901e1020fb3c802c4a428a49f0f9f80808001d13b110016214f7c029d09019e0017 []
private def a1648 := C 0x1901980180039d080fb3c202c4a428a3fd79f880807c4f211600111d3b01d109018d0018 [Z a1647]
private def a1649 := C 0x834190195150fb38e02c48b28a2e879f880807c4f16001d353b01cd0801850018 []
private def a1650 := C 0xc029901a10680010fb38d02c48928a2de01ffffe03b351d110016214f7c0901840019 [Z a1649,Z a1648]
private def a1651 := C 0x103bc5b09b3010fafd002c3942899a601f3f08038211600111d353b62090181001a [Z a1646]
private def a1652 := C 0x1a706b702b111ab020fafcf02c39428999f5fd1803b351d11001621384f090180001b [Z a1651,Z a1650]
private def a1653 := C 0x4e580001db01a60fb7b402c5e528ae930197adba683e350c0021476a087c0019 []
private def a1654 := C 0x1a7472001bf410fb6ec02c5c528acd0018bdce038211600050c353e580979001a []
private def a1655 := C 0x413d00019b7e0fb6af02c5c528abb5018bdce0473821050c353e52087b001a []
private def a1656 := C 0x1f550001e0740fbaab02c68428b5e002b6e79cc801e201d1620c162101d601f40801a60013 []
private def a1657 := C 0x1884a1c01ba430fb9cd02c5e828b3f31ffffc806c623e350c0500166801bf0a019c0017 []
private def a1658 := C 0x2a63080280170fbbb002c68828b8bd1ffffc80018d68050c1d353e6201bf09019b0016 []
private def a1659 := C 0x13250269150fbe8702c6eb28bfe80adfe08080029401bf7c621d0c05001602a20a01b00013 []
private def a1660 := C 0x2d162b49050fbdb102c69628bded0adfe08080029401bf7c623e1d0c0002990901ae0013 []
private def a1661 := C 0x121b004e2d0fbdc702c6c128beb60adfe08080029401bf7c623e1d050016029a0a01b80013 []
private def a1662 := C 0x1f1b2a48120fbde202c6c128bf840adfe08080029401bf7c623e0c050016029d0a01b40013 []
private def a1663 := C 0x2b3c0001a4670fbccf02c69628bbdf088080808001c0160c1d3e627c01bf028e0901b10014 []
private def a1664 := C 0x2401b601820488140fbda202c69628bdbb08808080801600050c1d3e627c01bf02940a01a30014 [Z a1660,Z a1661,Z a1662,Z a1659]
private def a1665 := C 0xc420201a8380fbf9202c7b028c2de088080808001c01600051d3e627c01bf029a0a01b30014 []
private def a1666 := C 0x381c1851060fbef602c79828c28d088080808001c0000c1d3e627c01bf02990901a90014 []
private def a1667 := C 0x61e004a240fbed802c79828c1c3088080808001c01600053e627c01bf02950901a50014 []
private def a1668 := C 0x83a000192420fc1b402c7fc28c8e00adfe08080029401e2621d0c1601d002a30801ac000f []
private def a1669 := C 0x647b0202c1760fc18002c7fc28c7d00880808080029301d0160c1d6201e202940801ab0010 [Z a1668]
private def a1670 := C 0x242e0077520fc28d02c7fe28cabf0880808080029301d0161d6201c001e2029a0801bb0010 []
private def a1671 := C 0x1c702980705d2780fc0fe02c7fc28c7c205ef80808001d0160c1d6201c001e202800801a50012 [Z a1669,Z a1670]
private def a1672 := C 0x180570001ec01d70fc09f02c7fc28c5bb7ad4d0c801d016000c3e627c01c001dd0901a50014 []
private def a1673 := C 0x1db03ce01ea09de010fbccd02c69228bbcf1fdfa0e0018a1600050c1d3e627c01bf0a019b0016 [Z a1663,Z a1664,Z a1667,Z a1666,Z a1665]
private def a1674 := C 0x39650001f5019e0fc3bf02c88328cdf302f7c0807c623e351d05001621018f0a01980017 []
private def a1675 := C 0x202811c0596740fb99c02c5e828b2ee01ffffe068211600050c353e626c0a01910018 [Z a1657,Z a1656]
private def a1676 := C 0x601ab0e03b9020fbb9d02c68428b88401ffffe06821050c1d353e627a09018f0018 [Z a1658]
private def a1677 := C 0x36440001ac7a0fc5ac02c88628d2d501cfffe59801bf018a38001d3e62018001eb0901ab0014 []
private def a1678 := C 0x285d1801f8150fc6bd02c89f28d5dd01cffff6a001c03821001d3e62018001eb0901a30014 []
private def a1679 := C 0x2201a93103d12f0fc5f702c88628d4923cfbfc80018f0180623e1d00213801c009019e0015 [Z a1678]
private def a1680 := C 0x184c0201c8220fc7a002c8b728d7e33cfbfc800180623e1d002138018a01c709019e0015 []
private def a1681 := C 0x38c03953608bf01ac0fc4fa02c88628d1c20fffd080018a3821001d3e620180018f09019b0016 [Z a1677,Z a1679,Z a1680]
private def a1682 := C 0x2b6420001a702f80fc8a302c8bc28dab81ffffc80018f623e351d21018e01ad08019a0015 []
private def a1683 := C 0x1f804ca390c87040fc4d902c88328d0ec01ffffe03821000c1d353e6201800901890018 [Z a1681,Z a1682]
private def a1684 := C 0x1995d0001ed01f60fc9a502c8bc28dcf701bde2de623e350c05001621386c0a018e0019 []
private def a1685 := C 0x120bb0029b1de0750fb99b02c5e828b2e701bde2de623e351d0c05001621680a018a0019 [Z a1675,Z a1676,Z a1673,Z a1672,Z a1671,Z a1674]
private def a1686 := C 0x6220062280fcaf302c8bc28e1961ffffc8001bf018f6a353e6801ae01c30801af0014 []
private def a1687 := C 0x3a430001ad7d0fcbcb02c8bf28e38017bbfff801ae683e35216a018f01c30801a40015 []
private def a1688 := C 0x2601c8030486410fcada02c8bc28e0d515aa80a0018f6a2100353e686c01ae0901a30016 [Z a1686,Z a1687]
private def a1689 := C 0x502880305a2600fcabb02c8bc28e08407ffffe06c683e3500214f6a018f09019e0017 [Z a1688]
private def a1690 := C 0x14561401e2140fcd9802c8db28e7940880808080018e7c3e351d00214f029a0901a20015 []
private def a1691 := C 0x253e0201a82f0fccc902c8d928e5c10880808080018e7c3e351d0c21028f0801940015 []
private def a1692 := C 0x2d3a000195670fced302c98e28eb817ad4d0c801d74f21001d353e7c01eb0901a30014 []
private def a1693 := C 0x1a6460001ac01ec0fcfe902c99128ee9301aad0818001dd01804f21353e018f01f10801a90014 []
private def a1694 := C 0xb3600018d410fd19402c99128f1b901aad0818001e201804f211d35018f01f10801a50014 []
private def a1695 := C 0x1a47a0302c1030fcfb702c98e28ed827ad4d0c8018f7c3e3500214f018001dd0901a60015 [Z a1693]
private def a1696 := C 0x683900019601a10fce9902c98e28e9e87ad4d0c8018f7c3e1d00214f018001d10901a20015 []
private def a1697 := C 0xa7000029a7a0fd0db02c99128f0ae7ad4d0c8018f7c351d00214f018001e20901a20015 [Z a1694]
private def a1698 := C 0x365000284680fced202c98e28eafe7ad4d0c8018f7c3e351d00214f01d709019e0015 [Z a1692]
private def a1699 := C 0x1a201d03504a9300fccc802c8d928e5b507ffffe04f21000c1d353e7c018e09018d0016 [Z a1691,Z a1690]
private def a1700 := C 0x73430001ac01b60fd2a002c99628f4aa5defffe001c001ae6a003e7c018f01bf01dd0901bd0012 []
private def a1701 := C 0x387f0002c801b70fd29f02c99628f4a33480808001bf018f7c3e1d006a01ae01c00901b00013 [Z a1700]
private def a1702 := C 0x1b04c0001c101fc0fd48302c99d28f8e93480808001c0018f7c3e1d002101ae01c40901aa0013 []
private def a1703 := C 0x1fd01e40704c701b80fd29e02c99628f49e17bbfff801ae018a6a001d3e7c018f01bf0901ad0014 [Z a1701]
private def a1704 := C 0x65019800038201fd0fd48202c99d28f8e517bbfff801ae6a21001d3e7c018f01c00901a50014 [Z a1702]
private def a1705 := C 0x4803c607098501e50fd1f102c99628f3a815aa80a0018f7c3e1d00216a018a01ae0901a20015 [Z a1703,Z a1704]
private def a1706 := C 0x1e705a8570df0010fccc702c8bf28e5b002f7c0807c3e351d0c00214f018009018c0017 [Z a1699,Z a1696,Z a1698,Z a1695,Z a1697]
private def a1707 := C 0xd490001af560fd6a802c9d728fece02f7c080018a4f21001d3e680180018f09019d0016 []
private def a1708 := C 0x209bc7918b2020fccc602c8bf28e5ad01ffffe06a4f21000c1d353e7c09018b0018 [Z a1706,Z a1705]
private def a1709 := C 0x17b1f02ba020fd68202c9b828fddf01ffffe04f21000c1d353e68018009018b0018 [Z a1707]
private def a1710 := C 0x9540001d45d0fd7d202c9f52981f201bde2de683e351d0c05214f7a09018e0019 []
private def a1711 := C 0x5d540001d701b10fd6fe02c9f529809b01bde2de683e350c050016214f6c0a01900019 []
private def a1712 := C 0x764d0301c80d0fb8cd02c5e528b198018bdce04f3821050c1d353e52090189001a []
private def a1713 := C 0x4f4f0301be030fd8ac02c9f52983d3018bdce04f3821000c1d353e6a090187001a []
private def a1714 := C 0x4a20b40493548b0e0fb8cc02c5e528b1914bbdf83e351d0c05001621384f0a0186001b [Z a1712,Z a1685,Z a1683,Z a1684,Z a1689,Z a1708,Z a1709,Z a1711,Z a1710,Z a1713]
private def a1715 := C 0xe029e2005e37f0fb6ae02c5c528abae4bbdf83e350c0500162138470978001b [Z a1655,Z a1654,Z a1653]
private def a1716 := C 0x764b0001be01c10fd9fb02ca962987f00fffd080685235110c05215801ae0901900017 []
private def a1717 := C 0x2a019f1c03a2010fd9f302c9fa2987cf02fec3e8584f21050c1135526809018b0018 [Z a1716]
private def a1718 := C 0x1430201ad170fdba502ca96298ba102fec3e8584f3821050c355201890901930018 []
private def a1719 := C 0x237060197030fdcf702ca9e298fdc0ff080808001f24735110c05217c02a50901a00015 []
private def a1720 := C 0x13300018a340fdcb302ca9a298e9c05ef8080807c6221050c35475201f009019d0016 []
private def a1721 := C 0x432d000181700fde9102caab2992f102fec3f080018f685247052162018a01f00901ae0015 []
private def a1722 := C 0x187b0002ca01930fddee02caab29929008dde5e0018a62210511475268018f09019d0016 [Z a1721]
private def a1723 := C 0x1a301ac1103d6350fdcb202ca9a298e9005cbb788524735110c0521627c09018c0017 [Z a1720,Z a1719]
private def a1724 := C 0x702e42c07c6360fdcb102ca9a298e8901ffffe06221050c113547526809018b0018 [Z a1723,Z a1722]
private def a1725 := C 0x1c553001d4020fdfe602cacc2997b103e3f8a06847110c05214f64018a0901900017 []
private def a1726 := C 0x1501a93603bc030fdf9902cac62995d84bbdf84735110c0521384f640901880019 [Z a1725]
private def a1727 := C 0x6202b82006b6270fd9cd02c9fa2986dd4bbdf85235110c0521384f580901880019 [Z a1717,Z a1718]
private def a1728 := C 0x2a472c01cd1e0fe19902cb9a299b8605ef808080019268350c0021626a01f009019e0015 []
private def a1729 := C 0x1f401c01a0010fe0d802cafe2999db0fffd0806a62210011355868018f0901970016 []
private def a1730 := C 0xf3d0201991e0fe39402cbdb29a0af1fdfa0e0018f7a62210511586801c00901a30014 []
private def a1731 := C 0x1f6570001e502cd0fe4a902cbe229a3b20295a284c201ec7a6221050c6801c001f00901af0012 []
private def a1732 := C 0x1da01b00303cf390fe3ec02cbdf29a28a05cbb788018a68110c0521627a01920901960015 [Z a1731]
private def a1733 := C 0x765e0001ea01d40fe5a202cbe229a5e705cbb788018d68583511052162018f09019c0015 []
private def a1734 := C 0x382f040182140fe2cb02cbd7299ee402fec3e87a6221050c35586801890901990016 []
private def a1735 := C 0x4301920002f501d50fe5a102cbe229a5e302fec3e86221050c11355868018d09018f0016 [Z a1733]
private def a1736 := C 0x1d502a70705fd380fe2fa02cbdb299fe602fec3e87a6221050c115868018a0901930016 [Z a1730,Z a1732]
private def a1737 := C 0x25f1001ef030fe6f302cbe229aa8a1ffffc80018f7c621600053558018901bf0a01ad0014 []
private def a1738 := C 0x35e2401f70a0fe7ff02cc9029acea06bfff980189350c05001621627c01920a01980015 []
private def a1739 := C 0x60630001f401c30feaa802cda729b2fb08808080800293621605115801bf01eb02940901b9000e []
private def a1740 := C 0x1c6423e01ad010fe9e302cce929b1c201cffff6a001eb01bf58050016627c01c001f00a01c00011 []
private def a1741 := C 0x2d590201e4340febb702cda729b5d807ffffd08001c0018f6216055801bf01fe02930901c1000e []
private def a1742 := C 0x22d007d2f0fe9b502cce929b0c179f8808001c0018f7c621605115801bf01e10a01c10012 []
private def a1743 := C 0x103885a07e8010fe9b402cccf29b0bd17bbfff801bf5811050016627c018f01c00a01aa0013 [Z a1742,Z a1740,Z a1739,Z a1741]
private def a1744 := C 0x2b13a070190030fedb402cdad29bae2088080808001c76216055801c001cd02a30801a9000e []
private def a1745 := C 0x464f0001db01950fef8a02cdb429bf8d07d5a584b801fe622116055801c001da02800901b9000e []
private def a1746 := C 0x1b7600001fe02970fee8802cdb429bcae3480808001c77c621600115801c001d00901a70012 []
private def a1747 := C 0xe01a90003bf01b70feee802cdb429beac348080807c6221160005115801c001da0a01a30012 [Z a1745]
private def a1748 := C 0x703980708a8370fed8002cdad29b9d317bbfff8018f7c6221160005115801c00a019f0014 [Z a1744,Z a1746,Z a1747]
private def a1749 := C 0x2530001cc550fe8e002cccf29aeee17bbfff8018f7c6216051158018a01b90901a30014 []
private def a1750 := C 0x591d0050760ff0af02cdd329c2c9088080808001f07c6216050c01b901ec02940901b70010 []
private def a1751 := C 0xd770002be01840ff0a102cdd329c29379f8808001c07c6216050c1101b901ec0901a10012 [Z a1750]
private def a1752 := C 0x69d6b00028a07880ff1a602cdd629c4f479f8808001e101bf110c0516627c01c001ec0a01bc0011 []
private def a1753 := C 0x4d3570001e205aa0ff38402cdd629c9c807ffffd08001fe6216050c01bf01ec01f102940901bf000e []
private def a1754 := C 0x5c81e006605e60ff2c802cdd629c89507ffffd08001fe01c06216050c01bf01ec02800901bb000e []
private def a1755 := C 0x3cc2f00018d03fb0ff4b302cdd629cd8c0880808080029301ec01bf0c05166201f002940901c0000d []
private def a1756 := C 0x2da31000186038b0ff5a302cdd629cfc30880808080029301bf0c05166201c001f0029c0901be000d []
private def a1757 := C 0x38b28006a03b30ff4fb02cdd629ced90880808080029301ec01bf05166201c001f0029a0901d0000d []
private def a1758 := C 0x2b301dd0004d704900ff49e02cdd629ccd107ffffd08001f001c06216050c01bf01ec02930901bb000e [Z a1755,Z a1757,Z a1756]
private def a1759 := C 0x49101d60004bd05e70ff2c702cdd629c88d05fd87cdf801f101ec01bf0c05166201c001fe0901ba000f [Z a1754,Z a1753]
private def a1760 := C 0x1db02b60006b904910ff49d02cdd629ccca05fd87cdf801ec01bf0c05166201c001f002800901ba000f [Z a1758]
private def a1761 := C 0x18a04df000cc105e90ff2c502cdd629c88201858dd5da01ec01bf0c050016627c01c001f00a01b60011 [Z a1759,Z a1760]
private def a1762 := C 0x5ea019f00038e07890ff1a502cdd629c4f179f8808001c001927c6216050c1101bf01e10a01b70012 [Z a1752]
private def a1763 := C 0x2e07e2221493010ff09e02cdb429c28805cbb788018a110c05001621627c01920a01920015 [Z a1751,Z a1762,Z a1761]
private def a1764 := C 0xb320001813d0ff8f202cdde29d8ca7ad4d0c801d17c62211600018f019501ec0901ad0012 []
private def a1765 := C 0x6a3c08019d250ff88902cdd629d6b75defffe0019535001621627c019201c70901a20013 []
private def a1766 := C 0x202915205c7290fe6cd02cbe229a99c03e3f8a07c62211600050c355801890a01950016 [Z a1737,Z a1738]
private def a1767 := C 0x280fa801a227c5020fe8de02ccb429aee303e3f8a07c62211600050c1158018a0a018f0016 [Z a1749,Z a1743,Z a1748,Z a1763]
private def a1768 := C 0x183d0c0196090ffbe102ce9629e08105fd87cdf801ec01bf018f018962160501c002810901c10010 []
private def a1769 := C 0x18360001884e0ffb8e02ce9229deaf05fd87cdf801ec01bf018f6216056801c001f90901bf0010 []
private def a1770 := C 0x1d01c61803f7020ffaf402ce8c29dde201f5a9a2e001c068050016620189018f01bf01ec0a01bc0011 [Z a1769,Z a1768]
private def a1771 := C 0x2540801dc330ffaa002ce8429dc8601f5a9a2e001c001926805001662018901bf01eb0a01bc0011 []
private def a1772 := C 0x4240662010ffced02ceb629e2eb07ffffd08001ec68051662018901bf01da01fa0901c0000f []
private def a1773 := C 0x3d6e0c02ac170ffcd702ceb629e2a401cfffe59801da01bf01896216000568018a01ec0a01bd0010 [Z a1772]
private def a1774 := C 0x4e01b22003da020ffcd502cea429e2993480808001bf01896216000568018a019201c70a01b70012 [Z a1773]
private def a1775 := C 0x1428066f020ffedf02cec629e7f307ffffd08001ec05162162018901c001da02810901ba000f []
private def a1776 := C 0x71a004d210ffeb402cec429e6f507ffffd08001ec680516216201c001da01f90901b8000f []
private def a1777 := C 0x2a01a01003b32a0ffeab02cec429e6d05fd0f9e00192680500162162018901c001da0a01b00011 [Z a1776,Z a1775]
private def a1778 := C 0x1101f9220596490ffe8c02cec429e5ff3480808001c00189622116000568019201c70a01af0012 [Z a1777]
private def a1779 := C 0x13d06019a090ff9df02cdfc29dad41fdfa0e00192018a680516620189018f01b90901b00013 []
private def a1780 := C 0x17138301fe3197320fe6c402cbe229a98002f7c0805835110c05001621627c0a018a0017 [Z a1766,Z a1767,Z a1765,Z a1764]
private def a1781 := C 0x3204af0d0bac010fe29502cbd5299dd402f7c080685835110c0521627a09018e0017 [Z a1734,Z a1736,Z a1735]
private def a1782 := C 0x206ce018c11a2030ff9db02cde029dac602f7c0806858350c050016216201890a01940017 [Z a1779,Z a1771,Z a1770,Z a1774,Z a1778]
private def a1783 := C 0x3560201e0551081ae02cfb929eecc07d5a598018e623821000c35018901920901970014 []
private def a1784 := C 0x2124156c081082e102cfd329f2bf5fd0f9e001c70180623821000189019201d10901af0012 []
private def a1785 := C 0x9470001cd5010829902cfd329f0eb3480808001920189350038620180018f01bf0901ae0013 []
private def a1786 := C 0x67502801c6011083bb02cffc29f4b03480808001920189002138620180018f01d10901ac0013 []
private def a1787 := C 0x5c02906905dd0110828602cfbb29f0b002fec3e801895835002138620180018f0901a00015 [Z a1785,Z a1784,Z a1786]
private def a1788 := C 0x44e0801cb231084cf02d0a429f7ac34808080018f581100213862018e01c009019e0013 []
private def a1789 := C 0x753000018f01a51085dd02d0b329fab405fd87cdf801ec110c3862018e01bf01fa0801a40011 []
private def a1790 := C 0x36700002b901a61085dc02d0b329faad01cffff6a001bf018e6238000c11018a01ec0901a10012 [Z a1789]
private def a1791 := C 0x1c352b018a011087b602d0e229ff8c05fd87cdf801ec11002162018e01c0029008019c0011 []
private def a1792 := C 0x21202f5f0c1086f602d0b329fddb05fd87cdf801ec110c2138018e01c001fb08019e0011 []
private def a1793 := C 0x1201b001e403d30d1086f502d0b329fdd303baf0b38801c0018e623821000c1101ec0901990012 [Z a1792,Z a1791]
private def a1794 := C 0x29201e701eb04e40e1086f402d0b329fdcc348080800192110c00213862018e01c00901940013 [Z a1793]
private def a1795 := C 0x1c001a70f03ba5710849b02d0a429f69c07d5a598018e623821001158018a018f09019b0014 [Z a1788]
private def a1796 := C 0x553f00019c01941089d902d29e2a858979f8808001d70192018a1100386201bf01eb0901b20011 []
private def a1797 := C 0x1a323006301c61089a702d29e2a83fb5fd0f9e001bf018062380011018a019201c70901ab0012 []
private def a1798 := C 0x1a2521601d001108be402d2c62a8ab979f8808001d70192110021386201c001eb0901aa0011 []
private def a1799 := C 0x20640001fe0184108cd402d2dc2a8cd05fd0f9e001c0018f018062382111019201e10901b70012 []
private def a1800 := C 0x3e3424019203108af302d2a22a88855fd0f9e001c001806238210011019201c70901a30012 []
private def a1801 := C 0x18401821602c913108bd202d2c62a8a875fd0f9e001c0018f6238210011019201d70901a50012 [Z a1798]
private def a1802 := C 0x2450201b10d108dcb02d2dc2a8efa3480808001c70180623800018a019201cd0801a10012 []
private def a1803 := C 0x401cc04048a01c71089a602d29e2a83f4348080800192018a110038620180018f01bf0901a80013 [Z a1797,Z a1796]
private def a1804 := C 0x1c73c00019a02831088ea02d29e2a82da348080800192018a1138620180018f01b90801a40013 []
private def a1805 := C 0xe02d83a06f904108af202d2a22a87fe34808080019211002138620180018f01c00901a00013 [Z a1800,Z a1801,Z a1799]
private def a1806 := C 0x28504ce01fa0cb65810849a02d0a429f69805cbb788018a58110c00213862018e09018e0015 [Z a1795,Z a1790,Z a1794]
private def a1807 := C 0x143800018c4c10908502d2fe2a95a21ffffc8001ad62211135018e019201c708019f0012 []
private def a1808 := C 0x7b520001de01cd108f8402d2fe2a92c617bbfff80192018e11213862018f01a908019c0013 []
private def a1809 := C 0x10ae802c21ca75910849902d0a429f69402fec3e80180623821000c1158018a09018d0016 [Z a1806,Z a1804,Z a1803,Z a1805,Z a1802]
private def a1810 := C 0x501d31a04a501108f8102d2e62a92bb02fec3e8623821000c113558018e0901890016 [Z a1808,Z a1807]
private def a1811 := C 0x5903a66e08e7061080f302cfb629edad02fec3e80180623821000c355801890901930016 [Z a1783,Z a1787]
private def a1812 := C 0x110a603f92aeb021080b302cfa429ec8101ffffe05835110c0021386201800901880017 [Z a1811,Z a1809,Z a1810]
private def a1813 := C 0x11fdc048d52b3010fe0d602cafc2999ca01f3f08062211600050c113558680a01890018 [Z a1729,Z a1728,Z a1781,Z a1780,Z a1782]
private def a1814 := C 0x53520001cb01a51091f802d3bc2a9aa20ffffdf8018a7c21000c1158018001ae0901950014 []
private def a1815 := C 0x14600201f53d1093ee02d3c42a9fa079f8808035110c00214f7c018e01ec0901940013 []
private def a1816 := C 0x4d3d0601a3041093a102d3be2a9dd779f880800192110c00214f7c018e01d10901980013 []
private def a1817 := C 0x19330001824c1092d102d3bc2a9c8007ffffe0018e7c4f2100113558018f0901990014 []
private def a1818 := C 0x45d0201ea411095f702d3ee2aa58d05fd87cdf801c74f211135018001ec02800801a70010 []
private def a1819 := C 0x19a019b0f038e121095bf02d3e62aa3f67ad4d0c801c77c4f21001135018001ec0901a30012 [Z a1818]
private def a1820 := C 0x1c29047f0310958c02d3e22aa2dc7ad4d0c87c4f210011350180019201da09019f0012 []
private def a1821 := C 0x9270061301097c402d3f52aa9905fd0f9e001cd7c4f00350180019201eb0801a10012 []
private def a1822 := C 0x683405018f0110989302d3f72aaaec01ffffdff801d71100214f7c018f01d101ec0901ae0011 []
private def a1823 := C 0x3a84d0001c903f51099df02d4812aaf9703e7d4c8e001eb018011214f01d101ec02800801b2000f []
private def a1824 := C 0x38e01a40503b50d1099a202d3fc2aade801aad0818001eb01801100214f7c01d101ec0901ae0011 [Z a1823]
private def a1825 := C 0x1ea5f0001ed02c9109b8b02d4812ab2c701aad0818001ec018000214f7c018f01d101f00901ba0011 []
private def a1826 := C 0x3e7f0702e1021097f202d3f52aaa847ad4d0c801d1018f7c4f210011019201d70901a90012 [Z a1822]
private def a1827 := C 0x2ca01e90504e00e1099a102d3fc2aade47ad4d0c801d17c4f2100110180019201eb0901a90012 [Z a1824]
private def a1828 := C 0xe30007f3e1098f102d3fc2aace57ad4d0c801d1018f7c4f21110180019201e10901bb0012 []
private def a1829 := C 0x3740002a3771096fd02d3f52aa7da5fd0f9e00192018035004f7c018f01cd08019c0013 [Z a1821]
private def a1830 := C 0x7701fd1705a70b10958002d3de2aa2b35fd0f9e001920180351100214f7c01c709019e0013 [Z a1820,Z a1819]
private def a1831 := C 0xb1d0064281094e302d3de2aa1cf5fd0f9e0019201803511004f7c018f01bf0901a60013 []
private def a1832 := C 0x1ad04b60c0bc5031097f102d3f52aa9fd5fd0f9e0019201801100214f7c018f01d10901a40013 [Z a1826,Z a1828,Z a1827,Z a1825]
private def a1833 := C 0x4a08a93b15ed011094e102d3c62aa1c306bfff98018058351100214f7c018f0901980015 [Z a1831,Z a1830,Z a1829,Z a1832]
private def a1834 := C 0x1490001bf4a109d8a02d4812ab7b006bfff98018035110c00214f7c019209018e0015 []
private def a1835 := C 0x1b93d0501a41e1091a702d3b72a98bc06bfff98018058350c00214f7c01890901960015 []
private def a1836 := C 0x102910a05c84d1092d002d3bc2a9bfb06bfff985835110c00214f7c018e09018c0015 [Z a1817,Z a1816,Z a1815]
private def a1837 := C 0x13500018936109ea902d4982abadb17bbfff8018f01896a5800214f7c01c00901aa0013 []
private def a1838 := C 0x2520401df03109fa302d49c2abd9c15aa80a0019201896a0c004f7c018a01bf0901a80013 []
private def a1839 := C 0x13a02019202109ff502d4a02abefb15aa80a0019201896a0c00214f7c01c00901a00013 []
private def a1840 := C 0x5740602bc1a109df402d4942ab9bf07ffffe0018a7c4f2100586a0189018f0901a70014 [Z a1837]
private def a1841 := C 0x32410201aa0d10a0e102d4aa2ac18c1ffffc8001bf0192018935007c018f01ae01c40901ba0011 []
private def a1842 := C 0x27d0802c60110a0e002d4a82ac18917bbfff801ae018f7c00356a0189019201bf0901b50012 [Z a1841]
private def a1843 := C 0x101e21404bf1810a0b302d4a62ac09602fec3e801896a583500214f7c018f0901a20015 [Z a1842]
private def a1844 := C 0x1863400018a01ba10a38102d4d52ac6f97ad4d0c801c401bf11007c018f01ae01c001ec0901bc000f []
private def a1845 := C 0x1c4d0001c36910a3d202d4d52ac8cd79f8808001c701bf6a11007c01ae01c001ec0901ba000f []
private def a1846 := C 0x717d0002cd01ee10a2cd02d4d52ac5e95defffe001c001ae018f7c0011019201bf01c40901b70010 [Z a1844]
private def a1847 := C 0x4e4f0001d5019d10a4fb02d4d82acbf45fd0f9e001c001921100217c01ae01c401da0901b0000f []
private def a1848 := C 0x1ad02a00305e401f010a2cb02d4d52ac5e217bbfff801ae018f7c00116a018a019201bf0901af0012 [Z a1846,Z a1845]
private def a1849 := C 0x1a01930002fc01ad10a4eb02d4d82acbc617bbfff801ae018f7c2100116a019201c00901a70012 [Z a1847]
private def a1850 := C 0x80487190ab202a310a29802d4d52ac4db02fec3e87c4f21000c11586a018a09018f0016 [Z a1848,Z a1849]
private def a1851 := C 0x2a304a6410ba21c109df202d4942ab9b902fec3e87c4f21000c35586a01890901950016 [Z a1840,Z a1838,Z a1839,Z a1843]
private def a1852 := C 0x7541401d40910a79502d5862ad1cc07ffffe0018a0180684f2100580189018f0901a70014 []
private def a1853 := C 0x3440c01a80710a7e902d59a2ad3a007ffffe0018a0180684f21000c0189019209019d0014 []
private def a1854 := C 0x1a3a1601930210a8ae02d5a62ad4ca02fec3e8018958350c00214f68018e0901960015 []
private def a1855 := C 0x1e3c0001a35a10a9a202d5c62ad6f75fd0f9e00192018e684f00018a018f01cd0801a10012 []
private def a1856 := C 0x1018b0602eb6e10a98e02d5c62ad6b905cbb788018e684f21001158018a018f09019d0014 [Z a1855]
private def a1857 := C 0x7002ac4605f40310a6e002d5802ad0bf02fec3e80180684f21000c355801890901950016 [Z a1852,Z a1853,Z a1854]
private def a1858 := C 0x33b1201a00210a6a502d4ee2acf9f02fec3e80180684f21003558018108018b0016 []
private def a1859 := C 0x3158601b737812710919e02d3b72a989701ffffe06a5835110c00214f7c09018a0017 [Z a1835,Z a1814,Z a1836,Z a1833,Z a1834,Z a1851,Z a1850]
private def a1860 := C 0x24e0201cc2310ab8402d6802adbaa02f7c0807c4f21050c35587a01890901990016 []
private def a1861 := C 0x3219d802c942ed2810919d02d3b72a989201f3f080684f21000c1135586a0901890018 [Z a1859,Z a1858,Z a1857,Z a1856]
private def a1862 := C 0x381b8302cf46a32910919c02d3b72a988b018bdce05835110c050016214f680a01880019 [Z a1861,Z a1860]
private def a1863 := C 0x3e490601c53010ad8302d68a2ae0b20cffd980018a0180624700217c0189018f0901a80013 []
private def a1864 := C 0x3d018b0a02f21510acc202d6862adf8702f7c08001897c21000c47620180018a09019b0014 [Z a1863]
private def a1865 := C 0x60490001c401a910af8302d6972ae5cc07ffffd08001da01c0114762018e01bf02930801b5000c []
private def a1866 := C 0x5001a40003af01f410aeb802d6972ae48679f8808001bf018e624711007c01c001da0901b0000f [Z a1865]
private def a1867 := C 0x3201eb0004de029d10ae8f02d6972ae39b02d5a08201806247110c00217c018a0901900015 [Z a1866]
private def a1868 := C 0x1203e81109e62510acb202d6862adedb55a882624735110c05001621680a01880019 [Z a1864,Z a1867]
private def a1869 := C 0x264bdd0b8a01c599030fe0d402cafc2999bf4bbdf84f38211600050c1135580a0185001a [Z a1813,Z a1812,Z a1862]
private def a1870 := C 0x556dc0c9d01e288290fd9cb02c9fa2986d62fe8be4735110c05001621384f0a0184001b [Z a1727,Z a1724,Z a1726,Z a1869,Z a1868]
private def a1871 := C 0x557b50cea01e3e12a0fd9ca02c9fa2986d320808038211600050c1135470971001c [Z a1870]
private def a1872 := C 0x2a239d04b55ba901800fb6ad02c5c528abaa20808038211600050c1d353e0973001c [Z a1715,Z a1714]
private def a1873 := C 0x610181e6149d02d2a5050fafb502c38c2898d417f4a0351d110c0500162138096c001d [Z a1652,Z a1872,Z a1871]
private def a1874 := C 0x23650001f6018810b28102d7ae2aecf62080803b2116001d383e0763001c []
private def a1875 := C 0x18a0182cb14a202d4a0060fafb402c38c2898d00f9f80211600050c11151d350967001e [Z a1873]
private def a1876 := C 0x27018df116b002f1c801890fa5a002c18227fe8805fd881d15110c050016210856001f [Z a1641,Z a1637,Z a1640,Z a1875,Z a1874]
private def a1877 := C 0xe02b9ca2bc406b1fa530df9e002abee24be9040801600050c11151807470022 [Z a1319,Z a1622,Z a1623,Z a1624,Z a1621,Z a1876]
private def a1878 := C 0x15d3b01f70110b3b702d7b22af0c85ef2ae4020170002051b35590971001c []
private def a1879 := C 0x72800662f10b58102d8a82af4e93fff8019170205181b355c0867001c []
private def a1880 := C 0x1442901b40310b6fc02d9c02afaa11ffffc80594c1700051b354f01c509018b001a []
private def a1881 := C 0x273b2f019c2a10b5da02d8e52af6e81ffffc80594c19170002051b3501ae0a0189001a []
private def a1882 := C 0x1a2c1401802610b69602d9942af8871ffffc80594c1900021b354f01b7090189001a []
private def a1883 := C 0x2a2a266f0a10b5b002d8bf2af5f91ffffc80594c19170205354f01ac09018b001a []
private def a1884 := C 0x32a18730a10b6d202d9a82af9ae1ffffc80594c191700021b4f01be090185001a []
private def a1885 := C 0x564d1c01cd0810b88e02da9d2afd9c0bd282a05d4c17181b354f01a308018b001a []
private def a1886 := C 0x1c43b0b019a0110ba9102dad72b82e00bfaa0808001ce01ae5f191702051801c002a60a01b30016 []
private def a1887 := C 0x1ae7d2702d70210b9e502dabb2b81d71ebddf8001ae5f4c191702051801c009018d0018 [Z a1886]
private def a1888 := C 0x19701be2704852c10b9bb02dabb2b80e105fd90805f4c19170205184f018a090185001a [Z a1887]
private def a1889 := C 0x3b4b0001bd018610bdc602dbc12b8bfa17f4bffc80028f01c601a66102051b01c001ce02a60a01d10014 []
private def a1890 := C 0x12800682910bea302dbc12b8dec17f4bffc8002a601ce1b05026101a601c6029402ab0a01d80013 []
private def a1891 := C 0x1018b1f02df2a10bea202dbc12b8de41388abff98029401c601a6610002051b4f01ce02a60b01cf0014 [Z a1890]
private def a1892 := C 0x2b741502af0e10bdad02dbac2b8bae0cffffcc8001ce01c01b05026101a601c6028f0901b20015 [Z a1889]
private def a1893 := C 0x9530801d50110bfdd02dc922b91b23480808001c04f1b050200176101a601ce0a019e0017 []
private def a1894 := C 0x203a57008bd2510bd9602dbac2b8ae21ebddf8001a6614c170002051b4f01c00a01970018 [Z a1892,Z a1891,Z a1893]
private def a1895 := C 0x12100632210c1d102dcd42b96d21fffbfc08002a601b71b18006101ae029402af0901c20013 []
private def a1896 := C 0x1661402983b10c1b802dcd42b968a1c99a88580029401ae610002181b01b701ce02a60a01c10014 [Z a1895]
private def a1897 := C 0x63a1501920110c29e02dce82b98a21c99a88580029401ae6100021b01b701ce02aa0901b50014 []
private def a1898 := C 0xa01fe5105a11410c19802dcd22b95aa4ddad08001c001ae610002181b01b701ce09019d0016 [Z a1896,Z a1897]
private def a1899 := C 0x25e019801f20110c3a802ddbd2b9af11ebddf8001ae614c17000205181b01c00a01910018 []
private def a1900 := C 0x5500001e45510c0c202dcd02b93af0ffffdf8018a4f180502174c6101ac0901900019 []
private def a1901 := C 0x425d0201f04310bbcd02dae22b86c60ffffdf8018a4f1b1805024c6101a00901900019 []
private def a1902 := C 0x5503d601d409c30110bcec02dafc2b89ec0ffffdf8018a4f1b050200174c6101a60a01940019 [Z a1894]
private def a1903 := C 0x1351801923510bcb702dae42b88da0ffffdf8018a4f1b1800174c6101a30901940019 []
private def a1904 := C 0x208cc049316d44c10bbc402dae22b86a607d59980614c17000205181b4f018a0a0189001a [Z a1901,Z a1903,Z a1902,Z a1900,Z a1898,Z a1899]
private def a1905 := C 0xe491401c00510c7b702dfc92ba5fa0ff0808080029401c601a6190002051b01ce02a50a01b50014 []
private def a1906 := C 0x101aa6d03be0110c79202dfbf2ba58a3480808001c01b050200194c6201a601c60a019e0017 [Z a1905]
private def a1907 := C 0xa3f1d019b0110c8bc02e0ac2ba8c83480808001c01b05020017196201a601ce0a01980017 []
private def a1908 := C 0x1029301b005dc0110c6f102df992ba49b1ebddf8001a6624c19170002051b01c00a01910018 [Z a1906,Z a1907]
private def a1909 := C 0x18600401f91710c4f702df922b9f8115bfd580018a1b180502194c6201a009018a0019 []
private def a1910 := C 0x1902e201d007b22e10c6c402df992ba39a15bfd580018a1b05020017194c6201a60a018e0019 [Z a1908]
private def a1911 := C 0x2e570301e70210c5ed02df962ba1b315bfd580018a1b180017194c6201a309018e0019 []
private def a1912 := C 0x204f501d90d812410c4ea02df922b9ed605fd9080624c1917000205181b018a0a0183001a [Z a1909,Z a1911,Z a1910]
private def a1913 := C 0x902de01f507ab0110b5af02d8a82af5ea01ffffe04f351b05020017194c590a0184001b [Z a1883,Z a1881,Z a1882,Z a1884,Z a1880]
private def a1914 := C 0x2d01ad1e03c50910b88d02da9d2afd9501ffffe04f351b180502174c5d090180001b [Z a1885]
private def a1915 := C 0x2509a604b018b24d10bbc302dae22b869c01ffffe04f351b18050200174c610a0184001b [Z a1904]
private def a1916 := C 0x4d02892705c22d10b9ba02dabb2b80da01ffffe04f3518050217194c5f090180001b [Z a1888]
private def a1917 := C 0x65c0401f43f10cac602e18a2badd705fd908076551b1800174c018a087e0019 []
private def a1918 := C 0x13360a018e0610cba802e1902bafd93fff804c19170002051b35590971001c []
private def a1919 := C 0x414d808dc36d20210b5ae02d8a82af5e13fff804c1917000205181b354f0a7d001c [Z a1913,Z a1914,Z a1916,Z a1915,Z a1912]
private def a1920 := C 0x281804400410ca8602e1842bacb33fff804c1917181b3550076d001c []
private def a1921 := C 0xc680602860710ccf702e1be2bb48405fd908076551b180017204f018a09018c0019 []
private def a1922 := C 0x192c2801861010ceac02e1e22bb7e10cb18b806259351b0017206101a30901920019 []
private def a1923 := C 0xa7f6c02dd0210ce9702e1c62bb79f3ffffe59351b05020017204f610a0186001b [Z a1922]
private def a1924 := C 0x205d0601f30110cf9f02e2b22bba927ffdfe612017020518355f62090183001a []
private def a1925 := C 0x2630602815e10d09c02e2d52bbcd35ef2ae61351b180502001720620a0180001b []
private def a1926 := C 0x2330601860710cca702e19e2bb2a73ffffe4f20190205181b3553097b001c []
private def a1927 := C 0x2e01912202f80210ccda02e1a42bb3ad3ffffe4f20191700181b3555097f001c [Z a1921]
private def a1928 := C 0x801ad6c03db2e10cdeb02e1c62bb6a53ffffe4f2019170002051b35590a7f001c [Z a1923]
private def a1929 := C 0x21019c4103b00410b3b402d7b22af0af3da9c8351b18050200172040096a001d [Z a1878]
private def a1930 := C 0x29058501c10da80a10cbfe02e19c2bb1b43da9c8351b180502001719204f0a78001d [Z a1926,Z a1927,Z a1928,Z a1924,Z a1925]
private def a1931 := C 0xa16d108f43bdb0310b5ad02d8a82af5d93da9c8351b1805020017194c096a001d [Z a1919,Z a1920,Z a1917,Z a1918]
private def a1932 := C 0xc4e0601d21d10d1dd02e2e12bc0b52ad5804c17000205181b4e085f001c []
private def a1933 := C 0x11df80bab4f900510b3b302d7b22af0a6208080201917000205181b350965001e [Z a1929,Z a1879,Z a1931,Z a1930]
private def a1934 := C 0x701b40e03d10110d1ab02e2dd2bbfb62080802017000205181b400859001e [Z a1932]
private def a1935 := C 0x1c370e019f0110d4d302e3d82bc8ac34808080593e2117001b356201b50901910018 []
private def a1936 := C 0x4f1e02540c10d59a02e3e62bc9f83480808001a3593e17001b356201bf09019b0018 []
private def a1937 := C 0x3600401fd0410d68302e3e82bcc8617bbc0806235050217213e5901ac09018c0019 []
private def a1938 := C 0x1401a11003bb0210d4d202e3d82bc8a417bbc08062351b0017213e5901a30901900019 [Z a1935,Z a1936]
private def a1939 := C 0x21e00522010d4b402e3d82bc7d217bbc08062350517213e5901a20801860019 []
private def a1940 := C 0x13c2f01ad0110d3ce02e38e2bc5b301ffffe0593e21170205354f5f090187001a []
private def a1941 := C 0x2f5d3001e70110d7a702e49a2bcfb63cfbfc8001c03e2102051862019701c60901990016 []
private def a1942 := C 0x1018c3002ea0210d7a602e49a2bcfb11fdfa0e001976218050217213e01c009018c0017 [Z a1941]
private def a1943 := C 0x1e701ed5104e60710d6f702e4962bceb005aad0806218050217213e5f018a0901860019 [Z a1942]
private def a1944 := C 0x903a8018808f90210d3cd02e38e2bc5b05ef2ae4f351b05020017213e590a0184001b [Z a1940,Z a1939,Z a1938,Z a1937]
private def a1945 := C 0x1bd05f601d90fd23710d39802e38e2bc4a52ad580351b1805020017213e096a001d [Z a1944,Z a1943]
private def a1946 := C 0x1984c0701cc0410dba002e4eb2bd9f57ffdfe614c3517051d2f4f680901930018 []
private def a1947 := C 0x16440001c35a10d9f102e4e72bd697208080382f1d05172035400876001b []
private def a1948 := C 0x214e0401ca1610dab502e4e72bd7da208080382f0517192035470876001b []
private def a1949 := C 0x5002c40b06df5b10d9f002e4e72bd6931ebde035201917051d2f380871001c [Z a1947,Z a1948,Z a1946]
private def a1950 := C 0x5c430001c9019f10d9ac02e4e72bd4c60fffe02f150517192031075e001d []
private def a1951 := C 0x141b004f2f10dd9602e58c2bdef840a0aba001c04f49380502174e01c80901980015 []
private def a1952 := C 0x4e6f1c02ae0110dd8302e4f22bdeb807ffffe04f4938310502174e018a09018c0017 [Z a1951]
private def a1953 := C 0x52c00763110defd02e5902be3e73192e5d67c6249310502174001d10901940015 []
private def a1954 := C 0x1817e1202d90310debd02e58e2be2ae4bbdf84035170205313849620901870018 [Z a1953]
private def a1955 := C 0x393d00019b7610dfc602e5a02be5a64bbdf84e351700020531384c4f0a018b0018 []
private def a1956 := C 0x7473201cf0110e0f402e5bc2be98207d5a5986240170031384c55018a0901970016 []
private def a1957 := C 0x54f0401c64210e1d102e5f02beb9706bfff98684f401700314c55018a0901990016 []
private def a1958 := C 0x3e3b04019b0110e2a402e5f42bece54bbdf840351700020531384c620a018b0018 []
private def a1959 := C 0x101b25203ed0210e0f202e5a22be8f84bbdf84f4035170031384c550901910018 [Z a1956,Z a1957]
private def a1960 := C 0x337c0202c97710dfc502e5a02be5a12ad5804c383105020017354e09780019 [Z a1955]
private def a1961 := C 0x56550001e601ab10e3d902e6922bf0b2038ca2e04f35201700314e557c0901910016 []
private def a1962 := C 0x13c0201980110e39c02e5f82bef96019bb3b6554e3831001720356209018e0017 []
private def a1963 := C 0x2401c51a03ff0210e39b02e5f82bef934bbdf84f3520170031384e5509018d0018 [Z a1962,Z a1961]
private def a1964 := C 0x7802c42e06f30410dd8002e4f22bdea92690d840351702053138490873001a [Z a1952,Z a1954]
private def a1965 := C 0x1b029e2205da2910e2f402e5f82beeae2690d835201700020531384e0973001a [Z a1963]
private def a1966 := C 0x2903b05809927810dfc402e5a02be59c2690d840351700020531384c0977001a [Z a1960,Z a1959,Z a1958]
private def a1967 := C 0x19a382101860110e5db02e69c2bf5b32690d838310502001719354c0972001b []
private def a1968 := C 0x6e09c301cb19880810dcfc02e4f22bde9809b7e020191700020515310857001e [Z a1964,Z a1966,Z a1965,Z a1967]
private def a1969 := C 0x803d10b09d601a010d9ab02e4e72bd4c209b7e020191705151d2f075b001e [Z a1950,Z a1949]
private def a1970 := C 0xb6d04028f2210e78b02e6bd2bf8d701bfa21d151105020017210852001f []
private def a1971 := C 0x1a225f80db5649c0710b3b102d7b22af09c7ffe191700020511181b08510020 [Z a1933,Z a1934,Z a1945]
private def a1972 := C 0x8610201ff3810e8fd02e6d72bfdce2ad58035201b17000205254f096d001c []
private def a1973 := C 0x5d541401e42d10e88402e6c32bfb892ad580351b1702052549075b001c []
private def a1974 := C 0x434cf0f8f018add0810b3b002d7b22af0985fd2181511050200171908500021 [Z a1971,Z a1969,Z a1968,Z a1970]
private def a1975 := C 0xa02baed2be606b592050df8c102abcc24bb80408015110c0500121607460023 [Z a1317,Z a1877]
private def a1976 := C 0x693500018d019e10eadd02e6de2c8281208080403520170516253f4f090187001a []
private def a1977 := C 0xa5f0001ee6910eb9202e6de2c838e2080803f2516051719354c0874001b []
private def a1978 := C 0x181550001e301d610ed8802e6fc2c889455a8824f49351706254e6a0801830018 []
private def a1979 := C 0x2561b01ed0110ebfa02e6de2c859255a8824f3517050616254e5c0901830018 []
private def a1980 := C 0x19600001fb7910ede502e6fc2c8a8b01ffffe05c35170625406201800801850016 []
private def a1981 := C 0x585e1301f32910eef002e7972c8cfd1ebddf80524e25060517354c01ae09018e0017 []
private def a1982 := C 0x62300201851810f0a702e7ac2c90e2088080808001ce534e1606054f018a028b0901a40015 []
private def a1983 := C 0x1401b21303d43910eee002e7972c8cc9018bdce04f4c35170506254e520901890018 [Z a1981]
private def a1984 := C 0x297e0402d51410f09202e7aa2c909d018bdce04f4c35050616254e530901890018 [Z a1982]
private def a1985 := C 0x244d0201d02910f19002e7ae2c92f2018bdce04c351700050616254e620a01870018 []
private def a1986 := C 0x102e61e07b50410ebf702e6de2c85892080804025160605173549086e001b [Z a1979,Z a1978,Z a1980]
private def a1987 := C 0x133b1c01a00110f2a602e7ed2c95ef20808025160605001720354e096e001b []
private def a1988 := C 0xe06f001ab12940510ebf602e6de2c8586208080352017000506162540096d001c [Z a1986,Z a1983,Z a1984,Z a1985,Z a1987]
private def a1989 := C 0x1da02f1e13b9207c5eb060df8c002abcc24bafc2ef8120002050c1115073f0024 [Z a1975,Z a1974,Z a1973,Z a1972]
private def a1990 := C 0x1b808f101c8179701da10eaa102e6de2c80e72ef8120005060c111607410024 [Z a1976,Z a1977,Z a1988]
private def a1991 := C 0x5c500001cb01ac10f39e02e8a62c989c01cea81b170f13161920075a001f []
private def a1992 := C 0x6b3a04019e2a10f4a002e8a62c9ae709b7e02017150f16212d075e001d []
private def a1993 := C 0x436a0402a13210f49802e8a62c9ace7ffe1916130f15172007590020 [Z a1992]
private def a1994 := C 0x22028b0405b101b210f39802e8a62c988a2b80110c06020f13063a0025 [Z a1991,Z a1993]
private def a1995 := C 0x4e8550b01d21310f5b202e8aa2c9de301cea81b16130417191d0755001e []
private def a1996 := C 0x4803e00019f04be10f6b102e8b52ca0a61ec0802d21171504161d35086a001b []
private def a1997 := C 0x293570001e302ea10f88502e8b52ca4bd0ffffdf80196623831211716018a01a80901a40015 []
private def a1998 := C 0x19d460001ae01e310f98c02e8b52ca79f17bbc080019631211716354f7c01a80901a20015 []
private def a1999 := C 0x5201920002f601e410f98b02e8b52ca79a07ffffe07c4f35261617213101960901990016 [Z a1998]
private def a2000 := C 0x19501e71604d001e710f98802e8b52ca78703e88080312117041626354f7c0901880017 [Z a1999]
private def a2001 := C 0x2ee590001dc03c710f7a802e8b52ca2d2208080383121171626354d087e0019 []
private def a2002 := C 0x6003ff160a8c03ca10f7a502e8b52ca2c909b7e026160415172131075b001c [Z a2001,Z a1997,Z a2000]
private def a2003 := C 0xe430001b05110fbb302e8cb2cacf909b7e028251917151626350872001b []
private def a2004 := C 0x540586160ce004c510f6aa02e8b52ca09001f4801d1613041517210755001e [Z a1996,Z a2002]
private def a2005 := C 0x4207883411f01710f5ae02e8aa2c9dd7408016130412151706450022 [Z a1995,Z a2004,Z a2003]
private def a2006 := C 0x1d07fc3814821b10f5aa02e8aa2c9dcb25e000020405060c1207350026 [Z a2005]
private def a2007 := C 0x19801dc82259804c297110bffcf0282c51fadd125e00f020405060c10073b0026 [Z a1266,Z a1260,Z a1261,Z a1259,Z a1258,Z a1265]
private def a2008 := C 0x1704fdde669d0d848e120bffce0282c51fadcc0fa00c06050402000f07340027 [Z a2007,Z a1316,Z a1299,Z a1298,Z a1297,Z a1315,Z a1314,Z a1989,Z a1990,Z a1994,Z a2006]
private def a2009 := C 0xc058bfb67dc0da9ce060bf1bc0281861f88a50bfc00020405060a0c07320028 [Z a848,Z a871,Z a2008]
private def a2010 := C 0x1e07bb3e139f0509f59301d1ba19f7da05f009060504020006280029 [Z a411,Z a406,Z a410]
private def a2011 := M 0x1575001d00110fdc202e8e22cb28c05f00b0605030200062a0129 [] []
private def a2012 := C 0x10780e90196ea12a6fb1309fcd901d1f81a8b9105f00a060504030200072e0029 [Z a846,Z a847,Z a2009]
private def a2013 := C 0x530d604ea7f8f0709c4bd01ccd018f8cb05f008060504030006280029 [Z a399,Z a397,Z a344,Z a343,Z a341,Z a342,Z a396,Z a398]
private def a2014 := M 0xc08ee8b01b3bf179281020890be01b6ac15a2cc01c00504030201000624012b [Z a314,Z a119,Z a120,Z a312,Z a313,Z a2013,Z a2010,Z a2012] [P a2011]

theorem witness : MathFleet.W114.HasWitness 43 127 1 68719476736 {13,19,43,47,61,127} := by
  have derived : MathFleet.W114.Derives 43 127 1 68719476736 ([13,19,43,47,61,127] : List ℕ).toFinset := (P a2014).proof
  have e : ([13,19,43,47,61,127] : List ℕ).toFinset = ({13,19,43,47,61,127} : Finset ℕ) := by decide
  exact e ▸ MathFleet.W114.derives_hasWitness derived
end

end MathFleet.W406.StreamSubtree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  change MathFleet.W114.HasWitness 43 127 1 68719476736 {13,19,43,47,61,127}
  exact MathFleet.W406.StreamSubtree.witness
