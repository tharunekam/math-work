import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1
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

/- Each proof reuses the original W114 field order, prices, and successors. -/
private def factors : Array ℕ := #[127,43,131071,823,15583,71,524287,151,262111,154591,4831,8191,61,103,1048573,487,524221,71881,1048447,1163263,210943,16381,283,283111,699007,1236727,1994623,4194271,294751,1685503,5503,13183,2096893,781567,48673,144271,1132447,36067,499711,579583,36803071,67108351,191,50263,566911,2473453,4716031,7995391,16777183,31981567,33554167,35077927,148897663,19,9661,24337,341863,2358007,4636663,19633183,13,113,257,383,12211,20983,147073,335743,1397761,5350231,9059551,9432061,11184127,13393927,54001663,255311743,314128657,721329463,18907603027]

private def unpackFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, code =>
    if code = 0 then [] else
      (factors[code % 128 - 1]?).getD 0 :: unpackFactors fuel (code / 128)

private def unpackState (code : ℕ) : State :=
  let xs := unpackFactors 9 (code / 16384)
  (code % 64, xs.foldl max 0, 2 ^ (code / 64 % 256), xs)

private def packetCut (s : State) (cursor : ℕ) (cuts : List Accepted)
    (ok : (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : Accepted :=
  ⟨s, verifyPolicyChunk s cuts rowPolicy 0 cursor ok⟩

private abbrev cut (code : ℕ) := packetCut (unpackState code)

private def p0 := cut 0x682070212a96e2 0x2a0000a41181d000074040080000a005026 []
private def p1 := cut 0x120870806d14a3 0x200002b0000880402600009c13018 [p0]
private def p2 := cut 0x290620682132dae2 0x21040000040000100b4000000100201681a []
private def p3 := cut 0x9043470806a5623 0xd0000500000400805002816026 [p2]
private def p4 := cut 0x32062070212a5ae2 0x1101d05c0001700003a0000e81d []
private def p5 := cut 0x9240870806c98a3 0xd000000038040000100a00d026 [p4]
private def p6 := cut 0x3103868224253e4 0x9803807 [p1,p3,p5]
private def p7 := cut 0x240870c06e94a3 0x200502f00e01c0002f0000000400a00e05800007 []
private def p8 := cut 0x63040d24b5464 0x60000401a0060000180b81406600819031 []
private def p9 := cut 0x31820702249d5e4 0x1b03500005c0000300400003031 []
private def p10 := cut 0x3024206035ac5ea1 0x800000003c0000e0100000680c21600005009 []
private def p11 := cut 0x7243440c06b5923 0x440000001001c03005 [p10]
private def p12 := cut 0x38349074319b60 0x8000000602e0000300003001803017 []
private def p13 := cut 0x1c1c0890742bdce0 0xb0060000000b006 []
private def p14 := cut 0xe081c0890742c1ee0 0xb00600c0000401b02c000000080340580b00002c0180b817 []
private def p15 := cut 0x1087240868e1071aa1 0x50000180b80002e0000b81900005c02805 [p12,p13,p14]
private def p16 := cut 0x3426207021ea9c60 0x3c0000f00003c07c0001e0000780e8000100700001a []
private def p17 := cut 0x7821a3840326a5ba1 0x420800d0000340000d007 []
private def p18 := cut 0x191306207021ea6060 0x2203a0000f8000000001202303e0000f8220000880e81d []
private def p19 := cut 0x9831038682243d962 0x1c0001a000068038000340000c016 [p16,p17,p18]
private def p20 := cut 0x18c1038682241d764 0x180002c0180a80002a0500000502604806060080000400040c01001 [p11,p15,p19]
private def cut21 := cut 0x120434708180d2a5 0x20000c00300000c01001025 [p6,p7,p8,p9,p20]
private def p22 := cut 0x1106041153aa1aa1 0x5c1e0000780001e03e0000f401039 []
private def p23 := cut 0xe950404b83223dce0 0xd81700005c1d0410000f82000007c130007c0b3f []
private def p24 := cut 0x18910208a9d76aa39d 0x1142380801011800046000114000440100200000a []
private def p25 := cut 0x8830208a9d0eee01f 0x12c248000941200004908a1200000801010c21842 [p24]
private def p26 := cut 0x39d2a0808322a1f60 0x14228000861300b841 [p25]
private def p27 := cut 0x190e2419550ea19f 0x2681700005c1e00000e0f00280000e0f00283e []
private def p28 := cut 0xe950404b83121dc62 0x3f0020000001702e1041f03e0000f81e83f0000141e8020000fc00001 [p27]
private def cut34 := cut 0x9065c0822a757a3 0x3c00a0000106c001f8000720001c838 [p22,p23,p26,p28]
private def p30 := cut 0x392a08083129da62 0x3801000004000000360ec1a8170740001d0050040001c837 []
private def p31 := cut 0x9060410d2ae5723 0x20e4000070220f0000020000041b837 [p30]
private def p32 := cut 0x9065c0882b11823 0x8380000f4010000020dc000020020dc1b837 []
private def p33 := cut 0x14110620aa70e6631f 0x808c0002303b00e0000380009a0d400005 []
private def p34 := cut 0x4832e041082a9d9a3 0x10720e40003a0820f40100100000800a390000e41c037 [p33]
private def p35 := cut 0xa881a080970625664 0x720e000000200008008010720001c037 [p31,p32,cut34,p34]
private def p36 := cut 0x1518080970675664 0x64004188390000e400038 []
private def p37 := cut 0x91c0809706754e4 0x1c0380000041c0000000041c8391d9b837 []
private def p38 := cut 0x197020868e10253a5 0x1000000001c03706e0001b8000a614c800372000000003906e0dca98cc001b953 [p37]
private def cut47 := cut 0x6081c341012e0d266 0x1c0000720e01b8000000dc1b8000000e41b83706e4008003700000029052 [p35,p36,p38]
private def p40 := cut 0x7182010158a1664 0x140003a00a1441e8320000141e801 []
private def p41 := cut 0x2c2e04108181d3a5 0x1e0500000c80088c0000831 [p40]
private def p42 := cut 0x18201012eb0ee6 0x781401c8000640c41c8010640c41c838 [p41]
private def p43 := cut 0x2a206822425264 0x260060000000c0060020dc1b837 []
private def p44 := cut 0x546022475264 0x98018000540001301f90000c0fc00837 []
private def p45 := cut 0x24086881855125 0x190010620dc000320000041b837 [p43,p44]
private def p46 := cut 0x2470224750e4 0x507e0000080002c0181f83e07e09400025 []
private def p47 := cut 0x1220702249d2e4 0x104a000080000aa0180280000200012837 []
private def p48 := cut 0x182070d0448e66 0x4a0000083706e0000082506e0dc0002506e0000083104a0dc00052 [p45,p46,p47,cut21]
private def cut49 := cut 0x17020868e1030e27 0x2980009e000298520000dc2985215a7100000000a784e [p42,p48,cut47]
private def p50 := cut 0x1203a30729960 0x8014000328070000200000a00019432015 []
private def p51 := cut 0xe8d00106bd862 0x680000500006818c0380000e0003110c000a861 [p50]
private def p52 := cut 0x38050230ebd9a1 0x4062 []
private def p53 := cut 0x1c02210230ec1ba1 0x8000400003605c00063000024310000c618831017 []
private def p54 := cut 0x7468040d0271762 0x60000188310170000000b80002e04430005 [p52,p53]
private def p55 := cut 0x30234420461d623 0x130c20003000000e01400012 [p51,p54]
private def cut56 := cut 0x8040d02e0ce6 0x1d83502e0000b80006a0081b8000000dc29058 [p55]
private def p57 := cut 0xe1e1e588065d262db 0x40000d60200401c000000040000100700e017 []
private def p58 := cut 0x3cb1002083040669bdf 0x3614c00b512da40006900400001068 [p57]
private def p59 := cut 0x79620043034ab9d5d 0x70001c0368000de1bc0006e0000200406e00001c3706d []
private def p60 := cut 0x3c51620041040651e9f 0xd40e8208000001cc038000e40003516a00400001067 []
private def p61 := cut 0xc2060404816143db20 0x170d41c4010000d400833067 [p58,p59,p60]
private def p62 := cut 0x3830c048161495c20 0x5000000350000001d03786f00001c378000dc1bc350020cc00034066 []
private def p63 := cut 0x111620042030e69d9f 0x3b00001401c0000001001c0000002e1a83a87500400001068 []
private def p64 := cut 0x78308048164469dde 0x6a00001c000792001ec3d00001401c000730001e40396a []
private def p65 := cut 0x38308048161489ce0 0x1e03b86e02e0003701700419c00067 [p63,p64]
private def p66 := cut 0x1c18404048161451e60 0x1a8000170101d00b80002e0000b86a0d40140100000400034066 []
private def p67 := cut 0xc9620182030e69d5f 0x1e43e01700005c0280007801401068 []
private def p68 := cut 0xc8a2c402030e5201f 0x280380007801400002 []
private def cut73 := cut 0x28b100208304061dae1 0x680ce0003503c0ce00033866 [p61,p62,p65,p66,p67,p68]
private def p70 := cut 0x22282060a65620 0xfe0001e0680d01f8000000fc0001e0680001a033867 []
private def p71 := cut 0x79108181010a69a1e 0x810002001d041 []
private def p72 := cut 0x281041820a223d95f 0x2081d0410fe0003787e [p71]
private def p73 := cut 0x70a0430a2295a5f 0x28000de0143887e []
private def p74 := cut 0x385020820a2251c9f 0x1f8000810740142087e []
private def p75 := cut 0xd110c080850e79c9e 0x40050000142087f []
private def p76 := cut 0x385020830422699df 0x740001d00010a210028410d00003f868 [p75]
private def p77 := cut 0x88a08181010a1d920 0x1f8000830ea0143a87e0000143f867 [p72,p73,p74,p76]
private def cut91 := cut 0x502083041445461 0xd01f8338660000003407e0fc1980007e0001a03f0660cc00033866 [p70,p77]
private def p79 := cut 0x362409834d5c9d 0x102340008c00022c0008a0f60003d87a []
private def p80 := cut 0x30280851251860 0x890f42140002911021c0004510c1a00007e [p79]
private def p81 := cut 0x181418085121d9a0 0x50e200002871 []
private def p82 := cut 0x7890a041041451c9f 0xe820800010070208680001a03f067 []
private def p83 := cut 0x5040c08085123d920 0x680d01f8340000fc000388680001a033066 [p82]
private def p84 := cut 0x714100851289ae0 0x3f0680d000034067000000028680fc1f800067 []
private def p85 := cut 0x19121420a0e51e1f 0x1f8000740780140000500001434067 []
private def p86 := cut 0x191214304143dadf 0x10a1d01e07e0001f81e0000781fc34067 []
private def p87 := cut 0x714103051265aa0 0xd00003f80010a0001e0680d01f800067 [p85,p86]
private def p88 := cut 0x4850208304141d8e1 0x3407e0fc1980007e0001a03f0660cc00033866 [p83,p84,p87]
private def cut93 := cut 0xa08181010a25422 0xe22184300010c1a0000680cc000000000ce1983e87d [cut91,p80,p81,p88]
private def p90 := cut 0x3c363c214673a619 0x2280408a11402045008 []
private def p91 := cut 0x1e1b1e2410428ce49b 0x2400000001000045008010020000080380000e00003806c42885 [p90]
private def p92 := cut 0x5018404045891e6e15e 0x4c0000008f11c0200008e0002380400810a0000b802 [p91]
private def cut97 := cut 0x3c48516041040651f9f 0x5b0000000004008000000040080380002087e [p92]
private def p94 := cut 0x33442c0913d3219b 0x8a2704a0001362684c88e12823804008 []
private def p95 := cut 0x11061030b0a65920 0xf00003c0fe008000170780080007e []
private def p96 := cut 0x1c0e2c104373df9d 0x1509e []
private def p97 := cut 0x6c8840c0808b0e71f1e 0x8009d [p96]
private def p98 := cut 0x1c28b02083032279edf 0x1b0380000e001ce722000000070da00003891 []
private def p99 := cut 0x441840c0808b0a1dc20 0x3a00a00002a7f0000004286d0740001d00000a0140007f [p97,p98]
private def cut112 := cut 0x28b02083040645761 0x41f93380003605c0107e0001f8000000de05c488020fc0003f067 [p94,p95,p99]
private def p101 := cut 0x1806045851251b60 0x20000000e801c00091 []
private def p102 := cut 0xc2060404585123dc20 0x63000040000106f0000004286f0de000388000fe0080007e [cut97]
private def p103 := cut 0x3830c045851295d20 0x1bc0b8000de0003a0000e81bc0b8910041f80007e []
private def p104 := cut 0xda2122c0873c7239d 0x490450002544a08e000238498922100000d817 []
private def p105 := cut 0xc890a2c2030e5211f 0x810001d03a01700005c1e002 []
private def p106 := cut 0xf070618589326e21e 0x200009811425c0008a00025c4b0070001b40003c []
private def p107 := cut 0x38308185851265da0 0xe0004087f0000000000002e0f01e07f0fe00001002 [p105,p106]
private def p108 := cut 0x2428b0208304061dbe1 0xd6000083f0000fc0000b8751220080009100a000010000041f800067 [p102,p103,p104,p107]
private def cut113 := cut 0x1840c0808b0a25722 0x5c000910e20080007f004000000000fc19c3e87d [cut112,p101,p108]
private def p110 := cut 0xf05020830c3471bdf 0x10000150a001006c0001b00027c00071 []
private def p111 := cut 0xd0318181010a79aa0 0x38000001b40007f [p110]
private def p112 := cut 0x281041820c06697e1 0xda0e80009f082000388020000001d0410fe0003f802 [p111]
private def p113 := cut 0xa0a0420c0689921 0x7500001c00002 []
private def p114 := cut 0xa0a0430c0695861 0x6f0e20003880200010800002 []
private def p115 := cut 0x505020820c0651aa1 0xe820800082008000170741040107e []
private def p116 := cut 0x1840c080851485920 0xe800008000288000170820002087f []
private def p117 := cut 0x1306180851495a20 0x28c378000001c00386f []
private def p118 := cut 0x9830c080851479ba0 0x1720007c0406c00005c000070827b7f []
private def p119 := cut 0x98308181010a699a0 0x28408070000004080001028c03841 []
private def p120 := cut 0x5050208304064d8e1 0x5c1d00002e10401000102208000071040003f802 [p116,p117,p118,p119]
private def cut125 := cut 0x18c08181010a29722 0x41f8000001421fc3f867 [p112,p113,p114,p115,p120]
private def p122 := cut 0x1094060459836c63dc 0x112000040000102240500010a0003a042 []
private def p123 := cut 0x15210e0459b8ed67da 0x14000490080002482280008a0280008a0100002288a000228050a2 []
private def p124 := cut 0xa070604598266e25e 0xa218000001440000000a000028510a40e800048802 [p122,p123]
private def p125 := cut 0x7830c04598266df1e 0xb80012200038800000214000a20e021403802 []
private def p126 := cut 0x7830c045853085d9e 0x388000002340400011a0200b89110c0004307f []
private def p127 := cut 0x9980a2c086063dd5f 0x401c0000003a0071220003f802 [p125,p126]
private def p128 := cut 0x3181808b0a616a2 0x7e00001443002064000010320000c8000860041f80007e0fa0003e831 [p124,p127]
private def p129 := cut 0x240a2c104064d8a1 0x40802 []
private def p130 := cut 0x3181010b0a916e2 0x5c0107e0002140386f0000080007e [p129]
private def p131 := cut 0x385161820c0665c61 0x3e8000fc19c000320fc0003f0000fc19c3e801 []
private def cut136 := cut 0x28b0208304180d5e3 0xce0003e87d0000003e8000fc19c0083140000400039 [cut113,p128,p130,cut125,p131]
private def p133 := cut 0xf0214c1328b9edc 0x2204381f0000005381f14c0004408703e000000a703e29804086 []
private def p134 := cut 0x6a3cc13373625a 0x11607c450001400004581f114020000080380000e07b []
private def p135 := cut 0x1a1e04c13286e05c 0x7c00000000114040080002303d0000f62243d085 [p134]
private def p136 := cut 0x133014086143da5f 0xe81a0000320fc0004300010c1a00007f0d00003407e [p133,p135]
private def cut141 := cut 0x71418085304da20 0x1a0190320000000007400a1a0340000d00c83f066 [p136]
private def p138 := cut 0x70a1820c1465961 0x7d0001f8338660000001907e0fc1980007e0ce1983e801 []
private def p139 := cut 0x50c08181010a1d7a2 0x19c330000fa1f4000000fa000338660020c400001 [p138]
private def p140 := cut 0x5020830418292e3 0x1f8000680fc1983307d0001f418839 [cut93,cut141,p139]
private def p141 := cut 0x481010b0a253e2 0x1508041b8000fc0003787e0fc19d1b837 []
private def p142 := cut 0x1414104484d5a1 0x1a0340680001a000000000208190320000c81907e []
private def p143 := cut 0xa0a0820c481d8a1 0x28000002080287e []
private def p144 := cut 0xa2c10418912a3 0x400000040680001a0330000001a03f07e0cc0001907e0020c41b837 [p141,p142,p143]
private def cut149 := cut 0xc081810116151a4 0x106e14c0003906e0dc000a5 [p140,p144,cut136]
private def p146 := cut 0x6e103020214ea4 0xab0000041b85a0000040007e0fc0dc1b85a []
private def p147 := cut 0x200410608dcd65 0x1b8aa0000dc2d0a9 [p146]
private def p148 := cut 0x2c8010904da5 0x210000040000b8020fc0dc0003715a000560a9 []
private def p149 := cut 0x45280c80f347a09d 0x4000010020040000f22c43a00000e2c0010ae []
private def p150 := cut 0x190021821f143d961 0x34017160000580ae0000085706700019c57800000000010ae0d01a033866 [p149]
private def p151 := cut 0x1f0818090160d324 0x3700019c578000002c0010ae0d01a0578660cc0003e8ad [p150]
private def p152 := cut 0xa2c4008606616e1 0x1c44300002e1b80b80000e1a93887100400001066 []
private def p153 := cut 0xb0b2004106080d4e3 0x1a0338660fa1f4000000ce8040000206e0001b837 [p152,cut73]
private def p154 := cut 0x40c0809016590a4 0xce1990080000a2180006606e000528000000dc1b8ad [p153]
private def cut159 := cut 0x818101202cd26 0x1640000003715a2b4000a9 [p147,p148,p151,p154,cut149]
private def p156 := cut 0x72c7c2268671c1f 0x362f40001b41df0000002f80b80002e0005e8bc0002f00b86a []
private def p157 := cut 0x4a60820f85061dce0 0x18000040807000000050bc00e300600bf []
private def p158 := cut 0x30a7c4044c25821 0x1f8000020fc0006000010201c5f867 [p157]
private def p159 := cut 0x3a60820f85064dd60 0xc80001717e304010320000c83f0000641f80007e []
private def p160 := cut 0xa7c40418992a3 0x320000080000000e2fc010320fc004000670028b370000dc2984e [p158,p159]
private def cut165 := cut 0x820301207cda6 0x5a000000028000ce2ec5d0001741685c8b8 [p156,p160]
private def p162 := cut 0x468e10e0b27 0x5a0b20002d0000b41642c057 []
private def p163 := cut 0x804012f08d66 0x2785d0000081b8000020dc2ea5a []
private def p164 := cut 0x2e0410d1080ca7 0x2f8000020e00005e0020dc1b857 [p163,cut56]
private def p165 := cut 0x1038682025cae8 0x2c85600015c0005c0b41602d856 [p162,p164,cut49]
private def cut166 := cut 0xd810d0c387eb 0x5b8001882dc618c3000000000c21722e4000a91702dc000b716c0005a8b4 [p165,cut159,cut165]
private def cut167 := packetCut (44,71,268435456,[13,19,43,61,71]) 0x2d45a0b3 [cut166]
private def cut168 := packetCut (40,257,35184372088832,[61,103,127,151,191,257]) 0 []
private def cut169 := packetCut (40,383,2251799813685248,[43,61,103,127,151,191,383]) 0 []
private def cut170 := packetCut (41,191,4398046511104,[43,61,103,113,127,191]) 0 []

theorem closed_44_71_0_268435456_13_19_43_61_71 : MathFleet.W114.Derives 44 71 0 268435456 {13,19,43,61,71} := by
  have hs : Valid 44 71 268435456 [13,19,43,61,71] := cut167.proof
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_257_0_35184372088832_61_103_127_151_191_257 : MathFleet.W114.Derives 40 257 0 35184372088832 {61,103,127,151,191,257} := by
  have hs : Valid 40 257 35184372088832 [61,103,127,151,191,257] := cut168.proof
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_383_0_2251799813685248_43_61_103_127_151_191_383 : MathFleet.W114.Derives 40 383 0 2251799813685248 {43,61,103,127,151,191,383} := by
  have hs : Valid 40 383 2251799813685248 [43,61,103,127,151,191,383] := cut169.proof
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_41_191_0_4398046511104_43_61_103_113_127_191 : MathFleet.W114.Derives 41 191 0 4398046511104 {43,61,103,113,127,191} := by
  have hs : Valid 41 191 4398046511104 [43,61,103,113,127,191] := cut170.proof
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

/- Decode sparse integer price data for the 43 to 47 certificate. -/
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

private abbrev rankWord := Bytes.word
private abbrev rankBranch := Bytes.branch

/- Recorded cutoff ranks for the positive rows, explicit price vectors and the
exceptional zero rows. Every resulting price and edge passes the same checker. -/
private def ranks : Bytes :=
  (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0xfe5489496815849342194418e022004700) (rankWord 0x3341cc832a)) (rankWord 0x4e646bd382)) (rankBranch (rankWord 0xfec4f517747cd0a74e6c1468813) (rankWord 0x1095120c18111f46551514c21))) (rankBranch (rankBranch (rankWord 0x13f81fc07e88f407c41f013bc3ee1f985e50f88ae11b6c1da175c3d607381c613145c317004be0ef46ba0ee4391163848d061c18419f867d15e847805bc4661590663198075f25687590d607470d18b10) (rankWord 0x4d9271818d516d15a3564451)) (rankBranch (rankWord 0) (rankWord 0x43894d6)))) (rankBranch (rankBranch (rankBranch (rankWord 0x7c85f007b85eb0f9c8e51f907e10f6dcd0333c1ce07347c8231c9c62240c3d3410b03) (rankWord 0x4e0511)) (rankBranch (rankWord 0x13c4184) (rankWord 0x5d60750508))) (rankBranch (rankBranch (rankWord 0x5c61910126) (rankWord 0x13fdbe8239c678)) (rankBranch (rankWord 0x1b794a84a9c518) (rankWord 0x3d7))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x3728c14) (rankWord 0x50453f)) (rankWord 0)) (rankBranch (rankWord 0x6b1) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x1efc9ba1ae5035) (rankWord 0)) (rankBranch (rankWord 0x1c8) (rankWord 0x12c7)))) (rankBranch (rankBranch (rankBranch (rankWord 0x4e9478c596) (rankWord 0)) (rankBranch (rankWord 0x40f871f) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x47d9769) (rankWord 0x5b4c558615d256)) (rankBranch (rankWord 0) (rankWord 0x460107)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1a892e206660d544180454112) (rankWord 0)) (rankWord 0)) (rankBranch (rankWord 0x1346) (rankWord 0x7e86a25a54b9415fc57e118502d))) (rankBranch (rankBranch (rankWord 0x26d09b306c89a912a03a5126438e21fcb65352454420e883920e013704d843514b452910a03270c8461e0460117105831518484111434800) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x3eb)))) (rankBranch (rankBranch (rankBranch (rankWord 0x86e50b8) (rankWord 0x841)) (rankBranch (rankWord 0xf3d386) (rankWord 0x18c0cec100))) (rankBranch (rankBranch (rankWord 0x5e40f8c1e2174c1d13ef8ebd06f0bb732d8cb52ad08b329f097b2d7831a) (rankWord 0x11f1)) (rankBranch (rankWord 0) (rankWord 0xce4106))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x42fc1b20e988a205a835e) (rankWord 0x11c22e8068d25cd017)) (rankWord 0x9cc)) (rankBranch (rankWord 0x3e60f0c5c241e101b) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x63d38a) (rankWord 0x493162d36f)) (rankBranch (rankWord 0xca3166c598) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x8d707584c207009b516d03b316c84af0eb87ad22b06ab06985a30648491064018f0e3858d05a47632188f5d3150148050444034fc13e14ec33a40a5428049460e343140b30284081018404040c1020c04100) (rankWord 0)) (rankBranch (rankWord 0x47d45c5) (rankWord 0x13bd))) (rankBranch (rankBranch (rankWord 0x135c6d20ef4cb932d43b141b8e6d2db072b) (rankWord 0x150)) (rankBranch (rankWord 0) (rankWord 0x8c422d91984d60424))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x163d44ec706) (rankWord 0xd64158)) (rankWord 0x2cfcb3e)) (rankBranch (rankWord 0x3b6) (rankWord 0x107a))) (rankBranch (rankBranch (rankWord 0x4ac117) (rankWord 0x594195c726)) (rankBranch (rankWord 0x1ba41e812c842b) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1f901df13785da067469c4a48d8d4631028) (rankWord 0)) (rankBranch (rankWord 0x1f933a48e80f9cae61e10136) (rankWord 0x2e0086e21b412a))) (rankBranch (rankBranch (rankWord 0x237c37c256914e453504c4d2c449) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x5d1))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x436) (rankWord 0x51b)) (rankWord 0)) (rankBranch (rankWord 0x195c118) (rankWord 0))) (rankBranch (rankBranch (rankWord 0xdd64b5548c4a2c18a1a1c18319fc77c04b042b109c124188031f206c11a0454112044440d0c14704) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x5d8b68)))) (rankBranch (rankBranch (rankBranch (rankWord 0x13b45db17681d7) (rankWord 0x3f01bac3c646504891945b28)) (rankBranch (rankWord 0x2b691a0) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x7e50c52f10140) (rankWord 0x7ea)) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1a3) (rankWord 0x1260384160c47c157c72b)) (rankWord 0x10ae40e9103)) (rankBranch (rankWord 0x580d3f) (rankWord 0x49ad01b))) (rankBranch (rankBranch (rankWord 0x10f243a84aa169878b120848105f0579056c5580d4c64318a8329) (rankWord 0x8dd49f137b)) (rankBranch (rankWord 0x3e2) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x13c) (rankWord 0x4d0725)) (rankBranch (rankWord 0x834247010f) (rankWord 0x1ff0514435))) (rankBranch (rankBranch (rankWord 0x70c1c212f85bc1aec5ba2248116) (rankWord 0x117c)) (rankBranch (rankWord 0x1129) (rankWord 0x1312))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x8fb17c86f133b89ed1bb01de2734bcc0f2cc973a4419011cc17215c484220d412e18a4428) (rankWord 0)) (rankWord 0x8f5)) (rankBranch (rankWord 0x7ac85f) (rankWord 0x187f))) (rankBranch (rankBranch (rankWord 0x3185020804) (rankWord 0x12de5f74db3a2b9bad4e59244)) (rankBranch (rankWord 0x30a9229) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x17f45f713d81f517c03ef17b85e5074c4d113403cf07384cd13304cb13281c907203c717184c513081be16f06af16b85ad06a81a712985a21a7c894124878e1e30a88461c78616145840e0c182120447f05f847d15e437815dc5762490723047811d047031b14685191060417) (rankWord 0)) (rankBranch (rankWord 0x1a10829) (rankWord 0x1b90160))) (rankBranch (rankBranch (rankWord 0x6ef143450a) (rankWord 0x14c1)) (rankBranch (rankWord 0) (rankWord 0x548c81e)))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x124048831f046c11a0458606)) (rankWord 0x1a54315)) (rankBranch (rankWord 0x59894240ac423) (rankWord 0x1170129446d319))) (rankBranch (rankBranch (rankWord 0x2b60ace07341c8131c4c617044be12f44ba06e41b506d04b30ec86ab1aa85a912681991250193064868d16306881a1c1861a0447e19f487c1dec7751dd067305c456e15984631d5865525507533c492095420403) (rankWord 0x25c835a)) (rankBranch (rankWord 0x109f) (rankWord 0x1ff538c)))) (rankBranch (rankBranch (rankBranch (rankWord 0x4f007ac4ea0f7c3d61b546d4074c1c8131c1c307081c10f005bf1ad88ad32545941a2877c058015f057845d0d70455054c74f153844a251444221046401cf8c3820dcd2c28ac10a) (rankWord 0x7c7)) (rankBranch (rankWord 0x698377) (rankWord 0x5ee))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x650)) (rankBranch (rankWord 0x470203c10e) (rankWord 0x17d))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1fd) (rankWord 0x6e0166493c04c0628049830d)) (rankWord 0x10ec07a04dc07043bb)) (rankBranch (rankWord 0x2eac13a) (rankWord 0xfc488d))) (rankBranch (rankBranch (rankWord 0x69039b059c360291810b) (rankWord 0)) (rankBranch (rankWord 0x1236) (rankWord 0xfa4bb80a3097a2999365)))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x7b0e40)) (rankBranch (rankWord 0x10cc) (rankWord 0x2a6817705d1823))) (rankBranch (rankBranch (rankWord 0x10d) (rankWord 0x6f21580452)) (rankBranch (rankWord 0x57d4cf4438017f) (rankWord 0)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x6f3) (rankWord 0x464062f)) (rankWord 0x43a90e9)) (rankBranch (rankWord 0xfc049c) (rankWord 0x3c256a551d))) (rankBranch (rankBranch (rankWord 0xffc4fd13f04fb13e44f807dc1f213c45ee1bac6ea17a4ee31f885e10f804de13744dc13684d907604d42f4c6d217443d0273c8ce) (rankWord 0x4534533)) (rankBranch (rankWord 0x7fc6fc13e84f913e01f713d81f317c03ef17b85e0176c3da1f3c1ce172c3ca131c4c206f81a4068c1a20e845a02e7059b0e647971a5868e163438c1a2ca8a06244860e1447b0de857705d417419cc66a0da4462157815c19205470d0c73b14e8339103c501) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0xe68a6f) (rankWord 0)) (rankBranch (rankWord 0x7606b51ebc5410c9cd20) (rankWord 0x4d2890c))) (rankBranch (rankBranch (rankWord 0x5ff07f87fa17e03f70f288c9069c1a4168869a1e603970e38788120486c11945632d7485c1d3434c20f813914d833504d0732044811114341091810703) (rankWord 0x5e0463c521)) (rankBranch (rankWord 0xf104ac) (rankWord 0x14fe))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x730)) (rankWord 0xcaa)) (rankBranch (rankWord 0x4bcd0f2063d169) (rankWord 0x1eed1a1114812d10691094811503))) (rankBranch (rankBranch (rankWord 0x2b586d5) (rankWord 0x1d03)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0x705) (rankWord 0)) (rankBranch (rankWord 0x2e01032) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x7f41fcc1a81e884a0067849c1a60595164456a19a49662194764198c53114b0125108c322) (rankWord 0xeb519e415811a)) (rankBranch (rankWord 0) (rankWord 0x1f8c7b4257c450))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1260354) (rankWord 0x20d)) (rankWord 0x595)) (rankBranch (rankWord 0x1b1c5bf1a80a58) (rankWord 0x23685cd))) (rankBranch (rankBranch (rankWord 0x32d4d6d05b046b05a816905a0467159856505904630588461117c55c156c55a1564358055c15605544530d484500d3c64e1934831) (rankWord 0x1f71a0c1720db034c)) (rankBranch (rankWord 0x2704cac2574804) (rankWord 0x1cb246952a4)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1ff07f06fb07e84f913e01f613d41f413cc3ec1b9c5e61b946e4078c4e21f6c5da16dc1b506d03b306b87a8168c6a2068449d0e5ca90063c98e2e3498a2224588121017e05f457c05d447405cc66d0dac16a2598765198876129688561d54154054c352114034f0d0413c14e863910dc52c18a8829) (rankWord 0x1b34aac351)) (rankBranch (rankWord 0x4fc08cc332cb99) (rankWord 0x16a855e15141211074513))) (rankBranch (rankBranch (rankWord 0x1539) (rankWord 0)) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1c616892a14e81252) (rankWord 0x45e)) (rankWord 0x15b)) (rankBranch (rankWord 0xb4d044810d) (rankWord 0x798869))) (rankBranch (rankBranch (rankWord 0x5e713984e413843e0177c5da07646cf0f381cd13301ca13245c30ef47b916e06b41acc5b212c43b00ebc6ae06b41ac0eac3aa0d0414004fc33e14dc5360cd47345485e20407c11e107430f1c3810d102c102) (rankWord 0x195044830fc51e)) (rankBranch (rankWord 0x22e81a1128079a) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x2fb03d9) (rankWord 0x425c905)) (rankBranch (rankWord 0x452) (rankWord 0x1dc1e24186))) (rankBranch (rankBranch (rankWord 0xdb126c0b924101034) (rankWord 0x750)) (rankBranch (rankWord 0x117e) (rankWord 0x3fcd1ce)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1364654) (rankWord 0x14e83398128)) (rankWord 0x52e41a2)) (rankBranch (rankWord 0x4c3) (rankWord 0x46a1679))) (rankBranch (rankBranch (rankWord 0x6bd0ee0aac129c1a4128c89316484902dc8963) (rankWord 0x2b8065e0568a0b)) (rankBranch (rankWord 0x1c517085b70ed88a90d44350) (rankWord 0x11f9)))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x10c3)) (rankWord 0)) (rankBranch (rankBranch (rankWord 0x6f707d84f417c81f107c04ef13b44ec0fac3ea1b9c3e617945e40598656055064b152814618e01371cb432c) (rankWord 0)) (rankBranch (rankWord 0xce100d) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x1089)) (rankWord 0x7f71f988c61ec887c)) (rankBranch (rankWord 0x1ff1b1469e0548121) (rankWord 0x262))) (rankBranch (rankBranch (rankWord 0x2bbcbd907604d60f544d20f444b206c48aa0ea46a3068459f18a07121444310) (rankWord 0)) (rankBranch (rankWord 0x59c0895100) (rankWord 0x163)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1bfc7e4) (rankWord 0)) (rankBranch (rankWord 0x1cd42b017f) (rankWord 0x12e306b8137))) (rankBranch (rankBranch (rankWord 0x47087a15671e6f4579a5d155c55211208400cf813c18d83312898325048c61f) (rankWord 0x4bc22a8b6d)) (rankBranch (rankWord 0xb3e10f053318bc42904905221084316102c506) (rankWord 0x3dd))))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1e8) (rankWord 0)) (rankWord 0)) (rankBranch (rankWord 0x1b616a07524829109) (rankWord 0x4a6))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x6b80e08f800528446)) (rankBranch (rankWord 0x6e81274b6e) (rankWord 0xf61064)))) (rankBranch (rankBranch (rankBranch (rankWord 0x8f119ec3651590a0d) (rankWord 0)) (rankBranch (rankWord 0x38f) (rankWord 0x15d6))) (rankBranch (rankBranch (rankWord 0x23013a5) (rankWord 0x6887590d6013e)) (rankBranch (rankWord 0x13241440cdc3241808401) (rankWord 0x17ac3dd))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x10cf) (rankWord 0xd88108)) (rankWord 0x4b9)) (rankBranch (rankWord 0x4228825) (rankWord 0x9fd43603cc))) (rankBranch (rankBranch (rankWord 0x61c56c) (rankWord 0x187)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x5fe4a90195222d78a062418825dd67645cc433)) (rankBranch (rankWord 0x171816d0d9c766) (rankWord 0x362))) (rankBranch (rankBranch (rankWord 0x170d20d) (rankWord 0x10b5)) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x1091)) (rankWord 0x1fe57830d20b35)) (rankBranch (rankWord 0x13ba0631062) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x7c84f11b9cfa92aa0a9b1e68195164898c2e24888221c1861214183060077f15e465b194c4520d4444f153044a152014018f452a48a4f281c9c526047c41e1074519) (rankWord 0x577)) (rankBranch (rankWord 0) (rankWord 0x80c)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1aec5af) (rankWord 0x17b)) (rankBranch (rankWord 0x723) (rankWord 0x106d))) (rankBranch (rankBranch (rankWord 0x2ea81a916944a4066449616445901d9095f) (rankWord 0)) (rankBranch (rankWord 0xb11) (rankWord 0x11dd635847c))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x703) (rankWord 0x3db)) (rankWord 0x375)) (rankBranch (rankWord 0x8a53cbd72e) (rankWord 0x10a4))) (rankBranch (rankBranch (rankWord 0x2bfd2bd96f01bb12d44b41ecc5ac7eacfaa384cd12) (rankWord 0x12a017a053cd4a4124916)) (rankBranch (rankWord 0x1f9c4df07741be) (rankWord 0x7ec)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1e613941e4078c4e20f845e0077c4de07743dc0f001bd12f04bb) (rankWord 0x274)) (rankBranch (rankWord 0) (rankWord 0x10fa))) (rankBranch (rankBranch (rankWord 0x7c44f01fb49eb27a84e6078c4d313489c426f47a231f887405a07560544450053873d04f043a0ce4109040c402) (rankWord 0x7bc3310c5830c)) (rankBranch (rankWord 0xfb4) (rankWord 0x1425))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1c8131c3b60e8977f29f9c552d4c7361cbcb19285c103) (rankWord 0x661)) (rankWord 0x10fe22ed3aa0c88c0f)) (rankBranch (rankWord 0x1e019c814f19006344458115) (rankWord 0x11f344bd52e))) (rankBranch (rankBranch (rankWord 0x4ff17e86f613d01ee13b44ec17a07dc1f6c1d0133c1ce07344cc131c7c117006bf16f83bd22d01b212c44b01aacaaa26947a4128859c1668599063c58b1e18a801df487c15cc47111c0463058846115647581d5c654214c752113014b1128546150c34228f8a3d20f083b04e853710d833514d013310c813110c032f04b842c14a03271094620147c31e107031b1c684180458612144450d04281090c20802) (rankWord 0x1a82220148)) (rankBranch (rankWord 0xbc7) (rankWord 0x13b)))) (rankBranch (rankBranch (rankBranch (rankWord 0x7d41f117b46e8138c4e017245c806b88951a4098f31a0166158495a2964a143c04100) (rankWord 0x6d2)) (rankBranch (rankWord 0x12ac188061c185060c78005ec17919c816d218c33d) (rankWord 0x1cc0628489))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x6d64244182)) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1f3) (rankWord 0x4d4d10a)) (rankWord 0x2618a3c)) (rankBranch (rankWord 0x5b4066c395162417f193c648) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x25b096b0584c60397c141110063904dc63218b06180454d10203ca04240c100) (rankWord 0x2384b9b364d029)) (rankBranch (rankWord 0x53614c460a) (rankWord 0x10c412a)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1ed81a11a7819b12681961a505860594464158415c0d6c8592150e532148b51854164f10f010e) (rankWord 0x558)) (rankBranch (rankWord 0x4e3417111c016f19b454c) (rankWord 0x1a4c5924591027))) (rankBranch (rankBranch (rankWord 0xee911e44780dacd515d4174f4d3904d) (rankWord 0)) (rankBranch (rankWord 0x13c8) (rankWord 0x1fe)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x7f681d91ae52b066bc17e21e48704860510)) (rankWord 0x238d806)) (rankBranch (rankWord 0x10d0301) (rankWord 0x460927c35ec1650501631))) (rankBranch (rankBranch (rankWord 0x18f816c45b00698785) (rankWord 0x1d7071105b)) (rankBranch (rankWord 0xed439c0c49002) (rankWord 0x1af814c)))) (rankBranch (rankBranch (rankBranch (rankWord 0xed732d854a) (rankWord 0x5191163)) (rankBranch (rankWord 0) (rankWord 0x4fb450c626))) (rankBranch (rankBranch (rankWord 0xff85fd17e86f91fe12ee1fb49e40f8cb9f2a0848005e85770dd885a2160454114c5501d34d4c392c74a24bc92e04b45141448111182c109) (rankWord 0x1bc194064f)) (rankBranch (rankWord 0x69013f) (rankWord 0x5b410b480b1420106))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x7260194123418c12247881218882060417f0df817d1ddcf7691c567011b846c0dac14c15246320c58112143c50e) (rankWord 0x1269)) (rankWord 0)) (rankWord 0)) (rankBranch (rankBranch (rankWord 0x12f5) (rankWord 0xf3c3b90dfcd4b252453a)) (rankBranch (rankWord 0x6b9) (rankWord 0x1fbd0bf069d07a)))) (rankBranch (rankBranch (rankBranch (rankWord 0x19019c4759) (rankWord 0x5e12a5c16a)) (rankBranch (rankWord 0x5c20690168) (rankWord 0x343))) (rankWord 0)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x7a3) (rankWord 0x128)) (rankWord 0x1f2041c505040c402)) (rankBranch (rankWord 0x13e5350c705) (rankWord 0x1220130))) (rankBranch (rankBranch (rankWord 0x105f5d7415b05641581950150113c44204e443404cc13210c443010bc42e0cb412c10ac42a10a0127109441c14643150c24a071c0c702) (rankWord 0x5bd142f)) (rankBranch (rankWord 0x37c) (rankWord 0x23c84b11a24406)))) (rankBranch (rankBranch (rankBranch (rankWord 0x67a21e036c24e0a12) (rankWord 0)) (rankBranch (rankWord 0x2a8847f) (rankWord 0x984))) (rankBranch (rankBranch (rankWord 0x1388) (rankWord 0)) (rankBranch (rankWord 0x52b) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x60f) (rankWord 0x5d596b)) (rankWord 0)) (rankBranch (rankWord 0x4f8) (rankWord 0))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x1d30ee8598)) (rankBranch (rankWord 0x1e6d296) (rankWord 0x172c1c306fc4bd06f05950651005)))) (rankBranch (rankBranch (rankBranch (rankWord 0x4e9) (rankWord 0xa3a)) (rankBranch (rankWord 0x10d462e189c326107c717) (rankWord 0x45e8876))) (rankBranch (rankBranch (rankWord 0x1bd017a2125005) (rankWord 0x1eb05f10390871418)) (rankBranch (rankWord 0) (rankWord 0x1cf4d20847)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x7941e3) (rankWord 0)) (rankWord 0x396047011a)) (rankBranch (rankWord 0x404de125c44c10) (rankWord 0x17d41ee))) (rankBranch (rankBranch (rankWord 0x23b48e707981e51b88198065c4960e5418215ec16305884610d8015f057815d157035b0d6815905604570d58155115015305487460d14544150c3420d041021004100) (rankWord 0x2b481ad1680772)) (rankBranch (rankWord 0x8ec1f941da06f44b81ed81b222c03af12b44ac12ac4a2067819b06684991e60197064c792124418f1e3418a061c584060448005f817811dc6720594464058c4621184358313c14e05301450d0c14014f843d04f053a10e05360cd453404c042f0cb810f103810d04306070c18505) (rankWord 0x9d3)))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x7d84e60f8c3c1)) (rankBranch (rankWord 0x5ffc3fc1fe43f507d07f20fc41d6074c3d107381cd13303cb07281c90f203c712e84b912dc4b60ed43ae2a841a0126c5980648590063c48e163038b062848916184850e1038305c856f05b416c15a4664158c35728f093b) (rankWord 0x187))) (rankBranch (rankWord 0) (rankBranch (rankWord 0x438) (rankWord 0x3a6))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0xa9884d) (rankWord 0)) (rankWord 0x10d94f3c33d)) (rankBranch (rankWord 0x4fe8b3e) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x5ff07f84fc0fec4f717c81f01ba41e213803df17789db1f686d91b605d70f248a012745980658495164458c062c7820df497419cc76d19b015305484510d4014f053834d053014b1d0c3420d04640345c4161c54c11) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x801)))) (rankBranch (rankBranch (rankBranch (rankWord 0x7a91aa01a2) (rankWord 0)) (rankBranch (rankWord 0x19ef43b83cf12d54864214755) (rankWord 0x138c4e2465058c))) (rankBranch (rankBranch (rankWord 0x7fc8f91be06f71bd8aaf1258594164cc8c362011704584130c3860d) (rankWord 0)) (rankWord 0)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x909) (rankWord 0x3d3)) (rankWord 0)) (rankBranch (rankWord 0x184) (rankWord 0x1bb0ddcb0d))) (rankBranch (rankBranch (rankWord 0x4fe13e43f60fc05eb236c9d62f24cc82700abf1ef83b91edc1b612d41b012bc3ad06b01aa0ea41a8129c79c0e6c39a12604971e2058719f017b11e81762d9c9640d8c44e05348470518544290c3422d0484004c012f04b432c18ac11d185c5161848b11244060f1030505) (rankWord 0x452)) (rankBranch (rankWord 0) (rankWord 0x852)))) (rankBranch (rankBranch (rankBranch (rankWord 0x4e307608c92e9099a266104d111453e) (rankWord 0)) (rankBranch (rankWord 0x51883f047411a045c312202c109101c306) (rankWord 0x4fb))) (rankBranch (rankBranch (rankWord 0x57205c046f0598165118c5600d7c55e1d3c84818d412d14986191460113042c703) (rankWord 0)) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x67b) (rankWord 0x190)) (rankWord 0x477c9ab)) (rankBranch (rankWord 0x1f01112) (rankWord 0x1e5))) (rankBranch (rankBranch (rankWord 0x15fc128) (rankWord 0x311c1296050309)) (rankBranch (rankWord 0) (rankWord 0x83e)))) (rankBranch (rankBranch (rankBranch (rankWord 0x5ef17b87ec0fac4e91f987e5138c7e22f847e02f50cd307384cd13306c9131c4c613101c006fc4be0ef41bc26d47b406b84ad06b06a92ea08a73294da4) (rankWord 0)) (rankWord 0)) (rankBranch (rankBranch (rankWord 0x2ff4af817844d306bc4ae06b43ac168c1a2128439e066c19a0e64198065c3960e5418b122868506101830e0837e2dddb263094c24106450e0420603) (rankWord 0x1004400)) (rankBranch (rankWord 0x14bf52e9198) (rankWord 0x1432)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x12f936f29b016b)) (rankWord 0x17f01b6d7d2a3449b90ee0a1f)) (rankBranch (rankWord 0) (rankWord 0x621))) (rankBranch (rankBranch (rankWord 0xaf813741b506c81b116c06a41a8cb89) (rankWord 0x8bc)) (rankBranch (rankWord 0x6a458e110cc3d) (rankWord 0x64c)))) (rankBranch (rankBranch (rankBranch (rankWord 0x75525e) (rankWord 0x562)) (rankBranch (rankWord 0x1fc07e84f907e07f207b81dd076c5d9075c6d0173c1ce17301944618c851e10a6b158055f0568158194874f053864a1d25448251c34104ec13a18b81261894924588d622488011f046c1191858114044c4121c3830d) (rankWord 0x12ea))) (rankBranch (rankBranch (rankWord 0x6ff07e83f907e01f71bc41f01fa86e907908ce13348cc) (rankWord 0x5f043a)) (rankBranch (rankWord 0x171917e) (rankWord 0x1bd85f417105c126d544e))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x17608ad46a44a5065848005f487619d476b0544150053c14e1934625) (rankWord 0x8c91b08104)) (rankWord 0x12dd)) (rankBranch (rankWord 0x1103) (rankWord 0x11d84a9c83f))) (rankBranch (rankBranch (rankWord 0x11fd) (rankWord 0x7e41e52f3c37d)) (rankBranch (rankWord 0x46ad4aa) (rankWord 0x4449311)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1030502) (rankWord 0x125e)) (rankBranch (rankWord 0x7f5092) (rankWord 0x1435))) (rankBranch (rankBranch (rankWord 0xfc34e1e1218480518) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x956)))))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1918523) (rankWord 0x1e407883a541a0606)) (rankWord 0x2ea87a9)) (rankBranch (rankWord 0x438c9e20f0148c062847b0da445d10d8122) (rankWord 0x3e94245190))) (rankBranch (rankBranch (rankWord 0x4bd3c60117044c311043870c1414304) (rankWord 0xec86ad06301880610317)) (rankBranch (rankWord 0x271d09c06681530d3832e2c94b16) (rankWord 0x81a)))) (rankBranch (rankBranch (rankBranch (rankWord 0x6be261c483060818011fc37a19e417805d44740da866911a04670598165119015e11743561954347111453f18f813d14dc33110b4a222884920247cb1e207461704545120444410) (rankWord 0x1fa3ba435c)) (rankBranch (rankWord 0x8d842ec886) (rankWord 0x1608))) (rankBranch (rankBranch (rankWord 0x12b46a3) (rankWord 0x37b03d90dc014b0d18400)) (rankBranch (rankWord 0x1219) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x413012e) (rankWord 0xff08ed26a87a922a069f058435d054c11d)) (rankWord 0)) (rankWord 0)) (rankBranch (rankBranch (rankWord 0x4f4166438519f87730dc81681198365196034d15289400cfca3e04e813914d432d1cb06281c94522048041f0454114104c312) (rankWord 0x198)) (rankBranch (rankWord 0x15d) (rankWord 0x45e5078)))) (rankBranch (rankBranch (rankWord 0) (rankBranch (rankWord 0) (rankWord 0xd6a))) (rankBranch (rankBranch (rankWord 0x6db46a8193) (rankWord 0x17c11ec17a05e4571)) (rankBranch (rankWord 0x7188ba0c7410d) (rankWord 0)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x357105b) (rankWord 0x415)) (rankWord 0x1b8169c61c)) (rankBranch (rankWord 0x8e8074106c1cb041d) (rankWord 0x69d17b19e837914f413a))) (rankBranch (rankBranch (rankWord 0x7ff1fdc1f607d45f30fc86ed073c1cd072c4ca07241c713183c51b101c307044c00efc1be06f43bc06e83b71ad83b51ed07b31e981a506905a20e8449d0e606951e5019326489911e408841dccb090420304180c5021004400) (rankWord 0x6f3733d2ce)) (rankBranch (rankWord 0) (rankWord 0x2718e92)))) (rankBranch (rankBranch (rankBranch (rankWord 0x17750ca53244845450c13) (rankWord 0x126)) (rankBranch (rankWord 0x4ba1da8112) (rankWord 0xe7c40d4826))) (rankBranch (rankBranch (rankWord 0x68111b07641180155194454f) (rankWord 0x33a)) (rankBranch (rankWord 0x4a84fa0) (rankWord 0x5f907cc3cf))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x7fd) (rankWord 0x7d8)) (rankWord 0)) (rankBranch (rankWord 0x19f44450d00428) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x1e6078c1d2) (rankWord 0x3fe)) (rankBranch (rankWord 0xb8d) (rankWord 0x184b)))) (rankBranch (rankBranch (rankBranch (rankWord 0x43b07e5076c1da0f64ad0273cec22f045be16a81a906a03a706981a50e903a306881a10e8019f067839d0e7039b493494c112853f28f8117) (rankWord 0)) (rankBranch (rankWord 0x3d112bc816) (rankWord 0))) (rankBranch (rankBranch (rankWord 0xffc1fe07f43fc13e81f917d83f50fd01f017b43ec27a05d7134cdcd27303cb2ed83b00ea01a706988a4168c4a2267069b3a68c99466069729f4d7829dd009) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x4058409))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1114330) (rankWord 0)) (rankWord 0x4a6c5694149129)) (rankBranch (rankWord 0x58958bc1297480505) (rankWord 0x640159))) (rankBranch (rankBranch (rankWord 0x1ff03fb33cc6f20fc45ed0fb04ea07944e4078c4e207841e00f7c5de17741c313003bf1ee87b922dd2b306c45ae3a901a3068439e327019b165068f2e30b8b22281801de0477218855f11788592960157114564d3530a4b) (rankWord 0x11f547d052e)) (rankBranch (rankWord 0x56d419d) (rankWord 0x33701be4261009)))) (rankBranch (rankBranch (rankBranch (rankWord 0x4ff07f41f81bd01f11bb48e80f9c7df0f788d206f81bc06d45b006b08a42e8449f127019a165c5951624488061858221f83681d98554213ca490d2012c14a452618903222458715) (rankWord 0xaba)) (rankBranch (rankWord 0x27d46ec078cc57254c3521d2863a04e413404b832b2c60817) (rankWord 0x45c4f37))) (rankBranch (rankBranch (rankWord 0x1970c70606) (rankWord 0xe90162193944c)) (rankBranch (rankWord 0x1236) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1288570) (rankWord 0x2758cce49d4565)) (rankWord 0)) (rankBranch (rankWord 0xf4cb04) (rankWord 0x19f1))) (rankBranch (rankBranch (rankWord 0x10fb3fe81f917d04d005009340cbc42d10b03270498122108451a1c64718) (rankWord 0x4b2cfca4ac45a506245820e046690da056118c851f)) (rankBranch (rankWord 0xdbc214) (rankWord 0xf21090)))) (rankBranch (rankBranch (rankBranch (rankWord 0x19314d4824) (rankWord 0x43599871020101)) (rankBranch (rankWord 0) (rankWord 0x1197))) (rankBranch (rankBranch (rankWord 0x6a8059d041408c1166416d04) (rankWord 0)) (rankBranch (rankWord 0x36847a0) (rankWord 0)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x7681b1) (rankWord 0x8cc46dd8b5)) (rankWord 0x10eb)) (rankBranch (rankWord 0x3f0) (rankWord 0x116b))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x6a45e8413604d0330186010c)) (rankBranch (rankWord 0) (rankWord 0x8b9)))) (rankBranch (rankBranch (rankBranch (rankWord 0x515) (rankWord 0x66c78f)) (rankBranch (rankWord 0x11f0117) (rankWord 0x23cc7b34ac54ac118d262457880e))) (rankBranch (rankBranch (rankWord 0x13f44fa17b43ec0f488ce1b341a1128019c0e64598165448f1630388061c6841de017511d016211846580d5ca562954b4d213074b1ccc12a10a481c2c6cd1a2064a18045c515044010f1c2c30a1c0c102) (rankWord 0x818)) (rankBranch (rankWord 0) (rankWord 0x3fd5b254c212e538f4a3888c))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x13f84fd07f07f40fcc1aa169469d25983421068608) (rankWord 0x5cc326049450d)) (rankWord 0x1914627)) (rankBranch (rankWord 0x7ec192122456c199c107) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x3e30668199065c19616546910e3068b05a4507) (rankWord 0x3e41710ba44e3837a0d38b1b)) (rankBranch (rankWord 0x5e9479d5395431d0a) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1a2066c49a06645960e5459421d8164118035f114454e1510343110453e14ec33a0cac924048c121187451c20244040408401) (rankWord 0x1329)) (rankBranch (rankWord 0x94c) (rankWord 0x1301363))) (rankBranch (rankBranch (rankWord 0x1f7) (rankWord 0x2b6909e41f103a)) (rankWord 0))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0xcdd4b701db43291913e11380) (rankWord 0x638389)) (rankWord 0x17fc3fb)) (rankBranch (rankWord 0x2f311c0111) (rankWord 0x121c172))) (rankBranch (rankBranch (rankWord 0x2be87f41bcc5f217c45f01bbc1ee07b44ec13ac4ea0fa41e8079c3e617944e413844dc136c6d8175c5d6073c4ce1b34acb1f285c907204c60f145c412f04bb22e49b616d44b306b44ac26948a42e8069f1a7869d06705970e506931248491064048f123848d06305880e1c586160418005fc17e11f437c15ecc7115c056f15b816d15a8468198015e1174b531d48551054014d053014b0d2854938cc73218c4630) (rankWord 0x1358300)) (rankBranch (rankWord 0) (rankWord 0x164)))) (rankBranch (rankBranch (rankBranch (rankWord 0xd9319e086e05a4565193c14c112c145) (rankWord 0xf3913e)) (rankBranch (rankWord 0x7f01ee079c7ce) (rankWord 0x10ac129c16211841575048a11))) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1da502d) (rankWord 0)) (rankWord 0x1302)) (rankBranch (rankWord 0xcbc521) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x3b5168838b) (rankWord 0x5f0)) (rankBranch (rankWord 0x12cb) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0xc3b)) (rankWord 0)) (rankBranch (rankBranch (rankWord 0x3b69197) (rankWord 0x1fc2374173)) (rankBranch (rankWord 0x10e612d01a3) (rankWord 0)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x5bc343)) (rankWord 0x8c32f08b18)) (rankBranch (rankWord 0xecb21fc409) (rankWord 0x6f9))) (rankBranch (rankBranch (rankWord 0x7fc4fe13f04fb17e85f90f8cb98063018b0628189120c48021fc17e05f417c0dec17a11e417811dc17611d437405cc17205c447011bc36e15b416c05ac46a11a4368159c8662194164058c16205844600d7c15e197415c056c45a0d64158055c4561548151114014c2114344150c542050444004f073a0ce453814d033304c893018bc62e04b442c04a04271c94324148c5221c847201c7c11e107411c046c41a0c64118105c41604541140c4c11210444101814504100c3020c04100) (rankWord 0x6ae0e4c48340b410a)) (rankBranch (rankWord 0xfecce733981e41b704d507505d10f407b71ad86b51c34103) (rankWord 0x263d34e)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1a4450830a) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x137c41bcc67058851c))) (rankBranch (rankBranch (rankWord 0x1a944a4127419c16643981a541931248788060c182160037f21a876905541541548351192c449190833d20dc5360cc062f1ca4a250484120047c61d0c7080a0424101) (rankWord 0)) (rankBranch (rankWord 0x46e11b7063c187) (rankWord 0x7f9323))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x63f4dfc) (rankWord 0x9fa)) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x1071))) (rankBranch (rankBranch (rankWord 0x6f83790ae3222c38a109851e0450413) (rankWord 0)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0x36e) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0xf3c1a2))) (rankBranch (rankBranch (rankWord 0x8ef07445cf13381cb17201c713184c316fc5be0ef41b506d06aa1aa06a71e7c9881a1c7821e0477e217c11a10601120444110103850d1430602) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x1474615))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1ad06ac216861d107080e) (rankWord 0)) (rankWord 0x115044c50b)) (rankBranch (rankWord 0x17930624b7505b0354) (rankWord 0x2784cd707581c9))) (rankBranch (rankBranch (rankWord 0x27e81f907dc5f417c46e51b886e11b801df17703db1f5c5d61338ac91f20ec106fc1ba1ed04a81298794124018f123838d120467e19f467b15e867851c537041a8969) (rankWord 0)) (rankBranch (rankWord 0x1d8) (rankWord 0x65835911543541d00310)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1e7849c1e4038f16185831de8579057045b194013810dc1300cb412c24a8d292ca0325248891c) (rankWord 0x155)) (rankBranch (rankWord 0x1ff05fb17e86eb2ba90e943a0872) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x8fe13f04fa0fe4adf2f781d017341cc172cabf32f95bd2ef0ab92ad88ae16a86a8068039d167039716598932e48a903a24e88) (rankWord 0x130)) (rankBranch (rankWord 0) (rankWord 0x1bb))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1a54164) (rankWord 0)) (rankWord 0x1128)) (rankBranch (rankWord 0x40c) (rankWord 0x56c))) (rankBranch (rankBranch (rankWord 0x5a31a78193122c6871e0c57e05e817711d896e21a0767218c151114044b11249470d18b3e2cf413a04dc43610d44280c94624348cb223478b1b) (rankWord 0x3bd060837c)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0x7ba1ee4100) (rankWord 0x1166)) (rankBranch (rankWord 0) (rankWord 0x6a053d))) (rankBranch (rankBranch (rankWord 0x1f9c6df0f6c3c24e24521) (rankWord 0x27614740d68448)) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x17b) (rankWord 0)) (rankWord 0)) (rankBranch (rankWord 0x122b) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x6d73b10e9d1a641971a344811de0a662594360) (rankWord 0xab8)) (rankBranch (rankWord 0x13a04d472f149c32504901230c8881c) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x10f7)) (rankBranch (rankWord 0xaee) (rankWord 0x6c31e893a1))) (rankBranch (rankBranch (rankWord 0x12c04ac32a1078a15043040b) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x40f))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x2f6ccc02afc12b) (rankWord 0x46d816e)) (rankWord 0x13553751070300)) (rankBranch (rankWord 0x1588636) (rankWord 0x13ec12f8655))) (rankBranch (rankBranch (rankWord 0x12eb4a7129b2a68157055484c0518445050c44204d44330cc843014ac32a0ca4423048851e0c7431c) (rankWord 0x17294c352f10bb7edc68e)) (rankBranch (rankWord 0x1ff07692ba4065518) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x6ac51ac42ac11d) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x17ba46e5087))) (rankBranch (rankBranch (rankWord 0x5e2) (rankWord 0x1720)) (rankBranch (rankWord 0x76c19d0e5078f) (rankWord 0x101e))))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x163e1460117) (rankWord 0x78c3dd1ed81910e30781)) (rankWord 0x423048841d04601161048311182c900)) (rankBranch (rankWord 0x4bddd8f823928d4230466) (rankWord 0x4fa))) (rankBranch (rankBranch (rankWord 0x7f84fd17ec3f7277c6de6b254c806a06a51218485060c48219f417911dc3761d8065f1970815) (rankWord 0x5a20d81)) (rankBranch (rankWord 0x175) (rankWord 0x5cd07286b60dc832f)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1f8d202) (rankWord 0x3a3)) (rankBranch (rankWord 0) (rankWord 0x479311))) (rankBranch (rankBranch (rankWord 0xf8114f) (rankWord 0x5c0105470b)) (rankBranch (rankWord 0x16a1394) (rankWord 0x1130533))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x3ed51cca71)) (rankWord 0)) (rankBranch (rankWord 0x575c7d64cd9935) (rankWord 0x75f))) (rankBranch (rankBranch (rankWord 0x7f83f80fa0bbe) (rankWord 0x454)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x5f90612c78110)) (rankBranch (rankWord 0x196010e) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x611dc41) (rankWord 0xf70658)) (rankBranch (rankWord 0) (rankWord 0x1180325)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x1898117)) (rankWord 0x13a)) (rankBranch (rankWord 0) (rankWord 0x160437d1534400))) (rankBranch (rankBranch (rankWord 0x6741991658195124c68f123838d05f857c05e01651190462058445d0d5c65615547481d0033924dc73618b472c04ac12a149c4260c94b0b14284090c184041404100) (rankWord 0x5d5)) (rankBranch (rankWord 0x13f84fd23bc5ee0fb43ec2bacbc9432048b) (rankWord 0)))) (rankBranch (rankBranch (rankWord 0) (rankBranch (rankWord 0x3d41ec445b048c518) (rankWord 0x7ff32a8160057c316))) (rankBranch (rankBranch (rankWord 0x6ff1fec1fa17dc3f607d41f307b43e0077c5c6270c7c123003bf12f436f2da8869) (rankWord 0x4425104)) (rankBranch (rankWord 0xf5c71a) (rankWord 0x39f061897045bd26c19a8428))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x46e) (rankWord 0)) (rankWord 0x7d1)) (rankBranch (rankWord 0x5d8373) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x14d913541d4173c4ce1b34888061c1860614384160c182060438015fc17e05f437c15ec16919981650d90560057c55c0d6c35a115c55411481510d3c64e153464c0cfc13e04d883318c8831) (rankWord 0)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0x15d057065905604551148151054044f0d3854d053044b112834905207471518333) (rankWord 0)) (rankBranch (rankWord 0x350) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x2f68ad923609c607147c112f01b506b889d227088125bc16e15b0168158835d056864f051844524f483c20ec817182c10a) (rankWord 0x179011d2454108)) (rankBranch (rankWord 0x8d0) (rankWord 0xfc9203))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x117e25f4114) (rankWord 0)) (rankWord 0x361190c805)) (rankBranch (rankWord 0) (rankWord 0x1fa47910ac0531115))) (rankBranch (rankBranch (rankWord 0x425417611d416d11b016b11a8169059c564158c562158464e053414c052c4490d201471918145110c342050413e14f043b14d813514cc43214ac429187061b1868718185c60f183810d142c40a14148041c0c400) (rankWord 0x74c1ca0f10372)) (rankBranch (rankWord 0x53451876a1887f) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x9f807285c9070c7bc06ec2b622cd1b22ec58b02abc1ae12b49ab06901a3168869c066c195065018f123838d1a30882220557781d8e7511cc17219b836d197c15e057415b116835919604560d505530d40549151c644290c842050464048fca3e2cf413c10e043718cc43218a411904607110c4050d1c10303) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0xe4cf58))) (rankBranch (rankBranch (rankWord 0x883) (rankWord 0)) (rankBranch (rankWord 0x530cf884524409) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x65f) (rankWord 0x1f40fb0570)) (rankWord 0x1f713847db65dc935)) (rankBranch (rankWord 0x320) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x7f40fc08ef17b83e4078c1e01b6c6da231cbba0ee419e127449c1a4078c262c3880de447711d456915941640d687591958555293064b192903a) (rankWord 0x76455f)) (rankBranch (rankWord 0) (rankWord 0x22d0742)))) (rankBranch (rankBranch (rankBranch (rankWord 0x47c509b461817b05e017425b846c0dac75e217415a19587461d1413a10e413018b4120107841b0c686191c4100a4c24d04) (rankWord 0x112d547520f)) (rankBranch (rankWord 0x8d0) (rankWord 0x1e20687))) (rankBranch (rankBranch (rankWord 0xbeb46b8dac1430403) (rankWord 0x6dc540)) (rankBranch (rankWord 0x866) (rankWord 0x5f4303)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0xf5c7c30638481218813b044c103)) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x7d4dad6289096))) (rankBranch (rankBranch (rankWord 0xccb07281c222b4aa81e9c8993a2532c) (rankWord 0x544a0d)) (rankBranch (rankWord 0x7604cf17144aa) (rankWord 0x1111)))) (rankBranch (rankBranch (rankBranch (rankWord 0x6f01268499) (rankWord 0x1176)) (rankWord 0)) (rankBranch (rankBranch (rankWord 0xf541d4134c4d21b2458e123048b11fc17a11e41671194364157435c1d68b54194c64b2918745190c74220684180424101) (rankWord 0x401)) (rankBranch (rankWord 0x17f017801b0) (rankWord 0x5ac))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x32b5ea35289380) (rankWord 0)) (rankWord 0)) (rankBranch (rankWord 0x8d5) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x7f06f713c01ec17886e11b748be16f43bc) (rankWord 0x7f84124623)) (rankBranch (rankWord 0x10d5351cf45) (rankWord 0x25ec310)))) (rankBranch (rankBranch (rankBranch (rankWord 0xee0377c430) (rankWord 0)) (rankBranch (rankWord 0x22f14a91a1d382498c55e) (rankWord 0xfd81ea14bc425))) (rankBranch (rankBranch (rankWord 0) (rankWord 0xbff1784872)) (rankBranch (rankWord 0x1f807dc1f507d04f30fc86ee1bb46872198935) (rankWord 0)))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x7644840f0f) (rankWord 0x381)) (rankWord 0)) (rankBranch (rankWord 0x29e064c90f) (rankWord 0x2b292a7))) (rankBranch (rankBranch (rankWord 0x2ffc140) (rankWord 0)) (rankBranch (rankWord 0x120) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x4b911e346f45b912d81b416c85b00e4447a11e447605c87661194363198855915605570d5043d) (rankWord 0x19f1230)) (rankBranch (rankWord 0x843) (rankWord 0x7c04ef07651cb))) (rankBranch (rankBranch (rankWord 0x1900634744410d142) (rankWord 0x1bc)) (rankBranch (rankWord 0xf145ab20a0520) (rankWord 0))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x396) (rankWord 0xa7704f033b3065118)) (rankWord 0x43b)) (rankBranch (rankWord 0x1205) (rankWord 0x37e))) (rankBranch (rankBranch (rankWord 0x1be88e71f981e32b5c1d607545ce0f347cc066c5941a40c3724d8935) (rankWord 0xf4899305f0178)) (rankBranch (rankWord 0x10ab) (rankWord 0x4e017556d01229a67)))) (rankBranch (rankBranch (rankBranch (rankWord 0x5cd2464515344) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x1063))) (rankBranch (rankBranch (rankWord 0) (rankWord 0xe1c1861d8104f)) (rankBranch (rankWord 0x102) (rankWord 0x30c)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankBranch (rankWord 0x47381b91e30120) (rankWord 0xf943b015b475d4164610))) (rankBranch (rankBranch (rankWord 0x9f3053014910fc83b04e443804dc13010bc12e10b432c04ac12a04a44280c9c5260c94124048c4220c84520) (rankWord 0xa64)) (rankBranch (rankWord 0x63455a114864d) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x759) (rankWord 0x1159)) (rankBranch (rankWord 0x11e7476947741d8c6e04d81351c9ca26144410c1018405200cb024005700) (rankWord 0x1a30d54121))) (rankBranch (rankWord 0) (rankBranch (rankWord 0) (rankWord 0x1bfc6e31b512d31e7c492))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x1bf01fa17d85f513d07c53ae46b82ea4aa63a955a4) (rankWord 0xe6035d)) (rankWord 0x11a35114d09)) (rankBranch (rankWord 0x1f0) (rankWord 0x43e))) (rankBranch (rankBranch (rankWord 0x1ef17a05e71f4c4d107401cd0f107c30d2c446051044305081410cf453c14ec53a18c85310410500) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0x83a)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1b841e017741dc07643d62b2caca23247c81f187c5) (rankWord 0)) (rankBranch (rankWord 0x15ec06d489d19b086b) (rankWord 0x1789058))) (rankBranch (rankBranch (rankWord 0x7ec1f80fd08ef17b01e8139c7e1135c4d607501d2173c5cb17286c822ec9a51a9034b04cc43204a012710985221084320047c51c10645161450313183850d1c1c5061014500) (rankWord 0)) (rankBranch (rankWord 0xe3a) (rankWord 0))))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x3d7) (rankWord 0)) (rankWord 0x426d059)) (rankBranch (rankWord 0) (rankWord 0x7ca06b03a01a4457a04a0325))) (rankBranch (rankBranch (rankWord 0x7fc4fe13f44fc23dc6f613d04f317ac7e5138c7df1f784db175c5d31b489d123401cf17341ca17101a71a8c1a1128059f06584950e48490123438c062818715fc87d21e09770dcc46f198c85e21603530d28349111493e4cf4b3c24c8b3114b48262894924203890a18244060410400) (rankWord 0x151)) (rankBranch (rankWord 0) (rankWord 0x1d0073c3940dbd10c)))) (rankBranch (rankBranch (rankBranch (rankWord 0x594563117845d1970147111873d) (rankWord 0x66437f)) (rankBranch (rankWord 0x13cf4eb47ac32ad0a63294159) (rankWord 0x12ed05b4815))) (rankBranch (rankBranch (rankWord 0x23501d30748cb946e0fb70518a2b34a8e293494a24) (rankWord 0)) (rankBranch (rankWord 0) (rankWord 0xfcc10a))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x12b5111)) (rankWord 0)) (rankBranch (rankWord 0x8f4) (rankWord 0))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x4d98b65)) (rankBranch (rankWord 0) (rankWord 0x9ba1aa8993)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1ffc3fe2fa01e707984e50f90ae236283170c543122414104) (rankWord 0)) (rankBranch (rankWord 0x24e45311ca0414) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x57e0bf7422908741c506f157c158154864b1cec13a04d072a1c8811b045451314403071014901) (rankWord 0)) (rankBranch (rankWord 0x6360ccd612) (rankWord 0x7e746f4480)))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0x11fe27f05fb) (rankWord 0x13403c406ac34b)) (rankWord 0xe7d)) (rankBranch (rankWord 0) (rankWord 0x11de))) (rankBranch (rankBranch (rankWord 0x68205e457705d84750dd0606) (rankWord 0)) (rankBranch (rankWord 0x1fd072428d) (rankWord 0)))) (rankBranch (rankBranch (rankBranch (rankWord 0x1b646af) (rankWord 0x27b)) (rankBranch (rankWord 0x303) (rankWord 0x28019e4330))) (rankBranch (rankBranch (rankWord 0xe78b7f5d543021404100) (rankWord 0x6ba4dd5074)) (rankBranch (rankWord 0x1149) (rankWord 0x13ac97b192853e))))) (rankBranch (rankBranch (rankBranch (rankBranch (rankBranch (rankWord 0) (rankWord 0x15f117815d057075515506512124148111c54504bc423047c71a0464118045c40d)) (rankWord 0)) (rankBranch (rankWord 0x7fb07ac8bc060cb0e) (rankWord 0x7346c0))) (rankBranch (rankBranch (rankWord 0) (rankWord 0x4d0072419e0608e6f4099222105c804)) (rankWord 0))) (rankBranch (rankBranch (rankBranch (rankWord 0x9fe) (rankWord 0x113)) (rankBranch (rankWord 0x5d8263486204c43274c4560b) (rankWord 0))) (rankBranch (rankBranch (rankWord 0x1fe8edb42e4597164018f0dd833a8828a06) (rankWord 0x4f81adf)) (rankBranch (rankWord 0) (rankWord 0x1f9)))))))))))

private def rankInWord (offset : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n=0 then 0
    else if offset=n%256 then (n/256)%64
    else if offset<n%256 then 0
    else rankInWord offset fuel (n/16384)

private def recordedRank (i : ℕ) : ℕ :=
  rankInWord (i%256) 256 (getWord ranks (i/256))

private def firstAdmissible (atRank : ℕ → Charges) (D K : ℕ) : ℕ → ℕ → Charges
  | 0, _ => atRank 0
  | fuel+1, rank =>
    let q := atRank rank
    if MathFleet.W406.PositiveNat.budget 0 D K
        ⟨q.cutoff,q.horizon,q.exponent,q.denominator,q.rate,q.numerators⟩ then q
    else firstAdmissible atRank D K fuel (rank+1)

/-- Recover one numerical witness for the mixed certificate. -/
def rowWith (positive : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × List ℕ)
    (packet : Packet) (_l b c D : ℕ) (xs : List ℕ) (parentZ : ℕ) (pos : Position) :
    Charges × Position :=
  let twice := 2*3^(c+1)*xs.prod
  let gap := twice-D
  let (x,r) := extra packet (xs.length+(if c=0 then 0 else 1)) pos
  let h0 := max 1024 (max (4*(b+1)) (ceilQuot (128*(xs.length+c+1)*twice) gap))
  let H := h0 * (if x.horizonCode=0 then 1 else if x.horizonCode=1 then 16 else 256)
  let scale := 2^(24+(ceilQuot twice gap).log2)
  let floor := ceilQuot (2*scale) (H-1)
  let priceAt := fun (z : ℕ) =>
    let (rate,a) := match x.literal with
      | some ds =>
        let allPrices := ds.map (fun d => floor+d)
        let (rate,cs) := if c=0 then (floor,allPrices) else (allPrices.headD floor,allPrices.drop 1)
        let order := MathFleet.W406.ProofSort.sort Nat.ble xs
        (rate,xs.map fun f => lookupPrice f floor order cs)
      | none =>
        let mode := if x.mode=0 then 0 else if x.mode=1 then 3 else if x.mode=2 then 2 else x.mode
        if c=0 then (floor,recoverPrices xs z H scale mode) else positive xs c z H scale mode
    (⟨z,H,exponent z,scale,rate,a⟩ : Charges)
  let rank := recordedRank pos.index
  let selected := if rank=0 then
      firstAdmissible (fun j => priceAt (cutoffAfter b c H j xs)) D (twice/2) 13 0
    else
      let tag := rank-1
      let z := if tag=0 then b+1 else if tag=1 then H else if tag=2 then parentZ
        else cutoffAfter b c H (tag-2) xs
      priceAt z
  (selected,r)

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

/- Numeral blocks for the sparse price exceptions. -/

namespace MathFleet.W114.Branch47Data
open MathFleet.W114.Stream47

private abbrev B := Bytes.branch
private abbrev W := Bytes.word

def firstPage : Packet :=
  ⟨.word 0,
   .word 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301,
   46351, ⟨[0, 2, 3, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 4, 6, 4], #[0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 1, 23, 24, 25, 27, 32, 26, 28, 29, 30, 31, 39, 33, 35, 36, 44]⟩⟩

def packet : Packet :=
  ⟨.word 0,
   (B (B (B (B (B (B (B firstPage.sparse (W 0xe1d91496ce01b4dfb301edb6f4019680ea538adf01af033e010186011001050204022a01fed4e5048ef368e7c2029fdaa533b1e009e9a501af030103a8a20fc9bc14ccb902ba85d014f8b70198dfac5f030302a0feb71ecdbc0780b809c1f701e7e9f25390f57e0306010d0180031202a0b2ac20eea10303000180030e03efa313bcfc01d3e08c02ca84cd2d0301022102ffef59cfd85897ae67c0b13fc0af01fcf16f0338020728d99501ae98877ff98c01e8bf8f470300028003019602030202bd021201380220027701000261028003010fe7e801ff83947dc2a21cae8814c09330bbb4019f031108e5f502b592867ef4bf07030f0101012a37e1cf01e78cd61ab901ea9c9147030901020109010101470180030c3f82d701c6ecc471a2b5779db31e031d27ace81bcc900181e9ca1903070101026402fba80185a18f13abf001adc2ef39d1a0018ae4847daa01df03430280033902019201018672bf39c8b929dce501cfc601d8c6ab0193cfdd77033102080201ba01220202c10480033702050218026002390480036f0273016302030215027d7ec8e6078fe1028ca48e1eea9e55b4cc6b031202050200020502240111020b022f06e4a02092d408dfcd04abd1be1fafae2f03351ebad17ebae10594dd0ebb80028bcf8029a4bd448bda09cafe02b8f5c503ff031a0201ab03fe81b301fe87a27ead65b8ab1b03070e91)) (W 0x5e885de3ec0182c5fa02afd4884d030201453eb1b60f969d018bd99a4aeffa01a4c68611f1d201d0eed17f036e4003140280030c02010123022203f5a12f899a42959301a7849e0381f27d9bae5f03007ee5a201d2f3ca07fcb26784f413afc801bdcbfb01db03053ebfe341d68921e8f411cecc4e839414a3bd03af8202d7949901ff0312013602010badf901a8b9a101e89fa001c4baaf2e03000208020102410201c102410690b07cf2e701c189a502fbbddd0f031e0184f5f26a82c1019dd0882a90db01bbb0ef2f037558bd3ed8c54fd2a80190cca73fd9c502bddab501dd031d0206021802800367028afca5018bc7d34adeb355b1f811e08b1f0300018003060102018003020112021103e4b0019dcaac0180c88d33a8b90280b73defde3f030f025002054003210101d60270021301080385fcf5028afec667e0d727e4bd35031e0100400302400302028003010180030202800304028003010180033b6aa9b808a6ed1ff69c60eaa62fd48003c98db701af0329021d028003080180030806e6cb01d6dff60fdcae43b5f0019386c330d9f852f9ef01df035002800302021a0221018003230281033401aac8f10ec7ba02bd8a80019a8ebe2b030801060180030008d7ac01b0b0c6039be7018ebdc06cfffe1f0300018003000280036119a2018d84c60184bf8702a18cb25cb39b57032d011f02bcffc001b5a2f001)) (B (B (W 0x601000209018003450281030002800308028003000281031701d6dbc70ee2b44684af0388f5a61b0304048003040280030003e3fe01d6a3840ea9f102cd89ef02d1febd019b030a02810326016a0281030019b2ec33da55d5cf01a582bc02e1c503f4bdd26f030f01810300199fe801c2939255c2cb02d3c5e6018fd9996d0342020c023a023501032a9ecc3ecdda7ecdd6019ef7b9028b99984cf3f501db03022aa5d87ed4e21ed4e2019efec5028ba0a44cfb8101bb03107e838801fe838002bed6c6019acfbf2d0301ed0100011102010201020a023243b9e322caf82785a20296ebbf02fbcf861f031f01039e0201024e1086af01a6a1dc01e6c9f2130327020b021f010255d2f67eb19141c3f402bf84cf019afdc86d0347020285020026be8a01acf7af0bf38b02b2a88601c4feb93b030e4003154103004103710181030b410313018003004edbf401f6d928dfa1028b92ae4bc3f801bd88e76f03010181031041032801810300028103290181032d4103350180030701800300038cac58b8820ccbf304c6bb7f97f7019e95852b828c7f030062eaaf04c9951fe97fb0b402d392d23b0301df0280035202800307038dec0dee65e560ddae04c7fb029c86019e96c501a880fd01ff031457f360cfbc04ba89028e94019e88d301a7f38b3f030101fee3fd2ff5a879df01ada7c67b3fd99552f3b77f032801adc9990f) (W 0xcebf29b5e50a840fb1a801f9d5ca01bf03019204800301a2088003565ea5bd08eeea0f82c50382c3158180018aeeaa02a5aeb804b7d605df030a0480030f01005de3be0ec0c602c0c414bf8103af98e40192ec9201bd030e01c7813ef0b70ef0af6fd6e202a9faa96d03030201020002120200021902e9f242819b01aa93a901feeff201e6fd4dccad01dd030c01d7e1b91edad109b59b0edb800185899b55fcc501e7f7d003ed031e0200023802019239c2ef14a7b81ef382028bcfb901adb68d5e033e022b02000229021101fec2bc02c29b01a9ebd201fec89b4da4d63d034a0202020102010225020b0209020b02100200022904800306021d024d021702000200020801380224048003018501060880030701e9c68c01d2a2b904ebdb0188ecf51b031809a78a0283fe02dbb2fa03cc8d8627031504d3c51ef4f140b96fdfd801adb8da01e5c4fd019f03051efaed7efafd09d5b70efb9c0185a9b7569ce119a1ec01e8b88807cf03410ab989028ba28001d1b2e402dcf0f102a50301ab7f8cc90199a001aab5ea7f8ec538e9cd01e903660480031b7f8dda6bd1867f8fd61c98eb14f68f4285b81cd38402df03057f86a2039ddc01d88b870180f6b62ad5983d988501bfa701df03030480031e020001fed18854a1d306fffd029dbabf55eef55febc01ecca201ef036d0201e20480030302150480030302180480030d)) (W 0xd7de1ef38001e0f59939fdde1f030a010801859aa801feefd914d0b71eebd901e0edf239f6b7029f03040114021b01858bbd01fee0ee14c1cc1edcee01e0df8739e7cc019f0302eb0202e7020a02070202020b023f0880030001fed8b403fc8d865080c313030104800317020301fec79f03fbeadc4fde991303060480032a01feccab03fbf4f439d3890b03019a0200020501040200020802000200023c0212023f022f021a020402585eb38a0f90924d82dd01ff949414f4f2329ec901be0319010d0205020d0880030c0201821ee6c70380807ee6d717af8402e6aa8701d0e0b803ab0366020402800301dd02480184f8aa73eaf101c3d2c902a7858d0187035302000220046254dc8541b9817ea1e8019ee30492e7e0570301b50200010a011a027e7ee8f901fee8f120b4bd0191b5c827ae77aea102bd0301d004800354020e0280037320a28002d6ac5ed9ab01abd5ce3291c101e30349026a02028e0243048003186bb8b81ef5887ef78805ebe120c0d65881a601ad9b9b32cef203f7036d0101014d048003090266010c0102840280030e01fe8494019dc2c901cbbdef41ef9e0af7f901a703631eba8f05ebd903a0d8a10184e8d537a7e80ea7e301af0300011405e0de2aed20c89902c5c7f44703057f94977f97870ff9f0628fd55896fe1beec5029f036302417f96ee1f96ee019e81ba3f98aa07c9de3de7d12b))) (B (B (B (W 0x484f49f13033502170200018003050204020a026c0466022701f694f201adafe648989915c0bc17030c0180030d021502360280030601b6b7dd03f3830598d203c7e4b20180cbe23d030402810300010f01010280033a42a4b601b1aaa3029a86d901be819a3303660280031268bce101acf9b603d1d90184dbae02bacbb93b032d2ade8b7f8d9565880b82a26ed8d201b399bf6f030c026d2aceb320c6f201d38be555b00af2ca01b389e75f035d1cee02c8e0229dbd03a081e601bbd5fa6703106fad05bfe65b90bc0185958f0283c6d65703360185929e1eecbf01d2fae729aac744b21facfe019eadb701ef0311028af28555c8b43ea6c704f6f801d6ae3fa7c702bda8b701f703002ac6ae1ef5b801d383e04dab1fb5f76ec0f5019eb6b001ef03027ebea3549fc901ee8240bf8801ddd59502bcc09e5f0301870180032b0206020702020208020301220207018003650185a1fe26b7b9569e916af8801f9cbc37032c028003013eb4f854e1dd37c3d84df8a95f958515d0d201e59a8901ef035a01fea8db02ecc6a037e9e814fcd23a0301940101e9021d011c0103c30236020a021402360201af0202024402019302671e85cf0685cb70bae9059ebdbb27030202440180030a3ec2e14eefb0019eecc053ef92028b8e9f5d0301bc1e82dd4eafb0019eacc053af9202db8ab0028ace9f3f031302150ee7a054949309) (W 0x2aecad103030b021d025e02800316021b02120107017e0480031601fddcbb01aa94a801b28d8f0b032020d8973f8dfd34bea854e2c718c69756afef01db0301fe01160101bf0203024f0100017b01f2f802d5c5aa01e1c5ec7bba8f470373020002080217020002110880030a02020200021204800300048003081f83db01d795f428f9c10281e9ac2b0324020401081ee88401d6dec602e58fbc28f9c10199030e01220209020302c6cf01a8bab912a0df0593c3ab17030639f1910f8bd901829a960b81b62fdcf55fdd9a7499fb46979b06fb031d022a3fa3f1049aad01a9f4ed05abf756c5de01999d9a019f03040185c4fe1f973781e558dfaa4dda7c8c01bd84a7069f031202210280031a028b939072f2c801d69dca75d4dc018b9ca501ab030e3f8c887ddbab5986c74a0301010f011c02800345024401b6990185ce03fcf8eb02e49a9e01c3976b030f05bc8008defd37e4f15097d802fbdad70197030186010a53f1ae02dba4b102b9bee735b1b4019898c33703150101010001220402020e02d5b28518d08b01f1bacc0d0331020101aa99e914d9800ba9f901d697884b033302290106010201310391aae601fcf2f501b28d8f1ac41b03100164048003000238021c0480030802800301020f01140880030c0200048003020100011074ef7ee8b457f1ea02fddcc717030402edc255f6a001fdaef501b28d8f02)) (W 0x3b030281021e0206020a01800302021601000100026e02018501800301ce02039c048003320255020469c9937ec08001fec5f00ff9a003f9ff0180c281019dc8c97f036d022619e3f70181cf1d82b21fa1ef0281ba913b03090201c0079e811eebec01e5c6cd01adaef758e4e004f2973f030501050209021d01fedd9c1eddda01e5b8bb58d6ce04e4853b0301c302010239028003110280030d06e48371dee603feb99655d2fb2badf001b4cb3f0309028003103ee5c60fcbbf01e5c18501ada9af58df9804eccf77034a7ebc8745b4db03faeb8101bcfbc335030501ada39601fee3af56f2d406c6df018db5e9670313018003150280030199023e7f85f52196309fba0185b3970596e817a3a301b6c5b701ef03121ebaf602d3efdd03b7b7028b88910181d388068ce001d7035b0205028003020481fa048a810fe9d201d0b8f701ceb5ea1f03700199a635d3028bded00281c5029af1991f036f02080ec19501fec5b326a9c108a6c501c3de8e72f0ee01cf030801fec8db0890d0019dea864caca4029affef019b0301010701ff81cd04bbdb019ea2f804c6d94ce59605dfe5019f031a01febff07ebbf909b0a402bcfede09c6a223b1dd2a9fef01df033e0480036d0213020f02230ef9ea06f9e879ec2bdde802dc88f66981cd01bd03183ebcd41ebccd06bcdc01b1cccd03a6dbe401b9030e0168018003113ea7a001)) (B (B (W 0x30d0184e58e02d3f18f2a88f102b2a1b92e8fdb6b03540280030069dc29b3ad0496a90199bc887fde9204d79601d7032702210200021d02063ed1d853fcd139a18e089ddd028b9bde01e287b96f03215490cb51d1d30183f3a20288cb88270312020c021501a9b08217f9e818ad9a01ac888c01e5cfcd0185bdad7e030e0280acf832ebc401a3d3a602f6ceea3ddb893d031001001b809b188af118cfac01e4d8a001e5cfcd0185dfbf7e030b0c8e8a02d480880197889606d6ad01a7c69f5d03160280030d0280030102d483f301978c8106da9801a7cdf51d030d0280030514f6d401a7f6fb5495c902b3aae80196c1bc3e03020223019f8534f98402fc9fd20fb39a0f03000480030403ef9c62e782729ebf02be8ce501f6f6a502ae0317018dadb501abd69a2d81c307030f30ef9e69febd6dd2f101acaab062ca991f036001e8d39501bfcad534b8a67eae862083ec70f68814b9ff7f03210280032d0180030101acdff42b98c624d3e001c59ce035030603ffdd62c4f0729ebf02bdead301f6f6a501ae031809d7963580e31fa1ef4294c001e1d1f11fe78e01cf031b020219f4c379fbb801c4f2ad2accde2ed4e950eff9019f0310020d020204800312020e1188b04db0bb51a2f32b87e701f1bedc018ebe5f0306229bf374f5a701c8c7da02d98dc301b299f94f03000ee5a421ffc202aef3f90e90a602d0d3d76d) (W 0xb001e7f3d502ed030002000200020402000201022902340260022402090210010008800303020c012a021d0396b542adde7f96c548adf07fb0ed0be8d267e2d105cf0310020d0480031302000185bba2038ccf14fc8254c3a365d7d11f030701858dea01fedfb71bbc01ffc6b51ddfe937036102800305048003006ac57edfea01aa85a201baf501c0b301bbfce101d2ecc201bf0317021602180203021f024d0280032a020308800302025d01ff8fbf1f8bb87f8bc829f5a409fff30a95f12481ac50efa3079f03760204048003090880031d7ee59601fee58e70d5f75688e957b8e054f3d732a4ff04ef03000880030302000200021802000219528604d28c03feda8e2a9eee78b6886b03003edc04bee203fec6e429f89a78b6883b03212ab67f858c1f85c65ab0d7109e9f54b4910eac8003db03000880032d02150126022f010602001f98db3ffffa2af5a654ebf55cd3a60d92ff01af031902170480031502250116021502150480030a020b020502110110023e022a0110012801bf9006e8c2028bc7f901fee8e20191d3911bf5b002f30321011b010803b1ad04c58c0f97ef01aab1b97c82c0079ff75998fe02df03120201014707a5a03ef2ab09ccde1ef2a42cde9a0f82b352fa8c02fedded07cf030b0185c1ed01aab9c740e28001d59084019303070185acad01aaa4877efab440ccc001d4e58402a703010185)) (W 0xd11ad7d11e96fb7f030a010c01d8968f0f8fd601b5bfc26ed38c04e9f902a703000ee4a2028bf8a225f49401f9a9ca07d3ff018dc3d53f030601d7fba80284afe51ef4c00ef4ef04b4ab6d0310010401180fe8dc7fba7f82ba13f9d002ea88a440fef402cf031201d892e617dafd0f8cad29f5ea01b5b8f004829001b7030102100280030c0160020a0201c03ed9e51edac301b502bbadbc01c8f1d64f032802151ee0e10ee19029cacd02ad9f8c019d8acc63ecd9019f031601a6aa1ecd837ecd930ecdb2028be1b2019cf6ee63d8fb3ffec203f7030302d0c903e8f101feb6c31eb781039ee49764f3f70182b5bf03b70302010a08800300011108800357021e020c01fef7ca02f7a901fefda905fca86d90e301cb0316088003011efda47efdb40efdd3028c91d329e79019a6da14d49b5ec4e403f7032101febbf9208e9d02febee10182bacc01a903190201020c021d0228010801110104021702c7e602fecaef7ec7f601fecde64daaa101b903380276021c020180015d0201ef03feb4b806b3f601a484d454d2df4fa5e202b30301cc02d5adc036e19e02a6809c07c28301930319022d014102040209020a0200024902d59cff36e19e02a5df9a07a1814b0302a80201cd02800301d5020e7eb697368709febc649a813ea5b23fc9de01bcf7c57f0301048003000155022f0480033d0280033c7f97946bdac009f1dc)))) (B (B (B (B (W 0x987f030b021e0be358cfd31f8be702bbd42addd42bb5d00181f2ef0192e3b501ff0316018497d67ef7901ef79002a6fd2ac8fd2ba0f90181de987f03010180030501800314025301a98f890194c10280bbd801f491cc1b03000237020c010302800369018003790201bd013a020b0226021d01eb96a91eb5f502dcdadd67a0ae53030a01fee8893fdf14d0df14fcdd01858dca019de9f334b0be7f03213eccd00486e60491e401d2898e3781b125afd002d3f7ab01bf0301e70180030a55d69002cd9bfd6ec4e307031a020115a84ebbef20c0f04e868e01adebd92f032601800336018103030288c89b01afa4af03030d02010280030004810300020801810348028003430481030802090210028103277f80eb0195f9a974b4a70187fcef27032701810305400320018103390180031f028003480281032b02810307028bcbd40af4b514e8c333fdfe018abdef018f031c02750201d2021702287edcbf1edcbf018097a205acff0afe1f9cfe028ba8817f034f17b5cd33bceb0289b2dc028adaf80185bec674dfe53f034e02000201800202ce026e0598de4dc6880388afa201a4bf2b031501800309020195021502430259018003001ef3e70ef49602bdb6dc398ddb3a83854ec1c801bd030512dc8402b9bc02c0e641fae2688ca433c3c03f0301014202430201b60180030802010181030b02fb830184fb83019dbbc433) (W 0x87f302e288e45703123cd201c5929301ede1d207030b0203048003040207010702800301b50480035d013e02000230020302120206e8020a02fefee536ddca090301e80277021754dafe06ad1997c60290f19c0f0308027c7eaa8b02dbb1d153fecc06c0fd029094ea6b03020202021c020002070204024b3de504ab8502fde067c2ca028ac78c018f032a0100022401110258020201000202c9020002180208024a3b8ebb2e9a8310eb9c55eabb2efa8503db9a9d5f0301e6020b02660201af0205023c0119010b02fed2c5029fcbe7018a96b40b0301a20203ce021a02fefd9506ecac6bdb9c4995d7170327021202281484ad02fedbb51d9fd12ee7e801919bfc6b03028a022229c4c816dbba67cc02a5afd30199e1fc6b0304010a0112028003000280033d7edcb716dd861cc29529c69474f3c7028a8ab801eb0324010b3ec3a77ec69f02d5928b01e47b89920184e9813f0362023d020a0201810480033002710243020e01470200023c020c0211026a0248021c02018802018741d6c619efed14ac920ec3d701a8b2e003d2b09201f603019b0202f4048003040280030c048003087f89bf0dd68116f28d06bff817a28e0198c6e501cf03477eeed440c6e003a8b88715030e0401021204800372020e048003018b1f8ba93f8ce501aab2db26bfc63dae9e1fcbe87d88b101ef03000104020b02033f95b80b89df0bc2)) (W 0x917703287efb8754f9f64290a8019e9abe2ac9fd269f837d0300028003010101981efdab3a9ed101aaff910185abf5569f9f0cb9fa3f031d1f879e01ab89840185b5e856a9920488cb4aa1b75f030f021b020f1bc6c702d5f9c4028ad38c01acb9e018ef962f031301070200022b010d02020103011f0180031202270201026001fefafa1ef6f701d3f18120a6b105d59e018f030702800377010101170100012c01feac8218b69303c70192e7f601a2e5e901d5f5ee019f032f0101010f0104021201003ec5d113bcb402c495fb07a38e40f28248f0fb6aaacf7f030602340111020902800309021120cbd346b1c30e90b102ec8ebb1d03170c99db5698e6309fcf01d5b7f50f0305021c020d19d7d7028b85b91ade0185a4e2199ddd028f03000bdff40289dbc70184eac703ac95961b03120206023e0206021b3ea9f70f8ede2691a3099d9301c3c5f001cfe9a801dc8fa901f703000180031e07a59114b4df02bdb5d95694d85492c23d03164003021ee0b514a2b002bda3aa5682a931dafd2f035f6cacae039785b102e58d9107030f0207021c0201df0101930123020701acd5b34dd0823febf601bcd4bd02a2d7855d035c02310235026a33c3aa35b627cab002b588a8689cf82f033c02019c02570125021d0207020010f0b209bad001d590b51303216defdc01cad7f80303620225020f7effae1effae3f80ea2ded)) (B (B (W 0x342028d9601d6c4830184f0be1693fc4095fa01cfb5b36f037f01770128026803fececd01fdfa0181b5950d030d0225022d022e0201b80fdbc301ab958a5385ca02850339022d02330219020e022201fef9ab428bfe11a9c12a80d313fce3730347029cdd7e9c9301fea283019da4dc028ae7c81989a15f030d0178024c0248010c0101ca06b4ef09a79f02fbc0d903c8cbbb33031e7eb6d301acdcd75eca9d14d5e413faa70397ce813f03650209020e30ddee34dfd00fe8018b86c101b3919e1ebea73f030034c1c02983a826a5b1028b90f401fb8aa35d030469e7dc06a5f8488d4dafbf04a3c3963d030906b2d201c6a4f701d6abfd0aa6b401a2b2e966ec967703066aa2870182b853c2a701b2d7ac24a602818cf95f030401810316400342020d02039559d09a2693ac4a9701fe8d8553b4fc1f037f078a8701cad97f8c9604c495019eeda16dfd9f01bb030f0180030141030d0481031902810301a00280030b0280032b0281030d0281030102800300028003480281030b0181030901810360018003017ee5f301a59503e58a09d88101cfc5853703050281032640030102064003374003240281031f018103330180030c018003330181030b0181033240030106ecc17eeed046feaf66cecc019df5b241ffb51fd285438bfb01ff0314078b9f05dbcd7f8dae04c5ad01a9c58a429e931ff0e37f033e7efd98718a) (W 0x99020a0201810218021f02019b0480031f02550209020604800336020a02020200022801ad9de45edcf87eda8901fedff920a5cb4dbcb4038f0336044d0219021d02070201d70880033001180200021f2eeae702d5bbf41ee9ac3eeae801839bdb57030013f1c32ebdee3caf3ebcb77ebfaf0fa29802dc8bcd02888af503df03070201ce44d43ec4dc7ec7d40faabd02dc93f202889bbf019f033202130223020402390201ae04c6c6028cc204fd9c0185bb8118c6cb37034302550bdfe5028be8d801d4fe9e0703040bc8bf028bdd8501d4e6f8070311088003010480030302040202a5020c020202112f808704e1be0185ad9208f1af18a0b42f030101dca12f80d904e2e20185ade418ac910197030201e4f62f89ae04f48c0185b6b918a0b401a703035ef4de0bac9b028bcef301aca7b030c0e94f03005fa3a40c89a7028bfdb930c0e92d030304dbc95fa4b90c8bd1028bfece339eaf01970309088003052ef7b204d0940185a4bd558dde18a0b44f03225f98ae028bf2c33cb4a41303055f8cc1028be6d63c9cca0b030d020a020d2ef0f601859e811ce3d01303240adb9703afcdac018589b20b030403affcb20185a0f514dae807030a01ad92b30acef803afb4ee0184fd93018b0301c2021c0200021f0880030e048003018c08cadc01bee4b402deb519faaa0395da9c37030108bac801bed4a019da820395da9c)) (W 0xd6a603fb03019301feabaf1ffdd301feb18e03e59d01b0b0fd52f3de01cf030405ef0fef8f04bffb7db79e42cbf601a9bfd84185ab01fd03200ac4fd01fec58101858f892a95eb01bc9c981ebc8077030316daf855fcd502fa89af130303028bfce8568aad18fd8465f1ce17036c14abce01adbdd33af9c122faef01c5b5d64f033d01acbbd801a9869e02fdfaf656c7aa390305020c02fe85bc03bcc202d49f924cff97170338028bbedc46d3a20ebabe03edf3d94b033202800300028bf09f55fde4148dd468d5c27ed5c03b030401022abcde07a0b51eebe854b2fb6b889e52d0e90288e9c301ef0361016a01040261010942838a01fede9f09d29d0286dbe71d0301a70180033c4003550205020a027a020102700203020f0212023a0201df0246026e7edaa82eabd502aaa0d9430343020541e0d903cbfa9d47bbf102bfd2069af437032c06e8ff03fcc2f91fc6b013030f020602020203eb0203840206c00203fb02190201a802160201f10201e002040202b140033b0201880101940200025d01feb2f33eb2f355d6ce17e9e803acb5e201b9032e02019e01276788b52ae99802f5e001add9ce019cbcd61f035501540200020a7ee69701d784f766875689ea57b9e127b2ed5f034402028a01fee1f402a197ce04a4923c9ad47ee4cb019703067ed7d201efed8020a39435babe0180d9d34db9fd6f0300010f7f84b4))) (B (B (B (W 0x8ae60197d1cc70dbd8038f03040280030c20aa865682c35e81ad01a9b5f853030001ad9aa001bd97f302d4818a23030042a0a056afa45eae8e01a9e2d901a30305020f01723f97e003b0ef04d1e701e090d73595ca1bbea702bd0300048003030fdcfc04b2af02f8a02dc1fd01e298c901c70300048103000480034102171fb3af01b69ec80df3b602e6e5830f030e0281030a028103240202020001988101febb9b01d6b2c201bbbbed708b8e03870311021809cbfc6ad3c86ad3c209a3ea038493f12f031002800329028103080281031a0281033b01d588a601e5eb900303080281030301810304048103000280035a02800307040301810300028103157f88a707bac570bee26b83fb38a6fb5b03041eeddd018593bb01adb1c469d9d9019ce68d01b303080181030102f2ec06d9d606d9b503a6c99202cc84d4018f0304048103020281031f048103150181030002800316028003000481030b028103030481030f0280032241dcff01ad8df976bd9e02d2c6f04b03001ffcdc55d5991795a80395c0bd02bafbff018f0314028103000181031c028003000480030104810316018003090181032b6a9a2aaec902ddcf69b9c501a5b38e019b0300018103030281030c028003050280030d0281033e0281037204800349025202810301cc02360281032b0281030402800303028003170281030a02800300028003030180) (W 0x6c02000200020002000200020002010200020302000203020302000200020602010218020002000215021b0201bc0202022329c78302fee8db01ac808531035e02100201028b95ce02d588cc01abb2f90b0312020502100228023c02020fbbcd01fed5f409b09b01ad99bd02cda6ed08c1f9770303ab0276025e025a0208178bcd038aee7b8cfd01adced8270301a4020f0119025c011720ca8501aaa7a9019ae1d43fbecf4cdeda0197031c020c020280015e0248088003290268022b0201af0212022a020229f581028bea92048fcd01fc888b33ef9a05c303080218022329eaac028bdfbd03faa301fc888b33d9f002e303010205020f0212020814c6d00185c19801bcebeb7fa48a198feb058703110205027f020102000206020002033ed9ed06d9f529c48b16c2c316f2c404f4edbd038f03029a29b0d5028ba5e601fecab301ff8f8039d19101ab030029e4a2028bd9b301fefe803a84de55033a01aaaefb3f86e201fa93c6150315020e01aab6963f8dfd01fa9ae1450333020a021d020608800313022808800300017a569a9c78ab028bd7de01aaa1c104f2be04febe019cbd9d05af0301aa02100ad49a54b4b83ee58a04cf8d3edff3029be7e301f9e9b403cf033c04fb9829eba73a93f201c9dd3a91a672b4db01c5f2fd61b5c3079f030354e5e702a7a2ac59f0b8128ef033030054c0fb3ef1cd3eecb6029bf4)) (W 0xc503e5fa02f3de9b02e9c3f402be03000107010b010d021202070235020301800340023d024e020a0216020102120203020a02410201b10216020502170200024d02010201c602ab9753ffe401a8a203d4f9d9028af6dc01a70302e90222020c0880032a01bd958a4f9532b88504bc8d912ca1b50593030029d1d3028bc7c403a6aca423031c0206020f020387043502710239018592f424a1c60491be02d6aff21703040234024a0201025102180235021402100f8de229f79f0185bbfd0a9de00985f701b39ff24eb0d77f03107ed0c00183adf10186d6bd38b8fc1703100447020201010118022a020c06dfdc02d5aebd41f6e91eaefa03dbe672f0830ca9f87f030101800367020a02c0f0f40196c5ea05031f011b021a018003018b0200020802500217022e02000201ea02477ed98058f047e5fc0fbed94e9d9c2a9ad202fdeeea02df030b02c09c7ec0ac01b0e6a301d1edcb01e69e9501858dce01af0348024401000280030d0f8b8714d2b903939df806d7ab0187030e0100019f9bba7eec8a34d0b4019df4d301b2a59d3e032b02440180033d020184026b027202337ee2b3018591807dc6e92ea4961d0308020188013b01160202020193021e0480031e02800319010186028003310480030017e4c302bbf7920193d2fc02e2b3860f034e048003083a9ab302a53f82a834a78e018fa0fd5881aa01d7030f0480)) (B (W 0x80d30183d4a0028c82d31aae975b030702040206020402050204020102080207020d027b0480032b028b81897eb5ca0197c7d43d9fe13ef6846df492019f0347020402050209020e02a4a7ad03f5b247cf8b0499f5cf530308010f028b96c87ecb9201fecb8a23dabe22fd9e7a95ca039b03057ed7be1ed7be228fdf028ba380029cd39f75030b0185c3c17f9de21f9de208d68f54ca971fdea11ac6984692ae05f703097eff8f29f4c001a9d7f10c80870686950185a4e11dcb9674e3c202ff032f01ff90e012ac9d54bcf755e8fc7ef89201b6030601fee29a489af7548eb155bab648acad01f6dd8502b70351048003050280031c0ffda37f98d72a81a401a9f1b90c808706b9a51df1c27589ee06bf0301cb020201d6f0874289fa72d3c3018ed0b017036c0480031e02200fcdd101fee8fd3ee8fd11d9d901a9c1e73fe9fd35b9e9018cd29504ff033a02031ec2f002c2f434c18b0fa7c805c99bc1028f032b020f026a021e02030200020f0880034404c3f30799a0019f8ca338f8cd01d7a193049e0301db020a0226020002019604800300088003030480030301060101010f010005d2981499eb24889b01b3a7ef028aa98601ebdf01cf030d1ed0ce0bf6e4298689028afbb20181c5ed73031601090254299b847fc5e9028b90ad0186036f020048b0ed7ff0957ce4cf43032d0217021a0201020018936b94d241c3) (W 0xd10218026401560100010708800302ba048003007f91b60591bd1f91a754e5f71487d903ffce20bbfd019ff4b503fd03110269011301fefd893efd8901e28ed33ffe8956030e021802018205c7dc01aa8cf101a4b5855e86c53fa48b01b603091f9eee01aac8900185e9810b939919ce980bab9928ceb425eef1079f03680795d54fac980ea3ce22d2c9028197d60196d1b17d03050480031302081080030810800303088003070200020f0a81f91080d31f8fcc08cfa002f2e1ec7fbbc508cc9a02fd030004d0840f96ee02cc9e0396f401b9dfe101d58cd93ed3e304fd030b0880030d0fc1d13bf401fedcbf029faefc0499fe02baf89002af03000200023c021207d0f87f9eaf018fd5d6018096c0019d9ca6048f0312059f9a0fa5850fa8a401c6bda202e8cc459201c4c7da08df032b023c1f99f30799ff06f0eb01da8e03a1e5d12f0303021f0480030002c1eae83de6f110c1d557e8950f030402c1eae83defe74286dd26b0be1b0331021334dac6049bba99019ec9c524919a47030003b0bf82028c90a54ebeae10bbe50187031754f5c242c5fa059b860c89ff05a78613f8d402879ed7059f030f025e01a9ecc843a25de69c5fa6a202b890b90387034e0224021602090480030d02040cb0c22ee9df01abf6d4289cba4b0300028003055f92da018fe041f2b702daebe20f0320020302055f948001918641f3dd02))))) (B (B (B (B (B (W 0xa3f6bc3d8bc6019703590180030906ccab7f87ff22f18410f9a6018092d803b3f2fe3f0301a1011301fee0fc60f41eefe903ac922bd8c80593aa3f0308020c1ea906dea401fedec423b8bb02c6f8a018a7dd01db03013ec3da01fec3fa0191acb72ffdad01e9ed970184e9bb02db03007ea5df47d9fd02d4c2b472fe8f01e8fb9c5b0301910203b104800300048003040180032d020702ebeaa05ef98a02f6931fa1ef2d036d01170280031b3f84852f85bc7f848154cb947e8fa34296ee01e703018402d2ae03fed2e80db2b901b494cd2586e101ab0301fa04800302fe01bebfcf3eb9d101feb9f10191a2ae2ff3a40184dfb201d703283ebab22ebbe902a48be861add5028b85f001c703028d3ef3ef01fef48f0191dccc30adc2018599d001ad030c0203b001acba01c9b8f3018af1e741a0c44703010b91cd119e48c5cd68cbe1028add8301e303028f0480036e02060215025303a4b901aa95b61f878902dc939b018b0302930880034d0480033504800314020f020b018003740157024a0280031a021102800301883ec7893ec7860294e29c02a497be1e0335020b02460132011702fca201f9ad11a9ad54968601a389a0028bc7e7019f032002000191d6a008bed901eac0e9018593a40f03050180030a6af18d01aaf8a5029288b008afa40185ff961f03290180031201858be229bfce55ef8d5db8e740b6bb3703) (W 0xf828e09f69a01e8d2b801aa9eb65390f503ee03023f98fa1f99d81581f0028bf68f358a9a29a8b501b703280214020102d7b2b03e9fd701f7f39306fe01b2c4df08b3d6019f030f0202020002050216048003000203021d02031483870abcc00aabc50497f49b01f987a05b0300020302087f9f7f829f56a3820fe5884de7e201d8dfeb3dd9c702ef031429b4dd7ed0c855f1ab0fb3b157a1a202fde3c25f03001494a73ee29d2ab2ce0793d12694fe02958ca801beabda01bf030e018003080201020202d4f5f9028be59803032102070205021e0280034701bebdf07ebfac55e08f0fa2954da4ef01a1b4ec5f031d0ed8d01edad00286d6f21986e201ffb9a363e0c4019f0302020002020203020001e9a68a1ed9920286d5b41985a40190f29b018f0303020a03d3bdf81ea0873bfeb735a1fa02a0b0ca01cb031602b9dab0029f9cff0198b48c07035101fcf7a3428ac502a092f702f7a401ee8e2f03021eabfd0184dac30480e8813dd1e147030904800302020b020b020202410490da04988ba601a9edd35df1dc02870318022a0481e2d93eccb90303080204021c020002150227028bdea554cfbc0181aa9f07030102020200022506ef94028bcca74cbdc70281c5e71703097ff4fc308a8101f596fc018a8f962ab6937fb3e352a0ce7f030001fef3fb01ffefbd1ea4ad13030c7ea6eb03ef83b401bfef800ba2ac)) (W 0x28103481eda84028bb7976ae19903ae9c17030e02800300028003181ee9e826f4a00eea97018598b2019d93d363f5e00189bf9601f7030b41034372af890184c5a001fe99e0018bbea64ad58611d6de3f030105adae7ec89d0ec68f0184f5ed4b9ff8018ab9d2289cba53f0e501ff03027ec5850ec2f70184f2d501d5d39a019defed53edcd03c7030502020ec9920184f8f03eca920184c19552b9b755dc9b19bb8f018fe98901ff030002800302020b020c02080204970231020183022a020d010a027d0202022b0201ab01fe9fa101c7ad08ec9a7fa09601e3bbcf3b0332048003317a92ad0294b809b9a55bd7fc31ef8909d8cc3f031e0206025b0257010801ff8aff13bfd9198fde0191cccb45efe73b0308020e01fed2c601a49bb1189eec01ff9fa60cf9ef3d030c1993a401a58fe9029eedb30703260103026c1f82eb60fad45ab9029d989e54c1cc3b03007ef0ea0b9ec30280f0ea519ce6018ee1922f030702c08603fecc8940dde773a3bb1b0323021402bf91f13380fc01c4fc8813030e02bee59601e3f0d901ccc3e938c5c82b03060180031b40030402097ef79d018c9df34bb4d312b6ab2703017eeceb11dade55fde6019ebfb95495b3018f03003ecfa4018bf7884b8de855e1ad128fc001d1aaad3f0318020202000203028003011ebdc82089962585d901ace3db0197f6f701a992f501af03000480)) (B (B (W 0x10480032a0200020901100110022a02000228048103000481032f0118022702110105011001260280030302810346028103190281033f04810300048103003f978618a9a201ff97a613888f27bee45ba7ae02d703020281030e028003010281031702810306048003000480037602140280033501450102010901290201c502fef1fb46ecd10eeef47595a80ef0f0670301ca0231020197025647908069ec0dced202bbb9f775bf8203cde9019f0320015919acff09dfde05d78f01ffd9a10acad10fb5c202afd5c603bd031509fd9a01d394f40692870280949915c9b004f1db57a29303bd03267ebbdd0de003ace5a501d1afff01a303150207048003220107010001140102010001fdb68f0ccce402fdb4f70d032101fcf4cb3eb8a20ccce42a899403dcef843d03104781ad5b990dbfff01d6d4973df7f86896a35f030401490153041501d2fac91a88fb01fef2e95bf7e8019503021aa4ca01ff8eb83f8aa85c93b72d030b013c01d89c8b01d2d5b206c9ca1ec9be39ddca018d8db516b1d17f03100201aa01fec2aa35d28d33e3935cfcf701b084d93703028e0201ff010401019302ba96ee0ebfa00482c3a235d0c73303018f025f012f7ecac202cabc5ac4da7acccb7ca2ee0184f09e3f030f040282019cabb23ebfd2028b8b8f06bfda6abc892a90c46c95db01df03090edad52695af01d6d3b355fcaa01da86d8) (W 0xd70289bc8c02a7031c020002000204020e020702220201020c0202020c0202d00244022d024902080248010b01fecbe53ecbc80288a9a40185032d0201020302101797b33f96dc029c9ecc01a3dce54b03000201020a178cef3f8c98029c948801a3c7dd2b0348021455ec9c5ecda501a0f901fd8ddd0d91028ba7bb3b9184039f030101311eb8d001acfcb729a2f40396dfad0184e7966aa1fa038f0313022802dbf0e3149ea101cbafd74280b234aaca028f0310020a022f011a03feb9d406b99213eea601cbafd741d0b709adb033cad401bf0301c3020c08800302022d020402120480037d012c0201c60280030039bced01feecc001cbafd74283c509e0be34b0f05f032902019a0201b03ee8e52eea9c7ee8e10fcec73eea9d149df002dbf0b412c1ab03bf0369020f7eeb9b2eecca01feeb9320b6df7eee8b29d5b101c892269ca803bf030301007f98e95f9bd820e4ad7f9bd92a82ff01f5e026c9f601bf0301fe02280200020280028003029a0101a5010612b38a01bee0ba1edabf02d5acf0018d9eb602ab030001090880033115858902ffa8cb48fadb04a180650305011d0133022f5ee7d341fbfd7ee4e401feead454b9a1049ee34dc78f02bf0301ac020396024102600eca900acabd3eca9102f0d7e501bbf3a93b030e0880031b010f21ed028bbf8e02dbe9be33e6ca12adc224f4f102eb0301c80201f301)) (W 0x32102800326018003380201b6021904800320026902018f02000201ec021002270201c6019ee001d898ec0bd7c201b2d2c367eddb3b030b01fed5d862a501d7dcb10bd7c201b1d9cd66f4e502f5032d0202ac038a927ef0e917af8402e6beab01d0f4dc7303060480030701ff81c1018e8e3f81b90bd7c201b2b19f02d1f067ccb705e70362048003200201aa7ee2b901d7e79e3ee0bd0bd7c241f7da01b1efa7678abf03f5030f7eeaee0ee8ea01d7efd33ee8f20bd7c242808f01b28091679ba905fb030201fed1d701d7d8b03ed1cf0bd7c241e8ec01b1d1cb66ece303db032154f98c01d7c5c93ebee801fec2e841d685729ed77b0301950201b30205fb15efbb01d886ee3f808d0bd7c201b2aec767c9df01eb03080202cb02c9917ec9a101c69c0493b6d2170301e404d9e03efdf67df33cfefa2ecfb002898e8001af030c022a0207026701d7fa923ef3b10bd7c2428ace01b2958f67b0a77b031802007eccce17af840184fb8802e5f5f50fd5b701d0aca67703018b02020200020c02300201bb0207021404800375020c01bed4d93ecedb2296ae01fecefb028babf01debc903b90301a1018cd70f94e33f8cdf08f6810182e8c101fa96e25f03510201020502020204138b1f938f01edbec81e9cb71fd3ce01d2aaa902dd03018602110201a102210200020102060203020002000208020102062eea8201fee8cb))) (B (B (B (W 0xf2a81281bc0185a3f554a8e201af0300028103050494980ee49501fee8b309d8b1018589fe40af9d01db031b0ee5833ee68301858aec40b08b01d1d7eb570300048103120480030a0481030902800301ba01800301fa027f0247048003010280030401800326010003ab81dd0afec51ebe9a19e18101e0c0b313c7e45f0300010803aaec980ae9801ea8d519cbbc01e0aaee13b29f3f031c048003080180030902800301b42ad08b1eff95019ea8eb02cbe5cd1fd6f60297031d5686ca7ee4e564d502be9ebd01858ab73faded03c7031a3f8fbf0fb73dfa019ec9b7028bdafd1fd6f6038f031f0201930480033e020002030200020a0eddb10386b514c5ee018ec6cf038ca8d170e5d25f03000185a33f85ab0cf0d901e2aa02b1ef800185ab8501be03020201ab0fa39301febed901e599f801ad82a258b88b04c5c25f0374010301262ac1ed1ef0f7019e8caf02cbc9911fd6f60197031e55f5be7ed3d902bdfca50184f9ab3faded01c703173f838831c3019eb0c9028bcec61fd6f6018f0362028003230218020c02100281032a021f02010223020d04800304028003050280031a04810300028103050281032c0280031306ea847eb7e626ce8102ffa99509abf43eb7d9298d8501fb03000280030a028103020281031004810301b1028003020281031003ca20cd831f83ce4fb0a1328d019eb1dd01e6afbf01f70301) (W 0x20f0201dd02080201a0020d02018702800366021a02016fbb20bb8f3eefc356939e02d5a39a5b032502020280031d04800321020d2f825ffb13d7c606a2bd29f39f03eabb36f1d27f03403f82917f828d12efb901aaac963f83c930cc2bc3c461aedf02ff030b06e2c601fee2e6019dcdc754b7cc41f9eb09d6e46d9c8001fe03130208020199020301fed6a402efca01ae3ed6874e8bc455f7f95ce8fc25baca01ff030901fed6de01e83ed6c114e69f6ef8ba55f8b347e9da01bf036c0280030d021502507ee4c902e4c301d4cbaf67a58515b1e41f032902581795b101e6e888028bd8e13e83e81e030002800301010f0101c814b7cf56a4b07f85bb039ff05885b201c2e4c801cf0356022c4defcd02baa50184ea807ebab501a9e3dc01ad81ec77eb9801fe030c02070208020802564da5c801eecbe5358ce5038bdf961703230101860180033d028003151eb6bf03e3d801acfaa60eb6bb02bc8cbe0aaaea0184e58501dba9b003df030001bed202dbefda06e884019dd38504e29b41ffa96da1be039f034f01051f94d37f94e3048ffe29febf0185c39d56b6c74f8adc01f703760228021c3ef9f078dce212e79843dce902b798d467030c048003040207020d0200020306ced954c0d503d690cb02dae5a101c5034f0480030002240101970230021e0106021d023e0201a20224021d02018f02280201e702180162)) (W 0x2030201022f02060101a77debbe7ec0967b9be55adb8601f089926703193f83be2ad5a754cacd7e8edc018ac3f9019e0301823ed6877bb1de01a9e4ae5af0ff01f09f8b11c4b63f03077ed3ca549ad27baf995aeeba01f09cc601ce0301ac024705dd923efab8158157bfce07ff892f030201018002410203020002010227021a0221024d02010238028be1d5169034cee401de8c3dc7bd02a703605483e101febcd13ebcd155e0ac01c5faf20184e2ab5c9bae03af030001b2bddb3efa9c569df70180cd8f5d96c45703650a919c05ecc99d0303650278428bd001fef8ff019cfa9b4cd3ff4b032d02000223022b048003053ef1ab039ce302bbf481019aa7e50287030c0e85a703bfa302bc96c1018cb3de0f0307020a0e888702bc99a1018cb2ae07031404800300020b18ab9e0287839673ca8d1303000f80fe0f868002c5a2c57ffa9a1b03060262021d0244020602120200023a03b8cd01febccc0ac1a60183c1cb0184e28d4087ab01e7031e02020201a306d7bc01fed7dc52f7b918a0f502c0b6855b0317024e0280031d020602100408021b020302000251021502800347020302510114010a020702010207021902dbe6d4028dafea03032202017f8a9e01d2e2f40284ee8e0b035c041a02130201b11fd48e0aec9c0293bdc7428af24b031b02610280031a016a020402000213021b021a55bcef7fec870497b0)) (B (B (W 0xd3b10297030a088003487ef8d00b88b56af4ff02d2949d33d684049b03140222088003160102b201640280032001040480030201dc939a0ae6e4019f849e41d69a2703000214021b020702090137022602004ce6e101ff9adc1a99cb569feb0b93f230d1e902e7030b020b03fecfa819cdf57bb30289d6bb2b0300021e048003000200020002010200020b020202030214020b021302357f80f44293d729f5b301a9d9d60c80870689df1dcdee74e69a02ff030e06eae101feb8d301d6b1b103c2a90282ac8501cb032c0203ca026f0209022601fed4d309a9fa089bac01d6cdb176e8ad7503030127026402110203028003070106011a021f0187822ad0c7468d9802b2fcd709d999308a9d02bd030955c8ee04d4ff9724fc8a01bced9f27031301a99bfe14a7ed0282d3ca01978798078aa53be6d46f030801edf33f98ca3596e168efb33683ca14969001c3a7c906af031707b1db09d4f47fad02bef4f472af873dee01db03018c04bdbc7f92e920dc926b8f9803a2c06ce8ea29efcc5690d607af0300010601fed8b441eb8701d6d1920481eb1ef8b468939e01d7031e20be9b40ffb97ff5e359e5c547034729d988419bcd018083ed0d978c018b032c0480030a020c0122020199010e0119088003020480031a022e12a4a514e19e3fd8b4019ab4ae1b036d2adb980190fd01d789fb1fb19d68cc87029b032260eddc2a) (W 0x5581bd09c5a83fea812cb8d90f03084ebf965692ee0ad6d940fbb26af4d201f2edb33f03242a94cb0fab97029fedc92e94ae01b9e1f03b030b01d7a3fc0fe89a2ed1b101ba9ef363030973999034fb9101858fb92eaad101b9f8933703001ff9c66aecf45dcbf402f4e6f91b0300568ffb20bd926bb0c05e8fc001b3f8ef3b032f011d55e8d52095ec6b899a5de89a019bf68901b3d1c97703060fdfbd35999452a2ec019cd3a101aa8ab4670320022901723ebea503d7dea101f4a1da03f7bd0f03000101947ef2f301aa9c9a01adbaaa1bacd501aaaea6370304ec020002180217010a017601030101d57f8b931f8b8f09e5db7f8d8f02e6855da9a86fed01d29bfc07bb0312088003393ee5a314)) (W 0x1b4f3f47c98963703100880031802fada9e079be525ff8301aadbf61b032b1f8fbd0a92a201b892e801c8d3e92d03321595ca4bb7c702d5a8fa1eb7bd72d5a002a19de201e70301013804800300020001acffde59c901fedde101a99e8d66dd07bfa86afb0185a1c503fb03000ef88554ccb503e9de5bb9db02ecb1b164a9f401db03140480030302030280030b028003000189f2b341ecb00d86ef759eb902a4d39910e1a05f03040880030e0480030801feffc904ace63effc93e8601e293d34080c904d3f426b0de05df0300048003190203d6023d0271020202038d02500280030e01bc93d602d5b9b903819601e3f90eb79c019195ad02bb0317021a022c011601250109048003480209026029f59301adb1827f8cf502c7a914bb920185e7c26f032d01d1a902c101fefee70ecbc6028d98ff4f82db01af031601120200078afa028badee519ea5230302010101ab9b01fed8d90e81eb028ccce30280e4f8018f031b02171ef2f942988154c7c47ef4f911fe974bead201adf0a526b89e03f7031502017f93c904beea0185dbdd26d3e56baf9973c4a101eb0308020b0101a8023502260201023a01125efbbb01b0a9b857f9a001aa99ae57cf9201b30306048003005eecb401b08baa57db9201aa99ae57c08b730344020f02050206023001220205026909d6f7028c90dc2cc7f522929b01c78feb790301a2012301)))) (B (B (B (B (W 0xd4ad04970333020902019329b4a702f7a25e8b02e8e1f704fc8302948d8402b703380212020c66a67ed9eb03cef28007abfa01bd9b990497035808800307020f018598d20ef2f0388fbb14dbad06faf801d284bc66b0ba02ef030501532a8af602b9fc6ab6c67fbafd01d183f90b9ed95487cf03af033202340201810223014c400301019ba7019c8c9c01e5ae950b031e0ec282069df402bcd3e45d84e301b08cc50197035903d29101acbb03dca001e4d1dd1703480180034c018003074003060edea903dfce0cee06c9d401baafbb0afe8801cfbfc97f032c0137012301160181030d0181030002bb8a019ecc8f03dc911dcfa82fa0fc03caa6d63f030b41030841031d41036f4103347eb4c9028afffe08b78a7edcd234b2ab72dcaa7d034c018103130200018103019841c8b801feb5e755d9aa02d3e09c0f031f40032409b91596ed6a859d419caa01eae3c602d1b4b83f030140030a020a01e682c44dcfcc019dccdc0289eebb0f031721030902ffaf0596840184a3f302b898b701cedfaa2f030441030401800301020740030f7f89db1f89d729b0ab04b992419eac01bdc2bb01d7030840030b028103000181030401800305018003004003667385b602d5db468f977ed5eb05b5b90180d7ec01afd0ce7f0329016502800302400308028103020181030802810300018003070181032240030616bcab03a3b1bb0b) (W 0xd5bc01af032a012001fecfdf54a0aa1ecbd809c0930eedb1019c9cde09d69101d286f94bc9cc03ff03181493eb5ed701bee09b5682ba4dc79a0295dfde01bb03230fe3c02a8d14e7dc02baa0f334d5f20198facf77030301fef6d31ef2cc07a4f909e78701e8b4925390f503d60304010402d595bb7ec2f3208ca82a94e037d9bb02838c8f01f60322010b014b01043fd355e3b67081cc0488bdb402a5962f032b0203020a0efaec02d5cda169b3e936ecf5019303010202010f01760ef701e5c92ae0e86bcec4028bdabd52d0e901d7034107ff54acdb02b9fa9401bbf4d64b030053f19602dbabd102b9becf02a0c701bafdcc2f032301018f021f02090111020d021001427f959c2ae78926c9b96bdb86018ad5db1692f701af037002452adba126bdd16bc3b601e1efd952d0e92f031101bec9b103f59255ebd04db0b00295c8f45b03001495ac02b9cec333b19203c492e129a8b52f031c01220280030214b4cb02b9ede214e0c90184f1b601f585b71f0339198b02ba8ba00198e4fc43030002dbbaea02b9cde81cf8980198a7c40f03151ebcb001879e028ae7940181b1cf470313028003090101f8023d01adc390019ccccf06a9bf01bcbbcc0f03330480030204800301a104800303028bcaa97ee329e98956a2c657d2bd5d9fe202d7030102800305023b02004fb9850ed7a202dd9dbf01bdc5c353030027b9be07)) (W 0xe6985f03250280030a0280034e01200480033c7ee4f7018fcffb0fc8d026cb9509d785129bdd3f0302011f0145015501029f0201d2020402220202f602320202ae01fefcc93efcc913cbf03ffdc97da9d0570315026f02800325020102020264020001d6bc8871ff0289d3b560cbb61703146bc734e088028bcad94dabef01adb1af02c70319088003346ab69b06c99e759292019cc3f502dbd8ea0197aca7019f0331022601d6b9ec6fe302e8cdcd01cce61703580207012306b9e90184f0aa0196fbd101a3e0d506c9e802fad79b3f031e021f02190212020902413ed7c402b7c3fc1498f234a0833fd8c46abcc25f035002800304026b026722bcb60184f3f502bd88a055e79f019a8cde3d03240262022b0feea8018ee4ef08c07f8bca0eaf8a01d3030005eb509101fed6a632d7c3530302023201fee78110e2b741fe96019e88ac4ccaca570301800480030555d9b437bf3eb7c7029df0a20f9da83fb8c702fdcdb902f703019004800379018eaef37ed2c801ad96ac4180834b0304020904800315010a010101717f95d31f95d3018ef28044921fd692019ed6cb770324048003700201d0020402050480031e020a021902140201b30274020002030200020c018edaef06febe7ec201fefede4295e30fb2d509f2dc7f030183020802fdd201ff81d601d78f917bfed841fe8b1f030204800304020302060216020302)) (B (B (W 0x3030280033b1eeece0eeeca01f6b419edc302d8b8b90189c48501af03490481030004800308010808800300088003080881030601fec5bf3ec5bf1ad93fc6bf03bbff8137030601ff8b8f04b5b30ea68b01f7e89a4703180480031308800301020f088003060281030a048103160480033b048103180281030a048103435f95c002be9a1a91ba11cbcb02d3cfe101a7032d048103221eef815feac102ef8533dbec0aaaf302c6ccd301e70302028103100480030102011791fc1f91dd1fed9855b5c301b1aaef37030d02180280031704810300028103080281031c028103050281030134c69201beb0b20282fcc601df9cd158d8cf5b031a01feeca2028aa6b53398ca0b03090281030e0288d20388cf1a87c07ee99002d3bbed37031d02010480033b021a0401020202030434020a0481030408810363088003001ef9e051d31fba9f02a3a6d202d39e9e018f03003edfe501fee08501e4bd02c1cc018eddbf02948ac3038f033c020202000b96dc0f96af04a3d001d2d9a801dcd0f155c18f0397031c0215020005998106e48617ce916aadba01fed9fd019703000113020f0210020002070202020f02110204021c020107edea6cbfaf0280f5fb01cb99d90f030f65af14a5c43ee5b75ac903adc0ce019c93ec03cb03130881030f08810300028003290280033c08800305021f02800305020302800302020102800303) (W 0xa240ba8e059b030b0185c3a901aabb837f95d040e3bc1cd8fe01b3030e0107010101c798be01ff9cf83aa3d60291035f028be48862c901ff88d566dcbe7103018c7f97fb0395f901aafffa019892cf02a30303012c021d14cbe816f20f97921fb792028295a57ddaaa03c7030201ecb10195e70192add31bf5b0558bd4019cdad9058f03000386d402ed9e0296d59a09c7d10f89ad02b9f78202af035b0101f202020206020008800313021502000185a698299ef208c7c92fd99b0280f8bf40c6ab02af03350101820200020302d5bcb2028bccfe1eedcb158ff701e6e702c703120208010301000209020b0103020402000107020741fbf621f0b90188abe529031202000e94028bedcb68bcaf0182adf001c303020201010a021302100185aea546cde401acc4df0290d7c9530308020310a2eb4495f202b998cd230302021b07b7ba02cdfe68a350bec92fbe9102dba1f202cf0306021f14dbfa0fce9903a18d61b9ea038783c901c703273af6219e8b0188abe501c4f5ad01d3e1c402c7030a01043fd0b853829602b288b17db88d0283d39306aef102db03290bbb9353cbb40efb9901acbdf90283d39301ab031f078def02dbaad31fefe77dd9c701870309059dbb019beb0192bba31bf5b004d99301e49cf65f033001ee83fa03fea3ae5bf0f404d4f91b0304569af401feeaf20191d7b14e91f822c3fb3703083287)) (W 0x7ee8af6ec7be10f8dc029f0360024f02120edcac3ed6d202d5aae53fd7d20182b4de3fb2ca3f031a3ecc9d02d5a0b001a5f8a30d030e02000f92df0192e154e7e30cc78134fdea0185e2c0019cd7d302fb0358021f7f87bf028187bf019fcec20d031902240226024c01096e920484d22284da6aa1ad3faed241e3e2019c989d01df03190588f17e9db47ea2c101daeaed0497f04f03170480034104800303119cfd01fee0df54b5c502e4c301c3ac8e019ca5b502e703010200088003120202c70198dbbb6588da7d8d02c9c317035b022703b0bdb60184f2936bacaa4303018b02018a01360201e00480030102703eff8e0ee7d303c0cb9b2a0313021e020702000106023a024808800332010401fee1a03ee1a051cff805f78920c1a60288d7f001af0307013f0480030308800307016002018202227eb5dd5dd8d15f98d703cfa6e94b0303026f1f83ee7f85ee5e8ad36fe501adaa8101a2e7ff02eb0307010801d7dfd70185a386148de427bfd70195f8844b939c7d03050ee2be01d7e9a70185acd62df7b4018fd3c844eee07d03000180031c01010ee39301d7e9fc0185adab14988954fd87019682a91deab67f03130258020b3eccf90185978902d59bea53eef969b0e81ecc807b03083f88e60185d2f614bdd427efc70196a7f402e0ca4bc38c01f703050f91b33f91bb0185dbcb2fc7e8018ee0fd02f1f443fc95))) (B (B (B (W 0xaed39261f447030402000204020802d1c214b9f301b19b01bda4b401b0aba93b0312018103060202028003010181030d0280031d0281031401fed7bf3ed7b706d7c72aa8a96199f822aaf315aef502e3bfda06f7036b0281033d048003019d02632ab1e83ee0f63ee2ae2addd501bdc39b02d2ecc2069b030204810307016701fedf8c05af9902deeb01fee4eb0498fa01aed28b01db8b06d6f803df032801bedcdc55fd917edbac589fb97ede9c56d4eb01f3032704810301010301320267020801337e81ce4b56a2c001d5f8e441d8800387030b02030480032904810305048003150280031a028103000480030402810301a70fd7b13ef4d201fef4f21ef5b03fa39e019ccd9a01d7031001febcef02bcce01fec2ce01aeafee5303140281032e1ee6d04be6c01de4ff26c8e20180c19502d2f7fe5f035f022c020a3eccf501fecd951ecdd314cba612bdfe02aa80bc72bcae02df030061fde93e8dd87e90d001a085b402efa7dd37033001800357011404810316011c0185b509f9cd35a10183ebd15e8bc157cefc7703460fc9c312c2a069c7f57fe5e8018b030035da01fea99b1286c868d0c57faa905b030920c89d01d5fa99028180e743032003848201d5d2a50280eced430303d7028003021ed59a0ed5964dcafd4fd4c41badaa19d48f03b1e5f701bf03033f8e801f8df9019cf9c74dafe1358bea0f9e88019f03) (W 0x6c3e21ec3d603af94c901e0c5ef528def019f0311020502000233088003070480030102020210059de501939eb707a3de22efb81b9cc30298f793099703200ed1e73d84a702dd8ac902b8ad9e0f0306020c02010213011d04e9bc01ad8d9703af9ffd06c9bc01c486c65d032b021f088003010480030e08800302f708800301bd0101cc020c3ee9bd0fcfb614e401fee9dd01adada634aba001cbe39c07a70302b1010602d5c0a63eeddc01a6bed12abece17a2d62787c202d70301c202050208020c02410205020f02140275088003160221020004800300020187020e0225022002390b8cf00cc104fda93f8cc454e18e0284adf301f50341020292022202300204020202019f0280030804800301bb0100011a0ed5ac0ad5d902d5aa02f2e6f90191a7e502a9dfba01d7030f54ab8356b63ed6be1282f804cda1b402ea031004050ec4a40ac4d102f2d5f1019185d502a9ceb26703530235088003380200021802777f96b90dd3d807ccb902bbbad00f037d023e0227021a0201021e020e02040880031e02370201021b02020201020002130201c52a86c9548a9c16b6ae35cf03febdd701a29c8803e9037114bafc6acf8814bb8137879001fcb1a84f03010105020902330201890280034014c0f70198a7d70297fdcd49ddee0a80821f030609d2f70af8dd02f3848901ddeacc1b032108800320011e3ecec102d59ff5)) (W 0x8e01060278011d7ef68801ac92a93fb6c27393c055034d021b02800311010b0480037008800301a201020105088003000101990201a3011a010f0101920201a8010101abe3d57eef8e019cc0844281ee4becf267036602010210028bdbd201908c3f909429eab24df8cf33d88202ed03010ee3f906e3f701abf0da02ba868301cee08a02ad0356568b9076da7ef6e001859cbc40c1da01cb03003eb6e503c4adbb5481f901aca1ac270331020402020102028003200180030802427edad714a99b7ce801aae1a50190ebe73b032c027702230217013d0480032b024e014301feb5b954efc553fee5019c869e028b80dd67b08501dd034002d8c2e102b8d9dc3298c10c87d02b037b020102220102010a020102d8ed850e87c376a5d129031202d8a6fe0ac3e002b7d502b5eac178dda65703020480034a02250480030813be13b2a1028a98e001edd0da6303107d8903dcb8458fe4069fa003d0cdf63b0303020f02767ed2d001abc7960bc2ff02a8d28511814f0301900280033f016a022502800309010d04800306022b016802029102130180035c0112025a1ee3da1602a0c0cc36effd08b9dc02fad0a402af03013ec3c804c2f9c26ddff912ec8d0187030602000b02ba88dd01a7d79b02ead50386b901bc91dd5f0304020802010201020302090237021401087ed0c504c393ac0ee0c51385f76bf5e3048f0334021801)) (B (W 0xf2af4aa21fb2ee028bbdf1019eb3a702af033102320211021c0135011f021c02000202025d0203020702360faf1f8fb354bbe839e0a562fcba01eac3a601af032b03fec89753f48c3998c961ed822b0305020e048003216281a603fe88e101d48bb14e89f61b033901c6b0ad3ebea2029b898a01ee893fbfa201b2e2d8770320018003050ed0886acbcc1ef08803c38e9717034b7f89df03a0f201a9e0d0019ea9964cebb401ad03090480032602d3efb702d3e2fe41d0be0183a2c61b03070480032a048003180f95c601a9eebb019eb78120defe02f7987d8ee602b7032904800301ec020302800301be0497c402d3edf102bcfefd019a83bb4d034102200280030501b5c5dc0183d89c0280d89a01b4b7de018703084da7ff038ab9c0030306021502ecceb509defb0193a3d225030409d1b302d3cca102bcddad0199e1eb4d0315021602323efc8950e7b702859ac70185a1ea21acc105aca15f031b028bc8e401e2e1c505030104800332020e023e0480030801ff88d11f84ca38978671f7834297ba37a2f303ad03490122028003017edde4028ba9a601e2a2c913035202800301950206014e02723ee18b55f39402f8bcb61baed31b0372028003000480037f0280035602090280030302800320028003160201021b08e89d3e92d901d68bd401feabb701cadea32f032702800340024702180180030f048003380480) (W 0x82a10187031e04bf900385e8319101bdcbdd018086e9019bd0ca01b70324021a02297f85a401dbee0385a85e8db701e9a601adabb301a3dac803eb03018001bee4a57edeb609b8f012b5fc0697ac0199b0ea01a38cd501f703019101bf889701ff82b914b7ad1f82f717a4e208eebe01bb030a02027ec1c601a9eaed01fec7b601bec175d2ae0180c3c73f033f022e028003063effe301ff808314b4f7019fc2b469c88101e50301837ecdf401a9f79b01fed3e401c79ef94db09f75030602800310025302180201f60280030602000222022d0480030601eacc06edc238b1a9049ae60283fff30f9baf0280efc3019bf1ac05df030006caef03f8930288a9d34787b20280ccf001d3ddaf02af030001dbf806deee38a2d5048c920283f19f0f8cdb0280e0ef019be2d802ff030020d9942cad8b04b4931bd2a7028188f001a8a8a402b70304020206b8e103e685028897c546e3960280bae201d3b99301af031204800303048003000280030902030211020c01510106025b020c021002000edd8b01aa86c002a9e799510353014908d5fe02d5bcc501d3ddcd04e3ed02fbd555be9f01bb0316022f0201f67edecd3edcd10185a6e101aa85e754f6bd22b88268c8d46ee1841de3ec03ff034129b6f83eccd7018596e701fed0d754e6c322a88868b8da6ed18a1dd3f203ff0302ad0201970202d708800316088003030383c4)))))) (B (B (B (B (B (B (W 0x232931ea5b853eccd7fa2e501accbcb01bcccb003a1f301ef03021e90d0028af08c53d7e54edd01acb6e33b033a02d5fb3ebcc501a9caf002db88ec270303028003018401030480032e0480030101010280037b0280031a048003070280036e6dd927e68403afe0fe070319028003090280031b02143ef9bc0fdfb501fef9dc08d6cb54b993018eabc426ddbc01ef030702e09401858fef7ee0a4019de8ed04e4aa01d6aaa101b703320219020412afeb01d7f0bf03033c01fed0f053bee073d1b901d98bb1018703003eb6cc3fb7cc02bdb8bc02c1919927030702050184e4802997ec3fd9cd0195dca301d2a7e20bea6f0320015409dbc51f82d37f82e3019eafee0185b19d38a4df2e85d3209b9903f7030102800302048003040280030a0200022302080480030029bae17ed7991ed7997ec19b1f97d802d8b2a934c9d801bf030c02010201c71ee5ae07989e54acc102859eb601beb0a7018088d35f0300023e02100104011102003ecdcf1bddcf7ecdcb019dc5d702b99ad134c08a01bb034b0fd0e202d8bbf532e7cb4303000f97b701fee5be02d7c99f32aea00187031020a4f70481b78f2ea9d4019593c4028703132092b4048192892e97910194eebe018703110205020b2982c87be6b81b97e701f8f09d69cfbc1f0329020042929e0280fcfb01aba8f318f9a10f03020280030502020203020c01859ffb54c3) (W 0x187032e0480030a011f02019429c2a263c19720a6df039e85926bc8954f030c428f8829ddaf02ada1c56bfeaf63030002160201a6021301d1d4a1109dfe0183fd8601c9d1a465030a0207022c010d01aa98c209ec842eb4ce42939005a29001f693d901ee030004800300011802060480031902190206020254a08506d1db02c89bea7cdfb02e030e0230024b020b0880032702160480036e025002800316020c01003eb497149d8d02b9d6a402d4edc533c0d40198b08001af0304048003040480032902020f8ee71491e402b9cafb02d4e29c33aa820198a4d76f031302210101015a0241021401010101a23ec3b3299df82b8ad122cfb001c584ad37030b0180036a013c018003018d3dfbe003c6ffcd3484e907033b011b06f0e5028bc5c60280eab4070340025f020002010201010201ff839f01aaf6b856fd8d01b88a0387831f03020106010a01feecd21ec29b01e384914283d719c6df1f0323020b02010207021b0201bf29ee8a5eb1860acfe1019edd9d2d033201fdbaf902e492e41ec8f14b8c9b4d030f7f82987cfad703809c1589cb20cdda019cd38e7abcf901848a01ff0316010701fea48202b9c5ef01ace7cb01989fcb5903010109048003040480037f0129010f048003090214020a021602180280032e02d5a7bd1ed8d601e0daef430353024a0105010401127f88ff54dcd33fc9b940c5a32b03581e)) (W 0x302028003000181030e7f82e10cd19b1f82dd20ceab01ada8f01bd1da01a9d88a02ef03040a88e90c9fd01ed1921aeec401e0b5e46b03060c8ab31ebbf52087c301ace2881ac48a01e0b5e401af030d02810313088103060481031701ff93921ab086019fdf3f938a1285dc58c7fc27b8fa01bf030801fef1811a8df57dce3ef0f911e3cb58a5eb2796e901aff7db02ff0328048003010202e00f85fa028187fa01c689ed0b03110202020302030205019a06d1893ed181298703c2d5b402d793bb01b70300020406bfc83ebfc017c603c2c3f302d6f1d3370308020a010101040102024f1ed3c20ca280028bb0e401e786c373d8a101ad03191ebefe0c8dbc028b9ca001e6f1ff73af995d03060480034b01fec59d658e01e5a0bc028ba29258becf04cc863f03220f94e43f94ec018f9ec31287be42ac893cb7ae58c9de27badc02ff035501fecaa61ec69f02dfd87ec6af029ed9dc71f3fe2bc38801c9e302ff0300048003360383fa7eead1029efdfe73f9ac2a869e03cf913f030a10ef8d3eedf407a0e701feee9401eaa4bd548cbc09d08703bd0301c20105028003070122010002b6be7e9d95029eb0c2019ce4d201d589b10193dfd377036803feceed02e887019dc7e438a4df01a9030f0114012a7ebca303febce36cc2ed01ecbb019fa1d167035701feb28301aaafe22493b00184dcc601b197f04ef9ec7b0342)) (B (B (W 0x1f0301dc14b48801fecfcf01ff99b801c5a2e14b03018102dd83fb01bc9baf03031d028af7bd0eac982bf801d6a4f655cded01d9d89b019f033d0255021e027502360201840480035401800300020702030212022e0201028003007f89c91f89c9019cf5ad02b9b638881fca880195e1c67f0341010001810319011a01800301a401547885428af83ef88d02c29df905d7e801d58c0198f2a602bf034a02800303ca011e015904800300010301077f98f627a39e56bada42abd612e2ad018ead833f03222ab4f03ee3fe7ee3fa019f8ddd028bafbc4d8a990397034e02800306020b01aaf37ecdf234cc9102cdec0397e58801caee02db0301ee3ecdee1f8ded3f8db5029c95a510a2dc5b030a020502172ab7f520b0b41ee6ff019f90e24d8d9e02d2f8dc02db030604800319012e012504019604800301048103000281030302810300028103000281034c0280030041f3d206e0e001d6d9f454e4e30ad4ea03a986a502af030d04810308048003206ad5f22984a201bd88e607030004800301028103000481030001d6e6de54feb702fa91cc07030002810300048103090281030002800329028003000281031d7ec78504b8d6e65de7d40703030210048003573ebbd30fa0ad01febbf34ed0c401acffbc25cee2029cee9503b7030006d3bf7ea1a226abca03fea9a155c38611ead9018cbddb01bf034b0201b60101a601) (W 0x901680101dc0780a301a4803ecdb12e9eeb55efa32efeed0493bf95069f030b0104029ab001aac6bf3dc0f202819fa7048e030102190ae6ac1a859e3b80db03e7e3a101a393c108c703080202021502380112010120cbc64ac5ac01fefffe5ee3e950ffc202a703230880030c0596a502d5eec307d88406c0a301c7fbd7088f0309020117dd03b5d6018ef6f502b9a1f153032202241cfb03c092039cfb018ef6f502b9a78f01b30300020013fb03ae92018ef6f502b99e8f5303000880032e08f60388f601928efd02b9938a4b03020191f79502b9849803030b03a60383a6019283dd02b98dba4b03670880031002330209023101050121020502018e0785e201fed38d3ed2f02ea4aa55f4e22f84ac0288b7f4069f0301b50201ac29aafb01ad84bd41d7fb7ec0e201fec6d201bddd0180c2e34da38d03df0301f701fee48501fee9e454b8b101e0ef20afb64dc69f029f030202240480031902441785ea039d8c01faa6fc64839620e8de49ffcf02cf032116fdc20394e401fa9ed463faee20e0b649f7a702cf030201e59301ff8ee134bedc0581b04f80d620da930193f1a901df030103e0df779a0497e103feeafd67adf302eabd37eeb103bd0308018bbb04ac826ac0f20bc69a019fc4e602a780f402cf03150480031d020f02b99aa81fdce924d2cd0281f2f901fe90d27c031201030214020001fecbc73ecbc77e)) (W 0x3ee8cb0fceac08add90288e39d02cf03140200020a020b020202010880036902170480030e0208022302270197d9a80196962ee7d3018fe7963eedf22f03019c016202019b0214020b0480030002310210021b048003203ed4a91ed4a2558ecc16bcff028bb1b50193d4830182f1ce02ef03070228020402000209021a021e020002010212020c0276020102450202028003040221028003267ed0a101cd9c0493c4d2070301e402050204021601bea498029e9a7e9eaa0491a80492e0e401c70330023a02260263022b020002ef957ed5ec17af8402e688b10fe7f301d0bee202d7031a0220026f0209020e027604800312028003593ef5d1019bd7c502b4a6be349cc8270310028bca811eecdf1eed9b01e694e47cb3cd01cb03018c01ff88a9039ddb7f84b206868903bc9310c4ff01e2c4e903b70302a33efafc02ff86f47efaf80fe0de01c98415dac0039b0321020401bf8d830787840185b5d71ba7f001b583ea01ab030702060205021302220271021602060150011d02090205020b0226024f020f024d03b5851f9bcc079bdb1bcb1784a9739ebc17b4aa0289c9b205df036802140215020c021703fecbd53ec3d501a2b6e10b03050103011103fedc9a2a9dd73ed49a01a2d7eb1b030801feff9814dff61efb9801e0fdb150ce8b370308010701ff83e914e4c71effe901e182823a8ac71f0304011a01fef78014))) (B (B (B (W 0xff3a70f8ecd27a4f601add2b64eb2ba01a8f5987703029c048003061efca23efca001b283ff2792c901adc0894e8de001bb0365010a01180104013b023002373eee827eedfe019fd79e1cbd028bb9c001ad03110280036b02000214024702018c1efea84faafb4dda9a50ccf7028bc9ea3b0301a72ab0943edfa27edf9e4f8bf13ffaff5dedfe028baae012e9b403df03033ebcae7ebcaa4ee8fd3fd88b5dcb8a028b87ec01e5d38403b703127eb4fa1eb4fa4ee1cd02dbbccd028b80bc1294ec5f030002113ef2bb09c7de4f9f8a408e9820f65e8197028bbdf901df0353028003000280036b02300230024e0481037402810329020a0480036104810322088003020881032c78c60ef8c40280fac401abe2c8330304048103083ecaa74aa41eeac401cb95f103cec9ba01a70315088003030480032f3f84c80f84c8279af126b2c101adc8b127ebef0185aaa92ff5d902ff03013ea6d64ed3a53fc2b302dbaea55db5b2028af29401be035e021e0280030301800350011702310181030a020c02810316400319021102190480030a021002110202027701126dd24280c53eedda53b3ee01cad902da9da60cc1b701ef030020bbbb1ef286289e8402dbf9d901adc0f705978d01cf03330157021b02060202020620cd9e01d682c601a5ab9413030f020314a0b41eb7fb029f87c503fb8de40293030102101ed895029fc7f9) (W 0x209020e02050231040e012f020802090214026101320280036902650109014a01020101a10208010002130ec69701a9efbe01fecab512a0a50798c02d8de901d9caf803cf036a54cbd701b9a192019cc8906cc5bc17035601092ea9bf02e2e50492a064f6c94b0333011e0db801add4fd04bac3019cdebc78bea94f030203d3c555ca830582d88e56f9fa4b03120206024b01040147010b0280033e01a9f8df3ed09226f3d002dbd6a952a4d93703003eb5c7548acb1eb6a502b9d7d401acf9b00198b1b001b70305020301020201020002030218020002150200020c022e0206021f023301170ee88f02d5cdb125abf038c6891b03007f98ce54edc402ceb401cc86d20ecf8a028f0307020d0107010802800305024002250880030501210104ac010e013402000201c90214020e70c6f83ed6fa01fed79a1ed7d809b1c11ad7de01ad9ae30181c68703fe03019802180104012e0203012e02019c04800300020c02170184f2cc2884fa41dbfc02daa1b901ff9bf6018f03223ef1bc02dbf98a23a68f0ef1b4018194e015cbc603d3030270a3c51f8f8819afa701f1bacc0498a45b0304913f8aa1018a9e54deeb1faabe01a7d2fc1f03780232020602020213020d0201020d020e02000f819c01ef87b701aaaab474a08e0f0301e301570201b4039eff56a7dd01b1cb01ec8298128fd701c49ce602ee0300014703ab8590)) (W 0x985bd4b40f03013ef1cc1f9129d49633dfdb0185a0b840b1d16f031b026f74bff601c6bf0ce58903b6f4f4470315022e018003000203020540037f20a7cf10efb802dbe5ed01a0f2a759030640036a0180033d64add601accb8128eae101e8f49302df9acf1f03010157018003080280031902800301911e9dca01f0b425ffdc028ae98c02e689df37036e02800301e201190202af02000270028003050202a70273018003019209c99801fe92bf1e92fd01fd9ed301afc3c81f0303020040030201fed2f501b78afa1eb1d050d7c42703011aa93e9b9f3ce3a101a3aa8f048ed2ed670301021c3eb8fe02d1c5ca5bea8f0184dedf0f03190217020002350202021802030206020302210211021101800300025501fda38c348aec038fd09012929a270302027802270205b802040201cd02210203027b01001fe6de0bf1825ea2d00184f7f1019df9e51f0355020c0201020c0201d90200026502010201c5020801febed602d88401fec2ce1480fc03f8e401d7b6d531ba9801fb030401fef4df14b78504aeed01d7ecde31f0a1019b032606ffe129d1d109c1a003b0bd8364c4893b030002019909b0c701fed3b37890c15e84f901ab8dbe5b034602040201b7024b020902080200021d02120211020f018003030202040602010214020a020d0204023f0208025d02030227020602ffc90effc30ef185028bdcd5028181c3)) (B (B (W 0x93ea2487e00281a6ea3eb5f73d030801051aaeb8148e7989cc1ab302ae80d104a2a001b703030880030302031aa49f09f57d97ba109a02a9deb176031e018b9b3fed9401bf8f01808c980ed69b029d030f010b013104800337020402000786ac0bafbd04838a9f178ac2028d031502160201020a02010208011301067f8ef701d2cace7bc4d923030834c9970d969102d3fcdb019dd7e902ccd1b818f9da77031a14a0d547c9d501cefe9a06e9a10af6aa3fb6875f0314020402341ccec77efe840cbdbb54aaac018180850184c1de770301018003080180035002019502300184cbd939c79e34a4960494b5a22d0301820200428bde1cc9c031a9bc01a9d1de02fcf101f2cf8201b703010245021b0180035c020a16eb911eebbb01feeb995e8201b083a53d033d4da3c404cc8ef9030301940185988d01bdb6f228baf60a93f904b69960ba842cbcf201f703590480030407b6fb1fd49401d7dbea559dd42cbcfe028f030604800301a301a9cea801859b9902f5bf028ac2c747b95a97d101bb030f02130efdc007afec3efec21ac78403d885993b03130104020545fc47fb8a0185878622c4e27fbab276ee8901db03260240022c7efe950cbdcc54aabd55d6c22fd2d6018598df5d9eac01ef0312021401eb99e332c6f416d3038ef0910f034c018003060180030e02130234020313d5f7028af6ae55bdf303f3a1c5018b) (W 0x9abc06ea9601bbf0db01dfda03a4b7f701db030007a9e67ef6fa29e1ac09eba56bbee606c1ef0292baeb7cf19c02ff031702dcfc01858cd77edd8c29c7bf0288f18a1cc1a80180df8d01df030c048003470179021801018c01e8f6f702d588dd01ecd7aa1d89e647033a03819e3ee7e8149d8106efa001bbf5e501dfda03a4b7f702fb03028b012b022401057ef4bd29def00284f2ab01f1b820eee90180f6be3f03029402800330025c0180030b011a01f3d79d02a5c8a1579bfb16032d023402200201d0019ca16bd2f61f8fc601e6947f91c601ecd101f28f01bcaebd3194b103ff032e02270880030004800301aa5f92a97f91cb1f91cb29fbf42ae3b801aaabb601db033b027708800304020c02500120028befa80f8ff3018ffa038ff907a69a40f9d873a4b802df031201a2bddf1aea8a03fedbae33efaa0adcf91f030c010b0200018a8d01bf8bd142a1fa3f8a9554dee856adf02bb1eb03cf033702018b02011ee7ee51c0a60398b5e331036d027a043302c9abdf06c9fb01e88de537c8b801bbd5b3028f030c04800301a7020b022b024c020b0201eb0f8adb01e1a7078ad90185b9ac02809db91ed2a903d3032b0480033c020020d2b007e1fb01aac78d0180a0d90180b39057030720c8e007d8ab01aabdbd0180978901809ff037034302000228020002090201020006dbb101858a8401fedbd10191b8ef1bf5)) (W 0x2c022901ada4f701bdc1ff7ffd8b35fbcc018b0310020102800302020602003ef3ba0389c74f840ae7e10affe103cfe2ba01e7030c02073eff8254d3d529c88e3dbf01e292c54beade26b09703bd030a03fed6f709b9a8098df901ca98c74703030200024629c09001fed5f701859fff01b6bf984afdc11ddd8a01e7030901307ec2db028bd6fa0280baf93cd1916303050283e1c17ea6ac028bbacb03d3bf3cb4e23d0301e301800301022d0480031303fec6ea06c6a801a9efc202caac1dc3ab01b503000180030a01d1dd8f7eefb73eefaa05b7b21f8fc703e1a25cbad801f7030878f63ef8fe3ff9fe01c2ac80028987ac01cb032001feb1b72083db0283ecb85485e30182b08a750300024303feab9641cfdf01a9d3ee02aed857cf826e0323010e01463ef78001feedd901a3bfa701830302027a028c948229e9fa3eece14db19d2b03420202028c92a229e89a198d814cdea447030741ee9b0dadcd01fec9b001a9f2aa47cfc60286c6f803b5033a0207027c02087e9cd2028bb0f103c9e501a5c58e01ffeee73cab8801eb03247ee4a502e4a94289a901aa8bd904b3be01ad8ab401b996c40ea7ee03ef031b7db701d7aaf81ea4900ea4bf028bb8bf019ccdfb63b0883cb2d601ff030202800300010201d7d1cc0ecb93028bdf9329b4d0019cf4cf63d6dc3cd9aa02f70300078ff00185d9f014c4ce0196aeee65a2)))) (B (B (B (B (W 0xb4b441cf84018cf3df2f031301fee1fc01d2dcae03de8e2a9dc136e59045c1b401af030441031340031f5e8ac41fd39b29dbd33ef39f04bc81ab37031e028003000181032501800320026e7ef9f455efbe5f96d601bdf59f3e80bf019703510204024701104003080222018103241edfe5028fd21fa0a4028baba702bce3fa1f03370104028003167ea28421f401bea3b87afdd35abcf401efeb806f0301c227e001bea9a43ea7e80587c355cbc30283f5f80295a8e701bf0341038dd31cd9d87f8de30ccd9a01add59a0ce8b578dfff01bf0301a4048003293ee39f7ee39b20acd004acf702bacdc169f4c501bb031d04800301eb018103020181031b0180031419e9da5aee41ede13edaf605bad13fdbf602bddce6749b9801ff032006ffc938e5883ecd9e02869c8001aaa3d738b2be01dd03130206020b2082980f81af068ae103b7c18c3303030201c60201022302800324021e02020203021c010e7eccb92095ee1eccb909f7fa2a9ea62af6a279b7ee02b4d4fb01ff0301bc41df847ecca102a3e885018cd5be1ae4a501a7033601fecdda41e0c53ecdda75b3b93fceda019495e628c1ef7f032701210481030b0180030f0481030004810331028103090180030b040707c49605b4e9bc01afd7b7070301018103000281030e016d0201a801800301a0010901237ec09e09bfc92ba2863ec09101d6b98c0eeae867fb) (W 0x88cd019be4da01ae88d75ee2e101a703090ee49402ddb7a301bdc5c313034406f49e04cce302ba96aa01f4858318bdd71ea5b301af0300149ad02ab7ae2699de02959188028bb1832d9c875f031b020601fec29b55e5f64daad60295c39a4de6882f03100480030204800301cb020402018d015c5fe6bf2aa78c02c3c08151a3d00f0302024401019202000207020102080180035c0245021102240174048003097ebbe629a5fc55dfb901d7d8d90295bcdd01a5a1d302b70301028bbabb7eef855692d84dd7b825adee01cb03000211021f02000201973f81bf2ad3a826b5d86bb3c401e1dfe752d0e902af03000126021201fefaea019ccbcf4bf8bc23030c01fee2c701ada9ed019cb3ac64a84be099018f03019f0100010c017a025701beda833ed8c755fca24dc1820295d9c66b037704800302020008800300088003010480030101feeb9c54bfc8019cbc810bf3dc01bc9ab067030e025909f2846af3f419e2f00285032a02140201b5023001420102cf0100010501280201023b02040207020701350110020501110100014901010880030298020e02130201b30222020b020e29c7cd1eddab03afceca01e0dfc4018b034f020d0122011c028003040480034b024b020c024a02230201ca02003e9aad54e1a00ee7c41facf301a7d5c5370318024f47a001c5a7af01edeca0070300088003236d8674c89702a7a350)) (W 0x4020502111edde01ee5d87ee1aa03e2e8f00f032e0189c73eea92088dd4029ea593038fd0f92f0304020202070215020402270203020102010214048003363ed1ee02e2f69901ffa9d57dfcf60f032c07ccf63ed0940184fddd7fd0947f8fa4019b034631f43fa3990185d0e20180a3990180b5ae5b030428c33f99e80185c7b1018099e80180a2cc3b031f10b3b97eb9f5028b95870280b9f50280d1e4029b030858ae1ed4f41edcec03e2e084170308020202027f8cba1f8cf442a3d93fccf43f91a63b032a02280205022c026f020702010200021a02080208020702067ef5970185a1df25cedc0281c8b3018703030217040b021f010206cdb4029e869658f3937dbbc201f8cfc10191ace43f030401150880030f029df4a910eba601c59fd43cace402c0cda91f0304010d021d01fedcc3028bb5d34d81e31303090ecbf70ecff3029e86b6028baae8118fc001f0d1bf3f0300020002010216028003070206018391da7f85d9329097028185d90cefd53703110221022e02028b0101c007f1a3028bc7ce0eeadb7eeaca33f9ee5e8b996f0313020c6384a17e9fa51feae732e3a4029e98e60296c3963f032c77e058ac028bb5bc0280daaa028192ce3b034d02000280035601010280031a01859ccc1eeec446dc9a11e4a2018db49101d8fcf001bd0306021b020b020501a2bb964889029e80e711efb70280ca872c99)) (B (B (W 0x8800302048103130481035e0881030a08800328048003140cc88f3ed2df01bd97d32ace991703170480030009e1f61f8d8b01e9972fcff20196bfc2158ae855f6f901fb0300023b048003010480031508800302088003485682019dbdd46db4ba01c785f3270355048003193fa1fa07a28230c1aa359fe420af9801b3b989059703000880030102500200021b0230020c0205021075b5d70194eebb01eaddf76ae5b81b030a02180201ba01e7cc3f81c41f81bd16ea9a0da7e834ffae02b1df8329cd9203df030801e8b13f82a90782b116eaff36f6c46a80a8028891f103de03300149020e0281030004810317020e048003000481030202800301a42ea2887ea0cd53cd8238f1bf028aec8f01e9d4c077031002000180032e3180b401d6facf019ec8880e96f9018703010216020c01d6df91019e918c02cbe7940dfbbb0f0312020c40030a0ac204fe9cf13acfca0b0318020302808809f5ae31bad701d7c201ecc682028ce099029f03010202020c02800322018003018307ca8834a49f7f97eb01e2d547f0ce01b9f4cb7703060202c42cdbc601d3b1ec1effd957cc1fc098019ec0d13f032d0180034b0298b26fce2ccbbd3eefd6029fbd3ff0d602bdf1c601df030f010e02112ccbcd01d3a1f31eefe047d31fb09f019eb0d86f03230180030e0108020a0107021d01013ebdb101d2eed00184e29a55cfba5cf9c167) (W 0x2a5dfcf37eae001aad9bd0f032102390280030301a4bed37f8df8489cd60dfad85dbdf2019703200200022118a2a704b4f79f73a5dc07031102027ef8a401adbfdb0180faa55d92ca67a68f4f032e048003018c088003626bd0c03f8d94078da401aab6aa42a4b12ade8673bbaf05ed031301fee4cd1ee58b028bc1c201ada8967e981f03007f90850f90a404bd980185bebf56b1e901a6b8c13f030601d7be80548bea7eb7a80eb7c70184e5e255d98c01e7b0de03ed031c29d6bf01adb08101feecb77dee9720b7e86e9801e70301010c022402d5a7f31ed5ab3ed6e701b4c1a703ea57d5a73f03029e02010200023d020a020d025a0200025f0122012c023614caef56b7d07f95eb5f98da7f98db27d7a401eb032b5687d37ee5ee2ee79d01fee5e67ee8de0fcbc72696fb03cf032402040110020b02000274020002010200020002260229020001adb38e7eefb301fef5a350b6a4028703030204020002210201021102060200020102010209020b020602010217020e020802300200023b01fed4805ed6de01fed9df4db69a01a3030e56b5a07f93bb5f96aa7f96ab0ff99426c4c801d70301dc0202a414b2da5f80c501fefdce3efdce7f80c601dacd27a6fa02bf03040203020702230201020302060265020c0215021702020238022602290238010d023d021202392f80b101fefefa3efefa7f81f226b08f4f0304)) (W 0x1f703000280034f048003000f91ff3f92870185dc9714c6f553eef90196b1951fd69c01fb03130201b50feff14ece9e7ec69a4594489443a2f601bad1977f031f0184cad101a9a7ef01bcc6af7f81bb1e031a0180032403b3d49153e4dc5db3fc13969154ad992f0333020e020702070200028003290179020a021606fca303fec89629b1ff04c0ec1cabf02ed79d7e034c014c0192aeda019db9b601a9f69c4c97db2d033c01d7f6bb1eefd37eefe326caa601b5809a12a1ee01f30300022f01fed1a94e86af02ebe3fb25b5c1330300028003030102e6011001750203022c022b01d7e09e01feddbd1ed9b67ed9c6019caabc12944bd7aa06db0301d54eb03eceb804b98d825b838a3fcfb84f0303022b021602100201020402030203088003030880031c08800304020061983ee1a04dc9db04abb8af4ea492049b031755d3039ba7870db28e78d1e92ab6a7670321020e0209012602040480036a1de3b201fedac352fb8a13e8f9028be8bc05b4de01b7030402017eedaa1eedaa029c8ccf2d87d21fade947ccc6019eaea204bf0310015f0480035703c39301f9d78103e8994fcfe63fb39d11a3a05f0335149cac01abfaa202c0d8c34903000180030054a78302bb90e20dd9e947a2f001bdb2b55b033501a8ae6fa09701a9da8f53e89d01e7d4ac7503030ed7a957ad20a9ed09cbc5019ed6ab0185e3bb5dafb10182))) (B (B (B (W 0x1a5bdd3edbe508cab97ededd02a6df56d5ac3fdce502ab9de401ff030e01200180030289010a010701030101da048103010281032d01320180033502420281030a04800305028103000281030a048103192795e50185a5a872aca70703073f8ba30990e220d4d30294b693470307028103027eaceb12b7ea04a982cd4503147e92c31fdcd0129dc204a8e8a53303020280030c0281030f028003063ebaa019b9e22083d004a3b1ce33030001800302018003010181030d01800310018103030281037c046b0219023b0481030504800300048003000480030e028003050185b0e00eb48a3f8b861a8ac801d8bcaa01f1031b0230048003000480031e01fec4cf6ac2d601c1b001f88ddd63030002810300028003020280030104800302048003000480032e023602dbcc8d34c2a903838402f0cac42703040480030e02dbccc41ec4f20184ead014f2ba5495c901deaebd03ad031902183ed6cf028ba28c69a8f40dcb9c029481bf0197030004800300048003286afecf0fe5833ef98c01bc89ec2b03000280030d04800314020202092bcb028ba2871fdefa01b5cada0d9fc801e5dbf202af03000185a5dc7f808a09f4986afbde5da2f033b8c003970328048103030281030304810300048003000281030104810301048103000881030020c8e709f3cd41cddc03c5c083330302088103060481030c11e901e8cb258bb50f) (W 0x4daffd01fecde006bae8139df601de031101230157023b028003018720d8a001bf91e454e0b44cfa9169030d2a81c917a34aeeff01bf9da06286925186fa039b030d021c0235022604f4c3d501beac84448dfd0189030a20bac132e10ba4c502dbf5dd3284e8018f030502350209020456bcee019af978f8f904d68106be890289c88904d703020233021a0200020402010203020e025154adc104879a8836ada56cb5ad4b03072ea30487c4dc36d7f96cb5ad048b03032dc70486b694018d9035c9b16dc2bd028f03010282ddc21aa79002d5c78e369ad61703001ef40487a5fe36b99b6cb5ad018b030202230282c1d41a8ba202d5b997369ad61703001fd90486b69471b435c9b16da6e1028f031902000217020b0250020002190225023c02070480030187020c288fc70490d17ee3b31ee3ed5e86a701ada7975fc6ad039f0303088003070880030102222ee88456b8bc7f98c901ff96e70197d113a89c04cf0307020a010102010117020e028dbe1efdb75effbc01fefdd6018eec9d2f031305a0a001ff84941f8094018dc48b3a8af2018f0300025902029701080272010196022a013c020602180200026302800311010301020101c5028003770101ac0201a201d7feb807aacc7ef7e004a4f35699c401a6a09c03ede203e703230201021e020702310200022c027b022a0216020e02000213020302050480033502)) (W 0x5201340880034a021201ace1dc259dc50f84e001e597c00193031d01feeab4018f90f77cba94018ff4b207d29b2f0302021f02060212010001fed1be519e69e8f952b58c7bb102dbd2d601af03120104021802180baed80691c6039e9bda3f94f378dda62f03220238013c06ded10482e2c519f9800b03123eeac60efb9001afc78f019aa4ac0eface31ede85191872e9ee502ff0334022901040241028bbcef0bab8e0295b0d406f9a913c7a5018f030701080480030502290280031f0101c834d6a50184eacd2e85e501b9d3a702d5dcfb570302cc01feb890018582984da0c3018fb6f124f6fa2f0301e30112400301e4013e02413ee9cc01ebeee108c7c3018294976af0da2fcab001cf031f015f7ef3a902b5e4a16afaaf16b0860e84ed029d03130254013f01019301710102ec010101010180030c02800300010001dcfdf601bcb487018fa5b315030001350280031202620201980213020e020102039f7ce402bdbbe9019ac0a707034641035a0202894103018d0102dc0203c002340201910224020302710201800280031b0101cd021e048003000270024c0201900241025e01100101800111020401481ed69b01aa80a43ed7d702cb93d952ac9e01e50321012e023202010201d102038a02010246022f0107010d010b2eada07edbf35be31edca554b0be13c2920397f3a10286d405bf03021eccb306ccbf1481)) (B (W 0x3053ede9c028e85028ba9da02bce2ad018b030201fefbb7538d29d1b103b5800185a0f8019dfda1770330020192020929a6ef06d0d4028b9c984dcea71b031a02000480030a02170207022e06e89d14d4e21ef08401e0f29d01e4b79b019b0301b103fea5ff25c119a4cc5690d5029498fd0197033602000aabc43eabc055bec20ed6d40396e29d0294f78d7703040a97a53e97a13e989a019faa9a02adf3ce01cae2f73f031008800306028b95b67eca8001fec9f805a9d305b7a141abe501bab5e606b7031f088003000206020f048003091ed7bb0efbdf028ba2fd1393fa02afe799670322028bd3e501889f3f88a705e8824089a7019982c001bb0300028bb4b568ef3ee8f711d9d301a9c1e13fe9f735b9e3018cd28f05ef0308088003100202020402018405db8f02ceb18702e6d2f90b0307020a0206020902023f98c11f98ba6b94f80fa8c901d79fe533f5fd04b70302b37eee951bf4ff07a0b33eee8801d6e7831f8ea568a98f03db0320088003018c7f8fb97ea0f534bac226b5a63303220480034e0201020a02400203022c088003080200020a0f88f4429be333ca0788f21a88814eb2e0028a90c77ce1ec07e7034902030212020d0205021e021d0880030c09d2019cdde00390a9019eb7e201be879d1f030002220206020302000201020801acfdc829aaf740bfab0184d6c50d978c019b030402dba5f454) (W 0x1aa92c23ee99e01fee9be019f95aa03918e69c88103b70300088003050232020a06ebca6cbef70193c569b0820486c3a3019703040210020e0201021002333ed7c204d7d1028bebe8029fe9844c91b003a3030001c5b501858fc1018ea7db048ec0fb02a3035202030265020e0211021f02110208021d07c7d861b89f7f938d01efd33fd3c732878e02af034402050216024a02330223020102150204010b023c0480030304800312020f020102040101cf02000201021f023001019402470203022402200210021a022702d5c8ad7496fb1ef5e56ff5ea1fb6a402a9fa77034e021f01000143010a0185928e09a2c102ccb6a101e98aac0dabae01a1d1d31085a07f0300011901180202014b02018c0880030608800302db024c0226188aec0ed4e801fed8ea01a088058fae2deda40482d8ea01fe031802730103fa088003110880030186023202019f011507b3bf03feffb214b4811ffeca0199037002170101c502090201b5012a020f020f3ed39c028be7c202dcd1fa4c88e402c303530f93c353c601aabcdb76a4a5019cd8b703870301d7020520a88409c7f002d5c70ed5c103a0d7cb02b8b4f36f0334020c039d9e05838d01ada98a3f83fc01ff83963a8ce8039703130991f509d79b02e4f201aa8eaf01aa8e84029bb2a36f0300022908800302d80202020901007ed38c54a7c903c5cf9b0180d58d02c32f0302))))) (B (B (B (B (B (W 0xb5861b033b018d8d7f808a0f80a924e5ae2a84e601b1e9ee4fcbea64f79e02ff0303020004800300010501fea8de1ea99c42dce702eb92e501a6d6dd370303021d015602800300048003029c020f023b029fd641c4d61a8bbc0980e501acc5e101eeaa8f7d0337024b026101898d7e9a8902acb502ac96b32b033026cecb01fec4a60de2ca549cbf01d68e92670345022e02281ec3820294f2ff26a0fc0197a5c80f031401800303020a4d9cc901f3fa02dbe6aa4fcba52703000224012b020b01310201b201fea6ea19b19529b2fb53e9e34396fe60db2094d77f032301477eecc53eeac93587d8558ba401a9f8f40188d3a903e6e342cedc01ff030181022f0201990280030401bec2ff01febda10191a5de54f59212ae8a0184e2e2019f03311ebbb87ebbc847efe602d4d89d73a9e101e9918502db03790201af0201020d02d4e0de41d6f00484239e9602c6ddfb01e303018702170ac0f30185b38501d2cd890f8da5078db32cab857b03030201a102600232024c0397d64cb416cd9301d5a0920289e8de7303150227020b020c021a021f0212020001bed3f70191b6d602cafffa45030e020c021c048003020201022c02000193d247e0fa058ee0c40b034e028003019104800350028003020204028003290200027c022c021e0241026c028003060280033904800377020202320200020101fea5a03ea5832df6bd02) (W 0xbd01c9dffd0ba1df01a2e7e6029f0305020f020e01fee6822eb79f0191c8d22f97a1028703510230014b013a01420101a2020202210110020e01080214028003030480030102010efbd101a5b0e9178fa6018f96ca02cbaa8a2f03010280030102020480031a08800311088003000eeeb301a5b0e916f4ea018efc8e02cb8fce2f030a04800311028003190480030a0280030005e0ca4dcb9b02fbf79a018995c117030f03aad0e53eda980197e0ee1a030e04800301023801022a88da3eb8e11edb8706b7e101bcfdd54ad7e101db0305021404cdcf01fed7bc1caee90184d5921ed3bc0283b6e001b3f3f304fb0304048003000880030004c1ce01fecbbb0184bd9002aadf830195030b014e0201830209020102097ee1bf61af7ee4af5685924dc9f20295e2b601f30301ce010d01592e98f201adadb301e2f7019cb6f21d0318258fc37ef9ed0ed68904b28908b1d501a4aaa201ba9cf001fb0301f0013614b8b7028be49d01a7efa65a87ed02a0890691e3029f0303028b9fde02dbcfb504babe01f1a28e0588e52f0301022d01febf865ec1e401ad86ac019c8feb77efd801c7031f0220020b7f99d501aab6d556bda804d3994e82883bf1fe1ac6039f037b017401670788bc5d9a02d6bdd92c9fa12b032c0f86b901d1cf8556a7fe6a9cfe178c894f03001e819002b9a2bf02d4b9e00197fc9b27033b1f81df039b98)) (W 0x1d3b6f76a808e7d034602090eb4f733c3c101feb99509a9930184dae05ceacd0186bd9f01f70350011f024c01410102010f028003040163020f19aca413c98801f8e09d0be1a40190c8b01f03070180030901127f95890f95a802f5bb14d6f401d483de71e5da6f033401220204e903febf9706f1f47ebf88018e95c259998e02d503050180035e011602054ba802fbd78f028ba8b85b9cbc17032502120201025f028003570251020b02080207012901018302120101c50101010a02f6ad7ef6bd01fefcad0cb79f0bdb8901a980fc5f0328044b0201021b020199025802360201f620aebf10b7f408aae009d599019afb03c4dcd83f0302b704200202f401810342020606fa8f7394ba7efc9e0185a8ea45cec12599f108dadd7f034701fefa834f8ed43986f035fd8751ef2bf5b33f030f012501220eb4e934ed028b929f018bddcd4af4ad55c7f211f68501a78e9801ff030572c88c0eaec52ec9028b8bfb2ab9eb01ac8bc6738d9e01fd0300048003160222022a020d011001018a026002010205020102110201a0048003040280030c02071f8db40db3028beac76b94c90f9dc332ead65f0313020102380201b8021a01810303019fa8b63f808f6d859d02aeeb58f5f21f03054edaa51ec692028ba2c91dc00188d98a25d8c301b5b9b97f0300010202affc01feb5fc038486b23eb4f251bcfe469df75f030f028003)) (B (B (W 0xa13cdfea6d97ed1d0307028003000281032b01770ed9aa01feddc80184ff9340a4b2270302a00219021b0201db023e028003070181030804800304020502800304048003000281030104800316028003020101010e7effdb01bde401e9a1f401b187e3018703000181030a028103120181030501800306018003033eef8a35d28d34c38f5ddcf301b0e4d5370303088003000481030a020b08800307048103010880030601feedc33eedbb2abead25f1a602e3ebe204cb030004800305020902200280030001130109048003020281030c02800325020d3f8efa7f8ef63182f902bee3508ee801b7dffd039703050480030f0281030002800312048103030481030004810301088003070280030b020b028103160881030002810303028103000281031501fec59203f4925996ad039ec8971703210480034d04800305048003260204020f026902190281030408810344088103070202870eebd9568dcc06ebd7029bc906929a01eab7e502cfc7eb0797036a0481032608810305048003010481033801ade2b4039ec976c202dac774edad01a7e3f6059703007f8ff9018fe91dc201ecf010ea39b7df02e492fd069f0300021b19af1f99b347f21fd9f2019edaab01e6c5a404af03090200020b0103011b020c7f96f70cd6b002b38bc80185033a020002010200020601b28bd65b957f83ac04bdab018185ad74b6d3029f03) (W 0x1b0326021501aaafad7f868d3ccfb101bea4109fa00197033c06df9d3edf9f02f0ecf3028aa1f32eade1018f036101ad968e5ed5a202d2a37ed2b301fed8a34ffca402e7030302018902432efeea7dab3efdb37f80ab02898ced6703011798a601aac0ed0f97c91f98a703b18101addbb24193d302df030201042af3c13fa2cf22c73fa48701e907d5bb0285dbd312fb9506df030d0201020402150205029c8901bdc79701839cba130304024e02000201020702190201021d020b02520250020102190203021d02040216159a3f959d2ee6d72fc6d90289bcce4f0320021b02010206020d020c020b020802040254020f02000201021202070205023502140213020b020901ad91bf01fecdf502cdd401fed3d401cadf18c7bf4ff38606af032e027e08800301048003078802018554dbeb07879801fb89880581af429ebd09fbb6058daf019ccc8e04ff0302b4021102200278020002510201cc04aa8c1ba601bdb5f27ff0fe518686018f030701fde37fa0e25ec3d63fe19c28a2900297033101ccf501fef08f7eeff45e92e85fd2ee088ad60397032e7ec7de09bbec3ec7d12e998b2093a02ef98d0493b3d505af035456ade2078bed01fb8ddd05868442a392059284019cd0e304df030a02032a87c87f9daf1f9da01785fd2aee9917b5fe01a3e9fb069f0301021a020c021d0209020402067f95881f94f916fdd617ad)) (W 0x1f099e207cf35e7a04de6df1f0304028ba4d912f8820ec08869cfcd01ff95950187dc8202af0324018b9229e8961efc9901d68c993fcbd2570312048003293f99ca01849dc00ed7f20ed889019d9fe701ede0db5f03020280032302800300020602081ec4da0da2b90da2c746c99f6ee9d901c8a6b2018ceab401bf030540031a0200020d028003160245020a01170102e601ad85860ec19b0a9d9c03f6f5a935f9d301ab0301fe3eb18f42d9fc0192a5c80381c8934b034e3edd8c2691a501d5d7b5029588cf47031a01060100024002477ee5eb65db18cefb049ff902b887f571b3965f030198020b021c01ad9f9206dba706dfcd02b9fdb319f29c3b032d02080228028bb9e017f6f427fef402ebb085170307010550ecce03fe8cd63199d401a389f701c7e237031101a4bbc07eebb422cfd87eabd048b7de3e03280280033102064003020180030306d6cd0dbd9c02afd4b401daa18b289ea84f030102073fc7c53da47df0b17fb1935addd92f03011e93b701eae7ae03ac999f1e92b117030006bce01eb1bf01eb85b602d7bf821eb0b93e031025ab32b97de5c601feabc01e0300018003020226020302040207010601007f86f80ccbaf03b9c10185b59d2fc48901cde59101b70302010601390205d2020d0201ab7ef8b05e9ba47ef3e236aabb270303048003663efbc07bbd2eccfa01d5fcc368ad896bb9da02af))) (B (B (B (W 0x304018003000281035f02800309028003370481030d02810308048003040280030b018103030181030001810308028003130f87cd09fbe901aba1ee01d4b0bd0187030d04810300048103000280030c0281031704800305028103190281030f028103010281030c02810300048103010481030202800301028003000281030e0180030102800301ea0480033504800328011414c1a703adaaf301fbb3da4303131eccd903ded9900184b7a707030e020302041ea6f303deb3aa0183ebdb01facfe40f030197022655c5f93efad77efdcf5b9bde0185a0b11f0301017402030202020191028003080181030106e49f1da0807eb28134b18503b0f8d479034c01810311018103290180030701810301018003000180030401800304018103060180030f018003110180030a4103004003017de8e733e7eb04f7fc9e19031f0180034a025202810315018103420206020f02187ee4a526eecd0ee4c456868901c39ef541f78512addc5a9e9701ff030008d6e402d4a214bcd301b3fb0fb8f2248acf01d79fe97f0304011c020c010f5ef7a13ea89402dbaeab2aa3bb02b3e32688ea01a898db7f03200180030f010101080142027002029b3ea0e21aa6a229f1d44e96f904debe8b01970301940204021101fe95f201b3e5e710aeb201d0b18d170302398af07ef6ad0ef49f11ede201859a884bfbbb01e703087f809a0efe8c09) (W 0xa601f9f5f701cd031301aabdc97f94bf01b5c4e71cd9a747032f2ec19502d5c28d1a9d8f01eed4b702c503000880034802510219020195012f0202c8020f7f8dc61f8db72ab6d501bdb0fe0f03070256528ea301aa8bd901bc8def01ac88f0018b0300021c02d591ed06bfb93fb83ac58c0385b9ff3cfffa7b030a02010201026b0101e20204026302210202023002290221023f022201a3dd9402feb8a732fb965ddaca4d032b02145698cc29e18051c7fe019093a901b7b7c75d032729e9f27effd90197d3880abfb214f2d1018181da4de28402df03018253f7dc01d5d0ac01ccb00190c3a502f4b5aa1f03510480031b02330b8fc42aa09d1ecfa703fed7ab74e4e86d03230237010a2aa0a54fab369a9304cda1e16a03050212022f0110010b01090101af04800303020b04addd0bc9c001adc4a23fc0f8019bc5ea1f030202dbbda37fb6cf03031304bb935eb0e801add1d85ff0ee27032e021409ccfa1a84f402fa94da2ec20297c39102c7032d020002131a819229bfa202fa94da26fe03bd0297b7eb02af031e023704aa835e9fd801adc0c8019bbeb627037314b4af01feffbb21f1fd04f9b209f3b934d6e601f3e3f201ef0334010a0480031f021a0278020602070280033c04800307020117c48f0ec3ee7ec3dd03d3f7dc1c88c54f031c0180037402190241021102150204020402000207020d010f021a0257)) (W 0x31f01fec9d62b93ab01b0f8d501f9c7ad73c38501970307010b01360200021d01500234011b37d37ead8c4dfbe553f2a101acd19f570341012205aab4f40184a18b03037b0101980201b90226021302220202010e0205020301800301a4010d01060130021b022d021d02050203021e014102fbb8a25cb9e80303160113012301320200022501fec5a401d7cbfd06c5ac2a968e01bc9cbb38a2fa01d7030701fef7903ef78806f7982ac7fa01bccea73986d203a703120201af0290dd13f98e5cfca4028adca70181a6e72f03171eedba079fe77eedca0eede9568fae02fa9c88058df203b7032f021002060213024f0204022202001fae8b01ada4844686b2018585fc01caf4f34f03010201ba0185a6c87f82e81e8bc201fcd8bb4d032a0116013d020f017801fef4db4287c60284ed53baef01d1da01aa83820acacc01ef0312023401282ac48101bccaae01e1c68f38fee00f036b0101fb0235012b02019902750216020502170215011a020f021a0235020402000203020502000201020102010205020c020002000205022502010201022e02000200010402800301c40256021a015e02800334020802100bf39302abdd7eade930cdb101afe78203fa859a3f03000280033902433f89b009a820d2e12adb9902a0a6e73ff2e515fb9703d7030c01020101840202860200020002350241012101170203020702000201)) (B (W 0x9801d79f9933f5d71f03110203011d011f023502166adbf514899f3590bd3ee5fe7390d00180cdd702ed030004800301be010a02447f86d8029e868125f1da2785c50f030508800301e002018c0ee784028bc28f3e87b901feface0fb6b916c799059e0301990201840201b5020a023a0201021002410480030002080201940265020f02170214020c08800316021706f28e729201fef2ae19f19d0282f6b218bbc73f030008800301a702030201024e04800301b002250231027e010807b9b17f87891f87c324a0c14a94af01b3c09502848505f50302011d011120f3927fabdc33dfd30281abdc0b9de504ad031020eba67fa3f033cffb0281a3f00b95f902ad036801720263020a024403959301a5b6a515933f969467cea074ecec7b03010204020008800316010102f4cd0181983ef5ce01a3f481028bc2a150c7a05e95ac01df0302022a013b02010119019fb5df01fedfde1edbde13e8e953e78a0293d6987d032c4fc3b57f98b50f96b509c5c029f3c57097c10189d3d201fd0358020c0205568cc902c0adc02ad5d801a7ce943c030902050201f2020c3f94900f94906c8629eaaa0fb4af0185b9f148d9dc019e969a03ef034402f8d202eddc01d5d7e5509a9e018593be0197034a02004099e206eafb01a1c3ff40ebe933035c0218388203feabf903e4cf24bfea01ca0318019feac77f90d254bcfa018192d306) (W 0xdaeeae1b03130207778c02dababa01ea9cef0b0303010d020027add901aee9cf01abbf9873add117030c021f0220020502037ef78b5e9d9d5fd6e772c0d319ecc7018f030702010208038ad45eadce67cb963fcb9472e7f12f030a06c9c701cfcacb01e6b8a007031337c00c9901bdd28c01808d9801e786821f03040203020c038df25eb0ec67ceb43fceb272eead1f03510293b70190b3b40196b00f96ae028198ae64e0dc02eefa04f7035c028003551e8ea106c2f101c1fda204d4a2940f0311011002183f83f3028c989954d8bc26e18b4cea9202cb031f02110204020e0101ae0128028003020280037454ecb542bced0591f90bf7cb06b7db12d5e5028795ca02df0367023a020c0218020b3ef7f802a2ba9d54ccc126c99526d8b601a7030701800303020a02070213048003020215048003060480030004c1972fbd89019af59f03f28201ff90a202b4e3800ad49f04ef031504d7af09b7bd2a88bf04b6c52ba5fd0280bed031b18304ef0309020102030204022414f2d316f6cf1f8eb401aab79301b891df5fa8fa06b5033344d847d504acf542beba01d7b3c90197caf2039b030154cdf409e6f50bbacc02ecb4af01aeb0a92f030e09a1f30eafe308d3b30480e3c96794b10197034401103eb59102d586cf02f0bbe958b8cf33031f09beef0eccdf54a18f04819dc16794b1019b031f06e9d029d3e801ffd5a2)))) (B (B (B (B (W 0xdbbc0183e4d001858d895dcf9f01e7034b024e023e3ec0fe13ec9202b8df8d06c8fe71b48e32bfe26f0304021740037c01800311022740033a020d0201e504800301e10184fab7019faed501a9adc31ed4d401e0d6ed019b0326012e1f8ba40185b187078ba01a8aaf01a9e4913d91d31ac0e439aecd03df0300018597ba06f1d319f0e201a9cac43cf8861aa79701eac3dd039f030c0101b406d6e501fed78519d5f401a9afd63cdd981a8ca901ea8e8102bf032001fef1ad19f09c01a9c9fe3cf7c03090e21f036b01fea2ee28f8e802abd6a00184c8af01c7ff1f0351020e02110200020002040201024a024b021b0100020406e1f00291e201fee29001a9bae13ce8a30181c9883f0301d83f92da0185b8b40f92d2019effb8079ada6bd48201be03260206021102000205021e010001040101021c0101020202070204020f02070200021202191f9dd601dbe3079dd20a80c001f99fdf01859ec401cf032c010402090176014a0204022f0101022b0213023f31e601d6eafa08fca413cc89039d87a93e032b026c020006e4d50294c701a9bdc63ceb8802bcf6881f0310015801050b9c7f84fd35839c02b18649d1ca6891ee34808601ef030601050110010c0fa4a66abc9454a18c7fc0cb01d18f9518d0a301af03000102db0232022302f9e702e8e4bc07b9e40291d4ad0f030b29c3820385fd02e8f0d207d2900291) (W 0x80d6ad019b03230104011c048ebb209de47dabe75986c77fd5ad5b030c010f0107013202320223022212b8e70497f5e201ada2c20b85fa41fadf5b033d1ffcfa01d5f0da68ddfb7fb4c37ed882570308020102011ff4a017e7b702e1fa8c29031a02230280031529d0d101adaa937ee6b8019cb7ae7ed0d31a88ce4be49b03cf032b011d0ec6fa41d9e902b9e98409bb9601ff95f70198c2e0038f03000efa95428d8402ba9c9f09eeb102fe970198f5fb02cf0308023f0f829954d6ea04c9f469c09a01fbc2c14bd2d505aee803cf030002460480032a02000222024c020d012d02010201020202030208040002040220022f020e01d387ba09d0b501d6fa9c018acbd92ec69a019b0300021402270204020355f68302b9f69a01ffb0a336a09a3d87f9028f0300020d02b9f2af01ffa8cd0198cc8b07031d0203020702070226048003150229048003005490eb03dce955de8d03c0dbbe5c9bac018f035001add1f60be4e278dda67ddbd14b030a0223020b7ea4e70891df02b297bb02f9d5a12b03230238048003350fd5e57de5a15986c7018503520102010101ad93f509aad47ed09a01fed68a019ca19020edb701bb031502000280030217899954ddd22ad9fb0290f3f02b033402800370011c01800309022302610102013501470280030f018003420210040302020180031101ff91911a9a8026e2299e0185b08040)) (W 0xb1b79903abe9c34903290102855e83118fc902da90de3e81a6170302880280034b3ef5d0028bc19676f6b706fdd05cf69401c7031e021341036f02042095e708c3fa01a6f653e6e52ff18d20cbf90281b1b77f030a7ed2cb22c9e402bd95b0019a99ee170321018003000203010006a1b47eefb00190929e44ea56a2f46b03017ee5ac26cbca09d7ba5dc79b0186ebc6548df401b703003ec7e55ffba77cdcf3018a97c913ad9c71beff770309018003027efce004aad526e2fe09eeee12b3c6018bf8f85f030605ebe87ee4e03795d601d0ee019adca93703093edcce7dddd3019dbba033965486a41f030128bfe44dbabd0388a3d70198f41703040684910efafb3efbfb26e3a709ef975df6d501abbfaa01fb030502800302028003020281030504800312018103010281030a0281030804800300028003080181030608800307048103050481030102810300021d048103010281031102810313048003021eccf82098c64e9dd114b5b101a9a2a51f033c0280030181021704b8890f88863f89860feded26f0b209fca212c0fa018c86ac01ff03157f908a1f908620dbd44ee0df2681ee02bf9601d6a0a202bf031701030281030c028103340180030e1ecadb2096a94e9bb425bcc30ad29901d5daf73f03007ef9811ef8fd7efafd4ec9d625eae502a88d01d6899902bf031f52b43ec5df019de7924ca9b005a3ff03ac)) (B (B (W 0x30a020d2fcba374c5d3028195cd39df25f1800b87d63f032f010b5f8cd30485dc0482a1a701e5e5a34bd88d1685ba3f0324010e088ba509c7bd01f6d7bf1699d44be4c452efcd01af03330280030b020219eb9f4febd402d49e8919eb9f0fd1825c979277032102140430010d023403f0e101daf9c534c3f002be8fef7ee6ec01ae03050180032f019ffe9c0184f29f4597c73f8cf8330318021d01800319022c0206028003110246024f0200021153f0e001a494d428d39503dcc0e5018b03040184c79601a8faa07dc6e102c5ec9c2da6973da3aa01eb03170211021f6a8c8725d2a3089f911fd8eb43848e02ffa8b45f031540030a0180030b41030134bbd30e9ff201fea4902cc19f0184c5db02a881d101e703030785bc7f87cb12f9d2168bd54298b072e292019480e803af0301dd0201820201c618f0c32eacae3eaaf755bdf91eabb203f3a1cb5f0302877ed6a401fd98a905a7c916bef234d48670e3c75f03029c0280032c04800359028103220280030e01800312018103050181030002800301ce0118048003030281034b02810303028103030280030002810308028003000281030b028103000280031f0280036c0880030001000481030504810301028103030481030001160481034b0881030508800301048103000100028103110207021f048103001786d505f61f85fa01d686e34e89f601d2b8b603c7) (W 0xb7ef01aaafc940d88201d4fc8801a30318028bd98502d5c8b9018299aa11cbec01a3031f028bcce902d5bc9d01828d8e11b3b45303310207010602060112088003080202020e020102031f88a804b5c10f88a426a2b101fff2b20790ac0ad0c301dd88f007af030182025c0203022a01ff88b542a09a3f88b556ac9057dc8738dff601ed03090245010001030204019bba018edf018fbed501929fc31bf5b05584cc019cd3d104df0300020102020100020403a9ea1f90b00390b456f2ba01c9f0dd0196eb6c918401df030d02000393ff1efac502fac976f8c901a9bef901af80d50782c9018180018c979306ff034207a6f83ef48306f48b019bb7f30f848b539d8202b791bb05af03001f89930389977be8bc01a4eca10791970ad2990187c4bb02df03001ec9d602c9da028fe8c10feda215aefe43d08528de9502b9d3be05bf030803acfe01f3ae0393c856f5ce01c9f3f10199ff6c9498039f030c0130038e9bc702de8baf4fb68115030301c6ddd901aed5cd01fee2930fd0b127aaf501ab0305010304bace02defcad309ad350a6ff01930334010002df868a22d6c330ae8d50b0dc27031d020c02460214025401e9b7ed0394b704a89602fb8102a5fa8d37eae003d3030102f5f20489d102dcbc02a5bd8337eae062f302b9e6a006cf0302020302140280032b0119020c08d6c7018599fb01aa91d57eeca20280ec)) (W 0x7f999005f9e73ae79404b4bc28f1de03ef0301af020301230f94cd01d89bb614c9ee0cda8476b4df09cfad52c9f102ef03018154dad518b323849a5e8bfd02c993823703030283c38c03fe87fb0cf9874ceaa51b030e010a013401d88fbf14bdf70cce8d76a8e809c3b652bdfa6f03160180032a020402800300027151efd201ff87ec54dcd034e7be29a8b5019b034301fedddb3eddd31492ec01fee1d30ca38275fddd0998ab5292ef07cf03353edee701a4aeef7edee301aa88ec6aee9422b6b652d0e903d703127ef0bd70ad01a4c0bb25dd8d01b2e4fa21f5bf2db1ea01ef033b01150201cd1f88c05fe1b80388bc01fddb9279b1e001b3036d5ece8302db99c93ecea5018596a914e18f2f0300020001becce52a94e67ecda93ecba9028bddb22af2ff5f030301bebdba7ebdfe028bce872ae3d4170317568bc301bef9fd7efac13ef8c1028b9561b5f201af030b01ada8c30eedee02b9b9bd070319021401beacc129f4c27ead853eab85028bbd8e2ad2db5f0307014302040201a50201811ef5b17ef5c129dff31a809e01edb5d413eaf101a5dffb05cf034c028003060480030c012f088003007ee7d429d28619f2b101eda7e713dd8401a5d28e01cf03243f8ee80ee001aab8ed0f93ec5cbaaa1482cc61e4d503af030c3f8eeb7f8ee701aab8f00ff7c35bd6da139efc1194a102df032d3ef2dd6df88701b2b0bd))) (B (B (B (W 0x85b00185b201ad8ba31a84bd1abaf249b3d001ef03019b01800300020c028003040280034a7ecd8a1ecd8a42ea9f01fcf707e9da2182831f8dc902b3c6e101c4f2c103ff032c0180031d01d6a1827ea9e646b9c56689e2019db0c841bacb1f8d9b42c79101ff030306f6ff04b18d019dfff04289f3019ec79101a9efc302cf0307028003140180030e0220021a0ef69101b7c17695159701859bfa01a7cfc03f030302800305028103020181032e3efa884fa6d73efbc0028bc5c6270301020a4103000181030701810300028003019541030010b10984c901c1bf02bdd38102d2e2a737031901320180031540033c02280201b601e6b70fee8c7e8aef7f89b63491f33fc9f001f3031204b2bd20c1e769ef837ff9af63031603ffa4208ece01fec5a16988d17fc69601d30301e601fda3ed6ac0850180a1f043030801fd9aac6aad83018098af23033301d6b7b302819fb403030601d6a3d5028195c503031901fccdc56993b57fcbc80183033a17e50e8aa901c8a3ee02819ae617030c15c00e888401c8a1c9028198c12703050af90dfdbd01c8978202818dfa17030f0dbc0e808001c899c5028190bd27032905eace6486857ffa97070302b62ac09702ef9d69dce17ff09e33031a7f98d43ed9a30198c442abb77f9bc401f5cb57929319c503ef037701839fcf01fdfeec01fe84cb01adf1eb33035a7de1b101fee5f201) (W 0x3b0c1bd3eb3ed0f99e601acf7d601ffa39c01d503320fe78a09dbd801adc4fa02cdd2aa08edb63703122080b102dbbc9203d3fb03fe8c89170356028003018e020201aaa1e201adbca70280acbe450301ac02200480031e0480033e022201add2cc12958b0588f806a5d902b2a0c3028f031904800317023a0119020f0102fd0176020b022e02800301ed0201bb02150235020f0880031c01feccc43eccbc01fed0bc38e2e62a9dae0184bc8139d79905b7030b08800358022d020b0480030c026f0201021302010274011c011e020b0204e25f8aa150e8a30186b09e01dfced5270301a102018e01feebab3eeba301aa94b901a6b9df2abc9517a2d62782d005b7030402130f99e13f99e901aac2ff01a796eb2aeadb17a2d627dfdc05b703470f9c8903b5c73f9c9101aac5a7019fa1bf2aed831f9cd21feab006f7030d3ee8e50fcede01fee98501adacce34a9f001cbe39c02e70302b3048003770280035903abc93f929301aabba9019f8dc32ae3851f9cd21fd6b401f70301e50200020102010203020102000216020404800300024b0254011b0101f801fec5f41eddee549aa50289eefe14cf8c50a9cc2d8ff501f703000480036b02000201020202000226027802000200027c0880031b54aceb06db01fed8b818c19936abe7018f88df3df1f60182b49107db035c0201020102020207020c02000201026b04e3e2)) (W 0xd8a5318801ff030440034e0280031402130117011902bda7aa26fad503dedeea07031501333df0bd2af2d40198ffff019ee9d5270376022e0108015e018003020101980144020e0214010d0119021e023f020002080106028003557f91ea4ddbbf1a99ec7093c401adb7f90aa3cf02b7030504800316010b0116011b014e011101050124020302800308027e01320204014f0115012d0180030e02031bb5d57efbd93ef9dd019ce3a234b3d77fce9c01f9030a01007f959b3f939f01b0ada2219cdb20dccf41ba8302db031a37b9b11ec1b27ec1c202bae2d368e7ae02bc8401fdfcc303db03057ed7fe03a193ce02e3ab41eade02e8fc01fdfcc302b703019701090124015d02000201db37ff8d1f878e7f879e01dad49c6199ef0e88fa02eb03039302190480030108800302a2010b015c05a3f93ed6ee0ed78b059156eb32f99f1ef78b0391f4ae7f83b803ff03260180034201220480031403c9c6dc02b0bc019c8cd847c4f801a5030802000190848e0f918c2f928f56a4966ce3cc19e5f937d3c801fe03171f979f7f97af019ce8a502f4ad018de642aa8f0183c88201df03001ee8d97ee8e902e1aebf42ea9030da41fbc90183c882039f0301985eb88a37a87eb7ae27e19c0397cec40396031402000201e3021b010902090230088003210fbbc201fed78802b9f8f506b9b002eca20198d2d16f030e011d02640201)) (B (W 0x9a83fe070301ab022002080200021b3aad3ebab5019f93dc01a9939f01a1d7d302a4d0e902eb03190200021e02030205020002040227020e021f3ea4d0019efdf701a8fdba01a1c1ee02a4bb846b032201febbfa0497a802d3efbf019ddda54da49201b903018201ff93a903acb03f93a1019eb4d4024ed2ee01dd030d07a5817ef2e402bdb5c90198c747a6c001b9f4cb77030607a6a97ef48c02bdb6f153eaea019ec0f36b031801ff8392039c993f838a019ea4bd2987bd22e6d05cfaa605d70302a30203028bcd8b3aa2e43480ec01add8e2028b03000200022c3ee4b075a6f669c4b602dcf4a2028b03660279022c04800311020f02800301b73aabf901b5fa967f8cd40f8ad45783ca6b030a020e02120254023401a99401fed3e92cafd03ed3e90283d03fd4e902bdd5d903b7030f0180034101ff8fbb5ac7953f8fbb02bfa24090bb2deff601d703010201927ec582208eb703fec5c21cf50aba8f01b2d1ac3f036c03b09f987ec18b359541d3eb019da5dc3b030b0209022d088003070480032a020c020442807f97ab1f97ab6f9e1fd7ea6ee2e8019ed8a301df030f0f81d30781d109d79f0cc18d5eaae001e1c7c401bcc7e803cf032e6d9b01c2ce3eeda3029d8a3feea301de849d02bdef93039f031d010602010211028b9ed701a8c43ed3990283803fd49902bdd58901af033502300207020002047ef2af1e) (W 0xc0028ba5c028fafd01aac4f902accfbc3c9fd73f030c7f819101aaaab21f818d5e859101a3d2a202b903170280030001fea68a78bc5cc6d301a293e43903150272023402cc802ba7a309a6c30d88a301c8b88c0482cffc3f0319020002b7ff2b93a20992c20cf4a201c8a48b0482bbfb3f030906f6d458ad9c14abda0392ceeb1e0303bb078ebe01e5917f90cd169dd901819db86192d52ad88222cfee03fb0301b60201ae025402019301ada1fa01aaa39a768ac143030002ca82e901aa8bba75f2e113a7e61b03180207020613b3b743b601aee7ce0b03410214020c028003192abdb201fef3b71ec13ef39a4ec7e61f93b77d0303010b010102fec101aaa8c60af2e8768fed01dfc1fc2f0301af0231021501fefefb14b48c22b992019bcac350e5db01ab0301987ecfce0ecfed4e80b202fdaaf901d6deb137036c020901fed88101fedde001b0ddcf43030e01450101a2048003370227028003230201d901bec4fb29a9a403a69ef30189b0ff2b032d021a02019f024102370df1d302ccd4845ea2bb07030001fed58437d2ec02c2d9f6430306020a020e04040b92b404bfaa05b4ea02afc4fd019be9926b03010202020002800305013f0216021101bd90f57fcc8101abc09a0703020211020002010201020a0245010306e1d601bda7ca7fe2d6079e800f032002240201020e0200010b011b2ab12ecdc42fadc602b9))))))),firstPage.sparseBytes,firstPage.tagBook⟩

end MathFleet.W114.Branch47Data

/- A certificate for the 847-state zero subtree whose lower prime is 6007.
Each local proof checks at most 24 visited states. The local price data occupy a single 512-byte word. The soundness theorem for the zero
checker accepts any packet that supplies valid local prices. -/

namespace MathFleet.W406.SplitFirstCut

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree

private abbrev packet := MathFleet.W114.Branch47Data.firstPage

/-- Check a decoded zero subtree against its original packet and cursor. -/
private def checkedCut (root : State) (prior : Nat) (start finish : Position) (children : List ZeroCut)
    (ok : (runZero root children packet prior start).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 4000000 in decide +kernel) : ZeroCut :=
  ⟨⟨root, verifyZeroChunk root children packet prior start ok⟩, finish⟩

private def cut0 := checkedCut (30, 536866807, 2^123, [536866807, 49209343, 499423, 28927, 43, 103, 1048447]) 536866808
  ⟨2166, 169, 797, 819⟩ ⟨2198, 169, 810, 819⟩ []
private def cut1 := checkedCut (32, 49209343, 2^111, [49209343, 499423, 28927, 43, 103, 131071, 1048447]) 67108352
  ⟨2143, 136, 789, 791⟩ ⟨2198, 169, 810, 819⟩ [cut0]
private def cut2 := checkedCut (32, 54001663, 2^117, [54001663, 499423, 28927, 43, 6007, 131071, 1048447]) 67108352
  ⟨2198, 169, 810, 819⟩ ⟨2222, 171, 820, 835⟩ []
private def cut3 := checkedCut (33, 1048447, 2^98, [1048447, 131071, 6007, 103, 43, 28927, 499423]) 4194272
  ⟨2131, 136, 787, 791⟩ ⟨2233, 171, 825, 835⟩ [cut1, cut2]
private def cut4 := checkedCut (31, 21475231, 2^126, [21475231, 1048447, 131071, 6007, 103, 524287, 14810623]) 54001664
  ⟨2300, 173, 841, 891⟩ ⟨2328, 173, 852, 891⟩ []
private def cut5 := checkedCut (31, 39803551, 2^122, [39803551, 1048447, 131071, 15607, 6007, 103, 16777183]) 54001664
  ⟨2370, 173, 867, 891⟩ ⟨2392, 173, 876, 891⟩ []
private def cut6 := checkedCut (32, 14810623, 2^121, [14810623, 524287, 43, 103, 6007, 15607, 131071, 1048447]) 39803552
  ⟨2279, 173, 836, 891⟩ ⟨2347, 173, 860, 891⟩ [cut4]
private def cut7 := checkedCut (32, 16777183, 2^117, [16777183, 28927, 43, 103, 6007, 15607, 131071, 1048447]) 39803552
  ⟨2347, 173, 860, 891⟩ ⟨2407, 173, 883, 891⟩ [cut5]
private def cut8 := checkedCut (31, 21475231, 2^120, [21475231, 1048573, 131071, 6007, 103, 8191, 14810623]) 54001664
  ⟨2450, 177, 897, 932⟩ ⟨2465, 177, 903, 932⟩ []
private def cut9 := checkedCut (31, 45083263, 2^122, [45083263, 1048573, 131071, 15607, 6007, 103, 14810623]) 54001664
  ⟨2465, 177, 903, 932⟩ ⟨2493, 177, 915, 932⟩ []
private def cut10 := checkedCut (32, 14810623, 2^115, [14810623, 8191, 43, 103, 6007, 15607, 131071, 1048573]) 45083264
  ⟨2434, 177, 893, 932⟩ ⟨2514, 177, 924, 932⟩ [cut8, cut9]
private def cut11 := checkedCut (33, 925663, 2^110, [925663, 131071, 15607, 6007, 103, 43, 8191, 524287]) 4194272
  ⟨2249, 171, 830, 835⟩ ⟨2271, 171, 835, 835⟩ []
private def cut12 := checkedCut (33, 1048447, 2^112, [1048447, 131071, 15607, 6007, 103, 43, 28927, 524287]) 4194272
  ⟨2271, 171, 835, 835⟩ ⟨2426, 175, 892, 892⟩ [cut6, cut7]
private def cut13 := checkedCut (33, 1237441, 2^106, [1237441, 131071, 15607, 43, 8191, 28927, 524287]) 4194272
  ⟨2537, 181, 935, 935⟩ ⟨2568, 183, 947, 976⟩ []
private def cut14 := checkedCut (32, 2096893, 2^99, [2096893, 925663, 43, 103, 6007, 15607, 131071]) 4194272
  ⟨2615, 183, 964, 976⟩ ⟨2653, 185, 979, 998⟩ []
private def cut15 := checkedCut (34, 524287, 2^105, [524287, 28927, 8191, 43, 103, 6007, 15607, 131071]) 1048448
  ⟨2242, 171, 829, 835⟩ ⟨2570, 183, 948, 976⟩ [cut11, cut12, cut10, cut13]
private def cut16 := checkedCut (34, 566911, 2^93, [566911, 28927, 8191, 6007, 15607, 131071]) 1048448
  ⟨2570, 183, 948, 976⟩ ⟨2594, 183, 957, 976⟩ []
private def cut17 := checkedCut (34, 925663, 2^91, [925663, 8191, 43, 103, 6007, 15607, 131071]) 1048448
  ⟨2594, 183, 957, 976⟩ ⟨2663, 185, 984, 998⟩ [cut14]
private def cut18 := checkedCut (34, 1048447, 2^93, [1048447, 28927, 43, 103, 6007, 15607, 131071]) 1048448
  ⟨2663, 185, 984, 998⟩ ⟨2693, 185, 996, 998⟩ []
private def cut19 := checkedCut (33, 524287, 2^104, [524287, 210943, 15607, 6007, 43, 28927, 262111]) 925664
  ⟨2731, 189, 1010, 1010⟩ ⟨2756, 195, 1020, 1050⟩ []
private def cut20 := checkedCut (34, 262111, 2^85, [262111, 28927, 43, 6007, 15607, 210943]) 524288
  ⟨2696, 185, 997, 998⟩ ⟨2758, 195, 1021, 1050⟩ [cut19]
private def cut21 := checkedCut (34, 499423, 2^85, [499423, 28927, 8191, 43, 6007, 210943]) 524288
  ⟨2758, 195, 1021, 1050⟩ ⟨2795, 195, 1036, 1050⟩ []
private def cut22 := checkedCut (30, 49209343, 2^113, [49209343, 499423, 28927, 43, 103, 524221, 1048573]) 63926144
  ⟨2834, 195, 1049, 1050⟩ ⟨2865, 197, 1062, 1165⟩ []
private def cut23 := checkedCut (31, 1048573, 2^100, [1048573, 524221, 6007, 103, 43, 28927, 499423]) 1237442
  ⟨2824, 195, 1047, 1050⟩ ⟨2887, 197, 1071, 1165⟩ [cut22]
private def cut24 := checkedCut (33, 524287, 2^98, [524287, 262111, 6007, 103, 43, 28927, 499423]) 566912
  ⟨2913, 197, 1082, 1165⟩ ⟨2950, 197, 1097, 1165⟩ []
private def cut25 := checkedCut (34, 499423, 2^79, [499423, 28927, 43, 103, 6007, 262111]) 524288
  ⟨2814, 195, 1044, 1050⟩ ⟨2952, 197, 1098, 1165⟩ [cut23, cut24]
private def cut26 := checkedCut (34, 524221, 2^75, [524221, 28927, 43, 103, 6007, 15607]) 524288
  ⟨2952, 197, 1098, 1165⟩ ⟨2995, 197, 1115, 1165⟩ []
private def cut27 := checkedCut (35, 131071, 2^86, [131071, 15607, 6007, 103, 43, 8191, 28927]) 524288
  ⟨2117, 136, 785, 791⟩ ⟨2693, 185, 996, 998⟩ [cut3, cut15, cut16, cut17, cut18]
private def cut28 := checkedCut (35, 210943, 2^80, [210943, 15607, 6007, 43, 8191, 28927]) 524288
  ⟨2693, 185, 996, 998⟩ ⟨2811, 195, 1043, 1050⟩ [cut20, cut21]
private def cut29 := checkedCut (36, 28927, 2^69, [28927, 8191, 43, 103, 6007, 15607]) 77744
  ⟨2110, 136, 784, 791⟩ ⟨3034, 197, 1132, 1165⟩ [cut27, cut28, cut25, cut26]
private def cut30 := checkedCut (30, 49209343, 2^127, [49209343, 7405303, 210943, 1951, 43, 131071, 33548287]) 72564392
  ⟨3067, 197, 1142, 1165⟩ ⟨3103, 197, 1155, 1165⟩ []
private def cut31 := checkedCut (31, 33548287, 2^114, [33548287, 131071, 6007, 43, 1951, 210943, 7405303]) 67108352
  ⟨3064, 197, 1141, 1165⟩ ⟨3131, 200, 1167, 1408⟩ [cut30]
private def cut32 := checkedCut (33, 925663, 2^100, [925663, 131071, 16381, 6007, 43, 1951, 210943]) 3995648
  ⟨3055, 197, 1139, 1165⟩ ⟨3167, 200, 1182, 1408⟩ [cut31]
private def cut33 := checkedCut (31, 33548287, 2^130, [33548287, 524287, 131071, 6007, 103, 43, 249727, 14810623]) 108003122
  ⟨3189, 200, 1186, 1408⟩ ⟨3213, 200, 1195, 1408⟩ []
private def cut34 := checkedCut (31, 49209343, 2^132, [49209343, 524287, 131071, 16381, 103, 43, 249727, 14810623]) 108003122
  ⟨3213, 200, 1195, 1408⟩ ⟨3240, 200, 1205, 1408⟩ []
private def cut35 := checkedCut (31, 54001663, 2^138, [54001663, 524287, 131071, 16381, 6007, 43, 249727, 14810623]) 108003122
  ⟨3240, 200, 1205, 1408⟩ ⟨3278, 200, 1220, 1408⟩ []
private def cut36 := checkedCut (31, 33548287, 2^126, [33548287, 131071, 6007, 103, 43, 28927, 249727, 16777183]) 67108352
  ⟨3301, 200, 1228, 1408⟩ ⟨3336, 200, 1241, 1408⟩ []
private def cut37 := checkedCut (31, 39803551, 2^120, [39803551, 131071, 16381, 6007, 103, 249727, 16777183]) 67108352
  ⟨3336, 200, 1241, 1408⟩ ⟨3365, 200, 1252, 1408⟩ []
private def cut38 := checkedCut (31, 49209343, 2^128, [49209343, 131071, 16381, 103, 43, 28927, 249727, 16777183]) 67108352
  ⟨3365, 200, 1252, 1408⟩ ⟨3392, 200, 1263, 1408⟩ []
private def cut39 := checkedCut (30, 49209343, 2^139, [49209343, 33548287, 249727, 103, 131071, 524287, 39803551]) 67108352
  ⟨3436, 200, 1282, 1408⟩ ⟨3480, 200, 1298, 1408⟩ []
private def cut40 := checkedCut (32, 14810623, 2^119, [14810623, 249727, 43, 103, 6007, 16381, 131071, 524287]) 49209344
  ⟨3182, 200, 1185, 1408⟩ ⟨3294, 200, 1227, 1408⟩ [cut33, cut34, cut35]
private def cut41 := checkedCut (32, 16777183, 2^115, [16777183, 249727, 28927, 43, 103, 6007, 16381, 131071]) 49209344
  ⟨3294, 200, 1227, 1408⟩ ⟨3407, 200, 1270, 1408⟩ [cut36, cut37, cut38]
private def cut42 := checkedCut (32, 19799071, 2^115, [19799071, 249727, 28927, 43, 16381, 131071, 524287]) 49209344
  ⟨3407, 200, 1270, 1408⟩ ⟨3430, 200, 1280, 1408⟩ []
private def cut43 := checkedCut (32, 33548287, 2^121, [33548287, 249727, 28927, 43, 103, 6007, 131071, 524287]) 49209344
  ⟨3430, 200, 1280, 1408⟩ ⟨3503, 200, 1308, 1408⟩ [cut39]
private def cut44 := checkedCut (33, 524287, 2^110, [524287, 131071, 16381, 6007, 103, 43, 28927, 249727]) 1237442
  ⟨3173, 200, 1184, 1408⟩ ⟨3522, 200, 1316, 1408⟩ [cut40, cut41, cut42, cut43]
private def cut45 := checkedCut (30, 3995647, 2^127, [3995647, 925663, 6007, 16381, 131071, 566911, 1048573]) 7405304
  ⟨3565, 200, 1332, 1408⟩ ⟨3588, 200, 1340, 1408⟩ []
private def cut46 := checkedCut (33, 566911, 2^110, [566911, 131071, 16381, 6007, 1951, 28927, 524287]) 1048574
  ⟨3556, 200, 1329, 1408⟩ ⟨3621, 200, 1354, 1408⟩ [cut45]
private def cut47 := checkedCut (34, 249727, 2^91, [249727, 28927, 43, 103, 6007, 16381, 131071]) 566912
  ⟨3169, 200, 1183, 1408⟩ ⟨3553, 200, 1328, 1408⟩ [cut44]
private def cut48 := checkedCut (35, 131071, 2^84, [131071, 16381, 6007, 103, 43, 1951, 28927]) 249728
  ⟨3047, 197, 1137, 1165⟩ ⟨3652, 200, 1367, 1408⟩ [cut32, cut47, cut46]
private def cut49 := checkedCut (37, 13183, 2^65, [13183, 6007, 113, 43, 1951, 8191]) 28928
  ⟨2067, 136, 767, 791⟩ ⟨2107, 136, 783, 791⟩ []
private def cut50 := checkedCut (38, 8191, 2^58, [8191, 1951, 43, 103, 113, 6007]) 13184
  ⟨2063, 136, 766, 791⟩ ⟨3677, 200, 1379, 1408⟩ [cut49, cut29, cut48]
private def cut51 := checkedCut (39, 6007, 2^45, [6007, 113, 103, 43, 1951]) 8192
  ⟨2060, 136, 765, 791⟩ ⟨3685, 200, 1383, 1408⟩ [cut50]

set_option maxRecDepth 32768 in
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

/-- Reassemble a zero cut after the kernel verifies its full subtree. -/
private def zeroCut (i : Nat) (cuts : List ZeroCut)
    (h : (z i cuts).ok := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : ZeroCut :=
  (z i cuts).cut h

/-- Reassemble a mixed cut after the same check with its positive children. -/
private def mixedCut (i : Nat) (zeros : List ZeroCut) (positives : List PositiveCut)
    (h : (m i zeros positives).ok := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : PositiveCut :=
  (m i zeros positives).cut h

private def firstZeroCut : ZeroCut :=
  ⟨⟨(39, 6007, 35184372088832, [6007, 113, 103, 43, 1951]),
    MathFleet.W406.SplitFirstCut.firstCut_valid⟩, ⟨3685, 200, 1383, 1408⟩⟩
private def checked16 :=
  zeroCut 16 [zeroCut 15 [],zeroCut 13 [zeroCut 7 [zeroCut 6 []]],zeroCut 14 [zeroCut 11 [],
  zeroCut 12 [],zeroCut 8 [],zeroCut 10 [zeroCut 9 []]]]
private def checked28 :=
  mixedCut 28 [] [mixedCut 25 [zeroCut 22 []] [mixedCut 21 [] [],mixedCut 23 [] [mixedCut 19 [] [],
  mixedCut 20 [] []],mixedCut 24 [] []],mixedCut 26 [] []]
private def checked36 := zeroCut 36 [zeroCut 33 [zeroCut 31 [zeroCut 30 []],zeroCut 32 []]]
private def checked53 :=
  mixedCut 53 [] [mixedCut 50 [] [mixedCut 49 [] [mixedCut 47 [] [],mixedCut 48 [] []]]]
private def checked87 :=
  mixedCut 87 [zeroCut 72 [zeroCut 70 [],zeroCut 71 []],
  zeroCut 82 []] [mixedCut 79 [] [mixedCut 62 [] []],
  mixedCut 80 [zeroCut 68 [zeroCut 63 []]] [mixedCut 69 [] [mixedCut 64 [] [],mixedCut 65 [] [],
  mixedCut 66 [] [],mixedCut 67 [] []]],mixedCut 81 [zeroCut 77 [zeroCut 73 []],
  zeroCut 78 []] [mixedCut 76 [] [mixedCut 74 [] [],mixedCut 75 [] []]]]
private def checked102 :=
  mixedCut 102 [] [mixedCut 101 [zeroCut 99 []] [mixedCut 98 [] [mixedCut 96 [] []],
  mixedCut 100 [] [mixedCut 97 [] []]]]
private def checked125 :=
  zeroCut 125 [zeroCut 120 [zeroCut 115 [],zeroCut 116 [zeroCut 114 []]],zeroCut 117 [],
  zeroCut 121 [zeroCut 118 [],zeroCut 119 []],zeroCut 122 []]
private def checked132 :=
  zeroCut 132 [zeroCut 109 [],zeroCut 127 [],zeroCut 128 [zeroCut 111 [zeroCut 110 []],zeroCut 112 []],
  zeroCut 129 [zeroCut 113 [],checked125,zeroCut 126 [zeroCut 124 [],zeroCut 123 []]],zeroCut 130 []]
private def checked143 :=
  zeroCut 143 [zeroCut 138 [zeroCut 107 [],zeroCut 108 [zeroCut 106 []]],zeroCut 139 [checked132,
  zeroCut 133 [zeroCut 131 []],zeroCut 134 []],zeroCut 140 [],zeroCut 137 [zeroCut 135 [],zeroCut 136 []]]
private def checked156 :=
  mixedCut 156 [] [mixedCut 154 [] [mixedCut 150 [zeroCut 144 []] [mixedCut 145 [] []],
  mixedCut 151 [zeroCut 146 [],zeroCut 147 [],zeroCut 148 []] [],mixedCut 152 [zeroCut 149 []] [],
  mixedCut 153 [] []]]
private def checked158 :=
  mixedCut 158 [zeroCut 89 [],zeroCut 92 [checked36,zeroCut 37 [],zeroCut 35 [zeroCut 34 []]],
  zeroCut 83 [],zeroCut 93 []] [mixedCut 90 [] [],mixedCut 91 [] [checked28,mixedCut 29 [] [],
  mixedCut 27 [] []],mixedCut 84 [zeroCut 45 [],zeroCut 46 [zeroCut 43 []]] [mixedCut 44 [] [],
  mixedCut 42 [zeroCut 39 [],zeroCut 40 []] [mixedCut 38 [] [],mixedCut 41 [] []]],mixedCut 85 [] [],
  mixedCut 86 [zeroCut 60 [],
  zeroCut 61 [zeroCut 58 []]] [mixedCut 59 [zeroCut 51 []] [mixedCut 54 [] [],mixedCut 52 [] [],
  checked53],mixedCut 57 [] [mixedCut 55 [] [],mixedCut 56 [] []]],checked87,mixedCut 88 [] []]
private def checked160 :=
  mixedCut 160 [zeroCut 141 [],
  checked143] [mixedCut 142 [] [mixedCut 105 [zeroCut 104 []] [mixedCut 103 [] [checked102]]]]
private def checked170 :=
  zeroCut 170 [zeroCut 169 [],zeroCut 168 [zeroCut 166 [zeroCut 165 []],zeroCut 167 []]]
private def checked186 :=
  mixedCut 186 [zeroCut 178 [],zeroCut 179 []] [mixedCut 177 [zeroCut 173 [zeroCut 164 []],checked170,
  zeroCut 174 [zeroCut 171 []],zeroCut 175 [zeroCut 172 []]] [mixedCut 176 [] []]]
private def checked191 :=
  mixedCut 191 [zeroCut 159 [zeroCut 95 [zeroCut 94 []]],zeroCut 161 [],zeroCut 155 [],
  zeroCut 162 [zeroCut 157 []]] [checked158,checked160,checked156]
private def checked207 :=
  zeroCut 207 [zeroCut 204 [zeroCut 199 [zeroCut 196 [],zeroCut 197 [],zeroCut 198 []],zeroCut 200 [],
  zeroCut 201 [],zeroCut 202 []],zeroCut 203 []]
private def checked220 :=
  zeroCut 220 [zeroCut 213 [zeroCut 211 [zeroCut 210 []],zeroCut 212 []],zeroCut 214 [],zeroCut 215 [],
  zeroCut 218 [zeroCut 217 [],zeroCut 216 []]]
private def checked229 :=
  mixedCut 229 [zeroCut 4 [zeroCut 2 [],zeroCut 3 []],zeroCut 5 [],checked16,
  zeroCut 190 [zeroCut 18 []],zeroCut 192 [zeroCut 163 []],
  zeroCut 188 []] [mixedCut 189 [zeroCut 17 []] [],checked191,mixedCut 193 [zeroCut 185 [],
  zeroCut 182 [zeroCut 181 [],zeroCut 180 []],zeroCut 183 [],zeroCut 187 [zeroCut 184 []]] [checked186]]
private def checked230 :=
  mixedCut 230 [zeroCut 224 [zeroCut 195 [zeroCut 194 []]],zeroCut 225 [zeroCut 219 [zeroCut 206 [],
  checked207,zeroCut 205 [],zeroCut 208 []],zeroCut 209 [],checked220],
  zeroCut 227 []] [mixedCut 226 [zeroCut 222 []] [mixedCut 223 [zeroCut 221 []] []],mixedCut 228 [] []]
private def checked244 :=
  zeroCut 244 [zeroCut 240 [zeroCut 232 [],zeroCut 233 []],zeroCut 241 [zeroCut 236 [zeroCut 234 [],
  zeroCut 235 []]],zeroCut 242 [zeroCut 237 []],zeroCut 243 [zeroCut 239 [],zeroCut 238 []]]
private def checked255 :=
  zeroCut 255 [zeroCut 252 [zeroCut 251 [zeroCut 249 [],zeroCut 250 []]],zeroCut 253 []]
private def checked265 :=
  zeroCut 265 [zeroCut 254 [],zeroCut 248 [],checked255,zeroCut 262 [zeroCut 259 [zeroCut 256 []],
  zeroCut 260 [zeroCut 257 [],zeroCut 258 []]],zeroCut 263 [],zeroCut 264 [zeroCut 261 []]]
private def checked277 := zeroCut 277 [zeroCut 276 [zeroCut 275 [zeroCut 273 []],zeroCut 274 []]]
private def checked296 :=
  zeroCut 296 [zeroCut 293 [zeroCut 288 [zeroCut 285 []],zeroCut 287 [zeroCut 286 []],zeroCut 289 [],
  zeroCut 291 [zeroCut 290 []]],zeroCut 294 [zeroCut 292 []]]
private def checked308 :=
  zeroCut 308 [zeroCut 304 [zeroCut 300 []],zeroCut 305 [zeroCut 303 [zeroCut 301 [],zeroCut 302 []]]]
private def checked317 :=
  zeroCut 317 [zeroCut 315 [zeroCut 298 [],zeroCut 299 []],zeroCut 316 [checked308,
  zeroCut 309 [zeroCut 306 [],zeroCut 307 []]],zeroCut 314 [zeroCut 312 [zeroCut 310 []],zeroCut 311 [],
  zeroCut 313 []]]
private def checked325 :=
  zeroCut 325 [zeroCut 319 [zeroCut 318 []],zeroCut 322 [zeroCut 321 [zeroCut 320 []]]]
private def checked341 := zeroCut 341 [zeroCut 340 [],zeroCut 339 [zeroCut 338 [zeroCut 337 []]]]
private def checked350 :=
  zeroCut 350 [zeroCut 349 [zeroCut 346 [],zeroCut 347 [zeroCut 345 []]],zeroCut 348 []]
private def checked354 := zeroCut 354 [zeroCut 353 [zeroCut 352 [zeroCut 351 []]]]
private def checked365 :=
  zeroCut 365 [zeroCut 360 [zeroCut 358 [],zeroCut 359 [zeroCut 357 []]],zeroCut 361 []]
private def checked377 :=
  zeroCut 377 [zeroCut 370 [zeroCut 368 [],zeroCut 369 [zeroCut 367 []]],zeroCut 375 [zeroCut 371 []],
  zeroCut 376 [zeroCut 372 [],zeroCut 374 [zeroCut 373 []]]]
private def checked381 := zeroCut 381 [checked365,zeroCut 366 [zeroCut 363 [zeroCut 362 []]],zeroCut 364 []]
private def checked382 :=
  zeroCut 382 [zeroCut 380 [zeroCut 356 [],zeroCut 355 [zeroCut 344 [],checked350],checked354],
  checked381,checked377,zeroCut 378 [],zeroCut 379 []]
private def checked405 :=
  zeroCut 405 [zeroCut 403 [zeroCut 400 [zeroCut 399 []]],zeroCut 402 [zeroCut 401 []]]
private def checked409 :=
  zeroCut 409 [zeroCut 397 [zeroCut 393 [zeroCut 392 []],zeroCut 394 [],zeroCut 395 []],
  zeroCut 398 [zeroCut 396 []]]
private def checked417 :=
  zeroCut 417 [zeroCut 407 [],zeroCut 408 [zeroCut 389 [],zeroCut 390 []],zeroCut 391 [],checked409,
  zeroCut 410 [checked405,zeroCut 406 [zeroCut 404 []]]]
private def checked432 :=
  zeroCut 432 [zeroCut 427 [zeroCut 426 []],zeroCut 428 [],zeroCut 431 [zeroCut 430 [zeroCut 429 []]]]
private def checked448 :=
  zeroCut 448 [zeroCut 445 [zeroCut 444 [zeroCut 443 []]],zeroCut 446 [],zeroCut 447 []]
private def checked450 :=
  zeroCut 450 [zeroCut 438 [],zeroCut 439 [zeroCut 436 [zeroCut 434 []],zeroCut 435 []],zeroCut 437 [],
  zeroCut 442 [zeroCut 441 [zeroCut 440 []]],checked448]
private def checked454 :=
  zeroCut 454 [zeroCut 388 [],zeroCut 422 [checked417,zeroCut 418 [zeroCut 411 [],zeroCut 412 [],
  zeroCut 413 [],zeroCut 414 []],zeroCut 416 [],zeroCut 415 []],zeroCut 423 [zeroCut 421 [],
  zeroCut 420 [zeroCut 419 []]]]
private def checked455 :=
  zeroCut 455 [checked454,zeroCut 453 [zeroCut 424 []],zeroCut 451 [zeroCut 425 []],checked432,
  zeroCut 452 [zeroCut 449 [zeroCut 433 []],checked450]]
private def checked466 :=
  zeroCut 466 [zeroCut 460 [zeroCut 457 [],zeroCut 458 [zeroCut 456 []],zeroCut 459 []],zeroCut 461 [],
  zeroCut 462 [],zeroCut 465 [zeroCut 464 [zeroCut 463 []]]]
private def checked471 :=
  zeroCut 471 [zeroCut 468 [zeroCut 384 [zeroCut 383 []],zeroCut 387 [zeroCut 385 []],zeroCut 386 []],
  checked455,checked466,zeroCut 469 [zeroCut 467 []]]
private def checked473 :=
  zeroCut 473 [zeroCut 332 [zeroCut 281 []],zeroCut 330 [zeroCut 282 []],zeroCut 327 [zeroCut 284 [],
  zeroCut 283 [],checked296,zeroCut 295 []],zeroCut 328 [zeroCut 324 [zeroCut 297 [],checked317],
  checked325,zeroCut 323 [],zeroCut 326 []],zeroCut 331 [zeroCut 329 []]]
private def checked478 :=
  mixedCut 478 [zeroCut 1 [],firstZeroCut,zeroCut 231 [],zeroCut 477 [],
  zeroCut 474 [zeroCut 270 [zeroCut 245 [checked244]],zeroCut 247 [zeroCut 246 []],
  zeroCut 268 [zeroCut 266 [checked265]],zeroCut 269 [zeroCut 267 []]],zeroCut 475 [zeroCut 271 [],
  zeroCut 279 [zeroCut 272 []],zeroCut 278 [checked277]],zeroCut 280 [],zeroCut 476 [checked473,
  zeroCut 472 [zeroCut 334 [],zeroCut 333 []],zeroCut 342 [zeroCut 335 []],zeroCut 336 [],checked341,
  zeroCut 343 [],checked382,checked471,zeroCut 470 []]] [checked229,checked230]

theorem closed_45_47_1_268435456_13_19_31_43_47 :
    MathFleet.W114.Derives 45 47 1 268435456 {13,19,31,43,47} := by
  have h := (checked478).proof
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
