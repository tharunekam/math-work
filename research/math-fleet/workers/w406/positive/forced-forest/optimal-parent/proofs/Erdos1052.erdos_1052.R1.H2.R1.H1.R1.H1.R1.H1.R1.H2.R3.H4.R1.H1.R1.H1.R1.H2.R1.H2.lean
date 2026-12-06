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


/- Each recorded answer is checked with the original proper-factor and Fermat
classifier. The later lookup reuses it only for the identical integer. -/
private def compEntries : Array ℕ := #[
  0x7fffbfdbfff,0xddc7f3ff,0x1ffefffff,0x7fffbdbfffff,0xf37bf7efe,0x79fffeffe,0x1,0xf3dffbfffff,0x2fd0dfeff,0x1750fe02,0x3771fcffe,0xffff7fbfffff,0x5fbfbffff,0x7fffbfdbf,0x4533ff,0x12f7b7ffeff,
  0x1,0xbbbffdef,0x1,0x2fd3fff,0x3fffdefff,0x18ba96e,0x8a67ef,0x987487efff,0x195b9d36ff,0x2fd7bfe,0x1554ffcf,0x1e7bff,0x7fffbfdbfffe,0x5b7f37e,0x5fa1bfe,0x5ddbffffff,
  0x1fbfffffffff,0x79fffef,0xf552846e,0x1,0x2afea7eff,0x79fffef1efff,0x165e5fbf,0x1,0xf3d4913fe,0x1,0x1,0x17c7ffff,0x3ffdf20040b,0x3f127f33b,0x2aa800ffe,0x5ec0eff,
  0x1,0x3f0fcffe,0x1,0x2ffdfffff,0x1777ffbff,0x4b8702,0x1,0x32fa3fe,0x12d20ff,0x4b7bfff,0x1ffefff,0x1,0xf3fffcf,0x555001fbf,0x8fd14403f,0x1,
  0x5fa0ff,0x1,0x7aa94233ffe,0x11fc10fe,0x3cf6f7efe,0x1777ffffbf,0x79efffffcff,0x11772dfef,0x2afff7eff,0x5fa1fffeff,0x2eefff7bf,0x11479f53f,0x1,0x1ffefdfffeff,0x5fbfbff,0x7fffbfdb,
  0xbf43dffbff,0xbf4ffff,0xcffff,0x1,0x1,0x96f7bfff,0x3ffdfbf,0x1fbff00f,0x1e427efff,0x2fd0f3,0x2f715cf,0xcc6003fe,0x17e879be,0x1,0x1,0xf3fffffe,
  0x38e7afff,0x7fffbfff,0x67ffca2bf,0xbff7ffe,0x177ffe,0xbbbffffdfbf,0x55ffd4fff,0x23f821bf,0x1e7b7bf7efff,0x5dfffffffff,0x1,0xc6217ef,0x66fffffff,0x1,0x79fffeffff,0x79effe,
  0x2e920fff,0x3fffdee,0x1977dbf,0x5dfffff,0x5fbfffbff,0xcfffd8fff,0x331801be,0x47f043,0x19b7fefffff,0xe14017e,0x1,0x1f93fd4f,0x2fdffdefff,0xffff7bffff,0x1,0x1,
  0x1,0x3cffff3ff,0x1eabf6ffff,0xfff3ffffff,0x1,0x2aa9fbe,0x1,0x1be5fbffff,0x96f3,0xfff7bffffff,0x1e7fffbe,0x1,0x79edefe,0x5fffffff,0x7efbe83,0x1fbff00ff,
  0x1,0x337feff,0x8073dbe,0x337efffff,0x33fff63,0x67201bffff,0x17e879bffffff,0xc5d66ffff,0x1,0xddc7f3,0x8a67d4e,0x1,0x1,0x1e7ffbfffff,0x1,0x22ee5bfff,
  0x4ae30bf,0x45dcbcffff,0x2fd3fffff,0x5ddbffff,0x1,0x1e7bffffff,0x4bdeffffff,0x1,0x1fbfffffff,0x4b7bdbff,0x2aa9fbffff,0xaaa007bf,0x1,0x12deffffff,0x17e8ffffe,0x4b7bdbfff,
  0xfdffe03f,0x5f7fffffff,0x66307bf,0x79effff3fff,0x157efffffffff,0x203fbefff,0x2efffa1f,0x7fffbdbfff,0x5fa1ef,0x1,0x7ff9ffbfff,0xaaa003fff,0x1,0x1ffef0003f,0x1e7fffffb,0x17b03bfe,
  0x7ffbcffff,0xaaa007bff,0x5ddd10e,0x3fffdfffffbf,0x157f4beff,0x67efffffff,0x67267feff,0x4bdefffe,0x2efffb,0xce4cffe,0x1,0x2eeff,0xffffcffe,0x1fffefffffe,0x3ffdf8003f,0x1,
  0x1,0x198c3ffffff,0x2f715cffff,0x1fbffff,0x12b941efff,0x33183fffe,0x5ddffeffe,0xf37bf7feffe,0x4b8707bfff,0x67ffffeff,0x1,0x17e87fffb,0x3ffdefffff,0x2fd1fb,0xf3dffb,0xffff7fbfff,
  0x147dffd4f,0x7aa94230f,0x7fffbdb,0x3ffdfbfffffff,0x3f0ce10ff,0x22ee5be,0x1,0x4b79f690bf,0x968e83f,0x5f3f7fff,0x1,0x79be,0x6630ff,0x1,0x1,0x2fdfffcffff,
  0x1,0x1,0x12d20f,0x1,0x7fffbfe,0x25ef7ffeffff,0x2efe87f,0x203bfbff,0x96f0ac62f,0x2fd0f3ff,0x7ffbcfff,0x198c3fffff,0x1,0x1ffefcfff,0x7ffbffffff,0x33091ffbfff,
  0x17e8ffffff,0x7ffbfffffff,0x656f46ff,0x79ee,0xcff96ff,0x1,0x17e83fe,0x1,0x12b941ef,0x336ffffffffff,0x1,0x8baa7fbfff,0x2aa9ffbfff,0x5d243ff,0x2fd0fff,0xf3fffffff,
  0x45dfbff,0x4b7fda3,0x23f917bff,0x63115efff,0x96f7bffffff,0xbbfa1fcff,0x336ffffff,0x1,0x19c9bfe,0xbbbffffe,0x5ddffffefe,0x1,0x8cfa1ef,0x38e7affff,0x1554003ffff,0x6ee3ffbff,
  0x25ef6ffffff,0x17e8fffffff,0x1777f443,0x3d54a11bfff,0x25727220f,0x22ea9f53e,0xbbbffe,0x1,0x17b92cfe,0x1c739dff,0x1,0x97ffffbf,0x3cf7ffffbe,0x7fffbffff,0x1,0x1,
  0x5f7ffffffff,0x2aa801ffefe,0x5dfcf87,0xabf25fc2f,0x1,0xf55296f,0x1,0x1,0x1bb8fee,0xbf41feff,0x1,0x25ef7ffef,0x656f46fff,0x7aa94230fff,0x67267ffef,0x1,
  0x1f87e7f52,0x96ecec8fe,0x1f93feffff,0x1,0x18ba93ffff,0xabf7fffefe,0x1,0xb2db83fff,0x45dcbcfff,0x3cf5244ff,0x67ffffff2f,0xbff7ffff,0x1,0x1,0x1,0x3d57effe,
  0x1,0x9b66d3f,0x2cb6e1bff,0x1f93feff,0x1,0x1,0x3cffffff,0x2ffdffe,0x790bff,0x7aa9423ff,0x25bdeffff,0x177ffff,0x1,0x1fbffbe83f,0x3fffdefffe,0x3ffcffffff,
  0x555003ffe,0x1,0x1,0x1,0x4ae4e442,0x1,0x1,0x7fffe7fef,0xf198fff,0x1,0xbf43ce,0x17c7ff,0x18ba96ff,0x1,0x157efdf53,0x1777443,
  0x203fbeffff,0x1,0x8a67eff,0x1,0x3cffff7bfff,0x3f7e0007bff,0x17e83ffe,0x5ddbf,0x1,0x3ffffff,0x1,0x1e6f7efe,0x3fffdffffbf,0x6630fffff,0xc6228f,0x5ec0ecff,
  0x1,0x157f51fb,0x3cfffffff,0x2efffbfff,0x19c9bffff,0xb32fbfe,0x1bb8ffeff,0xc456ff,0x17e87bfffe,0x66fe,0x7fffbdfffbff,0x8fa037eff,0x5ffff7ff,0x1,0x7fffbdbffff,0x1,
  0x1,0x1,0x2fd0ffffffff,0x228f37be,0xbf43ffffff,0x5dffff,0xc622be,0x155400fff,0xbf3ad8d23,0x79effff3ff,0x1,0x790bffe,0x12b941eff,0x968e83,0x5fa1eff,0x4bffffffff,
  0xa3effff,0x1,0x1,0x3d57eff,0x12b93892f,0x1,0x2efffbff,0x12de1d8bf,0x1,0x1,0x177fffffffff,0x1,0xcbe9bf,0x4b8707bf,0x25bdfb482,0xf3dfbfffff,
  0x1,0xbf41ffef,0x1,0x1554fdefe,0xddc4fffe,0x67ffec7bff,0x1554ffcff,0x19fff296e,0x970e03f,0x1e6f7efffff,0x25bdefffff,0xf5528460f,0x2fd0ffffe,0x1,0x7ff9ffbffff,0x337eff,
  0x5fa3ff,0x1,0x1e7bfff,0x1,0x3fffdeffffff,0x71cf7fff,0x1,0x970e03fff,0x4b4741fee,0x1f9287f,0xffff7bf,0x2fd07ffbf,0x1,0x1,0x1eaa515ef,0x1,
  0x3771fdbfff,0x1349dfff,0x45dcb3ff,0x5ddffecffff,0x1,0x3cf6f7efffff,0xabffe9d3f,0x1fffffffbfff,0x7efbd85ef,0x12e31f42fe,0x1f93fffefff,0xbe7efbf,0x67201efff,0x18bacff,0x1,0x66ffffffff,
  0x1,0x1777ffbe,0xbbbffdffbf,0xf3fffe,0x1e427eff,0x8a618e,0x1,0x1,0xffff7fb,0x157effffffff,0x17fefffbffff,0x1,0x11772cffff,0x7fffbe,0xfff38004f,0x337fffeffff,
  0x17e87ffbfe,0x32b73a6ff,0xbbffe7c2fe,0xf54c6ff,0x1ffffbffff,0x5fa1fbff,0x3f7e0007bf,0x79fffeffffe,0x12de61082,0x407d4d43e,0x2fd0ffff,0x1e7fbf,0x2effe87,0x5fbffbfffe,0x1,0xaaa001ffbff,
  0x1,0x4b7bdbfffff,0x7effe82ff,0x25bdecf,0x11772defff,0x3ffcff,0xcdbfe57a3,0x17e8ffe,0xf3d4917bf,0xcfffffff,0x5997cf,0x55ffd4f,0x1,0xfdfffffefff,0x5ddbffffffe,0x79effff,
  0x2e920ffff,0xffffcfffffe,0x7effbe443f,0xf3dfbffffff,0x4b4741fbff,0x5dfffffff,0x1,0xf3fe,0x7ffbcffffe,0x1e7ffb,0x555001fbfff,0xb2db83f,0x174811fb,0x1ffe7000a,0x2aa8007ffbf,0xf3dfbfe,
  0x1e7bfffcf,0x17fffc7e,0x2e9023e,0x1,0x66ffffe,0x1,0x2f9e03efff,0x79fefff,0x79fffef2,0x337fffef,0x2fd0fff7fbe,0x2affffff,0x96ffffff,0xfffffffff,0x5fbffbe,0x1,
  0x1,0x3cffe17be,0x1777ffffb,0x79efdfefe,0x4b7bdbffffff,0xf3dfffefff,0x3cf7eff7eff,0x1,0x5ddbffe,0x63114ff,0x67effffff,0x1fbfff,0xabf7eff,0x25ef7ffefff,0x7aa9457bf,0x5ddd10ff,
  0x177ff3e1f,0x5fa1bffffe,0xdf2ffcf,0x32fa7fbfe,0x165e4fff,0x1554fdefffe,0x1,0x2e921f692f,0x1,0x3cffff78f,0x19c807bf,0x1,0x1777ffb,0x1,0x3f7e0007b,0x5dffffff,
  0x78ca83f,0xf3dfffeff,0x2afea7efff,0x25bdecff,0x4b8c7ff,0x25bdecfff,0x1554007b,0x1,0x65f3a7bff,0x1,0x1,0x555000ffe,0x4b8c7fff,0x1,0x198c780f,0x5fbfffbfff,
  0x7aa636ffe,0x3cffff7bf,0x1ffffbffffff,0x1bae0cc3,0x11772deffff,0x1,0x3fffe,0x67ffec7bfff,0xabfa74e,0xaaa002,0x17fffc7fff,0x12deff,0x25bdecffff,0x2afffffffe,0x3175feff,0x407f7ffff,
  0x1,0x165e5fbff,0x1,0x5ddffecf,0x3ffcffe,0x1,0x1554007bf,0x19c807bfff,0x17fefffbf,0x1,0x1,0xbbb2223,0x1,0x1e7e91ef,0x1,0x1,
  0x67267feffe,0x336fffffff,0x8bb96fffe,0x3ffdfa,0x6ee26ff,0x2e920ff,0x7fffe7feff,0x1,0x4bdefffff,0x17e8ffff,0xf3dfb,0xce4cff,0x98bfef,0x3cffff3,0xf3ffdfbffff,0x1eaa508cfff,
  0x5ffbfbf,0x1,0x1,0x3cffffe,0x1,0x3fffdfeff,0x1,0xffffdeffff,0x2efffbf,0x1,0x79effffffe,0x1,0x97bfed03ff,0x1ffffbfff,0x1,0x19b7feffffff,
  0x1,0x1,0x1,0x1,0x1,0x1,0x8bb96fff,0x3fffdfee,0x1,0xbf43cffff,0x1,0x79efdffef,0x67201bff,0x201cf7bf,0xbf43cffffe,0x1,
  0x1,0xbbbffffff,0x1,0x1,0xcffffffff,0xfff7bffff,0x7ff9f000b,0x63115fa,0x4ae4e443ff,0x31752dbf,0x4b7bffffff,0x1fffeff,0x3ffce0013e,0x1ffef3ff,0x5fa3fffff,0xaaa007ffb,
  0x79bffff,0x5997cfe,0x4bcffff,0x25bdeffffff,0x3fffdedefff,0x2fffffff,0xf5528460ff,0x157effffe,0xbf5ffbff,0x114bdc03,0x101beff,0x1ffefdffefff,0x1,0x2fd07fbf,0xf3dffbffff,0x1,
  0x1,0x1554ffe,0x1,0x1,0x17e879b,0x1,0x1777ffbdfeff,0x18ba96fff,0x1,0x4b8c7ffff,0x4bdefff,0xf3fffdefff,0x97bffffffff,0x2efe8397f,0x555001effe,0x8cfa1eff,
  0x2eefffffffe,0x1,0x1,0x2fd0ffffff,0x1,0x1,0x17e87bf,0x1bb8fedeff,0xe3bfefff,0x11772cf,0x1,0x1,0x197d1fefe,0xbf43fffe,0x17e8fe,0xffff7bfffff,
  0x1,0x1,0x1,0x1,0x1,0x1,0x17e879bffff,0xffffdefff,0x4532a6ff,0xfff7bfff,0x5fa1ffeff,0x1,0x1bb8fedef,0x1,0x79fffffef,0x3ffdfbffe,
  0x96f3483f,0x11772ff,0x11754fff,0x7ff9ffbfffff,0x1ffef3ffff,0x2cb6e0f,0x79effff3,0x2aa801efff,0x1,0x3188afcff,0x5fa1e6f6f,0x1,0x79efffff,0x18c453f,0x5dffcf87,0x1,
  0x55fbf7feff,0x1,0x5dfd0a1f,0x2fd1fbff,0x11fc10ffff,0x3ffdfbfffe,0x1,0x451b48f,0xcad36a64bf,0xcdfbd960b,0x33f7fefff,0x1ffffbe,0x336ff95e8f,0x33f7ffeffff,0x26215bf,0x4bdeffffffff,
  0x1,0x5fa3fff,0x97146ff,0x1,0x177ff,0x1,0x3cf5245efe,0x1,0x1fbfffffe,0x7fffbdbff,0x656befff,0xe3fefee,0x3f7d05effff,0x2f95efe,0x25c63cc8f,0x3cffff3fff,
  0xbbbff,0x1,0x25727222,0x157ff4df3f,0xf3fffffffff,0x1,0x1554fffff,0x7effbe443ff,0x3d57ee,0x1,0x7fffbffffff,0xce4e,0x1,0x1,0x1,0x1,
  0x257283e,0x1e7bfffe,0x1,0x7effc0603,0x3ffcffffffff,0x1ffffbffffffe,0x19b7feff,0x12ffffff,0x1,0x5ffff7ffff,0xbf5ffbe,0x3cfffffffff,0x2efe8397,0xffffdeff,0x2ffdffffff,0x1,
  0x1,0x157ff4df3,0x174811fbfff,0x1,0x1,0x1,0x1,0x1e7fbffff,0x11479bff,0x1,0x98beffe,0x177fffffff,0x5d2047bf,0x3cdefff,0x1777ffbfff,0x1,
  0x12b941effff,0x5ffbfbffe,0x4ae4e83f,0x3fffdefffffff,0x79fffef1ef,0x28fb6fe,0x96ffff,0x5ffbffbff,0x79ffef,0x2fdfffcf,0xabfa953,0x4bdffffefff,0x79ffefcfe,0x96f3fff,0x1,0x331800f,
  0x1,0x3f0fcff,0x1,0x1,0x1,0x1,0xfff7bffffe,0x1,0xbf43cdefff,0x1,0x17e87ffb,0x67ffffef,0x1,0x5f7fffff,0x336fffffffff,0x7fffe7fefffe,
  0x5ddffeffff,0x2fdfffff,0x3fffdfefffe,0x1,0x5fa1ffeffffe,0x672fff,0x1,0x8951d6fff,0x1,0x1,0x1,0x1177effff,0xf3ffe,0x1,0xcfffffe,0x63115fbe,
  0x1eaa508dbff,0x1,0x1,0x1,0x96f3f,0x8bb97bfff,0x1e7fffbc7bf,0x1,0x1e7fbfffff,0x1e7fffbcff,0x1,0x203fbee,0x1,0x5ffbffefff,0x1,0x1,
  0x66123ff,0x1,0x3cdefffff,0x1,0x7ffbcffffff,0x1,0x96f0a0638f,0x1e7fffbcf,0x1,0x1e7ffbff,0x7ff9ffbf,0xaaa003e,0x4b7bffff,0x1f9287ff,0x67201e03,0x157eff,
  0x31752dbff,0x12e1c0fe,0x3fffffff,0x198c3fe,0x555002,0x1,0x1,0x32b74fff,0x1,0x1e7ffbfff,0xbbf72bff,0x5fa1e6f6ff,0x2fd1fbfffff,0x25bced213,0x3771fcff,0x1e7fffbff,
  0x2ea1ff,0x1ffefe,0xce4dfee,0xffff7bff,0xcc6003f,0x8a654e,0x1e7fffa,0x1,0x1,0x7ff9ffbff,0x1,0x1,0x12defff,0x2fd07fbffe,0x1e6f7effe,0x1,
  0x17e87fffbf,0x97ffffbff,0xb2db83ff,0x25bdefff,0x67fff296ff,0x174811fbf,0x7fffbdfffbf,0x4bcfffffff,0x177ffffffff,0x3f7ff41780f,0x96f3fffffff,0x3cf7fffbfff,0x1,0x25bdecfffff,0xf3fffcff,0xf3dbff,
  0x8baa7bf,0x17ffffff,0x1,0x65f3a7bf,0x555000ff,0x79ffefffff,0x2cbc9bf,0x1eaa508cff,0x177ffb97ff,0x1,0x25e7fffeff,0x1,0x1,0x5fa1ffef,0x1ffef3fff,0x33f7feff,
  0x25c62e,0x177f43fbe,0x1,0x65df6fff,0x96fff,0x1,0x1,0x55fff53f,0x17cfdfff,0x1,0x1,0x96f3ffffff,0x1eaa515eff,0x8bb97a,0x8baa7fa,0xf3dffbf,
  0xbbbffdefff,0x1,0x1,0x8c43f40bf,0x2eefffff,0x1,0x1777ffbfffe,0x1,0x1fbff00fff,0x7ffa,0x1ffeffffffff,0x3fffdedef,0xbf7fffff,0xcc61feff,0x25bb3b23f,0x1e7bf,
  0x1,0x1,0x1,0xcfff,0xf3dfbffe,0x157efff,0x3f7e03fff,0x337effff,0x8baa7bfff,0xbd81dbfff,0xf3dffbff,0x337efffffff,0xffffff,0x9b67393ff,0x8baa7fbff,0x2afea54ff,
  0x1,0x2cb3c2ff,0x7aa94230ff,0x23f821bfff,0x1e7bfffcff,0xcadcdf3,0x79bfffff,0x1,0x5fa1fbfffff,0x1554fdef,0xbbbffdefffe,0xf3fffde3e,0x67201eff,0x1,0x1,0x337fefff,
  0x2afffff,0x1,0x45dfbffff,0x11f3c46ff,0x18bacffff,0xcbe8ffff,0x5ddffee,0x3cffff,0x65f3a7fbf,0x45dcb3fff,0x3ffce0013,0xf3ffdfbe,0x1fffffffbf,0xbf43ffe,0x4bcffffe,0x1ffffa,
  0x7fffbdbe,0x6eddf0be,0x2333f7fff,0x177ffffff,0x2afff,0x96f7bf,0xf5528463ff,0x1,0x55fd3a6e,0xf3dbfffff,0x1,0x3cf7fffbff,0x1,0x100efffff,0xf3fffcfffff,0x1,
  0x2efffbfffe,0xf3ffdfa,0x3cf7fffbf,0x1,0x1,0x5ddffecff,0x97bfffffe,0x25bcff,0x12d1d07fbff,0x4b7be,0x2aa802,0x1,0x1,0x2fd1ffbfe,0x12de7690a,0xa3d0311bfe,
  0xbbba21bf,0x1,0x555001fb,0x1,0x555003e,0xfdff7c88ff,0x3fffdedefffe,0x33f7ffef,0x2aa9fbfff,0x1,0xcfffe5fbe,0xf55296ff,0x79fffef3fe,0x7ffbcff,0x2aa9ffbff,0x1,
  0x1554003ffe,0x1,0x1,0x1,0x3f7dfe0a,0x3fffdffffb,0x1554007bff,0xc5d66fe,0x45dcb3,0x97bfff,0x66307bffff,0x1,0x3ffdefff,0x5ddffef7fb,0xcfff96fe,0x2f9e02fff,
  0x66ffff,0x1,0xcfffe5fef,0x3f7ff80fff,0x1,0xc456fff,0x6ee26f,0x19848ffe,0xb3185eff,0x1,0xbf5ffbffff,0xf3fffdeff,0x2eedffefff,0x1,0x1,0x1,
  0x3f7d05efff,0x1fffffffbffff,0x1,0x17ebffffe,0x25ef6f,0x1be5ffbf,0x157effffff,0x1,0x67effe,0x25bfffffff,0x2afff7efff,0x1fbff00ffff,0x26d9b4fff,0x177ffb97,0x2eeffff,0xffffe,
  0x1,0x1fffffffb,0x1,0x1,0x1,0x1,0x2eedffeff,0x1,0x79ffefe,0x1,0x71ce77ff,0x228f3def,0xcbe9bffff,0x4ba3ef,0x7ffbe,0x1,
  0x1,0x2aa800fe,0x1ffefdfffee,0x1,0x337fffeff,0xaaa001ffb,0x5ffffff,0x1,0x2fdfffcff,0x96ffb47bff,0x1fffeffffe,0x1,0x22ee5a,0x1,0x2eefff7bfe,0x4ba3efff,
  0x1,0x2aa803f,0x2effffffa1f,0xbbf72bfff,0x79bff,0x1,0xabfa953f,0x97bb40fe,0x1,0x3c84ffff,0x1ffefffffffff,0xaaa00ffe,0x19b7fcc8f,0xce4ffff,0x1,0x25bdee,
  0xfffffffe,0x25bcfffff,0x79bffffffe,0x2eedccbff,0xfff79ffffbff,0x656f46fffe,0x228f3deff,0xfff3fff,0x1eaa52fff,0x1ffef3f,0x1,0x1,0x555001eff,0xfff7bff,0xbd81cfe,0x33f7ffefff,
  0x25ef6fff,0x157ffffffefff,0xffffdef,0x195b9b38ff,0x28fb6f,0x1,0x1,0x5ffbffefe,0x7ff9ffb,0x1,0xbf7ffffff,0x18ba93ff,0x79ffeffff,0x1,0x1ffefdfffefff,0x1e7ffbffffff,
  0xb2eb5eff,0x33187fbfff,0x96f3ffff,0x1,0x7ffbcf,0x3ffdeff,0x2f6073f,0x3f7d05eff,0x96fffffffff,0xc5d7bff,0x96f3b484f,0xfff7bf,0x18ba93f,0x1,0x7ffbffff]

private def compEntry (i : ℕ) : ℕ := (compEntries[i]?).getD 1
private def compIndex (q : ℕ) : ℕ := (q+q/65536)%1279

private def compEntryCorrect (i : ℕ) : Bool :=
  let n := compEntry i
  decide ((n%2 == 1) = w47Residual (n/2))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem compTableCorrect : (List.range 1279).all compEntryCorrect = true := by
  decide +kernel

private def cachedResidual (q : ℕ) : Bool :=
  let n := compEntry (compIndex q)
  if n/2=q then n%2 == 1 else w47Residual q

private theorem cachedResidual_agrees (q : ℕ) : cachedResidual q = w47Residual q := by
  let i := compIndex q
  let n := compEntry i
  change (if n/2=q then n%2 == 1 else w47Residual q) = w47Residual q
  by_cases h : n/2=q
  · rw [if_pos h]
    have hi : i < 1279 := Nat.mod_lt _ (by decide)
    have checked : compEntryCorrect i = true :=
      List.all_eq_true.mp compTableCorrect i (List.mem_range.mpr hi)
    change decide ((n%2 == 1) = w47Residual (n/2)) = true at checked
    have same : (n%2 == 1) = w47Residual (n/2) := of_decide_eq_true checked
    simpa only [h] using same
  · rw [if_neg h]

private def isComp (q : ℕ) : Bool := or (smallComp q) (cachedResidual q)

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
  simp only [isComp, cachedResidual_agrees, Bool.or_eq_true] at h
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

private structure Fact (s : State) : Prop where
  proof : StateValid s

private abbrev V (code : ℕ) := Fact (unpackState code)

private def A {s : State} (h : Fact s) : Accepted := ⟨s,h.proof⟩

private theorem C {s : State} (cursor : ℕ) (cuts : List Accepted)
    (ok : (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : Fact s :=
  ⟨verifyPolicyChunk s cuts rowPolicy 0 cursor ok⟩

private lemma p0 : V 0x682070212a96e0 := C 0x2a0000a41181d000074040080000a005026 []
private lemma p1 : V 0x120870806d14a1 := C 0x200002b0000880402600009c13018 [A p0]
private lemma p2 : V 0x290620682132dae0 := C 0x21040000040000100b4000000100201681a []
private lemma p3 : V 0x9043470806a5621 := C 0xd0000500000400805002816026 [A p2]
private lemma p4 : V 0x32062070212a5ae0 := C 0x1101d05c0001700003a0000e81d []
private lemma p5 : V 0x9240870806c98a1 := C 0xd000000038040000100a00d026 [A p4]
private lemma p6 : V 0x3103868224253e2 := C 0x9803807 [A p1,A p3,A p5]
private lemma p7 : V 0x240870c06e94a1 := C 0x200502f00e01c0002f0000000400a00e05800007 []
private lemma p8 : V 0x63040d24b5462 := C 0x60000401a0060000180b81406600819031 []
private lemma p9 : V 0x31820702249d5e2 := C 0x1b03500005c0000300400003031 []
private lemma p10 : V 0x3024206035ac5e9f := C 0x800000003c0000e0100000680c21600005009 []
private lemma p11 : V 0x7243440c06b5921 := C 0x440000001001c03005 [A p10]
private lemma p12 : V 0x38349074319b5e := C 0x8000000602e0000300003001803017 []
private lemma p13 : V 0x1c1c0890742bdcde := C 0xb0060000000b006 []
private lemma p14 : V 0xe081c0890742c1ede := C 0xb00600c0000401b02c000000080340580b00002c0180b817 []
private lemma p15 : V 0x1087240868e1071a9f := C 0x50000180b80002e0000b81900005c02805 [A p12,A p13,A p14]
private lemma p16 : V 0x3426207021ea9c5e := C 0x3c0000f00003c07c0001e0000780e8000100700001a []
private lemma p17 : V 0x7821a3840326a5b9f := C 0x420800d0000340000d007 []
private lemma p18 : V 0x191306207021ea605e := C 0x2203a0000f8000000001202303e0000f8220000880e81d []
private lemma p19 : V 0x9831038682243d960 := C 0x1c0001a000068038000340000c016 [A p16,A p17,A p18]
private lemma p20 : V 0x18c1038682241d762 := C 0x180002c0180a80002a0500000502604806060080000400040c01001 [A p11,A p15,A p19]
private lemma cut21 : V 0x120434708180d2a3 := C 0x20000c00300000c01001025 [A p6,A p7,A p8,A p9,A p20]
private lemma p22 : V 0x1106041153aa1a9f := C 0x5c1e0000780001e03e0000f401039 []
private lemma p23 : V 0xe950404b83223dcde := C 0xd81700005c1d0410000f82000007c130007c0b3f []
private lemma p24 : V 0x18910208a9d76aa39b := C 0x1142380801011800046000114000440100200000a []
private lemma p25 : V 0x8830208a9d0eee01d := C 0x12c248000941200004908a1200000801010c21842 [A p24]
private lemma p26 : V 0x39d2a0808322a1f5e := C 0x14228000861300b841 [A p25]
private lemma p27 : V 0x190e2419550ea19d := C 0x2681700005c1e00000e0f00280000e0f00283e []
private lemma p28 : V 0xe950404b83121dc60 := C 0x3f0020000001702e1041f03e0000f81e83f0000141e8020000fc00001 [A p27]
private lemma cut34 : V 0x9065c0822a757a1 := C 0x3c00a0000106c001f8000720001c838 [A p22,A p23,A p26,A p28]
private lemma p30 : V 0x392a08083129da60 := C 0x3801000004000000360ec1a8170740001d0050040001c837 []
private lemma p31 : V 0x9060410d2ae5721 := C 0x20e4000070220f0000020000041b837 [A p30]
private lemma p32 : V 0x9065c0882b11821 := C 0x8380000f4010000020dc000020020dc1b837 []
private lemma p33 : V 0x14110620aa70e6631d := C 0x808c0002303b00e0000380009a0d400005 []
private lemma p34 : V 0x4832e041082a9d9a1 := C 0x10720e40003a0820f40100100000800a390000e41c037 [A p33]
private lemma p35 : V 0xa881a080970625662 := C 0x720e000000200008008010720001c037 [A p31,A p32,A cut34,A p34]
private lemma p36 : V 0x1518080970675662 := C 0x64004188390000e400038 []
private lemma p37 : V 0x91c0809706754e2 := C 0x1c0380000041c0000000041c8391d9b837 []
private lemma p38 : V 0x197020868e10253a3 := C 0x1000000001c03706e0001b8000a614c800372000000003906e0dca98cc001b953 [A p37]
private lemma cut47 : V 0x6081c341012e0d264 := C 0x1c0000720e01b8000000dc1b8000000e41b83706e4008003700000029052 [A p35,A p36,A p38]
private lemma p40 : V 0x7182010158a1662 := C 0x140003a00a1441e8320000141e801 []
private lemma p41 : V 0x2c2e04108181d3a3 := C 0x1e0500000c80088c0000831 [A p40]
private lemma p42 : V 0x18201012eb0ee4 := C 0x781401c8000640c41c8010640c41c838 [A p41]
private lemma p43 : V 0x2a206822425262 := C 0x260060000000c0060020dc1b837 []
private lemma p44 : V 0x546022475262 := C 0x98018000540001301f90000c0fc00837 []
private lemma p45 : V 0x24086881855123 := C 0x190010620dc000320000041b837 [A p43,A p44]
private lemma p46 : V 0x2470224750e2 := C 0x507e0000080002c0181f83e07e09400025 []
private lemma p47 : V 0x1220702249d2e2 := C 0x104a000080000aa0180280000200012837 []
private lemma p48 : V 0x182070d0448e64 := C 0x4a0000083706e0000082506e0dc0002506e0000083104a0dc00052 [A p45,A p46,A p47,A cut21]
private lemma cut49 : V 0x17020868e1030e25 := C 0x2980009e000298520000dc2985215a7100000000a784e [A p42,A p48,A cut47]
private lemma p50 : V 0x1203a3072995e := C 0x8014000328070000200000a00019432015 []
private lemma p51 : V 0xe8d00106bd860 := C 0x680000500006818c0380000e0003110c000a861 [A p50]
private lemma p52 : V 0x38050230ebd99f := C 0x4062 []
private lemma p53 : V 0x1c02210230ec1b9f := C 0x8000400003605c00063000024310000c618831017 []
private lemma p54 : V 0x7468040d0271760 := C 0x60000188310170000000b80002e04430005 [A p52,A p53]
private lemma p55 : V 0x30234420461d621 := C 0x130c20003000000e01400012 [A p51,A p54]
private lemma cut56 : V 0x8040d02e0ce4 := C 0x1d83502e0000b80006a0081b8000000dc29058 [A p55]
private lemma p57 : V 0xe1e1e588065d262d9 := C 0x40000d60200401c000000040000100700e017 []
private lemma p58 : V 0x3cb1002083040669bdd := C 0x3614c00b512da40006900400001068 [A p57]
private lemma p59 : V 0x79620043034ab9d5b := C 0x70001c0368000de1bc0006e0000200406e00001c3706d []
private lemma p60 : V 0x3c51620041040651e9d := C 0xd40e8208000001cc038000e40003516a00400001067 []
private lemma p61 : V 0xc2060404816143db1e := C 0x170d41c4010000d400833067 [A p58,A p59,A p60]
private lemma p62 : V 0x3830c048161495c1e := C 0x5000000350000001d03786f00001c378000dc1bc350020cc00034066 []
private lemma p63 : V 0x111620042030e69d9d := C 0x3b00001401c0000001001c0000002e1a83a87500400001068 []
private lemma p64 : V 0x78308048164469ddc := C 0x6a00001c000792001ec3d00001401c000730001e40396a []
private lemma p65 : V 0x38308048161489cde := C 0x1e03b86e02e0003701700419c00067 [A p63,A p64]
private lemma p66 : V 0x1c18404048161451e5e := C 0x1a8000170101d00b80002e0000b86a0d40140100000400034066 []
private lemma p67 : V 0xc9620182030e69d5d := C 0x1e43e01700005c0280007801401068 []
private lemma p68 : V 0xc8a2c402030e5201d := C 0x280380007801400002 []
private lemma cut73 : V 0x28b100208304061dadf := C 0x680ce0003503c0ce00033866 [A p61,A p62,A p65,A p66,A p67,A p68]
private lemma p70 : V 0x22282060a6561e := C 0xfe0001e0680d01f8000000fc0001e0680001a033867 []
private lemma p71 : V 0x79108181010a69a1c := C 0x810002001d041 []
private lemma p72 : V 0x281041820a223d95d := C 0x2081d0410fe0003787e [A p71]
private lemma p73 : V 0x70a0430a2295a5d := C 0x28000de0143887e []
private lemma p74 : V 0x385020820a2251c9d := C 0x1f8000810740142087e []
private lemma p75 : V 0xd110c080850e79c9c := C 0x40050000142087f []
private lemma p76 : V 0x385020830422699dd := C 0x740001d00010a210028410d00003f868 [A p75]
private lemma p77 : V 0x88a08181010a1d91e := C 0x1f8000830ea0143a87e0000143f867 [A p72,A p73,A p74,A p76]
private lemma cut91 : V 0x50208304144545f := C 0xd01f8338660000003407e0fc1980007e0001a03f0660cc00033866 [A p70,A p77]
private lemma p79 : V 0x362409834d5c9b := C 0x102340008c00022c0008a0f60003d87a []
private lemma p80 : V 0x3028085125185e := C 0x890f42140002911021c0004510c1a00007e [A p79]
private lemma p81 : V 0x181418085121d99e := C 0x50e200002871 []
private lemma p82 : V 0x7890a041041451c9d := C 0xe820800010070208680001a03f067 []
private lemma p83 : V 0x5040c08085123d91e := C 0x680d01f8340000fc000388680001a033066 [A p82]
private lemma p84 : V 0x714100851289ade := C 0x3f0680d000034067000000028680fc1f800067 []
private lemma p85 : V 0x19121420a0e51e1d := C 0x1f8000740780140000500001434067 []
private lemma p86 : V 0x191214304143dadd := C 0x10a1d01e07e0001f81e0000781fc34067 []
private lemma p87 : V 0x714103051265a9e := C 0xd00003f80010a0001e0680d01f800067 [A p85,A p86]
private lemma p88 : V 0x4850208304141d8df := C 0x3407e0fc1980007e0001a03f0660cc00033866 [A p83,A p84,A p87]
private lemma cut93 : V 0xa08181010a25420 := C 0xe22184300010c1a0000680cc000000000ce1983e87d [A cut91,A p80,A p81,A p88]
private lemma p90 : V 0x3c363c214673a617 := C 0x2280408a11402045008 []
private lemma p91 : V 0x1e1b1e2410428ce499 := C 0x2400000001000045008010020000080380000e00003806c42885 [A p90]
private lemma p92 : V 0x5018404045891e6e15c := C 0x4c0000008f11c0200008e0002380400810a0000b802 [A p91]
private lemma cut97 : V 0x3c48516041040651f9d := C 0x5b0000000004008000000040080380002087e [A p92]
private lemma p94 : V 0x33442c0913d32199 := C 0x8a2704a0001362684c88e12823804008 []
private lemma p95 : V 0x11061030b0a6591e := C 0xf00003c0fe008000170780080007e []
private lemma p96 : V 0x1c0e2c104373df9b := C 0x1509e []
private lemma p97 : V 0x6c8840c0808b0e71f1c := C 0x8009d [A p96]
private lemma p98 : V 0x1c28b02083032279edd := C 0x1b0380000e001ce722000000070da00003891 []
private lemma p99 : V 0x441840c0808b0a1dc1e := C 0x3a00a00002a7f0000004286d0740001d00000a0140007f [A p97,A p98]
private lemma cut112 : V 0x28b0208304064575f := C 0x41f93380003605c0107e0001f8000000de05c488020fc0003f067 [A p94,A p95,A p99]
private lemma p101 : V 0x1806045851251b5e := C 0x20000000e801c00091 []
private lemma p102 : V 0xc2060404585123dc1e := C 0x63000040000106f0000004286f0de000388000fe0080007e [A cut97]
private lemma p103 : V 0x3830c045851295d1e := C 0x1bc0b8000de0003a0000e81bc0b8910041f80007e []
private lemma p104 : V 0xda2122c0873c7239b := C 0x490450002544a08e000238498922100000d817 []
private lemma p105 : V 0xc890a2c2030e5211d := C 0x810001d03a01700005c1e002 []
private lemma p106 : V 0xf070618589326e21c := C 0x200009811425c0008a00025c4b0070001b40003c []
private lemma p107 : V 0x38308185851265d9e := C 0xe0004087f0000000000002e0f01e07f0fe00001002 [A p105,A p106]
private lemma p108 : V 0x2428b0208304061dbdf := C 0xd6000083f0000fc0000b8751220080009100a000010000041f800067 [A p102,A p103,A p104,A p107]
private lemma cut113 : V 0x1840c0808b0a25720 := C 0x5c000910e20080007f004000000000fc19c3e87d [A cut112,A p101,A p108]
private lemma p110 : V 0xf05020830c3471bdd := C 0x10000150a001006c0001b00027c00071 []
private lemma p111 : V 0xd0318181010a79a9e := C 0x38000001b40007f [A p110]
private lemma p112 : V 0x281041820c06697df := C 0xda0e80009f082000388020000001d0410fe0003f802 [A p111]
private lemma p113 : V 0xa0a0420c068991f := C 0x7500001c00002 []
private lemma p114 : V 0xa0a0430c069585f := C 0x6f0e20003880200010800002 []
private lemma p115 : V 0x505020820c0651a9f := C 0xe820800082008000170741040107e []
private lemma p116 : V 0x1840c08085148591e := C 0xe800008000288000170820002087f []
private lemma p117 : V 0x1306180851495a1e := C 0x28c378000001c00386f []
private lemma p118 : V 0x9830c080851479b9e := C 0x1720007c0406c00005c000070827b7f []
private lemma p119 : V 0x98308181010a6999e := C 0x28408070000004080001028c03841 []
private lemma p120 : V 0x5050208304064d8df := C 0x5c1d00002e10401000102208000071040003f802 [A p116,A p117,A p118,A p119]
private lemma cut125 : V 0x18c08181010a29720 := C 0x41f8000001421fc3f867 [A p112,A p113,A p114,A p115,A p120]
private lemma p122 : V 0x1094060459836c63da := C 0x112000040000102240500010a0003a042 []
private lemma p123 : V 0x15210e0459b8ed67d8 := C 0x14000490080002482280008a0280008a0100002288a000228050a2 []
private lemma p124 : V 0xa070604598266e25c := C 0xa218000001440000000a000028510a40e800048802 [A p122,A p123]
private lemma p125 : V 0x7830c04598266df1c := C 0xb80012200038800000214000a20e021403802 []
private lemma p126 : V 0x7830c045853085d9c := C 0x388000002340400011a0200b89110c0004307f []
private lemma p127 : V 0x9980a2c086063dd5d := C 0x401c0000003a0071220003f802 [A p125,A p126]
private lemma p128 : V 0x3181808b0a616a0 := C 0x7e00001443002064000010320000c8000860041f80007e0fa0003e831 [A p124,A p127]
private lemma p129 : V 0x240a2c104064d89f := C 0x40802 []
private lemma p130 : V 0x3181010b0a916e0 := C 0x5c0107e0002140386f0000080007e [A p129]
private lemma p131 : V 0x385161820c0665c5f := C 0x3e8000fc19c000320fc0003f0000fc19c3e801 []
private lemma cut136 : V 0x28b0208304180d5e1 := C 0xce0003e87d0000003e8000fc19c0083140000400039 [A cut113,A p128,A p130,A cut125,A p131]
private lemma p133 : V 0xf0214c1328b9eda := C 0x2204381f0000005381f14c0004408703e000000a703e29804086 []
private lemma p134 : V 0x6a3cc133736258 := C 0x11607c450001400004581f114020000080380000e07b []
private lemma p135 : V 0x1a1e04c13286e05a := C 0x7c00000000114040080002303d0000f62243d085 [A p134]
private lemma p136 : V 0x133014086143da5d := C 0xe81a0000320fc0004300010c1a00007f0d00003407e [A p133,A p135]
private lemma cut141 : V 0x71418085304da1e := C 0x1a0190320000000007400a1a0340000d00c83f066 [A p136]
private lemma p138 : V 0x70a1820c146595f := C 0x7d0001f8338660000001907e0fc1980007e0ce1983e801 []
private lemma p139 : V 0x50c08181010a1d7a0 := C 0x19c330000fa1f4000000fa000338660020c400001 [A p138]
private lemma p140 : V 0x5020830418292e1 := C 0x1f8000680fc1983307d0001f418839 [A cut93,A cut141,A p139]
private lemma p141 : V 0x481010b0a253e0 := C 0x1508041b8000fc0003787e0fc19d1b837 []
private lemma p142 : V 0x1414104484d59f := C 0x1a0340680001a000000000208190320000c81907e []
private lemma p143 : V 0xa0a0820c481d89f := C 0x28000002080287e []
private lemma p144 : V 0xa2c10418912a1 := C 0x400000040680001a0330000001a03f07e0cc0001907e0020c41b837 [A p141,A p142,A p143]
private lemma cut149 : V 0xc081810116151a2 := C 0x106e14c0003906e0dc000a5 [A p140,A p144,A cut136]
private lemma p146 : V 0x6e103020214ea2 := C 0xab0000041b85a0000040007e0fc0dc1b85a []
private lemma p147 : V 0x200410608dcd63 := C 0x1b8aa0000dc2d0a9 [A p146]
private lemma p148 : V 0x2c8010904da3 := C 0x210000040000b8020fc0dc0003715a000560a9 []
private lemma p149 : V 0x45280c80f347a09b := C 0x4000010020040000f22c43a00000e2c0010ae []
private lemma p150 : V 0x190021821f143d95f := C 0x34017160000580ae0000085706700019c57800000000010ae0d01a033866 [A p149]
private lemma p151 : V 0x1f0818090160d322 := C 0x3700019c578000002c0010ae0d01a0578660cc0003e8ad [A p150]
private lemma p152 : V 0xa2c4008606616df := C 0x1c44300002e1b80b80000e1a93887100400001066 []
private lemma p153 : V 0xb0b2004106080d4e1 := C 0x1a0338660fa1f4000000ce8040000206e0001b837 [A p152,A cut73]
private lemma p154 : V 0x40c0809016590a2 := C 0xce1990080000a2180006606e000528000000dc1b8ad [A p153]
private lemma cut159 : V 0x818101202cd24 := C 0x1640000003715a2b4000a9 [A p147,A p148,A p151,A p154,A cut149]
private lemma p156 : V 0x72c7c2268671c1d := C 0x362f40001b41df0000002f80b80002e0005e8bc0002f00b86a []
private lemma p157 : V 0x4a60820f85061dcde := C 0x18000040807000000050bc00e300600bf []
private lemma p158 : V 0x30a7c4044c2581f := C 0x1f8000020fc0006000010201c5f867 [A p157]
private lemma p159 : V 0x3a60820f85064dd5e := C 0xc80001717e304010320000c83f0000641f80007e []
private lemma p160 : V 0xa7c40418992a1 := C 0x320000080000000e2fc010320fc004000670028b370000dc2984e [A p158,A p159]
private lemma cut165 : V 0x820301207cda4 := C 0x5a000000028000ce2ec5d0001741685c8b8 [A p156,A p160]
private lemma p162 : V 0x468e10e0b25 := C 0x5a0b20002d0000b41642c057 []
private lemma p163 : V 0x804012f08d64 := C 0x2785d0000081b8000020dc2ea5a []
private lemma p164 : V 0x2e0410d1080ca5 := C 0x2f8000020e00005e0020dc1b857 [A p163,A cut56]
private lemma p165 : V 0x1038682025cae6 := C 0x2c85600015c0005c0b41602d856 [A p162,A p164,A cut49]
private lemma cut166 : V 0xd810d0c387e9 := C 0x5b8001882dc618c3000000000c21722e4000a91702dc000b716c0005a8b4 [A p165,A cut159,A cut165]
private lemma cut167 : Fact (42,71,268435456,[13,19,43,61,71]) := C 0x2d45a0b3 [A cut166]
private lemma cut168 : Fact (38,257,35184372088832,[61,103,127,151,191,257]) := C 0 []
private lemma cut169 : Fact (38,383,2251799813685248,[43,61,103,127,151,191,383]) := C 0 []
private lemma cut170 : Fact (39,191,4398046511104,[43,61,103,113,127,191]) := C 0 []

theorem closed_42_71_0_268435456_13_19_43_61_71 : MathFleet.W114.Derives 42 71 0 268435456 {13,19,43,61,71} := by
  have hs : Valid 42 71 268435456 [13,19,43,61,71] := cut167.proof
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_38_257_0_35184372088832_61_103_127_151_191_257 : MathFleet.W114.Derives 38 257 0 35184372088832 {61,103,127,151,191,257} := by
  have hs : Valid 38 257 35184372088832 [61,103,127,151,191,257] := cut168.proof
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_38_383_0_2251799813685248_43_61_103_127_151_191_383 : MathFleet.W114.Derives 38 383 0 2251799813685248 {43,61,103,127,151,191,383} := by
  have hs : Valid 38 383 2251799813685248 [43,61,103,127,151,191,383] := cut169.proof
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_39_191_0_4398046511104_43_61_103_113_127_191 : MathFleet.W114.Derives 39 191 0 4398046511104 {43,61,103,113,127,191} := by
  have hs : Valid 39 191 4398046511104 [43,61,103,113,127,191] := cut170.proof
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
private theorem v0 : Fits 38 s0 := by
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  change Derives 38 257 0 35184372088832 ([61,103,127,151,191,257] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_38_257_0_35184372088832_61_103_127_151_191_257

private theorem v1 : Fits 38 s1 := by
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  change Derives 38 383 0 2251799813685248 ([43,61,103,127,151,191,383] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_38_383_0_2251799813685248_43_61_103_127_151_191_383

set_option maxRecDepth 32768 in
private theorem v2 : Fits 39 s2 :=
  finish s2 ⟨384,82834,13,1073741824,2799711,[390310,4418691,2612511,25926,444614,25926]⟩ [s0,s1] (by decide +kernel) (.cons v0 (.cons v1 .nil))

private theorem v3 : Fits 39 s3 := by
  have heq : ([43,61,103,113,127,191] : List ℕ).toFinset = ({43,61,103,113,127,191} : Finset ℕ) := by decide
  change Derives 39 191 0 4398046511104 ([43,61,103,113,127,191] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_39_191_0_4398046511104_43_61_103_113_127_191

set_option maxRecDepth 32768 in
private theorem v4 : Fits 39 s4 :=
  finish s4 ⟨258,65483,13,1073741824,5621685,[4418691,2612511,32796,444614,522503]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v5 : Fits 39 s5 :=
  finish s5 ⟨384,68538,13,1073741824,2794303,[390310,4418691,2612511,31334,444614,1403585]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v6 : Fits 40 s6 :=
  finish s6 ⟨192,58439,13,1073741824,7998298,[390310,4418691,2612511,74241,36749]⟩ [s3] (by decide +kernel) (.cons v3 .nil)

set_option maxRecDepth 32768 in
private theorem v7 : Fits 40 s7 :=
  finish s7 ⟨152,1216,13,16777216,27617,[33894,27617,118988,40821,27617,27617]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v8 : Fits 40 s8 :=
  finish s8 ⟨384,58495,13,536870912,847313,[195155,2209346,1306256,565506,222307]⟩ [s2,s4,s5] (by decide +kernel) (.cons v2 (.cons v4 (.cons v5 .nil)))

set_option maxRecDepth 32768 in
private theorem v9 : Fits 40 s9 :=
  finish s9 ⟨192,46847,13,536870912,3878224,[646055,316080,2209346,22921,222307,22921]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v10 : Fits 40 s10 :=
  finish s10 ⟨192,44626,13,536870912,3999149,[195155,2209346,1306256,222307,24062]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v11 : Fits 40 s11 :=
  finish s11 ⟨192,54296,13,536870912,3999149,[1771852,195155,2209346,1306256,19777,19777]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v12 : Fits 41 s12 :=
  finish s12 ⟨128,33355,13,536870912,5651273,[195155,2209346,1306256,37121]⟩ [s6] (by decide +kernel) (.cons v6 .nil)

set_option maxRecDepth 32768 in
private theorem v13 : Fits 41 s13 :=
  finish s13 ⟨152,608,13,16777216,55280,[55371,55280,55280,118988,55280,55280]⟩ [s7] (by decide +kernel) (.cons v7 .nil)

set_option maxRecDepth 32768 in
private theorem v14 : Fits 41 s14 :=
  finish s14 ⟨128,36129,13,536870912,5651273,[766980,195155,2209346,37121,29721]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v15 : Fits 41 s15 :=
  finish s15 ⟨192,42721,13,536870912,2979219,[1771852,1215085,2209346,1306256,25135]⟩ [s8,s11] (by decide +kernel) (.cons v8 (.cons v11 .nil))

set_option maxRecDepth 32768 in
private theorem v16 : Fits 41 s16 :=
  finish s16 ⟨152,1216,13,16777216,176603,[33894,27617,40821,27617,27617]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v17 : Fits 41 s17 :=
  finish s17 ⟨192,37992,13,536870912,2817629,[646055,1376675,2209346,28264,222307]⟩ [s9] (by decide +kernel) (.cons v9 .nil)

set_option maxRecDepth 32768 in
private theorem v18 : Fits 41 s18 :=
  finish s18 ⟨192,35582,13,536870912,2810843,[1383461,2209346,1306256,222307]⟩ [s10] (by decide +kernel) (.cons v10 .nil)

private theorem v19 : Fits 42 s19 := by
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  change Derives 42 71 0 268435456 ([13,19,43,61,71] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.ZeroThree.Branch61Compact.closed_42_71_0_268435456_13_19_43_61_71

set_option maxRecDepth 32768 in
private theorem v20 : Fits 42 s20 :=
  finish s20 ⟨128,512,13,16777216,65665,[223697,65665,65665,118988,65665]⟩ [s13] (by decide +kernel) (.cons v13 .nil)

set_option maxRecDepth 32768 in
private theorem v21 : Fits 42 s21 :=
  finish s21 ⟨152,28359,13,536870912,5651273,[1771852,195155,2209346,1306256]⟩ [s12,s15,s18] (by decide +kernel) (.cons v12 (.cons v15 (.cons v18 .nil)))

set_option maxRecDepth 32768 in
private theorem v22 : Fits 42 s22 :=
  finish s22 ⟨114,1824,7,16777216,176603,[33894,18407,40821,18407]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v23 : Fits 42 s23 :=
  finish s23 ⟨128,23690,13,268435456,2825637,[383490,97578,1104673,22664]⟩ [s14] (by decide +kernel) (.cons v14 .nil)

set_option maxRecDepth 32768 in
private theorem v24 : Fits 42 s24 :=
  finish s24 ⟨128,1024,13,16777216,32801,[32801,223697,33894,32801,118988,32801]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v25 : Fits 42 s25 :=
  finish s25 ⟨152,608,13,16777216,176603,[55371,55280,55280,55280,55280]⟩ [s16] (by decide +kernel) (.cons v16 .nil)

set_option maxRecDepth 32768 in
private theorem v26 : Fits 42 s26 :=
  finish s26 ⟨152,30701,13,268435456,2825637,[383490,885926,97578,1104673,17488]⟩ [s17] (by decide +kernel) (.cons v17 .nil)

set_option maxRecDepth 32768 in
private theorem v28 : Fits 43 s28 :=
  finish s28 ⟨128,21904,13,268435456,2825637,[383490,3579140,97578,1104673]⟩ [s19,s21,s23,s26] (by decide +kernel) (.cons v19 (.cons v21 (.cons v23 (.cons v26 .nil))))

set_option maxRecDepth 32768 in
private theorem v29 : Fits 43 s29 :=
  finish s29 ⟨128,512,13,16777216,65665,[65665,223697,65665,65665,118988]⟩ [s20,s24] (by decide +kernel) (.cons v20 (.cons v24 .nil))

set_option maxRecDepth 32768 in
private theorem v30 : Fits 43 s30 :=
  finish s30 ⟨128,512,13,16777216,176603,[223697,65665,65665,65665]⟩ [s22,s25] (by decide +kernel) (.cons v22 (.cons v25 .nil))

set_option maxRecDepth 32768 in
private theorem v31 : Fits 43 s31 :=
  finish s31 ⟨114,912,7,16777216,176603,[36833,36833,36833,36833]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v32 : Fits 43 s32 :=
  finish s32 ⟨128,1024,13,16777216,176603,[32801,223697,33894,32801,32801]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v33 (proof47 : Fits 43 s27) : Fits 44 s33 :=
  finish s33 ⟨128,512,13,16777216,176603,[65665,223697,65665,65665]⟩ [s27,s28,s29,s30,s31,s32] (by decide +kernel) (.cons proof47 (.cons v28 (.cons v29 (.cons v30 (.cons v31 (.cons v32 .nil))))))

theorem finish43 (h : Derives 43 47 1 268435456 {13,19,31,43,47}) : Derives 44 43 2 16777216 {13,19,31,43} := by
  have a : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide
  have b : ([13,19,31,43] : List ℕ).toFinset = ({13,19,31,43} : Finset ℕ) := by decide
  have hh : Fits 43 s27 := by
    change Derives 43 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset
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

/- Advance all supported prime candidates in increasing order. Each candidate
below an accepted cutoff is visited once. -/
private def nextCutoffs (H : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, _ => []
  | fuel+1, count, base, pending, reverse =>
    let (front,back) := if pending.isEmpty then (reverse.reverse,[]) else (pending,reverse)
    let pick := match base, front with
      | [], [] => none
      | q::qs, [] => some (q,qs,[])
      | [], q::qs => some (q,[],qs)
      | q::qs, r::rs => if q ≤ r then some (q,qs,front) else some (r,base,rs)
    match pick with
    | none => []
    | some (q,bs,fs) =>
      let next := 2*q+1
      let append := if next ≤ H then next::back else back
      if eligible q then
        (q+1) :: (if count ≤ 1 then [] else nextCutoffs H fuel (count-1) bs fs append)
      else nextCutoffs H fuel count bs fs append

private def trialCutoffs (b H : ℕ) (xs : List ℕ) : List ℕ :=
  let groups := initial b H xs 1 []
  (b+1) :: nextCutoffs H (128*(groups.length+1)) 12 (MathFleet.W406.ProofSort.sort Nat.ble groups) [] []

end MathFleet.W114.Stream47

/- Decode sparse integer price data for the 43 to 47 certificate. -/
namespace MathFleet.W114.Stream47

open MathFleet.W114.ZeroThree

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
  sparse : Bytes
  sparseBytes : ℕ

structure Position where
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
    (⟨mode, op/4, v⟩, ⟨k,p.index+1,next⟩)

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

private abbrev word := Bytes.word
private abbrev branch := Bytes.branch

/- Recorded cutoff ranks for the positive rows, explicit price vectors and the
exceptional zero rows. Every resulting price and edge passes the same checker. -/
private def ranks : Bytes :=
  (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (word 0xfe5489496815849342194418e022004700) (word 0x3341cc832a)) (word 0x4e646bd382)) (branch (word 0xfec4f517747cd0a74e6c1468813) (word 0x1095120c18111f46551514c21))) (branch (branch (word 0x13f81fc07e88f407c41f013bc3ee1f985e50f88ae11b6c1da175c3d607381c613145c317004be0ef46ba0ee4391163848d061c18419f867d15e847805bc4661590663198075f25687590d607470d18b10) (word 0x4d9271818d516d15a3564451)) (branch (word 0) (word 0x43894d6)))) (branch (branch (branch (word 0x7c85f007b85eb0f9c8e51f907e10f6dcd0333c1ce07347c8231c9c62240c3d3410b03) (word 0x4e0511)) (branch (word 0x13c4184) (word 0x5d60750508))) (branch (branch (word 0x5c61910126) (word 0x13fdbe8239c678)) (branch (word 0x1b794a84a9c518) (word 0x3d7))))) (branch (branch (branch (branch (branch (word 0x3728c14) (word 0x50453f)) (word 0)) (branch (word 0x6b1) (word 0))) (branch (branch (word 0x1efc9ba1ae5035) (word 0)) (branch (word 0x1c8) (word 0x12c7)))) (branch (branch (branch (word 0x4e9478c596) (word 0)) (branch (word 0x40f871f) (word 0))) (branch (branch (word 0x47d9769) (word 0x5b4c558615d256)) (branch (word 0) (word 0x460107)))))) (branch (branch (branch (branch (branch (branch (word 0x1a892e206660d544180454112) (word 0)) (word 0)) (branch (word 0x1346) (word 0x7e86a25a54b9415fc57e118502d))) (branch (branch (word 0x26d09b306c89a912a03a5126438e21fcb65352454420e883920e013704d843514b452910a03270c8461e0460117105831518484111434800) (word 0)) (branch (word 0) (word 0x3eb)))) (branch (branch (branch (word 0x86e50b8) (word 0x841)) (branch (word 0xf3d386) (word 0x18c0cec100))) (branch (branch (word 0x5e40f8c1e2174c1d13ef8ebd06f0bb732d8cb52ad08b329f097b2d7831a) (word 0x11f1)) (branch (word 0) (word 0xce4106))))) (branch (branch (branch (branch (branch (word 0x42fc1b20e988a205a835e) (word 0x11c22e8068d25cd017)) (word 0x9cc)) (branch (word 0x3e60f0c5c241e101b) (word 0))) (branch (branch (word 0x63d38a) (word 0x493162d36f)) (branch (word 0xca3166c598) (word 0)))) (branch (branch (branch (word 0x8d707584c207009b516d03b316c84af0eb87ad22b06ab06985a30648491064018f0e3858d05a47632188f5d3150148050444034fc13e14ec33a40a5428049460e343140b30284081018404040c1020c04100) (word 0)) (branch (word 0x47d45c5) (word 0x13bd))) (branch (branch (word 0x135c6d20ef4cb932d43b141b8e6d2db072b) (word 0x150)) (branch (word 0) (word 0x8c422d91984d60424))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x163d44ec706) (word 0xd64158)) (word 0x2cfcb3e)) (branch (word 0x3b6) (word 0x107a))) (branch (branch (word 0x4ac117) (word 0x594195c726)) (branch (word 0x1ba41e812c842b) (word 0)))) (branch (branch (branch (word 0x1f901df13785da067469c4a48d8d4631028) (word 0)) (branch (word 0x1f933a48e80f9cae61e10136) (word 0x2e0086e21b412a))) (branch (branch (word 0x237c37c256914e453504c4d2c449) (word 0)) (branch (word 0) (word 0x5d1))))) (branch (branch (branch (branch (branch (word 0x436) (word 0x51b)) (word 0)) (branch (word 0x195c118) (word 0))) (branch (branch (word 0xdd64b5548c4a2c18a1a1c18319fc77c04b042b109c124188031f206c11a0454112044440d0c14704) (word 0)) (branch (word 0) (word 0x5d8b68)))) (branch (branch (branch (word 0x13b45db17681d7) (word 0x3f01bac3c646504891945b28)) (branch (word 0x2b691a0) (word 0))) (branch (branch (word 0x7e50c52f10140) (word 0x7ea)) (word 0))))) (branch (branch (branch (branch (branch (branch (word 0x1a3) (word 0x1260384160c47c157c72b)) (word 0x10ae40e9103)) (branch (word 0x580d3f) (word 0x49ad01b))) (branch (branch (word 0x10f243a84aa169878b120848105f0579056c5580d4c64318a8329) (word 0x8dd49f137b)) (branch (word 0x3e2) (word 0)))) (branch (branch (branch (word 0x13c) (word 0x4d0725)) (branch (word 0x834247010f) (word 0x1ff0514435))) (branch (branch (word 0x70c1c212f85bc1aec5ba2248116) (word 0x117c)) (branch (word 0x1129) (word 0x1312))))) (branch (branch (branch (branch (branch (word 0x8fb17c86f133b89ed1bb01de2734bcc0f2cc973a4419011cc17215c484220d412e18a4428) (word 0)) (word 0x8f5)) (branch (word 0x7ac85f) (word 0x187f))) (branch (branch (word 0x3185020804) (word 0x12de5f74db3a2b9bad4e59244)) (branch (word 0x30a9229) (word 0)))) (branch (branch (branch (word 0x17f45f713d81f517c03ef17b85e5074c4d113403cf07384cd13304cb13281c907203c717184c513081be16f06af16b85ad06a81a712985a21a7c894124878e1e30a88461c78616145840e0c182120447f05f847d15e437815dc5762490723047811d047031b14685191060417) (word 0)) (branch (word 0x1a10829) (word 0x1b90160))) (branch (branch (word 0x6ef143450a) (word 0x14c1)) (branch (word 0) (word 0x548c81e)))))))) (branch (branch (branch (branch (branch (branch (branch (branch (word 0) (word 0x124048831f046c11a0458606)) (word 0x1a54315)) (branch (word 0x59894240ac423) (word 0x1170129446d319))) (branch (branch (word 0x2b60ace07341c8131c4c617044be12f44ba06e41b506d04b30ec86ab1aa85a912681991250193064868d16306881a1c1861a0447e19f487c1dec7751dd067305c456e15984631d5865525507533c492095420403) (word 0x25c835a)) (branch (word 0x109f) (word 0x1ff538c)))) (branch (branch (branch (word 0x4f007ac4ea0f7c3d61b546d4074c1c8131c1c307081c10f005bf1ad88ad32545941a2877c058015f057845d0d70455054c74f153844a251444221046401cf8c3820dcd2c28ac10a) (word 0x7c7)) (branch (word 0x698377) (word 0x5ee))) (branch (branch (word 0) (word 0x650)) (branch (word 0x470203c10e) (word 0x17d))))) (branch (branch (branch (branch (branch (word 0x1fd) (word 0x6e0166493c04c0628049830d)) (word 0x10ec07a04dc07043bb)) (branch (word 0x2eac13a) (word 0xfc488d))) (branch (branch (word 0x69039b059c360291810b) (word 0)) (branch (word 0x1236) (word 0xfa4bb80a3097a2999365)))) (branch (branch (branch (word 0) (word 0x7b0e40)) (branch (word 0x10cc) (word 0x2a6817705d1823))) (branch (branch (word 0x10d) (word 0x6f21580452)) (branch (word 0x57d4cf4438017f) (word 0)))))) (branch (branch (branch (branch (branch (branch (word 0x6f3) (word 0x464062f)) (word 0x43a90e9)) (branch (word 0xfc049c) (word 0x3c256a551d))) (branch (branch (word 0xffc4fd13f04fb13e44f807dc1f213c45ee1bac6ea17a4ee31f885e10f804de13744dc13684d907604d42f4c6d217443d0273c8ce) (word 0x4534533)) (branch (word 0x7fc6fc13e84f913e01f713d81f317c03ef17b85e0176c3da1f3c1ce172c3ca131c4c206f81a4068c1a20e845a02e7059b0e647971a5868e163438c1a2ca8a06244860e1447b0de857705d417419cc66a0da4462157815c19205470d0c73b14e8339103c501) (word 0)))) (branch (branch (branch (word 0xe68a6f) (word 0)) (branch (word 0x7606b51ebc5410c9cd20) (word 0x4d2890c))) (branch (branch (word 0x5ff07f87fa17e03f70f288c9069c1a4168869a1e603970e38788120486c11945632d7485c1d3434c20f813914d833504d0732044811114341091810703) (word 0x5e0463c521)) (branch (word 0xf104ac) (word 0x14fe))))) (branch (branch (branch (branch (branch (word 0) (word 0x730)) (word 0xcaa)) (branch (word 0x4bcd0f2063d169) (word 0x1eed1a1114812d10691094811503))) (branch (branch (word 0x2b586d5) (word 0x1d03)) (word 0))) (branch (branch (branch (word 0x705) (word 0)) (branch (word 0x2e01032) (word 0))) (branch (branch (word 0x7f41fcc1a81e884a0067849c1a60595164456a19a49662194764198c53114b0125108c322) (word 0xeb519e415811a)) (branch (word 0) (word 0x1f8c7b4257c450))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x1260354) (word 0x20d)) (word 0x595)) (branch (word 0x1b1c5bf1a80a58) (word 0x23685cd))) (branch (branch (word 0x32d4d6d05b046b05a816905a0467159856505904630588461117c55c156c55a1564358055c15605544530d484500d3c64e1934831) (word 0x1f71a0c1720db034c)) (branch (word 0x2704cac2574804) (word 0x1cb246952a4)))) (branch (branch (branch (word 0x1ff07f06fb07e84f913e01f613d41f413cc3ec1b9c5e61b946e4078c4e21f6c5da16dc1b506d03b306b87a8168c6a2068449d0e5ca90063c98e2e3498a2224588121017e05f457c05d447405cc66d0dac16a2598765198876129688561d54154054c352114034f0d0413c14e863910dc52c18a8829) (word 0x1b34aac351)) (branch (word 0x4fc08cc332cb99) (word 0x16a855e15141211074513))) (branch (branch (word 0x1539) (word 0)) (word 0)))) (branch (branch (branch (branch (branch (word 0x1c616892a14e81252) (word 0x45e)) (word 0x15b)) (branch (word 0xb4d044810d) (word 0x798869))) (branch (branch (word 0x5e713984e413843e0177c5da07646cf0f381cd13301ca13245c30ef47b916e06b41acc5b212c43b00ebc6ae06b41ac0eac3aa0d0414004fc33e14dc5360cd47345485e20407c11e107430f1c3810d102c102) (word 0x195044830fc51e)) (branch (word 0x22e81a1128079a) (word 0)))) (branch (branch (branch (word 0x2fb03d9) (word 0x425c905)) (branch (word 0x452) (word 0x1dc1e24186))) (branch (branch (word 0xdb126c0b924101034) (word 0x750)) (branch (word 0x117e) (word 0x3fcd1ce)))))) (branch (branch (branch (branch (branch (branch (word 0x1364654) (word 0x14e83398128)) (word 0x52e41a2)) (branch (word 0x4c3) (word 0x46a1679))) (branch (branch (word 0x6bd0ee0aac129c1a4128c89316484902dc8963) (word 0x2b8065e0568a0b)) (branch (word 0x1c517085b70ed88a90d44350) (word 0x11f9)))) (branch (branch (branch (word 0) (word 0x10c3)) (word 0)) (branch (branch (word 0x6f707d84f417c81f107c04ef13b44ec0fac3ea1b9c3e617945e40598656055064b152814618e01371cb432c) (word 0)) (branch (word 0xce100d) (word 0))))) (branch (branch (branch (branch (branch (word 0) (word 0x1089)) (word 0x7f71f988c61ec887c)) (branch (word 0x1ff1b1469e0548121) (word 0x262))) (branch (branch (word 0x2bbcbd907604d60f544d20f444b206c48aa0ea46a3068459f18a07121444310) (word 0)) (branch (word 0x59c0895100) (word 0x163)))) (branch (branch (branch (word 0x1bfc7e4) (word 0)) (branch (word 0x1cd42b017f) (word 0x12e306b8137))) (branch (branch (word 0x47087a15671e6f4579a5d155c55211208400cf813c18d83312898325048c61f) (word 0x4bc22a8b6d)) (branch (word 0xb3e10f053318bc42904905221084316102c506) (word 0x3dd))))))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (word 0x1e8) (word 0)) (word 0)) (branch (word 0x1b616a07524829109) (word 0x4a6))) (branch (branch (word 0) (word 0x6b80e08f800528446)) (branch (word 0x6e81274b6e) (word 0xf61064)))) (branch (branch (branch (word 0x8f119ec3651590a0d) (word 0)) (branch (word 0x38f) (word 0x15d6))) (branch (branch (word 0x23013a5) (word 0x6887590d6013e)) (branch (word 0x13241440cdc3241808401) (word 0x17ac3dd))))) (branch (branch (branch (branch (branch (word 0x10cf) (word 0xd88108)) (word 0x4b9)) (branch (word 0x4228825) (word 0x9fd43603cc))) (branch (branch (word 0x61c56c) (word 0x187)) (word 0))) (branch (branch (branch (word 0) (word 0x5fe4a90195222d78a062418825dd67645cc433)) (branch (word 0x171816d0d9c766) (word 0x362))) (branch (branch (word 0x170d20d) (word 0x10b5)) (word 0))))) (branch (branch (branch (branch (branch (branch (word 0) (word 0x1091)) (word 0x1fe57830d20b35)) (branch (word 0x13ba0631062) (word 0))) (branch (branch (word 0x7c84f11b9cfa92aa0a9b1e68195164898c2e24888221c1861214183060077f15e465b194c4520d4444f153044a152014018f452a48a4f281c9c526047c41e1074519) (word 0x577)) (branch (word 0) (word 0x80c)))) (branch (branch (branch (word 0x1aec5af) (word 0x17b)) (branch (word 0x723) (word 0x106d))) (branch (branch (word 0x2ea81a916944a4066449616445901d9095f) (word 0)) (branch (word 0xb11) (word 0x11dd635847c))))) (branch (branch (branch (branch (branch (word 0x703) (word 0x3db)) (word 0x375)) (branch (word 0x8a53cbd72e) (word 0x10a4))) (branch (branch (word 0x2bfd2bd96f01bb12d44b41ecc5ac7eacfaa384cd12) (word 0x12a017a053cd4a4124916)) (branch (word 0x1f9c4df07741be) (word 0x7ec)))) (branch (branch (branch (word 0x1e613941e4078c4e20f845e0077c4de07743dc0f001bd12f04bb) (word 0x274)) (branch (word 0) (word 0x10fa))) (branch (branch (word 0x7c44f01fb49eb27a84e6078c4d313489c426f47a231f887405a07560544450053873d04f043a0ce4109040c402) (word 0x7bc3310c5830c)) (branch (word 0xfb4) (word 0x1425))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x1c8131c3b60e8977f29f9c552d4c7361cbcb19285c103) (word 0x661)) (word 0x10fe22ed3aa0c88c0f)) (branch (word 0x1e019c814f19006344458115) (word 0x11f344bd52e))) (branch (branch (word 0x4ff17e86f613d01ee13b44ec17a07dc1f6c1d0133c1ce07344cc131c7c117006bf16f83bd22d01b212c44b01aacaaa26947a4128859c1668599063c58b1e18a801df487c15cc47111c0463058846115647581d5c654214c752113014b1128546150c34228f8a3d20f083b04e853710d833514d013310c813110c032f04b842c14a03271094620147c31e107031b1c684180458612144450d04281090c20802) (word 0x1a82220148)) (branch (word 0xbc7) (word 0x13b)))) (branch (branch (branch (word 0x7d41f117b46e8138c4e017245c806b88951a4098f31a0166158495a2964a143c04100) (word 0x6d2)) (branch (word 0x12ac188061c185060c78005ec17919c816d218c33d) (word 0x1cc0628489))) (branch (branch (word 0) (word 0x6d64244182)) (word 0)))) (branch (branch (branch (branch (branch (word 0x1f3) (word 0x4d4d10a)) (word 0x2618a3c)) (branch (word 0x5b4066c395162417f193c648) (word 0))) (branch (branch (word 0x25b096b0584c60397c141110063904dc63218b06180454d10203ca04240c100) (word 0x2384b9b364d029)) (branch (word 0x53614c460a) (word 0x10c412a)))) (branch (branch (branch (word 0x1ed81a11a7819b12681961a505860594464158415c0d6c8592150e532148b51854164f10f010e) (word 0x558)) (branch (word 0x4e3417111c016f19b454c) (word 0x1a4c5924591027))) (branch (branch (word 0xee911e44780dacd515d4174f4d3904d) (word 0)) (branch (word 0x13c8) (word 0x1fe)))))) (branch (branch (branch (branch (branch (branch (word 0) (word 0x7f681d91ae52b066bc17e21e48704860510)) (word 0x238d806)) (branch (word 0x10d0301) (word 0x460927c35ec1650501631))) (branch (branch (word 0x18f816c45b00698785) (word 0x1d7071105b)) (branch (word 0xed439c0c49002) (word 0x1af814c)))) (branch (branch (branch (word 0xed732d854a) (word 0x5191163)) (branch (word 0) (word 0x4fb450c626))) (branch (branch (word 0xff85fd17e86f91fe12ee1fb49e40f8cb9f2a0848005e85770dd885a2160454114c5501d34d4c392c74a24bc92e04b45141448111182c109) (word 0x1bc194064f)) (branch (word 0x69013f) (word 0x5b410b480b1420106))))) (branch (branch (branch (branch (branch (word 0x7260194123418c12247881218882060417f0df817d1ddcf7691c567011b846c0dac14c15246320c58112143c50e) (word 0x1269)) (word 0)) (word 0)) (branch (branch (word 0x12f5) (word 0xf3c3b90dfcd4b252453a)) (branch (word 0x6b9) (word 0x1fbd0bf069d07a)))) (branch (branch (branch (word 0x19019c4759) (word 0x5e12a5c16a)) (branch (word 0x5c20690168) (word 0x343))) (word 0)))))) (branch (branch (branch (branch (branch (branch (branch (branch (word 0x7a3) (word 0x128)) (word 0x1f2041c505040c402)) (branch (word 0x13e5350c705) (word 0x1220130))) (branch (branch (word 0x105f5d7415b05641581950150113c44204e443404cc13210c443010bc42e0cb412c10ac42a10a0127109441c14643150c24a071c0c702) (word 0x5bd142f)) (branch (word 0x37c) (word 0x23c84b11a24406)))) (branch (branch (branch (word 0x67a21e036c24e0a12) (word 0)) (branch (word 0x2a8847f) (word 0x984))) (branch (branch (word 0x1388) (word 0)) (branch (word 0x52b) (word 0))))) (branch (branch (branch (branch (branch (word 0x60f) (word 0x5d596b)) (word 0)) (branch (word 0x4f8) (word 0))) (branch (branch (word 0) (word 0x1d30ee8598)) (branch (word 0x1e6d296) (word 0x172c1c306fc4bd06f05950651005)))) (branch (branch (branch (word 0x4e9) (word 0xa3a)) (branch (word 0x10d462e189c326107c717) (word 0x45e8876))) (branch (branch (word 0x1bd017a2125005) (word 0x1eb05f10390871418)) (branch (word 0) (word 0x1cf4d20847)))))) (branch (branch (branch (branch (branch (branch (word 0x7941e3) (word 0)) (word 0x396047011a)) (branch (word 0x404de125c44c10) (word 0x17d41ee))) (branch (branch (word 0x23b48e707981e51b88198065c4960e5418215ec16305884610d8015f057815d157035b0d6815905604570d58155115015305487460d14544150c3420d041021004100) (word 0x2b481ad1680772)) (branch (word 0x8ec1f941da06f44b81ed81b222c03af12b44ac12ac4a2067819b06684991e60197064c792124418f1e3418a061c584060448005f817811dc6720594464058c4621184358313c14e05301450d0c14014f843d04f053a10e05360cd453404c042f0cb810f103810d04306070c18505) (word 0x9d3)))) (branch (branch (branch (word 0) (word 0x7d84e60f8c3c1)) (branch (word 0x5ffc3fc1fe43f507d07f20fc41d6074c3d107381cd13303cb07281c90f203c712e84b912dc4b60ed43ae2a841a0126c5980648590063c48e163038b062848916184850e1038305c856f05b416c15a4664158c35728f093b) (word 0x187))) (branch (word 0) (branch (word 0x438) (word 0x3a6))))) (branch (branch (branch (branch (branch (word 0xa9884d) (word 0)) (word 0x10d94f3c33d)) (branch (word 0x4fe8b3e) (word 0))) (branch (branch (word 0x5ff07f84fc0fec4f717c81f01ba41e213803df17789db1f686d91b605d70f248a012745980658495164458c062c7820df497419cc76d19b015305484510d4014f053834d053014b1d0c3420d04640345c4161c54c11) (word 0)) (branch (word 0) (word 0x801)))) (branch (branch (branch (word 0x7a91aa01a2) (word 0)) (branch (word 0x19ef43b83cf12d54864214755) (word 0x138c4e2465058c))) (branch (branch (word 0x7fc8f91be06f71bd8aaf1258594164cc8c362011704584130c3860d) (word 0)) (word 0)))))) (branch (branch (branch (branch (branch (branch (branch (word 0x909) (word 0x3d3)) (word 0)) (branch (word 0x184) (word 0x1bb0ddcb0d))) (branch (branch (word 0x4fe13e43f60fc05eb236c9d62f24cc82700abf1ef83b91edc1b612d41b012bc3ad06b01aa0ea41a8129c79c0e6c39a12604971e2058719f017b11e81762d9c9640d8c44e05348470518544290c3422d0484004c012f04b432c18ac11d185c5161848b11244060f1030505) (word 0x452)) (branch (word 0) (word 0x852)))) (branch (branch (branch (word 0x4e307608c92e9099a266104d111453e) (word 0)) (branch (word 0x51883f047411a045c312202c109101c306) (word 0x4fb))) (branch (branch (word 0x57205c046f0598165118c5600d7c55e1d3c84818d412d14986191460113042c703) (word 0)) (word 0)))) (branch (branch (branch (branch (branch (word 0x67b) (word 0x190)) (word 0x477c9ab)) (branch (word 0x1f01112) (word 0x1e5))) (branch (branch (word 0x15fc128) (word 0x311c1296050309)) (branch (word 0) (word 0x83e)))) (branch (branch (branch (word 0x5ef17b87ec0fac4e91f987e5138c7e22f847e02f50cd307384cd13306c9131c4c613101c006fc4be0ef41bc26d47b406b84ad06b06a92ea08a73294da4) (word 0)) (word 0)) (branch (branch (word 0x2ff4af817844d306bc4ae06b43ac168c1a2128439e066c19a0e64198065c3960e5418b122868506101830e0837e2dddb263094c24106450e0420603) (word 0x1004400)) (branch (word 0x14bf52e9198) (word 0x1432)))))) (branch (branch (branch (branch (branch (branch (word 0) (word 0x12f936f29b016b)) (word 0x17f01b6d7d2a3449b90ee0a1f)) (branch (word 0) (word 0x621))) (branch (branch (word 0xaf813741b506c81b116c06a41a8cb89) (word 0x8bc)) (branch (word 0x6a458e110cc3d) (word 0x64c)))) (branch (branch (branch (word 0x75525e) (word 0x562)) (branch (word 0x1fc07e84f907e07f207b81dd076c5d9075c6d0173c1ce17301944618c851e10a6b158055f0568158194874f053864a1d25448251c34104ec13a18b81261894924588d622488011f046c1191858114044c4121c3830d) (word 0x12ea))) (branch (branch (word 0x6ff07e83f907e01f71bc41f01fa86e907908ce13348cc) (word 0x5f043a)) (branch (word 0x171917e) (word 0x1bd85f417105c126d544e))))) (branch (branch (branch (branch (branch (word 0x17608ad46a44a5065848005f487619d476b0544150053c14e1934625) (word 0x8c91b08104)) (word 0x12dd)) (branch (word 0x1103) (word 0x11d84a9c83f))) (branch (branch (word 0x11fd) (word 0x7e41e52f3c37d)) (branch (word 0x46ad4aa) (word 0x4449311)))) (branch (branch (branch (word 0x1030502) (word 0x125e)) (branch (word 0x7f5092) (word 0x1435))) (branch (branch (word 0xfc34e1e1218480518) (word 0)) (branch (word 0) (word 0x956)))))))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (branch (word 0x1918523) (word 0x1e407883a541a0606)) (word 0x2ea87a9)) (branch (word 0x438c9e20f0148c062847b0da445d10d8122) (word 0x3e94245190))) (branch (branch (word 0x4bd3c60117044c311043870c1414304) (word 0xec86ad06301880610317)) (branch (word 0x271d09c06681530d3832e2c94b16) (word 0x81a)))) (branch (branch (branch (word 0x6be261c483060818011fc37a19e417805d44740da866911a04670598165119015e11743561954347111453f18f813d14dc33110b4a222884920247cb1e207461704545120444410) (word 0x1fa3ba435c)) (branch (word 0x8d842ec886) (word 0x1608))) (branch (branch (word 0x12b46a3) (word 0x37b03d90dc014b0d18400)) (branch (word 0x1219) (word 0))))) (branch (branch (branch (branch (branch (word 0x413012e) (word 0xff08ed26a87a922a069f058435d054c11d)) (word 0)) (word 0)) (branch (branch (word 0x4f4166438519f87730dc81681198365196034d15289400cfca3e04e813914d432d1cb06281c94522048041f0454114104c312) (word 0x198)) (branch (word 0x15d) (word 0x45e5078)))) (branch (branch (word 0) (branch (word 0) (word 0xd6a))) (branch (branch (word 0x6db46a8193) (word 0x17c11ec17a05e4571)) (branch (word 0x7188ba0c7410d) (word 0)))))) (branch (branch (branch (branch (branch (branch (word 0x357105b) (word 0x415)) (word 0x1b8169c61c)) (branch (word 0x8e8074106c1cb041d) (word 0x69d17b19e837914f413a))) (branch (branch (word 0x7ff1fdc1f607d45f30fc86ed073c1cd072c4ca07241c713183c51b101c307044c00efc1be06f43bc06e83b71ad83b51ed07b31e981a506905a20e8449d0e606951e5019326489911e408841dccb090420304180c5021004400) (word 0x6f3733d2ce)) (branch (word 0) (word 0x2718e92)))) (branch (branch (branch (word 0x17750ca53244845450c13) (word 0x126)) (branch (word 0x4ba1da8112) (word 0xe7c40d4826))) (branch (branch (word 0x68111b07641180155194454f) (word 0x33a)) (branch (word 0x4a84fa0) (word 0x5f907cc3cf))))) (branch (branch (branch (branch (branch (word 0x7fd) (word 0x7d8)) (word 0)) (branch (word 0x19f44450d00428) (word 0))) (branch (branch (word 0x1e6078c1d2) (word 0x3fe)) (branch (word 0xb8d) (word 0x184b)))) (branch (branch (branch (word 0x43b07e5076c1da0f64ad0273cec22f045be16a81a906a03a706981a50e903a306881a10e8019f067839d0e7039b493494c112853f28f8117) (word 0)) (branch (word 0x3d112bc816) (word 0))) (branch (branch (word 0xffc1fe07f43fc13e81f917d83f50fd01f017b43ec27a05d7134cdcd27303cb2ed83b00ea01a706988a4168c4a2267069b3a68c99466069729f4d7829dd009) (word 0)) (branch (word 0) (word 0x4058409))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x1114330) (word 0)) (word 0x4a6c5694149129)) (branch (word 0x58958bc1297480505) (word 0x640159))) (branch (branch (word 0x1ff03fb33cc6f20fc45ed0fb04ea07944e4078c4e207841e00f7c5de17741c313003bf1ee87b922dd2b306c45ae3a901a3068439e327019b165068f2e30b8b22281801de0477218855f11788592960157114564d3530a4b) (word 0x11f547d052e)) (branch (word 0x56d419d) (word 0x33701be4261009)))) (branch (branch (branch (word 0x4ff07f41f81bd01f11bb48e80f9c7df0f788d206f81bc06d45b006b08a42e8449f127019a165c5951624488061858221f83681d98554213ca490d2012c14a452618903222458715) (word 0xaba)) (branch (word 0x27d46ec078cc57254c3521d2863a04e413404b832b2c60817) (word 0x45c4f37))) (branch (branch (word 0x1970c70606) (word 0xe90162193944c)) (branch (word 0x1236) (word 0))))) (branch (branch (branch (branch (branch (word 0x1288570) (word 0x2758cce49d4565)) (word 0)) (branch (word 0xf4cb04) (word 0x19f1))) (branch (branch (word 0x10fb3fe81f917d04d005009340cbc42d10b03270498122108451a1c64718) (word 0x4b2cfca4ac45a506245820e046690da056118c851f)) (branch (word 0xdbc214) (word 0xf21090)))) (branch (branch (branch (word 0x19314d4824) (word 0x43599871020101)) (branch (word 0) (word 0x1197))) (branch (branch (word 0x6a8059d041408c1166416d04) (word 0)) (branch (word 0x36847a0) (word 0)))))) (branch (branch (branch (branch (branch (branch (word 0x7681b1) (word 0x8cc46dd8b5)) (word 0x10eb)) (branch (word 0x3f0) (word 0x116b))) (branch (branch (word 0) (word 0x6a45e8413604d0330186010c)) (branch (word 0) (word 0x8b9)))) (branch (branch (branch (word 0x515) (word 0x66c78f)) (branch (word 0x11f0117) (word 0x23cc7b34ac54ac118d262457880e))) (branch (branch (word 0x13f44fa17b43ec0f488ce1b341a1128019c0e64598165448f1630388061c6841de017511d016211846580d5ca562954b4d213074b1ccc12a10a481c2c6cd1a2064a18045c515044010f1c2c30a1c0c102) (word 0x818)) (branch (word 0) (word 0x3fd5b254c212e538f4a3888c))))) (branch (branch (branch (branch (branch (word 0x13f84fd07f07f40fcc1aa169469d25983421068608) (word 0x5cc326049450d)) (word 0x1914627)) (branch (word 0x7ec192122456c199c107) (word 0))) (branch (branch (word 0x3e30668199065c19616546910e3068b05a4507) (word 0x3e41710ba44e3837a0d38b1b)) (branch (word 0x5e9479d5395431d0a) (word 0)))) (branch (branch (branch (word 0x1a2066c49a06645960e5459421d8164118035f114454e1510343110453e14ec33a0cac924048c121187451c20244040408401) (word 0x1329)) (branch (word 0x94c) (word 0x1301363))) (branch (branch (word 0x1f7) (word 0x2b6909e41f103a)) (word 0))))))) (branch (branch (branch (branch (branch (branch (branch (branch (word 0xcdd4b701db43291913e11380) (word 0x638389)) (word 0x17fc3fb)) (branch (word 0x2f311c0111) (word 0x121c172))) (branch (branch (word 0x2be87f41bcc5f217c45f01bbc1ee07b44ec13ac4ea0fa41e8079c3e617944e413844dc136c6d8175c5d6073c4ce1b34acb1f285c907204c60f145c412f04bb22e49b616d44b306b44ac26948a42e8069f1a7869d06705970e506931248491064048f123848d06305880e1c586160418005fc17e11f437c15ecc7115c056f15b816d15a8468198015e1174b531d48551054014d053014b0d2854938cc73218c4630) (word 0x1358300)) (branch (word 0) (word 0x164)))) (branch (branch (branch (word 0xd9319e086e05a4565193c14c112c145) (word 0xf3913e)) (branch (word 0x7f01ee079c7ce) (word 0x10ac129c16211841575048a11))) (word 0))) (branch (branch (branch (branch (branch (word 0x1da502d) (word 0)) (word 0x1302)) (branch (word 0xcbc521) (word 0))) (branch (branch (word 0x3b5168838b) (word 0x5f0)) (branch (word 0x12cb) (word 0)))) (branch (branch (branch (word 0) (word 0xc3b)) (word 0)) (branch (branch (word 0x3b69197) (word 0x1fc2374173)) (branch (word 0x10e612d01a3) (word 0)))))) (branch (branch (branch (branch (branch (branch (word 0) (word 0x5bc343)) (word 0x8c32f08b18)) (branch (word 0xecb21fc409) (word 0x6f9))) (branch (branch (word 0x7fc4fe13f04fb17e85f90f8cb98063018b0628189120c48021fc17e05f417c0dec17a11e417811dc17611d437405cc17205c447011bc36e15b416c05ac46a11a4368159c8662194164058c16205844600d7c15e197415c056c45a0d64158055c4561548151114014c2114344150c542050444004f073a0ce453814d033304c893018bc62e04b442c04a04271c94324148c5221c847201c7c11e107411c046c41a0c64118105c41604541140c4c11210444101814504100c3020c04100) (word 0x6ae0e4c48340b410a)) (branch (word 0xfecce733981e41b704d507505d10f407b71ad86b51c34103) (word 0x263d34e)))) (branch (branch (branch (word 0x1a4450830a) (word 0)) (branch (word 0) (word 0x137c41bcc67058851c))) (branch (branch (word 0x1a944a4127419c16643981a541931248788060c182160037f21a876905541541548351192c449190833d20dc5360cc062f1ca4a250484120047c61d0c7080a0424101) (word 0)) (branch (word 0x46e11b7063c187) (word 0x7f9323))))) (branch (branch (branch (branch (branch (word 0x63f4dfc) (word 0x9fa)) (word 0)) (branch (word 0) (word 0x1071))) (branch (branch (word 0x6f83790ae3222c38a109851e0450413) (word 0)) (word 0))) (branch (branch (branch (word 0x36e) (word 0)) (branch (word 0) (word 0xf3c1a2))) (branch (branch (word 0x8ef07445cf13381cb17201c713184c316fc5be0ef41b506d06aa1aa06a71e7c9881a1c7821e0477e217c11a10601120444110103850d1430602) (word 0)) (branch (word 0) (word 0x1474615))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x1ad06ac216861d107080e) (word 0)) (word 0x115044c50b)) (branch (word 0x17930624b7505b0354) (word 0x2784cd707581c9))) (branch (branch (word 0x27e81f907dc5f417c46e51b886e11b801df17703db1f5c5d61338ac91f20ec106fc1ba1ed04a81298794124018f123838d120467e19f467b15e867851c537041a8969) (word 0)) (branch (word 0x1d8) (word 0x65835911543541d00310)))) (branch (branch (branch (word 0x1e7849c1e4038f16185831de8579057045b194013810dc1300cb412c24a8d292ca0325248891c) (word 0x155)) (branch (word 0x1ff05fb17e86eb2ba90e943a0872) (word 0))) (branch (branch (word 0x8fe13f04fa0fe4adf2f781d017341cc172cabf32f95bd2ef0ab92ad88ae16a86a8068039d167039716598932e48a903a24e88) (word 0x130)) (branch (word 0) (word 0x1bb))))) (branch (branch (branch (branch (branch (word 0x1a54164) (word 0)) (word 0x1128)) (branch (word 0x40c) (word 0x56c))) (branch (branch (word 0x5a31a78193122c6871e0c57e05e817711d896e21a0767218c151114044b11249470d18b3e2cf413a04dc43610d44280c94624348cb223478b1b) (word 0x3bd060837c)) (word 0))) (branch (branch (branch (word 0x7ba1ee4100) (word 0x1166)) (branch (word 0) (word 0x6a053d))) (branch (branch (word 0x1f9c6df0f6c3c24e24521) (word 0x27614740d68448)) (word 0))))) (branch (branch (branch (branch (branch (branch (word 0x17b) (word 0)) (word 0)) (branch (word 0x122b) (word 0))) (branch (branch (word 0x6d73b10e9d1a641971a344811de0a662594360) (word 0xab8)) (branch (word 0x13a04d472f149c32504901230c8881c) (word 0)))) (branch (branch (branch (word 0) (word 0x10f7)) (branch (word 0xaee) (word 0x6c31e893a1))) (branch (branch (word 0x12c04ac32a1078a15043040b) (word 0)) (branch (word 0) (word 0x40f))))) (branch (branch (branch (branch (branch (word 0x2f6ccc02afc12b) (word 0x46d816e)) (word 0x13553751070300)) (branch (word 0x1588636) (word 0x13ec12f8655))) (branch (branch (word 0x12eb4a7129b2a68157055484c0518445050c44204d44330cc843014ac32a0ca4423048851e0c7431c) (word 0x17294c352f10bb7edc68e)) (branch (word 0x1ff07692ba4065518) (word 0)))) (branch (branch (branch (word 0x6ac51ac42ac11d) (word 0)) (branch (word 0) (word 0x17ba46e5087))) (branch (branch (word 0x5e2) (word 0x1720)) (branch (word 0x76c19d0e5078f) (word 0x101e))))))))) (branch (branch (branch (branch (branch (branch (branch (branch (branch (word 0x163e1460117) (word 0x78c3dd1ed81910e30781)) (word 0x423048841d04601161048311182c900)) (branch (word 0x4bddd8f823928d4230466) (word 0x4fa))) (branch (branch (word 0x7f84fd17ec3f7277c6de6b254c806a06a51218485060c48219f417911dc3761d8065f1970815) (word 0x5a20d81)) (branch (word 0x175) (word 0x5cd07286b60dc832f)))) (branch (branch (branch (word 0x1f8d202) (word 0x3a3)) (branch (word 0) (word 0x479311))) (branch (branch (word 0xf8114f) (word 0x5c0105470b)) (branch (word 0x16a1394) (word 0x1130533))))) (branch (branch (branch (branch (branch (word 0) (word 0x3ed51cca71)) (word 0)) (branch (word 0x575c7d64cd9935) (word 0x75f))) (branch (branch (word 0x7f83f80fa0bbe) (word 0x454)) (word 0))) (branch (branch (branch (word 0) (word 0x5f90612c78110)) (branch (word 0x196010e) (word 0))) (branch (branch (word 0x611dc41) (word 0xf70658)) (branch (word 0) (word 0x1180325)))))) (branch (branch (branch (branch (branch (branch (word 0) (word 0x1898117)) (word 0x13a)) (branch (word 0) (word 0x160437d1534400))) (branch (branch (word 0x6741991658195124c68f123838d05f857c05e01651190462058445d0d5c65615547481d0033924dc73618b472c04ac12a149c4260c94b0b14284090c184041404100) (word 0x5d5)) (branch (word 0x13f84fd23bc5ee0fb43ec2bacbc9432048b) (word 0)))) (branch (branch (word 0) (branch (word 0x3d41ec445b048c518) (word 0x7ff32a8160057c316))) (branch (branch (word 0x6ff1fec1fa17dc3f607d41f307b43e0077c5c6270c7c123003bf12f436f2da8869) (word 0x4425104)) (branch (word 0xf5c71a) (word 0x39f061897045bd26c19a8428))))) (branch (branch (branch (branch (branch (word 0x46e) (word 0)) (word 0x7d1)) (branch (word 0x5d8373) (word 0))) (branch (branch (word 0x14d913541d4173c4ce1b34888061c1860614384160c182060438015fc17e05f437c15ec16919981650d90560057c55c0d6c35a115c55411481510d3c64e153464c0cfc13e04d883318c8831) (word 0)) (word 0))) (branch (branch (branch (word 0x15d057065905604551148151054044f0d3854d053044b112834905207471518333) (word 0)) (branch (word 0x350) (word 0))) (branch (branch (word 0x2f68ad923609c607147c112f01b506b889d227088125bc16e15b0168158835d056864f051844524f483c20ec817182c10a) (word 0x179011d2454108)) (branch (word 0x8d0) (word 0xfc9203))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x117e25f4114) (word 0)) (word 0x361190c805)) (branch (word 0) (word 0x1fa47910ac0531115))) (branch (branch (word 0x425417611d416d11b016b11a8169059c564158c562158464e053414c052c4490d201471918145110c342050413e14f043b14d813514cc43214ac429187061b1868718185c60f183810d142c40a14148041c0c400) (word 0x74c1ca0f10372)) (branch (word 0x53451876a1887f) (word 0)))) (branch (branch (branch (word 0x9f807285c9070c7bc06ec2b622cd1b22ec58b02abc1ae12b49ab06901a3168869c066c195065018f123838d1a30882220557781d8e7511cc17219b836d197c15e057415b116835919604560d505530d40549151c644290c842050464048fca3e2cf413c10e043718cc43218a411904607110c4050d1c10303) (word 0)) (branch (word 0) (word 0xe4cf58))) (branch (branch (word 0x883) (word 0)) (branch (word 0x530cf884524409) (word 0))))) (branch (branch (branch (branch (branch (word 0x65f) (word 0x1f40fb0570)) (word 0x1f713847db65dc935)) (branch (word 0x320) (word 0))) (branch (branch (word 0x7f40fc08ef17b83e4078c1e01b6c6da231cbba0ee419e127449c1a4078c262c3880de447711d456915941640d687591958555293064b192903a) (word 0x76455f)) (branch (word 0) (word 0x22d0742)))) (branch (branch (branch (word 0x47c509b461817b05e017425b846c0dac75e217415a19587461d1413a10e413018b4120107841b0c686191c4100a4c24d04) (word 0x112d547520f)) (branch (word 0x8d0) (word 0x1e20687))) (branch (branch (word 0xbeb46b8dac1430403) (word 0x6dc540)) (branch (word 0x866) (word 0x5f4303)))))) (branch (branch (branch (branch (branch (branch (word 0) (word 0xf5c7c30638481218813b044c103)) (word 0)) (branch (word 0) (word 0x7d4dad6289096))) (branch (branch (word 0xccb07281c222b4aa81e9c8993a2532c) (word 0x544a0d)) (branch (word 0x7604cf17144aa) (word 0x1111)))) (branch (branch (branch (word 0x6f01268499) (word 0x1176)) (word 0)) (branch (branch (word 0xf541d4134c4d21b2458e123048b11fc17a11e41671194364157435c1d68b54194c64b2918745190c74220684180424101) (word 0x401)) (branch (word 0x17f017801b0) (word 0x5ac))))) (branch (branch (branch (branch (branch (word 0x32b5ea35289380) (word 0)) (word 0)) (branch (word 0x8d5) (word 0))) (branch (branch (word 0x7f06f713c01ec17886e11b748be16f43bc) (word 0x7f84124623)) (branch (word 0x10d5351cf45) (word 0x25ec310)))) (branch (branch (branch (word 0xee0377c430) (word 0)) (branch (word 0x22f14a91a1d382498c55e) (word 0xfd81ea14bc425))) (branch (branch (word 0) (word 0xbff1784872)) (branch (word 0x1f807dc1f507d04f30fc86ee1bb46872198935) (word 0)))))))) (branch (branch (branch (branch (branch (branch (branch (branch (word 0x7644840f0f) (word 0x381)) (word 0)) (branch (word 0x29e064c90f) (word 0x2b292a7))) (branch (branch (word 0x2ffc140) (word 0)) (branch (word 0x120) (word 0)))) (branch (branch (branch (word 0x4b911e346f45b912d81b416c85b00e4447a11e447605c87661194363198855915605570d5043d) (word 0x19f1230)) (branch (word 0x843) (word 0x7c04ef07651cb))) (branch (branch (word 0x1900634744410d142) (word 0x1bc)) (branch (word 0xf145ab20a0520) (word 0))))) (branch (branch (branch (branch (branch (word 0x396) (word 0xa7704f033b3065118)) (word 0x43b)) (branch (word 0x1205) (word 0x37e))) (branch (branch (word 0x1be88e71f981e32b5c1d607545ce0f347cc066c5941a40c3724d8935) (word 0xf4899305f0178)) (branch (word 0x10ab) (word 0x4e017556d01229a67)))) (branch (branch (branch (word 0x5cd2464515344) (word 0)) (branch (word 0) (word 0x1063))) (branch (branch (word 0) (word 0xe1c1861d8104f)) (branch (word 0x102) (word 0x30c)))))) (branch (branch (branch (branch (word 0) (branch (word 0x47381b91e30120) (word 0xf943b015b475d4164610))) (branch (branch (word 0x9f3053014910fc83b04e443804dc13010bc12e10b432c04ac12a04a44280c9c5260c94124048c4220c84520) (word 0xa64)) (branch (word 0x63455a114864d) (word 0)))) (branch (branch (branch (word 0x759) (word 0x1159)) (branch (word 0x11e7476947741d8c6e04d81351c9ca26144410c1018405200cb024005700) (word 0x1a30d54121))) (branch (word 0) (branch (word 0) (word 0x1bfc6e31b512d31e7c492))))) (branch (branch (branch (branch (branch (word 0x1bf01fa17d85f513d07c53ae46b82ea4aa63a955a4) (word 0xe6035d)) (word 0x11a35114d09)) (branch (word 0x1f0) (word 0x43e))) (branch (branch (word 0x1ef17a05e71f4c4d107401cd0f107c30d2c446051044305081410cf453c14ec53a18c85310410500) (word 0)) (branch (word 0) (word 0x83a)))) (branch (branch (branch (word 0x1b841e017741dc07643d62b2caca23247c81f187c5) (word 0)) (branch (word 0x15ec06d489d19b086b) (word 0x1789058))) (branch (branch (word 0x7ec1f80fd08ef17b01e8139c7e1135c4d607501d2173c5cb17286c822ec9a51a9034b04cc43204a012710985221084320047c51c10645161450313183850d1c1c5061014500) (word 0)) (branch (word 0xe3a) (word 0))))))) (branch (branch (branch (branch (branch (branch (branch (word 0x3d7) (word 0)) (word 0x426d059)) (branch (word 0) (word 0x7ca06b03a01a4457a04a0325))) (branch (branch (word 0x7fc4fe13f44fc23dc6f613d04f317ac7e5138c7df1f784db175c5d31b489d123401cf17341ca17101a71a8c1a1128059f06584950e48490123438c062818715fc87d21e09770dcc46f198c85e21603530d28349111493e4cf4b3c24c8b3114b48262894924203890a18244060410400) (word 0x151)) (branch (word 0) (word 0x1d0073c3940dbd10c)))) (branch (branch (branch (word 0x594563117845d1970147111873d) (word 0x66437f)) (branch (word 0x13cf4eb47ac32ad0a63294159) (word 0x12ed05b4815))) (branch (branch (word 0x23501d30748cb946e0fb70518a2b34a8e293494a24) (word 0)) (branch (word 0) (word 0xfcc10a))))) (branch (branch (branch (branch (branch (word 0) (word 0x12b5111)) (word 0)) (branch (word 0x8f4) (word 0))) (branch (branch (word 0) (word 0x4d98b65)) (branch (word 0) (word 0x9ba1aa8993)))) (branch (branch (branch (word 0x1ffc3fe2fa01e707984e50f90ae236283170c543122414104) (word 0)) (branch (word 0x24e45311ca0414) (word 0))) (branch (branch (word 0x57e0bf7422908741c506f157c158154864b1cec13a04d072a1c8811b045451314403071014901) (word 0)) (branch (word 0x6360ccd612) (word 0x7e746f4480)))))) (branch (branch (branch (branch (branch (branch (word 0x11fe27f05fb) (word 0x13403c406ac34b)) (word 0xe7d)) (branch (word 0) (word 0x11de))) (branch (branch (word 0x68205e457705d84750dd0606) (word 0)) (branch (word 0x1fd072428d) (word 0)))) (branch (branch (branch (word 0x1b646af) (word 0x27b)) (branch (word 0x303) (word 0x28019e4330))) (branch (branch (word 0xe78b7f5d543021404100) (word 0x6ba4dd5074)) (branch (word 0x1149) (word 0x13ac97b192853e))))) (branch (branch (branch (branch (branch (word 0) (word 0x15f117815d057075515506512124148111c54504bc423047c71a0464118045c40d)) (word 0)) (branch (word 0x7fb07ac8bc060cb0e) (word 0x7346c0))) (branch (branch (word 0) (word 0x4d0072419e0608e6f4099222105c804)) (word 0))) (branch (branch (branch (word 0x9fe) (word 0x113)) (branch (word 0x5d8263486204c43274c4560b) (word 0))) (branch (branch (word 0x1fe8edb42e4597164018f0dd833a8828a06) (word 0x4f81adf)) (branch (word 0) (word 0x1f9)))))))))))

private def rankInWord (offset : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n=0 then 0
    else if offset=n%256 then (n/256)%64
    else if offset<n%256 then 0
    else rankInWord offset fuel (n/16384)

private def recordedRank (i : ℕ) : ℕ :=
  rankInWord (i%256) 256 (getWord ranks (i/256))

/- Every singleton support must pay for its first relevant candidate. A failed
lower budget lets the search skip recovery of all other support prices. -/
private def singletonCharge (z H M floor f : ℕ) : ℕ :=
  let v := 2*f
  let lower := v*2^((ceilQuot (z+1) v).log2)
  let q := firstCandidate H (2*M) floor 128 (if lower ≤ z then 2*lower else lower)
  if q=0 then floor else ceilQuot (2*M) (q-1)

private def firstAdmissible (priceAt : ℕ → Charges) (b D K H M floor : ℕ) (xs : List ℕ) :
    List ℕ → Charges
  | [] => priceAt (b+1)
  | z::zs =>
    let need := xs.foldl (fun a f => a+singletonCharge z H M floor f) 0
    if MathFleet.W406.PositiveNat.budget 0 D K ⟨z,H,exponent z,M,0,[need]⟩ then
      let q := priceAt z
      if MathFleet.W406.PositiveNat.budget 0 D K
          ⟨q.cutoff,q.horizon,q.exponent,q.denominator,q.rate,q.numerators⟩ then q
      else firstAdmissible priceAt b D K H M floor xs zs
    else firstAdmissible priceAt b D K H M floor xs zs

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
      firstAdmissible priceAt b D (twice/2) H scale floor xs (trialCutoffs b H xs)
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

private def firstPage : Bytes := .word 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301

def packet : Packet :=
  ⟨(B (B (B (B (B (B (B firstPage (W 0xe1d91496ce01b4dfb301edb6f4019680ea538adf01af033e010186011001050204022a01fed4e5048ef368e7c2029fdaa533b1e009e9a501af030103a8a20fc9bc14ccb902ba85d014f8b70198dfac5f030302a0feb71ecdbc0780b809c1f701e7e9f25390f57e0306010d0180031202a0b2ac20eea10303000180030e03efa313bcfc01d3e08c02ca84cd2d0301022102ffef59cfd85897ae67c0b13fc0af01fcf16f0338020728d99501ae98877ff98c01e8bf8f470300028003019602030202bd021201380220027701000261028003010fe7e801ff83947dc2a21cae8814c09330bbb4019f031108e5f502b592867ef4bf07030f0101012a37e1cf01e78cd61ab901ea9c9147030901020109010101470180030c3f82d701c6ecc471a2b5779db31e031d27ace81bcc900181e9ca1903070101026402fba80185a18f13abf001adc2ef39d1a0018ae4847daa01df03430280033902019201018672bf39c8b929dce501cfc601d8c6ab0193cfdd77033102080201ba01220202c10480033702050218026002390480036f0273016302030215027d7ec8e6078fe1028ca48e1eea9e55b4cc6b031202050200020502240111020b022f06e4a02092d408dfcd04abd1be1fafae2f03351ebad17ebae10594dd0ebb80028bcf8029a4bd448bda09cafe02b8f5c503ff031a0201ab03fe81b301fe87a27ead65b8ab1b03070e91)) (W 0x5e885de3ec0182c5fa02afd4884d030201453eb1b60f969d018bd99a4aeffa01a4c68611f1d201d0eed17f036e4003140280030c02010123022203f5a12f899a42959301a7849e0381f27d9bae5f03007ee5a201d2f3ca07fcb26784f413afc801bdcbfb01db03053ebfe341d68921e8f411cecc4e839414a3bd03af8202d7949901ff0312013602010badf901a8b9a101e89fa001c4baaf2e03000208020102410201c102410690b07cf2e701c189a502fbbddd0f031e0184f5f26a82c1019dd0882a90db01bbb0ef2f037558bd3ed8c54fd2a80190cca73fd9c502bddab501dd031d0206021802800367028afca5018bc7d34adeb355b1f811e08b1f0300018003060102018003020112021103e4b0019dcaac0180c88d33a8b90280b73defde3f030f025002054003210101d60270021301080385fcf5028afec667e0d727e4bd35031e0100400302400302028003010180030202800304028003010180033b6aa9b808a6ed1ff69c60eaa62fd48003c98db701af0329021d028003080180030806e6cb01d6dff60fdcae43b5f0019386c330d9f852f9ef01df035002800302021a0221018003230281033401aac8f10ec7ba02bd8a80019a8ebe2b030801060180030008d7ac01b0b0c6039be7018ebdc06cfffe1f0300018003000280036119a2018d84c60184bf8702a18cb25cb39b57032d011f02bcffc001b5a2f001)) (B (B (W 0x601000209018003450281030002800308028003000281031701d6dbc70ee2b44684af0388f5a61b0304048003040280030003e3fe01d6a3840ea9f102cd89ef02d1febd019b030a02810326016a0281030019b2ec33da55d5cf01a582bc02e1c503f4bdd26f030f01810300199fe801c2939255c2cb02d3c5e6018fd9996d0342020c023a023501032a9ecc3ecdda7ecdd6019ef7b9028b99984cf3f501db03022aa5d87ed4e21ed4e2019efec5028ba0a44cfb8101bb03107e838801fe838002bed6c6019acfbf2d0301ed0100011102010201020a023243b9e322caf82785a20296ebbf02fbcf861f031f01039e0201024e1086af01a6a1dc01e6c9f2130327020b021f010255d2f67eb19141c3f402bf84cf019afdc86d0347020285020026be8a01acf7af0bf38b02b2a88601c4feb93b030e4003154103004103710181030b410313018003004edbf401f6d928dfa1028b92ae4bc3f801bd88e76f03010181031041032801810300028103290181032d4103350180030701800300038cac58b8820ccbf304c6bb7f97f7019e95852b828c7f030062eaaf04c9951fe97fb0b402d392d23b0301df0280035202800307038dec0dee65e560ddae04c7fb029c86019e96c501a880fd01ff031457f360cfbc04ba89028e94019e88d301a7f38b3f030101fee3fd2ff5a879df01ada7c67b3fd99552f3b77f032801adc9990f) (W 0xcebf29b5e50a840fb1a801f9d5ca01bf03019204800301a2088003565ea5bd08eeea0f82c50382c3158180018aeeaa02a5aeb804b7d605df030a0480030f01005de3be0ec0c602c0c414bf8103af98e40192ec9201bd030e01c7813ef0b70ef0af6fd6e202a9faa96d03030201020002120200021902e9f242819b01aa93a901feeff201e6fd4dccad01dd030c01d7e1b91edad109b59b0edb800185899b55fcc501e7f7d003ed031e0200023802019239c2ef14a7b81ef382028bcfb901adb68d5e033e022b02000229021101fec2bc02c29b01a9ebd201fec89b4da4d63d034a0202020102010225020b0209020b02100200022904800306021d024d021702000200020801380224048003018501060880030701e9c68c01d2a2b904ebdb0188ecf51b031809a78a0283fe02dbb2fa03cc8d8627031504d3c51ef4f140b96fdfd801adb8da01e5c4fd019f03051efaed7efafd09d5b70efb9c0185a9b7569ce119a1ec01e8b88807cf03410ab989028ba28001d1b2e402dcf0f102a50301ab7f8cc90199a001aab5ea7f8ec538e9cd01e903660480031b7f8dda6bd1867f8fd61c98eb14f68f4285b81cd38402df03057f86a2039ddc01d88b870180f6b62ad5983d988501bfa701df03030480031e020001fed18854a1d306fffd029dbabf55eef55febc01ecca201ef036d0201e20480030302150480030302180480030d)) (W 0xd7de1ef38001e0f59939fdde1f030a010801859aa801feefd914d0b71eebd901e0edf239f6b7029f03040114021b01858bbd01fee0ee14c1cc1edcee01e0df8739e7cc019f0302eb0202e7020a02070202020b023f0880030001fed8b403fc8d865080c313030104800317020301fec79f03fbeadc4fde991303060480032a01feccab03fbf4f439d3890b03019a0200020501040200020802000200023c0212023f022f021a020402585eb38a0f90924d82dd01ff949414f4f2329ec901be0319010d0205020d0880030c0201821ee6c70380807ee6d717af8402e6aa8701d0e0b803ab0366020402800301dd02480184f8aa73eaf101c3d2c902a7858d0187035302000220046254dc8541b9817ea1e8019ee30492e7e0570301b50200010a011a027e7ee8f901fee8f120b4bd0191b5c827ae77aea102bd0301d004800354020e0280037320a28002d6ac5ed9ab01abd5ce3291c101e30349026a02028e0243048003186bb8b81ef5887ef78805ebe120c0d65881a601ad9b9b32cef203f7036d0101014d048003090266010c0102840280030e01fe8494019dc2c901cbbdef41ef9e0af7f901a703631eba8f05ebd903a0d8a10184e8d537a7e80ea7e301af0300011405e0de2aed20c89902c5c7f44703057f94977f97870ff9f0628fd55896fe1beec5029f036302417f96ee1f96ee019e81ba3f98aa07c9de3de7d12b))) (B (B (B (W 0x484f49f13033502170200018003050204020a026c0466022701f694f201adafe648989915c0bc17030c0180030d021502360280030601b6b7dd03f3830598d203c7e4b20180cbe23d030402810300010f01010280033a42a4b601b1aaa3029a86d901be819a3303660280031268bce101acf9b603d1d90184dbae02bacbb93b032d2ade8b7f8d9565880b82a26ed8d201b399bf6f030c026d2aceb320c6f201d38be555b00af2ca01b389e75f035d1cee02c8e0229dbd03a081e601bbd5fa6703106fad05bfe65b90bc0185958f0283c6d65703360185929e1eecbf01d2fae729aac744b21facfe019eadb701ef0311028af28555c8b43ea6c704f6f801d6ae3fa7c702bda8b701f703002ac6ae1ef5b801d383e04dab1fb5f76ec0f5019eb6b001ef03027ebea3549fc901ee8240bf8801ddd59502bcc09e5f0301870180032b0206020702020208020301220207018003650185a1fe26b7b9569e916af8801f9cbc37032c028003013eb4f854e1dd37c3d84df8a95f958515d0d201e59a8901ef035a01fea8db02ecc6a037e9e814fcd23a0301940101e9021d011c0103c30236020a021402360201af0202024402019302671e85cf0685cb70bae9059ebdbb27030202440180030a3ec2e14eefb0019eecc053ef92028b8e9f5d0301bc1e82dd4eafb0019eacc053af9202db8ab0028ace9f3f031302150ee7a054949309) (W 0x2aecad103030b021d025e02800316021b02120107017e0480031601fddcbb01aa94a801b28d8f0b032020d8973f8dfd34bea854e2c718c69756afef01db0301fe01160101bf0203024f0100017b01f2f802d5c5aa01e1c5ec7bba8f470373020002080217020002110880030a02020200021204800300048003081f83db01d795f428f9c10281e9ac2b0324020401081ee88401d6dec602e58fbc28f9c10199030e01220209020302c6cf01a8bab912a0df0593c3ab17030639f1910f8bd901829a960b81b62fdcf55fdd9a7499fb46979b06fb031d022a3fa3f1049aad01a9f4ed05abf756c5de01999d9a019f03040185c4fe1f973781e558dfaa4dda7c8c01bd84a7069f031202210280031a028b939072f2c801d69dca75d4dc018b9ca501ab030e3f8c887ddbab5986c74a0301010f011c02800345024401b6990185ce03fcf8eb02e49a9e01c3976b030f05bc8008defd37e4f15097d802fbdad70197030186010a53f1ae02dba4b102b9bee735b1b4019898c33703150101010001220402020e02d5b28518d08b01f1bacc0d0331020101aa99e914d9800ba9f901d697884b033302290106010201310391aae601fcf2f501b28d8f1ac41b03100164048003000238021c0480030802800301020f01140880030c0200048003020100011074ef7ee8b457f1ea02fddcc717030402edc255f6a001fdaef501b28d8f02)) (W 0x3b030281021e0206020a01800302021601000100026e02018501800301ce02039c048003320255020469c9937ec08001fec5f00ff9a003f9ff0180c281019dc8c97f036d022619e3f70181cf1d82b21fa1ef0281ba913b03090201c0079e811eebec01e5c6cd01adaef758e4e004f2973f030501050209021d01fedd9c1eddda01e5b8bb58d6ce04e4853b0301c302010239028003110280030d06e48371dee603feb99655d2fb2badf001b4cb3f0309028003103ee5c60fcbbf01e5c18501ada9af58df9804eccf77034a7ebc8745b4db03faeb8101bcfbc335030501ada39601fee3af56f2d406c6df018db5e9670313018003150280030199023e7f85f52196309fba0185b3970596e817a3a301b6c5b701ef03121ebaf602d3efdd03b7b7028b88910181d388068ce001d7035b0205028003020481fa048a810fe9d201d0b8f701ceb5ea1f03700199a635d3028bded00281c5029af1991f036f02080ec19501fec5b326a9c108a6c501c3de8e72f0ee01cf030801fec8db0890d0019dea864caca4029affef019b0301010701ff81cd04bbdb019ea2f804c6d94ce59605dfe5019f031a01febff07ebbf909b0a402bcfede09c6a223b1dd2a9fef01df033e0480036d0213020f02230ef9ea06f9e879ec2bdde802dc88f66981cd01bd03183ebcd41ebccd06bcdc01b1cccd03a6dbe401b9030e0168018003113ea7a001)) (B (B (W 0x30d0184e58e02d3f18f2a88f102b2a1b92e8fdb6b03540280030069dc29b3ad0496a90199bc887fde9204d79601d7032702210200021d02063ed1d853fcd139a18e089ddd028b9bde01e287b96f03215490cb51d1d30183f3a20288cb88270312020c021501a9b08217f9e818ad9a01ac888c01e5cfcd0185bdad7e030e0280acf832ebc401a3d3a602f6ceea3ddb893d031001001b809b188af118cfac01e4d8a001e5cfcd0185dfbf7e030b0c8e8a02d480880197889606d6ad01a7c69f5d03160280030d0280030102d483f301978c8106da9801a7cdf51d030d0280030514f6d401a7f6fb5495c902b3aae80196c1bc3e03020223019f8534f98402fc9fd20fb39a0f03000480030403ef9c62e782729ebf02be8ce501f6f6a502ae0317018dadb501abd69a2d81c307030f30ef9e69febd6dd2f101acaab062ca991f036001e8d39501bfcad534b8a67eae862083ec70f68814b9ff7f03210280032d0180030101acdff42b98c624d3e001c59ce035030603ffdd62c4f0729ebf02bdead301f6f6a501ae031809d7963580e31fa1ef4294c001e1d1f11fe78e01cf031b020219f4c379fbb801c4f2ad2accde2ed4e950eff9019f0310020d020204800312020e1188b04db0bb51a2f32b87e701f1bedc018ebe5f0306229bf374f5a701c8c7da02d98dc301b299f94f03000ee5a421ffc202aef3f90e90a602d0d3d76d) (W 0xb001e7f3d502ed030002000200020402000201022902340260022402090210010008800303020c012a021d0396b542adde7f96c548adf07fb0ed0be8d267e2d105cf0310020d0480031302000185bba2038ccf14fc8254c3a365d7d11f030701858dea01fedfb71bbc01ffc6b51ddfe937036102800305048003006ac57edfea01aa85a201baf501c0b301bbfce101d2ecc201bf0317021602180203021f024d0280032a020308800302025d01ff8fbf1f8bb87f8bc829f5a409fff30a95f12481ac50efa3079f03760204048003090880031d7ee59601fee58e70d5f75688e957b8e054f3d732a4ff04ef03000880030302000200021802000219528604d28c03feda8e2a9eee78b6886b03003edc04bee203fec6e429f89a78b6883b03212ab67f858c1f85c65ab0d7109e9f54b4910eac8003db03000880032d02150126022f010602001f98db3ffffa2af5a654ebf55cd3a60d92ff01af031902170480031502250116021502150480030a020b020502110110023e022a0110012801bf9006e8c2028bc7f901fee8e20191d3911bf5b002f30321011b010803b1ad04c58c0f97ef01aab1b97c82c0079ff75998fe02df03120201014707a5a03ef2ab09ccde1ef2a42cde9a0f82b352fa8c02fedded07cf030b0185c1ed01aab9c740e28001d59084019303070185acad01aaa4877efab440ccc001d4e58402a703010185)) (W 0xd11ad7d11e96fb7f030a010c01d8968f0f8fd601b5bfc26ed38c04e9f902a703000ee4a2028bf8a225f49401f9a9ca07d3ff018dc3d53f030601d7fba80284afe51ef4c00ef4ef04b4ab6d0310010401180fe8dc7fba7f82ba13f9d002ea88a440fef402cf031201d892e617dafd0f8cad29f5ea01b5b8f004829001b7030102100280030c0160020a0201c03ed9e51edac301b502bbadbc01c8f1d64f032802151ee0e10ee19029cacd02ad9f8c019d8acc63ecd9019f031601a6aa1ecd837ecd930ecdb2028be1b2019cf6ee63d8fb3ffec203f7030302d0c903e8f101feb6c31eb781039ee49764f3f70182b5bf03b70302010a08800300011108800357021e020c01fef7ca02f7a901fefda905fca86d90e301cb0316088003011efda47efdb40efdd3028c91d329e79019a6da14d49b5ec4e403f7032101febbf9208e9d02febee10182bacc01a903190201020c021d0228010801110104021702c7e602fecaef7ec7f601fecde64daaa101b903380276021c020180015d0201ef03feb4b806b3f601a484d454d2df4fa5e202b30301cc02d5adc036e19e02a6809c07c28301930319022d014102040209020a0200024902d59cff36e19e02a5df9a07a1814b0302a80201cd02800301d5020e7eb697368709febc649a813ea5b23fc9de01bcf7c57f0301048003000155022f0480033d0280033c7f97946bdac009f1dc)))) (B (B (B (B (W 0x987f030b021e0be358cfd31f8be702bbd42addd42bb5d00181f2ef0192e3b501ff0316018497d67ef7901ef79002a6fd2ac8fd2ba0f90181de987f03010180030501800314025301a98f890194c10280bbd801f491cc1b03000237020c010302800369018003790201bd013a020b0226021d01eb96a91eb5f502dcdadd67a0ae53030a01fee8893fdf14d0df14fcdd01858dca019de9f334b0be7f03213eccd00486e60491e401d2898e3781b125afd002d3f7ab01bf0301e70180030a55d69002cd9bfd6ec4e307031a020115a84ebbef20c0f04e868e01adebd92f032601800336018103030288c89b01afa4af03030d02010280030004810300020801810348028003430481030802090210028103277f80eb0195f9a974b4a70187fcef27032701810305400320018103390180031f028003480281032b02810307028bcbd40af4b514e8c333fdfe018abdef018f031c02750201d2021702287edcbf1edcbf018097a205acff0afe1f9cfe028ba8817f034f17b5cd33bceb0289b2dc028adaf80185bec674dfe53f034e02000201800202ce026e0598de4dc6880388afa201a4bf2b031501800309020195021502430259018003001ef3e70ef49602bdb6dc398ddb3a83854ec1c801bd030512dc8402b9bc02c0e641fae2688ca433c3c03f0301014202430201b60180030802010181030b02fb830184fb83019dbbc433) (W 0x87f302e288e45703123cd201c5929301ede1d207030b0203048003040207010702800301b50480035d013e02000230020302120206e8020a02fefee536ddca090301e80277021754dafe06ad1997c60290f19c0f0308027c7eaa8b02dbb1d153fecc06c0fd029094ea6b03020202021c020002070204024b3de504ab8502fde067c2ca028ac78c018f032a0100022401110258020201000202c9020002180208024a3b8ebb2e9a8310eb9c55eabb2efa8503db9a9d5f0301e6020b02660201af0205023c0119010b02fed2c5029fcbe7018a96b40b0301a20203ce021a02fefd9506ecac6bdb9c4995d7170327021202281484ad02fedbb51d9fd12ee7e801919bfc6b03028a022229c4c816dbba67cc02a5afd30199e1fc6b0304010a0112028003000280033d7edcb716dd861cc29529c69474f3c7028a8ab801eb0324010b3ec3a77ec69f02d5928b01e47b89920184e9813f0362023d020a0201810480033002710243020e01470200023c020c0211026a0248021c02018802018741d6c619efed14ac920ec3d701a8b2e003d2b09201f603019b0202f4048003040280030c048003087f89bf0dd68116f28d06bff817a28e0198c6e501cf03477eeed440c6e003a8b88715030e0401021204800372020e048003018b1f8ba93f8ce501aab2db26bfc63dae9e1fcbe87d88b101ef03000104020b02033f95b80b89df0bc2)) (W 0x917703287efb8754f9f64290a8019e9abe2ac9fd269f837d0300028003010101981efdab3a9ed101aaff910185abf5569f9f0cb9fa3f031d1f879e01ab89840185b5e856a9920488cb4aa1b75f030f021b020f1bc6c702d5f9c4028ad38c01acb9e018ef962f031301070200022b010d02020103011f0180031202270201026001fefafa1ef6f701d3f18120a6b105d59e018f030702800377010101170100012c01feac8218b69303c70192e7f601a2e5e901d5f5ee019f032f0101010f0104021201003ec5d113bcb402c495fb07a38e40f28248f0fb6aaacf7f030602340111020902800309021120cbd346b1c30e90b102ec8ebb1d03170c99db5698e6309fcf01d5b7f50f0305021c020d19d7d7028b85b91ade0185a4e2199ddd028f03000bdff40289dbc70184eac703ac95961b03120206023e0206021b3ea9f70f8ede2691a3099d9301c3c5f001cfe9a801dc8fa901f703000180031e07a59114b4df02bdb5d95694d85492c23d03164003021ee0b514a2b002bda3aa5682a931dafd2f035f6cacae039785b102e58d9107030f0207021c0201df0101930123020701acd5b34dd0823febf601bcd4bd02a2d7855d035c02310235026a33c3aa35b627cab002b588a8689cf82f033c02019c02570125021d0207020010f0b209bad001d590b51303216defdc01cad7f80303620225020f7effae1effae3f80ea2ded)) (B (B (W 0x342028d9601d6c4830184f0be1693fc4095fa01cfb5b36f037f01770128026803fececd01fdfa0181b5950d030d0225022d022e0201b80fdbc301ab958a5385ca02850339022d02330219020e022201fef9ab428bfe11a9c12a80d313fce3730347029cdd7e9c9301fea283019da4dc028ae7c81989a15f030d0178024c0248010c0101ca06b4ef09a79f02fbc0d903c8cbbb33031e7eb6d301acdcd75eca9d14d5e413faa70397ce813f03650209020e30ddee34dfd00fe8018b86c101b3919e1ebea73f030034c1c02983a826a5b1028b90f401fb8aa35d030469e7dc06a5f8488d4dafbf04a3c3963d030906b2d201c6a4f701d6abfd0aa6b401a2b2e966ec967703066aa2870182b853c2a701b2d7ac24a602818cf95f030401810316400342020d02039559d09a2693ac4a9701fe8d8553b4fc1f037f078a8701cad97f8c9604c495019eeda16dfd9f01bb030f0180030141030d0481031902810301a00280030b0280032b0281030d0281030102800300028003480281030b0181030901810360018003017ee5f301a59503e58a09d88101cfc5853703050281032640030102064003374003240281031f018103330180030c018003330181030b0181033240030106ecc17eeed046feaf66cecc019df5b241ffb51fd285438bfb01ff0314078b9f05dbcd7f8dae04c5ad01a9c58a429e931ff0e37f033e7efd98718a) (W 0x99020a0201810218021f02019b0480031f02550209020604800336020a02020200022801ad9de45edcf87eda8901fedff920a5cb4dbcb4038f0336044d0219021d02070201d70880033001180200021f2eeae702d5bbf41ee9ac3eeae801839bdb57030013f1c32ebdee3caf3ebcb77ebfaf0fa29802dc8bcd02888af503df03070201ce44d43ec4dc7ec7d40faabd02dc93f202889bbf019f033202130223020402390201ae04c6c6028cc204fd9c0185bb8118c6cb37034302550bdfe5028be8d801d4fe9e0703040bc8bf028bdd8501d4e6f8070311088003010480030302040202a5020c020202112f808704e1be0185ad9208f1af18a0b42f030101dca12f80d904e2e20185ade418ac910197030201e4f62f89ae04f48c0185b6b918a0b401a703035ef4de0bac9b028bcef301aca7b030c0e94f03005fa3a40c89a7028bfdb930c0e92d030304dbc95fa4b90c8bd1028bfece339eaf01970309088003052ef7b204d0940185a4bd558dde18a0b44f03225f98ae028bf2c33cb4a41303055f8cc1028be6d63c9cca0b030d020a020d2ef0f601859e811ce3d01303240adb9703afcdac018589b20b030403affcb20185a0f514dae807030a01ad92b30acef803afb4ee0184fd93018b0301c2021c0200021f0880030e048003018c08cadc01bee4b402deb519faaa0395da9c37030108bac801bed4a019da820395da9c)) (W 0xd6a603fb03019301feabaf1ffdd301feb18e03e59d01b0b0fd52f3de01cf030405ef0fef8f04bffb7db79e42cbf601a9bfd84185ab01fd03200ac4fd01fec58101858f892a95eb01bc9c981ebc8077030316daf855fcd502fa89af130303028bfce8568aad18fd8465f1ce17036c14abce01adbdd33af9c122faef01c5b5d64f033d01acbbd801a9869e02fdfaf656c7aa390305020c02fe85bc03bcc202d49f924cff97170338028bbedc46d3a20ebabe03edf3d94b033202800300028bf09f55fde4148dd468d5c27ed5c03b030401022abcde07a0b51eebe854b2fb6b889e52d0e90288e9c301ef0361016a01040261010942838a01fede9f09d29d0286dbe71d0301a70180033c4003550205020a027a020102700203020f0212023a0201df0246026e7edaa82eabd502aaa0d9430343020541e0d903cbfa9d47bbf102bfd2069af437032c06e8ff03fcc2f91fc6b013030f020602020203eb0203840206c00203fb02190201a802160201f10201e002040202b140033b0201880101940200025d01feb2f33eb2f355d6ce17e9e803acb5e201b9032e02019e01276788b52ae99802f5e001add9ce019cbcd61f035501540200020a7ee69701d784f766875689ea57b9e127b2ed5f034402028a01fee1f402a197ce04a4923c9ad47ee4cb019703067ed7d201efed8020a39435babe0180d9d34db9fd6f0300010f7f84b4))) (B (B (B (W 0x8ae60197d1cc70dbd8038f03040280030c20aa865682c35e81ad01a9b5f853030001ad9aa001bd97f302d4818a23030042a0a056afa45eae8e01a9e2d901a30305020f01723f97e003b0ef04d1e701e090d73595ca1bbea702bd0300048003030fdcfc04b2af02f8a02dc1fd01e298c901c70300048103000480034102171fb3af01b69ec80df3b602e6e5830f030e0281030a028103240202020001988101febb9b01d6b2c201bbbbed708b8e03870311021809cbfc6ad3c86ad3c209a3ea038493f12f031002800329028103080281031a0281033b01d588a601e5eb900303080281030301810304048103000280035a02800307040301810300028103157f88a707bac570bee26b83fb38a6fb5b03041eeddd018593bb01adb1c469d9d9019ce68d01b303080181030102f2ec06d9d606d9b503a6c99202cc84d4018f0304048103020281031f048103150181030002800316028003000481030b028103030481030f0280032241dcff01ad8df976bd9e02d2c6f04b03001ffcdc55d5991795a80395c0bd02bafbff018f0314028103000181031c028003000480030104810316018003090181032b6a9a2aaec902ddcf69b9c501a5b38e019b0300018103030281030c028003050280030d0281033e0281037204800349025202810301cc02360281032b0281030402800303028003170281030a02800300028003030180) (W 0x6c02000200020002000200020002010200020302000203020302000200020602010218020002000215021b0201bc0202022329c78302fee8db01ac808531035e02100201028b95ce02d588cc01abb2f90b0312020502100228023c02020fbbcd01fed5f409b09b01ad99bd02cda6ed08c1f9770303ab0276025e025a0208178bcd038aee7b8cfd01adced8270301a4020f0119025c011720ca8501aaa7a9019ae1d43fbecf4cdeda0197031c020c020280015e0248088003290268022b0201af0212022a020229f581028bea92048fcd01fc888b33ef9a05c303080218022329eaac028bdfbd03faa301fc888b33d9f002e303010205020f0212020814c6d00185c19801bcebeb7fa48a198feb058703110205027f020102000206020002033ed9ed06d9f529c48b16c2c316f2c404f4edbd038f03029a29b0d5028ba5e601fecab301ff8f8039d19101ab030029e4a2028bd9b301fefe803a84de55033a01aaaefb3f86e201fa93c6150315020e01aab6963f8dfd01fa9ae1450333020a021d020608800313022808800300017a569a9c78ab028bd7de01aaa1c104f2be04febe019cbd9d05af0301aa02100ad49a54b4b83ee58a04cf8d3edff3029be7e301f9e9b403cf033c04fb9829eba73a93f201c9dd3a91a672b4db01c5f2fd61b5c3079f030354e5e702a7a2ac59f0b8128ef033030054c0fb3ef1cd3eecb6029bf4)) (W 0xc503e5fa02f3de9b02e9c3f402be03000107010b010d021202070235020301800340023d024e020a0216020102120203020a02410201b10216020502170200024d02010201c602ab9753ffe401a8a203d4f9d9028af6dc01a70302e90222020c0880032a01bd958a4f9532b88504bc8d912ca1b50593030029d1d3028bc7c403a6aca423031c0206020f020387043502710239018592f424a1c60491be02d6aff21703040234024a0201025102180235021402100f8de229f79f0185bbfd0a9de00985f701b39ff24eb0d77f03107ed0c00183adf10186d6bd38b8fc1703100447020201010118022a020c06dfdc02d5aebd41f6e91eaefa03dbe672f0830ca9f87f030101800367020a02c0f0f40196c5ea05031f011b021a018003018b0200020802500217022e02000201ea02477ed98058f047e5fc0fbed94e9d9c2a9ad202fdeeea02df030b02c09c7ec0ac01b0e6a301d1edcb01e69e9501858dce01af0348024401000280030d0f8b8714d2b903939df806d7ab0187030e0100019f9bba7eec8a34d0b4019df4d301b2a59d3e032b02440180033d020184026b027202337ee2b3018591807dc6e92ea4961d0308020188013b01160202020193021e0480031e02800319010186028003310480030017e4c302bbf7920193d2fc02e2b3860f034e048003083a9ab302a53f82a834a78e018fa0fd5881aa01d7030f0480)) (B (W 0x80d30183d4a0028c82d31aae975b030702040206020402050204020102080207020d027b0480032b028b81897eb5ca0197c7d43d9fe13ef6846df492019f0347020402050209020e02a4a7ad03f5b247cf8b0499f5cf530308010f028b96c87ecb9201fecb8a23dabe22fd9e7a95ca039b03057ed7be1ed7be228fdf028ba380029cd39f75030b0185c3c17f9de21f9de208d68f54ca971fdea11ac6984692ae05f703097eff8f29f4c001a9d7f10c80870686950185a4e11dcb9674e3c202ff032f01ff90e012ac9d54bcf755e8fc7ef89201b6030601fee29a489af7548eb155bab648acad01f6dd8502b70351048003050280031c0ffda37f98d72a81a401a9f1b90c808706b9a51df1c27589ee06bf0301cb020201d6f0874289fa72d3c3018ed0b017036c0480031e02200fcdd101fee8fd3ee8fd11d9d901a9c1e73fe9fd35b9e9018cd29504ff033a02031ec2f002c2f434c18b0fa7c805c99bc1028f032b020f026a021e02030200020f0880034404c3f30799a0019f8ca338f8cd01d7a193049e0301db020a0226020002019604800300088003030480030301060101010f010005d2981499eb24889b01b3a7ef028aa98601ebdf01cf030d1ed0ce0bf6e4298689028afbb20181c5ed73031601090254299b847fc5e9028b90ad0186036f020048b0ed7ff0957ce4cf43032d0217021a0201020018936b94d241c3) (W 0xd10218026401560100010708800302ba048003007f91b60591bd1f91a754e5f71487d903ffce20bbfd019ff4b503fd03110269011301fefd893efd8901e28ed33ffe8956030e021802018205c7dc01aa8cf101a4b5855e86c53fa48b01b603091f9eee01aac8900185e9810b939919ce980bab9928ceb425eef1079f03680795d54fac980ea3ce22d2c9028197d60196d1b17d03050480031302081080030810800303088003070200020f0a81f91080d31f8fcc08cfa002f2e1ec7fbbc508cc9a02fd030004d0840f96ee02cc9e0396f401b9dfe101d58cd93ed3e304fd030b0880030d0fc1d13bf401fedcbf029faefc0499fe02baf89002af03000200023c021207d0f87f9eaf018fd5d6018096c0019d9ca6048f0312059f9a0fa5850fa8a401c6bda202e8cc459201c4c7da08df032b023c1f99f30799ff06f0eb01da8e03a1e5d12f0303021f0480030002c1eae83de6f110c1d557e8950f030402c1eae83defe74286dd26b0be1b0331021334dac6049bba99019ec9c524919a47030003b0bf82028c90a54ebeae10bbe50187031754f5c242c5fa059b860c89ff05a78613f8d402879ed7059f030f025e01a9ecc843a25de69c5fa6a202b890b90387034e0224021602090480030d02040cb0c22ee9df01abf6d4289cba4b0300028003055f92da018fe041f2b702daebe20f0320020302055f948001918641f3dd02))))) (B (B (B (B (B (W 0xa3f6bc3d8bc6019703590180030906ccab7f87ff22f18410f9a6018092d803b3f2fe3f0301a1011301fee0fc60f41eefe903ac922bd8c80593aa3f0308020c1ea906dea401fedec423b8bb02c6f8a018a7dd01db03013ec3da01fec3fa0191acb72ffdad01e9ed970184e9bb02db03007ea5df47d9fd02d4c2b472fe8f01e8fb9c5b0301910203b104800300048003040180032d020702ebeaa05ef98a02f6931fa1ef2d036d01170280031b3f84852f85bc7f848154cb947e8fa34296ee01e703018402d2ae03fed2e80db2b901b494cd2586e101ab0301fa04800302fe01bebfcf3eb9d101feb9f10191a2ae2ff3a40184dfb201d703283ebab22ebbe902a48be861add5028b85f001c703028d3ef3ef01fef48f0191dccc30adc2018599d001ad030c0203b001acba01c9b8f3018af1e741a0c44703010b91cd119e48c5cd68cbe1028add8301e303028f0480036e02060215025303a4b901aa95b61f878902dc939b018b0302930880034d0480033504800314020f020b018003740157024a0280031a021102800301883ec7893ec7860294e29c02a497be1e0335020b02460132011702fca201f9ad11a9ad54968601a389a0028bc7e7019f032002000191d6a008bed901eac0e9018593a40f03050180030a6af18d01aaf8a5029288b008afa40185ff961f03290180031201858be229bfce55ef8d5db8e740b6bb3703) (W 0xf828e09f69a01e8d2b801aa9eb65390f503ee03023f98fa1f99d81581f0028bf68f358a9a29a8b501b703280214020102d7b2b03e9fd701f7f39306fe01b2c4df08b3d6019f030f0202020002050216048003000203021d02031483870abcc00aabc50497f49b01f987a05b0300020302087f9f7f829f56a3820fe5884de7e201d8dfeb3dd9c702ef031429b4dd7ed0c855f1ab0fb3b157a1a202fde3c25f03001494a73ee29d2ab2ce0793d12694fe02958ca801beabda01bf030e018003080201020202d4f5f9028be59803032102070205021e0280034701bebdf07ebfac55e08f0fa2954da4ef01a1b4ec5f031d0ed8d01edad00286d6f21986e201ffb9a363e0c4019f0302020002020203020001e9a68a1ed9920286d5b41985a40190f29b018f0303020a03d3bdf81ea0873bfeb735a1fa02a0b0ca01cb031602b9dab0029f9cff0198b48c07035101fcf7a3428ac502a092f702f7a401ee8e2f03021eabfd0184dac30480e8813dd1e147030904800302020b020b020202410490da04988ba601a9edd35df1dc02870318022a0481e2d93eccb90303080204021c020002150227028bdea554cfbc0181aa9f07030102020200022506ef94028bcca74cbdc70281c5e71703097ff4fc308a8101f596fc018a8f962ab6937fb3e352a0ce7f030001fef3fb01ffefbd1ea4ad13030c7ea6eb03ef83b401bfef800ba2ac)) (W 0x28103481eda84028bb7976ae19903ae9c17030e02800300028003181ee9e826f4a00eea97018598b2019d93d363f5e00189bf9601f7030b41034372af890184c5a001fe99e0018bbea64ad58611d6de3f030105adae7ec89d0ec68f0184f5ed4b9ff8018ab9d2289cba53f0e501ff03027ec5850ec2f70184f2d501d5d39a019defed53edcd03c7030502020ec9920184f8f03eca920184c19552b9b755dc9b19bb8f018fe98901ff030002800302020b020c02080204970231020183022a020d010a027d0202022b0201ab01fe9fa101c7ad08ec9a7fa09601e3bbcf3b0332048003317a92ad0294b809b9a55bd7fc31ef8909d8cc3f031e0206025b0257010801ff8aff13bfd9198fde0191cccb45efe73b0308020e01fed2c601a49bb1189eec01ff9fa60cf9ef3d030c1993a401a58fe9029eedb30703260103026c1f82eb60fad45ab9029d989e54c1cc3b03007ef0ea0b9ec30280f0ea519ce6018ee1922f030702c08603fecc8940dde773a3bb1b0323021402bf91f13380fc01c4fc8813030e02bee59601e3f0d901ccc3e938c5c82b03060180031b40030402097ef79d018c9df34bb4d312b6ab2703017eeceb11dade55fde6019ebfb95495b3018f03003ecfa4018bf7884b8de855e1ad128fc001d1aaad3f0318020202000203028003011ebdc82089962585d901ace3db0197f6f701a992f501af03000480)) (B (B (W 0x10480032a0200020901100110022a02000228048103000481032f0118022702110105011001260280030302810346028103190281033f04810300048103003f978618a9a201ff97a613888f27bee45ba7ae02d703020281030e028003010281031702810306048003000480037602140280033501450102010901290201c502fef1fb46ecd10eeef47595a80ef0f0670301ca0231020197025647908069ec0dced202bbb9f775bf8203cde9019f0320015919acff09dfde05d78f01ffd9a10acad10fb5c202afd5c603bd031509fd9a01d394f40692870280949915c9b004f1db57a29303bd03267ebbdd0de003ace5a501d1afff01a303150207048003220107010001140102010001fdb68f0ccce402fdb4f70d032101fcf4cb3eb8a20ccce42a899403dcef843d03104781ad5b990dbfff01d6d4973df7f86896a35f030401490153041501d2fac91a88fb01fef2e95bf7e8019503021aa4ca01ff8eb83f8aa85c93b72d030b013c01d89c8b01d2d5b206c9ca1ec9be39ddca018d8db516b1d17f03100201aa01fec2aa35d28d33e3935cfcf701b084d93703028e0201ff010401019302ba96ee0ebfa00482c3a235d0c73303018f025f012f7ecac202cabc5ac4da7acccb7ca2ee0184f09e3f030f040282019cabb23ebfd2028b8b8f06bfda6abc892a90c46c95db01df03090edad52695af01d6d3b355fcaa01da86d8) (W 0xd70289bc8c02a7031c020002000204020e020702220201020c0202020c0202d00244022d024902080248010b01fecbe53ecbc80288a9a40185032d0201020302101797b33f96dc029c9ecc01a3dce54b03000201020a178cef3f8c98029c948801a3c7dd2b0348021455ec9c5ecda501a0f901fd8ddd0d91028ba7bb3b9184039f030101311eb8d001acfcb729a2f40396dfad0184e7966aa1fa038f0313022802dbf0e3149ea101cbafd74280b234aaca028f0310020a022f011a03feb9d406b99213eea601cbafd741d0b709adb033cad401bf0301c3020c08800302022d020402120480037d012c0201c60280030039bced01feecc001cbafd74283c509e0be34b0f05f032902019a0201b03ee8e52eea9c7ee8e10fcec73eea9d149df002dbf0b412c1ab03bf0369020f7eeb9b2eecca01feeb9320b6df7eee8b29d5b101c892269ca803bf030301007f98e95f9bd820e4ad7f9bd92a82ff01f5e026c9f601bf0301fe02280200020280028003029a0101a5010612b38a01bee0ba1edabf02d5acf0018d9eb602ab030001090880033115858902ffa8cb48fadb04a180650305011d0133022f5ee7d341fbfd7ee4e401feead454b9a1049ee34dc78f02bf0301ac020396024102600eca900acabd3eca9102f0d7e501bbf3a93b030e0880031b010f21ed028bbf8e02dbe9be33e6ca12adc224f4f102eb0301c80201f301)) (W 0x32102800326018003380201b6021904800320026902018f02000201ec021002270201c6019ee001d898ec0bd7c201b2d2c367eddb3b030b01fed5d862a501d7dcb10bd7c201b1d9cd66f4e502f5032d0202ac038a927ef0e917af8402e6beab01d0f4dc7303060480030701ff81c1018e8e3f81b90bd7c201b2b19f02d1f067ccb705e70362048003200201aa7ee2b901d7e79e3ee0bd0bd7c241f7da01b1efa7678abf03f5030f7eeaee0ee8ea01d7efd33ee8f20bd7c242808f01b28091679ba905fb030201fed1d701d7d8b03ed1cf0bd7c241e8ec01b1d1cb66ece303db032154f98c01d7c5c93ebee801fec2e841d685729ed77b0301950201b30205fb15efbb01d886ee3f808d0bd7c201b2aec767c9df01eb03080202cb02c9917ec9a101c69c0493b6d2170301e404d9e03efdf67df33cfefa2ecfb002898e8001af030c022a0207026701d7fa923ef3b10bd7c2428ace01b2958f67b0a77b031802007eccce17af840184fb8802e5f5f50fd5b701d0aca67703018b02020200020c02300201bb0207021404800375020c01bed4d93ecedb2296ae01fecefb028babf01debc903b90301a1018cd70f94e33f8cdf08f6810182e8c101fa96e25f03510201020502020204138b1f938f01edbec81e9cb71fd3ce01d2aaa902dd03018602110201a102210200020102060203020002000208020102062eea8201fee8cb))) (B (B (B (W 0xf2a81281bc0185a3f554a8e201af0300028103050494980ee49501fee8b309d8b1018589fe40af9d01db031b0ee5833ee68301858aec40b08b01d1d7eb570300048103120480030a0481030902800301ba01800301fa027f0247048003010280030401800326010003ab81dd0afec51ebe9a19e18101e0c0b313c7e45f0300010803aaec980ae9801ea8d519cbbc01e0aaee13b29f3f031c048003080180030902800301b42ad08b1eff95019ea8eb02cbe5cd1fd6f60297031d5686ca7ee4e564d502be9ebd01858ab73faded03c7031a3f8fbf0fb73dfa019ec9b7028bdafd1fd6f6038f031f0201930480033e020002030200020a0eddb10386b514c5ee018ec6cf038ca8d170e5d25f03000185a33f85ab0cf0d901e2aa02b1ef800185ab8501be03020201ab0fa39301febed901e599f801ad82a258b88b04c5c25f0374010301262ac1ed1ef0f7019e8caf02cbc9911fd6f60197031e55f5be7ed3d902bdfca50184f9ab3faded01c703173f838831c3019eb0c9028bcec61fd6f6018f0362028003230218020c02100281032a021f02010223020d04800304028003050280031a04810300028103050281032c0280031306ea847eb7e626ce8102ffa99509abf43eb7d9298d8501fb03000280030a028103020281031004810301b1028003020281031003ca20cd831f83ce4fb0a1328d019eb1dd01e6afbf01f70301) (W 0x20f0201dd02080201a0020d02018702800366021a02016fbb20bb8f3eefc356939e02d5a39a5b032502020280031d04800321020d2f825ffb13d7c606a2bd29f39f03eabb36f1d27f03403f82917f828d12efb901aaac963f83c930cc2bc3c461aedf02ff030b06e2c601fee2e6019dcdc754b7cc41f9eb09d6e46d9c8001fe03130208020199020301fed6a402efca01ae3ed6874e8bc455f7f95ce8fc25baca01ff030901fed6de01e83ed6c114e69f6ef8ba55f8b347e9da01bf036c0280030d021502507ee4c902e4c301d4cbaf67a58515b1e41f032902581795b101e6e888028bd8e13e83e81e030002800301010f0101c814b7cf56a4b07f85bb039ff05885b201c2e4c801cf0356022c4defcd02baa50184ea807ebab501a9e3dc01ad81ec77eb9801fe030c02070208020802564da5c801eecbe5358ce5038bdf961703230101860180033d028003151eb6bf03e3d801acfaa60eb6bb02bc8cbe0aaaea0184e58501dba9b003df030001bed202dbefda06e884019dd38504e29b41ffa96da1be039f034f01051f94d37f94e3048ffe29febf0185c39d56b6c74f8adc01f703760228021c3ef9f078dce212e79843dce902b798d467030c048003040207020d0200020306ced954c0d503d690cb02dae5a101c5034f0480030002240101970230021e0106021d023e0201a20224021d02018f02280201e702180162)) (W 0x2030201022f02060101a77debbe7ec0967b9be55adb8601f089926703193f83be2ad5a754cacd7e8edc018ac3f9019e0301823ed6877bb1de01a9e4ae5af0ff01f09f8b11c4b63f03077ed3ca549ad27baf995aeeba01f09cc601ce0301ac024705dd923efab8158157bfce07ff892f030201018002410203020002010227021a0221024d02010238028be1d5169034cee401de8c3dc7bd02a703605483e101febcd13ebcd155e0ac01c5faf20184e2ab5c9bae03af030001b2bddb3efa9c569df70180cd8f5d96c45703650a919c05ecc99d0303650278428bd001fef8ff019cfa9b4cd3ff4b032d02000223022b048003053ef1ab039ce302bbf481019aa7e50287030c0e85a703bfa302bc96c1018cb3de0f0307020a0e888702bc99a1018cb2ae07031404800300020b18ab9e0287839673ca8d1303000f80fe0f868002c5a2c57ffa9a1b03060262021d0244020602120200023a03b8cd01febccc0ac1a60183c1cb0184e28d4087ab01e7031e02020201a306d7bc01fed7dc52f7b918a0f502c0b6855b0317024e0280031d020602100408021b020302000251021502800347020302510114010a020702010207021902dbe6d4028dafea03032202017f8a9e01d2e2f40284ee8e0b035c041a02130201b11fd48e0aec9c0293bdc7428af24b031b02610280031a016a020402000213021b021a55bcef7fec870497b0)) (B (B (W 0xd3b10297030a088003487ef8d00b88b56af4ff02d2949d33d684049b03140222088003160102b201640280032001040480030201dc939a0ae6e4019f849e41d69a2703000214021b020702090137022602004ce6e101ff9adc1a99cb569feb0b93f230d1e902e7030b020b03fecfa819cdf57bb30289d6bb2b0300021e048003000200020002010200020b020202030214020b021302357f80f44293d729f5b301a9d9d60c80870689df1dcdee74e69a02ff030e06eae101feb8d301d6b1b103c2a90282ac8501cb032c0203ca026f0209022601fed4d309a9fa089bac01d6cdb176e8ad7503030127026402110203028003070106011a021f0187822ad0c7468d9802b2fcd709d999308a9d02bd030955c8ee04d4ff9724fc8a01bced9f27031301a99bfe14a7ed0282d3ca01978798078aa53be6d46f030801edf33f98ca3596e168efb33683ca14969001c3a7c906af031707b1db09d4f47fad02bef4f472af873dee01db03018c04bdbc7f92e920dc926b8f9803a2c06ce8ea29efcc5690d607af0300010601fed8b441eb8701d6d1920481eb1ef8b468939e01d7031e20be9b40ffb97ff5e359e5c547034729d988419bcd018083ed0d978c018b032c0480030a020c0122020199010e0119088003020480031a022e12a4a514e19e3fd8b4019ab4ae1b036d2adb980190fd01d789fb1fb19d68cc87029b032260eddc2a) (W 0x5581bd09c5a83fea812cb8d90f03084ebf965692ee0ad6d940fbb26af4d201f2edb33f03242a94cb0fab97029fedc92e94ae01b9e1f03b030b01d7a3fc0fe89a2ed1b101ba9ef363030973999034fb9101858fb92eaad101b9f8933703001ff9c66aecf45dcbf402f4e6f91b0300568ffb20bd926bb0c05e8fc001b3f8ef3b032f011d55e8d52095ec6b899a5de89a019bf68901b3d1c97703060fdfbd35999452a2ec019cd3a101aa8ab4670320022901723ebea503d7dea101f4a1da03f7bd0f03000101947ef2f301aa9c9a01adbaaa1bacd501aaaea6370304ec020002180217010a017601030101d57f8b931f8b8f09e5db7f8d8f02e6855da9a86fed01d29bfc07bb0312088003393ee5a314)) (W 0x1b4f3f47c98963703100880031802fada9e079be525ff8301aadbf61b032b1f8fbd0a92a201b892e801c8d3e92d03321595ca4bb7c702d5a8fa1eb7bd72d5a002a19de201e70301013804800300020001acffde59c901fedde101a99e8d66dd07bfa86afb0185a1c503fb03000ef88554ccb503e9de5bb9db02ecb1b164a9f401db03140480030302030280030b028003000189f2b341ecb00d86ef759eb902a4d39910e1a05f03040880030e0480030801feffc904ace63effc93e8601e293d34080c904d3f426b0de05df0300048003190203d6023d0271020202038d02500280030e01bc93d602d5b9b903819601e3f90eb79c019195ad02bb0317021a022c011601250109048003480209026029f59301adb1827f8cf502c7a914bb920185e7c26f032d01d1a902c101fefee70ecbc6028d98ff4f82db01af031601120200078afa028badee519ea5230302010101ab9b01fed8d90e81eb028ccce30280e4f8018f031b02171ef2f942988154c7c47ef4f911fe974bead201adf0a526b89e03f7031502017f93c904beea0185dbdd26d3e56baf9973c4a101eb0308020b0101a8023502260201023a01125efbbb01b0a9b857f9a001aa99ae57cf9201b30306048003005eecb401b08baa57db9201aa99ae57c08b730344020f02050206023001220205026909d6f7028c90dc2cc7f522929b01c78feb790301a2012301)))) (B (B (B (B (W 0xd4ad04970333020902019329b4a702f7a25e8b02e8e1f704fc8302948d8402b703380212020c66a67ed9eb03cef28007abfa01bd9b990497035808800307020f018598d20ef2f0388fbb14dbad06faf801d284bc66b0ba02ef030501532a8af602b9fc6ab6c67fbafd01d183f90b9ed95487cf03af033202340201810223014c400301019ba7019c8c9c01e5ae950b031e0ec282069df402bcd3e45d84e301b08cc50197035903d29101acbb03dca001e4d1dd1703480180034c018003074003060edea903dfce0cee06c9d401baafbb0afe8801cfbfc97f032c0137012301160181030d0181030002bb8a019ecc8f03dc911dcfa82fa0fc03caa6d63f030b41030841031d41036f4103347eb4c9028afffe08b78a7edcd234b2ab72dcaa7d034c018103130200018103019841c8b801feb5e755d9aa02d3e09c0f031f40032409b91596ed6a859d419caa01eae3c602d1b4b83f030140030a020a01e682c44dcfcc019dccdc0289eebb0f031721030902ffaf0596840184a3f302b898b701cedfaa2f030441030401800301020740030f7f89db1f89d729b0ab04b992419eac01bdc2bb01d7030840030b028103000181030401800305018003004003667385b602d5db468f977ed5eb05b5b90180d7ec01afd0ce7f0329016502800302400308028103020181030802810300018003070181032240030616bcab03a3b1bb0b) (W 0xd5bc01af032a012001fecfdf54a0aa1ecbd809c0930eedb1019c9cde09d69101d286f94bc9cc03ff03181493eb5ed701bee09b5682ba4dc79a0295dfde01bb03230fe3c02a8d14e7dc02baa0f334d5f20198facf77030301fef6d31ef2cc07a4f909e78701e8b4925390f503d60304010402d595bb7ec2f3208ca82a94e037d9bb02838c8f01f60322010b014b01043fd355e3b67081cc0488bdb402a5962f032b0203020a0efaec02d5cda169b3e936ecf5019303010202010f01760ef701e5c92ae0e86bcec4028bdabd52d0e901d7034107ff54acdb02b9fa9401bbf4d64b030053f19602dbabd102b9becf02a0c701bafdcc2f032301018f021f02090111020d021001427f959c2ae78926c9b96bdb86018ad5db1692f701af037002452adba126bdd16bc3b601e1efd952d0e92f031101bec9b103f59255ebd04db0b00295c8f45b03001495ac02b9cec333b19203c492e129a8b52f031c01220280030214b4cb02b9ede214e0c90184f1b601f585b71f0339198b02ba8ba00198e4fc43030002dbbaea02b9cde81cf8980198a7c40f03151ebcb001879e028ae7940181b1cf470313028003090101f8023d01adc390019ccccf06a9bf01bcbbcc0f03330480030204800301a104800303028bcaa97ee329e98956a2c657d2bd5d9fe202d7030102800305023b02004fb9850ed7a202dd9dbf01bdc5c353030027b9be07)) (W 0xe6985f03250280030a0280034e01200480033c7ee4f7018fcffb0fc8d026cb9509d785129bdd3f0302011f0145015501029f0201d2020402220202f602320202ae01fefcc93efcc913cbf03ffdc97da9d0570315026f02800325020102020264020001d6bc8871ff0289d3b560cbb61703146bc734e088028bcad94dabef01adb1af02c70319088003346ab69b06c99e759292019cc3f502dbd8ea0197aca7019f0331022601d6b9ec6fe302e8cdcd01cce61703580207012306b9e90184f0aa0196fbd101a3e0d506c9e802fad79b3f031e021f02190212020902413ed7c402b7c3fc1498f234a0833fd8c46abcc25f035002800304026b026722bcb60184f3f502bd88a055e79f019a8cde3d03240262022b0feea8018ee4ef08c07f8bca0eaf8a01d3030005eb509101fed6a632d7c3530302023201fee78110e2b741fe96019e88ac4ccaca570301800480030555d9b437bf3eb7c7029df0a20f9da83fb8c702fdcdb902f703019004800379018eaef37ed2c801ad96ac4180834b0304020904800315010a010101717f95d31f95d3018ef28044921fd692019ed6cb770324048003700201d0020402050480031e020a021902140201b30274020002030200020c018edaef06febe7ec201fefede4295e30fb2d509f2dc7f030183020802fdd201ff81d601d78f917bfed841fe8b1f030204800304020302060216020302)) (B (B (W 0x3030280033b1eeece0eeeca01f6b419edc302d8b8b90189c48501af03490481030004800308010808800300088003080881030601fec5bf3ec5bf1ad93fc6bf03bbff8137030601ff8b8f04b5b30ea68b01f7e89a4703180480031308800301020f088003060281030a048103160480033b048103180281030a048103435f95c002be9a1a91ba11cbcb02d3cfe101a7032d048103221eef815feac102ef8533dbec0aaaf302c6ccd301e70302028103100480030102011791fc1f91dd1fed9855b5c301b1aaef37030d02180280031704810300028103080281031c028103050281030134c69201beb0b20282fcc601df9cd158d8cf5b031a01feeca2028aa6b53398ca0b03090281030e0288d20388cf1a87c07ee99002d3bbed37031d02010480033b021a0401020202030434020a0481030408810363088003001ef9e051d31fba9f02a3a6d202d39e9e018f03003edfe501fee08501e4bd02c1cc018eddbf02948ac3038f033c020202000b96dc0f96af04a3d001d2d9a801dcd0f155c18f0397031c0215020005998106e48617ce916aadba01fed9fd019703000113020f0210020002070202020f02110204021c020107edea6cbfaf0280f5fb01cb99d90f030f65af14a5c43ee5b75ac903adc0ce019c93ec03cb03130881030f08810300028003290280033c08800305021f02800305020302800302020102800303) (W 0xa240ba8e059b030b0185c3a901aabb837f95d040e3bc1cd8fe01b3030e0107010101c798be01ff9cf83aa3d60291035f028be48862c901ff88d566dcbe7103018c7f97fb0395f901aafffa019892cf02a30303012c021d14cbe816f20f97921fb792028295a57ddaaa03c7030201ecb10195e70192add31bf5b0558bd4019cdad9058f03000386d402ed9e0296d59a09c7d10f89ad02b9f78202af035b0101f202020206020008800313021502000185a698299ef208c7c92fd99b0280f8bf40c6ab02af03350101820200020302d5bcb2028bccfe1eedcb158ff701e6e702c703120208010301000209020b0103020402000107020741fbf621f0b90188abe529031202000e94028bedcb68bcaf0182adf001c303020201010a021302100185aea546cde401acc4df0290d7c9530308020310a2eb4495f202b998cd230302021b07b7ba02cdfe68a350bec92fbe9102dba1f202cf0306021f14dbfa0fce9903a18d61b9ea038783c901c703273af6219e8b0188abe501c4f5ad01d3e1c402c7030a01043fd0b853829602b288b17db88d0283d39306aef102db03290bbb9353cbb40efb9901acbdf90283d39301ab031f078def02dbaad31fefe77dd9c701870309059dbb019beb0192bba31bf5b004d99301e49cf65f033001ee83fa03fea3ae5bf0f404d4f91b0304569af401feeaf20191d7b14e91f822c3fb3703083287)) (W 0x7ee8af6ec7be10f8dc029f0360024f02120edcac3ed6d202d5aae53fd7d20182b4de3fb2ca3f031a3ecc9d02d5a0b001a5f8a30d030e02000f92df0192e154e7e30cc78134fdea0185e2c0019cd7d302fb0358021f7f87bf028187bf019fcec20d031902240226024c01096e920484d22284da6aa1ad3faed241e3e2019c989d01df03190588f17e9db47ea2c101daeaed0497f04f03170480034104800303119cfd01fee0df54b5c502e4c301c3ac8e019ca5b502e703010200088003120202c70198dbbb6588da7d8d02c9c317035b022703b0bdb60184f2936bacaa4303018b02018a01360201e00480030102703eff8e0ee7d303c0cb9b2a0313021e020702000106023a024808800332010401fee1a03ee1a051cff805f78920c1a60288d7f001af0307013f0480030308800307016002018202227eb5dd5dd8d15f98d703cfa6e94b0303026f1f83ee7f85ee5e8ad36fe501adaa8101a2e7ff02eb0307010801d7dfd70185a386148de427bfd70195f8844b939c7d03050ee2be01d7e9a70185acd62df7b4018fd3c844eee07d03000180031c01010ee39301d7e9fc0185adab14988954fd87019682a91deab67f03130258020b3eccf90185978902d59bea53eef969b0e81ecc807b03083f88e60185d2f614bdd427efc70196a7f402e0ca4bc38c01f703050f91b33f91bb0185dbcb2fc7e8018ee0fd02f1f443fc95))) (B (B (B (W 0xaed39261f447030402000204020802d1c214b9f301b19b01bda4b401b0aba93b0312018103060202028003010181030d0280031d0281031401fed7bf3ed7b706d7c72aa8a96199f822aaf315aef502e3bfda06f7036b0281033d048003019d02632ab1e83ee0f63ee2ae2addd501bdc39b02d2ecc2069b030204810307016701fedf8c05af9902deeb01fee4eb0498fa01aed28b01db8b06d6f803df032801bedcdc55fd917edbac589fb97ede9c56d4eb01f3032704810301010301320267020801337e81ce4b56a2c001d5f8e441d8800387030b02030480032904810305048003150280031a028103000480030402810301a70fd7b13ef4d201fef4f21ef5b03fa39e019ccd9a01d7031001febcef02bcce01fec2ce01aeafee5303140281032e1ee6d04be6c01de4ff26c8e20180c19502d2f7fe5f035f022c020a3eccf501fecd951ecdd314cba612bdfe02aa80bc72bcae02df030061fde93e8dd87e90d001a085b402efa7dd37033001800357011404810316011c0185b509f9cd35a10183ebd15e8bc157cefc7703460fc9c312c2a069c7f57fe5e8018b030035da01fea99b1286c868d0c57faa905b030920c89d01d5fa99028180e743032003848201d5d2a50280eced430303d7028003021ed59a0ed5964dcafd4fd4c41badaa19d48f03b1e5f701bf03033f8e801f8df9019cf9c74dafe1358bea0f9e88019f03) (W 0x6c3e21ec3d603af94c901e0c5ef528def019f0311020502000233088003070480030102020210059de501939eb707a3de22efb81b9cc30298f793099703200ed1e73d84a702dd8ac902b8ad9e0f0306020c02010213011d04e9bc01ad8d9703af9ffd06c9bc01c486c65d032b021f088003010480030e08800302f708800301bd0101cc020c3ee9bd0fcfb614e401fee9dd01adada634aba001cbe39c07a70302b1010602d5c0a63eeddc01a6bed12abece17a2d62787c202d70301c202050208020c02410205020f02140275088003160221020004800300020187020e0225022002390b8cf00cc104fda93f8cc454e18e0284adf301f50341020292022202300204020202019f0280030804800301bb0100011a0ed5ac0ad5d902d5aa02f2e6f90191a7e502a9dfba01d7030f54ab8356b63ed6be1282f804cda1b402ea031004050ec4a40ac4d102f2d5f1019185d502a9ceb26703530235088003380200021802777f96b90dd3d807ccb902bbbad00f037d023e0227021a0201021e020e02040880031e02370201021b02020201020002130201c52a86c9548a9c16b6ae35cf03febdd701a29c8803e9037114bafc6acf8814bb8137879001fcb1a84f03010105020902330201890280034014c0f70198a7d70297fdcd49ddee0a80821f030609d2f70af8dd02f3848901ddeacc1b032108800320011e3ecec102d59ff5)) (W 0x8e01060278011d7ef68801ac92a93fb6c27393c055034d021b02800311010b0480037008800301a201020105088003000101990201a3011a010f0101920201a8010101abe3d57eef8e019cc0844281ee4becf267036602010210028bdbd201908c3f909429eab24df8cf33d88202ed03010ee3f906e3f701abf0da02ba868301cee08a02ad0356568b9076da7ef6e001859cbc40c1da01cb03003eb6e503c4adbb5481f901aca1ac270331020402020102028003200180030802427edad714a99b7ce801aae1a50190ebe73b032c027702230217013d0480032b024e014301feb5b954efc553fee5019c869e028b80dd67b08501dd034002d8c2e102b8d9dc3298c10c87d02b037b020102220102010a020102d8ed850e87c376a5d129031202d8a6fe0ac3e002b7d502b5eac178dda65703020480034a02250480030813be13b2a1028a98e001edd0da6303107d8903dcb8458fe4069fa003d0cdf63b0303020f02767ed2d001abc7960bc2ff02a8d28511814f0301900280033f016a022502800309010d04800306022b016802029102130180035c0112025a1ee3da1602a0c0cc36effd08b9dc02fad0a402af03013ec3c804c2f9c26ddff912ec8d0187030602000b02ba88dd01a7d79b02ead50386b901bc91dd5f0304020802010201020302090237021401087ed0c504c393ac0ee0c51385f76bf5e3048f0334021801)) (B (W 0xf2af4aa21fb2ee028bbdf1019eb3a702af033102320211021c0135011f021c02000202025d0203020702360faf1f8fb354bbe839e0a562fcba01eac3a601af032b03fec89753f48c3998c961ed822b0305020e048003216281a603fe88e101d48bb14e89f61b033901c6b0ad3ebea2029b898a01ee893fbfa201b2e2d8770320018003050ed0886acbcc1ef08803c38e9717034b7f89df03a0f201a9e0d0019ea9964cebb401ad03090480032602d3efb702d3e2fe41d0be0183a2c61b03070480032a048003180f95c601a9eebb019eb78120defe02f7987d8ee602b7032904800301ec020302800301be0497c402d3edf102bcfefd019a83bb4d034102200280030501b5c5dc0183d89c0280d89a01b4b7de018703084da7ff038ab9c0030306021502ecceb509defb0193a3d225030409d1b302d3cca102bcddad0199e1eb4d0315021602323efc8950e7b702859ac70185a1ea21acc105aca15f031b028bc8e401e2e1c505030104800332020e023e0480030801ff88d11f84ca38978671f7834297ba37a2f303ad03490122028003017edde4028ba9a601e2a2c913035202800301950206014e02723ee18b55f39402f8bcb61baed31b0372028003000480037f0280035602090280030302800320028003160201021b08e89d3e92d901d68bd401feabb701cadea32f032702800340024702180180030f048003380480) (W 0x82a10187031e04bf900385e8319101bdcbdd018086e9019bd0ca01b70324021a02297f85a401dbee0385a85e8db701e9a601adabb301a3dac803eb03018001bee4a57edeb609b8f012b5fc0697ac0199b0ea01a38cd501f703019101bf889701ff82b914b7ad1f82f717a4e208eebe01bb030a02027ec1c601a9eaed01fec7b601bec175d2ae0180c3c73f033f022e028003063effe301ff808314b4f7019fc2b469c88101e50301837ecdf401a9f79b01fed3e401c79ef94db09f75030602800310025302180201f60280030602000222022d0480030601eacc06edc238b1a9049ae60283fff30f9baf0280efc3019bf1ac05df030006caef03f8930288a9d34787b20280ccf001d3ddaf02af030001dbf806deee38a2d5048c920283f19f0f8cdb0280e0ef019be2d802ff030020d9942cad8b04b4931bd2a7028188f001a8a8a402b70304020206b8e103e685028897c546e3960280bae201d3b99301af031204800303048003000280030902030211020c01510106025b020c021002000edd8b01aa86c002a9e799510353014908d5fe02d5bcc501d3ddcd04e3ed02fbd555be9f01bb0316022f0201f67edecd3edcd10185a6e101aa85e754f6bd22b88268c8d46ee1841de3ec03ff034129b6f83eccd7018596e701fed0d754e6c322a88868b8da6ed18a1dd3f203ff0302ad0201970202d708800316088003030383c4)))))) (B (B (B (B (B (B (W 0x232931ea5b853eccd7fa2e501accbcb01bcccb003a1f301ef03021e90d0028af08c53d7e54edd01acb6e33b033a02d5fb3ebcc501a9caf002db88ec270303028003018401030480032e0480030101010280037b0280031a048003070280036e6dd927e68403afe0fe070319028003090280031b02143ef9bc0fdfb501fef9dc08d6cb54b993018eabc426ddbc01ef030702e09401858fef7ee0a4019de8ed04e4aa01d6aaa101b703320219020412afeb01d7f0bf03033c01fed0f053bee073d1b901d98bb1018703003eb6cc3fb7cc02bdb8bc02c1919927030702050184e4802997ec3fd9cd0195dca301d2a7e20bea6f0320015409dbc51f82d37f82e3019eafee0185b19d38a4df2e85d3209b9903f7030102800302048003040280030a0200022302080480030029bae17ed7991ed7997ec19b1f97d802d8b2a934c9d801bf030c02010201c71ee5ae07989e54acc102859eb601beb0a7018088d35f0300023e02100104011102003ecdcf1bddcf7ecdcb019dc5d702b99ad134c08a01bb034b0fd0e202d8bbf532e7cb4303000f97b701fee5be02d7c99f32aea00187031020a4f70481b78f2ea9d4019593c4028703132092b4048192892e97910194eebe018703110205020b2982c87be6b81b97e701f8f09d69cfbc1f0329020042929e0280fcfb01aba8f318f9a10f03020280030502020203020c01859ffb54c3) (W 0x187032e0480030a011f02019429c2a263c19720a6df039e85926bc8954f030c428f8829ddaf02ada1c56bfeaf63030002160201a6021301d1d4a1109dfe0183fd8601c9d1a465030a0207022c010d01aa98c209ec842eb4ce42939005a29001f693d901ee030004800300011802060480031902190206020254a08506d1db02c89bea7cdfb02e030e0230024b020b0880032702160480036e025002800316020c01003eb497149d8d02b9d6a402d4edc533c0d40198b08001af0304048003040480032902020f8ee71491e402b9cafb02d4e29c33aa820198a4d76f031302210101015a0241021401010101a23ec3b3299df82b8ad122cfb001c584ad37030b0180036a013c018003018d3dfbe003c6ffcd3484e907033b011b06f0e5028bc5c60280eab4070340025f020002010201010201ff839f01aaf6b856fd8d01b88a0387831f03020106010a01feecd21ec29b01e384914283d719c6df1f0323020b02010207021b0201bf29ee8a5eb1860acfe1019edd9d2d033201fdbaf902e492e41ec8f14b8c9b4d030f7f82987cfad703809c1589cb20cdda019cd38e7abcf901848a01ff0316010701fea48202b9c5ef01ace7cb01989fcb5903010109048003040480037f0129010f048003090214020a021602180280032e02d5a7bd1ed8d601e0daef430353024a0105010401127f88ff54dcd33fc9b940c5a32b03581e)) (W 0x302028003000181030e7f82e10cd19b1f82dd20ceab01ada8f01bd1da01a9d88a02ef03040a88e90c9fd01ed1921aeec401e0b5e46b03060c8ab31ebbf52087c301ace2881ac48a01e0b5e401af030d02810313088103060481031701ff93921ab086019fdf3f938a1285dc58c7fc27b8fa01bf030801fef1811a8df57dce3ef0f911e3cb58a5eb2796e901aff7db02ff0328048003010202e00f85fa028187fa01c689ed0b03110202020302030205019a06d1893ed181298703c2d5b402d793bb01b70300020406bfc83ebfc017c603c2c3f302d6f1d3370308020a010101040102024f1ed3c20ca280028bb0e401e786c373d8a101ad03191ebefe0c8dbc028b9ca001e6f1ff73af995d03060480034b01fec59d658e01e5a0bc028ba29258becf04cc863f03220f94e43f94ec018f9ec31287be42ac893cb7ae58c9de27badc02ff035501fecaa61ec69f02dfd87ec6af029ed9dc71f3fe2bc38801c9e302ff0300048003360383fa7eead1029efdfe73f9ac2a869e03cf913f030a10ef8d3eedf407a0e701feee9401eaa4bd548cbc09d08703bd0301c20105028003070122010002b6be7e9d95029eb0c2019ce4d201d589b10193dfd377036803feceed02e887019dc7e438a4df01a9030f0114012a7ebca303febce36cc2ed01ecbb019fa1d167035701feb28301aaafe22493b00184dcc601b197f04ef9ec7b0342)) (B (B (W 0x1f0301dc14b48801fecfcf01ff99b801c5a2e14b03018102dd83fb01bc9baf03031d028af7bd0eac982bf801d6a4f655cded01d9d89b019f033d0255021e027502360201840480035401800300020702030212022e0201028003007f89c91f89c9019cf5ad02b9b638881fca880195e1c67f0341010001810319011a01800301a401547885428af83ef88d02c29df905d7e801d58c0198f2a602bf034a02800303ca011e015904800300010301077f98f627a39e56bada42abd612e2ad018ead833f03222ab4f03ee3fe7ee3fa019f8ddd028bafbc4d8a990397034e02800306020b01aaf37ecdf234cc9102cdec0397e58801caee02db0301ee3ecdee1f8ded3f8db5029c95a510a2dc5b030a020502172ab7f520b0b41ee6ff019f90e24d8d9e02d2f8dc02db030604800319012e012504019604800301048103000281030302810300028103000281034c0280030041f3d206e0e001d6d9f454e4e30ad4ea03a986a502af030d04810308048003206ad5f22984a201bd88e607030004800301028103000481030001d6e6de54feb702fa91cc07030002810300048103090281030002800329028003000281031d7ec78504b8d6e65de7d40703030210048003573ebbd30fa0ad01febbf34ed0c401acffbc25cee2029cee9503b7030006d3bf7ea1a226abca03fea9a155c38611ead9018cbddb01bf034b0201b60101a601) (W 0x901680101dc0780a301a4803ecdb12e9eeb55efa32efeed0493bf95069f030b0104029ab001aac6bf3dc0f202819fa7048e030102190ae6ac1a859e3b80db03e7e3a101a393c108c703080202021502380112010120cbc64ac5ac01fefffe5ee3e950ffc202a703230880030c0596a502d5eec307d88406c0a301c7fbd7088f0309020117dd03b5d6018ef6f502b9a1f153032202241cfb03c092039cfb018ef6f502b9a78f01b30300020013fb03ae92018ef6f502b99e8f5303000880032e08f60388f601928efd02b9938a4b03020191f79502b9849803030b03a60383a6019283dd02b98dba4b03670880031002330209023101050121020502018e0785e201fed38d3ed2f02ea4aa55f4e22f84ac0288b7f4069f0301b50201ac29aafb01ad84bd41d7fb7ec0e201fec6d201bddd0180c2e34da38d03df0301f701fee48501fee9e454b8b101e0ef20afb64dc69f029f030202240480031902441785ea039d8c01faa6fc64839620e8de49ffcf02cf032116fdc20394e401fa9ed463faee20e0b649f7a702cf030201e59301ff8ee134bedc0581b04f80d620da930193f1a901df030103e0df779a0497e103feeafd67adf302eabd37eeb103bd0308018bbb04ac826ac0f20bc69a019fc4e602a780f402cf03150480031d020f02b99aa81fdce924d2cd0281f2f901fe90d27c031201030214020001fecbc73ecbc77e)) (W 0x3ee8cb0fceac08add90288e39d02cf03140200020a020b020202010880036902170480030e0208022302270197d9a80196962ee7d3018fe7963eedf22f03019c016202019b0214020b0480030002310210021b048003203ed4a91ed4a2558ecc16bcff028bb1b50193d4830182f1ce02ef03070228020402000209021a021e020002010212020c0276020102450202028003040221028003267ed0a101cd9c0493c4d2070301e402050204021601bea498029e9a7e9eaa0491a80492e0e401c70330023a02260263022b020002ef957ed5ec17af8402e688b10fe7f301d0bee202d7031a0220026f0209020e027604800312028003593ef5d1019bd7c502b4a6be349cc8270310028bca811eecdf1eed9b01e694e47cb3cd01cb03018c01ff88a9039ddb7f84b206868903bc9310c4ff01e2c4e903b70302a33efafc02ff86f47efaf80fe0de01c98415dac0039b0321020401bf8d830787840185b5d71ba7f001b583ea01ab030702060205021302220271021602060150011d02090205020b0226024f020f024d03b5851f9bcc079bdb1bcb1784a9739ebc17b4aa0289c9b205df036802140215020c021703fecbd53ec3d501a2b6e10b03050103011103fedc9a2a9dd73ed49a01a2d7eb1b030801feff9814dff61efb9801e0fdb150ce8b370308010701ff83e914e4c71effe901e182823a8ac71f0304011a01fef78014))) (B (B (B (W 0xff3a70f8ecd27a4f601add2b64eb2ba01a8f5987703029c048003061efca23efca001b283ff2792c901adc0894e8de001bb0365010a01180104013b023002373eee827eedfe019fd79e1cbd028bb9c001ad03110280036b02000214024702018c1efea84faafb4dda9a50ccf7028bc9ea3b0301a72ab0943edfa27edf9e4f8bf13ffaff5dedfe028baae012e9b403df03033ebcae7ebcaa4ee8fd3fd88b5dcb8a028b87ec01e5d38403b703127eb4fa1eb4fa4ee1cd02dbbccd028b80bc1294ec5f030002113ef2bb09c7de4f9f8a408e9820f65e8197028bbdf901df0353028003000280036b02300230024e0481037402810329020a0480036104810322088003020881032c78c60ef8c40280fac401abe2c8330304048103083ecaa74aa41eeac401cb95f103cec9ba01a70315088003030480032f3f84c80f84c8279af126b2c101adc8b127ebef0185aaa92ff5d902ff03013ea6d64ed3a53fc2b302dbaea55db5b2028af29401be035e021e0280030301800350011702310181030a020c02810316400319021102190480030a021002110202027701126dd24280c53eedda53b3ee01cad902da9da60cc1b701ef030020bbbb1ef286289e8402dbf9d901adc0f705978d01cf03330157021b02060202020620cd9e01d682c601a5ab9413030f020314a0b41eb7fb029f87c503fb8de40293030102101ed895029fc7f9) (W 0x209020e02050231040e012f020802090214026101320280036902650109014a01020101a10208010002130ec69701a9efbe01fecab512a0a50798c02d8de901d9caf803cf036a54cbd701b9a192019cc8906cc5bc17035601092ea9bf02e2e50492a064f6c94b0333011e0db801add4fd04bac3019cdebc78bea94f030203d3c555ca830582d88e56f9fa4b03120206024b01040147010b0280033e01a9f8df3ed09226f3d002dbd6a952a4d93703003eb5c7548acb1eb6a502b9d7d401acf9b00198b1b001b70305020301020201020002030218020002150200020c022e0206021f023301170ee88f02d5cdb125abf038c6891b03007f98ce54edc402ceb401cc86d20ecf8a028f0307020d0107010802800305024002250880030501210104ac010e013402000201c90214020e70c6f83ed6fa01fed79a1ed7d809b1c11ad7de01ad9ae30181c68703fe03019802180104012e0203012e02019c04800300020c02170184f2cc2884fa41dbfc02daa1b901ff9bf6018f03223ef1bc02dbf98a23a68f0ef1b4018194e015cbc603d3030270a3c51f8f8819afa701f1bacc0498a45b0304913f8aa1018a9e54deeb1faabe01a7d2fc1f03780232020602020213020d0201020d020e02000f819c01ef87b701aaaab474a08e0f0301e301570201b4039eff56a7dd01b1cb01ec8298128fd701c49ce602ee0300014703ab8590)) (W 0x985bd4b40f03013ef1cc1f9129d49633dfdb0185a0b840b1d16f031b026f74bff601c6bf0ce58903b6f4f4470315022e018003000203020540037f20a7cf10efb802dbe5ed01a0f2a759030640036a0180033d64add601accb8128eae101e8f49302df9acf1f03010157018003080280031902800301911e9dca01f0b425ffdc028ae98c02e689df37036e02800301e201190202af02000270028003050202a70273018003019209c99801fe92bf1e92fd01fd9ed301afc3c81f0303020040030201fed2f501b78afa1eb1d050d7c42703011aa93e9b9f3ce3a101a3aa8f048ed2ed670301021c3eb8fe02d1c5ca5bea8f0184dedf0f03190217020002350202021802030206020302210211021101800300025501fda38c348aec038fd09012929a270302027802270205b802040201cd02210203027b01001fe6de0bf1825ea2d00184f7f1019df9e51f0355020c0201020c0201d90200026502010201c5020801febed602d88401fec2ce1480fc03f8e401d7b6d531ba9801fb030401fef4df14b78504aeed01d7ecde31f0a1019b032606ffe129d1d109c1a003b0bd8364c4893b030002019909b0c701fed3b37890c15e84f901ab8dbe5b034602040201b7024b020902080200021d02120211020f018003030202040602010214020a020d0204023f0208025d02030227020602ffc90effc30ef185028bdcd5028181c3)) (B (B (W 0x93ea2487e00281a6ea3eb5f73d030801051aaeb8148e7989cc1ab302ae80d104a2a001b703030880030302031aa49f09f57d97ba109a02a9deb176031e018b9b3fed9401bf8f01808c980ed69b029d030f010b013104800337020402000786ac0bafbd04838a9f178ac2028d031502160201020a02010208011301067f8ef701d2cace7bc4d923030834c9970d969102d3fcdb019dd7e902ccd1b818f9da77031a14a0d547c9d501cefe9a06e9a10af6aa3fb6875f0314020402341ccec77efe840cbdbb54aaac018180850184c1de770301018003080180035002019502300184cbd939c79e34a4960494b5a22d0301820200428bde1cc9c031a9bc01a9d1de02fcf101f2cf8201b703010245021b0180035c020a16eb911eebbb01feeb995e8201b083a53d033d4da3c404cc8ef9030301940185988d01bdb6f228baf60a93f904b69960ba842cbcf201f703590480030407b6fb1fd49401d7dbea559dd42cbcfe028f030604800301a301a9cea801859b9902f5bf028ac2c747b95a97d101bb030f02130efdc007afec3efec21ac78403d885993b03130104020545fc47fb8a0185878622c4e27fbab276ee8901db03260240022c7efe950cbdcc54aabd55d6c22fd2d6018598df5d9eac01ef0312021401eb99e332c6f416d3038ef0910f034c018003060180030e02130234020313d5f7028af6ae55bdf303f3a1c5018b) (W 0x9abc06ea9601bbf0db01dfda03a4b7f701db030007a9e67ef6fa29e1ac09eba56bbee606c1ef0292baeb7cf19c02ff031702dcfc01858cd77edd8c29c7bf0288f18a1cc1a80180df8d01df030c048003470179021801018c01e8f6f702d588dd01ecd7aa1d89e647033a03819e3ee7e8149d8106efa001bbf5e501dfda03a4b7f702fb03028b012b022401057ef4bd29def00284f2ab01f1b820eee90180f6be3f03029402800330025c0180030b011a01f3d79d02a5c8a1579bfb16032d023402200201d0019ca16bd2f61f8fc601e6947f91c601ecd101f28f01bcaebd3194b103ff032e02270880030004800301aa5f92a97f91cb1f91cb29fbf42ae3b801aaabb601db033b027708800304020c02500120028befa80f8ff3018ffa038ff907a69a40f9d873a4b802df031201a2bddf1aea8a03fedbae33efaa0adcf91f030c010b0200018a8d01bf8bd142a1fa3f8a9554dee856adf02bb1eb03cf033702018b02011ee7ee51c0a60398b5e331036d027a043302c9abdf06c9fb01e88de537c8b801bbd5b3028f030c04800301a7020b022b024c020b0201eb0f8adb01e1a7078ad90185b9ac02809db91ed2a903d3032b0480033c020020d2b007e1fb01aac78d0180a0d90180b39057030720c8e007d8ab01aabdbd0180978901809ff037034302000228020002090201020006dbb101858a8401fedbd10191b8ef1bf5)) (W 0x2c022901ada4f701bdc1ff7ffd8b35fbcc018b0310020102800302020602003ef3ba0389c74f840ae7e10affe103cfe2ba01e7030c02073eff8254d3d529c88e3dbf01e292c54beade26b09703bd030a03fed6f709b9a8098df901ca98c74703030200024629c09001fed5f701859fff01b6bf984afdc11ddd8a01e7030901307ec2db028bd6fa0280baf93cd1916303050283e1c17ea6ac028bbacb03d3bf3cb4e23d0301e301800301022d0480031303fec6ea06c6a801a9efc202caac1dc3ab01b503000180030a01d1dd8f7eefb73eefaa05b7b21f8fc703e1a25cbad801f7030878f63ef8fe3ff9fe01c2ac80028987ac01cb032001feb1b72083db0283ecb85485e30182b08a750300024303feab9641cfdf01a9d3ee02aed857cf826e0323010e01463ef78001feedd901a3bfa701830302027a028c948229e9fa3eece14db19d2b03420202028c92a229e89a198d814cdea447030741ee9b0dadcd01fec9b001a9f2aa47cfc60286c6f803b5033a0207027c02087e9cd2028bb0f103c9e501a5c58e01ffeee73cab8801eb03247ee4a502e4a94289a901aa8bd904b3be01ad8ab401b996c40ea7ee03ef031b7db701d7aaf81ea4900ea4bf028bb8bf019ccdfb63b0883cb2d601ff030202800300010201d7d1cc0ecb93028bdf9329b4d0019cf4cf63d6dc3cd9aa02f70300078ff00185d9f014c4ce0196aeee65a2)))) (B (B (B (B (W 0xb4b441cf84018cf3df2f031301fee1fc01d2dcae03de8e2a9dc136e59045c1b401af030441031340031f5e8ac41fd39b29dbd33ef39f04bc81ab37031e028003000181032501800320026e7ef9f455efbe5f96d601bdf59f3e80bf019703510204024701104003080222018103241edfe5028fd21fa0a4028baba702bce3fa1f03370104028003167ea28421f401bea3b87afdd35abcf401efeb806f0301c227e001bea9a43ea7e80587c355cbc30283f5f80295a8e701bf0341038dd31cd9d87f8de30ccd9a01add59a0ce8b578dfff01bf0301a4048003293ee39f7ee39b20acd004acf702bacdc169f4c501bb031d04800301eb018103020181031b0180031419e9da5aee41ede13edaf605bad13fdbf602bddce6749b9801ff032006ffc938e5883ecd9e02869c8001aaa3d738b2be01dd03130206020b2082980f81af068ae103b7c18c3303030201c60201022302800324021e02020203021c010e7eccb92095ee1eccb909f7fa2a9ea62af6a279b7ee02b4d4fb01ff0301bc41df847ecca102a3e885018cd5be1ae4a501a7033601fecdda41e0c53ecdda75b3b93fceda019495e628c1ef7f032701210481030b0180030f0481030004810331028103090180030b040707c49605b4e9bc01afd7b7070301018103000281030e016d0201a801800301a0010901237ec09e09bfc92ba2863ec09101d6b98c0eeae867fb) (W 0x88cd019be4da01ae88d75ee2e101a703090ee49402ddb7a301bdc5c313034406f49e04cce302ba96aa01f4858318bdd71ea5b301af0300149ad02ab7ae2699de02959188028bb1832d9c875f031b020601fec29b55e5f64daad60295c39a4de6882f03100480030204800301cb020402018d015c5fe6bf2aa78c02c3c08151a3d00f0302024401019202000207020102080180035c0245021102240174048003097ebbe629a5fc55dfb901d7d8d90295bcdd01a5a1d302b70301028bbabb7eef855692d84dd7b825adee01cb03000211021f02000201973f81bf2ad3a826b5d86bb3c401e1dfe752d0e902af03000126021201fefaea019ccbcf4bf8bc23030c01fee2c701ada9ed019cb3ac64a84be099018f03019f0100010c017a025701beda833ed8c755fca24dc1820295d9c66b037704800302020008800300088003010480030101feeb9c54bfc8019cbc810bf3dc01bc9ab067030e025909f2846af3f419e2f00285032a02140201b5023001420102cf0100010501280201023b02040207020701350110020501110100014901010880030298020e02130201b30222020b020e29c7cd1eddab03afceca01e0dfc4018b034f020d0122011c028003040480034b024b020c024a02230201ca02003e9aad54e1a00ee7c41facf301a7d5c5370318024f47a001c5a7af01edeca0070300088003236d8674c89702a7a350)) (W 0x4020502111edde01ee5d87ee1aa03e2e8f00f032e0189c73eea92088dd4029ea593038fd0f92f0304020202070215020402270203020102010214048003363ed1ee02e2f69901ffa9d57dfcf60f032c07ccf63ed0940184fddd7fd0947f8fa4019b034631f43fa3990185d0e20180a3990180b5ae5b030428c33f99e80185c7b1018099e80180a2cc3b031f10b3b97eb9f5028b95870280b9f50280d1e4029b030858ae1ed4f41edcec03e2e084170308020202027f8cba1f8cf442a3d93fccf43f91a63b032a02280205022c026f020702010200021a02080208020702067ef5970185a1df25cedc0281c8b3018703030217040b021f010206cdb4029e869658f3937dbbc201f8cfc10191ace43f030401150880030f029df4a910eba601c59fd43cace402c0cda91f0304010d021d01fedcc3028bb5d34d81e31303090ecbf70ecff3029e86b6028baae8118fc001f0d1bf3f0300020002010216028003070206018391da7f85d9329097028185d90cefd53703110221022e02028b0101c007f1a3028bc7ce0eeadb7eeaca33f9ee5e8b996f0313020c6384a17e9fa51feae732e3a4029e98e60296c3963f032c77e058ac028bb5bc0280daaa028192ce3b034d02000280035601010280031a01859ccc1eeec446dc9a11e4a2018db49101d8fcf001bd0306021b020b020501a2bb964889029e80e711efb70280ca872c99)) (B (B (W 0x8800302048103130481035e0881030a08800328048003140cc88f3ed2df01bd97d32ace991703170480030009e1f61f8d8b01e9972fcff20196bfc2158ae855f6f901fb0300023b048003010480031508800302088003485682019dbdd46db4ba01c785f3270355048003193fa1fa07a28230c1aa359fe420af9801b3b989059703000880030102500200021b0230020c0205021075b5d70194eebb01eaddf76ae5b81b030a02180201ba01e7cc3f81c41f81bd16ea9a0da7e834ffae02b1df8329cd9203df030801e8b13f82a90782b116eaff36f6c46a80a8028891f103de03300149020e0281030004810317020e048003000481030202800301a42ea2887ea0cd53cd8238f1bf028aec8f01e9d4c077031002000180032e3180b401d6facf019ec8880e96f9018703010216020c01d6df91019e918c02cbe7940dfbbb0f0312020c40030a0ac204fe9cf13acfca0b0318020302808809f5ae31bad701d7c201ecc682028ce099029f03010202020c02800322018003018307ca8834a49f7f97eb01e2d547f0ce01b9f4cb7703060202c42cdbc601d3b1ec1effd957cc1fc098019ec0d13f032d0180034b0298b26fce2ccbbd3eefd6029fbd3ff0d602bdf1c601df030f010e02112ccbcd01d3a1f31eefe047d31fb09f019eb0d86f03230180030e0108020a0107021d01013ebdb101d2eed00184e29a55cfba5cf9c167) (W 0x2a5dfcf37eae001aad9bd0f032102390280030301a4bed37f8df8489cd60dfad85dbdf2019703200200022118a2a704b4f79f73a5dc07031102027ef8a401adbfdb0180faa55d92ca67a68f4f032e048003018c088003626bd0c03f8d94078da401aab6aa42a4b12ade8673bbaf05ed031301fee4cd1ee58b028bc1c201ada8967e981f03007f90850f90a404bd980185bebf56b1e901a6b8c13f030601d7be80548bea7eb7a80eb7c70184e5e255d98c01e7b0de03ed031c29d6bf01adb08101feecb77dee9720b7e86e9801e70301010c022402d5a7f31ed5ab3ed6e701b4c1a703ea57d5a73f03029e02010200023d020a020d025a0200025f0122012c023614caef56b7d07f95eb5f98da7f98db27d7a401eb032b5687d37ee5ee2ee79d01fee5e67ee8de0fcbc72696fb03cf032402040110020b02000274020002010200020002260229020001adb38e7eefb301fef5a350b6a4028703030204020002210201021102060200020102010209020b020602010217020e020802300200023b01fed4805ed6de01fed9df4db69a01a3030e56b5a07f93bb5f96aa7f96ab0ff99426c4c801d70301dc0202a414b2da5f80c501fefdce3efdce7f80c601dacd27a6fa02bf03040203020702230201020302060265020c0215021702020238022602290238010d023d021202392f80b101fefefa3efefa7f81f226b08f4f0304)) (W 0x1f703000280034f048003000f91ff3f92870185dc9714c6f553eef90196b1951fd69c01fb03130201b50feff14ece9e7ec69a4594489443a2f601bad1977f031f0184cad101a9a7ef01bcc6af7f81bb1e031a0180032403b3d49153e4dc5db3fc13969154ad992f0333020e020702070200028003290179020a021606fca303fec89629b1ff04c0ec1cabf02ed79d7e034c014c0192aeda019db9b601a9f69c4c97db2d033c01d7f6bb1eefd37eefe326caa601b5809a12a1ee01f30300022f01fed1a94e86af02ebe3fb25b5c1330300028003030102e6011001750203022c022b01d7e09e01feddbd1ed9b67ed9c6019caabc12944bd7aa06db0301d54eb03eceb804b98d825b838a3fcfb84f0303022b021602100201020402030203088003030880031c08800304020061983ee1a04dc9db04abb8af4ea492049b031755d3039ba7870db28e78d1e92ab6a7670321020e0209012602040480036a1de3b201fedac352fb8a13e8f9028be8bc05b4de01b7030402017eedaa1eedaa029c8ccf2d87d21fade947ccc6019eaea204bf0310015f0480035703c39301f9d78103e8994fcfe63fb39d11a3a05f0335149cac01abfaa202c0d8c34903000180030054a78302bb90e20dd9e947a2f001bdb2b55b033501a8ae6fa09701a9da8f53e89d01e7d4ac7503030ed7a957ad20a9ed09cbc5019ed6ab0185e3bb5dafb10182))) (B (B (B (W 0x1a5bdd3edbe508cab97ededd02a6df56d5ac3fdce502ab9de401ff030e01200180030289010a010701030101da048103010281032d01320180033502420281030a04800305028103000281030a048103192795e50185a5a872aca70703073f8ba30990e220d4d30294b693470307028103027eaceb12b7ea04a982cd4503147e92c31fdcd0129dc204a8e8a53303020280030c0281030f028003063ebaa019b9e22083d004a3b1ce33030001800302018003010181030d01800310018103030281037c046b0219023b0481030504800300048003000480030e028003050185b0e00eb48a3f8b861a8ac801d8bcaa01f1031b0230048003000480031e01fec4cf6ac2d601c1b001f88ddd63030002810300028003020280030104800302048003000480032e023602dbcc8d34c2a903838402f0cac42703040480030e02dbccc41ec4f20184ead014f2ba5495c901deaebd03ad031902183ed6cf028ba28c69a8f40dcb9c029481bf0197030004800300048003286afecf0fe5833ef98c01bc89ec2b03000280030d04800314020202092bcb028ba2871fdefa01b5cada0d9fc801e5dbf202af03000185a5dc7f808a09f4986afbde5da2f033b8c003970328048103030281030304810300048003000281030104810301048103000881030020c8e709f3cd41cddc03c5c083330302088103060481030c11e901e8cb258bb50f) (W 0x4daffd01fecde006bae8139df601de031101230157023b028003018720d8a001bf91e454e0b44cfa9169030d2a81c917a34aeeff01bf9da06286925186fa039b030d021c0235022604f4c3d501beac84448dfd0189030a20bac132e10ba4c502dbf5dd3284e8018f030502350209020456bcee019af978f8f904d68106be890289c88904d703020233021a0200020402010203020e025154adc104879a8836ada56cb5ad4b03072ea30487c4dc36d7f96cb5ad048b03032dc70486b694018d9035c9b16dc2bd028f03010282ddc21aa79002d5c78e369ad61703001ef40487a5fe36b99b6cb5ad018b030202230282c1d41a8ba202d5b997369ad61703001fd90486b69471b435c9b16da6e1028f031902000217020b0250020002190225023c02070480030187020c288fc70490d17ee3b31ee3ed5e86a701ada7975fc6ad039f0303088003070880030102222ee88456b8bc7f98c901ff96e70197d113a89c04cf0307020a010102010117020e028dbe1efdb75effbc01fefdd6018eec9d2f031305a0a001ff84941f8094018dc48b3a8af2018f0300025902029701080272010196022a013c020602180200026302800311010301020101c5028003770101ac0201a201d7feb807aacc7ef7e004a4f35699c401a6a09c03ede203e703230201021e020702310200022c027b022a0216020e02000213020302050480033502)) (W 0x5201340880034a021201ace1dc259dc50f84e001e597c00193031d01feeab4018f90f77cba94018ff4b207d29b2f0302021f02060212010001fed1be519e69e8f952b58c7bb102dbd2d601af03120104021802180baed80691c6039e9bda3f94f378dda62f03220238013c06ded10482e2c519f9800b03123eeac60efb9001afc78f019aa4ac0eface31ede85191872e9ee502ff0334022901040241028bbcef0bab8e0295b0d406f9a913c7a5018f030701080480030502290280031f0101c834d6a50184eacd2e85e501b9d3a702d5dcfb570302cc01feb890018582984da0c3018fb6f124f6fa2f0301e30112400301e4013e02413ee9cc01ebeee108c7c3018294976af0da2fcab001cf031f015f7ef3a902b5e4a16afaaf16b0860e84ed029d03130254013f01019301710102ec010101010180030c02800300010001dcfdf601bcb487018fa5b315030001350280031202620201980213020e020102039f7ce402bdbbe9019ac0a707034641035a0202894103018d0102dc0203c002340201910224020302710201800280031b0101cd021e048003000270024c0201900241025e01100101800111020401481ed69b01aa80a43ed7d702cb93d952ac9e01e50321012e023202010201d102038a02010246022f0107010d010b2eada07edbf35be31edca554b0be13c2920397f3a10286d405bf03021eccb306ccbf1481)) (B (W 0x3053ede9c028e85028ba9da02bce2ad018b030201fefbb7538d29d1b103b5800185a0f8019dfda1770330020192020929a6ef06d0d4028b9c984dcea71b031a02000480030a02170207022e06e89d14d4e21ef08401e0f29d01e4b79b019b0301b103fea5ff25c119a4cc5690d5029498fd0197033602000aabc43eabc055bec20ed6d40396e29d0294f78d7703040a97a53e97a13e989a019faa9a02adf3ce01cae2f73f031008800306028b95b67eca8001fec9f805a9d305b7a141abe501bab5e606b7031f088003000206020f048003091ed7bb0efbdf028ba2fd1393fa02afe799670322028bd3e501889f3f88a705e8824089a7019982c001bb0300028bb4b568ef3ee8f711d9d301a9c1e13fe9f735b9e3018cd28f05ef0308088003100202020402018405db8f02ceb18702e6d2f90b0307020a0206020902023f98c11f98ba6b94f80fa8c901d79fe533f5fd04b70302b37eee951bf4ff07a0b33eee8801d6e7831f8ea568a98f03db0320088003018c7f8fb97ea0f534bac226b5a63303220480034e0201020a02400203022c088003080200020a0f88f4429be333ca0788f21a88814eb2e0028a90c77ce1ec07e7034902030212020d0205021e021d0880030c09d2019cdde00390a9019eb7e201be879d1f030002220206020302000201020801acfdc829aaf740bfab0184d6c50d978c019b030402dba5f454) (W 0x1aa92c23ee99e01fee9be019f95aa03918e69c88103b70300088003050232020a06ebca6cbef70193c569b0820486c3a3019703040210020e0201021002333ed7c204d7d1028bebe8029fe9844c91b003a3030001c5b501858fc1018ea7db048ec0fb02a3035202030265020e0211021f02110208021d07c7d861b89f7f938d01efd33fd3c732878e02af034402050216024a02330223020102150204010b023c0480030304800312020f020102040101cf02000201021f023001019402470203022402200210021a022702d5c8ad7496fb1ef5e56ff5ea1fb6a402a9fa77034e021f01000143010a0185928e09a2c102ccb6a101e98aac0dabae01a1d1d31085a07f0300011901180202014b02018c0880030608800302db024c0226188aec0ed4e801fed8ea01a088058fae2deda40482d8ea01fe031802730103fa088003110880030186023202019f011507b3bf03feffb214b4811ffeca0199037002170101c502090201b5012a020f020f3ed39c028be7c202dcd1fa4c88e402c303530f93c353c601aabcdb76a4a5019cd8b703870301d7020520a88409c7f002d5c70ed5c103a0d7cb02b8b4f36f0334020c039d9e05838d01ada98a3f83fc01ff83963a8ce8039703130991f509d79b02e4f201aa8eaf01aa8e84029bb2a36f0300022908800302d80202020901007ed38c54a7c903c5cf9b0180d58d02c32f0302))))) (B (B (B (B (B (W 0xb5861b033b018d8d7f808a0f80a924e5ae2a84e601b1e9ee4fcbea64f79e02ff0303020004800300010501fea8de1ea99c42dce702eb92e501a6d6dd370303021d015602800300048003029c020f023b029fd641c4d61a8bbc0980e501acc5e101eeaa8f7d0337024b026101898d7e9a8902acb502ac96b32b033026cecb01fec4a60de2ca549cbf01d68e92670345022e02281ec3820294f2ff26a0fc0197a5c80f031401800303020a4d9cc901f3fa02dbe6aa4fcba52703000224012b020b01310201b201fea6ea19b19529b2fb53e9e34396fe60db2094d77f032301477eecc53eeac93587d8558ba401a9f8f40188d3a903e6e342cedc01ff030181022f0201990280030401bec2ff01febda10191a5de54f59212ae8a0184e2e2019f03311ebbb87ebbc847efe602d4d89d73a9e101e9918502db03790201af0201020d02d4e0de41d6f00484239e9602c6ddfb01e303018702170ac0f30185b38501d2cd890f8da5078db32cab857b03030201a102600232024c0397d64cb416cd9301d5a0920289e8de7303150227020b020c021a021f0212020001bed3f70191b6d602cafffa45030e020c021c048003020201022c02000193d247e0fa058ee0c40b034e028003019104800350028003020204028003290200027c022c021e0241026c028003060280033904800377020202320200020101fea5a03ea5832df6bd02) (W 0xbd01c9dffd0ba1df01a2e7e6029f0305020f020e01fee6822eb79f0191c8d22f97a1028703510230014b013a01420101a2020202210110020e01080214028003030480030102010efbd101a5b0e9178fa6018f96ca02cbaa8a2f03010280030102020480031a08800311088003000eeeb301a5b0e916f4ea018efc8e02cb8fce2f030a04800311028003190480030a0280030005e0ca4dcb9b02fbf79a018995c117030f03aad0e53eda980197e0ee1a030e04800301023801022a88da3eb8e11edb8706b7e101bcfdd54ad7e101db0305021404cdcf01fed7bc1caee90184d5921ed3bc0283b6e001b3f3f304fb0304048003000880030004c1ce01fecbbb0184bd9002aadf830195030b014e0201830209020102097ee1bf61af7ee4af5685924dc9f20295e2b601f30301ce010d01592e98f201adadb301e2f7019cb6f21d0318258fc37ef9ed0ed68904b28908b1d501a4aaa201ba9cf001fb0301f0013614b8b7028be49d01a7efa65a87ed02a0890691e3029f0303028b9fde02dbcfb504babe01f1a28e0588e52f0301022d01febf865ec1e401ad86ac019c8feb77efd801c7031f0220020b7f99d501aab6d556bda804d3994e82883bf1fe1ac6039f037b017401670788bc5d9a02d6bdd92c9fa12b032c0f86b901d1cf8556a7fe6a9cfe178c894f03001e819002b9a2bf02d4b9e00197fc9b27033b1f81df039b98)) (W 0x1d3b6f76a808e7d034602090eb4f733c3c101feb99509a9930184dae05ceacd0186bd9f01f70350011f024c01410102010f028003040163020f19aca413c98801f8e09d0be1a40190c8b01f03070180030901127f95890f95a802f5bb14d6f401d483de71e5da6f033401220204e903febf9706f1f47ebf88018e95c259998e02d503050180035e011602054ba802fbd78f028ba8b85b9cbc17032502120201025f028003570251020b02080207012901018302120101c50101010a02f6ad7ef6bd01fefcad0cb79f0bdb8901a980fc5f0328044b0201021b020199025802360201f620aebf10b7f408aae009d599019afb03c4dcd83f0302b704200202f401810342020606fa8f7394ba7efc9e0185a8ea45cec12599f108dadd7f034701fefa834f8ed43986f035fd8751ef2bf5b33f030f012501220eb4e934ed028b929f018bddcd4af4ad55c7f211f68501a78e9801ff030572c88c0eaec52ec9028b8bfb2ab9eb01ac8bc6738d9e01fd0300048003160222022a020d011001018a026002010205020102110201a0048003040280030c02071f8db40db3028beac76b94c90f9dc332ead65f0313020102380201b8021a01810303019fa8b63f808f6d859d02aeeb58f5f21f03054edaa51ec692028ba2c91dc00188d98a25d8c301b5b9b97f0300010202affc01feb5fc038486b23eb4f251bcfe469df75f030f028003)) (B (B (W 0xa13cdfea6d97ed1d0307028003000281032b01770ed9aa01feddc80184ff9340a4b2270302a00219021b0201db023e028003070181030804800304020502800304048003000281030104800316028003020101010e7effdb01bde401e9a1f401b187e3018703000181030a028103120181030501800306018003033eef8a35d28d34c38f5ddcf301b0e4d5370303088003000481030a020b08800307048103010880030601feedc33eedbb2abead25f1a602e3ebe204cb030004800305020902200280030001130109048003020281030c02800325020d3f8efa7f8ef63182f902bee3508ee801b7dffd039703050480030f0281030002800312048103030481030004810301088003070280030b020b028103160881030002810303028103000281031501fec59203f4925996ad039ec8971703210480034d04800305048003260204020f026902190281030408810344088103070202870eebd9568dcc06ebd7029bc906929a01eab7e502cfc7eb0797036a0481032608810305048003010481033801ade2b4039ec976c202dac774edad01a7e3f6059703007f8ff9018fe91dc201ecf010ea39b7df02e492fd069f0300021b19af1f99b347f21fd9f2019edaab01e6c5a404af03090200020b0103011b020c7f96f70cd6b002b38bc80185033a020002010200020601b28bd65b957f83ac04bdab018185ad74b6d3029f03) (W 0x1b0326021501aaafad7f868d3ccfb101bea4109fa00197033c06df9d3edf9f02f0ecf3028aa1f32eade1018f036101ad968e5ed5a202d2a37ed2b301fed8a34ffca402e7030302018902432efeea7dab3efdb37f80ab02898ced6703011798a601aac0ed0f97c91f98a703b18101addbb24193d302df030201042af3c13fa2cf22c73fa48701e907d5bb0285dbd312fb9506df030d0201020402150205029c8901bdc79701839cba130304024e02000201020702190201021d020b02520250020102190203021d02040216159a3f959d2ee6d72fc6d90289bcce4f0320021b02010206020d020c020b020802040254020f02000201021202070205023502140213020b020901ad91bf01fecdf502cdd401fed3d401cadf18c7bf4ff38606af032e027e08800301048003078802018554dbeb07879801fb89880581af429ebd09fbb6058daf019ccc8e04ff0302b4021102200278020002510201cc04aa8c1ba601bdb5f27ff0fe518686018f030701fde37fa0e25ec3d63fe19c28a2900297033101ccf501fef08f7eeff45e92e85fd2ee088ad60397032e7ec7de09bbec3ec7d12e998b2093a02ef98d0493b3d505af035456ade2078bed01fb8ddd05868442a392059284019cd0e304df030a02032a87c87f9daf1f9da01785fd2aee9917b5fe01a3e9fb069f0301021a020c021d0209020402067f95881f94f916fdd617ad)) (W 0x1f099e207cf35e7a04de6df1f0304028ba4d912f8820ec08869cfcd01ff95950187dc8202af0324018b9229e8961efc9901d68c993fcbd2570312048003293f99ca01849dc00ed7f20ed889019d9fe701ede0db5f03020280032302800300020602081ec4da0da2b90da2c746c99f6ee9d901c8a6b2018ceab401bf030540031a0200020d028003160245020a01170102e601ad85860ec19b0a9d9c03f6f5a935f9d301ab0301fe3eb18f42d9fc0192a5c80381c8934b034e3edd8c2691a501d5d7b5029588cf47031a01060100024002477ee5eb65db18cefb049ff902b887f571b3965f030198020b021c01ad9f9206dba706dfcd02b9fdb319f29c3b032d02080228028bb9e017f6f427fef402ebb085170307010550ecce03fe8cd63199d401a389f701c7e237031101a4bbc07eebb422cfd87eabd048b7de3e03280280033102064003020180030306d6cd0dbd9c02afd4b401daa18b289ea84f030102073fc7c53da47df0b17fb1935addd92f03011e93b701eae7ae03ac999f1e92b117030006bce01eb1bf01eb85b602d7bf821eb0b93e031025ab32b97de5c601feabc01e0300018003020226020302040207010601007f86f80ccbaf03b9c10185b59d2fc48901cde59101b70302010601390205d2020d0201ab7ef8b05e9ba47ef3e236aabb270303048003663efbc07bbd2eccfa01d5fcc368ad896bb9da02af))) (B (B (B (W 0x304018003000281035f02800309028003370481030d02810308048003040280030b018103030181030001810308028003130f87cd09fbe901aba1ee01d4b0bd0187030d04810300048103000280030c0281031704800305028103190281030f028103010281030c02810300048103010481030202800301028003000281030e0180030102800301ea0480033504800328011414c1a703adaaf301fbb3da4303131eccd903ded9900184b7a707030e020302041ea6f303deb3aa0183ebdb01facfe40f030197022655c5f93efad77efdcf5b9bde0185a0b11f0301017402030202020191028003080181030106e49f1da0807eb28134b18503b0f8d479034c01810311018103290180030701810301018003000180030401800304018103060180030f018003110180030a4103004003017de8e733e7eb04f7fc9e19031f0180034a025202810315018103420206020f02187ee4a526eecd0ee4c456868901c39ef541f78512addc5a9e9701ff030008d6e402d4a214bcd301b3fb0fb8f2248acf01d79fe97f0304011c020c010f5ef7a13ea89402dbaeab2aa3bb02b3e32688ea01a898db7f03200180030f010101080142027002029b3ea0e21aa6a229f1d44e96f904debe8b01970301940204021101fe95f201b3e5e710aeb201d0b18d170302398af07ef6ad0ef49f11ede201859a884bfbbb01e703087f809a0efe8c09) (W 0xa601f9f5f701cd031301aabdc97f94bf01b5c4e71cd9a747032f2ec19502d5c28d1a9d8f01eed4b702c503000880034802510219020195012f0202c8020f7f8dc61f8db72ab6d501bdb0fe0f03070256528ea301aa8bd901bc8def01ac88f0018b0300021c02d591ed06bfb93fb83ac58c0385b9ff3cfffa7b030a02010201026b0101e20204026302210202023002290221023f022201a3dd9402feb8a732fb965ddaca4d032b02145698cc29e18051c7fe019093a901b7b7c75d032729e9f27effd90197d3880abfb214f2d1018181da4de28402df03018253f7dc01d5d0ac01ccb00190c3a502f4b5aa1f03510480031b02330b8fc42aa09d1ecfa703fed7ab74e4e86d03230237010a2aa0a54fab369a9304cda1e16a03050212022f0110010b01090101af04800303020b04addd0bc9c001adc4a23fc0f8019bc5ea1f030202dbbda37fb6cf03031304bb935eb0e801add1d85ff0ee27032e021409ccfa1a84f402fa94da2ec20297c39102c7032d020002131a819229bfa202fa94da26fe03bd0297b7eb02af031e023704aa835e9fd801adc0c8019bbeb627037314b4af01feffbb21f1fd04f9b209f3b934d6e601f3e3f201ef0334010a0480031f021a0278020602070280033c04800307020117c48f0ec3ee7ec3dd03d3f7dc1c88c54f031c0180037402190241021102150204020402000207020d010f021a0257)) (W 0x31f01fec9d62b93ab01b0f8d501f9c7ad73c38501970307010b01360200021d01500234011b37d37ead8c4dfbe553f2a101acd19f570341012205aab4f40184a18b03037b0101980201b90226021302220202010e0205020301800301a4010d01060130021b022d021d02050203021e014102fbb8a25cb9e80303160113012301320200022501fec5a401d7cbfd06c5ac2a968e01bc9cbb38a2fa01d7030701fef7903ef78806f7982ac7fa01bccea73986d203a703120201af0290dd13f98e5cfca4028adca70181a6e72f03171eedba079fe77eedca0eede9568fae02fa9c88058df203b7032f021002060213024f0204022202001fae8b01ada4844686b2018585fc01caf4f34f03010201ba0185a6c87f82e81e8bc201fcd8bb4d032a0116013d020f017801fef4db4287c60284ed53baef01d1da01aa83820acacc01ef0312023401282ac48101bccaae01e1c68f38fee00f036b0101fb0235012b02019902750216020502170215011a020f021a0235020402000203020502000201020102010205020c020002000205022502010201022e02000200010402800301c40256021a015e02800334020802100bf39302abdd7eade930cdb101afe78203fa859a3f03000280033902433f89b009a820d2e12adb9902a0a6e73ff2e515fb9703d7030c01020101840202860200020002350241012101170203020702000201)) (B (W 0x9801d79f9933f5d71f03110203011d011f023502166adbf514899f3590bd3ee5fe7390d00180cdd702ed030004800301be010a02447f86d8029e868125f1da2785c50f030508800301e002018c0ee784028bc28f3e87b901feface0fb6b916c799059e0301990201840201b5020a023a0201021002410480030002080201940265020f02170214020c08800316021706f28e729201fef2ae19f19d0282f6b218bbc73f030008800301a702030201024e04800301b002250231027e010807b9b17f87891f87c324a0c14a94af01b3c09502848505f50302011d011120f3927fabdc33dfd30281abdc0b9de504ad031020eba67fa3f033cffb0281a3f00b95f902ad036801720263020a024403959301a5b6a515933f969467cea074ecec7b03010204020008800316010102f4cd0181983ef5ce01a3f481028bc2a150c7a05e95ac01df0302022a013b02010119019fb5df01fedfde1edbde13e8e953e78a0293d6987d032c4fc3b57f98b50f96b509c5c029f3c57097c10189d3d201fd0358020c0205568cc902c0adc02ad5d801a7ce943c030902050201f2020c3f94900f94906c8629eaaa0fb4af0185b9f148d9dc019e969a03ef034402f8d202eddc01d5d7e5509a9e018593be0197034a02004099e206eafb01a1c3ff40ebe933035c0218388203feabf903e4cf24bfea01ca0318019feac77f90d254bcfa018192d306) (W 0xdaeeae1b03130207778c02dababa01ea9cef0b0303010d020027add901aee9cf01abbf9873add117030c021f0220020502037ef78b5e9d9d5fd6e772c0d319ecc7018f030702010208038ad45eadce67cb963fcb9472e7f12f030a06c9c701cfcacb01e6b8a007031337c00c9901bdd28c01808d9801e786821f03040203020c038df25eb0ec67ceb43fceb272eead1f03510293b70190b3b40196b00f96ae028198ae64e0dc02eefa04f7035c028003551e8ea106c2f101c1fda204d4a2940f0311011002183f83f3028c989954d8bc26e18b4cea9202cb031f02110204020e0101ae0128028003020280037454ecb542bced0591f90bf7cb06b7db12d5e5028795ca02df0367023a020c0218020b3ef7f802a2ba9d54ccc126c99526d8b601a7030701800303020a02070213048003020215048003060480030004c1972fbd89019af59f03f28201ff90a202b4e3800ad49f04ef031504d7af09b7bd2a88bf04b6c52ba5fd0280bed031b18304ef0309020102030204022414f2d316f6cf1f8eb401aab79301b891df5fa8fa06b5033344d847d504acf542beba01d7b3c90197caf2039b030154cdf409e6f50bbacc02ecb4af01aeb0a92f030e09a1f30eafe308d3b30480e3c96794b10197034401103eb59102d586cf02f0bbe958b8cf33031f09beef0eccdf54a18f04819dc16794b1019b031f06e9d029d3e801ffd5a2)))) (B (B (B (B (W 0xdbbc0183e4d001858d895dcf9f01e7034b024e023e3ec0fe13ec9202b8df8d06c8fe71b48e32bfe26f0304021740037c01800311022740033a020d0201e504800301e10184fab7019faed501a9adc31ed4d401e0d6ed019b0326012e1f8ba40185b187078ba01a8aaf01a9e4913d91d31ac0e439aecd03df0300018597ba06f1d319f0e201a9cac43cf8861aa79701eac3dd039f030c0101b406d6e501fed78519d5f401a9afd63cdd981a8ca901ea8e8102bf032001fef1ad19f09c01a9c9fe3cf7c03090e21f036b01fea2ee28f8e802abd6a00184c8af01c7ff1f0351020e02110200020002040201024a024b021b0100020406e1f00291e201fee29001a9bae13ce8a30181c9883f0301d83f92da0185b8b40f92d2019effb8079ada6bd48201be03260206021102000205021e010001040101021c0101020202070204020f02070200021202191f9dd601dbe3079dd20a80c001f99fdf01859ec401cf032c010402090176014a0204022f0101022b0213023f31e601d6eafa08fca413cc89039d87a93e032b026c020006e4d50294c701a9bdc63ceb8802bcf6881f0310015801050b9c7f84fd35839c02b18649d1ca6891ee34808601ef030601050110010c0fa4a66abc9454a18c7fc0cb01d18f9518d0a301af03000102db0232022302f9e702e8e4bc07b9e40291d4ad0f030b29c3820385fd02e8f0d207d2900291) (W 0x80d6ad019b03230104011c048ebb209de47dabe75986c77fd5ad5b030c010f0107013202320223022212b8e70497f5e201ada2c20b85fa41fadf5b033d1ffcfa01d5f0da68ddfb7fb4c37ed882570308020102011ff4a017e7b702e1fa8c29031a02230280031529d0d101adaa937ee6b8019cb7ae7ed0d31a88ce4be49b03cf032b011d0ec6fa41d9e902b9e98409bb9601ff95f70198c2e0038f03000efa95428d8402ba9c9f09eeb102fe970198f5fb02cf0308023f0f829954d6ea04c9f469c09a01fbc2c14bd2d505aee803cf030002460480032a02000222024c020d012d02010201020202030208040002040220022f020e01d387ba09d0b501d6fa9c018acbd92ec69a019b0300021402270204020355f68302b9f69a01ffb0a336a09a3d87f9028f0300020d02b9f2af01ffa8cd0198cc8b07031d0203020702070226048003150229048003005490eb03dce955de8d03c0dbbe5c9bac018f035001add1f60be4e278dda67ddbd14b030a0223020b7ea4e70891df02b297bb02f9d5a12b03230238048003350fd5e57de5a15986c7018503520102010101ad93f509aad47ed09a01fed68a019ca19020edb701bb031502000280030217899954ddd22ad9fb0290f3f02b033402800370011c01800309022302610102013501470280030f018003420210040302020180031101ff91911a9a8026e2299e0185b08040)) (W 0xb1b79903abe9c34903290102855e83118fc902da90de3e81a6170302880280034b3ef5d0028bc19676f6b706fdd05cf69401c7031e021341036f02042095e708c3fa01a6f653e6e52ff18d20cbf90281b1b77f030a7ed2cb22c9e402bd95b0019a99ee170321018003000203010006a1b47eefb00190929e44ea56a2f46b03017ee5ac26cbca09d7ba5dc79b0186ebc6548df401b703003ec7e55ffba77cdcf3018a97c913ad9c71beff770309018003027efce004aad526e2fe09eeee12b3c6018bf8f85f030605ebe87ee4e03795d601d0ee019adca93703093edcce7dddd3019dbba033965486a41f030128bfe44dbabd0388a3d70198f41703040684910efafb3efbfb26e3a709ef975df6d501abbfaa01fb030502800302028003020281030504800312018103010281030a0281030804800300028003080181030608800307048103050481030102810300021d048103010281031102810313048003021eccf82098c64e9dd114b5b101a9a2a51f033c0280030181021704b8890f88863f89860feded26f0b209fca212c0fa018c86ac01ff03157f908a1f908620dbd44ee0df2681ee02bf9601d6a0a202bf031701030281030c028103340180030e1ecadb2096a94e9bb425bcc30ad29901d5daf73f03007ef9811ef8fd7efafd4ec9d625eae502a88d01d6899902bf031f52b43ec5df019de7924ca9b005a3ff03ac)) (B (B (W 0x30a020d2fcba374c5d3028195cd39df25f1800b87d63f032f010b5f8cd30485dc0482a1a701e5e5a34bd88d1685ba3f0324010e088ba509c7bd01f6d7bf1699d44be4c452efcd01af03330280030b020219eb9f4febd402d49e8919eb9f0fd1825c979277032102140430010d023403f0e101daf9c534c3f002be8fef7ee6ec01ae03050180032f019ffe9c0184f29f4597c73f8cf8330318021d01800319022c0206028003110246024f0200021153f0e001a494d428d39503dcc0e5018b03040184c79601a8faa07dc6e102c5ec9c2da6973da3aa01eb03170211021f6a8c8725d2a3089f911fd8eb43848e02ffa8b45f031540030a0180030b41030134bbd30e9ff201fea4902cc19f0184c5db02a881d101e703030785bc7f87cb12f9d2168bd54298b072e292019480e803af0301dd0201820201c618f0c32eacae3eaaf755bdf91eabb203f3a1cb5f0302877ed6a401fd98a905a7c916bef234d48670e3c75f03029c0280032c04800359028103220280030e01800312018103050181030002800301ce0118048003030281034b02810303028103030280030002810308028003000281030b028103000280031f0280036c0880030001000481030504810301028103030481030001160481034b0881030508800301048103000100028103110207021f048103001786d505f61f85fa01d686e34e89f601d2b8b603c7) (W 0xb7ef01aaafc940d88201d4fc8801a30318028bd98502d5c8b9018299aa11cbec01a3031f028bcce902d5bc9d01828d8e11b3b45303310207010602060112088003080202020e020102031f88a804b5c10f88a426a2b101fff2b20790ac0ad0c301dd88f007af030182025c0203022a01ff88b542a09a3f88b556ac9057dc8738dff601ed03090245010001030204019bba018edf018fbed501929fc31bf5b05584cc019cd3d104df0300020102020100020403a9ea1f90b00390b456f2ba01c9f0dd0196eb6c918401df030d02000393ff1efac502fac976f8c901a9bef901af80d50782c9018180018c979306ff034207a6f83ef48306f48b019bb7f30f848b539d8202b791bb05af03001f89930389977be8bc01a4eca10791970ad2990187c4bb02df03001ec9d602c9da028fe8c10feda215aefe43d08528de9502b9d3be05bf030803acfe01f3ae0393c856f5ce01c9f3f10199ff6c9498039f030c0130038e9bc702de8baf4fb68115030301c6ddd901aed5cd01fee2930fd0b127aaf501ab0305010304bace02defcad309ad350a6ff01930334010002df868a22d6c330ae8d50b0dc27031d020c02460214025401e9b7ed0394b704a89602fb8102a5fa8d37eae003d3030102f5f20489d102dcbc02a5bd8337eae062f302b9e6a006cf0302020302140280032b0119020c08d6c7018599fb01aa91d57eeca20280ec)) (W 0x7f999005f9e73ae79404b4bc28f1de03ef0301af020301230f94cd01d89bb614c9ee0cda8476b4df09cfad52c9f102ef03018154dad518b323849a5e8bfd02c993823703030283c38c03fe87fb0cf9874ceaa51b030e010a013401d88fbf14bdf70cce8d76a8e809c3b652bdfa6f03160180032a020402800300027151efd201ff87ec54dcd034e7be29a8b5019b034301fedddb3eddd31492ec01fee1d30ca38275fddd0998ab5292ef07cf03353edee701a4aeef7edee301aa88ec6aee9422b6b652d0e903d703127ef0bd70ad01a4c0bb25dd8d01b2e4fa21f5bf2db1ea01ef033b01150201cd1f88c05fe1b80388bc01fddb9279b1e001b3036d5ece8302db99c93ecea5018596a914e18f2f0300020001becce52a94e67ecda93ecba9028bddb22af2ff5f030301bebdba7ebdfe028bce872ae3d4170317568bc301bef9fd7efac13ef8c1028b9561b5f201af030b01ada8c30eedee02b9b9bd070319021401beacc129f4c27ead853eab85028bbd8e2ad2db5f0307014302040201a50201811ef5b17ef5c129dff31a809e01edb5d413eaf101a5dffb05cf034c028003060480030c012f088003007ee7d429d28619f2b101eda7e713dd8401a5d28e01cf03243f8ee80ee001aab8ed0f93ec5cbaaa1482cc61e4d503af030c3f8eeb7f8ee701aab8f00ff7c35bd6da139efc1194a102df032d3ef2dd6df88701b2b0bd))) (B (B (B (W 0x85b00185b201ad8ba31a84bd1abaf249b3d001ef03019b01800300020c028003040280034a7ecd8a1ecd8a42ea9f01fcf707e9da2182831f8dc902b3c6e101c4f2c103ff032c0180031d01d6a1827ea9e646b9c56689e2019db0c841bacb1f8d9b42c79101ff030306f6ff04b18d019dfff04289f3019ec79101a9efc302cf0307028003140180030e0220021a0ef69101b7c17695159701859bfa01a7cfc03f030302800305028103020181032e3efa884fa6d73efbc0028bc5c6270301020a4103000181030701810300028003019541030010b10984c901c1bf02bdd38102d2e2a737031901320180031540033c02280201b601e6b70fee8c7e8aef7f89b63491f33fc9f001f3031204b2bd20c1e769ef837ff9af63031603ffa4208ece01fec5a16988d17fc69601d30301e601fda3ed6ac0850180a1f043030801fd9aac6aad83018098af23033301d6b7b302819fb403030601d6a3d5028195c503031901fccdc56993b57fcbc80183033a17e50e8aa901c8a3ee02819ae617030c15c00e888401c8a1c9028198c12703050af90dfdbd01c8978202818dfa17030f0dbc0e808001c899c5028190bd27032905eace6486857ffa97070302b62ac09702ef9d69dce17ff09e33031a7f98d43ed9a30198c442abb77f9bc401f5cb57929319c503ef037701839fcf01fdfeec01fe84cb01adf1eb33035a7de1b101fee5f201) (W 0x3b0c1bd3eb3ed0f99e601acf7d601ffa39c01d503320fe78a09dbd801adc4fa02cdd2aa08edb63703122080b102dbbc9203d3fb03fe8c89170356028003018e020201aaa1e201adbca70280acbe450301ac02200480031e0480033e022201add2cc12958b0588f806a5d902b2a0c3028f031904800317023a0119020f0102fd0176020b022e02800301ed0201bb02150235020f0880031c01feccc43eccbc01fed0bc38e2e62a9dae0184bc8139d79905b7030b08800358022d020b0480030c026f0201021302010274011c011e020b0204e25f8aa150e8a30186b09e01dfced5270301a102018e01feebab3eeba301aa94b901a6b9df2abc9517a2d62782d005b7030402130f99e13f99e901aac2ff01a796eb2aeadb17a2d627dfdc05b703470f9c8903b5c73f9c9101aac5a7019fa1bf2aed831f9cd21feab006f7030d3ee8e50fcede01fee98501adacce34a9f001cbe39c02e70302b3048003770280035903abc93f929301aabba9019f8dc32ae3851f9cd21fd6b401f70301e50200020102010203020102000216020404800300024b0254011b0101f801fec5f41eddee549aa50289eefe14cf8c50a9cc2d8ff501f703000480036b02000201020202000226027802000200027c0880031b54aceb06db01fed8b818c19936abe7018f88df3df1f60182b49107db035c0201020102020207020c02000201026b04e3e2)) (W 0xd8a5318801ff030440034e0280031402130117011902bda7aa26fad503dedeea07031501333df0bd2af2d40198ffff019ee9d5270376022e0108015e018003020101980144020e0214010d0119021e023f020002080106028003557f91ea4ddbbf1a99ec7093c401adb7f90aa3cf02b7030504800316010b0116011b014e011101050124020302800308027e01320204014f0115012d0180030e02031bb5d57efbd93ef9dd019ce3a234b3d77fce9c01f9030a01007f959b3f939f01b0ada2219cdb20dccf41ba8302db031a37b9b11ec1b27ec1c202bae2d368e7ae02bc8401fdfcc303db03057ed7fe03a193ce02e3ab41eade02e8fc01fdfcc302b703019701090124015d02000201db37ff8d1f878e7f879e01dad49c6199ef0e88fa02eb03039302190480030108800302a2010b015c05a3f93ed6ee0ed78b059156eb32f99f1ef78b0391f4ae7f83b803ff03260180034201220480031403c9c6dc02b0bc019c8cd847c4f801a5030802000190848e0f918c2f928f56a4966ce3cc19e5f937d3c801fe03171f979f7f97af019ce8a502f4ad018de642aa8f0183c88201df03001ee8d97ee8e902e1aebf42ea9030da41fbc90183c882039f0301985eb88a37a87eb7ae27e19c0397cec40396031402000201e3021b010902090230088003210fbbc201fed78802b9f8f506b9b002eca20198d2d16f030e011d02640201)) (B (W 0x9a83fe070301ab022002080200021b3aad3ebab5019f93dc01a9939f01a1d7d302a4d0e902eb03190200021e02030205020002040227020e021f3ea4d0019efdf701a8fdba01a1c1ee02a4bb846b032201febbfa0497a802d3efbf019ddda54da49201b903018201ff93a903acb03f93a1019eb4d4024ed2ee01dd030d07a5817ef2e402bdb5c90198c747a6c001b9f4cb77030607a6a97ef48c02bdb6f153eaea019ec0f36b031801ff8392039c993f838a019ea4bd2987bd22e6d05cfaa605d70302a30203028bcd8b3aa2e43480ec01add8e2028b03000200022c3ee4b075a6f669c4b602dcf4a2028b03660279022c04800311020f02800301b73aabf901b5fa967f8cd40f8ad45783ca6b030a020e02120254023401a99401fed3e92cafd03ed3e90283d03fd4e902bdd5d903b7030f0180034101ff8fbb5ac7953f8fbb02bfa24090bb2deff601d703010201927ec582208eb703fec5c21cf50aba8f01b2d1ac3f036c03b09f987ec18b359541d3eb019da5dc3b030b0209022d088003070480032a020c020442807f97ab1f97ab6f9e1fd7ea6ee2e8019ed8a301df030f0f81d30781d109d79f0cc18d5eaae001e1c7c401bcc7e803cf032e6d9b01c2ce3eeda3029d8a3feea301de849d02bdef93039f031d010602010211028b9ed701a8c43ed3990283803fd49902bdd58901af033502300207020002047ef2af1e) (W 0xc0028ba5c028fafd01aac4f902accfbc3c9fd73f030c7f819101aaaab21f818d5e859101a3d2a202b903170280030001fea68a78bc5cc6d301a293e43903150272023402cc802ba7a309a6c30d88a301c8b88c0482cffc3f0319020002b7ff2b93a20992c20cf4a201c8a48b0482bbfb3f030906f6d458ad9c14abda0392ceeb1e0303bb078ebe01e5917f90cd169dd901819db86192d52ad88222cfee03fb0301b60201ae025402019301ada1fa01aaa39a768ac143030002ca82e901aa8bba75f2e113a7e61b03180207020613b3b743b601aee7ce0b03410214020c028003192abdb201fef3b71ec13ef39a4ec7e61f93b77d0303010b010102fec101aaa8c60af2e8768fed01dfc1fc2f0301af0231021501fefefb14b48c22b992019bcac350e5db01ab0301987ecfce0ecfed4e80b202fdaaf901d6deb137036c020901fed88101fedde001b0ddcf43030e01450101a2048003370227028003230201d901bec4fb29a9a403a69ef30189b0ff2b032d021a02019f024102370df1d302ccd4845ea2bb07030001fed58437d2ec02c2d9f6430306020a020e04040b92b404bfaa05b4ea02afc4fd019be9926b03010202020002800305013f0216021101bd90f57fcc8101abc09a0703020211020002010201020a0245010306e1d601bda7ca7fe2d6079e800f032002240201020e0200010b011b2ab12ecdc42fadc602b9))))))),46351⟩

end MathFleet.W114.Branch47Data

namespace MathFleet.W114.Branch47Upper
open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree

private abbrev packet := MathFleet.W114.Branch47Data.packet
private def factors : Array ℕ := #[13,19,31,43,47,61,103,113,127,151,191,257,281,383,487,563,607,617,751,761,823,911,1031,1117,1123,1213,1523,1531,1663,1811,1951,2063,2251,2467,2927,3061,3301,3571,3643,4111,4831,4933,4937,4943,5503,6007,6091,6121,6143,7283,8191,8221,9007,9011,9661,9871,9887,9931,11467,12241,13183,15493,15583,15607,16381,16447,18047,19423,19861,20983,24481,24571,26161,26407,26573,28387,28927,31231,33023,34403,37087,39103,39503,39551,39727,42787,46831,48767,48991,50263,50647,52201,52321,52813,53147,56773,58271,58367,65983,66047,71551,79087,79103,91621,97927,98047,101293,106291,115823,116447,116537,125897,131063,131071,143743,144061,144167,144383,147073,154591,154723,155383,156691,156971,167863,183487,190753,194911,195071,195967,196583,202591,208807,210943,233083,249727,251263,262111,262127,263071,283111,288383,296551,309823,312643,313381,313931,315967,316391,335743,366787,366973,374771,374783,388111,391711,405157,405781,417271,418303,435661,454183,457087,463291,499423,499711,500167,500953,524221,524287,528127,528383,566911,571903,572311,576031,576671,624727,625663,626761,699007,749543,770047,776221,780287,783421,783487,786271,786431,810343,810367,811561,851863,913063,926581,932303,932863,933607,1004743,1026667,1048447,1048573,1132447,1144621,1153343,1155071,1176583,1178641,1236727,1237441,1237783,1270531,1397761,1495231,1554733,1566847,1568767,1572607,1620631,1674271,1685503,1689607,1700563,1816831,1864591,1864703,1983103,1994623,2069503,2096893,2104567,2113471,2288287,2289247,2357527,2473453,2511407,2546101,2795521,3079627,3088087,3100127,3104887,3109213,3120643,3121087,3135487,3145721,3340927,3401311,3405823,3995647,4194271,4226297,4499863,4578493,5591041,5996527,6152191,6267367,6433303,6647623,6681511,6697087,6749383,6758431,7313407,7995391,8037943,8377087,8421463,8454143,8999383,9059551,9193741,9239071,9429127,9430111,9943873,9995647,10022611,10659871,11184127,11721607,11992703,12534271,12535807,12867583,12984703,13363711,13394431,13605247,14915203,14941951,15990781,16075903,16077463,16777183,16907767,19633183,19886533,22368253,23982271,24412447,25100287,25161727,25970047,26612527,26726047,26726911,26788351,31975711,31981567,33292033,33548287,33554167,36238303,36612607,39845887,40738021,44728351,45083263,49209343,49217527,50145301,50200543,54001663,54493183,58424383,63918661,63926143,63963007,64121983,66572383,67108351,67268671,67631071,73924511,81001471,81314047,89456671,90166183,98435053,100278271,100646911,100650623,103068373,106450111,109051903,119535607,127860223,127926013,135244201,147099871,195591937,196870111,200555743,213807007,236535421,236593141,255721471,255852511,257239111,270488401,293023231,314128657,391183873,473070841,511442941,511705021,514478221,514478431,536866807,636452863,651802111,721329463,751566847,802224127,865599487,1023410041,1028956441,1073733343,1262961151,1266520351,1293429721,1574961151,1577046271,1701791743,1744827031,1889718091,1892747551,2045763583,2046820351,2147477503,2147483647,2863132543,2885156863,3153539071,3825139711,16366174207,441843891487]

private def readNat (s : ℕ) : ℕ × ℕ := go 32 s 0 1
where
  go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, s, v, _ => (v,s)
    | n+1, s, v, power =>
      let b := s%256
      let w := v + b%128*power
      if b < 128 then (w,s/256) else go n (s/256) w (128*power)

private def readFactors : ℕ → ℕ → List ℕ × ℕ
  | 0, s => ([],s)
  | n+1, s =>
    let (rest,s') := readFactors n (s/512)
    ((factors[s%512]?).getD 0 :: rest,s')

private structure Spec where
  root : Node
  prior : ℕ
  before : Position
  after : Position

private def mkPos (offset index next : ℕ) : Position :=
  ⟨offset,index,if next=0 then endIndex else index+next-1⟩

private def decode (s : ℕ) : Spec :=
  let level := s%64
  let threes := (s/64)%2
  let exponent := (s/128)%256
  let len := (s/32768)%16
  let (xs,j) := readFactors len (s/1048576)
  let (prior,j) := if (s/524288)%2=0 then (0,j) else readNat j
  let offset := j%65536
  let index := (j/65536)%524288
  let (nx,j) := readNat (j/34359738368)
  let (dOffset,j) := readNat j
  let (dIndex,j) := readNat j
  let (dn,_) := readNat j
  ⟨⟨level,xs.foldl max 0,threes,2^exponent,xs⟩,prior,
    mkPos offset index nx,mkPos (offset+dOffset) (index+dIndex) dn⟩

private def state (p : Spec) : MathFleet.W114.ZeroThree.State :=
  (p.root.level,p.root.lower,p.root.scale,p.root.factors)

private structure Zero (s : ℕ) : Prop where
  proof : StateValid (state (decode s))

private structure Pos (s : ℕ) : Prop where
  proof : Goal (decode s).root

private def Z {s : ℕ} (h : Zero s) : ZeroCut :=
  ⟨⟨state (decode s),h.proof⟩,(decode s).after⟩

private def P {s : ℕ} (h : Pos s) : PositiveCut :=
  ⟨(decode s).root,h.proof,(decode s).after⟩

private theorem C {s : ℕ} (cuts : List ZeroCut)
    (ok : (runZero (state (decode s)) cuts packet (decode s).prior (decode s).before).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : Zero s :=
  ⟨verifyZeroChunk _ cuts packet (decode s).prior (decode s).before ok⟩

private abbrev runM (p : Spec) (zs : List ZeroCut) (ps : List PositiveCut) : Bool × Position :=
  runMixed zs ps packet p.root.level p.root.lower p.root.threes p.root.scale p.root.factors p.prior p.before

private theorem M {s : ℕ} (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : (runM (decode s) zs ps).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : Pos s :=
  ⟨verifyMixedChunk _ zs ps packet (decode s).prior (decode s).before ok⟩

private lemma a0 : Zero 0x84060c5c240028000d0f80e060200c64a93a4a4 := C []
private lemma a1 : Zero 0x3e8036026040051401886403020181c4c31ca5 := C []
private lemma a2 : Zero 0x3e60754b61a0013000681c07030100632318a6 := C [Z a0,Z a1]
private lemma a3 : Zero 0x42031c260300009a401d45812038183c3231f24 := C []
private lemma a4 : Zero 0xebb86038033d00ab388fc5a06018c898a9434a0 := C []
private lemma a5 : Zero 0xc074cc41c018880441306403030b47e713ab21 := C [Z a4]
private lemma a6 : Zero 0x1440644000788024f80641c4802d0300c98873ada0 := C []
private lemma a7 : Zero 0x3e05c07a1200c3c022064030301c5a3f31ea3 := C [Z a5]
private lemma a8 : Zero 0x1a04ea401b005fa01101e018180e2d296a5 := C [Z a7,Z a6]
private lemma a9 : Zero 0xc06f15301e50040800ea03028180e12292a7 := C [Z a3,Z a8]
private lemma a10 : Zero 0xa80cc96808070f01264b0f0020304034e2a943022 := C []
private lemma a11 : Zero 0x2900d084018083e016d6480c080806878e34c433a0 := C []
private lemma a12 : Zero 0x22ae1204009290175549c43c080200d4ed8435a1 := C []
private lemma a13 : Zero 0x400f604020083d016d388781a080200d4ec943021 := C [Z a11]
private lemma a14 : Zero 0x1c00c6368180a510211648f00203040795efc434a0 := C []
private lemma a15 : Zero 0x66620001c8016fc0572c91e00406080f1c56cd84bca0 := C []
private lemma a16 : Zero 0x2401e33f01016f8053ca91e004060806878e2b64b622 := C [Z a15]
private lemma a17 : Zero 0x900ff00e40100a1801d0548f0020304078e2af431a2 := C [Z a14]
private lemma a18 : Zero 0xe80d58f00805dc00f338834100401804788742923 := C []
private lemma a19 : Zero 0x53058402dc010142e035e710f03410040180478a94af23 := C [Z a17,Z a16]
private lemma a20 : Zero 0x40f790820041c80b69c43c0d0401006a73a623 := C [Z a13,Z a12]
private lemma a21 : Zero 0x8d745450034800889c41a080200c788e3a723 := C []
private lemma a22 : Zero 0x928100803dd80a99c43c0d04010789f3aa23 := C []
private lemma a23 : Zero 0x2586ec825309005ca00e51e0040604040343c71425a4 := C [Z a18,Z a21,Z a10,Z a22,Z a20,Z a19]
private lemma a24 : Zero 0x47018c0c3401c8a07433b64804060834a916d464c89c := C []
private lemma a25 : Zero 0x102941e0301c0e072ab6521a4100601805933b4bf1d := C [Z a24]
private lemma a26 : Zero 0x7103af4e0101b6806e0a9388040606041a548b64baa0 := C [Z a25]
private lemma a27 : Zero 0x230241339080d8c035738804060403020d2a442a22 := C [Z a26]
private lemma a28 : Zero 0x1402ce00cd0280d100324348200c04018047e71427a3 := C [Z a27]
private lemma a29 : Zero 0x43e2c13040802c180660781a080200c023c39d25 := C [Z a23]
private lemma a30 : Zero 0x280c6820c01089045c64a241006028b0d30a4381f := C []
private lemma a31 : Zero 0x2881471901010870444448941006028b0d2a943221 := C [Z a30]
private lemma a32 : Zero 0x10ec00fc08d3823b1a458050302064a23a9a2 := C []
private lemma a33 : Zero 0x1f2018d091d026ea0920a9428c84a08161c54ad84c61f := C []
private lemma a34 : Zero 0x6a01a61830029880932d8642144a08161c5930b4cc1d := C []
private lemma a35 : Zero 0x28276056802ad80962c9388b00a08068950ae54be1e := C []
private lemma a36 : Zero 0x14a3380017d8171c04db72a144a0d02aa5a8fc4409d := C []
private lemma a37 : Zero 0x2c00d68001428179204db549c40a0d12a1590ee43e1e := C []
private lemma a38 : Zero 0x1700cd0000e40161c04b66a2a4e20512a1590d84439e := C []
private lemma a39 : Zero 0x29826e1280fe015e804b6642144a0d029c552d443d9f := C [Z a38,Z a36,Z a37]
private lemma a40 : Zero 0x2300c08000e3818eb04f46a1c40a251921592d84409e := C []
private lemma a41 : Zero 0x28e08bd5b018d028ce0932a9388b00a08068950ac84bd20 := C [Z a34,Z a35,Z a39]
private lemma a42 : Zero 0x2fd0af7018b018e028cc093285190941a08028b0e2a94b9a1 := C [Z a41,Z a40]
private lemma a43 : Zero 0x180c78400812b50482428c81a08028b0e2a2433a1 := C []
private lemma a44 : Zero 0xc70151078181344048a428c84a0d040b0e2a5436a1 := C [Z a33]
private lemma a45 : Zero 0x11ae8000c001bd505297e2880c0d44aa5dd0b4461c := C []
private lemma a46 : Zero 0x81430b00c101bd30529511c40a0606a2552ee43b1e := C [Z a45]
private lemma a47 : Zero 0x1cd018305550360a0a4889068200c05161c544c94ba9f := C []
private lemma a48 : Zero 0x2b3f0000ea01a860524511c45805030201aa843120 := C []
private lemma a49 : Zero 0x1480db01a681f1d057a772a51225068194afc4409d := C []
private lemma a50 : Zero 0x2e80d600014481e61057a6a294e20612a2552d84439e := C []
private lemma a51 : Zero 0x28a01a9050103b6e0aea89128341006161c54ac94bd9f := C []
private lemma a52 : Zero 0x80e08e0081cf50555529c45806040344aa843420 := C []
private lemma a53 : Zero 0xb00d60d018200905c26a0940c0538aa193304401d := C []
private lemma a54 : Zero 0x101930419042980c210a64aa0e22c0281811454c59c := C []
private lemma a55 : Zero 0x54019b0626045540c450b64aa05806040968b744ce9a := C []
private lemma a56 : Zero 0x3e01fc082f044be0c410b64aa0e22c030204b454c89c := C [Z a55]
private lemma a57 : Zero 0xa02ed086c044440c40d8128200c2c38aa1930b4c61d := C [Z a56]
private lemma a58 : Zero 0xb01880501048380c6cc9540b00a06040344afc4ba1e := C []
private lemma a59 : Zero 0xb49802020c705dc64aa0e22c030204ad543a9e := C []
private lemma a60 : Zero 0x2704ed2001042600c18c9541c45805030204ad84bd9e := C [Z a54,Z a57]
private lemma a61 : Zero 0xa78a8082569065a772a0e2050309553454409c := C []
private lemma a62 : Zero 0x2d80c90b860260406776c2a44a0602aa1a8fc4401d := C []
private lemma a63 : Zero 0x880de12808252d06506c2a44a06029c550ee43e1d := C [Z a61]
private lemma a64 : Zero 0x4ba0a37827c806ad802a44a0d032a1f90b4439b := C []
private lemma a65 : Zero 0x500d30000d80284706c67e2a00a0606aa5dd0a4401c := C []
private lemma a66 : Zero 0x3b81c61b928276e0691772a44a0d0301550fc43a9d := C [Z a64,Z a65]
private lemma a67 : Zero 0x1a02511bbc0271b0691541c40a060689552ee4381e := C [Z a66]
private lemma a68 : Zero 0x9f4453c1257831fb5150710309552d53ba9e := C []
private lemma a69 : Zero 0x109b101900203ffa0b5625068200c05161c550c94b79f := C [Z a53,Z a59,Z a60,Z a58]
private lemma a70 : Zero 0x1384ce00c680824ae063b548941a06029c550d44379f := C [Z a68,Z a63,Z a62,Z a67]
private lemma a71 : Zero 0x102db98814e81a3d0524448341006028b0e2a2430a1 := C [Z a48,Z a47,Z a46]
private lemma a72 : Zero 0xa7548000bbc0cf582922241a08030b0e2a03ada1 := C []
private lemma a73 : Zero 0x6b74052d0542a0dfec9510200c2c38a9590d84c81d := C []
private lemma a74 : Zero 0x881558280c5029b806ff388b00a060403464a242e22 := C [Z a73]
private lemma a75 : Zero 0x17807e800d2220121a0480388b00a0806894648543022 := C [Z a43,Z a44,Z a42]
private lemma a76 : Zero 0x1140fa1a4940818820b8c84a080301458693a623 := C [Z a31,Z a32]
private lemma a77 : Zero 0x2418ed82d122812190480190941a0803014587142aa3 := C [Z a75,Z a72,Z a71,Z a52,Z a51,Z a50,Z a49,Z a69,Z a70,Z a74]
private lemma a78 : Zero 0x5006f408067c15ba039e8c80605040344a3c3a224 := C []
private lemma a79 : Zero 0x2712c0d5050040b8105c0605030201a2531826 := C [Z a76,Z a77,Z a78]
private lemma a80 : Zero 0x8203564c1a0b5601dc8641607010024831da4 := C []
private lemma a81 : Zero 0x34064010a0166403b70581c0803010024039da4 := C []
private lemma a82 : Zero 0x406b80006bc179b03db1c47c03020b880a73ad1f := C []
private lemma a83 : Zero 0xed80c6829d82e7d07b1388f80203020f0807f42f1f := C []
private lemma a84 : Zero 0x1881fd259e02e7c07b1200f05c04018047c7142ca0 := C [Z a83,Z a82]
private lemma a85 : Zero 0x2e0b0cc8740b8281e60340e03010060131626 := C [Z a84]
private lemma a86 : Zero 0x536705030617610262c0403c285029c24 := C []
private lemma a87 : Zero 0xabb8000c6032c308553890028080280caaa943021 := C []
private lemma a88 : Zero 0x1e03f80e360c9102138801404014065531e23 := C [Z a87]
private lemma a89 : Zero 0x2031008880c5d4206864010183c283d31d24 := C []
private lemma a90 : Zero 0x100f5cf40418ba040c0501e080280c023239ca5 := C [Z a89,Z a88]
private lemma a91 : Zero 0x1f3018503290676a10d6a4388c80208160f0e6a94be9c := C []
private lemma a92 : Zero 0xc8014f81b00337e086b388fc6401040b078734329e := C [Z a91]
private lemma a93 : Zero 0xc0ebc0d8c19bd84358f0580800880643f3a721 := C [Z a92]
private lemma a94 : Zero 0x1009fe14ce0cddc21ac3c080300c022031825 := C [Z a93]
private lemma a95 : Zero 0xd806500007281b4c0455aa4b62b090200afc3af21 := C []
private lemma a96 : Zero 0x56056e3c9c0d8002234b62b090200a7132323 := C [Z a95]
private lemma a97 : Pos 0x7afa3e400dee022b54a71240b0241032b62 := M [] []
private lemma a98 : Pos 0x11dac40041ca10478104040214e24d160482008bae62 := M [] []
private lemma a99 : Pos 0x4ea238020e32c2350820200fc71268b02006b2962 := M [] []
private lemma a100 : Pos 0x40ba4e8d41c4b846a1c49a2c0904010063a8e3 := M [] [P a99,P a98]
private lemma a101 : Pos 0x101ec233306f4a115a4816048200529c64 := M [] [P a97]
private lemma a102 : Zero 0x94c00003540eb5c25240606040b4dca532322 := C []
private lemma a103 : Zero 0xa806400006e81e1f04cc3310a71218200a033ad21 := C []
private lemma a104 : Zero 0x2ab8a8583ba3097e5e214e243168200a0343321 := C []
private lemma a105 : Pos 0xa1dc70041eed84cf3252a71218b410063b260 := M [] []
private lemma a106 : Zero 0xd02b100d83eb209fb7e10c5a080300d93014389e := C []
private lemma a107 : Zero 0x80fd1e8083ead09de4c9c4862d0401806c943420 := C [Z a106]
private lemma a108 : Pos 0x840684c820206305124a5f8ac5290c5a083bd5e := M [] []
private lemma a109 : Zero 0x2c80c4828c842fe0ab19d80c0c0821b25994b43f9c := C []
private lemma a110 : Pos 0xc0e00003a0111f02c3668fc68b254a0833add := M [] []
private lemma a111 : Zero 0x815c9b80842f20aad663254a71218200c034381f := C [Z a109]
private lemma a112 : Pos 0x140a70a4042215857234592a53890c10033b5df := M [] [P a110]
private lemma a113 : Pos 0x40b28d850201e85102b152a53890c5a083b860 := M [] [P a108]
private lemma a114 : Zero 0x3780c31800841870a56582a54a71218200c0343720 := C []
private lemma a115 : Pos 0x516c01bc210685432d152a53890c5a063b860 := M [] []
private lemma a116 : Zero 0x12d0408842970aa561aa54a71168200c03436a0 := C []
private lemma a117 : Zero 0x180e10e01046790b475e2d15271218b40c0543aa0 := C []
private lemma a118 : Zero 0x13bf0000d2845940b2d55aa4e243168200c0543421 := C []
private lemma a119 : Pos 0x2184689c23090596ab15271218b410053b1e1 := M [] []
private lemma a120 : Pos 0x42e400a213820018510294e243168200c033ab62 := M [Z a114,Z a116,Z a111] [P a113,P a115,P a112]
private lemma a121 : Pos 0x1180e28d8041dd104b2214e243168200a033aa62 := M [Z a104,Z a103] []
private lemma a122 : Zero 0x44031c088c0f4b026691471218b40c05326a2 := C []
private lemma a123 : Pos 0xe03d0803a0f6fc26792a71218b4100632862 := M [] [P a105]
private lemma a124 : Pos 0x102513580845930b28549c4862d040180a0342e62 := M [Z a118,Z a117] [P a119]
private lemma a125 : Pos 0x16d6280e122302e890a79168200a0332362 := M [] []
private lemma a126 : Zero 0xec40824120a82e790079168180a0332222 := C []
private lemma a127 : Pos 0x2b24202125202ef0ab56014a79168200c03b2462 := M [] []
private lemma a128 : Pos 0x7862f01338041dc004a49c4862d040180a033a4e3 := M [Z a122,Z a107] [P a121,P a123,P a120,P a124]
private lemma a129 : Zero 0x32ce0e3c11ef02e5ce843040180a0331da3 := C []
private lemma a130 : Zero 0x1203b80003ca0ea702524dc2d040180a0331ca3 := C [Z a102]
private lemma a131 : Pos 0x42072edc28120a02e78f22d040180a0331de3 := M [Z a126] [P a125,P a127]
private lemma a132 : Pos 0xc0340461c12964309cf87116840100632562 := M [] []
private lemma a133 : Pos 0x2034a241a12ec033126d0b388b4200333060 := M [] []
private lemma a134 : Pos 0x660516641c12ebc331216712e0b4200332be1 := M [] [P a133]
private lemma a135 : Pos 0xba07149c0412dd832ace25c168400a0332362 := M [] [P a134]
private lemma a136 : Pos 0x1104b07901096ea19505c168400a0329ae3 := M [] [P a135]
private lemma a137 : Zero 0x140186061109b4a1a4260240b40a0329ca3 := C []
private lemma a138 : Pos 0x594d140309d301a8e5b268b4100629ee3 := M [] []
private lemma a139 : Pos 0x2403fc5a0213934350c9a2d080200c0331e64 := M [] [P a138]
private lemma a140 : Pos 0x102bc556609402184e4516840100629b64 := M [] [P a132]
private lemma a141 : Pos 0x5068c01c7010967a18f848168400a0329a64 := M [Z a137] [P a136]
private lemma a142 : Zero 0x3d33060f0a22a1b83317e00c0c083cb2617814cf9c := C []
private lemma a143 : Zero 0x1e5700750a3fa1bef5885b24f2080300e77814d21b := C []
private lemma a144 : Zero 0xb66280e0a5441bf758859e424080300e77894cd1b := C []
private lemma a145 : Zero 0x5349a061614c20388eb10b649e424080300e778a5571b := C []
private lemma a146 : Zero 0x288039e47150a3921bbf3b0181810123cb2617584c79c := C [Z a143,Z a144,Z a145]
private lemma a147 : Zero 0x55018839520a83a1c4d3b018181012181e593694c31c := C []
private lemma a148 : Zero 0x29258000ce853d20e269d81810121832617654431c := C []
private lemma a149 : Zero 0x1601b41e100a2281b830b649e424080300df9314c51d := C [Z a142]
private lemma a150 : Zero 0x5505dd0180160a3901bbf0b649e4601204018073b4c09d := C [Z a146,Z a148,Z a147]
private lemma a151 : Zero 0x1300c78aa4855300e77649e4601203015f92d43c9d := C []
private lemma a152 : Zero 0x15a1c010a1721b14fc018140c08181e593024bd1e := C []
private lemma a153 : Zero 0x107e601b9010a2261b4cfc018181012181e5930b4bf1e := C [Z a149,Z a150]
private lemma a154 : Zero 0x1018f30130ae8e1d41263880c0c08181e593434c51c := C []
private lemma a155 : Zero 0xbd0102056a30e9885b24f230031c6051a4489d := C []
private lemma a156 : Zero 0x1c303b15d050ad441d31023880c0c08181e5930b4c31e := C [Z a155,Z a154]
private lemma a157 : Zero 0x404f15d060ad421d30c93c8c010060280ce3024ba9f := C [Z a156]
private lemma a158 : Zero 0x2f0af0028a020a1701b14c93c8c024080301406fc4b69f := C [Z a152,Z a153,Z a151]
private lemma a159 : Zero 0x31cc10bc2b14074a324f23009014e2fe3b59f := C []
private lemma a160 : Zero 0x2e01ac10130b2e21e26fc5480c0a06041e5b3024c09e := C []
private lemma a161 : Zero 0x1311d4038b010a0a21b0c71018140c08090c0f2c94b420 := C [Z a158,Z a159,Z a157]
private lemma a162 : Zero 0x713f4039d020a0a01b0c791804810060280ce2a94b3a1 := C [Z a161,Z a160]
private lemma a163 : Zero 0xb3003385b260f6964a94e208090c10b344411e := C []
private lemma a164 : Zero 0x18401b11a2c0b73c1f4aa94290c2408019c54ad94c21f := C []
private lemma a165 : Zero 0x1e37805750b8bc1f7e85218c024080280ce2a94b7a1 := C []
private lemma a166 : Zero 0x2b0aca01da8184fcd0d833880c0a0604048607942a22 := C [Z a162]
private lemma a167 : Zero 0xf1025180c60185ab40f383880c0a08090c0868542e22 := C [Z a163,Z a164,Z a165]
private lemma a168 : Zero 0xe68d5002608204fcc0d83218c02408030140671428a3 := C [Z a166,Z a167]
private lemma a169 : Zero 0xf1f06d702f2e87e896c0a06040488e713a7a2 := C []
private lemma a170 : Zero 0x20320048a17c7c3fb88e1004018066731f23 := C []
private lemma a171 : Zero 0xbac41210177e83f208e1208020065932023 := C []
private lemma a172 : Zero 0x109e80006f02fed8811b64b6050912192fc3b79e := C []
private lemma a173 : Zero 0x178064c0d74307a8826bf1921202971b3213bc1d := C []
private lemma a174 : Zero 0x1980db829b861f4105283b640605081c593434409c := C []
private lemma a175 : Zero 0xf43a80016e863d31062a742db203083266d6344f9a := C []
private lemma a176 : Zero 0xee00f18001df8637110629b409921001b66174e44d1b := C [Z a175]
private lemma a177 : Zero 0xe8016904838630e105985b64061038b2605364489c := C [Z a176]
private lemma a178 : Zero 0x3201f80581062dc105781324e21001971b30b4441d := C [Z a177]
private lemma a179 : Zero 0x25834c890d061cc10506c9700605081c5930243b9e := C [Z a174,Z a178]
private lemma a180 : Zero 0x3f80c0018a8655610666d80c0a10181c5930243a1e := C []
private lemma a181 : Zero 0x1004581383860e0103b649c424100280cb8d94351f := C [Z a173,Z a179]
private lemma a182 : Zero 0xc7857e1884060df103b2e00c0a10090c0e2c943120 := C [Z a181,Z a180]
private lemma a183 : Zero 0x4a1946628a1828840ec601208014065c31ea3 := C [Z a182]
private lemma a184 : Zero 0x12037608f6174f83f100c0808048604531f24 := C []
private lemma a185 : Zero 0x1ec6e3813048027d806c180c0a060404860433a024 := C [Z a168]
private lemma a186 : Zero 0x200f6508242efc87e400c0a0604040244739ea4 := C [Z a171,Z a169,Z a170]
private lemma a187 : Zero 0x3c1bf4c41017f484028060508048604831e24 := C [Z a172,Z a183]
private lemma a188 : Zero 0x2e00c5888a067f110b4810e064100400df90b43b20 := C []
private lemma a189 : Zero 0x180fc1501067e010b21c0c824100401406fc42c22 := C [Z a188]
private lemma a190 : Zero 0x164e84cb433a3884d9c46412080200ade3aaa2 := C []
private lemma a191 : Zero 0x4806d5082c34c488a900c0a080804870893a3a3 := C []
private lemma a192 : Zero 0x1a81d500ca80867461097018141010090c87071429a3 := C [Z a190,Z a189]
private lemma a193 : Pos 0xdc89404358208d93209a3c0904010033aa62 := M [] []
private lemma a194 : Pos 0x26a600cc1a9444661684d1e0c8241032a62 := M [] []
private lemma a195 : Zero 0xb37810c06bf011ea270f06412080200ac943021 := C []
private lemma a196 : Zero 0x2b018d3a0c0d99c23f4a501840243c2b9c552e54c21e := C []
private lemma a197 : Zero 0xc018133010db72246c712b8f064120800d4ac94be9f := C []
private lemma a198 : Zero 0x1017cb78786ccb11fa3895c78320904006a5434a1 := C [Z a196,Z a197]
private lemma a199 : Pos 0x7a998008705412d2a1b2512712d8f0100543fdd := M [] []
private lemma a200 : Zero 0x2580d50313871ea1314acd3a6ac91e048117144f99 := C []
private lemma a201 : Pos 0x380fa20098702812ca8132512712d8f0100543e5e := M [] [P a199]
private lemma a202 : Pos 0x5d4100438a6098641192893896c24083b95e := M [] []
private lemma a203 : Pos 0xd81418500871c1131085b2512712d8f024084405e := M [Z a200] []
private lemma a204 : Pos 0x2682ee2c180700b12ca64a24e25b1e0481005437df := M [] [P a201,P a202,P a203]
private lemma a205 : Pos 0xd4036a00f0808700a12ac54a24e25b1e048100543760 := M [] [P a204]
private lemma a206 : Zero 0x80c90000c987373138d54a34e25b1e0200ac843b9f := C []
private lemma a207 : Zero 0x80db0511874b813a302820245b38a5152e543a1e := C []
private lemma a208 : Zero 0x2200c2041c875db13c5649c4b63c0902191014401d := C []
private lemma a209 : Zero 0x4901900001d90eddc27d4bc54a94e25b1e04810e54c81d := C []
private lemma a210 : Pos 0xe00d81735878241423813f1cac95296c7808448db := M [] []
private lemma a211 : Pos 0x7015fb981077c513ea642a54a712d8f0240843edf := M [] [P a210]
private lemma a212 : Pos 0x241385e0083b5409f2a94e25b1e0c824083b1e1 := M [Z a209] [P a211]
private lemma a213 : Pos 0x68c1f6407fc0437c50947224e25b1e04810053ade1 := M [] [P a205]
private lemma a214 : Zero 0x80a90908c3ac209e0a64e25b1e0c824083b0a1 := C [Z a208]
private lemma a215 : Zero 0x500a7050068c39b189c6a34e25b1e0c810053aea1 := C [Z a206]
private lemma a216 : Zero 0x5a00860378f0944200e25b1e0c824053afa1 := C []
private lemma a217 : Pos 0x1c53440fb4043769893e1c4b63c1904810053ab62 := M [Z a216,Z a215,Z a207,Z a214] [P a213,P a212]
private lemma a218 : Zero 0x4301a33c010f7be29b8c9388f024080280d0ce54bc1d := C []
private lemma a219 : Zero 0x180d30100d307b3714da549c47832090150cb443b1f := C []
private lemma a220 : Zero 0x1a203fb018301a70f66c29b486018141012190f0e2a94b7a0 := C [Z a219,Z a218]
private lemma a221 : Zero 0xd380c80e8907aa614bd4300c1012190f0e2a5434a0 := C []
private lemma a222 : Zero 0x1db19f0e87de6156981014103c38aa193184419c := C []
private lemma a223 : Zero 0x5c01c344010fbca2acac9541c4c03c0401407024c09d := C [Z a222]
private lemma a224 : Zero 0x2016ba61507da9155d0181410121e180e2a843020 := C [Z a223]
private lemma a225 : Zero 0xcf835300ef2607a0e147f388f0641204014068642e21 := C [Z a221,Z a220]
private lemma a226 : Zero 0xf881ed2780cf87d34155d38980781204014068942fa1 := C [Z a224]
private lemma a227 : Zero 0xf1056b015986079c71479018141012190f0c07142d22 := C [Z a225,Z a226]
private lemma a228 : Pos 0x4c06fc3006a840080ad89c4ce3c1904010033ab62 := M [] []
private lemma a229 : Zero 0x6412c0063404363a08f615c7832090400a033a5a3 := C [Z a198]
private lemma a230 : Pos 0x142bfe07f8321ba9049e4b63c190481005322e3 := M [] [P a217]
private lemma a231 : Zero 0x407e0109435be08f413878320904010053a623 := C [Z a195]
private lemma a232 : Pos 0x940ab1419c352808cc13478320904010033a6e3 := M [] [P a194,P a193]
private lemma a233 : Zero 0x406400006443fb70ad618c78320904010053a6a3 := C []
private lemma a234 : Zero 0x28037600039e2082c592ce24e1e8c824a632d21 := C []
private lemma a235 : Zero 0x73c06c8559440ac8b1b1c49c3d090400c893ae21 := C []
private lemma a236 : Zero 0x9c07b438022048c58c49c3d19048200632323 := C [Z a235,Z a234]
private lemma a237 : Pos 0x54da7602214c05afe21027e29480103395e := M [] []
private lemma a238 : Pos 0x6ea41054216745bea43027e294904033c5e := M [] []
private lemma a239 : Pos 0x1c80e0d846042670b5ebf14a482004820033b160 := M [] [P a237,P a238]
private lemma a240 : Pos 0x30f610542114c5ad5f0a538920801233260 := M [] []
private lemma a241 : Zero 0x12bf1c01887fd173c8580c204038bde05224459d := C []
private lemma a242 : Zero 0xe100f41e8f887e1173c813dce24820040070b4411e := C [Z a241]
private lemma a243 : Zero 0x1500c2818b88751173901814201220121eefc4349f := C []
private lemma a244 : Pos 0x4c0641580444c50bbcc89f8f85490024053bc5e := M [] []
private lemma a245 : Pos 0x2d58100445520bf9ca617027c1c490403c6dd := M [] []
private lemma a246 : Pos 0x680a4cf030451d8befc09f0a93892080053bbdf := M [] [P a245]
private lemma a247 : Zero 0x3523821f08ccb18280812152fc8142e1f3a4509c := C []
private lemma a248 : Pos 0x24069d481c47080c2dcee751085c0952103cbdb := M [] []
private lemma a249 : Pos 0xd00668ec0447870c7855a771085aa480103c85a := M [] []
private lemma a250 : Pos 0x215c204846b50c1649a21027e2a480103c55c := M [] []
private lemma a251 : Pos 0x407e9fc2047078c2dcea210b813f152103ca5c := M [] [P a248]
private lemma a252 : Pos 0x13ae80c3050917319bcb1cee532285900200344e5a := M [] []
private lemma a253 : Pos 0x80f700da008910919a59dca6450b81100200344bdb := M [] [P a252]
private lemma a254 : Pos 0x1017980fb07090b3198394c8a17027e100200344a5c := M [] [P a253]
private lemma a255 : Pos 0x73d240109039193b9348a04fc5490020034485c := M [] []
private lemma a256 : Pos 0x1880d2a407892871ac593409f8a9241002003443dd := M [] []
private lemma a257 : Zero 0x980d9830488cb6182687c2e04fc54920801044b1d := C [Z a247]
private lemma a258 : Pos 0x30139c07fc4c46b48c1644217027e2a480103c4dd := M [] [P a250,P a251,P a249]
private lemma a259 : Pos 0xda0403047e80c95c8617027e2a490403c7dd := M [] []
private lemma a260 : Pos 0x1e3515988932c1b0d94c2e04fc241002003445dd := M [] []
private lemma a261 : Zero 0x31aa8219093a01b389143e04fc200400b294499c := C []
private lemma a262 : Zero 0x3500e603198939f1b380284080a97e40a1f224471d := C [Z a261]
private lemma a263 : Pos 0x1a06f483490508cb5182685c09f8a92410020034435e := M [Z a257] [P a258,P a259,P a255,P a254,P a256,P a260]
private lemma a264 : Zero 0x38158031a0939e1b3887c09f8a92410020054429e := C [Z a262]
private lemma a265 : Pos 0xd44c01c4a670d9f44204fc5490020053bc5e := M [] []
private lemma a266 : Zero 0xd250117095991bc487c2df8a92410024104449e := C []
private lemma a267 : Pos 0x1c895083cf2908c6d1826813f15248200400a0343adf := M [Z a264] [P a263,P a265]
private lemma a268 : Zero 0xec066c0c2445cb0c0fbf5f8a92404820053b49f := C []
private lemma a269 : Pos 0xeb80e60897895981bc485bf1524820048200343cdf := M [Z a266] []
private lemma a270 : Zero 0x20024520138874117397b9c49040090400a0343220 := C [Z a243,Z a242]
private lemma a271 : Zero 0x33bd03328865e171e70aa4e248200480a03436a0 := C []
private lemma a272 : Pos 0xa012b006990044a58bbcbe152712410024053b560 := M [] [P a244,P a246]
private lemma a273 : Zero 0x9da4559c436c0b923c552712410020053b420 := C []
private lemma a274 : Pos 0xd10b4203db0508b95181f7e2a49040090400a0343460 := M [Z a268] [P a267,P a269]
private lemma a275 : Pos 0x210f884deb30865d171e549c49040090400a03431e1 := M [Z a271,Z a273,Z a270] [P a272,P a274]
private lemma a276 : Zero 0x1e406540c104ba70dedaace2482004820053ae21 := C []
private lemma a277 : Pos 0x1c09f8c2b300442048b491c49040090400a033a862 := M [Z a276] [P a240,P a239,P a275]
private lemma a278 : Zero 0xc200c1000143099801c369d408101025326174e44b1c := C []
private lemma a279 : Zero 0x183f1f1d89a4b1c36a1820204025326174e4471c := C []
private lemma a280 : Zero 0xbb97c000f344c5c8e1b42d927125022052c3c19d := C []
private lemma a281 : Zero 0x3f80ea000169899331c3685b24e24a08022053a4469d := C [Z a278]
private lemma a282 : Zero 0x5825b9f01e7898b71c36649c49440080200b024389f := C [Z a280,Z a281,Z a279]
private lemma a283 : Zero 0x1fac820589bcc1cc45aaa4fc71200400c034379f := C []
private lemma a284 : Pos 0xd300f8328089bcb1ca9549f8e24d200400c0343660 := M [Z a283] []
private lemma a285 : Zero 0x2701c41e0313b8a3a4cab54a14e24d2004820084c11f := C []
private lemma a286 : Pos 0x6401823d0f13df03ac6c9429c49a400904010034bbdf := M [] []
private lemma a287 : Pos 0x2a81f63f0089d9d1d22429c49a40090401003431e1 := M [Z a285] [P a286]
private lemma a288 : Zero 0xbf8000c009ce11d0e401c49a40090400c03430a1 := C []
private lemma a289 : Zero 0x17b2822b0a0261da34c1c48012080200c0342d21 := C []
private lemma a290 : Pos 0x5b01004505c8ed3a98e24d2004810033ade1 := M [] []
private lemma a291 : Zero 0x457008544d968e479ece24d2004820033ad21 := C []
private lemma a292 : Zero 0x213401544fc48ed0228e24d2004820063ae21 := C []
private lemma a293 : Pos 0x66c0af5f4444dc48e489f8e24d200400c033ace1 := M [] [P a284]
private lemma a294 : Zero 0x3023018409fd61da0469c49a40080200c0342fa1 := C []
private lemma a295 : Pos 0xf064781610089b2c1c8b389348012080200c0342c62 := M [Z a291,Z a288,Z a292,Z a294,Z a289] [P a293,P a287,P a290]
private lemma a296 : Zero 0x7c01ad0002a91452c3c8f3a64a94200842b9e053b4d499 := C []
private lemma a297 : Zero 0x17734c021477a3c8f4373a14101020326774b4d418 := C []
private lemma a298 : Zero 0x1a9019a3a6214a543da94b8121410102032677504d518 := C []
private lemma a299 : Zero 0x1dc01f4018d03147783c8f3b64a94801004215cf434d099 := C [Z a297]
private lemma a300 : Zero 0x1a3048f01c704147763c8f0273a14101020295933b4cf1a := C [Z a299,Z a298]
private lemma a301 : Zero 0x402a60002aa1452a3c8f0273a14101052b25f93a4d31a := C [Z a296]
private lemma a302 : Zero 0x1806b04ce850dd8f049c49c40080180a7e3ac21 := C []
private lemma a303 : Zero 0xf04ca81429d8a1ba1e09028181010091009c7142ba2 := C [Z a302,Z a301,Z a300]
private lemma a304 : Pos 0x1603444c0229cd47c6cb240090401003320e3 := M [] []
private lemma a305 : Pos 0x1051f815d6022102059e49040090400a0331fe3 := M [] [P a277]
private lemma a306 : Zero 0x40624249c53560f8915c8012080180a033a2a3 := C []
private lemma a307 : Pos 0x1436740e14044d7c0e3a1348012080200c033a3e3 := M [] [P a295]
private lemma a308 : Zero 0x9d5c1060532a8f8714c8012080200a033a2a3 := C []
private lemma a309 : Pos 0x1aae661629f5c7d04b640090200c0531fe3 := M [] []
private lemma a310 : Pos 0x27e400220f2459648a40090401006320e3 := M [] []
private lemma a311 : Zero 0x12b50db30a96b1feb5e1c48a4319048100643421 := C []
private lemma a312 : Pos 0x2ac94808a8d61fbb549c48a43190481006434e1 := M [] []
private lemma a313 : Zero 0xa00c68000d08aaab20585e2a4f843190481006436a0 := C []
private lemma a314 : Pos 0x80552701a2a97c814cf84319048100632462 := M [Z a313] []
private lemma a315 : Pos 0x80a958808546a8fdd9c48a431904810063ab62 := M [Z a311] [P a312]
private lemma a316 : Pos 0x50946c042a7e88074f24519048100632462 := M [] []
private lemma a317 : Zero 0x45c08062a29c7edcde4319048100632322 := C []
private lemma a318 : Pos 0xc6a0e022af9082588202011245218481006b2562 := M [] []
private lemma a319 : Zero 0x3aa000da2b11c830dd843190480a0332421 := C []
private lemma a320 : Zero 0x162ab0001cd8aed5211372aa40612241b8e30b4409d := C []
private lemma a321 : Zero 0x23b90000dc8afb7211385bf1520337322052244d9b := C []
private lemma a322 : Zero 0x1014e00014f0af522113641b890120280d52fc43a1e := C [Z a321]
private lemma a323 : Zero 0x14f00f3098a0ae6c2100389b890120280d52e54381e := C [Z a320]
private lemma a324 : Zero 0x19310000ca0b13f213685bf0063237326052244a9b := C []
private lemma a325 : Zero 0xb68f0c8b0772115649c490320901406e04369e := C []
private lemma a326 : Zero 0x2016c908d0b0762115018142432241b8e2c94349f := C [Z a325,Z a324]
private lemma a327 : Zero 0x9b4589056de90721c4dc481904806a53b120 := C []
private lemma a328 : Pos 0x51acd4a8597f90d9ddd52793892024053badd := M [] []
private lemma a329 : Pos 0x4072d1404595e90d7d5552793892024053b95e := M [] [P a328]
private lemma a330 : Pos 0x814e31808b2bc219954a24f271240480a03437df := M [] [P a329]
private lemma a331 : Pos 0x1900d40c9d0b6a022b58139552a53c9c490034465c := M [] []
private lemma a332 : Pos 0x1d00c7b1830b61122527e39552a53c92024034425c := M [] []
private lemma a333 : Pos 0xb01f800ca808b5e3223f642a54a7938920240343f5e := M [] [P a332,P a331]
private lemma a334 : Zero 0x2400cb0000ef0b82a23087281424483caa556fc4419c := C []
private lemma a335 : Zero 0x226e350b171fa4610bc549e4e248190480a034be1f := C []
private lemma a336 : Pos 0x10c0e6c060c08595510c0224f271240480a033ae60 := M [] [P a330]
private lemma a337 : Pos 0x2c81cbb5820b80422f0549e4e248190480a0343560 := M [Z a334,Z a335] []
private lemma a338 : Zero 0x806341810590e90bd208f271240480a033ad20 := C []
private lemma a339 : Pos 0x1013e807a0045ac51104184040294f271240c82403bb260 := M [] [P a333]
private lemma a340 : Zero 0x588085c5a941103264f271240c824033b120 := C []
private lemma a341 : Pos 0x2ea600d42d35488192a7938920641232f60 := M [] []
private lemma a342 : Zero 0xe359814245cf591ad80c864838a251aa53b69f := C []
private lemma a343 : Zero 0x2480d08000f50baf4236064aa124430901406fc43a9c := C []
private lemma a344 : Pos 0x1e8066474645e0811b210404029512712410c2403bb360 := M [] []
private lemma a345 : Zero 0xa70077814405cf211ada3512712410c0a033b020 := C [Z a342]
private lemma a346 : Pos 0x1bc174498445cf191ad904040224e248218480a03bace1 := M [Z a345,Z a343] [P a344]
private lemma a347 : Pos 0x15c3e280f8438590990bd1e4e248190480a033abe1 := M [Z a338,Z a340] [P a336,P a341,P a339,P a337]
private lemma a348 : Pos 0x37018f0001c615a3641c8672410c64032a262 := M [] []
private lemma a349 : Zero 0x1e11d0032c6e2b6a88390dc48190480a0332222 := C [Z a327,Z a323,Z a322,Z a326]
private lemma a350 : Pos 0x3ee039486022b0808284b843190480a0332262 := M [Z a319] []
private lemma a351 : Pos 0x128571c121c3c590910bd1c49043190480a033aa62 := M [] [P a347,P a346]
private lemma a352 : Zero 0x1e80d005810bdea23b272aa4d643090200b4e43d1d := C []
private lemma a353 : Zero 0x213081168bed123bf641c40a0821aa5f3434429c := C []
private lemma a354 : Zero 0xf00ca0d2b0bf9323c585b20e2080910df3294459c := C []
private lemma a355 : Zero 0xd139899c0c08f23eb949ac860802b22053b4451b := C []
private lemma a356 : Zero 0x3480da09a00c08723eb813200a08219adf9294439c := C [Z a355]
private lemma a357 : Zero 0x2816f8f828c04023df7e2a4d6430401591024411d := C [Z a356]
private lemma a358 : Zero 0xc01ca11170be9923bd641c40a080910d52f943a9e := C [Z a353,Z a354]
private lemma a359 : Zero 0x1700ff0b808bd9b23a6388141012219ad52e54389e := C [Z a352]
private lemma a360 : Zero 0x2f00cc8d2b8c25a242e649c40a081910df34343f9c := C []
private lemma a361 : Zero 0x2014f0d00c10c22f242e7c90c6408029c5930243e1d := C [Z a360]
private lemma a362 : Zero 0x3fab89210c39f244b813240a081910df9234419c := C []
private lemma a363 : Zero 0xf800f60ba18c39e244b7e1ac863204015930243e1d := C [Z a362]
private lemma a364 : Zero 0x2381d48e80e00c1f1242e649c40a08090c886f94379e := C [Z a361]
private lemma a365 : Zero 0x38034d1a00e08c1f0242e3590c641204014e2c94351f := C [Z a364,Z a363]
private lemma a366 : Zero 0x1b03e6807549c5eba11c69ac8632090200a713ab21 := C [Z a359,Z a358,Z a357,Z a365]
private lemma a367 : Zero 0x94070800079c62d1123281410121910c94713aa22 := C []
private lemma a368 : Zero 0x3ce215e03b0502f5cc8e340a08090c8866b322a2 := C [Z a366]
private lemma a369 : Zero 0xdc0601040463a2123e5480612269c5517e3be9d := C []
private lemma a370 : Zero 0x565247111919e4a11524480c1043269c553814cd9d := C []
private lemma a371 : Zero 0x4701e4790f1909849aca93893486120400d13524c31e := C [Z a370]
private lemma a372 : Zero 0x80144ad018c742247c01820244326998e2a84351f := C [Z a369]
private lemma a373 : Zero 0x5702cd0191101909649ac8901820244326998e2a94be1f := C [Z a371]
private lemma a374 : Zero 0x3201a80510193be4ace713313486320902006a94bba0 := C []
private lemma a375 : Zero 0xd180c48a330cb1e256f549c4dc4d190490ab44411e := C []
private lemma a376 : Zero 0xb00c604128cc252583018181012269b8e2a84319f := C []
private lemma a377 : Zero 0x1301578a00c78caf5256f389b89a3209020068543420 := C [Z a375]
private lemma a378 : Pos 0x9c060cac1066db12d3a24fc79389340c033b2df := M [] []
private lemma a379 : Zero 0x66000661a1d44d1d1c813f19289429e410034ce1a := C []
private lemma a380 : Pos 0x1f401e95b011a0f64c9efc64a250a792684810034c45c := M [Z a379] []
private lemma a381 : Zero 0x249120219fba4c36b854a250a793893424034c69d := C []
private lemma a382 : Pos 0x1d803c901ae1c19f6e4bf8a944a14f2712684810034c15e := M [Z a381] [P a380]
private lemma a383 : Pos 0xe5827400e0008cf2525ea44a14f271268481003437df := M [] [P a382]
private lemma a384 : Zero 0xb401308d1f726aa4c214f2711904810034361f := C []
private lemma a385 : Pos 0x80c914808d36926c0541e4e24d090200c03432df := M [] []
private lemma a386 : Zero 0xa8030a8d31926ba4c224f271090200c034331f := C []
private lemma a387 : Pos 0xd03c300e9008cf2425e6429e4e24d19048100343560 := M [Z a384] [P a383]
private lemma a388 : Pos 0x601749c8d0d2aa26b8449e4e24d090200c0343260 := M [Z a386] [P a385]
private lemma a389 : Pos 0x580794fc0466c812cd9f8f271268c80c033b060 := M [] [P a378]
private lemma a390 : Zero 0x2a684008ce8a25da401e4e24d190480c0343420 := C []
private lemma a391 : Pos 0x986d88178008cd8925973c9c49a32090200c0342fe1 := M [Z a390] [P a389,P a387,P a388]
private lemma a392 : Pos 0x29a8c43c6a1f13839f8e24d218c80c033aee1 := M [] []
private lemma a393 : Zero 0x7041e4c07d4106398123d1989a431904810033a9a2 := C [Z a372,Z a373,Z a374]
private lemma a394 : Zero 0x20316042a333f49644e04d218c8240632722 := C []
private lemma a395 : Zero 0x5412e8880704656192b79b89a32090200c033a622 := C [Z a377,Z a376]
private lemma a396 : Zero 0x118801986367123d18c9a431904810063aa22 := C []
private lemma a397 : Pos 0x87ce81f0008cd882593389348632090200c0342e62 := M [] [P a391,P a392]
private lemma a398 : Pos 0x25bd5c046a9293b99e49a32090200c033a762 := M [] []
private lemma a399 : Zero 0xa35981c706b5213ea9f8e24e03014f2893b21f := C []
private lemma a400 : Zero 0xc380c08001440d70f27dc3c814101219138e285434a0 := C []
private lemma a401 : Zero 0xcc0306061a3575c9f480c081910c9c67325a2 := C []
private lemma a402 : Zero 0x2c017283b30d65a27d50281810121910c9c7142da2 := C [Z a399,Z a400]
private lemma a403 : Pos 0x40f2603d43c2a2307edc8a43190481006322e3 := M [Z a317] [P a315,P a316,P a314,P a318]
private lemma a404 : Pos 0x8245760bd8042b07c82849043190480a03321e3 := M [Z a349] [P a350,P a348,P a351]
private lemma a405 : Zero 0xa5e409d86c0c93f695c8632090180a033a4a3 := C []
private lemma a406 : Pos 0xe87a881bb404634412329348632090200c033a5e3 := M [Z a396,Z a393,Z a395,Z a394] [P a397,P a398]
private lemma a407 : Zero 0xf812bc28e86ad513e91388632090200c053a523 := C [Z a401,Z a402]
private lemma a408 : Zero 0x2255c03b0822f5688e349443190481005321a3 := C [Z a368,Z a367]
private lemma a409 : Pos 0x2c018810331b234507e5c228c824102a162 := M [] []
private lemma a410 : Pos 0x3320360421436b90a2051284389709a12330df := M [] []
private lemma a411 : Pos 0x2d9c11606dea9451104040224e25c268482003baf60 := M [] []
private lemma a412 : Pos 0x1807b2700236a08a1e4b84d19048200332462 := M [] [P a410,P a411]
private lemma a413 : Zero 0x6fa0003003719ca3209c4819048200532323 := C []
private lemma a414 : Pos 0x30b724267404352788ca0f06412080200a033a264 := M [Z a231,Z a229,Z a227,Z a233] [P a232,P a230,P a228]
private lemma a415 : Zero 0x41a2807f40833a2884b8e06412080200a033a124 := C [Z a192,Z a191]
private lemma a416 : Pos 0x5270c4b000841e40b2c9002410040180a0339f64 := M [Z a282,Z a303,Z a308,Z a306] [P a310,P a305,P a307,P a304,P a309]
private lemma a417 : Pos 0x98634468c0454458fcc90c6412040180a033a164 := M [Z a408,Z a407,Z a405] [P a403,P a404,P a406]
private lemma a418 : Pos 0x420b2250182046058c47a32090400c0331f64 := M [Z a236] []
private lemma a419 : Pos 0x3a052c3c0436460a0f08a3209040100632064 := M [] [P a409]
private lemma a420 : Pos 0x5da0bc403023a368b8a1689032090400a0331f64 := M [Z a413] [P a412]
private lemma a421 : Zero 0x9dd40006706ef0946d9c406051a90cb8a93aea0 := C []
private lemma a422 : Zero 0xe0508000516375c8a36c0605030206a4331ba4 := C [Z a421]
private lemma a423 : Pos 0x8853f011bc020e9c0248c5a10040180a03319e5 := M [Z a130,Z a129] [P a128,P a131,P a140,P a141,P a139]
private lemma a424 : Zero 0x3a07080805a0374b4a36c6a10040180a0331925 := C [Z a422]
private lemma a425 : Pos 0x20b98ec680de9022b45812080200c0531be5 := M [] [P a101,P a100]
private lemma a426 : Zero 0x68074c40a00d7f822345612080200a0331a25 := C [Z a96]
private lemma a427 : Zero 0x10bbf817ad1027b406c08c02410040180a0339da5 := C [Z a185,Z a184,Z a186,Z a187]
private lemma a428 : Zero 0x2bc220819b9841b06212040180a0331925 := C []
private lemma a429 : Zero 0x68990a4706fb214aa1c458130281086853aaa2 := C []
private lemma a430 : Zero 0x1d4ac089c707314c1bf0800402818f30d3b09f := C []
private lemma a431 : Zero 0x1200d882078e0b129813c84c0c050200c80fc42ca0 := C [Z a430]
private lemma a432 : Zero 0x190019813071c4aa53713a5480c081321a16174e4ca1d := C []
private lemma a433 : Zero 0x3d02a2150a1c43c536ca93890006040990d0b0b4c01f := C [Z a432]
private lemma a434 : Zero 0x1039e19011c41a5368852184c0a0401900e2a94b7a0 := C [Z a433]
private lemma a435 : Zero 0x23015691008e069297d38900060402818267942a21 := C [Z a431]
private lemma a436 : Zero 0x38256981b0e1a6299f3890006040284c868542e21 := C [Z a434]
private lemma a437 : Zero 0x1d9b01104721b14f084c0c050200c80793a1a2 := C []
private lemma a438 : Zero 0x1502375a00c703394be90006040281826433a023 := C [Z a435,Z a436,Z a437]
private lemma a439 : Zero 0x29d8000600728c14f38c8260602810064339fa4 := C []
private lemma a440 : Zero 0x202e41a9a8700014be80c080503040263239d25 := C [Z a438,Z a439]
private lemma a441 : Zero 0x7d406286c30735d952a1f464100400ce2933ad21 := C []
private lemma a442 : Zero 0x2f00cf0cb88e7c92a6f3880c0805040405489429a2 := C []
private lemma a443 : Zero 0x7bc0a81387c731595109c40608080a8647d3aa22 := C [Z a441]
private lemma a444 : Zero 0x28826533900e62a2a21190a8200802810067142723 := C [Z a443,Z a442]
private lemma a445 : Zero 0x8c172006240472ed14ff80c080504040543239ea4 := C [Z a444]
private lemma a446 : Zero 0x2e2828011d282557edc180b0200802811938a4bfa0 := C []
private lemma a447 : Zero 0x400ce9f898e9042aae648100a08080b060dc43021 := C [Z a446]
private lemma a448 : Zero 0xf01673c830e8e22a8c0201410100a0b060a942a23 := C [Z a447]
private lemma a449 : Zero 0x303f04191d966572a0808050584d644a6a37d4ce1a := C []
private lemma a450 : Zero 0x3a01d6241a1d964572b519dca5904d1605020084cb9b := C [Z a449]
private lemma a451 : Pos 0x302e773011d96056f5297e3216c4d1605020084c7dd := M [Z a450] []
private lemma a452 : Pos 0x3c01b0225f1dc4a57eafc64ad89a321605020084c25e := M [] []
private lemma a453 : Pos 0x103f07f0d1d86856e4c85b2a4e24d1605020084c2df := M [] [P a451]
private lemma a454 : Zero 0x1aa832023af80ad6578b6549c49a321605020085481f := C []
private lemma a455 : Pos 0xa1840c8eef82c176a2d95271268c8281043fdf := M [] []
private lemma a456 : Zero 0x2018725021dedc587afc02020282c26af193164c49d := C []
private lemma a457 : Pos 0x80d2ab078f1982cf69dca5b8d46413420044485b := M [] []
private lemma a458 : Pos 0x1c00cd92008f2742d6b72b51527126850200443cde := M [] []
private lemma a459 : Pos 0x480fa00c5010f1782ce16e35190a9389342004441de := M [] [P a457]
private lemma a460 : Zero 0x1b01830c091e1b459a2cd642a4e24d1605020084c21f := C []
private lemma a461 : Pos 0x96d20011e0da5962c9641c49a2c0a04010044bc5f := M [] []
private lemma a462 : Pos 0x81fc00df008f1772cdd6a321527126850200443c5f := M [] [P a459,P a458]
private lemma a463 : Pos 0x15ae0e008f3d92ddf6e3519271268c8200443ede := M [] []
private lemma a464 : Zero 0x1c01c2381a1d5d4563eb5549c4642c0a04010044b9a0 := C []
private lemma a465 : Zero 0x2050cb6143bd98b0f578a938934642c0a040100454120 := C [Z a456]
private lemma a466 : Pos 0x4b01e45b011e78c5baac938934642c0a04010044b8e0 := M [] [P a463]
private lemma a467 : Pos 0x707ad01d01c1d75856aeb6549c49a321605020084bf60 := M [Z a454] [P a453,P a452,P a455]
private lemma a468 : Pos 0x106da02bd011e0d85930c8549c49a2c0a04010044bbe0 := M [Z a460] [P a461,P a462]
private lemma a469 : Pos 0x6d14b206ad1b1d5d2563ea938934642c0a04010044b861 := M [Z a464,Z a465] [P a467,P a468,P a466]
private lemma a470 : Pos 0x213992148f55f2e4c5b1c49a32160502008435e1 := M [] []
private lemma a471 : Zero 0x14a200368f51b2e4c5a9c4642c0a040100443021 := C []
private lemma a472 : Pos 0x71589008ea502b09449c49a2c0a040100443161 := M [] []
private lemma a473 : Zero 0x1691010f0eab52b1d4c1c4642c0a040100442fa1 := C []
private lemma a474 : Pos 0x30035828f03da20b9ecf04d190b0200832762 := M [] []
private lemma a475 : Pos 0x7d006c434047ba597479040402249a2c0a0401004ba8e2 := M [] []
private lemma a476 : Pos 0xa0be70377810ea4f2b0938934642c0a040100442ee2 := M [Z a473,Z a471] [P a472,P a469,P a470]
private lemma a477 : Zero 0xa00cb8000d58f8452e9c3893c642c0a04010a9434a1 := C []
private lemma a478 : Zero 0x1480d50b860f9ec2eb302014101016148e2a842f20 := C []
private lemma a479 : Zero 0x1301570b80c68f96b2eb338948581004014088942ea1 := C [Z a478]
private lemma a480 : Zero 0x62c066c0d207d7d17669e00a08160c8e2863aea0 := C []
private lemma a481 : Pos 0x7806f081e4c0c75271584934642c0a04010043a663 := M [] [P a476,P a474,P a475]
private lemma a482 : Zero 0x540f0cb8247c73974e148642c080200a043a3a3 := C [Z a479]
private lemma a483 : Zero 0x40aa00d2c7d7b9766980642c0a0200a043a423 := C [Z a480]
private lemma a484 : Pos 0x48f601ff804752695828c85814080200a043a1e4 := M [Z a477,Z a482,Z a483] [P a481]
private lemma a485 : Zero 0x694801b0fccf2f56c556028100400ebf8d44b1d := C []
private lemma a486 : Zero 0x2401ac0a431f9845ead5f2000c080808052b18a4c51e := C [Z a485]
private lemma a487 : Zero 0x281551f810fc9b2f27a5900060404040295843520 := C [Z a486]
private lemma a488 : Zero 0x280c099060ff0a2fcd92100060402820292943120 := C []
private lemma a489 : Zero 0xac970090013307894900060404040292e43320 := C []
private lemma a490 : Zero 0x9c18008ffdb30489480c080504050612c430a0 := C []
private lemma a491 : Zero 0x34ac00e0804b18604a480050404061333b220 := C []
private lemma a492 : Zero 0x102ef01e1011ff726080300a04010050200c81294b021 := C [Z a490,Z a489,Z a491]
private lemma a493 : Zero 0x666042d1fc425f24a91805020080200c810b4b621 := C []
private lemma a494 : Zero 0x29c02030fe872f965485020080280c811343021 := C []
private lemma a495 : Zero 0x9a02008fed22fb2548c0280802810812143221 := C []
private lemma a496 : Zero 0x5140e80901383137548c0280802810072c42e21 := C []
private lemma a497 : Zero 0xd80c921881024331d0ac3708003040416d694429e := C []
private lemma a498 : Zero 0x100fc23909020a31ce6e1000608080c16d0b43920 := C [Z a497]
private lemma a499 : Zero 0x1606eb048a2e1fc405f2440018100a080805060a94ada2 := C [Z a493,Z a494,Z a495,Z a488,Z a492,Z a496]
private lemma a500 : Zero 0x1701d8b7820fc6f2f232000c08080805060a542aa2 := C [Z a487]
private lemma a501 : Zero 0x6017cb700901e231b12000c0a080805060b642b22 := C [Z a498]
private lemma a502 : Zero 0x5a7f1c7320930652f4e4490c06040405061694c09e := C []
private lemma a503 : Zero 0x5601f14c052085464cf0b1805010040190d134e4be1f := C [Z a502]
private lemma a504 : Zero 0xc9ac0e2b1051b32b3859c4601404010875543b1f := C []
private lemma a505 : Zero 0x2903e6018206207ee649a892180c08080a0c0e30b4b9a0 := C [Z a503,Z a504]
private lemma a506 : Zero 0x33401169038f324b448100a080a0c0e306432a0 := C []
private lemma a507 : Zero 0x11a40a819064132d94490c08050a0c0e31a436a0 := C []
private lemma a508 : Zero 0x149f0514905dd32cf4490c060504050e313433a0 := C []
private lemma a509 : Zero 0x680c50180907c433228890c0805040c9f93143b1e := C []
private lemma a510 : Zero 0x1880c296009070f32f67e0c860080210d190b43b1f := C []
private lemma a511 : Zero 0x301d09a811070e32f64610c0805040c064fc432a0 := C [Z a510,Z a509]
private lemma a512 : Zero 0x2963e0242510ce1e96a9388c828080200e637554f9d := C []
private lemma a513 : Zero 0x3e03ce7e04424bcce166243018101014191c5534b5481e := C [Z a512]
private lemma a514 : Zero 0x32ea3a024331cd1f29ca91905010040190e975854d9d := C []
private lemma a515 : Zero 0x1018e00018f216c46870a9388c028080210d4b414c21f := C []
private lemma a516 : Zero 0x9605ea03421242484cde152711905010040190d4b315449f := C [Z a513]
private lemma a517 : Zero 0x100522d80a43150d1095271190c028080200c874b5421f := C [Z a514]
private lemma a518 : Zero 0x18f670f15215f66852a9190c028040190d4b394bf1f := C []
private lemma a519 : Zero 0x154b1031215606832a9388c86014040114b344c11f := C []
private lemma a520 : Zero 0xb56230121b2669e34b5b0c828080190db34e4c81d := C []
private lemma a521 : Zero 0x401c3250221b2469e2d92180c1014191c56d4b4c39e := C [Z a520]
private lemma a522 : Zero 0x13018a042321d126a5cdc5290c0608191c56d314c79e := C []
private lemma a523 : Zero 0x2c602a3072421d106a5cb6388c860080190d4adc4c19f := C [Z a522]
private lemma a524 : Zero 0x601a70001ad220886a6adc5290c0604040c190fc4c09e := C []
private lemma a525 : Zero 0x39c0c01910ee3535641c460140410d4ae443d9f := C []
private lemma a526 : Zero 0xa03893502a121fa06a6aa52180c08080a0c0e2c84b8a0 := C [Z a524,Z a525]
private lemma a527 : Zero 0x10119c05d00242480cd814a43018101014180c8e2a953ea0 := C [Z a516,Z a519,Z a518,Z a515,Z a517]
private lemma a528 : Zero 0x74030c00038044e38d76e16b6190c0100321aa5b94e5519d := C []
private lemma a529 : Zero 0x1aa800c244ae8d76216b6388c8100321aa5b9315531d := C []
private lemma a530 : Zero 0x7005ba06c444ae4d761b8a92180c1030191c56d0b54d1e := C [Z a529,Z a528]
private lemma a531 : Zero 0x16ee340245190d775b843018141030191c56d295471e := C []
private lemma a532 : Zero 0x62571f15224c46b72dc548141030191c56d064c61e := C []
private lemma a533 : Zero 0x2c030442144477cd6616c711905010050190d52d95431f := C []
private lemma a534 : Zero 0x72089019157d3622639c464300a01486c94399f := C []
private lemma a535 : Zero 0x2780cd8cb7116a336698332060140401593824419d := C []
private lemma a536 : Zero 0x24d004f22e7c6d0506641c460140401193884ca1d := C []
private lemma a537 : Zero 0xdf1a8000f99161e366983320e2300a02193784469d := C []
private lemma a538 : Zero 0x10035e90024661cdbf190300a020080321b269d7154c1b := C []
private lemma a539 : Zero 0x9c03127c04460f8daf29cc92180c08080a32217585501c := C []
private lemma a540 : Zero 0xf8050e949c464e8dbf29cc92180c08080a0c1916954b9c := C [Z a538]
private lemma a541 : Zero 0x3c00d1038891aac3746ac324860838b22b7714519a := C []
private lemma a542 : Zero 0x80057c0eea46920dd1a16c83885010040190d935854b9d := C [Z a541]
private lemma a543 : Zero 0xea0916031406460f4daf216c81805010040190d934e5491d := C [Z a539,Z a540]
private lemma a544 : Zero 0x603bc4e0c22c246cccc9020141014181c591064bd9e := C [Z a537,Z a535,Z a536]
private lemma a545 : Zero 0x23018c0701238286ea2c9218100a14181c5911a4c19e := C []
private lemma a546 : Zero 0x4c0fa403320c45f38dad19243018101014181c5910b5449e := C [Z a543,Z a542]
private lemma a547 : Zero 0xa2002291bd037516490c0814181c5911943e9e := C []
private lemma a548 : Zero 0x178040323a546ef92921810103038b22173c4cb9c := C []
private lemma a549 : Zero 0x25029e0b0b239ea6ef0ca5490c0808181c5910b4c69e := C [Z a548]
private lemma a550 : Zero 0x1280c6019611f673796adca5900821b66776945419 := C []
private lemma a551 : Zero 0xc100c801989210e37b5bed8252c80a012f77e45995 := C []
private lemma a552 : Zero 0x337b1921241226f3971b04a590140401277754d997 := C []
private lemma a553 : Zero 0x376d030a2401c6f33699d90c08080a322536b4d218 := C []
private lemma a554 : Zero 0x3203f81f2223fec6f333b8590c08080a32253604cf1a := C [Z a553,Z a552,Z a551]
private lemma a555 : Zero 0xe0d7a4a0247b70de4e16d92180c08080a321f92954d1c := C [Z a550,Z a554]
private lemma a556 : Zero 0xc0f40620847a00de2df8c80a020080321aa5b30b54a9d := C [Z a555]
private lemma a557 : Zero 0x80358941449288e079ca3004014080321aa5b94e5461d := C []
private lemma a558 : Zero 0x2d8082e48cd8dfb1ca7118020080321aa5b93854b1d := C []
private lemma a559 : Zero 0x48701201247e87018e5388c0100501aa5b9484c49d := C []
private lemma a560 : Zero 0x4a700001ba24c7e70f50b6e2a4860304321f9134ce9c := C []
private lemma a561 : Zero 0xb8c4183e49c7ce23e16dc2180c080818321f92954e9c := C []
private lemma a562 : Zero 0xa60598420376498f8e1e9f8c818020080321aa5b90b54c1d := C [Z a560,Z a561]
private lemma a563 : Zero 0x1bb5a090624bc870e2fc640c01005022a5b9064c51d := C []
private lemma a564 : Zero 0x101ab0401ab245146fa2dc5490c0a08181c590e44c61e := C []
private lemma a565 : Zero 0x2409c6880e4978ce1c5b8a92180c0805040c190fc5439e := C [Z a563,Z a562]
private lemma a566 : Zero 0x32e093c03380248cd4df55b8a92180c0805040c0e2e55419e := C [Z a558,Z a559,Z a557]
private lemma a567 : Zero 0x7018500018c24abc70e2dc5490c0604029c590f44c21e := C []
private lemma a568 : Zero 0x360324a2024a74ce3b81fffff81f8300a020080321aa5cb0bd471d := C []
private lemma a569 : Zero 0x140552defa4a55ce3b9caa92180c08050405060fc53e9e := C [Z a568]
private lemma a570 : Zero 0x35811828c7847920de2d90710a0200a040190d52d953f9f := C [Z a556]
private lemma a571 : Zero 0xb01840603250ec71a8c8388c028080290d52e44c09f := C []
private lemma a572 : Zero 0x181bc605241a45844d99990711805010050200c86c953c1f := C [Z a544,Z a546,Z a547,Z a545]
private lemma a573 : Zero 0x607320340164a3e8e368e2300a0200a040190d52e553c1f := C [Z a569]
private lemma a574 : Zero 0x490194261d25860744b3b218101014193264d604ca1a := C []
private lemma a575 : Zero 0x74054adc364aeb8e775b24301810101419325f9265481c := C [Z a574]
private lemma a576 : Zero 0xa0794031cec4ad4ce775b243018100a080a0c992fc53f1e := C [Z a575]
private lemma a577 : Zero 0x101a50a0525a9474dee4648c860080290db94e4c79d := C []
private lemma a578 : Zero 0x7019500019c25eb275590b6e10c083019325f91a4ce9c := C []
private lemma a579 : Zero 0x19c019c1b0425d7a75230b6e10c060819325f9134cb9c := C []
private lemma a580 : Zero 0x620768920a4baf0ea45f8c9190c010040190db90b5491d := C [Z a579,Z a578]
private lemma a581 : Zero 0x101ab101f25be874fadc2180c0805191c592f44bf1e := C []
private lemma a582 : Zero 0x380f4e0356564b490e9bd9271190c010050200c86dc53e1f := C [Z a577,Z a581,Z a580]
private lemma a583 : Zero 0x7901b0370c25540734cc9388c860080281086ca4bb1f := C []
private lemma a584 : Zero 0x8c0db803141644778d6615243018141014180c8e2b653f20 := C [Z a533,Z a532,Z a530,Z a531]
private lemma a585 : Zero 0x80eb13a31153a36225490c0a14180c8e2c743920 := C [Z a534]
private lemma a586 : Zero 0xb732c0c222d66ad8a9218100a14180c8e2b44bba0 := C []
private lemma a587 : Zero 0x1a531e0dba0245840d9255243018100a080a0c0e2c853ba0 := C [Z a572,Z a549,Z a570,Z a564,Z a566,Z a567,Z a565,Z a571,Z a573]
private lemma a588 : Zero 0xb9c8c809322f3ba072ad88605041c5b9604439c := C []
private lemma a589 : Zero 0x3d01d834022645c7740dc388200a0321ad9b2e54c31d := C [Z a588]
private lemma a590 : Zero 0x22a802c931d73ba0641c460080290d6cca43b9f := C []
private lemma a591 : Zero 0x2d80cd23031313b3b5a388c860140281086b443221 := C []
private lemma a592 : Zero 0xd10cb048c022123e66c071190c028080200c86a54b521 := C [Z a527,Z a521,Z a523,Z a526]
private lemma a593 : Zero 0x2c06d401c3012071c6462711805010050200c86894b121 := C [Z a506,Z a505,Z a508,Z a507]
private lemma a594 : Zero 0x3803a9635b263aa774071190c028080280c86b64b5a1 := C [Z a590,Z a589]
private lemma a595 : Zero 0xc7fa217dc1a445a8d5b0e2321805010050200c86a953821 := C [Z a586,Z a584,Z a585,Z a587,Z a583,Z a576,Z a582]
private lemma a596 : Zero 0x1681eea916106e232f4388c8600802810868c43021 := C [Z a511]
private lemma a597 : Zero 0x500d91498134383c0f3c0c860080280c86a9430a1 := C []
private lemma a598 : Zero 0x160183082526b4c787ca5018101014180c8f2a94b7a0 := C []
private lemma a599 : Zero 0x101a3050726df478b0c8018141014181e56cc94bc1e := C []
private lemma a600 : Zero 0x3101ab4501270be78eaa9018100a080a0c0f2c84b4a0 := C []
private lemma a601 : Zero 0x4b701141368a3c56548100a14180c8f2b4434a0 := C []
private lemma a602 : Zero 0x4a029e1d0926df078b0a9018141014180c8f2b64b820 := C [Z a599]
private lemma a603 : Zero 0x36368301134f23c383c8c0280802810068942a21 := C []
private lemma a604 : Zero 0x1480f20c13135a53c3e3c8c860140401006a542e21 := C [Z a598]
private lemma a605 : Zero 0x25058d642926d1278ac79190c028080281006a94b121 := C [Z a601,Z a602,Z a600]
private lemma a606 : Zero 0x91c518049cb39e5f0c860140400c86973a9a1 := C []
private lemma a607 : Zero 0x52019c03012757c7a36a95290c06080a0c150b64c01e := C []
private lemma a608 : Zero 0x1014d858113ab93d17448c028080200c86a542f21 := C [Z a607]
private lemma a609 : Zero 0x12dc40006f09cff9e8ba24600802810868c3aa21 := C []
private lemma a610 : Zero 0x260b713d6022071a646243018100a080a0c064714aea2 := C [Z a593,Z a596,Z a592,Z a595,Z a591,Z a594]
private lemma a611 : Zero 0x1202539e80de939fe3d172180c0805040506089428a2 := C [Z a609,Z a608]
private lemma a612 : Zero 0xc0ab4c40899e21e0390c0605040c064783a722 := C [Z a597]
private lemma a613 : Zero 0xb846500c201934f13c38018100a080a0c06479427a2 := C [Z a603,Z a604,Z a605]
private lemma a614 : Zero 0x1100c61e9593c743d6d388c8601408020087c42f21 := C []
private lemma a615 : Zero 0xa8154b4a193c5c3d6d2281010100a0c0647142da2 := C [Z a614]
private lemma a616 : Zero 0x470240127ff67cc0bb449c420080280d52d24be1d := C []
private lemma a617 : Zero 0x401f9630e27f107c4a893884010050191cf0a94ba1f := C [Z a616]
private lemma a618 : Zero 0x73d9b8113f0d3dee3884010050191cf0a84311f := C []
private lemma a619 : Zero 0x353c105c9f409ef41e08e05040c8e2843afa0 := C []
private lemma a620 : Zero 0x3681da80d78693ed03dec3c11c060504040e289430a0 := C [Z a618,Z a617]
private lemma a621 : Zero 0x3b30e8c9416c3eb2449c428100400c8e974331f := C []
private lemma a622 : Zero 0x85a0440284467dd8893885020080191cfaa94bc1f := C []
private lemma a623 : Zero 0x3b00d5862c142f03f065491c2014191c52eb443d9e := C []
private lemma a624 : Zero 0x301529f159415a3eb23e91c060808050e289432a0 := C [Z a621,Z a622]
private lemma a625 : Zero 0x169bc5818a13f9f781f48e08080c8e28c3b1a0 := C []
private lemma a626 : Zero 0x6e018f0001fd289a47e7ca952810101038a3150bb4c41c := C []
private lemma a627 : Zero 0x1981559503944713f144491c080504040e28c43120 := C [Z a626]
private lemma a628 : Zero 0x400cf8120143d13f12388c82808028108e8442ea1 := C []
private lemma a629 : Zero 0x2f02d380e50c13e803de8388c820080280c8e7842e21 := C [Z a619,Z a620]
private lemma a630 : Zero 0x2002d5302f141273eb2388c828100400c8e7d43021 := C [Z a624,Z a625,Z a623]
private lemma a631 : Zero 0x640618302c9efc9eee11c080504050645b3a522 := C []
private lemma a632 : Zero 0x570faa03b31927cfe7bd047018100a080805064714ad22 := C [Z a629,Z a630,Z a628,Z a627]
private lemma a633 : Zero 0x2018f121028d667f8ea92d8c8601404134e2b64c19f := C []
private lemma a634 : Zero 0x2b815fa501146a13fb12d8c86014040109a7143121 := C [Z a633]
private lemma a635 : Zero 0x1875783470b0fc5d2f2318050200802810064042423 := C [Z a500,Z a499,Z a501]
private lemma a636 : Zero 0x2238e78b5e019038c3231190c0280802810064342623 := C [Z a610,Z a612,Z a613,Z a606,Z a611]
private lemma a637 : Zero 0x300e75bd109e2d9eb68c860140802008453a523 := C [Z a615]
private lemma a638 : Zero 0xf80cbde10ec0b8fc5c2f23018100a08080506032423a4 := C [Z a635,Z a636,Z a637,Z a631,Z a632,Z a634]
private lemma a639 : Pos 0xa033e5602525490160066aa07a320a0400803b1ee4 := M [] []
private lemma a640 : Pos 0x14061c9404a4faa041900281004014080339ee4 := M [] []
private lemma a641 : Zero 0x203202c025215900286214040140803318a5 := C []
private lemma a642 : Pos 0x304f2e1336023a310aa205814080200a0431b65 := M [Z a448] [P a484]
private lemma a643 : Pos 0x80e84065004a47320100c8281004014080339e65 := M [] [P a639,P a640]
private lemma a644 : Zero 0x114064800075ca59d206a1883c080301086713a822 := C []
private lemma a645 : Zero 0x40314080e52ab903342c1004018083f31ba4 := C []
private lemma a646 : Zero 0x66004052986881b21e0b040084829aa4 := C []
private lemma a647 : Zero 0xf32842294cf04116549943c190400ce2b643620 := C []
private lemma a648 : Zero 0xb007bc7d9ca667208b1943c190401006713a5a2 := C [Z a647]
private lemma a649 : Zero 0x80e00000e094e4b415e3880c08080c8788e8542da1 := C []
private lemma a650 : Zero 0x16406088c04a7d620d8aa4641e0c82008de3aca1 := C []
private lemma a651 : Zero 0x780cc0c2b95114421a02020321e190f0c67143021 := C []
private lemma a652 : Zero 0x45680001ad2a4d884d0a94380c103c369c512b64c49d := C []
private lemma a653 : Zero 0x1b8140aa809522342444380c08081e1b4e2894341f := C [Z a652]
private lemma a654 : Zero 0x1780c49a249536942bb389b4781e040100689430a0 := C []
private lemma a655 : Zero 0x2d3614c0c2a90c86388901820323c389d50ea94c01e := C []
private lemma a656 : Zero 0x16800e3ba829542342f3439d4e23c0c82006894369f := C [Z a655]
private lemma a657 : Zero 0x2780c48000ec15562436801820321e1e1c4ea8943320 := C []
private lemma a658 : Zero 0x2101ebba839542142f33a9c478320f0641003430a1 := C [Z a656,Z a657]
private lemma a659 : Pos 0x102db815a809542042ef388f0641e0c820080342be2 := M [Z a658] []
private lemma a660 : Zero 0x1600630ad18a843a0f795c78320f06408033a6a2 := C []
private lemma a661 : Zero 0x740f9006ac10a91021221b478320f02008033a5a2 := C [Z a653,Z a654]
private lemma a662 : Zero 0x143120c2afb2898550640100c080c8fe778a4ca1b := C []
private lemma a663 : Zero 0x2700e9328095776449c9d8fc320803011915043a9c := C [Z a662]
private lemma a664 : Zero 0x1a814cbb8195748448a020181019190fc9c7142da1 := C [Z a663]
private lemma a665 : Zero 0xce80cf1902158ee45033894c7e1904010068942fa0 := C []
private lemma a666 : Zero 0x32b4031015a0945353894c64190401006a442fa0 := C []
private lemma a667 : Zero 0x2601ce9c02958ed4503018101019190fca67142d21 := C [Z a665,Z a666]
private lemma a668 : Zero 0xc1ab048895ac5453b4280c08191f95ce2894351f := C []
private lemma a669 : Zero 0x1d780d8028a95b8945443895c7e1903010068942fa0 := C []
private lemma a670 : Zero 0x66806e8000b50ae4a22a48101019190fcbc713aaa1 := C []
private lemma a671 : Zero 0xb540f443850ad61229d95c7e320c81808033a4a2 := C [Z a668,Z a669]
private lemma a672 : Zero 0x180e95e410aba3a2451387e320c8200c043a522 := C [Z a664]
private lemma a673 : Pos 0x286e4e0855c01118c903f190640803321e2 := M [] []
private lemma a674 : Zero 0xb95400060caeb2a2a498c7e320c8200c043a5a2 := C []
private lemma a675 : Pos 0x68064c061804af35a2e42a490400f06408033aa61 := M [] []
private lemma a676 : Zero 0x5b6120012c03e8caf2a6481810190f1c56d3a4c79b := C []
private lemma a677 : Zero 0x1201c8220d2c0268caeb6389003c1904019932a4c21c := C [Z a676]
private lemma a678 : Zero 0xe80cf818195f15464e38938801904018088743020 := C []
private lemma a679 : Zero 0x6202f22d112c01e8cae71271003c190401808a94b620 := C [Z a677]
private lemma a680 : Zero 0xb81688d814af89a327138801e0c8200c043a422 := C [Z a678,Z a679]
private lemma a681 : Pos 0x2403c803127c57889171490400f0640803320e2 := M [] [P a675]
private lemma a682 : Zero 0xc300c6000149163bc4703549c40819271710ec843d9d := C []
private lemma a683 : Zero 0xe180da028f164b0470373aa008190f17152fc43f1b := C []
private lemma a684 : Zero 0x6540acc15bcb22fa3819709c1e0c810e2a83b01e := C [Z a683]
private lemma a685 : Zero 0x1d407f4000bc8b1ae23819c4081919138b8873b09f := C [Z a682]
private lemma a686 : Pos 0x88233c0a1500af1022e29003c190401808033a063 := M [Z a680] [P a681]
private lemma a687 : Pos 0x1003a840b8814ab7fa2318fc64190401808033a163 := M [Z a672,Z a667,Z a671,Z a670,Z a674] [P a673]
private lemma a688 : Pos 0x1433e4163c04a84320ea0f0641e0c82008033a363 := M [Z a660,Z a651,Z a661] [P a659]
private lemma a689 : Zero 0x1c0680c888b137a365108641e0c8200c033a323 := C []
private lemma a690 : Pos 0xa0b94140258d611bf890320f064080332063 := M [Z a685,Z a684] []
private lemma a691 : Pos 0xcb3fc2e3004a7d2a0be0c83c1904018080339fe4 := M [Z a650,Z a689] [P a688,P a687,P a686,P a690]
private lemma a692 : Zero 0x40b748408a72420ad8c03c1904018080339ea4 := C [Z a649]
private lemma a693 : Zero 0x2600c48222966d9471f64a9480040c87ce2db43c1c := C []
private lemma a694 : Zero 0x2e814983a3166d8471f3887c3204201714ac94399d := C [Z a693]
private lemma a695 : Zero 0xabf83151681e47265b2a4b8400286554fc4401c := C []
private lemma a696 : Zero 0x3a014f92169681b47263887c320502100b8a94329f := C [Z a695]
private lemma a697 : Zero 0x164173cac0660b343238f87c320803014084039fa3 := C [Z a694,Z a696]
private lemma a698 : Zero 0x1a5f81540b4af23a50c808080c888583c3a622 := C []
private lemma a699 : Pos 0x3ce65d81942025332d03f83c1904018080331965 := M [Z a648,Z a692] [P a691]
private lemma a700 : Zero 0xc03c80aa65a56d1d284419040180803318a5 := C [Z a698]
private lemma a701 : Zero 0xf019d04022d5148eaea9190682004160f10efc4bf1e := C []
private lemma a702 : Zero 0x2800db8d2816b46475f388783410020b0788943220 := C []
private lemma a703 : Zero 0x17000cf8001ff96cbe4793388f05c040f0c8b6a94371f := C []
private lemma a704 : Zero 0x18037e0003965b7c91e4c7e2e02018645b32321 := C []
private lemma a705 : Zero 0x7300b7c0012acb64923c98c83c100200c5c3c3a4a2 := C [Z a703]
private lemma a706 : Zero 0x95a092e7c0e5a9e51d543c1a08018082c31d24 := C [Z a701,Z a702]
private lemma a707 : Zero 0x21b22032e1437c18a5402610030140803316a6 := C [Z a429,Z a440]
private lemma a708 : Pos 0x1277bc19f0025326503743208030140803316e6 := M [Z a697,Z a700] [P a699]
private lemma a709 : Pos 0x60393e45ba0023965ca79c2810040140803317e6 := M [Z a445,Z a638,Z a641] [P a642,P a643]
private lemma a710 : Zero 0x209204c0652a2502dc2c10040180a04317a6 := C [Z a645,Z a644,Z a646]
private lemma a711 : Pos 0x1405a51283b6020d7f421d42410040180a0331866 := M [Z a426,Z a427,Z a428,Z a415,Z a424] [P a425,P a423,P a414,P a418,P a416,P a417,P a419,P a420]
private lemma a712 : Zero 0x38060c1090b7f223e99406403040486e713a9a2 := C []
private lemma a713 : Zero 0x700d1870317121480c7e2a4800101845c50243c1e := C []
private lemma a714 : Zero 0x2a01579c11970f447f7388f424110180480a942fa1 := C [Z a713]
private lemma a715 : Zero 0x310077a7a025c33d1fd47a120880c024031da3 := C [Z a714]
private lemma a716 : Zero 0x80ac0b040b7cf23e48c8020302820243739ea4 := C [Z a712]
private lemma a717 : Zero 0xd006b85810b9882419004060504044244039d24 := C []
private lemma a718 : Zero 0xa422b1fc44b7cea3e484822080280c023239ca5 := C [Z a716,Z a715,Z a717]
private lemma a719 : Zero 0xc035608445cf412120020302020221e316a6 := C []
private lemma a720 : Zero 0xc780cf81a7174f34866448f05a01098b0e2a54369f := C []
private lemma a721 : Zero 0x5016102a7974f24866388b02605008b4788943020 := C [Z a720]
private lemma a722 : Zero 0x6e07aa34065d2a9218c020503048262c319a5 := C [Z a721]
private lemma a723 : Zero 0x300c7280a1773e48ca549483c120400c02c842f21 := C []
private lemma a724 : Zero 0x12d1180978294924388c83c140900c02f542f21 := C []
private lemma a725 : Zero 0xa80cd8e8e9792849685480406120a15d0ec843420 := C []
private lemma a726 : Zero 0x2ce06c58bd1b24c995c3c140900c02a83a6a1 := C []
private lemma a727 : Zero 0x3b00f1a401177ec49200080c24140f0c8ae7142c22 := C [Z a724]
private lemma a728 : Zero 0x7806ed0804bcf524c380406120a078ae893a622 := C [Z a726]
private lemma a729 : Zero 0x40a6c7dd8bc67a4b400406120a0c8ae873a722 := C [Z a725]
private lemma a730 : Zero 0xd180c8219217c5c4a3f92a2406080a078e34343c1e := C []
private lemma a731 : Zero 0xe8166248597c264a39811c43c140400d132543a9f := C [Z a730]
private lemma a732 : Zero 0x1d27908717ba84a184480c10120a078c2fc432a0 := C []
private lemma a733 : Zero 0x34d1e072ff5496153b6480c10120a079918e4c71c := C []
private lemma a734 : Zero 0x166840025fdc92baa76c90182024140f185918a54e9c := C []
private lemma a735 : Zero 0x2034aa026609312f4b15566480c101438b22bb8f56418 := C []
private lemma a736 : Zero 0x27d1b2b3033a97635d641c43c140400ead894ce99 := C []
private lemma a737 : Zero 0x2d018577013022c96754364078280801b264b4e4cb9b := C []
private lemma a738 : Zero 0x100c68404180884b3292b2406140f32205394461c := C []
private lemma a739 : Zero 0x1905d601f3093010e966502641c43c140400d93254c59d := C [Z a738,Z a737,Z a736,Z a735]
private lemma a740 : Zero 0x5802ae0191032fe149542c90182024140f18590fc4bd9e := C [Z a734,Z a733]
private lemma a741 : Zero 0x3771c082fd26950ac9018202414309c590fb4c09e := C []
private lemma a742 : Zero 0x1d00ce8191983db4c46652a4101e309c591024439e := C []
private lemma a743 : Zero 0x18b01ae11043095c98932972878240801b724b4e4cb9b := C []
private lemma a744 : Zero 0xf018d022b30b7898b4dc5480c10120f18590fc4c29e := C []
private lemma a745 : Zero 0x501b6200130cae98b8713087828120400d52e54bb1f := C []
private lemma a746 : Zero 0x103d4132f309069892c8389843c120400d52dc4c01f := C [Z a743,Z a744]
private lemma a747 : Zero 0x17814485849837a4c3e641c4c21e0902152ca43d1f := C [Z a742]
private lemma a748 : Zero 0x80c28983987154c80649c4c2320f04810ca43a1f := C []
private lemma a749 : Zero 0x181029e370830e2899000304048281e19184e2c94b7a0 := C [Z a748]
private lemma a750 : Zero 0x8118303fb0a2fd22950aa90182024140f184e2c84baa0 := C [Z a741,Z a740,Z a739,Z a747,Z a746,Z a745]
private lemma a751 : Zero 0x1e00640000a20bec9a5429c4c2320f048108c3af21 := C []
private lemma a752 : Zero 0x144024880c40317b8249fd389843c1409020068943021 := C [Z a732,Z a731]
private lemma a753 : Zero 0x79149704b2782fc46950a71308c83c140902006a94b721 := C [Z a750,Z a749]
private lemma a754 : Zero 0x5c06a494b4c45ca66580c10120a0c8c2873a8a2 := C []
private lemma a755 : Zero 0x5aac28a06218d32dc06140f0c8c27e325a2 := C []
private lemma a756 : Zero 0x185d0209313fa9a0f02008202832319c553874c71e := C []
private lemma a757 : Zero 0x1018e12363179e9a998a9da2410120f18e7d904dc1a := C []
private lemma a758 : Zero 0x80546663c62e1935227d2931878281204226778a5599b := C [Z a757]
private lemma a759 : Zero 0x2103b37801316fe9a5efc4480410120a078c7294be1e := C [Z a758]
private lemma a760 : Zero 0xb0195061a31a729b4ea93898c3c140400513024bf9f := C []
private lemma a761 : Zero 0x2af05d5019c06316089a4a890082024140f18ce2a94b920 := C [Z a759,Z a760]
private lemma a762 : Zero 0xc00fe8429989b34d073898c6414090200287430a1 := C [Z a756]
private lemma a763 : Zero 0x157035500d90c18ab04d0f3898c3c1409020028942fa1 := C [Z a761]
private lemma a764 : Zero 0xd804da00dd31189a44d070082024140f0c8c67142d22 := C [Z a762,Z a763]
private lemma a765 : Zero 0x7356c000aa0c7c526e3230e2320921d46c93ba9d := C []
private lemma a766 : Zero 0xec050a060863cdd370d1871190490ea33309f := C [Z a765]
private lemma a767 : Zero 0xd280d383a8990614dc66421c06120a1c584c943d1c := C []
private lemma a768 : Zero 0x14067009b8c74d26e0a1c06120a1b0e2893b0a0 := C []
private lemma a769 : Zero 0x3ecf406a064575373518710f04912a332f9f := C []
private lemma a770 : Zero 0x974017cc93726e830950120f1c552ca3bb1c := C []
private lemma a771 : Zero 0xdc0a5c1006c8c90da6e828ce21e0a04806a83ae9f := C [Z a770]
private lemma a772 : Zero 0x148170831bcc74ca6e09c4d8320a04806873ae21 := C [Z a768,Z a766,Z a767]
private lemma a773 : Pos 0x4067ce138c9f5a6fa21cfc711905006013ace1 := M [] []
private lemma a774 : Pos 0x280aede084c9e4a6f91f8e2320f05006013a962 := M [] [P a773]
private lemma a775 : Zero 0x80cd10009950d4e6a401c4641e0a048060142d22 := C []
private lemma a776 : Pos 0x182e2814b80993c84dee388c83c14090200601428e3 := M [Z a775] [P a774]
private lemma a777 : Zero 0x9c1bd807740cbbf5a49015c641e0a04806013a3a3 := C [Z a727,Z a729,Z a728]
private lemma a778 : Zero 0x7413f05ae263a5d3704d8320f050240332223 := C [Z a772,Z a769,Z a771]
private lemma a779 : Zero 0x18c73081a289cbdb0a4fe984641e0a04810033a523 := C [Z a752,Z a751,Z a753,Z a755,Z a754]
private lemma a780 : Zero 0xc07ed6870bb782463148641e0902006013a223 := C [Z a723]
private lemma a781 : Pos 0x74ff3c37c404bb77a4550c83c140902006013a064 := M [Z a780,Z a777,Z a779,Z a764,Z a778] [P a776]
private lemma a782 : Zero 0x2c80da0282197d64fe0388040a080a07c5aa942ca2 := C []
private lemma a783 : Zero 0x69806984118cc4ea7f28040a08090503e3239fa4 := C []
private lemma a784 : Zero 0x56d0204335f4a074c83880406081695952dc4be1e := C []
private lemma a785 : Zero 0x101e1330433514a012a92b0b4280801804e2c84b89f := C [Z a784]
private lemma a786 : Zero 0x1802d637513347aa012711900406080a0b4aca94b520 := C [Z a785]
private lemma a787 : Zero 0x2a0372040348665153fd4020809050442c31ca4 := C []
private lemma a788 : Pos 0xaec560267145429502005a2c0a0200a01b1c64 := M [] []
private lemma a789 : Pos 0x2481de1d48025dbb922983c14090200601319e5 := M [] [P a781]
private lemma a790 : Zero 0x34a07ce562465d753f283e14090200a0131925 := C [Z a782,Z a783]
private lemma a791 : Zero 0xa0b32035c034a665113fd4441409020060131925 := C [Z a787,Z a786]
private lemma a792 : Pos 0x603aa5a0467141429502005814090200a01b1ae5 := M [] [P a788]
private lemma a793 : Zero 0x20b252605da1921f4341409014060131825 := C []
private lemma a794 : Zero 0x3806015c50cf1528880c806080905478a43a821 := C []
private lemma a795 : Zero 0xcaf803c19f5251746210006080907878fc4349f := C []
private lemma a796 : Zero 0xc81468e8419ec2516b2000c10120a878787142d21 := C [Z a795]
private lemma a797 : Zero 0x80d90b8a1a0ab51a6599c47e0803101530243d1c := C []
private lemma a798 : Zero 0xc80ab8d198d02ca8d31000c08090fce2913ac9f := C [Z a797]
private lemma a799 : Zero 0x340ea0d006ecd00228d31c47e1204018807a3ac20 := C [Z a798]
private lemma a800 : Zero 0x7c06600006dcd16928f0acd485c091c552c83bd1a := C []
private lemma a801 : Zero 0xb4056006037668b394784b83f090c8e29132d1e := C [Z a800]
private lemma a802 : Zero 0xb041318ec06f4d00128d30fc2a120401806403a2a2 := C [Z a799]
private lemma a803 : Zero 0x10c2250f806f8d000a8d30c80606040482a3f3a223 := C [Z a802,Z a801]
private lemma a804 : Zero 0xa032f4077084cef9a8840782a120401806323a0a4 := C [Z a794,Z a796,Z a803]
private lemma a805 : Zero 0xbef0067a674f544143c15090200c2c31da4 := C []
private lemma a806 : Zero 0x37ac012c1a48651e9268b44c08030b064a943220 := C []
private lemma a807 : Zero 0x1e05160e4a690cd47905805030204c2d31da3 := C [Z a806]
private lemma a808 : Zero 0x32740001a634beca3fce5439881001168f192fc4c49a := C []
private lemma a809 : Zero 0xc60042334e14a430c9540f05a0104078c54e4c21b := C []
private lemma a810 : Zero 0x2814911151a67251fe388f05a0104078c4894331f := C [Z a809]
private lemma a811 : Zero 0x1812c4b408d2b928fb8c83c16040045a3c3a522 := C [Z a808,Z a810]
private lemma a812 : Zero 0x15904818d3d1a9120c82c08030045a3f3a322 := C []
private lemma a813 : Zero 0xe8b4106cd484a9209c46406160b87ec13b11e := C []
private lemma a814 : Zero 0x80de02389a8b352411f8b85801030b4647142f9f := C [Z a813]
private lemma a815 : Zero 0x8de05404d4b7a9229040400fc5801030b4647fba99f := C []
private lemma a816 : Zero 0x3c01ae050f356bea54e71168780c01160b880a94b81e := C []
private lemma a817 : Zero 0x3c06ac1148d55a29519c45a06160b8808e3b01e := C []
private lemma a818 : Zero 0x3012744810d51e29500b43c06008b05c403a620 := C [Z a817,Z a816]
private lemma a819 : Zero 0xf00d7c940c695b947dc2c12040180a0131726 := C [Z a811,Z a812]
private lemma a820 : Pos 0x7e9b6c2310625da1521f4281204014060131766 := M [Z a793,Z a790,Z a791] [P a789,P a792]
private lemma a821 : Zero 0x5e0fc0e6f06a2b149043412030140601316a6 := C [Z a814,Z a815,Z a818]
private lemma a822 : Zero 0xcbb083821ad3452ca1f8b008080a054e2a84309f := C []
private lemma a823 : Zero 0x26400da829f9aded52d1388c82a140401058a443020 := C []
private lemma a824 : Zero 0x1f814083a61acec52ca388542808020b07e8943020 := C [Z a822]
private lemma a825 : Zero 0xf84132031dcd660a9650c82a1404010583f3a522 := C [Z a824,Z a823]
private lemma a826 : Zero 0x37a03640005de6bded4b58642c0a0945c3f32620 := C []
private lemma a827 : Zero 0xa805420005ea6bdd54b58341402810060131626 := C [Z a826]
private lemma a828 : Pos 0x411c2039c560b1481d0c1c0803010060131567 := M [Z a81,Z a80,Z a85] []
private lemma a829 : Pos 0x30e14629d0025d20121302408030140601315e7 := M [Z a722,Z a805,Z a804,Z a807,Z a819,Z a821] [P a820]
private lemma a830 : Zero 0x41592c8040c2cc20441e08030140601314a7 := C [Z a86,Z a90,Z a94]
private lemma a831 : Zero 0xad374433dc1002c08066034100602810060139727 := C [Z a29,Z a28,Z a79]
private lemma a832 : Pos 0x409e578fd7c040d7f021d4200803014080331667 := M [Z a707,Z a710,Z a706,Z a705,Z a704] [P a711,P a709,P a708]
private lemma a833 : Zero 0x215900332045bce11ecc220802810060131427 := C [Z a718,Z a719]
private lemma a834 : Zero 0x52c2884d905297bb2078040282466c93ac20 := C []
private lemma a835 : Zero 0x807e90004d8f229778f064040282466a93a822 := C [Z a834]
private lemma a836 : Zero 0x143bf01ae9b392535f429000805049c516c94361e := C []
private lemma a837 : Zero 0x1c80aac1c04d9bd29ada14800402824e28b3ac20 := C [Z a836]
private lemma a838 : Zero 0x403262c046cb994d14e23304818807d32721 := C []
private lemma a839 : Zero 0xabdcc15c4da8ea9b41c4120602810808b3a6a1 := C []
private lemma a840 : Zero 0x247200019636c52a6da3202818665f29ca2 := C []
private lemma a841 : Zero 0x805f6d6446c5a54b68660902810643c31ea3 := C [Z a835]
private lemma a842 : Zero 0x50a0bac50086cb914d14660903014084031ba3 := C [Z a838,Z a837,Z a839]
private lemma a843 : Zero 0x44156a0326466c5a14b68640402818123331b24 := C [Z a841,Z a842,Z a840]
private lemma a844 : Zero 0x24019d042036194a5ac27030140828296a5 := C []
private lemma a845 : Zero 0xb6037208034a6dc5d4dc88004028186c4131f22 := C []
private lemma a846 : Zero 0x1b10cc2019c2136192a5ac0402818122729426 := C [Z a844,Z a843]
private lemma a847 : Zero 0x39019d0c5b370c4a7160303024181e294a6 := C []
private lemma a848 : Zero 0x55c04414dcf2a9dab9450050303459023ae20 := C []
private lemma a849 : Zero 0x3006bc50d0dcd7a9d90b0240d0301450e53a7a1 := C [Z a848]
private lemma a850 : Zero 0xb40af8e004dc9ca9cc8b0240d0301450323a3a3 := C [Z a849]
private lemma a851 : Zero 0x1a034c245a6e9dd4f445812068180a3631da3 := C []
private lemma a852 : Zero 0x53b83021bc005414529c45a0d0300ceec84369f := C []
private lemma a853 : Zero 0x4901aa273037b56a866c83b80c0a06068b4e3294bc1e := C []
private lemma a854 : Zero 0x181d81071bd705431641dc060d169c5531f43f1e := C []
private lemma a855 : Zero 0x401a80a3f37d56a8bcc93b8c80606068b4e30b4bf1e := C []
private lemma a856 : Zero 0xb301279bfb25476649dc6403068b4e31f43c1e := C []
private lemma a857 : Zero 0x235b007e3807ea91ac93b8c80605030b4e3304be9e := C []
private lemma a858 : Zero 0x1569062b38498aa250b388b41a06018c9a1294c29d := C []
private lemma a859 : Zero 0x38019a251538150a91ad01900c0a06068b552fc4ba1e := C []
private lemma a860 : Zero 0x7601f37321383b4a96cd01900c0c0d169c5530b4c01e := C [Z a858]
private lemma a861 : Zero 0x10ad810c9c17f54b46800c0a0d169c553084391e := C []
private lemma a862 : Zero 0x2646041c3891caaf10b6c1dc6403030b5533b4c89c := C []
private lemma a863 : Zero 0x1101ad173538878aacafc548b40c03191ddb10b4c71d := C [Z a862]
private lemma a864 : Zero 0x4202d6256138820aacad83b8c80605030b552fc4be9e := C [Z a863]
private lemma a865 : Zero 0x400392313737a30a85aa9388b41a060280ceec84b99f := C [Z a854,Z a853]
private lemma a866 : Zero 0x1603fd2f4037d54a8bc71168340c05018c8eec94b69f := C [Z a855,Z a856,Z a857]
private lemma a867 : Zero 0x80c28f0f9c38a552b549c45a06018c8eed54391f := C []
private lemma a868 : Zero 0xfbe011a9c30e5529549c41a05018c8eed14369f := C []
private lemma a869 : Zero 0x3504e7019c163814ea91aa9388b41a060280c64d04b79f := C [Z a859,Z a861,Z a860]
private lemma a870 : Zero 0x180ce16011c72755b76800c0a06068b4e2e54321e := C []
private lemma a871 : Zero 0x100c70a00c41c69955a36800c0a06169c590d84379e := C []
private lemma a872 : Zero 0xcf01d535019c626558d641c45a0d0301406d04319f := C [Z a871,Z a870]
private lemma a873 : Zero 0x1c014c0c829bbff54143b8c80606068b4e2a543320 := C [Z a852]
private lemma a874 : Zero 0x11b801c8e2dbaac69dc6405068b4e2ac3b020 := C []
private lemma a875 : Zero 0x2781fd35021c625558d3b80c0a06068b4e2c843020 := C [Z a872]
private lemma a876 : Zero 0x7211a002e03837a2ea85a771900c0a06068b4e2a94b620 := C [Z a865,Z a866,Z a869,Z a868,Z a867,Z a864]
private lemma a877 : Zero 0x5c5c0001b83937aac2cfc648b41a0314215cb0b4c89b := C []
private lemma a878 : Zero 0x602840701392d6ac1ec9388b41a05018a10ae54bd9d := C [Z a877]
private lemma a879 : Zero 0x5a03af0e03391e2ac1685190a00605068b4e2a94b920 := C [Z a878]
private lemma a880 : Zero 0x101b4230639704ac7028018140c0d169c550c94b71e := C []
private lemma a881 : Zero 0x6816a94839cb4756361400c0a06068b4e2a842d20 := C [Z a880]
private lemma a882 : Zero 0x3ba0e939cad35619448a00606068b4e2a543320 := C []
private lemma a883 : Zero 0x2c025b11011c86c55f7388b41a05018a0648542fa1 := C [Z a879]
private lemma a884 : Zero 0x3f8266a4ac1caa25619388b41a060280c508942ca1 := C [Z a882,Z a881]
private lemma a885 : Zero 0x10ccc01f1981bbd45414388b41a060280c647742ca1 := C [Z a873,Z a876,Z a874,Z a875]
private lemma a886 : Zero 0xb80658a004e6b92b332140605068b4ee893ac20 := C []
private lemma a887 : Zero 0x34ad05011ce7a5694428c80605068b4eea943320 := C []
private lemma a888 : Zero 0xb1e00c28e799ab4f294ee2d0681806a83ad9f := C []
private lemma a889 : Zero 0x6dc064c1460e7f5ab5180c0a06068b4eea83a720 := C []
private lemma a890 : Zero 0x6740f1029a4e76a2b4f1dc5a0d0301406893a6a1 := C [Z a888,Z a889]
private lemma a891 : Zero 0x1a40b8ce008e6b8ab331dc5a0d0280c64853a9a1 := C [Z a886,Z a887]
private lemma a892 : Zero 0xc406346808dda329fd0c85003028185a693a5a2 := C []
private lemma a893 : Zero 0x191ce8269189bbd35414190a00605030345a7142a22 := C [Z a885,Z a883,Z a884]
private lemma a894 : Zero 0x54af6c170c04dda2a9f28b41a060280c50323a1a3 := C [Z a892,Z a893,Z a891,Z a890]
private lemma a895 : Zero 0xcdb90b081d2c956de648d80605068f191024381e := C []
private lemma a896 : Zero 0xcc00d28c011d29956dc640f0240d0280c6cc94319f := C [Z a895]
private lemma a897 : Zero 0x815f8d019d29856dc548d806050684878c843120 := C [Z a896]
private lemma a898 : Zero 0x10061c7408e9082b5f8f064120680c6ca53aaa1 := C []
private lemma a899 : Zero 0x10413c19c04e8d02b550d8060506848643c3a422 := C [Z a898,Z a897]
private lemma a900 : Zero 0x6b806dcdd04ea082b888d806050303424403a122 := C []
private lemma a901 : Zero 0x69e4cd48ea91aba40c8240d0280c503c3a3a3 := C []
private lemma a902 : Zero 0x659b40b8a046ed114f945003028181a2d31b24 := C [Z a894]
private lemma a903 : Zero 0x2018a0e1f3abdeaf02a9268b41206160c8e2d84bf1f := C []
private lemma a904 : Zero 0x3015a8f009d5b5577b268b41a09030b0647142fa1 := C [Z a903]
private lemma a905 : Zero 0x2671d80fc8026e4dd4e5c240d030140628319a5 := C [Z a850,Z a851,Z a902,Z a899,Z a900,Z a901]
private lemma a906 : Zero 0x6072e44267568d5dec240d048180a2c31aa5 := C [Z a904]
private lemma a907 : Zero 0x19f64070e3b050af60891b0b0280d02810e2a94b81f := C []
private lemma a908 : Zero 0x2f019003263b20aaf6ea9388101a14160d94ac84bf9e := C []
private lemma a909 : Zero 0xc200ef89979d7c857a4388100a0d0a0b06c8942ea0 := C [Z a907]
private lemma a910 : Zero 0x15018802213b346af7471190100a0d0a0b06ca94b5a0 := C []
private lemma a911 : Zero 0x702c58c281d7a757a41b0b0280d02810647142c21 := C [Z a909,Z a908,Z a910]
private lemma a912 : Zero 0x701ac8dc0610ebb9abd20c808050685058363a3a2 := C [Z a911]
private lemma a913 : Zero 0x2c0fbe7a030e75dc15e90280d02810062831925 := C [Z a912]
private lemma a914 : Zero 0x2d53164d3b7d8b03aa91908c08030f1c50ad04bd9d := C []
private lemma a915 : Zero 0x2b01e552093b6b8afc285388780604118c8eea94bc1e := C [Z a914]
private lemma a916 : Zero 0x1101a307013ba56b07cc8439c406040308ceec94be1c := C []
private lemma a917 : Zero 0x227002263be90b0c4eb64a1ce2030208c65464c61a := C []
private lemma a918 : Zero 0x327503223bf70b0c8eb64a1c06040308c654e4c11a := C []
private lemma a919 : Zero 0x132e81081deeb586075b250e71018100d4443d1a := C []
private lemma a920 : Zero 0x2103c019403bcfcb09c3211818080338a1d92eb4bc9b := C [Z a919,Z a917,Z a918]
private lemma a921 : Zero 0x4202d210023ba54b07ca93b88c0c04019c50ec84bd9d := C [Z a916]
private lemma a922 : Zero 0x107b4310b3b9d0b070873880c0806118c8eea94ba1e := C [Z a921,Z a920]
private lemma a923 : Zero 0x26018d35163c2b8b13a893887806040308ceea94b91e := C []
private lemma a924 : Zero 0xd846e9d011dc6a58333b8c846060200ce2874309f := C [Z a922]
private lemma a925 : Zero 0x40160328d9e0c7586d3b88c0c0401878e28942f9f := C [Z a923]
private lemma a926 : Zero 0x6a5280c20f103ac691dc642301878e28f3b01f := C []
private lemma a927 : Zero 0x17d280006a4f128ac6a9dc64230300ce2963ae1f := C []
private lemma a928 : Zero 0x407cd00fa069db5857e13887806040308c647742d20 := C [Z a915,Z a924,Z a925,Z a926,Z a927]
private lemma a929 : Zero 0x7085700fe071db5757e11908c0c0401878507142aa1 := C [Z a928]
private lemma a930 : Zero 0x7b697809e54a591e200bc3c030201812a942a20 := C []
private lemma a931 : Zero 0xa40668202cf3032ca89c45e1e0181864a13ab9e := C []
private lemma a932 : Zero 0xc0ae43810f2e12ca697c6406018785e713aa1f := C [Z a931]
private lemma a933 : Zero 0x3607a8460c7970165346406018785e4b32121 := C [Z a932]
private lemma a934 : Zero 0x56a03480a3679e5165c03c0302018123b31a22 := C []
private lemma a935 : Zero 0x2a03682234790a963a04609030103c2c31ca3 := C []
private lemma a936 : Zero 0x53e0de0f82a7937963e412060200c3c2f319a3 := C [Z a930,Z a933,Z a934]
private lemma a937 : Zero 0x780d20000d99e8ba59751f8c8501b020b078714329f := C []
private lemma a938 : Zero 0xb8c0668c40cf4b52cba8f0581e0206c50403a920 := C []
private lemma a939 : Zero 0x7040684000b88f502acd30c8501b03010583f3a6a1 := C []
private lemma a940 : Zero 0x51c351607282276d515f843c0302018122331924 := C [Z a929,Z a935,Z a936]
private lemma a941 : Zero 0x38ab8b009eb6659a65b0ec642c028186cc94359c := C []
private lemma a942 : Zero 0x2900e98b2f1eb0959a6548d80c05160c876b64351d := C [Z a941]
private lemma a943 : Zero 0x2601550d2f9eb0859a61d8c85804028186ca942e1e := C [Z a942]
private lemma a944 : Zero 0xca80c6059c9ec4559c01e0c85804028bc6c714301e := C []
private lemma a945 : Zero 0xe80bf068067cf5642cd30d80c05020b0643b3a49f := C [Z a943]
private lemma a946 : Zero 0x94068038c0f6bc2ce69c47406160c876773b01d := C []
private lemma a947 : Zero 0x27d42073de14b3d289388f05804029a0eea94c01a := C []
private lemma a948 : Zero 0x2380e8a7021eeb859df3b9a00a04160f0e2894369b := C [Z a947]
private lemma a949 : Zero 0xaec0e114c78f74f2cef8f0642c0201450683a91e := C [Z a948]
private lemma a950 : Zero 0xcd80d381b81f0ed5a32268ec5006020b080714319d := C []
private lemma a951 : Zero 0x63412e54c94f74bacef8ec5005020b0643c3a79f := C [Z a949]
private lemma a952 : Zero 0x4c059228327b535672c642c030a05e3a324a0 := C [Z a946]
private lemma a953 : Zero 0x4c1e195898f74b2cef8c8580402818503b3a420 := C [Z a951,Z a950]
private lemma a954 : Zero 0xb43bc4064c0684f5632cd30bc50060281058323a3a1 := C [Z a945,Z a944,Z a952,Z a953]
private lemma a955 : Zero 0x10806847008f959ad1e9000a04018d878463a59d := C []
private lemma a956 : Zero 0xae053e44067ca4168ec500602810062f319a3 := C [Z a955]
private lemma a957 : Zero 0x34a3dde078a2476d4d5f84360903010061e318a5 := C [Z a940,Z a937,Z a938,Z a939]
private lemma a958 : Zero 0x7261f609f82676d495f84060402818121b31626 := C [Z a957,Z a954,Z a956]
private lemma a959 : Zero 0xbc037408b47d1fd6988640303038503431f23 := C []
private lemma a960 : Zero 0x5b019d05253e7c2b4ba28078380c2c29a24 := C []
private lemma a961 : Zero 0x18d01a0093f3eab0b4cc06048381e2c297a5 := C []
private lemma a962 : Zero 0x4efa0e0e7d9f969bc420e04810584031f22 := C []
private lemma a963 : Zero 0xb02980701863ebfeb4de03020241c21294a5 := C [Z a962]
private lemma a964 : Zero 0x5201b3074a3ee94b4f006070483a2c299a4 := C []
private lemma a965 : Zero 0x1c80644000a0cfca12d421c43e06168f8eea83b21d := C []
private lemma a966 : Zero 0xa11d8000be8fc65ad421dc7c2d0f8c8e2853b49e := C []
private lemma a967 : Zero 0x336036600059c7e9516a1c78320907c6c3e326a0 := C []
private lemma a968 : Zero 0x2d103da060d3f0eeb502280f8380c2d29b23 := C [Z a966,Z a965]
private lemma a969 : Pos 0x2201a8033c3f6ccb50e2c140481c0629b64 := M [] []
private lemma a970 : Zero 0xf02ac094b3ee92b4f01d090380c0329625 := C [Z a964]
private lemma a971 : Zero 0x189fc000784fe2cad471c47c0404850c4893ad20 := C []
private lemma a972 : Zero 0x3005560403d07f1496a380809070502c3231ca4 := C [Z a971]
private lemma a973 : Pos 0x1fc0a84165a3ee74b4f012070240c0329566 := M [Z a970,Z a968,Z a967] [P a969]
private lemma a974 : Zero 0x2a601b40e3a3fb44b5261e018242820297a4 := C []
private lemma a975 : Zero 0x12df8242cffb8ad509dc7e2d1080ce2893b11d := C []
private lemma a976 : Zero 0x10053412c87fc616a846428018845a3f323a0 := C [Z a975]
private lemma a977 : Zero 0x6601880001ee3fd1cb542280f048422c29da2 := C []
private lemma a978 : Zero 0xb8c0610987500402d561c464290484858a43ae9e := C []
private lemma a979 : Zero 0x1ff01f12626400eeb558120480c3c2929823 := C [Z a978]
private lemma a980 : Zero 0x460322000368806cd6b4864160a048503f323a1 := C []
private lemma a981 : Zero 0x7902c90501bc40356b5a4160a0481205296a5 := C [Z a980]
private lemma a982 : Zero 0x1be06bc31028f3fcdab5421104814080329227 := C [Z a977,Z a976,Z a979]
private lemma a983 : Pos 0x3d13cf36363e7a0b4ba0e04818080329367 := M [Z a960,Z a959,Z a961,Z a963,Z a972] [P a973]
private lemma a984 : Zero 0x30f8401a04636148a5ac0b048180a0429227 := C [Z a846,Z a845]
private lemma a985 : Zero 0x6ceb901b8c606e4214e5c1a0903014080331527 := C [Z a905,Z a906,Z a913,Z a958]
private lemma a986 : Zero 0x290184163940792b5b67116864060a0a07913294bb1d := C []
private lemma a987 : Zero 0xd81460d1f2036f5ad9388b43203050503c8942f1f := C [Z a986]
private lemma a988 : Zero 0x51100865025fad859c45a0a0a078649e3ae1f := C []
private lemma a989 : Zero 0x3580920725a80d016b5c0604028181410315a7 := C [Z a987,Z a988]
private lemma a990 : Pos 0x8e0dad4603491c020160003201006028100601313e8 := M [Z a831,Z a830,Z a833,Z a825,Z a827] [P a828,P a832,P a829]
private lemma a991 : Pos 0x4801a58210814736146a5ac09030140803291e8 := M [Z a984,Z a847,Z a985,Z a974,Z a982,Z a981] [P a983]
private lemma a992 : Zero 0x2ea00ec816196c401a06028100601313a8 := C []
private lemma a993 : Zero 0x1d5b800078d03082d8b2a47c1203870e2b43b1a1 := C []
private lemma a994 : Zero 0x1d01a20001bf40f02b658240700c0e2d29824 := C []
private lemma a995 : Zero 0x1302b60002c940deeb658120380c1c24296a5 := C [Z a994]
private lemma a996 : Zero 0x18792d0841410b6d6a83882810050200c6cfa4b49f := C []
private lemma a997 : Zero 0x1c0342101c82ec96fe9f4891b00c08050402952fc5401e := C []
private lemma a998 : Zero 0x7e03029a06832c57069521c050200a04018d912fc53a9f := C []
private lemma a999 : Zero 0x7b20a0aa0b4d5be6549c43808028d912f04399f := C []
private lemma a1000 : Zero 0x17553310415ecb766a9388281005020d912e84ba9f := C []
private lemma a1001 : Zero 0xdf308186a0de85c6f7e2d810031b225a70b4419d := C []
private lemma a1002 : Zero 0x3000f4039120dbf5c6b5b1c41005018d912d34369f := C [Z a1001]
private lemma a1003 : Zero 0x700b1e039a2482aa96e691236018100a0805070e2a953820 := C [Z a1000,Z a999,Z a997,Z a998]
private lemma a1004 : Zero 0x12028f351141336b6ca36018100a0805070e2a84af20 := C [Z a996]
private lemma a1005 : Zero 0x5002b7090441b00b8d2891b00c0a0805070e2b64b5a0 := C [Z a1002]
private lemma a1006 : Zero 0x11431b01412b0b694891b00c080805070e2a54b520 := C []
private lemma a1007 : Zero 0x242021841eb0b8e8a9388281005018d920c84ba1f := C []
private lemma a1008 : Zero 0x5301a2101941eaeb8e8901b00c0a08050c8e2a94b6a0 := C [Z a1007]
private lemma a1009 : Zero 0x700cf899b210e75c8b529c43804018d934c84381f := C []
private lemma a1010 : Zero 0x474007842504b9f2b71b00c0805191c552fa4bd9e := C []
private lemma a1011 : Zero 0x15018c081f4275eba4a9a1b00c08050e1c552e54bb9e := C []
private lemma a1012 : Zero 0xb700203428e2ba5ec81b00c08050e1c552f24bc9e := C []
private lemma a1013 : Zero 0x51c00212133d5d236426806040e1c552cf43b9e := C []
private lemma a1014 : Zero 0x100d09081a14e95d3164a6806040e0c8e2cf4389e := C []
private lemma a1015 : Zero 0x201a530054231eb93ca9388c83805018d934b64be9f := C []
private lemma a1016 : Zero 0x430288550242468b99ca9388c838050200c6cb74b81f := C [Z a1010]
private lemma a1017 : Zero 0xc02ba7604429d0ba6271190700a04018d934c94b81f := C [Z a1014]
private lemma a1018 : Zero 0x403ac0e4342678ba46a9388700a04018d934c84bb1f := C [Z a1013,Z a1011,Z a1012]
private lemma a1019 : Zero 0x1400c18181216975dbf5b1c4641c0280c6cb74359f := C []
private lemma a1020 : Zero 0x10a88028d064231cb93c9a1b00c08050e0c8e2a94b7a0 := C [Z a1015,Z a1016,Z a1018,Z a1017]
private lemma a1021 : Zero 0x2d80f20d00a16965dab47f8924d0d806050e0c8e2b6c3520 := C [Z a1019]
private lemma a1022 : Zero 0x300ed09b4a10b45c8b4d0d806040e0c8e2a5434a0 := C [Z a1009]
private lemma a1023 : Zero 0x3340346160320862b9773d6ca51b00c100a0e1c552c85469e := C []
private lemma a1024 : Zero 0xc6706554340ebbbce5528d80604041c593534c49c := C []
private lemma a1025 : Zero 0x203f638ac86819777992710e0281004018d94ae55409d := C [Z a1024]
private lemma a1026 : Zero 0x7005b24402867a9776990a51b00c080805070e2c95401e := C [Z a1025]
private lemma a1027 : Zero 0x19101ab0301a243004bb98a9388c8380a020d94ab44bf9f := C []
private lemma a1028 : Zero 0x24092c4e04867a5776952710e0281004018d94ac853f9f := C [Z a1026]
private lemma a1029 : Zero 0x380544160322862b5773d5271190701408018d94ab65431f := C [Z a1023]
private lemma a1030 : Zero 0x2c11be6e03468600577314a3601810100a0e0c8e2a953c20 := C [Z a1027,Z a1029,Z a1028]
private lemma a1031 : Zero 0x1c101920d0e4396ebc3eb6548d80a0a0e1c568c84c39e := C []
private lemma a1032 : Zero 0x200cc0200c321d845e2c64ad0e205020d990d343e1d := C []
private lemma a1033 : Zero 0x2e028d18018c43afcbc58b4388701405020d952c84bc9f := C [Z a1032]
private lemma a1034 : Zero 0x270186380143da2bcf2fc64ad8380a0400d91144c51b := C []
private lemma a1035 : Zero 0x1ac01ba053743f48bd9efc64ad810031b321a70b4cc9b := C []
private lemma a1036 : Zero 0x1502d2053843f46bd9ed3640d80605042d992fc4c41c := C [Z a1035]
private lemma a1037 : Zero 0x548031a1602884257b5192b63887014080280c6ce55411d := C []
private lemma a1038 : Zero 0x189019400029d4433abdbec85480c100a0e1c56ccf4c09e := C []
private lemma a1039 : Zero 0x53a0bc6cc3087ae979e5903601814100a0e1c56cc95409e := C [Z a1034,Z a1036,Z a1037]
private lemma a1040 : Zero 0x37350000ec222be5ef7640d80a0a0e1c58ec943a9e := C []
private lemma a1041 : Zero 0x3d00d503aea23985efb67b20e2080200d92d343b1d := C []
private lemma a1042 : Zero 0x3b4110803660287ae179111fe249523601814100a0e0c8e2b6d3ca0 := C [Z a1039,Z a1038]
private lemma a1043 : Zero 0x80ec8000ed222bc5ef7548d80a0a0e0c8e2c7436a0 := C [Z a1040]
private lemma a1044 : Zero 0x2054c160288e557bdd5236018100a0805070e2c853920 := C [Z a1041]
private lemma a1045 : Zero 0x3015f8834a0f075c74388c814080280c6c9042d21 := C [Z a1008]
private lemma a1046 : Zero 0x690bb502ac01412a4b690710e02810050200c6c894aea1 := C [Z a1006,Z a1004,Z a1003,Z a1005]
private lemma a1047 : Zero 0x10766815e00c3a10965c8b388c838050200c6c9a42e21 := C [Z a1022,Z a1020,Z a1021]
private lemma a1048 : Zero 0x36211c052c22872d1787ce2320e02810050200c6ca9535a1 := C [Z a1031,Z a1033,Z a1042,Z a1043,Z a1044]
private lemma a1049 : Zero 0xc3a80383210465c84388c8380a040106c9542fa1 := C []
private lemma a1050 : Zero 0x10d8c280d12752fb29f4380a0400c6c893a921 := C []
private lemma a1051 : Zero 0xc06441849133fafc0a2438050200c6c9a3a821 := C []
private lemma a1052 : Zero 0x88062c21ed12e62fbaa2414080280c6c903a721 := C []
private lemma a1053 : Zero 0x437bf089d2941254b69036018100a080507064714ac22 := C [Z a1046,Z a1045,Z a1049,Z a1047,Z a1030,Z a1048]
private lemma a1054 : Zero 0x1f0078840111274afb28d8060805070647d3a6a2 := C [Z a1050]
private lemma a1055 : Zero 0x595018051414afdb0701408020a0807c3a6a1 := C []
private lemma a1056 : Zero 0x66407d04c0d13cfafd610050040402838453a522 := C [Z a1055]
private lemma a1057 : Zero 0x19e73046f15209295b48190701408028100636423a3 := C [Z a1053,Z a1054,Z a1052,Z a1051]
private lemma a1058 : Zero 0x5029823fc0504842da1070140802810062839ca5 := C [Z a1057,Z a1056]
private lemma a1059 : Zero 0x35c8508d15272fee12414090200c7e893a5a1 := C []
private lemma a1060 : Zero 0x4018c5501457b6c02eb62000c120a0f12552fc4bd9e := C []
private lemma a1061 : Zero 0x1650202456ecc02ab63890006090512552fb4c09e := C []
private lemma a1062 : Zero 0x3a80c780014222c6c6071649c480030507892df4389e := C []
private lemma a1063 : Zero 0xdc4083516b83039b24e2400487892f03b61e := C []
private lemma a1064 : Zero 0x4e03830a0285458d6c0e2490f028120401900e2c94b49f := C [Z a1062,Z a1063]
private lemma a1065 : Zero 0x36834f00c48822b215ff62487814090200c807142aa1 := C [Z a1061,Z a1060,Z a1064]
private lemma a1066 : Zero 0x11407d4ad1914fbafe58c814090200c483f3a1a3 := C [Z a1059]
private lemma a1067 : Zero 0x2426b406d11d14fb2fe58900604048283c323a024 := C [Z a1066,Z a1065]
private lemma a1068 : Zero 0xa00cd8000d7a2f6960a3a7224100a1621d6d6a4459a := C []
private lemma a1069 : Zero 0x1002c5070245d86c138eb5b21c580a04001134e4c41b := C [Z a1068]
private lemma a1070 : Zero 0x3303da0b0545d80c138893b800100a161c50eb64bd9e := C [Z a1069]
private lemma a1071 : Zero 0x9018f142446152c14e8900010100a161c50ed04b81e := C []
private lemma a1072 : Zero 0x776a05104632ac182a9439c45800191dd34b64c69d := C []
private lemma a1073 : Zero 0x19e640925465a0c1baa9439c45804000c934d04c11d := C []
private lemma a1074 : Zero 0x7766175e46430c18ca9439c45804001dd34c84c31d := C []
private lemma a1075 : Zero 0x9aa0301a313e60bb54a1ce204191dd34ae4411d := C []
private lemma a1076 : Zero 0x19a03fb2b044627ac1769a3b8c80004161c50ea94bf9e := C [Z a1075,Z a1072,Z a1074,Z a1073]
private lemma a1077 : Zero 0x8b08987a33c360e64d1dc6400161c50eb643d1e := C []
private lemma a1078 : Zero 0x13d2c000669199c3073268ee32021c50eae3b79e := C []
private lemma a1079 : Zero 0x19b019c161046936c1feae439c41408021dd52c84c29d := C []
private lemma a1080 : Zero 0x47f00018346a9ec22ab2439c4580a041dd52c84c61d := C []
private lemma a1081 : Zero 0x9721b0246e10c28185a732000085b326bd8c4de16 := C []
private lemma a1082 : Zero 0x1003460c368de618576bceb5b0b01408003229d8955917 := C []
private lemma a1083 : Zero 0x101ec44211c1db0b1d79d6c95b0b01408003229d8a5e317 := C []
private lemma a1084 : Zero 0x3874381b471b6c2e8eb64a1c580a003229d6e4d017 := C []
private lemma a1085 : Zero 0x28c01a6034647596c36f7c64ad8580a043229d874d815 := C []
private lemma a1086 : Zero 0x1a9018f0002b8473b2c36f7264020142c43ad993744d296 := C []
private lemma a1087 : Zero 0x1b202a6036c4754ac36f4e64020142c43ad9937c4d196 := C [Z a1085]
private lemma a1088 : Zero 0x2c790001a5477b0c3756a64ad90e2c0502191744d217 := C []
private lemma a1089 : Zero 0x380916741a8db3d84ea9cc800020142c5b325d75e55398 := C [Z a1081,Z a1082,Z a1083]
private lemma a1090 : Zero 0x2ba01fd431c471b4c2e94e64000142c43b25d7624cf98 := C [Z a1084]
private lemma a1091 : Zero 0x44a3804478f2c3754f6400010715b325d75e4d218 := C []
private lemma a1092 : Zero 0x101f401a105478f0c374eb64ad90e7104001914f4cd99 := C [Z a1091]
private lemma a1093 : Zero 0xa175403001c8db3984e9d6c95b21c580a04001914e54f19 := C [Z a1089,Z a1090,Z a1086,Z a1087,Z a1088]
private lemma a1094 : Zero 0x8b63c028f7558975d6c95b1c4580a04001915e54f19 := C []
private lemma a1095 : Zero 0x5018a080247d8ac50ac854800147143ad9a0ee4ca9a := C []
private lemma a1096 : Zero 0x3e0574242e8f9b589f590a900020142c38a1d6cd05499c := C [Z a1095]
private lemma a1097 : Zero 0x2e1f44058e068db2d84d9907700020142c38a1d6cc95489c := C [Z a1093,Z a1092,Z a1094]
private lemma a1098 : Zero 0x4018c02018346c7cc268b6439c4580a041dd52c04c61d := C []
private lemma a1099 : Zero 0x1700c38000daa40a862c962a1ce22c041dd52c84429d := C []
private lemma a1100 : Zero 0x6a018d2e02483d0c5cafc75b20140400325dd5e4cb97 := C []
private lemma a1101 : Zero 0x19ba830fa42c063137e3210e0a02325dd6a44897 := C []
private lemma a1102 : Zero 0x2a03b6346248310c5cad464800080a38a1d90eb4c41a := C [Z a1100,Z a1101]
private lemma a1103 : Zero 0x53e2902075c028d8f5846d2ef7e1527719000100a161c50eb6d449e := C [Z a1098,Z a1097,Z a1096]
private lemma a1104 : Zero 0x20990a8049056d8b25527700010100a161c50ec85411e := C [Z a1102]
private lemma a1105 : Zero 0x101ef06018446a9cc22aa93b8c8100a161c50eb24c29e := C [Z a1080]
private lemma a1106 : Zero 0x1b66900029f4807cc592a93b810100a161c50ec04bf1e := C []
private lemma a1107 : Zero 0x1383642202a313c60bb439c45804000c8ee9a4361f := C [Z a1076,Z a1078,Z a1077]
private lemma a1108 : Zero 0x3e3d5c09704e8d21183fd0e71160281004000c8eea953d9f := C [Z a1079,Z a1105,Z a1103,Z a1106,Z a1099,Z a1104]
private lemma a1109 : Zero 0x1a001991e014892cc67a963b800100a161c512a94bd9e := C []
private lemma a1110 : Zero 0xb10200a443463394b1dc0008050b0e2a84349e := C []
private lemma a1111 : Zero 0x3500013522c131adaa0e21e021dd34ae3b71d := C []
private lemma a1112 : Zero 0x4d4400019148a7cc6b6a8388b03c04001dd34a94bf1d := C []
private lemma a1113 : Zero 0xa80c58213a463f637454a24e21e021dd34ae4401d := C []
private lemma a1114 : Zero 0x184760d0a48f82c760a9449c4581e0200134d04c01d := C []
private lemma a1115 : Zero 0x3570a0648e36c704a9449c4581e02000eeb74bf1d := C []
private lemma a1116 : Zero 0x7c0481492848c7cc6e89a3b800081e161c512a94be9e := C [Z a1113,Z a1115,Z a1114]
private lemma a1117 : Zero 0x1401408c80c92453d635b4d1dc00040f0b0e2a84359e := C [Z a1112,Z a1111]
private lemma a1118 : Zero 0x31019d0331491dac77eae541dc080805078e2c94bf1c := C []
private lemma a1119 : Zero 0x1ece1c88929758f896ca800020141e161c552d05459c := C []
private lemma a1120 : Zero 0x310196052e49716c83ad0388781404002a192d44bf9b := C []
private lemma a1121 : Zero 0x330056e786492e1d9074e22c0f0281004001dd50c953d9d := C [Z a1120]
private lemma a1122 : Zero 0x31405268206928718f715271160781408001dd50b65441d := C [Z a1119]
private lemma a1123 : Zero 0x100320000330932f9916552711607814080200150d053e9d := C []
private lemma a1124 : Zero 0x36a1a0949364c784a9388b03c0a041dd50b24c21d := C []
private lemma a1125 : Zero 0x1a11d6036666923ad8efd507700010100a0f0b0e2a953d1e := C [Z a1118,Z a1124,Z a1122,Z a1121,Z a1123]
private lemma a1126 : Zero 0x2019000019249c40c8faa93b820141e161c512b24c19e := C []
private lemma a1127 : Zero 0x96030a160493ac191f5527700020141e161c512b65439e := C []
private lemma a1128 : Zero 0x19271092a49b5ec8e8a93b810100a0f1c512ae4be1e := C []
private lemma a1129 : Zero 0x1a03d73200c9a453c635b449c4581e02000ee9a4351f := C [Z a1117,Z a1116]
private lemma a1130 : Zero 0xc9816a9127243e76339449c4580a04000ee964341f := C [Z a1110,Z a1109]
private lemma a1131 : Zero 0xe00c78000d5a507c64d664a58e22c0026990d04429b := C []
private lemma a1132 : Zero 0xe601568880d6a507a64d654a58e22c001dd34c84409d := C [Z a1131]
private lemma a1133 : Zero 0xe2b58e85a4ff764b954a58e22c000c8eeb743d9d := C []
private lemma a1134 : Zero 0xd0825b173324f9c64b94d1dc6400161c52ca943d1e := C [Z a1133,Z a1132]
private lemma a1135 : Zero 0x24980c40002cda52dd65025b2a4ee1e38a695cc84481c := C []
private lemma a1136 : Zero 0x15e00cd0001eb253a26502571c43c04191dd52b743e1d := C []
private lemma a1137 : Zero 0x1eb01500002fb25282650257268e21e191dd52b64449d := C [Z a1135]
private lemma a1138 : Zero 0x637903284aaa0ca04b6388b03c00191dd52b74c39d := C []
private lemma a1139 : Zero 0xce826d0002fba52816502549dc64040f1c534ae43d9e := C [Z a1137,Z a1136]
private lemma a1140 : Zero 0x7401ff06294aa9eca04a93b8c8001e161c534b64c31e := C [Z a1138]
private lemma a1141 : Zero 0x3908890605f84a500ca049a388b03c04000c8eea94bc1f := C [Z a1139,Z a1140]
private lemma a1142 : Zero 0x6817b403804f487ccc6727700010100a0f0b0e2894b320 := C [Z a1130,Z a1129,Z a1125,Z a1128,Z a1126,Z a1127]
private lemma a1143 : Zero 0x2fc82f2a4b424f9a64b93b8c80008050b0e296431a0 := C [Z a1134]
private lemma a1144 : Zero 0x4f2aba059d1945d58c13877190000808050b0e2874b420 := C [Z a1070,Z a1071,Z a1107,Z a1108]
private lemma a1145 : Zero 0x1018e00018f4ae26caeab6541c458001421d52b74c79b := C []
private lemma a1146 : Zero 0x28902e03a01a94adf2caea71160281004000a064874b1a1 := C [Z a1145]
private lemma a1147 : Zero 0x8806380006c12c5932d7a690e00020b0eea83b09e := C []
private lemma a1148 : Zero 0x2181791780da258ae65af19000080805078587742822 := C [Z a1147]
private lemma a1149 : Zero 0x1aabc2856f81a2ea9607f160781408020005032425a3 := C [Z a1144,Z a1142,Z a1143,Z a1141,Z a1146,Z a1148]
private lemma a1150 : Zero 0x2280d00000f2a5aa465e5288d80608050c87e7142fa0 := C []
private lemma a1151 : Zero 0x3180d9838da5b6e65e52a0d80604040c87e7142ea0 := C []
private lemma a1152 : Zero 0x79cfc14a12d31b2f00d806040407864393a3a2 := C []
private lemma a1153 : Zero 0x826e8a0125a6165de140000604040283c3242224 := C [Z a1152,Z a1150,Z a1151]
private lemma a1154 : Zero 0x300d98100c025cf665f5520241004160e480a94321f := C []
private lemma a1155 : Zero 0x200c08b0f25dda65ff44910580404024e2a44339e := C []
private lemma a1156 : Zero 0x50156150fa5dd965ff388fc1208020b088894311f := C [Z a1155]
private lemma a1157 : Zero 0x7380688000bc1304033171c4722c040c8bea43b21e := C []
private lemma a1158 : Zero 0xfec064c0016392fb133171c4722c040fcbe893b21e := C []
private lemma a1159 : Zero 0x6c40f7800163d2fb0b31717c7e32040b072713af9f := C [Z a1158,Z a1157]
private lemma a1160 : Zero 0x62c23c8e4060d2e79b2fa8e4580404024643f3a5a2 := C [Z a1154,Z a1156,Z a1159]
private lemma a1161 : Zero 0xa152c03700c8a6457f1c3c0a048100624319a5 := C [Z a1067]
private lemma a1162 : Zero 0x61973242bd8151753b03f87814080200c002839ba5 := C [Z a1149,Z a1153]
private lemma a1163 : Zero 0x4038c000390821056d08080504024141731726 := C []
private lemma a1164 : Zero 0x4dc334339c1d14c82fe3800060404024141e39926 := C [Z a1161,Z a1162,Z a1160]
private lemma a1165 : Zero 0x1d06242614090483ada100c080504024141c39a26 := C [Z a1058]
private lemma a1166 : Zero 0x2a80b8d262bc66bf1903816080200050a942823 := C []
private lemma a1167 : Zero 0xe039e034e04989c999581c0b04010002831825 := C [Z a1166]
private lemma a1168 : Zero 0x60406a448ad3288b3a41c4641c0282c6c7e3ac20 := C []
private lemma a1169 : Zero 0x58032e3220991e59cbc6c0b040706467323a1 := C []
private lemma a1170 : Zero 0x340ed8ac45323c33978c838050402c24363a322 := C [Z a1169,Z a1168]
private lemma a1171 : Zero 0x24f82a8c98fed9c68500b04014382d31da3 := C []
private lemma a1172 : Zero 0x8e0334323e98d819c04380504024242731ba4 := C []
private lemma a1173 : Zero 0x34032800035c99bd19dc0640905848483f32122 := C []
private lemma a1174 : Zero 0x15c30204d128cf84e55489c1208000785afc4bb1d := C []
private lemma a1175 : Zero 0x1ff01ef01b70a4d04ccef8a91382410000f0b4e2c84b81f := C [Z a1174]
private lemma a1176 : Zero 0x80d00ca026a196835388b43c000402466a942ea0 := C []
private lemma a1177 : Zero 0x1540ad474063934c334198cc1208000785a713a521 := C [Z a1176]
private lemma a1178 : Zero 0x63c0e4806f46133f9b3bb0b43c00040244e323a2a2 := C [Z a1175]
private lemma a1179 : Zero 0xe0be2e109ac21a140500b040003c2d31ca3 := C []
private lemma a1180 : Zero 0x2b02a90601eb4cd6ecee01e0482c242429924 := C [Z a1173]
private lemma a1181 : Zero 0x648064c700935eab4338c850240289c5a713aba0 := C []
private lemma a1182 : Zero 0x7e034006ac9b291a20ce22d02890508b3281f := C []
private lemma a1183 : Zero 0x2f01fb05654d92ad1062d02890503329d21 := C [Z a1182]
private lemma a1184 : Zero 0x3a80c5828d26ed7688c449c4660509124eea943a9c := C []
private lemma a1185 : Zero 0x1480d10000e5a6ffe6894730142432249dd52fc43e9a := C []
private lemma a1186 : Zero 0x1d01690280e626ffd6894549dc923209014e2e643c1b := C [Z a1185]
private lemma a1187 : Zero 0xe8c0640147538b6344cb4116710284892e53b69a := C []
private lemma a1188 : Zero 0x7dc0af8147d38b5344ca2ce20509124eec83b49c := C [Z a1187]
private lemma a1189 : Zero 0x3600c10000f7272b1689e64924243338a9590d044419 := C []
private lemma a1190 : Zero 0x1ee80de0002cca744768a154924243338a9590eb44419 := C []
private lemma a1191 : Zero 0x1ea81538002fe273e468a164294e2330912552d04439a := C [Z a1190]
private lemma a1192 : Zero 0x1e9026f8180f8272af689e549dc9212199c54ac84421b := C [Z a1189,Z a1191]
private lemma a1193 : Zero 0x14883508180f8a72ae689e529c4661219124eea943e9c := C [Z a1192]
private lemma a1194 : Zero 0x1200b201406a93723b4461dc9212028cce2893b11d := C [Z a1184]
private lemma a1195 : Zero 0x2b80d8800144275d868a13b9246412028cce2a94381d := C []
private lemma a1196 : Zero 0x161b30192276bc68a164aa09212028a0e2e643d19 := C []
private lemma a1197 : Zero 0x15443145406ad372334461c46605090c892773ae9e := C [Z a1194,Z a1186,Z a1188,Z a1193,Z a1195]
private lemma a1198 : Zero 0x7104b706006b13722b4461246412028a066713ac1f := C [Z a1197,Z a1196]
private lemma a1199 : Zero 0x1ac6c0002984dbb2d11849190a066672a41f := C []
private lemma a1200 : Zero 0x9629de38289b6ada2206628028486449323a0 := C [Z a1199,Z a1198]
private lemma a1201 : Zero 0x5e60300060e9e179a290642709014483632221 := C []
private lemma a1202 : Zero 0x5a02db03e2c9b6a5a2205024028484e32321a2 := C [Z a1200,Z a1201]
private lemma a1203 : Zero 0x9803160003ae9e5e9a29c662d028246449322a0 := C []
private lemma a1204 : Zero 0x2ac1ad340054d7a4d0ce2709014482829b23 := C [Z a1181,Z a1183,Z a1202]
private lemma a1205 : Zero 0xe153403ee03d899ad99dc0240b04820001e318a5 := C [Z a1180,Z a1178,Z a1177,Z a1179]
private lemma a1206 : Zero 0x131cee40074d7a0d0ce12058240a24296a5 := C [Z a1204,Z a1203]
private lemma a1207 : Zero 0x3d80daede4098d7d9c04240b048200a1c319a5 := C [Z a1172,Z a1171,Z a1170]
private lemma a1208 : Zero 0x6e9f414413da0b46e1dce2320b820e4a43b39d := C []
private lemma a1209 : Zero 0xb80a6c14893d97b46e1c87e080b8c8e2773b11e := C [Z a1208]
private lemma a1210 : Zero 0x1a40ed43c913d96b46e0fc50180405c64713ab20 := C [Z a1209]
private lemma a1211 : Zero 0x1db1831ba7d9168ef3b9c42e08201c90ec943d9b := C []
private lemma a1212 : Zero 0x8050c144c9f495a3ac3c17040605040321a1 := C [Z a1211]
private lemma a1213 : Zero 0x54032644089ea51a2e8000304024180e315a6 := C []
private lemma a1214 : Zero 0x1f80d489be27e9868fd388a01003000487cd842e21 := C []
private lemma a1215 : Zero 0xcdf010fd3fa0b4881c4500d0400c24da3a9a1 := C []
private lemma a1216 : Zero 0x100cb0e19a7fbd6914388a01a080180024e342ba1 := C []
private lemma a1217 : Zero 0x92d8a80a805a69453b8341003000487ca942ba1 := C []
private lemma a1218 : Zero 0xa00a118405402cb4990f82400018201a773a222 := C [Z a1217]
private lemma a1219 : Zero 0x1b00d03281a81ab69c8090000608048341c3242124 := C []
private lemma a1220 : Zero 0x417a1a035056cd4a6890e0381004018a0b0a94b49f := C []
private lemma a1221 : Zero 0x4ace5a04a11c5ab0952813880c100e0e1dd12b65479c := C []
private lemma a1222 : Zero 0x3320534b00ca1091aab112770e0381004019c502a95409d := C [Z a1221]
private lemma a1223 : Zero 0x601a43d0250700d4de770e0381004019c502a84b79d := C []
private lemma a1224 : Zero 0xd00d1830b285ed6b1f449c4360304038ee904349e := C []
private lemma a1225 : Zero 0x1704fc01b201506e0d4da77190701c080200ce2814b49f := C [Z a1223,Z a1222]
private lemma a1226 : Zero 0x180f7a0012827f6a2d190701c080200c5058428a1 := C [Z a1220]
private lemma a1227 : Zero 0x29b68000e0287626b2a388701c080d8b096894331f := C []
private lemma a1228 : Zero 0xf807cc000ac54378b5950701c0904010362c3a0a3 := C [Z a1227]
private lemma a1229 : Zero 0x38064050114448b5ad8bc1c090200c48323a1a1 := C []
private lemma a1230 : Zero 0x3e058c600aa2241ad6c4803020241c2f31b22 := C [Z a1229]
private lemma a1231 : Zero 0xf2d8d80a89f56b8f1f0b01004000bce2d042f9d := C []
private lemma a1232 : Zero 0xb90039a8aec6bd8548f81004140bce2ae4369d := C []
private lemma a1233 : Zero 0xd380e22680a89f46b8b388bc0004040b07c7742e1e := C [Z a1231]
private lemma a1234 : Zero 0x601f080df81289f36b8b1f0b01004000a05e7142b9f := C [Z a1233,Z a1232]
private lemma a1235 : Zero 0x1b6600018151a3ad99aa91b0b0460e041c550b24c11b := C []
private lemma a1236 : Zero 0x1ade0436a360db33552361608c1c08001c550b65431b := C []
private lemma a1237 : Zero 0x1e03361858a3aa1b3e55271000201c23160d912b65429c := C []
private lemma a1238 : Zero 0x102ef28018351a36d99a361608c1c0802000e2a84b29d := C [Z a1235,Z a1236]
private lemma a1239 : Zero 0x80cb093828c846cb8388c80808118b06c834321e := C []
private lemma a1240 : Zero 0xea0368bc01a8c816ca11608c1c08020005032426a1 := C [Z a1239,Z a1238,Z a1237]
private lemma a1241 : Zero 0x311c8188290cd6d1b548c80604040bc6cbd4311c := C []
private lemma a1242 : Zero 0x2880de82a62905a6d19350d85e080200c64a942f9d := C [Z a1241]
private lemma a1243 : Zero 0xec0bb421694826368c8d85e080200c645a3a59f := C [Z a1242]
private lemma a1244 : Zero 0x1e3430002a652534da8277230c80004071c5532d4bf1a := C []
private lemma a1245 : Zero 0x420342000384a4bf9b5063a7719000060404038e3295401a := C []
private lemma a1246 : Zero 0x1e101cc120952426da5ea938838080019118ef1a4be9b := C [Z a1244]
private lemma a1247 : Zero 0x101992d11529f4db3cc8388381004018008cd04b49b := C []
private lemma a1248 : Zero 0x80091a8a4aa473db484ee4619000060404038e2a95391c := C [Z a1246,Z a1245]
private lemma a1249 : Zero 0x7bc170b2941e6d6a3b918640302020e2be4331c := C []
private lemma a1250 : Zero 0x3301e65412529f2db3c7723000060404038e2c84b31c := C [Z a1247]
private lemma a1251 : Zero 0x48d410214a6236cd1dc8c3200038e2c73b09c := C []
private lemma a1252 : Zero 0x2401af4c1252c00dbe483230c8500302020e2a94b91c := C []
private lemma a1253 : Zero 0x111fc0c754be5374055564080732677663c496 := C []
private lemma a1254 : Zero 0x37313f00a98d56e87b7ad8e20e00226538b44d15 := C []
private lemma a1255 : Zero 0x5101f501822e530bedd06b4449185000071c552b64c39a := C [Z a1254]
private lemma a1256 : Zero 0x56dc000332a6769bc696c89230a0000304038e2c95409a := C []
private lemma a1257 : Zero 0x350190392a53492de34a93882008031411912be4bc9b := C []
private lemma a1258 : Zero 0x2f01f1037a52edadd00a93883810031411912b24be1b := C [Z a1253]
private lemma a1259 : Zero 0x420f1203de02a5d91b991124614000060404038e2a95391c := C [Z a1258,Z a1255,Z a1256,Z a1257]
private lemma a1260 : Zero 0x10192260152da4dc7c4614000060404038e2a84b01c := C []
private lemma a1261 : Zero 0x1308b101d1265239cda4271070200803000c88c774af9d := C [Z a1248,Z a1249,Z a1251,Z a1250]
private lemma a1262 : Zero 0x6174283553818df4ea83b8381004018008ca94b39b := C []
private lemma a1263 : Zero 0xc29b828429cfd6fe9549dc1c040011912b44369b := C []
private lemma a1264 : Zero 0x2201b71f01539c0df9e8923000060404038eea94b31c := C [Z a1263]
private lemma a1265 : Zero 0x38063c31554db7b7c29dc1004018c88c833a99d := C []
private lemma a1266 : Zero 0x581d82e8729bfe6f913b8381004018008c894299d := C [Z a1262,Z a1264]
private lemma a1267 : Zero 0x5613a104e4275239ada4246190a00003020201c714ad1e := C [Z a1261,Z a1252,Z a1260,Z a1259]
private lemma a1268 : Zero 0x1c43b211753d46e02877350c80604041a0e2a94bc1a := C []
private lemma a1269 : Zero 0x1e00e2108c29ea27014389a01004018c8d4774329b := C [Z a1268]
private lemma a1270 : Zero 0xd9d80006b14fe2381d1a8640302020d0773aa1c := C []
private lemma a1271 : Zero 0x19f5c0001fb5413ce07aa93b9a81004019c550b94c097 := C []
private lemma a1272 : Zero 0x6101db0313540bae074a83880c0808351dd36a94c018 := C [Z a1271]
private lemma a1273 : Zero 0x1a701a3173554416e0b0a9449c40608351dd36b64c698 := C []
private lemma a1274 : Zero 0x4902cf21265437ae09c9b3b9a81004019c512a94bf99 := C [Z a1273]
private lemma a1275 : Zero 0x1902e41a8aaa05b703a449c40604041a8ee9b4361a := C [Z a1272,Z a1274]
private lemma a1276 : Zero 0xd7035ea58b2a05a703a3b9a876080200ce2894339b := C [Z a1275]
private lemma a1277 : Zero 0x640ee0986d4f4fb80a16864280181010683a71e := C [Z a1269,Z a1270]
private lemma a1278 : Zero 0x5c2e41c4714f4f380a0ec1004018a0645a3a59f := C [Z a1277,Z a1276]
private lemma a1279 : Zero 0x180c7782f897a91c56d21070200803000a064464249f := C [Z a1267,Z a1265,Z a1266]
private lemma a1280 : Zero 0x1001a5230354c0ce14ab4388f808001410152ba4bf9b := C []
private lemma a1281 : Zero 0x16f4181ea9bc5c4015240140000604040f8e2ba53c1c := C []
private lemma a1282 : Zero 0x1028e3a0c54b58e11ca9200a00004178f8e2b44bc1c := C [Z a1280]
private lemma a1283 : Zero 0x2e09b6037c04a9489c228e23e178200803000a080a95389d := C [Z a1282,Z a1281]
private lemma a1284 : Zero 0x2f00c60285aa43a7085388bc1004018a0809c42f9d := C []
private lemma a1285 : Zero 0x5b1901daa8c5717a549000004178f8eeb44361c := C []
private lemma a1286 : Zero 0x1c02b001db3a550b4e2ec771f0bc10040180080a94b29d := C [Z a1285]
private lemma a1287 : Zero 0x1e40624b80953c938a41dc5e080200c809c3a99d := C []
private lemma a1288 : Zero 0x306d801c30c54872e10a40140000604040bc7c714af1e := C [Z a1284,Z a1283]
private lemma a1289 : Zero 0x1801f70400e828fd66d19190000604040385e3642420 := C [Z a1243]
private lemma a1290 : Zero 0x71279837218291c46d21190a00003020201c3b42420 := C [Z a1279,Z a1278]
private lemma a1291 : Zero 0x17c1002555c0e574e31b00006081d9c56d294bf9a := C []
private lemma a1292 : Zero 0xe80c50c182ab7772db548f80604040ece2c64341c := C []
private lemma a1293 : Zero 0x3001e54c0255524e51ea91f0d80003040ece2b64b99c := C [Z a1291]
private lemma a1294 : Zero 0x1d16f52035587ae6143e1b0000604040ece2c94b31c := C []
private lemma a1295 : Zero 0xcf05c755600b979aa47c36000ece2c73b39c := C []
private lemma a1296 : Zero 0x18405d001d12855452e516711d8200803000d87ca94b29d := C [Z a1293,Z a1292,Z a1295,Z a1294]
private lemma a1297 : Zero 0x1fa38104aa9cb7289388200803000d87c9b42b9d := C []
private lemma a1298 : Zero 0x1883dc814880aa9ca72701f0d800030202076714291e := C [Z a1297,Z a1296]
private lemma a1299 : Zero 0x423580ab07554d739380bc1c080200c003639da1 := C [Z a1298]
private lemma a1300 : Zero 0x7482f900e381544f835c58a0000404038462c3a022 := C [Z a1234,Z a1240]
private lemma a1301 : Zero 0x780c71a902b00a741f64a247c0002024d0d44361a := C []
private lemma a1302 : Zero 0x5be8314ab0b97456549a01204000f912d44359b := C []
private lemma a1303 : Zero 0xb80b00aaf6574051f0b0000404024d0a842c1c := C []
private lemma a1304 : Zero 0x1a301af540155c28e76268048200800160c87c714b19d := C []
private lemma a1305 : Zero 0x34065800068d5761ba029a01004160c87c883ac9d := C []
private lemma a1306 : Zero 0xc901ffad06aaf597405340241004000b07c8942b9d := C [Z a1303,Z a1301,Z a1302]
private lemma a1307 : Zero 0x25019f57055648ce936a9440b008081d9c512e34c31a := C []
private lemma a1308 : Zero 0xb018b0c07566ace9eca9440f8642c041c536b64c69a := C []
private lemma a1309 : Zero 0x3e451f0b567c2ea04a9440f8642c02020e2b94c01a := C []
private lemma a1310 : Zero 0x5c06180006755aaaba92320e2041f22172d43ba99 := C []
private lemma a1311 : Zero 0x29d03802e08566aae9ec9b38820082c190f910a94bf9b := C [Z a1308,Z a1309]
private lemma a1312 : Zero 0xcfbf00014eab4d575244d9c4102c190f910b643d1b := C []
private lemma a1313 : Zero 0x3b96c051056caeea50c8388ec102c1f2216cc94c819 := C []
private lemma a1314 : Zero 0x2940293051256caaea50a9388ec102c190f910b64c41b := C [Z a1313]
private lemma a1315 : Zero 0x4815e2e8bab2187499440f85804040ece2894361c := C [Z a1307]
private lemma a1316 : Zero 0x5103d7051356ca8ea50881f0c85804040ece2a94bd1c := C [Z a1314]
private lemma a1317 : Zero 0x3a0302ca02ae375d5f5503e16000080804a6e537d54816 := C []
private lemma a1318 : Zero 0x44b1440573f6ec653b540f858000202253864c816 := C []
private lemma a1319 : Zero 0x2178e8595d353b384ed503e16000080804a6e538a5d516 := C []
private lemma a1320 : Zero 0x1e425202ae2b9d55276a81f0b0000404026537954b16 := C []
private lemma a1321 : Zero 0x397888eab95e75e29daa07c2c02026538044616 := C []
private lemma a1322 : Zero 0x1a27280157348ebef3b540f800040426e53834cb16 := C []
private lemma a1323 : Zero 0x4095405ec06ae2b1d551f8a81f0b0000404025372954418 := C [Z a1320,Z a1317,Z a1321,Z a1322,Z a1318,Z a1319]
private lemma a1324 : Zero 0x1901b7222f57794edf4b9388241004000b150e34b999 := C []
private lemma a1325 : Zero 0x34248300abb4876f45c9c41204000f950d443699 := C []
private lemma a1326 : Zero 0x18702fe2b0557688ede8a81f0b0000404024e2b94b61a := C [Z a1325,Z a1324]
private lemma a1327 : Zero 0x9398000c2abcc4771f540f80004049c536d44361a := C []
private lemma a1328 : Zero 0x9a001aabdec7750b39c4082c1f225937a44997 := C []
private lemma a1329 : Zero 0x3001e5301057b76ee7ec9448f8580002020e3674c018 := C [Z a1328]
private lemma a1330 : Zero 0xa76620257edcefaf033882408001f225a9294c397 := C []
private lemma a1331 : Zero 0x2406d0065c3960e63c67ca5f80904010002c44b8e078a5d895 := C []
private lemma a1332 : Zero 0x11492513581daf0df297e02008001638e077f4cb95 := C []
private lemma a1333 : Zero 0x1432021a58328f19afc04820082c44b8e07844ca95 := C []
private lemma a1334 : Zero 0xd20776052830b03a1e1be06e3448b0000404025f92954916 := C [Z a1332,Z a1333,Z a1331]
private lemma a1335 : Zero 0xe6097e05c402b039de155f80904010002c44aa5c70354697 := C [Z a1334]
private lemma a1336 : Zero 0x49028f6e0157e42efa2b93882408001f22552d44bf99 := C [Z a1330]
private lemma a1337 : Zero 0x3e0bb605c872b027de14d72710482008001622552e354299 := C [Z a1335]
private lemma a1338 : Zero 0xa05cc032804af6dddcf57271048200800160f912c953f99 := C [Z a1329]
private lemma a1339 : Zero 0x6a5b171f586f4f36eb93882410041f22552e94c199 := C []
private lemma a1340 : Zero 0x2ac6a2448587eef39cc94d9c41204000f912d44bf99 := C []
private lemma a1341 : Zero 0x16368000ccac4f479f26a26ce2001f22552df44319 := C []
private lemma a1342 : Zero 0x9a19780b2206af6d9dcf552891f0b0000404024e2b953f1a := C [Z a1338,Z a1336,Z a1337,Z a1339]
private lemma a1343 : Zero 0x1501cc0001e158958f3e4a9448f80004049c536d44bf1a := C [Z a1341]
private lemma a1344 : Zero 0x6a63018af58ddc9552891f0b00008049c536b65459a := C []
private lemma a1345 : Zero 0x209b203f0015712aea5e9b388241004000b07ca84b59b := C [Z a1323,Z a1326,Z a1327]
private lemma a1346 : Zero 0xc21900bae04af51ddc7d3671048200800160f912a953e9b := C [Z a1344,Z a1342,Z a1340,Z a1343]
private lemma a1347 : Zero 0xab811f2b83e752d4d9c41208020b1129c4359b := C []
private lemma a1348 : Zero 0x2c466053f58c26f3f89b388241000160f912b64bc1b := C []
private lemma a1349 : Zero 0x1d1730002c458cf2f40271048200800160f912b94b59b := C []
private lemma a1350 : Zero 0x1b7800019358e54f4029c388ec1208020b112a94bc9b := C []
private lemma a1351 : Zero 0xf13b80016cac7cb7a1b572a0e23b040f952df44219 := C []
private lemma a1352 : Zero 0x7f01b94e0359296f43ed454800123b38aa16ce34c798 := C []
private lemma a1353 : Zero 0x4d02d362175926ef43eb6541c47609000f952d44c419 := C [Z a1352]
private lemma a1354 : Zero 0x40f02c9ab2a29ea056ca8388241000160f952d754719 := C []
private lemma a1355 : Zero 0x4b570001a25966cf534d764aa0e20902001a8e34c497 := C []
private lemma a1356 : Zero 0x21378000d8acbf77a9f6a0f8003b38aa192df44198 := C []
private lemma a1357 : Zero 0x1c601b70501ad59656f534d41f000080938aa192d74c118 := C [Z a1355]
private lemma a1358 : Zero 0x6f03980901ae59654f534c9541c47609020007cd44bd99 := C [Z a1357,Z a1356]
private lemma a1359 : Zero 0x780c48132acd827ab76baa47c0038aa1a8df44498 := C []
private lemma a1360 : Zero 0x1502ba05019559aa4f56ea91f00008091d9c550d44bd1a := C [Z a1359]
private lemma a1361 : Zero 0x36c09c6fecab22fde86d523e1600010091d9c550b65439a := C [Z a1353,Z a1354]
private lemma a1362 : Zero 0x33209583a036cb2c89ea687c2c0001010091d9c550c953d1a := C [Z a1358]
private lemma a1363 : Zero 0x65600001c5590bef436a91f0b010091d9c550b24c19a := C []
private lemma a1364 : Zero 0x2a1019c0003bd59de2f58aae448f810091d9c552b64c49a := C []
private lemma a1365 : Zero 0x1b3028b0003be59de0f58aa9388ec1208020f912ae4bd9b := C [Z a1364]
private lemma a1366 : Zero 0x3bf0ec801c41658f4ef4023e160000808048ece2a84b31c := C [Z a1351,Z a1363,Z a1361,Z a1362,Z a1360]
private lemma a1367 : Zero 0xde078804077eb3bbdeb15123e160000808048ece2a953c1c := C [Z a1365]
private lemma a1368 : Zero 0x1cd1db309d43f5707aea5a891f0b0000404024e29b4b51c := C [Z a1347,Z a1345,Z a1346,Z a1348,Z a1349]
private lemma a1369 : Zero 0xaa9010d2d1487ae4642a4080938a7172d444118 := C []
private lemma a1370 : Zero 0x2ce01cf22345a1dcf58eb94e1c41208020b152c84c099 := C [Z a1369]
private lemma a1371 : Zero 0x1be02e022355a1daf58ea9190b00808049c538b94bd1a := C [Z a1370]
private lemma a1372 : Zero 0x58019409585a566f5d2c85b2a4e209042b972e34cc17 := C []
private lemma a1373 : Zero 0x1002a90b595a564f5d2b9570f8100938aa56cc84c898 := C [Z a1372]
private lemma a1374 : Zero 0x45018b0c125a9eef66cc81f010100938aa572cb4c218 := C []
private lemma a1375 : Zero 0x1201871c015a8e0f634c8570f80808049c572c94c218 := C []
private lemma a1376 : Zero 0x303be315b5a560f5d2ae4d8f86408049c552b64c49a := C [Z a1373]
private lemma a1377 : Zero 0x3980c704872d67f7b47642c87c0938aa572d444598 := C []
private lemma a1378 : Zero 0x436e080c5b00cf6ccc85b0f8000938ae592ee4c896 := C []
private lemma a1379 : Zero 0x65019f22245b1eaf6e93b72b2410005b38e0b644d511 := C []
private lemma a1380 : Zero 0x3f02821e0a5aeecf6a0c95c9c412001f2d990d44c817 := C [Z a1378]
private lemma a1381 : Zero 0x4a057c5042b6259edb992b9388241000162d990e354b17 := C [Z a1379]
private lemma a1382 : Zero 0xf01ab480f5b482f734d45caa4e209002d990e34cb17 := C []
private lemma a1383 : Zero 0x2e0f24037018b5dd1ed4172a9388241000160f96cc854719 := C [Z a1380,Z a1381,Z a1382]
private lemma a1384 : Zero 0x1700db81a6adc287c0d7738ce20064b7dcb0344b13 := C []
private lemma a1385 : Zero 0xf901618337adc067c0d6a320e2001f2e592df44517 := C [Z a1384]
private lemma a1386 : Zero 0x31c09180c03a8b6e85f0359071048200800160f972c954099 := C [Z a1385]
private lemma a1387 : Zero 0x7e0b760c0568b6d05f0355271048200800160c87cb953c9b := C [Z a1386]
private lemma a1388 : Zero 0x3606f75c5c5a55ef5d2a9388241004190f936ae4bd9b := C [Z a1376,Z a1375,Z a1374]
private lemma a1389 : Zero 0x5681120037a9eb5cc5ed41527104820002c190f936b65431b := C [Z a1383]
private lemma a1390 : Zero 0x2e81f99133ad0bb7ac74d8c8580404024e29c4331c := C [Z a1371]
private lemma a1391 : Zero 0x411b8202ed685a174f58e71048200800160c87c9b4b29d := C [Z a1390,Z a1388,Z a1377,Z a1389,Z a1387]
private lemma a1392 : Zero 0x20065280ca0c2b2177499388ec1004160c87c884339d := C [Z a1315,Z a1311,Z a1312,Z a1310,Z a1316]
private lemma a1393 : Zero 0x844180e5812ae1373b11f0c858000202012684291e := C [Z a1304,Z a1305,Z a1306]
private lemma a1394 : Zero 0x138069c0007d56f3fbe2b0f8642c0202076883ab1e := C []
private lemma a1395 : Zero 0x1a128103ae0d47c8a7e324580804839df7644198 := C []
private lemma a1396 : Zero 0x101b101a2025c1a4f910c9388b0000804838d0ef4ba9a := C [Z a1395]
private lemma a1397 : Zero 0x41e12035c0acf8e8c938900580004038d0df4bd9a := C []
private lemma a1398 : Zero 0x2019c06205c568fa72ee549a01c090200080fc4bc99 := C []
private lemma a1399 : Zero 0x7f02b92001af5c44afa7271200000809071a152ee4ba1a := C [Z a1398]
private lemma a1400 : Zero 0x5c03d22b035c35efa5ca934038120400100e2d44b99b := C [Z a1399]
private lemma a1401 : Zero 0xc05ae037408b8155f1d0d00e04820080016100e2c95399b := C [Z a1397,Z a1396]
private lemma a1402 : Zero 0x4018002305bfaaf8e4a934024100416100e2be4bc9b := C []
private lemma a1403 : Zero 0x60c0345eb7dd5f161526807024100016100e2b65401b := C []
private lemma a1404 : Zero 0x100c58000c6ae4667da738900580404024d0be4331c := C []
private lemma a1405 : Zero 0x811d8052c60b7dd1f160e24016000080804838d0a95391c := C [Z a1403,Z a1402,Z a1401,Z a1400]
private lemma a1406 : Zero 0x780b8902ee015bee6f8ac68070241004000b080714af9d := C [Z a1405,Z a1404]
private lemma a1407 : Zero 0x30771e195cd5cfc532967100580002022074e4c516 := C []
private lemma a1408 : Zero 0x2902953c025cc2efc1703388200800161019d294c097 := C [Z a1407]
private lemma a1409 : Zero 0x1480c5a083ae74e7e475c9c40800201d952d443b99 := C []
private lemma a1410 : Zero 0xca00d28b8b2e88c7e8b54900000438a6d9cee43d18 := C []
private lemma a1411 : Zero 0x604bb01a51d5cb82fbc6a93b100580002020e2b94bb1a := C [Z a1408,Z a1409]
private lemma a1412 : Zero 0x1a018c03065cff8fd1076200b00004041c536c94bb1a := C []
private lemma a1413 : Zero 0x18607c801c3275caeefbbe9b38820080016100eca94ba9b := C [Z a1411,Z a1412,Z a1410]
private lemma a1414 : Zero 0x2300de0393ae9ea7ea8549c4760802100ecae4399b := C []
private lemma a1415 : Zero 0x14047980e4942e5767ddf3b100580002020e29b4311c := C [Z a1413]
private lemma a1416 : Zero 0xcb00c49307aeb327eb3388ec1208020b080834309d := C []
private lemma a1417 : Zero 0x785de80ea14ae5757ddf388ec1004000b0807642e9d := C [Z a1415,Z a1414]
private lemma a1418 : Zero 0x15064101c4812df727c56200b00004040241c684271e := C [Z a1406]
private lemma a1419 : Zero 0xc180d01c012ed737f205e9c412041911952d443b99 := C []
private lemma a1420 : Zero 0x2e0196026f5dc4efeb0a935118580404024e2c84bd1a := C []
private lemma a1421 : Zero 0x560187032e5dd7afeb46a230c8580404024e2c94ba1a := C []
private lemma a1422 : Zero 0x3804d86a3f5da14fde67104820082c19118d4a94b99b := C [Z a1419,Z a1420,Z a1421]
private lemma a1423 : Zero 0x3cbb019c2ef627f5d38824102c19118d4b64371b := C []
private lemma a1424 : Zero 0x41b55b539767dbf79918642c02020125a3a71e := C [Z a1422,Z a1423]
private lemma a1425 : Zero 0x69dcc68897617bf6c918642c000201c4b3a69e := C []
private lemma a1426 : Zero 0x1d4069c000a717878bfbf1c476081612cd4893b31b := C []
private lemma a1427 : Zero 0x58aea000774bc14dfdf8b43b040b0645f3281d := C []
private lemma a1428 : Zero 0x11a5004d78fd3fbf1c4be08160c8d0833b31b := C []
private lemma a1429 : Zero 0x280a55b45978fbbfbf0c8580004038765f3a69e := C [Z a1428]
private lemma a1430 : Zero 0xd316408d281aae1273b11d8241004000b0643e4279f := C [Z a1393,Z a1392,Z a1368,Z a1350,Z a1366,Z a1367,Z a1391,Z a1394]
private lemma a1431 : Zero 0x118cea02c18d2df5a7c561d83812080200058404259f := C [Z a1418,Z a1417,Z a1416]
private lemma a1432 : Zero 0x2016f5b40ef17828bfbf0ec1c08000b0644b3a61f := C [Z a1427,Z a1426,Z a1429]
private lemma a1433 : Zero 0x280d50881af31b8003258f85e08000b080a94321d := C []
private lemma a1434 : Zero 0xc0906c26ca1fb1aca8460e04810062431aa3 := C [Z a1230]
private lemma a1435 : Zero 0xb406324066641d570739d888c1c0904010002c39da3 := C [Z a1430,Z a1431,Z a1425,Z a1424,Z a1432,Z a1433]
private lemma a1436 : Zero 0x1019115015e93500ac711f0b048040d900eec94be9b := C []
private lemma a1437 : Zero 0x4501a804095eb4300e28938924082c1f160eea94c41a := C []
private lemma a1438 : Zero 0x255206205ee1300f6a92e8f85804191c502d04c499 := C []
private lemma a1439 : Zero 0xe300c48286af77380813886c082c1f174eea84391a := C []
private lemma a1440 : Zero 0x700f68604af68580753b9747c2c020c8e2814399b := C [Z a1438]
private lemma a1441 : Zero 0x300abc115d7aa9c0389246428020b07c583ad1e := C [Z a1437]
private lemma a1442 : Zero 0x1600a349c197a22c0250f858240206c50403a99f := C [Z a1436]
private lemma a1443 : Zero 0x281302783cbd0b601283603020241c2431a24 := C [Z a1442,Z a1441,Z a1440,Z a1439]
private lemma a1444 : Zero 0x78076308aa80dd43f5b5950000604040241c2339a24 := C [Z a1434,Z a1300,Z a1289,Z a1290,Z a1288,Z a1287,Z a1286,Z a1299,Z a1435]
private lemma a1445 : Zero 0xd81fc00ad4453f2db47c0381a090400c001239aa5 := C [Z a1214,Z a1215,Z a1216,Z a1218,Z a1219]
private lemma a1446 : Zero 0x8c200cabe4ee022c5012040142e9b3211f := C []
private lemma a1447 : Zero 0x5a03f636ccbe4ea022c2e0504048503b31ea0 := C [Z a1446]
private lemma a1448 : Zero 0x14066c0c357d2ac0530a024080285c46323a421 := C []
private lemma a1449 : Zero 0x5388e06afbf380db568b41208028bd52c84351d := C []
private lemma a1450 : Zero 0x16814eb480afbd780ca190b412080285c5ea942d1f := C [Z a1449]
private lemma a1451 : Zero 0x406ac7c0d7d9640558c85a090405c5ea53aa1f := C []
private lemma a1452 : Zero 0xc80690200d7e8f40999c45a090405c9a9b3ad1d := C []
private lemma a1453 : Zero 0x1d00c20291aff228140389182e08048489a894329c := C []
private lemma a1454 : Zero 0x3c0fe0a1cbf79a04ec76120485c643d3231f := C []
private lemma a1455 : Zero 0xa80f44283d7ef2c09d8c82e0504024243b3a2a0 := C [Z a1454,Z a1453]
private lemma a1456 : Zero 0x220be2032406bebca02a4461702820122d31ca2 := C [Z a1451,Z a1450,Z a1452]
private lemma a1457 : Zero 0x2e1d16037e08be2fa02182e0504024241b31aa4 := C [Z a1447,Z a1448,Z a1456,Z a1455]
private lemma a1458 : Zero 0x1c13c24718049c0ef358e2030484948fa3b39c := C []
private lemma a1459 : Zero 0x120189024760419042f021f8701208019c5931e4c11b := C []
private lemma a1460 : Zero 0xa02b4220660405042ac9388bc0608048707f024bb9c := C [Z a1459]
private lemma a1461 : Zero 0x18003db52026031f03d23f0e0481208018bce2c94b51d := C [Z a1460]
private lemma a1462 : Zero 0x181420592b008a81de388bc06080484838a442d9e := C [Z a1458]
private lemma a1463 : Zero 0xa006a806640d7feec0a288c38090400c3c2d3a221 := C []
private lemma a1464 : Zero 0x2eae0000dcb04648299949c4581e0d8705b2b43e9c := C []
private lemma a1465 : Zero 0x2001f00a01ba608c705322d14070101b0f0b0e3294bc1d := C [Z a1464]
private lemma a1466 : Zero 0x6002f77d016083304b4711607836080e0a05aa94b99e := C [Z a1465]
private lemma a1467 : Zero 0xc43b8f0cb061882d9548b438080d87858d04351d := C []
private lemma a1468 : Zero 0x2e0140901b305ba82d73b8b03c1b040705aa94339e := C [Z a1467]
private lemma a1469 : Zero 0x70064018118389c17b8b03c1b0404838363a6a0 := C []
private lemma a1470 : Zero 0x4c59140260f930602c8520a03808018b552f64c11b := C []
private lemma a1471 : Zero 0x1d01b0080c610f306322d0d80c101c140c948c94b89c := C []
private lemma a1472 : Zero 0x181ca1d02b07c683011686c06080e0a064a442e9e := C [Z a1470,Z a1471]
private lemma a1473 : Zero 0x95504476145f06d0fa388a010030f101ed424c51b := C []
private lemma a1474 : Zero 0x63f142c6162506ecfb388a03808018b5ed3a4c41b := C []
private lemma a1475 : Zero 0x5057260461993079f3b7b1005a1e0182051474c49a := C []
private lemma a1476 : Zero 0x3601e2285e618b1079a280e020061e16901ed3b4bd1b := C [Z a1475]
private lemma a1477 : Zero 0x5e761906617c50768fc1407010030f0b5ed3a4c11b := C []
private lemma a1478 : Zero 0x101b9261a615e706e8f6200b406080e0a0e2fb4be9c := C [Z a1474]
private lemma a1479 : Zero 0x1203d25d01617590734f6200b43c030407050fc4bb9c := C [Z a1477,Z a1476]
private lemma a1480 : Zero 0x9bc958230dde84377e00c361e16901f52b43e1b := C []
private lemma a1481 : Zero 0x23d8a1230e7f84707e0a0061b0f101f52f43e1b := C []
private lemma a1482 : Zero 0x4b039701bc0261b3307f27114020061b0f0b480fa4b91d := C [Z a1480,Z a1481]
private lemma a1483 : Zero 0x206ec0191496145b06d0711407010030f0b480f64b91d := C [Z a1473,Z a1478,Z a1479]
private lemma a1484 : Zero 0x1701845c4b61e61096a711407010030d8b480fb4b91d := C []
private lemma a1485 : Zero 0x43da700b101285280e020061b0f0b480d042f1d := C []
private lemma a1486 : Zero 0x54722096212b0b1ec9408a010030f0b480fa4be1b := C []
private lemma a1487 : Zero 0x20cb503b10b6132906c0401687836030407050714b39e := C [Z a1483,Z a1482,Z a1484]
private lemma a1488 : Zero 0x100d53b01b10928576200b43c0304070508142e9e := C [Z a1486]
private lemma a1489 : Zero 0x1787dc02d3863099383601407010030d8785a4042b1f := C [Z a1487,Z a1485,Z a1488]
private lemma a1490 : Zero 0x480c91a02b117586071407024080186c3c3242921 := C []
private lemma a1491 : Zero 0x144f441a286d83d2417e8a038080186c3c2d3a421 := C [Z a1472,Z a1489]
private lemma a1492 : Zero 0x5e019504026241d0c767116820121c160c8b0a44ba9c := C []
private lemma a1493 : Zero 0xc6a1a076260d0cb0711f8b410090e0b0b0c84bb9c := C []
private lemma a1494 : Zero 0xf181de3482b120b863b190b038090406c5a3f42d1f := C [Z a1492,Z a1493]
private lemma a1495 : Zero 0x741611a41d8904c31d8b038090406c3c2d3a521 := C [Z a1494]
private lemma a1496 : Zero 0x1423100a543d7fe8c0a287806080484838233a0a2 := C [Z a1463,Z a1462,Z a1461]
private lemma a1497 : Zero 0x184019e0545629b10da0711608c101c140b480a54bb9c := C []
private lemma a1498 : Zero 0x18302ba2246629af0da040168a038080288c58714b51d := C [Z a1497]
private lemma a1499 : Zero 0x2381e31223b14d686d01608c0a080e0a05a4042c9e := C [Z a1498]
private lemma a1500 : Zero 0x10194710562eb30e9eba388c8581c140f593434c998 := C []
private lemma a1501 : Zero 0x77a5b0662dbb0de8ba388b0241c140f552c84c49a := C []
private lemma a1502 : Zero 0x2018800018a630d50fa2c8388b0241c140bc7ac94c19a := C []
private lemma a1503 : Zero 0x18b038d01dd0762db90de8a91e8a03812160c8e2ba4c11b := C [Z a1501,Z a1500]
private lemma a1504 : Zero 0x300650108d8ca7c3ea8f45e1c090b064773ae1d := C []
private lemma a1505 : Zero 0x3700cf0300c531a7e882a859c458080e101d76144398 := C []
private lemma a1506 : Zero 0x4b0940431b958834759003808028b0e31243919 := C []
private lemma a1507 : Zero 0x802980a018b634fb1054eb200bc3812040b0e30b4c119 := C [Z a1505]
private lemma a1508 : Zero 0x5e01800001de6395110d302681c4580504101f51e4c998 := C []
private lemma a1509 : Zero 0x6e028d0301df6394f10d2fa200bc1005161c5a1024c419 := C [Z a1508]
private lemma a1510 : Zero 0x2700cc81af31e4c88859bc09a02c040723d3b44a96 := C []
private lemma a1511 : Zero 0x2701ac060263e6311111e7e10038081634205384d017 := C []
private lemma a1512 : Zero 0x1e01aa082c6406911291e20070100516342053b4c817 := C []
private lemma a1513 : Zero 0x2c57062763fbb111d1e7e070100516342053a4cc17 := C []
private lemma a1514 : Zero 0x6905bb196063c95110b02680b00a080e101f91e4c698 := C [Z a1510,Z a1511,Z a1513,Z a1512]
private lemma a1515 : Zero 0x4b00034b2105889e81340580817901f92044498 := C []
private lemma a1516 : Zero 0xb01820444643bb114afc200bc3812040b1a10b4c319 := C []
private lemma a1517 : Zero 0x1810789390b63c2f10d8fc200bc3808028b1a1024c119 := C [Z a1514,Z a1515]
private lemma a1518 : Zero 0x21038903028e638f110d2d0388b00a08090bc80fa4bd9a := C [Z a1509]
private lemma a1519 : Zero 0x28e03fc3f018c634f91054711601410120e0bc80eb4b89a := C [Z a1507,Z a1506]
private lemma a1520 : Zero 0x5f08ed3f2163c0310d8d01601410120e0bc80fc4ba9a := C [Z a1517,Z a1516]
private lemma a1521 : Zero 0x3c00c18000fdb239388fc811c40a1c201dddd1e44398 := C []
private lemma a1522 : Zero 0xb20e80b22d888c1771dc802f0e0480afc43a19 := C []
private lemma a1523 : Zero 0x13300c113246c88fc771dc802f0e048e30b44019 := C []
private lemma a1524 : Zero 0xe100ce00016f3257e892781350382f201ddf90b44898 := C []
private lemma a1525 : Zero 0xd0240a981322d788c138814241c17900eeee4379a := C [Z a1522,Z a1521,Z a1523]
private lemma a1526 : Zero 0x17300cf098d324d889146a1c40a1217900eefa43c9a := C []
private lemma a1527 : Zero 0x310db01b201634f7101e40178702408028b0e2d04b81b := C [Z a1519,Z a1518,Z a1520]
private lemma a1528 : Zero 0x3383cfb301b22d688c13b9005e1c09014e2d44371b := C [Z a1525,Z a1526,Z a1524]
private lemma a1529 : Zero 0x19b01c2184464e771254ba52900501c091c592ee4c917 := C []
private lemma a1530 : Zero 0xa19a202cc11634610fb6711601410120e0bc80774b69c := C [Z a1527,Z a1528]
private lemma a1531 : Zero 0x1871be202e7126345f0fb640178a038120401458714b41d := C [Z a1530,Z a1529]
private lemma a1532 : Zero 0xc1b280795058b51437a0c858120e0a05e3d3ab9e := C [Z a1503,Z a1502,Z a1504]
private lemma a1533 : Zero 0x615f014399478c4a22a43812028d8d0d43b11b := C []
private lemma a1534 : Zero 0x2a01c10001eb6557f12d102388d858080e26d930b4c998 := C []
private lemma a1535 : Zero 0x2502a70501654bd12c6c94d8701005160d8e3024c119 := C [Z a1534]
private lemma a1536 : Zero 0x3e80d51b80b2c3d8972772a4e23602871370244198 := C []
private lemma a1537 : Zero 0xa01681d83b2c00896e4d87024051b1c552ee43b19 := C [Z a1536]
private lemma a1538 : Zero 0xea8249288432bff896e549c46c050907136d443a9a := C [Z a1537]
private lemma a1539 : Zero 0x11039209366540f12be711b0b00a080907136c94ba9a := C [Z a1535]
private lemma a1540 : Zero 0x1ae9f03509975244dfbb972711b01424fa3b798 := C []
private lemma a1541 : Zero 0x111e00006f1971544dfae4e22c0404838cf3b19a := C []
private lemma a1542 : Zero 0x1bd08b97602653e112929b0e0481005160d8e2a94ba1b := C [Z a1539,Z a1538]
private lemma a1543 : Zero 0x13600373298489494d8702408160d8e2a54371b := C []
private lemma a1544 : Zero 0x16500ce0001f33307489cc528ec38121b1c552ee43f19 := C []
private lemma a1545 : Zero 0x4c901810005ca65f211398711b0b010120e0ed4ac94be9a := C []
private lemma a1546 : Zero 0x1ac018e0002ba662411398711b0b00a080907076a94b79c := C []
private lemma a1547 : Zero 0x15d01c90002e632f8e89cc388d858080907076a54349c := C [Z a1545,Z a1544]
private lemma a1548 : Zero 0x1f007b01c39944544a10702408028b06c683a71d := C [Z a1533]
private lemma a1549 : Zero 0x6344b7006289d9438c4a10bc38120401458363a51f := C [Z a1548,Z a1543,Z a1542,Z a1541,Z a1540,Z a1547,Z a1546]
private lemma a1550 : Zero 0x1391e8026721316a186f4178a0381204014583242b1f := C [Z a1532,Z a1531]
private lemma a1551 : Zero 0x80c583223321689cc1608c0a0809070503242aa0 := C []
private lemma a1552 : Zero 0x103d8000cdb335b89dd7e0c85a1c140ed4b1a4409a := C []
private lemma a1553 : Zero 0x15e0201665c313aca51d8a01003168c8e2fa4be1b := C []
private lemma a1554 : Zero 0x786e1801669451436ea388c85a030407077294bf9a := C []
private lemma a1555 : Zero 0x3401ac081866ae11466f3388c85a030e0a1530b4c49a := C []
private lemma a1556 : Zero 0x28f004f0cdee6299252fa190b40608140ee174e55098 := C []
private lemma a1557 : Zero 0x4003443806cdaee2915523b14020062d191c5f52654a19 := C []
private lemma a1558 : Zero 0x2203ae0a40cdd762986163b14020062d191c5f52954c19 := C [Z a1556]
private lemma a1559 : Zero 0x3ea07b65408cda762905f471190b40608140ed530b5499a := C [Z a1557,Z a1558]
private lemma a1560 : Zero 0x19a5b0001f5670f114d6fa388c85a03040ed53154c39a := C []
private lemma a1561 : Zero 0x2a033a000364cecea2a3a52321680c101c140ee173b54a98 := C []
private lemma a1562 : Zero 0x8605a20a02cea6e2a2e163b140701003168c9f92954919 := C [Z a1561]
private lemma a1563 : Zero 0x203062002ce86229ed523b140701003168c9f92654719 := C []
private lemma a1564 : Zero 0x5b630308678b11525151d8701003168c9f9294c319 := C []
private lemma a1565 : Zero 0x5e09fa420ace6d229c5f8321680c101c140ed530b5469a := C [Z a1563,Z a1562]
private lemma a1566 : Zero 0x2b7f111067a0d152afc190b40a1c140ed531a4c39a := C []
private lemma a1567 : Zero 0x2d01b8032f678631524fc190b406080e0ed53154c09a := C [Z a1564]
private lemma a1568 : Zero 0x2019d38026680913c6a91d8a01005168c8e2e84be1b := C []
private lemma a1569 : Zero 0xf011b8c802ce5b229ad523b140701005018b464fc53e1b := C [Z a1565,Z a1567,Z a1566]
private lemma a1570 : Zero 0x20ba0540acda722905523b140200a03168c8e2fa5411b := C [Z a1559,Z a1560]
private lemma a1571 : Zero 0x502ad0e1966adf1466a9140700a03168c8e2f34bc1b := C [Z a1555]
private lemma a1572 : Zero 0xa9802a33dec8acf5a0ec501c028b4e2c84391b := C []
private lemma a1573 : Zero 0x7475073b67db115cae5140701005018b5aefc4bc19 := C []
private lemma a1574 : Zero 0x3e01dd076d67d4d15cad7388b406050407050e54b99a := C [Z a1573]
private lemma a1575 : Zero 0x75019c395c6808b16563b140701005018b4e2e54b61b := C []
private lemma a1576 : Zero 0x19502f1467867d3715cac8140701005018b4e2d74b91b := C [Z a1574]
private lemma a1577 : Zero 0x302dd0d3c6654d13ac71190b406080e0a076a54b89c := C [Z a1553,Z a1552]
private lemma a1578 : Zero 0xaa27d003d806cd00e278ce2321680c0a080e0a076a953b9c := C [Z a1568,Z a1554,Z a1571,Z a1570,Z a1569]
private lemma a1579 : Zero 0xb338212b41568b664d8701005018b464d04301b := C []
private lemma a1580 : Zero 0x31711242685b516f6d70e0200a03169dd91294bf19 := C []
private lemma a1581 : Zero 0x42019705086880517210b3b8b406080e0edcb294c498 := C []
private lemma a1582 : Zero 0x1002a80d536876f1720771680c0a080e0ed52e54b99a := C [Z a1581]
private lemma a1583 : Zero 0xeab18a80b46848c4175aa43805018b464f343819 := C []
private lemma a1584 : Zero 0x3301a60801a268b591872d0190b406050407152d74ba9a := C []
private lemma a1585 : Zero 0x5e01e3150a68cf71882321680c0a080e0ed52eb4b79a := C [Z a1583]
private lemma a1586 : Zero 0x104bc3a02685ab16f2a91d8701005018b4eec84b91b := C [Z a1580,Z a1582]
private lemma a1587 : Zero 0x1019a01810168a2317663b0e0200a03168c8eec94b61b := C []
private lemma a1588 : Zero 0x3400d60788341c38b6a3b8c85a030407076a54329c := C []
private lemma a1589 : Zero 0x3c0a9101dd68684df16f277190b406050407076a94b59c := C [Z a1586,Z a1587,Z a1584,Z a1585]
private lemma a1590 : Zero 0xb9a581347ba8c563b8b406050407076c842f9c := C []
private lemma a1591 : Zero 0x5c019a0d0b692e119f6b9140200a0316a2552fa4be19 := C []
private lemma a1592 : Zero 0x2d0196275c694151a10280e0200a0316a2553034ba19 := C []
private lemma a1593 : Zero 0x1300d29e80b486d8ca74d8a038080280c5aa842f1b := C []
private lemma a1594 : Zero 0x7403be61266922519c89b140701005018b512a94b81b := C [Z a1591,Z a1592]
private lemma a1595 : Zero 0x13d0234b4adb8d45448b406080e0a076a54329c := C []
private lemma a1596 : Zero 0x551cdc038e3d6654b13ac3b140701005018b464714b21d := C [Z a1577,Z a1578,Z a1572,Z a1576,Z a1575]
private lemma a1597 : Zero 0xf87588160aab41018b641d8701005018b4647742c1d := C [Z a1579,Z a1588,Z a1589,Z a1590]
private lemma a1598 : Zero 0x1983c000e78fb48328ca51d8a038080280c5a8942c1d := C [Z a1593,Z a1594,Z a1595]
private lemma a1599 : Zero 0xa80c480c281b4be28d74140701005018b4649b42c1d := C []
private lemma a1600 : Zero 0x32e0503b4cb68e111e8d806120e0c876714319c := C []
private lemma a1601 : Zero 0x200c90d23b4e808e335a07024051b10136fc43a19 := C []
private lemma a1602 : Zero 0x201aa1e446a0931d44fa200d8060504048e3034bb98 := C []
private lemma a1603 : Zero 0x174120c6a3611e1d025c8701005018d9f93a4c317 := C []
private lemma a1604 : Zero 0xc4e1c056a2c51de5025c87010031b101f9384c717 := C []
private lemma a1605 : Zero 0x14906026a59b1e55030e0481005018d9f93a4be17 := C []
private lemma a1606 : Zero 0x2201c826136a4db1e48fc200d806050404839034b898 := C [Z a1605]
private lemma a1607 : Zero 0x1302b84b016a26b1db2fc200d806050407173024bd98 := C [Z a1604,Z a1603]
private lemma a1608 : Zero 0x35d143d6a81d1f893a819c410031b40a17474d215 := C []
private lemma a1609 : Zero 0x4461f026aacd202143819c410031b10217474ce15 := C []
private lemma a1610 : Zero 0x180de1a0e354a98fdc85c088036041c6073d44996 := C []
private lemma a1611 : Zero 0x6301af31036aacb20210b200d806080e1c607434c696 := C [Z a1609]
private lemma a1612 : Zero 0x183a0d84356b29054811006c050e1c6072d44296 := C []
private lemma a1613 : Zero 0x604f401a1036a7fb1f41033887010031b102050b4c517 := C [Z a1608,Z a1610,Z a1611]
private lemma a1614 : Zero 0x1a9030b353ab8f9a819c40a031b102050943f17 := C []
private lemma a1615 : Zero 0x30882029d016a7551eff02200d8060504070e3034bc98 := C [Z a1614,Z a1613,Z a1612]
private lemma a1616 : Zero 0x202d94d1169f991cf6b9388481005018d880fa4ba19 := C [Z a1602]
private lemma a1617 : Zero 0x1208fb02a0026a7531efeb9388701005018d881024bb19 := C [Z a1615]
private lemma a1618 : Zero 0x204d801b5026a24b1d90b90e0481005018d880fc4b719 := C [Z a1607,Z a1606]
private lemma a1619 : Zero 0x8168a30234e528e314d9006c0509070e2b44379a := C [Z a1601]
private lemma a1620 : Zero 0x1911cf04d00169f471cee401b00c0a0809070e2b94b49a := C [Z a1616,Z a1618,Z a1617]
private lemma a1621 : Zero 0x200310c602d66b244ad523b0e020063620295f94354c17 := C []
private lemma a1622 : Zero 0x34018911416b5772344fc529006c120e0ed531a4c998 := C []
private lemma a1623 : Zero 0xa803faee04d66ae44adf8a5200d806080e0ed530254a98 := C [Z a1621]
private lemma a1624 : Zero 0x1f801a60501886b80b2379298129480360e0ece32d4d096 := C []
private lemma a1625 : Zero 0x18a0189054f6b6f5236f02529006c031d9c553094ca98 := C []
private lemma a1626 : Zero 0x6ca680ed651643dd52711d84810031b1014afa54719 := C []
private lemma a1627 : Zero 0xe4077014a0d6de646dd52711d87010031b1014b0254819 := C [Z a1625,Z a1624]
private lemma a1628 : Zero 0xda11b203e822d637643354a401b00c10120e0ece2a95419a := C [Z a1626,Z a1623,Z a1622,Z a1627]
private lemma a1629 : Zero 0x126b06466bc2923d4c9200d80a121d9c569474c698 := C []
private lemma a1630 : Zero 0x3f7f1b086bee3240b025a1c43836202a5af0b4d117 := C []
private lemma a1631 : Zero 0x2401f31d096bee1240ad7549006c050e1c569024c898 := C [Z a1630]
private lemma a1632 : Zero 0x3301c203116c0ed2444b4388ec24051b10152fa4c419 := C []
private lemma a1633 : Zero 0x11038e2c1f6bdd123ecb43887024051b10152d74c219 := C [Z a1631]
private lemma a1634 : Zero 0x1501f231026bb432382b4388ec3812028d880c94bf19 := C [Z a1629]
private lemma a1635 : Zero 0x34b78000ec3639d925c8133c801c1db25f91a44a96 := C []
private lemma a1636 : Zero 0x2fc01a5140f6c4a92490cf2000c10121d9c592fa4c198 := C []
private lemma a1637 : Zero 0x780c78112b61c592466790006120e1c592f343c98 := C []
private lemma a1638 : Zero 0x5b02a10002fc6c5f324b8cf2000c10120e0ed92fc4be98 := C [Z a1635]
private lemma a1639 : Zero 0x2c03040c6cd94a24a9a04fa6482006362035df90b55615 := C []
private lemma a1640 : Zero 0x94051a1a7cd94824a99ae401b00c0a08091c592fa54498 := C [Z a1639]
private lemma a1641 : Zero 0x1a5f2b536c84524b8d7200d80605091c592dd4c098 := C []
private lemma a1642 : Zero 0x65781f1a6c903250ed7200d80a08091c592e84c198 := C []
private lemma a1643 : Zero 0x5405e2372c6c27f244ac9388ec38120400c80cf4bc19 := C [Z a1637,Z a1636,Z a1638]
private lemma a1644 : Zero 0x3901b5050f6ccef25a4cf3887024080190152d74bf19 := C []
private lemma a1645 : Zero 0x21570031c5ad84fa489480360181410120e0ece2c953b9a := C [Z a1643,Z a1641,Z a1642,Z a1640]
private lemma a1646 : Zero 0x3c2750052c08d767e4704e23b0e0481005018d880a953b1b := C [Z a1634,Z a1633,Z a1632,Z a1645,Z a1644]
private lemma a1647 : Zero 0x409c301f4126b1b9219a711d8702408018d880a54b81b := C [Z a1628]
private lemma a1648 : Zero 0xd00c4842c34db38e29200d8060504048386842a9c := C []
private lemma a1649 : Zero 0x16329309a61a69c791c62401b00c0a080907076714b19c := C [Z a1619,Z a1620,Z a1647,Z a1646]
private lemma a1650 : Zero 0xcc00cf80015bb68a092e04d9f06c0809070e2a843998 := C []
private lemma a1651 : Zero 0xe04068c001291b3d9c9701146c080907064683ab9c := C []
private lemma a1652 : Zero 0x18807d06021a65ac7088ec641c0900c6c3d3a91d := C [Z a1600]
private lemma a1653 : Zero 0x1040f90001295b3d949700ec641c090206c453aa1d := C [Z a1651,Z a1650]
private lemma a1654 : Zero 0x17a0c016d5bf263902230f4501c01901f9294c717 := C []
private lemma a1655 : Zero 0x2018c32076d43d25d0a9230f4501201900e2fa4c119 := C []
private lemma a1656 : Zero 0x101d8ac01369d592e0230f4501c0900c80714321b := C [Z a1655,Z a1654]
private lemma a1657 : Zero 0x100136c063c15b4e949700ec06120e0a0643d3a89e := C [Z a1656]
private lemma a1658 : Zero 0x31d4f04e78534cb38e111907024080280c5e364281f := C [Z a1652,Z a1648,Z a1649,Z a1653]
private lemma a1659 : Zero 0x4f2301ab8558a4ac3520a0381204014462c3a421 := C [Z a1499,Z a1550,Z a1549,Z a1551]
private lemma a1660 : Zero 0x64f15026d9112706a91d8b03809040b49ac84bc1b := C []
private lemma a1661 : Zero 0x3c01e637036d90f27064d190b410090e0b076a94b89c := C [Z a1660]
private lemma a1662 : Zero 0x1c06bf646734598a4a435208c06050404838283a0a2 := C [Z a1659,Z a1596,Z a1597,Z a1598,Z a1599,Z a1658,Z a1657]
private lemma a1663 : Zero 0x5ca70c2b7c417fe840a287024090400c361e3a023 := C [Z a1496,Z a1466,Z a1468,Z a1469,Z a1491,Z a1490,Z a1495]
private lemma a1664 : Zero 0x4c06c8096db76649f29245e1e0900c50893ab1d := C []
private lemma a1665 : Zero 0x5ba84033703f93f14d9c40612120fceea94399a := C []
private lemma a1666 : Zero 0x1500a0050e5b7f6c9f68fc4812018a076713ab1d := C [Z a1665]
private lemma a1667 : Zero 0x3700cb0281b713e9401649dcd01e0900cbafc43c17 := C []
private lemma a1668 : Zero 0xf280122b71fd94063407824032e9c552eb43b17 := C []
private lemma a1669 : Zero 0x1300ec82a3371fc9406549c4ba0309078d0d043a98 := C [Z a1668]
private lemma a1670 : Zero 0x1007f81494dc3de50047628018483c493229e := C [Z a1667,Z a1669]
private lemma a1671 : Zero 0x700aa428e1b73fc9f08bc481e0900c50323a71f := C [Z a1664]
private lemma a1672 : Zero 0x72ea08c0db8264f74502301878482d321a0 := C []
private lemma a1673 : Zero 0xa11f05472db9fa4f84500309078482f320a0 := C [Z a1671,Z a1666,Z a1670]
private lemma a1674 : Zero 0x1000d5828137462941a7e1005e240f024590243a1b := C []
private lemma a1675 : Zero 0x65751f036eb67287ae55d1c43c091617553024ca17 := C []
private lemma a1676 : Zero 0x2a02943b036ea9f2842ba3887824091617552c84c319 := C [Z a1675]
private lemma a1677 : Zero 0x2d03be0196056ea9b284271178782409160c8baa94bc1b := C [Z a1676]
private lemma a1678 : Zero 0x700aec3495b9fdca0a0b012120f0905e403a89e := C [Z a1674]
private lemma a1679 : Zero 0x3afe0a2addc8e52dc481e09024583b3221f := C []
private lemma a1680 : Zero 0x500302060cdcce2503c582304878482d322a0 := C []
private lemma a1681 : Zero 0x3c032a6a10ddf6e52f8481e0480c5a3b3201f := C []
private lemma a1682 : Zero 0x1a007146835bc40ca799007603048487e493a89c := C []
private lemma a1683 : Zero 0x76f00766f6b12af71d2e80c12120f101934e4c396 := C []
private lemma a1684 : Zero 0x3680d10e81b7a179526649c4800901918bb1b43c17 := C []
private lemma a1685 : Zero 0x30292386d6f5732a86c9389003c120480cbb1d4bf17 := C [Z a1683]
private lemma a1686 : Zero 0x29b20ca5b7963950d649c4801e09024bb0e43c17 := C []
private lemma a1687 : Zero 0x105d601a94d6f2c32a1a7120078240901918baa94ba19 := C [Z a1686,Z a1684,Z a1685]
private lemma a1688 : Zero 0xe15c664032adb7524f74481e0900c462832021 := C [Z a1672,Z a1673]
private lemma a1689 : Zero 0x3211de035a0edccde503c481e09024462c32121 := C [Z a1680,Z a1678,Z a1677,Z a1679]
private lemma a1690 : Zero 0x3e7405036fb712be668140481000160fce2e54ba19 := C []
private lemma a1691 : Zero 0xc3b08280b7e6995f8388fc6400090a0d0d44369a := C []
private lemma a1692 : Zero 0xdb48300b7f5095fd3b8fc580004048d0c84339a := C []
private lemma a1693 : Zero 0x101418300c137ecf95fd340481000160c87e774301b := C [Z a1692]
private lemma a1694 : Zero 0x2a80d08409b80089611340a02408000b07e894301b := C []
private lemma a1695 : Zero 0x18202c80a346fb0f2be668140481000160c87e714b61b := C [Z a1690,Z a1691]
private lemma a1696 : Zero 0xe00d0840138168963a449c47612000fceed443a19 := C []
private lemma a1697 : Zero 0x2b01b44301705b12cc605fd87e1014e4d848002c190fe536dccc15 := C []
private lemma a1698 : Zero 0x35205b0f098e0a36598da09b388481000160c87f2954717 := C [Z a1697]
private lemma a1699 : Zero 0xda077a032602e09925921523f190b00008091c536d054498 := C [Z a1698]
private lemma a1700 : Zero 0x2e0190191c70a932df4c809020002c1f9dd72fc4c017 := C []
private lemma a1701 : Zero 0x220195310c70bf72e267109020002c190fd72eb4bc17 := C []
private lemma a1702 : Zero 0x80d71485b86a79744772e4ee3f1900024fc43d96 := C []
private lemma a1703 : Zero 0xb260a83384df96e35c9dc7e2c04048e2c043b98 := C []
private lemma a1704 : Zero 0x30186040370fa72eeac81f8b00008091c536d04be98 := C []
private lemma a1705 : Zero 0x1805dd019007709bd2dc67109020002c190fceeb94ba19 := C [Z a1703,Z a1700,Z a1701,Z a1702]
private lemma a1706 : Zero 0x3ad04053848496db4d9c42408190fceeae43b19 := C []
private lemma a1707 : Zero 0x140942032604e098e5921367109020002c190fceea954319 := C [Z a1699]
private lemma a1708 : Zero 0x3d56000193711632efc9b388481000160c87ed04bb19 := C []
private lemma a1709 : Zero 0x15d3f9400b89dc979ea71dc642c090ed935a44696 := C []
private lemma a1710 : Zero 0x1e0189023b712132efca93b8b010121d9c53ac84c498 := C []
private lemma a1711 : Zero 0x2b401cf461e713252f0077190b010121d9c53ac94c198 := C [Z a1709]
private lemma a1712 : Zero 0x1880d00285b8b8a97c64e9c47612040b0eec843b19 := C []
private lemma a1713 : Zero 0x19603f7483c712112efc9d388ec2408160c8eea94c119 := C [Z a1710,Z a1711]
private lemma a1714 : Zero 0x580c58000cb38aff97c6388ec2408160c8eebf43819 := C []
private lemma a1715 : Zero 0x5c1309dc674cbe8d5d487109020002c3baa5cb8a5dd15 := C []
private lemma a1716 : Zero 0x352050a031244e32965f3dcaa93b8b00008091c5495754d96 := C [Z a1715]
private lemma a1717 : Zero 0xa806048831c792cc40d5e953b549dc580004322ad8a5ec90 := C []
private lemma a1718 : Zero 0xa4031e0003c2e402e632eacc81d820587754cee955c56211 := C []
private lemma a1719 : Zero 0xa40720a004e3c2a61ee953b549dc5800040ed915655692 := C [Z a1717,Z a1718]
private lemma a1720 : Zero 0x203360ce4e397261ce04c8520ec1000161ddf92955215 := C []
private lemma a1721 : Zero 0x3c0722031246e32925f3d48711d8481000161dd52e554717 := C [Z a1716]
private lemma a1722 : Zero 0x28c3202e471a6436af4a9d9dc642c00022ad8955f90 := C []
private lemma a1723 : Zero 0xa0c20602e493664feb94a3b8c858081db26ad7d56190 := C []
private lemma a1724 : Zero 0x403749e02e464a63c2acc90400058323bcee955755a11 := C [Z a1722]
private lemma a1725 : Zero 0xb6074eac04e464663c2953b3b8c85800040ed935655392 := C [Z a1724,Z a1723]
private lemma a1726 : Zero 0x16097ab80ce45d663b204c9520ec1000160c8ef3b54e15 := C [Z a1725]
private lemma a1727 : Zero 0x1e82d0314728a3329d63521c47608160c9d7844d213 := C []
private lemma a1728 : Zero 0x33e037606b2e5032653a52eb190b000081d9c5496355094 := C [Z a1727]
private lemma a1729 : Zero 0x14030e3204e563a6556943b04000583254bae874e55513 := C []
private lemma a1730 : Zero 0x56056006b4e502e653a04a4388ec1000160c9d72954e15 := C [Z a1728]
private lemma a1731 : Zero 0x8e05023c08e5632655548711d820002c192a5d74354d15 := C [Z a1729]
private lemma a1732 : Zero 0x6e0b284ab8e5026653948711d8481000160c952eb54517 := C [Z a1730,Z a1731]
private lemma a1733 : Zero 0x2e701c1050572f25330f00521c47600191dd53024cb15 := C []
private lemma a1734 : Zero 0x2a60389072d72e17330aa4388ec2400191dd52ee4c417 := C [Z a1733]
private lemma a1735 : Zero 0xf211be053a48e328e5f3d52771600010121d9c548c854698 := C [Z a1721,Z a1720,Z a1719]
private lemma a1736 : Zero 0x920b76c0f2e440a63b0ee321600010121d9c548c954398 := C [Z a1726]
private lemma a1737 : Zero 0x160d184e92e4ef6653152321600010121d9c548d054498 := C [Z a1732]
private lemma a1738 : Zero 0x29f03d2190b72d9332e6a93b8c800121d9c548d44c398 := C [Z a1734]
private lemma a1739 : Zero 0x2a9002bb9b4c99d49db5190001dbae054a44d92 := C []
private lemma a1740 : Zero 0x100de0180b9ae599d1813ad483b00321a93b44a13 := C [Z a1739]
private lemma a1741 : Zero 0x580ce908939a3b99ae6a000243b38a91a0e543f96 := C []
private lemma a1742 : Zero 0x900c00501399bb99a46a320001238a91a0d744296 := C []
private lemma a1743 : Zero 0xb01920e397388b3400e5682902408000b1aefc4c515 := C []
private lemma a1744 : Zero 0x33780404739eb3420d0521c476120400058e54bf17 := C []
private lemma a1745 : Zero 0x33826eae01b99ba99a468290e23b0900190d443f17 := C [Z a1742,Z a1741,Z a1740]
private lemma a1746 : Zero 0x880d4070639d949a14641dc00121d9c548d443d98 := C []
private lemma a1747 : Zero 0x301a11c0173c993444a4388ec2408000b064d04bb19 := C []
private lemma a1748 : Zero 0x100c30000c439932998c521c47612040b0eec043b19 := C []
private lemma a1749 : Zero 0x3d031ee077e34e316e5f3548711d8481000160c8eea954319 := C [Z a1735,Z a1736,Z a1737,Z a1738]
private lemma a1750 : Zero 0x10994019602733713318a4388ec2408000b0eec84bd19 := C [Z a1745,Z a1743,Z a1744,Z a1746]
private lemma a1751 : Zero 0x305d021573f113482ae1f8c810121d9c552d04c398 := C []
private lemma a1752 : Zero 0x6e0184052c73fd33486c03b8fc5808090ece2c94c298 := C []
private lemma a1753 : Zero 0x292702257432334b55772b242408160fdf9734d213 := C []
private lemma a1754 : Zero 0x94036a0a7ae85e66969f8d01f8b0000809325cb5754f94 := C [Z a1753]
private lemma a1755 : Zero 0x6203180494e88ba697df8d01f8b010121db25cb5c55494 := C []
private lemma a1756 : Zero 0x901bc0001c57468f34cd43680b0103b64b96654e4d692 := C []
private lemma a1757 : Zero 0x2702970201e47465134cd02680b0103b38b25cb324d094 := C [Z a1756]
private lemma a1758 : Zero 0x101805201748cb34d0eb649c42400160fd90f34c715 := C []
private lemma a1759 : Zero 0x101910c147418f3490d0640fc00121d9c592d44c696 := C []
private lemma a1760 : Zero 0x1c0bc22004e85de6961a03f1600010121d9c592e554696 := C [Z a1754,Z a1755,Z a1757]
private lemma a1761 : Zero 0x4803eee604e919269a1903f1600010121d9c592eb54696 := C [Z a1758]
private lemma a1762 : Zero 0x1042081374c8735d343648ec003f3bb2277544d411 := C []
private lemma a1763 : Zero 0x201db01811574c8335d3027732476001f9dd913b4d013 := C [Z a1762]
private lemma a1764 : Zero 0x3302f301950874bc535c6c83b8fc00121d9c592ee4c596 := C [Z a1763]
private lemma a1765 : Zero 0x3003d301990274b0b35bec9388ec24001f9dd90d44c517 := C [Z a1764]
private lemma a1766 : Zero 0x58983a60e9d626de1927109020002c1f9dd90d754817 := C []
private lemma a1767 : Zero 0xb01a3290a750a3377aeb6a0fc00121d9c5cb294c994 := C []
private lemma a1768 : Zero 0x680d8829a3aa3f9c33a73207e121daa6016a44d92 := C []
private lemma a1769 : Zero 0x34572921753d138154e640fc243b54bae015c4d792 := C []
private lemma a1770 : Zero 0x4019f191f756253874eb549c476001fb21dd434cf13 := C []
private lemma a1771 : Zero 0x60029f3301755f93870ee640fc003b38aa5d7024cd94 := C [Z a1770]
private lemma a1772 : Zero 0x5705977f067531b37d8eb549c47612000fd90ee4c715 := C [Z a1769,Z a1768,Z a1771]
private lemma a1773 : Zero 0x702c52f147508f377ad41f800243b38aa5a0e54c696 := C [Z a1767]
private lemma a1774 : Zero 0x147a280374f9b372ad4640fc001238aa5a0d74c996 := C []
private lemma a1775 : Zero 0x506a00189077531937d8d4640fc00121d9c552eb4c696 := C [Z a1772]
private lemma a1776 : Zero 0x6c030e200ceb41271eda0a9388481000160fd90d754917 := C []
private lemma a1777 : Zero 0x60ab801e60474f99372ad0549c47612000fd90d44c617 := C [Z a1774,Z a1773,Z a1775]
private lemma a1778 : Zero 0x201ab103575c15391ae5549c424001f9ddaeee4c915 := C []
private lemma a1779 : Zero 0xa1d0c059a2ce8316692190771f8b00008090ece2c954498 := C [Z a1759,Z a1760,Z a1761,Z a1765,Z a1766]
private lemma a1780 : Zero 0x70197803f00ae9f2e6e55903f1600010121d9c552d054598 := C [Z a1777,Z a1776]
private lemma a1781 : Zero 0x3b80dd0480c43b00b9cf1a73247e32090ee016a44a92 := C []
private lemma a1782 : Zero 0x19b7a03027632d3a04ee648fc64001d9c5d7564cc92 := C []
private lemma a1783 : Zero 0x7002af0b307621939f4eb388ec00321fb25dd434cc13 := C [Z a1782]
private lemma a1784 : Zero 0x6c02df512375ee33952c91f8c800121d9c5d7004c494 := C [Z a1781]
private lemma a1785 : Zero 0x2306da5e2475ee13952eb388ec2400190fd92ee4c415 := C [Z a1784,Z a1783]
private lemma a1786 : Zero 0x255d022e75e25394ed4648fc6400091c5a0d74c696 := C []
private lemma a1787 : Zero 0xe4038e1c0310ecdf6749952711d8481000160c87ed054219 := C []
private lemma a1788 : Zero 0x2d01f80201ad73de13482a9388ec2408190fceeae4c219 := C [Z a1751]
private lemma a1789 : Zero 0x31011dcfe62ebc3e729ce23b09020002c190fceec954119 := C [Z a1786,Z a1785]
private lemma a1790 : Zero 0x102c4291e701c12c32771f8b00008090ece2894b99a := C [Z a1696]
private lemma a1791 : Zero 0x3d0de302bc01704492c84771f8c8580004048e29b4b99a := C [Z a1707,Z a1706,Z a1705,Z a1704,Z a1708]
private lemma a1792 : Zero 0xe055ae0bec02e7bbe68f8ee3f190b00008090ece2a95409a := C [Z a1788,Z a1752,Z a1779,Z a1780,Z a1778,Z a1789,Z a1787]
private lemma a1793 : Zero 0x1259504f301718b52f9677190b00008090ece2a44b99a := C [Z a1749,Z a1748,Z a1750,Z a1747]
private lemma a1794 : Zero 0xcfbe049e3b4e79d3c3f0fc642c000a0e29b4379a := C []
private lemma a1795 : Zero 0x12aa003cbb5899d453f0c85800140ece2a44379a := C []
private lemma a1796 : Zero 0x23700393b6c99d605426ce2280900148d443d17 := C []
private lemma a1797 : Zero 0x9e0308062aee00275fa5289160001012141c6074a54d94 := C []
private lemma a1798 : Zero 0xaae000038aedd4275f972a4448b00008141c5530254c96 := C []
private lemma a1799 : Zero 0x1c601a30002e9771c53b0cfc5222400284daa5dd024cf94 := C []
private lemma a1800 : Zero 0x7a05b60c1aedcee75ed52711404810001622548b954617 := C [Z a1798,Z a1797]
private lemma a1801 : Zero 0xee0b344c02edcea75814889160001012141c536a954598 := C [Z a1800,Z a1799]
private lemma a1802 : Zero 0x932803bbb9d49d86522241012141c536ae43d98 := C []
private lemma a1803 : Zero 0xc034a820eeeafe76a686a914020002c1faa2074e55213 := C []
private lemma a1804 : Zero 0x9405b8d610eeafa76a606a81f8b00008141c5534354d94 := C [Z a1803]
private lemma a1805 : Zero 0xc00948034806ee9e6764972a81f8b00008141c5530254a96 := C [Z a1804]
private lemma a1806 : Zero 0x247e0601779fb3c70a94d9c45012000fd50d44c417 := C []
private lemma a1807 : Zero 0x1a556200177c233c90ee64a247e00090a172fc4c794 := C []
private lemma a1808 : Zero 0x4868043f77d9b3cd0ee64a247e00090a0e3034c694 := C []
private lemma a1809 : Zero 0x10191024677e6f3cd8d45c8a024001fa2592fc4c715 := C []
private lemma a1810 : Zero 0x3c807ce7a0aef836792152891f8b00008090a0e2b954398 := C [Z a1807,Z a1808,Z a1809]
private lemma a1811 : Zero 0x6a06df01c202774933b0c9b388a02408000b07ea84ba19 := C [Z a1805,Z a1806]
private lemma a1812 : Zero 0x207e12601d376cd13ac09b388a02408000b112a44bc19 := C [Z a1796,Z a1801,Z a1802]
private lemma a1813 : Zero 0xe9b30183bb6029d5d4d9c45012040b1129d43a19 := C []
private lemma a1814 : Zero 0x1e00d00000ee3bffc9e854e9c476280902058a843819 := C []
private lemma a1815 : Zero 0x5e01a10001ff783bf3d52ee540002428522a5aefc4ca94 := C []
private lemma a1816 : Zero 0x50403641210f04aa7a8148711d8a02408000b150c954417 := C []
private lemma a1817 : Zero 0xe091a44b4f03627a81502c0002024281d9c548a954398 := C [Z a1816,Z a1815]
private lemma a1818 : Zero 0x1dd13fa02c00176c033a8a891f8b00008090a0e29b4b99a := C [Z a1813,Z a1812,Z a1811,Z a1810]
private lemma a1819 : Zero 0x1d00c78193bc3b59f1a642e4e228092a57ed444615 := C []
private lemma a1820 : Zero 0x48f018a1236788913e3abf190b01012141c572c94c296 := C []
private lemma a1821 : Zero 0x48b0382150188786a93e34b9388a02408160c952bf4c217 := C [Z a1819,Z a1820]
private lemma a1822 : Zero 0x1c301ab0002ee78ae73e5ec857290e2280902172c94c915 := C []
private lemma a1823 : Zero 0x801bb083b78ec73e6f0372b254828003ba053b4d50f := C []
private lemma a1824 : Zero 0x3d01a1082178d813e5efc72b2572a41404801004cc11 := C []
private lemma a1825 : Zero 0x1809363c6cf1aae7cbd5232160001012141c548b954398 := C [Z a1824,Z a1823]
private lemma a1826 : Zero 0x106e31e02f378add3e5e9b190b00008090a0e2a44b99a := C [Z a1822,Z a1825]
private lemma a1827 : Zero 0xb0b944f018c786a13e3471140481000160c87e9b4b71b := C [Z a1821,Z a1826]
private lemma a1828 : Zero 0x367de0e9b29701ab2c32711d8481000160c87e774b71b := C [Z a1790,Z a1791,Z a1713,Z a1714,Z a1712,Z a1793,Z a1792]
private lemma a1829 : Zero 0x18c1ad003d50276c013a8a711d8a02408000b07e894b71b := C [Z a1818,Z a1814,Z a1817]
private lemma a1830 : Zero 0xedaf01a5bc9bc9f744d9dc002c190fcfca943b19 := C []
private lemma a1831 : Zero 0x6f8076c0c06ade4ae4fba1f87e3216000ee9b3b19a := C [Z a1830]
private lemma a1832 : Zero 0x6ad941c21e47bcfb69f87e2c000ecee893b19a := C []
private lemma a1833 : Zero 0xf080c3000173bcbbe9f82541dc2408000b148b943717 := C []
private lemma a1834 : Zero 0x201a80001aa798f73f04a93b84810001622548b94c017 := C []
private lemma a1835 : Zero 0x1c029e0601d5798a13f04a4448b00008091dd36a94bf98 := C [Z a1834]
private lemma a1836 : Zero 0x27b1b0179b433f14a93b8481000160fd50b94be17 := C []
private lemma a1837 : Zero 0x30069810bde57acfbda6cee12040b1129d3b419 := C []
private lemma a1838 : Zero 0x18501b51201a879cc73f609b3b8481000160fd12a94bd19 := C []
private lemma a1839 : Zero 0x80d59f80bcf9c9fc2521dc76120400058a843419 := C []
private lemma a1840 : Zero 0xc10453a580bcaf49f77448fc580004048ee9b4339a := C [Z a1837,Z a1833,Z a1835,Z a1836,Z a1838]
private lemma a1841 : Zero 0xc80e28000ef3d084a0124e9dc2408160c936a943b19 := C []
private lemma a1842 : Zero 0x80ff42825e47b4fb69dc7600160c87e7e3af1b := C [Z a1832,Z a1831]
private lemma a1843 : Zero 0x601c42b80f03d082a0123b8481000160c87e9b4311b := C [Z a1841]
private lemma a1844 : Zero 0x3089538140053c8f59f6d1f8c8580004048767742e9c := C [Z a1842,Z a1840,Z a1839,Z a1843]
private lemma a1845 : Zero 0xa0190a112d42a701a92c323f190b00008090a076714b49c := C [Z a1828,Z a1794,Z a1795,Z a1829,Z a1827]
private lemma a1846 : Zero 0x150367131ab7d8695f31f8c8580004048506842d9c := C [Z a1695,Z a1693,Z a1694]
private lemma a1847 : Zero 0x18b289aa3d2d5a082438a0240816100e2ed43919 := C []
private lemma a1848 : Zero 0x616841057a6d94166ae3890010120f0a0d0c94c098 := C []
private lemma a1849 : Zero 0xc0184120d7a9ef4208fc773248000141a1f7024ce94 := C []
private lemma a1850 : Zero 0x4302a124017a93741f8ee649c48000090a0d0fb4c596 := C [Z a1849]
private lemma a1851 : Zero 0x3207d67e46f50de83e0d0280f048100016100e2c953f19 := C [Z a1850]
private lemma a1852 : Zero 0x100b92034402f4daa8254e2401600010120f0a0d0a953e9a := C [Z a1848,Z a1851]
private lemma a1853 : Zero 0x10185062d7ae1b42a4680f048100016100eec94b919 := C []
private lemma a1854 : Zero 0x601f637037ad49427a77200b0000809078d0a94b89a := C [Z a1853]
private lemma a1855 : Zero 0x201739e833d635a137340782408000b0807742f1b := C [Z a1854]
private lemma a1856 : Zero 0x3501a505477b16743d53b649f8760016100ef684cd15 := C []
private lemma a1857 : Zero 0x48018105267b06343cafc3b8b0001e1d9f9933a4c896 := C []
private lemma a1858 : Zero 0x1901980180087b3854448eb5490058000f0ecfd4e4c696 := C []
private lemma a1859 : Zero 0xc029901a1017b31b44127e388ec3c001610152eb4c217 := C [Z a1858]
private lemma a1860 : Zero 0x103bc5b017afa1432877200b0001e1d9c4fcc94c098 := C [Z a1857,Z a1856]
private lemma a1861 : Zero 0x2401830001a77b76745ca9b200b00008091c50ed04bd98 := C []
private lemma a1862 : Zero 0x601820001887ba2f4608c9439c4240816101a13f4c915 := C []
private lemma a1863 : Zero 0x264a042af7c1e8daefb3a75b24761204000598755811 := C []
private lemma a1864 : Zero 0x48036c030428f7a8a8c58580004048768764bae757d55192 := C [Z a1863]
private lemma a1865 : Zero 0x2b3c00677bc9f462d3b16048768764bae757a4d892 := C []
private lemma a1866 : Zero 0x18840470f7e4a8ec2762c00020768764bae758155992 := C []
private lemma a1867 : Zero 0x323d813b3e080a3fcbe53458121db26bd7d4558e := C []
private lemma a1868 : Zero 0x1b702aa077a7c0f947f94d16000243b64bae775e4d092 := C [Z a1867]
private lemma a1869 : Zero 0x3b6079c03d402f79368c49f82c00020243b43b25d73a54d94 := C [Z a1865,Z a1864,Z a1866]
private lemma a1870 : Zero 0x33c0dec03e20af79268c49d6c9438ec2408000b080fc54815 := C [Z a1869,Z a1868]
private lemma a1871 : Zero 0x601ab0e027bb3b4608d020020243b38a1d92e94c796 := C []
private lemma a1872 : Zero 0x4050238e8f72728ba1a04016000101238a1d92d754896 := C [Z a1862]
private lemma a1873 : Zero 0x2201a9312f7c5ef480d02773250e3b00100ef3b4cf13 := C []
private lemma a1874 : Zero 0x2f6b00019a7c519480d02773250e3b001ddf93a4d313 := C []
private lemma a1875 : Zero 0x38703ba39037c4b54806ee64a1c761200100eefc4c715 := C [Z a1874,Z a1873]
private lemma a1876 : Zero 0x1f604da39127c4974806c9439c4761200100eed44c417 := C [Z a1875]
private lemma a1877 : Zero 0x2417600536eaf726e8ba19287388ec2408000b080d054517 := C [Z a1872,Z a1871,Z a1870]
private lemma a1878 : Zero 0x7d5903297cae54879296bb410e7100352053a4d713 := C []
private lemma a1879 : Zero 0x5028803607ca774878d76821ce200202a5a9024cf15 := C [Z a1878]
private lemma a1880 : Zero 0x145614147cd3148b70075a1ce23b0010153814d113 := C []
private lemma a1881 : Zero 0x1a47a03037cf6f491d0275a1ce200202a5dd574d313 := C []
private lemma a1882 : Zero 0xa70007a7d0b7492302759c47600202a5dd5e4d113 := C []
private lemma a1883 : Zero 0x36500687cea5491d0275a1ce23b0010153544cf13 := C []
private lemma a1884 : Zero 0x1a201d035307cc9148b2a920000243b38a1dd7004c694 := C [Z a1880]
private lemma a1885 : Zero 0x387f0001b77d23f492d3a813ad0e3b00352533b4d811 := C []
private lemma a1886 : Zero 0x6501980001fd7d405493b296a100003b43bae053b4d292 := C []
private lemma a1887 : Zero 0x4803c60701e57d1e3492d0275a1c760020351f9294d113 := C [Z a1885,Z a1886]
private lemma a1888 : Zero 0x1e705a857017cc8f487eeb439c476120010152ee4c615 := C [Z a1884,Z a1883,Z a1881,Z a1882]
private lemma a1889 : Zero 0x17b1f027d6054970a920000243b38a1da0ee4c596 := C []
private lemma a1890 : Zero 0x1b10cef01b9018c7ca1f4878d0439c476120010152d44c517 := C [Z a1879,Z a1888,Z a1887,Z a1889]
private lemma a1891 : Zero 0x61d3c0372031af943a90f152401600010121d9c50ed054498 := C [Z a1890]
private lemma a1892 : Zero 0x31a21e805a8ecf726a8ba0ee401600010121d9c50ec954398 := C [Z a1877,Z a1876]
private lemma a1893 : Zero 0x94416809261cf71328b950e711d848100016100eea954319 := C [Z a1892,Z a1891]
private lemma a1894 : Zero 0xe029e207f7b65d458a8738848100016100ee9b4bc19 := C [Z a1861]
private lemma a1895 : Zero 0x2a019f1c017d9e749f4b95490010120f1c55cd04c596 := C []
private lemma a1896 : Zero 0x1b86311017dccd4a34eb6490010120f1c5376c4ca94 := C []
private lemma a1897 : Zero 0x1a01951b01947dddb4a56d05726c3c120410192fc4c815 := C []
private lemma a1898 : Zero 0x1501a936037df334a8c9b388782408201dd52cb4c417 := C []
private lemma a1899 : Zero 0x303942c627dc0b4a34ae4d9c43c1204100eec94c417 := C [Z a1896,Z a1897]
private lemma a1900 : Zero 0xa682c1f7e1314b34d46490000120f1c5a1034c694 := C []
private lemma a1901 : Zero 0x1da01b003397e3d94bbefc68078240820325d3034cb13 := C []
private lemma a1902 : Zero 0x4301920001d57e5434bc4c920020241e38ae5a0ff4c794 := C []
private lemma a1903 : Zero 0x1d502a707387e2f54bb6e96490010120f2e5a0fc4c994 := C [Z a1901]
private lemma a1904 : Zero 0x1403625c50fcd3a9789f6b938820002c20325d70255113 := C []
private lemma a1905 : Zero 0x3a018c0001c67ea4b4d4f639d2e43c0816326776a4d90f := C []
private lemma a1906 : Zero 0x203120470fd6ce9a9e770275b245800042e6756855d90 := C []
private lemma a1907 : Zero 0x20710b402fd2d2993e74b90f020002c64bae053b55511 := C [Z a1905,Z a1906]
private lemma a1908 : Zero 0x1c035200036efdda29ad1d6c9200b000080f2e6775655190 := C []
private lemma a1909 : Zero 0x297018607357ed054d5b4375b245800042e677494d190 := C []
private lemma a1910 : Zero 0xe07300e6efda029ab604eb64900580004079733b54f92 := C [Z a1909,Z a1908]
private lemma a1911 : Zero 0x4d3570005aa7f3094dad70648b010129d592d57d4df8c := C []
private lemma a1912 : Zero 0x3cc2f0003fb7f4674dad7cb24e8240816326d17d4e00b := C []
private lemma a1913 : Zero 0x2b301dd0004907f43d4dad689db245808094eac97c4dd8c := C [Z a1912]
private lemma a1914 : Zero 0x49101d60005e77f28f4dad6ab24e824081632677704dd0d := C [Z a1911]
private lemma a1915 : Zero 0xaa0b2a000bd4fe5129b5a76eb648b000080907a756455290 := C [Z a1914,Z a1913]
private lemma a1916 : Zero 0x6a0dac0604fe28e9b4e06eb648b0000809079f93a54e92 := C [Z a1915]
private lemma a1917 : Zero 0x5c0fc44402fe07a9ad1f81e09020002c20325d70354913 := C [Z a1916]
private lemma a1918 : Zero 0x3a03761450ff01a9b59d6c9200b000080f1c5730254b94 := C []
private lemma a1919 : Zero 0x501f50034404fd17a98d1d6c9200b000080907972fc54794 := C [Z a1907,Z a1910,Z a1917]
private lemma a1920 : Zero 0x183d0c097fbc34e2d649d409f6c91602277734e08e := C []
private lemma a1921 : Zero 0x3a038c3004ff5d29c3276d00400058c97dc0a756455e0f := C [Z a1920]
private lemma a1922 : Zero 0x4603123c02ff95a9c9206fc68020002c64bee755655c0f := C []
private lemma a1923 : Zero 0x5403402054ffcae9d1206d004000584064bee77565580f := C []
private lemma a1924 : Zero 0x9407de8402ff4729c0a06fc68020002c64bee053a55a11 := C [Z a1921,Z a1922]
private lemma a1925 : Zero 0x40d9c031806ff36e9b81a0b93884810001610192fb54a15 := C [Z a1924,Z a1923]
private lemma a1926 : Zero 0x3204af0d017e22b4baad05c9c43c120410192e94c715 := C [Z a1903,Z a1902]
private lemma a1927 : Zero 0x2e270603fc64fcd12978972710f04810001610192eb54515 := C [Z a1904,Z a1919,Z a1918]
private lemma a1928 : Zero 0x15b2909802c14fa7037d9c400403bb25dd434d311 := C []
private lemma a1929 : Zero 0x9470050802334fa7037d9c4007764bba053a4d711 := C []
private lemma a1930 : Zero 0x17a0277801194f72fb5c9c42400201dd93004ca13 := C []
private lemma a1931 : Zero 0x1201b001e40d806eb50673b80324ee40000483d644cc90 := C []
private lemma a1932 : Zero 0xe01990001a7805b75067037e07824003bb26013a4ce11 := C []
private lemma a1933 : Zero 0x1c001a70f5780437504900649dc80000f2e5f9024cd92 := C []
private lemma a1934 : Zero 0x3b680001a380995523d3a81324ee000f3f207544d690 := C []
private lemma a1935 : Zero 0x1840182161380ba5528d3b81324ee400007a07544d290 := C []
private lemma a1936 : Zero 0x206400018480ca952b93b813b992772007a075c4db90 := C []
private lemma a1937 : Zero 0x2e018a0a0e80d9552b9037e07800403bb25dd434d011 := C []
private lemma a1938 : Zero 0xe02d83a0480ae55245030f000807764bba053b4d011 := C [Z a1935,Z a1936]
private lemma a1939 : Zero 0x1f05fb480285808d1523cfc5c87800403bb25dd024cd13 := C [Z a1934,Z a1938,Z a1937]
private lemma a1940 : Zero 0x7b6003dc07d6a97e81c00e21e20326052844e11 := C []
private lemma a1941 : Zero 0x5903a66e06800e74f6cee649dc8000091c572fb4c994 := C [Z a1930,Z a1929,Z a1928]
private lemma a1942 : Zero 0x10ae802c259804335048ee649dc80000907972fc4c694 := C [Z a1933,Z a1932,Z a1931,Z a1939]
private lemma a1943 : Zero 0x110a603f902800674f48b9388782400201dd92ee4c415 := C [Z a1941,Z a1942,Z a1940]
private lemma a1944 : Zero 0x1460023d813dd5388710f048004054bae01644ca11 := C []
private lemma a1945 : Zero 0x19a019b0f128157f53cd4375aa480000f1c5dd644d190 := C []
private lemma a1946 : Zero 0x38e01a4050d8194553f96377078004054bae9d644d70f := C []
private lemma a1947 : Zero 0x3e7f0702817e553eb4e813ad52400007a07544d490 := C []
private lemma a1948 : Zero 0x1c101890002ca81b1554034e813ad524000079dd644d490 := C []
private lemma a1949 : Zero 0x1ad04b60c03817e353eb0377078004054bae054e4d211 := C [Z a1947,Z a1946,Z a1948]
private lemma a1950 : Zero 0x1ba003bc0b7da9f581bb8e20054bae054944e11 := C []
private lemma a1951 : Zero 0x7701fd170b8150153bd03771c43c00202a5d7434cf11 := C [Z a1945]
private lemma a1952 : Zero 0x102910a4d812a15378b9388782400202a5d7004c613 := C [Z a1944]
private lemma a1953 : Zero 0x4a08a93b01814c3538cee5c9c43c00202a5d7024cc13 := C [Z a1951,Z a1950,Z a1949]
private lemma a1954 : Zero 0x4d6c0001b9811c95378ee5c8782400202a5d6fc4c813 := C []
private lemma a1955 : Zero 0x252040381f475439037db50240054badf93a4d411 := C []
private lemma a1956 : Zero 0x574061a81de95428fc75aa480005cb51f7024d392 := C []
private lemma a1957 : Zero 0x501be100182095544d037db50e200203ae05294d511 := C []
private lemma a1958 : Zero 0x717d0001ee8229b54ab3b94c09d6000f40e75404db8e := C []
private lemma a1959 : Zero 0x1ad02a00301f08229754ab29813ac001e6a3f2073a4d790 := C [Z a1958]
private lemma a1960 : Zero 0x1a01930001ad824d754b129813ac80000f352073b4d390 := C []
private lemma a1961 : Zero 0x2a304a6411c81de55428eb54900001238ae5a8fb4ca94 := C [Z a1956,Z a1955,Z a1957]
private lemma a1962 : Zero 0x370cb85d268113f536eeb5490000120f1c572ee4c594 := C [Z a1954,Z a1952,Z a1953]
private lemma a1963 : Zero 0x75414098272b550cfc773415240002e5f7024d392 := C []
private lemma a1964 : Zero 0x201cd2602826c35500fb5c848004054b41dcfc4cd13 := C [Z a1963]
private lemma a1965 : Zero 0x1018b066e8291d558d00682a480000f2e5f9024ce92 := C []
private lemma a1966 : Zero 0x7002ac4603826c15500ee682a48000091c572fb4ca94 := C [Z a1964]
private lemma a1967 : Zero 0x804c47c038264954dcb9388782400202a5a0ee4c515 := C [Z a1966,Z a1965]
private lemma a1968 : Zero 0x48019a063282aeb5600d05490010120f1c572e94c696 := C []
private lemma a1969 : Zero 0x52618e117604fc15695f172710f048100016100eec954317 := C [Z a1900,Z a1926,Z a1927,Z a1925,Z a1943]
private lemma a1970 : Zero 0x3d018b0a1582c85560cfb7590000124db25dcfc4cd92 := C []
private lemma a1971 : Zero 0x5001a40001f482e71562f3a80325361e003ae77564d80d := C []
private lemma a1972 : Zero 0x307880182287d99949f4a93b90010120f1c536ae4c398 := C [Z a1895,Z a1899,Z a1898]
private lemma a1973 : Zero 0x1c07da224d058c6ac18ee401600010120f1c536c954298 := C [Z a1970,Z a1971]
private lemma a1974 : Zero 0xaadb8193a52fb32e93e936710f048100016100eea954219 := C [Z a1972,Z a1969,Z a1962,Z a1961,Z a1959,Z a1960,Z a1967,Z a1968,Z a1973]
private lemma a1975 : Zero 0xc0037b815c823d7b6a18c3b90058000f0ece27e4369a := C [Z a1860,Z a1859]
private lemma a1976 : Zero 0x610181e6149d057af6b4318711d8782408000b080774b61b := C [Z a1975,Z a1894,Z a1893,Z a1974]
private lemma a1977 : Zero 0x1600c68200c5418ffabae200b0000809078767742d9c := C []
private lemma a1978 : Zero 0x30549814500c43d2a1a082200b0000809078506842c9c := C [Z a1847,Z a1852,Z a1855]
private lemma a1979 : Zero 0xc480d54d8ac79b37d8595f31d8a02408000b0643f42c1d := C [Z a1846,Z a1845,Z a1844]
private lemma a1980 : Zero 0x1b80d102a8b7ce295ee190b00008090785e3642a9e := C []
private lemma a1981 : Zero 0x14c06788811be214ae60b0460004078502d3a4a0 := C []
private lemma a1982 : Zero 0x1442903836f95980ba520b400081b1c553414c598 := C []
private lemma a1983 : Zero 0x4e765e5506b6ab19574a4190b40003040d8e32954498 := C []
private lemma a1984 : Zero 0x1a2c14268362d5928ba520c800031b1c5532f4c498 := C []
private lemma a1985 : Zero 0x1a3018b2705839c55a76fc17820062d192918d294c517 := C []
private lemma a1986 : Zero 0x4035c705707c86b70694a91b02006006447a857d55813 := C []
private lemma a1987 : Zero 0x2058ccc4907a5eb6b276a91b0200600523223d4255215 := C [Z a1986]
private lemma a1988 : Zero 0x2cc2877082e2b952fb2964000062f1b4be958a56092 := C []
private lemma a1989 : Zero 0x102926d018412d5ca129642900003178d9f92f4c996 := C [Z a1988]
private lemma a1990 : Zero 0xaa07ac03a803079b2b5f1f8a91b020060016a91911e54a17 := C [Z a1987]
private lemma a1991 : Zero 0xa05ee05460b0824ab941f83617820060016a91912954717 := C [Z a1989]
private lemma a1992 : Zero 0x5500055840855ca0fc548bc100316a9191274c817 := C []
private lemma a1993 : Zero 0x4119809269907712b58990a4168000608178d952fc54498 := C [Z a1990,Z a1992,Z a1991]
private lemma a1994 : Zero 0x20354da0308e4abefe76360400c0032523263d4254f15 := C []
private lemma a1995 : Zero 0x2052603600308dc6be663cc9520c85a00018206d3b54896 := C [Z a1994]
private lemma a1996 : Zero 0x18600417844ef5f24fc1b0bc10031929193174c517 := C []
private lemma a1997 : Zero 0x3205c403a05d08d12be65f8360400c002d19291931e54717 := C [Z a1995]
private lemma a1998 : Zero 0x409ea03b249089aabe4992a4190b40003040bc6cfc54198 := C [Z a1996,Z a1997]
private lemma a1999 : Zero 0x1205bc03ea0306abeb0a152711b0200600168c948ba54219 := C [Z a1983,Z a1984,Z a1982]
private lemma a2000 : Zero 0x2d01ad1e098381b5a3aa9388d85e08018b548c04c019 := C []
private lemma a2001 : Zero 0x4d0289272d839755a76a9388bc1003168c948c64c019 := C [Z a1985]
private lemma a2002 : Zero 0x338040742538b088520c85a00178d8e2b44389a := C []
private lemma a2003 : Zero 0x829b011b80506abab0a14832168000608178d8e2a953e9a := C [Z a1999,Z a2000,Z a2001,Z a1993,Z a1998]
private lemma a2004 : Zero 0x10035ad85d09baec319523f190b40003040d8e2ba53f9a := C []
private lemma a2005 : Zero 0x2e0191220284cb56148a91f8c85a00178d8e2b44bf9a := C []
private lemma a2006 : Zero 0x17e060384f3b6264a91f8c85a03040bce2c64bd9a := C []
private lemma a2007 : Zero 0x56cc4a030a06ec4e1523f168000608178d8e2c853f9a := C []
private lemma a2008 : Zero 0x21019c4104833695764711b0bc1003000b47e894b51b := C []
private lemma a2009 : Zero 0xa16d108f4038355b5850711b0bc1003000b464a44b51b := C [Z a2003,Z a2002]
private lemma a2010 : Zero 0x520b0a038215097fac270e236178200600168c87ea953c1b := C [Z a2005,Z a2004,Z a2006,Z a2007]
private lemma a2011 : Zero 0x380da0700c28abb15d1f8b40003040bc6c8942c9c := C []
private lemma a2012 : Zero 0x1401a11002854a563b0c9388d8002d2021d751a4c817 := C []
private lemma a2013 : Zero 0x36004048560763d0c938820062d2021d75274c617 := C []
private lemma a2014 : Zero 0x2801bf3806856f1642cfc439005a03040bd930c4c496 := C []
private lemma a2015 : Zero 0x1207500310050a736c63952711b0200600169010eba54219 := C [Z a2012,Z a2013]
private lemma a2016 : Zero 0x1a6068e01d9388532f631c401680006080f0bc6c714b19c := C [Z a2015,Z a2014]
private lemma a2017 : Zero 0x2e0fe085ee03419b2abb21b0bc1003000b4643f42a1d := C [Z a2008,Z a2009,Z a2010,Z a2011]
private lemma a2018 : Zero 0x3180cf0390c2d83b26b3b9907608168c8e2a443b19 := C []
private lemma a2019 : Zero 0x28016205adc2cf0b267388fc642d040ecc8774389a := C [Z a2018]
private lemma a2020 : Zero 0x1817e120385e7b651c89388b40608341dd3ac94c396 := C []
private lemma a2021 : Zero 0x1980c60e01c2e81b2724e9dcd008018b4e2a843a17 := C []
private lemma a2022 : Zero 0x26206018618365dcb4521a0002d38a2552d04ca15 := C []
private lemma a2023 : Zero 0x101b25202860e56544a9449c45a00341dd48b44c896 := C [Z a2022]
private lemma a2024 : Zero 0x337c027785f8b6540a43b9a01003000b4e2a84bc17 := C []
private lemma a2025 : Zero 0x2501871801863b165f4b4541a0002d1f9c552d04c815 := C []
private lemma a2026 : Zero 0x1b029e2229862e965f0711f8b40003041a0eea84b998 := C [Z a2025]
private lemma a2027 : Zero 0x2903b0587885f89654089388b40003041a0eea44bb98 := C [Z a2024,Z a2023]
private lemma a2028 : Zero 0x18f09a001cb0685cfd64e4711f8c85a0001820d0774b69a := C [Z a2021,Z a2020,Z a2027,Z a2026]
private lemma a2029 : Zero 0x200f442c06821655d9338fc642d040a076643ad9c := C [Z a2019]
private lemma a2030 : Zero 0x4076900ed00d142ca9b267190b4000304078503b4289e := C [Z a2029,Z a2028]
private lemma a2031 : Zero 0x8610238868fb66ae711f8d85a00018208ca94b69a := C []
private lemma a2032 : Zero 0xa4807a8741219ffd9a08bc3c08018005a363a21f := C [Z a2031]
private lemma a2033 : Zero 0x280aebb4af9815be20cae60a03c1204000462c3a321 := C [Z a1981,Z a1980,Z a1979,Z a1978,Z a1976,Z a1977]
private lemma a2034 : Zero 0x34b40000e8c352ab35e441185808168fce28943a19 := C []
private lemma a2035 : Zero 0xc0aa8000eb43688b37c54a74e22d0491950d444196 := C []
private lemma a2036 : Zero 0x3e80f48f01c35f8b35e4e9c45a08048b08ca843798 := C [Z a2035]
private lemma a2037 : Zero 0x1401b2133986ec1672ea9521c45a080491950ae4c496 := C []
private lemma a2038 : Zero 0x297e0414870256754a9521c410091611950b14c496 := C []
private lemma a2039 : Zero 0x103c9710186ebb66f841010089230b01208000b4e2a4cb919 := C [Z a2037,Z a2038]
private lemma a2040 : Zero 0x81730f02435f7b35e449185809040b4e29d43719 := C [Z a2036]
private lemma a2041 : Zero 0xe5846c00e400ea43527b35e1f8c85a0004024584642b9c := C [Z a2034,Z a2040,Z a2039]
private lemma a2042 : Zero 0xc39da07de032cdb74e4f744603048483c2431da2 := C [Z a1688,Z a1689,Z a1681,Z a1682,Z a1687]
private lemma a2043 : Zero 0x10da810ca1d0c5a130c858240d8a05a3f3ac9e := C []
private lemma a2044 : Zero 0x4405160803650e662d0983c120480c362431d23 := C [Z a2043]
private lemma a2045 : Zero 0x5201920001e487917686aeb549c4922c16900d10b4cc94 := C []
private lemma a2046 : Zero 0x1e801850002ed87805686a71248b00a2d201a0eec94c296 := C []
private lemma a2047 : Zero 0x6303a01602ee87803686a77341005a0516124e2a94c217 := C [Z a2046,Z a2045]
private lemma a2048 : Zero 0xf29d40012fe1d985a1a8ec5805140b4805d3ac9a := C []
private lemma a2049 : Zero 0x1859c4d521ed85a258b04805140b464463aa9c := C []
private lemma a2050 : Zero 0x15017eca4131a1d94da1a8c85a2802890583b3aa1d := C [Z a2048,Z a2047,Z a2049]
private lemma a2051 : Zero 0x3e0fae6c330eab2d0a8480302848462831da2 := C [Z a2050]
private lemma a2052 : Zero 0x6c0e676503340661b6e8c9ee86c000304024241e39ca4 := C [Z a2042,Z a2033,Z a2017,Z a2016,Z a2030,Z a2032,Z a2041,Z a2044]
private lemma a2053 : Zero 0x30162fed9f70197c5e40430000605040241a1239926 := C [Z a1457,Z a1663,Z a1662,Z a1661,Z a2052,Z a2051]
private lemma a2054 : Zero 0x41e03a4065ba84d3f2cb47c034120802810060039727 := C [Z a1445,Z a1226,Z a1225,Z a1224,Z a1228,Z a1444,Z a1443,Z a2053]
private lemma a2055 : Zero 0xa61ac09d40e988f59940160904014080031427 := C [Z a1167,Z a1207,Z a1205,Z a1206]
private lemma a2056 : Zero 0x3c0f767c0a9ea4da2e8180904014060031427 := C [Z a1213,Z a1210,Z a1212]
private lemma a2057 : Pos 0x611dbc403673402820fd6cb01208028100600313e8 := M [Z a1163,Z a1165,Z a1164,Z a2055,Z a2056,Z a2054] []
private lemma a2058 : Pos 0x7088c8601b5fb060000400300602810060129069 := M [Z a2,Z a9,Z a989,Z a992] [P a990,P a991]
private lemma a2059 : Pos 0x10fee002ea8e020000000020401808020028e6b := M [Z a993,Z a995] [P a2058,P a2057]

theorem optimal47 :
    MathFleet.W114.Derives 43 47 1 268435456 {13,19,31,43,47} := by
  have h := a2059.proof
  change MathFleet.W114.Derives 43 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset at h
  have e : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide
  exact e ▸ h

theorem fuelSucc : ∀ {n b c D : ℕ} {X : Finset ℕ}, Derives n b c D X → Derives (n+1) b c D X := by
  intro n
  induction n with
  | zero => intro b c D X h; exact False.elim h
  | succ n ih =>
    intro b c D X h
    rcases h with t | ⟨z,H,e,f,r,B,edge⟩
    · exact Or.inl t
    · refine Or.inr ⟨z,H,e,f,r,B,?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hz hp hx
      exact ih (edge k j U hU hk hlo hz hp hx)

end MathFleet.W114.Branch47Upper

/- The finite witness for the 19 to 31 to 43 branch in TheBarLab's reduction #94062. -/

theorem MathFleet.W114.optimal43 : MathFleet.W114.Derives 44 43 2 16777216 {13,19,31,43} :=
  MathFleet.W114.SmallForest.finish43 MathFleet.W114.Branch47Upper.optimal47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply MathFleet.W114.target_iff_hasWitness.mpr
  apply MathFleet.W114.derives_hasWitness
  exact MathFleet.W114.Branch47Upper.fuelSucc (MathFleet.W114.Branch47Upper.fuelSucc MathFleet.W114.optimal43)
