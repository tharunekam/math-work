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

/-- Preserve the decoded cutoff and use a shorter horizon when the original
integer budget permits raising every price to its new floor. -/
def lowerHorizon (c D K : Nat) (p : Prices) : Prices :=
  let atDivisor := fun (divisor : Nat) =>
    let h := max 2 (p.horizon / divisor)
    let floor := (2*p.denominator+h-2)/(h-1)
    { p with horizon := h, rateNum := max floor p.rateNum,
      numerators := p.numerators.map (fun a => max floor a) }
  let first := atDivisor 32
  if budget c D K first then first else
    let second := atDivisor 8
    if budget c D K second then second else p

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

private def activeLower (childLevel b D : ℕ) (xs : List ℕ) : ℕ :=
  if childLevel = 0 then b else max b (D / (6 * xs.prod - D))

private def activeChildren (childLevel b D : ℕ) (xs : List ℕ) (z : ℕ) :=
  genChildren (activeLower childLevel b D xs) D xs z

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
      (hch : ∀ s ∈ activeChildren l b D xs z, Valid l s.1 s.2.1 s.2.2) :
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

private theorem successorTerminalIff {c D k j p : ℕ} {X U : Finset ℕ}
    (hj : j ≤ c) (sub : U ⊆ X) (fresh : p ∉ X \ U)
    (factor : 2^k * 3^j * (∏ f∈U, f) = p+1) :
    2 * (3^(c-j+1) * (∏ f∈insert p (X \ U), f)) ≤ D*2^k ↔
    (2 * (3^(c+1) * (∏ f∈X, f))) * p ≤ D*(p+1) := by
  let A := 3^j * (∏ f∈U, f)
  let B := 2 * (3^(c+1) * (∏ f∈X, f))
  let C := 2 * (3^(c-j+1) * (∏ f∈insert p (X \ U), f))
  have factor' : 2^k * A = p+1 := by
    simpa only [A, Nat.mul_assoc] using factor
  have pos : 0 < A := by
    by_contra! hz
    have zero : A = 0 := by omega
    rw [zero, Nat.mul_zero] at factor'
    omega
  have split₁ : 3^(c-j+1) * 3^j = (3:ℕ)^(c+1) := by
    rw [← pow_add]
    congr 1
    omega
  have split₂ : (∏ f∈X \ U, f) * (∏ f∈U, f) = ∏ f∈X, f :=
    Finset.prod_sdiff (f := fun f : ℕ => f) sub
  have child : C*A = B*p := by
    dsimp [A,B,C]
    rw [Finset.prod_insert fresh]
    calc
      _ = 2*p*(3^(c-j+1)*3^j)*((∏ f∈X \ U, f)*(∏ f∈U, f)) := by ring
      _ = _ := by rw [split₁,split₂]; ring
  have parent : (D*2^k)*A = D*(p+1) := by
    rw [Nat.mul_assoc, factor']
  change C ≤ D*2^k ↔ B*p ≤ D*(p+1)
  constructor
  · intro h
    have bound := Nat.mul_le_mul_right A h
    rwa [child,parent] at bound
  · intro h
    by_contra! smaller
    have bad := Nat.mul_lt_mul_of_pos_right smaller pos
    rw [parent,child] at bad
    omega

private theorem terminalThreshold {B D p : ℕ} (hD : D ≤ B) :
    B*p ≤ D*(p+1) ↔ (B-D)*p ≤ D := by
  have split : B*p = (B-D)*p+D*p := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [split, Nat.mul_add, Nat.mul_one]
  omega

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
      let lower := activeLower l b D xs
      let search := if lower < y then lower else b
      have search_lt : search < y := by dsimp only [search]; split <;> omega
      have hlo1 : search < 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := hy1 ▸ search_lt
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
      have hnodup : (y :: vs').Nodup := List.nodup_cons.mpr
        ⟨fun hy => (not_le_of_gt hlo) (hvb y hy).2, hnv⟩
      have seteq : (y :: vs').toFinset = insert y (xs.toFinset \ U) := by
        ext f
        simp [hset']
      refine ⟨rfl, y :: vs', hnodup, seteq, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨hq.one_lt, le_rfl⟩
        · obtain ⟨hgt', hle'⟩ := hvb f hf'
          exact ⟨hgt', hle'.trans hlo.le⟩
      · by_cases high : lower < y
        · have same : search = lower := if_pos high
          rw [same] at hmem
          have gap : ¬ z ≤ lower+1 := by omega
          apply hch (y, D * 2^k.val, y::vs')
          change (y, D * 2^k.val, y::vs') ∈ genChildren lower D xs z
          simpa only [genChildren, if_neg gap] using hmem
        · cases l with
          | zero =>
            have : ¬ b < y := by simpa [lower,activeLower] using high
            omega
          | succ l =>
            apply Valid.base
            have limit : y ≤ D / (6*xs.prod-D) := by
              have upto : y ≤ max b (D/(6*xs.prod-D)) := by
                simpa [lower,activeLower] using (Nat.le_of_not_gt high)
              exact (le_max_iff.mp upto).resolve_left (by omega)
            have test : (6*xs.prod-D)*y ≤ D := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < 6*xs.prod-D)).mp limit
              rwa [Nat.mul_comm y] at this
            have fresh : y ∉ xs.toFinset \ U := by
              intro hy
              exact (not_le_of_gt hlo) (hb y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)).2
            have factor : 2^k.val*(∏ f∈U, f) = y+1 := by
              have hy := hq.one_lt
              dsimp only [y] at hy ⊢
              omega
            have orig := (terminalThreshold (B:=6*xs.prod) (D:=D) (p:=y) (by omega)).2 test
            have test' : (2*(3^(0+1)*(∏ f∈xs.toFinset, f)))*y ≤ D*(y+1) := by
              simpa [hp,←Nat.mul_assoc] using orig
            have child := (successorTerminalIff (c:=0) (D:=D) (j:=0) (k:=k.val)
              le_rfl (Finset.mem_powerset.mp hU) fresh (by simpa using factor)).2 test'
            have pr : (∏ f∈insert y (xs.toFinset \ U), f) = (y::vs').prod := by
              rw [←seteq]
              have prodList (zs : List ℕ) (hn : zs.Nodup) :
                  (∏ f ∈ zs.toFinset, f) = zs.prod := by simp [List.prod_toFinset _ hn]
              exact prodList (y :: vs') hnodup
            simpa [pr,←Nat.mul_assoc] using child


/-- The conservative candidate enumeration used by the soundness theorem. -/
abbrev successorList := activeChildren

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
          (arrange ordered (successorList l b D xs r.cutoff)) next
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
        have pass : (checkChildren check (arrange ordered (successorList l b D xs r.cutoff)) next).1 = true := by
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
  let pack := fun (a : List ℕ) =>
    let shorter := MathFleet.W406.PositiveNat.lowerHorizon 0 D (3*xs.prod)
      ⟨z,H,MathFleet.W406.PositiveNat.exponentAt z,scale,0,a⟩
    (⟨shorter.cutoff,shorter.horizon,shorter.denominator,shorter.numerators⟩ : LocalPrices)
  if mode = 3 then
    (pack ((explicitPrices[next%64]?).getD []), next/64)
  else
    let a := recoverPrices xs z H scale (if mode = 0 then 0 else mode+1)
    (pack a,next)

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

private abbrev AcceptedAt (s : State) (cursor : ℕ) (cuts : List Accepted) : Prop :=
  (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true

private structure Checked (s : State) where
  cursor : ℕ
  cuts : List Accepted
  passed : PLift (AcceptedAt s cursor cuts)

private def packetCut (s : State) (cursor : ℕ) (cuts : List Accepted)
    (ok : PLift (AcceptedAt s cursor cuts) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : Checked s :=
  ⟨cursor,cuts,ok⟩

private abbrev cut (code : ℕ) := @packetCut (unpackState code)

private def A {s : State} (q : Checked s) : Accepted :=
  ⟨s,verifyPolicyChunk s q.cuts rowPolicy 0 q.cursor q.passed.down⟩

namespace Checks
noncomputable section
def p0 := cut 0x682070212a96e2 0x2a0000a41181d000074040080000a005026 []
def p1 := cut 0x120870806d14a3 0x200002b0000880402600009c13018 [A p0]
def p2 := cut 0x290620682132dae2 0x21040000040000100b4000000100201681a []
def p3 := cut 0x9043470806a5623 0xd0000500000400805002816026 [A p2]
def p4 := cut 0x32062070212a5ae2 0x1101d05c0001700003a0000e81d []
def p5 := cut 0x9240870806c98a3 0xd000000038040000100a00d026 [A p4]
def p6 := cut 0x3103868224253e4 0x9803807 [A p1,A p3,A p5]
def p7 := cut 0x240870c06e94a3 0x200502f00e01c0002f0000000400a00e05800007 []
def p8 := cut 0x63040d24b5464 0x60000401a0060000180b81406600819031 []
def p9 := cut 0x31820702249d5e4 0x1b03500005c0000300400003031 []
def p10 := cut 0x3024206035ac5ea1 0x800000003c0000e0100000680c21600005009 []
def p11 := cut 0x7243440c06b5923 0x440000001001c03005 [A p10]
def p12 := cut 0x38349074319b60 0x8000000602e0000300003001803017 []
def p13 := cut 0x1c1c0890742bdce0 0xb0060000000b006 []
def p14 := cut 0xe081c0890742c1ee0 0xb00600c0000401b02c000000080340580b00002c0180b817 []
def p15 := cut 0x1087240868e1071aa1 0x50000180b80002e0000b81900005c02805 [A p12,A p13,A p14]
def p16 := cut 0x3426207021ea9c60 0x3c0000f00003c07c0001e0000780e8000100700001a []
def p17 := cut 0x7821a3840326a5ba1 0x420800d0000340000d007 []
def p18 := cut 0x191306207021ea6060 0x2203a0000f8000000001202303e0000f8220000880e81d []
def p19 := cut 0x9831038682243d962 0x1c0001a000068038000340000c016 [A p16,A p17,A p18]
def p20 := cut 0x18c1038682241d764 0x180002c0180a80002a0500000502604806060080000400040c01001 [A p11,A p15,A p19]
def cut21 := cut 0x120434708180d2a5 0x20000c00300000c01001025 [A p6,A p7,A p8,A p9,A p20]
def p22 := cut 0x1106041153aa1aa1 0x5c1e0000780001e03e0000f401039 []
def p23 := cut 0xe950404b83223dce0 0xd81700005c1d0410000f82000007c130007c0b3f []
def p24 := cut 0x18910208a9d76aa39d 0x1142380801011800046000114000440100200000a []
def p25 := cut 0x8830208a9d0eee01f 0x12c248000941200004908a1200000801010c21842 [A p24]
def p26 := cut 0x39d2a0808322a1f60 0x14228000861300b841 [A p25]
def p27 := cut 0x190e2419550ea19f 0x2681700005c1e00000e0f00280000e0f00283e []
def p28 := cut 0xe950404b83121dc62 0x3f0020000001702e1041f03e0000f81e83f0000141e8020000fc00001 [A p27]
def cut34 := cut 0x9065c0822a757a3 0x3c00a0000106c001f8000720001c838 [A p22,A p23,A p26,A p28]
def p30 := cut 0x392a08083129da62 0x3801000004000000360ec1a8170740001d0050040001c837 []
def p31 := cut 0x9060410d2ae5723 0x20e4000070220f0000020000041b837 [A p30]
def p32 := cut 0x9065c0882b11823 0x8380000f4010000020dc000020020dc1b837 []
def p33 := cut 0x14110620aa70e6631f 0x808c0002303b00e0000380009a0d400005 []
def p34 := cut 0x4832e041082a9d9a3 0x10720e40003a0820f40100100000800a390000e41c037 [A p33]
def p35 := cut 0xa881a080970625664 0x720e000000200008008010720001c037 [A p31,A p32,A cut34,A p34]
def p36 := cut 0x1518080970675664 0x64004188390000e400038 []
def p37 := cut 0x91c0809706754e4 0x1c0380000041c0000000041c8391d9b837 []
def p38 := cut 0x197020868e10253a5 0x1000000001c03706e0001b8000a614c800372000000003906e0dca98cc001b953 [A p37]
def cut47 := cut 0x6081c341012e0d266 0x1c0000720e01b8000000dc1b8000000e41b83706e4008003700000029052 [A p35,A p36,A p38]
def p40 := cut 0x7182010158a1664 0x140003a00a1441e8320000141e801 []
def p41 := cut 0x2c2e04108181d3a5 0x1e0500000c80088c0000831 [A p40]
def p42 := cut 0x18201012eb0ee6 0x781401c8000640c41c8010640c41c838 [A p41]
def p43 := cut 0x2a206822425264 0x260060000000c0060020dc1b837 []
def p44 := cut 0x546022475264 0x98018000540001301f90000c0fc00837 []
def p45 := cut 0x24086881855125 0x190010620dc000320000041b837 [A p43,A p44]
def p46 := cut 0x2470224750e4 0x507e0000080002c0181f83e07e09400025 []
def p47 := cut 0x1220702249d2e4 0x104a000080000aa0180280000200012837 []
def p48 := cut 0x182070d0448e66 0x4a0000083706e0000082506e0dc0002506e0000083104a0dc00052 [A p45,A p46,A p47,A cut21]
def cut49 := cut 0x17020868e1030e27 0x2980009e000298520000dc2985215a7100000000a784e [A p42,A p48,A cut47]
def p50 := cut 0x1203a30729960 0x8014000328070000200000a00019432015 []
def p51 := cut 0xe8d00106bd862 0x680000500006818c0380000e0003110c000a861 [A p50]
def p52 := cut 0x38050230ebd9a1 0x4062 []
def p53 := cut 0x1c02210230ec1ba1 0x8000400003605c00063000024310000c618831017 []
def p54 := cut 0x7468040d0271762 0x60000188310170000000b80002e04430005 [A p52,A p53]
def p55 := cut 0x30234420461d623 0x130c20003000000e01400012 [A p51,A p54]
def cut56 := cut 0x8040d02e0ce6 0x1d83502e0000b80006a0081b8000000dc29058 [A p55]
def p57 := cut 0xe1e1e588065d262db 0x40000d60200401c000000040000100700e017 []
def p58 := cut 0x3cb1002083040669bdf 0x3614c00b512da40006900400001068 [A p57]
def p59 := cut 0x79620043034ab9d5d 0x70001c0368000de1bc0006e0000200406e00001c3706d []
def p60 := cut 0x3c51620041040651e9f 0xd40e8208000001cc038000e40003516a00400001067 []
def p61 := cut 0xc2060404816143db20 0x170d41c4010000d400833067 [A p58,A p59,A p60]
def p62 := cut 0x3830c048161495c20 0x5000000350000001d03786f00001c378000dc1bc350020cc00034066 []
def p63 := cut 0x111620042030e69d9f 0x3b00001401c0000001001c0000002e1a83a87500400001068 []
def p64 := cut 0x78308048164469dde 0x6a00001c000792001ec3d00001401c000730001e40396a []
def p65 := cut 0x38308048161489ce0 0x1e03b86e02e0003701700419c00067 [A p63,A p64]
def p66 := cut 0x1c18404048161451e60 0x1a8000170101d00b80002e0000b86a0d40140100000400034066 []
def p67 := cut 0xc9620182030e69d5f 0x1e43e01700005c0280007801401068 []
def p68 := cut 0xc8a2c402030e5201f 0x280380007801400002 []
def cut73 := cut 0x28b100208304061dae1 0x680ce0003503c0ce00033866 [A p61,A p62,A p65,A p66,A p67,A p68]
def p70 := cut 0x22282060a65620 0xfe0001e0680d01f8000000fc0001e0680001a033867 []
def p71 := cut 0x79108181010a69a1e 0x810002001d041 []
def p72 := cut 0x281041820a223d95f 0x2081d0410fe0003787e [A p71]
def p73 := cut 0x70a0430a2295a5f 0x28000de0143887e []
def p74 := cut 0x385020820a2251c9f 0x1f8000810740142087e []
def p75 := cut 0xd110c080850e79c9e 0x40050000142087f []
def p76 := cut 0x385020830422699df 0x740001d00010a210028410d00003f868 [A p75]
def p77 := cut 0x88a08181010a1d920 0x1f8000830ea0143a87e0000143f867 [A p72,A p73,A p74,A p76]
def cut91 := cut 0x502083041445461 0xd01f8338660000003407e0fc1980007e0001a03f0660cc00033866 [A p70,A p77]
def p79 := cut 0x362409834d5c9d 0x102340008c00022c0008a0f60003d87a []
def p80 := cut 0x30280851251860 0x890f42140002911021c0004510c1a00007e [A p79]
def p81 := cut 0x181418085121d9a0 0x50e200002871 []
def p82 := cut 0x7890a041041451c9f 0xe820800010070208680001a03f067 []
def p83 := cut 0x5040c08085123d920 0x680d01f8340000fc000388680001a033066 [A p82]
def p84 := cut 0x714100851289ae0 0x3f0680d000034067000000028680fc1f800067 []
def p85 := cut 0x19121420a0e51e1f 0x1f8000740780140000500001434067 []
def p86 := cut 0x191214304143dadf 0x10a1d01e07e0001f81e0000781fc34067 []
def p87 := cut 0x714103051265aa0 0xd00003f80010a0001e0680d01f800067 [A p85,A p86]
def p88 := cut 0x4850208304141d8e1 0x3407e0fc1980007e0001a03f0660cc00033866 [A p83,A p84,A p87]
def cut93 := cut 0xa08181010a25422 0xe22184300010c1a0000680cc000000000ce1983e87d [A cut91,A p80,A p81,A p88]
def p90 := cut 0x3c363c214673a619 0x2280408a11402045008 []
def p91 := cut 0x1e1b1e2410428ce49b 0x2400000001000045008010020000080380000e00003806c42885 [A p90]
def p92 := cut 0x5018404045891e6e15e 0x4c0000008f11c0200008e0002380400810a0000b802 [A p91]
def cut97 := cut 0x3c48516041040651f9f 0x5b0000000004008000000040080380002087e [A p92]
def p94 := cut 0x33442c0913d3219b 0x8a2704a0001362684c88e12823804008 []
def p95 := cut 0x11061030b0a65920 0xf00003c0fe008000170780080007e []
def p96 := cut 0x1c0e2c104373df9d 0x1509e []
def p97 := cut 0x6c8840c0808b0e71f1e 0x8009d [A p96]
def p98 := cut 0x1c28b02083032279edf 0x1b0380000e001ce722000000070da00003891 []
def p99 := cut 0x441840c0808b0a1dc20 0x3a00a00002a7f0000004286d0740001d00000a0140007f [A p97,A p98]
def cut112 := cut 0x28b02083040645761 0x41f93380003605c0107e0001f8000000de05c488020fc0003f067 [A p94,A p95,A p99]
def p101 := cut 0x1806045851251b60 0x20000000e801c00091 []
def p102 := cut 0xc2060404585123dc20 0x63000040000106f0000004286f0de000388000fe0080007e [A cut97]
def p103 := cut 0x3830c045851295d20 0x1bc0b8000de0003a0000e81bc0b8910041f80007e []
def p104 := cut 0xda2122c0873c7239d 0x490450002544a08e000238498922100000d817 []
def p105 := cut 0xc890a2c2030e5211f 0x810001d03a01700005c1e002 []
def p106 := cut 0xf070618589326e21e 0x200009811425c0008a00025c4b0070001b40003c []
def p107 := cut 0x38308185851265da0 0xe0004087f0000000000002e0f01e07f0fe00001002 [A p105,A p106]
def p108 := cut 0x2428b0208304061dbe1 0xd6000083f0000fc0000b8751220080009100a000010000041f800067 [A p102,A p103,A p104,A p107]
def cut113 := cut 0x1840c0808b0a25722 0x5c000910e20080007f004000000000fc19c3e87d [A cut112,A p101,A p108]
def p110 := cut 0xf05020830c3471bdf 0x10000150a001006c0001b00027c00071 []
def p111 := cut 0xd0318181010a79aa0 0x38000001b40007f [A p110]
def p112 := cut 0x281041820c06697e1 0xda0e80009f082000388020000001d0410fe0003f802 [A p111]
def p113 := cut 0xa0a0420c0689921 0x7500001c00002 []
def p114 := cut 0xa0a0430c0695861 0x6f0e20003880200010800002 []
def p115 := cut 0x505020820c0651aa1 0xe820800082008000170741040107e []
def p116 := cut 0x1840c080851485920 0xe800008000288000170820002087f []
def p117 := cut 0x1306180851495a20 0x28c378000001c00386f []
def p118 := cut 0x9830c080851479ba0 0x1720007c0406c00005c000070827b7f []
def p119 := cut 0x98308181010a699a0 0x28408070000004080001028c03841 []
def p120 := cut 0x5050208304064d8e1 0x5c1d00002e10401000102208000071040003f802 [A p116,A p117,A p118,A p119]
def cut125 := cut 0x18c08181010a29722 0x41f8000001421fc3f867 [A p112,A p113,A p114,A p115,A p120]
def p122 := cut 0x1094060459836c63dc 0x112000040000102240500010a0003a042 []
def p123 := cut 0x15210e0459b8ed67da 0x14000490080002482280008a0280008a0100002288a000228050a2 []
def p124 := cut 0xa070604598266e25e 0xa218000001440000000a000028510a40e800048802 [A p122,A p123]
def p125 := cut 0x7830c04598266df1e 0xb80012200038800000214000a20e021403802 []
def p126 := cut 0x7830c045853085d9e 0x388000002340400011a0200b89110c0004307f []
def p127 := cut 0x9980a2c086063dd5f 0x401c0000003a0071220003f802 [A p125,A p126]
def p128 := cut 0x3181808b0a616a2 0x7e00001443002064000010320000c8000860041f80007e0fa0003e831 [A p124,A p127]
def p129 := cut 0x240a2c104064d8a1 0x40802 []
def p130 := cut 0x3181010b0a916e2 0x5c0107e0002140386f0000080007e [A p129]
def p131 := cut 0x385161820c0665c61 0x3e8000fc19c000320fc0003f0000fc19c3e801 []
def cut136 := cut 0x28b0208304180d5e3 0xce0003e87d0000003e8000fc19c0083140000400039 [A cut113,A p128,A p130,A cut125,A p131]
def p133 := cut 0xf0214c1328b9edc 0x2204381f0000005381f14c0004408703e000000a703e29804086 []
def p134 := cut 0x6a3cc13373625a 0x11607c450001400004581f114020000080380000e07b []
def p135 := cut 0x1a1e04c13286e05c 0x7c00000000114040080002303d0000f62243d085 [A p134]
def p136 := cut 0x133014086143da5f 0xe81a0000320fc0004300010c1a00007f0d00003407e [A p133,A p135]
def cut141 := cut 0x71418085304da20 0x1a0190320000000007400a1a0340000d00c83f066 [A p136]
def p138 := cut 0x70a1820c1465961 0x7d0001f8338660000001907e0fc1980007e0ce1983e801 []
def p139 := cut 0x50c08181010a1d7a2 0x19c330000fa1f4000000fa000338660020c400001 [A p138]
def p140 := cut 0x5020830418292e3 0x1f8000680fc1983307d0001f418839 [A cut93,A cut141,A p139]
def p141 := cut 0x481010b0a253e2 0x1508041b8000fc0003787e0fc19d1b837 []
def p142 := cut 0x1414104484d5a1 0x1a0340680001a000000000208190320000c81907e []
def p143 := cut 0xa0a0820c481d8a1 0x28000002080287e []
def p144 := cut 0xa2c10418912a3 0x400000040680001a0330000001a03f07e0cc0001907e0020c41b837 [A p141,A p142,A p143]
def cut149 := cut 0xc081810116151a4 0x106e14c0003906e0dc000a5 [A p140,A p144,A cut136]
def p146 := cut 0x6e103020214ea4 0xab0000041b85a0000040007e0fc0dc1b85a []
def p147 := cut 0x200410608dcd65 0x1b8aa0000dc2d0a9 [A p146]
def p148 := cut 0x2c8010904da5 0x210000040000b8020fc0dc0003715a000560a9 []
def p149 := cut 0x45280c80f347a09d 0x4000010020040000f22c43a00000e2c0010ae []
def p150 := cut 0x190021821f143d961 0x34017160000580ae0000085706700019c57800000000010ae0d01a033866 [A p149]
def p151 := cut 0x1f0818090160d324 0x3700019c578000002c0010ae0d01a0578660cc0003e8ad [A p150]
def p152 := cut 0xa2c4008606616e1 0x1c44300002e1b80b80000e1a93887100400001066 []
def p153 := cut 0xb0b2004106080d4e3 0x1a0338660fa1f4000000ce8040000206e0001b837 [A p152,A cut73]
def p154 := cut 0x40c0809016590a4 0xce1990080000a2180006606e000528000000dc1b8ad [A p153]
def cut159 := cut 0x818101202cd26 0x1640000003715a2b4000a9 [A p147,A p148,A p151,A p154,A cut149]
def p156 := cut 0x72c7c2268671c1f 0x362f40001b41df0000002f80b80002e0005e8bc0002f00b86a []
def p157 := cut 0x4a60820f85061dce0 0x18000040807000000050bc00e300600bf []
def p158 := cut 0x30a7c4044c25821 0x1f8000020fc0006000010201c5f867 [A p157]
def p159 := cut 0x3a60820f85064dd60 0xc80001717e304010320000c83f0000641f80007e []
def p160 := cut 0xa7c40418992a3 0x320000080000000e2fc010320fc004000670028b370000dc2984e [A p158,A p159]
def cut165 := cut 0x820301207cda6 0x5a000000028000ce2ec5d0001741685c8b8 [A p156,A p160]
def p162 := cut 0x468e10e0b27 0x5a0b20002d0000b41642c057 []
def p163 := cut 0x804012f08d66 0x2785d0000081b8000020dc2ea5a []
def p164 := cut 0x2e0410d1080ca7 0x2f8000020e00005e0020dc1b857 [A p163,A cut56]
def p165 := cut 0x1038682025cae8 0x2c85600015c0005c0b41602d856 [A p162,A p164,A cut49]
def cut166 := cut 0xd810d0c387eb 0x5b8001882dc618c3000000000c21722e4000a91702dc000b716c0005a8b4 [A p165,A cut159,A cut165]
def cut167 := packetCut (44,71,268435456,[13,19,43,61,71]) 0x2d45a0b3 [A cut166]
def cut168 := packetCut (40,257,35184372088832,[61,103,127,151,191,257]) 0 []
def cut169 := packetCut (40,383,2251799813685248,[43,61,103,127,151,191,383]) 0 []
def cut170 := packetCut (41,191,4398046511104,[43,61,103,113,127,191]) 0 []
end
end Checks

theorem closed_44_71_0_268435456_13_19_43_61_71 : MathFleet.W114.Derives 44 71 0 268435456 {13,19,43,61,71} := by
  have hs : Valid 44 71 268435456 [13,19,43,61,71] := (A Checks.cut167).proof
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_257_0_35184372088832_61_103_127_151_191_257 : MathFleet.W114.Derives 40 257 0 35184372088832 {61,103,127,151,191,257} := by
  have hs : Valid 40 257 35184372088832 [61,103,127,151,191,257] := (A Checks.cut168).proof
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_383_0_2251799813685248_43_61_103_127_151_191_383 : MathFleet.W114.Derives 40 383 0 2251799813685248 {43,61,103,127,151,191,383} := by
  have hs : Valid 40 383 2251799813685248 [43,61,103,127,151,191,383] := (A Checks.cut169).proof
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_41_191_0_4398046511104_43_61_103_113_127_191 : MathFleet.W114.Derives 41 191 0 4398046511104 {43,61,103,113,127,191} := by
  have hs : Valid 41 191 4398046511104 [43,61,103,113,127,191] := (A Checks.cut170).proof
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

/-- Original cutoff symbols grouped into 256-row pages. Each entry contains
its row offset and the positive encoding of the original Huffman symbol. -/
private def rankPages : Array ℕ := #[
  0x23fcefe0fe48d6234c88b32294892620e7a21ccb69216d25a2d641583144d50213924d213082108649084418f052410e022004700,0x96725709471918836148c8193418800,0x8ff07a089f21d497121a8a162454813,0x27988bf26a097d2df095c2914944310d63e24f48191460117344c9122844910,0x23348cc272c8b72288aa13a80b7721d0a17,0x2780bdf2378cdd4b701db3b2d0ca227889b2668892464488c2e1cf843e0c98232053802094804,0xcee23b48a41e8cba22a44c90321c836,0xbbc26a88761d9093c289c9192460a174840f0f,
  0x8f23b988e42b8c9e22b808df2a8888635b0b6b2d488512d04c4024fca3e58f513b34e8939241c706,0x9df26a098b221c96c2538a4c1114b380cc0a2a30a480c,0x8dd07204c70ed83a2220177f29f887d21d897421b1c553950b53394473620c072f2c6cd1a2c64818285c103,0x8f327a88b1221897f45f897d25bc83c30d8935205c114,0x3eb23343b5126035420c8903,0x23c08ef33b89ed2ae0cb72ed88b51ad06ac2260a8d263085a2558955215093224c061d1070a152044d10283c80e,0x8d4234c99d2d7cd4f2938847251884520289093420807,0x8ef0f5cad42638b1d,
  0xfd4274c8b322c8a972e4c990263da892e2088739a066621608570d5493828dc83328c8a313cc04180454112,0x27109b52ea8d5c416c85a20949192060916,0x9ef23b88ed2b6c9d62344ab822d88972240868218c8622170a403470d1b2468919,0xbb422cc9b02618f852a1087a21d89752d98949391884530c0808,0x6f30f84dd52b509d323189c52a7489c39a4968259c8662c7881d,0x23b89ea27a0ac62e50993264489029d496d20e4a3820dc83620d48152050813,0x23f01e5078c8dc236c8d3232c9ca26dc96c21a8865214894a207ca1e2c7491c,0xaf82698da3228884128bc82a20a4802,
  0xbec23089a722941a3,0x8f027b83ea07681b135ec8382484819,0x8a82a9ca8c216084929008152450b11,0xbf323c88f12758bd52f508d3229089c2e4498a22248503024908201c8062414804,0xafc23ec8f927e04d9225c654253c84d20cc806,0x2310db822dc17b25dc96a21a0814,0x21fc87c259c8662194a63298886124fcf15,0x23fd1fe33f49fc17ec87a2928826289481d283c80d,
  0xbf723c4bdd27648d423489cb3728ac923209c7220c860217c84120c483020bcf1b3858a153050c0c0c28909,0x237c8bd22ece6b2da884d4130a3238c4e3004b8816,0x23fc9dd23650cf2738cc236f48bc32a888029d0b6a2998a623984c60292c8232888a07,0x27a0bd02b3c8ce228889f2278c612180c5d20288052c10800,0x7f48d32348acf23388ca2af8fb022bc9ae24c893120bc820,0xcea27a48a725f486a1da48482d00a2e40b4a2c,0x23e08f42268999226083d285ca16183cb063414904,0x8ff2ff88ed23408cf22a83963a50a93224887025b884620eca1f207481b,
  0x97c21b0863215c84a212084710d8916,0x8f0239c8cf22fcbbe1288570,0x8f507ccc7920b882d2074917,0x8c5224097f29f465f,0x37dc8f627d48ee334c8ce2334fcc232cec80718bb222c45a24a853a0227ca81220086d21acb572558955254d252,0x2b8c89e366c69521cc86b0590c5a244c80f,0x8ed2bac9dc23208c7230cbc235f8f7d25f067b2cf0a2d30b081c,0x9fa23dc9f6239c8e523909b7216c85a2534a4c252ca3928dc9122030a0b,
  0x9f42f010bf2af89b522d01b20e988a205a835e2504816,0x2ff87fd22e0ab726d88af2ab88a921e49782ddc8742540829,0x23b4ac72318c92219885e217484f213084528a082720988082010703,0x2f908c336d88b53234b8a25fc46e,0x233c8ce29649502044e01,0x23fcffe63f4dfc21c086820c4b30,0x8dc27548bf22f8aac22ac2a6228889f2660853294894e213482d24b0820207c813,0x1bf01fa17d85f513d09c81f148bc2aeceb91ae0ba92a98ea55690858,
  0x23ec5f21bc4cee27b46ec07789cd2f303cb26b09a72260c972e48e91064087d11cc17215c484e253484220d412e18a4428,0x4fe13f41fc1fd03f306a85a51a749662160b52211034220988251068608,0x8ee27648d826fcc9d2a70b997260b95065048d06304891e20486220818105fc37e05f47773dd887291c567011b846c0dac14c15246320c58112143c50e,0x9fe2bf0afb2be88d826d08ae32b4fa47a8d4a22210e832a08a814e0087824fc80a,0x9e223808d22b4487a21c8b712d88a61256484e253482e,0x8ed2bb09e72780cdf2778cdd3370bdb3704cc02afc84534c0c2f20b412b,0x8f023bc8e117608d622f08bb2ee4bb822cccb222bcbae22b51a922a04a5065848005f487619d4c6c1dac859254c151054014f053864d1894813,0x36a88a926a081c,
  0x7c85f007b85eb0f9c8e51f907e10f6dcd0333c1ce07347c8231c9c62284994264cd92224489021bc86e253894d253084020fcb3e30f4b053410b03,0x233c8ce2300bbf1af898e263498a2624a88261c483060818011fc37a19e417805d44740da866911a04670598165119015e11743561954347111453f18f813d14dc33110b4a222884920247cb1e207461704545120444410,0x9ff37f8ff623d0bf323c49a12680d9821f8c7c19ec87029a8b690d94564203ca0d,0x23c08ea239c9e41f8c9e0337c88720fc810203cd084808801,0x9fc27ec4f007ac4ea0f7c3d61b546d4074c1c8131c1c307081c10f005bf1ad88ad2258c95165068a1df0863058015f057845d0d70455054c74f153844a251444221046401cf8c3820dc82d34b0a2b205010a,0x22e8a97364c67821b81691594854193c14c112c1452480806,0x8ec22d488925f497c25ec67a21e036c25309382080a12,0x27952e4478d1bd22f05b912d81b416c85b00e4447a11e447605c87661194363198855915605570d5043d,
  0xafe1f901df13785da22ec19d1a709934a48d8d463086921748412500d3f2cb0a2b24a9028,0x4ff07f41f81bd01f11bb48e80f9c7df0f788d206f81bc06d45b006b08a42e8449f127019a165c5951624488061858221f83681d98554213ca490d2012c14a452618903222458715,0x7d41f117b46e8138c4e017245c806b89972254690263cd6a31a016629885612568a5924dc8363068a142020a023c04100,0x27ec9f807285c9070c7bc06ec2b622cd1b22ec58b02abc1ae12b49ab06901a3168869c066c195065018f123838d1a30882220557781d8e7511cc17219b836d197c15e057415b116835919604560d505530d40549151c644290c842050464048fca3e2cf413c10e043718cc43218a411904607110c4050d1c10303,0x1ff07f06fb07e84f913e01f613d41f413cc3ec1b9c5e61b946e4078c4e21f6c5da271c8c422ecaba16dc1b506d03b306b87a8168c6a2068449d0e5ca90063c98e2e3498a2224588121017e05f457c05d447405cc66d0dac16a2598765198876129688561d54154054c352114034f0d0413c14e863910dc52c18a8829,0x8ba26e4cb8269c79e12707900e3c586160c77a15e415c116c65004e043704c032d04b092a34a4b280c949222470b00,0x2fa04e307608c92a98ba4266899825bc96a21a48682d6484e413444514f882e,0x8ee23ac8ea337cade2740acf2738bcd27309b136c087821acd6935a0165158c45e117465c051c4461cf4809,
  0x9cc86e50b82e6886f299ca552150a523944b502098a22,0x9fe2bf45dd23508d22b2d0ca5324dc82694892121087f31ec87a21e4924208c91b206881920589155450c13,0x23648bc1aec5af2e90aa30e8887c21c885520d48262480e18245c806300ca02,0x23748d82b54cd4274c8c022fc9bc263886a259c90b2024808,0x23f0dd137388a60e6887029bca6e,0x8e523249c823001a4211ca46250d14220c8f312cc0a2f245480b0c28805,0x8c926ec8a72690ba32a88aa125c086830b8928,0x9d82a207592560a53393484728b082b247891d,
  0x22e888b221413c,0x9aa22a4a8a21d487425c484528dc82b2094515,0x8e92760ed723589ba3ae09b732d8865218454a,0x23c89f11bc0ad02684ea0227c49a1264b4e2534826,0x23b089b218ca61,0xbfb23e8bf9227c89e2dfc87e212c83e,0x23e4af823881d522b498425e487125c096f2980b5f4978a5d2570a0e,0x23e08f533d08e02f788dd2f6c9da1b648d21abc84d210cd272488920,
  0x23f4dfa3be09f73bd8cf413a51e32f84ae0277c8ba22a0ba3228859621c086a257095a2030808201c8052010903,0xaf82fd48f43b54acf2338acd2330b412100824207481c2050812,0x33749dc2164b3b20e880a,0x2358ad522849842a0c97629d0b7321c892e24a0b27245c8133048c11,0x8f0279c8d1222092a,0x2b848e02eccaa52248858215c8222878c1d2844810,0x4e92b9cae62740a5f,0x8f323c48f023809ad229c886261487405ccb492120b4749191454d1081f2078818,
  0x2fe88f527c04ed176c5da075c87f2990806,0x8dc2f6c8ca3258894064c88c213894d211c53520948242004b00,0x9f122e07b62ebcaae22acaa72694ba4068469e066c49a06586941618b710594464158415c0d6c8592954854394c8522d46150593c43c207ca18205c10e,0x9f847c4af022b0aa6229109b4618c8529f017b05e017425b846c0dac75e217415a19587461d1413a10e413018b4120107841b0c68619285471040293092414d04,0x8fc23cc9ef2fb08eb0f648d237409cf2b38acd23308b026a4996263c88c262888929dca7625d49742868818,0x2b388cd1ee87b921a485b24ec8122018100,0x5ef17b87ec0fac4e91f987e5138c7e22f847e023588d52f50cd307384cd13306c9131c4c613101c006fc4be0ef41bc26d47b406b84ad06b06a92ea08a73294da4,0x7ff0ff89f127a8be8079c1e613943e42b888bf22f88b1224888c262cd8a21a082e20b4c2128803170c543122414104,
  0x8e423648d707584c207009b516d03b316c84af0eb87ad22b06ab06985a30648491064018f0e3858d05a47632188f5d2564a553150148050444034fc13e14ec33a40a54280494810243c60e343140b30284081018404040c1020c04100,0x9ee23b50ec2bac9ea1f941db07683d92b409cf3b08bc116f88ac26ac5aa06a41a80e9c1a606943a40e8c1a206843a0067c19e0e7439c0e6c34f253924d253044a14fca3e3870117,0x2bc8af123c09e8239c1e613941e4078c4e20f845e0077c4de07743dc0f001bd12f04bb2064904,0x26f08a22e8489c2a2ca753dd0b73057415c196415811544520544150113c34e153414c112c44a0d241481d1c5460ccca0e,0x8fb377c9ba32e4ab822dc883212c83320c4814281c705,0x27f0afb27b4bec23ac8de23708a8229c88f22208870db8822286880c2410903,0x8f727c8aef27b88ed270c9ad1ea46a8068893328a4928,0x23bcae31b841e017741dc07643d62b2caca23247c81f187c52a949812200a5320f091c206ca1a2064807,
  0x5fd17dc4f607d45f00fbc5ee17941d313444d00f3c1ce13344cc132c4ca07241c80f1c5c613144c206f85bc1abc5ae16b41aa069c4a6168869f22504921e3878c2a211871e185851610383060848111fc17e11f45790de057715d893628949241c8c11e047411c0c6c51a1464418105c803,0x3350ad30f209c722949a4228c1a2066c49a06645960e5459421d8164118035f114454e1510343110453e14ec33a0cac924048c121187451c20244040408401,0x9e92304bbf2a9c9952e5019019c485d1d6483a20b892d209481a383c80e,0x27908e33b80ddf2b78ca22e848a021e094a2ce8b392ce0430,0x6ff2bb88e81f908b12aa488b252c84a24c0a24,0xde72b98be52f49ab122c11ac42ac9aa2630c8825d087321909502134b4c292ca3c24ec93720d811d,0x22489832dc0866215084e2134a161030502,0x9fe2294b94,
  0x13f81fc07e88f407c41f013bc3ee1f985e50f88ae11b6c1da175c3d607381c613145c317004be0ef46ba0ee4391163848d061c18419f867d15e847805bc4661590663198075f257495a1d643581d1c34624acb10,0x12f4994264c971216c85a216485020a482824988243c60117044c311043870c1414304,0x8fe251c81f243c80e,0x7f84fd17ec3f723849df1b79ac95320bab22a81a81a944861214183120867d05e44770dd8760197c65c210c815,0x8f4276cada2364ad82b381cd07204c713185c112f84bd12e81b906d41b412cc3b21aac6aa16a449a0664494064c1921a3458c1a20687061868111f867d21f077b1dd477419cc17115b8566118c75619549541d4c83924bc82e3054c14204cf123c292095420403,0x2be87f41bcc5f217c45f01bbc1ee07b44ec13ac4ea0fa41e8079c3e617944e413844dc136c6d8175c5d6073c4ce1b34acb1f285c907204c60f145c412f04bb22e49b616d44b306b44ac26948a42e8069f1a7869d06705970e506931248491064048f123848d06305880e1c586160418005fc17e11f437c15ecc7115c056f15b816d15a8468198015e1174b531d48551054014d053014b0d2854938cc73218c4630,0x27bcbdc2b6cada2f648c322e889f267086a358105f297975d056c1590560654054044f110813910d013304c843110c042f10b832d04b042b10a8428049c42510705190c54309281c8041c0c702,0xbff27f8afd2788ae127809b4229497721d8a542d48e51250cb422904140,
  0x8c922a4c872a1893604ac92434781172010900,0x7fc0feccf31bc83f117b43ec13a81e513901e313881e107803df17785dd070c4c00efc7ba1ee48b74acc1b116b8ea4068c1a10e78c9c066c5941a3cb8c2e2c88a26141801de0477218c862157c45e2164a58055c4515934d4c292cb11,0x4ff17e86f613d01ee13b44ec17a07dc1f6c1d0133c1ce07344cc131c7c117006bf16f83bd22d01b212c44b01aacaaa26947a4128859c1668599063c58b1e18a801df487c15cc47111c0463058846115647581d5c654214c752113014b1128546150c34228f8a3d20f083b04e853710d833514d013310c813110c032f04b842c14a03271094620147c31e107031b1c684180458612144450d04281090c20802,0x8df23789ba22e499d2670b98225909525e417611d416d11b016b11a8169059c564158c562158464e053414c052c4490d201471918145110c342050413e14f043b14d813514cc43214ac429187061b1868718185c60f183810d142c40a14148041c0c400,0x23dc8f627d48ea27a48ce2b34ccc2314db72ed8cb521b8d6d05b046b05a816905a0467159856505904630588461117c55c156c55a1564358055c15605544530d484500d3c64e19348312028c09,0x9fa07e41f717d05f11b946e21b846e0077c5dc0f6c7d717584ce2b247c82b08ec106fc1ba1ed08aa12a04a622687942248490063c48e0e3448119f867d19ec57a19e14714dc0b6b41a8969255c82b2ca89172050b13,0x13f84f90fd83f017ac8db2758bc933209c02afc7be0ee47b706d84b506c04af0eb41ac06a83a906a04a71e7039b0e68498125c788161c67c05ec47a05d8b672590363217444e05348470518544290c3422d0484004c012f04b432c18ac11d185c5161848b11244060f1030505,0x1ff13f84fd13f08f71bd84f413cc5eb1f944e31f7c7de136c5d7174c6d227448d0073c5cd07285c4069c6a306844a0167c1961254392124048d0e3018a061c57f21f487825dc37311bc66321788580d4c34a0d2444524f933d2cf09322cc452d2098a25249080f203890a18244060410400,
  0x2fc4db726d09b306c89a912a03a5126438e21fc8662d94951352454420e883920e013704d843514b452910a03270c8461e0460117105831518484111434800,0x7ff1fdc1f607d45f30fc86ed073c1cd072c4ca07241c713183c51b101c307044c00efc1be06f43bc06e83b71ad83b51ed07b31e981a506905a20e8449d0e606951e5019326489911e4088425d4773317485328a89293c50b090420304180c5021004400,0x7c84f11b9c8c4230c8ad22b0fa92aa0a9b1e68195164898c2e24888221c1861214183060077f15e465b194c4520d4444f153044a152014018f452a48a4f281c9c526047c41e10745192810b032408901,0xdfe23ac8d02f3c8c32eec8ba2ec8ba12e80b9f2a7819d066459606544931a3c48e0e3417e15f017805944641188161117435719585551d207400ce49371cd862d1cb012b04a852710983252434b0b14284090c184041404100,0xffc4fd13f04fb13e44f807dc1f213c45ee1bac6ea17a4ee31f885e10f804de13744dc13684d907604d42f4c6d217443d0273c8ce25aca4d2d009392cc8a262450903,0x7fc4fe13f04fb17e85f927a4be60f8cbc62e6018c062c18a0624483120087f05f817d05f037b05e847905e047705d84750dd017305c817111c046f0db856d05b016b11a84690da0567219886505901630588161118035f057865d057015b116835905601571158552054445005308462114344150c542050444004f073a0ce453814d033304c893018bc62e04b442c04a04271c94324148c5221c847201c7c11e107411c046c41a0c64118105c41604541140c4c11210444101814504100c3020c04100,0x23b48e707981e51b889ae06601971258395060857b058c1621184360057c15e057455c0d6c35a0564158115c3560554454054c15221247460d14544150c3420d041021004100,0xaf62bd49f3219c854053014910fc83b04e443804dc13010bc12e10b432c04ac12a04a44280c9c5260c94124048c4220c84520,
  0x8f643c90ea2ba4ce122f08ba26e4bb82adc4aa1698d8c1e2c8852210482120417c15e415b1560353190c62a0ca4826,0x8b12a7c99c2a5889522208832608b5330fca3e30e483824d493420cc81d246c81a2064e04,0x8fb2be58f816c45b00698887321878521a8863213881f247481c2040b0e,0x9f227b89de23709db275cad62734acc332c1ca07088ad2aa07a7266c899225488d3a24943210893020b932c208c801,0x27d08f32fc88f10f846bd0ee0aac129c1a4128c89316484902dc896324c0925,0xaf62388ae123806d7232cac63b108af3a74699065c68d120477821b086b29989650d80910,0xaf813741b506c81b116c06a41a8cd99266088b2e2481b,0x2f648932a3068205e457705d84750dd080a2024b08301c606,
  0x8f527109c31efc9ba1ae4893260483840d482e,0x4f426f8bbd2670599225438519f87730dc81681198365196034d15289400cfca3e04e813914d432d1cb06281c94522048041f0454114104c312,0x8e22b84c97061c8702dbcb6e25b456c289c8222884920,0x7f83f82ba83e823288c123008bf2ef89bd21cc945,0x230c8b50ed09b32ec81a40e6c1670d80a542d44950212c84a2124b47291810b,0xf3cace0ed45a20e2c94020fc83e,0x23d09e723989d2370c9c22ae49b726bc9ae22b08652560856,0x6fa239c7e6078cad707581d517383cd1f308ab066c5941a408562154c3724d8935,
  0x238c8d937592d522dcaaa2ea48a82e9c992323548c4a2c18a1a1c18319fc77c04b042b109c124188031f206c11a0454112044440d0c14704,0x23f10fb3fe81f917d08d8134097835b4a43050083524d08300cbc42d10b03270498122108451a1c64718,0x8c42304dc026f88bd22b4b7521bc96c25ac8630584c60397c84f050444018e413718c862c18601152044d10203ca04240c100,0x23d47f40fc08ef17b83e4078c1e01b6c6da231cbba0ee419e127449c1a4078c262c8890e2037911dc47515a4565059035a1d64656155484f2134a4c192c64a40e8820,0x27a85e713984e413843e0177c5da07646cf0f381cd13301ca13245c30ef47b916e06b41acc5b212c43b00ebc6ae06b41ac0eac3aa21cc9722d30d4b21288470d0414004fc33e14dc5360cd47345485e20407c11e107430f1c3810d102c102,0x23e0cc926fc8ad22b08ab168c69e064c48b1a1c78315f817a05dc47625b88681d9c8630544450112c449251c3462cf8b3d04e813710d843510a03251890d232c88d1e2870b1b,0x8f7279c9df26f08ab224088b15fc97e21f4a7c29ece6d29b0a3628c0c2c24ac128,0x8f923dcaf633988d721f49752594802,
  0x8fd2364ca3224418f4e28e843204a7e29f4a77,0x1e6078c1d222288852108805,0xaff275c8d62b092bd96f01bb12d44b41ecc5ac7eacfaa20e082c287c81e2874814384cd12,0x23dd4d92f604d507505cf13386cd22848943640a8f222018706181850e1058306081810e0057f05f817d0df057b05a46660594364158015f157035b0d684571550452054434f193854d193033f04f813620cc63220c480e203490b,0xad61b5488f214ca5225208472518845,0x8f91be08f223a88e63790ae3226488b0e28974299c9662158945211093220bc92e20acb2a109851e0450413,0x5ff07f84fc0fec4f717c81f01ba41e213803df17789db1f686d91b605d70f248a2228049d16601961254591163018b1e0837d25d06731db466c054c1521144350053c14e0d3414c052c7430d083411900d1710587153044805,0x27d41ef17a05e71f4c4d107401cd0f107c321b834b1118144110c142050433d14f053b14e863214c48090410500,
  0x2d3c9412cd483424cc82a0c6080c2025408301c804,0x23b4ae827983e3229419a066419706585951a4438c1a2c16934e4908141cb062004900,0x23d92f523d09da323086b21a8865259085d294ca2624749062014c03,0x7f06f713c01ec23945e21b846dd22f85bd0ef0851214083c20ec823247c809,0xaef2f641d813583d513483d112c81b122a83a91a8c1a1167c94524a892918a07121444310,0x23bd2eb37a88c323048ae22b0a9d4a7129b2a6897b39e897421cc85d2d7085b2568157055484c0518445050c44204d44330cc843014ac32a0ca4423048851e0c7431c,0x47f48e023789d723489c126e8bb9266482c20ac92a200c802,0x8fc2fc48ef3f4c9962a54b94220887425ccb34206c81a,
  0x9cf232caca2b245c622c88b126848a02264e913240b8f3224a88221c850213484c1910c4331089412500b3224b4126,0x9fe27f08f123c04ad1a8c88025e4952214482424648062014a04,0x33d4ac22b048c04e9497f21acc6a256c9482d1c83124c0a2f,0x9f9239c3e02288aa13a8089f227889a2554852314514f,0x8d427489d12f4095a2164b51206ca1a,0x23a48e429e0869259c928208890f,0x8f22bc4af0273c8ce22d88b526d09b32a2cb894e20873201c806,0x23788dd274c8c5064018d21ccd6d25b0965211cd451d11043450883220c480f,
  0x237cad32f488d12ab0887221437c2d6c95a2158c55453914d413134b1124828,0x2b948e42f8ccaa229c19721c0d51213ca4924c4b300c70606,0x23ec8fa23189c42278a932870a0f203880b,0x23448c8231c883257c85020e8820,0x87321c8858211c83a54e4a382ca4826,0x8fe13f04fa0fe4ae02b7cbde07405cd07305cb2700abf32f95bd2ef0ab922dcab622b85aa1aa01a00e7459c0e5c596624cb922a40e893a2081a2064911,0x8f12768ad92638e8d263057205c046f0598165118c5600d7c55e1d3c84818d412d14986191460113042c703,0xfe0237c8de23501d30748cb946e0fb7224888b0518a2b34a8e293494a24,
  0x23e08ef27b4bec27ac5e40f8c1e2174c1d13ef8ebd06f0bb732d8cb52ad08b3221897d29f097b21acb5e20cc827209831a,0x8fb23e8bd032fc88f1a0446c1d904600554651153c809,0x23c48cc22c48ad2ea81a916944a40664496164459029d4764257c92a209c8262074d163c54809,0x6ff1fec1fa17dc3f607d41f307b43e0077c5c6270c7c123003bf12f48730dbcb6a21a4a272098a1c,0x5ff07f87fa17e03f70f288c9069c1a4168869a1e603970e38788120486c11945632d7485c3d58d4f1d3434c20f813914d833504d0732044811114341091810703,0x23688d922fccac22ac9aa1a944a4127419c16643981a541931248788060c182160037f21a876905541541548351192c449190833d20dc5360cc062f1ca4a250484120047c61d0c7080a0424101,0x22f49b532b4aa821c4a6b20cc80d,0x9df26949752158853251ca33346ca1a,
  0x70c1c212f85bc1aec5ba224885c2884116,0x13f44fa17b43ec0f488ce1b341a1128019c0e64598165448f1630388061c6841de017511d016211846580d5ca5629548502d3484c1d2c8351ccc12a10a481c2c6cd1a2064a18045c515044010f1c2c30a1c0c102,0x3fe17f45fa1be47f84bb87ed23949e40f8c8b422bcb9f2228a85220ca82120017a15dc37621688581150453154074d3530e4b1d28a3424bc92e04b45141448111182c109,0x8d90f541d4134c4d21b2458e123048b11fc17a11e41671194364157435c1d68b54194c64b2918745190c74220684180424101,0x6f707d84f417c81f107c04ef13b44ec0fac3ea1b9c3e617945e422d4b942e28a89262087331b086b0598656055064b152814618e01371cb432c,0x27e48e523909e22f509cc2a80a9f226c96324ec82e24b412c04ac32a1078a15043040b,0x6ff07e83f907e01f71bc41f01fa86e907908ce13348cc22d4b7b,0x8d522a4ba60e788842600b7f29d497429cc96b21a88695d54c352c28a092c2080728183021404100,
  0x11f63bd4aec2facce9279cee626d4fb23ec4aa0227c98c262cb8929b0b6b29a976935a0f67219881720449102004900,0x37706db46a8ba62264a98225819325b486520fc319,0x9f5170c8ac22acf8a2224e81260097321c88712168b58215c9562554a2b2080b1e2c3920d,0x9db22b487d611dc41290081f,0x23248732160954213ca4e2134c4c212c84520f883d2cd810d,0x8f42bccdeb23788dd2f70adb3b688d922c0e98465c82c,0x23f88fd27dccf51bd08d823588c62300abf222c17a216c84920aca2a20608172434e0c2419005,0x9e927a0fe30f289c92174c582d5cc522d3ce28,
  0x7e4ce72f8c8e2232c8c723190c52f10140,0x23548d42300abf22a46a825d437221b81672954b4e210ca42410493124b8924408c818305c116304880f3c25905b410803,0xaed27ac3ea3ba48ba22d498f261887c11e44780dacc552148d515d4174f4d3904d2528800,0x23b4cec2fac8ea3380aaf46b8bad36b0b7721d883b204450c2024403,0x27f08f62bccbf22330ac70f10db92ad0fb33ec8db126c089c3654d94224cb9221c0a6f2134a47251904020d5034,0x1f9c6df0f6c3c2227c99e2a7538922208632514521285c816,0x9fe2ff4af8239c5e1134c9ba2ac8bb106bc4ae06b43ac168c1a2128439e066c19a0e64198065c3960e5418b122868506101830e0837e2ddc84e20c883120c1b263094c24106450e0420603,0xafc27ed5f82fdc8e1271c9c127009bf22a08a742290873a10b7925c90712dc106f259c55f2168158154864b1cec13a04d072a1c8811b045451314403071014901,
  0x27a08e22774adc2b6c4d71b483bd32e4cb50ec497325c886f41b8e6d2db09411cac92020689192c60a01,0xffc1fe07f43fc13e81f917d83f50fd01f017b43ec27a05d7134cdcd27303cb26e0bb60ec03a8069c1a622905a3128899c1a6ce9a32651981a5c87e29f487935e0a7721b492c20ac816344480b2829009,0xcf507c44f01fb49eb27a84e6078c4d313489c426f48a31e88896265497f31f887405a085b1d58151114014e38f873d04f043a0ce4109040c402,0x23dc8e72384be027708db2f68ad923609c827181c51f044bc06d41ae227489c262888125bc16e15b0168158835d056864f051844524f483c20ec925207481a2064817182c10a,0x1fd07f322c89ad06a07a2128019e1270698165459115a866925988651d9066314c452c04944230c88812,0x23bc1d1173c4ce072c5c8071c4c6130c5bf16f83bd06d41b41aa86a81a9c79f26206871e087811df885f20e011a10601120444110103850d1430602,0x1ff23e46f81bdc6f62abc89c1258594164cc8c3620a49292083d20f011704584130c3860d,0x7ec1f80fd08ef17b01e8139c7e1135c4d607501d2173c5cb17286c822ec9a51a9034b04cc43204a012710985221084320047c51c10645161450313183850d1c1c5061014500,
  0x6ef2bac85c2150822143450a,0x2be81f723d0af32fc89bf25ec97725d8930209cb06,0x8d321ec83f2074912,0x863253c94e2088e1b34689093414803,0x8f82760cd72350ed123409cf272cbc5230d1c226e48ac1e84f9d5670c9b223cb8e220097139c1e6f4579a5d2d7095b155c55211208400cf813c18d83312898325048c61f,0x27d45e22334bc6226ca3a28c892f,0x23c08e637608d33748fc32afd38728fc828288a1218480518,0x1fe8ddf3b788dd2370edb22fc8bb32e90b936943a4165c590063c88b0dd89680d9cc4624ec33a28948240c88815244c312242e20a381ca06,
  0xfec9fa13d45dd2b387cd0a748983e5ca9621b4e6c24f8a3c14688193050813,0x23a4be6438c9e20f008b226809952650c8d523098b062847b0da445d25289482d1c83810d8122,0x6d85a821b0a563154a541d48846244090f4829109,0x23eccfa2be4bf84bdc8b1763e08e4a3508c21c8466207c819283c90d202cc0a200c802,0x23f09d723588d5226097f21f0b6a29a416625089413cf4a2c40acb2a108c815,0xbcc8ed33b0bde2f74c90223c97721d447024e8825288c81d2070111,0x27b13e53f90ce223349aa2544a4b2928d432908941247881d2040705,0x2bccbe62394bd927608c70f1029e2264b98225cc94064c9343890a173c58b10243c90e,
  0x8ef3fb88c62314fc026fc3b626388622184960217c8522144850,0x58935888612d80850211c846311093e20d8a3528c162f04a49223885d20307c505,0x8fc27ecce527901e023709da2764eb732c4bb02a60997225897319c814f190063420cca2820789174458115,0xaf6376c896265097821bcb64258883d207881d2870c1b201ca05,0xae6273c9cd37246c716fc6a0225c89621dc9642964a58255cb3324c8820287880d,0x23e88ea27a48cb2a54f945e4c8920624b7535d097321b816c0d5080a,0x237caac2eacba4268099f3a5c98a0e24e880610967215c85620f4b1a2464818,0x234ccd12b40cb821c48692cc0a1a2058313,
  0x23fc8f82bbcca4227c89e21293462914a4424c0809241c806,0xaea23a48e83f7cdde0740d97220ca6d41b0a6b31a872c1074a00,0x8c736ed3ba36e49960630c7c21ec87825dc87121a49682d9c9634188f612888811,0x8ae264897221bc96d296894225049222450a0e,0x23f83f022a449c2218885259094c212c82f24b432c,0x8d93b2ca8a2e109812e0087f29f8b7d25b08642178a3e2cf0e3b20e8409,0x23388cb27289a622948a4223887e21e087621d4a3424b8824287c91e404de125c44c10,0x8fa23c8bd42b4c8d12b40acf47381b91e30843210484004809022804800,
  0x8d4234cbc82f1c87c39ec1602538a412500d3f3cf8b3d,0x23c43f027789d4274c8d2228088d262c88a222485f217893a2430806,0x8c923208c622d4cb22abc9ae2eb49ac26a48a8298c862253084b25284342054301,0x9de2f509d32348aba22a4ca12a8082d20b0803,0x27e8af62fd4df423844c324d8a212c6cd162854914,0x2690d4e20f4b3038b122b20a88192058a15,0x238c8a82e988a5229088826088812a00a612d80b5e2d20828,0xaf823648be22c89ad2ab097025b0e6b35a896925a086720dc8212844810243c80d,
  0x9e83f9c6b1227089a264c992224087e25f081f244090f283880d,0x8a8221084120b4812284080d,0x2b80adf27749dc276c9af26b4aa4228ca984228d892094923,0x27e8cf923d4bd8575c7d627308c42290aa32e88a8a21fc860213084b310c9374cd9935,0x2394bc026c8cac2eacaaa26888662d9483d20f013a203890d,0x23e8af927e08ec2b9c8e52b90ce33a40a8f2210a833204c8031a885f0cbc521,0x13e08ec27ac9e822dc8b222c09af25e8961210c33f2cf8807,0x8eb23a889d224884e2115205,
  0x9fc2be88be26e8b812df49792de0a77195c118,0x9eb27a83d321c886725908632d5cb3a248080f2014b042c0c802,0x2fd48f416d0aaa268caa22a84ba02a7c19b0e5458905fc64f1920833,0x8e223249c432f0abb2ab8893222c98a2980b5a2564b532940320,0x238c8e2237c86a217095a214ca4e2d34a4b24c8a3120c0913044810d,0x23dc8f522a4aa821e087321c0b6725988582154354293c84c2d2c84a20c8e25289040c,0x9fd23f08eb27047c022f4abc26889a02e7c882216093d207881c205c9134448811,0x23dcaf627d48f427b8abf22d4895299485c2568859209c803,
  0xf983c3170887e41e0a7725d901b,0x27e08ea23689d622c48ab19f4a6111143403cfc93e24f4428,0x9d223348c523109be2e988a52e3087c35a083b2ce0d3724c0f2f5cb882d,0x2fbc8ee27849ce2318ac52b101760dcc847,0x27f8bfd2be0af527d12f343c8ef123188ac226018f39a916925a0a512cec812,0x2b70dcb3328ab73aa49a73298aa52268a8a21dc96d218085f252c8212c7881a,0x27f08fb4fe8af90fe08e72b50ad32ac8892222c38a2e24b78217883f2cf8b3a,0x9f223c41f02720aba2278b9d21b096620e8b0c2c2c804,
  0x1eb22ecab42a1897729d887525d087329a4860217c81c2060817,0x2bf81fb06484892218a81360097f2df8a7d15b0a6925a06673158b4228f4a3c20ec107,0x2fd8af52bd0bf3233c8ce2704abf22f88bc2aec8882dcca5d20c0c2f24b48112440801,0x27808d521ac86921a095b34e8938,0x1ff2330ccb27288c91b148a51a78c8b2e289892a0087e21d49742178a5d217085b0548121,0x8fa33e4bf822b49962e20887158884b21146362c0cf02,0x2b84ad623549d0327889c223c8812600c7f2174a252820f07440c802,0x7fb07ac8c92320ac526f48bc2a74c952a50893264888a060c86f2d98853205cb0e,
  0x4f122509930610b2d2054d11244080c2804900,0x23cc8d827548d4234c8bf42ec8ba2620c872218a8521c0a6f21b8a6d25b0b63297035a24a4927,0x23e49f827dc8f627d48f322a089d0e3c885260893224c48292ca090d,0x2be49d5212ca4a21209182c5c8073018905,0x23e08d62f54bb8069898e2e0ca8225ec9780ddc87621d437020b4a0f,0x1fc07b81e71f38a7c,0x8d2230c8c12ad8db422cc8b22a888a1224c47f,0x8812df897a29e487225c4a5f2178854210c84220608173038a0c,
  0x1f923a8ce923a03e72b98891263c88e1e10d58255c136207081a,0x8fe27f48fc23ec9f51bb01e33648889315c9530d4874a250063a04e413404b832b2c60817,0xab536d09b12ebcbae12ac99b2230a8b2228188061c185060c78005ec17919c816d218c8410cf4b00,0x23a48d52330b9d2994b4524f083b24e8809,0xdf933e09f14fc0aef27448cf2f389cd2330ccb326cb9a2e6494928f8a393ce0d37,0x1ff05fb17e86eb2ba90e943a088721f8b7821cc8722554801,0x8af22b89ad21d495b2564958213884c0d2ca4a2124848051883f047411a045c312202c109101c306,0x2364bd64f3cace270cac20ec09ae4eb47ac32ac9a74298ca52ddc96a217895d0564b13,
  0x3cf23288bd22f08b222b48a9264088d2230888261d386299c832,0x23c04ba1da885020dca3220709162854914204c112,0x23c8de623948e426c4ab039b8c6d21b08562554b362490723,0xf507b121e087721bc96d116c92c048c518,0x23f09fb23bc1d827008bf22d86b522c07af2aa0e913e4085b216854124c483020bc32720948232084d20,0x866,0x5ffc3fc1fe43f507d07f20fc41d6074c3d107381cd13303cb07281c90f203c712e84b912dc4b60ed43ae2a841a0126c5980648590063c48e163038b062848916184850e1038305c856f05b416c15a4664158c35728f093b,0x23ad1e733751da33648d423049ba22d88b522c88ae2a44d8121e147741d8c6e29b4a6c2d4c8523120a472cdc13604d47272898a16144410c1018405200cb024005700,
  0x9fc33ecffa27e48f823d09f123bcaee27b48ec233c9a021f487c0dec9622184834247010f,0x8e722d08a5229089811f084a306c117,0x9df2764cd72f548c927188c5270c8c2264488a24a0827243080a,0x2b88add26f488c0e2485e20c081d,0xbf823d8bac,0xaee,0x7f01fa13e41f81fc81ee2780bdf07741db17641d71b405cf07385cc2278a9c06508934618c851e1097b21b0a6b158055f0568158194874f053864a1d25448251c34124f813b04e862e049862524916235888a21488011f046c1191858114044c4121c3830d,0xafc23e48d22f44bd026d035c256c84224fcb3e20dc92f208cb18345c91528508132418303,
  0x8f3236c8b82930b3f40f8922248071f20548142c4ce12,0x8cc22e48b62464915,0x8f8171889521fc97e2dd0a7225c497005b43671d98805,0x37909da3b649c726f889b2630d6f217895d196010e,0x9cd43309b226c49b021c48652590960246080c2420906,0x2250942210492e,0x8ee2788bda33649b526a49a8269cb96363888d3220867219883810d462e189c326107c717,0x8ba222c97a21a09652590b63258882c287ca1e,
  0x27808db2b691a031bc9622550a4620a8c1f287891d,0x23f88e0237c9de2a84a8b21f486c2188a18,0x27c89c12300abc2ab09944e34c8c262ca8a2604e8021f897d21e817111c016f19b454c,0xbd72f588d032b4c992260b7a291c946,0x23d8aef23b49e0237c8de2300b9e2a54a94224ca921148800,0x23c48b0221c866,0x2b80954294c83a,0xff4ce72f98ae53b908b422cc8b22ab48ab229c8a12280e9f327889d264087820f8a3a24e45311ca0414,
  0x11f52fd08ee236c8d42b48ad0273c5c529dc87221c0a6e24c092d20b0802,0x3d1233c4af225c34e253493d24948242088a212480816,0x9bf2a4086f218085c254894c24c0927,0xaf62fc0bef275088f2160a572158350205c916,0xaf83788dd237449b622b89ad26088812e0103224c483020bca0a,0x26b4a972a58a952124848211c9452494b232088a112440a01,0x8fc23ec9f827c4ef067bd0ee2b7c3cf12d548642147552128a49,0x23b8fed57b0beb23301b5227466c21ac85f2178d5d213cb4030fca3e2078814304c812,
  0x23dc9d92b48ed0273c887221868421dca2f34b8a2a20a491b,0x23f0aeb0fa88c326b0a7c21b494c2914a443d0c83a2ca8a2928a09272468a08,0xaf817081a429e496f21b8168214494a30e0c3720d8827289881f2c4080f2c3490a,0x23e4bf82fdc9d92f609c022f0daa52a4da81a1c8842e0d38221c8a6529912632988961157881a,0x2fbc9ee23b48ec2f441cd42b089205fca63217cd5d2570b4020a4b28249c826205090c242c808,0x2f08b93,0x7f4bb722d88b5227889a2a50a934248a9125b4868289cb252890823,0x5d82350dac26ac9aa269888e263497a25ccc722188951313c84c04c43274c44f0c582cc0a,
  0x22d4d913240c8d2e30a8b2e2488829c096f25b8969214883a2ce4a38,0x2b2cbc8271c8b426c89b1267ce9d427019a21d8961256c958054c34e20c032e20a8b252490c172c58815,0x8f41ba08a7269449d2db886b31a8a69254094e253484c2c70d1a,0xcff23f8bfd27d4beb22d49b23a60d972a5899321f097b2de817520ac819,0x2bf4cec3bac9ea33548d422e0caf26b909f3a10c8320f4820,0x23e09e623049bd26f08952a44878219cb20,0x8d626d89b525fc87e0df086a,0x23909e323789dd270489c254cd3530c092c34acb2a249c120205c8162454814,
  0x1ba41e82380cde2afc4b2228898e25dc42b,0x27fc8fe23f48e327049b722d95b53ad08b32a9cba526908a3067496520ec83a2050b11,0xad42738ac82f1cbb232c48b02e3c98221c483724448063414d00,0x23d4ae55344ad02b3cab42e90995223ca88461da863a14a8421fc8612180a4731188162454a112c4080a3414e04,0xfc227048bc26ec8ad32b095d24d48343814804,0x9dd07608b231e887925a486634f0b3b,0x9d326ac8a62284b092c20807,0x2300b8f2238a8a21ec96320f4b3c20ecb39248c8122004800,
  0x8c922d08b22ec48b02e48a822d94863,0x8d9227cb85260486e35b486c2d7c823,0x8ce21e497725c887025bca4a2084b20287c91e,0x4fe13f48ef17b83ed0fb0aeb2f250c83a8c48b,0x1ff1bf04fa13e44f807dc4f607cc5f00fbc5ee17805db0f687cf07385cb0f284c713081be06901a306883a11680b9c166c3991e5c696223c68e163438c1a2ca8a06244860e1447b0de857705d417419cc66a0da4462157815c19205470d0c73b14e8339103c501,0xfecce733981e41b704d507505d10f407b71ad86b521bc80f1c34103,0x8f023b0ae71f941da2f2cbc306f44b81ed81b222c03af12b44ac12ac4a2067819b06684991e60197064c792124418f1e3418a061c584060448005f817811dc6720594464058c4621184358313c14e05301450d0c14014f843d04f053a10e05360cd453404c042f0cb810f103810d04306070c18505,0x2b808df23789da3f64bd72b58caf329c8982e5c99606348632588a61217ca5e1568452193483a,
  0x27bc3e2233c8c222e8aa72e8099f2274a2b,0x8d326488762568946,0x8fe3ff4bfc2734cbd36f03b5267439c2640a8b22288792594a41250083e28f482c204c31220110022c04900,0x278c1d8133c5c512a89712500c242008801,0x23648d807145c216dc3b622a4d57255885521509530d44350,0xaf823dc8f62fd4bc923208c1253cc41290083d20f013a04d472f149c32504901230c8881c,0x27ec8f227c4cd4274c8d223289c92b0cdc223041a91638b6c21ac44324f8c3d28bca2e244c907,0x1fd2fac8d0072428d21dca592960a53294893420cc832,
  0x8f807208b626cc9b026b4bac2aacd94224cb8e22348672198f63218895b20b08092420304200c802,0x15d,0xaed27acaea334c8d22a8887e21c8a71259cb4f213881c2418805,0x88e21d4a6e21b086b20b881a,0x22f0a8a3e248882218857315894d24dd23628d4a34,0xbfd33e4af82fdc9f62f712cb2a8caa2222c97621d0912,0xce523908d122988a236848a01e6c99a2a5d2962254b5a24e4906,0x37749dc276c8c842ac9aa2ea49a4243890c,
  0x3368dd936d0db32ac888b28ac921208091f243090a3424908,0x8e8222c87c21ec97225c036f2ce42142038d0c,0xac92b04ac026fc8be26dc8b626d498c262cb852500e3e24f483c14d8531282c60a,0x8e62250a9321b4b6c217c80a,0x23e89f927b89ed23b09c627109c323088c122e81a1128079a2194a20,0x9f623cc8952574b3c28d89352460811,0x97f256082c28a8a04,0x9972208a7d21f087b,
  0x8cf2330ccb2b28aa72a94aa4328c59b166094424fca3e24e0c37,0x2b988ca32c89a62a9498e2e34f6a3da4868219ca4e205cd122038803,0x8fd23bc9ed27b07e72794be4137c1dd06f886c215892f28a09272854a11203c90c2828909,0x23a08d30e6cd952e4ca92264487b2154852,0x9c822cc8a726988162c48811,0x33f09bd2968a5925608572cb8b2d,0x8d1268484d,0x8e8276089f25a484e392c83f24f882e2464918245c80c,
  0x9be22ec8ba26308702590a4220acc2a48a49282820803,0x8ee17a4be8479c8e62794db326c83b02abca8225e0a77251cb463914b4428e953920e0917203550c302dd0a2824808,0x6b92288a9a224497829dc80b,0x2bfc9d733590d53750ad329f08742d4ca502134d472918f452894d23,0x9c422fc59c25e4d77213094b08948042805100,0x7fcaf42b9cade33741da33252ba26dc9b622ac98a2a10d71218ca45250883f246d0195460c17,0xbf023b89c22ee48ad46ad4aa,0x8df2f308b822d4cb422cc8a5267889d2dc88622584854,
  0x8e0277c6de2700cbf2ee4fa952a12a7210083f1460802,0x33b89ed2bac8ea33709da267489522488912e0087f2938a4d213084339089222081219205c90d,0x4c9266cb7e21d087225c485f216c1440cdc9260c908181808401,0x8ba26dc9b626d49b016a09974e50a93264898c222c93b20849102c3ca0e,0x8a511c086f2128f492d2084124fcc3d28f0922287c8162054a122c44c10203c10e,0x2b98bce33348cc26e89b92ae0835,0x9c827048c02afcd9a25ecc6e2188861291452b2ca0a272498825,0x23988d00f145ab2604b3320a8d2920a0520,
  0xafe33f49fc2bd48f323c8b7a2ddcc7621d4b6f31b496c,0x8e92f0c8c22af88bd2dc887029bca6c21ad236208cc02,0x8fd22d08b32688b7f20ac922,0x8d9530cbc22678f882e1ce8326088622150853312914925209122438409,0x9fa23dc9f623d4af322a88a92100836,0xca926a0ca72e44b8f21d4b7325c837125c091f,0x23fcefe23a09e027509982118a32286490b,0x8f62bd4b7c2940a4f2900b3f24d8e3520d0916,
  0x81c20649172414804,0x27f8da54a84fa0267c9492484920,0xbd82b2ccb63a74e992a6099720b88242084b11,0x9e40f5ce9b2668e90263c864313084b246c71a2408b00,0x27d48cc0f104ac22588902ce48382878b122044b10,0xcff2fe4af033bc9c127011b846dcab626d49ac26a88a83a9c9a6269418f061cc2a,0x9a4218843820a4a062004c00,0xafc23548ce2f308cb2724bc822d89b026b8ca82a9c88225d4b7431cc847,
  0x8ea22e48a821ac96a210093f24f8d2a44a4a282080d073c18a05,0xce023308c421e48782c8480a2c24908,0x27c8ae527908b022bc1a404fc939,0x17f023bc5e0235cad12f408b206c09a1260c88225b8e6d259c966297485c2964b58295cc56255485420b4913,0x9f233c48f023a49e823588b5266498825eca7a21b886d2db0c6b25a8338203900d,0x8f437c48da2340dcf23388a021d8a7421cc872255ce4e253482e28b082b20a8c09,0x27b09eb23988c717188be327499c2200b7f45f887d204080a,0x23c09d72314ab8260897d25f087b21b8865257c85531291492520b01,
  0x9ed33b08eb23648d4232cac72544802,0x7188ba22e08b7220c9822a0497321c8a69217485c20e48340c7410d,0x27f4af92bd4a6e,0x3e4c885,0x27d95f533d08e543808df224088a222088705fca4e2cdc92c3cac820,0x8fb43988e50f8c9d12740bc32b089c112d01a3261488425ac84c212c9372cb082b2ca8b18,0x8ff33208a9216c85424fc93d24c883120488092420907,0xafd23f0bc62314a9f3270895205c102,
  0x23508c622fca9922608972598a64318c80a2418805,0x8a236847a0227889235e887921b8a6d21b0823,0x9fb279c9d82354ad4272cdc94f208c723188562844910,0x2fc4bde23748dc22fc86b21a4e672198e0b2c28808,0xaf823508b2228089f45f8b7d2530b4a2518b452910a1d,0x8db22f08ba36a08a73250b8a2a1c87b25e48572140a4e,0x8dd2b70fdb27014bf52e88ae2285198265c81d,0x9ba18d8a340ccc9190c603135848811,
  0x27bccee23b48e62394cd12340839,0x8f1230483420ccb30247c80c,0x8ff27f8ad93ed0ab32ebc84f311c841210083f,0xbfd23e0af73f8c8e22340d3d24f0a02,0x9a7228088b260490e,0x8973230c8b221898525e4c63251c92f,0x23988e5233c8822a04d8025fc829209ca26247481c286cd05,0xa8f2638a6b2da886921a096738e8d1c,
  0x23ec8e82394cd02f348cc2200879208c8222884806,0x85c2530c45,0x89525c49672174b56,0x7e01f707d41f413cc3f21bb86ed26c8f9e1a1c86624fc935,0x8a3320cd7929e0b5b2968859255885321189412d00b3e10f053318bc42904905221084316102c506,0x2be81db23088b52ed0ab306743941e3c83620c4830,0x23d0b9b2664a96265487b25d0a73,0x2320a9a25dc94320cc825207481c,
  0x13989b046bc8834e08d39,0x8e526d8baa1ea49132848a11,0x9d726cc9b229488512140a49,0x23dc8f62760bca23249bc22ecead263088b21d087235c096f29288492920423048841d04601161048311182c900,0x23908e127248c22304695260087c2058315,0x5ff0fec9ba22c8897,0x27f01f222f49bc2210b8221f883e20a0921204480f203080b041c505040c402,0x9bb26e889f227888320fc918285c815,
  0x22f0a4d2120d422504b402cfcb3e,0x8e92b9c8e02f7c8de23049bf26d89b52e84b9e4a6ca7915a4f593d60953414894328b0e2b3ca912920a0809,0x8ff43f88fd23e0af72af08bb22cccb222ad3aa2610881214c83220c43222c78f112c40c0f2028d09,0x37d89f42f908e32388ad02b08ac036fc9b33ec89b121b496b0d8495d2d50c4e293464320308062014800,0x9e022f48b92ae0ab42ac45952214884216485524249072818a05,0x23e08f723ac9ea23a08e72f38ac22f04fc0227c89e2a08a812a0084f211cb4524fc115044c50b,0x2384ac621a08582154954,0x9fc270909b2e68f5b4164e58295c8482060916204880c242cb092020a07,
  0x8f127b08e727348ca2310ac33b088c122d89b52ad089e2a58a74298cc532148947,0x8cb23008bf26f08bb06e05a7329489f327899d2240c8f2e38f692550b532148828207461c2854b00,0xdfb27e87f92648a912611783217c853214834820dcb352cd0911,0x27dc8f623d49e72364eb13ac08af226488b2ddcb7621d48572d58b4e2534b3e3cf4b3c04e8904,0x2bb08eb43a90e927a08b222c488529dca732124812,0x9f52bac8c32f088b322c8a8b2194958210cc192c6080a,0x23ac9ea3740aa42670c9a2a603962494824047011a,0x2398a97222087c2928831207081b,
  0x23288b022bd0ae26b497034ed03a2018904440c8022804300,0x27d89ed43acbea2fa49d022c48a0227c878254ce51,0x23b88e32728c7825bcc6e296494424c4830206881920288083c1d806,0x8ff25e494e2124a20,0x23e89d827149c452e49b826dc8b626d01a221b8d6c34b0c2b2844904,0x23889d022a4a912240c8e26148802978801,0x8f727c57f01b6c8d5234d7d2a3448d026f0bbb2ee89b90ee0aa9287c81e,0x2ee48b826a49a8229ce7d21f0857207881d2870806,
  0x227c88d0e3098b29f49792de086a,0x8d42e7c89d2490a19286080c,0x2394be323448bf22f44b9226887f,0x23588d52e94997265899520e8904,0x8f327b50ec23ac8ea07a04dc07043bb,0xf303cb39a8d51214084f20b092a2494824205080c200d302,0xbd72f348cb227099b223c88e21fc85a2014803,0xbfd23e89f92bc8df12bc08a82288da0267c43b,
  0x8c5230483620c0a2f2cb892d28a8a13,0x27f0cfa37e4af82270a9221a8a34,0x9ef23b89ed269c889221c986261486931889612d4495028f080c,0x23f01f723a04e127788dd1f6c8a021f4a7865dcb45211093f20f883830d893528d0825,0x27f48fc232c8ba26c08a72a60b922a2086e3db4b6c29ac15b20d88352444810,0x8fe2bf48a3226c99221e097725c89602131128249cd1d205c916,0x11df2f78aca2b248c53f10bc337089c12300fb23eb8ead32b09ab22a8da929b886d294c90a,0x8d22268a7f21f8a6b21a893a20c8804,
  0x8ff2738acd2730ab536d08a920708172824808,0x9ff2340bcf33388ac22989a52a64b9526488522d00e3e30f4b3c,0x23ecff52f5899b226488525fc37521b093c2074a192060910,0x23b07d1231488d222c88a222494e20e4338,0x2330acb22b0aab32a889f221cb8420ccc2d,0x8ea238c9e0237c9d32f489d12670a9a258495a2164a58214483920a491b,0x33ec8f637c0aef2770cda43649d63b54ad437413cf3738ecd2b309cb2328987221888521a833d,0xaf223c4aec26c8db0468ce9a3a64d9835f887a21588552550c4c2928946511494420e8f392030d092820802,
  0x9f727d88f523848dd2370adb27688b70df0b4e2134c3d2cf0d3b,0x23f09fb27d4af4276ceda2f64ad8235ca66218864524b492920a06272c28909,0x8da2b3c9ce2734acc0e9487725d4f6c3da8b6925a085320689162054814,0x23848e00f649d821d487321c481920348022004900,0x7f71f98bc723188c52b0c7b22e04b7d21f087a35e4978,0x23748db135537529cca2b20a841c2c34300,0x239cbe52b8c9de4b749dc3b449cf2720ac722ac99926588882610d7d25f097621d496d2110a42,0xaeb2f58ecd23309ad21d096f2d4c852202c80a,
  0x27d0edd211894504e0511,0x23fc9fe2bf41fa33a8ee933a08b922b4ba92e30f8b257435c216ce332064818,0x8c823148ac267c89e223883a,0x9f527a8ae8239cae60e8c975,0x8fe2374bdc236c8d41f1c8ae32b48ac2a5c8962144a50213c84b20d4834,0x3ce23188c226a8ba622948842a0913e28f4a3c,0x23c4cec27a48df2b409ca2668b972258a592104c3f28f8a18,0xbfd231067c25cc955255123028bc81b,
  0x2bd48f42bb8fed27b0ceb27a8854214c851210c841210090a,0x27988e527908bd2ae88b822cc9a72a3098a2050913204880a,0x9f627d48d31b489612578a5d288081f2478b1d2470813,0x27cc9b822c89b13294aa42a4898d3a3098b2e2098721a493820dc830,0x27c0ad92f608ce26f81b34aaca870d44825,0x9e627949ae055480b,0xbdf37788bd22c88422ca0a27,0x2bf0afb23e88e522d8ab52e7899d267089b066437f,
  0x23ec8ab268c894224cb8025f8a7d21f08412100824,0x2ab0976214484e213484c20f483a0498a0d,0x27d89e1277c8de23749c226108822204a8021fc17b,0x8ff23cc9ba22bcaae26a08a72694813,0xae22384864210083f,0x2fe887d257885d,0x23f88fd23ec1f613983e327203c1,0x23b48c42688a86219496445649582534f152050d13,
  0x8da2364ad022d48b422cc8b104d0725,0x19b1e3c860,0x23f08f933dcbe923008aa0e948a4228888925e48702199464458c834,0x8b4226899922251763dc096f21b8902,0x9f827dc9f627d08cd232c8c4430c8c2,0x33e89f943dc8f62f748dc236c96625408432064e18245c803,0x227489c226c87031bc5622d78c5d217083c2cec82b,0x2becdf723608c9271c9ad09ecc752dd09682990b63258890c,
  0x278499f265498322088462d14a44210c93d20f080a,0x88029fc97221c4801,0x17f89ef2bb4bd627149bc4a909a32674195222d78a062418825dd67629d487445cca4d250cb3f28f8433,0x9ff23ec8e42ea48a4328089f224817e21dc9752d8d061218085f2578a282488b1e2444110,0x7b08dc23508d222d4ab4327099b2a04b8031f4c7c21ec87a2de0e4020bca2e20b4a00,0x22f889421ccc3b28e8813,0x2308dc12ee08b628e893724d0a30,0x2bd89f52fd0cf327848c026c88b12ea098c3628843,
  0x3f01bac8c80f189aa22a489c226d194122496335806516ca0a27209881a2424807,0xdfb43588b922d4b913e2198722188851020101,0x236487f25f8859156084124fc93e2470a1a2464903,0x8eb23848e02378cd42638a4d44b551d304120f2c38809,0x9f527ccae9239c8da235cad627548d42b1c8c623108ab2265097265481d2450908201c905,0x8fa2bc88f127c0adb2b689af36b09ab22a8e944598959253c80e,0x8ff2764cd8235c88c2e2c88a257c94a2924948251c846,0x23f88d63738ecd2b308a822889952250c91224096a,
  0x23248c42ae88a521c895a256493320948212480a03,0x8fd26e8ab2228cb8e262cb6e29b496c,0xeccbb22ec48b009d0b38241ca01,0x27fc9ec2fa08e622d08a5224cb822180807280c902,0x8b522bc979257494b21288492474804,0x2790ae3237889821b885b24bc82e2044a10,0x9d127409cf36f4abc22ec84928e4818,0x9e52784acb2a9c83e24e0808,
  0x9bb22e8ab92218a7325c8868217c9232088821,0x8cc2a4097e21f484520d092e28b482c30a9329,0x27885e127449c426a4a973658994224c16a,0x8fc23908c323048be22ac8992a5c87d25a0a58214cb492918843250884128c092f,0x2e44837,0x8f922dc8b436ccbac2eac8aa264c86e299896520e0a2c,0xaea23a4aa83e98b992a6097c25b086b297d25e2d74b5c2d6c85a,0x8d623508d226f4b7029bc84f213884d39148442090113,
  0x4d92b20ac727189c022fc18d25b486c516d15a3564451,0x23b08e12f78bdd27708d22b44cbf22d09b30ec86ad0630188061086228a4a28209c317,0x9e02b40dcf23048ba26e46b836dc9b6226cb9a2e60997263c88e0e08f8025fca7e29e49592150953214894c0528446,0x23cc9f12b689d95a20887360498021c8971206c8182c44810,0x9fa22ac9a8266499529e497221c435a2d0ca422904828209c924,0x4d621c49532c04300,0x16f423c883050bc82e301c8062414a04,0x27e8bf223b489721a4b68219cb1f207881d2c3c90d,
  0x27889ba22e45942a4cb922644967195c726,0x9fc2bdcaf647d51f427cc8f227c49db22b4aac2e7c85b211c52e2890822,0x27f88ef23ac1a82220b7a25b48533148148,0x23e48d4074c1ca0f1087e21f43722104800,0x8fc07dc8b526a48a8229c88f263488922146832a081720db034c,0x23fcba4328ca9a2a288882210e83219885325488512128b1e2c74c1c246c81a,0x27c48ef2f4c8d22314aac22ac9aa225898a21c845220a4a133430801,0x8e723908da3f649d82b5898e0544f4f2138b4620508132044910,
  0xbdc22d488925c0866219495d0d6ca5a2d38a4d,0x6f32bc8af12384bd22b41ccf4b38bcd2718ac52f10884257cf3924e0837,0x8ff37f8aed2b80cdf369c8a1267cc9c15dcb57306c81a2058a152c50313,0x2bdc8dc17548b1220893f2064a182008b01,0x23f88fd23f0bfb3be89f923688d727408cf2f148b12e5c87e453494c14ccb212880f1f2478910,0x9ff23449af1ab89a32260393120c87331a494f353902d28b010a,0xadb3b4cad22efc1ad168089225cc77231c487020f093b2c0c8022404900,0x8ed23ac8d823348cc232c990223c96f299094f2538d3e24e88392058b15,
  0x27ccaf227c48de23748d549f137b29e8c6c2580d5f,0xede27749dc1a908a25e84ea02e24a882a1c864255013604d0330186010c,0x1d70710a9625bca5c416c94c292c916,0xbfe26e88a5220887b25e487129c096f29b815124a8a0d,0xaff2b808bd22348602d7c65e0568857214092a307881d205880d3030a0b,0x2ae0874217895d28e4805,0xaf423a48c722f0dbb329cba62690ba32e88a61311ca3a,0x231c89b2e4487821a0a12,
  0x276c9d4271499f2278887219085f0d78a5d217085b,0x23889bd0660a8d298095b2168a592490805,0x61cb6b25a8b3f20f483b24e8c39204090f,0x1150824,0x23548c8231c8922db8a5230f0b3b30e4a38,0x5f026dc8b02abc9ae22b083a3088a00,0xbff23c41d326f48bc0ee85982dc487024e0d362068d0c242c908281c806,0x3d22290899264cb9105f0178215cc2d3834e00,
  0x8d427208a421e0b5a,0x2ba49cc4b2cfca26c92b132c05a506245820e046690da056118c851f2008801,0x8e127809ce2278b9d2e70b9b2250d932e4885b2564b583cbca2c2ca9029244c912,0x76487929e0b77157c85e2174817,0x27088c125bc869215465421484482900c3f2cf482314789032408801,0xef499f260c1820df083f20b4c13,0x8ff27d09d323488d123409c723188c52b1088922149532124c47251882f2cacc2a04a58142c4cc122444309,0xaec27acad633548972a5888825d487421b53662d94b592cd8835,
  0xae62334acc2f2c8ca23208b9124c58b25c136f251cb272c98d163430e0b2828b08,0x3fe2668873,0x23d49ae12a0886220c17a259414f2134a4b352904921208442cacb2a286cb1a3064b18205c916,0x2f88ae1266888c2218882399ca5f297885d21709570d58a552150929,0x27888d721a4868293094b20b482924a0927249880c2011d03,0x2b84be0226c89739889572154925,0x2bb48cb271886b31a08672564858215c8562154909,0x88e21c4a6e21a4868,
  0x8e0277d2de5f74bdb333c8b436ce8ae6eb49a94e58d9522288512940345491093e30f4a3c,0x2fec3e42384bd92b608cc1710bb522c4aa92e90993264538e223437a21d496d317c34e208ca1d2c70b1b,0xbf92378ad923609d70f3c3b926048800dfc97e2da8d4b2928949252053a20a492820988193824b082008301,0x23ec8f91fe08ce2334bcb23288af22b88aa22488912129049312084531106232c609122444a06,0x8e3231089a221881e386c91a,0x8ee17288c7530cabd52f10bb3ae1fb736d868e2dbca642d8c85d2d20e47,0x7e48e60794bcf268037d21d8875,0x8e613401c92aa88a9228819e2254994060887039bcb6e258c862250c83f4098925248d222348481d105c804,
  0x13fc8fa3bd0ced33a5be8239c8a32288ca0227c67825c495c24c4830,0x8fd2bf08f223c4dec2b848e0237c8dc0f64acc22acd9b266899425c8c710dc0a6e314484d0d3014b0d1884138e4d362454400,0xcbc2aecbb9228c1a225747590d6013e,0x27e4cf82bdcaf217008b32260897265094024a0927105470b,0x27d88e123808b022b086c1940847250894120fc83e201ca062014c04,0x23a88d526a8a962254846,0x2fc88f121e48532090815,0x23d48d02b3cacd2b301bc2edcbb636a8ba93aa0aa725f097b2110a4220c8a2c20a8814,
  0x9d9235c8c32b08dc12f00abf2a2c88a2198861258085f,0x9c62b149c40e9087921cc86b058895d193944c2510b3820dca23,0xbd71b58bc22a4909122281822518f452110e3d2054c132048806,0x8f833b8ae32264997263c98e263485a292083730d892d30b0a2b0ca8b22,0x8d623303c220948232428908,0x8882218a8431588532148130,0x2ff48fb23c0aef2190a5f2148a51,0x9c82f10990223880d241c905,
  0x27f09f247c48ef2708cbf26e888b,0x9e72b449d023309c326fc86f21a4c53292433a,0x23048c022f88b726d88b422c88af2ab8851,0x23b09eb27a0adf229498e21f487c392484824b0826208031f247090b4424c063415104,0x9f923e05e0232089d463ca8e2234a7225c487021bc521,0x8b9221c82d2070a1b3468819201c806,0x9e7227099b2a1098320dc92b,0x8e0273c8c5230c9b922e0eb72ed88b13ab48a4225497c21ec87a39e487725d887521d0a4420ec838,
  0x8f52ad8ab522d09a1268117c251c84020c482f20b881c2054808,0x8a7211483920e081b2064818,0xbcf06f0999226087725888612d80b5f194064f212081e,0x26ac8a726849a025689492104401,0x8f229d886d2178857215885520bc92e24548142828809,0x87e,0x17c215043a,0x8e82378cd73f58ed5270c6ba2e90c7729d937541d0d7321c8860356cc5a,
  0x8fa27e49e10f689d72b54dd45b4c8d226dcc9829d086415618574958e55204080f,0x23ac9dd2f708d32ec4bb02ebcf8405f047b05e817915c483e2070817,0x8e8239c8e42b8c8d52350bb642d4bb422a8a5c296c82d3098925,0x8e20f708ac2658895221c9841960a0e,0x23f8afd23f06f222e0c86261487021bc96a21a45601148c232850805,0x23f8afd07f08dd3b40bcf3b08ac13e6c8932e3088b220c88229e0b7725d887521d017320c081a2064a08201c802,0xaf227bc1eb2accab22ac08ae2a0087f05f0a4028e9039309021c5060b17,0x23f48a12270895265088c262c38706188781d8095e296c85a413c84e,
  0x27b4bec2bac7ea2744dbe2ef4abc26ecca1228099f26789972234860213c9492914801,0x27fcbfe2fb48e9230c8a62a3ca5c,0xaf0216c9482900a3f2050807,0x8e123788dd272c1b72504540,0x2ff88fd229c8a6229075028ec93720d8b2f,0x9d82b348cc22a8a762dd54740d688502d3c4482cf4821348081f243cc0c202c80a,0x27c08ef27909e32764ac226fca9925dc86d25a885224e8b3720a08151004400,0x27748bb22508932618a84259c9662d94830,
  0x23d0a552550a530540829,0x862310480f2038903,0x1ef25cca670cc491928603160c308032008801,0x23ac5e40e10d83260883028bca1f207811d2470a1b2454108,0x9e723349cc232c3ad228099f467899d227099b25910562554b542114b3220c411a,0x2748ba932988552550804,0x22d89ad26a88a92a3898d2e18800,0x27b49d42318fc126dc9a52290888221ca85261097925d49742060910203c80e,
  0x9f523948dd53049c02058a15,0x23888de2b689b82a7d09e2674b7f41f097b2514d3f24f083b40e883920bc819,0xbf53fd08e827848e026bc85d297095a2164a56,0x2ffccfe3fdcaf627d4af31784cda37648a721d487321c8855294885124bcb2e24b491d283890b,0x2b5c8c312f08aa2e88b6d21b0a6935a09672198e3334b892d205c8132424900,0xbfe23d4b9a2664f94224c967219884b20a8c215c80901,0x8f027bc9df2994915,0x8e24f81adf2f488d1233893130c0928,
  0x2bc88e32328bbe26e4daf3ab88ad2284c9c22590952250b8a2624483060447d21586551514a4020d08223084800,0xfa48c3229499422490914640d8f2e3884c252cd0f,0x22b48aa1298a9726549562d4493720c081c245890e3c34c0c2c0cc02,0x4fa27d0898256cb42,0x27cc8f20fbc8de23303c0223ca8e21b88693198a64398c45c212094020fc129308111b30693192860b17,0x23a89e8279c9d327049c02efcdbc2eec9ba22e448721d8172,0x9ef26888a12244890122086504c0824208cc1a3864b18200ca02,0x8dd2340aca3f24cc8271cac14a9cca6212081f205c8163054814,
  0x2fbc3ac0e1c98235ed07a25e4a3624d093328c4828308ca22,0x8b522d0a9a3658e953e50993064015924cc932,0x8fc27d11f326bc8ae26ac89b2618b852e1084a20e0c3044bd52e2cb4b0d,0x7e88ea2ba11e42f8cae223249c723043c02ab50ac254414c28dc92b24a49282095115244ca122804800,0x23685cd272c8ca0f249a42668898260086e2d68359316082d243c909,0x23949e13368ed8335c1d607248c1366cc9a226493a,0x8fb06ec9992660994220cc810ddc96f21b8d5a21649572838b0d2430d0b,0x8ee3b30acb1f28bc922d01ac0e8069115e835020d8a3420cc93230c41280c94800,
  0x8fb07e88f02f7cbde3f70ac92a8c6a22a756952e5089315fc57e1184a59296083040b492c2074812,0x8dd22d08ae3ab01a7265897c45ec67a0de49782d5095314f413a,0x23589b122c0ca52e8c84920cca2f20b89262044a102c3880d,0x9fe239cacd2254894160437d21e497825d894e1534917243c90e2424400,0x8e927803df2b70adb33688d90f088bb56a49a826988a52a64f98265c83a5474a1c,0x1be4b9e2674811,0x17d41ee337c9de2b748c13e94aa4228c8a22284a42210494028a8915,0x8ed0f943b0220097f21bc56d1d7435a4164958211083a2498c232c889213c80610,
  0x8ca327d26b21a882d0c7101b2024802,0x9f023bc8ed23b088d21b116b21a8968219c864214091c,0x9be22809972a588834608c812600e7d49f0d7b059495a050083958c4d30,0xcfe07d4be42788de136b4ba72e958a24258d95210c93720b882d2090922,0x8ec23acaea2ee8ab622d49a946a0da721f8a7a59e4a782048804,0x374c8cf26ec9b52010803,0x23c48ed27b0ae6217085b2944a502538b4d3130b4a20a48221884c18305cb01,0x3e2237d1de23748b222c49ad254ca522940c4f2cc8831,
  0x9e0230c87521cc960211cb452d10d43250883520d0b16,0x23b4be8237c8c422a48a222849a021b894d2130945208cb08,0xbfe27f49e82b9cae027650d8335c9d60f30aa4266482c,0x8ec27acad0233c8c422d4ab422949a42a8c89626549942e4ca921d7cb3f2cf8b3d30f090d,0x23f88fc23ec3f1236c9da33649d82a3888d29bc93c,0x22ec8852a10a8025fc87e25f4876,0x23b08e62790ae323749db2640c7c25dc81a,0x229489e0df894721109422904c40,
  0x9fe33f4ef32bc89d522d48ac2a908a32688d982e5c896223488a29d0a732dc8c24,0x67c4af02628886221088329dc87620f0a29245480a,0x37fc8fe23f49da2f048bf223888c25c8a71258095f2178b3c3420c07,0x8ff235c8b92680a99222c8882a1c8452110843,0x79897421cc8693d8c962214c84b2cfca3d2040a072c04b00,0xb9f267489c225cb6d15b0a51214091b,0x1e522fcabe22988a522908a3214c93624d482c20ac82a,0x26f89972258a922644990223c828,
  0x2a7c89e265084e210083220a8913,0x8de2498825,0x8e923908e22b84aa73698fa542909a324e8a3930e0920247cc1e287481c,0x875317895d217085b2d0484020fc906,0x234c8c62af8abd1eec9b52e8cda2468488221c4b6b1148b2e04b4d1d207041a2c291093818d054811503,0xa872a18e8529c90712dc0b6f,0x9ed0fb0ae62390bbc36ecba32280b9f3278c9d3670846287481c,0x8c422f89b02a2497b29e0969297c95e357443e20a482020508092018904,
  0x9d626a187f29f897925e083b28d8806,0xad42348ab62ad4bb422409823db896d35b08532c68808,0xbf323c88f1228089f327499c2a6ca652160c3e24f4a26208c91a3c64b18,0x8982628885212c83b28e8921,0x866098895f2578b5d2568b59216094320f4a3320c8831,0xff82bb53ec12f865520cc8322070806,0x2fec3f927bc8ee2f948e13b651d80eec8b222a12a73a9889c2a6cb9a215ca4b29288412d0083f2828909,0x27748d307348c41b0098b2228a892a14984,
  0x17581d4230487d35c096f29989452c44a10203c508,0x9ff2b60cd72b208c42b0c87e21b886a2da4b5e2574f5620283095820d072c08b01,0x8eb27a88dd2f6cdda2b5d5d637549a1227489b21d8a7421ccd7031bc8442468c00,0x2b749ca2b248b83edc87f31f487c212c92e04793112c40b0c,0x5ee22bc9652d08902,0xbd32b48bc62efcab626d48ad42b0aab129ca7c3590162118415724b08192460a135048a11,0xae92fa0ae723308c8221cd852610a7b2194d6420c4829,0x1f013bc1d927408cd27311cb27288bc22ec9ac2a3c882,
  0x9da26d889a2254f942a4ca893604b8025c0a6f21b886d214c84f21008340cc812a,0x2384ab52eb09ab25ec97829c91712dc0b573158f3938e0f372454b14304c912,0x23888df2378cdd07308b606284892120a2920449102434b0a,0x27c49b60e4c889262096c29ac9593d608562054805,0x8f02390bbf36f83bd22ec8b92ae08b732d8ab526d05aa265855e1514a3320c81211074513,0xbc627149c422d8cb526d0db336a8ea921e4871212084721188272498a252058914,0x4fb2320dc722cc8ab224088e3200c54314cb52314484224f4a3c,0x4bb49ec2b84fdd2734bcc2328fa43a8c16d21048172058815,
  0x23cc8a22a84f99223c88e0630b6f258c94b392433b2058100,0x2314cba26e4cb822c48b039f0a6d21908622528d4920f883d30e493640d48272098c25,0xad327488b2222888121d4d7225b906d,0x1ffc8fe33f49cc3708ec13ab0aab32a88a92194160057c93e20f4316,0x23f88e42730bad26a88a9224887a31e4b6e29b534a212492f30b492928a0811244090f243080b200c802,0x2210a7d4df087041bcc67219816220f851c,0x23709d92b549d432f88bd22e48b326c89ac2aac18721cc818,0x2acc9ae068c9570d5493c0484a06,
  0x1ff27808df2b78edd237087b21c814510d482920a0824,0x9f423cc9e427348b71eccab24ac54ac3eac9aa0da8969118d262217d15e217494b29288462514918203890d,0xafe13ec8f233a8ae927809d433108bf26f49bc22eca5f214cc44450ca4230d0626,0xcc22abca7d209cd1f,0x9b02dc4855253894c24e0a152420807,0x2f6cbda1b0c8c21e893a12280b9f2104938,0x2be48ed4ba8ce92ba08a722988942e4c95120b4b172058d15,0x8b322c4aab2e5c8960a0097c29e867929cca7225c49700cc0a24248cd1e341c806,
  0x224488321fc807,0xadc376c9d9233c9c82b18b7121c0d6a2da49402cfcb3e,0x23e8ad12ed0ca60d8895d2154c3420c4e2920a0807,0x23948a522908a124e88392018805,0x8e022e08ab2e6ca9a22149842a0817705d0d5e294c84b291084020b882d20acf24608ca21,0xacd2f0cbb43ec89b129bcb5f3178a4128dcd3624d482e30a0a272484811,0x23708db264517a21dc876,0x2f98ab92adc8b626d48b221b4a6c418c958,
  0x8b426cc9a52a90ba32e8895a2858806,0x8ff2768dd83b5c9d62a95197,0x8e123808ae26b49ac22ac693164897529d0873219516428d093328c8a28409c826347c812,0x275098a22247881a1ca5f,0x8ea27a09e707709d92b5c8aa2aa498a1e24d88261c1862dd4b7425cca7225c490a,0x27588d523501a829cc93e14f482c2cacc1c,0xef82358dcd2224a84260cc822a0097f20e4b0d282c80a,0x27e4bf322d488320fc81e2818805,
  0x9fd23f08f24ef49852a009792de0a772100826,0x37f8cfd27f087421648580d5c9413100b3f20f882520609123024a08,0x10fa27e4896297485b3938815,0x9fe2ff08c42b00abb21e8974299c85f210093d2cf0839,0x8ee2794ace2f34895219486321848243c60912,0x27b43cf2b24cc8231cdc336d8cb522d01a22570a532148b51254094f2500939,0x138c4e223688c3268099a2e60a962e55194224c88e163083c,0xae317888e022a8ea9223887d21f10582cb082b,
  0x6e42e3c88e2a20985260416028e893420a8b292408901,0x37ec8ce332cac713008650d913633d88861,0x2f209ba2ee485d2570a5b21283432068b193060b17,0x3f607a8acd31d4874216c93334c483014bc425,0x23e0af73fd8bf53f912e306b8989211c137,0x23bc8d027317ba46e4eb82adca8b421ca862e1493f24f0a1f,0x2ff4fec37acbd333489d0333c88321d093650d4809,0x8fa3778cd3234888e2190862254895120ec834,
  0x37ec8e4238d0e22f84fe05358dd52b5086f210484020cc82d,0x9b226a09a52a6c89a2614884260c97631a896931588332068f19206030d,0x2794bda27643d82b5c8a9266898f3e38a8d2195064358c8332cacd2a2c94324,0x27545cd07286b6227499c223c372214c32f2048d092820907,0x7fd2bec9ed27b0ee52b908df27788b322acaa82e9d38c26148843488b21,0xbff33f8afc23ec8e40f8cae22a5c896225088635b0d6b25a81642150c4d2530e4b20f483c34b0b2b,0x8f323c89f1272caca12c4aa92aa09a71a248802450913244080f1018b04,0xcf727d88f423a89d4274c8bd21e0856284090b,
  0x231886d2570919,0x9ef2ba4ae82b9c9e02774cdc06f8fba22e09b02a8089a4260e92258085b216884d21309442d0c9153c2d0092c20807,0x8a42a8c9a22284c64218cb62298413b20dc835285c9162054806200c902,0x2330db12e848982a3498c222c97b2160a3820dc9252090900,0xeea2fa48cb22cdcb22ec4bad32991a54a90da32e04e7d217ca5c356c95a2118816,0x8e1237c8ae22b09ab36a8196217085a0d644550d5074020b482c2058a150c40800,0x88c2594c63257ca5c214c8523518845210cb35,0x8d827488d107401cf22ac9a60e508720dbca57294c851254082c2c98c2520648184430f0b,
  0xfac9ba22e08b722cc86f2488921286080d283080b,0x9e72338cc82f1c9c623148bf228089d3e50e933a4887b212883d24ece2730488052c0cb02,0x23f88cd27308cb266487a25e48622d7ca5e2150a53214094e293494c20e8811243880c,0x9d42b0c9bf26f8bbd218c949252093a20e4901,0x8df2f649d82b349c933209c7226085b214c85120d49340c9ca0d3c30e0b2c28909,0x27ac8ea2b248a52264b90263c867215934e,0x9f423549d323488cc3328aaf24c0a2f2088817,0x99726589932e48834244890e243080b,
  0x2f5cbd4274c8d2241c806,0x22fc8bc26ec8ba22e48b8222088720f483728d4806,0x27d48e727988d91af88ad264c99225f0a7b053084024f8b3c,0x268c87c25a0b422090a124444810,0x11f926fc8be269488f29fc954214c84a3524a3328c0a192060817,0x8bc22e48b822ac8a80e9caa626608972094924,0x23f88fa23c8af127c09ef26dc9b621c0a68299c9562d4864c243480b,0x8ea2254a8a218ce61255ca52212083d,
  0x27d49db275cad62b24cc84b1ccc62b149c4224886f2850e13,0x23bc8e42ae49b82648c912e3487b39e917941e0a77396092824688192448b11204090f,0xaf223c48f037b08eb2fa487d3120a4720d8a353cbcd2e2034807,0x8c92204880216094a2524a4820f4a3c3ce092a,0x8fb23e83e92ee08b70a3097a39e4868399ca664d948640d60a0d,0x8e927908cc227ca892220d872a18e613980818,0x9e923745cb2b201c306fc4bd06f08b1325c595065098e2a20c8529a08672d14b44310c9422104828283c80e4014904,0x2ffc4e01754ed15b409ce2b348cc2b2c9ad2e6048a21a4a68699cc66,
  0x22c489125f017621a8d692da0a5331488512d20847202c80a,0x2ba09dc0f209ac229c9a62e49090263cc8e263485b250082a24a4928209ca04,0x27f8cfd2ff097421cc84a310843104a89092014b04,0x22d08b322c4b6621947423104f4020fc82124548142c4c912,0x8c322c0baf20e4926,0x8bc223888b24248062014804,0x21b495120f89113440a0c2c2c90a,0x23c4aef26e86aa264cd92224487321c8b7125c0b3820589132048910,
  0xad23b44ad021d88492518845205090e,0x230c8af2a5cc6b612c81d243c90e2c3480c,0x27f47ec27ac8cc24f883d,0x8d422d48b12aa08a72294883,0x3bcc8f2239c9d223448c922f89bd22e4db52ad09b3,0x267488c2228a66254c83e20a0822207081b,0x2f5c3d623548b62270a8921b4a6b2da886928d4b17204ca052004300,0xae02f309c02684a8a21b08612180b502cf0e3b20e8828,
  0x8e4338c8e223588a1225894620f492f20b88153410903,0x8f9275c9a6262498824f49092020c070c18805,0x27c49f01fbc8ee2b688d923609c82f08fc042fc9be069c895220c87c21ed07a29e4b4c352c84a,0x2acc8b0220c97b21b4b6a31a4c650cd0310,0x9d62350ca5329099d2a20866058c823,0x22c08aa2428800,0x2354ad0273c8cd226498721fca7d29c0a6e299c95621548452d04b3d2cf0b28249d1124c44910,0x27f8884220c85e20eca3a2ce480c,
  0xae627948e32b88ad923603d725909512094b06,0xbfe23f4bef27b88e021fc96c20d883120c082c20a8803,0x8f217ac3dd22a09a722088512494824208c903,0x2378ab72a88a993260a592960f57215844c14cc807,0x9e427748dc2f6c98205f4c6b217890c,0x23a88d1222888925d4873204080f,0x2384cde2f748c723088c13498b1f,0x89c224c8922244a8129c8b652990963218880c2018902,
  0x27e43f82bdc9f627d45d12094b232088821,0x2748acf26f88bd22f08a1224ca8121e897621d485e217083d30a0e0f3424808,0x9f723d03f321948642188801,0x27888ca2b248bf2278a9d20dc91c206c81a,0x27788dd27708cd232cac8229888f2220887221897c254ce52204080f2018901,0x23b48e5232c1bb26ac9a22d54829,0x234c9bc2aec8952228a8620ac82a,0x3f32374a3c209010a,
  0x263c88a0ce481e2054106,0x5f907cc3cf25ac96a,0x8f147758d60eb4aa92698ba52e8c8a2268047c,0x2f909db2b54ed40e7c18635c497045bc86d49b086b19a883b10a0913,0x14fe2ff48f82bdcbbf327899d22248872204854210083b24e8838,0x7f88be2230886254c92920a0f254c8ca222010f00,0xbdf23789b5229c3a6222484b28f0a36,0x1bfc8ef1b8cae21b512d32348cd127409cf2adc9b61e7c4922118939204c812,
  0x9da2b40aca2300cbf2af88b42accdb2215c8562544a4b252883520d093328c8c314c48a11,0x3fd23a4ad927508d323316c927209c42f0d4c212e4a9a4e3d28e3e3488c2070810,0x23589d216d0b74317085b216842d2088821208080b1420106,0x23908b922d48b416b097721cc96d29b083030bc92e,0x8f823b08eb23409c12288f9c2a6c99a296494f2938a4d2530b10203cb0e,0x8ce2ec8ab1229499e22748312cb492c20ac40f,0x6f617d08e323888cd2b20ac717105c122d89b52ac8ab1229c8a4268cca2223038b21a485f21543543540b4f5138949,0x4eb226c39225ec87a0dd864a14f8b2e244c8122024808,
  0x22d889f262c8880e18a8029fc97e39dc8352490b222484820207c81b0460107,0x270c9bf21c891f,0xbff23f8afd3be0bf726b4a963634c8c35ecc7a2d6c85a2930827,0x8f127109c22a989a526843a025e04602944b4020fc93e0c94c0a2824b00,0x237c8b922a4b412090915,0xaf5236c9ce25f0a7a21d0873216883d24ec9193048a11244090e,0x1cf22dc8b62268899266087025648542928a494d20847,0x9df233c9ce2ae4cb822dca8f21508530d488242468e193c6030c,
  0x8f423cc8f123c0adc228089f226c8972174932,0x8a0267c8762088821247c81e,0x7f89552414904,0x26188822e0417d3c20c063c14303,0xafb37d0ff3237cadb234d1ce2f34887,0x9a922a0856251c84624c0809,0x27bcfee237c8de225098d2de8a7825b0b672998c4330d0c3350c8a312068a072418805,0x23a49e81f9c8c827088c146f489c326c99a221c48021d097321c083f24c09282078817244c912,
  0x234c8c62b148c422e09b722d88a1326ca9a2e651984d60e572d58955109080c,0x8f127b099429ec87a2178853393494c21210162854409,0xaa220d483420b092b20a9425,0x9ff0fc8ad5227cc7521d0b613154b4e2120a44480c900,0x2394ae41f8c8ca2ae4bb72ed87b4218895f114081320208073018a05,0x22e88b822dc8271474615,0x8b72220886221483f,0xb9b2240c8d263038b222887329ac96a20d090d2c24908,
  0x22e4aa620e083220c092f548cb22208481e,0x3852610851213884c2d2c84a3d24c482d1ca462448811,0xba621f43622120c3d20f093520d0a33208031f2c78a1d,0x2298809,0x2f808de0f7487521d095020289092820807,0x23888e1223c88e21ec87629d4b742488921288101e3074800,0x8e121cc86d2178b58315c956,0x7e48e927349712984860217c94f213883d24e093524d0b2d30b0a2b2c3480c,
  0x27008bf26c08af2ab88992a38c8d25d084e24d8a350cd09331cc832a,0x1e407888c40e94a8641a08632588b612580e3620d4d262c84b1a2c64908301c606,0x9f027b88ed23949e22384bde2b74adc276ccc93714bc32b0889f227886a3540b4f20f8b1d2c70b1b,0x1e30f747b622581910e30889222078121f087a2ddca762dd4a74253884d243880d,0x23688b122a4aa8329c9a621c487021b086a2da483a209c124048831f046c11a0458606,0x23989e5274c8b5229c18e0e2497b29d0e7325c8835,0x27688d921ac9572158128,0x8e727608be268498a2220987220c381,
  0x2bb0be62394be436cc8b22e9cea02e7c99e227499c0d641582464807,0x26b8ca32a88ca1261ca853610a533944850203490a,0x23988c22b048b62690a8f3638b8d2e30b812e0086f21b8b6d35a0f64358ce621984a0d,0x8f427cc9f227c48be2df837d205c909,0x9e72b888cb2b248c826b0aa4228ca8521f89222454a14244c20d,0x2238c0d,0x3fd4af40f4c99d2670b6c,0x23fc8bb22c49ab2298ba52a9087621aca6a35a4868293c82a2884c01,
  0x9a52690876258886120d8834,0x9d4232c8992260884220c8822550853254894d206c415,0x4244890221087c29bc83e,0x23b88ad2670896225497a2990862212ca2c349c6262490117,0x36e08a4368c8a24640c8f34c062f,0x8b1269ca9f21d887505bc343,0x23749882218c842e0c8582514c43,0x2294a8c2e18860217ca3b28e8815,
  0x8c22ab489f1260384160c47c157c72b,0x23408cc2728db846dd8b536d0db32ac8a06,0x1fda07646b94ac19af36b8bad222888305f887925c48702158a5121412182458510,0x8ed0f5c8c41f0c9c22a4018e221ca86221448121f887c219c8622568953294813b24d08262494c18305c916044c103,0x23fc9fa53a0be733988e52388acd26f0abb2ae88662184a5c216c83920b4128244090f2038a0d,0x9d223448d0233c8cd2314ec43f0c8942130a1f2448800,0x3c72b184be26bccae2ab489b2668d98225ca964dbcc6d29b016b25248452510c3828dc92a,0x8f83384add13403c406ac96c0d2c9232c88a21,
  0x8ff276c8da335c8d32744eb92ae099a2e64e982a5c892258085a253c84e2d2c9492120a43050453f,0xff08ed22f88bb2eb09aa1ea48a81a7c1610d7415320ac82a207811d,0x8f22fb89ed235ca7e21f487c29e487721b0f6a2da43622048108,0x3ed23008be2ae09b722d89993250d93224887835d8e7451cca7229c48632d88c452d109132424808,0x6e022e08a61664a4024f013018a01260c34800,0x2ff89c522b4eac215c854254c9462064809,0x23d08f32fbc89521e4a7705d596b216c35a2108828209cb1a,0x8fe2e90fa32284a7704f033b20e893820dca3624bca2e24b0c194460a07,
  0x27e4af827788dc20e482b2080d1f247851b,0x27dc9d62348bd12b3ccce22ec89e2a64898225c88121dcc7649d4874159484320ac80e2804900,0x8f322e8d9b2a68a64218c95a29549544d4cc5224d4934209510a,0x7d03ec22a0ca7229887d21f0b7821dc57038b0d242014a03,0x2bf88f823cc9f223c49d12338dc23304eb13ec08ad26a888e117883824809162050806,0x9c932f8bbd228cb8f22288602158a5528dc82c242cb0a,0x23f08c02ac48a0325ce960640e8b2a288842a0ca820dfc97e,0x23488c92f188c523104ad225087e25f487b2184a5f250ca423d00e3f2469111,
  0x23449cd3b0d1c22304aa82e84ba01a3487d29f0d7b2dd4b7425cca602544943210481e30610172034804,0xbdf2778dd91f60a9d227087721d483520d0933249c826,0x23703db21a083c,0x88b,0x9b52684a8521f495a296485824c88311cc09192054a082814903,0x2fec9fa22b8d9821c8862217c828,0x8fc27b8ae5232889a2a608973a38b8b262885e255cb562090a222084a022804800,0x27383982a2887129c0c61398085f0d74902,
  0x8c032e499a2e4484524f08302ca0a272054c14284c812,0x8b22ac489e05cc83d28b482c20ac326049450d,0x236c8b526c896a49a4830208ce22208081b,0x26bc88021c494124c483020bc808,0x8f923bc9d32234a8c222d0892220810202c9062014803,0x3fecad746d816e24b882d,0x8c91b08104,0x15f117815d057075515506512124148111c54504bc423047c71a0464118045c40d]

private def searchRank (word offset : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if hi ≤ lo then 0 else
      let m := (lo+hi)/2
      let entry := (word >>> (14*m)) % 16384
      let key := entry % 256
      if offset=key then entry/256
      else if key<offset then searchRank word offset fuel (m+1) hi
      else searchRank word offset fuel lo m

private def recordedRank (i : ℕ) : ℕ :=
  let word := (rankPages[i/256]?).getD 0
  if word=0 then 0 else searchRank word (i%256) 9 0 (word.log2/14+1)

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
  let shorter := MathFleet.W406.PositiveNat.lowerHorizon c D (twice/2)
    ⟨selected.cutoff,selected.horizon,selected.exponent,selected.denominator,
      selected.rate,selected.numerators⟩
  (⟨shorter.cutoff,shorter.horizon,shorter.exponent,shorter.denominator,
    shorter.rateNum,shorter.numerators⟩,r)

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
  let (o,j) := readNat j
  let (t,j) := readNat j
  let (nx,j) := readNat j
  let (doff,j) := readNat j
  let (dt,j) := readNat j
  let (dn,_) := readNat j
  ⟨⟨l,xs.foldl max 0,c,2^e,xs⟩,prior,mkPos 0 o t nx,mkPos 0 (o+doff) (t+dt) dn⟩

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
        set_option maxHeartbeats 120000000 in decide +kernel) : CheckedZero s :=
  ⟨cuts,ok⟩

private def M (s : ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : PLift ((runM (decode s) zs ps).1 = true) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : CheckedMixed s :=
  ⟨zs,ps,ok⟩

private def Z {s : ℕ} (h : CheckedZero s) : ZeroCut :=
  ⟨⟨state (decode s),verifyZeroChunk _ h.cuts packet (decode s).prior (decode s).before h.passed.down⟩,(decode s).after⟩

private def P {s : ℕ} (h : CheckedMixed s) : PositiveCut :=
  ⟨(decode s).root,verifyMixedChunk _ h.zs h.ps packet (decode s).prior (decode s).before h.passed.down,(decode s).after⟩

namespace Checks
noncomputable section
def a0 := C 0x2101831709501a003e070604033201a907490026 []
def a1 := C 0x1f401b0130202c56200320304060e4c06390027 []
def a2 := C 0x1f303aa5b0d4c1a000e070604033206310028 [Z a0,Z a1]
def a3 := C 0x21018e13018004e975002c1207061e32063e0026 []
def a4 := C 0x1d770c0706bd01ab00713f2d0603324c01a908690022 []
def a5 := C 0x301d3310706910188004c3203062d3f7107560023 [Z a4]
def a6 := C 0x5101910001e2099f01c80071402d06034c0187075b0022 []
def a7 := C 0x1f02e03d09068f018800320306072d3f063d0025 [Z a5]
def a8 := C 0x1a04ea401b05fd0188001e0306072d052d0027 [Z a7,Z a6]
def a9 := C 0xc06f15301e504847500030506071205250029 [Z a3,Z a8]
def a10 := C 0x1501992d010e8f02a60001963c0103080d7101a908600024 []
def a11 := C 0x5201a1080310be02ed0001c90304080d1e7102cc08670022 []
def a12 := C 0x455c240812a902f50001a9711e08040301a701d8086b0023 []
def a13 := C 0x801ec080410bd02ed00711e0d08040301a701c908600023 [Z a11]
def a14 := C 0x38018c6d0314d104910001c93c0103081e01af01fc08690022 []
def a15 := C 0x66620001c816fe05b90001c93c0103081e7101b601d809790022 []
def a16 := C 0x2401e33f0116fc059e0001a93c0103080d1e7101b6096c0024 [Z a15]
def a17 := C 0x1201fe01c802149803d00001a93c0103081e7101af08630024 [Z a14]
def a18 := C 0x1d01ab1e010bdc01f300710d080403013c018708520025 []
def a19 := C 0x53058402dc01149703af00711e0d080403013c01a9095e0025 [Z a17,Z a16]
def a20 := C 0x103de420810b902ed00711e0d08040301a7074c0025 [Z a13,Z a12]
def a21 := C 0x235d15140d90029100710d0804033c018e074e0025 []
def a22 := C 0x24a04020fbb02d300711e0d08043c019f07540025 []
def a23 := C 0x4b0dd904a6120bca01e5003c010304080d1e71084b0026 [Z a18,Z a21,Z a10,Z a22,Z a20,Z a19]
def a24 := C 0x47018c0c341cc507a10002bb01c90103086901a401b602c6090191001e []
def a25 := C 0x102941e031c8707950001b601a4690806030101c902bb097e001f [Z a24]
def a26 := C 0x7103af4e011bb406f00001a971010306086901a401b609750022 [Z a25]
def a27 := C 0x46048267211b8c06d7007101030406086901a408540024 [Z a26]
def a28 := C 0x28059c019a051a9006a4006908060403013f71084f0025 [Z a27]
def a29 := C 0x10f8b04c1020b8301cc001e0d080403013c073a0027 [Z a23]
def a30 := C 0x5018d0418218908dc0001c901890806052c69028a08700021 []
def a31 := C 0x51028e3202218708c4000189250806052c6901a908640023 [Z a30]
def a32 := C 0x43b003f23a708f600692c0506083201a207530024 []
def a33 := C 0x1f2018d091d26f509900001a901853225082c7101a501d809018c0021 []
def a34 := C 0x6a01a6183029c409990001d801c8018525082c7101c9028b090198001f []
def a35 := C 0x2827605682aec09b10001c9712c05080d25018501e5097c0020 []
def a36 := C 0x294670002fb2e9c09db0001e50185250d0501a901d401fc080181001f []
def a37 := C 0x5801ad0002852f9209db0001a971050d25018501c801ee087c0020 []
def a38 := C 0x2e019a0001c82c9c09b60001d401a9710525018501c801d80801870020 []
def a39 := C 0x5304dc2501fc2be809b60001c80185250d057101a901d4087b0021 [Z a38,Z a36,Z a37]
def a40 := C 0x4601810001c731eb09f40001d471052532018501c901d80801810020 []
def a41 := C 0x28e08bd5b018d28e709990001a9712c05080d25018501c8097a0022 [Z a34,Z a35,Z a39]
def a42 := C 0x2fd0af7018b018e28e6099900018532250d08052c7101a909730023 [Z a41,Z a40]
def a43 := C 0x3018f080125b50982000185320d08052c7101a208670023 []
def a44 := C 0x18e02a20f0326c4098a00018532250d082c7101a5086d0023 [Z a33]
def a45 := C 0x235d00018037d50aa90001fc01a2060d018901a901ee028b08018c001e []
def a46 := C 0x1028616018237d30aa90001a27105060d018901a901ee08760020 [Z a45]
def a47 := C 0x1cd0183055536850aa40001890d0806052c7101a201c909750021 []
def a48 := C 0x567e0001d435860aa40001a2712c0506080d01a808620022 []
def a49 := C 0x2901b6034d3e9d0afa0001ee01a90189250d0601a501fc080181001f []
def a50 := C 0x5d01ac0002893ce10afa0001d401a5710625018901a901d80801870020 []
def a51 := C 0x28a01a905013bb70af5000189250d08062c7101a501c9097b0021 []
def a52 := C 0x101c11c0139f50ad50001a5712c06080d2501a808680022 []
def a53 := C 0x1601ac1a0340890bc20001d42506057101a801c902b0080180001f []
def a54 := C 0x10193041942cc0c9000028a01c901a8712c05060802c509018b001e []
def a55 := C 0x54019b062645aa0ca200028b01c901a82c06082502c502f409019d001c []
def a56 := C 0x3e01fc082f44df0ca000028b01c901a8712c06082502c5090191001e [Z a55]
def a57 := C 0xa02ed086c44a20ca00001d82508062c7101a801c9028b09018c001f [Z a56]
def a58 := C 0xb01880501489c0cb60001c901a82c0506080d2501fc09740020 []
def a59 := C 0x169300441c70bdc0001c901a8712c06082501d508750020 []
def a60 := C 0x2704ed200142b00c8c0001c901a8712c0506082501d8097b0020 [Z a54,Z a57]
def a61 := C 0x14f15014ae90cda0001ee01a87105062501a902c5080181001e []
def a62 := C 0x5b0192170c4c840cf70001d801a925060501a801d401fc080180001f []
def a63 := C 0x1101bc25014aad0cd00001d801a92506057101a801ee087c001f [Z a61]
def a64 := C 0x974146f4fc80dad00028001a9250d0601a801fc028b080187001d []
def a65 := C 0xa01a60001b050c70dc60001fc01a805060d01a901ee028a080180001e []
def a66 := C 0x77038c37254eee0d910001ee01a9250d060501a801fc0875001f [Z a64,Z a65]
def a67 := C 0x3404a237784e9b0d910001a87105060d2501a901ee08700020 [Z a66]
def a68 := C 0x27d114f49af0cbf0001d401a871062501a901d507750020 []
def a69 := C 0x109b10190023ffd0bab00250d0806052c7101a801c9096f0021 [Z a53,Z a59,Z a60,Z a58]
def a70 := C 0x27099c018d0149ae0cbb0001a9250d06057101a801d4086f0021 [Z a68,Z a63,Z a62,Z a67]
def a71 := C 0x205b731029d34bd0aa40001890d0806052c7101a208610023 [Z a48,Z a47,Z a46]
def a72 := C 0x29d520002ef33eb0aa40001890d08062c7101a0075b0023 []
def a73 := C 0x6b74052d54950dff0001c901a208062c7101a501c801d8090190001f []
def a74 := C 0x1102ab05018a53b80dff00712c0506080d3201a2085c0024 [Z a73]
def a75 := C 0x2f00fd001a444249a098000712c05080d2532018508600024 [Z a43,Z a44,Z a42]
def a76 := C 0x4503e8692520b108970032250806052c69074c0025 [Z a31,Z a32]
def a77 := C 0x4831db05a245249909800032250d0806052c7108550025 [Z a75,Z a72,Z a71,Z a52,Z a51,Z a50,Z a49,Z a69,Z a70,Z a74]
def a78 := C 0x1401bd02019f56f40ebd00320305080d253c07440026 []
def a79 := C 0x1389606a82820ae089700030506080d2506300028 [Z a76,Z a77,Z a78]
def a80 := C 0x4101ab260d5ad80ef20032160e040148063b0026 []
def a81 := C 0xd0190042859c80eee00160e0806040140073b0026 []
def a82 := C 0x101ae0001af5eb60fb600713e03042e4001a7075a0021 []
def a83 := C 0x1db018d053b5cfd0fb100713e0103043c407f085e0021 []
def a84 := C 0x3103fa4b3c5cfc0fb100403c2e0403013e7108590022 [Z a83,Z a82]
def a85 := C 0x170586643a5c8a0f98001a0e06040301062c0028 [Z a84]
def a86 := C 0x5367050361bb1093002c080f145005380026 []
def a87 := C 0x157700018c65c310d5007140140805035501a908600023 []
def a88 := C 0xf01fc071b64c410ce00401408050355063c0025 [Z a87]
def a89 := C 0x10188044462f5109a003201030f143d063a0026 []
def a90 := C 0x403d73d0162f4109800140f080503013207390027 [Z a89,Z a88]
def a91 := C 0x1f30185032967b510eb0001a4713201082c3c7301a9097d001e []
def a92 := C 0x190029f036066fe10eb00713f3201082c3c7308650020 [Z a91]
def a93 := C 0x303af036366fb10eb003c2c080120323f074e0023 [Z a92]
def a94 := C 0x804ff0a6766f710eb001e080603012006300027 [Z a93]
def a95 := C 0x3601940001ca6d9811ab0001a95b2b12080501fc075e0023 []
def a96 := C 0x2b02b71e4e6c80118d005b2b1208057106460025 [Z a95]
def a97 := M 0x3d7d1f206fb811ad0001a571482c121006560124 [] []
def a98 := M 0x476b100172c211f02080800185714d2c121008075c0124 [] []
def a99 := M 0x27511c0171cb11d42080807e714d2c100606520124 [] []
def a100 := M 0x102e93a35719711d400714d2c1210080607510125 [] [P a99,P a98]
def a101 := M 0x101ec23336fa511ad00482c12100505380126 [] [P a97]
def a102 := C 0x4a600001aa75d712c9000306082d6e01a506460024 []
def a103 := C 0x2a01900001ba78be13980001cc01857143080503075a0023 []
def a104 := C 0x557150b77a312fe0001bc018571432d08050308660023 []
def a105 := M 0x28771c017bdb139e0001c9019571432d080607640122 [] []
def a106 := C 0x1a056201b7db213fb0001fc432d08060301c9028108710020 []
def a107 := C 0x101fa3d017dad13de00019971432d08060301c908680022 [Z a106]
def a108 := M 0x2101a132080181c614a40002a901fc01ac01a5432d08077a0120 [] []
def a109 := C 0x59018905190185fe15b10002bb0306084301c901cc02cb087f001e []
def a110 := M 0x60700001d00188fc168d0002b401fc01d101c901a5080675011f [] []
def a111 := C 0x102b937010185f215ad0001cc01c901a5714308060308700021 [Z a109]
def a112 := M 0x5029c29010188ab15e40001d101c901a571430803076b0121 [] [P a110]
def a113 := M 0x102ca36140180bd14a00001ac01a901a571432d0807700122 [] [P a108]
def a114 := C 0x6f0186300101838714d60001b001a901a57143080603086e0022 []
def a115 := M 0x145b006f01848d15860001b401a901a571432d0607700122 [] []
def a116 := C 0x25a081101859715a50001c301a901a5712d080603086d0022 []
def a117 := C 0x301c21c02018cf916c70001bc01b401a971432d060508750022 []
def a118 := C 0x277e0001a5018b9416ad0001ab01a971432d08060508680023 []
def a119 := M 0x8611a27018c9216ad0001ac01a971432d080507630123 [] []
def a120 := M 0x10b9002884e01808314a00001a571432d08060307560124 [Z a114,Z a116,Z a111] [P a113,P a115,P a112]
def a121 := M 0x46038a360177a212e400018571432d08050307540124 [Z a104,Z a103] []
def a122 := C 0x22018e04467aac139a00018a71432d0605064d0024 []
def a123 := M 0x701e8401d7bbf139e00019571432d080606500124 [] [P a105]
def a124 := M 0x204a26b01018b9316a80001a971432d08060503085c0124 [Z a118,Z a117] [P a119]
def a125 := M 0xb6b140701918c17a2000185792d08050306460124 [] []
def a126 := C 0x76204120190aa179e000180792d06050306440024 []
def a127 := M 0x15921010192c817bc2ad58001a5792d08060306480124 [] []
def a128 := M 0x1e18bc04ce01778012c90071432d0806050307490125 [Z a122,Z a107] [P a121,P a123,P a120,P a124]
def a129 := C 0x1967071e018fbc179700744308060503063b0025 []
def a130 := C 0x901dc0001e5759c12c9006e2d0806050306390025 [Z a102]
def a131 := M 0x2103976e140190a8179e00792d08060503063b0125 [Z a126] [P a125,P a127]
def a132 := M 0x601a0230e0194d918a7007c712d100806064a0124 [] []
def a133 := M 0x101a5120d0197b019c40002b6028b712d100306600122 [] []
def a134 := M 0x33028b320e0197af19c400028b715c2d100306570123 [] [P a133]
def a135 := M 0x5d038a4e020196f619ab00715c2d10050306460124 [] [P a134]
def a136 := M 0x1104b079010196f519a8005c2d10050305350125 [] [P a135]
def a137 := C 0x1401860611019ba51aa10060482d050305390025 []
def a138 := M 0x594d1403019d981ac7005b4d2d0806053d0125 [] []
def a139 := M 0x1201fe2d01019ccd1ac3004d2d10080603063c0126 [] [P a138]
def a140 := M 0x102bc556601948118a700452d10080605360126 [] [P a132]
def a141 := M 0x5068c01c7010196bd18fc00482d10050305340126 [Z a137] [P a136]
def a142 := C 0x3d33060f01a2951bc10002b101fc0306087901c9028b038109019f001e []
def a143 := C 0x1e57007501a3fd1bf70002d8028b01c97908060302bb03810901a4001d []
def a144 := C 0xb66280e01a5a21bfb0002d8028b791208060302bb038909019a001d []
def a145 := C 0x29a4d030b01a6881ca30002d8028b01c9791208060302bb038a0a01ae001d []
def a146 := C 0x288039e471501a3c91bdf0002bb030608127901c9028b02d809018f001e [Z a143,Z a144,Z a145]
def a147 := C 0x550188395201a89d1ca60002bb03060812307901c902e9090186001e []
def a148 := C 0x524b00019d01a7d21ca60002bb0608123001c9028b02e5080186001e []
def a149 := C 0x1601b41e1001a2941bc100028b01c9791208060301fc02b109018a001f [Z a142]
def a150 := C 0x5505dd01801601a3c81bdf00028b01c979301208060302bb090181001f [Z a146,Z a148,Z a147]
def a151 := C 0x26018f154901aab01cf70001c9793012060501fc02ad0879001f []
def a152 := C 0x15a1c0101a1b91b8a0001fc03050608307901c90282097a0020 []
def a153 := C 0x107e601b90101a2931ba60001fc03060812307901c9028b097e0020 [Z a149,Z a150]
def a154 := C 0x1018f301301aec71da00002a671030608307901c902c309018a001e []
def a155 := C 0x17a020401ada31d9800028b01c9793006710282029a080191001f []
def a156 := C 0x1c303b15d0501ada21d9800028271030608307901c9028b0901860020 [Z a155,Z a154]
def a157 := C 0x404f15d0601ada11d980001c979300806050371028209750021 [Z a156]
def a158 := C 0x2f0af0028a0201a1b81b8a0001c97930120806050301fc096d0021 [Z a152,Z a153,Z a151]
def a159 := C 0xc73042f01aca81d940001c9793012057101fe076b0021 []
def a160 := C 0x2e01ac101301b2f11e930001fc01a9030506087901d902820901810020 []
def a161 := C 0x1311d4038b0101a0d11b8600710305060812307901c909680022 [Z a158,Z a159,Z a157]
def a162 := C 0x713f4039d0201a0d01b8600793012080605037101a909670023 [Z a161,Z a160]
def a163 := C 0x166006701b6a61ee90001c901a571081230018502b40801820020 []
def a164 := C 0x18401b11a2c01b79e1fa50001a90185431208037101a501d90901840021 []
def a165 := C 0x1e378057501b8de1fbf0001854330120805037101a9096f0023 []
def a166 := C 0x56159403b503019fcd1b8300710305060812307908540024 [Z a162]
def a167 := C 0x1e204a3018c0301b5b41eb800710305081230430185085c0024 [Z a163,Z a164,Z a165]
def a168 := C 0x1cd1aa004c104019fcc1b8300433012080605037108510025 [Z a166,Z a167]
def a169 := C 0x3c7c1b5c01bcdd1fd1005b050608124771074f0024 []
def a170 := C 0x10190024501be9f1fee00471008060367063e0025 []
def a171 := C 0x5d62090801bbfa1fc80047121008035906400025 []
def a172 := C 0x427a0001bc01bfdb20a30001d95b05124801c901fc076f0020 []
def a173 := C 0x5e0193035d01c1f520cd0001fc01c912055c01d902a10778001f []
def a174 := C 0x3301b7053701c3f420d200028701d90305107101c902c3080181001e []
def a175 := C 0x1e8750002dd01c7d320e20002ce028b01d9031001c902b602e308019f001c []
def a176 := C 0x1dc01e30003bf01c6f120e20002b6028201c9100301d9028b02ce08019a001d [Z a175]
def a177 := C 0x1d002d2090701c68e20d900028b01d903107101c9028202b6080191001e [Z a176]
def a178 := C 0x6403f00b0201c5dc20d700028201c97110035c01d9028b080188001f [Z a177]
def a179 := C 0x4b0699121a01c3cc20d00001d95c0305107101c9028208770020 [Z a174,Z a178]
def a180 := C 0x7f0180031501cad620e60001db030510307101c9028208740020 []
def a181 := C 0x2008b0270701c1e020bb0001c971121005035c01d9086a0021 [Z a173,Z a179]
def a182 := C 0x18f0afc310801c1df20bb005c03051012307101c908620022 [Z a181,Z a180]
def a183 := C 0x250ca3314501c1a220bb0030121005035c063d0025 [Z a182]
def a184 := C 0x901bb047b01babe1fc400060810123045063e0026 []
def a185 := C 0x7b1b8e04c120019fb01b83000305060812304307400026 [Z a168]
def a186 := C 0x803d9420901bbf91fc80003050608101247073d0026 [Z a171,Z a169,Z a170]
def a187 := C 0x1e0dfa620801bfd2208a00030510123048063c0026 [Z a172,Z a183]
def a188 := C 0x5c018b111401cff121b4000282383210080301fc028b08760022 []
def a189 := C 0x301f82a0201cfe021b2003832121008050301fc08580024 [Z a188]
def a190 := C 0x593a132d01cec7219b0071321210080501de07550024 []
def a191 := C 0x1201b5420b01d38922d200030508101238018907470025 []
def a192 := C 0x3503aa01950101cec6219700030508101232387108530025 [Z a190,Z a189]
def a193 := M 0x372250101d68423b20001c84d3c1210080307540124 [] []
def a194 := M 0x1353006601d4d123980001b44d3c32121006540124 [] []
def a195 := C 0x166f021801d7f023ea004e3c321210080501c908600023 []
def a196 := C 0x2b018d3a0c01d9ce23fa0001a50310123c577101a901e50901840020 []
def a197 := C 0xc0181330101dbb924b60071573c3212100301a501c9097d0021 []
def a198 := C 0x202f96f0f01d9cb23fa0071573c3212100301a508690023 [Z a196,Z a197]
def a199 := M 0xf53300101e0d425d20002c301c90189715b3c0805087f011f [] []
def a200 := C 0x4b01aa062701e3ea26940002d902ce02b501c93c120802f108019f001b []
def a201 := M 0x701f4401301e0a825ca00028201c90189715b3c0805087c0120 [] [P a199]
def a202 := M 0x175040101e2cc268c00028401c90189715b120807720120 [] []
def a203 := M 0x1b02830a0101e3c1269000028b01c90189715b3c12080801800120 [Z a200] []
def a204 := M 0x4d05dc583001e08b25ca0001c90189715b3c120805086f0121 [] [P a201,P a202,P a203]
def a205 := M 0x1a806d401e10101e08a25ac0001a90189715b3c120805086e0122 [] [P a204]
def a206 := C 0x1019200019301e6f3278d0001a9018d715b3c080501c808770021 []
def a207 := C 0x101b60a2301e9b827a3000508125b71019401a901e508740020 []
def a208 := C 0x440184083901ebdb27c50001c9715b3c120801c80281080180001f []
def a209 := C 0x4901900001d901edee27ea0001bc01a901a5715b3c120801e5090190001f []
def a210 := M 0x1c01b02e6b01f0a428a300028201fc01e501c901a55b3c08080191011d [] []
def a211 := M 0xe02bf730201efc527ea0001c801a901a5715b3c1208087d0121 [] [P a210]
def a212 := M 0x904e1780201eda827e50001a5715b3c32120807630123 [Z a209] [P a211]
def a213 := M 0x1a307d901ff0101df8a258e000189715b3c120805075b0123 [] [P a205]
def a214 := C 0x202a4242301eb8427c1000199715b3c32120807610023 [Z a208]
def a215 := C 0x14029c1401a301e6e3278d00018d715b3c320805075d0023 [Z a206]
def a216 := C 0x168021801de9e2588000180715b3c321205075f0023 []
def a217 := M 0x714d103ed0101ddd324fc00715b3c3212080507560124 [Z a216,Z a215,Z a207,Z a214] [P a213,P a212]
def a218 := C 0x4301a33c0101f7df29dc0001c9713c12080503018601e50978001f []
def a219 := C 0x301a60201a601f6b729da0001a9713c321205018601b408760021 []
def a220 := C 0x1a203fb018301a701f6b629da00018603050812323c7101a9096f0022 [Z a219,Z a218]
def a221 := C 0x1a701901d1201f5a629bd000186030812323c7101a508690022 []
def a222 := C 0x3b633e1d01fbe62ae900028205083c7101a801c90298080183001e []
def a223 := C 0x5c01c3440101fbe52ae50001c901a871603c0805030282090181001f [Z a222]
def a224 := C 0x402d74c2a01fba92add00030508123c607101a808600022 [Z a223]
def a225 := C 0x19f06a601de4c01f48e28ff00713c32120805030186085c0023 [Z a221,Z a220]
def a226 := C 0x1f103da4f019f01fab42add0071603c120805030189085f0023 [Z a224]
def a227 := C 0x1e20ad602b30c01f3c728f90003050812323c6071085a0024 [Z a225,Z a226]
def a228 := M 0x1301bf0c01aa0280902bb10071673c3210080307560124 [] []
def a229 := C 0x1904b0018d0101d8f423ec00573c3212100503074b0025 [Z a198]
def a230 := M 0xa15ff03fc1901dda424f9005b3c3212080506450125 [] [P a217]
def a231 := C 0x101f8042501d6fc23e8004e3c3212100805074c0025 [Z a195]
def a232 := M 0x2502ac506701d4d02398004d3c3212100803074d0125 [] [P a194,P a193]
def a233 := C 0x1019000019101feee2bac00633c3212100805074d0025 []
def a234 := C 0x1401bb0001cf02848b2ccb00714e3d321201a6065a0023 []
def a235 := C 0x1cf01b215650282d92cb600714e3d1210060189075c0023 []
def a236 := C 0x4e03da1c010282a32cb1004e3d3212100606460025 [Z a235,Z a234]
def a237 := M 0x2a6d3b01028ab02dbf000290028201fc01a5401006720120 [] []
def a238 := M 0x3752082a028b9d2dfa0002a1028201fc01a5484006780120 [] []
def a239 := M 0x72038361180289ce2dbd0001fc01a5484012100307620122 [] [P a237,P a238]
def a240 := M 0x187b082a0288d32db50001f801a57148401206640122 [] []
def a241 := C 0x257e3803028ffd2ebc00028b0310407101f7028202a208018b001f []
def a242 := C 0x1c201e83d1f028fe12ebc00028201f77148401003028b0801820020 [Z a241]
def a243 := C 0x2a01850317028ed12eb90003051012404801f701fc08690021 []
def a244 := M 0x130190560102938a2ef90002a201fc01f801a940120507780120 [] []
def a245 := M 0xb5604010295a42ff30002a9028b028201f871484007018d011f [] []
def a246 := M 0x1a02933c0c0294bb2fdf00028201f801a97148400507770121 [] [P a245]
def a247 := C 0x6a47043e0299cb30a800104801a901fc0282028b028f02ba0801a1001e []
def a248 := M 0x901a75207029c9030db0002bb02ba0290028b028201a910070197011d [] []
def a249 := M 0x34019a3b01029e8e31f00002d602bb0290028b01a94010070190011c [] []
def a250 := M 0x8570812029aea30ac0002a60290028201fc01a9401007018a011e [] []
def a251 := M 0x101fa7f08029c8f30db0002ba0290028b028201fc01a910070194011e [] [P a248]
def a252 := M 0x275d01860a02a2f333bc0002e302bb02a902a2028b40100308019c011c [] []
def a253 := M 0x101ee01b40102a28933a50002bb02a902a2028b0282401003080197011d [] [P a252]
def a254 := M 0x202f301f60e02a1b333830002a902a2028b028201fc401003080194011e [] [P a253]
def a255 := M 0xe7a480202a0b932bb0002a602a2028201fc01a9401003080190011e [] []
def a256 := M 0x3101a5480f02a58735c50002a6028201fc01a948401003080187011f [] []
def a257 := C 0x1301b306090299b630a600028f028b028201fc01a9484010080196001f [Z a247]
def a258 := M 0xc04e701ff13029ae930ac000290028b028201fc01a94010070189011f [] [P a250,P a251,P a249]
def a259 := M 0x368100c029fd032ab0002a1028b028201fc01a9484007018f011f [] []
def a260 := M 0x3c6a2b3102a6ac368d0002a9028b028201fc4840100308018b011f [] []
def a261 := C 0x6355043202a7a036b80002a2028f028201fc40100502a9080193001e []
def a262 := C 0x6a01cc063302a79f36b80005104001a901fc0282028f02a208018e001f [Z a261]
def a263 := M 0x340de906920a0299b530a600028b028201fc01a9484010030801860120 [Z a257] [P a258,P a259,P a255,P a254,P a256,P a260]
def a264 := C 0x702b0063402a79e36b800028f028201fc01a9484010050801850020 [Z a262]
def a265 := M 0x351300702a9ce36be000290028201fc01a940100507780120 [] []
def a266 := C 0x1a4a022e02ab9937c400028f028b01fc01a9484012100801890020 []
def a267 := M 0x3912a1079e520298ed30a600028201fc01a9484010050308750121 [Z a264] [P a263,P a265]
def a268 := C 0x3b019b0309029796309f0001fd01fc01a94812100507690021 []
def a269 := M 0x1d701cc112f02ab9837c400028b01fc01a9484012100308790121 [Z a266] []
def a270 := C 0x40048a4027028ec12eb90001f77148401210050308640022 [Z a243,Z a242]
def a271 := C 0x677a0665028cde2e9e0001e101a9714840120503086d0022 []
def a272 := M 0x2804ac01a6400292cb2ef90001f801a97148401205076a0122 [] [P a244,P a246]
def a273 := C 0x27691567028dd82ea40001f101a9714840100507680022 []
def a274 := M 0x1a2168407b60a029795309f0001fc01a948401210050308680122 [Z a268] [P a267,P a269]
def a275 := M 0x421f109bd66028cdd2e9e0001a97148401210050308630123 [Z a271,Z a273,Z a270] [P a272,P a274]
def a276 := C 0x790195030402aece37db0001ab714840121005075c0023 []
def a277 := M 0x7027e30acc010288892d92007148401210050307500124 [Z a276] [P a240,P a239,P a275]
def a278 := C 0x184018200028602b38038b60002ba028208104a01c9028b02ce080196001e []
def a279 := C 0x307e3e3b02b4cb38b60002c30810404a01c9028b02ce08018e001e []
def a280 := C 0x2ee5f0003cd02b1b938b600028b01c9714a08028202ac070183001f []
def a281 := C 0x7f01d40002d302b2b338b600028b01c9714a1008028202ba08018d001f [Z a278]
def a282 := C 0xb04b73e03cf02b1b738b60001c9714a40100805028208710021 [Z a280,Z a281,Z a279]
def a283 := C 0x3f59040b02b7cc39c40001b501a97e7140100603086f0021 []
def a284 := M 0x1a601f0650102b7cb39a90001a97e714d40100603086c0122 [Z a283] []
def a285 := C 0x2701c41e0302bbc53aa60001ab01a90185714d401210080901820021 []
def a286 := M 0x6401823d0f02bdf83ae30001c90185714d401210080309770121 [] []
def a287 := M 0x5503ec7e0102bb9d3aa2000185714d401210080308630123 [Z a285] [P a286]
def a288 := C 0x17f00018002b9e13a8e000180714d401210060308610023 []
def a289 := C 0x2f65045602c0a63ba300019871401210080603085a0023 []
def a290 := M 0x16c040102c1b93ba70001a6714d40120803075b0123 [] []
def a291 := C 0x115c021502b6ad398f007b714d40121003075a0023 []
def a292 := C 0x84d005502bf893ba000018a714d40121006075c0023 []
def a293 := M 0x19b02bd7d1102b7893991007e714d4010060307590123 [] [P a284]
def a294 := C 0x6046030802bfd63ba000018d714d4010080603085f0023 []
def a295 := M 0x1e0c8f02c20102b6ac398b00714d40121008060308580124 [Z a291,Z a288,Z a292,Z a294,Z a289] [P a293,P a287,P a290]
def a296 := C 0x7c01ad0002a902c5963cc70002ba01c901a51008018501e7028202bb0901a9001b []
def a297 := C 0x17734c0202c7bd3cc70002c301e7018508104001c902bb02cb0901a8001a []
def a298 := C 0x1a9019a3a6202caaa3dd40002cb0282018508104001c902bb02d00901aa001a []
def a299 := C 0x1dc01f4018d0302c7bc3cc70002bb01c901a5401008018501e702c30901a1001b [Z a297]
def a300 := C 0x1a3048f01c70402c7bb3cc700028201e7018508104001a501c902bb09019e001c [Z a299,Z a298]
def a301 := C 0x402a60002aa02c5953cc700028201e70185081001a501c901fc02ba0901a6001c [Z a296]
def a302 := C 0x601ac133a02c3bb3c8900714e401006057e07580023 []
def a303 := C 0x1e099502853b02c3ba3c89000506081012404e7108570024 [Z a302,Z a301,Z a300]
def a304 := M 0xb01a2260102ceb53e9b0059401210080306410125 [] []
def a305 := M 0x828fc0aeb010288882cf900484012100503063f0125 [] [P a277]
def a306 := C 0x10189092702cdac3e92005740121006050307450025 []
def a307 := M 0x50d9d03850102b5f838f4004d40121008060307470125 [] [P a295]
def a308 := C 0x2757041802ccd53e8e005340121008050307450025 []
def a309 := M 0xd57330b02cfd73ec1005b4012080605063f0125 [] []
def a310 := M 0x13f20010287c92cd90045401210080606410125 [] []
def a311 := C 0x256a1b6602d2eb3feb0001bc7145433212080608680023 []
def a312 := M 0x559290102d1d63fbb0001a97145433212080608690123 [] []
def a313 := C 0x14018d0001a102d5ab40d80001bc01a97c4332120806086d0022 []
def a314 := M 0x402a9380d02d4df40d3007c433212080606480124 [Z a313] []
def a315 := M 0x202a5620202d1d53fbb007145433212080607560124 [Z a311] [P a312]
def a316 := M 0x284a360202d3fa409d0079453212080606480124 [] []
def a317 := C 0x22e040302d1a73fb7006f433212080606460024 []
def a318 := M 0x635070102d7e4419620808001894543120806064a0124 [] []
def a319 := C 0x1d50006d02d8c741c30001ec433212050306480023 []
def a320 := C 0x2c55600039b02ddd542930001e501a90312486e71028b080181001f []
def a321 := C 0x47720001b902dfb7429300028b01fc01a9036e01c8028202a208019b001d []
def a322 := C 0x2029c00029e02ded242930001c86e4812050301a901fc08740020 [Z a321]
def a323 := C 0x29e01e6131402dcec428000716e4812050301a901e508700020 [Z a320]
def a324 := C 0x326200019402e2bf42b600028b01fc03326e01c9028202a2080195001d []
def a325 := C 0x16d1e1902e0f742950001c971483212050301e0086d0020 []
def a326 := C 0x402d9211a02e0f642950003051232486e7101c908690021 [Z a325,Z a324]
def a327 := C 0x26d162402dbbd41e400716e4832120301a507620022 []
def a328 := M 0x146b352a02e5ff43b30002f701a979714812050775011f [] []
def a329 := M 0x101cb450102e5bd43af0002d501a9797148120507720120 [] [P a328]
def a330 := M 0x1029c630102e5bc43990001a90189797148120503086f0121 [] [P a329]
def a331 := M 0x3201a8193a02eda045b500028201e501a901a57971480308018c011e [] []
def a332 := M 0x3a018f630602ec9144d20001fc01e501a901a579481203080184011e [] []
def a333 := M 0x1603f001950102ebe344bf0001c801a901a57971481203087e0120 [] [P a332,P a331]
def a334 := C 0x4801960001de02f0aa46880001e50512487901a901ab01fc080183001e []
def a335 := C 0x226e350b02f1fd46880001bc01a979714832120503097c0021 []
def a336 := M 0x43039b01830202e5aa4380000189797148120503075c0122 [] [P a330]
def a337 := M 0x5903976b0402f08445f00001a979714832120503086a0122 [Z a334,Z a335] []
def a338 := C 0x2018d060402e49d42fa000182797148120503075a0022 []
def a339 := M 0x404fa01e80102eb8a448830808001a579714832120307640122 [] [P a333]
def a340 := C 0x162021702eaa8448600019979714832120307620022 []
def a341 := M 0x1753006a02e9d544860001957971483212065e0122 [] []
def a342 := C 0x38d66050902f3eb46db00034348710189018d01a5076d0021 []
def a343 := C 0x4901a10001ea02f5f446e00001c901a801924312050301fc0875001e []
def a344 := M 0x7a01991d1902f89046e420808001a50189714843120307660122 [] []
def a345 := C 0x29c01de051002f3e446db00018d0189714843050307600022 [Z a342]
def a346 := M 0x6f05d1261102f3e346db208080018971484312050307590123 [Z a345,Z a343] [P a344]
def a347 := M 0x570f8a03e10e02e49342fa007971483212050307570123 [Z a338,Z a340] [P a336,P a341,P a339,P a337]
def a348 := M 0x37018f0001c602da9b41e400674843320305440124 [] []
def a349 := C 0xf08e801963702dbaa41e4006e483212050306440024 [Z a327,Z a323,Z a322,Z a326]
def a350 := M 0x1f701ca430102d8a041a1005c433212050306440124 [Z a319] []
def a351 := M 0x4a15c704870f02e49242fa007148433212050307540124 [] [P a347,P a346]
def a352 := C 0x3d01a00b0202fbea47b20001e501a96b4312080502ce087a001f []
def a353 := C 0x4261022d02fdd147bf0001c87105084301a901f902c3080185001e []
def a354 := C 0x1e01941a5602ff9347c500028b01c87108124301f902a908018b001e []
def a355 := C 0x1a273133803818f47eb0002a96b43080501c8028202bb08018a001d []
def a356 := C 0x6901b4134003818747eb00028201c80508436b01fc02a9080187001e [Z a355]
def a357 := C 0x502df1f050380c047df0001fc01a96b43080501c80282080182001f [Z a356]
def a358 := C 0x180394222e02fd9947bd0001c8710508124301a901f908750020 [Z a353,Z a354]
def a359 := C 0x2e01fe170102fb9b47a60071050812436b01a901e508710020 [Z a352]
def a360 := C 0x5e01991a570384da48ae0001c9710508324301f902c3087f001e []
def a361 := C 0x4029e1a01820384af48ae0001f9433208057101c90282087c001f [Z a360]
def a362 := C 0x7f57124203879f48cb00028201c90508324301fc02a3080183001e []
def a363 := C 0x1f001ec174303879e48cb0001fc6b4332080501c90282087c001f [Z a362]
def a364 := C 0x4703a91d01c00383f148ae0001c971050812324301f9086f0020 [Z a361]
def a365 := C 0x70069a3401c10383f048ae006b43321208057101c9086a0021 [Z a364,Z a363]
def a366 := C 0x6c0f9a01d52702faf4478d006b43321208057107560023 [Z a359,Z a358,Z a357,Z a365]
def a367 := C 0x2501c20001e7038ba248e50005081232434a7107540024 []
def a368 := C 0x1e710af01d82802faf3478d0005081232436b06450024 [Z a366]
def a369 := C 0x3701804101038ec448fc0002d203124d7101a802fe077d001f []
def a370 := C 0x565247110391cf4a880002d201890308434d7101a9038109019b001f []
def a371 := C 0x4701e4790f0390cc49d60001a9714d43120803018902d20901860020 [Z a370]
def a372 := C 0x1002895a03038ec248fc00030812434d667101a8086a0021 [Z a369]
def a373 := C 0x5702cd0191100390cb49d6000189030812434d667101a9097c0021 [Z a371]
def a374 := C 0x3201a805100393df4ae70071664d433212080301a909770022 []
def a375 := C 0x1a30189146603969e4aef0001a9716e4d3212018501b40801820020 []
def a376 := C 0x16018c08250398a54b8300030608124d6e7101a808630021 []
def a377 := C 0x2602af14018f0395f54aef00716e4d32120803018508680022 [Z a375]
def a378 := M 0x2701832b04039bb64ba70001897e79714d060307650121 [] []
def a379 := C 0x660006603a1ea4d8e00029c028201fc01c90189018579080309019c001c []
def a380 := M 0x1f401e95b0103a0fb4ccf0001fc01c901890185794d120803090188011e [Z a379] []
def a381 := C 0x2491202039fdd4c9b0001b801a90189018579714d120309018d001f []
def a382 := M 0x1d803c901ae1c039fb74bfc0001a90189018579714d1208030901820120 [Z a381] [P a380]
def a383 := M 0x1cb04e801c001039ea54bea000189018579714d120803086f0121 [] [P a382]
def a384 := C 0x168026103a3f74daa0001980185797132120803086c0021 []
def a385 := M 0x10192290103a6e94dc00001a879714d1208060308650121 [] []
def a386 := C 0x150061503a6994dba000198018979711208060308660021 []
def a387 := M 0x1a078601d201039ea44be600018579714d32120803086a0122 [Z a384] [P a383]
def a388 := M 0xc02e9391a03a5aa4db800018979714d1208060308640122 [Z a386] [P a385]
def a389 := M 0x1601e53f01039b904b9b007e79714d32060307600122 [] [P a378]
def a390 := C 0x54d0801039d8a4bda00018079714d3212060308680022 []
def a391 := M 0x130db102f001039b894b970079714d3212080603085f0123 [Z a390] [P a389,P a387,P a388]
def a392 := M 0xa6a310f03a8be4e87007e714d43320603075d0123 [] []
def a393 := C 0x1c1079301f504038eb048fa00664d433212080307530024 [Z a372,Z a373,Z a374]
def a394 := C 0x1018b02150399fd4b9100704d43321206064e0024 []
def a395 := C 0x1504ba2201c10395c34aef006e4d3212080603074c0024 [Z a377,Z a376]
def a396 := C 0x4620066038dce48fa00634d433212080607540024 []
def a397 := M 0x10f9d03e001039b884b9300714d433212080603085c0124 [] [P a391,P a392]
def a398 := M 0x96f570103aaa54ef300794d3212080603074e0124 [] []
def a399 := C 0x28d66071c03ada44fd5007e714e060579018907640021 []
def a400 := C 0x187018100028803ae8f4fdc0079050812324e71018508690022 []
def a401 := C 0x660183030d03abd74fd200060832434e67064b0024 []
def a402 := C 0x5802e5076603acda4fd5000506081232434e71085b0024 [Z a399,Z a400]
def a403 := M 0x2079301ea1e02d18c3fb70045433212080606450125 [Z a317] [P a315,P a316,P a314,P a318]
def a404 := M 0x4122bb05ec0202d89f41a10048433212050306430125 [Z a349] [P a350,P a348,P a351]
def a405 := C 0x2979027603b0994fed005743321206050307490025 []
def a406 := M 0x3a1ea206ed01038d8848e5004d433212080603074b0125 [Z a396,Z a393,Z a395,Z a394] [P a397,P a398]
def a407 := C 0x3e04af0a3a03abaa4fd2004e433212080605074a0025 [Z a401,Z a402]
def a408 := C 0x112ae01d84102fada478d004a433212080506430025 [Z a368,Z a367]
def a409 := M 0x2c0188103303b29a50bf005c4532121005420124 [] []
def a410 := M 0x19901b0210a03b5e451810001890184715c4d1206610121 [] []
def a411 := M 0xb67045803b7d551a22080800189715c4d121003075e0122 [] []
def a412 := M 0xc03d9380103b58250f9005c4d3212100306480124 [] [P a410,P a411]
def a413 := C 0x37d00018003b8e751c8004e483212100506460025 []
def a414 := M 0xc2dc9099d0101d4cf2394003c32121008050307440126 [Z a231,Z a229,Z a227,Z a233] [P a232,P a230,P a228]
def a415 := C 0x1068a01fd0201cec52197003832121008050307420026 [Z a192,Z a191]
def a416 := M 0x149c312c0020287c82cd90040121008060503073e0126 [Z a282,Z a303,Z a308,Z a306] [P a310,P a305,P a307,P a304,P a309]
def a417 := M 0x2618d11a30102d18b3f99004332120806050307420126 [Z a408,Z a407,Z a405] [P a403,P a404,P a406]
def a418 := M 0x210591280c0282982cb1003d3212100603063e0126 [Z a236] []
def a419 := M 0x1d02961e0203b29850bc0045321210080606400126 [] [P a409]
def a420 := M 0x2ed05e201811d03b4ae50da00483212100503063e0126 [Z a413] [P a412]
def a421 := C 0x277500019c03bbe151db0071030535435c01a9075d0022 []
def a422 := C 0x7028400028b03baf251db0003050608354306370026 [Z a421]
def a423 := M 0x4429f808de0174f012a3002d100806050306330127 [Z a130,Z a129] [P a128,P a131,P a140,P a141,P a139]
def a424 := C 0x1d03840402d003baad51db0035100806050306320027 [Z a422]
def a425 := M 0x105cc76346fa411ad002c121008060506370127 [] [P a101,P a100]
def a426 := C 0x3403a620506bfe118d002b121008050306340027 [Z a96]
def a427 := C 0x42efe05eb44019ee81b810030121008060503073b0027 [Z a185,Z a184,Z a186,Z a187]
def a428 := C 0x15e110401cde620ec0031120806050306320027 []
def a429 := C 0x1a264291c03bee452d400712c13050443018507550024 []
def a430 := C 0x752b022703c1e653830001fc4004050679028d07610021 []
def a431 := C 0x2401b1040f03c1b15381007913060504034001fc08590022 [Z a430]
def a432 := C 0x1900198130703c4d553b80002ba01a9030413430185028b02ce090194001f []
def a433 := C 0x3d02a2150a03c49e53b60001a97140030413430185028b0901800021 [Z a432]
def a434 := C 0x1039e190103c48d53b40001854313050403407101a9096f0022 [Z a433]
def a435 := C 0x4602ad220103c0e952fd00714003040506137908540023 [Z a431]
def a436 := C 0x704ad303603c3a6539f00714003040513430185085c0023 [Z a434]
def a437 := C 0x766c044103c8b653e1001306050403407907430024 []
def a438 := C 0x5408dd680303c0e752fd004003040506134307400025 [Z a435,Z a436,Z a437]
def a439 := C 0xa7600018003ca9853e70032130605040343073f0026 []
def a440 := C 0x80b906a6a03c08052fd0003040506101332073a0027 [Z a438,Z a439]
def a441 := C 0x1f5018a1b0c03cdbb54d4007d32100803710193075a0023 []
def a442 := C 0x5e019e197103cfc954ef007103040508102a018908530024 []
def a443 := C 0x1ef02a04e1f03ccab54a100710308102a327d07540024 [Z a441]
def a444 := C 0x5104ca672003ccaa54a100322a100805040371084e0025 [Z a443,Z a442]
def a445 := C 0x2305c801890103cbda53ff0003040508102a32073d0026 [Z a444]
def a446 := C 0x2e28280103d2c155bf0001dc302c1008050401c9038a097f0022 []
def a447 := C 0x8019d3f1303d28455ae0001c9040508102c3001dc08600023 [Z a446]
def a448 := C 0x1e02ce790603d1e2558c0004050810142c3001a908540025 [Z a447]
def a449 := C 0x303f041903d9b35795000810142c4d01c802a902d102fd09019c001c []
def a450 := C 0x3a01d6241a03d9b257950002d102bb02a901c84d2c141008090197001d [Z a449]
def a451 := M 0x302e7730103d9b056fa0002a901fc01c801b64d2c14100809018f011f [Z a450] []
def a452 := M 0x3c01b0225f03dca557f50001fc01c901b64d322c1410080901840120 [] []
def a453 := M 0x103f07f0d03d8b456f20001c801b601a9714d2c1410080901850121 [] [P a451]
def a454 := C 0xd54190103d7e056d90001bc01b601a9714d322c1410080a01900021 []
def a455 := M 0x143081903ddf858970001d401b601a9714d321410087f0121 [] []
def a456 := C 0x20187250203deee58bd0001fc0408142c4d01bc01c90296090189001f []
def a457 := M 0x101a5560f03e39859f60002bb02a901dc01d401c84d1004080190011d [] []
def a458 := M 0x38019b240103e4f45aeb0001e501d401a9714d14100408790120 [] []
def a459 := M 0x901f4018a0203e2f859e10001dc01d401c801a9714d10040801830120 [] [P a457]
def a460 := C 0x1b01830c0903e1da59d10001cd01c801a9714d2c1410080901840021 []
def a461 := M 0x96d200103e0ed59b10001c901c8714d2c1410080409780121 [] []
def a462 := M 0x103f801be0103e2f759dd0001d401c801a9714d14100408780121 [] [P a459,P a458]
def a463 := M 0x2b5c1c0103e7d95bdf0001dc01d401c9714d321004087d0120 [] []
def a464 := C 0x1c01c2381a03d5ea569f0001b501a971322c1410080409730022 []
def a465 := C 0x102865b0a03dee658bd0001bc01a9714d322c141008040a01820022 [Z a456]
def a466 := M 0x4b01e45b0103e7c65bd50001c9714d322c1410080409710122 [] [P a463]
def a467 := M 0x707ad01d01c03d7ac56d70001b601a9714d322c141008097e0122 [Z a454] [P a453,P a452,P a455]
def a468 := M 0x106da02bd0103e0ec59980001c801a9714d2c1410080409770122 [Z a460] [P a461,P a462]
def a469 := M 0x6d14b206ad1b03d5e9569f0001a9714d322c1410080409700123 [Z a464,Z a465] [P a467,P a468,P a466]
def a470 := M 0x4273242903eadf5ccc0001b6714d322c141008086b0123 [] []
def a471 := C 0x2944006d03ea9b5ccc0001b571322c1410080408600023 []
def a472 := M 0xe2b120103d4d05689000189714d2c1410080408620123 [] []
def a473 := C 0x2d22021e03d5b5569d00019871322c14100804085f0023 []
def a474 := M 0x1801ac147803ed885cfb00784d322c1008064e0124 [] []
def a475 := M 0x1f401b10d0103eecb5d8f20808001894d2c1410080407510124 [] []
def a476 := M 0x1417ce06ef0203d4cf568900714d322c14100804085d0124 [Z a473,Z a471] [P a472,P a469,P a470]
def a477 := C 0x1401970001ab03f0c55d9c00714f322c14100801a908690023 []
def a478 := C 0x2901aa170c03f3ec5db300040508102c527101a8085e0022 []
def a479 := C 0x2602ae17018d03f2eb5db30071522c100805040189085d0023 [Z a478]
def a480 := C 0x18b019b034803f5fa5dcd007805082c32710186075d0022 []
def a481 := M 0x1e01bc207930303d4ce5689004d322c14100804074c0125 [] [P a476,P a474,P a475]
def a482 := C 0x1503c32e0903f1e75d9c0052322c1008050407470025 [Z a479]
def a483 := C 0x102a8034b03f5f75dcd0060322c1408050407480025 [Z a480]
def a484 := M 0x123d807fe0103d4cd568500322c141008050407430126 [Z a477,Z a482,Z a483] [P a481]
def a485 := C 0xd29003603f9cf5ed600038a02d81410080302df038d080196001f []
def a486 := C 0x2401ac0a4303f9c25ed60002df40030408101402d8038a09018a0020 [Z a485]
def a487 := C 0x502aa3f0203f99b5ea70002cb40030408101402d8086a0022 [Z a486]
def a488 := C 0x50181320c03fe8a5fcd0002a440030405081402a908620022 []
def a489 := C 0x1592e0104809360f80002a940030408101402ae08660022 []
def a490 := C 0x138300103ffdb60c80002a903040508143002ac08610022 []
def a491 := C 0xd2b003804819661c00002a9400508103002b307640022 []
def a492 := C 0x102ef01e10103ffb960c000301410080504034002a909600023 [Z a490,Z a489,Z a491]
def a493 := C 0x666042d03fca15f920001a930141008040340028b096c0023 []
def a494 := C 0x538040603fd875f960001a9141008050340029308600023 []
def a495 := C 0x134040103fdd25fb20001a930140805044002a108640023 []
def a496 := C 0xa281d010482b862b70001a930140805040302ac085c0023 []
def a497 := C 0x1b019243100484c363d00002d801dc4003081001b602e90801850020 []
def a498 := C 0x201f8472104848a63ce0001dc400308103001b6028b08720022 [Z a497]
def a499 := C 0x1606eb048a2e03fca05f9200400304050810143001a9095b0024 [Z a493,Z a494,Z a495,Z a488,Z a492,Z a496]
def a500 := C 0x2e03b16f0403f8ef5ea3004003040810143001a508550024 [Z a487]
def a501 := C 0xc02f96e010483e263b1004003050810143001b608560024 [Z a498]
def a502 := C 0x5a7f1c7304899865970002ce018943030408143002e90901810020 []
def a503 := C 0x5601f14c050488aa64e700028b301408040343018902ce097c0021 [Z a502]
def a504 := C 0x193581c56048a9b65b300028b71301408044302d508760021 []
def a505 := C 0x2903e60182060487f764cd00018943030408143071028b09730022 [Z a503,Z a504]
def a506 := C 0x668022d04878f64cb000189040508143071028608650022 []
def a507 := C 0x23481503048cc165d9000189430405143071029a086d0022 []
def a508 := C 0x293e0a29048bdd65cf000189430305081471029308670022 []
def a509 := C 0xd018a0301048fc466a2000291430405083201fc02b108760020 []
def a510 := C 0x3101852c01048e8f65f60001fc3230080443018c028b08760021 []
def a511 := C 0x603a13502048e8e65f600018c43040508303201fc08650022 [Z a510,Z a509]
def a512 := C 0x14b1f010492c467870002cb01a971321408040302b102f50a019f001f []
def a513 := C 0x1f01e73f020492af67850002b14303040814327101a902cb0a01900020 [Z a512]
def a514 := C 0x19751d010499c768fc0002ce01a932140804034302cb02d80a019b001f []
def a515 := C 0x1018e00018f0496e268b80001a971301408044301a502c10901840021 []
def a516 := C 0x4b02f501a1090492a166f80001a97132140804034301a502b10a01890021 [Z a513]
def a517 := C 0x802916c050498d468c20001a9713230140804034302cb0a01840021 [Z a514]
def a518 := C 0x18f670f150495fb68a90001a932301404034301a502b9097e0021 []
def a519 := C 0x154b10310495b068990001a971323014080401a502b40901820021 []
def a520 := C 0xb562301049b9369f10002cb01b6321408034301d902ce090190001f []
def a521 := C 0x401c32502049b9269f10001d943030814327101b602cb0901870020 [Z a520]
def a522 := C 0x13018a0423049d896aae0001dc01a5430308327101b602b109018f0020 []
def a523 := C 0x2c602a30724049d886aae0001b671323008034301a501dc0901830021 [Z a522]
def a524 := C 0x601a70001ad04a0c46ab50001dc01a5430304083001c801fc0901810020 []
def a525 := C 0x738180304a1ee6ab50001c8713014084301a501e4087b0021 []
def a526 := C 0xa03893502a1049fd06ab50001a54303040814307101c809710022 [Z a524,Z a525]
def a527 := C 0x808ce02e8010492a066e00001a5430304081430327101a90a7d0022 [Z a516,Z a519,Z a518,Z a515,Z a517]
def a528 := C 0x3a01860001c004a78e6bdb00028b01b6323008034301a901dc02ce0a01a3001f []
def a529 := C 0xd54006104a5ba6bd800028b01b6713208034301a901dc02b10a01a6001f []
def a530 := C 0x3802dd036204a5b96bd80001dc01a943030830327101b6028b0a019a0020 [Z a529,Z a528]
def a531 := C 0xb771a0104a8e46bdd0001dc4303050830327101b602a90a018e0020 []
def a532 := C 0x62571f1504a4e26bb90001dc01a9050830327101b6028609018c0020 []
def a533 := C 0x160182210a04a3df6b980001b67132140805034301a901d90a01860021 []
def a534 := C 0xe41120304aafd6ca20001c771323014054301c908730021 []
def a535 := C 0x4f019b196e04ada36ce900028601c83014080501c90382080183001f []
def a536 := C 0x24d004f04aebe6d8200028601c8713014080401c90388090194001f []
def a537 := C 0x1be350001f304ac9e6ce900028601c87130140801c902f808018d001f []
def a538 := C 0x801af480104b3876dfc0001c830140804034301c902ce02f10a0198001d []
def a539 := C 0x4e01893e0204b0be6dbc0002ce01c9430304081401c8028b02d80a01a0001e []
def a540 := C 0x7c02874a4e04b2ba6dfc0002ce01c943030408143001c802e90a0197001e [Z a538]
def a541 := C 0x7801a2071104b5ac6ec60002d801c943087101c802db02f10801a3001c []
def a542 := C 0x4002be077504b4c86ec600028b01c871140804034301c902d80a0197001f [Z a541]
def a543 := C 0x75048b018a0304b0bd6dbc00028b01c830140804034301c902ce0a0192001f [Z a539,Z a540]
def a544 := C 0x603bc4e0c04ac926ce60001c904050814307101c80286097b0020 [Z a537,Z a535,Z a536]
def a545 := C 0x23018c070104b8946ed10001c943040514307101c8029a0901830020 []
def a546 := C 0x2607d201990604afce6db40001c94303040814307101c8028b0a01890020 [Z a543,Z a542]
def a547 := C 0x144004504b7d06ed10001c9430414307101c80299087d0020 []
def a548 := C 0x178040304baaa6efc0002a9430408307101c8028b02bc090197001e []
def a549 := C 0x25029e0b0b04b9f56ef80001ca01a9430408307101c8028b09018d0020 [Z a548]
def a550 := C 0x25018c032c04bee76f960002db02a901c8084301d902bb02e90801a8001b []
def a551 := C 0x1820190033104c28e6fb50002fd02e002a901c8140402fb02fe0801b30017 []
def a552 := C 0x337b192104c1916f9c0002f102e002a901c814080402bb02f50901b30019 []
def a553 := C 0x376d030a04c08e6f990002e902bb4304081401c802a902eb0901a4001a []
def a554 := C 0x3203f81f2204bff66f990002bb028b4304081401c802a902e009019e001c [Z a553,Z a552,Z a551]
def a555 := C 0x706bd250104bddc6f9300028b01d9430304081401c801fc02a90a019a001e [Z a550,Z a554]
def a556 := C 0x607a0310404bd806f8b0001fc01c8140804034301a901d9028b0a0195001f [Z a555]
def a557 := C 0x401ac4a0a04c9a2709e0001e530080504034301a901dc02ce0a018c001f []
def a558 := C 0x16c041704c6b66fec0001e571300804034301a901dc02b80a0196001f []
def a559 := C 0x4870120104c7f4708c0001e5713008050301a901dc02c8090189001f []
def a560 := C 0x4a700001ba04ccbf70fa00028b01dc01a943030801c801fc029309019d001e []
def a561 := C 0x5c620c1f04ce9f718f00028b01dc430304083001c801fc02a90a019d001e []
def a562 := C 0x5302cc2101bb04ccbe70fa0001fc01c8300804034301a901dc028b0a0198001f [Z a560,Z a561]
def a563 := C 0x1bb5a090604cbe470f10001fc01c83008050401a901dc028609018a001f []
def a564 := C 0x101ab0401ab04c58a6fd10001dc01a9430508307101c801e409018c0020 []
def a565 := C 0x1204e3440704cbe370f10001dc01a943030405083001c801fc0a01870020 [Z a563,Z a562]
def a566 := C 0x197049e019c0104c6b56fd50001dc01a94303040508307101e50a01830020 [Z a558,Z a559,Z a557]
def a567 := C 0x7018500018c04cade70f10001dc01a9430304057101c801f40901840020 []
def a568 := C 0x1b0192510104d3d371ee07ffffe001fc30140804034301a901e5028b0a018e001f []
def a569 := C 0xa02a96f7d04d2d771ee0001e501a94303040508143001fc0a7d0020 [Z a568]
def a570 := C 0x1ac08c1463c04bcc86f8b0001c87114080504034301a901d90a7f0021 [Z a556]
def a571 := C 0xb0184060304d0f671d40001c871301408054301a901e40901810021 []
def a572 := C 0xc0de302920d04ac916ce60001c8713014080504034301c90a780021 [Z a544,Z a546,Z a547,Z a545]
def a573 := C 0x3039901a00b04d1fa71da00713014080504034301a901e50a780021 [Z a569]
def a574 := C 0x490194261d04d8b074a50002bb430408143201c902a602e0090194001c []
def a575 := C 0x3a02a56e1b04d7ae73dd0001d943030408143201c901fc02a60a0190001e [Z a574]
def a576 := C 0x503ca018e7604d6d373dd0001d94303040508143201c901fc0a7e0020 [Z a575]
def a577 := C 0x101a50a0504daca74ef0001e401c9323008054301dc02ce09018f001f []
def a578 := C 0x7019500019c04ded975ac00028b01dc4304303201c901fc029a09019d001e []
def a579 := C 0x19c019c1b0404ddbd759100028b01dc4303083201c901fc0293090197001e []
def a580 := C 0x3103b4490504ddbc75910001fc01c932300804034301dc028b0a0192001f [Z a579,Z a578]
def a581 := C 0x101ab101f04dbf474fd0001dc43030405327101c901f4097e0020 []
def a582 := C 0x1c07a701ab2b04daa474ef0001c9713230080504034301dc0a7c0021 [Z a577,Z a581,Z a580]
def a583 := C 0x7901b0370c04d5a073a60001c97132300805044301ca09760021 []
def a584 := C 0x4606dc018a0b04a3de6b980001a9430305081430327101b60a7e0022 [Z a533,Z a532,Z a530,Z a531]
def a585 := C 0x101d6274604aaba6ca20001a943051430327101c708720022 [Z a534]
def a586 := C 0xb732c0c04a2eb6aec0001a94304051430327101b409770022 []
def a587 := C 0xd298f06dd0104ac906cc90001a9430304050814307101c80a770022 [Z a572,Z a549,Z a570,Z a564,Z a566,Z a567,Z a565,Z a571,Z a573]
def a588 := C 0x1739190104e4af77a00001e501b64305087101dc02e0080187001e []
def a589 := C 0x3d01d8340204e4ae77a00001dc710805034301b601d901e5090186001f [Z a588]
def a590 := C 0x455005904e3d777a00001c8713008054301b601ca08770021 []
def a591 := C 0x5b019a460604e2bb76da007132301405044301b408640023 []
def a592 := C 0xd10cb048c0204929f66e000713230140804034301a5096a0023 [Z a527,Z a521,Z a523,Z a526]
def a593 := C 0x2c06d401c30104878e64b1007130140805040343018909620023 [Z a506,Z a505,Z a508,Z a507]
def a594 := C 0x3803a9635b04e3d577a000713230140805034301b6096b0023 [Z a590,Z a589]
def a595 := C 0x63fd10bee0d04a2ea6aec0071323014080504034301a90a700023 [Z a586,Z a584,Z a585,Z a587,Z a583,Z a576,Z a582]
def a596 := C 0x2d03dd522c048de265f40071323008050443018c08600023 [Z a511]
def a597 := C 0xa01b2293004e8b8788f007832300805034301a908610023 []
def a598 := C 0x160183082504eba678be0001a50304081430327901a9096f0022 []
def a599 := C 0x101a3050704edfa78d80001c803050814307901b601c909780020 []
def a600 := C 0x3101ab450104f0df78f50001a90304050814307901c809690022 []
def a601 := C 0x96e022804ed8a78d60001a904051430327901b408690022 []
def a602 := C 0x4a029e1d0904edf878d80001a90305081430327901b609700022 [Z a599]
def a603 := C 0x6c6d060204e9f278b80079301408050403018908540023 []
def a604 := C 0x2901e4182604eba578be007932301408040301a5085c0023 [Z a598]
def a605 := C 0x25058d642904ed8978d600793230140805040301a909620023 [Z a601,Z a602,Z a600]
def a606 := C 0x2471460104f2e779be00323014080343019707530023 []
def a607 := C 0x52019c030104f5be7a9b0001a901a5430308143001a801b60901800020 []
def a608 := C 0x2029b0b0204f5b97a9700018930140804034301a5085e0023 [Z a607]
def a609 := C 0x4b710001bc04f3ff7a970001893008050443018c07540023 []
def a610 := C 0x260b713d60204878d64b100430304050814303271095d0024 [Z a593,Z a596,Z a592,Z a595,Z a591,Z a594]
def a611 := C 0x2404a73d01bd04f3fe7a970043030405081430018908510024 [Z a609,Z a608]
def a612 := C 0x302ad310204e7c478870043030508303278074e0024 [Z a597]
def a613 := C 0x1708ca01840304e9f178b8000304050814303279084f0024 [Z a603,Z a604,Z a605]
def a614 := C 0x22018c3d2b04f8f47aed00713230141008047c085e0023 []
def a615 := C 0x1502a9694304f8dc7aed004504081014303271085b0024 [Z a614]
def a616 := C 0x470240104fffb7ce00001bb0189711008050301a901d2097c001f []
def a617 := C 0x401f9630e04ff887ca50001897110080503477801a909740021 [Z a616]
def a618 := C 0xe7b370204fe8d7bee007110080503477801a808620021 []
def a619 := C 0xd4f041704fd817be8007847050832710184075f0022 []
def a620 := C 0x6d03b501af0d04fdd07bec0078470305081071018908610022 [Z a618,Z a617]
def a621 := C 0x7661d190582ec7db2000189711410080347019708660021 []
def a622 := C 0x85a04400584a37dec0001897114100803477d01a909780021 []
def a623 := C 0x7601ab0c580585f07e860001a94710143271019701b4087b0020 []
def a624 := C 0x602a53e2b0582da7db2007d470308101471018908650022 [Z a621,Z a622]
def a625 := C 0x5a6f16060584ff7df0007d4708103271018c07630022 []
def a626 := C 0x6e018f0001fd0589d27ebe0001a901a504081071018c01a801bb090188001e []
def a627 := C 0x3302ab2a070588f17e94000189470405081071018c08620022 [Z a626]
def a628 := C 0x8019f02400587d17e9200713214080504470184085d0023 []
def a629 := C 0x5e05a701ca1804fd807be8007132100805034778085c0023 [Z a619,Z a620]
def a630 := C 0x4005aa605e0582a77db200713214100803477d08600023 [Z a624,Z a625,Z a623]
def a631 := C 0x1901860c0b04fbf97bdc004704050814325b074a0024 []
def a632 := C 0x570faa03b31904fcff7be800470304050810143271095a0024 [Z a629,Z a630,Z a628,Z a627]
def a633 := C 0x2018f1210058db37fc70001a95b323014084d7101b60901830021 []
def a634 := C 0x5702bf4a02058da17fb1005b32301408044d7108620023 [Z a633]
def a635 := C 0x30eaf068e1603f8dd5ea300301410080504034008480025 [Z a500,Z a499,Z a501]
def a636 := C 0x4471cf16bc0304878c64b1003230140805040343084c0025 [Z a610,Z a612,Z a613,Z a606,Z a611]
def a637 := C 0xc039d6f4404f8db7aed0032301410080445074a0025 [Z a615]
def a638 := C 0x1f0197bc21d81703f8dc5ea300030405081014303208470026 [Z a635,Z a636,Z a637,Z a631,Z a632,Z a634]
def a639 := M 0x5019f2b010592d20180d8019aa83d3214100403063d0126 [] []
def a640 := M 0x5018725010593f50181830040141008050403073d0126 [] []
def a641 := C 0x1019016010590d601808a0031140805040306310027 []
def a642 := M 0x182797099b0103d1c45588002c141008050406360127 [Z a448] [P a484]
def a643 := M 0x203a10194010591e60180a00032141008050403073c0127 [] [P a639,P a640]
def a644 := C 0x4501920001d70596ba0181d400621e080604437107500024 []
def a645 := C 0x2018a04070595ae0181cd0016100806043f06370026 []
def a646 := C 0x66004050598b40181d9001e1610044805350026 []
def a647 := C 0x1e6508450599f00182960001a9651e1908037101b6086c0022 []
def a648 := C 0x2c01ef1f670599ce01829600651e1908040371074b0024 [Z a647]
def a649 := C 0x101c00001c1059ccb0182de0071030408191e470185085b0023 []
def a650 := C 0x5901822301059fac0183b10001a9321e19080401de07590023 []
def a651 := C 0xf0198185705a29401849a000408191e323c637108600023 []
def a652 := C 0x45680001ad05a4ec0184e80001a9018703083c6d71018901b6090189001f []
def a653 := C 0x370281550105a4a30184c40001870304083c6d71018908680021 [Z a652]
def a654 := C 0x2f0189344905a6e90185bb00716d3c1e080403018908610022 []
def a655 := C 0x2d3614c0c05a98601869c0001890308193c7175018701a90901800020 []
def a656 := C 0x2d001c7750505a8a30185f300018775713c1908030189086d0021 [Z a655]
def a657 := C 0x4f01890001d805aae20186e8000308191e3c7175018908660022 []
def a658 := C 0x4203d7750705a8a10185f30075713c321e19080308610023 [Z a656,Z a657]
def a659 := M 0x205b702b50105a8a00185ef00713c321e1908040308570124 [Z a658] []
def a660 := C 0x58018c2b4605a1870183ef00573c321e190403074d0024 []
def a661 := C 0x1d03e401ab0405a4a00184c4006d3c321e080403074b0024 [Z a653,Z a654]
def a662 := C 0x143120c05afd90189c20002d001c8040608193f02bb038a090194001d []
def a663 := C 0x4e01d2650105aef601899c0002bb3f1908060401c802d00875001e [Z a662]
def a664 := C 0x350299770305aec801898a0004060819323f4e71085b0023 [Z a663]
def a665 := C 0x19d019e320405b1ee018a830071533f190804030189085f0022 []
def a666 := C 0x6568062005b489018ab5007153321908040301a4085f0022 []
def a667 := C 0x4c039d380505b1ed018a830003040819323f5371085a0023 [Z a665,Z a666]
def a668 := C 0x18356091105b5c5018abb0001850304193f57710189086a0021 []
def a669 := C 0x3af01b0051505b789018ac40071573f190604030189085f0022 []
def a670 := C 0x19a01ba0002d405b994018ac900040819323f5e7107550023 []
def a671 := C 0x2d503d10e1405b5c2018abb00573f321906040307490024 [Z a668,Z a669]
def a672 := C 0x603a5790405aec701898a004e3f3219080604074a0024 [Z a664]
def a673 := M 0x1437270405ae800188e300483f3219040306430124 [] []
def a674 := C 0x2e5500018305bae5018ac900633f3219080604074b0024 []
def a675 := M 0x1a019301860105bceb018bc80001a948401e19040307540123 [] []
def a676 := C 0x5b61200105c09f018cd70002aa01c90608191e7101b602ba09018f001d []
def a677 := C 0x1201c8220d05c093018cd70001b671401e19080601c902aa090184001e [Z a676]
def a678 := C 0x1d019f030305be95018cce00714e4019080604018708600022 []
def a679 := C 0x6202f22d1105c08f018cd700714e401e1908060401a9096c0022 [Z a677]
def a680 := C 0x2e05a2360505be93018cce004e401e1908060407480024 [Z a678,Z a679]
def a681 := M 0x1201e401893e05bca2018bc50048401e19040306410124 [] [P a675]
def a682 := C 0x186018c00029205c7bc018e830001a97104194e5c018701c8087b001f []
def a683 := C 0x1c301b4051e05c9b0018e830001e701a804191e5c01a901fc087e001d []
def a684 := C 0x19502b3056f05c8df018e83005c4e1e19047101a807600020 [Z a683]
def a685 := C 0x7501fd0002f205c6dc018e8300710419324e5c018707610021 [Z a682]
def a686 := M 0x2208cf02854005bca0018bc500401e190806040307400125 [Z a680] [P a681]
def a687 := M 0x400ea102e20505adff0188e3003f32190806040307420125 [Z a672,Z a667,Z a671,Z a670,Z a674] [P a673]
def a688 := M 0x50cf9058f0105a1860183d4003c321e1908040307460125 [Z a660,Z a651,Z a661] [P a659]
def a689 := C 0x701a0322205c4ef018dca0042321e1908060307460025 []
def a690 := M 0x505ca0a0105c6d8018dfe0048321e19040306400125 [Z a685,Z a684] []
def a691 := M 0x32cff0b8c01059fa50182fc00321e1908060403073f0126 [Z a650,Z a689] [P a688,P a687,P a686,P a690]
def a692 := C 0x102dd2102059cc80182db00301e1908060403073d0026 [Z a649]
def a693 := C 0x4c0189044505cdd9018e9f0001c901a54004191f7101db0878001e []
def a694 := C 0x5d0293074605cdd8018e9f00711f1904405c01a501c90873001f [Z a693]
def a695 := C 0x157f062a05d09e018ea60001b601a95c40051901aa01fc080180001e []
def a696 := C 0x74029f242d05d09b018ea600711f190504405c01a908650021 [Z a695]
def a697 := C 0x5905cf2b019805cd86018e9f001f190806050440073f0025 [Z a694,Z a696]
def a698 := C 0x697e055005d2de018eca0032040819222c3c074c0024 []
def a699 := M 0x1e732ec0ca1010599cb0181fe001e190806040306320127 [Z a648,Z a692] [P a691]
def a700 := C 0x601e4055305d2db018eca0022190806040306310027 [Z a698]
def a701 := C 0xf019d040205d58a018ed70001a9321a10042c3c018701fc097e0020 []
def a702 := C 0x5001b71a5005d6c6018edf00711e1a10042c3c018908640022 []
def a703 := C 0x2e0019f0003ff05d9be018f9300713c2e041e325b01a9086e0021 []
def a704 := C 0xc01bf0001cb05dbf2018f93003f2e0406325b06460023 []
def a705 := C 0x1cc02df0004ab05d992018f9300321e1004032e3c07490024 [Z a703]
def a706 := C 0x4ad04973e0705d4f9018ed5001e1a1006042c063a0026 [Z a701,Z a702]
def a707 := C 0x10d9101970a03be8652d000131006050403062d0028 [Z a429,Z a440]
def a708 := M 0x93bde0cf8010599990181dd00190806050403062d0128 [Z a697,Z a700] [P a699]
def a709 := M 0x301c9f22dd00103cb9753e700141008050403062f0128 [Z a445,Z a638,Z a641] [P a642,P a643]
def a710 := C 0x1049026030595890181b700161008060504062f0028 [Z a645,Z a644,Z a646]
def a711 := M 0xa02d28941db016bfd10f50012100806050306300128 [Z a426,Z a427,Z a428,Z a415,Z a424] [P a425,P a423,P a414,P a418,P a416,P a417,P a419,P a420]
def a712 := C 0xe0183042405dfe4018fd3005032030812377107530024 []
def a713 := C 0xe01a30e0605e2a101908c0001fc01a94001031101e2028208780020 []
def a714 := C 0x5402af382305e1f4018ff700713d121103014001a9085f0023 [Z a713]
def a715 := C 0x18803bd3d0105e1cf018ff5003d1211030140063b0025 [Z a714]
def a716 := C 0x202b02c1005df9e018fc90032010305081237073d0026 [Z a712]
def a717 := C 0x3401ae160405e6900190b20001030508111240073a0026 []
def a718 := C 0x2908ac7f1105df9d018fc9001211080503013207390027 [Z a716,Z a715,Z a717]
def a719 := C 0x601ab042205e7d00190c80001030408111e062d0028 []
def a720 := C 0x18f019f034e05e9f30190e60001893c2d01132c7101a5086d0021 []
def a721 := C 0xa02c2054f05e9f20190e600712c1305012d3c018908600022 [Z a720]
def a722 := C 0x3703d51a0305e9aa0190e30001050612132c06330027 [Z a721]
def a723 := C 0x6018e501405eebe0191ca0001a9521e1208030101c8085e0023 []
def a724 := C 0x25a230105f0a90192a40071321e1412030101f5085e0023 []
def a725 := C 0x15019b1d1d05f2a80192e80001a90103121457018701c808680022 []
def a726 := C 0xb381b1605f4b601939300571e1412030101a8074d0023 []
def a727 := C 0x7601e3480205efec0192a000010312141e32577108580024 [Z a724]
def a728 := C 0x1e01bb420105f3ea01938700010312141e570189074c0024 [Z a726]
def a729 := C 0x1029b1f7605f1cf0192e8000103121432570187074e0024 [Z a725]
def a730 := C 0x1a30190432405f8dc0194bf0002a501890308141e7102c308780020 []
def a731 := C 0x1d02cc490b05f8a60194b9000282711e140803018902a508750021 [Z a730]
def a732 := C 0x3a4f210e05f7a8019498000189030812141e6101fc08650022 []
def a733 := C 0x34d1e0705ffaa01968a0002bb01c9030812141e01c8038e09018e001e []
def a734 := C 0xb34200105fef20195ea0002bb01c9030812141e6101c8038a0a019d001e []
def a735 := C 0x101a550130684cc0197d200038a02d601c90308147101c802dd038f0a01c8001a []
def a736 := C 0x27d1b2b06839d0197b10002dd01c8711e14080302d6038909019d001b []
def a737 := C 0x2d018577010682960196ba0002c301c81e14080301c902a502ce090197001d []
def a738 := C 0x2018d08080681880196b20002a501c903141e01c8028202b908018c001e []
def a739 := C 0x1905d601f3090681870196b200028201c8711e14080301c902a509018b001f [Z a738,Z a737,Z a736,Z a735]
def a740 := C 0x5802ae01910305fe8a0195a10001c9030812141e6101c801fc097b0020 [Z a734,Z a733]
def a741 := C 0x3771c0805fd930195850001c903081214617101c801fb0901810020 []
def a742 := C 0x3a019d03230687db0198c60001ca01a9081e617101c802820801870020 []
def a743 := C 0x18b01ae11040689ae0198c90002a901e51e12080301dc02a502ce090197001d []
def a744 := C 0xf018d022b068bbc0198da0001dc01a90308121e6101c801fc0901850020 []
def a745 := C 0x501b62001068cd70198dc0071611e1412080301a901e509760021 []
def a746 := C 0x103d4132f0689830198c90001c871611e12080301a901dc0901800021 [Z a743,Z a744]
def a747 := C 0x2f02890b090686fa0198be0001c871611e120801a901ca087a0021 [Z a742]
def a748 := C 0x101851307068e950199800001c97161321e120801ca08740021 []
def a749 := C 0x181029e3708068e9401998000030812141e32617101c9096f0022 [Z a748]
def a750 := C 0x8118303fb0a05fd910195850001a9030812141e617101c809750022 [Z a741,Z a740,Z a739,Z a747,Z a746,Z a745]
def a751 := C 0x78019000028805fb93019585007161321e1208018c075e0023 []
def a752 := C 0x288049101880605f7820193fd0071611e14120803018908600023 [Z a732,Z a731]
def a753 := C 0x79149704b27805fca3019585007161321e1412080301a9096e0023 [Z a750,Z a749]
def a754 := C 0x1701a9252d0691b90199cb00030812143261018707510024 []
def a755 := C 0x2d5614500690e30199b70003141e32617e064b0024 []
def a756 := C 0x185d02090693fd019a8700028201081432637101a9038709018e0020 []
def a757 := C 0x1018e12360697cf019acc00038a02bb018908121e6302be03900901b8001c []
def a758 := C 0x402a3331e069786019ac80002be02a9631e141208018902bb038a0a01b3001d [Z a757]
def a759 := C 0x2103b378010696ff019aaf0001fc0189010812141e6302a9097c0020 [Z a758]
def a760 := C 0xb0195061a069ab9019ba70001a971631e14080101890282097f0021 []
def a761 := C 0x2af05d5019c06069684019aa5000189010812141e637101a909720022 [Z a759,Z a760]
def a762 := C 0x1801fd08530693b3019a870071633214120801018708610023 [Z a756]
def a763 := C 0x2ae06aa01b2180695b0019a8f0071631e141208010189085f0023 [Z a761]
def a764 := C 0x1b009b401ba620693a4019a8700010812141e326371085a0024 [Z a762,Z a763]
def a765 := C 0x1cd5b0002a8069f8a019bc600018c713212018701a301c90775001f []
def a766 := C 0x7602850304069eb7019bc300018c713212018701a306610021 [Z a765]
def a767 := C 0x1a501a7075106a0e1019bc60001c801870312147101c201c9087a001e []
def a768 := C 0x5019c026e069d9a019bc10001870312146c71018907610022 []
def a769 := C 0x1f67a035006a2dd019bcd00018c711e12018901a3065f0021 []
def a770 := C 0x25d005f06a4ee019bd00001c201a8121e7101a901ca0776001e []
def a771 := C 0x3702970401b206a49b019bd00001a3711e14120301a8075d0021 [Z a770]
def a772 := C 0x5205c20c6f069d99019bc100716c321412030187075c0023 [Z a768,Z a766,Z a767]
def a773 := M 0x1019f384e06a7eb019bf40001877e713214030107590123 [] []
def a774 := M 0xa02bb782106a7c9019bf2007e71321e14030107520124 [] [P a773]
def a775 := C 0x1019a200106aa8d019cea00018071321e14120301085a0024 []
def a776 := M 0x305c502970106a7c8019bee0071321e141208030108510125 [Z a775] [P a774]
def a777 := C 0x2706f601dd0305efeb0192a00057321e1412030107470025 [Z a727,Z a729,Z a728]
def a778 := C 0x3a09f82d71069d97019bc1006c321e14120306440025 [Z a772,Z a769,Z a771]
def a779 := C 0x631cc2068a2705f6e10193fd0061321e14120803074a0025 [Z a752,Z a751,Z a753,Z a755,Z a754]
def a780 := C 0x301fb5a1c05edf00191c60052321e1208030107440025 [Z a723]
def a781 := M 0x1d3fcf0df10105edef0191aa00321e141208030107400126 [Z a780,Z a777,Z a779,Z a764,Z a778] [P a776]
def a782 := C 0x5901b4050406afd6019fe00071010508141f2d01a908590024 []
def a783 := C 0x1a601a6104606b19d019fe50001050812141f32073f0026 []
def a784 := C 0x56d020406b5fa01a0ba0001c8710103082d5601a901dc097c0020 []
def a785 := C 0x101e1330406b58a01a0890001a9562d140803017101c809710021 [Z a784]
def a786 := C 0x1802d6375106b4bd01a089007132010308142d5601a9096a0022 [Z a785]
def a787 := C 0x1501b90201a406b2c5019ff50001081214222c06390026 []
def a788 := M 0x5762b0106b8d101a1a540802d2c1408050106380126 [] []
def a789 := M 0x1240ef0ea40105edee0191a6001e141208030106330127 [] [P a781]
def a790 := C 0x1a503e72b1206aedd019fca001f141208050106320027 [Z a782,Z a783]
def a791 := C 0x5059901ae01a506b2c4019ff50022141208030106320027 [Z a787,Z a786]
def a792 := M 0x301d52d0206b8d001a1a540802c141208050106350127 [] [P a788]
def a793 := C 0x1059293005ed860190fd001a141205030106300027 []
def a794 := C 0xe0180571406bcaa01a2900032030812153c01a407500023 []
def a795 := C 0x195f007806bed201a2f40001c4400308121e3c01fc08690021 []
def a796 := C 0x19028d1d0806bdc201a2eb0040030812151e3c71085a0023 [Z a795]
def a797 := C 0x101b2171406c1ab01a3a60001b3713f08064001a90282087a001e []
def a798 := C 0x3202ae346606c0d901a3a600400608123f71019107590021 [Z a797]
def a799 := C 0xd03a83401bb06c08401a3a600713f120806407a07580022 [Z a798]
def a800 := C 0x1f01980001b706c5d201a3e10001b301a45c127101a901c8077a001c []
def a801 := C 0x5a02b00301bb06c5ce01a3e1005c3f1232710191065a0020 [Z a800]
def a802 := C 0x2c104c63b01bd06c08201a3a6003f15120806034007450024 [Z a799]
def a803 := C 0x4308943e01be06c08101a3a6003203060812153f07440025 [Z a802,Z a801]
def a804 := C 0x280cbd01dc2106bbf301a288001e15120806033207410026 [Z a794,Z a796,Z a803]
def a805 := C 0x5f78033d06babd01a285001e151208062c063b0026 []
def a806 := C 0x6f58025806c98601a3e9004d2d2608062c3201a908640022 []
def a807 := C 0xf028b072506c8b301a3e4002c050608262d063b0025 [Z a806]
def a808 := C 0x32740001a606cbf601a3fe0001e501876208012d3c01c901fc090189001c []
def a809 := C 0xc60042306ce8a01a4980001c901a83c2d01081e6202ce090184001d []
def a810 := C 0x50292222a06ccf201a3fe00713c2d01081e62018908660021 [Z a809]
def a811 := C 0x604b12d0206caf201a3f700321e1608012d3c074a0024 [Z a808,Z a810]
def a812 := C 0x564120606cfa301a4a40032160806012d3f07460024 []
def a813 := C 0x3a2d041b06d28901a4c1007132062c2e3f01c107620020 []
def a814 := C 0x101bc047106d1b301a4c1003f2e2c01062d3271085f0021 [Z a813]
def a815 := C 0x2378150106d2ef01a4c52080803f2c01062d327f07530021 []
def a816 := C 0x3c01ae050f06d6df01a5a700712d1e06012c2e4001a909700020 []
def a817 := C 0xf01ab045206d5b401a5a300712d062c2e40018e07600020 []
def a818 := C 0xc049d120406d4bc01a5a0002d1e06012c2e40074c0022 [Z a817,Z a816]
def a819 := C 0x7806be4a0606caee01a3f700161208060501062e0028 [Z a811,Z a812]
def a820 := M 0x3f4db611883105ed850190fd00141208050301062e0128 [Z a793,Z a790,Z a791] [P a789,P a792]
def a821 := C 0x2f07e0737806d1ac01a4c1001a1206050301062d0028 [Z a814,Z a815,Z a818]
def a822 := C 0x19761070406dab401a5ca003f2c040814157101a808610021 []
def a823 := C 0x4c801b5053f06dbed01a5d1007132151408042c01a408600022 []
def a824 := C 0x3f0281074c06d9ec01a5ca0071151408042c3f018908600022 [Z a822]
def a825 := C 0x3e104c80c7706d9c101a5ca0032151408042c3f074a0024 [Z a824,Z a823]
def a826 := C 0x1bd01b20002ef06defb01a5d600322c14252e3f064c0022 []
def a827 := C 0x5402a10002f506def501a5d6001a1405040301062c0028 [Z a826]
def a828 := M 0x208e101ce2b58d20ec3000e0806040301062a0129 [Z a81,Z a80,Z a85] []
def a829 := M 0x1870a314e80105e9800190cc00120806050301062b0129 [Z a722,Z a805,Z a804,Z a807,Z a819,Z a821] [P a820]
def a830 := C 0x20ac9640261b31091000f080605030106290029 [Z a86,Z a90,Z a94]
def a831 := C 0x2b4dd10cf7040b8101cc000d080605040301072e0029 [Z a29,Z a28,Z a79]
def a832 := M 0x204f2bc7ebe026bfc10f500100806050403062c0129 [Z a707,Z a710,Z a706,Z a705,Z a704] [P a711,P a709,P a708]
def a833 := C 0x10ac801990205deb8018fb30011080504030106280029 [Z a718,Z a719]
def a834 := C 0x14b0a2106e48a01a5f70001c83c0405093301c907580022 []
def a835 := C 0x201fa400106e3e401a5ef003c320405093301a907500024 [Z a834]
def a836 := C 0x2877e035d06e79201a6df0001854004050971018b01c9086c0020 []
def a837 := C 0x7202ab070106e6fa01a6db0001854004050971018b07580022 [Z a836]
def a838 := C 0x20193160206e5e601a6c50071330906407d064e0023 []
def a839 := C 0x2af73057106ea9d01a6e800710906050440018b074d0023 []
def a840 := C 0x247200019606eca901a6ed00320506335f05390024 []
def a841 := C 0x402fb6b2206e2e901a5da0033090504323c063d0025 [Z a835]
def a842 := C 0x28505d6280406e5e401a6c50033090605044006370025 [Z a838,Z a837,Z a839]
def a843 := C 0x220ab501932306e2e801a5da0032040506093306360026 [Z a841,Z a842,Z a840]
def a844 := C 0x24019d042006e1ca01a5d6002706050428052d0027 []
def a845 := C 0x5b01b90401a506ee9701a6f200400405063641063e0024 []
def a846 := C 0x1b10cc2019c2106e1c901a5d600040506092705280028 [Z a844,Z a843]
def a847 := C 0x39019d0c5b06f0e201a78b000306090c1e05290028 []
def a848 := C 0x1570110506f3e501a7b50001e52805060d2c0282075c0022 []
def a849 := C 0xc01af143406f3af01a7b2002c120d06052801e5074f0023 [Z a848]
def a850 := C 0x2d02be380106f2b901a799002c120d0605283207470025 [Z a849]
def a851 := C 0xd01a6122d06f4f701a7d1002c120d060536063b0025 []
def a852 := C 0xa77060406f88001a8940001a5712d0d06037701c8086d0021 []
def a853 := C 0x4901aa273006fbab01a8b30001c8770305060d2d7102a909780020 []
def a854 := C 0x303b020e06faf001a8b10001c877030d2d7101a9029f087e0020 []
def a855 := C 0x401a80a3f06fdab01a8de0001c9773203060d2d71028b097e0020 []
def a856 := C 0x166024f06ffb201a8f60001c97732030d2d71029f08780020 []
def a857 := C 0x235b007e0780bf01a98d0001c977320305062d7102b0097d0020 []
def a858 := C 0x1569062b0784cc01aa9200028b712d0d06033201d002a9090185001f []
def a859 := C 0x38019a25150781a801a98d0001d0320305060d2d01a901fc09740020 []
def a860 := C 0x7601f373210783da01a9b60001d03203060d2d7101a9028b0901800020 [Z a858]
def a861 := C 0x215b02190782ff01a9b40001d003050d2d7101a9028808720020 []
def a862 := C 0x2646041c07898e01aaf800028b01d8773203062d01a902bb090191001e []
def a863 := C 0x1101ad17350788bc01aae50001fc01a92d0603327701d8028b09018e001f [Z a862]
def a864 := C 0x4202d6256107889001aae50001d877320305062d01a901fc097d0020 [Z a863]
def a865 := C 0x400392313706fa9801a8ad0001a9712d0d0605037701c809730021 [Z a854,Z a853]
def a866 := C 0x1603fd2f4006fdaa01a8de00712d0d060503327701c9096d0021 [Z a855,Z a856,Z a857]
def a867 := C 0x101851e1f07878a01aaab0001a9712d0603327701d508720021 []
def a868 := C 0x1f7c023507868e01aaa90001a9710d0503327701d1086d0021 []
def a869 := C 0x3504e7019c160781a701a98d0001a9712d0d0605033201d0096f0021 [Z a859,Z a861,Z a860]
def a870 := C 0x3019c2c02078ea701abb70001d00305060d2d7101e508640020 []
def a871 := C 0x2018e140188078d9901aba30001d00305062d7101c801d8086f0020 []
def a872 := C 0x19e03aa6a03078ca601ab8d0001c8712d0d06050301d008630021 [Z a871,Z a870]
def a873 := C 0x380298190506f7ff01a89400773203060d2d7101a508660022 [Z a852]
def a874 := C 0x46e0072078bb701ab8d007732050d2d7101ac07600022 []
def a875 := C 0x4f03fa6a04078ca501ab8d00770305060d2d7101c808600022 [Z a872]
def a876 := C 0x7211a002e03806fa9701a8ad0077320305060d2d7101a9096c0022 [Z a865,Z a866,Z a869,Z a868,Z a867,Z a864]
def a877 := C 0x5c5c0001b80793bd01ac960001fc01c92d0d0328018501e5028b090191001d []
def a878 := C 0x6028407010792eb01ac8f0001c9712d0d050328018501e5097b001f [Z a877]
def a879 := C 0x5a03af0e030791f101ac8b000185322803050d2d7101a909720022 [Z a878]
def a880 := C 0x101b4230607978201acb800280305060d2d7101a801c9096e0020 []
def a881 := C 0xd02d529070796c701acb600280305060d2d7101a8085a0022 [Z a880]
def a882 := C 0x7741d270795d301ac990001892803060d2d7101a508660022 []
def a883 := C 0x5804b622020790ec01abf700712d0d050328320185085f0023 [Z a879]
def a884 := C 0x7f04cd49580795a201ac9900712d0d06050328018908590023 [Z a882,Z a881]
def a885 := C 0x2199803e33006f7d401a89400712d0d060503327708590023 [Z a873,Z a876,Z a874,Z a875]
def a886 := C 0x2e01962801079af201ace600018503050d2d77018907580022 []
def a887 := C 0x695a0a02079cfa01ad940001853203050d2d7701a908660022 []
def a888 := C 0x2c78030a079eb301ad9e0001a5772d0d060301a8075b0021 []
def a889 := C 0x1b701930518079feb01ada3000305060d2d7701a8074e0022 []
def a890 := C 0x19d03c40a69079dd401ad9e00772d0d0605030189074d0023 [Z a888,Z a889]
def a891 := C 0x6902e33802079af101ace600772d0d050332018507530023 [Z a886,Z a887]
def a892 := C 0x31018d1a0206f6c601a7fa0032280305062d69074b0024 []
def a893 := C 0x3239d04d23106f7d301a8940032280305060d2d7108540024 [Z a885,Z a883,Z a884]
def a894 := C 0x152bdb05c30106f6c501a7e5002d0d060503283207430025 [Z a892,Z a893,Z a891,Z a890]
def a895 := C 0x19b72161007a5c901adde0001c93603050d3c01c8028208700020 []
def a896 := C 0x19801a5180207a59901addc0001c83c120d05033601c908630021 [Z a895]
def a897 := C 0x102bf1a0307a59801addc0001a93603050d123c01c808620022 [Z a896]
def a898 := C 0x401871d0207a49001adbf003c32120d033601a507550023 []
def a899 := C 0x4104f0670107a3a001adaa003603050d12323c07480024 [Z a898,Z a897]
def a900 := C 0x1ae01b7374107a89001ae9100360305060d124007420024 []
def a901 := C 0x1a79335207aaa301aec80032120d0503283c07470025 []
def a902 := C 0x32cda05c50206f6c401a7e500280305060d2d06360026 [Z a894]
def a903 := C 0x2018a0e1f07abef01af810001a94d2d09062c327101d8097e0021 []
def a904 := C 0x602b51e0107abb501aefb004d2d0d09062c3271085f0023 [Z a903]
def a905 := C 0x1338ec07e40106f2b701a79700120d0605032806330027 [Z a850,Z a851,Z a902,Z a899,Z a900,Z a901]
def a906 := C 0x30397221307aba301aefb00120d0906052c06350027 [Z a904]
def a907 := C 0x19f64070e07b0a801afb0000189362c140d05047101a909700021 []
def a908 := C 0x2f0190032607b28501afb70001a971040d142c3601a501c8097f0020 []
def a909 := C 0x18401df132f07afc801afa4007104050d142c360189085d0022 [Z a907]
def a910 := C 0x150188022107b3a301afba00713204050d142c3601a9096b0022 []
def a911 := C 0xe058b185007afa701afa400362c140d0504327108580023 [Z a909,Z a908,Z a910]
def a912 := C 0x1c06b237018407aef301afa4003204050d142c3607470024 [Z a911]
def a913 := C 0x1607df3d018707aef001afa400140d0504032806320027 [Z a912]
def a914 := C 0x2d53164d07b7ec01b09d0001a9322304031e71018501d0097b001f []
def a915 := C 0x2b01e5520907b6dc01afe1000185711e030423327701a909780020 [Z a914]
def a916 := C 0x1101a3070107baab01b0be0001c8018771030406237701c9097c001e []
def a917 := C 0x2270022607bec801b0e20001eb01c90187710304233202c609018c001c []
def a918 := C 0x3275032207bfb801b0e40001eb01c90187030406233202ce090182001c []
def a919 := C 0x265d021007bdeb01b0e00001eb01c901877103040602c4087a001c []
def a920 := C 0x2103c0194007bcfe01b0ce00322306040371018701c901eb0979001d [Z a919,Z a917,Z a918]
def a921 := C 0x4202d2100207baaa01b0be0001a9772306040371018701c8097b001f [Z a916]
def a922 := C 0x107b4310b07b9e801b0b80001877103040623327701a909740020 [Z a921,Z a920]
def a923 := C 0x26018d351607c2dc01b19d000189711e030406237701a909720020 []
def a924 := C 0x1b08dd3a0207b8ea01b0b30077322306040371018708610021 [Z a922]
def a925 := C 0x802c0651b07c1c701b0ed0077230604031e710189085f0021 [Z a923]
def a926 := C 0x1a94a030807c48701b1d200773223031e71018f07600021 []
def a927 := C 0x5f4a0001a907c4d101b1d5007732230603710196075c0021 []
def a928 := C 0x80f9a01f40d07b6d801afe100711e030406233277085a0022 [Z a915,Z a924,Z a925,Z a926,Z a927]
def a929 := C 0xe10ae01fc0e07b6d701afe10032230604031e287108550023 [Z a928]
def a930 := C 0xf6d2f0107caca01b29e00402f1e0304060901a908540022 []
def a931 := C 0x29019a080b07cc8601b2d100712f1e03063201a107570020 []
def a932 := C 0x302b90e0407cbc201b2cd005f3206031e2f7107540021 [Z a931]
def a933 := C 0x1b03d4230607cbc001b2cd003206031e2f4b06420023 [Z a932]
def a934 := C 0x2b501a4051b07cf9401b2f0001e030406093b06340024 []
def a935 := C 0x1501b4111a07c8aa01b1e800230906041e2c06390025 []
def a936 := C 0x29f06f07c1507c9de01b1f900090604031e2f06330025 [Z a930,Z a933,Z a934]
def a937 := C 0xf01a40001b307d1ba01b2f5003f32281b042c3c7108650021 []
def a938 := C 0x2e3019a310307d2ea01b2f5003c2c1e041b284007520022 []
def a939 := C 0x1c101a10002e207d48501b3a60032281b06042c3f074d0023 []
def a940 := C 0x28e1a8b03941107b6d401afe1001e030406092306320026 [Z a929,Z a935,Z a936]
def a941 := C 0x7157160107d6e601b3a60001b63b322c05063601c9086b001e []
def a942 := C 0x5201d3165e07d68901b3a60001a93606052c323b01b6086a001f [Z a941]
def a943 := C 0x4c02aa1a5f07d68801b3a6003b322c0405063601a9085c0020 [Z a942]
def a944 := C 0x195018c0b3907d8c501b3c0003c322c04052f367108600020 []
def a945 := C 0x3a02fc1a019f07d5c801b3a600360605042c323b07490021 [Z a943]
def a946 := C 0x2501a00e3007daf801b3cd00713a062c323b770760001f []
def a947 := C 0x27d420707de8a01b3e9000189713c2c0405687701a9090180001c []
def a948 := C 0x4701d14e0407ddb801b3df00776805042c3c710189086d001d [Z a947]
def a949 := C 0x2bb0384531e07dd9e01b3df003c322c0405286807520020 [Z a948]
def a950 := C 0x19b01a7037007e1ed01b4b2004d3b2806042c40710863001f []
def a951 := C 0x18d04b9532507dd9701b3df003b2805042c323c074f0021 [Z a949]
def a952 := C 0x2602c9141907dacd01b3cb00322c06282f3a06490022 [Z a946]
def a953 := C 0x130786562607dd9601b3df00322c040506283b07480022 [Z a951,Z a950]
def a954 := C 0x2d0ef1019301a107d5c601b3a6002f280605042c3207470023 [Z a945,Z a944,Z a952,Z a953]
def a955 := C 0x4201a11c0207e5b301b4bd0040050403363c46074b001f []
def a956 := C 0x57029f220307e59001b4bb0028060504032f06330025 [Z a955]
def a957 := C 0x1a51eef03c51207b6d301afe1001b090604031e06310027 [Z a940,Z a937,Z a938,Z a939]
def a958 := C 0x3930fb04fc1307b6d201afe10003040506091b062c0028 [Z a957,Z a954,Z a956]
def a959 := C 0x5e01ba045a07e8ff01b4e2003203060e2834063e0025 []
def a960 := C 0x5b019d052507e7e101b4dd00280f0e062c05340026 []
def a961 := C 0x18d01a0093f07ead801b4e60006090e0f2c052f0027 []
def a962 := C 0x277d070707ecfe01b4ef00210e09042c40063e0024 []
def a963 := C 0xb029807018607ebff01b4ef000304090e2105290027 [Z a962]
def a964 := C 0x5201b3074a07eeca01b4f800060e121d2c05330026 []
def a965 := C 0x72019100028307f2c201b58400711f062d3e7701a80764001f []
def a966 := C 0x284760002fa07f1cb01b58400773e2d1f3271018507690020 []
def a967 := C 0x19b01b30002ce07f4d401b587003c32121f363e064d0022 []
def a968 := C 0x2d103da060d07f0f701b58100281f0e062d05360025 [Z a966,Z a965]
def a969 := M 0x2201a8033c07f6e601b587002c28120e0605360126 [] []
def a970 := C 0xf02ac094b07eec901b4f8001d120e0603052c0027 [Z a964]
def a971 := C 0x627f0001e107f8d901b58e00713e040914620189075a0022 []
def a972 := C 0x1802ab0201e807f8d201b58e0004090e14163206390026 [Z a971]
def a973 := M 0x1fc0a84165a07eeba01b4f800120e090603052a0128 [Z a970,Z a968,Z a967] [P a969]
def a974 := C 0x2a601b40e3a07fba201b593001e03091420052f0026 []
def a975 := C 0x4b7e090b07fef101b5a100773f2d21037101890762001f []
def a976 := C 0x8029a096407fe9801b5a100322803212d3f06470022 [Z a975]
def a977 := C 0x6601880001ee07fd8e01b5a100281e12212c053b0024 []
def a978 := C 0x2e30184261d08818001b5ac0071322909122c01a4075d0020 []
def a979 := C 0x1ff01f126260880f701b5ac001209031e2905300025 [Z a978]
def a980 := C 0x2301910001b40883b301b5d20032161412283f06470023 []
def a981 := C 0x7902c90501bc0883ab01b5d2001614120905052d0027 [Z a980]
def a982 := C 0x1be06bc31028f07fced01b5a100110905040305240029 [Z a977,Z a976,Z a979]
def a983 := M 0x3d13cf363607e7d001b4dd000e0906040305260129 [Z a960,Z a959,Z a961,Z a963,Z a972] [P a973]
def a984 := C 0x30f8401a04606e1a401a5d6000b0906050405240029 [Z a846,Z a845]
def a985 := C 0x3675c80dc63006f28801a797000d0906050403062a0029 [Z a905,Z a906,Z a913,Z a958]
def a986 := C 0x29018416390887c901b5db00712d19030a141e018902a90976001f []
def a987 := C 0x1b028c1a3e0886ef01b5d900712d19030a141e0189085e0021 [Z a986]
def a988 := C 0x144402190889bf01b68b00712d0a141e32019e075c0021 []
def a989 := C 0x1ac0490392d0886c001b5d700030405060a10062b0029 [Z a987,Z a988]
def a990 := M 0x4706d6a301a48e010b8001c8000806050403010627012a [Z a831,Z a830,Z a833,Z a825,Z a827] [P a828,P a832,P a829]
def a991 := M 0x4801a58210814706e1a301a5d60009060504030523012a [Z a984,Z a847,Z a985,Z a974,Z a982,Z a981] [P a983]
def a992 := C 0x1750076088b8601b690000d06050403010627002a []
def a993 := C 0x756e0001e3088c9001b6960001a93e12071c7101b407630023 []
def a994 := C 0x1d01a20001bf088f8101b6ac00240e03072d05300026 []
def a995 := C 0x1302b60002c9088df701b6ac001207030e24052d0027 [Z a994]
def a996 := C 0x18792d0808948801b6eb0001a8710a080504033601fa09690021 []
def a997 := C 0xe01a1080e0897b201b7fa0001fa018936030405080a01a901fc0a01800020 []
def a998 := C 0x3f01814d030899b101b89a0001a91c0a0805040336018901fc0a750021 []
def a999 := C 0xf6414150896cd01b7e60001a9711c080536018901f008730021 []
def a1000 := C 0x175533100895f601b7b30001a9710a08050436018901e809750021 []
def a1001 := C 0x1be61030d089be801b8ef0001fc01b6080336018901d3028b080183001f []
def a1002 := C 0x6001e80722089bbf01b8eb0001b67108050336018901d3086d0021 [Z a1001]
def a1003 := C 0x38058f01cd120895aa01b79a00018936030405080a1c7101a90a700022 [Z a1000,Z a999,Z a997,Z a998]
def a1004 := C 0x12028f351108939b01b6e50036030405080a1c7101a8095e0022 [Z a996]
def a1005 := C 0x5002b70904089b8001b8e9000189360305080a1c7101b6096b0022 [Z a1002]
def a1006 := C 0x11431b010892d801b6ca000189360304080a1c7101a5096a0022 []
def a1007 := C 0x2420218089ed801b8f40001a9710a08050336019001c809740021 []
def a1008 := C 0x5301a21019089ed701b8f4000190360305080a327101a9096d0022 [Z a1007]
def a1009 := C 0xe019f133608a1e701b98b0001a5711c040336019a01c808700021 []
def a1010 := C 0x474007808a58201b9f90001b736030405327101a901fa097b0020 []
def a1011 := C 0x15018c081f08a7af01baa500019a360304051c7101a901e509770020 []
def a1012 := C 0xb70020308a8f101baaf0001c8360304051c7101a901f209790020 []
def a1013 := C 0xa38004208a6bd01baa30001c8019a03041c7101a901cf08770020 []
def a1014 := C 0x201a1210308a9e901bab10001c9019a03041c327101cf08710020 []
def a1015 := C 0x201a5300508a38f01b99e0001a971321c050336019a01b6097d0021 []
def a1016 := C 0x430288550208a4b401b9ce0001a971321c0504033601b709700021 [Z a1010]
def a1017 := C 0xc02ba760408a9e801bab10071321c05040336019a01c909700021 [Z a1014]
def a1018 := C 0x403ac0e4308a6bc01baa30001a9711c05040336019a01c809760021 [Z a1013,Z a1011,Z a1012]
def a1019 := C 0x280183030208ad9701bbbf0001b671321c05033601b7086b0021 []
def a1020 := C 0x10a88028d0608a38e01b99e00019a360304051c327101a9096f0022 [Z a1015,Z a1016,Z a1018,Z a1017]
def a1021 := C 0x5b01e41a0108ad9601bbab47f892019a3603051c327101b6086a0022 [Z a1019]
def a1022 := C 0x601da136908a1b401b98b00019a3603041c327101a508690022 [Z a1009]
def a1023 := C 0x19a01a30b019008b1ae01bbcf0001b601a53603080a1c7101a901c80a018d0020 []
def a1024 := C 0xc67065508b48701bbde0001e501a5360304087101c902d3090189001e []
def a1025 := C 0x101fb1c5608b48601bbde0001c9711c0a0804033601a501e50a0181001f [Z a1024]
def a1026 := C 0x3802d9220108b3ea01bbda0001c801a5360304080a1c7101c90a01800020 [Z a1025]
def a1027 := C 0x19101ab0301a208b08201bbcc0001a971321c0a043601a501b4097f0021 []
def a1028 := C 0x120496270208b3e901bbda0001a9711c0a0804033601a501c80a7f0021 [Z a1026]
def a1029 := C 0x1c02a20b019108b1ad01bbcf0001a971321c0a08033601a501b60a01860021 [Z a1023]
def a1030 := C 0x1608df3701a308b08101bbcc0001a5360304080a1c327101a90a780022 [Z a1027,Z a1029,Z a1028]
def a1031 := C 0x1c101920d0e08b9b701bc9f0001b601a936050a1c7101b401c80901870020 []
def a1032 := C 0x4019804018608bb8401bcac0001c901b47105043601c801d3087c001f []
def a1033 := C 0x2e028d18018c08bafe01bcac0001b4711c0a05043601a901c809790021 [Z a1032]
def a1034 := C 0x270186380108bdd101bcf90001fc01c901b61c0a080301c8029409018a001d []
def a1035 := C 0x1ac01ba053708bfa401bdcf0001fc01c901b608033601c801d3028b090199001d []
def a1036 := C 0x1502d2053808bfa301bdcf0001d301c83603050801b601c901fc090188001e [Z a1035]
def a1037 := C 0x2a4018d0b0108c28901bdd40001c901b6711c0a0805033601e50a0182001f []
def a1038 := C 0x189019400029d08c39d01bddf0001c801a903080a1c7101b601cf0901810020 []
def a1039 := C 0x29d05e3661808bdba01bcf90001c8360305080a1c7101b601c90a01810020 [Z a1034,Z a1036,Z a1037]
def a1040 := C 0x6e6a0001d808c5be01bdf70001c836050a1c7101c701c908750020 []
def a1041 := C 0x7a01aa075d08c79801bdfb0001cf01c87108040301c901d30876001f []
def a1042 := C 0x1da088401b30108bdb801bcc447f89201a9360305080a1c327101b60a790022 [Z a1039,Z a1038]
def a1043 := C 0x101d90001da08c5bc01bdf70001a936050a1c327101c7086d0022 [Z a1040]
def a1044 := C 0x102a60b0108c79501bdf70001a936030405080a1c7101c80a720022 [Z a1041]
def a1045 := C 0x602bf1069089e8701b8f40071320a080503360190085a0023 [Z a1008]
def a1046 := C 0x690bb502ac010892d201b6c800711c0a08050403360189095d0023 [Z a1006,Z a1004,Z a1003,Z a1005]
def a1047 := C 0x20ecd02bc018708a19601b98b0071321c05040336019a085c0023 [Z a1022,Z a1020,Z a1021]
def a1048 := C 0x1b108e02961108b9b401bc9f0071321c0a080504033601a90a6b0023 [Z a1031,Z a1033,Z a1042,Z a1043,Z a1044]
def a1049 := C 0x18750070608a0c601b9840071321c0a0804360195085f0023 []
def a1050 := C 0x43630a0308c9ea01bee5007d1c0a080336018907520023 []
def a1051 := C 0x30191061208ccff01bf810001891c05040336019a07500023 []
def a1052 := C 0x22018b087b08cbcc01bef50001890a080503360190074e0023 []
def a1053 := C 0x437bf089d290892aa01b6c80036030405080a1c327109580024 [Z a1046,Z a1045,Z a1049,Z a1047,Z a1030,Z a1048]
def a1054 := C 0x7c01e2100408c9e901bee5003603080a1c327d074d0024 [Z a1050]
def a1055 := C 0x1654060108d0a901bfb6001c0a080428407c074d0023 []
def a1056 := C 0x19901f4130308cf9f01bfac00402804080a1c45074a0024 [Z a1055]
def a1057 := C 0x33ce608de2a0892a901b6c800321c0a080504033608470025 [Z a1053,Z a1054,Z a1052,Z a1051]
def a1058 := C 0x140a608ff0108928801b6c2001c0a080504032807390027 [Z a1057,Z a1056]
def a1059 := C 0xd72142308d4ce01bfdc00490a0904033f0189074b0023 []
def a1060 := C 0x4018c550108d7db01c0970001b64003090a1e4901a901fc097b0020 []
def a1061 := C 0x165020208d6f601c0950001b6714003090a4901a901fb0901810020 []
def a1062 := C 0x75018f00028408d8ec01c0f10001c97140030a1e4901df08710020 []
def a1063 := C 0x371020d08daf001c0f30001c97140091e4901f0076c0020 []
def a1064 := C 0x4e03830a028508d8eb01c0f100491e0a090403407101c909690021 [Z a1062,Z a1063]
def a1065 := C 0x6d069e01891008d6a101bff600491e0a090403407108550023 [Z a1061,Z a1060,Z a1064]
def a1066 := C 0x4501f52b4608d3f701bfcb00320a090403243f07430025 [Z a1059]
def a1067 := C 0x909ad01b44708d3f601bfcb00240304090a1e3207400026 [Z a1066,Z a1065]
def a1068 := C 0x14019b0001af08dee901c1a30002ce0189080a2c018701b602ea08018b001c []
def a1069 := C 0x1002c5070208ddc301c19c0001eb01b601872c0a0800018902ce090188001d [Z a1068]
def a1070 := C 0x3303da0b0508ddc001c19c0001897700080a2c71018701b6097b0020 [Z a1069]
def a1071 := C 0x9018f142408e1a901c1a70001890004080a2c71018701d009700020 []
def a1072 := C 0x776a051008e39501c1c10001a90187712c003277019a01b609018d001f []
def a1073 := C 0x19e64092508e5d001c1dd0001a90187712c040032019a01d0090182001f []
def a1074 := C 0x7766175e08e49801c1c60001a90187712c040077019a01c8090186001f []
def a1075 := C 0x1354060308e2be01c1bb0001a9018771043277019a01ae080182001f []
def a1076 := C 0x19a03fb2b0408e2bd01c1bb00019a773200042c71018701a9097f0020 [Z a1075,Z a1072,Z a1074,Z a1073]
def a1077 := C 0x1161130f08e7c301c1e600019a7732002c71018701b6087a0020 []
def a1078 := C 0x4f4b00019a08e6b801c1e600019a77320471018701ae076f0020 []
def a1079 := C 0x19b019c161008e99b01c1ff0001ae0187710a08047701a901c8090185001f []
def a1080 := C 0x47f00018308eacf01c2950001b20187712c0a087701a901c809018c001f []
def a1081 := C 0x9721b0208ee8801c2c000038502ce01c8000801b601c902de038c0901bc0018 []
def a1082 := C 0x801a3061b08ef9801c2dd0002de01eb01b62c0a080001c802ce03890a01b20019 []
def a1083 := C 0x407b110808f0bb01c2e30002de01eb01c901b62c0a080001c802ce038a0b01c60019 []
def a1084 := C 0x3874381b08f1db01c2f40001eb01c901872c0a0001c802ce02ee0901a00019 []
def a1085 := C 0x28c01a6034608f5cb01c3b70002fc01c901b62c0a0801c802ce03870901b00017 []
def a1086 := C 0x1a9018f0002b808f3d901c3b70002f201c8080a2c018701b601c902f40901a50018 []
def a1087 := C 0x1b202a6036c08f5a501c3b70002ce01c8080a2c018701b601c902fc0901a30018 [Z a1085]
def a1088 := C 0x2c790001a508f7d801c3ba0002ea01c901b601872c0a0801c802f40901a40019 []
def a1089 := C 0x1c048b3a0d08edcf01c2ba0002ce01c800080a2c01b601c901eb02de0a01a7001a [Z a1081,Z a1082,Z a1083]
def a1090 := C 0x2ba01fd431c08f1da01c2f40002ce01c8000a2c018701c901eb02e209019f001a [Z a1084]
def a1091 := C 0x44a380408f8f901c3ba0002cf01c800087101b601c901eb02de0901a4001a []
def a1092 := C 0x101f401a10508f8f801c3ba0001eb01c901b6018771080001c802cf09019b001b [Z a1091]
def a1093 := C 0x50baa01800e08edce01c2ba0001eb01c901b601872c0a080001c802ce0a019e001b [Z a1089,Z a1090,Z a1086,Z a1087,Z a1088]
def a1094 := C 0x45b1e0108fbd501c4dd0001eb01c901b6712c0a080001c802de0a019e001b []
def a1095 := C 0x5018a080208fdc501c5850001c801a9000a71018701b601d001ee090195001c []
def a1096 := C 0x1f02ba121708fced01c4fd0001c801a900080a2c71018701b601d00a0193001e [Z a1095]
def a1097 := C 0x170fa202c70308edcb01c2b60001c87700080a2c71018701b601c90a0191001e [Z a1093,Z a1092,Z a1094]
def a1098 := C 0x4018c02018308ecbe01c2b40001b60187712c0a087701a901c009018c001f []
def a1099 := C 0x2e01870001b50981a801c5c90001c50187712c087701a901c8080185001f []
def a1100 := C 0x6a018d2e020983e801c5e50001fc01eb01c80a040001c901ee02de0901970019 []
def a1101 := C 0x3375061f0985c001c6930001fc01c801870a0401c901ee02ea0801910019 []
def a1102 := C 0x2a03b6346209838801c5e50001d401c900040a71018701c801eb090188001c [Z a1100,Z a1101]
def a1103 := C 0x29f148103ae0108ecbd01c29b4bbdf801a9773200080a2c71018701b60a01890020 [Z a1098,Z a1097,Z a1096]
def a1104 := C 0x104c854020982db01c5c90001a9770004080a2c71018701c80a01820020 [Z a1102]
def a1105 := C 0x101ef06018408eace01c2950001a97732080a2c71018701b20901850020 [Z a1080]
def a1106 := C 0x1b66900029f0980be01c5c90001a97704080a2c71018701c0097e0020 []
def a1107 := C 0x2706c8440508e2bc01c1bb000187712c04003277019a086c0021 [Z a1076,Z a1078,Z a1077]
def a1108 := C 0x1f1eae04b82708e98401c1ff000187712c0a080400327701a90a7b0021 [Z a1079,Z a1105,Z a1103,Z a1106,Z a1099,Z a1104]
def a1109 := C 0x1a001991e0109899601c6bd0001967700080a2c71018901a9097b0020 []
def a1110 := C 0x16204010988b401c6b90001967700080a2c7101a808690020 []
def a1111 := C 0xd40004d098b8201c6db0001a8711e0477019a01ae076e001f []
def a1112 := C 0x4d44000191098abe01c6db0001a8712c1e040077019a01a9097e001f []
def a1113 := C 0x15018b0427098cbf01c6f40001a90189711e0477019a01ae080180001f []
def a1114 := C 0x184760d0a098fc101c7b00001a90189712c1e0400019a01d0090180001f []
def a1115 := C 0x3570a06098e9b01c7820001a90189712c1e04007701b7097e001f []
def a1116 := C 0x7c04814928098cbe01c6f400019a7700041e2c71018901a9097d0020 [Z a1113,Z a1115,Z a1114]
def a1117 := C 0x280281190192098abd01c6db00019a7700041e2c7101a8086b0020 [Z a1112,Z a1111]
def a1118 := C 0x31019d03310991ed01c7bf0001ae01a87704080a1e7101c9097e001e []
def a1119 := C 0xf670e440994dd01c7e20001b601a800080a1e2c7101a901d00a018b001e []
def a1120 := C 0x310196052e09978b01c89d0001d0711e0a040001a801c901d4097f001d []
def a1121 := C 0x19802b73c3209978701c89d00712c1e0a0804007701a801c90a7b001f [Z a1120]
def a1122 := C 0x18a0293410309949c01c7dc0001a9712c1e0a08007701a801b60a0188001f [Z a1119]
def a1123 := C 0x801900001980999be01c8d90001a9712c1e0a08040001a801d00a7d001f []
def a1124 := C 0x36a1a090993b201c7c20001a9712c1e0a087701a801b2090184001f []
def a1125 := C 0xd08eb01b3330991eb01c7bf0001a8770004080a1e2c7101a90a7a0020 [Z a1118,Z a1124,Z a1122,Z a1121,Z a1123]
def a1126 := C 0x20190000192099ca001c8fd0001a977080a1e2c71018901b20901830020 []
def a1127 := C 0x4b01850b02099db001c8fd0001a97700080a1e2c71018901b60a01870020 []
def a1128 := C 0x19271092a099baf01c8f40001a97704080a1e71018901ae097c0020 []
def a1129 := C 0x3407ae640193098abc01c6db000189712c1e040077019a086a0021 [Z a1117,Z a1116]
def a1130 := C 0x19302d5224e0987e701c6b9000189712c0a080077019608680021 [Z a1110,Z a1109]
def a1131 := C 0x1c018f0001ab09a0fc01c9d60001c90196712c00019a01c801d0080185001d []
def a1132 := C 0x1cc02ad1101ad09a0fa01c9d60001a90196712c0077019a01c8080181001f [Z a1131]
def a1133 := C 0x1c56b1d0b099ff701c9b90001a90196712c00327701b7087b001f []
def a1134 := C 0x1a104b62e66099f9c01c9b900019a7732002c71019601a9087a0020 [Z a1133,Z a1132]
def a1135 := C 0x493018800059b09a5dd01ca820001b601a9771e71019a01ae01c8080190001e []
def a1136 := C 0x2bc019a0003d609a7a201ca820001ae711e04327701a901b7087c001f []
def a1137 := C 0x3d602a00005f609a58201ca820001ae019a711e327701a901b6080189001f [Z a1135]
def a1138 := C 0x6379032809aad001ca820001b6712c1e00327701a901b7090187001f []
def a1139 := C 0x19d04da0005f709a58101ca820001a97732041e71019a01ae087b0020 [Z a1137,Z a1136]
def a1140 := C 0x7401ff062909aacf01ca820001a97732001e2c71019a01b60901860020 [Z a1138]
def a1141 := C 0x3908890605f809a58001ca8200019a712c1e0400327701a909780021 [Z a1139,Z a1140]
def a1142 := C 0x6817b403804f0987e601c6b900770004080a1e2c71018909660022 [Z a1130,Z a1129,Z a1125,Z a1128,Z a1126,Z a1127]
def a1143 := C 0x5f905e54968099f9a01c9b900773200080a2c71019608630022 [Z a1134]
def a1144 := C 0x4f2aba059d1908ddac01c19c0077320004080a2c71018709680022 [Z a1070,Z a1071,Z a1107,Z a1108]
def a1145 := C 0x1018e00018f09ae9301caf50001b601a8712c0028018701a901b709018f001d []
def a1146 := C 0x28902e03a01a909adf901caf500712c0a0804002832018709630023 [Z a1145]
def a1147 := C 0x22018e0001b009b1b201cbaf00019a018700042c7701a807610020 []
def a1148 := C 0x4302f22f01b409b1ae01cbaf00320004080a1e2c7708500024 [Z a1147]
def a1149 := C 0x3557850adf0308dda901c0ff002c1e0a0804002832084b0025 [Z a1144,Z a1142,Z a1143,Z a1141,Z a1146,Z a1148]
def a1150 := C 0x4501a00001e509b5a401cbe500513603080a323f71085f0022 []
def a1151 := C 0x6301b3071b09b6ee01cbe5005436030408323f71085d0022 []
def a1152 := C 0x1e73f052809b4e301cbe000360304081e323907470024 []
def a1153 := C 0x104dd140209b4e101cbde0028000304080a1e3208440026 [Z a1152,Z a1150,Z a1151]
def a1154 := C 0x601b302018009b9f601cbf50001a40908042c394001a908640021 []
def a1155 := C 0x40181161e09bbda01cbff000189442c0408097101a408670020 []
def a1156 := C 0xa02ac2a1f09bbd901cbff00713f0908042c44018908620021 [Z a1155]
def a1157 := C 0x1ce01a20002f009c18001ccae0071392c08325f01a407640020 []
def a1158 := C 0x3fb019300058e09bee201ccae0071392c083f5f018907640020 []
def a1159 := C 0x1b103de00058f09bee101ccae005f3f32082c3971075f0021 [Z a1158,Z a1157]
def a1160 := C 0x18b08f239018309b9f301cbf500392c040809323f074b0024 [Z a1154,Z a1156,Z a1159]
def a1161 := C 0x50a9601b80608d39101bfc7001e0a0904032406330027 [Z a1067]
def a1162 := C 0x1865cc90af60508dda701c0ff001e0a080403002807370027 [Z a1149,Z a1153]
def a1163 := C 0x201c60001c80890c101b6c200040508090a17062e0028 []
def a1164 := C 0x1370cd0ce70708d39001bfc70000030408090a1e07320028 [Z a1161,Z a1162,Z a1160]
def a1165 := C 0x7418909850208928701b6c20003040508090a1c07340028 [Z a1058]
def a1166 := C 0x550171a09c5bc01cdbf00320e0b0804002801a908500025 []
def a1167 := C 0x701cf01a70209c4f201ccd6000e0b0804002806300027 [Z a1166]
def a1168 := C 0x18101a9122b09ca9101cec80071321c050b367e07580022 []
def a1169 := C 0x2c0197191009c8f901ceaf00360b081c326706470023 []
def a1170 := C 0xd03b62b1109c8f801ceaf00321c05080b123607460024 [Z a1169,Z a1168]
def a1171 := C 0x127c154609c7fb01ce9a00280b08051c2d063b0025 []
def a1172 := C 0x47019a191f09c6e001ce81001c050809122706370026 []
def a1173 := C 0x1a01940001ae09cdf401cef00032090b12243f06420024 []
def a1174 := C 0x15c302009d19401cfc20001e501a9270908001e2d01fc0976001f []
def a1175 := C 0x1ff01ef01b70a09d0a601cefc0001a9270908001e2d7101c809700021 [Z a1174]
def a1176 := C 0x101a0194009d49901d0b500712d1e0008093301a9085d0022 []
def a1177 := C 0x5502b51d018e09d38601d0b300330908001e2d71074a0023 [Z a1176]
def a1178 := C 0x18f039201bd1809cff301cef6002d1e000809273207450024 [Z a1175]
def a1179 := C 0x705f170809d68801d0d000280b08001e2d06390025 []
def a1180 := C 0x2b02a90601eb09cdb701cef0001e090b122405320026 [Z a1173]
def a1181 := C 0x19201931c0209d7d501d0e70032282405272d7107570022 []
def a1182 := C 0x3f01a0035609d9a401d18300712d052428018b06500021 []
def a1183 := C 0x2f01fb056509d99501d183002d05242833053a0023 [Z a1182]
def a1184 := C 0x75018b051a09ddd701d18c00018971330512497701a90875001e []
def a1185 := C 0x2901a20001cb09dffe01d1940001e6051232497701a901fc087d001c []
def a1186 := C 0x3a02d20501cc09dffd01d1940001a977493212057101e60878001d [Z a1185]
def a1187 := C 0x3a30190051d09e2ec01d1990001d0018b7105124901e5076d001c []
def a1188 := C 0x1f702be051f09e2ea01d19900018b710512497701c80769001e [Z a1187]
def a1189 := C 0x6c01820001ee09e5b101d19e0001c94912337101a501c801d0080188001b []
def a1190 := C 0x3dd01bc00059909e8c701d1a10001a94912337101a501c801eb080188001b []
def a1191 := C 0x3d502a70005fc09e7e401d1a10001c801a57133124901a901d0080187001c [Z a1190]
def a1192 := C 0x3d204df0301f009e5af01d19e0001a9774912337101a501c8080184001d [Z a1189,Z a1191]
def a1193 := C 0x29106a10301f109e5ae01d19e0001a571331232497701a9087d001e [Z a1192]
def a1194 := C 0x4802c80501aa09dcc701d18c0077491205337101890762001f [Z a1184]
def a1195 := C 0x5701b100028809ebd801d1a1007749321205337101a90870001f []
def a1196 := C 0x2c366032409edbc01d1a10001c901a8491205287101e6087a001b []
def a1197 := C 0x5510c51501ab09dcc601d18c0071330512324977075d0020 [Z a1194,Z a1186,Z a1188,Z a1193,Z a1195]
def a1198 := C 0x1c412dc1801ac09dcc501d18c004932120528337107580021 [Z a1197,Z a1196]
def a1199 := C 0x1ac6c00029809dbd901d18c00493228336705480021 []
def a1200 := C 0x4b14ef1c1409dbab01d1880033280512324906470022 [Z a1199,Z a1198]
def a1201 := C 0x2f30180030709f0de01d1a40032271205243606440023 []
def a1202 := C 0x2d016d81f1609dba901d1880028240512273206430024 [Z a1200,Z a1201]
def a1203 := C 0x4c018b0001d709f2fa01d1a700332d0509324906450022 []
def a1204 := C 0x2ac1ad3400509d7d201d0e700271205242805360025 [Z a1181,Z a1183,Z a1202]
def a1205 := C 0x70a9a01f701ec09cdb601cef000120b0908001e06310027 [Z a1180,Z a1178,Z a1177,Z a1179]
def a1206 := C 0x131cee400709d7d001d0e700120b090524052d0027 [Z a1204,Z a1203]
def a1207 := C 0x1ec06d76f2009c6df01ce8100120b0908051c06330027 [Z a1172,Z a1171,Z a1170]
def a1208 := C 0x1ba7d051009f6c101d1dc0077713217087201a40767001f []
def a1209 := C 0x2e029b052209f6af01d1dc00723f081732717707620020 [Z a1208]
def a1210 := C 0x6903b50f2409f6ad01d1dc003f28180817327107560022 [Z a1209]
def a1211 := C 0x3b63063709fb9101d1ef00777117084072018701c9087b001d []
def a1212 := C 0x402860a2609faa501d1eb001e170818284006430023 [Z a1211]
def a1213 := C 0x2a0193220409f59401d1ba00000308090c0e062b0028 []
def a1214 := C 0x3f01a9137c09fd9801d1fd007128080300123e01d8085c0023 []
def a1215 := C 0x337c043f09fec101d2900071280d08031201da07530023 []
def a1216 := C 0x201961c3309ffbd01d2940071280d0803001201e308570023 []
def a1217 := C 0x125b15010a80da01d2c500770d080300123e01a908570023 []
def a1218 := C 0x28028461010a80d901d2b2003e120003080d7707440024 [Z a1217]
def a1219 := C 0x3601a065030a83ab01d3c80012000308090d0e3208420026 []
def a1220 := C 0x417a1a030a85b601d4d30001891c0e080403285801a909690021 []
def a1221 := C 0x25672d020a88f101d5c20001a901817103080e1c77018901b60a018f001e []
def a1222 := C 0x199029a58060a88a401d5ac000189771c0e08040371018101a90a0181001f [Z a1221]
def a1223 := C 0x601a43d020a878001d4ef00771c0e08040371018101a8096f001f []
def a1224 := C 0x1a01a306160a8bed01d69f000189711b03080e77019008690020 []
def a1225 := C 0x1704fc01b2010a86f001d4ed0077321c0e08040371018109690021 [Z a1223,Z a1222]
def a1226 := C 0x301ef40020a84ff01d4ad00321c0e080403285808510023 [Z a1220]
def a1227 := C 0x536d0001c00a8ee201d6aa00711c0e081b2c4b018908660021 []
def a1228 := C 0x3e01f30002b10a8df101d6aa001c0e0908041b2c07410025 [Z a1227]
def a1229 := C 0xe019014040a919101d6db002f0e090403243207430023 []
def a1230 := C 0x1f02c630050a919001d6db00240304090e2f06360024 [Z a1229]
def a1231 := C 0x1e5b1b010a93f501d78f003e2c0804002f7101d0085f001f []
def a1232 := C 0x17200730a95ec01d7d80001a93e0804282f7101ae086d001f []
def a1233 := C 0x1a701c44d010a93f401d78b00712f0004082c3e77085c0020 [Z a1231]
def a1234 := C 0xc03e101bf020a93f301d78b003e2c080400282f7108570021 [Z a1233,Z a1232]
def a1235 := C 0x1b660001810a9a9d01d9cd0001a9362c230e087101a801b2090182001d []
def a1236 := C 0xd6f021b0a9b8301d9cd0001a9362c230e08007101a801b60a0186001d []
def a1237 := C 0xf019b0c2c0a9da801d9f90001a97100080e232c36018901b60a0185001e []
def a1238 := C 0x102ef2801830a9a9b01d9cd00362c230e0804007101a80965001f [Z a1235,Z a1236]
def a1239 := C 0x1019612700a998401d9b80071320408232c36018308640020 []
def a1240 := C 0x1d406d178030a998101d9a1002c230e0804002832084d0023 [Z a1239,Z a1238,Z a1237]
def a1241 := C 0x623903100aa1cd01da9b0001a9320304082f3601bd0862001e []
def a1242 := C 0x5101bd054c0aa0da01da99006a362f0804033201a9085f001f [Z a1241]
def a1243 := C 0x3b02ed085a0aa0cc01da9900362f080403325a074b0021 [Z a1242]
def a1244 := C 0x1e3430002a60aa59a01dac10077463200040e7101a902ad097e001c []
def a1245 := C 0x2101a10001c20aa5fe01dac100029d7732000304080e7102a90a0180001c []
def a1246 := C 0x1e101cc12090aa49301daaf0001a9710e0400324677029a097d001d [Z a1244]
def a1247 := C 0x101992d110aa9fa01db9e0001c8710e080403004601d00969001d []
def a1248 := C 0x40048d45250aa3cf01daa100774632000304080e7101a90a72001e [Z a1246,Z a1245]
def a1249 := C 0xf782e160aa89e01daea007746320304087101be0866001e []
def a1250 := C 0x3301e654120aa9f901db9e007746000304080e7101c80966001e [Z a1247]
def a1251 := C 0x123504080aa9c401db9a00774632000e7101c70761001e []
def a1252 := C 0x2401af4c120aac8001dbf20001834632280304087101a90972001e []
def a1253 := C 0x447f031d0aafca01dd800002d501b2080e01c902bb02e60701890018 []
def a1254 := C 0x6e627e010ab1d501dd870002ef01b6710e00018902a9038b08019a0017 []
def a1255 := C 0x5101f501822e0ab0df01dd830001b401894628000e7101a901b6090187001c [Z a1254]
def a1256 := C 0x2b6e0001990ab3da01de9a0001b6018946280003080e7101c90a0181001c []
def a1257 := C 0x350190392a0ab4c901de9a0001a9710804032846018901be0979001d []
def a1258 := C 0x2f01f1037a0aaeed01dd800001a9710e08032846018901b2097c001d [Z a1253]
def a1259 := C 0x21078901ef010aaee401dce40001894628000304080e7101a90a72001e [Z a1258,Z a1255,Z a1256,Z a1257]
def a1260 := C 0x1019226010aadd201dcbe004628000304080e7101a80960001e []
def a1261 := C 0x1308b101d1260aa3ce01daa100710e08040300324677095f001f [Z a1248,Z a1249,Z a1251,Z a1250]
def a1262 := C 0x617428350ab88c01dfa70001a8770e080403004601a90967001d []
def a1263 := C 0x1853705080ab9fd01dfe90001a9770e040046018901b4086d001d []
def a1264 := C 0x2201b71f010ab9e001dfcf00018946000304080e7701a90966001e [Z a1263]
def a1265 := C 0xe018f0c550ab6ef01df850077080403324601830753001f []
def a1266 := C 0xb03b05d0e0ab7fe01df9100770e080403004601890853001f [Z a1262,Z a1264]
def a1267 := C 0x5613a104e4270aa3cd01daa100463228000304080e71095a0020 [Z a1261,Z a1252,Z a1260,Z a1259]
def a1268 := C 0x1c43b21170abda301e09400776a32030408687101a90978001c []
def a1269 := C 0x3c01c421180abda201e094007168080403326a770865001d [Z a1268]
def a1270 := C 0x36760001ac0abfc401e0ba006a3203040868770754001e []
def a1271 := C 0x19f5c0001fb0ac19e01e0bd0001a9776a0804037101a801b90901810019 []
def a1272 := C 0x6101db03130ac0dd01e0ba0001a8710304086a77019b01a9090180001a [Z a1271]
def a1273 := C 0x1a701a317350ac48b01e0d80001a901897103086a77019b01b609018d001a []
def a1274 := C 0x4902cf21260ac3bd01e0ce00019b776a08040371018901a9097f001b [Z a1273]
def a1275 := C 0x3205c835150ac0db01e0ba000189710304086a77019b086c001c [Z a1272,Z a1274]
def a1276 := C 0x1ae06bd4b160ac0da01e0ba00776a3b0804037101890867001d [Z a1275]
def a1277 := C 0x1903b8261b0abd9f01e094005a322803040868074e0020 [Z a1269,Z a1270]
def a1278 := C 0x170b90711c0abd9e01e094003b08040328325a074b0021 [Z a1277,Z a1276]
def a1279 := C 0x3018ef05f12f0aa3c501daa1000e0804030028324608490021 [Z a1267,Z a1265,Z a1266]
def a1280 := C 0x1001a523030acc8601e1a50001b4713e0400284001a901ba097f001d []
def a1281 := C 0xb7a0c0f0acdf101e2800001a94028000304083e7101ba0a78001e []
def a1282 := C 0x1028e3a0c0acbac01e18e0001a9402800042f3e7101b40978001e [Z a1280]
def a1283 := C 0x1704db01be020acaa201e18a00713e2f08040300284001a90a71001f [Z a1282,Z a1281]
def a1284 := C 0x5e018c050b0ac8ba01e18500712f0804032840019c085f001f []
def a1285 := C 0xb63203b0ad1c501e2fa0001a94000042f3e7701b4086c001e []
def a1286 := C 0x1c02b001db3a0ad0da01e2f600773e2f080403004001a90965001f [Z a1285]
def a1287 := C 0x7901892e020acf9201e2c800772f08040340019c0753001f []
def a1288 := C 0x306d801c30c0ac8b901e185004028000304082f3e71095e0020 [Z a1284,Z a1283]
def a1289 := C 0x3003ee0801d00a9fd601da990032000304080e2f3608480022 [Z a1243]
def a1290 := C 0xe24f306e4300aa3c401daa1003228000304080e3b08480022 [Z a1279,Z a1278]
def a1291 := C 0x17c10020ad5e001e5ba0001e3360003083b7101b602a9097f001c []
def a1292 := C 0x1d018a18300ad6f701e5db0001a93e0304083b7101c60868001e []
def a1293 := C 0x3001e54c020ad59201e58f0001a93e360003083b7101b60973001e [Z a1291]
def a1294 := C 0x1d16f52030ad8bd01e68a003e36000304083b7101c90966001e []
def a1295 := C 0x33c171d0ad88101e5f30001a93e36003b7101c70767001e []
def a1296 := C 0x18405d001d1280ad4a901e58b00713b08040300363e01a90965001f [Z a1293,Z a1292,Z a1295,Z a1294]
def a1297 := C 0x3f4702090ad3cb01e589007108040300363e019b0857001f []
def a1298 := C 0x3107b90291010ad3ca01e4f0003e36000304083b7108520020 [Z a1297,Z a1296]
def a1299 := C 0x108d602ac1d0ad3ae01e4f0002f0e0804030036073b0023 [Z a1298]
def a1300 := C 0x1d20be4038e050a93f001d78b00280004080e232c07400024 [Z a1234,Z a1240]
def a1301 := C 0xf018e35200ae08a01e89f0001c901893e0004096801d4086c001c []
def a1302 := C 0xb7d06290ae1b901e8d60001a9680904003e018901d4086b001d []
def a1303 := C 0x17016010adee501e885003e2c000408096801a80858001e []
def a1304 := C 0x1a301af54010adc9401e7b10068090804002c323e710963001f []
def a1305 := C 0xd01960001a30addc301e885006808042c323e01880759001f []
def a1306 := C 0x19203ff5a0d0aded901e8850068090804002c3e01890857001f [Z a1303,Z a1301,Z a1302]
def a1307 := C 0x25019f57050ae4c601e99b0001a901882c04083b71018901e3090186001c []
def a1308 := C 0xb018b0c070ae6d601e9f60001a901883e322c0871019b01b609018d001c []
def a1309 := C 0x3e451f0b0ae7e101ea820001a901883e322c04087101b9090180001c []
def a1310 := C 0x17018600019d0aead501eaa40001c871043e018801b901d40775001b []
def a1311 := C 0x29d03802e080ae6d501e9f600019b7108042c323e018801a9097f001d [Z a1308,Z a1309]
def a1312 := C 0x19f7e00029d0ae9d501eaa400019b71082c323e018801b6087a001d []
def a1313 := C 0x3b96c05100aecd701eaa80001c8713b082c3e018801b601c9090190001b []
def a1314 := C 0x294029305120aecd501eaa80001a9713b082c323e018801b6090188001d [Z a1313]
def a1315 := C 0x902bc5d170ae49801e9990001883e2c04083b710189086c001e [Z a1307]
def a1316 := C 0x5103d705130aecd401eaa80001883e322c04083b7101a9097a001e [Z a1314]
def a1317 := C 0x1d018165010af1dd01eafd0001a83e2c00040809019b02a902fd0a01900018 []
def a1318 := C 0x44b14400af3fb01ecb20002bb01a83e2c00040802a903860901900018 []
def a1319 := C 0x85e3a160af4ea01ecf00002bb01a83e2c00040809019b02a9038a0b01aa0018 []
def a1320 := C 0xf2129010af1ae01ead40002bb01a83e2c0004080902a902f90a01960018 []
def a1321 := C 0x72f111d0af2de01ebe20002bb01a83e2c040902a9038008018c0018 []
def a1322 := C 0x1a2728010af3a401ebf70002bb01a83e000408019b02a903830901960018 []
def a1323 := C 0x204aa02f6030af1ac01ead40001fc01a83e2c00040809019b02a90a0188001a [Z a1320,Z a1317,Z a1321,Z a1322,Z a1318,Z a1319]
def a1324 := C 0x1901b7222f0af7ca01edfa0001b971090804002c01a801e30973001b []
def a1325 := C 0x684906010af6c801edf40001b9710904003e01a801d4086d001b []
def a1326 := C 0x18702fe2b050af6c401edf40001a83e2c000408097101b9096c001c [Z a1325,Z a1324]
def a1327 := C 0x12730001850af9c401ee9f0001a83e00040971019b01d4086c001c []
def a1328 := C 0x13400350afbec01eed00002e771042c3e018901c902fa0801930019 []
def a1329 := C 0x3001e530100afbbb01eebf0001c901893e2c0004087102e7090180001a [Z a1328]
def a1330 := C 0xa7662020afeee01efd7000283710904003e018901d402a90901870019 []
def a1331 := C 0x901b401970e0b83cc01f1cf0002a901fc090804002c018901e30283038a0b01b10017 []
def a1332 := C 0x114925130b81ed01f0ef0002a901fc0804002c01e3028302ff0901970017 []
def a1333 := C 0x1432021a0b839401f1cd0001fc0908042c018901e3028303840901950017 []
def a1334 := C 0x6903bb0294180b81e801f0ef00028301e301892c0004080901fc02a90a01920018 [Z a1332,Z a1333,Z a1331]
def a1335 := C 0x7304bf02e2010b81e701f0d50001fc090804002c018901a901e302830a018d0019 [Z a1334]
def a1336 := C 0x49028f6e010afea101efd10001b9710904003e018901a901d4097f001b [Z a1330]
def a1337 := C 0x1f05db02e4390b819f01f0d30001b971090804002c018901a901e30a0185001b [Z a1335]
def a1338 := C 0x502e60194020afbb701eebd0001b971090804002c3e018901c90a7f001b [Z a1329]
def a1339 := C 0x6a5b171f0b86fa01f3b70001b9710908043e018901a901e9090183001b []
def a1340 := C 0x2ac6a24480b87f701f3ce0001c9019b710904003e018901d4097f001b []
def a1341 := C 0x2c6d0001990b89f401f3f20001d4019b71003e018901a901df080186001b []
def a1342 := C 0x4d0cbc0591030afbb601eebd0001a901893e2c000408097101b90a7e001c [Z a1338,Z a1336,Z a1337,Z a1339]
def a1343 := C 0x1501cc0001e10b89ac01f3f20001a901893e00040971019b01d4097e001c [Z a1341]
def a1344 := C 0x353180c0afae301eea50001a901893e2c00080971019b01b60a018b001c []
def a1345 := C 0x209b203f0010af19501eaaf00019b71090804002c3e01a8096b001d [Z a1323,Z a1326,Z a1327]
def a1346 := C 0x610c805d7020afac701ee9f00019b71090804002c3e018901a90a7d001d [Z a1344,Z a1342,Z a1340,Z a1343]
def a1347 := C 0x157023e0af0be01eaad00019b710908042c0189019c086b001d []
def a1348 := C 0x2c466053f0b8c9301f3fc00019b710908002c3e018901b60978001d []
def a1349 := C 0x1d1730002c40b8cf901f4810071090804002c3e018901b9096b001d []
def a1350 := C 0x1b780001930b8eaa01f48100019c713b0908042c018901a90979001d []
def a1351 := C 0x1e2770002d90b8fcb01f49b0001ae01a8713b083e01a901df080184001b []
def a1352 := C 0x7f01b94e030b92cb01f49f0001d401a900093b7101a801b601e309018f001a []
def a1353 := C 0x4d02d362170b92b701f49f0001b601a8713b09003e01a901d4090188001b [Z a1352]
def a1354 := C 0x2078164d0b958a01f5810001b601a8710908002c3e01a901d70a018e001b []
def a1355 := C 0x4b570001a20b96b601f59a0001d701c901a87109040001d401e30901890019 []
def a1356 := C 0x426f0001b10b97f701f59f0001d43e003b7101a801c901df080183001a []
def a1357 := C 0x1c601b70501ad0b96ab01f59a0001d43e0004097101a801c901d7090182001a [Z a1355]
def a1358 := C 0x6f03980901ae0b96aa01f59a0001c901a8713b0904003e01d4097b001b [Z a1357,Z a1356]
def a1359 := C 0xf018902650b9b8201f5b70001d701a93e007101a801d401df080189001a []
def a1360 := C 0x1502ba0501950b9ad201f5b70001a93e0004093b7101a801d4097a001c [Z a1359]
def a1361 := C 0x1b604e37f650b91bf01f49b0001a93e2c0008093b7101a801b60a0187001c [Z a1353,Z a1354]
def a1362 := C 0x19904ac1d01b60b96a201f59a003e2c000408093b7101a801c90a7a001c [Z a1358]
def a1363 := C 0x65600001c50b90df01f49b0001a93e2c08093b7101a801b2090183001c []
def a1364 := C 0x2a1019c0003bd0b9df101f5c50001ae01893e08093b7101a901b6090189001c []
def a1365 := C 0x1b3028b0003be0b9df001f5c50001a9713b0908043e018901ae097b001d [Z a1364]
def a1366 := C 0x3bf0ec801c4160b8fa701f481003e2c000408093b7101a80966001e [Z a1351,Z a1363,Z a1361,Z a1362,Z a1360]
def a1367 := C 0x6f03c40203bf0b9def01f5c50001893e2c000408093b7101a90a78001e [Z a1365]
def a1368 := C 0x1cd1db309d43f0af0bd01eaad0001893e2c0004080971019b096a001e [Z a1347,Z a1345,Z a1346,Z a1348,Z a1349]
def a1369 := C 0x1552021a0ba2c801f5e40001c801a9040971019c01b901d4080182001a []
def a1370 := C 0x2ce01cf22340ba1ee01f5c70001b9019c710908042c01a901c8090181001b [Z a1369]
def a1371 := C 0x1be02e022350ba1ed01f5c70001a9322c04080971019c01b9097a001c [Z a1370]
def a1372 := C 0x58019409580ba5b301f5e90001c801b601a971090801ae01b901e30901980019 []
def a1373 := C 0x1002a90b590ba5b201f5e90001b901ae3e08097101a901b601c8090191001a [Z a1372]
def a1374 := C 0x45018b0c120ba9f701f6b60001c83e0408097101a901b901cb090184001a []
def a1375 := C 0x1201871c010ba8f001f69a0001c801ae3e0408097101b901c9090184001a []
def a1376 := C 0x303be315b0ba5b001f5e90001ae019b3e3208097101a901b6090189001c [Z a1373]
def a1377 := C 0x73018e090e0bacff01f6c70001c801b23e097101a901b901d408018b001a []
def a1378 := C 0x436e080c0bb08601f6e60001c801b63e00097101b901c901ee0901910018 []
def a1379 := C 0x65019f22240bb1f501f6f40002bb01e501c9080001b601e3028502e40901aa0013 []
def a1380 := C 0x3f02821e0a0baef601f6d00001c901b97109003e01b601c801d40901900019 [Z a1378]
def a1381 := C 0x2502be28210bb19601f6ee0001c901b9710908002c01b601c801e30a01960019 [Z a1379]
def a1382 := C 0xf01ab480f0bb4c101f79a0001d401b901a971090001b601c801e30901960019 []
def a1383 := C 0x17079201b80c0baef401f6d00001b901a9710908002c3e01b601c80a018e001b [Z a1380,Z a1381,Z a1382]
def a1384 := C 0x2e01b7034d0bb8a801f88d0001ee01e3710001c901df01e502830801960015 []
def a1385 := C 0x1f202c3066f0bb88601f88d0001d401c871003e01b901c901df08018a0019 [Z a1384]
def a1386 := C 0x18e048c0601d40bb7a101f88d0001c871090804002c3e01b901c90a0181001b [Z a1385]
def a1387 := C 0x3f05bb0602b40bb6c101f88d0001a971090804002c323e01b90a79001d [Z a1386]
def a1388 := C 0x3606f75c5c0ba5af01f5e90001a971090804323e019b01ae097b001d [Z a1376,Z a1375,Z a1374]
def a1389 := C 0x2b4089001bd4f0baeb101f6d00001a9710908002c323e019b01b60a0186001d [Z a1383]
def a1390 := C 0x5d03f322670ba1bb01f5c700019b322c04080971019c0866001e [Z a1371]
def a1391 := C 0x411b8202ed680ba1ba01f5c70071090804002c323e019b0965001f [Z a1390,Z a1388,Z a1377,Z a1389,Z a1387]
def a1392 := C 0x400ca50194180ae49701e99900713b08042c323e01880867001f [Z a1315,Z a1311,Z a1312,Z a1310,Z a1316]
def a1393 := C 0x1088301cb020adc9301e7b1003e322c000408096808520020 [Z a1304,Z a1305,Z a1306]
def a1394 := C 0x4e01a70001f50bbcff01f8d6003e322c04083b018807560020 []
def a1395 := C 0x342502070bc1d401f98a0001fc01c92c08090e01ef02f6080183001a []
def a1396 := C 0x101b101a2020bc1d201f9880001c9712c0008090e6801ef0975001c [Z a1395]
def a1397 := C 0x41e12030bc0d601f8f40001c971402c00080e6801df097b001c []
def a1398 := C 0x2019c06200bc5b401fab90001ee01a9680e0904004001fc0979001b []
def a1399 := C 0x7f02b92001af0bc4a501fab90071400004090e6801a901ee0974001c [Z a1398]
def a1400 := C 0x5c03d22b030bc3af01faae0001a9680e090400407101d40973001d [Z a1399]
def a1401 := C 0x602d701ba040bc0d501f8f400680e090804002c407101c90a73001d [Z a1397,Z a1396]
def a1402 := C 0x4018002300bbfd501f8f20001a9680908042c407101be0979001d []
def a1403 := C 0x30601a2f0bbef501f8d80001a9680e0908002c407101b60a0180001d []
def a1404 := C 0x2018b00018d0bc8e601fba70071402c0408096801be0866001e []
def a1405 := C 0x408ec0296300bbef401f8d80071402c000408090e6801a90a72001e [Z a1403,Z a1402,Z a1401,Z a1400]
def a1406 := C 0x780b8902ee010bbef301f8d600680e090804002c4071095f001f [Z a1405,Z a1404]
def a1407 := C 0x30771e190bcdae01fca90002a901ce402c000408028302ce09018a0018 []
def a1408 := C 0x2902953c020bcc9701fc8b000283710804002c4001ce02a90901810019 [Z a1407]
def a1409 := C 0x29018b41070bcece01fcc70001b9710400407601a901d40877001b []
def a1410 := C 0x19401a517160bd18c01fd8b0001a940000471019b01ce01ee087a001a []
def a1411 := C 0x604bb01a51d0bcbc101fbe30001a976402c0004087101b90976001c [Z a1408,Z a1409]
def a1412 := C 0x1a018c03060bcffc01fd880076402c00040871019b01c90976001c []
def a1413 := C 0x18607c801c3270bcaf701fbdf00019b710804002c407601a90975001d [Z a1411,Z a1412,Z a1410]
def a1414 := C 0x4601bc07270bd3ea01fda80001a9713b0804407601ae0873001d []
def a1415 := C 0x2808f301c9280bcaf601fbdf0076402c00040871019b0862001e [Z a1413]
def a1416 := C 0x1960189260f0bd6b201fdb300713b0908042c4001830861001f []
def a1417 := C 0xf0bbd01d4290bcaf501fbdf00713b0804002c4076085d001f [Z a1415,Z a1414]
def a1418 := C 0x2a0c820389020bbef201f8d600402c000408090e68084e0020 [Z a1406]
def a1419 := C 0x18301a038020bdaf301fea00001bd710904324601a901d40877001b []
def a1420 := C 0x2e0196026f0bdca701fed80001a96a462c0408097101c8097a001c []
def a1421 := C 0x560187032e0bddbd01feda006a46322c0408097101c90974001c []
def a1422 := C 0x3804d86a3f0bda8a01fdf300710908042c32466a01a90973001d [Z a1419,Z a1420,Z a1421]
def a1423 := C 0x797603380bdee201fedd007109082c32466a01b6086e001d []
def a1424 := C 0x106d56d4e0bd9fb01fdf30046322c0408095a074e0020 [Z a1422,Z a1423]
def a1425 := C 0x1a7731a220bd8af01fdd90046322c00080e4b074d0020 []
def a1426 := C 0x7501a700029c0be1f101fefe00713b082c4b6a01890766001d []
def a1427 := C 0x2c5750003ba0be0d301fefe005a3b082c325f0650001f []
def a1428 := C 0x46940130be3fa01fefe00715f082c326801830766001d []
def a1429 := C 0xa02956d160be3f701fefe00322c00080e3b5f074d0020 [Z a1428]
def a1430 := C 0x1a62c811a5030adc9201e7b1003b090804002c323e084f0021 [Z a1393,Z a1392,Z a1368,Z a1350,Z a1366,Z a1367,Z a1391,Z a1394]
def a1431 := C 0x2319d405831a0bbeda01f8d6003b0e090804002c40084b0021 [Z a1418,Z a1417,Z a1416]
def a1432 := C 0x805bd6d03bc0be0d101fefe003b0e08002c324b074c0021 [Z a1427,Z a1426,Z a1429]
def a1433 := C 0x501aa11030be69b028083004b3e2f08002c4001a90864001f []
def a1434 := C 0x6048361360a8fec01d6aa00230e0904032406350025 [Z a1230]
def a1435 := C 0x2d018c901999070adc8e01e7b100230e090804002c073b0025 [Z a1430,Z a1431,Z a1425,Z a1424,Z a1432,Z a1433]
def a1436 := C 0x1019115010be99a0280d600713e2c24041b407701c9097d001d []
def a1437 := C 0x4501a804090beba10280f10001897149042c3e587701a9090188001c []
def a1438 := C 0x255206200bee890280fb0001a95d3e2c043271018101d0090189001b []
def a1439 := C 0x1c60189050d0beef302818100711b042c3e5d7701a80872001c []
def a1440 := C 0xe01ed0c090bed850280f500775d3e2c04327101810873001d [Z a1438]
def a1441 := C 0xc02af04570bead30280f100493228042c3e58075a0020 [Z a1437]
def a1442 := C 0x58028d27060be8c50280ca003e2c24041b284007530021 [Z a1436]
def a1443 := C 0x1409813c1e0be8ad0280ca001b0304090e2406340026 [Z a1442,Z a1441,Z a1440,Z a1439]
def a1444 := C 0x1e01d8c22aa0370a8feb01d6aa0000030408090e2307340026 [Z a1434,Z a1300,Z a1289,Z a1290,Z a1288,Z a1287,Z a1286,Z a1299,Z a1435]
def a1445 := C 0x3607f002b51109fcdb01d1f8000e0d090803001207350027 [Z a1214,Z a1215,Z a1216,Z a1218,Z a1219]
def a1446 := C 0x46100650bf2bb02818b002812080517019b06420021 []
def a1447 := C 0x2d01fb1b660bf2ba02818b0017050812283b063d0022 [Z a1446]
def a1448 := C 0x5019b030d0bf4d50281a6002812080517233207480023 []
def a1449 := C 0xa711c0d0bf7f30281db0001ad2d0908052f01a901c8086a001f []
def a1450 := C 0x2d029d69010bf7d70281ca00322d090805172f01a9085a0021 [Z a1449]
def a1451 := C 0x101ab1f030bf6ac0281ab00322d0908172f01a507540021 []
def a1452 := C 0x3201a408030bfa9e0282b300712d0908174d019b075a001f []
def a1453 := C 0x3a018405230bfea20282c0007146170809124d01890865001e []
def a1454 := C 0x1e07f050e0bfbe60282bb003b120917323d06460021 []
def a1455 := C 0x2a03d10a0f0bfbe50282bb003217050809123b07450022 [Z a1454,Z a1453]
def a1456 := C 0x1105f10192030bf5f20281a90023170508092d06390024 [Z a1451,Z a1450,Z a1452]
def a1457 := C 0x170e8b01bf040bf1be0281860017050809121b06350026 [Z a1447,Z a1448,Z a1456,Z a1455]
def a1458 := C 0x704f091c0c81930283de0001d67103091201a401fa0767001e []
def a1459 := C 0x12018902470c848c0284970002823f1c0908037101c9029e090182001d []
def a1460 := C 0xa02b422060c84820284950001c9712f0308091c3f02820977001e [Z a1459]
def a1461 := C 0x18003db52020c838f0283e9003f1c120908032f7101c9096a001f [Z a1460]
def a1462 := C 0x302840b250c818a0283de00712f030809121c01a4085b0020 [Z a1458]
def a1463 := C 0x2801aa0199030bffdd0282c500231c0908031e2d07440023 []
def a1464 := C 0x5d5c0001b90c88e40285990002a9712c1e1b1c2d02ab087d001e []
def a1465 := C 0x2001f00a01ba0c88e3028599002d281c081b1e2c7102a90978001f [Z a1464]
def a1466 := C 0x6002f77d010c88990284da00712c1e1b081c282d01a909730020 [Z a1465]
def a1467 := C 0x188771e190c8c980285d90001a92d1c081b1e2c01d0086a001f []
def a1468 := C 0x5c028120360c8bba0285d700772c1e1b081c2d01a908670020 [Z a1467]
def a1469 := C 0x1c019006040c8e930285f7002c1e1b08121c36074d0022 []
def a1470 := C 0x4c5914020c8fc90286810001c801a4281c08032d01a901f6090182001d []
def a1471 := C 0x1d01b0080c0c90f9028699002d1b03081c283201a401c90971001e []
def a1472 := C 0x303943a050c8fc6028681002d1b03081c283201a4085d0020 [Z a1470,Z a1471]
def a1473 := C 0x95504470c94af0286e80001fa712808031e4001f602c209018a001d []
def a1474 := C 0x63f142c0c96920286f60001fb71281c08032d01f602ba090188001d []
def a1475 := C 0x505726040c99c90287cf0002bb01f6402d1e03082802c7090189001c []
def a1476 := C 0x3601e2285e0c98d80287cd00281c08031e2d4001f602bb097a001d [Z a1475]
def a1477 := C 0x5e7619060c97e20287b40001fc281c08031e2d01f602ba090182001d []
def a1478 := C 0x101b9261a0c95f30286f40001f6402d03081c287101fb097d001e [Z a1474]
def a1479 := C 0x1203d25d010c97ac02879a0001f6402d1e03081c2801fc0977001e [Z a1477,Z a1476]
def a1480 := C 0x13792b040c9bde0288b70001fc031b1e2d4001fa02ab087c001d []
def a1481 := C 0x47b14240c9cff0288f00001fc28031b1e4001fa02af087c001d []
def a1482 := C 0x4b039701bc020c9b990287f900712808031b1e2d4001fa0972001f [Z a1480,Z a1481]
def a1483 := C 0x206ec0191490c94ad0286e80071281c08031e2d4001f60972001f [Z a1473,Z a1478,Z a1479]
def a1484 := C 0x1701845c4b0c9eb00289b50071281c08031b2d4001fb0972001f []
def a1485 := C 0x87b4e010ca092028aa8001c08031b1e2d4001d0085e001f []
def a1486 := C 0x54722090ca195028b8f0001c901812808031e2d4001fa097c001d []
def a1487 := C 0x20cb503b10b0c93940286e000402d1e1b03081c287109670020 [Z a1483,Z a1482,Z a1484]
def a1488 := C 0x201aa76030ca192028af600402d1e03081c280181085d0020 [Z a1486]
def a1489 := C 0x2f0fb805a70c0c93930286e000281c08031b1e2d4008560021 [Z a1487,Z a1485,Z a1488]
def a1490 := C 0x9019234050ca2f5028c8700281c1208031b1e3208520023 []
def a1491 := C 0x513d1068a1b0c8fa40285fd00281c08031b1e2d07480023 [Z a1472,Z a1489]
def a1492 := C 0x5e019504020ca48e028cbb00712d08091c2c325801a40975001e []
def a1493 := C 0xc6a1a070ca686028cd800713f2d08091c2c5801c80977001e []
def a1494 := C 0x1e303bc69050ca48b028cbb00322c1c09081b2d3f085a0021 [Z a1492,Z a1493]
def a1495 := C 0x1d058469070ca489028cbb002c1c09081b1e2d074a0023 [Z a1494]
def a1496 := C 0x508c402950f0bffd10282c5001e030809121c2307410024 [Z a1463,Z a1462,Z a1461]
def a1497 := C 0x184019e05450ca9d8028dd000712c23081c282d4001a50977001e []
def a1498 := C 0x18302ba22460ca9d7028dd000402d281c0805232c71096a001f [Z a1497]
def a1499 := C 0x4703c624470ca9d6028dd0002c2305081c282d4008590020 [Z a1498]
def a1500 := C 0x1019471050caed9028ecf0001ba71322c1c283d01c902c3090193001a []
def a1501 := C 0x77a5b060caddd028df40001ba712c121c283d01a901c8090189001c []
def a1502 := C 0x2018800018a0cb0ea028fd10001c8712c121c282f3d01c9090183001c []
def a1503 := C 0x18b038d01dd070caddc028df40001a93d281c122c327101ba090182001d [Z a1501,Z a1500]
def a1504 := C 0xc019404230cb2cf028fd5003d2f1c122c3277075c001f []
def a1505 := C 0x6e019e06018a0cb4fe0290aa00028b712c081c4001eb02e1080187001a []
def a1506 := C 0x96128080cb7950290b40001eb401c08052c7102920872001b []
def a1507 := C 0x802980a018b0cb4fd0290aa0001eb402f1c12082c71028b090182001b [Z a1505]
def a1508 := C 0x5e01800001de0cb9a80290e900028201d0712c05084001fa029e090193001a []
def a1509 := C 0x6e028d0301df0cb9a70290e90001fa402f08052c7101d00282090188001b [Z a1508]
def a1510 := C 0x4e0199035e0cbccc0291850002b7028201d02c081c029e02bb0801950018 []
def a1511 := C 0x2701ac06020cbeb102918800029e01fc401c082c01d0028202b80901a00019 []
def a1512 := C 0x1e01aa082c0cc0b402919400029e401c08052c01d0028202bb0901900019 []
def a1513 := C 0x2c5706270cbfdd02918e00029e01fc1c08052c01d0028202ba0901980019 []
def a1514 := C 0x6905bb19600cbcca02918500028201d02c05081c4001fc029e09018d001a [Z a1510,Z a1511,Z a1513,Z a1512]
def a1515 := C 0x96000690cc28502919e00028201d02c082f4001fc02a0080189001a []
def a1516 := C 0xb018204440cc3dd0291a50001fc402f1c12082c01d0028b090186001b []
def a1517 := C 0x1810789390b0cbc970290ec0001fc402f1c08052c01d00282090182001b [Z a1514,Z a1515]
def a1518 := C 0x21038903028e0cb8f80290e90001d0712c0508122f4001fa097b001c [Z a1509]
def a1519 := C 0x28e03fc3f018c0cb4fc0290aa00712c0508121c2f4001eb0971001c [Z a1507,Z a1506]
def a1520 := C 0x5f08ed3f210cbc810290ec0001d02c0508121c2f4001fc0975001c [Z a1517,Z a1516]
def a1521 := C 0x7801830001fb0cc7930291fc00028271051c407701ee029e080187001a []
def a1522 := C 0x1641d010cc5d80291c10001ee77402f1c120501fc0874001b []
def a1523 := C 0x266018220cc8ec0291fc0001ee77402f1c1271028b080180001b []
def a1524 := C 0x1c2019c0002de0ccafe0292a700028201d41c2f407701fc028b080191001a []
def a1525 := C 0x1a048153020cc5d70291c1007105121c2f407701ee086f001c [Z a1522,Z a1521,Z a1523]
def a1526 := C 0x2e6019e131a0cc9d80292940001d47105122f407701fa0879001c []
def a1527 := C 0x310db01b2010cb4fb02908f00402f1c1208052c7101d00970001d [Z a1519,Z a1518,Z a1520]
def a1528 := C 0x67079f66030cc5d60291c10077402f1c12057101d4086e001d [Z a1525,Z a1526,Z a1524]
def a1529 := C 0x19b01c218440ccebb0292aa0001ba01a540281c127101c901ee0901920019 []
def a1530 := C 0xa19a202cc110cb4b0028fdb00712c0508121c2f4077096d001e [Z a1527,Z a1528]
def a1531 := C 0x1871be202e7120cb4af028fdb00402f281c1208052c710968001f [Z a1530,Z a1529]
def a1532 := C 0x306ca01e5410cada2028df400322c121c282f3d07570020 [Z a1503,Z a1502,Z a1504]
def a1533 := C 0x1857c050e0cd1f10292c40001a91c1205366801d40762001d []
def a1534 := C 0x2a01c10001eb0cd5bf0292e800028271362c081c019b01c9028b090193001a []
def a1535 := C 0x2502a705010cd4de0292e30001c9019b1c08052c36710282090182001b [Z a1534]
def a1536 := C 0x7d01aa37010cd8bd0292f20001ee01a97136051c019b0282080183001a []
def a1537 := C 0x1402d03b070cd8800292ee00019b1c1205367101a901ee0876001b [Z a1536]
def a1538 := C 0x1d5049251080cd7ff0292ee0001a9713605121c019b01d40875001c [Z a1537]
def a1539 := C 0x11039209360cd4870292df0071362c0508121c019b01c90975001c [Z a1535]
def a1540 := C 0x6ba7c0d420cdda40293bf0001ee01b97136051201fa076f001a []
def a1541 := C 0x44780001bc0cdcaa0293bf0001b9712c08121c01cf0763001c []
def a1542 := C 0x1bd08b976020cd3f00292c900019b1c1208052c367101a90974001d [Z a1539,Z a1538]
def a1543 := C 0x26c006e0cd3840292c900019b1c12082c367101a5086e001d []
def a1544 := C 0x2ca019c0003e60ce0f40293cc0001a53b1c12367101a901ee087e001b []
def a1545 := C 0x4c901810005ca0cdf900293cc0071362c08121c3b01a501c9097d001c []
def a1546 := C 0x1ac018e0002ba0ce2a00293cc0071362c0508121c3b01a9096f001e []
def a1547 := C 0x2ba03920005cc0cdf8e0293cc0071362c08121c3b01a50869001e [Z a1545,Z a1544]
def a1548 := C 0x7c01ec070e0cd18a0292c2001c1208052c3668074e001f [Z a1533]
def a1549 := C 0x18d12dc018a270cd0f10292c2002f1c1208052c36074a0021 [Z a1548,Z a1543,Z a1542,Z a1541,Z a1540,Z a1547,Z a1546]
def a1550 := C 0x2723d004ce420cada1028df4002f281c1208052c3208560021 [Z a1532,Z a1531]
def a1551 := C 0x1018b06440ce4960293cc002c230508121c283208550022 []
def a1552 := C 0x207b00019b0ce6db0293dd0001fc322d1c283b01a5029a080181001c []
def a1553 := C 0x15e02010ce5e10293d60001a53b2808032d327101fa097c001d []
def a1554 := C 0x786e18010ce9a202949b0001ea71322d03081c3b02a9097f001c []
def a1555 := C 0x3401ac08180ceaf00294b30001f371322d031c2801a9028b090189001c []
def a1556 := C 0x147802780cefb90294e40002a901fa322d0308283b028b02ce0a01a1001a []
def a1557 := C 0x2001a21c030cedbb0294c50001a93b2808032d327101fa02a60a0194001b []
def a1558 := C 0x1101d705200ceedd0294e100028b3b2808032d327101fa02a90a0198001b [Z a1556]
def a1559 := C 0x1f503db2a040ced9d0294c10001fa71322d0308283b01a9028b0a0193001c [Z a1557,Z a1558]
def a1560 := C 0x19a5b0001f50cf0f80294eb0001fa71322d03083b01a90295090187001c []
def a1561 := C 0x15019d0001b20cf6ba02958e0002a9322d03081c283b028b02bb0a0195001a []
def a1562 := C 0x4302d105010cf59b02958b00028b3b281c08032d3201fc02a90a0192001b [Z a1561]
def a1563 := C 0x1018310010cf4980294fb0001a93b281c08032d3201fc02a60a018e001b []
def a1564 := C 0x5b6303080cf8d80295920002953b1c08032d3201fc02a9090186001b []
def a1565 := C 0x2f04fd21050cf3b40294f10001fc322d03081c283b01a9028b0a018d001c [Z a1563,Z a1562]
def a1566 := C 0x2b7f11100cfa860295950001fc322d051c283b01a9029a090187001c []
def a1567 := C 0x2d01b8032f0cf8b10295920001fc322d03081c3b01a90295090181001c [Z a1564]
def a1568 := C 0x2019d38020ce8840293e30001a93b2808052d327101e8097c001d []
def a1569 := C 0x7808dc64010cf2ec0294eb0001a93b281c0805032d3201fc0a7c001d [Z a1565,Z a1567,Z a1566]
def a1570 := C 0x105d02a050ced9c0294c10001a93b280805032d327101fa0a0182001d [Z a1559,Z a1560]
def a1571 := C 0x502ad0e190ceaef0294b30001a9281c05032d327101f30978001d [Z a1555]
def a1572 := C 0x15300540cfbec0295cf0001b43b281c052d7101c80872001d []
def a1573 := C 0x7475073b0cfdd80295e50001e5281c0805032d01d701fc0978001b []
def a1574 := C 0x3e01dd076d0cfda60295e50001d7712d0305081c2801e50973001c [Z a1573]
def a1575 := C 0x75019c395c0d80c50296ab003b281c0805032d7101e5096c001d []
def a1576 := C 0x19502f146780cfd9b0295e50001c8281c0805032d7101d70972001d [Z a1574]
def a1577 := C 0x302dd0d3c0ce5a60293d60071322d03081c283b01a50971001e [Z a1553,Z a1552]
def a1578 := C 0x5513e801ec030ce8830293e30071322d0305081c283b01a90a77001e [Z a1568,Z a1554,Z a1571,Z a1570,Z a1569]
def a1579 := C 0x166704250d82d60296e600019b1c0805032d3201d00860001d []
def a1580 := C 0x317112420d85da0296fb0001d71c0805032d7701c802a9097e001b []
def a1581 := C 0x42019705080d888202979000028b772d03081c3b01e502a9090189001a []
def a1582 := C 0x1002a80d530d87b702979000772d0305081c3b01a901e50973001c [Z a1581]
def a1583 := C 0x1d56315010d8d840298c10001eb01a91c05032d3201f30870001b []
def a1584 := C 0x3301a60801a20d8bac0298b90001d0322d0305081c01a901d70975001c []
def a1585 := C 0x5e01e3150a0d8cfb0298c100322d0305081c3b01a901eb096f001c [Z a1583]
def a1586 := C 0x104bc3a020d85d50296f90001a93b1c0805032d7701c80972001d [Z a1580,Z a1582]
def a1587 := C 0x1019a0181010d8a910297b3003b1c0805032d327701c9096c001d []
def a1588 := C 0x6801ac0f100d83c30296ea0077322d03081c3b01a50865001e []
def a1589 := C 0x3c0a9101dd680d84ef0296f90077322d0305081c3b01a9096b001e [Z a1586,Z a1587,Z a1584,Z a1585]
def a1590 := C 0x1734b020d8fba0298d600772d0305081c3b01c8085f001e []
def a1591 := C 0x5c019a0d0b0d92f00299fb0001b9280805032d018901a901fa097c001b []
def a1592 := C 0x2d0196275c0d948a029a8800281c0805032d018901a902830974001b []
def a1593 := C 0x2601a53d010d90ed0299a700019b281c0805032d01a8085e001d []
def a1594 := C 0x7403be61260d92920299e400019b281c0805032d018901a90970001d [Z a1591,Z a1592]
def a1595 := C 0x27a04690d95db029ac50001892d03081c283b01a50865001e []
def a1596 := C 0x551cdc038e3d0ce5a50293d6003b281c0805032d32710964001f [Z a1577,Z a1578,Z a1572,Z a1576,Z a1575]
def a1597 := C 0x1f0eb102c1550d82810296e4003b1c0805032d32770858001f [Z a1579,Z a1588,Z a1589,Z a1590]
def a1598 := C 0x33078001cf1f0d90b20299a5003b281c0805032d01890858001f [Z a1593,Z a1594,Z a1595]
def a1599 := C 0x1501890185030d97e2029af400281c0805032d32019b0858001f []
def a1600 := C 0x65c0a070d99b6029c91003d3603121c323b710863001e []
def a1601 := C 0x401921a470d9d80029cb30001b41c12053640019b01fc0874001b []
def a1602 := C 0x201aa1e440da0c9029da20001fa4036030508127102830977001a []
def a1603 := C 0x174120c0da3b0029e8e00028201b91c0805033601fc02ba0901860019 []
def a1604 := C 0xc4e1c050da2e2029df200028201b91c0803364001fc02b809018e0019 []
def a1605 := C 0x14906020da5cd029eaa0002831c120805033601fc02ba097c0019 []
def a1606 := C 0x2201c826130da4ed029ea40001fc4036030508121c02830971001a [Z a1605]
def a1607 := C 0x1302b84b010da2b5029dd90001fc40360305081c01b90282097b001a [Z a1604,Z a1603]
def a1608 := C 0x35d143d0da88e029fc40002ba0283710803360282028b02c70901a40017 []
def a1609 := C 0x4461f020daae602a0900002c302837108033640028b02c709019c0017 []
def a1610 := C 0x301bc341c0da9a9029fdc00028b028240360871028302bd0801930018 []
def a1611 := C 0x6301af31030daae502a09000028b403603081c71028302c309018d0018 [Z a1609]
def a1612 := C 0x30741b080dadb202a0d40002824036051c71028302ad0801850018 []
def a1613 := C 0x604f401a1030da7fd029fa0000283711c080336400282028b09018a0019 [Z a1608,Z a1610,Z a1611]
def a1614 := C 0x35206160da7ab029f9a000283710503364002820289087e0019 []
def a1615 := C 0x30882029d010da7aa029eff00028240360305081c7102830979001a [Z a1614,Z a1613,Z a1612]
def a1616 := C 0x202d94d110d9fcc029cfb0001b97112080503364001fa0974001b [Z a1602]
def a1617 := C 0x1208fb02a0020da7a9029eff0001b9711c080503364002820976001b [Z a1615]
def a1618 := C 0x204d801b5020da2a5029dc80001b91c12080503364001fc096e001b [Z a1607,Z a1606]
def a1619 := C 0x102d146040d9cd2029cb100019b403605121c7101b4086f001c [Z a1601]
def a1620 := C 0x1911cf04d0010d9fa3029cf7004036030508121c7101b90969001c [Z a1616,Z a1618,Z a1617]
def a1621 := C 0x10018863010db3ac02a2ab0001a93b1c0803364001a501fc02c30a01980019 []
def a1622 := C 0x34018911410db5bb02a3a20001fc01a54036121c3b01a9029a090193001a []
def a1623 := C 0x5401fd77020db3ab02a2ab0001fc01a5403603081c3b01a902820a0195001a [Z a1621]
def a1624 := C 0x1f801a60501880db88502a3bc0002a9028201a540361c3b7102ad0901a10018 []
def a1625 := C 0x18a0189054f0db6fa02a3b700028201a54036033b7101a90289090195001a []
def a1626 := C 0x36534070db2c502a1f70001a9713b120803364001a501fa0a018e001b []
def a1627 := C 0x7203b80a500db6f902a3b70001a9713b1c0803364001a502820a0190001b [Z a1625,Z a1624]
def a1628 := C 0x6d08d901f4110db1dd02a1cd0001a540360308121c3b7101a90a0183001c [Z a1626,Z a1623,Z a1622,Z a1627]
def a1629 := C 0x126b06460dbc9402a3ea0001c9403605123b7101b402c709018d001a []
def a1630 := C 0x3f7f1b080dbef102a48500028201b4711c364001a901d7028b0901a20019 []
def a1631 := C 0x2401f31d090dbef002a4850001d701a94036051c7101b40282090191001a [Z a1630]
def a1632 := C 0x3301c203110dc0f602a4a20001b4713b1205364001a901fa090188001b []
def a1633 := C 0x11038e2c1f0dbde802a3f60001b4711c1205364001a901d7090184001b [Z a1631]
def a1634 := C 0x1501f231020dbba102a3c10001b4713b1c1205364001c9097e001b [Z a1629]
def a1635 := C 0x696f0001d80dc79d02a4dc00028201cf401c3b01c901fc029a0801950018 []
def a1636 := C 0x2fc01a5140f0dc4d402a4c80001cf400308123b7101c901fa090183001a []
def a1637 := C 0xf018f02250dc3c502a4c60001cf4003121c7101c901f30879001a []
def a1638 := C 0x5b02a10002fc0dc5f902a4dc0001cf400308121c3b01c901fc097d001a [Z a1635]
def a1639 := C 0x16018206360dcaa802a5a600028201fa01c90803364001d701fc028b0a01ac0017 []
def a1640 := C 0x4a028d0d3e0dcaa002a5a60001d74036030508127101c901fa0a0189001a [Z a1639]
def a1641 := C 0x1a5f2b530dc8a202a4dc0001d740360305127101c901dd090181001a []
def a1642 := C 0x65781f1a0dc98102a5870001d740360508127101c901e8090183001a []
def a1643 := C 0x5405e2372c0dc2bf02a4a50001c9713b1c1208034001cf0978001b [Z a1637,Z a1636,Z a1638]
def a1644 := C 0x3901b5050f0dccf702a5d20001cf711c1208034001a901d7097e001b []
def a1645 := C 0x10ab8018e2d0dc2be02a4a5004036030508121c3b7101c90a77001c [Z a1643,Z a1641,Z a1642,Z a1640]
def a1646 := C 0x1e13a80296040dbb9f02a3c100713b1c12080503364001a90a76001d [Z a1634,Z a1633,Z a1632,Z a1645,Z a1644]
def a1647 := C 0x409c301f4120db1dc02a1cd00713b1c120803364001a50970001d [Z a1628]
def a1648 := C 0x1a018908580d9bb3029ca9004036030508121c680855001e []
def a1649 := C 0x16329309a61a0d9cbc029cb1004036030508121c3b710963001e [Z a1619,Z a1620,Z a1647,Z a1646]
def a1650 := C 0x198019f0002b70dd1a002a5e000019b7c3608121c7101a80873001a []
def a1651 := C 0x38101a30004a40dcfb302a5e000453608121c32680757001e []
def a1652 := C 0x6201f418080d99b5029c91003b321c1203363d0752001f [Z a1600]
def a1653 := C 0x4103e40004a50dcfb202a5e0003b321c120836450754001f [Z a1651,Z a1650]
def a1654 := C 0x17a0c010dd5df02a69c000282463d281c034001fc02a909018e0019 []
def a1655 := C 0x2018c32070dd49e02a5e80001a9463d281203407101fa090182001b []
def a1656 := C 0x203b158020dd3d502a5e000463d281c120340710864001d [Z a1655,Z a1654]
def a1657 := C 0x4004db018f050dd3d202a5e0003b03121c28323d07510020 [Z a1656]
def a1658 := C 0x63a9e09cf0a0d99b3029c9100321c120805032f3608500021 [Z a1652,Z a1648,Z a1649,Z a1653]
def a1659 := C 0x13c8c06ae150ca995028da400281c120805232c07480023 [Z a1499,Z a1550,Z a1549,Z a1551]
def a1660 := C 0x64f15020dd98802a7830001a93b2c1c09082d4d01c80978001d []
def a1661 := C 0x3c01e637030dd98702a783004d322d08091c2c3b01a90971001e [Z a1660]
def a1662 := C 0x701afd919cd160ca994028da40023030508121c2807410024 [Z a1659,Z a1596,Z a1597,Z a1598,Z a1599,Z a1658,Z a1657]
def a1663 := C 0x1729c30adf100bffd00282c5001c120908031b1e07400025 [Z a1496,Z a1466,Z a1468,Z a1469,Z a1491,Z a1490,Z a1495]
def a1664 := C 0x1301b2025b0dddcc02a7e500492f1e12032801890756001f []
def a1665 := C 0xb7508060de0bf02a7f100019b710312243f7701a90873001c []
def a1666 := C 0x54028014390ddfed02a7ed003f241203283b710756001f [Z a1665]
def a1667 := C 0x6e019605030de2be02a8810001c977681e12035d01fc08780019 []
def a1668 := C 0x1e5002450de3fd02a88600681e12035d7101a901eb08760019 []
def a1669 := C 0x2601d905460de3fc02a8860001a9715d03121e6801d00875001a [Z a1668]
def a1670 := C 0x803fc0a4a0de1f702a881003b2803121e4906450020 [Z a1667,Z a1669]
def a1671 := C 0x1c02a90a380ddcff02a7e1002f241e12032832074e0021 [Z a1664]
def a1672 := C 0x397504600ddc8902a7dd002823031e242d06430022 []
def a1673 := C 0x508f82a390ddcfe02a7e1002803121e242f06410022 [Z a1671,Z a1666,Z a1670]
def a1674 := C 0x2001ab05020de8e202a89a0001fc402f241e092c02820874001d []
def a1675 := C 0x65751f030debb302a8bd0001e501ba711e092c5d01a902820901940019 []
def a1676 := C 0x2a02943b030deacf02a8a10001ba711e12092c5d01a901c8090186001b [Z a1675]
def a1677 := C 0x2d03be0196050deacd02a8a100712f1e12092c325d01a90978001d [Z a1676]
def a1678 := C 0x1c02bb0d250de7fb02a894002c09121e242f4007510020 [Z a1674]
def a1679 := C 0x1d7f05150deea302a9b700241e12092c3b06440021 []
def a1680 := C 0x28018103060de6b802a88f002c23091e242d06450022 []
def a1681 := C 0x1e019535080defdb02a9be00241e09032d3b06400021 []
def a1682 := C 0x6801c51a0d0df18102a9f300403b0309123f490751001e []
def a1683 := C 0x76f00760df6d802aafb00029d5d0309121e4001c902ce0901870018 []
def a1684 := C 0x6d01a21d030df49702aaa60001c971400903465d029b08780019 []
def a1685 := C 0x30292386d0df5b902aac30001c971401e1209035d029d097e0019 [Z a1683]
def a1686 := C 0x5364194b0df2e302aa8d0001c971401e12095d028e08780019 []
def a1687 := C 0x105d601a94d0df2e102aa8d0071401e120903465d01a90974001b [Z a1686,Z a1684,Z a1685]
def a1688 := C 0x70ae33201950ddbd402a7dd00241e1203232806400023 [Z a1672,Z a1673]
def a1689 := C 0x1908ef01ad070de6b702a88f00241e1209232c06420023 [Z a1680,Z a1678,Z a1677,Z a1679]
def a1690 := C 0x3e7405030dfbb802abf30068281208002c3f7101e50974001b []
def a1691 := C 0x1876105010dfce902abf800713f320012286801d4086d001c []
def a1692 := C 0x1b6906010dfed002abfd00773f2c0008126801c80867001c []
def a1693 := C 0x202830601820dfdcf02abfd00681208002c323f770860001d [Z a1692]
def a1694 := C 0x5501a108130e808802ac910068281208002c3f01890860001d []
def a1695 := C 0x18202c80a340dfb8702abf30068281208002c323f71096c001d [Z a1690,Z a1691]
def a1696 := C 0x1c01a108020e82e802acba000189713b12003f7701d40874001b []
def a1697 := C 0x2b01b443010e85d802ace302fec3f08002ce019b12002c323f02a902ed0901980017 []
def a1698 := C 0x1a902d8784c0e858d02ace30001d0019b711208002c323f02a90a018e0019 [Z a1697]
def a1699 := C 0x6d03bd0193010e84e402acc80001a93f322c00081271019b01d00a0189001a [Z a1698]
def a1700 := C 0x2e0190191c0e8ac902adfa0001c81208002c3f7701b901fc0901800019 []
def a1701 := C 0x220195310c0e8bfb02ae9300711208002c323f01b901eb09780019 []
def a1702 := C 0x101ae290b0e8da702aec40001ee01b9773f32001201fc087b0018 []
def a1703 := C 0x164c15060e89df02ade30001b9773f2c08127101c00877001a []
def a1704 := C 0x3018604030e8fd302aef50001c83f2c00081271019b01d0097d001a []
def a1705 := C 0x1805dd0190070e89de02ade300711208002c323f7701b90974001b [Z a1703,Z a1700,Z a1701,Z a1702]
def a1706 := C 0x75a080a0e898402addb00019b711208323f7701ae0876001b []
def a1707 := C 0xa04a10193020e84e302acc800019b711208002c323f7701a90a0186001b [Z a1699]
def a1708 := C 0x3d560001930e91b102aefe00019b711208002c323f01d00976001b []
def a1709 := C 0x2ba7f28010e93dc02af9e0002ce77322c123b01c902da08018d0018 []
def a1710 := C 0x1e0189023b0e928902aefe0001a9772c08123b71019d01c8090189001a []
def a1711 := C 0x2b401cf461e0e939202af800077322c08123b71019d01c9090183001a [Z a1709]
def a1712 := C 0x3101a0050b0e978a02afc600019d713b12082c7701c80876001b []
def a1713 := C 0x19603f7483c0e928802aefe00019d713b12082c327701a9090182001b [Z a1710,Z a1711]
def a1714 := C 0xb018b0001960e95ff02afc600713b12082c327701bf0870001b []
def a1715 := C 0x1704c270e99e902afd10002d701a4711208002c7701a901e5038a0b01ba0017 []
def a1716 := C 0x1a902850189220e99a502afcf0001e501a9772c0008127101a402d70a019b0018 [Z a1715]
def a1717 := C 0x2a0181220c0e9ea502b1810002d702ca02bb01a9772c000801c802d6038a0b01d90012 []
def a1718 := C 0x52018f0001e10ea08b02b1cb0002d601c83b082c7701a902bb02ca02dc0a01c40013 []
def a1719 := C 0x52039050020e9e8a02b0fb0002ca02bb01a9772c00083b01c802d60a01ad0014 [Z a1717,Z a1718]
def a1720 := C 0x1019b06720e9cdc02b0f300028201c801a43b08002c7701fc02a90a01a40017 []
def a1721 := C 0x1e03910189230e99a402afcf0001a4713b1208002c7701a901e50a018e0019 [Z a1716]
def a1722 := C 0x14619010ea3c602b28d0002d702ca02bb77322c000802d603890a01bf0012 []
def a1723 := C 0x506103010ea4cd02b2bf0002dc02ca77322c083b01c902d602fd0a01c30012 []
def a1724 := C 0x201ba4f010ea39202b1f00002d601c908002c327702bb02ca02d70a01b40013 [Z a1722]
def a1725 := C 0x5b03a756020ea39102b1f00002ca02bb77322c00083b01c902d60a01a70014 [Z a1724,Z a1723]
def a1726 := C 0xb04bd5c060ea2f502b1ec00028201c901a43b08002c327702bb0a019c0017 [Z a1725]
def a1727 := C 0x1e82d03140ea8d102b2ce0002e301a4713b082c3201eb03840901a40015 []
def a1728 := C 0x19f01bb03590ea88c02b2ce0002a901eb322c00083b7101a402e30a01a10016 [Z a1727]
def a1729 := C 0xa018719020eab8e02b2d50002ca3b08002c3201a901eb02c302ce0a01aa0015 []
def a1730 := C 0x2b02b0035a0ea88b02b2ce00028201a4713b08002c3201eb02a90a019c0017 [Z a1728]
def a1731 := C 0x4702811e040eab8c02b2d50001a4713b08002c3201a901eb02c30a019a0017 [Z a1729]
def a1732 := C 0x370594255c0ea88902b2ce0001a4713b1208002c3201a901eb0a018a0019 [Z a1730,Z a1731]
def a1733 := C 0x2e701c105050eaf9202b38700028001a4713b00327701a902820901960017 []
def a1734 := C 0x2a60389072d0eae8b02b3850001a4713b1200327701a901ee0901880019 [Z a1733]
def a1735 := C 0x7908df029d240e99a302afcf0001a9772c0008123b7101a401c80a018d001a [Z a1721,Z a1720,Z a1719]
def a1736 := C 0x4905bb60790ea28202b1ec0077322c0008123b7101a401c90a0187001a [Z a1726]
def a1737 := C 0xb068c27490ea7bd02b2cc0001a9322c0008123b7101a401d00a0189001a [Z a1732]
def a1738 := C 0x29f03d2190b0eadc902b2f30001a9773200123b7101a401d4090187001a [Z a1734]
def a1739 := C 0x55200570eb6cc02b3d40002bb01d401c8003b01eb028202ca08019b0014 []
def a1740 := C 0x201bc03010eb5e502b3d100028201eb01a43b0001c801d402bb0801940015 [Z a1739]
def a1741 := C 0xb019d21120eb4bb02b3ae0001d400123b7101a401d001e5087f0018 []
def a1742 := C 0x1201800a020eb3bb02b3a40001d401c800127101a401d001d70801850018 []
def a1743 := C 0xb01920e390eb8c502b4800001e501d001a41208002c01d701fc09018a0017 []
def a1744 := C 0x337804040eb9f502b4900001d001a4713b1208002c01e5097e0019 []
def a1745 := C 0x6704dd5c030eb3ba02b3a40001d001a4713b120001c801d4087e0019 [Z a1742,Z a1741,Z a1740]
def a1746 := C 0x1101a80e0c0ebb9402b4940001c87700123b7101a401d4087b001a []
def a1747 := C 0x301a11c010ebccc02b4a20001a4713b1208002c3201d00976001b []
def a1748 := C 0x201860001880eb2b202b38c0001a4713b12082c7701c00876001b []
def a1749 := C 0x1e818f703bf1a0e98db02afcd0001a4713b1208002c327701a90a0186001b [Z a1735,Z a1736,Z a1737,Z a1738]
def a1750 := C 0x109940196020eb3b802b38c0001a4713b1208002c7701c8097a001b [Z a1745,Z a1743,Z a1744,Z a1746]
def a1751 := C 0x305d02150ebf8802b4c10001ae3f3208123b7101a901d0090187001a []
def a1752 := C 0x6e0184052c0ebfe902b4c30001c0773f2c08123b7101c9090185001a []
def a1753 := C 0x292702250ec39102b4da0002d701e501c912082c3f01fc02f30901a40015 []
def a1754 := C 0x4a01b5053d0ec2f902b4da0001fc01d03f2c00081201c901e502d70a019f0016 [Z a1753]
def a1755 := C 0x31018c024a0ec4ae02b4df0001fc01d03f2c08123b01c901e502dc0a01a90016 []
def a1756 := C 0x901bc0001c50ec6c702b4e60002c301d02c083b01c901e502b202ce0901ad0014 []
def a1757 := C 0x2702970201e40ec6a802b4e600028201d02c083b7101c901e502b20901a10016 [Z a1756]
def a1758 := C 0x1018052010ec8e502b4e80001eb01c97112002c3f01c801f309018e0017 []
def a1759 := C 0x101910c140ec1c702b4c80001d001c83f00123b7101c901d409018d0018 []
def a1760 := C 0xe05e110020ec2f702b4d80001d03f2c0008123b7101c901e50a018d0018 [Z a1754,Z a1755,Z a1757]
def a1761 := C 0x2401f773020ec8e402b4e80001c83f2c0008123b7101c901eb0a018d0018 [Z a1758]
def a1762 := C 0x104208130eccc302b5e90002c301c93b003f7701c802bb02d40901a80013 []
def a1763 := C 0x201db0181150eccc102b5e900028201ee01c93b003f7701c802bb0901a00015 [Z a1762]
def a1764 := C 0x3302f30195080ecbe202b5e30001c8773f00123b7101c901ee09018b0018 [Z a1763]
def a1765 := C 0x3003d30199020ecb8502b5df0001c9713b12003f7701c801d409018a0019 [Z a1764]
def a1766 := C 0x2c4c1d300eced802b6f80001c9711208002c3f7701c801d70a01900019 []
def a1767 := C 0xb01a3290a0ed0d102b7bd0001eb01d43f00123b7101e502a90901930016 []
def a1768 := C 0xd01b105340ed4bf02b8b30002ce01c83f123b01a9028002ea08019b0014 []
def a1769 := C 0x345729210ed3e802b88a0002ce01c83f123b01a901eb028002dc0901af0014 []
def a1770 := C 0x4019f191f0ed69202b8ba0001eb01a9713b003f01c801ee02c309019e0015 []
def a1771 := C 0x60029f33010ed5fc02b8b80001ee01c83f003b7101a901eb028209019b0016 [Z a1770]
def a1772 := C 0x5705977f060ed38d02b7ec0001eb01a9713b12003f01c801ee09018e0017 [Z a1769,Z a1768,Z a1771]
def a1773 := C 0x702c52f140ed0c702b7bd0001d43f00123b7101a901d001e509018d0018 [Z a1767]
def a1774 := C 0x147a28030ecfcd02b7950001d401c83f00127101a901d001d70901930018 []
def a1775 := C 0x506a00189070ed38c02b7ec0001d401c83f00123b7101a901eb09018d0018 [Z a1772]
def a1776 := C 0x36018710060eda8402b8fb0001d001a9711208002c3f01c801d70a01920019 []
def a1777 := C 0x60ab801e6040ecfcc02b7950001d001a9713b12003f01c801d409018c0019 [Z a1774,Z a1773,Z a1775]
def a1778 := C 0x201ab10350edc8a02b98d0001e501a97112003f7701d701ee0901920017 []
def a1779 := C 0x50e8602cd160ec1c502b4c80001c8773f2c0008123b7101c90a0189001a [Z a1759,Z a1760,Z a1761,Z a1765,Z a1766]
def a1780 := C 0x380cbc01f8050ecfcb02b7950001c83f2c0008123b7101a901d00a018b001a [Z a1777,Z a1776]
def a1781 := C 0x7701ba0901880ee08b02b9f10002ce01c93f32123b028002ea0801950014 []
def a1782 := C 0x19b7a03020ee39602ba820001ee01c93f32003b7101eb02d60901990014 []
def a1783 := C 0x7002af0b300ee28c02b9fa0001eb713b00323f01c901ee02c30901980015 [Z a1782]
def a1784 := C 0x6c02df51230edef102b9a90001c93f3200123b7101eb02800901890016 [Z a1781]
def a1785 := C 0x2306da5e240edef002b9a90001eb713b1200323f01c901ee0901880017 [Z a1784,Z a1783]
def a1786 := C 0x255d022e0ede9202b9a70001d401c93f3200127101d001d709018d0018 []
def a1787 := C 0x7201c70e01880ee6fd02baa60001a9713b1208002c323f01d00a0184001b []
def a1788 := C 0x2d01f80201ad0ebdf002b4c10001a9713b1208323f7701ae090184001b [Z a1751]
def a1789 := C 0x18808ee7f310ede8f02b9a700713b1208002c323f7701c90a0182001b [Z a1786,Z a1785]
def a1790 := C 0x102c4291e0e81e002ac9900773f2c0008123b7101890973001c [Z a1696]
def a1791 := C 0x3d0de302bc010e84a402acc200773f322c00081271019b0973001c [Z a1707,Z a1706,Z a1705,Z a1704,Z a1708]
def a1792 := C 0x702ad705f6010ebdef02b4be00773f322c0008123b7101a90a0181001c [Z a1788,Z a1752,Z a1779,Z a1780,Z a1778,Z a1789,Z a1787]
def a1793 := C 0x1259504f3010e98da02afcb0077322c0008123b7101a40973001c [Z a1749,Z a1748,Z a1750,Z a1747]
def a1794 := C 0x19f7c093c0ee9e702babc007e3f322c002871019b086f001c []
def a1795 := C 0x255400790eeb8902bac5007e322c00283b7101a4086f001c []
def a1796 := C 0x46e00720eedc902bae00001a8019b7128120001a401d4087a0019 []
def a1797 := C 0x4f018403150ef08002bafe0002a901892c0008122871028302ca0a019b0016 []
def a1798 := C 0x55700001c50eeed002bafe0001b901a401892c0008287101a902820a01990018 []
def a1799 := C 0x1c601a30002e90ef1e202bb860001fc01a401890028019b01a901ee028209019f0016 []
def a1800 := C 0x3d02db060d0eeebb02bafb0001a971281208002c018901a401b90a018c0019 [Z a1798,Z a1797]
def a1801 := C 0x77059a26010eeeba02bae00001a401892c0008122871019b01a90a018b001a [Z a1800,Z a1799]
def a1802 := C 0x126500770ef3d402bb860001a4018908122871019b01ae087b001a []
def a1803 := C 0x601a541070ef5bf02bba90002c301a92808002c3f01a8028302ce0a01a40015 []
def a1804 := C 0x4a02dc6b080ef5be02bba900028301a83f2c0008287101a902c30a019b0016 [Z a1803]
def a1805 := C 0x6004a401a4030ef4f902bb920001b901a83f2c0008287101a902820a01950018 [Z a1804]
def a1806 := C 0x247e06010ef9fd02bcb80001a9019b712812003f01a801d40901880019 []
def a1807 := C 0x1a55620010efc9102bcc80001ee01c901893f00122801b901fc09018f0016 []
def a1808 := C 0x4868043f0efdcd02bce80001ee01c901893f00122871028309018d0016 []
def a1809 := C 0x1019102460efeb702bcec0001d401b92812003f018901c901fc09018e0017 []
def a1810 := C 0x1e403e73d050efc8d02bcc80001a901893f2c000812287101b90a0187001a [Z a1807,Z a1808,Z a1809]
def a1811 := C 0x6a06df01c2020ef4c902bb8600019b71281208002c3f01a80974001b [Z a1805,Z a1806]
def a1812 := C 0x207e12601d30eece802bae000019b71281208002c018901a40978001b [Z a1796,Z a1801,Z a1802]
def a1813 := C 0x1d36603070eec8202badd00019b712812082c0189019d0874001b []
def a1814 := C 0x3c01a00001dc0efffc02bd8500019d713b2812082c01a80870001b []
def a1815 := C 0x5e01a10001ff0f83df02bda90001ee01a800122801a401a901d701fc0901950016 []
def a1816 := C 0x28201b209080f82aa02bda00001a4713b281208002c01a801c90a01880019 []
def a1817 := C 0x7048d225a0f81d802bda00001a82c000812283b7101a401a90a0187001a [Z a1816,Z a1815]
def a1818 := C 0x1dd13fa02c0010eec8102bac50001893f2c0008122871019b0973001c [Z a1813,Z a1812,Z a1811,Z a1810]
def a1819 := C 0x3a018f03270f87b502be9a0001c801b971281201a901bf01d408018c0017 []
def a1820 := C 0x48f018a12360f88c802be9d0001bf322c0812287101b901c90901850018 []
def a1821 := C 0x48b03821501880f86d402be9a0001b9712812082c3201a901bf0901840019 [Z a1819,Z a1820]
def a1822 := C 0x1c301ab0002ee0f8af302beaf0001c801ae01a47128120801b901c90901920017 []
def a1823 := C 0x801bb083b0f8ee302beb700028301e501c901a4280001ee028202bb0901aa0011 []
def a1824 := C 0x3d01a108210f8dc002beaf0001fc01e501c901b901a428120002800901980013 []
def a1825 := C 0xc049b1e360f8dab02beaf0001a9322c000812287101a401b90a0187001a [Z a1824,Z a1823]
def a1826 := C 0x106e31e02f30f8aee02beaf00019b322c000812287101a40973001c [Z a1822,Z a1825]
def a1827 := C 0xb0b944f018c0f86d002be9a0071281208002c323f019b096e001d [Z a1821,Z a1826]
def a1828 := C 0x367de0e9b290e81d502ac9900713b1208002c323f77096e001d [Z a1790,Z a1791,Z a1713,Z a1714,Z a1712,Z a1793,Z a1792]
def a1829 := C 0x18c1ad003d5020eec8002bac500713b281208002c3f0189096e001d [Z a1818,Z a1814,Z a1817]
def a1830 := C 0x1db5e034b0f93bc02bef400019b77002c323f7e01a90876001b []
def a1831 := C 0x1be01db0301ab0f92dc02bef4007e3f322c0077019b0763001c [Z a1830]
def a1832 := C 0x1ab6507080f91f702beed007e3f2c003b7701890763001c []
def a1833 := C 0x1e101860002e70f97be02bf820001a8771208002c01a401b9086e0019 []
def a1834 := C 0x201a80001aa0f98fb02bf820001a9771208002c018901a401b90901800019 []
def a1835 := C 0x1c029e0601d50f98d002bf820001a401892c00081277019b01a9097f001a [Z a1834]
def a1836 := C 0x27b1b010f9ba102bf8a0001a9771208002c3f01a801b9097c0019 []
def a1837 := C 0xc01a6042f0f95f502befb00019b7712082c0189019d0768001b []
def a1838 := C 0x18501b51201a80f9ce302bfb000019b771208002c3f018901a9097a001b []
def a1839 := C 0x101ab3f010f9f9c02bfc20001a4773b1208002c01a80868001b []
def a1840 := C 0x18208a74b010f95f402bef70001893f2c00081277019b0867001c [Z a1837,Z a1833,Z a1835,Z a1836,Z a1838]
def a1841 := C 0x1901c50001de0fa18402c09200019d7712082c32019b01a90876001b []
def a1842 := C 0x203fd0a090f91f602beed00773b002c323f7e075e001d [Z a1832,Z a1831]
def a1843 := C 0xc03885701e00fa18202c09200771208002c323f019b0862001d [Z a1841]
def a1844 := C 0x6112a702800a0f91f502beed003f322c0008123b77085d001e [Z a1842,Z a1840,Z a1839,Z a1843]
def a1845 := C 0xa0190a112d42a0e81d402ac99003f322c000812283b710969001e [Z a1828,Z a1794,Z a1795,Z a1829,Z a1827]
def a1846 := C 0x2a06ce26350dfb8602abf3003f322c0008122868085b001e [Z a1695,Z a1693,Z a1694]
def a1847 := C 0x316513540fa5d502c1820001872812082c407101ed0872001b []
def a1848 := C 0x616841050fa6ec02c1b30001ae714008121e286801c9090181001a []
def a1849 := C 0xc0184120d0fa9f702c2840001fc01ee01c94000286801fb028209019d0016 []
def a1850 := C 0x4302a124010fa99b02c1fc0001ee01c971400012286801fb09018b0018 [Z a1849]
def a1851 := C 0x1903eb3f230fa8b702c1f80068281e1208002c407101c90a7e001b [Z a1850]
def a1852 := C 0x805c901a2010fa6ea02c1950071402c0008121e286801a90a7d001c [Z a1848,Z a1851]
def a1853 := C 0x10185062d0fae8d02c2d200681e1208002c407701c90972001b []
def a1854 := C 0x601f637030fada402c2bd0077402c0008121e6801a90971001c [Z a1853]
def a1855 := C 0x402e73d060facb502c2b700681e1208002c4077085e001d [Z a1854]
def a1856 := C 0x3501a505470fb1b302c3ea0002bb01c97e3b002c407702e809019a0017 []
def a1857 := C 0x48018105260fb0b102c3e50001fc772c001e3b7e01c902ba0901910018 []
def a1858 := C 0x1901980180080fb3c202c4a40001eb01a9402c001e3b7e02ce09018d0018 []
def a1859 := C 0xc029901a1010fb38d02c489007e713b1e002c4001a901eb0901840019 [Z a1858]
def a1860 := C 0x103bc5b010fafd002c3940077402c001e3b717e01c9090181001a [Z a1857,Z a1856]
def a1861 := C 0x2401830001a70fb7b302c5e500019b402c00081271018701d0097b001a []
def a1862 := C 0x601820001880fba9702c6840001c901877112082c4001d002bf0901920017 []
def a1863 := C 0x132502150fbe8702c6eb0002fd02ba01eb01c93b1208002c03870a01b00013 []
def a1864 := C 0x2401b60182140fbda202c696002c0008123b018701c901eb02ba02fd0a01a30014 [Z a1863]
def a1865 := C 0x2b3c00670fbccf02c6960002bb2c123b018701c901eb02ba02fa0901b10014 []
def a1866 := C 0xc4202380fbf9202c7b00002bb2c00083b018701c901eb02ba03810a01b30014 []
def a1867 := C 0x647b02760fc18002c7fc0002fc02cd2c123b01c902de02fd0801ab0010 []
def a1868 := C 0x1b702aa077a0fc0fc02c7fc0002cd2c00123b01c901eb02bb02de0901a10014 [Z a1867]
def a1869 := C 0x1db03ce01ea010fbccd02c6920001fc2c0008123b018701c901eb02ba0a019b0016 [Z a1865,Z a1864,Z a1866]
def a1870 := C 0x19e06f601f1050fbcc902c6920001eb01c901873b1208002c4001fc0a01900017 [Z a1869,Z a1868]
def a1871 := C 0x601ab0e020fbb9d02c6840001d04008123b71018701c901e909018f0018 []
def a1872 := C 0x202811c740fb99c02c5e80001d0402c00081271018701c901d70a01910018 [Z a1862]
def a1873 := C 0x2201a9312f0fc5f702c88600028201ee01c901873b00407702bb09019e0015 []
def a1874 := C 0x2f6b00019a0fc58c02c88600028201ee01c901873b007701fc02ba0901a60015 []
def a1875 := C 0x38703ba39030fc4da02c8830001ee01c901873b1200407701fc09018e0017 [Z a1874,Z a1873]
def a1876 := C 0x1f604da39120fc4cb02c8830001c90187713b1200407701d40901880019 [Z a1875]
def a1877 := C 0x120bb0029b750fb99b02c5e80001c90187713b1208002c4001d00a018a0019 [Z a1872,Z a1871,Z a1870]
def a1878 := C 0x7d5903290fcaf202c8bc0002a901d701d00187710001d4028202ba0901ae0015 []
def a1879 := C 0x5028803600fcabb02c8bc0001d701d0018771004001a901d4028209019e0017 [Z a1878]
def a1880 := C 0x145614140fcd9802c8db00028001eb0187713b004001a903810901a20015 []
def a1881 := C 0x1a47a03030fcfb702c98e00028201eb018771004001a901ee02d70901a60015 []
def a1882 := C 0xa70007a0fd0db02c99100028201eb713b004001a901ee02de0901a20015 []
def a1883 := C 0x36500680fced202c98e00028201eb0187713b004001a902d409019e0015 []
def a1884 := C 0x1a201d035300fccc802c8d90001a94000123b71018701eb028009018d0016 [Z a1880]
def a1885 := C 0x387f0001b70fd29f02c9960002ba028201eb01873b0001d402a902bb0901b00013 []
def a1886 := C 0x6501980001fd0fd48202c99d0002a901d440003b018701eb028202bb0901a50014 []
def a1887 := C 0x4803c60701e50fd1f102c99600028201eb01873b004001d401fc02a90901a20015 [Z a1885,Z a1886]
def a1888 := C 0x1e705a857010fccc702c8bf0001eb0187713b12004001a901ee09018c0017 [Z a1884,Z a1883,Z a1881,Z a1882]
def a1889 := C 0x17b1f020fd68202c9b80001a94000123b71018701d001ee09018b0018 []
def a1890 := C 0x1b10cef01b9018c0fca8f02c8bc0001d00187713b12004001a901d409018a0019 [Z a1879,Z a1888,Z a1887,Z a1889]
def a1891 := C 0x30e9e01b9018d0fca8e02c8bc0001a9402c0008123b71018701d00a0189001a [Z a1890]
def a1892 := C 0x18d10f402d4760fb99a02c5e80077402c0008123b71018701c90a0187001a [Z a1877,Z a1876]
def a1893 := C 0x4a20b404930e0fb8cc02c5e5000187713b1208002c407701a90a0186001b [Z a1892,Z a1891]
def a1894 := C 0xe029e207f0fb6ae02c5c5000187711208002c4077019b0978001b [Z a1861]
def a1895 := C 0x2a019f1c010fd9f302c9fa0001b901a94008121e7101ae01d009018b0018 []
def a1896 := C 0x1b86311010fdce602ca9a0001eb01c94008121e71019b02ec0901950016 []
def a1897 := C 0x1a01951b01940fdded02caab0001d001ae019b1e12084001c901fc0901900017 []
def a1898 := C 0x1501a936030fdf9902cac600019b711e1208407701a901cb0901880019 []
def a1899 := C 0x303942c620fdc8502ca9a0001ae019b711e1208407701c90901880019 [Z a1896,Z a1897]
def a1900 := C 0xa682c1f0fe19802cb9a0001d401c94000121e7101d0028309018d0016 []
def a1901 := C 0x1da01b003390fe3ec02cbdf0001fc01d01e12084001c901e902830901960015 []
def a1902 := C 0x4301920001d50fe5a102cbe20001c94008121e7101b901d001ff09018f0016 []
def a1903 := C 0x1d502a707380fe2fa02cbdb0001e901c94008121e01b901d001fc0901930016 [Z a1901]
def a1904 := C 0xa01b12e280fe6ce02cbe20001fb01b97108002c4001c901eb02820a01a20015 []
def a1905 := C 0x3a018c0001c60feaa502cda70002e302ba01b91e082c01c902bb02ea0901b20011 []
def a1906 := C 0x1018902380febb302cda70002bb028201eb01c92c000801b902ba02e80a01bb0012 []
def a1907 := C 0x103885a010fe9b402cccf0002ba01b91e08002c01c901eb028202bb0a01aa0013 [Z a1905,Z a1906]
def a1908 := C 0xe01a90001b70feee802cdb40001eb01c9402c00081e01b902bb02d60a01a30012 []
def a1909 := C 0x297018607350fed8202cdad0002c301eb01c92c000801b902bb02c90901a30012 []
def a1910 := C 0x7039807370fed8002cdad00028201eb01c9402c00081e01b902bb0a019f0014 [Z a1909,Z a1908]
def a1911 := C 0x4d3570005aa0ff38402cdd60002f001c92c081202ba02e402ea02fd0901bf000e []
def a1912 := C 0x3cc2f0003fb0ff4b302cdd60002fc02e402ba12082c01c902e802fd0901c0000d []
def a1913 := C 0x2b301dd0004900ff49e02cdd60002e802bb01c92c081202ba02e402fc0901bb000e [Z a1912]
def a1914 := C 0x49101d60005e70ff2c702cdd60002ea02e402ba12082c01c902bb02f00901ba000f [Z a1911]
def a1915 := C 0x5505950005ea0ff2c402cdd60002bb01eb01c92c0008121e02ba02e40a01a50012 [Z a1914,Z a1913]
def a1916 := C 0x3506d603020ff1a302cdd300028301eb01c92c0008121e01fc02ba0a019d0014 [Z a1915]
def a1917 := C 0x2e07e222010ff09e02cdb40001fc1e1208002c4001c901eb02830a01920015 [Z a1916]
def a1918 := C 0x1d01bb0a280ff88602cdd60001eb01c9402c00081e7101b902820a01970016 []
def a1919 := C 0x280fa801a2020fe8de02ccb40001eb01c9402c0008121e01b901fc0a018f0016 [Z a1907,Z a1910,Z a1917]
def a1920 := C 0x183d0c090ffbe102ce960002e402ba028201fb01c92c0802bb02f30901c10010 []
def a1921 := C 0x1d01c618020ffaf402ce8c0002bb01d008002c01c901fb028202ba02e40a01bc0011 [Z a1920]
def a1922 := C 0x2301891e010ffcd602cea400028301fc01d008002c01c901fb02ba02d60a01b80011 []
def a1923 := C 0x2a01a0102a0ffeab02cec400028301d008002c4001c901fb02bb02d60a01b00011 []
def a1924 := C 0x4a03ef42010ffa9c02ce8200028301fc01d008002c01c901fb028202ba0a01b40013 [Z a1921,Z a1922]
def a1925 := C 0x206ce018c030ff9db02cde00001d001b9711208002c4001c901fb0a01940017 [Z a1924,Z a1923]
def a1926 := C 0x3204af0d010fe29502cbd50001d001b9711e12084001c901e909018e0017 [Z a1903,Z a1902]
def a1927 := C 0x17138301fe320fe6c402cbe20001b9711e1208002c4001c901eb0a018a0017 [Z a1904,Z a1919,Z a1918]
def a1928 := C 0x15b29091082e002cfd300028301fb7100407701c901ee02c30901a60013 []
def a1929 := C 0x947005010829902cfd300028301fb71007701c901ee028202ba0901ae0013 []
def a1930 := C 0x17a027710818c02cfb90001fb01b9711200407701c902800901940015 []
def a1931 := C 0x1201b001e40d1086f502d0b30002bb028001c9774000121e02e40901990012 []
def a1932 := C 0xe01990001a71085db02d0b300028301fc1e12007701c9028002ba09019c0013 []
def a1933 := C 0x1c001a70f5710849b02d0a400028001c97740001e01b901fc028209019b0014 []
def a1934 := C 0x3b680001a31089ca02d29e0002ba028201c977001e01fc028302d40901ad0012 []
def a1935 := C 0x18401821613108bd202d2c60002bb028201c97740001e028302d40901a50012 []
def a1936 := C 0x2064000184108cd402d2dc0002bb028201ee01c977401e028302dc0901b70012 []
def a1937 := C 0x2e018a0a0e108dca02d2dc00028301fc1e00407701c901ee02c30901a00013 []
def a1938 := C 0xe02d83a04108af202d2a20002831e00407701c901ee028202bb0901a00013 [Z a1935,Z a1936]
def a1939 := C 0x1f05fb4802851088e802d29e0001fc01b91e00407701c901ee028209019a0015 [Z a1934,Z a1938,Z a1937]
def a1940 := C 0xf6c007b108fd602d2fe0002830280711e4001c9028202a808019c0013 []
def a1941 := C 0x5903a66e061080f302cfb60001ee01c9774000127101b901fb0901930016 [Z a1930,Z a1929,Z a1928]
def a1942 := C 0x10ae802c25910849902d0a40001ee01c9774000121e01b901fc09018d0016 [Z a1933,Z a1932,Z a1931,Z a1939]
def a1943 := C 0x110a603f9021080b302cfa40001b9711e1200407701c901ee0901880017 [Z a1941,Z a1942,Z a1940]
def a1944 := C 0x1460023d1093ee02d3c400711e12004001a901eb028002e40901940013 []
def a1945 := C 0x19a019b0f121095bf02d3e60002c301eb01a940001e7101ee02e40901a30012 []
def a1946 := C 0x38e01a4050d1099a202d3fc0002e301ee1e004001a901eb02ce02e40901ae0011 []
def a1947 := C 0x3e7f07021097f202d3f50002ce028201eb01a940001e028302d40901a90012 []
def a1948 := C 0x1c101890002ca109b8a02d4810002ce028201eb01a940001e01ee02e40901a90012 []
def a1949 := C 0x1ad04b60c031097f102d3f500028301ee1e004001a901eb028202ce0901a40013 [Z a1947,Z a1946,Z a1948]
def a1950 := C 0x37400771096fd02d3f500028301ee710001a901eb028202c908019c0013 []
def a1951 := C 0x7701fd170b10958002d3de00028301ee711e004001a901eb02c309019e0013 [Z a1945]
def a1952 := C 0x102910a4d1092d002d3bc0001b9711e12004001a901eb028009018c0015 [Z a1944]
def a1953 := C 0x4a08a93b011094e102d3c60001ee01b9711e004001a901eb02820901980015 [Z a1951,Z a1950,Z a1949]
def a1954 := C 0x4d6c0001b91091e402d3bc0001ee01b91e12004001a901eb01fc0901900015 []
def a1955 := C 0x2520403109fa302d49c00028301fb01d4120001a901eb01fc02ba0901a80013 []
def a1956 := C 0x574061a109df402d4940001fc01eb01a9400001b901d401fb02820901a70014 []
def a1957 := C 0x501be100110a0ca02d4a600028301fb01d471004001eb028202a90901aa0013 []
def a1958 := C 0x717d0001ee10a2cd02d4d50002bb02a9028201eb001e028302ba02c00901b70010 []
def a1959 := C 0x1ad02a00301f010a2cb02d4d50002a9028201eb001e01d401fc028302ba0901af0012 [Z a1958]
def a1960 := C 0x1a01930001ad10a4eb02d4d80002a9028201eb40001e01d4028302bb0901a70012 []
def a1961 := C 0x2a304a6411c109df202d4940001eb01a94000127101b901d401fb0901950016 [Z a1956,Z a1955,Z a1957]
def a1962 := C 0x370cb85d2610919f02d3b70001eb01a94000121e7101b901ee09018b0016 [Z a1954,Z a1952,Z a1953]
def a1963 := C 0x754140910a79502d5860001fc01ee01d001a9400001b901fb02820901a70014 []
def a1964 := C 0x201cd260210a6e102d5800001fb01b912004001a901d001ee01fc09019a0015 [Z a1963]
def a1965 := C 0x1018b066e10a98e02d5c600028001d001a940001e01b901fc028209019d0014 []
def a1966 := C 0x7002ac460310a6e002d5800001ee01d001a94000127101b901fb0901950016 [Z a1964]
def a1967 := C 0x804c47c0310a6a402d4ee0001b9711e12004001a901d001ee09018a0017 [Z a1966,Z a1965]
def a1968 := C 0x48019a063210aaf502d6800001d001a94008121e7101b901e909018d0018 []
def a1969 := C 0x2930c708bb020fe0d502cafc0001b9711e1208002c407701c90a01860019 [Z a1900,Z a1926,Z a1927,Z a1925,Z a1943]
def a1970 := C 0x3d018b0a1510acc202d6860001fb01eb400012019b01c901ee01fc09019b0014 []
def a1971 := C 0x5001a40001f410aeb802d6970002ba028001c9019b1e0001eb02bb02d60901b0000f []
def a1972 := C 0x307880182280fd9cc02c9fa0001a9774008121e71019b01ae090187001a [Z a1895,Z a1899,Z a1898]
def a1973 := C 0xe03ed112610acb102d6860077402c0008121e71019b01c90a0185001a [Z a1970,Z a1971]
def a1974 := C 0x556dc0c9d290fd9cb02c9fa00019b711e1208002c407701a90a0184001b [Z a1972,Z a1969,Z a1962,Z a1961,Z a1959,Z a1960,Z a1967,Z a1968,Z a1973]
def a1975 := C 0x18006f702b9040fafb602c38c0077402c001e3b717e086d001c [Z a1860,Z a1859]
def a1976 := C 0x610181e6149d050fafb502c38c00713b1e1208002c4077096c001d [Z a1975,Z a1894,Z a1893,Z a1974]
def a1977 := C 0x2c018d04018a10b1ff02d7ae00402c0008121e3b77085b001e []
def a1978 := C 0x60a93028a01880fa5a102c18200402c0008121e28680859001e [Z a1847,Z a1852,Z a1855]
def a1979 := C 0x18901aa9b158f360dfb8502abf3003b281208002c323f0858001f [Z a1846,Z a1845,Z a1844]
def a1980 := C 0x3701a205510df9e202abee00322c0008121e2f3608550020 []
def a1981 := C 0x53019e22040df8c202abcc002c2300081e282d07490022 []
def a1982 := C 0x144290310b6fc02d9c00001ba01a42d0008367101a902c109018b001a []
def a1983 := C 0x273b2f2a10b5da02d8e50001ba01a4322d000308367102a90a0189001a []
def a1984 := C 0x1a2c142610b69602d9940001ba01a4320003367101a902af090189001a []
def a1985 := C 0x1a3018b270510b9e202dabb0001fc2f08032d3201a401c602a909018a0019 []
def a1986 := C 0x201ae382b10bea102dbc10002ca01a93608030001c8029e02c202fd0a01b00015 []
def a1987 := C 0x102c6662410bd9702dbac0002bb01a93608030001a401c8029e02c20a01a40017 [Z a1986]
def a1988 := C 0x166143b10c1b802dcd40002fd02a901c800032f3602af02ca038a0a01c10014 []
def a1989 := C 0x102926d0110c19602dcd00002a901c801a400032f3601fc02af0901930018 [Z a1988]
def a1990 := C 0x5503d601d40110bcec02dafc0001fc01a9360803002d01a401c8029e0a01940019 [Z a1987]
def a1991 := C 0x502f702a30510c19202dcd00001fc362f0803002d01a401c802a90a018e0019 [Z a1989]
def a1992 := C 0x550005510c0c202dcd00001fc01a92f08032d01a401c802a70901900019 []
def a1993 := C 0x208cc04934c10bbc402dae20001c801a42d0003082f3601a901fc0a0189001a [Z a1990,Z a1992,Z a1991]
def a1994 := C 0x101aa6d0110c79202dfbf0002bb360803003201a401c9029e02c20a019e0017 []
def a1995 := C 0x1029301b00110c6f102df9900029e01c901a4322d0003083602bb0a01910018 [Z a1994]
def a1996 := C 0x1860041710c4f702df920001fc362f08033201a401c9029709018a0019 []
def a1997 := C 0x1902e201d02e10c6c402df990001fc360803002d3201a401c9029e0a018e0019 [Z a1995]
def a1998 := C 0x204f501d92410c4ea02df920001c901a4322d0003082f3601fc0a0183001a [Z a1996,Z a1997]
def a1999 := C 0x902de01f50110b5af02d8a80001a971360803002d3201a401ba0a0184001b [Z a1983,Z a1984,Z a1982]
def a2000 := C 0x2d01ad1e0910b88d02da9d0001a971362f08032d01a401c0090180001b []
def a2001 := C 0x4d0289272d10b9ba02dabb0001a9712f08032d3201a401c6090180001b [Z a1985]
def a2002 := C 0x670080e10cab802e1880001a4322d002f367101b40871001c []
def a2003 := C 0x414d808dc0210b5ae02d8a80001a4322d0003082f367101a90a7d001c [Z a1999,Z a2000,Z a2001,Z a1993,Z a1998]
def a2004 := C 0x801ad6c2e10cdeb02e1c60001a93f322d000308367101ba0a7f001c []
def a2005 := C 0x2e0191220210ccda02e1a40001a93f322d002f367101b4097f001c []
def a2006 := C 0x17e060310cf9d02e2b20001a93f322d03082f7101c6097b001c []
def a2007 := C 0x2b66250110d09b02e2b80001a93f2d0003082f367101c80a7f001c []
def a2008 := C 0x21019c410410b3b402d7b20071362f0803002d3f0189096a001d []
def a2009 := C 0xa16d108f40310b5ad02d8a80071362f0803002d3201a4096a001d [Z a2003,Z a2002]
def a2010 := C 0x29058501c10a10cbfe02e19c0071362f0803002d323f01a90a78001d [Z a2005,Z a2004,Z a2006,Z a2007]
def a2011 := C 0x701b40e0110d1ab02e2dd003f2d0003082f3601890859001e []
def a2012 := C 0x1401a1100210d4d202e3d80001c97136002d40018701ba029a0901900019 []
def a2013 := C 0x360040410d68302e3e80001c97108032d40018701ba02a709018c0019 []
def a2014 := C 0x2801bf380610d6f802e4960001fc0187402d03082f01c9028c0901890018 []
def a2015 := C 0x903a801880210d3cd02e38e0001a971360803002d40018701ba0a0184001b [Z a2012,Z a2013]
def a2016 := C 0x1a6068e01d93810d39702e38e00402d0003081e2f36710963001e [Z a2015,Z a2014]
def a2017 := C 0x5c1fc10bdc0610b3b202d7b200362f0803002d323f0854001f [Z a2008,Z a2009,Z a2010,Z a2011]
def a2018 := C 0x63019e072110db8302e4eb0077643b082d327101a40876001b []
def a2019 := C 0x5002c40b5b10d9f002e4e700713f322d083b64770871001c [Z a2018]
def a2020 := C 0x1817e120310debd02e58e000189712d03086877019d01c90901870018 []
def a2021 := C 0x33018c1c0310dd8102e4f200019d776808032d7101a808740019 []
def a2022 := C 0x262060110e1c102e5ee0001b401a468002d71018901a901d00901940017 []
def a2023 := C 0x101b2520210e0f202e5a20001a90189712d00687701a401b40901910018 [Z a2022]
def a2024 := C 0x337c027710dfc502e5a00001a477680803002d7101a809780019 []
def a2025 := C 0x250187180110e3d802e5fa0001b401a868002d3f7101a901d00901900017 []
def a2026 := C 0x1b029e222910e2f402e5f800713f2d000308687701a80973001a [Z a2025]
def a2027 := C 0x2903b0587810dfc402e5a0000189712d000308687701a40977001a [Z a2024,Z a2023]
def a2028 := C 0x18f09a001cb0610dcfe02e4f200713f322d0003086877096d001c [Z a2021,Z a2020,Z a2027,Z a2026]
def a2029 := C 0x803d10b01a010d9ab02e4e7003f322d08283b64075b001e [Z a2019]
def a2030 := C 0x80ed201da01a210d9a902e4e700322d0003081e283b08510020 [Z a2029,Z a2028]
def a2031 := C 0x861023810e8fd02e6d700713f362d0003084601a9096d001c []
def a2032 := C 0x29201ea1d0410e7ff02e6c1002f1e0803002d3607440021 [Z a2031]
def a2033 := C 0xa02baed2be6050df8c102abcc00281e120800232c07460023 [Z a1981,Z a1980,Z a1979,Z a1978,Z a1976,Z a1977]
def a2034 := C 0x69680001d110eaaa02e6de000188462c082d3f7101890874001b []
def a2035 := C 0x181550001d610ed8802e6fc0001a9019d712d094601a801d40801830018 []
def a2036 := C 0x7d01e91e0310ebf802e6de00019d712d08092c4601a8086f001a [Z a2035]
def a2037 := C 0x1401b2133910eee002e7970001a901a4712d08094601a801ae0901890018 []
def a2038 := C 0x297e041410f09202e7aa0001a901a47108092c4601a801b10901890018 []
def a2039 := C 0x103c9710110eedd02e6fc2080800189462c0908002d7101a40972001b [Z a2037,Z a2038]
def a2040 := C 0x102e61e0410ebf702e6de000189462c09082d71019d086e001b [Z a2036]
def a2041 := C 0x1cb08d801c801d410eaa702e6de003f322d0008092c460857001e [Z a2034,Z a2040,Z a2039]
def a2042 := C 0x61ced03ef01960ddbd302a7dd00230309121e24063b0024 [Z a1688,Z a1689,Z a1681,Z a1682,Z a1687]
def a2043 := C 0x436a043210f49802e8a600322c241b282d3f07590020 []
def a2044 := C 0x22028b0401b210f39802e8a6001e1209031b24063a0025 [Z a2043]
def a2045 := C 0x5201920001e410f98b02e8b50001eb01a971492c2d4068028b0901990016 []
def a2046 := C 0x1e801850002ed10f88202e8b50071492c052d40687701c90901850018 []
def a2047 := C 0x6303a01602ee10f88102e8b5007768402d052c497101a90901840019 [Z a2046,Z a2045]
def a2048 := C 0x3ca750004bf10f6b002e8b5003b2c05282d405d0759001c []
def a2049 := C 0x6167135410fbb002e8cb002c2405282d32460755001e []
def a2050 := C 0x5405fb2904c610f6a902e8b500322d2805242c3b0754001f [Z a2048,Z a2047,Z a2049]
def a2051 := C 0x1f07d7361910f5ac02e8aa00240305122328063b0024 [Z a2050]
def a2052 := C 0x1b0399d940cd01980ddbd102a7dd001b00030809121e07390026 [Z a2042,Z a2033,Z a2017,Z a2016,Z a2030,Z a2032,Z a2041,Z a2044]
def a2053 := C 0xc058bfb67dc060bf1bc0281860000030508090d1207320028 [Z a1457,Z a1663,Z a1662,Z a1661,Z a2052,Z a2051]
def a2054 := C 0x10780e90196ea1309fcd901d1f8000d090805040300072e0029 [Z a1445,Z a1226,Z a1225,Z a1224,Z a1228,Z a1444,Z a1443,Z a2053]
def a2055 := C 0x530d604ea0709c4bd01ccd0000b090805040006280029 [Z a1167,Z a1207,Z a1205,Z a1206]
def a2056 := C 0x1e07bb3e0509f59301d1ba000c090805030006280029 [Z a1213,Z a1210,Z a1212]
def a2057 := M 0x308ede201b39a010890bf01b6ac000908050403000627012a [Z a1163,Z a1165,Z a1164,Z a2055,Z a2056,Z a2054] []
def a2058 := M 0x7088c8601b5fb0602180006050403010520012b [Z a2,Z a9,Z a989,Z a992] [P a990,P a991]
def a2059 := M 0x10fee002ea8e020001000403020100051c012d [Z a993,Z a995] [P a2058,P a2057]
end
end Checks

theorem closed_45_47_1_268435456_13_19_31_43_47 :
    MathFleet.W114.Derives 45 47 1 268435456 {13,19,31,43,47} := by
  have h := (P Checks.a2059).proof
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
