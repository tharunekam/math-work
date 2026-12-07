import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

/-- Exact registered cutoffs, indexed by original preorder price row. -/
private def cutCodes : Array ℕ := #[
  0x360002c026e23e860000000000bd3600d80820160100b000000041c258007417a1200000b1ec07ef800000000bd360002c740000042b002158000030001e037685d01080003a000000b58e800b5800083580429b0200000706cf00000400042e5c00000008000dc081000048100040810000081002402f000193600c00006abd7005e01a33000193160bd72d06b0c060001583062cc8000a9480509c1810a9802500000a40091180000008000003810000d87008801b0200021386cd8000000830080001067cf003a1c019386c01b361cd00320019800001972c54a131848890,0x801580efae456f60007c500b7c00c55807c00c5d93036000005056d80005001156000038054045d80505001045001003dd401cd9300005600b5141400000c1b8b14071300b035cb4cc0c80c702451400efb80b601c06c00050400000c10400ec1690000411402c002b0c1a85a53a001801801810270230400048800000de9449a30009440007a56809631809138c05011460031564e20008211408015807de14000174355c6da0196005c32c55800030555054d2000181000046440000400000,0x70da0bd7af408080fdf0080fdf0300041891401d80000003d00044bb00ec00078e98b77605d3172e1b8000d80b500d000002cc00166cd93106c17800618e80001c0075a003800e00029000d48452a57075a000002078281002d61e0a65480161400316015aa2e0c2a95018e804e00001009802532100990090086460002002000810c003800e8000000011031c44080000c08006840810880001067c000020cf04001408000048930a4c3863a00e003600c801614d030a640182e589060054015024c0120000a050244093000009200000910200001000400500001810a00800,0x70070250000000ec00024102e0eda810000003803ac8e8980003ac1029a260039a6940a68984000aa9a00aa9a05028029a0500116702602604004114004116590000002300100000a00004000904100004100088124300324a00004000904100074104001e01f0217a001f79d2405d601705501d0dc01b2c000000a6800000430000c10010005090430002400000000005c15955132400174092496405985405985410090430000000014404800000510000155110005c1595513480440400,0xe71e00000db5037037240032c76075000001d33072c4000006e030bc1bad02caeaa5c8400000032800c00010c00010c0000a260009e624a0002492659230230030030400c10030408808832a16068007c06c068018074404669b78000100600074441804605a00018001d0000ce74404668050001c1415414db00018168045601100000000e0591074560000076001c00141130400141015040000c40530002405c31c15800005040150015444c70005000cb1414c0003487000487440000407,0x85056ab00ac006001160700b0003801c32b00014007a01f801cf54007c01fbe7aa020100000bd78b030000f543c0200000720003b74e5c0100dc0830001b3506d163300000004c0192e00c4004020002f00c17ae5a00280000c58558ac000020002a020402900a13004e011054498000000052500000801200024120418a022c0a2002d1010000024460419f4288280000018a0000083408400106800800004f801200c0000640010000f1a02640180204e8030000173864001006cd1532600180204000025c0802c000962a0000100000140000901225001302048802404890,0x6b01000000030bc10c32ae04000a85f046004b407ed1acac000604001d00074101d00000006a107741180000000a4002105f7a900401f8849e80000229c001f11e00085f0407c08409000ca3a17c11000006988409840000032a59188dd0008801007c08210170140e17c40002810178047807c02c579d00000000b6c169c60114014100000001504328345c04101b6966006da5800000192410d80005c05c32961400000c00c10004d54810ca0000400010405520150144d20434404010c1,0x901000064b80b409c1027027040041000b033810000c1380ac302a0ce029a039e494606600120018000102590758c00000048100048100100006348488804c0521a100400005210038480600101f48678010659475c00001404000100050100104058050100058100000804100858104000100051600000054100100001b699055040019041214001000541001201000401200019588041040016008040000001601017556040015040500500413000001000181000046006000484046051400,
  0x40034cc1001040001000000ec0000f41f00e7ce35035740ec0e80e78040001df607477301e035d330cac8000100100004a0400ca0000300432800c0c000090700ca000c010000312400312700c1000be6000bc0ba602e0ce6c000004300106d28024002c24004901daea910a400001500680050014001500400e79000030409a60e500001d2439008c08800228607de01d01d01c0db1da0180190180530100050000005c10d6003003554413040140050481006211000006200180000400,0xa06c8002cc6f02a180c07bc0b8001c0cbb851c6b4000006c02b02a029005001169005a000009c10218809c000a84102600000150102570095c0400110230248d17004408c08d17090e204062200001700000001c04328e5e100e00a02000005f0ce04000100000304a00a39e00004075a70075a7010004c144001b0510406990ce6005c00002813802800c001504328054001405501401401454339700001504001604058058154340e0000400000140400010430000404d14004914010c0,0xbc0003dc1ceeb40003bc00000360400f5b34a70033beda62000cc0cc106fca2040c70000941000bc1bad003b2baa9a000270258c09661c09648e232181f00001a00000100c00021104c79d71b01a00100004000004100000104001100058101500001104100044100020104130030030100801100000005960605700604804c05500c00100100004101601158100c54000844104c00c008301008440211301011000008000501200001200200006212008440188453000006491011011010000,0x43c000003a3d4011c0003f00000e7b000a41003eb9037db8df6075d33032000c400030402800ca07006f003013000000001b9f4c3000b4000072ab40aac5ec040ac1aaa580aac5ec040ac1aaa5a92a80090000150006c155f0000150006c15400215db0590005810176c098002799b58000004092304102304000094096191c8dc61f00004000002285751f00000081751f24001404078078059d0007016c10160166800016405980190146000145800145805d62555405034d2440440001010,0x2400000000890001ec000f6000830003b00fddb9020003e7af003b72056b56c00280000c0031604280021403a00e5c3706d800b00d42b43801980000168164c570560005855e00800001408016b828000b408b0a056120c68600000009430044000064b98000000132000074c015aa029c00006a4f0702010a74aa0b804c94015009c8904c940941004024325cc00006400002000234484003407c01e027c0803c04f1d0e04b80260091c0044011020480128200112e50c00006ca9a0200c973000000221c0970058a81282008000000800e4c000204808000400810044800,0xe3ae40e37040d85d40000900c240220220348b3bc32c002e02f040000032064bc0000031068c2fb83b400c51960154db19901b1997800000000c0b2ba9a11304000304e1201810007002c00c50574c00011007400000e97691275db01c857540000a030670010400410000410e78530000400000009a50640e32d08900031610011601980000007011000010007ce04001f7111011d30065806c665e00005a18100001d00339d7046c600b1402c56996001171c65805544c0491040140401000,0x14100a2f114000001df0077ceca2c5075e86bb80371b9e00004b6c181000b6c001035134b40029ae9003ac4d2bdecdc0000d40a6b02906bd6f029ae90ebaef100a6b06fb00d85af5003d3302fb40c00000001c810f1ac1c2fb06b801ed02c00016b040029ac1040000003001a812e900ba41000026000a272436c002604001e04001d0400110640000000255925119007c08df0008a10607d178074970000101b0002416c10030000436800190004405006115c0012016554013491403009000,0x328e075040d01733680013073119c8100503104000000000904000000000101701e5c001e5c0023040000000bc006a923023000c2a5ee24000000000101701e5c001e5c0023040000bea9a48c08eb917b8001e0400009e396d81e01e0008e502caeaa278c0a638e581e02aa00aa7029940a019e68e50400220400009018e285724000081f7800207de05629b0050000140430005010cb0450011400037407005dc0db00b00300128569901800054101501601758154151315200b151010000,
  0xf1eb91d0002ba00000ef807a040e727ae028a83ba703400004e003038a010c0de80f6d000c0d43d277c000102600002a0c1003000033caa04b981000c4002a0c1c6e003b810280280f0164007027bc016700502d9ef1e500402702eb40000a8002b00006cae8aa90ce9e7100a271c09858c602296402302200084000080000105b7c000100004b79114075c05b01a1400000ca0400010032805090015490015490015580006406580000175815410140490cb4d0480011141010010040001000,0x11801310001b0016d31180401160004c001b0531160004c00003816d310000e4c10286db6d31160130000e78100648816c00e78100000249809648c18930034d311800001304400041358701b59800064114000101100085a04300300381e64064005115800001904001e00379914000100379900000005f0437995802d114045d5800000c32d914770060701b0190006836450580031410075c00160404c00050000c54930120000155032c10142c11400c51524c11c0000493044012011400,0x2d02ed410ced21cc0034cc40474560000010031720460004f1007004a8010000003002fb81b6cac4a874c15860134405804934400070000cb1555011d24c1007491a401d20005d40401140040008808951140151000238620280030000279a59010ce06301d8551000220185408845011c00215445005440008045010045c01003950035445c01000415445c00006806c001d05a7c000075a6c068079d68074101a71b01a6445070006040470000445c14560001c0015414047493012440010,0xe01001dc4d01013012054d80035d010006c04400c0cc1cf2c4a14545b4d5004021000043bee061000a2e00ec2fa2e8408c00019a30e84404400013800c00c1000b6c0400410c329100a0010d16d2000601018000ac16010180002d960000002304304002a0438e30c12c00436580455c015ba5568000e841000a270000220400230408c09800010007a59230620ce85b00002079d7000007de75c0db68060000b6581571960001810004d55004c001204010000144400000e0000010c1000401,0x2916b063000a454c0a58ac05c0043981a40980003000b43b000c0043b0e62b0035c00010e96005eb8e8000aa904104519f8807c01e4180a000008d20051630271530000033a60403800033a69405c19631c09460130040121010044e47c09060008d215300000e5d800362370519f8810000000066c18408607c000000604001568000705668165c00000039e1dc04101575970605b0000011800005956990010000044c04840006005d21135950040000544814c0111004001052440000400,0x610400000007c100ecde75f1210004c101300e0000400c100a0032813937c0c44c8004400000e06f9400ca3b197010002f00328024002eb6c040ae8aa904002db0102ba2aa40028a4100102baa9000a40029040a270410419a55a45c60225d01804060235c00018800000050000cb0454c00c11418400000005814c00007014c17c001c02039c7c100039c0400190431160010de75c00000000101b6996430ce6131170130005814c04c00050530402c500b0150c5054013152191010180000,0x33504000cc1033000c7304000e0405ce040c400c00435f9cc00f30f3000000e37dad6f50d4594000cc0d0ecd003304000ecc1003384b72043c56000040c4002e02e05f000040bc09b092fb6e00004004092d00002c9eba810248290000280279e69640220000638a181f6837800dd05c0000ce0400006c06c301b0c06833994c460050000005650050000004550100000114000b0402c10450002c10032c00c10172c00c304500104115600b1402c0043141540500041153481000440000050,0x100b41003d0e894004040000b41162033ca10000058810058801400cbb45062052c4002cb620400eeb62c000ecb6202fac3b2d02c8800ed02e88102d00002b04396c0400000c1940ac0000a26ac0ac00660ea023a689c30400009810e50400400009230c18928467e00007c00007000011c16dd0001de05d00700705c6c00000124540400050411c00120120510401515070001501c000100b6995800cb0411400000c00cb6050175800150c11415000010000000504800000014d2051000401,
  0xc600f002f783b800000437c102400078101e0ee4009151c6000a80b4005800001002b44038141202b4400ca3acac00010d010000e06b40406a02901141204418014091114100b911140024000a2702799114100b9511409400096c10000410e54450404400c00010ca90100a0000600000400230408a18000010007008a10007008a18037c078001d70001d71b0400c00010ca04115065a0190060000400000580405c01000150144005000160c144141548400045400e510113000052100450,0x900000add8645c05a400e91712500006a10001c0005970406165ea01600e5410000010d45400c0a683810000260409833815dc1005975c40000009a25810039c00260ce5e50245dc1011c00050005811408d702284780000070001615705c6800050050570050050405991400cb5850415c07cb58500001e05d0d61402d604500b5800c315771b0006405560570036165da0166405560400130d50035160156585806015c000e5415800000435150400000030540004c1000400413000491400,0xb8004bdc0003000d36c81035d32035d32040cc0cecc83b810000402800caa400c10400430310310c10000c10ca2c0000001000c01040c00c010efb802800ca02d0c0001000000040001b00b00b2baa9000040041043041140003000a010ca9e68259008c08220011808408001c100005f00015141b7810002d71510411c10077400010040004000174910506c40004004804810005c170000305704145b0004804c00006995950d85c14405d20000d74800005955034c04d200e491404000,0x1101146b069000040011011ac1040bc3000241009000000b819a50400410405017c05017c3a6d0030030400010c0ac000906b02b000b01ac10ca16a000140705040003003040029043001000a010ca0240010000239409c07c052254052254052200051501498000151f9409c07c089501489502200051501498051f9407c07e40230225408607c979a7400056801401400106c029c6c568001740100058004b00001900000151264328b0032982d70005800154805520c04800144d244a401,0x480b00b8051506c06f02c02e01506c06f02c06f02e06c603ac0b40580001256016000b160400410eb00001604002902aa5802902aa58583016000001013000a135676160e694500000001b9010010002800c00c12802a300a8a12c08000000400160006890560160015810010432800160400160410032837c078001d01c01b0000402800ca0400c00c100004001a48001a48164a0000090400006010400170405c00115c15804002400014494002400014490005524544d2449400400440450,0xd00000241e340340000004b95c1e34040017e010400015c3037276040d40001000041000d010400ca0005c104000068100070001774001b7000139c003303356d000c950325414c0025071031031540c2e06a000bc0030bee96556d96604041768001c0005dd0006dc000013b40028065000a80b2baa90684e79810105c06e000002405b7da0000015c08009558df0209237e20005538416df5c06e07de00074900001968001770001b5da0190190406015c00004800005810010555004d2450,0x44b8003600000300304a003003040dc0039241dc0000e01699dc104329f3800c004000904002f0410ca42003601fd74000033040cf3040032c70bdf4047400000400010000410ca12eb410007800010010008410008410400ca0c0000062040001880001b2204088188104088088302288902c000ae5001a809c0a40a689e69640408e284a4200407c000100a39e11d18000001764101c6c101a6560006170555800185c15560152544c00010110000000414804404000000400010400ca0c0,0x4f010800601f83000dc80000c0037201f22068578000f580060f0000000c003720400300ec00300e818006e4080009c18b000c02206001b9700000002000004edc0a34889080066db35001c000620403100c80340a005b4000da0564c403200d1780062c08068001af0a0058006158b30e00000000018164c4000008400360bc0215e017004e000294eb4000000002902b140052ad529509d3034294200021400040000234880001028d12100000804000f9e3a7019b34180192c000142e580010000000300000400402012a60004285ca170050b000854a0026000122000890,
  0x840001026035041000000000d01cc19c33810270e1000c830668700008410316804404c3c61c00003bc001302e01900166eb6c9c3aab700ac0a9a700380a400c09c30270e9000a110400139d10ce6a60000df0037409000c10030657040000030220c00e42c114004114002204002388384070081f00000054b00300000165e44b69d7006805802c000301204b00001001344304b6810006c169601b68000000001961701345558054b00000000101351101304348b0030110c00cb0000100c0,0x25b035410000e2400ac41ea00001e0457011c06c000115f04015c0040000000408c08c1001a410230437410248de0008e80c17c00010278c08c10230437808de0000c09a59238846e180010001f0540405041dc00004055e0032de0411400000cb05e01d14075c0400005011c06c00110004014546c05000000010c50515010110001410050002c11414004000150030454000c00c06991510000011405405810000032d60165450185d65505070140000110540004400010004c1012450,0x4303439b41101001f7800010c0d333900287f20037910000400330db0336d110001e400400c800de11d1c011274011d0404810110016840004400c101e0000c13800c0000941c40016040c178ef06e01602cae30005e358002cac1b40b00857aea80e7de4440004400296da00ea5144400ea000000160179e39a00250230009018c08a15a00ce7de11d00401168044000e45a10044000e44001c44401101101b1006841000006580005d55810155014c3487000040010441000050003401100,0x7a281b02a89b046a6896702602500018001d01f79d0600060000230248c41c184001e8a00401a101f00179d0200077dd0400000070407de7dc00005f0070070401c100059768100014159a0000011560051566810002c504514104779d00001604771b00000011a0400040411c065a0046400170165c111968011a00400001355705a0406400005411190405c400058054000e4914c06033905565c40005800000404d4597000013540556100000001540500401012453400491003390000,0x28103fecbcde000000241000f41043000043cb10000c10000c1040f4003ed74f40d34f43280278009000f00ec1e81e00eb803ad79078040df6d76d740f3040cc500028000a000043c9e0310318b018000001e1620650007858009e200038178002f00300004302e06aaada40ac0b2baeaa410ca3a78800ca9800c002804329e9c09a29640238408a180001f78104028519c69b74100068001c05a6c8040400440680640010006040000617516040000000043295044501052000013112450,0x134a8c00804ccedc81c40c2d000beeb40000b0000c06c02c84030000880130030000069e2010080116800005c08eba9169e04100801744045a0000032a9a279970250010d29008e245a7810116800170154c05414d245a78069a78104020068001700149169e04132100880001a00001f44165a78804000068000000644100165a78801a7806800060000007530403950414dc05b5c145a0190006171810004841c15c010700014050504050500001600b5541414d218144018040000000004b,0x500000a003280001034034043cf2c4623032f000b2e000b6e007b401c00ecae292a0290000000410000418c10000289c000000c8419a29419008c000084188020c8402000068017c100005e00049474011200058058111200070100000158058005605c01b68055b0400150400010d50156811000006160440005410150033985406155840190560180035444940001010040010d80036040525c00164800151400d32d55455920000404c50000402c00430554940000034cb045480450010,0x9054000880002000010c78d1440088021074004a8084021000000084010e1000a8064101000237e01ba300dd1bf5e0002e460002e02000200201c0102dd1805c01c800629f2c7ae57230000381001c00000700ad70f00215a1db80760002d74003b94601c37001c0006c01a8000041b40000080660c532628d8000e3002f001c08040057005a8d180000000100b0080000402b00a80285200000509d3214a011950000080009118000000000200080440048342690003e0400000000800200f1d386cd19305c0150018b15004c0000800a04241898000000120a040810044807,
  0x946249190059b2020198002cd9000044647000008000040880115d0086000008c043438a0400001102010d0dd420200301006000500001c18014c3f0000003000c5be0201e007af1d857431c01000003600e40360241bb864040320001bb400d9a9068cd93262c002f5c0168100000002204600000002c0000c000a6158006000800201483145802a5214a065000014000001502000000038b15089c0000000a81000000000000260094025468908000052234484ca03e0418102007000000d000000f1d386c01a3204b002e58c0000007172c542140c2001300049062240008,0x5ed180100d32000000cd0c845c00101415c0c860000c10030400430ca000c41001040c40c410c5c001ed00700112d0002ef401010146b2b02e00000002d1801ed1810005c7000056157180b40b405ed0055c60170055c7b2b00000400060111794000004560070002aa689c00119846250005d900501d0c500092389800102100338100081e01e01f78374000175c6c05da00500b1576400180570000050401400004400155830510160d60d10135150c04d401344b4050404121400112c1405,0x120100004804c00001e040781a407800068c1780006000a017800000200469c08060000440402800010009810ca96005e0240060000200074010001011c11a10060200001e018000e8841c10070058230201800008001100401011800000624001504200018210200074000040478000051c679f01e0000006000060400100466000070011011801c01c07400c071c6c06da0400d91466001800040460100000150170544810150170540005950005954805004c04d20c1101180011044400,0x202001020dcbf7c30fbd0000f1d02cc0003c0003b0c000000adc38100100001cd80357039a010001e036e1dc8674780000c01d867401c860001a3700e07340039baf080050b5c01b006ad02860278eb3187c01e00000000e0400740c800000bc20100bc027600003106c17840e0002e009d7010a0002d58053ab5400005020000052041a8002d38500000000004003140c0000200024028c02600951a200880810001201008d1094280f1d3e00f1d1030e1b340000000000000258a802a040190060013004c0962a5c014004c01302580950050013000000022009110220800,0x3df014441f800000328effc07cf0110000e03ef7c044bc0ec695302500000110003a040e441f84c0537193a7600004018003518002f040000c85074bc00330c1cadba5300000040031970000a8002a94002fb811e500002d003b011e5ac0940aa9a000089c00150000140665532010000000405539530000004810010400110470402924800248e20408408410006a001f60001e75c6d60006806585d60434015530151d40144c1000192040406010181004180450040004046004005186000,0xdccda7d41d33cb100002d06c03000000068120002f18168102e18101a32db0001a04068120caeaa409400083289c19a500c00004001a0010000011810148c671a00002450000002205b01b0000040536c04c01000444c010004400e01e1136c11e318002401b0130000040404c48a30000130228404c01402c54c00000c00207c10c07c07df0ca79d14111b19a7000000136d41816800070460006470000040536416000150400002c05cb580055400540545500013000481000411040411010,0x6500004c40011c46530bc000001506b100ac70000c00cb0350430dbd0603300554074751300018000002aca00dc044401c41c2f0008c102b1c000006b02b1007007010220003ae88002a02daac04305c06b40044002aa410289e59a504392301000000100088100001f04304100300004329e15d01000000100014100084100b00304500081f0c10400032c570014001f0c11400de71d18001501b05555c0000c10451806c500114001a0400176990170185c0617585055513000480011406,0x2f040bc0bc10eea5f045191007b401c65400140464c002915a040b00140a400036c11402e90036e9140000ac102b243a40a80043a45003a5aa2756632592300086200030100c0004d520130000804071354800161c01a69854104c5e100022030100c0080067130060007c039f6807c551c05504c00800001201f00a7c00000c128179850654804019c4c001800039874115418154019c4c00000033816c168065800005819504c5c05864d50001800041c15014c0000046000486450200,
  0x2024038e2e3400a005c00ac008000000000004045071200d000c5b8000e1c000001c200e81c082140400a1d780000190f00359006e000000601f80760403e02f5d81000403d00f1db41c004ba002400072e803906cc6b21e01c3700cc0006cd46800001a0100d018e66c823100c178c5cb562b00a8029509c00002980004a7121b008929c4800023028800c28009000000f810848386000001f02002120000020028402042000031c0400e400400e4010f843c60e9c3600d003200a083000401005cb0626544010010b062654a000c4c000084800022040110040000062808b,0x130093b113b04103a000040000039101130078005c2f046d40d401b504c000d48000037d48d80d74cc0000c8076401d0259036b12013001c01c1c001eebc00000005810001010470041ee02c000b4f00d3c112c00401a34f00d00e6983c4b0034f01a8cd01a00039400000074126400900074002baaba2a981a687670009819640ce71a8cf0008400227e181a6000002580000c00436c07407de7437006da10034000204064360f5805801011d70160050000d550b0000d30000c00c0491050,0xe5da4681300000000d4074004069d0406b000071a034000340ccf00ac8d0032b2000c40c717ce3c46806b074404600000000705c68005dbc001d18000000100140500002500394100004098002e068066040980a019800419810ea40500b02d8d016400002c04bac5000a80980981026026041029a410280419839c00030400030410000400260410e51459008c08008a10607c579900600074600000405c6866c06995580005810000085c13160000083155000084c10010064880111c0010,0x379017e400002b8dc100bd8d045005a94181b7500000000b340d00cf10432c0000cb10451c6040c00bc6040b87b41000181200000001297b045001c098b14700000b345b06a00b0012c50102b00010118100048000156a046a48006a001a80000002c59c000098b0017a59008e28600070001017d200418100000004000104001e04004104375c0401880400140150150405c00090432c101b01a01a04068301901824d0035c53c059550601419330020c0124400000403010002001c00d0000,0x1000ac1040aa8000a689e60220220409407008c08c17008c03000004864460532013237200000018000083010114c80009000cd02415018c8e200001f30021f32170c04102000645321f30104000101c00000131e0003002001d820101d31c01b68000804000805504021a00019100001804011800d3c46014060532010400130560160064530064401060530006014910070016580406580170535950400000121814404121910404c01910100010141101814c02004864401100000002c1,0x865820104c00003f66b000001000f2603e79db39b1904001ee401de03c000f78f3ae5900000002a40084102a03b401e81ac0b00e6b600038b6c64102b0000261c002fb414377760261dd000000be2b60028be2b400010c3d6d060a8002fb4102f0280000c1034033c72c71c0a8800410c106da80be88ad00abad7d09eb600b19ac0000001a800e282a040a688a005f9d800006600040096005f0100240e30618808600408000d07de75c0006da0196000005c10165400144d2011000050000,0x6e01e413b000807ef048078f8180560003c7aac03c020448002ec1ac00241af74b9a000025b0106e400370d088000d400000dc0b606d5981685c0001ccd48066c400b520400366143000000000062c281620029100c59005a0002d02016b1000002b060003056bc5ae02b40035801583540c1a90aa00000000003009c00002012800204001000122646013003c511804c8d2830000083000c0250050081060001f007c014487d18000800800089081025101f0000081287c4800000f010200e9c36680180064c012e00b0500005950200a850000080020008000509920644310,0x72f04500bbc506104002f04002fc400330010030300430340f3380cc00c139c00004e0030010c0d030f3003732031c037000ef00372e00000104372d1c0b2b000aa01807a901e040028040000844040044a0012700000068176100001a7410000005e40009800010e40410197186800030400110410e68440258400239010010408c48808600007c178001b15e04001d01d04400071b04001c01c6c40006c400068100000038038164000304e0585c0001592016015015513052000450011450,
  0x100001f0405d910003f0400c00d71801c0000000f7c040f80fbd27c0df01701f8150000004c00050530005fb00300004302f028030a2b029028078032a00c72a00c6f0c0000b6803002c07206803a039bb2a0002cc01032a2b032a28e00037db3000d80d6d034b01ce8c72071a09030bc0bad02cac002aa689e69409009010200000cb0410205000038e286001f15e74001c18101b0060006991180000030571465800010001d501401300000b0000c348b4500450400000002c140100b400,0x3816981001000440400270580000010ca6009c112e00005a02568101b02704096700e00a3a50000010c000102c000b6c04328000102c000a019ac040a26240a2602baa9a09028068a2604395b0259da0250032800262410e504400000071b00000e65c04101b0000ca71b0248c97000238e225c04000e70100038028e65c00a0407c00008417897c08018017c078100178005e24074310071c6da0196135c0003586040540014040194040194040000000000040101013000001113047491010,0xc10000c00330360ef0032c00ee02e032040032003000db5d010c0033c8001d043c400090ef0f00000c0743bc001e743badb00000000051011481005a11040a000419c0001001000a6b140a8ba45068000a41a010291402e91684a76e498058696400002301a1c01c05401000000c138111a0000220400030418441d80006d50404c014015368040000384500b1410002df0007a025f14000100100900079d7036d35800006990005180125d60001001015404c0513012100480440400003281,0x70045c0414c00010100000c002a0ec40145310003b00005104044002f0d044170003a0400d0453011000040e40040003e10000001000dc06afd81040040d40d01040000033cb1c2f243b80a83411b4000005b011000400b0144000e0000010c0240aeaa43a0000904340000e0000010c00c00439e60034006006250400246008e26008607c000004004341e00075b01d41c01b00004024000065a0555d40406000170540195d45010006000155c10015955034d20004410000012c00cb440400,0xd8d05180cc09b20000c00d80000430eec4600007000000005c000b1948102c64000000306e6000ce02362f040b8e6000c0b408c33ac0000c0b6d0ce60149c02c65201800006d0ec4840194800c1b003ac480b01aea1800290470070054a81c001c00065301d64149c9c065a48000001805b6406c098094000904300904302388300092388e0000400410090090408600dd6920190010dd04001f01f0de00304075270039b65a49b6810194c06190406005c05805540d30034844401c0400000,0x430400c002d04304002d040b4000906d04002b040ac00005e6ac1040b40001c2f06d000031c2f040031c2f017bc1b410c0b40000ba806d00002ea01000ba80005e806d02b001ac0041ac102e2402402405c9aed0c0240000b2a240240aea0c0a4a0280280270669655241800000008c08c00220432d615484700014001680058115f00500328b58504101650058151e00004075c0d61402d614100000001b68001b6806406015c95800150431541800130120100010012d10000004000000c0,0xe8ae0170002800c00010ca000a8102a02a040a837a78800000c10000c1040a40000a01aa9000a2b001b6ca80a2baa90430280280ca9c09809402419439048c00058818400018000005c15802d600001f74001e05d5c11405d600000074070005c0414c001c70900071c01a24001c01a01b6806da2406584575800000400c12800c00c10002515010005510410ca0030005510430002510405404d50404d50135414432805000120130515004804c10014c1040053040481443400003040000,0x10151d06c32006cc00000001b2031c00000bc118000012e000003b41381b11003107a46ac0180a80029040000a000000009c12c149016600005c0000407590009407c09017c09232417410005010035000010c10000408a102280301e86001e01f7892dc0dd0037056c001a0104410110000ca0524410000406406406003815d600000e00a50e00a3802802810000010c00c001504304a0030000432835000010002410402402402410c02412490434d200e0030010ca051010003000043281,
  0x55ce8ca50500310060400049a51810309800000009c1bc0027b8102d00302c02c0ca067027128948000000a008409c0000ac10d516a1800000400005410000010c100004354ba6818000b9c11480079a51a40110000230418a100004001804060000000304a0180030030400010006490410ca6c00030400c00207de04300075c0db04000300304a00068100104068300064361701700a0030010ca5d50405802800030402400490ca0000435411460502000000005120130014c3484191400,0x1aab0102ba8002602294000002958058028e5a81040640000169c11209661801810250078808001000448031249460009229460400240001019011c00200405800030407030017017cb44501f5924450641808e20048008010000210448001010040011010000016400000c004171c2960407d600000028139f59200029d0032800007810ca74e00a00004070001870101c0005177006d45c10ce49a45900e0000ca0400006010c00145c10145c328e5911000130400155014c349104040000a,0x29c0377c1c01c7c00e8100000430002141800df9c7c9c0006e7c000000ce87000c003460003700dc03d40001bc40040030278f8076e819c720003800e00b600000033addb0000d4083384462800a0034180040010a000000011320089908660190802011004ec490000c003000017810000481002408012040215cb00805ab1081000402100ad50352a00002c000003800e2700001a63e9522344000210680f1f2c00f1d384c001026ca8c0000d00006400000500110060a110200a0000000862e0488028000002c4ca80260490008040860244014000021324400860244010,0xde9000cc1ec0000001000f7c0410fbeb3dc106b039000000e03073077ba9040016007007d801d406b20100003552b007d40000000d33ba9429ac1201000000001500032c5600150001c05400040122bc00048300b2b0074d9501000b8002fb80b5066b014b2ba80000000000000401a510000c1a560280190130074d70000009810181d802504070000000102785c0104106011c09800580250000000409008c38a10207de0c17507170070000d00406d0699010617595014000413491000400,0xdb01801ed000a9b070180c00d40034cf21e20000002f1180180180c2f5c0bad188040007040000100a800cea8112c1c01400402c1140aeaa40000a270002c00019a6043a270030009810ca0651801a404c00c0083008c01814a284020c0207c030000000c04000101900000000120021901704064100000078101d21c01b00720104c00068100804020104130030020c0400000000080000004940480086400010010000480086005c00160000014805004805415125010004d2000010051010,0x820600000fc1be7ac46005e00000022008002004010201e3b00edd395200000001409000e0001702c08100000030001bb606d5a3364140056231800000402f18000005c300005a21281023160018ac00c00a8400001d4a518040000004001000528100014000c04001001808802003274c200000c94080000000000000002804300001c32400180804400023000080100100004000f0122000031c5cf112084a220000a0100410800200020007cf013a0000a1c7480402000002e700800000c000000d9a3260b80305c0172c14a000004a940c00393004800000000010014890,0xc0036001020dc1037000040000e81040000e78800df60e0d80c200d2003835d000010280400010200410330400200400208809e0600c80000c23801030031060880800000067c0000102f02e067900b6c840b6c82202000002901c06392002700102baa98a80170009e18a60250200008407a382204002088090084101e0638010200210400208808008600000007dc78071d00070100205b6996171402c11404000c50000160010160540000400000000000430030520150d4003013491400,0x880003088e238000da2018a0004602ec3c48a04000611008000022000001800640002b8600001561dab6009c00084041c16605e814e000000701fbe7ad43806a0000a5605a80002808000cd3bc00ec0804ee8000720583800018806205b00680003702c80804ed8035680008066c98b000000005e015a700015800a00585000018100b968358155aa00140030091483509c005002c0263c140250090024008c022400d0a00a14000000419f3c740003800000020008000000000058083000c003066c0000000d0032600810200081005cb150050180064c59200000110000801,
  0x403a03a150e710000170055f9e000331b7d80035201035017d00005ccc000401007c80cb1c005a9bc0b00b80008316b6c00620001704002b140a8504704ca4000000804804c0005c100000b1415c00000436d79400410170050282c55c00400c50059405c00279851570011459400002c06009230c10000010c08a10c081f0d80032db7050000c10c12c500000079d0430d86dc5c70000010db1402c06856450185cc5800002002150140110404d1040411048040448040000012001440401,0xe371f2c73000000db5d31cc0c87c70bec000000a8002a02eaad000501000301a80aac000301a80000014014040000054ac0a80aea00c52a00098c04002600001300a384a4604018000000000e0686446841959800060009c72263250009006400000230c180b05f00089f0210030607c504c78074020c04001870c0400135410135410135410012006064c019504018018068065a00e0441806da0036da1060000d961700000e04458654c31400044804c000453000480000101192450000,0x74040024d810009e4041043d40900900924d230000279f2cc09f2040c410019e4066b8600000004054f00dbd5030bc0ac0003381af000002c903c0dbd53c4b80b6c9161014c600005501504000034114000134f54f000ac002a9805400200000ce009000a00029a272400270219409c38260000c13809419230010090012400228490e07d368c00000800000005b05820000079821d0007006d86990180180000005d20000004d00130014c03d300058000304a355513412000007440047400,0xce6000ca74009d00274030000008c19b10000400007a3c260000007a3c2640040001eaa640001eaa64010009c100002b02e02fbab6000406adb2ba807a6023000601000a687a7000001000a1e9c08e64099400c00400010032830000c10400030410030400010000410c00010000410c000900040101004901090300001d0502400008dd0508a10007500407500000207c179d05c2840050000450000c001b0430000406985c06585c10ca59501400000104305300b0122c0001000040440010,0xd40d1645c014016d40d1645c040001000501000033068514700014040028514701000001c8000058170100005501502b02b554000ac09eb695700500016500040b8082804002cad602f031030be070050001650002e02da0102cada02aa5c0005945c0001000a1e02874104000068002706644059a5004400164409560210248635940228607de75c61b0000400190580190000015d90005810400000400404da5405554d46580005c1000581040001540553501000001000053491011010041,0x4414a8028964a01000441021021a090c00010000410009c10004530414805409c00019d50150130000535410000104414c04539c00110404408c00634410008407818c00260409648e10408a34408c00227018e37914d20275404d50400004110530114e70004410008407818c00260409648d102300089c0637914c00110405010400000010000227a10004000207d050079101400001d0505007104406da6585d64c1000011053540011053541012013014440010453480440051010,0x10000400ca0032800010432930000010c000101c0008257d54017010ca90000a0400000430000404090108d02410c00090400100404006c124001202281f05001202181f05024328138000004000104001c04001d04104001c00000900905c01d74104001e24101e24904004175c0400120590010006006da48001b6926406090ce0000014000010174900104105900c04523802800000c12800c00010c00400010004560410ca0000405400555005400555010d3000040240012011050241,0x8c074002db2b79d04100001974074101d01d01d04065d01d00164074101d75d741000040ad904002aa5e76802774300099904004002564094102575c84002400039a05c0000c00c10008c10227410432a10006c000a68170100080175a0007d904079d70104001b01004040005a0000015130000010002410405d92400185c90170015800562410d505200000904329300904000904349000051348100000100044104340000100000000128100a00000000000004a0030000430030400400c1,
  0x30be6b00c00c2f98102e9902c040002a403b5c0000c1000a809ebaac027aea040a90281140029000000a270669400289c19a54159002802930100c12e300004372200004000104084102001e04101c74000e00a00300004329f79d04001c0170000405547190170140400003800c001b4010ca61a0000400000010c00100404004010ca0100100100d561900001800e0405c029704058054150000a0400100434c0281000040012000010010052040480010052000401010401481011000401,0x78901d01d24074074972601a00040168001005a00040105a00003042fbad000beeb40b10adaa01000299a800299009800010c19000010c000168005aa2602764098000100094104306414090001548044044305490054b48000001a8c10c08c001a06301a01f6da01f6da8c328b0000432c00c088044044102100184146001101104084006105181a29400001a7010ca48001f74a50001a01c01a00078075a70001b6832946585c00180570400010004d60002954944c02d20000c1280011010,0xd04500004001504000b04d16b04000100094d0008810cb3411400653c080d16aa4000100034100034104500002504d040140340000a0b9c02800000430090090ca2c199234502000000aa279920030000010018810ca9c199504100055f0004802c00007007090432d282501200b0600120000189018800189010238a180100000049f0002de0000c128b0090016c02400405dc0177007575dc25b0d20000400010432c05c06890406585d60185d6043495000240000014053243480411010,0x7810c10008e27814d01011c068704002010082010100084d3c100d3c03404cf04084d0000c14c03814c04cf8008000c001e5010e01077c01c000075e5007807435c110170001a0000006c000000b04541b69901100004040f01000000d04540f01000004504f0000450000400005c14800000140006140ca05204d1400005c100000304a01404b0413404d70000432c10010000435c54000173400c050a3411405c02d30405c00ca5c134540f00d14001634500000a59550b4c148f44040f000,0x12f041000040036c34040db4035d80d74051107cc102dc801ad031000bc00300175941402f016fbad00002a1ac000aab000a810010079699c00003453e80479c004098000000012304794000102400400044f0449001003c11018c000406200010184044f10000004d0004dd01e7400030000180600df79d6c000054055c0db0503c40113c000134001300001804339651300e5d60c10033800010156986580435103c00175944000d75943405d65003975805430544c00d2440000401340000,0x24a06c76b0002ec74048006c000001000241043840001009009041000be224188988904102e0d274100a02d0409c38521402d215102c00084000304a4800c00c129dac500002500084000a0400c00010ca840280a409e90409c19ea0690e15684a400002100a8400010009e60410270279835659002c08400c00c128115d4460400000005450000230220e10000e054000101f78300975c4db0000060406806402c00000d60550000c10030030185c35952d4147193000485446000400401000,0xf3b03cec38d413ae40e780008cbdc00c00010c001fd8a174075006d405f40000001011d7d0003360000590048500d0120000cb34590fc8034590048d901000a80003c4b0400090c002b7f00cb9520002e50007c040002e050000bee05ebee02cbc1400041400bae400b6cac994d025a853c70000129290440240408d2904000000a278260659000210400000e30030090e284000904000081c05f6c07c001d04074079d05c6c16996170124d61405850404800154944c1000480480000450450,0xcb11c604000000004402c02c04002a48102a00e0000c00300410efb81b44000b41000b40aac116ac010006aa8458678ca680009c030000830020c06700070074070101c04001e0480007806008800009809648e20e11de21d00059a78104001e04800001f05e8001de0407d765e04c01d01c00000800078120021d70021c0400000016c06406860176400185c001600400d3c00000000000432800005410c00150400415430150015550144c328e4113c401234f00d00e4113c0010010040380,
  0x4003adc0e36039dc1e37d892c0d740000c1003000043073c8518c02dc405c0000580000c090cd84002f58f888040000b88b408000009003c400006300e58f10034f04400002c02a0cd00004002b02a9a90289e60439648800008c00633458803a11205cc7c078000c00831c78000874c00000519931c01b00000019a6480405c00001016015c000000d1403413c03450000152cd1403410160000c15800000402400000504490435543d30004800c00c10000402400112410c00004090c0403,0x7e8af022006881000001181000df400013418000700003d04001604103a03a03cefae4ee04df6006007000141d4122f000006040d06000001033032041000c412410c7048030beeb40b0000806204002b00004074074102a02a0437c0001001040a40a410e50480000251c0001a273c100d9c098f9648810008c80220400210000407c08010407c05000000400410d42c10437c051e0002c07437050146c000059a6400180170560000010005410435000130404c00012530400404910c0010,0x34500006d0000030400216cac4001b04314f000000c010c002f06e2edb0016c04000e04002500001b96b0006c10406e501b00085b9406c00266c10406c06c08c00218c0a816c0021040a410216c08e18c085b0008400289c00289c099b9400009218c084105b0248430218c00208a10210200018007de01d05c6c111a65801831805700000150001500005500031600c00c04030021200018804c0555003003004933140000120002014804814c00120404400080510002010062001801d0188,0xcad74040c40ac0000922001bc100002ccc1bc002db00b25ac1a00ac0000b3306f040c24000b7302d040023b40cadce2a00ac0024881bc1000b01bc002db2b040900c81b6202403206d8a802b000b2b02d02dc40000c24880041bc002d029ba9b69b2baa9aa9a279840260002e60002809640010238a11544df0001810004c10048130001130467c06130053c000134564001c39e4c000000d04501d01c3456d819a0006416170060004560165540130000050524400410053d000d14000028b,0x74000302a04329dd0000101d0370000366c1680aea0000366c1680aea9b500300304ad000200408000018600400338418610410f2000c402800c00c12b10000c1003040001000c01040001043000bedb9a06d6ad68102a0ca003000a8300002c680aea029a2798175901d0000200400019410437400220610220400009009018e28408a181941f01f01e01d2c00ca74001c6da5410150cb4991580005c101600028000304a0000010c00010005540410ca4ce40104049044040100000a000001,0x22000035c620190194d2940d00032074032000001cf2040019b8100064102702602a9a7c6f030b81001c0002686fb8085d02774098002da81029a019a7000b269ab64085d027740980a81029a269c09a685970396400081f00080002201c0008c172200085e0417207c001e04074074170001e0407407417010c501b5c06c06c10000012c100004b00004054000004300004001a0410ca00301960148b0505c000100000000304a4960002802810000435402800130405130144c10d2450000,0x4306fb7100bbc00034d22800ca2c00000300530432ed04d02e0000012abbee06d0000000c00c12abb0b02b0030000430170118006944205c046001a5108006995c005a51082a00004000002975f722000065a009e69648a28d94408a169405080000001f7220000659228a365102285a50142001a01f00078175c6d901a6505ca2c00000405c00000585c10c00005800410114c00140015114c04405545110015114c00544c1400453000500054453011015514440054453001513050480450,0x8300f8314700007e84fbd700403a7c5cfbd0001d8078e4b9f0001dba725cfb806dce2e1ed80250000080080023500000840001a001c00000020c52e020198054040001cb420000001810001916620191662c051c5eb8f000a0002a16042800ab4f2c00015814c000001400501540000100014810200001000141b0204083249c003000008314992803c000800014000008d100488c0a24280f811a1479e000091c3a440800048e00160001300280030000d81062899000000010050015280418000040140000d1402000192c00c172c540192c00c172c54a03262c9012200800,
  0x183c404702f9c094000d14f00d14f047000880684003c416079f018098000096f000040a019419c0066000967040025004a2504000010034f10100f00d0000c002eb410ca00302d04328184f34f00328f044b0000d3c10000000432a934f041000a4d3c18c000004329768000002b06a04329705a00aa44a00a269e60009640000000408e200500d14101884004000304a2e10207d301e75c6c501a60000100104368064d1406002d70032800c001604301550a2c10004d4013000491040010,0x3b00000103a00b04500b00b073035000038043038036039db8000df60f52c1c80000043d33072031c0551732f0000227deb808c020c040004a4621d04059764000000d3c11d90141d8000b6c60c7ab00020c040a8104c00604832202960c0181a878078000c00002718804018132601d94c7e402301e04071f02200020101a20084b80504c7de00021d31c04000020001b05a04c0000000180460190180000165d90016005570005950005010040003404000c04c10d20513c400034040f00d,0xc4d8100400d3c404034f100b80b8138d3c0a009753c498034fd0034002ecc10003800ee3b33c03400c0000000c00cb106f018c70bd32433a18173c0000043ba180f1000000010c000102d000001b09b010c000100002b240a810e73c10000c1029025a40a039e03c05c47e40269009800009530c406405101f44002300b8603450000220564c386004f7d101100048048104401248400001e3407570177000013846c100000001a6584c04c35c14400000005944c04c04c00155130d2111400,0x4410c11c004070700d3c00000c0030d25d800000430340350740c0240033c89001031c2f512580b87b6c2000227ac7c1020000ac05c0840000a968400010256c0a4185e0070070170005970035811c001c040a0104000306799c0250411e19000000638800e166000179f01e74078001b6406c000d14f05805a79d01d0006006810006c06c000405804061b0007041186da64000160000058000034f04400d3c111600455700000d3c11160045400000030544cf0034cf0134843c0011401,0x3cfc0000640d7e040dc0f7cb00e80eac000eec037037e80e77e00041df7036d6cd0fcf2c404c0b88012c0806f040c08bc102e024028a26000acf040000001020b4104082d040801b2b3c0a80063a40a110480004400009809800011c19d10000260401c00000010e534f0403c704005100d3c74520240230408874130001e144000000078081f79d05c3540474405800400000490006c10560000490402400406806406090095802400490172495951d20003d10405124c1040012011400000,0x2b203f0000000000400000000007ce403d020008000000003201a0032e5c00000000102a803c00f000000041800605e3b74e5c006ed80001a00f0f6a0150002a802a0005500020558002ad53454014aa000000000cc000660540000c8981006d431006d8013cbcc8000ad52c000000f0201580523c01e02a800132a9700006402e00b5600540000056a80001a3c00d006d4811e7001c000cd8d1e00d9e380140d000002712000804c01280020122046240010088021407cf0f3a00e003600d190060000026001800340110000017004c0002c54080284c91002440100244010,0xdc0000d871c0d6dd33032c4002d030000b400001c186d03044082d020b40020023000003bdf78f8e002100034f860001b40b4002e8c0ba100000a05c0400000c128000304a70100300004328f06d0196c0681000040b00ad6040a96a56040a160285809d60669406810196120200200001c01c000390d3c11e300700002274334f0478401e000001f7810400410000010000437010030030400c10007410dc0400010cf0470196c06810196000170000160435005c0016015043513490011400,0xd000743453c7005cc7000d00eb3039d33100000038077043db4173d40034173040024000bc0c810e4000001800000c70060025bcb0000c00c1000ba2043b4098088100100088002702802802a041a2702caea880027001a22028966000880a00068a27000040029041a00a279809609000210408410008400228408e10400230000628605074867401917c000000d3c40477800003453c70155447927400000467006c068048014f6c03da0000000196175955405000d3486300000401440010,
  0x1daa006a8041300029a00000046019000681000900ac0004b2b00168000000d3c028f10038f12b02a6991a99c80289c000064004102668002400401600000a0583405ce41599a00011a00554f0050000000232c19563455640000000400010000410ca8c060000a0586c588002201b58154070002180170080006004070001e7c079d7010431000000404804810db58500b58555a6400010001011c00105800000d85cd00004e4151c10070165441c10003c01550000000120005130134912d0,0xb0000000405c88070100034f10186c01200000505c8807010018408001400002cd140037069d8d4c53c02ef0000e82c19c0034d74033cb1c010ef9c570015c040001b80b4112c414000000722040040841000101700700121480ac002004002a2c50600000000c0a682e79a30250408c00241408c571d0220008400040604943007d40006df04150079b01d01c04001c04001c0400411db01c1db0401c001a6582145d600000830100020131500021404020000001304700d3c7480450040,0x2000098a041800026201060018000e00830200000010c03d1308489120c54183041800101fbe0028009000113d120de00000c500062800376000007404000728808100e1101020110044041af000000000000376cd1ab262c000168cd93160018b0122c2af2c1802e00b402d000008050040165800b000aac02a00a42280000000020cf060000a81021801600006851e04b000260000007c685007c0800001000000138000000a64a90180008d10316010a0067c79e0010b003a100000600e1b060009b06647042c000000268c840260000005c2962a5000626480002200010,0x241009011074034000036052d0001b052d01d40034041000c01000cc0cb1c00cc0cb10700490c502f00b04000304a2c1bc5028b800000ea04002db03a800c0b6c0c0aea04b040a000e9a0500050000004000100000128000904024002106024100904924104300004340b0000409809e60250250432c02a40006e301b24b5000002808a18008a18010df7800ca01700000075c6c001d71b6990430185c10d65004d55000014c000a0000c12802404910434000c00010c00c00010c1003000043,0x400000ad5049400000481240240bea02c06f241400000b6fad5049000b6fad5040beb02f02f549009249050040012040b8001daab9dd0410009edb2ba81a81540b8076aac1027b6c06ba81027a959dd480027a810009c0a61a279010550009a50407a40408c08c00008a180081f79d24368b00b7000094010c501c0000406c001005b0ca5c00002800010da00329960001700a58b040000501540515014013491000040001040001000041040001000401041000040010041040400009050000,0x4500302d0ec02b6197a800090118011a02401a1aaa400280000000017400239c08a70006811c01e20407a60000006810018c09400040647800408c089e00011a8c012200400000380e84f0440000410d400380081f5c069e05d00068000568100b15a0400050407006d01070006810010031c05c00050570170010160050000010cb15901560061701601514100000100000b5004804c02800004010ca4d22c1000440001000041000401000250041043000040001040010040009401041009,0x40006ac1a800009400240070000120404800000c00573811120400040411c00011c01c01011c19400120470051e40040011004c00c13804c48c1a000000044801007c029f1120040660001120040040650002932c5052164000a689c098094002590002348100100448010001011200401f5000e20008565438141007c07c448050400404100010110748000110001e40404700000004300004055701d5400017006406da0196170405950cb5050404cb1414801450404470000100031402d0,0x11180000007007070007bdc001000000a41007c07007bc000060174000500004d14f74014000000001f04b5c02540c05032de3406850007c002e0c17cb5c02c0b430160c0b492d778300002c5de1400030032d70035c501fac00ea05e3c05cd14d04fa40a400470000011000010004d7017a040270400269440011000039000c10000c00160405800230625a10c001654381f5de75c4480110000006413410006d948f4800002c00010cb6990002d93456000170000010005950540d3491190,
  0x3943c00010d43c11130044c11d2c804c000d14f0530015800007cd1407c1000000860040000680680c408ef88002f8810000278c0c27be66800009e3027be66890c002104002e06d00002e062bad02600002ca019e602b02402a02502a928029a238800009e39800250640418e22432c08000000090618037cf78011301d1000002970000c100304071901c0006da0590c000101a01a0400410006da01a01a64328e11301801800a0000c128000304a617101580000554153486201011010,0x1c10004410010056403590405c500d017000000020a496007580cb0200408009a025b3450165c06033416400160000e100302884b0272436d70000c12c00e16cd0160009809250247808df80314000304b8800010e20035800e21400dc2d60217007a00007de75601c14f01b64741a0101801d00005cd1590000150006032c15565c00000032d50035406156180d73450002c15405400c00d55805453c05471812140004c11800130404001c04800110400470500001c100000d3c404000d3c1,0xa405c05c134140f00d40f0173500000000432815002510090282510009c90cd40f0000000400410d60010e60032a64000000c12960009645008d00400035800132410e25047400006000000573503c00000002810000400410010410d60cb5c00000c00010ca54028000304a58d0008534410010510c56000207c00010000410157800c00010ca55075c0466c000069900001700000a05634054e5000110404d10134410d06191800006010011c10070180170005953403940110004d34910d0,0x1e401e92e04132d00100c00002120102120104c0400089ac0400402260018e6041008b00022007ac01c01eaa480408801c801eb012010401eb02aa40a007810402001c104c0000000018e70000000011a48c10232260232262009800250001801819001a30008a10007807a206100001f01e01f80001f01e01f00001c40110011e00074f04070d40f00005c40069901b68000e00e0000010c004148a69960000000000300304a00a5c00ca0404800520ce01654101301300051349140f040400,0xd02d3c4de100d3c4df6d40021004000034c00033cb10f005ebdb01fb8085f000901100900b400030400d6000040b010400410ea0030010c0a40a4302ba8d9000010e9a0d0030270009a50d690f02411f0400418e20005c002105f54000006101700000404781f0001c100700014100500505e04700504014700500375c6c004469520054001a1945013000010182000190005975582000582015000165d504100059551348000004030100c00001104c00c04030000804c040010201010200,0x330432de3fd00507c03b040001000cc104003304102dcc0dad000c01000000d4003ad75e78000df5c36cc0b40d80040d74b730431071880320011b101e000b805ae0700c178d1570400010070003593dc10100400035902b000beeb43acd64f12c1c0100ac0000a800272410290290410e8340a000010009410409c902702099f0219a52410400248e285f0408607c10de6477407070000003990006c16990581015d20135c00570000000c00005952544c64800004400400000103c4040100,0xbb0504000000a068c8bc45170bc01410003c0000000000b410010400410c00c002e02d0410eab0d000aeb0eb290140400003a8d00a14040d158005005a4000002816700000004000a0032810030260260ca3800ca3a500078101e0008007d57810150000248e10210620218415408007d57837407046da6400001530510110001400140550cd1413d80110005c10000400010405000160540140005415010405405555034d20004400054410001414400000cd1413c0345010003345000,0x40001000d53240d740ee033b800004f00004c0cb1c03bc02400000532400014c00532438c0bada460009411ac000ac50400ea1c0003aa90410289c00260000000000019400251801a40000110010000001010040003403a33c441800d3c442284001800400080005f78001201d48328171b68045901844000e1180000400c00c10400c00010c10000400010400125c10120120410004814920410c048048301228d3c00010120120433400c001204300059551304048328f100111040041010,
  0x31034000b81001040041043ccd000070001c034050100000c002d0430320320cac40c00c0314040d14002602f04024002e015049000040b8104024002d000b01ad524054054104002ba9502ba952432c00150150e9009000028000a01549000540015040000a015400280550152400280550d09c014014504014001a0000010ca1600000000260400000400010409490252410433800240018c08a10216a07de7400006c071b04001a6456170000000550150160405540004d215101000028b,0x4132800896f000ac802bbc132e00004006a00c0000270409c0000001b4140db2104804100086b20104ca0000030000804c00804ca80026225040001988040a5902902088804100304ca009c020098806504098894100000091902488006104800002302200000184000066388006100600000005a0008000400000ca7c10000432c504001f0000c10000404de0137810ca74b00a0cb7050000436da01764014015801700000001654000100004000104300928b50d0000134800134910d0140,0x48cc0033032031046040181000040181000030044bc016fb80800155201000180000b43b051c802004198102b00000018156a201040980226000a40a000401462260400102000079c600a2c54085002c506604c0250085260001c62001a604c0640000659000002010080060004c500d01300029d04b00028000304a8c00030400c00210430408a10228408a184329d4cd15280039f64001e00000300304129d38071b68e65848400a00a0402802810575950413004085001804d2011106408,0x9c002c0447c00047c6ac07c60001400013453c0a9f18000f029a267809801800000219df1800009df0017c69801e50040011000000e40000400400230430038a11df7a06404807c178078131c00000000004000001b00074069d6c101801d65800000000004005d00000030100100030105a6c06016407000006c000168101800c6996000170400400404405c00130130400510404570002001880515c1011000010056201040214440200000195214041040013440212441000000010040,0xd00064b3571611810008400000003c11121e14000078410000006854805c500b8cd14066300b8cd5cf5c74000001070610120050008800c00c00410da6415d201700d00064b3571470051c03453e140000f0228467888007c019e0400144000001003573cd3c448740600000015104f4800110400000c001d7010c00406c36815c06911101800005800003411563d200058100064000304e6015d611000f1c00000010150015410d11101805001140504c0010004490046000480011044406,0x16c000c00098100831b0252006000000ca2c519894104c90081f01b00831b04054865d0000001220528c000588802205d0065400001221c14a364c7c06c001500600000012205284655820019831f80000831b00864001248660060131f00345878074c00021c04c6c020000048159804c0400006800010005810556006000160401960060140560550480156190166005800074860560121800053d40174044860001400013453c041200f1121965400060400005014d2013480001151010,0x1241c81a0018b44042b9840000002e8000071c0c502e403a8c02281000000100041c4070dcc2300208080e9c80340003f020003c0201e3c02fc18e00f41b9006803e7a0dc8078ecc0016e82b900040386ed800002cda8000d00b300c98b04a9000500000830abd72d007c000580008002015801e34781020158f000d3a20001529129d10000044a8000d3a64a90020008d0010035000440108d400479c007cf170074000100008702040003070d880200000000c09a32042853030b800000b0028580802c040140200a80184c80010309900254a00264090100448000030001,0xc14c00d30400410c370d60f0000510250000030018a44400c00c10010010e24e33400010000010c00d33800c100301e01e0c101e8807834d260402044d60f0008014580000008610ce8120000010dc3583c044d60049101c35800070e0520030010dc34000305c60f01101134048049800000100001f05e0410d27590007013916046da0006410001580056013c04571403570004410002c100b0034c144d1404911402cd0004d11410170004810160000155010cb0034d2440003040400,
  0x3a027e72000e72d80c81000e370f60f5cb2040d27cf2c83c47b4000000002abb002ebc0b80b80a8012b06e000aed000100b04aea00004012900050d4cf04035302800078038100044001a0018800230409e388002600000004064002591a0030230238a10000410e050d4cf10000d4cf0400015130117800d101f0c00ce79200001801801761869d4c001c0520006005d80195c161861b3406800576010160175810166580175834cf1000000154000415133c050d4c000045005200e011400,0xce02e04104366d02c0000010ec01998064000100104380002baa9040a690439970266001402e61410006689c19989401c000060100001f60001f0050011457d89070000011000007c110001f04401f00088139f0408a339f0227c10000c189f04000004e0037c00033800df1007c00217c002005f00085f7df02011f61e00004060000504000b5c000001d6c071601b0c00160da0035000d40590035191580000160d45c10010011400450000030160c10155435004c0401000000481441400,0x10d41400167810005c0031040000043000032040033072035cc10f15c0b6e0c002d040034cc1cae04b0315c00320c0000b00c81af20432c0c57000030bc3000c30b0104302c02b06f2d6000b8300000102d00004002286ca017c0aea0290289d75005000e62e50000cb0000cb7800248c08a181f79d3dc01c0056c10006da00004000464010101501801739404039650050101404051504400000e5010140140405011000003804c00d304e0120000010d20000400010400010114010410c0,0xe04000e05c7c0bc00c0043003bf0040000043bc0b9a000b1f02f02e6ad000040000b00003ae0a80a800009c1000000a680cb14180100000582798000080000d14f0403453e088080000d1400254002c00248d03450004002d03404191400100032d03453e20053c01400000000e12d03453c014f0103450106400034053c040d1404190000d014f8000103450406404002df0000c078001101174370b0400c06cb68d1404190000006010170410d60000400150410145004d24434000010c0,0x37450000262e58e4b009e3003040aea0e300b003a400c00430010c07929800cba0d0002e40270030030660c19419000e376088000082104700400404002000041d04080000039c80102004402000000105080000e74000000100000001e01f0004de0400410010550dd04000e74101c00100101800300004360000305800300005b0c10005410010550c00ce0004d20400006994810c00435c00000580035c0015043016000000041543000040000454013443480443404001041100044000,0x1210000eb3c7a801c0a470401c10070210000000459e11c000b16104000071b5c50011611e80000009c10210009c100000000d14034504f00034500d1410005805800400032c00c00009a59230da3400cb4c00c114f00034500d1413e284001514034504f0000160160000405c02db0032d70032cd01c2db0035d63404d73410130004c06c00030030408007807de74370b0400182c02c00d70000dc0c10036da01961758501500d0002d204d5404c050d0404c00000c12c00032d20000110d0,0x368dbcf34f10038f0033ef110b80b40000110b40400100ac002cac4401000000ac102b044400004000a4100ea41100a40a41001a4002a0691101c0a000000405011280270153a70669440141009000004800418c08808526c404000004004000104000000160000004304000004304000004300081f0d854e50f00000355e3400010000010c004354000100075c6c001675c6c338f01a0156406000010000010430000405c05810d55040004d210744000040100d14f4011c0400001110004,0x35cc0c74c5b033c72c5bc1d02102176f3c002e000b010c17c000061d01881e04002d04000304138000001a06c001b0339f0005c098002798001902889a01962a7808008410008400009e602b04162a01c0c10000697c00170260000288e798000094165b68065875e0200210400009230c001704001c6806585c00180406008980410170198600407c00c178001d00071b6800196170cf58000040f04400034f0404000000150405130cd4000000cd01240f10034f0403500000410d2011390,
  0x7c0a9d01402a040000040f7ce54000dc1f147c07e804001f040e0103b0407807c102a781028000eb99787c0df6a810ce02200304e00004301f0c1d400000010c00c00345c10c1000043000000924cf20240438adc4003002f0ee9c1b40ba744306d003b2b000000043000a0058100002a7c0a9f7407e90e600002804004186701f01f8410260240117620010254648c000000388000102104300000045f8007de01d01d01c5c04570405006da6585d6015014013011040001011000491040400,0x481bc06430124400000405c04805010255544c00228c000152f0240c0512000000040d00d00cc0c81040500c40020041064c1801ebc1000bd70180c0013601000b80552b4e000043003040ace0000010c002cac36aa00ea9ba400280000010270260000409800410000000010170004809017410250000629130008c000151c02202181f0d701401449801e75c0400180da0000da04d6c06806810000c00400000405c00400004006414d20410185c00400000144005945544d2440000400400,0xc805313805000c13800c00c1000c2c4810c00efb8000e000481000b4104002c4810410da02b0e100e8806805220000410c10030613c400058000305858174038134f04002a0dd04036901865674000304060e5800c17400000280279a50dd86301859d00374184f0243400007de0d98807833a18c08800c184f0008000c161f78159d70400034000000060159b01a00e6015810000590000c16015810000d704e5810000403800035400000435005000c00c10130004c1000012000040441400,0x500c001145e0410d864000304eb00381003680d00bf3000065d43380033040d00973043040540000caf0500c0ac00007df04091f7810000217c100003105f06f0c07c0040c00051040c1f0000009137de380540000bd00ce740000001b95b1d02db01740ac04c080002aa5f04301f0010130110250280640009a70269648130117c04c04400200517c04408110218e18008408a181f79d05c6c000100004001a64d00004064000061700e0005805400d404e0000c10033800004c0480051403,0x74040e741700001010000c00bc10d000300305d6810005410ce7018004000c138db8f040b4004d02c02001d7200400400000c00400c10000c1001a80aeba80029a0e9cf00000066001d70075c6400dd70100302694100050300000092389185080001f50340d78000074100e7417000000180406000010006c104305000301401b0c16990000000180000030580000030400010000000560436006000010005410430500000140400405805c10010175960155030000c10124d244340e010000,0x4000d000000000c2f0400c00154810cebc100000302e000040b40b01ac10520c00c004304002a4810ce000040a833a9012a009c304d9a30033404833813c400000134f04034f0013c100000000e0033804830214809439233cd3c10140013400000000400400008817c00c00c00150405603800000c18808607c07ce00004001e0410000005c06c075c6006d50c000101504100000001a6410180196175430035930004c00000150430034140130000000520120c00d100340f1003c0000000,0x103d400d3c034040f00d0100103d410000d3c10000000400010400230407c10239c08a20410c13c100d3c034000099d40f00001770100002565b04f0403c03406c06a404f0408d50015620cd3c00410553400150400160550220168950cf3550213c134f34f34f04034000300004381000000101d04004104001b0187800406c07d879d0d00000407010010410c10000175d96d000001701a0590405400160550006005d60550cf51300010100004400048000134f04034f00d00000305140f,0x54000004074010010100000d3c110000d3c111d54000000404074000404000d00d04f00d00038000004081f3815cf00d00038000e05700001e04000e5cf00d0003800c03815cf11d54074000404011d00004034f0000000007010db6973c10400405cd3c05cd0000400406000160006566000400580d03c101734f0173400010160d03c111500400044110010044000d3c144401100034f05110044001434f05100001304348d3c100d3c038d0010d03c144000e34f05100d3c034040f00d010,
  0x4811c01c01c10070400140000110000404525070005010000110410004410110000009803809419230e204444104001404000444000000e04111104101400000445400010011100400400e8407c445400444010038111100410444104050000402011150000400000305f0405c400070105e11104000400444000401501504005511100401510054075c05500359b69700000004300004060064065804358e5d510054005501600e5551115070114c70044531c1000000000001012400450,0x3400000c100300002baa90620c1a0e02800188e70f040a273c03a73cd3c00dd0664520144e500000000050001f05401f9007d48000140000004811c01c01c10000110470400120470120000214520008403e144084084014f00500000b3453c02cd1400230622dd00314f8514877c01c01d480000052001f50001e0400163453c101d0167000006c05400030556da0035400c00430195412c001805704358d1400160000035412cd1410470144c00070401c10010000120400110100411c0000,0x30100000130020c008301000b4804c00801e20100001705e04c00c00004800001b040000b2b02a02aa4188d85ba001c00019e10e200384f0229c03400e28576e60400169410409010076005c058034f0038d14220225c70076803613d77010005c05c00030200df59e3000196c804c00074000070118061b6800006416000005c000404011758010054401500034f0550000014800520cf05510000d3c10000000d40400030400c00430544ce40f0410030004810d345034f0030004810ce450,0x3a003009281d40d00001000041000028dc001f000022000e630288df000adf023c407c0000880e230288df000adf023c490008f1dc301f797c00db50032b5040d00001073280003040c80c4a5f000a000741000bc0bc08c002eac0aed7c0980000a40a41000b2b9c09aa000a419c09a89000009c102694300001f7a404001f7a40000400000200637c08c08800620210607de05d5c57006c00140000540405940005da04100100000e0403816580410005d60410155044c6006300491010300,0x4300088100060904060901a6090620090c002204084304b00a0008110204432804400184432d07006c00010000400010432817dc0000000010ca6400030400140005030166005980c050a2c101b7dc0000c001e01d28b00a7013400107010000000000c12996c064000300004328001504024001324100050069301a24050069301a2406935436412c00000c00010ca6400030400090000180125090014890c00006090006005d648925500001404928b0000134410c10000430004804912d0,0x2c00000e044a0700400400d3c034080f34f10038d3c03603e010074d000001d800010c1000d4103540e740d203e8cc0a070032cd14f0032c5a000f207133000c0083009c696f000001b8002a001b6c000000040ac10cd3c1020a8034102968fa079c89809640002013000008a30000000410008a100004101e0200408002992dc0000c328b7c10407806dd00b71b04000b04001a00a00300004329a6400012800010000400090410c00006090000180005d65490090000140134910ca040010,0x70680c12005031045c1401250000002fb810cbb4518000000100400078100105e04400078101d04000e003b000018033ab02b78400000e74101e11201e0002c102b15250002a0400407a601e000a689c10e375e9a698101e01d9800239400008240430000400408640ce0038de00080389d0000400008600ce01f78000374401d00304075d14770000001400000000001b04448048068000e05a1001125004946196000035c10031060005945400064c01801125064c04864400000011d0007,0x441001011047040000001000001b490ec445446ac104018100000002a8a100000050f0400000433410030010ca0400ca05412284000540014034000b34540f4400294014048460004400000c54400050281454470000000400c10030670000409430009810010409439058c074000000d3c111189d85c0400008000607c004039e7c001e05018164074670c0000001806c668064000100000000000001801700011158100010001404400401400055411445301200000b1414110110100002c5,
  0x3004388b74d14f00f0220253c104034502402234500d02204f00004000b0032e00400009e62c134000b00004000006d0000400010000410e798000102802aa0104002f02e02e2438800e22e0022964026027b41000040240000b00aeaa490010680e27400000019e62c02e40257400e03e416300088000306180000e00000300305e7c001e75c1db0006990190000015060180005c11011803453c000000358b54d1541114c00004c00000403920121011804460111801d1180400,0x2c02c00044044100042b44101475e4410005003c175c0140040011000032800c002a0432a911400002848000006702700004000104a0400099010099002669405899010005a40405a49010400012409412409412400648e285c0204401007c41141540460077910005070511804401141d104600000005d1dc0400006c06c101900d64100068304d01200e05900d34101204f1070510000000130010000140040414c76004005000405d65524c10144c00002cd01214744040000114f005,0x48008780440015000000bc0bc315204000100000328d00a745000b8000002704026e02b00002daadb2b04000104002a06702a040a689c90d200e9a004488601518878100000048606520100000068100668018000191a0401801817c07c00001454867c08c78860128e21808c78800001010010444800210408041d715f45e00001b0151805407450000432cd00a34500328b00a15c5466da0060070000036581521812000000000413d25d51960150121c0000513152191040000000010000,0x27008040201001b8130100c02804cb40b4002c040001040001040000027008040201001ac104002700804020100002a04c00ca400000009c00000080080670000270285000270002002010080402010001810000266c03453c001f0017c328d14001f0432c53e61151810009400000ca9230620e114100b0000400207c104315e0173405c001d05c00074170315b18120018805a5000004c80006c604800850068000001900000328d1415801190040185d65460062140400004c8000012450,0x30400c000904304a031c49c2f995b86501300b4800018002cac10440041168c60079400160000455811c01c05800011561e4000000004040101016aeb100041041100a80a84a6351b0060001010006679810289e60289e798111618101a1940000260447140406a501a92300500002200004388b05914014064002104300184b6450190032d914001f0207c17807407455863110084c001420050070059421b4c05006800190000006095d65544cc48000000c44000000040c00c040000000,0x242948400f7523550008c0030002300020ea42118009081200752102400ea400e83a908d546826000c2000400e276108c030013b08c09d8120e243b02400c078100301e0018487630800100018c8420024000035848309081200632900038c652908d4000c2018001184000800048420024204812108c0300023000204801805ab948460c24384e121c270905ed54846155240980336c800082300280018540,0x44100900148100148024100148024024144300000101f8010210210408007c099d0277490009809490c084a68028000304a0000c10000400410ca5810003805800000c12970220000248418809090248c09238833800c00010c00010007210410c002001f24102001f2408007c004079d24101c24070970904300024100901b24100901b24001c01c2410006c06db6c90ca68d6400180004c100029700a00300004328158000304a0555000130030000430002510402510090014814410c0010,0x42300000100089f0227d14230400100227c089f4090227c902098092202589004089f2400248808224222418c07c08914a10032800c07800000207d978328e51700001d04e0400030400010004120410c001048101048040001c6014810104804006c148040105204300004065048104065048101001a40101a4006414816504994014994010526500410194810c00180406006016590406010ca5d60150005000c00010c00100004d02520404094804094014810c0009481009480240441401,
  0x61044001129181230bc020002ba81000ac002e0dcac002d02db2baaa06904ca000003019c030098022504c0080000240230007016c000d04070064001700002204329865c01c00029600a0000c128184000100081178104001f45e0407d17807d105e04101178045105e01101f0407c07c178045105101f0407c07c07c178101d01d01d04370135b00068101901760039704000e04000a0402800c00010ca5802800c00010ca0000010c00090402405530144d22410ca040400001450040001,0xecf000f0000004038df0000134067b3c0340000043e9903a64f00004100e6791385c0000ccd3c1001ccfccd037036d74034ccf044057cb1c00000581b00014301014bc022e501000a804008c1000151486a8850000044016d446a8804cb0002b040a88000029a014670410009e60259005c118c00045720c0230004400000e201d02134080004001f04300001e74e00004001c05b6996120400051414570550150000000062013165403005000000044401004c110038445200044640000000a,0x7006de01f01c04101f0230410230000400008410550000408008163008160200060140045001045281c601400400111460621630155f0277c002004c0410008c000098004000102104001f8c000c0400000400000009409060401810480001800011c806000880018100000000a15444120132300002218804c84022031f78000004000031d05c01b00000630101630c04001a5c60181c000450100d0190193d85c859500020c00830020c0000032940480544cc0004800110103c040000e341,0xe3c0e30038f6040c400c0ec3dba59504000036c3c0d4d0000ce0753c40400350002c0003003039e362f7000db5d15040000cf2000140c43c13000045040be40000000400000404c036d3c40479ae0139004c002d04401b00000d5ac6c035b027ac00000010c00e20676c10009c13400030670002410eb02a000a689c13e60557400150540250079000000000230230000430400210438800008400018600c00df7957407006cf6935404c00000196185c305655401348c440000400000000040,0x14a8d02a5c00db00d3f21c1031200000c2f6c1bad01cb0001c0000110406406410190cfade2000010cfac100001e020040a81a400000288dc0000000270006c035b04f80101b00004d04f05c00702200a8609807007000201c08259008c08800e181f00058605e01c00004000035800004d61d00d35d6c05c05cd04570604000061b3c06c05c000338150d6cf00d6005c00006810190436173c45800000002c050b5400005010012d30000000010000430002410d20000c1003040440010,0xbb8016bb8040dc0d805805811c1014014d40400d000000000cacc0281c80c525c003002842f416aae016b6a00700004002c041ac3a810005800003503c00c004164a34f0002980575001c000000134f000a0d0406000e90190c00006c101b01b0590e90006c398d040a0f0000400000e70006e678000301b0090e70039806c06a194190102196404086302286000169f79d40001c6c06990cd3c00036015d40400160000000000c00432814d235000d3d55000010000004d20400000c14d2450,0x27000ec103a039e010e0bf7000d36a00d8100036c3c1000834020000043d743c0003003033072c66bc1c00bc0028040001003a41040bad06c027aea000a41a680000e79a60209648c05802110400000080080080550008800405c10170400010000000030038607dd00374121601e01e70079c04100000000100149401d5d221100001d0520405c14912127001d10000005c05d40406485806c068f5d90400122000184884410175804880000522000004d22110004d55004c1000000491010,0xebee40ac002b02b010580ac0ae5007007ac8f40e81e4003c0004161c01c0ec7afa23902a034040e00de3ac1040000ac0d36a00ac002b005ac00c1156005ac016b035040075125000ae8034cc0000ac0c8f0032800c0b00001c70b0302c2af00002eb6c04329166b01806a200029a009cc00099802601998160064066500090101b34f8c16410190006c06c10007800000620408607de0c305b75c64105800004100064034f0580010406406da6416005805d60000c00435525110130c1491400,
  0x80fdf3078005b156b02a000c42853e01e8700002bc0200000008c00000bc1a316cdebc00edd390a0400b70cd800000008002000256a000010001bb66abda005e0d98064bc18500c428736840003604300000112c1a9100f087c00044b06a440000001cac0b044900221a0018e56b000000bc1805e017835c352201e108ad008828056b000002ac02a460150000a4028068c5a20a90f804414001069c0004c052854844000008d105226d080003500f087c8810000f003c74e1b2868000000041420004143260008005cb012a04a0c00000801000400260401210008882000000,0x1dd01a003b3b409684cfa0d443a00740c817510cf0033400110433c4047007007c700001407151414c078102e0000000202dc00b515bc00e02c00e004502e78002d00001f00004000006b02302c063aea8a90e006802000301d01d0678032d515e0007000010d51457800030260250248e28602c00e00007d415e01d0432c50403453c071254500d01b65c01b5000000c00da6406000000010010170405c10d62d51404805000d23454c03453c0480001001043340443140003003003000010,0x43140dc0285d76033007cf5d000000070400048411f3000132021040c800000206cd68f04403284035a3c484035a3c402061b6800c00240710309415c339a3c48400195400005805833817016da3c400e65570d3c00160d955c000900bc0ac1b80b6502cac0a9da4354172088058355c0009283400000009c15240000669500400009018d60ce00339c68400d3c00606c03626808848400200180160c001f01e75448305c6da0195580000c13800c05d60ce5410144010c00110004c1491403,0x6906fa0000eb2ba41c2f000000000043000b8102e0ca0030010ca3ad3683f100d3c034080f00007080028d02000ea31100029c00b4004302a02a0c1a6fa00b2bb4000a00002e04328e0032800433abb400c09809832800260409830c1a403acac0aa9a0f0009c10cd0030260260ca3c49640009230220001418400058402d76600170007c100078074101d7106c104000100104100040101001004101a51001a51001a4010d90180170000000500430010d65400000004d25010004d2400450,0x3c00030330d6e77e04800ba20008401618003453df00d140e0d14f038030016541dc02c0003d80035040001cc0d01cc10d60000720320cb0000310432f0345800005800001000c2f12e8c002db04061886acc00030020c0080260000000432aaa608e404c0269080000000e81e304c9c09a59000230000008000000000470070618008a31800208800210218007c07807c078010000035801700301d71b01d71b0ca0596013da1006805d93583c05c05950000c00005014d14000124500c328e,0xc00010c0000001040030501043000043000023001025033000054041000dc0054037001064536000000001d14014014040000001d70d00000894cc0000ad4032501000ad4000c01000c00bb1c2788002ec00a2f02e9d4940001b5404002d52c0c00c0ad4503a80a40a410140000009e4529014014a405005008940289d49435039800005250140c05145259145230008948600000000037de7000dd4000dc6da0005d90000185c058011600000055404050340f04040d0000000c1393491050,0xb80043a687449a5d800001c00000cb045047000d411ef0040340003b4100041d04ba6000003773040c98c66c000000240460009a5000bc0be602e004b8002d0000006010c060376d3c07400030180eaae804d000aa9a0100e0000c100060102c6010ceac00ce62ba1d3c00eaa689c498002696400b00b8c00010000624450208400000004207c07400de74000100100100051900070059c5194c001c0590006c159464001a6536005136006030170415950415134800030110d00000010c0001,0x1609c00002c0001b5958d0000432d700a040b05025000000a810c064000002b6432e5000001000a81043a4115100000b5a81419c00059c00002e658d5850251471920240214634c605f00d3c44414530404c000000f0441d14c000e88f1110530001c00011411e10003453c10050170006410190190435cf1c080400180744648019f01e54000778040050034065c60d04000300065d04339c0c16000006d901a0ce0006410d85cf00d3c004358038f5041c01d54c05044c6480006000440400,
  0x6c104001d04101d6c368002f962bad0036970220436840007175c40000410da5c40000c1000040000040b010016c10430030006c10c06c0ae56c06c30400c001b043040a806c1a9b6dba8300095b7171175e9a005c01570272c09c51c01408810c06c00269250248e26970055c00c085b1406c381f4c00160070070003573c06993570190006dd0d93573de00d5c064d5c101900039a0000410da64d00075b0c160d0570000dc0006c10da00360f0190036410185c4593541014013480011400,0x826000000b40b2ba81a680679923a53553c065600000394d0256551240401e31808c08c08c00070401e302200014000001605a34500058d1410555c034554f0050000007c158d1400cb0008037c00de0000000618120437c00d954100001905668001a0405806c04830560000120c10032c00de2c078001d04300371b68d5400000c16563400d615504034554f0161403405802cd1406400593455400002c02d95800563406456070005c0595044000580581540000513000040000480491010,0x4000d3c100d3c034054f0409cd01500038154054f000b32aeb0e703102b040000030bc0b6e02aac0a4002db23aab0c002b040aab02a0690cf7c07c000e7df107a002c028b9c000102302384098100100046584092302284045014604800681e01a01701459f1005576867800000170005dd70000058f6c40143563c45d80405c66806400000001d70070075c160060000000035601400038d58f10050d58f0155003435561075c100000050d5804d55004c04803800ce480000441403000000,0x170170ca3c474000000b3457601a204000080600076100001f74070011c00000300006f0432a43c102434000e51348102c02eb6cae43c000004329349e11d02a84070015c005000a680439e50175c32800010000410260260439640000438dd8220407610201807dd8408007dd00700014f4010000005800c00185c35942d234504f00b3453d70cb7800c50501dd01d0000000447004040104040005804400005c10d10030005c10c001704001b01a6816585c34563920400c00d5513480450,0x4bb0501d0012c5000043e00dc3076d62000d011470059f30010c5032c7301dcb18868400001639c000002f0000c1bdd069a000cb03004502802f769000040026040bad0eca000c501d8800000430010c328100029d0030010c0aea2a9a060001639c00000269640cb1400e301d88684001d01d8410400080401a02010400064887c100015505e00039d71504028000100069b5c10430000180406806810006585c30035951142010410400000000004000401804c6041480011000401000003,0x304000103d03d0432a73809c00ca0000400410c0001001040e7803ce00035ef3eadc6a039e00e00d00037075036075d33cb1a810e7395c002a71000c100a000bc102da80a810e7b802802802800ca0000400410290290410c044302c02dae902caaba4006aa43a1c80604000000d1630567000009ce0660658c09640403a312018018100d14f1c012200012204100018184002001970059900000001f7800410dd68115970001b6805456402d85c55800035400005130430004910d0003003,0xb6704d1400002c00ca2de9c00ca2de00ab1e04000b9c028d1660000282c000002b7010caa1e9c000b0283454940279a654000004000104302a001a80a40a410d01231800001000000000e89e63c19441da6c890100801b0230000001016a36e22010400010012000006c602100068000d00081f0de3da74015a6c06801c000334001c0433cf11a6c00053c03453c70046996010080005d100001634115500004b34500004314f5004c501234504f44004000110000e0100002814000000c1280,0x689c38c099395c7400240012010406dc0001c890019b00672332200000000000102002005d00081d84030000c00030101c30021c30100064101900800878104020c8007800130480410083002004c130020132000800051f05a04001405a00000749a04048049a01a04130030030101c30020049f04048048130174001904001e04021c30021c31d00870001b05a7010000066c16880410190000000400480400080086000001805000005c00163405515445130400120054503c0140000,
  0x43000251043ac00c00010c0001011030bd45d10410c00010c0440000a412510000210005215e9014a97a510c00090402610252410008c102304902186946b0000010c0011043011001440b80001b6c02c440b290c0b1102c440a910eb01101104002a8c10014408698510c00288e70039c000144398000006200004084002074094096481c8800010010208dc8808c001d0000000010010400400547570218808400207407c079d7036da6400180040110120135c0000581554053491010,0x34240cf20009f3c970d157102f7000002c00010005800038e20000140400305038912ef70000346b06f00b000503040b940c050144002db1dac10004400c14c00000e3000a8100094106a50345b0000030434d102100082102701e640a67000a2751b0000c10000c10000240430000010149800019419140e30000540438800140510408910210000207dd01e7540dc0000c345b54044004000051a0430000146806586170435162d50144451c04004d20000000c10034500000400000c1040,0x40c41000b59055480a99541481012c41033000481cc0040c8002ac80a9fc8002f06a02a4b103002fb9fb6ab03acf000001000a9fa68029a129e60441c09401410000000130000030030400002410090407954808d95520194150430002404800202404090009230237834c00010010e20210030034c079202059201640301f79d7000000010010c06802400005922400164090c00004800006d64805816800015805920164010000590185d65952535000004c0480012240012000491010,0x3800004d80edb92ac002906eac0001b4000e00060100000006c02c613b0902c016b180d19c0a400ea0000095010c060150e8eb0408e702900088000000904300001f9414e6aa900002894105e0e700000388001855801d6002404e696446300088100001404388000060070101b7806de6936de01b79a04064178101801e60002101f4d58007d379d0c00090000180000165410400014d601655870001800001604005301660059c01b0175816806580005d65543800140c04d1480011003400,0x2800000c024902ba830400010000410f50002b00000c10000430cad41000d800030750000740000740730e2000000281003000043280c80c80c43c15a00580040280000043280000040b8006e04300024102fb80bee06d26d240b0102ba80aea0430e92e80000010c32859e602584000102300014000068134500002468d3db8c034500d04f00500d0405623c10470210008010040161010405807c179d69b10069b0007166040040403596c06990183400005c00013965405000d00c04d2450,0x2c02fb13b4000002e02ea80b80b812404d326d02c02c0404c002cac0b2ba807aa0e0aa9a0096700000005200b0010004400000012980000c00090d80400004010010430034564999c09800000000c12985a69400160400032800436000030400439240ca5808cb0400160032818800110008600000000410010ca00004024000174904001f79d04101d24071b0da6400010000000ca6000140170ca5800005405014d20000004400010030000430400c00c1040040400001250009009043,0x981000000040001396a00016040000043000040b80b810c0a80a8302a28002d04102d0e2b0d940000581b2500006b000380001009023aa924100002386004100902a240a8002386004002aa4359802800a00000004300304a0030270002419c32809c09c392694100000a90001f0408c08c10e201e00024178024000069b05f24101f2407c071b64901f65924100001b86005f0006e180181f02081f78001b74104001c6c101a64360f00111700014059551348100040044028000304a400009,0xc00ef0edb930000c00c00ed0000400410ec4c130002b0000219400400018403504c0a113530400000570015e92920000c1000a97a4102a5e902a5e90430000690ca40f0288279232008c000706498000086500190c0230060200008801403413c186000000100001544000004001f79d04100024000074901f79d04000100101b01b74371350000000a0400000c12800000430002410170170432800010090006d72410000570000406996175c10d60000010c328e54150400d413012450000,
  0x30000001e0432800c080a75c6c804055320104cb9a0003015c00085810062010413002160001803533c460002d028a8000a0030000432a8a80a000010002410400090402400017890410c000004300004001e0410c0b00ac0ac0ade2aa00a00024101e240780a5e2410c000101e0410e82d50009c51912010266c00001e602500d3c00090e302310700791800000d3c08c46c005800d4cf11818100388002181f78175c6d631a00020c00064160804c5c04485800155131d2448040003003400,0x6a05f3a69040350101d01680000002fdf3d0001d3568f5e00720003a00000b802e9ab90001d0070edd3570d5c8000e1b806cd5a3364c40802e0000460013af000cc845cb561200540082a046001074014005008c0020e813a30000005009c02200142a18e1d00000000a006800000001000008100a802b02a808002a95035234280500138d029928000900844600022021c0210800020081ca062a480083a7c014003c3941000a1f02000143a00e010078e9d18000000058e010058000361cb810064c160200b000000d0728580880064c01005ca162a00a1300448120044800,0x40001491000040000040db1037536040d54074000001033c80531bf0000014bc000150051c7eeb40b002409000000189642409000008c04006a001402b700a80a5445994100001c6d70410008c06900006e805166404002504002601a01a02202269094102302301701f5c18c04000406e201b4e202705b45f9808c00639408c19000230000406e20216e07c100001700069005700000145a5de00000050170074000159d71b6996005c05c04010115c00100404910000165510144d2491400,0x809041000eaf7810c0bc04ee24001de4005d0780004d6013e00d40026041dc0036d75d010c0020040cc30090010000135b2b832400000317807890f00000230490210c001e8c10400208c1000b800010010500006c1bc06d1016ba30000130005005d4b536d10160004c1580a6b02902c969ac0a6b02402a9a4a400409c0a279a59176a32408a184302000000075f78000004044050105d04048001c05205b4000000016800010005130006406585d34964400154c1000513053491401000040,0x15730009810008cd94f0005c0019040001024bc0bc1024bc0bc001b0729016838cd0000c064001a0590c000005a00004092f000af07ef05a024bc0031af07ef0007c1000b9c02caea90001f04001c02db2baa46992983c034039760f100017116000019040640024419040000069000881903a151889c00260400233653c00000010246838cd0000190400007c168088085f00075e6e07c001c05e01d71b6990d83c03405d83c40005c45950005000000435000c00134914010c1000040,0x1801e3000345c4f02a03702b0cb02b0f3ab4000d833400c0d74171040140a800000f3003a800cd14002b0cb02c06b14fc80c40c041c0005000ac32c0000b8002fbadb2b1400ea3c71a0200563015004a40000a240270000433400010ce0000409a52439185631a05008908110068a000000000e8440470468800008530131900041c00032c51c68080004c67de74050c7000080001c16c104c01021150001a01864060101701659658904d0400c001604328f05520151349044c000190200180,0x30400c10030030412b85d0e860391d0039038d402c10010004f70f6d451c60001270625c0000c40d00cf0040c31001cb103006fbad180b271c0aeaa681270009874239410168e40230000101815408974060174005c01220000c00c129a0006410006410433400010000400010432800002410007dd01e75c6c10400000218000218007dd01e75c6c90da61740000000000a04b04d60000a6800190433581571815801950100050004400135014432c00124400120130134910010510c53d0,0x804132f0008800060480410087c002e2e48cd0451c03ae9231140003ae923114041000006010000b4092304d40f5002a4b00001000ac104390102a000981000a68980a260409e60279a60432c00c00010ca8c694120040000092304d40f50688c04032100021e04c04080022004c0165c804130100000021f0407807800001965c100659700700718000075c6c10da1590056170400140465c120000119704000658000011348d3c038f54150040f4d200a2d100a1410000033901000c00c1,
  0x140050370761d304001c000200508040508040000d400460540041c65010000f4cc65012000065012130144c000601d50010718804000068000600600600002f0000320000430400009410cac700002af0000402810000000400c10032800ca0ee02d02c040ac0ac102b940ae5040a80029a00a69a278260cb0250250c100a00a0032809018c08c10000220408818600df79a00068075c00000000001b01704619a0060060056400000580000030580055d6055014213041312011000401300,0xd245018e217a02202c00000b6ac0000140630005018cbe00b00a140da014028039af4523e19740005177d80001000cc1d40cc0500d14cc300050102b514073caec40746c21000008000bc120022101d000b9d18000506d000001880b0050002a000ae850002a029a140142410262c09e62da34001a0005010259238991e17c020070804001d18170148000600080080115e18019f01e7467006c000000068001a1596000000430000550430000175800000575950544c7481000440441408041,0xcb124470014002305450364f02d01e8db1800000010ca785c2f000141680640663000003b410000140520135010009954800404d224100b00b44d01002d000481b1914700064064040000b44100048306d00048306d04002c0c0b032e40100120c09ae51102d000001512b00000000ac000006a069a279a59231c000188014588700000100304084301f01205f0c07c00008127c378574000018069c6c600601a0196000120160150175120000134d60135954d44804d224100b00b44d010000,0xe46000004076e01e401800370000053f6078004db7004d81000035101000001b003c038d3c100002d034030340c003b0033380000043000001541000bc0c81540bc0c81001c95240540c72001672540c72001672540c890ca000040240241000c40c490f0012bd2040b80b95b6c000ac02aa0400000ca040012012540a40a270000267259000210238408a100081f6c000000079b54e74001560001501701904001a01b01c6da6575580175405d5043580540000014051413480000450,0x2fbad00002fbad54544670100018049101219c04801c2014c000001100db050002813413c00000c10030002410c10250000550400008a40550008a404002baa90289e65650239230408950c00010e129119c0000203453c07d10000000cd1402c53c07870480406c000014671b0000c00c10000c104a0002410002410400010010410dd04010004110718000300004375c0001014866d300011118169900444600e60d3c41d10055c600001654350d3c41c10054484c0000000446012446400,0xc40033072c520314890f04c104000604878000020000718800621e00018100002fb8034f00d00e6cfb414e002102c01b040b000eba8ba4000b00ba000c13400120676c51c02c002604b94521e0400000060408471801211810241c08a30004810e21417c002118118102019f78000018000134f11300074000004048104374b0000400120410d919c04801c04000004d3c001b01a01a0403800ce6991014d8057000000508008040201015201000016013181554000013000481340011401000,0x18100012c1810005c4004d73040188000000180d00cc0004b011b20310000ef031000c03bccb8102d000004b00b06ac104c00caa90000210400220002240408810080282010282019010089409e622506404000000084000000004004884000084022388000084100000004000100071818101711c60604100081f1810060405c000e5c47c604000000010411e75c6da04064000460100011804014f00d3c15c00014800160005544890004d4480512040480000051413000441413480011050,0x4001f04101f00080120104000878104c8c06c031600020130104020c5956c000001304001304130094004000021400002404820006642502420104130000804c8c058154000000000068100001a04100001f04100068104c0000407c10010007c000000801f0407c01887c10400200480000060400221c084181f04021e0005c60007445dc20104130031b00001a04c0002000000016585c104c54058020804c0550000400130000002002120140404c0181201041000000452008441000400,
  0x130bc0b80b400008c1044b2b1990009aa00198380602aa466416cca1201100022104c0400210190480410007080006400270409269a49a69230d97086c00259230d90613008400066412000000220002c589e1800011d984101c6c064000604078605900618664801e66101970018019900078700400080001f11e7466cc4800192001c000d0565410407001d96c001a6400050183400000010d734534f59531300044051200004004050000144101348000c00c04030100c051000300000010,0x650050000000016cbd0d140d0000a3410002410006c1043bf300d1400010296c0a5b043cb13410300416ef3ee00000000101b01b05b6c10c4b655c100794600598036604fb2c000aea041a689e69570251970413000089010172000000404800002d90457920407800006406e37c081b0228606df0c145e0000ce6997806400c00c00c001b05b04075b0dc04001b0436994400000436111071810004800c718000349704101600054010000e0445130400004811c010000e044011000391010,0x64102e01db800000068c121db8100849d0008c01071a32001a300705d04c68100c65a0001a32013000009000049060240070041e402c000b4094136c00002a02ba800290689e69459068d26816c084001901500000c0403016626a101c31968001d7013000084802008080527407400060062001801807de1dd05c6816c001568101501504065500030001420131954168054065504065500c0005080405080000406175860413150403000130404c05084c104c000212040200000011047400,0x98100002903202902f000001000c700410010410cdbc02800c002e0432ad04fb009402a48c08985c0600a80a403ea8c00000000eb0650478c1a0002906a029a008c09cd3e604094092302262181b00054004004000000044101155b01b5405405410405800110560110003104814415405807800130104c149e5807804120007c13000087c000620104c49e05500000001d0127160156c059b00041204020c4120003da00064460804c00010719720c4815950000140004c149101049101000c,0x30000094100020104001218804101f200d076060346067c104c033012032480031000c70bde0080004ad04c018b92180600000040043612b5e6ac00000102902a000ac1aa9a00a01029a010009a701e0000403019800005c10007c120100894019500090088b8c08856062010000000c10008410ca8054860060400060067c100804c78000674800760000404071b3c748104c6805c04804810190003c034f1d85c048c0160160400000550005004520404c005200748100001101034f,0xc400001003403410000030000430300410ca000b81000041000bc10ee02d02d043b000000432a9ac0a40a4fa815c600000705b0075c06c001502700d3c080d0293e71076c000b7400e61675e802801b5d718002711b0409d700000398b0450000019400247540000038e204b5154c05c64c011b1a10400000001c16c00000000010dc80134504701501c3800c00010c07de05e04371d10070f1db0075d304021200001a1930130413000005c16532004cc0194c06170005950150141d3491010,0x4300002eb40b0102ba83a400e81589d532694000100000804c9018c000086200000c04000804c86001f00000100854100854100001e00064101904064120100800000101c40005004664104001905d0000114001c004440601141019974101900068165600000604000700039b1011dc0071014400006c17002db14145a5810406480192010192015400000404501804000ca1501815c80406560190004466401803841c60401d1005158180111197595000000014013400490040004441400,0x22c300b00006b2c33ffaa00003b040ec003df00ec8b2801e02c300e80001039000e00004dc61b6000000040074000cb5d00cf2c70bc8b8412d0051acae8900001000040040a8000002901ea007a801e9c099e9640007c07807810230007406c021b04c0618de7c00220210006c081b04100130179f01e00030020c05d7000086c00000576880410005c164000101540601000044500b0456060060570101800070040011000030010d64554c60005014d14000003921011d1150005003003001,
  0x30bc161632e52d000b1402c00c01230002a8815880000564800d601e48c01600002a8ab04602a007a810000470006450191411c102361b004600100a409291180040290291007400110031186c0000a4110001c040027700729100a009409910039819419230001010000409d90190440269646631e258000004011801a02184370071700081f0406576de0186c014071a1415c00000012dd7051576c01570196850195d80004571d60164955004c000848131300c0120000402800010d1406,0xa0027ce9a0264b952644706000030119a838a1170800b80c0000000000022017800000870a08680015860001f850201f007a0c08b00ec03c76e8280640c28072158810001c3700000040000200000073600019006ad1a0066c818100c423000bc0845c016ac56a862936a000000052004e00c26020008000000000065280000001d02652003a64e0000000803a0401e00051813c8860000180a23a64e1b0000000400000c420501d0200600100079f087cf0c3a70d8000600190000d00000c3861058c81305c0001800b0000540140240a0426000120a040120a008000644590,0x60c5be01141c47d0c0420004000820203f7c15ebc4cec00000a16ba020172d000128000e4088020400800e04016800006000000000d80830201b0000700b60001b806ed818a6ac4006629408c5e01a0060c400700cc01c00c8081061d88060212ab00bc0005c004000c046015ab15aa0000026000128c0200000529040118a000c0020601000138110004251800088023000802313004a0042502004004820081000122344010804210086000000100040870080f8000789813400e802670080360000134040002e000193000b80004c0162000a000054a1026000120200890,0x120011400002c0e4b000040e01dc3d805410d1753cb5000d01000041000034040d00010d01000411040010041010cc4cc01320040011001320004010404c00003b14c000e7407530000ce75304001c043441040000c11003c01003bc00c10150c15550c002ea6d380000b0002baa9a000c00dd0000010100000009c09c10010010c00000400260655439230000408a186070101f01f01a54179110001d01c00100059505c01b6990c11400000400406150005d65410140d04c048044101000b,0x40000f0181e700e03b400010c0700e01020d5e0cb00007b700ebb03a0d82c0b40028700001a39000000e37cb1040035040db5032000d33072001072801c43b66900030030043745000bc0001003b8b06c02db1dac002404096416a000641000000a43000701a582e5040900000a0102801fa0170100368b0279a516400000b05d0400230cb74000002284181f79c05d0400032c00c00007016c3699040605005457000000000141416001455014000000053011480040441000000045400,0x141d740001410000000c18b202202217400500500bc40cf1c808b11400000e204bc40c45031031140bb0bc0b8006eb6c02ba000000010c00010140005aa05402a02a067029aaa0295032c18e80008400010c10009c09c10c09c09c10005010140015010009960409810650e19228c00220400008418808400000400400010438400010c000171e0c10000c00c180000100100004100000059f7805d60406140c000101404004101d01600040170001b680559617016000055500013052011403,0x5017b403300002b4d458002b040000b40b40c2d000cb106d000040040bee02fbb0000beeb6cad480001f326a400260001e6a400141dfa8c0000010001a0041200a4001f000001780a1d0009c15067c001498804020c02602518830000001405e7406415800045005000003a404400405402371a0001570540008a15d61a001f00630000001e65d01905600011470000e04111b6805190170180575c15c11161805000150010140004800004c115201200004014004504044500b0004010c5040,0x4813019e202802e04000c00c06e000212000188041328000300301b804802120001801c8481300229480000b04181aa9040006200180adc02d00002c16b720480181004706aa91801c848ca276260000409400120080400230000240445070231c648c8a100000c64048c00021230041e00000101c81c00b1457c678800001400e01d11c6c10001c119a04c6580000005c048c00048c0404c004001654120130001304020104c0124c00080005012124c0008481008011041040000400040000,
  0x5e04b800000000080003f080000000dc741030000000280b70301fbe7a0018a6e05abc00f003b000003a0211cb800d431702017084c017005e193005c0000400001b71cd82076a9808118d002e4c0002f00012a40000023008c0224281700000053162041b3000c03264c582f10017010000080020002d00b15aa0e9800000a51284e980004a90000008c02300890a0347ca000000e801030e810000d0000600060c6041a180000602786003c04e932400900187491c00000010000c010000d9802044000064d000064c172c00a940048a010000000264801100000012000008,0x1e22f86184005f0c300000000100061000024000010603f12f80bd700428000f1dba72d800600dc0386ed8081180000868680801001a8802d00340000000021803300000110211931000181b5e002800201705002c00b00b408316b000002000010200000565000056012aa4a014a8029d3140094a1c061488624000000084080420001f408408042012234484023448409e0a440003c00020007cd813c00d9b3c74280386c083221841a020041a00480000028c8b30149861004000004c0000804986000088120008840044000025c0802c00b15284421026480100044210,0x4020c00804c05dcf200c00000041e04000130001e040780001401040740010041010780200200210c4100020140040000054607001500000304a60404604002e004000396b95bc0156b801407cb000840b0088096902d963a2b8408ac840ac00298c1a81000000a23a80069880a009e69640238a181f14558704878100831d00840018054620104130001004021340020000001c00b00a6c000004301a28b6581402800c00010ca5c1595194213041010006210040188400012004448401006,0x88f0000920004802022c46e04000010408002040800001e807109bbd0115c0000040810109b8000022008f18000000228101140817f121800001c426e05cb800000810109b80750400000040400205fbe7af1d8000dc037000003a700003974dc03970000010205b8000d9ab45001980020192900c800060000800000000620003102241b006a40810e9402f00a008000001ac56a5728000168058055aa52a13804c9522300010a044009a140040002400f9e3a000000670d9a32600871004b9618540110000a1300000001804894260080022000002404611200000c020000c,0x81804662022b0011024302021040204000020000006000417c041c000fdf0000f5e0002edd0372b5c066e31b006ad00316600001000009c34c8e8038699000688f1c34740b100c17800e700010e680800000001380002a021cd000000080008950100040800688081009402a00a00875c0000000055004a1c0003c792810001400008d0ad3678028007cf003c0002c00ac0a6560d02a007801e020149e00a000350013804c0cf2548012004600180020d101426c0203e04000027839d0000e003604d0000000803200c1702040002c0448000580000054a0026480000044810,0x450000349338c74c000001e000000003040001025000ac19410ca0030000010032830000250400ca025000c00c89940041043280ae502b02c02db01ae502c02db01030031b40bf006c030031b40bf0040beeb6cac339e56a440a470007a80249c00000000010265c19640000438c44c160000011d19b64000e8a11011c68000137460004401402df15119b11318001e11300115364044660000474600001c0c139019b1800000010da1596004c0001016017581551180513180005480446010,0x800000000f9eb74a01fa67c99ba472d80000000083640000100a8039020400000900007c05f016e040007a01e2476e803748e4180708c0b76c0002a00a408364d5a330000000020000106c958000000000201500020418000040000204000000179b62017aa000002f00917805cc00005e017ae00000005a0402d4801200020109b580d5805401481060458500000254801200000141d38000270098ea302012a1480001d4600e00008809d4200e803a04020007cf1d386cd060000c06000020700642073000000004c0800000013025c5800058a81065000026488110000590,0x270005010010140019c09008d4040041014ad404198000100002202388101802cad97a3000000059a4005978152600000085891498002700050100050100060102b8e7000a2a800a686980180185260149c08940400400015005269c08800628a28940000406a25006a60000009010018800240408c102169862488002102562488086402302000058168080100188001a84102060001f79850975c01b00000100001501901955a0195580405c00165544c40120004502c0000000001000043,
  0x28100300304a0c000300304a88000100004000104304001004001004100004100002f241043000001400001033031cc9400043000c81001c4007127002f400bd00500ca12e00000700702d1c0b000400000008c0029011a8100000044138044eac08910000400010400006010260016100eaa400000010eaa400030400007689e60256104400006240500e300088100000000054000085706005f7817410150154dd01a7004d76d56996000000010005d50410000165544d3491000000040400,0x38df7036d74240cc0cf2c708c486e000107b8102e180be11800041ee04000000001f0070401c184000001005d06db04846007ac00010001c00010040409840470261007661df0000d2981000040141000a8004502a14000b9ea040a40a011409671c02c59a10078401c09640000408e20410c48600007c004078101074b7050406c00400406800000400140196000175800015540005d60005544d20030010000410010004400c00410100000400010400c00c12800ca003001001280001003,0x200000340004c966c01b95241c88f1a2c4010c300001d8800e002870108000010409503001a40e0000000060000055f018001ebf2af99800000000025403d3a94000780403c76e9c3472000010001c376cd409500000252ad19b262018005a016af00b932d000402c00ac02900a940000a40a84e013254818000460008000040000054e1524000133a7848000040000054e1524000133a780002a00011420002240740a1008099212000830000f9e007cf010004e80027418000540162a2400000540010070018385401b0000d19305cb002654014004c00026009920000890,0x8f18200011a2c40c0038600021840c00381000110100000010a1c0040e8a100640001b02020802800080025019b0050015020c5850e000400001f340200a0000040007ec00a800000bf660003e02000015e0003d78e9d80740000072e00376cd563300c1a0050cc48464003800a000002c00010020000062ac0005405828000002f00b802d58ac00054a5400209d32548180004600080028802108803003e10300000001e000000500000801614e800014e060000080366401a32005000600014020c0000200a000000a8130500831400a000000b960254a0000009002648890,0x43c0350000c00c5efa0041c02f91410001c0001005d4103501f038dc5175d87005d47035000000043011d030337c0073cf2c400300400400c0bc00229eebc30400004410c1000bc100001db80440440067b810c00c00110ed000040b0101101104000102b000a930410274400284c10130670274406c00134dea69a270006407c098096392389304054001301f4c08408800628607de4430005404410110c001b74100001c6d144000001a6556175800010000400150144404d20110ce040400,0xe41e80001e410f814118002e02e0400010001f60051c104000001c1010033941011c00370ce5041c0100010100100a47d8004002700000001e001040cf5ac0d40d2b040cf2ac1c40af0bc1b80000003147040000b4000102a10102a101000000040b1e020ac1a8402a000a411070400280010000002e700094102504b0009a50000005dd0e500004392300088304b50002104000081f79204101d0005817400414810dc0000006c06990185d65540000400d10034414c00c0483051050,0x4039d840000000c100007ffc10ca3be10003dd21f00000001000ec104317a040100e760000009810ca0400c0037e010c0dca2c0c8bdb504001dd00020774020001141000cc1000c810030005b00430000710405b00cabc400002e0009c000004100102ab41b280009c000004100102ab41b00ac002aa58a009e64e08460041869404241808c08a102019f00000018018101e0010010010000001c01c000404010100001a74400411c1db0000006800400196170165540530401c0491007400,0xa6e0007c6000040ad41a20060060035de1a9a00006006a689c0a00a4018000010195f04094000495f000a80380b433aa78102c02b0459418a80007c601402a0005c5506880180a84186a689c002400018100000002652500000400452505f00010705f8800041df8a488001f18000000b8c71a20400060210001d40400070400038040441d47c00002c57811c001e7841c000000001d01c01c6da0196171541810000010000460160000150000540004c00044c01000004810c00114010ce101,
  0x1f69041f822c00420880000a474017c07c068102940180002f6801ef40000900102d24006e043240b6cac7040a8100702a7e0200680a508a802084001f0230278df80005f8080278e09800008220000009401900417c001a19005f8800009064009060006800046a41907c18008007c08da1900000040636801238c641f82201f82100042000000005f00600078010169104068601a18100000100001910075c69b6800000191184800000170434d40000000c159504b5004d2440005046400,0x9104148c10105080130520264140410125012000070079120241d48c10134905080004809505010400105012010080102015400009100108c10160005810005160400130130525010000510008800210530404c105264000000081e4804c14910007c100079165401250000101d0d349100061150801349401349805401305201844045404058044045620069349401a4d20540130520074407115015800114c06120540006da01a01a0075160134990126406010560540175950105004d2450,0x2300600001a0000c10000409809810ca0000409409410240240433935010140030451920060041868c15a27401805064801061965400075060201070131408601921800011500560005060040131601925817de00070005700021d5c100101704074100000000100101521720001c0010005800005815405125952002006d60000000015004c149b0160075125804960405885405805125810000036991d25804960556170005125480410165405805014815480165405000131c1480440290,0x779b7a00e78dd63800cedb519bd0104001a00600011805005b20011819069b000000bc1440bc006fbd1100933000040000c8304b0000000f1b30905740001bdd02e1db8001900000400002c1000000040981a6d04bac0000066b240000400032eb000000a40040aa6a680cb9c09a591b04c8c000888130071b86001c6c800641c6c041c00060601d0000007c101e01e0432c574641c6c00001d819005a01a0181800070000190531181800000175805410cb1470000140434c04810c5446401,0xca0030fa0030000430000400150410c0001000840aa1e4104300002ae00dc0000c01d80040c36dc002c04002e02dbacb36ab5050040d55035541000d31040032c40d00033030d31000c2f000b80cc102caea000c4102b000c32c40c2f000b80b4102caea043000a502a89c60642010009809460642009000000078c00010003815dc10102201705c02200004004302181771f00300304001e04375c1076c601b1806806006806416170005800c10004c10154c3000011513000400012450000,0x708040cc65630331950000319d00000032800432d31460637001958c00009c01670400010e81c0032000c451c0c2f02e0010010000030000430009810c002604328002d983b0b02b00006aa6819c0065630271c00000012439809659057a318001e8dc04c6a18806210196a100030001604c64021730001f20100002004675f0001df04c60001c21704070800674018015475c04074018015e75c01d70104c69b01968000000804c6580005d60402160001950125004c548044500b150000280,0xf76f000000f600003bcb2eb9e00dc0000043d80d74c73cb10f0beeb40000b008a606a000ac18aaa00029000841022066a0100000100002700830104098000096432332204000000184001d5e004000c05d80101d78030001f0407c061021f04131e00030000645840804c7400006001915180502010184080060001c000005c11219100601b1066100406001801c001a0000c00cb68564619800600064661004c5c03000080402000130524500560413005885400144005001800d3052051050,0x75081589c000369e100810400002020008000000020003502040000005480006c02d00840003a00ea138a00000084080000403300cc0807e756a9009930078f8026340002902013010068001340000066000007a05cb73a98037008003c400400076e40813c01bba6c7000072018b86ed93b50000d810000000688d08000840800004000000000066cd9010274031600002f400572d58015aa36000210004e00369c0005204000509cd004c012a102000243c8c02238000210080f9e3a04e003604d093200c0000040002e040832c54000280c99200440010000010,
  0x4004002e01704004100004000104100004103300024002a049009cc0c80c80500a80ab2040000031c2b04902a0c0bc3b8000900002a540040b40b2ba80a8006b809000ac1aa10e90280000019e801e00092602706604000100094000001a0c18c002104390002378002201a00004968024024025a0d801902100004000054004101f01181f24044901105f7800190407407400c00010d901c6c16c16980196006580005c10000410104160c00150150105010114004404d3490040450011401,0x900000004100000000003504002804904024024000024000100002602b02502a02aa00cc0028249b3402b0000280330322410010c0240240240a8903124003006fb890c100900900900902da6c240ac1a80a43000a270269640007400000407400120030410008c00dd0000030527400e10120037400008c00400d20000c14a202174081d7400000d781d7c001e7400000000007000140405115c001300044101404101b04301a5006806546170000090000160155090d3480000011010,0x2e000423800000060608006f8000800cbbf0000093000df010000001002400112f41800004001020c000000008002c800000f1d010000000768409d000003a02014360001cb470e14016ccc0006ed93005001a814cd19a3122590000c581f240002e00057812600000060018000b00835c016033eb4c00580002a580002a00ad500000000000a53a800000274c94f034800a800000083260000040740203a0c000008c022428049d3e00f1e3a70800306c01a020001b000019a3200c003000b810000003000419622480152800081064c9100000011200000000000000024009,0xa80040ac00147d3a400334af033a407c1040013040a4106c000a8054056f0144c0000b43800c8103103026f00000904902e06d528b2b02a015015a405130000e0a4100054004000004051f4c001400001d7014434014c00404140010230d30100220e80550000544c05000d00530007906d30009c00c06005c34009800010000650248e286054051f4c000305e51354000101000075c0d20406c06000002406812560176580090096000890005c95950000015000104c0480000011043001450,0x8c8400000000ca88061802c040488c0234000000498f223008f180808c022968000044030e11406e80001204041010201501004bf4e01d00000008072040007ce4a8042000a102e403d72f00154e013800601d83740000012000000000b01725448346001a770ddb00000400000c40006801ab4660582f5cc800062000b05eb9680580168046b002356a802900a008000000274c0400102952004600000005c00000880000254a01000000002000012a00d9b42710000000015007ca803c54e813654a9c0000a9b34000163254c1700540162a50193240001102000110000010,0x2f06b03302faf104000102fac001ccabc7000002fac0bebb80ac0b40000b2b000880000040880962000a8102504002a0620290000436e7aa602202302902301b9e60280009800039e68808c08c08c19408009000e202302000372200001c85f02100005e0c17db80000100001e04305f00005e04000045d71b0030410000010030002410c00006890000100522430000190000000130500184d05c90004160150130500400120000404014804120100130144d0480000051010000040,0x2800a231600042020178000f200900000308300180120000000f403d48fc4800001f007405f2f7a0003a02000004a04001740003c76e94b90090a00000403700e1bb600d5a0066c98b05eb800002000835ab0029000009b5600ba9320550000040000004001000401d5250080000002600a13a64a901a344004990024c803c240003684c01340401b30684813200f090060d0902000010060d810060d003000b812c60a9e3200480300001c30240180000e012c00e894000480000401f3054f003a60e090200d9a320c018020c018005cb15284c90c000000000440800004800,0x27e81b80ee7e89e788808d401b8c1dc08c0003b01003b0002f040d81035d33cb1ab00c16d40400ec74026f0ec040bc3024001bad0ec00901c029ae970002aa49000a019c10e70269640e38800000405005010000010000c100000000101304004004301301304004004000904000060100002180124061f0184c078061654374074024304000100001261c24058305b0170000010c00090430006996094d70400d60c100001505300059504304b0140000c15000404c3010053003000012450,
  0x3214003e062003a000c50000c18800c50000c0cc3062000040040040f4003bf41017cc0f3b03bcc301503a5d5e72e000320400c0b330e2015dc3040b00740019000d97575b00575774cf214000b02a040000003c4100000102c000c2ca40be90ee02d02c02c040b0008102b555729a800c0a40015a430290e89c002600094180000306505f06401e0007817c00238000e00620038607de04000300950300001d01570900065b0175c06996014900006015d60555130030000120514010c0000,0xd0100000e04038000304e000e43040001e40037e433b84400033810030c0dce4640033a4950024024075d36035d00240000a00cc1cb1240030240bc0000b41b80b6db80b6cac1000a6aa00a5da279839404400648d20008800038810000e100004000104081f7c104000104078104300001d01c6da4990000005400000010146001400400415005d20000001400410001401410000c104000b5815055000054950150150400050400030415000010530050000c14450401534801404050112d0,0x556021003040800d43009000d40034c9b8da033c9f0316e039900e640003c0100105b0cebe20194a2019040016000b810000010ee000040023b6a8010400402600090008c98008eda807c0b2402891f7e7a8002b91faa0000a5b801009000000a0191f9da0247db6a00c0000a269a768002668338000300091b0c39550d90000200c02400246e32407db8156410000000035566400d98805800e10000090600c001e80001f6de00000205d7016da399617000000580001540511050053480450,0x80010600100fdf3d780000064ec03200c800002e9c8170dd7ae00d848060000005e0402f02000b56624009020003466b5803000180100c9680628803002b448060bd72d5800001540000056a8480540cfa950000010000086005c0050c0020634000000001280060538000013034e001800601325367c280488c02206490800000217008030008180000000d810000003026c59f000019e000001d0200e803a701810a00d923400c80000400030040112014b172c000010000001080000000009000040a1202008122a00a000200010244c01200000010044800000000e,0xd03cc00000010c0c83c7000000000046f04300106fbad000001003b00ac0001509040043000000a938892410296806d1056a150000276809994410009540544dd0430090400245950430090090c07630000010c070000088125c0c00010c00c001304384000100080904080924170000104300300004301675570059d54001f78045e59d7030000006400006da0400594585d50430400090402402410150150430000014c10165540165540430030004c10c0043040009009480000011000401,0xce09883041ab5a01180062c003300402b00d41806c0134180540002845fbe00001835605e807804000760000322001bb5600003020003a020cc00060000106001810001cb5020c028000100000e0037500c00002d9a9a3000034020003300000b0660003200c40b05eb81ad008142c060402b2a01180005c01f2c04000500151b52a54004e992a44601180000418b0059100125800902004800001081407c49e00000000274e170224b0000480810600d9a00481950000003320c08b00000133000001005cb00020419106540000000a00000c0930000901020c8900000180,0x1503ff40540fbdefced2003000043000030e80c39540549000001055e122e496c024dc003690100b000040bad0005ad000035016000034033bf2031580c6e24302e540040c00c2fbad9251402eb0002e902c0008c00e3ac0a800038e9000a010000129c10262e39402e50450009010008cb5000038cb0006550556d404090002300025f0400005400198410008810407615a07c100054054058005654078101e01d71b0175805c064001a0596175952435004c04804800090400110410d0003,0xe37db5d01cf1cb10f0180001bc600001eb41001b80b0001dac1b00b407800005417adb007807400007c07c00df9c05c37d576b000a800010010000410290000000010175d20438c0003000a010e70004800269640570e354b0150140405000030540000c15000010122410430002410090000222414894890120408128408128400204810c37c05d748b78000054004b74000004000304001744b5400030030005c124001c6da5990006170c058354b0150140400d40400c04404804d2443010,
  0x400000090f3003480000040aae0c0022a920000c002e0430008eeb83ccb440032c400000000400c00010e7030040c03bc09c00c1000040bae0410ef0000c1003bc0bae04002306e0c0ae39d200002d000000040b010c000056850102ba28503014aa7003003028000a688c0a140e74800230010000000630010410007629940630009400248c088088000102200000078086005d01775904001d0407c078174101c6da5d90175c10180170405c15955110120004c3491000000401040000,0xc024003a001ea7e43e2646b0000010f50410000000d4077d40015af60032d046b010440a56400a510032f5029440d00000cc0001c81871c2fbee24b009b000402400005c05ed240883b03ac00c306b0404000000000d454b9910100000000c1a5454100000000002a043027a55000a400010c00280675260000c10010030006490430006410c10002410246656490c02400009005e388900085b81f01e74901b01c6da0400590c06172572435910154110140030400d30450124400002d0,0x2f000a41030a40c70a41ac0a6bbe02439ee027b80000b41ac0ac006b04004106b02db40b01000b2b001aea4c40001408c00000c0029a0b9d21548660000190400400404940100030008250430200248034400240600e30034211180001540055018404d486200000100b4855050004815018400000de0207c340001100081f0437857460060001017060047060130004010102d24c56c060001a0125016446000000005d60554930002c15455004c04800004012c10000110400d1000043050,0xd970400000c00f6d74773040c83c58c2f00000606e000481181000106b80001000000101b4000002c001ae95d2044a80001000801440380000a410ce81212800004506700101801300b8002c02c00172c000300901a0269430030006819230e28536000000434c10005d802014100004001f04001e0410000410006004d805201348001b3800c001d6410dc75c0db5c03960400104d80006d348000001a64339700e5c00596000d7416540001512013040392040011040400000043400009000,0xf7cec0077d8000103ad80e78dc0dc1d896800010f5d00000c40000140041cc01408c0c811408f100098000004b0190000c0043b0b019000001028c0364000300006f0c0ba8b0bb65000666940b000c1003ac500000b9800cba032c19410150000019ea040029027040a270410e695416402302264500586001f01c01c04001d0407400006c078111d04000404010000138404170700065551b04001904b0000000c00c00c04836906406005c158b0405540000010110404d10404910d0040,0x40f010c0021041022ec3003e8088be40c725e9035003073000038e370c1c800360c1003c69000003d4068b000943c74000073032000ac10f100300090303000001a8c0c1f0efa4002e881b4000066b01ab00ac9aa90000400400010400010400242410240000400006687c90000199d97e50019c099f96404000001f0408c064065f88085f04080081f24000168078075c6da6436000170000035974c00400d60000c10002410d40000c10005410d44c0003003000040001000041012440010,0x10030030d22c11409010408130278130274c5cb100500048500304500048b040001030bc1bc3980000643452b80b400010010c000100102bb00ac10d198100500002a581a40600a160c19809d29a50240205002c000168b06250100b0002c18808c000000169200368b8804804400c100302101b5830d16800c00430412e00004800110030400c00c00162410000567c10c024075e00061d7006c06d60d16800c00190c12c04800030000185c34400160432d55130004800400d10100c1000,0x297980c8000507201ec80645019034645000033043000041af3140045c80000000c41af0000bed06bb8002d04002c04106b0d79aa0000001c0a408290479c00048011e1007a009c00050470400260040007011260180000ce9648dc02360400112284000004480600000070101f00000500105c04000101c01c05e60001100000064004101960500501901d64114015c0197005136406d44c00cb6402c06816454401400011406002d44d00144c00171405130400030165544c0485440405000,
  0x690a13c010da4284f048300f0d9a00f0d8068020b4786818000fc00080e1fb402000b40005a01060003c000000000e80be7a05a006801a3c00d4038000003b00e98366a000396ad003500e000000dd8366a0173568cc000000193160bd72d58acf8600013010e783000e800000000e010070f80001008054000010000181000c0030200080520d28e50040840001381020138438980250000024460110342780200070f80081021c0e7801c0000281380029d3800003000c0800058d9a020c01636000192c000192c00b1a0064080305cb000054a14264400028509910048890,0x46a44104000106d24050000004046a44104000106d011000051012000b1e44079401202b000001718963a920408d24692680002400000000130520124490000000004c14804910000009804009d098100098102602506304001d9008c08e24d22400000004de05201244048041e01981048041e48004084000002001901981c6c08008006996177d344048041e01979201079200100000001d64171b0010016996175934495400010140000400000400410014804915000000134d2013491010,0xc4103a5b9040037d80dc0038df64c0df6037000e37d93800000d4001ec00001000d01034056cc001d000780c40cb1930bc32c00010010000094410000410000410cab804ed6404d3b404d3b5106c000040000022043000043000000aea026000029a279a47530400009648e20214c30138004e00c07c105301f0414c001601679d0c04ca71b00040024064024144040024064024100000004051300001a6014c1000041640013000018501001017596554000055513489440400240400000040,0x4a0000090407c07c101f000c40026000c20a6f0000309a9bc90ee2c028001f01f0ca00002c04300002d7c002d7ec01f01f0ca2e50250000010c194028100004300002b05f0430007c10c00017c1000aa9000a019e67c301f01f0e504002404090000069902368171f90100002365f0010226400170610217c08990005c184085f24002164100002065f0c00002400000000010017c00407de74901b0000406996017006c000101a6580400010000015c10160000140520154405014d2400450,0xa41000a270690295000290400289c1a40a604e8a940290009c1a400008014c1067000a019d424a9a500004000b9000230400000ca48102300000004004004a4002800000c00c10000430030400c12800010000410000410000410000090400090006170400170406015010147805008000018808607c07d37830180180c051d0d200000304a0030150006175002550ca0000400176d650104000005400900005400001801c6172405db01a6006585c15950140004c04c90d2440400003003,0xa8000000a00aaed000000043281b002800010c1aeaa410000000c1018000000011400a096030000000100282400000100280000400269130510110004c14502400144400130159944670130000260645c00259110130009a40570009644500110110406404d94406510005c07c00150006a30557e25c054054070000000168068170074102004076181a6967de00000168068100005d01d6db69c01b69941800144a0030000090430000404000120004c10005570165415000404d2450043000,0x7016c10c50000ca06e00a14000100328000103a9c306e0030030400c10006e904300001bd4001b000e73e000370769b1d40c40c430f2029031d000746c00016c00016c0cdbc80c416c32806c0c2d8af000881003280029043b80b4001cb4304000005ba406c0a8002ca80727a406c0a8002ba8072702672aa400289c10269646e388500000184102001f78000068000904075b0c000005b04071b68071b6810c068001b6836450006005c029305600a003000554043293052051010000401,0x7c0dc1d49cc000901f000000b78df227101f0e00f60007f5cc00347c07f3cb10000630308ef82e4c000006da4002cac0000aa9000a010009c10270660259238a10000000430007c079f81f05e7c37535400012d500044001101e7c078101e4492d504001301d4c56da0190000000410177001400400415c064100001b00014014100028104000b6015c55c000569900004001814100028105700004158014000004305314100558101514054500a4cb5402951400140404cb4c0000491043400,
  0x3a037040000e410010004da0ea000040e00078c40e314f71360000c0000d72040040d33cb15b00451ef000b8102e00002d00104002c00102c02c041040ac0ac106800000004100501e02a16800004b169a000001401410400270410050262c02c175c04501c04100000098001f0409409410030002430417d90190000c10000000009018e28404918136808130437c12de70075c0000cb0400c04da0c001b4da6404c0617585000000001000041003000040000255014009000013000012450,0x7c03eefcf40f00001efa077e40e37d944d45c00c00147d6043035000000040001bd401458900002100186f034bf3cb1841500701841bd60c0000000bc1500040bc0c2f500bd458002f040bc0c2f04006fbef509b98900b43b2b000716064000000016043000240500941000aa6729a279940269545835c00d84500240404a30000220000ce00004000024085f02102005f74104000000074101a05d01d00078175601c24300001b6966436000d70004c10c0014581015513391003480450404,0xe37d990c08c00008006410292400007de067000030d6ca9f780b2a7c0a9e9d9019027000b2a0676409c10270019e79d9000b80b01000471c01b00d11034000c70040032cf1032c70becbadac062a000a80b2baa7a663800260c10276400280679800006196653a40003800c002204302388000001c6408406dc68171c6490c000001900071902024071e00061f01d71e0186407000406004c14dd7007005990006c10005950406956400185c1580595000501000493040480481000040011010,0x37040b80780e7cb81de685cbc0680680480000000ec1e4100003be40ec0ef9800e60e3a74100001e4c0020000079813040e3175b88000005d4b00016c18400130130370207d44d2000000001db5072d33ca0c70bd624100000101604058001702caee617aee6015975c100002d040b1faea4d6240a405c10010170230235c08d75a900001a6410007409c098001e02005ea0005e52774099d9648c08408a104049b0114000207c179075369c00049b6995d65430000006170565544d2011400,0xec11c1007000000044001e00e0700003104403a00ec410000390008c10006a30ea02ac44e00100000740000a41680a40d69000df6860781d7469d000040001cf27a9a5a8f1130000b2f040040badb2b00006a000a2606702a00038100e003000010a410ce0680000c13a798100000304001a8c10ce0250030400010230007018c10248c001a7018c000070004001d04004069d01a0005c17c17a200085f8007de69d0007de74105c0196da0190006000005945d6592540014053491401000,0x5c0c00054c160100c0480800c00900c170902004800085f897c001ac0001e3b00f5e006ac9db000040007401cb864dc0366abda33120003262058005eb802d585c980000000b0000001000008000240830000080006402b320550102000800000c01008001900acc81008ce26566402b3205529000001a026401900740284e01300000402500911813800e2242010980600001008000000640803200099026101f00000800000e0134000003c700803a680010204c803a64c003400000386cd190600d19006409800601972c001800654080000c095284c900001c0002204390,0xd030400c00c10340c0000d60d000c1034d0b0034d901e9c07c00c00106a80de00006802801a031680cdbc090326b16806dac037c0000000043009000bc0026a12000068001a09000badb00ae8240a00a89000a410580c0010a01010050040400023a506035000280d90000000670000030414c09800220400259008a38a181f01301e01d00071b04300301a0d36400170000c00c06035170000c00d60030030030030150c3513000001000001011012441040040040040043000441001000050,0x30034805030400306410c00290700dbb800000cb04076f1470000002c116e005b40b00b0100000100000bac06c06c101b000a016c1000a81040028040a000030030228630e7a010000e7003000a40a62040a69883a0b6c00280400030039c10409c00030400c10240010010000138632408490c09002410010250000260400664e10009939640210408c00154c92430000400010154e30228430000004e07cb0000c00db79d00070001b0010400c06990c06000000575815415130d2440010,
  0x20208174580831c000000101d002c0003e220403f00f5f1100f5e3a0638800000c080000000000ecb01000403b2ce848300ecb3a72e0003021002700dc0804e01501020160100000370001501009400e5c0000000589810600b0068d88b506392aa0095500000c72a5e000255400000020c03466c98b05e0002e000c0035c9552d00601ac56015045200000509d3000a0120b4695100480001606051a20a0000100000030200180006000000840912c80011020c003000001602000003e780963800b003a70b000004000006c01a220409930000002e44b002a44a132400890,0x2402705502402b8e258102b003000000c00001c40cf2071c00c50c132433818d60000010ef00000002e4d80e4a4002d001880380381ac000304e06304002c0090435800eb8e25959400160409010009009c1540900881022000001aa4a40000068022540a270039c05c00030035e69009250008960000ce5a40220035805e38800030130006c002005c0200218010007de04004179e75c6da6585d65400000000010d40030000000004c10010134890c1380000480009040001000480011050,0xb8390002fbad4c10070001c004000702c000a81b0700702c0002c506c1c1ac01c0028a810280000e9a011e70000000011000000440401124c00000010044c100004010010001c04402610100004001c0410007019800227000248c00169410e270000092302370000158100e92370111300010100004089c0000c00008210005800565a07dd0c001e59e59d39c0440400011000010000005c304e05b0003814040040005c10160006996005570005810155031044c0041112000441000401040,0x3b001cc340030350090390d4003000e11037db50d2101000d00ac11001231c0032000000cc500b16bc81031012c0504002fb8002d0c5ac002b000600b2b0010000010c00430010e0003a80000043000a430009c3a200030400009c19a510700004061d1e40008c11df0078800030210ce04081811f00004078000001d00101d1400010007050000180406010010006c160b05a1590006006000030400c00c10170c00535c30560004c35540130c14800030400c00c100300304044b0004010c0,0x4000001a00172b02a04000000405aac0a81040001a4070102901110010002604004474000004405c0001010009c10289c00008408540180e7044000040a27027040001a01a2711c00400000000304e5950037c338148198100e4261000030400c00257c30400c00257c101f04390e1010010000238a17c10207c379201e11d04068070001b00000339540111a0000400100154c059304000e0000c13965400c001950e0414800140430140180d25c0016553001513052411000000381400,0x380000000d73981000034ce6062380cb20c0031000030bee000030beeb4eb2b044a80552000a41029000000041a0000101b58004079600104500079b01b5810160010277de0008416806212c18002800000430098802409812620ca00004302624198902504092389a7c07d601a81f7808607d614079b01a01704b0000400000c10007407490432800ca68b6c000075c01d70901d70075c24329b00a68100061a0190002985d65541800130004010120400400074000070504400001c1401001,0xa8902a02a241027aea027aeab6caea043000a80a9f000a80a800269a77c002a02a7c0a400289c32800010250019410250250409a50269650409230ce00a0000030400c12800c000026204328088006288384000304000100054104300000954100024000000001d71d71624000000075c75c7800205d62550c00000160167c10000160167c05805967c101659e54000075c54a6c000100104368000a4d00000c05950166585950c05940170175805c05d654a0005010d3404012000441010000,0xe41000fc1e7d03ff41e40e77000038fbd001e43003003000f3cefae49e49038dc1035000db5043c740002800c00010ca000040041001cc0073043c8100000a0032b1670bee02cb40b01000ac000000068112b004a806a900074000a00002604328e7c0000a229810288a79e60ce0002409258890248e20c088e79b8600010197de0406dd7006dc6da00000101901800a5c100a0030000432970030004410c00010c0001012595401043000500509040010500414240414010513492409440400,
  0x21cc00030008c10c0b8103207002e040c41c00bee0630ca86d02cadea9c0002a90280000030400010c00400c10000432800030400c10010432800010009c10409800660400010430250409009010230e21400000012c17410000010cb14086001f01f01f79d71b00015a0000010002c02990190000c00c12800010000410004490402400185c9041000440591055040441041000041000441014440511011243000040001040480014001500013051052011412011412041011011050001,0xac00001000bc18c002f063043001b8006e02d0e100a000b00b11ad0a804000000400002800402802800c00010c00c12810000010c0001000240000a409622410ca8400030008802410c00090000280250409622400250409409009e69409009e69620ca0402800018a20628810c13802802800c00002410c00010ca0000408802408800248e38890430008c08e286000a7c401e01d04051501c00028e0595410405156c101a6446005c05950010004cb49004101400b00a4cb0520032912d0,0xcb50000740730f21010011310300000019a00300004500000c024000002fbad2430090090ca3814eb066040013041000040640640b00b01000040619ac001b05901804060028e6c0a80a689d998000100004000100a0400ca0400000400630659259010230232433a201884066000061301241300a3800ca00300079404328000101e50079e50101f5de5007d779d5007010ce4800032810ce4db0114000006810ca4d90180002800010175005c001655404345200348100a4c0480001441400,0x5444db07002759b18059b0000c00019038ec0000010e3bc6000600001158040000b813ad003b2d02c003b00ac002aa41a049e604094018000059b04694000600759901605b0070401d60000000c10240ce0010240e38811136c684000101600074401d01f01e0207c079d1011db18001c0007010010166c05800000c10000400410c004328111b04001a5806960590006005c1581000000040001004004000541100504053000101040000044004000452040441040411010440441011010010,0x76baba24000004003204003df32e3be80e83000039000032e01000cb403204001dd9ddc1a81000000040db5ceac80c80c80d72d00773c40c80773cb1c115860009044d6040bd74c0000b81000b680117c10400000010c00cea0102802da01040b0002da2c06400002baa90c30510034455800281404675410009834659201a38808801800210005c08010040004811004920407c001b68001c79d71b0d001a0d210000e00064304e6115445d458600001548148111418051300400048000e450,0x8b1000002021800000300020003d0200000010804200000010909d3c001000080042427d0403c00140806c11ab508edf00070033d0c0000000000007e100ba7800037080403e0cf403100f008076e803900d420000e1bb6000da84000c0000200c346638232000008462180004004030008002f00241810001081000001930017010001722420c00002004805a6d62b020002a3ca401e509c0264a9118900880003088d83000c021068000000040113604180227cd830000011007889d386cd0000000010600019305c08000040112c0c0150600494000098000440122240000,0x6e040001000d41040000d33c81040243c5105000002f047441001bd10000000430ca5c1000bc001606f04702f00106f1c0aae49076600001b030050740740bc0bd0040007007021000b81b01a1f940b405a5000000b28056b4001702c04000002a240000a80aea269781a161dd9807406c09c101b4001e601a0159405410039238a10008037c079204059175c00000001b0500006800500400014190006010100001005c1116446050000044446040015004000000503381113440004491190,0x84040447e0002224f400001061bb00000000109d1232020c046010000000919768000032ec013000df9e7c6c03d7805d8032ec03a000080174000806601c810001a2e00e04800201b806e0003602d55806ad198064c400006001805c017ae06c0003600002f5c04180000402e020d680000162b0001529509d30048012a34804000368c080000402100800000e00007007c0013e1cc800088c172800a010e68d810084020000099f007801600000010044e9c2a0099a3600c9a006408000000831460b96000c18a2a00a1302009000004010004400120040000604503,
  0x2546011c03604b810000097300003e0200b803800e1700fc01b000cbbe2a00001004c016006401900e000000edea80001d8000f1d8074e5c0006dcb950054014000101b02d80362e540802c0001c0e5800700a8000060400046011b33e0198900cc02b0001aab6625a2a5200000660158002ad98000c98b000bd72d58040ab12a948000a0000020000902041a700011804c012814a8c001460122344840800080e803e0001e3a6ca003400d0132000010000e01340001b34643800e609802e00b812a00b012c58a81000000028580012e58095005098000440122204010,0xb00000d00072032740d0007203274903303205da310002800c00010c002c04302c000000c0176fb00000741bc001d06fb0301db0a003000043000b8101d2800c0b00000b4105db0328000100076c04102c00064176c043ac0000a81a5d029001a40a5da1b44100004054068001b0030030409ca99a0558400000255c06248c00625815530401c00150405400550478405408150400000c07de01d0dc05a0000c101b6815470000030406400000416190185d60551d00144c1480000000441400,0xd75d00033cb16c97c082301600ac2fba602d000a968e7b0002b040022823040823028581ac00078230400220000680017688870008808811c1028a011c002a0411c0a000106e9003a160408239c10009810008239400008a181f0168a302181f02301e00005e0187969400000011df0000240240470221e30070001c08a102200076284780005689f0070000210018478001df01e00005e01878000068101d00074071341b6996175800010005405010000000130120514000004c0481450,0x49098808401e2484000007c040410101fbe069102e6c000015201e8000f1d8000e80397049b873ad800002000ae00000330001ab4649400066c98ab600002b00017815c04000520402b5c0400002b8000007cf01007802d3e780a95604000020002c00b008056040290000f1d02a4000020001e009c38102a401d00015010e780a90000e80000139e3a00000000101a009800026a00834e680264a01000009100042011001400001008c023260d121407c0990080f9e3a0001a000001c3668c80000080126000100000098204c0122240080005cb900000b002a509802444801,0xd47b810000032bf0756a4068000880000007076a4003ef4103cede200029e9e007b801c01c1039000d78040dc1047d8002bd74000003033001032043c47a41000a5e0000011c0ac00ed003001070b5602f0ebaae02e02b02d003b56b03aeaa41a270260000010220230230400018c19000240408c00251c18c00418e48880230230400018e402400106388078084700780101e01f78000075c04700001a0010000130db0036990005c00036010170030035800150404d4040481053011491403,0xc00c1000040001043280d80d80d83826d510010400032960720169b403302f001022900822000043932003900240501000031c29243bc10408800000430560400000010d6000240b810e7b640408e20000ed000003b0000101d000aeaa9d24302a2410c00290689e49809640008e20000000400010000410c08600007c07c380000101f0d600001e00074104300359c6d101a41960020000101104140130000005000004000000000329649700a5800005540140ca0000530d2450200001400,0xc060008efb40bec19b000180023bad02c1800040400448c0146760ac00018000089c02270080192019e6a800406489e00402278000192000000400185e9040a5da089e00400080080006d904898000100000101b01b00089f05b6406c004001d0004c10000000030ca91e89d6d90000258816c08800030640400248c17226d986000004000101b01b0007c16d900001d01304001e75b64000005b00101c6d92006d90006400016d901a01a0406400010000406175955004c048044101000a040,0xe00e01bb623703602d006040180000004061500886004d621ad0001c1000005061000001141d400050751ae02d006040180001d40d6d000040000001c4000301dd340d1045540000cc0003c8b071153000045000040000c09bc39c5821b8102d000b0604002204000000110002804400eac00000d1a800017e9a2710000100098094190092326084015288000001306100080000000061f04305b00001e61c00061e75c0da0036da0000000090000006406582430175955004d20004400d0,
  0x30076103d000f00e5d040038037e6903c000067dc1e5d000aecd81840980e69000001e00dc00000caefa9f79b90001c01c1000b411f8007dc09c0d81000cb5d00d27047980000000033043072000c70241b40bc0bc102fb80badb0002baa1029000a279a17e500c90021f8004000000614080100000400004e30138920074a18013007c001005100001201e49044100001201305d40001c0000400015411c054004001600001b040009000689043653015014018017595014053491300010200,0x406202e02d10010090002c0ce11d8400009897011958c0740001000ac4a803811150408550070000070408800040621dd0009410040011000031011e90077400280c51411c00000160270010262430449550041944800001008130244c48407068c60400008870040008003931078408054c70204c150000484100081305448018649f01e48000600475519e48075550600011d54150001d0001001011d50007000036da6450000d81d40000470000400175845520141805001404c6192450,0x8000001090c300017002086180021900000017000eba1008200801004000402002000210000601082f00002018001f807ef820000fdf000000000020048100f400000f1dba1204184001002400c008050e5c8100000807001bb800dd4806c699831c1008700400006001a8068019b2621c0074200001000000014058240a057ae000160100b56010001100520150056a949a509d300000152934a13a600941a20090200440118144042a140000000a4c0810000080007c215003808000640003c0401d386cd010064018005cb032a103800004014024c09200440000000010,0x2d000045b00000040001043add1a400602aa00a68140aa8029a054410246809000076460400056407064800060041c69080000001190270260e564600690001c1918c04402000004814080102004004800001000448a118149020168001068100048002005240040000680100004600401f6c079b11d01c1814810100064801864900060060006c719004844041a0100120000056464900000140405000006175010090172402410005890162405492540c44c60400041c6192408440010040,0x3008c00240000068801819001a40000013a60000016c0001000035000040056c34a5f029b1b0000010010160015807407415b3031032c40cb1c56c0105b00076fbad10790120002400e980b1b02c000ae9a9b000a5b0c41a40400100460101804009900400261409854460040009840009800019e61070289800e79851c60009479230000220060400000008400160607c079d71b15804040010740100700060168000064000b6411400456000005c0001000000595054053243491180010040,0x1c600068407a18000000074101403606bd4000074101403606b01d039db8740db8037000b77dc0b71dabd4000003455d9ea99d015ac0000cc0cc1000000067c40a27a01000c81030cb1be703206ab00000031bc0030b6fb80b41aac500ac0aa9000040040a279949456a190122302120000002280684840084000012018101f00005a0050016802c000000304101e0005c14de0130007574c10174c05d30174c10ca15c0001400400016da0192c0003000013013040617001595513491147190,0xc2fb40bad0ce060b0665a0410002180590000080404880000001814d220161a0000120404800009c648120001204001b18100002baa99440291011e3000581000a000050470409c00269640241000441e30000168864990004810006c60408041c60002a17c10001c000e80111b1920001060400046c100700001f78074e7046d265a0400086004886016400180400000130130520004804c04c05400040000511170161950000015064d204001300000304a44605348000044000e444406040,0xbfbeb9181238000200006237000181000d80940004976d401c0005033040d241c0ce4000003000011c80472c70bc00190406400000436410000c10030000430410000402409c0ae704100000900104002b04100900102b01102e46b02db27240ac002a441067027027040001240028a51067009000449011040440a1126704362612500702401b0000410200008e285005f42001f41e0cb00001500001d7150436c51c00000406806580410000400010405d5017016541041000513481443010,
  0x60130030050021404c06201430000850100850000084105650130180030000060101800020150104001404130001404050001f04804001f0480000401df50104c78060001405504001504054001d0540410005015400086402010005880415180006400400080415000140402000007015880000006c01815880001960405801c601a58121955800050104000805400001604058000b0100000030400c00010c12902c044b5c50560485410002015000001810060000004c0480000281450140,0x3f8400fe1000010c12c51c60000070010000010c003df03944ec06400402c504718000100100400e11960015719b0000016401180470191c601900404718003a000141021000d80740041039038df6000d5f741734159033000141000021000000cab064031000c2f05c00082d000ba006db017abaa9a000000090400009e40419a58409002400238810017810c114084000081f78175c1596da0000400401003846580055c658c5400003010000404d24c000c00050131348000100c011010,0x881324000848036000000e410380f7146da1041325c80b40d6d034b60cc1000033000c41c8104000004088c940229301071041030000000b40b60bc0000ba004802d000000b03ac706aa680410270260250240403240002013010630008800000600480410210000016c000171801905b68800065884100006000001804000e7de10075c18105b68000100001704600001919800001704601600004704000004000104001004004100045500e0000c13800010c00ce4940114c04800c1450,0x291c600e034106cb1540000006072000181033186072c5f327000a41c4c40042fc0100000002742602f02f00000002e31000002d000000040000040040001040780201040040000a41b0620104c90001520c04100020131001520c0001c60400291a8301008000000043aeaa4704c0289e60650000009008c100001e0000580406002180410402007c80590000060408871417c00220400040618067de04c74101c6c02000006815486405401d50156005d654050c4000014c001245000000c,0x961000000001000038022dc100000079f0407818807a200c000d00536300236000035044046000001467d0003350cc81040000c0003130020c066c1e00c02e200bee300b88b8c007000440a45001005440029140b5102d2c502d02c240aea02aa689c63260419408a19000000230228400000200000007c101e7c100c78100001c05d30100001c0404c06c019405300050000000e48119400001001001018004028000068158001a0400190585970015951944c0180010487180000141450,0x581e780000405b40160002c00000770000f60772725b4000003077040d800c0043db5585016d000030561731e1000000003c85c4cc2f00000004084020001d048b8102022102e00000002b12c19d0000000430010cb0400c0b4a00328114600000000e71bac41ec74884102100604804100800002b19d041000a867400151c6200001180a00a400010cb000a2700002400192600094192388576130081f01e74000068000000329871b6815d4201019017018597016554313480000000000450,0x208000fe00000000010001d0100e9900760df97000003d7c0018000041807601dbd000000078000bc74edc8074e41b670040006e01a836c95a8068059b2623182f00b800002000001801680000041f023152c00ac000107c62a007c0010020080000002340040234001181400401b0090083460048000a40a4120c000520142702904a64a000010090181280118000880a10280a8828780800058f8c0020f8000000040200f1d0c200800c0001c000018a0270d98000000314000090200d0034041833260b9602003000004a800000a052614080240000322400810000280,0x9224548011e30400002858ab40000800084000c0000112181840c72e06742410000e8b0b0438000001b000004830001e8000000370201b8170014007e020397ee18890001f3464f40807000037020003c020003b0205bb60001d360201b807401d3700e40396ed9c006ed80376cd54006801a0100cd93160001805eb819d58000045a0432c0000201569002a000000900014a84e992833a001a40c8c61544000212a0041000010003420080100401f3c00f803c6c0073e0039e1000e1002000000000e9c364001a1864c002e00096005401400400080200011004c0920e44410,
  0x37d81001040db9d40d80037076001000e38dc1038037075d80076d740f37010001c0c84706c5a04cc2f000000001001b00b2e02e000b4001a31eaec00001a00130021a00018804c7ab00000000100096404102521a001200000a810299c0a410289e52260009010079643000008c08a16a000000031f78074004000104068020104000805a01704804001700071701c6da0405d90170005810050056065c00140130460000400045800035441c01d41804c00010010010000c048a450003001,0xbf4ced032c41bec0400300001c1c0006fb00b6e014001500b6c8eb00002a0000000013290000000400010408e40179010010408c08e80178c1017a0021704102300004020002104805700000002798001094b5851883240400170630002015c10002015c00060480410080222015c00211880410005c100800010680120001f7860480007447060405847060000d100001a04344000104301b01b6810d95812180170151805841c60070005845480405004c00c0012043441003441000040010,0x344000000281e3c6c8cf0000f000138f000200d818d34048000e64b95240c83c04047001e300026c01e00fc045000c080000c04186000c4860c000007c001010a08380fcf007c1de800000001000001f1200000000403c00f0029020400000a40214801522400003b749dca144800004201b386a000806e99b3502000220001222000192c6a0000100000010001a33640588062b0030000402f5cb4024440002c00ac0aa52a0001022402444013a64a8d222028d1014280f9e3a0001c3668c800060b800000016024c0130000015280489302480132400880001c880200000a,0x10002811b0011070000470002c505ba908480068590000291010291007a81011c00051df4800060270271801270059c64009c03840464c04004210000000260000000430400e50009010230c12d716285a8002006480520004c001404001004000105051301050040741404868001401601e7d651920051901f4810000010010000406d804079041600005b0000c10037477140000400406c15940004015005946800190005815010000006005560070011d71d60151d30144d2311000401010,0x100004102f00000007026f04316a0231c00009010c00240432d9003bad8c6880000193580180b06ac0a80101000a689d90400019999451800000240430009010cb6631a252130101d00000c06074021b3000114c80401910064413004886c048019b0000007cb68165e04701704c74100000130001404000804100850055158055120170804104c0140122000014886c101321400001a6585d650055404c0000004c0440440001001040110041193480006000101191006000107046000400,0xc1c04310001c00071c0c5be6b8cb80b409c801e9c8040a67201000000941a67000a401800050000c00010c0b0006c001b0006ca8a02ba80aea02ba834601a99c12280000060670000069a500000101d04100010042010080002400a4c00c00010c08c18e304328e80488080000100a4ca8460071800000ce51180111f19e0000070041dd0114000c00010c00197010006da0590016410c06131060100110165d50145800000030520000c10c148b5154500110000540000010d3491400,0x1ba01200404601a1c88c0e411ba000e78038040a40035dc0db4035d301294801c00000032c1b41aea000ac0b00babcc0b00000c72031c2cac0beeb6aa4002a000b2b06aa41a0132700000084100020104c0210001812000067a104c9e60000650008c13010218c02248c10002002000190488808408190006df05900000101b18164078000068605b78000068704600110070001d05c0c56866d920101900001a4d81992006400000070401c16000000010d70165435131011c6480011040401,0x4a30334801b3000c801070690051e9004047066223041000488000025052224440200480006c410310300460652240404a402520000002f0002afb81a66040986029007013100bc1b87a4002706e147980a4002d000ac102ca8002b040b2a000001aeaa04a40a0001d0680e74e695292301244020000118000000028188000000004084900000004084000101a0406a08490090008005da7c002001a7c100104105e00074000001c05b6960000000196015d6554180013101406491000006010,
  0x806004080022004104000180000000120000122ba80220006a4018804104070c0083010004462013250200080282019c104c7c000098000102004c7c000100c00080130030000804c06500080102000018120100018120000600090004158b8e286004131f01c4c021e4c100879304021c4c070001b00001d04605b21c4c001405b4c06c00006800000d63991011c10041c014704601a0196010002800000432800160405805810005c05d60d53840050465084c1010000491000004491190,0x891c0468a02243850403f0101fbf00f9ebc760000072bd480000c0b9520002600e80001c05d2672e0301000d3376cd4334180198100c988000c000302bd2875c0002d00000005000000009002c56a8000520002644a00004e980034a9000000011800001100020018042801833e78e9c36000010000d002e0008000680803200c002e040800050b80003000c02004161804a1502000010000080000000c02000010200600180400c0004081004c6002630080180060102040000200081003000c0204a000000600260008c000008018000100044010020088000488810200800,0xd80e35040000001dbadb604803ad810391f6df6e37036d40000d00040cc10010400410000008c02410ce0000000408c08c08c07e30005e306802301f01f0225f2022cb100075c8c08f1a300000008c0c000008d700002300102f0007c05c001f01d01f7c101d000b8100089b019b40880010b00000540ac1aa940089ca009c00518c09c00679610000250105c00225c00260018a59000238c90220108988407c002005f01700101f01e74061c0016c0000699617000012592540511013491400,0xbc102f0000030030400010cac810002810032800ca041ac000328100a0000410c100a000781043071c00bc00c00010c0026a00026000b80aad7eca00a032ab000aa9a010e70009800260250c102400002386204301e00085e0c081e01f78300000105d29c15b00615b0066c01926990120085120402140001d14552010405480000000416014552140155004400000000570531c10104401c00000170564c741121201501000a003440411501008480011448480013451211052451441011010,0x7880407880001808de201440006791040000040000524014524040814044180181780106b4000050112c18010719e040aea180ac7a80140040a400010280e70c142650604012318010000095406412318014000b0628940487c00000000008400ca0400ca04b80678600704801e0008010141410141071917c048019e04001300075c6c10cb1531801d30000cb1410000002c02c02c10032da1580006432c51c60006015c74800130160161400451800002d5045513491006040180010040000,0x4c0640199040180027000045b4600119944000102800aa6c04600002894102500000301f02ba83a689451c60484804660006400402a71910060076480194400156400040670055471a64800060011809450002c09050000008010ca8c080001c06000070101c0017018007408a101d8607c000178000174178000174171b69900618164018004664004648131800c00c0403010005c101700020148104048c01201521204c5800084810084800150400015011d304104c012008011408040,0xc04030001804c00060101801204804132798061b00000840161b0180004480500410002100404484004801800071801544880410400080580180000404801920486c06000010120041c64812000041920404809460000141920001c601400000304001f01f9007e30e204501d0000177e17c10207de04074571361b0122180000460072180000046800141801401410195120000050544980402000000030400c05d654304e0410440460401c01c60011810071801540410404c8012448050,0x60480410084c00041884c001950805304c4689c000000c0504404404003000084c13104410133007d300020074805c7c13004c07d30407d30002000260487d30400062017c07c000550100580121301f0006410062000060070009416400010239008e20618147d304c01300074805c04001d20001418028079655474870050675c00001800000100105b0d66806151060005591000185475000032c05d52014c01884c02130001801930165544c1311480001000301010440000301411400,
  0x40924870200000907840bc702e86da00980b4084198002c9809c08400000000000eb001a4000002aa64a0099002204002702600002102100096400182302202100080081f79d31c0000000010000150000130150180406c05804d804100000051360001401404000c0544c15570135db68000005300064c05405704001500000030151355704054000000c0405130003010546170165400005014d50000014c050031404030000840130020c00800604c0544c030040048845004c000401010,0x840404700062008e2404401244800005e000121e4384000008e000466c061810600001010e10101140c400261c200020c000fde3e7a2403c06d403500ec1b57400000020c003740000302e403800e01816e0000106000006c041b568cd5af6400001100188100c08af5e30000020178000bc000000088000009015cac00022000010004017002881700016ac24ac0000000b800000080020c090540001700a080000a4a8102a0b8020000004e69301009400048051a2427901c027c0800000f010070e80386cd033200c1700588002000a8000000802804094064c9110000010,0x118000540000314055458800031020188000b40008601fc202b588100020b1020c03120018808001f810001f3d02f18900601dba00ec0ba72c000000d00890001a01000000100e003800ddb340001a8168cc4b1640003100c4180020582f0aac3013e000000200e2e00140010a00085000112d0ab158000001800001190065000306055005400180520000050011a200013a64a911a2422501c3e00e9f0074006006c000380009c08780863a000050270d9a0018019000001800000172c544830200014020001302040032600009020c9810000080000408020480100044801,0x2aa410000460280009c04500000032813924270440400010059c014014100070101445341c0450270010004c100000005275505c98041c01d2dc0404000000c101e94078025e06500900092388900088978329000329d00328b05c00000101e00178102102002002078374000078005e0c001f78a2d070074029c1400144c100b00b00a00004328b5114006c06c304100b45001a64904100001204b0120170000c00180432974800032810000010ca0005805830ca0032922d50144c0491401,0x3a91c0a000011681e700599e94000004001d06302502394076394076501d02454000c05576300004088040c04000004c0004400055c620132255d00078100000102100100831e30001004020c78000120002001f0411805c745004c79d00004058040101600804100840018804100020020001770121b0000011800000000002c161a0036171574500001d200701961200061815719058c54000004004c0002010004930480413004002010000144410125004814c04d000044105349140c000,0xc80000043c80031040c2fb83b6c0002c001502b0cba800e905a19c3267e801f0279a500832798021c0076001041d818060460118101b0040140156841c670c94001b0175c16e02008000000000c092306286031f78074030021c0000185db2013000080402110410170170185c130021c0001d86c80480180401c01c055a60001569904c017006000601197580001000013040004040100001484053000101014100500544041000101004014044053440012441000141440010010040003041,0xc40c2dbee940b800670650c1027026b419400c19101c01c64c0006054b004c050019406b0400005c60540060000001015c74810171c6007000aa80002e90000010c00c30409e50270018019650e2a000279409c09819430000434641810120100111500408802800c00230432a200300004301d2a178002002002001f0de0002c02c05400c074001c01b68a2d900329805119401218000001158115718000000000a0410013800010010410d1015592007000551015112513012010011150040,0xf7c03b007ec1037038000000000e80e530cb172e3703200000e00064003507605400003507600072d0216e404092ab7564301900005204001c6c071b654581572016555040034c4000000093375c6d90d87b2000016070c41000000600041c00a6d020bc0b80ba206d00002802c040ac1800a81a40001a009c09a20009260409640019238a181f7806000c100300064101d71b4c00006814596175440005400000030562c15450000c11400004c04124c1500453040000401452011000050000,
  0x1c4003404803300706b040031000cb1aeac00bc0a8c000a8101fa8000000121fa8132fbad00001c200001708780b00b2b06a867a40900a010280670009809619010010000008c004004088184000c00c0600007c05087c104c00800070150178050001b04000604018000400000328139241d0416dc20101401b0150004011816c00130074c118018001210000310000068000e05a0594800c44400121501c10000006170180165c05830444400535540000130460004840000c4440406,0x160160430457b001b0000010db000bc006e001ba58e20000000ca00006d0db2d50000006ec00080028000304a000641019000ac16410e0000a8102a02a043000a0102802aa6804165f5400032800190400410670cb00a0009670409670250269670409670259670259659c16605400ca0250250269431400000c329f90600002114001b2c18c505e8808400008010000010e00000010e039500080081f0406d578775c01560001b00068101a01a0596005d604354544c0005544d2011000401,0x4170006a000074a41713400a43040034cef041a69728000cef03206f07102bc2a04002fa40b2eb40b2b72a044780041100000000a41a270430010ce00300358400000398094305692389f8400200407c078045801100e00e59800359160468100001a04600600011e05d0006017460406800116004400000430030100007134030406c001005b01000071340001c4c071341b0ca60468001904001115804044500b5d11410162d50000030004010ca0000400144010404c349100340a000401,0x821e03f720000700f82007c100007af1dba0001f040001ebc76e9c8118e1bb66a0000100d198000c800000bc0805e0003000000003cc513010bc080000400000b80ac00b000054a5406000001202009000028000020c5210a480845a196010000301000001254a558000a948000382010000f84088940024000052400085007c00a000c027029c0a51401325420018a488c3000e00022021c00024040211680f9e0a4801e0a00a0000640003a04d1602540800000e1b3464a00305cb172a540802c54a1324043802400000080401200100002204200080000020040000000080,0x42919c2009a0b680000016cdc03f0001b0000ec00100f9d80760408000c9e81000043c0001188023008176e5d37000008002e5bb800000b66e01b0000006250001a88000000008180a26a210806a01a000e180010c0523302c8031000120010046000058a9e02200000e8d824180000000b54162a0402e000002f08043ae00a402a00b000000b42ac56a94a80c793a600006014a0120044200230c8840142040203c0001f0858a9e022000000002140e04b0000000013a60e070000019006cd19305c1960c540002804000084c011000400016009110a1800000000900840380,0x75d33179000130e00005c38040000011043000dd1043b8b17000b00002e040b80000d91043b81d74cc51b2031000001004c00141004046c80c40030040bc1040170040bc000e0000010c00ce0004410ee02a000441a80440029441011000b6944002ca40ad1029a8044300000005fa400007e80278400019810000010010660000128d60610009e40210008e68629250004a37c08640008c18a102004059f00000101e01b00001d71b00001d70005c6da0406580175915540004d3491043407,0xc41029000c2f028bc1b69b80001b6c00000032800002704ca00a2aac00273009c022704ca01aa900c00c0680009c00260480413000000000250019a40009400010001150401010468640480228c02a20460078800033840031e20002c50401551883000000018400001010040204407c07c06407805c05dd0405c001c01b6996000174431151c00010002c55470070004c00120110404430120110510005834cb1400010004410400110410010d50142c02c00130400034000030120110510d0,0xa5b4c0754000c81000001cc0cc0000043d01cc74d9300c9e032040c4000601b0467d301f0060001da0467c018011b1c06c718000111b00505b19f0000016810000300700ce11b0002c56c10000400003803afb80000b6a040b4006b04006b02c06a0c0aea06ba833a9000a2798a8009402e40008e20438606864c00046da01b68600011b00400e11b1c06c000b15b1da7de0000046c01046da74604000005a0400000dc11b00015b04600005a0056da19961759500000050001301204804c450,
  0x4132801b3000086413006c021b04021b0007060160000400400403ac02c00346ca4721b04020000404004111418101600002b0e91c0003a46041300200688059000000014005a41586680a41001000a810d1a441800290400400d1a40a441c121b00018018019b3289e694002104002402306202400c8c100c00c0630006c04c120104c0628400006c100020104c01b0207c07812000000007541dc6c1300200201640001501699040000003000058001617281595012011412513000480450,0x1de0100f00077ef40420d0400000005c00a19fb47c01e8000e40bd1000036020003678e008c0000000000433b00e9c8670000000a043b708d863568cd93100000005cb5800020000002856af00b400000057015a0002200800002c0002c008d2860220000569400000982014605280461c080000140054000aa520d3a600a01a74c103a50000224028c0862e30b1f02811210000f9a40040003604f80306c01900000803c000082e30e81386cd0030000000264c002c540000258000005c6012858a8000006010000601025000c00000011004000022000626009010044310,0x20818002009063c000068003a4c7963f00b562c7c010a600980000201c0d0a01000700000906040007a0dd8d0a0000078041b8000000376e008f0000181000418b00000830a01d390001c000000029020002902000030204000000000102000801201781000402f0001bb302d44806c040801201a81680400002c40336405880620582f063911e1800024008c08000b80805c91680469402646b002300ac007028c00000a80000200003520140002a01a7441c0264c1d280480002246011210080f9e3a70d800000a8034580191804a98000000c2e58a8000509922240080,0x34043b8e003000db5043034cea033033b4002e0000c100306eb4000100100100102cc410ce0000c0032c010ee031c0e88002eaab06f000bad000040ac102cac10ea88f029107000001340a451e80058070200221478400050401600050272e614028b1411609530000200449060000001018230000e23c33400cf1208401604df01e74100000001b6177006c000000068100064104068065a04130001900048120104c6170080122015800000154d40134800400110500101c03c0340001,0x687b4188082c0000010016a00006ac88002a0113c782c020b2902201a000aea687a400018a800080600011f7801000034819c039200e0033809a55113dc90002316088018000074184080600778001a7c779d0000400400003450004800032cd14f6811c001c00000400100405a6c068100001604400058101600039604000339304061611a00468004410100058100d3d600034044f58100034040e04f00d00304044f0133410190180150d15c044f5800000150435124c049100e00e010,0xd40019027d194400010000000000330c1127000040c84000040c40c41130bcc48000c941000301000b48b8c000441b6c01120100064602b1c09c0000141a27ac0000a01100028040000aa90c1a049e644c06592301300100832260020c88044000005000018100000084001b0c13840475460406460156400210200445460150000c001f04328000100078104070075c6c36851815910156460151905180170085c00100154085c101518055519600005518014750c4d2000000000050440010,0x10018c010a000016c5420404501108807e0218001086010108600840032a4504001100460180fdf2d020002b022000056018805e01c0100e1e8000f0081000000076e9cb848dcc806e300006405b01000000702000300201880009d8810ed403000cd80764900315e000310201a33009da016a01a336490031009d82f5cb400058ad522100400000001a9509938700992a4468808c028501f00700003a04f003a70000006c090220401a000009100000003200018022008010046010020900004c3000e000010800b95000c70000580890654009020c0940e4c4121844800,0xc0020043000f20040f2003ec3df20043ec080003a060000e8103a000e40e78060020001800041801803dee14874018000002ed80b8104500002e045040000060000d74c40d0304000004002f801060033032c43020000030be0000bc0be00ee140040b8116db00b0104102b2000001ab22a0000220297811801c00220289e60009648de0408850002c17c08850000c12c000086005f15e18804019d04c71b6810003010190000140400060486405006005c001611504119420004604c4d2450,
  0x4003ae41e00000dc0200000111181d94301001335000c000000f4d1f0000434d1031000cf2040c70bee02db00300301ac100004050022a0410009c8500029040906000a111a72010080060001c11809804e60000ca04b1659007c004000b00a84028000102258089604384b8230400000ca0400030007810ca00300089e04301e2a12e015f0000ca00301e00079d0007805dd58a01e00079d00078069d58b0410007176c101c5db01a0016585c1585455041008500012013491000010010040,0x15c056013005000028550140000a156a44900405400029810002951a1204b500000009e06180013a601860c00901080009b32109812ce8f0f28000007c080000249f0200e808200001011240088040008f1a2c48501a80870a080800dabf7cf4000000d9257804000000008000ec00074e5c376cd47b402019b200c582f5cb402c00ad481000150802314815000000008400102804000001080029c0804c200074a840810084400488d19e4204080448440102010002c00b0100000001a3cf813c5c0001e00e803800083026cd191a60b812c00b15282060c26309002000890,0x190190050010cfe4000000bec00000fa003e8100003d0fa2dd000f010fb03a745e40001001000cc0001d00073119033001cd9034000e003a5104640dc40000368400191009400402c00c1175000d00cc00000322e8140c4003002fbac02e02db2ba80a43a250002c00cb9e61656603008e40200228c10008808407c101c01e0003de04071e8600000017c000034f6417003c778100701e0006410006406c075965c01b017641000000699040018057015000595040500013491011040000400,0x3b043dcfe470000007fa0407b9e1c0110000010370000010000410c0d80880d40021cc0cf4cf2000c80031c2fba3041000b4159e44001e00329e00300004329272aa40000a8002baaab001eba400000037de3dc04005ca80797a400270000010c1003a2705c9804400000160400409400000438c09230410008a10418010030df59e75c6c04400400000040500000010cd00301a01a0d93cf1184404403c101710001200d0403405810003400000005540ce00301450339300e48f111040010,0xd00a0400f03e050005b65e65d000019040015007541000000001000581016040400bc11c002e1e30005950000170000ed9165d65ac51d0006400001ea000ac0ac11e302a00106a79d029000000a030c00279a59078c03d474000000f85400089b85901400000034f0607d40207d978100000101d0000190406400000540400404c10140007003413d601b51a6400140405540000006113c11c00000174565410140000010d13c75010130111d344704000000d3c1000481440051000001400,0x5000040000001032d33000c81000cc0003072c70bd930002e21900001b0005010135016ec2010006c00004c052d6ec20102a000014b0001150100002b1d70515000174410000575d100000aad751ba990005004c050001844101400001c600000a670289c398058058194028002104001f8807e28430210009238a10e078001f04305600004359e3dd01c6114db2004d46c06006805871da6136400176000570164540400005010005000000005414405130114c0041013000292040440400,0x240801325a800000089000274602000009b325ca4226480900e19500d8000011e2c4010a34503101c30108042000210001060217e0003700c80000095f3d420598100f198060058b568ec03800000096edc4936e01d0906e069100e401300049837000ab800dc4b60000083000c03500241b41e01a002a0003364c403000040176000017006c097005c0015eb92ad4400d00000162b485d180540148150014a800013a64a911a200000000084080400001f3c04e9c3668c91000c0182600000025cb130648a800000493004c0800024000005049306001922240005,0xd00001005005d00140cc100002b000017a94001af200002a5000402ea50000ba8003103104b00b5010005c12c0000000b810d500002e04302e02e0d55cb00b01701500300902f2435400c0c092430302555c00d50005810306035c00010c002f2410d72c00160c102e24302db1752b00002a00304050000156a0008a90289e78a79e28660250007819008de0400207c08a00227c08408007de01d01c6da6585000d50000402435c00005810d50000090435540000400c04d2252040440441401,
  0xc401d002a00054406a00f040340c2f3c0052107040004a80484000b83484a874000239c554100048002b000b410cb48500002c04b000740883b27003ae749500b1450c1aa9a000010003453d00410001004840500040150000010d41100239d234f1000000012438d434000e00300002481f9262409607e470e8c070000004902204084081f78974301c00101b6992430543c058f41801740048d1400035814813c000b0540141500151010005125050504c04004004400121510002d2151400,0x2c917059ac001902676900006a000040000032c705ddbc0640b80024b57040b245c166ba6aa580170010000230620008810570225c0023040001000a279a40418e20400220400000630000409250240638976805c05dd8440000030400400002530000000188000012530006130410000000180006012400000180006010000005c07de5da7405da58064065d01a70000168001b05a6582530000005000490000140010005d60150155094c30004c10ca1521804804000111c00003c40511d0,0x2cd0101c014433040433ca40f1000281c00000000bc1001bc0bdd000bc1001bc0bdd24a000043000b810c0b00000000740b49b03aea00074100072405d02701d00042101086005d0000290638550234140000018d05000230284928d052174042102342182704001c7a404072402670096582404054005c0150000127d90259549000017000010659000000008c05e304002205706180052102000000161f79d00105d00005c0000404000174004006406c0699617595014013000000481450,0xcc1cc1c80000978241038001e33000c55031072015000c49015000c40971241bca000e80501000040e80001000000540040540031540041000040549e81000e3803905f9490c0e00001df6037d8156ed40bb40000000c1015caf015c80541bc0cd5c80c31541030c55001c1506f0ca0ee00002b02a000001b6c06aac096a540ac0a8002da2c06aac096a000025a400009e2a010010277e69409008c100188001f0400207c086005f0207c101f01e00075c71b69900061759551348044d140400,0x9c0ec007bf26900f0006703c063024633bc058004084001b8e158000105b04003bc61022c607fa000cda0008c1000027e78000074df6034d2705b000035d00d7405b673019000659032c5859501e000000c000006e300105bb2db806c005b8eb06f01d01b8ed06e02d7407400016e962e01b8df020001b40b2b02a981026a40000a279a40259018c061d58058004002385600105b0400210228607de01d68000001c05b65a0006585d65544c02800c00010c0009000441410050052040011050,0x2f4d72032032033000d05cc000a2f4173c80c80001000172000c40000bac00100bbac00028bb800000309800309839a60ca2c02ec06f00002e00300092d98a040b0000328000304aa6b000aa90000690009810009289c19809809800148c19808e48e60409006e50240000006c08db02201e00001904000075c00004051d5d978000074000175c58184002100080075c00175985e01901984002100075c00002074081f78001d75c6c0680680041640617580015480015513012011050000,0xd0704001104700005100d14f02734f0409c09c08800090c00090cb04060000900001c5c90cb64d0226630000010c00010335c30400c00090170000320325c901c9645c00000310660310705c0b9b02e000bc006f82e6c000102c02d82c02b02baa9989a182c00010e70000e26419a592315100b3450032e300314f1c04406403a26510000010c00c10000007800008607de74079d5c07175db6896190000000030400c10030580005c00000565544d24511000010004000002500400094010c5,0x10003d1001070401c00002fc14150700701113b0130000126fae410000010004810010000760000010007c10d20000430412c0000581000000e012560430030005810c0ddf5b6035480000040d00035074000641018018cd70186406195c08c0063c80c70bc0ba400000002d040b2baa5580000a670600409c00289e004001a9890000006017c000161f9400008a19008a30008a181f58001e5d62410db4530000007417096c001a6530005400006175950d21404940130130122d11474001c0,
  0x5846410076400000003a80000019c02439811000ce1040035120009441e48c06800000076400000190406404870120005040521d901900100700764001434f10100400d3c061e3400000015585ce3c400001f00e7940405806010df7940000437de0018957963d200d3c400150f0210205555585840400ce7de34f10100040d0006015c158f01000105000001d71b3945841da0076400003450143413c10001406170cb5800c53c00002d404d0035950d40130c54803453413c11c0100000450,0x4c02ac14fac00220400010ea4000ca00300004328000304a000064001000724043252a8048048000a0000c128000304a00a0520000400299e6000a279807259238818408808810002c00c00010ca4216c602002004004069f00001e0000070401c168000074000704060000040d3c111800034f10100000e40f0403404c004340001c0434cf1181c010704000404700034f10134f1011da6c000000d14f0581c01da00700460040400364e40460700700044d0033805c05955113c04c0012450,0x4804810030411e60004ac0404e6ac0a00453a279ea040a00a27000001006014180000004a537c0a53000044a41000003113526a270009800010060005010009400006014c000001300400400000090028e8c14807000000400410e28d23d800148f1010005805c004089700170000000184000186039200a1137c04c001b0000002d204d00000304a04074074079d0dc15801b4c00005d20120590100500d901a1000594d50184c00005d65540130114c000d14f01234f05100b3450004010cb,0x1db0000190000010f78cf0263c70401c00361db88104100801f20150002e000000981026000043000000001935d27000024d749c9981000009040009000001c89040009000000972240000940cf20259722410e305b8a020100000034fc5b030b80bdb0406ee7c0000b80a6d0006800dab0002b0400010eaa477c00000260409800c00289272660400090409490242410e305b8a104000081f7940000006816400c001d5c075770a41b01001a6510000185c15834075540000000404c0491401,0x5040e7a01c01ce4000001e04900000100001fdc004004178901e00078102601f9800010009760607c07de00002ce01800826dc00007f7001001040d81029000069029001a41000d6903402bb41b69cc0b80c80031c2fbadb00aeaaa97de24001f00002894182601f0400200409c00289e07c90000407c000096306000094182601f01f0400010009400419230228000008607de75c5806806810050006c10da18c6400010180000175812010080150010100000140034d24411d0040,0x6c05130003b3003009043032c6f0f0000001780bc179e26e0036c08e502cac0000b4306c0000d400352b8c400000074002305300b5130408c000024001e01e26a0d94c051405302300001f0290417891400010db0050031470000c18e80000016c034500000b3453e80006c00400405130000010400009c900104338099b02394400000075b0031640238800002610402400010008000607de04375c00018068005a1806c46804405130006410092430180180c05d62d10035544d1012445190,0xde70219c1000840c770408408818c0aa2840da30210310358679009c0021067000d0002f040bc102f000000001cd7c8004001b5d601768156100002d0415619c0840000c4156f040840000c0156f04000102101701b0016d7b610175a700001501e95584068002e5400006c101b000a5b0406c1b5502c02ab0102c040029aea02a029a2690002186790099584101a0610000006d69406e569590002284086300006284086000001f0400006c100079b5c001d71b6806580005d65544d2011010,0x100b3f02f94006c00026026000002f40bc02edd3900e47807034280000058d0a00000027ccb06ed8180620003302c40003ed4034620001f66c98b05e3c38000b8001000402d000000054b1400020000054b0000000418e540402c500402b1ca800006000831c001a950013a6305c000000001b00000002000d012800001486880000940a42800800464099b000002200010a0024c020207c020207c0000004010200001e02749000040813360001c024001c206c01a20509993000b80004c0112604b000058a802c54000000008026000102804980220090020488802004010,
  0x20104cb800000009819e820102822ca01028040a009c001a9e82006a804c000000b4002c067a08028000000004ac0aeab00001000007040004047ac0004aea02b0001010011070008411ea000029040a40000000040649a410e11a87800269460670269400009006490cb0400038e21610007410010202cd01d7c719e0000001c01c10000470000016800010000000032db34074d0400000c00dc6c56801400002d660000b58001901904b00b6170160030400004d5014440000040513491010,0x1a00aedc5e003003000b41cc0032aeec40030068b5ebcb0000400008ae06d041000b6c04102a000001ae9a8002baea0298a80da1469c100050000604034f01a3409800410da3e15460544000140000007261d500701b0016841d501a15a8464000060009640006c00037813816811245460048d500069a0030008810c00220437058468001d500001b00b05a0000407de2c07de2c00c00010c001d0410c371b69960601501819701654650131304000020c04001020131200c000408040450,0xc00010c00010010430000400410c0001001043285b46a60b08ac0a8000604085f18085f0004804802c002605348d161181a480290007c04850123404809002c00e448d1689e10040129df02300501201200b0009814d23453c09520004240400010cb9121630000195100405220434848468007c000028000004301861478061851e0ca0000010c075401d50301851b29c2c00030000430000406c001a6410430000400410010410c06000150580005d605605550a4c04d2000003003011400,0x16c0002c002b04bb6214000306b586019180005b0000306b5aaa413009c8a009e80000009259c00260069a50240006460640060006801c000d3d804000d3c100d3c040d0200d03c100d0014008000c00435d002040f6046991a400000000a40d00028e8000010008c104380f1016460000006c140080000a3a20600170000c100004084001e8410ca39b02000074005d0c18005c001f01e01e01e75b3c164071a0006d00446991801166406000000400410d7580010000540052000513491400,0x1f440dd20c544fd80076176cc603580003000004dc0f120040040d33005d33005d3301f0113453f2000c4116f00b170bc000004300002eb01ac002eb0102eb00b6eb41b01aea4a94068689c10262001800200000000253c11078e00078c11808c000a3840407c000a0032813800c00432a444f1100002cd14f8c31638220400228400200400400000ca2c074504000b7d178100001c6802800ca0030ca68b44001d7000030430176ca6800005196015d20565144d20155144d20410d1345400,0x2734f4c0001a273d88c17a404c06694022190c0002000220007000005800136230560230467227888413000202010000007de00601c78174800074000001c01618019c04000100600004000761b0070131c10131c100400068d3c101a34048039a0004500523c400d3c33c41d80003453c068069a3400034854c700e1041c10131c00d96161805800141005003573c03570123573d41150560151c10131c000000b1415131c000d1400000c00cb40d14f00d14048340d14044000304b050,0x21c0409010009000009c000054101504804000804102701504800000604000000304a5c1c005c401abeeb40106040b0b5c51c656404000016b2010060060410000015680000041c1a400000da381a841a95680409c000000028e8c11268412000258401210408808c00e31471a404130000c0001a02013002000200550400048408d71628468013017de01d01404000030000804c00019520131300870c00800001b00010069960654100001715619501504c0540404d244000040c040300210,0xae410000aaa41205d61813014c030000021104c000029201008000180004000940a0e9671218239810402000000019400030400010010432a43c406206304100800081606204002100000404786058086058604131f74031374031305e00004000000c01231d00c00100001204c00020c0410002013000120080084810083130001880413000004810084800005dc01704000a0030010ca0000406da6406da6410ce1010000000430010ca6040415d60000d50411d448131300001204044c400,
  0x1c00100030000c05c00c00101f0087c131c01c00c7000005c804c70100030100c05c48000000004002000004004001f30001f01a01f04c01c48030100c00021f04c00c04100c0407c000120100801720104c00c00000100120130020000605704c04021e30021e00000018175820130171200000100020131c00021b3006800012010006462010400180570001801c60041985c131654000100c0003014803144c000048000c04030100830100c000201300200000010051000110040000,0x2fbe01040e78dc0e01dfa0000000032f9e002f8045df619cd4cd0002203304000003200078164001e031200b80b80000004000043c2c1800000400ca3a61009afb2e70102bb0000704002d1041eb180aec000166040984ac604c49900084c85e640780000a81a5c000a2798770c6650000248d988079202130020c04020018080602019c0400017c131e01d01d71b69a0190000404580110000000150406135c00170114805920410000000004550000400144c0001480000011000051011010,0x13d331810131801060650000004c0000384053047cc100000bb6c5800410ec1405800010010431414c09301a5000c814c60000040721801c00000160690459250000001011f104000102aa44040030024040001001000440000001241043bcbb0114004102e2edb2c1690004402c1140041000ac3140a98a62000a274471a60000131819401800229230001c10000010018810000405c08600007de75c24004101b6950030030596010175800d55054c0001001005005040491140000009050,0x3000c410ca12eb40b8646c0301af4400000001011c0100107badb010400240060011a4448006441318041000a18a6b00000c00058132800058001104804132aa40a2700058101600020198100020198000044101100019104858104c01101c02585a0640404800010008e07c148078000088100105f00080101b7c704000084104081f0010201de01c01b05a4801dc0011da44000005f05d7de05201d78001d1d101c01b05a6585c0580581000491540011014186453000006491010001,0xf89040f810c1f4418002beaaf0603b1c0afaa84e4102f000a40140ae9e0000102bd0104002b037db7db5af4000003ce91c6500031180a41106c94000c7006f000000000a41000ac100e0000010c00eeb40b01a5602900104000eaeaa441a890c9c10259809410004c89010144c801548645400600089500488001600d0213c08c070489548000034f00a34084f3400c074078081f74328000079d04001e74370028e3db6800000006400000400410d92d85d6546513040012181440180000401,0x10c0240000bd0dc90432b20764f5040001180480000601d000210400010006c000002a040cc05400100d50033b3032000000c50540003003000c0102fa50040be94010ee6c0b40040b000c1b00ac1a8000306a0000c0029027a009e69648c00225541c60000211c60000011130000c100080100300380000101f78304001024001d0500c12c000041c0400102400102410db18000001404001504000004001a0400190410ca38041064151801700028e0405905544c6491006000000040409,0x6df4046d1fc033007000040001ec1003e80000000000e41e370c0dc3db5d334ec9b204102503100174102800000002f000a810001c100702100110706ac0602f00002e28506d16a1ac000ac1a8ca669e802702605e0250410250009000010008130630012004c08000604c04c000046206104100781a3017410407de74001b00068101a6c000800071304869b0004c804100868021a0410086400530130410180140144c10144c00000005d65441865130400000121801800004110004000c0,0x111046fbd000f0103c34f107f01040007041000a07000000000043ef9a00a0400b1681c5e80e450000010380cbdc5d86d74cf2c40000701000040001c000018c08c1701040001030000c1c01d900740000000196500000a409c000ebee044a510270030010eda29194029b001c0ac59c702a0449e9027005a000031671c698c7e57640259007e506406304000005d00000088802131f80100020c7de04079d01c6c000101a6405180005410005d15810104564560555004c01d20401d1000010,
  0x3c00010000410032800300400410437c01c002a06c00da80e80000481000e75078cc0036d74cb7036d74cd2c404b20404b124f000040040c000400410df781215001000b8102f3ec047000b4134f040b8744001f000b4134f041440a8f00004daac7c102ba91569a019c060059b64070000898c0250000000470000408c03a400e8c08a00210e38008840000212c115f0207de20c05d71b68065800004001530100c0085402153015d600854c00854054c000000011400000514013483051400,0x9a700001c0438da040000b000030eca0000101c01c02baa281c01f0e3a4f0289c095400061100034098d0450000000090c12cd14034099a3e51540180180009000000c10000437800000430000430de8c00030400c10030008010c100000088088088185c01c0207007c378b0000010de04000100378001d70104001b0400410436990056001456144c01581585c63000080000150520404d22000171d348805600035040f4d258100001354000004d4115010104d200001100d4000000ca350,0x40001000cb1070000071c41c71040d00cc1cb1c2fb95000040b55b6cac00054002cd14134f54fa0000500300000124004126a009a45550a004009670409c47401409000cb0450009830653403400e53450000c19409459234057410413228407c000800074881f01b00000004305e45b20101d0001da05d0077401c01dd04068054105c04000101b00058068064000001000d14101801234104f5c00045410150041155801150405400100000140110000030010d308339148039104d400340,0x2200000034100d0598800220000003800ca38d8813c198600014014100504058000d0560160003415810160002cd05604501601604058100d0130000c14cd00d00b0009409238092cd0403400cb00334158500000d00d0403415804c06810036810010535a20006c004b68101a0000017100436da0400da00000086001f40b41a0400da0032da04001e00300041d04001c0500c00db01b3406da01b6966400000182406170d55800035402435405131c04800431d10000010030100c0010,0x38340b05986005d800f71f30001810000f7db30009860409f50000032c19f50002c0d2717394c932c7000090100064130000894000078061200d48102c02c3583c7bc0b01000280badb68b00ac0aa8ac0aa824d0090000290682439e640804c90001022501020130020044194c9230000190406a20002016810406a10000007860486a101b18000404000339c06001f04400410178620001c01d7126da0410190000180005000160540165965035c05000005955034d2051048040400181000,0xb340b0002b0410cd14002a06065858601000750001810100f01800000d05b60f01b6006c000338104d6000190400400cd0033996cf1074001c01000db1d00000007410000007e70400200297e70000288679660000400430454400250248810238a104349800500b34000334580560701b74000001f7810cb05b74001c2c071b14654868c0005480405480100001d40500000003411406580400000cd0033981d00002c50585c104000059004654001018101440014f5000000434d2450000,0x3c0fbbc1eb9e00baedc0c00d80035035000001000043000001034033a43cb1c00a00068003beeb40b00ac1040a40a41001009040aa90e86e784198002500c00068000000491605419a7083017818e284001f00030001c22004c75f78000c05d00c01a20069c0000060580000400000000565d401650000b54d15604661a21b00000605869b01a0190190400005d404601418011400a2c02855060596000175005801c010040000038d40054f1d65060140000002951140104d2000445050005,0x47046f8003d046f0ca31d7bdfa038000e77078037030036075001000c7000830020cb71041c81030d40040c70034cc107203000002dc7002f02eb400009c0b0002a9411818814480409468912000070400c518102c880004047000a80000ac502b15976a1c602902aa464413280009620619e602591d0624410220000030631c08228400207c148001a00079d1dc0076c01da0190180410140005402415005000150540400150410002400000170165490405415410155034d2051000010003,
  0x6000004401192040c0100003000004002f013bc00144c04c002eb6ca810140000ca38150000000a06b0000c10000400410ca58026a4e90130000ca05400058188088e50100000a04000304a5930000c00010ca04098098102880300001c75b01b9c001b9e69640008630408805800c00010c00010010432a181f00078101d05b04000071b69960b00328000304a0030000430000400410ca0030000430000405c05c10ca5945464400040460004c41c10000405131411c6048012440010004,0x18010607ae48000001000e041c104000102aa5602a00000102f000dc10c104ba56000d012c00000090400410c0da8d490400410f42c100a000028cc0028cc328b0000330010320710570330010320710409c0a270665f006b000bc00c00010cabaa58000100328000904002404104002db00b24a0306b00004aa6b00aa800012800410e9009017009000a2798001e9648c088079d0400217a07400007da05d7807de75c0006da6585d75c10d60402951940004c1012000001100001444401046,0x1000581bc0b16008f40040ec1f0804003b040cc0141601000cfa001600000039a190390416006400356790000f9036d400380433b5003381034001dc0dc3880db5003040d038b3c8000000114014104000bc40c410f01585ccbc0000b8000c05406db00ad1200017448480452000040040000aa30230e2000a596000010010009a7001a000039c09a50007809010246a38800007e10207de00075c01b0416996084d74cc58054000005401330020c0540404c0212040000190051201010000,0x8a00d8744bc0447c01f8048880230201f0084000000804300540160100001ad0b0d506850400054000018011f865e0033e0090026009828006018bd06f1da40c0402a4800003742c2806c0003900018b86e058366ec003160c1b0066d400268c998064c58035419780000402a001d500000000006393014e103aa520000008040264e1008748017000200000020d6ac0215180000402a00955005601380069931b08a9480000001b00054270001326369522344308210280f9e00000000000981247489c02000130000400006801b3400c8030005172c54a01184c9110204800,0x54054112d48001506d00054100058101600002900106e055004015001544b4054001605500000e7c158001f041595044065b2b00022a0260402009809e48c00409018c09412010279230010240258c0941200923000001966041008022201022201a800009c00070290014689c10489800260400248800005248a30000138810000258812009228c08810220400000400210200df05151551e01d00051c01500151b0120150010004405d105600064001a6580d75945541c01d3012010011450,0xb5c140000940b80ba4b40b400ca39d59501610100558642c200ac00070405c701701b0000032c18410000c0aa90289cb7055c70400005e60000010006c10045c00036c10445c01000406c40400130007408414db0009410640410033a16c00e16c11000000404dd00004000e8410210006808c38624c08408440000ce8400e104004084078081f01e68078081f01e69d6d70003817016d259100058001a6835011011990181805460005d60550000010050002d40454d2440180181400000100,0xb81b41d40b6f000001034c00d00233032c63201301c01baf000b81b40b4000c000040200200500524b0130092222501f8880409220267e202b0408e6a8102a225024021007840027200015000a40003a278e694c0248807e200101f0008c60610620010068408400003803a01011c10070200205067c01805004c000078000004300005241d00005240001c6d074001c6c10500ca0400004010c044005204005244145028000101801a6580520196006584415d65540130000000124500432c1,0x10619b8800001c0a00003ee912502800b00be80003e80039e370c59c60000368c6006001106000d40bcbd33000040072c40c090400ef1636ee01b0251a46c10000ceac406591b04018002b000b439469000010c60276c1006000005ac71801ec1801060076c000016b94600619b8aa0251a48801251801000290451a4004180a279a20019640400231a20060068607d604049179701d01100000071b2013186814406584545c00150010005540004400160160520515540004c1012411010000,
  0xc444641b5014c051300019005b01b0111900000030400229400248c18a129d1014405841906d44c10144c00004464016c06c018000444100074081e02001f78344058640150041400044601119050019b01118001d44600700574700319000418001c04000104318059b5130486800144c101401119050101119050000038464144058419050100744641400000b15119404018000701201800e5d21111900060125841940000c00ce5441c60075014c0190513011190513006000484441400,0x12f18cb69066ba5a0002ba80b6caeaa660680279a502400064c04074064100000100051704121d0000004811935c10224c00120000011074868810004800231214868800218815da0048521930201402e001f15b04019764c78030074c01d00865d04c7006402000155c168160100068120000001b0570124c10576990004d70124c15c01d24c10576800124c15d769904c0005880145c80405172000140004864c15415c80580005176010145d60140155010155000064c0486000450000001,0x20002e0471813000001da641180bc002e700b80100044b9c6af01c68000406e040b4002306802304002caea9a9a009e79940009419238998407068503207c078000830100830020005004c05d00040844101021101000101571b20104040801a6410007011d901a64100701c01570104c0000004991816d020040018049900000001404304b04028b00a0454c60001c16990000402c55400450030185d65050470000000cb04554000050304b0454c6411010000180487190000486411010001,0x30006000b80360041504e8094c12000086062043010]

private def cutPalettes : Array ℕ := #[
  0x1ee10d4762871cc16f13122068142026c2e121f4ba6c49d186e7e0a718e06265f65c250a2aea1e6e55156824df0910d910a0e51bf3764c13f41c24172b71ff18431a19d24a13b23016b0a102d01f010,0xa086ce57385142f1ff5f67b872f847a376554283ab5573cf59a39924a0c311016f21f1e71511c22ec33137633f7f82f61e818472b69a5fd2203c82761cc10010a131,0x6e57ba75b73357b9de515777ac1a8f59a7e571789e8ac85f6823a02f61ee1103939c78d32301fd0e513b2ec46610aafb42f18425831a0c31001734cb21f7b47af50a1e83761cc1ff220331,0x8384e04073993a039331a1e824a21f19d3cf6e1a668ac9d18d87fc4475154094df75b7e57ba7336555e153957b6e5,0xafd59478082c5e08467e5717682bb2b4fb3fb17ba1af16ac5158ac97c5f44ba43933153a2610c30da0d921f31a10a10b1ee16f83810d24a2201cc39e13b1c2,0x37621f2873b92762201cca0e9628387f86119287b44280e513b1e846630e16b1101c110a1311c21ff1bf1844145f653a26131a33139384d59468289d82c64b5e07177e57ccb37b80b4fb3fb25,0x8517a92761e710a0d921f13b16b1843764773b91bf1ee2204661ff1cc1313313933685732ec7f831a5df7cc7af50a40a515,0x2302828b44988614ca5372b70842272456391310d91bc3f40a107c0592ae21f10b0e52610910c308e0da1ff10a100,
  0xa9ba8f879a72ae2962af1a5684d7cc54633e6434f069d6ee4988384fa4b216f1c23684ca4032ec3db6235cf5745e25df7f87e52b70ec1ff2274cb4174542b11c11c009f245,0xd916f1e713f2b10da1c21961e82451ff2b73db5e29678382ec3687c27cc4656c55cfb1e62357431d3a86434a7537a8fae25df546,0x31c6704402fb22710f0ee0ca20f19718c38127e1e41370dd20c2402952472330c007902d02307605c04704405e24521f0c308e07c0d90a109f0910da,0x29e20f35e4403817fb89181d7d92fb13d1e43af4013985bf5a667079268650731cb1e7ddaaa971921a8f9edac55366254fa8dd7914ef6375867e362f5497764cc1a610f227,0x7e362fa4e7926705e192148386e79157621f43d2402e54d64cc1c51743815072204462af4820f324718c13713340139835e31c27e29e22d13d4130a21220c00ee3a110f0dd1971e422720f,0x6c25e17af4cc3812338867928f18b06705074e44828386523a135e6b722d86e82e62d40185d20f17446d0c327e22012221f0ee0dd1cc0c019718c13d1371ed31c,0x5e55071e40ee0c312227e2201cc12168538121f20f0dd18c1372474822af81d5ba581b156c2a08b99b4ab188dd65267043d4cc48c840954834a5899f8bcac39da886792,0x3905e02201ed31ca8fa8e5e17e4b1ea8699f95392c8bc99c8408dd86e8378197af79267048357621f24013d2e55e55074d64cc3811c517420f,
  0x40199c83879286e5d648379121fa0867039635e1c53812e56d562d5074d65e520f27e18c13d1371971e820c1e43988bc8402203a168e4cc8a48907076b72f61cc31c1ed,0x4834016b79597916d668666f39885c35e31b13722058027e1cc1971e462d5e520f21f38131c,0x68e3a121f1e81748388dd7074cc43d2e51c512240189082e71b5e539827e31c381721a518377ad7597916e835e1e41372201cc18c19713d20f,0x6d66861222201cc99089070740139831c86e51739781d1c53812e562d7926d55074d6233a8faa188683863a20f17435e27e1370ca18c13d1971e421f4cc,0x5804822474132af16362c36b29e10f2270c00dd0ca0c321f1741220ee13d13727e35e19718c2331cc2201e46b7,0x4011ed36b24039092188c83872e69c5bb71a5354962bf1a61631971cc45e22039831c27ea248f958035e13d22d7af21f22720f0c310f,0x2fbb29abaa3f56b45e27e54a35eb56a37919921bb4b9cb339ddb71ba0b86b49ae2b2ab16b03a808f240139831c5808b236b18148322d21f22729e20f197220,0x44635e12220f21f6853612af38150741389185d81d62d4829f28b12471370c00c317410f19713d39831c2f636b29e62c1cc27e22722022d,
  0x79241362d29e1a636b2bf1371ed81d7856523613819216705365074825bf6c262f4cc0c310f18c12268522727e1cc2202af247,0x79122092179244662c1cc27e2f636b35e13741370768522720f21f29e3612472af3814825078b285d670,0x3977a38b17af9c562d6705075d53ff63699f9715a548359a38120f0f30c00c310f16313718c1cc12229e22089085c36b2af70768558035e27e247227,0x6529534465764d320c4cc4d66367e45e153666f891a6b9f27af3af1a63612f62275074403973ff81d8b185d62d5d5381,0x67079236168631c86e71b9ed5073983813aa4464673af39035948343d3ff48779152d5364fa4cc8b19da8dd6525d54d3,0x8dd50774043d3814ccb0dab8b19bb7badba9a81bbbbbaba7b97b1ea7c9f2b1da1288b5369e789181d4fa6366528b15a6670792686aa2a8fa61a8aa0894f70f,0x5357914962bf40139892da36a118f25341e413d5e09a0919b57b1caa9a8f9238dc71b5854cc2204871ed1cc9687fd72e69c8417775b459a2f61a621f1e831c,0x4405075d539631b4005d64832e686e27e1812e51c522720f36129e41385d9f2abba7ea6b9ed8b16362137897af58038163a74f6fd6bc66f35e1741631a618c13d1cc1971e42402bf220,
  0x361b19af181d45e20f4018a4a6885d31c39841386e62d2274464837af58521f35e2e67892fb29e3963818b185c65f31b3ff5d6670400507580,0x62c45e1815d658058aaa98b183858548313d13722027e35e1cc1e462d44640139831c29e20f38136121f227,0x70758035e56baf18f96b87b38a382e71b3814018a467062cb19792a2391950739831c1cc2fb29e2207ad7218b17598386864d31e422727e,0x1c50f30ee0c00ca0c348721f17410f13719718c13d1811221cc1e468622022727e29e35e40139831c,0x86eb025345e168553569c496a598417af68e2bf46d3a11a64826e8af1b5cb1eb048f056b27e35e22716322024720f1cc4132af0a20dd0c00c30ca19718c13721f13d43f1220ee0f3,0x1bd05102702b03a04704403108018c1372201cc19713d31c1e420f17407d0a20f30c04822261330c30dd16312235e2af27e24721f0ee10f,0x5084732a61cf08d04f0c61320da0bf01a02203a03105104402d0270470791000c318c1bd20b2762502963761842202dc1cc4661eb404381,0xa222215a0d30c61d413204709f0c53a325215919613c13f1d00fe33a382422a533bd2f90d00b40f61eb2ee64968d5e46e25442740951330dc5e51ff11b2b13eb3682ec2702270f103e0250b60912030e71cf38430f,
  0x1eb11007607f3180e117a10b0a84543dc1ca3997af6324cc0d407405505908007904702702502301f03a02d03e1151cf7d06800dd116ae7b3bb3caf1a7296282f5e5b6baeba8b9e2a6089b1ff2d22b820418517815a09105d,0x2ee40b24a52410b3990d417a0f60a83a438329a2213311316105f62d03f967b6b555f3862531bf1ce1ca1ff1eb5145976307132c23dc318,0xb40f61055243310da0e12cf0f11100a80d431857b5144413cf10b9658ef63059870d4e324a17a,0x5701020d20315801220ee16d43b24735e4822af0bd14b5c323720f27e7af53b1fa1394cc1e83409e697a8385fe5f547514f0470c70c003502001301a01d01602501f0230270d40b4091,0x2af63035b2471e88b783816c13d07d14b23749d3401390b41eb1c12c41fa0a611108e0350a20dd0c78b1698570672a8fb63bbab9eb91aa4a94b62b00aa38d00d21480bd1021f816d,0x10007f04702702301f01a0571aa14806104a03302802b08005d05103519713d1e41e37af53343b31c0bd1c10c71c216f4412df2bd16d1eb1f82472af,0x58027e1e862c1220ee0dd3c4af162d20f67454699f9158b085c33e1162702d25cf4cc3761f92453995e553899c8377e424a10b0a215a35e1ff,0x6744811841eb6814cc2ae2501f908b05c04904007c07f0a227e35e20f10b39924a3342450801160c01220ee1ff1000dd,
  0x74c4523985d640039648331b3526418807d5adc6854f76182ed2af83846061f3572471821d312a07d05402901501a02302001f02604703a0590492452901ff18507c04002d05c07f08b1511220c00b40ee1eb27e2ae,0x12a0ff35619c1c108f0ea08e0582af24719713d17d2401e48a382ea6e9195e07f57844f731c8386866417d564861f3984603576182ed1821d341e40145271b54c4aa,0x42a12d1e42ed47b64813d0d66b06853c12f04524d069342648f4822475cc9327476c24cc1ef12a1970931850cf04708f05807d06d08e0ea1e82af,0x27e48442635e0bc3c17f56b04b70ee1221e80c017b0c22170d509e17543729925f3d61ef0fc0931a64cc3091493925186417af2ed40c24912a08a10f062482,0x7a833822721913403c0422ed05b04807e05408f07130905909008a20f13e1e80aa09e27e0c01220ee12a,0xeb1bb4831e444e1c113d2cd1f710e38c60d9517c66795552af4822471060ce22735a3161c81c225d7963982ab31c23c1e019716f08e12007d0e40b21881b21271f1146183246219,0x5aa70f6ab5e060c6867303982ff39053d49e4362623c01bb21964040131c25d33249759028e1c848368a4d96db5e1a4699f7375f79467e55d54210eb19717b13d2b62cd7af7416031e408e,0x5d64832fb30b59132429e2271980b214516f1e41bb43224028e2ff1d221913d1c21972253c026231c40139837453d7e56ab60c49e6865aa,
  0x7af78953d49e36e878b1d4fa7c66aba179e060c65a7285f0590aaf60d72955572752f59f42130b1b228e98a54f41029e35a0fc0b21300e43a72cd13d3c00de198227219401398324,0x1c66f44fa7f07657426642ea58c2ff8ac8387555e060c4d85aa7c12e928e2273c021913030b0d80e41c819814221e,0x7316ab60c5904823c033342134c2f818728e40e2af2471f009c0e40b21303492ff7832e97af5e14d81e81c21b216f1f71281d21c81c62192272ea,0x30b4823dd45b50160c58d838b08a399dc8776853662993df8f673159042149944d6c7b4081678c9ae57d33828e3ef2af34c6ab9d25e06448e866c5912472193333c0,0x3491302f52cd1a130b4824cb2f82191981c21f72253744217e5685537ae25e07554673352272f12912af3c08c7abbaf8a7e29e24716f21e,0x92f6ab60c69d498b6c4fab4079c5e0a8f5aa26216f2cd7411c228e24e22768554fa087c182098a7e52af75a2471303743493c0,0x22587580177b7414e68382cd3c64bb3491462471c22276854823c05aa7e57856ab60c2af2624fa49853d53049e421,0x1c108e0a90e40b21301ec48d3250fc10e1451e83c01c26858747af6f465a59f7c466436e2ff1d221e3493df2f72d5a4f4823e02cd2472af,
  0x2271c10eb1c825728e3976407311e82f521933319713d0a92cd1f01e48b683960c7b15e64216a172548340e2b43c02af4cb2470e40b2,0xb20fc0e43df36736e12d13d1c11981972191e44014c64334cb9503582278a482e3c091a8a383839831c30b,0x2fbb7a60d55539f2193a640168655d1b22af2b624768a1530840e31c125d40052e6ab60c7e55f224008e1e43371bb1811a414c5ff3982b031c2fe2271f709c08510c0eb1c216f0e419713d0b2130,0x53d49e2af26210e4cb2470a91282e92b012d1420933772274000de0b20a31c10eb3321e41bb2fe4972f825d40139855d31c1c83951ec13d1c216f1070bc0e419717b172219,0x20b3c183b5543352621bd0a91621341ba39224914c2cc27a5ff2550e30d70d507e1b205909c0de0a321908408e0a009308516f0b21070e42472af,0x39631b5b739f33819718517d13d2684c06005d54f73b536d1e404b08509313e07e0510d50e30bc0e40b209e0fc1c712d20b28e3d92dc28d2cd7af6b04b642636e3492271bd1341c8249219,0x7bc9038105ac51e4482d65ea67a77b7e58eda4a97780cb44add70453e80f4b65c06b06f86677af686a5199f8e9a2da0b9e58735684f93b057e3964f84263b539f,0x852af0b50c61724f93986f74833702620fc2470e62e90a930113d1e418331c19714c1321fc6f86673b52191f35ab3ac1d43965d45ac6f99037af68842631b2412d644849f8a382e8a47e553e68a3e128c48651e,
  0x3330fa09e0840591c81c21830e00b205604606906d0582af5280475636cc4831e4a545888a461389668a75771b31c39f48224743a21907d0a00a90ff0d80c6134,0x2c52638602ba13e0d21cd12a0c408a04b03f03905804716f33343a08e05b0975543c14263ee2a205a07114c2f521928e1820bc1d30b20590e40ff0fa0d5,0x4b14524925926477af2af24716f83e6562b02c58f46876572975e055d2ce83871035a26b0f908f1301c108e0590c40d52ed2271be12a0fd1930ff,0x88d925592734a5192fa8aa5c8ac70f9ed92e5a66862975237e54fa4c39b08438386484ee647a8fb1e8687af4112272b02c543649255d,0x76b9d49745e0aeab0faa4a8db1e981868aa3a518f48ac6f288db4eaccac4af1a8f9528db85f65731c70f59255d5a67e569d68683873468c925,0x55d5e092f7e775f69d8f470f9ed9d476ba8a88db87b1ea519528db85f5a668c6575926867e5,0x83045271ba8fb1e8a382e8684fa4c38a476b5926b6a6c52368968748b5e068655d,0xb0d9ed951a3f9b24c376b8386ef2b04b15ed2275e0a9d86855d2972ce2c559271b65797245240139831c5372fe,
  0xa089d486831c5927346863968f483e6575d531b2ed1e421621d4442fe2272976ef2632832ce2b02fb3972c54834c34b155d,0xa6395b7e5641a8f7ae2973035374692fe6872ed4c35a66866487f559c7af4e571b55d2b02271cd26340131c2c5398657a08,0x22721d1e840139831c2976487e555d5372ed29f30368b65751f754a8fa086875232b0b1e7af2fe59c778,0x7f57892e81f716f65676b12a1cd1c21979512b045e65755d2ed2971e4227,0x2af2ff2471300840eb2971cd1c10c40f910e12a16f1f713d1811971e41c21bb1a44fa4673282ba5e02fe5a668655d40139865631c2ed4312272b0,0x8687835922c526373049734c6855f733225d64765745247d83c5e129721d08e13d1e47316564013c03330c42af2471cd,0x7f54cb1cd1c113d2e86470c412a1e81c24825998e77afa7d99f6642ed225ab99d46f42ff2473c042134c838656ad77306ab6484973321d213025d2c52972632af732685,0x45220b9cf4853092271f21932dc05905407d95ea0665664855d24708419c0c408e08a0eb12a13d1c11971cd4cb95071b2972ed3c0,
  0x7bd7fe9367845d44523904832ce08e87a45819c09255e6b07224f88297e564825618329b17f22312b05805909e07e08a0f90c41bd12a2ed4022dc20b2cc599656,0x9e426b567305544972cc1830ff1c112b4a54fa5821e808f08e07e08a1e4a657df2af2472ed1d318212e09212a3902832277fe2ce26b39631b4834674584ee4524f77bb53c5d4,0x2e86487f56862ed1d34a4a8fadc9187677844ed76b592838656884adea3db608804f71851230c404707e07d05908f09209e13e,0x4523977e89d459271a665a8f83880f6568f88685ab4f926a7676f89306672e81830ff2632ed4262410c41cd13207d18517d13d12a1d31971e4,0x5d57e54383b091d39748351f9297678b971180c656af39a39244f87f5b1eb0a6485264b61d438f42675e6f76b03011832412835e84f945232826a2ba,0x95e4b651f4f980f6f868b66799f99e8819889a39248268a431c2ba8836487e55ac4f86f97af6563017f56b05e82ed3964836f7526426397328,0x2ba83139832831c4014264f8aa4b1fb8eb58addad780f8a480c656a6eb4ca8fa089247f57e55264f964895e6f86865e86b0667,0x68665777882e59c99e9198a38504e53981ad1cd28339783864d4f82c529721613d1d44524b66f7301197183a086f86676656565ab1e42ed31c5268106f988371b6b05e85ac4263282ba401,
  0x40012a1836574f91d48387f53011cd13d1321971932161e429780c7afa8fa5f7e54f831c51f2ed39871ba6e5ab6488f468695e,0x1e82838684ff71b55445240139831c6865d80390382af24703a08a18505111007d08e03104205965729705404708f0580c60c413212a13d1971831e45264262ba2ed,0x1e455e2102cc82e71b6655ab4264ad51f9826414c46204251c283816f1e8a0539831c1973903cc24017099fa6e7f52ed7d69d474556d21a169158,0x39068e4c48e764195b6204ec3a117012a13d3972103094013983cc0ff6b024719c0c90a216915831c19716f1831c21ad1e41bb4834252ed56d4c9,0x59e87295e6065bc5d26a5607648b0aa0d4a91750ff0580dd0a20c96204cb3cc4351e41c11831974871ad4262cc16f7f57d668556d2ed9215d86b08687f34ff4d024708e12a16913d,0xe00a216f12c4664523d617514d21c1001451f13658a72cc3a124b15821a12a1c21843763315a968b63880b7e58e79986d951f2ed2102174264501831c15cb8da7f47456b06074cb648,0xfa4253310a206d0e00dd13d37621a158527a75ae971ea7bac54903a94261997441971842b324c5e54662833902cc2543c15548683a124014112a100,0x3314518126854521832af247648a089e54b795e48299f94c8d69227f57e54f87233c168b7af51f4bf0dd1580a20ff19713dbae68657a31c21a2ed1e412a0fa110,
  0x19713d12f0ff0fa0dd15833118342521a5a94f67e58386ad4d045212a1104824262af2478857f56855e52ed,0x5d531b9c09769668a382e7af39828345217b1493b24f740131c28c2eb36d25f19717d1e40dd12d12c1d310046625918409307d0800a22ed13d12f12a,0x4db4d760f4a055c92164131b5e12ed4834da8ff7afa95a8f8aca0880065875e59d29811414d19717d3ff41513d7f597c8805876da6484f74d82e918437654c4aa4604521c62ea1d312a0a41000fb12f17b,0xa8f4a24f77f388078459229828354c4aa6ad45241e36e5d455c7f541c8ac79a65859d45a390ada9759218ff6e96485a03e131b2ed3967af5e1483,0x71b60980073f6586ada7bb0b8a48a382e880919baab1dad8a8f8ac78431c4a245236d23829841e59d7368685923424f7,0x49a3a16840aa0a210014d12318218419717d2f846631c13d12a4004151d324031b1e41e83763984013b345a4f7,0x1000dd39713d12e19718417d1e440183839837645c71b919a5a99ca088be4f77845e531c4661d33712c1,0x19717d6486196413984601d324028371a68441e8387d74aa45240131c1e41824822ed2af1e83a168e5c44f73f624712a0a2,
  0x128587a6e7f56da64895e8aba8fb1d8ac885784a8e99c8806fa4f74d82e918437654c8375e54aa4604521c64512ea1d312a18213d,0x6417f564878488095ea5537648274d99f7af6854603a11002474f72af2ed2f50931281841d312a,0x26f5e08ac3768386854603a17af3df2f745217c12d0fc18412a1d32af4824662ed6485e54f7247,0xaa08009319717d13d12e0a40a20a71000dd12d12a17c1841d321e2af3df3762f72ed44d5a07797846594f7339247,0x1c216f16a4019218a472f39831212f2ed5478d54839028386487e56c827f12a08e19718913d31c39631b1e419c1000dd15e4661100a208f05d0930aa,0x1e41c1283b98885837b075d68da6464cb1100dd5e595168558e1c22af3f58383125f6793648a4fa829f37f47b872f2ed16f21046645224721a12a7af5e13a11840a213d27f,0x40131c1c219757854737664848318445224068e3a1af16c05926457e586857233131216f12a1001e428351758e4cb21a13d1c12ed,0x8967e24827b57af5e143e33127f08e2de35a1840dd0a210012a1102ed16f16a4144013988a431c3121e412f1975779028377e56485e513d1c2,
  0x3973767af31b6484875d4786a087f582d3906411e43ff8969f99d49c333124018411008e15e12a2de2af2471c26715634d06475921e82ed,0x8f05468524710008019c07d08e0dd0a21c115e13d12a1e445271b40131c2de1c219716f1e848746b33178654851f2ed,0x930e61842591b512d7d73d208e0fb0ff11017b08f08005d4826b05281e83694874264527865542f22cc46612a1000a22af2473090dd,0x2270fd25445213e1a30e01584847f542b2ed08a12a0d207d04706c08005d05808e0b50de0a30930a208f100,0x2ed45113e09e0d50e05274907f34523a92ce25422751817e0fd1a324912a,0x930aa0701261d312005905d05808a09e0800d50a20d23a90e00dd1a313e12a21a254,0x4c03394822724524d02f72021b334f4b58846b064e21c2af247a837af68c897a479d499f7e55241e40a407d2182497f568d51839b2501eb14d27a2ed47b2271ba0d505412a0dd42640518504705805b05908005a06205d,0x2a938b3024b44b534fa4f6481f14261851831eb247272366b827f54822ed2af339,
  0x7537af78e5b650f4ed7f55d65243e418312a18514d1f11eb1b31d52a97e575280858d6854b44a03664a12f733945b4e64c077b5ab66564834f2af2472ed3df302,0x6b03d748374655e51639631b2f81831b34b54263c134f21c18568c7e55d54384521eb28350f64847b4ed8057f5524,0x95ea0871b6484417f56864b55eb6b07e555a67f68b51f4013987af6658af8365ab52431c2ed1b31eb1851e431742634f2832f845248386852a,0x3df4526862023e23e41858df5ab1b319731b8045d41e44261eb3984b451f4015eb31c2ed4b652434f8ca6b07e579d68b2f8,0x28c6865243e233936d4013982ed31c1e41eb20265b4e72722994db76663c48345245b4a24e68684c0516283,0x4411471e3197202a2b4da4c03e12151eb4a17f571b59b40139833990464831c2992725242ed36781136d,0x22f1d51b32991f434f1f11ad40139831c64c686747868af2af13c179d5cc4b72ed3e448355e7f542632775e6b01851eb,0xaab87798e9f79177f53e23c14264b595e55a401a8a7476b09a69b488479d6484b739831c55e8c083872683a6865ec1ebaa5a8c51f2ed44122f,
  0x9197475bcaf19ec8a482e77b3dfa5159b4a128c38b4b440131c2ed30271b4e64fb39845b95e68634f4264b555e6484b75aea6e98e91787665b7f555a70c6b07ff93c838877,0x7c9af1b5f87077b55ab564b5a8a68634f2aa33945b4a06b082e70c919b388a383877a74655e31c4268a44fb4b795e87671b65b5ae4e7648,0x40f4b57e54413e27f54f89178382998c08f66eb6482eb2f73672ed45b6655ab31c28c34f3c13df40147839847a4264a04b78a465b,0x95e5c950c6866957c964845b4013984f8a929e59e1a25a8a9aa96b9bbac48f68386eb6b031c2ed29947834f3df3c13e04264417e58097f54b5,0x4b76302d62a932a6864b477b5c82ed5c94786959aa9e44f831c7e52aa4013986483df34f4416024c071b4b58a47f56b0426,0x4013984a05698a382e71b3f73df68631caca3e22a94417e54b5426ab091780c6b0a8c79d5cc68b3e051f2992ed4b44a1367,0x4b79a1b425166885d683a483ac55ec55a55e67fac26b07268386484b41f11eb2994262ed,0x8045ab45b1eb6eb4263025ae4b42994fb1e43e44b534f1f12ed,
  0x3df9d48f65ab36734f29942655e7716b04013985ec4b431c4521f11b31d81e41eb1d5,0x72571b64840e34f1f012a14d7f54b41f11831971ad2ed31c40d40167f6866b032742618513d1b31eb1e4,0xb57f55646854bc12d2af0e61231284012ed2474ec4000aa10c12a18513d1b31971eb1e41f042640e4b439831c,0x39899e8e764134f31c4264b555a6b02ed648a8f9ebb0aa7f8ac9b58a499f95e6aa5e17af8159ee7f57006864b41eb1b32cc39028337925044424d13d101054082,0x4b57c368639868d7a531c40171b4267008158a44ae6b06487f5554379,0x4414fc3c118345216208a07e1201b91b34cb1c16481eb12a08e0d50731971e81e42ed31c2cc34f3983794264015538a46b055a71ba5082e68d4b5,0x36e24963058f28d4333581b37e57896d92172be49830934f63f4b53c122729e0fc3d61f117513e2dd44109e19c0ff1eb093183,0x4bc2cb0a71832b634f4524b75fb3ce0ff17b12a29225039213e09e1b30cf0d519c1751883b222712d1c71eb249,
  0x5545e67b147f6417af7255e14b54844264022ed1f040e45234f37c4552cc2500f71c10ff16f2c14b43241eb09322712a1b5,0xff1454b445242647f84468b51f4b54412df1e825d16f1c218321763f2501752f88386b01eb1c12ed12a1b3,0x64751a7af5e14d564895e68d5244060b51c11c216f2c12500aa08e2ed2490de0d54263c113e0a312a4523241eb09e0bc,0xaa0590820b50bc05808a0931eb12a6d95928684525244cb2177af6481c109e1c23262ed16f13e08e0d54b54261b3,0x6484822ed12a0d52b324c31c1e62af2492471991971413a94b4af439631b30913e09e1b32546b02501eb1a30e008f05907e08e,0x8ac8385274906b05e0648a4f9a495e2cc2ed254484402,0x97b8ac9f86856414b55e055a5539a46b07b068d34f2542cc4844262ed2af3a952749055e,0x8aca8fa6e4b57f5426af16855544846b095e8a56485bc2ed2af2cc3a95534905e0527,
  0x8e05841e45242e2752471eb05407d08a09e1a31b355442655e8384906b02af2542ed2cc34f3a94848a59fa7f568d5274b5,0x25022346029b18264895e8804f72f50a707305408409e22705908a0fa2af2471d319717d13d1833f855e4264b57236547f57466302ed25612a07d05808f34f1b31eb0ff,0x1c205a0620bc18205912007d08f05405607305804715e2ed1c112a08e05b1eb0b017f1d3223,0x68e8d43588024eb3543e32f52ce2391e83c02cb14014d2262552ed64891a8382f81980d71334524245194fa46729e0a21062271e06285e564627a12a0dd1ba0ce047054,0x1f20fc34c2dc20b0aa09c1622f50a222617c1071400a71332092b01ba0930dd25512a22791a5e527a2ed1983583c02ce4524eb68e,0xa20a70fc12d21e4523d83b32ce2090dd1334fa4b112a43434c4214336bb6226fb8ce7f566956e3c035891a5e58374c82ed20b1bd1f21982f52dc29e227,0x5aa68c8687e51972ff4833536636484241612103b62d522528b1d228321a4521e42081320690a73e33c036e1981ba0aa27a2ed0fb17b12a08a09c0bc2270dd0a21bd,0x9c0930fb45913008f20025914625a14708219a7ce6483c07f56865281850dd12a0a212314d15d2011f16f76f459e4a03672ff2eb30121c19713d21a1d245235340139831c225,
  0x7036844832831e440139831c37b8318116785d630864838f2ed5e538c1472ab3164826456794d09d47af2474522af0ce23c1e048c47d21a12a07d08f0932251d20dd0a211813018509c,0x5e54018381851472831e439890186881170b31c679645797a088a47e568c4526471e068631639648331b3e451f4002ab38c23c2ed6489aa,0x38f12a18513d1971e49b4aa4796919a50a929aaa6e71b68b8a495e8de7e57972ed1e031699b99c83831c2ab23c40138c6795e539883779570b686648,0x2103162ab71b38c40139868631c23c8386481e018513d1e421a2ed4ed7028b08315037e530839637b3e431b7afb0aaa4aa3678,0x3de2ed31c45951f68b55d5e987132928314729221b0932af24747d0801060dd0ce12a13d1971851e41e08958277962102ab23c316401398af1a8fa268a47e5,0x5694a387665b4e777a8d586899f9146dc4db6474524a2ac58113d14ed5d64a47af48331b3b63963ad36d3170f713d1971851e47e555d40139831c2fe,0xdd48c2102af6012470aa1971e427f6483d140139831c2ed18513d12a2b47b132a39636d3ad2fe68c8687e55d555d9d480081165859d4527af3e2,0x80e48c7e54d84522ea1c65e52e91071422f819b21a0dd19751f3988a464855d31c2ed2fe13d21012a0a21851e4,
  0x83829920065b77a4a21f11d545299f6457e57af4d064e21c17c21068548255d2fe2af2ed2471850f70dd12a12821a1c6,0xbb9b84a92a8e99c9aa8375e52f81471851d57f57e52fe4824a03e13022992ed1f12002af2474523b655d529685,0x80451b72571a68495e83855d6485d613d2b47af8118057b188d6470dd1f00a214612d21012a12c1471852472ed2af2f82fe8375e5,0x5e5a517e568b6861479016483967af31b2fe38f0dd13d12a1972ed1851e47258b683971b55d40e45540139831c4521f0,0x4017af39831c2ff1e439631b4823d19217e53749048be2af27f2259318b16852471d20aa0fb0a21973c02925968389d98044e148321b13d1470dd10c12a,0x71b9d3b71af1934919ba6b90b72b1eb19a509d43746642ffa8f8387a38b16484834523d12af59224712a0aa1305314953ff1d232d2bb1e439831c2253c0a41a0882e5aa401,0x3744826854d08383c02af2471f008213012812d65a59f2ed14d64812a1850fc09319731c2251d22692ff13d452,0x8386481e810108f18605405d08013d09307d0a20dd0aa08209c2af4822ed14712a185247225,
  0xb56ac55d488968e4838685d68c74523c09d49ba6845b36457af9b699f6475e130513d10118660ca168386ab6485e5500814,0x6466ab6471e87f530479aa9a9ba3905d599b99f7af5206415d648340066073767d8c76482ed34c4cd83775e60c4212a05e539631b3c03a1,0x5d66415b270e99c8e771a67c2ed83875e66a37822b1e491971b3c04517af83764742134c84e5616ab7e775f68660c31c4525e55e1646,0x2a137866a22b42134c9f92ed71a83852030548370e67c99c6485425e06ab60c7355e58897f57375008372403c0390,0x48342464867d7af7f548ca404cd75ea8f6ab60c4432a017013d1973781e82ed1861e440139831c45122b2a12403054003c034c3908c783779a66a,0x90b8b05137af6475922a021a2ed3903047f564839648c4216ab60c5d5a4064141934c424b1e3c0660a8f5e1397483517,0x9f95b32a137866a5e034c50030522b4247f53906ab60c5b25177358e783895d6412ed1863c039831c3042a045248c,0x5d63c04833ff10168e55d3a11700a213d12a0dd1e81971866ab60c5b33058658a382e5e05b242134c21a22b2ed2a1240,
  0x7d35159268e452a4f4823791971e41702ed4017af78f5e555d39831c13d05d18612a0800a22af2a02471010dd483,0x7afaff9d499f74e68cb108cd868a179ffafc8b18575d34c53151b921019c12008e60c52834c2ed3c022619821a1331e82272f209722c0a20dd2ff3332251d21300fa08a12a05905d08007d,0xba69529fe8dba2e8d19217f38b24c531534cb8aa76b7589a96d5e15d35aa621868b657be74e6ab9d39918b17d868c647719a168679d499f8577e57af,0xb4867660ca43afca179ff8c773c7e24527be5e189aa9e948aa499fb89b74b56a649ba5aa75b4c55d368c6476ab7f37d874ea169fe9217af9918b28687e56c8621,0x120838a8e8375e5a07b0aaf199c8da6453150a21c12796212da74e8a19216489fea6995e9504cb4c52ed3c01b912a47f8686ab60c5d3,0x38c7977af2ab3161e023c4528da6785e55d34cb2ed1c247f3d190f7e533212a1062270ce08408a05d0801301b927927f2fe55d16f08e19c1200a20dd,0x10e1c12ed8b144e29ea08b81a48989a4da1a8fa2cb1e83333162ab23c1e048708e0a20ce1c27e56738bd90f89a7f55e533249725d16f0dd1065d26785d34cb12a,0x5d3c02b02ce5d3452a086456fc55d0dd3232b508a0800840a208e89582779638c23c1e00ce1061f712a1c216f2ed227,
  0x29221b12d33321744f3d13102fe3e14915d76c88a1a8fa52a027e56876ea5d39fe9cf92136d2b019c09317c1071f025f25d0bc0840dd0a207105d08a,0x16f86d2f52171e84a27194cb4521070930fb1c11c22fe7af5e17305d347f3dea856484972ed08e27f08a17b12a0dd21033225d21a7f57e56d355d3a60a222721b,0x95e6481ec12d86d3d1497993b56a089fe9218b26c82f527f2174a27af4cb45210716f12a1c22ed25d8b17195e15d373055d3322fe,0x12a16f1751c236e3d144b5f77f23d65e07e233225d45a3656ea5a0602a6e993921aaeaada8fab1a5ba3a2989fe8a18387f55255ec2ed55db0a95e648a97a5c,0x9466485d325da01994993a5ea557a751a68e59283864548c4524513320dd0aa0de0a33a721a5e555d3240a21c112a0bc,0x8b18686d92171c216f1f729e41d3ba3432c94cb5502fe1e82c13331c110e0aa08e4520de2ed3242b00a308a1070dd0bc12a55d6485d3,0x1d214913009c4065f73c008208419c0fb08005d0aa0de0dd0a30a208a08e0931c216f2391de1c11751070a712a2176388386616d955d8b1868,0x1f008219c0713c01c10aa08e0a33a70de05908a17b13012a08005d09308409c0a20bc,
  0x1e413d1991971e61412af24707d5205e592158255d1e808f2542661a31330dd0a212a0e034c3c022317f07105905d08008e,0x2b324c39831c5e12ed1411e6685ae6a8f9ef5952af24712a0a2527ae29cf8b149022782d48355d2fb2b045e0e00dd1971e413d1a3254442,0x842fe25695e7e599f9707af64855d12a0fa06d0540dd1e81c208f08e04e05d0803c02af25407d0e008a0a21a313d,0x1e56b05ac2414f936f17c4261581d40c635316130147b1321b70a205108f05a06505604717f29b12a0dd05404e06d07d05d059080,0x1d307117536c1d40e91580e003f05b0590540510690800931bd2ed4266483d50aa05d0d73c139a0470dd1850a20c60cf0fc14012a132353,0x12d59d5a04a080a2f72981752ed0e621745229936d44b3d60933018716f734445913221b0dd15e12a21a1d426a0c60a205d062,0xb1d7889cb81074542b48c0e004704205d05b0710800620580930b51833010ff0c61d40dd0aa0a20fc12d16113212a,0x590511300fd0d208e1001841831105d34cb7af6754b71c10ff2c01a808605803804103903f05404603105b06205d09304204708007d08f0c60dd2410e04251a31d4158301254132,
  0x2dc27c05102d04e1301972253b032c40139831c1e413d5aa6645ac1323743011d22af2ff1d42470c607d0470590863c020b,0x6d29d892c8bca6a96295484065352183848395899f99e6a60912fd3c0a287af5844cc33b19713d2057f855d7644e22271b62bf19e1c41a610f0ae06702302e02d03f0321a30e005405116912a04e0290310c604703a0390861bd24113227c4262dc,0x4df45426d34e3a07af6af2fe1770840390530db0dd6d04dd2880a21da8d40e515805808005d05904703121106f0f407d09119e19713d2323c020c8c76164e249b4cc6d2653625962a329647f8b54954838,0x48891f68734e1972122051eb2fb31f48378776c828b7681376a3d34dc71b6af4413a096083864965331c2b04e2ae27e55f95d4a0872055d73822726d2ee2fe,0x9ba5f78425228a48357af71b8a382e7e56304dc3944834572ff1e42474975bd7523322af25d4d195f7f67d16856162ee4e24df4822863c00f42250f60db19f1b61eb227,0x2251eb39631b31f7376497af76c2322ee5bd73025d4979d64df45431c3c04574636f36165aa7d18a389282e63052271b9194e28a481f9647e5,0x1771e46d26af5ef7f873055d4e22fe0840911b62470f61982252ff3c03970f40db19f1431d21c413019731925113d2121eb25d2322ee4df,0x802272dc2050dd0a206705d0380582881d30590471b62490d54801bd13e09e07e05106d2ff1301eb0840910db0f6,
  0x3d12cc28523f1d70ff1c221118316f4302e016607d3975e554b34111f0dd2ef2af28f2473452812400a21971821e42ca1d313d05d0b305f0311c10911250c708e02402b02904e047059080,0x19713d212a9ca628eca004e04303963701e84872860910dd0a21c218316f8ac1662cc5543a168e88899f90888a71d7afa8fa28a0856c5b58da4cb4b74b65e508e4263077468386b958411f0ff2111c1,0x6f06a0a10d91351c1a727f88698e39629d8a69a3199f8639508b17af7473c108e0803684306853a12ec4822471660dd0a21e811f091,0x6f68dd9c96e1a8f8ac6347dd6a2b1e9577ec62565d50d71f89f5d16b0a6d7f15561ad2cc6ba4cc0f914e20f2af2472971cd1350ee1930c70c002a03104e0471661300ef46a4303f03c01c116f11f03907d06a08e08006f,0x1e81442cc17920e4df4545544cc9c69219537f23d61ef0be04804d0470c41220c71350f914e34d4b75401cd21629748362d1e41ad4014263983c131e20f0ee19731c13d56f7dd6255d189f6347f165dae98dd,0x48c3c16386e35f583f76d6d95544de2171e825c3ae5e54cc42632f3853110a227e2cc1225d20ee4370dd0c755e2ef28f3c71350c015820f,0x47f9d899c8dda1f74461c5e59838374263002ec17543758160661d5d27bf5ca3c14cc55496292aa087056b083f98f747aa7b32a7986d7f86682f520f1583ae63f4e035e42539d21727e,0x97d9059af8a0b015e0541af16067445f57bf7a29bc89a3002642cc8378dd6b098399c8385e53c12f8437426,
  0x5f57c76434ad7f81581e81ef3683df36c73a6b055b8dc5542ec437b7b9e196b9628377059d88dd6eb5e5a8eabc99c98b8f68a04264cc,0xb53b34b88b246d0a8f8535f55e02f51353682f811227e26432235e20f3c12064cc64a15811c1751e84253001ef2cc7466068387bf98f6b058142645b437,0xa8e99f8375e545434d1ef12c0dd1354b662c4de6e358083898f9959275d285c7f776e7466684b735e1583c17476f176f9c5a70b18aeca4d75885d6e428f4ceb348dcb1e89a4f36d06ca8dda8fa8da1c94f6e161d8ac8535e08e1807,0x3c134d2f817527d11c43755e838746bac9bb8dd93dba39bcb36b1ba676065f51138937bf97d991b5a9057a285d85b6b074462d5d320f1441352cc17920e1ea22a17c42644b3d64df7435e55544cca8f7f27e47af,0x1e920e13527e9b161e20a20f57f83878134d44c4e055643c55b6777bf85d74462da3bb5bb22af19c59bc99c8376f15d18f56b096c77b4c24262786068ad7434b75e53c1,0x4cc50f34d9c11757469957d374461c55e2f813517ca206d020f2c829939d44c42643c3e157f4b67bf6e56b04e027e5d37706068e185c7af4b735e44b4df4543d6,0x6d02c82d912d62c1222ef50f58028f27e1752784537455d242655e89f6e385da2a9fd5d162d4de0c711c1131e815820f0cf12c20a1ea17c3a18dd8385547434cc43734d2cc179135,0xcf63f25c27e2170dd0c70c01671350fc27d0ee11335e12220f6b089f5d36065d14b642612d1681581755806685d2,
  0xab1588dd6f64cc2c62cc1fb08740c0910ed1131350c00a20c70dd16842617512c12220a20f7f844b3d627e35e17c1120ee,0x35d2cc1350910fc17c1913a112d62c21727e1580cf20f0fb0b30a20c01220ee0dd0c7,0x9a85806b00dd0a535e1f608305d0a20930cf4262170ac0910c70c012227e0ee13520f,0xb199456c22ec24709127e58444935e2111e84cc3c12e08b15544fd2cc61b30728a05d0830a50a25a762c1580c70c00dd4261225e54b775962d2bc4b620f0ee,0x48382382d8c88cc7f89d7a8f9c29459d88a2a88b1e96294485c74635e13d0ee1220c019028a83875928662c4822471353686852ec2af44963b4fd4cc9068b161b,0x1221e831c3b73123f58b141b39082179326720f4cc62f5e10c005b05d2110c72470fa0b305207d08006f0a20910ee13d27e19728a1e4,0x4d12ee9ce63d41629d3fc42665c5a14e86ba55434f0f603902c03706303104802906b04747e0fa0ef04e04d05d09107d08028520f27e2110c706f0b30a20dd2471220ee0c0,0x649553657aa4833b69ad5b95960a3ca3097780c68db3196f952ab48cfb969997a26e29b39356b06cf68587bb828db85f8bb7e59e69c497a8f476c75269f3a048280d4263004b555a34f441809,
  0x4fe523a8a90d77f4dc68da516ba6861eb2cc2fc2972ee3003a046250d5534f434f4418d669f4b54824264b055455a64980c6e2685657,0x62b5a26e27e58a9b8bb78aa897d76c6496ed90568d4e077e5a42124002502ee34f23d3c12974387725726c04b54268d9b565404413004b74b0,0x38e4415542cc4264b58b88de6b0b2faa4a9495fa6fb068e44f878d5f346248332b4b479a6baa7a97d9f59058332e37f69b77e56573a04fe4e02ee23d3c121629734f4793002402fc29d390250,0x3c15527689b52406aa4b421621221d25030046c4fe6ba8ec6305544e03a02cc46279a65734f6b054350d9694ea2972fc29d3904f4426,0x9798a382e89f71b91993c7c968d5df6f64b580c7e54f855444168640a31c1e47185e84b42403283683002ba2502e81eb0ff14e1974261cd1c11ad34f55a6b055665d6bf7696496e25d976c69f4dc8f46575d134d13d21d297,0xf61f81350f91970d91831e413d2bd24021d2ec25021644a2971eb40134f3984b550d4263685534f87f85d162b6f6a9671b5df6b0657,0x4f487e70f5aa6ab65792183377f60ca51a45a08aeeac4b47b28a7990e6863a04013985bd31c6c89208bb8a47e55d03c03006ed4dfab354d7706e577859c4e56647af6ba5e14dd1e80c40ff0f9,0xb4d70f46234c39859c8ea8a382e8eb86a4e54df68677f4546e57706579ca7af99f8aa69f3d131c8bb7e55236c84215d040192191971b4166ba4fe3c04dd90e8a45aa,
  0x3d35d47376ba9516ed2325bd99f69f7704dd29739069967d32b3745d07e230054031b27f34c46231c4093c04544013983a06575e18a4a168f487e92182e7af4f44216ab68660c,0x4de40169b2ef39831c7f776e70f8fb686ad5afcac960c76f9ad72d6e464228f3b121d48348c5174df7af90c99f7ea4541482121e83002322252161e43c0297,0x6579b6a178f4a104532974836ab918ac560c7358e57688ba4247b66e328f4214de76d63ea297ef72c5e033023224034c3c040131c2ef3b1398,0x9528dbb56ab4a4f85f97ab61ad4a7394a7b78349e86f599f8c76688527af5e148c7e55bd2860da3fc6574245a14e85d00c723230035a6ba5e53c00f914e1e81cd1972402ef28f29734c330,0x4de3c05e143e34c4d148c37442142492576f6e48bba177ab9e84535aa4826e57b77706684dfa168527f77af76e6ab60c5de5d051d7e5833,0x5dd2862fc29d2ef3744534f45de7de76e8c75d04de6ba7e5b5676d75a4fe2af5bd3c08036e36579e699f97a5e13004166e566863d4df7f77787af6e442148259c4e529746248c8b042434c,0x7de8c75aa6e34de94c8d65d029748c6e7834aa46ba7aea087e56685bd29d2fc3742ef4084244532af3003c096f6e560c4df7af87b69f62eb568f48ea77068565734c4164829ab421,0xb7bb55a729e87f88826686562ba1c12972ef2af2fc3a0408b1d4248f47f776e4539ba60c6ab46230034c87b7ae52348b6ba6854fe3c048276d6574de5aa,
  0x4243743685e848252640a5df7af64a75268548c6f57de7b76687f8b85a7294ba79962ae4abda9f8d69d8a088257e56565d03c030075a,0x6ab6574212bd2472af63db2eb7ba729797f878359c4e529775248c99f68534c8346f6663643b1d9528dba9385fa179d89255dfa0864a4823c042440a3282ec368,0x8f48386572ff6f683766463d74368534d14e5d06562861f82325e554042121d1e70d92102251303682ec2bd2472972af4823c0,0x48c9df8c74e57af42413d0da0f91cd5d06851d254019d13087b60c5db51c4213a130021d2257438374826575e52973c02862322bd2af2472ff34d,0x9d89926d269e9627f86f66642ff1e42253902105265e89e834c42440a64a5176686563683002402e848c1e813014e28f1cd1c12ef4833c065d76d65739631bafe5d65bd400,0x8c75aa40a2bd99f8696574212ec4013983c075a42477859c5e169e4e531c70f6ab8b060c5df7e564a7ac75b686962a519d89797f87af2973683965d648c31b66465d7a4,0x21621059c4e531b44a65d69e5714c9a0848c2971cd2bd3743985aa36860c82e8347f871b40164a8f468665734c31c2ec3c04245df,0x7af5d01e77785da9964e56ba8a45e50d91c216a1971e440139831c1d213d1cd1e821639022548c64a2972103c05d53963682ec5172402bd,
  0x77086a9dfad96eda3897a5e5a8fb35a077afb1e99f6ba6645e1a8ea1d9e699c8f38377eb4d229771b31c3c01cd42448c4835d54001971e413d2161e759c4e5668a897785daa4590e8fc8b08a45d0,0x59c7af9d17785e14e58ea6ed99c70e8377f18f3a8f8ac6bab1ea8ea1db35ac59e69d68ab4df54d6e56645e5770,0x96160c8f46866576e18ac70fa51a0877f69f3985bd31cac6833b9bb8c9ca99f9208bb6e54dfa8f5d07607e57b73c0300a3859c7789578377ec6645e55e14e554d,0x6e19d16ba4168374fe7627e571b9618a382e3c04f49e36f087e8ac5e55d05aa60c6576ab68669f99ca17ad5b1eafca8eac4a51,0x70f6577af6863c031c3a0407a8ea7199c99a5234fe8ab6aba8fa1671b6ba60c5205e5837421401416,0x4094014543983a05e160c8a4a1787e99c8a3a8ea5d8ac82ea8f9b6abe9e371b4f483799f8f46ab7af6866575e5,0x69f95a7f1a8e99c5d46349514d26ba6ed2323c05bd99e99f7605d07706578376e586a4c929739032b3743008ac7af5e554039734c42140159c4e546239831c3a0,0x82e71b42159c7784e56e54dfa508f345483d99c8669098379d1ac4a91b4ba5199f70f31c4e05e56ff3e62122321e41e83002252162973d33c05d55bd397,
  0x2123006642ff1d1ad797d90569665643613d1e821d2322163902401f82973c042199c8f483782e65740134c39831c6864e03e6a5199f5bd4e559c5e59198ec71b,0xb16a44a50a8ea8d8aba499e3894520a17babb7daf1a8a6864624e040139899c82e9198a383871b31c2ba3a06ab9ea60c9555e88378b57615263c04215e587e6564f430034c232,0xa78a3e905a16a7ab84b92af1ac7a8e9b699c9ca8ab7625d06865e84e052634c5204f45995e06ab60c8a46566f087e5e583782579471b9199879e3a5da8d,0xacdb16a50af1a90a17b6ab2db7fb67afc9ea91960ca779e6ae0ab7ab45e0a8d9d1a0a97a8ab71b8a3837ad5ac8a8e99c82e9058b57f98ec5e55264e0a7a9a297da78a3e,0x1e82123d31e4ae4abd837794a78a3e2321bb22532831c3002ba3c06564013983a04215204e082ea8e99ca0a8ec5d052660c5e56ab97fa77a169a2ab7a909ea91971b,0x68e6e54df9df7435aa90e9ba94d5e1a9a8c752375b7e577859c7af5567704e56ab60c520b1270e837913a8e99c8ab6f65d651ca087698f479965d6575e542139e3c031b29716f1c2197,0x79a556ac58f47af5e165db1d9528db85f6f67e55bd3966849616a2a088c78ae66231b3a143ea5599f6572bd5d640044a5aa4833c05234df68e,0x5e52ff2321cd2bd3a13d37434004836ab60c4d25d668e65768442137434d3a03c06e54df79aaac9d58f47af69f454390572,
  0x71b7729198a399b82e68654042134c21d9f96f47438fd8f36644162973902812162402ff1cd2252121e434d40139831c8de4df99f8ec6e55aa83399c7af4e07625e58ea7705564548373c0,0x8a382e7436574166863745bd40176122534c2bd3a021d29739834d99c951a8e9ca9ba8f483883769f5563c031c2324215e554097971b,0x99f6863001c21971cd2ff1e814e2165bd3c034d2975565714e07434c92322409518c77375405e58375d61e41d221d225,0x66468ea5577f54021d4541d11e42ff4944e99d53a02322255d64ea6844f432b14e1cd1975e548313d1e82973008e42162403c051c4013983a165731c6866ba,0x1c21bb1d129723222568e5aa83871b5d07b25403c01d21cd2401e46576862ff4013a14e039831c21d300,0xa8fad76f46646569e697a7825993002ff1d21e81f834c6e36e06ab60c4de40139831c2ef6ff5bd2973c04244533e628f2321e413013d16f197,0x76e6ab60c5e86e183466876152676f6e44f44247b75e05997e56e334c3008387b276d6564de5d03c02e82ef28f,0x8f47a465da08a046f6657a0351c89951739e7af48c42439729714e16f1971e41bb2106e376d4de97a9e69ea65628f22539831c2ef2ba3002323c04214536ab60c5d07f776e5135e8,
  0x401a8fb1e7af8a382e39899e6e331c4544245564df7e58b074345348c34d6644de2ff28f1d21cd4839796f66ab60c65d99751c6575db,0x45374365776e8383c02326f65e0a5082e71b83468654042434c21021221d2402166642ff1cd1e42bd28f2ef4013984de31c,0x517a8f9a75401e42109798a47832bd28f6e776f6e460822597360c5aa34c23221d71b65776d82e2ef5bd29734d6e38a38384de31c3c0401398,0xdd31b4832973c069e71a6d25e51c10c70f96564242e80eb34c2ef28f1f813013d1c216f1cd1e81972322161e451754065d,0xa168696ab6566436d2979a729a27a68b57af6f65261e82403682169627f85d52ec3985e534c1f80f90c714e1e42976579b97615564cb5404011cd13d31c1c11972323c034d,0xd90c70c41cd16a2973c013d1301971e41c21bb3282ec2bd2256865e51d216f3a14217e56ab60c5df7ac9d8a2c85f9d09a39246f668e5d540a767ad768465d6564389627f875b5e15aa43e5428257af794,0x52394d6ab60c29c1301c13c01c22af6f45e54ab24734c0b316f40139831c2256c81d22ff0c40a20f90eb0da0d92971cd1976561e71e413d0dd,0x2162403303b114821219d14e1f813d2973686578f494d9216c83003d12fe4835df55d32b88e7e57ef40a27f0da0a20dd0b30c43a11300f91c21bb34c2ba0eb16f19739831c2251d22ff1e41cd3c0390,
  0x5991e70d95e58f36ff7f86852ec2971c16e34de55dbbabb8bb0bb5b9dac78345e83282fe4823a05dd6f683265662e2ba2af2ef45328f1cd2471c216f0da0dd0f90c714e0c41971481e4,0x6436246572fe7685df7c7b1e55d3977f863e40a74328f76f6e46687a114e1e44e04cb5e534d2971cd68376172a6561c119713d0c70f90dd,0x6ec656b1e69766d2121bb19d14e0da0d931c2e81e70dd0eb0f92fe13d1cd1c219716f1f829796255d39024021621d1e43003687f87e56575e5,0x21158485e6ba5331483c03b182589479434c0a228527f2251d213008e0d90c71c10da0c41f80dd5401e41bb16f2978a434d31c1cd19713d0f93a11d11c219d6976ec8aca8f6e155d59977d656,0x35a3682ec2161e413d1cd21d31c1972322124d25d64004dd5bd14e48269b3b128614809108e0a21c10c70dd0c41c216f1300f92ff2113a129722535f3003c05234fe5846ba7e568e,0x5401f80d91302afb46a4f29768534c4876f66579d88de4212473282ec3743685e848252640a5df3002ba14e0a109121d3c09217f865635a0f90c7,0x1351bd1ba19315805d08e1480dd0a20a11973c01cd13d0a60910d91f80f91c10c70da0c42af2472251d214e13021d232487,0xdd0a20c41ba4e027a47923e6574870c70f915820b3a15402dc3005e0aa052c6ba1351cd2975548376b055634d2cc7435e55b941621d1931e81bd42630a,
  0x12e1822ef28f13d19717d1e431c2ca73e34576d4de4584533002403902e712b2471d315506108014e1350c70910a236f0dd1584ad77c21d2cc2dc2971cd20b1bd0f90b30c4,0x1bb29c6b02e721416f6864ab5a81e44260ff1c21832af0920dd1971e840139831c41b39026713d12b2470b30a208e,0x12b1831ad1bb2cc29c5138c18386c84b79b8af1ad65a85e18b24f21e84581c21973d127fa8fa1396a7fe74655e6b042639026713d0ff2e79f6a98ac5a149215c760586f7e921431c1c10b30eb1e4,0x1c21e22bd2cc3b12852115e535f0c708e1c11ad0ff2af4261831e82470a212ba985e07fe9494ad1580dd0920b3,0x8b289f8e2b5696a8da9507fe4b755e7465d16d13004582853c10c70920ff60472a6b0ac0ad6a794cb1c227f21135f92186f8385842bd18312b,0x1c196a72aa997fe55b8daa0cb1aa79b2ba69a28b1e7a2604a08a07adfa8f9334cb0c70921e80dd14812b4b66b01583302113b17af69b99f8375e55844b74260a2,0x86f7f89d855414840139834d1971e436831c2ec13d2144582473002af53f28612b0910920a21831e80ff1f80dd0c72111c1,0x3682ec24009109213512b3302af5544d14583b16b0a4f8ec55e7467fe8384e02cc148247b15a729627f89d874770566e3c142648748272d86f4b7b19af6abf69b8b1,
  0x8012b06f0b307d0a20d90ff1c10a108e35a0c70910923682ec458426,0x6d03a16564e018221dacba8f9e86be98f6681e88f478497d905a7a9919376575d33683006ba4f747f5e589a85229799c9628377f87af0f90c71d31cd1550a204d09108007d08e092,0x8b150e29c0d21f828003104d04e0390a61c10ef8173c014809208e04705806108005d0910b30c73682ec4601d30dd0c41820f915514e3452ca34d3bb3a121d,0x45d2540e00d20340391d306017b3c03301eb0ef04e03702a0610801c11c216f0b308e05d05104d0dd0a20912ef28f0c71ba06f07d052047,0x370430912dc0bb1ba05108e0611bd0c73c080268d4eb27a2501e806303102703204702903904d04e0b30d20f065099f6af52455d4540f60e02541eb1a3,0x2321e83da4814562932273c010a05c04e09e9d713e2451354024844545cf7af5e75b94260910d507c0e50dc3682ec1841b442915c2ae25210002d01f02b031,0x1d43933da4264567176b06f751530155e3b85ac8107af4b617804703e05907705c06706e643a097f83202b855d3689805b02ec0911a01983c03a260c42134c31a10a2272ae2321e84542e1,0x98423139331a1e899682c5da1e7b569389d07af869b3d9629d87f88548457d493bae38c664343e5b151513b10a1c23ec99f7e55e175b5111730a10260510e219713d3bf1cb0e511003101d02402304705c33d2b80c6091,
  0x7af96a9627fe7f86a934b2ae09206602d04706705905c19236e32e22409318510a1151120c104807506e08e1570da0910d91c10ea1ac3bf13b15483837d231,0x3011cd31a2971731d40c41320c604706706e08e4583e768108409110a1570d91c216f2311c15c54f145f0a10922ae12b0da40a5f74817fe,0xdd1e70d91c20c939337d31a2311c115416f3bf5db51c9bf56d42339e26e28f5ceb2794084b76fb5282c6e4b26ac198d93fa27b6fa1b64289e8ec84560a5b88c58a87f771776e6827485625511ac13b23a1690a203207506e0da3282ba0c60c410a14e,0x13b26e3761572e14815055e51e810006e1733bf40a16b1ac0910dd1542ae1102100fa0e50a205d10a,0x5df50b48138a1e70d91103683312ec38923b4cb1c10da08e0803bf2940661730a23762ae2311840e51570911000dd10a1ac,0x83817308e09150b7af4cb0dd0a20cd1000e52e162919d11023b1e70d91845c6ab59215df6c83313682ec3894813d12ae27f,0xab1841005f67b88bf72f27f60b6814ac4813d12c73312ae1fb15708706e05c0800a208e0a10910da0d90e55c64cb10a1c10cd1735117e56ce46623b1101c238a,0x10a16b10018434b2c65e583760b5f61574ac3311100dd0a20874815756515514b36818458247af92185a7e56c85f43bf2ae0ab08e1c1,
  0x930820da0de0a306e0804812ae17b0e50910750a21c108e0ab13b3761848b14f546610008715711010a,0x956ae8907a1b78b64f52075c5e55e036a2541a33e53a12482ec2261330e00dd3792ef3ed37d0a21132711921462311857da3bf28f1bc2642107f84c03f226e1df0da05906c05c06e07508706608008209309108e,0xdd1a31570a20e009126d37d5455275516c99ed6ae81899c93a8c35e067e77364f5025e57c8490adb65e8876fb66975c93984578b60eaf1956ae8a3fa1b916837,0x4453bf2d342e7af9845e13d199f82a50537d56a6c841f75a4dd73b8558564b350227f0da08e07c2542452260dd0a21a30910e0157,0xd91e71c216f3a14ca55937a37d2311c126e4452750910dda0473b6a93a05e51bc2102d334b2451570da0a23bf,0x1fe26e7305cf3bf3321a90a225d37d3d19217af49c49759382a4b327f2310fa07508e0802454ca0da0910dd0d9,0x8007c15449c5583bf8ec7b95cf5793332310841a93720918b18067ee2450da0fa0dd0a2,0x6705d1e830660b8386cd4e022c0975e50dd0a24de2ef24534b48c3ee2a215709106607c080,
  0xda1ac1f01151172992d42440ac0f610a1f11eb1921471852ae1d515409304c05904708e07505d06706608007c0dd0a2091,0x78b95f5a37f668d5274fa4907e67879ed75d67e83870136a48150537d5513bf2ae1a306717315709111334a1fe0f61923931f15df515630b7bb68b2ca7282c65a9627177f869459f24436e1ac27131a5412e418510a1eb,0x3733933688c484567e89da08b52b1e82c71768266b8b38697f891c7af79b2ec5154b231a1eb5512482503bf52463193b8c68af8366ce6125e129e0e01a310a2271570f61e836a9388387b04674814905274fa,0x10a0f613b2482444909628ac7f86a36fd8134a63a925451579f71582b3fda0833c39331a3bf3682ec,0x2101ac1850a204706705906e0840fa1a907505c1c10a127537a2ae1eb08e06610a0e01570f6091,0x4814b39217af6504541d46812f437d03f08005d05c5e54723011c90c60470430590a20dd2ae14718510a0f83bf26e1ac2101ab418,0x6f98105584e05ac0910dd3a936a2e15277af4902544df4814545596121d45e57faa1b6812f437d1a326e3bf0e00c61322ae231,0x10a0e01326a36f71ac1a350551539186b23131a393717883682ba4ab698d6f98107c889d8c58b193a84b82c77364f33c8386f86676504f93bf36a3a92544904e05275585ac,
  0xfd0d21a20f602706605d0311850df08102303a02d04306303204c05c0470800910a21730dd0e03bf3a96a34a67f810a0c61322541ac1a3,0x2316927af4d12f34dca0895f7f65058365242863011eb2af4823c52470f60c63bf5ac48e28599f4f92b91850470380910d2,0x9628c5b418387cd84b93a81a9d89416b47f86916864836f73941e41500c60df0f61eb1a26f848e13223124737d3bf28680f6674822af4f9,0x2241250e51f534b25b1a515709105d02d02301f03a0310472110c60810f61a20df13d1971501326e27cd4dc2ee1e41d43bf39831c301a72bb3a4e99f962b949d898e91786984b1eb3914f9,0x2902601c02403102d09202c02202701a01f0230c613205d03a0590f62bf10f36423124822720f1eb0670470800911570dd0a20e527e0c06d83bfa248b183858b5801220ee1a512537d25b224,0x13514a8b17863b43933360e51031cb2ae426a74af16b04b75815c174776f5dc6e486c7aa6e68dc6817edb59b30b13af78fe87f84a7753c128f9cd8dd4cc2e1,0x2906705d04e05c04707e07c0590800910e51030dd15817310a4d462f6827a0b74bb1ae16e65157c07631cb3b43c14b74cc426,0x3dc1ca0dd0e15e53be3bb5156825984e331a77473d6a72c33458f75fc2ca26010a0a81733fe1d317a0a206e0580290260910e51cb07c04e,
  0x29e8b24f724507c06705905506e08005d05c0e10a817a2ae1550910dd0a259754e1ca10a1d30e531a3dc393,0x1220ee2a50c003b0ba11e0f516512a0d22db18b08805003302101401e01a02301f0da14a5f65cf55d3362451101eb1cb02702602904e06706e05c05504705905809107c05d0800e11d317a0a8,0x6a064808e0a2566a053ca3e92103408cb7e583470a8685e05af68961a1560dd0b91311ff4524a82701b81160e812a21a1c22ed28916f0b105402f07608803307d0500473cb2a51220ee0c0,0xaf15be79044193e7e555f37f4684287f56303ea2ed13a3f33801ff18b18f3551651eb0b10d207805707208e08f07605d0a214f0e812a0b91c21b8,0x15611e4712290ba0b12cf7d266613a6470d213112a1dd18f1651d61d91eb37f3c430d1ff55f3ea2d03552ed441,0x8e1c15323552d71d61650940b408b1bd6df2d01ff1eb1290540510330801b02295706fead081b7e547011e05d0960dd1360a20500470ba0d2,0x1802605c07c08c0b808007905d16b2287e568d2df1eb0c80dd18c2452101371c21bc16f0a202712210a0ee3c93812772ae20f1641190c001f01a01602f03b03105104508e0ba2af5e0250247136096047050,0xa088b174a4824e278652146e25e9216c27e38d762f8dd5f82af24a10b0dd0a2581a2d79e7149cc94e5e53627af4cc39924f09805d03102308410a1242a51430db05c02f01f012,
  0x3102f0270530b40e42884372052271eb0b204707f07d0800a20f41af0af1e424a19e31c71b40139925e4e25217af5f88b18d77e46864cc10b0982191ff1a7482,0x7166bd85f717aefb3a9128cc68e8477f57e53a11313c468294589d82c6b364861b3935152701c10f213b83799c95b8ab6415e531a17121a1c221016f0a205d02f0310510d20470300b10a618b2af24712a0c70af1ff1cb2ed40139831c33023419714813813d08901f027023,0x7f57af3934641803874521d911621a2103fba34aa6bb6a60bafa359db8628b02bd37e3802700b10dd10a13112a13b16f31a1c22a83471ff4283a16b361b7167e57176dd6d4,0x4b84521ff1f82d2837900a9499c91bafda0784d6b25e50dd18b0fa0c73301481162d13d13878bb9be7f54812ae15a12a0a264846416b21a2ed7904be3b927b131180,0x2d16481c33931b127f18b0f24be7cb71768236318033f15115a14810a0c72701f81160fa4812bd1ff13112a1562d22ae2ed,0x47c45248c48130021a0b10f20c71f80a6a8fb1e6c31d939372d71768251542769b31a1711ff0dd18b0a21481513b11310fa10a15612a15a,0x9fbb5eb1d8db8bb51f6415ee79852b49347c7f5ab29783fe8e68648822ac7e22fa2ed64839351531a7176c86827a0b21a9481eb23ad198c9e697ab73aed92189d82c76b7e589eb09a78a3e9478c27b75e05838988683006c151045227f180,0x19527f2ed6177f5798648a086cb300393910b3999f3fe43e7087af9218318e686471789eacfab38496c86823d151547c31a5ee52b641493,
  0x1807f52ed5334cb45247c1c112a0c731a5e08346483935ce7177b672c682515510af1a6ea0f1711e83b121a3301482ac1c2195,0xa948bb8db76b87d8c29d468c717682a8ea78a3e98d99c8ac89e5e0583b1daf57e585f9868688375e58986c17b76465101801c1195,0x5107b27502ed3006485205e151531a1e8a3ea8e5927b789e68289db8f82c7e591e68c5e5717a8fa578bb8db8ac81e76b83787d99c8c2898,0x51fa8f641a0868b3003935ee52b7987f549347c89d82c6176487e588295e8648378bb9438e6ac1a8e99ca94bbab83b7eb5098dab289e6cb5e551531a2ac2ed2fa,0xa8faa47e5a87a4cac19fcba5acf8acab4a0783185f8648e69528dbb509f4aa3a8ea21a849e699ca579858bb8377af8abaf099f89e98d97a96e8497085e531a52b6415ee,0x1f82ac1c21952ed7dc30039368b31a43e5e547c7176826177087af8498318aca8497a86499f99c8378bb8e6a079528dbb50a8f943a21a429f4,0x1e86487f589d82c9a989ea6e98db1dac18ab5152ac8377176822ed393a8e99c91087c83879883d64631a47c5e5a8d9d499b5e04611f8510,0x4512ac19539331a79891047c645617708848a229528db9f4afaaef9d485f98597989c71668c8de89ea0894386868e6897af5e13a17e56f67176825155101c21e84522bd16f,
  0x3fa6173a130016f12a83847c6f639331a9108374c71711955e55102ed6482ac7af1c239c2bd,0x48c1e831ab8dba8b665e076b59246121a1f812a18016f1607981711954521c27517e56c15102ed47c3a12ac,0x19c0a60a21c10dd0c710a13b39331a47c7f54c71717986482ed1e845221a1c22bd21016f12a1952ac1f8510,0x4122ac7f57088ac6411c216f1f812a2ae4524874813009ac6813307988ba2ed14808e0dd0c70a671751519547c3b182c69b5e510a0a22bd3d139331a,0x1ff21a81c5676b3a189e697ab14b96b6eb439f199d926afd9a595e99f74b5e17af9e86f57f478a6686485285061e851511606408e10a0c71712ed47c3302ac195,0x3f384c7ca4285e03c34af39331a51292118056048724217130013b5157af5e15281e80c71ff12a45268e8474814273692f23a12ae109,0x9e6b6ab64a4bba2af9ad3ad2a7ab05b70b5db79b66b9cb459d4a15b209a5a3ea78a609e9b0cb9abbab9fb77ac1b6dab4b74b3ea8d98d5283002fa31a,0xab38495e189d82c6485152ed2d15be52890599f92191b7f57af3c41ff2f23694523933fe31a7f3717b9cb70ad3a4bb43a7a97db7cb74ac198da789266825e09a597aa3e9d4a159e6a60,
  0x7810910a18b13b5150c70dd15112a2f236933f1e841a2650a22ed42d2d11ff52831a3003937178497af7246829a5,0x627b1d57c7563d072d6816468377097e169b0a22ed1db18e1dc7af1f80cb4744528684812bd2ae27f2360a614812a0cc07a08018b0c7,0x1f80a609b0cc0dd2351dc4812ed33018e6461480cb12a57c8593d05929d472d69baf67af7096813b12ae6275e5,0x3932353b110a09b0a20a60cb0c70dd4b938851f2ed57568b5091db2bd18e12a1f84811dc6c6b137af6816472ae,0x6481f816b1db18e1802bd2351dc89d8b182c8227f53880c709b0cc3303f114810a0cb12a3932ed4743fe7093b19ad92172da8fb11a0892b51531a171,0x3302ae08006109b1480dd0a20a60f20cb0c710a16b2bd3fa18e23512a1dc1f81db2ed39331a,0x20a36e16712d68119c20711d0b70c115a1490933301ff1480fb07606b0640a215b4811d912a2ae18b0c707808007a06109b,0x33f3300b14711f80a62ae2ed0c712a18b17b07805d0641498b169b5fa25f1511483b10fc0800930a2076,
  0x7608e0a30de0800a209312a0c70aa06b06205c06407815117b,0x3212192d82af2471ff09802403b0560a61b01f80fa3301361481a30e02e228424503f1bc0bb03408e1943b107c12a0c705402604706205c07806b07605d061064080,0x19713d1af1721e44013c439831c64048a2196446110d10df1e81091ff692685b82b56ae6706a2d6b348230c4283003a52471a22af28e48e,0x5801220ee18b1520c004707805408007d0993a10dd6f62841e42401a213624719730013d0a205d0330810af1af0ad0df0c7109,0x6d71f82101c234616f1c16445914cb27030c0dd1c814811646f3c35f136430021915a0470780800a237f1522ed9f05be6a458b30d20f18a45235e27e1ff12a0c70c01220ee18b,0x5f11f81161c22bd28ea60640af146539f3c468e3a17e58de90a8386b15044275901e84286445917065e12a44b85e51ff3008373642191c81310dd6d7,0x1cd0ee34024f68e6574cc3a13002970f902c02b12211f73920f0c016613606a03103b0470240330b41ff1eb0d203602f0271c108e0980a20a672a4cb46e0dd0c7116219364,0x10a10012a4521712a39112a718409d05c02d02301b0242e228447012b4cc25013620f1eb0c003b02f02c0b409803404703d03102702a07d05d0c41cd0ee0dd0c70f914f122219,
  0x5e5ae58856fab9395e8587db8376484cf22e1bc4141c227f2450a208e02708d0e73502ae48168121918410006805c04f02d04703a07c05909d7598386de12a122,0x44183882c37639331a3312503fd42c7f57e57497cf46652451551f2ed1711eb1c10a211018412a0dd1c2245,0x68d9bd84f6485655244672030e708d4bd4521e8360ace3c22ed24505902d09d08e39312a11a10a18416f2441711c21eb2df42c31a331250,0x12ab56b51942227a087857f53754fa84f3e52ed25078968d27336045229e1e80e7565,0x6143601d426a4520e705d04f04715f5cf6482ed68d9bd84f56527312a08d07c06808e0846df8381eb33225d19c09d08a2503bc6a85504bd2cb24511a0b6,0x3e85ac6f8adda2f4f94524cf86899f6f76466675e55cf26a45127308d2ed24511a15f0c61323603011d412a,0x62c2261331220ee0e41c83a168ea5543728e10f2191080c024f31362f4cc22704701f05c1eb04f03a02d08d07c0680800b60a20c60e70dd13215f2ed12a21a1d4301245,0xa215a09802601b02401f02303a02d12a0d202704703105908007b10829b1e117f05d0dd0b212227e2cd0ee0e420f1332bf21910f17618d24f313837a195e54cc2271040c0226,
  0x1002198ac7d06814893a128e8388c961137620430c4274666334ba95ca8fb13a2da089639027af4811842b82ae10b0dd1c8,0x10a1001ff68f88f70648756089d82c50448946f8b184631a3a239378671768297e7af7809c8a87a4cb1ea60a2da15b0eac199f5e15153202b809813b1a02191c8,0x8b0b41eb2432b255f61539331a5152441ff2d03b903e07c05d05911b6905cd2ad2d23482457065cf30c6b38a67125e5b5671c8375e727421918504705c0800980a20dd100,0x1ca15a1ff1050dd2b113f0e45893e524f46e53665e5984cc5ada336358d28384e30a22703cd2cd1ae17a1332262192bf1a610f1160b202301f01c01b03b02d2451eb2b83a23202501a010004703e02f027,0x2271eb08b0640a224f17a10509a10f0e40b20dd2704cc3dc1161ae1b21338375e55972bf2191ff1ca13f1a6245226,0x7742cf0b40e495c69c8414961b25984e378929e33f7c560d55524f2bf2194cc10513f1eb17a10f2ae2271a60b210a,0x1f03b0993d424502f02302702609a13f10f33f3dc24f1ca08b0b41eb0b210a2cf0e4393496774535a1171768231a2bf21917a1a65985344e3,0x39d34d8b15564df35c3683142ec5f54cc7c73cd0bf62a16e24509d27e22e20f0dd1220ee1e80c00b309107c0170161370c703104d04701102701b01a01c02601f023,
  0x74399c83775962c5e57f85802454cc0dd09d16e27e35e20f3cd0c70c022e1220ee,0x13701c07905d04703e02701602201f01a02627e10a1eb2ae38d05c09108020f0b309d0a20c00bf0dd0c70ee12224516e,0x1801eb381a088ee89174051582b81d79f7155e331a10a07905c07c0801ca0dd18c1375cf7af5f52454cc20d17a0a20c7,0x1101901601a01c01f0260790c7]

private def cutBases : Array ℕ := #[
  0x5f41f01,0x33801001,0x17aec1101,0x467f01101,0x866301201,0xfffbc1201,0x17f0001301,0x2332701401,
  0x386cb41401,0x5979801501,0x7fd3001401,0x9a19001501,0xcbea001501,0x101fdf81601,0x16661361601,0x1e7e9201601,
  0x26412801701,0x30b39481701,0x3cad1801701,0x46651101801,0x59798001701,0x6c7b4401801,0x8bc89fe1901,0xb58a6f41801,
  0xcf935961901,0xfffb7fe1901,0x126816261a01,0x16af27841a01,0x1be6b0881a01,0x1ff78ef81a01,0x25fec6801b01,0x309586521b01,
  0x3d27fbf81b01,0x4bcda1801b01,0x58c68c021b01,0x65a4406c1c01,0x7a0000001c01,0x8cd000001b01,0x9a7990001d01,0xbe5800001c01,
  0xd8f122601d01,0xfff1557e1c01,0x11f0373fe1c01,0x131dda6001d01,0x165b70a221c01,0x1856b20ce1d01,0x1c47d3b801d01,0x1ff7409081d01,
  0x23fe57e801d01,0x28f5ee9521e01,0x2ea1fc0801e01,0x32f83c3161f01,0x3cfa608801f01,0x4838c5bf81f01,0x5214246801f01,0x5dfd0fef81f01,
  0x6c78950002001,0x7ffd540002001,0x9718fa1802001,0xb3565bba02001,0xca4f80a182101,0xf3f8048002101,0x12d12e26422101,0x157e4ea8382101,
  0x1852560f6e2101,0x1c547e96c42201,0x23328820042301,0x2dba0d38202201,0x33183fffe02301,0x3cffff78fe2301,0x4ba19e25c02301,0x5b741a703e2301,
  0x66308000002401,0x80a4037f062401,0x992f533e802501,0xbcffc648002401,0xdd24291af82501,0x101f5353ffe2501,0x145503faa002501,0x196132fbe002601,
  0x1f54d700e002701,0x2aa800800002701,0x38a7810f4422801,0x4d3cc7e80102901,0x71caa6403002901,0xabffdfbea802a01,0xf3f83fc10202b01,0x19f2128000002b01,
  0x2aa6a10df8022c01,0x4b72a0f3110e2d01,0x80ff7fff80002f01,0x157fffffd4fe03101,0x3f127f53ea8003401,0x1fffeb600220803f01]

private def cutDifferences : Array ℕ := #[
  0x26d800004138000074f00000d0600001680000024180000476000008c200000f8c00001aac0000354800004240000080000000af800000ec0000016c0000021c00000358000000001777d023fffd8ec0bbbf3f4001fe830ffff5027fffe20dfbfff418003fe82807ffcf6003ff9ec07fff01807ffe413ffffd06,0x993380c072f067406720583e581055b94c714c35486c458041b839d233682eb026c023401f381dfd1a271959163e0f3c0cd40c30096f063f04bc04b004830000,0xbae55adfab81d466aa299509ea549509c870e037a29b4bcd7d95fc52fce96e36ad34547522998ee14749439031c2f0b9145c1e2dff16fa488fc428a09120474004140000,0xea0474e2397cf9e75ce766702336f15ac8aa73523228fb109aa7e843ec11b798cbe45452aa009448898c74c3516f206bf835481a940c4b86036292812e5864341e780000,0xf32a3a21edf0a371e8dbabeeae8ba742dea3b74b2c478b10f249c091c51ec6f788f5cce873261ace861371647c488a0950d253148caf2163053e812b1c34e60cd203338080a00000,0xdcb3b6e9faa88e74329caea72526a07da50269079a3e268c899320641ad8f185febd71ae5c40d5ce14d0d10e2140cb0fc0634088d01d33480ccc22f2b0bb8828fc8665118e180000,0xb03a16044e13f04260080f7701dfe01e4402607a400ec9adb33eb66486cb92d2e419fe03333365280a58054971a4200483908fbe115bc22b752a738405a87d2e0e40019c2011c4003c000000,0xa79a9859f87f2c97e4086e4e76c04b666c566600636a8635ca6157260db85e5ae54c48511684d9dc4c2394c0aa49f9e49f7d3bac934bf82f2382bbcc1b5b818fe0187b91875c184b214f6a1488900000,
  0xe71a7d86c0a6986a5ba6a5996a159ea107ca0c26a0ad6a0692a05059fd709c87694fa48996f709a4709a36b346662fa6620a61e723f426286a425d0a245a62171103fa203d3a03d3500ab6006ba00000,0x85e9942f31a1790106b3c828ba410d01fe1e0fc1505e9bc2f4ba178f80b0f4057fc02bef015ccd26c1a432dc0194d00c7a284584c1ece28d0cdc6837a2e0c5119a00438b4206700a70005370028f201251c00000,0xcbbe0cbadecae2ac98c4c8deac8d3ec7b48c152ac140dc0276bf421b4ed0afc74af60eae6a29b76099a3287cf0858c07f5216939067e8067b60676805fdc05f198534f04bf6c096800157e0128600000,0xc0e0bd47e029e84945aa9a2cc65082265e0ef2336090fc046ac5a32f450d274747a839cb01c6cf8c7fb0634983185117741a84780349fe1a13f0bbbba4e0c0223c800c6000370001b7d00bb8004e0000f0000000,0xd7d7e6823d33d1839ddffcec075d7982e67174fee3a7f4353f82e84bc940aff9b32fb02a0181200bd6425e1802d76416ba08b2b6f593522bfd41345fe984f0354c01a13183b1fc1d8f40ebe000f0000760800000,0xa6a40e9a8f48d71d2359538c5d422eec48b63521a923869ca19808464f411849be6062117f0545f2a4d6b9e7583c514ccf4532bc0fe0f43f2e44fa4043dca40bff042eeb10ae6482acdb0a8282258a50559440bb08c00000,0xf65d9307f41c1af9703f65bdb836f1042bc1ad6f06acb97116bc365970f8dc1ffa705595aca2964c1958b86562dad57d8fd430164f369c3c4c50cc765313d94b2f652c9c94a45651c3fd43fa1f0f3d143555c08918400000,0xf7a9abde666f7979fc0b70dd2fe35b149be4ff260af0962dc233733821581eb1cc6345c18bbef61dfb586c804f7844e0b6e382d40dff70357db0d5378301da0bff702fee18bfb76282bc46b22007c6201f070002dc000000,
  0xa5868f49f87667b5fccf6b095ed812b9b82432dc4865408ad609159b01e261a3bf3a077cefeef9661df1d835280068ad80d158012f6002336d0389370676dc4ae3c0134289052d640232f80441a005670005ad80096fc004c8000000,0xbe74197bf56ef49ae5bf3b0b7dcf92d7d860ce2dc1424c805f38fe82a9fcc07bee0987da438fb47edf43ac38b5697042f8df2571ab30e2c4c5758929c8f5a7ccccae19965c320e2463bac0c576d96635c2cacf048c7ec8e734000000,0x9b7e41347c024dce0497000913a7110da51a1154b3f84066dd80cdba4193d47aa4383548220a8f540f49981a2314342060678cc0b3fb812fe491e49861b5598331b6066338079b000c24c015120029700050f20093c0012031800000,0x95cfe593fdf893ee087cc14c775788697d586886e05d793857700836d578361760357774352f8031ff8030ff7830e9b830956c3014702cc4782bcaff2b448429f77824d3652470d4246807153f3613e5b40ce5d40cd4040b849100d748000000,0xe53e01ca67ff94cf8728166d8673381698302c6ebf6d447a8578d0ce75a0da0341400642030b0d8115090029550c5221fea3c5a94216a241c803a6c80437b80819fd101d1e1fed442c5d1c4c10702bbf901e74403cc0007663800000,0xfa6968f9d7e2f9b91cef3250ef31f9ee0db5cf3d20cdd6afa3fab5a37586a321e0a173309c14889c13e073c56673be377251006ea5a06cfb646c255f6ba4e066f75f2c21dc2a97dd2a7b322a7b2f2581622407e01f20ae17eda0011520000000,0x9d96474e9f626600c0af6bb026c9cf1b09b2d58251fab6a9fc3adb801d051b4d546026a16fd349b809a49b78d0688265679c30ca5a9864f44c304026181412d2f80968ad04ac7e0250ed3a27d9f08ef022c74a6b809b90104dc2082030400f7602000000,0xc3829ab6b476b4d086b2e6f6b2e456b29b27abf945766c8673b6c666f57653aba653a96b4fa98847ac063f60c63eb0863d62a83d27593d221e337d8533660631ac7627ec070bac740bab820bab760b6f490b604607dc4907dc3a004f0d000000,
  0xc172a5e091cd702828b809525ac1ec9ca194d646ca4b23616591329ac82dae23e89eb071975502497261555d26526892aa354910a4a29977d145dbe895a734354489ec1488f5726a77b2de36438a9a8a9d095dc9026de16001e9a800c4d4006228000000,0x9a0b14cc3b8061c28030cf1f1866668c24888a0e798303292d7f39e03348f99998802ccbff15e85e0aeca70d730c22a6a3015350a8a99e40547e3e26651a532a43098e1678c6941a3c464108117f83f82981f9b540fc32107e0f48000ec4000402000000,0x88503b6057ee97e5f9f5e888f95d7d4b53e8aed4ac713929407d3d9d3c4f5fde11cfd07c7374ed1cdb2b46ff4dd182907c60809d18096b4500805124737047831d1000ddc3d848f0d374b432fedd0b5d1b429f3ac0a772d028b3ed0a1348427e6ac092ff58000000,0xa6f0d5a9b6c3ea5eb0fa97ac17a5cf30e939c3a9d7edea377e636885af9a20c3e68810e98834515b9b2b96e12f359b84f8ec503e3b06c88d5247b33863b8cdf6ce2a1a778a8663e2a02df8a009801ff51807bd881143acfc186c1a061aaec18543e05d70f8000000,0x8217f6dec273f75a9ef1d09bbc6dc4cf5b6581a6c6f9f16af79c5abbef15659b85329e6d4ca4e0532806d4c6a4252fc2f14aa7bb4c6c0752e46304b89ee11410112521f8048a09e119bec045fcf810e7ef0439f380c072f03014700b4abf01aa90f06248dc000000,0xbfa3d52fc3625befe212f83884bdf651edd5450b0405a2bc1c049b13aa61dd838858e61204ab60678e2119d78845f8200d7b04825ebf9914bd4844b977652dd2203424f2ccb008232925b0c34ffe20360ac241800065b71003f38400fcc9001fc050025c80000000,0xa01338140242ea80482a50090529ffa981342730265ca584c0acdc9534a38f97cef1f2d3b43e0996a7c0d940edfb1a9b68263b669cc06645c489ffad70ded02a98ba3f0306c7c25ea8b90280e6004893c00903960116727021ae7e02404c803c98400609900004d268000000,0xc78a6b78d4f2531a9c83e343d67c6082b18bf3c1ee7246bdc01c84b8038076f80f6e66f0b3c27e74f8110452fc0b49dce9e6bb93bcd65942abea9542e5211c401a8b9b735129a669eb4f4d3a7559a24cc733bf958675435ca0483b11e4f6722cdcbe0f2775c0774eb8000000,
  0xe3c7337c3e8c1375e06a6d412f4d9e14e98f0b936ee72de56ce7c4aada72952fdde255c1024946a848c819e91666011e0116ebbf33a076c372899b27653361ca1abfdfc357fbe86a9fa10b4fa92164c9d91fffea83ffc8e87f82b20c0da0405178480a208100a0c260000000,0xcf8cd0145cad027246ae4e48bc498633d7304cd01f1c79f3e1ed007a6be24cbd0c018a97a0312f1445866c80b0ccdc16154280b92c0817242802de469055938009eafc00d75f8019425002d3648054c3600a66a1012e4c000c9540017fbb00125e8001ffe0003bfe20000000,0xcbe3fe793755c318829fe2695c2965737f1027afe199f1fb9ca13f7365beee6ca3fdcd1affb2cb40d5dd957ebaa50854e513fa9b41ff51973fea2cfe4116b2b7166bc292cd6846572cffcae2cff95c59be2b5a3fe563907c8594ed88534df105c3300224cdc00001f8000000,0xa2dd7baa25cfcaa1797c29b360ca95bdb1a94b760e62d9f8a615ddca615d8ad613808a61334e2607dfca607df915bd87ca5bbb7ba55d8caa54961aa4ead78a4ea1fca4e87fb74e87bca48a3fda476eec636ac28a247d71b112b62a0ff5f73046dfca045e0ca03ddfca03c469e0000000,0x967fffe967ff3a967ff1c9650000964fbf095ffff48f2a1c08db7a0e8db20208d835f48340000833ea70830c70061b0cf04e111004d86e2d471a34437ff3e837f7df037cffe037800002fefd7c2fde0012fc55602f708102eee07c2e97f4027dec30079ff7f00e400000e2d070000000,0xd7ffa01a8b36071e5fd063b9c02c4a92418697c0307d30060ebd80b2fb3db65a46becacda0577f684aefb4215d1c5f2ba38a05658e8ca77f3214890002907ab54fd91679c0800137794fe68280048d47408bc21becdbde0d03b3f81fd467c3a18b8065e2c408389418000000,0x8f19c00457b5f7e18657c50c308ff86023f84300c20217da000e4337fe7219be8390cc181c864e00e40451e70319a0362da681ae22400c8f873162d9c00316cb0c18795888c2f78c45d3a6bc2e27100517e70008172fc02578aa0105d1d0082c543e40c9cd400198c7800bdfc000270000000000,0xae5a56a8a1f4008a0c00089f4c0087d6e1887c41887d238547d16140705ffff7047fc06c900006c87fc06c5cfac6b37000658cbf065413385fd14045e7b7852f1771c23ba7ff23ba7fc23ab400201657c1ff0ca4196923319690f819685940d3f4000d3ce800cfd00209102000000000,
  0x9ad3767cd51f342506ddc11ac6d4d8d38752c36b3b421b595a8e7b5f5373d2ba839e6ab41b47d5a0d839ed06c0db4835ddbb41a8ad5a0c936d53641c66a2f6f3a90b0ddda05576acf2a9b767954ac340aa431fe53f2ad029db508128c5a407cd911e31f6ecc180b6d00b83bab043b887a0000000,0xf872b11d074921d017441cfffd41cd15541cd14d20ccff405cc75441ca94541ca90ef0b9d3681a6f5516a68e541a68e340a68e33192fce6565ca5c163d6f203f263f43f25b813f24c453ec52753c7aa513b8319a2e9562d10712bd106d5411065120101efd1005544300115440000000,0x8f0dda18bf16b28794d0187725f183df7c283c060183b28618397e8583729018197aca8195025816922e797402178c560170ec5f1707b73a707b6bc6ef06016648d1165e397a63d610163c234960a67be38ae60135e190d35db7d5241e765241bf15148d3010999fe10632a810000000,0xc4edc0e4c0f35023626200e3aace06fd53fc37e1d3619f29348b6966555920aecac1330316021c86afc034157cc6602bae08015d1ceaaa20cae34dca66aa6e52dfd36d3a009b1bc400c890100634b0002a8758212a2c9902d9780016ab4000b3d940040950000c5a408056f400000f1fe0000000,0xea99fcfea98616d2456efd2454efd1e7aedd1e4acfd1c1af2d1b7a8fca41b1fb9c82ffb7c7aeeb7c3a6ba5bbaaca5a836fa1e15449208da38e457bb8dc63787650aef44f32ef44aaaf442462a74245a5f40e7ed53aa7aef307450b2de51cd2b6593323cf5e30bd16ef0541aaf0000000,0xf75cb1679199c97b2859bfc733e4de1f3694f0a5fd677c11a75abbefd9d5a920669baae27480133363eef79b1f73fcc6e597260b56852ce3ef59671f74cb36c0e659644132c8b0f955a2990cad0fb125356df329346e99498dfcca4b83bc0f392f4079321f80d136fe868835b42b87caa0000000,0xe8907ca6f038d03781bd93a614cbcd2cbe9e6965f38b49b7b3d8681a47c34092061a02b027b8d6e93a75e408e0a1de4703a0c2381d0071bee8418dbe12846b9e312356968119d42008cce1a041d7044201f228016162400b0a7a4055ada802ad6c00155874009871200495db300b719980000000,0xcf2fc316773b9fb3b3f6e99d97b7cce2e35a6627e98afae76797b25d9cbd92cbe5e9b718ae91ecf9515a56ca884bbe52cc7df25ce0c78d02c76265348be323874310380ff681be9473d3da169832358048bf2f8245d5dc122bd3d08f640304766118205db44020ed9e80f7adf0004f6f80000000,
  0xa86937fd4310202a0a81814fd40b0a56996052b49c2295a277d4ab40c0a3dce804a743502526c18126be73d91df0d04885020242d01811eae8c08d4b12040329001ffe0180f8705be7a1d9e638a582fda549178cee80c0672acda2f5071f1711fa4c6891eca0a870e000517e000289ce00000000,0xb5538b5ece186e0b346a95e64d6b579905295e6411b5998fd8d2e631dc539571ed5e525bb7b8dc5c462281813e7e072d5df11d7977ac12095df7ff7b77baad5dbb4e7db4101aaad03575db36578160d909b5736423d5cd908b971b49bb7c65c438718b21df0420c49e0404925c0214b57004948c80000000,0x840cffda0f708d05ab2cf8d39fee6d4d98bf01326108037e8d834aefefbe2bbf4efcae3fbc02b8efdfcae01f802b803f009ef60401f710f6076f5b8e1bc83d845df331517748fc05dd23a2157c5f0054f5a9f153572b84e354690b90ff042de7fc009c06f0026f640009913110264408c097fc3440000000,0x9ffc3ceb3ff678d679ee192ccda7a1698f210e331b4ada662f6f5948ca8eb55efa75a4bddc73957bb873aad890cbd5af44deab596f8d9684b4c0abe894a552d82c8aa38aedc934f0f32a69d3f454c03f10a8a001eb43baf63a8772d7f90ee23b6a10c492d41d8a13a81001d7501556f94004871d00065d3a80000000,0xb0786ab56049ac02b9101dfcc157b62982a97850733eef20d999de41207bb07addbb82c69a47c18bf31e8a73583bc462edb8870b2e398e164ad01c14fabc37d9d7806f523b0cdd64d8c17a3ff902839d8205054af008607de010c0f5b42156f760333f4ec01fe7b7e0097bd800059ef8000b2ec0000ec70000000000,0x9bb5f811368f1d1246d28ac48da15049149935f2213f811d5ec14ea8399e814ec034089d17baf134ee834269d128446988b088b617a210955b1a1e3986043c5a2880789a6410e9ce9021d145e70368d86646a005810cbcb0741873e1fb30bf29e05ff13810ae977221536408c2a2ae2442cc6385c52ba59300000000,0xbe77397965f9436acb3c5a0d85cef3498c4da83315872f25af6e564b5e9fbc96bca9012d626f0258eb7704b1adcc092edad8725dadaf234e1720459ff4c2783d3f80f0777301e0c7e603be76ac07780b180eed2fb01d862de63accf5216cff10f8d871c100fa458600afbfc1e0dfe0c1203337254060079f80000000,0xe7b814013a03db1273fc0424d62c1469a5bfb0920579212404822247fd8d038fdb1b0b066e02120cdbf41c19b78448152c189023fefd1fda5c223d3983e4784b6108e4e999d1af2c9a2a1777ee842067308820e0210b16042010171d04202de1043ffb02106ffb05209dff182132f0108005821e0000004200000000,
  0x9bf5f8c09950e3f88e8be47086a7b60073d3988c735b78377255db206c3b4f906c3960c06c136a436bc218536bbb57ff6b9c808c6b8d9d006ab58ad06a2b37c0670cd340656f4c84656f3079649b5010647cd8795d5438702abae62a2aad544025275ff02518d70025175b8918fb4c0017e557c017c30c1f166de80000000000,0xb885de64b885a000af7f9400af30cef0ae0e3f40ae0e3d0f9a17e808996ff12098adba809870bb808f688c30851e20007ffb45e47c140e7066666d11652560005d99cc635354dfc053540700533fd0005321cff751fc600051fc57c04a992401495925e91f6d91fc1f6d91f0172ee19c081558000814ddf0080f5c0200000000,0xe0b82322e0b81da0e0366820ded02384ded01f40d4c931b1d4b3563c9c7584909c7581f09c383f408083bfcf7e7e29707679148067d93d6c67d717f466b78b5066b7813c660c19bf5bce7fa1403f90711b342e401b1fc84211508f0010b36f300fdc67100f5fd9300accec3c053797800535bd4405123f400511f35c00000000,0xb7c91cd1b792ebb18720a6308625155485db980c717631b0715e79f5654d2230654c6210651c9228650a2244614a23ac6117c351584c63d0580d2230510131b850cdef704f091385454a3220451e222f451e2220451e21304506a230434a18c9433c56121d10213c1d101e601d0fe5301d0881fe11dc1fb90ff5105a00000000,0xa6767d7a533402fd2988a36694c2884f3a53c3049cffd5cbc27fddbc1b3e6fa0f89f21fc5a492ecd8c59af7e5c8ca67f6f46533f9fa3299fcdcd943fa02abc400ef45381fd5a29c0fabd14a47ce68942f07cb3a93def81d37e895c54c675d82a56e5d8142cc67a0760cafd03a8a89c61d36baf40e9709000428fe3e01997ede800000000,0xe0eb0733ef8fc4843779bab036a5ce3fcb51f3220580e1ec3259bfb2012cc9c840952fedffc7a5070020d2977ff040fdc008206e5bfbd520c605ea8ec808f50bf5c0796417921c0fb6000df9db986603bdc002fe543f8169abcfbc8a7e60004500b3dc22515b760d5d470002296c8000f6e64000796c88a0075a03500005b80000000000,0xa0c87621bd7aad1c1b9db6db6d8bd9d3b6b33c917b57bbb36daa21d866d4e494cf610605e5b05c4a77c7ec1d59e3f36ecdf1f946e6f8fba3b16c7dbf6fe03c6784cb1db46e6f8a377cf6c4ffed1be27b840df131b987f88cb1f67c2ece49981734abe10b8d464f84bdc737c22c80a7408f81f1f0424f66f82127b34c1092d7be00000000,0xb31d202a50359af8a80eb53b140472bf6a01bd5f24e34abb9271a559cd38cf2ce58c20957245f67707201af57c9007aabc38025d5723f3622b91f8f557cafc77dce458604dd22c17aaf9133ed4dea997f97f44c1e48969d8facd90e7b157a873d691f639bf89f21cbd63890e01157c87008946b2dfd586280362af9000a6984800000000,
  0xfd24fc24fd1348123e860b493e478da90f0f1d9d4f2753e1278c29a473c5e25b76e101e484eb7bbdf2b4c5d30931d52cc896849bc1c341d3e1256cf39092b63a71d95b169626a73ba54e539c9f0929ce4f0394e4763a4a620f66c92ae9f072950eedb94a83e9e125370207529b7fc129477328845af200480eade0e40756d21200000000,0xd327a170b21f2749ec87b5537b1c92f49ec0099d27afad06eae94c71747e52eac49e7d7025279f5beac5e756e1d279d53fb49e753e2d3b9d01eb5276d506d2799fc0b49e67d097af99a60818e5eb5dd06928537ab7457024b791540fc5e44f02d2391309cc5e44c0bdcb86212fc5e187baef780f88a69d03ca173780ef85edf010c56b2800000000,0x982f3e8ef2b9fd463a4c004a1f3bbbbeffe7761e901ceeaf3bff9dd5e35ff34beac07e68eedd07cc8efe11b970d99fee9b6abebfe36d37dffc6da614410dad4c30f9b0ba547e35fdc46446a5f0aff8c78367831874defee2ddac0c1c59ae17ff8b30f97be95ab97e8a2b4bd6a5450db6cba4a1b69a1f140bbe80e28170ce344d34fbfb867675206000000000,0xa9df25332a0349c74a80654fc28a6489d0a10b17fc27b8893f09ee1c42d1a656234b5f30e8fc174ff12f05b80eb80122f963c048bd98f4122f4e3eb48bd28bc122ed63f0488e58e812230e3b048759905121b963f044be18fc0f2f763f03bbb44b68d1c9907028bb68ec0a2eba3f126be58ec09a34d6f01cfb6edc06b4f138002afe3c0400000000,0x9e5c11f1f3ca91888278c200084f182d0809dfc000213bf7fffbe7774a2364e3e0001096d40ffa1233bc304179e000082e7deffd05cf800020b9dbf90357327aa4a2c88e649051e4f894096780003d2cefd0062512ffe0c49f67c232918e990411108040010b17c8442037d792819c4000402ef948080331064040661400a00ca41a050000969df800000000,0xe72c88703bea879e077c9bdea84bec97426967f08703067d60e060c2cc20040f40438181e700702f512bb2058bcce018ad1ee2f7137ff866006fa9b9e04d5355fc097f3fa5c12fde887445fbd10e04bf7821e097e7044202fc55d1825f8068e049ffd27c093f004781225f7714244a154c8c1e725aa083cbfbb81061a8b8e201c5b1b0400000040800000000,0xdf641da41beb4bb4837aa296616ebf06050a5e56c4414b4c3b382968d5654cd930ed1f9b25999c135cc3d285a29fa6103435616e06565704c0ca77b163194b29cc6325d0ad206467a6840b638e64816c4676902d613a46019e5b6a4033c43947c617876880be30ed2010316ace40b7f574800f8eae9e01eac2f3002e58604005cb028dc0096da70000000000,0xabbe78fc357354e656aa2b8b70d3e8e3751a299227413674a838651686270ca2c853619429d5942d6fc970356e5a4570ad617b3f848bd91fc2911bf1f2521f95fe8a426fd80144bb430c2891cf1e85123864f09d9b7a8163b34f81426473b1e2ca2f65c50945db476028bb68eba4cf6d438499ed3ed90d81238f102afe3c040102aa57402054bf0800000000,
  0xce66a0000ce5b00000ce4154a7fcd13f4000bfa342c5da5f2da863a5933eb449fcc000009f531c0009e7bf79009e7a06c8c9e4e340099dcd478909dcd0484097a65d1c096db86f40965c8703d8fab3ebe45e77fc0005cedd00005cca108004a039077849dc641e048c8c4000432eab6704301478002037d79070ce57571c0bbe0c3c0057b95e900002673c0000000000,0xc3046307dc0c1ac66dbe74a103dbe74a101fbaa6e383db8b98237db8a6fc079b7df4c67cb7dd70351b4f9c662dae65e3e81aa35ed5b4aa129b88da9fe1bf2aa7370b38e7afc1ac7d615fdc07d615ea407d6130c517d4e1fe3fed4e1da91ad4dec5383d4deb0c17a4ca3405614c947407d45693927c4563a808d43f0bcf2102dbe403d02b4e157d02b4b907d000000000,0x8b427305e45a09d25022c7dcc181163ee58bc8a42ab06045159903262884eb69308c95430077243305e3aad568441a282ba100d0056603c6798f306031349522592c89696889642b62bc45e2b305ea2f15683011789c41808b85e60412c84fae28158158d700ac097167e5604b8b3c2b025c54a1580dc090c9777770284b1bbe0b00541bf861023f59830011f5d30c4000000000,0x94b6cd800949c98ab3933f55bc092986953c87abe4cc08600f991f7b020dc007ad32c57d7925cdc0079258e3f0792299f707751cdb7c77163a91477153badf701e2db006a7dd8a7d6a7b2da103ac1cdc003a8824bec38d8fd96c380c0dc002ab8d14b01801cdc00180106bf017b14dbfc1779cdc0213fecf3fc13fcae80c0bffcdc000ac1cdb400a01cdc00000000000,0x934430142499f78ca4e423dde31316dab72848b6c9b94845adb1c8162d3c6e501169d373058b34b18c23edffec761f25d3df08ec14775c4760a1b9223aedb92c118c1a7e508b887603145b6d7281a2db2b9cb116d433e520b691b7a445b418f94aad77adca106d37ded4833ddcb3bc19e31b9420cf09dca10672516900337a8c494144b639028a25af8e5018ed69d08000000000,0xcaa0ae7a265421e7e0709a6fc20184c6c6101c0ffa3480e027d58006d8aa3a0836c5172101b61a93420dafa64d8c6c3c14f9d5617502725ac9f4b000d63b586c069d4868e7b4e92c5d5a920a14f32c861a8503d79f0bc01aaeb5957c255ae8af81a509157fc528488c00293e13449142b9e5a00a0b78cc1f4ad0aac002563caec01002b22ffe8013958004008c2c002000000000,0xfdf8b9580755f1d2b7faaf745601d4f802e00e6bc02d387346d12c037afc05307bd680eb80dac6bfda06a3c7fa0032afa05601957aceb03cabc114006547ba2c0322fc05601911bbc2fcc87e459a05f7f80ac02fbfa095817a0202b00a281415e04bc8e61f425594056011aecf2620843ef5398421efa4702057925600f928532014a7c517801fdfa0ab0028f94d4e0000000000,0xbd1df883c2adc3920ffaaf88e8a428f3ee2200a3b22cc5f28e37ea500a357b8c4028ce8c25009d1aab4b3270e67e1009c0bbd09f58964bace0622a3484018824052d85cb5a40d016cdea9d005099a084013ea65c0fc4fa996c4004908ba1801240014fc02f6681f640bc4aa82002f0cd239a0ad7f67fa42b264fc800abfe8830015a681e00046ba083fc0e0681e50035b64a150000000000,
  0xa78b9da52134391fe1fe54bd61f70b9f91af700730a965608de0d16c401a67e4fa80349947f90066f08ac558cdd59be40197ca3fc7e32764ff50064ec9fe8809bcd1dfc4134fa3fb50a56075b9003438cff1e068718f6000ce982f48019ca622b102ff471f2e05fe8e0ae10bd51cb9a011ba55c5d60e9cfa30001c609afd842ac63dc80055107fa830a94f59f020d4361f3f00f8ad7ca00000000000,0xde5bfb88ffb1b86b0b024f2fd0421c6bf26bb908c7e4e08810e0ebd6d02149fdfef82abfca8000557f67fa00aafcd7ffc95579e028029bfcc20005366e8c0009ef7f000013de9ec07fa76ffc00004e7f95e7008afc8000411572dffbe22342884004467c43fe088bff00000fe7ee200018bffb3e003179f4000062c2ec000088f9e000010f0fbfe88056a7800000abf6d500000001ff800000000000,0x9f113885df9e57152cfb9ac3f685df99c2c801df99b9be8e8394fe0785df94fd0983e36e03f155c76e037785df644a2f85cf64498b8dc363b7f785df396551d51f36b3e7d5df33427775df25183775df232eb945df22c3f385df22c3f34dcf22c3b701df22c2fd85e222bf030de0228303a5de22743f95df1f5df554001ef3f3564f1ee028951c0203e781df01fdd1965f01eaffc5db01eaecce1f0000000000,0x8ebbe557fc44b6702ffe225b1a25010d481c0bff8670cacdffc338615a20659c3047b070ce092642f8668cab54763346091c8e19a302d90eecd1816bb9c62db805ffc29da7b603514e056987f095f83ecff9430cc05fea218611fb1e10c04817ff085f6807ff8428cdc3ffc1c7ed02ffe0e3f675207470319a7ff822fcb40a0a102e5faffd08107199dd832bf9acfe813bd5357fc08538fd1b2c4169d6f5280000000000,0xe355a6fb4871a018ff243557e12fe01912a20a670c37091b9dbd5308ebc892748a9ffcff31a8588b8097cd1b20384be12486a0254e11bfd01261cf1fa8792fb2be140397dd0a5fc187259bfce0c392a2fe805e1cc44f3e2ebbaf20a00f2ff44fce071aa0dfe8038c546ff2e1a6a3008a00c5a583c500464f7f84c020d562fec010631167b0c8315bfdd004128e63e7d1d056109400e803dfa9f073179bfa060000000000,0x8fe95f82b023f01020ac085ccf05468dbca22a06c06f274876d11bc9cd72b00624892b8a011000340abf44000b66b010ffe340b0043ff720ecfd0dfdae020740c24082701030121fac040494082b010121d1758940487390700c2b23a0ec02d9b0bb8640b2c3948ec027ff79c2af89fcf820abe1ff45d42af057bc500b861231366aa0c3cc5e206c00e604082b003974c80bc00dac20ca37009b00d4254000040800000000000000,0xa807bfbefe14fff16480c29e1bacf33ed3bd65437f0a4cb739a3d949937e79fc28f66fcf3f84a3ee81f3f0919ecf18001217159dd0822fed7ffbf845fbd81f3f08bf3a03efe1080f80781c20ff000fa7838df681f7e071b34918b80c29980d57d145215da38e1f33335dbf03bad2d36fe074733291e10e8c21e5a001a9770866c3303bd88db8c4101e24bf4437f3d57bf806fe7aa73f008a7c03ef24000f8079fc0001ef8fbf800000000000,0xfcaffb7ad43e0f5f070003643d23767de56e6bbff40ca05080100181bdb000002ec639fe0005c9c77b0000b7bdd436ee14825ae18402501a600000452d2c4000089d257ef800df4481b7925936b1800003264a13ffd064c69fe0000c1bb9df00017379e2f0202e6764300005a0e8f51f80b2e5afff0015853bdfd102598986190049493e6bfba91bdb00000122576e2694a3ef6bfffc0450e97c180050bcfa91084a01735203f80000000000,
  0xead57843ef3d3bef79037baec8f7903ffaeb5620f93faaca978c3ffaac9f7003ffaac98e9071aaaba8592562aaba779344faaba37903ffaab9f71843fa6c9f09a4ff92caf3582ff92cab7903ff928a778c3ff928a77503ff8eebb7cc7ff6f39b70c3ff4a019f3a35349f1aa4b0bf49924d64c0f46caf78d06f4313f7903ff33735431b0b224af3903ff223eddb02ff1f4c17113ff191757993ff18bbb6103bf108207903ff000aff803ff00000000000,0xd21d3b36bbedee41f18edf6e8d4eeceef373eaf867775b9f57c2fec4dcfa4411ddf2e4d4f5b2cf36f3c76e7769b625bfb5a3ccd19bd19dde665d50d1eef31f09523eb4d6db4a805bbcb5020c199de5a0d7244bff2a26af8677794f355c33b3ca792cdfa1de53bd5326e6f2804c75676f8401a9cb13bb9c4abc8d4c6ca8956e1cef24f0ab667739276a84a37bd100f0dba45f41b2280ceef2063556e5739031aab7241c811abe18ade406af15360da00000000000,0xd7003f7dcfe1a8a10000f002c61ab46980057402d083000accb9c62a0015940ff02fffea20c6110300d022107e580499004ba68211277c8080fff2468b5d4ca004024437f45007f0060008000fa0001010001cc0008c1e18397f00d9dc8472e07fff7800e5a2226d24018bfdfb820002fb473a26c004b647fffb20094142f9d0000eb01f7c1ff81cc433fa7b0035866033810853360870c01065fffffa0000b5f19fdc84016196d4480802ba0ff82000053790167a12000000000000,0x9dffdfa0ac084e0af2def5c41dfee558ef820ef7f2aff29d077b98524a59a34fbefa0da8819cdb10ffbb42cbffe00145d05f91c1ad6c28ae6dc4005604157dfbffab02083ffff8157d041b6a2cfcd281fc5727655c40a7ef8002b020504a000118102417b0386fbd11ffff7953f408fc00002ae2047e00000581023efdfffac0611f6090255f4043ffffff782021c6df05cbd010dff2bdcc0807fa800013f4027ffb40130200ffa1440fa1007e00000ac0801bc621fdc0500db71002ae20000000000000,0xd456c0560ab00d26ed2f77ec00ae76c0160ac009dad849606c00831c30560ac0078346d5dd2c016072a05609c00606f6aeb07c005f767e9a8ab005a76b0560ac005246205527214500ec0560a800468900560a000466bc05586c003e76b8560a8003c1732661ac002bbe02560ab0023a0ed575d0002074a8560abf01ff6b46e09c001d76bfd009c001d6eb4e38ac0c13e6a69e0a8c90d42c0560abc00716a04dcac0006664055bee100665897943b40063be055cac000076afd609c000075c0560ac000075be56099c00000000000000,0x66efcc6d57eeefc01fe000149ffddf800fbf7f293f6bbf001937ff527ff77de018c000a4cc5efc00270a1b9b783ea6003b7dfea43d3bf04072000419fb57e000e3f4975022efc0017bf8149ffddf8001bfffe73bfbbf8402b700327ff77e0004f3f8a4ffeefc0009bb9d5362767a000bff7c93ffbbb0001641d0bb796de60022c27043feefc0003ffcfc8ffddf800055ed6fbf1c8f00009250c0a482c278007c0294a06dfc0000ef0149ffdbf80000c97d2df1bbb000000ff4e5ff77e00000000000000000]

private def cutWidths : ℕ := 0x56666666766666666666666666666666666676666666666666666766667667666776666776666666677666666676666667667766666666666766666676677676666666666667667666666666666766666666667676666767676676666666666677666767767766666776666666666666666666666676666666666666666666666667666666666656666666666666666666666666666667666666666666666666676666766666766666666666666666666666767667666666666667666667666676677666666676666666666666666667666666766767

private def recordedCutoff (i b H prior : ℕ) : ℕ :=
  let atRow := i-1408
  let pg := atRow/256
  let w := (cutWidths >>> (4*pg)) &&& 15
  let code := (((cutCodes[pg]?).getD 0) >>> (w*(atRow%256))) &&& ((1<<<w)-1)
  let g := if code<16 then code else ((((cutPalettes[pg]?).getD 0) >>> (12*(code-16))) &&& 4095)
  if g=0 then b+1 else if g=1 then prior else if g=2 then H else
    let j := g-3
    let page := j/32
    let m := (cutBases[page]?).getD 0
    let width := (m>>>8) &&& 255
    let offset := (((cutDifferences[page]?).getD 0) >>> ((j%32)*width)) &&& ((1<<<width)-1)
    (m>>>16) + (offset <<< (m &&& 255))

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
  let selected := priceAt (recordedCutoff pos.index b H parentZ)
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

def packet : Packet :=
  ⟨.word 0, (B (B (B (B (B (B (B (W 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301) (W 0)) (W 0x5e885de3ec0182c5fa02afd4884d030201453eb1b60f969d018bd99a4aeffa01a4c68611f1d201d0eed17f036e4003140280030c02010123022203f5a12f899a42959301a7849e0381f27d9bae5f03007ee5a201d2f3ca07fcb26784f413afc801bdcbfb01db03053ebfe341d68921e8f411cecc4e839414a3bd03af8202d7949901ff0312013602010badf901a8b9a101e89fa001c4baaf2e03000208020102410201c102410690b07cf2e701c189a502fbbddd0f031e0184f5f26a82c1019dd0882a90db01bbb0ef2f037558bd3ed8c54fd2a80190cca73fd9c502bddab501dd031d0206021802800367028afca5018bc7d34adeb355b1f811e08b1f0300018003060102018003020112021103e4b0019dcaac0180c88d33a8b90280b73defde3f030f025002054003210101d60270021301080385fcf5028afec667e0d727e4bd35031e0100400302400302028003010180030202800304028003010180033b6aa9b808a6ed1ff69c60eaa62fd48003c98db701af0329021d028003080180030806e6cb01d6dff60fdcae43b5f0019386c330d9f852f9ef01df035002800302021a0221018003230281033401aac8f10ec7ba02bd8a80019a8ebe2b030801060180030008d7ac01b0b0c6039be7018ebdc06cfffe1f0300018003000280036119a2018d84c60184bf8702a18cb25cb39b57032d011f02bcffc001b5a2f001)) (B (B (W 0x601000209018003450281030002800308028003000281031701d6dbc70ee2b44684af0388f5a61b0304048003040280030003e3fe01d6a3840ea9f102cd89ef02d1febd019b030a02810326016a0281030019b2ec33da55d5cf01a582bc02e1c503f4bdd26f030f01810300199fe801c2939255c2cb02d3c5e6018fd9996d0342020c023a023501032a9ecc3ecdda7ecdd6019ef7b9028b99984cf3f501db03022aa5d87ed4e21ed4e2019efec5028ba0a44cfb8101bb03107e838801fe838002bed6c6019acfbf2d0301ed0100011102010201020a023243b9e322caf82785a20296ebbf02fbcf861f031f01039e0201024e1086af01a6a1dc01e6c9f2130327020b021f010255d2f67eb19141c3f402bf84cf019afdc86d0347020285020026be8a01acf7af0bf38b02b2a88601c4feb93b030e4003154103004103710181030b410313018003004edbf401f6d928dfa1028b92ae4bc3f801bd88e76f03010181031041032801810300028103290181032d4103350180030701800300038cac58b8820ccbf304c6bb7f97f7019e95852b828c7f030062eaaf04c9951fe97fb0b402d392d23b0301df0280035202800307038dec0dee65e560ddae04c7fb029c86019e96c501a880fd01ff031457f360cfbc04ba89028e94019e88d301a7f38b3f030101fee3fd2ff5a879df01ada7c67b3fd99552f3b77f032801adc9990f) (W 0)) (W 0))) (B (B (B (W 0x484f49f13033502170200018003050204020a026c0466022701f694f201adafe648989915c0bc17030c0180030d021502360280030601b6b7dd03f3830598d203c7e4b20180cbe23d030402810300010f01010280033a42a4b601b1aaa3029a86d901be819a3303660280031268bce101acf9b603d1d90184dbae02bacbb93b032d2ade8b7f8d9565880b82a26ed8d201b399bf6f030c026d2aceb320c6f201d38be555b00af2ca01b389e75f035d1cee02c8e0229dbd03a081e601bbd5fa6703106fad05bfe65b90bc0185958f0283c6d65703360185929e1eecbf01d2fae729aac744b21facfe019eadb701ef0311028af28555c8b43ea6c704f6f801d6ae3fa7c702bda8b701f703002ac6ae1ef5b801d383e04dab1fb5f76ec0f5019eb6b001ef03027ebea3549fc901ee8240bf8801ddd59502bcc09e5f0301870180032b0206020702020208020301220207018003650185a1fe26b7b9569e916af8801f9cbc37032c028003013eb4f854e1dd37c3d84df8a95f958515d0d201e59a8901ef035a01fea8db02ecc6a037e9e814fcd23a0301940101e9021d011c0103c30236020a021402360201af0202024402019302671e85cf0685cb70bae9059ebdbb27030202440180030a3ec2e14eefb0019eecc053ef92028b8e9f5d0301bc1e82dd4eafb0019eacc053af9202db8ab0028ace9f3f031302150ee7a054949309) (W 0)) (W 0x3b030281021e0206020a01800302021601000100026e02018501800301ce02039c048003320255020469c9937ec08001fec5f00ff9a003f9ff0180c281019dc8c97f036d022619e3f70181cf1d82b21fa1ef0281ba913b03090201c0079e811eebec01e5c6cd01adaef758e4e004f2973f030501050209021d01fedd9c1eddda01e5b8bb58d6ce04e4853b0301c302010239028003110280030d06e48371dee603feb99655d2fb2badf001b4cb3f0309028003103ee5c60fcbbf01e5c18501ada9af58df9804eccf77034a7ebc8745b4db03faeb8101bcfbc335030501ada39601fee3af56f2d406c6df018db5e9670313018003150280030199023e7f85f52196309fba0185b3970596e817a3a301b6c5b701ef03121ebaf602d3efdd03b7b7028b88910181d388068ce001d7035b0205028003020481fa048a810fe9d201d0b8f701ceb5ea1f03700199a635d3028bded00281c5029af1991f036f02080ec19501fec5b326a9c108a6c501c3de8e72f0ee01cf030801fec8db0890d0019dea864caca4029affef019b0301010701ff81cd04bbdb019ea2f804c6d94ce59605dfe5019f031a01febff07ebbf909b0a402bcfede09c6a223b1dd2a9fef01df033e0480036d0213020f02230ef9ea06f9e879ec2bdde802dc88f66981cd01bd03183ebcd41ebccd06bcdc01b1cccd03a6dbe401b9030e0168018003113ea7a001)) (B (B (W 0x30d0184e58e02d3f18f2a88f102b2a1b92e8fdb6b03540280030069dc29b3ad0496a90199bc887fde9204d79601d7032702210200021d02063ed1d853fcd139a18e089ddd028b9bde01e287b96f03215490cb51d1d30183f3a20288cb88270312020c021501a9b08217f9e818ad9a01ac888c01e5cfcd0185bdad7e030e0280acf832ebc401a3d3a602f6ceea3ddb893d031001001b809b188af118cfac01e4d8a001e5cfcd0185dfbf7e030b0c8e8a02d480880197889606d6ad01a7c69f5d03160280030d0280030102d483f301978c8106da9801a7cdf51d030d0280030514f6d401a7f6fb5495c902b3aae80196c1bc3e03020223019f8534f98402fc9fd20fb39a0f03000480030403ef9c62e782729ebf02be8ce501f6f6a502ae0317018dadb501abd69a2d81c307030f30ef9e69febd6dd2f101acaab062ca991f036001e8d39501bfcad534b8a67eae862083ec70f68814b9ff7f03210280032d0180030101acdff42b98c624d3e001c59ce035030603ffdd62c4f0729ebf02bdead301f6f6a501ae031809d7963580e31fa1ef4294c001e1d1f11fe78e01cf031b020219f4c379fbb801c4f2ad2accde2ed4e950eff9019f0310020d020204800312020e1188b04db0bb51a2f32b87e701f1bedc018ebe5f0306229bf374f5a701c8c7da02d98dc301b299f94f03000ee5a421ffc202aef3f90e90a602d0d3d76d) (W 0)) (W 0)))) (B (B (B (B (W 0x987f030b021e0be358cfd31f8be702bbd42addd42bb5d00181f2ef0192e3b501ff0316018497d67ef7901ef79002a6fd2ac8fd2ba0f90181de987f03010180030501800314025301a98f890194c10280bbd801f491cc1b03000237020c010302800369018003790201bd013a020b0226021d01eb96a91eb5f502dcdadd67a0ae53030a01fee8893fdf14d0df14fcdd01858dca019de9f334b0be7f03213eccd00486e60491e401d2898e3781b125afd002d3f7ab01bf0301e70180030a55d69002cd9bfd6ec4e307031a020115a84ebbef20c0f04e868e01adebd92f032601800336018103030288c89b01afa4af03030d02010280030004810300020801810348028003430481030802090210028103277f80eb0195f9a974b4a70187fcef27032701810305400320018103390180031f028003480281032b02810307028bcbd40af4b514e8c333fdfe018abdef018f031c02750201d2021702287edcbf1edcbf018097a205acff0afe1f9cfe028ba8817f034f17b5cd33bceb0289b2dc028adaf80185bec674dfe53f034e02000201800202ce026e0598de4dc6880388afa201a4bf2b031501800309020195021502430259018003001ef3e70ef49602bdb6dc398ddb3a83854ec1c801bd030512dc8402b9bc02c0e641fae2688ca433c3c03f0301014202430201b60180030802010181030b02fb830184fb83019dbbc433) (W 0)) (W 0x917703287efb8754f9f64290a8019e9abe2ac9fd269f837d0300028003010101981efdab3a9ed101aaff910185abf5569f9f0cb9fa3f031d1f879e01ab89840185b5e856a9920488cb4aa1b75f030f021b020f1bc6c702d5f9c4028ad38c01acb9e018ef962f031301070200022b010d02020103011f0180031202270201026001fefafa1ef6f701d3f18120a6b105d59e018f030702800377010101170100012c01feac8218b69303c70192e7f601a2e5e901d5f5ee019f032f0101010f0104021201003ec5d113bcb402c495fb07a38e40f28248f0fb6aaacf7f030602340111020902800309021120cbd346b1c30e90b102ec8ebb1d03170c99db5698e6309fcf01d5b7f50f0305021c020d19d7d7028b85b91ade0185a4e2199ddd028f03000bdff40289dbc70184eac703ac95961b03120206023e0206021b3ea9f70f8ede2691a3099d9301c3c5f001cfe9a801dc8fa901f703000180031e07a59114b4df02bdb5d95694d85492c23d03164003021ee0b514a2b002bda3aa5682a931dafd2f035f6cacae039785b102e58d9107030f0207021c0201df0101930123020701acd5b34dd0823febf601bcd4bd02a2d7855d035c02310235026a33c3aa35b627cab002b588a8689cf82f033c02019c02570125021d0207020010f0b209bad001d590b51303216defdc01cad7f80303620225020f7effae1effae3f80ea2ded)) (B (B (W 0x342028d9601d6c4830184f0be1693fc4095fa01cfb5b36f037f01770128026803fececd01fdfa0181b5950d030d0225022d022e0201b80fdbc301ab958a5385ca02850339022d02330219020e022201fef9ab428bfe11a9c12a80d313fce3730347029cdd7e9c9301fea283019da4dc028ae7c81989a15f030d0178024c0248010c0101ca06b4ef09a79f02fbc0d903c8cbbb33031e7eb6d301acdcd75eca9d14d5e413faa70397ce813f03650209020e30ddee34dfd00fe8018b86c101b3919e1ebea73f030034c1c02983a826a5b1028b90f401fb8aa35d030469e7dc06a5f8488d4dafbf04a3c3963d030906b2d201c6a4f701d6abfd0aa6b401a2b2e966ec967703066aa2870182b853c2a701b2d7ac24a602818cf95f030401810316400342020d02039559d09a2693ac4a9701fe8d8553b4fc1f037f078a8701cad97f8c9604c495019eeda16dfd9f01bb030f0180030141030d0481031902810301a00280030b0280032b0281030d0281030102800300028003480281030b0181030901810360018003017ee5f301a59503e58a09d88101cfc5853703050281032640030102064003374003240281031f018103330180030c018003330181030b0181033240030106ecc17eeed046feaf66cecc019df5b241ffb51fd285438bfb01ff0314078b9f05dbcd7f8dae04c5ad01a9c58a429e931ff0e37f033e7efd98718a) (W 0)) (W 0))) (B (B (B (W 0x8ae60197d1cc70dbd8038f03040280030c20aa865682c35e81ad01a9b5f853030001ad9aa001bd97f302d4818a23030042a0a056afa45eae8e01a9e2d901a30305020f01723f97e003b0ef04d1e701e090d73595ca1bbea702bd0300048003030fdcfc04b2af02f8a02dc1fd01e298c901c70300048103000480034102171fb3af01b69ec80df3b602e6e5830f030e0281030a028103240202020001988101febb9b01d6b2c201bbbbed708b8e03870311021809cbfc6ad3c86ad3c209a3ea038493f12f031002800329028103080281031a0281033b01d588a601e5eb900303080281030301810304048103000280035a02800307040301810300028103157f88a707bac570bee26b83fb38a6fb5b03041eeddd018593bb01adb1c469d9d9019ce68d01b303080181030102f2ec06d9d606d9b503a6c99202cc84d4018f0304048103020281031f048103150181030002800316028003000481030b028103030481030f0280032241dcff01ad8df976bd9e02d2c6f04b03001ffcdc55d5991795a80395c0bd02bafbff018f0314028103000181031c028003000480030104810316018003090181032b6a9a2aaec902ddcf69b9c501a5b38e019b0300018103030281030c028003050280030d0281033e0281037204800349025202810301cc02360281032b0281030402800303028003170281030a02800300028003030180) (W 0)) (W 0)) (B (W 0x80d30183d4a0028c82d31aae975b030702040206020402050204020102080207020d027b0480032b028b81897eb5ca0197c7d43d9fe13ef6846df492019f0347020402050209020e02a4a7ad03f5b247cf8b0499f5cf530308010f028b96c87ecb9201fecb8a23dabe22fd9e7a95ca039b03057ed7be1ed7be228fdf028ba380029cd39f75030b0185c3c17f9de21f9de208d68f54ca971fdea11ac6984692ae05f703097eff8f29f4c001a9d7f10c80870686950185a4e11dcb9674e3c202ff032f01ff90e012ac9d54bcf755e8fc7ef89201b6030601fee29a489af7548eb155bab648acad01f6dd8502b70351048003050280031c0ffda37f98d72a81a401a9f1b90c808706b9a51df1c27589ee06bf0301cb020201d6f0874289fa72d3c3018ed0b017036c0480031e02200fcdd101fee8fd3ee8fd11d9d901a9c1e73fe9fd35b9e9018cd29504ff033a02031ec2f002c2f434c18b0fa7c805c99bc1028f032b020f026a021e02030200020f0880034404c3f30799a0019f8ca338f8cd01d7a193049e0301db020a0226020002019604800300088003030480030301060101010f010005d2981499eb24889b01b3a7ef028aa98601ebdf01cf030d1ed0ce0bf6e4298689028afbb20181c5ed73031601090254299b847fc5e9028b90ad0186036f020048b0ed7ff0957ce4cf43032d0217021a0201020018936b94d241c3) (W 0))))) (B (B (B (B (B (W 0xa3f6bc3d8bc6019703590180030906ccab7f87ff22f18410f9a6018092d803b3f2fe3f0301a1011301fee0fc60f41eefe903ac922bd8c80593aa3f0308020c1ea906dea401fedec423b8bb02c6f8a018a7dd01db03013ec3da01fec3fa0191acb72ffdad01e9ed970184e9bb02db03007ea5df47d9fd02d4c2b472fe8f01e8fb9c5b0301910203b104800300048003040180032d020702ebeaa05ef98a02f6931fa1ef2d036d01170280031b3f84852f85bc7f848154cb947e8fa34296ee01e703018402d2ae03fed2e80db2b901b494cd2586e101ab0301fa04800302fe01bebfcf3eb9d101feb9f10191a2ae2ff3a40184dfb201d703283ebab22ebbe902a48be861add5028b85f001c703028d3ef3ef01fef48f0191dccc30adc2018599d001ad030c0203b001acba01c9b8f3018af1e741a0c44703010b91cd119e48c5cd68cbe1028add8301e303028f0480036e02060215025303a4b901aa95b61f878902dc939b018b0302930880034d0480033504800314020f020b018003740157024a0280031a021102800301883ec7893ec7860294e29c02a497be1e0335020b02460132011702fca201f9ad11a9ad54968601a389a0028bc7e7019f032002000191d6a008bed901eac0e9018593a40f03050180030a6af18d01aaf8a5029288b008afa40185ff961f03290180031201858be229bfce55ef8d5db8e740b6bb3703) (W 0)) (W 0x28103481eda84028bb7976ae19903ae9c17030e02800300028003181ee9e826f4a00eea97018598b2019d93d363f5e00189bf9601f7030b41034372af890184c5a001fe99e0018bbea64ad58611d6de3f030105adae7ec89d0ec68f0184f5ed4b9ff8018ab9d2289cba53f0e501ff03027ec5850ec2f70184f2d501d5d39a019defed53edcd03c7030502020ec9920184f8f03eca920184c19552b9b755dc9b19bb8f018fe98901ff030002800302020b020c02080204970231020183022a020d010a027d0202022b0201ab01fe9fa101c7ad08ec9a7fa09601e3bbcf3b0332048003317a92ad0294b809b9a55bd7fc31ef8909d8cc3f031e0206025b0257010801ff8aff13bfd9198fde0191cccb45efe73b0308020e01fed2c601a49bb1189eec01ff9fa60cf9ef3d030c1993a401a58fe9029eedb30703260103026c1f82eb60fad45ab9029d989e54c1cc3b03007ef0ea0b9ec30280f0ea519ce6018ee1922f030702c08603fecc8940dde773a3bb1b0323021402bf91f13380fc01c4fc8813030e02bee59601e3f0d901ccc3e938c5c82b03060180031b40030402097ef79d018c9df34bb4d312b6ab2703017eeceb11dade55fde6019ebfb95495b3018f03003ecfa4018bf7884b8de855e1ad128fc001d1aaad3f0318020202000203028003011ebdc82089962585d901ace3db0197f6f701a992f501af03000480)) (B (B (W 0x10480032a0200020901100110022a02000228048103000481032f0118022702110105011001260280030302810346028103190281033f04810300048103003f978618a9a201ff97a613888f27bee45ba7ae02d703020281030e028003010281031702810306048003000480037602140280033501450102010901290201c502fef1fb46ecd10eeef47595a80ef0f0670301ca0231020197025647908069ec0dced202bbb9f775bf8203cde9019f0320015919acff09dfde05d78f01ffd9a10acad10fb5c202afd5c603bd031509fd9a01d394f40692870280949915c9b004f1db57a29303bd03267ebbdd0de003ace5a501d1afff01a303150207048003220107010001140102010001fdb68f0ccce402fdb4f70d032101fcf4cb3eb8a20ccce42a899403dcef843d03104781ad5b990dbfff01d6d4973df7f86896a35f030401490153041501d2fac91a88fb01fef2e95bf7e8019503021aa4ca01ff8eb83f8aa85c93b72d030b013c01d89c8b01d2d5b206c9ca1ec9be39ddca018d8db516b1d17f03100201aa01fec2aa35d28d33e3935cfcf701b084d93703028e0201ff010401019302ba96ee0ebfa00482c3a235d0c73303018f025f012f7ecac202cabc5ac4da7acccb7ca2ee0184f09e3f030f040282019cabb23ebfd2028b8b8f06bfda6abc892a90c46c95db01df03090edad52695af01d6d3b355fcaa01da86d8) (W 0)) (W 0))) (B (B (B (W 0xf2a81281bc0185a3f554a8e201af0300028103050494980ee49501fee8b309d8b1018589fe40af9d01db031b0ee5833ee68301858aec40b08b01d1d7eb570300048103120480030a0481030902800301ba01800301fa027f0247048003010280030401800326010003ab81dd0afec51ebe9a19e18101e0c0b313c7e45f0300010803aaec980ae9801ea8d519cbbc01e0aaee13b29f3f031c048003080180030902800301b42ad08b1eff95019ea8eb02cbe5cd1fd6f60297031d5686ca7ee4e564d502be9ebd01858ab73faded03c7031a3f8fbf0fb73dfa019ec9b7028bdafd1fd6f6038f031f0201930480033e020002030200020a0eddb10386b514c5ee018ec6cf038ca8d170e5d25f03000185a33f85ab0cf0d901e2aa02b1ef800185ab8501be03020201ab0fa39301febed901e599f801ad82a258b88b04c5c25f0374010301262ac1ed1ef0f7019e8caf02cbc9911fd6f60197031e55f5be7ed3d902bdfca50184f9ab3faded01c703173f838831c3019eb0c9028bcec61fd6f6018f0362028003230218020c02100281032a021f02010223020d04800304028003050280031a04810300028103050281032c0280031306ea847eb7e626ce8102ffa99509abf43eb7d9298d8501fb03000280030a028103020281031004810301b1028003020281031003ca20cd831f83ce4fb0a1328d019eb1dd01e6afbf01f70301) (W 0)) (W 0)) (B (B (W 0xd3b10297030a088003487ef8d00b88b56af4ff02d2949d33d684049b03140222088003160102b201640280032001040480030201dc939a0ae6e4019f849e41d69a2703000214021b020702090137022602004ce6e101ff9adc1a99cb569feb0b93f230d1e902e7030b020b03fecfa819cdf57bb30289d6bb2b0300021e048003000200020002010200020b020202030214020b021302357f80f44293d729f5b301a9d9d60c80870689df1dcdee74e69a02ff030e06eae101feb8d301d6b1b103c2a90282ac8501cb032c0203ca026f0209022601fed4d309a9fa089bac01d6cdb176e8ad7503030127026402110203028003070106011a021f0187822ad0c7468d9802b2fcd709d999308a9d02bd030955c8ee04d4ff9724fc8a01bced9f27031301a99bfe14a7ed0282d3ca01978798078aa53be6d46f030801edf33f98ca3596e168efb33683ca14969001c3a7c906af031707b1db09d4f47fad02bef4f472af873dee01db03018c04bdbc7f92e920dc926b8f9803a2c06ce8ea29efcc5690d607af0300010601fed8b441eb8701d6d1920481eb1ef8b468939e01d7031e20be9b40ffb97ff5e359e5c547034729d988419bcd018083ed0d978c018b032c0480030a020c0122020199010e0119088003020480031a022e12a4a514e19e3fd8b4019ab4ae1b036d2adb980190fd01d789fb1fb19d68cc87029b032260eddc2a) (W 0)) (W 0)))) (B (B (B (B (W 0xd4ad04970333020902019329b4a702f7a25e8b02e8e1f704fc8302948d8402b703380212020c66a67ed9eb03cef28007abfa01bd9b990497035808800307020f018598d20ef2f0388fbb14dbad06faf801d284bc66b0ba02ef030501532a8af602b9fc6ab6c67fbafd01d183f90b9ed95487cf03af033202340201810223014c400301019ba7019c8c9c01e5ae950b031e0ec282069df402bcd3e45d84e301b08cc50197035903d29101acbb03dca001e4d1dd1703480180034c018003074003060edea903dfce0cee06c9d401baafbb0afe8801cfbfc97f032c0137012301160181030d0181030002bb8a019ecc8f03dc911dcfa82fa0fc03caa6d63f030b41030841031d41036f4103347eb4c9028afffe08b78a7edcd234b2ab72dcaa7d034c018103130200018103019841c8b801feb5e755d9aa02d3e09c0f031f40032409b91596ed6a859d419caa01eae3c602d1b4b83f030140030a020a01e682c44dcfcc019dccdc0289eebb0f031721030902ffaf0596840184a3f302b898b701cedfaa2f030441030401800301020740030f7f89db1f89d729b0ab04b992419eac01bdc2bb01d7030840030b028103000181030401800305018003004003667385b602d5db468f977ed5eb05b5b90180d7ec01afd0ce7f0329016502800302400308028103020181030802810300018003070181032240030616bcab03a3b1bb0b) (W 0)) (W 0xe6985f03250280030a0280034e01200480033c7ee4f7018fcffb0fc8d026cb9509d785129bdd3f0302011f0145015501029f0201d2020402220202f602320202ae01fefcc93efcc913cbf03ffdc97da9d0570315026f02800325020102020264020001d6bc8871ff0289d3b560cbb61703146bc734e088028bcad94dabef01adb1af02c70319088003346ab69b06c99e759292019cc3f502dbd8ea0197aca7019f0331022601d6b9ec6fe302e8cdcd01cce61703580207012306b9e90184f0aa0196fbd101a3e0d506c9e802fad79b3f031e021f02190212020902413ed7c402b7c3fc1498f234a0833fd8c46abcc25f035002800304026b026722bcb60184f3f502bd88a055e79f019a8cde3d03240262022b0feea8018ee4ef08c07f8bca0eaf8a01d3030005eb509101fed6a632d7c3530302023201fee78110e2b741fe96019e88ac4ccaca570301800480030555d9b437bf3eb7c7029df0a20f9da83fb8c702fdcdb902f703019004800379018eaef37ed2c801ad96ac4180834b0304020904800315010a010101717f95d31f95d3018ef28044921fd692019ed6cb770324048003700201d0020402050480031e020a021902140201b30274020002030200020c018edaef06febe7ec201fefede4295e30fb2d509f2dc7f030183020802fdd201ff81d601d78f917bfed841fe8b1f030204800304020302060216020302)) (B (B (W 0x3030280033b1eeece0eeeca01f6b419edc302d8b8b90189c48501af03490481030004800308010808800300088003080881030601fec5bf3ec5bf1ad93fc6bf03bbff8137030601ff8b8f04b5b30ea68b01f7e89a4703180480031308800301020f088003060281030a048103160480033b048103180281030a048103435f95c002be9a1a91ba11cbcb02d3cfe101a7032d048103221eef815feac102ef8533dbec0aaaf302c6ccd301e70302028103100480030102011791fc1f91dd1fed9855b5c301b1aaef37030d02180280031704810300028103080281031c028103050281030134c69201beb0b20282fcc601df9cd158d8cf5b031a01feeca2028aa6b53398ca0b03090281030e0288d20388cf1a87c07ee99002d3bbed37031d02010480033b021a0401020202030434020a0481030408810363088003001ef9e051d31fba9f02a3a6d202d39e9e018f03003edfe501fee08501e4bd02c1cc018eddbf02948ac3038f033c020202000b96dc0f96af04a3d001d2d9a801dcd0f155c18f0397031c0215020005998106e48617ce916aadba01fed9fd019703000113020f0210020002070202020f02110204021c020107edea6cbfaf0280f5fb01cb99d90f030f65af14a5c43ee5b75ac903adc0ce019c93ec03cb03130881030f08810300028003290280033c08800305021f02800305020302800302020102800303) (W 0)) (W 0))) (B (B (B (W 0xaed39261f447030402000204020802d1c214b9f301b19b01bda4b401b0aba93b0312018103060202028003010181030d0280031d0281031401fed7bf3ed7b706d7c72aa8a96199f822aaf315aef502e3bfda06f7036b0281033d048003019d02632ab1e83ee0f63ee2ae2addd501bdc39b02d2ecc2069b030204810307016701fedf8c05af9902deeb01fee4eb0498fa01aed28b01db8b06d6f803df032801bedcdc55fd917edbac589fb97ede9c56d4eb01f3032704810301010301320267020801337e81ce4b56a2c001d5f8e441d8800387030b02030480032904810305048003150280031a028103000480030402810301a70fd7b13ef4d201fef4f21ef5b03fa39e019ccd9a01d7031001febcef02bcce01fec2ce01aeafee5303140281032e1ee6d04be6c01de4ff26c8e20180c19502d2f7fe5f035f022c020a3eccf501fecd951ecdd314cba612bdfe02aa80bc72bcae02df030061fde93e8dd87e90d001a085b402efa7dd37033001800357011404810316011c0185b509f9cd35a10183ebd15e8bc157cefc7703460fc9c312c2a069c7f57fe5e8018b030035da01fea99b1286c868d0c57faa905b030920c89d01d5fa99028180e743032003848201d5d2a50280eced430303d7028003021ed59a0ed5964dcafd4fd4c41badaa19d48f03b1e5f701bf03033f8e801f8df9019cf9c74dafe1358bea0f9e88019f03) (W 0)) (W 0)) (B (W 0xf2af4aa21fb2ee028bbdf1019eb3a702af033102320211021c0135011f021c02000202025d0203020702360faf1f8fb354bbe839e0a562fcba01eac3a601af032b03fec89753f48c3998c961ed822b0305020e048003216281a603fe88e101d48bb14e89f61b033901c6b0ad3ebea2029b898a01ee893fbfa201b2e2d8770320018003050ed0886acbcc1ef08803c38e9717034b7f89df03a0f201a9e0d0019ea9964cebb401ad03090480032602d3efb702d3e2fe41d0be0183a2c61b03070480032a048003180f95c601a9eebb019eb78120defe02f7987d8ee602b7032904800301ec020302800301be0497c402d3edf102bcfefd019a83bb4d034102200280030501b5c5dc0183d89c0280d89a01b4b7de018703084da7ff038ab9c0030306021502ecceb509defb0193a3d225030409d1b302d3cca102bcddad0199e1eb4d0315021602323efc8950e7b702859ac70185a1ea21acc105aca15f031b028bc8e401e2e1c505030104800332020e023e0480030801ff88d11f84ca38978671f7834297ba37a2f303ad03490122028003017edde4028ba9a601e2a2c913035202800301950206014e02723ee18b55f39402f8bcb61baed31b0372028003000480037f0280035602090280030302800320028003160201021b08e89d3e92d901d68bd401feabb701cadea32f032702800340024702180180030f048003380480) (W 0)))))) (B (B (B (B (B (B (W 0x232931ea5b853eccd7fa2e501accbcb01bcccb003a1f301ef03021e90d0028af08c53d7e54edd01acb6e33b033a02d5fb3ebcc501a9caf002db88ec270303028003018401030480032e0480030101010280037b0280031a048003070280036e6dd927e68403afe0fe070319028003090280031b02143ef9bc0fdfb501fef9dc08d6cb54b993018eabc426ddbc01ef030702e09401858fef7ee0a4019de8ed04e4aa01d6aaa101b703320219020412afeb01d7f0bf03033c01fed0f053bee073d1b901d98bb1018703003eb6cc3fb7cc02bdb8bc02c1919927030702050184e4802997ec3fd9cd0195dca301d2a7e20bea6f0320015409dbc51f82d37f82e3019eafee0185b19d38a4df2e85d3209b9903f7030102800302048003040280030a0200022302080480030029bae17ed7991ed7997ec19b1f97d802d8b2a934c9d801bf030c02010201c71ee5ae07989e54acc102859eb601beb0a7018088d35f0300023e02100104011102003ecdcf1bddcf7ecdcb019dc5d702b99ad134c08a01bb034b0fd0e202d8bbf532e7cb4303000f97b701fee5be02d7c99f32aea00187031020a4f70481b78f2ea9d4019593c4028703132092b4048192892e97910194eebe018703110205020b2982c87be6b81b97e701f8f09d69cfbc1f0329020042929e0280fcfb01aba8f318f9a10f03020280030502020203020c01859ffb54c3) (W 0)) (W 0x302028003000181030e7f82e10cd19b1f82dd20ceab01ada8f01bd1da01a9d88a02ef03040a88e90c9fd01ed1921aeec401e0b5e46b03060c8ab31ebbf52087c301ace2881ac48a01e0b5e401af030d02810313088103060481031701ff93921ab086019fdf3f938a1285dc58c7fc27b8fa01bf030801fef1811a8df57dce3ef0f911e3cb58a5eb2796e901aff7db02ff0328048003010202e00f85fa028187fa01c689ed0b03110202020302030205019a06d1893ed181298703c2d5b402d793bb01b70300020406bfc83ebfc017c603c2c3f302d6f1d3370308020a010101040102024f1ed3c20ca280028bb0e401e786c373d8a101ad03191ebefe0c8dbc028b9ca001e6f1ff73af995d03060480034b01fec59d658e01e5a0bc028ba29258becf04cc863f03220f94e43f94ec018f9ec31287be42ac893cb7ae58c9de27badc02ff035501fecaa61ec69f02dfd87ec6af029ed9dc71f3fe2bc38801c9e302ff0300048003360383fa7eead1029efdfe73f9ac2a869e03cf913f030a10ef8d3eedf407a0e701feee9401eaa4bd548cbc09d08703bd0301c20105028003070122010002b6be7e9d95029eb0c2019ce4d201d589b10193dfd377036803feceed02e887019dc7e438a4df01a9030f0114012a7ebca303febce36cc2ed01ecbb019fa1d167035701feb28301aaafe22493b00184dcc601b197f04ef9ec7b0342)) (B (B (W 0x1f0301dc14b48801fecfcf01ff99b801c5a2e14b03018102dd83fb01bc9baf03031d028af7bd0eac982bf801d6a4f655cded01d9d89b019f033d0255021e027502360201840480035401800300020702030212022e0201028003007f89c91f89c9019cf5ad02b9b638881fca880195e1c67f0341010001810319011a01800301a401547885428af83ef88d02c29df905d7e801d58c0198f2a602bf034a02800303ca011e015904800300010301077f98f627a39e56bada42abd612e2ad018ead833f03222ab4f03ee3fe7ee3fa019f8ddd028bafbc4d8a990397034e02800306020b01aaf37ecdf234cc9102cdec0397e58801caee02db0301ee3ecdee1f8ded3f8db5029c95a510a2dc5b030a020502172ab7f520b0b41ee6ff019f90e24d8d9e02d2f8dc02db030604800319012e012504019604800301048103000281030302810300028103000281034c0280030041f3d206e0e001d6d9f454e4e30ad4ea03a986a502af030d04810308048003206ad5f22984a201bd88e607030004800301028103000481030001d6e6de54feb702fa91cc07030002810300048103090281030002800329028003000281031d7ec78504b8d6e65de7d40703030210048003573ebbd30fa0ad01febbf34ed0c401acffbc25cee2029cee9503b7030006d3bf7ea1a226abca03fea9a155c38611ead9018cbddb01bf034b0201b60101a601) (W 0)) (W 0))) (B (B (B (W 0xff3a70f8ecd27a4f601add2b64eb2ba01a8f5987703029c048003061efca23efca001b283ff2792c901adc0894e8de001bb0365010a01180104013b023002373eee827eedfe019fd79e1cbd028bb9c001ad03110280036b02000214024702018c1efea84faafb4dda9a50ccf7028bc9ea3b0301a72ab0943edfa27edf9e4f8bf13ffaff5dedfe028baae012e9b403df03033ebcae7ebcaa4ee8fd3fd88b5dcb8a028b87ec01e5d38403b703127eb4fa1eb4fa4ee1cd02dbbccd028b80bc1294ec5f030002113ef2bb09c7de4f9f8a408e9820f65e8197028bbdf901df0353028003000280036b02300230024e0481037402810329020a0480036104810322088003020881032c78c60ef8c40280fac401abe2c8330304048103083ecaa74aa41eeac401cb95f103cec9ba01a70315088003030480032f3f84c80f84c8279af126b2c101adc8b127ebef0185aaa92ff5d902ff03013ea6d64ed3a53fc2b302dbaea55db5b2028af29401be035e021e0280030301800350011702310181030a020c02810316400319021102190480030a021002110202027701126dd24280c53eedda53b3ee01cad902da9da60cc1b701ef030020bbbb1ef286289e8402dbf9d901adc0f705978d01cf03330157021b02060202020620cd9e01d682c601a5ab9413030f020314a0b41eb7fb029f87c503fb8de40293030102101ed895029fc7f9) (W 0)) (W 0x985bd4b40f03013ef1cc1f9129d49633dfdb0185a0b840b1d16f031b026f74bff601c6bf0ce58903b6f4f4470315022e018003000203020540037f20a7cf10efb802dbe5ed01a0f2a759030640036a0180033d64add601accb8128eae101e8f49302df9acf1f03010157018003080280031902800301911e9dca01f0b425ffdc028ae98c02e689df37036e02800301e201190202af02000270028003050202a70273018003019209c99801fe92bf1e92fd01fd9ed301afc3c81f0303020040030201fed2f501b78afa1eb1d050d7c42703011aa93e9b9f3ce3a101a3aa8f048ed2ed670301021c3eb8fe02d1c5ca5bea8f0184dedf0f03190217020002350202021802030206020302210211021101800300025501fda38c348aec038fd09012929a270302027802270205b802040201cd02210203027b01001fe6de0bf1825ea2d00184f7f1019df9e51f0355020c0201020c0201d90200026502010201c5020801febed602d88401fec2ce1480fc03f8e401d7b6d531ba9801fb030401fef4df14b78504aeed01d7ecde31f0a1019b032606ffe129d1d109c1a003b0bd8364c4893b030002019909b0c701fed3b37890c15e84f901ab8dbe5b034602040201b7024b020902080200021d02120211020f018003030202040602010214020a020d0204023f0208025d02030227020602ffc90effc30ef185028bdcd5028181c3)) (B (B (W 0x93ea2487e00281a6ea3eb5f73d030801051aaeb8148e7989cc1ab302ae80d104a2a001b703030880030302031aa49f09f57d97ba109a02a9deb176031e018b9b3fed9401bf8f01808c980ed69b029d030f010b013104800337020402000786ac0bafbd04838a9f178ac2028d031502160201020a02010208011301067f8ef701d2cace7bc4d923030834c9970d969102d3fcdb019dd7e902ccd1b818f9da77031a14a0d547c9d501cefe9a06e9a10af6aa3fb6875f0314020402341ccec77efe840cbdbb54aaac018180850184c1de770301018003080180035002019502300184cbd939c79e34a4960494b5a22d0301820200428bde1cc9c031a9bc01a9d1de02fcf101f2cf8201b703010245021b0180035c020a16eb911eebbb01feeb995e8201b083a53d033d4da3c404cc8ef9030301940185988d01bdb6f228baf60a93f904b69960ba842cbcf201f703590480030407b6fb1fd49401d7dbea559dd42cbcfe028f030604800301a301a9cea801859b9902f5bf028ac2c747b95a97d101bb030f02130efdc007afec3efec21ac78403d885993b03130104020545fc47fb8a0185878622c4e27fbab276ee8901db03260240022c7efe950cbdcc54aabd55d6c22fd2d6018598df5d9eac01ef0312021401eb99e332c6f416d3038ef0910f034c018003060180030e02130234020313d5f7028af6ae55bdf303f3a1c5018b) (W 0)) (W 0)))) (B (B (B (B (W 0xb4b441cf84018cf3df2f031301fee1fc01d2dcae03de8e2a9dc136e59045c1b401af030441031340031f5e8ac41fd39b29dbd33ef39f04bc81ab37031e028003000181032501800320026e7ef9f455efbe5f96d601bdf59f3e80bf019703510204024701104003080222018103241edfe5028fd21fa0a4028baba702bce3fa1f03370104028003167ea28421f401bea3b87afdd35abcf401efeb806f0301c227e001bea9a43ea7e80587c355cbc30283f5f80295a8e701bf0341038dd31cd9d87f8de30ccd9a01add59a0ce8b578dfff01bf0301a4048003293ee39f7ee39b20acd004acf702bacdc169f4c501bb031d04800301eb018103020181031b0180031419e9da5aee41ede13edaf605bad13fdbf602bddce6749b9801ff032006ffc938e5883ecd9e02869c8001aaa3d738b2be01dd03130206020b2082980f81af068ae103b7c18c3303030201c60201022302800324021e02020203021c010e7eccb92095ee1eccb909f7fa2a9ea62af6a279b7ee02b4d4fb01ff0301bc41df847ecca102a3e885018cd5be1ae4a501a7033601fecdda41e0c53ecdda75b3b93fceda019495e628c1ef7f032701210481030b0180030f0481030004810331028103090180030b040707c49605b4e9bc01afd7b7070301018103000281030e016d0201a801800301a0010901237ec09e09bfc92ba2863ec09101d6b98c0eeae867fb) (W 0)) (W 0x4020502111edde01ee5d87ee1aa03e2e8f00f032e0189c73eea92088dd4029ea593038fd0f92f0304020202070215020402270203020102010214048003363ed1ee02e2f69901ffa9d57dfcf60f032c07ccf63ed0940184fddd7fd0947f8fa4019b034631f43fa3990185d0e20180a3990180b5ae5b030428c33f99e80185c7b1018099e80180a2cc3b031f10b3b97eb9f5028b95870280b9f50280d1e4029b030858ae1ed4f41edcec03e2e084170308020202027f8cba1f8cf442a3d93fccf43f91a63b032a02280205022c026f020702010200021a02080208020702067ef5970185a1df25cedc0281c8b3018703030217040b021f010206cdb4029e869658f3937dbbc201f8cfc10191ace43f030401150880030f029df4a910eba601c59fd43cace402c0cda91f0304010d021d01fedcc3028bb5d34d81e31303090ecbf70ecff3029e86b6028baae8118fc001f0d1bf3f0300020002010216028003070206018391da7f85d9329097028185d90cefd53703110221022e02028b0101c007f1a3028bc7ce0eeadb7eeaca33f9ee5e8b996f0313020c6384a17e9fa51feae732e3a4029e98e60296c3963f032c77e058ac028bb5bc0280daaa028192ce3b034d02000280035601010280031a01859ccc1eeec446dc9a11e4a2018db49101d8fcf001bd0306021b020b020501a2bb964889029e80e711efb70280ca872c99)) (B (B (W 0x8800302048103130481035e0881030a08800328048003140cc88f3ed2df01bd97d32ace991703170480030009e1f61f8d8b01e9972fcff20196bfc2158ae855f6f901fb0300023b048003010480031508800302088003485682019dbdd46db4ba01c785f3270355048003193fa1fa07a28230c1aa359fe420af9801b3b989059703000880030102500200021b0230020c0205021075b5d70194eebb01eaddf76ae5b81b030a02180201ba01e7cc3f81c41f81bd16ea9a0da7e834ffae02b1df8329cd9203df030801e8b13f82a90782b116eaff36f6c46a80a8028891f103de03300149020e0281030004810317020e048003000481030202800301a42ea2887ea0cd53cd8238f1bf028aec8f01e9d4c077031002000180032e3180b401d6facf019ec8880e96f9018703010216020c01d6df91019e918c02cbe7940dfbbb0f0312020c40030a0ac204fe9cf13acfca0b0318020302808809f5ae31bad701d7c201ecc682028ce099029f03010202020c02800322018003018307ca8834a49f7f97eb01e2d547f0ce01b9f4cb7703060202c42cdbc601d3b1ec1effd957cc1fc098019ec0d13f032d0180034b0298b26fce2ccbbd3eefd6029fbd3ff0d602bdf1c601df030f010e02112ccbcd01d3a1f31eefe047d31fb09f019eb0d86f03230180030e0108020a0107021d01013ebdb101d2eed00184e29a55cfba5cf9c167) (W 0)) (W 0))) (B (B (B (W 0x1a5bdd3edbe508cab97ededd02a6df56d5ac3fdce502ab9de401ff030e01200180030289010a010701030101da048103010281032d01320180033502420281030a04800305028103000281030a048103192795e50185a5a872aca70703073f8ba30990e220d4d30294b693470307028103027eaceb12b7ea04a982cd4503147e92c31fdcd0129dc204a8e8a53303020280030c0281030f028003063ebaa019b9e22083d004a3b1ce33030001800302018003010181030d01800310018103030281037c046b0219023b0481030504800300048003000480030e028003050185b0e00eb48a3f8b861a8ac801d8bcaa01f1031b0230048003000480031e01fec4cf6ac2d601c1b001f88ddd63030002810300028003020280030104800302048003000480032e023602dbcc8d34c2a903838402f0cac42703040480030e02dbccc41ec4f20184ead014f2ba5495c901deaebd03ad031902183ed6cf028ba28c69a8f40dcb9c029481bf0197030004800300048003286afecf0fe5833ef98c01bc89ec2b03000280030d04800314020202092bcb028ba2871fdefa01b5cada0d9fc801e5dbf202af03000185a5dc7f808a09f4986afbde5da2f033b8c003970328048103030281030304810300048003000281030104810301048103000881030020c8e709f3cd41cddc03c5c083330302088103060481030c11e901e8cb258bb50f) (W 0)) (W 0)) (B (W 0x3053ede9c028e85028ba9da02bce2ad018b030201fefbb7538d29d1b103b5800185a0f8019dfda1770330020192020929a6ef06d0d4028b9c984dcea71b031a02000480030a02170207022e06e89d14d4e21ef08401e0f29d01e4b79b019b0301b103fea5ff25c119a4cc5690d5029498fd0197033602000aabc43eabc055bec20ed6d40396e29d0294f78d7703040a97a53e97a13e989a019faa9a02adf3ce01cae2f73f031008800306028b95b67eca8001fec9f805a9d305b7a141abe501bab5e606b7031f088003000206020f048003091ed7bb0efbdf028ba2fd1393fa02afe799670322028bd3e501889f3f88a705e8824089a7019982c001bb0300028bb4b568ef3ee8f711d9d301a9c1e13fe9f735b9e3018cd28f05ef0308088003100202020402018405db8f02ceb18702e6d2f90b0307020a0206020902023f98c11f98ba6b94f80fa8c901d79fe533f5fd04b70302b37eee951bf4ff07a0b33eee8801d6e7831f8ea568a98f03db0320088003018c7f8fb97ea0f534bac226b5a63303220480034e0201020a02400203022c088003080200020a0f88f4429be333ca0788f21a88814eb2e0028a90c77ce1ec07e7034902030212020d0205021e021d0880030c09d2019cdde00390a9019eb7e201be879d1f030002220206020302000201020801acfdc829aaf740bfab0184d6c50d978c019b030402dba5f454) (W 0))))) (B (B (B (B (B (W 0xb5861b033b018d8d7f808a0f80a924e5ae2a84e601b1e9ee4fcbea64f79e02ff0303020004800300010501fea8de1ea99c42dce702eb92e501a6d6dd370303021d015602800300048003029c020f023b029fd641c4d61a8bbc0980e501acc5e101eeaa8f7d0337024b026101898d7e9a8902acb502ac96b32b033026cecb01fec4a60de2ca549cbf01d68e92670345022e02281ec3820294f2ff26a0fc0197a5c80f031401800303020a4d9cc901f3fa02dbe6aa4fcba52703000224012b020b01310201b201fea6ea19b19529b2fb53e9e34396fe60db2094d77f032301477eecc53eeac93587d8558ba401a9f8f40188d3a903e6e342cedc01ff030181022f0201990280030401bec2ff01febda10191a5de54f59212ae8a0184e2e2019f03311ebbb87ebbc847efe602d4d89d73a9e101e9918502db03790201af0201020d02d4e0de41d6f00484239e9602c6ddfb01e303018702170ac0f30185b38501d2cd890f8da5078db32cab857b03030201a102600232024c0397d64cb416cd9301d5a0920289e8de7303150227020b020c021a021f0212020001bed3f70191b6d602cafffa45030e020c021c048003020201022c02000193d247e0fa058ee0c40b034e028003019104800350028003020204028003290200027c022c021e0241026c028003060280033904800377020202320200020101fea5a03ea5832df6bd02) (W 0)) (W 0x1d3b6f76a808e7d034602090eb4f733c3c101feb99509a9930184dae05ceacd0186bd9f01f70350011f024c01410102010f028003040163020f19aca413c98801f8e09d0be1a40190c8b01f03070180030901127f95890f95a802f5bb14d6f401d483de71e5da6f033401220204e903febf9706f1f47ebf88018e95c259998e02d503050180035e011602054ba802fbd78f028ba8b85b9cbc17032502120201025f028003570251020b02080207012901018302120101c50101010a02f6ad7ef6bd01fefcad0cb79f0bdb8901a980fc5f0328044b0201021b020199025802360201f620aebf10b7f408aae009d599019afb03c4dcd83f0302b704200202f401810342020606fa8f7394ba7efc9e0185a8ea45cec12599f108dadd7f034701fefa834f8ed43986f035fd8751ef2bf5b33f030f012501220eb4e934ed028b929f018bddcd4af4ad55c7f211f68501a78e9801ff030572c88c0eaec52ec9028b8bfb2ab9eb01ac8bc6738d9e01fd0300048003160222022a020d011001018a026002010205020102110201a0048003040280030c02071f8db40db3028beac76b94c90f9dc332ead65f0313020102380201b8021a01810303019fa8b63f808f6d859d02aeeb58f5f21f03054edaa51ec692028ba2c91dc00188d98a25d8c301b5b9b97f0300010202affc01feb5fc038486b23eb4f251bcfe469df75f030f028003)) (B (B (W 0xa13cdfea6d97ed1d0307028003000281032b01770ed9aa01feddc80184ff9340a4b2270302a00219021b0201db023e028003070181030804800304020502800304048003000281030104800316028003020101010e7effdb01bde401e9a1f401b187e3018703000181030a028103120181030501800306018003033eef8a35d28d34c38f5ddcf301b0e4d5370303088003000481030a020b08800307048103010880030601feedc33eedbb2abead25f1a602e3ebe204cb030004800305020902200280030001130109048003020281030c02800325020d3f8efa7f8ef63182f902bee3508ee801b7dffd039703050480030f0281030002800312048103030481030004810301088003070280030b020b028103160881030002810303028103000281031501fec59203f4925996ad039ec8971703210480034d04800305048003260204020f026902190281030408810344088103070202870eebd9568dcc06ebd7029bc906929a01eab7e502cfc7eb0797036a0481032608810305048003010481033801ade2b4039ec976c202dac774edad01a7e3f6059703007f8ff9018fe91dc201ecf010ea39b7df02e492fd069f0300021b19af1f99b347f21fd9f2019edaab01e6c5a404af03090200020b0103011b020c7f96f70cd6b002b38bc80185033a020002010200020601b28bd65b957f83ac04bdab018185ad74b6d3029f03) (W 0)) (W 0))) (B (B (B (W 0x304018003000281035f02800309028003370481030d02810308048003040280030b018103030181030001810308028003130f87cd09fbe901aba1ee01d4b0bd0187030d04810300048103000280030c0281031704800305028103190281030f028103010281030c02810300048103010481030202800301028003000281030e0180030102800301ea0480033504800328011414c1a703adaaf301fbb3da4303131eccd903ded9900184b7a707030e020302041ea6f303deb3aa0183ebdb01facfe40f030197022655c5f93efad77efdcf5b9bde0185a0b11f0301017402030202020191028003080181030106e49f1da0807eb28134b18503b0f8d479034c01810311018103290180030701810301018003000180030401800304018103060180030f018003110180030a4103004003017de8e733e7eb04f7fc9e19031f0180034a025202810315018103420206020f02187ee4a526eecd0ee4c456868901c39ef541f78512addc5a9e9701ff030008d6e402d4a214bcd301b3fb0fb8f2248acf01d79fe97f0304011c020c010f5ef7a13ea89402dbaeab2aa3bb02b3e32688ea01a898db7f03200180030f010101080142027002029b3ea0e21aa6a229f1d44e96f904debe8b01970301940204021101fe95f201b3e5e710aeb201d0b18d170302398af07ef6ad0ef49f11ede201859a884bfbbb01e703087f809a0efe8c09) (W 0)) (W 0)) (B (W 0x9801d79f9933f5d71f03110203011d011f023502166adbf514899f3590bd3ee5fe7390d00180cdd702ed030004800301be010a02447f86d8029e868125f1da2785c50f030508800301e002018c0ee784028bc28f3e87b901feface0fb6b916c799059e0301990201840201b5020a023a0201021002410480030002080201940265020f02170214020c08800316021706f28e729201fef2ae19f19d0282f6b218bbc73f030008800301a702030201024e04800301b002250231027e010807b9b17f87891f87c324a0c14a94af01b3c09502848505f50302011d011120f3927fabdc33dfd30281abdc0b9de504ad031020eba67fa3f033cffb0281a3f00b95f902ad036801720263020a024403959301a5b6a515933f969467cea074ecec7b03010204020008800316010102f4cd0181983ef5ce01a3f481028bc2a150c7a05e95ac01df0302022a013b02010119019fb5df01fedfde1edbde13e8e953e78a0293d6987d032c4fc3b57f98b50f96b509c5c029f3c57097c10189d3d201fd0358020c0205568cc902c0adc02ad5d801a7ce943c030902050201f2020c3f94900f94906c8629eaaa0fb4af0185b9f148d9dc019e969a03ef034402f8d202eddc01d5d7e5509a9e018593be0197034a02004099e206eafb01a1c3ff40ebe933035c0218388203feabf903e4cf24bfea01ca0318019feac77f90d254bcfa018192d306) (W 0)))) (B (B (B (B (W 0xdbbc0183e4d001858d895dcf9f01e7034b024e023e3ec0fe13ec9202b8df8d06c8fe71b48e32bfe26f0304021740037c01800311022740033a020d0201e504800301e10184fab7019faed501a9adc31ed4d401e0d6ed019b0326012e1f8ba40185b187078ba01a8aaf01a9e4913d91d31ac0e439aecd03df0300018597ba06f1d319f0e201a9cac43cf8861aa79701eac3dd039f030c0101b406d6e501fed78519d5f401a9afd63cdd981a8ca901ea8e8102bf032001fef1ad19f09c01a9c9fe3cf7c03090e21f036b01fea2ee28f8e802abd6a00184c8af01c7ff1f0351020e02110200020002040201024a024b021b0100020406e1f00291e201fee29001a9bae13ce8a30181c9883f0301d83f92da0185b8b40f92d2019effb8079ada6bd48201be03260206021102000205021e010001040101021c0101020202070204020f02070200021202191f9dd601dbe3079dd20a80c001f99fdf01859ec401cf032c010402090176014a0204022f0101022b0213023f31e601d6eafa08fca413cc89039d87a93e032b026c020006e4d50294c701a9bdc63ceb8802bcf6881f0310015801050b9c7f84fd35839c02b18649d1ca6891ee34808601ef030601050110010c0fa4a66abc9454a18c7fc0cb01d18f9518d0a301af03000102db0232022302f9e702e8e4bc07b9e40291d4ad0f030b29c3820385fd02e8f0d207d2900291) (W 0)) (W 0xb1b79903abe9c34903290102855e83118fc902da90de3e81a6170302880280034b3ef5d0028bc19676f6b706fdd05cf69401c7031e021341036f02042095e708c3fa01a6f653e6e52ff18d20cbf90281b1b77f030a7ed2cb22c9e402bd95b0019a99ee170321018003000203010006a1b47eefb00190929e44ea56a2f46b03017ee5ac26cbca09d7ba5dc79b0186ebc6548df401b703003ec7e55ffba77cdcf3018a97c913ad9c71beff770309018003027efce004aad526e2fe09eeee12b3c6018bf8f85f030605ebe87ee4e03795d601d0ee019adca93703093edcce7dddd3019dbba033965486a41f030128bfe44dbabd0388a3d70198f41703040684910efafb3efbfb26e3a709ef975df6d501abbfaa01fb030502800302028003020281030504800312018103010281030a0281030804800300028003080181030608800307048103050481030102810300021d048103010281031102810313048003021eccf82098c64e9dd114b5b101a9a2a51f033c0280030181021704b8890f88863f89860feded26f0b209fca212c0fa018c86ac01ff03157f908a1f908620dbd44ee0df2681ee02bf9601d6a0a202bf031701030281030c028103340180030e1ecadb2096a94e9bb425bcc30ad29901d5daf73f03007ef9811ef8fd7efafd4ec9d625eae502a88d01d6899902bf031f52b43ec5df019de7924ca9b005a3ff03ac)) (B (B (W 0x30a020d2fcba374c5d3028195cd39df25f1800b87d63f032f010b5f8cd30485dc0482a1a701e5e5a34bd88d1685ba3f0324010e088ba509c7bd01f6d7bf1699d44be4c452efcd01af03330280030b020219eb9f4febd402d49e8919eb9f0fd1825c979277032102140430010d023403f0e101daf9c534c3f002be8fef7ee6ec01ae03050180032f019ffe9c0184f29f4597c73f8cf8330318021d01800319022c0206028003110246024f0200021153f0e001a494d428d39503dcc0e5018b03040184c79601a8faa07dc6e102c5ec9c2da6973da3aa01eb03170211021f6a8c8725d2a3089f911fd8eb43848e02ffa8b45f031540030a0180030b41030134bbd30e9ff201fea4902cc19f0184c5db02a881d101e703030785bc7f87cb12f9d2168bd54298b072e292019480e803af0301dd0201820201c618f0c32eacae3eaaf755bdf91eabb203f3a1cb5f0302877ed6a401fd98a905a7c916bef234d48670e3c75f03029c0280032c04800359028103220280030e01800312018103050181030002800301ce0118048003030281034b02810303028103030280030002810308028003000281030b028103000280031f0280036c0880030001000481030504810301028103030481030001160481034b0881030508800301048103000100028103110207021f048103001786d505f61f85fa01d686e34e89f601d2b8b603c7) (W 0)) (W 0))) (B (B (B (W 0x85b00185b201ad8ba31a84bd1abaf249b3d001ef03019b01800300020c028003040280034a7ecd8a1ecd8a42ea9f01fcf707e9da2182831f8dc902b3c6e101c4f2c103ff032c0180031d01d6a1827ea9e646b9c56689e2019db0c841bacb1f8d9b42c79101ff030306f6ff04b18d019dfff04289f3019ec79101a9efc302cf0307028003140180030e0220021a0ef69101b7c17695159701859bfa01a7cfc03f030302800305028103020181032e3efa884fa6d73efbc0028bc5c6270301020a4103000181030701810300028003019541030010b10984c901c1bf02bdd38102d2e2a737031901320180031540033c02280201b601e6b70fee8c7e8aef7f89b63491f33fc9f001f3031204b2bd20c1e769ef837ff9af63031603ffa4208ece01fec5a16988d17fc69601d30301e601fda3ed6ac0850180a1f043030801fd9aac6aad83018098af23033301d6b7b302819fb403030601d6a3d5028195c503031901fccdc56993b57fcbc80183033a17e50e8aa901c8a3ee02819ae617030c15c00e888401c8a1c9028198c12703050af90dfdbd01c8978202818dfa17030f0dbc0e808001c899c5028190bd27032905eace6486857ffa97070302b62ac09702ef9d69dce17ff09e33031a7f98d43ed9a30198c442abb77f9bc401f5cb57929319c503ef037701839fcf01fdfeec01fe84cb01adf1eb33035a7de1b101fee5f201) (W 0)) (W 0)) (B (W 0x9a83fe070301ab022002080200021b3aad3ebab5019f93dc01a9939f01a1d7d302a4d0e902eb03190200021e02030205020002040227020e021f3ea4d0019efdf701a8fdba01a1c1ee02a4bb846b032201febbfa0497a802d3efbf019ddda54da49201b903018201ff93a903acb03f93a1019eb4d4024ed2ee01dd030d07a5817ef2e402bdb5c90198c747a6c001b9f4cb77030607a6a97ef48c02bdb6f153eaea019ec0f36b031801ff8392039c993f838a019ea4bd2987bd22e6d05cfaa605d70302a30203028bcd8b3aa2e43480ec01add8e2028b03000200022c3ee4b075a6f669c4b602dcf4a2028b03660279022c04800311020f02800301b73aabf901b5fa967f8cd40f8ad45783ca6b030a020e02120254023401a99401fed3e92cafd03ed3e90283d03fd4e902bdd5d903b7030f0180034101ff8fbb5ac7953f8fbb02bfa24090bb2deff601d703010201927ec582208eb703fec5c21cf50aba8f01b2d1ac3f036c03b09f987ec18b359541d3eb019da5dc3b030b0209022d088003070480032a020c020442807f97ab1f97ab6f9e1fd7ea6ee2e8019ed8a301df030f0f81d30781d109d79f0cc18d5eaae001e1c7c401bcc7e803cf032e6d9b01c2ce3eeda3029d8a3feea301de849d02bdef93039f031d010602010211028b9ed701a8c43ed3990283803fd49902bdd58901af033502300207020002047ef2af1e) (W 0))))))), 46351, ⟨[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4], #[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44]⟩⟩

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
def a990 := M 0x4706d6a301a48e010b8001c8000806050403010627012a [Z a831,Z a830,Z a833,Z a825,Z a827] [P a828,P a832,P a829]
end
end Checks

theorem witness : MathFleet.W114.HasWitness 42 127 1 549755813888 {19,43,47,61,103,127} := by
  have derived : MathFleet.W114.Derives 42 127 1 549755813888 ([19,43,47,61,103,127] : List ℕ).toFinset := (P Checks.a990).proof
  have same : ([19,43,47,61,103,127] : List ℕ).toFinset = ({19,43,47,61,103,127} : Finset ℕ) := by decide
  exact same ▸ MathFleet.W114.derives_hasWitness derived

end MathFleet.W114.Branch47Upper

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  change MathFleet.W114.HasWitness 42 127 1 549755813888 {19,43,47,61,103,127}
  exact MathFleet.W114.Branch47Upper.witness
