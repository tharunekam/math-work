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

/-- Original per-row cutoff symbols, in preorder, with 256 six-bit entries per word. -/
private def tags : Array ℕ := #[
  0xc00030841041000000000841000c00c00c20030000021041001451441000041031450000000841000031000001040031000030001041471821400030000041040030c00841021450800000c30c00020000c61400000800030820000c20020820000820030030001830040001041400c00c40001051041882872d10000c31040c00030c014418234f0030000840031000000800000c20001040030030800031040c00000840030021071001c80030c30041074000c010700010628318e3882d2,0x1021400c31851070000c30030c01441000c01851460030000030841000030021040000060840851400c30020850020031860081860000840030c31400000c21041402460030030c30c01401462082400c30c01913800c00030800001420800c51860000821400c00030c214518b1c00c00c00c20030030800030c00001041441040000c30001051001451800c30c00c21850040c30c30000c30c00c21000c310000210310718a0030c01030c30c00030840c424b0000c20000842c0000140000,0xc31041460800c30c00c310400210c2800c00000030021440030000c40c41021030ca1c000308400300008400210328b20954040c2000030031000c00c00030031450c41451400000c30c20030c30c31400c30030c00c30c41052061000c00020030030c40840060851400030800821400c00c40000000c410308000308010608218400214300008514500608000210310418a1800c00c00c00c30c41040031481840030030840030000c30840840000840000840800020020030001421000c0,0x30030030000000c40000c20030c81420000000c00c51451400051020031460040c41400c81890000c30c00c310500300310500218a0030030800821800821892c00000030020000030000800030820000820001021470031440000800030820000c20800030030041070030c61400c300308d0072480091c00000031400000840000c20020000c30840001000000000001021050c61400040c31051400c30c00c31020050890000000021001400000840000031030000c21060c71800c00c0,0x5891c00000c40070081800030c30870000020c30850c00000840030c21450046cd2863400000030c00c00021000021000001050001061460001051871840050030030800c20030800c010428c2872400c00c00c00c00c30841041000020030000c30c30840850000c00030000c41040841000c00030c21022050000c21400c30030000000030841041040000031000c00030c30800030c20c30001440850001001081821400000c30030021441040000c00c31021000052050001c51800000c3,0x2102060030030030c30030032041040000c00c00c01041000c00c41451420000840c51800030c30800000c00031041420040870001850cb2060000000c00c50030060800050031451800c00051041c60000800030820030030c00c00c31040000000c30000800c00041021450840840030c20000030c21031041c00000c30000861040021030800021000c00c00030020000c30840030821800c00030c30020030c30c30030820000840800c00841800020000040000c21040030821400c2187,0x30c20000000030c21051430800041450840030c00c41451400030800040001020030000000841041021400000000c00030840c30030030c31070000030c00030c30000c30800c00c00c00c31041021400000c41001450000030c41062060000c00c00c00c30030041c41040000c20081441800c00c41860000000030c21040c21000c20000000030841051440820030c30c00c30c00000041021c40000c01041041400000c00c20000c30c21050000800020800c30030031440871400c2102,0xc20000841400c00c20030040800820000c30c20000c21800c30041070031482071850850021000c00020031461040000000c20000c20020000881481040840840c30030000841001431430020051442400c31cc2470000040800020000c20020800c01020000c20000030820030c20800020000c60000000c20020000031030840800030821c50020000c20021420000c21000051030820800040030800000021020051850800030800c00c00c30000020000c20000840030000c3084086180,
  0x800031820020800020000001000000c21000c41440032800c00c01040800021040833090030051861c81c00020020000840800c30000030841000c00c00030841040000c20000041000041451420000c40000c014500720c1c00000840020861400c00041000850031471cb2000000c30840030021000c50800c30c00030800c41450000051051001000c00031041460030030092ca1c50030040030850030030000000c21050030031851070800c00841020052480000041000c00000c0,0x1441000030c30051000c30c00c00030c41041451400000840030030030030021040041400001020030c01000030c20030000021020030c00c40800030030031041000c00c01041452860800c30000030000000030841041040030030040000861450800020000030840030c50000800c31000c31420000c21000030850800c71c61800c00000c21000c00c00030841000c00030840030040051461450000030800040801001421452050000800000050800020850000800c30c00c3102140,0xc00040c21441400041400000050800c314d1850030c31450000c00c20871c50800c30000c20000c21040030c31861400040031400c82400c31c924e1850000040000020030000c30841841040030020000800000820000020800030001420030000040820000c20000c20821c00c00c20030040000000841030840030850840890030020020000820030030c20030c00030c20860030030c20030c01041020030000030000c21000021000c00041040030c00c30c80000030c3003003003000,0xc40000040c41821800041800000c30001020030c60030c30c308c3c70030000c00030801400c30840840030030000000021051040001000000c41000c30c30800c21061c00c30c30800c21062071880030000040000c21050000040000c21000030c30840000c20030c00c00051041800000800c30820030800000c00c510314e2060000800000031441450000001041461800030801401801c70000c21020050061800021001050030031400032400032800c820310014664a1c00c0002003,0x40000000850000c30030c00c30030041470800041c70031021871400c00030041021000840030030c31040030041491800c00000c21041040c00c61400c00030800c30c000408410214c3082000000840c21000040c30000021000030c00c30840000c51840801451441000c30040030c30c60851020030c30c00030000800030c30041040030850800c21081821000c01040030030822021440040c30c000a1840800c30c00000c40840050c21440800000800c30000c30800030820030c0,0xc31401070801872000000c00c400300400310a14414000300308000000408410000000308414414520018d1c50030c30c30030c31000000000c00cb1051440800030841030c20000c00c01040840c00021000c00001451461471440030c30c00001440840020800820000822071c50000800000000c40851041032440061880021461c60000000c21000020000c30800041051421090071800c30c30000840c20000030030c41051040030c00c41c51400c30c71400c30c01050800c00c2000,0xc20030c30c00000031000c51441040853482070030c30c00030c30c20000c30020030c30c00030c30041451040c51400000c00c30030841040030c31441851400c30841000c30c300a1c50030c00c00000021021440c21051861400c30040000c30800030c20800000030021021440031020000030000c41031400030800040800030800030850000000041440c51800c00c300018408610a1c01481400020030000c21020030000841000030001000c0105140003005103005148389003000,0x30c30840800c22431400040862061420030030800000000050800000000020030030c00030c00030800000000c00861060040001c91c71c00000000020030030c00030c00030800000c31041801041c71c00030800000c30c41440030000c30031030c30c00c31051440030c01040041400c21031050800030800000c21043092000000c41400031060872050030000030840000c21440840021000031000c01041440030030021452470030000c20030030030c2102144103003186003000,
  0xc30c41000031400000c30840801481070030c31c60030000840030040c21000c51071000c01041481800020030000030c20030000051450861020000c00030c21040030c20030041c92880030030c00c30030051041040030030030c00000c00030000841041041061051401071400c81880030c30040030000c00000c00020861000020000840c30c00c90840031800000c30800020030c00c30021040021050021860001001460000030c210200508a205207140003142003003080002000,0xc30030c00030021041040800c30000c00030841040000c00000c21041000030c20030c41451450030000c30c30831c21400c30c30000030c00c30c22450031871c60000030840001061460030c30000c21000020030000c30840040051471400c00871450000030800040031451400020031860000000860861071c00c30c00c61c00000c41441c81800c30030030000c61040860042020030c00030800c00030001041040030000030c51020041021401031051421400000c30840030030c0,0x30031421451041000041450851040000020041450850000c30030030c00c00000030051021041041041021040030c01000c30c00030000c30c30c21041020030c30c00c30000c30800c30030000c01041040030c00030c30030030000031040c21040840091441000030051001451421400030c30c00c30001441020030c00c00c30031041000c00821451400000c00c00030841400001041000c01030c01820031080053071850001030840000841421860000c00030c30841040030c0003,0xc20023061420030040861400031420000c00c00c00c21451840c41041040030030000850c30840000c40030c30c51400c00021041071800c00021000c00c20001030800821442040030021451c50000c20030000c21020030000c41000000030840800030840c414218008414508a1800c30c30c00030c20000c40000030800030800c00c00020001051840851471450000041040c00001041041061000c00031042051c60000c20000c30c00c00030800c00021040000030000021020000c2,0x30c30840001041000c30c00c00840c21000c00030001041000c00841471040030c00021441001861c50000c40820891461800c00c30c00c00000c30031440051050000030c30800c00041051400c21c81802850030030030c20031861400c30000c30c40000031040031871081451420000000030c21000c51400000030800030c00030840c21040000001051040820030c30c30860000021000000c30c30020000030c00c30000c01441041040030000841021000c30030020851000000c0,0x840800000000c20030c30c30c30000c20030030000800c20060030c21441000c41800870000030840c00c30c30c40c00040031000c00030c40800c31050800031020030c41400031420020031050001400060800c30820822c81c72070030c30c00c30030c00021000000030000c40841001021421800000000c21000000c21021400030030c41020000c30800030860c50021030c30000000020051841451451872450030000c21000c00030840800c30030031440890031861860030c0000,0x30c30000c20030001040800030800c30800c00c00841461800c30c40000001451451042051c60000c00c31040050800030c20031431030841c60000800c00030030840000800c00c31451450000800801050000030c41020041470000030041461840030000841052871c30c01040840000c30800001001450031400c618828a1c00c00000841000c00000841020000021000030800c20850000c20041001020031001070860020821870030c00c00851022800c00821481c2000100000084,0xc00c20030c52050040800001021440081070000030c20030c00c00c30c30840851000030c30800c30c30c00c30c30030c30c30041001030041020030000030841040800000c21000c00001041001400871860030c31060800000c21060800800001491c21c81861450001000000c00021021040000c30840030030840c00000030c30800030821400030030840800c30c30000c40c00020030c30c00c40821400000c01051050030c00041421821c00020000000841000000021040850000c2,
  0x1c61870030c61400000841820030000c20052071c02491c60001000c00840000030030c01421040030c00c30c31000022051400030840c30850030030c30840c00c00c30c20030c30c00030001040043841020030c30c00c00030c20000821431040800c00c00021041020030000840000800030801051400020001001050001001061851400c00031400031870800c000210608218c1c50030040000800000840800c00c00030030c00c00031021021041040000c30031041050000840c00c3,0xc00000c71441000c30031051460000840c00040000c30800c30c30030031020000021041000c00c91420000030801451421861000c31040000001841020030c00051472460030c30c21c00030001021401850032451c00000c00030c30841000030030840030030800c30c00c30c30821400c30c30000030840c41000c40850031001461861850000c00c30840030c30c30030c00c30800030c30031440041430c01021800030c21000000841040800000030840000c20001001450000c3140,0xc00841000030000c30c20030c30030c40800c00c61471c20000800c00c31000c20800840040051420000c21451c00000020000c20800c01021c71c00c00c30030c00020000000800023800c00cd24b00008008208b0822000030000c21051d02c81000c00c30021000c01000c20000840000c30c30c20000c30c30821420030c00020030000c00030c30841040000c00c00c20000c21000040840821440000c00c00000c30c41441021000c30001041000000c30c4140145003186145000,0x300414508600008000400514208034a0000c20030000001021450800820800c21000c21441cf0030030800021000c00030840030000c210214934d0000c00c30800030030800030840020000c21070030020000041000c01400c30c00c30c00c30001440042800021051c00c01400c30030c30030001440042800c52001000c70070030c00c620c2472000031000c00c00031000c31051400030c20000c00840000030000021441041040030c30c60001000030c00c41000c00031041c5142,0x1800c00c00c408408900300300408408a00308900308934b1400c00c00021040030001040800822450000030800030030c50030030c61450030000020030001041031441441c90000000030c20020000c00c00c21000c30031842401000000800030000c30840030021020020861800030800030820030c61c00c00030030030000800c00c30800c00c20000800031800031c21c50000040800001020800030800c00041021400c00c00021041000c00021040000c31031431451400c00c0104,0xc00000c21040030000001040c21040800030c20800022c70032c60800c00020000820000c20800c30000c20800000c20000c00031400041000030c00030041040000c30030c21000030840040061400c30840000c00041471461861ca0801471c00030000c50001040000030c00030840000c00c61040861042020051c00c30000030863c80000021400c00c410b0030c43070000c30c21040c00c314600018b0000031000030c00031450030030800c21400000c00000c20020851800c5187,0x841000030000030030840030030800c00030c21000000c21040c20851451000c00800030800030821461440050030c30000030800c40800041882041c61400000800020000821471041420000c00020020000c20000c20800c31800000840800021000021450800c20c20800c01040031080030000c30021000c00c010410518608018a2470c30800c00020051051440c00000040c20050c20031460000c30831800030c20c70061c71800020030000000821400c00c00000800020800c3180,0x1852000c00c30031400030031800c31871800030c00c40000030031420030040030030c00c60800051870030030c00ca1800000800000c30841851001493c90030000c20030030030c00c30031041040030030c01040800c01851400c01061451400000001421440000030030c50031800c00c00041040000000030841800c30c41c71052471800870000c00031040020891440000800c00c30c614e1c80030c00030c30020000000c00030030c21040030c31460030c00c30c00c00030c00c3,
  0x1400020030030820000000000c21821441020031430001050861850000c20030c00c01441451400030c00030030030021041c61841031001001041800c00c00c00c40031450000c30800031051852490000c30031400c00c200308a3080000030030c00c50c210008214000308000510b2000c00c30000000c30030000021451441061000c01000c00030040840000030051040851820000c21030030c00000000031c40051851800c3000000002003104004086144003003100145000004100,0x31041020000c41401471880000030840c21000c00021040801850030000000800c01020021020030871020031030001041c21400020030c01020030860c01040000c00c31862451c51c00c00030840800c30c50000800c30030c30821400000c30840071401870800000c21000c00030000c21041000c00000021430841020030000c20030001021021400c00030040841000c00c01851850000021000c00c20000051040041450030c72071860030000040840001000020000c20030c5,0x840081851450030030c00021000c71840030c30041c50000800041850051c61800031001400c01071871c00c30c00c30800c20030021030001001420040000c21000c00000c21000030800c40c60880030030c30001041000030c21800c00c41ca1841061840001000031030031c61850030c00000030030c41440030030001021000c71c51441031460030030c00c00051041000c00041000041850030040071801061800000c30000c410200418210d2470000800030c2000084003142140,0xc30c30030c30841061440030040000c00030030c30840030000030041041021800030c30800c50030021030040030c30800000030800c31450000840030030800c20000c30c20000c21030000021040031441020000c30831020861840000030841030000000c30800030821400c30030c00030030c21041000c30030000041040840800c00000c21040800c30000c00c00030c30c00c31041041040000c00000801051040000041001851400000021000c00c20030c30c00c3003104000,0xc20032c51040000000c20000c20850000851440000c20000c20800c00030c41001051451800c30030001000c21021000c30031050840800c30c31071c50801460000c00030000841c30040052051000000030c30840001041000c30000c21000030030000840040831071800c00c41461c21451841000c30c00c00030841441001861c50030c00c31800031020801ca1851451020000c00030841040800c01001000c00030030800000c30c30800000000841030840c20850000061040c5,0x2062450030861440c21800c30000c31000000c00030840031400c00030c21000c00001030c20030030c00001000c31041040820030030c00c40000030c30c30c30030021851401041451020030c00030030c00c21051041000c51020800c00c00030021441040821c60030c00030000030c21041040800001000000030c20021451040030c00c00030000001030800c30821450841021040030000c30c20000c30c21000c30000c00c30800c30000030041041021461021400c00c0000000084,0x30000030030c00020030040861c51c61441030000c30001040030c01002882042110030000000820000821820000030c00000030c21041021000c00000c21000c30c00c00030c21020000840000c30c00c30000c00c21040000c20000021000c00840850030c00c30800030800021450051821800000c30840000c20030030c31000c51450030850030051c61860000c20030021040031440851400030c00030c00c30c31041040000801450000800c00860871450000030c40841000c4004,0xc30000c00030001051c51000c00c31c21400c00c000008500414010b1850030030c00c30041041000030c00030800030800c20851400c00c00c30c31041040000c20030000030841040030c41000c00032000c51c01040050000c00c00021030000801851043072001430040070800c21000c41800000020030800020040050052c00000c71ce1c014d0000800040c00000000800800c01440ca1c01020000000800800c30c44521c60030030c30030000c00c31041000000030c2082003247,
  0x10c3881421040800c00841000030c30000800020850030c00c00001021041020000031021041050800c20030030000c310410a0000030041440800c00c424b1851020000030040030841071420030000c40030c31451461860030c00c20000000c21000000030000c00c31000c00800801451430042451841000030000040800000041851840000001020000000000030030041840c00021051031850c21020800c00000c00000c51470063021800c61400000c3146186145003002106144003,0xc41000c00c30000001441041000030c21401860000c20030800841c70000c20020800c01022092000c30030021840000c30c20052462450030000000030c00c30c20000c40000861061400c01000c40041480030041072450000030000c21041000000841000c00030c51000031c42450000c30030031040000c81850020030030c20000c40050031471c00021ca1800c30030031041400030850000040800c00000c00030c30840030c31040030c30c00c50061861040800c30c00030c2104,0x21020000840850000030800c21400c00030c21000030001421000000030841000c30000840800c00020000c21062050850030030000030030c20000c21021460030030001041000030c30c20050071850030c00000c00c30801021400000861000c51080021c80030030c00030851000041c61c70030000000c00030800030841400030021421000c01000c00c00c41401860800c62051400c00040840030000030040840c20030040840001450001461400c01001461821421000030840c0,0x800c20861c82861470000c30840000c00030c00000c30c20030000c30030c41020001081451441040000c01041000c30000c30030c30041041000c30c00c01051c50851441030030000000c20031450000030c20030030c00041441041400030030c21000031021881800030800000c21840030c30000000020030c500008000308400300610500308200010200618a3c91440c00c30c52071800000000000840c00c20030070030030840c30030030030840840030030000000c00c3084100,0x41021451050000030c30c30831021400030071030841401071c60030000021000060801c51071000c30c51c60000800c00040c00030800000c30841000030c21091c71400000800041050000c00031400030c210400000400714218718010014a1800030c00030000030841041020000000800c31450000000c20020800030850800c31000030c30800c01020000c30030c00031072480000c00c31c90861421c50030c60061420000c30800c30031020030c00c5080003084003004146000,0x2061851421441040000030840030000000c21000030c21020031020041851000030800c21461431400c00030c30c21030030000800030020000021020030c30c50000030c00000040840030000030841000c00c00841000c00840030041451421441000030030030000030801461c50000030041000c00c00c41000000c00030c21000c01051451041822471451800000030c30c21000030840000c30000030841021000030800000c00c514008514014014b1400030000c20000c30800c3003,0x30c00030c00061041041000000030841000c40000c01050030841462450060030c01081840000c00000030c41030831421021040000c20030c00000840030c00c00c20030000c41000030051040840850861c00c00030c20030c60c50863450030000020000c200000308608200300008410418a0030000020000c20000c20030040850000c30c20800040c51c00c00031421000c418c1c00030030841450001020861400c30021000030800041460030031000c42c508a1850000c0005184,0x30800c01021451040871040030c01071400030840c00030c30800c00c00c00051021000c30030c41000000c20051850c00c00851050040c41ca1051841030000c30000c20030000c30c21000030800c30c30021440031061020851450000c30c20030030030c30030000c00c41400c51440840840030000040030031000000c21021c71040c30800c30c00030001041021451421000c30c00000030c21021001850000861840851400c30c30000c00030c2102100000084000145145100,
  0x800c61841041000c31450800000000020041451040031450030c30000c40041441c90041481c00000c30030c00c00000c00c00c20030840c20020050051c81000c30030001840071c51041000c30030001c61000000c20051441851440051851ce5cc0030030c30000840000c30c30030c30c00030840030c00c00000c21041050000030800c30000030840030c00030c20051420041041861851841000c00c00c30c00c20030c30c30c20030c30c30c00c30000c30000c20030030000c3084,0x30051441460820030000800000030c20c30850030c40851001000c40870000c30000041041001461800000c00c30030051041040c21000c00c21000c31000000000c20000c20850030c30030000c30030c21040030030c30030030c41041000c30030c30030000c30000000c21040030000c00030c31041420c71450000c22051441041440000c00031041851800001c70000c00841000c00c31051001491c00c00010801871061c00c00c21080030030000c30c30000c40000c00c00c3084,0xc31c61421000000000c01000800c30800c30000c30030000c01040031030030c30001001472061451000c51440870000000030841000861c00030c00000020021430000030030c20000800c00030840840800c00c21000821421861040030031841050000030841030000c00c00c20030030820030c20030821461400030800030820000800030821481041800c01000c30872463450040001050000030841062800c93540000c20000030c21040000030c31000030c20020030c30030c0003,0x1040030c00000c31020031450850031051021080000000041000c00c308710000014a0861850800c01040800c71420000c21000000021050c51000c00c30c40000041071c51000c00c41420030000c21020000c00021040841050030c00c30000000c31c00000c300218414014b2050030000c214600314200000008000208000308008208620a0800c30800030030030800c00030861020030030030801080060042050031461400c61060031472c00c500a3400000800c20000c00c00c3000,0x200010208018e0001078d50030030800c00c00c00c21000c00c00000c30c40841021041050000021000030c20030c30000c00c40051451451450000030c00c30c41030820030030c30c30c20800020030000021040000c00c00c41020041440030c00030800030860800c30000c30000030800c30030c41021440841020800030840030030c30030c00c40840000c21030030021850800c50060851440800000030c21000c30c30801400c30030020031451021000c00c30c00c30000000c2,0x30c30c20870000030c30000020000c30031050c51440800030c00c30030000c41051440000000030c00c20030051422021400c01041800041041020030000040c00030c21041040030c50000000c30c30030c30c00021471430841000030c20030030000c20030041031461871000821820861400c31040031041062071800c30c00000021001030c30800c30c30852040000840000c00c30840030031030840c01040801001451442c900029b0032800000c20030c00030c6003000087000,0x1000c30c70801061800c72800c000310400308218008a2460030c30c62000030c21030041472000030000030841041021460000c31001050030c20031471000000000c30c21001050030c00c00030800c30000030c00041441030840030c00c41481092490000000040050000800c00820020000c31000c00c41400c51470000840050030030821800030030030c31400030800041820831080000821072c000010208014e7530030030c21000c30000c30801450000800800800030c7349252,0xc40860030c30860800030800030c00030020030030840041051400c00c21450000840030021000c41860061c60030c30c010400418600000208618c2c01c60000c30c00c30030800030800000c30800841400c30000000c21040000041020000001050001000021460820030c30c00030800030821481870030c00031020020801072401060000c21000031030800030030840000c30800040051450001040000c20000000c00c21000030840841400021030030030041040840000c3003104,
  0x20000040801071400050800c010b1800c00000000c30800c01041041c50030052040000001400030840000c30030000840030030030c40050030840030c00c30c01851400000c30030030840840030031c40c00051020030c60030c41000041030001001850031021460c30841c90030c02030041000082c82cb2800c00c200300010408200410000310614500530b2400031420030030000c41030000030851851000020000c30030040000030000c41041040840800000000c21020030c0,0x1421041000c00840800030840000021040c01421460000840030c20030030800c30030031050000021000020030001040851400020030000c21040800c30c00c30030c31440030851860871450031460030030c00030c21450860000000c40000031430820030000c31040071c50c00031451840800041c20000c00c31040070800c00000c21041000c20c21400c20021800871c028a1000c31cb0031ca1c00054070800c00030800c30800c3080000000000080142003000002104085104003,0xc20000c00040051460051801c70030030800030030000c30c21000061800040851800030c82080000c01031400031071ca2c00000000840030c20030c30800c00821800020020000c30c00c30c30840000c21020030c00c410418628c2800c30c30000030030c00c00c00c00000c21821040000030800030821841450000c30800c00c01041000c00041040041420000c30001061041400020020030000c614c1c81400000c40001040030c30000c00c21000c00c30030c00c00c00c00030c2,0xc00c30821400020030000c00061041021430c00030000840800c00030c41021400030800c51430030000800c00800031050000020001000c30c20800800c01420800000030c924820a1c00c30c41400000840030001000c21000030000021000c00c41441800030851800040000021000c00831c60061800c00c30800031400c314015b2c00000800861c80000c40031040040000800c00000c30841040800c00030850031041c20001000030c20020c820c1c70000c20000021000c30c00c0,0x14718b1400c00c30001001070000841092850000840000000840000c30c20030c00000030841000c30061450800c30c00c00c01441440000c00c41041421450030c30030000841441040030c01021000c41001821c42400030840030030c30c00030000c30030c21041000c30c00000040841000c00c00c00030840030840030c40000c51c70000800820030040800c72851040030021040800030041050050801861400c30c30c31420030c00c30800c00c00c01082050082092000c00c0000,0x840800c00030840800030800c00030840800030800c00001041020800c00021030840000041030800041030041021421c00c00000c40840000031020000c40000c50850030021000821420030c01001400c61871c00c000010c1001401911c020c00300300308e1472861c00000000c00c00030841441041060001000030c00c21040030030c30c30820030c00c21040000800c61430c00c41020000000031400031800c00c220810000308514c1400040030030020021440000001400000c0,0x51460030000c00c00021040000c20030040801861c41000000c20000c20800c00000c21840000c30021042000c31c508600300418b1c00c00c00c21051cc2400030c21000021000000c21000c30000071000030861421400c30000001400c00830821400041840001060071400040070031c00c81800c82c41000000800c21400c00c20000c30c20000c30821450030000c30840000c30800c00c30800c30041021451400c00030030841000c00c20021020800840801421851c0003080000,0x30c31040c50030c00000000c70030c00000c21000000c30000030c21021030071041041400c00c00030800000c00000000c21021041030000840000800c30000c00c00c21001481021020000c20030c00021420000800c30041870030c30050031882060c30051451400030030c20030000c30840c20000800c00c00c00c21450000030030c30030c00c00c20000021000c00030840850030000841051c00020000c20800c01001421800c20c40872c4005003002106085003003000084142,
  0x852082050870030040800030c30c20030c00000000c21400031020030030030041040850041081030000001000c00c00000c21441081000000800000c20000021020000861451071000030c21430030c31090030000030821440000800030800c00000030840050030030800020000c30821451800030800c00031430840000c41050800030030840001020020801860001051870030030030021041050801000c00030800c00841050000851422440843000000000c30030021051040c30c0,0xc30c20030c00030030c00000030c00c00c30c60c30850000030c21051041000c20030030c00c00c00841051851040001030c40800030000c21021000030800c00030800c30021421440c30030c31450861000c30030c00c20000030841000c20030021020000021000000c00821471440800c30000000c21041040000c30030c00000c21041040030000800c00041020030000c51000c31c21841041850030000c30800000c21000031020031851451031000030800030c21c50c30800c0003,0x840030c30030c00c20000050001030c31c61060000c40000041c40040051400030030030c00c30c20040851400c31c83000030030840000031040c000408a24814f0030051000c00c40000001040041051000c30800c00c41000030030001020000c20030800c20030c40800c31020020030062114060001000000c01050000c31031430c00031030c41000c31450020874070001000030000040040030c30800c00000841021000c00000c30c00c21000c20850840030000c30c3084084003,0xc70000c21000000020000c30821841061420860030000000c30840841050800040040041c00c30842420000030c30031000000000c41031461021420000000021000041050020c00050830001420c81800840c00c30030c30c20000c00061001091850031051400000000000000c21040001421060040030030030c40000000c20030c50030800c00000020041840031051421c00c00840030000000800c00c41060030c31021051450050000c30800c52110030c33100030000c30c40000c0,0x1851800c30000c30851800c00c000610c18b0000001091001001001482400c30c30800030800000c00c00c40c21041000c00800c21002071400000c40000c00020c40861040030000c210408b1800c50890030030c00c00c21071400c50093800c00000030800020050000000021400c30070800c20000001820030c30030051020870000c20030800c20821800c00c30800000000030000000c30840030c00020020000870032800c00030000021001000c01021030c2000103000003084003,0xc210000310451f3400c00000850800800c20800c30030c41400000030850030021030820000030001051031452470054492800020030c00001430000c30c20851400c30030030c00031441420000020020021820001000c20020030860800c30c30001440800000000000000c21000041050030800c00030000c20030000c00c21000030c31041461040001020030c00800030030c21000031441450800000c30800000c00000c41441000c40052061c00021052000c30030000000020030c5,0x1000040020030c20030000800001420800001081801051830c00c61490031471800020030800020030820030800030800030c01841400c00000c30c20030040851c00c00000841000020030040861000c30c00c61460030000030030841040030020052061480030000c51440030030000c01441050800031000c00c20040851820030060800030c01001860000000c31000c60000c20010841d02972400c22000c01060000040020030850000800000000000840030850030c30030051071c0,0x1000041061000030c21000030840c51020001040800000c00000c00c00041000021031850030000c21031020c21400000c61041051800c00030c210000408000830a0040801480001021880000c00c21000c00030840801450030c008014518a0000001400c30000c00c00c30000c20031841441450030030030c31840030030031040030040040030052060c71460000021041c90001000000800800000000040860030031050000000c00c40820800820030c90082801481c40000030000c2,
  0x40030041851050000050042051000081c71800030c20030030c00052860000c20051801473c00c31000c00c00030c31040030c00030800041001450870840c00000030830850000c20000030c21000000841441400820030030041041000801460051800c00061031040021441800000c00c01030c20000021000c51400c41460051851040000c20c21450000000c308410510720b0000021840c00c01441060062061800000c00c60030030800c30800c30860800c30800000040021000c2,0xc40c61870000001c31041000c31c530c0000001000030030c50000c20001021400c30000c21000000030030800000841800c00c30030c30000c30800040000030031040c40801400000000030841031451061400030001c51051450000c00c00000030c210408400010400300308410a0841000c00c30800031430800030c20030c20030c20021c00c30c01040800c00c00c01040030860c00c30030c41030000c910a0000040841041481080000c30840000c30000c00000c2104104000,0x840800030c20000c30820861c00c01001452460000030c41000c308010200224708934a0000000800c30030c30030c00c00030c21040000031041041041040c01431071021490000840030800000c21000021031450000c00031000c00030000c40030000c00041051000030071401c71430000c21800c22c900200300210000314418824828800000300000008408410000010410500014014620c0030030000000c50000000c40030021000c30000c0003084104105186000003140086180,0x1c50002c71c00c30031040000000c21040000800000c51860000000c51461800c00031041000031041420000c20000030030031041400800c31461401850030000c20000c81c60000020002071c00c72142c00c00800020030c50000c20800030820030800020000821400020000821400030000c20030850030c30000030841000000c30841080000c30800c30000040c214508580f0030000840000c00030840000800c30c00c310214514a0030000020850840030030c00020000800c0003,0x1001071860030031001071460800020000c20000030861451800030800051451c20000021000000c21020000840030030041040001000c41c61800c000410008014018708000310800300300410d2000c00041000040061820031070032c90001082400020000c30031020800000c00030851000c61800c00051000c50030031071870031040c324f4cc0000800030840030000021040001020800000800801051400c42051460000c20001020800021000c7102000002000084105003003082,0xc21040030c51020000c20060071862000020000820000c20000c30821400c00c00021040030030000841020000030c21001041400030800c00c00841020000c00c21000030800c51430801861800c00031021052061c70030c00c30800000c30840041050000c20000c00c21000030800c51450030000c40841c51800030800c20800000020000031460001400041071401860030000050861000c61800c30c30ca2420000030841000030841420030030030c00041041000c0084003,0x20000800c30030c00020872490000021000020030000c31030c21021451800030800000840000800c30030c41021400030800030800c01421400030030c40840030030c40851861821800000800020800030800030820800040000030030850030c20800030c20030c40800821460800030840020001000c41c00030c718024b2040000021000020041450031051471c00c81400c00000c21000c00021000800020000c30821460000800c00841000c00841421480000800c0003003084102,0x1000c00031031040820000030c00c20030030050800c30030021801820031051820000800c50800041061c90032100000c30800800041800c200738a2400030000c30850000c00c20000c20030c20852040001000041021c20000c21c30000c40801871420800040030800c00840000021030000020000c20800c30c000310400300230008c1421840840000030841030060800030861450000c30c20000020000c20871800020000000021820030000000000000860030000840030800800c2,
  0x31441000c00c50c20031881000c00041071450000c20000c00c31040030c30801861821800030000000c40841000031021051841000c00c40030c218b0000841880000800020800c20030030820030c00030030030000841041440800030030000800c31450030030800001400c00030c21061c50000800000021000030800c01021450030040051c81860000050070800c00c30800c00c21000030800030841401020000800040000030030850800c00030840000c20031021420030000c2,0xc40030031400c00c61440030000c21000030840000c20850000030c41880000c62400c40c63420001461c00030c00c00021021000021000021000851850091c00c00020000c20850882000c00030c00c01050841000c30c00000030c21000c00030840030030c40030c51461440000861400c00c00c00c20030021021450030030800c00840851851c60000030c21040c00032041800030040030001001051400051c51082892400030840800020000c30000c30c30c00c30000c2100003003,0x30840000800030800040851450800020000c30000c21030c21000840c00c41461400020000c20000c20850000030840800c00c00000c30c00c00000840030041451021041040030000030c30c40030000020021421040c21450820000c40000c00c00000c00c40851041040030030840030000030c21000030c20061481020000001040000c30000c21030030021000c00800c30041000c31041451440000800020850c00c01040800c30c30030c40861860001000000030891440c00c3003,0xc21020000c41821c71822000c30800030c00c41020000c30c20030c00c01040800c30000c21400c21801861c00c00c00030c21441062400c00000c30c01401c61021421c00040000000c00000030841041040030000800c30030000030841040030000840840000840000800000c21000000030001441040840851400000c20000030840040840821400c30000841020020000871851400030c00c01440c21000c00c30800c01041021451460030c00031040000030c31c41021851c00c3000,0xc30820000800030c30800c30030c01040851461c20041c00c30030001000030030c41000c31451840000040c40001030001020020030c30c00000c30c30840c00800c00000000c30841000020030030000c30841000c00c21021400030840000c21000c30c00000840000c30030c00030000030841040c31400000c00c61050851040030c00021000030000030841030c30030c31420031000020030c30c40881c61000030c30c00c30c41000c30c00c30c00c50841800c9180000102100000,0x1440841040000c31000c00840000020000c20851000020030030820000c30c20c30c408200a2051420030030801451030c00c41040030001000030861400c00c21051470000030000c00030800c00021041400c00c00c30800c20c50851441441040000030030c00020000c30820030041c61451000c01400c00c21821883470800000000c40000030041040000c414000200314800d20b1060000030800c00c00c00000c30840000c20030040030c51451441451450000c31040000c00c2000,0xc30031061861451000c50000c31000c00021000031c62460850030c00c30000000c21041000030c00030c00c30030030001451041041000c30c00c30c20000c00030c30800031000030c41451440000c40000c00c00030840000c30840c30031421400821400c41001072051850031461450000030c30840030800c31450000000c41490841400030800000c40030030c61400030800000c30841000c00030800c010408514220d1c50030c30c00c30800c00030c41020000c00c00000c40c5,0x2871460800000000840030030800030c20030030000c00030821461421450000c20001001451461c00c00841041061861470001000c00030c00c30850001000c01020030800030840000c00c00c00000c01041041861041040000c51020800030840000030851000c40800c30c60870030040000030000c21000c51400c30800000021000c01030030c00030c00040030030c00000000000841000000c21000030800821450030021050031c61851441040030c30030030c41000030040800c0,
  0x800031002050030c20c31c82000c50000c20030000840892912480030c00c00000c00001041041000041851440800001441400c00000c00c30000840031441000c30840000040041440000800030031450031030891861800000c00841041000c31852872800c00030030c41000030c30000041040c40030000000c41040800c00000c21021000000030c00c21000c30000031041000c20030000c21000000800c00000841040851c71860001000c00c20000800c00041021400001441000c3,0x851450030030c20000021020000c30001041000030000030800030820030040030c51861061c50030050000c21c21850000030800c30000020030030820001020c23050850081481800c00030840800030000800c01020030040861000020020800c01021c90840000030c00021030c20030c01441871020001040040800040000800c00c20800c00c00000800821441020840c01040000c00c51030041c00000c30c00030040840000020000c20851000030800c0002104080080148180003,0x1040000840000030800041071400030871450000000c21800030881481800c30800030800040000031040000c20800c30030001041000c00051020800c00c00c00041001021400030801020061800c31001450001000071800071c01c72000000c41000c20870031cb0030c00041450050030021000c300708a1c22881440041060870000021000040000840000c30030030800c00c30001040840861400c00c00c30c30000030000c21000c21400030800c00030840000c20030c00c00c3104,0x1041060800c00c00000c30021420000031021000030c00c61021400c00000c40840800c30000c50030800030c00c32871400c00030c21020000c21000031440800c01421870030050861c70030001040070071800000c30c00821400030030c41041c40cc0cd20d18b0030001040000c00c30020054062892060000c20000c20030c30001040851800c30030c00021041000031471000000030840030031041861870000c22870030000c30030c40040000030841000820030c30030c00000c4,0xc00030030841041000020030030000030c21001850000030c21001861c60030030841000030800c00021040800040c20c40822870001000c00c00c21040000c20030800020000c20800020860000c30c40831031420061870030001040000041001050030c91822870030000030800021420851400030840030800000c00c23461400c52472470030030030c00c30c00030c30c20051841041040000c20030000c00030840000021000020000c30821451440c20800c30c0102000003000002,0x40000031850080092871400c00030840030000021040800030c20000c20030030041041850030c20021000031441800c30031000c00041020030c21880000c31482800c30031000c01020030c52000c41cb2c61850000c40000c00040030001421040000c30821451400030800c01021400030800c01021822c80030c00c00c20000021020000840000800c00000840000800050821450030031421450851400020000000030841040000c00c20000841400c00030800c3003102145145000,0x850840c30030c00030c51000c61400000040840841450850030000021040c30840000000c00c21041040030030000840030030c00c30c41000c30030c31001081400840c31860000800000030c30c30000840c00c41461051441000c30c30851400000030c30000841441451040030c30c21460030030001021441840031072461000000800c00000841021400000c00820030c00030021041000c00c31040021451400841021c00c30000c00841040030030c41000851450021040882400c3,0x1851041850000c30c30c20031440c30000c01461040000c41841451431871c60030000800c00c30000840001000c00000841440801001020001041800000c20000c31400c31871430c92c00c00030c21000c32470000c21000000c00c21000020000c20800020000c30820871050030000842041000c00800030000030c00c30841041c21041040000c30c30800030c00c00030030030000c21041040000020030041021400020030001840800030c00c41040030c00c41051871451021000c0,
  0x41450850031400c00030c30030c40840000c00c50030c22461861400c00000c30000800c21421000850000c30800030030c30800000c00c30c20030030000c00030c21040030030841421040c30031040851400030c20000000841030c30820000c30c21000000841030c00000030840841030840062471800c31860000c40000000800c50030030c20030c00800030841450030c30031042850030c00020020860c02441400c00c30030c00c00040840071851020000c30030000c3080004,0x30000020030030870030030840030000030840030030031040001061451021000000850c30850032872914120000030c31000c00c40800031031040800c30c00000030c21040031c70000c41471850000c30800c20850030841860031030031461401000030000030c30801021450030c42490030030800c30030000c20030c01030c80851040000c30c30800000c00030840840000000040840030040000030c30021400c30000c30000c20030000c00c00c00c21050841040000c0104003,0x1c41420030030c30800c30c00c00c21030c00c01891041000c30c00c00041020001400c31851400c00c00000000c01440840030c30c51441030c41400000841031061800000021000020030000020c51421400020000031401821470c20000c20030031001861441801c61c70030c00c00001041440840870030c00030030c30c30000040851040c40851040030000c00c20850031050000041000c50052000021041c20000000031861001451421000000000c5100140180003107204105140,0xc21021000801450030c00000c00041441000000840030030841400c00031040020061872061800c41c61000031041020030000c00c01000001041000020030c01821c70030030030001040030c21400030800c20800030840c30040821ca18000008a0c01041c50021880030c00c00031000c00030c30840841040030000c01020000c00c00030840800c30000c31041041800021000000c00000c30840030c21050030c60000030c21040030c00000030841430031040031850c00030c2,0x40c00000c01440801402861000c01040001040030031000c31000821c60032473472a05400c00c30030c30840800c30c20030030031040001030800000020030c20800c30801821c51000c00891c01060840000c00000c00c00021021440000030800c00000021040c30801450800860030c30c30030030801472840000c30c00000001000c31470841040841000c00800000840000c20850000840800c00800c01001050041800c008400314518b1070000c30801071420800040030c0000,0x861490000000020000000000c80030800800000000c00c00c61c00000020850030030000021000c21450c61800c30000c01051000c00840030021000821400831430c00c30000000030000c21400032420031060030c214f48000320c0000030800c01030050860021452000040040041800c00000c40000c30030031021040040030c30c00c51000c30000030c00800c01000800c71860020050052891061c014024020a0030000850040030030000050030000c30801450c5084003084003,0x1000001040c02492080030c00030040000c00000c21040051400c30030c00030030000061040c41040030000c41040021800c00031000c40000030850800000c21000030841820030000841890870030c00c20000800c00c40800c40c40800c40031000c50881401020054090030030000c00c00031030c21040030000031060c30841000c60000030c20800820000020000841820030030800c20000c21070800021890870030c00c20043c00030000030841400c00030040841502c60030c0,0x1000851451040030c40000c01040030c51c00000060840851430c61c00030c30800030000c00c21440000021000000c60840052050000c00c20000c40841400c00c20020000c00040030030030821450030c71800040021050031070000c00c00841470000800040821c00c520018a1c00030800c200010000510010408000400008714c2092471000c30c00000030c30841000000c31040031061471000000842000c01001000c30c00c40000000080c61051002001071481c0000102100004,
  0xc31000c40821400030c00000840030001020000c01000030c30021400000030c01041001030c40051451451040030c00000c00820030c00040030030000030861000c31461040001040030c30030000000030c21041041040000000800020000821451000c00030841841400040030c21400c00030c21000c00840800c00030c00c51020891c00000800c01021440c30031041861800020000c21000030c00000c31840000841461020030030c31020000c00c3000000003000104005146104,0xc00000030841000c20000c30c21060070000030841000c20021000c00c00001041000030850c41451400c30000c41021000030c30050c31421031471c00c30800020c01022c91860000000c30800800c20000c21000c00c31402000030800030c30840000000c01441031040060800c00061800c62860030000c00030871ca2c00c30000c30821400c30030030800030800030800822060030c50800c000314a1c52cc0000030c20000c21050000c30800c00000040840030c3100146080,0x800030c21000030c21000c00030840800000030041870c414638310520000324b0030030000c41051800030c00c30033000001020001030820030c20800c01023d30000000000031061431040021440c41401872050cc4cb0030030030000801820030c00c00c300300420600000008818a0000c20890030000c30c21000850000030c30040800000c00001400000861c71000031851400c31861c50030c00c30000c00c30c008414514410000008414308700000410720c0030c5000100003,0xc20030050850030000040851000030851421800030820000c20000c01051400c01040860884480030030800030840c21090030c00000c40800030c31000c00c30c01850850801000c314d0000c00000800020000021000030800c00030841020030831020860000851850000800c01040040050871400c30000c50061c41c00000c00c30c00c31021441000c30030000001031000040c42040840030c21871400c31000021000030000c21000c00c40841800c00021000c0002102003000084,0xc00000c30841000000c21000c00c30030861021400000c30c30840000c30c30800c30040051450031050860800030800c00030c30c40820000c31031421421800c00c30c20030c40841020051c60c30c00031820000c00c31841820880000c30800c40800c01000000c51001481cf2481440031800030c21830040000800c00030841092000000c000210400310d2800040030c30800001021001040060072040000800020800020000820800020000c20820000800030820800c0003084000,0x8600300310400624e2860001021000c30040041851400030000000021400030c00c30000c21000c30801840000000c20021400c00030841400800c00c40000c30c00c30030000030c41030840000821430031001491800c60860000c00041020030c30800040800c01092470000c20020081c00c00030840030020030030000021031050031801460030050c20000020000030c00c00c00c00000c21041041020000c00020000820000c20000c30820860000800020800030800030c2082003,0x800030c21000001000030030000030800c00000c00851021040800030821800021000c00c21021c00030840030c30030021000c00c21401051c21c00000030c00c00c00c41040030850000c40030040870000c30c30840c30002451800c01000030c00030c20020030c00c00041040030030c00c30000c31841041000c01051400c30040820000c20c31400021000031050880000000840000800c30030c00021000c01460072840800c71840c30800c30c21400c40802460000030031000c3,0x40c00000030030840030c50020000000c20030c50030c00000c21000030000841041000c00000000030841000c30c00c41441001050000c00030c21041000c01030031001071441030000091051800030041040031470030c00c40882000c30c30861c00c00840000021000020000c50041450030800033050021400030c00c20000c00030801000030841041400031041851082c91c40030000000c21020001040c31400000c00021041040001051451400040000020000c30841461c4104,
  0x1040c00021041021450030c21451400c00030c30840021400000c30c01020000000c30800000c00c01400c41000031820000030c00c41052000000c30041052481400030800030840000030861060030000030c21440030030030040041440031082400000c410000308408220a1c61400c00000040841071871400c30030c00000c50000c20030800c30030001040841000020030040800820001040040051471c51040030030030000c21000030841460c21c00000c41071c6102003004,0x1020000c20020030c00c30800c30030030000000041041000c31040030801400c62451040030c00c31021400030000c30030071040030c61440000c21400c31850050000c00c30041400c81c91c00030841000021030051400c61c00c30c30030c00c30001051c50061880042481c50030c00c30000c30c30000030000c30c21041000000041040030c01440c42051450000c21000c00c01041401861402051421850000c21000030800c00c01000030800850840000c20000030c30800030c2,0xc00c00c21021040030c30030c30000000841021000c30030041040001061441040000000800821440021850030c51800000c21040001081001450800030c00030c21462481800000c00000841030c00000000c20000800820020821851c51000000c00021041400c00030841c50000c30c20020852461400031000020000820030c00c00021042491c60861800001030000030000030861000c31400030800c30031022461041000000c20021420030030030000c51000c50030000c4104207,0xc30031040821470020030000040c20030c20850800030c30800800c30021030820030c00040030c00c00c31840800c01040031020c20800c30031401001420800c01420880000000021440000000021041020030c30030c31c00c00030000c00c21000c30001030000c00c40840000040030041000040030040000030c21000c50000c30800c30c30000840c00c30030c00040030000021000821851441000000000030030840031400c30800c00841870030c20060060000c94061040800c0,0x30041041050030c30c31400030030000040c00041441030841c40051800c30000c21000c00c00030800c30000800c20800821870030021000c01050072041000021031c40030030001051071460030c50800823470000c00030851000000840030000030841050000c20030000c20030040840860030801050030030c518008b2461000c00061041022000020030c00030000c31441000841021400030c40820000c51c81c00000800c20030000040840030800c00030840800030c20030c0,0x30841061470030840030800020000c20800030820030c00c30000c20000000c00041051460001081451000c00c008018510408a28a1450030021030030000c00c30840c21451850800020030000c30c30c20030000c30030000c30c41041041041400c00c00001000030c20030040822051000c00020000c20800c30030030c30031051020800031441050800c31c22851841400c30000001030000c21430851422450030c00840000000c000010520a1851000000c00800000030c30800c0,0x30c30800000030841040c31041401020001000000000000c20020800821801000040040822071040000c41061851400c00031440061800c41480030041000000031090000000800030030c20030030041041400c31050000c20030001001041020030000030c40040850030c21401001061881c010d3091800000c30840030000c00030861430c21060030001020000800020800c00030840030000c21020800c010514b2870000c00041020000c21000001030c21000c3003003104000,0x800020001451400c81c50030c00000c40000c00c71441400c00000851000021400861481801ca2460000c21850000c30800c92000032070820030c00040000000000021400040c00c60000030020000000c20030000c00c41041050030c30c31400030030000c00840c00030091051021071001460030c00030c30000800c00c20800c00021020000800020800031020030040820000c20c40821c00c01050062430c00020030040850c00c00030840000c30c40801451c41400c5080082003,
  0x30030000c200208008208a1040000840021471460030000c00030840030041071400c01071c00c41400030030800c00030040840000801420800c00030000c21441000c01020800031440031451491400030041450030000040001021440001000050800001021000040850051800040863092800c01050800c000300000210510a0000000040800000800020800c30031020861000030021006470031103c81000001000c30800030c30c300000008400300508014800010b1040030000c3,0x821450030c30001040031021450000800850030000030800c00000021821041430840820000c30c20861400000c00030840030841400030c30800021040800c30030041430820050861800c00c00c30840800c30c20000000c30031000850840000030040000021400000c30c00850030000000840000c00800000c30c20000861430800030000c20000800c3003102145104003184103000084144005180100104003000000003100002000080002085007184104000003100003145204140,0x851400040030030840800c20000800c20000030841400c51802001881820000c00001441041440040821820030000000c21041020800c00c30000c00c00802051040800030c00030c30030c61041000c508508a0030030c30000c41000c40840880000840c00000c20030030000c30030030000c30840000c00030841000030800c00030840800c30031000c51861861041041000c30c00030000030030821441000c41c41040c50030030800c00c208a1440821400c30c00c00c3005103104,0xc00030851000041452000c30000c00021041001841000040061c71c00c00c00000071041000001040021451400c30030021000000c30000800800040860041c71481871400c00c210010218e0000000000800000060000c00c31020030030c30000000000800870000000c20020000c20861000c22400c00001400021020030030c30c00030800800800c01000040030800850800c30000c00c30841020030000030841020800c30c00c00001041040820800040c00c30c2000000003080,0x30000c41041851020000c00000000c21041041000030c20000001041000c30030c41000c30031051862061400000c30840030030000c00c00c00821451021440030030000c41041c60030c00c31461800040062071851000c00c30800030c00000c00c30c31041041040000000c30841000030800000c00030c21000801451421001451841000000c00000c21041040000c20000c00030841021051840030c00000020030021021841451400c00c40882000030030c30840000c0003085104,0x21400030000c20030c30030c00c00000c30c51041020861400c50030030c30800c30c30000000c30841000041c40050850030c00000c30c21061451400c00030030000000c30841041041000c51041c00030c30030c00031041001021040031471400c30000c30841000c00000c21040840800000c00020000c20851000c00030800c30030040840850850030c30030c00c00030c30840030c00030c30030c51040000c00021041001840031051451400030800000c21040030c0002104003,0x31471801041421861400000840000c30850840030c01020000020020c51461481800c00c30c00c00030800030800c40851450051c40040041451402071000c30c30020030c60000850c00030860052cb1ce0030000860ce4540030000c00800800c01030c20800c30030c30000c41031000021040041c62050030030c20030c00c00c41021430046530030000c00860820000c31040800000030841021042871800001400c30800c20030800c00c30c00c30c30841000c30c20030c0003002,0xc21000c30800821462c41040000840030000030021050c00c00c20020021042861000020000021000c30c00c20030030041020030c01443461450030c30c30000c21030000000c41041040000021051041000c30c00c30031040000c30840030021041000030871450030041001401860000020000040840822091c90000c21030c31090000c20000c30030c21000c30c00c30000c20000c20030031421451000c30c00c30001051020030000c2003000003102144004185140003080140,
  0x40031450001051800c20000c40c60c70c50800c30c618c3c95800000000030c50030c00c00c00c00c30840001030000c00c31040000800c30000c30c30800c30030000c00c20000c00030021000030800c30c00040000000802400071860040030041090000821861441041400030c30800021030030c00c30030c00c51040000030030031442461000030840000c00c30030c21c41081000c00840c20030030c200420700414a1451400000031000821430c00c30c00000c4084003003100,0xc30030820862070030000021040051400c00020020861800030c30800c408510900a3400c00c30c20000c30c220a2400c00001020000031000030030021041451450000021000000c21000030840030000c21030800c51030031020000c21030800000850051400031001452000c000410000408500010414500a2492850000801400030800030c00000040c01c40051800041070030c00c30860030c41860000041040c20020021c00880000030030c20031451400c00c20000000c2102100,0x21461800030c20000c00030800000840000040800030840031421451400c30c00030800030c21860850030c00051000001001020c30881400c30000041840000c310208800300308c1860000c30000020030000800030c41420c01870050082882400c00c30c30001440001451400030c00c41051882480030030c20001050000800030c00c20030030031040800c30c01020030800c50880000041020030040800c21c00000c00c00c30840030000021040000800020800020030c2082180,0x30800030860c00c00c00840051440800000841001c70001030030061c90000800000c000354c2400c00000c20000001031440c21020000031041800000c00030c30800c30c31800c00030c00030c00c00052841040000c00c41000c51400030030c41041850030c00c00000001041041041000c30030c30030c00041441000c30c00c30001051041c00030c30800c00c00c30000c00c00040051441040800c01c51441000c30000000c20030821840000800030820030c00c52c9140002100,0x61870000030c30c31000c30030800c31040030030c00c00840021001061801451c60001450030030030841021020c01492471c00001030840030030800030000c40800c00000c51020030860030000020851000031000000020000000070030000c60800820020852c50800031020030020020030030000841000030840030000841020000c20020851400c30000c30800000c61821c00854400000840030c000308400d00000008210b0000800000c40030c314014a287002082200086000,0x1040000c52061400c00c30800c20030030000000841041000030c30800000c31040021451450000000c20050000c20000000040c00c30840001030030c20001000c00800030c00c00000c51451461400c30c01421450001030030c21071800030c00c30840000050030000800c00c30031040030c30030c30051061800c31020030000c00c00030030800c00c00c31841440800061401001870000c31020041490051462060030030000c40841000c01040800c00000c21000041060000040c9,0x30c41450c61801030041061873000c00000c41000c00c00c00041041020000000c20030851400030000c20030c21400c00c20021000040861861c00c00000800c21440030030c30840c30031000c00000c00821801001072c50800000800800020800000021400000840800000840800000840000c41051c71030000031040c00020000021000841400020000c41400030c41881c40050030c00c00020000020860000800c01021462080000ca1473c00000c20030c30c21400c0002104003,0x51401441450030c41044d200300328f2000030000c21021000000c50042040800030800030821400000040840021451040000c00c00041000030041050061ca1000c00c20000c00001040040822060072820000840c00030030000031041000000c21051401c72040030030800001472000030800030c01451000030800c00c308200300724b0800c01021c00040000c30c000614430a2c00000c30840000c30800c00000030800c51841000001040051451400c30800c3000082143003144,
  0xc01050030030800000801451850000c21452801080800030801c20060800c00c20041420030000c30c41c00c42422870030030850000840030c21400000021400c00031421020000840000000c41440030852881400030030c30c21000c31440840030c80000000840001000c20000030c00c31401051450000040800821840030041020030030052460020031493400000031000020030860000000c31401070030030061000c30800c00c71850c30060070030030800020030001040800c0,0x1021c00c30072000000800c00c00c20030c41000051400021870040c00c70000000800c00c00c00c20800c00c000308208848a0030c20001060082800031020000c01072480000840030801860000021000031041c70031081400030000020030030000800c00820000000020030001000c21020030000861840001c00021880030031050c400300328b0030c30800082460000c50831800c00c20000c00800000800c00800000c00c21060820030c00800000030c00c30c41061000001000c0,0x1c00c51000c00c21000c00c20000c41021401472800030000c20000c20800041020822050051030043000c00c40000821420030871c70000c00030840c21000c21030800051030800c50030c30c00030800c50c01421000000040051451440c70030c30041021c50030c00000c30c31000c30c31800c00c21860000c00c21031421052070001000000000c21040030030c21020000840000c21021020000c30840c20000801400031000000841000c00c00c20030000c20000030000800c2100,0x841000030c40822051800030840c01020030c00c00c40000852c61000030800c01c40860800c00000c30841000c00000c30800c31820000061420000030830892000c00800c008408010500000014514e1800c00001041052800000021440c30030c21000c00c00c00032860850030020030030030030840000c50041851440041400c00c00030861400c00c40030c41800c01041863040882000020000800032030000800c00000c40030000c00c00c30840000c20030c00000c00c0085104,0x1800c30c21000020030000c00c21040030040851420000c21040c21400c00c21031430800c00840030040030c30800800001400800c20000c20021400c414000444e1840000000c30030c00c31000c30c20030061020000c30000000c92882051800030c31031800001020030c21400000030800c00020000c20850850030030051421440000000030000030850000030800020000000850861800c00020000c20850860000040800800c00c20020041460082060000c20030c3106147003000,0x800040000000000c30800c00030c21040c20000030030000800c00c21420851000c00840800030c21060000801451060061000c50832060040c00c31821460000021030800c30021020000000030030c00c40030c02042840c31020030021000000000800800000c21000c00c00030801451400000c21000c51400c30000800030820000000c01400c31801471c00020030820000000030c20060031061c70043890000c00000030840032460060000000840030c00c80042871c00c0000000,0x51450030c00c01040030040051452000030c20000000800020800030800c20051800c40822421020030c00c00000ca10400000320200000310a0850800c00c00c01090840800c30021051430c00820880c00030800040850030031052040c600c1420c30c40c50800c00030000841c40000020030800820800030041000800c00c41472850000800c20020821c20000030c428700000300408a0800c00030840000c010408428a2890000c20000840000c00021430800c3003000003086104,0x1c00000800c00c00c20000030c21000030c21071c00000030801400030800030030840030000c00000801071c21040030000c00060840000040800081450030000c00c01821041861800c00030800c30000800c30000000000c21041440c20800800c30c00c30000800800c00040001451000800843461020030c30030c00020032851022070030000c21000c00c00030c21040030000c30841000c00030c30840000030840c30c20030c00c30021441021400030c30840030c00c0104003004,
  0x1821000c00c20030800040000030000800c61440000c20000040820000c20030000000c00c00c21c31460841020800030800031000000030821450820030000031040000c00c40030030030c01051450030c00c00c21040031051420800c00030030c410000300000308508010500020208a1860800030031000030030030800841450030030c00c014a0840030c30c30000000840000800c00c01040851441041400c008400300410618618a0030c30030c30c20000000000020030c00c3,0xc00000c20030000030c30841021440030021c41440800c40c00c41031400c60871860031450000000000c00030840030c00c31c00030000001021000c00c20000030840800030840030000031040000c00c31000c00c00c30030000041041000c30c00030840c30051041451451c00c00c41c00000c50030c00030800030c30c20030030c00000c00c00030841040030c00c00840061421400030850881441000030000031021441420850031400030800c2002000004080003004082140000,0xc20000021000c30030c20000c30840030030c20000050840850030000840000030800001430040051421041841400c00021031040051040030c01000c51851450800071020801020030c00c01000c30030c30c50061440031800c30c31020000c01400030030c92452000030c30840000c00001021000c30c00000c21000000c00030800c31800c00c30030000c30840000021000851830841400030c20000000c30800030800c00840851441030820030000c21040c30c30030000c21040c3,0x30030061021400c00020000820000051000030000030001850030c50001850042800c00000c01450030c50001850042c90000c32c70032081c00c30051030800c00020851000030801c02071c60030000c20000c00c00c00030c00cd1800c00000c00c20000c718014f0000c210010f2400001420042c60000030c40800030c40000800000030851000c00c008400308610708720a2400c00040000840800c30001040820020000030800c214408200010308200318c1840041401c70030c0,0x840000c20000c30800c30030c40850071800030801c60860030000c30031041000c00041071461400c00020000800020851421030000000021041000030800040001450051401461c02071820030c30000c000700a1450041421800030c20000000000c21041000c00030000841000030800c00041020000c00c40041000c00c40041400c61861421400000c00021041000030800040000030041c50021051400000c40000c00c42451480000050891c50000030c21020000870001801c8186,0x30000030841040030030030c00c01040c41400c30c00c41061400c30000021000021020000c20051451400c52071400c30030c30c30031051400c80871120030030c00c31c50000021000030021040000000800c21430c20040c00c20061c61841441c02570000c21000001030000000820000c30000820030030800c00c30c30001061441020800c00c30030c30800030800030030030000841041000021000020000800030821400000c50000030000c41860050000030041cb186080003,0x841000c300300308414a0031000000030c21041062000000020030000c20020830860000c20040800030030c00021041050051860000031020051480030000c20051452000030800800c30030000c31021031041031020030051000031000000c30840000800801051480031880000c30c40000800001041080072000032090030040801462092c00000030000000000030841000c00c00030841000c31c00c30c91800040c20051440002051c00031c00c00c30c31c00c5340000002104003,0xc20020030860800000020000021071c40c61892020801420000000030c30000000c30800000840c20030021050800c40861441000030c00c00c00041041041000030c21461050001000001041000030031451880000000800c20030860000801850000c20020801481ca1c00c00000030c21041041040800000c00841000800c61400050860c21000c31050000000c00c31400c00020000000000000040090000c40c20000c00030840030030001041051c40030000030c21040030030000c3,
  0x30841041041040030030050c20800c30030031040030050850000800030030c40800000c41021400030000800000840000800020000821451400020030030c20800040060051c61800c31050030c40030030c20000800c00000c00c41440020851491800000021040c01040061800c41472470000c00030841400030000030030851c000414918d0001450050000021850030000c21021c00c30c00000031441041041863400001400000800c30041021400c40031000c31000c0,0x30030001000c20000c30c20030c30c20000c00c21040030030021000030c00c00030841051050000030c00000840030000800020850800030c20030c00c40c01041020000c30800c31020800021000c21400c21800871ca2c50051400c00c31050c40890030c30000c30841400c00c30c30850000000840c40800000c00c20030030c20000c40840030050850030c20050861440860000000040020000030030821451400c00c00800c33081420030c00001040051c52800c0002103003,0x840031400c00030000001001061040800020000041440031460001000000030801450030000030c41440800020800030840030801071453c60030c30871840031451020000000c30841020000000c20030c00c00021840800c01021800c00000c41841000c30c30030c31000c30c00000c20020851400030801461462861460000030030c00c00c30000840c30031040030c40051451041040030030000031040c61421400000000821441041030040031c00000c4109184080000000005000,0x50030800c20021021820030030841000c00030800020800020800000050030800c20021020800040030800c20000080890030c00000001000000030030860000050031800040000c00c20030800c20000c20000030c00c30c00030021041030c00030841041051c51020000c00000c30c30861440c20030000800030c20861450031001400030840000c21482061021800c30881400000c30000c30840031400c00000030000041441421000c30040031c51440051440800000c3000005204,0x30800c000308408500310728a2041041021000c30000c00030c20850031041040030c00030000841021000c00c00021041040000000030800c20060c41800820822400c01072481440030000c20000c30c20030c30030c41021450c20031450000030851450800c30030c40030000030000841040841000c00c00030840021041040030041041000030040c21401401082861860030c00030c00c00c01441041000c00c00030000001481451051061c00000030c00000000c3003080000000,0x40831020001451861c40000c40030000840000800c30821400030800c00041020030001040001001450862061400c00030800020000c30c20850030000c30840030c00c00c30840030000c21020000c21000051021450800020000031020800040000001461400c50800c00031040000850c51460872400030800c00021020000800001020800030800c01020860030000840000800c00030031441021400c30830c31020c30c40030c51421822c61800c00851460000800c40030000c2100,0x1020030021020021001020021001001421860000020031820040050800c00c00c90032880001801c71c02891400c00030840000c20000800821451420000c00c00000c21040030000031021000c30031400c61451800c00021000020000c40821400030031420030031400c00c00800c91820030c00c40c50860000c20030051020030051000060071420001001461c71ca2061800030000c20000c30030030000841021400030850851000030030000840000c30800c3003002102102140003,0x1030000020000c40031051440800030030c00c41040030c30030c01050031450800c30c00041400c51441421800c01081c70030c00c00c00000041041041051850000030840800030800020000c30821400030c20030c00c00051021020030c00c01421000c20850860000800c30c20800c30c20030040c20040c01021420c30c30c21030c20850c30820061821c00030800c01020c40801c220a1450030000c00c00021000030000c31430800c30c00c31021021400030c20030c00c00c2102,
  0x840840021050c21451000c00030c20001000031c41000030031861430880871800000c21000c00c00c30840030000030030000c21000030800c00c00030000030841041040030000c30030000c21021400020000c30c20800030c30800c30c00c30840820030c00c30840030040801001021400c30830040801001001421820040050060891021450000c20030030c00c30800030800030800c00c00021041000c00c00021040000021000030800c00c30041051021450800c0002103080002,0x1040001000000801051400021001451400c00000841040031450000820061871c51000000c30c20021030c30030031850061440850842c82000000c21000030c20030c00c30c20000c00c00c20000c31851041000000c00c31041040861400030800c30000030c21070820000c30031001022070001040c30030000c00000c40030081000c00800030840000033080000800030852462050800030c22080870030000000030c21051000c00c00000030c00c00c21000c4145000144100000003,0x1400c60030030820030030820030000800001020850000800c00c40c00c30030030030030c00c41041040030030021041051441021450030c00030840820000c00000c00800020050800031c00030800000800000000c00c30800c20860000c00021840850030c01420000000041041421021c60000030c30841000c31052400000800000c40860030000041020030c30800030c30030c00030c20030040051c51441850000c30030c00c30000031040840841050000c00030030c00c00030c2,0x1051860031080800c00c00c31063050800000c40c00c30000c30851040800030000c00030030031851060001042450800000c40001000c41c80000870800c30000000800000800c00c30c30841860030c00c00030840030000030c41000c30030c00000021001050851020000c21000040840000c21c50040001061821c508c4400030840040030c00000000040030000840800030841c00000c00021041001092872800c00c30c30c00c00000041041050881440052d3440000140000000080,0x31040031002860031461c20082000000c30c21c500b3400030000030800c01020051c41441000021841820000030040801021400000030c50000000050000c00c30841020030000840840850040030031cc1c01401400030c00c92001800c00c73ce0000c30840030000800000c40000841050030c41000c01050871040800000c30c00c00c00030c21041040030c00c00000c20050861051451000000000c00c31000000c20021460000000020000840000c21060000c20030800c0004,0xc30030c30800c00c00c00c21020030031000c01000000000c30c00c21801051000040031c41c91450030c300300008000308214f1420000c00000c30c00c00821440c30001050871400c00000021030000c30800c00c30030c00000c20030040851040001451440801030000800000c40001041400030030040c40031000c00c30c21020030c30800c30030c70021cc1881c00030c01441030c00041421c60800030000000000c00841421041040031061400020000000c3080000102104144,0x30000c20030041421c81440000c41001820000c30c200010400300008414518000300300308a3071021c00c00040800020030c20801040860031030000c21860001040c300351d3c00c00c30800000030030030860000c00800c20030800020000000030031041c60031421c40030041000c40820000000020021450030c30c30000040840800c21031c30c01840000000c00ca0800c30c00c01040c40800030c00031041020061800c30000841000001441050001062001c20000000c3003,0xc40c00c00030030030c01400c80030031471800c21c00030000c30c00c01041451040030040800c00c42020800001000ca2800c00030030c01021030031400c300308008530a00018c0092800000c00c30030c00c00c00021041040061440000030c30841461040050841000051001880001030030030c21000c00c40000c20030c30c21420030000c00c20001000000840800c41840c40851440c20850000820000c00c40840020800c00c30c21000c00c30000c00841030c3003102104100,
  0x1081c92400c30c30c30031051803490000c30800000040000031451041440030c41020030c30c00000800800030c00020001051041001091400c318900318b2050000c21000000c30c30c30c30000c30c30c00000c30841030030c00c30c30000041400c01071841041041040030c00c30000840030c00c00040051441851040c00c30020c60000c22c51060000041042061400030c30c30c20000c00c61c71c60000000c31000c30c50030031021021030000800c00c00c20041400c4180000,0x31c21400c30c02051040c31051400c01021042050030c00040861860860030031060000c00c30c21001020030000000030c30031041000c30c00c60850051400030000040000800000840030030841051441440840030030030030861071841030000c00021c41041000030050030030c42051000c30002061050030841060800c30c00c30c30030030c30030c00000c00c81000c00000020020030800c21c51851000c00c01451451400c30c00c00020020871000c61c0003003003000004,0x892400c01062460030030c40c00000030800030c21050000c30040800c00000030c30c30840051400c30c30c00c30c30031040c00c00030840041421441841041000030c00001001451021021030c30030c30c30c00030c30c30000c01000c21000c50031c01c91440c21041000c40c300010b1000000000c21040000841c40800000c21851440031061440030c00840c01051401851400030030031000030041041440841030030c30000c21000c00c31441020041021400030000c2104145,0x840840c00030c30c21030000000000840000c20051450030021051461041040030c00c01040000841000c40050071851400030c00c00850030041421040c00c30c00030000030841040030c00861041000c00c01041400030801461c21400c30c01c51040001021030030030041061451850001050030000c21000051c00c30c30030000c20001000c20041431020800020020820000c20030040820030c30030c40031422c50030030000000840850021461c00000000d214200010d1002c5,0x1400030041041031861400c50000c00c31000c30c30030c00c41040030030030c21000c00030c00030800021000c21421440000850071450000030861061071400031000020001052472400030c30840c734c0000c00c30030030000000841030c61040840030c30000000c51850841400c30c00040000001000000000840030851401451000040c00030031000c01000c01000c00000c30030030030c30030c41050840c21041000c00c30c30c00c00c30000c00000c21471000041c5105144,0x1000021000000020800050c20860000840000050020030040000840820000c00840030020851050000000021030030030800000021051000001c51c00000c30030c20001040001820000c00c30c41800030c00c30071c62000021030800041452400c00c31041000c00c20030000001441040030041000c01000c50031052070c30c00000c40030c00c41050c51490001464640000000030c31800c30c00c478e0001030000031000c00c30000000c30801461030800c30000000c21040c3085,0xc00840c31461451000000c00000c30840840001021050030030001441000821851c90000030c30800c81c81c00000030840001030000c00c40030030c00030000000c21400c61441000c00030041041030840000c30c20030000c20000c20030c21451000c31c41061400c30c31861400041450030031000020000844ca0030c00000001031400c00c30c00020020020000c30000c01441041000030850000c21030c00051061c00c30c010400308210708214c2400030040c7000002100002,0xc30c00000c00021081040000840c30050802480030000000c21400c00000071061440000020000c20851422070000030c30c21000041000000c81041c80031ca1440030030c30c30840030c30c21450800c00000030841041000031030c30840000c00021021040000c30c20030050000c20030040851861400c30021461891400c30030c00030c00c00c00c01430c30800030000c30841031421400001040061440000c21451450030c00841001441451000c51c00c30c51800030001000c0,
  0xc20800030820031481400031061850051040030841850001041450000821440c50000c20000800000800c20021820850030000c21000c00c41001450800c00030840800c00c21031051450001063031831062c00c00c40030c01451c00c00c21000c00031c50031461870030c01000c71400c718c2400040030030000c30c00c30c30030000c51041041040030c00c30c20030000c30000821441040000c41021040850000c30000c21450061c60030031020051861461c20030030c00040c0,0x1440000000c01041020c50861471851041000c30000041440031451440800c30c00c00c00c00030800c30030000c00000030841040000c30c20851000c30c30030000000c21041000c30001451000c30000000841030851801c61420000030841000030800c00c00c30840000030c20041400c31000c00030840042061451000001021040c00c51050800c30c30030c00c00c01441000c00851451400000c01041000851401871470000c00c30840000c00c21000000c40000800000c00c6003,0x800030c20030c00c01040800c30040000c21801860000c50c41840030030800000031002850051400c00030c41452000030800c50030862872000c00041051471800c00c31000020030031001020020000c51800c30071801d32c50870030c30030030030c30c02041040c00000030001041000000c30c30030c30c31040800c31800c00000000c30030031021800c00000000c30030001441041000c30c30030c01041451051420000000c30c00c30c00c00c00c00c4100000102145000000,0x30041050c41000000041051451440800001030001030000031000c00c30000030000840841440c20030c00030c30c20030031043051400000841030c61850031400c00c30060000c30840c300310410000200008200300408810a0000841c81840800c30040c00c30c01000c30030000c30c20000000c00c00031041041030c30840030c30c30c30c01450851440030000000841000c30031040000c00c00000c21040030000c21000030800030031021851451451030800c00c40c3140186,0x851040030021050000841000c40841c70000c21c80030c30021c30031840030c52451000000c30c00000030000c21040841000c30050850030030c30000800030801491851001860062000000840021461820000c40030021000c81c52c50000c30c00000031041850c01840051c51400090081420800030800c30c20800030c30c20000c30840000c30c30800c00020000c30c20850000040800c01020001051860051c51840c20820800000000001000801400c30821400030000c2000003,0x30800020030040851451400c00c30000800821400020020800c30030c00030c31041c70030c00c00c00030840030851040c71c21851051000c61401020030000c20031801c21452000c00c00c00c30000800820030040821c00c40030041030030c41000841474471840800000030c30841000000c30840840c00c80801451851001020030c30c01450001050820000c21000030030c00c30000000030c00821451021441000030c01041000c30c30c00030c00000cb084000104145003005,0xc30841000000c00c31041000c30c30030c50800041401861850000030c00000030c21041441000040061452060030c41000000800020850030021000c01021482051000000c00000001841030c21041041461020030030030000000c21441040c20800020021400000c30030000c00030000c31c41441400c61400c00c00030c00030861051441400030c00c31040061871020030000c30000030c21040000840c30000861441000c30030c30851000800021000030030000c21000000c2100,0x8520d1001461481c00030021020800c30001451400c30041ca1c80000000000020030030870000c30c00c00030000c20030c00c30c20000c20030030031020800c30c00c00030840820030c00c01021000c21050030000c30840800030840000031840800c01040040822400c00c20030c00c00c40801001021422800030800030800c30c00c30c40030c00030840c20000030c21040820030000000800870800030031400001000c00000c00051001451851040800030030c30c00c0000,
  0x840000c30841400c00021000020030041430c30821400021000c00000c21040000030001041040031041451400030800c30051020000c20050860031071c80000021000030840030021000c00021450051400c61800c30031001451c70030030800031020021400c31451c000444c0030c00021451800000850000800c00031400c00c61851400020020031c61c00c00050000000020020800800871870031400c00031400c01062514491400030030030030030c0000142104085104003,0x31400c30000c41072051850030c00001000020000c00031040000030800041451051441000030c30840030000c30800c30c014214000518a1420000c00c21000000c40000c20000c20831c71450000030830c50030001040040030c01460001054050000c20000c20000030840000020051000021020c71470000840862000040870800c30030000051440030c42050000c31082800c00800000c30840000041000c41040861461430041052000c01030000000c20031450000800000c2080,0x801420000c30841000c30c21420030c20030000c21000800c00041000c31400030870051c70030030c30c52cb2080000020000c30c40030ca1440852000c00c20000000040000030030800001020030800c30c00c30c40030c40860001000c00071401440001440042861c00020021850030030031000c30030c40031050033861400000020021400c01000000c51400031041400000c00001041000c21400021000c60030c200008400314414824a1800001000c00031400030000c7003,0x1400001052051441000030840c00021000030000c20000000840031441860030031081c51000c00c30000040c21000c21461440800c30030000c00000040840000030c21471840000030c20862050000030c00031030050c01400c71c91460000c20000030841000000c01420030c01041030c30041050800c21020030030c00030030c42000c31c92400040000030000030c20800021050030c71c00030000030800850031802070030031421c00c500010434b2800030c02c91c0003005100,0x2000000c00c40031060800020000821cb0000c30000c20000841462020000c00030850000840000850882850000000c20030000841000c01001451c82400c00800c00000841000000800c00840850000c20030c00c40830c31001820030c00c40881481430000021041841c70030c00020030000c00000c21040000041040c51000c30030840030030800c61420850030000c20030030c20800c00c21030c30c00c30000c41440050800c30c00c30030c00000c00021041000c00c41000c30c7,0x40031051000000040041400c00c21801461860030040800c00031000c42000c72c64061400c30000000840030020000c00000021060000c00030c50800000c20020850041461451000c00000000c21041041000030800030c00841000030800841051861402c60800030030c21000030000c40000000820021060000800c00021040800030c30820031401092471400020000000c31400030041041400000c00c24860000000c00020030000840800c00c20800800c0002104003004085,0xc20000000800021051000030800000840000801001421400c01050081c00030820062861451000001021030000840000c00020030030c41020000041030820030041001800041050800031c91440030030000000840030850030030000c21041000c01052051020000031000030801001421c40030000c21000c00000c30841020030c00c00c41440031461420000030c30840000c30c214500414518000310208000314200724d1c70021070000c00c30c30c20000c01000c0003084100004,0xc00c30c61490000c00c00c50000800821c62021400030000030c00800021000c30c00c30c30800000840021451030000c20000c30c20030c30030c40850000841081460030c71841000c00030861000000c30022060030030030000c00c00c21021040000020000030c00000800030c30820001000001450030c508000200200700820a1041000000030800000c21000000840000c20030040851400020030000c41020000840000800c41451821860000021061461021450030c30030c3000,
  0xc00000030841000c01c41040c30800c30c20851040000c21000030c20030c20821400c30000c00c30c30c00030030c00030030000841041000c00020000c20800030800c00021040821800000840000800030821400c01401401c71850030000c20030c00c00c41021400020030821851c40001471041020030c00000c30030030c00031850061440031860000030c01440c00860030c30c31420030c00030c41421051461850000c30000c21030841000c30c00030c30c3104080003003140,0xc20c31460030031021c00000843080000c31062000c00030000850841040000c00c61040c51400031001c63063d00800c00030c00c30031061471c60030030c21000c30040040840030c21450000030840850061c30c30000000c00c00000020000820030030840800872491041000c00c40851000030861400030840030c00041051862070030c30030030c41000c40800051400c20071c82000000030c20030000c30c20031850800c00000c41050860031420030c62402920030c30030c0,0x800021050000800000800c30030c30801040850000020031000c62880000072c000210011040f4800c00c00c00000041041000c00001000c00c30030041000c00c71461420000031040820000c00c30000c30841440800030800040030030030041051020030030030031021400c00800c30031440030861871c00c00841800c22000040000800c30031451c20000030000c30840000021041050000000c21000c00021041061441400c00c00c20041400030800c3000006104003103105140,0xc30820000c31020c00c00c71800031000840840001050041400c00040821400041053021c00030802450030020000030c414314000000318010620a0000030840030c00030c20800030c20001000020020850000c21000c30051850000030000c01041041040030000c21000c30030041041000c30030031c41800800c00c418524a1c51800c31040030000000c41000000800c00c20850800c00030840891800000021000020001030000c00c31441451400030c20000c30851c51c2000080,0x21040000c20000c30c30000c00030800020030c01020030c01000030851821861040000c00c00030841000000840000800c30001041040850030c00031041040000c20000c50051891800030800050031062471861c51000c00c31051400041450000030800c00031040800000840001022472861441000030800030c30c00000020051451040000030800000c21000c01040000c30c510000308300510b1451c51000c00c41450001051450000c00000841000c00030c30c2102000080,0x1000c30000c30c30030030030c30041441040001440c01002051040800c00c00001040071400c51400031040030861451401001471400030000c41000000c00041041061000c61471851400c30030030c00000c30040000851400021030000801041461c71041061400c30c30030c30000000030c30840841000001840061450030c00041031041450001471881800c30c00030000c21420840030c30c00030030c00c20030031051470840800c00030842460851021430c31450000c30c00c0,0x30800c20030030821c71451440030c30030030c01020020000c51061871850000c30840c00000c00c01c40801460021050030875091800c30c00c30c30c30002841871820030c30030000030c21000c30c30030c00c00c30000c00c21030000c20000c20861000020000800020851400001020000c30041040c20800000041800041c00c30041041471c61841000000000030840841000030c00030851041861421400c30030030000c00030c21051000040c00040030031440020851c4105,0x30821040000c00030840820030c00030c30c30840c00c30c31450000c30c31050820000030030000c00c30841040c00c30c00020000c20850c20030000c20000c40c00c40800c30031050871c00c00021062041021400c00000c30841040c61860800c30000c30840800c00c30840030c30821020000000c30801400c00000c30c20030c30030041000000c30c21840c30041840800030840c21800021030800030c00000c30c30c01041021000c30c30030c30051420000051441000c00c2,
  0x30030030841850800040000c00c30800c30800000c00840840030c31020000c31431021800030c21070030c00030051000c31450800001400030030030000040000040000840800000c21041440000c50000800c20000000800c20031800c41470030030800c01020030c00c40800c00030c00c410410924a0030041020030030030c00c21001020000030800c214824b50a0002401c90000000000070050841050040040031400000840000040840035ca0890030c308234d0030000c2100,0xc30c21451850030030000031040000030850000c21851400c00c30c50030030030c51061851000031041800020000c21000c00c00c41040000c20030c408524c3400c63090000030000c21000c50030001041000030840000021000c00c00040001041000040031050051c20030c00c30c61400040000c20041861482441800c00c30800030c21021400030000c00c21051801860030c30c00c00000001400060c61400000840000840840000030c00000841060883481420000c00c2143082,0x1862092000c00040831041850030031c40c000000210410318a0000c21000c00c40000040c20000030840030c20000c61400801451820030031c60030040000c21461c70000c00c00c00031020000c30840000c30850800031000c51460030030c00c31050050000021041800000000c000008508410514e1c71800021000c41470000020030800c30030030841000c00001041042d03800000c00c30c30030030030c00030030040031040000040c50031470c31400c51c2003003185003000,0xc30000030840c21000c00030000030c30860030c30030c20000031020000021401000c30c20000040040041400c00c30030c00000840000021020000c00c21000c00c20021851400c00c30021041000c30021041401c61850000800c01020001401871850030c30801c020a2050000c00c40800000c30800040051800c01040000030c31000030030c00c30000ce34000000028b2c91c00031000030030030800030030031041441450030c00c40851800c00000030841071400000c4,0x41050000041062451041020000c00c30051040860030c22000000030030c30000c21021400000c20030000c21020030000840800000c30840000c30800030c80031c71450030c40801c618000210c3841040000031041001c40000000c41001051401c70850800c00001441040000c00c20000c20850000c20000c208000200208218a0800c00821440c00040000842c50000c21061850000c30c21030030c30030c30c30c30031850000031040c30c30c20061c51000000000c30030c3140,0x1000030841050031461c510208000408a1c00000c00031040030c50000c20000030c00c30030031041021040030030030800c00c30c30c00030061800c21400030842471800c00040841091860800000030800c30c00c31020031000c30000c21031821800030c20c20031c61800000c00021030c30000c00000800c20851060000800030821871040850030800000840c00030030040800c00c41c61021c508a0000001030030800c20030c20000030030c21040000030001821000030c2000,0xc20000c40c20000c30031440801070000000c00c010000310228700300010e0030000c43041820030000031001441020870030c30000040800060000c30801420030030c20030c21420030c00c30c30840800000001000000000800851800001400c31800001020000000800020000c30c20030c30c30820000c30c20030800c00041040c30800000000c40c52041870800c00041020001040800c30030c21000021000030001441040000c40c00c40800c00000841040000c2104100003084,0x800030820030000c21020800030c20871800c00c30000c21020800c30c30c00000040800030821400c00800000c50000030830c00851c40030c20821400030841800c22400000000001420000040820000040820000c20870000800c20020001000000060040800c00c30c20800030840000030800061001421440800c30000c30000c41441020821c00c30000040840000c00000021041420841000c00c30840840000800040000000c00c50060800c00c21020820000000c60030c20000c0,
  0x1461000c00c00001420851c61850002440021061830031041021861860030000c30840800030030840820000c30000c00030800c31040c41451c41041000030c41830851400c00030c21000000030000c41051000021c51020030c00c00030801040850031061450041850030c00c01440000c30030001000051051071c61800030c00c00030861820800c00c51400051c00030030c00000021451040c318b1c80000c01430000800800c00021020031400030030800c20030860000c0000004,0x850030000000022041041000c00051020000c20000c20851860030c00020070c01c40850c30c20030822061440000000020030040831021832461020030c30030c00c30840c30000c40823090c51440030c40821400030c20030c00000800c00000c30841040800c00001000c30c00c40030c31041421040000c31861400c00c00c00c00030830800c41860800030841861c00000841062061420000c02c41400091040820030000c00c00030841440800000c21000c0003084003000104005,0xc20030030c00000030c21041020030c30000c00c30c41000c30070850851420030c30000c30c21000000c00041040030030031040030000c01421040000030030c00030861842451461451021800c00030040000030800c21441040030c30c00030c21000030c00c00c30841000c00040051400c01000c42050851021400030c20030030800c30000c00030c21041021400c00c30800c30030000c30800c30000800c52050821440800c00030800c00c30c20850000c30800c00000030840c0,0xc20000030060040030000020000c30820020821841000c00c00030841450892400c00c71402871800c00c00c01041400000000c40850841c21800030850071800c00c30c30800c01c400728c1c90001000800800000001820030c30031800c00c20800c00030840030000c30c21021400c00c00030030c21041000c00c30000c21000030c00041020841040850000000030041440030c00c30000c30800c30c30000c30001051030840000c30c41041021470000030001021040030c3003003,0xc00001020000c20800030c30820030c00c30c30030c41020870070030030c000400018c3460030001040840030c30c00c00000800891061852080000020030030000c21041000c20030c20000c40040000800c21400000c20000c21020030c00c30000c00c30c01461441020000000c20000c21051451040040800050051420030871400030c30030c00030800c41851820840c00c01001020030000c00c41061401c70030030800000840001000c30800c00840041020000050030c3,0xc00000c00c00c20000030000840030821450000c200008200010210600300408a1400000841041401401491821460000030840051800c00030030030c00c30041041041000030c00c51061870030030c41000030c30801450000030c30840000021000041460000030c30851911800c31400c31c80800000000c21000000000021040c21040840030030c00c00021000c30830851841001071450061c40800c30000041040040822800000c21041001450030c00c30001070030052451c9003,0x850000041000c20051c61800c414b1c61441000020000030840c21000000c50000030800030841440030000020030c20030c20000050000c20030800c21820030000020030c00840851020800030840000030c00c00851040030c41451020030000c21040000030800030000c30c21040031821800001021000c30c21c61020800c30030c20030c21400000800c30c00c00c51041021440800c30030000c41000c00c30c30800c30031061400c31861440000000040030c00c30800030c2100,0x1041000c00051051451860000030800c00031401452040030030c00c00020030000c00031431060000000800850001041000c62061450c30c40041851472000020000800800c00000030030c00c30032400c30c30000c00c00c20030000c00c00c30840841041400030040000c00c30820021421040030000c00c30841000030c00000841040820000c21000020030c30030000c30030851c40050850030c00030030021000030021051851040000c210a1800000c30c210a248003003003002,
  0x41822851041030000c30030030030c00030c21040000851000c30061050030000030c30840030030c20000840000c30031021020030c30030c00c00c00c41040030030041000c00050061451400000c21000030800031001451400c01000c30030c21022060000c20000800c30040850030c31c71881400000800c300300310a1001850000c80801461460030c00c00c30c21000000021041031441000c30030c30051050001492450051c61400c00030c21040030030000800c0002106183,0x2800c30c00c31042482400030031852071c40040850000000001021000001065851800c40000c30800c00c30840030031071401051001852c20000c30000030000c00001040001000c30c01851020041860030851800c514a24a1c90000021001400c30800800000000031400000030861400c30c00000800c20030021421450c00030861070c70000000c00030c21040800c00c00c30c41c41031800030030000c00061051040c21040000c00c00030030831461400030c20030c00c00c30c4,0xc41050030c31050030020001000c928958c3870000030c40800c30000c00030840820030030c21000030000000030840800c00030840001001461461850031450851400c00c30030030030030821c51401451c80030000c00c01021021041c80000030000c30800000c30c21040030030c20000c21001041000840850030851c00c00c30800c01030820000c30c00c01040840000020020850030c00030c20c01c014a0800c00021020000c00031401000040030c00c0004144140007080148,0x30021000000c00c30000801022061800c21041c51460000c20000820000030800c00041020000c30800040820030c31c00c30030021000c50000c20800c00000c51000031001450000c31040800030840c20800000c30030c20030c00c20030c20c41400030d03400001000041092802c020d0000020030000000c00c20020021800000800030861441840000800c618518200300400520214e3800030030020000c30840030c91c21000000800800c30000c41020082062800c00c2003003,0x800001021041402071c00021000c00c20030c618400008314010700a1c82000c00030c00021040000000c41440800030800c30030000c308400208518224614614000300308718a0000c000200314308400310a4400030800c30c30000c20000000c30000c21441040800c00000c20030031021420030c300c1451060000030840800030c31000000030c21031040850800031000c00000c210418608019000314a0000000000c21040021c90070000000840030c00800c2000000084100,0xc21c60000c20000000c21040050041860030030030c00c31000c41400000c30841001050030041000c35c00c00846c90030c00000021000020030000c30840030040850030c40061c61021040000c00021020000c00c21000c00c20000c20030021020000c40802020861451440c00030800000c21000c00000800800020861000021000020c61420000c00c21000020020000820000000c41001030801471c00020030800820030030000c214000310014618400500008e1c0003084004348,0xc21040050000041051c00040800000c00c00c30000c40860000800801470031080000c51c91cb1c00060c51c00040000c71c00030c518a0000020000c30821400c00040000021000c40000c21441000051450800c30030031040c00000030840c00c21000030c00c00000c30840030850061840000c30840000c42041450040041400000030c30030840000c30c00040821441000c30030040831020c21c41400c00030020050001000000c21040030000800c00840800c30030000c2144080,0xc21021040030030800030030840000c30001040821050000c00c21000c00c30000c01441021000c30c00001040c21030800041000c00c30030000041041071001420030c30c30c01851461861450000800c00030030800030000030841040031061051040000031400c30000c30c00c30000020030c50030c41841040000030030041441020000c21c50861840000000c00c30000c30800c00800040c21021400030800c20850030c00030000c21041000030c20030040820800000c0080000,
  0x1021400000000c00041000000030c30840000030840841461800c31c21450050030000030841040041c60800c30c00c00c51000c00030000c30c41041850821c90030c00030000c40000030030071c61000000c414220d0030041083c51400c20000800800030041472450000030c63060000c40000030030071ca24d1c00000c00c30c20000c00030031041041000030840c01421451001000c31070000020001020000c308218000510000414d4000c30030c20000000c3003000002100003,0x30c30c41000c30c00000020020c00030000031451040851021c00030cb28400300b0032850821800030c30800c00c308400300000008400300000308410400010d1000c00800c40030030030840c50000800020800001040001000c30c00c30871c50041462052c51400000030800c00031040800c00c31040031050871070000c00040030c21000c41071000c30872451440800c30030000030c31041041020000030000c21040000c21000c30030000840800c01061c41051450030030c4,0x800c30030840851450030000000c30800021800030800c00021020800c00030820030c00c00c00c31420000c21000c00000c30840030000030851440840800030030001051041000c30c00c00c30000c00c00c00c30041441851000c31000c00030c21020000001041000861400c00c52080030c63851051460861020030c30030c00c00c41020822000030800c30c00c00000030030030c00000840061441040c00c00c00021041421041041040820030030c30800c30c0003004104102003,0x1060000c00030802051820000070800820800000c00c30c40040c000208200424000014010a0000000c20030821c93c00000c30c20c30000820042000c80000020030821883c31400030050000072c000310b0031c000208238000462c1c00c00800c30030001000800000001000040850c52c40822870030030800000c30c31040000c00c21061c51401c73ca0000c31000c30c20000c00c30c00000c30c31030851020c71840030001430000000c21041000c00c00000c2104100003080003,0x1050071800c30030c30800c30820000800000c00030c21040030c00040c00852c41073165923c00c80030c00020000840c30c00c30c00c30c31040850030c00c30021040800000021400030840c00000800030c20020800c40820030040060871800000021400c30000c31020000c00030c41040030041401400030030831061c70030030800c30030031001400c51872400c00c00c00841021040031420000861c50000c01021000000800c00c30820000c21000030000030c01060000030c3,0x850000031042871800000030000000030800020030000c21021450030000020030c50000040800c30030000c01041000820861c00c30030030030c21040030030c20030030c01840850030030c01840800c31c61861841461c00c30000c40030c00000000020051421840000852452023400001041041000030c30c21061000030c30001000c00c30c61040c30c00031050021071400c61c00030c30000030c21441040c00000021041851800c00020030050c22061001031400081800c3003,0x1800000030c30c00c51061472450000000841000020030030820000030001021021420001401c51060052481800c308f1800030030841461cf0000000800021051000000000800c00821800020000820000000c51001050000030030c00c50001000c50000000c20031001400801cb2871400c00c210218b0000031000c00001041000030041040800c41800030c01000030851800c00c200300318525028c0001030000c30030c31000000030800000030841000030c21860000c61840000c3,0x40001020020030021000c00c40800820031030821c00020000030030c20030030c30c30000000841000852021850000000c41451000040001020000c20000c20030c30000c41000c41860060042470030c00c30800800021001031800c008414510800008014714024a0000000c20021400030800c20030c41461800030031041000c30030070001022401820021800030c200630000314938e3080050000020000030030041040031870800c000530c1ca0030000c30c0000000002000086,
  0xc20030030842800030030841000020000800020850800030800030820000820000040c20870000021000020030041051400840000c20021800871c70030c00c408619a2cb0000030030030c00c00800000001000040030c20000000c21400c30c00c30000800020800001020040021861841800000021031400030800000c31440041461400000c30841040000c20000000000c00001040840841021020030041030051000c30c51c82400000020000c30820000051051854870000000800c0,0x30c30062850c00c00c83ca3c31060000c42020030c01041000031070800000000040030800c21400000030840841030c30041800020000c00020030800c30860030c00c51060000c41420000800c20001000840031000031050800c00c22000c82800c31890030c00c00c30000800c30821c51040001000800c20030c30c40800c00800801000000800030041400030c00021880000c30001892860030020000820020001000c00820030000800020800c00c21000c3003002002140002003,0x800000c00051840052081451cf34a0030c00031000c00c30030000030840841441400000021000030c21000c31052000000000840030c40000c20041451851800020000c30c30880000040c720a1801000c00c40030c30020030030050052400030892001942850000c00800020000030c31400031041c00020000030c31400031040001000041800042050830032082000840000c40031420021000851000030071c60000040020030030c40030000c30c510014600300f0003c018d000105,0xc72400041cc2400c30001041001c20000c20000021440031451400c00030800c00c00800851440030030851840c00030000c40800c00020000c30860000881c00030800021000031440c01800000c70031063060031401c93c51001800c00000c00030800001040000c21450000030030081440000c71400c52092460000c00800850030c30c00c30c00000030000030000800c32c00052c40000800c30030c00c00c00030840000800c00000c21040851400c00000c30841000000c00c3104,0x20b0030001001451870030c00c31820000c00020030c20030030041c31041060031040030000000850030c30030c008614d1800030800800c00c00030c41040800000c21020000c20000041000c00c00861421400c00041040000800c20030040800020030000c40820030c00031020030880031000c00031050c41460001000c00c01040c43080800c00030030c00c00c008410414818a0000c01020030c00061420000071030c000000814d2d01400020000800030061401450051850800c0,0xc21000021021431822000040030800020000c40030c20800000030c20030c40c21400030c31041000c00041001002071c00800040000000030020800c30c00c02040800c30c21c01871c21c00000041450800001400020030c20030c20000000800c30042c21040030001822080800030020000000c40000c20030850000c30000001041040000841080000c30852000030800000c31030820030001021000821421c60000001400c60030c72060000800c30030c21000c00c3084084,0x30030c30000000c20000831021451041400081c61400000020000c20861040800c00c30000000c21040800c00030c21001861400c41060800031000030c40030021020000c20000c20030000c30840000870800c51451830000030000c00000820020051421c50000c00000820020051421c00c00031ca1801881ca2470030c51000c30c00c00c50081480000001800c20030020020020000000c00c00030800c20000041040031041c70000000c00800031030051440880800c01840041c0,0xc60000c30000801851040030040030c41851400030041041c00c00c00c00000c21040800c00041040000c00c00c31041020030030871421440000c30030030001051441000c00c31061451400030000c20000000031040000030031040850000c30840c00031040c61800030c00000041451040800030030000c30800030800051030851451400000c30c21000031041400000000030030041070041862061420000020000860030000030000850001000031000c00000c21000051021460c2,
  0x30c31041041000c30c00001040c21000c00c20051421400030c00c41000030020041400840831402491040801020030051c71400c01041850030c00030030031041000851450030c61800000c30000000c00c30821400030c30840c00000c30c00c30000c00041041041021c00c00c00c30c30000030841000c31441041040030c30001030000000840030000c00c21040800c30041020000020000030c01050c51400000030c41800000030851040000000c2103085100188140005086180,0x1441451020030c30030840031040820030c21000030041030041451020030c30c30001001451020800030c21020030030c21000001050051420030000c20000c30800030030840c20000840000c00040840800c20851000000001840c00c21040000c20001c51450030c00020041830c30001441040030c30030c50840030840061001450800c00c01041000c30c30030c30840030840031000c51422400030c01040840001840040050071850030c300410010208308b00618c0030c00c30c3,0x30030000030000c20000800c01021450000800c01020040050871851020040070861450030031061421851000c01041000c31441000030c30030c30030c01861040c00021070860000c30030030c51041821440001000840000c30c20020030800c20000000020020030c31c00040020000c00000c21800c30c30c00c00c30000000021001021040050030c30c01040800c31c00c00c30c20000031041030c01040852050000c30c30820030c00c00c21021040030c00c00041421000c00c3,0x841862000c42081400c31851451020800030030001040840841000c30c30c30000000c21000c00841451400c30000800000c30840000000c51451481400021050031c51000c30000800000c20000000800c214408518000008618a0000800030c30000000c00800c41451051401852460861400030c21000c30c30030c30030c30c00c30000c30030000000c20030040861041441041000000c30c30840030030c00030000030851441000000030c01421841050000030850c00c2184185142,0xc30031c60030000840000800030821400020000c00c31420850000030c00c00000c21000801451400030800040031451c61440840800c30031020000c30800031000c00030041050001c50001001820051880000c20030000c314018500010018200518908600010724a1440841020000c01040841000c00000031000020000c21030c20030030840030000800850032040c60030030800030841851861440031000c01000c01821040001000c20000c20030c30000041040000c00030c5000,0x1040800c30c30030c30000041440000030c00851441c40841000c30c00000c01040800022081800040000c61800c30030020020000030000840000c210000308418000310418700400008434c1840030c30031400000021032000c33051c51000061450851461800c30030c30000c00030841000c30c00030c20000040841040001c40851000030c30800c30030c00c01051040800c00c00c51040031020851850030c00000030841040000c30800c30000c30030c00c30c00c30030c50000c0,0x1441800000c300000310520d7400c00000841400c30c30c411064a2000001000c30840000c21030c00030000c20030870c20000020000050030c20800c00001051451490800000021400030c30800030840c20030c00c00030800c00c30c30821440000c00030c30c30841000000c00c30c30841020030c30030000c00000851441040030030c51040800c00c00c00030000c01051041851450030001451450851400c00030800c00040840c30840821400c30c00030c00c00c0184084084084,0x31021040001041400c30000800c00c00000800030820000021000030030030000c01851450000040800020030040801491850030c00c90052000030801420030021000000c00000c21441040030030030c20001040821401051450001401451031070000c20000000c41400050800020000000000c41020860082c00071023472000c62000040022801d00000c20001032000c00c50800030c50071400040030c30c21801423942c00c00020001020851ca0000c31c4003002000007,
  0x800800040030800820000800020820000820030000c00030840031400c00c00c01001050800000031440840031001432400030000030c00800c00c41000c00840c70000c21498200030000021040030001430030830800020000c00000030c21000040840c00042000030030000841000c01001451440040030000800000c00820030030c31c00c300508a1800030800c00c00c00021040051021021850031000c30000c20000820041451c00040030030c20030c00c00c41440800c3003102,0x30000000820000000000040800050880800c00c00000c00020000030050030030031801000050c318b0030000050040042020021000c00c00c00c60031800030852471020030030030030030c41c02021001050002210033490000c00000801400040030820001001870000030840c01070030031000000c00800cc0000c21cc0030c00c31400000c41833800042400000000000c00030801061800030000c20030820040860030c00c0144146000004000003004145106480000006003,0x1400031400000c21400c30001041cd0000840031020000020030021041400020020850000000800850000041420000001080890000030800c30000c41041020c30001041800c01021441051441c000418b1c00030021021000000c00c00030841800c30c60c00c00041000040031400000000030c300000330d1c73400c00000840c00000c40031050000030061841441c00c41cb3c00c30040800060000c41001801403020000030021051030031000821430c40000031c0000000000003003,0x1000800c00030c31000030c30031000c20800030800c20850000c00c01050030c00001041401020080082860000030830060850c41070030030041400c30001051420000c00800000800c30c00030000030c21041421000800c30020061440030030c40880000840c00c00c40840000c41030000c00c00c01041000c00020000840041451491800c30c00030840c31000020030000c51040800c00c00000c00c21030030c60030051400450001073890000021000040c00c0000003084002186,0xc30000000841021000c20051801070000030c41000c50800c00c61400030892c91860000c20030031050071461800c00000800c20001041800c00840860031860061801000c00c31400001400000001021051082000c31914000020000030000c00c41021040c40000c00841031000c01c00ca0063c80030030800000030c20020851400c00000050000030000841820000000800021000c41471400000030030c00c30c21830c80000c41800030c32080030030c62d3200003080003000004,0x30840030030c70800020030c00051031050000041000c51400c00c00001450000c00000801400c30000c20030800030840030000840c30c40050030040030031450030001c00041051c00c01000c21002402001cb0030040031c70000030c30030000841021041000020000030840840000840800001461850040820000020030000c21000000c50000030841040000050000000030840030c31450000c40030030860800030000800c21400c3003003003104100000084003000080,0x2001871800030800c000314500000310a2400c00000030031041400000c00c21041000030800001420021400031082050043800020030030c40030c00c51893ca0000800850c30030000851000c51421c00020000020020020031460800000030031051cb24a4400c30030c00c30000c30c21020030c30c21400c30030c30800020030c20051400c00c21051461400c00c00041040030000c21401c51400c00020030c41400c31450801030c300308400300310671f44f000000003080002180,0x31021801032051c51400c30030c21000c00030c20030c00030800c20030c30c41851421440800c30c00c30c30800c30030021081040030030030c41000041850000c21c22430031451c71400000800c00c20000020001820000000020030800800870030030800800800030800000c20000051821800c30051001000c42071c00c00c30800020000031441401860860030000021000030830000c51061850800c30c20000030840001060860870030000c21000800c3003085005000004184,
  0x41000030840041001460000c21001050000c00c40840000800800800c00031420052000c40042490030030c33092000030800c00c31040030c40800c00c00030001051051400c41881c61800030040800000071420000020030001851400c61840030030030800c00420031451cb1801000c00041050030ca2800030000c21000030840840840030000c21400030c00c30840030c30c50800030030c30000030041040000c30031001851021050000c210308b1c60030000030840c2100000,0xc20000030800c00030840000c30800021000041451451400030c20031001861450030c41060030030840c30030c00c00000c00c21461000081000c00000c21000c410014d1420000c30c00c310424e1400c008a2080000c00030c20000c40000800020800c30c20800020800c208800000500448e18b0000001400000020030c00c00800821c00c30000000c00820001000c20000c20800030c20c51800040c80030030800030800030821400020860030000c21030800c31400c00c30030c3,0x1040030030800c01440030000c00031041850040c40071c81c50031000030c20020871c71860030c30030800030000c20000021040000800030c30c20800800c30030001041000c30c00c00c30031041451000031051450000c41020030000000c21041050030c31862400000c30c514000314a1c00030000c41041442880000030c00c00030c41000c61c61820000000031041000c31000c00c30000030841000041400030c30000010851021ca1c614b0000000c00021000c30840841000c3,0x800030c20030c51800000c30030030000840c218c1ca0061800c00000c20030800871860050800031c718b0000c20081401850030872400c314954000210000010410010835c2c00020000840030041400c51800000001000c21000001041000c01001461840c00c40051ce1800000c40041000c40000000c20000030841840000c40000030801401071c210014e2000c00020000c20030c40c51400020000021000000000c00030c30800c30c00c00800031080030000020030c0000003,0xc31000000021001032050000000000c30840020851850000020030c00c00020c30800860000001441041020030c00c50831430000041001051c20000c30851840890030800041030870030041402100000021000c00000c21041000021000c00030841000020000c30800c31021400020860030000840030c30c00c30c00030c00c41051040000000c00000c30800851441030840800030800c01020030040860000021020030c30030c40850030000c2100084080004004100000004000102,0x31440c41881400c00c50031c200300318010018a1880000c40c30000c31021000c20001000031000c31400030800030841c00c00021000c20000c30840030001400040041460000871c92c00030800040000841400030040841c62460030c30c20072000c00030041020000c00c30c41400c32c81401000021470082000c30030800c00000c21041040000000841030841000030823401040042ca0000031030850000030c00020030c00821492070000000c00030840000c20851840000c0,0x30061000c01c51841860030000840000030c00c81001450000020852492061860030c00030c20030000800c30001040000040030000030052880030c01461860030c00800c01071491451000c30001030050000c01c41000c00031440000c20000031020030c91800c40850000c20000c31000030c30000c30843050800c00030000c30800000c00030c20001020801861441020000c00c00c00841000c20040061860030c00c00c00030841041071481400c00c00c0003080003082145003,0xc51040c20c314628c2000021070000030c20021400c00030c21000c00c00001021041000c00c00000c00c00c31400c41051040001000020020000820030000000020031040851800030001421450000c00030c30851041870030030800c00030840000c21000020030c20850000c20030000091020c30c40060800c30c00c31000041822062000c43061400000c00841000000800030800041031400030030000c21000031441450000c51000c41c70030030800c30800c00c00c00c4104003,
  0x800000030c50041400000800c41400042050000c00030850001031061c71400030c00000000800c00021040030801451c00c00c20000800c30821460000c20030c00c30800040851400ca2070000030000000800c21400001030c20030c41850031470030030030001041000c41072000040020000000850020820000c31030860001000031c00c00c00020030000000c01440840030c40800040800c01421420030c31030041420030050800c224e5870030000c41060000000c2080000,0xc00c00030021041451c51440000021c40820000000c40841000051040030c30c30030c00c30c01040061850040c00c00000c00021021041030ca1050030c00800c00001001041001031491401070850800c00000000c41041040030000000c21041020000000000040840051850000c00021000040861c50000c20020030000c30840000c21020000c20031041451400c00000c01051440000c30c300928500300310a0800882000c30c31053460030c50030030800c808d0030c0000103,0x30000c20030c00c31021400c30c51441450031400000c21000c00840800820860031001420001070021922490000c00c00000c00041841041041880000030800800800c30030030000c30840030031051800030841450031c52070000c30030c21000c30c30000020030c30c50000c21021400000c40031041400030000c30841c62c90030000c21040030c50030000c200314514b1800c00030030c21051000000000c30841040000c21030c00c00c00000c21020000030800c3000085085,0xc30800000c00c50c410308018624f24b0000030840001021020000c31000020000000c21000000030021461030841000020000c21000c00000c21051441460000840850020030030030c00c00c00030c00030030030061050050000c21031491c41000000871020001440062420000800030800030820000820000c00c30840030c00030c00c00030c21031061451401050800030c30001040c000000310410400310008b1800c31c71800021030030801450800030800c0000085100004000,0xcb1c00872000020051c00c30c01021c828000220f3800001000000c00821400c00c00c21000c30000c00000840030000c00851440030000020031051000030000841400c91851850000c31400c00c20031c50000030c00c30c31021820030000021060800030030800c30821441091c700300310600538c0030030030800030800c00000c01021040800030800c00021040821850000c30c30800030840000000c00c00c00c31841000c00c23050800c30000020030800c30800c41c5080,0x801021800030820031880051c02061000c30c30030030840000051891021000030c20061440000031001830001082060000840040000c21840030001040030000031801451081800030c21000000c40081400c41890000800800020800020800030c20030000800001061840000041031040021000c41450800000030800c01001041800c30800c01051c00021000c00c31043123000030000041041000800c30000c20000c21060000c20000c21081400030030000800020000820030c0003,0x20030041451421000c20800c30030c40041461880030001040060840000c30800020030c21481c00000c31040c00c00020021400020020030c01021c62020030000031021001001061821400c31850030030c00c00021030840c20030000c21400c00000021040030c30c00c00c00c20030030031041051400c00850821840000c00040030800c00c00030c20000840c21400c00c30001041001001071061400c00041421400c00030000041451400030881451450000c00800c30030c2000,0x1c92800c00030840030c00c30030081040000030870000821471400851800000000c210400010308510000308000408208914a3470000000c00c00c30841000030c21030031800c00030840800030030000c21040030000c30c31040061860021871800000841030000001420030000030020850800020030030841400040000000c00820030c60030030030c21000c30030c00c30c00c30c01451000c01821061c00c00021000c00c30c30031000061400c30800030051041401871c00c3000,
  0xc71460030c71471c50030c30030c00c01051041000030000c51040800840021421400030000000040841421001401060030030000040041491000061480030030000041071001452480000000c31051443dd58b0000c21030c00c30000000c20031400030800c00020000c20030040800801451851020850001020801c61860030000031401063450030030c00c41451060030000c21000c30c00030030800030c30840030c00051000051401460030801461400030c41090000c410a00320a,0xc30c20800020861400c00000800c30c20800020860030000840030001041000c30030030000021441030c40801c51c71850001000000000040840031450000000001021000c50000001000c00c31420001020030030840800041400c00c82471800000000c30840031400c00c30031451000c30c00800c00000030030041041000c01000c71461c81800c00c30051040030c30020000000030c21040020021061451881c71800020050000800000800820021401071800000031040030c5003,0x1420073450800030c00c00041041000c30030001041051400001000030c00020000c20030881400030001400c00c424830e2800020020000040c20000820000821860c00c30c00c51000c51460860000800000030840000840000000c50030000031841071430800000c71050031460030c00c41400c208500308218000300310a2401c92500000c01000c01021000c01000c01020000000800c30000041021020000821800030000030c20020030c41850000851061861400c01000c0000080,0x840000040800c01020030000c00040001461460000041041c71851000c00030041040000030840000041000041460030041861480030000021021000c20000840000030840850000c21800021020001030000c21051880030041870800030800c00000c30031021041020000030c30020030c00030860041800c30000c21801071c00030c200000518a2800001400000000020021400800c31860030000800c31421000c00020030c50800020000021020030000040840030c00c2145140105,0xc20000c30840031800030800030c21000c30c32470030000c21000001021020850000c21081c81850000800030c00030800000c31020030000000800800861400c00000c00c20000840030800c21c00020000820000820000820000040800040000c30800030800c21c20030c00c00c00021001041001481040040051001482070000030840030030000c30c01041040000800030c30c20800000840040000840000040041071400c30030c00c41021860030001c02071c61800c0003003,0x1400000030031040000000841021400c00021021031420000000c20030000000030c01451040000000030051400000030050000800030c30840030001021c71800030c00030031441040030000030841800051860030000c30860001461c60030030800c00c41000c30000c00c00030000c30841041000c00c00c00000021000c21400c20050800c31c71871850000021000c20000840041c618b0062482880022070030000040840000800c00030000c2000104005182140080185144085000,0xc21021860000c30840041400020030c00020041850850030030800c20000c30840000031000030000c31400030841461401001441080030030c00841400021800021801062400c21052800c018c2480000c20030c00030851000c00051050800000841000c00c00041401861000c00c00041401860030c81400030c200318a2071860000021020030031400000c00050800c91400000840800c30c00c31021c00c00041042c90000c00c00c30840030030000c30841040840840030000c2,0x1000c21451000040030000000c41061440030c61860000c30c000410010410400008500318c1841400000841400031000001c50001020000c200308a00314d4470000000840000c00c41030831c61472400021030000c00030030c014200518610408000800318928c0030000000820030c00c00800821c00c20000040001000c20000c20800030c20c51800040c60000800030c20000c20850000821800c00000840840c20030c20030c00c30030c30c00c41000030800c31400000c3085140,
  0x30030800000c20020000c31040000800c00841000c324a18a0000c00000c30800800c514514408410a0000c20030000030020800040020030030820800c00c20870000000820030030041030000841461800000c00c20800030820030030c00c21030840030820000000c00030800c00c20030001030821450030000c20000000000c21031000c61041000c30851421441000c30001450800c00c31000041061800c00c8184000000002000082006000080000103003004000003000003184,0x840031041400c00021050881800c834c2081c00c00030c30840030000000800021040031850000030021040030c30c61421400c21421c51400000000c21000800c00c41000c31c00030800c00c40800841442472061c00c30c30001460860000000030840001000c00c20000c30c40c41840030c31c41401051460030800c30000040000c30000800001400c30030050841020800000000c20030840030000c210700a1c70000030c41061800c30000c21000030c20041851870031401081c9,0xc71881400c00000c00c20051400000c30840000041450c30c01030c01041450030030000c30841000c20030021051060000c00c20000c31021000c30040000c30800031040031451c51451000c40001400c41482091c00030c20030c00030851800001041491860000c00c00030840030c00000030c01400c30c21031c61000000030000c30061400c30001040031040071400c00800c00c21471000c02090000c20000c40800c30c00030c21800c40000c20000c30800c0102000080003003,0x30800c00c00c51021460c61400c00c00c00000000c21020000041000c01051400c61841020000030c00050000841c40800c51851000000841040021421c00040030030030c51040000000021440850c41871491851c20000020050800c00030030c51840c51021431020000030800c30c83861800c00c20020030030041000c40c60000041020000c00c00c00030030841000851441000c31441400c00c30800c30030c00030c21040c71470000c31052081870000000c30841030c3003100,0xc21020030000000840021400c30000030840030030c20000030000c20001051460051851400c00000c00000c21000c00c40000c31030c21061450000800021041851c62041040000c30800800c30c30000840000c30850030000c20030030000041021040850000c21031420000030800030c21050030030800020030000c21020030c00030c21000000c00800030800800c30030000c21021040000c31401871040001450c20860030c30030000c00000c30c40c5140003086147102000,0x1c60000c30c20041401860030030c30800c00031041000c70000c30030c00c61040020001001071c60030c41052c00030c21000c40052126000000030000020000800040850000800030030c21020800800000c20050030030c20030c30c30041021850000030840030030040c00c00020030040c21001092402082000020030000030800c00840851040000800000c21000001840801450020821802062000c00000c51091c00c30030840041891800c010408000308410f3000040000c2104,0xc30800c01020030c00000c51401420041440072850030c01000c00030c41040000840030030031000c61440030c31001451c71000000000840030000c00051040000840021450000c30c01841000c01440001020872000030c20040840800c00031041482c00051c60000000850000030821000c00030800031800c30ca5060030040030000c80840040030c71800040000c00c00c31440000c00c50030030030030030c724a0000020000020030030c20800800800800890000c2002000086,0x30031001030800030c210000308414b1800001040800c41c60000000c21040041800c00c20000020000031400c00c20030000c21020000c20800030800c00030030030c30c51020000c40030000c01040800c41851041800030800030031420800c00030800c20030020020000041041001041c00c00c20020030000030800841450000c41050030800c000318514a00008000200418400310800000010b2890000c01041480000c00030020800c01041000c00000840c2102104145180003,
  0x800c20c80851000000051000c00030c20030031040062051441800030800000000030c20020030c61840030c51c500608a0030030800c00c20800c20000030000c20030030c00000031021000c00c51461451040030c00031051c00030c00000840031472481400030030041040c70031442401c92c00000c41000c00c30c30c00c00041021041000020000030800c00030000030861040040850040000030800001050841400c01451000020000050030c208d2400000c51400c31872402cb,0x30030840030030c30c20030030000000c00021000c30851000c30c51441021030000021070000000041451c51400030021000c00c21000030840840800030040861400c30c31451800030801420000c00c21000c00c20030000024451400000850051400c30031000c00030031072001880000c30000c41040030041400c30c00040030000c00030840030030c20000c30800821461c51041871472000000000021040030000000000c20020031861021400000c0005080002000180003084,0xc628000520a2420030000c00800040030000c21040030030000c30841021400c00030c20030000c51021440000000021000000840800c31800000020031420000800c00c00030840030c20000800030820000c21000031000030c00030c21441000000c50051800021420030c51421c70000c20000800c30000c00000c40000c00841051041000041031061840850800021000020000000c30840840001021450030000c20030000c41c01850000c20061871051400821460000c20000c2080,0x1050031060030030040071440040000c30041c41881c20000c00c21001052800030000001040030c51020030030c508000318000a1441000040000c01840020000021000840021080051800000840001040001031c60050800001021ca2870000800c81490000c21030030c00030031040800c51840000800c00000030020031400020001460000030800c20020001021070831480000c00c00030800c01020030c00840c40860001040c60041421000030800c0102003004080103000102280,0x800000030021440030800000030841000c20800021000c20030030c00c00030800851400000840850000c20000c20030c00000c01040061c40850000800c30040800021021861860030000000030841040030c51021021020030c30c00030800c00031040800c00041420030842081020020000030c30c20031451050061860800c01000030000030c41021040000800030030c00c30800030000c21041000c00041840821400030850030051441400030c30021430841450000000c2100,0xc000000010410200000410408610010514000300000314900000310a2051440852801090000c20030000000821400020030c00800c30020850000c30031020030020030c30000c21000c30c21000c00000840030c00c01021041050000850030c20c30050800c62871001050030c30c00c30c51800c30030030840000800000c20000c00c40841400c41461000000c30030c40030c00c31441440031020000c90030000c420924a2400040000c20050800800030c00030841000000c2102002,0xc40030031420030c30030c40c30c50870000c00c50000c00c00071881800030031c00c00092862400020030021020030040801030041050800c82470030000030800c21400c00001030841000c00841452000030800020000c20850000040c20001000000000041041061400000001041041400031071851400000030031820000030031800c00c31c20030c818000014418b2400020020851800031490000c00c30030c41041000c30030041400c01061c50000c21851c80030000c2006000,0x1020000c20c70030c21c01870000041450022880030030000c41431040c70051c20030002440872870000c00c00021040000800820021400860871820000030030c41053490030c00c20000c00000000c21040030c00c30000c00030000030841040c00000c30c20030c51851840000c00c51840031c71801c51441040020030c30800c30c00c30c30000020050030030c20030030000841040030000c21000021000020030c30c20850000c00c40800030c00c31000c30030c30c41851400c0,
  0x50c00030000c21000c20030850030800c21800c30861451040041071450000c30030000030800021000800c20000842000030800c20020851800020000c20800c00840800020870070801801c20052101c00000021021020000021440c00c30030040051c51c60000c50000020000c00c30030000c00c21000020000820000c30800c00031440820000c00c30840801020820000820000c20031400c60061c90000800020800c00030021000040850840030c30030c4082003003084002,0x30c00020000c21000030850860021000850062460030001401871881c00c00000800000c00800c00c00c00021000c21420000021000020001000000c01051421451c00030000c01021000040000030030800c51400030800c00c01441c00c01442071450800c00020c40831021821c00c00c00c00001021000021050000800c01000c00030c41450850001001462060061c90030030800c30040000c30840c20800c30c20081882800c00c30020000c30c30820030030030c30840030c7144,0x14700008408f2481020021060030000021040030000c30000c00c00000030c61040030041451021030840800030820000800c00c00c00c20000801051800030840040800c00c31000c00c43c61400020000800020030800c30800000800850860c61020030031c92070061801480000c30030c30030c00c30030000c30841000020030c00c41020030c30c00c30c61002421851000030c21c51040030c00000c21051050030000c00020030c00c00041c40851040061020041800c0002102100,0x1041450850030c30c00c30000c00021031040000021042440000c00021040800001021030030c40050031400c00031023882050800c00c00000c30841400030030c30030840030800c30000000c20030c30020051861021051051400020030000c30030030040030c01441021041400040001020020030c00c00000c20000800821400851821440800030c00c30840000c00c21020000000800020030030000c21000c30860000c20800000840030000c30800c20800c3003100142003005006,0x10414710000008000308000314414518010c0000050000031420000c40030800030c41021020000000801461041000c00c01031c00ca3000c00c30c83961c60000c30c30800c30c00001020000c30031020800000021001451020030031020800c00031040880000030c30c40850031471400030c00c30c20000c31071461881800c00c00030001000c20030000c21000c30800c00030c00031041c51850031c51400030000c30841040c51851040000030c20c21440c00c30030001000030c4,0x1450000800c00000c00800030800000030030000021041040030001021040c50030040800c30c41061401c50c61800000000000c30841000041020050c60030030800c30030030c00030c40041040030000801451451450000851830000c20030030030030c20000c20000030c01020001851450000800c00c30c40800030c40031080030c61c50030001041c70050031480000020030c21400c61040000030030c410a1c00000021000030c308000200418500314014a0001000030030c4000,0x840800020000c20800001430c208018d4080860000030840c20021030000000841062420000c00030840840030020851401042861860000030030841000c00c01050800030030030000c21021451800c00c70000000c30841000030030800000031400000c00c61851021442871800c00c00c20051402050030030c00c20030c30c30001081000c40800c72490000000030840000c00840800021060000c20030000c00c21040c30840000840c3080003003000000104102105100003105145,0xc20031c00061860000032060000000031441001871c00c00000c31050000c30030031432050031021400c60030000c21000800c00c20001450051400800c00c00030851c010a1401870000c00c00c01041050031000030c214000200308828000010900024844f3400c00c30c20000c30800020030040000c00030030021041000030c30c01021071020030040000c30030030000020051041401071000c30030800000841030c30031071000c40800c00020030030021420000c2103,
  0x310010a0c21020000841800030800c00c01040030040071451400020030030050050030000041840001000051001ca14010a1860030030000c30850051450800c00031040030030000c20001001050c00c30030030001041041041800000c00c00841000030c30051831020861431400030000800030821890000c00c00c21060021800c630b0800030c00c00051451400c00c22400020000c210000410334020b2400c00c21000c21471820000001040021430850091800030030c2003,0x1800000c00840031400c00840031870030030881860000c00c00021000030840030000000c21041000000c21000030851450031470030000840000c20061800c00c00000c20851041400020000c30820030000c210408a2800001421070030021000c81d22420000800c00c00030030030801c61040851000000030c00c41000892421040800c00030800c00840851000c00c30800000c00c30091440840001020051421860000040800c00000821440031470851860031c22800000000c2100,0xc51800042091c81c00c40030031432460030001441871c00030800030c30800c30031421400030c30800040000840021451440000c01021420031021000030821400c00041030041070800c71c20000c20000c31000000c30c30040c50030c30060030000840030c81c00000021030000030040850030c60030000c00c30030001041041000851080030000030021041000c90030000840030c00000c20050001400c40c40c51072800020000c00c20000000030040841000000c0102105,0x20a2400c00c31000000c20030031841862481400021000c00030c000300414b14418500008008400000300010514a0000c42491c00040000c21020000c20031420000840000030c20030030c40851020000800030030800c20030000c30840000800040031020850030000c21030840001000001041000000001030030000c30840c30031000c00041000c00c00c00020050051c61051440890030c51800030000031041400000c21000040000841040030c30800031460001001091800c30c2,0xc31020000030c40832860850000c00000030841000030c20032451000030c40030c00c00c20030000c40800c20851400030c40000030030020040872c52020000c40000021000c00c30030020851050030c41c80030030030041051031061c21890030000020030030030800021021800030800c00030c21000821451450030030800021050030020851000c00c30031020040031800000c30840000030020000030c50041450000c00031820030030031000030800c30800c20870030c424c,0xc00c20000800020851400c01001451c41c70020800030c30840052060030030020030c00c30000851040040c00c010200000314c1481020800c00000840840800000021450000c00c21061450800c30001440000031000020030001050c41450030c210000308a2492800c30000c30000000800020000821401460000c01041400020051c70000030000c20860062062470072461800c00020030821421000000840000800000000041041450030c00000c4005104000085187145100002100,0x1870000c31000c41c80000c00030c40041400030800841401072471c00021000030c00c30030030c21051000800c30c30800c30c00030c00000800030c30801051441040800030030000c30841400020000020050030000c30841000c00800040001020000000031051840c41450000030c21000c00030880800030c21051451c50000800020050030000c21040000030030800031051400000840020051451800c30001000021040030030800c00020000800c30c41801400c00c2003003080,0xc00c21041040030030030800c00000030841401040030c31050000c20000030840000021421c00030861c60030030800c00021801450000800000021000030030c41040841800000c00031040831850000860000800000c618514328e1820030001030800030800000021000030840030c00000c31000021040c61000020000c00c21001072c81c00c51400000030840000c00000000c30840850000041040001031c51860030c50000000060000001000c51440052ca2000c30000c00c9,
  0x2c00c30030001001440800030031030030000840c21840000c41c21400c01030000021400c00000c30c41431460000c00c20000c21050030c00c00c20000c31001460862400000000030840840001051821400c00c20031400c93800034070030000c41872ca0030c00c30c00c00000841040030000800000c50031050031861021000c00030840000040031451020000030030841000030000800021021c00c008000300000408000400014508618800300300300314400408a1c61400030c0,0x30840030030c01000c00041c41451800000ca1020c61400c00020001031400c21c40800c30030000030800c00030841050000c20030021000051421460030c00031431021000000050030020031c50841850040ca1800000c00c30041041001041030800000c30030000c01041041400c30c30031822400030c20000c50891c00c41880030c00030030c31041000c30c30000c30c21400030000c01021040001000030c30c60000cb1870000840000800031861c60030c00c00c01851461c8,0x40000030c30000c01041000851400000c00c31000c00c20030030800c00840001041450000c21000c00c40c00031000000000801820030000030c51422840050030030800c31020000800c00c40051c00c53081460870030001800c01802481450041800020000000c21040c21050000c20030c20001800c00c00c41040c30c00001041030c40061c70052400c00c20c22071800000c30820000800040c50030800030001020031062420040060032c91c8140002004087086003000000003,0x30000841000000800020872472480030030c00c32800c30030c91820030c00c00030c30800031001851400040030c61450000001040030030c61450051800052062000c00c00000c21040030c00c00c00000c00841040c21041021400030c20000c00030841000c00030c20000840030030c01041040041421420030030c00c41040030040001841850861400c30030030000031041040000030800c00000c51020030041001420000c40031400c61872030c30800030c4145145100003080,0x1000c00040000030c00c21400c30000021030000021000020000030000800851440c50041450000020020030021000c01021060030031000c51482020850001061ca1441021400040030c00c30030000c31440001052040c30800030840030c00c01030800031000c41c60030001040001000021051450030c00c30c41070002071c50000030030800000001400030831c00c53c71060800c00c30c20030000c21000000c00051021400851800001000020000000c30850841082c7240003080,0xc30000c30841000000000c20030040861000000c20030040860030030c31000c40030001041001c91871400000030c30c31040041800000c00c20000000841000c31420000c20031461830040882800000030c00031441000c21cb2000c00c30000800801c82072041c51421850030c00000031041041000c00001041020030000840030021400c00000030820030000c21040030000c41020030c00c40031421871860000c00800021c50030c00030000030030800c30021061041c6188185,0xc40c02041880871c61450820000c30840000030800c30000000c21041021440000030800c00001441021400030800030c20000030c30c30031021040001c20000c00030840800c00030c40051400861450000032461850000c20000c30800c30c30000c42420000c00050c21441860000c30800041020030000030c01861452061860800030c00c30c21000030800000030030850001000c00c00c00030000841040041040000021441450800030000030841430841000000c0004104103080,0xc31491021440000c00041040000c20000c00c00041041000c00030030801851000c30000030000041000c51441000030800c00000841020000c20030000840820000800c01000c30820000030020800030820030020030030031040031831400c00041420870030030800021000030c40850030001040030800c00c41860872861860030030030000820030000c30c308314500314a1840000040000031450861851000000800c00c30820000800020800c30030081020820000c3102289003,
  0xc21000c00c00c30840850030c00030c20030c00000c20851021421800c00000c20030000c21020800030821800030800c00030840800030840000801451020851800c00030840800030800c00030840820000c21000030c00c20000c30821440000c00800030821400030800c00000c21040000000c00c21440000c30800c00c30051021461450000c20800030840000030800c00030030000030800c00021021441000c31450840851020000c21000000c20030000000c01000000c2104100,0xa1800c82400020c21472050000030020000021000031042471400c00800c40871400020020030030c41800c41c70000021000c30840031040030030841000040001020030000c00c00820030071c50000c30c210b1090030001020000030000000c30840030000c30850000c30000c30841021861431000000040800001030821471800c01000030c20021821c21c00c00000c30c210914c1c70000800800c00c31060031091c61400000c20000800c31c00030000c2104100002003003003,0xc21040000c30030000000c20051831041040821051800c00c300318c2020000030000c21020800000800c30c00c30c20850820030000000c00c41000001040850030000001441430871070820030030030030800c30000c21020850000c00000840840820030000021000020c30040851440000c41420000840000030800030c30c01040c20851000020000030840000051050000030840030000840800000800020800030800820000c30030000c21000021001041850031800c00c21c6,0x31450030041061861400000030840000c20060c40851451450001021462c00c42020000000030c60030030000000081040000050000000800000800800020800c00c20800800000c21030c208a1c00030c30820000c21030030c30000c30800041451020030000000841041060860072c70890000000c00c20000030000840800c00c30820800c00c30840000030800c41821400040800030840c61450861420030c00c00000c21041000c00c50051400c51c0207100002100004106000003,0x1030000000020000050030c20000000c30800c21c00c30030000c01841000c30000030840840000021061400051c51420800000c00030c00c30841040030030c00c41000c31050030000c00c30020041400030c00c30030c40030030c014a0072071c51860822000c30c00000050030c00000030000000c20030c20030c20000030840c20000030800c00c00c30840001000000041421040000030040041400800c00000c210000308000408614500218c1461400c00031c41000000c2105,0xc21040000800c30030001000000840000c30842461040000030840800c00c00841061450030c00040841462850000000051481c81860000000800c00c00030841020030c30030000000031041040000000840021440800c01c40031421840000000030c41041061451020030030840820030000041040820000c30c00061051000021000c01000021460000c30000030021040000c214524c14520028a0030c00000c00000030c30c51022051020030040031030031472471400000000000c6,0xc00030c00000020000c20041401c61440000031000c00021001801c60000000c00841051001452071420000c01051090c00c224e3061040030000800000c01000000c30851850030000c30c40030020030800000030c20030c00c21020030030840c00c00030841050000c01040841c61800020030c21800c00040860851c40c40800051870030c00000030801450c30800c00030000c30841040000030c00030800c01021851842840800c00021000000c30c50800c00030c50820000c0,0x14710400310a0000c51c70000c00840030000040c21441830c61450000c31052000000c40000c30000c00000030800c21401800c00c31061860000c30c30800c00030800030800060821450000c30800c00c01040030041451400c30041041c00c00c200630b1800c00c32122400030c21060000c21040030000030000c51451451802051ca2072c00030c00c30001001040800c20030c00c01040030c00c51000c40800000000c61840062ca2800c00840030030030030800030030840c4104,
  0x30c20020800c31c00c00030840020000c41020030040831800842042081020000c00c51071470891c70000000020021c00c30030000c00030c41040000030021000c30001040841440000000020000c30820030c30021c00000c20030c01420031461040001420030c40c00000c01493cf0000000c41400c00800020800c00c20800030840030840800030001040051440800c30030000c20030041851000030030840000800030c00031441001051400c00020020020001001c5106003002,0xc61460030c22860800030000c21400881401850030021001472040000040000000021450000000800020800c30030c20020800c00c40030c20030c00c30820030000800c00040840850000000030c00042841061040c50800030840000c21020000c21000030840820030030c21000031040820000c20030000c30c21000030c30840000c30c30800c30c30000c30000030841000020850030041421c72021460030030c00c30c40030001051850800c00c00c00030841020030c2000080003,0x850000001050c51440000c00030c00800c22440030030c30c30841820030030c00840030030030030800030030c00841050000050020031861871001460c00000020000041000000020030030050820000040030c01040c00030c31041030001000c31000801451040800030000c40001051400020000020000c41421c014a0030020044890030c00030030862090020860030c00c40c30c30841821084862c000420f2c00031000000030840030000030c21040850030c00c00041000c0003,0xc00041040021050000850000c30861861450030c30000030c20030c00c41021400041471000030030041000c30031051400c00c40851c00c00c90000000040000000840800c30000c20071421841082481c00c00c30840000c00030800030800020851450030c00c31050851000030030030c41041000c30061020000020020000800c40801041070000840000c20041841c70000800800c21470000c21c00c61c00040000c21020000001001060030021431080031c70031872120000c2003,0x200008200300000008410408d2c70030c00000c21000030851440030c61472000000c31000c00c41000c00c20000c30c30800021030ca1400000030840000c21451041881851820030000030841000c30c00030c30800c40031021400c30c00c01440000000c30c21040870060851420000021000030800030820030c00c30c00c41021030820860030030c00021041020030c30000030c31451000c50850000001000c00c00020020800c40821851000030000c21040030000c30840000c0,0xc40871c00040001461c52061041800c00c30030c30800c30c20000000c21040000c00c00030000c00021000c00840021400861860030c00c40031481451041021460000030840000030c40000020030820000c00c30c00c00040030c00c00021000c20c40851471041801000020030cc1c70030c00000c30c30c21041050000030030c50030c00c00021000030c20000c40840021421402091030030030030c30030c00000030840000c20c2145104104003000084000002104144100,0x1040030030840031451400c21030001450050800c00030c00c60041c71041400c00000030c21021450000c00c01041000c00000c40041840c00c52071c00040000c30861c21c21cc0000000c20000c20850030000c21000031440841440000840000c21020030c00c30c20000c00c00030841400c00c30000c30840000020031421000c00000c30841000000c30840021000c00030841831051451820030000031841041000c00000030800c21400000021030031451430c2103140003080142,0x1030030c00c30000c00c30840030c30030850871040820000c30000030841041000c00c00030c20030030850851040800c30030c00000030001041421040800c30030030030c00c21841000030840c61400c00030000c20061400030801860000021072041000c00030841031c61451040030c00c00021000000000c21000000000801450000000801400020030800c81c60030000c00c71400030071820020820890000c000000308410400000000310218534e1400030c2105144000004003,
  0x30840800c00c30820800021000000021000021051000c30030c01040820800c30030c20000c30c21050030030030c21020892000000c00020030851800020030000c21000c00030840850000c20030000c21020000c21000030000c00821851051440821460030c00c30c20030c30800c30c00c00030000030840841041000030840c00c00000c00000c51040c21020030c00c40850030040c20000c00000841000030800c01020001001461851030040861441020030000c3000004104104,0xc30041000c74cf0030030c300b2491000000c30c00030840c00030030000c210428710200310310314b2400c20030c00030030841462800030000001400000030031890000c00061430001440031490000001000001000800c00c30c31ca3d65800020001800c00800060800c00c00c20800031000030030800c30c21440800020000800000030800020800c00c20030020820030c00c30800c00c20820000800820030030822400001000c00840000800c00040030040800c00040c20800c0,0x1401c70800000021040c50850031020030c61441460081c00000c00800c20020800820000000c01021040000000800c00c00c00c30001030870030030030051440030c30000c41001031880000000c00c00000c50000030020030000c00c00040030030c20030001020001460031801c00034000000c00c21042c01902c00c00871000c00841440000030041400031c00040021481800071c60070030c71000c00030840030020050030c01050021800000c32450000031031001460030c4300,0xc20030000030030800021051420000c20030c00c40821800030c20030000821420030000c20850871400c00c00021000040c00040000c00c31461001451440000c60c21040001000050052c20050000030c30840030001041400c30031050000020882ce2070031870032001c92070030030c30800c30000c31041020800c30000000821c21041040030c00c00000000840841020051400c00000030841041051440030030050081400c51420030c00031041000030c4103085104142003006,0xc30800c30000c01441021800030c30800000800000c30031040800c30860c01021400c30c00000c21040c00c31050800c30c00c30c00c00800c00020030c31021481c50800c30c00c00000c30841041400c00040851880871400000000001000c30800c30861841030060850030000c20031c20030c31851400c00c30800030000c30c21040c41000c30000c30c20000000c00c00c20031071460000c31041860000c21c71800030030041800871400000c30841051860030800c0003080000,0xc00c00c30800c00040000841440021451400020050031070840000041820030000030030031441041041460851000c30000c00801051440040071450030c00061000030840030c41c51400030021000c30000c01040000000c21041000c00030840000c20030021021400c01440031061800020c00022020c00022022c62860030c21800c00841c00881c22070030030800c20000c20030000c21020800c30030030c30841000030c20030c00040800022021450820870030030030c3080,0x30800c00030840000c20030030840821451400c30000030c21040030000c30840820000c30800c30c00c00c00041000c61440820800030840030000800c00c40851000c00020030030c31021400030c30800c00c30000051040001050030000030800030041000c61450840030000030c30c20031890801462461450030c30000840061040000030c00051000c00c20062050000030861450800c00000030800c00c30c40850820860850800c01050021420061400c70820800c30030c3084,0x30840820030c00040c41000031040850861461400000030841000c00c00c00030c21041020030c00c30000c00c30841021000c00c30800c30000c00040841040800030c21000c00031020031421440030001420051400040030000c21000020030c00c408a1871450860030000c30840800030c00030c00c01841051041000c30c30000030000020020851451001461030000c30c000418418000310014a1421400c30c01040001401450041041821861800020000c20030c00000c2104180,
  0x800c32050c00000c31000c30051072400c00c00c21000041001000c00000000000c50021800000051932000c50030800080050000030030000c30021450030040000c01485552510000000020000050000030030060800c00c00c30820000000c31000030030800030841421490030c30c00000840000c30840840800030000000c21041040800c00000030800c30000c20861440030c00000c21040000021000c00c30800c00030c21000c30030040840851400c00c00c30c30840000c2003,0x1020030021001440040051400021800041861800001400031421422000020030c20030840041450000c30030c610700720a0030030c31c00000840032000030840030041021c000210000010214a3052091c00021001020030c51480000800c00030000000c00001021060000c00020020030030c40001482850000001000000800840851000040030c00030c20851000c00000c30c20030000c21030c40c30840800000c20051001071891401460031001c01400000800c20861902c6000003,0x30000c00030c21041400030800c00040000c01840851020000c30840030c00c00c01020001490851041000c300308428f0000030840000c20000020030040051450000c21481481800030041800821c728d1421400000800c30030021000840000c91451c00000c00001041040031021801401400c00000c00c40000c30c310418728a1000c40030030030000c00841040841000030841880030030000050000030c61040800030800030820030c00030841020000800020800c30030030c2,0x30c20000840030001000c30000030c21040c40840800020030c00c00c20000c20030c30c30850030020000c20000000841040851400c30030c30800c00000c20030c00c00c30840030000c32040002051451840030c30030c40850000020030021020030050050061c61000000c00841000061851451400c01051c00030c20030030030000841041040c00c01060820030c30030c70820000030840030030000c00030841041000041020000021040000c01041450031861850031000c3102,0x1c81800c000210418a0092081000000800030860030030c00c30c00c30030030c00030841040000800c00c30800000840000c00031441021051450000c20000020030020030c31400030800c30c00021000030030821400c61440861c50000800c00c20030030820030c00c30820000c00c00031021050000021000000000000c21040030c31871440000c30030031840000c41061c41871400000800850000c20000c30840821400c00c20000030c20030c01421401050000c20850c6146000,0xc00000841000030800c31453060000c00030041441400c30872061851050030030c30030c30c00c30030c00c41041400c30c21420030030030031441051451000030030c21041001400000000c01050851861c51000c00c00c30000031041021000030800c70820040040031421800c30000c31040840050800c00c00c51800031050860030030000c21041000020000030800030800c00021040850000c20030c00c01440820000c20030030840851c00030c20000c2100003003080003082,0x1001851441800c00840861c20030031021801821c81801881400030861800c00c00c30840800000c30840030000000c21041020030c30030000c40000c30000021000c40800c30030021021051881400030c00c01021070000881481020030030030c30800c00c00c000308410400300008400614c1800030040050083460000c00c00c00c01400040052051050030c30881860030c00000030c21051000000000030820021800020020821c40061860030001030051881860030030030c3080,0x1040030030c20030030000000001001451040c41040030000030000c00030840840000030840000c30041050801081c61450030000840800031400c51481421040030c40800031000000000c30c31041041860000030840c20000000c00821400c30030c00c00c50840000030030800c21801021800021000c00c30000c30800c300214514620f1800c00c20030000c20030c61400000c21061482080000c00000030841021040001421400000c00c30c21000c30800000c2104003000084000,
  0x21400050850030030860800040001041c70c00c00c30000c20030c00000021041021441050000030c00021041000c01850871871400c00c20030850000c00c31420020000000c00800800c21800030030840000c00c30c20840030000c21021000c00030800030800c00030000030c21451040821451020030030030000c21021000030030c21000c00030c00041000000c00030840850c01451400031051420000000c30030041001860841000871850000030840000c3000104100104,0x30040880851450030000021440001000870022082880000000c30000851441040000000c50000c00c00030840000c20030000c21021450000c20030040870000c20030030c50822491400030c00030800820861450030000c30800c30030031040800c30031040031051421871400c50030040031481000000c410a2c60000030c00030c21030841000c00000c20000021040000021042040000c00c60800c62082060030c00040000c200300408a10014308518c1c600010b1450030000c2,0x821400860000840c21051402c60800030c30821441480000c30030840860061480800030c00c41800c51090861800821800000000c21040840021060030031870000031000c30842c92061800030800c00c00c30030030031440030c31461420000030840030000c30840000c21440800c00030c00c00000840030030000c41040800c00030840030000c41000031000c51451471051000030800030c30800c30030c30c20030c30000030000c21040000800030c20801c61840031450000c2,0xc41c61000030030c01040001061470000c30001051071421461441000020030c00030000030800c00030000001041441040800020000030840030000c40c30000030800c00030000841041040891841020000c20000030c41000031000030c20001051861000c00030c00840030030030040840851001481800c61c91400c00030840000c20030c30c30c30030c00c00030000c21040840800001041441000c30c41030800c31501021400c00000c20050030000c21000c00000c2000000080,0x1872060071861400021030030001400030020030c00c20800030c20000c30001040850821461040000800850c30000840c00c00000c30000c30000000c30841041000c00c01060021821440840030000c00c21000030c30840000c31441000000071040c20030000030c21040030030030000030c31441071c81850000c21000c00c30030c30c21020030c00031040c30840000000c30c21000000021441030000030030c41042441040000c2000104003002000100105246000000084105140,0x8510418a0000c31000030c50800000030840000c30851440c60030000030800c00000c30841021441052480030000020030c01020030861401000030801020800c30800c00030000021000c30000c21060030000c21000c00041020030000c41000031001850061801880000000841000000c30030c00021020000020020850000031050850001860030000c41052070000c91800c30000c21440030801890000020050030000041040000041000851480800c600448b2090000c410308420d,0xc20030000c30030c21041000021040000000c30000030841000c31400030c00c00c30841021860030030840000c00040840821000000000030021440000c00020000c30800c20851440850030c01030840030c00030c30051040000c30801471840c00000021000000c20030030c00c00c00c01800c00c408014000400428a1800051471041400020000c41060050001000030030801050030030840002c61440c00020000c20800030820022c70030c00c0003080003100003003003084145,0x1051401460000c20000021400c00000841021071861800c30030800c00030030841040030030000c30841000c00c30c00c41000021040030851450000021020000030851841040000c41420000800000c00c41000000c30800c00840800840050851400c30831471450000c32461c00c00c30000c30861081c71800030c30031040000c30030041041000c00031041471460000030c00c410410408000008408000014410400010508a0000840030c42491c91850000000c0004004084084104,
  0x821440030c00030c21000c00c30800c30000c30030000800800801060060030c82451040800c00030800821451020030000041471400051840821800c00c30840000000030030c21441000c20020000c21051450c00030800800c51401861821440001401401861461851c00030800030030840030030c20030030840000c00c21020840851400000c20000c20850030030c00c21000000001041071021000c00c21000021421030800000030000840021451021040030030c41c50000c00c3,0x51020050071850030c30000001041c41851000c00030841000030800041450840000000021040030c41400000c21031870c61492050000000c31000800000840c60030000021021000030030000c00030030c30840000c30000030c21021000c30800000c00c00841450c30031031051040000c30840891041040841040000c30c20000c21000c30030000800c00030c31021441400c00000841000c30000840000030c21041000000c20000c20850030000021020000840030c0142003105,0xc21401052440001870071891450030c51400c30030000800c30c00c00c00030c20001051841000000c21840000041050850000c20021850000881802070000c00000040800040800030820000000020800800c00c20020030000c30871401020800c00c21820000840030c21401020c52ca24d1800030030800030801051400c30031440030030030840000050000800030c00c00841071c70031062401c00041c00c30031c734b1c00000c00c30030c21080000030c30c00030c30c3080,0x30841040030000c30840061450030031000030000c20030851400020020020020031822050000c00040c21040041462000030c40840000c40000800c20030c21842070072480000021001461470030c30030031441800030800c30030030c31000c31020c340a0000030871450000000c21030001440c40c01c41041400c71890092020000000031431000c00000000c20000c20800c00c30821800030000c21020841850030030c21000000030c40051400800030840030c00c00c0002,0xc30c21000c30000020021c40001451400030051041070031470030030000c41081000021480000c30000c30c00c00030c21000c30030030c00c81451041000072051000c00000c21000c30030c00030c30c40000800800000c30000c00041441041021800040000030020030851400c20000030840000c20030001040800030c40801c61850030c00851820000c20030c30000c01041020000c00c40840030040801450030c20030030031031c01861800000030841041000c4003003003,0xc00040030c51800020000000000051421040000801850000800c01021872471800030c20000c20000c31030000c21030030c20000c50030c00c00000c21041000000c21000030800001841021451c81450851860030020030c30c00c30c00c00000840000c20000000c00030c21030841040800c30030c00040030861440030000c00030841000020001020800c00c42061461421850030c30031061440030030c00030031041020030c00c41040000841400c9185145000000000084100003,0xc21000c30000c30c20030030c00c00c00030c20030c00c00c30c30021021021441440800030840000c00c01000c20030c000308200000010f2071c51001860000c21020000030800030800c00041021450030041040c90030c00030800c30041421400c40c900300410a2840000c30c30c20000000c41041030041851440880851440030000c21400c30000030841020030000840000000c00030840800c21420030c00030c00c00021000c30030c00040851c4003085086105104103140,0xc00030840000c30800c30030c30c40851400c00030840000c20030000c01050850030021000821421c71c42041000c00000030c00c20850000030840800000850000c42002870800000800030c20860030042480030000051040001001452451400801421891001020820030c000010410400000300c1421000c00030060c30000cc3060800c30000c21001040000c21000001040851081840800c60872051020000c20030000030800040851000c00c00c00041030821441000860851881ca,
  0x800030c21000000c00c00000c40c21040c20021430000c00000c30c50000861850030001040801072460030c00c00c21020000800c00c30820000c31000030800c30000c41041420030030000c21000c00c30000c30840c30c00c00800030030c00c00020030c00c40851041030800000c30800030000c21040030000c30840061451440c50000c30030030000c50000c01861440030000c50000c01862050820000c30c20030c30030021041422492450820030c00030030c5000003003080,0x40030030030000c60030000c61451c20030000c20001041c73040000000c21400030c21c50030030000c410418610a2c90000040800001440800c00c00020030c00c20001040c41871400c40c00c41472c70000031041420000000800030001041471c41080800c300420d60f0030030c20000c30840c22400000030020851000000c00850800c30030c50820030c00c31051020800c30c20800c00c00c20000000c30c21040000c00c00c00850840c51051021400c31840c41933c00c00c3,0x30030030021c41400000030c00000c30031020000041041450000c21030031861800020020000c00021400840c60030021040030000c01050c318024c0000091c00031400c00800c01022050001000c00000031040c00c00030051040030061051401041460000c00c30c50c73942800c30030040c20000c00c00c20030040001040800c31070000021000000c30c21000c31020030040000c20001000c00c51450030031020000001c60800030840030001030800c0004104004080000140,0x30891851440000000c40801051c50030000020030000020000821400c00c01000030c00c50c80001800052493850820001421471000030030c300300008414a2492000000c00041041400c81800000031040c30800851400c91400030000021020051830841c00c00000030800800c00000841400c50820000c508220200310618914d2000c00800000030850000021030030030041061041441400c00c20030c00040030800c01020001400000001041040030031041060061c7105080004,0x30040802451841000840c52070000030800030030c20000000020000c20030801001c21800041480001440000030000c31050c414b2c70000c00000c30001001421c90030020861c60030000000c40c00040ca1c42801081400000041040001841470030000000c30841040030c32420000020060000030800c00000840800801020030000c00c21040041041c00030800c30000001040c21000000031881420030000021440c31020030030c40c60800000030c20000c2100084000002100,0x30000800000020030c70000c20000c00030842494492000040c30000030000c20030c21451020000c00000c01041041020030000031000030c20000030c30841000030c20000841450000071061861440001000c01000030c20030000041000000c40031491000c00c21000c00030800031000c51450030000c31041461000040840840000841051460031061841000c30c00c00c00c31041061000030c00850071450800000c20001000000000c21000c50030c00820030001050800c00c0,0x30800c51400000840000c30800000c50c62451401c63080030000030c30031030841040030030000c000518a1800030030000030c31421020030c01021ca2070030000030c41040c01461841470030030021082000c70051030000850030030041ca2800c01000031030030020030c00030030840040020c520a1800c00000c51041000c00c21000c30001081040c70000000040801000030c210314c4cc0030030c00000841841040c0000103003080004000005144140107292003,0xc00020030031000c00c20000040000030c30021440000030c00800c30c00030c00040050840031420000c21000000000c21040000030840030041451440030030030030030031041000c00c31040031851400c30000c20041851400021000030c21441800030c20030c60032881c70000030040801400021030000c30030c41031042840030000c21000c30800030c00c30031001400c014400300310514f1800c30000801451000000c21050000030841070000800c00c30c4080140142142,
  0x1400c30030000c30840030800c02041400871850800030c00c30001040c41041000030c30c20000c00030000c21851040000030840000c01441440031051850030c42422891c00020000c30c30820000c00c30840030030000021461040030c30c30c00000021441040c00030030000030c30c41000c30c61441000c00000840030800c00c31851440030020030ca1460861401061460030c00c30c00030c21021000030840051840031820000c31040852800c00c00c00031040000c3104140,0x30c308814000300620b0000840000800000030c41871800c00c00030c30800c30c22052c30c70030020000030840000c20850030c00030800020000c30c30821450800030800000840000800c30040851454800c00ce54b0000030800800001430000000030c00021840000c30820000000030000c21800000030000c20000000c00c41051800c40c00c00c50030c00021000030842871c50000000c00850000030020001040040071861470000c214924f2400c00c00030c00000c3084104,0x30c20030031440800c31892080000c22000000000c20021000c60000c20021000c71840000850000c21000c00000000c01451072890000c20000c30840030030000c30030c40840000030840c40030c30000021041000030030c41041061000c30030c31030800030c30800c30030c00c31440800c00840050000031040041071400021000020861000000001000c30800030840851800c30060000020cc2080020880000840000800c00030c00c00c00c01041072060030030000000c2104,0x1020c21400000c71420030021040001440040850030002050030002000c81821850000c01020000801400020000000c00800c00030c00820000801471820001870040852881800c00021840040c22ca1c00c30000000c20030c30030c01021000c30c00c31020030c40021040851451860000030030000021030841000c41400c00c00030c30841000c40000031400000c31020020041441c00c00c20021000030800030c00c30840030c20030050000c30c630b0002ca2462871800c41800c0,0xc00c00841441000c008400508a0031cb2400c00800c00040c41000020860800030c30081482070001030000c20000030c30000841040030c408500000414010408614500300010400318a18c0030000001400000c30020851040c00c00841030840030030c30840030c00c00021451450030c30030021000c40041020030c00000c410400310224018a2000c00800031040020850800030071082050030c000000508410400010420634f1800c00c00021000040000c2104083085080003084,0x10720a0030030030000c41000030c31041400c00020000c40000c00000c30020030c30000c30c00000041000041441051451000c50860000030030000c41c40801400030c00030841040001c40000840000c20000c30c21000c00c00031021001851430801001070030000000c00c30050030000030800001030000801861040c00001000021440c21800040000c01030021441040030031000040000c30000051c02061400041040c00c00c00821400c3100003100004146003003084000,0xc30800030840000840030c30030c30800c00c00c00040c00041040800c00040000031451851440030c30000021000020031c50800c00040030000040031450030c30c00000040870030851400c30030000c00841441000020040030c50030032c72861451800022050000c30c20c32861850030c30030c30051061400c00c00c31040000021000c20000000c00000c41041400c31400c61c41881840000000030800c20030860000c000008314d3091462000020000c00001430800040c2185,0x1000041801070800c00000c30c21040030031c60030000030c30c20000020000c20020000840000020001021440000840821800000c20000000c21040850030000c210010318500a1800000800c00030840000c20030031030030c01041000c00842401030c00c400000000308010b3481000000c30840800c00041040800062c70000000c21000021041800000c41001850000c41871800031050c22c81840000000c21461800033c50000c00000c41041050c01860050050030c318d2c00c0,
  0x2071820030c00000000c30000021401471421000c30c40031850001041851800c00000030c00000040800c00c30030000c30841040030020030031000030c30c20030030c01830c00000021041861040000030041040800c00c21031450000840c30021061071850030c30021030030030c40c81840800c30c30c30c20000c30000c21421440030020850000041461c61862080030c00000c30030c21020000c00c30c30c01441000000c30840030c41c50052461400c30c21021800c0000105,0xc00c51051400030800021430c00c30030000841000030840000840020001060852061400c00c00030000c21000030840030860000800033050000cb1400c830a1422000c00c20001000c00021061c72070030030800800c30000060000030800c21400000c00030800c00000c30c21040000c30c20000041030800c00c00871000030841851451400c30800030840000c30c20c30c21482000000030c30841000c50030030c00c30030c30c41040030001030030c00c01041461000c0003186,0x1001020030822060000c30801861800c00c30c41860800c00c40000020050030c00000030c31000c30000841420000041441851040001000020050000c20000c00000c21000000040030030000000c00c41021000c00000800821441451440021030c20000c00c00801450021400000021400021872060061472000c00030000000c30840000030840800c01000c52061440031400000c30030850030851430051400841860030c00001071460030030c00030c30030c30840030c30000c2103,0xc30000030000021051440041450800c00041042020820030030c21000030000000c20030000840000000021041060000031041c71020000040800040000021850800040000001061400000c01460031071822860841441020000000c30c30040c00c40800c51800001000c30000c00c314000308000210718b1800000030800c00c00051031440800030800c30041022460841860800000c41030000000c21000c00041801071451050030030c30000030c21451481440000000800c00c30c2,0x30800c30030031c00000030850000020000031000800821860030000c20030030c00020000c30841400c30000030c21001051c00000c40020020800c20030000840030021020001040030031021452000c00c00031451073000c310c2071c00030000051021040030800030800c00051041c60000800c00000c40850001021450030040800020000c008220400514000014520750d1c00c00c20030000c22452881c00020030000040c21020030030020030000030030c5102104080,0x1c00c30000c30030030840030c41060000021000c21461c70041800c60030c00000c30840001440030c524b0000000c00030840030c30800c00001000030031041061000c308500500000300408214720000224a0030041070000c230d0000021000c30000041041040001000800800c30000020800000c30020861801050031490000000c80040c60092800000c30800c000200010008614508a2c70000c00c00841000c30c00c00c30000c20031040030041402861840030c30c4003148105,0x1450030c20000c01440800c00c21000c30c01440040030061062000c00030840001000030800c20030000000021041000800030c40031822070000050821451400c00000c21050800c00000c21050800020050030030021041040033470000040030c31000c00061c00000c20030001040800c22460030030c20030800031460030054c92400031041000c30c20030860000000c31000c31491800030c00c400008414018a0000030800000c20001042000051051c00c50000c9419349004004,0x318508b1c00c00030840000840840852060071800c30c00001041000000851430c31000c00030840000c40051400030c410c2861800040020020030000000c30c00800000c30000021041020031420030c30000c00841001851000c30c30000000060000000c00c21000021030c00030861001000c41860000040001040840030c30030c300000200510000408e2000041072000030860031850030c31cb1001400030030c21000030c00c30000000800c00030c21000c00c01041000c2005,
  0xc20851000000000c21041020030c31020050800c00c00041041001050860000001000040841040030000000041001051000020000030800030841400051050030000c20021450000c21460000030800c000000008014510228a1c51000030c30840030c00000c00c30c40800031051440000c20020031450042061840000000c00c20000840000021400020000000041041000c40800000c00c71461400c00000c30c00030c00040050840031450030040800000c30041000000800c5104003,0x21001c51050030030000c21000051061000030842061440000800000c30840820000c30820030000021051000041450031ca1c42861420000c00030800c30030c00c00822041040c30851400030000000c71040030030021031050030c51c71400030000c30000c00030c21021021041040030c30000c40030000c21000030842051841400c30000030030840000800c30c00c31000c00021000040821462051451870030051c60030c31821860800000c30800030c21050030000c30800c3,0xc00021000020020850000800821400020020852851c51861451000c00030800c30c00c30000c00c00c00030851041451021440030000c00c30030c00c00c00c01441041040c30030051440030030030030030000c21441041000c30001030800021031451440000030c30800c30861461851000c00000c00000840031040c00c41041050000021001840061440030c71851000030000840000800c00051020850000800820020821800c00030840000c30830852871401890000030030030c0,0xc30000c00030841041000030873070030c00030c00030862861421800c30c00c30000000c41000030030c40030000c30840030000c00c00030c30800030c20030c00c30031c41020030021000c00c00841850031861851041040000000030c30000c41400020000c20851851021040000000c21000c00030c30840030000c20000800c00041021451c50030000c00841021001800040060070072871421000c30000c30841051400c30c00c000008008214a1400030000c00840000c4109100,0x31400c31c52061400880c72060030c00030000841041030800800c30030c30030c30030040c31890000c21030030c30c00000860000030c21000030c20030c00c31021021451ca2481861020030c00c00030000000040c21041040030c21400c00031030800c00030030c21000c00841851031050000c30c41460c41c60800040c00030800800000c41001440800030c30c20000030c00c01040041451441000030c00030850031c61000000c31021030830c31830030c3184082285146200,0x30c30c00021041041021030840851000c30c30000c00030001000000c00030c30840030851441041021000030c20000000c30030040c21440001000000040030c00c40800020050000800030c30030030c20030c20030000c30c20030c00c01840000c30861450031041851460000c30c00c00c41000041851040040c51420030c00c71061800c00030c00c00c30c00c30031041041040840030c20030c00000030c21041000030c00000c01041041040030c00c40c41000c0003084084,0xc30800c20001000001400001420030850800030820030030840000030800000030840c21000c30031451000c40801030c31051840800000c50c20040040820000021040000030c21000000c31421041061440800c00000000c41021041021000030c00c30800c00c00c41451c40822400030000c30c21000c00030840800030c00c30c310410214228f0030030800000c00030840000c30c21050030c30030000030000c03451041020000030c41040040850860800c30c00000c30800c00c3,0xc51000030c51451451021021c00c00000c30840000040c20030000c00030000c00c31041041041020800c00000021000030800020020851451040840840820030000c30850800030000030841041400c30c40821c61800c30c00c30840000800000050030c30030020000040840000c30820000c21000040030031020030c30000c30821800001020030c00000c30030800030030021040000800c30c00c31021860c200000008400210a1040821850000c50821c51021490000030800c30c0,
  0x30020000c00030850030020030030c21050030030c00000c30841020000c20030852c00000000800030000800800040c00040030040840030c00c20030000c30840030820030800c00021020030030c20850030000020021421000c00030840840800c30c00c30000000c21041021022cb0000020000c21050000c30c00c00021020000c30c20800030840000c00c40031451021851400020030000c21400c31800001000030800c20030c20030000c21000c00000030840000c3080000,0x1041020800c30c00c21040000000041041000c40851c82461c91400040030800000030000c21400030030c00c00c00000030000871041000000800c31451000c51451420030c00030800031051451400c30000c30800c51450851040000c31441000c00001021040000c30c71051070000052441800c30030c00c30800c00c00c30031450800022821450030032850c30040000800c30060000000070800c30c00040030c00c30820000000000c60000800060c0002180000003000084003003,0x30c30c20030c00c40860000000c00001030840841020000030c30c00821831000c00020020851421400c61450000c21030000040841001800000030830862460000000c21040800020031450800040030800020020000c00000020c20851040c21000820030c30c41060000c00c21000820000c41000c91c70001083862890000030c21000c00031450000c20000020021420000800c00c30000c32c61400820052c50030030851820031400c72881800020020030030800c30c0000003084,0x30000c21071051401451040030c30c00000000c21000c01041481020800030030021041040031421880820000c30c30000030000c21040000c00030840821051000c30000c20030000c21020000c21000000c20030001040851020850030030031040840800c00020002061421000c00000c20020850001020061450800000c20801c60020061850030040871800c300210718000008408310408500314000424600300408a2061c00c00c20000c30c00030030c41050000030c3003002,0xc40800c21c21040c00030c41450030c00c30c52020030000c00c01441000020030c20800050030c31041060000042481472400030c00c21041050000c30870000000000c20000c20030000021001051801c21450030020800030c51470cf2881420030c00c20000c30c20030c30030c30c30030000c30030c00030030041000c01c51041000000c30030c01040c00c00c00c01041041400000c40800031851400c61461000000000c00000800821441041081451040800030c21000c00000c2,0x21000c00000c31440852050851040800021000c00000c21000040800020000c00000030801400c00041440041060080000001061000030030000c20030c40800c310218b1800c00800c00c21001021400030850000c00030030c01041871c000738a1840000041040000021040000c20000c20030031000020031450800041000030841022000000c40800051000051022cc1000000030800030800000800030800030821451801462021450030000c30800c81851432470030000000800c3,0x841400c31450060030000800021020040c00000000000c21441400c41453081c72050820030030021020030000000030000c20000c20030030021440851440030000051030841861040000c21841041040030040850040820030001000020000c30840021800c00c00841000c00000c30840820062061421020800c30c00030000c20030c00030000c30841040000c30820030c01040820030c00840040820030030031020030c00000001051440c41040800000030c00c00000c30000c00c0,0xc30851450000c20030c30c30c20800030820000c30000000000841841001460030c31462000c30000020061440c52c91861c71800001020000800021800021000c21020800020030000c70030c00c00000000c30c00000c00c00030c30851040030030021041851440030c00c01831040030841850030030c00041441c71441041040030c00c30840850800000840000000c30050c31020000c30c30801050031c00020030c00c30000c20000c30c20030c30c40851400c00c30800c3000003,
  0x1800020000820030c000308008208a1c00c00030840030c00c00000c20000c30840c00030c41060030c30c41800c30801482c60000800800c00800822491421850020000c20030c30850000c21040800c42000040000c21030822000c30000841031020031091c72821400c00c31000c00030c30030000000840000800c00c30041401450031031402870000061021c60031851030841051800c30000800030c20030030c01041021460030c30030c01040000000030c00000c4005146084100,0xc30000030841c40800001000031451000020030040030c30c40051862490030c02490000c30000c00c30840000000040c21441000c00c41081c70030030000c00000c20000841400000840000841861400030800c20030000c21020000000c00c00c22040050031401872050000021040800020030c00030c208000308008208b2070030c00c41072000c30c424c1c00030000040840800c30c00030c31040850000c31040c30c20000031000000841031020041840000030030c00000c4104,0x800020001440850000840c20c40800c00c21c71863870000800c32061800030c00c30c20c30c51000030030000021000821450061430c51400c00c30801871800c00c00c40840000c30840c01000c31450000c21401450c51c81820821c71000c00030001041040030000000840842841020030000c30840030c00c01040800c01020870800020030000c00c01400000040030c20030030c20861400030c20030031041000c30800c00040000030030000030021040451441000c30851400c0,0x40000000c20030851400040000001000c31051421421040000c00c20030800c00030840030000c21020030000c30840860030030800c20030030001021040030030000c01831441040800c00c30051021860000030030800c21400c00c20030c20020871860000c00840c20030000021030841040800c30000001840041851050800c30031450800040030000c30800030851401070062000c800320a2400000030c00c51450c00031800c314014c1c00c008a1c60000020030030c0003,0x71001451450030c00c72460000c20000c62060000c30800c30000030c21040001001452871861441040000c20000c21000030c00000c00c30030c20030041461441000c20001000c51871400c01040c01051460030000040841081c41040841000030c30041021000c01021451450000040800c30000c21020800c30000000c30841040030c00030800030c30850050850031021841000030051461040820030000030000c00040840041461451800c00001041041450840840800c0102000,0x30c00c00030821c41000030891871c50030030c00030c20030030000030841040030c00c00030c20851000030800801450030c61851851000c00c01071050000000c20000000c30800030071040000051041850000800860851000030051020040c30851450030030c00051042452090030c00000030c21030841000031001452c71851040000c30800c30030000c30840000000c21001850800000c40031861450000c30891820800000c30841000030c20030c00c30c00000840c4144000,0x31041021040c00c51000c00c00030050000020000860000020030051451cb1000c00840042061800c00c20800c00c20020030801052112491821400030030000c00000030c30841041040c21021030c00030000c00030c30841041000030840030030c00c30000030840000800000000841040030c00030c41450851451040000030841030030030030800000c30840030c00c30031001451040851400030c00c00c00c00c00001041001851041040030000001071040030c30000c3085003,0x840861000030881871461851440030000c30840030030030840020000c40030c00c31030821420030c00800c30031820850030000030c40030030c00000c00c00030c21021021040800c30c30c00030801081820030c00030840001000000c30030c41041460030031061421440000c30841030030c50840c20030000030841001441000031021400030000c41040031400c70030030820030000c01021000c00030840800030820001000000040031450800c20c2005189387087000003003,
  0x30000031021050801420000030000800030030c00030c00c00030ca1020030000c30c21000000030840000c20000800821451402061460030000c30840000c21000c41820000030800030841860000c00021040800c01020031880000030c30042800032c92880000c30800c00c00c00021000020020851440ca0000c20030850800000c31454460030c00030840030000840000800821450030000840000800c01021452491451000030840000c30c20000800c30c21c60850030c0003003,0xc00c30841040000020000c30c20800020030c30030000020030000c21020851040000c21000000030800821400c30c30800821851020030000031000031441040000030020030840850030020030840800c00c30881880860000c00c00021041040c00020030c00030800030820800030c01042c70850000840c60030c00021000821c40030040030000c30c00031051000c00c30800030c30c00000c30831800c31070001073071431021880802511c40000c2003000002100002104142086,0x20000c21000c30030c00801021050800030800c00c21020000c30021000000030c40030821400c00030c50000c50030c00030841030030c20030021401462400c30030800c42072000000021000c20800031001420c81883081000000c00030840841000c30c00041041000c30000800800000c30041050003082000020020000c40021000031801470000c00c20051441400000c40031030000c40040823c82851031881800c00000850030c00c30840800c00c30800000c3084102003000,0x1001471c60030c00c00c80080800c00c00000c21000c01020001040c31451440000c00021851040c00c30030030041000c00c30c42841420030c00030c41000c00030000c40c21040c30041051401040011051400c714c1440c00020030030c00000000c30c21041041400000c20030c30851000c008000008410308b3000020030030c00c00c00c310510414000000300210400010514510c3091440851450000000000c21040c30800030000c00030030c00c00c00c51c6102144103082140,0xc00c21041000030840000c20000c20030000030020850850030030021041000c00030840000030c210000308214508808d2070000c30040800c01000c30c00800c21000c21820030c30020030041000c21800c30000022450820030030c20030c21400000c00030030021441420861400070800030c00001041040000041020000041021800c30c00c20030800000800030030c30840c51840030000c40030021460030030020000c00c30840000c00041051030c31451c00c5003003003104,0x1041400000c01001461001000c31ca1450031020031461451c00c00030800c30030030000030c21020000c01040041451451040800000c40000020000c20030c00040c20861800c00800c30800040000c00c21040000c20870820030c30c00c31021800000800c50000800030c20040000c01451461400c01040000c31000c50800801000c00c30052400c00c30052492070001020c22072040000c00031040c21021040030c00c40000c30840000020030000c30841882000c00c22800000c0,0xc21021000c30000020030c00c00c30030c41021c21021440000c21000c00030000800c00c00c01041421400c30c30030c30800c30030c30030800c30c20061840030030031000091400030000c00041851051860030c00c30020030000c30840840020030c00c00000c01040c21020030060071451000c00c00c00000c00000840000840c30000840c00031041000031020861450800000c21000c00840800841021861400020030040c40850031800c72421441440030000000030c30840c2,0xc31441000000c00c00031451440030030031000031400051042051850000051850060021060000c00c30c400008008510010a0800c41492060030030c30c20000c40c30840c30800c00030001481041000021c30061020030000031051400c31400c60072000000c31050051482070030c30c00c30c00c00030861040030c00c61040021030800041850080082071c40801451070030030000000c30c21441021000c51451000030020000c60000c00030030840841040000c20030c3003000,
  0x2051041041021400c30000c30840030030c30000030800031000030c21881430c21000c31041041020030c00000c30c21000c00c00041020000c00c30030071091001451421400c30000c30041041000c30030c00041040030030c50091450030c00030800020881001c51450861400030c20030030c30c20030c30c00000c30c21000c41041020030c30c30000030c41440800c00030030030031441441040030030c31440000c01051030c30061421c00c30c30030c30c30030000c4102100,0x1432471c40841041000030c00c30c41030840030c30030000c30800c00c20000020000c30821440000000c21030c20030c00030000021441041020000c00030c41041000061021450030c30c30030c00c30051060801461461400c00c30030030c30841000c00c00030c21021020000c21000000040840030c20851440000c30030c21000c30c20851400030c21061450850000c30030c30800c30c00030000c30c21021040850000c30c20030c30030030c20030c00030c00c30000c3000002,0xc00030841421000000c30c21000c00030c00c00c00841041040030c00030850800c00030840030800030c31481400c32090000c21082c61400c30c41451400c00030c20030c00c00840840850000c30c20030c30030020031451020800c30031420000c21050031420050050031820860000000c30c21041000c00c00c30000000030840840800c30040851840000c21030000800c30c00850040031051460860000000c30841000000c30840852061440030001000c51850000c5145007002,0xc00030001000840020030030c00c30030000030c21000c3003]

private def originalTag (i : ℕ) : ℕ :=
  let atRow := i - 1408
  let word := (tags[atRow/256]?).getD 0
  (word >>> (6*(atRow%256))) &&& 63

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
  let tag := originalTag pos.index
  let z := if tag=0 then b+1 else if tag=1 then H else if tag=2 then parentZ
    else cutoffAfter b c H (tag-2) xs
  let selected := priceAt z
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
