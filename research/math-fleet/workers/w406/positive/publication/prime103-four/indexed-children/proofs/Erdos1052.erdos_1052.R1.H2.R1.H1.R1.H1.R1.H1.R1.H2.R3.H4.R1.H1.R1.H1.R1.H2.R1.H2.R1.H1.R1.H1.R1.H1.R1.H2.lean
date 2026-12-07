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
  0xc30841000c30c00c600308000414220a0030c00c00001401451401030051400c00c00000051861021c538e1c70000800000c21000030c00c00051020000c02450030000c60850030c20031851800030030800000001451000030030030c00861861850000c31860c70000c33060051c60030c00c30001471400c00c31851400c31400000840030030841000030800c21400040041420000c61401020030c70061cb2470000c20000c30800c30c30030c31021400030c41020000c21891c924b,0xc00030840031000000c01430c50051451040030c30030001441000030c20800c30c20021000c51021c00c30030040030030c00c31451461441c20030c00c00001401451401030051400c30030000c00800000840030c80000040852480030030000800c30c00c30020c91000091471022062480000001040c40030c00c30c40c51800001040c00c00c30c51062461800031030c30800000c30841000c00800c31421c00031820000030c51001820030031061052c60000c00841030c2209003,0x1450000c41020020c318c00a2480000030840030c00051040030c30c51471860030000c00000800850800000030841400c00840020000c20021871461c51850800000000c41040030030800c30030c20800c00030840030021021400c00c30800000000021440031051040001421400021000c01420000030841000870860030c00c40000c41071882060800c61882800c00c30800000c00040c30000c00c30021000860c41851440860860000c30030c30030c00c30c0005104002144104100,0xc30c30800c00030840c40000c30840c00030c00c01440831451020030030c00030800020030000030841021451000000030841000001400030800020821860030030041000851851400000c01040030c30030c00c00c31051000000c00c30840c21000c30c31801c60802871800040040030040000c00c01041000c00030c41000030800c00041020051c61840030030841030030c51800041071000c00c20000c20800030820020030000000c00c0002104102002184000100145000100,0x1040030030c20030c00030c21021000c00021020030c00c00030000c00030840841000c00c01040800c30c40800c00c40000c00841852492071050820000c30000c21000030050841041000030840030030c410200000328a1441851400c30001040851460000c21000000c00000030c21041400c00c00c30c00c30030030c41041030c00c41050851000030c20000c00030c21040000c30840c00c30030c30c00c41402050800c00840030000c21400c51801470000030841000c3107205003,0x1881441040000030000030841000c00c00c00030841040030000c30c21000030800c00030c21020030c00c00030840c21000c00000c30840001000000c21001871451040800030030030000000800821451041441001021421851450030c30030c00000c21040800c00040c21451000041040800030840061001470802c70800000030c21040000000841040800c31020050850030030000c30c30841040000000c21020000c41451401800c81871800000840000c00c31020030030000c4084,0x1060071440850000c00000c30841000030841001000c30000040051450030000c21000030800c00041021481041450030030840030c00041000021030000801c000d1450000030c41001472050800030040030c30c30c51c00c31450000000c30841040030061082081000c30c31401821c60000030c30020800c00030c00c30c21040000c00000030000c30841000c00c51041051441040000000c01071420000c01020000c30840030c41001021441451400c30000c00001041050c21000c0,0x31041061460030c00c40040800c01452051000030c20000c20030c40800030030c51001021c30041470800c30022071400030800800c21020030c30820050800030c30030c30c52400c00c00030020030800c30000c41821072d12000c00840000800c00c20800020030000030c01420000c22450000c71041020000c30c20000c30c40821000c30820031c51030c30c30c30000c31042041420800c00c00030030840030c30051040000030c20030000c30c00c3000002003000084102144,
  0xc30000030841000c00c21040000041001450031000021842400c30030c00c42090030c00c01050031460030800021000c00c00030c21041000030000c31041041000041c828d2800c30c00c40c32541c60000c30031000c30030c41000c30c308008000000308410800000300210210750b7091c00030030c30840000c21000c00000c30840000c00030851041400030840c00030c00c00041021040030c30030000000c01441041440802031071c31821450030000c30800c30821400c00c3,0x1c60001441862400c00c30841871800000841020000000000c31041451461802090030c00030c00000c00800000001041040c20800c00040030c30000000c30030c00c00c00041041040030c30000c51020050c60000030840030031441030030000841000c01000c31450051801440c31070000030c30c30c30030c00c00000c30030021050841c00041042901c80030c00c00051040030c30c30030041440040000030001040031021430c60840030c014500c2040890000c2100006084100,0x30041041051000c30000000031000031400000000021041061862461050c60061c00c30000800c00001031441000000021400000c00c00c314a1822401470030c30cc24e1800030000c21000000c00c30c31041030c21040c00020c908c1820051450000030030841000020030030820000c40800c30000030c30c21030020030c00c00800c00c30030000861041000c30c20000840051851450030000c30c30c30031020000000c40030841451040c00c30c00c00c41440030c00c30c4,0x21400c41041000c00000c01041061000c00021000c008018510500614010818c0000000021001021400c00c00030c51420030030c00020030c30000c20800051c81050001050c50840c00c00c00c00021000030800030820001021030011040821851460000030800c21441400000c30030c21041041c20094090000030030c40800c21840060000c30030001050800030851401030000882cf3090030c30030c30840000030c01041000050851030c01001451020000030031800000000c2,0x30840031400030000030861440000041052000c20052460000c30030c21020030c408010c1800c00030800051050071800000000800c30851040800000c50c00000c21801490822001070030000000c30c21000c30031030851020030000c418508000008814f50b0030c00c00c00030840000c20800c00030c21000030c20030030800c20851400030c20030c00c21021460000c30800c30c01440c30030c31040041440862040001070000c00030841000030c21030000c30c2100000002,0x30800c30000c00000c40840841020000021000020000060c21030821400020040840c20800c30c21421861800c30030000030841040040c51440030000000c21021040000800031020030c30040030c50860000030c21020000000800841421020031450031820030031000030c00c40030c30c51041400000001841400041400c52400030c00c00800031090030c00030c524b0800020021440000000c40800c308b0030000c40c30c00c01854420082000030c30030c51870000c30c3080,0x1022070000020030030840821420000020000c20800020860000c30031041051051422820000800c01021401060801c80000020020851030001c60030030840000c30000c20030c00000c21000030800000020030000c21021441030000001040c21051021400031021060030000c30c21420000c30c21400c61420030c00c30000841852861c00021451000c30000021000030800c00000c20000c20851431040850000000c42040820030040ca1861020001001401470904c00000c2100,0xc30800c31400c00030840030c00000000800c00c21030821420850800c30030000000800821401050841040000c20030020020850030020001020001030051860030021000821421c70030031000c30000000c30841440030000c01041041000c00851441861000c00000030840800030800c00840861c50840000c00021041030c00c00030000841041000c00030840071800c00840020800821060021462800c00031041440000c31051401401c00c72c71800020030000000c3087142,
  0x800881400031020871801c71800c51400030c21030001442870030030800000c00051450030000841450000c00021040000800c30800c01840c00040052491c00000031061873400000c00020030800800020001001440800820000021802061c00c00c30d11070030040030030880800000c21000030c00c00030c21041040c00c30000800c01020001020000041861c81400020000c30820030030840800000c210414200010220b00000410a0030000c400000210214410e4d1003002,0x31401400c81440820000c30c30800051030040c00021001000032860000000040c21c01c80860001020030061040800001071420870000c30c30800c30c31851800c00021020000800040030c01040820001000031030c20000c00c22060800c00c40801401821c00c51000000c40030030800850000851430000001000000840001040801042c81491c00c00030c31021000c22c62000c00c00030840000c30800c00840851400030800c30000021031040800c00000040821400c2146100,0x30030c41400c20080044892000820062071400c30001000000c30030030c00c31451441000c00031441021400030c00000c01051040030041050030c00c00c40000840030021461000c00c30081061450000030030030031021861000030c51470030000030030840860030c620a2400c00030000c21040000840820000030840820030000c21020800000c21000c30c30c50000c21030000c21000c31441040000030800c00000841021400030c30c21030030000c21000020030c30c3003,0xc30c00021451000c30c30051451801020c00c31860000c30c00c40030c00c21060030c30c70030c60030020000c20000c30030000030841061040040831800031ce28000010400700818b2400c00c20000c30800040850030000030801422040c90821800820801c700324a2c70030000c00030000c30841041040000000c00840030c50000800030800c31400c00000c30051050000c41000000c30030c00030861400000841000040000c21c00c82080030c6206004104006100003080,0x20000c30030030c21040030000c21000030c30800c30c00c30041040800c30030c31040030031001850861451400001020030c00000c00c20800c00800c00030840000c20850800040000030c00c20851070000840000c20030c00c30030840030040821820030021000030800c30000c30c20000c30001051400840861820030000c20850000c30821820030c00c00030c40840030000031040800c00000c30c00c30c61041400000c30c30030c61040030c30030041030c00c4000147186,0xc00c30c41063020030c00030800c00000c20000030030c21041021800881840000021031450062c51400c31061000c01c70800c31440c00c00030041831040061450000c30890030c01000c00c00030800c01021441000c00c41042892070030c30030030000c21000c30800000c21030c00030c00c00841040000821841040800021040c01840031051400022461400c00040030c000008308214514000228b1c00030030021040840031020052082460000000030c41040000c0003084003,0xc21000c31400c30030000c30841000c20800c31040040821480030000c21000030800030c30c30800000841030c00c00c21440041421400030c30800c30c01040821860000c40c20050041030c50800030c310a1400031851801cc1c50030001031000020030030030030040051440000030030030c30840840840000c00c30c21030c20000c30000c00c41041040c00041001040c40850000051041850000c00c21022050030c30c81c90000c20030000c21020000c30820030c0004102003,0xc20001040850030c00031050000c41000030c51800c30000c21000c528000a2c70030000ca10b2000c00c40000c20020030c00c00c30030c30c00030851041000030000c20000050840861000c00030800c00c21021851400031020030c40851860000c20020000c30c20000c30c30800c00c40030000c30800c31021461450030c00030c30851440000c21c20000000c20031450840c40000c61821c00000000c00841021040000c00000030020030000841000821451840000c00030c0,
  0xc20800c30031001421801461441440000030000800c51421050030030041000c01052851c90032470000c30c00000c30800c30c51000000030830041821441000c00030840030c50000c00c30021054420000030800c00c21040000c21071400000840030c00c30000030841000c21400000c21001862c000324b2000c00030c91471c60000c21000031000000c30800c30c00030c20030c30861460800000030030c30851451021450031800031001421000030c30000030800c30c5100,0x2000c00000020050000030840000c00c40030000c308400010014a1850840800c30000c40050840030030c20000030030c41040000030c30c30000c00020851040c30861860000001021000030840c00c00c00840000000841470000800c01022051400c30051450000000c30c30800c00000000840000c20000c20030000c21421451400c00030840020871451041400030000c21440030030c21050030c30c50030000c200514a1c00022470030000c00c00c2100002003003000084100002,0x801442060841000030030030c00c218000400338a10514d2000c00c30000c20000040c21040850030c00030030030861c50030041401051800c61c70000c30800852d02050000c00030000030c20030c00c31051440030c00060841020030000000c21041020000c30861402051402060850030000c20030c00c30c71460000000030c00c31041040030c00000030000051041440840041040851860030c00c00020020000800c00840800c00841000c01841c71800000800861850030c2106,0x1461021851400040030040000c20000c00030030c40030c00030c21000030001041021000c00c01021040021861861400000030841020051400c00c30000030c21000041800c30841861c00030030c51051c00000c00c31040030030001820000000000c00030840000c21030c21450030030840c00c00800800030800030800030840040850000c20000c00021041400040001450851071800020030800030021041000030031932800c00840030841000c00c00c3003003080002100000103,0x1000031040800021430c014400a18a0000031000c308400300400414200010418010718a2022000c00c21000030000840840000000841041040000c30000c00030c21041041020030c00000841000c00c30800c30c30041421451041000c30030c00081000000030c00c30800c00c30841430c00c01020040031020000c32020072070891851020000c01000000020000c20800861400c00000800c00030800c20000c30821800c00850840c00030021040061050000020851051c7140000003,0x30000c00c01402061800c30000861861820030c30000c21031040861441000030840c00000800c30030000c40001001461041000c30030840851421000061000c20030c31c00030030840030000c21440851862461440030000c00c00851041000050041801091850001440000800c50880061400000c00c00c40030031441040800c30c21400030840030000000c50800030031400c00c31851440000031440000c01041820000030030c30c20000c000218400010510414600b20b0000c2,0x821440041000c00c30c30c60030000c00030c21040c30c20800c21032800c30030030841430800c40c01020000c00c41000c30000c21001421000000042490030000c210014210000024a18408014200320d1c61800c30c00c30840000030800861821450040030002051400c30c00000c20021421450000c30c73451400c30c00c31000000c00c00c40841c00000001062050040031450c41862000040c00c00c20030850000000030000c00c41451040000c00021030000c2104104100003,0xc51001051451440800001030000800850c20001000c30c00c40821400c30001020001000000030c30c20030c30030c40800c00c40861400031040c20030c30c21400c00000000030c00021441000c00000021451041021000c31000000c40051800c40051c51071880800030041031430801040c60081c60800000c30000030031c91800c30c31861850000c20030000030c20030040851000030840000c00000840c21000c00c01040c3003104084142003185080005005146003000003080,
  0x913881400030030c21000000030000c01041000030041000031061451021440800030030840c00c00c21000030800c30800c01000c50031421840000c00c30c41421881000000030841030051060801861000030800c30c01020000c21000c41482000000c20020030030c20860000030800c00030840000c30c21000c01020c20851860030030840000030c30840000c00c30841041000030c30030000c00030841041041020000c30c00030030841040841000c30c00c30c01040800c3003,0x18408510d18408d2480000001000c41001050000000c30c20030030030000821840840850030000c20000c20850800c30c00c30030030021000841851020030000000c50851040030c40060031821800c30c30030041041c51800030821401c01870030c00c00041040c010418a1800000c30c00c31061800c01002000c00000c00c00020000000c30c01041051000000840061451451000030c20000c30041000031040030c51860030030031021051460030000c41451450000060000cc184,0x300310d2001000001430843481800c30c00030061040c30030031050c51440030c00c00030840030001061001c51000c00001040061051000c00c00061452c70000030c30001040841800c00000000000030000040030030800c20061800c30041401881821000040800c00c30041000c31040050032042851401001451441041000030c30000000c21021051050000c00850840052841450030c31040001091050000000001040030c30021431052c6003003080002100003003102000,0x800030c01000030c41c50041421c00040001020030800030c30c30840031420820000030c00c30001030030021441000030840000c21400030030c518514400300000200300300210414208510614a1c00030840030c30c20000040000c41000861052451400c00c00c00c62872800000c20030c60000030c30800c30c00000c30021400c30030000030840000c22041000041060030c31020000000021030020030040021800c00000c30840c00800030c01020c20000030840030c0144080,0x30c00031000030c00c00c00c21000030c30c21000001040c20000c30c30c20030c20000c30c30800c30030000041021041000c00030c21040000000041051000c00041400c31851451450000c20020851800030800c01021822c50031451850000030c00000c30840000c00c30840030c00030840800c00040c30c21000000c30881440800c00000030c30030c00851041040000021000021051061440030c41c21451450000800c00c20030800c30030c20800040c00040c20030000c4145,0xc51851400000040000c30840800030c31000030c00c30000c21021041060000020030020030800800030c20021021c00030800030820030c00c00841000c30030031040820030c00c30800c00c00c31040850800040000c40871400000c20030030000c20000c20030c30041061851800030862400c01472cb00208208a0030c30c214624b0000030c20030c00c30c31800000840030030020000030c31401050c60001000c50882000030031054102480000021000842002001cd208102,0xc21020000c30800c00c00c41000c30c01451400040050031c61800c300410608010828b1821400c00000030c00c00030c21021000c00030c21021050000c20030821871071800c00000021040840800030c21000c00c00c30c20030030c21000c00000001041041001441020000c00c30000041041020800c30c30030c21800c50820000c21030050c50800c30c00c00000021000000c00c00021041000c01001851441441000c01030000c20030001040850030840c40000000850c30c3204,0x800030800c20030c00c31021800001441000021030c00c30000030000031020020800c01020001040872040000c01040c51000030030c21041050030000800040030820030020800c21c82000000c40840820050000800800c23102400c00000031c40041000c30c50000c208014000200200308c3890030000030032460000040800000c40030c00c51400000030c41000c30c50000000c31871800c21401c62871082800030c20001000c30031031041c00040052062000021032c9003000,
  0x30840800c20000c20030000c30840000041000040000030800001041471c00c00c00030c21040030000c30840000001440000c31051450030030840000030c00000061041051001450000030c00000051041051001400030c00030850030ca1861800030801041020041040801001421ca2051450000c20000c21000c20000c20000021400021851c50051830030c21440800c00c30840030c30840c00030800c20030030c00041441851801871400c30861461800040031851c6000003,0x40030040800040030031020850000030840c20030c00c00021050000c41441020000021001050030041450850000030841000000030841040800001000030c30840000040c20040861400030c20081401451461400c30c00c30030000030800c00c00c00030841021800c00000030841400030800c20030000000001841001851041020030c00c00030c30000030021042c41040000031041000c30030030051c40030c51421c50000c20030000c30c21000000c41030c2000100185145146,0x1081000000021000000c30000c20020030c21800021001881c50030c40800000c30c210400010520d0030c30882000001400051091c01892892c81c61400c30000030030841000c00030030000040030030030030000c21071041000050c20030031440000c20030001041081451441040000c30c00c31841000c00041440030000c00842040000c30000021441092051451000c30c00c30030000c30000c21021040030030c01800000000000800c50000800c31461c71400c5145104105000,0x1000021000c01080800c00c00030840030051062000c00c00c00841041482400050800030800061c728b2000c00c00000840800c30030030c51040851000c30000840000c21401061020030030000c30840800020030800030840000000c40030061451000000c40031050030c41401cf0000800c20800031040030c30000c40841020800c45870061800c30000c30840031000030c00821870000c21092820030c00c00c00c40841000030840030c00021841421c60000001021400000c00c4,0x1841c61420000030c21020030030c00c00000c21041000000c21000030801450c31c02471c00c30030c00030800030800c01021451000c21880000c00c50043480000020000021020800001000841050020860030051861c62471c00030800000840020030c00000031001050000c30800000cb1400021030c50050000c308000308614520b1c00000841072000c00c00030840000c21031041c50030030c00c00031020030030001040c41000c00c00c01471040000c51450000c00c3003084,0x10210508b2000030c30000c20030000840800020020800820861ca4071400000030c00030840c21040840030c30000000000861000c51421861020030c00c21000c50030030030030800c00000840850c21040800000000840800030840021451400800c40001000c21060c31861c00031451c00c00c20030030000c01051850800001c018c1800000c30c21040c20000c00c31040041c60030000c21051cc1c00030000c41000c01021031030030000031041000040841850c00000c60800c0,0xc30030000800821400c30c00c30840000c30850050042000841082070000030840030800841c50001001401870030001080800030030000c71800051800c31802d02000000000030841041040000c30031051040000c30000c00c00030c30841000c21400c00c01041060030030c30c30030c30c000008a1841061400020000030030841040822080000c31c00000c20030000840800030800c00840850030000840871020000800021c30820000000c00c4186080000004186085002083,0x1441001840800000021000020000000030c30841040031051450000021000000800040800000030840030000c21000c01001451400c00021000801451481451400000c30c21040000c31441400000c30840000c30c30840020030030c20030030031040820000020030030000c20021051020000c20031421c00000021040000800030820031c60800000800030821450030001040001021481800000021060000800030c20871800000021040801862400c00030840c30800c3003004142080,
  0x30c30c20000030800040051850030000000c41041001472090030030031040030c20881c00000c00c31091800000c00c21040871c00000030840000c20030030041021450000021000000c20001870020861c50000c21800001000c20030800020000c20000c00c00041041041451800021400000000840840000030c21000c00c41441450031082c70000021430c30800030c00c40071440851c00030c00021471851890000c00030841040030030000c01040c50c2002085144100002005,0x1861821420860030c30c00c30c00030000000c21021041000c30000c30800000c30c00000821442461440800041461821400c30c30040000031441851440000030c30800000021000030800000c30800000030841850001061450051800030840c41451450000000840840030000841061461451440030030c20030020000000c21040030040850051850820030030000021040000c30800030801040851450030000c30840000c00840801400031c01c71400000c21000c00020000c3080105,0xc00c00c400008000208018e1041050030c31051421870000000c00c30800c00c30820030c20030c00800000c21000c00c00c30c20c21420030c21060800020030c00030c20031050800c30c20820030c30000031830841040030000030031000000030041020001841450030c20000800c20030030c00041051000881861890000091420800020000c00030840840000c30030000c21040840800030000c21021000c30c00030000c01421041000c30020000021020000840000850850000c2,0x1400031861851000c00c30800821c00031021c61c70000030c20000c20850000040030021000c41841000001451000c01040c20000c20000030c01400041062440800c30c30000c40030c30c00c214614a1800c300500010620e1800030840000c31c41820050001000040800c00c30820000030030c20030030c20800c31800c30020000030840030030c00c30c20030c30041021420030c30000c41440841850000800c30000c30800c00c40821420030c31020820030c30030030c2102100,0x30800821400030800c01021851460030000c21081c61800030840030c00c30000800c00c30851081820030000c21000c00c31441000000030800c31050051c71800c00c40000031000020040000c81800020031000032872850000c61040030030000c30852800c00c30c30800c00020021400c30800c60030000040c21052142c00000840800030861400070030063c71800030041000030c00030001420840000c20800031040850030000c00c21000c00c3080082003000100003104,0x1821800c00030841020030041450800020000800c00c40800020030c00c00000c21000030030c21000c00c30801000c41450040031071800040051c61000000020030c50030c00c21051481480030030800c01022070000030840000c00c00c20000c30840050820030800c61c61031060000872081800030c00c00c31470030c00021041000c30c00030c00033c71420000c30840c40000c20000c20882000c00030030c510308a2481400c00c30030840030c00000c00c00041001000000c0,0x50890032c60000c30871800030c00c30c21000030c20030030c30800030840030030030c01441040820030c30000c30030c00041041040000c00041040030c00c00000021041451420c00c31040c51421820030030030c30840800030c21000051000000831441070031850800021000c00041441000c20001071421820000c30c20000c30800c00000c21000030000c21031060030000841021040000031440030862c61850800c30c00030c20030031800c30030c00c3104107146003004,0x1050050061891c71400c00c30000800c30030061020030c00020000c00c31000c51461000c30c000414000220524b1861450000030c20030c00c30041021400030c30000000c40030c61451041030800c30030000030840030030840800000030000030841000030800c01020001060031c60032070000c20801891c40030030030000800821441000000800c01021451451041000c30001000c00c40860801800c20032871840800020030c00000841040030031030c30c4100085145005,
  0x1cc1861c20000c00c30031851c00040000000800851400c00040801451023070030030041000c61c91c61400030000030c21041000c00000c30841000c30030000840800021000030000c21020030c30000040000030000c21041040030c31471440851021400c00c30c21000000c30c00000800c00840851040030c00c00041040030061040851000030c00020851001401421400c31020030c31c50030c01420030031051c00c00c41071861451400030840000000030841000030c4085100,0xc20000030c31000030c30030c00030c30030c00000030c20000030000030c21041440000c41451440000030840030030000c30840031041021c50841040030021021000c00030800030831021451440800c01421020030030030c00c01040030c51441000020001000040840892060030c61861451420000c00000030c31041000030c00c30000021020040061800800c41800c31861060030c00000041000000c20000c00c00800031041400c00c41020030c00c50000840c4004003086003,0xc00c00c21021000c30030840820030c00c00030840850840030030c21420030c214408508000310018700718d1c00c00800030c30c40000861400030c20030c00840c20800000c21020030c20850000840000030c30c20001030820030c00c30c01441020861000040c20850000c214214d2861c00030840030061000080800000c21040030000030841040c81400030030c21000c40c32000072400040030c318800c4871c61451400000c21020000c00c00030c21041000000c3084000003,0x851c70030000c00040800c00c00841400030c00041400c00c314440a0800000030840030850030000c30831021400c00020000c00c21000000851041460030c420528000420a2400c00c40000c00000c31041041000c00c00c20000c00000c00841041091050000030c00030c00021441821041000c31420000c00030000c41441400000ca1400000030000020051400030c42871c00c30030c31000c00040840030030c00c00c21421071060000c41000c00c31400030c2000002103082003,0xc30030000851800c00c22c60001050000c22860091800001040030c40071481860030c00c31440840030c00c00050800c00030c60061450071800c00c51c62420000c00000840000c00000c21030840841050000c00841051800030840000c30840800000c20000030c21021400030800030c20001040801450030030c00c52421850000c20030850020030c61421800030c00031041000c20021c50860030000c20000030041040030051451400030051000051c50000c21040030c00c00c0,0x1871861400030054081800c00030030c21030850030c30c00c00c00c00030c30c21021040000c00030030840841040800c30c00840001441020030c30850c51421450030030030000030040841021021040000c00000030c41041040800c30041420030070061421400c30000c21000030030000041041041041000c30c00c00c00c00020000c40821400020000c00c41001050001071851040030c30000030c61820030c00030030030841061c01c50000c00c21000c30000c4102307185003,0xc30040031041040c01031051040001051421440030030030030c00000030800c30c50041861041000c00021030030000000800c00c01420030041000040c00c00030030801451441030000030c00c30851402420030041000040c00c00030030c51441030050080800041425471000c01051400c00000041450841001000c00c00c00000041421000841400030c20c408000308724e1400030c30041040c21001001001000000801462130000c34c61800c00001000c01c41851000000c2104,0x851400c30000c00030c00c00000c00030841031021041021041021000030800030c30840000c00840800041401851440800c30c00000850841000c00c51040800c30c00000c31050840040000c31071400000c21440c30030c30c51450860851400c30000c00030841000c30c00030c30c20030c21000c40851050000c00030841000c30c00c30800c00c01041440030030041041021440030c30000c00c30841040000c30000c21000c00030c02030030c41040c20c40851040030c30c0000,
  0x30c41000041421840861800c30030000030800030c20000c00000000841030841000030031040040851400000c00c00001041041021401461400020000820000c20030000c21020030021040030001040851c70052850861400001441000030c21080851000030841040800030800c21c60030001040001000c00c00c41040030000c30851482c70000c21021c700008400300410200408200318018b1c00c30030c30c21000c30030c30c20030c00030800c00021020030c00c00c30c2102,0xc30c00c00c30c30841061420861400000800c00c20850030c00c30c30800030000c30c00c31421000020030820030c01000001020030c01000030801031471450800c408b0000c21071c71440000c50850000000030c30800c30030030c40840851021030800000030030840841000c30c00000c21021000c30c30000c00041020000c30871421020000c30c30030c00c00030c00030800030801451421000c30c00030c20000830871400c21440851000c00c30840040c31440800c00c3080,0x841040000030c30840800c00000c00c30820000800030c00c30030030030c40840000030840000c60801461840841041000000c00c21021000c41000c00c20000c30800c000000208510400c2030000840021060800c30000c40030001000000030c31040840030851441400031000c00c01440000030842440072060000000c21000c01441400c00000030840061000c30040800c30891800040000041000c00030800000c214018600514510314500310638900308a1861800c00031000c3,0x841c51841040030800801461450031851470030021021001481861400c00840000c01070820031860001001400c30000c20030c30041021400c30031001021000030c21000030c00c00030030000c00c21040000c30c21061041420000c20030c00c00c00c30800c000410618408620000008400300010000214608a1800c61c90030c00c00050030030c310318508e1c61800030c30800030c21061c71c00c30030c30030040c00000030c21040000c21031430800c30000c00c2100000000,0x1800c00c01001041470800c00860061802cb0801001c81441021420000c30c80821000c30030c000010514400310200b1440031040851441000030030000c40000c00c31481021041000c30030021040030030000c41080840030801450030030c00c20000c20030000840800c30001041020800c01001020861440030031040030000c21020001000c30030c40000030c00031050061450800c30000c00c00030c00030c20000c20030031020030031000031041421860800c0002148003003,0x1861400c20061800030030c00c41040030030c00030840851c93081800020000c30030000030841041000c00c30030030001441041020030c00031041041800c30030c20c30000000000800c00000001041051441450851000021470072400001040041881c91440000c300000310410010210414500c0800c61c61800030840c00c30030030000030840840000000c21030800c01040c00000021040030030000c51000030800c00840861451000c30c00000c00841000020030030c4004105,0x1040000c40051430c00001020041092000030030c21000001001461000c40000c20000031040850021492871c81440000c30800c60000c00030000c41441021441860860030c30030040031441473400c30000c21000c00030800c00030031401451400c33040851040030c00030030000c30800c30000c30860821441030000c00c30800c30c00c40031400041c71850030000c40000c20000c30800020871450040000800c30040030c00030030000c41040031450000c30800c30821400c3,0x1041060030c31861400000000c30c30c21040030c00c30c00031c50850061871851450030000c30840800c00030c21040030000000030c40c31001050031061040030c30030c00c30c30840001001461020030030c41041420030050000c21471c91850030c00030c00c30c30030030021041041461c40040841851020030000c30c30001421041021040030000c00c00c31040821450000c00030840820030c30050050820000c21000c41040000000c30030800c2145000003003003106104,
  0xc00041040850030c30c00c30c31000030031841460861400c00021030050850030030000851000800000c20030021440c51850031c61400c30c01800040021022000c400214b1861420030c00030840c20030000c30840800c00c00c30800c30030000c41040850030000c30840001421040c01420c01450861450000070841000c51000c00c00c31061001c00c71821800c00050840c01421400c60022c008a1c61851800030840000030000c21021000c30021000c41021400c20000c00c2,0x30000c21021021851071450000c51000c30030020030850000030840030c00c20850041481841850030031481800021040c01871800c00c52861821450030021000030c00c31021000030c00030000840821040030c00030000840821000030c30c00030c00c30c30841040030c30000c21030030000c30030000c30841041040030030000c30800c30c00c31021440030840030021000c61421450030c30c00c00000c20030031021441000c00c30840030000c30840000c3080003084080,0x30843840000c30031020800000c61461450861450000c21000c00030800000030021021041041020051451041c00030c20030c00030030c30c00c30000c00c00c41020800c30001000c81861451041020880000c30000c00000c21041041020000030c21020000c30800c00030800030c20030c30000c00030840820030c00c00030c00c61041020030030c00030c00000c00840020821841841041000c30c00040000031040030031051061440001000030c00030c00c41021800000c0002,0xc00c00841040031451400030000c410000400514514b0000c40000c214c2400030030850000c30840041800031000030c30c214a2470c42061471401020030051000c31c60000c82852800c00800030030c40030c50030c00c30030c20001030000c00030841040800c00c30c20800030030c21000030030000c21041040000000030800c21450000c20000c20030000c41020030c30030c00030030c30c20800c30c00030031041000c00000001041030042060850851000c0080002100,0x851040000000000c30030800c30c60000030c30c00c00030c30841000000c30c21000c30000030021040840000c01040800c00000c30840c21000000840060840030030041000c41020030c00c41440051c61800c71c61451400000c21030800030840030c00c21000061021000c00c00c30030c00000c30841041000000841030030000c20000800c00041021450030000c20c40850821800c30000c30c30800c00021030000c21001050000030031000c30030000c21040c4085000104107,0xc30c30c414a1480032481400030871400030c30850c50000030001001871020000c22091860861440030030c00030c00c00030000c21041041000c30c00000000c21040c20000c00c21000000c00030840000030020800020030c30820860000c21440800c00c30800c30c00c21840c61461800c00000021440851050032461800c30c00c30000030841040800c30c00c00c51020800030841000c00030051840030000c30c41001c60000c61420800c30072890850030c30c0003004106145,0xc40c41401852450030c50031460030030001040000c00c40800031441040050881401061820030c30030c00030041040030c00c00c00030041021041000c31450030c41000c01081451400c30030c00c00c00c71000021041451000031071440c00c01071c61851851000c30030000c01040c00040001000c00021000031441020051c41041440030000000000c30841041040030c21400000c30840c20021841450000c30c30800c30050801401420800000c51000c00000c00020020c2180,0xc30040820000c01020860000c20030001040800c21074861000c61451040850000030c21040030030c00c00c30030000030c00c00c30030030c41041041030030030000841000031000c500618c0851041041000000c21000030c00c00c00840840841041000030840000c30030001040841040030040000c00030840840030030c21031420030000c21020030c30c30c31400c00030030030041000000841000861c50031401461400c00800c00c00c30c00c31040030000c00c5100000,
  0xc00030800c30030000c30840840851000030800c00c30800030840030030c00c00841041021400c00021021000c00041020030c30c30c30000c30840000030030c00c30030000000800c00020800c00030c21000020800c01020800c00841420030021000821400c01041482490841040041441041041000c00000c21000c00800c30000800c30000c21060000c20030000c21040850030000021040000021000c20051450000840020851400c01041000040051452100000000800020000c2,0x40000000c30c20021451000c01000030800800000000c30800c00c00c00841840000c51451450030c30030c00c41420c60030000801460050032471c21400c30091841041000000c21030800c30000c00c30840c20030c30c00030c00861040040850800000030000021031441040c30040c51021400030c41051421400c00030840c20030c30000000030871061000030c30c00c00051051800031061420000001040040861450031000021031862061461400c31851422860000c3003,0x30000020030000000000000c30c20000c20850030c00800c30c32000030000c30c21041000c30c00c00030c00030c00001030800000800c51480000030800c30030c21820000030c21000c00840800c40800821482061421020030c00c00c3003]

private def originalTag (i : ℕ) : ℕ :=
  let atRow := i - 110755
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
  ⟨.word 0, (B (B (B (W 0) (B (W 0) (B (B (W 0) (W 0xc503e5fa02f3de9b02e9c3f402be03000107010b010d021202070235020301800340023d024e020a0216020102120203020a02410201b10216020502170200024d02010201c602ab9753ffe401a8a203d4f9d9028af6dc01a70302e90222020c0880032a01bd958a4f9532b88504bc8d912ca1b50593030029d1d3028bc7c403a6aca423031c0206020f020387043502710239018592f424a1c60491be02d6aff21703040234024a0201025102180235021402100f8de229f79f0185bbfd0a9de00985f701b39ff24eb0d77f03107ed0c00183adf10186d6bd38b8fc1703100447020201010118022a020c06dfdc02d5aebd41f6e91eaefa03dbe672f0830ca9f87f030101800367020a02c0f0f40196c5ea05031f011b021a018003018b0200020802500217022e02000201ea02477ed98058f047e5fc0fbed94e9d9c2a9ad202fdeeea02df030b02c09c7ec0ac01b0e6a301d1edcb01e69e9501858dce01af0348024401000280030d0f8b8714d2b903939df806d7ab0187030e0100019f9bba7eec8a34d0b4019df4d301b2a59d3e032b02440180033d020184026b027202337ee2b3018591807dc6e92ea4961d0308020188013b01160202020193021e0480031e02800319010186028003310480030017e4c302bbf7920193d2fc02e2b3860f034e048003083a9ab302a53f82a834a78e018fa0fd5881aa01d7030f0480)) (W 0)))) (B (B (W 0) (B (B (W 0) (W 0x2030201022f02060101a77debbe7ec0967b9be55adb8601f089926703193f83be2ad5a754cacd7e8edc018ac3f9019e0301823ed6877bb1de01a9e4ae5af0ff01f09f8b11c4b63f03077ed3ca549ad27baf995aeeba01f09cc601ce0301ac024705dd923efab8158157bfce07ff892f030201018002410203020002010227021a0221024d02010238028be1d5169034cee401de8c3dc7bd02a703605483e101febcd13ebcd155e0ac01c5faf20184e2ab5c9bae03af030001b2bddb3efa9c569df70180cd8f5d96c45703650a919c05ecc99d0303650278428bd001fef8ff019cfa9b4cd3ff4b032d02000223022b048003053ef1ab039ce302bbf481019aa7e50287030c0e85a703bfa302bc96c1018cb3de0f0307020a0e888702bc99a1018cb2ae07031404800300020b18ab9e0287839673ca8d1303000f80fe0f868002c5a2c57ffa9a1b03060262021d0244020602120200023a03b8cd01febccc0ac1a60183c1cb0184e28d4087ab01e7031e02020201a306d7bc01fed7dc52f7b918a0f502c0b6855b0317024e0280031d020602100408021b020302000251021502800347020302510114010a020702010207021902dbe6d4028dafea03032202017f8a9e01d2e2f40284ee8e0b035c041a02130201b11fd48e0aec9c0293bdc7428af24b031b02610280031a016a020402000213021b021a55bcef7fec870497b0)) (W 0))) (W 0))) (B (B (B (W 0) (B (B (W 0) (W 0x985bd4b40f03013ef1cc1f9129d49633dfdb0185a0b840b1d16f031b026f74bff601c6bf0ce58903b6f4f4470315022e018003000203020540037f20a7cf10efb802dbe5ed01a0f2a759030640036a0180033d64add601accb8128eae101e8f49302df9acf1f03010157018003080280031902800301911e9dca01f0b425ffdc028ae98c02e689df37036e02800301e201190202af02000270028003050202a70273018003019209c99801fe92bf1e92fd01fd9ed301afc3c81f0303020040030201fed2f501b78afa1eb1d050d7c42703011aa93e9b9f3ce3a101a3aa8f048ed2ed670301021c3eb8fe02d1c5ca5bea8f0184dedf0f03190217020002350202021802030206020302210211021101800300025501fda38c348aec038fd09012929a270302027802270205b802040201cd02210203027b01001fe6de0bf1825ea2d00184f7f1019df9e51f0355020c0201020c0201d90200026502010201c5020801febed602d88401fec2ce1480fc03f8e401d7b6d531ba9801fb030401fef4df14b78504aeed01d7ecde31f0a1019b032606ffe129d1d109c1a003b0bd8364c4893b030002019909b0c701fed3b37890c15e84f901ab8dbe5b034602040201b7024b020902080200021d02120211020f018003030202040602010214020a020d0204023f0208025d02030227020602ffc90effc30ef185028bdcd5028181c3)) (W 0))) (B (W 0) (B (B (W 0) (W 0x5201340880034a021201ace1dc259dc50f84e001e597c00193031d01feeab4018f90f77cba94018ff4b207d29b2f0302021f02060212010001fed1be519e69e8f952b58c7bb102dbd2d601af03120104021802180baed80691c6039e9bda3f94f378dda62f03220238013c06ded10482e2c519f9800b03123eeac60efb9001afc78f019aa4ac0eface31ede85191872e9ee502ff0334022901040241028bbcef0bab8e0295b0d406f9a913c7a5018f030701080480030502290280031f0101c834d6a50184eacd2e85e501b9d3a702d5dcfb570302cc01feb890018582984da0c3018fb6f124f6fa2f0301e30112400301e4013e02413ee9cc01ebeee108c7c3018294976af0da2fcab001cf031f015f7ef3a902b5e4a16afaaf16b0860e84ed029d03130254013f01019301710102ec010101010180030c02800300010001dcfdf601bcb487018fa5b315030001350280031202620201980213020e020102039f7ce402bdbbe9019ac0a707034641035a0202894103018d0102dc0203c002340201910224020302710201800280031b0101cd021e048003000270024c0201900241025e01100101800111020401481ed69b01aa80a43ed7d702cb93d952ac9e01e50321012e023202010201d102038a02010246022f0107010d010b2eada07edbf35be31edca554b0be13c2920397f3a10286d405bf03021eccb306ccbf1481)) (W 0)))) (B (B (W 0) (B (B (W 0) (W 0x31f01fec9d62b93ab01b0f8d501f9c7ad73c38501970307010b01360200021d01500234011b37d37ead8c4dfbe553f2a101acd19f570341012205aab4f40184a18b03037b0101980201b90226021302220202010e0205020301800301a4010d01060130021b022d021d02050203021e014102fbb8a25cb9e80303160113012301320200022501fec5a401d7cbfd06c5ac2a968e01bc9cbb38a2fa01d7030701fef7903ef78806f7982ac7fa01bccea73986d203a703120201af0290dd13f98e5cfca4028adca70181a6e72f03171eedba079fe77eedca0eede9568fae02fa9c88058df203b7032f021002060213024f0204022202001fae8b01ada4844686b2018585fc01caf4f34f03010201ba0185a6c87f82e81e8bc201fcd8bb4d032a0116013d020f017801fef4db4287c60284ed53baef01d1da01aa83820acacc01ef0312023401282ac48101bccaae01e1c68f38fee00f036b0101fb0235012b02019902750216020502170215011a020f021a0235020402000203020502000201020102010205020c020002000205022502010201022e02000200010402800301c40256021a015e02800334020802100bf39302abdd7eade930cdb101afe78203fa859a3f03000280033902433f89b009a820d2e12adb9902a0a6e73ff2e515fb9703d7030c01020101840202860200020002350241012101170203020702000201)) (W 0))) (W 0)))), 46351, ⟨[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4], #[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44]⟩⟩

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
def a991 := M 0x4801a58210814706e1a301a5d60009060504030523012a [Z a984,Z a847,Z a985,Z a974,Z a982,Z a981] [P a983]
end
end Checks

theorem witness : MathFleet.W114.HasWitness 42 151 1 34359738368 {43,47,61,103,151} := by
  have derived : MathFleet.W114.Derives 42 151 1 34359738368 ([43,47,61,103,151] : List ℕ).toFinset := (P Checks.a991).proof
  have same : ([43,47,61,103,151] : List ℕ).toFinset = ({43,47,61,103,151} : Finset ℕ) := by decide
  exact same ▸ MathFleet.W114.derives_hasWitness derived

end MathFleet.W114.Branch47Upper

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  change MathFleet.W114.HasWitness 42 151 1 34359738368 {43,47,61,103,151}
  exact MathFleet.W114.Branch47Upper.witness
