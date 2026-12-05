import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

/-! The local certificate relation from TheBarLab's merged reduction #94062,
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

/-! A finite derivation of the local rule gives the existential witness in #94062.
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

/-! Product bounds for pruning the subset enumeration in the 43-case certificate. -/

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
  have hm : 1 ≤ 2^k * 3^j := by positivity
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

/-! An induction on fuel converts a canonical witness into a finite derivation. -/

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

/-! Fast pruned verified certificate checker with greedy cost reconstruction for Erdos 1052 H2. -/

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

private def isComp (q : ℕ) : Bool :=
  cond (Nat.blt 1 q)
    (or (and (Nat.blt 499 q) (not (Nat.beq (Nat.gcd q PRIM) 1)))
      (and (Nat.blt q BOUND128)
        (and (or (Nat.ble q 499) (Nat.blt 249001 q))
        (or (and (Nat.blt 2 q) (not (Nat.beq (powMod q 16 2 (Nat.sub q 1)) 1)))
          (and (Nat.blt 3 q) (not (Nat.beq (powMod q 16 3 (Nat.sub q 1)) 1)))))))
    true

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
         (checkChargesRec z H M2 xs a fp (Nat.add cf s)))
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
  genChildrenRec b D z xs 1 [] []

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

inductive Cert : Type
  | base : Cert
  | cut (idx : ℕ) : Cert
  | uleaf (z m : ℕ) : Cert
  | gleaf (z m : ℕ) : Cert
  | leaf (z H bits : ℕ) (ds : List ℕ) : Cert
  | unode (z m : ℕ) (ch : List Cert) : Cert
  | gnode (z m : ℕ) (ch : List Cert) : Cert
  | node (z H bits : ℕ) (ds : List ℕ) (ch : List Cert) : Cert

private def addFloor (lo : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => Nat.add lo d :: addFloor lo ds

private def mkCosts (H bits : ℕ) (ds : List ℕ) : ℕ × List ℕ :=
  let M := Nat.pow 2 bits
  let lo := Nat.div (Nat.sub (Nat.add (Nat.mul 2 M) H) 2) (Nat.sub H 1)
  (M, addFloor lo ds)

private def eqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => and (Nat.beq x y) (eqList xs ys)
  | _, _ => false

private def eqState (l b D : ℕ) (xs : List ℕ) (s : State) : Bool :=
  and (Nat.beq l s.1) (and (Nat.beq b s.2.1) (and (Nat.beq D s.2.2.1) (eqList xs s.2.2.2)))

private def getState : List State → ℕ → Option State
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: ss, Nat.succ i => getState ss i

mutual
def checkTree (cuts : List State) (l b D : ℕ) (xs : List ℕ) : Cert → Bool
  | Cert.cut idx =>
    match getState cuts idx with
    | none => false
    | some s => eqState l b D xs s
  | Cert.base =>
    match l with
    | 0 => false
    | Nat.succ _ => Nat.ble (Nat.mul 6 (listProd xs)) D
  | Cert.uleaf z m =>
    match l with
    | 0 => false
    | Nat.succ _ =>
      let H := Nat.mul z m
      and (checkNode b D xs z H (Nat.sub H 1) (constList 2 xs))
        (match genChildren b D xs z with | [] => true | _ => false)
  | Cert.gleaf z m =>
    match l with
    | 0 => false
    | Nat.succ _ =>
      let H := Nat.mul z m
      and (checkNode b D xs z H MGREEDY (greedyA xs z H))
        (match genChildren b D xs z with | [] => true | _ => false)
  | Cert.leaf z H bits ds =>
    match l with
    | 0 => false
    | Nat.succ _ =>
      let p := mkCosts H bits ds
      and (checkNode b D xs z H p.1 p.2)
        (match genChildren b D xs z with | [] => true | _ => false)
  | Cert.unode z m ch =>
    match l with
    | 0 => false
    | Nat.succ l' =>
      let H := Nat.mul z m
      and (checkNode b D xs z H (Nat.sub H 1) (constList 2 xs))
        (checkList cuts l' (genChildren b D xs z) ch)
  | Cert.gnode z m ch =>
    match l with
    | 0 => false
    | Nat.succ l' =>
      let H := Nat.mul z m
      and (checkNode b D xs z H MGREEDY (greedyA xs z H))
        (checkList cuts l' (genChildren b D xs z) ch)
  | Cert.node z H bits ds ch =>
    match l with
    | 0 => false
    | Nat.succ l' =>
      let p := mkCosts H bits ds
      and (checkNode b D xs z H p.1 p.2)
        (checkList cuts l' (genChildren b D xs z) ch)

private def checkList (cuts : List State) (l : ℕ) : List (ℕ × ℕ × List ℕ) → List Cert → Bool
  | [], [] => true
  | (b, D, xs) :: ss, c :: cs => and (checkTree cuts l b D xs c) (checkList cuts l ss cs)
  | _, _ => false
end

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

private lemma eqList_sound {xs ys : List ℕ} (h : eqList xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqList] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqList] at h
    | cons y ys =>
      simp only [eqList, Bool.and_eq_true, nbeq_t] at h
      rw [h.1, ih h.2]

private lemma getState_mem {cuts : List State} {idx : ℕ} {s : State}
    (h : getState cuts idx = some s) : s ∈ cuts := by
  induction cuts generalizing idx with
  | nil => simp [getState] at h
  | cons c cs ih =>
    cases idx with
    | zero => simp [getState] at h; subst h; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem checkTree_sound {cuts : List State}
    (hcuts : ∀ s ∈ cuts, Valid s.1 s.2.1 s.2.2.1 s.2.2.2) :
    ∀ (c : Cert) (l b D : ℕ) (xs : List ℕ),
      checkTree cuts l b D xs c = true → Valid l b D xs := by
  intro c
  refine Cert.rec
    (motive_1 := fun c => ∀ l b D xs, checkTree cuts l b D xs c = true → Valid l b D xs)
    (motive_2 := fun cs => ∀ l ss, checkList cuts l ss cs = true → ∀ s ∈ ss, Valid l s.1 s.2.1 s.2.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, nble_t, nmul, listProd_eq] at h
      exact Valid.base h
  · intro idx l b D xs h
    simp only [checkTree] at h
    cases hg : getState cuts idx with
    | none => simp [hg] at h
    | some s =>
      rcases s with ⟨sl, sb, sD, sxs⟩
      simp only [hg, eqState, Bool.and_eq_true, nbeq_t] at h
      obtain ⟨rfl, rfl, rfl, hxs⟩ := h
      have hxs' := eqList_sound hxs
      subst hxs'
      exact hcuts _ (getState_mem hg)
  · intro z m l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      refine Valid.step h.1 ?_
      cases hgc : genChildren b D xs z with
      | nil => intro s hs; simp at hs
      | cons _ _ => simp [hgc] at h
  · intro z m l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      refine Valid.step h.1 ?_
      cases hgc : genChildren b D xs z with
      | nil => intro s hs; simp at hs
      | cons _ _ => simp [hgc] at h
  · intro z H bits ds l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      refine Valid.step h.1 ?_
      cases hgc : genChildren b D xs z with
      | nil => intro s hs; simp at hs
      | cons _ _ => simp [hgc] at h
  · intro z m ch ih l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      exact Valid.step h.1 (ih l' _ h.2)
  · intro z m ch ih l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      exact Valid.step h.1 (ih l' _ h.2)
  · intro z H bits ds ch ih l b D xs h
    cases l with
    | zero => simp [checkTree] at h
    | succ l' =>
      simp only [checkTree, Bool.and_eq_true] at h
      exact Valid.step h.1 (ih l' _ h.2)
  · intro l ss h s hs
    cases ss with
    | nil => simp at hs
    | cons _ _ => simp [checkList] at h
  · intro c cs ihc ihcs l ss h s hs
    cases ss with
    | nil => simp [checkList] at h
    | cons s0 ss' =>
      rcases s0 with ⟨b0, D0, xs0⟩
      simp only [checkList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ihc l b0 D0 xs0 h.1
      · exact ihcs l ss' h.2 s hs'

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

private lemma not_prime_of_isComp {q : ℕ} (h : isComp q = true) : ¬ q.Prime := by
  unfold isComp at h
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
      refine ⟨rfl, y :: vs', ?_, ?_, ?_, hch _ hmem⟩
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

/-- Integer validation of one zero-three charge assignment. -/
abbrev nodeTest := checkNode

/-- Greedy dyadic prices originally implemented by Julian Ibarz. -/
abbrev reconstructedGreedy := greedyA

end MathFleet.W114.ZeroThree

/-! Executable positive-three rows, using the canonical rational price and edge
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

private def lookupNum : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, n :: ns, f => if x = f then n else lookupNum xs ns f
  | _, _, _ => 0

def cost (xs : List ℕ) (p : Prices) (f : ℕ) : ℚ :=
  (lookupNum xs p.numerators f : ℚ) / p.denominator

def rate (p : Prices) : ℚ := (p.rateNum : ℚ) / p.denominator

private abbrev comp := ZeroThree.compositeTest

private def CheckedBounds (b c D : ℕ) (xs : List ℕ) (p : Prices) : Prop :=
  let X := xs.toFinset
  let z := p.cutoff
  let H := p.horizon
  let e := p.exponent
  let K := 3^(c+1)*(∏ f ∈ X, f)
  (∀ x ∈ xs, 0 < x) ∧
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate p ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost xs p f) ∧
  (∀ k : Fin e, let q := 2^k.val-1; q < z ∨ q ∈ ({23,137,547}:Finset ℕ) ∨ comp q = true) ∧
  (∀ j : Fin (c+2), ∀ U ∈ smallSubsets (max (z-1) H + 1) xs, let q := candidate 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → comp q = true) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U ∈ smallSubsets (H+1) xs,
   let q := candidate k j U
   1 ≤ k.val → z ≤ q → q ≤ H → (j.val ≠ 0 ∨ U.Nonempty) →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate p+∑f∈U,cost xs p f ∨ comp q = true) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate p+∑f∈X,cost xs p f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100

private instance (b c D : ℕ) (xs : List ℕ) (p : Prices) :
    Decidable (CheckedBounds b c D xs p) := by
  unfold CheckedBounds
  infer_instance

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

private def CheckedEdges (b c D : ℕ) (xs : List ℕ) (z : ℕ) (cs : List Child) : Prop :=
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
      rcases hm k with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (ZeroThree.compositeTest_sound h))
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
          some (y, c-j, D*2^k, (y :: a.2).mergeSort Nat.ble)
        else none
  out.mergeSort (fun u v => Nat.ble u.1 v.1)

end MathFleet.W114.PositiveCheck

/-! Compose independently verified chunks of the zero-three certificate. -/
namespace MathFleet.W114.ZeroThree

abbrev StateValid (s : State) : Prop := Valid s.1 s.2.1 s.2.2.1 s.2.2.2

structure Accepted where
  state : State
  proof : StateValid state

theorem verifyChunk (s : State) (cuts : List Accepted) (cert : Cert)
    (checked : checkTree (cuts.map Accepted.state) s.1 s.2.1 s.2.2.1 s.2.2.2 cert = true) :
    StateValid s := by
  apply checkTree_sound (cuts := cuts.map Accepted.state) ?_ cert _ _ _ _ checked
  intro t ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact p.proof

end MathFleet.W114.ZeroThree

/-! Check a state-dependent stream of local witnesses and form a proof at the chunk root.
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
  if ordered then children.mergeSort (fun a b => Nat.ble a.1 b.1) else children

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

/-! Reconstruct local integer charges from a cutoff and the factors at a state.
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

private def collectUses (z H target lo : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → List ChargeUse → List ChargeUse
  | [], p, mask, _, count, acc =>
    if count = 0 then acc
    else
      let v := 2*p
      let lower := v * 2^((ceilQuot (z+1) v).log2)
      let q := firstUse H target (count*lo) 128 (if lower ≤ z then 2*lower else lower)
      if q = 0 then acc else ⟨q,mask,count⟩ :: acc
  | x::xs, p, mask, bit, count, acc =>
    let rest := collectUses z H target lo xs p mask (2*bit) count acc
    if H < 2*p*x-1 then rest
    else collectUses z H target lo xs (p*x) (mask+bit) (2*bit) (count+1) rest

private def totalAtMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, m => (if m%2=1 then x else 0) + totalAtMask xs (m/2)

private def raiseMask (amount : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs, m => (if m%2=1 then max amount x else x) :: raiseMask amount xs (m/2)

private def extremeIndex (largest : Bool) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ) → ℕ
  | [], _, _, best => (best.getD (0,0)).2
  | x::xs, mask, i, best =>
    let take := mask%2=1 && match best with
      | none => true
      | some (y,_) => if largest then y<x else x<y
    extremeIndex largest xs (mask/2) (i+1) (if take then some (x,i) else best)

private def increaseAt (amount : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, x::xs => x+amount :: xs
  | i+1, x::xs => x :: increaseAt amount i xs

private def applyUse (xs : List ℕ) (target mode : ℕ) (a : List ℕ) (use : ChargeUse) :
    List ℕ :=
  let paid := totalAtMask a use.mask
  if target ≤ paid*(use.q-1) then a
  else if mode = 0 then raiseMask (ceilQuot target ((use.q-1)*use.count)) a use.mask
  else
    let index := extremeIndex (mode == 3) xs use.mask 0 none
    increaseAt (ceilQuot target (use.q-1) - paid) index a

def recoverPrices (xs : List ℕ) (z H scale mode : ℕ) : List ℕ :=
  let target := 2*scale
  let lo := ceilQuot target (H-1)
  let floor := xs.map fun _ => lo
  if mode = 1 then floor
  else
    let uses := (collectUses z H target lo xs 1 0 1 0 []).mergeSort
      (fun a b => Nat.ble a.q b.q)
    uses.foldl (applyUse xs target mode) floor

/-- First candidate and sparse vector primitives shared by positive-three charge recovery. -/
abbrev firstCandidate := firstUse
abbrev maskTotal := totalAtMask
abbrev maskRaise := raiseMask
abbrev maskExtreme := extremeIndex
abbrev addPrice := increaseAt

end MathFleet.W114.ZeroThree

/-! State-dependent certificate for the zero-three descendants of 43 to 61. -/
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

/-! Complete finite assembly of the 43-case once the 47 subtree is supplied. -/
namespace MathFleet.W114.SmallForest

open MathFleet.W114.PositiveCheck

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

private theorem finish {l : ℕ} (s : Child) (p : Prices) (cs : List Child)
    (ok : rowCheck s.1 s.2.1 s.2.2.1 s.2.2.2 p cs = true) (ready : Ready l cs) :
    Fits (l+1) s := derive_of_checked ok ready.atMember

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

/-! Decode the Huffman cutoff stream and the sparse integer price exceptions for 43 to 47.
The decoder supplies numerical witnesses to a separate proof checker. -/
namespace MathFleet.W114.Stream47

open MathFleet.W114.ZeroThree

structure Book where
  counts : List ℕ
  symbols : Array ℕ

structure Packet where
  cut : String
  sparse : String
  sparseBytes : ℕ
  tagBook : Book
  maskBook : Book
  offsetBook : Book

structure Position where
  bit : ℕ
  byte : ℕ
  index : ℕ
  next : ℕ
  deriving DecidableEq

def endIndex : ℕ := 2^128

private def digit (s : String) (i : ℕ) : ℕ :=
  let v := ((s.toUTF8[i]?).getD 0).toNat
  if 65 ≤ v && v ≤ 90 then v-65
  else if 97 ≤ v && v ≤ 122 then v-71
  else if 48 ≤ v && v ≤ 57 then v+4
  else if v=43 then 62 else if v=47 then 63 else 0

private def packetByte (s : String) (offset : ℕ) : ℕ :=
  let p := 4*(offset/3)
  match offset%3 with
  | 0 => 4*digit s p + digit s (p+1)/16
  | 1 => 16*(digit s (p+1)%16) + digit s (p+2)/4
  | _ => 64*(digit s (p+2)%4) + digit s (p+3)

private def bitAt (s : String) (p : ℕ) : ℕ := digit s (p/6)/2^(5-p%6)%2

private def takeBits (s : String) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n+1, atBit, acc => takeBits s n (atBit+1) (2*acc+bitAt s atBit)

private def readSymbol (s : String) (book : Book) (p : ℕ) : ℕ × ℕ :=
  go book.counts p 0 0 0
where
  go : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | [], bit, _, _, _ => (0,bit)
    | count::rest, bit, prefix, first, start =>
      let code := 2*prefix + bitAt s bit
      if first ≤ code && code < first+count then
        ((book.symbols[start+code-first]?).getD 0,bit+1)
      else go rest (bit+1) code (2*(first+count)) (start+count)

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
    let (v,j) := if op%4=3 then
      let (mask,j) := varint read i
      let (ds,k) := readDeltas read length mask j
      (some ds,k)
    else (none,i)
    let (next,k) := if j≥packet.sparseBytes then (endIndex,j)
      else
        let (distance,k) := varint read j
        (p.next+1+distance,k)
    (⟨op%4, op/4, v⟩, ⟨p.bit,k,p.index+1,next⟩)

private def maskProd : List ℕ → ℕ → ℕ
  | [], _ => 1
  | f::fs, mask => (if mask%2=1 then f else 1) * maskProd fs (mask/2)

private def decodeZ (p : Packet) (b c prior H twice gap : ℕ) (xs : List ℕ) (bit : ℕ) :
    ℕ × ℕ :=
  let (tag,i) := readSymbol p.cut p.tagBook bit
  if tag=0 then (b+1,i)
  else if tag=1 then (H,i)
  else if tag=2 then (prior,i)
  else if tag=3 then
    let (mask,j) := readSymbol p.cut p.maskBook i
    let (offset,k) := readSymbol p.cut p.offsetBook j
    let width := if c=0 then 0 else c.log2+1
    let threes := takeBits p.cut width k 0
    let factor := 3^threes * maskProd (xs.mergeSort Nat.ble) mask
    let center := (ceilQuot twice (gap*factor)).log2+1
    let power := if offset%2=1 then center-(offset+1)/2 else center+offset/2
    (factor*2^power,k+width)
  else
    let (z,n) := varint (fun j => takeBits p.cut 8 (i+8*j) 0) 0
    (z,i+8*n)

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
  let (z,afterBit) := decodeZ packet b c parentZ H twice gap xs r.bit
  let floor := ceilQuot (2*scale) (H-1)
  let (rate,a) := match x.literal with
    | some ds =>
      let allPrices := ds.map (fun d => floor+d)
      let (rate,cs) := if c=0 then (floor,allPrices) else (allPrices.headD floor,allPrices.drop 1)
      let order := xs.mergeSort Nat.ble
      (rate,xs.map fun f => lookupPrice f floor order cs)
    | none =>
      let mode := if x.mode=0 then 0 else if x.mode=1 then 3 else 2
      if c=0 then (floor,recoverPrices xs z H scale mode) else positive xs c z H scale mode
  (⟨z,H,exponent z,scale,rate,a⟩,{r with bit := afterBit})

end MathFleet.W114.Stream47

/-! Recover the contribution of the remaining powers of three in streamed charge vectors. -/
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
  else if u.factors=0 then
    (a.1+ceilQuot (need-paid) u.threes,a.2)
  else
    let i := maskExtreme (mode==3) xs u.mask 0 none
    (a.1,addPrice (need-paid) i a.2)

def recoverWithThrees (xs : List ℕ) (c z H scale mode : ℕ) : ℕ × List ℕ :=
  let target := 2*scale
  let lo := ceilQuot target (H-1)
  let data := (List.range (c+1)).foldl
    (fun acc j => uses z H target lo j xs (3^j) 0 1 0 acc) []
  let ordered := data.mergeSort (fun a b => Nat.ble a.q b.q)
  ordered.foldl (raiseUsed xs target mode) (lo,xs.map fun _ => lo)

def row := rowWith recoverWithThrees

def zeroPolicy (packet : Packet) : Policy Position := fun s parent pos =>
  let (r,next) := row packet s.1 s.2.1 0 s.2.2.1 s.2.2.2 parent pos
  (⟨r.cutoff,r.horizon,r.denominator,r.numerators⟩,next)

end MathFleet.W114.Stream47

/-! Check a mixed positive-three/zero-three subtree with previously proved subtree
roots as boundaries. Readers resume at the recorded cursor after a boundary. -/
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

private def positiveJump (cuts : List PositiveCut) (s : Node) (p : Position) : Position :=
  ((cuts.find? (fun c => c.root == s)).map PositiveCut.after).getD p

def runZero (s : ZeroThree.State) (zs : List ZeroCut) (packet : Packet)
    (prior : ℕ) (p : Position) : Bool × Position :=
  checkPolicyWith true ((zeroCuts zs).map Accepted.state) (zeroPolicy packet) (zeroJump zs)
    s.1 s.2.1 s.2.2.1 s.2.2.2 prior p

theorem verifyZeroChunk (s : ZeroThree.State) (zs : List ZeroCut) (packet : Packet)
    (prior : ℕ) (p : Position) (ok : (runZero s zs packet prior p).1 = true) : StateValid s :=
  verifyOrderedChunk s (zeroCuts zs) (zeroPolicy packet) (zeroJump zs) prior p ok

private abbrev positivePrices (r : Charges) : PositiveCheck.Prices :=
  ⟨r.cutoff,r.horizon,r.exponent,r.denominator,r.rate,r.numerators⟩

def runMixed (zs : List ZeroCut) (ps : List PositiveCut) (packet : Packet) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → Position → Bool × Position
  | 0, _, _, _, _, _, p => (false,p)
  | l+1, b, c, D, xs, prior, p =>
    if c=0 then
      if xs.Nodup ∧ ∀ f ∈ xs, 1 < f ∧ f ≤ b then runZero (l+1,b,D,xs) zs packet prior p
      else (false,p)
    else if (Node.mk (l+1) b c D xs) ∈ ps.map PositiveCut.root then
      (true,positiveJump ps ⟨l+1,b,c,D,xs⟩ p)
    else if 2*(3^(c+1)*(∏ f ∈ xs.toFinset, f)) ≤ D then (true,p)
    else
      let (r,next) := row packet (l+1) b c D xs prior p
      let cs := PositiveCheck.children b c D xs r.cutoff
      if PositiveCheck.rowCheck b c D xs (positivePrices r) cs then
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
      by_cases hx : xs.Nodup ∧ ∀ f ∈ xs, 1 < f ∧ f ≤ b
      · exact derive_of_valid hx.1 hx.2 (verifyZeroChunk (l+1,b,D,xs) zs packet prior p
          (by simpa [runMixed,hx] using ok))
      · simp [runMixed,hx] at ok
    by_cases hc : Node.mk (l+1) b c D xs ∈ ps.map PositiveCut.root
    · obtain ⟨cut, _, heq⟩ := List.mem_map.mp hc
      have h : Goal (Node.mk (l+1) b c D xs) := heq ▸ cut.proof
      exact h
    by_cases ht : 2*(3^(c+1)*(∏ f ∈ xs.toFinset, f)) ≤ D
    · exact derive_terminal ht
    cases hr : row packet (l+1) b c D xs prior p with
    | mk r next =>
      let cs := PositiveCheck.children b c D xs r.cutoff
      cases hj : PositiveCheck.rowCheck b c D xs (positivePrices r) cs with
      | false =>
        change PositiveCheck.rowCheck b c D xs (positivePrices r)
          (PositiveCheck.children b c D xs r.cutoff) = false at hj
        simp [runMixed,hz,hc,ht,hr,hj] at ok
      | true =>
        let run := fun (t : PositiveCheck.Child) (reader : Position) =>
          runMixed zs ps packet l t.1 t.2.1 t.2.2.1 t.2.2.2 r.cutoff reader
        have pass : (checkChildren run cs next).1 = true := by
          change PositiveCheck.rowCheck b c D xs (positivePrices r)
            (PositiveCheck.children b c D xs r.cutoff) = true at hj
          simpa [runMixed,hz,hc,ht,hr,hj,run,cs] using ok
        apply PositiveCheck.derive_of_checked hj
        exact checkChildren_sound (check := run)
          (P := fun t => Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset)
          (fun t reader yes => ih _ _ _ _ _ _ yes) _ _ pass

theorem verifyMixedChunk (s : Node) (zs : List ZeroCut) (ps : List PositiveCut)
    (packet : Packet) (prior : ℕ) (p : Position)
    (ok : (runMixed zs ps packet s.level s.lower s.threes s.scale s.factors prior p).1 = true) :
    Goal s :=
  mixed_sound zs ps packet _ _ _ _ _ _ _ ok

end MathFleet.W114.Forest47

/-! Shared compact cutoff and price data for the 47 branch of TheBarLab's 43-case reduction. -/

namespace MathFleet.W114.Branch47Data

open MathFleet.W114.Stream47

def packet : Packet :=
  ⟨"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",65207,⟨[1,1,2],#[3,0,1,2]⟩,
   ⟨[0,0,4,5,3,3,2,4,4,4,4,5,1,5,5,5,10],#[2,4,8,16,0,1,3,32,64,5,9,128,6,17,256,10,33,7,12,18,65,11,20,34,129,24,36,66,512,13,19,68,257,14,21,35,40,130,132,22,25,48,72,136,26,37,258,513,1024,15,38,67,260,514,23,27,29,41,42,44,80,96,131,133]⟩,
   ⟨[1,1,1,1,1,1,0,2,3,1,1,1,1,2],#[2,0,4,1,3,6,8,10,5,12,14,16,18,22,20,24,26]⟩⟩

end MathFleet.W114.Branch47Data

/-! Topologically ordered local derivations for the 369516-state 47 branch. -/

namespace MathFleet.W114.Branch47Upper

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree
open MathFleet.W114.Branch47Data

private def factors : Array ℕ := #[127,43,131071,61,751,47,8191,5503,13,524287,103,1951,16381,12241,154591,151,1663,4831,607,823,6007,1048573,19423,262111,9661,1048447,6143,383,15607,191,487,19,15583,391711,6121,783421,4194271,31231,499423,13183,249727,499711,6152191,3061,26161,2473453,770047,1236727,155383,1213,524221,1531,1397761,2795521,3571,7995391,3301,210943,388111,97927,24481,26407,1685503,52201,58367,572311,257,761,911,1117,4111,20983,24571,33023,48767,190753,33548287,33554167,67108351,113,563,617,1523,2063,8221,15493,52321,106291,116537,251263,699007,1572607,2096893,6267367,1031,6091,28387,66047,79103,101293,115823,147073,263071,374783,405781,3135487,3995647,12535807,16777183,31,281,2927,4937,4943,9011,9887,9931,26573,39503,39551,50647,52813,58271,98047,116447,154723,167863,183487,195967,233083,283111,288383,366787,457087,500953,566911,783487,786431,1178641,1566847,1568767,1994623,2113471,2289247,3145721,3340927,3405823,6681511,8999383,13394431,14941951,25161727,127860223,200555743,257239111]

private def resolve (ids : List ℕ) : List ℕ :=
  ids.map fun i => (factors[i]?).getD 0

private def node (l c e : ℕ) (ids : List ℕ) : Node :=
  let xs := resolve ids
  ⟨l, xs.foldl max 0, c, 2^e, xs⟩

private def zeroState (l e : ℕ) (ids : List ℕ) : State :=
  let s := node l 0 e ids
  (s.level, s.lower, s.scale, s.factors)

private def z (l e : ℕ) (ids : List ℕ) (zs : List ZeroCut) (prior : ℕ) (p q : Position)
    (pass : (runZero (zeroState l e ids) zs packet prior p).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : ZeroCut :=
  ⟨⟨_, verifyZeroChunk _ zs packet prior p pass⟩, q⟩

private def m (l c e : ℕ) (ids : List ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (prior : ℕ) (p q : Position)
    (pass : (runMixed zs ps packet l (node l c e ids).lower c (2^e) (resolve ids) prior p).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : PositiveCut :=
  ⟨node l c e ids, verifyMixedChunk _ zs ps packet prior p pass, q⟩

private def v0 := z 39 45 [20,79,10,1,11] [] 8192 ⟨3548,186,765,791⟩ ⟨6372,250,1383,1408⟩
private def v1 := z 41 36 [30,79,10,5,1] [] 824 ⟨31,24,4,7⟩ ⟨2418,167,516,744⟩
private def v2 := z 37 76 [134,1,5,0,27,11,2] [] 770048 ⟨9851,432,2105,2112⟩ ⟨12107,513,2583,2583⟩
private def v3 := z 37 94 [9,39,31,1,5,0,27,11,2] [] 770048 ⟨12107,513,2583,2583⟩ ⟨15225,945,3227,3309⟩
private def v4 := z 38 75 [2,11,27,0,5,1,31,39] [v2,v3] 524288 ⟨6881,296,1482,1499⟩ ⟨15255,945,3235,3309⟩
private def v5 := z 39 54 [28,31,1,5,10,0,27] [] 26162 ⟨15653,947,3342,3342⟩ ⟨19260,1351,4122,4139⟩
private def v6 := z 33 123 [52,9,2,3,27,54,57,25] [] 2096894 ⟨26435,1648,5608,5859⟩ ⟨29287,1685,6212,6294⟩
private def v7 := z 35 115 [9,2,7,3,0,27,54,6,57] [v6] 1048448 ⟨24673,1600,5222,5363⟩ ⟨31158,1758,6621,7001⟩
private def v8 := z 32 123 [140,54,0,10,3,7,2,50,21] [] 7313408 ⟨39863,2084,8496,8496⟩ ⟨42623,2163,9117,9155⟩
private def v9 := z 32 112 [53,9,54,27,10,3,2,50] [] 4194272 ⟨46721,2356,10011,10130⟩ ⟨49168,2411,10557,10608⟩
private def v10 := z 33 111 [52,50,2,3,10,27,54,9] [v9] 2942504 ⟨43893,2227,9390,9390⟩ ⟨49231,2411,10570,10608⟩
private def v11 := z 35 97 [133,2,7,3,10,0,27,23] [] 524288 ⟨31624,1758,6717,7001⟩ ⟨34843,1816,7412,7413⟩
private def v12 := z 35 103 [41,2,7,10,0,27,54,23] [] 524288 ⟨34843,1816,7412,7413⟩ ⟨38483,1932,8187,8187⟩
private def v13 := z 36 96 [57,6,54,27,0,3,7,2] [v7] 524288 ⟨21833,1525,4634,4701⟩ ⟨31211,1758,6634,7001⟩
private def v14 := z 36 90 [23,54,27,0,10,3,7,2] [v11,v12,v8,v10] 524288 ⟨31211,1758,6634,7001⟩ ⟨49699,2490,10669,10817⟩
private def v15 := z 37 76 [123,7,3,10,0,54,6] [] 457088 ⟨19377,1372,4145,4181⟩ ⟨21825,1525,4633,4701⟩
private def v16 := z 40 48 [54,27,0,10,3,1] [v15,v13,v14] 8192 ⟨19354,1372,4142,4181⟩ ⟨52857,2554,11332,11332⟩
private def v17 := z 40 44 [31,1,5,10,30,82] [] 5504 ⟨55015,2650,11786,11843⟩ ⟨57940,2818,12432,12454⟩
private def v18 := z 40 44 [19,80,0,3,1,31] [] 2252 ⟨58095,2852,12468,12468⟩ ⟨61342,2984,13174,13277⟩
private def v19 := m 34 1 112 [0,20,22,2,41,9,135] [] [] 1237442 ⟨76424,3748,16445,16464⟩ ⟨77943,3872,16775,16775⟩
private def v20 := m 34 1 106 [1,10,0,20,22,2,41,21] [] [] 1237442 ⟨79674,3959,17137,17138⟩ ⟨82429,4130,17741,17769⟩
private def v21 := m 36 1 84 [1,3,0,20,22,2,57] [] [] 699008 ⟨71051,3463,15266,15266⟩ ⟨72819,3517,15660,15729⟩
private def v22 := z 36 84 [1,10,0,20,22,2,103] [] 699008 ⟨74583,3661,16039,16045⟩ ⟨76155,3748,16387,16464⟩
private def v23 := m 36 1 86 [1,10,0,20,22,2,41] [] [v19,v20] 699008 ⟨76155,3748,16387,16464⟩ ⟨82738,4153,17811,17811⟩
private def v24 := m 36 1 92 [1,3,10,0,20,22,2,9] [] [] 699008 ⟨82738,4153,17811,17811⟩ ⟨85194,4304,18357,18358⟩
private def v25 := m 37 1 73 [1,3,10,0,20,22,2] [v22] [v21,v23,v24] 499712 ⟨70905,3436,15232,15232⟩ ⟨85216,4323,18364,18393⟩
private def v26 := m 37 1 59 [1,3,10,0,20,48] [] [] 499712 ⟨85732,4341,18472,18491⟩ ⟨87638,4537,18879,18911⟩
private def v27 := m 37 1 53 [1,3,18,20,86] [] [] 144168 ⟨89535,4950,19317,19317⟩ ⟨92041,5226,19877,19893⟩
private def v28 := m 38 1 56 [1,3,10,0,20,22] [] [v25,v26] 58272 ⟨69764,3415,15000,15000⟩ ⟨87905,4676,18945,19046⟩
private def v29 := m 38 1 54 [10,0,18,20,71] [] [] 58272 ⟨87905,4676,18945,19046⟩ ⟨89281,4898,19261,19261⟩
private def v30 := z 31 129 [77,1,10,0,4,26,48,21,55] [] 100646912 ⟨96892,5497,20936,20957⟩ ⟨100340,5625,21669,21753⟩
private def v31 := z 33 109 [36,1,3,10,0,4,26,48,21] [v30] 11184128 ⟨95666,5392,20664,20665⟩ ⟨102036,5678,22056,22102⟩
private def v32 := z 33 117 [42,2,1,3,10,0,26,48,21] [] 11184128 ⟨102590,5682,22177,22182⟩ ⟨105467,5775,22802,22805⟩
private def v33 := z 36 84 [48,26,4,0,10,3,1,2] [v31,v32] 524288 ⟨94602,5385,20429,20431⟩ ⟨107041,5842,23137,23222⟩
private def v34 := z 32 119 [42,21,2,18,3,1,86,91] [] 7995392 ⟨115732,6199,25036,25061⟩ ⟨119369,6217,25829,25903⟩
private def v35 := z 37 61 [86,1,3,18,4,26] [v34] 131072 ⟨114341,6178,24738,24806⟩ ⟨121552,6227,26309,26345⟩
private def v36 := z 38 64 [22,26,4,0,10,3,1] [v33] 52202 ⟨94479,5385,20400,20431⟩ ⟨110457,5999,23870,23992⟩
private def v37 := z 38 61 [72,4,18,0,10,3,1] [] 52202 ⟨111276,6003,24057,24065⟩ ⟨113411,6110,24530,24537⟩
private def v38 := m 33 1 111 [3,0,4,39,63,2,23,21] [] [] 4194272 ⟨132690,7064,28683,28730⟩ ⟨136041,7328,29415,29491⟩
private def v39 := z 35 93 [3,0,6,39,63,2,131] [] 524288 ⟨136585,7435,29539,29701⟩ ⟨137871,7455,29823,29842⟩
private def v40 := z 35 97 [0,4,6,39,63,2,103] [] 524288 ⟨139090,7505,30084,30118⟩ ⟨140392,7541,30376,30377⟩
private def v41 := m 35 1 99 [0,4,6,39,63,2,41] [] [] 524288 ⟨140392,7541,30376,30377⟩ ⟨143282,7831,30985,30993⟩
private def v42 := m 36 1 86 [3,0,4,6,39,63,2] [v39,v40] [v38,v41] 499712 ⟨131264,6910,28371,28371⟩ ⟨143404,7898,31012,31018⟩
private def v43 := z 35 92 [129,1,3,0,4,6,39,2] [] 524288 ⟨144484,7959,31246,31321⟩ ⟨148252,8201,32052,32210⟩
private def v44 := m 37 1 77 [1,0,18,4,6,39,37] [] [] 208808 ⟨125776,6588,27216,27318⟩ ⟨127169,6720,27516,27552⟩
private def v45 := z 37 75 [1,3,18,4,6,39,74] [] 208808 ⟨128344,6724,27764,27764⟩ ⟨131033,6897,28324,28348⟩
private def v46 := z 37 73 [1,3,0,4,6,39,122] [v43] 208808 ⟨143977,7933,31139,31148⟩ ⟨150818,8367,32622,32766⟩
private def v47 := m 31 1 137 [18,12,9,36,42,55,148] [] [] 33548288 ⟨167100,9767,36201,36219⟩ ⟨169852,10306,36816,36827⟩
private def v48 := m 31 1 143 [1,18,12,9,36,42,55,149] [] [] 33548288 ⟨170372,10378,36920,36922⟩ ⟨173036,11054,37511,37525⟩
private def v49 := m 32 1 134 [1,18,12,44,9,36,42,55] [] [v47,v48] 26998152 ⟨166320,9748,36021,36030⟩ ⟨174275,11359,37790,37841⟩
private def v50 := m 33 1 117 [1,3,18,12,44,9,36,42] [] [v49] 13394432 ⟨165940,9748,35949,36030⟩ ⟨176499,11673,38286,38342⟩
private def v51 := z 34 100 [1,3,18,4,12,44,2,144] [] 9228288 ⟨160041,9111,34625,34663⟩ ⟨162375,9198,35147,35210⟩
private def v52 := m 34 1 106 [3,4,12,44,2,9,145] [] [] 9228288 ⟨162375,9198,35147,35210⟩ ⟨164888,9724,35703,35742⟩
private def v53 := m 34 1 104 [1,3,18,4,12,44,9,36] [] [v50] 9228288 ⟨165023,9724,35733,35742⟩ ⟨177686,11736,38553,38714⟩
private def v54 := m 35 1 93 [1,18,4,12,44,2,41] [] [] 1099464 ⟨156192,8762,33810,33826⟩ ⟨158937,9084,34397,34498⟩
private def v55 := m 35 1 89 [1,10,18,12,37,2,75] [] [] 618824 ⟨183351,11981,39817,39833⟩ ⟨184824,12133,40134,40288⟩
private def v56 := m 35 1 99 [1,0,18,4,12,37,2,57] [] [] 618824 ⟨185769,12236,40349,40349⟩ ⟨188053,12430,40841,40925⟩
private def v57 := m 36 1 88 [1,10,0,18,4,12,37,2] [] [v55,v56] 393144 ⟨182868,11952,39724,39724⟩ ⟨190058,12533,41275,41304⟩
private def v58 := z 28 158 [77,21,41,12,18,0,57,142,42] [] 63963008 ⟨192901,12722,41915,41918⟩ ⟨195463,12921,42442,42604⟩
private def v59 := m 37 1 63 [1,3,18,4,12,44] [v51] [v54,v52,v53] 131072 ⟨156143,8708,33800,33800⟩ ⟨179883,11766,39044,39051⟩
private def v60 := z 37 63 [3,0,18,4,12,117] [] 131072 ⟨179883,11766,39044,39051⟩ ⟨182630,11929,39672,39672⟩
private def v61 := z 37 70 [3,10,0,18,4,12,73] [v58] 131072 ⟨190397,12644,41365,41369⟩ ⟨196124,12921,42581,42604⟩
private def v62 := m 36 1 72 [10,0,4,6,22,126] [] [] 524288 ⟨200819,13533,43615,43627⟩ ⟨202193,13632,43912,43915⟩
private def v63 := z 33 111 [25,2,88,44,4,3,1,9] [] 1864592 ⟨205343,13876,44587,44587⟩ ⟨208226,13903,45174,45199⟩
private def v64 := m 34 1 92 [1,3,4,44,2,48,23] [] [] 786432 ⟨210837,14010,45738,45739⟩ ⟨212693,14270,46149,46215⟩
private def v65 := m 34 1 100 [1,4,6,44,2,48,41] [] [] 786432 ⟨214201,14275,46474,46474⟩ ⟨217261,14747,47108,47111⟩
private def v66 := m 34 1 106 [1,3,4,6,44,2,48,9] [] [] 786432 ⟨217261,14747,47108,47111⟩ ⟨219183,14888,47515,47603⟩
private def v67 := m 35 1 89 [1,3,4,22,44,2,23] [] [] 524288 ⟨219498,14888,47587,47603⟩ ⟨222841,14941,48308,48418⟩
private def v68 := z 36 68 [1,3,4,6,44,88] [v63] 313932 ⟨204729,13854,44458,44512⟩ ⟨210140,14004,45586,45600⟩
private def v69 := m 36 1 84 [1,3,4,6,22,44,2] [] [v64,v65,v66,v67] 313932 ⟨210140,14004,45586,45600⟩ ⟨223008,14941,48345,48418⟩
private def v70 := z 32 117 [36,9,87,22,4,0,3,25] [] 7995392 ⟨226819,15106,49197,49220⟩ ⟨228706,15185,49600,49840⟩
private def v71 := z 33 106 [21,2,3,0,4,6,22,87] [] 3401312 ⟨228920,15185,49648,49840⟩ ⟨232517,15237,50442,50553⟩
private def v72 := z 35 86 [2,3,0,4,6,22,87] [v70,v71] 499712 ⟨223699,14981,48500,48538⟩ ⟨232536,15237,50446,50553⟩
private def v73 := z 34 105 [23,1,0,4,22,37,98,2] [] 699008 ⟨235141,15263,51009,51012⟩ ⟨238345,15520,51679,51694⟩
private def v74 := m 33 1 111 [1,0,4,37,2,48,57,23] [] [] 699008 ⟨244754,15865,53029,53029⟩ ⟨247683,16155,53645,53847⟩
private def v75 := m 34 1 100 [1,10,0,4,37,2,48,23] [] [] 524288 ⟨249036,16222,53930,53955⟩ ⟨250647,16388,54291,54302⟩
private def v76 := m 35 1 95 [1,10,0,4,6,37,2,48] [] [v74,v75] 374772 ⟨242865,15603,52617,52617⟩ ⟨250824,16502,54330,54348⟩
private def v77 := z 36 83 [1,0,4,6,22,37,98] [v73] 210944 ⟨235049,15261,50992,50995⟩ ⟨239408,15528,51907,52099⟩
private def v78 := z 36 76 [1,10,0,4,6,37,88] [] 210944 ⟨239408,15528,51907,52099⟩ ⟨242205,15579,52477,52497⟩
private def v79 := m 37 1 69 [10,0,4,6,22,71] [] [v62] 131072 ⟨198707,13290,43148,43177⟩ ⟨202874,13717,44063,44064⟩
private def v80 := m 37 1 67 [1,3,4,6,22,44] [v68] [v69] 131072 ⟨202874,13717,44063,44064⟩ ⟨223566,14981,48474,48538⟩
private def v81 := m 37 1 75 [1,10,0,4,6,22,37] [v77,v78] [v76] 131072 ⟨234262,15240,50824,50824⟩ ⟨252389,17050,54698,54755⟩
private def v82 := z 37 74 [3,10,0,4,6,22,73] [] 131072 ⟨252389,17050,54698,54755⟩ ⟨255046,17060,55257,55318⟩
private def v83 := z 38 66 [1,3,0,18,4,6,115] [] 52202 ⟨122185,6270,26437,26438⟩ ⟨125768,6567,27215,27215⟩
private def v84 := m 38 1 68 [1,3,0,18,4,6,39] [v45,v46] [v44,v42] 52202 ⟨125768,6567,27215,27215⟩ ⟨152740,8618,33048,33059⟩
private def v85 := m 38 1 62 [1,10,18,4,6,85] [] [] 52202 ⟨152740,8618,33048,33059⟩ ⟨155697,8676,33705,33737⟩
private def v86 := m 38 1 62 [1,3,10,0,18,4,12] [v60,v61] [v59,v57] 52202 ⟨155841,8676,33736,33737⟩ ⟨198698,13260,43147,43147⟩
private def v87 := m 38 1 66 [1,3,10,0,4,6,22] [v72,v82] [v79,v80,v81] 52202 ⟨198698,13260,43147,43147⟩ ⟨256525,17195,55576,55577⟩
private def v88 := m 38 1 62 [1,3,18,4,6,44] [] [] 52202 ⟨257745,17334,55854,55882⟩ ⟨261008,17706,56592,56956⟩
private def v89 := z 39 52 [1,3,0,18,4,113] [] 19424 ⟨64399,3018,13822,13901⟩ ⟨66322,3050,14244,14295⟩
private def v90 := m 39 1 55 [3,10,0,18,4,7] [] [] 19424 ⟨66322,3050,14244,14295⟩ ⟨69590,3382,14960,14960⟩
private def v91 := m 39 1 51 [1,3,10,0,18,20] [] [v28,v29,v27] 19424 ⟨69590,3382,14960,14960⟩ ⟨94135,5383,20328,20395⟩
private def v92 := z 39 59 [1,3,10,0,18,4,26] [v36,v37,v35] 19424 ⟨94135,5383,20328,20395⟩ ⟨121719,6227,26342,26345⟩
private def v93 := z 39 50 [1,3,10,0,18,114] [] 19424 ⟨261134,17706,56621,56956⟩ ⟨262970,17710,57009,57037⟩
private def v94 := z 35 92 [57,22,67,3,5,1,12,2] [] 566912 ⟨266538,17938,57766,57819⟩ ⟨269056,17986,58323,58329⟩
private def v95 := z 38 59 [12,1,5,3,10,18,67] [v94] 31232 ⟨265035,17904,57446,57449⟩ ⟨270517,18010,58648,58775⟩
private def v96 := m 33 1 133 [0,18,19,7,37,2,9,46,25] [] [] 4194272 ⟨279076,18563,60468,60480⟩ ⟨281337,18837,60964,60964⟩
private def v97 := m 33 1 120 [5,18,19,37,2,9,25,52] [] [] 2096894 ⟨285453,19329,61815,61815⟩ ⟨287744,19733,62319,62319⟩
private def v98 := m 34 1 126 [0,18,19,7,6,37,2,9,46] [] [v96] 1685504 ⟨278462,18536,60332,60359⟩ ⟨282650,19088,61273,61279⟩
private def v99 := z 34 130 [5,0,18,19,7,6,37,2,9,137] [] 1685504 ⟨282721,19110,61286,61295⟩ ⟨284216,19201,61548,61548⟩
private def v100 := m 34 1 119 [5,0,18,19,7,37,2,9,25] [] [v97] 1685504 ⟨284216,19201,61548,61548⟩ ⟨288107,19878,62406,62406⟩
private def v101 := m 35 1 112 [5,0,18,19,7,6,37,2,9] [v99] [v98,v100] 1369392 ⟨277593,18480,60137,60163⟩ ⟨289627,20254,62747,62855⟩
private def v102 := m 36 1 93 [5,0,18,19,7,6,37,2] [] [v101] 524288 ⟨276795,18397,59983,59984⟩ ⟨290844,20430,63005,63024⟩
private def v103 := m 37 1 76 [5,0,18,19,7,6,37] [] [v102] 132072 ⟨276786,18397,59982,59984⟩ ⟨293410,20554,63504,63727⟩
private def v104 := z 37 71 [5,3,0,18,7,6,118] [] 132072 ⟨294416,20554,63719,63727⟩ ⟨296511,20600,64170,64190⟩
private def v105 := m 38 1 67 [5,3,0,18,19,7,6] [v104] [v103] 19752 ⟨276779,18373,59981,59981⟩ ⟨298324,20657,64549,64549⟩
private def v106 := z 35 96 [108,12,1,5,3,0,18,19,26] [] 33548288 ⟨302698,21072,65465,65465⟩ ⟨304519,21367,65832,65832⟩
private def v107 := z 36 85 [41,26,19,18,0,5,1,12] [] 3079628 ⟨298673,20721,64623,64626⟩ ⟨300778,20877,65056,65101⟩
private def v108 := z 36 91 [9,26,19,18,0,3,5,1,12] [v106] 3079628 ⟨300778,20877,65056,65101⟩ ⟨305029,21539,65931,65952⟩
private def v109 := z 34 115 [55,2,26,19,0,5,1,22,23] [] 33292034 ⟨307877,21762,66551,66556⟩ ⟨310154,21919,67037,67077⟩
private def v110 := z 33 137 [151,41,22,1,5,0,19,6,2,9] [] 93945668 ⟨313975,22135,67873,67881⟩ ⟨315773,22325,68246,68320⟩
private def v111 := z 34 125 [9,2,6,26,19,0,5,1,22,41] [v110] 2069504 ⟨313958,22111,67872,67872⟩ ⟨319332,22551,68974,68981⟩
private def v112 := z 34 120 [46,2,6,26,19,0,1,22,41] [] 2069504 ⟨319353,22551,68979,68981⟩ ⟨322047,22673,69559,69872⟩
private def v113 := z 33 137 [62,9,22,1,3,0,26,6,2,46] [] 6681512 ⟨325137,22819,70241,70262⟩ ⟨328229,22967,70902,70921⟩
private def v114 := z 31 146 [78,21,22,1,5,0,19,26,25,55] [] 214059008 ⟨332138,23139,71741,71743⟩ ⟨334497,23304,72264,72380⟩
private def v115 := z 32 123 [147,25,2,26,19,0,3,5,21] [] 31981568 ⟨329565,23053,71186,71197⟩ ⟨331596,23131,71630,71635⟩
private def v116 := z 32 137 [55,25,2,26,19,0,5,1,22,21] [v114] 31981568 ⟨331596,23131,71630,71635⟩ ⟨335984,23311,72608,72645⟩
private def v117 := z 29 157 [77,55,91,22,1,5,0,19,25,108] [] 58424384 ⟨340031,23467,73485,73618⟩ ⟨343764,23501,74260,74271⟩
private def v118 := z 32 131 [92,2,26,0,3,5,1,22,9,62] [] 11184128 ⟨345072,23571,74549,74549⟩ ⟨347669,23778,75091,75241⟩
private def v119 := z 32 135 [36,25,26,0,3,5,1,22,9,62] [] 11184128 ⟨348322,23778,75235,75241⟩ ⟨351082,23868,75846,75863⟩
private def v120 := z 33 120 [21,22,1,5,3,0,19,26,2,25] [v115,v116] 4194272 ⟨329558,23053,71185,71197⟩ ⟨337534,23417,72948,72959⟩
private def v121 := z 33 130 [62,9,22,1,5,3,0,26,2,25] [v118,v119] 4194272 ⟨344302,23550,74377,74548⟩ ⟨351298,23899,75894,75896⟩
private def v122 := z 33 120 [92,9,22,1,5,3,0,19,26,2] [] 4194272 ⟨351864,23921,76026,76036⟩ ⟨353749,24096,76435,76437⟩
private def v123 := z 32 129 [36,21,6,26,0,3,5,1,22,62] [] 9239072 ⟨358623,24449,77471,77471⟩ ⟨361098,24585,78010,78018⟩
private def v124 := z 33 121 [91,22,1,5,3,0,19,6,2,21] [] 4194272 ⟨354648,24219,76624,76744⟩ ⟨356949,24399,77092,77134⟩
private def v125 := z 34 119 [25,2,26,19,0,3,5,1,22,9] [v120,v117,v121,v122] 2069504 ⟨329549,23024,71184,71184⟩ ⟨353795,24140,76447,76459⟩
private def v126 := z 34 113 [21,2,6,26,19,0,3,5,1,22] [v124,v123] 2069504 ⟨353795,24140,76447,76459⟩ ⟨361320,24659,78061,78064⟩
private def v127 := z 35 96 [130,22,5,3,0,26,6,2] [] 1572608 ⟨311336,21969,67298,67341⟩ ⟨313520,22085,67775,67819⟩
private def v128 := z 35 106 [41,22,1,5,0,19,26,6,2] [v111,v112] 1572608 ⟨313950,22111,67871,67872⟩ ⟨323985,22728,69994,70006⟩
private def v129 := z 35 112 [9,22,1,5,3,0,19,26,6,2] [v113,v125,v126] 1572608 ⟨323985,22728,69994,70006⟩ ⟨361702,24769,78139,78144⟩
private def v130 := z 35 107 [46,22,1,3,0,19,26,6,2] [] 1572608 ⟨362423,24839,78293,78383⟩ ⟨364427,24971,78718,78773⟩
private def v131 := z 35 98 [9,1,5,3,0,19,26,6,48] [] 1048448 ⟨368036,25188,79497,79537⟩ ⟨371060,25359,80150,80186⟩
private def v132 := z 36 93 [2,6,26,19,0,3,5,1,22] [v109,v127,v128,v129,v130] 524288 ⟨307304,21734,66445,66446⟩ ⟨364736,24994,78788,78789⟩
private def v133 := z 36 79 [48,6,26,19,0,3,5,1] [v131] 524288 ⟨366097,25117,79089,79091⟩ ⟨371212,25361,80187,80209⟩
private def v134 := z 36 81 [23,26,19,0,3,5,1,22] [] 524288 ⟨372088,25466,80382,80570⟩ ⟨374570,25604,80933,80968⟩
private def v135 := z 35 92 [125,72,1,3,0,18,6,2] [] 524288 ⟨377375,25799,81536,81559⟩ ⟨380671,26034,82215,82308⟩
private def v136 := z 35 96 [127,72,1,0,18,19,6,2] [] 524288 ⟨380671,26034,82215,82308⟩ ⟨383743,26186,82897,82960⟩
private def v137 := z 36 90 [2,6,19,18,0,3,5,1,72] [v135,v136] 283112 ⟨377367,25799,81535,81559⟩ ⟨386453,26323,83497,83583⟩
private def v138 := z 37 72 [12,1,5,3,0,18,19,26] [v107,v108] 52202 ⟨298565,20721,64605,64626⟩ ⟨307296,21734,66444,66446⟩
private def v139 := z 37 76 [22,1,5,3,0,19,26,6] [v132,v133,v134] 52202 ⟨307296,21734,66444,66446⟩ ⟨374830,25649,80987,81054⟩
private def v140 := z 37 74 [71,5,0,18,19,26,6] [] 52202 ⟨374830,25649,80987,81054⟩ ⟨376720,25787,81400,81411⟩
private def v141 := z 39 48 [1,5,3,0,18,112] [] 15494 ⟨271421,18034,58841,58842⟩ ⟨274933,18194,59588,59588⟩
private def v142 := m 39 1 54 [5,3,0,18,19,7] [] [v105] 15494 ⟨274933,18194,59588,59588⟩ ⟨298550,20721,64603,64626⟩
private def v143 := z 39 58 [1,5,3,0,18,19,26] [v138,v139,v140,v137] 15494 ⟨298550,20721,64603,64626⟩ ⟨388896,26434,84054,84054⟩
private def v144 := z 36 75 [1,5,0,11,6,39,124] [] 262112 ⟨400236,27339,86560,86563⟩ ⟨402436,27553,87044,87072⟩
private def v145 := m 36 1 87 [1,5,0,49,11,6,39,2] [] [] 262112 ⟨402556,27553,87072,87072⟩ ⟨405650,28028,87767,87768⟩
private def v146 := z 36 74 [5,10,0,49,6,28,73] [] 210944 ⟨406148,28150,87879,87882⟩ ⟨408304,28271,88300,88305⟩
private def v147 := z 36 73 [1,5,0,49,6,28,119] [] 210944 ⟨408304,28271,88300,88305⟩ ⟨410490,28348,88770,88789⟩
private def v148 := z 36 73 [1,5,10,49,6,28,74] [] 210944 ⟨410490,28348,88770,88789⟩ ⟨412583,28362,89235,89575⟩
private def v149 := z 36 72 [5,10,0,49,11,12,73] [] 144384 ⟨415510,28751,89875,89879⟩ ⟨418676,28831,90549,90594⟩
private def v150 := m 37 1 70 [1,5,0,49,11,6,39] [v144] [v145] 33024 ⟨398356,27227,86150,86150⟩ ⟨405817,28091,87807,87811⟩
private def v151 := m 37 1 66 [1,5,10,0,49,6,28] [v146,v147,v148] [] 33024 ⟨405817,28091,87807,87811⟩ ⟨414426,28508,89632,89695⟩
private def v152 := m 37 1 64 [1,5,10,0,49,11,12] [v149] [] 33024 ⟨414426,28508,89632,89695⟩ ⟨419517,28928,90735,90768⟩
private def v153 := m 37 1 64 [1,5,49,11,6,44] [] [] 33024 ⟨420572,28980,90968,90968⟩ ⟨423818,29009,91682,91686⟩
private def v154 := m 38 1 63 [1,5,10,0,49,11,6] [] [v150,v151,v152,v153] 15608 ⟨397267,27118,85925,85925⟩ ⟨423822,29009,91684,91686⟩
private def v155 := z 37 63 [12,5,3,10,0,49,83] [] 26162 ⟨424264,29032,91782,91933⟩ ⟨427658,29075,92501,92589⟩
private def v156 := m 39 1 50 [1,5,10,0,49,11] [] [v154] 6144 ⟨393970,26957,85195,85195⟩ ⟨423907,29032,91703,91933⟩
private def v157 := z 38 53 [95,1,5,10,18,11] [] 13184 ⟨431598,29180,93328,93884⟩ ⟨434248,29182,93912,93919⟩
private def v158 := m 40 1 48 [1,3,10,0,18,4] [v89,v92,v83,v93] [v90,v91,v84,v85,v86,v87,v88] 2928 ⟨64393,2994,13821,13821⟩ ⟨263337,17859,57094,57103⟩
private def v159 := z 40 45 [1,5,3,10,18,67] [v95] 2928 ⟨263337,17859,57094,57103⟩ ⟨271128,18010,58775,58775⟩
private def v160 := m 40 1 47 [1,5,3,0,18,19] [v141,v143] [v142] 2928 ⟨271128,18010,58775,58775⟩ ⟨391347,26845,84617,84619⟩
private def v161 := z 40 47 [5,3,10,0,18,94] [] 2928 ⟨391347,26845,84617,84619⟩ ⟨393732,26909,85145,85145⟩
private def v162 := z 40 46 [1,5,3,10,18,82] [v157] 2928 ⟨429040,29086,92791,92799⟩ ⟨434622,29208,93992,94001⟩
private def v163 := z 38 58 [85,4,81,1,31,6] [] 28538 ⟨436492,29308,94414,94415⟩ ⟨439099,29369,94992,94995⟩
private def v164 := z 36 78 [40,74,6,19,4,1,31] [] 524288 ⟨445941,29722,96463,96580⟩ ⟨447153,29769,96746,96746⟩
private def v165 := z 31 139 [150,21,1,0,19,11,2,25,42] [] 33292034 ⟨454977,30314,98439,98447⟩ ⟨458620,30596,99165,99189⟩
private def v166 := z 33 118 [21,1,0,4,19,11,64,2,25] [v165] 4194272 ⟨452686,30099,97938,97946⟩ ⟨458739,30621,99194,99202⟩
private def v167 := z 33 128 [62,9,1,0,4,11,64,2,25] [] 4194272 ⟨459969,30632,99459,99505⟩ ⟨462242,30660,99927,99927⟩
private def v168 := z 34 117 [25,2,64,11,19,4,0,1,9] [v166,v167] 1685504 ⟨452678,30099,97937,97946⟩ ⟨463131,30738,100116,100123⟩
private def v169 := z 35 96 [23,1,0,4,19,11,64,2] [] 1048448 ⟨448976,29932,97154,97159⟩ ⟨451501,30099,97683,97946⟩
private def v170 := z 36 91 [2,64,6,11,19,4,0,1] [v169,v168] 524288 ⟨448826,29932,97122,97159⟩ ⟨464685,30832,100451,100530⟩
private def v171 := z 34 114 [9,2,97,11,19,4,0,31,23] [] 1685504 ⟨467678,30959,101124,101129⟩ ⟨471038,31146,101849,102151⟩
private def v172 := z 35 92 [40,1,4,19,6,100,2] [] 463292 ⟨471871,31146,102041,102151⟩ ⟨475005,31158,102747,102828⟩
private def v173 := z 37 71 [31,1,4,19,11,6,74] [v164] 262112 ⟨444835,29650,96235,96237⟩ ⟨448818,29932,97121,97159⟩
private def v174 := z 37 73 [31,0,4,19,11,6,97] [v171] 262112 ⟨466056,30912,100771,100869⟩ ⟨471862,31146,102039,102151⟩
private def v175 := z 37 68 [1,4,19,11,6,100] [v172] 262112 ⟨471862,31146,102039,102151⟩ ⟨477702,31191,103311,103368⟩
private def v176 := m 37 1 81 [31,1,0,4,19,11,6,2] [] [] 262112 ⟨477955,31191,103368,103368⟩ ⟨481097,31952,104077,104079⟩
private def v177 := m 38 1 64 [31,1,0,4,19,11,6] [v173,v170,v174,v175] [v176] 28538 ⟨443648,29520,95983,95983⟩ ⟨481307,32141,104126,104154⟩
private def v178 := z 39 50 [31,3,0,4,19,83] [] 8192 ⟨482011,32205,104285,104302⟩ ⟨484173,32260,104772,104936⟩
private def v179 := z 39 50 [31,1,0,4,19,111] [] 8192 ⟨484173,32260,104772,104936⟩ ⟨487253,32466,105437,105441⟩
private def v180 := z 36 69 [12,1,10,0,4,68,28] [] 26162 ⟨492124,32817,106498,106686⟩ ⟨494875,32900,107080,107400⟩
private def v181 := z 37 72 [39,11,68,4,0,1,6] [] 16382 ⟨489717,32579,105972,106003⟩ ⟨492115,32817,106497,106686⟩
private def v182 := z 39 52 [11,68,4,0,10,1] [v181,v180] 6008 ⟨488842,32576,105788,105849⟩ ⟨497079,32903,107569,107607⟩
private def v183 := z 37 67 [6,11,94,0,10,31,20] [] 15608 ⟨498569,32952,107889,107891⟩ ⟨502124,33033,108670,108835⟩
private def v184 := z 34 76 [12,95,7,31,10,11,20] [] 16382 ⟨504241,33128,109116,109119⟩ ⟨506707,33146,109657,109668⟩
private def v185 := z 40 44 [31,1,3,10,4,67] [] 2064 ⟨440797,29416,95361,95368⟩ ⟨443158,29444,95877,95925⟩
private def v186 := m 40 1 46 [31,1,3,0,4,19] [v178,v179] [v177] 2064 ⟨443158,29444,95877,95925⟩ ⟨488837,32576,105787,105849⟩
private def v187 := z 40 45 [31,1,3,10,4,82] [v184] 2064 ⟨502324,33033,108716,108835⟩ ⟨506942,33148,109708,109754⟩
private def v188 := z 40 46 [1,5,3,0,19,68] [] 1952 ⟨507158,33168,109755,109755⟩ ⟨510584,33182,110440,110825⟩
private def v189 := m 41 1 42 [31,1,5,10,0,30] [v17] [] 1524 ⟨52904,2558,11346,11388⟩ ⟨58088,2852,12467,12468⟩
private def v190 := z 41 41 [31,1,3,10,0,80] [v18] 1524 ⟨58088,2852,12467,12468⟩ ⟨64387,2994,13820,13821⟩
private def v191 := m 41 1 44 [1,5,3,10,0,18] [v159,v161,v155,v162] [v158,v160,v156] 1524 ⟨64387,2994,13820,13821⟩ ⟨434687,29227,94008,94009⟩
private def v192 := z 41 40 [31,1,5,3,0,81] [v163] 1524 ⟨434687,29227,94008,94009⟩ ⟨440791,29395,95360,95360⟩
private def v193 := m 41 1 43 [31,1,3,10,0,4] [v185,v182,v183,v187] [v186] 1524 ⟨440791,29395,95360,95360⟩ ⟨507037,33148,109731,109754⟩
private def v194 := z 37 55 [12,5,3,10,15,84] [] 31232 ⟨514890,33333,111332,111335⟩ ⟨518180,33410,112058,112318⟩
private def v195 := z 39 53 [6,5,3,10,15,70] [v194] 13184 ⟨512991,33186,110951,110986⟩ ⟨519679,33415,112386,112571⟩
private def v196 := z 33 115 [25,14,1,3,10,27,20,2,9] [] 4216064 ⟨527230,33730,113944,113998⟩ ⟨529109,33779,114346,114409⟩
private def v197 := z 33 109 [21,14,6,1,3,10,27,20,2] [] 4216064 ⟨529109,33779,114346,114409⟩ ⟨531502,33860,114855,114876⟩
private def v198 := z 33 111 [47,6,1,3,10,27,20,2,9] [] 4216064 ⟨531502,33860,114855,114876⟩ ⟨534494,34048,115470,115522⟩
private def v199 := z 34 108 [9,2,20,27,10,3,1,6,14] [v196,v197,v198] 1237442 ⟨527221,33730,113943,113998⟩ ⟨537802,34148,116151,116264⟩
private def v200 := z 34 96 [25,2,20,27,10,3,1,14] [] 1237442 ⟨538316,34148,116261,116264⟩ ⟨540738,34254,116767,116845⟩
private def v201 := z 35 95 [57,6,17,1,3,27,20,2] [] 524288 ⟨541072,34254,116844,116845⟩ ⟨543752,34288,117410,117497⟩
private def v202 := z 35 89 [23,17,1,3,10,27,20,2] [] 524288 ⟨543752,34288,117410,117497⟩ ⟨546454,34388,117999,118125⟩
private def v203 := z 35 77 [23,1,3,10,27,20,14] [] 524288 ⟨548811,34465,118484,118588⟩ ⟨551042,34475,118936,119092⟩
private def v204 := z 36 84 [2,20,27,10,3,1,17,6] [v199,v200,v201,v202] 263504 ⟨525661,33686,113619,113667⟩ ⟨547102,34409,118128,118130⟩
private def v205 := z 36 72 [39,6,4,27,3,1,24] [] 91622 ⟨552312,34477,119200,119200⟩ ⟨555289,34580,119824,119888⟩
private def v206 := z 38 58 [7,4,27,10,3,17] [] 9662 ⟨522370,33513,112952,112953⟩ ⟨524905,33639,113476,113477⟩
private def v207 := z 38 54 [20,27,10,3,1,17] [v204,v203] 9662 ⟨524905,33639,113476,113477⟩ ⟨552294,34477,119198,119200⟩
private def v208 := z 39 53 [7,3,10,15,27,4] [] 8192 ⟨557189,34686,120227,120245⟩ ⟨559151,34720,120634,120636⟩
private def v209 := z 35 88 [2,6,5,3,27,19,7,24] [] 499712 ⟨559667,34727,120743,120822⟩ ⟨562698,34761,121394,121407⟩
private def v210 := z 31 117 [21,40,2,1,5,10,43,6,14] [] 2069504 ⟨567868,35005,122492,122557⟩ ⟨570179,35032,123009,123036⟩
private def v211 := z 33 97 [40,2,1,5,10,43,6,14] [v210] 770048 ⟨565373,34929,121962,121963⟩ ⟨570493,35053,123079,123105⟩
private def v212 := z 33 95 [23,2,11,1,5,10,43,14] [] 770048 ⟨570493,35053,123079,123105⟩ ⟨571952,35172,123399,123406⟩
private def v213 := z 36 68 [6,43,10,5,1,11,17] [v211,v212] 15608 ⟨564067,34798,121686,121700⟩ ⟨574422,35190,123931,123944⟩
private def v214 := z 36 64 [6,15,10,5,1,11,34] [] 15608 ⟨575339,35221,124127,124146⟩ ⟨578695,35353,124820,124846⟩
private def v215 := z 38 54 [17,51,10,5,1,11] [] 8192 ⟨579661,35358,125023,125292⟩ ⟨582597,35424,125627,125798⟩
private def v216 := z 33 79 [39,6,7,5,3,17,13] [] 31232 ⟨587257,35481,126615,126651⟩ ⟨590079,35577,127184,127324⟩
private def v217 := z 34 72 [24,34,10,3,5,7,6] [] 16382 ⟨582655,35424,125639,125798⟩ ⟨585684,35461,126285,126309⟩
private def v218 := z 37 57 [7,43,5,3,10,17] [v217,v216] 8192 ⟨582635,35424,125636,125798⟩ ⟨592159,35586,127632,127634⟩
private def v219 := z 40 46 [4,27,15,10,3,1] [v206,v207,v205,v208] 1952 ⟨522125,33511,112905,112951⟩ ⟨559197,34724,120646,120657⟩
private def v220 := z 40 44 [51,15,10,3,5,1] [v213,v214,v215,v218] 1952 ⟨564039,34798,121682,121700⟩ ⟨593578,35620,127949,128005⟩
private def v221 := z 39 46 [10,15,30,4,83] [] 6008 ⟨599269,35690,129141,129155⟩ ⟨602446,35696,129819,129953⟩
private def v222 := z 40 40 [1,10,15,30,80] [] 1032 ⟨593603,35620,127953,128005⟩ ⟨596237,35654,128510,128644⟩
private def v223 := m 40 1 42 [1,10,15,30,4] [v221] [] 1032 ⟨597741,35681,128826,128915⟩ ⟨603793,35715,130110,130361⟩
private def v224 := z 41 36 [5,3,10,15,66] [v195] 824 ⟨512065,33182,110756,110825⟩ ⟨521052,33435,112680,112682⟩
private def v225 := z 41 42 [1,5,3,10,15,27] [v219,v209,v220] 824 ⟨522120,33511,112904,112951⟩ ⟨593595,35620,127952,128005⟩
private def v226 := m 41 1 38 [1,5,10,15,30] [v222] [v223] 824 ⟨593595,35620,127952,128005⟩ ⟨605462,35734,130463,130523⟩
private def v227 := z 41 36 [1,5,3,15,81] [] 824 ⟨606398,35748,130669,130939⟩ ⟨610210,35836,131497,131686⟩
private def v228 := m 41 1 39 [1,3,10,15,4] [] [] 824 ⟨610210,35836,131497,131686⟩ ⟨611912,35841,131875,131948⟩
private def v229 := m 42 1 39 [31,1,5,3,10,0] [v4,v5,v16,v190,v192,v188] [v189,v191,v193] 608 ⟨6484,250,1408,1408⟩ ⟨512059,33182,110755,110825⟩
private def v230 := m 42 1 35 [1,5,3,10,15] [v224,v225,v227] [v226,v228] 608 ⟨512059,33182,110755,110825⟩ ⟨611921,35841,131877,131948⟩
private def v231 := z 42 38 [31,1,5,3,10,29] [] 608 ⟨611921,35841,131877,131948⟩ ⟨614533,35898,132434,132603⟩
private def v232 := z 34 112 [9,2,16,29,0,3,5,1,24,23] [] 1689608 ⟨620892,36095,133802,133819⟩ ⟨624213,36323,134457,134512⟩
private def v233 := z 34 107 [46,2,16,29,0,3,1,24,23] [] 1689608 ⟨624533,36325,134528,134531⟩ ⟨625974,36349,134839,134918⟩
private def v234 := z 33 118 [25,58,24,1,5,3,16,2,9] [] 3104888 ⟨631544,36601,135996,136062⟩ ⟨633581,36628,136424,136427⟩
private def v235 := z 33 112 [21,58,24,1,5,3,16,6,2] [] 3104888 ⟨633581,36628,136424,136427⟩ ⟨635087,36781,136738,136749⟩
private def v236 := z 34 111 [9,2,6,16,3,5,1,24,58] [v234,v235] 1178642 ⟨629477,36436,135566,135571⟩ ⟨635610,36785,136854,136854⟩
private def v237 := z 33 127 [25,41,24,1,5,0,29,16,2,9] [] 1689608 ⟨639704,36853,137705,137706⟩ ⟨642375,36944,138239,138256⟩
private def v238 := z 32 129 [21,46,2,16,29,0,3,1,24,25] [] 2096894 ⟨645595,37079,138938,138961⟩ ⟨649067,37252,139677,139961⟩
private def v239 := z 34 114 [90,2,6,16,29,3,5,24,9] [] 1178642 ⟨643228,36974,138421,138436⟩ ⟨645579,37026,138936,138936⟩
private def v240 := z 35 93 [23,24,1,5,3,0,29,16,2] [v232,v233] 1048448 ⟨619172,35994,133458,133458⟩ ⟨626348,36351,134919,135023⟩
private def v241 := z 35 92 [58,24,1,5,3,16,6,2] [v236] 1048448 ⟨628270,36417,135318,135452⟩ ⟨637191,36813,137187,137188⟩
private def v242 := z 35 101 [41,24,1,5,0,29,16,6,2] [v237] 1048448 ⟨637332,36818,137216,137379⟩ ⟨643212,36974,138420,138436⟩
private def v243 := z 35 107 [9,24,1,5,3,0,29,16,6,2] [v239,v238] 1048448 ⟨643212,36974,138420,138436⟩ ⟨652750,37338,140482,140508⟩
private def v244 := z 36 88 [2,6,16,29,0,3,5,1,24] [v240,v241,v242,v243] 524288 ⟨618998,35994,133418,133458⟩ ⟨652968,37386,140521,140524⟩
private def v245 := z 37 71 [24,1,5,3,0,29,16,6] [v244] 20984 ⟨618990,35994,133417,133458⟩ ⟨656191,37490,141199,141201⟩
private def v246 := z 33 105 [21,2,12,1,5,15,29,11,61] [] 3088088 ⟨662209,37781,142443,142703⟩ ⟨663958,37811,142830,142907⟩
private def v247 := z 37 65 [12,56,1,5,15,29,11] [v246] 26408 ⟨660406,37626,142060,142128⟩ ⟨664383,37815,142928,143019⟩
private def v248 := z 32 127 [9,40,2,7,5,8,6,14,58] [] 1236728 ⟨667954,37894,143677,143680⟩ ⟨670382,37971,144184,144337⟩
private def v249 := z 26 167 [152,45,21,46,7,29,0,8,25,78] [] 588315908 ⟨674743,38102,145103,145115⟩ ⟨677177,38160,145626,145653⟩
private def v250 := z 26 161 [154,21,46,40,7,29,0,25,78] [] 588315908 ⟨678354,38275,145879,146192⟩ ⟨681172,38278,146537,146556⟩
private def v251 := z 30 145 [21,46,40,2,7,29,0,8,14,25] [v249,v250] 2096894 ⟨674712,38072,145099,145101⟩ ⟨683481,38473,147053,147075⟩
private def v252 := z 32 137 [46,40,2,7,29,0,8,6,14,9] [v251] 1236728 ⟨674079,38045,144957,144957⟩ ⟨685651,38549,147518,147804⟩
private def v253 := z 32 130 [25,40,2,7,29,0,5,8,14,9] [] 1236728 ⟨687023,38549,147803,147804⟩ ⟨689654,38670,148387,148387⟩
private def v254 := z 33 109 [23,14,8,5,0,29,7,2,40] [] 1048448 ⟨664860,37844,143021,143044⟩ ⟨667948,37894,143676,143680⟩
private def v255 := z 33 123 [9,14,6,8,5,0,29,7,2,40] [v252,v253] 1048448 ⟨671965,37996,144516,144554⟩ ⟨689727,38696,148402,148432⟩
private def v256 := z 32 125 [9,23,2,7,11,5,8,14,58] [] 1236728 ⟨692790,38784,149054,149093⟩ ⟨695244,38893,149567,149690⟩
private def v257 := z 31 136 [46,50,14,8,0,29,11,7,2,9] [] 1397762 ⟨697498,38924,150044,150046⟩ ⟨698750,39021,150319,150456⟩
private def v258 := z 31 123 [21,50,14,8,5,0,29,11,7,2] [] 1397762 ⟨699147,39021,150407,150456⟩ ⟨700618,39081,150718,150869⟩
private def v259 := z 33 106 [58,14,8,5,11,7,2,23] [v256] 770048 ⟨691502,38732,148796,148942⟩ ⟨696017,38895,149738,149789⟩
private def v260 := z 33 103 [50,14,8,5,0,29,11,7,2] [v257,v258] 770048 ⟨696017,38895,149738,149789⟩ ⟨701764,39108,150958,151000⟩
private def v261 := z 32 123 [65,58,2,11,5,6,14,9] [] 1048574 ⟨707478,39267,152193,152951⟩ ⟨710253,39267,152795,152951⟩
private def v262 := z 34 102 [23,2,7,11,29,0,5,8,14] [v259,v260] 572312 ⟨689973,38698,148454,148532⟩ ⟨704083,39194,151450,151553⟩
private def v263 := z 34 99 [132,2,7,29,0,8,6,14] [] 572312 ⟨704083,39194,151450,151553⟩ ⟨707461,39267,152191,152951⟩
private def v264 := z 34 101 [58,2,7,11,5,8,6,14] [v261] 572312 ⟨707461,39267,152191,152951⟩ ⟨712581,39296,153288,153315⟩
private def v265 := z 35 97 [14,6,8,5,0,29,11,7,2] [v254,v248,v255,v262,v263,v264] 388112 ⟨664843,37815,143019,143019⟩ ⟨712833,39382,153337,153505⟩
private def v266 := z 37 75 [6,17,8,5,0,29,11,7] [v265] 15608 ⟨664822,37815,143017,143019⟩ ⟨716794,39524,154158,154210⟩
private def v267 := z 35 77 [96,116,7,0,6,28] [] 28388 ⟨723151,39672,155487,156143⟩ ⟨725559,39672,156005,156143⟩
private def v268 := z 39 55 [17,8,1,5,0,29,11] [v266] 8192 ⟨664807,37815,143015,143019⟩ ⟨720224,39564,154864,154997⟩
private def v269 := z 39 57 [7,8,5,0,15,29,11] [v267] 8192 ⟨720224,39564,154864,154997⟩ ⟨726094,39672,156119,156143⟩
private def v270 := z 40 52 [16,29,15,0,3,5,1] [v245] 5504 ⟨618837,35966,133383,133384⟩ ⟨658692,37561,141712,141718⟩
private def v271 := z 38 56 [17,4,66,0,3,16] [] 8192 ⟨728737,39962,156666,156736⟩ ⟨732018,40048,157348,157601⟩
private def v272 := z 37 56 [20,11,8,0,15,70] [] 8222 ⟨733575,40054,157682,157706⟩ ⟨737071,40346,158444,158479⟩
private def v273 := z 30 117 [9,14,61,6,4,3,2,102] [] 1236728 ⟨742917,40425,159692,159702⟩ ⟨744901,40433,160106,160136⟩
private def v274 := z 30 125 [9,14,61,6,4,84,2,41] [] 1052288 ⟨746388,40438,160430,160670⟩ ⟨750044,40441,161231,161503⟩
private def v275 := z 31 98 [102,2,3,4,6,61,14] [v273] 1048448 ⟨742639,40425,159631,159702⟩ ⟨746381,40438,160429,160670⟩
private def v276 := z 33 88 [2,84,17,3,4,6,61] [v275,v274] 262112 ⟨741088,40420,159301,159472⟩ ⟨752232,40444,161697,161892⟩
private def v277 := z 36 67 [6,70,4,3,56,17] [v276] 9662 ⟨740393,40402,159145,159166⟩ ⟨753882,40447,162049,162384⟩
private def v278 := z 38 49 [70,4,15,3,56] [v277] 6008 ⟨738142,40369,158673,158678⟩ ⟨755071,40447,162321,162384⟩
private def v279 := z 39 49 [11,8,0,15,66,4] [v272] 6008 ⟨732096,40048,157366,157601⟩ ⟨738139,40369,158672,158678⟩
private def v280 := z 40 41 [69,110,15,0,3] [] 1952 ⟨756384,40500,162599,162640⟩ ⟨760021,40525,163374,163374⟩
private def v281 := z 36 80 [2,17,27,0,1,8,4,32] [] 524288 ⟨760285,40549,163422,163435⟩ ⟨762629,40624,163929,163929⟩
private def v282 := z 33 105 [128,2,1,5,0,30,16,6,14] [] 524288 ⟨766438,40984,164720,164720⟩ ⟨769591,41232,165356,165378⟩
private def v283 := z 32 100 [23,24,7,43,30,0,5,8,2] [] 524288 ⟨778386,41746,167194,167194⟩ ⟨781466,41885,167822,167874⟩
private def v284 := z 35 65 [34,17,8,5,0,30,7] [] 9662 ⟨774530,41353,166385,166388⟩ ⟨777666,41705,167041,167043⟩
private def v285 := z 30 114 [9,2,30,0,5,1,8,6,60,14] [] 2069504 ⟨784347,41916,168399,168435⟩ ⟨786922,42024,168924,168987⟩
private def v286 := z 29 121 [90,23,60,17,8,5,30,2,9] [] 1048574 ⟨792312,42381,170078,170124⟩ ⟨793672,42511,170374,170404⟩
private def v287 := z 30 114 [9,2,30,0,5,1,8,17,60,23] [v286] 810368 ⟨791163,42350,169828,169828⟩ ⟨795304,42589,170733,170765⟩
private def v288 := z 31 95 [14,60,6,8,1,5,0,30,2] [v285] 699008 ⟨784337,41916,168398,168435⟩ ⟨789447,42182,169471,169489⟩
private def v289 := z 32 78 [14,30,0,5,1,8,6,60] [] 262112 ⟨795899,42639,170862,170947⟩ ⟨799127,42821,171545,171571⟩
private def v290 := z 28 108 [33,14,99,0,5,1,2,23] [] 699008 ⟨801989,42920,172123,172143⟩ ⟨805433,42973,172835,172884⟩
private def v291 := z 33 75 [120,6,17,1,5,0,13] [v290] 131072 ⟨799791,42848,171678,171705⟩ ⟨806711,42995,173102,173124⟩
private def v292 := z 31 113 [9,12,17,8,1,5,0,34,32,2] [] 783488 ⟨807851,43000,173346,173347⟩ ⟨810671,43256,173949,173971⟩
private def v293 := z 34 72 [13,30,0,5,1,8,17,6] [v288,v287,v289,v291] 16382 ⟨784281,41916,168388,168435⟩ ⟨806741,42995,173111,173124⟩
private def v294 := z 34 76 [32,34,0,5,1,8,17,6] [v292] 16382 ⟨806741,42995,173111,173124⟩ ⟨813227,43592,174506,174538⟩
private def v295 := z 31 101 [9,32,24,8,1,5,0,13,2] [] 1566848 ⟨813845,43619,174633,174672⟩ ⟨817217,43877,175353,175484⟩
private def v296 := z 35 71 [6,17,8,1,5,0,30,34] [v293,v294] 12242 ⟨781833,41908,167893,168101⟩ ⟨813246,43592,174510,174538⟩
private def v297 := z 31 87 [23,32,7,8,5,0,15,59] [] 770048 ⟨819995,44057,175961,175973⟩ ⟨822537,44171,176472,176617⟩
private def v298 := z 29 127 [9,89,32,6,7,5,0,2,33] [] 1397762 ⟨825003,44322,176981,176988⟩ ⟨826917,44409,177365,177649⟩
private def v299 := z 30 122 [9,2,13,0,5,7,6,32,89] [] 1048448 ⟨828674,44413,177748,177766⟩ ⟨830872,44418,178219,178299⟩
private def v300 := z 28 126 [9,33,2,15,0,5,8,7,32,50] [] 1994624 ⟨831431,44440,178326,178326⟩ ⟨834696,45053,178950,178956⟩
private def v301 := z 27 127 [21,23,32,7,8,5,0,15,2,35] [] 4194272 ⟨837887,45197,179639,179640⟩ ⟨839581,45361,179997,180001⟩
private def v302 := z 27 133 [141,9,23,7,8,5,0,15,2,35] [] 4194272 ⟨841425,45525,180383,180439⟩ ⟨844845,45988,181114,181144⟩
private def v303 := z 28 126 [35,2,15,0,5,8,7,32,23,9] [v301,v302] 2289248 ⟨837881,45197,179638,179640⟩ ⟨845433,46011,181234,181310⟩
private def v304 := z 29 107 [50,32,7,8,5,0,15,2,33] [v300] 1397762 ⟨831423,44420,178325,178325⟩ ⟨837362,45167,179527,179528⟩
private def v305 := z 29 125 [9,23,32,7,8,5,0,15,2,33] [v303] 1397762 ⟨837362,45167,179527,179528⟩ ⟨847276,46093,181647,181652⟩
private def v306 := z 28 135 [46,50,2,13,15,0,8,7,32,9] [] 2289248 ⟨850899,46130,182463,182563⟩ ⟨853786,46283,183074,183255⟩
private def v307 := z 28 122 [21,50,2,13,15,0,5,8,7,32] [] 2289248 ⟨853786,46283,183074,183255⟩ ⟨856294,46312,183630,183782⟩
private def v308 := z 30 106 [33,2,15,0,5,8,7,32,23] [v304,v305] 770048 ⟨830961,44418,178237,178299⟩ ⟨848808,46104,182000,182204⟩
private def v309 := z 30 102 [50,2,13,15,0,5,8,7,32] [v306,v307] 770048 ⟨849635,46104,182183,182204⟩ ⟨858142,46376,184047,184493⟩
private def v310 := z 28 137 [46,9,2,15,0,6,32,33,65] [] 1144622 ⟨862606,46412,185008,185098⟩ ⟨864764,46483,185454,185456⟩
private def v311 := z 26 143 [21,35,2,15,0,8,7,32,46,25] [] 2096894 ⟨868259,46537,186229,186239⟩ ⟨871304,46644,186887,186959⟩
private def v312 := z 29 123 [65,33,32,6,5,0,15,2,9] [v310] 1048574 ⟨862597,46412,185007,185098⟩ ⟨866734,46526,185894,185947⟩
private def v313 := z 29 121 [35,32,6,7,8,5,0,15,2,9] [] 1048574 ⟨872691,46822,187201,187508⟩ ⟨875734,46828,187900,187962⟩
private def v314 := z 30 120 [9,2,15,0,5,8,7,6,32,33] [v312,v311,v313] 783422 ⟨862584,46412,185006,185098⟩ ⟨875874,46828,187927,187962⟩
private def v315 := z 31 103 [89,32,6,7,5,0,13,2] [v298,v299] 572312 ⟨823437,44229,176663,176686⟩ ⟨830954,44418,178236,178299⟩
private def v316 := z 31 101 [23,32,7,8,5,0,15,13,2] [v308,v309] 572312 ⟨830954,44418,178236,178299⟩ ⟨860201,46378,184506,184609⟩
private def v317 := z 32 96 [2,13,15,0,5,8,7,6,32] [v315,v316,v314] 391712 ⟨823429,44200,176662,176662⟩ ⟨876387,46895,188031,188275⟩
private def v318 := z 29 115 [52,2,12,8,5,15,30,59,9] [] 3241472 ⟨880367,47189,188847,188849⟩ ⟨882367,47270,189313,189404⟩
private def v319 := z 30 114 [9,59,30,15,0,5,8,7,12,2] [v318] 1397762 ⟨877559,46897,188276,188323⟩ ⟨882820,47291,189408,189411⟩
private def v320 := z 28 118 [35,2,0,5,8,7,12,101,9] [] 1397762 ⟨884993,47424,189889,189917⟩ ⟨887631,47604,190460,190465⟩
private def v321 := z 30 98 [33,2,0,5,8,7,12,101] [v320] 770048 ⟨884668,47420,189814,189853⟩ ⟨889812,47660,190953,190992⟩
private def v322 := z 32 92 [2,13,30,15,0,5,8,7,12] [v321] 251264 ⟨884653,47420,189812,189853⟩ ⟨892406,47732,191521,191568⟩
private def v323 := z 29 115 [9,99,60,6,7,5,0,15,2] [] 1048448 ⟨893543,47758,191754,191816⟩ ⟨896302,47876,192354,192409⟩
private def v324 := z 33 79 [32,6,7,8,5,0,15,13] [v297,v317] 50648 ⟨818429,43962,175634,175636⟩ ⟨877418,46895,188250,188275⟩
private def v325 := z 33 75 [12,7,8,5,0,15,30,13] [v319,v322] 50648 ⟨877418,46895,188250,188275⟩ ⟨892453,47732,191534,191568⟩
private def v326 := z 33 76 [96,6,7,8,0,30,13] [] 50648 ⟨897415,47909,192593,193036⟩ ⟨900894,48038,193294,193301⟩
private def v327 := z 37 57 [17,8,1,5,0,30,43] [v284,v283,v296,v295] 6122 ⟨774517,41353,166383,166388⟩ ⟨818400,43962,175630,175636⟩
private def v328 := z 37 59 [7,8,5,0,15,30,43] [v324,v325,v323,v326] 6122 ⟨818400,43962,175630,175636⟩ ⟨902195,48133,193566,193610⟩
private def v329 := z 32 86 [121,32,7,5,51,17,6] [] 131072 ⟨905110,48176,194178,194189⟩ ⟨907514,48235,194684,194753⟩
private def v330 := z 38 58 [16,30,15,0,5,1,51] [v282] 4832 ⟨765170,40891,164472,164480⟩ ⟨772024,41243,165867,165921⟩
private def v331 := z 38 52 [56,30,15,5,1,51] [v329] 4832 ⟨902275,48133,193581,193610⟩ ⟨907731,48235,194734,194753⟩
private def v332 := z 39 53 [4,8,1,0,15,27,30] [v281] 3302 ⟨760264,40549,163419,163435⟩ ⟨764954,40891,164427,164480⟩
private def v333 := z 34 71 [6,20,15,0,3,69,34] [] 15494 ⟨910507,48270,195316,195316⟩ ⟨912927,48449,195840,195872⟩
private def v334 := z 36 59 [17,4,0,3,69,43] [] 8192 ⟨908267,48240,194840,194975⟩ ⟨910495,48270,195314,195316⟩
private def v335 := z 32 105 [9,28,16,4,15,0,1,34,2] [] 1554734 ⟨918459,48671,197006,197008⟩ ⟨921309,48839,197615,197624⟩
private def v336 := z 34 79 [20,17,16,0,51,11,7] [] 15608 ⟨921491,48862,197655,197657⟩ ⟨924921,49019,198383,198422⟩
private def v337 := z 30 119 [36,17,16,0,1,11,20,12,105] [] 19633184 ⟨930660,49323,199596,199596⟩ ⟨932882,49416,200062,200079⟩
private def v338 := z 31 114 [105,12,20,11,1,0,16,17,2] [v337] 6758432 ⟨928693,49209,199213,199285⟩ ⟨933008,49418,200089,200090⟩
private def v339 := z 32 103 [2,17,16,0,1,51,11,20,12] [v338] 524288 ⟨927976,49191,199060,199070⟩ ⟨935812,49727,200649,200650⟩
private def v340 := z 33 88 [28,20,51,1,0,16,17,6] [] 48992 ⟨925732,49042,198566,198590⟩ ⟨927968,49191,199059,199070⟩
private def v341 := z 35 72 [20,11,51,1,0,16,17] [v340,v339] 9662 ⟨925722,49042,198564,198590⟩ ⟨937883,50014,201077,201081⟩
private def v342 := z 36 65 [43,16,4,15,0,1,11] [v335] 6008 ⟨916293,48467,196561,196575⟩ ⟨921479,48862,197653,197657⟩
private def v343 := z 36 71 [7,16,4,15,0,51,11] [] 6008 ⟨938623,50066,201224,201231⟩ ⟨941543,50171,201872,201897⟩
private def v344 := z 31 104 [2,6,7,4,16,17,34,85] [] 524288 ⟨944212,50251,202403,202466⟩ ⟨947520,50696,203087,203121⟩
private def v345 := z 26 141 [107,36,12,16,0,3,7,47,42] [] 42967424 ⟨953624,50972,204362,204457⟩ ⟨956995,50997,205061,205165⟩
private def v346 := z 28 113 [45,12,34,16,4,0,3,7,2] [] 7995392 ⟨948891,50781,203388,203527⟩ ⟨951418,50944,203896,204165⟩
private def v347 := z 28 117 [36,12,34,16,4,0,3,7,47] [v345] 7995392 ⟨953254,50947,204289,204321⟩ ⟨958726,51030,205422,205516⟩
private def v348 := z 28 111 [53,14,12,34,16,4,3,2] [] 7995392 ⟨959245,51052,205527,205528⟩ ⟨961508,51163,206040,206065⟩
private def v349 := z 29 112 [47,2,7,3,0,4,16,34,12] [v346,v347] 4194272 ⟨948883,50754,203387,203387⟩ ⟨959237,51052,205526,205528⟩
private def v350 := z 30 109 [14,12,34,16,4,0,3,7,2] [v349,v348] 524288 ⟨948559,50702,203312,203328⟩ ⟨963824,51182,206546,206555⟩
private def v351 := z 28 117 [52,33,16,4,3,24,2,9] [] 4194272 ⟨969950,51253,207871,207878⟩ ⟨972330,51334,208401,208613⟩
private def v352 := z 29 116 [9,2,24,7,3,0,4,16,33] [v351] 1397762 ⟨967572,51216,207344,207345⟩ ⟨972419,51334,208425,208613⟩
private def v353 := z 30 97 [33,16,4,0,3,7,24,2] [v352] 1178642 ⟨967063,51216,207235,207345⟩ ⟨973976,51347,208782,209497⟩
private def v354 := z 31 92 [2,24,7,3,0,4,16,13] [v353] 391712 ⟨966983,51216,207222,207345⟩ ⟨976448,51347,209327,209497⟩
private def v355 := z 33 86 [6,7,3,0,4,16,17,34] [v344,v350] 12242 ⟨944198,50251,202401,202466⟩ ⟨965794,51209,206961,206999⟩
private def v356 := z 34 75 [20,17,16,0,3,43,7] [] 8192 ⟨941575,50171,201878,201897⟩ ⟨944191,50251,202400,202466⟩
private def v357 := z 28 141 [55,9,13,17,16,0,1,20,6,36] [] 24412448 ⟨986444,51637,211380,211384⟩ ⟨989385,51670,212017,212063⟩
private def v358 := z 29 130 [146,2,6,20,1,3,0,17,13,9] [] 12984704 ⟨982530,51551,210588,210592⟩ ⟨986063,51610,211308,211308⟩
private def v359 := z 29 124 [36,6,20,1,3,0,16,17,13,9] [v357] 12984704 ⟨986063,51610,211308,211308⟩ ⟨991175,51812,212424,212543⟩
private def v360 := z 30 119 [9,13,17,16,0,3,1,20,6,2] [v358,v359] 2357528 ⟨979322,51405,209923,209925⟩ ⟨991327,51812,212459,212543⟩
private def v361 := z 30 107 [25,13,17,16,0,3,1,20,2] [] 2357528 ⟨992130,51834,212634,212754⟩ ⟨994921,51981,213237,213333⟩
private def v362 := z 29 114 [25,14,20,1,3,0,16,13,9] [] 3109214 ⟨997141,52015,213717,213718⟩ ⟨999897,52110,214289,214289⟩
private def v363 := z 30 107 [9,13,16,0,3,1,20,6,14] [v362] 1236728 ⟨996679,52015,213615,213718⟩ ⟨1002866,52342,214912,214971⟩
private def v364 := z 30 93 [33,17,16,0,3,1,20,23] [] 524288 ⟨1003792,52458,215119,215120⟩ ⟨1006953,52618,215771,215875⟩
private def v365 := z 31 100 [2,6,20,1,3,0,16,17,13] [v360,v361] 524288 ⟨977666,51357,209573,209633⟩ ⟨994970,51981,213249,213333⟩
private def v366 := z 31 88 [14,6,20,1,3,0,16,13] [v363] 524288 ⟨994970,51981,213249,213333⟩ ⟨1003678,52458,215090,215120⟩
private def v367 := z 25 138 [55,42,12,24,1,0,16,2,93] [] 33548288 ⟨1018078,53379,218109,218111⟩ ⟨1021122,53615,218737,218742⟩
private def v368 := z 27 110 [36,12,24,1,3,0,4,16,35] [] 7995392 ⟨1014568,53128,217381,217382⟩ ⟨1017487,53330,217981,217982⟩
private def v369 := z 27 118 [42,12,24,1,3,0,16,2,35] [v367] 7995392 ⟨1017671,53332,218025,218026⟩ ⟨1023146,53709,219172,219189⟩
private def v370 := z 28 105 [35,2,16,4,0,3,1,24,12] [v368,v369] 3405824 ⟨1012705,53005,216995,216995⟩ ⟨1023559,53749,219250,219274⟩
private def v371 := z 27 136 [36,41,12,24,1,0,4,16,13,9] [] 11184128 ⟨1025093,53883,219562,219564⟩ ⟨1027486,54077,220025,220104⟩
private def v372 := z 27 132 [139,9,12,24,3,4,16,2,90] [] 4194272 ⟨1031615,54174,220904,220934⟩ ⟨1033522,54218,221302,221318⟩
private def v373 := z 27 120 [138,12,1,0,4,16,13,2,21] [] 4194272 ⟨1034448,54221,221503,221546⟩ ⟨1037926,54276,222241,222324⟩
private def v374 := z 28 119 [21,2,13,16,4,0,3,1,24,12] [v373] 3109214 ⟨1034438,54221,221502,221546⟩ ⟨1040907,54372,222838,222838⟩
private def v375 := z 29 112 [41,12,24,1,0,4,16,13,2] [v371] 1178642 ⟨1024009,53777,219356,219373⟩ ⟨1030240,54087,220575,220578⟩
private def v376 := z 29 118 [9,12,24,1,3,0,4,16,13,2] [v372,v374] 1178642 ⟨1030240,54087,220575,220578⟩ ⟨1041861,54408,223047,223076⟩
private def v377 := z 31 82 [12,24,1,3,0,4,16,13] [v370,v375,v376] 91622 ⟨1010372,52878,216489,216586⟩ ⟨1042355,54417,223154,223702⟩
private def v378 := z 31 84 [71,24,0,4,16,6,13] [] 91622 ⟨1042355,54417,223154,223702⟩ ⟨1044630,54417,223638,223702⟩
private def v379 := z 33 80 [13,1,3,0,4,16,17,6] [] 16382 ⟨1044919,54417,223697,223702⟩ ⟨1048138,54612,224357,224364⟩
private def v380 := z 35 72 [7,43,3,0,4,16,17] [v356,v355,v354] 8192 ⟨941572,50171,201877,201897⟩ ⟨977643,51353,209569,209569⟩
private def v381 := z 35 68 [20,43,1,3,0,16,17] [v365,v366,v364] 8192 ⟨977643,51353,209569,209569⟩ ⟨1009187,52822,216241,216252⟩
private def v382 := z 37 60 [43,1,3,0,15,4,16] [v380,v381,v377,v378,v379] 5504 ⟨941557,50171,201875,201897⟩ ⟨1049806,54722,224711,224872⟩
private def v383 := z 32 69 [61,11,4,1,17,13] [] 26408 ⟨1053808,54774,225527,225600⟩ ⟨1056128,54784,226035,226042⟩
private def v384 := z 34 65 [34,56,11,4,1,17] [v383] 9662 ⟨1050780,54726,224894,224950⟩ ⟨1056142,54784,226038,226042⟩
private def v385 := z 32 83 [61,34,11,4,15,7,6] [] 26408 ⟨1058941,54806,226614,226641⟩ ⟨1061225,55009,227107,227127⟩
private def v386 := z 32 75 [12,56,11,4,15,1,13] [] 24482 ⟨1063821,55114,227676,227757⟩ ⟨1067002,55335,228411,228421⟩
private def v387 := z 35 66 [7,43,15,4,11,56] [v385] 6122 ⟨1056486,54788,226103,226109⟩ ⟨1061813,55033,227238,227262⟩
private def v388 := z 29 108 [2,28,6,7,8,0,4,17,59] [] 524288 ⟨1068545,55424,228743,228794⟩ ⟨1070141,55434,229071,229200⟩
private def v389 := z 27 134 [9,14,28,6,7,8,0,4,2,33] [] 1236728 ⟨1074482,55573,229987,229988⟩ ⟨1076896,55733,230532,230541⟩
private def v390 := z 27 116 [35,14,28,6,7,8,0,4,2] [] 1236728 ⟨1077311,55741,230622,230628⟩ ⟨1080801,55903,231355,231378⟩
private def v391 := z 27 130 [9,14,6,7,0,4,13,2,104] [] 1397762 ⟨1082358,55914,231688,231747⟩ ⟨1084658,55986,232191,232340⟩
private def v392 := z 25 146 [36,9,14,7,8,0,4,13,38,25] [] 6152192 ⟨1088720,56149,233041,233042⟩ ⟨1091956,56342,233726,233850⟩
private def v393 := z 26 141 [25,38,2,13,4,0,8,7,14,9] [v392] 3109214 ⟨1086548,55995,232611,232646⟩ ⟨1091975,56342,233730,233850⟩
private def v394 := z 26 135 [21,38,2,13,4,0,8,7,6,14] [] 3109214 ⟨1091975,56342,233730,233850⟩ ⟨1095310,56461,234429,234501⟩
private def v395 := z 26 137 [47,38,2,13,4,0,8,7,6,9] [] 3109214 ⟨1095310,56461,234429,234501⟩ ⟨1098933,56500,235209,235219⟩
private def v396 := z 25 126 [52,25,8,4,13,2,38,47] [] 2473454 ⟨1102304,56549,235962,235964⟩ ⟨1105059,56641,236567,236669⟩
private def v397 := z 27 134 [9,14,6,7,8,0,4,13,2,38] [v393,v394,v395] 1397762 ⟨1086213,55993,232539,232564⟩ ⟨1101246,56525,235730,235961⟩
private def v398 := z 27 122 [25,14,7,8,0,4,13,2,38] [v396] 1397762 ⟨1102286,56525,235960,235961⟩ ⟨1107700,56698,237132,237132⟩
private def v399 := z 24 141 [92,21,2,13,4,0,8,7,28,47] [] 6152192 ⟨1111458,56779,237943,237944⟩ ⟨1114861,56795,238680,238693⟩
private def v400 := z 25 140 [47,25,28,7,8,0,4,13,2,21] [v399] 3109214 ⟨1110639,56747,237766,237786⟩ ⟨1116246,56967,238981,238982⟩
private def v401 := z 23 142 [53,25,28,8,4,13,2,9,45] [] 6152192 ⟨1121015,57246,240013,240018⟩ ⟨1124029,57402,240676,240762⟩
private def v402 := z 25 140 [52,25,28,8,4,13,2,9,47] [v401] 3109214 ⟨1118881,57149,239564,239567⟩ ⟨1125064,57418,240900,240905⟩
private def v403 := z 26 137 [21,2,13,4,0,8,7,28,14,25] [v400] 2289248 ⟨1110628,56747,237765,237786⟩ ⟨1118870,57149,239563,239567⟩
private def v404 := z 22 149 [42,45,2,13,8,6,28,21,53] [] 25970048 ⟨1129736,57609,241872,241979⟩ ⟨1131977,57622,242355,242412⟩
private def v405 := z 27 136 [25,14,28,7,8,0,4,13,2,9] [v403,v402] 1397762 ⟨1110619,56747,237764,237786⟩ ⟨1127518,57500,241423,241471⟩
private def v406 := z 27 130 [21,14,28,6,7,8,0,4,13,2] [v404] 1397762 ⟨1127518,57500,241423,241471⟩ ⟨1132907,57653,242557,242692⟩
private def v407 := z 28 115 [23,2,13,4,0,8,7,28,14] [] 1236728 ⟨1072682,55462,229600,229629⟩ ⟨1074221,55552,229924,229924⟩
private def v408 := z 28 115 [33,2,4,0,8,7,6,28,14] [v389,v390] 1236728 ⟨1074221,55552,229924,229924⟩ ⟨1082350,55914,231687,231747⟩
private def v409 := z 28 115 [38,2,13,4,0,8,7,6,14] [v397,v398] 1236728 ⟨1086203,55991,232538,232538⟩ ⟨1108500,56726,237295,237295⟩
private def v410 := z 28 129 [9,2,13,4,0,8,7,6,28,14] [v405,v406] 1236728 ⟨1108500,56726,237295,237295⟩ ⟨1133855,57695,242758,242869⟩
private def v411 := z 26 139 [9,33,2,17,4,0,8,7,23,38] [] 783422 ⟨1137373,57739,243514,243514⟩ ⟨1140440,57804,244180,244298⟩
private def v412 := z 26 135 [9,33,2,17,4,0,8,7,28,50] [] 783422 ⟨1140976,57804,244298,244298⟩ ⟨1144827,58101,245118,245150⟩
private def v413 := z 27 134 [9,23,28,7,8,0,4,17,2,33] [] 572312 ⟨1145038,58111,245160,245265⟩ ⟨1147845,58209,245752,245975⟩
private def v414 := z 28 115 [38,2,13,17,4,0,8,7,23] [] 524288 ⟨1148797,58209,245974,245975⟩ ⟨1151619,58334,246578,246579⟩
private def v415 := z 26 135 [35,38,2,17,4,0,8,7,6,9] [] 1048448 ⟨1155667,58413,247467,247520⟩ ⟨1158207,58475,248006,248017⟩
private def v416 := z 28 111 [104,2,17,4,0,7,6,33] [] 524288 ⟨1151781,58392,246609,246747⟩ ⟨1154243,58413,247150,247520⟩
private def v417 := z 29 110 [14,28,6,7,8,0,4,13,2] [v407,v408,v391,v409,v410] 524288 ⟨1072631,55462,229589,229629⟩ ⟨1134386,57695,242867,242869⟩
private def v418 := z 29 110 [23,28,7,8,0,4,17,13,2] [v411,v412,v413,v414] 524288 ⟨1135957,57712,243200,243201⟩ ⟨1151778,58392,246608,246747⟩
private def v419 := z 27 108 [38,23,7,8,0,4,14,33] [] 572312 ⟨1161884,58573,248731,248742⟩ ⟨1164223,58584,249230,249249⟩
private def v420 := z 28 103 [33,14,4,0,8,7,28,23] [v419] 524288 ⟨1161009,58544,248564,248564⟩ ⟨1166118,58680,249627,249756⟩
private def v421 := z 29 94 [75,28,6,7,8,13,14] [] 524288 ⟨1158458,58534,248054,248062⟩ ⟨1161006,58544,248563,248564⟩
private def v422 := z 30 105 [2,13,17,4,0,8,7,6,28] [v417,v418,v416,v415] 391712 ⟨1072623,55462,229588,229629⟩ ⟨1158450,58534,248053,248062⟩
private def v423 := z 30 93 [14,13,4,0,8,7,6,28] [v421,v420] 391712 ⟨1158450,58534,248053,248062⟩ ⟨1169837,58999,250396,250492⟩
private def v424 := z 28 125 [9,59,17,11,4,0,8,7,12,2] [] 572312 ⟨1171561,59039,250730,250730⟩ ⟨1174822,59259,251443,251450⟩
private def v425 := z 26 129 [21,75,2,13,11,8,7,12,14] [] 3995648 ⟨1176691,59352,251856,251856⟩ ⟨1178854,59496,252300,252300⟩
private def v426 := z 22 155 [76,45,21,40,13,4,0,8,7,36] [] 66572384 ⟨1184549,59816,253517,253517⟩ ⟨1186870,60095,253979,254197⟩
private def v427 := z 24 139 [45,21,40,2,13,4,0,8,7,12] [v426] 4194272 ⟨1184519,59816,253512,253517⟩ ⟨1189201,60102,254500,254556⟩
private def v428 := z 25 136 [52,14,12,8,4,13,2,40,21] [] 3109214 ⟨1189371,60102,254539,254556⟩ ⟨1192009,60181,255141,255386⟩
private def v429 := z 23 140 [53,9,12,8,4,13,2,40,45] [] 6152192 ⟨1193956,60184,255559,255559⟩ ⟨1197060,60301,256239,256469⟩
private def v430 := z 24 139 [45,40,2,13,4,8,12,9,52] [v429] 4194272 ⟨1193951,60184,255558,255559⟩ ⟨1199539,60335,256770,256771⟩
private def v431 := z 26 137 [47,40,2,13,4,0,8,7,12,9] [v430] 2289248 ⟨1192478,60181,255246,255386⟩ ⟨1200904,60396,257068,257070⟩
private def v432 := z 27 134 [9,14,12,7,8,0,4,13,2,40] [v427,v428,v431] 1236728 ⟨1182279,59771,253004,253017⟩ ⟨1201287,60399,257152,257225⟩
private def v433 := z 25 136 [21,14,12,0,4,11,2,33,65] [] 1236728 ⟨1203099,60446,257541,257638⟩ ⟨1204999,60525,257945,257947⟩
private def v434 := z 20 167 [76,36,35,11,0,8,7,21,45,42] [] 49217528 ⟨1211078,60790,259251,259252⟩ ⟨1213355,60884,259712,259766⟩
private def v435 := z 18 165 [153,76,11,4,0,8,7,21,45,77] [] 255721472 ⟨1216663,60925,260420,261165⟩ ⟨1219678,60925,261081,261165⟩
private def v436 := z 21 156 [42,45,21,12,7,8,0,11,35,36] [v434] 11721608 ⟨1210708,60763,259167,259167⟩ ⟨1215426,60891,260126,260126⟩
private def v437 := z 19 180 [76,42,106,21,7,8,0,47,36,93] [] 66572384 ⟨1221182,60991,261404,261404⟩ ⟨1223423,61057,261899,261972⟩
private def v438 := z 23 142 [143,21,12,0,4,11,2,35,47] [] 6152192 ⟨1206740,60668,258325,258325⟩ ⟨1209315,60681,258884,258933⟩
private def v439 := z 23 138 [45,21,12,7,8,0,4,11,2,35] [v436,v435] 6152192 ⟨1209315,60681,258884,258933⟩ ⟨1220815,60957,261319,261341⟩
private def v440 := z 21 154 [42,53,21,14,12,8,11,35,36] [] 11721608 ⟨1229705,61578,263272,263532⟩ ⟨1233281,61667,264035,264065⟩
private def v441 := z 22 141 [36,35,11,4,8,12,14,21,53] [v440] 6267368 ⟨1227061,61281,262681,262769⟩ ⟨1233400,61667,264065,264065⟩
private def v442 := z 24 135 [52,35,2,11,4,8,12,14,21] [v441] 3995648 ⟨1224879,61126,262194,262194⟩ ⟨1234553,61746,264324,264339⟩
private def v443 := z 19 164 [78,42,45,9,12,8,11,53,93] [] 200555744 ⟨1238676,61847,265201,265203⟩ ⟨1241267,61859,265767,265939⟩
private def v444 := z 21 152 [42,45,9,12,8,11,2,35,53] [v443] 13631384 ⟨1236815,61776,264801,264801⟩ ⟨1241769,61859,265866,265939⟩
private def v445 := z 22 139 [53,35,2,11,4,8,12,9,45] [v444] 6267368 ⟨1234659,61748,264351,264388⟩ ⟨1242087,61878,265943,265997⟩
private def v446 := z 22 149 [106,52,35,2,4,8,12,9,45] [] 6267368 ⟨1242207,61878,265970,265997⟩ ⟨1244847,61943,266520,266810⟩
private def v447 := z 23 138 [53,47,9,12,8,4,11,2,35] [] 4194272 ⟨1247452,61968,267044,267046⟩ ⟨1250036,62092,267624,267631⟩
private def v448 := z 25 136 [47,9,12,7,8,0,4,11,2,35] [v445,v446,v447] 2289248 ⟨1234639,61748,264348,264388⟩ ⟨1250847,62120,267807,267862⟩
private def v449 := z 26 135 [65,33,2,11,4,0,12,14,9] [v433] 1236728 ⟨1201640,60401,257228,257267⟩ ⟨1205866,60579,258132,258134⟩
private def v450 := z 26 133 [35,2,11,4,0,8,7,12,14,9] [v438,v439,v437,v442,v448] 1236728 ⟨1205866,60579,258132,258134⟩ ⟨1250928,62120,267825,267862⟩
private def v451 := z 28 109 [75,2,13,11,8,7,12,14] [v425] 524288 ⟨1176563,59344,251830,251833⟩ ⟨1180972,59739,252717,252844⟩
private def v452 := z 28 113 [33,2,11,4,0,8,7,12,14] [v449,v450] 524288 ⟨1201624,60401,257226,257267⟩ ⟨1253717,62214,268415,268419⟩
private def v453 := z 30 89 [59,17,11,4,0,8,7,12] [v424] 249728 ⟨1170518,59020,250529,250664⟩ ⟨1176547,59344,251828,251833⟩
private def v454 := z 31 88 [28,6,7,8,0,4,17,13] [v388,v422,v423] 97928 ⟨1068529,55424,228741,228794⟩ ⟨1170511,59020,250528,250664⟩
private def v455 := z 34 71 [34,17,11,4,0,8,7] [v454,v453,v451,v432,v452] 8192 ⟨1067723,55409,228576,228658⟩ ⟨1255173,62350,268714,268727⟩
private def v456 := z 25 148 [107,25,38,20,8,1,0,24,9,36] [] 33554168 ⟨1261056,62842,269932,269932⟩ ⟨1263247,63062,270402,270486⟩
private def v457 := z 27 132 [136,38,6,20,8,1,0,24,2,9] [] 4194272 ⟨1256399,62484,268975,268975⟩ ⟨1258153,62729,269325,269333⟩
private def v458 := z 27 132 [25,38,20,8,1,0,34,24,2,9] [v456] 4194272 ⟨1260303,62816,269763,269839⟩ ⟨1265768,63384,270953,270989⟩
private def v459 := z 27 126 [21,38,6,20,8,1,0,34,24,2] [] 4194272 ⟨1265768,63384,270953,270989⟩ ⟨1268934,63645,271614,271625⟩
private def v460 := z 29 106 [38,6,20,8,1,0,34,24,2] [v457,v458,v459] 1004744 ⟨1256384,62484,268973,268975⟩ ⟨1270082,63688,271870,271879⟩
private def v461 := z 29 120 [9,28,6,20,8,1,0,34,24,2] [] 1004744 ⟨1270082,63688,271870,271879⟩ ⟨1273097,63993,272515,272555⟩
private def v462 := z 30 99 [2,24,34,11,0,1,8,20,12] [] 249728 ⟨1274295,64105,272791,272846⟩ ⟨1278023,64376,273573,273738⟩
private def v463 := z 26 119 [38,14,59,0,1,8,20,2,23] [] 624728 ⟨1281916,64446,274372,274491⟩ ⟨1283943,64557,274804,274844⟩
private def v464 := z 30 87 [59,17,0,1,8,20,6,28] [v463] 154592 ⟨1280293,64387,274044,274051⟩ ⟨1286111,64661,275263,275372⟩
private def v465 := z 32 81 [13,17,11,0,1,8,20,6] [v464] 16382 ⟨1278042,64376,273577,273738⟩ ⟨1286980,64665,275451,275458⟩
private def v466 := z 33 80 [6,20,8,1,0,11,17,34] [v460,v461,v462,v465] 12242 ⟨1255204,62350,268720,268727⟩ ⟨1286993,64665,275455,275458⟩
private def v467 := z 27 114 [38,2,20,8,0,15,7,60,23] [] 524288 ⟨1290922,64762,276317,276317⟩ ⟨1293007,64895,276774,276774⟩
private def v468 := z 36 59 [56,11,4,15,1,43] [v384,v387,v386] 6008 ⟨1049863,54722,224723,224872⟩ ⟨1067020,55335,228416,228421⟩
private def v469 := z 36 65 [7,11,4,15,0,8,43] [v467] 6008 ⟨1288301,64732,275745,275962⟩ ⟨1293533,64974,276882,277065⟩
private def v470 := z 31 84 [13,7,56,3,17,20,6] [] 16382 ⟨1295540,64989,277289,277870⟩ ⟨1299206,65030,278052,278135⟩
private def v471 := z 38 57 [11,4,15,0,1,8,51] [v468,v455,v466,v469] 4832 ⟨1049851,54722,224721,224872⟩ ⟨1294906,64978,277162,277188⟩
private def v472 := z 39 51 [69,3,0,15,27,4] [v334,v333] 1952 ⟨907814,48235,194749,194753⟩ ⟨916273,48467,196558,196575⟩
private def v473 := z 40 49 [30,27,15,0,5,1,8] [v332,v330,v327,v328,v331] 1532 ⟨760256,40549,163418,163435⟩ ⟨907809,48235,194748,194753⟩
private def v474 := z 41 45 [8,1,5,3,0,15,29] [v270,v247,v268,v269] 752 ⟨617932,35966,133184,133384⟩ ⟨726583,39706,156221,156227⟩
private def v475 := z 41 40 [8,5,3,0,15,66] [v271,v279,v278] 752 ⟨726583,39706,156221,156227⟩ ⟨755643,40466,162451,162455⟩
private def v476 := z 41 46 [8,1,5,3,0,15,27] [v473,v472,v342,v336,v341,v343,v382,v471,v470] 752 ⟨760250,40549,163417,163435⟩ ⟨1299940,65034,278210,278210⟩
private def v477 := z 43 30 [8,1,5,3,79] [] 192 ⟨615341,35919,132616,132622⟩ ⟨617920,35944,133182,133183⟩
private def v478 := m 45 1 28 [8,31,109,1,5] [v1,v0,v231,v477,v474,v475,v280,v476] [v229,v230] 0 ⟨0,1,0,1⟩ ⟨1300618,65207,278368,endIndex⟩

theorem closed_45_47_1_268435456_13_19_31_43_47 :
    MathFleet.W114.Derives 45 47 1 268435456 {13,19,31,43,47} := by
  have h := v478.proof
  change MathFleet.W114.Derives 45 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset at h
  have e : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide
  exact e ▸ h

end MathFleet.W114.Branch47Upper

/-! The finite witness for the 19 to 31 to 43 branch in TheBarLab's reduction #94062. -/

namespace OMA

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply MathFleet.W114.target_iff_hasWitness.mpr
  apply MathFleet.W114.derives_hasWitness
  exact MathFleet.W114.SmallForest.finish43
    MathFleet.W114.Branch47Upper.closed_45_47_1_268435456_13_19_31_43_47

end OMA
