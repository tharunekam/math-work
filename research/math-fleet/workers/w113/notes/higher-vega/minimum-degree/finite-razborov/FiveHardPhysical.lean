prelude
import FiveHardGuard
import Init.Omega
import Init.Data.List.Basic
namespace W113.FiveHardPhysical
open W113.FiveHardGuard

structure Profile where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  deriving DecidableEq

structure Sites (V : Type) where
  m0 : V
  m1 : V
  m2 : V
  m3 : V
  m4 : V
  m5 : V
  m6 : V
  m7 : V
  m8 : V
  m9 : V
  m10 : V
  h0 : V
  h1 : V
  h2 : V
  h3 : V
  h4 : V

/-- The twenty Grötzsch edges and four observed neighbors of each hard representative. -/
structure Marked {V : Type} (E : V → V → Bool) (s : Sites V) : Prop where
  a0_1 : E s.m0 s.m1 = true
  a0_4 : E s.m0 s.m4 = true
  a0_6 : E s.m0 s.m6 = true
  a0_9 : E s.m0 s.m9 = true
  a1_2 : E s.m1 s.m2 = true
  a1_5 : E s.m1 s.m5 = true
  a1_7 : E s.m1 s.m7 = true
  a2_3 : E s.m2 s.m3 = true
  a2_6 : E s.m2 s.m6 = true
  a2_8 : E s.m2 s.m8 = true
  a3_4 : E s.m3 s.m4 = true
  a3_7 : E s.m3 s.m7 = true
  a3_9 : E s.m3 s.m9 = true
  a4_5 : E s.m4 s.m5 = true
  a4_8 : E s.m4 s.m8 = true
  a5_10 : E s.m5 s.m10 = true
  a6_10 : E s.m6 s.m10 = true
  a7_10 : E s.m7 s.m10 = true
  a8_10 : E s.m8 s.m10 = true
  a9_10 : E s.m9 s.m10 = true
  r0_0 : E s.h0 s.m0 = true
  r0_5 : E s.h0 s.m5 = true
  r0_7 : E s.h0 s.m7 = true
  r0_8 : E s.h0 s.m8 = true
  r1_1 : E s.h1 s.m1 = true
  r1_6 : E s.h1 s.m6 = true
  r1_8 : E s.h1 s.m8 = true
  r1_9 : E s.h1 s.m9 = true
  r2_2 : E s.h2 s.m2 = true
  r2_5 : E s.h2 s.m5 = true
  r2_7 : E s.h2 s.m7 = true
  r2_9 : E s.h2 s.m9 = true
  r3_3 : E s.h3 s.m3 = true
  r3_5 : E s.h3 s.m5 = true
  r3_6 : E s.h3 s.m6 = true
  r3_8 : E s.h3 s.m8 = true
  r4_4 : E s.h4 s.m4 = true
  r4_6 : E s.h4 s.m6 = true
  r4_7 : E s.h4 s.m7 = true
  r4_9 : E s.h4 s.m9 = true

/-- Triangle-freeness for Boolean symmetric adjacency in the orientation used below. -/
def TriangleRule {V : Type} (E : V → V → Bool) : Prop :=
  ∀ x y z, E x y = true → E y z = true → E x z = false

def profile {V : Type} (E : V → V → Bool) (s : Sites V) (x : V) : Profile :=
  ⟨E x s.m0, E x s.m1, E x s.m2, E x s.m3, E x s.m4, E x s.m5, E x s.m6, E x s.m7, E x s.m8, E x s.m9, E x s.m10⟩

def hardProfile0 : Profile := ⟨true, false, false, false, false, true, false, true, true, false, false⟩
def hardProfile1 : Profile := ⟨false, true, false, false, false, false, true, false, true, true, false⟩
def hardProfile2 : Profile := ⟨false, false, true, false, false, true, false, true, false, true, false⟩
def hardProfile3 : Profile := ⟨false, false, false, true, false, true, true, false, true, false, false⟩
def hardProfile4 : Profile := ⟨false, false, false, false, true, false, true, true, false, true, false⟩

def hardLoss (p : Profile) : Nat :=
  if p = hardProfile0 then 1 else if p = hardProfile1 then 1 else if p = hardProfile2 then 1 else if p = hardProfile3 then 1 else if p = hardProfile4 then 1 else 0

theorem scoreWithLoss (p : Profile) (h : legal (p.b0) (p.b1) (p.b2) (p.b3) (p.b4) (p.b5) (p.b6) (p.b7) (p.b8) (p.b9) (p.b10) = true) :
    score (p.b0) (p.b1) (p.b2) (p.b3) (p.b4) (p.b5) (p.b6) (p.b7) (p.b8) (p.b9) (p.b10) + hardLoss p ≤ 5 := by
  by_cases v0 : p = hardProfile0
  · subst p; decide
  by_cases v1 : p = hardProfile1
  · subst p; decide
  by_cases v2 : p = hardProfile2
  · subst p; decide
  by_cases v3 : p = hardProfile3
  · subst p; decide
  by_cases v4 : p = hardProfile4
  · subst p; decide
  simpa only [hardLoss, v0, v1, v2, v3, v4, if_false, Nat.add_zero] using
    (mask_score (p.b0) (p.b1) (p.b2) (p.b3) (p.b4) (p.b5) (p.b6) (p.b7) (p.b8) (p.b9) (p.b10) h)

theorem forbidden {V : Type} {E : V → V → Bool} (tri : TriangleRule E)
    {x i j : V} (e : E i j = true) : (!(E x i && E x j)) = true := by
  cases h : E x i with
  | false => rfl
  | true => rw [tri x i j h e]; rfl

def incident {V : Type} (E : V → V → Bool) (s : Sites V) (x : V) : Nat :=
  count (E x s.m0) + count (E x s.m1) + count (E x s.m2) + count (E x s.m3) + count (E x s.m4) + count (E x s.m5) + count (E x s.m6) + count (E x s.m7) + count (E x s.m8) + count (E x s.m9) + count (E x s.h0) + count (E x s.h1) + count (E x s.h2) + count (E x s.h3) + count (E x s.h4)

private theorem combineRows {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem incident_loss {V : Type} (E : V → V → Bool) (s : Sites V)
    (tri : TriangleRule E) (marks : Marked E s) (x : V) :
    incident E s x + hardLoss (profile E s x) ≤ 5 := by
  have legalRow : legal (E x s.m0) (E x s.m1) (E x s.m2) (E x s.m3) (E x s.m4) (E x s.m5) (E x s.m6) (E x s.m7) (E x s.m8) (E x s.m9) (E x s.m10) = true := by
    exact combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows ((forbidden tri (x := x) marks.a0_1)) (forbidden tri (x := x) marks.a0_4)) (forbidden tri (x := x) marks.a0_6)) (forbidden tri (x := x) marks.a0_9)) (forbidden tri (x := x) marks.a1_2)) (forbidden tri (x := x) marks.a1_5)) (forbidden tri (x := x) marks.a1_7)) (forbidden tri (x := x) marks.a2_3)) (forbidden tri (x := x) marks.a2_6)) (forbidden tri (x := x) marks.a2_8)) (forbidden tri (x := x) marks.a3_4)) (forbidden tri (x := x) marks.a3_7)) (forbidden tri (x := x) marks.a3_9)) (forbidden tri (x := x) marks.a4_5)) (forbidden tri (x := x) marks.a4_8)) (forbidden tri (x := x) marks.a5_10)) (forbidden tri (x := x) marks.a6_10)) (forbidden tri (x := x) marks.a7_10)) (forbidden tri (x := x) marks.a8_10)) (forbidden tri (x := x) marks.a9_10)
  have c0 : count (E x s.h0) ≤ count (!(E x s.m0) && !(E x s.m5) && !(E x s.m7) && !(E x s.m8)) := by
    cases e : E x s.h0 with
    | false => exact Nat.zero_le _
    | true =>
      rw [tri x s.h0 s.m0 e marks.r0_0, tri x s.h0 s.m5 e marks.r0_5, tri x s.h0 s.m7 e marks.r0_7, tri x s.h0 s.m8 e marks.r0_8]
      decide
  have c1 : count (E x s.h1) ≤ count (!(E x s.m1) && !(E x s.m6) && !(E x s.m8) && !(E x s.m9)) := by
    cases e : E x s.h1 with
    | false => exact Nat.zero_le _
    | true =>
      rw [tri x s.h1 s.m1 e marks.r1_1, tri x s.h1 s.m6 e marks.r1_6, tri x s.h1 s.m8 e marks.r1_8, tri x s.h1 s.m9 e marks.r1_9]
      decide
  have c2 : count (E x s.h2) ≤ count (!(E x s.m2) && !(E x s.m5) && !(E x s.m7) && !(E x s.m9)) := by
    cases e : E x s.h2 with
    | false => exact Nat.zero_le _
    | true =>
      rw [tri x s.h2 s.m2 e marks.r2_2, tri x s.h2 s.m5 e marks.r2_5, tri x s.h2 s.m7 e marks.r2_7, tri x s.h2 s.m9 e marks.r2_9]
      decide
  have c3 : count (E x s.h3) ≤ count (!(E x s.m3) && !(E x s.m5) && !(E x s.m6) && !(E x s.m8)) := by
    cases e : E x s.h3 with
    | false => exact Nat.zero_le _
    | true =>
      rw [tri x s.h3 s.m3 e marks.r3_3, tri x s.h3 s.m5 e marks.r3_5, tri x s.h3 s.m6 e marks.r3_6, tri x s.h3 s.m8 e marks.r3_8]
      decide
  have c4 : count (E x s.h4) ≤ count (!(E x s.m4) && !(E x s.m6) && !(E x s.m7) && !(E x s.m9)) := by
    cases e : E x s.h4 with
    | false => exact Nat.zero_le _
    | true =>
      rw [tri x s.h4 s.m4 e marks.r4_4, tri x s.h4 s.m6 e marks.r4_6, tri x s.h4 s.m7 e marks.r4_7, tri x s.h4 s.m9 e marks.r4_9]
      decide
  have b := scoreWithLoss (profile E s x) legalRow
  change score (E x s.m0) (E x s.m1) (E x s.m2) (E x s.m3) (E x s.m4) (E x s.m5) (E x s.m6) (E x s.m7) (E x s.m8) (E x s.m9) (E x s.m10) + hardLoss (profile E s x) ≤ 5 at b
  unfold score at b
  unfold incident
  omega

def degree {V : Type} (E : V → V → Bool) : List V → V → Nat
  | [], _ => 0
  | x :: xs, v => count (E x v) + degree E xs v

def hardCount {V : Type} (E : V → V → Bool) (s : Sites V) : List V → Nat
  | [] => 0
  | x :: xs => hardLoss (profile E s x) + hardCount E s xs

def totalDegree {V : Type} (E : V → V → Bool) (s : Sites V) (xs : List V) : Nat :=
  degree E xs s.m0 + degree E xs s.m1 + degree E xs s.m2 + degree E xs s.m3 + degree E xs s.m4 + degree E xs s.m5 + degree E xs s.m6 + degree E xs s.m7 + degree E xs s.m8 + degree E xs s.m9 + degree E xs s.h0 + degree E xs s.h1 + degree E xs s.h2 + degree E xs s.h3 + degree E xs s.h4

/-- Counting by the physical vertices gives the full integral bound with all hard-class losses. -/
theorem total_bound {V : Type} (E : V → V → Bool) (s : Sites V)
    (tri : TriangleRule E) (marks : Marked E s) (xs : List V) :
    totalDegree E s xs + hardCount E s xs ≤ 5 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have one := incident_loss E s tri marks x
    simp only [totalDegree, degree, hardCount, List.length_cons] at ih ⊢
    unfold incident at one
    omega

def column {V : Type} (s : Sites V) : Nat → V
  | 0 => s.m0
  | 1 => s.m1
  | 2 => s.m2
  | 3 => s.m3
  | 4 => s.m4
  | 5 => s.m5
  | 6 => s.m6
  | 7 => s.m7
  | 8 => s.m8
  | 9 => s.m9
  | 10 => s.h0
  | 11 => s.h1
  | 12 => s.h2
  | 13 => s.h3
  | _ => s.h4

theorem fifteen_degrees {V : Type} (E : V → V → Bool) (s : Sites V)
    (tri : TriangleRule E) (marks : Marked E s) (xs : List V) (d : Nat)
    (lower : ∀ i : Nat, i < 15 → d ≤ degree E xs (column s i)) :
    15*d + hardCount E s xs ≤ 5*xs.length := by
  have total := total_bound E s tri marks xs
  have l0 : d ≤ degree E xs s.m0 := lower 0 (by decide)
  have l1 : d ≤ degree E xs s.m1 := lower 1 (by decide)
  have l2 : d ≤ degree E xs s.m2 := lower 2 (by decide)
  have l3 : d ≤ degree E xs s.m3 := lower 3 (by decide)
  have l4 : d ≤ degree E xs s.m4 := lower 4 (by decide)
  have l5 : d ≤ degree E xs s.m5 := lower 5 (by decide)
  have l6 : d ≤ degree E xs s.m6 := lower 6 (by decide)
  have l7 : d ≤ degree E xs s.m7 := lower 7 (by decide)
  have l8 : d ≤ degree E xs s.m8 := lower 8 (by decide)
  have l9 : d ≤ degree E xs s.m9 := lower 9 (by decide)
  have l10 : d ≤ degree E xs s.h0 := lower 10 (by decide)
  have l11 : d ≤ degree E xs s.h1 := lower 11 (by decide)
  have l12 : d ≤ degree E xs s.h2 := lower 12 (by decide)
  have l13 : d ≤ degree E xs s.h3 := lower 13 (by decide)
  have l14 : d ≤ degree E xs s.h4 := lower 14 (by decide)
  unfold totalDegree at total
  omega

#print axioms incident_loss
#print axioms total_bound
#print axioms fifteen_degrees
end W113.FiveHardPhysical

