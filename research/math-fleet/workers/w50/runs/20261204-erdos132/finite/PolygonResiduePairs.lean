import PolygonFieldTable
import SmallRingWitnessData

namespace Erdos132.PolygonResiduePairs

open Finset Erdos132.PolygonPolynomial Erdos132.PolygonFieldTable
open Erdos132.CyclotomicRadiusWitness
open Erdos132.SmallRingWitnessData
open scoped Classical

def resultantExpr (c h d v : Expr) : Expr :=
  .add (.sub (.mul d d) (.mul (.mul c d) v)) (.mul h (.mul v v))

/-- A modular nonzero value is a quick necessary screen before the
exact quotient identity for a zero coefficient. -/
def certifiedZero (F : FieldData) (x : Expr) : Bool :=
  decide (x.value (F.residue : ZMod F.prime) = 0) && x.zeroCheck F.relation

def exclude (F : FieldData) (c h d v : Expr) : Bool :=
  decide ((resultantExpr c h d v).value (F.residue : ZMod F.prime) ≠ 0) ||
    (decide (v.value (F.residue : ZMod F.prime) ≠ 0) &&
      ((certifiedZero F d || certifiedZero F (.sub d v)) || certifiedZero F (.add d v)))

private theorem certifiedZero_sound (F : FieldData) {z : ℂ} (root : evalCoeffs z F.relation=0)
    (x : Expr) (test : certifiedZero F x = true) : x.value z = 0 := by
  simp only [certifiedZero,Bool.and_eq_true] at test
  exact x.zeroCheck_sound z F.relation root test.2

theorem exclude_sound (F : FieldData) (verified : valid F = true) (pos : 0 < F.order)
    {z : ℂ} (primitive : IsPrimitiveRoot z F.order) (c h d v : Expr)
    (code : exclude F c h d v = true) : Excluded (c.value z) (h.value z) (d.value z) (v.value z) := by
  obtain ⟨root,modroot⟩ := sound F verified primitive
  simp only [exclude,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at code
  rcases code with nz|⟨nonzero,rest⟩
  · left
    have proved := (resultantExpr c h d v).nonzero pos primitive _ modroot nz
    simpa only [resultantExpr,Expr.value,pow_two] using proved
  · right
    refine ⟨v.nonzero pos primitive _ modroot nonzero,?_⟩
    rcases rest with (dz|relative)|opposite
    · exact Or.inl (certifiedZero_sound F root d dz)
    · have eq := certifiedZero_sound F root (.sub d v) relative
      exact Or.inr (Or.inl (sub_eq_zero.mp eq))
    · have eq := certifiedZero_sound F root (.add d v) opposite
      exact Or.inr (Or.inr (by
        change d.value z+v.value z=0 at eq
        linear_combination eq))

structure Sector where
  quadratic : Expr
  linear : Expr
  constant : Expr
  weight : ℕ
  deriving Inhabited, Repr

def twiceCos (order e : ℕ) : Expr := .add (.power e) (.power (order-e))
def chord (order e : ℕ) : Expr := .sub (.lit 2) (twiceCos order e)

def fixedSector (n s k : ℕ) : Sector :=
  ⟨.lit 0,.lit 0,chord (2*n) (2*k*(n/s)),if 2*k=s then s/2 else s⟩

def variableSector (n s k : ℕ) : Sector :=
  ⟨chord (2*n) (2*k*(n/s)),.lit 0,.lit 0,if 2*k=s then s/2 else s⟩

def crossSector (n m phase j : ℕ) : Sector :=
  let e := 2*j+phase
  ⟨.lit 1,.sub (.lit 0) (twiceCos (2*n) e),.lit 1,if e=0 ∨ e=n then m else 2*m⟩

/-- The two internal blocks followed by the cross block, using the order of
the larger polygon as the common exponent denominator. -/
def sectors (n m phase fixed : ℕ) : List Sector :=
  let movingOrder := if fixed=n then m else n
  (List.range (fixed/2)).map (fun i => fixedSector n fixed (i+1)) ++
    (List.range (movingOrder/2)).map (fun i => variableSector n movingOrder (i+1)) ++
    (List.range ((n+2-phase)/2)).map (crossSector n m phase)

def Sector.magnitude (s : Sector) (z r : ℂ) : ℂ :=
  s.quadratic.value z*r^2+s.linear.value z*r+s.constant.value z

def Sector.slope (s : Sector) (c : Expr) : Expr := .add (.mul s.quadratic c) s.linear
def Sector.intercept (s : Sector) (h : Expr) : Expr := .sub s.constant (.mul s.quadratic h)

def pairExcluded (F : FieldData) (c h : Expr) (s t : Sector) : Bool :=
  exclude F c h (.sub (t.intercept h) (s.intercept h)) (.sub (s.slope c) (t.slope c))

theorem pairExcluded_sound (F : FieldData) (verified : valid F = true) (pos : 0 < F.order)
    {z : ℂ} (primitive : IsPrimitiveRoot z F.order) (c h : Expr) (s t : Sector)
    {r : ℂ} (radius : r^2-c.value z*r+h.value z=0) (r0 : r ≠ 0) (r1 : r ≠ 1) (rm : r ≠ -1)
    (code : pairExcluded F c h s t = true) : s.magnitude z r ≠ t.magnitude z r := by
  let f (a : Sector) : Form ℂ := ⟨(a.slope c).value z,(a.intercept h).value z⟩
  have eq (a : Sector) : a.magnitude z r = (f a).val r :=
    reduce_quadratic r (c.value z) (h.value z) (a.quadratic.value z)
      (a.linear.value z) (a.constant.value z) radius
  rw [eq s,eq t]
  apply no_meeting (f s) (f t) radius r0 r1 rm
  have certified := exclude_sound F verified pos primitive c h
    (.sub (t.intercept h) (s.intercept h)) (.sub (s.slope c) (t.slope c)) code
  change Excluded (c.value z) (h.value z)
    ((t.intercept h).value z-(s.intercept h).value z)
    ((s.slope c).value z-(t.slope c).value z)
  exact certified

/-- Most rows only need a resultant modulo the finite prime. The remaining
rows additionally check that a meeting would force 0, 1 or -1 as the radius. -/
def checkPair (precise : Bool) (F : FieldData) (c h : Expr) (s t : Sector) : Bool :=
  if precise then pairExcluded F c h s t else
    decide ((resultantExpr c h (.sub (t.intercept h) (s.intercept h))
      (.sub (s.slope c) (t.slope c))).value (F.residue : ZMod F.prime) ≠ 0)

private theorem checkPair_implies (precise : Bool) (F : FieldData) (c h : Expr) (s t : Sector)
    (check : checkPair precise F c h s t = true) : pairExcluded F c h s t = true := by
  cases precise with
  | false =>
    unfold pairExcluded exclude
    simp only [Bool.or_eq_true]
    exact Or.inl check
  | true => exact check

/-- A weight upper bound that holds at every allowed radius satisfying one
first cross/internal equality. -/
def budget (precise : Bool) (F : FieldData) (c h : Expr) (row : Sector) (entries : List Sector) : ℕ :=
  (entries.map (fun s => if checkPair precise F c h row s then 0 else s.weight)).sum

noncomputable def actualBudget (row : Sector) (entries : List Sector) (z r : ℂ) : ℕ :=
  (entries.map (fun s => if row.magnitude z r = s.magnitude z r then s.weight else 0)).sum

theorem budget_sound (precise : Bool) (F : FieldData) (verified : valid F = true) (pos : 0 < F.order)
    {z : ℂ} (primitive : IsPrimitiveRoot z F.order) (c h : Expr) (row : Sector) (entries : List Sector)
    {r : ℂ} (radius : r^2-c.value z*r+h.value z=0) (r0 : r ≠ 0) (r1 : r ≠ 1) (rm : r ≠ -1) :
    actualBudget row entries z r ≤ budget precise F c h row entries := by
  induction entries with
  | nil => exact Nat.le_refl 0
  | cons s l ih =>
    have one : (if row.magnitude z r = s.magnitude z r then s.weight else 0) ≤
        (if checkPair precise F c h row s then 0 else s.weight) := by
      cases e : checkPair precise F c h row s with
      | false => split <;> simp
      | true =>
        have neq := pairExcluded_sound F verified pos primitive c h row s radius r0 r1 rm (checkPair_implies precise F c h row s e)
        simp [neq]
    simpa only [actualBudget,budget,List.map_cons,List.sum_cons] using Nat.add_le_add one ih

def firstCos (n phase : ℕ) (w : Witness) : Expr := twiceCos (2*n) (2*w.crossIndex+phase)
def firstConstant (n : ℕ) (w : Witness) : Expr :=
  .sub (.lit 1) (chord (2*n) (2*(w.internalIndex+1)*(n/w.fixedOrder)))

def verifiesWith (precise : Bool) (F : FieldData) (n m phase : ℕ) (w : Witness) : Bool :=
  let entries := sectors n m phase w.fixedOrder
  let c := firstCos n phase w
  let h := firstConstant n w
  let a := (entries[w.first]?).getD default
  let b := (entries[w.second]?).getD default
  let ids := decide (w.first < entries.length ∧ w.second < entries.length)
  ((ids && checkPair precise F c h a b) && decide (budget precise F c h a entries ≤ n+m)) &&
    decide (budget precise F c h b entries ≤ n+m)

def verifies (F : FieldData) (n m phase : ℕ) (w : Witness) : Bool :=
  verifiesWith false F n m phase w || verifiesWith true F n m phase w

/-- The stored sector identifiers produce two actual, distinct values of
small physical weight at every root of the specified first equality. -/
theorem certified_rows (F : FieldData) (verified : valid F = true) (pos : 0 < F.order)
    {z : ℂ} (primitive : IsPrimitiveRoot z F.order) (n m phase : ℕ) (w : Witness)
    (check : verifies F n m phase w = true) {r : ℂ}
    (radius : r^2-(firstCos n phase w).value z*r+(firstConstant n w).value z=0)
    (r0 : r ≠ 0) (r1 : r ≠ 1) (rm : r ≠ -1) :
    let rows := sectors n m phase w.fixedOrder
    let a := (rows[w.first]?).getD default
    let b := (rows[w.second]?).getD default
    w.first < rows.length ∧ w.second < rows.length ∧ a.magnitude z r ≠ b.magnitude z r ∧
      actualBudget a rows z r ≤ n+m ∧ actualBudget b rows z r ≤ n+m := by
  let rows := sectors n m phase w.fixedOrder
  let a := (rows[w.first]?).getD default
  let b := (rows[w.second]?).getD default
  let c := firstCos n phase w
  let h := firstConstant n w
  have chosen : ∃ precise : Bool, verifiesWith precise F n m phase w = true := by
    simp only [verifies,Bool.or_eq_true] at check
    rcases check with cheap|full
    · exact ⟨false,cheap⟩
    · exact ⟨true,full⟩
  obtain ⟨mode,good⟩ := chosen
  change (((decide (w.first < rows.length ∧ w.second < rows.length) && checkPair mode F c h a b) &&
    decide (budget mode F c h a rows ≤ n+m)) && decide (budget mode F c h b rows ≤ n+m)) = true at good
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨i,j⟩,ne⟩,smallA⟩,smallB⟩ := good
  refine ⟨i,j,pairExcluded_sound F verified pos primitive c h a b radius r0 r1 rm
    (checkPair_implies mode F c h a b ne),?_,?_⟩
  · exact (budget_sound mode F verified pos primitive c h a rows radius r0 r1 rm).trans smallA
  · exact (budget_sound mode F verified pos primitive c h b rows radius r0 r1 rm).trans smallB

end Erdos132.PolygonResiduePairs
#print axioms Erdos132.PolygonResiduePairs.exclude_sound
#print axioms Erdos132.PolygonResiduePairs.pairExcluded_sound
#print axioms Erdos132.PolygonResiduePairs.budget_sound
#print axioms Erdos132.PolygonResiduePairs.certified_rows
