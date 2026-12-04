import Mathlib

namespace MathFleetLinearCover
open scoped BigOperators

/-- An integer affine form, interpreted as constant plus a real dot product. -/
structure Form (n : ℕ) where
  constant : ℤ
  coefficient : Fin n → ℤ

namespace Form
variable {n : ℕ}

def zero : Form n := ⟨0, fun _ => 0⟩
def add (a b : Form n) : Form n :=
  ⟨a.constant+b.constant, fun i => a.coefficient i+b.coefficient i⟩
def scale (k : ℕ) (a : Form n) : Form n :=
  ⟨(k : ℤ)*a.constant, fun i => (k : ℤ)*a.coefficient i⟩
def neg (a : Form n) : Form n :=
  ⟨-a.constant, fun i => -a.coefficient i⟩

noncomputable def eval (a : Form n) (w : Fin n → ℝ) : ℝ :=
  (a.constant : ℝ)+∑ i : Fin n, (a.coefficient i : ℝ)*w i

theorem eval_zero (w : Fin n → ℝ) : eval zero w = 0 := by
  simp [eval, zero]

theorem eval_add (a b : Form n) (w : Fin n → ℝ) :
    eval (add a b) w = eval a w+eval b w := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem eval_scale (k : ℕ) (a : Form n) (w : Fin n → ℝ) :
    eval (scale k a) w = (k : ℝ)*eval a w := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast,
    mul_add, Finset.mul_sum, mul_assoc]

theorem eval_neg (a : Form n) (w : Fin n → ℝ) :
    eval (neg a) w = -eval a w := by
  simp only [eval, neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

theorem eval_le_of_coefficients (a b : Form n) (w : Fin n → ℝ)
    (hcoeff : ∀ i, a.coefficient i = b.coefficient i)
    (hconstant : a.constant ≤ b.constant) : eval a w ≤ eval b w := by
  have hs : (∑ i : Fin n, (a.coefficient i : ℝ)*w i) =
      ∑ i : Fin n, (b.coefficient i : ℝ)*w i :=
    Finset.sum_congr rfl (fun i _ => by rw [hcoeff i])
  have hc : (a.constant : ℝ) ≤ (b.constant : ℝ) := by exact_mod_cast hconstant
  unfold eval
  rw [hs]
  linarith only [hc]

theorem eval_of_zero_coefficients (a : Form n) (w : Fin n → ℝ)
    (hcoeff : ∀ i, a.coefficient i = 0) : eval a w = (a.constant : ℝ) := by
  unfold eval
  simp_rw [hcoeff]
  simp

end Form

/-- A signed reference to a shared affine-row dictionary. -/
structure Atom (r : ℕ) where
  row : Fin r
  negative : Bool

def Atom.negate {r : ℕ} (a : Atom r) : Atom r := ⟨a.row, !a.negative⟩

/-- Strictness is attached only to assumptions; cell guards are weak. -/
structure Lit (r : ℕ) where
  atom : Atom r
  strict : Bool

def weak {r : ℕ} (a : Atom r) : Lit r := ⟨a, false⟩
def strong {r : ℕ} (a : Atom r) : Lit r := ⟨a, true⟩

def signedForm {n r : ℕ} (rows : Fin r → Form n) (a : Atom r) : Form n :=
  if a.negative then Form.neg (rows a.row) else rows a.row

noncomputable def evalAtom {n r : ℕ}
    (rows : Fin r → Form n) (a : Atom r) (w : Fin n → ℝ) : ℝ :=
  Form.eval (signedForm rows a) w

theorem evalAtom_negate {n r : ℕ}
    (rows : Fin r → Form n) (a : Atom r) (w : Fin n → ℝ) :
    evalAtom rows a.negate w = -evalAtom rows a w := by
  cases h : a.negative <;>
    simp [evalAtom, signedForm, Atom.negate, h, Form.eval_neg]

structure Constraint (n : ℕ) where
  form : Form n
  strict : Bool

def resolve {n r : ℕ} (rows : Fin r → Form n) (l : Lit r) : Constraint n :=
  ⟨signedForm rows l.atom, l.strict⟩

def HoldsConstraint {n : ℕ} (c : Constraint n) (w : Fin n → ℝ) : Prop :=
  0 ≤ Form.eval c.form w ∧ (c.strict = true → 0 < Form.eval c.form w)

def Holds {n r : ℕ} (rows : Fin r → Form n) (l : Lit r)
    (w : Fin n → ℝ) : Prop := HoldsConstraint (resolve rows l) w

def Satisfied {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (w : Fin n → ℝ) : Prop :=
  ∀ l ∈ ctx, Holds rows l w

theorem holds_weak {n r : ℕ} (rows : Fin r → Form n)
    (a : Atom r) (w : Fin n → ℝ) (h : 0 ≤ evalAtom rows a w) :
    Holds rows (weak a) w := by
  exact ⟨h, by simp [weak, resolve]⟩

theorem holds_strong {n r : ℕ} (rows : Fin r → Form n)
    (a : Atom r) (w : Fin n → ℝ) (h : 0 < evalAtom rows a w) :
    Holds rows (strong a) w := ⟨h.le, fun _ => h⟩

theorem satisfied_cons {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (l : Lit r) (w : Fin n → ℝ)
    (hl : Holds rows l w) (hctx : Satisfied rows ctx w) :
    Satisfied rows (l::ctx) w := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hl
  · exact hctx q hq

/-- Missing context indices resolve to a weak zero row, so malformed references
cannot introduce assumptions. -/
def lookup {n r : ℕ} (rows : Fin r → Form n) :
    List (Lit r) → ℕ → Constraint n
  | [], _ => ⟨Form.zero, false⟩
  | l::_, 0 => resolve rows l
  | _::ls, k+1 => lookup rows ls k

theorem lookup_holds {n r : ℕ}
    (rows : Fin r → Form n) (w : Fin n → ℝ) :
    ∀ ctx : List (Lit r), Satisfied rows ctx w →
      ∀ k, HoldsConstraint (lookup rows ctx k) w := by
  intro ctx
  induction ctx with
  | nil =>
      intro hctx k
      simp [lookup, HoldsConstraint, Form.eval_zero]
  | cons l ctx ih =>
      intro hctx k
      cases k with
      | zero => exact hctx l (by simp)
      | succ k =>
          apply ih ?_ k
          intro q hq
          exact hctx q (by simp [hq])

abbrev Term := ℕ × ℕ

def termAt : List Term → ℕ → Term
  | [], _ => (0, 0)
  | t::_, 0 => t
  | _::ts, k+1 => termAt ts k

def combination {n r : ℕ} (rows : Fin r → Form n) (ctx : List (Lit r)) :
    List Term → Form n
  | [] => Form.zero
  | t::ts => Form.add
      (Form.scale t.2 (lookup rows ctx t.1).form)
      (combination rows ctx ts)

theorem combination_nonneg {n r : ℕ}
    (rows : Fin r → Form n) (ctx : List (Lit r)) (w : Fin n → ℝ)
    (hctx : Satisfied rows ctx w) :
    ∀ terms, 0 ≤ Form.eval (combination rows ctx terms) w := by
  intro terms
  induction terms with
  | nil => simp [combination, Form.eval_zero]
  | cons t ts ih =>
      change 0 ≤ Form.eval
        (Form.add (Form.scale t.2 (lookup rows ctx t.1).form)
          (combination rows ctx ts)) w
      rw [Form.eval_add, Form.eval_scale]
      exact add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (lookup_holds rows w ctx hctx t.1).1) ih

theorem combination_pos {n r : ℕ}
    (rows : Fin r → Form n) (ctx : List (Lit r)) (w : Fin n → ℝ)
    (hctx : Satisfied rows ctx w) :
    ∀ terms k, 0 < (termAt terms k).2 →
      (lookup rows ctx (termAt terms k).1).strict = true →
      0 < Form.eval (combination rows ctx terms) w := by
  intro terms
  induction terms with
  | nil =>
      intro k hk hstrict
      simp [termAt] at hk
  | cons t ts ih =>
      intro k hk hstrict
      change 0 < Form.eval
        (Form.add (Form.scale t.2 (lookup rows ctx t.1).form)
          (combination rows ctx ts)) w
      rw [Form.eval_add, Form.eval_scale]
      cases k with
      | zero =>
          have ht : 0 < (t.2 : ℝ) := by
            change 0 < t.2 at hk
            exact_mod_cast hk
          have hr : 0 < Form.eval (lookup rows ctx t.1).form w :=
            (lookup_holds rows w ctx hctx t.1).2 hstrict
          exact add_pos_of_pos_of_nonneg (mul_pos ht hr)
            (combination_nonneg rows ctx w hctx ts)
      | succ k =>
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (Nat.cast_nonneg _) (lookup_holds rows w ctx hctx t.1).1)
            (ih k hk hstrict)

structure Certificate where
  goalScale : ℕ
  terms : List Term

def ValidCertificate {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (cert : Certificate) (goal : Atom r) : Prop :=
  0 < cert.goalScale ∧
    (∀ i, (combination rows ctx cert.terms).coefficient i =
      (cert.goalScale : ℤ)*(signedForm rows goal).coefficient i) ∧
    (combination rows ctx cert.terms).constant ≤
      (cert.goalScale : ℤ)*(signedForm rows goal).constant

instance validCertificateDecidable {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (cert : Certificate) (goal : Atom r) :
    Decidable (ValidCertificate rows ctx cert goal) := by
  unfold ValidCertificate
  infer_instance

theorem certificate_sound {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (cert : Certificate) (goal : Atom r)
    (w : Fin n → ℝ) (hctx : Satisfied rows ctx w)
    (hc : ValidCertificate rows ctx cert goal) : 0 ≤ evalAtom rows goal w := by
  rcases hc with ⟨hscale, hcoeff, hconstant⟩
  have hnonneg := combination_nonneg rows ctx w hctx cert.terms
  have hle := Form.eval_le_of_coefficients (combination rows ctx cert.terms)
    (Form.scale cert.goalScale (signedForm rows goal)) w hcoeff hconstant
  have hmul : 0 ≤ (cert.goalScale : ℝ)*evalAtom rows goal w := by
    simpa only [Form.eval_scale, evalAtom] using hnonneg.trans hle
  have hscaleR : 0 < (cert.goalScale : ℝ) := by exact_mod_cast hscale
  by_contra hbad
  exact (not_lt_of_ge hmul)
    (mul_neg_of_pos_of_neg hscaleR (lt_of_not_ge hbad))

structure Refutation where
  terms : List Term
  strictWitness : ℕ

def ValidRefutation {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (cert : Refutation) : Prop :=
  (∀ i, (combination rows ctx cert.terms).coefficient i = 0) ∧
    ((combination rows ctx cert.terms).constant < 0 ∨
      ((combination rows ctx cert.terms).constant ≤ 0 ∧
        0 < (termAt cert.terms cert.strictWitness).2 ∧
        (lookup rows ctx (termAt cert.terms cert.strictWitness).1).strict = true))

instance validRefutationDecidable {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (cert : Refutation) :
    Decidable (ValidRefutation rows ctx cert) := by
  unfold ValidRefutation
  infer_instance

theorem refutation_sound {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (cert : Refutation) (w : Fin n → ℝ)
    (hctx : Satisfied rows ctx w)
    (hc : ValidRefutation rows ctx cert) : False := by
  rcases hc with ⟨hcoeff, hc | ⟨hc, hterm, hstrict⟩⟩
  · have h := combination_nonneg rows ctx w hctx cert.terms
    rw [Form.eval_of_zero_coefficients _ w hcoeff] at h
    have hneg : ((combination rows ctx cert.terms).constant : ℝ) < 0 := by
      exact_mod_cast hc
    exact (not_lt_of_ge h) hneg
  · have h := combination_pos rows ctx w hctx cert.terms cert.strictWitness
      hterm hstrict
    rw [Form.eval_of_zero_coefficients _ w hcoeff] at h
    have hnonpos : ((combination rows ctx cert.terms).constant : ℝ) ≤ 0 := by
      exact_mod_cast hc
    exact (not_lt_of_ge hnonpos) h

def AllCertified {n r : ℕ} (rows : Fin r → Form n) (ctx : List (Lit r)) :
    List Certificate → List (Atom r) → Prop
  | [], [] => True
  | c::cs, g::gs => ValidCertificate rows ctx c g ∧ AllCertified rows ctx cs gs
  | _, _ => False

instance allCertifiedDecidable {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (certs : List Certificate) (goals : List (Atom r)) :
    Decidable (AllCertified rows ctx certs goals) := by
  induction certs generalizing goals with
  | nil =>
      cases goals <;> dsimp [AllCertified] <;> infer_instance
  | cons c cs ih =>
      cases goals with
      | nil => exact isFalse (fun h => h)
      | cons g gs =>
          change Decidable (ValidCertificate rows ctx c g ∧ AllCertified rows ctx cs gs)
          letI : Decidable (AllCertified rows ctx cs gs) := ih gs
          infer_instance

theorem allCertified_sound {n r : ℕ} (rows : Fin r → Form n)
    (ctx : List (Lit r)) (w : Fin n → ℝ) (hctx : Satisfied rows ctx w) :
    ∀ certs goals, AllCertified rows ctx certs goals →
      ∀ g ∈ goals, 0 ≤ evalAtom rows g w := by
  intro certs
  induction certs with
  | nil =>
      intro goals hvalid g hg
      cases goals with
      | nil => simp at hg
      | cons a gs => exact False.elim hvalid
  | cons c cs ih =>
      intro goals hvalid g hg
      cases goals with
      | nil => simp at hg
      | cons a gs =>
          rcases hvalid with ⟨hc, hcs⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact certificate_sound rows ctx c g w hctx hc
          · exact ih gs hcs g hg

/-- Row references and certificate data carry no real-valued proof terms. -/
inductive Tree (m r : ℕ) where
  | contradiction (cert : Refutation) : Tree m r
  | leaf (cell : Fin m) (certs : List Certificate) : Tree m r
  | split (atom : Atom r) (left right : Tree m r) : Tree m r

def ValidTree {n m r : ℕ} (rows : Fin r → Form n)
    (cells : Fin m → List (Atom r)) (ctx : List (Lit r)) : Tree m r → Prop
  | .contradiction cert => ValidRefutation rows ctx cert
  | .leaf cell certs => AllCertified rows ctx certs (cells cell)
  | .split atom left right =>
      ValidTree rows cells (weak atom::ctx) left ∧
      ValidTree rows cells (strong atom.negate::ctx) right

def treeDecidable {n m r : ℕ} (rows : Fin r → Form n)
    (cells : Fin m → List (Atom r)) (ctx : List (Lit r)) (tree : Tree m r) :
    Decidable (ValidTree rows cells ctx tree) :=
  match tree with
  | .contradiction cert => validRefutationDecidable rows ctx cert
  | .leaf cell certs => allCertifiedDecidable rows ctx certs (cells cell)
  | .split atom left right => by
      change Decidable (ValidTree rows cells (weak atom::ctx) left ∧
        ValidTree rows cells (strong atom.negate::ctx) right)
      letI : Decidable (ValidTree rows cells (weak atom::ctx) left) :=
        treeDecidable rows cells (weak atom::ctx) left
      letI : Decidable (ValidTree rows cells (strong atom.negate::ctx) right) :=
        treeDecidable rows cells (strong atom.negate::ctx) right
      infer_instance

instance validTreeDecidable {n m r : ℕ} (rows : Fin r → Form n)
    (cells : Fin m → List (Atom r)) (ctx : List (Lit r)) (tree : Tree m r) :
    Decidable (ValidTree rows cells ctx tree) :=
  treeDecidable rows cells ctx tree

/-- A kernel-checked tree proves membership in at least one declared closed cell.
Strict complement branches are retained exactly, including zero-constant
Farkas refutations at boundaries. -/
theorem tree_sound {n m r : ℕ} (rows : Fin r → Form n)
    (cells : Fin m → List (Atom r)) (tree : Tree m r) (w : Fin n → ℝ) :
    ∀ ctx, ValidTree rows cells ctx tree → Satisfied rows ctx w →
      ∃ cell : Fin m, ∀ g ∈ cells cell, 0 ≤ evalAtom rows g w := by
  induction tree with
  | contradiction cert =>
      intro ctx hv hs
      exact False.elim (refutation_sound rows ctx cert w hs hv)
  | leaf cell certs =>
      intro ctx hv hs
      exact ⟨cell, allCertified_sound rows ctx w hs certs (cells cell) hv⟩
  | split atom left right ihl ihr =>
      intro ctx hv hs
      rcases hv with ⟨hl, hr⟩
      by_cases h : 0 ≤ evalAtom rows atom w
      · exact ihl _ hl (satisfied_cons rows ctx _ w (holds_weak rows atom w h) hs)
      · have hneg : 0 < evalAtom rows atom.negate w := by
          rw [evalAtom_negate]
          exact neg_pos.mpr (lt_of_not_ge h)
        exact ihr _ hr
          (satisfied_cons rows ctx _ w (holds_strong rows atom.negate w hneg) hs)

namespace Tiny

def rows : Fin 1 → Form 1 := fun _ => ⟨0, fun _ => 1⟩
def positive : Atom 1 := ⟨0, false⟩
def negative : Atom 1 := ⟨0, true⟩
def cells : Fin 2 → List (Atom 1) := ![[positive], [negative]]
def identityCertificate : Certificate := ⟨1, [(0,1)]⟩
def coverTree : Tree 2 1 :=
  .split positive (.leaf 0 [identityCertificate]) (.leaf 1 [identityCertificate])

theorem coverTree_valid : ValidTree rows cells [] coverTree := by decide

theorem cover (w : Fin 1 → ℝ) :
    ∃ cell : Fin 2, ∀ g ∈ cells cell, 0 ≤ evalAtom rows g w := by
  exact tree_sound rows cells coverTree w [] coverTree_valid (by intro l hl; simp at hl)

def strictContext : List (Lit 1) := [weak positive, strong negative]
def strictRefutation : Refutation := ⟨[(0,1),(1,1)], 1⟩

theorem strictRefutation_valid :
    ValidRefutation rows strictContext strictRefutation := by decide

theorem strict_impossible (w : Fin 1 → ℝ) (h : Satisfied rows strictContext w) :
    False := refutation_sound rows strictContext strictRefutation w h strictRefutation_valid

def shiftedRows : Fin 2 → Form 1 :=
  ![⟨-1, fun _ => 1⟩, ⟨0, fun _ => -1⟩]
def weakContext : List (Lit 2) :=
  [weak ⟨0,false⟩, weak ⟨1,false⟩]
def weakRefutation : Refutation := ⟨[(0,1),(1,1)], 0⟩

theorem weakRefutation_valid :
    ValidRefutation shiftedRows weakContext weakRefutation := by decide

theorem weak_impossible (w : Fin 1 → ℝ)
    (h : Satisfied shiftedRows weakContext w) : False :=
  refutation_sound shiftedRows weakContext weakRefutation w h weakRefutation_valid

end Tiny
end MathFleetLinearCover


namespace MathFleetLinearCover.Local13
open MathFleetLinearCover
def rows : Fin 63 → Form 16 := ![⟨0,![0,0,0,0,0,0,0,0,-1,1,-1,1,-1,1,1,-1]⟩,⟨0,![1,1,1,0,-1,-1,-1,0,-1,0,1,-1,1,0,0,1]⟩,⟨0,![1,1,1,0,0,0,0,0,-1,0,0,0,0,0,0,0]⟩,⟨5429,![-25000,-25000,0,0,0,0,0,-25000,0,-25000,0,0,0,0,0,0]⟩,⟨5429,![-25000,-25000,0,0,0,0,0,0,0,0,0,0,-25000,0,0,0]⟩,⟨5429,![0,-25000,0,0,0,0,0,0,0,0,-25000,0,-25000,0,0,0]⟩,⟨5429,![0,0,-25000,0,0,0,0,0,0,-25000,0,0,0,-25000,0,0]⟩,⟨5429,![0,0,0,-25000,0,-25000,0,0,0,0,0,-25000,0,0,-25000,0]⟩,⟨5429,![0,0,0,0,0,-25000,-25000,0,0,0,0,-25000,0,0,-25000,0]⟩,⟨5429,![0,0,0,0,0,0,0,0,0,0,0,0,-25000,0,0,-25000]⟩,⟨3,![-10,0,0,0,0,0,0,0,0,-20,0,0,0,0,-20,0]⟩,⟨1,![-2,0,0,0,0,0,-2,-2,0,-2,0,-2,0,-2,-2,0]⟩,⟨40651,![-350000,-350000,-350000,0,0,0,0,0,0,0,0,0,-25000,-25000,0,0]⟩,⟨-83343,![0,0,0,0,0,0,-300000,-300000,475000,475000,0,0,0,0,0,0]⟩,⟨-1,![0,0,0,0,0,0,2,2,2,0,0,2,2,0,0,0]⟩,⟨-118727,![1275000,0,0,0,0,0,0,0,0,-1700000,0,1275000,0,0,-1700000,0]⟩,⟨1,![-5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨0,![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,-5,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨0,![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,-5,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨0,![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,-5,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨0,![0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,-5,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨0,![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,0]⟩,⟨0,![0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,-5,0,0,0,0,0,0,0,0,0]⟩,⟨0,![0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,-5,0,0,0,0,0,0,0,0]⟩,⟨0,![0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,-5,0,0,0,0,0,0,0]⟩,⟨0,![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,-5,0,0,0,0,0,0]⟩,⟨0,![0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,0,-5,0,0,0,0,0]⟩,⟨0,![0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,0,0,-5,0,0,0,0]⟩,⟨0,![0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,0,0,0,-5,0,0,0]⟩,⟨0,![0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,0,0,0,0,-5,0,0]⟩,⟨0,![0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5,0]⟩,⟨0,![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]⟩,⟨1,![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5]⟩,⟨0,![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]⟩,⟨1,![-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]⟩,⟨-61,![0,0,0,0,1000,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨-4,![0,0,0,0,0,0,0,125,0,0,0,0,0,0,0,0]⟩,⟨-67,![0,0,0,0,0,0,0,0,1000,0,0,0,0,0,0,0]⟩,⟨-1,![0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0]⟩,⟨-187,![0,0,0,0,0,0,0,0,0,0,0,1000,0,0,0,0]⟩,⟨-53,![0,0,0,0,0,0,0,0,0,0,0,0,0,1000,0,0]⟩,⟨-1,![0,0,0,100,0,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨-49,![0,0,0,0,1000,0,0,0,0,0,0,0,0,0,0,0]⟩,⟨-1,![0,0,0,0,0,0,100,0,0,0,0,0,0,0,0,0]⟩,⟨-1,![0,0,0,0,0,0,0,40,0,0,0,0,0,0,0,0]⟩,⟨-61,![0,0,0,0,0,0,0,0,1000,0,0,0,0,0,0,0]⟩,⟨-101,![0,0,0,0,0,0,0,0,0,1000,0,0,0,0,0,0]⟩,⟨-183,![0,0,0,0,0,0,0,0,0,0,0,1000,0,0,0,0]⟩,⟨-61,![0,0,0,0,0,0,0,0,0,0,0,0,0,1000,0,0]⟩]
def base : List (Lit 63) := [⟨⟨0,false⟩,false⟩,⟨⟨1,false⟩,false⟩,⟨⟨2,false⟩,false⟩,⟨⟨3,false⟩,false⟩,⟨⟨4,false⟩,false⟩,⟨⟨5,false⟩,false⟩,⟨⟨6,false⟩,false⟩,⟨⟨7,false⟩,false⟩,⟨⟨8,false⟩,false⟩,⟨⟨9,false⟩,false⟩,⟨⟨10,false⟩,false⟩,⟨⟨11,false⟩,false⟩,⟨⟨12,false⟩,false⟩,⟨⟨13,false⟩,false⟩,⟨⟨14,false⟩,false⟩,⟨⟨15,false⟩,false⟩,⟨⟨16,false⟩,false⟩,⟨⟨17,false⟩,false⟩,⟨⟨18,false⟩,false⟩,⟨⟨19,false⟩,false⟩,⟨⟨20,false⟩,false⟩,⟨⟨21,false⟩,false⟩,⟨⟨22,false⟩,false⟩,⟨⟨23,false⟩,false⟩,⟨⟨24,false⟩,false⟩,⟨⟨25,false⟩,false⟩,⟨⟨26,false⟩,false⟩,⟨⟨27,false⟩,false⟩,⟨⟨28,false⟩,false⟩,⟨⟨29,false⟩,false⟩,⟨⟨30,false⟩,false⟩,⟨⟨31,false⟩,false⟩,⟨⟨32,false⟩,false⟩,⟨⟨33,false⟩,false⟩,⟨⟨34,false⟩,false⟩,⟨⟨35,false⟩,false⟩,⟨⟨36,false⟩,false⟩,⟨⟨37,false⟩,false⟩,⟨⟨38,false⟩,false⟩,⟨⟨39,false⟩,false⟩,⟨⟨40,false⟩,false⟩,⟨⟨41,false⟩,false⟩,⟨⟨42,false⟩,false⟩,⟨⟨43,false⟩,false⟩,⟨⟨44,false⟩,false⟩,⟨⟨45,false⟩,false⟩,⟨⟨46,false⟩,false⟩,⟨⟨47,false⟩,false⟩,⟨⟨48,false⟩,false⟩,⟨⟨48,true⟩,false⟩]
def cells : Fin 2 → List (Atom 63) := ![[⟨49,false⟩,⟨50,false⟩,⟨51,false⟩,⟨52,false⟩,⟨53,false⟩,⟨54,false⟩],[⟨55,false⟩,⟨56,false⟩,⟨57,false⟩,⟨58,false⟩,⟨59,false⟩,⟨60,false⟩,⟨61,false⟩,⟨62,false⟩]]
def tree : Tree 2 63 := (.split ⟨49,false⟩ (.split ⟨50,false⟩ (.split ⟨51,false⟩ (.split ⟨52,false⟩ (.split ⟨53,false⟩ (.split ⟨54,false⟩ (.leaf 0 [⟨1,[(5,1)]⟩,⟨1,[(4,1)]⟩,⟨1,[(3,1)]⟩,⟨1,[(2,1)]⟩,⟨1,[(1,1)]⟩,⟨1,[(0,1)]⟩]) (.contradiction ⟨[(0,660875),(6,658750000),(7,439875000),(9,17595),(11,8840),(12,16150),(13,17595),(15,8840),(16,18317500),(18,1360),(19,850),(20,127500000),(21,172),(25,257125000),(33,439875000),(44,138635000),(55,439875000)],0⟩)) (.contradiction ⟨[(0,1344275),(5,799000000),(6,399500000),(7,1034875000),(8,15980),(9,27625),(11,43605),(12,15980),(15,20102500),(16,27625000),(17,2125),(18,2295),(19,371875000),(20,201),(32,399500000),(54,399500000)],0⟩)) (.contradiction ⟨[(0,695000),(5,975000),(6,9100000),(8,8),(9,78),(10,8),(11,39),(13,78),(16,31),(17,13),(18,1462500),(23,1950000),(31,975000),(33,975000),(42,390000),(53,975000)],0⟩)) (.contradiction ⟨[(0,1185750),(4,221000000),(6,8840),(8,17680),(9,8160),(10,8840),(12,17680),(13,15002500),(15,680),(16,1530),(17,229500000),(18,131),(22,459000000),(30,221000000),(41,81005000),(48,522750000),(52,221000000)],0⟩)) (.contradiction ⟨[(0,800),(2,50000),(3,25000),(4,25000),(6,3),(8,3),(9,1),(10,3),(16,37500),(29,100000),(40,5000),(47,25000),(51,25000)],0⟩)) (.split ⟨55,false⟩ (.split ⟨56,false⟩ (.split ⟨57,false⟩ (.split ⟨58,false⟩ (.split ⟨59,false⟩ (.split ⟨60,false⟩ (.split ⟨61,false⟩ (.split ⟨62,false⟩ (.leaf 1 [⟨1,[(7,1)]⟩,⟨1,[(6,1)]⟩,⟨1,[(5,1)]⟩,⟨1,[(4,1)]⟩,⟨1,[(3,1)]⟩,⟨1,[(2,1)]⟩,⟨1,[(1,1)]⟩,⟨1,[(0,1)]⟩]) (.contradiction ⟨[(0,25),(8,25),(9,25000),(12,1),(15,1),(16,1),(17,1),(36,25000),(58,25000)],0⟩)) (.contradiction ⟨[(0,2604825),(7,402050),(8,1868300000),(9,733125000),(10,1699150000),(11,29325),(12,54587),(14,83912),(15,45407),(19,400350000),(20,4199),(21,3570),(22,734825000),(23,628),(35,733125000),(57,1135175000)],0⟩)) (.contradiction ⟨[(0,6950),(6,2600),(7,1300000),(9,10075000),(11,21),(12,52),(13,73),(14,104),(16,52),(18,650000),(19,31),(20,13),(21,1300000),(45,520000),(56,2600000)],0⟩)) (.contradiction ⟨[(0,131750),(5,25500),(11,1020),(12,1020),(13,1020),(15,1020),(16,3442500),(19,170),(20,12750000),(21,7),(44,6885000),(51,80750000),(55,25500000)],0⟩)) (.contradiction ⟨[(0,48750),(4,625),(5,650000),(6,25000),(7,1275000),(9,49),(10,1),(11,50),(12,26),(13,77),(14,1),(15,2500),(17,2),(19,650000),(32,1950000),(50,1325000),(54,650000)],0⟩)) (.contradiction ⟨[(0,43000),(3,8525),(4,5150000),(6,12825000),(7,243),(9,135),(10,378),(11,341),(12,71),(13,135),(15,1687500),(16,34),(17,11),(18,2112500),(31,1775000),(42,845000),(53,8525000)],0⟩)) (.contradiction ⟨[(0,15350),(3,9350000),(5,23175000),(6,441),(7,6),(8,240),(9,687),(10,614),(11,441),(12,240),(14,3000000),(15,61),(16,20),(17,3837500),(30,11025000),(48,7675000),(52,15350000)],0⟩)) (.contradiction ⟨[(0,43000),(1,8525),(2,5150000),(4,12825000),(5,243),(7,135),(8,378),(9,169),(10,243),(11,135),(13,1687500),(14,34),(15,11),(16,2112500),(29,1775000),(40,845000),(51,8525000)],0⟩)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem tree_valid : ValidTree rows cells base tree := by decide
theorem covered (w : Fin 16 → ℝ) (h : Satisfied rows base w) :
    ∃ cell : Fin 2, ∀ g ∈ cells cell, 0 ≤ evalAtom rows g w :=
  tree_sound rows cells tree w base tree_valid h
end MathFleetLinearCover.Local13

namespace MathFleetLocalProfileCover
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A weak linear region with an exact two-profile cover. -/
def Region (w : Fin 16 → ℝ) : Prop :=
  (w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15) ≤ (0:ℝ) ∧
  (-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15)) ≤ (0:ℝ) ∧
  (-(w 0) + -(w 1) + -(w 2) + w 8) ≤ (0:ℝ) ∧
  (w 0 + w 1 + w 7 + w 9) ≤ (5429/25000:ℝ) ∧
  (w 0 + w 1 + w 12) ≤ (5429/25000:ℝ) ∧
  (w 1 + w 10 + w 12) ≤ (5429/25000:ℝ) ∧
  (w 2 + w 9 + w 13) ≤ (5429/25000:ℝ) ∧
  (w 3 + w 5 + w 11 + w 14) ≤ (5429/25000:ℝ) ∧
  (w 5 + w 6 + w 11 + w 14) ≤ (5429/25000:ℝ) ∧
  (w 12 + w 15) ≤ (5429/25000:ℝ) ∧
  ((1/2:ℝ)*w 0 + w 9 + w 14) ≤ (3/20:ℝ) ∧
  (w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14) ≤ (1/2:ℝ) ∧
  (w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13) ≤ (40651/350000:ℝ) ∧
  ((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9)) ≤ (-83343/475000:ℝ) ∧
  (-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12)) ≤ (-1/2:ℝ) ∧
  ((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14) ≤ (-118727/1700000:ℝ)

def Cap0 (w : Fin 16 → ℝ) : Prop :=
  61 ≤ 1000*w 4 ∧ 32 ≤ 1000*w 7 ∧ 67 ≤ 1000*w 8 ∧ 100 ≤ 1000*w 9 ∧ 187 ≤ 1000*w 11 ∧ 53 ≤ 1000*w 13

def Cap1 (w : Fin 16 → ℝ) : Prop :=
  10 ≤ 1000*w 3 ∧ 49 ≤ 1000*w 4 ∧ 10 ≤ 1000*w 6 ∧ 25 ≤ 1000*w 7 ∧ 61 ≤ 1000*w 8 ∧ 101 ≤ 1000*w 9 ∧ 183 ≤ 1000*w 11 ∧ 61 ≤ 1000*w 13

end MathFleetLocalProfileCover

namespace MathFleetLinearCover.Local13
open scoped BigOperators
open MathFleetLinearCover
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem univ_F16 : (Finset.univ : Finset (Fin 16)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} := by decide

theorem sum_F16 (f : Fin 16 → ℝ) :
    (∑ i : Fin 16, f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15 := by
  norm_num [univ_F16, Fin.ext_iff] <;> ring

theorem base_of_original_region
    (w : Fin 16 → ℝ)
    (hr : MathFleetLocalProfileCover.Region w)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1 : ℝ)/5)
    (hs : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10+w 11+w 12+w 13+w 14+w 15 = 1) :
    Satisfied rows base w := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  have hw0 := hw 0
  have hu0 := hu 0
  have hw1 := hw 1
  have hu1 := hu 1
  have hw2 := hw 2
  have hu2 := hu 2
  have hw3 := hw 3
  have hu3 := hu 3
  have hw4 := hw 4
  have hu4 := hu 4
  have hw5 := hw 5
  have hu5 := hu 5
  have hw6 := hw 6
  have hu6 := hu 6
  have hw7 := hw 7
  have hu7 := hu 7
  have hw8 := hw 8
  have hu8 := hu 8
  have hw9 := hw 9
  have hu9 := hu 9
  have hw10 := hw 10
  have hu10 := hu 10
  have hw11 := hw 11
  have hu11 := hu 11
  have hw12 := hw 12
  have hu12 := hu 12
  have hw13 := hw 13
  have hu13 := hu 13
  have hw14 := hw 14
  have hu14 := hu 14
  have hw15 := hw 15
  have hu15 := hu 15
  intro l hl
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨0, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((-1 : ℤ) : ℝ) * w 8 + ((1 : ℤ) : ℝ) * w 9 + ((-1 : ℤ) : ℝ) * w 10 + ((1 : ℤ) : ℝ) * w 11 + ((-1 : ℤ) : ℝ) * w 12 + ((1 : ℤ) : ℝ) * w 13 + ((1 : ℤ) : ℝ) * w 14 + ((-1 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h0]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨1, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((1 : ℤ) : ℝ) * w 0 + ((1 : ℤ) : ℝ) * w 1 + ((1 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((-1 : ℤ) : ℝ) * w 4 + ((-1 : ℤ) : ℝ) * w 5 + ((-1 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((-1 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((1 : ℤ) : ℝ) * w 10 + ((-1 : ℤ) : ℝ) * w 11 + ((1 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((1 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h1]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨2, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((1 : ℤ) : ℝ) * w 0 + ((1 : ℤ) : ℝ) * w 1 + ((1 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((-1 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h2]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨3, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((-25000 : ℤ) : ℝ) * w 0 + ((-25000 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((-25000 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((-25000 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h3]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨4, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((-25000 : ℤ) : ℝ) * w 0 + ((-25000 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((-25000 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h4]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨5, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((-25000 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((-25000 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((-25000 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h5]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨6, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((-25000 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((-25000 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((-25000 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h6]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨7, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((-25000 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((-25000 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((-25000 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((-25000 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h7]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨8, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((-25000 : ℤ) : ℝ) * w 5 + ((-25000 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((-25000 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((-25000 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h8]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨9, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((5429 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((-25000 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((-25000 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h9]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨10, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((3 : ℤ) : ℝ) + (((-10 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((-20 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((-20 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h10]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨11, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((-2 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((-2 : ℤ) : ℝ) * w 6 + ((-2 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((-2 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((-2 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((-2 : ℤ) : ℝ) * w 13 + ((-2 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h11]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨12, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((40651 : ℤ) : ℝ) + (((-350000 : ℤ) : ℝ) * w 0 + ((-350000 : ℤ) : ℝ) * w 1 + ((-350000 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((-25000 : ℤ) : ℝ) * w 12 + ((-25000 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h12]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨13, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((-83343 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((-300000 : ℤ) : ℝ) * w 6 + ((-300000 : ℤ) : ℝ) * w 7 + ((475000 : ℤ) : ℝ) * w 8 + ((475000 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h13]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨14, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((-1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((2 : ℤ) : ℝ) * w 6 + ((2 : ℤ) : ℝ) * w 7 + ((2 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((2 : ℤ) : ℝ) * w 11 + ((2 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h14]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨15, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((-118727 : ℤ) : ℝ) + (((1275000 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((-1700000 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((1275000 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((-1700000 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [h15]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨16, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((-5 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu0]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨17, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((1 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw0]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨18, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((-5 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu1]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨19, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((1 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw1]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨20, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((-5 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu2]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨21, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((1 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw2]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨22, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((-5 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu3]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨23, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((1 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw3]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨24, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((-5 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu4]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨25, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((1 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw4]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨26, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((-5 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu5]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨27, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((1 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw5]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨28, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((-5 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu6]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨29, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((1 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw6]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨30, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((-5 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu7]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨31, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((1 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw7]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨32, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((-5 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu8]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨33, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((1 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw8]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨34, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((-5 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu9]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨35, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((1 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw9]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨36, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((-5 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu10]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨37, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((1 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw10]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨38, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((-5 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu11]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨39, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((1 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw11]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨40, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((-5 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu12]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨41, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((1 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw12]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨42, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((-5 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu13]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨43, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((1 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw13]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨44, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((-5 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu14]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨45, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((1 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw14]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨46, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((-5 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hu15]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨47, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((0 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((1 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hw15]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨48, false⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((1 : ℤ) : ℝ) + (((-1 : ℤ) : ℝ) * w 0 + ((-1 : ℤ) : ℝ) * w 1 + ((-1 : ℤ) : ℝ) * w 2 + ((-1 : ℤ) : ℝ) * w 3 + ((-1 : ℤ) : ℝ) * w 4 + ((-1 : ℤ) : ℝ) * w 5 + ((-1 : ℤ) : ℝ) * w 6 + ((-1 : ℤ) : ℝ) * w 7 + ((-1 : ℤ) : ℝ) * w 8 + ((-1 : ℤ) : ℝ) * w 9 + ((-1 : ℤ) : ℝ) * w 10 + ((-1 : ℤ) : ℝ) * w 11 + ((-1 : ℤ) : ℝ) * w 12 + ((-1 : ℤ) : ℝ) * w 13 + ((-1 : ℤ) : ℝ) * w 14 + ((-1 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hs]
  · apply holds_weak
    change 0 ≤ Form.eval (signedForm rows ⟨48, true⟩) w
    unfold Form.eval
    rw [sum_F16]
    change 0 ≤ ((-1 : ℤ) : ℝ) + (((1 : ℤ) : ℝ) * w 0 + ((1 : ℤ) : ℝ) * w 1 + ((1 : ℤ) : ℝ) * w 2 + ((1 : ℤ) : ℝ) * w 3 + ((1 : ℤ) : ℝ) * w 4 + ((1 : ℤ) : ℝ) * w 5 + ((1 : ℤ) : ℝ) * w 6 + ((1 : ℤ) : ℝ) * w 7 + ((1 : ℤ) : ℝ) * w 8 + ((1 : ℤ) : ℝ) * w 9 + ((1 : ℤ) : ℝ) * w 10 + ((1 : ℤ) : ℝ) * w 11 + ((1 : ℤ) : ℝ) * w 12 + ((1 : ℤ) : ℝ) * w 13 + ((1 : ℤ) : ℝ) * w 14 + ((1 : ℤ) : ℝ) * w 15)
    norm_num
    linarith only [hs]

theorem cap0_of_cell (w : Fin 16 → ℝ)
    (h : ∀ g ∈ cells (0 : Fin 2), 0 ≤ evalAtom rows g w) :
    MathFleetLocalProfileCover.Cap0 w := by
  have h0 := h ⟨49,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨49,false⟩) w at h0
  unfold Form.eval at h0
  rw [sum_F16] at h0
  change 0 ≤ ((-61 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((1000 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h0
  norm_num at h0
  have h1 := h ⟨50,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨50,false⟩) w at h1
  unfold Form.eval at h1
  rw [sum_F16] at h1
  change 0 ≤ ((-4 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((125 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h1
  norm_num at h1
  have h2 := h ⟨51,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨51,false⟩) w at h2
  unfold Form.eval at h2
  rw [sum_F16] at h2
  change 0 ≤ ((-67 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((1000 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h2
  norm_num at h2
  have h3 := h ⟨52,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨52,false⟩) w at h3
  unfold Form.eval at h3
  rw [sum_F16] at h3
  change 0 ≤ ((-1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((10 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h3
  norm_num at h3
  have h4 := h ⟨53,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨53,false⟩) w at h4
  unfold Form.eval at h4
  rw [sum_F16] at h4
  change 0 ≤ ((-187 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((1000 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h4
  norm_num at h4
  have h5 := h ⟨54,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨54,false⟩) w at h5
  unfold Form.eval at h5
  rw [sum_F16] at h5
  change 0 ≤ ((-53 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((1000 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h5
  norm_num at h5
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [h0]
  · linarith only [h1]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]
  · linarith only [h5]

theorem cap1_of_cell (w : Fin 16 → ℝ)
    (h : ∀ g ∈ cells (1 : Fin 2), 0 ≤ evalAtom rows g w) :
    MathFleetLocalProfileCover.Cap1 w := by
  have h0 := h ⟨55,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨55,false⟩) w at h0
  unfold Form.eval at h0
  rw [sum_F16] at h0
  change 0 ≤ ((-1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((100 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h0
  norm_num at h0
  have h1 := h ⟨56,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨56,false⟩) w at h1
  unfold Form.eval at h1
  rw [sum_F16] at h1
  change 0 ≤ ((-49 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((1000 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h1
  norm_num at h1
  have h2 := h ⟨57,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨57,false⟩) w at h2
  unfold Form.eval at h2
  rw [sum_F16] at h2
  change 0 ≤ ((-1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((100 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h2
  norm_num at h2
  have h3 := h ⟨58,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨58,false⟩) w at h3
  unfold Form.eval at h3
  rw [sum_F16] at h3
  change 0 ≤ ((-1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((40 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h3
  norm_num at h3
  have h4 := h ⟨59,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨59,false⟩) w at h4
  unfold Form.eval at h4
  rw [sum_F16] at h4
  change 0 ≤ ((-61 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((1000 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h4
  norm_num at h4
  have h5 := h ⟨60,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨60,false⟩) w at h5
  unfold Form.eval at h5
  rw [sum_F16] at h5
  change 0 ≤ ((-101 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((1000 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h5
  norm_num at h5
  have h6 := h ⟨61,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨61,false⟩) w at h6
  unfold Form.eval at h6
  rw [sum_F16] at h6
  change 0 ≤ ((-183 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((1000 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((0 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h6
  norm_num at h6
  have h7 := h ⟨62,false⟩ (by simp [cells])
  change 0 ≤ Form.eval (signedForm rows ⟨62,false⟩) w at h7
  unfold Form.eval at h7
  rw [sum_F16] at h7
  change 0 ≤ ((-61 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) * w 0 + ((0 : ℤ) : ℝ) * w 1 + ((0 : ℤ) : ℝ) * w 2 + ((0 : ℤ) : ℝ) * w 3 + ((0 : ℤ) : ℝ) * w 4 + ((0 : ℤ) : ℝ) * w 5 + ((0 : ℤ) : ℝ) * w 6 + ((0 : ℤ) : ℝ) * w 7 + ((0 : ℤ) : ℝ) * w 8 + ((0 : ℤ) : ℝ) * w 9 + ((0 : ℤ) : ℝ) * w 10 + ((0 : ℤ) : ℝ) * w 11 + ((0 : ℤ) : ℝ) * w 12 + ((1000 : ℤ) : ℝ) * w 13 + ((0 : ℤ) : ℝ) * w 14 + ((0 : ℤ) : ℝ) * w 15) at h7
  norm_num at h7
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h0]
  · linarith only [h1]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]
  · linarith only [h5]
  · linarith only [h6]
  · linarith only [h7]

theorem original_region_covered
    (w : Fin 16 → ℝ)
    (hr : MathFleetLocalProfileCover.Region w)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1 : ℝ)/5)
    (hs : w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10+w 11+w 12+w 13+w 14+w 15 = 1) :
    MathFleetLocalProfileCover.Cap0 w ∨ MathFleetLocalProfileCover.Cap1 w := by
  obtain ⟨cell, hcell⟩ := covered w (base_of_original_region w hr hw hu hs)
  fin_cases cell
  · exact Or.inl (cap0_of_cell w hcell)
  · exact Or.inr (cap1_of_cell w hcell)

end MathFleetLinearCover.Local13
