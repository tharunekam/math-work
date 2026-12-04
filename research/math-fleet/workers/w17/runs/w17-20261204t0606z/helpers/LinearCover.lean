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
  exact add_le_add_right hc _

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
          · exact certificate_sound rows ctx c a w hctx hc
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

instance validTreeDecidable {n m r : ℕ} (rows : Fin r → Form n)
    (cells : Fin m → List (Atom r)) (ctx : List (Lit r)) (tree : Tree m r) :
    Decidable (ValidTree rows cells ctx tree) := by
  induction tree generalizing ctx with
  | contradiction cert => exact validRefutationDecidable rows ctx cert
  | leaf cell certs => exact allCertifiedDecidable rows ctx certs (cells cell)
  | split atom left right ihl ihr =>
      change Decidable (ValidTree rows cells (weak atom::ctx) left ∧
        ValidTree rows cells (strong atom.negate::ctx) right)
      letI : Decidable (ValidTree rows cells (weak atom::ctx) left) := ihl _
      letI : Decidable (ValidTree rows cells (strong atom.negate::ctx) right) := ihr _
      infer_instance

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
