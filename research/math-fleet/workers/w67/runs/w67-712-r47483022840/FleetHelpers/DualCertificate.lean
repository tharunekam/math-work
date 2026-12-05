import Std

namespace FleetHelpers.DualCertificate

/-- A row represents a linear inequality with nonnegative right-hand slack. -/
structure Row where
  constant : Int
  coefficients : List Int
deriving Inhabited

def dot : List Int → List Int → Int
  | x :: xs, a :: as => x * a + dot xs as
  | _, _ => 0

def Row.eval (r : Row) (x : List Int) := r.constant + dot x r.coefficients

def plus : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: plus as bs

def Row.add (r s : Row) : Row := ⟨r.constant + s.constant, plus r.coefficients s.coefficients⟩
def Row.scale (k : Nat) (r : Row) : Row :=
  ⟨(k : Int) * r.constant, r.coefficients.map (fun a => (k : Int) * a)⟩
def zero : Row := ⟨0, []⟩
def Row.flip (r : Row) : Row := ⟨-r.constant - 1, r.coefficients.map (- ·)⟩

private theorem dot_plus (x a b : List Int) :
    dot x (plus a b) = dot x a + dot x b := by
  induction x generalizing a b with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a with
    | nil => simp [dot, plus]
    | cons a as =>
      cases b with
      | nil => simp [dot, plus]
      | cons b bs => simp [dot, plus, ih, Int.mul_add]; omega

private theorem dot_scale (k : Int) (x a : List Int) :
    dot x (a.map (fun v => k * v)) = k * dot x a := by
  induction x generalizing a with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a with
    | nil => simp [dot]
    | cons a as =>
      simp [dot, ih, Int.mul_add, Int.mul_left_comm]

private theorem dot_neg (x a : List Int) :
    dot x (a.map (- ·)) = - dot x a := by
  induction x generalizing a with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a <;> simp [dot, ih, Int.neg_add, Int.mul_neg]

private theorem eval_add (a b : Row) (x : List Int) :
    (a.add b).eval x = a.eval x + b.eval x := by
  simp [Row.eval, Row.add, dot_plus]; omega

private theorem eval_scale (k : Nat) (a : Row) (x : List Int) :
    (Row.scale k a).eval x = (k : Int) * a.eval x := by
  simp [Row.eval, Row.scale, dot_scale, Int.mul_add]

private theorem eval_flip (a : Row) (x : List Int) :
    a.flip.eval x = -a.eval x - 1 := by
  simp [Row.eval, Row.flip, dot_neg]; omega

def Holds (ctx : List Row) (x : List Int) : Prop :=
  ∀ r ∈ ctx, 0 ≤ r.eval x

def pick : List Row → Nat → Row
  | [], _ => zero
  | r :: _, 0 => r
  | _ :: rs, i+1 => pick rs i

private theorem pick_ok {ctx : List Row} {x : List Int} (h : Holds ctx x) (i : Nat) :
    0 ≤ (pick ctx i).eval x := by
  induction ctx generalizing i with
  | nil => cases x <;> simp [pick, zero, Row.eval, dot]
  | cons r rs ih =>
    cases i with
    | zero => exact h r (by simp)
    | succ i => exact ih (fun a ha => h a (by simp [ha])) i

def combine (ctx : List Row) : List (Nat × Nat) → Row
  | [] => zero
  | (i,k) :: ws => (Row.scale k (pick ctx i)).add (combine ctx ws)

private theorem combine_ok {ctx : List Row} {x : List Int} (h : Holds ctx x)
    (ws : List (Nat × Nat)) : 0 ≤ (combine ctx ws).eval x := by
  induction ws with
  | nil => cases x <;> simp [combine, zero, Row.eval, dot]
  | cons p ps ih =>
    rcases p with ⟨i,k⟩
    rw [combine, eval_add, eval_scale]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (pick_ok h _)) ih

def zeroes : List Int → Bool
  | [] => true
  | v :: vs => decide (v = 0) && zeroes vs

private theorem dot_zeroes (x a : List Int) (h : zeroes a = true) : dot x a = 0 := by
  induction x generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => rfl
    | cons a as =>
      simp [zeroes] at h
      simp [dot, h.1, ih as h.2]

def Row.contradiction (r : Row) := decide (r.constant < 0) && zeroes r.coefficients

def splitRow (i : Nat) : Row := ⟨0, List.replicate i 0 ++ [-1]⟩

inductive Certificate where
  | leaf (weights : List (Nat × Nat))
  | split (i : Nat) (left right : Certificate)

def check (ctx : List Row) : Certificate → Bool
  | .leaf weights => (combine ctx weights).contradiction
  | .split i l r =>
    check (splitRow i :: ctx) l && check ((splitRow i).flip :: ctx) r

theorem sound {ctx : List Row} {x : List Int} (p : Certificate)
    (valid : check ctx p = true) (h : Holds ctx x) : False := by
  induction p generalizing ctx with
  | leaf weights =>
    simp [check, Row.contradiction] at valid
    have hc := combine_ok h weights
    unfold Row.eval at hc
    rw [dot_zeroes x _ valid.2] at hc
    omega
  | split i l r il ir =>
    simp [check] at valid
    by_cases hi : 0 ≤ (splitRow i).eval x
    · apply il valid.1
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hi
      · exact h _ ha
    · apply ir valid.2
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [eval_flip]; omega
      · exact h _ ha

end FleetHelpers.DualCertificate
