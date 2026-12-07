import CoeffTree

namespace Erdos28.Sparse53

/-- The four column families of the size-53 certificate. Inputs in the decoder
are in their displayed ranges. Clamping makes the numeric encoder total. -/
inductive Coord
  | member (a : ℕ)
  | site (s j : ℕ)
  | diff (h : ℕ)
  | square (h : ℕ)
deriving Repr, DecidableEq

def Coord.code : Coord → ℕ
  | .member a => min a 328
  | .site s j => 329 + 8*min s 656 + min j 7
  | .diff h => 5585 + min h 328
  | .square h => 5914 + min h 328

theorem Coord.code_lt (v : Coord) : v.code < 2^13 := by
  cases v <;> simp only [Coord.code] <;> norm_num <;> omega

abbrev Form := List (Coord × ℤ)

namespace Form

def value (x : ℕ → ℤ) : Form → ℤ
  | [] => 0
  | (v,c)::rest => c*x v.code + value x rest

def addTo (m : ℤ) (t : Tree 13) : Form → Tree 13
  | [] => t
  | (v,c)::rest => addTo m (t.bump v.code (m*c)) rest

theorem value_append (x : ℕ → ℤ) (a b : Form) :
    value x (a++b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons f rest ih =>
      rcases f with ⟨v,c⟩
      simp [value,ih,add_assoc]

theorem addTo_eval (m : ℤ) (t : Tree 13) (a : Form) (x : ℕ → ℤ) :
    (addTo m t a).eval x = t.eval x + m*value x a := by
  induction a generalizing t with
  | nil => simp [addTo,value]
  | cons f rest ih =>
      rcases f with ⟨v,c⟩
      simp only [addTo,value,ih,Tree.bump_eval _ _ _ _ v.code_lt]
      ring

end Form

structure Row where
  terms : Form
  rhs : ℤ

structure Weighted where
  row : Row
  mult : ℤ

def Weighted.Valid (w : Weighted) (x : ℕ → ℤ) : Prop :=
  w.mult * w.row.rhs ≤ w.mult * Form.value x w.row.terms

theorem Weighted.of_eq (w : Weighted) (x : ℕ → ℤ)
    (h : Form.value x w.row.terms = w.row.rhs) : w.Valid x := by
  simp only [Weighted.Valid,h,le_refl]

theorem Weighted.of_upper (w : Weighted) (x : ℕ → ℤ) (sign : w.mult ≤ 0)
    (h : Form.value x w.row.terms ≤ w.row.rhs) : w.Valid x :=
  mul_le_mul_of_nonpos_left h sign

structure State where
  coeff : Tree 13
  rhs : ℤ

def State.step (st : State) (w : Weighted) : State :=
  ⟨Form.addTo (-w.mult) st.coeff w.row.terms, st.rhs+w.mult*w.row.rhs⟩

def State.potential (st : State) (x : ℕ → ℤ) : ℤ := st.rhs + st.coeff.eval x

theorem State.step_le (st : State) (w : Weighted) (x : ℕ → ℤ) (h : w.Valid x) :
    (st.step w).potential x ≤ st.potential x := by
  simp only [State.step, State.potential, Form.addTo_eval]
  unfold Weighted.Valid at h
  linarith

def run (st : State) (rows : List Weighted) := rows.foldl State.step st

theorem run_le (st : State) (rows : List Weighted) (x : ℕ → ℤ)
    (all : ∀ w ∈ rows, w.Valid x) : (run st rows).potential x ≤ st.potential x := by
  induction rows generalizing st with
  | nil => exact le_refl _
  | cons w rest ih =>
      exact (ih (st.step w) (fun r hr => all r (List.mem_cons_of_mem w hr))).trans
        (st.step_le w x (all w (List.mem_cons_self)))

def initial (scale : ℤ) (obj : Form) : State :=
  ⟨Form.addTo scale (Tree.zero 13) obj,0⟩

theorem exclude_exact (scale : ℤ) (obj : Form) (rows : List Weighted)
    (lo hi x : ℕ → ℤ) (value : ℤ)
    (boxes : ∀ i, lo i ≤ x i ∧ x i ≤ hi i)
    (valid : ∀ w ∈ rows, w.Valid x)
    (exactValue : Form.value x obj = value)
    (gap : scale*value < (run (initial scale obj) rows).rhs +
      (run (initial scale obj) rows).coeff.boxMin lo hi) : False := by
  let final := run (initial scale obj) rows
  have bound := run_le (initial scale obj) rows x valid
  have bx := final.coeff.boxMin_le lo hi x boxes
  change final.rhs + final.coeff.eval x ≤ (initial scale obj).potential x at bound
  simp only [initial, State.potential, Form.addTo_eval, Tree.zero_eval, zero_add, exactValue] at bound
  change scale*value < final.rhs+final.coeff.boxMin lo hi at gap
  omega

end Erdos28.Sparse53
