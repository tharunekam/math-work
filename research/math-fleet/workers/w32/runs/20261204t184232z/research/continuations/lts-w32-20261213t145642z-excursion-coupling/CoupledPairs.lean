import Mathlib

namespace Fleet661.CoupledPairs

def words : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun w => w.1 ≠ w.2)

def bit (w : Fin 3 × Fin 3) : Bool :=
  decide ((w.2.val + 3 - w.1.val) % 3 = 2)

def edges (b : Bool) : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  (words.product words).filter (fun e => (bit e.1 != bit e.2) = b)

def lineDiffs (b : Bool) : Finset (ℤ × ℤ) :=
  (edges b).image (fun e =>
    ((e.1.1.val : ℤ) - e.2.1.val, (e.1.2.val : ℤ) - e.2.2.val))

def digit (i : Fin 3) : ℤ × ℤ :=
  if i.val = 0 then (0,0) else if i.val = 1 then (1,0) else (0,1)

def subDigit (i j : Fin 3) : ℤ × ℤ :=
  ((digit i).1 - (digit j).1, (digit i).2 - (digit j).2)

def triangleDiffs (b : Bool) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (edges b).image (fun e => (subDigit e.1.1 e.2.1, subDigit e.1.2 e.2.2))

def supportWeight4 {T : Type*} [DecidableEq T] [Zero T] (d : T × T) : ℕ :=
  (if d.1 = 0 then 2 else 1) * (if d.2 = 0 then 2 else 1)

theorem balanced_local :
    (words.filter (fun w => bit w = false)).card = 3 ∧
    (words.filter (fun w => bit w = true)).card = 3 := by decide

theorem line_local_counts :
    (lineDiffs false).card = 7 ∧ (lineDiffs true).card = 12 ∧
      ((lineDiffs false) ∩ (lineDiffs true)).card = 0 := by decide

theorem triangle_local_counts :
    (triangleDiffs false).card = 13 ∧ (triangleDiffs true).card = 18 ∧
      ((triangleDiffs false) ∩ (triangleDiffs true)).card = 0 := by decide

theorem line_local_weight :
    (∑ d ∈ lineDiffs false, supportWeight4 d) = 10 ∧
    (∑ d ∈ lineDiffs true, supportWeight4 d) = 20 := by decide

theorem triangle_local_weight :
    (∑ d ∈ triangleDiffs false, supportWeight4 d) = 16 ∧
    (∑ d ∈ triangleDiffs true, supportWeight4 d) = 30 := by decide

theorem line_one_flip (w : Fin 3 × Fin 3) (h : w ∈ words) :
    ∃ v ∈ words, bit w ≠ bit v ∧
      ((w.1.val : ℤ) - v.1.val)^2 + ((w.2.val : ℤ) - v.2.val)^2 = 1 := by
  revert h
  revert w
  decide

theorem norm_mul (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2=(a^2+b^2)*(c^2+d^2) := by ring

theorem omitted_factor_norm (L p m a b c d : ℤ)
    (hL : L = (a*c-b*d)^2+(a*d+b*c)^2)
    (hp : p = a^2+b^2) (hm : m = c^2+d^2) : L = p*m := by
  rw [hL,hp,hm,norm_mul]

end Fleet661.CoupledPairs
