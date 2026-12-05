import Init.Data.Rat.Lemmas

/-
Tree and polynomial definitions by JD Jones, EuclideanMidpointRigidity, source commit
4929a3c843e8b8c2905581575d9d5644694e0c79. The W100 proof establishes homogeneity
and parity. The W165 scalar endpoint parity lemma is used with attribution.

MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section

local notation "ℕ" => Nat

local notation "ℚ" => Rat

set_option maxHeartbeats 100000000

set_option maxRecDepth 100000

namespace Nat
def factorial : ℕ → ℕ
  | 0 => 1
  | succ n => succ n * factorial n
end Nat

namespace EuclideanMidpointRigidity.Jet

inductive Tree where
  | direction
  | k (u v : Tree)
  | j (p u v : Tree)
  | hess (p q u v : Tree)
  | third (p q r u v : Tree)
  | fourth (p q r s u v : Tree)
  deriving DecidableEq, Inhabited, Repr

/-- Preorder traversal. The constructor fixes the arity of each node. -/
def Tree.code : Tree → List ℕ
  | .direction => [0]
  | .k u v => 1 :: (u.code ++ v.code)
  | .j p u v => 2 :: (p.code ++ u.code ++ v.code)
  | .hess p q u v => 3 :: (p.code ++ q.code ++ u.code ++ v.code)
  | .third p q r u v => 4 :: (p.code ++ q.code ++ r.code ++ u.code ++ v.code)
  | .fourth p q r s u v => 5 :: (p.code ++ q.code ++ r.code ++ s.code ++ u.code ++ v.code)

def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLE as bs else decide (a < b)

def insertTree (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys => if lexLE x.code y.code then x :: y :: ys else y :: insertTree x ys

def branch (spatial : List Tree) (l r : Tree) : Option Tree :=
  match spatial with
  | [] => some (.k l r)
  | [a] => some (.j a l r)
  | [a,b] => some (.hess a b l r)
  | [a,b,c] => some (.third a b c l r)
  | [a,b,c,d] => some (.fourth a b c d l r)
  | _ => none

/-- Build the canonical representative under the two input symmetries. -/
def product (spatial : List Tree) (u v : Tree) : Option Tree :=
  let args := spatial.foldr insertTree []
  if lexLE u.code v.code then branch args u v else branch args v u

structure Term where
  tree : Tree
  power : ℕ
  coeff : ℚ
  deriving DecidableEq, Inhabited, Repr

abbrev TimePolynomial := List Term

def combine (m : Term) : TimePolynomial → TimePolynomial
  | [] => if m.coeff = 0 then [] else [m]
  | n :: ns =>
    if m.tree = n.tree ∧ m.power = n.power then
      if m.coeff + n.coeff = 0 then ns else {m with coeff := m.coeff+n.coeff} :: ns
    else n :: combine m ns

def collect (p : TimePolynomial) : TimePolynomial := p.foldr combine []

def scale (s : ℚ) (p : TimePolynomial) : TimePolynomial :=
  p.map (fun m ↦ {m with coeff := s*m.coeff})

def same (p q : TimePolynomial) : Bool := (collect (p ++ scale (-1) q)).isEmpty

def differentiate (p : TimePolynomial) : TimePolynomial :=
  p.filterMap fun m ↦ if m.power = 0 then none else
    some {m with power := m.power-1, coeff := m.coeff*m.power}

def atTime (p : TimePolynomial) (t : ℚ) : TimePolynomial :=
  collect (p.map (fun m ↦ {m with power := 0, coeff := m.coeff*t^m.power}))

/-- The inverse of the second time derivative with zero data at `±1`. -/
def dirichlet (p : TimePolynomial) : TimePolynomial :=
  collect (p.flatMap fun m ↦
    let k : ℕ := m.power+2
    let a := m.coeff/((k:ℚ)*(k-1))
    [⟨m.tree,k,a⟩,⟨m.tree,k%2,-a⟩])



def compositions : ℕ → ℕ → List (List ℕ)
  | n, 0 => if n = 0 then [[]] else []
  | n, k+1 => (List.range n).flatMap fun i ↦
      (compositions (n-(i+1)) k).map ((i+1) :: ·)

def choices {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun m ↦ (choices ps).map (m :: ·)

def productTerm (ps : List Term) (u v : Term) : Option Term := do
  let tree ← product (ps.map Term.tree) u.tree v.tree
  return ⟨tree,(ps.map Term.power).sum+u.power+v.power,(ps.map Term.coeff).prod*u.coeff*v.coeff⟩

def applyProduct (positions : List TimePolynomial) (left right : TimePolynomial) : TimePolynomial :=
  (choices positions).flatMap fun ps ↦
    left.flatMap fun u ↦ right.filterMap (productTerm ps u)

def forcing (σ : ℚ) (paths : List TimePolynomial) (n : ℕ) : TimePolynomial :=
  collect ((List.range (n-1)).flatMap fun s ↦
    (compositions n (s+2)).flatMap fun ds ↦
      let positions := (ds.take s).map (fun j ↦ paths[j]?.getD [])
      match ds.drop s with
      | [i,j] => scale (-σ/(s.factorial:ℚ))
          (applyProduct positions (differentiate (paths[i]?.getD [])) (differentiate (paths[j]?.getD [])))
      | _ => [])

def signedPaths (σ : ℚ) : List TimePolynomial :=
  [2,3,4,5,6].foldl (fun paths n ↦ paths ++ [dirichlet (forcing σ paths n)])
    [[],[⟨.direction,1,1⟩]]

def midpointCoefficient (n : ℕ) : TimePolynomial :=
  collect (atTime ((signedPaths 1)[n]?.getD []) 0 ++ atTime ((signedPaths (-1))[n]?.getD []) 0)

end EuclideanMidpointRigidity.Jet


noncomputable section
namespace EuclideanMidpointRigidity.Jet.DirichletNormal
set_option maxHeartbeats 1000000

abbrev Key := Tree × Nat

def key (m : Term) : Key := (m.tree,m.power)

def valuation (w : Key → Rat) : TimePolynomial → Rat
  | [] => 0
  | m :: ms => m.coeff * w (key m) + valuation w ms

def normal : TimePolynomial → Prop
  | [] => True
  | m :: ms => m.coeff ≠ 0 ∧ (∀ x ∈ ms, key x ≠ key m) ∧ normal ms

private theorem key_eq {a b : Term} (h : a.tree = b.tree ∧ a.power = b.power) :
    key a = key b := Prod.ext h.1 h.2

private theorem key_ne {a b : Term} (h : ¬(a.tree = b.tree ∧ a.power = b.power)) :
    key a ≠ key b := by
  intro e
  exact h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem valuation_combine (w : Key → Rat) (m : Term) (p : TimePolynomial) :
    valuation w (combine m p) = m.coeff * w (key m) + valuation w p := by
  induction p with
  | nil =>
    by_cases hz : m.coeff = 0 <;> simp [combine, hz, valuation, Rat.zero_add, Rat.zero_mul, Rat.add_zero]
  | cons a as ih =>
    by_cases e : m.tree = a.tree ∧ m.power = a.power
    · have he := key_eq e
      by_cases hz : m.coeff + a.coeff = 0
      · simp only [combine, if_pos e, if_pos hz, valuation, he]
        grind
      · simp only [combine, if_pos e, if_neg hz, valuation]
        change (m.coeff + a.coeff) * w (key m) + _ = _
        rw [he]
        grind
    · simp only [combine, if_neg e, valuation, ih]
      grind

theorem valuation_collect (w : Key → Rat) (p : TimePolynomial) :
    valuation w (collect p) = valuation w p := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change valuation w (combine m (collect ms)) = m.coeff*w (key m) + valuation w ms
    rw [valuation_combine, ih]

theorem valuation_append (w : Key → Rat) (p q : TimePolynomial) :
    valuation w (p ++ q) = valuation w p + valuation w q := by
  induction p with
  | nil => simp [valuation, Rat.zero_add]
  | cons m ms ih =>
    simp only [List.cons_append, valuation, ih]
    grind

end EuclideanMidpointRigidity.Jet.DirichletNormal
namespace EuclideanMidpointRigidity.Jet
/-- Every rational endpoint whose square is one evaluates powers by their parity. -/
theorem rat_endpoint_pow_mod_two (t : Rat) (hu : t*t=1) (k : Nat) :
    t^k = t^(k%2) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      have h := ih n (by omega)
      calc
        t^(n+2) = t^n * (t*t) := by rw [Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
        _ = t^n := by rw [hu, Rat.mul_one]
        _ = t^(n%2) := h
        _ = t^((n+2)%2) := by rw [show (n+2)%2 = n%2 by omega]

theorem dirichlet_monomial_endpoint (k : Nat) (a t : Rat) (ht : t=1 ∨ t= -1) :
    a*t^k + (-a)*t^(k%2) = 0 := by
  have hu : t*t=1 := by
    rcases ht with rfl|rfl
    · exact Rat.mul_one _
    · rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
  rw [rat_endpoint_pow_mod_two t hu k, Rat.neg_mul, Rat.add_neg_cancel]

end EuclideanMidpointRigidity.Jet

noncomputable section
namespace EuclideanMidpointRigidity.Jet.TreeGrading

/-- Number of connection tensors in a formal jet tree. -/
def degree : Tree → Nat
  | .direction => 0
  | .k u v => 1 + degree u + degree v
  | .j p u v => 1 + degree p + degree u + degree v
  | .hess p q u v => 1 + degree p + degree q + degree u + degree v
  | .third p q r u v => 1 + degree p + degree q + degree r + degree u + degree v
  | .fourth p q r s u v => 1 + degree p + degree q + degree r + degree s + degree u + degree v

theorem insert_degree (x : Tree) (xs : List Tree) :
    ((insertTree x xs).map degree).sum = degree x + (xs.map degree).sum := by
  induction xs with
  | nil => simp [insertTree]
  | cons y ys ih =>
    by_cases h : lexLE x.code y.code <;> simp [insertTree, h, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem sorted_degree (xs : List Tree) :
    ((xs.foldr insertTree []).map degree).sum = (xs.map degree).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [insert_degree, ih]

theorem branch_degree {ps : List Tree} {u v t : Tree} (h : branch ps u v = some t) :
    degree t = 1 + (ps.map degree).sum + degree u + degree v := by
  cases ps with
  | nil => cases h; simp [degree]
  | cons a ps => cases ps with
    | nil => cases h; simp [degree]
    | cons b ps => cases ps with
      | nil => cases h; simp [degree, Nat.add_assoc]
      | cons c ps => cases ps with
        | nil => cases h; simp [degree, Nat.add_assoc]
        | cons d ps => cases ps with
          | nil => cases h; simp [degree, Nat.add_assoc]
          | cons e es => cases h

theorem product_degree {ps : List Tree} {u v t : Tree} (h : product ps u v = some t) :
    degree t = 1 + (ps.map degree).sum + degree u + degree v := by
  unfold product at h
  split at h
  · simpa only [sorted_degree] using branch_degree h
  · have result := branch_degree h
    rw [sorted_degree] at result
    omega

end EuclideanMidpointRigidity.Jet.TreeGrading

noncomputable section
namespace EuclideanMidpointRigidity.Jet.TreeGrading

def rescaleTerm (r : Rat) (m : Term) : Term :=
  {m with coeff := r ^ degree m.tree * m.coeff}

def rescale (r : Rat) (p : TimePolynomial) : TimePolynomial := p.map (rescaleTerm r)

theorem power_add (r : Rat) (m n : Nat) : r ^ (m+n) = r^m * r^n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ n ih => simp only [Nat.add_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem power_nonzero {r : Rat} (hr : r ≠ 0) (n : Nat) : r^n ≠ 0 := by
  induction n with
  | zero => simpa only [Rat.pow_zero] using (by decide : (1 : Rat) ≠ 0)
  | succ n ih => simp [Rat.pow_succ, Rat.mul_eq_zero, ih, hr]

theorem combine_rescale {r : Rat} (hr : r ≠ 0) (m : Term) (p : TimePolynomial) :
    rescale r (combine m p) = combine (rescaleTerm r m) (rescale r p) := by
  induction p with
  | nil =>
    have h := power_nonzero hr (degree m.tree)
    by_cases hm : m.coeff = 0 <;> simp [rescale, combine, rescaleTerm, hm, Rat.mul_eq_zero, h]
  | cons n ns ih =>
    by_cases he : m.tree = n.tree ∧ m.power = n.power
    · by_cases hz : m.coeff+n.coeff = 0
      · simp [rescale, combine, rescaleTerm, he, hz, ← Rat.mul_add]
      · simp [rescale, combine, rescaleTerm, he, hz, ← Rat.mul_add, Rat.mul_eq_zero, power_nonzero hr]
    · change (combine m (n :: ns)).map (rescaleTerm r) = combine (rescaleTerm r m) (rescaleTerm r n :: rescale r ns)
      have hne : ¬((rescaleTerm r m).tree = (rescaleTerm r n).tree ∧ (rescaleTerm r m).power = (rescaleTerm r n).power) := he
      rw [combine, if_neg he, combine, if_neg hne, List.map_cons]
      exact congrArg (rescaleTerm r n :: ·) ih

theorem collect_rescale {r : Rat} (hr : r ≠ 0) (p : TimePolynomial) :
    rescale r (collect p) = collect (rescale r p) := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change rescale r (combine m (collect ms)) = combine (rescaleTerm r m) (collect (rescale r ms))
    rw [combine_rescale hr, ih]

theorem scale_rescale (r s : Rat) (p : TimePolynomial) :
    rescale r (scale s p) = scale s (rescale r p) := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    change rescaleTerm r {m with coeff := s*m.coeff} :: rescale r (scale s ms) =
      {(rescaleTerm r m) with coeff := s*(rescaleTerm r m).coeff} :: scale s (rescale r ms)
    simp only [rescaleTerm, ih]
    have h : r^degree m.tree * (s*m.coeff) = s*(r^degree m.tree*m.coeff) := by grind
    rw [h]

theorem differentiate_rescale (r : Rat) (p : TimePolynomial) :
    rescale r (differentiate p) = differentiate (rescale r p) := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
    by_cases hz : m.power = 0 <;> simp [differentiate, rescale, rescaleTerm, hz, Rat.mul_assoc] at ih ⊢
    all_goals exact ih

end EuclideanMidpointRigidity.Jet.TreeGrading

noncomputable section
namespace EuclideanMidpointRigidity.Jet.TreeGrading

theorem dirichlet_rescale {r : Rat} (hr : r ≠ 0) (p : TimePolynomial) :
    rescale r (dirichlet p) = dirichlet (rescale r p) := by
  unfold dirichlet
  rw [collect_rescale hr]
  apply congrArg collect
  simp only [rescale, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil]
  apply congrArg (fun f ↦ p.flatMap f)
  funext m
  simp only [rescaleTerm, Rat.div_def, Rat.mul_assoc, Rat.mul_neg]

theorem atTime_rescale {r : Rat} (hr : r ≠ 0) (p : TimePolynomial) (t : Rat) :
    rescale r (atTime p t) = atTime (rescale r p) t := by
  unfold atTime
  rw [collect_rescale hr]
  apply congrArg collect
  simp only [rescale, List.map_map, Function.comp_def, rescaleTerm, Rat.mul_assoc]

end EuclideanMidpointRigidity.Jet.TreeGrading

noncomputable section
namespace EuclideanMidpointRigidity.Jet.TreeGrading

def scalarTerm (r : Rat) (m : Term) : Term := {m with coeff := r*m.coeff}

theorem product_weights (r : Rat) (ms : List Term) :
    (ms.map (fun m ↦ r ^ degree m.tree * m.coeff)).prod =
    r ^ (ms.map (fun m ↦ degree m.tree)).sum * (ms.map Term.coeff).prod := by
  induction ms with
  | nil => simp [Rat.pow_zero]
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, power_add]
    grind

theorem productTerm_rescale (r : Rat) (ps : List Term) (u v : Term) :
    (productTerm ps u v).map (rescaleTerm r) =
    (productTerm (ps.map (rescaleTerm r)) (rescaleTerm r u) (rescaleTerm r v)).map (scalarTerm r) := by
  unfold productTerm
  simp only [List.map_map, Function.comp_def, rescaleTerm]
  cases h : product (ps.map Term.tree) u.tree v.tree with
  | none => rfl
  | some t =>
    have hd := product_degree h
    apply congrArg (fun c : Rat ↦ some (⟨t, (ps.map Term.power).sum + u.power + v.power, c⟩ : Term))
    change r^degree t * ((ps.map Term.coeff).prod*u.coeff*v.coeff) = r * ((ps.map (fun m ↦ r^degree m.tree*m.coeff)).prod * (r^degree u.tree*u.coeff) * (r^degree v.tree*v.coeff))
    rw [hd, List.map_map, Function.comp_def, power_add, power_add, power_add, product_weights]
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind

theorem choices_map {α β : Type} (f : α → β) (xss : List (List α)) :
    choices (xss.map (List.map f)) = (choices xss).map (List.map f) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.map_cons, choices, ih, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem applyProduct_rescale (r : Rat) (positions : List TimePolynomial) (left right : TimePolynomial) :
    rescale r (applyProduct positions left right) =
    scale r (applyProduct (positions.map (rescale r)) (rescale r left) (rescale r right)) := by
  change (applyProduct positions left right).map (rescaleTerm r) =
    (applyProduct (positions.map (List.map (rescaleTerm r))) (left.map (rescaleTerm r)) (right.map (rescaleTerm r))).map (scalarTerm r)
  simp only [applyProduct, choices_map, List.flatMap_map, List.map_flatMap, List.map_filterMap, List.filterMap_map, Function.comp_def]
  simp only [productTerm_rescale]

end EuclideanMidpointRigidity.Jet.TreeGrading

noncomputable section
namespace EuclideanMidpointRigidity.Jet.TreeGrading

private theorem get_rescale (r : Rat) (ps : List TimePolynomial) (i : Nat) :
    ((ps.map (rescale r))[i]?).getD [] = rescale r ((ps[i]?).getD []) := by
  rw [List.getElem?_map]
  cases ps[i]? <;> rfl

private theorem scale_scale (a b : Rat) (p : TimePolynomial) :
    scale a (scale b p) = scale (a*b) p := by
  simp only [scale, List.map_map, Function.comp_def, Rat.mul_assoc]

theorem forcing_rescale {r : Rat} (hr : r ≠ 0) (σ : Rat) (paths : List TimePolynomial) (n : Nat) :
    rescale r (forcing σ paths n) = forcing (r*σ) (paths.map (rescale r)) n := by
  unfold forcing
  rw [collect_rescale hr]
  apply congrArg collect
  change (List.map (rescaleTerm r) _) = _
  simp only [List.map_flatMap]
  apply congrArg (fun f ↦ (List.range (n-1)).flatMap f)
  funext s
  apply congrArg (fun f ↦ (compositions n (s+2)).flatMap f)
  funext ds
  split
  · rename_i i j _
    change rescale r (scale _ _) = scale _ _
    rw [scale_rescale, applyProduct_rescale, scale_scale]
    simp only [get_rescale, List.map_map, Function.comp_def, differentiate_rescale]
    congr 1
    simp only [Rat.div_def]
    grind
  · rfl

theorem path_steps_rescale {r : Rat} (hr : r ≠ 0) (σ : Rat) (orders : List Nat) (initial : List TimePolynomial) :
    (orders.foldl (fun ps n ↦ ps ++ [dirichlet (forcing σ ps n)]) initial).map (rescale r) =
    orders.foldl (fun ps n ↦ ps ++ [dirichlet (forcing (r*σ) ps n)]) (initial.map (rescale r)) := by
  induction orders generalizing initial with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil, dirichlet_rescale hr, forcing_rescale hr]

theorem signedPaths_rescale {r : Rat} (hr : r ≠ 0) (σ : Rat) :
    (signedPaths σ).map (rescale r) = signedPaths (r*σ) := by
  unfold signedPaths
  rw [path_steps_rescale hr]
  simp [rescale, rescaleTerm, degree, Rat.pow_zero]

end EuclideanMidpointRigidity.Jet.TreeGrading

noncomputable section
namespace EuclideanMidpointRigidity.Jet.TreeGrading
open DirichletNormal

def coefficient (t : Tree) (k : Nat) (p : TimePolynomial) : Rat :=
  valuation (fun key ↦ if key = (t,k) then 1 else 0) p

theorem coefficient_rescale (r : Rat) (t : Tree) (k : Nat) (p : TimePolynomial) :
    coefficient t k (rescale r p) = r^degree t * coefficient t k p := by
  induction p with
  | nil => exact (Rat.mul_zero _).symm
  | cons m ms ih =>
    change (r^degree m.tree*m.coeff)*(if key m = (t,k) then 1 else 0) + coefficient t k (rescale r ms) =
      r^degree t * (m.coeff*(if key m = (t,k) then 1 else 0) + coefficient t k ms)
    rw [ih, Rat.mul_add]
    by_cases h : key m = (t,k)
    · have htree : m.tree = t := congrArg Prod.fst h
      simp only [h, if_true, Rat.mul_one, htree]
    · simp [h, Rat.mul_zero]

theorem signed_projection (r : Rat) (t : Tree) (k : Nat) (p : TimePolynomial) :
    coefficient t k (collect (p ++ rescale r p)) = (1+r^degree t)*coefficient t k p := by
  unfold coefficient
  rw [valuation_collect, valuation_append]
  change coefficient t k p + coefficient t k (rescale r p) = _
  rw [coefficient_rescale, Rat.add_mul, Rat.one_mul]
  rfl

theorem midpoint_projection (n : Nat) (t : Tree) (k : Nat) :
    coefficient t k (midpointCoefficient n) =
      (1+(-1:Rat)^degree t)*coefficient t k (atTime ((signedPaths 1)[n]?.getD []) 0) := by
  have hn : (-1 : Rat) ≠ 0 := by decide
  have hs : signedPaths (-1) = (signedPaths 1).map (rescale (-1)) := by
    simpa only [Rat.mul_one] using (signedPaths_rescale hn 1).symm
  have hp : ((signedPaths (-1))[n]?).getD [] = rescale (-1) (((signedPaths 1)[n]?).getD []) := by
    rw [hs, List.getElem?_map]
    cases (signedPaths 1)[n]? <;> rfl
  unfold midpointCoefficient
  rw [hp, ← atTime_rescale hn, signed_projection]

theorem midpoint_odd_vanishes (n : Nat) (t : Tree) (k : Nat) (h : degree t % 2 = 1) :
    coefficient t k (midpointCoefficient n) = 0 := by
  rw [midpoint_projection, rat_endpoint_pow_mod_two (-1) (by decide +kernel) (degree t), h]
  rw [show (1:Rat) + (-1:Rat)^1 = 0 by decide +kernel, Rat.zero_mul]

theorem midpoint_even_doubles (n : Nat) (t : Tree) (k : Nat) (h : degree t % 2 = 0) :
    coefficient t k (midpointCoefficient n) =
    2 * coefficient t k (atTime ((signedPaths 1)[n]?.getD []) 0) := by
  rw [midpoint_projection, rat_endpoint_pow_mod_two (-1) (by decide +kernel) (degree t), h]
  rw [show (1:Rat) + (-1:Rat)^0 = 2 by decide +kernel]

end EuclideanMidpointRigidity.Jet.TreeGrading
