import Level24SeedArithmetic
import OutsideSuccessorProduct

/-! Integer polynomial identities for the finite level-24 cyclotomic certificates.
The coefficient lists are in ascending order. -/
namespace Level24CyclotomicValues

def eval (x : Int) : List Int → Int
  | [] => 0
  | a :: t => a + x * eval x t

private def add : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a+b) :: add xs ys

private theorem eval_add (x : Int) (a b : List Int) :
    eval x (add a b) = eval x a + eval x b := by
  induction a generalizing b with
  | nil => simp [add, eval]
  | cons a t ih =>
    cases b with
    | nil => simp [add, eval]
    | cons b s => simp only [add, eval, ih]; grind

private theorem eval_scale (x a : Int) (f : List Int) :
    eval x (f.map (fun b => a*b)) = a * eval x f := by
  induction f with
  | nil => simp [eval]
  | cons h t ih => simp only [List.map_cons, eval, ih]; grind

private def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: t, f => add (f.map (fun b => a*b)) (0 :: mul t f)

private theorem eval_mul (x : Int) (a b : List Int) :
    eval x (mul a b) = eval x a * eval x b := by
  induction a with
  | nil => simp [mul, eval]
  | cons h t ih => simp only [mul, eval_add, eval_scale, eval, ih]; grind

private def oneTerm : Nat → List Int
  | 0 => [1]
  | n+1 => 0 :: oneTerm n

private theorem eval_oneTerm (x : Int) (n : Nat) : eval x (oneTerm n) = x ^ n := by
  induction n with
  | zero => simp [oneTerm, eval]
  | succ n ih => simp [oneTerm, eval, ih, Int.pow_succ, Int.mul_comm]

private def product : List (List Int) → List Int
  | [] => [1]
  | f :: fs => mul f (product fs)

private theorem eval_product (x : Int) (fs : List (List Int)) :
    eval x (product fs) = (fs.map (eval x)).prod := by
  induction fs with
  | nil => simp [product, eval]
  | cons f fs ih => simp [product, eval_mul, ih]

private theorem eval_congr {x y q : Int} (same : x % q = y % q) (f : List Int) :
    eval x f % q = eval y f % q := by
  induction f with
  | nil => rfl
  | cons a t ih =>
    simp only [eval]
    have hmul : x * eval x t % q = y * eval y t % q := by
      calc
        _ = ((x%q)*(eval x t%q))%q := Int.mul_emod ..
        _ = ((y%q)*(eval y t%q))%q := by rw [same, ih]
        _ = _ := (Int.mul_emod ..).symm
    calc
      _ = (a%q+(x*eval x t)%q)%q := Int.add_emod ..
      _ = (a%q+(y*eval y t)%q)%q := by rw [hmul]
      _ = _ := (Int.add_emod ..).symm

private def alternating (prime step : Nat) : List Int :=
  (List.range ((prime-1)*step+1)).map fun i =>
    if i % step = 0 then (-1 : Int) ^ (i / step) else 0

/-- Coefficients of the supported doubled-index cyclotomic polynomials. -/
def coefficients : Nat → List Int
  | 1 => [1, 1]
  | 5 => alternating 5 1
  | 7 => alternating 7 1
  | 19 => alternating 19 1
  | 25 => alternating 5 5
  | 37 => alternating 37 1
  | 49 => alternating 7 7
  | 53 => alternating 53 1
  | 83 => alternating 83 1
  | 95 => [1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0,
    0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0, -1,
    -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1]
  | 97 => alternating 97 1
  | 101 => alternating 101 1
  | 109 => alternating 109 1
  | 113 => alternating 113 1
  | 185 => [1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0,
    0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1,
    -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, 0, 1, 1,
    1, 1, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1,
    0, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1,
    -1, 0, 0, 0, 1, 1]
  | _ => []

def indices : List Nat := [1, 5, 7, 19, 25, 37, 49, 53, 83, 95, 97, 101, 109, 113, 185]

def witnesses : List (Nat × Nat) := [(5, 1949), (7, 87299), (25, 3559), (37, 3700097), (49, 2617), (53, 149867), (83, 47), (97, 4937), (101, 2447), (109, 4909), (113, 3209), (185, 619), (19, 31), (95, 31)]
def divisors (d : Nat) : List Nat := ((List.range d).map Nat.succ).filter (fun h => decide (h ∣ d))

private def productCheck (d : Nat) : Bool :=
  product ((divisors d).map coefficients) == add [1] (oneTerm d)

set_option maxRecDepth 4096 in
private theorem checkedProducts : indices.all productCheck = true := by decide

/-- The tabulated monic factors multiply to the defining binomial for every supported index. -/
theorem component_product (x : Int) {d : Nat} (mem : d ∈ indices) :
    ((divisors d).map (fun h => eval x (coefficients h))).prod = x ^ d + 1 := by
  have checked := List.all_eq_true.mp checkedProducts d mem
  have eq : product ((divisors d).map coefficients) = add [1] (oneTerm d) := beq_iff_eq.mp checked
  have value := congrArg (eval x) eq
  simpa [eval_product, eval_add, eval_oneTerm, eval, List.map_map, Function.comp_def, Int.add_comm] using value

/-- First nonzero coefficient after the constant term, for the finite coefficient argument. -/
def firstNonconstant (f : List Int) : Option Int :=
  (f.tail.dropWhile (fun c => c == 0)).head?

def shape (f : List Int) : Prop :=
  f.head? = some 1 ∧ f.getLast? = some 1 ∧
    (firstNonconstant f = some 1 ∨ firstNonconstant f = some (-1))

instance (f : List Int) : Decidable (shape f) := by unfold shape; infer_instance

private theorem checkedShapes : indices.all (fun d => decide (shape (coefficients d))) = true := by decide

theorem component_shape {d : Nat} (mem : d ∈ indices) : shape (coefficients d) :=
  of_decide_eq_true (List.all_eq_true.mp checkedShapes d mem)

private def residueCheck (row : Nat × Nat) : Bool :=
  let q : Int := row.2
  let x : Int := Level24SeedArithmetic.squareResidue 53 row.2 24
  eval x (coefficients row.1) % q == q - 1

set_option maxRecDepth 4096 in
private theorem checkedResidues : witnesses.all residueCheck = true := by decide

private theorem cast_residues {x r q : Nat} (h : r = x % q) :
    (x : Int) % (q : Int) = (r : Int) % (q : Int) := by
  rw [← Int.natCast_emod, ← Int.natCast_emod, h, Nat.mod_mod]

/-- Every named successor prime divides the evaluated polynomial plus one. -/
theorem successor_residue {d q : Nat} (mem : (d,q) ∈ witnesses) :
    eval (↑(53 ^ (2^24) : Nat)) (coefficients d) % (q : Int) = (q : Int) - 1 := by
  have same := cast_residues (Level24SeedArithmetic.squareResidue_eq 53 q 24)
  have check := List.all_eq_true.mp checkedResidues (d,q) mem
  exact (eval_congr same (coefficients d)).trans (beq_iff_eq.mp check)

theorem successor_dvd {d q : Nat} (mem : (d,q) ∈ witnesses) :
    (q : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients d) + 1 := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  rw [← Int.emod_add_emod _ (q : Int) 1, successor_residue mem, Int.sub_add_cancel, Int.emod_self]


private theorem even_residue31 (j : Nat) :
    Level24SeedArithmetic.squareResidue 53 31 (2*j+2) = 20 ∨
    Level24SeedArithmetic.squareResidue 53 31 (2*j+2) = 9 := by
  induction j with
  | zero => decide
  | succ j ih =>
    let square := fun x : Nat => x*x%31
    have step : Level24SeedArithmetic.squareResidue 53 31 (2*(j+1)+2) =
        square (square (Level24SeedArithmetic.squareResidue 53 31 (2*j+2))) := by
      rw [Nat.mul_succ]
      rfl
    rcases ih with h | h <;> rw [step, h] <;> decide

set_option maxRecDepth 4096 in
/-- The two components have 31 as a common successor divisor at every even level k ≥ 2. -/
theorem shared_successor31 {d : Nat} (hd : d = 19 ∨ d = 95) (j : Nat) :
    (31 : Int) ∣ eval (↑(53 ^ (2^(2*j+2)) : Nat)) (coefficients d) + 1 := by
  have same := cast_residues (Level24SeedArithmetic.squareResidue_eq 53 31 (2*j+2))
  have hval := eval_congr same (coefficients d)
  have cert : eval (↑(53 ^ (2^(2*j+2)) : Nat)) (coefficients d) % 31 = 30 := by
    refine hval.trans ?_
    rcases even_residue31 j with h | h <;> rw [h] <;> rcases hd with rfl | rfl <;> decide
  apply Int.dvd_iff_emod_eq_zero.mpr
  rw [← Int.emod_add_emod _ 31 1, cert]
  decide

private theorem first_expansion (p c : Int) (r : Nat) (f : List Int)
    (h : (f.dropWhile (fun z => z == 0)).head? = some c) :
    ∃ s : Nat, ∃ v : Int, eval (p^(r+1)) f = p^((r+1)*s) * (c+p*v) := by
  induction f with
  | nil => simp at h
  | cons a t ih =>
    by_cases z : a = 0
    · subst a
      have ht : (t.dropWhile (fun z => z == 0)).head? = some c := by simpa using h
      obtain ⟨s,v,hv⟩ := ih ht
      refine ⟨s+1,v,?_⟩
      rw [eval, hv, Nat.mul_succ, Int.pow_add]
      grind
    · have ac : a = c := by simpa [List.dropWhile_cons, z] using h
      refine ⟨0,p^r * eval (p^(r+1)) t,?_⟩
      rw [eval, ac]
      simp only [Nat.mul_zero, Int.pow_zero, Int.one_mul, Int.pow_succ p r]
      grind

/-- A polynomial with initial coefficient one and first nonconstant coefficient ±1
cannot have all its factors of the indicated form at any positive power of the base. -/
theorem no_pure_successor_product (p : Int) (hp : 3 < p) (r : Nat) (f : List Int)
    (hhead : f.head? = some 1) (hc : firstNonconstant f = some 1 ∨ firstNonconstant f = some (-1))
    (ms : List Nat) (hne : ms ≠ []) (hd : ms.Nodup) (hpos : ∀ m ∈ ms, 0 < m) :
    (ms.map (fun m => 2*p^m-1)).prod ≠ eval (p^(r+1)) f := by
  cases f with
  | nil => simp at hhead
  | cons a g =>
    have ha : a = 1 := by simpa using hhead
    subst a
    obtain ⟨c, sign, hval⟩ : ∃ c : Int, (c = 1 ∨ c = -1) ∧
        (g.dropWhile (fun z => z == 0)).head? = some c := by
      rcases hc with h | h
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨-1, Or.inr rfl, h⟩
    obtain ⟨s,v,eq⟩ := first_expansion p c r g hval
    have form : eval (p^(r+1)) (1::g) = 1 + p^((r+1)*s+(r+1)) * (c+p*v) := by
      rw [eval, eq, Int.pow_add]
      grind
    rw [form]
    exact OutsideSuccessorProduct.distinct_exponent_obstruction p hp ms hne hd hpos
      ((r+1)*s+(r+1)) (by omega) c v sign

/-- All supported cyclotomic components satisfy the obstruction at any positive power of the base. -/
theorem component_requires_outside (p : Int) (hp : 3 < p) (r : Nat) {d : Nat} (mem : d ∈ indices)
    (ms : List Nat) (hne : ms ≠ []) (hd : ms.Nodup) (hpos : ∀ m ∈ ms, 0 < m) :
    (ms.map (fun m => 2*p^m-1)).prod ≠ eval (p^(r+1)) (coefficients d) :=
  no_pure_successor_product p hp r _ (component_shape mem).1 (component_shape mem).2.2 ms hne hd hpos

/-- At every dyadic level, a listed component at 53^(2^k) cannot consist entirely
of primes whose odd half-successors are powers of 53. The list hypothesis records
the distinct positive exponents in such a factorization. -/
theorem repeated53_obstruction (k : Nat) {d : Nat} (mem : d ∈ indices)
    (ms : List Nat) (hne : ms ≠ []) (hd : ms.Nodup) (hpos : ∀ m ∈ ms, 0 < m) :
    (ms.map (fun m => 2*(53:Int)^m-1)).prod ≠ eval ((53:Int)^(2^k)) (coefficients d) := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hr]
  exact component_requires_outside 53 (by decide) r mem ms hne hd hpos

end Level24CyclotomicValues
