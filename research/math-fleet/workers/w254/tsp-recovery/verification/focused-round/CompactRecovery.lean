prelude
import Header
import BlockBudget
import Init.Data.List.Perm
namespace OMA.S_mo_515627
structure Route (V : Type) where
  start : V
  middle : List V
  finish : V

def Route.vertices {V : Type} (r : Route V) := r.start :: (r.middle ++ [r.finish])

def walkCost {V : Type} (w : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => w x y
  | z :: zs, y => w x z + walkCost w z zs y

def Route.cost {V : Type} (r : Route V) (w : V → V → ℝ) :=
  walkCost w r.start r.middle r.finish

def shifted {V : Type} (w : V → V → ℝ) (p : V → ℝ) (u v : V) :=
  w u v + p u + p v

def completion {V : Type} (w : V → V → ℝ) (a : V) (r : Route V) :=
  r.cost w + w a r.start + w a r.finish

def minimumOn {V : Type} (U : List V) (f : Route V → ℝ) (r : Route V) :=
  r.vertices.Perm U ∧ ∀ q : Route V, q.vertices.Perm U → f r ≤ f q

def cycleFromPath : Prop :=
  ∀ {V : Type} (U : List V) (w : V → V → ℝ) (a : V) (r : Route V),
    minimumOn U (fun q => q.cost (shifted w (fun v => -w a v))) r ↔
    minimumOn U (completion w a) r
def tourCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => walkCost w x xs x

def admissibleTour (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → tourCost w t ≤ tourCost w s

def pathCost (w : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => w x y + pathCost w (y :: xs)


def Route.endsAt {V : Type} (r : Route V) (b : V) := r.start = b ∨ r.finish = b

def pin {V : Type} [DecidableEq V] (w : V → V → ℝ) (a b : V) (M : ℝ) (v : V) :=
  -w a v + (if v = b then M else 0)

def endpointStep : Prop :=
  ∀ {V : Type} [DecidableEq V] (U : List V) (w : V → V → ℝ) (a b : V) (W : ℝ),
    U.Nodup → 0 ≤ W → (∀ x y, ((w x y).natAbs : Int) ≤ W) →
    ∀ q₀ : Route V, q₀.vertices.Perm U → q₀.endsAt b →
    ∀ r : Route V,
      minimumOn U (fun q => q.cost (shifted w (pin w a b ((6 * (U.length : ℝ) + 1) * (W+1))))) r →
      r.endsAt b ∧ ∀ q : Route V, q.vertices.Perm U → q.endsAt b →
        completion w a r ≤ completion w a q

def admissiblePath (n : ℕ) (w : ℕ → ℕ → ℝ) (t : List ℕ) :=
  t.Perm (List.range n) ∧ ∀ s, s.Perm (List.range n) → pathCost w t ≤ pathCost w s

def validEndpoints (oracle : EdgeOracle) :=
  ∀ n w, 2 ≤ n → ∃ t, admissiblePath n (undirected w) t ∧
    t.head? = some (oracle n w).1 ∧ t.getLast? = some (oracle n w).2

/-- A single uniform program, on arbitrary real edge weights and adversarial
valid oracle choices, uses polynomially many steps and polynomial-order queries.
Weights outside the input matrix carry no information. -/
def recovery (oracleSpec : EdgeOracle → Prop)
    (goal : ℕ → (ℕ → ℕ → ℝ) → List ℕ → Prop) : Prop :=
  ∃ (prog : List Instruction) (k : ℕ), ∀ (oracle : EdgeOracle), oracleSpec oracle →
    ∀ (n : ℕ), 3 ≤ n → ∀ w : ℕ → ℕ → ℝ,
      let cap := (n+1)^k
      let input := fun i j => if i < n ∧ j < n then w i j else 0
      let init : Registers := ⟨0, Function.update (fun _ => 0) 0 n, fun _ => 0, fun _ => 0⟩
      let done := run prog input oracle cap cap init
      prog[done.pc]? = none ∧
        goal n (undirected w) ((List.range n).map done.natReg)

end OMA.S_mo_515627
namespace OMA.TspRecovery
open OMA.S_mo_515627
def inputWeight (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  if i<n ∧ j<n then w i j else 0

def effectiveWeight (n : Nat) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  undirected (inputWeight n w)

theorem pathCost_congr_on (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i ∈ t, ∀ j ∈ t, w i j = w' i j) : pathCost w t = pathCost w' t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w x y + pathCost w (y::ys) = w' x y + pathCost w' (y::ys)
    rw [agree x (by simp) y (by simp), pathCost_congr_on w w' (y::ys)
      (fun i hi j hj => agree i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]

theorem pathCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    pathCost w t = pathCost w' t :=
  pathCost_congr_on w w' t (fun i hi j hj =>
    agree i j (List.mem_range.mp (order.mem_iff.mp hi)) (List.mem_range.mp (order.mem_iff.mp hj)))

theorem admissiblePath_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissiblePath k w t ↔ admissiblePath k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← pathCost_congr_range w w' h.1 agree,← pathCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [pathCost_congr_range w w' h.1 agree,pathCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem undirected_agree_on_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) (i j : Nat) (hi : i < k) (hj : j < k) :
    undirected w i j = undirected w' i j :=
  agree _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left i j) hi) (Nat.max_lt.mpr ⟨hi,hj⟩)

end OMA.TspRecovery
namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem walkCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j)
    (start finish : Nat) (mid : List Nat) (hs : start < k) (hf : finish < k)
    (hm : ∀ x ∈ mid, x < k) : walkCost w start mid finish = walkCost w' start mid finish := by
  induction mid generalizing start with
  | nil => exact agree start finish hs hf
  | cons x xs ih =>
    have hx : x < k := hm x (by simp)
    change w start x + walkCost w x xs finish = w' start x + walkCost w' x xs finish
    rw [agree start x hs hx, ih x hx (fun y hy => hm y (List.mem_cons_of_mem _ hy))]

theorem tourCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    tourCost w t = tourCost w' t := by
  cases t with
  | nil => rfl
  | cons x xs =>
    have bounds : ∀ y ∈ x::xs, y < k := fun y hy => List.mem_range.mp (order.mem_iff.mp hy)
    have hx := bounds x (by simp)
    exact walkCost_congr_range w w' agree x x xs hx hx
      (fun y hy => bounds y (List.mem_cons_of_mem _ hy))

theorem admissibleTour_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissibleTour k w t ↔ admissibleTour k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← tourCost_congr_range w w' h.1 agree, ← tourCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [tourCost_congr_range w w' h.1 agree, tourCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem effectiveWeight_agree (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) (hi : i<n) (hj : j<n) :
    effectiveWeight n w i j = undirected w i j :=
  undirected_agree_on_range (inputWeight n w) w
    (fun _ _ ha hb => if_pos ⟨ha,hb⟩) i j hi hj

theorem effectivePath_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissiblePath n (effectiveWeight n w) t ↔ admissiblePath n (undirected w) t :=
  admissiblePath_congr _ _ t (effectiveWeight_agree n w)

theorem effectiveTour_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissibleTour n (effectiveWeight n w) t ↔ admissibleTour n (undirected w) t :=
  admissibleTour_congr _ _ t (effectiveWeight_agree n w)

end OMA.TspRecovery
namespace OMA.TspRecovery
open OMA.S_mo_515627

def goalFor (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (xs : List Nat) : Prop :=
  if tour then admissibleTour n w xs else admissiblePath n w xs

def outputOrder (n : Nat) (s : Registers) : List Nat := (List.range n).map s.natReg

/-- The physical machine obligation uses the clipped input supplied by the statement and the
exact output order at the first halt address. The same cap restricts every oracle call. -/
def FinishedTrace (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle) : Prop :=
  ∃ (ticks : Nat) (done : Registers),
    W254.Exec (program tour) (inputWeight n w) o ((n+1)^7) ticks (initialRegisters n) done ∧
    ticks≤W254.programBound n ∧ done.pc=217 ∧
    goalFor tour n (effectiveWeight n w) (outputOrder n done)

def AllFinished (tour : Bool) : Prop :=
  ∀ o, validEndpoints o → ∀ n, 3≤n → ∀ w, FinishedTrace tour n w o

theorem goalFor_public (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (xs : List Nat) :
    goalFor tour n (effectiveWeight n w) xs ↔ goalFor tour n (undirected w) xs := by
  cases tour with
  | false => exact effectivePath_iff n w xs
  | true => exact effectiveTour_iff n w xs

theorem recovery_of_finished (tour : Bool) (allDone : AllFinished tour) :
    recovery validEndpoints (goalFor tour) := by
  refine ⟨program tour,7,?_⟩
  intro o valid n hn w
  obtain ⟨ticks,done,trace,budget,pc,result⟩ := allDone o valid n hn w
  have beyond : (program tour).length≤done.pc := by rw [program_length,pc] <;> decide
  have raw := W254.exec_run_at_end trace (Nat.le_trans budget (W254.programBound_le_cap n hn)) beyond
  change (program tour)[(run (program tour) (inputWeight n w) o ((n+1)^7) ((n+1)^7)
    (initialRegisters n)).pc]?=none ∧ goalFor tour n (undirected w) (outputOrder n
      (run (program tour) (inputWeight n w) o ((n+1)^7) ((n+1)^7) (initialRegisters n)))
  rw [raw]
  exact ⟨List.getElem?_eq_none beyond,(goalFor_public tour n w _).mp result⟩

theorem recovery_from_traces (paths : endpointStep → AllFinished false)
    (cycles : endpointStep → cycleFromPath → AllFinished true) :
    endpointStep → recovery validEndpoints admissiblePath ∧
      (cycleFromPath → recovery validEndpoints admissibleTour) :=
  fun hp => ⟨recovery_of_finished false (paths hp),
    fun hc => recovery_of_finished true (cycles hp hc)⟩

#print axioms recovery_of_finished
#print axioms recovery_from_traces
end OMA.TspRecovery
