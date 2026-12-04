/-
Minimal game-prediction infrastructure extracted from the accepted Erdős 591 proof.
Original credit: @aliuyar1234. Released under the Apache 2.0 license.
Source: lefttosolve2/open-math-agents, commit
618a8ba165fb9d0097808c5bf546444d1790f289,
proofs/Erdos591.erdos_591.lean.

The extracted declarations retain their proofs and are placed in a separate
namespace. The finite-table and payoff-monotonicity theorems below are new w19
infrastructure. They do not establish simultaneous realizability of games.
-/

import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SimpRw

namespace W19GamePrediction

open Set Filter

-- A position has a countable set of possible moves. Every play terminates,
-- although the lengths of the plays need not have a finite upper bound.
inductive PairGame where
  | terminal (win : Prop)
  | architect (children : ℕ → PairGame)
  | builder (children : ℕ → PairGame)

namespace PairGame

def value : PairGame → Prop
  | terminal p => p
  | architect t => ∃ n, (t n).value
  | builder t => ∀ᶠ n in hyperfilter ℕ, (t n).value

def child : PairGame → ℕ → PairGame
  | terminal p, _ => terminal p
  | architect t, n => t n
  | builder t, n => t n

def position (g : PairGame) : List ℕ → PairGame
  | [] => g
  | n :: ns => (g.child n).position ns

def allowed : PairGame → Set ℕ
  | builder t => {n | (t n).value ↔ (builder t).value}
  | _ => univ

theorem allowed_mem (g : PairGame) : g.allowed ∈ hyperfilter ℕ := by
  cases g with
  | terminal | architect => exact univ_mem
  | builder t =>
    by_cases h : (builder t).value
    · simp only [allowed, h, iff_true]
      exact h
    · change {n | (t n).value ↔ (builder t).value} ∈ hyperfilter ℕ
      simp only [h, iff_false]
      exact
        (Ultrafilter.compl_mem_iff_notMem.mpr h :
          {n | (t n).value}ᶜ ∈ hyperfilter ℕ)

-- Diagonalize the constraints at all positions in one game. At position p
-- every move from a sufficiently late place in f preserves its value.
theorem thin (g : PairGame) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ p : List ℕ, ∀ᶠ k in atTop, f k ∈ (g.position p).allowed := by
  classical
  let idx := Encodable.encode (α := List ℕ)
  let A (i : ℕ) := (g.position ((Encodable.decode (α := List ℕ) i).getD [])).allowed
  have pick (n b : ℕ) : ∃ x : ℕ, b < x ∧ ∀ i ≤ n, x ∈ A i := by
    have hbig : ∀ᶠ x : ℕ in hyperfilter ℕ, b < x :=
      Nat.hyperfilter_le_atTop (eventually_gt_atTop b)
    have hA : ∀ᶠ x : ℕ in hyperfilter ℕ, ∀ i ∈ Finset.range (n+1), x ∈ A i :=
      (Finset.eventually_all _).mpr fun i _ => allowed_mem _
    obtain ⟨x, hx, hxA⟩ := (hbig.and hA).exists
    exact ⟨x, hx, fun i hi => hxA i (Finset.mem_range.mpr (by omega))⟩
  choose next hn hA using pick
  let f : ℕ → ℕ := Nat.rec (next 0 0) fun k last => next (k+1) last
  refine ⟨f, strictMono_nat_of_lt_succ (fun k => hn (k+1) (f k)), ?_⟩
  intro p
  filter_upwards [eventually_ge_atTop (idx p + 1)] with k hk
  cases k with
  | zero => omega
  | succ j =>
    have h := hA (j+1) (f j) (idx p) (by omega)
    simpa [f, A, idx] using h

-- In the winning case the architect chooses an action. In the losing case
-- every architect action loses. At a builder node either conclusion holds
-- for all sufficiently late choices from the same sequence.
def outcome (f : ℕ → ℕ) (winning : Bool) : PairGame → Prop
  | terminal p => if winning then p else ¬ p
  | architect t =>
      if winning then ∃ n, (t n).outcome f winning
      else ∀ n, (t n).outcome f winning
  | builder t => ∀ᶠ k in atTop, (t (f k)).outcome f winning

theorem realize (g : PairGame) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (g.value → g.outcome f true) ∧ (¬ g.value → g.outcome f false) := by
  obtain ⟨f, hf, hall⟩ := g.thin
  have aux (t : PairGame)
      (ht : ∀ p : List ℕ, ∀ᶠ k in atTop, f k ∈ (t.position p).allowed) :
      (t.value → t.outcome f true) ∧ (¬ t.value → t.outcome f false) := by
    induction t with
    | terminal p => simp [value, outcome]
    | architect c ih =>
      have hc (n : ℕ) := ih n (fun p => ht (n :: p))
      exact ⟨fun ⟨n, hn⟩ => ⟨n, (hc n).1 hn⟩,
        fun h n => (hc n).2 (fun hn => h ⟨n, hn⟩)⟩
    | builder c ih =>
      have hc (n : ℕ) := ih n (fun p => ht (n :: p))
      have hgood := ht []
      constructor
      · intro h
        exact hgood.mono fun k hk => (hc (f k)).1 (hk.mpr h)
      · intro h
        exact hgood.mono fun k hk => (hc (f k)).2 (fun v => h (hk.mp v))
  exact ⟨f, hf, aux g hall⟩

theorem outcomeSubsequence (p : PairGame) (f h : ℕ → ℕ) (hh : StrictMono h)
    (b : Bool) (hp : p.outcome f b) : p.outcome (f ∘ h) b := by
  induction p with
  | terminal => exact hp
  | architect t ih =>
    cases b with
    | true => obtain ⟨i,hi⟩ := hp; exact ⟨i,ih _ hi⟩
    | false => exact fun i => ih i (hp i)
  | builder t ih =>
    obtain ⟨n,hn⟩ := eventually_atTop.mp hp
    exact eventually_atTop.mpr ⟨n,fun j hj => ih _ (hn _ (hj.trans (hh.id_le j)))⟩

private theorem valueOfIdentityWin (p : PairGame) (h : p.outcome id true) : p.value := by
  induction p with
  | terminal => exact h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih _ hi⟩
  | builder t ih => exact Nat.hyperfilter_le_atTop (h.mono fun n hn => ih _ hn)

end PairGame

-- Keep the terminal object so that the same tree of moves can be evaluated
-- with several payoffs (for example, the two possible endpoint orders).
inductive LabelledGame (L : Type) where
  | terminal (label : L)
  | architect (children : ℕ → LabelledGame L)
  | builder (children : ℕ → LabelledGame L)

namespace LabelledGame
variable {L C : Type}

def score (p : L → Prop) : LabelledGame L → PairGame
  | terminal l => .terminal (p l)
  | architect t => .architect fun n => (t n).score p
  | builder t => .builder fun n => (t n).score p

theorem valueFiniteUnion [Finite C] (p : C → L → Prop) (t : LabelledGame L) :
    (t.score (fun l => ∃ c, p c l)).value ↔ ∃ c, (t.score (p c)).value := by
  induction t with
  | terminal => rfl
  | architect t ih =>
    change (∃ n, ((t n).score _).value) ↔ ∃ c n, ((t n).score (p c)).value
    simp_rw [ih]
    exact exists_comm
  | builder t ih =>
    change (∀ᶠ n in hyperfilter ℕ, ((t n).score _).value) ↔
      ∃ c, ∀ᶠ n in hyperfilter ℕ, ((t n).score (p c)).value
    simp_rw [ih]
    exact Ultrafilter.eventually_exists_iff

def reindex (h : ℕ → ℕ) : LabelledGame L → LabelledGame L
  | terminal l => terminal l
  | architect t => architect fun n => (t n).reindex h
  | builder t => builder fun n => (t (h n)).reindex h

private theorem outcome_reindex (t : LabelledGame L) (p : L → Prop) (h f : ℕ → ℕ)
    (b : Bool) :
    ((t.reindex h).score p).outcome f b ↔ (t.score p).outcome (h ∘ f) b := by
  induction t with
  | terminal => rfl
  | architect t ih => cases b <;> simp only [reindex, score, PairGame.outcome] <;> simp_rw [ih]
  | builder t ih =>
    change (∀ᶠ n in atTop, (((t (h (f n))).reindex h).score p).outcome f b) ↔ _
    simp_rw [ih]
    rfl

def recordHistory {A : Type} (t : LabelledGame A) (past : List ℕ) :
    LabelledGame (List ℕ × A) :=
  match t with
  | .terminal a => .terminal (past,a)
  | .builder q => .builder fun n => recordHistory (q n) (past ++ [n])
  | .architect q => .architect fun n => recordHistory (q n) (past ++ [n])

private theorem scoreRecord {A : Type} (t : LabelledGame A) (past : List ℕ) (P : A → Prop) :
    ((recordHistory t past).score (fun z => P z.2)) = t.score P := by
  induction t generalizing past with
  | terminal => rfl
  | architect t ih => exact congrArg PairGame.architect (funext fun n => ih n _)
  | builder t ih => exact congrArg PairGame.builder (funext fun n => ih n _)

-- A bounded statistic of the full history can be fixed before the next
-- Builder move. Other simultaneous winning games survive this thinning.
theorem predictFiniteHistory {A C : Type} [Finite C] (t : LabelledGame A)
    (P : A → Prop) (color : List ℕ → A → C) (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c, ((recordHistory t []).score
      (fun z => P z.2 ∧ color z.1 z.2 = c)).outcome (f ∘ g) true := by
  let q := recordHistory t []
  let cond (c : C) (z : List ℕ × A) := P z.2 ∧ color z.1 z.2 = c
  have he : (fun z => ∃ c, cond c z) = fun z : List ℕ × A => P z.2 := by
    funext z
    exact propext ⟨fun ⟨_,hp,_⟩ => hp,fun hp => ⟨_,hp,rfl⟩⟩
  have hw : ((q.reindex f).score (fun z => ∃ c, cond c z)).outcome id true := by
    apply (outcome_reindex q (fun z => ∃ c, cond c z) f id true).mpr
    rw [he,show q = recordHistory t [] from rfl,scoreRecord]
    exact h
  obtain ⟨c,hc⟩ := (valueFiniteUnion cond (q.reindex f)).mp (PairGame.valueOfIdentityWin _ hw)
  obtain ⟨g,hg,win,_⟩ := ((q.reindex f).score (cond c)).realize
  exact ⟨g,hg,c,(outcome_reindex q (cond c) f g true).mp (win hc)⟩

/-! ## Finite tables and later external choices

The selector type is finite, but neither the terminal history length nor the
indices inspected by an observation need to be bounded. All observations must
already be functions of this one game's completed history and terminal label.
The table conclusion fixes every observation at once. A selector may therefore
choose an entry later, even as a function of the full terminal history.
-/

/-- A winning payoff may be weakened without changing the game or subsequence. -/
theorem outcomeTrue_mono (t : LabelledGame L) {P Q : L → Prop}
    (hPQ : ∀ l, P l → Q l) (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    (t.score Q).outcome f true := by
  induction t with
  | terminal l => exact hPQ l h
  | architect t ih =>
    obtain ⟨n, hn⟩ := h
    exact ⟨n, ih n hn⟩
  | builder t ih => exact h.mono fun n hn => ih (f n) hn

/-- Predict a finite dependent table of terminal-history observations. -/
theorem predictFiniteHistoryTable {A E : Type} {C : E → Type}
    [Finite E] [∀ e, Finite (C e)] (t : LabelledGame A)
    (P : A → Prop) (observe : (e : E) → List ℕ → A → C e)
    (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c : (e : E) → C e,
      ((recordHistory t []).score
        (fun z => P z.2 ∧ (fun e => observe e z.1 z.2) = c)).outcome (f ∘ g) true := by
  exact predictFiniteHistory t P (fun past a e => observe e past a) f h

/-- A later selector can read any entry of a table already fixed by prediction.
No finiteness assumption is needed here: that assumption belongs to the earlier
prediction theorem, not to this consequence of table equality. -/
theorem tableOutcome_select {A E : Type} {C : E → Type}
    (t : LabelledGame A) (P : A → Prop)
    (observe : (e : E) → List ℕ → A → C e) (c : (e : E) → C e)
    (f : ℕ → ℕ)
    (h : ((recordHistory t []).score
      (fun z => P z.2 ∧ (fun e => observe e z.1 z.2) = c)).outcome f true)
    (select : List ℕ → A → E) :
    ((recordHistory t []).score
      (fun z => P z.2 ∧ observe (select z.1 z.2) z.1 z.2 = c (select z.1 z.2))).outcome
      f true := by
  apply outcomeTrue_mono (recordHistory t []) _ f h
  intro z hz
  exact ⟨hz.1, congrFun hz.2 (select z.1 z.2)⟩

/-- The prediction subsequence preserves every residual already won on `f`.
The residual family need not be finite: preservation uses the same subsequence
pointwise and asks for no additional simultaneous prediction. -/
theorem predictFiniteHistoryTable_preserving {A E J : Type} {C : E → Type}
    [Finite E] [∀ e, Finite (C e)] (t : LabelledGame A)
    (P : A → Prop) (observe : (e : E) → List ℕ → A → C e)
    (f : ℕ → ℕ) (h : (t.score P).outcome f true)
    (residual : J → PairGame) (hresidual : ∀ j, (residual j).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c : (e : E) → C e,
      ((recordHistory t []).score
        (fun z => P z.2 ∧ (fun e => observe e z.1 z.2) = c)).outcome (f ∘ g) true ∧
      ∀ j, (residual j).outcome (f ∘ g) true := by
  obtain ⟨g, hg, c, hc⟩ := predictFiniteHistoryTable t P observe f h
  exact ⟨g, hg, c, hc,
    fun j => (residual j).outcomeSubsequence f g hg true (hresidual j)⟩

/-- One predicted table works for every later selection rule, while preserving
all existing winning residuals. This is not a statement that different games
have equal tables or that their winning plays admit a common realization. -/
theorem predictFiniteHistoryTable_afterChoice {A E J : Type} {C : E → Type}
    [Finite E] [∀ e, Finite (C e)] (t : LabelledGame A)
    (P : A → Prop) (observe : (e : E) → List ℕ → A → C e)
    (f : ℕ → ℕ) (h : (t.score P).outcome f true)
    (residual : J → PairGame) (hresidual : ∀ j, (residual j).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c : (e : E) → C e,
      (∀ select : List ℕ → A → E,
        ((recordHistory t []).score
          (fun z => P z.2 ∧ observe (select z.1 z.2) z.1 z.2 = c (select z.1 z.2))).outcome
          (f ∘ g) true) ∧
      ∀ j, (residual j).outcome (f ∘ g) true := by
  obtain ⟨g, hg, c, hc, hr⟩ := predictFiniteHistoryTable_preserving t P observe f h residual hresidual
  exact ⟨g, hg, c, fun select => tableOutcome_select t P observe c (f ∘ g) hc select, hr⟩

end LabelledGame
end W19GamePrediction
