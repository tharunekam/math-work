/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19PrincipalPartition
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace Erdos591Proof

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

theorem dichotomy (g : PairGame) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (g.outcome f true ∨ g.outcome f false) := by
  obtain ⟨f,hf,hwin,hlose⟩ := g.realize
  exact ⟨f,hf,(Classical.em g.value).imp hwin hlose⟩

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

theorem finiteDichotomy [Finite C] (p : C → L → Prop) (t : LabelledGame L) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∃ c, (t.score (p c)).outcome f true) ∨
        (t.score (fun l => ∃ c, p c l)).outcome f false) := by
  by_cases h : (t.score (fun l => ∃ c, p c l)).value
  · obtain ⟨c,hc⟩ := (valueFiniteUnion p t).mp h
    obtain ⟨f,hf,win,_⟩ := (t.score (p c)).realize
    exact ⟨f,hf,Or.inl ⟨c,win hc⟩⟩
  · obtain ⟨f,hf,_,lose⟩ := (t.score (fun l => ∃ c, p c l)).realize
    exact ⟨f,hf,Or.inr (lose h)⟩

def reindex (h : ℕ → ℕ) : LabelledGame L → LabelledGame L
  | terminal l => terminal l
  | architect t => architect fun n => (t n).reindex h
  | builder t => builder fun n => (t (h n)).reindex h

theorem outcome_reindex (t : LabelledGame L) (p : L → Prop) (h f : ℕ → ℕ)
    (b : Bool) :
    ((t.reindex h).score p).outcome f b ↔ (t.score p).outcome (h ∘ f) b := by
  induction t with
  | terminal => rfl
  | architect t ih => cases b <;> simp only [reindex, score, PairGame.outcome] <;> simp_rw [ih]
  | builder t ih =>
    change (∀ᶠ n in atTop, (((t (h (f n))).reindex h).score p).outcome f b) ↔ _
    simp_rw [ih]
    rfl

theorem finiteDichotomyWithin [Finite C] (p : C → L → Prop) (t : LabelledGame L)
    (H : Set ℕ) (hH : H.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
      ((∃ c, (t.score (p c)).outcome f true) ∨
        (t.score (fun l => ∃ c, p c l)).outcome f false) := by
  let h := Nat.nth (· ∈ H)
  have hh : StrictMono h := Nat.nth_strictMono hH
  obtain ⟨f,hf,hom⟩ := finiteDichotomy p (t.reindex h)
  refine ⟨h ∘ f,hh.comp hf,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact Nat.nth_mem_of_infinite hH (f k)
  · rcases hom with ⟨c,hc⟩ | hn
    · exact Or.inl ⟨c,(outcome_reindex t (p c) h f true).mp hc⟩
    · exact Or.inr ((outcome_reindex t _ h f false).mp hn)

end LabelledGame
end Erdos591Proof

/- Vertex partitions of ordinal powers and independent sets in countable products. -/

namespace Erdos591Proof

open Ordinal Set
open scoped Classical

theorem lexProductType {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] : typeLT (X ×ₗ Y) = (typeLT Y) * (typeLT X) := by
  let e : ((· < ·) : (X ×ₗ Y) → _ → Prop) ≃r Prod.Lex ((· < ·) : X → _ → Prop)
      ((· < ·) : Y → _ → Prop) := ⟨ofLex, Iff.rfl⟩
  rw [e.ordinalType_congr, type_prod_lex]

theorem fit {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (h : typeLT X ≤ typeLT Y) :
    ∃ f : X → Y, StrictMono f := by
  obtain ⟨f⟩ := type_le_iff'.mp h
  exact ⟨f, fun _ _ => f.map_rel_iff.mpr⟩

theorem monoBound {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] {f : X → Y} (hf : StrictMono f) :
    typeLT X ≤ typeLT Y :=
  type_le_iff'.mpr ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

-- Indivisibility for a partition of the vertices of any ordinal power of omega.
theorem vertexPartition (a : Ordinal.{0}) {X : Type}
    [LinearOrder X] [WellFoundedLT X] (color : X → Bool)
    (h : ω ^ a ≤ typeLT X) : ∃ b, ω ^ a ≤ typeLT {x : X // color x = b} := by
  induction a using limitRecOn generalizing X with
  | zero =>
    have hx : Nonempty X := by
      apply (type_ne_zero_iff_nonempty (r := LT.lt)).mp
      intro he
      simp [he] at h
    obtain ⟨x⟩ := hx
    refine ⟨color x, ?_⟩
    rw [opow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
    exact ⟨⟨x, rfl⟩⟩
  | add_one a ih =>
    let B := ((ω : Ordinal.{0}) ^ a).ToType
    have hB : typeLT B = ω ^ a := type_toType _
    have hprod : typeLT (ℕ ×ₗ B) = ω ^ (a + 1) := by
      rw [lexProductType, hB, type_nat_lt, opow_add_one]
    obtain ⟨e, he⟩ := fit (hprod.le.trans h)
    let col (n : ℕ) (x : B) := color (e (toLex (n,x)))
    have row (n : ℕ) : ∃ b, ∃ f : B → {x : B // col n x = b}, StrictMono f := by
      obtain ⟨b, hb⟩ := ih (col n) hB.ge
      exact ⟨b, fit (hB.le.trans hb)⟩
    choose b rowEmbed hr using row
    obtain ⟨c, hcinf⟩ := Finite.exists_infinite_fiber b
    have hc : ({n | b n = c} : Set ℕ).Infinite := Set.infinite_coe_iff.mp hcinf
    let idx := Nat.nth (fun n => b n = c)
    have hi : StrictMono idx := Nat.nth_strictMono hc
    have hc' (n : ℕ) : b (idx n) = c := Nat.nth_mem_of_infinite hc n
    let f (p : ℕ ×ₗ B) : {x : X // color x = c} :=
      ⟨e (toLex (idx (ofLex p).1, (rowEmbed (idx (ofLex p).1) (ofLex p).2).val)),
        ((rowEmbed _ _).property).trans (hc' _)⟩
    refine ⟨c, hprod.ge.trans (monoBound (f := f) ?_)⟩
    intro x y hxy
    apply he
    rw [Prod.Lex.lt_iff] at hxy ⊢
    rcases hxy with hlt | ⟨heq, hlt⟩
    · exact Or.inl (hi hlt)
    · apply Or.inr
      refine ⟨congrArg idx heq, ?_⟩
      rw [heq]
      exact hr _ hlt
  | limit a ha ih =>
    let size (b : Bool) := typeLT {x : X // color x = b}
    by_contra! bad
    have hb : ∀ b, size b < ω ^ a := bad
    have hm := max_lt (hb false) (hb true)
    have norm := (isNormal_opow (a := (ω : Ordinal.{0})) one_lt_omega0).le_iff_forall_le (b := max (size false) (size true)) ha
    have small : ∃ d < a, max (size false) (size true) < ω ^ d := by
      by_contra! hn
      exact (not_le_of_gt hm) (norm.mpr hn)
    obtain ⟨d, hd, hs⟩ := small
    have hda : (ω : Ordinal.{0}) ^ d ≤ ω ^ a :=
      ((opow_lt_opow_iff_right one_lt_omega0).mpr hd).le
    obtain ⟨c, hc⟩ := ih d hd color (hda.trans h)
    have hc' : size c ≤ max (size false) (size true) := by cases c <;> simp
    exact (not_le_of_gt hs) (hc.trans hc')

theorem avoidOne {a : Ordinal.{0}} {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (e : X → Y) (he : StrictMono e)
    (hX : typeLT X = ω ^ a) (s : Set Y) (hs : typeLT s < ω ^ a) :
    ∃ f : X → X, StrictMono f ∧ ∀ x, e (f x) ∉ s := by
  classical
  let col (x : X) : Bool := decide (e x ∈ s)
  obtain ⟨b, hb⟩ := vertexPartition a col hX.ge
  obtain ⟨f, hf⟩ := fit (hX.le.trans hb)
  cases b with
  | false =>
    refine ⟨fun x => (f x).val, fun _ _ h => hf h, fun x => ?_⟩
    simpa [col] using (f x).property
  | true =>
    let g (x : X) : s := ⟨e (f x).val, by simpa [col] using (f x).property⟩
    have hg : StrictMono g := fun _ _ h => he (hf h)
    exact ((not_le_of_gt hs) (hX.ge.trans (monoBound hg))).elim

theorem avoidFinite {a : Ordinal.{0}} {X Y I : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (e : X → Y) (he : StrictMono e)
    (hX : typeLT X = ω ^ a) (s : I → Set Y) (hs : ∀ i, typeLT (s i) < ω ^ a)
    (t : Finset I) : ∃ f : X → X, StrictMono f ∧ ∀ x i, i ∈ t → e (f x) ∉ s i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i t hi ih =>
    obtain ⟨f, hf, hft⟩ := ih
    obtain ⟨g, hg, hgi⟩ := avoidOne (e ∘ f) (he.comp hf) hX (s i) (hs i)
    refine ⟨f ∘ g, hf.comp hg, fun x j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hgi x
    · exact hft _ _ h

-- Pick one vertex from each row. Enumerating the rows by natural numbers
-- ensures that each decision has only finitely many earlier vertices to avoid.
theorem independentRows {a : Ordinal.{0}} {X I Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder I] [Countable I] [Nonempty I] [LinearOrder Y] [WellFoundedLT Y]
    (row : I ×ₗ X → Y) (hrow : StrictMono row) (hX : typeLT X = ω ^ a)
    (G : SimpleGraph Y) (small : ∀ y, typeLT (G.neighborSet y) < ω ^ a) :
    ∃ f : I → Y, StrictMono f ∧ ∀ i j, ¬ G.Adj (f i) (f j) := by
  classical
  let := Encodable.ofCountable I
  let atRow (n : ℕ) := (Encodable.decode (α := I) n).getD (Classical.choice ‹Nonempty I›)
  have hx : Nonempty X := (type_ne_zero_iff_nonempty (r := LT.lt)).mp (by rw [hX]; exact opow_ne_zero _ omega0_ne_zero)
  let point (n : ℕ) (x : X) := row (toLex (atRow n,x))
  have step (n : ℕ) (past : ∀ k : ℕ, k < n → X) :
      ∃ x : X, ∀ k (hk : k < n), ¬ G.Adj (point k (past k hk)) (point n x) := by
    let N (k : Fin n) := G.neighborSet (point k.val (past k.val k.isLt))
    have hmono : StrictMono (point n) := fun _ _ h =>
      hrow (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩))
    obtain ⟨f, _, hf⟩ := avoidFinite (point n) hmono hX N (fun _ => small _) Finset.univ
    exact ⟨f (Classical.choice hx), fun k hk => hf _ ⟨k,hk⟩ (Finset.mem_univ _)⟩
  choose choosePoint good using step
  let pts : ℕ → X := Nat.lt_wfRel.wf.fix choosePoint
  have good' (k n : ℕ) (hk : k < n) : ¬ G.Adj (point k (pts k)) (point n (pts n)) := by
    have eqn : pts n = choosePoint n (fun j _ => pts j) := WellFounded.fix_eq _ _ n
    rw [eqn]
    exact good n (fun j _ => pts j) k hk
  let f (i : I) := row (toLex (i, pts (Encodable.encode i)))
  have hf (i : I) : f i = point (Encodable.encode i) (pts (Encodable.encode i)) := by
    simp [f, point, atRow]
  refine ⟨f, fun _ _ h => hrow (Prod.Lex.lt_iff.mpr (Or.inl h)), ?_⟩
  intro i j hij
  rw [hf i, hf j] at hij
  rcases lt_trichotomy (Encodable.encode i) (Encodable.encode j) with h | h | h
  · exact good' _ _ h hij
  · rw [h] at hij
    exact G.loopless.irrefl _ hij
  · exact good' _ _ h hij.symm

end Erdos591Proof

/- The length-then-lexicographic model of the ordinal for Erdős 591. -/

namespace Erdos591Proof
open Ordinal

abbrev Tuple (X : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => X ×ₗ Tuple X n

instance tupleOrder (X : Type) [LinearOrder X] : ∀ n, LinearOrder (Tuple X n)
  | 0 => inferInstanceAs (LinearOrder PUnit)
  | n + 1 =>
    letI := tupleOrder X n
    inferInstanceAs (LinearOrder (X ×ₗ Tuple X n))

theorem tupleWF' (X : Type) [LinearOrder X] [WellFoundedLT X] : ∀ n, WellFoundedLT (Tuple X n)
  | 0 => inferInstanceAs (WellFoundedLT PUnit)
  | n + 1 =>
    letI := tupleWF' X n
    inferInstanceAs (WellFoundedLT (X ×ₗ Tuple X n))

instance tupleWF (X : Type) [LinearOrder X] [WellFoundedLT X] (n : ℕ) : WellFoundedLT (Tuple X n) :=
  tupleWF' X n

theorem tupleType (X : Type) [LinearOrder X] [WellFoundedLT X] (n : ℕ) :
    typeLT (Tuple X n) = (typeLT X) ^ n := by
  induction n with
  | zero => exact (type_eq_one_of_unique (α := PUnit.{1}) (· < ·)).trans (pow_zero _).symm
  | succ n ih =>
    let e : ((· < ·) : (X ×ₗ Tuple X n) → _ → Prop) ≃r
        Prod.Lex ((· < ·) : X → _ → Prop) ((· < ·) : Tuple X n → _ → Prop) := ⟨ofLex, Iff.rfl⟩
    change typeLT (X ×ₗ Tuple X n) = _
    rw [e.ordinalType_congr, type_prod_lex]
    change (typeLT (Tuple X n)) * (typeLT X) = _
    rw [ih, pow_succ]

structure Word (X : Type) where
  len : ℕ
  letters : Tuple X len

namespace Word
variable {X : Type} [LinearOrder X] [WellFoundedLT X]

-- The extra leading digit 1 separates words of different lengths.
noncomputable def rank (w : Word X) : Ordinal.{0} :=
  (typeLT X) ^ w.len + typein (α := Tuple X w.len) LT.lt w.letters

theorem belowNext (hb : 2 ≤ typeLT X) (w : Word X) :
    w.rank < (typeLT X) ^ (w.len+1) := by
  have h := typein_lt_type (α := Tuple X w.len) LT.lt w.letters
  change _ < typeLT (Tuple X w.len) at h
  rw [tupleType] at h
  calc w.rank < (typeLT X) ^ w.len + (typeLT X) ^ w.len := add_lt_add_right h _
    _ = (typeLT X) ^ w.len * 2 := by rw [show (2 : Ordinal) = 1 + 1 by norm_num, mul_add_one, mul_one]
    _ ≤ (typeLT X) ^ (w.len+1) := by rw [pow_succ]; exact mul_le_mul_right hb _

theorem lenRank (hb : 2 ≤ typeLT X) {u v : Word X} (h : u.len < v.len) :
    u.rank < v.rank := by
  refine (belowNext hb u).trans_le ((?_: (typeLT X) ^ (u.len+1) ≤ (typeLT X) ^ v.len).trans le_self_add)
  rw [← opow_natCast, ← opow_natCast]
  exact opow_le_opow_right (zero_lt_two.trans_le hb) (Nat.cast_le.mpr h)

theorem rankInj (hb : 2 ≤ typeLT X) : Function.Injective (rank (X := X)) := by
  rintro ⟨n,x⟩ ⟨m,y⟩ h
  obtain hlt | rfl | hgt := lt_trichotomy n m
  · exact ((lenRank hb (u := ⟨n,x⟩) (v := ⟨m,y⟩) hlt).ne h).elim
  · unfold rank at h
    have hi : x = y := (typein_inj (α := Tuple X n) LT.lt).mp (add_left_cancel h)
    cases hi
    rfl
  · exact ((lenRank hb (u := ⟨m,y⟩) (v := ⟨n,x⟩) hgt).ne h.symm).elim

noncomputable instance wordOrder [Fact (2 ≤ typeLT X)] : LinearOrder (Word X) :=
  LinearOrder.lift' rank (rankInj Fact.out)

instance wordWF [Fact (2 ≤ typeLT X)] : WellFoundedLT (Word X) :=
  ⟨InvImage.wf rank wellFounded_lt⟩

theorem lt_iff [Fact (2 ≤ typeLT X)] (u v : Word X) :
    u < v ↔ u.len < v.len ∨ ∃ h : u.len = v.len, h ▸ u.letters < v.letters := by
  rcases u with ⟨n,x⟩
  rcases v with ⟨m,y⟩
  obtain h | rfl | h := lt_trichotomy n m
  · exact iff_of_true (lenRank Fact.out h) (Or.inl h)
  · change (typeLT X) ^ n + typein (α := Tuple X n) LT.lt x < (typeLT X) ^ n + typein (α := Tuple X n) LT.lt y ↔ _
    rw [add_lt_add_iff_left, typein_lt_typein]
    constructor
    · exact fun h => Or.inr ⟨rfl,h⟩
    · rintro (h | ⟨_,h⟩)
      · exact (lt_irrefl n h).elim
      · exact h
  · exact iff_of_false (not_lt_of_ge (lenRank Fact.out (u := ⟨m,y⟩) (v := ⟨n,x⟩) h).le)
      (by rintro (hl | ⟨he, _⟩); exact h.not_gt hl; exact h.ne he.symm)

theorem orderType [Fact (2 ≤ typeLT X)] : typeLT (Word X) = (typeLT X) ^ (ω : Ordinal) := by
  have hb : 1 < typeLT X := one_lt_two.trans_le Fact.out
  apply le_antisymm
  · let f (w : Word X) : ((typeLT X) ^ (ω : Ordinal)).ToType :=
      ToType.mk ⟨w.rank, (belowNext Fact.out w).trans (by
        rw [← opow_natCast]
        exact (opow_lt_opow_iff_right hb).mpr (natCast_lt_omega0 _))⟩
    have hf : StrictMono f := fun _ _ h => ToType.mk.strictMono h
    have hle := (RelEmbedding.ofMonotone f hf).ordinal_type_le
    simpa only [type_toType] using hle
  -- Every level embeds back, and their order types converge to the upper bound.
  · rw [(isNormal_opow hb).le_iff_forall_le isSuccLimit_omega0]
    intro d hd
    obtain ⟨n,rfl⟩ := lt_omega0.mp hd
    let f (x : Tuple X n) : Word X := ⟨n,x⟩
    have hf : StrictMono f := fun _ _ h => (lt_iff _ _).mpr (Or.inr ⟨rfl,h⟩)
    rw [opow_natCast, ← tupleType]
    exact (RelEmbedding.ofMonotone f hf).ordinal_type_le

end Word

instance : Fact (2 ≤ typeLT ℕ) := ⟨by rw [type_nat_lt]; exact (natCast_lt_omega0 2).le⟩

instance : Fact (2 ≤ typeLT (Word ℕ)) := ⟨by
  rw [Word.orderType, type_nat_lt]
  exact (natCast_lt_omega0 2).le.trans (by
    calc ω = (ω : Ordinal.{0}) ^ (1 : Ordinal) := (opow_one _).symm
         _ ≤ ω ^ (ω : Ordinal) := opow_le_opow_right omega0_pos one_lt_omega0.le)⟩

theorem heightTwoOrderType : typeLT (Word (Word ℕ)) = (ω : Ordinal.{0}) ^ ω ^ 2 := by
  rw [Word.orderType, Word.orderType, type_nat_lt, ← opow_mul, sq]

end Erdos591Proof
namespace Erdos591Proof
open Ordinal

-- For a countable power B of omega, any triangle-free graph on B times B
-- contains an independent copy of B. The two alternatives use a single
-- neighborhood or a transversal of the rows, respectively.
theorem squareIndependent {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [Countable X] [Nonempty X] [LinearOrder Y] [WellFoundedLT Y] {a : Ordinal.{0}}
    (hX : typeLT X = ω ^ a) (space : (typeLT X) * (typeLT X) ≤ typeLT Y)
    (G : SimpleGraph Y) (hG : G.CliqueFree 3) :
    ∃ f : X → Y, StrictMono f ∧ ∀ x y, ¬ G.Adj (f x) (f y) := by
  classical
  by_cases small : ∀ y, typeLT (G.neighborSet y) < ω ^ a
  · obtain ⟨e, he⟩ := fit ((lexProductType (X := X) (Y := X)).le.trans space)
    exact independentRows e he hX G small
  · push Not at small
    obtain ⟨v, hv⟩ := small
    obtain ⟨f, hf⟩ := fit (hX.le.trans hv)
    refine ⟨fun x => (f x).val, fun _ _ h => hf h, fun x y hxy => ?_⟩
    exact G.isIndepSet_neighborSet_of_triangleFree hG v (f x).property (f y).property
      (G.ne_of_adj hxy) hxy

theorem tupleCountable (X : Type) [Countable X] : ∀ n, Countable (Tuple X n)
  | 0 => inferInstanceAs (Countable PUnit)
  | n + 1 =>
    let := tupleCountable X n
    inferInstanceAs (Countable (X × Tuple X n))

theorem tupleNonempty (X : Type) [Nonempty X] : ∀ n, Nonempty (Tuple X n)
  | 0 => ⟨PUnit.unit⟩
  | n + 1 => ⟨toLex (Classical.choice ‹Nonempty X›, Classical.choice (tupleNonempty X n))⟩

instance {X : Type} [Countable X] : Countable (Word X) := by
  let := tupleCountable X
  exact Function.Injective.countable (f := fun w : Word X => (⟨w.len,w.letters⟩ : Σ n, Tuple X n))
    (by rintro ⟨n,x⟩ ⟨m,y⟩ h; cases h; rfl)

instance {X : Type} : Nonempty (Word X) := ⟨⟨0,PUnit.unit⟩⟩

-- All pairs from the same outer length can simultaneously be made independent.
theorem homogeneousLevels (G : SimpleGraph (Word (Word ℕ))) (hG : G.CliqueFree 3) :
    ∃ f : Word (Word ℕ) → Word (Word ℕ), StrictMono f ∧
      ∀ u v, u.len = v.len → ¬ G.Adj (f u) (f v) := by
  classical
  let X := Word ℕ
  have hX : typeLT X = (ω : Ordinal.{0}) ^ (ω : Ordinal) := by
    rw [Word.orderType, type_nat_lt]
  have layer (n : ℕ) :
      ∃ f : Tuple X n → Tuple X (n+n), StrictMono f ∧ ∀ u v,
        ¬ G.Adj ⟨n+n, f u⟩ ⟨n+n, f v⟩ := by
    let := tupleCountable X n
    let := tupleNonempty X n
    let e (u : Tuple X (n+n)) : Word X := ⟨n+n,u⟩
    have free : (G.comap e).CliqueFree 3 := by
      intro t ht
      obtain ⟨i,j,k,hij,hik,hjk,_⟩ := SimpleGraph.is3Clique_iff.mp ht
      exact hG {e i,e j,e k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)
    apply squareIndependent (a := (ω : Ordinal.{0}) * (n : Ordinal)) _ _ (G.comap e) free
    · rw [tupleType, hX, opow_mul, opow_natCast]
    · rw [tupleType, tupleType, pow_add]
  choose block hblock ind using layer
  let f (w : Word X) : Word X := ⟨w.len+w.len, block w.len w.letters⟩
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨n,u⟩ ⟨m,v⟩ h
    rcases (Word.lt_iff _ _).mp h with h | ⟨he,h⟩
    · exact (Word.lt_iff _ _).mpr (Or.inl (Nat.add_lt_add h h))
    · change n = m at he
      subst m
      exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,hblock n h⟩)
  · rintro ⟨n,u⟩ ⟨m,v⟩ h
    change n = m at h
    subst m
    exact ind _ _ _

end Erdos591Proof

namespace Erdos591Proof
open Ordinal

-- A common proper bound on all the neighborhoods gives an independent
-- copy of the whole ordinal, even without the triangle-free assumption.
end Erdos591Proof
