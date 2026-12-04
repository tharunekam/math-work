/-
SPDX-License-Identifier: Apache-2.0

A finite, causal stream of freely selectable natural leaves and fixed
fillers. Upper-word continuations may depend on the whole chosen child.
This language by itself guarantees neither an ordinal copy nor a pattern.
-/
import Mathlib.Data.List.Basic

namespace W19FreedomProgram

/-- `(raw,false)` is a filler and `(raw,true)` is a controlled leaf. -/
abbrev Token := ℕ × Bool

def plain (xs : List ℕ) : List Token := xs.map (fun x => (x,false))

theorem plain_append (xs ys : List ℕ) : plain (xs ++ ys) = plain xs ++ plain ys := by
  simp [plain]

/-- The index is exactly the number of remaining requests. A fixed finite
prefix is known before the next lower bound is supplied. -/
inductive Program (R : Type) : ℕ → Type
  | done (tail : List ℕ) (value : R) : Program R 0
  | ask {k : ℕ} (pref : List ℕ)
      (fresh : (bound : ℕ) → {x : ℕ // bound < x}) (next : ℕ → Program R k) : Program R (k+1)

namespace Program

/-- Executing a program records every physical leaf, not just the marks. -/
inductive Runs {R : Type} : {k : ℕ} → Program R k → List Token → R → Prop
  | done (tail : List ℕ) (v : R) : Runs (.done tail v) (plain tail) v
  | ask {k : ℕ} {pref : List ℕ}
      {fresh : (bound : ℕ) → {x : ℕ // bound < x}} {next : ℕ → Program R k} (bound : ℕ)
      {ts : List Token} {v : R} (h : Runs (next bound) ts v) :
      Runs (.ask pref fresh next) (plain pref ++ [((fresh bound).1,true)] ++ ts) v

def prepend {R : Type} {k : ℕ} (xs : List ℕ) : Program R k → Program R k
  | .done tail v => .done (xs ++ tail) v
  | .ask pf fresh next => .ask (xs ++ pf) fresh next

def map {R S : Type} (f : R → S) : {k : ℕ} → Program R k → Program S k
  | _, .done tail v => .done tail (f v)
  | _, .ask pf fresh next => .ask pf fresh fun b => map f (next b)

/-- `l+k` makes the outer program's k-step recursion definitional. -/
def bind {R S : Type} {l : ℕ} : {k : ℕ} → Program R k →
    (R → Program S l) → Program S (l+k)
  | _, .done tail v, f => prepend tail (f v)
  | _, .ask pf fresh next, f => .ask pf fresh fun b => bind (next b) f

/-- Erasing a known upfront block from an execution. -/
theorem runs_prepend {R : Type} {k : ℕ} {p : Program R k} {xs : List ℕ}
    {ts : List Token} {v : R} (h : Runs (prepend xs p) ts v) :
    ∃ us, Runs p us v ∧ ts = plain xs ++ us := by
  cases p with
  | done tail w =>
    cases h
    exact ⟨plain tail, .done _ _, plain_append _ _⟩
  | ask pf fresh next =>
    cases h with
    | ask b hr =>
      refine ⟨_, .ask b hr, ?_⟩
      simp only [plain_append,List.append_assoc]

/-- The result relabeling does not change the emitted trace. -/
theorem runs_map {R S : Type} {k : ℕ} {p : Program R k} {f : R → S}
    {ts : List Token} {v : S} (h : Runs (map f p) ts v) :
    ∃ r, Runs p ts r ∧ v = f r := by
  induction p generalizing ts v with
  | done tail r =>
    cases h
    exact ⟨r,.done _ _,rfl⟩
  | ask pf fresh next ih =>
    cases h with
    | ask b hr =>
      obtain ⟨r,hr',hv⟩ := ih b hr
      exact ⟨r,.ask b hr',hv⟩

/-- Every combined execution splits at a single actual first-child
result, and the second execution is the continuation for that result. -/
theorem runs_bind {R S : Type} {k l : ℕ} {p : Program R k}
    {f : R → Program S l} {ts : List Token} {v : S} (h : Runs (bind p f) ts v) :
    ∃ r us vs, Runs p us r ∧ Runs (f r) vs v ∧ ts = us ++ vs := by
  induction p generalizing ts v with
  | done tail r =>
    obtain ⟨vs,hv,he⟩ := runs_prepend h
    exact ⟨r,plain tail,vs,.done _ _,hv,he⟩
  | ask pf fresh next ih =>
    cases h with
    | ask b hr =>
      obtain ⟨r,us,vs,hu,hv,he⟩ := ih b hr
      refine ⟨r,_,vs,.ask b hu,hv,?_⟩
      simp only [he,List.append_assoc]

/-- Every sequence of requests has a continuation; in particular a valid
script is not vacuous even if only its universal run postcondition is used. -/
theorem exists_run {R : Type} {k : ℕ} (p : Program R k) : ∃ ts v, Runs p ts v := by
  induction p with
  | done tail v => exact ⟨_,_,.done _ _⟩
  | ask pf fresh next ih =>
    obtain ⟨ts,v,h⟩ := ih 0
    exact ⟨_,_,.ask 0 h⟩

/-- Exactly k controlled leaves appear; all fixed leaves remain visible. -/
theorem count_marks {R : Type} {k : ℕ} {p : Program R k} {ts : List Token} {v : R}
    (h : Runs p ts v) : (ts.filter Prod.snd).length = k := by
  induction h with
  | done tail v => simp [plain]
  | @ask k pf fresh next b ts v h ih =>
    simp [plain,List.filter_append,ih,Nat.add_comm]

end Program
end W19FreedomProgram
