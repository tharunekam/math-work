/- SPDX-License-Identifier: Apache-2.0
Each common-cut operation on a balanced stack advances both original
owner scripts through actual Builder or Architect children and one cut.
Each residual consequently has strictly smaller countable ordinal rank.
-/
import W19ObservedFrontier
import Mathlib.SetTheory.Ordinal.Family
namespace W19BalancedDescent
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19NestedFirstCut W19LateCursorStack W19BalancedFrontier W19ObservedFrontier

noncomputable def rank {A : Type} : Script A → Ordinal.{0}
  | .done _ => 0
  | .cut p => Order.succ (rank p)
  | .builder t | .architect t => ⨆ n, Order.succ (rank (t n))

inductive Prefix {A : Type} (source : Script A) : Script A → Prop
  | refl : Prefix source source
  | builder {t} : Prefix source (.builder t) → (i : ℕ) → Prefix source (t i)
  | architect {t} : Prefix source (.architect t) → (i : ℕ) → Prefix source (t i)

theorem rank_le {A : Type} {p q : Script A} (h : Prefix p q) : rank q ≤ rank p := by
  induction h with
  | refl => exact le_rfl
  | @builder t _ i ih | @architect t _ i ih =>
    exact le_trans (Order.le_succ _) ((Ordinal.le_iSup (fun n => Order.succ (rank (t n))) i).trans ih)

theorem cut_lt {A : Type} {p q : Script A} (h : Prefix p (.cut q)) : rank q < rank p :=
  (Order.lt_succ _).trans_le (rank_le h)

structure Port (H : ℕ) where
  stack : Stack H 0
  value : ℕ
  balanced : Balanced (pending stack)

def Port.view {H} (p : Port H) (b : Bool) : Script (Value H) := render p.stack b p.value
def Port.depth {H} (p : Port H) (b : Bool) : Option ℕ := sideDepth 0 b (pending p.stack)

def Handoff {H} (x y : Port H) : Prop := ∀ b, Prefix (x.view b) (.cut (y.view b))

def Tracked {A : Type} (s : Script A) (L : Script A → ℕ → Prop) (p : Script A) (a : ℕ) :=
  L p a ∧ Prefix s p

private theorem builderTrack {A} (f : ℕ → ℕ) (s : Script A) (L : Script A → ℕ → Prop)
    (bl : BuilderStep f L) : BuilderStep f (Tracked s L) := by
  intro t a h
  exact (bl t a h.1).mono fun i hi => ⟨hi,h.2.builder (f i)⟩

private theorem architectTrack {A} (s : Script A) (L : Script A → ℕ → Prop)
    (al : ArchitectStep L) : ArchitectStep (Tracked s L) := by
  intro t a h
  obtain ⟨n,hn⟩ := al t a h.1
  exact ⟨n,hn,h.2.architect n⟩

theorem advance {H} (x : Port H) (f : ℕ → ℕ) (hf : StrictMono f)
    (j : ℕ) (hx : x.depth false=some j) (hy : x.depth true=some j)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor : ℕ)
    (hl : L (x.view false) a) (hr : R (x.view true) b) :
    ∃ (y : Port H), floor<y.value ∧ Handoff x y ∧
      L (.cut (y.view false)) y.value ∧ R (.cut (y.view true)) y.value := by
  obtain ⟨k,t,g,lt,p,q⟩ := nextAtSameDepth f hf x.stack x.value j x.balanced hx hy
    _ _ (builderTrack f (x.view false) L bl) (builderTrack f (x.view true) R br)
    (architectTrack _ L al) (architectTrack _ R ar) a b floor ⟨hl,.refl⟩ ⟨hr,.refl⟩
  exact ⟨⟨k,t,g⟩,lt,(fun i => by cases i; exact p.2; exact q.2),p.1,q.1⟩

private theorem allEmpty (d : ℕ) (fs : List (List HeaderReader))
    (hl : sideDepth d false fs=none) (hr : sideDepth d true fs=none) : ∀ w∈fs,w=[] := by
  induction fs generalizing d with
  | nil => simp
  | cons w fs ih =>
    have no (b : Bool) (h : sideDepth d b (w::fs)=none) : w.any (fun r => r.reads b)=false := by
      cases e : w.any (fun r => r.reads b) with
      | false => rfl
      | true => simp [sideDepth,e] at h
    have l := no false hl
    have r := no true hr
    have emp : w=[] := by
      cases w with
      | nil => rfl
      | cons t ts => cases t <;> simp_all [HeaderReader.reads]
    subst w
    intro u hu
    rcases List.mem_cons.mp hu with h|h
    · exact h
    · exact ih (d+1) hl hr u h

theorem finished {H} (p : Port H) (l : p.depth false=none) (r : p.depth true=none) :
    p.view false=p.view true ∧ Plain (p.view false) :=
  W19StackSeam.exhausted _ (allEmpty _ _ l r) _

end W19BalancedDescent
