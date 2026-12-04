/- SPDX-License-Identifier: Apache-2.0
Finite-height ordered skeletons, arbitrary physical filler subtrees, and
state-threaded ordered child lists for Schipperus successor-node padding.
-/
import W19OmegaSuccessorScene
namespace W19OmegaDeepTree
open Set W19OmegaRows W19OmegaTrace W19OmegaGlobalCuts W19OmegaTwoSuccessors
noncomputable section

def Shape (X : Type) : ℕ → Type
  | 0 => X
  | n+1 => List (Shape X n)

def flatten {X : Type} : (n : ℕ) → Shape X n → List X
  | 0,x => [x]
  | n+1,xs => xs.flatMap (flatten n)

abbrev Physical (X : Type) := Shape (ℕ × Option X)

def realize {X : Type} (f : ℕ → ℕ) : (n : ℕ) → Physical X n → Nest ℕ n
  | 0,q => tick f q.1 0
  | n+1,cs => wordOf (cs.map (realize f n))

theorem realize_leaves {X : Type} (f : ℕ → ℕ) (n : ℕ) (w : Physical X n) :
    leaves n (realize f n w)=(flatten n w).map (fun q => tick f q.1 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change foldLeaves (leaves n) _ (tupleOf (List.map _ w))=_
    rw [fold_tupleOf]
    change (w.map (realize f n)).flatMap (leaves n)=(w.flatMap (flatten n)).map _
    induction (w : List (Physical X n)) with
    | nil => rfl
    | cons c cs rest => simp only [List.map_cons,List.flatMap_cons,List.map_append,ih,rest]

def chooseAt {X : Type} (slot : ℕ → ℕ) (xs : List X) (j : ℕ) : Option X := by
  classical
  exact if h : ∃ i : Fin xs.length,slot i=j then some (xs.get h.choose) else none

theorem chooseAt_slot {X : Type} {slot : ℕ → ℕ} (mono : StrictMono slot)
    (xs : List X) (i : Fin xs.length) : chooseAt slot xs (slot i)=some (xs.get i) := by
  classical
  have h : ∃ k : Fin xs.length, slot k=slot i := ⟨i,rfl⟩
  rw [chooseAt,dif_pos h]
  exact congrArg (some ∘ xs.get) (Fin.ext (mono.injective h.choose_spec))

theorem chooseAt_some {X : Type} {slot : ℕ → ℕ} {xs : List X} {j : ℕ} {x : X}
    (h : chooseAt slot xs j=some x) : ∃ i : Fin xs.length,slot i=j ∧ xs.get i=x := by
  classical
  unfold chooseAt at h
  split at h
  next e => exact ⟨e.choose,e.choose_spec,Option.some.inj h⟩
  next => contradiction

theorem chooseAt_cap {X : Type} {slot : ℕ → ℕ} (mono : StrictMono slot) (xs : List X) :
    chooseAt slot xs (slot xs.length)=none := by
  cases h : chooseAt slot xs (slot xs.length) with
  | none => rfl
  | some x =>
    obtain ⟨i,eq,_⟩ := chooseAt_some h
    exact ((mono i.isLt).ne eq).elim

/-- Every physical child in the list has its own complete consecutive
interval of clock time, including those whose logical source is absent. -/
inductive Run {X Y : Type} (R : ℕ → X → ℕ → Y → Prop) :
    ℕ → List X → ℕ → List Y → Prop
  | nil (s : ℕ) : Run R s [] s []
  | cons {s m e x xs y ys} : R s x m y → Run R m xs e ys → Run R s (x::xs) e (y::ys)

theorem run_exists {X Y : Type} {R : ℕ → X → ℕ → Y → Prop}
    (step : ∀ s x,∃ e y,R s x e y) (s : ℕ) (xs : List X) :
    ∃ e ys, Run R s xs e ys := by
  induction xs generalizing s with
  | nil => exact ⟨s,[],.nil s⟩
  | cons x xs ih =>
    obtain ⟨m,y,h⟩ := step s x
    obtain ⟨e,ys,rest⟩ := ih m
    exact ⟨e,y::ys,.cons h rest⟩

theorem Run.length_eq {X Y : Type} {R : ℕ → X → ℕ → Y → Prop} {s e xs ys}
    (r : Run R s xs e ys) : ys.length=xs.length := by
  induction r with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Run.get {X Y : Type} {R : ℕ → X → ℕ → Y → Prop} {s e xs ys}
    (r : Run R s xs e ys) (i : ℕ) (h : i<ys.length) :
    ∃ a b, R a (xs.get ⟨i,r.length_eq ▸ h⟩) b ys[i] := by
  induction r generalizing i with
  | nil => simp at h
  | cons step _ ih =>
    cases i with
    | zero => exact ⟨_,_,step⟩
    | succ i => exact ih i (by simpa using h)

def slot (f : ℕ → ℕ) (s i : ℕ) := tick f (s+i+1) 0

theorem slot_mono {f : ℕ → ℕ} (hf : StrictMono f) (s : ℕ) : StrictMono (slot f s) :=
  fun _ _ h => hf (by dsimp [slot,tick]; omega)

def layout {X : Type} (f : ℕ → ℕ) (s : ℕ) (xs : List X) :=
  (List.range (slot f s xs.length+1)).map (chooseAt (slot f s) xs)

theorem layout_len {X : Type} (f : ℕ → ℕ) (s : ℕ) (xs : List X) :
    (layout f s xs).length=slot f s xs.length+1 := by simp [layout]

theorem layout_get {X : Type} (f : ℕ → ℕ) (s : ℕ) (xs : List X) (j : ℕ)
    (h : j<(layout f s xs).length) : (layout f s xs)[j]=chooseAt (slot f s) xs j := by
  simp [layout]

def Built {X : Type} (f : ℕ → ℕ) :
    (n : ℕ) → ℕ → Option (Shape X n) → ℕ → Physical X n → Prop
  | 0,s,p,e,t => e=s+1 ∧ t=(s+1,p)
  | n+1,s,p,e,cs =>
    let xs := p.getD []
    Run (Built f n) (s+xs.length+1) (layout f s xs) e cs

/-- The entire physical tree, including every final child, is fixed prior
to specifying either opponent's marks. The index parameters need no bounds. -/
theorem build {X : Type} (f : ℕ → ℕ) (n s : ℕ) (p : Option (Shape X n)) :
    ∃ e w,Built f n s p e w := by
  induction n generalizing s with
  | zero => exact ⟨s+1,(s+1,p),rfl,rfl⟩
  | succ n ih => exact run_exists ih _ _

end
end W19OmegaDeepTree
