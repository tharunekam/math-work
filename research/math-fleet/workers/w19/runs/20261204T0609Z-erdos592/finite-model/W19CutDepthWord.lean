/- SPDX-License-Identifier: Apache-2.0
Each cut depth in a genuine root read is recovered from the ordered gaps of
its locally recorded skeleton, including the variable number of cuts.
-/
import W19ObservedFrontier
import W19ObservedQuota
namespace W19CutDepthWord
open W19MarkedCuts W19ControlShape W19ShapeCodec W19CursorTransfer W19ObservedFrontier

def depthsFrom : ℕ → List Event → List ℕ
  | _,[] => []
  | n,.cut :: es => n :: depthsFrom 0 es
  | n,.architect _ :: es => depthsFrom (n+1) es
  | n,.builder _ :: es => depthsFrom n es

theorem nextRead (es : List Event) : (depthsFrom 0 es).head? = firstDepth es := by
  suffices h : ∀ n, (depthsFrom n es).head? = (firstDepth es).map (fun j => n+j) by simpa using h 0
  induction es with
  | nil => simp [depthsFrom,firstDepth]
  | cons e es ih =>
    cases e with
    | cut => simp [depthsFrom,firstDepth]
    | builder => exact ih
    | architect =>
      intro n
      rw [depthsFrom,ih,firstDepth]
      cases firstDepth es <;> simp
      omega

private theorem removeBuilder (xs suffix : List Event) (a : ℕ) :
    depthsFrom a (xs.filter keepControl ++ suffix)=depthsFrom a (xs++suffix) := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | cut => exact congrArg (List.cons a) (ih 0)
    | architect n => exact ih (a+1)
    | builder n => exact ih a

private theorem forest {d : ℕ}
    (step : ∀ x : Shape d, NonemptyNodes d x → ∀ a tail,
      depthsFrom a (code d x ++ tail) =
        (a+d) :: ((gaps d x).map Nat.pred ++ depthsFrom 0 tail))
    (xs : List (Shape d)) (ne : xs ≠ []) (good : ∀ x ∈ xs, NonemptyNodes d x)
    (a : ℕ) (tail : List Event) :
    depthsFrom a (xs.flatMap (code d) ++ tail) =
      (a+d) :: ((joinHeights (d+1) (xs.map (gaps d))).map Nat.pred ++ depthsFrom 0 tail) := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simpa [joinHeights] using step x (good x List.mem_cons_self) a tail
    | cons y ys =>
      rw [List.flatMap_cons,List.append_assoc,step x (good x List.mem_cons_self),
        ih (by simp) (fun z hz => good z (List.mem_cons_of_mem _ hz)) 0]
      simp [joinHeights,List.append_assoc]

theorem subtreeWord (d : ℕ) (x : Shape d) (good : NonemptyNodes d x) (a : ℕ)
    (tail : List Event) : depthsFrom a (code d x ++ tail) =
      (a+d) :: ((gaps d x).map Nat.pred ++ depthsFrom 0 tail) := by
  induction d generalizing a tail with
  | zero => rfl
  | succ d ih =>
    change depthsFrom (a+1) (x.flatMap (code d) ++ tail) = _
    rw [forest ih x good.1 good.2]
    simp [gaps,Nat.add_right_comm]
    omega

def rootWord (d : ℕ) (ns : List ℕ) : Option (List ℕ) := do
  let (sh,remaining) ← parseRoot d ns
  if remaining.isEmpty then
    return if sh.isEmpty then [] else (d+1) :: (gaps (d+1) sh).map Nat.pred
  else none

/-- The entire word, including the first root opening and the terminal case
of no cuts, is determined by the original endpoint's own Architect digits. -/
theorem readWord (d : ℕ) {es : List Event} {x : Value (d+1)}
    (h : Reads (root d) es x) (sorted : (0::es.filterMap Event.number).Pairwise (·<·)) :
    rootWord d (es.filterMap countEvent) = some (depthsFrom 0 es) := by
  obtain ⟨sh,good,parse,ctrl⟩ := decodeActualRoot d h sorted
  have rem := removeBuilder es [] 0
  simp only [List.append_nil,ctrl] at rem
  rw [← rem]
  simp only [rootWord,parse]
  cases sh with
  | nil => rfl
  | cons x xs =>
    change some ((d+1) :: (gaps (d+1) (x::xs)).map Nat.pred) =
      some (depthsFrom 1 ((x::xs).flatMap (code d)))
    have eq := forest (subtreeWord d) (x::xs) (by simp) good 1 []
    simpa [gaps,depthsFrom,Nat.add_comm] using congrArg some eq.symm

/-- At any reached cut, interpreting its suffix gives the exact next
element of the root's cut-depth word, even if the remaining trace is empty. -/
theorem afterCut (past suffix : List Event) :
    ∃ pre, depthsFrom 0 (past ++ .cut :: suffix) = pre ++ depthsFrom 0 suffix ∧
      pre.length = past.count .cut + 1 ∧ (depthsFrom 0 suffix).head? = firstDepth suffix := by
  suffices aux : ∀ a, ∃ pre, depthsFrom a (past ++ .cut :: suffix) = pre ++ depthsFrom 0 suffix ∧
      pre.length = past.count .cut + 1 by
    obtain ⟨pre,h,k⟩ := aux 0
    exact ⟨pre,h,k,nextRead _⟩
  induction past with
  | nil => exact fun a => ⟨[a],rfl,rfl⟩
  | cons e past ih =>
    intro a
    cases e with
    | cut =>
      obtain ⟨pre,h,k⟩ := ih 0
      exact ⟨a::pre,congrArg (List.cons a) h,by simp [k]⟩
    | builder n => obtain ⟨pre,h,k⟩ := ih a; exact ⟨pre,h,by simpa using k⟩
    | architect n => obtain ⟨pre,h,k⟩ := ih (a+1); exact ⟨pre,h,by simpa using k⟩
/-- The absolute cut index of the next observation is the number of earlier
cuts in this same projection. The number of events or Builder moves is irrelevant. -/
theorem atReachedCut (d : ℕ) (past suffix : List Event) {x : Value (d+1)}
    (read : Reads (root d) (past ++ .cut :: suffix) x)
    (sorted : (0::(past ++ .cut :: suffix).filterMap Event.number).Pairwise (·<·)) :
    ((rootWord d ((past ++ .cut :: suffix).filterMap countEvent)).bind
      (fun w => w[past.count .cut + 1]?)) = firstDepth suffix := by
  obtain ⟨pre,h,n,obs⟩ := afterCut past suffix
  rw [readWord d read sorted,h,← n]
  simp only [Option.bind_some]
  rw [List.getElem?_append_right (le_refl _),Nat.sub_self,← List.head?_eq_getElem?,obs]

/-- All cut depths are at most the full root height; after its first
opening a new cut has strictly smaller depth. -/
theorem wordBounds (d : ℕ) (ns : List ℕ) {w} (h : rootWord d ns = some w) :
    ∀ n ∈ w,n ≤ d+1 := by
  unfold rootWord at h
  cases p : parseRoot d ns with
  | none => simp [p] at h
  | some r =>
    obtain ⟨sh,rem⟩ := r
    rw [p] at h
    change (if rem.isEmpty then some (if sh.isEmpty then [] else (d+1) :: (gaps (d+1) sh).map Nat.pred) else none)=some w at h
    split at h
    · split at h
      · cases h; simp
      · cases h
        intro n hn
        rcases List.mem_cons.mp hn with rfl|hn
        · exact le_rfl
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
          exact (Nat.pred_le v).trans (W19ObservedQuota.gapBounds _ _ _ hv).2
    · contradiction
end W19CutDepthWord
