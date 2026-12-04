/- SPDX-License-Identifier: Apache-2.0
One common physical finite tree simultaneously realizes arbitrary two
markings with true preorder and unused final children at every successor.
-/
import W19OmegaDeepCuts
namespace W19OmegaDeepScene
open Set W19OmegaRows W19OmegaTrace W19OmegaSparse W19OmegaBinaryScene W19OmegaGlobalCuts
open W19OmegaDeepTree W19OmegaDeepAncestors W19OmegaDeepPreorder W19OmegaDeepCuts
noncomputable section

def actualDelta {X : Type} (f : ℕ → ℕ) (A B : Set ℕ) (n : ℕ) (cs : List (Physical X n)) :=
  W19OmegaTwoSuccessors.delta cs (fun c => leaves n (realize f n c)) A B

def actualBlocks {X : Type} (f : ℕ → ℕ) (A B C : Set ℕ) :
    (n : ℕ) → Physical X n → List (Set ℕ)
  | 0,x => [{tick f x.1 0}]
  | n+1,cs => (actualDelta f A B n cs ∪ actualDelta f A C n cs)::cs.flatMap (actualBlocks f A B C n)

theorem flatMap_congr_mem {X Y : Type} {a b : X → List Y} (xs : List X)
    (h : ∀ x∈xs,a x=b x) : xs.flatMap a=xs.flatMap b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg₂ (· ++ ·) (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem actual_delta {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n m s e d : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    {cs : List (Physical X m)} (h : Built f (n+1) s p e w) (lo : 0<d) (hi : d<3) (u : ℕ)
    (loc : @Within X (n+1) (m+1) w cs) :
    actualDelta f (support (owner f (n+1) w)) (support (partner f P (n+1) w e d u)) m cs
      = delta P m cs := congrArg (insert (cs.length-1)) (actual_positions hf P h lo hi u loc)

theorem actual_blocks {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P Q : X → Prop)
    {n m s e : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    {v : Physical X m} (h : Built f (n+1) s p e w) (u z : ℕ) (loc : @Within X (n+1) m w v) :
    actualBlocks f (support (owner f (n+1) w)) (support (partner f P (n+1) w e 1 u))
      (support (partner f Q (n+1) w e 2 z)) m v = blocks f P Q m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply congrArg₂ List.cons
    · exact congrArg₂ (· ∪ ·) (actual_delta hf P h (by decide) (by decide) u loc)
        (actual_delta hf Q h (by decide) (by decide) z loc)
    · apply flatMap_congr_mem
      exact fun c hc => ih (within_trans loc (.child hc (.refl c)))

theorem actual_last {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n m s e d : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    {cs : List (Physical X m)} (h : Built f (n+1) s p e w) (lo : 0<d) (hi : d<3) (u : ℕ)
    (loc : @Within X (n+1) (m+1) w cs) :
    cs.length-1 ∉ W19OmegaTwoSuccessors.positions cs (fun c => leaves m (realize f m c))
      (support (owner f (n+1) w)) (support (partner f P (n+1) w e d u)) := by
  rw [actual_positions hf P h lo hi u loc]
  exact (all_last_unused hf P P h loc).1

/-- The physical owner is chosen before the two logical markings. The
three vertices have successive, distinct row heights and disjoint supports.
The preorder comparison below is on the literal pairwise global-cut labels. -/
theorem shared_scene {X : Type} (f : ℕ → ℕ) (hf : StrictMono f) (n s : ℕ)
    (plan : List (Shape X n)) :
    ∃ e, ∃ w : List (Physical X n), Built f (n+1) s (some plan) e w ∧
    ∀ P Q : X → Prop,
      let a := owner f (n+1) w
      let b := partner f P (n+1) w e 1 (n+1)
      let c := partner f Q (n+1) w e 2 (n+2)
      height a=n+1 ∧ height b=n+2 ∧ height c=n+3 ∧
      wellFormed a ∧ wellFormed b ∧ wellFormed c ∧
      Disjoint (support a) (support b) ∧ Disjoint (support a) (support c) ∧
      Disjoint (support b) (support c) ∧
      Interval f s e (actualBlocks f (support a) (support b) (support c) (n+1) w) ∧
      ∀ m (cs : List (Physical X m)), @Within X (n+1) (m+1) w cs →
        cs.length-1 ∉ W19OmegaTwoSuccessors.positions cs (fun t => leaves m (realize f m t))
            (support a) (support b) ∧
        cs.length-1 ∉ W19OmegaTwoSuccessors.positions cs (fun t => leaves m (realize f m t))
            (support a) (support c) := by
  obtain ⟨e,w,h⟩ := build f (n+1) s (some plan)
  refine ⟨e,w,h,?_⟩
  intro P Q
  obtain ⟨ab,ac,bc⟩ := disjoint_vertices hf P Q h (n+1) (n+2)
  have full := actual_blocks hf P Q h (n+1) (n+2) (.refl w)
  refine ⟨rfl,rfl,rfl,built_proper h,partner_proper _ _ _ _ _ _ _,
    partner_proper _ _ _ _ _ _ _,ab,ac,bc,full.symm ▸ built_interval hf P Q h,?_⟩
  exact fun m cs inside => ⟨actual_last hf P h (by decide) (by decide) _ inside,
    actual_last hf Q h (by decide) (by decide) _ inside⟩

end
end W19OmegaDeepScene
