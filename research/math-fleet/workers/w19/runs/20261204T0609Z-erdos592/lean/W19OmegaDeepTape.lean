/- SPDX-License-Identifier: Apache-2.0
All physical leaves have distinct increasing times. A positive-height
padded word ends with a real spare terminal carrying no logical identity.
-/
import W19OmegaDeepPreorder
namespace W19OmegaDeepTape
open W19OmegaDeepTree W19OmegaDeepAncestors W19OmegaDeepPreorder
noncomputable section

structure Tape {X : Type} (s e : ℕ) (xs : List (ℕ × Option X)) : Prop where
  le : s≤e
  ord : xs.Pairwise (fun a b => a.1<b.1)
  bound : ∀ a∈xs,s<a.1 ∧ a.1≤e

theorem tape_append {X : Type} {s t e : ℕ} {xs ys : List (ℕ × Option X)}
    (p : Tape s t xs) (q : Tape t e ys) : Tape s e (xs++ys) := by
  refine ⟨p.le.trans q.le,List.pairwise_append.mpr ⟨p.ord,q.ord,?_⟩,?_⟩
  · exact fun a ha b hb => (p.bound a ha).2.trans_lt (q.bound b hb).1
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact ⟨(p.bound a h).1,(p.bound a h).2.trans q.le⟩
    · exact ⟨p.le.trans_lt (q.bound a h).1,(q.bound a h).2⟩

theorem run_tape {X Y Z : Type} {R : ℕ → X → ℕ → Y → Prop} (out : Y → List (ℕ × Option Z))
    (step : ∀ {s e x y}, R s x e y → Tape s e (out y)) {s e xs ys} (r : Run R s xs e ys) :
    Tape s e (ys.flatMap out) := by
  induction r with
  | nil => exact ⟨le_rfl,List.Pairwise.nil,fun _ h => (List.not_mem_nil h).elim⟩
  | cons h _ ih => exact tape_append (step h) ih

theorem built_tape {X : Type} {f : ℕ → ℕ} {n s e : ℕ} {p : Option (Shape X n)}
    {w : Physical X n} (h : Built f n s p e w) : Tape s e (flatten n w) := by
  induction n generalizing s e with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨Nat.le_succ _,List.pairwise_singleton _ _,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨Nat.lt_succ_self _,le_rfl⟩
  | succ n ih =>
    let start := s+(p.getD []).length+1
    have r : Run (Built f n) start (layout f s (p.getD [])) e w := h
    have t := run_tape (R:=Built f n) (flatten n) (fun z => ih z) r
    have le : s≤start := by dsimp [start]; omega
    exact ⟨le.trans t.le,t.ord,fun a ha => ⟨le.trans_lt (t.bound a ha).1,(t.bound a ha).2⟩⟩

theorem unique_time {X : Type} {xs : List (ℕ × Option X)}
    (h : xs.Pairwise (fun a b => a.1<b.1)) {a b : ℕ × Option X}
    (ha : a∈xs) (hb : b∈xs) (eq : a.1=b.1) : a=b := by
  induction h with
  | nil => exact (List.not_mem_nil ha).elim
  | cons first _ ih =>
    rcases List.mem_cons.mp ha with aHead|aRest
    · rcases List.mem_cons.mp hb with bHead|bRest
      · exact aHead.trans bHead.symm
      · subst a
        exact ((first b bRest).ne eq).elim
    · rcases List.mem_cons.mp hb with bHead|bRest
      · subst b
        exact ((first a aRest).ne eq.symm).elim
      · exact ih aRest bRest

theorem run_final {X Y : Type} {R : ℕ → X → ℕ → Y → Prop} {s e xs ys}
    (r : Run R s xs e ys) (j : ℕ) (last : j+1=ys.length) :
    ∃ t, R t (xs.get ⟨j,by rw [←r.length_eq,←last]; omega⟩) e
      (ys.get ⟨j,by omega⟩) := by
  induction r generalizing j with
  | nil => simp at last
  | @cons s m e x xs y ys step rest ih =>
    cases j with
    | zero =>
      have empty : ys=[] := List.length_eq_zero_iff.mp (by simpa using last.symm)
      subst ys
      cases rest
      exact ⟨s,step⟩
    | succ j => exact ih j (by simpa using last)

theorem final_child {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) {n s e : ℕ}
    {p : Option (List (Shape X n))} {cs : List (Physical X n)}
    (h : Built f (n+1) s p e cs) :
    ∃ c∈cs, ∃ t,Built f n t none e c := by
  let j := slot f s (p.getD []).length
  have last : j+1=cs.length := (child_length h).symm
  obtain ⟨t,step⟩ := run_final h j last
  have hj : j<(layout f s (p.getD [])).length := by rw [layout_len]; exact Nat.lt_succ_self _
  change Built f n t ((layout f s (p.getD []))[j]) e _ at step
  rw [layout_get,chooseAt_cap (slot_mono hf s)] at step
  exact ⟨_,List.get_mem _ _,t,step⟩

theorem terminal_end {X : Type} {f : ℕ → ℕ} (hf : StrictMono f)
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w) :
    ∃ id,(e,id)∈flatten n w := by
  induction n generalizing s e with
  | zero => obtain ⟨rfl,rfl⟩ := h; exact ⟨_,List.mem_singleton_self _⟩
  | succ n ih =>
    obtain ⟨c,hc,_,step⟩ := final_child hf h
    obtain ⟨id,hin⟩ := ih step
    exact ⟨id,List.mem_flatMap.mpr ⟨c,hc,hin⟩⟩

theorem spare_end {X : Type} {f : ℕ → ℕ} (hf : StrictMono f)
    {n s e : ℕ} {p : Option (List (Shape X n))} {cs : List (Physical X n)}
    (h : Built f (n+1) s p e cs) : (e,none)∈flatten (n+1) cs := by
  obtain ⟨c,hc,_,step⟩ := final_child hf h
  obtain ⟨id,hin⟩ := terminal_end hf step
  cases id with
  | none => exact List.mem_flatMap.mpr ⟨c,hc,hin⟩
  | some a =>
    have active' : active (fun _ => True) n c := ⟨_,hin,a,rfl,trivial⟩
    exact ((active_iff hf _ step).mp active').elim

end
end W19OmegaDeepTape
