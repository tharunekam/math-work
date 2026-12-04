/- SPDX-License-Identifier: Apache-2.0
The traversal is the actual preorder of all physical successor nodes and
terminals. Its two projected label sets fit in one common ordered interval.
-/
import W19OmegaDeepAncestors
namespace W19OmegaDeepPreorder
open Set W19OmegaDeepTree W19OmegaDeepAncestors W19OmegaGlobalCuts W19OmegaRows W19OmegaTrace W19OmegaTwoSuccessors
noncomputable section

def blocks {X : Type} (f : ℕ → ℕ) (P Q : X → Prop) :
    (n : ℕ) → Physical X n → List (Set ℕ)
  | 0,x => [{tick f x.1 0}]
  | n+1,cs => (delta P n cs ∪ delta Q n cs)::cs.flatMap (blocks f P Q n)

def Sep (A B : Set ℕ) := ∀ a∈A,∀ b∈B,a<b

structure Interval (f : ℕ → ℕ) (s e : ℕ) (bs : List (Set ℕ)) : Prop where
  le : s≤e
  ord : bs.Pairwise Sep
  bound : ∀ b∈bs,∀ a∈b,∃ j,s<j ∧ j≤e ∧ a=tick f j 0

theorem append_interval {f : ℕ → ℕ} (hf : StrictMono f) {s m e : ℕ} {xs ys : List (Set ℕ)}
    (p : Interval f s m xs) (q : Interval f m e ys) : Interval f s e (xs++ys) := by
  refine ⟨p.le.trans q.le,List.pairwise_append.mpr ⟨p.ord,q.ord,?_⟩,?_⟩
  · intro A hA B hB a ha b hb
    obtain ⟨i,_,hi,rfl⟩ := p.bound _ hA _ ha
    obtain ⟨j,hj,_,rfl⟩ := q.bound _ hB _ hb
    have := hi.trans_lt hj
    exact hf (by omega)
  · intro B hB a ha
    rcases List.mem_append.mp hB with h|h
    · obtain ⟨i,hi,hm,rfl⟩ := p.bound _ h _ ha
      exact ⟨i,hi,hm.trans q.le,rfl⟩
    · obtain ⟨i,hm,he,rfl⟩ := q.bound _ h _ ha
      exact ⟨i,p.le.trans_lt hm,he,rfl⟩

theorem run_interval {X Y : Type} {f : ℕ → ℕ} (hf : StrictMono f)
    {R : ℕ → X → ℕ → Y → Prop} (events : Y → List (Set ℕ))
    (step : ∀ {s e x y},R s x e y → Interval f s e (events y))
    {s e xs ys} (h : Run R s xs e ys) : Interval f s e (ys.flatMap events) := by
  induction h with
  | nil => exact ⟨le_rfl,List.Pairwise.nil,fun _ h => (List.not_mem_nil h).elim⟩
  | cons h _ ih => exact append_interval hf (step h) ih

theorem built_interval {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P Q : X → Prop)
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w) :
    Interval f s e (blocks f P Q n w) := by
  induction n generalizing s e with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨Nat.le_succ _,List.pairwise_singleton _ _,?_⟩
    intro b hb z hz
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨_,Nat.lt_succ_self _,le_rfl,hz⟩
  | succ n ih =>
    let pren := s+(p.getD []).length+1
    let hd := delta P n w ∪ delta Q n w
    have header : Interval f s pren [hd] := by
      refine ⟨by dsimp [pren]; omega,List.pairwise_singleton _ _,?_⟩
      intro b hb z hz
      obtain rfl := List.mem_singleton.mp hb
      have H : ∃ i≤(p.getD []).length,z=slot f s i :=
        hz.elim (label_band hf P h) (label_band hf Q h)
      obtain ⟨i,hi,rfl⟩ := H
      exact ⟨s+i+1,by omega,by dsimp [pren]; omega,rfl⟩
    have rr : Run (Built f n) pren (layout f s (p.getD [])) e w := h
    exact append_interval hf header (run_interval hf (R:=Built f n) (blocks f P Q n)
      (fun z => ih z) rr)

theorem built_proper {X : Type} {f : ℕ → ℕ}
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w) :
    Proper n (realize f n w) := by
  induction n generalizing s e with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,all_tupleOf _ _ ?_⟩
    · let cs : List (Physical X n) := w
      change 0<(cs.map (realize f n)).length
      rw [List.length_map]
      exact (child_length h).symm ▸ Nat.zero_lt_succ _
    · intro z hz
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
      obtain ⟨_,_,child⟩ := child_certificate h j hj
      exact ih child

inductive Within {X : Type} : {n m : ℕ} → Physical X n → Physical X m → Prop
  | refl {n} (w : Physical X n) : Within w w
  | child {n m} {cs : List (Physical X n)} {c : Physical X n} {w : Physical X m} :
    c∈cs → Within c w → @Within X (n+1) m cs w

theorem within_built {X : Type} {f : ℕ → ℕ} {n m s e : ℕ} {p : Option (Shape X n)}
    {w : Physical X n} {v : Physical X m} (h : Built f n s p e w) (b : Within w v) :
    ∃ u z q,Built f m u q z v := by
  induction b generalizing s e with
  | refl => exact ⟨s,e,p,h⟩
  | child hc _ ih =>
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_,_,child⟩ := child_certificate h j hj
    exact ih child

theorem within_leaves {X : Type} {n m : ℕ} {w : Physical X n} {v : Physical X m}
    (b : Within w v) : ∀ a∈flatten m v,a∈flatten n w := by
  induction b with
  | refl => exact fun _ h => h
  | child hc _ ih =>
    intro a ha
    exact List.mem_flatMap.mpr ⟨_,hc,ih a ha⟩

/-- Any successor reached anywhere in the actual common tree has an
unused final child for both markings, including each filler subtree. -/
theorem all_last_unused {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P Q : X → Prop)
    {n m s e : ℕ} {p : Option (Shape X n)} {w : Physical X n}
    {cs : List (Physical X m)} (h : Built f n s p e w) (b : @Within X n (m+1) w cs) :
    cs.length-1∉positions P m cs ∧ cs.length-1∉positions Q m cs := by
  obtain ⟨_,_,_,cert⟩ := within_built h b
  exact ⟨last_unretained hf P cert,last_unretained hf Q cert⟩

end
end W19OmegaDeepPreorder
