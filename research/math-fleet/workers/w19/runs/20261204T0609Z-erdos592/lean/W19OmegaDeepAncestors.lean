/- SPDX-License-Identifier: Apache-2.0
A projected child is present exactly when some marked logical leaf lies
below its slot. The existence test uses complete physical terminal lists,
and applies independently to every marking of one common arbitrary-height tree.
-/
import W19OmegaDeepTree
namespace W19OmegaDeepAncestors
open Set W19OmegaDeepTree
noncomputable section

def logical {X : Type} (P : X → Prop) (n : ℕ) : Option (Shape X n) → Prop
  | none => False
  | some x => ∃ a∈flatten n x,P a

def active {X : Type} (P : X → Prop) (n : ℕ) (w : Physical X n) :=
  ∃ t∈flatten n w,∃ a,t.2=some a ∧ P a

theorem active_node {X : Type} (P : X → Prop) (n : ℕ) (cs : List (Physical X n)) :
    active P (n+1) cs ↔ ∃ c∈cs, active P n c := by
  constructor
  · rintro ⟨t,ht,a,eq,ha⟩
    obtain ⟨c,hc,inC⟩ := List.mem_flatMap.mp ht
    exact ⟨c,hc,t,inC,a,eq,ha⟩
  · rintro ⟨c,hc,t,ht,a,eq,ha⟩
    exact ⟨t,List.mem_flatMap.mpr ⟨c,hc,ht⟩,a,eq,ha⟩

theorem logical_node {X : Type} (P : X → Prop) (n : ℕ) (p : Option (List (Shape X n))) :
    logical P (n+1) p ↔ ∃ c∈p.getD [], logical P n (some c) := by
  cases p with
  | none => simp [logical]
  | some cs =>
    constructor
    · rintro ⟨a,ha,hP⟩
      obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp ha
      exact ⟨c,hc,a,ht,hP⟩
    · rintro ⟨c,hc,a,ht,hP⟩
      exact ⟨a,List.mem_flatMap.mpr ⟨c,hc,ht⟩,hP⟩

theorem child_length {X : Type} {f : ℕ → ℕ} {n s e : ℕ} {p : Option (List (Shape X n))}
    {cs : List (Physical X n)} (h : Built f (n+1) s p e cs) :
    cs.length=slot f s (p.getD []).length+1 :=
  h.length_eq.trans (layout_len _ _ _)

theorem child_certificate {X : Type} {f : ℕ → ℕ} {n s e : ℕ} {p : Option (List (Shape X n))}
    {cs : List (Physical X n)} (h : Built f (n+1) s p e cs) (j : ℕ) (hj : j<cs.length) :
    ∃ u v, Built f n u (chooseAt (slot f s) (p.getD []) j) v cs[j] := by
  obtain ⟨u,v,z⟩ := h.get j hj
  have hj' : j<(layout f s (p.getD [])).length := h.length_eq ▸ hj
  change Built f n u ((layout f s (p.getD []))[j] ) v cs[j] at z
  rw [layout_get] at z
  exact ⟨u,v,z⟩

theorem active_iff {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w) :
    active P n w ↔ logical P n p := by
  induction n generalizing s e with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    change (∃ t∈[(s+1,p)],∃ a,t.2=some a ∧ P a) ↔ _
    simp only [List.mem_singleton,exists_eq_left]
    cases p with
    | none => simp [logical]
    | some x =>
      change (∃ a,some x=some a ∧ P a) ↔ ∃ a∈([x] : List X), P a
      constructor
      · rintro ⟨a,eq,ha⟩
        exact ⟨a,List.mem_singleton.mpr (Option.some.inj eq).symm,ha⟩
      · rintro ⟨a,mem,ha⟩
        exact ⟨a,congrArg some (List.mem_singleton.mp mem).symm,ha⟩
  | succ n ih =>
    rw [active_node P n w,logical_node P n p]
    let xs : List (Shape X n) := p.getD []
    have len := child_length h
    constructor
    · rintro ⟨c,hc,use⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
      obtain ⟨u,v,step⟩ := child_certificate h j hj
      have inX := (ih step).mp use
      change logical P n (chooseAt (slot f s) xs j) at inX
      cases eq : chooseAt (slot f s) xs j with
      | none => rw [eq] at inX; exact inX.elim
      | some a =>
        obtain ⟨i,_,id⟩ := chooseAt_some eq
        exact ⟨a,id ▸ List.get_mem xs i,eq ▸ inX⟩
    · rintro ⟨c,hc,use⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
      let j := slot f s i
      have hj : j<w.length := by
        rw [len]
        exact Nat.lt_succ_of_le ((slot_mono hf s hi).le)
      obtain ⟨u,v,step⟩ := child_certificate h j hj
      have eq := chooseAt_slot (slot_mono hf s) xs ⟨i,hi⟩
      exact ⟨List.get (α:=Physical X n) w ⟨j,hj⟩,List.get_mem _ _,(ih step).mpr (eq ▸ use)⟩

def positions {X : Type} (P : X → Prop) (n : ℕ) (cs : List (Physical X n)) : Set ℕ :=
  {j | ∃ h : j<cs.length, active P n cs[j]}

def delta {X : Type} (P : X → Prop) (n : ℕ) (cs : List (Physical X n)) :=
  insert (cs.length-1) (positions P n cs)

/-- The literal retained descendant test recovers the requested logical
indices at every certified successor, including nodes in filler subtrees. -/
theorem positions_iff {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n s e : ℕ} {p : Option (List (Shape X n))} {cs : List (Physical X n)}
    (h : Built f (n+1) s p e cs) (j : ℕ) :
    j∈positions P n cs ↔ ∃ i : Fin (p.getD []).length,
      slot f s i=j ∧ logical P n (some ((p.getD []).get i)) := by
  let xs := p.getD []
  constructor
  · rintro ⟨hj,use⟩
    obtain ⟨u,v,step⟩ := child_certificate h j hj
    have inX := (active_iff hf P step).mp use
    change logical P n (chooseAt (slot f s) xs j) at inX
    cases eq : chooseAt (slot f s) xs j with
    | none => rw [eq] at inX; exact inX.elim
    | some c =>
      obtain ⟨i,hit,rfl⟩ := chooseAt_some eq
      exact ⟨i,hit,eq ▸ inX⟩
  · rintro ⟨i,rfl,use⟩
    have hj : slot f s i<cs.length := by
      rw [child_length h]
      exact Nat.lt_succ_of_le ((slot_mono hf s i.isLt).le)
    obtain ⟨u,v,step⟩ := child_certificate h _ hj
    have eq := chooseAt_slot (slot_mono hf s) xs i
    exact ⟨hj,(active_iff hf P step).mpr (eq ▸ use)⟩

theorem last_unretained {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n s e : ℕ} {p : Option (List (Shape X n))} {cs : List (Physical X n)}
    (h : Built f (n+1) s p e cs) :
    cs.length-1∉positions P n cs := by
  intro bad
  obtain ⟨i,eq,_⟩ := (positions_iff hf P h _).mp bad
  rw [child_length h,Nat.add_sub_cancel] at eq
  exact (slot_mono hf s i.isLt).ne eq

theorem label_band {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n s e : ℕ} {p : Option (List (Shape X n))} {cs : List (Physical X n)}
    (h : Built f (n+1) s p e cs) {x : ℕ} (hx : x∈delta P n cs) :
    ∃ i≤(p.getD []).length,x=slot f s i := by
  rcases hx with rfl|hx
  · exact ⟨_,le_rfl,by rw [child_length h,Nat.add_sub_cancel]⟩
  · obtain ⟨i,eq,_⟩ := (positions_iff hf P h _).mp hx
    exact ⟨i,i.isLt.le,eq.symm⟩

end
end W19OmegaDeepAncestors
