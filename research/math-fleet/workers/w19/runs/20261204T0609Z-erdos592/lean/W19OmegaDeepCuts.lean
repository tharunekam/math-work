/- SPDX-License-Identifier: Apache-2.0
Turns the two arbitrary markings of one finite-height tree into literal
nonfinal run ends against two disjoint finite physical opponent streams.
-/
import W19OmegaDeepTape
namespace W19OmegaDeepCuts
open Set W19OmegaRows W19OmegaTrace W19OmegaGlobalCuts W19OmegaRootCuts W19OmegaBinaryScene
open W19OmegaSparse W19OmegaDeepTree W19OmegaDeepAncestors W19OmegaDeepPreorder W19OmegaDeepTape
noncomputable section

def times {X : Type} (n : ℕ) (w : Physical X n) : Set ℕ :=
  {i | ∃ id,(i,id)∈flatten n w}

def marks {X : Type} (P : X → Prop) (n : ℕ) (w : Physical X n) : Set ℕ :=
  {i | ∃ x,(i,some x)∈flatten n w ∧ P x}

def owner {X : Type} (f : ℕ → ℕ) (n : ℕ) (w : Physical X n) : Carrier :=
  row n (realize f n w)

theorem owner_support {X : Type} (f : ℕ → ℕ) (n : ℕ) (w : Physical X n) :
    support (owner f n w)=stream f 0 (times n w) := by
  ext a
  change a∈leaves n (realize f n w) ↔ _
  rw [realize_leaves,List.mem_map]
  constructor
  · rintro ⟨⟨i,id⟩,h,rfl⟩
    exact ⟨i,⟨id,h⟩,rfl⟩
  · rintro ⟨i,⟨id,h⟩,rfl⟩
    exact ⟨(i,id),h,rfl⟩

def partnerList {X : Type} (f : ℕ → ℕ) (P : X → Prop) (n : ℕ) (w : Physical X n)
    (e d : ℕ) : List ℕ := by
  classical
  exact ((List.range (e+1)).filter (fun i => decide (i∈marks P n w))).map (fun i => tick f i d)
    ++ [tick f (e+1) d]

def partner {X : Type} (f : ℕ → ℕ) (P : X → Prop) (n : ℕ) (w : Physical X n)
    (e d ht : ℕ) : Carrier := row (ht+1) (towerWord (partnerList f P n w e d) ht)

theorem partner_support {X : Type} {f : ℕ → ℕ} (P : X → Prop)
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w) (d u : ℕ) :
    support (partner f P n w e d u)=stream f d (insert (e+1) (marks P n w)) := by
  classical
  ext a
  change a∈leaves (u+1) (towerWord _ u) ↔ _
  rw [tower_leaves,partnerList,List.mem_append,List.mem_map,List.mem_singleton]
  simp only [List.mem_filter,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]
  constructor
  · rintro (⟨i,⟨_,hm⟩,rfl⟩|rfl)
    · exact ⟨i,Or.inr hm,rfl⟩
    · exact ⟨_,Or.inl rfl,rfl⟩
  · rintro ⟨i,hm,rfl⟩
    rcases hm with rfl|hm
    · exact Or.inr rfl
    · obtain ⟨x,leaf,selected⟩ := hm
      exact Or.inl ⟨i,⟨((built_tape h).bound _ leaf).2,⟨x,leaf,selected⟩⟩,rfl⟩

theorem partner_proper {X : Type} (f : ℕ → ℕ) (P : X → Prop)
    (n : ℕ) (w : Physical X n) (e d u : ℕ) : wellFormed (partner f P n w e d u) := by
  let xs := partnerList f P n w e d
  change Proper (u+1) (towerWord xs u)
  induction u with
  | zero =>
    have nonemp : 0<xs.length := by simp [xs,partnerList]
    have go (k : ℕ) (v : Erdos591Proof.Tuple ℕ k) : tupleAll (Proper 0) k v := by
      induction k with
      | zero => trivial
      | succ k ih => exact ⟨trivial,ih _⟩
    exact ⟨nonemp,go _ _⟩
  | succ u ih => exact ⟨Nat.zero_lt_one,ih,trivial⟩

theorem mark_time_iff {X : Type} {f : ℕ → ℕ} (P : X → Prop)
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w)
    {z : ℕ × Option X} (mem : z∈flatten n w) :
    z.1∈marks P n w ↔ ∃ x,z.2=some x ∧ P x := by
  constructor
  · rintro ⟨x,leaf,hP⟩
    have eq := unique_time (built_tape h).ord mem leaf rfl
    exact ⟨x,congrArg Prod.snd eq,hP⟩
  · rintro ⟨x,hx,hP⟩
    rcases z with ⟨i,tag⟩
    change tag=some x at hx
    exact ⟨x,hx ▸ mem,hP⟩

theorem marked_before_spare {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n s e : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    (h : Built f (n+1) s p e w) {i : ℕ} (selected : i∈marks P (n+1) w) : i<e := by
  obtain ⟨x,mem,_⟩ := selected
  have limit := ((built_tape h).bound _ mem).2
  apply lt_of_le_of_ne limit
  intro eq
  change i=e at eq
  subst i
  have same := unique_time (built_tape h).ord mem (spare_end hf h) rfl
  have bad : some x=none := congrArg (fun q : ℕ × Option X => q.2) same
  contradiction

theorem actual_cut {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n s e d : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    (h : Built f (n+1) s p e w) (lo : 0<d) (hi : d<3) (u i : ℕ) :
    Cut (support (owner f (n+1) w)) (support (partner f P (n+1) w e d u)) (tick f i 0)
      ↔ i∈marks P (n+1) w := by
  rw [owner_support f (n+1) w,partner_support P h d u]
  change Cut _ ((fun j => tick f j d) '' (insert _ _)) _ ↔ _
  rw [Set.image_insert_eq,W19OmegaSuccessorScene.cut_tail]
  · apply cut_iff hf _ _ lo hi
    · rintro j ⟨x,mem,_⟩
      exact ⟨some x,mem⟩
    · intro k hm
      exact ⟨e,⟨none,spare_end hf h⟩,marked_before_spare hf P h hm⟩
  · rintro _ ⟨j,⟨id,mem⟩,rfl⟩
    have le := ((built_tape h).bound _ mem).2
    exact hf (by change 3*j+0<3*(e+1)+d; omega)

theorem actual_active {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n m s e d : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    {v : Physical X m} (h : Built f (n+1) s p e w) (lo : 0<d) (hi : d<3) (u : ℕ)
    (loc : @Within X (n+1) m w v) :
    active P m v ↔ ∃ a∈leaves m (realize f m v),
      Cut (support (owner f (n+1) w)) (support (partner f P (n+1) w e d u)) a := by
  rw [realize_leaves]
  constructor
  · rintro ⟨z,mem,x,eq,hP⟩
    have mark := (mark_time_iff P h (within_leaves loc _ mem)).mpr ⟨x,eq,hP⟩
    exact ⟨_,List.mem_map.mpr ⟨z,mem,rfl⟩,(actual_cut hf P h lo hi u _).mpr mark⟩
  · rintro ⟨_,inLeaf,cut⟩
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp inLeaf
    exact ⟨z,mem,(mark_time_iff P h (within_leaves loc _ mem)).mp
      ((actual_cut hf P h lo hi u _).mp cut)⟩

theorem within_trans {X : Type} {a b c : ℕ} {x : Physical X a} {y : Physical X b}
    {z : Physical X c} (xy : Within x y) (yz : Within y z) : Within x z := by
  induction xy with
  | refl => exact yz
  | child q _ ih => exact .child q (ih yz)

theorem actual_positions {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P : X → Prop)
    {n m s e d : ℕ} {p : Option (List (Shape X n))} {w : List (Physical X n)}
    {cs : List (Physical X m)} (h : Built f (n+1) s p e w) (lo : 0<d) (hi : d<3) (u : ℕ)
    (loc : @Within X (n+1) (m+1) w cs) :
    W19OmegaTwoSuccessors.positions cs (fun c => leaves m (realize f m c))
      (support (owner f (n+1) w)) (support (partner f P (n+1) w e d u)) = positions P m cs := by
  ext j
  constructor
  · rintro ⟨hj,mem⟩
    have child : @Within X (m+1) m cs cs[j] := .child (List.getElem_mem _) (.refl _)
    exact ⟨hj,(actual_active hf P h lo hi u (within_trans loc child)).mpr mem⟩
  · rintro ⟨hj,active'⟩
    have child : @Within X (m+1) m cs cs[j] := .child (List.getElem_mem _) (.refl _)
    exact ⟨hj,(actual_active hf P h lo hi u (within_trans loc child)).mp active'⟩

theorem disjoint_vertices {X : Type} {f : ℕ → ℕ} (hf : StrictMono f) (P Q : X → Prop)
    {n s e : ℕ} {p : Option (Shape X n)} {w : Physical X n} (h : Built f n s p e w) (u v : ℕ) :
    Disjoint (support (owner f n w)) (support (partner f P n w e 1 u)) ∧
    Disjoint (support (owner f n w)) (support (partner f Q n w e 2 v)) ∧
    Disjoint (support (partner f P n w e 1 u)) (support (partner f Q n w e 2 v)) := by
  rw [owner_support,partner_support P h,partner_support Q h]
  exact ⟨disjoint hf (by decide) (by decide) (by decide) _ _,
    disjoint hf (by decide) (by decide) (by decide) _ _,
    disjoint hf (by decide) (by decide) (by decide) _ _⟩

end
end W19OmegaDeepCuts
