/- SPDX-License-Identifier: Apache-2.0
A finite physical scene for two opponent views. The owner preorder separates
all its projected labels, even across views. The range parameter places this
scene after any previously reserved limit-root band. A trailing opponent leaf
makes every opponent word proper, including for the empty marking profile.
-/
import W19OmegaTwoSuccessors
import W19OmegaBands
namespace W19OmegaSuccessorScene
open Set W19OmegaRows W19OmegaTrace W19OmegaSparse W19OmegaRootCuts W19OmegaBinaryScene
open W19OmegaGlobalCuts W19OmegaChildSchedule W19OmegaTwoSuccessors
noncomputable section
variable (D : Data)

def cutoff := D.clock (D.rootCap+1)
def opTimes (P : ℕ → Set ℕ) := insert (cutoff D) (D.marks P)

theorem times_lt {q : ℕ} (h : q∈D.times) : q<cutoff D := by
  obtain ⟨j,hj,i,hi,rfl⟩ := h
  exact (D.time_lt_next j i hi).trans_le (D.clock_mono.monotone (Nat.succ_le_succ hj))

def opList (P : ℕ → Set ℕ) (t : ℕ) : List ℕ := by
  classical
  exact ((List.range (cutoff D+1)).filter (fun q => decide (q∈opTimes D P))).map
    (fun q => tick D.f q t)

def opVertex (P : ℕ → Set ℕ) (t : ℕ) : Carrier :=
  row 1 (wordOf (opList D P t))

theorem op_leaves (P : ℕ → Set ℕ) (t : ℕ) : sequence (opVertex D P t)=opList D P t := by
  change foldLeaves (leaves 0) _ (tupleOf _)=_
  rw [fold_tupleOf]
  simp [leaves]

theorem op_support (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P) (t : ℕ) :
    support (opVertex D P t)=stream D.f t (opTimes D P) := by
  classical
  ext a
  change a∈sequence _ ↔ ∃ q∈opTimes D P,tick D.f q t=a
  rw [op_leaves]
  simp only [opList,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨q,⟨_,h⟩,eq⟩
    exact ⟨q,h,eq⟩
  · rintro ⟨q,h,eq⟩
    have bound : q≤cutoff D := by
      rcases h with rfl|inMarks
      · exact le_rfl
      · exact (times_lt D (D.marks_sub hf hp inMarks)).le
    exact ⟨q,⟨bound,h⟩,eq⟩

theorem op_proper (P : ℕ → Set ℕ) (t : ℕ) : wellFormed (opVertex D P t) := by
  classical
  have last : tick D.f (cutoff D) t ∈ opList D P t := by
    apply List.mem_map.mpr
    exact ⟨cutoff D,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self _),
      decide_eq_true (Set.mem_insert _ _)⟩,rfl⟩
  exact ⟨List.length_pos_of_mem last,all_tupleOf _ _ (fun _ _ => True.intro)⟩

theorem cut_tail {A B : Set ℕ} {z a : ℕ} (hz : ∀ x∈A,x<z) :
    Cut A (insert z B) a ↔ Cut A B a := by
  constructor
  · rintro ⟨ha,b,hb,hab,first,x,hx,hbx⟩
    rcases hb with rfl|hb
    · exact ((hz x hx).asymm hbx).elim
    · exact ⟨ha,b,hb,hab,first,x,hx,hbx⟩
  · rintro ⟨ha,b,hb,hab,first,x,hx,hbx⟩
    exact ⟨ha,b,Set.mem_insert_of_mem _ hb,hab,first,x,hx,hbx⟩

theorem support_cut (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    (t a : ℕ) : Cut D.A (support (opVertex D P t)) a ↔ Cut D.A (D.B P t) a := by
  rw [op_support D hf hp]
  change Cut D.A ((fun q => tick D.f q t) '' (insert _ _)) a ↔ _
  rw [Set.image_insert_eq]
  apply cut_tail
  rintro _ ⟨p,hp',rfl⟩
  have lt := times_lt D hp'
  exact hf (by omega)

def ownerV := row 2 (tree D)

theorem pairwise_disjoint (hf : StrictMono D.f) {P Q : ℕ → Set ℕ}
    (hp : D.Bounds P) (hq : D.Bounds Q) :
    Disjoint (support (ownerV D)) (support (opVertex D P 1)) ∧
    Disjoint (support (ownerV D)) (support (opVertex D Q 2)) ∧
    Disjoint (support (opVertex D P 1)) (support (opVertex D Q 2)) := by
  have phys : support (ownerV D)=D.A := tree_support D
  rw [phys,op_support D hf hp,op_support D hf hq]
  exact ⟨disjoint hf (by decide) (by decide) (by decide) _ _,
    disjoint hf (by decide) (by decide) (by decide) _ _,
    disjoint hf (by decide) (by decide) (by decide) _ _⟩

/-- The increasing preorder bounds follow from membership in the bands
for individual nodes; these bounds hold across different opponent views. -/
theorem root_band (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t a : ℕ} (lo : 0<t) (hi : t<3) (ha : a∈rootDelta D P t) :
    ∃ r≤D.width, a=D.rootSlot r := by
  rw [root_delta D hf hp lo hi] at ha
  rcases ha with rfl|⟨⟨r,hr,rfl⟩,_⟩
  · exact ⟨_,le_rfl,rfl⟩
  · exact ⟨r,hr.le,rfl⟩

theorem child_band (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t a j : ℕ} (lo : 0<t) (hi : t<3) (ha : a∈rowDelta D j P t) :
    ∃ r≤D.sizes j, a=D.childSlot j r := by
  rw [row_delta D hf hp lo hi] at ha
  rcases ha with rfl|⟨_,r,hr,rfl⟩
  · exact ⟨_,le_rfl,rfl⟩
  · exact ⟨r,(hp j r hr).le,rfl⟩

theorem root_before_all (hf : StrictMono D.f) {P Q : ℕ → Set ℕ}
    (hp : D.Bounds P) (hq : D.Bounds Q) {s t a b j : ℕ}
    (hs : 0<s) (hs' : s<3) (ht : 0<t) (ht' : t<3)
    (ha : a∈rootDelta D P s) (hb : b∈rowDelta D j Q t) : a<b := by
  obtain ⟨r,hr,rfl⟩ := root_band D hf hp hs hs' ha
  obtain ⟨z,_,rfl⟩ := child_band D hf hq ht ht' hb
  exact ((D.root_mono hf).monotone hr).trans_lt (D.root_before_child hf j z)

theorem child_before_all_its_leaves (hf : StrictMono D.f) {P : ℕ → Set ℕ}
    (hp : D.Bounds P) {s a b j : ℕ} (hs : 0<s) (hs' : s<3)
    (ha : a∈rowDelta D j P s) (hb : b∈leaves 1 (rowWord D j)) : a<b := by
  obtain ⟨r,hr,rfl⟩ := child_band D hf hp hs hs' ha
  obtain ⟨i,_,rfl⟩ := (row_leaves_mem D).mp ((row_word_leaves D j) ▸ hb)
  exact ((D.child_mono hf j).monotone hr).trans_lt (D.child_before_leaf hf j i)

theorem leaves_before_later_child (hf : StrictMono D.f) {P : ℕ → Set ℕ}
    (hp : D.Bounds P) {j k s a b : ℕ} (hs : 0<s) (hs' : s<3) (jk : j<k)
    (ha : a∈leaves 1 (rowWord D j)) (hb : b∈rowDelta D k P s) : a<b := by
  obtain ⟨i,hi,rfl⟩ := (row_leaves_mem D).mp ((row_word_leaves D j) ▸ ha)
  obtain ⟨r,_,rfl⟩ := child_band D hf hp hs hs' hb
  exact D.leaf_before_next_child hf jk i r hi

theorem row_sorted (hf : StrictMono D.f) (j : ℕ) : (leaves 1 (rowWord D j)).Pairwise (· < ·) := by
  rw [row_word_leaves]
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro i k h
  exact D.msg_mono hf (by unfold Data.time; omega)

theorem after_limit_band (hf : StrictMono D.f) {P : ℕ → Set ℕ}
    (hp : D.Bounds P) {a t n : ℕ} (hs : 0<t) (hs' : t<3)
    (seed : W19OmegaBands.start (W19OmegaBands.slot n)+n+2≤D.seed)
    (ha : a∈rootDelta D P t) : a∈range D.f ∧ W19OmegaBands.top D.f n<a := by
  obtain ⟨r,_,rfl⟩ := root_band D hf hp hs hs' ha
  exact ⟨⟨_,rfl⟩,hf (by dsimp [Data.rootSlot,Data.msg,tick,W19OmegaBands.top]; omega)⟩

end
end W19OmegaSuccessorScene
