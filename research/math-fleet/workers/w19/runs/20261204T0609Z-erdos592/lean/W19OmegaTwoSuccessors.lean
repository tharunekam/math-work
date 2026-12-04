/- SPDX-License-Identifier: Apache-2.0
The Schipperus successor labels of two nested levels, computed from actual
global cuts on the physical leaf stream. The root and every child use the
same word when the opponent profile is changed.
-/
import W19OmegaChildSchedule
namespace W19OmegaTwoSuccessors
open Set Erdos591Proof W19OmegaRootCuts W19OmegaTrace W19OmegaBinaryScene W19OmegaRows
open W19OmegaSuccessorLabels W19OmegaGlobalCuts W19OmegaChildSchedule
noncomputable section

def tupleOf {X : Type} : (xs : List X) → Tuple X xs.length
  | [] => PUnit.unit
  | x::xs => toLex (x,tupleOf xs)

def wordOf {X : Type} (xs : List X) : Word X := ⟨xs.length,tupleOf xs⟩

theorem fold_tupleOf {X : Type} (e : X → List ℕ) (xs : List X) :
    foldLeaves e xs.length (tupleOf xs)=xs.flatMap e := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (e x ++ ·) ih

theorem all_tupleOf {X : Type} (e : X → Prop) (xs : List X) (h : ∀ x∈xs,e x) :
    tupleAll e xs.length (tupleOf xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

/-- Immediate child positions containing a physical terminal retained by the
pairwise convex partition of the whole owner stream. -/
def positions {X : Type} (xs : List X) (e : X → List ℕ) (A B : Set ℕ) : Set ℕ :=
  {i | ∃ h : i<xs.length, ∃ a∈e xs[i], Cut A B a}

def delta {X : Type} (xs : List X) (e : X → List ℕ) (A B : Set ℕ) :=
  insert (xs.length-1) (positions xs e A B)

variable (D : Data)

def rowLeaves (j : ℕ) := rowList (fun i => D.msg (D.time j i)) (D.childCap j)
def rowWord (j : ℕ) := wordOf (rowLeaves D j)
def childWords := (List.range (D.rootCap+1)).map (rowWord D)
def tree : Nest ℕ 2 := wordOf (childWords D)

theorem row_word_leaves (j : ℕ) : leaves 1 (rowWord D j)=rowLeaves D j := by
  rw [show leaves 1 (rowWord D j)=_ from fold_tupleOf (leaves 0) _]
  simp [leaves]

theorem row_leaves_mem {j a : ℕ} :
    a∈rowLeaves D j ↔ ∃ i≤D.childCap j, D.msg (D.time j i)=a := by
  simp [rowLeaves,rowList]

theorem tree_support : {a | a∈leaves 2 (tree D)}=D.A := by
  ext a
  change a∈foldLeaves (leaves 1) _ (tupleOf (childWords D)) ↔
    ∃ t∈D.times,D.msg t=a
  rw [fold_tupleOf,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,ha⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi,eq⟩ := (row_leaves_mem D).mp ((row_word_leaves D j) ▸ ha)
    exact ⟨_,⟨j,Nat.le_of_lt_succ (List.mem_range.mp hj),i,hi,rfl⟩,eq⟩
  · rintro ⟨_,⟨j,hj,i,hi,rfl⟩,rfl⟩
    refine ⟨rowWord D j,List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩,?_⟩
    rw [row_word_leaves]
    exact (row_leaves_mem D).mpr ⟨i,hi,rfl⟩

theorem tree_proper : Proper 2 (tree D) := by
  refine ⟨by change 0<(childWords D).length; simp [childWords],all_tupleOf _ _ ?_⟩
  intro w hw
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  exact ⟨by change 0<(rowLeaves D j).length; simp [rowLeaves,rowList],
    all_tupleOf _ _ (fun _ _ => True.intro)⟩

def rowPositions (j : ℕ) (P : ℕ → Set ℕ) (t : ℕ) :=
  positions (rowLeaves D j) (leaves 0) D.A (D.B P t)

def rootPositions (P : ℕ → Set ℕ) (t : ℕ) :=
  positions (childWords D) (leaves 1) D.A (D.B P t)

theorem row_positions (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t : ℕ} (lo : 0<t) (hi : t<3) (j k : ℕ) :
    k∈rowPositions D j P t ↔ j∈D.allocated ∧ k∈D.childSlot j '' P j := by
  have get (h : k<(rowLeaves D j).length) : (rowLeaves D j)[k]=D.msg (D.time j k) := by
    simp [rowLeaves,rowList]
  constructor
  · rintro ⟨bound,a,mem,cut⟩
    have eq : a=(rowLeaves D j)[k] := List.mem_singleton.mp mem
    rw [eq,get bound] at cut
    exact (D.cut_at hf hp lo hi (by simpa [rowLeaves,rowList] using bound)).mp cut
  · intro h
    obtain ⟨r,hr,eq⟩ := h.2
    have lt : k<D.childCap j := eq ▸ D.child_mono hf j (hp j r hr)
    have bound : k<(rowLeaves D j).length := by simpa [rowLeaves,rowList] using lt.le
    refine ⟨bound,_,List.mem_singleton_self _,?_⟩
    rw [get bound]
    exact (D.cut_at hf hp lo hi lt.le).mpr h

theorem root_positions (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t : ℕ} (lo : 0<t) (hi : t<3) (j : ℕ) :
    j∈rootPositions D P t ↔ j∈D.allocated ∧ (P j).Nonempty := by
  have get (h : j<(childWords D).length) : (childWords D)[j]=rowWord D j := by
    simp [childWords]
  constructor
  · rintro ⟨bound,a,mem,cut⟩
    rw [get bound,row_word_leaves] at mem
    obtain ⟨i,le,rfl⟩ := (row_leaves_mem D).mp mem
    obtain ⟨hj,r,hr,_⟩ := (D.cut_at hf hp lo hi le).mp cut
    exact ⟨hj,r,hr⟩
  · rintro ⟨hj,r,hr⟩
    have bound : j<(childWords D).length := by
      simpa [childWords] using (D.allocated_lt hf hj).le
    let i := D.childSlot j r
    have le : i≤D.childCap j := (D.child_mono hf j (hp j r hr)).le
    refine ⟨bound,D.msg (D.time j i),?_,(D.cut_at hf hp lo hi le).mpr ⟨hj,r,hr,rfl⟩⟩
    rw [get bound,row_word_leaves]
    exact (row_leaves_mem D).mpr ⟨i,le,rfl⟩

def rowDelta (j : ℕ) (P : ℕ → Set ℕ) (t : ℕ) :=
  delta (rowLeaves D j) (leaves 0) D.A (D.B P t)
def rootDelta (P : ℕ → Set ℕ) (t : ℕ) :=
  delta (childWords D) (leaves 1) D.A (D.B P t)

theorem row_delta (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t : ℕ} (lo : 0<t) (hi : t<3) (j : ℕ) :
    rowDelta D j P t = insert (D.childCap j) {k | j∈D.allocated ∧ k∈D.childSlot j '' P j} := by
  ext k
  change k=(rowLeaves D j).length-1 ∨ k∈rowPositions D j P t ↔ _
  rw [row_positions D hf hp lo hi]
  simp [rowLeaves,rowList]

theorem root_delta (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t : ℕ} (lo : 0<t) (hi : t<3) :
    rootDelta D P t=insert D.rootCap {j | j∈D.allocated ∧ (P j).Nonempty} := by
  ext j
  change j=(childWords D).length-1 ∨ j∈rootPositions D P t ↔ _
  rw [root_positions D hf hp lo hi]
  simp [childWords]

theorem last_children_unused (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t : ℕ} (lo : 0<t) (hi : t<3) :
    D.rootCap∉rootPositions D P t ∧ ∀ j, D.childCap j∉rowPositions D j P t := by
  refine ⟨fun h => (D.allocated_lt hf ((root_positions D hf hp lo hi _).mp h).1).false,?_⟩
  intro j h
  obtain ⟨_,r,hr,eq⟩ := (row_positions D hf hp lo hi _ _).mp h
  exact (D.child_mono hf j (hp j r hr)).ne eq

end
end W19OmegaTwoSuccessors
