/- SPDX-License-Identifier: Apache-2.0
The successor-node label of each pair consists of its retained child indices
and the actual final child index. One physical word realizes two such labels
with a common positive cap and strictly later terminal labels.
-/
import W19OmegaBinaryScene
namespace W19OmegaSuccessorLabels
open Set W19OmegaRootCuts W19OmegaTrace W19OmegaBinaryScene
noncomputable section

theorem cut_between_next {A B : Set ℕ} {a z : ℕ} (ha : a∈A) (hz : z∈A) (haz : a<z)
    (next : ∀ w∈A,a<w → z≤w) :
    Cut A B a ↔ ∃ b∈B, a<b ∧ b<z := by
  constructor
  · rintro ⟨_,b,hb,hab,hnext,_⟩
    exact ⟨b,hb,hab,hnext z hz haz⟩
  · rintro ⟨b,hb,hab,hbz⟩
    exact ⟨ha,b,hb,hab,fun w hw h => hbz.trans_le (next w hw h),z,hz,hbz⟩

def owner (x : ℕ → ℕ) (cap : ℕ) : Set ℕ := {a | ∃ i≤cap,a=x i}

theorem cut_indices {x y : ℕ → ℕ} (mx : StrictMono x) (between : ∀ i,x i<y i ∧ y i<x (i+1))
    {cap : ℕ} {J : Set ℕ} (bound : ∀ i∈J,i<cap) (i : ℕ) :
    Cut (owner x cap) (y '' J) (x i) ↔ i∈J := by
  constructor
  · rintro ⟨_,_,⟨j,hj,rfl⟩,hij,first,_⟩
    have le : i≤j := by
      by_contra! h
      exact (not_lt_of_ge (mx.monotone (Nat.succ_le_of_lt h))) (hij.trans (between j).2)
    have eq : i=j := by
      by_contra! neq
      have less := lt_of_le_of_ne le neq
      exact (not_lt_of_ge (between j).1.le) (first _ ⟨j,(bound _ hj).le,rfl⟩ (mx less))
    exact eq ▸ hj
  · intro hi
    have h : i<cap := bound _ hi
    apply (cut_between_next (A:=owner x cap) (B:=y '' J) ⟨i,h.le,rfl⟩ ⟨i+1,Nat.succ_le_of_lt h,rfl⟩ (mx (Nat.lt_succ_self i)) ?_).mpr
    · exact ⟨y i,⟨i,hi,rfl⟩,between i⟩
    · rintro _ ⟨j,_,rfl⟩ lt
      exact mx.monotone (Nat.succ_le_of_lt (mx.lt_iff_lt.mp lt))

/-- Leaf order is the actual order of the children of this height-one word. -/
def rowList (x : ℕ → ℕ) (cap : ℕ) := (List.range (cap+1)).map x

theorem row_support (x : ℕ → ℕ) (cap : ℕ) : {a | a∈rowList x cap}=owner x cap := by
  ext a
  change a∈(List.range (cap+1)).map x ↔ ∃ i≤cap,a=x i
  simp only [List.mem_map,List.mem_range,Nat.lt_succ_iff]
  constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,h.symm⟩

def retained (xs : List ℕ) (B : Set ℕ) : Set ℕ :=
  {i | ∃ h : i<xs.length, Cut {a | a∈xs} B xs[i]}

def Delta (xs : List ℕ) (B : Set ℕ) : Set ℕ := insert (xs.length-1) (retained xs B)

theorem retained_eq {x y : ℕ → ℕ} (mx : StrictMono x) (between : ∀ i,x i<y i ∧ y i<x (i+1))
    {cap : ℕ} {J : Set ℕ} (bound : ∀ i∈J,i<cap) :
    retained (rowList x cap) (y '' J)=J := by
  ext i
  have point (h : i<(rowList x cap).length) : (rowList x cap)[i]=x i := by simp [rowList]
  constructor
  · rintro ⟨h,cut⟩
    rw [point h,row_support] at cut
    exact (cut_indices mx between bound _).mp cut
  · intro hi
    have h : i<(rowList x cap).length := by simpa [rowList] using (bound i hi).le
    refine ⟨h,?_⟩
    rw [point h,row_support]
    exact (cut_indices mx between bound _).mpr hi

theorem delta_eq {x y : ℕ → ℕ} (mx : StrictMono x) (between : ∀ i,x i<y i ∧ y i<x (i+1))
    {cap : ℕ} {J : Set ℕ} (bound : ∀ i∈J,i<cap) :
    Delta (rowList x cap) (y '' J) = insert cap J := by
  unfold Delta
  rw [retained_eq mx between bound]
  simp [rowList]

def slot (f : ℕ → ℕ) (s i : ℕ) := f (s+i+1)
def point (f : ℕ → ℕ) (s d i t : ℕ) := f (s+d+2+3*i+t)

theorem slot_mono {f : ℕ → ℕ} (hf : StrictMono f) (s : ℕ) : StrictMono (slot f s) :=
  fun _ _ h => hf (by omega)

theorem point_mono {f : ℕ → ℕ} (hf : StrictMono f) (s d : ℕ) :
    StrictMono (fun i => point f s d i 0) := fun _ _ h => hf (by omega)

theorem point_between {f : ℕ → ℕ} (hf : StrictMono f) (s d t : ℕ)
    (lo : 0<t) (hi : t<3) (i : ℕ) :
    point f s d i 0 < point f s d i t ∧ point f s d i t < point f s d (i+1) 0 :=
  ⟨hf (by dsimp; omega),hf (by dsimp; omega)⟩

/-- Both actual successor-node projections have prescribed indices, allocated
after the old clock and before their common last-child cap. The last child
is a genuine unmarked physical terminal and the cap precedes every terminal. -/
theorem shared_node (f : ℕ → ℕ) (hf : StrictMono f) (s d : ℕ) (J K : Set ℕ)
    (hj : ∀ i∈J,i<d) (hk : ∀ i∈K,i<d) :
    ∃ w : W19OmegaRows.Nest ℕ 1, ∃ B C : Set ℕ,
      w.len = slot f s d+1 ∧ Proper 1 w ∧
      Delta (leaves 1 w) B = insert (slot f s d) (slot f s '' J) ∧
      Delta (leaves 1 w) C = insert (slot f s d) (slot f s '' K) ∧
      slot f s d ∉ retained (leaves 1 w) B ∧ slot f s d ∉ retained (leaves 1 w) C ∧
      (∀ a ∈ Delta (leaves 1 w) B ∪ Delta (leaves 1 w) C,
        a∈range f ∧ f s<a ∧ a≤slot f s d) ∧
      (∀ a∈leaves 1 w, a∈range f ∧ slot f s d<a) ∧
      Disjoint B C := by
  let cap := slot f s d
  let x := fun i => point f s d i 0
  let e := slot f s
  let b := fun i => point f s d i 1
  let c := fun i => point f s d i 2
  let xs := rowList x cap
  have le' (T : Set ℕ) (ht : ∀ i∈T,i<d) : ∀ i∈e '' T, i<cap := by
    rintro _ ⟨j,hj,rfl⟩
    exact slot_mono hf s (ht j hj)
  have bl := le' _ hj
  have cl := le' _ hk
  have db := delta_eq (point_mono hf s d) (point_between hf s d 1 (by decide) (by decide)) bl
  have dc := delta_eq (point_mono hf s d) (point_between hf s d 2 (by decide) (by decide)) cl
  have rb := retained_eq (point_mono hf s d) (point_between hf s d 1 (by decide) (by decide)) bl
  have rc := retained_eq (point_mono hf s d) (point_between hf s d 2 (by decide) (by decide)) cl
  let w := towerWord xs 0
  have len : w.len=cap+1 := by change xs.length=cap+1; simp [xs,rowList]
  have phys : leaves 1 w=xs := tower_leaves xs 0
  have all (n : ℕ) (t : Erdos591Proof.Tuple ℕ n) : tupleAll (Proper 0) n t := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨True.intro,ih _⟩
  refine ⟨w,b '' (e '' J),c '' (e '' K),len,⟨len ▸ Nat.zero_lt_succ _,all _ _⟩,?_⟩
  rw [phys]
  have nrB : cap∉retained xs (b '' (e '' J)) := fun h => (lt_irrefl cap) (bl cap (rb ▸ h))
  have nrC : cap∉retained xs (c '' (e '' K)) := fun h => (lt_irrefl cap) (cl cap (rc ▸ h))
  refine ⟨db,dc,nrB,nrC,?_,?_,?_⟩
  · intro a ha
    change a∈Delta (rowList _ _) _ ∪ Delta (rowList _ _) _ at ha
    rw [db,dc] at ha
    have ls (i : ℕ) : f s<slot f s i := hf (by omega)
    rcases ha with (rfl|⟨i,hi,rfl⟩)|(rfl|⟨i,hi,rfl⟩)
    · exact ⟨⟨_,rfl⟩,ls d,le_rfl⟩
    · exact ⟨⟨_,rfl⟩,ls i,(slot_mono hf s (hj i hi)).le⟩
    · exact ⟨⟨_,rfl⟩,ls d,le_rfl⟩
    · exact ⟨⟨_,rfl⟩,ls i,(slot_mono hf s (hk i hi)).le⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨_,rfl⟩,hf (by dsimp; omega)⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
    have h := hf.injective eq
    change s+d+2+3*j+2=s+d+2+3*i+1 at h
    omega
end
end W19OmegaSuccessorLabels
