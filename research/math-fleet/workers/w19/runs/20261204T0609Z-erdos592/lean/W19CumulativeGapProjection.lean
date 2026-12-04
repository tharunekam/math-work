/- SPDX-License-Identifier: Apache-2.0
Exclude finite clock-pair recodings of ternary gaps under the same
outer-arity seed and cumulative successor clocks as the published W4 model.
-/
import W19ClockGapProjection
import W19CanonicalSchedule
namespace W19CumulativeGapProjection
open W19TernaryGapProjection W19FirstRunGraph W19OmegaRows W19OmegaTrace Erdos591Proof
open Set Ordinal
noncomputable section
local instance : LinearOrder (Nest ℕ 3) := levelOrder 3
local instance : WellFoundedLT (Nest ℕ 3) := levelWF 3

def timeline (s : ℕ) : List ℕ→ℕ×List ℕ
  | [] => (s,[])
  | x::xs => let n := s+1+x
             let v := timeline n xs
             (v.1,n::v.2)

theorem coords_timeline (s : ℕ) (xs : List (ℕ×Fin 4)) :
    (W19CanonicalSchedule.coords s xs).map Prod.fst=(timeline s (xs.map Prod.fst)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨x,h⟩;exact congrArg (List.cons (s+1+x)) (ih _)

private theorem timeline_append (s : ℕ) (xs ys : List ℕ) : timeline s (xs++ys) =
    ((timeline (timeline s xs).1 ys).1,(timeline s xs).2++(timeline (timeline s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,timeline,ih]

def reclock (f : ℕ→ℕ) : (d s : ℕ)→Nest ℕ d→ℕ×Nest ℕ d
  | 0,s,x => let t := f (s+1+x)
             (t,t-(s+1))
  | d+1,s,w => let v := walkTuple (reclock f d) w.len s w.letters
               (v.1,⟨w.len,v.2⟩)

theorem reclock_mono (f : ℕ→ℕ) (hf : StrictMono f) (d s : ℕ) :
    StrictMono (fun x=>(reclock f d s x).2) := by
  induction d generalizing s with
  | zero =>
    intro x y (h : x<y)
    change f (s+1+x)-(s+1)<f (s+1+y)-(s+1)
    have small : s+1+x≤f (s+1+x) := hf.id_le _
    have bigger := hf (Nat.add_lt_add_left h (s+1))
    omega
  | succ d ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases (Word.lt_iff _ _).mp h with h|⟨h,ht⟩
    · exact (Word.lt_iff _ _).mpr (Or.inl h)
    · change i=j at h
      subst j
      exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,walkTuple_mono _ ih _ _ ht⟩)

private def Good (f : ℕ→ℕ) (s u : ℕ) (xs : List ℕ) :=
  (timeline s xs).1=u ∧ ∀ y∈(timeline s xs).2,y∈range f

private theorem good_append {f : ℕ→ℕ} {s t u : ℕ} {xs ys : List ℕ}
    (l : Good f s t xs) (r : Good f t u ys) : Good f s u (xs++ys) := by
  dsimp only [Good] at *
  rw [timeline_append,l.1]
  exact ⟨r.1,fun y hy=>(List.mem_append.mp hy).elim (l.2 y) (r.2 y)⟩

private theorem tuple_good {A : Type} (f : ℕ→ℕ) (emit : A→List ℕ)
    (next : ℕ→A→ℕ×A) (step : ∀s x,Good f s (next s x).1 (emit (next s x).2))
    (k s : ℕ) (xs : Tuple A k) : Good f s (walkTuple next k s xs).1
      (foldLeaves emit k (walkTuple next k s xs).2) := by
  induction k generalizing s with
  | zero => exact ⟨rfl,fun _ h=>False.elim (List.not_mem_nil h)⟩
  | succ k ih => exact good_append (step s (ofLex xs).1) (ih _ (ofLex xs).2)

theorem supported (f : ℕ→ℕ) (hf : StrictMono f) (d s : ℕ) (x : Nest ℕ d) :
    ∀ y∈(timeline s (leaves d (reclock f d s x).2)).2,y∈range f := by
  suffices all : ∀d s (x : Nest ℕ d),Good f s (reclock f d s x).1 (leaves d (reclock f d s x).2) from
    (all d s x).2
  intro h
  induction h with
  | zero =>
    intro s x
    have low : s+1+x≤f (s+1+x) := hf.id_le _
    have eq : s+1+(f (s+1+x)-(s+1))=f (s+1+x) := by omega
    change Good f s (f (s+1+x)) [f (s+1+x)-(s+1)]
    simp only [Good,timeline,eq,List.mem_singleton]
    exact ⟨trivial,fun y hy=>⟨s+1+x,hy.symm⟩⟩
  | succ d ih =>
    intro s x
    exact tuple_good f (leaves d) (reclock f d) ih x.len s x.letters

private theorem seeded_mono (f : ℕ→ℕ) (hf : StrictMono f) (d : ℕ) :
    StrictMono (fun x : Nest ℕ (d+1)=>(reclock f (d+1) x.len x).2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  rcases (Word.lt_iff _ _).mp h with h|⟨h,ht⟩
  · exact (Word.lt_iff _ _).mpr (Or.inl h)
  · change i=j at h
    subst j
    exact reclock_mono f hf (d+1) i ((Word.lt_iff _ _).mpr (Or.inr ⟨rfl,ht⟩))

def times (x : Nest ℕ 3) := (timeline x.len (leaves 3 x)).2

theorem reservoir (f : ℕ→ℕ) (hf : StrictMono f) :
    ∃ E : Nest ℕ 3→Nest ℕ 3,StrictMono E ∧ ∀x,∀y∈times (E x),y∈range f := by
  let E (x : Nest ℕ 3) := (reclock f 3 x.len x).2
  refine ⟨E,?_,fun x=>supported f hf 3 x.len x⟩
  exact seeded_mono f hf 2

theorem full {C : Type u} [Finite C] (clock : ℕ→ℕ→C) (v : Nest ℕ 3→Vertex)
    (code : Nest ℕ 3→C→Fin 3→Fin 4)
    (coded : ∀ x n k,seen (v x) n=true → (v x).leaf n=some k →
      ∃m∈times x,m<n ∧ n∈times x ∧ ∃j,k=code x (clock m n) j) :
    ∃ S : Set (Nest ℕ 3),typeLT S=rank 3 ∧ ∀x∈S,∀y∈S,¬Adj (v x) (v y) := by
  exact W19ClockGapProjection.full_of_support clock v code (fun x=>{y | y∈times x})
    (fun f hf=>reservoir f hf) coded

end
end W19CumulativeGapProjection
