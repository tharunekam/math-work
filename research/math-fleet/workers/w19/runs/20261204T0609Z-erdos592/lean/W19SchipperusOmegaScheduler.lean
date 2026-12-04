/- SPDX-License-Identifier: Apache-2.0
The split-band and root-label choices are from R. Schipperus, Countable
partition ordinals, archived TeX lines 619–655, 1037–1110, 1817–1824.
The finite stack comparison and concrete mixed-script read are w19 work.
-/
import W19MixedACPhase

namespace W19SchipperusOmegaScheduler
open W19PredictedHeader W19MixedACPhase W19MarkedCuts W19CursorTransfer

/-- At the omega ladder the source's nth positive band contains just n. -/
theorem omega_band {n h : ℕ} (hn : 0<n) : n-1<h ∧ h≤n ↔ h=n := by omega

/-- Each frame is one active successor on a shared branch. Extras are
the retained children beyond the first, common retained child. -/
structure Frame where
  height : ℕ
  ab : ℕ
  ac : ℕ

def roles (x : Frame) : List HeaderReader :=
  List.replicate x.ac .second ++ List.replicate x.ab .first

/-- All the AB heights come from the later m choices in the paper's
2m+1 point allocation, all AC heights from the earlier m choices.
The common final cap is outside both positive split bands. -/
def Bands (h : ℕ→ℕ) (m : ℕ) (x : Frame) : Prop :=
  (0<x.ab → ∃i<m,x.height=h (m+i)) ∧
  (0<x.ac → ∃i<m,x.height=h i)

theorem no_shared_split {h : ℕ→ℕ} (inc : StrictMono h) {m x}
    (ad : Bands h m x) : x.ab=0 ∨ x.ac=0 := by
  by_contra! bad
  obtain ⟨i,_,e⟩ := ad.1 (Nat.pos_of_ne_zero bad.1)
  obtain ⟨j,hj,f⟩ := ad.2 (Nat.pos_of_ne_zero bad.2)
  have clash := inc.injective (f.symm.trans e)
  omega

private theorem allFirst {fs : List Frame} (no : ∀x∈fs,x.ac=0) :
    ∃ n,fs.flatMap roles=List.replicate n .first := by
  induction fs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,hn⟩ := ih (fun y hy=>no y (List.mem_cons_of_mem _ hy))
    exact ⟨x.ab+n,by simp [roles,no x (List.mem_cons_self ..),hn]⟩

/-- Depth-first ascent pops frames from lower to higher ordinal height.
When genuine split heights satisfy the two root bands, the resulting
stack has the exact chronological Phase required by MixedACPhase.advance. -/
theorem branch_phase {h : ℕ→ℕ} (inc : StrictMono h) {m} (fs : List Frame)
    (order : fs.Pairwise (fun a b=>a.height<b.height)) (ad : ∀x∈fs,Bands h m x) :
    Phase (fs.flatMap roles) := by
  induction fs with
  | nil => exact ⟨0,0,rfl⟩
  | cons x xs ih =>
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp order
    have ax := ad x (List.mem_cons_self ..)
    have rest : ∀ y∈xs,Bands h m y := fun y hy=>ad y (List.mem_cons_of_mem _ hy)
    by_cases zero : x.ab=0
    · simpa [roles,zero] using prepend (ih tail rest) x.ac
    · obtain ⟨i,_,hx⟩ := ax.1 (Nat.pos_of_ne_zero zero)
      have ax0 := (no_shared_split inc ax).resolve_left zero
      obtain ⟨n,hn⟩ := allFirst (fs:=xs) (by
        intro y hy
        by_contra nonzero
        obtain ⟨j,hj,ey⟩ := (rest y hy).2 (Nat.pos_of_ne_zero nonzero)
        have strict := above y hy
        rw [hx,ey] at strict
        have := inc.lt_iff_lt.mp strict
        omega)
      exact ⟨0,x.ab+n,by simp [roles,ax0,hn]⟩

/-- The current unconditional mixed quota at a live height-one node
allows two distinct retained children, followed by an unretained third.
This is a genuinely sorted complete physical script. -/
def dense : List Event :=
  [.architect 1,.builder 1,.builder 2,.builder 3,.builder 4,.cut,.builder 5,.cut,.builder 6]

theorem dense_read : (∃x,Reads (sub 1 true) dense x) ∧
    (0::dense.filterMap Event.number).Pairwise (·<·) ∧ dense.count .cut=2 := by
  refine ⟨⟨_,.architect (.builder (.builder (.builder (.builder
    (.cut (.builder (.cut (.builder (.done _)))))))))⟩,by decide,by decide⟩

/-- Assigning this same split to both views contradicts every separated
allocation of source root bands, already with just one level. -/
theorem dense_incompatible (h : ℕ→ℕ) (inc : StrictMono h) (m : ℕ) :
    ¬ Bands h m ⟨1,1,1⟩ := by
  intro ad
  have bad := no_shared_split inc ad
  norm_num at bad

end W19SchipperusOmegaScheduler
