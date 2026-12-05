import EisensteinCrossCounts
import Init.Data.List.Pairwise

namespace Erdos132.EisensteinSparseCounts

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinCrossCounts

def words : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (words m).map (List.cons false) ++ (words m).map (List.cons true)

theorem words_length (m : Nat) : (words m).length=2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [words,ih,Nat.pow_succ] <;> omega

theorem words_entry {m : Nat} {w : List Bool} (mem : w ∈ words m) : w.length=m := by
  induction m generalizing w with
  | zero => simpa [words] using congrArg List.length (by simpa [words] using mem : w=[])
  | succ m ih =>
    change w ∈ (words m).map (List.cons false) ++ (words m).map (List.cons true) at mem
    rcases List.mem_append.mp mem with ha | hb
    · obtain ⟨w',hw,rfl⟩ := List.mem_map.mp ha
      simp [ih hw]
    · obtain ⟨w',hw,rfl⟩ := List.mem_map.mp hb
      simp [ih hw]

theorem words_complete (w : List Bool) : w∈words w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨w,ih,rfl⟩)
    · apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨w,ih,rfl⟩)

private theorem bit_nodup (b : Bool) (xs : List (List Bool)) (nd : xs.Nodup) :
    (xs.map (List.cons b)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih tail⟩
    intro mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have e : y=x := (List.cons.inj eq).2
    exact absent (e ▸ hy)

theorem words_nodup (m : Nat) : (words m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    apply List.nodup_append.mpr
    refine ⟨bit_nodup false _ ih,bit_nodup true _ ih,?_⟩
    intro a ha b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    intro e
    exact Bool.false_ne_true (List.cons.inj e).1

def rowCount (vs : List (List Bool)) (w : List Bool) (L : Int) :=
  (vs.map (fun v => blockCount w v L)).sum

private theorem sum_concentrated {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α) (f : α → Nat) (h : ∀ x∈xs, f x≤if x=p then 2 else 0) :
    (xs.map f).sum ≤ if p∈xs then 2 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have first := h a (by simp)
    have last := ih tail (fun x hx => h x (by simp [hx]))
    by_cases eq : a=p
    · subst a
      simp [absent] at last
      simp at first
      simp
      omega
    · simp [eq] at first
      by_cases inside : p∈xs
      · simp [inside]
        simp [inside] at last
        omega
      · have diff := Ne.symm eq
        simp [inside,diff]
        simp [inside] at last
        omega

theorem rowCount_le_two (m k : Nat) (small : k<m) (L : Int) (nz : L≠0) (g : grade L=k)
    (maximum : GradeMaximum m k L) (w : List Bool) (hw : w.length=m) :
    rowCount (words m) w L≤2 := by
  have lim := sum_concentrated (words m) (words_nodup m) (partner k w) (fun v => blockCount w v L)
    (fun v hv => word_block_bound m k small L nz g maximum w v hw (words_entry hv))
  change ((words m).map (fun v => blockCount w v L)).sum≤2
  split at lim <;> omega

private theorem sum_bounded {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ a∈xs, f a≤2) : (xs.map f).sum≤2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have aa := h a (by simp)
    have bb := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Sum over the ordered binary words and the nine ordered tip pairs. -/
def orientedCount (m : Nat) (L : Int) := ((words m).map (fun w => rowCount (words m) w L)).sum

/-- Every external grade maximum has at most 2^m unordered occurrences in
the 3·2^m-point family. The sum explicitly visits all ordered site pairs. -/
theorem sparse_grade_maximum (m k : Nat) (small : k<m) (L : Int) (nz : L≠0)
    (g : grade L=k) (maximum : GradeMaximum m k L) : orientedCount m L/2≤2^m := by
  have lim := sum_bounded (words m) (fun w => rowCount (words m) w L)
    (fun w hw => rowCount_le_two m k small L nz g maximum w (words_entry hw))
  rw [words_length] at lim
  unfold orientedCount
  omega

end Erdos132.EisensteinSparseCounts

#print axioms Erdos132.EisensteinSparseCounts.sparse_grade_maximum
