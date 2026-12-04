/-
The disclosed root quota counts occupied immediate children, whereas lower
adjacent LCA gaps count the extra cut leaves inside those children. This
module proves their exact sum in the actual control trace at any depth.
-/
import W19ShapeCodec
namespace W19ObservedQuota
open W19CursorTransfer W19MarkedCuts W19ControlShape W19ShapeCodec

def numLeaves : (d : ℕ) → Shape d → ℕ
  | 0,_ => 1
  | d+1,xs => (xs.map (numLeaves d)).sum

private theorem joinMem (h : ℕ) (xs : List (List ℕ)) (v : ℕ) (hv : v ∈ joinHeights h xs) :
    v = h ∨ ∃ t ∈ xs, v ∈ t := by
  induction xs with
  | nil => exact (List.not_mem_nil hv).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact .inr ⟨x,List.mem_cons_self,hv⟩
    | cons y ys =>
      change v ∈ x ++ h :: joinHeights h (y::ys) at hv
      rcases List.mem_append.mp hv with ha|ha
      · exact .inr ⟨x,List.mem_cons_self,ha⟩
      · rcases List.mem_cons.mp ha with he|he
        · exact .inl he
        · rcases ih he with e|⟨t,ht,htv⟩
          · exact .inl e
          · exact .inr ⟨t,List.mem_cons_of_mem _ ht,htv⟩

theorem gapBounds (d : ℕ) (sh : Shape d) (v : ℕ) (hv : v ∈ gaps d sh) :
    0 < v ∧ v ≤ d := by
  induction d generalizing v with
  | zero => exact (List.not_mem_nil hv).elim
  | succ d ih =>
    rcases joinMem (d+1) (sh.map (gaps d)) v hv with rfl|⟨t,ht,hv⟩
    · omega
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨lo,hi⟩ := ih u v hv
      omega

private theorem joinSize (h : ℕ) (xs : List (List ℕ)) (ne : xs ≠ []) :
    (joinHeights h xs).length + 1 = (xs.map (fun s => s.length+1)).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [joinHeights]
    | cons y ys =>
      have ht := ih (by simp)
      change (x ++ h :: joinHeights h (y::ys)).length + 1 = _
      simp only [List.length_append,List.length_cons,List.map_cons,List.sum_cons] at ht ⊢
      omega

theorem gapSize (d : ℕ) (sh : Shape d) (good : NonemptyNodes d sh) :
    (gaps d sh).length + 1 = numLeaves d sh := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change List (Shape d) at sh
    change (joinHeights (d+1) (sh.map (gaps d))).length + 1 = _
    rw [joinSize _ _ (by intro h; exact good.1 (List.map_eq_nil_iff.mp h))]
    simp only [List.map_map,Function.comp_def,numLeaves]
    apply congrArg List.sum
    exact List.map_congr_left (fun t ht => ih t (good.2 t ht))

private theorem lowerJoin (h : ℕ) (xs : List (List ℕ))
    (under : ∀ t ∈ xs, ∀ v ∈ t, v < h) :
    ((joinHeights h xs).filter (fun j => decide (j<h))).length = (xs.map List.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ex : x.filter (fun j => decide (j<h)) = x :=
      List.filter_eq_self.mpr (fun v hv => decide_eq_true (under x List.mem_cons_self v hv))
    cases xs with
    | nil => simp [joinHeights,ex]
    | cons y ys =>
      have ht := ih (fun t hv => under t (List.mem_cons_of_mem _ hv))
      change ((x ++ h :: joinHeights h (y::ys)).filter _).length = _
      simp [List.filter_append,ex,ht] 

private theorem sumPlusOne (xs : List ℕ) : (xs.map (·+1)).sum = xs.length + xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega

private theorem codeCuts (d : ℕ) (sh : Shape d) : (code d sh).count .cut = numLeaves d sh := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change List (Shape d) at sh
    change (Event.architect (sh.length-1) :: sh.flatMap (code d)).count .cut = _
    simp only [List.count_cons,reduceCtorEq,beq_iff_eq,if_false,Nat.add_zero,
      List.count_flatMap,Function.comp_def,ih,numLeaves]

private theorem filterCuts (s : List Event) : (s.filter keepControl).count .cut = s.count .cut := by
  induction s with
  | nil => rfl
  | cons e s ih => cases e <;> simp [List.filter_cons,keepControl,ih]

/-- At height d+1, the raw marked-child quota plus the number of *strictly*
lower adjacent gaps equals the full right cut count, including the empty
root case (quota zero, no gaps, no cuts). No uniform count bound is used. -/
theorem actualRootQuota (d : ℕ) {s : List Event} {x : Value (d+1)}
    (hr : Reads (root d) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ sh : List (Shape d), (∀ t ∈ sh, NonemptyNodes d t) ∧
      rootGaps d (s.filterMap countEvent) = some (gaps (d+1) sh) ∧
      s.filter keepControl = .architect sh.length :: sh.flatMap (code d) ∧
      s.count .cut = sh.length + ((gaps (d+1) sh).filter (fun j => decide (j < d+1))).length := by
  obtain ⟨sh,g,det,raw⟩ := rootGaps_correct d hr hs
  refine ⟨sh,g,det,raw,?_⟩
  have hc := congrArg (List.count Event.cut) raw
  rw [filterCuts] at hc
  have countEq : s.count .cut = (sh.map (numLeaves d)).sum := by
    simpa only [List.count_cons,reduceCtorEq,beq_iff_eq,if_false,Nat.add_zero,
      List.count_flatMap,Function.comp_def,codeCuts] using hc
  have allSmall : ∀ t ∈ sh.map (gaps d), ∀ v ∈ t, v < d+1 := by
    intro t ht v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    exact Nat.lt_succ_of_le (gapBounds d u v hv).2
  change _ = sh.length + ((joinHeights (d+1) (sh.map (gaps d))).filter _).length
  rw [countEq,lowerJoin _ _ allSmall]
  simp only [List.map_map,Function.comp_def]
  have eq := List.map_congr_left (l:=sh) (fun t ht => (gapSize d t (g t ht)).symm)
  rw [eq]
  simpa only [List.map_map,Function.comp_def,List.length_map] using sumPlusOne (sh.map (fun t => (gaps d t).length))

end W19ObservedQuota
