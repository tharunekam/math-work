import EisensteinSparseCounts
import Init.Data.List.MinMax

namespace Erdos132.EisensteinSparseWinners

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinCrossCounts Erdos132.EisensteinSparseCounts

def norms (m : Nat) : List Int :=
  (words m).flatMap (fun w => (words m).flatMap (fun v =>
    tipPairs.map (fun p => normSq (encode w p.1) (encode v p.2))))

theorem norm_mem (m : Nat) (w v : List Bool) (hw : w.length=m) (hv : v.length=m)
    (s t : Tip) : normSq (encode w s) (encode v t)∈norms m := by
  have wm : w∈words m := hw ▸ words_complete w
  have vm : v∈words m := hv ▸ words_complete v
  have tp : (s,t)∈tipPairs := by cases s <;> cases t <;> decide
  exact List.mem_flatMap.mpr ⟨w,wm,List.mem_flatMap.mpr ⟨v,vm,List.mem_map.mpr ⟨(s,t),tp,rfl⟩⟩⟩

theorem norm_witness (m : Nat) (L : Int) (occ : L∈norms m) :
    ∃ (w v : List Bool) (s t : Tip), w.length=m ∧ v.length=m ∧ normSq (encode w s) (encode v t)=L := by
  obtain ⟨w,hw,rem⟩ := List.mem_flatMap.mp occ
  obtain ⟨v,hv,edge⟩ := List.mem_flatMap.mp rem
  obtain ⟨p,_,eq⟩ := List.mem_map.mp edge
  exact ⟨w,v,p.1,p.2,words_entry hw,words_entry hv,eq⟩

theorem grade_winner (m k : Nat) (small : k<m) :
    ∃ L : Int, L≠0 ∧ grade L=k ∧ L∈norms m ∧ orientedCount m L/2≤2^m := by
  let U := (norms m).filter (fun n => decide (n≠0 ∧ grade n=k))
  have mem (w v : List Bool) (s t : Tip) (hw : w.length=m) (hv : v.length=m)
      (ne : normSq (encode w s) (encode v t)≠0) (g : grade (normSq (encode w s) (encode v t))=k) :
      normSq (encode w s) (encode v t)∈U :=
    List.mem_filter.mpr ⟨norm_mem m w v hw hv s t,decide_eq_true ⟨ne,g⟩⟩
  obtain ⟨w,v,s,t,hw,hv,ne,g⟩ := exists_grade m k (by omega)
  have ex := List.ne_nil_of_mem (mem w v s t hw hv ne g)
  let L := U.max ex
  obtain ⟨occ,cond⟩ := List.mem_filter.mp (List.max_mem ex : L∈U)
  obtain ⟨nz,gl⟩ := of_decide_eq_true cond
  have top : GradeMaximum m k L := by
    intro a b ha hb i j n gr
    exact List.le_max_of_mem (mem a b i j ha hb n gr)
  exact ⟨L,nz,gl,occ,sparse_grade_maximum m k small L nz gl top⟩

end Erdos132.EisensteinSparseWinners

#print axioms Erdos132.EisensteinSparseWinners.grade_winner
