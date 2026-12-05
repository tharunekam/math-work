import Rows59
import HostDeletion

/-! Exchange finite integer sums for natural-valued sums over labels sorted
by their cycle lengths, and match the checker's distinguished diagonal. -/
namespace Ramsey552.ListQuotient59
open CutIncidence HostDeletion Rows59

def labels {h : Nat} (len : Fin h→Nat) := (List.finRange h).mergeSort (fun i j=>decide (len j≤len i))

theorem nodup {h : Nat} (len : Fin h→Nat) : (labels len).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange h)

private theorem sum_perm {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum=ys.sum := by
  induction perm with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap => simp;omega
  | trans _ _ p q => exact p.trans q

private theorem total_map (n : Nat) (f : Nat→Nat) :
    total n (fun i=>(f i:Int))=(((List.range n).map f).sum:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih,List.range_succ,List.sum_append]

theorem sorted_sum {h : Nat} (len f : Fin h→Nat) :
    sumF (fun i=>(f i:Int))=(((labels len).map f).sum:Int) := by
  let g (i : Nat) := if hi:i<h then f ⟨i,hi⟩ else 0
  have same : ((List.finRange h).map f)=(List.range h).map g := by
    apply List.ext_getElem (by simp)
    intro i hi hj;have bound:i<h := by simpa using hi
    simp [g,bound]
  have perm := sum_perm ((List.mergeSort_perm (List.finRange h) (fun i j=>decide (len j≤len i))).map f)
  change ((labels len).map f).sum=((List.finRange h).map f).sum at perm
  rw [perm,same,←total_map]
  unfold sumF
  congr 1;funext i;by_cases hi:i<h <;> simp [g,hi]

private theorem make_part (xs : List Nat) (hi : Nat) (low : ∀a∈xs,3≤a) (upper : ∀a∈xs,a≤hi)
    (sorted : xs.Pairwise (fun a b=>b≤a)) : Part xs.sum hi xs := by
  induction xs generalizing hi with
  | nil => exact .nil hi
  | cons a rest ih =>
    have pair := List.pairwise_cons.mp sorted
    exact .cons (low a (by simp)) (upper a (by simp))
      (ih a (fun b mem=>low b (by simp [mem])) pair.1 pair.2)

private theorem member_le {a : Nat} {xs : List Nat} (mem : a∈xs) : a≤xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons b xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · simp
    · have e:=ih m;simp;omega

theorem sorted_part {h : Nat} (len : Fin h→Nat) (lower : ∀i,3≤len i)
    (total59 : sumF (fun i=>(len i:Int))=59) : Part 59 59 ((labels len).map len) := by
  let order := fun i j=>decide (len j≤len i)
  have trans (a b c : Fin h) : order a b=true→order b c=true→order a c=true := by simp [order];omega
  have full (a b : Fin h) : (order a b || order b a)=true := by simp [order];omega
  have sort := List.pairwise_mergeSort trans full (List.finRange h)
  change (labels len).Pairwise (fun i j=>decide (len j≤len i)=true) at sort
  have decreasing : ((labels len).map len).Pairwise (fun a b=>b≤a) :=
    List.pairwise_map.mpr (by simpa using sort)
  have eq := sorted_sum len len
  have mass : ((labels len).map len).sum=59 := by omega
  have done := make_part ((labels len).map len) 59 (fun a m=>by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp m;exact lower j) (fun a m=>by have le:=member_le m;omega) decreasing
  rwa [mass] at done

theorem marks {h : Nat} (len : Fin h→Nat) (ls : List (Fin h)) (nd : ls.Nodup)
    (u : Nat) (bound : u<ls.length) : mark (ls.map len) u=
      ls.map (fun j=>(len j,decide (ls[u]=j))) := by
  apply List.ext_getElem (by simp [mark])
  intro v hv hv'
  have valid : v<ls.length := by simpa only [List.length_map] using hv'
  simp only [mark,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  by_cases eq : v=u
  · subst v;simp
  · have distinct : ls[u]≠ls[v] := fun z=>eq ((List.getElem_inj nd).mp z).symm
    simp [distinct,eq]

#print axioms sorted_part
#print axioms marks
end Ramsey552.ListQuotient59
