import RamseyNativeThreshold
import RamseyCloneCapacity

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size size_sum size_congr Monochrome nativeGraph native_compl)
open Erdos77Pivot (Cap classicalRamsey_superadditive)

private def asMask {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : Bool :=
  if hi:i<n then decide (⟨i,hi⟩∈s) else false

private theorem mask_card {n : ℕ} (s : Finset (Fin n)) : size n (asMask s)=s.card := by
  rw [size_sum]
  have val (i : Fin n) : (if asMask s i then 1 else 0 : ℕ)=(if i∈s then 1 else 0) := by
    simp [asMask,i.isLt]
  rw [Finset.sum_congr rfl (fun i _ => val i),Finset.sum_boole]
  have eq : (Finset.univ.filter (fun i : Fin n => i∈s))=s := Finset.ext (fun _ => by simp)
  exact congrArg Finset.card eq

private theorem graph_clique {n k : ℕ} {g : Table} {c : Bool} {s : Finset (Fin n)}
    (h : (nativeGraph n g c).IsNClique k s) : Monochrome n g c (asMask s) := by
  intro i hi j hj mi mj
  let u : Fin n:=⟨i,hi⟩
  let v : Fin n:=⟨j,by omega⟩
  have ui:u∈s := by simpa [asMask,hi,u] using mi
  have vi:v∈s := by simpa [asMask,show j<n by omega,v] using mj
  have ne:u≠v := fun e => (Nat.ne_of_gt hj) (congrArg Fin.val e)
  have edge:=(h.isClique ui vi ne).2
  change g (max i j) (min i j)=c at edge
  simpa only [max_eq_left (Nat.le_of_lt hj),min_eq_right (Nat.le_of_lt hj)] using edge

/-- A class of twins of the same color has at most half the old
clique budget in that color. The opposite color retains its old cap.
This uses the actual pinned Ramsey number and arbitrary edge tables. -/
theorem classicalRamsey_clone_class_lt (n t l : ℕ) (G : Table) (p d : Mask) (c : Bool)
    (old : Cap n G (!c) l) (safe : SafeLift n (2*t) G p d c) :
    size n (selection p d c)<SimpleGraph.classicalRamsey (t+1) (l+1) := by
  classical
  let D : Finset (Fin n):=Finset.univ.filter (fun i : Fin n => selection p d c i=true)
  have card : size n (selection p d c)=D.card := by
    simp [D,size_sum,Finset.sum_boole]
  have other:(nativeGraph n G c)ᶜ=nativeGraph n G (!c) := by
    cases c with
    | true => exact native_compl n G
    | false =>
      change (nativeGraph n G false)ᶜ=nativeGraph n G true
      rw [←native_compl n G,compl_compl]
  apply Nat.lt_of_not_ge
  intro large
  rw [card] at large
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card
      (nativeGraph n G c) (t+1) (l+1) D large with ⟨S,sub,h⟩|⟨S,_,h⟩
  · have budget:=(clone_cap_iff_weighted n (2*t+1) G p d c).mp safe (asMask S) (graph_clique h)
    have same:size n (boosted (asMask S) p d c)=size n (asMask S) := by
      apply size_congr
      intro i hi
      cases x:asMask S i with
      | false => simp [boosted,x]
      | true =>
        have mem:(⟨i,hi⟩ : Fin n)∈S:=by simpa [asMask,hi] using x
        have yes:selection p d c i=true:=(Finset.mem_filter.mp (sub mem)).2
        simp [boosted,x,yes]
    rw [same,mask_card,h.card_eq] at budget
    omega
  · rw [other] at h
    have budget:=old (asMask S) (graph_clique h)
    rw [mask_card,h.card_eq] at budget
    omega

/-- Uniform upper bound for all twin extensions, independent of
circulancy, clique saturation, edge symmetry, or maximal old order. -/
theorem classicalRamsey_clone_gain (n t : ℕ) (G : Table) (p d : Mask)
    (red : Cap n G true (2*t)) (blue : Cap n G false (2*t))
    (Rs : SafeLift n (2*t) G p d true) (Bs : SafeLift n (2*t) G p d false) :
    size n p+2≤2*SimpleGraph.classicalRamsey (t+1) (2*t+1) := by
  have left:=classicalRamsey_clone_class_lt n t (2*t) G p d true blue Rs
  have right:=classicalRamsey_clone_class_lt n t (2*t) G p d false red Bs
  have split (j : ℕ) : size j p=size j (selection p d true)+size j (selection p d false) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      cases x:p j <;> cases y:d j <;> simp only [size] <;> simp [selection,x,y] <;> omega
  rw [split n]; omega

/-- At the critical order R(2t+1,2t+1)-1, no choice of twin edge
colors permits cloning every old vertex while raising each cap by one. -/
theorem critical_twin_omission (n t : ℕ) (G : Table) (p d : Mask) (pos : 0<t)
    (critical : SimpleGraph.classicalRamsey (2*t+1) (2*t+1)≤n+1)
    (red : Cap n G true (2*t)) (blue : Cap n G false (2*t))
    (Rs : SafeLift n (2*t) G p d true) (Bs : SafeLift n (2*t) G p d false) :
    size n p<n := by
  have gain:=classicalRamsey_clone_gain n t G p d red blue Rs Bs
  have splice:=classicalRamsey_superadditive t t (2*t) pos pos (by omega)
  rw [show t+t+1=2*t+1 by omega] at splice
  omega

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.classicalRamsey_clone_class_lt
#print axioms Erdos77CloneBarrier.classicalRamsey_clone_gain
#print axioms Erdos77CloneBarrier.critical_twin_omission
