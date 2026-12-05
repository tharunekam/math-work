import PrimePartialBase

/-! A directed cycle of the full fiber classes supplies distinct donor classes
and distinct unordered class edges for simultaneous apex insertions. -/
namespace Ramsey552.ApexPorts
open EdgePentagons PrimeFiber PrimeFiberOrders

def successor {t : Nat} (i : Fin t) : Fin t :=
  if inside : i.val+1<t then ⟨i.val+1,inside⟩ else ⟨0,by have := i.isLt;omega⟩

theorem successor_inj {t : Nat} (i j : Fin t) (eq : successor i=successor j) : i=j := by
  have h := congrArg Fin.val eq
  apply Fin.ext
  unfold successor at h
  split at h <;> split at h <;> dsimp at h <;> have := i.isLt <;> have := j.isLt <;> omega

theorem no_reverse {t : Nat} (three : 3≤t) (i j : Fin t)
    (e : i=successor j) : successor i≠j := by
  intro back
  have a := congrArg Fin.val e
  have b := congrArg Fin.val back
  unfold successor at a b
  split at a <;> split at b <;> dsimp at a b <;> have := i.isLt <;> have := j.isLt <;> omega

theorem adjacent {k t : Nat} (two : 2≤k) (i : Fin t) :
    ClassAdj (k:=k) i (successor i) := by
  refine ⟨⟨0,by omega⟩,?_⟩
  have half : 0<k/2 := by omega
  simp only [CyclicRuler.Shift,offset,half,ite_true,Nat.zero_add]
  unfold successor
  split
  · left;rfl
  · right; dsimp;have := i.isLt;omega

def label {r t : Nat} (cap : r≤t) (s : Fin r) : Fin t :=
  ⟨s.val,Nat.lt_of_lt_of_le s.isLt cap⟩

def donor {r t k p : Nat} (cap : r≤t) (chosen : Fin t→Fin k→Fin p) (a : Fin r×Fin k) :
    Vertex t p := (successor (label cap a.1),chosen (successor (label cap a.1)) a.2)

def source {r t k p : Nat} (cap : r≤t) (pos : 0<p) (chosen : Fin t→Fin k→Fin p)
    (a : Fin r×Fin k) : Vertex t p := neighbor pos (donor cap chosen a) (label cap a.1)

theorem donor_inj {r t k p : Nat} (cap : r≤t) (chosen : Fin t→Fin k→Fin p)
    (inj : ∀ s i j,chosen s i=chosen s j → i=j)
    (a b : Fin r×Fin k) (eq : donor cap chosen a=donor cap chosen b) : a=b := by
  have first := successor_inj _ _ (congrArg Prod.fst eq)
  have same : a.1=b.1 := Fin.ext (congrArg (fun j : Fin t => j.val) first)
  have snd := congrArg Prod.snd eq
  change chosen (successor (label cap a.1)) a.2=chosen (successor (label cap b.1)) b.2 at snd
  rw [same] at snd
  exact Prod.ext same (inj _ _ _ snd)

theorem source_inj {r t k p : Nat} (cap : r≤t) (pos : 0<p) (chosen : Fin t→Fin k→Fin p)
    (inj : ∀ s i j,chosen s i=chosen s j → i=j)
    (a b : Fin r×Fin k) (eq : source cap pos chosen a=source cap pos chosen b) : a=b := by
  have first : label cap a.1=label cap b.1 := congrArg Prod.fst eq
  have one := neighbor_block pos (donor cap chosen a) (label cap a.1)
  have other := neighbor_block pos (donor cap chosen b) (label cap b.1)
  change Block (donor cap chosen a) (source cap pos chosen a) at one
  rw [eq] at one
  exact donor_inj cap chosen inj _ _ (one_in_class (congrArg successor first) one other)

theorem no_back {r t k p : Nat} (cap : r≤t) (three : 3≤t) (pos : 0<p)
    (chosen : Fin t→Fin k→Fin p) (a b : Fin r×Fin k)
    (equal : source cap pos chosen a=donor cap chosen b) : donor cap chosen a≠source cap pos chosen b := by
  intro reverse
  exact no_reverse three (label cap a.1) (label cap b.1) (congrArg Prod.fst equal) (congrArg Prod.fst reverse)

#print axioms adjacent
#print axioms donor_inj
#print axioms source_inj
#print axioms no_back
end Ramsey552.ApexPorts
