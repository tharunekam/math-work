prelude
import FiniteSidonCertificate
import Init.Data.Nat.Bitwise.Lemmas

namespace DenseSidon.FiniteCertificate
open DenseSidon.Greedy

structure BitState where
  points : Nat
  sums : Nat
  valid : Bool

def singleBit (x : Nat) : Nat := 1 <<< x

def insertState (x : Nat) (old : BitState) : BitState :=
  let points := old.points ||| singleBit x
  let row := points <<< x
  ⟨points, row ||| old.sums,
    old.valid && (!old.points.testBit x && decide ((row &&& old.sums)=0))⟩

def scan : List Nat → BitState
  | [] => ⟨0,0,true⟩
  | x::xs => insertState x (scan xs)

private theorem single_member (x : Nat) : (singleBit x).testBit x=true := by
  simpa only [singleBit,Nat.shiftLeft_eq,Nat.one_mul] using (Nat.testBit_two_pow_self (n:=x))

private theorem row_member (bits x y : Nat) (hy : bits.testBit y=true) :
    (bits <<< x).testBit (x+y)=true := by
  rw [Nat.testBit_shiftLeft]
  have le : x≤x+y := by omega
  have eq : x+y-x=y := by omega
  simp [le,eq,hy]

private theorem disjoint_bits {a b t : Nat} (zero : (a &&& b)=0)
    (ha : a.testBit t=true) (hb : b.testBit t=true) : False := by
  have both : (a &&& b).testBit t=true := by simp only [Nat.testBit_and,ha,hb,Bool.true_and]
  rw [zero,Nat.zero_testBit] at both
  cases both

private def Sound (xs : List Nat) (s : BitState) : Prop :=
  (∀ x, x∈xs → s.points.testBit x=true) ∧
  (∀ t, t∈pairSums xs → s.sums.testBit t=true) ∧
  (s.valid=true → xs.Nodup ∧ (pairSums xs).Nodup)

private theorem scan_sound (xs : List Nat) : Sound xs (scan xs) := by
  induction xs with
  | nil =>
    exact ⟨fun _ hm => nomatch hm,fun _ hm => nomatch hm,fun _ => ⟨List.nodup_nil,List.nodup_nil⟩⟩
  | cons x xs ih =>
    let old := scan xs
    let pts := old.points ||| singleBit x
    let row := pts <<< x
    obtain ⟨oldPoints,oldSums,oldValid⟩ := ih
    have points {y : Nat} (hy : y∈x::xs) : pts.testBit y=true := by
      change (old.points ||| singleBit x).testBit y=true
      rw [Nat.testBit_or]
      cases List.mem_cons.mp hy with
      | inl e => subst y; simp [single_member]
      | inr h =>
        have v : old.points.testBit y=true := oldPoints y h
        simp [v]
    have newRow {t : Nat} (ht : t∈(x::xs).map (fun y => x+y)) : row.testBit t=true := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
      exact row_member pts x y (points hy)
    constructor
    · intro y hy
      exact points hy
    constructor
    · intro t ht
      change (row ||| old.sums).testBit t=true
      rw [Nat.testBit_or]
      cases List.mem_append.mp ht with
      | inl h => simp [newRow h]
      | inr h =>
        have v : old.sums.testBit t=true := oldSums t h
        simp [v]
    · intro h
      have test : (old.valid && (!old.points.testBit x && decide ((row &&& old.sums)=0)))=true := h
      obtain ⟨previous,localTests⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨fresh,disjoint⟩ := Bool.and_eq_true_iff.mp localTests
      obtain ⟨unique,uniqueSums⟩ := oldValid previous
      have distinct : (x::xs).Nodup := by
        refine List.nodup_cons.mpr ⟨?_,unique⟩
        intro hx
        have present : old.points.testBit x=true := oldPoints x hx
        simp [present] at fresh
      refine ⟨distinct,List.nodup_append.mpr ⟨?_,uniqueSums,?_⟩⟩
      · exact List.Pairwise.map (fun y => x+y) (fun _ _ ne eq => ne (Nat.add_left_cancel eq)) distinct
      · intro u hu v hv e
        subst v
        exact disjoint_bits (of_decide_eq_true disjoint) (newRow hu) (oldSums _ hv)

theorem sidon_of_bit_scan (xs : List Nat) (good : (scan xs).valid=true) :
    Sidon (fun x => x∈xs) :=
  sidon_of_pairSums (((scan_sound xs).2.2 good).2)

end DenseSidon.FiniteCertificate
#print axioms DenseSidon.FiniteCertificate.sidon_of_bit_scan
