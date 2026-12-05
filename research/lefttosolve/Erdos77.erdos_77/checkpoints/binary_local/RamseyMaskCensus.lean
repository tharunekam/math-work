prelude
import RamseyCriticalDensity
import Init.Data.List.Pairwise
import Init.Data.List.Lemmas

namespace Erdos77MaskCensus

open Erdos77Binary (Cube)
open Erdos77ExtensionRows (Mask size wordRow ofRow ofRow_entries size_congr)

/-- The ordinary binomial coefficient, given by Pascal's recursion. -/
def choose : Nat → Nat → Nat
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 => choose n (k+1)+choose n k

private theorem choose_zero (n : Nat) : choose n 0=1 := by cases n <;> rfl

private theorem choose_step (n k : Nat) : choose n k≤choose (n+1) k := by
  cases k with
  | zero => rw [choose_zero,choose_zero]; exact Nat.le_refl _
  | succ k => rw [choose]; omega

theorem choose_blocks (m n a b : Nat) :
    choose m a*choose n b≤choose (m+n) (a+b) := by
  induction m generalizing a with
  | zero => cases a <;> simp [choose]
  | succ m ih =>
    cases a with
    | zero =>
      simpa only [choose_zero,Nat.one_mul,Nat.zero_add,Nat.succ_add] using
        Nat.le_trans (show choose n b≤choose (m+n) b by simpa only [choose_zero,Nat.one_mul,Nat.zero_add] using ih 0)
          (choose_step (m+n) b)
    | succ a =>
      rw [choose,Nat.add_mul,Nat.succ_add,Nat.succ_add,choose]
      exact Nat.add_le_add (by simpa only [Nat.succ_add] using ih (a+1)) (ih a)

theorem nine_blocks (t : Nat) : 2^(6*t)≤choose (9*t+1) (6*t+1) := by
  have base (j : Nat) : 2^(6*j)≤choose (9*j) (6*j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      have step:=choose_blocks (9*j) 9 (6*j) 6
      have multiply:=Nat.mul_le_mul ih (by decide : 2^6≤choose 9 6)
      simpa only [Nat.mul_succ,Nat.pow_add] using Nat.le_trans multiply step
  have extra:=choose_blocks (9*t) 1 (6*t) 1
  have one : choose 1 1=1 := rfl
  rw [one,Nat.mul_one] at extra
  exact Nat.le_trans (base t) extra

private theorem choose_mono {i j : Nat} (le:i≤j) (k : Nat) : choose i k≤choose j k := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (choose_step _ _)

def words : (n : Nat) → Mask → Nat → List (Cube n)
  | 0,_,k => if k=0 then [()] else []
  | n+1,p,0 => (words n p 0).map (fun x => (false,x))
  | n+1,p,k+1 =>
    (words n p (k+1)).map (fun x => (false,x))++
      (if p n then (words n p k).map (fun x => (true,x)) else [])

theorem words_length (n : Nat) (p : Mask) (k : Nat) : (words n p k).length=choose (size n p) k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    let side (b : Bool) (j : Nat) : List (Bool × Cube n):=(words n p j).map (fun x => (b,x))
    have len (b : Bool) (j : Nat) : (side b j).length=choose (size n p) j :=
      (List.length_map (fun x : Cube n => (b,x))).trans (ih j)
    cases k with
    | zero =>
      change (side false 0).length=choose (size (n+1) p) 0
      rw [len,choose_zero,choose_zero]
    | succ k =>
      change (side false (k+1) ++ (if p n then side true k else [])).length=_
      rw [List.length_append,len]
      cases h:p n
      · simp [h,size]
      · simp [h,size,len,choose]

private theorem prefix_nodup {α : Type} (b : Bool) (L : List α) (h:L.Nodup) :
    (L.map (fun x => (b,x))).Nodup :=
  List.pairwise_map.mpr (h.imp (fun ne eq => ne (congrArg Prod.snd eq)))

theorem words_nodup (n : Nat) (p : Mask) (k : Nat) : (words n p k).Nodup := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      apply List.nodup_cons.mpr
      constructor
      · intro impossible; cases impossible
      · exact List.Pairwise.nil
    | succ k => exact List.Pairwise.nil
  | succ n ih =>
    cases k with
    | zero => exact prefix_nodup false _ (ih 0)
    | succ k =>
      cases h:p n with
      | false =>
        simp only [words,h,Bool.false_eq_true,if_false,List.append_nil]
        exact prefix_nodup false _ (ih (k+1))
      | true =>
        simp only [words,h,if_true]
        apply List.nodup_append.mpr
        refine ⟨prefix_nodup false _ (ih (k+1)),prefix_nodup true _ (ih k),?_⟩
        intro x hx y hy eq
        obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
        obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
        exact Bool.noConfusion (congrArg Prod.fst eq)

private theorem extend_size (n : Nat) (b : Bool) (x : Cube n) :
    size (n+1) (wordRow (n+1) (b,x))=size n (wordRow n x)+(if b then 1 else 0) := by
  have same : size n (wordRow (n+1) (b,x))=size n (wordRow n x) := by
    apply size_congr; intro i hi; simp [wordRow,Nat.ne_of_lt hi]
  rw [size,same]
  simp only [wordRow,if_true]

theorem words_correct (n : Nat) (p : Mask) (k : Nat) (x : Cube n) (mem:x∈words n p k) :
    size n (wordRow n x)=k ∧ ∀i,i<n → wordRow n x i=true → p i=true := by
  induction n generalizing k with
  | zero =>
    cases k
    · exact ⟨rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    · simp [words] at mem
  | succ n ih =>
    have append (b : Bool) (y : Cube n) (a : Nat) (old:y∈words n p a) (permitted:b=true → p n=true) :
        size (n+1) (wordRow (n+1) (b,y))=a+(if b then 1 else 0) ∧
          ∀i,i<n+1 → wordRow (n+1) (b,y) i=true → p i=true := by
      obtain ⟨sz,sub⟩:=ih a y old
      refine ⟨by rw [extend_size,sz],?_⟩
      intro i hi active
      by_cases top:i=n
      · subst i; exact permitted (by simpa [wordRow] using active)
      · exact sub i (by omega) (by simpa [wordRow,top] using active)
    cases k with
    | zero =>
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp mem
      exact append false y 0 hy (fun h => (Bool.noConfusion h))
    | succ k =>
      rcases List.mem_append.mp mem with off|on
      · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp off
        exact append false y (k+1) hy (fun h => (Bool.noConfusion h))
      · cases h:p n with
        | false =>
          rw [if_neg (by simp [h])] at on
          cases on
        | true =>
          simp only [h,if_true] at on
          obtain ⟨y,hy,rfl⟩:=List.mem_map.mp on
          exact append true y k hy (fun _ => h)

/-- Canonical list of all k-subsets of the support represented as vertex masks. -/
def subMasks (n : Nat) (p : Mask) (k : Nat) : List Mask := (words n p k).map (wordRow n)

theorem subMasks_nodup (n : Nat) (p : Mask) (k : Nat) : (subMasks n p k).Nodup := by
  apply List.pairwise_map.mpr
  apply (words_nodup n p k).imp
  intro x y ne eq
  have z:=congrArg (ofRow n) eq
  exact ne (by simpa only [ofRow_entries] using z)

theorem subMasks_correct (n : Nat) (p : Mask) (k : Nat) :
    ∀s∈subMasks n p k,size n s=k ∧ ∀i,i<n → s i=true → p i=true := by
  intro s mem
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp mem
  exact words_correct n p k x hx

theorem many_subMasks (n t : Nat) (p : Mask) (enough:9*t+1≤size n p) :
    2^(6*t)≤(subMasks n p (6*t+1)).length := by
  rw [subMasks,List.length_map,words_length]
  exact Nat.le_trans (nine_blocks t) (choose_mono enough _)

end Erdos77MaskCensus

#print axioms Erdos77MaskCensus.choose_blocks
#print axioms Erdos77MaskCensus.nine_blocks
#print axioms Erdos77MaskCensus.words_length
#print axioms Erdos77MaskCensus.words_nodup
#print axioms Erdos77MaskCensus.words_correct
#print axioms Erdos77MaskCensus.subMasks_nodup
#print axioms Erdos77MaskCensus.subMasks_correct
#print axioms Erdos77MaskCensus.many_subMasks
