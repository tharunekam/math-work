/- SPDX-License-Identifier: Apache-2.0
Finite physical witnesses for two simultaneous root projections. A bit address
walks the actual children of a positive binary nested word, and the two other
vertices contain exactly the numerical separating points.
-/
import W19OmegaRootCuts
import W19OmegaSparse
namespace W19OmegaBinaryScene
open W19OmegaRows W19OmegaTrace W19OmegaLadder W19OmegaRootCuts W19OmegaSparse Erdos591Proof Set
noncomputable section

def binary (f : ℕ → ℕ) : (n b : ℕ) → Nest ℕ n
  | 0,b => f b
  | n+1,b => ⟨2,toLex (binary f n b,toLex (binary f n (b+2^n),PUnit.unit))⟩

def child {X : Type} : Word X → Bool → Option X
  | ⟨2,t⟩,false => some (ofLex t).1
  | ⟨2,t⟩,true => some (ofLex (ofLex t).2).1
  | _,_ => none

def follow (i : ℕ) : (n : ℕ) → Nest ℕ n → Option ℕ
  | 0,x => some x
  | n+1,w => (child w (i.testBit n)).bind (follow i n)

theorem follow_binary (f : ℕ → ℕ) (i n b : ℕ) :
    follow i n (binary f n b) = some (f (b+i%2^n)) := by
  induction n generalizing b with
  | zero => simp [follow,binary,Nat.mod_one]
  | succ n ih =>
    have hr := Nat.mod_lt (i/2^n) (by decide : 0<2)
    by_cases hd : (i/2^n)%2=1
    · have bit : i.testBit n=true := by simp [Nat.testBit_eq_decide_div_mod_eq,hd]
      simp only [follow,binary,bit,child,Option.bind_some]
      change follow i n (binary f n (b+2^n))=_
      rw [ih,Nat.mod_pow_succ,hd,Nat.mul_one,Nat.add_right_comm b (2^n),Nat.add_assoc]
    · have hz : (i/2^n)%2=0 := by omega
      have bit : i.testBit n=false := by simp [Nat.testBit_eq_decide_div_mod_eq,hd]
      simp only [follow,binary,bit,child,Option.bind_some]
      change follow i n (binary f n b)=_
      rw [ih,Nat.mod_pow_succ,hz,Nat.mul_zero,Nat.add_zero]

theorem binary_leaves (f : ℕ → ℕ) (n b : ℕ) :
    leaves n (binary f n b)=(List.range' b (2^n)).map f := by
  induction n generalizing b with
  | zero => simp [binary,leaves]
  | succ n ih =>
    change leaves n (binary f n b) ++ (leaves n (binary f n (b+2^n)) ++ []) = _
    rw [List.append_nil,ih,ih,←List.map_append,List.range'_append_1,pow_succ,Nat.mul_two]

theorem binary_proper (f : ℕ → ℕ) (n b : ℕ) : Proper n (binary f n b) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih => exact ⟨by change (0:ℕ)<2; decide,ih _,ih _,True.intro⟩

def pack : (xs : List ℕ) → Tuple ℕ xs.length
  | [] => PUnit.unit
  | a::as => toLex (a,pack as)

theorem unpack (xs : List ℕ) : foldLeaves (leaves 0) xs.length (pack xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

def towerWord (xs : List ℕ) : (n : ℕ) → Nest ℕ (n+1)
  | 0 => ⟨xs.length,pack xs⟩
  | n+1 => one (towerWord xs n)

theorem tower_leaves (xs : List ℕ) (n : ℕ) : leaves (n+1) (towerWord xs n)=xs := by
  induction n with
  | zero => exact unpack xs
  | succ n ih =>
    change leaves (n+1) (towerWord xs n) ++ [] = xs
    rw [List.append_nil,ih]

def support (v : Carrier) : Set ℕ := {i | i∈sequence v}

def main (f : ℕ → ℕ) (n : ℕ) : Carrier := row (n+2) (binary (fun i => f (3*i)) (n+2) 0)

def opponentList (f : ℕ → ℕ) (n : ℕ) (J : Set ℕ) (d : ℕ) : List ℕ := by
  classical
  exact ((List.range (size n)).filter (fun i => decide (Mark J i))).map (fun i => f (3*i+d))

def opponent (f : ℕ → ℕ) (n : ℕ) (J : Set ℕ) (d u : ℕ) : Carrier :=
  row (u+1) (towerWord (opponentList f n J d) u)

theorem main_support (f : ℕ → ℕ) (n : ℕ) : support (main f n)=X f n := by
  ext a
  change a∈leaves (n+2) (binary _ _ 0) ↔ ∃ i<size n, a=f (3*i)
  rw [binary_leaves,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,by simpa only [size,Nat.zero_add] using (List.mem_range'_1.mp hi).2,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa only [size,Nat.zero_add] using hi⟩,rfl⟩

theorem opponent_support (f : ℕ → ℕ) (n : ℕ) (J : Set ℕ) (d u : ℕ)
    (bound : ∀ q∈J,q<n) : support (opponent f n J d u)=Y f J d := by
  classical
  ext a
  change a∈leaves (u+1) (towerWord _ u) ↔ ∃ i, Mark J i ∧ a=f (3*i+d)
  rw [tower_leaves,opponentList,List.mem_map]
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨_,hi⟩,rfl⟩; exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,⟨(Nat.lt_succ_self i).trans (mark_room bound hi),hi⟩,rfl⟩

/-- The two branching profiles are induced on the very same first vertex
of one three-vertex physical scene. A bit addresses an actual left/right
child, indexed from the leaves; bit q is a split at ordinal level q+1. -/
theorem physical_profiles (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) (J K : Set ℕ)
    (hj : ∀ q∈J,q<n) (hk : ∀ q∈K,q<n) :
    ∃ A B C : Carrier,
      height A=n+2 ∧ height B=n+3 ∧ height C=n+4 ∧
      Disjoint (support A) (support B) ∧ Disjoint (support A) (support C) ∧
      Disjoint (support B) (support C) ∧
      (∀ i<size n, follow i (height A) (ofLex A).2=some (f (3*i))) ∧
      (∀ q, Split (fun i => Cut (support A) (support B) (f (3*i))) q ↔ q∈J) ∧
      ∀ q, Split (fun i => Cut (support A) (support C) (f (3*i))) q ↔ q∈K := by
  refine ⟨main f n,opponent f n J 1 (n+2),opponent f n K 2 (n+3),rfl,rfl,rfl,?_⟩
  rw [main_support,opponent_support _ _ _ _ _ hj,opponent_support _ _ _ _ _ hk]
  obtain ⟨ab,ac,bc,_,_,sb,sc⟩ := two_profiles hf n J K hj hk
  refine ⟨ab,ac,bc,?_,sb,sc⟩
  intro i hi
  change follow i (n+2) (binary _ _ 0)=_
  change i<2^(n+2) at hi
  rw [follow_binary,Nat.mod_eq_of_lt hi,Nat.zero_add]
end
end W19OmegaBinaryScene
