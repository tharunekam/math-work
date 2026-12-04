/- SPDX-License-Identifier: Apache-2.0
State-threaded realization of finite Schipperus trees at all finite heights.
The local length-then-lex word order and tuple carrier are from the accepted
Erdős 591 proof by @aliuyar1234, OMA commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19OmegaRows
import Mathlib.Data.Nat.Pairing
namespace W19OmegaTrace
open W19OmegaRows Erdos591Proof
noncomputable section

def foldLeaves {A : Type} (emit : A → List ℕ) : (k : ℕ) → Tuple A k → List ℕ
  | 0,_ => []
  | k+1,p => emit (ofLex p).1 ++ foldLeaves emit k (ofLex p).2

def leaves : (n : ℕ) → Nest ℕ n → List ℕ
  | 0,x => [x]
  | n+1,w => foldLeaves (leaves n) w.len w.letters

def walkTuple {X : Type} (next : ℕ → X → ℕ × X) : (k s : ℕ) → Tuple X k → ℕ × Tuple X k
  | 0,s,_ => (s,PUnit.unit)
  | k+1,s,t =>
    let a := next s (ofLex t).1
    let b := walkTuple next k a.1 (ofLex t).2
    (b.1,toLex (a.2,b.2))

/-- Increasing delayed leaf numbers leave all nested word lengths intact.
Each encountered header advances the clock past its own arity. -/
def walk (c : ℕ → ℕ) : (n s : ℕ) → Nest ℕ n → ℕ × Nest ℕ n
  | 0,s,x => (s+x+1,c (s+x+1))
  | n+1,s,w =>
    let q := walkTuple (walk c n) w.len (s+w.len+1) w.letters
    (q.1,⟨w.len,q.2⟩)

theorem walkTuple_mono {X : Type} [LinearOrder X] (next : ℕ → X → ℕ × X)
    (hm : ∀ s, StrictMono (fun x => (next s x).2)) (k s : ℕ) :
    StrictMono (fun t => (walkTuple next k s t).2) := by
  induction k generalizing s with
  | zero => exact fun _ _ h => (lt_irrefl _ h).elim
  | succ k ih =>
    rintro ⟨x,xs⟩ ⟨y,ys⟩ h
    rcases Prod.Lex.lt_iff.mp h with h|⟨h,ht⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl (hm s h))
    · change x=y at h
      subst y
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,ih _ ht⟩)

theorem walk_mono (c : ℕ → ℕ) (hc : StrictMono c) (n s : ℕ) :
    StrictMono (fun x => (walk c n s x).2) := by
  induction n generalizing s with
  | zero => intro x y h; exact hc (Nat.succ_lt_succ (Nat.add_lt_add_left h s))
  | succ n ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases (Word.lt_iff _ _).mp h with h|⟨h,ht⟩
    · exact (Word.lt_iff _ _).mpr (Or.inl h)
    · change i=j at h
      subst j
      exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,walkTuple_mono _ ih _ _ ht⟩)

def Interval (c : ℕ → ℕ) (s t : ℕ) (xs : List ℕ) : Prop :=
  s≤t ∧ xs.Pairwise (· < ·) ∧ ∀ x∈xs, ∃ k, s<k ∧ k≤t ∧ x=c k

theorem interval_append {c : ℕ → ℕ} (hc : StrictMono c) {s t u : ℕ} {xs ys : List ℕ}
    (a : Interval c s t xs) (b : Interval c t u ys) : Interval c s u (xs++ys) := by
  refine ⟨a.1.trans b.1,List.pairwise_append.mpr ⟨a.2.1,b.2.1,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,hi,rfl⟩ := a.2.2 x hx
    obtain ⟨j,hj,_,rfl⟩ := b.2.2 y hy
    exact hc (hi.trans_lt hj)
  · intro x h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,hi,hh,rfl⟩ := a.2.2 x h
      exact ⟨i,hi,hh.trans b.1,rfl⟩
    · obtain ⟨i,hi,hh,rfl⟩ := b.2.2 x h
      exact ⟨i,a.1.trans_lt hi,hh,rfl⟩

theorem tuple_interval {X : Type} (c : ℕ → ℕ) (hc : StrictMono c) (emit : X → List ℕ)
    (next : ℕ → X → ℕ × X) (hn : ∀ s x, Interval c s (next s x).1 (emit (next s x).2))
    (k s : ℕ) (x : Tuple X k) : Interval c s (walkTuple next k s x).1
      (foldLeaves emit k (walkTuple next k s x).2) := by
  induction k generalizing s with
  | zero => exact ⟨le_rfl,.nil,by simp [foldLeaves]⟩
  | succ k ih =>
    exact interval_append hc (hn s (ofLex x).1) (ih _ (ofLex x).2)

theorem walk_interval (c : ℕ → ℕ) (hc : StrictMono c) (n s : ℕ) (x : Nest ℕ n) :
    Interval c s (walk c n s x).1 (leaves n (walk c n s x).2) := by
  induction n generalizing s with
  | zero =>
    refine ⟨by change s≤s+x+1; omega,by simp [leaves,walk],?_⟩
    intro y hy
    have eq : y=c (s+x+1) := List.mem_singleton.mp hy
    exact ⟨s+x+1,by omega,le_rfl,eq⟩
  | succ n ih =>
    have I := tuple_interval c hc (leaves n) (walk c n) ih x.len (s+x.len+1) x.letters
    have hl : s≤s+x.len+1 := by omega
    exact ⟨hl.trans I.1,I.2.1,fun y hy => by
      obtain ⟨k,hk,ht,rfl⟩ := I.2.2 y hy
      exact ⟨k,hl.trans_lt hk,ht,rfl⟩⟩

/-- Every physical branch has a genuine terminal natural at the stated height. -/
def tupleAll {X : Type} (P : X → Prop) : (k : ℕ) → Tuple X k → Prop
  | 0,_ => True
  | k+1,t => P (ofLex t).1 ∧ tupleAll P k (ofLex t).2

def Proper : (n : ℕ) → Nest ℕ n → Prop
  | 0,_ => True
  | n+1,w => 0<w.len ∧ tupleAll (Proper n) w.len w.letters

def singleton (a : ℕ) : (n : ℕ) → Nest ℕ n
  | 0 => a
  | n+1 => ⟨1,toLex (singleton a n,PUnit.unit)⟩

theorem singleton_proper (a n : ℕ) : Proper n (singleton a n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨Nat.zero_lt_one,ih,True.intro⟩

theorem singleton_leaves (a n : ℕ) : leaves n (singleton a n)=[a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change leaves n (singleton a n) ++ [] = [a]
    rw [List.append_nil,ih]

/-- A fixed leading child prevents empty words at every height. -/
def normalize : (n : ℕ) → Nest ℕ n → Nest ℕ n
  | 0,x => x
  | n+1,w =>
    let t := walkTuple (fun s x => (s,normalize n x)) w.len 0 w.letters
    ⟨w.len+1,toLex (singleton 0 n,t.2)⟩

theorem tuple_all_walk {X : Type} (next : ℕ → X → ℕ × X) (P Q : X → Prop)
    (hn : ∀ s x, P x → Q (next s x).2) (n s : ℕ) (x : Tuple X n)
    (hp : tupleAll P n x) : tupleAll Q n (walkTuple next n s x).2 := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact ⟨hn s _ hp.1,ih _ _ hp.2⟩

theorem walk_proper (c : ℕ → ℕ) (n s : ℕ) (x : Nest ℕ n) (h : Proper n x) :
    Proper n (walk c n s x).2 := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact ⟨h.1,tuple_all_walk _ _ _ ih _ _ _ h.2⟩

theorem normalize_proper (n : ℕ) (x : Nest ℕ n) : Proper n (normalize n x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have all (k : ℕ) (p : Tuple (Nest ℕ n) k) : tupleAll (fun _ => True) k p := by
      induction k with
      | zero => trivial
      | succ k hi => exact ⟨True.intro,hi _⟩
    exact ⟨Nat.zero_lt_succ _,singleton_proper _ _,tuple_all_walk _ (fun _ => True) _
      (fun _ z _ => ih z) _ _ _ (all _ _)⟩

theorem normalize_mono (n : ℕ) : StrictMono (normalize n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases (Word.lt_iff _ _).mp h with h|⟨h,ht⟩
    · exact (Word.lt_iff _ _).mpr (Or.inl (Nat.succ_lt_succ h))
    · change i=j at h
      subst j
      exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,Prod.Lex.lt_iff.mpr (Or.inr
        ⟨rfl,walkTuple_mono (fun s x => (s,normalize n x)) (fun _ => ih) _ _ ht⟩)⟩)
end
end W19OmegaTrace
