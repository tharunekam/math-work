/- SPDX-License-Identifier: Apache-2.0
Decode a positive physical record table from the ordered height-three
crossings. A leading root marker distinguishes no leaf from one leaf.
-/
import W19PrunedGaps
namespace W19GapTableDecoder
open W19MaskedOwnerTree W19PrunedGaps W19PhysicalRecordTable

def blockWord (h : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => h :: List.replicate n 1

def groupWord : List ℕ → List ℕ
  | [] => []
  | n::ns => blockWord 3 n ++ ns.flatMap (blockWord 2)

def fullWord (t : Table) := t.flatMap groupWord

private theorem blockScan (n k : ℕ) : scan k (bareBlock (n+1)) =
    (max k 1 :: List.replicate n 1,0) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change (max k 1 :: (scan 0 (bareBlock (n+1))).1,(scan 0 (bareBlock (n+1))).2)=_
    rw [ih]
    rfl

private theorem joinScan (k : ℕ) (xs ys : List Signal) :
    scan k (xs++ys)=
      let x := scan k xs; let y := scan x.2 ys; (x.1++y.1,y.2) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | boundary => exact ih _
    | leaf b => cases b with
      | false => exact ih _
      | true => simp [scan,ih]

private theorem trailing (ns : List ℕ) (pos : ∀ n∈ns,0<n) :
    scan 0 (branch 2 bareBlock ns)=(ns.flatMap (blockWord 2),0) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have positive := pos n List.mem_cons_self
    cases n with
    | zero => contradiction
    | succ k =>
      change scan 2 (bareBlock (k+1) ++ branch 2 bareBlock ns)=_
      simp only [joinScan,blockScan,ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))]
      rfl

private theorem groupScan (g : List ℕ) (ne : g≠[]) (pos : ∀ n∈g,0<n) :
    scan 3 (bareGroup g)=(groupWord g,0) := by
  obtain ⟨n,ns,rfl⟩ := List.exists_cons_of_ne_nil ne
  have h := pos n List.mem_cons_self
  cases n with
  | zero => contradiction
  | succ n =>
    change scan 3 (bareBlock (n+1)++branch 2 bareBlock ns)=_
    simp only [joinScan,blockScan,trailing ns (fun j hj => pos j (List.mem_cons_of_mem _ hj))]
    rfl

theorem scanWord (t : Table) (good : Positive t) :
    scan 0 (bareTree t)=(fullWord t,0) := by
  induction t with
  | nil => rfl
  | cons g gs ih =>
    change scan 3 (bareGroup g++bareTree gs)=_
    simp only [joinScan,groupScan g (good g List.mem_cons_self).1 (good g List.mem_cons_self).2,
      ih (fun x hx => good x (List.mem_cons_of_mem _ hx))]
    rfl

/-- Accumulate the groups and blocks in reverse order. Crossing heights
three, two and one start a group, start a block, and extend a block. -/
def push (t : Table) (h : ℕ) : Table :=
  match h,t with
  | 3,t => [1]::t
  | 2,g::gs => (1::g)::gs
  | 1,(n::ns)::gs => ((n+1)::ns)::gs
  | _,t => t

def decode (word : List ℕ) : Table :=
  ((word.foldl push []).map List.reverse).reverse

private theorem ones (n k : ℕ) (g : List ℕ) (t : Table) :
    (List.replicate n 1).foldl push ((k::g)::t)=((k+n)::g)::t := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change (List.replicate n 1).foldl push (((k+1)::g)::t)=_
    rw [ih]
    simp [Nat.add_right_comm]
    omega

private theorem blocks (ns : List ℕ) (pos : ∀ n∈ns,0<n) (g : List ℕ) (gs : Table) :
    (ns.flatMap (blockWord 2)).foldl push (g::gs)=(ns.reverse++g)::gs := by
  induction ns generalizing g with
  | nil => rfl
  | cons n ns ih =>
    have h := pos n List.mem_cons_self
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.flatMap_cons,List.foldl_append]
      change (ns.flatMap (blockWord 2)).foldl push ((List.replicate n 1).foldl push ((1::g)::gs))=_
      rw [ones,ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))]
      simp [Nat.add_comm,List.append_assoc]

private theorem groupFold (g : List ℕ) (ne : g≠[]) (pos : ∀ n∈g,0<n) (prev : Table) :
    (groupWord g).foldl push prev=g.reverse::prev := by
  obtain ⟨n,ns,rfl⟩ := List.exists_cons_of_ne_nil ne
  have h := pos n List.mem_cons_self
  cases n with
  | zero => contradiction
  | succ n =>
    rw [groupWord,List.foldl_append]
    change (ns.flatMap (blockWord 2)).foldl push ((List.replicate n 1).foldl push ((1::[])::prev))=_
    rw [ones,blocks ns (fun j hj => pos j (List.mem_cons_of_mem _ hj))]
    simp [Nat.add_comm]

private theorem tableFold (t : Table) (good : Positive t) (prev : Table) :
    (fullWord t).foldl push prev=t.reverse.map List.reverse++prev := by
  induction t generalizing prev with
  | nil => rfl
  | cons g gs ih =>
    change (groupWord g++fullWord gs).foldl push prev=_
    rw [List.foldl_append,groupFold g (good g List.mem_cons_self).1 (good g List.mem_cons_self).2,
      ih (fun x hx => good x (List.mem_cons_of_mem _ hx))]
    simp [List.append_assoc]

theorem decodeWord (t : Table) (good : Positive t) : decode (fullWord t)=t := by
  simp [decode,tableFold t good,List.map_map]

theorem starts (t : Table) (good : Positive t) (ne : t≠[]) : ∃ gaps, fullWord t=3::gaps := by
  obtain ⟨g,gs,rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨non,pos⟩ := good g List.mem_cons_self
  obtain ⟨n,ns,rfl⟩ := List.exists_cons_of_ne_nil non
  have h := pos n List.mem_cons_self
  cases n with
  | zero => contradiction
  | succ n => exact ⟨_,rfl⟩

/-- The Boolean records whether a first leaf exists; the list contains
only gaps between consecutive selected leaves. -/
def profile (w : List ℕ) : Bool × List ℕ := (!w.isEmpty,w.tail)

def restore (p : Bool × List ℕ) : List ℕ := if p.1 then 3::p.2 else []

theorem restoreProfile (t : Table) (good : Positive t) :
    restore (profile (fullWord t))=fullWord t := by
  by_cases e : t=[]
  · subst t; rfl
  · obtain ⟨tail,h⟩ := starts t good e
    rw [h]
    rfl

theorem profile_injective {t u : Table} (ht : Positive t) (hu : Positive u)
    (eq : profile (fullWord t)=profile (fullWord u)) : t=u := by
  have words := (restoreProfile t ht).symm.trans ((congrArg restore eq).trans (restoreProfile u hu))
  exact (decodeWord t ht).symm.trans ((congrArg decode words).trans (decodeWord u hu))

theorem physicalWord (b : Bool) (tree : Tree) :
    (scan 0 (physicalTree b tree)).1=fullWord (table b tree) := by
  rw [projected,scanWord _ (positive _ _)]

theorem physicalTable (b : Bool) (tree : Tree) (t : Table) (good : Positive t)
    (eq : profile (scan 0 (physicalTree b tree)).1=profile (fullWord t)) : table b tree=t := by
  rw [physicalWord] at eq
  exact profile_injective (positive _ _) good eq

end W19GapTableDecoder
