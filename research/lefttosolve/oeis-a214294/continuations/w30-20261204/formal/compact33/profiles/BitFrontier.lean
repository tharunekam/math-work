import BitTransfer
import LowerTransfer

/-! Finite upper frontiers with exact optional observations of the overhang. -/
namespace CapDP.BitFrontier
open CapDP.GeometryTransfer CapDP.BitTransfer

structure Stage (height : Nat) where
  column : Column
  target : Nat
  index : Trie
  expected : Option Nat
  target_ok : target = encode column.required
  index_ok : index = indexFrom height (enumerate column.pool) .nil

def Allows (o : Option Nat) (v : Nat) : Prop := o = none ∨ o = some v
instance (o : Option Nat) (v : Nat) : Decidable (Allows o v) := by unfold Allows; infer_instance

def moves {h : Nat} (c : Stage h) (s : Carry) : List Carry :=
  ((transitions h c.target s c.index).filter (fun z => decide (Allows c.expected z.2))).map Prod.fst

theorem moves_spec {h : Nat} (c : Stage h) (s : Boundary) (u : Carry) :
    u ∈ moves c (packState s) ↔ ∃ g ∈ groups c.column.pool,
      Fits (Finset.range h) c.column.required s g ∧
      Allows c.expected (encode (emitted (Finset.range h) s g)) ∧
      packState (advance s g) = u := by
  constructor
  · intro hu
    obtain ⟨⟨v,bits⟩,hf,eq⟩ := List.mem_map.mp hu
    obtain ⟨hm,allow⟩ := List.mem_filter.mp hf
    rw [c.target_ok,c.index_ok] at hm
    obtain ⟨g,hg,fit,hpair⟩ := (transitions_spec ..).mp hm
    have hv : packState (advance s g) = v := congrArg Prod.fst hpair
    have he : encode (emitted (Finset.range h) s g) = bits := congrArg Prod.snd hpair
    exact ⟨g,hg,fit,he.symm ▸ of_decide_eq_true allow,hv.trans eq⟩
  · rintro ⟨g,hg,fit,allow,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(_,encode (emitted (Finset.range h) s g)),List.mem_filter.mpr ⟨?_,decide_eq_true allow⟩,rfl⟩
    rw [c.target_ok,c.index_ok]
    exact (transitions_spec ..).mpr ⟨g,hg,fit,rfl⟩

def pushDifferent (acc : List Carry) (p : Carry) : List Carry :=
  if acc.head? = some p then acc else p::acc

theorem mem_pushDifferent (acc : List Carry) (p z : Carry) :
    z ∈ pushDifferent acc p ↔ z = p ∨ z ∈ acc := by
  cases acc with
  | nil => simp [pushDifferent]
  | cons a as =>
    by_cases eq : a = p
    · subst a
      simp [pushDifferent]
    · simp [pushDifferent,eq]

def smaller (a b : Carry) : Bool := decide (a.x < b.x ∨ (a.x=b.x ∧ a.y≤b.y))

/-- Sorting puts equal carries next to each other; coalescing them is linear.
Membership preservation does not depend on any ordering assumption. -/
def canonical (s : List Carry) : List Carry := (s.mergeSort smaller).foldl pushDifferent []

theorem fold_members (s acc : List Carry) (z : Carry) :
    z ∈ s.foldl pushDifferent acc ↔ z ∈ s ∨ z ∈ acc := by
  induction s generalizing acc with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih,mem_pushDifferent,List.mem_cons]
    tauto

theorem canonical_mem (s : List Carry) (z : Carry) : z ∈ canonical s ↔ z ∈ s := by
  rw [canonical,fold_members]
  simp only [List.not_mem_nil,or_false]
  exact (List.mergeSort_perm ..).mem_iff

def frontier {h : Nat} : List (Stage h) → List Carry → List Carry
  | [], states => states
  | c::cs, states => frontier cs (canonical (states.flatMap (moves c)))

def Path {h : Nat} : List (Stage h) → Carry → Carry → Prop
  | [], s, z => s = z
  | c::cs, s, z => ∃ t ∈ moves c s, Path cs t z

theorem frontier_iff {h : Nat} (cs : List (Stage h)) (ss : List Carry) (z : Carry) :
    z ∈ frontier cs ss ↔ ∃ s ∈ ss, Path cs s z := by
  induction cs generalizing ss with
  | nil => simp [frontier,Path]
  | cons c cs ih =>
    rw [frontier,ih]
    constructor
    · rintro ⟨t,ht,more⟩
      obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp ((canonical_mem ..).mp ht)
      exact ⟨s,hs,t,hm,more⟩
    · rintro ⟨s,hs,t,hm,more⟩
      exact ⟨t,(canonical_mem ..).mpr (List.mem_flatMap.mpr ⟨s,hs,hm⟩),more⟩

def Observed {h : Nat} : List (Stage h) → List Rows → Prop
  | [], [] => True
  | c::cs, r::rs => Allows c.expected (encode r) ∧ Observed cs rs
  | _, _ => False

theorem path_iff_physical {h : Nat} (cs : List (Stage h)) (s : Boundary) (z : Carry) :
    Path cs (packState s) z ↔ ∃ finish out,
      (finish,out) ∈ evaluate (Finset.range h) (cs.map Stage.column) s ∧
      packState finish = z ∧ Observed cs out := by
  induction cs generalizing s with
  | nil =>
    constructor
    · intro eq
      exact ⟨s,[],Finset.mem_singleton_self _,eq,True.intro⟩
    · rintro ⟨finish,out,hp,eq,_⟩
      have pair : (finish,out) = (s,[]) := Finset.mem_singleton.mp hp
      exact (congrArg packState (congrArg Prod.fst pair)).symm.trans eq
  | cons c cs ih =>
    constructor
    · rintro ⟨t,hm,more⟩
      obtain ⟨g,hg,fit,allow,rfl⟩ := (moves_spec ..).mp hm
      obtain ⟨finish,tail,ht,zeq,obs⟩ := (ih _).mp more
      refine ⟨finish,emitted (Finset.range h) s g :: tail,?_,zeq,allow,obs⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨g, Finset.mem_filter.mpr ⟨hg,fit⟩,Finset.mem_image.mpr ⟨(finish,tail),ht,rfl⟩⟩
    · rintro ⟨finish,out,hp,zeq,obs⟩
      obtain ⟨g,hg,hm⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨inPool,fit⟩ := Finset.mem_filter.mp hg
      obtain ⟨⟨f,tail⟩,ht,eq⟩ := Finset.mem_image.mp hm
      cases eq
      rcases obs with ⟨allow,more⟩
      exact ⟨packState (advance s g),(moves_spec ..).mpr ⟨g,inPool,fit,allow,rfl⟩,
        (ih _).mpr ⟨f,tail,ht,zeq,more⟩⟩

theorem frontier_singleton_spec {h : Nat} (cs : List (Stage h)) (s : Boundary) (z : Carry) :
    z ∈ frontier cs [packState s] ↔ ∃ finish out,
      (finish,out) ∈ evaluate (Finset.range h) (cs.map Stage.column) s ∧
      packState finish = z ∧ Observed cs out := by
  constructor
  · intro result
    obtain ⟨t,ht,path⟩ := (frontier_iff ..).mp result
    have eq : t = packState s := by simpa using ht
    subst t
    exact (path_iff_physical ..).mp path
  · intro physical
    exact (frontier_iff ..).mpr ⟨packState s,by simp,(path_iff_physical ..).mpr physical⟩

end CapDP.BitFrontier
