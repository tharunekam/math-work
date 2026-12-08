import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Push

namespace W402.SlotMemo

inductive Cache (α : Type) where
  | empty
  | value (item : α)
  | branch (left right : Cache α)

namespace Cache

def left : Cache α → Cache α
  | .branch l _ => l
  | _ => .empty

def right : Cache α → Cache α
  | .branch _ r => r
  | _ => .empty

def value? : Cache α → Option α
  | .value x => some x
  | _ => none

def get : Nat → Nat → Cache α → Option α
  | 0, _, c => c.value?
  | n+1, k, c => if k % 2 = 0 then get n (k/2) c.left else get n (k/2) c.right

def put : Nat → Nat → α → Cache α → Cache α
  | 0, _, x, _ => .value x
  | n+1, k, x, c => if k % 2 = 0 then .branch (put n (k/2) x c.left) c.right
                      else .branch c.left (put n (k/2) x c.right)

def Safe (real : α → Prop) : Cache α → Prop
  | .empty => True
  | .value x => ¬ real x
  | .branch l r => Safe real l ∧ Safe real r

private theorem left_safe {real : α → Prop} {c : Cache α} (h : Safe real c) :
    Safe real c.left := by
  cases c with
  | empty => trivial
  | value _ => trivial
  | branch _ _ => exact h.1

private theorem right_safe {real : α → Prop} {c : Cache α} (h : Safe real c) :
    Safe real c.right := by
  cases c with
  | empty => trivial
  | value _ => trivial
  | branch _ _ => exact h.2

theorem get_safe (real : α → Prop) (d k : Nat) (c : Cache α) (x : α)
    (safe : Safe real c) (found : get d k c = some x) : ¬ real x := by
  induction d generalizing k c with
  | zero =>
    cases c with
    | empty => simp [get,value?] at found
    | value y =>
      have equal : y = x := Option.some.inj found
      exact equal ▸ safe
    | branch l r => simp [get,value?] at found
  | succ n ih =>
    by_cases even : k % 2 = 0
    · exact ih (k/2) c.left (left_safe safe) (by simpa only [get,if_pos even] using found)
    · exact ih (k/2) c.right (right_safe safe) (by simpa only [get,if_neg even] using found)

theorem put_safe (real : α → Prop) (d k : Nat) (x : α) (c : Cache α)
    (closed : ¬ real x) (safe : Safe real c) : Safe real (put d k x c) := by
  induction d generalizing k c with
  | zero => exact closed
  | succ n ih =>
    by_cases even : k % 2 = 0
    · rw [put,if_pos even]
      exact ⟨ih (k/2) c.left (left_safe safe),right_safe safe⟩
    · rw [put,if_neg even]
      exact ⟨left_safe safe,ih (k/2) c.right (right_safe safe)⟩

end Cache

structure State (α : Type) where
  position : Nat
  offset : Nat
  cache : Cache α

inductive Action (α witness : Type) where
  | split (children : List α)
  | reuse (source : Nat) (image : witness)

structure Program (α witness : Type) where
  depth : Nat
  destination : Nat → Nat → Option Nat
  decode : α → Nat → Nat → Option (Action α witness × Nat)
  embeds : α → α → witness → Bool

def Program.seal (p : Program α witness) (position offset : Nat) (x : α) (s : State α) : State α :=
  match p.destination position offset with
  | none => s
  | some slot => {s with cache := Cache.put p.depth slot x s.cache}

private theorem seal_safe (p : Program α witness) (real : α → Prop) (position offset : Nat) (x : α)
    (s : State α) (closed : ¬ real x) (safe : Cache.Safe real s.cache) :
    Cache.Safe real (p.seal position offset x s).cache := by
  cases keep : p.destination position offset with
  | none => simpa only [Program.seal, keep] using safe
  | some slot => simpa only [Program.seal, keep] using Cache.put_safe real p.depth slot x s.cache closed safe

def forest (walk : α → State α → Option (State α)) : List α → State α → Option (State α)
  | [], s => some s
  | head :: rest, s => match walk head s with
    | some next => forest walk rest next
    | none => none

private theorem forest_sound (real : α → Prop) (walk : α → State α → Option (State α))
    (one : ∀ x s t, Cache.Safe real s.cache → walk x s = some t →
      Cache.Safe real t.cache ∧ ¬ real x) (xs : List α) (s t : State α)
    (safe : Cache.Safe real s.cache) (result : forest walk xs s = some t) :
    Cache.Safe real t.cache ∧ ∀ x ∈ xs, ¬ real x := by
  induction xs generalizing s with
  | nil =>
    have eq : s = t := Option.some.inj result
    exact ⟨eq ▸ safe, fun _ absent => (List.not_mem_nil absent).elim⟩
  | cons x xs ih =>
    cases hx : walk x s with
    | none => simp [forest,hx] at result
    | some next =>
      have head := one x s next safe hx
      have tail := ih next head.1 (by simpa only [forest,hx] using result)
      refine ⟨tail.1,?_⟩
      intro y member
      rcases List.mem_cons.mp member with rfl | other
      · exact head.2
      · exact tail.2 y other

def Program.visit (p : Program α witness) : Nat → α → State α → Option (State α)
  | 0, _, _ => none
  | fuel+1, x, s =>
    match p.decode x s.position s.offset with
    | none => none
    | some (.split children,after) =>
      (forest (p.visit fuel) children ⟨s.position+1,after,s.cache⟩).map (p.seal s.position s.offset x)
    | some (.reuse source image,after) =>
      match Cache.get p.depth source s.cache with
      | none => none
      | some old => if p.embeds old x image then some (p.seal s.position s.offset x ⟨s.position+1,after,s.cache⟩) else none

theorem Program.visit_sound (p : Program α witness) (real : α → Prop)
    (children_cover : ∀ x i b ys after, p.decode x i b = some (.split ys,after) →
      real x → ∃ y ∈ ys, real y)
    (copy_sound : ∀ old x image, p.embeds old x image = true → real x → real old)
    (fuel : Nat) (x : α) (s t : State α)
    (safe : Cache.Safe real s.cache) (ok : p.visit fuel x s = some t) :
    Cache.Safe real t.cache ∧ ¬ real x := by
  induction fuel generalizing x s t with
  | zero => simp [Program.visit] at ok
  | succ n ih =>
    cases h : p.decode x s.position s.offset with
    | none => simp [Program.visit,h] at ok
    | some instruction =>
      obtain ⟨action,after⟩ := instruction
      let advanced : State α := ⟨s.position+1,after,s.cache⟩
      cases action with
      | split ys =>
        simp only [Program.visit,h] at ok
        change (forest (p.visit n) ys advanced).map (p.seal s.position s.offset x) = some t at ok
        cases out : forest (p.visit n) ys advanced with
        | none => rw [out] at ok; cases ok
        | some done =>
          have cert := forest_sound real (p.visit n) ih ys advanced done safe out
          have closed : ¬ real x := by
            intro live
            obtain ⟨y,member,existsY⟩ := children_cover x s.position s.offset ys after h live
            exact cert.2 y member existsY
          rw [out] at ok
          have eq : p.seal s.position s.offset x done = t := Option.some.inj ok
          exact ⟨eq ▸ seal_safe p real s.position s.offset x done closed cert.1,closed⟩
      | reuse source image =>
        cases old : Cache.get p.depth source s.cache with
        | none => simp [Program.visit,h,old] at ok
        | some previous =>
          cases valid : p.embeds previous x image with
          | false => simp [Program.visit,h,old,valid] at ok
          | true =>
            have closed : ¬ real x := fun live => Cache.get_safe real p.depth source s.cache previous safe old
              (copy_sound previous x image valid live)
            have eq : p.seal s.position s.offset x advanced = t := Option.some.inj (by
              simpa only [Program.visit,h,old,valid,if_true] using ok)
            exact ⟨eq ▸ seal_safe p real s.position s.offset x advanced closed safe,closed⟩

end W402.SlotMemo

namespace W402.EndpointMasks

def unionMasks (masks : List Nat) : Nat :=
  masks.foldr (fun mask rest => mask ||| rest) 0

theorem member_unionMasks (masks : List Nat) (v : Nat) :
    (unionMasks masks).testBit v = true ↔ ∃ mask ∈ masks, mask.testBit v = true := by
  induction masks with
  | nil => simp [unionMasks]
  | cons a xs ih =>
    change ((a ||| unionMasks xs).testBit v = true) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true_iff, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hit | ⟨m, inside, hit⟩)
      · exact ⟨a, Or.inl rfl, hit⟩
      · exact ⟨m, Or.inr inside, hit⟩
    · rintro ⟨m, eq | inside, hit⟩
      · subst m
        exact Or.inl hit
      · exact Or.inr ⟨m, inside, hit⟩

def endpoints (neighbors : Nat → List Nat) : Nat → Nat → Nat → Nat
  | 0, v, _ => 2^v
  | depth+1, v, used =>
    unionMasks ((neighbors v).map fun w =>
      if used.testBit w then 0 else endpoints neighbors depth w (used ||| 2^w))

inductive Route (neighbors : Nat → List Nat) : Nat → List Nat → Nat → Prop where
  | stop (v : Nat) : Route neighbors v [] v
  | step {v w t : Nat} {tail : List Nat} (edge : w ∈ neighbors v)
      (rest : Route neighbors w tail t) : Route neighbors v (w::tail) t

private theorem clear_union (used w v : Nat) :
    (used ||| 2^w).testBit v = false ↔ used.testBit v = false ∧ v ≠ w := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : v = w
  · subst v
    simp
  · simp [Ne.symm h, h]

theorem endpoints_iff (neighbors : Nat → List Nat) (depth start used last : Nat) :
    (endpoints neighbors depth start used).testBit last = true ↔
      ∃ tail : List Nat, tail.length = depth ∧ tail.Nodup ∧
        (∀ v ∈ tail, used.testBit v = false) ∧ Route neighbors start tail last := by
  induction depth generalizing start used last with
  | zero =>
    change (2^start : Nat).testBit last = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨[], rfl, by simp, by simp, .stop _⟩
    · rintro ⟨tail, length, _, _, route⟩
      have empty : tail = [] := List.length_eq_zero_iff.mp length
      subst tail
      cases route
      rfl
  | succ depth ih =>
    change (unionMasks _).testBit last = true ↔ _
    rw [member_unionMasks]
    constructor
    · rintro ⟨mask, entry, hit⟩
      obtain ⟨next, adjacent, rfl⟩ := List.mem_map.mp entry
      cases fresh : used.testBit next with
      | true => simp [fresh] at hit
      | false =>
        have picked : (endpoints neighbors depth next (used ||| 2^next)).testBit last = true := by
          simpa [fresh] using hit
        obtain ⟨rest, length, distinct, avoid, route⟩ := (ih _ _ _).mp picked
        have noNext : next ∉ rest := by
          intro occurs
          exact ((clear_union _ _ _).mp (avoid _ occurs)).2 rfl
        refine ⟨next::rest, by simp [length], List.nodup_cons.mpr ⟨noNext, distinct⟩, ?_,
          .step adjacent route⟩
        intro v hv
        rcases List.mem_cons.mp hv with eq | inside
        · simpa only [eq] using fresh
        · exact ((clear_union _ _ _).mp (avoid v inside)).1
    · rintro ⟨tail, length, distinct, avoid, route⟩
      cases route with
      | stop => simp at length
      | @step v next last rest edge route =>
        have fresh := avoid next (List.mem_cons_self)
        have keep (w : Nat) (inside : w ∈ rest) : (used ||| 2^next).testBit w = false := by
          refine (clear_union _ _ _).mpr ⟨avoid w (List.mem_cons_of_mem _ inside), ?_⟩
          intro eq
          subst w
          exact (List.nodup_cons.mp distinct).1 inside
        have smaller : rest.length = depth := by simpa using length
        have hit := (ih next (used ||| 2^next) last).mpr
          ⟨rest, smaller, (List.nodup_cons.mp distinct).2, keep, route⟩
        refine ⟨_, List.mem_map.mpr ⟨next, edge, rfl⟩, ?_⟩
        simpa [fresh] using hit

end W402.EndpointMasks

namespace W402

open SimpleGraph

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

end W402

namespace W402.EndpointMasks

open SimpleGraph

private theorem Route.chain {neighbors : Nat → List Nat} {u v : Nat} {tail : List Nat}
    (route : Route neighbors u tail v) :
    (u :: tail).IsChain (fun a b => b ∈ neighbors a) := by
  induction route with
  | stop => simp
  | step edge _ ih => exact List.isChain_cons_cons.mpr ⟨edge, ih⟩

private theorem Route.last_vertex {neighbors : Nat → List Nat} {u v : Nat} {tail : List Nat}
    (route : Route neighbors u tail v) :
    (u :: tail).getLast (by simp) = v := by
  induction route with
  | stop => rfl
  | step _ _ ih => exact ih

private theorem Route.bound {neighbors : Nat → List Nat} {u v limit : Nat} {tail : List Nat}
    (route : Route neighbors u tail v) (inside : ∀ a b, b ∈ neighbors a → b < limit) :
    ∀ b ∈ tail, b < limit := by
  induction route with
  | stop => simp
  | step edge _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | rest
    · exact inside _ _ edge
    · exact ih _ rest

theorem contains_cycle_of_hit {V : Type*} (G : SimpleGraph V) (neighbors : Nat → List Nat)
    (label : Nat → V) (limit depth start last : Nat)
    (bounded : ∀ u v, v ∈ neighbors u → v < limit)
    (injection : ∀ u v, u < limit → v < limit → label u = label v → u = v)
    (edges : ∀ u v, v ∈ neighbors u → G.Adj (label u) (label v))
    (first : start < limit) (large : 3 ≤ depth+1)
    (hit : (endpoints neighbors depth start (2^start)).testBit last = true)
    (close : G.Adj (label last) (label start)) : cycleGraph (depth+1) ⊑ G := by
  obtain ⟨tail, length, distinct, avoids, route⟩ := (endpoints_iff _ _ _ _ _).mp hit
  let names := start :: tail
  have excludes : start ∉ tail := by
    intro member
    have blocked := avoids start member
    rw [Nat.testBit_two_pow_self] at blocked
    contradiction
  have unique : names.Nodup := List.nodup_cons.mpr ⟨excludes, distinct⟩
  have inRange (v : Nat) (hv : v ∈ names) : v < limit := by
    rcases List.mem_cons.mp hv with rfl | h
    · exact first
    · exact route.bound bounded _ h
  have mapped : (names.map label).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ unique
    intro u v hu hv different equal
    exact different (injection u v (inRange u hu) (inRange v hv) equal)
  have number : (names.map label).length = depth+1 := by simp [names, length]
  have starts (h : names ≠ []) : names.head h = start := rfl
  have ends (h : names ≠ []) : names.getLast h = last := route.last_vertex
  have walk : (names.map label).IsChain G.Adj :=
    (List.isChain_map label).mpr (route.chain.imp (fun u v h => edges u v h))
  have ring := W402.cycle_of_ring G (names.map label) (number.symm ▸ large) mapped walk
    (fun h => by simpa only [List.getLast_map, List.head_map, ends, starts] using close)
  rwa [number] at ring

def forbiddenEndpoints (neighbors : Nat → List Nat) (start : Nat) : Nat :=
  let used := 2^start
  endpoints neighbors 3 start used ||| endpoints neighbors 7 start used ||| endpoints neighbors 15 start used

theorem forbiddenEndpoints_sound {V : Type*} (G : SimpleGraph V) (neighbors : Nat → List Nat)
    (label : Nat → V) (limit start last : Nat)
    (bounded : ∀ u v, v ∈ neighbors u → v < limit)
    (injection : ∀ u v, u < limit → v < limit → label u = label v → u = v)
    (edges : ∀ u v, v ∈ neighbors u → G.Adj (label u) (label v))
    (first : start < limit) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G)
    (hit : (forbiddenEndpoints neighbors start).testBit last = true) :
    ¬ G.Adj (label last) (label start) := by
  intro close
  simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff] at hit
  rcases hit with (four | eight) | sixteen
  · exact free 2 (by decide) (contains_cycle_of_hit G neighbors label limit 3 start last
      bounded injection edges first (by decide) four close)
  · exact free 3 (by decide) (contains_cycle_of_hit G neighbors label limit 7 start last
      bounded injection edges first (by decide) eight close)
  · exact free 4 (by decide) (contains_cycle_of_hit G neighbors label limit 15 start last
      bounded injection edges first (by decide) sixteen close)

end W402.EndpointMasks

namespace W402.LongestPath

variable {V : Type*} {R : V → V → Prop}

structure Longest (R : V → V → Prop) (xs : List V) : Prop where
  simple : xs.Nodup
  chain : xs.IsChain R
  maximal : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ xs.length

theorem exists_longest [Fintype V] (R : V → V → Prop) : ∃ xs, Longest R xs := by
  classical
  let occurs (n : Nat) := ∃ xs : List V, xs.length = n ∧ xs.Nodup ∧ xs.IsChain R
  have zero : occurs 0 := ⟨[], rfl, by simp, by simp⟩
  have attained : occurs (Nat.findGreatest occurs (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) zero
  obtain ⟨xs, length, simple, chain⟩ := attained
  refine ⟨xs, simple, chain, ?_⟩
  intro ys distinct linked
  rw [length]
  exact Nat.le_findGreatest distinct.length_le_card ⟨ys, rfl, distinct, linked⟩

theorem Longest.of_same_length {xs ys : List V} (longest : Longest R xs)
    (simple : ys.Nodup) (chain : ys.IsChain R) (same : ys.length = xs.length) :
    Longest R ys := by
  refine ⟨simple, chain, ?_⟩
  intro other distinct linked
  rw [same]
  exact longest.maximal other distinct linked

theorem Longest.endpoint_neighbor {xs : List V} {last y : V}
    (longest : Longest R (xs ++ [last])) (edge : R last y) : y ∈ xs ++ [last] := by
  by_cases present : y ∈ xs ++ [last]
  · exact present
  · have simple : ((xs ++ [last]) ++ [y]).Nodup := by
      simpa only [List.concat_eq_append] using List.Nodup.concat present longest.simple
    have chain : ((xs ++ [last]) ++ [y]).IsChain R :=
      longest.chain.append (by simp) (by simpa using edge)
    have bound := longest.maximal _ simple chain
    simp only [List.length_append, List.length_singleton] at bound
    omega

theorem Longest.rotate (symm : ∀ {u v : V}, R u v → R v u)
    {left middle : List V} {pivot last : V}
    (longest : Longest R ((left ++ [pivot]) ++ (middle ++ [last])))
    (chord : R pivot last) :
    Longest R ((left ++ [pivot]) ++ (middle ++ [last]).reverse) := by
  have perm := List.Perm.append_left (left ++ [pivot]) (List.reverse_perm (middle ++ [last])).symm
  have tail : (middle ++ [last]).IsChain (fun a b => R b a) :=
    longest.chain.right_of_append.imp_of_mem_imp (fun _ _ _ _ h => symm h)
  refine ⟨perm.nodup longest.simple, ?_, ?_⟩
  · exact longest.chain.left_of_append.append (List.isChain_reverse.mpr tail) (by simpa using chord)
  · intro ys distinct linked
    rw [← perm.length_eq]
    exact longest.maximal ys distinct linked

theorem Longest.reversed (symm : ∀ {u v : V}, R u v → R v u)
    {xs : List V} (longest : Longest R xs) : Longest R xs.reverse := by
  refine ⟨List.nodup_reverse.mpr longest.simple, ?_, ?_⟩
  · apply List.isChain_reverse.mpr
    exact longest.chain.imp_of_mem_imp (fun _ _ _ _ h => symm h)
  · intro ys distinct linked
    simpa only [List.length_reverse] using longest.maximal ys distinct linked

end W402.LongestPath

namespace W402.LongestPath

theorem deficient_alternatives {V : Type*} [Fintype V] {size bound : Nat}
    (names : Fin size ↪ V) (known : Finset (Fin size)) (neighbors : Finset V)
    (covered : known.map names ⊆ neighbors) (floor : 2 ≤ neighbors.card)
    (short : known.card < 3) (cap : Fintype.card V ≤ bound) :
    (known.card = 2 ∧ neighbors.card = 2) ∨
      (∃ i : Fin size, i ∉ known ∧ names i ∈ neighbors) ∨
      (size < bound ∧ ∃ w ∈ neighbors, ∀ i : Fin size, names i ≠ w) := by
  classical
  by_cases existsNew : ∃ w ∈ neighbors, w ∉ known.map names
  · obtain ⟨w, member, missing⟩ := existsNew
    by_cases represented : ∃ i : Fin size, names i = w
    · obtain ⟨i, rfl⟩ := represented
      exact Or.inr (Or.inl ⟨i, fun h => missing (Finset.mem_map.mpr ⟨i, h, rfl⟩), member⟩)
    · have notOnto : ¬ Function.Surjective names := fun onto => represented (onto w)
      have small := Fintype.card_lt_of_injective_not_surjective names names.injective notOnto
      rw [Fintype.card_fin] at small
      exact Or.inr (Or.inr ⟨by omega, w, member, fun i same => represented ⟨i, same⟩⟩)
  · have reverse : neighbors ⊆ known.map names := by
      intro w member
      by_contra missing
      exact existsNew ⟨w, member, missing⟩
    have hi := Finset.card_le_card reverse
    rw [Finset.card_map] at hi
    have lo := Finset.card_le_card covered
    rw [Finset.card_map] at lo
    exact Or.inl ⟨by omega, by omega⟩

theorem two_is_exception {V : Type*} {vertex a b : V} {degree : V → Nat}
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ degree v)
    (two : degree vertex = 2) : vertex = a ∨ vertex = b := by
  by_contra outside
  obtain ⟨first, second⟩ := not_or.mp outside
  have lower := ordinary vertex first second
  omega

theorem at_most_two_marks {V : Type*} {n : Nat} (names : Fin n ↪ V)
    (marked : Finset (Fin n)) (a b : V)
    (real : ∀ i ∈ marked, names i = a ∨ names i = b) : marked.card ≤ 2 := by
  classical
  have subset : marked.map names ⊆ {a, b} := by
    intro v hv
    obtain ⟨i, member, rfl⟩ := Finset.mem_map.mp hv
    rcases real i member with h | h
    · simp [h]
    · simp [h]
  have bound := Finset.card_le_card subset
  rw [Finset.card_map] at bound
  exact bound.trans Finset.card_le_two

theorem exposed_neighbor_named {V : Type*} {R : V → V → Prop} {n : Nat}
    (names : Fin n → V) (order : List (Fin n)) {tail : List V} {v w : V}
    (longest : Longest R (tail ++ [v])) (support : order.map names = tail ++ [v])
    (edge : R v w) : ∃ i ∈ order, names i = w := by
  have present := longest.endpoint_neighbor edge
  rw [← support] at present
  exact List.mem_map.mp present

structure Named (V : Type*) (R : V → V → Prop) (deg : V → Nat)
    (n : Nat) (edges : Fin n → Fin n → Prop) (marks : Fin n → Prop) where
  name : Fin n ↪ V
  holds : ∀ i j, edges i j → R (name i) (name j)
  two : ∀ i, marks i → deg (name i) = 2

def Named.pull {V : Type*} {R : V → V → Prop} {deg : V → Nat} {m n : Nat}
    {E : Fin m → Fin m → Prop} {M : Fin m → Prop}
    {F : Fin n → Fin n → Prop} {N : Fin n → Prop}
    (large : Named V R deg n F N) (image : Fin m ↪ Fin n)
    (edges : ∀ i j, E i j → F (image i) (image j))
    (marks : ∀ i, M i → N (image i)) : Named V R deg m E M where
  name := image.trans large.name
  holds i j h := large.holds _ _ (edges i j h)
  two i h := large.two _ (marks i h)

theorem Named.longest_order {V : Type*} {R : V → V → Prop} {deg : V → Nat} {n k : Nat}
    {E : Fin n → Fin n → Prop} {M : Fin n → Prop} (real : Named V R deg n E M)
    (labels : List (Fin n)) (simple : labels.Nodup) (edges : labels.IsChain E)
    (length : labels.length = k)
    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ k) :
    Longest R (labels.map real.name) := by
  refine ⟨List.Nodup.map real.name.injective simple,
    List.isChain_map_of_isChain _ real.holds edges, ?_⟩
  intro ys unique linked
  rw [List.length_map, length]
  exact cap ys unique linked

end W402.LongestPath

namespace W402.LongestPath

structure Diagram where
  size : Nat
  edge : Nat → Nat → Bool
  marked : Nat → Bool

abbrev Diagram.Real {V : Type*} (d : Diagram) (R : V → V → Prop) (degree : V → Nat) :=
  Named V R degree d.size (fun i j => d.edge i.val j.val = true)
    (fun i => d.marked i.val = true)

def Diagram.checkEmbedding (small large : Diagram) (image : Nat → Nat) : Bool :=
  (List.range small.size).all fun i =>
    decide (image i < large.size ∧ (small.marked i = true → large.marked (image i) = true)) &&
    (List.range small.size).all fun j =>
      decide ((image i = image j → i = j) ∧
        (small.edge i j = true → large.edge (image i) (image j) = true))

theorem Diagram.real_of_embedding {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    {small large : Diagram} (image : Nat → Nat)
    (checked : small.checkEmbedding large image = true) (real : large.Real R deg) :
    Nonempty (small.Real R deg) := by
  unfold Diagram.checkEmbedding at checked
  have outer (i : Fin small.size) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt))
  have info (i : Fin small.size) := of_decide_eq_true (outer i).1
  have pair (i j : Fin small.size) := of_decide_eq_true
    (List.all_eq_true.mp (outer i).2 j.val (List.mem_range.mpr j.isLt))
  let map : Fin small.size ↪ Fin large.size :=
    ⟨fun i => ⟨image i.val, (info i).1⟩,
      fun i j same => Fin.ext ((pair i j).1 (congrArg Fin.val same))⟩
  exact ⟨real.pull map (fun i j h => (pair i j).2 h) (fun i h => (info i).2 h)⟩

def Diagram.checkPath (d : Diagram) (order : Nat) (path : List Nat) : Bool :=
  decide (path.length = order ∧ path.Nodup) &&
    ((path.all fun i => decide (i < d.size)) &&
      decide (path.IsChain fun i j => d.edge i j = true))

def Diagram.label {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    (d : Diagram) (real : d.Real R deg) (fallback : V) (i : Nat) : V :=
  if h : i < d.size then real.name ⟨i, h⟩ else fallback

theorem Diagram.longest_of_checkPath {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    {d : Diagram} (real : d.Real R deg) (fallback : V) {order : Nat} {path : List Nat}
    (checked : d.checkPath order path = true)
    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ order) :
    Longest R (path.map (d.label real fallback)) := by
  unfold Diagram.checkPath at checked
  have main := Bool.and_eq_true_iff.mp checked
  have sizeAndSimple := of_decide_eq_true main.1
  have records := Bool.and_eq_true_iff.mp main.2
  have linked := of_decide_eq_true records.2
  have inside (i : Nat) (h : i ∈ path) : i < d.size :=
    of_decide_eq_true (List.all_eq_true.mp records.1 i h)
  have injective (i : Nat) (hi : i ∈ path) (j : Nat) (hj : j ∈ path)
      (same : d.label real fallback i = d.label real fallback j) : i = j := by
    have eq : real.name ⟨i, inside i hi⟩ = real.name ⟨j, inside j hj⟩ := by
      simpa only [Diagram.label, dif_pos (inside i hi), dif_pos (inside j hj)] using same
    exact congrArg Fin.val (real.name.injective eq)
  refine ⟨List.Nodup.map_on injective sizeAndSimple.2, (List.isChain_map _).mpr ?_, ?_⟩
  · apply linked.imp_of_mem_imp
    intro i j hi hj edge
    simpa only [Diagram.label, dif_pos (inside i hi), dif_pos (inside j hj)] using
      (real.holds ⟨i, inside i hi⟩ ⟨j, inside j hj⟩ edge)
  · intro ys unique chain
    rw [List.length_map, sizeAndSimple.1]
    exact cap ys unique chain

theorem Diagram.no_unnamed_endpoint_neighbor {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    {d : Diagram} (real : d.Real R deg) (fallback : V) {order u : Nat}
    {prefixList : List Nat} {w : V} (checked : d.checkPath order (prefixList ++ [u]) = true)
    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ order)
    (edge : R (d.label real fallback u) w) :
    ∃ i ∈ prefixList ++ [u], d.label real fallback i = w := by
  have longest := Diagram.longest_of_checkPath real fallback checked cap
  have atEnd : Longest R (prefixList.map (d.label real fallback) ++ [d.label real fallback u]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using longest
  have inPath := atEnd.endpoint_neighbor edge
  apply List.mem_map.mp
  simpa only [List.map_append, List.map_cons, List.map_nil] using inPath

end W402.LongestPath

namespace W402.LongestPath
open SimpleGraph

def Diagram.neighbors (d : Diagram) (u : Nat) : List Nat :=
  if u < d.size then (List.range d.size).filter fun v => d.edge u v else []

theorem Diagram.mem_neighbors {d : Diagram} {u v : Nat} :
    v ∈ d.neighbors u ↔ u < d.size ∧ v < d.size ∧ d.edge u v = true := by
  by_cases h : u < d.size
  · simp [Diagram.neighbors, h]
  · simp [Diagram.neighbors, h]

theorem Diagram.real_target_survives_cycles {V : Type*} (G : SimpleGraph V)
    {deg : V → Nat} {d : Diagram} (real : d.Real G.Adj deg) (fallback : V)
    {u v : Nat} (inside : u < d.size)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G)
    (edge : G.Adj (d.label real fallback u) (d.label real fallback v)) :
    (W402.EndpointMasks.forbiddenEndpoints d.neighbors u).testBit v = false := by
  have inj (i j : Nat) (hi : i < d.size) (hj : j < d.size)
      (same : d.label real fallback i = d.label real fallback j) : i = j := by
    have eq : real.name ⟨i, hi⟩ = real.name ⟨j, hj⟩ := by
      simpa only [Diagram.label, dif_pos hi, dif_pos hj] using same
    exact congrArg Fin.val (real.name.injective eq)
  have genuine (i j : Nat) (e : j ∈ d.neighbors i) :
      G.Adj (d.label real fallback i) (d.label real fallback j) := by
    obtain ⟨hi, hj, h⟩ := Diagram.mem_neighbors.mp e
    simpa only [Diagram.label, dif_pos hi, dif_pos hj] using (real.holds ⟨i, hi⟩ ⟨j, hj⟩ h)
  cases hit : (W402.EndpointMasks.forbiddenEndpoints d.neighbors u).testBit v with
  | false => rfl
  | true =>
    exact False.elim ((W402.EndpointMasks.forbiddenEndpoints_sound G d.neighbors
      (d.label real fallback) d.size u v (fun _ _ e => (Diagram.mem_neighbors.mp e).2.1)
      inj genuine inside free hit) edge.symm)

def Diagram.knownRow (d : Diagram) (u : Fin d.size) : Finset (Fin d.size) :=
  Finset.univ.filter fun i => d.edge u.val i.val = true

theorem Diagram.known_subset_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {deg : V → Nat} {d : Diagram} (real : d.Real G.Adj deg)
    (u : Fin d.size) : (d.knownRow u).map real.name ⊆ G.neighborFinset (real.name u) := by
  intro v member
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp member
  exact (G.mem_neighborFinset _ _).mpr (real.holds u i (Finset.mem_filter.mp hi).2)

theorem Diagram.degree_after_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {deg : V → Nat} {d : Diagram} (real : d.Real G.Adj deg)
    (u v : Fin d.size) (missing : d.edge u.val v.val = false)
    (edge : G.Adj (real.name u) (real.name v)) :
    (d.knownRow u).card + 1 ≤ G.degree (real.name u) := by
  classical
  have absent : v ∉ d.knownRow u := by simp [Diagram.knownRow, missing]
  have subset : (insert v (d.knownRow u)).map real.name ⊆ G.neighborFinset (real.name u) := by
    intro w member
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp member
    rcases Finset.mem_insert.mp hi with rfl | known
    · exact (G.mem_neighborFinset _ _).mpr edge
    · exact (G.mem_neighborFinset _ _).mpr (real.holds u i (Finset.mem_filter.mp known).2)
  have bound := Finset.card_le_card subset
  rw [Finset.card_map, Finset.card_insert_of_notMem absent, card_neighborFinset_eq_degree] at bound
  exact bound

theorem neighbor_cap_of_witness {V : Type*} (G : SimpleGraph V) {degree : V → Nat}
    (nearTwo : ∀ x y, degree x = 2 → G.Adj x y → degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ degree x → 4 ≤ degree y → ¬ G.Adj x y)
    {x y : V} (edge : G.Adj x y) (witness : degree y = 2 ∨ 4 ≤ degree y) : degree x ≤ 3 := by
  rcases witness with low | high
  · exact nearTwo y x low edge.symm
  · by_contra tooLarge
    exact (independent x y (by omega) high) edge

end W402.LongestPath

namespace W402.LongestPath

def Diagram.confirmTwo (d : Diagram) (u : Nat) : Diagram :=
  { d with marked := fun i => d.marked i || decide (i = u) }

def Diagram.addOld (d : Diagram) (u v : Nat) : Diagram :=
  { d with edge := fun i j =>
      d.edge i j || decide ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) }

def Diagram.addFresh (d : Diagram) (u : Nat) : Diagram where
  size := d.size + 1
  edge i j := (decide (i < d.size ∧ j < d.size) && d.edge i j) ||
    decide ((i = u ∧ j = d.size) ∨ (i = d.size ∧ j = u))
  marked i := decide (i < d.size) && d.marked i

theorem Diagram.real_confirmTwo {V : Type*} {R : V → V → Prop} {degree : V → Nat} {d : Diagram}
    (real : d.Real R degree) (u : Fin d.size) (two : degree (real.name u) = 2) :
    Nonempty ((d.confirmTwo u.val).Real R degree) := by
  refine ⟨⟨real.name, real.holds, ?_⟩⟩
  intro i h
  rcases Bool.or_eq_true_iff.mp h with old | added
  · exact real.two i old
  · have same : i = u := Fin.ext (of_decide_eq_true added)
    exact same.symm ▸ two

theorem Diagram.real_addOld {V : Type*} {R : V → V → Prop} {degree : V → Nat} {d : Diagram}
    (real : d.Real R degree) (u v : Fin d.size) (edge : R (real.name u) (real.name v))
    (symm : ∀ {x y}, R x y → R y x) : Nonempty ((d.addOld u.val v.val).Real R degree) := by
  refine ⟨⟨real.name, ?_, real.two⟩⟩
  intro i j h
  rcases Bool.or_eq_true_iff.mp h with old | added
  · exact real.holds i j old
  · rcases of_decide_eq_true added with forward | backward
    · have a : i = u := Fin.ext forward.1
      have b : j = v := Fin.ext forward.2
      rw [a, b]
      exact edge
    · have a : i = v := Fin.ext backward.1
      have b : j = u := Fin.ext backward.2
      rw [a, b]
      exact symm edge

private def extendValue {V : Type*} {n : Nat} (names : Fin n ↪ V) (fresh : V) (i : Nat) : V :=
  if h : i < n then names ⟨i,h⟩ else fresh

private def extendNames {V : Type*} {n : Nat} (names : Fin n ↪ V)
    (w : V) (fresh : ∀ i, names i ≠ w) : Fin (n+1) ↪ V where
  toFun i := extendValue names w i.val
  inj' i j same := by
    apply Fin.ext
    change extendValue names w i.val = extendValue names w j.val at same
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · have eq : names ⟨i.val, hi⟩ = names ⟨j.val, hj⟩ := by
          simpa only [extendValue, dif_pos hi, dif_pos hj] using same
        exact congrArg Fin.val (names.injective eq)
      · have eq : names ⟨i.val, hi⟩ = w := by
          simpa only [extendValue, dif_pos hi, dif_neg hj] using same
        exact (fresh _ eq).elim
    · by_cases hj : j.val < n
      · have eq : w = names ⟨j.val, hj⟩ := by
          simpa only [extendValue, dif_neg hi, dif_pos hj] using same
        exact (fresh _ eq.symm).elim
      · have fi := i.isLt
        have fj := j.isLt
        omega

theorem Diagram.real_addFresh {V : Type*} {R : V → V → Prop} {degree : V → Nat} {d : Diagram}
    (real : d.Real R degree) (u : Fin d.size) (w : V)
    (fresh : ∀ i, real.name i ≠ w) (edge : R (real.name u) w)
    (symm : ∀ {x y}, R x y → R y x) :
    Nonempty ((d.addFresh u.val).Real R degree) := by
  let names := extendNames real.name w fresh
  have oldValue (i : Fin (d.size+1)) (hi : i.val < d.size) :
      names i = real.name ⟨i.val, hi⟩ := dif_pos hi
  have newValue (j : Fin (d.size+1)) (hj : j.val = d.size) : names j = w :=
    dif_neg (by omega)
  have forward (i j : Fin (d.size+1)) (atPivot : i.val = u.val) (atNew : j.val = d.size) :
      R (names i) (names j) := by
    have hi : i.val < d.size := by rw [atPivot]; exact u.isLt
    have same : (⟨i.val, hi⟩ : Fin d.size) = u := Fin.ext atPivot
    rw [oldValue i hi, newValue j atNew, same]
    exact edge
  refine ⟨⟨names, ?_, ?_⟩⟩
  · intro i j h
    rcases Bool.or_eq_true_iff.mp h with old | newEdge
    · obtain ⟨inside, known⟩ := Bool.and_eq_true_iff.mp old
      obtain ⟨hi, hj⟩ := of_decide_eq_true inside
      rw [oldValue i hi, oldValue j hj]
      exact real.holds ⟨i.val, hi⟩ ⟨j.val, hj⟩ known
    · rcases of_decide_eq_true newEdge with h | h
      · exact forward i j h.1 h.2
      · exact symm (forward j i h.2 h.1)
  · intro i h
    obtain ⟨inside, known⟩ := Bool.and_eq_true_iff.mp h
    have hi : i.val < d.size := of_decide_eq_true inside
    rw [oldValue i hi]
    exact real.two ⟨i.val, hi⟩ known

end W402.LongestPath

namespace W402.LongestPath
open SimpleGraph

def Diagram.children (d : Diagram) (u : Nat) (markAllowed freshAllowed : Bool)
    (oldAllowed : Nat → Bool) : List Diagram :=
  (if markAllowed then [d.confirmTwo u] else []) ++
    (((List.range d.size).filter oldAllowed).map (d.addOld u) ++
      (if freshAllowed then [d.addFresh u] else []))

theorem Diagram.children_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj G.degree)
    (u : Fin d.size) (markAllowed freshAllowed : Bool) (oldAllowed : Nat → Bool)
    (floor : 2 ≤ G.degree (real.name u)) (short : (d.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21)
    (markOK : (d.knownRow u).card = 2 → G.degree (real.name u) = 2 → markAllowed = true)
    (oldOK : ∀ i : Fin d.size, d.edge u.val i.val = false →
      G.Adj (real.name u) (real.name i) → oldAllowed i.val = true)
    (freshOK : d.size < 21 → ∀ w : V, G.Adj (real.name u) w →
      (∀ i, real.name i ≠ w) → freshAllowed = true) :
    ∃ child ∈ d.children u.val markAllowed freshAllowed oldAllowed,
      Nonempty (child.Real G.Adj G.degree) := by
  have alternatives := deficient_alternatives real.name (d.knownRow u) (G.neighborFinset (real.name u))
    (Diagram.known_subset_neighbors G real u) (by simpa only [card_neighborFinset_eq_degree] using floor) short cap
  rcases alternatives with two | older | newer
  · have degreeTwo : G.degree (real.name u) = 2 := by
      simpa only [card_neighborFinset_eq_degree] using two.2
    refine ⟨d.confirmTwo u.val, List.mem_append.mpr (Or.inl ?_), Diagram.real_confirmTwo real u degreeTwo⟩
    simp [markOK two.1 degreeTwo]
  · obtain ⟨i, unknown, inside⟩ := older
    have edge := (G.mem_neighborFinset _ _).mp inside
    have missing : d.edge u.val i.val = false := by
      cases h : d.edge u.val i.val with
      | false => rfl
      | true => exact (unknown (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    have allowed := oldOK i missing edge
    refine ⟨d.addOld u.val i.val, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_))),
      Diagram.real_addOld real u i edge (fun h => h.symm)⟩
    exact List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, allowed⟩, rfl⟩
  · obtain ⟨room, w, inside, unused⟩ := newer
    have edge := (G.mem_neighborFinset _ _).mp inside
    refine ⟨d.addFresh u.val, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr ?_))),
      Diagram.real_addFresh real u w unused edge (fun h => h.symm)⟩
    simp [freshOK room w edge unused]

theorem exists_bounded_longest {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertex : V) (floor : 2 ≤ G.degree vertex) (cap : Fintype.card V ≤ 21) :
    ∃ xs : List V, Longest G.Adj xs ∧ 3 ≤ xs.length ∧ xs.length ≤ 21 := by
  obtain ⟨xs, longest⟩ := exists_longest G.Adj
  have many : 1 < (G.neighborFinset vertex).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨a, ha, b, hb, different⟩ := Finset.one_lt_card.mp many
  have va := (G.mem_neighborFinset _ _).mp ha
  have vb := (G.mem_neighborFinset _ _).mp hb
  have simple : [a, vertex, b].Nodup := by simp [va.ne.symm, vb.ne, different]
  have chain : [a, vertex, b].IsChain G.Adj :=
    List.isChain_cons_cons.mpr ⟨va.symm, List.isChain_pair.mpr vb⟩
  have lower := longest.maximal _ simple chain
  exact ⟨xs, longest, by simpa using lower, longest.simple.length_le_card.trans cap⟩

def pathDiagram (order : Nat) : Diagram where
  size := order
  edge i j := decide (i+1 = j ∨ j+1 = i)
  marked _ := false

theorem real_pathDiagram {V : Type*} {R : V → V → Prop} (degree : V → Nat)
    (symm : ∀ {x y}, R x y → R y x) {xs : List V} (longest : Longest R xs) :
    Nonempty ((pathDiagram xs.length).Real R degree) := by
  let names : Fin xs.length ↪ V := ⟨xs.get, longest.simple.injective_get⟩
  have next (i j : Fin xs.length) (same : i.val+1 = j.val) : R (names i) (names j) := by
    have inside : i.val+1 < xs.length := by rw [same]; exact j.isLt
    have edge := longest.chain.getElem i.val inside
    change R (xs.get i) (xs.get j)
    simpa only [List.get_eq_getElem, same] using edge
  refine ⟨⟨names, ?_, ?_⟩⟩
  · intro i j edge
    rcases of_decide_eq_true edge with h | h
    · exact next i j h
    · exact symm (next j i h)
  · intro i impossible
    exact Bool.noConfusion impossible

end W402.LongestPath

namespace W402.LongestPath
open SimpleGraph

def Diagram.markSet (d : Diagram) : Finset (Fin d.size) :=
  Finset.univ.filter fun i => d.marked i.val = true

def Diagram.markTest (d : Diagram) (u : Fin d.size) : Bool :=
  decide ((d.knownRow u).card = 2 ∧ d.markSet.card < 2 ∧
    ∀ v : Fin d.size, d.edge u.val v.val = true →
      d.marked v.val = false ∧ (d.knownRow v).card < 4)

def Diagram.quotaRejects (d : Diagram) (u v : Fin d.size) : Bool :=
  decide (d.edge v.val u.val = false ∧
    ((d.marked v.val = true ∧ 2 ≤ (d.knownRow v).card) ∨
      (3 ≤ (d.knownRow v).card ∧ ∃ w : Fin d.size,
        d.edge v.val w.val = true ∧ (d.marked w.val = true ∨ 4 ≤ (d.knownRow w).card))))

theorem Diagram.known_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj G.degree) (u : Fin d.size) :
    (d.knownRow u).card ≤ G.degree (real.name u) := by
  have h := Finset.card_le_card (Diagram.known_subset_neighbors G real u)
  rw [Finset.card_map, card_neighborFinset_eq_degree] at h
  exact h

theorem Diagram.markTest_of_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj G.degree) (u : Fin d.size)
    (a b : V) (exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b)
    (separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (unmarked : d.marked u.val = false) (known : (d.knownRow u).card = 2)
    (two : G.degree (real.name u) = 2) : d.markTest u = true := by
  have bound := at_most_two_marks real.name (insert u d.markSet) a b (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | member
    · exact exceptions _ two
    · exact exceptions _ (real.two i (Finset.mem_filter.mp member).2))
  have missing : u ∉ d.markSet := by simp [Diagram.markSet, unmarked]
  rw [Finset.card_insert_of_notMem missing] at bound
  apply decide_eq_true
  refine ⟨known, by omega, ?_⟩
  intro v bit
  have edge := real.holds u v bit
  have lower := Diagram.known_degree_le G real v
  have upper := near _ _ two edge
  refine ⟨?_, by omega⟩
  cases h : d.marked v.val with
  | false => rfl
  | true => exact ((separated _ _ two (real.two v h)) edge).elim

theorem Diagram.no_quota_reject_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj G.degree)
    (u v : Fin d.size) (actual : G.Adj (real.name u) (real.name v))
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y) :
    d.quotaRejects u v = false := by
  cases h : d.quotaRejects u v with
  | false => rfl
  | true =>
    obtain ⟨missing, low | blocked⟩ := of_decide_eq_true h
    · have extra := Diagram.degree_after_edge G real v u missing actual.symm
      have two := real.two v low.1
      have enough := low.2
      omega
    · obtain ⟨already, w, bit, mark | high⟩ := blocked
      · have upper := neighbor_cap_of_witness G near independent (real.holds v w bit) (Or.inl (real.two w mark))
        have extra := Diagram.degree_after_edge G real v u missing actual.symm
        omega
      · have four := high.trans (Diagram.known_degree_le G real w)
        have upper := neighbor_cap_of_witness G near independent (real.holds v w bit) (Or.inr four)
        have extra := Diagram.degree_after_edge G real v u missing actual.symm
        omega

theorem contradiction_of_checked_roots {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertex : V) (floor : 2 ≤ G.degree vertex) (cap : Fintype.card V ≤ 21)
    (closed : ∀ order : Nat, 3 ≤ order → order ≤ 21 →
      (∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order) →
      ¬ Nonempty ((pathDiagram order).Real G.Adj G.degree)) : False := by
  obtain ⟨xs, longest, lower, upper⟩ := exists_bounded_longest G vertex floor cap
  exact closed xs.length lower upper longest.maximal
    (real_pathDiagram G.degree (fun h => h.symm) longest)

end W402.LongestPath

namespace W402.EndpointMasks

private theorem changed_by_fold {α : Type} (f : Nat → α → Nat) (xs : List α)
    (start target : Nat) (present : start.testBit target = true)
    (gone : (xs.foldl f start).testBit target = false) :
    ∃ x ∈ xs, ∃ before : Nat, before.testBit target = true ∧ (f before x).testBit target = false := by
  induction xs generalizing start with
  | nil =>
    change start.testBit target = false at gone
    rw [present] at gone
    contradiction
  | cons head tail ih =>
    change (tail.foldl f (f start head)).testBit target = false at gone
    cases step : (f start head).testBit target with
    | false => exact ⟨head, List.mem_cons_self, start, present, step⟩
    | true =>
      obtain ⟨x, inside, before, yes, no⟩ := ih (f start head) step gone
      exact ⟨x, List.mem_cons_of_mem _ inside, before, yes, no⟩

def sweep (neighbors : Nat → List Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, active => if active.testBit v then active ^^^ 2^v else active
  | depth+1, v, used, active =>
    if (active &&& used) = active then active else
      (neighbors v).foldl (fun left w =>
        if used.testBit w || left == 0 then left else
          sweep neighbors depth w (used ||| 2^w) left) active

theorem sweep_hit (neighbors : Nat → List Nat) (depth start used active target : Nat)
    (present : active.testBit target = true)
    (gone : (sweep neighbors depth start used active).testBit target = false) :
    (endpoints neighbors depth start used).testBit target = true := by
  induction depth generalizing start used active with
  | zero =>
    by_cases same : start = target
    · subst target
      simp only [endpoints, Nat.testBit_two_pow_self]
    · cases first : active.testBit start with
      | false =>
        have remains : active.testBit target = false := by simpa [sweep, first] using gone
        rw [present] at remains
        contradiction
      | true =>
        have removed : (active ^^^ 2^start).testBit target = false := by
          simpa [sweep, first] using gone
        have reverse : target ≠ start := Ne.symm same
        have absent : (2^start : Nat).testBit target = false := by
          rw [Nat.testBit_two_pow]
          simp_all
        rw [Nat.testBit_xor, present, absent] at removed
        contradiction
  | succ depth ih =>
    by_cases finished : (active &&& used) = active
    · simp [sweep, finished, present] at gone
    · rw [sweep, if_neg finished] at gone
      obtain ⟨w, edge, before, yes, no⟩ := changed_by_fold _ _ _ _ present gone
      cases occupied : used.testBit w with
      | true => simp [occupied, yes] at no
      | false =>
        by_cases empty : before = 0
        · subst before
          simp at yes
        · have childGone : (sweep neighbors depth w (used ||| 2^w) before).testBit target = false := by
            simpa [occupied, empty] using no
          have child := ih w (used ||| 2^w) before yes childGone
          rw [endpoints, member_unionMasks]
          refine ⟨_, List.mem_map.mpr ⟨w, edge, rfl⟩, ?_⟩
          simpa [occupied] using child

def sweepDepth (neighbors : Nat → List Nat) (size depth start active : Nat) : Nat :=
  if depth < size then sweep neighbors depth start (2^start) active else active

theorem sweepDepth_hit (neighbors : Nat → List Nat) (size depth start active target : Nat)
    (present : active.testBit target = true)
    (gone : (sweepDepth neighbors size depth start active).testBit target = false) :
    (endpoints neighbors depth start (2^start)).testBit target = true := by
  by_cases inside : depth < size
  · exact sweep_hit _ _ _ _ _ _ present (by simpa only [sweepDepth, if_pos inside] using gone)
  · simp [sweepDepth, inside, present] at gone

def sweepAll (neighbors : Nat → List Nat) (size start active : Nat) : Nat :=
  sweepDepth neighbors size 15 start
    (sweepDepth neighbors size 7 start (sweepDepth neighbors size 3 start active))

theorem sweepAll_hit (neighbors : Nat → List Nat) (size start active target : Nat)
    (present : active.testBit target = true)
    (gone : (sweepAll neighbors size start active).testBit target = false) :
    (endpoints neighbors 3 start (2^start)).testBit target = true ∨
    (endpoints neighbors 7 start (2^start)).testBit target = true ∨
    (endpoints neighbors 15 start (2^start)).testBit target = true := by
  cases first : (sweepDepth neighbors size 3 start active).testBit target with
  | false => exact Or.inl (sweepDepth_hit _ _ _ _ _ _ present first)
  | true =>
    cases second : (sweepDepth neighbors size 7 start (sweepDepth neighbors size 3 start active)).testBit target with
    | false => exact Or.inr (Or.inl (sweepDepth_hit _ _ _ _ _ _ first second))
    | true => exact Or.inr (Or.inr (sweepDepth_hit _ _ _ _ _ _ second gone))

end W402.EndpointMasks

namespace W402.LongestPath
open SimpleGraph

def Diagram.exposes (d : Diagram) (order u : Nat) (front : List Nat) : Bool :=
  d.checkPath order (front ++ [u]) && ((front ++ [u]).all fun i => decide (i < order))

def Diagram.exposed (d : Diagram) (order u : Nat) (fronts : List (List Nat)) : Bool :=
  fronts.any fun front => d.exposes order u front

theorem Diagram.cover_exposed_endpoint {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    {d : Diagram} (real : d.Real R degree) (order : Nat) (u : Fin d.size)
    (fronts : List (List Nat)) (checked : d.exposed order u.val fronts = true)
    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ order)
    {w : V} (edge : R (real.name u) w) :
    ∃ i : Fin d.size, i.val < order ∧ real.name i = w := by
  obtain ⟨front, _, ok⟩ := List.any_eq_true.mp checked
  obtain ⟨path, below⟩ := Bool.and_eq_true_iff.mp ok
  have endpointEdge : R (d.label real (real.name u) u.val) w := by
    simpa only [Diagram.label, dif_pos u.isLt] using edge
  obtain ⟨i, member, same⟩ := Diagram.no_unnamed_endpoint_neighbor real (real.name u) path cap endpointEdge
  have small : i < d.size := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp path).2).1 i member)
  have before : i < order := of_decide_eq_true (List.all_eq_true.mp below i member)
  exact ⟨⟨i, small⟩, before, by simpa only [Diagram.label, dif_pos small] using same⟩

def Diagram.geometricOld (d : Diagram) (order : Nat) (u v : Fin d.size) (endFlag : Nat → Bool) : Bool :=
  decide (u ≠ v ∧ d.edge u.val v.val = false ∧ d.quotaRejects u v = false ∧
    (endFlag u.val = true → v.val < order) ∧ (endFlag v.val = true → u.val < order))

theorem Diagram.geometric_of_actual {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj G.degree)
    (order : Nat) (u v : Fin d.size) (endFlag : Nat → Bool)
    (covers : ∀ i : Fin d.size, endFlag i.val = true → ∀ w : V, G.Adj (real.name i) w →
      ∃ j : Fin d.size, j.val < order ∧ real.name j = w)
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y)
    (missing : d.edge u.val v.val = false) (actual : G.Adj (real.name u) (real.name v)) :
    d.geometricOld order u v endFlag = true := by
  have support (i j : Fin d.size) (edge : G.Adj (real.name i) (real.name j)) (yes : endFlag i.val = true) :
      j.val < order := by
    obtain ⟨k, bound, same⟩ := covers i yes _ edge
    simpa only [real.name.injective same] using bound
  apply decide_eq_true
  exact ⟨fun same => actual.ne (congrArg real.name same), missing,
    Diagram.no_quota_reject_of_adj G real u v actual near independent,
    support u v actual, support v u actual.symm⟩

def Diagram.namedMask (d : Diagram) (valid : Nat → Bool) : Nat :=
  W402.EndpointMasks.unionMasks ((List.range d.size).map (fun i => if valid i then 2^i else 0))

theorem Diagram.namedMask_bit (d : Diagram) (valid : Nat → Bool) (i : Fin d.size)
    (good : valid i.val = true) : (d.namedMask valid).testBit i.val = true := by
  apply (W402.EndpointMasks.member_unionMasks _ _).mpr
  refine ⟨2^i.val, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩, ?_⟩
  · simp [good]
  · simp only [Nat.testBit_two_pow_self]

def Diagram.precheck (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) (v : Nat) : Bool :=
  if h : v < d.size then d.geometricOld order u ⟨v, h⟩ flag else false

def Diagram.survivors (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) : Nat :=
  W402.EndpointMasks.sweepAll d.neighbors d.size u (d.namedMask (d.precheck order u flag))

def Diagram.expansion (d : Diagram) (order : Nat) (u : Fin d.size) (fronts : Nat → List (List Nat)) :
    List Diagram :=
  let flag := fun j => d.exposed order j (fronts j)
  let keep := d.survivors order u flag
  d.children u.val (d.markTest u) (decide (d.size < 21 ∧ flag u.val = false)) (fun j => keep.testBit j)

theorem Diagram.expansion_covers {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj G.degree)
    (order : Nat) (u : Fin d.size) (fronts : Nat → List (List Nat))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (floor : 2 ≤ G.degree (real.name u)) (short : (d.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21) (unmarked : d.marked u.val = false)
    (a b : V) (exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b)
    (separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∃ child ∈ d.expansion order u fronts, Nonempty (child.Real G.Adj G.degree) := by
  let flag := fun j => d.exposed order j (fronts j)
  have covers (i : Fin d.size) (yes : flag i.val = true) (w : V) (edge : G.Adj (real.name i) w) :
      ∃ j : Fin d.size, j.val < order ∧ real.name j = w :=
    Diagram.cover_exposed_endpoint real order i (fronts i.val) yes maximal edge
  apply Diagram.children_cover G real u _ _ _ floor short cap
  · exact Diagram.markTest_of_two G real u a b exceptions separated near unmarked
  · intro i missing actual
    have eligible : d.geometricOld order u i flag = true :=
      Diagram.geometric_of_actual G real order u i flag covers near independent missing actual
    have pre : d.precheck order u flag i.val = true := by
      simpa only [Diagram.precheck, dif_pos i.isLt] using eligible
    have named := Diagram.namedMask_bit d (d.precheck order u flag) i pre
    change (d.survivors order u flag).testBit i.val = true
    cases bit : (d.survivors order u flag).testBit i.val with
    | true => rfl
    | false =>
      have gone := W402.EndpointMasks.sweepAll_hit d.neighbors d.size u.val _ i.val named bit
      have hit : (W402.EndpointMasks.forbiddenEndpoints d.neighbors u.val).testBit i.val = true := by
        simp only [W402.EndpointMasks.forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
        rcases gone with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have actualLabel : G.Adj (d.label real (real.name u) u.val) (d.label real (real.name u) i.val) := by
        simpa only [Diagram.label, dif_pos u.isLt, dif_pos i.isLt] using actual
      have absent := Diagram.real_target_survives_cycles G real (real.name u) u.isLt free actualLabel
      rw [hit] at absent
      contradiction
  · intro room w edge unused
    apply decide_eq_true
    refine ⟨room, ?_⟩
    change flag u.val = false
    cases hit : flag u.val with
    | false => rfl
    | true =>
      obtain ⟨i, _, same⟩ := covers u hit w edge
      exact (unused i same).elim

end W402.LongestPath

namespace W402.EdgeMinimal

open SimpleGraph

theorem exists_tight_spanning {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b →
        quota a = Nat.card (H.neighborSet a) ∨ quota b = Nat.card (H.neighborSet b) := by
  classical
  let admissible (K : SimpleGraph V) := K ≤ G ∧ ∀ v, quota v ≤ Nat.card (K.neighborSet v)
  obtain ⟨H, small⟩ := exists_minimalFor_of_wellFoundedLT admissible
    (fun K : SimpleGraph V => K.edgeSet.ncard) ⟨G, le_rfl, good⟩
  have hH : H ≤ G ∧ ∀ v, quota v ≤ Nat.card (H.neighborSet v) := small.prop
  refine ⟨H, hH.1, hH.2, ?_⟩
  intro a b hab
  by_contra failure
  have aSlack := lt_of_le_of_ne (hH.2 a) (fun h => failure (Or.inl h))
  have bSlack := lt_of_le_of_ne (hH.2 b) (fun h => failure (Or.inr h))
  let J := H.deleteEdges {s(a,b)}
  have sub : J ≤ H := H.deleteEdges_le _
  have gone : ¬ J.Adj a b := by simp [J]
  have less : J < H := lt_of_le_not_ge sub (fun reverse => gone (reverse hab))
  have lostOne (v x : V) (edge : H.Adj v x)
      (eq : J.neighborSet v = H.neighborSet v \ {x}) :
      Nat.card (J.neighborSet v) = Nat.card (H.neighborSet v) - 1 := by
    change (J.neighborSet v).ncard = (H.neighborSet v).ncard - 1
    rw [eq, Set.ncard_sdiff_singleton_of_mem ((H.mem_neighborSet v x).mpr edge)]
  have feasible : admissible J := by
    refine ⟨sub.trans hH.1, ?_⟩
    intro v
    by_cases va : v = a
    · subst v
      have left := lostOne a b hab (by ext z; simp [J, hab.ne, and_comm])
      omega
    by_cases vb : v = b
    · subst v
      have right := lostOne b a hab.symm (by ext z; simp [J, hab.ne.symm, and_comm])
      omega
    have eq : J.neighborSet v = H.neighborSet v := by
      ext z
      simp [J, va, vb]
    exact (hH.2 v).trans_eq (by rw [eq])
  exact small.not_lt feasible (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono less))

theorem independent_high_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (bounded : ∀ v, quota v ≤ 3)
    (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b → 4 ≤ Nat.card (H.neighborSet a) → 4 ≤ Nat.card (H.neighborSet b) → False := by
  obtain ⟨H, sub, works, tight⟩ := exists_tight_spanning G quota good
  refine ⟨H, sub, works, ?_⟩
  intro a b edge aHigh bHigh
  rcases tight a b edge with aTight | bTight
  · have := bounded a
    omega
  · have := bounded b
    omega

end W402.EdgeMinimal

namespace W402
open SimpleGraph
abbrev Dyadic {V : Type*} (G : SimpleGraph V) :=
  ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G
end W402

namespace W402

open SimpleGraph

theorem mark_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 2 ≤ Fintype.card V) (few : M.card ≤ 2)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ a b : V, a ≠ b ∧ ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v := by
  classical
  have bound : 2 ≤ (Finset.univ : Finset V).card := by simpa using many
  obtain ⟨P, extend, _, size⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ M) few bound
  obtain ⟨a, b, ab, hp⟩ := Finset.card_eq_two.mp size
  refine ⟨a, b, ab, ?_⟩
  intro v va vb
  apply ordinary v
  intro h
  have inside := extend h
  simp [hp, va, vb] at inside

theorem missing_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (excluded : List V) (short : excluded.length < G.degree v) :
    ∃ w, G.Adj v w ∧ w ∉ excluded := by
  classical
  by_contra! bad
  have sub : G.neighborFinset v ⊆ excluded.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (bad w ((G.mem_neighborFinset v w).mp hw))
  have bound := (Finset.card_le_card sub).trans excluded.toFinset_card_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
  omega

theorem grow_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (xs excluded : List V) (names : xs.Nodup)
    (short : excluded.length < G.degree v) :
    (∃ w ∈ xs, G.Adj v w ∧ w ∉ excluded) ∨
    (∃ w, w ∉ xs ∧ G.Adj v w ∧ w ∉ excluded ∧
      (xs ++ [w]).Nodup ∧ xs.length < Fintype.card V) := by
  classical
  obtain ⟨w, edge, unused⟩ := missing_neighbor G v excluded short
  by_cases old : w ∈ xs
  · exact Or.inl ⟨w, old, edge, unused⟩
  · have fresh : (xs ++ [w]).Nodup := by
      rw [List.nodup_append]
      refine ⟨names, by simp, ?_⟩
      intro a ha b hb eq
      have bw : b = w := List.mem_singleton.mp hb
      exact old (eq.trans bw ▸ ha)
    have bound := Finset.card_le_univ (xs ++ [w]).toFinset
    rw [List.toFinset_card_of_nodup fresh, List.length_append] at bound
    change xs.length + 1 ≤ Fintype.card V at bound
    exact Or.inr ⟨w, old, edge, unused, fresh, by omega⟩

end W402

namespace W402

open SimpleGraph

theorem reduce_disconnected {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (notConnected : ¬ G.Connected)
    (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let C := G.connectedComponentMk r
  let H := G.induce C.supp
  let S : Finset C.supp := Finset.univ.filter fun x => x.val ∈ M
  have degree (x : C.supp) : H.degree x = G.degree x.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro y hy
    exact C.mem_supp_of_adj_mem_supp x.property hy
  let embed : C.supp ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have marks : S.card ≤ M.card := by
    have incl : S.map embed ⊆ M := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_map] using Finset.card_le_card incl
  have restrictedFloor (x : C.supp) : 2 ≤ H.degree x := by rw [degree]; exact floor _
  have restrictedOrdinary (x : C.supp) (notMarked : x ∉ S) : 3 ≤ H.degree x := by
    rw [degree]
    apply ordinary
    intro inM
    exact notMarked (Finset.mem_filter.mpr ⟨Finset.mem_univ x, inM⟩)
  let center : C.supp := ⟨r, (C.mem_supp_iff r).mpr rfl⟩
  have lower : 3 ≤ Fintype.card C.supp :=
    (restrictedFloor center).trans_lt (H.degree_lt_card_verts center)
  have missed : ∃ w, w ∉ C.supp := by
    by_contra! all
    exact notConnected ((SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
      ⟨r,fun w => C.reachable_of_mem_supp center.property (all w)⟩)
  obtain ⟨w,miss⟩ := missed
  have proper : Fintype.card C.supp < Fintype.card V := Fintype.card_subtype_lt miss
  obtain ⟨k,hk,cycle⟩ := ih C.supp H S lower proper (marks.trans few)
    restrictedFloor restrictedOrdinary
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G C.supp⟩⟩

end W402

namespace W402

open SimpleGraph

theorem loss_at_most_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) (w : V)
    (keep : ∀ x, G.Adj v.val x → x ≠ w → x ∈ s) :
    G.degree v.val ≤ (G.induce s).degree v + 1 := by
  classical
  let kept := G.neighborFinset v.val ∩ s.toFinset
  have same : kept.card = (G.induce s).degree v := by
    change (G.neighborFinset v.val ∩ s.toFinset).card = _
    rw [← SimpleGraph.map_neighborFinset_induce (G := G) v,Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree]
  have incl : G.neighborFinset v.val ⊆ insert w kept := by
    intro x hx
    by_cases eq : x = w
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · have inside := keep x ((G.mem_neighborFinset v.val x).mp hx) eq
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx,by simpa using inside⟩)
  have result := (Finset.card_le_card incl).trans (Finset.card_insert_le w kept)
  simpa only [SimpleGraph.card_neighborFinset_eq_degree,same] using result

theorem delete_adjacent_pair {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x y : V} (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (atA : ∀ z, G.Adj a z → z = b ∨ z = x) (atB : ∀ z, G.Adj b z → z = a ∨ z = y)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let s : Set V := {z | z ≠ a ∧ z ≠ b}
  let H := G.induce s
  let x' : s := ⟨x,xa,xb⟩
  let y' : s := ⟨y,ya,yb⟩
  let D : Finset s := {x',y'}
  have boundary (z : s) (w : V) (adj : G.Adj z.val w) (outside : w ∉ s) :
      (w = a ∧ z.val = x) ∨ (w = b ∧ z.val = y) := by
    by_cases wa : w = a
    · subst w
      exact Or.inl ⟨rfl,(atA z.val adj.symm).resolve_left z.property.2⟩
    · have wb : w = b := by
        by_contra ne
        exact outside ⟨wa,ne⟩
      subst w
      exact Or.inr ⟨rfl,(atB z.val adj.symm).resolve_left z.property.1⟩
  have floor (z : s) : 2 ≤ H.degree z := by
    have high := ordinary z.val z.property.1 z.property.2
    have loss : G.degree z.val ≤ H.degree z + 1 := by
      by_cases zx : z.val = x
      · apply loss_at_most_one G s z a
        intro w adj wa
        by_contra outside
        rcases boundary z w adj outside with ha | hb
        · exact wa ha.1
        · exact xy (zx.symm.trans hb.2)
      · apply loss_at_most_one G s z b
        intro w adj wb
        by_contra outside
        rcases boundary z w adj outside with ha | hb
        · exact zx ha.2
        · exact wb hb.1
    omega
  have high (z : s) (absent : z ∉ D) : 3 ≤ H.degree z := by
    have noOutside : G.neighborSet z.val ⊆ s := by
      intro w adj
      by_contra outside
      apply absent
      rcases boundary z w adj outside with ha | hb
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext ha.2))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hb.2))
    have eq : H.degree z = G.degree z.val := SimpleGraph.degree_induce_of_neighborSet_subset noOutside
    rw [eq]
    exact ordinary z.val z.property.1 z.property.2
  have few : D.card ≤ 2 := by
    simpa [D] using Finset.card_insert_le x' ({y'} : Finset s)
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  have many : 3 ≤ Fintype.card s := by
    have h := (floor x').trans_lt (H.degree_lt_card_verts x')
    omega
  obtain ⟨k,hk,cycle⟩ := ih s H D many small few floor high
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

theorem one_sparse_side {V : Type*} [DecidableEq V] (M A B : Finset V)
    (few : M.card ≤ 2) (disjoint : Disjoint A B) :
    (M ∩ A).card ≤ 1 ∨ (M ∩ B).card ≤ 1 := by
  have sep : Disjoint (M ∩ A) (M ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro v va vb
    exact Finset.disjoint_left.mp disjoint (Finset.mem_inter.mp va).2 (Finset.mem_inter.mp vb).2
  have incl : (M ∩ A) ∪ (M ∩ B) ⊆ M := by
    intro v hv
    rcases Finset.mem_union.mp hv with left | right
    · exact (Finset.mem_inter.mp left).1
    · exact (Finset.mem_inter.mp right).1
  have total := (Finset.card_le_card incl).trans few
  rw [Finset.card_union_of_disjoint sep] at total
  omega

theorem one_boundary_reduction
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      S.card ≤ 2 → (∀ x, 2 ≤ H.degree x) → (∀ x ∉ S, 3 ≤ H.degree x) → Dyadic H)
    (s : Set V) [DecidablePred (· ∈ s)] (z : s)
    (sideSmaller : Fintype.card s < Fintype.card V) (boundary : 2 ≤ (G.induce s).degree z)
    (closed : ∀ x : s, x ≠ z → G.neighborSet x.val ⊆ s)
    (marks : (M.filter fun x => x ∈ s ∧ x ≠ z.val).card ≤ 1)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : Dyadic G := by
  classical
  let H := G.induce s
  let rest : Finset s := Finset.univ.filter fun x => x ≠ z ∧ x.val ∈ M
  let marked := insert z rest
  let emb : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have incl : rest.map emb ⊆ M.filter (fun x => x ∈ s ∧ x ≠ z.val) := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    have data := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨data.2,x.property,fun e => data.1 (Subtype.ext e)⟩
  have restSmall : rest.card ≤ 1 := by
    simpa only [Finset.card_map] using (Finset.card_le_card incl).trans marks
  have two : marked.card ≤ 2 := (Finset.card_insert_le z rest).trans (Nat.succ_le_succ restSmall)
  have eqDegree (x : s) (xz : x ≠ z) : H.degree x = G.degree x.val :=
    SimpleGraph.degree_induce_of_neighborSet_subset (closed x xz)
  have minimum (x : s) : 2 ≤ H.degree x := by
    by_cases xz : x = z
    · exact xz.symm ▸ boundary
    · rw [eqDegree x xz]
      exact floor _
  have outside (x : s) (hm : x ∉ marked) : 3 ≤ H.degree x := by
    have xz : x ≠ z := fun h => hm (Finset.mem_insert.mpr (Or.inl h))
    rw [eqDegree x xz]
    apply ordinary
    intro hx
    apply hm
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x,xz,hx⟩)
  have size : 3 ≤ Fintype.card s := by
    have h := (minimum z).trans_lt (H.degree_lt_card_verts z)
    omega
  obtain ⟨k,hk,cycle⟩ := smaller s H marked size sideSmaller two minimum outside
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

theorem loss_at_most_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) (a b : V)
    (keep : ∀ w, G.Adj v.val w → w ≠ a → w ≠ b → w ∈ s) :
    G.degree v.val ≤ (G.induce s).degree v + 2 := by
  classical
  let kept := G.neighborFinset v.val ∩ s.toFinset
  have same : kept.card = (G.induce s).degree v := by
    change (G.neighborFinset v.val ∩ s.toFinset).card = _
    rw [← SimpleGraph.map_neighborFinset_induce (G := G) v, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  have incl : G.neighborFinset v.val ⊆ insert a (insert b kept) := by
    intro w hw
    by_cases wa : w = a
    · exact Finset.mem_insert.mpr (Or.inl wa)
    apply Finset.mem_insert_of_mem
    by_cases wb : w = b
    · exact Finset.mem_insert.mpr (Or.inl wb)
    apply Finset.mem_insert_of_mem
    have inside := keep w ((G.mem_neighborFinset v.val w).mp hw) wa wb
    exact Finset.mem_inter.mpr ⟨hw,by simpa using inside⟩
  have total := (Finset.card_le_card incl).trans (Finset.card_insert_le a (insert b kept))
  have inner := Finset.card_insert_le b kept
  rw [SimpleGraph.card_neighborFinset_eq_degree] at total
  rw [same] at inner
  omega

theorem delete_pendant_triangle_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x : V} (xa : x ≠ a) (xb : x ≠ b)
    (atA : ∀ z, G.Adj a z → z = b ∨ z = x) (atB : ∀ z, G.Adj b z → z = a ∨ z = x)
    (capacity : 4 ≤ G.degree x) (floor : ∀ z, 2 ≤ G.degree z)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let s : Set V := {z | z ≠ a ∧ z ≠ b}
  let x' : s := ⟨x,xa,xb⟩
  apply one_boundary_reduction V G {a,b} ih s x'
  · exact Fintype.card_subtype_lt (x := a) (by simp [s])
  · have loss := loss_at_most_two G s x' a b (fun _ _ wa wb => ⟨wa,wb⟩)
    change G.degree x ≤ (G.induce s).degree x' + 2 at loss
    omega
  · intro v diff w adj
    constructor
    · intro wa
      subst w
      exact diff (Subtype.ext ((atA v.val adj.symm).resolve_left v.property.2))
    · intro wb
      subst w
      exact diff (Subtype.ext ((atB v.val adj.symm).resolve_left v.property.1))
  · have empty : ({a,b} : Finset V).filter (fun z => z ∈ s ∧ z ≠ x'.val) = ∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,
        iff_false]
      rintro ⟨ha | hb,inside,_⟩
      · exact inside.1 ha
      · exact inside.2 hb
    rw [empty, Finset.card_empty]
    decide
  · exact floor
  · intro z absent
    exact ordinary z (fun za => absent (Finset.mem_insert.mpr (Or.inl za)))
      (fun zb => absent (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr zb)))

theorem delete_pendant_triangle_low {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x y : V} (ya : y ≠ a) (yb : y ≠ b) (yx : y ≠ x)
    (atA : ∀ z, G.Adj a z → z = b ∨ z = x) (atB : ∀ z, G.Adj b z → z = a ∨ z = x)
    (atX : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = y) (floor : ∀ z, 2 ≤ G.degree z)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let s : Set V := {z | z ≠ a ∧ z ≠ b ∧ z ≠ x}
  let y' : s := ⟨y,ya,yb,yx⟩
  have avoid (v : s) {w : V} (adj : G.Adj v.val w) : w ≠ a ∧ w ≠ b := by
    constructor
    · rintro rfl
      exact (atA v.val adj.symm).elim v.property.2.1 v.property.2.2
    · rintro rfl
      exact (atB v.val adj.symm).elim v.property.1 v.property.2.2
  apply one_boundary_reduction V G {a,b} ih s y'
  · exact Fintype.card_subtype_lt (x := a) (by simp [s])
  · have high := ordinary y ya yb
    have loss := loss_at_most_one G s y' x (fun _ edge diff =>
      ⟨(avoid y' edge).1,(avoid y' edge).2,diff⟩)
    change G.degree y ≤ (G.induce s).degree y' + 1 at loss
    omega
  · intro v diff w adj
    refine ⟨(avoid v adj).1,(avoid v adj).2,?_⟩
    intro wx
    subst w
    have last := ((atX v.val adj.symm).resolve_left v.property.1).resolve_left v.property.2.1
    exact diff (Subtype.ext last)
  · have empty : ({a,b} : Finset V).filter (fun z => z ∈ s ∧ z ≠ y'.val) = ∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,
        iff_false]
      rintro ⟨ha | hb,inside,_⟩
      · exact inside.1 ha
      · exact inside.2.1 hb
    rw [empty, Finset.card_empty]
    decide
  · exact floor
  · intro z absent
    exact ordinary z (fun za => absent (Finset.mem_insert.mpr (Or.inl za)))
      (fun zb => absent (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr zb)))

end W402

namespace W402

open SimpleGraph

theorem exhausted_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) (present : ∀ z ∈ S, G.Adj v z) (enough : G.degree v ≤ S.card) :
    ∀ z, G.Adj v z → z ∈ S := by
  classical
  have eq : S = G.neighborFinset v := Finset.eq_of_subset_of_card_le
    (by intro z hz; exact (G.mem_neighborFinset v z).mpr (present z hz)) (by simpa using enough)
  intro z edge
  rw [eq]
  exact (G.mem_neighborFinset v z).mpr edge

theorem degree_two_other {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a : V} (degree : G.degree v = 2) (edge : G.Adj v a) :
    ∃ b, G.Adj v b ∧ b ≠ a ∧ ∀ z, G.Adj v z → z = a ∨ z = b := by
  classical
  obtain ⟨b,adj,absent⟩ := missing_neighbor G v [a] (by simp [degree])
  have ba : b ≠ a := by simpa using absent
  have full := exhausted_neighbors G v {a,b} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | last
    · exact edge
    · exact (Finset.mem_singleton.mp last).symm ▸ adj) (by simp [degree,Ne.symm ba])
  exact ⟨b,adj,ba,fun z hz => by simpa using full z hz⟩

theorem degree_three_third {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b : V} (degree : G.degree v = 3) (ab : a ≠ b) (va : G.Adj v a) (vb : G.Adj v b) :
    ∃ c, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ ∀ z, G.Adj v z → z = a ∨ z = b ∨ z = c := by
  classical
  obtain ⟨c,adj,absent⟩ := missing_neighbor G v [a,b] (by simp [degree])
  have ca : c ≠ a := fun e => absent (by simp [e])
  have cb : c ≠ b := fun e => absent (by simp [e])
  have full := exhausted_neighbors G v {a,b,c} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | right
    · exact va
    rcases Finset.mem_insert.mp right with rfl | last
    · exact vb
    · exact (Finset.mem_singleton.mp last).symm ▸ adj) (by simp [degree,ab,Ne.symm ca,Ne.symm cb])
  exact ⟨c,adj,ca,cb,fun z hz => by simpa using full z hz⟩

theorem adjacent_defects_force_cycle {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (ab : G.Adj a b) (lowA : G.degree a = 2) (lowB : G.degree b = 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  obtain ⟨x,ax,xb,atA⟩ := degree_two_other G lowA ab
  obtain ⟨y,byEdge,ya,atB⟩ := degree_two_other G lowB ab.symm
  by_cases same : x = y
  · subst y
    by_cases high : 4 ≤ G.degree x
    · exact delete_pendant_triangle_high G ax.ne.symm xb atA atB high floor ordinary ih
    · have lower := ordinary x ax.ne.symm xb
      have three : G.degree x = 3 := by omega
      obtain ⟨z,xz,za,zb,atX⟩ := degree_three_third G three ab.ne ax.symm byEdge.symm
      exact delete_pendant_triangle_low G za zb xz.ne.symm atA atB atX floor ordinary ih
  · exact delete_adjacent_pair G same ax.ne.symm xb ya byEdge.ne.symm atA atB ordinary ih

end W402

namespace W402

open SimpleGraph

theorem delete_small_defect {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (positive : 0 < G.degree a) (degree : G.degree a ≤ 2) (ordinary : ∀ z, z ≠ a → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let s : Set V := {z | z ≠ a}
  let H := G.induce s
  let D : Finset s := Finset.univ.filter fun z => G.Adj a z.val
  let embed : s ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have few : D.card ≤ 2 := by
    have incl : D.map embed ⊆ G.neighborFinset a := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      exact (G.mem_neighborFinset a v.val).mpr ((Finset.mem_filter.mp hv).2)
    exact (by simpa only [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] using
      Finset.card_le_card incl : D.card ≤ G.degree a).trans degree
  have floor (z : s) : 2 ≤ H.degree z := by
    have high := ordinary z.val z.property
    have loss : G.degree z.val ≤ H.degree z + 1 := loss_at_most_one G s z a (fun _ _ h => h)
    omega
  have high (z : s) (absent : z ∉ D) : 3 ≤ H.degree z := by
    have closed : G.neighborSet z.val ⊆ s := by
      intro w adj
      rintro rfl
      exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj.symm⟩)
    have eq : H.degree z = G.degree z.val := SimpleGraph.degree_induce_of_neighborSet_subset closed
    rw [eq]
    exact ordinary z.val z.property
  obtain ⟨x,ax,_⟩ := missing_neighbor G a [] (by simpa using positive)
  let x' : s := ⟨x,ax.ne.symm⟩
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  have many : 3 ≤ Fintype.card s := (floor x').trans_lt (H.degree_lt_card_verts x')
  obtain ⟨k,hk,cycle⟩ := ih s H D many small few floor high
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

theorem delete_single_defect {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (degree : G.degree a = 2) (ordinary : ∀ z, z ≠ a → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  delete_small_defect G a (by omega) degree.le ordinary ih

theorem delete_from_min_four {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (ordinary : ∀ z, 4 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  let s : Set V := {z | z ≠ a}
  let H := G.induce s
  have high (z : s) : 3 ≤ H.degree z := by
    have low := ordinary z.val
    have loss : G.degree z.val ≤ H.degree z + 1 := loss_at_most_one G s z a (fun _ _ h => h)
    omega
  have floor (z : s) : 2 ≤ H.degree z := (by decide : 2 ≤ 3).trans (high z)
  obtain ⟨x,ax,_⟩ := missing_neighbor G a [] (by have := ordinary a; simp; omega)
  let x' : s := ⟨x,ax.ne.symm⟩
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  have many : 3 ≤ Fintype.card s := (floor x').trans_lt (H.degree_lt_card_verts x')
  obtain ⟨k,hk,cycle⟩ := ih s H ∅ many small (by simp) floor (fun z _ => high z)
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

theorem reduce_no_defects {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) (high : ∀ z, 3 ≤ G.degree z)
    (twoCase : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V), a ≠ b → ¬ H.Adj a b →
      H.degree a = 2 → H.degree b = 2 → (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) → Dyadic H)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  by_cases exist : ∃ a, G.degree a = 3
  · obtain ⟨a,three⟩ := exist
    obtain ⟨b,edge,_⟩ := missing_neighbor G a [] (by simp [three])
    let H := G.deleteEdges {s(a,b)}
    have atA : H.neighborFinset a = (G.neighborFinset a).erase b := by
      ext z
      simp [H,edge.ne,and_comm]
    have atB : H.neighborFinset b = (G.neighborFinset b).erase a := by
      ext z
      simp [H,edge.ne.symm,and_comm]
    have right : H.degree b = G.degree b - 1 := by
      have hb := (G.mem_neighborFinset b a).mpr edge.symm
      simpa only [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_erase_of_mem hb] using
        congrArg Finset.card atB
    have left : H.degree a = 2 := by
      have ha := (G.mem_neighborFinset a b).mpr edge
      simpa only [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_erase_of_mem ha,three] using
        congrArg Finset.card atA
    have rest (z : V) (za : z ≠ a) (zb : z ≠ b) : 3 ≤ H.degree z := by
      have eq : H.neighborFinset z = G.neighborFinset z := by
        ext w
        simp [H,za,zb]
      have degrees : H.degree z = G.degree z := by
        simpa only [SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card eq
      rw [degrees]
      exact high z
    have noEdge : ¬ H.Adj a b := by simp [H]
    have sub : Dyadic H := by
      by_cases low : H.degree b = 2
      · exact twoCase H a b edge.ne noEdge left low rest
      · apply delete_single_defect H a left _ ih
        intro z za
        by_cases zb : z = b
        · subst z
          have := high b
          omega
        · exact rest z za zb
    obtain ⟨k,hk,cycle⟩ := sub
    exact ⟨k,hk,cycle.mono_right (G.deleteEdges_le _)⟩
  · apply delete_from_min_four G seed _ ih
    intro z
    have one := high z
    have diff : G.degree z ≠ 3 := fun h => exist ⟨z,h⟩
    omega

end W402

namespace W402

open SimpleGraph

theorem delete_defect_at_large_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x : V} (ab : a ≠ b) (apart : ¬ G.Adj a b) (atA : G.degree a = 2)
    (ax : G.Adj a x) (spare : 4 ≤ G.degree x) (floor : ∀ z, 2 ≤ G.degree z)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G := by
  classical
  obtain ⟨y,ay,yx,all⟩ := degree_two_other G atA ax
  let s : Set V := {z | z ≠ a}
  let H := G.induce s
  let b' : s := ⟨b,ab.symm⟩
  let y' : s := ⟨y,ay.ne.symm⟩
  let D : Finset s := {b',y'}
  have loss (z : s) : G.degree z.val ≤ H.degree z + 1 :=
    loss_at_most_one G s z a (fun _ _ h => h)
  have same (z : s) (intact : ¬ G.Adj a z.val) : H.degree z = G.degree z.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro w adj
    rintro rfl
    exact intact adj.symm
  have minimum (z : s) : 2 ≤ H.degree z := by
    by_cases zb : z.val = b
    · rw [same z (by simpa [zb] using apart)]
      exact floor _
    · have high := ordinary z.val z.property zb
      have dropped := loss z
      omega
  have high (z : s) (absent : z ∉ D) : 3 ≤ H.degree z := by
    have zb : z.val ≠ b := fun h => absent (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    have zy : z.val ≠ y := fun h => absent (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h)))
    by_cases adj : G.Adj a z.val
    · have zx := (all z.val adj).resolve_right zy
      have large : 4 ≤ G.degree z.val := zx.symm ▸ spare
      have dropped := loss z
      omega
    · rw [same z adj]
      exact ordinary z.val z.property zb
  have few : D.card ≤ 2 := by
    simpa [D] using Finset.card_insert_le b' ({y'} : Finset s)
  have lo : 3 ≤ Fintype.card s := (minimum b').trans_lt (H.degree_lt_card_verts b')
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  obtain ⟨k,hk,cycle⟩ := ih s H D lo small few minimum high
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

theorem suffice_two_nonadjacent
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ 21 →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : Dyadic G := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ 21 →
      D.card ≤ 2 → (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H := by
    refine Nat.strong_induction_on n ?_
    intro k ih X _ H _ D count lo hi fewD floorH ordinaryH
    have small (Y : Type) [Fintype Y] (J : SimpleGraph Y) [DecidableRel J.Adj] (S : Finset Y)
        (size : 3 ≤ Fintype.card Y) (less : Fintype.card Y < Fintype.card X)
        (fewS : S.card ≤ 2) (minimum : ∀ z, 2 ≤ J.degree z)
        (rest : ∀ z ∉ S, 3 ≤ J.degree z) : Dyadic J :=
      ih (Fintype.card Y) (by omega) Y J S rfl size (by omega) fewS minimum rest
    have twoCase (J : SimpleGraph X) [DecidableRel J.Adj] (a b : X) (ab : a ≠ b)
        (far : ¬ J.Adj a b) (atA : J.degree a = 2) (atB : J.degree b = 2)
        (rest : ∀ z, z ≠ a → z ≠ b → 3 ≤ J.degree z) : Dyadic J := by
      have base (z : X) : 2 ≤ J.degree z := by
        by_cases za : z = a
        · subst z
          exact atA.ge
        by_cases zb : z = b
        · subst z
          exact atB.ge
        exact (by decide : 2 ≤ 3).trans (rest z za zb)
      by_cases conn : J.Connected
      · by_cases spare : ∃ w, (J.Adj a w ∨ J.Adj b w) ∧ 4 ≤ J.degree w
        · obtain ⟨w,edge,large⟩ := spare
          rcases edge with left | right
          · exact delete_defect_at_large_neighbor J ab far atA left large base rest small
          · exact delete_defect_at_large_neighbor J ab.symm (fun e => far e.symm) atB right large
              base (fun z zb za => rest z za zb) small
        · apply hard X J a b conn ab far atA atB lo hi rest
          intro w edge
          have other : w ≠ a ∧ w ≠ b := by
            rcases edge with left | right
            · exact ⟨left.ne.symm, fun eq => far (eq ▸ left)⟩
            · exact ⟨fun eq => far (eq ▸ right.symm),right.ne.symm⟩
          have low := rest w other.1 other.2
          have upper : ¬ 4 ≤ J.degree w := fun h => spare ⟨w,edge,h⟩
          omega
      · apply reduce_disconnected J {a,b} lo conn _ base _ small
        · simp [ab]
        · intro z hz
          have ne : z ≠ a ∧ z ≠ b := by simpa using hz
          exact rest z ne.1 ne.2
    obtain ⟨a,b,diff,rest⟩ := mark_two H D (by omega) fewD ordinaryH
    have fill {u v : X} (large : H.degree v ≠ 2)
        (outside : ∀ z, z ≠ u → z ≠ v → 3 ≤ H.degree z) : ∀ z, z ≠ u → 3 ≤ H.degree z := by
      intro z zu
      by_cases zv : z = v
      · subst z
        have := floorH v
        omega
      · exact outside z zu zv
    by_cases atA : H.degree a = 2
    · by_cases atB : H.degree b = 2
      · by_cases edge : H.Adj a b
        · exact adjacent_defects_force_cycle H edge atA atB floorH rest small
        · exact twoCase H a b diff edge atA atB rest
      · exact delete_single_defect H a atA (fill atB rest) small
    · have flipped := fun z (zb : z ≠ b) (za : z ≠ a) => rest z za zb
      have away := fill atA flipped
      by_cases atB : H.degree b = 2
      · exact delete_single_defect H b atB away small
      · apply reduce_no_defects H a _ twoCase small
        intro z
        by_cases zb : z = b
        · subst z
          have := floorH b
          omega
        · exact away z zb
  exact allN _ V G M rfl many cap few floor ordinary

end W402

namespace W402.LongestPath

private def collectRows (f : Nat → List Nat) : Nat → Nat → List (List Nat)
  | _, 0 => []
  | start, count+1 => f start :: collectRows f (start+1) count

private def lookupRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | head::_, 0 => head
  | _::rest, index+1 => lookupRow rest index

private theorem lookup_collect (f : Nat → List Nat) (start n i : Nat) :
    lookupRow (collectRows f start n) i = if i < n then f (start+i) else [] := by
  induction n generalizing start i with
  | zero => simp [collectRows, lookupRow]
  | succ n ih =>
    cases i with
    | zero => simp [collectRows, lookupRow]
    | succ i =>
      change lookupRow (collectRows f (start+1) n) i =
        (if i+1 < n+1 then f (start+(i+1)) else [])
      rw [ih]
      by_cases inside : i < n
      · rw [if_pos inside, if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg inside, if_neg (by omega)]

def Diagram.cachedNeighbors (d : Diagram) : Nat → List Nat :=
  lookupRow (collectRows d.neighbors 0 d.size)

theorem Diagram.cachedNeighbors_eq (d : Diagram) : d.cachedNeighbors = d.neighbors := by
  funext i
  unfold Diagram.cachedNeighbors
  rw [lookup_collect]
  by_cases inside : i < d.size
  · simp [inside]
  · simp [inside, Diagram.neighbors]

def Diagram.cachedSurvivors (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) : Nat :=
  W402.EndpointMasks.sweepAll d.cachedNeighbors d.size u.val (d.namedMask (d.precheck order u flag))

theorem Diagram.cachedSurvivors_eq (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) :
    d.cachedSurvivors order u flag = d.survivors order u flag := by
  unfold Diagram.cachedSurvivors Diagram.survivors
  rw [d.cachedNeighbors_eq]

def Diagram.cachedExpansion (d : Diagram) (order : Nat) (u : Fin d.size) (fronts : Nat → List (List Nat)) :
    List Diagram :=
  let flag := fun j => d.exposed order j (fronts j)
  let keep := d.cachedSurvivors order u flag
  d.children u.val (d.markTest u) (decide (d.size < 21 ∧ flag u.val = false)) (fun j => keep.testBit j)

theorem Diagram.cachedExpansion_eq (d : Diagram) (order : Nat) (u : Fin d.size)
    (fronts : Nat → List (List Nat)) : d.cachedExpansion order u fronts = d.expansion order u fronts := by
  unfold Diagram.cachedExpansion Diagram.expansion
  rw [d.cachedSurvivors_eq]

end W402.LongestPath

namespace W402.LongestPath

def uniqueImages (image : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | seen, i::tail =>
    !(seen.testBit (image i)) && uniqueImages image (seen ||| 2^(image i)) tail

private theorem fresh_of_unique (image : Nat → Nat) (xs : List Nat) (seen : Nat)
    (valid : uniqueImages image seen xs = true) {i : Nat} (member : i ∈ xs) :
    seen.testBit (image i) = false := by
  induction xs generalizing seen with
  | nil => simp at member
  | cons x xs ih =>
    have both := Bool.and_eq_true_iff.mp valid
    rcases List.mem_cons.mp member with same | tail
    · subst i
      cases h : seen.testBit (image x) with
      | false => rfl
      | true => simp [h] at both
    · have larger := ih (seen ||| 2^(image x)) both.2 tail
      rw [Nat.testBit_or] at larger
      cases h : seen.testBit (image i) with
      | false => rfl
      | true => simp [h] at larger

private theorem injective_of_unique (image : Nat → Nat) (xs : List Nat) (seen : Nat)
    (valid : uniqueImages image seen xs = true) :
    ∀ i ∈ xs, ∀ j ∈ xs, image i = image j → i = j := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    have both := Bool.and_eq_true_iff.mp valid
    have separate (j : Nat) (member : j ∈ xs) : image x ≠ image j := by
      intro same
      have absent := fresh_of_unique image xs (seen ||| 2^(image x)) both.2 member
      rw [← same, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true] at absent
      cases absent
    intro i first j second equal
    rcases List.mem_cons.mp first with hi | hi
    · subst i
      rcases List.mem_cons.mp second with rfl | hj
      · rfl
      · exact False.elim (separate j hj equal)
    · rcases List.mem_cons.mp second with hj | hj
      · subst j
        exact False.elim (separate i hi equal.symm)
      · exact ih (seen ||| 2^(image x)) both.2 i hi j hj equal

def Diagram.sparseEmbedding (s t : Diagram) (image : Nat → Nat) : Bool :=
  let indices := List.range s.size
  uniqueImages image 0 indices && indices.all fun i =>
    decide (image i < t.size ∧ (s.marked i = true → t.marked (image i) = true)) &&
      (s.neighbors i).all fun j => t.edge (image i) (image j)

theorem Diagram.embedding_of_sparse (s t : Diagram) (image : Nat → Nat)
    (valid : s.sparseEmbedding t image = true) : s.checkEmbedding t image = true := by
  have outer := Bool.and_eq_true_iff.mp valid
  have inj := injective_of_unique image (List.range s.size) 0 outer.1
  apply List.all_eq_true.mpr
  intro i hi
  have vertex := Bool.and_eq_true_iff.mp (List.all_eq_true.mp outer.2 i hi)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨vertex.1, List.all_eq_true.mpr ?_⟩
  intro j hj
  apply decide_eq_true
  refine ⟨inj i hi j hj, ?_⟩
  intro edge
  have member : j ∈ s.neighbors i :=
    Diagram.mem_neighbors.mpr ⟨List.mem_range.mp hi, List.mem_range.mp hj, edge⟩
  exact List.all_eq_true.mp vertex.2 j member

end W402.LongestPath

namespace W402.LongestPath

structure PackedBoard where
  size : Nat
  edges : Nat
  marks : Nat

def PackedBoard.diagram (b : PackedBoard) : Diagram :=
  ⟨b.size, fun i j => b.edges.testBit (22*i+j), b.marks.testBit⟩

private theorem bit_coordinate {i j u v : Nat} (hj : j < 22) (hv : v < 22)
    (hit : (2^(22*u+v) : Nat).testBit (22*i+j) = true) : i=u ∧ j=v := by
  have eq : 22*u+v = 22*i+j := by
    by_contra different
    rw [Nat.testBit_two_pow] at hit
    simp_all
  omega

private theorem bit_label {i u : Nat} (hit : (2^u : Nat).testBit i = true) : i=u := by
  by_contra different
  rw [Nat.testBit_two_pow] at hit
  simp_all

def flags (n : Nat) (test : Nat → Bool) : Nat :=
  W402.EndpointMasks.unionMasks ((List.range n).map fun i => if test i then 2^i else 0)

def edgeFlags (n : Nat) (test : Nat → Nat → Bool) : Nat :=
  W402.EndpointMasks.unionMasks ((List.range n).flatMap fun i =>
    (List.range n).map fun j => if test i j then 2^(22*i+j) else 0)

theorem flags_true {n i : Nat} {test : Nat → Bool} (hit : (flags n test).testBit i = true) :
    i < n ∧ test i = true := by
  obtain ⟨word, member, bit⟩ := (W402.EndpointMasks.member_unionMasks _ _).mp hit
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
  cases active : test j with
  | false => simp [active] at bit
  | true =>
    have eq : i = j := bit_label (by simpa [active] using bit)
    subst i
    exact ⟨List.mem_range.mp inside, active⟩

theorem edgeFlags_true {n i j : Nat} (cap : n ≤ 21) (hj : j < 22) {test : Nat → Nat → Bool}
    (hit : (edgeFlags n test).testBit (22*i+j) = true) : i<n ∧ j<n ∧ test i j = true := by
  obtain ⟨word, member, bit⟩ := (W402.EndpointMasks.member_unionMasks _ _).mp hit
  obtain ⟨u, hu, member⟩ := List.mem_flatMap.mp member
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
  have below := List.mem_range.mp hv
  cases active : test u v with
  | false => simp [active] at bit
  | true =>
    have eq : i=u ∧ j=v := bit_coordinate hj (by omega : v < 22) (by simpa [active] using bit)
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨List.mem_range.mp hu, below, active⟩

def PackedBoard.pack (d : Diagram) : PackedBoard :=
  ⟨d.size, edgeFlags d.size d.edge, flags d.size d.marked⟩

theorem PackedBoard.real_pack {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    {d : Diagram} (cap : d.size ≤ 21) (live : d.Real R degree) :
    Nonempty ((pack d).diagram.Real R degree) := by
  refine ⟨⟨live.name, ?_, ?_⟩⟩
  · intro i j hit
    have hj : j.val < 22 := by have := j.isLt; change j.val < d.size at this; omega
    exact live.holds i j (edgeFlags_true cap hj hit).2.2
  · intro i hit
    exact live.two i (flags_true hit).2

def PackedBoard.confirmTwo (b : PackedBoard) (u : Nat) : PackedBoard :=
  {b with marks := b.marks ||| 2^u}

def PackedBoard.addOld (b : PackedBoard) (u v : Nat) : PackedBoard :=
  {b with edges := (b.edges ||| 2^(22*u+v)) ||| 2^(22*v+u)}

def PackedBoard.addFresh (b : PackedBoard) (u : Nat) : PackedBoard :=
  let kept := b.edges &&& edgeFlags b.size (fun _ _ => true)
  let marked := b.marks &&& flags b.size (fun _ => true)
  ⟨b.size+1, (kept ||| 2^(22*u+b.size)) ||| 2^(22*b.size+u), marked⟩

theorem PackedBoard.real_confirm {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (b : PackedBoard) (u : Nat) (live : (b.diagram.confirmTwo u).Real R degree) :
    Nonempty ((b.confirmTwo u).diagram.Real R degree) := by
  refine ⟨⟨live.name, live.holds, ?_⟩⟩
  intro i hit
  apply live.two
  change (b.marks.testBit i.val || decide (i.val=u)) = true
  apply Bool.or_eq_true_iff.mpr
  change (b.marks ||| 2^u).testBit i.val = true at hit
  rw [Nat.testBit_or] at hit
  rcases Bool.or_eq_true_iff.mp hit with old | extra
  · exact Or.inl old
  · exact Or.inr (decide_eq_true (bit_label extra))

theorem PackedBoard.real_old {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (b : PackedBoard) (cap : b.size ≤ 21) (u v : Fin b.size) (live : (b.diagram.addOld u v).Real R degree) :
    Nonempty ((b.addOld u v).diagram.Real R degree) := by
  refine ⟨⟨live.name, ?_, live.two⟩⟩
  intro i j hit
  have hu := u.isLt
  have hv := v.isLt
  have hj : j.val < 22 := by have := j.isLt; change j.val < b.size at this; omega
  change ((b.edges ||| 2^(22*u.val+v.val)) ||| 2^(22*v.val+u.val)).testBit (22*i.val+j.val) = true at hit
  rw [Nat.testBit_or, Nat.testBit_or] at hit
  apply live.holds
  change (b.edges.testBit (22*i.val+j.val) || decide ((i.val=u.val ∧ j.val=v.val) ∨ (i.val=v.val ∧ j.val=u.val))) = true
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp hit with prior | backward
  · rcases Bool.or_eq_true_iff.mp prior with old | forward
    · exact Or.inl old
    · exact Or.inr (decide_eq_true (Or.inl (bit_coordinate hj (by omega) forward)))
  · exact Or.inr (decide_eq_true (Or.inr (bit_coordinate hj (by omega) backward)))

theorem PackedBoard.real_fresh {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (b : PackedBoard) (cap : b.size < 21) (u : Fin b.size) (live : (b.diagram.addFresh u).Real R degree) :
    Nonempty ((b.addFresh u).diagram.Real R degree) := by
  refine ⟨⟨live.name, ?_, ?_⟩⟩
  · intro i j hit
    have hu := u.isLt
    have hj : j.val < 22 := by have := j.isLt; change j.val < b.size+1 at this; omega
    let addr := 22*i.val+j.val
    change (((b.edges &&& edgeFlags b.size (fun _ _ => true)) ||| 2^(22*u.val+b.size)) ||| 2^(22*b.size+u.val)).testBit addr = true at hit
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and] at hit
    apply live.holds
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp hit with prior | backward
    · rcases Bool.or_eq_true_iff.mp prior with saved | forward
      · obtain ⟨edge,mask⟩ := Bool.and_eq_true_iff.mp saved
        obtain ⟨hi,hj,_⟩ := edgeFlags_true (by omega : b.size ≤ 21) hj mask
        exact Or.inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hi,hj⟩,edge⟩)
      · exact Or.inr (decide_eq_true (Or.inl (bit_coordinate hj (by omega) forward)))
    · exact Or.inr (decide_eq_true (Or.inr (bit_coordinate hj (by omega) backward)))
  · intro i hit
    change (b.marks &&& flags b.size (fun _ => true)).testBit i.val = true at hit
    rw [Nat.testBit_and] at hit
    obtain ⟨old, mask⟩ := Bool.and_eq_true_iff.mp hit
    exact live.two i (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (flags_true mask).1,old⟩)

end W402.LongestPath

namespace W402.LongestPath
open SimpleGraph

inductive BoardEdit where
  | confirm
  | old (v : Nat)
  | fresh
deriving DecidableEq

def BoardEdit.choices (size : Nat) (mark extra : Bool) (keep : Nat → Bool) : List BoardEdit :=
  (if mark then [.confirm] else []) ++
    (((List.range size).filter keep).map .old ++ (if extra then [.fresh] else []))

def BoardEdit.diagram (d : Diagram) (u : Nat) : BoardEdit → Diagram
  | .confirm => d.confirmTwo u
  | .old v => d.addOld u v
  | .fresh => d.addFresh u

def BoardEdit.packed (b : PackedBoard) (u : Nat) : BoardEdit → PackedBoard
  | .confirm => b.confirmTwo u
  | .old v => b.addOld u v
  | .fresh => b.addFresh u

theorem BoardEdit.choices_diagram (d : Diagram) (u : Nat) (m f : Bool) (keep : Nat → Bool) :
    ((choices d.size m f keep).map (diagram d u)) = d.children u m f keep := by
  cases m <;> cases f <;> simp [choices, diagram, Diagram.children, List.map_map, Function.comp_def]

private theorem old_inside (size : Nat) (m f : Bool) (k : Nat → Bool) (v : Nat)
    (h : BoardEdit.old v ∈ BoardEdit.choices size m f k) : v < size := by
  rcases List.mem_append.mp h with head | rest
  · cases m <;> simp_all
  · rcases List.mem_append.mp rest with old | last
    · obtain ⟨j, good, same⟩ := List.mem_map.mp old
      cases same
      exact List.mem_range.mp (List.mem_filter.mp good).1
    · cases f <;> simp_all

private theorem fresh_enabled (size : Nat) (m f : Bool) (k : Nat → Bool)
    (h : BoardEdit.fresh ∈ BoardEdit.choices size m f k) : f = true := by
  cases f with
  | true => rfl
  | false =>
    rcases List.mem_append.mp h with head | rest
    · cases m <;> simp_all
    · rcases List.mem_append.mp rest with old | last
      · obtain ⟨j,_,same⟩ := List.mem_map.mp old
        cases same
      · simp at last

def PackedBoard.choices (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List BoardEdit :=
  let d := b.diagram
  let flag := fun j => d.exposed order j (fronts j)
  let keep := d.cachedSurvivors order u flag
  BoardEdit.choices b.size (d.markTest u) (decide (b.size < 21 ∧ flag u.val = false)) (fun j => keep.testBit j)

def PackedBoard.children (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List PackedBoard :=
  (b.choices order u fronts).map (BoardEdit.packed b u.val)

theorem PackedBoard.original_children (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) :
    (b.choices order u fronts).map (BoardEdit.diagram b.diagram u.val) = b.diagram.expansion order u fronts := by
  unfold PackedBoard.choices
  rw [BoardEdit.choices_diagram, ← Diagram.cachedExpansion_eq]

theorem PackedBoard.covers {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : PackedBoard) (real : b.diagram.Real G.Adj G.degree)
    (order : Nat) (u : Fin b.size) (fronts : Nat → List (List Nat))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (floor : 2 ≤ G.degree (real.name u)) (short : (b.diagram.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21) (unmarked : b.diagram.marked u.val = false)
    (a c : V) (exceptions : ∀ v, G.degree v=2 → v=a ∨ v=c)
    (separated : ∀ x y, G.degree x=2 → G.degree y=2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x=2 → G.Adj x y → G.degree y≤3)
    (independent : ∀ x y, 4≤G.degree x → 4≤G.degree y → ¬G.Adj x y)
    (free : ∀ e : Nat, 2≤e → ¬ cycleGraph (2^e) ⊑ G) :
    ∃ child ∈ b.children order u fronts, Nonempty (child.diagram.Real G.Adj G.degree) := by
  obtain ⟨d,member,⟨placed⟩⟩ := Diagram.expansion_covers G real order u fronts maximal
    floor short cap unmarked a c exceptions separated near independent free
  rw [← b.original_children order u fronts] at member
  obtain ⟨edit,ok,rfl⟩ := List.mem_map.mp member
  refine ⟨BoardEdit.packed b u.val edit, List.mem_map.mpr ⟨edit,ok,rfl⟩, ?_⟩
  have size : b.size ≤ 21 := by
    have small := Fintype.card_le_of_injective real.name real.name.injective
    rw [Fintype.card_fin] at small
    exact small.trans cap
  cases edit with
  | confirm => exact b.real_confirm u.val placed
  | old v =>
    have within : v < b.size := old_inside _ _ _ _ _ ok
    exact b.real_old size u ⟨v,within⟩ placed
  | fresh =>
    have enabled := fresh_enabled _ _ _ _ ok
    have room : b.size < 21 := (of_decide_eq_true enabled).1
    exact b.real_fresh room u placed

end W402.LongestPath

namespace W402.EndpointMasks

def removeLast (row used active : Nat) : Nat :=
  (active ^^^ (active &&& row)) ||| (active &&& used)

def sweepRows (neighbors : Nat → List Nat) (masks : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, active => if active.testBit v then active ^^^ 2^v else active
  | 1, v, used, active => removeLast (masks v) used active
  | k+2, v, used, active =>
    if (active &&& used) = active then active else
      (neighbors v).foldl (fun left w =>
        if used.testBit w || left == 0 then left else
          sweepRows neighbors masks (k+1) w (used ||| 2^w) left) active

end W402.EndpointMasks

namespace W402.LongestPath

def PackedBoard.rowBits (b : PackedBoard) (i : Nat) : Nat :=
  if i < b.size then (b.edges >>> (22*i)) % 2^b.size else 0

theorem PackedBoard.rowBits_mem (b : PackedBoard) (i j : Nat) :
    (b.rowBits i).testBit j = true ↔ j ∈ b.diagram.neighbors i := by
  rw [Diagram.mem_neighbors]
  by_cases inside : i < b.size
  · simp only [PackedBoard.rowBits, if_pos inside, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true_iff, decide_eq_true_eq]
    change (j < b.size ∧ b.edges.testBit (22*i+j) = true) ↔
      i < b.size ∧ j < b.size ∧ b.edges.testBit (22*i+j) = true
    exact ⟨fun h => ⟨inside,h⟩, fun h => h.2⟩
  · simp [PackedBoard.rowBits, inside, PackedBoard.diagram]

def allBits (test : Nat → Bool) : Nat → Nat → Bool
  | 0, bits => bits == 0
  | fuel+1, bits =>
    if bits = 0 then true else
      let high := bits.log2
      test high && allBits test fuel (bits ^^^ 2^high)

theorem allBits_hit (test : Nat → Bool) (fuel bits i : Nat)
    (ok : allBits test fuel bits = true) (hit : bits.testBit i = true) :
    test i = true := by
  induction fuel generalizing bits with
  | zero =>
    have empty : bits = 0 := by simpa [allBits] using ok
    subst bits
    simp at hit
  | succ fuel ih =>
    by_cases empty : bits = 0
    · subst bits
      simp at hit
    · have pair : test bits.log2 = true ∧ allBits test fuel (bits ^^^ 2^bits.log2) = true :=
        Bool.and_eq_true_iff.mp (by simpa only [allBits, if_neg empty] using ok)
      by_cases last : i = bits.log2
      · simpa only [last] using pair.1
      · apply ih _ pair.2
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        simp [hit, Ne.symm last]

def PackedBoard.positiveEmbedding (s t : PackedBoard) (image : Nat → Nat) : Bool :=
  let indices := List.range s.size
  uniqueImages image 0 indices && indices.all fun i =>
    decide (image i < t.size ∧ (s.diagram.marked i = true → t.diagram.marked (image i) = true)) &&
      allBits (fun j => t.diagram.edge (image i) (image j)) 22 (s.rowBits i)

theorem PackedBoard.embedding_of_positive (s t : PackedBoard) (image : Nat → Nat)
    (ok : s.positiveEmbedding t image = true) : s.diagram.checkEmbedding t.diagram image = true := by
  apply Diagram.embedding_of_sparse
  have both := Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr
  refine ⟨both.1, List.all_eq_true.mpr ?_⟩
  intro i hi
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp both.2 i hi)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨row.1, List.all_eq_true.mpr ?_⟩
  intro j member
  exact allBits_hit _ _ _ _ row.2 ((s.rowBits_mem i j).mpr member)

def PackedBoard.included (s t : PackedBoard) : Bool :=
  decide (s.size ≤ t.size ∧ s.edges &&& t.edges = s.edges ∧ s.marks &&& t.marks = s.marks)

private theorem bit_of_inclusion {small large i : Nat}
    (within : small &&& large = small) (present : small.testBit i = true) :
    large.testBit i = true := by
  have same := congrArg (fun n : Nat => n.testBit i) within
  change (small &&& large).testBit i = small.testBit i at same
  simpa only [Nat.testBit_and, present, Bool.true_and] using same

theorem PackedBoard.real_included {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (s t : PackedBoard) (ok : s.included t = true) (placed : t.diagram.Real R degree) :
    Nonempty (s.diagram.Real R degree) := by
  have part : s.size ≤ t.size ∧ s.edges &&& t.edges = s.edges ∧ s.marks &&& t.marks = s.marks :=
    of_decide_eq_true ok
  let idx (i : Fin s.size) : Fin t.size := ⟨i.val, lt_of_lt_of_le i.isLt part.1⟩
  refine ⟨⟨⟨fun i => placed.name (idx i), ?_⟩, ?_, ?_⟩⟩
  · intro i j same
    exact Fin.ext (congrArg Fin.val (placed.name.injective same))
  · intro i j edge
    exact placed.holds (idx i) (idx j) (bit_of_inclusion part.2.1 edge)
  · intro i marked
    exact placed.two (idx i) (bit_of_inclusion part.2.2 marked)

end W402.LongestPath

namespace W402.EndpointMasks

private def removeOne (used active w : Nat) : Nat :=
  if used.testBit w || active == 0 then active else
    if active.testBit w then active ^^^ 2^w else active

private theorem removeOne_bit (used active w t : Nat) :
    (removeOne used active w).testBit t =
      (if used.testBit t = false ∧ w=t then false else active.testBit t) := by
  by_cases empty : active = 0
  · subst active
    simp [removeOne]
  · by_cases same : w = t
    · subst w
      cases hv : used.testBit t <;> cases ha : active.testBit t <;>
        simp_all [removeOne, Nat.testBit_xor, Nat.testBit_two_pow_self]
    · have other : (2^w : Nat).testBit t = false := by
        rw [Nat.testBit_two_pow]
        exact decide_eq_false same
      cases hv : used.testBit w <;> cases ha : active.testBit w <;>
        simp_all [removeOne, Nat.testBit_xor]

private theorem fold_remove_bit (used t : Nat) (xs : List Nat) (active : Nat) :
    (xs.foldl (removeOne used) active).testBit t =
      (if used.testBit t = false ∧ t ∈ xs then false else active.testBit t) := by
  induction xs generalizing active with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, ih, removeOne_bit]
    by_cases eq : head=t <;> by_cases contains : t ∈ tail <;>
      cases flag : used.testBit t <;> simp_all

private theorem last_eq (neighbors : Nat → List Nat) (masks : Nat → Nat)
    (rows : ∀ v t, (masks v).testBit t = true ↔ t ∈ neighbors v)
    (v used active : Nat) : removeLast (masks v) used active = sweep neighbors 1 v used active := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases done : (active &&& used) = active
  · have contained := congrArg (fun n : Nat => n.testBit t) done
    change (active &&& used).testBit t = active.testBit t at contained
    rw [Nat.testBit_and] at contained
    rw [sweep, if_pos done]
    cases a : active.testBit t <;> cases u : used.testBit t <;> cases e : (masks v).testBit t <;>
      simp_all [removeLast, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  · rw [sweep, if_neg done]
    change (removeLast (masks v) used active).testBit t =
      ((neighbors v).foldl (removeOne used) active).testBit t
    rw [fold_remove_bit]
    cases e : (masks v).testBit t with
    | false =>
      have absent : t ∉ neighbors v := by
        intro h
        have present := (rows v t).mpr h
        rw [e] at present
        contradiction
      cases a : active.testBit t <;> cases u : used.testBit t <;>
        simp_all [removeLast, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    | true =>
      have present := (rows v t).mp e
      cases a : active.testBit t <;> cases u : used.testBit t <;>
        simp_all [removeLast, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]

theorem sweepRows_eq (neighbors : Nat → List Nat) (masks : Nat → Nat)
    (rows : ∀ v t, (masks v).testBit t = true ↔ t ∈ neighbors v)
    (depth v used active : Nat) : sweepRows neighbors masks depth v used active =
      sweep neighbors depth v used active := by
  induction depth generalizing v used active with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact last_eq neighbors masks rows v used active
    | succ n =>
      rw [sweepRows, sweep]
      simp only [ih]

/-- Endpoints obtainable through one eligible intermediate. A loop at the
intermediate cannot be the second edge of a simple path. -/
def twoHopMask (row : Nat → Nat) (used : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws =>
    let rest := twoHopMask row used ws
    if used.testBit w then rest else
      let r := row w
      rest ||| (r ^^^ (r &&& 2^w))

private theorem twoHop_compose (r s used mark active : Nat) :
    removeLast r used (removeLast s (used ||| mark) active) =
      removeLast (r ||| (s ^^^ (s &&& mark))) used active := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [removeLast, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases r.testBit t <;> cases s.testBit t <;> cases used.testBit t <;>
    cases mark.testBit t <;> cases active.testBit t <;> decide

private theorem twoHop_fold (row : Nat → Nat) (used : Nat) (xs : List Nat) (active : Nat) :
    xs.foldl (fun left w => if used.testBit w || left == 0 then left else
      removeLast (row w) (used ||| 2^w) left) active =
    removeLast (twoHopMask row used xs) used active := by
  induction xs generalizing active with
  | nil =>
    change active = removeLast 0 used active
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [removeLast, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases active.testBit t <;> cases used.testBit t <;> decide
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    cases occupied : used.testBit w with
    | true => simp [twoHopMask, occupied]
    | false =>
      by_cases zero : active = 0
      · subst active
        simp [twoHopMask, occupied, removeLast]
      · simp [twoHopMask, occupied, zero, twoHop_compose]

private theorem fold_saturated (xs : List Nat) (used : Nat)
    (step : Nat → Nat → Nat) (h : ∀ w ∈ xs, used.testBit w = true) (a : Nat) :
    xs.foldl (fun left w => if used.testBit w || left == 0 then left else step left w) a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons]
    have hw := h w (by simp)
    simp only [hw, Bool.true_or, if_true]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) a

private theorem saturated (neighbors : Nat → List Nat) (row : Nat → Nat)
    (covers : ∀ v t, t ∈ neighbors v → (row v).testBit t = true)
    (k v used active : Nat) (full : row v &&& used = row v) :
    sweepRows neighbors row (k+2) v used active = active := by
  rw [sweepRows]
  split
  · rfl
  · apply fold_saturated
    intro w hw
    have h := congrArg (fun n : Nat => n.testBit w) full
    change (row v &&& used).testBit w = (row v).testBit w at h
    simpa only [Nat.testBit_and, covers v w hw, Bool.true_and] using h

def sweepPruned (neighbors : Nat → List Nat) (row : Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat
  | 0, v, _, active => if active.testBit v then active ^^^ 2^v else active
  | 1, v, used, active => removeLast (row v) used active
  | 2, v, used, active =>
    if (active &&& used) = active then active else
      removeLast (twoHopMask row used (neighbors v)) used active
  | k+3, v, used, active =>
    if (active &&& used) = active then active else
      (neighbors v).foldl (fun left w =>
        if used.testBit w || left == 0 then left else
          let marked := used ||| 2^w
          if row w &&& marked = row w then left else
            sweepPruned neighbors row (k+2) w marked left) active

theorem sweepPruned_eq_rows (neighbors : Nat → List Nat) (row : Nat → Nat)
    (covers : ∀ v t, t ∈ neighbors v → (row v).testBit t = true)
    (depth v used active : Nat) :
    sweepPruned neighbors row depth v used active = sweepRows neighbors row depth v used active := by
  induction depth generalizing v used active with
  | zero => rfl
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ j =>
      cases j with
      | zero =>
        by_cases h : active &&& used = active
        · simp [sweepPruned, sweepRows, h]
        · simpa only [sweepPruned, sweepRows, if_neg h] using
            (twoHop_fold row used (neighbors v) active).symm
      | succ k =>
        rw [sweepPruned, sweepRows]
        by_cases done : active &&& used = active
        · simp only [if_pos done]
        · simp only [if_neg done]
          apply congrArg (fun f => (neighbors v).foldl f active)
          funext left w
          by_cases skip : (used.testBit w || left == 0) = true
          · simp only [if_pos skip]
          · simp only [if_neg skip]
            by_cases full : row w &&& (used ||| 2^w) = row w
            · rw [if_pos full, saturated neighbors row covers k w _ _ full]
            · rw [if_neg full]
              exact ih w (used ||| 2^w) left

def sweepRowsDepth (neighbors : Nat → List Nat) (masks : Nat → Nat) (size depth start active : Nat) : Nat :=
  if depth < size then sweepPruned neighbors masks depth start (2^start) active else active

def sweepRowsAll (neighbors : Nat → List Nat) (masks : Nat → Nat) (size start active : Nat) : Nat :=
  sweepRowsDepth neighbors masks size 15 start
    (sweepRowsDepth neighbors masks size 7 start (sweepRowsDepth neighbors masks size 3 start active))

theorem sweepRowsAll_eq (neighbors : Nat → List Nat) (masks : Nat → Nat)
    (rows : ∀ v t, (masks v).testBit t = true ↔ t ∈ neighbors v)
    (size start active : Nat) :
    sweepRowsAll neighbors masks size start active = sweepAll neighbors size start active := by
  have covers (v t : Nat) := (rows v t).mpr
  simp only [sweepRowsAll, sweepRowsDepth, sweepAll, sweepDepth, sweepPruned_eq_rows neighbors masks covers, sweepRows_eq neighbors masks rows]

end W402.EndpointMasks

namespace W402.LongestPath

def PackedBoard.bitSurvivors (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) : Nat :=
  W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u
    (b.diagram.namedMask (b.diagram.precheck order u flag))

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by
  apply W402.EndpointMasks.sweepRowsAll_eq
  intro v t
  rw [b.diagram.cachedNeighbors_eq]
  exact b.rowBits_mem v t

end W402.LongestPath

namespace W402.LongestPath

def PackedBoard.fastChoices (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List BoardEdit :=
  let d := b.diagram
  let flag := fun j => d.exposed order j (fronts j)
  let keep := b.bitSurvivors order u flag
  BoardEdit.choices b.size (d.markTest u) (decide (b.size < 21 ∧ flag u.val = false))
    (fun j => keep.testBit j)

def PackedBoard.fastChildren (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List PackedBoard :=
  (b.fastChoices order u fronts).map (BoardEdit.packed b u.val)

theorem PackedBoard.fastChildren_eq (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : b.fastChildren order u fronts = b.children order u fronts := by
  unfold PackedBoard.fastChildren PackedBoard.children PackedBoard.fastChoices PackedBoard.choices
  rw [b.bitSurvivors_eq]

end W402.LongestPath

namespace W402.LongestPath.Fixed
open SimpleGraph

inductive Instruction where
  | pivot (vertex : Nat) (fronts : Nat → List (List Nat))
  | reference (earlier : Nat) (image : PackedBoard → PackedBoard → Nat → Nat)

abbrev Read := PackedBoard → Nat → Nat → Option (Instruction × Nat)

def decode (order : Nat) (read : Read) (d : PackedBoard) (position offset : Nat) :
    Option (SlotMemo.Action PackedBoard (PackedBoard → PackedBoard → Nat → Nat) × Nat) :=
  match read d position offset with
  | none => none
  | some (.reference earlier image, after) => some (.reuse earlier image, after)
  | some (.pivot u fronts, after) =>
    if inside : u < d.size then
      if d.diagram.marked u = false ∧ (d.diagram.knownRow ⟨u, inside⟩).card < 3 then
        some (.split (d.fastChildren order ⟨u, inside⟩ fronts), after)
      else none
    else none

def program (order depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Read) : SlotMemo.Program PackedBoard (PackedBoard → PackedBoard → Nat → Nat) where
  depth := depth
  destination := storeAt
  decode := decode order read
  embeds := fun previous current image => previous.included current || previous.positiveEmbedding current (image previous current)

theorem split_shape (order : Nat) (read : Read) (d : PackedBoard) (position offset after : Nat)
    (children : List PackedBoard) (found : decode order read d position offset = some (.split children, after)) :
    ∃ u : Fin d.size, ∃ fronts : Nat → List (List Nat),
      d.diagram.marked u.val = false ∧ (d.diagram.knownRow u).card < 3 ∧ children = d.fastChildren order u fronts := by
  cases data : read d position offset with
  | none => simp [decode, data] at found
  | some payload =>
    obtain ⟨instruction, next⟩ := payload
    cases instruction with
    | reference earlier image => simp [decode, data] at found
    | pivot label fronts =>
      by_cases inside : label < d.size
      · let u : Fin d.size := ⟨label, inside⟩
        by_cases good : d.diagram.marked label = false ∧ (d.diagram.knownRow u).card < 3
        · have pair : ((SlotMemo.Action.split (d.fastChildren order u fronts) : SlotMemo.Action PackedBoard (PackedBoard → PackedBoard → Nat → Nat)), next) =
              (SlotMemo.Action.split children, after) := Option.some.inj (by
              simpa only [decode, data, dif_pos inside, if_pos good] using found)
          have same : d.fastChildren order u fronts = children := by cases pair; rfl
          exact ⟨u, fronts, good.1, good.2, same.symm⟩
        · simp only [decode, data, dif_pos inside, if_neg good, reduceCtorEq] at found
      · simp [decode, data, inside] at found

structure Restrictions {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop where
  cap : Fintype.card V ≤ 21
  floor : ∀ v, 2 ≤ G.degree v
  exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b
  separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y
  near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3
  independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y
  free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G

theorem not_real_of_visit {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (order depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Read)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (fuel : Nat) (root : PackedBoard) (out : SlotMemo.State PackedBoard)
    (checked : (program order depth storeAt read).visit fuel root ⟨0, 0, .empty⟩ = some out) :
    ¬ Nonempty (root.diagram.Real G.Adj G.degree) := by
  let prog := program order depth storeAt read
  let real := fun d : PackedBoard => Nonempty (d.diagram.Real G.Adj G.degree)
  have covers (d : PackedBoard) (pos off : Nat) (xs : List PackedBoard) (next : Nat)
      (found : prog.decode d pos off = some (.split xs, next)) (live : real d) : ∃ x ∈ xs, real x := by
    obtain ⟨u, fronts, unmarked, short, rfl⟩ := split_shape order read d pos off next xs found
    obtain ⟨placed⟩ := live
    simpa only [PackedBoard.fastChildren_eq] using
      PackedBoard.covers G d placed order u fronts maximal (rules.floor _) short rules.cap
        unmarked a b rules.exceptions rules.separated rules.near rules.independent rules.free
  have transports (old current : PackedBoard) (image : PackedBoard → PackedBoard → Nat → Nat)
      (hit : prog.embeds old current image = true) (live : real current) : real old := by
    obtain ⟨placed⟩ := live
    rcases Bool.or_eq_true_iff.mp hit with included | mapped
    · exact PackedBoard.real_included old current included placed
    · exact Diagram.real_of_embedding (image old current)
        (PackedBoard.embedding_of_positive old current (image old current) mapped) placed
  exact (prog.visit_sound real covers transports fuel root ⟨0, 0, .empty⟩ out
    (by trivial) checked).2

theorem contradiction_of_complete_wire {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (depth fuel : Nat) (storeAt : Nat → Nat → Nat → Option Nat)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ 21 →
      ∃ out, (program order depth (storeAt order) (read order)).visit fuel (PackedBoard.pack (pathDiagram order))
        ⟨0, 0, .empty⟩ = some out) : False := by
  apply contradiction_of_checked_roots G a (rules.floor _) rules.cap
  intro order lower upper maximal
  obtain ⟨out, ok⟩ := checked order lower upper
  intro live
  obtain ⟨placed⟩ := live
  exact not_real_of_visit G rules order depth (storeAt order) (read order) maximal
    fuel (PackedBoard.pack (pathDiagram order)) out ok (PackedBoard.real_pack upper placed)

end W402.LongestPath.Fixed

namespace W402.LongestPath.Fixed
open SimpleGraph

theorem bounded_two_defects_of_wire (depth fuel : Nat) (storeAt : Nat → Nat → Nat → Option Nat)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ 21 →
      ∃ out, (program order depth (storeAt order) (read order)).visit fuel (PackedBoard.pack (pathDiagram order))
        ⟨0, 0, .empty⟩ = some out) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
      3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
      (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
      ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  intro V _ G _ M many cap few floor ordinary
  apply W402.suffice_two_nonadjacent ?_ V G M many cap few floor ordinary
  intro X _ H _ a b _ distinct apart atA atB _ capH ordinaryH nearH
  classical
  let quota (vertex : X) := if vertex = a ∨ vertex = b then 2 else 3
  have count_degree (graph : SimpleGraph X) [DecidableRel graph.Adj] (vertex : X) :
      Nat.card (graph.neighborSet vertex) = graph.degree vertex := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have bounded (vertex : X) : quota vertex ≤ 3 := by
    dsimp only [quota]
    split <;> decide
  have feasible (vertex : X) : quota vertex ≤ Nat.card (H.neighborSet vertex) := by
    rw [count_degree]
    by_cases marked : vertex = a ∨ vertex = b
    · rw [show quota vertex = 2 from if_pos marked]
      rcases marked with rfl | rfl
      · exact atA.ge
      · exact atB.ge
    · have otherA : vertex ≠ a := fun same => marked (Or.inl same)
      have otherB : vertex ≠ b := fun same => marked (Or.inr same)
      simpa only [quota, if_neg marked] using ordinaryH vertex otherA otherB
  obtain ⟨K, sub, keeps, independent⟩ :=
    W402.EdgeMinimal.independent_high_vertices H quota bounded feasible
  have minimum (vertex : X) : quota vertex ≤ K.degree vertex := by
    simpa only [count_degree] using keeps vertex
  have floorK (vertex : X) : 2 ≤ K.degree vertex := by
    have lower := minimum vertex
    dsimp only [quota] at lower
    split at lower <;> omega
  have ordinaryK (vertex : X) (otherA : vertex ≠ a) (otherB : vertex ≠ b) :
      3 ≤ K.degree vertex := by
    simpa only [quota, if_neg (not_or.mpr ⟨otherA, otherB⟩)] using minimum vertex
  by_contra absent
  have exceptional (x : X) (two : K.degree x = 2) : x = a ∨ x = b :=
    two_is_exception ordinaryK two
  have separated (x y : X) (hx : K.degree x = 2) (hy : K.degree y = 2) : ¬ K.Adj x y := by
    rcases exceptional x hx with ex | ex <;> rcases exceptional y hy with ey | ey
    · simpa only [ex, ey] using K.loopless.irrefl a
    · intro edge
      exact apart (sub (by simpa only [ex, ey] using edge))
    · intro edge
      exact apart (sub (by simpa only [ex, ey] using edge.symm))
    · simpa only [ex, ey] using K.loopless.irrefl b
  have near (x y : X) (hx : K.degree x = 2) (edge : K.Adj x y) : K.degree y ≤ 3 := by
    have related : H.Adj a y ∨ H.Adj b y := by
      rcases exceptional x hx with ex | ex
      · exact Or.inl (by simpa only [← ex] using sub edge)
      · exact Or.inr (by simpa only [← ex] using sub edge)
    exact (SimpleGraph.degree_le_of_le (v := y) sub).trans (nearH y related).le
  have rules : Restrictions K a b := {
    cap := capH
    floor := floorK
    exceptions := exceptional
    separated := separated
    near := near
    independent := by
      intro x y highX highY edge
      exact independent x y edge (by simpa only [count_degree] using highX)
        (by simpa only [count_degree] using highY)
    free := by
      intro exponent lower contained
      exact absent ⟨exponent, lower, contained.trans (IsContained.of_le sub)⟩
  }
  exact contradiction_of_complete_wire K rules depth fuel storeAt read checked

end W402.LongestPath.Fixed

namespace W402.LongestPath.Fixed

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

structure Packet where
  page : Nat → Nat
  opTree : Nat
  oldTree : Nat
  mapTree : Nat
  pathTree : Nat
  keepTree : Nat

def Packet.byte (p : Packet) (offset : Nat) : Nat :=
  digit 8 (p.page (offset/512)) (offset%512)

def Packet.bit (p : Packet) (offset : Nat) : Nat :=
  digit 1 (p.byte (offset / 8)) (7 - offset % 8)

def Packet.symbol (p : Packet) (tree : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0, offset)
  | fuel+1, offset, node =>
    let branch := digit 8 tree (2*node + p.bit offset)
    if branch < 128 then (branch, offset+1) else p.symbol tree fuel (offset+1) (branch-128)

def Packet.takeBits (p : Packet) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, acc => (acc, offset)
  | count+1, offset, acc => p.takeBits count (offset+1) (2*acc + p.bit offset)

def Packet.natural (p : Packet) (tree offset : Nat) : Nat × Nat :=
  let (width, next) := p.symbol tree 32 offset 0
  let (value, last) := p.takeBits width next 1
  (value-1, last)

def Packet.codes (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let (x,j) := p.natural p.pathTree i
    let (xs,k) := p.codes n j
    (x::xs,k)

inductive Step where
  | copy (old image : Nat)
  | pivot (vertex : Nat) (routes : List Nat)
deriving DecidableEq

def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if op = 23 then none else
    let (keep,_) := p.natural p.keepTree j
    if keep = 0 then none else some (keep-1)

def Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if op = 23 then
    let (slot,k) := p.natural p.oldTree j
    let (image,after) := p.natural p.mapTree k
    (.copy slot image, after)
  else
    let (_,k) := p.natural p.keepTree j
    if 75 ≤ op then (.pivot (op-75) [0], k)
    else if 50 ≤ op then
      let (count,h) := p.natural p.pathTree k
      let (routes,after) := p.codes count h
      (.pivot (op-50) routes, after)
    else if 26 ≤ op then
      let (route,after) := p.natural p.pathTree k
      (.pivot (op-26) [route], after)
    else (.pivot (op-2) [], k)

end W402.LongestPath.Fixed

namespace W402.LongestPath.Adaptive

structure SmallGraph where
  rows : List Nat
  marks : Nat

def SmallGraph.row (g : SmallGraph) (u : Nat) : Nat := g.rows[u]?.getD 0

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, bits => if bits = 0 then 0 else 1 + countBits fuel (bits &&& (bits-1))

def SmallGraph.degrees (g : SmallGraph) : List Nat := g.rows.map (countBits 21)

def SmallGraph.signature (g : SmallGraph) (degrees : List Nat) (u : Nat) : Nat :=
  (List.range g.rows.length).foldl (fun acc v =>
    if (g.row u).testBit v then
      let d := degrees[v]?.getD 0
      let flags := (if 1 ≤ d then 1 else 0) + (if 2 ≤ d then 32 else 0) +
        (if 3 ≤ d then 1024 else 0) + (if 4 ≤ d then 32768 else 0) +
        (if g.marks.testBit v then 1048576 else 0)
      acc + flags
    else acc) 0

def fits (lower upper : Nat) : Bool :=
  (List.range 5).all fun k => decide ((lower >>> (5*k)) % 32 ≤ (upper >>> (5*k)) % 32)

structure Domain where
  vertex : Nat
  degree : Nat
  mask : Nat

def SmallGraph.domains (s t : SmallGraph) (order : Nat) : List Domain :=
  let sd := s.degrees
  let td := t.degrees
  let xs := List.range s.rows.length
  let ys := List.range t.rows.length
  let ss := xs.map (s.signature sd)
  let ts := ys.map (t.signature td)
  xs.map fun i =>
    let degree := sd[i]?.getD 0
    let mask := ys.foldl (fun acc j =>
      if decide ((i < order ↔ j < order) ∧ degree ≤ td[j]?.getD 0) &&
          (!s.marks.testBit i || t.marks.testBit j) && fits (ss[i]?.getD 0) (ts[j]?.getD 0)
      then acc ||| 2^j else acc) 0
    ⟨i, degree, mask⟩

private def narrower (a b : Domain) : Domain :=
  let m := countBits 21 a.mask
  let n := countBits 21 b.mask
  if n < m ∨ (n = m ∧ a.degree < b.degree) then b else a

private def nthBit : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, mask, rank, offset =>
    if mask % 2 = 1 then
      if rank = 0 then offset else nthBit fuel (mask/2) (rank-1) (offset+1)
    else nthBit fuel (mask/2) rank (offset+1)

def assignMap (s t : SmallGraph) : Nat → List Domain → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _+1, [], _, acc => acc
  | fuel+1, a::as, code, acc =>
    let chosen := as.foldl narrower a
    let width := countBits 21 chosen.mask
    let j := nthBit 21 chosen.mask (code%width) 0
    let targets := (a::as).filterMap fun d =>
      if d.vertex = chosen.vertex then none else
        let available := d.mask - (if d.mask.testBit j then 2^j else 0)
        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available
        some {d with mask := neighbors}
    assignMap s t fuel targets (code/width) (acc ||| (j <<< (5*chosen.vertex)))

def imageWord (s t : SmallGraph) (order code : Nat) : Nat :=
  assignMap s t 21 (s.domains t order) (code-2) 0

def successors (g : SmallGraph) (p : List Nat) : List (List Nat) :=
  let n := p.length
  let last := p.getLast?.getD 0
  let first := p.head?.getD 0
  let right := (List.range (n-2)).filterMap fun i =>
    if (g.row last).testBit (p[i]?.getD 0) then
      some (p.take (i+1) ++ (p.drop (i+1)).reverse) else none
  let left := (List.range (n-2)).filterMap fun k =>
    let i := k+2
    if (g.row first).testBit (p[i]?.getD 0) then
      some ((p.take i).reverse ++ p.drop i) else none
  right ++ left

def finishPath (g : SmallGraph) (u : Nat) : Nat → List Nat → Option (List Nat)
  | 0, p => if p.head? = some u ∨ p.getLast? = some u then some p else none
  | depth+1, p => if p.head? = some u ∨ p.getLast? = some u then some p else
      (successors g p).findSome? (finishPath g u depth)

def selectPath (g : SmallGraph) (u : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel+1, code, p =>
    if code = 0 then (finishPath g u 2 p).getD [] else
      let paths := successors g p
      let remaining := code-1
      selectPath g u fuel (remaining/paths.length) (paths[remaining%paths.length]?.getD [])

def absolutePath (g : SmallGraph) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel+1, code, p =>
    if code = 0 then p else
      let last := p.getLast?.getD 0
      let follows := (List.range (p.length-2)).filterMap fun i =>
        if (g.row last).testBit (p[i]?.getD 0) then
          some (p.take (i+1) ++ (p.drop (i+1)).reverse) else none
      let paths := p.reverse :: follows
      absolutePath g fuel ((code-1)/paths.length) (paths[(code-1)%paths.length]?.getD [])

def front (u : Nat) (p : List Nat) : List (List Nat) :=
  if p.head? = some u then [p.tail.reverse] else if p.getLast? = some u then [p.dropLast] else []

end W402.LongestPath.Adaptive

namespace W402.LongestPath.Fixed
open W402.LongestPath.Adaptive (SmallGraph imageWord selectPath absolutePath front)

def fromBoard (d : PackedBoard) : SmallGraph :=
  let rows := (List.range d.size).map fun i => (d.edges >>> (22*i)) % 4194304
  ⟨rows, d.marks⟩

def Packet.read (p : Packet) (order : Nat) : Read := fun d position offset =>
  match p.step position offset with
  | (.copy earlier code, after) =>
    some (.reference earlier (fun previous current =>
      if code = 0 then id else if code = 1 then (fun i => if i < order then order-1-i else i)
      else digit 5 (imageWord (fromBoard previous) (fromBoard current) order code)), after)
  | (.pivot u routes, after) =>
    let g := fromBoard d
    let base := List.range order
    let paths := routes.map fun r => if u < order then selectPath g u 128 r base else absolutePath g 128 r base
    some (.pivot u (fun v => if u < order ∧ v ≠ u then [] else paths.flatMap (front v)), after)

def Packet.visit (p : Packet) (order : Nat) :=
  (program order 8 p.destination (p.read order)).visit 128 (PackedBoard.pack (pathDiagram order)) ⟨0, 0, .empty⟩

theorem Packet.exists_of_visit (p : Packet) (order : Nat) (checked : (p.visit order).isSome = true) :
    ∃ out, (program order 8 p.destination (p.read order)).visit 128 (PackedBoard.pack (pathDiagram order))
      ⟨0,0,.empty⟩ = some out := by
  change ∃ out, p.visit order = some out
  cases run : p.visit order with
  | none => simp [run] at checked
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Fixed

namespace W402.LongestPath.Fixed.P03

private def page (_i : Nat) : Nat :=
  0xa0

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 3).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P03

namespace W402.LongestPath.Fixed.P04

private def page (_i : Nat) : Nat :=
  0x20

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4e4b, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 4).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P04

namespace W402.LongestPath.Fixed.P05

private def page (_i : Nat) : Nat :=
  0x00a2

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P05

namespace W402.LongestPath.Fixed.P06

private def page (_i : Nat) : Nat :=
  0x2887982e037d26f03fdfb2

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4f4e8450834c824b8117, 0x100, 0x2008101, 0x0, 0x1020081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  0x00269036378f543e76688c1fcafb270ee9b65fafdf501f2f98

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1d1c4e86855084514c4b83828117, 0x1008102, 0x2000181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  0xca7d92c52200ac2cc5e8b93345a544a59fa99fd51c1e32cd33a4f8cbf4db555df427fcc98bde

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d204f894b8852871d1c854e84514c8386828117, 0x20181, 0x402830003820181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  0x40121ce23a932c4811b27f2a2f758abb1ee5a1d56f7995f8c55bf74b7c5ffa7b9f3698

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x50524d1e4f868785844c534b83828117, 0x1008102, 0x30181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  0xe82c060e1a5ca730fdc3528d25a0802002f3bbf54fa2e3e5853a3a3c5d5babc2f88baec2f4e2e2abc8b95e5915590309d208802ee1eea58507bff48703cb7ff7bf6f5c3a7c496d659f15bdc8b42be612af3e76afb2a59b22b9b79bcb469072d2e861cd26c4571484357b0061bfb9ead6

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x51508d4f548c1f1e218a89534b888b874e4d201d85844c8386828117, 0x104830002038281, 0x4050384830282008101, 0x3020181, 0x104038382028100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  0xac96d9ad58631443e8f38b644682609514ed6ca545d0269498a429a6d0fec11563305bf39e8d686231eddf859840ac11f3d27d2b5c483b33df68c83f45234512d42b3c02eef33a02dbee0c928cf82bb22f7ddd8c1ed36fa866a40ab3548a45186787c579ef8bedfbef53c099f5b626453166dbfee44b60cc98f5a6c0248be0bbade9e21b7954a69e7a859ff4e9c2194e10fb722c329a939fa1bcaa97c9fd239db4bbaf71f8afc770d76e2a6c094e4ba95349bbfb1a5fc29f62692eede1bfd1ee81e7

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x524c1d4b9291231f4f8f508e514e8d8c4d228b8a908921201c531e8685548784558388828117, 0x30182000281, 0x20405038384820181, 0x2030181, 0x30102820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (i : Nat) : Nat :=
  (if i < 1 then 0xf21ebb6ea6b353383f1e216ef00c0a5bece8c2d8d2ed155dde61db55cf9d851911f2a30ba3fb516071631f0b4be311f271cb42d9cf489becc3d485d47dc8f00a2c1a8fb0f6b590f2a30bc72c2ef6b19022e4cb5f16ce75b6dcd15bb1ead1ad302216a02fecefaf72c1d80bd57bbb15c616a04579d3169e067aad1ec5d39d8555995a889f8525232ec5c7c6974c0036f8e956249af892af2caef7331c48f26f6db73e3695167f7dc428ad616da28b6ddd5e81e575cb8644e87ef011672fdeb7ef6cac82a2fbb95b22ec1dc287f7e1fdfc8669f6ed3b9b127458eef60e4136edefc3a4de9bb8ffa66a89ae6e4f15565797e2f1f4dbb0e1d5707ca9b291a4b8148f97de8815235e0d3b3c48dfdaea59b5a2da4d6d6a8318ba7b4b3d63c16c662e380ffedc66a0b5e71c6543b583b91c10fa61803874d43337c10ceaddedbfe69fcd09ab2c3844bf61397a170a06da7025b4ec5008ca1bb0fa34f628e1bfb5635f9bbc66d16febbbd6631068e811427a6b870e7df5af59d21b3af45d68042f26af8523d45dc8e6f03688c3a1ddcbb30731ccf5f16a359f8045593c5237009686707bf1fe802a4761602327907af86586c552618af358958a79eacffd54318f0b634eb7884d60147f340362ab6935725763d3c553f5e1a2c5358e52f1d1b461a03cab69402c4cee6a358d4c574ec5470b16d7b0a99c8a8f162cca175be626691fda6e else 0x5074dd2536d80eba7745d9c37e37d8)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x512295204c944b4f4d2192919390241f8e55528d54231b8b1e8a1d898c888f874e1c85505384568386821781, 0x301028300048281, 0x706048605858403000283828101, 0x20482030181, 0x401028382030081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  (if i < 1 then 0x81720cd774c3324c6b6d3ac7a5a946c43cb1fed467999f789e6926c433c8e6601fcf563578192be6189e8a6d719a22cfc075ca35586e45f398223a6886e34016c90af86c16079b95a1514f838f73c229e23798019378bc79bdea3909cf38589f7090b498936a5d001c9f13e7e06eee57bd3e10f0a5ac3e1d726ab60ca845a2a006c56e61fb8a627d2c85e07d45b13658b2c1419a7bdbb248d3f78acdcb224d9a360d260542fe11a4b9e918c7171aeae33ba17bf4bebcf69f66defff48a53f01473c549c5cb1c5387cbdcc353da88e6e4e5b96a03e414ffa5e2bfedfefd7d86ef63c2d95f69aacb55fb7f8b9efeb7f2c46fefc87f5c353a8bf9bf6fd534ddecbffc37277ea4caa132257ff5e784f17d2cb6dea7db17e5395a70eb93e4cb31386f7592ecd769a52249f13927f1b573927312ffad7be7dc2af9f384f358dd2b9d13ab643fb906f7efb09c244ceb7be7f49cd3557abb15a7fdecef545b6b7d72faba1996f34c7f6fb5757d8e652a19a1d7ed7098c4fff7b86cc43f0b35f9baddddde605e5813edbd279ed53261eedb1a0cc0e1ccd6c5e884fa7909d3ba97b9b59ded30fd9d79ccb749384ceb5ee6d676b65b3deb8dd179a5bce02b732af71e238bf827ea394abef98add3bf3c4d7d2ddb2ccf1eaa4fa41fee3540d55eea5dbdad50ef577e529df26764ba1ca3d755fdbdaa5feb67ce5436d5f59a52af39ce85942a3 else 0x20861ae698e12201d32d9f5c9355658e7210d1c31d67ec543ebefab89f435103470e0d29f3333416d711a6ca44e411c6cd8c19470d5c6c2d5625d91f23aec53814357068e49aacf2b650598549475beb8853652622d218e30705a8818bad758c11abb816075003474ec6c9b5ec3754ae714d325af5fb6c1e6af5064b5ba355f5ac4c19133500a825616ea336d752c525407c400d5cbaee3056710d80e3bddba18ccb564139a2518e496db0d6ae4979ad816ca9acd6606babd632df066be9bab4f244e4d4e08e1a6c2d51d4e65a9b0a3fa9855a4bfcdf608ef750d454adcdb56436c8ba06a8a9aaea0b151f03a0a8a56b275b2bc7c47c63b1e8394d501465aa2a2ff3b290ac7a9dbfdacf3336e20574ad685563c24f45aa0038ee77d9abe6ca996036a8da1574cf50a51b68ee41f5e102ba235895492392555c26abd73dea1bdc81e67938ac72d8ffddac5a453d9b8d028987837089eb0dea927190775b5a9117aa5a5579556f72321ec3197280aa27ce6fc5389781595555cfc57aa0402de67a62f2d7002894af08d76f52249e56840bd7864bf424706300144a16c1d2f5bd22f0b208972e5c1b8eb9d7c196fc5a891154bd7eddcaaa44cfb4)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f5522979653564d1b1c20939492959151258f248e4f548d4e1e4c8b8c8a9089231d8752504b21858684835788828117, 0x402030182008381, 0x203070605850484830086828101, 0x70605850484038382028101, 0x1050284038382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  (if i < 2 then (if i < 1 then 0x8c5d4bdc77a6be33da6f8ec5acf1b1f1953ab68ba8d17e67b97c4ca5b395c9b2959f0d25dd66d1a8d3b7f9381a7e92790c6e7a92cfb849961871b464593d4179c16327e13c3b899de4ed64d9799f7876de2769631b7fa74fbc2ad6e9935c93f1f1ecd4b1939f2c68b21ccae864dcf84a4d5972a7e37c9dd0840ea9d331f7f88e27be716fc8b1ae37dbc66b3c8ee7de75634b6232def898da385a7917a8afbca64e7e35be86933b6fbe16ea2b91be8a3de6b5af4312dee3bc2ed2c9e7906af19438221d2db962271edf69af2125f0ce6792b5249e1a5f43c20912778b67c80dc787e966736b1b1fef295960b71be254164f65ba3ac80d9bb23863191c9f146e9cc36d079ee3d509e771d522d4e47356d19ac5978bb83144ce6a32d85cc8bc8ecb3ae15c2c4e9da0132dc714ae5292077bb160f164e940055aac9e0a7aa06f132b4e56532c58bc59b194a0034d564f07ddd2836d7d97b9264133076a022ca698bacdaf3c5a3bd50de7d86e3ca4ece52e9c7933e9346ef337af43784d9d7c1e92459ddcf99bd7d915e70defc9a59c56bcaeeb38632bdee13d89ec38f33787b47ccb3a791da64e7e07d0e3691d973575c239a42beebbbecb8b489302ba932dfffb0eb696e3dd067b0eb3ecd5586e3c33c339e1bd2a2a9e55946e54a35545f554d3337d0bf67cac3137795d155514cf4a37aad1aa7aaae999bef558e69d9dbae7bcbd else 0xc19423c383347b83347ffde5ef897ccce01a4672283fa4a51f6de9b1ee3fcb1bfffe99ff03de5d3a5807e87e175bea41ba662c70f2ff10d3ea997c1ee44b9fe79f381934c7fe86e4f1691ee76bf27eb2ff0c17ca957efe46f1330f921ed9e4fe820f00cce51ee596fb9ddd27d172c63cf35ce907e5e8118efdff99b00d12f6a3343f7ef9edc7278acbe713de41cae7ff93bf4139e63255690ae5e0a847dce1d83ffc058264c5d238f8ff857f02df62a025d9c5e2396dbb785e78bcf0f8e4940b9ab5e4a43d04f51de59ad5633814dd776c094ae9cdc22d49e107e5a2b5b4a42d2d0a9547ba72f5deb1e8f2d892a6d0426fd62cdc5227600b64ae5c836225f6212f66705313d36ceb71821fbce02ba7eb31832d0c453b7adcb811aeb1378925419f057fc3378011e3457a3ce451362bd7f136caadc54f56d663e437bb46f8c9d2968dea63c51856654493d9c338c3536c0b75a2d2ddf6b1ecd11a65b878de355d9238b700db83f4dded6edfaedd6d7be4ca6d3b0f1b6a57f7b1e7031c2e6e271b7b3e855cf9caed4ee561db66b673e6098efc0c4f934199d5b45df79c3a2813529bf99cbe5d8d77dddcefa76f57fbcc3b9edb7873d69535dd1ccee59a55f3b4cce7ac66d53c2df7fb59ed6810d67755158bf338e785711c5efb58e9c32be3183867dc8f77bfed3b33eea7f46dbb28a53b63784d0989c7b99de1b5cfb87b51f794) else (if i < 3 then 0xb3c42f802bdee33df9dc2e805d54bff2afdf1637953605e0626191472445d2b65c3a509ebff037955fe2a1fc335b7871130d3b18c7fa158f501afa64ff17e9572485fbca6d9be458178e05af4e12d4627d23bff67d2e3f765c94334f85e117afe977af72bcbc9c4bbbaf7f86fce920e84f1d20d9f0cfadbfb4eaa473c12b19792aa66587572681a7e2066cf9958f785452b5640f67e400b98da445cd6824aca78ed17ac183ff6a8e90e13c5c4cfeca0773dfb6fb74fbfde0915e0fda2bd9ffc5e7413979e05c32a31751621ee0dc3ce0aff4582e198bf5cabfc2891e3cd70bca0017d8f57ff3fc15ee3f04a35f71be99bd887a3e1f1c292cc0af7d2a7ab89a3735ff8573ba837990f478afe4ae0fc045e597f625ec075ce1ffe4f30b9a449dbccb3c204ac993fab05fa223bdbecfaf7efdbb57e8b939b4d45cf027631e24f995f4a03fb9032e3edfefff277fa3d77b318f63808bfe7d9f6e38cffb6a802dbf22a91ee691dff10160c7ef57fa3b181db05b8f7df2f2f216808bcb7744523d86a33cdd776c230994c7843c9d027071c923921aa991eabda33c5d1e91b46da47dede52f0d8ed49ffdda9707d75343fe220f7e58a5bc98c1343cc34b89d1a33a54876bbcb3ff548f672df9c6f3519dc3c420d5ebef7967e3313e06a9b93d8fc420615d3bf17c826284399b996eb1d32c3cbf6e7cf7bfbfd9f89ee286ef2cd087b9ee else 0x00325488a3c38732d668c194845226a93475512f8c7d2f0623522489318a44086cec6b2fdb09e16281060e852ac357de76f53262b09e116fcc7146db8af58ac7022d7e89bf92ca4e514829ad1f170b341c147551af4c35af7ac5d0d3326ab09e112b964418174b8b9606a0818b5f122b4f912e290db040c301a7d2d425eb93575d007b91be90ee006828cd1ec9024dd3f492113183af01d9d7c729f1c8b7ed4e4fa35f32f2613d11461c892091022cd0705277344da5a9eedc03479e168f74d9beeaa8b4878957a5611c7be5632f7629a5f2be1881d630c6c63b28a7cd5ff1fad0d60b23eed549e07d11aa6ff157243d5fda977cc8977ea1bfba453d7f44a0012e68ebb52eea31f317903431e671adcb4a438f69efa08febbdde2579797b3ca0bdcb4b4bfeb8edd52e800bfbe8fb47af1e3741eef44a17c0d50dfb36eaf2cba356e569889fbf9737a71ceb4b3c3209e87b505f565f505fe8dfe39b8b7c0a8b1d175c224963ab785fe02ff8a57ec92d425d702987b18c782349f3cbbbecef518de7b92f481260815f926593b45eeb920fe50209fb41ef4bf2f90be6b00fcc8e38662fd5976a96a7))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1c994e26561b974c969895255422579392949120238f1d1e51218d8e8c908b524b8924535088871f4f8555868483588a828117, 0x5010284048303008281, 0x607058604858402030083828101, 0x60705858404028382038101, 0x5018402830382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0x6fa7bf8694669aa985ed52bad77f5b97ae3e528ffe52ac7e5dda5a69db37a6b8f43698b4e71fbd67796bfa75d30cdb39b0fd23cf34c7c09d4d3a0b2635e493e61c636af9b793beb445e06cc0dc97eddb095355e9ef7db36a122399e8f70265eae722ade5d3f36376a0df6cda46c7709aa995b36c69f6ecf6c47cfdbd3cd96bc2395f7fef938defb489e21ef6458a49a7e5321752cf9ed3bebf5448176cd4b3e7a41a5f2953bf53a43daeb7f59d2addf7b8fdb657dbfadade9fa6d99132556ad4efd468df08d7e351adef14e9dec7edb7bddae62b52cfb53d3dc3bc67da9ab338eec1d9f5cbe0311e067fd1902617751dce0f0793866f38bbee96a53aa56cc69464e63db3bfa86b2429fd0623195d1423e9161f4375aa539bb22e5bd982490d2d3ed3f2ae277db30633fdbde59fb1cbbecf2d9d455ad1476a625a52fa826f5d5a73f1fbfe969c52c8ca78be70fe9e577a5a45c799ea862fd5a99575d99664ffa2759b0978f713d04665168427a978d926e05bd2df4b959e702ee9a7ec172b6b954da7e89f6f3841f1604e542b793c6930293465afa486395dca704e9a7f5ebccc84df3f6932de7fd276c2ffa4094b7cbe7ef1fa21f5f6a9fed487e48b77dfa776d41eaffad49bf6fec5179cbcc752e2934836a4a4ae1faf5fbd7dbe528f79a93e25e4de5fedaabdfa7fa91eb5f7ebbfa3fc6a4ed44c748946caae67b45621dcb8 else 0xbfb5301c2f751ab3b39f300dd48f3138069604a3f3e5cb97fd34583add0bb7c8a4d7ebe9bbad146136fddf93d37f4710ee4ada713e8cba9276acff95b10b074bd21ef35d269a9db2867ffaa7149f0cfff864f8bf753ad92049f974feedcc47addba47fb7ce5bebbcf3e9ef13eb9850fead7d644251e9d652948d7f0968adc5c792fe276d5b5b92b184dfbe5b6b59a426ab7f3f8556760a2ce1dcf717035311034b4a4b9c7f3bdda653ea6e93547c7faf83a5c1d2e9adbbcdc91ebc50bd24567f8f430fb2cae6c0b43f4dfa370c77542f49815f3853ead83f611844857f4a7f8f8595381fb174c22e59c8fa2153f88fac40da765e078bd813360e963f35ccfb1deb9d609eda6e63dd90fb97531b573e8a5ab709eb391afeb1b0a4fc175bcc6f87a2d66dd27fc50cfffdfde5e96fc2f762fed3f693fedbb417b3853fb2ff3b71a70d7cd2fc17ab18b5e56f13225e6a2757ead452bbfc6d42035fb18cf5f764b06feced2ff6838d063e29900316b28ef54b96b18aed157da2bf47847ef01bfc69d8bf107ee8cce5e569f8f6f778ea69fffd2e8f846cf3f06be60df334fb3f63156b58bf637b447fe8efd1a0fbddef37419e1ed8156b58bf2661fb2f76d7ff89d508da1bec9977e126c4c773b0a6a00bd3987720e7c773fc7ac68f5b03808f81a9671729edb9c6ed7176279936fc68e6c0f6db49e94a309f93d4e6b84d4a732a19f2) else (if i < 3 then 0xa699e9fb79b7d6e2c7f94e71b957b47f2a1f1bde353fce9bc7e3dcad29b994e67cdb29ae7c9cd75b6ec66193df4f07cad4f58b9cfd8ba6bdadddbf89bab2e937c935c9b4770976fcfee451e970c24c399a26f734e9e7fe2e8b727865d3785a944bcd65a6bde36afc7eee51e970c24c399ab97be61cdecf3d6e4d33bbde7f9af705cdd6ec7a60aebaebf96f3f771bf54fcbe559ad88d9a7696ae7198ea79563fa6f659ad3d28d02c5f41f741a7d2cd34cad9cf7abac5bd8e2694bfa57e5715aba51a09892fe834ea38fe5563c56c5798fd6b8928a4131df09fbf2e9a61814f3f01f83623ece31a542158a954a4edabe7572e75831edf6bff07fdc0bfebb3dcead714c8f7f98db31ad358669a8b1db7818e6c5bc1c55beeff10fcbc2c67db7f3ef92f199125d280f6bf46f3c9bb6ef989713cb81feed348ef914f3d9d4cee3904ee342317fdf768684bfdbff8eff8da6bb5027ec1bdf77a77cf5c66ec78ce5ccf61df336a063606e552c1990dad436d40dff9176e3d10dd0863ab5639a3135fc53db3e8b47f897ee5913718f92cc6e0dff686634f5c7f84a75b912c5c1182850def1c363a142ad6e744bda2ff453f4a24dfb852a162e7291e6b47b45fdb47b45e977ee327769d3d90f17a5a56bfaae5d074b45e934fba92869de5d1f0bdb5dbafd0d0e962e3fa7e68e3b1c2c8bd2d663d49d0d7532d99dbe476dc3bf65360313ca else 0x68f0ad425af065d7cbf17a12ee06b53ae5cab4cf265fef13b53216b04cf758888a65936ff7895ad57fea75e8f30bb767ac537fbf7ff0a342f8fafccaad34038d0a11d801fe9f9a263295674ad7e6a057c672458ab48f1409d08ba357c70216295261ef8988458a04d8c551b1ea37d60bd1e3d761cf58a448fdfdfec18f8119885f919e9456a0918877057680ffa71647a448e591900845deeffe6a9ffc4fe3fec2b471facdff229c4ec7380ae79d3a5d0e3c8fdb58836164c5275c9ce05fbf9280452ae6f08249d8d453c50976e1176ee15325928a7f2e0f33ec2a22f661ae8ea0e6025fa53d16d3792b62454f1b2f37f71d3e445e3e55b4fd547b2d2f7f7dae815ace1b4fe7a5a05fccfb3bb52e572779b91fcf7ebafdbe7175d5f2720fe8f629fc9abecafb6296fbd7fcac68fbd734d3cef9797d9dabf4bffaaadf7f6d57793f75b1a86026f57b63b7f37947b14a162f543d77f455e336d96aefdf95f72f7d3f69a685b755d234df47f9fb65adac1193aecfc333e369939d67ce4b7bf71190965c34445e3afdd78b9e3e80a22295d7f272ef8beff6276cd76d6fadb7dbd7dc75db6dbd73b7da8176ac6a67daf71d2ab350da6766189eeef1bd62f56bed61de831be0f7adeed9b93b8b27e2a9ffdebc9df4e26d276d7754b62ad2d7eb51d2366dc93337264dcc5ce99be6c7a4d7f2729afe97e60b8d49a72bab625a794dfabe)) else (if i < 6 then (if i < 5 then 0x6f60512f5c9ca8532d8e74505da7bcebe3190b13256d537c2c1c76faefd3612374700052cf98d447718817609b0a2a16b35a2c5a56b14a6118c3819fc4a47c2c3f49ef1799d91b03114b97a5ad029c4e4122639958da94de1bc06df944828ca52d90484b41c636b3b4154ecfcf0c901149bbc773cd4c2f4b4b31c9e19a54b39cdd33b3bc6cb71e1e4e43ef7f9ffb5a1d202d56219d19606aaed0840a1dc4f017e349081af8ba641dab266853ba06510b59baac12c7c8d233709d02fbdff1ff394ee67a59d525f1082104dfec5b4f27c9f51d792f83f3f878351bbbdf3ef7bfcfa9ee7f5ae8be063123c7bf1131cf5489846fac0c9e6352c72cdcc2637835dde05f7c0bf4ac6631dbd33fc4ffe0fdfa3a3ae6e1eadf0d3819dd9065ac3c16e699f7886539de1858d49d5e109ea3f997f53b2659f82b838abf38a964f7453d1bfbe23f9e4ef0209cb040038c2c624ed02ed02ab184e7e0910153c0edbba8cf6ff51f7be21f11f370fa70db098fe7090d3ca858c6f6869e13a262f768987fb1836af0c7c349301df4542c60ff7cb107967b9504eb65217ac01bcbfb27085810071fb6734254eb27bc2f8f86f993c61fd07f04b92a16b0fdaff7898c552cd7bd6287fde74e3fb06898c3af03f4d34fffe0f4f96bc04dfcab57a77224bdde2322bb32bbd2be7fe24f39856b41383d99e9a4b5eef89404e0d1214580c25c8589d7d3fe else 0xbf7862a8af66c06dd2dbd7001fbe9796297d2b7cfed3b29c1247ccf5a5fb5a6202a7a48bafa72fcf7d09df001f82f816f5741ee0c3c70971efe98385bef12f0e27d5511fc8d7e76bec02f8f0f944c7ee458b08abd2f7c79ea0abea3e843c0b7e0d80af1c398eb99ccf2590efe85389953e00ed3b8d3e7c85149bce7daf0f47caa303e083894cc71b9f9af0b43cc0e7eba59c9743be936eb405c087cf273a65bac742e0769fa8bef570f465cad49fa9d2cf9f47e206a7613605c0874f1c3d997add7ba2176c17474f4f3549dfad57e9ebd4ab537fcf3f69e1e372edcb04506dfa8c83c34254a7b84f43dc0793bb7865e1a20b6e7a3ae68ac19981278b182baee9859385aca53a835163aec3e2a8b19cab9e6cdc75165cc5270c0c2f897ac67b95d887dd9381434b0736a648eddc773d11afb6434bc5f5237b93a9c3c0fd33edd0d49132dd030cad4d96869b6352a78a35e204379319d8c52140cbf269e0f096e55d714d4644edea605e078cdc583e1db27ee0f079dd260b98ad2763b7da1c2f8b14b348dcbf87b508cfbbd5992f477877bc5ffde3f5bfcfa9de8f19ffdbb1ae337b06e1f26c99bc33bad8699922ae0ef78f57f7bb5e12bff401719f0ac6d1b49ccb62d275f6cb6fadf475de1b884badfbda5e072d7d3da855b23dc62440f876ba0e5abe0e7ad5c2d0f618e38400ec7e936f1db4ecb7d7bc562bc60966f4296716) else (if i < 7 then 0x918b5d3bcf2e2a97a6556b2ecfe74f4d0ae1369db32f3ae16bf02ee47897f4377c01f858623e57b526c24973bb007ce73e9db8a62f6133fa7a2ed5940827a09b02e063611147c00256ddab62009f8180e58ebe04e0f1380c608fe3295ccc0a582f8c80e37d35d7418fd6c13e58adf45533571ca96a65adca44f4aa7575dbab563c16efbb06d283dd3d286f6cdcbcd29da8746e7c5e7d119bb083599d58bcaf6280b56dadf4dd885f995cbc2f6a853565e194ed5fc48e8b940956cfe594ef3ff0be038e80bd8e03f37ff36e445f82fb3c772c13fae81adc977b40f7b10b6720c2d73018bc44cfaefc9ec4c3e7608a80716e4a007cb96b2fab3a3d2ede5734df8a5b207bfadee803f7bdfbb2979b9df7456cb7e25f56e1cb749c048e01bb9ef495a3d7b5bed3e82bd8383a5d7fe363017618114d44ce7d6a44007c69dff8f0ddd3f9dd4cb035a3a7a4beb1e7b5d0786535f3fcaf46f925aec2f4ba6e802f651163b1fa44fa505fcaa296ee6b09dc840d0cf785fb42fa92deaf0fe06889fa2af6d57c0df0e1bb3f05f75988ef893dddd1565f1b2db3d20374fce37a0272c0b49c5e9787f3c54703f89eea26ecf372cf72e670f984003cb597963eaf565dc9e575fd4ff9045ee9cb5ca8c341e77efb1a2b43e1fafcbe23037ce408f7e5197dd50c277c83c467e1e1745e9e87137edf7d001f5dfb5a3709cf013eaabf44ccff539e34 else (if i < 8 then 0xee3b5fddaf1a0face7aa88002257392e5f80c88527de653715838b3d5dc097408858428c07e0706cecf65d952b7124a52f1c2a5720eb0af05c258b15d9bdaaab1b6bb8a9098f581fbb04ac3f9b54522ad7e72e3d4bf831035026968107d0ae2f67fde3be908d5b1fb80f7c59b9e4dc9661c6f5d5ace7a7ed7834eeebb5f3374a593ff942ee8bd5525ff54c8b7fb6177c2ce03e017009a75b5c0c1fcbea5b97342e5ff4853390cb1272c9170f2c8cc8b80fb0f85c24e1124eb771357c2c2a97755991342e5ff48513d2832b6625a587e84b7abc80c5a7efdf74c2c6cf008b4adf8a54b34442567530b02311af8c458cc8bbbc4812801f0710e3f22201abe257d2e26e7ded02f0b1f4c2cabe59d8b1a6c317f13e1003e0744f4f7de902f0b1c4ea85816d542711a90eacd5571643b85403e2ea712cf4095a7f61bddaadf3297d3d38fb79b839cbc5720947c6702a3ee1158b5f02366e445f16b8d05c2a2130abff3d1b45f8bc6a4474ec0ad491731f046cfa6c2ee3005f562e3917b7e3938b58bf38cbfbc2a38b5f72c5e2d859209e0b3ef0461ff872cdafbce3ba2e7ee9558a3fef57e3be9250f7752a5f50a20a11fc39569fbbbc8beaf3f96105adaf5dd065e5e26b16f0c540965c2cd6257de9cf402ebe17ef02f858c67de04b0216d6b72ed7eced2c80c5e492ea00f8589088f40565253c07f8c497fe9a0827a52ffe85a581 else 0xbefbdf2b4ffad33f2f7a8eae524dc654445d541f46356e1c3e16105628fc483048c4c7c28a9ff6e5f3bef7c89ed833fb8e050452f812eecb14a92f5dd2550c3e16105690f8a98beacbbd0a57f595f422f765e494d4e7fde85d0fed87e16369d1fa2a064020a1842fe9179d22f5a5482cc002c20a128a8aa84bde51b8ea02581fc985240980a08839920544237ac9c8b9fdc04d64aa364b380a55ff4b8e64e494d4e73de883bd3016c0c20a524ae44610304400902792d2fe4120f124c948df162d02208593c257e9174d912e29024058e1652d53572a92d52b5c1501f8b0c34a237ad1be8c4ca1b90259b9cabf5d1fcb85e50a804011497c2c20ee2b77c47d69d1d4f704467d2f1ce14ba6dd7f530a6553b54b8d23d3ee4d3c3942be64642aa9cf3cef5b9fec7b001f08ab57e6beead8ea53b93a073e8d7525))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f529b5856259a9955201c515027969597949893241e1b549023918f4e4d218d8e8c928b574b53892688871d4f4c8522868483598a828117, 0x2018405830403008281, 0x48702070806850584038386828101, 0x103070806850584830402828681, 0x2010384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0x87a185f93b0c85055561fe49cabd9a9ad18585e1966065594338bf430b0b87b759d8bb4417960eef921cd28585f58744c395fa3b52cf894398c185754abe4364d1b7be43e07041f99a7be5d2e3838f0b59ff5dd3c8c7650db573b76826647c5cb0d59522e5dc4ffa42b485b1566306177c84ef6b595ee89df48aa6cf7aee9d96f982ead1cb1fba7cf4d6a2fa55fd824c3e57f585e54477a342254dcee4b992e9b1c2abfec21d28a7041d6331aca6f5eaa5af5b614b497ab5d29bf78c5e3e65ef305938ffe48e5e1efe175487de9194f77c9517d53f03cc35462f8f93d81a9b7d5c60c9f78256ff9d8e5e1efee5bfa07a4ccafd4bf45a3c402ebf125f89ac71b5d21754b9a8ab5fd51794924bee9490722555b2e45ca9f466a7c68528be24e44e09e950aea44a96849c21aa19ebf2ffc32aa5cb1fd83b44fd6b531d526197db7ff36159f3fb2c9c4ae75f586bf57786331716a6e490fb5baa5e16eaef90e17ec33754f8ed542f34e519422adc25311d4a953cc90c35256799729a1952b3a5f84c884b62a43563c6f7dd8a3378ce921859d57fd54cc528f154539c5e28e9117a622adc191ae594942927890d2519122950cbd9a12c1421356b30029b898a3feaa949fcd066a3f17dd3620c9a153f9facc87effdf894d58fc12d72eb915c7a44f585f7c79dca2613dabca56b5a8c233554b870a45a75f4cbc4be392e0213ba8f3ce else (if i < 2 then 0xfd4485bebff05e69d77ef34e7147b75cfd13e08ee935d9e4c8dd9dab542264419e39549aafdd5f3b8765637f3887bcf743d7b9cc45ee2e5da5cc950a9990a13bcbc444cc62a12fe7ff0ffdd340fb5f30af07f1ca352e71850bdc9db9c835ae3c48838c5ce30277fe386bfba277ffefbea8fcc2f8e2d2b1ecff097d997bf03743fd75ff057cfff3a7b7ef7f00beb0b856aa94d5cf82f2dbe3fc425dbef789535a797d0110de38a5955f5734b4965fa97f250e710a2bcebfbef6c9eb77e7776bdda594efd37b055ef8a35ab15adda277ed8d8b4f2ec73ddaf9f3f4f5ee4ff5aabd53957ad5a7b6bccbb32ccfb8fe2e94f9871faeeae30f57bab8f3e1771d1ee7b9d2da280dffcebfbed1cb2f687ea771bd210febe95b5779517df4f2e9059a9ca9d1dda9c4c99b3c5fd369f085303e52cddd2953a39e9a12276b3253a473555fdde2355af42eb4dff9c374e7fde2e1df79177cbdaa6342d6f975fd77b3b26be7f78938cfaacc1f5951fddd726604d62fb4640fe5978fb94bad7aedea8f6949b97f29b5c212abf68a5f48e5293121774da396d22557322552cd59e6ac664a6bf6147f14539399a1cd46e3fba6c5299ec364665ef5df355b314b5c3515a7d7e331352921774e4b4a489912f29258c1484be6c4849c18b9435e1323ae9952fca5255933642c9a4b795f97b557fcc27ae753f045f1430a55d805fdf161172ff8b0707e else 0x37e741c54be3ba1fdfeddec2f9bd9deef42a3f7e7de1d55f6b47a9bfcfdee58c3daf5dfe1a212f2d7fbad2c5f2bebe5077df7be97ee7d21fc7a9850af9cee91ea576877ee6ee3296cfd20fba585a08e06b65eeee557e3f02e437d7ebbe782ed5fa41c7a505592df30fedbd62e89fdf0f7d0285f2fdfaafce3bdee1dbe06e05599e0b9b32dd9503433b541ae44f9ea00f363543fdc63f9f75accea45d673af45928c98b4170ac5c843b7311c25079900659b9f0397ffcd18f36e4b95346ab7f144b7af8acf7618d0970b465f86e6c0ecb300f6bd3fa8b47b09fb9fcb5efee5fe54a2092077966ee86b172fff4d31cf3fa124f5ff9b277e7af7d854af8d1ef8fe289bb93438e5ecadf97716f72295b93bb32bc94811d317c5ff2fcecec7933bbef7f7ca1fcf18ab7898a17bbf4c278f16297bea5bfebc87dcfe0f9fffdbd2bbd43760bf7a37787ecb0b857e20b93fcd92d1eddabbcff0bfb6bed28f52f0f52c666e3ab3c6677c7e144fff2d2df6ffe24be96c877feaa7e61e40f5ff87ea75779ff57f985fde415af77f7c36b36be9af0f35d22febb47c643faf9f171b7e35f37f27b59fb74fee420a37fc6799cbfbe7021dfe1cb3dc5d8b9fbcf3dd13f221ebeb090772e72bd4adda50b5da99008d9b9332123226f8e85fc5b07e83efeeae00b36bed676ae54e42adda1eb55262442762e7295ce123175b358ab94ff05da46af65)) else (if i < 5 then (if i < 4 then 0x0ad5e97e145d7f17d2fc73751ecd38704f1b7c2bddb7d58db6b8aae9915c4eeffeb8afc977d99cdef15dfe98decf2a9ade68bc91d6bedf357a6518e976f9b59a26c72e6ff1217dfce30a17f7f2eadbe8feda34f9473f66a3e95b24c11b2f7ba052a5ebe9d0703572a1db133bb8c46ae8e1ee5ce861d514bcc8fa8e5d980a3da80af930751eee30153ee7613dd7f1426dcd5a6f1e7ab8430f2bff92f070574f35b5483fe1613d8c9d86b7300fb5ea9bdfc10f8b13189e7a9b4ff0c36283fddfb1d34fe8616515e6d41dbb9cd24f7858aff74777e86161786765f8137a58553ef47063653fa187055add28a7c2c39d9253a78539959ff0b0dedfa91b8bdba92dca075945ebff774575d747ba53c5af71274e61117ef26163f2d6a5bd97da0defd62db5f59dba25adefd42dcc07ba634c8f43b8b4f0fa3779cb5bc7fc5d3c53ef50143eeb7ff1f65e6bffbb799dd60eef52adf7bf8bb732d4a0bb785ab45edf6121c29ad6772e74afd1dafd3b17e27ece421eaeef0ad8de4e57bff578ab5481ee57dd7e8feb53b49aee583e1ecf0bef78cc87cfaae8d831ee7f57e37458849fd5cdfd7bed5c5e9cda54b516bedf7b87a1b0b470ddebaeb5a37108971686a95c4eef462f875bd8c9a1a2bbd44f280a9ff530d562161c5bddbd2b5329c38411a2bbbcdeef5dedb4e816d55d8ef943ea327d632d2a5f1cbfa38f45f85985d8b9bf46cf else 0x1085b3f6ccbf8b45cab256b57ffb3d1fb0acf5f81f1277bfb8e60f37e00be0226b4f58dc73c3f8c12dae5a7ccf5dc63c0383bb25eff3aa7acf9d7e0606a7adfb1aabef3b7739ebb3bede8fe9b9ffd50cd82dfa1918bc056e1115e3430fcb1e52a883aa327eaadfab87f5bab4bfceca3c22577f5f3df5405b67cbc9dfba3a659d95f9dda1f400fff0fde4fff7a9f47c000fc29d2dc798097f072ff6bfab43accecabcc473e0cedd6187480febf587d6f5770e9d39041e4467cb141f23e1ef60cb63abf7ba2940bff2bf3b04d7ebc415aed7fde1fef04178410d00f794f1ebf8f2ea9b7321ffeb783ab8e39bc775e3e9e0cefc0e067dfd16fce1e78b67aba7835bcae2427b6cdc26575f3bff16fd1f1b2f773e7d2d93c785abb5aefff65a3bc721997febc5d1bff0c68f0df8dcf27f2d90ef60f85ac05f845ebe70bd6ee18d1f13f0f61d20fa1f0c5ffbf2c415aed7ddb85a25418ad6e93598fea705601a004ffbc01da3f81d7af654951abce2c5fef16a4dc7705ba7eb5b57ff70756957e6b2d2533c8fa54bb77bfa5c5adc54d5bfa46dededb8bbbbaa47e4eaefab0777f27ffaff7d383db8e33f2d6e87a7333ced79faafe8f07fdecea533979a831bbe93b7b7e39ae6b2f5e282ffa96e6379eff45f37dadc5c85f4af57fe523fef4ddc34a45ff92f2ef8ff2255a8fb5174fd5d48f3cfd5a3d8f338bdd34deb71e26e05ff7fa4) else (if i < 6 then 0xf0f45ae9566350e47f5c98e53faecd978e3faebc275ad73bd6599bd50e31d59aa84c272eb8741c6ee91f17623f162870a97acafcc4a4770b14b95c897aced86b99f2139bde2d50a99ee2836bd5539079d51398811bdf772006bef6ae98ccab0cba15f8daab32fd262fde89de2d55a0745eddaf5de3cdcd6b3b1af59a6e76768ddbfa46a35e9b89d4ada7b967ad0a638972952a29294b4a6652d43255ae55a29212dbec6e954a4a6e53d452652a29296670195c49c9f9e40c2d2909cc07f76bae716107f62f46acfd6a27b1aae4135b116b9faac49bbb58278a5aa992923456ddbfd776b3bbe968c4da8b6ef3f55a49898d46accd44512b29692e41ac3d685b7e53d7fc7f5076f37f5bfe83f231af7908e77e7fbc06ff73ed77988743cc6b8e8db0fd59f33fd5f2412be68bf22eaf94f3bd6e86ffe066178f7acd7f0fbde2f355fb544b20a9337eb08213bcaa69c703133082558164f6d0002b16e1078770a914cade012fe1b2ea5da244719cb8908a0f7894ee64c78ae7951b9f707f5997dbf5ebf1cf2fcab02c7f025f76b50edc98d579c7f5ae475d12bb6cfeb98cc5255cf67349e61a1bab3fc15c6e6c02beacb13ae0199bd3368edd4dfe6e5d14bbecd7aa9b7e8ffdbe9fe5fe2f3736ddf8fbd9a5788465f94c37d4c3f88dbfab75a6f12f91bb7b8dc7c797022d2efb79361311eca74ee36e8218be83b912f067e16e9025 else 0xe9fa38aceb6944d14fb73ac9f572a798b95e4676caebd7e7dfef4a62bd2b5dcafdd7ab6ef1f8c8878889df55b74f75aee8f7a71787cf5b6abc0e23b0aef043f93842d628fc491f1c5cff9822e1b747dabe901fe7afdfb1f4f7176b77d4ae6101c6cad46175eb3c16bcf2ebfbafbdffed7e8c91b0cbdf8f8ef0a198a8fe6b0f97e39ccadcf761be7d19e2a8fdbbc86def221787f3d7efabb65bbbef2f9c97da93c31c8cc949b0ffdf6f5f9c48bd98b4eecce4607dacffb17d0d91b1f4fd82f6b15de8f82bc161acb686fdba4657f9c9b86f51a73ef97e7c5f17f2d33e85b52e72b12b19d2bbe5ae76ad3ba1306e4e45ee933ffafe3b383ac2f03ddf8d3fffff52ff3bcfd86f2a2eb52f3db7531ebf89c38c7cbf3d7fbd9031ea6babe1cf53e223d8d73c5c0d7fe221f0b5f38a7e7c8fa9b046ee6dc5f2f3170eb1522c2d1cc6be9fffe13af16371387fd8fb42448e75ae4448d96ba1ebdcf9d9b5c4e4bc16ba62fcc74418c1cfcfbf5f708d584de8be79745b8a894bca5eabe95ce0b04ff7e71edc9ecd5d03ef9a62bba6ec356c8bf0f7b026b1f7b0f96c8e88b00d7ffe0323af58abca05aee449efd62a72813b63af058e37bd5be522d7aaf8e4a4ec4328dc44e54f6ee83f380f6321fc2e0ff30376faff2ff47b91b75f1d9d2a51a05b0f6b9b536be7dfed456fdadbce7462d1c24e7eac61cbabdfb5baffbb3d087bd3e9b5d2))) else (if i < 10 then (if i < 8 then 0x891c53f910b554a94b05a36bbec1efba8f206eb60fdc0e3fdd0704749883b839ac0eead1b3b01337eb03f68ed691f64e0f677ad7df2b3ab4b9ccadaee0a5ce58c1efb03a4c485413c4e7ca7365bc553108b7c3aa98140b88e985f4b60952ea86056fff7f6e98eb83b7a72af8eb61ae359df1023dff1d3683f357ae4fe74658c302b773c46670e0f6ffe4e6ddb04cb03f3d5ee036fdf4b0191cb8195cc60bdc46a6c4c21809143c04b859c3e74a1b6f2d129bc7722cc623e3ad43c4161b972c435405635bbb34369ec1ab122515c64849eb2a6008368d9fdb7d719cf3a28b4dd74d58ddfadd796c377fe6dbb7988a712a4402a62ade7da9673cc2e152b404c12b7363c170f8042cc1b04687efb7fc51b434a9ccb1e67c48cfe004d77ff839fff19c9f2842da235982e09539f6211dcea7c3f7851a0b6e3fe13070c2a73efcecfacf5beee87365d9babd4ae6f398e59d58959fbc2d311bbcf3c7ead10643f0ee2616b992124dd752617985d98b6bbb29d1b5a2ff109cbcfd11eb5c4949f65ae452617988f9d9b5c2e4bc56cc9fc13b73f2362dba70a91ba8994c33709b06a56a81db30932806c604528125367b6999642ec2937d084ec9484e6165fddfd6b9d6e554c8fd7afd0a3e87d76164533ad7ba90522129f7ebe21c6adb76bd85479ce47ab959989fb6ed4b58e476bd100953f7ebf57383f93608c642b761ea7e9d7f78d8 else (if i < 9 then 0x5eef726bf5a56358fdc2f2620c0668d74ecd2c1cc6180cce6ba9ceb8cb533db76f9a9b3b6077bb5fc89ff6ede2c77c2c03ee5879c7988f580f2e747e07630c86770b00f9eb5ffccefc05d15c09f6ffffa55de5e063bac58ffefeb617ec3f10edbf5ff0bfbf39b87ce4fad8ffee01315dfdffe6d6d92f27c6a8afad865f3e71bec5f4136c5ef8c756c3abe3fd7bd8be29568cf560f35a93630c86ecb5f29d9f5dd34cce6bc5ee03f68e6030feef178e8c75d51bba2398a99d334a43e623482994cf611e18af3006c3bb352f7c847794ef8cbde6d01d94e9ddc2576c5ef8863d8c195df9787ccb47f0438ddd7fd59131af8366a4ead9c39a60c7de76e476cbc7daf977abad618cad0a9fd1b1b27e15a3f09a5689eab10a3fe758c0c8a536bfe1f95d786c79f5ed905ac79fda817dbb7f4ac392a36ebf5f14763923d50eb7d691ba75cd57ed558cc75c70bbcb63d56147fb4a19bb5fd7e2c7da5d9e7e5cbe28d71dcb1bbe5fd9e51883217b2d75a9cee1b6bc61072fe8e777f6e7176075691883e1dd52652f753d3d67ecb5dad17ccf6e7ab7de150defd8aa8b34bc237be37ba83b2e31ea35886480e39f15c78f7a6d31613ba85b4fcf8eee89f5f3b1fe8c7f1eb65fbbf4d0300643d47a7a57bb9ad4d59cdd2d514dea6a6053d452a5ae487cec27ab8348e5a377a91bdf85774062c4dab7db4946aa57f7aacdea64f623d6888f44 else 0xc9ed585eba98ca31ed47fb067006e8781d9bf3a5ed91b78af5b13f6279d247f882dc155a6f663e362d736c5dbf861d0cad900ec08efd11a36b3e9a176468c5f5881d9f41c7ebd8b440e6d48fdab9e08c9e9cdd767c4037c31acee77589c3e166d4ba6783672f9cf938b5de85d77f6a47e2462d75e187e58cc1da7ecd5be5fa5899bf1a432bc5864bc79677d5d78dd1b37e1fad7d56d1cfda397763d8af7e6c383fbaddba6cff587445b529aa75477a0dcbc73d2f78b69a96fd4bef3022d7beda8d2315fed7dc3073bf18838158c3e4b02af8e81f96c9651566f7fff6c4e4b00aef1b4777d3cc3d66ee5f6fcedf1e88f49a8e0e0c37cd0bff7360ed8f5a1b62395f7ba0764d7c4030563e0c0ee773e05fe7ad8f585f59331fb1bef01eb82fe706187b76a2a6997b53bb2f7ead55cc0dff6b8086625feef77df8ed6ea8b7eacbe5aef97ef930d8b73019b7ecbcf5e8b558fffbb36be7757588ccfdee620daf603d720ce343ea63fdfdba7cdaefc3180cce6b012076a7e888c33f562e0ec720d24547e481c8dc007dc5188cbd65584fb75877fdb7d6b76b07cb5e37b7fbdd3d8fdaff4bb58c54a1c3ffe6f5fbe9889dc8dc6fa9bd6ab186adf2a68357582f1db530c62ad874342fd4197ad57cac8ecd86673b56f9acd2ed9aefd7402463cdcd0b1bff620d6b3e62277b871b7fec560d7e611d8bbd03b35be5c5a66878477c6fbe6f)) else (if i < 12 then (if i < 11 then 0x6e09d869bbd2514a58071b96e07ad0014ad872f76cda1352f5f8954009af83d646dc099c77acdfb12ddcbe8e2dda62d39e10b816ff9967316a056e2424375cba9f3474301fd4090b21f8084e58989fe3248c12a2131c8c31208012206540d8aa718c8475c8f5fb9ef62a8c913bc85aed1ef462a2fa38fcb5cbe9c25a7093dbfdfa4446e808bfdf51427a17ce176b5870c2c2f150020342faf37539bdf01d6380a585c318e395701fbff6f4c2fab407875b1823f68ef1748be3a984fbfab527b7fbdd3d33ba8f85905e384fc580905e974309180342f7f14a08bfe538bfe5385fc897048c0161bac571e5233c95708fedffc9ed7e03716818030204510b5ce08aca09ca47ee72370e5cee56ea83ae04e584879db8d9218b0e6dc0862ec481ad2d88df07685bf3579d19b14b5c0d9802576f58b9d76331bb72558a5b3e5ec50f7670b84aa6fd289f0efe96bb34065c99c1e76a4fd5302636a1ab3d6edec767070697c6802b33b85c7556dc9e02d371aac7b41f916bc0931b16573eafb1525a71bb905e63eb3c362e1dbb368be240c796af67ec98968a07df2da5535bcafae93cb756e3e33bb67c3efd666c98bbc17a392e851bd0514cbb5e8bdcfde60cd9b1d80603ac322c7813f375d0e17cfa30e0caaba375bf3fbac5fe89fb9eba98b1ab6d4edd4a8d65f9b8317667ce3015876e73af6b99dc300683f35a29d7e624151d9da2 else 0x5ec5b084bf273a9b88b5174110ad72124ee51c1d0ae5518bcc1d69dfd15ac31d9beb8e1e3bfa55c631d1124ee51c6117f751a130cb4b2b09a58231208c23ecc2a277751fcdf6dc47cc095894ba9f3d74b4def1a1852324840ac680c0a81256890e6dcb47a5cae9a808411be31d195e45b4a3f09d087b959f2ea1bdf08eb85b3804c34b48ac52141d251fa196ca068aa31dc33a8b0f2699c324e44ad1f911914ae63009e1c3d1b8e9d43ad1d13d1f7d55688eeca54747e682e7881c28015459ae6c59821b7334ef46d7444c1a1db5b3d1916aa54909a4a392cbfecd9b4e7b7ca1c320a078574009eb3a7e070145b932124625b584cf8efbfdc9c4dabb163bb0f0f685fb58fbc25f1ceb4e083f09ed0bffd35ede60c7960e0cc53be1efeb715c0e43514e1895f05ced9b99587c07bd878707710953182e1f8325cc5659b8c818237bf1182fe3fa10c7e630e5e3ed0555c7e5f973f0654a272262ed5b986895530906efff5f70e4a3868996f0f2eebfddc45e3a40c94bb85ff0fde528091803024a2ddceedbe587df33b757f7b0dff1bf5fbb671cfe0b10c2ffbefdda36862324600c0828956a6175a243dbe279dbe75433bcca6714c34bf8ec0381dbe7cf3bf073099acbc9876dbf695a67dcc223d29e90bc7c5cc22ad39e503b019f91bbf575af8fd4b1e5b3d6fbf04e1019d0014ad8d226e29269b5027cc38e252594589d7742) else (if i < 13 then 0x87168e90108e623008288c787028898a48d853d51985472b9ab0381b6aa12355f1ef25a4235ba693fd97273db8a7f706463cc99fe4cae22c0f0ef7d1aef05e5a396a613c38a14fe8687d0b430b47a864c25018f1e0888f3812952dda3a3318694513f458083ccb476b0ee604e60fc6b30c083cae2357c595306b4c32aa2b8f7d1e3bda50eb6e89629c3a61d42a7d7e9954c9168865ffe559bffa710c463ca3927cb4c14783f7598cfb336bf994049c8ec188671c257fb6ec6e2fbaecc3e009fe9ccac27ba82dd6b0c78e56f679823fdc9fdcd90a33b9b452c1183ce3c3fde9fe14d682a14fe8681dab430b09a1823118f16090b6e5a3d8141f71b49f5f9d43070bd2c841124825d1383b22289569e63009a6f2a34ab9b817f71186d951ccf291ab37fde6604e603eaa3036bd04c38efdfbf0d12861d5322a75c172e4721d748012968f962bcb099b73f06a4c338749f851e85a716822d6b07866d44609991b7f27f7aadcb875918b871ab5c8b9e2b772528594902d15cbfecd332feee3fd52da97181040c7395a86f71d70ddd1af0c08a00394708e08ef685d1f150684718c84511947c9473be30c213821f8684f7bd1e8306e1804468477b4de2f47a552121810188d84511947c9476b93a1232cf808ab7269e10f7987a9831db3252cbc9fa30ab98411376e180446781d435c2ffae5a824940383c06854c61184c98e9c2f3a else 0x00060414463c9448282c0302231e123df6c5831ef5c887fbd4d7fb1004141e9c5042e8d8d0c2111242251c854f22060414463c382422411c5b9a3a57201d91124847b69690fd0d2ffef4ecfedc1f4a2b4749284735180a0f0ea550c29af5))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f50249d4d289b219c9a274c981d1e4f259697959994225259924b5854908f518e261c1b538c8d8b918a938956572055234e868587845a8388828117, 0x50085040206018303828481, 0x588020809078685068404830387828101, 0x103090b0887078606858405830482028881, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xdd9cfd63b6652f8c7eb7d7bbdedcd6398c7a95c22a8c5af6762a5d7bfa85594f4ff1379d738b4942206c533d5d633810def661f5030d440de8b64feb802cadc36b0c81f0b60fd763aceab64fd18f54dc1d18c06ddfcddc125e92f1639a66eb097383bd7de20303b84df63ffe18cb1f56e367acc75c039fa21a881f89d3289331f00d633b228cc7e68d8fc5efb11cfbf86374a61fd02d12240229cbe858fd09b6c658fef01aa4232316c9653cc68364dc796cc3767af172875b4f2bf4db322a226247420ee32f5e11713f5b74c98b96bb5c85bf53f52cc4c535c6d87c20bf17552c0cb33ee1851fef747456e9e273d1557d1cfe806acc3fa01b873f65e3f0075c1b120a6244dee22cde70e7acbdda6955f8c3549a5010905b6cc82d67f1154f08b8f3d556ed80f4729172054d41d64eeab709dd6df1cb35b7c5785d34f345f3ce6dbfb66ffb311d66a28beb17533db7fdb8fe8c6afc5a697e6862730b28a82d260469c857fcc4138a54e476e719ab9d90da1d01e98744c83826623bc837c6d89be0eb17308e89d73bfb436faedd7a59f4ea556fc11a0bf1d9d5feaa6a6753fbeba8dad5136daa979f4a6e6dbd05c41673cb48c84fdcc40b3a226abbf3dc54bb00b52b7a4bbfd100e37878ed8c6f8cafb7c0d7275c1c0fa777f685dc5a9bf5ae68d5a7de80350ee2b3aafd4dd5ce7e1b6a7ffd54bb6aa24bf5f293e2500bea7def else 0xfa430155b9f110f6e009967c37b3449cf971fc1955fd89da33feb41ec79f3dd538fe8c75983d2d697e8ceb4dd2cf49e1b525a6f564fc291a519f2cf125b150c71e3c81d9f137618d1f901ebf713af83b4e3f35ef45faf8c3664331a284f20227f084ee384d7731a0c7abe00950ff490ca84f1e03a95d17007abc8ebf7f6a9ef8e37916e9b179e3cdd2b2f167fa3e7afa01d9189de8fa03d27ff4b4f771628f5e7bfa89b78e7a331d7f4013308dd326d6c97dbcc7e3dcbd92177fa843e3b42913eb94c97dbcc7e3a4b9f3dee6edf46ec3ecf85ea38ecd3dddd09784299325a6299325dff11c2f13e686595d9ddb961ddf6bbcb1dfb47a9630f127f9bdb8a9d8922b719fe52d3fa6a3734bc79ed6be4b9628314c9ee338dee5ce71fbb6d3b5f8435ada254b9426314c9ee338de254a933bc7eddb8e92b6d1b5723c362dfd9ea1f1cbfe2ce259c0df616fd72fee5cfcd75333fe8ce857fa2dfb6e1d191146673718f52bfde45abd2e9f695c7f5b8d5f41f3d389ade828925bcce8d2247f71174f12a64ac59d67cc7612d8ced291fe4b941cdf14dceef28d11f726f1f52b37be29af77f62719b65d7b69f4ec656f917596c46767fb2bab9d85edafbf6a575df4a95e7ea76714a9c82d26a9d2915b9edb8c63b717cfc89224b73bbbe54d727bed0cec26db51724b7fa50876bb711cc16eb65de51ba3edcdc06ebebea4c671e4dd688f) else (if i < 3 then 0x28c59baaa8a8fbb102d66bf8fb3a264f91e31a3ee9806b538074ca90611b660764282b3a81fe550dfd42f78efda934b7b8f35ac1276553d8dc597875d6aece4ece92f82fdef86139542a2aa8182a59a246c2bda7eb2bc54fe9cd3566a54fa74182ca4a71e2222263a55ef929fdc64acb2787bf9bf1f9dd3ffecf8990f3f3f843841cc71ff6c838f13df2397e7ecafe51fc8cf43871fc2919544fb149fa22921e423ecee3e8787e2fd69a528ac3cf7487db382fe20fabe30f9b29c57cb1483f255b4a290ebfd219ae17ea37828de3cf48d2ec1fa51417e1f1878ab5a4f8fcac883f77127248f1f939117f8860532a29a48efac4963aca3b62707cb4e029dd71b1153b9d08ff27668f70efb543d3bc033202d84fbf34fe840a55573f353bea932786942738827774e7880dd879d2aefeca6f1719e476f553b322baf88d69deb9f8f1db279b273ec1e6277f836bcd5311fbe400fee379eefcb75d3bfd6db282a6360baf46aa304b53273bea932786942738827794e7ce111bb0d3cbe57fe4f78a9e2721a380faa4891d05d4270fa80f826320fcf9f13c19ddf1b7573ba33ce9074a2f13963f90ffb981fe9fa71b8175407d8d355d3dc09d4ef217cfec33ccf262efd44fabb3c47068f6301a7f0c87c24928d13d5d7f133fecea49d41e3df954d593883d7aa2251f90a575788de6e4f6319c844b3e5c8fb1da24fd94d83ede5af229 else 0xa89eb4522cd002b48afcb1be5f5f63f94294e699370f2b886a6b1a10d12d59b5525587d0b1529e7c877bec29fefee3ba57e36932865eef7e585ec6d00b0b1888bfb79eaeef15d7ac87c9f8a9dcf0445135c5141712197bdd2137ca4fe9cb1b7bc5e4cbaf59d6f4ee7733be3bfe80725171f17b4c97b83beac3ec7fc5dab398f4981e7f9a8c516a35d67c988c8be8b3b39fca5102b4b808a2d4d94f40441668015a5f119685887610b1f1f3d940c43e8f9dfdfeacf13349c6d0ea33caf4fa5ef7f2e9e30f9bf1dcda3c8729c730f37bdefadcd1a471fc69b22cac1535a5e313677df859f38af927f63c95e1907901b9d6d556ec2b0722fee137defaad7bdcdb8c9cf543405a575b7de22a2be6957fb887b77573cadb8c80f5b7fabce3e6c39c736ecd78757373d6c49f4aa8659f2d7e2be971fced4266155f7e7e1efbc2569eae51c5ca79399f93778e41ae28a9389ca96e707754e1a9c4c656111ec244113514b3ca2fbcc4b302d91abaf3cb36ec341ec2443ff482bbd9ec6a02fbbd43a360a234f1e57797b3933fb5560e138dbe9b68ec7e6b6282ca5955d4509a585643b9865f785669eefcb20dbba134e9f5093294a9a7bbfabb445214b351d95e61d348165ee194a24e46dfcd74bd7436f7d6c4184a665551436962590de51a7ee1593574e70d5d361e32ecf4fa049976e4ff4ed1039aaa284d5545c5869a4a93632b026f)) else (if i < 6 then (if i < 5 then 0x6b3dbc86b7c557c3db3e456370db561fb42d066d4bbd553187ca0901615b7c35aedc907253d8f69d0c189b3eee58f485382a856d9fd631c4a6f1d5b0edd30ac504257750c4c218d4d756fa4e2fd09acae8ae083761253cc96ddfc67baa92e69faae0a11fdb88b74130fd471d4309ca31fa44dd522406f424dd553a96d3f70d750b9e78c04d58094f7e1f31d28fe11ec0539946d1537a5ace9f1806856ca1e7c3f51fb5e757d427c64f1c84d9b0e753356a253df9f1bb271af370a5a013c6db68cc452571a2789a8637852b453d0927b99e844da15238f9ae46adf4634bdf4a35e6f4ed7a6c29f0d6a9c65c541227dfd6a39ee45a494fbea3f11ba2f1d36f9331ff345d9f4d31a03cf0f6b49bbed34bd24d5a29861510e4d54d45d9a79b57c8b8092be1c967d1512b7d3cc0645c443f95ad44edf7f87b4cbe1c7fd74adf03337e4632e6a44fcbeb98fe645c58e8c3663c913eb526197156466a3c9541c81d85b3c59c5de97e468419b2899e0f0d68471561b61853dea8ef674498f7331a4ccc863d9f04f52276fd0233d9640c9f7c2bbf4fee987c59540a9f7ce2991f6b3999727c3a2eface997694ab627eca556d3eb9d6004d542a285c29266860b18b7c8878107150382737f8442b59d38235543a27dfb67a97f83ef9b68e2bf7cbe1934f4d1c44e5062d408b115a82161679117122e2015a38b93f44e983480e27dfc900ad else 0xfcc7ae9e42b114fab796a8168a5928675f61705fe86efe77166afee1e50e85c2cb7f37677716ca59f31f1378d4d9b79a8b3dcec6dcc9d92fd18aee77a2ac673d7a29ff25d1d862892ef317dd86628bef21b825f3bf6943b1c5f710dc92f9af638b253a641b2fffdd8a1a8a063a77724630fff160c72fa09744858bc51ffdf901f4a2e7c6f5b7aa75d3f19b6aa6f863d723fd1c2fdfaaf1e32557ff52508cf3859feb170bccf0f2d32fb9f19b6aa6b1d9752cdd483f75f6ad1a7f49ae7e56500cb32ffc0c330bcc9cfdb42f8edfa69fbefcdd8c7572dffbf2efbed8b9777d0d92e8cbffcdf8ebc4fbe4ffdd9a26d6c97d7cc7efbfae932616940bb88fdfdfc9ffabd0b9f1dbf486cefafde9fabbb95e7edb2c13f3f55a577e5b4f5326d6c99f735fdac37c57e76b5df9bb1fe7c66fd3f8fdd4d797ff0d9df5fbd397bf9b2f2fa7fb6d134bb74bccd7cbc1b9dfd6cb748969f2cf7c97fee53a390bcefddd497159ac0d6f8b0985b7c13e48197cd87accaba7af6ddf518e79f5142a056dfb960c6f8b79f514def64985f674b6c59e42a57072b67d5fc3db6278dbb72cbec4a06ddf4e63d814def6a9ac95c2b6a89bb452d8f65da56bd0b618b4ede380aae16d512b85b7e93ee6a6f036dc6ba5b02d6a253d09dbbed761d6eb748da652d0b6d8c75029685beb2d8933b41e6f3d09dbbea309f862eb4fc4dd14def6a91ade16730a6f) else (if i < 7 then 0x95b661cb79db0a676cf946ba81176f6949c75d974ba5db1626e618938bffa38a9b9b25e6b7f0ffcae4b709dab62c31c796dbf97f4da307b4641ae91368db5f44235a7f5b982c4d62aec6d547db6e25fc2c6e9b69a6d8f6bf333a25597b0e89cdff452fa6e9f8d3cff12b9219317f9dbfd33fc828124b7a956fc8e297f9a75b7544cc875be6df7db14a23126246fee20259486bafe2ffa9a21b9110f356b98abf912e676cbadf9a0f498811798b8b5bc86a7f2733221262fe2a5f68c52bf3efaeaaf1a589a92d32b66e81af596c3dfaf7f5cb77f4fb753489ad5b372268bae497efe8f3bbdde94d5ed22ff485fc8b8679f4dbee7c012f4221ff1ba1e9866ee917fa42fe4d6fa7907f67b77c012f4221df54678c1f726737f02242fe7388476041c4a2785b0b9fefefcf0c84575671f3e9b1dbf82158a658ba71fdad1af3ef68fc5a85f4db263d4bf7a753e79f47fc1aa96a48ff0f503503cb9fafef34217aa5fecb0a178bb5bbfc152544f818e8e35539fe77aa4eb02bad62e0bb195dfd365b91542c1a6857bf53eb3ac0ae5f44abd9e8bb9991502c0a27fd4e1f39a463c357140d71f3b7d5eed09956140d71f377b6a79632aa28e6943fb850484e154176a0853c366367945694ae26ca436c28ff1a77ae0dd6c67fabfae9c6afa876d8fabbb119f68a6aec8099bfad8fad1b3f553b7c8dffddd8fcc732fb45b1fcf2df8d61d6 else 0x0369adac97ce9be04279e809ae9f522a1791a44d40ded0e25e2fa2499d2a77acbd2eadedf5120a53917e49048d6762b6f324f9c6d8e4f7e6ce7b069f09dc03dbfb4d17df6ebd113cdaebb559e7ce0fbfb3e7dbb1f67835b0bdafe4f672f67035b03d1bedf5aa2c5fb3776fdab395465b5d9d71eea3da73d16e3d8d85a65eaa37fc7db2730d156172cb03585cfc1a92b4697277bd2aac2d7e79ba44a4bf6898f13cb8769d8a6f8c497c6fde7ce7f779b03d72ef3155789bf536e468f10bb3c61b1ffedae3edae97ab917b3fc1ed577bb61ab947a3c5afc9f2d7deddf568a5cd56575d9cfbc8bd160d889af5b4147a7ac56ff837877ac7002e308687aa905a9ce10976c34279b6d26d8b22458c8494d463092630803b0db736dedfd197f3365ff6c3bf53173d92dcb6ff9cc7b2ed3bca1e895fa791eff4cfbe62446c0bdb7eee72cfb324ea689cddef644574d540dbfebd50d5c3dbf0919674cc7451b24d241b89ed6dca8d28b7ed7f5dd1c56d15df8f7c604604b291a8b40d680468db37d295ebf13b4a42e277f83b19b5ed6c1bda96257e6fe12f9359e257d846826de416ae1af956d10bc41b89df6f17552d46c4b67f93dc7180b39a6a2da6389bd55a7b9494b3c45bf82b92ec6d59e2adf6e777faf72579964cb3c45bf917d1a8d6ec90876489b770d5b6ff1c264b0c2957dfd09f625bd8f6bfb49dd4da48f727665b441913))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x15769ef37bca95d4e6937ef373d14dc139ed95742f3ec1bf91675fbffcf223b579392aec82df9f8c09fbb73d5725a41cc7bbd8de4f52f27bccbfb27ef991b2e70a7239c1cb098e097be7f60fdce5d5ed9f52d9edae5299ae4ebadd3e70f97d876b52fe925c042f9fdcfe3b779eecfc6ec229b55392da2998fbe5f7421c052f821dbc7c725b780e26d3f173d9f9ed5b65999214cc7d409293edb1fdc36a1dd8ceb93db67f0fd8f37ec24594505ee05e2fa284ee587b85edf52a8a28fddfed0672783816ec27acaf0e9cff573be99cfd6527bdfeb2db1f93c7c9849cf4a04ebfd549dbec0ea624b5c3cff2fbced34bcb32973d7fb8f3fbca2594d33a25291857629506f6ff7bbfef699d6c762e97edb1fdc375ae4a6ee3a0d9bb71c536f087ed5ceef6d8def95de5dcfe6196ab5325f771597b75aadccdd9f36d597b696a271bf853994ba84e982a2f94e7315ff9b9e836e0b2f6126a284c15ee8b227acc57107fd8cdd903cf9e01075bd61ef7d35be82e3c81d309901b0befcb7bf27ebc0fc4fbef7dfb6b5eddedff39d9e6fc5c982e55f22e39eef5c254b963ede5b6d7eb5225fd8797131c71f67fda9c9f567e3d4e03ad7f49c48d2518f8c4329f7b5c1ebecd7ebd2fb8342e30e0f2a7d9fadce396f399876fab5fef014ef02968aaf74440d0c480cb9f5c2cf7edf4fe16cadf9a85f2babdef6872f9babbb79ce6b7ac3ad790 else 0xbf9b9e7259e54b0aeeecbcb4bffbafc6439e88794876f9cfe76d5014e729a1e07feb14bcfdddf39f5f96bdf753af86533f7f998381bdfcce13cb2bbd971809e6b61fb6df5aa22514bcfd79a5f4e777d89fe95886ed37f7fc2d6b2418b6a739e3def3bf4f91b96f596ef2129a4b0f7fdaaeb22d73cfdfb2dcd769fbe73ef7c3d787bf9dff9e95dc7f99dbfea5bc727ffbb97f55cec1cf3fcd35c929a2c95e12da1e88bdd9a6c95edad5ff3257544e91acbd244d24bb397bb32d6b2f497ad2e459fb97c6b237519971d0e032176820c9cabc0f0b15297342c0c99c9ba175d9d967475dc645cf9156773e76c245cf90f69f5f87573fd2edd75d7e2607ebe8a255ac5334ae03b294407de73ab11ad731524e77fd66a524ead680b69ce7a514615971c99214cc8542e1e4bb9a85f67177e80927dfd167e28a13bde590eed8ae9bb490f6e0be4b45776eca42d9b3273fc7392a3b19c63075bb3fa94c532769eaa4db1d9c52d57b0fe7280bdafd79471d376121ecb96d94a2cf9d8de77a8a29a7289569eaa483dd8c532a53d44943ec0fdadab590f6d0cf178aed69c7ab85b4d037c5e0f88db5270a71e142df51877bbee9aeb77e43c6429d8c874d2f482abbfd951cfc602a3bf975eed3d47e8fbfaf9fbf9bd4be7ef2c326972b9eca94cb4bb2c2fe6199cb29b9fea427a3c2fcb4eeeb9acb034c30ef6d9482b93625e53cce69ef6e13) else (if i < 11 then 0x724b43efbc1897c5bec0f69e2a07fbc0f60c2d86b52adbd0625e0f53ad6f71c78b8516fb22f75e6a27e5609ff4917b44b1aa76d2642bc5c42fa992d69d38fc32577ccd5e676fda5b53c53d0f53c55f7b63526577bdf52446eebd14788fae394cf5cfe3c4a8dd1ba0bd337b6bdab8e3f76aafa4b52546ee0df76277b817bbe1f78a7bde78428b5f495cd7bbe37b77d74b7fd26f94e35839b61d76bbdbff3f3d75fbd6ed5bb70f3fea76182d31f162aeda7586793d0c067fff0bf3afe937dc3c3c5e63a5e862c3e3e6a32cf6e8f051161b3f4ad1e18559d10eded53b9ec258f8091711b956dde9b9718dcf7a1d97130338092b61aa8a303333f79f1e97e4ccfab722f8b3b833ebffbbbef755dc77fb6594bbeecd76235a28cfe0326baad376f596b263000b6149424ccd9ce8143a6d154ff5b84febf45f7d7a5c4bc175fa6945f027712dcde0f23a9d503ffd52dc09f56534cd4d75fa9af1349d4aa86f293b760b68496316a16a82385dde4627b77bdcf74bc1c314fc15db84fa72ea50dbefe85c7754d1cea9435185da7e4fdf6dcb7dd2521116a13aff3d70bf2697aff3fcaf73f937cf709ecf7357045fb3a42b73b99b33f87fbdcd92cbbf2f343c07e0ff73b7931d7b724be861ce4968f05cd96d4f1927e7dffd3be6f3a4f701e7dfefe5e58d046f6fd87e3f8bc1f6e78b3aa56d4d9d74b0dbb9e73fafcfdb9f77c781af6ebf else 0x840a31560c7cebbec690fdd6dd53b7739f03b9ee573ff771d2b2bb68f4f3a5cb6eaf2e74b188b8e9627f41bf0b8ed5d4d3a946dca6c5ba6f7f3a5673bd9ceac5b4e6be962cd54b692daf478f83813d91ebc690c673ffb25c9d6e171fdb498f030393b517e4e68dd35e8c0e126bffda58ae380431efb18468319ee2a8ede9aa5b1f0d7f3d29d05aa6bd280e8cf6b2cb7dcb72c6bdedbf5fc693a6d8166a06e3867f445c7af8bdd8effc37a2ccc363091d62a867dce3fcfb51c87734d706361abf84c61c57928c8690345dbf2eda45ff7e7d4263aebbf76b35bd58c6f82534be81e5b24c6160ef7e3517d16e91f6e562ff0794fb967d3f2e4bd7edffbe01e57ab49a8bbe9bdce77a5c7af96d586d95abc806f53bbb4e2816e74b08d57ed14338b05faa7aaf84dc8beb7eb5256a7b9ae90ebf370293b5878fb0967ebbc1bc5e5a31dd8bf7aba8ed69aebbaa07da048339670f1fdd8b7630597b1ddd711a7e2f15554a77a15ad9b1fa6030afd7514c2d95741feae78a0b4cd65e4755ddb13c9dbdd82c54c3b107632330afd7514bf7a4a4b6271edd85e672aa60b2f63aba63f43c30af878f70555498e97e773c30f1eba8aaa4622ae91e77bdb84a42ee6dae9d14115bfce2eaad24eeb9dafaa49f268a65ae9c848fc04aba9feb977eae148bab25b05f1a3fea9e377eae5ffa96f797b0d675b1ef5ec2b4d8fae5af82bfdfc8bdf537)) else (if i < 14 then (if i < 13 then 0x1d569bf74553a8f3bffd51a07d88dce55f9610addaeb5d07911d6b01d7c7ef3a0b44a5a3efba3d023eeb59785a8e0277e12dcc341697e7c03053d082cbea7b68bc4562f42dc25b70607beb8f3b0fbbd4de972fe0e55e5c303dabf08222bc38b1e6efe679cfc48151f485bdea522e0644717ca24bf162fc71badafbd563fe1c98a12dbe5e31b7afdd3ede9ac5f8c9efdbcf71e728f0d6b639fedef9f282ebdc7e985dee717175eaa0c587e9e105e7e074fcec7cf69bb352746e3f6c7260141fb6736014e337b79fa2e7fd545970601441ef36a75e4c1f77feed6fbc4ea7764f61d753d8a5760797df6f95171cc5f653e4ad71f377138cebdc7e988d894b93639dcb6fce1a5e706014149cf6d263b7ec35c7ecf6d3b42c38300a0aafd756daedef6e835b8cc71ca7d7421d5b7e4a1d1e074641217e6d35d5545a69a1148beb5b688b428b755ee41ed182c395164a31f16baaa97553f97c8b4d0bddfbbaa5fdd0bdafcfb7d88644317fc519d17b534db0143698622d195a0eb9273ec149772eca447b928d066fab6eb751702a70a3aed848f5871b2f9673b4376d8ffbe96f39613d86e0011f6598f7584286f84f0b2db9e54f2bda397f7e97ffe879c5be8b69a125f72d89cefb4f5bccc5908acc7b2ca14a0c6ed4bc05fb363a09273d3c010b851ce5a89d82d5b1f4976c3047b9e6ef2907a68e359ea35d71328e35ff9bf5e2c1bc else 0x2c52e2c0c631f0a36f825b1e7124361e7da035d469dea3b210a2f607d1a6e016c9f1f6736014db0fd339b0e707b4ceb308a2f653f5bcc7eaee9d6314c32d3e35cb310e8c62bcd87ea797054716558be707b4ceb208a2f60311cd110746119b0f68cdff1544cefb1981c8fc3cad731c0df7e85367e5c028381a3fda7edbe8b8c281914766915e0c0f379b47cfcf65bf77aa639d97f31977e4de3371e747e3eda7093b7e1cd84b354f301f63a9eda7865a6265c181517084999e29d0deabaf761265b19ad05f6db4df0a39c4c28203a3e0a824ccf449dfbd3f14b3dfb5def3562c68316e38c1e2773f120b45fb9789dec18b52aabcc25edbf602233d1d33b16309daf6f795016dcb8ee140db3edd5dcc54d2b6a8e31689760b7e052ef50ca3e44578b1b58e528a85b47cfac5e92ef515cb73aba85bc5c0a3e275ee1627e18c795f6485399ff72455b7dbf5460ca6dfba627723fb0f73f18199ccfb22aec9f95db78363ff5cba7d4b5ee4ab3ce97114e70579f139ffbe14a7c08bf8f4af7017936e30ee73dfa4d4b14e3b019f5bfffe2930ee1bd2bd625e0b8ea68f63e3bcf56f983b3ecc6b4b72c652d92db8e5bfc98b1b4781792d0e6dc1819d5b99b710ca16dfc1c62db84297a6fbf3bdc5f8df8dd7bc2f62a29c31167231f2c2b818730b0af2e27fcab5a0e80e5e6cff5ac7ff72a697e15a105a8ce2bbc981bd175bfee6cedf) else (if i < 15 then 0x5c913830b08d233ff2ef3d92aea6cf324b91787f956a624c0ba64805ad294ced91718bffe650a4f162fd72d0a699f35a04597657c7705b86cce0ee5e0b750cb7e9dcdd91cc82f6281ab98739ff367ee3454deb5f038a69dd53a9e87dc62fa3f5512cf9117991af8ca9fde0df7ef250df06d2799ff458fb88f3b4c5375497161c85748b6f5da3c75170045e7c6fe82712c7113ad2e72838022fc08fbe336e7944c1d1588c4723d2cf39308e401a8f46a497628a741e151789fda83cea8a2414a96a115ea4f4a3f462496fdcd9f5a8ea357f477bc491a5bdf1ffe4a9788a70240e2c2812173fb9f889339faa1cc5af3d123cc5708bf91e7d6a9e4805956410bad1e3c02840c24f11927ef3c812a92c4a8c036944f25aa863ddd5b17177afc5b6fb4f23f77ec39d4727d2d6f1741dbfedb70d9303db2aded2b913e9938c1e4117a953d11e9e786c7965511e7160141ce10d36fa0d7d91ba221d9cbcf65b9786176261111e7160141c95c11bf1421cd3d7fd33ee48ee47e748692945e239dd8fdc0bb1108f74ed8fd5b0de7bea485a24c5523ab5f810215863626611a02d3344742b636266d157a9e40807b1b511c7f2fa95b7d54d2caee53856a5b926b013e3de8b811f814167c62a3ffa771e1c98585b8472e78e35e35852ba324d4c4bf2821c2b49d5bed10766611efdd059442da81b9b65c6b1f1a3a118d262b81674b0f3fe0b else (if i < 16 then 0xcbd764fb6dfff66c4ff5596fa128afc4caa2446ac3713000841fe148df3435bc100b8b10a90907120703807888483f2deb5d3c3231a605d381e360f8758a986762e6d10f716cee35def5ba54faf88d636564ee6f5621c7f21531b5dff69a8f7aa7a770c4711db81eb82f87b2c017903846a4a443d2a3f7f9728f7beef15ca46f650e06ae03d7832b92eea9595e89e5e1c03818c6217c083fc291be65f5f0422c3c6a880303898321e9e08e747e2422291dce6f2c0ee22122fdeea9de45a020f3ccc23cfaa3cceac56d5c0bae07c75164e9b114e93f6b624c0ba6c7d063fc68fdf2a7a4e68438e6998579f44740b2f7c67ac53d721d19bff1a38c04eff875bd980a40e75a8c5f41bdf7b295fc285f1f53fb6d3ff5441fe12838c6a311693c741f7e84175c50a4a047e60cdae353f63cd60ba857c61aa4d1e3ce2346b91edf0ab93ccaa2c4388e11693ca67b387a688f74d223f03772ef81ca7b50043dcea31389ebf1e9608edf728f1b3f9e7be8de925cd0e3442ac3f5103c05d6f2ca230e8c623c30d003d117a9eb51dc6be67a743d02cef0e31b80861716e1110746c18139f8238ee95b7a00e8a487fb51554a8f9e533cfe97d5bb88e47ee2601e411789ba18fa5b58cf200d2dc60fbc486bfd1c0a8e407247723f722f62ffe21c1847d8002fc08f925acf17c9b8185524e3228163f34532ee3da621637724f72313eb3d4540 else 0x8067fbc8037fbcdb5b7dd163225aaa2b2511493c120b11dbeefdd99ef2c21b7ff5422ff92cbc100b8bf028483854a1e008240e0600d8c4e2e77be7c038028983018088782462a5178b027224f2821c)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x110c59a40804a243a3a14ba0299f9e559d1c231e9c9b9a585b9953565797504e9520511b4f93949296919890541d4c258e8d262421228b8a8c89284d8727521f8685845a88838f828117, 0x20685010084830504038281, 0x488020809078606858405830387828101, 0x1030a000989880b8708860706858405830402828a81, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0xb2fdcf5b178379abb3210be6add8e45f0bd31b2c6f32e575daabb32a4397c762cab4f507644397a72e5ec369f8fc803274798c65dadae5c73339ff806aea4297b72e5fcc86d770eaf29df1da4c9b53755667f2a377eb5217ba3c76f9e236cc865b17ba7c67cc36d766bee907f3775f2125caa6add1db67f2db6ccdffbdcfaa7945577b1fab8d2eafe86a0fbd3fdaceffbecf279bff7957df6794f338fddf437b56ee5eea72c37b98eff5fbb376d71e52bb3f4a534397c769ec7052fd19676ce8f2e571fffea4dd68f433b69d6d30db7e7f642687ae76a92b2c5fdeaf7791b5ae5e1c3b34dc2f0d972eb0cc12ab77e6a1539ba5739b9d3596bb69bfab5d1ca6ede06665bdab37ccf3c0ec426ad665784fdba5bdab4d16babbe916d6ae2e55fbd2ad8591d54ba7eaecf8ab6b3375c33abaab2d46379f4da387cee5b9548e5e58f6ab67ba1c5be3da2ec3e1d07d97df52bb79b50d640b758db59a57d358b43f63df8ea53a96f22a2983b9821333f66399ccd7bad0f52e5e5eaf7689952e4e9d19ae7786fbe52eb2c0ce3c1fdaecc7362b2b2c76d36ed7ba374cd7b9cdc66a37ccf3dcd18594acc7ec9eae3b7b575b2c5fdd640b5b3797a27dbfb430b1748a8e8ebf9a3643379ca3bbda6072f3d9337a3e97e352387aefb25f3dd3e1d8fad676d90de7fb2eb7a580a0d9bcba06aa859ac61acdab67acd997b16f3f993636c2fabeef else (if i < 2 then 0x4bf53e2f0c2d9da6e5afeacd611eddd57e77379fa5a3bb0c97bed1b3bf5b1d4f154fd0673cc13955a476773a9f539b9a7ad11b4fd0675c53c15cd1fb7f4fd5ff3d7560ae60ae60aee88d82e8edb3cda429091adea624887ab1aceff2fc58de5dbef7b15acbf2fc5878efa36ca3cbb1b43d971f83b103943188aae1eff270771f05edbb1c4bebcee5c76b97f52ea765748cbaa33d3c4197dfdb6d8667548d659e6f87f7806cfe11d75c95587ec03b57653a6df7d19d9cc77a771fbdc3dde599c5e163e9eece8fe5dd9d3d96dba77797c7585a772e3f06f3ba6793cdb1a4649f1144e53cce8f85bbfb28f8f358dcddcfe33aa677f759308fb1b4ee5c7ebcf65867d65dde676df605bddf8e299e9a8e5177be93df76aa57ae681bccd5f04e59ac9379fcd172cd635562f901efc8f2589575ec45f5476e6cedf2389c949f11ac2ccf2cb2f80edbe133651775d2e5c76b6695e591c55d569732dddd4d96ece6459d74f94d27abaae19dae8637963f07733594d3d5e5dc03e5adcafc8339e762ca451995de0f28e73150de86f7ed079439968bf27face6d71f552b8bacb1c4f2cc128befb01daeec8ced66dd6c6cbaa093312acfade51ee1d6ee45d6586285e59515d6bbd80ed7e1c80aebdd191756376918dd4c6cba9893312aa3f2addc1a4cdc6a38f9fd0682936d306e329eb14de2194c359e5519cbb476ffdc2b65306faa2ebd5d else 0x0ba183bc840c62054ee00e4e043bfbb0fd36b0e98adad315b5a3762cb170ffdc5056ef74fd5fbd55998b296f3fa09cc71fd0fef318dfb784cfd3f5f66335ff806dc03b8206f20a62032ee008ceb8300973fad13582060ac82b880db8802338e3c224cc04a6e7200553450219f0f8b7765a0205f49637d05b6e31010f7002b99df1600a666fd31805645602b6fe93df7e206a47ed58e2defd73f5562555c3f75f94d53b17537e40f9e77154def8eefb9fc78b32bef93e1f62f9714f8dadb5bcb6d4623fdc87634bed8cfb26df9c32dad59efce81d5b6b796da9c57eb80fc796da19f74dbe397d3b6e7b4f7eebad3fcffbfcefee6bb5cdf26a56ddc13d6ee7ff77df91fdf9cf0beffaeebb721ea7ffddd1bd96db5d68f930efaeb142de5ddd7dbc531d94cb3bb33cbe632fa5fa3b3836b3dee5f11d9d8e0ec7166c7f7c931b6b2db4de7297f7aeb6044a8b5383c3bda3c399e516410067ded8dda4667cb38202629b765b6b7ff8aef9cd066a1be6796e84f012f480e1ef1addbbda028d15265fd8da20bdfbccf2c204d22f1a81bf9a37431b0ee8ae3680603e4b476fcce5400aa0f796fdea990e60eb5fdb653fdcd877b92f359f57f740bd50f358df79958e85fb37f6ed777bef320b2d777963b9a516d361385c5a6fb1f5ee8c1bd39ba5ddcdda329bb65b6b004cd7fe666ec33cff0b4bf376b3f961ba46f7aeb65a637d932fdc)) else (if i < 5 then (if i < 4 then 0x6f0cfb3d91f3f8338aacdc125de4eb09237f54ed228f31dacf95cadc451479185dc4603233a67ea957b41f4de42eb28822893c8c2aa248228e22890ca614540283bba8228a9352e4516026a5b8cca9ea458b6c0930e7f5547e4552eab5ebb5af9a26f247c90d957252dc8eb2b3d798bdfef92fa1883c952f9722993f6e4751451179164d2451445cc405d3880ace228a24cefc322d3389690553e6f0ef3499e19c25db6f35b17478ceeb8915911b8aeb96b01f1ded9ffffff36f97728ee79ccedf50ada1883c8920e20976e0246a38e3c994cc299ec89c1c337b7f57cc0cdfae8caa66b2a88c6f178b48226f22881a620a96e0268aa8e18c297332a7121c99c374fedbe010bf0df62282a8a1850af2246a68a182b886162a9860da40176881041751430b276da00b790d2d48266da00b9139fdcebe1d417eef0567ffb03bd65d70bdae6537d8b5bd2ee875f60cb9bef8f55a4762d6830ce68c8a36b05fc04657bfd1d5effbd917d5866c6a1fb7fdfe587dbbdf7e1bb2486ffdb5fd4e03134457bffd2733c82d84027e8edab1447e5eaa400b68dbb77b7ca3f6df65862bbeb1cc3f5a82b92ab1fc802be09dab32fda372cecacfc8e6712adb02971f83f9674b36c7f23382a8fcf338f0798ca5cb8f76ab2dc80318dab2f4a6052ebf17eacf159f7fb49d420921e42dc40cbcc0298470c68ba998214ce322e52261bf453c1ec06e else 0x0a24105f277008b721435fa1f31037340393020430a56f54a0dfb4dae50f640201ad560d90bff95697afaf5d7e72f73598b2350a905f7f6c537ffe69189e3354a1d8e521ea2d4e840fe10cf576c687a6a119bb693a27c0ed771bfbbb4c8c1d5e290fcfae8ab6cd945115bdf1ea62fe759bbe61314419ca4b54a158114e844374c689e6a139351812bf19f61255a8851065a8b6bc452d842843710b21ca1023dc8c1a91a26f5188ce1235e22562345b6468b650a1a950cab819d991ccdadf48646c5b3823bb9a6d5da46e0115d9b55ad0ab552792e3558d1d79f8e6c8e0882498f3ba0fc9eb86b4d7eb85ea84b4ebb5da510567fbc95f8f8eed60aae9fcbf1be6c4544d71f307530d0ccf60e2543ca3a2b378c6b3a188edb58529aa22b61bb6699acbbf0d6575369455bb6a3794d13baffde89cbf4cbd1fabcd61e7bd38e778fe9442aa399695e3b3776279aa528e74fed89e530e6c371403fb20c9f9d4fb3d69b70194227a8339a73220db1209ca07693fe09c7fc0442c50123925395f5f909c683f2ab74480f23890f6a3cf9cc71f4dc43c92c80314075a77c33fd251b70d132de1b1dc1239968bf767b43790c7981d62fbc7621f75e4fdf1b1dd5044bcafdbe380e4a7eeac47fbdd51d136983372d836d2e8228f29c999b3ee8b6f649bde0546fd5136ff68bb8b3c8d788331f8fc584ca38c2ef234e230d59b755f5c23d733) else (if i < 6 then 0x7d23c0142cbc0befeb54064efb9cf6f36b30e57578daa707788e528ac2d3f232c59a70251ca53cef8c2bcd45339f36cda77d17eb94a2386a0b503e2d8f521cb5c565a2862ae13645c9134e51bc73113b459cb6d7e4d56d77d4385ec9de803af44376fba9f9b4da1e48d6b46f09d339f22e1b8afffbaf2ed37615866210d8fe6bc2dca98ae70c942296c1bcbbe88b9f5faf1f2303947a1d9fa31b6a7b56cc6b3f3ac72e4fbd35bc4da6de8fd5a694d335b647c5bcf6e3b975cd2ec7727a7f6cef223714378fe17d9f7abfb7b10ce61d5bdea7fd807317658a2da724efdb348eb1d38b6b92eb7dda8fcab135dbcf63bab69ece7dda1f5b1e63e9f263b14d650a538eed2e6fdfc9aed5e6246f7a6b926b9d49feaea4e6e8863e9b6294f24adacf38b36a530a539eaaeb99b41f616a77297f89497be93989a5394b55ca7f49ae5bd27eae5cee3cfeacd8a52ae5d76da917b23826797da9be6e49fb5125354a7995624bb8123e293d35992456294a4d42ed4d4a529ea526c54dba84eb244bb84a676e69569a532aa925a5ea29c9b79d26a91f51ee2835a98922e528af5213458a9b489225dc952a7d944e4bbcd2a434a7a94a5937f1f293bc6f3b4952df76a43a246d7aa47e6cb46ab901f26fa73d8f15bd166354a2fcba17bd91645457a44df4580d511e27d27ea7189a4354a13c4e545f37a4fd18902b14007da30209f476886788 else 0x857cba78810ff8d457e8d3c2033ef6ddb1e9d3f415e115e1697906f874375d7cc07d185f60d3f269ff80133cc0a6d98a7c453eed1ff01dc726968ea788d9569707cb01452d7e2df3f40c52f8b89da63c4e5318df4e36b63c0e24656c757cb706e67118656f956c3cf10af1b43c75f974f11a2ec3a7b7f515fab4f080afc1d4e92bf469790bf16aba9881d7b04d3b53505ff132d156d8b47cc0f7357579fc4fbbbc6fb8b690c7378d41ffae58410b791c710733f03eeda40b37ede3bb45298a23cf518ae24798114ed1491716d1df99bf21f6386a0b90adb069791c012a5dfc770f1d7a038a43abbd9d8af79b6d456d8e606af7f60389b482a6d580cfe6deba5ef7f3ebf5b3c97cdaa7eb5031cfa77d3ca72840b9ab5ea486e981643eed7b3b3fbff419c57a29af973e3b53401452eee80d107df4d1f6bb451eff2d3e75a4582df2b85a187a6a52684e5185f05483d98e9038a3bc453123bc089faf3a196a5342af3a156aeb197d4468ad50841a1420ca284f5183e2062dc286fe2cb46d40453a217b6594a3079294d1c7363034adb60065e78a81d3f2f0b4afe700054ecb7f8b1e4886a77dfcb4f35ae8eb995a7226e73cf27f642df49df2cea3411510259457432764af80e8a08f03b54e09e0d7a8a228a5e83d2d6f5394e23271c26df284eb84e75dde997b9a83895ff8a74dc1d3a8a204cec97e4d5edd762555b7bd48fda7))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x5f175e119e96db807c406c03f2ebf215f9b47cc077398f5319df4eb9c372a89cbfa13d67ed69f4f15d362fe35ba5218ba7e5710dfa0a7d9a3ee0ab82d5a7e5f1cbb6c2a6d980efa0cb791fdf4e36ff76d2ec149d219b1b8ab42141df05b19c17e8aba5fcf3583c4d3ce0eca90f832ee77da0bd55b23f8fc5d3c4033efdb96c1ed775fa347dc0570398db80f8db341bf04d584bf8b9dce7257c35d726cbe377b6011f8385e5f1f01ff015ef3c7ed9067cac5b23cb1b88c35c5f102f6742f8bafbbb48c9ec5cf377fe8660fe6bda1bcef95baec3bfbf2ba2ab8be8ed22962bf879fcf3f8ab3745a7ef1ec8635af0f1ba5f97c7b420153f12ee3cf67b0dd2012c62f57f5d3e44ef9816d08728eebaeff628ec3a5b61d3f254fcb546390cedbadad2f91f10436a7fe5a6eb68054da3017f927a3bbdd135bd0d456cffdfdf3905ef60f33cc5279cf3bcc59fe25347ce55caa945a5f8d4e41d98511e8733fa1cc1783a6f714679ac67141eb178764e219c5d38a33c664f7bbd69a1ceb3cb33d2477c9400f3f83de25393601e87477c3a577146796cd9e91985477cc255cf288fb1c476cbce32ca477cf44e2104ca8e32ca633041acc8fbf5a685faf5a6849ab2a38c68c4c7035b431be4ed125fcff9d732431dca2ba00c7588227c546be7ff74f1ddf86e39ac1904ae08322d4fe13d5dbcc0077c8657044efb1cf0dd3503f10af1b43c else 0xf2afef9742e2f2a5947c5ffbb2760a95a0605c7ebb94f2efad7fbfb7f3efb65b4b2dcf2dfec37cf8dcdb7e0d1e4fe6df6de32953eb2c6f2de6c37bf85c0a9efc1aac151297ff2f88b8bceef3ebff6a6791e5a9c57b180f7776c678b36e4eaf7f766791e5a9c57b180f7776c678b36e4e5d75f5a72be6a4abd7bf89e591c575780e9f7f5176165962796af11ec6c3671d3bdbd5b9edff2f53eb2cb2bcb5c4623ebc87133bf1d879eae4dcf7d79285e5ccc6d468cfede94dc5227bdbee4acfe81a154bd5a818416eef8decbde5945f909e5d44b2a8e8b65d22732c5d4bd5a848dd5c305d5131b120cc49d02ad7c8521015ad72a56772b272f8ee5f513155bf6017effa5e39413978f7ef2bbfedb71d999cb72bbfec7b53d06dd7fbbd886453b58b9b03eba0b5c03aa06f3f37145da6329833982b9a7351de68cea84849deef9ccaa96c28bace4b25e83a5a41d36840db2fce78a624ef6f28bee07bdb0b6c77f9b2ab17e7dc9a0cdbd19c0dc594ed813c9c51e0884fe79aeb19e9233e5bbb7fae8f38fb3aa84ee479833cbb3ca37cc447d93c3ce253936cae8ff87482a9cbf58cf4119f10ccb134142d231bf1d195653b819eb1ebcff5113fc7d250b4111fbd43685013b93ecdbda9971a507694118df858cebf2b69cfaba0ef9660be20d3f238bc22705ae080ef82e26979acafd0a7e9033ed2ad15d031bde6b13e4d1f20f7f80e) else (if i < 10 then 0xd6d6d666df9a20cf2154de99cd5dfed365c1b8dcefda9fbdca06b02eb3ddeff7ce03e5dfb290b83ca66f7e9fbb74fb9f663bebacdb5dfa9ded5956765a958ccb69dbf77666b3cc7631717920fb5d59322e1f7efba9d97ebbac53bda79aed81f6d869b50bf25a90ed6effde0eb43bb27953dabf2bd7a6e51ec87fb67f1bd47c671968cfe3a6b47f971d42e59dc7d9eef66f825c420579060dc4072cb89741038a1967ef300db381a9ab9a60ff00b65bbd7678a3382ecfbbe5735f485cfe55b9cfd60bf272b7ff925f90e7dd7e7fadb37db7fcebb94e2b108ccb2b4275fb0a3cd9088271794550d52f18975784ea76fdfb2bc8f30879b77deebfac20af08d5ade6ae7f7fedda4c9dcbe6df70ae75659e6eddbe9642e2f29f41fe777f607ff65ff696a75b379bfbb55a563ad998cb25e4f115f72fb82bca76bbfe151297ff7cf8f75f943ebbccffbef3df9f5dc2ba5b3e0cec16c115f7de2d9ffb2f4bc8bbe52e87a837ef6685babad5dcaf4da421e4093643a8bf66b5ccbf69e44d17dc01ec20833c46b00bbdeca0fe9a3d41e6df34f24ec101403c6503bde53181bd1480fc9aad15445cfe55997f4e72cde9c0d7ed97f9e724d7bcbe7dddeed3c66603dbb9ebdf3cd93cfe6bae15e415c4067a627f51561041037905b1818eaa51afab5d68a7677b3b9bb0cde7fecb081ae82d8f201e16e8a81af5bada84761e80fcb57fee42e2 else 0xfffebcfb6fbfe7ce0ef7ffabe66c67fb55ab391b8a6e2f604c353bcdfb77951567b7ff2aceac7a4cf5bdf68c55bb2223043f3befb590c78cefef5fb82f14b7b7bb0fafb1acf37699c787cf7e7ff7756f677b1e7f45b1843c857881c5b1a798dfeddd2e8512f2b8cf166bc5d7157f7701bb843c8502e20516087b8a29f8fee1027097d05b5e402cc02261af00c50c0a7b8229109e01d2ffb7a2ec2d2f20166081b00798df4cd9db2ad3bcf355fe7eddee5e0b25e42914102fb040d84b813143c2de628ae39922157cbf8b299490b750420171090c2c66af80c57455a1157cffd08d4ddb156037d2b2f531c1751d1374d5db5fdaee76fd57b19dc103d6bcad59aa77dbf55fdaae9aad3bfbbb757d2a590cf6b6ae76e9faafcfec758269ae2ed7d75d667b68b55a5276aeaae3f29f9eee6bbe80966950cbdce5eff775bd0d04e3f26ac0aaaafa6b416e7d7fdf42e272b8cf7fb1fd67f7aeb67b7935a805bf6ecfffbadc9caef76a5dba5adb0fa5645c1e7f5fa7cefa9d65feb59cffe9beb3dd659ee5d7b290b83c7eb9f6ffdca5dbfff48c4dcd6abb97edf95c16cf7b88a7cc03ede9b6e06bb9309701f7f2d8a5dbbfaf5d5042de091ff5e60bac50d702b7ffe9a1bedeabf59ba4ee6abb97ed78de78ca0cf238d07e607fcd0692f60cf212620516087b8799edbfdfd71232c8e36ee75241b7dceb37487b9e8374fbef6ea867dfd6)) else (if i < 13 then (if i < 12 then 0xcb2ff1ecbb982376a88ceef0d93fb31b9dcae65ff1ce59f1eceb995f962b894ef3d97770653b4d29a583ffb35c4907cd67dfd70204e372cadacdc5555ae0a58c4ef3d9cf4d2474108ccb2973ef1fbd323abd2f4d4c0731d1e59459cfab47a777c8a3eb9ffd93cd9da6d1005a40dd5ad718e942fe7dfdf9cc233d73197b19fb590eb9ecaf9fffb25cbc4cbcecfbcaee1043de587fb7772e06bf43de60eb1df465fcb27f0ec218d65c7dcdbf8b5c96e5b7801dfe74e106869751427ada69a1bdf2cb6a97c76ef5ffa0a2a46509a4b7437959b7f33b88840e3de4817621cb143b40eadf4ca982795c5e565ef67de5f7f2f8bb18b9ec5f36b82c8fbf2af690c7e86590357ad9b79bbd87da59871cc246bd453ad84dad77e097fd295948dbd15c156923beb7efbd57717ef1ff764f246fc5f9b7f0fe559c29ba9cae8e3fdb9ffd2aceefed33c59955ffa6bb34d168f6f56cffaea6632e874ecd59485c5ee5d95714d9cbd2cf4a949dc73fdded9d067ed66fcd3bbf065cf617d710657767ef752f3f7ca638fff5207ac8cdb447b6340de2ae2f73f54f2f4be3ad79f790c790f5ef5f5c03ee54929e763a69df01e43dc4102c10f602f3ffaa2803c8eeb2c2b51ffc6541e471a03ddb23db6fa60c222f22966021c15e647e550c222f22966081b01799758aaef80db107d1431e441cd96209d1fefeee7af4d21ee3a0faf298aacf2fa779 else 0x1ddb24b0d8c5711834ccd965c6b394eedbbcdfb1812476ad8bdbb02ce6fc397b7096d2651b3faeb1247581259041ebe21062b7863d2775b9f5904461672c26b6d2d6a6e7a42e8a20a60d56c11fae0571b38922721be63d9c81154009eb435bac7d2d68755ffb54604c0b34111b641ac21e06a9e75491407a2db8f0ef3086198ba9c04207c6b444652e87a1d0813193d47392c8fe0e73c66226ecc234aeed7260124c3e3026920282867813d00458c10ea1e764707b8dc9ff6ec37c1373d8a61b1e15e37275331d8cb37f802b583e8c0555a092293bebac837fd37deafc3abd47c5c8857a8ddb1e63b46d65a353cedafa5b8d26a58b5d0109a42eaea0756a583ca58bad8920023b3ba7b4c2d4a6784a974408d36697411fae066db3881e621be64d9cb1cb4d12d689ae50fb6ad0e9beeaa948a6038a288d320f610682543c4d14905e292cfc1753999d533a0a1dc934c464be622474241349c51344f62fe6ec9c083b306d6bbb1c3b08261fc9245240d0076f016a0029bb41289e046ebf4cfe671be69d33d85275148cb2f9d9e2c2380b8b79365df0941d1e8c05f54f255376d65907fb2620683d355e9ddc2399561717eab56d1b65946d5da38b476dfd7fd1fa4e7d74a15f0bf9022b1ba98faea302348caa8b1dd9487394470d284212b15124741009d189e37225d129e9f02b1b7528ddf0d99cb2c32ca2fb67069fdd4474dd) else (if i < 14 then 0x461a5d9cb1982e34d373cae862ba99a726ed8bbf946ecad07ee6d5678f18f45fd8a88ab236884ebbe8b4830ebae87417d8e2922482204fbb1d218f414c770676099cee2783f3d993eee0c7def2748476dd7d9ceeea4c7487a4bf9db45693f4ef7417b85b16e9bed80fa680df139524d1123fd6a79b604e4c154d9c58c4744ba0c5ed02772b4f41257ffca488588241c39c1f054911b1043b8729e25c0018c9040d33fd284d9a2822a660594c11677c0a7ab5ba90ccd1ef08ab1e284362ec1e99e847651244137104cb628288a288b3394c64ca628a08625ac19439c4344adc41a4fd1132931e9a08a21faa28e2c7fa74102c8bc9228c282ac88df4451afdd005edf635b3394c0fe061ee03865fa62c268b0a7223fdd005edf627694f24712feec5d9199bcfe02a71be97efe33b06beb786e529b38a28e2b889b32ffe300c0d2f63c3fb14d6b4bded8c8ae196b0565c9e54897680392d69e503bda6fc3e0989e4232927064277d1e9c41b01fa40df30fb3ca8ffa17d4f624b20b7b80f7b4e0615c476c6620ed373728b6dda02063c98090c3b1d0ec4e917085cadfa0f8cf68d5f6ffb39e41bcae413cbee18f79aed3042c3283baaee987f646b3f19925ec1eabaefca9fd3ecc850cde8d909aa293baacee7e34739f5c99038bbcbd475dfc5b19fd3ea4860b1bb717435d341a12bd81e1caaee639b4cbe7b932e73fd759b5cfbfc else 0x8239fd833ee9207f284660d030277bf283d8f3f54ac2e8207f28ce604ecce96da7b55b3f10f4fca0e8f7bb0791303a688c3ef8b13e5d067362c238ff7724496d78e339726c4874fa557bbb31ecccdf0941bfea9fb33bf83965e8e8276114a94371176a499324925b390de937a049f4676e1286217a17fa9d0e0d899ad66ee75448d2f60e5a3f4642ff23f71c7545f6ffe4e39b68ef8b73ba290de9fda84dae1d3dda5616d225358a1d615fc19c8d9ece9bc4286e8441c39c1f319a498b6246981373f6a217c39318d18b1e13602a5e251dc227e992cb51f4a444b1220c1ae60c24dd44efaed825250a51ac08cb624a14a2f3334c88144d4ecc3425a2bf11dda4437de8c7fa7488b02ca643a411fdf3330c6c98441cd1e4c47468ea6af6cfd3ec84883ef4a44319aa508c087b4e862a74bada693fb44ebb221b8baede264374a12714e2b607b14fc645a73f9e6d14343f99bf9d163378c6b3d30e241a904bea28833c3fa53f8f594c63519db15b9ece20ff934f79921b3977ba4571914ee59ae1ecff8e36a4eb6c133f1fa3df9e3616d519bb843dc38f7929e31ef20145a2b24ea7f447e5f2f40589b1eb6ee7898290b49db4567fa7ddc5f34f1cfa5ba3a6bf83a956672c621abbe42accffecc1b3cf1f7bb54b62d5c5f4071449acd2aa3ba79bd21f658b40695246eca2bb73ba69436bf83746fea7d3481961741187a1c19e53)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0x6fed2840616bdf00e85becd4bebda5eeb77483c68ec8d473ac0e03dff85e17f454239a2067b1ec222b0d144586dbd56f1f8eab15542888f4ac5b50422b18e770a22e0bfa7c3d1a66f2280adab3faba1ecd0331fe5b49f4bdede6ebba37b3662445e4d1a02c4ae307f1a98ce68a67f73aeda2d3dfbd78769cfb8fbb3f302d77a045ec9232f28ef2169afa77b63a2235e36bba8c207decbd21ee96f1bfafed41ac877564074d9efc7435cbd52c69b3a4dd9bce3de8e5ea511dd541d722fa6af4987fc9ec48e97144edb48b78751acfee924fd6f38f8967c11e509a3c690cb5eb6a77fdee55cf786e887b512f9271d78fce24fdfd57888ae0f3c7f23feed6f16f3a822411bb5b87768769321fbfaf491c7f128f83e51bec92d8e924b49b1efd7eb72352a018f5bada92e85f874910ad4f2abb3aa5ada328a0271de9efa83f7e07aa9c5f094a4ba2f72d04f1bca35f1dd541519f018dff9376a473583cbbabdece88ea6d8ce82e3e0df1aebb78f6b62d34e9a2d3c87a16d98f57fda0df1579a034594f7fa47bfb675b9e3c6df447ba22fdf383a2dfbde35116d2bd2131769dfee84c3a14631abb5fa62bb2d50c9049d515e16384fda7404e49a7b349a49b30a44b10af696212e97e3cb41b8264e06c3d141f3027e6ccc00eca0f3a8cdf576f5f259dc127e94e45ba8343e240d23d7e77c5ec4d91211df80ff541faa11f4b4e87c0be else 0x6f9d762fe1fc9938bdeec9d47913f7b2f437d33d1ea7284d8c8574d9b92d5ece4ad7bdd8d5affbffccb0c3f8bd7f12fdab4a5a3afacf4c48d7fd307e18aeae7ff7125792eefd3bd30ea3d0f59bd411234816d38667ba7abd1e5de78c7f7861d3765918be75b4b19e4759f57ab4826866d36f7d4ef779fdd6e7749f2bd55db5cf94e8514223f941d2a23d70f5960fe913fe20c0f9439287940f53cfbf0d5261e9f985a5e7f81b949ee31f06a9b0f11cffed24ef2e1e9d3ebfd32dc8c56ba7ddfde46f90e449f7c3a27f4868ba2c39fe73cb2eb2991e44eca0e33f7f6633fd46243db96fd7eb3f6e02f615a7c3cc74c9f1a334d9265d767e791fb67e8cfe33d236dd8644a7a7ce3a5dc691905b52646940cc7fd9d56a66fd27bc930ef4a4eb225d71412f87b05d5717d25366fdf73e7535ca3a48feb17b3aa3f434cab8482451d0d7b2992e4a77278574a68f7f7a423349ff5a2631e403eec44dd7d5c33245d65dff80d4d50ee699fc1e5c9aca14d2e9c7ef5e29e3ce44b2a0e3d732895fbe2545965e8feabd99eef1d81da5c998b4ab8785b4abd3a3c73f95dbba32f93f93e3bf55d56b178f3e67d15dcbe9302daf3371d7c5f53f7597c4d95dddbf59121f57f7cbb993000a8b114413a6b7d20273603080491366aa87e5e6f0ff4c02282d46902ca6b0de02b3398cdc94c514360560bd395c5f72eebf5537ba34b62f6dd7bab6) else (if i < 18 then 0x1c723c5cf06f5b8dacae5fadafd62ff872a9aed1341d2d44c3529787a36f96becf591dcdbb4b8e79ceee3eaf47e9247dc1b31b5cbf5dffd557f7f699706e5374768f1ec6c4e9751964d342e2059f082ed8e0f775cb909430b7d82db3907b1f7fa349fc058474a1eb88b95cd005e9b7fa428d6cf42f72a71c12a7e83ffb38244e4fd1efaee852886307903845abcbe8bbd340c741b61f48fcd5b5fbd171880c89ff9e499cfd9f4d9cd5f51c12bb7bfcb75d88c4e9ab7bbdba7f91bbaad1b450e972b4f74dadd7adee34fb7f454f5a30faff5e3f1ed7a3b4800aead1efde4c2d4a05d5a8d077b79b50f418a33d6bba45bfeb5152a21841a06114cdafe89212c5089208a3687e4d5341294af43d2290bdc005a3ec05b78aeb719d1694e876754374ab695ad0a1dfc30597ea3e0b2e58dbaed0add50fae1f5dbd822e6e1982ddeb28bd7afd4f3324f8e67b3d8f3682519fa7ebd123a10574dd787e9e9d76d169770959335faf54a680ef5e77bff692d8dd753e7e5fbfaf8a348911177cbf9bd091b8bad765afeb0ba2c73f25598a112411e6d2bcfe8a2ec9528c204ecca579fdb5104d0ba8a00855fa1a0a739fd7d757799847b33c8c524aeaebd68715ea6364f9bdd9eeedf37ad4d2483e5d170679cfd76a3679cfd772f627eff953f29edf9daecbf67b8ff1f9189fe431d473f9ec30b218cff17bbcbbd7c5e339fcaf73c49c2e0f else 0xcb2c25ade95d2636cd1fe1f7774b4a1f9ca5a4cb83e9f1928c1e7eebe94b0391ee28794f09bd043990f375dbc9180ee1f71de5f5b425f221e72b26d5c9107e8d98efc8127e9003395f2fc9841f3f594c968accd91ce6d294c5149969793e4e5afb21fcf8794e92b2d4a6309db198324d9a9e93a73425696a88bfcbe91236c45f9db234cce3c25f973c85755377faf4fc343d30c6107f65e2340df1e7396dea44af9c3cf1ef309d662c86131d18d39836cde5309ae8c0984ca9e78429fb35ccb989c9c4564ced9df07709938f8a9994c2f9a39cdbef48321fc28f9f788294a524a5294c61a2343ba74d91a678ea14a72035a949537efccece74e915ffb2d4a5a1265e88bf325d0aaba4fe94a5b6e4e9f9717a2443f8d7a6308569d254fc134f9d9294a474ea0914ffc57c9a9de3898e645a53a7f98ae14447329b52f1a429fb177376ce26b66a6afbf9c384895edd8b64bad4a548a9e29f788214a4db1ef11b9e43674ff45fa6759eaef817c5b4a594f6a44b985f21fe28cd42fc4da2134a42190985f48fbe917651dfe9205a8916a206945d1982469fd70537fad43d63e60587f9aa5eb07e3c06eca22f59443d88021ddb50ca8e16a21d545207926fbe51be90f8badff6541d55443128a4d81521f7a51cf2896ae16affe5c7218505a9f657fb5345b7199132d5fe6a7f5a673a12d9e0bfe0abebd171c82788d5fe6affe5c4f1)) else (if i < 21 then (if i < 20 then 0x69cce2995c85f9c74f06e7efdfcf1e4c3b1dfdd84bf8a9ae3a7f945d32841f3fd030e74725e1778971b9aacffc45a3dfa564f5401972648e1f55c967db841f3fe7309daa54a4ce348041359dc34cd1d4ec52f34769c28f9f2ca653958ad4d91c06d594c54ce9542b537492bf52df8fa4ee7fda12f97f7f828cbfafdb841f3fe7308d3a4d4a7e1cc5ba4bf8f1f39c4675aa52914ad4198ba914a9e939956ad454594857ab1da551b12d0a3c4e3bfd7bea0bf92738a6c6774bcd9c54dacfcf12f8eff4ff46a15f143bfce7ae833ebb8ba79a7ad3e3b3bb3ebb2aa60d4a923e9127c9dfafa70fff61977cf668752aa31f7bcbd39db48be9cc765767c20fbbe9ee3aa8e9504fb4ba2ee7948d3731d1744ca732fa0d4ac53396e13fec12f6f8ac7714fd849feafe7e9425fcf8818639b1ebeea727fc30fd1bfdf624ab87f0e3278be9539eea74368701356531759a7ec244e16fe82c76b1549ee894fd783ec410caf63153db5192a59cbf2b933b7f82ea8f7deaffe72e6523fcf8794e9ff254a7309db11850d373ea14a6a921fe28a64fd8107f791aae09a4bb9474fa24cf7f47feae3d7ddde9774552766f94bfeb4ce8bfb4b5e1f739d5529d21fc20e7ebb53711ba895a72fa589e8f756df43c194a761e4797f04baf98be2b7f4e9d21fc20e708395faf6d8934a7af66f496049dd4d4d2b13c1f39a9e829cf5cd273d974137e45a6 else 0xbb841f3f4e4cb34e7c63da65cb4ae9f4d3ba1348cffeacd9efeb5f594ff8b5ac8ef5fb54cbfae973fef08cc8f6a7ecc94965e2df3e9e45fb7fdfbe4effc9427f2cf786c58a312bb753e8f9df5dfa8cef5ff995a757117eebbfef32ac4755c26fcddf4767c26ffdf7b124e43f1bcae942f5fafb553b3c586259a5093f367f1f70261f9026fc6e3f2ab32ee1e7f754d1a3970c6d43656904727e4dd53ffacd4afda743117efc6431adea55ae6a457a55bf6a57ddea9fcd61f490584d594cab48affa539f1d4b1ed68ad57f5b47afd05ee5f7b5abaf44f873f99a15baea093f7e9e93aa5ed5aa55672c66d5f49c5cb52a5553c1df1b92e0fcaa53f7b0eef02c253d39e9951cff5dfbbd5ca9b3fb56ea6625e78dae0da9d59a159a25ff6f15fa55d1ada368f4fa252a3bd5ec126dbbc45134be03ad7dc6b4cf98a6f2271e9f316d1ec33f9f7dae9ffe7619e7eff3cf679f5d62da674cb7284cbb64ff51409a63542ee954a5c8f34beaf995a74b693905a431fd3853f5268f7f6dca16b548a7722d45fe431b92ee51ceb699dfd47bfd8daaad77540aed532a8da5cf5ae2194b287fabf863c56097fcab309f0c0e94bfcf9e61f9effa63af94710fe1c7e6ef03ce2d8af063f3878c71f90169c2cfe547e5f234a92543f86177f176d7ef5159feab8df04354b3bb1f4bd2a8feef5398766989bf4b8c53b9e3f967feae51adbf4da9d855) else (if i < 22 then 0x4a6ce71f96efbee0f9b60b5233da8059a77f31ff0afffcbef69ba2ba5bff76abc2bfeb5f673363fff9fdeb0d9d0678208da4ffebd3fb2f5b3daaa1f493a29e3e5b3495e749b66aaa1a4a3cd4d677b954d9ba3fda09abe9bf6c7d92ad6a493cdfd7427dfea1acaf587d7f84867acfa7a3b09cfea3a93e7649b67a542af15c58b423fafdce568f4af509b5451fd154e3f9d9ea51a90a95257e82453ba2ff91777effb4eaa64b117eb912ff5157dfc10aab528f83d51bc20ff0ef6397f0ab543e95f88fdfffbef6a99e452cacef2ee1671d456d2d0b6bfc47ebc9e05f9dd5b85eb732ac4a2bd7a7f7bb9ef94bdd976bad0aeba6e2ffdc5b61e1fa7f6b127e3dcb25a6ff77f65f3f62f2876678f1f75fc6b4cb97a9fcb9c474e69fe6b896fb057fef5396bf337fa9ab1e47d9b4b42ba8250569571f12fb6e4a4fbfe79f4d15fe6b5afde8db0a63f1a74fb5baf8762df5b06755eb63e2af732cac68358bf0abf307e8a22d360fab69f5ac9f4e6135adf3dfbf76fa48fefbd5efdc69c181f425cafb1af566b743a1b2eb5e3fd8907a74bdf857aa5aa8ff676179d6755047b45054ffbf23289af3cfff83fceb07d31fb0843c7d8ab4c04f5fd51ed07ffc47f86157a5fb5376aafe98fdff12b84ad727d225fc66bd9d20e1871be91e19bdbb12fe6197f0e3c78969518bce64b568d69711fafd169c53495c7ebd129f5da6f2e3768b3a96 else 0xfc8e84f48fe4fe12fc4789bf7c132a83efef779e08bf3d236f0be2ef586d65f5ef3e880d64b2a3ee22c75d10e6e8343fce39292741d9ae26fcfe96a7945343f6e138cdcf72ba41abeb4d323de5eff807cd4c137eabfbb74c9c26a4bf234d1cc28f9f2c264169ba359cf4643183d21a3a0ef467ab9bd4b7abc19ffe152a90960eaa8f8ece76e824ef71dd19fe7e9f77f28f9af8fbbd77273de4f1e6eff36da3a85ba44caba71c43f8fd459960f74f559c8c32c4b2b5e7ff4cc11affc2f4cb4f71daa335f2f7f8ee12c08cf61e51feb0fbe64fbbd1217fc77f42b6eff83b66e97414015cfa1670d726e90032dd03e1d719fe00bfc8127ebfbb2ac9d73229f397e93f7ddf4cdf1aff62fb25c41f69c7df28fedaf1971efd52a69e7267c2af1d7f5fcb719006f427ffdefc5d0742fff4b3adedfa97a53a2df5f1831c1278e09f5681021a4f640a6d7a6e8c0ce31fe418197acad7294da01ee369d3425b1b4d53a6a996f1ef3c65aa6dd9347fe949613c5daa3d416e6017134d53127effd6c8fc075a7731d134e59321fcbe96df439c36324de64fff598d0c3fce21d5e37b3b4ba7d90ce1f75d9973c8fffea8997559c2efbb9c9d2487b6264866630beadefe4727fd66d66ff2b1eaf7f5752cfefcfef507167fd77e0fd6e87afdebb4ffee6bac5e5337bc591e4eff8287fd87e56bbf9dbefef53a40bffa7ded741510ffd5e0b4d306))) else (if i < 27 then (if i < 25 then (if i < 24 then 0xf26f17c09c2cfe0befe3803a8f433ef941befd01fe549126ec80226775315de75b38400a8bf19332dffee13806481ccfb1a7b2c9f19331e9d5f5bff501fc8efea9ba493a40db518f14fce95fa722da3cab7fc76301a5c95eff3a2d9ecfbfeeead99c6b2a7f7eff20fc717ad0380ed049d62de1b7babfbb224df8617a75ffe138edf9f7e58f2eba25fcc8ffdd9520a9a006fce95fb0005af05f6f77fe54f197d5eb8ed3bf857fee7afdebf4e660fefdacfae37462ac0804c91fd14cf69eefab9f2c3dd1dffb94022ad2a7f40d885cfea593f9da07f4497aa2d1eff7af1d251b4f34fa7b9f44cfd2e9df3d7128a0df295fc97775f7ee5f52eaaecb4c13f21f95e9feddeb2be147c9a2df6fc22f1d507796060c28da795228c7a45d7dbc8efea91b9db6f3a754012de6df7f6ffe7bbc5ee561e5b8fef51b6bf3bbfff3a7430589f9639c5fbfaf7f8feabf6e777b8573f977bc0627ebb4df63ee173a8de5adcf4ec7d66d2d88b87c051dd363d97eef53423b91f77cbfff313de064d1dfbb9fbbffd76424b6f164cb65f4ebb1f94551b7343dd94cd3b6ed92000a01f74f55398964c32cbbe7f32d783bcae95576c74c1a210c2aa77f1f6fdded98491319544eb329299f0d47bb6ae7902cffa649faaf3dffefc421817fffd9de91e3ff6d32029851a33b1cff69376ae42ffab3fb668f8e8e73ebb3d32e334dd9c89439feee50fe0220 else 0x898a52fa57cf8ab25d05a451d02afacde0ab90870bc3d3aea807f21f2a212bf2fb57c28ffc67888ad615e9995aface1e443f8aca15117e1f95970ce1f7517bb82242aea8b3a2db54fd5d550f3f72643eda26fc508422d030d38fd2841f8a50c489991e3f5effe904aa8af043118a3c270f42543415fcdd9574ffb9db43708e8a1595e0f6dbca8a3ee8efd0df54448ac1b4dfa4185412a9c8ed986657a43986b864fc87a2247f1f453d90a7f6bb975f79faa15c11e1b7fe335714bdfd0445f581fc17aee8d9ef6d14918fba285a57645951f463af9421fcd4157d548e8368b556932b324445b7df10553de18a083f14a1481633759951627b2a7f7cf715117e284291e7f4305d4a9920f6fc59257f90985ac139f243d1ff0a763e841f8a50249e3c7a28a184a962458a7f0d2aa18461212a2ac41fa110c91056f4c18a1529fe89278f124a483f0b15e585a8a8733e7482a21cf28a158927bb841ffbef7efefae1742f247515455ea8c3b8f03744d5ea3f07c5152950c4fbd5f9fa4e7d0d0a1045a082281b4d63fc0b4f8ff246fedaafd3ee7a5d21bccdaa295a6dbfe6a3d101aebf22e8ae59cdf77e96e392f51b157fbd67d069bd912a5049348daef52f4703ed25eb4b3683e96fee9ae56ba711ffd0dfaef3ac36e22f81df0e9cee1b693bca461f4af0a77fd9f268eb7099021cff9dbf7740eb6fe600c73f65f257013e654401) else (if i < 26 then 0xd6921ca188f6c693a4df3be187a2efde32530fb03bfefb28222832575459d1772fe187a26f68f7fcf3ac8864df8e2b82fc5ed29fd29e3f3d70ea94902264fb8dedd86e8b8ab2fdce9220f93b45459aa8084845bff7299dd43d52c29b8ade157d3fbae328f93bfaedeaec2c1541a988b1a23343a6fcc9a2a2fff6298ac8154d69241411147dcf8a0e5111e18722a150d17737500470db6745ae7e53d1bba23f55d0fd694571e0d56925724504ca5fef04456ffe7e1c9b1fdd38fd6051864945a43dffef93b3227e4d1014b1f6377fe08a5479f8cf39f6ff89715684a24f50048fbfef6dc20f45545299fe30db9f56548259bd7b7db6578459d14b14fc9463a4a220155d93acf586a6acc86914a41ccc8a102b72ba56cc1fe3107edf65aa011eb891f47f3f4995a3265049dfd938d27f717cada288bea31c1fd30445bd13cf9514fdbee215518ebf5891bb28a292e83b428fa224f52e8e12f84952baa2e8bf7827fc504425d177fcdf5e11e251447e167f45280a57645891abbf7bd533fe5bfcbb8a083f14219974451fa509bf7471451fcbffdf5f51b9a2c88adc25fc50640fa2ad185954344ce932b97a5c511df4eb6a63a22f3de94bdfb3a2c08a86c3bed496343d5fd16d5f515bca4cae31a9fd8a5e9daee812fa27a5e68a1e3d8ac215fd46ef5e82a29f7a19fd3fcd41f8a108459c986983f8fdfe3a4de83f4ff8a14850ed else 0xa188b571459ed7be4b6a89b0c657a478ad2bfdc58a626509fdf217fd959435c29ae1b528ea54541bfd51a62b2df923fc50c4da4745c2ef234b76c20f455f66ddb0a2e8c7ec3f9dd065ce7f84b5c58a3e6e97ff083f14b136be665851f4bb9dc622fcf86b5d69b122f6df2fbba2be224b28bfff29b9ffe827fc50b41e9df4184c57842202a7a28f9254c20f45ac7d1fb25343841f8aaefca5b35f519cd62131af46ffa3578436ac21994e20fccaf3ecc78b3c1ec20f45b5904705dbfff515117e28620d4e4570fe8634a1b6f60a36fa9d98f3bfbc22c20f45ac2956a4f8574209c310e8c31ffcd3bfaf0756d45951edabb556915e1104ddfc53a0e26be2bf1ea209faf7dbcef5bd4a2134410f182b0a4fefe2462a4613e8046da360ad280b47bd86cc67e74b45b6e374de482b883f307346a9a851757973302bca7ded3dab2ed8a8de8ee7f6c1da9746c669c4482cff7e7ed178162bfa73dee90415f3a71575d0a9dff9a36771fc69eda1a9884ed0b3ef2e8aeac44791e51f8a8e54f4e9043d8be34f15dee9044df0a7152589519df6d67f8ed651f4692f46eb1fefe267e28ac47fad1856ecbdf7487be269d1fae91e724594155562305191d3702a12ac08cadcbe3c9262fca1280ff5fcde093f14a9ff3e8a088a8854f4dd4bf8a108190358d127456a92ba224adf304942ff27cda353ef33f69f634546065cd17a0fb1a2cd39)) else (if i < 29 then (if i < 28 then 0xfc50c45a1bfa8b510d6a5605e235c48a10ffc0236944116bfb7424c56b8a15d958317a2b7bf1e28ac47f36e23fbbd60a9b7f145291a9552c26ae283c8a153d5a0fbf0c2cfe5e31d73938a6b1a2578cf82f3bff2b0a1cc68af24214ebfce39cebc5971f8a5a12928ad2f3387ffbefc3afbe86e42f3d862866886b498afdb9460dfd6e19d46d49817f608aa5f05754e55ab95891f91d2a16135f0b8f6231c56be26be28ac47f3649ca11b8d8908aa6e08ab28792ea841f8af66b45ca178bdddf97c9c13139e7ac4f428d8c3e4d52fb4845837ffa777731abc8fef66b7a45d1482fbe26ae88b1d8938aa262aa7e47392bf2a35bff44713114b1b6175bcfedb7d11f0a077da6ef7401fc97203a905851e25f099791321a444583f8f3fc4bcf92b22267b59d35574eb3ada8be4818e90075c7fff11505a9b2055734e75ab922c2eb07a83bffcfaf280ac8960aaa03fe5f0ffe9f5f5193fcb69d7fb76dbdf0745d04ff9ff82f4989ed05200d0823167f45ba1dff65e857f18fbcf90357f4514450f4ff3ff2e6cff35abc1efdd3fe2f04ff2f4775dbb7902ee4ce928dffb2806cc7931ece8a7a486c5fc7922b22ff85c0363659aff32bf2afa1e8afc87d4d72d2232bc2f25351e5bfcd8a36ff8efe9f5fd1f8da916bce66ea88f8f7622aec84b512f8d92bea529a8abefc457fa447114151e7b53315d5b9561bfdfff42414b1f68344f8 else 0x873945629cf66c3ce36b090ad051349ecee923db11e3ac683c014a3f9e4abe569381d9d8bd3e6b8076408cf0430c8cbdd81e83b1589162692a4a9cdae8a147513846b822c22fb058600cf2a9c1c732e197ae5140dfc7e82ba21f04b1bdd81e43fd57a458f768628c8f48c1e08764faa04c0c02c65fec8ff171501b45e3593284dfd72201e32ff6c788067a44a8fdf4d7083f14b1460f5024e68f715ea5538c5d0c817e1fd67cf28af26b841f8a588b1135a00748c6cf9f9f8a369c5f1b7cc518e1518c81a8bb8b9d8be9151dd018fd7442df6d32e8a001c66289d7122b4afc0b4f91d4463a40cb683afe8faf88bfd662097263f3738fbe9d7fcdbf168b6b765d82b2a9fca1afa382d68ffca52976e4eff73e58d178c0152528bb2b14af11cbbf72451fb3a2be2077df5c0357b4586cb1a2f2dfef9daef3c7fff32bf2af2508c3b69b9615a1887ced972bc2c4b54f590c45fe1fb822ca62e08ac0d7e65c2b57f4a76ade6b3b7dbacafcf1fffc8afc6b2d96200b9bb5ce3ff01fb8a2164bd01d9bf6388b117e28f23341baceec12c57831db4b2ef665b0fa3733c3ff8ff5ff182b622c46f8a1a85e74f1093fc53fcf8ad253ddb2879c13a46bcf8ad47fb437f4ac48fd477b7e4577a17f8deed9dcf5a16348c6aeeb75e919cfb8a20465df4e656d3cb8a82841d9e9e1ac683c09ca3e9b4cbe46aea826416663afeb5e03ea822e23) else (if i < 30 then 0xd6ed9aa21b5aa023088a58430c8c1450c718be1febbbfed7b846d7675dd61cddd1619de3974ffe9757945feb223f903b8222c4a82306509723c6f48afe79d677bd22ca8effe32be2aff1c5f818cd569a599a8f7c801c837c8d5c11f9af26b3d8d8bd36e88a7ee8450dd18d1a8722021b678cbf67db63ecc5f68af63f14210606ea604b8c9178edeb7967ad9ffeafafa8bfd6c7e80f103018401d6ce118e162df77723ef95f5e517e2d2f96c7c80f10d610038301d4c1a6c7d08be9d7fe94aeeffa359ac6fff115f1c5a859ab0b80cd3d3772317245e4bf9ac6ccc6eef5ba6eebb7566b06d6086b603090585de281c0f7d3fff515f5c52a20fc18405db8baf081708c6f3a369ffc2faf282fd618e1070603a8d3abd30fe8317ef7bebe53743411f5a0041dd485fe1f63458c070803500e7c822206dc07dc31dcc5de3e6d764e6cd93e9e080530fc76011daa89cc6cec5ebbeb892ed4e8c2142344b13fe4008ae042b18f571431f0172344b1efe21e830e421103fbb5bd5862b18ff04efe039c07fabe3fd0574425088af6627b8cfd40e2817f2e19f2e4c0d733f98b5136ce0381c7ed7e421402e187a2fd0065e33cd079a0c8f47dc307beebc07ca2d44664841f8a106380b2359b3b461ae7a915ffd92c1e582c56be762ed697ea07f4627fb8d677bd1865d3ab0bc01fbf22ff5a6364088f5ed575e68f5f917fad313a38d05be0 else 0x8d6b5f8f355b0f74bab668b046eb40cd0357468f7a574291f462fa35bd22fd8fe6b8ef34ddeb754d)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d0804a5a44ba32aa2a15aa0569f1e50549e9d9c5b5c9b275321995128971c98962025945995939a924e29901b524f8e248f8d2226574d8b8a8c89581d4c1f552386858784888391828117, 0x30102858404830600058281, 0x30400058988090a088607850684028387828101, 0x102090b0887078606850584830403828881, 0x20103850484830682050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x24a774a9ed86955751f175206f4c49e5e1c3f2b083d475a774c9b594b8bce73d2baba0822e1bbe25bd7b1e5d570fab6a74f8409a2a6ba754f5e7eb6e59f15105d93def4e40f7e53b7b56fe7fbb572dcd9e5359ede7df90dacbdeb439495bd8ff31fd69567ef43fcdfaeec0b6d9c07449f86ccab487173db925e781e54e762b3cd2cc4e5b5538bdaaf351f1b5124f16967ff7afb583b7d7912e499b6e1ef63f8d42ff2e279d5226eac4da329727faefb2cb6ecb5dc7d56d121ce58da59bdb6e78296f839f8d9535b99afd9525cdf67a1deefff0ffc7c787a3f16c0b68cb3d7e9a5db5f3e3fd076bec3fb86d8384359313cafab09caa6acbaaac4eeba9acb662aa71d574a661a59569484da59552506fc5ea968a4abb2585f47693eaaaae777fca894ea913dced2bafa6e2ebb4de9ea202c2532d07992375722c852def79cf6a29a9bdfb86cf49ef9e56ab9755921dbeafaadaa95690fefcde4d2b3e0cc8ee7957c2bb2fb3d9bbf2ffda3d25347b5bede7df96dad1b46d0217f67f4f7fda55fadfef0e6cfb0d4c9da4cfa64f7c78d99373b21e58f064bfcae39d36ab708a55e7a7e26b659e2c2c1fef5f7b07a74c148a4ee9a7d0bfcbf12fb7db913ed18db5a52e4ff4df6597dda6bbc0b6e7ea96498e82c6b6b9ed4c7178298783ff8d1537799bfd9585cdfe7ffc1ae53fad56f77f1a591b8d3e93cde065db243b8fedc3a45ffa else 0x5bed6edd0daaa9a4de9d2a8d85ebf5adeb254e4e540e2adeb9bfa5c30fbaeeb93e9d2677a4d54e6338a7319cd3d8180c6790ebbd5bce9c624aef13e8589dd559ed81dbf6ee38818edb513b51705d13f689febda9288fcaba46f79ce462d47eb67bc7cd70647b28fb9f380eaaa75ab8eeb262f7cb729c6e4f38035c9fcea89df096cf29a89e8a72287fca3a299fca4aa7e7d4a1e4f8a641e5f4aab38aebe10c707dfaad7763d654e754dfd44ddf04b673aaa9eea9c2e99be6f4d6b7eb76df13b8cfa9eea9a60aa76f5ad31b5db738a14d4e67b6076b2c5b1800ecb0d07d5dd59eedbd4fe07f4e2dc554f7545385d337ed29a798de0a77d96e4c2dbdbfa9db8d576d7356b670a2714e3db5540755534c354edf34a89c5a7a6bdc85bb31b5f4ee4d6fea766b8a770ce836a7705eda6c34365b9f3e63bf91ea6a75fd8ff4d7d0188decbfae09ff8ed4521ea9ad0eb7e3af6c6c45aa1ad02c428b13cdb7d5150dfedfd6c8b59d525d6bd7e0755b0627b39c524d2dd531d5365dd3945e67faea16b769d9e07f6db90656232bbb96524975f5a4af6bb17fd7f39a55b570d5c06d5b255b4e94f62f29a43aa5baa66afaa66d8166d1389968764a2585d456b754d9744d5f357878da76590e148d85f94467724d2d351552556d65755a4c65a555526d2ba533edaa6a6e9a545181e45453d95bb53aa89ee66e545563bb59f51557d9bb33b5) else (if i < 3 then 0xb8eb13998d2babbaaabe1eeefa048eeb8aabceaaaab3f2ebd3b90f4eb112f1c97bf067bb4fab6eabf2e99ebe89c671b595565d57b5aa7edaa76dbdae95f8e2e8aab437e7abbc6f23949da9ad3aaeb4a855ed533e7df7f0b62aa1fc6b7041765fd770bb2fc8eef1c8b45dd770bbf73e99e5a8dc559d56b455dd533c7de9557495f1fa44e569f955d66df9ad9ccb6f95b54ff3e91ef1aebf2abbaad3b256754ff1f4b555c9cadb4aabab3a2e6b55fb944f5fd8eb6d95f1fa84ac5775d5565a755b59553ced57e918106f4e67b6d757a573577c705ae5b3f7fab4de3fb3ac3aadbaa77afa267ab365d569d53dd5d3b73681e3b6d2aae32aabf6299fbe7bdb5b3dfc44797686559755f5344fdf6496a7555658755b61553eddd3b4c27a6b587b9762e9ddf7655e1f5fe613eed8b4c2eaaa6eabacaeb2aa7cbaa76575f5cafcf2ec5ad293e7c19778bd3038bedce5d3767251e07618f6b08f6e5ddd3886bd63704e74acb19c51a56cc6cfaa9af22a9fcaba022d7fd72e5667b5cff81e8edd0bd7ebee99e8d89c23d0ac3a03da7575567be699b94fb5877da2e0ba0addab7d023d3795545d859e85d2f5b773f8092c27553755e9744edfe88e13b86f2aa9bac219e87a999313fe8b2aaaae4525fa4f2aaba6eaaaa2aa763aa75d55d554526fc5bb7737a9773badbbf189ca74f89eebe30859d7828aaaa9a4eaaaaa9dc66955413595d4 else (if i < 4 then 0x6b88db4978294782ff8815237991fd9585c8f67a1deefff0ffc7c7870b31689bfea317124829bd545247925732a934525b29d24c84349448a209a690b7ee24e9861274ab29a69640dedd2b96428a94b234f277f3ca25beae23f9c3531a9f712f2b5216247ade653a29a4ea36e1636964ea9ec45094f0c9e4d54e53a8f4e7956e29f15376cf3b8cd47d19c9de89ffa3ee50f65e6a3fffb64369a5281c89ff9fb493f47f204e7760db4d6061b297f0a2243b092c48f2118db4e1e81fb5a1a83751ac2c873dec5159bc43b685626530b0adcc42500ffb76d8a3b21288f55fecc7eceb4fc3e93f1382bf678eb51ce9c5683cf53fe5e5533073e9c253dbcc1d06b97c6afb9cdaa8ed3350361695997b265ffed7f73f99817d0eab2cd3320503cd622d4f0b68168dd118e830d072d48ecbfea3b1cf4eeb5b328e8d63d89fb1a9aa424a2b2ad3d4967b370b3418ad9705ccca39618f91cd0277accee056cf567b8b9499ed162921383a2b1aa9ae99cfca57e591bc7f23fca7ff8cce0a895457ea94cf8a46f25b9fa8ed4d71e99172aa2b9ca1afb7483efbad4f28cf2981652847ff75857dbe2a1ac97b3ea2f2b8daaa2bf4f539b17dbb45325f9f90f5acb86c96456aabaeef3e1db37a96f5e538f5b1348b565124a059c89aaf4fd3e55516ce4d352df72d340c797daa7dca70da2aef33acbaaa3dec53de9cc7ba23b01dee99ddd7352b else 0x8fda09527963ba1a03379d395e96619cc5d455a8549fc072321e9375334e93b54a53e914a56e148b7198ac93f199ac547a4aa51875a1d84b5d01aaf73ee1e9df6b8301ed7f30c5e45227d34b9dd2284d26985cde3a75a56e2eef510a75e3d59ef9445f96138d8b492697ba99607aa9542aa5cd1493cb5ba9eed4cde5dd61a434eaf6122fede57e09457fba9ffab4139b75cd8334f1bba4aeedff923f0813e5df4b5ac997d4f14cf65a52419608f3a9d47509fe1f51a2b3edb64c360be56ecb37290ea5aeb549f03a92ae9c4a29a1d4ad54265dd257495b9b04ff832051ca0e124a2775f5936252ac743d0f22440a57902382d1dfe5f21d675249dd4945d2237d8db6457444762395445267528f94481b798de0e1455b13c542842039944c7269249842ea403a69a69a486a36950469321724496b89259d5242792f48dd4a2a4e97be5c90a35b4c39ddbcfb49264d7a4d906e34e1c4125fa7f376524b15feea388d14af8983a430e53def33c5b4b2758ff09950ddd350f5662ec8133e9d5cdaef4b95fe3cd48d26be972dbbe73d45ebbe2c652fc6ff4af70b42642fa5f6f36f23ed4ada520429ecff4eb2b498f43fd61dd8f611b89ac8955d4facf0522567622ab048c91e33c5286d30e155a6feb3c4d7ca295958bed4bf360ade0ec56a22ed1ae261ff5716f4ef723e693da929ac2d4e79a2ff2ebbec76d335533d4fb2445162))) else (if i < 8 then (if i < 6 then 0xbab17be0b8007505b40276262ad73599ed04d40d284025d0017d05f009e5b54df74ddb4dd3eb9aec6dd77530bbf73e99e5a89c000f9075039c40d6024da00314b8b5554c4001a2a91b500974405f10e85dd527641b50803a011599ee3404dae57e39405f0ac8e9af3fec517a74d797cd016d705d13989e75bdfdde8b354a977f8f13e6db69a76e27d17c3d05c8a74e403e7540bd3401f5bc75e00adc77a000e66cffb5b5578f4528779b7a0a904f9d807ef2e9a60ea89726a09f7ceae9e6adf90c5cea2370bb795f06d4ad8e13005bd95eb8e9e15fdb7bd1bb08b4dce363f569203b6561bf0cf61b18c33e24403baffefb823de2a2a71ac793b24fcf7adaf11edfc9ba86e4c669f4a2fb4e76dd438af1321871d1b7584f3be9388fefb84ed6f9f84f5600fda522232f6da7eb860434abc6462e7ada62b5580ea09d47a60380d5aa1b37bd667bef13380f1c97d34e9d4edd522d8d279d72deda75b9ee3b738b7e2d7aa26c34e5c453b7934ee5522dada79d72deea75bbee3b976eddf86bd1b30858acb784534e37753a754bb3349d70ba79ebd6d5baddbc5b0dc4ee85ebc67658b2648f8f454f5fc9610cfb9060bc0c865a86b12ac318ac7a5445577b63ba1a1703e3a727d07535567be698b94fb56f47ed44c1756d873d15d1bfbb20d355d9ffc47134cd388dcf645dd55855f5ed40154fb199646a5f1cb17be17a8da7b2c354 else (if i < 7 then 0x90831254064dd010f4a00519786b0c126e08166e0d32f0ee0e5200a154c1c3cd417c5d3fe043e06107a50a1ae87986bb8057b8271001df6e1c4f0773ba801e821244a04e41073210811a8105a5041234052188c05b09d4082c5c4a40e1662002ef7e801248504a00e176201e10e694791fd869deed1bf4e9fcfdf7ef68bda03f01e06f0e5f61a06d94055a8eb21e1bdb28ebb1b5e234ecab3e05636da3acc76f9edaeef5e6c6a0ba83002df7d8667d4828ebb1c710ec310c1b87993b0cf31e1bdb1e032d2ff3fe4e7494eedd72350f63ef9603b7bd2cbb8da96dc39e7ed19684f902a0f502549b1c22ece917b5f13ee1bf2f1741e97d3d3dd1bc6d19224aa72d4f4f28cf2681652847eb2e02fb6cbc4ff49f6848ce02f4f5f4846c01facaa6169445b6e5f41f38fd03b79d084a772ff8b6611c124a87bd315ded8deb29dcecf79989d6dbed175a4f08cefb24a0aefa2f22a2ac8f447fd515c6f92f8f13eda3bfea726a3f5af6bc4ffecbfb27c2bfe7447fd535ff9568afffaaabfd42eb097c36ec1305a37fba85da5957e9afac6bf5d17f256bbb4b05225057d83735b0ed97f72fa0a3f5040239b00ce5e83feb3ac0ba26c0037da2f2ac1350db9b0ed0a55827a0c2be9801bbf7df2704b0eed300fb95803a37bb176665bd3d00edf1306e4f042cf5a15f1e7f809e683d2d900f69d946e9cb75b5cfa7675d13bde5754d6036dc else 0x3f76fb63ef21dd6da8ff40ff3f367ec55300f51fe87f0a76fbe3d4357bd7e89f1da82413ada331d0b371ecdd73b627d0f3fef69fdd4e08ae6ba2733c75759e84f477f57f847f3790feb3aef92425d87fe3beaed9241b27158278f2aa2bd084b97dd935ff2f763b21bd04f184a096f5dcecd97aa5b28206961d4142171dadbb2dfc773b9e27f469847c0c4a10820ef8024fe008fc40d6357007591fb4834a470d5a02868bc62a1d166ce08ea3315085399d2181ee041eed797f1ea13fe0feefb30319a84390819a810445e0fb833e51bb4e34df810cd421a8098aa01d782bc23db8ef09e321c8405d820e64a066404113d881b769fa1221fe419f36922b8173d0f104eaf507b4c3c4d6285e495d4ff552237d9339ceca5e5257a067d927faafa7ce403d502f7d93bbe77aea0cd403f5d23791919c810e545287a09e9aa0071a820c54f2d6848b702b793f50af1bef3250a339615c497e9fce1dc3d8ffc2733d19a885ebed3eb0138cf219084125750962d081aaa0079a811a94e0ad2938b81948b82d7877062170508aa0e1c620beae1bf019f0308352040bf4bcc24dc023dc0f68846f4f8fa785dd32d673259958cffb4dedd9e3994965a016aeb71ff42718e5b3ae99754dfb962ba92b56a3398dff1d084125750932501514414bd0814adeaa7013ee3b821edc78ac4673baf14a60eccae8df681b9561ecf110a4a00319a85b)) else (if i < 9 then 0xe9785d937966ff2e210a3574cfa9e29f68dedd9e89ed785d29c869cf7555083b4e6cc793bbe326d451a8154aa16fb2f126d415ba675f708a3ed1c4bf0949a8a3502b94429bf0568a3b71df25486d23e245484210ea2604a10681422b04096d02fc172108ef85508340712b8489fb5e842401deef0b1ed1271a17210941a89b10841a040aa51024b4094508c25b21d420505c0a61e2befb1ff64b09b0b0f923fa8407369e78a4ec34754dabe939a8835023f441df94f11cd4359e87fe04ad7f39750eea836ae99bcecd9ac3a9cba95a9aa5e1bcc6ac7842951c4e39f4a5973a07d1d0975e6afc5e1ed4e7fa92a5390887bef4f2fe7c5f6afc5e1eaecff545ebbe6769d58da72ffb85cde5df651976f9507d5a8fcd06ca58c799590ed0bdcfdedd27d0bdf729c1bd509ab2eaface4f2f4e88fb73da6cfd6cca3c8582730e8250565d8470aa843e68117250d65b256ec42debfd41b36e7c1aa7f1d39bd379f1b0caca842cc5e0ecfed1bcd132fa4763c87abc4ee394798a03e349684210ea28142107b54227340a4908420ede5a7129eefb844adcf8347e046b08d9e507fc3403bd0739a8410bea20d4a005b5062d8850da802e80d020f4a0062d786b83baa0d6a005119736a00b1e6e0e6af05e0388cb741c1e626f90cee0363e721f8ffcbf8d7f077a0d1cdeb46368e8f37bf48ed1fff72e239b7f1f9fa13f17b4355485ff13cc else (if i < 10 then 0x2d250f04feb166db2a40fcc49a8def717ca07b9fbdbb87ff4ca6ae29e534a69b3ad09e69805b2cfc04be3cbd817303025087a1ad18d40c25d03a84a1016ff5b8013700ef4133ea05b8f5ff6d6ae8d3e379a8430cea8a42dd8730c4a0ae28d418d4150510a50c6817a5f0a17908430cea7a2903da55c7a0ae8f4b19d02e8f1b8677457b166a983bcfcf60bd2b53e6fd9fd2df10770a54417ce13e06f7a3d71fe17c5dafe833cb6e7968cbb3699cc6698cfeadd73bce9b7b96e3bcce3c8d3305a7b1cbcfa660acc365700a40e7d3d86518532ae3b89ec7b678ff2cd4f9efa1cecb05ddf2781f4f5a90feec339a29c92c64310c5ff74f8f9f190ed43174f4de3d7b16d633d0b106d5ded49ebd9b15a7fff84fdfff7d7a06c7a96bb2735d61ef7d228eb8ae1b64e3754da431a7a10c751aea3ba7f56fd0afd1c711fe9d425de188c6eb9a70eec9a1d25086bac2461fdf1a7d4206bd0c61e842dd0ff62c4c9775e3b871fc69ccf1f319f4fdc7e8d31779a063ac67a0ebc01df72cac67a06328abb277c72ea777c740c789cec075b587bdf789c6818e8de32e7f9f105c577d3b0edcf1049ec3d0852cd459a80cd933a5cd889f8e81ff8b3e51b90b6e21eb307886ac1a3a43317871a3b81c7fdd079385ba0b15432ff44d18ef4216aa5057a17a6f0cf9e9be906fd1a72bfec25d67e9d03db374e10ea37fe18e43f72c137dbadb735d93 else 0x3a3f795d7505aa81fae96b47ebb6f35081baaa92c6a9fb5041f443f3f0d68f6b70dfbdea7e71699cdbd1f53829e579a8405575e971ea3e545541f443f350d55babfab8b4cae05a9c77efba5d5c8f43abee47b7386939b6a83fcec5c9baea0a5403f5d3378dd9ba6e4c5d816aa07efa5e9c74e35981baea3cd40f35d00abcd5e0faddf7847105eaaaf3503fd4402bf05683eb77df2b904eef435d79a883c5a9035181baf250875a571eea10a2ee018415c8c3ebf974be81fce79f6b2be007f70e75654aff47dce244e11e748a9370f89e68cb4afffefb441479a0c1f02ffb4470f5ac6bd227345ed784731eead0843aadb374e1de1f7fe1de1eff53f4e9798f6902dac83f83f5eeba599662ae6b32c7eb9aec1c8626d4f83d3f837e8a3ed17c13ea30d40ca5d037a9b3e34da8c350339442df06525b8239060d885f80ba09f10b50e31780427d420363f052e8864b70df69800bf489b24d8841030a5087a10105a80d284086d20134008536a1012f1d503780e2d2010df7dd039c809ee62fd02704c82ba92416f9f717aac18dd735e55c8000d49558e0bfff017d0256be12bfa1139cedb9ae955492ce1d07a02e4015d0007dd3381e80ba00554003f4cd421652b0e66eea6e6a25c7ea13a0fe01e885ca74934c5d002ad34d32f5b69b6404d403f84d0003d0cd5b6f04743701b7de40dd772ae33232efff5e8e45afd339fca93e)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x385e095c0529c14d7953d62df00759213483d2d1ed664d7553954eddf44d35a64d32f6a9160077bcee41855006dd2b78e982ab20219b3da8f3503f1442df04bab8a91ed479a81f0aa10737a59c1a80f11e6080cde6a1ee43055108cdc34b17f4a0b6189cceff88f73869077a20f2609f2c8e5550f7a1a8ea3ccbbaec51bbbd06b5b56964be48ec903088c2b9026969dbb22e7ba06d7f84e913c5a10ad2a3bee7d3f34fcfccba72b00d2101d475a81ecaa16f34800a521d47411a40dd86caa115faea0108909ddb5080284403a8eb10851a050fe5e02bb0cd0328c02be8790089caa350b7a1726885be496dcba350b7a1726885be4935db86284803a8eb503d94435f3d8057d0f50092986d4314f400ea3a540fe5d0d73d54682d8044e33ed4210a14401d883ab4a1d6a10d210ac2373c0d7b6c93e1d07ceba9224c012448d94d68421b3ca6ae29e7ba36a10929fbdaa152a89b503b540a090af912f4a10e440d51107db1b2e9e95e293610c5f421409cba1055444334106f0db952f7bd9800710e420f89932e1b883ee4411aa72e4415d1100d4413de1a7241ee7b13e483d5e3244cc57d48468f433de4211aa70e04f590875ae721441d0408fbf08668903b752d4e1ee7dde2500fd138c9fc839ec7491bd815f0fcd3f53899d0f6ae6f9c74c175d5e3a4ec2b85fae74a21c1205f813a0ff5430df44dabed0ad479a81f6aa06f else 0xa477505730e8a18d6e01580789c6158889c65000d4415d5405da56e960d09765f769fc6d338da100a88384f23bd7d6355d6d7a5d1fb37bd9a77bcb63aa40c8a70071025450f7a042a881be15887e0a89135241baf21e483f49e3482ba8ab502d14425ffd931e47af2001895d6ef06393b7444f24db03691c69057515aa8542e8abc7d12b4860885ba057a0c7897e8ac6895650f7a046d51a05a1fd2706b50af20a5eabc0e2e49ff2387905e933b90a75ad425a2dc7c1b5baa631bd0b75ed42ba765dd3ba7c725bd24fd238d20aea165406e5d3d7c3fa273d8e5e410a9edd96fe498fa35750b7a02b1a5519944f5f69e3e1ed93c5b10ad274725f4ae762b0cb754dabedbabad16a3a6d32b6eb1a68f7e9caa15cd7546fb92b91382215f8548038012ac8ba2d5f909541f3291ee9aef493348eb4823652262877b9ae2c3dadab6637251247a4024f0a102740055977e58ff22d7f54563e8da77454bbfe27691c690549935cbb29691c6905755736aae2299dbef6498fa35790c2266faa253d8e5e41dd958daa784aa756c1ebbd912d6e9f2c8e55903663cb5eceaceb19eb9a4ab3ae35d552dd55c5533a7d1fdb5c7112cab3a5baa94aa76cfaa672dc52dd54a553367d13ced896d2eaa66854a553367ddf7bc6d6a7f4784b54a35756b375fd2b68eb62a5b1bcaedb0af6586e349eeb7a15a41b47598f6fe3781c8da11c814a20d3) else (if i < 14 then 0xfe49bab9f2ed50d7db21dd78ed20ada0aeb5831e47af40ff937267e771b2ae7a05d23f7174e3ba462b08f993f25fd7bf82e89f74e3baea7f12ce41e915d435958de32fceb6385681fd499747ffa4fc7740af40ff93108cca2e87ffacabb402e91f33d635659cba4079507599fda9c6b87807843b1e94cdea5681fd4967e9575a3da77d7adfd7b309c14dd1192977abaeeaea99f17afa95f6f627a1dd15c5f2abb0b2ae80f74ffa1596fdb963a2ffbad22ffb9390bd385957fd0f1debaaff99a3b4a9179c9b4aaa4eaa522dcf4cd7f7f5acf0ecf567bd9e69aeaf38e9b878d666cc085402c6f14a202598ea48d6a1ea4a09942594ef3b6c77d877482a25e3ba52020971ec5e018582f14c449d9512a00d0ab157904e6fca76b04f16c72aa87dca76b04f5641529c32c4b7a7f1d1731a4fe3f1ed6f3ca59f8ea51de813c5a10ae84f9edd5dab248d5f7ee52f17778c355bdc2ca51dbf33a47b8fc62b12a4d3166fe03d9df07292b375b363ace74ab201ee38d672a0ed1433ba87d33e599cf42c2480001dd4351a40480749352b0d40da415df500f40e92b5c531d114e258da415df50e92adcd2945c74403887650d7a2408e9ec6bf36e763f200f20e12b5eb9ad4b65dd7a45a5e973400690775b5317a007a07492cd703d03ba86d54b5311680759028ab68cb95c1ee59dbafa815cbfa1455a25a2eeda0ae1680de4112dbd80ac4 else (if i < 15 then 0xf6d4f27c9a60ddb675b352cb2da5f562bb0968dcdcb6ad9b8daa586e8275db2ed972a963da92d6d1f81bae59e6b6dcba59372fb54db1d27a48facda675a7bfe110bc9dda2f4fe565bd61eb965b372b754c4bd0f81bdeef7f5a7fc347cb8ba225d7fd1f025b46e30fbec8965d796aa77feb965722f5ffd396a58e9b70dd7f6a9b75638714db6e821b775b822d2b64b369dd21c5b6895b969aed7ec36e9cda6ff8d396d1f8ffb3f0caa5665d796aa371349efedfb075b3693d09dd957cfd6f825db6ed5dd6cdd6d24ddcf1f30bbb76133e6d9eecf0e63024a11e3ae137db9ecab629edf88d693d8593827ee242631bd231d733e50196816377fa1e5886aced60715070135e1b658b9b7d635be27d2adf1168d9be67fb9e610fb48c758cf50cb48c15cdb60a1268399513ceb09ea9c7c9b44f16c72a4807bf717b5b8038012aa843fed4e8a79038211584fc49d78e5650d7749eebbadc7dcab8348eb4825aff53f54f7a1cbd02fd4f82993cdfa12c2bba22e5d10aea9ace735dff1d52c6a515d4558fa357a0ff498863a33b443f45e3442ba8ed4ffea7da9f7c87fc531e27af20ff937efb4be3482ba8f53f55ffa4c7d12bd0ffa4949342d555ff936e5cd7fc93fe27e1acc7d12ba8ed93fda9f6c9e25805f627ddd62b80f494712a621cd7e3e8152404c3bf4805012ac8ba4ae3482b90fe41237582b64805012ac8ba4ae3482b90 else 0x73acfb3bfceeacea7ab765c356b329fbb0b2aacbaa7a9aa76ff8ddd6e3fc3eabb0eab2aa9ede6956ef72f3fa3b773e97b62043754db5af6b72da6c9d32ff7d5d93d366eb94f9baf364dcf648592e871fdff3dd3e7b9fb3ee7d77773e1bdedd9dd18f9feb0d2eaa8eaad6a99cbef17369b6a83aaa5aa7725ad4eb6139fc5ceec3ca2aaaa2eab2b2aa59e9691edfda3b786d7878dd760d5b2e9fdf17955554755859d5acf2548e45bdb577f0ac75bd9c3b9fbfe10584ea9a32fe3e2701a1ba2ef7ad67e3f3ef9faf0fddf29c5a1209d5b7cb7debd9f0d3f36d9dcd77d7e9e6736aa92eaacae99be6f4d6b7cb76df53cabfafbbd3cd63dde7d4525d5495d337cde9ad6f97edb6f4cee64e297f3effbe54c7cfcf0b3254d7cca9ae6ff879b67f4e2dd54555397dd39cdefa76d9ee7b864755544e2dd559d53badd3a8de5a77e5eefb1b3e1b7ed62ad3fa98f77f77fc7bdfadca33a790eaa25aaa72faa639bdf5eda6dd90ded9b69e4fc3cfe5bea89c5a0aa98eaaa5da529dd225392deaade5eedb7d5fcdd9b62e8dcdef8bcaa9a590eaa85aaa2dd5295d92d3a2427a6bb9fb76437acfcad6a7b9f33999bda86c3fa4a228562754abee7cc32eebca52b3814c9d47e369ec69cb288bb2683caba2aa49a7b743976a79702ddd0660cba7963bdde9ddf545964dce696af9d7ff2618806d37e1225b46e34de8b66e7956d6cd1a806d77a7))) else (if i < 19 then (if i < 17 then 0xc393ca6c773b25b829f9af4b2654d3b7392ba3f54c3fbbdbe9b97c8a08d5355d592654674dff87f7559771cbdd99ed6ea7042725ffee15488dd659b9c607d9d7badbdd69a07c5f22a1ba2fffca9a01563ed01fd2ff9879d57d55201512c6fe6ebab6f7edd01df7550792570d528118cb0be80a37fde85f9cf6933b09a4eeabaebc2a908ac412e90be9c6880ddda09bd7bb7701a9dfad2b1eada379ffd97eee0cefeb8fcb6cbfaef9dafaddd77546a7798e52d92e93f2efeb6ad2a9c3c88cca765dbf9dbea394f2e7b2377a7e6e68c7cf8deea15de6ffba5ee8b433caefebfaed841de57355f6aeba6e3b5547f97d5df34ef9289fbb9d754dadd9f5454275cd47a9f4eb1d2b7e777fffeb1209d5ceef5fb19eff59571e4b2454b3bd1fbc6255a7eeacab1a6bdba966e3fbb179acbd533ecaefebca63e59deae29e8dd9fe7e6cc5aa4e35cae76df7985cbbae693c3f77fbf8dd75d5b5e1f79bf74e29fbbae68ceb9ae1758574aa6bad1f7cefb48ff2fbbaf84e75ad0d1feffe7eb375cae752967d272ed755e755ffd44fdfbc538d520fafdcbb53fceefe96e3b3e5e87bb82c0f776730eb2daf6bfc5c9aad6b48b9dcbb72d5f294bdefce07bb725d73c675d535fddca907afabac6da7ba7ad6fd62b4beed64bd70de291fe5f775959577aa6bbb9f76e81eade79dac17ae4ef93caf7e5dd3343ba6145cf9f7754dd3ecb800aefcf9 else (if i < 18 then 0x58217dd581d42095110b44e806c558d0158833a0bbf7dddde9f142facaab0ea406a9482c90bc846e20634157c42c2fa07b77f79f3bdbfbe094ab1fbffd94928a2b8e75793d63792efba0fcefacf7cf1320e532a1bac6e575afa7b3b5b5cee6e5ea4e096e44ca655fd7b810b27bffa7b3fb7dead6fbe7def7f73f2f91505dfbb2d79d2e7bf7f7af53cfffac53f9a9f97fb94e799f0f0e29557b9f331610aad93e6bafe7a5bccff0549e3b96577eaa1eda7cb9fb97593adbff8fad53556a656fd3af7fed9e0ff670a6e4da14e539d671fb7eacfbba444275fdc6a97dbedcbd1fdc4add7a9f526e81cb20b1e7de572d7f9e75c984eabcfc2b2b90fe53d918f3bb599780509d977f6505d27f2a248cf9ddacabceabfea9408cf95d9773bfb32ea56c7bffdcfbfe963d8e7decbdcf97a787b3eebdcfe8bb72d572ecbdcf07d7d5fb9c715d75cdbab75f9fe1993c77acafbaeaea5eedb52cfd40717b2d319dd2fef5b57ef0ccfd74f5213df73fc7baafc53a76d6fb489e3b5657dd54a55371c69af2bb74eedc2fed74b63b2538afa6eabaaa9f8ac4585d7f3728c6fc2edd7d773b9dddefca9bc3ca768298d3631f9e75ff3c0b79ee585f75d54de555e954442cafa680aee79deb7f723fb8e7e9dcb97f0e9f544bcfbacff776e88eb3ce7797454275cdf79c8367be715d73ca490908d54d7957563f4da702c2d8dccd3aa99a75aecff5 else 0xe3dc5da9d4ad542615676ce9561dbf75e3e97447692595ba7a18f64ce74e5fc2e7fa76daaa968e53a95ba94c2a10634b1764572eb34a780a416b3a8d30e3564aa953a94b2a1263a9c462dd263ad30d8ab1a52b10674af7629b3e60573eabdc4713ee5d0076e9ec4a4ff177a552b752995420c6ac9bbe74b3bbd2e83e9654ea562a930a0a63ad34dd60618ce90a09674bf754e3b1a452b752995424c65a69ba4131c67405e26ce9ae60d7805d69257a29752a754945c47476295d7d57bf2be393b42940da0f4f3aeeceee3c563f7895c39dde4d499cdead3caff273e5393ce951dc1d1eae3c272d8af3583ecbe2b0f2fcbc38dc5e1c0e5fe5a4e36e27174f97253d0de97666e572ff20b3743990cc7e56547796e181c4d50e679aadb21b67eb49847e66667b77463ffe1a8ba46ea412a9408c355274bb89dc39845f0ac5199f9948dd4821954805626ce87abe5dc89df1fb337e773ab8903a913aa442c298d04de5782489d48d1452895420c61a29ba21314674c5391bba0bd9d3e9ce15495d482389542115112ba4e80edd7b3e3e91ddf343762177c607c13def7d2281d48554211589b142866e508c095d81380bba7767fb12282e2490baaf0aa4828cf52574c3620ce88ac45944d8f4be82ee81f4e520ba10889e1f2bf7c5712181d47d55201589b1be846e508c015d8138eb2be8ee7421103d8deefbcaac81edb93b0528ef)) else (if i < 20 then 0xeff27f56d7eaaeeaae74562454d7ea2e9730d55d19f3e47f32f2a4ae3d61528dd715bb0bbb2b0d47efc9c2d42261e0e07a187e57bebfe1290a05a152d4a927a87dba02dd957bccdfd50bcc93dcef27faaeb668c63f49277b2d754d677f7eefa636b9b39c27828cc9d9924f609f0ef677d559f7b0877992ef50fdff1399988c188b2729671931164f52c64d9e84efb779920e1611d3eeaaabf489f4493acb7d52d7ea93f0ea9374ba47bdd8137d57fdde6cd63da1dd03daf1f5211daa5f7fc23fc9773e7b5b4bb322a1bae6b24f1edd4507684da70c26cbef8aabeea542a9408cf55dec13ec937cb9724fbb7aa9f59362746671e9bba4a13a99b87cc6b9b2c655b9a8f4944a8881a5d4ad3ef16b904e31b40fbfedebe79f24999d72d1289ca87dedac8f753bdde9dd0e66eba93c3b7de8fc8dfefcae4afcf407893db8380cffcab37278e8bcf2ecc69deea45dff2bab3c6b7739dd8d87d76637ca2a1d77d396da382eddb1d2b371dcc95ddb0d748cb2b5d3aba2ce8a63e5d98d0f9dafedf6aedaa45937eee6f15d8976ec749a54bb56d39f099f840c05c673f61ec673163a1eee7dd2253acdc2bb9d9e6a5c3ffe7996b4747c8dd5353ed75fbab1c11df73ed23d2c60e6e15cbf9cf0f29ef77f63fb5df65e90b3f29ed3c1fb6b1209d55995e7fd6ef85c3f239d2c3d2c339331dbce52c66c3b4b49df67b7cfd3c135293dd73595 else (if i < 21 then 0x31c7f776ed0329000e2f2030be5b3e22785ea0adb65ca6340e7419938fb3a3b0ec3f5555e5f6457c6e63f2b9dc691a2e45c089934da11c4cb44c7f6aa9c56d06baedf2aabb2b88c66910e8607ae00a482fd4113c17a080ffe9a7e9efe967faaf7cbf7c924dd8a2f2bd0804965ba06e69b305f841ccfe93fed8201fe1b182b0231fb740f0bd29047204cf7b06ec0ee5e61630976cc0369e2f8e0e465937a75014ea3d1aa7016084275fac9756faa289660b3fa5745497adc61e565c767ccfab6c9efe9dbed6a7afb26aec7fcf51c30bd92db0d2caabacd8edf88ea3e655d6dfe558dab1e27deacabed66d2557e53b18cd3bd8c14e83da688caae47e9be3fdeff27ca792b6dbf3a5ed4e522ee592751953e565dd8d95d833b1b99413cb522e594ffda5f47ca293b98f48525888f23ee53cdbf370762c341ca4f9f28d060f3d3b95f28cf2f268de673cedd6edf2a15bec58799e2f757f67329ddcfdcb7aad3cafb97c5c3e9c9567a3eb0bee8ffe7d7ecb771bbbd6af4634f799f469145d69a5a8ae62fb54a32d34898e50a8b6fb14260fe55fce489de81655a24c6964fb34a255748a62d521b64fa3a24f7a7a7b458c6ed09a5e12a31ba65c40a8ae70e49fd415bb0bbb2bdf56ee2b153d2941fbdbd430354d987c8ff2b7d3b1ba72324c7a5c1aa6460993efe10e53dda5da754de5b8ae29677e575dabbb0084a9ee4a97a73f2977 else 0x72bda938a6c3e7762668d5e1f2370844e54b976bce015d1e8c8f33a0b07c73d26d4fe1737b303e9767dd0a800b2789966b0b5ab6ec7601dd76b9d6dd07d41c003ab8fedc9b34411d956f009fe9d7e9fff43be37b8d4f04d8806d657c2f00fd55b7b459d4fc5cf17b3b5ee4d2017c2f2a3fe6eb222a1f96dd6fdcdccd25bbb545586c151d8cb26ece74fc1e8f138ff9848fb5d3d2bc6ed6f0534ac7bdb9a0a2692b093da827a5946a1a82904f9c4a5f50fdb4a096282420a594de9e974e151a1077a5afaa0204558294527a779a1454802a512500ad0afaa14a54a9ea06a003598826a594e2eb10d469c840001ec1f305570355a24a765a1504a0aa8c806ce5113cdf4aa70854892a31dc162ce0af06aa4495f8eed2978226c420a594daeb56fdcbc7777b5e17da5ab02378de9202aa449504ee2b5f0db6ec085e01a8125572ba4b5f2d39a8fde57b7b5e3a4eda8ac1ffb5c47b0604721d4829a57754be3a8e756fc12a59a5f8a032f08e6182d297840df887a7a1ff16e23374cf9b80b7bb040c227854892af9dfff987c2e2180c27faa44955c760b01a0503a014f8125d8729027fa4f95a892cb2e67802a5125b7437071df68a81255b2441dffc0235810c1f3071441055eca29e0115e0e24424e0140d8a5af0729a574fbe15108131a9ccf6d9747dc9a4248ed78090dccf7671061af7b1ec496f6500194819f415c7c6ec3f2))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xaea3b47d8a3be54bce9e8b593a459da852941f6e4e68cb3f785c1d22f8c28be7fa5499d2957f9e3b713596af56c5d33b0987a913554aa0fb3f785c53954e41e37b3bbce95b6efe7470f6cf73252eaaa67aaa4dd5a92cdf1bcb47071f79fe94cbcd7f7bb839e14de66aba31d7e1c5ff39659e8b9fce792ea7faa6cef1e5f42e107c6f1734bef7f8e9dae45c4eb731558ec6e67f5359be9c627a9be37bbbb27cef23cf99e22f37bfff6fdf3627acd95c4a818452809caa8aa93621056dada9cf4ba9a770faa941374dbdb17c5de5209eb5ebf352ca279a0484f5ee20cdd413159cd6995a7a0aba8114d383729289af035037a19d203c309fe3dc098dac699d49a7027995042f0fcce72881c4a0abac1b012afc9d9054d2dde785d282709a69af03eaeff8086e2c5f103a906407e6f39f0684f27597e3cb40901d982f9f4000ee3eaf9f10d47ec7f7c6f29500405b23f83fa578972045ae9f1af30e1b5f5dc5ba7f50e3a391c07b0401fabc0250c0dff926f4ff41bc848ee51380b77b800802f3f93c76defffe778dcf036c51f89f2efb837418b42ec8376001b670e589fefb3cf6df6597db713bd4c4fefb3cb6ec760020ee5b0e7eb36ea8e79d9cc10381f9dca90270c04b3903bc9b2f04b220af3a6f769f97829c6eaff9ea02016df5ffe5ba000cb72e48edf8069dcac361b06ff22d6ccf87af5681a87c83f1e139b61c2dfbef else 0xd7f2a6117c52d739be77da622779a26fae99626aa9542acb974e39cd1453cbdb1cdfd695e52ba799778f09b7e34bad19b85933faa7d27a4a0e74fd5271a7fc74901d4826574b7552e7f8de032f5190cc15534e2d81542995e52b269d6402799be36b46eacaf285f3ee39c56c298dd1bae5c4d7b5161e36be2ca53154848d6fea4ae19dee9c7c81b43bd7f79b3f05bd13f2662eac749a71ac78c2c9aa87ca5359be5a02504f589cc724209f4092f836c7170a787cf7464a3b5d59be5a8ae1ca4926df5da79dfb737f5e0f30c000ad3b997e4e1f60d377015ddcbae9d4536b3cafff647c000474010674bfc702610f3b200fa0b7f0e0f1794fed711d2d3a69dda92589e0f1f94c28dc7bbce77cd1eb0683dd65ce85e7e2b3487597e56b86abb539be3bd56b790786ef6d8eefdd6912cb5e71bad9d21f049fffb574d6fd8c0f36bef4e1f33ca1c1e7f9f4e133d6bf4a53d961e3e3eec814a56e02c1f73f7c76324fb2c3c6c7e5f4d7f48936fd20e6dd39f96a936ba4995a02692bac4aa43eaf91689209a4adb0de58be500221ba3eaf91b6c27af79962e816c5aa521a43b72816d56da6adf8baa6c203f3b90c91d2181f4949ca03f3794b2853570aef74f779b5b41556bb6fa983fd6ecba1c0290e4971cff8da7d2b8ddf42f4c7dfbf1d2477f972f3c75f6efec4f7cef9f3f3fa136ffbf3b81aed14ad94c63257edc855eb64957e) else (if i < 25 then 0x88410b6a437ccb73cda543ec506f8833f4cf7f3bfdf5cfa7dded9f33baed040e73ed0ae4daa593e6278512368f6ebb7d7ec2573db97cea9732107c6f02c7b97cea9782c6f75aa5445a36cd41df5c0b62908212e4531954962f062d7897e71aafbec2e02ac332bf6c8819ecc260ed8e5bcd2f0b79346f05dbedfd5ff9693ef97f7ec5c5a0056da5a004f9d406f5793588410af27963f91caecf6bab04efbea041196e0af2898779b26efc9679fc99cf76a88fc7b7b5b0bd8fd63def36fa57e8f7fcfeaee2bff2d30bde4e3381b83cfe7ef3bbdce5f193d33b33df92c036b0fce399b5a7968f271ae642c296271ae7debc4f7ee6e3090484ff01d130a70749f6cde567f2201ee0e309063247672c48013902b236677dec0c6a3e4024f016fe532869fe4af3ea53672ac8fa46cdd35cf576327deb93e6670287b9e4de005228617369a8777e0257bdfa7c261dfcf2e2d5990b406d27009f00de2f4f7ffdf3695f9e53b0cbf549f3938b0ff49b42099b7fe91bddf2fa46b7ad4f9a9fdec7e553bf9481e07b1338cee553bf1434be7cdee5d79cc8cbae3e07e1f2a9a77ea9737cf9bc0b04dfd7058def3d7e7c7bc9b588be918eab733b574f3be99453bd5496af9e765eafeb3bae93e1761c75c5db975cf37ef3a7adf77eadfc3495ccd54a51d8bc767ec23a574c9552e7f88a7917083ea90b1adfbb754ae424e76aa94eea1c5f313e else (if i < 26 then 0x19357f479c9a4bf334479dabcbf229c298b33dc97c7c6afef4bdfffefc0d3a23cf7d1cff82a8229f5c146a85120c5f14de5483afe2fa0adfbb01a98eb90a5403758eaf02ef02c1677041e37b4f943573e1d42c95e50ba702ef677c599793af02efe1dc208e1f40e092c7d34ee6bbdc6cface005828617361f3bab3dcacfff72774d5b9786a973ac7174f05a2f02e107c5d1734bef7782ab40874022ce4e70ad0017aa00aa82c5f012a90055ae06d8e4fe0caf245210b51786f270a34c07ef3a78b37dd995fd19fb68ab92854e314bc26ab1eaa4265f9b2504d1492c03906af710a2e41836f737ce0f165e88b2bcbc7e5bb4db2caaf2655bc9d8df329e413fd12e48a90852834a14641427d5e11b250852434e18de5cb82c4f57959a842128af0ee1512465db8ee57bf60d3fa72c753fe5bc421cfffce5fb1f509cbcd9f26de2e61ff7e8afd709bfdc4bf1e89fc2f6ad96bd082b67ede7f3ff32d27ddcee496edfb89cedcb29df7c96f59908fef8f2040fc39ea63b752f3dbe49667ebe3f3ed03d13787ce1e777ebaf5b3e4cf05ba8365db7d96e734af874ac1c3ad3e75eb67b75373699e76a867cabadbf31382abcf7db8eafcd9feb3e4cfe4647d916ff99dca409b6ff2cd6f47eb21cfedfd6fa719f22d48c1f16edfea93e6e79b5c72d16d2797d16d47b72c0df5ee7f3b81a1ced5ac3edfe25ae00bb24a433128687c6f7235 else 0x7a2813e5e47b61f96ad3b7cdf92057896caac943bd2042e13d3791fbfbed79b5f8ab040a3c0fc2c315c4cdd96f9078ff477e3ed4cf83377007e9f9541e1ef23cff73c8f37cfa4ecfffbcff613f6f1338ee0ef20ff144c35c26fdc0c1fcfe84b39ba00ed0379727741369f55b4eccdd447e7cbf4ff2e98ffaf4e53d2e0ff54341e37b139db93c74a27e28275f26f2f0a2683a095ff2dd465ffa782738d8ff93f9ec410d3cfff984e0ea212598abd24924946f4eb8fe730244de41b846f4803ea8242acbd7884c74a21399783fe323b99c7c8d68c47b0d1ad109e74f286fdae024ff24f9f415ebf976cfa7efcc91c76553af1434beb7389c2e0bed7bc965e3365965425d29c1f035221bce4db84dbea9061fb0c177a249aeaff0bd77822d4f57efe4b2a957ea1c5f23b27917083e920b1adf7bba7aa764b96c32d18946d42b95e54b4527b2793fe3ebc4cae5e4cbc47b7b1a6fafe627ac9b4828ef93fdfb24fd23fdf7ea2a3f3df61cae11d924a20a3ec26d5c8457c8aa87225159be46706e22dfcff860e33bd1249793efdd265de5679346de2e0f91f96d8bfee40a51855074a21189a89d10519fd78a5064a21185785d05b80d462ce6ceb3ac80852af3bf6d91bf3955f0aba7b03ff73c14388c9f6cf167022fd97af8df9e77111e3b7f2279bb2c0a466d94f5489eb53fdfd57e91fc0cc17320e49c4df89839c99ff73d28cddf))) else (if i < 30 then (if i < 28 then 0x83f2d3ffe9a4d5f938f493ee3f6198bb0efe20a2afe627643d0105e192fbe7cc4f38737910f99c7c4ffe6a7eba8cc6302cfc37ca66d13861d8e55a939cfe2a881c1fb930fc73e6279c390b22b39171c8cf85219f93bfca743b1d848bee89be9a9ff0cfd92de9ab374f2067b79c48114090ccb5558b9b5f10f99efcd5fc7436903bfd254b5b12959d456d6761381d02177d353fe13fd1b02fe02a48be27fa6a7e42848c86290460b0b97c4fca3f975286fc5c20af43a5f19b93bf9a9f568839ebc082b039e909ae830ba25ee5ffff2f5967dba184e35630af0e2a889a537bee550ef6cfcf03cd3c88f47a1ec4fefbe9e0ff7174431da3927223641c06f8b93c887c4e6d431e443e876e48b713d0824cee8af29d4d291206eaf7b804d41678a0be3f9d75075c026a1f5eb64905f994f6ecf167df1996af3d0dbcad030172f8e352b2dfe7dc6f197bfde674a1e6fd8aad0e2a889a73ffbedbf7f7a7d4bd187a95977cd139596b73b20f2281e39d8844a2612e4be057dcb2fd7342962b001559391580be299434b7da96e6e1791069a97af8cf397df7b86adeef4467ae9a7ac9175e1bd49d84f2ffb8579fa34f9a9ff77c868b40dea6d614530b94932f027910c5bcd120e253c19c0791cfd92f959fce1693012e8da7942b01f7fda6f1fd09ebf9f2a07ccfd9fd909f0b45bea612354539f95e58beda7c8e497e7aec20b84a7889ac else (if i < 29 then 0xcf5b25cd8cfecaaf7339e55cd6effe571ec4fd6c7f4f2edfa7dc9e2c9eeb705e2f7ee7fbcf2c9ea7bcf3713501ea73cdf101f379bdbda6dc4faebbd78bdffbefa7caf3affb46f37335d137a7f3bcde1c5f7bf17b68dbebfbf39d6adbcefaf1d400e4cf9c612e5f0e7023e9ad4d27addd9f334c5b723ae9e566263f80dbcb6b6bb372d56fc7c3e986636e24bd69ae7af4e3d3197daf9fec1bf2275753ca46f3a3ef78ae9d0a5cfcb9feb766aea694b97404dc2a49aec3b775b518cf89dc6aed1595ea9702bdc5c7cf74c35c36c07d03b8a1e6fbd34af57467aed6a694b952446e9524d0f8946e1acd1ffdfbf1e89b2b279b52aa4f5d4b7ea50525fe5c1f688bcef7dd67efc7db36cf1e77fee46afeccd5fb79abfebb4a2e2e915bb579acfc3cf7d5cfe4e2aa2431107c7d37a7cdf55549728e2f2ea0db773d9f7878ae9472baaa24d1c417573a7d29dd81e12ba5efd2c497cdbbe7c4b5a5944beb96135fd75a7868e1bb52caa54468e103ba7d78bcbb447cedf933574a395d559264f9e24aa72fa5db1c5f297d57962f9b77cf896b4b2b97d62d27beaeb5f0b0f15d69e552226c7c40b70f8f77e7e46bcf5ba17b77d5e6a65c31c5b9e3a2294dbdb94ba15f39adb9fb4aa93b28b5fd0c14138872eae92a1039a049f3f318050af5d206748762650cd249371f02eeefe00f22fa6a7e10216ba9641cf27381e41de441e47bf257fb else 0x4170df20f63325d5a149690870bf274dca42967be6b3027396ef70ba93eb4025c939be0020dc05822fe082c6f71edff3a9cccf75a09244135f00106eaff0055c89f8de21ffca9ff24d9302d0e5be95bc1a68a6ac66caf88ec76a9b1db8956faa534d853b73c3e3446e35d72fc2973b1fca1488f9c94f5a3f1c9a29b9f929ff32ceb1f3fa2299e6a7b39932cc5126363e3f3de6dc9c7ddfb2eff91104b90d3dbbb99baff1f56ff53a7aa6f9f9a55c10f291de2a499c7cf944dcda407ce5e7d6f3fe0e8f0b42258926be7c226eaff07d5d89f8dee37b3e95f9b92a04a19224cb178520e4434358dccff82a2e27dffb8ae0872ffe95bf0a29df548726e553e026b0c720010da04c11c839f29332dc6d2e3969a64a21a51cce51a6f4989b9fd15b5214c2eb0af3f6f0f688edfef9990dda80f7e8bf1c18dffef47a3a98abedfb15f89ef29ca946a6f85ebf9f0ee66a26f0bed1fcd1bfbf3efae6bccef2bfdc9e1eaffced99ef03f0ef9ef43cfccfcff6eafffde9f577aeeecff5cfedcff776cac4a59cb9a3e3fb93fdef4faf7354c0fdf47c7acc05210625a824c9f285a00411b739be842bcb1782773bfcfddfd02f5e8659613fa13fdb09e074aa9e2d7729cd04919f9421f0fffe54cecb3805f1ff2d57fd95213736be7eff2b01dcf2e5779da3e3e9dc0ee096f5bbff05f9331ec0cdcdf32072cb0e721bda7673fbb5dfcdd937e4)) else (if i < 31 then 0x4f550b599bbee7f1c03d50abffdf73a74aa5ad2bf798a67407db6f77fb3b7e76c7a7aaf487f0e2c7eff63784e731fcc7bff15ef637cafa1b65fd1d9fe6c48fefefeeb7fd8db2f1fd4d534e9eb10d657f77bf61e495a7291ec7775a727f53b93df637643d96c2f7d8dffe8eef6fc82ab9a12f689f563defa969a8853fff70372c6bcf1d6c87df53a35514243cfef36e8af5bca7a6b232afa1f67290fbede72d783b0f3fe6edf0dfeeb69ab456b73f4734e9d38d56d101548a8284d5ddcfe9574023dde800ca80a66420ce1d553b777be66738cde1f415f2397c9d44bb5327ba51017426a86280dc5c85e5e3d6377caffc593badf346aa4407d0af9c72a0e5ced6f13cc89ba923e36d7440de279da50332dbe800aa4399a84fdaa19ff29ca907e17440a6ac73359dddf0b8ff800f75f2fd479d1f0744211d4cabdc2e273345ab3ef2649c2ba72eadf93f209d75a5fb1c8c87c3f2d5203c3fa0af93ef68789ac7b5559240e343bb9f3c20df7e795c5b2549223eb41be0808c57e64ff7e1ca11b9559240e3d3ba199fe9395c182a49a0f165dc54d9f87479041e17864a92aff065dc9c3317864a92447c1917e5807c3be509f2807cb0cfe3c2604dc12453250934be8c4b734012f2d6077061e8823405914c95244ebe8cbb30f8fd0392901778597bd3012905c2c2cd3dc53ae9eccfdc5fac337f8af5cd4a75dad0ed9229a34f9392 else (if i < 32 then 0x8def258a354ebef674be518bd69e9fded471b1164f29249ae7a4cc03f319b256710d59f379e5b40f6c1330cc97e663f902692f66f333be017bcafeaf8e8b35fa210af15580ab48344f499907e633648d8ee05306ae216b3e8f924843fbf7fbab0b59eb4302e22b0657e15489e62929f3081e49ad919b72a932ae4a4dfa221186a8daabce294d2756f42f9fffebaadbf34a7110c84f696ea70ff6ff43392fb123789ea15271f444ed241c448529f7950f95cfcd89ec085ea5e21ca48240fe3a727b7db09f3e947354beda414ca87197be3204c2f5bca8426e8cf7f6bca8de1d848364ed2f9fff2b48897e7b5e20081e269fff2b4888d6d066c041a40cfba8d5944a4533c43b08a7226187724e158744f02848a5e21ca4114012b9823482364bf2be3ed84fdf734dbe5a07712a1172dc556ad2d78640a2e2d07ade9b47d5610f24aaf742d6ae81ff971255bc737010a74a10f887d787105dc85acf0b04c1f351ab3ed84f1fc87905e9d01cf04c7b0be2e6691f7ded89cab7136bb681e9f0b99c1bfafdffda13c1f351a30de2e273d9a9d21b64e873b4ead31bb816d6a422fffdf4e10d18c49a0ce49ffba8a1b256a9aa00a782a0db5c35d02e146be14ef540872bcc5aa5aabeefa7efb907ea680968208247524bfbe57ea7fdce63f34ffd1ef0d27eb9dfd1f7fdff18ce0ff02a35e98b8a4343eb79b17c1fa803f7d3f7fc2d646d else 0xdb84e0f8c5fca90c5ebf9ff8e6465e3e58fbcaf938347fe7b2cca1dd2fe6cff5155b9f2c9ea37068edaca5f373256a7f947cff99eeb4d4ae54f7286bf153e5394a4b1cda8c5a3a3fa7f3507eafcfd4e2e7fbd5d66dd00ed46a0ae4cf5bb7e1d0d0debcdd5fbae02a75ebce1c9adb3505f2df4f29736868a0f1bd5734500be43e173fe1ddcf088f43ebbefc99dab4d4f652dd1c1a5ab2fdfcbc4daa5fa75c4bcaedbc90724ab239cfd3eb09f3aa93d2c0e3d04af27a3afb4e9be8cdf42525747e93b2260f274b0de6197854cad9f569084599bea486ce33937ace52bbbea49eb7768a5ae6cb6fd2fc8c7e22d397d4f36bc9dd0c78e9f5f79793434baf0f78b0f7771e8bcde4d052cadfc7a10d78b9fe93d850bac95fd6dadd4e09e6791c7d9ba3f562fb8dd659397b85afbdb807ee773a29cfa1f1bcff67ba36878646307ce568a3bcf6dd1fd57aa7b1e4f0a4d4ceeb2555b6ef498e716868d2174a37d19421038144e520968a2ea884a5292701fb7bfef6bc686280e05d9a9b32a093aef445138a36041215e734a52884833855be93d42a4da5a22868afd3f4c0a9b488a52ab568e25083a8d0d0a289ea759a46e4c0a99208ef2074a49c9a97f26705e979edcf76e30212119f3eb5f613b18138097a938d6cf245a5652f1ad6d67c3c9a7f9993352c7b24fe273facb52ff7fcfce1f4265e96b5f625d65c3f0d6bf1b0f155b484)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0x9247777c8743a33bd307ad493765d6d6160e4d6453ae4f777a59e3d2592e29558db9a92580fa0e87861688375cdf9455daf876fe4c7974e74dafe7a59ce5d0e253aa7e7c3b3f977d1e936814deedfc7470ba616b0d4d4f153f2d5577964343038daf98d7f98b7b7f4beda7c71c1a1a687cc5bcde4be5139143d39f87c3fded7daeafa6a549fe4b6aeffcc1c574d711fff985c4ee87c4eedf4fabdbdf1c5a294df90cfb40ee276d9a3e68ad9f4c3403b5e4d07c6afde4d06cd4e2622de3a1356fe2d0d0f434effd92dcbcbdb6c7b2769b07704f2af0ae2fbeff1f63b7390a2f33b0be32b84a696d1fb04a4d7e0e2dd7577b97db39152fa193685e52e1f7fd8c7e23c487f6eb7f9c7ef76fd737fa4de0dde7a27fbb3eda03c0399d171e93dd73fe935ecf89f8ee0fd80d20fb4f84e749edb9fe5d3c00772add73c02634cfb7f1fd8c4f9ac2a1a1bd6ddfc6c57dc643a82dd8c4a1a181c6f7a61dfe7b680d2d9343437b8fb6b39db8f7786613878626cbf70ab2e6f9f6f9194f076f2a3c3379de3bcdeb870e9e5c4e797d9ad754f8c9ab2a3934afdbddab0260726839650e2de9eaa73c0e0d4d96af9fa65e30593e80bb884d44b14687afaaaa0c17b55e3f5592ff5c4b8aeb1c2d1bd8fb3b10a2fd449350cbfa732465388f8246a95249a3594b2e9d1fcd52f551b2c61fa8d514c89f3f350e8f929940b35416a5e837e477f3ac58 else 0x3cfc250a8ede3834363659be6ede89e28d28d6e25d86fccc3d60d19fa7724f2d61dcdf383436369f970142d6ba7937e4cd90b51cc4e7cc4b0ff4e7cf759e0fde2ab5b7e7fbdcb0b67905cf1f87c6c6267d19e8269b2844e15de5a652cb4118e20b792b64ad0c0f7836df9003777040959b4a4dfad290810cb49fc51b872ee4ade76dd8113c921bd655b9495f1abae9a6f697efed79dd74b3a1158db08f5a86725188c23b8af77e45959af48567c3a1b1710e6ec7deaeaf22df7bebbe87fc42de0a59eb790776b7eb29df7b6d3bf68695dfdd3dff8a5554ea4f927e3b948ae6d0071425fa02c1dbe7d0121083b4daa929015db5f2f9fb7e2b9fbfefefbce87beceffbdd49b45abdec3be86bcd91a2501a6a80deb89694d079de419ec1844df79326d1146a5388ff5c4b6ae03c59d965d7af3b6b9d9595e5fc26e9263f7fa727e9b512409bf23d04987bd7f79bf17aad24fab5d28f436b512b95df1c1ab4565e2b39b4e6d843739e3c0e8daf15c87d3f8314b59e4ed1248a9288ff5c4beae1fce5ddf1cd767c07aee178ea26e8a66e8ac56fb69d16cbd11dda347dd05a667cfc953f55b09f95bae5d0d024e27b335ef9cda1a181c6f796a3c53c79e9537beef7879a95bae5d0d038f95e34e78557feb0325ee87a3a558eff5c4baae1fce6a53c8fe3933c0fb7f2dd67c0afbeee074f9fbf779ed3bec7755a2efb925a43a3d6727d) else (if i < 36 then 0xce47b8889c798984fe609de76f9ff7bdddfab78f8453a43e9bd39d1fcd2767ad596fdd2164b336d15b71befb76834ea8b32d786940e92188de38eacd90350937ffdfbcdb3448fe7f4e8143636393e5e3f23d107da0e4ad5e2175d4dcdf12f1e66f107707393436369fd78738bc0b9b3b879f05b9bbdafcfe5feb5fffbcff51f96d81d7e1cec6bfa5bcf91cd4b04378ce9f82e1fbe756e0393fdaefdc1a3ce76ff08cc50fdf4ee7da407dd19a8ef73c3934b632b4d4e8cd3b07a937eae3d8f276837ff1417ef50d65d0a07389f2735ff5769b105cbd71686c89ca0b1e87c6463358833f517af4c6a1b9fc72fa5ffbb81cb53240fe030f7ff31305b3716cd234f3933bf00ebcb57e9b4823cfa1b1b139c7f75e066bd0137d73686c6cb27cefcc3da4a7ff94aee33dbf4dc860ffe736fd8d436363f3796508c3bbf6863f57bb77a63fdde53515fbbddcbdcb4983ee6f9d97710ee2a1b2e6f597fd7f9b15da9e5ac8737ee3bfdb051eda9bdc9cbfc143fb06cff9adcf0f317c1b8bcea135427d5cf6d4922dab350e2dc12dd1d8eacdf3f43a1b97283f9bacbb7d9b105c7d7e53bd71686cb9bd69b276404e7f2f3759af9b7c13f1cd6fa7de46f9527a4f6dfe6d9a280ff9213fb461cca171dfb556bdbd7d9b091ce6123846f9d1d81ed4e627ac23f3b3cd4f603087c6769ba8dc0887b61c5ff2397fb1dc539b7f9bc6fa6b1f07f90f else (if i < 37 then 0xfdd41bf6616bd147cbeb0d402dd142fad6920d9ea2763fe7ffc00d4d42ed7e3ebd9ed4a84c4db7cf07b76483fc2c350a2f65984b2e9dbf0e686c6eeee6d0dafdace1b7e1b789a0e65f32504b9793c18d0350cb8f796e1cc8948ce5edf65bcbf0b43b8a5b56cf73296eb9fed924dcee676d0f89e7c6dd1aa89991adfba7965ee7385993883589584bcf73686c6cb27cfb1265efb795f8d6ccf6b33ddc7fbe6553d6ef9867006eb70fa6199ed73c4ae2790b6a1ece0dc273f6fa5ed23f9c03dbc7ea6b5e0eba01b635b64ee7d7574bc9b36e997b437d751ff186a5fec775fbdc556f0e2d1265884236fc2b042d91f228cdfc0cb2510c21b5fc6b350487f6adb9103f42c61c1a3e44424bcfa1e533e429fcb5348bcdb1d50c94c20aa7b742d6b87c886a4d85508eb9393f87c6664324108dad86a8192e85bd46c4caa1b185a0914a3e4b331f7f23375ac252f07ac99d66a02334c3226fb4b116cb474f54a23d7d5fb8a1e698acf5bc4e54a2fd591a82bfe14fc30de5bf45ff106ee85fd88e44ca1db585d960f636f2d312a77c2fbf1dcbdaedcaadc0eb364a7dfea33de9e7df06dbd7f7bdd5bcf9effe2db3b79437ff267512fa88022fb553b0d3a1e4cda1515fb4f6df924363fbb0cb2dcdfc649b9f28785a5ba9dd8d4363a3704be989be3934b6fcdee62794ffda7fabde626e26e1e7d0d85e96ded2773c24dff31172683eb578 else 0xfb5f3670e3fe2dc19d7796462d8dcf5df9f3dbe7fe0e291b1a436528e65b2320fd7d8a4663f22d7179b0654c815b077d6a7f2c16e6b0f331d05af596c64a632892ff7c6bc4467fc86dad5f036ce0f9e1635c6ecffded2ae485ac71dc31f7f3a17e8e1b8d1b57ada5f3736cebc7b36f061aa849f2963e353605d298787d0cb4e67d5ed5af3486daf8cfb74238f557f24573dfcfdfb1dfbfd2fd5dcbfd1cdc87be9de7effbfebebf3ff66d9d6207fd5c0602ab9f32de9252f03ed7a7581a94fa2b34966cd45b4df04e31e9ebc37eef43cb40b2a50c83b386c67653cbd6b22620df839bdf08f2c6854c69411900dcd6d7d8da0c6f0cf5f3e08eb6bd55c65ba61b46634baf7368c9a165e0603fb1eac7a1afdf65baa9beb89ce5d0a24065a6af13c996814063bbd563d0dafdac6c1cf5c6568da5837d6e7584b3be80c68d43637b13374cded2f933c0814cd1df768ad7bd1e0aaf4f6f5eef4456dc231bdf1c1a85f7739be42dd30da3b149c45a7a9d4363a3704b63ba4fcde7c6a13da727bc4f86fa14f35f1b00faa5ec948a43abe48be63ec55edcf868a09636b56c0b8d5acbba3efd718c8da546e1e54faddd7e07dafc24356773dcb8943257ada5f3a3b1b9793cb4763f6bed2b6f99afbc65b871689abce5fa928c7149bdad4f630879e3d0da799be42d3934b6f4b91df2c6a1b1a5f31bb87168f12f6e1fcef5afb4fef32d0a53))) else (if i < 41 then (if i < 39 then 0xfff31e64deb894f2206f6ca0acd412d6abe2d0d8409946a94defa9080ead0b2135340fc7f351d03c457e3845ad1bcde785a5a216fbab8433a53e5ab456fb7ce776a2763f3934b694de5deb2ddd599b119ea35850e3d0d8566af3138d73686c8952e81c1a9b6d49c30928f6ffbc438777ad71f113e6ab350e8d0d94905a3abdbf71686c6cb4c576f0bce7436a176a176e0963ae7dee2772a5763f96b5f62e780b8a36bdf0b4c767ff3b7f340ac766424867fba3d496d0ebdac7a1b18192e67b6a2484f24c0e2d41e4cfa1b1815288909ac8be4f2d2d41a711383436507a6a23d9efe58e5fa8a5b3bf8bf32a350f711f95b5fffbdc44b421f4b0dbe3c2904df57130113cb7e1d0d8465e40accd4fc890b16ffa38343650ee579f889bfb97e46d3e05e1caee6bfd8d436303c5903743d69a904d36f143f136146b1478185160dc60d4685e36d9b467e3e66fbf7d959f769af35a7ee3d0d84051b9a9d49a504b36d9d4125fc85b216bb5d442815789a27253a9495f2dd964534b7b2dd9a41fcc5fd4ee3bb8a786a50db9c5d4ee4ba35cb9ebfac13d51ba0fdcdcbc9db8f771cb3e8fd7e26f93b75aefbdaebd696bfe6f824f0d7fb52935a7fce4dbd6493faa622805cac5728bbe68d8f669071a43b7e812ff7c0bc37eb6becc1e93be955ab6d4ba5bda40b156ecc78ea10ea88c6fa9d8df027ad38d8580a87f7adb654da48c48ac14 else (if i < 40 then 0xf30cdffe0ceba215e76f3487a895f71e7a66e83f350af59672fb79febaa2fb66cc5bfca4c392fef18f4b7a6dfcfbbe7ddc6d7fe399bcb7067993fff81fbf1f793d9da236b4a9097c8dbf85751b5fd2dd76e59857fe0ff24673823baffcbf1f763d81db7f46a69672b6b9d944e1b42ffb39fd99e95ba9259dd229dae4d7fc5b557c5b4ac1e7e613c54014e88d26785163db64947c9edf82d6aa51727d3ad54fd126bfe6df42a1b5a5391c6d7a7183d6ae58a7fc5a367ecdbfd543b5a555f3b72f08f70f44e13c79cb4adc7e4f1748a3486b91d0dbd6662853597f4d5a6bc4d7f64e72ea935988db69ad08dd68d0dab7966c7ca6cc51f39607370ef2df4fa7736c3ce59f83fc6cbc5a4b3bf529406373733787d6a0b76f6d7e56348978cb74c3d61b1a9b44aca5d7ff1a8716ff5bab1d72fdbe568b5f0bc4c4d6cd4ea3b28f4ab04dd15af4d6068a6df6791317bd65e0e52764db34ad85e16a9bcd6d52aa7efab28f33f032796e4d70dadecda6dea8b55adaf6bdc999e2c3beb6b67bf3f71bf67aa4bbedfe3ffe47a13328b7887d0ead9e3af06faf716849e8b9659fb7d4661ed9e889905afeb5fff64799d61c8ba33dc95914b6075a4ba73b04ae5aabde12fe39da53bd459063b33dd01af496ceeb393436680d7a4b34b68ae2f6ecb5fda6724b47dede3ced14140e0d14734679fee07bdeee275b721984e80d8dad7bfe87d3eb else 0xa574fce7d7fc9b1fc5a9320947dba99da4faa374a17b462a2e4a6fd29af4e654993cc129c6938a4363e3e5abbef0ee95547e3c9cedd7586e2ca9403165944c6a12cec587fcf9f99154d3dbf6d52e6ad20dad41a3cc4895259088b574f05f43cb4a46e965aa94f56be23d57029f285f6f5f4995ef59e8c97f7ecdbf39552646f0363c5da92e50655ea3f81bc6ca61e07a2a272f6b09074a227896c999b28f33f05a44c9e99bde3209ffd63f9b2aa70f94dce6cb24bc9a841f3dfb38036f40aae4b94d5f2670f0b7c9d428d45bbd4ccaf69dc931df711defe2d0d840814a1a457ab3e713606e0fa23cb889bcfb7a2a8e0d147ff29cbcb3ef4f25954a14959a3d4b6551ac560e1c1c8d0daaacc2eb1a867dd4c2d1bede9f02e94d5a1371cba6eae9167a83a6fa6fe1ed79ca1786cfaf4429f0d0d8f054f1b3fbbf558852e021b8655f39edddf803792db75846a9669476f41f128503c573d2ebd228d1a712451a457a93d6ec15c1c46dc393fc5c8667d831faa192dea4b5778f671f050daa0c476393b929ec7b4ea2b1dd1f708bdfed092ad80e95348ab4662fd5b024a3cc7ff9c30d0daa3c454cbd09cb0f6e1e87cf0ff7389ce7668958c63341bd39c0651d0d2a067a212e4dc5a181b2a79a0ff3fbe7436fddf54bc89b82db8b5af6231649bfe654126a52039e5b108af6294919786e41d0da87dea051acb79a03e2f633ac7bff)) else (if i < 42 then 0xe98d3ec826c9249e826cdc7ffb53fd49d842927cfd4f950efe9f3f90fc036e335225ac9b3c0e0d94fdf1e9739fa48fd2df385020d993d4dc52de7e4726c964edeb5e551f6493c4e7df1d14ee4ff527e14081849a244181e494b7fc93a483a349a2370e8dade6c5574955f3f62794ff24366f7b8379798944dce471686ca0405204097cfadc27e96fd403870689cfcbe4edc3b30ec37eaa94b7df23f424b90fe126e31f96c027447d7b1c28d5f74759221bc7b69224113c5729918403a5fafe2442c7d57ac2421e146e9a6a9a04149827116f290ae0e95bf0383436500cbcb998e48f32cea1555f89b79f7a351196fefdeba370686ca0e495055e3728dd7f4cdbb1f9cb6f79140e8d0d94aaf2a22a079eb3c0fa4a928b1292a48f12f2b4dc15a21478dd21b5952815a214784deee85beaf72aabe93795247ffbd228d29b3d67dd4be4c9b9e7c69264bec7f217ef499517f61de54b93d8e1b3764dfa2a51546ed24757c2728c6303c552c502bd4153a5941225e5167df7e9a866e7d040818af324ed1b649441de765eecfdddb7f2b7bf63ffb5f97ee2b142a62a649442d6a8caa5ba285773aa72d4e096caa258ad5ed2aa3a4593a8925ff36f7e14a7ca64088e068d32234af59694834fed41ad169cbd50bde5bbf75424472abc89f3eb997c52416f2b51aab754537d1265f29f5ff36f7e944cb6e0f401c766c854d5286bac497a else (if i < 43 then 0x54214906d9296178a7b673e308d98990a9d2d9be539fa44f15527f436383644fb52749e994922afdb47f7dadbff5a9eae2d0d820d93ba1b1bc18b70f473b4553a5f5ecfce5b5fc96a7aa844363832a0a38d1ac944ede54dda874ba3ebd73bd5314f454199f277d3d151d6149420d6047b5b21faa692d9976a868945f2ba5acbcdcec66cae6d7586e2c95462ad502db57b13ae92e8bc5e33c49204169a5d24a929528d55bd69afc17003f8a2b65b26797bb17c5d6f352893c3a54d3174e5a6ef6cfd7524dbdb0caf61df3268ff1010e031507c99f6a8a0b2a716cdeacc1c5244d842cc786520d6a90668af7492802364850da53ed495af0c7caf657b279302f2f599a4d5e07383436a8fe243c49d248715fa9bfd1001c5490ec49f64a3eb702a9d64fa99492e488ef90b02d781c1a1b24d3247f943307094a7f92bf124f923dc27cffe2c9874363030525aac54d55e0edb9a349d279f2fc45a09f2470686ca0d48312c5722c6f256faa6baa1c94737dcfbd49aea9f428d797e7d62bd593ed6fd2d793502cea9409fff81b1fc5499a500b8d52bdbd51ef9496fffc9b1fc549f2b2d356a7aafce7dffc284ed283da5620e140418992b62a1a2595232d246c1c8a24e9609c5720c9bbad9abe699414ec6941e1fc79cb12d44e5fcf2b42a443c241528d923cb7e98ba5f6767f6a947a5595ed3be632aee5274d71a040b2d7f6287b12 else 0x8e399323b9932b7992dbf8925f390416483441c8aa293d951e45bfd1bb5ffa4168a04005094a3881051311bd32a24105094a388165b57424c73c7311df722e0f7128364850c2092c90a2b5cc6bf9ad0f79aa3c494d79ac3c121a1b5490a084135820e937bd96954cfafa8d23b991a4224942528924122890a084135816a55e46df913ccaab5cc735b800fff2888ddb23ed95f6247baafdc606094e6081949224254a463f7f792dbfe551f22479a5b4385020410927b040d293e851f2bd4dfa1c1a1b2850a18413587a27bd929e4a8f92c6bc14fff81a7fe353d19d90e2ab945ff36f7e2aeae24e7595e17ba2a6a2dea8b57a65dd77cc997cc61978057fe99f77fda908992443de4c0d0d923f15213b1132092153a5cf7ba53d091a2438eda9523aa52449499569e8ff49fe547f14b690))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x501b26ad120f0aab0c0ba908aaa8070304a6a50ea7a4a34ba25b57a14ca04d519f9eac9d27561d9b9c9a5855291e98974f2b95231f539493969299911c4e8f248e5c2025282a218b8c8a8d899088525486225985845a835d87828117, 0x203010484858305068281, 0x3000a0b09890888078704868a850506028384828101, 0x130e0d0c8d8c0b8b0a8a890908880787068685058404018303028281, 0x20103850484830582060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  (if i < 51 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x7a48590bd3d4e8bd0d2fbfe819d537ad660569977b50c72e15d47f8d59423a6cbe6f5808126ac00aa2483794b3d197ef499bae81224a877c5f43bd732b228516b1aa43df0cfe575b7d48147a1ffaa25cac19d90b2a59ab639b604251d1a071c5d36d5d37adad9ee23634aae45ab36e543cbd46b3516d6a6de8ded7fa7fdaa1419062a30fcc28962139d17b5f7d4d98c715dbea7bc85cf5b6d79c5a0705221f530f1efb355a4c4b2fd3acf85fe4a99168a434092bfdae3215ffbedea50551ee3360be7acbd5ab596acfc61ead8394c9562b547ccfa8b2541a9d167529348f3da5ea2f9d96c6f55597424b2ba34abfcaf1a7a0caed573876a54bad51f150594a4495a832b53274f5785aae1f8f3e91265906ca347ed6891458cb64ea720fe62b45d6445fe5aa6640a0f0ea475d1ecbd56326cad85347b6d469b11e6693e8951e79ac448f3d4d52fd58111d4a8955a534d25b8eda0179ec4a1cfa7675e56ad9febc2fc9bc5156b6f72202a7267a5bdc7914fba1785588c1202c036ab38fbc9bc1bdb4a778a4c86de988e7608ed48936d28ee458c7cabc46d63e64d0a168deb1550cfe222e16f98ae8f4a388658a70a7f2ed419e80ca76a625deafaffb1bc1d15720d2349d7e6043360687326d40b19f56bdce7b1d573aa428f6dfd30d65e1543815cebb8230c885f3b2b05f56a030a17d045878201783d4056d125007d080affed5 else (if i < 2 then 0xac214a197c5f55efd5b258340efabe2509f5bfd3ea0b6ad03b03160562edc15750915a3d1a035bf088d654154fa959ddf4b4fa861bc3a8b26a95ba1ef1141a9546a7a9a7a17b5febff696f4a208d461158472c1a72a2f7befa5a92c73151f5bd606e7a5b68cecc829290af28048f1d1a659ad2cb542afe1079fa201329158a4abfab2cc5bfaf77651894fbecc8506fb97a333fedd9d882b4c84e6b507cc098b254195de671addefffad6c4d4e9b234ae6fba69da30a674d5ab7229566ebfc2f1afe383b214d8a812e9430a0e6a5bf6dd967b5f53ae1498c7499f0a598b1621911e454ca62ef795063ba2af72555b46145e3dce22cad853a24e994248a2570ae4f1103df65448f5a73407942ed5a1201ae82d1fed123caed0dfabf36ad9febc138947be232bdb3b07bdf1b6b8f328f61af16a06ade526dad1348881bd20725b2ce25dae4829d21ee458c7cafc44d62248d0a168deb1d5081e222e0f7987e86b88652adfae600628daf677fdf4025f5f77058ebe929022f0206b504e2898abbaa21a0a5acf6278b342c8286f5d8be86f5b49151dfc84aa9683c12f21858c1554b694aaf63a2da7372ba69a147a0b450b08a177052ca4964aa83a42c30ab6f0e9b08e127a08114b5bc852a87f2bf6b62d6109fa1e6a83b7dd58dd86f0e9309fd6953dc981bc36b8dc8d42885ad6512f1991be6ebb505b06c18c99e15db7ac15e8a3 else 0x3386b786dfe137fc3d11bfdb0432ac2df410c35b434339fc0e9fe1d71051402dec7f410ebd06889e50d5877aa8f8f481a23754ffbe14fa1abc3df1e983045d1ed121f40faa031bf42d4c2fc74b8639d102dc420f31a4f0d690500e59bfc367f8353414500a59fbdf8243af01a217945575a11ea845f1e903b5267a4259f5ef3ba1afc1db0e24f1e903035dee0e2d447408fd83eac0067d0c59d32fdfebb31ad24086d6eabd60cfc272e1389d65215d5e5e1ecc6983780a55cfd6dbc2cff017fefed5007e5bef4a81ec5ac29bc2bff015fe9e7075ab84b4f5fe5f15e06ad52ad17d0a25bc2dfc0c7fe1ef0ae504729d9610c29bc2bff015fe3e9b504ee6b885144a08e18de16ff80cbf85fd67e80bbdaa909d4d2823908dbd2a2184ae37857fe12bfc7d7c4276fcec2c4239d1c1da95f586f0277c84dfb5ff08fda05793390da12beb2de157f8093f84fd4fe808bd7a504e6410571514420c35052cebed2aa9a7ae05ad863f6a09e580f05ba85997c12f21a084a590b486f6baac566f471565a4d07bc85909123d6229151451d5931a1652c4a7c302d2e82d85ad6905ab7f637aa35612873ea75a79db85b554f4e9305f56b1ac9560c86be5727fea2866433d6144fa4a0d488dd8077332c43b6b3d4bd0f71442c3a6e9c37bab9743f41eea5bd631a0b4cb5da1a78dfe6bc630d245f37d4a0b6a472934a46308d9e8cbf7944d97)) else (if i < 4 then 0x94de967e8ebff1f704ba4de96de9e7f81b7f4f1a700233e292427a53fa37bec62f69ff357a46afa6ab049e4b7a530ae9dff81abfa490f6c8860f6e38b21af1a7e555a0db8c341a275cac196596f4a614d2bff135fe6eb53c65b4892ed69052cae86d29a7927e8e9ff143eaa9a5fd8f29a387b4d16baaba534a409f2a7df49ceadff7431f92b73d3e55eaa0cb39fa865e43cde0857e5a8230ee55492965f4b61452413fc7d7f82d9554d0fe73f48d9e51d591347e462fa83e8585dfc2ab5cc489a2cd92c8a623f21115d4824c97d17479d930a76548a063a0d304ba4d0a1443da26709b02bd911dd3210a94e83e81db6f22cf14e8a54076c18dd23611c60adc7eed42a2f19bc8f15b872a10d0d8045ecc2f5df0d6822277bc0c0b6345ee58184b8728105d588ed336a1e21d9113e51b51434ee443f9bffffefffbf2fafeb9a7f1afa30da78a3d054af7aeb09c52e84797971373369450442e946f4501b99103e57f712dbe0b5590e227545040af0b799003e5feef7b7539fef7bd1ad9f35edfed68c31fa7897519e09e77074a09fdf428df6dba02ddd6a76b3d5d988e6c040cc17d34d177403dbc05fd123fe207b4ff111da25793439bc08634861ede1a7e87dff003aa2186fd8fe810bdea50460d6902cf3104d4c35bc3eff01b7e413dd410c3fe4bf488de430d556718e5bb8d2c040ce07d8081de3b4481dea7863681216e21 else (if i < 5 then 0xfb322fb644a55fb28abdaecc8be52e7a8ae93b74e92af5378948bd7abddfe9d2681676ca9075ac626fc97ea59ff44356b1fd4fea48bdba349ad54ec9e64b16b28ebd29ab58c7fea5aff44bd6b1fdef9852a7c7927ac5aa693ecd3bb5346abdd81269b64ec8489e501477a78e05ac626fc8225631ebf4277da4dfb18805ac627bc590bad5703a4bb957c0a37c36ac280ddca2f2f141592716b0a5d14c9dbc4545f2f4d0fa260abfcbfb833b1fd9ed681a4f0c86df47e51edd277c27aca337627fd11ffa09dbffa18ed1abe313b5e3114b58476fc57ea35ff423b6ff457da85731e213f800272c878ede88fd457fe8472c611ded7f517fe809abe69086e218f0892ad29d122dcfe1137d7714b13761ffd0c7f815eb2861fb6fd48b7ab5122d87e6640ae52b16b18415eccd58c1fea36ff42bd651c2f6dfa817f58825ac1ad1e8b2a81d5d0ecd803da7107c0250bca78a452c61057b3356b0ffe803fd8c45ac61092b584ffb5fb0a34e8319f588352c61551fb62cf72a15e513517ca80cd87315dd8f17820f2a03fd46f7066ad31f714c1925d0716648299c408ef61bd9315db246699be83e81dbaf359a4d747deb92c3b3093cbf91dd52a3b4f5a03739b065b9c7dde912354ae1656c42c7bb2667ca37a796fcc99732e803dd8fefc1963a3ad06d64c3e93edd479623bec194a6d1388573ee8e13e8f69b911d5b8d9dbbe3441bef else 0xa796dbea64ab0487b80f5161b4ca926aa0b80d6b68a70e541875a240b44a07bd3b669db22d2c816eabb20a2c81dbeff814ceb76029fc1696c073a63056183bde0a4b407ac7ac65c1c2de9ad563f5e977fa4d7f678a4f0b4b3b1d11ae6f32cf7ba2ef8cbd2d0b3e967efa99fed1df8385053b259afa43c6de96d963f4e967fa473f6356d8ae16b63c82ad30eb9430ff26bbee89be81639847d78cbd2d0b7efa99fed1df839d0e88e6b3de8cd9a7ffe81ffcdd3a258cbbb09459616fcb3ad6d39fb12c267d0a8f2ec55361d429fdb0cf41caa79dd8f2f26c9d12956766da2670fbcd3751f85dde6713787ed54ed44989298c15b967616cda5a27549ef0f04e59c9de9655879fe92ffd7d79a934a78992089c66c8de92fd4a3fe9efcb73305122c743f696ec57fa497fb744090c972c646fca72f897bed22f59c8f6a5527b7679993453a2441db1b053862ca6b764bfd24ffa21dbffa4ded1ab6aa744e194952c6431bd2d8b29d8e967fa4b3f6531ed7f4c4bbd3229f5aab05352767679d931a79d3808635f88a9a59285ec4d99dae95ffa1d3fa694952c64fbdfd1397acaaa31b5b494ee4929bd4c9aad5302527e3acd87ddf9e5393bf686ec4ffa487f3722d369c5de8efd48dfe8ef5fb793398fc621eb58c5de9255ec57fa493f6415dbff8a25f55a0ca957d319952f8de660a744f325eb58c55216322f966fcb9c59fe4d97e9))) else (if i < 9 then (if i < 7 then 0xfa4a44fa40876c4339bde08ea165018514b01ade1c7a8a286925a5f0d72ca6871fb41c1a7e42292b5a46054b61af0c6fc71a36d11b4a88a9c72c674d4ba1ea4f3da30a4b9f3ea30a40bda7a8a52c85fab7687bcd5a06a4a7d1fcc9159a489f39430a92dce54e14b38e5105a90ea5afcda842859aa67817ada1087dcf024a619a1201dd9757f49eea23824abbdc8da8c253ffb5291d33df53850b35a38c74ce465fbe8734fd14a5ce7c5fefcfaa18b3f43d55a052ffabcc2ad43fe9ddd9140568edc95250695a9d591483a201738aa7cda06e5a59fdd3553aadc2eb9bf6a341f1d315a44f328ec8db54c1f75419baf7d515d295457c0a8c02b1b130c989de53055f7da50a1e2f75e0982a18e96d93882811f9803cf62421bd4c83e20f94978e5423fdae9211ffbefe82725f4153bc7d3f41368ea01f5687f8141ab2e81b7d3b8cca3d5f3f6b0678813a0db00396b09c02aa4a4b64151238a644491532291325a20a89b66378d30eea2ad13cda5a6116e8ddad831566816c95709f50a2edb73aa485a9ab44f3def0a69d1285adb0d70ab34e16c8560957b45d9ff24d3b250abf89b6af75b255c2d8175e3590ba4a74ff0a570d5403bd6a207595886145db2acc02bd1985b4576116c85609f34917284332bd6f21dd538664ce03af300f1cc33cdaf6a4575d25ba4fe0b60fbd74c102a9ab441a2b70fb4df716485d25a288df1676 else (if i < 8 then 0x9be894a9210905f5b2f52c601dabbab3b0d50ce85f6c3d3df5a0d5242459ab7f8bf696246751faa65d066ffbb5a069fd8bcd81a42d2f8334c92f83cb9d5acc0a82d5bb96a55f27a952cb46c5a6b9e34d974424421fb580c2367d99de35c3cb3b7a4cf501895b55dae53e1435a8fe6bdb9ad219f17dcf28d498357491cea86ea32fdffb369db78be835f27d0cf5aec419a99128fa3e6841ea3f8ca43e60177a376a46e958633233a81c5bdd4805239a8a264d59fc4db2ec2e23a9bfb8198d2a95adc7ee54fc2d728f5c24cf48d0bdaff5ffb44b8be035728198542c4f72a2f7befa9a338f8b96acef59b3b0f7bb880759a244e4531690c75ea44643a697e9b1f877e42b9308a53598b1f4bb0ab0f8f7f5fead89729f3173b1b75c5d8889edd97889559987ad56f1550b96addf2a90a96bf5fed73769c17a0592c6f5c26e9a862d58baea55092c566ebfc2f1afe3adb2b5dae8172b5343b66a5bf6dd967b5f53aeb59ac75ebf067b3754655dacccca265397fb5aad71d157b93e376c5178f538b528634fb37a8d165012bdd6278fb1e8b1a757aa534b47412bb43bcc8aae7a0b553b218f91f4f7eabc5ab63fefc7642a2f9595ed3d8a867a5bdc7914fba778d589e986e4633b9a069bb04c446ecb523c0723a5446907e658c7cabc50360d144487a279c75681f88eb868e433a2ef2296a97cfb902ba068dbdff5d3147c7ddd2738 else 0xa718b5a4b9b5a6e55b35bf963fd6b5fa820faa7ed45eaf96575df0d4ef50ab5bd5015f818a53bd2ac5a2bd490bda3ff5a57ed182b64b758796918d8213a056a01b0a74ec2c674f33d2c9ede7bd1a16c95d29dc76a36f754676fb9cc0d09e152d6735ebd89bb4aa05ed9ffa50bf67594bdafe370daaf74caa47ad6655af56b4ab4fa359f5aad5bfaf95be67deaefa341a155d3ed5a5f4512a149ff4d34c27f791dc8988e09e152d67356bd89bb4aa05ad63ffd487fa3dcb5ad26ad6b1fd6f1a54ef99548f5ac3aa5ead68579f46b3ea55ab59c7eadfd74a4fa5559146a3a2cb1dda5497d247a9507cd2d7ac63d361f7dc74acd9efe579e9e45e53c09e01dbe406caf45e4a03bd8e22957d36119c168a17cc81e5db303f963fd225fa420cea0d0c580ccf426fc17ea11ff4f76203fc167a330051ae2ed4535ae8fd8b407015aa0c1d84fb9e627a03f6077da0bf779435e89c7a2ae31d87794f657b019794d11bd3dff135fe9e91bd283b9c6e1c53492165f4f6f403fd8e1fd3fe77748d5ecdc8ce5e941daea08c9d21a48c227a4bfa357ec6dfc75f64c7cfce56948de5148489d5f3b20d3794d01bd15ff1297e43fb4fd1277a3582ee216d28a180727823fa2b3ec56f68ff29fa44cfa11a51f603ec406888630858401925ad6a35bc39e42c6a31a948487f490a56d2c3a74409c9a1e127d453d71aea48c3f63590cbf0c62c652d)) else (if i < 10 then 0x1158afda605fccdb1b90befdc1fed70f48df76f716d9706483c59f965781a5d1387dc1095eab5b4be114665d3392cb9d867572a73a23bb7d4e60a8d0b361bba16e3769cf42cf890c6d5bcdde1fc9e5be933b81f7350386f3d6b7bab5ed0d48dcfe60ffeb07246ffb1fac03eb756b5bf5eb77f5b8d533bddc71def3b2cb6d2e38d156bc694d6b9acf8942e396b7b6a5eded5b42eaf603fb5d3f6e0de9dbfe07a4abc7edab17246d55179237629f7a1bd61352ffbec3f471f3b6b04fbd05a3cb81f52fbd97da452efdf4b7dc5a84abb8076b5bdcca96b5b76e690bdbeff5b97eddda16b6fdf7ea5dbd6c59abba36aebfd5d316b6fab06de9dd5a5a4dfe9e8557cd76a76ed18ac3ee59c6b3cbf332cb8dc65dc15773ba2a0f61382f43a18e5f399a4218e05ee18ca8dc69ecce5acf3297df9d09749c745a02b7dfc88e2d35fb6c39d17d02b7df0476bff6d972a2eb4ba92d6351e48e976161ecbb536af4d9b2cf09576f63b73a03b69b79ce5a6602dd7e136878ee8ee7eed56a6ca2ab77d7b2f686edcffa587f87abd9672ba2ab3f4b35f69518ee9a5bcb376c55f36c5e2d7fad9bf5b178d5adca51ccdadbb5aafd41c3d2c3d52c56a9cf0955fba84d47369c6f64c75663abfebfcfdd7146edadda6ff5ab7ed4f6c856c109a48aabd634bf16b57cb3e6d8f2cfba575ff081d5afdaebd612ab0b9efa1d7a75ad3ae02b5491aa5797 else (if i < 11 then 0x79344e2125eea425f9d6c49fe40fed3afb820f167e0aaf37c9675df0d4ef506777a103be02332eeb5565cc494dde9eb4242525f9a1fd673f2729d9ff67dd59af324b2f4b2ba34e48164f494bde9ac4a4252509c9efec2ffb3589494b52b23b1329b71a9672a7969ca51e2c35cba766965dd685a1cb40e7532f8b32b9c3c9a8d3c856a0f7693e817ec319cec6713806a3eec86e1bbbd3e1d4a9c2ea6cec669e01db6dec4e149a91b7233fb27fecef09ecee881bc937249e247f6537d947c663dd182bf2fe1046c6dca913ee23129188644422129164a11179ff8824baef48482af2962423bfb28fec97a423fbafac27eb15a922fbc77abdc337e6ce22cc3bb59284246c197953d2918afccbbeb25f92b0edbfb29eac872d2315a93a12b9d636995bb7ef79194e59f1b0218bcfbafd636e878d51a7af52b70661382f4301eebdbac2191573abb371983b1352b78cf39e97ddc2b2efced783389265f9b02fecfeb9d320b41b1a47b63b21689c88c1c158918604c489f81007926f460ae2473c4826fbc8eeb16f8c0529d655589d8dc4dc69d81e6838dd47364cbbd54756581cc27046c1dc199069344ee19cbbe304bafd6664c75663e7ee3851b07740de82fcc27eb0bf27607002c701e9db5b905fd80ff603b2ffc13ab05e9d45e3047617a46f3e2420f926c489e45fec0efb820f84fd82bc2e248975c153bf43875d611df01582 else 0x45428f506b941a0d963e78379da26da063081bc7976338a36e1536766756da23293475be2939b8e1c88e0fee7864af07fffd77b7b2647b3c33aee6dff3d3ed06cb6f3718b1bfe7d5fc7b4e16da9298bc35f99dfd667f4ff410778798bc35f99dfd667f4f74ce494d62f2f6a42afcd0feb3bf8f073a83337de4cddc5084ab77ebd91b93bfd987fa3ddb43fa42c189ce31796bd233aaf03bfbcd7e4cec91bd993e850405db23a9130ed23d75a26f74a5169ac6c49fe55b13b7823b712be4ffec3afbcd08d5dd47b2676f4cacc2dfec43fddd1e4936f56731796b62157e67bfd98f893db2a7e9b2196c8fa44e98cfa6ddc031cca36b4d9c49be39f127f943bbcfbe3336ebcc1813756ec95b93dfd96ff6f79698d99c683e26be24df9ab893fc9f5d67bf1999f574cd73b9a9d892b635ed8dc9dfec33fb3b70cda69a532730c5fd484d5af236ad2629fc316919953e8591ddbe6dd4a7398ba7471c3e3377ea74b27d4ba47cda91e4b2c3a9f35d4e612cb39fbb30367d8724b3256f4d7e679fd9df4713b5f32d796bf23bfbcc7e4b7666d1048e27305c9337272df99f7d67bf262dd997cedaccca8988c50d795bf233fbc4fede9065773297a52de9494dde9cd42425ffb3cfec0725273569c9fed7245aa74da0f56a431af22cbd3c2f9db92992e55898c99751272ce4a7d37ca6f0a6e45ff617fe9eac9da6f0a6e45ff617fe3e9dcc)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0xdbdff527fe9eb61d27f4c6edeffa137f4fe3356e3149e8ad495042f23bfb5d3f6e45a9c9fee7a4abc7ad59ef49d5a1c444daa74ca2f5a0d4bf6f347ddcbc0ded5326cfe87267bd993e99dac509fd74baeb8420ecc6e86a748ac610f675486a9293b8bd31894a50fe663fd9ef4955921292fd8f09b4de1367bd2935a93a95a258fb344ab51e95faf7ada6ef89b75d0ab54fa334a3cb1d4a4ca67569fa682a343ed3e7649a3e795f0eadd73f4bbbdc59ffb559daf7c9d4aef468babb263d894948dea03425271189db1fed3bfb35894a50421291b8ed7f519cf59a40eb498948dcaa3ea5279408e556edd3279408e546ad37252411a97fdf9050d3d7c4db0e65daa74fa4d1e5eea42289d6a1e99fa9ce589134d3872422719b76229e7a2a0cf5f45d0bbf9da1c2fb8828dc6e4f9facb53a1622c302b73d1d3d565e7eb1b5d5318a9dec35bab7b0d48398588aae810a6bbba8732b9b0efb9c16a0aef05863d53b85367d6afbec705a8a3352dbf2a6db48771c11a0f358a73f7067faf6ec3c84e396b344dd591dc95ad40ab6c07c77e64e87506d0d4b4beddd2d127bc45ab3d46cb084fb44db552199dbaeec4d1f4934fea68379f1b5472c351b2ce15a371a0418fddbaba6a60e96e8fe4d5b5b4635b5d75a535353074b046cb5d4deba2dcfe9be1eb1d46cb084a57cb5f6363d37eddeab354acd064be1bd706a359c12dbb737653b else (if i < 14 then 0xc2ee76590d066c18dd538bfa9cb6e8fed35a97f2423d2d4dd2f6e968311a7ffb2deb16687316d02bebfe16ebbd609fad4deebd67af9499ea4e76856fa25b774274af057b9dcc72a27b2dd8eb643edb13ddeb9809f63ad9392731f318e8355168d624283d798bf24bfbd17e50f63f5a87d6abc9bc666367d69337287fb40fedef83de6da267ebd758a2eb6c9d939abc3df9a1fd673f27fbffac3beb35a99ab61b9cb993b3db9cd4e4edc90fed3ffb39a9c8fe3febce7a4caaa9592bd8eb1b5b276a8a2bd29398c4ecad495372f23bfbc67e4da212948aec7f519cf59a40eb498959d5a7f4a4daa74fa8f5a654a4fe7da9e96be2ed699f3e91469747ebd0f4cf54676ca6afc8349c8136b5691cb31b5b2774c1eefc5a6e8bdda6dcef94db8b4df87ed3b9dd53be1d1b86b0afc26d45de9ac4e42f3a4b17dbac4de8dad7a4274189c99b93ac24256effb3efec17a52b51a94948e2b6ff3991d68b02ad57a52721895bd5ad348572c3f6e914caed5acf4afdfb5ed317c5db4ec5daa7539ed1e52e2527d53a35fd34551aa3e9831292b84dd328efcba5f5fa68699743ebbf3e4bfbde99da2c3dbabc9c92cdc86f4fbbcae98975dc32f77c173bb6429ea6dcbf54282dee3885b116772c8ca5422836a1eb1db74ce7f69ba934b6ed5e95c6a674bd537ae3f677e91326f609b950be09b950feffbf77f2bdfedaa3f9bbbdb913fb4ce88d else 0xee5f7a4589257be9150ac59f780adc5e4e20e7ce1496d85d62e9177a854281f05ea3d8e5e58f5ba7c5bd816e97d7681be8d653c05e03ddaaeef4ecb630e9e9b2a7a973cf37df8cec38b257616cea0471efc2bc89f9c77d717f57dd3e27da26a6306f637e727fdcdf2d6ed646b8fa9537d935ec4ee19ce8bb2c6f617e715fdbdf9392efb52c6f617e715fdbdf9385534a4c61caf236e627f7c7fd1da8b8d6dad284eec4bc8d29cc5f16b425a787716e71e570946d4fd3e0f67d995e863d4d9d2f4c532fc722f72c8c05f7f7c84eff3db2e3e5756a7b4b332ac0a977e9cb1b983fdc07f777c7afbfe7047e6bf3f2f6e507f7bffd3d81ded67579f3f27ffbde7e5df6a5373811b7382bbe252f7579fbf283fbdf7e5ef6ff5bf7d6ab59f1ed7b9da85b5b97b8bc79f9bf7d6fbf2efbefad77ebd5e544dcd67169cb5b97dfdbeff6e3b2ffdd3ab75efd228c1d4adedeb6fcdcfed7df93d99db7b8b4e5adcbefed77fb71d9ff6e9d5baf2e27645bb7e58d4b59c2f277fbdc7e5bcab273eb292ce5528eb6b54dbb97dae06c1fb0e14c635b3d0a60afd13dd06bed1bd9f368a2ebd4fb28747b9af00dd49a1cb4d5daaa44e5cdca7fed5bfb55d97f6bbd5aafa6eda9b589a6a5ef9fe83e2951799bf253fbd37e559a9294fdb7d6abf5aaeaa656866e4f4b13a4ad935295a8bc4d29ca4fed4ffb59894a53925294fdbfd6adf5a834a5ea52)) else (if i < 16 then 0xcfd77659ec36e5fae6ab8c9ea4582e5486a55d3c4e907a172ddbee389ddb6f7a92c596b75d65718ad4bb6834495edecafce6feb79f973de06ebfa513bcad1c77fcfd2528f73408b699094d65ded2c4a63379a9cbafee9ffb99a94d69f25297fd4fcdb99e9974bd355567131a779fa269d7635397faf76da7cf8cb7d97d8a661d5d4ebda8ebe9f4e8d47334a7cf4b5da6d3f9df5aa8618f3df6964d6badcb96b97f3cdf74d73765dcbb14cb85deb06feb7182d61bc629055b7745f746c7e88ac230eeebb2bd7fd28253ee6936b8ae4c67f252973734adc9cc9fee9bfb95894d68f6bf34e67a65d0f5d4d4a5ea6b3ad3eed333ec7a6beadf979dbe32de5ef7e919757479ba8e4e7f4e35c76ffae9b7355ea7f0bdc5d3d9dc95c94c5ddecee4a52d61f9d17d73bf3395694b58f61f5d3fd7eb52752fe6feb79e97b684a55eb945dfb06f2adc6bb90ab7ce6b7b8b9de5c258da256d536d1139b71668398a9decb5c7d9a8135b3c703be8f5afcdf9d8871feb2974fb0ca129d4e7c71aaf1f4ea1f2fdb0a7c66b6bf91cf41aeaf5e787835e1baf1f86ee64ad45e1ac4a0295d616a62b41c94a3eb41a96a2e4b472e64eb724252feec4d372cc3799d3b7e975a2b3bdf2eef68bbdb29c709f700fec46db6fa26b7be5b5572c14140bd7e4ca09d0d6fa056dbfeb2fccf85a28bf4e18fb9857892fbd92e8da92977ea15732e1da93bdcb89 else (if i < 17 then 0x6e51796ac0be8b4bb9ddc5e9762b64b782bd4e160ad9ad60af1f16ec35d672c15e3f0cd96dda0af69a7543762bd872a0f70fb36ed6fdb060b782fd66dd90dd66a5ad60af85dd8cc244f75a68b7f1ea76b7a5017a0f349c09eafd76bbdbd624c0ddf6f36e23f365d766b6e68dcddfeeb3fb7b32bd6ecd1b9bbfdd67f777d69dcc2dbb7a9ad6bc3f64b79065d74e749fad7963f3b7fbecfeee8c1c775b93b7353fbbefecefc6ebe46cb835357963f3b7fbec7e6bf69f5d77d6abb449b2ebd6bcb1f9db7d767f7fec3a2652b7e62435a5795bf3b3fbeb7e6af67f5d57d753539a2a7502ebdc4c9d9b3a4947aa8b6e5d9ad4a87367ded684e667f7d5fdd69466ffd9f5755d9d3b5355f7d3f5face00bd37a25b270a972635a1795bd3999fdd57f75b539afd67d7d7f5d054d57d74bd33f540ef818621dd5cd8eea36b13cec5ab5295bc14ad2ae6985934197bb4cabc99f9cf7d737f4fabdd99a9ccdb991fdd3ff733b3ffe7bab95e556b4bb9ceccdb99cafce8feb9bfc767fb7b9de5dd42f7cdb509dfd6aa54262f6f66fe73dfdcafccfe9bebdf7a5eaab40a7c7357251dbbad4c5eeaf266e63ff7cdfdcaecbfb9feadd7a56af4b6aecab70952715d2a53b43733a5c9cb7fee7bfb75494d66f6bf33de7a5dccf5d0543d4d65d6fd5a465d2f4dfdfbaad3d7c5dbe97e2d838e2e3fd7cde9bfa9de28a59f4e8f17ad2e29d4e3f43873 else 0xcf4f7cf6ff5ff7d7d353edf7f9f5eed4abab58cbfb66a0fc86a18e431dc7179ff6b66e4f5dd2139e373ee5094f77fef0f4fb140fbfdf9ef48467af78fef0f0eb148fb79e9ef284a7ea797ccdba38b7c2b0cbed4ee1ef8b0b63e915e1bdcbed6ecbf5c1cbe1c33f9f1b1f753da6bc2874a36fa0f7949a63316e7d4653ab711b68b9710bdd6f6bbcf6f96da11b68b963f9b8cfe8ea66d466a0fbb1b60ad0adf11a5da1dbe7a415a7383f33b750efd3f46234eed97b348e753bc584c42693e6716166dd3173af8d6c5b599caf6593a8fbdd291dcb26c526dc27daa6495ecb6636e1ea735e4ac7e3047bed4be95036e9daf3629733eb71baa6c717831dbdcb2d65339b30cf9d69752bb1ef4ee950362ee7e1d9cf6bd3c3dedda94e72dc0e15e273f20d4f743c8fd3c95fdfcdf7f1313af73a1562efc219e8b7ea46dbf2e86cea3d4ebede1e48af3def6661c3ef1ab0e399e4b5ab3139d3e9d07c3d8e53c979ffdf232b2f5e5ea776b538a3f216e797f7abfd3d2a09dc16e74dce3fefcbfb3b325e3b91bbd8db04e72dce2fefc7fb3b3cb2dceee0f4e62dce2fefc7fbc1d9ff781d5eafd630c9ae83d39bb738bfbc1fef0767ffe37578bd9ae83a38bd798bf3cbfbf17e70f63f5e87d7abe971c2549b490b4e6fdee2fcf27ebc1f9cfd8fd7e1f5aad596e06e1d9cb738bda9cd2fefc7fbc1e9cd1eaf07ed4ee356c352fe5667e1a581))) else (if i < 21 then (if i < 19 then 0x35bd1965c2bc8ecb5b99dfdceff677c05efb9c6c1b97b732bfb9dfedef89b671792bf39bfbddfe0ed86b9f13c2940aba8ecb5b99dfdceff6f7e57882531b979abd35fbd3b6cfd0fdc2ef967ff7b2133cbaf6357dff71c886bd1964c382bd16ec35eb8e0bba4fe18f0bf61ab261c886819643362c67c886e5ccba71ebaca54ce6c7d3e47e9b79b73549cf766b6378b761f0ebaccdacc91b97bfdb77f6f766645ec7e4adc9efec37fbbbd06ed69d6c1b93f767dd6f164f74df9a9ac4e48dcbdfed3bfb35d97f67bd59af26b5f7ba263179e3f277fbce7e4df6df596fd6abd0cdba9991ea72b52d69db1b93bfd967f65bb2ffcc3a57afb60d71ed1339c5db56b3b7253fb3cff5dbb6ff5cdda9d7aceafb326f774cee042704e59bd39ca63527dbd69ce6f836daac39f9b6cdb7e51fb0e2156d67b1d7ffbf17b7896bdf9ce66431df3f654b9b38dd6dd8deb6fd5c3febef3ea763c37109dbdbb69feb67fd1d68f9c309546bdb5ad2b4b73b616bdadf347cbf4ee3fadd695bd3f63bed6f1abe5ea731eb4dabd6695cbf4ecbeaf5e14fe54e47e5a30657a0e70c5afabad86d66fa9c6efb3de3bbb5d816bb4db97f53e6e9129fe6d88ae55477a7d87cf63521eadd3687c3033da767cf41cb4ce7f69b6edb76af4a6353a2de416bdadb9d1fdfa7fa7bca3c9dd69d373dff3ebdafcbf8e013b2f6141b6ce3539ff4bcf9694f77fe7fbfdf else (if i < 20 then 0x7eff1ae6d249b84f5b97fb6f4dc3f4273f6f80f803f980fcfeec3f20fd5faffe3aad4efb939f3740fc817c407e7f7a529ffd07a4ffebd5b4dcdf3a5dbf7c0d539ff8bcf9f9ff7d7fbf3efbefaff7ebd55fa765cba5f9a94f7c22f3f627327f6400f994ccbf9f9f9eecefbfeeaf570be364de6ffd72ee146ff9c8d42561e579e3539ebf3cfd3ecd53ee47a62709dbdf72dd5b8f4fc26a976a615c58644653bfd6f38c7e684d855d9f3b1d275d148f58c27cffebcc74db6fcaf8fbeb2c5e0b6385b1c6eb2aecd70945eff244ec8dcfdfefebfbe5d97f7dbda857d3381eb1f8bce5f9f5fda25f9f889567fffdf57ebdfada701556d5574e77bda77cc7a73c6f7d7e7fbfdf8fcffef7ebfa7aba4b351d27219c9ff894e7ed4f7d7e40febf9f9f88d567fffff57ebd1a746bbc4e98f3b9bf75bfb2eff5c1a7bbeb139ff2b427266f7eda1393bf3d31f9f7e91ecac4dfaf4f793ad29e98ec754f65f2b72726fe3add4399f4ebe5e9487bea52f523c26fe7b6b33c8d5f5f5e585e1ee777ba3eb2b833a1da3a92bacf6f2dd8ef3773d738e994f6663ea7f1b7fdbccfbea671a4db98500bddbf7db0cf40cb113ea8cf40bf512832b7f73240cbd17d26a7388c7ffe85619eeb9656a116ba365e4377cd328d3b305f5ff8858d5b07e62b74fbde7c6958a2a439fada8d09dd7206fa8d350ce7668c899c1339b5bd59331ab7bd59a2edb46da7 else 0x1baf97dfbebf07f6cd37615bd3bb7f3ca17b97d8d114ebfb77a70f79e3762bd86ba0db901d973332445e93f7af494d92b8ad106f86f80ff986fc3da9bddb0af16688ff906fc8df6913daa410525d42e008d120de0af11bf20bf91162ff0be984f4ea20a41a6e1009e28d107f219f90df20f69f903e48af0a42b66d1009a240bc11a240fc05a2905f0341c86f100562bf81f80b0421bd0662905ebd20ee44f309a240bc0de227e40ff213c4fe0fd205e9d57727d59d4f1005e26d103f217f909f20f67f902e48afbe3ba98e3788045120de08f117f209f90d62ff09e983f4ea05712771bc41248802f14688bf904fc86f10fb4f481fa457d3f982b813e183134481e8cedb20baf37787904fef0cf21b4482e8ce5eeffcdd21a4d33b82f402511da42741e4e18fcf9d809416253d45c904d19df47820e8b1f4e4db209c10f9177209f98350905e99a204c22c1001e24d10ff205f905f20f65f901e48afb2ee77a76b0189178800d19f3741f4e7efcf209ffe11e41788fd15a407d2ab07c49d6ebc400488febc09a23f7f7f06f9f48f20bf40ecaf203d905e3d20ee847a707fa2439ff4e40d10f4494ffee59e04f21dae4f00f9fda14f7ab23f7c9ffccb3d01a43b5c9fd4eb55fa44587e68eef4f44d77967b7ff2a674bbed4bc3a4409b771ae6d7be0f8e93f0bda77ce704a6ce6735ebef75baef9ebcd1f9eb7d68bf277b0d9372)) else (if i < 23 then (if i < 22 then 0x2521f44db5dd53be2be64ef9c6c4dde4ffee36fb46fce810ece1cde9fff8107f4fa5e3fe50b19cde98fccdbed1af5870b6fd37ea1fbd1a7c2561be00bfe194ef8ae5f4c6e46ff68d7ec5f6dfa87ff46a2ac331a9d89b9b9cfe77bfd98f4970b6fd6fd68d7a4ec157aae9a30dbe920011cf4d4c727a4b44c57af815f9ef7e6e2a96533adbfebfebcd7ac5d257aae97ca37cf0955a2541ccb989893fa48f397d257d9d530afd75262d6675bc44bc29e25fe42bf2f7b4531ae74bc49b22fe45be227f4f84c66d88784bc4afc84fe4efd5a9d8ac9dee1a8dfb3a7d8dc20011f79049f90da772fb4d357ed399642d57da0c9b764a8178878898b822fc21df12e18bc89f91abc817fc20911f225e4f442ed2059ffa1daac84da40b7ed5ac43a819931ede10f127f29bfd98ec7fb30ed1aba9c2f441c2cea44484883745fc8b7c457e894867db7f457a22bd5a9dd25712c6df54e302fc6e53be4b44887853c4bfc857e4978874b6fd57a427d2abbf4e5f496806678888c95b227e457e223f44ec7f22bd59af7e51e6a937b80e1131596ef69688fc15f989fc10b1ff89f466bd9a5341d6cdd2dd31c94888b0cdde1251908c8408dbeccf4888888e22df8d38229a312605c9488828db1e22cad6ac7b1037e28848daac23699bb6e9fac2f2b0dd5d0e743cbe20c7b2b619d5969198a4ee27b2a6cdea9544440f74dbf73e43b7ef916e816e else 0xcfe30ff6589d1ef6faa0eff660afd70768bd6a9b0537ebc9ec72ea3ec43add2c3deee1adce6fef43fcfddbb43a4e7fa8ce5b9e5fdfb7f7f7347657e72dcfafefdbfb7b15f2796dba6e695cdee4fcf37eb7bf7f9b96551657273971298970b3b73cc2cd7e4b47dfb75decfdeaecafbd3eaf571382b6dd4d8eb653f7afad4cae6e96a29596ad24312911ea666f5c62a26ef6533add3eeda2f5e3929c9894889a6d7f63d2ad5326ca7a72d257aa0929495ce6a5ab23539747ac593a39d3c06eb846a1cea43c8a946db3f4957422f9cfa7ed62e77fad6e961e8788b744fc8afc44fe9e56a7f909116f89f815f989fcfd1dad76534418a7b9794bc4afc87ff7f7b44d370fcde298bcb9f9dffd667f67e73fad8da8da82383731a998c8664eb9332f16f866f996085744fe8b5c45becce0ddcfcdeb89c8822e93fa1daac87dd76556cdfa93eaf2c037fbb5515ab81907e912cc7b5cb13767ffd337fafbafd3b208694c72d625b29927c28bf915f866f9e6c61591ff22f7dd971934fb31e97add8d5fa9489749fd0e7d779b7599d553375245363bc25ab859d2cb4d6392b38a09377b73f3bffbcd7e4c2ab6ffcdfa53af0a37bbd15add2c65281f9384554cddeccd4dce2af6bffbcd7e4c2a56b3ed7fc59a755a6ca8e7aceac53e9fb0cfa7a756dd6c3acd07edbed1da364b5f497fc473966e569ba5bf839bd56621afa4cca7736d167c) else (if i < 24 then 0x71aab62c509db0ac4d6745ea662e77a70cb19cb65906f0edc6c9bfe754378b9a4de075ce7256b8d9afd5cd126dbff97ebd86ea7b4e753347169092bdcbb659a2f9777939768e132cd61575f486dd73a2f0ab6ed69f3d6d2724b9838653791a5b0d2fcfc26e897564c26b61925b62bf4db1ea6629f6d7b6597ae85d21dc2961218fbd21fb93fed0df838f25d5f184091f7b43f627fda1bfab8f25d380156eb70edf734f6812319cb037647fd21ffa7b854896d0262c84e0636fc842a877fe102a9da43fc47df909ebf4b144d310de84fd433fe1efbf4eaa3b0de14dd83ff413fefeeba43a1f9f8485207cec0dd99ff487fe9eba9fb0561f4be27cc242501f7b43f627fda11fc2eec212a2f658a2f16453cf4691b171470445a03a5f17f5b1b73abfbdefedeff65812a1c57ba23ef6d6e5f7f6a1fddd1e4b14ae4b4fe8b1b73a3de9cedf93e8d8fbfec41bebd2937da9ef39796ba7f95fcf422bd363091c714dc2cdb2a5b7273fb4cff1f774b9dd2dbd3df9a17d8ebf4fdd4ed7ceb7549eeaf424f0cddeba04bed91f928eb71fb28bbe5f9efdd5d7edf56ae09ba5ee435b876c966ebe3a3d499870b3b73cc2cd7e4b47dfb75decfdeaecafbd0ead576528af6e965011cf0ad66bacfd9e67859b65c228918c57a727c2cddef2fcfabebd5f9dfdb7d7a1f56a4dea66091070757aa26ed64370b3b73cea663d0437fb677ba874f47d else 0x21b565c984e338b2e638f9a6cc9de5ff7497be1293ba3a0e115db86121e3bc21fb933ed1df83e3a45c1bf686ec4ffa447f4f176ed81bb2b4d09ff489fe9e3e44b0b6846dc3d4cdd471de905944506255e84ffa44bf61f610696dbbfa1031f93411c1f610b6998d93d6969e4fdb77fd71cf697bd9ee37e5baa76db0b6846f34f63c5c4326328e0f0b7c9c7c4be6caf25fba4a3f89445db899709c2126ec6dd84ff487fefe41b9a6cf603e6139a9e3bc0db3c4aad04ff487fefee6ffb1da66364e5a5b7a3c657d7bd7cd52aeef6d96bbcfb759c2774ab49accbb53c312f6862c58e84ffa447fffd05ae3046b4b9826cc87e51bb260214f162c94bfd24dfa434c58b036a29ec2693ba40fd6f6c137d5754ff946d784bd0dcb2958e827fa433f58dbfea1bf8708d696307e9bbd9bf97c9ba58426cc9df26d9823cb3fe912fd217ef40da6f4e6f47ffc8dbfdf66189429cd02db8e724a377b1396525ae81ffa183fa57a88b4b6dd5a7ee48f39241bfa7a88da2cad2d7d4db9a1b19bf7354c7d8dc6ed3037be1c07e67d8dc280b1a684aec5713f4af36f4e2e2cffa1fbf137b8532c9952a672fb4d752dc06f58696ccac69b2a4938a73761ffd0fff8fbba5902461c693825945281eb8e607b39ce9bd3fff131fe4eb1dc66eb3869067745f610b6998df3765451888858427f4122d202863e753fec4740c718d1f034c4229e1e8236a3))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then 0xa06e96f610b6998d93e84324709bb5a81aa97b2a9e44dbeff887d3367be3d274bc1cf7b68d93b0b571baf62ec3ef43d83889c6dff8c467f776fa1009d74dc3cb71d3f1a6e34dc329b1cb6b72eaf3a60fb167ccdbf610b6998d9356780b37138e9325242ce42102df2cf071de90fd497fe8efc18708d92c649c74d34cd81bb23fe90ffd3d9ddb84bd21fb93fed0df839ba55c274cf810c2cd84e3bc21fb93fed0dfd587503753c74900ca8f2fecf5e8f8b71d8f759b6f2b1c2725346121a34f321f1c27649cb70d8e932eb4646fcafea5aff4f7f1e9dca6ac646fcefea7bff4f7c52acdc1cd52ae4b26dc4c38ce9bb27fe92bfd5ddd4c1d278128de30759ce04304370b8ef396ac22a212fb2b222a31a54fc4ddc6491f22dd2c1d273db126247c08e166c271de86fd447fe2efde561f42dd4c1d27654c95ecea3829df7458426fc97ea53ff1f774e194bd392b595ae87ffa4b7f7f4aee606d09db94a90fa16ea68ef3e6ac64141155e87ffa4b3f65f610696d7b6296f4c02d28c10f7bdb1ec236b371d2dad24769be8b0da75cd36e7bb0b6846fb8964c64339171dc58e09b053e4ebe297367f93fdda5afc4a32e7c08e166c27114488dc1b464229b898ce309816f16f838f9a6cc8d0877e64644fe4f77e92b51a1bb0f21dc4c384ed204372ed99bb27fe92bfd3ddd75c9849b09c779536611f12f7da5bfdb43a89ba9e3a424a5 else (if i < 27 then 0x72fd562a7d08b5b6e02a61fe4d1f22ddcc5e09aed285605c782df7297b53badf74b3e02a216c0f619bbdf610b699bd62b5a5abf4b55289ba613b446445efa5ea21d2cd82ab84f14a2c85d77285f137a5fbbd54ba593a4e7095107e435629d7f752e938c155c2d636b3715edbccc6b1dad2557a5c9ba9856463d2585e9bc586b6494cbaa9277bd557d4da82ab84fb57585bc82adf90d512df676d29ddea2baf8da3bea2d6165c2528adef7e0f719bd538e92bc155c2b61ec25e7963f3a17d3d84bd62b5a5abf47c8d13147598cc8f0b4bc7a9d0d2589e140a9592c6a17d8d1394b4a552d2cd07055d3def2cf73c1ac3f6bbb7e384ac2ce8c26e9cb7c6516b0bae12ee13e65d37daf6a237f05512df606d21ab94eb9742b157d4da82ab84a1f5756cc82a5d37da86f9d7b1f68a5a5b70956011d7666f50acb63d6d6b33ab2d5da527e26f3a87ac52a6eafaa673c82a65de85de4b055709f7efa5ee2182ab09265c858ebf21ab947b177af7e02a61de5dd1366cdf74bed4d5165c254cc4eb21de74766ca5ea21aab67495bebe87b8cdde4bdd43dc66b54a177a6b7bdb779da62e94d6966f9cc2699b8e7d79709a32713bd29688ec94a287a0cd681c7a856aab55327c5ff0d9676f2785d817d03774fb4c2d9fdf780a1baf69149f7d4e636bf99cc6d0fdab0b1505ceb08d758ae59dc7f28613ebb639787cc7d5b8eac6f2ce031d97 else 0x80bd05fb857ed0dff31e6bc00af626aca67fe807fd84056cff87ba50af067d8f5e6fd90538670396c25bb09a7ea11ff40b16b0fd17ea0b3d856ad0f7e8f55f80e678a5c25cc2eccc17ce8e55f8ef9f7b329daf298512de80fd41dfe3d7b4ff1e7da15715e0c3e7f29c42096f4dbfc75ff829ecff4257e82554af00cd9f5328e1ade9f7f80b3f85fd5fe80a3d8512aae12de017b215b2333541b4e0005d149b50bca6efe2d5dd358116cd2e5e3fce725b743d3b2b52af35bdf1d1f2a3f3b3753b4ed83061c36f8cae0b36dbb2e352c353af6f2c353c1b5dbbed5368d7545356559a534245b3ffeeb83947afe8da156a11ba7637ba7677486147af6ea1755b77d322745d0cd7e4eea3e3b75dd30ba76bfa4ecfc7bd4e2d775b3befd8ecceb72c695143d7efecca048cb0d7d952efa9ee3505aa7b755baa7b45d768de0dc5293cb416cd7ed03ed3b7bbd3586ab835b68916cd6eced77b5a65b68b773e2b52c7961d971a4edf68ecb6d9f9b8573b2f475a216ad29a9cd026960a7b0fcb779ee272c053de318077dc822d74889a15a72b692b9860a63d66b9251ad3257acc024b0a2c1366b925d57935b764d7d2586e89c66346cd506e999a8a245da2c728306a86724bd87ed3945a5b70956ffa10c155be6f2a649532ffa6719a4ac709ae12b6f610f6ca1b98dd52f610368ebd62b5a5abf4bdfd92be47ddb09db10cd91bac2d6495)) else (if i < 29 then 0x5fe23e5e293b7e7636a99c479a5356b290bd2d2b59c7fe9231fd25766c1faf945d8ef1ac49333ad86c24f84c7da44f1a2e8ea7cf197b3bf623fda3bfa7a9374c05e1e67fced8dbb11fe91ffd3d4dbde102e1e653a7c67ace8e65ec0dd99ff491fe7e049f72ee58c6de90fd491fe9776cff91fa51afe6cf1dcbd81bb23fe923fd8eed3f523fead54c2dd38c093ef076cc91e59f7491fe11f754e78cbd1dfb91fed1df93e38ebf7fcafdcf197b3bf623fda3bf27c71d7fff94fb21eae878ea41c266b369e69e6f7efe4d383bd6b1ed9c437fb5df6c777e6c147fb7e173b5df194bd8dbb11fe91ffd8cedff511fead5f0e173e978c73296b037647fd247fa1ddb7fa47ed4abb343659787cfe5b963194bd81bb284fd094bfa5418d2efd8fe22f5a35e9d1d2ab369fe9cb08c75ec0d59c7fe8e257d7a6ce8872c61fb9bd48f7ac2aa6e2c2bd2ec721fed8be0c30f65cfced442e9cfbb706acb863fcfc67d7e3f9fbedf3a1e72c3057b13f60f7da1bfa7840bf6fede0ac1a7ef97674fd83a5e355cb03761ffd017fa7b4ab81eb2f3efefc2e9fb9fe35cb03761ffd017fa7b4ab8608207de8439b1fc8beed017e2eec17ac8cebfbfcfb3d3f7a9f3fdd3dd17aca63761ffd017fa05db7fa1eed1ab5bc753e67f7eff74f758cf05abe94dd83ff4857ec1f65fa87bf46a9c53e653cfd59bde3f7f5f30c107de8439b1fc8beed017e21ec4 else (if i < 30 then 0x83bd3dfd405fe2efcfc69e83a5cca796b3d16d6a831b4e6df40cd39e7c2da8fa8d657eb0b762bfd197f8fbc39737b63358fe5cd04f633083bd15fb8dbec4df1f7e36861c2c53abb107a56ca7b19dc1de9655ec67fa4b7fbf11bc6cac3858fe9cb26063c1c1de9655ec67fa4b7fbf119c36960e96a93df5628fde70786051fc9d4fcd7ea7ec6dd9cff497fe5e1c2c7c6a1d37d2d3621fa7ec6dd9cff497fece36969f4fd9dbb29fe92ffd3d6753f6b6ec67fa4b7ff736a753561cec6dd9cff497fe5e8da583d5207c6ae89512b31b63d7ccacc66667ab0bca7cb9e7d979897716f4714f4ad9fb7b29aec666e7f8b43191c09b7f35960ea6c192968d2d077b4bfaaf01af8da58341387f2e296d2c1dec2de91f1dcfced780abb11a0c1dccced415aa4b72d388de94fd4bbfe2ef69dca676e78ce8fd672bca3658ca39a23765ffd2aff87b4e38a23765ffd2aff87bcea62ca2b7653fd35ffafb6c45397f4e59446fcb7ea6bff4f7c556cc995ac6728ec863dafd8e877ff42ac12d4b59c98a83bd31fb9b3ed36fd9fe33f5a55e552ad7608994569e3d58cafcd8b7393b4bf6c2d9b14bffdf617b9ebd529bbd59ed7cc9de94fd4b5fe9ef2ddea47cf85c3a5eb2376521fb97bed2df9fd47a3b97e79065d93de7db9eb1276be52f5769ce27bd33646fc97ea59ff4f79c70c942f6a6ec5ffa4a7f7f529bb3292b59c8de9695ec2f19d3 else 0x6831f59c71cf5a2678e08d993bcbffe9367d21a015332c7796503d1068dd01ada7dbd445564cbdbac196bd314be96ffa02d14a89a9c376c33d3beb31b2af5d668f52eeddf66b8f52ae3b5d468fd2dfceeec79ef794ef94e42a137863e6ccf2674de9729a69ffb2ef1db7e36c99e8813766ee2cffa7dbf445185a4c3ddd3866328137672df367be2c7fa8fbf4c5a3d5322c5f964d9d299dc65867d3ccdeb4b334b3947bb79d66f6a699a597a55cddf69b5e963246b1d559655697a5bfdfdc53a77c77245767d6b337683f8b4a5303943bfdb47fd9f79ece69cede9efd505f08683df574e3bcc9d897f5ec0d5acefea82f10ad9c41f5a774ba69dd4753be7b16b33767ffd317045a3983eac140eba937f56aba69ab47211b0e5acede98fd4d5ff456cf6216d583a205d59f7accaaebbe299a668aab96b49cb5eced59d78216b31fea8bb47a56b6a8c5ccaac7deaa1a54efd954cf5accaa7e2d699599d6a7d22a33acdeb5faf7c5d2f7ccdb4eedea536956ccbde5d0aafa943e4a85e2933e662d9b5e6ea25e66caced925ec2a23b4d4f9f0a9a7fa4e1f3a74fcb0f3e167b3efa1e3b3d9f7d0f1d94e94b53ceb947dcf9e9d6c9c4d273b1fbeb8bd80e0e2d45b6f5b622ee8ede907fa127fcf37d5edb9a0f937361f83bd3dfd405fe2efb33736ffc152392d48e67feea9f3c6b83fd85bb1dfe803fddda4b1ce0793a0725ad04f633f))) else (if i < 34 then (if i < 32 then 0x29e31e3c06695525ceedced97e23e840500edb083782f79c06bf6515c904deaa861cc887f28fb8065f3c5a5501613931074aa61e01b40c8056d135e8ca9545af9e22bfbb3c22edf28c58408207de86bc287f8b4bf105815643585e94453d1868d9022d8b4bd1055f45f46ab1fbe69eb36515bd0135f4477c9168452c20a61e14ada26ed11baa227829e608ea8ced713ff2d9e33ea776779ce3bde3805a77d67366eef9e6e7df764e1f82725360a733e207943acbee39df760bafd8977bf6391ff10ee86de8a7f8c2402ba2e7842b0ae88d58437fd11788564316fdb514b323e69c6d28b55b2dabe80d28627fc417bd15b180987a51da816c5afdfeb73babc51cb1086a97676c07bdc7977d4efde6eefbf477ecd458cfe3b186dd7cd5f9d419506ab75a56c35bd16ff105a25511530f89964577e8d58c2d53b8cfdfe3cefbd429df2dabe1ade8b7f8826f55c4d4c3a265d11d7a0d5507eaf4786ce5b4b4d31a7cff71e5345fe876acc3a7f586ff1db6ddff0ef759436ab77a16b396bd15fd165fa495b38aa07ae05b4fbda95714b396556f11afa8891aba99b23336465ac2db9dbefe6fc27dfe1ebfe965e9a3e5fcfd6cbfe9a3e5fcf5fda063ebb27ae4e972feb3558f4236bce7bfdf3fabf6f8dd33a75f632678e0cd993fcb1fea3e7d21a0d5d4d38fde98fdd094a6ceaa99b26fd6cb784f7fbf3bd271be70cbde98fd4d5f08 else (if i < 33 then 0xcfe8f5be982db2d3d7118b29a48c2a7a1bf6137d9156c38a7aec2da22eb258451deab55267645f645b64e72845962a4b1b04fa2dae582a4b998ffdb22b76035b59bee92ac7bfe92add905696b3ec86375da51b8895656cdfbfec06b6b2f4f5f7becaf69b6e482b4b5f675db76cfbfebd154b6529f3ec8637dd903e225696bec67ef3e3f51ebb6e77966d5fdff411b1b298567a1cdb1fdec42b4bb9be8e4dbcb21488f875ecb2b2f4f85becbeb9e77c59dfca518fbff93a76275636782b63efe9ea36e4e767fcdaf3bb213fbed7aa369cb4b2be36d4066265f97bc7d623b4b293568eeeb5aa47995696bfcf08eff956f9eb5eabda5095e56c3dda6b551bea115a59dbcad80fffcd77fcc3b11bc86ed8bd9d6e487fc7905ace0df3f54d75dd53be63e720f37276f33ea776779c7dce56f72013781bf2a2fc2d2ec5978d1644f7768eefe16d28f54ff105a205d1898f32b6c7bdc1679f9753676c3fbcd3f79c59ffb0b7b3d50df52012782bf2a2fc2df414deb3c7a7807d86a04e87dd1dddc1b3159a6f7f68e8d338fb9c0f7dff974b3143307b787f43cc3961c1036ffe092c6e08e1ede13f449a6e48a0ced99852bb1542bae1ed21f55f7f8874743ceb7e025c1bd04719db40f59b32bfa7bff3dd8f8e73f6fdf7bed8f36cc60ec14da9516aace1d1d858cf0df5502512782b72a4fc33aec5177f8ba287943a364479d967a5419a else 0x6fe52ce5ad5c7a5d7a7e9e6383b492ad5c867d991b39b39737dd5da495f53b13695fccf456fedeb11509ce2e8b89b432f65c633f3c349c8e752c4a2b530f3da763879e1d1b5b5d4c6db5ad5cca167db7aa5e47b7719abff2fad7705ff53a7f77bfb1f3cd77ef59cfcbf94f97767b6cc52c65117b5bf6337d9168b5aca907458ba90bc4624beaf35c949d44e96507ec7b769ffe9e56f745b7b3f3dfd3ec3efd1db194c5f436ec27faa2b71a1653510f8a16511788c522d6b025b5284a14edc8cee90cece8f639e486df946e76bf9cfe6e58486f4c7fc717045a3111f560a0d5d18580c532d4d26e53791db198427a1bf6137dd95b0d0ba9a807458ba80bc4621d6ad56bb675d2ca88ba6badd7e96e1f8a59ca221653486fcb1af6337d9156cb1a1653530f7c8ba98bbe58c35287b4a4f6fbdfeeac45736ca272bbd8ec8ee86c61863ba72fb268abb4db48efd6e7d9e9d0868594d11bd3dff105df8a89a88745aba38bc46219ea45768e2e2de094352cd81dd1b73ba38ade9842fa3bbee05b118b69a98745aba80b7e3122b5e367f4fa8c2a525eb4420b773eac3c57bdf6b9185e6d387d9e3d7b763ab461216554d11bd3dff105df8a89a88745aba38bc46219ea6ac3d15df502165ab8d3e8f97d17a5ba77ded3229f53bef754df6f463f67febd98532cf66ea5ac611955f4c614d2dff1656f452ca6a51e14ada22efb62446ac7)) else (if i < 36 then (if i < 35 then 0x6a987ff8adbe40b4b25635acee729ac5aed25659910f193b491fb2980f997bbeb3f9a6747b35568eacb0e1d349efdc28dd86ecadda6ff5858056520f19e31f5279cdfcd0b5aabd59fbafbe40b4b286d543a275d5c5bf9895cab600ffa0f321ddedd2b2f676ad6acc0f3fd617bd55b5d4577de8d9e556d97631f543fb21ebabe2d1566496868f7ebbbc6b558bda9bb5ffea8b442b6b583d285a575d2016b35253cf862a794e2fa5e2f48cd66e8a66c2598b9ae01f8af656edb7fa826f55edaa8745cbaa8bc462a57caf23fa7617ad4a8d5ad15cb5d77a2d9472e7c795e7a2cdfa83efa3dbe7e2f8fbef3d9d9afba16c59abdadbb51feb8b44ab6b5a3d285a585d2016abda95cacab55e0baddc69f4dcb5aabd59fbafbe48b4b286d50382d655170416b3527b3e78dda6ba2e5bd6aa5e57ededda8ff505dfea9a560f8b16561789c5aed4aad75573d75aadd6e92a77d9b256b5a8bd5dfbb1be48ab6b5a3df02dac2efa6251bb52af35db567bdfbbbb2a3ba7a7e2bb12854e17536eddb5bb679342c16eb9eb35566e7faddcba6b77cf3e9416536e67dd9df4096eca6ea84264c4326a68d467d82e2fc376aee7dae7a44c6e6a35e4eed9b944c55b83b712f5561ac3a9ddd9b3e7fad4b3c96c195b29dbb3127e73566de51cbbf2562ec3efb2916359dfcafab71809cee05f2c63bfb1155f6cf056ce7afca6ccb1ec9c6f4ebfccc500 else 0x6f40fe605f205ac07af2431a3dabf982f4ed0dc81fec0b442b20c27a48b48275f12f064c4d8fb3ad82f4ed0dc81fec0b442b20c27a48b48275f12f064ca53c34c03fe87c485fc77c783f8c7c2848dfde80fcc1be20d00a88b01e0cb48275216031602ae51f525d17a46f6f40fe605f245a0111d683a215ac0bc462c054c53f0cfe214de16ee8eddb0fec8bdea2e86a68ea87f643d61344e9100d8aa3852e5bd2a67f8d70ea59b79d8db0bb232cbc76f757365d96b6d24b0f9d6c395ca7955b77bb7be8bd575ab9fd750bc3b87d183fbbeb6e91879a68b12b6a4973f710167aedf3f4acbb8770cece3629969b5a499b8db0f07a3ac2c2ebd9d908cff6953b9398ca6f65ec1cefc6f368b767cfb17fef0fe393d932b652b6c7cbf89be3c3e772fc5da6e6d87c8b91c119fc8b65ec37bce28be5785f3d1eefd65ecfb752eefde1cdab78ca5bf9a63fbc8a2f66d3caf1bef6874cd97e016fa5bbc753decaa5f74bcfcf73789056b295cb7197b68bb4b29e6df3d774ac632b3238bb2c26d2cad873fff1d843c7d3b18e4569b9b432b53f0c3da7631d1b5e5d4c6db5ad1c8ff0613b9ebff2facdd817fb356cc759ff217f77bfff7ef221ebbb96868fadacbd5dfbb1be40b4aefaf39c1ae443d62fade255cb3c3a4eb7fde66ca5dbadb172147bf42a4e5bbdebf3325bb5cc3ddd1a2b4757d8f4b715f69b31be9bfe21ffcd6cb9d5b5b7) else (if i < 37 then 0xb398fa4118780be6cdf277ba425ff216462f8696cec6869617692a8d1ad1231aac66c2d0e962f45adb9a16906c5adb9af6d087b2edaf33e9bcaf998b29c7dd7cecf7a149e78bdbca3030b4843beeae1dcc0d2c5b0d2da4026068d45243e3e2fac157ca5be9eb659056b295ff322b5fb7e5ff7b6ae59e6fcafc8be03d176f03ff62e9fbd7f3adcbb7d2e38e2dd9fcb3f6759bcb6222ad9356feb11d5aee29f36fcaf8bb2f2bbe58fafe4db9776c2ff85ba9eee5fcdab4625ae9f1375f9b56fafa652e9645749f8e7df7657531b5d5b6f2cf88faec6bba6f6f0bbe5886f486edcffa82d1cae8e9f16fab0edbf83763be3eff5d3573b1a3619fabce57f00d97762bf8c542ca4cb72d5b973b7ff48a62d319efbebd016123fd348b05d3bb7cd0ba61e516587656cd851dc2773ce97569b755afa3db67e9d6bae346e7d7b7cfdef65566b1b6ad8be59e6fcaf65d4eb94e148b6297d35ceff101e95bdbde82fcc2bef05bc17a00739bcb9d1e6786d6b7b639437b03f207fbe26f01eba5dd56e55a37434b777bd0b6b76f14e90756f6b6fac15d9bcb9d555345d15649968e7bbc696fdb7eae2f04b4a87a9c510f8df20fe9eba6bd6dfbb9be40b4a83a4868201fb27e49910f7ea0dbb476d32533ce7ee85b436fd37eaa2f12ada601eb41d1a2ea02b11885eaf2c13fe4e79567fad0b4f10eada17c13c5527c1ffa7779ef397dc80dad6f else 0xf1756ff45e3996b8d335efd0c7bf7545e546afcf7f6bdca143c7680856cea3fb756f74dc6858e24ed7bc43878e232118b2e5caedc38695f3688af9678e36e322fe30ff3c55fdf91bcdfb5e349e4c31ffbcbd501d2a63c45f851e4da4b1117fcbf19631ffbc9d86792e8442611e9a78a32f766cb9f7954bd43f97a3fea1adc7e3e57be5c546fdf338fc03d9810cd9085f4d9f2833aaad6f698b594f2d05d014a0db2832aa2ca102347da21445a21725461d5a3040bf29e3efe55be971ecb7de66b6985656fda9e7f3dd7974f9567a3e76becf472d1f52b60231c8fb3e6a07693fc4b4d2f3554f3e8817e3fc6cef9e327ef7f4f8b72fdbe6a8c75d661388d95239ffb63c4a19bfef2031adf478d53be6b375fe437eebd07e1eed28b3d53caa19a4e6438efeeac5f6ce7fc86ffdc1b1a33f8f6a06a9f990e369905ff7fc79ff19a4e6c3492b67bdda67ffa1f5567ebacffe83016990b97ebbcffe437e7c377994f8879356c64eec7957674b1fa583a41fda56565df0a9119d462b4a144580a6cc6840a9d1066aac4360a0a936f5037d96cec6861620da0a8616f0e9ea2d3a08addd252d4a88992f7db18ede82fd425fc0a185d17338ded15bb05fe80b012d8c9e1380d9d00204bf98c887b7a31fe30b442bd091a12143cb4f95e72a8c420b10a39fbe7f561df39f72e6df73cab75b016f473fc617005a819ebe7effac7ad6b375a4)))) else (if i < 44 then (if i < 41 then (if i < 39 then 0xf7968dffeb467383b27b4bc37a949cd546679347fe7a22d8f2945ab4a8f00525871ca6953f7f540abd52ed82ff512ae8fe319e0ff114389ee7b1f56bf75e9d57c7d5d674351afffd7329d5f42ef73db50b1e2f4ddfdf3f8f322d0dfce71acff7d26ecf8b56a6c62811dac4dde487fd638ef7e97868a4d4d0441cff68e2b1792e99490eee90f24c8ef8c3fcf369d4813a784c995cc4f3691e63fe5107eae0a93371d669126e3a30de7222fe04d8db8fd06f1e7334c9c39df13e1e858df7e6e00e7911cf53cc3fbac4f3cd54d43f0e4d84127987f10ab944d2df6863541a9586c255489519117f4e64593aaf4eaf76025347f0172557c7d575352aa7451cfbfaf7fb27e3cacaeffbc960e5bdcb21fc1def3a5c876a0eee40c5a67d0a6657aa4cc2549a91ed237fec98dcf18f5b6078d5146379c49f1b2b1675228e8d8ce7d35e2ee35565d43fa726e5d5f8bf6244b861e0b8894151ffbcd977f5305d0d8ce69257d119caae1c67f04c855dbae353b4d33ef2274bf1a378e1cb218721f81c107f987f8ef1aa86955b24943ac643f32e0c7db15d8ec22e47a1987f19738c87e67da9ea36b6633c34ee7be5166d57fd565e7d5f755c798dedc15038b6c71ea350d1788e0c6d8bc6434972cc3f5f72642e578e9db4cf79b13df5254f51a8af2834366c8fa2a2f1dc182a1fba8d2d1a0f1ded31ff5cf47b2d4a57ddce79caa9e7759ed1 else (if i < 40 then 0x4b6b5b623ae2f4ebb6b0d46caa272d2145a94a0e39d45307eaf05e356f655293430e537ac49f33b9655a32f4eb36579334179685c98850c9117f9ea426574dd3a8037568d64bc3a5af4bdb94a9c29793bc94252639e4305d935007eaf0fefead8529eb3d2f3525c921876769c49f53eb0c75a00ec9faeb5f4812e62c8df86b0a75a00e55aaf025252b35c92187d1dfbfbde7452d2739e4302d5a9ff83e29f54e6618b9c624a4aaf99794848dba3060048efb666fd0bc08b7b876690b34bdf0f5a527e6e23f7fe56e1a17a5bee7250c5c7ca552d15432954c5c3c5f61ff8ab9fc9ab0695ff38d5ced52bfecbee62561e5d2f5091bef64a4b152d99dcaba8a75b00ef545f93d7fdea532e0f4dea57efaaf2f094b977634ed28536ff191bfac08b194766948b5b4f045655df6f347d5b0bbe07f1e7bbaae97bb944c1aa71dd20ef5e92ef0df3b4bb9f4dbf3aa6559e38d3a951cdca18a883fcc3f5f2fe2f98af947d178ec59a276edd32e1c9a4b60bcd91cdc4119117f2ec6575ac5ad24a3af987f9c5b99a2f0ea5842421da883c717f13cc6fc4b9aa75ea524da3a25c3cd26d12bcde2b13a7a4ca5796a4df5335e851c1d4ac75c2e39b8433ac6c4e8de883fe7724edff3f26a7373f5ebdfef9fcc97cba2feede498a6f6b6b8d2f245f978d5a78c63e48f896b3bfe710b0c6f77635913099722fe1c0a4dd22ded5c0c0eeb6f5899 else 0xf7d9efd5e370e079ec1aaf239e3a959064eb550c379b44af158bc7e8e8713de26935d5cb38157174680d73b7d4a5738c89cdbd81ff7c4b39fd7a3539bb7a39de773c991f97158eb78b633adcdbe246cb07e5d3e25597028edd7fec5b5b341e771ae1ed1935f19602fff9938a845bdab738d6b132df2d8bb8e5d3daa0ecded1b00e2567b3d1d8e4dd7f11936bf93a045ad4e7f5a42569e5ebbf1aa55aa176018057a7a0fbe3e079da1f3ccf5febd6eebd3aafaea6abd1f86b3c8f424def72df4fbbc26de17c9abec67328d2d2b0f1d283e7fb6877f30f5af93c78e39911f56f7c0ec6cbbac4cfe2a25f87a485e0c5833a65f35c32934a2cc5991cf56f305ee2e9f71ecd7bf5b832f1049ec783f1f0f47b45f38e3dadea1509379da87f92f4aed43ce62a92875783f7f168c8d213789e0ec6ab4a3cdf4cad8cc7a58554215cbcdbae1066f477da583d82c2755b751951ff94a5f3eaf4eaba1a955f228eed8cf71a4fc69395dff78560e5bdcb3f181ecdbdaf166c8a5cd28e0c6603def8633cfe63c6e478f1b87408af9a522c8ffa372cea421c9b1c3c97f672192756ae8ce7cda4bc8a86c5d3c0a095f1bcd9773597aeaea2a9e41c1c84e729acef9d78fc274bf1a3789a17d2107c48e907389743d24ad293a80425637f5b1ad295943d7ce14b58cd6212b5d8c4252239e4b0f7bca6a526301519eac297b090f42d3329c92187aa)) else (if i < 42 then 0x094231f239feb882fd429f81e1ede9c2dc0ff3c2a7dc737f3aefb982fd42df395ec1f6348627d49de3550b7fe9e6b98225ec4f98d097fd8b58c1f6e678455df6aff057b0ea62cf87e08bef426d0247ca152c612189584b3dc9d85f96be65256542dfe715ac662d895a69da929090f6d8bfa435a52e1111ea3eaf601d0959644a1252d58535ad2f1971fa755a576a36d413d6b6a04425a4faff4dcc1b9aa454a4213df09f2fb9685222f4eb349f5230179679a9884cc981ff1c4943ee94a485c4ac77864a1f97a625537d5e4b1a13969884345d913892fffd8eb71696acc7fe3525241589591af8cfa9552624647d395e4712462c0dfc179890aa549fd792aa442da4d1ef787bec5f436a529198452b31df17a5de9770912b4cdbaa9ef18a92b0d19c2411380e99bb411b23dae2caa52c457a9f979988a58b7fff6376d33828f5b17f2d39175f97aa990a2518ca7ef07c658e77bce5d7844d3b1a72ac5caa9a7194ba5b9926277aefabaf49f138312145eb7569f7a53595bd3e28bffb9f7369cc3abd04f07c69e8f69cdecda8a34cbbc577ff554580a5954bdf38d23eaf256ad9f7bf3a25dd05029ec79e52eb6f9d92c69f7dc7f5e72e78bc37166ae937f68f232bc4f0467d4a5d2246e03fd778be8603cf57d778d58cc78ea521d67ee5c2a5b79c076fb62e2523f09f7ff1b552f12ac8e8ab6b3cceab085178f52b0533f0fcbd else (if i < 43 then 0x7a733cf078440ccfe50f0fcfe5440c6f5dc4d3f6ce6eb334783c3fc2dd26af3391c668fd8ce171313c43c33e4b83c7e3baab9de16a1086f732233255f6af235c73bc7d20787b73bcaa2fc9d10f86e7fb6677ff8c071b2f3d78be67769145eb91ddf77ffd3272e7eab8baaa8c25f995a5fffa7375325c8d4c7f8c9c7fc6e29dc5dee13d1fdef326960f9faae051eef9b8f73cfaf6bc3bc43e55eb44ae6629c948d49af63b7d9f57919684a42151abd91efb1791a819eb3eaf2415895acdaaaea423941ab35f8f506acb7a4a9a56b3faf75da607fe7324949ab25f8f38b56204fe732311a1d49275647a4aed98eaf33212b5a6d56c9a1e79bfe35d6ac87aecdfb134f09f0fa9cd8cf5e578512b9606feabcd88a93e2f6aa38b3d5fec791a065fec7902061ff5bcb9f29e4fae824f1ede27477bb35c54efd87e4a9ee8def34ee85c2adb43be9fc7a5ec5ffa0c0c6f2f86838905070b5e4ae3984b9937cbdfe92e7d0686b7ab9792c8a52c64ffd2078db7d71793604bcc06b34b4794a913e332f60fff85fe9ae38d2f1ec194180d46978a2f6168fff8e312f60f7dd0787be7af0afb36ddf8e779302e6419fb3396f465fff6d8bfa3ecc8a3c15c9e50b422dfe38f8bd85ff49de3652c62fb02c33beaa0f1aa82f1c2bfa84d3794fe3c5fe21286d6f7fce7c8eff9d097fd8b58c2f6e678455df6af3af2107fc2fbe2638eb71ce10fb5 else 0xf06867d8e966315c4338ccab6b15aece3966e4203c8527286b7331694949fe66df395e4cf63486d7ac3bc7ab2a667065f089e6b992c4449db7e457f69de395a4267b1ac353d69de301dc6d49aace7eb35e4f9794e4cc5a65f089c2b998b4242525f99b7dd9bf98eccdf19a75d9bf98a4a4da2cded76606dfed795a068fad8c9c369672e922c9c65ceeb588cf137d7bdbc88b2cdd937d7325e9c8afec3bc72bc99ec6f09475e77825a92a8b1ad93c91b198ab485062d291dfd897fd6b49517252928aeccdf152c2accbfef5a42515a93a949a48fbb449b41e948ed4bf6f343d783c7702edd326cb081ecf99a4e45977a66fa6cafec5a422d3b4c9fbc1f09cf5cf78cdd2b0f198f50486b72c0d1b4f99caf9370a740cc8e0c7b08da113aa5a2e6a298949469c5a557ae245f2af88daa1eacbfe95a42c5de948d49ac67993b684a5254ecda7e5de1c2f27e0f1ae1467575997fdab49504a12b5a67151298a17716a3e2dabaea429d7cab5b23b176ed4f6eb94cbd5d7dcd5dec58b58e3b25e959474e5ffb3b27b162f92f56de976e3e2ed56a47dc5dddade3637f92da2ed5ad383c7f32bb748bde2559c9a4fab4667bf4ea9c93382c7732639a1d4b88a542b52ef549c9a4fcb466c3d18ea6b586afa5b84ab87c666aaec5f4ca2d634ae22ffdb1cefcede3d89da3e10bcbd395e45aadec4a9f9b49c96ae539262edfe313cdf57bbd4))) else (if i < 47 then (if i < 45 then 0xff791a767d9dbe8e51a7fabccc542631d3cad874ac47574ee5a87c7ad91d7e6eed6652b8a76e2685a3b184c339d81c3c2a07c78ef6961cd9dbaacb63fbfed371e41497f5fcb740c7df7eebf0be38dc3a30be061a2e46e0525f5b1adcd0e6c5973e7fc225978e9266123be1baf3d076faa2b96f64e19c3772e93ecd245d2476c2d8a97149a370c9baa55cbab751a2118573949a711bdba7453fa3cff74aad46a94c6a91e8d8e9efa0240ae5a893e4a2135d73109e66e2f0149ecc8d70e5b4914be1c9bca272eeeb36593897aee928293c61cc252a873107cc241b5938a766925c3093f089c2b9a6db3493149e30e5767b8e8d6cca2db796495e230ae79c49355d6b94ca245378aa067d68baaacdc1002f7def945a7472092ce7929b4ef3c9d4c855a75378724255bbf89c89bf69ee35f07bdadf2f6f5a6db9a855252a7fd597fdeb4a569ab23bb5842d2fe5a3cb6bad4f49d6e0af96f769d4d069692bda42385c43389c2f9f3fe1c6a7b789d3bd46418e373e76c2b437a7ae55b83a1f5f8dacb4344de5def3d0e87c5c4f7e685f8de1f5643f8df0a0750686571d9fc06bae273fb4ef1caf27fb02c383d641e3f5a40a2d3ed1b3b4f8bc88e7d9369a2b4a4f72f24bfbcef18ab2a7313c69dd395e15a0cdfd6cee8c281ce9b5da8e7235e9494e7e675ff6af2645d99be339ebb27f45e9494daad2a280dd02fd66d1e0d0e23def67 else (if i < 46 then 0x0edc7b4ca26b2e5138574d8f594e4e1873706edfd8313e5ff6341f113e3807e7cb73fac6e7297439fad3d8f7c855eadf7317534dd7faa68ef17999f7dc1d6e6f9dc9e97a6db5856ba037fffce3e6914be1090c73699a28bca7a9cf5378c277f1f918ae39c9f1392e277f61077a1f34de0ee73e9f871686e36127979ae6242738bf6edff3b42e45d761778bb6c3ee3635d34b7ab0cf51ecbcf2eb9fcfe5c1c7c326ba4d4ec3db7330c00bce329cbe77fae6cb7b8e1c6f7934c57b7b9ac29d4df2323639782aba9ecef029fc1d47f94e13f8ed7c5c6efe779f81e1ed09bce672f3bffba0f172b3bf8b267217179f8be172531b77e36df2177678f79de3e586f337b92f303c108607efbeeba0f16a535dba9b0bc3edb0938b4d6dfe765ff6af36b1d981c6a26b77e976dd6ab8ac932775f04f93d3e456385f3e6fa2cabd4d9ceeb509ba1ef579c2b73ae71258ce799a5c72919dc2f97282b37696b1bfe189fce66af23bfb6a0caf26fb6984e7ac3330bc6a02afb99afccebe73bc9aec0b0ccf59078d575d4e34a54d5038d798d2fce4beec5f63525399bd391eb92efb979aca34a6ca4e45d7eba256b7f6d41d6e6e9d4c0e9d1e17bfcf957189c94d69325399c6fce3becfab4d6a5a9399ca24668ffd8b4d66dc759f579bcc54a63189a95637c16e767fb38e544d3543cbbcebb9694c3dbcfbbed303fff99a3ac6dda76adc4c3b02 else 0x4835cc9508751e227e45be73bc12b1a7313c45ba73bc6a887022f04488b45c87281121e247e4cbfe7588bd391e225df6af4354df078ac013c9ca3d22d8e9fe1082b77cbafeb8e7877fde4538ee6d2fc45e0be1f0149e40ed0df41aa7ef39974de1aa1ff73c85bbf10443da5c85c810bf21df395e85d8d3189e21dd395e85a806dc43e636645e08dd389c731d224340788588107f8540e4cbfe85880eb137c74ba4cbfec1798588105544fe21bd3e42ecf67c7c32041e5d08399d0ce64252211a448170244e081f84072207f96a87645ff62f24198273417488dc9be381c71be426ebb27f09a2279c0bc29f64d522d911e1215f589921bd103d6c7d6d0ca37b1302f7f5b2f3293c855f767e10787fe26d6c41c89fd7f06e3fafe10da4f535eedf2f0f0d7b18b984f42440d4273efc7e7d867d9f979000d19e3df66f58f7793da94f7cda5395eb7bfe308a753e991068f1e361eb4f02c9a67f700784af12ee7e249039000243f81fd91fbcef29dec3783fb2eb89edabd42d3f74786ff7611726591feb45d5b7a7b075b8c9cd8bafd271375cfa4d7acc72f238c23d47dfd831564cf1dff2afb3bed979683b7ddc9e16b31c9d30763a5cb2722e394bc7beb1633c5d6647b40e9e9ad6ec954e7d53c7543177b78e4e4e7fc33947db64ece4e03c99f735fb3de7e03cfdc6e789b61c9ca7dff87c399a1ee1ca256befb93a27995754ee)) else (if i < 49 then (if i < 48 then 0x0328e93dd936ecfc9ec2d37d737dc23f91bf4c07503e41f0fa04e7a1c8fde6e1413d3c512e289d20787d82f34f6475b7e7a39d7ce71328f0e4fac40fca778ed727f63486074a778ed727aabb3d4fa0c053c6b93ef183f265fffa44a3481485626f8e074a97fd4b147da29aae4f4adc43e1fb340adc41e19210051d0af60d030a39dd09ec74b83e1128f2449cf04f3828dc13ce89fcd50ea07cd9bf42d127ea4492e05c14fe09ef844b22f7e678e0f146b9a274d9bf3e912738ff847b22ab0f2575498c7e3c8102774978277e9d3e815f761afe95fb3ed5c7a5ef932770974427e474dfb13921da06a55a50b9e76393f69aa456b78d893ce97cd2f9980f86e392f694a49e641f09b920119a2ad124fe2a11c9f77941a24b448924b1c7fe45d27d5e97c81255224a04896ae9df338967261993a868b7a2ddc225b0bc375cbee55cc227eeb9d3ed9d12354c68dce196ac5d128b3d7fa1ce6f08a74ae02e89875242f648a0f2f0b1bf9d04cdca5f7e49f68589849ce0d2b621d918f6755f0cc9da84c07d101086b0c37ded47e629168572a9fcf3f1c841b8c3c747276cb954fe795fc7eff63c9ac2b146cee19fafcaf814fad0e4b4236db8867038e76ac4efc8078db7c3b9cfc337420873352246fc29d491785f6337826684bee762448bf8a111f8196963272f4274bf72ef9329f2e64ac4afc827085e89d86f1e9e229d2078d544 else 0x277274e4f404ec5fb8ce24e4675c287fb503ba2ffbd799845205e79d70215745ee9ff160e37972d175cebfaa9f99fe7c9a80fb998468277e9d5681db2f9e862aed5389631a8f4f171b9d1c18b9be85a633e92f7f67807d9f179aa284274e0467f7309fef5b72bab43056c22ebf5f42e3ca2e2dee782e1d47453a47b1b17f1e2595ecd1b5e92f354c67a2843b3cdffa7e71f9cbd1d6638fc723e73b7d02dd6e9f1d93c67dfee9cf619be6dd0e5e7c5e0a8e96c2f7a3e333dd13507dcfb95a8af1d1095b2e77e036cab9e8dcd574afa5182dfdfbf8ebdff85f274787bcf47dfa1bae13c2b9045e73cb293c51796e5c1997c909e3bf061a0ed5f79cc2e1207c397578c2d64f41f1a0706e799e427dbfdb73ca0615724de79b869b869b6eabcb690a75b89bc21d7e9d4e8127a74d690fdf9eecfb1e57297e53be73bc4c5129f60586774a078d57356db84dc97b3ed196ab14bf295ff62f53548afd33de299df32f53748aea29f16e8ae04ba8c04f8137053bf9e5a5f28452d2f7a56d31dcc47b2ef71c29f4b6707ef7b9ef53f82884ef84bee77b74ca379728fe513e03c3db41a184737de237287313eff9afa3138cedbd08d727203c51fca07cd9bf3eb137c703a5cbfe358a46514d148dc23f410abcb7a390d3a2c4b9dc9fe37b0a8f9dfcfb846f6f3b78e7f7347e8f3c2e51148a7f94ef1c2f51ec0b0c6f940e1aaf2aa2ccd38d) else (if i < 50 then 0x07fde382bfa45c3d0bf5e2c2779f4f077f49a8e49dd0f79c4bced7d713f928e19ccfa7b3522b119da0ad7d8f2b4b78d2a1a8487e6d9ff3af35e92f65d97ded73f40f9b4f3ffdc72e9dfe92a613ad8d9c1e77375c6bca4243e16b3c4b0d45fe6a07769ff36fcf935b777b9dc2b5e9ed174b27b3912b4a58b2522842f24fdcf39ae7edfa147edb747e69e975e30c2d8a3b62dac33c5b3e1de6c71adbf3f2e363aec55737f5cba5939c1c9d9b90e7f1e46ca6baf8fc0854dff3c69f87e17eedf284796e5fced32369dbe5507dcfd3e75cb26579ba0685239daab1c308778bd973a453e0568df7d1b0ecf5c8e8c73353fcdae5e96f2e81d7dcb7154fa544a27257e2613809fd36619e73f972ba8c5c24dff364f3d40a0ae78086d138baaea664fa5b97ffdae5e92f6964ed8e7061773cd9760fbbd3b45d49919ce87bf8ee7131f99b7dd078bba7c989b65c4cfe669ff32f267162f775b3a83bfcba922236ca8b9d9cc02c7e1fe74bd2d6e5df563c6626cf7bce846b49597e665ff62f5584a572a225fb67bc553ae75f59c2d2926a42d76a4be7dd707778b675fa8bcb3f4dce8c9c1e4fd71ff71ce8354edff3969485037afd71cf83bfa48c291617ce8d7edc7397077f49d876291e47df2f0fc6f73c1e9b6bfe92120ae75c675a45f0971fdd97fd4b15ad22cd89ceec9ff1d29c58a573fea58aea59c97f3c5d8af42af2f497d82ebf else 0xa19cf3796988d1dda7bfb4857b33090e334118cf8a5cc33997509a49fa4b9a4e3a4cf20476faca9526adde73154a71a2d35d23e62b947369fe32090e9330ee4328152eb9a3e16f37a83c61cb55a79a7693a6930ee3656247a7c795090a43b9f06ae41d47612ea1dc632ea1e4a89af7976ae498bf2457bd6ede5fa213b69cfacb330287098f5cc339e77b8ae3da44a59afe920e83c2b1bd4c747a5abf70a974ec4eb83593349de8842be7506ee4926e816731e76b8777a67a9944c776687abcd271279ccfa3d378cf4589e8343e5bdd09e7f0d644a71b47638fa3a9c7a19c4bb5be532e3a958e7d0ee7ebb59be030b1bd4c74c2954b54ee95e0d27870182f139d402fbe4c50399d0396a45c9b49ca956bbb4919c339e77387b68aea6572dda4c32407efbd4c749a18cc35a49ac22d13ebc686b14cac9b98c634e625d6a1f727374772e43867f8c43de77c4ccab87ff955c20ead4caa9bfaa5d2b96192ddb81b4f4e8e7e686c3ffdfcb7e4d0f9adfbdce7698cbe7dedf0d8f81ca9b6b8af7d8ebedbe75ebccefb189fa750873f1a968b4e2ed93c8582c225b632f5e3bd9d7693fe129dfe7edf65cf4dbce769dcb1e1d340c7b95cfc9e9bf23daf59a253b6d6115cca3587d3f7fae35e5fa384731ff7ba5aa97da2138eda1993719f906b38e7aa84af15c96fc9e7fc4bbb497fd9ab84a5937693fe92a6131ddb1272fa5b6ae2d536)))))) else (if i < 76 then (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then 0x3af62fde267b9b1c1bcead52e76327c7a63a9fec4c80e554c7a5c0e72bf0ded77064988f9dfcb6dfbdb7b1631f2d8779ff02f3dec676656e1ce86da566ea129b9a494cecc0509d7f7d0eee110ea7716f8795def2b193a5a1df57bd7021c38454e68c6e1a1c861bf6b2cc441965cbadbdbc9904870956868c301f3591c7adbdbc99bcdd042b73208cfb112ecd24ed264d271d26ad2c7d9f83efef716e37c261849525f77613324c4865e9c6b9b49be030c1ca52eebd097799048709569630cf552669376a65ea86e4f452706937e92fe9306965c9e96b65f2f260fb5e513c09b76672dd042b4b18e7e89df717b5b21479dcd1f03593f797379de4842de76e7e9ffe92a6930e9356969c1e573adcdea623ac4c1a699e47e12e9de030c1ca9213eeb9eb451d46ad4cdd902c8d9c63db74849555116d533130bee7d4b8fcecd7cb65920e9356969c1e7f79853fb8f7381ac3154d0b7f68ea71d8a6791ec5bf706b37e930c1ca9213ae993fb44df3b8dfa7c3042b4b4e9016dfe31c7bddb895f9bce4829511fed2dd73fbda4d5a19c84b19e788cfb1d7cb759356969c0ebb97a28489ccecd54b6552ddd42f954e0d7395e52626c979edc3d6d7971dbfabc3d5d4e148c77ded8280b143fdeed4d72fd7b8f30e65ecbcaf1dee73ce76c91cd0984bae2e4916e62436d19479ceeed1d4df70129b689ea3a448a9864dae2ea9a4a85d2436 else (if i < 53 then 0x3f509ce32d7ac3a5bae12fbfe5a22272e1078a73bca2711e2dabf5fec0f97829f8257295894ad17ea0c8fe45a5682933d75d9e5c2d5d0c0fef7326055f8a8fef5c1ed2c3792aaf090bff69aad0e56ce7f97329fb814210bca59edf7229fb81e21c6fa967b61cce73590dad5c5a99155699fc75b6f7b7e5d2c22a931fabb16cafad63a9322aac32f97bfbb4e33dff6df35c988cd7966b4dd17ea038c78b0abb5e2d2d859d4b7a6f9fb628dd2b93ffe652f603458de1456ca99f4678459d81e15573a65cd17ea038c74b59c4a47a1ac35beacef12246cb548ba295c9a13417b1da14ed070a4dbc94f5a63509a3658afa40f022b6d469e2c52665b44cd5db4405deaf54dcf5dad4bfbb3b3d46f07c4dbb5fa9a0223946f03c5ac4d8f56a7a2995265ed1a2325dd7bcbf0e8f5def059e541a1a784bfdd4e115a5a18137a44ac41bad4c7ecb15ad39b149d80f14d9bfd644a737298b5865a47a73bca2b1ebb27fc5694dc42a53f539b5a9f76b1b7abd39f5ef4b4f0f1ecfdfc8fbb58d14c1e3399ba2c1ebeef4ed54d9bfd8448c9649d8746df37e303c77fd335ebb346c3c763d81e149a561e32da99c7fa3705e045f9974afd8a1359745089e328a6cfa947c7428611cd9c9d7108d16318bece42b1a2d2ad84376f255d4d2ec1ca2a12914caa641c40eec15859393513876320a7bbb8e708ded6d75d88c9d0774716f69976497c7a6 else 0xafbc8525e7ffadca7361f488ef4942f9799ce985854f6e59189ca7bae78a85c17972faea5ca0bc1ef350a6b9a6e58ec2ef95dd72b157acb03497f08f8d7ef39f2873c1c2b228d16df1954be5bd5c53215f97b9e472942bbef22ccc96a9c7e5a24473f56d61c92d7ba9660d0f9fef2b5c351ace7394abfe6aafac85c1390bcfe56e9dcbc20b8b8b0bf7f61e9da37bce78cf6f77169bcbfe56792eecfd8f8b8ee0177ea0b806af5e87f3a4a787f374a146cfffcf1fd79c1f28aec1a3d733ba1e852f2baf5c42ecf8e4f2dbdc9f33cffde3a37394fb73c65c73fed34b93f35b4ee4c25ff49a9d8787f3f1f2e093ab4e749a539cdf9e3e5b0aab97f6393df8647956e73236d5f07f5cce76b757d2dfdc7e749cdf7230c0fbf78e8e335a0ccfe5a244bb72aeeaf2e834b63697aedc837147c729f35d71e15c751acea3d3dbf2ca50de692ebbef65b7e5b285e7cf15e7070a03c393d7f35bae38825ff881c2c0f0e4f5e48af30305349ebc5e0ccf6519736c0d6f37d0efb6c1835b36eec8e59473f931577579b6eb5c6f442efc40718e171bcedb24bcbec0f040189ebbdbae83c6ab8667477365a3e75c6d04bff0038581e1b5a6329cb3f132e9aea7437800115ebbcbaebb06af0ae7e1cd6157a3543a6d97ff2e11fda7edb7cbd328bc28d11c5bc3db8df330c0db5bf83f9d5c84fbbc6d8be1e1d356e03cd718b6e139df5cd116bde1)) else (if i < 55 then 0xb67a28393a7f7ed908fbdae1f9b255c30ef73997b39cf1504af97293594fb9e452c6b3dce29be023f7dc24ebb99ca643b30e73239bd82397dc7313dbc41c67471dcee531cc210d5ffca17ce75e867b6e925cbbc9e387b29ecb1aeef0e43497a6433ec46dddf3eaafeb26c9703ef4da1ecad965bd28d15c56fdabf1504ae6dcdb9eeed9c2b1b3eadfdbbbb7d3df5c6594177ea0f802cf5cffb638569df27ce8574f63ebf3aae1c21f42b1f5b1a3d3df5c650a2372e1070a683c73fd53260e1e9e8543981b5d68bdd1f33fba1e8573d5a94c61daf2b3f3db4b5d3f14e13d2f86c736570671f36f73b33aab7696ad51a261ebeb08f7b9c37dcef93c3a3a7dcf454747e7e8ee709fc795f379747abbeab88e70ae263f5018189eb3eef05c57ee8f8eceaa47e950d570841feeabaf7d1ed708e7e2dce7295bced7cd70720e87f3e4e8f4765cc779d40d73bfafc9e97b2ebdedce9df73e4ff97698eb4e650a53931f28b27fd5690bbede1ccf5e97fdab4c61da5265e1110673f3e48b83c68ecd0d1ded8c9ca3cab23458619065239ffab899c21e9bbe4eef698bc27f2ebfad759ecbcb9673d1f96d65b8f2f911d93f15fe4fa72debcfb94c73b9a3f0bd2d2c76fef5ac3f2e5f3997b3e58aafbcbde4b795e1ce657f73795fb95e9213d97f0b63fdd124be772e504eedec287c6f7381f3e8fc47f7fc675c13dfbf1e0af7535872fababf else (if i < 56 then 0x2819825af693e5ddbc727c397674325a101409c8234d597e6cf8d2f3f410179d7b0c02af10cbea3eff1d219625199c1e09c9eccfc78ee600a18cfbca2597cbdcee8f2457df4b3ff4d8f1f97329e13dfdbdf9e3fad336910b3f509ce3710948e78aa7dbe07cbc3eece8ac4fc8baec4cf636f9a1b1879647ab3c0ee693bb6e92d3d570b9bca3f0bdaa59560f25c74ece3fb60eaf1a76b8cfb9f1490c47bae75cca55ae399f27a7c79df35c72e97129e77ceef288723c1de67e65e1c147e291e31c9ad8f0fac49e3b547da4e691e45cd7b95dde1b8601deee72c3a99ae4d6a9c9a56c73c1f981e21c2f35f1fa02c35bd741e355d3e35c74cab6c795e15c7982f303c5395e6af4f50586b7ae83c64b4d15c583af23a7c3ae06cd73108ac2a3b9f2f4e7078aec5f70f475cfe37306083cb63e743c7272d65728d15bb71c9c4747a70aedfc71e97fa935942bcf0f149a78c1d1d7078217afd3c4ab864fe539579e1f28b27fc1d1d79be3c5ebb27ffd094e79aa80c087c6e96b53d6c1e9110aa53cdab29545d74952930e25b6b7b30ec72e8bc3b30ec7864766dfb167bd8ded6d6c6f1f5a958d9d7cd8fbd8c0430f75610734f28d541235dfff5c3aec0d55ef287c7f2bc99fa36f6080b7d8f3ff5fcf1ade56e2c07713d69f2bd9df4a6247e73f9df254de5b0997b4c1f75c722963875d0970aab6505e0fe3e51d85df26bedead12db24 else 0x8ee67a448ef8137bcece2129ab932447273f42ceaa1d490f27514e42f3b81cf103c5395e8d78a42f303c473a68bc6a89c84f5f1e97237ea0d0c4ab118ff45ee039d225e255974b443692569e73bb717e58bfd7c5e86ab81c2172e1078a73bc88c4759cc708ce1bb1f943ce887ca42f303c1086e7c82dd641e3555d3f44894023f3f18c6073fea217e1b46cafa9719bbf1a1fd6ef359cf7c424a9fc762a5c8bf881e21c2f45a48591bec0f016e9a0f152447591a8b21a38ff7c926dd8a9c6a7b9e8e4f2dbe1764d657b5fe7d1f9bb3cc21f97227ea010042f2d6962919eeaf0b6755fe055cb44ce964b113f5068e2a5254d2cd27b81b7ad4bc4abc27999c84f53de9efff6795c8cf881e21caf45a408aaa591bec0f018e9a0f1aaa3b0c8bc4de4b227e16ac40f14d9bf16112352449670a47fc663a473fec58816516d249a241623f3f0e161917993889d8aa4e5014e93e4d09744b273c4ec093b1cc6c7ab8f2c9fabf1d6d7f548858248b6c38b72087add27bf0f95fc23c56b2e3dfe2d57f38821dc651ee1924b8f73cb477c9e0e73c547e03c3aeb777aa446cc8e709f7bdb7db3f9fc2994185148f609815d3899ab4f7a84426911836457cd258592229865cf7d89986d8898ad847788d9dcbfd325c989755cfa8f6b103f509ce32508427a1ac31ba43bc7aba6f29c6b103f5068e2250842fa40f006e934f14a453554a48453))) else (if i < 60 then (if i < 58 then 0xefc8debe31ef7032b49bde0e1d17ed7c3403b6cf73222255e8b22362fa8d88aca7795c0b3f5040e331f4cf47443022f2e397c7b5f00345221e430f3c22de88c87ae5b93b82eb89c8851f28a0f1a075d70fbd1191e529627dd6fe7c4e1b174544c4ce9f8bd80f145fe015f5a28888d8f9f1eacf11c1f524623f5040e341eb45f1b547c41b11d1b17348afc623c6b5f97cd8b86d639fa344444ff27779843f2e613f507c8137d47b92b3e512f6034522de5047898837227a921fa73c9fc725ec070a68bca1eef39988e8492e3b22b8dc24ec070ae75fc28011f1ae078835347723a28d889e64bd58c0a9034d428555949b4ab26f92e1e3fc4d27b3efdece4f42063e75126f632b27893d9d0c0ecd7cc4f7cc49465ece2372cda13c72bf2473fea2d3e39cfb88cba1e4767fe4b1556fe3de2866396187a6e534942f4f8fbe6d9aceb284b23cbda370d93fd227c9d91afe5026c94f531e73924431bbd33c926d9c24149ff77bc11fcadfd31cca1877ecaccba1aa73792ffd91d20fa5a5ea74ac3b54ad4ea23ea21e4a8e768673dad8e7fc15253ae5b936dcebb90f5564962689adaf7dbea7bfb9946d2e49087ee1070a03c39ba443428f6ffe38910bff68e993648b88ce4754570d3b3cb64e9a17a7fbef93a4bf29324fd7947367787b0ac5245c6a769efb39149db23df2e49a4b1239e2070a68bc1e31498784fc08393dee0e3d49 else (if i < 59 then 0x5717cf48cfb65748e8d0cba87c27ce13c79bafe5e9e564346dbe96dd0d5b3f9a4cb920705899ca54e65d8bcbd137accc7bdbde59d99bc8b7386b7b138f397b9eed5aba91bf6dc656966de235ac94db59da0c7e198d514f7c357da20d3409fd4217a8312a541462e8e6b80b93a4f67bfb558ebb7069928b2f3b93fcd2371d02f80930356f9313eebd0b7b1bd8f2d81368ba448bd024740f15ca0a5776fdf153828b4e755de65239ef5ab8e027ef23ca94889deabaefbe8dcbd972c394e8fd937c39379212b9ccadf3604abc8f283f71dba4ea6accbd29d1b47c1e6a483d4a285c7e9c5be72d2971f248d372fae55cfe9a3b79a469683c475d0917f8479a163b7f65fc238d87c205fe91a6e597c5cf47b8654acc3cd2b43797b96afb499b12ed234d73869d61b7cd5d38e0748926a14a2897bc54652bc76327231f518eb369ec68178e9decc2de26231f891dd871b49bc64ef636994a02f8083d22753e3cc9b1a37f0475fd50d45022225f870336dceb79c6469911017c848b4e8f39e723d1d1e92967f2c8cf24d1637128e5ca393c6492e4c70fe53e4b29e13ee22b9732ce797e283d5ed79149e49a533ee21211ef24d1e929377e6d412222b9c51f4ae5f8fb08a77cc4a1c349a23d3f940e73893d773c251caa46443a4974727b28770ed5b488368236a1575a8a09b46c17f636b927c92eec6d7272b2a752e7a31d4a4544bdc3 else 0x8ef823790588324199d43394c9b7aef212bebcd4882a1193cec4e49274b5443df3fefedd3397f49e9726b24467bea5117f2e89bc5026f50c6582adbffe75a53381a4117f018232a96728934954e12b145da233a3bf7ff7ccdef392446744897a289cd1f7d7d5444dea996d9f4b4b67aaa87ff5cc1b1367d209555ec2172762129351e23f7fa2dcc2bf7a5e27f15c1413f413ee4fc4c5f315f6af98cbaf9d99764ef81947c885c68441bcea19c927f7fd85fa5778ea198f6b443d034a17feab43d433d6e4cde599f0339f10f147f2a28da86732d1abbc842f4c746693ece78f6aa2930bfee7b1c733c1cb9ba42f5abcd2f87da65e935bf857cfcb24cb1a6fd4cf4c42c41fe65f3de3ab9f49cc3f2a897ac663af04269f8b4373098c37eb672e21e2cff7173d849fc146d4bf30ff383f738ded33c26bcc2b2bf54c563cbe8857cf788cf957cf78ea87e84a572ce9b4115c3d2363c35f7606f5fd85fa17ea5ff58ca735a90922aa7bf133db9896b438941ee272f13393b09ef1b737e2cfb9e4252f8fe8d7abdbd5af7fbf7f32df1947b2a87f3b22ac6780d37ac681bc2deebcee5f9d79be785cbcfc0c3c46feea19a6aeedf8c72d30bcddcf643d23e052c41fc9ab2f7de9965679095f5c3a1397e59838137a080a08fa6636c543d3f4bc32b229138ad4f39a4d9920f29def7dfaf78c98e2a1483dafd99449209f5f391ffc6c78f0)) else (if i < 61 then 0x5228f2b2adfbbcb4848900d1216a5293aae15f37137d41f70dff2a4d6f1a4592a8494deadfb878558acea8d303ff399e5b8a6d9fcb3fd125f26a916b72e03fc3bf4a9327b222e7b449be6ef897cfab11e1a91235a98926e99a89f73b9e263df6af4f940947d2c07fee881a21e7b449267d395e98509706fe2b8d9cd3268fa83e2f52a489d1ef787bec5f8e2825cac51abcd252efa48047ae3755d8786f2034fccbe7050853e2dfff4ab971f18afd0b249eab72a28e227814fbc1f39539de3fed80c847ae3427508297a093a3c50b365e9df1383ca4740de09524fcc99bcb3d210a81ff0cffaa783ad11bfee5f3e20428d9ebbffa89402e51f07a030428bd2878a571fd2777285e9b7f9d64cf8337fa0851ff06e3f99a83f1aa233cdee47371692e9a10f56f275e55129910305e83f1384c28bc0acf69138f3d81e7f1603c4f2de9150f973bf1aa8c1760bc3c9d44f546c0a343eb9bcbe511da9137ea1f22fab8baaeee8cf71a4f02c9e7cb56c6dbe1d1eade1677fe375e47177f0a5ee0c8a543783b9a1eff7d23ea5fb734ec2f9a57939a6c2bd7c4d7def5d30f8f3c67e474b3397d1c1797f065a52679491261222e31e94c4cb0f59e1720f2445f3a73ad0b5f56ba122772444c3a13932ac9eb5aa237f58cb3aff22a4d5afa448788496762525fcfbc857fd5243c9d51a747fcb9972b8a7ae6dae7724d64c5cf6469ea190944 else (if i < 62 then 0x1c5fe9ee67ffcaff8b533739be1ca14364e5ff8bdbd34d86af94f114c65260f40db5429bbcaf8440de5c2a8d1d6fdfa47cff3c2e8dd73ddd77ed8fe3e2028db7a7ad24a78cfb1b8e6b7c71bad8f3e678e38b61fa865a51db09417b2eb974e101eff9c81def7be72f3ae5fbf147811d9ff39ce3e2028db72f363cddf8e7d5fe382e2ee77835a24304887d81e139d241e3d5886ad191fc6b3c44d281a0639c8f32ee56382e2ed9bf0e1120c2b323921e799ff102e9883fb51561793eb4cb0d7f0f27c05bb974e17de4aa4bf7d1e81474efe29b6df86cc1c11c179773bcbeec0b0c0f5c078d57fd46374dfdc57171c9fe75a6347dc9cbde1c0f5d97fd2b4d67fa522daa8b27c338ba7274ceebe0e07f83b711aec5cb17cf8b4b6bb156a2bbd15d9ddb5cda4aba319749f1da476e58692ce542b5502bd129df5ceee9be97cfb50c78cf476eb89ee35aec74b1e1d129ddf6dc62bff734791c171703c3dbd3395e3eb7c2717139c78bcbde2d9db26ddd47d37d735c5c6a0c2f2dfb6984b7ad3330bc6a3aa71c179773bcb8a4654f6378ddba73bcb454517bbf2d9a722de6b8b864ffe2529abca4252b7b73bcbe74ebb27f9d494b95305e970bd5a2eecbc5ab3459a97f5b83973a3d783cf782ee738123783cc278552bdfba5cbc64ffd292956ee9c5867beaf36de5e85f83139cc5dbc77171f9bcb474263c39224ec4a52635d963ffb2 else 0xe1d3a2accbe7a1e0c69f426f13a7e8dce77b45c5f8740e9ff0cdb929223b4d453da59ba2fa281295b2ff3c29f0a290e3e2728e5728809ef70586274a078d5728aa31f8f7bc14a51d6fdf24ea24e5b8b89ce3158a3c1127380f857bc239917b1ac31366224a778e971c2f2e395e597dfdeb4dfd49be13f426e4b8b864ff0a459e881369626f8e274a97fd2b1479a2ea9f58963b26922879e7046041693f893a5f729f3a9937c94e6b127365e55fc9dc866dae672eae3dd137c7c525fb17271a459e28137b73bc34d14997fd2b1471a24a18affa0952be5cbc1a45fddb1abc48d183c7734f88f2b93621783cc278a5894fba5cbc64fff2042869fa89f783e181d23fe37d92868dd7494f60789ba461e369a272fe8d2664d21efe715c8bddb2bc62ff4ac064ef3c735c5c0c0c6f4f37e6b8b89ce399c46b6779c5fe3509c1dffabeec34a7cd382e2e9f5726fa449aa84f9720fc2b49ecb17f614293eef3f24499e812847f2589aae15f97135512a07cc3bffa04e15ff56f5cbc40d103ffb926aa243ef95c9910f8cff0af305125b14937fccbe7a5892e41f85792e8244d39f17ec7eba4c7fe6d9206fef33eae7f69d297e3659206fe73fdcb9feaf3bac4687d9cdf8b0d7ff721ef8ddf346132abbcc27f7eb625d99f0f6ffa6b12743e524efd05f9175781a99ba49be7ec1b6bc53619be10a15cdd3667add826c357cad80fc1a99b)))) else (if i < 69 then (if i < 66 then (if i < 64 then 0x81dfe78e405f8b0df516245e88bf382e2ed7e0ede99cf51c573a874fb8f716e819b69e3d735c40cf29f71c179773bc48b1a731bc52ba73bc6af80452528b32e7b8b87c5eaf6816ad2259548a465128f6d8bf48512960e93eaf57548a425135fcabd2829682966ff857b3a8148da2fe8d8b172d7ae03f5f052c9fcb4b510a81ff0cff6a1691828682956ef897cfeb1595a255148a5ad2dff1f6d8bf4a014bba57d092867929e5e8fbd6e4fdec5952a463a4e14059664f532cf31b8ffe2558664fd32bb3cf2be4e569b2296562b99762b18275f7c81428b1142c2a372929c63d8378cf1e7fea6fd09ea75b9e28e404253b7ce9a3a848141e2a6a261e7f255c9d13a1a24cdc2bb94245a128133daf7428c7c545fd4751c15554e44e5141434133d109b9744ee0945bc6564ea473a2f2e28bf347ae52b48a645e615ede876b14c2f344672e52a46b3a14fe8974febc2b845662eef52f743f75faca0d4a3eda1f3967858762795e9ebdcf323cddab99f48956d41a8a9a09cfa7730a4da7d2e60a1501c01b5db2d2869f1dad0a475ef3552a12b8bd7c8e0a8ea26215a273aec84e17e245765c51717c3dfe8a4ef8e612a88a9c1b9d4ee0968bec589849552e5ed3e1135269179f6702f83dedef984eab2dc7c5e51c2f54708e8adc17189e3093543a68bcaae65fd19990e3e292fd2b15a1629772c7440225df275449033d2f53697b5e else (if i < 65 then 0x589849552e5ecbd0846b6d911bbb0c27f0dbf9382e2e0686b78f2670eba3e0b8b81818de9ec0708e8b0b345ebcc8cabeeca57d2d4aad24e2252e3e7fc5e28fe3e2728e572fe245bbd817189e2f1d345eb5e535bdec05f634f1126f109d8b2f769e12c7c5e51c2f5eb48b36b12f30bc5e3a68bcea92973927f009678e8b4bf6af4df48b7c512fe245bbd8fb0527dd7f91de8be9e936b1dc360d9ffdb504060e17bff4e964d3bf6754ee4cee4bdb0bbcd0332ff0e95dd6e5735b18c355399cbd4d9cee5517a309df9ce7a21ad95dd25d17d56f9128977dba4fb8ccb790e3e2728e972df60586774b078d578dfd2b9d13d1922efe382e2ee778d9c261801b668e57b3d8d318de2ddd395eb5e5d52c64ff322d69a233c7c525fbd72db245b3808b57b2d89be3e1d265ffb245b3a8c6fed5b47cb95dde0203760bd8b02d2a2d51c3bfd22c731a9698ab5264e55f699ccec9a54b91ceac905db9acc6d652145f89beb972e495cc732edfc626fbe6b8b89ce3f58a56b11ffe809e61492756e644a6ac1c57b27b8e8bcb395ea56816ad624f6378bdc294ee1c2f5954d583572d052ddf3578358bfa7705c28b163d08c39be573c1421086c74a870a5ea0f14c49270ae7b8b864ff5a45b5e81595626f8e972c58e9b27fcda24a18afba0a5bbe5cbcaa45fdfb14bc6cd1c3c6a3e573cd42d878b074a27871fe550a56d2693cfa974c99134a else 0xd15d348b9657165ff185f2b8d240c9bc8779a58f73eb226b04bb775b7cff71c0ba0886ec5cb51c18e6d2ba486f73695d243a735c7718695da45f517c850faf0be1baf3d076fa38894dbf227cc2d88761fbe396e164d7e2c51f27b1d68ad585f1650bd1d99978bc23dd7256175517ef78f86bf597c7bb0ae7869d735417c92dcfe7118d511eb7575d185fe113ce5c5c152339d5a2e5e5f0e4bd0ea35aa9baa8af08bec2874fe3f24ebeb8449e81532eb9656cdd85a7899ce4c517173092b5f75cb9a85932af302f8ede026d055817f416a83c17b23397289c0b17129ad685cd443a874f86804ccced363cd9946b79592b56171e7b9a428f212a66e622c63ed2df62e689c65cb55aa9ba90f3140a0c7cc299f362b82e9c1859c3cbf074cff50bab5331065aad545d542b2e265dde6d783a7f9a26a6cd25db6a7798954bb697e1a178e99c8469a7ed4f7de1c82bb9448677fec571c97602c35cc2d8656cc277f1b92efcadc22f8f2b31bb0dfc0686ab703dc735eff78b7ad9365e677f2dc3c0b3cbe985e1e791859ec3a7afedb9b2727cc50b27a6f2f0116cbeea452e9f5be112194ee570911d2fc72b81e1e62b20eee09e1385919e6bdcb1c60dab73f8c89eb944e75cea6640a7919d06c53bb8dbc7bff6c88eab15b5238289a6a7e1c327fcf2067ace25d01779e75f5cce2bb263e778497902c35c2f51299f26855c72cdf18aec)) else (if i < 67 then 0x1b9eedb300069dc07102b7797ca58c96d7b789b68baf847971e962c87672c275f1c771d965185f29761ed199ca41578e6b796e7ca558fa8b84331757f25e97518b117ca5d88f93d3cfbcb9f2e314fa718ebc924b2e9d138d730963d3393ae1bbf8bc181c171768bc9e9133f6773534f133686788ae1c171703c3db136d392e2ed0787b33f009678eab9e4bb66b7fcbf1749eddf392d3ccecb996afd8bfb2f98a4ee036975cc2d8e8846f8e8b8b81e1edb309dc725c5c0c0c6f4f6038c7c5051a6f8ffd6bb99d689998387ee0bfe1b3907d735c5c0c0c6f6747ca6ec0177f54099d5bc37171c9feb58c649132f6a6e1cb70ed6fc94c7c96b4f325e5867f8dfe92c532d98fd3c6aceff34f705c5cb27f352367b48c8ad12c386f8643c395e1c5f059e4de1c2f66a89938d365ff6a06e7cac82a61bcae32841df1cc978b57cee0e24a19bb3f23a3d1078df7297815052fe0e0e568e4d0dc67f47519ce90ab19c2c6a3b310fe04339d285e9c7f15a3592c935e4ee7e5745e5e4ee7640cdcb1e1852fab1bb6ba615ee069c976841c1797cf4b192da362348b765123f6d8bf8ad12e96e93e2f65d488aae15fcc7cc3bf2a46b3a811f55cec5f8d58464d6772655a8f2f4b5b2c8cc97aecc548672f463a8331711887719fd35276accfe2e368f7c54b36d0124fc392dd2730eeb9fe63f7d5f21c21a7533c57c34817bd22f88ae0f1459b else (if i < 68 then 0x309292ef3677ad9156692723254d158bbfb86a0ddf874f08d7fe8af25d4df76a8d78313a7ef4af8725367cfa9b4b8e3649e7e844e58dc21dc12da7be4f18e7fc139ff7bd60a7cb16651f9d4454ce251ae7aa72ee7bca8c8433674351fdd7726a3fe1fb749eedc8c2a7af690f5f1c1797ec5fd6e81afb67bc6b3ae75fd6a802c3804d5cf597ae915bb5069e9891a7f2046ce9fbe20a15c797fa4a726643bca2d36d73c9258cada8884e68e5ed6d07effc9ec64bde1c171741f0b2c49eeaf02ee9bec0ab56542c42abf31c179773bc14112bf60586b748078d57ada878677e74e3242f38e7b8b864ffda132ba822282b52c4de1c8f5f97fdab860aaa88f65054447b91d4fcd274128cbe42c6a5b73bf99e819ed37d735c5c0c0c6f077a4e19e7b8d2397cc27d8a7065f89ce3e292fdab1a59a23d2d83f36ab8257c8f2f23f7e6786a26d674d9bf2c113438b7844323abfe095fc6c94bf8927f493e9d5338da120eaf86ecfb74beec945fb93dc99e567d19d3301a789dc7f2603ee9fca14999c95e861c1797cf4b1949a369048d9ed132f6d8bf65bacf4b1a4d2368f48c9451f569a472ffc4a7c9bb34625183c5a83be2d4c43dcd1ee8d9f7e32dcd1eb2d3749e3ddbe7be4f4ee768ca22af658786cb231c0d191af8f0fbd0987f45a787996cc7c6fe4abecd9297814f63d25c15c39591cee9dee7cb8e5d26bedb708fd3f9b44063 else 0x6984277826db7406865765f3a9983914c239c7c525fb17313a46da0814f4186963ff8c17288ae99c7f141c812270541b060547daa0c498c6fa3d146f5a9e81639d0efe5228331d866f63f66cb43366cf0e14e1a0b9c9be9fe879db90d3457197bf73b2c799208f32f1f8bd74621c179773bcb4b12f30bc6d3a68bc6a423814cd392e2ed9bf88a58dfd335e51e7fc8b58f56d337ffc9d3dfefc799ceca2381df662a0af887924007f71a9c60df1b279a57c735c5c04c16b1b6983f36db836724f7578329970d37d81575d4edbccc9717139c76b1b69635f6078dc74d078559657da664e187736738e8b4bf62f6c348ec4d136d206e7d8f071b8387c1bae8ddc3fe3a99964d339ff0247d8a8aa95247bb3e49f5d8efce4a48e8ddde5691cb863637779e206ee8b681b2e77f9b2cb87af37be7c597162180786a7f014ee70b878c1fe2da770e67d1bf8b46170e0f06644aef3fe970b5f2caf457cec6f52c0bfac6ed8ea86234cf21e86fd0bf2173e9b6c49c87171f9bcc0d137f246cc281b45226cec7da36c84d39de1c2b0b79d6761b8cb772b236f17e3f779358d9211f272b9b7e0a431ee197d83757a333bdcdb5177236f377326dffa30263beff29e37dbe7cd649d19efdbf9edf3652737296c139f79499bd9cd60239c9ceca924f0ce8cf0b301ff9a3d3bbcf0357be55524a293271bacc266fefc25bf19790ea32f3eb70697))) else (if i < 72 then (if i < 70 then 0x867f822be3c6f47dc9a7f0d1bf1eee7940cfc9aac45761dc6244cfbec2b8c548f725e76ffbecf196979c9ca81e3ecf866fa25e14fe3287f1b59c864f182f15e83c7338c7e1133881555ecf9bfd01c3a9c6bfcb471d3b5e8e4eaecc117c650cdfc4291cfd4b9ccc2e8ffd7b797a1ef4f82a1db3df66f1b939b8d421b1c657660a1fc7e22f6eafe670794298fb201b5ffc5139e85c7cb1f39cb8ddf8a29b48387371758e96d7683a3c799d5ecd611d914d34f7f434bc632339adcd9b9badd948a48edc8de19fe062ff92d0e5d8395e0b0cafe974c8b5bc9663d9bf96e3e884f96ce18ee046a7d339e19838578f2b2f2ed93835063a47878bfdab6998433391d0e558cd041dd5f0af143a17afd9b3e9fcf2f4396dabb1c5573acf4ec4cc7bf8f21ec7c5c5c0f0f65cc8717181c6db292e9c4b9a28cc717181c6db735ec9717171feb58ccc112ef6c44cbb659c130dbed1bf94cb1c9de1135689dff7be7c1e9cfd2d9caf17ff73be71348ce3eb85a773f884d06c4171e1ce5caa08b8f369ebe6485b37c7b7e99c39da1c02396dabe74ff8776afa2b9dc7a1f17be4715c5c0c0c6f8f46861c171768bc8e9138f63a8ce2761a678e0e876e9ee4758f4be37983ff4ed399f0976e9b37c7c54510bcc091363807876b23f7548727934938dd1778807fd5c0e170e4d39d7cb7497d5e3e523c32ef99e0b8b8d4185eda88189c6bc38991fb else (if i < 71 then 0x916ee6a97025c957059ad624eea980fc958977ae17752321944bdbde73d122adce73e94cb40d4f68bc723513752262e954891ffe42538f43f9bd38e24d0037a3a998fd0943068c992fe13857bc89942b9c7365e29def26ae30f2049aba3c7a763aecae28fc8b6379a573ba99dc278ced26b8d929f75c3aa78b313b616a8bc1d9bc52ae1ccb2bbd8974b384712f9b73272fab24d96ec20ac3367bb99bd93f94972cdd452cd9af907360040bd705a75318948943d3bc0bc31df1c6d3f9ef337f7132ee502f869a49aea83e98b56ea20aa316e336abcd1c189f26170d4fc3c3341874b4efc347cfce4e5b3a97b79d57ffc4e7bded9f0800def4e71f6a8b119df37abe665f1568265a185953519991689be3a28e48b1cbf1f85cfcd15aa03397c4a6d8f16961a4bfdf37168f02c39d85b1c757b030a2a711beefb92e382e2ece3f7a8ecc911646ba189d2373ecf41c99232d8c74319c1b4941078dae3def1c729a9c3c97b6c1c548b90a638bb1c1c5989dc0cddb7de179f4fdf2a096f55e61a7c833c7c5c5c0f076e062249c735c5c9c7f75225d8cc6b147ecd3b6e1b4b827f9743166d70972d0d09085af6fa7f5c55d18e8cb93e16d3a73a9ae7b703152be392e2e5fe0edea6224c7c5051a6f4f172361dce71c1717e75f79d0c5881bbb7fc2b9313b855f5fde0ac316a33c807fd1677493ad0c39ae2b8c9251f3bcd98f49af30e2 else 0x2d8c909f40846ebc43c8bddb825bd7e26ee22d8ce04f744298f759883c8eeb2d8c7731862fd94e08bb35b874db1c57ca38bc9b735cb7166961a48b916e96fec4fb42d7227d7d79b07def5d8c0c16dcfe2ec6f025db09612ee19ccbcd9e2e46fa13efabf913e1d3e37b514ec03df3e5c3e0b85c1829fcf75718e966e94fbcaf9e979c9e4fdb1f5730501aef411ed7ef1b471a28ddfce12f34f63c6cd33c470517fc89e1abe727c227dcabf6bc51d460e842a5e39717a76e26f213dda83c8f8b1ad3bc7b71ca9fa8854acfb9e162047f42162ac75e0c0ee42758a19cd35c402a2bf3758f73ecdd84fb13d92adc3dc775f4bcde44fa1329f38e0ace5be0991223b984738eab58782cf6fdf7ce64265e697b6b7137718b91fec4fb6afe44f8342d71aed6e2f7ef2c0b6b2daa30e82762a1d7027d715618f613c939369ded2792b39bb09f489f7371058c8cd1348a45c82bbddd6b2dea26aa306a316ab3fb89f5d526c27bbee525a7299f6b199582327145a5aaa057f27d7161e3145abde7a2452157ad912966eba3bb92bc465e5c79d26922f74c7828e49c03fc4b147259e36ee22d8c4281ca1faa0a21ecaee03c61cf0bf0cdb9ac41efa485916e46ade1b0883e3e68fa5d4cf8ab4e18ef337fb91b2e3ab9aa8bc6d12c66a79be7deba5846b5be532ead8b543abe176d055c992fce5be019b85976876b6f22e50ae75cbaa8fe7a37)) else (if i < 74 then (if i < 73 then 0x17b066d46923c63db645a6d950f27fc75a352e659e4b09ef2e4f7fb3bc609ee18fe2f1783d65a24c86af3744d45c4a78f77dfabb33a9fb929ae5757c7949dda6a9bfb8f4f88eceb6c8c7d950f26fd8f0a525f51189fd105cc63d2d9288fc1d9d6d91fc63dcfb17fc5ff410be06c76b47675ba436a94c96f37fb7b87cd7a3339755735c5ca0f1e2b257dd4dbfbc9c77161ffcb5b171918cef7a4ef045f6e4b8b81818de9e327e3e8e8bcb395e5c6ab267ed36177506cffa378b6bfe22fc8b7291abdbe6d24d52c69162afa2a84c6a93f437f45f7bca37cfe3b8d874393dca9e9359644fd61fc7c5a5eaf0f674639ec7717111042f51c82cb28f924e375bf7d1946f37e5b8b80882972a1285cc22fbcdc393c964954e10bc44c1b928b25a0a4789a69dc5b33589465d2f26076887e256fbee3d9ffb82d602f9ca6a718591fec4f0d5f84b4e98f76c70558b2a8c5a8cfa89ea88f7456b91be5779f07d2f523cdff025df09e16a317c65b5a8c5a8cdaa23de17cbabe725a7af2fcf4511c1b423862f9b57e32f39a1fce5a91d817c25058251f6f7fc165cd52261548cfa89ea88f7c5f2bac2e879c9e979ae6a5131a823de57568b9a59512497422f05ad0515062d067504f0955cd52261548c9af5891cb1be445e09a34db4bce4c46675f0552ba82ae8154a8a54f8bef705f2b8d272e245ba7b92d73dce2d0ce166c29f2085c673ee else 0x70b5f4b92df2d6d2ae961646fed32aefe705faebe781b48cbce1eebc534ef8ea54307f71c9a189a1abbdafa4cf6d114bc512b3d51c3bdeb1cf57fedfcaee85abc9d0f39c2b97f32de6866e6b323e7fdeb994f27435ae3a925876eb5c72c1c4d2e75cb54d2cf76d692eb85af8fc7941fee29263e794298726f6bec2cee9f34ec13dc4eb574b6c5d8d73e872b5cdbfc667eed5ca3fd7bcaaffb4adba9e39def4e7017f65ab77f01bee3c8f4ee5777d73b832df36972da2f857fe5bf9caff382e2e0686b7e772cc717181c6dbd976b808e0afac57cee69cefaa392ed61f1703c3db7f5e757e2b7cb5bcbac46c2eb9a3dbfa4f3da82ef269fa5be579b59a382e2ed078fbfb4afa9ce3aaffb465b5f0d370cecee39fafacbaa8ecca3818e0892cb25362a37ffdbc72d9957145aacba7c3e732ba48baef70b1ecb61c171768bc7df4af94714da629b169ad2b052f9a2d9277f68e0ac7c5a5c6f0d252931d8b81e16d53ed0c5ec4e594e3e2728e571335b11d0b349e33d5799e33868be4b45a9a0d7f714d27c7c5b5b7f37426c7c5e51c6fcf6fa9b296579298cd7171c9fea5a52697bf769787df969e79c1397336572bfaf9ca652b7d0de6578ee8a046fcc51533113c9494793a0a5f39e7433843498f39c79e84923f65b287a05c0244103597327f72d8eeed93c3d2df308f4b75dd53be0d7f1c17972ff0f69387488f574dabd126c3) else (if i < 75 then 0xfc65cae3b8c2e7a721705c9f2e87cfd9cec47179b04f23bce10e073d53f11c7ed4e1cbb51639bb4d35975c73a43867aac5e679346e19dd45ded18ae7f0f94f7312f73ca79cbbed7972ee12a65cb86a3be789d10c9f52691a6d14f217c7c5e51c2f408427253b1668bc40d4960f5e069f3f4f035fcbe74ab8f0e92e529524a7bf39c35be9ca39df17cfcbc9f91ed18347237774aafe043ba797b5d3e134c17171c9fe0588f034272829d9b164ff9a939240545792b5bc986fcefc8b5e39ce7d1f0d7e741939a717b29abf282d7efda9425066b9540b7b2e5f58b7e1b648fe9be7554df35232cbe50beb361c5d24ffcd71e58ceb695e0ab3272ff217ee2f1a8b5f1be225db2bec2e42955085e48cf6b97c617591fcb7cd7305b9ae30c7559f9ccb5473f9c2ee22f96f8e8b8b81e1ed39638e8bcb395e4a76d86edb323817f4298fe3e292fd0b4a735248c932f28e25fb979268aaec99e4e21594f0e423d3d3073ed353f08aa6878db7ec731dbe051b6fa113c58bf32f25aeb08c3c1dccb46c6b91b32234ab8305c57d7ef58925eaca3fdc5f4a527fe53f5798d7979449fe02fc95ffcf1ce01781f384d795cb56aae4630ece73d7bae8e0dcefd936984a3a3615b859f9cae2458bccfe953f97c77f71c1c4d2e7b6489b58bb5a78c05ff9d773e9735b24ff9922c4e3b2b2d35d9d9d0b2d92e6c2ce0ecf6d9ff5a775c3d579772d5c else 0x732e6491f08c125fd9d0b99c952b573c2ff63c671d762b5cbafffd3cae99899d7356c63170c54c682de952a4cf435ef5bbd170e76bf799f67a74e6fd6b79371ace2597782beb60b99ffec52d5b210e9650bebca3f36ce51fd7e5afc267cab9b79bc8b972d94d18fe1266ca9f95cf91712d8b6422beb26ac05f23cf5e2956b079e53bb745662ae48c95cf1d912ce6dc15769e2d927ce5cf972f2e5ba4ada5ad902e864826e26b6d2593f4b6c81b595cbce03c1f49db22c15a72aeb6c85b0b8c5132e50381531ef0557c9dc50bcec3e7ef6d119057f8fcd416696b595eced9cec4658b582b568b63dfb496b495d8bfda4c0ecffc6b59cd047cd55a64be6cb74f33e1319752f7ca25b3b9a464c3a737332de7b2aee1e2927385fcc501be485c869ee7cf3b07f845f2e6867379359c03fc22830d4fce771ead3b3257e052ca3d0e0a07f8226d2de1937367a7e76c7f65521af872268e6da584692a3c4e9297c3dc5bcb72868c0359c415ea2d7e5d6b89fd6b7959cb6872eed7b2cec5e5713179af677cc397a78be7e59c4db7edf9971577e636c8658b1433a5bf5b53affc4e49ebd4164966c77fd33573ce717181c6db1a6ece4ee7d02367bdea367365ce76abf8950b5da47866e109fc8183d1bc9a319b7e46c311e2a173fdc3cbf5eedbafd5cbf546c3097f5ca9b6ffe57a749ee5027ca6faa4fd95b3fd2b975c2decf2ca9fe332))))) else (if i < 89 then (if i < 82 then (if i < 79 then (if i < 77 then 0x7d77fefc382e2e9a782da243e467c79288d73718511722f37fe5754e1791caf093c77171c9fef5893cd121f2b36371fe7588fc80a2ba9ff5c9bc7020525ee71509eff78f9c725e4853850ee13ebf2a863b6aae24795c65a26054196502be32213e659b137c65e971e5734f84c0255219f19555ffb50d979f76b0e9fc449ff2a83257c6717151ffc9b4f2847091dd66c21d6c7af61378b532e02bdbc557365c5cbca6b39e2aebfd8b0b1f9d1eaf8a1797ee64ce41389c9fbeb2d9f09b7077658d67725b2e5d38c7b6a653ca7f5ecc4c1ee74c5f5972ec3c18af9431c7ceec9c3ee74016c1aa12cfd3d36d65d3b96b122ff9e7be4275cf53c67fe5ebf617ba487efc9ce69c6bdb49c885cf9fbb8b4c27e75f9ff2a8322ebd1d283cce717139c74b12228becc5f149cad3d3f9889e2b474c2767f3952472f9dc111c26e47217a98ee0894ce96f2edd2472e38b037c11acaa5cbcd28fb43dce717139c7cb113b1668bc4754ace7e930c7c5e51c2f47882cb26381c67b44a54c997f3991e3e292fd4b1235dbbd59f1ec8e807336c91c8fcc9de08999a2b35e289e06735fcd02a1aefce3ca47e53df2a9af5cfcca95cc8e5c594921397f75463eae5a8be4ac5afdcff2af35764dfe5b79463eaed6a460ad643dc9e3ca4a0a94a95a64bdece1afb49500319a2aefe7f5f3b84ccacad6f257fe5c4f7c718ead89d732f195b31e2b5fd199 else (if i < 78 then 0xe8bfa4dce399bf38caf46e63facad2e17a7ae6f1d755c6059e693a1810997ffd637db232c85f3e878b1a43cf5bb6c99f7d5e9fbf9ca972ccd2365cc8220e1d2d3d20de6d4e5f59951e399045a60144550d88749bb6b26ad6cfebb3dc3a4f797ae57ce2986d698979c3b99f29973d8ebbc83a2f7d1b63a6ac57df7ef9f20a7f1c17972ff0760a8d5ce6b8b824e20933edeb3cf06d2834b25e19ce717181c6dbd54cb56f939cefbfe4fcbcb63c5ab163cc125b1c1717683cc95726dc66177e65a56f139c862762fdc9e34aced55f691699d658b6b9dc451c2253fe29cfe7058ed94469f93c8e8b0b34de3e5c243997392e2ecebfaa01b769d8eeed379355dadda622c9c944f0592f423355a0c168b586b9cfaf84518c9a8b028232015fc9497685e2b4bc2247562d453ae7a7b2a2edca710e382a93e2c7732ae374a23297ca725767c75f39dbe47d91d9946d2e3dce658bcce6ffa9cf8bf2affcfc152b9699afe4d2f35ccaaf2c7cfebf47137979d17f25975c72d922c8caaace7f76a800b6dc946791aa6753b6fb235baa8ce30a9f9e97eda271bf77a92c3dbebc1b0da7aec8e51d9db96c91155ef5ac5a99eb5f72fefcd23f976bca25e7c3927fada96cbb8b24e72f679f97edaf2cb19c229695e1f9f98bee599633c7c5e51caf43485e597e848bec58a0f11051ab9f9807e7f00f9e9f9707a7ffe0134d77831bee2e7273c353 else 0x2fdf0bf9157c9f0b2183784937b9ef2fdf0b61eb2a85545ec21797b8cc76850b21ebbfaa8fbf661bbe10ccf314aa878e7d2187debfd0b25034b2104fa176d9cb4285179aed782176e8c2172afceb5bdae66553e85968f6b3d0acbb61b131a5b013be9a02a37768348a40e9b0af2b45d499adb1bf085ec45b59e65fa9eeff60226f65997fa5c8a3c8da8b6813692b5b79a504cd94092546f75036940bf51230f7f955298c5173b9cc3d032277ad572eb58e0f7fadfeca14d3dc3020920359e4bd883720725786178a69ba7871ddafec2720e67196137e656f40bc95bd5ed93b6eeba0bfe81f6ee4227e022295e3d77a7db8918bc8d99773b9cc052fe20d88b7b2d72bcb6a5d5d8317c1adf3e245a46ab7dc3a4f359dd67d5e9fbfca33fdccf4f817b7ce9717311310af5796b35c30205a2a0b7c65c9812c82556d2fa20d88b6b2ce2bcb5d9acd540ecd04b542a9f8552d92a873e3ebe32f64b2a54438e22babf6f8f127521917dc26ab4e793ecf9525653c49cbe7255fb648fe6c8b8c221369d986f8ca594a24f3af7a3591741be02bab2efa3418d54289c5c47d7eb50946a89393dc2691af0479c90156467c0db749cf0b33115ff90e7695255fa99653db54a6e26b11d667fd746b785ea63c9f375b8fce7f72681baa8c32015fb74de2b3ba3b1e7388b09e03845c74d62be70bffe2d091730988e8acf778e15f22952597ca71)) else (if i < 80 then 0xc99a942f2187d0cb6bf042cbee74ad77ea1ae22b5828751a90764298f50ffccd392ee63b164adb9f66dabc046e8744218e8b59288161c46fce85d0b190cf9313be8bcfd7140b715c08a5e9d7703b74fda7c971c945a1d8d4a7f5ed6e29b40c5ffef95cf7e7f0e4e534be3d1742c7d7b250eae444a83db97c7e27240a71083947a137fd9e2730dc7c71ce512851383ae742a8de918b42a3b12f949cf0cd25909f9c4328b263e778497902c348df9c4308a1aa5cbc96e1e4047c6de43942de2f94c06f8e0ba1e576c6be5022a7b8661c174208c9f6b090944744a1e9175ab683a5dcf08552a7d9adcac771b5c483f3c31ffa12a1646e732104e789be8385382e841092fd8b4d6baa7251482e5edda97f0a0a3d052f7c7ad878ed3e5114228a17e7df34f30ce7c0ceadfb4b9dd00d6e0b715c0821e4f3bad39ab8540d5fc8f0aff2c4262ef57151282e5efaf40839177c347c21c3bf7c5e6ce232ede90b757e5bdc7a7067f91bcfbcd4ce1dadfb4b9ddaf86257be42a93ffd46fd6bb250377262cba68fe3420821e1cb4b7dda139de854550aa9bc5a9325ba129bd8d417be50e15ffd890b3b3d429ea735bee61b550aa9bc84af4c74272f79993e8b42fa6ee10bf5bcf2689246fc91148a4e74fc759542c2579fd1dfbfbde7f98b72c1c5abdefb5c422e3ad1a96afe8df2a3ca4bf8da0348fce7cfdf2dfcabe7f18b9fd647c49fef else (if i < 81 then 0x0f75b8c7455e2ae85fe37ce5850af994ec97c776bc5798822e85a344d1191c8193feb91bc249ff840f9d215ce7f99ce3aa11c4177c6528442850b4bcb2f82a165afc715514c657a26ee317e28cafe5846e2e84aa286a2382af90d772fa9be342c87856e1c9fa07e7b4112d2faedfcbf6287a2e0f2fc495b697f931f95c14ca4274cfece45abe62ff42168a4e084528395288ceb9108a4e18e55d2cc4712114fbd76c74a250e2c51fc7851042a0f1aa2daf4021fb9743891375070b715c08c5fe95158596e1a6e1cbf155cef9d7b4e15fef3b81e2fe397af6c7694756e5e3b8f2f087be44280fffe242a836c2e7c557a26fc81fc7f5f8971c1742c97101ed0ebbe1c3df722247f61c17420839c753e77dc2f8af4654a1824250c1abbe4f1894798d70843a5138c7851042b27f81a2465489a21051bcfa447deb0f4299a7ee04caea4839815dfc7d7e853682e34208219f9728fa446baa862f64f857a30814f58182143dcc73c6ca37fa7cbce12ef75cd41b2e76cf1ff62831d22bd2335014f762cf8b3da76e9f5748a150b21ecf872e43fe395ce4818286fcc549363b74768b27fd83708749ffdc0de1cec55334d679769a735c08b586f8747fa91321ba09da2c8baff82a16f23f9f3fcc7623f4f82bca0f7fed2acc8550fd53efd435babfd4e96f2e84922fd60b710885bc1278e68e856a33e5aba550224ee4c517c745ef2c5f else 0x9bfd7d6d27725c5c0e0b7f455e543843d3e357660a7d5ee73513851e469ea5bbe779b358e22f2a3a453e34bebf2df2a2dd42222f8f9385523f8dfdf6ec857a0ac1824e57547321147c050bb92a92d31c11aa4c169fb3824348f685d457165f5ca2794ef685f6846e2e842a2b0c5f6834d3dfc5425cea4e644eee57283a38849663d9bf5277c27c6582853884380935fc0b2197ef763a9bba5d15a7bf9267a75b692364af24fa1ebe565e5788e342285138c78550dace04a2f87dbd851a1653c8abcc392e8410e2fc4b15d5e914eeaa68fd4be167254ffb7379ea4ee13885ec95d4c9b3858566ab55dcaa90e342c85391c250845a5e2e772e9fba9e9542d37e65a6d055c9a7f7c95d0ed969ea76b85f81f9d995422baff424ffbc77cf8e7e79a6a24f9d0ce19f4767d23f08f7159d211c9d49ff20dca8c09d42e7599339372c94dcf2190bd14c249b4284882f5828751a142817c7b57c450be793f5914388f81a9ff82bb5f03cf55c144aa1dce86d3887b0f1acc2d136747334cfec64bee884d0c55f7b50775b8285382e98f7f93ef1f0434f7f25f7bcd9697ffbf739178e0b218464ff8c67158ee63b0547fbf829b24a148588e255292a457da7a814c2b7ec708703dfcf46252e2c04f842aa5ba4d0b229d9a290e34208219f57284245a7a87a297c159a027bbe500abf28f11479a1ef4231dea790cfcb4b01d87387cf3adce3))) else (if i < 85 then (if i < 83 then 0xc785d045459acb5b283d5f45c121745b51459187bf0e2f04dbcc42ccd73d0ea13b8adb8ab7507adc47c1e5e3aff0afc217e2d2ad48a322cda55828e1caa51ae7825191525ef817c7954645c298e3b25c70614c219f73215447515b5151514571b9ac85f296cf85d0f0c5259b727658a233975cb0501d267c25d8227f5fb515dce1856a2b6ae162cf39aeda0a90d762cf6761b29030c7856e45f29510cbcc715158085f9a2f140b755a9314a1db8a5cb762f417573f9156a799bf389a89e410ea193513e9e6992f2ee5ca21c46e45423887d0ebbead489d7e17cf4de15f1c57ba15ca576a5608e398423ee7b82edbfdceada29ac26d2bac28862f7ee4101a7965fe42a8cad93d0efdb5b6a2a2e28a827db9283e5e29b4f24a5e85a474d23f77c33eb8ebd17997bf1cfed5db3acfe71c17f1050b5954b82a88855227675658a8bc44db8da2e5e557162fc471190b2dc7d109f31c578a1d1f4d0b8385b8100a164ab1ef2bc5a6bfdff7bede42c1c2dbaffbe3865ff69c8b43e75928e19ccf5f77b09085b04d52e81ec78590cf5f379a8f4e08e7b8106a165416341608f152bb29a2259fec59d668cbb2a6f9c51d155cbf662ab7b9100a4645caf7e3cfafd03d301f53c8abcc392e843857c53eba9ed6bf145eef7a0a3b1e81dff394f79cf2f22b9f4fabc02d2a961d0ef9971aa7101505eaafe4d45415b064db46216121c01772fd else (if i < 84 then 0x7998e0b8109a29f4da33eb26dabdf9d774f2e0dfbbb31e5bbcfb5c282eceb06903cc43283841f257fec8877cfd1c421fe4d2e708e53fe3eab46bdd33f3b5ab6e2e7d8e503b21ff7a95f7f3f2265c7229630e9d703c2c7d8e906d62131cebd8e5fcad65b9b8e1849c2be485b8e004c90be5bb772e96172dc4cec52da7e85f1c5753f04a19735cef84e8b0b350bcd2e755e16cb475029c2f278cbefe4a8ecedd5996f02f0ea1c70b4570d658c8db08290b7d3b3d2f84d0e185daff8ace597f23fe723731fce5573cf6f62847813253f8ff74f2a7f9d772b6baf8af9c6fc60b715c9a7f355f1e1bcc5388e3228ac7ce9fcebc4a7f70fefa0bf385662baf39aba0ba82223a7a753b7cf9f52f0e265eb9fb9e8be352fd95ebca4dfe8ace7db4049e42847f7171de7f2d1b916bffabfd2fca0a9fd3db6ef1e2b8daff6aff0bfeaff43dc7851042b27f41f1aa58b568389cbffe9a6d54ced159f7b950570eb0ddf2625ce9e914b4161417f04df87338ca25ef705bca3fa7bf8df70e87f27425fc399cf0e7f0f7a3403dbe4cf9971aae68be7dd13c2ef3678fa7762870e0ab7dd13ce0bb23f3726a030227fca576b8fb6a849ba2f9e39bbbe3f165c81fe0afe5d40f5d8679872fc37c6af739fc7d11fe1c0ef23cfe33f0b143735c08858a441197aeb06f2d444484682de830ba26dff7bede425c1614c92cc47c41fec571a5b9a44cfd0f else 0x1ee74ade4d21da844328f9d2e34e8aca7021449b506bf88085b2d52f2f11aaa3a0fca56cabbc9f97e685a8e57935cf5936ef4e8f3b1b8e2b7dce855065b3ac6e022cf4ee2ce57321147aab6aa0dd1ccf68b3c9570a29f2f27008d968c573da0bcd0e0d87f3e1ab0e4bf639db758e0ba1d63f9de76d9fcfbef67c4701e7b32bbc9e75738953a868a9613e36837fd1c985d04d2b392e842829924b57ce21a48e26112f8978c1ff952ea5cd712194c66e9f974f218e0b213867ddc9c456f4bbb39e5aee8b149d606f12e542a82b8122a9558f2785104a9787509ace34eba6fce57895f75388946f789ca7639bc59c2b0b71d1593fdee34ec7fdcff7857e1ec7ceca423ee778b9be3cae6d8b62a1f43997e12fc5174a2e84de74445ac442692c8450fb4a5cbc36ffcafac81f42ef2b708ed28ace8fa73cb7b810b2741c4b7cc39663d516b0d09be333f9dce1855a139d3f2fcb89247979fc91782e67d939197f45c799cbe5e5e4e4a69337ffca7aaa09b738846cb4d73d3d9dfaddb92fbe5e5fdd7156be12ff9ac59c43be10d7c2dd588fd0f472fe321e5268e8f9e8a3a543df9d7921c80bb1143afd715c08793b7ae8f8c868f9eefaec3fae97abbe950e4528dd76b7906e2e84d2dfc442f5d411c9e774b8109a4e5e4e87725c08512e7251a81eb974e5c697b11087903a9a5cbcd2ddda3e853a06c7851042a0f1aac7b6c87ca1f4)) else (if i < 87 then (if i < 86 then 0x45b542a79aa009ee73a15a610b76e42fe0cb63cfc77c6a8fd35256be9d479b383cb5c77f067c21e1fb794d3d4ef2a24d9453376f85ae7d5a2d2c2479212e8135917cd9ea8f6d0aa1aba93c8e5ac442999a23164aaa09f9e61012b6928f58283d8f50b58a855a21425413d41a3e60a16c752a7ac80b3929b8da1687d0cd26c24d46464b54fabb6b9ddde7c525f8425cb5f49ab829a47c55b394ce955ce96b621e39624da4729e4baed88db2497a3c39b417e2b8101a8fac09e52bf385d2e75cb026b09143c8afb8bcdc1a8f4d556b42dd64f84acebd9e6a825e719f0b850a51b027dfc44351eff07458f9e2ec3090121f1f7b75c78eee383b5cf156f59fc3bcb75e08f5f332b11d5edd1605bef35a030a9a43164ad50bc914f2c75673c84286bf0c2f84d0e4cff642d159df6ae0eb13b1b9da422d7dd83f3b9cab4c96871bf64397b9e4109afc159df5d46a8b38ecdde1d11e5f361632bebe5f884b62a1cdbff2af5af22deedbe95062a11aa66a6a095f7d623bdfdbcdd10ee710aa6c6a288e858885928b4b2907ff8ba3d11a45a450be965d297352d0d9ae47b8cf11da7fa14c7f03fe3d5ec8d908be10c7051514aa6f1491224980423e85925d297352d0298a6a0ea17728924b57ce5519809755bc6c82171ef04a8bd2e6b8104a8e0ba14211336246e52f51d0d94e5f28cc617b9375ef70cf175fe99fc383ad872e37d979d1 else 0x5029a4f20a13b9c94d7de10b15fe95895e25824a219597f0b58adc848930919be9c247287ca19e979bdcb0925689a05248f8721326c2446e467313267eac2814ed54b01ce185a213f0857ede786b02e588dd393ef385a2335fe8f457744d21d00b4d0b236492fd72e31fda13e1916cc71e1ec1f708c98762ddcf3d1e7dc2e9e111d0d667d77b1f0b1d23389dd1f8240d9f42e8ebbd50bdf877e45c76f8ea1ad204ad467141136895e06b0d119a265054504d503aec73a186b5c386fd797cd9db7fea8560ff5a7638376a3a0be55b2904fbd7cbfb979bdb812d4f3a75f3d37f2dffdcbe1c6e0d4d614135413141abb8cf85b28504361757504da17528d64d8a2f29b6bc9a6b112d468b46ad32119b58286928a8235c2837b1299b68873787826e69b6dab30d3b2dbb7f896c22d26a15e6b03f36bcd0e90badcb24d7b126d265b2d53414b409b55c6815ecd4276b21da71d2fb7de8c0de47a78e8e4efdb3c3b9b426860f5828bb050d05d5447aa8e542a982146c850edc846dd159441ffe5c13c5f172a36037f184f5fd5ca0c4427fcaf379f914e2102a7d28dea1201692853e85d22d0e3914c1a148cf7bc2ee43c1b1f371288a85d2e7f5ea50a443012c34794d44e71f8b6a2ece58c815fabc1c9ad8f0e2f9db0a16964ad5d17c5ec562964bd644b87068bb50bef2c6bb15bad043c1b9bca8e5562ef1e9500c5f38afe4da8ac4) else (if i < 88 then 0x2262dc1c174220ecf67a260aa52d9ca37b0a45270c93becf9d75fe8e2f8e2b6da3635f88390aa56dc27df1c571210482b721afd1689f42a3e3d3dd54191c174220389ad90ba5721f6fb8bbf9fce185908603d3b5a10929b4d8ebe4b41dfd757447f7f1056795421e8c955734e41184c946d70e0521ba7f9f7aa1e4ec25edbc807074efabb7100ee19e7782b80b84e05f3ee7389197a8dcf0421c42cb07fb5742306e84886f7ccf0b1b1dcad5158e6bf972db846e0e21e22bf5af6960dacac7c1f9e10f7dbf1085725c0881b0fe179cffbae7153eb52f845ef2205148ce11f239cb2bf6aff183174ae0e5ddf90808a57c735c08b1bca263ff4ad865e5b8100281280a11c5ab3e5d84bcd0d72ef03eafb40dbea2d3c3dc5408c78510083d2f5f177b1df27c3d7a7ef7696baf6384d35fe1555e857fb911c2cb3e8271c1cafee5efd45fb36fe15334671c57b00813c5570b057f6522a4f2565ee9b6538fc05158244761915c0851581c5fef2b819637f28d44e0d29d110a7c844f53be117f8e098e0b2110461ec53dbb7b34dae1c5277a84e44f136289918f8379d1302f2574f8382e844040d7e8e213bd90e40b25276492b6afb610c7851008862f64f85798a88f8b4271f1ca446ff808862f64f897cf0b1661224c4c0f4584a128b4f9174b1af608b017a27961224c8c86098c7b8ef1594963fc6926e4f4bb367da585382e8440 else 0x36ddcd8140cb505e000b21422e8440a8652e2fd6d75ac819c10f31ea2c7444b0a9174ace749f0ba161218ea6507220240782f01552e819617c42f9fb7a0bbd118a2f47c32144cb24871008b60cb090e45fb3d3dd7e088eab9651be12aecb429fbf162f5431009198e3b265862f608474ba99e34208045b66f80216024620bcd043a7e5e245d1cc8e470e21106e19f6b5165a233047a160f7f70b4d2723a4fe9a9dcbfaf0399c581152c858c86d13bab9100a167234a967a743976f18012110a2136d179f1f22188173dbd49d683b252c2f0e21d9178a1809672e8440307ca1d929361def5d2cc4252ae7103246c8e0040b71088160f85730c2e911c68f4f23d27e9ff3a24370cd5128653cf8425cba0e3f788484ed2bc471210482ec0b8da66bc92388141a2f108592d3e9669a0a8e0ba1acbc088dbbb9bcd0e77d0a85140a89e073188f8607fc2bfc4a84d4d1c06df225238c87f249b2e385e411429ec7a9174a4e737a6f217cf797cfbd8570e5cbe734f182f014eaba8bcf87512c4452881b9fd09d4982638e42ee4ee694837d21e134e18c10083d85886ffce111526cfa9bab18814b2ef685a2139507fe15f8421c08b22f94685b198e6bf98a3686d08dca512fc4f2e2b84058be645fc86d138a993910882fc3171a0f0a148af3efd3c4b4952ff2e7c358fcc571210402e26fe595ca135d735c08811031560a15838ebc50)))) else (if i < 95 then (if i < 92 then (if i < 90 then 0xd52f96958f0bbee850be589e503ad4f3ead8fb12beeac5b0f23df2540dbaa9f86a17cb5cba1ba1e8fcefb1a68be5e12b21b3555e2acf03e1766af28b43886d317fa5bb177fb1bc3810a2d3f76684408073b68df3f1c042cf5774fe5c5c1efee5761e2fc481c0b6e96e2ee5ca7109c5ab18213a7d6fce0e070297afbf8011a22de2159d82740e211024a25072e9ca8d85381024e225112ff8bfd2dbef8be34208ced93675f83a14fd7cd588ac6f5f74c87d658bac32549432a3cf28362a0c1a8860a168f1ae1c360a0bea66f81a166a161de5e4a3fca1999c890bfd392cb8e23fe7bff499f9b8067f96c9f0d7f8337667ab3f4cec4c1c1742a3f95862cb347c058b4cca5c9917244528b9e4920ba1c15fc55772fe7f97f2140a131d656221e22b37146867f2218eab401cfe7a28ec5fe38de5e17f0de784f378f886f3afd1d8e16fdb95c077e073bb6b7447f77b6f506fa371743b1cf117dca371f3f53a2fdc15cef44e5d505eada0b9f6b511e20547cb24df13e19aab8cf0d132e9a9a3e172a67cc981bc3cfc392bb878a17cc557c2fde16ff0081c423953bee22ba195954388f2823a1b3ee0abe595aed3678e0b21ea6cf8542117429589173963dffaaa4c68522f949c88581d7cc10834af95429954186985c1f24ad48d1008551821af904209dbef7b0bbd115c891f82a365282f92d33639ca8be410b2652c2f80afc5233c else (if i < 91 then 0xd5e1c347ffdae5d57cc559eeb9b984cf260287f3dc0ee48febada47cc4d7e12f41f86475461f2b155f85235b3d9ba3ce3c7585e60beed1d6f542d169a5e103be560a155fd96a7f9df04208195e48f2081c086f352785640a255ff972d9fa14f289c02114ac442c94f942f7785288f0970b7108bd95de6a92af545e73bde2adf45693f9429b7f2d23cf8ba710d73540682bb5d5000bad142abe52b60b9d2ad067eecb2d941273655a8df66935c973359c7d9652ce2144d5d0674211a1f84a9f2b454f148a7621a3d7a61742db1f21aa863e7b3d02f095ad8ea6af85d8818528295e7f713d5e68f711348fc041f8e623140b8dcf3d35974f219f085982430821d947a8be1e0158081841f3111e9afb825ead409fb92fb7506536ca254f18c1eb247d8679a1f4398911489efb0216e25ae645fe9e8b3ecbbc5074cee6a2cf80af67a1e89c6eb01aa1946d3783db498943683cdb56cdb6e96e3494c75f2c2fae6a765d2c94e97bb3e923200ba1ed6cc1bf5cc8e835ed2fda0ba1edf41ef94368f49f25428017720fe5a7298ff9e28273f317cadf2b5f2d2f2e84725e6c9b79a1e89cedcfb810726cd57251681458e85948d89dd3f67e55705f61c27db985e2c5ba72f0104593fc945a74b28288a0dc76e50e8750df8f5fbec1bf620536349729f90bf0577422fd6f61ff0a181fe59ed7fba2435d596eb5db898b9389903ed33abbf0 else 0xde088e0b211acccbdaa490c986e9e306d123f82ea26930fc9d977817c22d2b0d5cba6e842422424a2defe1438b97f11c211a187b4e47cb1ba1347e735c8c3d47a78b65cf712104020d196df8137c215828dd1c174220bc2ffadbe213bd10e65fa9bd14d1a6644b3e42e92fb914822371fbda426d048e0b211068a001f608b01782fd45f36a042545a4a811d3358292c231c152087d95829e6dc824e63e76e8c84b798e90d388c0e94b5f69a13402c785100834d0a01241a590ca4bf86a4498a0461985891a31dd21c20435f2fde57b21df23ecbc1ef958de2df1daf7423dafd19557e585921152be942f97ab6c1046b8a0f643bc212fe9ae12fe35dbb9c119c159c85e19a91172442668926753c836d879cf8abd040afb42ce57b21dc10a37080bd933fc069f422d2f59b8019168facb5a7d3565067c558ddaa1ce2843ca2b56bc43a387fc1d5ea2b99dcb34b63ce976ab5b9db4bc767178039a32d13e140a65c80d5ba8431852f6a1f19efad078370e1f3e3aced21de738473bbcf8c6873ce59526821b8f0feff29279e3a3a31dbeae717678f83f7cf83847b711a4fb4f6b177a2bbdd5a4f2faf411dc19426f35ca97f9973dfe5ea6582947aa798d572acfae2658e9ad46f932ff4a75fd690ab93cc32320f45623f3ca6f933c9b085e06a1b6525bcdca2bd37de968a902ad439fc5e4bedc42a1e156fe7574b33cb0f76df1ab)) else (if i < 93 then 0x11c22324fbd7cb5d228ca68fb5b9e38629b2ebe7062e3a593742421161b821d1b74b1b3e98b778218e0b21e38644db9517cc5bfcc5712164dc1079a14453eb60048e0ba1e0869e4219894e188adfe78d083d42c24c1ec7851008346cbe61daa7d04ea1e8f475bba18d4023c1712144434f2197bf6f84565e2e6f1233eff2d7e5852e8f90c22a8510027a4eedcac8959763dd0dc908a9bf523b328e5bdb88f072960d2bafa4b58982b10c9a4388a510cb86e95d2e0a59fe25939df98b9e86e2f362140b9114ca176ccb21f4fb846b2ef5700332440804930db16f48fd6ef8477f731523143770b12f149da83c3fc10d3424cb068e8b06d9178a3e86d0cd814083e10b2dc745a1d1b828349a36a6ad7cc10d1c1742200837f4bc0e1b9eca8b214c41e2e5c4e06848091ffd4b8a99234403cb2bf6af0462de08a57c735c080d438e8be565b321f62f5808f7ef86cf78a97e43bad065a15e21c1b84d1ec78510083484bc861b7c5ee948d6ed86b6108504c78510083daf35fd7bbdd8ed4a21dfcfbccb0ba530bb41e555f897e81b921b961d1872f14add7b21d3bf52b7859259220483be858ea4ed715c34d488e27b5f8990ca5b7965ea85708fe0bfe0a82dd25d396a8bde5f29dd1cb505b110301c6ee07ea1bbe7a82d52c2b910a2b638beded75be8dd90e0cb9beb2742742294c508c50d361b38b74d77e64268f6c729bdbc117f else (if i < 94 then 0x26d897ca8635c2dd44cf2b1961e5356afa0da9ef26e2a2d068ea8566e7221d046ef8fc1129e2dd1012c1e534fe38108c855c581242371708c142211b465d0a653a1421d623e4e22ff0afc0170a7c842281c2c142c10d5c08d16012e1f708e14f7f25f7feaa79b3d390bcdfe7bee09aa3d0ec1b9c2857844018e0bfe7b46dd990f0edcd2e02c78590e737a471ba5288e34248f20dc9296793c771210482ec0b4da7ed300270c3b7d3dd6804d03fae390aa55c075fc81f811008c70d8b0d4f98f7e64a46480ec7d5fd97e92f6028d7c1bf3810d2b54d84c58643fe3a850049bb47fc14a2c2e0b8100261f6d7e411901b3e216c392e8440c813c30892471029e487f8249a769a69338e8b069f423e2fc36f088920f80d48af4f5ea9655f08aee5d26c847583e92384373dc24a04e62bb5e911560aadbc2233099965c3ec8532459288f6797902f68592835bc76fa889f0ede444351742c15748a1d197bf1b8e112110a25f3e9ac5e746388468087c0449587c05230437702d47a1e8645eb36c208940dcc03147a15e604332c72c2fcb5fbf60d71c170834c0bed068cd0617ee0336040011e0e225102f8188103ddcd08dd0ddf43af5f23c2122a0edb8b014b2fc7108d130dc9070e64208041a7a0aed6c483d3a1afb86db47786ee8fd55f31edf30fbdd90fee640c8c0bf025f28f011388440a041192151385828b8814308041a82 else 0x03277cc2973002f345f5946ce0028106e003be8011f2c7a0716dec76f8a8b17bf45b87db6c78a7cab40bfd13189408282fe0734273ed6b0bb5117c9a37e36850be047da1cb1f571b01f2525d0f7f2e6df0081c0d3542f98aaf847bca0b1dfe062f5424606a0d791c4234d0460c1ff095eee642a8f81a6e4884f2f0771b068f408dc0fdca0666212e846823802f60a17743da69e6b810a28d183ee00bb821b910a2a146b06f7dad85d60d4da2a750f2f9214673c86a8440a0c2425e2185f27defeb2df4467045bc119c0a477d91268f438806eb0be02b7d3d2ce4cdb854d7c79f4be368a8be28164ab80fcfe72fcefa221f7fde88e2dc86c047880b4cad311b3a45c88bfa02235e1c0d9e2f94c669d2dc3d4783f585e4859253ce268fe3028106eb0be00b58e8ddf0d87435f7bb814388faa258e81963368414e21002c1fa0258081821ed34a31baa131321a610b050f45fcde4ca2194f645ed1b12ae7dce851008345c5facafb5d01a61dda0dc8050bb48c7177a6c527d2e84862f2e398492afe44010be7a36f444989d50febede424d73321c4276133e1b62bfe18d53387d1d1577d29bdbb078a18c01d7980d1c17427613c3173042ba9c1b8d10b381e30241bd89c95fc808095b8e0b04bb89e12bfd6c06a192b179a9f03242684ade0d318572d22fe4ca718110bc89c95f09f1da3af1b3814b6f2275c2b5cf291c0e2110ee))) else (if i < 98 then (if i < 96 then 0x11ea265636142364d5425d1d8c3eb8cf7db985dc086de25a1621fa007c010bcdbea11a7d0a65e5f1427e7108257143673884d47d8a11b2deddc7428d6fe06c9fcc17ca7a9e0d1c428a8f10111b582224f045e7f06ce0104af741a86af80dc008b2477868d63ff41a4ced1015f7b92fb7901bc11bf2c5b32cbd527c9e24fbe36436a4bbbda16320cba685a895939f8b85a8257cc297b09037e46776e9bbbf085fc242de503134b2ca472d9e0d3daf926284f0095fc242de103128b28f48dd174b21960d68a08e140b358c598432be13c62c97eef6fd6bb911f95b0bf9bca157cc3e623fb2615868f9aab220315be5458ce0430131fe388400dfc7f00de96b2e649f62a164040ad6be81a510578c60f886f419a1e73ec042c008cf577143fe202094fe7e5f1c4220e4e82370203405af94ed3ce133c795255e7f0137bc3731ea132fcc6f989d6e447143565d221a729ffb720b7943b6b8ca42a4a9368e8b861e386a2d932ff83a79de78ef6403e285288ff05b2af661586818a15e74cb72adfb2c273724c78550de8763a178318bf8b30ffe907c1c170df6c1f0577c2542e95c38917dd2d7378538917dd2dddc5c08a9fbe43f7cc342e962f6d5561a104a7f478bd9e1037fa166812c9bc1623660c4929babf8ca44285d1997bee696c8a5cf5c08150b1537e4cf5368f8220545f610313102b150bd0e7180f621b75c991ff18775 else (if i < 97 then 0x45a35c735c089dac267aa17735875229a2a36597fe928f1194d6f6b511382e8440a0a164d4085abc7e0d13c7b2595ee98f8a3cf2aeb4a633e2e94b0ba511382e8440a0a1644da34887af76f88691d5425efec2fafeea7d43efabed2aaba9ac9641edc99cab390bd92b2495d5a8d0340823d84b167e2bbd966de473b77035a5f411c7377c35bd423f410d217c545bc64822c4e0160d2511842f7b994914ddc908754043b150942359de7a22249f5b281b061f61e7453f44174815a803a55217f6b185d808de90b08becca6b6d51282811505eca37f808837fed3c9c0d36aff44fae67670465034a84f6d58c30f8d7ce737834cb23bc9023d0f07622b341e695caad7fc9e8cf8cfe82893c9a423411388468683b59d9b05268e575415980d50ad4883ec4c57deecb2de446f086a62dcb523b9cf0d9446837345fae47104273d914a28140d9e07a2b295946f9c0756c25f31132751e5bd9fc86e22bf3857276dacaeb1b802f60a195082b858aafdc1facae0a341875705f6e21378237a40870598a0be20662a13fe5010bd158a083bdfe72f9909cd83e853c58ee85ba845f9cba0fea1f8a85881bd2ddb96fe050ff50dc903e4ff701fc03b01070433142fe17aab9682b7c5edf8ff0f80b8464c1715149084504c32364d53ee7e13704c7e720000bd15c5c272e1f3245ec930d6f8b03a1d889ec37647e43a676275c357a3d427c80 else 0xaff0d5aab60ec3378cd0958c78ae4428dd76e51bb8104a7f4765fcf0f5bcbe453757f1951c1742c5d592a7d0f06564fc1f5662847a211da0ddf2260e08879603077c28aba16c685f9847d8790e4f2a8d822231281180ef08cd71d1c0bef5b5165a57abdbe7113e2f94f2a8b1e47044a8674348a17c5f6fa1d0577330268fa3c16743e92fb91cbde5b868f0d9002c248c108e31abc56c082964f2388468001602467857f34677b7ab71214483ca86b5d01a615d8d069be7eee96efc41e0b84078577b372442192c14dc105c8d0ba190d51e5f2df5bb5afafb7d0e24f4085c72ced1801111665f2d61dbe4715c088140c33082ef11d2787adbaed646a0c9e0b8686023acabadbcda423dab25afbc4246b4cf63fc8bade357fb764653cdd5f37a3724422b1b32b821b81ac7855c6db821b9107a577b37a4bf83ab050b715c08f5bc42564b18bfab7dc62b5de8b210cc0b8a005b9b3c8e0b211068f079a5b7ed6a6d21fa8de342880695d7badacacbb1ee6aa917ea592d35edab5589e80ca60f08c74543f1bdaf4428537fe15ec8bb7034a45c270b39178e868e582ddd3d4783ebab097eb5146feeda572b0d87100dc442c3d552bacd5c08d170b29ae8abbd85ded51294de20705c204c7fb5e4b8108a4ec49f272b7d358e8b86e22b8a0dbf261bfe7e4dc0b6e74a84b2b8a1b81a17425523a5da7bf8167f1c174220d060b39ae00b)) else (if i < 100 then (if i < 99 then 0xc2ba9ae323d444107ca1871a5e8865c3438771078103e1cdf06ea8e09b21615e44d2d59abc08c171210402d52837df237465a7b3e036435b8862e1b8a8b66e703788be5aeaaf94d72dc2e7a52743324b8476433415ab8e1b07c3fb7a22081c08b9f8e3b810020186c7335450b61c170cef064a44a72911eedbd79484705c0881b066a0443c19d0574f860a7430439a219fbeb2c489b0715c088100430b94a8f0abf544e079e19dab1d570b15c797da17acd0713535824a860a724a06e70667047b45a4465037a8646040ab197274e1abedb590b31458564b89107c19eb4053853453c9d8c716622378b5c0208bdf2944b35a46be41a6502244b59e0d2b85565ec7f88c76cbaba510cb6af588e11b282fb47c2e1412b5864f18c1abd525587c6c8e8b06aaf96c2889407b21da5fc0087904c4376cff95c308cbe7b3815ac31719af788b6c950da1a9885aee730bb911bc5a5cb0e2a73e71b5c328c439c786f4f5ecdc0b3d1e81f1e7421c0db2df502c647884f475d58caff67821e286e28ba3a15808f3ab65866a77f3ac067cf1ac9612ab2124171b72360d86df002c34fb6ac50869a1fa571785e43eb7901bc1ab05e5219e2ed4a21cdce716722378b58044c5ab8fe3a2816a5d0bbe4e9e1269563b590df117e585388468982924b35ac6d6ddbf75184628d9f8e4a3fca11ddc81a3c1f0d77a84fc3d081c57ba6d2e84d2df38 else 0x8002e12ba4b701695743080418505837acaba55448592d993e5770b5e08660048e6a21ab8564187c8684f29dd74e210e04aabd19089f213ddeb276b57643aaa0aee040a0816aeb6a6b86940a291992a253ad7dedab2dd46e6888e34208041850a07d35960dada25dadf0973a9821b85a1a294d5ffa4a0ba51bb2c671210402d56040811e73aee6dc70dc5026a8238e0f895aada0665057cbe98faf5657e34a0ab11baad3da2a268aca724f86c323201f42546329c4f2cad8925f4df219fe1ddc148c807c54a356f0752c2ca3a911a21a0c96c10ad9ab1e149face6a25a5856837c359a07b9a926b193b2b60a7f518da35ab150e62364ab87afa6304553538db32994339fa9067c010bad4428beb2d5b4c97d15c6dd9010a3684507810301f30d986760a0fb6229c4926124431dc4f255a2b0cda61a57e057ab58507ccdb31a47356004e06a2b1b8a11726fc17d09c28de00c4d538a7aa84e1b4743cb822f92d512040e84ec79718b0a770e5f4b4ac610fd7d4d21a9d7c201da2d7fe69af0249e2d615c5bc8af5022280f791cd5802fc267c8466f5732843c84802f60a134b6f5ca060e21aac1458627c2b8cdcb99847308510d58e8cd40f80ce96a334d0542545b5f6ba135434a866c3557b19037d979715c540346d8fd6af5d4e86de8ab2d9e81e3a2dafb571b6e884618e7b8a846a1f8fe4ad1e0b4b375bb1addc32144b535) else (if i < 101 then 0x37b9835bf15af822fc890720705c20500d2786522aa46c50220a383134f80ad91eaa5bbb5abba12dc445030a383194522165b520fee94b5f69a13442ba5a9aa1641c170d5443012786d40aea6aea86ac5ae3abd3c0d8c7166223b01bd8d5d80c2531e9110201a795d5563670d0f9d44b2c115836b0ac46bfb174e210a201f2d5208f40fb6b897ec485100834c080937335e7066704e70b891bbf2eb92fb7901bc1dde0aee64e2dc3d09fbedae9194eef347c0d0b0d230c574b59fdbf891988ab1123100b115ff53a768076cba1b91357f2503811a7841f7121443518d60d299d52564bd9a04184700a596df09df27dbe0c0693b7f3da29b413814388867735c26f48cfb79dda0ced6aed863602174234c080d3ba5a4aa7940c291bf20f6e08460816e270aa4983ef9450fe76da79ed14da89c02144034e3caba5e7db4eed6aed86b6101dc3214403d5705a33a4744ac990b25a32f5d23b959ea1f4d510a25a48279e4e3cab2d11bedbd7beda426d8476b53603c78510d560583b053b05570b6e4823c5e94b5f69a13442ba215d2dcdc071214403d560c029a59333837335db101d7535ea4da5d3f18dbc34b0d54e6a0675357543d6537cb5ba81565133719ffb720bb91ba8b29645a42b13f7e5167237d024576808221db380881b888588af7a1d3b40bbe50faec6db38223c080deff3210e04185020fc6a19fa6a266fe7c581 else 0xe0952f78923bb98233793077e3c37c88035445694daca859c612a66e5023a82f7ad1bf9a9e07dee4cbdc991f71232f84b371624e71f7aed045b80db7da65e8d91dba495c08d140351850c089211678c8561b7c750e2d85145c2db821182158a85e1601da133c7025077269aec4b7789017f16d5ead6f2db4465837acab65643d54114220500d0614706288a460a1e02b7dd04e5ffa4a0ba511d20de96a5d4b3b752c8b0b211068a01a0c28e0c410492ca885d457fe105fadbe7a221e227622ae46dc50346221e22b600a683ff20727f22f5ec6131c9953e342a87db585da08ed8676b5b6537b8803010614706288a460a174903c7da5851a45ba215dad6269a7f410871008548301059c1822498da016ca9de1abd508ec630bb111d8d5d80c74c1874ae6a19aa6104d049a0d34abd11c0201059c185ad960c13fb4590ab16c60598d16516520b8cf7db985dc08ee6a6e061f0ad8816a82ef96)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2757545123b1b2b05baf1b28221cadac5aabaeaa2a1e4e5029a7a8a6130a0ca4a30b4ba20908a00f9f0314059d46079c9b049e9aa199985c9758964f1f95564c9493a592524d1d9025218f8e918da98c532c208a5d892659552b248687858884835e8b828117, 0x5020486850301078306828481, 0x7068a00030489880a0b860908850584028387828101, 0xe0d0f000c8d8e8c0b8b8a0a890988088707860685058404018303028281, 0x605020103850484078386820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  (if i < 66 then (if i < 33 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xb89e36aa853288880fa17de4bf10c2deaee13f147e606b7560eafae13278b1f36f3490812fe82ad84de13e543fb3a40a0a71825662d3883284f803d10603fe0be579f880b516062ca8bfd7c53f23b3041cc89c58ba1928987e2610e7f301f1f8ff8b36eb551f475efffae3627eaff95f00b0579cdf8ac7f9b7d8c55a6c14b9688a4135e8872d4e2b28c77dfe07c67318407f715f7ab6fe41fe357aedf33d2f6e2bc6f96b36fe8c5d3cad98ef75f13f57fdfafc18175f9f1fdfe2b6d85a34cd8c125009b5c4ff8ff3e3f029d2cfa8c1fd38ec8ecc0df16c492b538579bebf67790a717fcff2f9f143cc52da1065f96c3a8b08df8bfabf4003f23432da90cee7c7ebf3cc8f6d64b238a60fe158395cd59159024a908f6215a804f9dbcc6867b4b334159861315fe52a1b3f8129be3ed383bcced92fc8baa2ff56f4fd9cbe9f3f31cf3cd177aa599a76c66aff08ab68553915eb8eacce890aaef329bac94cc19f59a9f809f2fa9ecd5950f4ff9fcdb3a5ac14d35952f5f7cfd9285d144365505c7f5747b6fe13cf7a62a77d9a13dfc46a82f3e3ff1f6782e7f93eff3abf6598eaeb3d7fcf4b7f1cceeb5ce7fcfadc12c3e171f8cfd7ff7325787d4e8992e8229b7467eff3f09cd77f9ccfff69497736d2fe7e1c7e364879fd23dad17ecf87b39fd668cfe82fe215ed737d67a278fcc61069f88b1dca86f685ee76126a836a20faf4 else 0xa1c5d65b065544516411cb33565a6e210a5381caec8f50037d9666877ec7ba2c8d2633f42b965a9b65ac4c158aa0564b29849007591625eac090562cccfaa8b2445a67515640872a086dfeb42c8b510b8b3eb52c4171a6486b4b204d759476cf5bcb03d4466a8ef6da2a4695acfe6615500f9e3eb5ec2dc5f092658a4a88942b46956c7eb720eb529e71d2225ddadb2c8047b9ce8a70c41ee560e867599468b1467b0d396a5010b1e5695b6e79c5c8af648e348e7b96f2a8cd155f259bdf58902ae9bd86248bc4475995ecbe8c43b9455d506390f80c252989dec657b2b956291f46134176105344f761dc7fd22852831a2530dfa731e6974c14f30570aaa79b15f0d4508412f65e7b9b5daaafb4df296588f67164193d762a0e510601300544c1f369ba07ecf7fb008d932c01a6986826aa49ade9fe7e0fd13dc9f23fe981d410a58c11e91aaf7c7fbfb791cfd186d63a30bec5f4976eb1121c6559e41f1375a4b18f0f604e30dd8c544c0d3590c1df2df8fbfb5762e07db6a8e2df3fa54ccc3f66954829c3b477992db88a0b9656a29628389d941f5f684e2de5ef189c4e4a0fbae0f3bc457dade0f92f94690f330ad8164b03d14274907ad03d9faffff82b26480d590a4ad99cfd45baa8cec6f333bad38ef770c5fb5d4df11ead787f4131e4eff9f7f0c47c9d8dbfa30602a58eb2c8e69d0eca4b304f3b1bfbca0fe93b1c) else (if i < 3 then 0x8a882642e0f4507eaca0394d94bf2f707a289da1c0e7f984fa9ae77fc3d15e1b02ac8aa517748366a833eef97cfdc79f7040ca610b28da9c95451aa8cfc6f30bba53888f10c5fb5d5df011a1787f8c00f2f7fc478062becfc60f51802ea58452c8e69d66e40998a79f8d63e52ff41079aa9e0eaa1b9981c1a7a54de47fc3d77e5fc3df112e606b2560b6fae1185eb1f33b0c508007a827d85de0eea8493b03887f6922b686d07cc57f410378f1bf91e7e15eac55e0c55df5f7adf83364561773e5482c850c134c2fc315e7f3b7e2f1ff154106abbe87bcfef5b7c5b996e6bfa1d2e2ac1d569caf8ac7f9577045536c05ac68ba401ba8842a4e13e8c37d7e3c8767a92c3e8e05676bfe1b60edf3fd2b5ec3e3f133b8e269c27cdf8ae759c5ebf3e33c1fafe255b1a6685a1066440ad9fdfdbd35531ace7bd282bca64f2fb3c66866d420156967f37ccf53837b3e3f46a5d4180da098cd73fe3e9dcf8f4fe54a0c57b5316b19b52c2b65d532532cf5ad1bfd2c4d299b493147e5d2c699f87076a69ae575ce3e665951f41f8abe9fefe749b4c6920c147dbf0f7fe26fe689ee9439b16e6375ce4d709d35d11dcb045f8adfb2bcbe64731613fd7f64f36cd12ed152fdfd4756894e4ad91a5b3f89df4b623a1287c43e82ff7fec089ee7fbbfceafd6a8bee69d1117fd7138af739df38a18cec3f9383c9e13c188788836746721bd62 else 0xb4b13cb57fd157f46b36115d8de5fd3e5c5a68796affa2afe897567f459a4867440c87d6b1bcb45fd14ff443ab7f2245a4738e4b0bad63796affa2afe897567f459a486744b7218ebf5869a1752c4fed5ff415fdd2eaaf4813e99c4674bff3101f4e772c6379687fa28fe877acfe88f490cee90c772c6379687fa28fe877acfe88f490ced9341487166451d64199955041c6f28e55accf3a14a32e72fbd3a8b22eeb0dd14f2db61a3a96e897d65a938550a336b2acd64475d666796829f491668a3486da92282d9226590171d41166f3170bb204e519a34f210ba3c80c69c532c85110f73c42796b3918da1388a216ab3f59040d4cfa14b24f14c017cb00c559a25c176ab1f93f0b2d454946491b14690fb2260395fbec8b8d621309b4fa3db4a8d21e438fca88b23c8dc8eb427e8bc9d23cee252aa2155f8bcd8f5021517a2fa06289f8d06ab1fb1852e50255818acf22431d8c6fb1b98628df4208b7627ae8be85fb5b9c6268b5d8b854fd7d0611f4caf95a2c523d856c174f39d240d87fed4106ab3ed17ea7688bf63da4a629cea3cc18c174ed16cfe7e8ce68bfdf67316eed174c19d146d491dad1fdfd9ec7bd62f93f0441ca41d10af82adfdfef39e423f4a03588856f19bda2554c04879642fe1951420efbb8171c09a690598a29479535f0f704fefefe8804789f0562f8f76773b4cf7f5b2252b4467b6caae0121458)) else (if i < 6 then (if i < 5 then 0x597d364c707ee96ea7a4bdccbaaccad22cccbeb2ccdb2ccb92acc89eb3b7ec25fbc8f2efc439fddfec2bdb444dbfccaa2c7fcdbeb2ac228971faeb37714d9a7f65998849ab2cc9f2afec25cbb9fdbea4e7f3634b77fefde7dbf5b9d29e523c0996743f62b8deaee7f57ad6242bb2bcc972fb29fd493fc9ea3f4925e9fc48af67b8c872cb9b2cc97e4a5fd22fb226abbf247da44596db4ce94fd27b5812fc7e74673dca8aacc9f22a4bb2dc7e4bbfd28fb2fa575249da644536538227e992f4477a3a8a73db96f9dabea76df5fceff32fb2dcf224fb277d49bfc8ea2f491f696ef323bb9e8ef824abadca8a2c6fb236ebb2dc7e4a7fd28fb2382bb324ab7f9355d22c73a4691665b5cdbf599875fa14334eda66b9ddf39cd39e65f533dbf429669438ff654da64933ed98f2255adaabacb63cb52c9f2fe9dd123f57d23b25fe7e5296c48f1fe98eec6c7427596c555664b9e54dd6665d56db4fe94ffa511667659664b9d5bfc92a699635d2348bb2dc629b7fb330ebf429669cb4cd6a8bed9ee79cf62cab9fd9a64f31a3c4f92f6b32eaa64933ed98f2255adaab2cb7da62cb53cbf2f992de2df1f34b5649ef94f8fb4959129fdb38920e497f74d7eb8eecfbb7ad77f4db73233819d1e1456c56113d1fba5b4badb46763796c7fa3cfe8b7567f46ba48e7ac22fa6d2c11f3a58596a7f62ffa8a7e69f557a48974cefc1b2b2db4 else 0xee5177d613a820823c8306fe537fd4cf208204ea7f4a4d690409cced5231297d3c8ace04c5e7f6b37a8ae22bfd6c5ccf50ff3eff040228206fe027f547fd040aa8ff280da50904308f8a45d9a1f404c5079040037d961750420579f68bfaa17e04297410409ed5bf80521ac1280d21813c9b3f2183ead9aa5f0daa67aab4847b9eabda23a87f90ea5703519cbfa000547a6a37954b91d4de409ee529413e97d23b297e1ea57751fc7da80c8a1f8f3fe99c9889feb53e2b20cfe22c4fa08200da2cccfe511fd4efb30c1288b336ab7f03a0b4cf44690471d666f3171440373bf56900ddcc94561066f73c37b5f7597d81529f0690e2fc00a354d41e2a83e2a73dceda2c7ff7443fb14e763dcde9ae67a213139b7f5be2f9b724bd5696a7314b47562b4bb75162b591d1ca721b19ad2ce77bad95e5e9c86a65c16d9378a795e5f7b432dbd6cefc6396d3c8327fb7b352cc6864b432dad6cebf5d5fdf6439952cf33a95ac5ecf7b9ef739cfbabd2cbfdbc8ea999fe964f99b4a56cf71fece715e257b673d731a598637e99a58665dd664b9a6bc9e464625cb77bd9e9934ccf24cffaf14b3cc33cf7799e59a723e33699895599e66ffa69fe9a75998d57f936ad2309b33dd89897fb732ebb2340bb3ccdbec39cbbf13e7f47fb34dd4f4cb2c7fcdb20a9c18a7bf7e13d7a4792662d2f912db7f7e9c7f675997e561f667fa977e9765) else (if i < 7 then 0x67fd247288a1feb35496c630b75fb1adf454457f41124594d0430c791341e4f0d3fab37e1225f450ff592a4b4b08a28739ce54c5e312c2e17a09b1e86780a53fc32b7d7eb75de556fb64c567ebd95474fd149cf97d3d2d31832acb43f853fd533f83fa9f524b3a67ba8510f21832a8b2bfd567f55ba83f2b4da5f329dd929eef1032c85ba8b29fd54ff543a87f2a3da573db929ecd487095d5dbf5bc9e35840cf21682ec67f553fd10ea9f4a4fe91c49af67b68518f21a42c820c87e579fd5afa185fabbd2563ab3faa9f47e4a8fa4673a86206b2183bc861242f85dfd563f8612eadf4a23690b19cc41c60aced655dd6f904abf3f65a7a9f8feaee7e9848a90feac5d8a35af08c19fb547f1fe0528424e11ec67edbccff79a675e11823f4be73dbfb79fa533ff09794548673da709edac348122d0cfdaedfcdff53cf37abd9ef73cef33358820bf57508ace7cfeae04efac67de5ec51628410a7945609529417d55dc4e555a4309217c430a8f90790ddf90ffffd7ff6fa1839affcff2ff19f26f21ff85acf9ff0cf9b790ff42d6ff0fa182ea6a1749acd55f9fb3d2fc115651958630e7efef7bfe9dcfdf53d1a8f4146f2a2e45527cd71bc849fdbf52817cd7f39c33cf067252713d47690309e411fca53ea9df40fd49e9289db3dd400279047fa94fea37507f523a4ae7748e2b8820cfa08104fe53dfd4afa0fea6b494cea4 else 0xfae7525c3adfe2831732fc6e6584d14516ea853c8d7fd7d7f5cbc88226d45f97e6d22eb29871f1e35bbc5dc86c9ef97cdc562f641d67f359741172210f23e4c29febdffa6164119c50ffe0845cdabc804be7fc2d9d83176cd9b198ad2208f5429e857ae1bff56dfd2caab009f5b709b714bd104b83986dc1d958b15d68a727fa17ea2c8828ec425e855df86d7d4f3f883a8ba2849ab1f820da9ee26cbace9e582d9b2ecc796acfbeef33086767c5f524a2c89fb2bfceda538977a812f7e1fbf77c5fcba6c5245e22f3acd777789e15e7fdfaba28265140dec44febcffa49d47f968ad23914c3e9fc0b08204fe29ff545fd02ea2f4a43e99ce90202c893f8677d51bf80fa8bd2503ad7f35d40007912ffac2fea17507f511a4a039843c1edac14e7799f7f00519617f08bfaa17e00f50fa595b48039807c37116549e451fcb53eaddf4412f5a7a595b48924e628a345cfbadf298baf6247ac7f5b144d14915791440ebfad5feb4751ff5a4a4b8b9867e9b2f4577a66f3bf661139e449fcb3beac5f44fd65e92b9d5b319c430c7911bfacffeae750ff57da4ae7cc8e8bc821863c897fd697f58b88a1feb2f495c630b7d2339b440e313451c433641ec557e46f8bd7fa4f418bb37e12f94f641539b15a7f3d2d3e4bf36790c5571a43fe0c39875be959440e31e449fcb3beac5f44fd65e92b8d616ea5673689227288216fe2a7f5))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xcbfb3ce45a86df2d6d90a70dd46b99fd006b6017ec65b935b00bf632bb96f7f95e8317f2b441f0427041f065c16ba078cf971782d73a319dd7d30be9827cdb85fcde2ed8027b995dcb7c9cd9cbf270b693d6027b995ddb44f45ae6c197855ccbc4fc63f60bb9bd4cbd96f7395ba9c038bfb797a9d732139fdfa72f0b5eabc46c9e5f03f75ae6eab5bccfebd7c0ae6536caf23eaba4f5a01ad8b54cff419c557a400de8022da097d1b5fc734eb7c3f3bd9ee7f83e8fc4339c53ca32cf1c724a19852ccf39bdd083c52c575f96d9f4656d8a593eb60bb6c05ed6ce7b9eb3c52c575f96d97fcbd306f9b61614b37cbd35b005f6b2cccff9745e6739a31df26a905ec877e669f65ec8b675a098e5bf70b70bf6b2f465b5ec5415d7854fc86d41de3387c5bc5e176c413d55f1ed3cdbeb53125b0b3eb2bc9df7794adaf37a3bb3f9ec383b7f646accf26ba0be2cf8b24f76ded598e559e6f9acfa32499cd598e5f55aa0beac9ee322b398e5ebdb92f66a602f6bb7d72724bab72c7208b33cce20e5dedae9f5d4802ed0027a5991bdebe97caf4f54da418eea9750ff2b3da8b755f1ccb39da6c82b457dc839f36c3af3b92e643d8c12f276ae9c5795ed42a2d2123a082378212f2378e1d7f555fd34ca08a326d4bf26ecd2f6022a2d63ee60fe355decfa2796cb4e2fb471f1169f673d7f670da38b2c422ee465fcba7eae1f4616e984 else 0x509c680685de1b05c157eabe4b3463203729413483800f548fca18cf3554f906951112535519bcaf55a0163ecd14a639dfc6f83b0cf85f47f714ddbf900c13f610c5d49bec5faa8011a2191a7199ea8081a9aa3cede86ec02b345ed94db8064c595155d491dad1fdfdfee7bf5403692bcae882a71916f9fe7eaf52be4c34e34129abfaacae279b71cfd2df007fab1cddbfd5fd1ea315fe55bd70ec0227c01411434c17b5f0f714fefefea828789f4d42f9f77fea8479fea658e801d74985a5a8682a134e4be5c72a9ad354f974c67d85d35269402a7c9e4fa9af283cff8d4e7613d883a59dc69f41408aa8411e5aefeff7f73bed947f40109f2eb21ef45138fb1925a4930a35a619f353ba534f24bcdfd51e23bc7f229a91bfe745981fbfa700a59902940de19d26ca83303fae1d1ff93965b076aca7986aa3cff060c7e7d002e5bf51edd8d81fda1a7e47610db6d60c8e31fe059c5bb0730529f8844ac06e0fb7a39a11718560fb7888df9003ff8a1a781e66602da005ae0fe7b302135804f820ce1bf0e3f1ff820aeaeb67e4671070e0e7f79a0b709c07c4e33c007fb165f0a2c3f3fddd46fecfbe7de97f36afe1772ff2dadfa7dfbbf8f4fb3eababcd5c2e35164e8f67dde977360dcb0e3bb293986bcbe631e9f9fb40bd96f93c7d902ec8777a217d599e3e481ba417d205e9cbd26ba3588317822fcb830d8217822f0b5e) else (if i < 11 then 0x52ba896d14808d541f35f1bbaa9866f89795e7611af61d6a8632f5f724fc47653686301981ad871ee0eae825cee75de2f1ffac3a74529fa9bcfef56fe1cca2f9275557a8b29fc4b9483cce7fa81276b0711aa1aba84aaaa60ae1155435759f1fcf61154de16314385bf34fea649fef4d780d8fc73faa84afa0e67b129e1f89d7e7c7793e16e143d80eba720a0fb01ebabfbf27a843c379cfca291ff1aba3774785543b81b0529ae77bbe76bae7f3e30fad1d15537d34cff9fb743e3ff6c80c0cd7e78e74a3da28efa2dba8831c3f5da85a4ad745f306532307680cc187b3f38d94d739fb8fb219f48f41dfcff7b302d31d25baa0eff7610bbea40a9a224fb0c91d754e09b8ce11741e10b043fc8df2fa89e6ec03fd3fa2794e7f38b0a1fefe1131d0b990d31deb15f87d02d308fc803580ff7f5c00cff3fd5fe70f44505ff33e40813f0ee775ae733e80e13c9c8fc3e31900fe455f34af3b75b505aa23400d2a539df22823efa38d2e152b5619fa7bd5a20e01fc08b5aa0f815fa012c52941b9aa5119b5a62a52dea3520549404394a902f9d22435a94269aaa38cf937da1425854f37958897b691a21ce5a98e32ee3423cf521ea62a95c16b8f51dda8cfa9be9af874d3a74a54260922d78df92ff5a8a6a2191dda278ebdbec2c8856a609b127eb03a453302f62ec52840759491a78868467e37e6040dd1bd54912a03839f5f else 0x229507c00f508252d4a70849568dea1a90282529efa350d92a5280d2519450a90284a0250a53b3a2d5a3f9373a54ae2a0dfc7ba85721e2a56dd4a9423a75cfdb9527a852bcf632b5ea6ed457d4a63429fc7be801e9d26f64b79a0490d7a2eec6fc96fa2890122d68ba10f60ea5e82267e9373498aa32917c6a8a0ac2b0372a4382d5a2fc4595af45e5eb8d14add63d404245c2df8df93fc52b43ef616a0380efe36edc370a24535cb1fae06b55af3c8dd71b73ed573e517d7289afaffb44ddbf9507e9c7dd1873d4dfd7a94d34397f3710eae92119fece2ad6cf6eb3d34327f500fbbd0f817da60a1411572b4803f015e4c2f315721fd8eff7b51a27c806be835c426e21cf85dcdfefd5bab7917f5f87f1cea21f3c34c9f7f77ba5f2ed324c6ba704fbef413e101102c07d142aff83dc5d85ed631a1801be871ae23b2b4684f177c0f8fbfbffcae17d866bb07fff4105fbfc1302e0fd20d81b1402072a30f6feba80fcf0eb2b3f0e4cf30b48fe2e18bfbe966105c6e779c0ea6b9e7f59057b847ee010f6babab22eac6758f77cbefee307e5c33bebcde97eccd9145e5c591acf9feb7e4f3daa0cdeefcf9c1e1506efffaa4bf97bfe515d309fa5f19f0a538cde5d85cae6bdc2caef305f2d8d51f2f3fa53e9517f75ad65659d7afe8aa62affb26af6fb1a7e5a611eb6d61d26c90f37ca849dbf940e73388e56c02f39bda455b3)) else (if i < 14 then (if i < 13 then 0xf43f7c875fa316d5df411b34432d9a7fd1fc840ee037c4708717f6076d1af015cafbac95d8b66ef3ed7d1afc0cb5284615ca5394a41cfd0bffe0d7a84941ca50fd53e4a03562d022b5687e493da2f8f5d18426e99ee7137b8dea4392f8f5d102e77794a20885d81fb2031bf618e569a37c76d07b033f33e87d81bf3fc806fc380bee0855a8472d4a5186f21855a9487fc32ff839ca52936294a108d5bf460f1a24038d528e5294a10a4568fe4a49baf854928556a942f73cb7d883547f52c5a7921c387fa41a5142143ab14be40842ec3d4a51862a14a13c8594cf117a87e0e767f4a07707febe2133f029cad0f87ea155d0135a8438f3e183dbe00e17b47988a6c63214a14754a1cc3bf489f257e0085fd0c30e7e86f23f94092ae8c4fef508fc40730316e84cc00a45a841cf6a7986fe836ff02b547f032dd0394b40bfd506987fb5043528ad9647e82ff8033f41354b4057b5815b11ef34ad4109ca23f4177c82dfa0fa13e880ce020c87d3d970c05da000e509fa07bec02f50fd053440e71c27a84001ca1bf413fc819fa0fa0fa880ce01372f8e7f2340092a50dea09fe007fc0605a8fe043aa0019ad302779705dc005cc453b5ec3b407de405fa057ec00f50fd031440e72efbc554701e21e47dfc00ffd7cfa3febf3495ce21f822afb88f0eb5284f410a549ceac8f368234bf96a905c55e82f568c7294a15f9f06a283 else 0xb197a84b552a52fe2fbda67c97366285bb44e974bd8ed15ed0e3fcdde2ae4bdc09c1d64cb5d0fb817fbad0bb81f765a285def5bcffa36d96a942f57cf7a84c45aa50f85dcff5996694336594491d514659f374a674a474a1b7032bd5ecfe1bd94859caab5433d948b6d0c59df7f95ef374a4e0426f0adef3dc167a67fe336df3ace3395fdf99e769aa34138d440b85df09f1f31cf72887e094d1361f72de255b28ef798fb294f739cfad9d94e7e86e236d339ff99b460a77b46f0eb6294d4dca5fd347da72ecbfd0bcb1d348b4d0769b1adaa52afda4f1c5fddee69c59ca9aa72b65fd4a39ad94c1c7348ff30c9e561abf13e3e77991f3713edf5dca528ec1e72ff2389f165aa52ce55dfa31bec5ef5295ea8fa1173a5bdc15a4e0bfd09f1fe7df556ad25f8a52e6597a4cf967f08b2ff0308b5fa5fc2d25860a9cd8bffe825b28a067549042e7f0c4cdc01635294fd23ff1197e939254e77c8b9e1005bc9db8b729b1e7355204eb37cac359c795460a6ff32fd247cafc218d25728442e47cd83bb04739aa511ea43fe243fc1ed51f421fb446b3c31dde6643dca31ac5e823e5e819651ea49794ff048ff8020f83f83dca1f524aa8c089fdeb233884027ac6031d34cfb9e17e87b70bac518afe518c32cfd143ca3f823f7c818739fc1ae5ef282154e0c4fef50fdc41013da3810b9aa2fc15e5fc5ed00f58a31865a845798e52) else (if i < 15 then 0xa32289fdeb73b88c023ce363e1f0464b35dbb026d77cfefd4ed3ec228dcd504663f81c862ab95435ff12bb305b320b5b957fa99f654f4f657e9f2b39f3f1acb24f61a8f294fc4e278a86aa5399ca4bf5abfc941faafaa7288ace27773a4de24a952a5499ca3bf5a37c939faa4e55aafe2baaa2730a8d429fc426716e3b5529b5b14f95a9b4b1cc43f5aaf25fe1295fe06128bf53f9a34a151538b17f7d0a475140cf38a189e639bfadb1f1b684a1ea54a62a15a9bc54bfca4ff9a1aa54a3ea9fa2289aa94acd4fea7d42bfd326f18f2ab9eb246d8ef081ea5366cddc7ecafb8bca114e3f6d33e4072a33eb8b9a477886fc40e589fa477ec80f547d8bb421f73641f67cf72952850a549ea85035ea1ff9203f51a5aa549fea9fa9114d5489766a7e549152f994548a86ea9ee7297ba22acaa7a44e389b68c94e924728b207aa4ff97a480b72e7079da7acf799ff2941f8363f7ea01295a73ee5850a55a4aaf48bfc90dfa852652a5055aa7fa148b45123daa944cd8faa522abf964ad150ddf33c656f547d5328bf9612e1fca40a75a2267b4926e1c7dea83ce529a97c2ed13b093f8fe85d84bf0fc920fcf83f5590fcc1e73d786f114b50817e63790a549d4ad4a5bc5045ea53957e91fff1f314a94275a94af54fd487e629441bd5a5f92305aae45350121aa92e15e99ee7257b9eea8722f914d408e7ff442b8968c80e923fe8 else 0xed1260f1fd0f4d55cd5d0a6f7deeb9de73bf79dadce1c315ad7c365dcfaed76933dff9ce9a5b5aefbce7e9746e734aeb9d9f6bd6e194563ecf9c1faeccac9f6bd6e199f3cb15ae3c5dffced7f9e5aabf8ee6e83cdb47f9dca62b5ccfab5c99b7eb7be5efc379bec0c3767ebaf2df953d2a7062ff7a1ebea3809ea1c31c9d49d8a83c5c7fce27f98d0a57adf34cc2e71b957367cd5ead6865d6cc2dad6de2ec7f6bc6e194d67b9b36bf5a9959ffd68cc3d3e6572befd68ff36d7eb7aa55e72d0effb669b366ef56b9aa95a7ab5ee18ad6bff3717eb7f295ae68d5bf5d38da2d1d8dd7fcbdcaf5f3692e1fad57b4ee79eeb377abf67c9a8b87f38eeaec391987367bb4f2f57a4d4bc30df61f752b4dd1ca521eae6a35ebcff9383f5cddca52b3ea9fa31b9aa6f96be17c1bcd52b3ee35bc6ee44c53b64b17f7364bdb2c0d9d2b70aaaaa8ed0cffb4a86ddea78a8adae6fd2b129555a4aa5a894a7fa2983b4deab3967ae79c2e95f971d25b957a278ce6f556b2d2a2de28cca414b3fb3fd5ac3c5af556b3aca83ceff3bde6c10a1695f73cb7a232ffaef23715f5ceb70bf3f59dafe9ccf370bd2bbdd52b2aeafd8954ee7adafaa9ea166d95ad57f5b76a2b5a91f9a7fa5cd1ead4bbaeec5395c35594a6ca1327d3561feb7d138fd3f5f47a99f685b9ca56a93e57b73e55e6c57a5cf9e770992f32ece517ab59b9ca1fd7cf7a57a9)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x309d692187b5c1ba0c6b33db2115f2896448e621f2aceb1579d695ff623cb12ff030c47e87bc77e58fc87b572aa60227f6af4f8c23a6809e71180dd339dfbab680b14232a45f7987a875fd887dc37e875488dd557fc4f4309deb86b5b3d555df02c62706fdbabad4af064990bc421ac4eafa0dfb18bf5f15d220edaae1f91f85bb9425c0f87e1916d70b6be77f5c27aca5baeaeff93dcec1da0c6ccf2b207906eb830a539ee9fcfd7e0bc63a7eccee2920e1dfb57dd7f30f900724f37ff5ae19580c58beff4773f61e06bedf8ad487b05081ca7bf5c37c915fa8fa8b6888ce85ca6caf0295f7eb07ecc3fc5ed51f4643740ed436d3e9fcdf01d2af5ee505f20bf603fb0152ffc01430edd55c6172789b99e27ef52accf200f903fb80fd7ed51f3085d1b956bc331c20bd0ab378f52b2f907efd82fdc07e80d43f3085d178f56baea2573df1f302ecce1fb6662bcdb4cdbf5ff9ca03e40fec03f6fb557fc0f447e79a699ce100e957bef202f905fb81fd00a97f600a98ce34d34f3b4e1fb627ce57bc1e907a65deaf0f247fc138605fe0613f3f5ff9ffcac054e0c4fef580f11f05f40c1ff6689e7399b61dec57bee254af78e501f207f601fbfd8a53bde2557fc0f447eb3597a9ded16ee3e413f7c4c9431748bc02a45ff56a579e20f9aad73fd817ec1748bfead5aefad74b30a5bd7a3440fa55af78cd7f69fe4781c16f0c83 else 0x196213e515aa1fd65640eca3ba616d12463748bd82485389f2eff580ac276c9fd6957d5d3e3b0584eaa2aae8a3fa55f5beaade396d4e688db5dde6ffa88a951f67b1d2db9cc7e93a9594e12ad6f88df1b05bab6bde264e7db7f2fcff560ef3acf563551a2bc7f934567e93adae14e675909c43f5c6f2713e9dd93ceb7966f3f49cdbcceb658da5b736cc56b5f21b3e6f93e7fcfa94d1626536ebd79a6dd894f91552ad62e5d9fa6fbecdaf56b7ea6fa3323a574bad2b53d18f90ad62e5e1fa73fecdcf56fd6f5446e7ac672b5cc5cadb55ac605d3fcfbff91992ad62d55df52fd6615a63e5e87ca3735da64debdaea622cfe459511445eac5fe6ebfa65d45f97c6d239ebd92a561941e4e152ebfa73fecdcf5610f5bf51192d2388395cbaf87aacd6eaca70fe7e67cd53887019d92ad62792211f2bf30e7945f25f8c23f6451ea6eb9751acfc0ff958a9988a9cd8bf1e31ae4b813de330dee89cad9b3c966985756586142b5b7987fc88fdc37e8664abfe87a98ccec5dadeb46a5d19fe422992ad12e9900cc95ba4437ec6fe623f453a84eeaa7f872ca6f4901b2d910e99b3f58e9762703eb1385faf23d65a5ddbc37266e76d8eb3f90ce9905f2444322f915724ffc5b8625fe46187fd12c990fc15794392311539b17ffd625c3105f68cc48898ce739d0f6b857519c60ea9903c443224a4ae3fb18fd8ef900c09de557fc4d4) else (if i < 19 then 0x359677cae8de1acbb944e9476963b638fe8a120548bae8236a2cc3254a52baa8b14c4c52aaf2139528490192ae54f52863b93e8d59da5325148b73a6314b13ca3c2594630a413d594222a48442984150cca8a708658d57663b94bf25a91f653e4f4b4aebca74bed3aad28ff2b4a43420695d6955e9476963a058e967f7f93220c18f4098cd8b950624ad2bd30fca02621fe5c5aa922c20569755651f5963799fef354f0312ac2bf851b0b1bc575fd9a13cad2bd3efbc54f756977d648dd57383573fcad5aad48ff2fe5d5540ac2afb288f5605c4aab28fde490127ca969ac47cb8d249f7d794ab1fa98dd5f39e4a967f5dea47f9d56555a91fa98de5c61efc28afa2def76955c18f828d6930ec7e94bb1f65ae7e94f7e84779a2eca30c7fa634d94779a2ee1bfbaacb3eb2c6de79c1e6896a906d5eaba40a087d648d21f0258dc3db77e699caeb95a50e552a890242755155f4113596a9f08328513ee7fb34c7da2966d453524d34519e2dabcbaab28ff29ef7aa5ddbbccf79ce5f080d91a701513ff268337d13d529f34285b7e9473ab41054134d94f74a65b7805855f6d17b7de6f36ddee76935e5e5da66f853a935e56a55316dde336fa15a53ae56952a7cacaca63c5656557d7d1ab06fc8b642db08c9f579dee7a5ca709ef79c160a9160e5616c3e3bcece6f88d5a44e9467ad2af523c4dacc5b4dea44b955a57e9487c5 else 0x6479af7e98afea17597d354970b71e24a4bdc87acb4bf8557d49bfc8ea2f4921e99cf97cfbdf8a2c2fe157f525fd9af7128a2cefd50ff355fd12eaaf4a25e99ce3128a2cefd50ff355fd12eaaf4a25e99c90f85e95d05b91e5c58a9076fd321fe6472b43ead5abfa17ab46b3a54af315ad12e627245e877dcaab308d907b9e17b667ab7eaf9f4f79c970fe5dc5f2d19e9d27df10d29eaddef274573ef3e8fd869f6bf42ec3dfc36449fcb81ee42237b577074536cef7161ebfbbd98a9078a548b1f268f5aa46eaf5e7abe647ebe6b72b4472a4455255f36cf168bb0ad31e89910c292155f3bf8a90c43e2504467b15224576cff31281d9db55df91fa0ab24f09b9e1fc8d648baa7a4c0bdb23c4b1ccc376f5ec35d25baaf294573ef768bcee8ef1f32fd298de6ff86cdd339617e353643cd7fc62b1627a9fd8a7b1e6c35858fd0fefb3f7ec3cf5377b0d656218b883f07bc54d93b657d1ca56aa2a95a7bc581912af5fe6c3fc768548be7a95a7fa178b47db55a31112ad4ae5697e43ea95d8a7bd0ed30ca9d43dcf0fdbdb55df57619ff692e1fcbc8a453dfda8cfde937978b367ab5279cad35df9cca3f74addf0f3bfaad1bb0c7f0f936ba915be52791abfa7f52aedc9ef86efef79cad37d7db71e36b1e76d1db9dfdbf94585df2370fec34d089a1acbac92aaaeaaaa3eaac61af8a775a555a58de53d359649ca24515d5415)) else (if i < 22 then (if i < 21 then 0x5464ed6eaecfac77b3da49b99dd4cd0dbeb6eba49c4ecaccf34a27e5dbddbcf8ebbb796eeff32f5189324d59ca7bf5c3fc8d9fa6fa6fe885cef57a76c71f599ab2d4abbc58bfccdff869aaff865e689ab234bf25189bc4dd88b7db0b3729f8f656c19dbbdd7a3dd76feb69ca52934a9437ea27f91b3f4df5dfd00b9db75b8ab6aed066bb51696a52894294f72a4b3fcc27f98daa3f896e6888e6f6854e612bb4096e4a8a9b94a646952844459667295ec50ad11fa28b4f1151fc5ed52b5b4daa799660b4571bdaae3415d9fcbca2e5f329ad1e8d5788ee791ea29ebd57f56df17c4aeb82f3c7cad28dd6ec3219861411c9dea822cbd357f90ca377127eded0fb057f4f9115f8221be7dd7c821e22496e42ba33cf9cbe65cdb39dd7b3bedff976a38a2c2fd1aff025fddaae27a4bd444dca5289f42a4f536fed8a5791fdf5daf8c552f8692a518ca448cda3b5a1d9a2d01a69910849d3fc6ff952f8d417242d5186f4d6a47b9e8788c29eadfa8cd4448e7deaab86f3ef8a5663fab3e78b27df305b177b8cf496a53cdd95cf3cdaae7b63fcfc8a30a6f71a3e5af78b65c5f81219cf35af589c98de1ff6e9abb930fed4fbf03d3bcf7e535fb3cb1026568025fd37242d5176f3cc6d64f60d156b6edff223ab3432fa560ff2cf5531cf7be659423eabdaeb5b37256991e5ff5fff2a89a791659e73e6f9709690abcaf994a40d9450 else 0x921ea991bc487ec97e643f48ea1f9942a6f3d6317dde66bb476a240f923fb20fd9ef91fa43a68ee9bc9deb7332e6f6488bd4481e247f641fb2df23f5874c19d31a6991d9b19b3178db4ec5e268452b5aeffc447aa446a2d5227990fc917dc87e8fd41f32754ce76db4186b739b8bd92d92223592f7c80fd967ecb748fd19d3c5b445e67abe5e11c7eec6f68cddf5c5f454cc4d9112c95be467ec2ff653a4fe8ba9625a22b362f97ebd7aa13096c41f2b42229597c8afd82fec4748fd0bd3129ddff5dc462a454aa445f21a899108f91dfb8bfd14a9ff62aa98a64889cc8ddd9f0863f76277617a848c7f926270767b24454aa446f220899116f923fb90fd1ea991fa43a68b6989d4488ca4c8fc8dccf57f530cfe44ba8fd98eddf77fb731b8cb58fd625cb17d1ec687dbedfa8ffe86b46bdca7d50db7ebf9aad7b39baf70781bcec4eadbddbc5ecf6e7edfede68fbeaf768fdbeed6bbdb5c9f222512af7ae52d12223f637fb19f22f55f4c15d33931bbc77d5e3e76cf3e79e076e5f1fa7b3ecfafdbf73bef2552af0cc957bcda95a74888fc8b7dc57e8a9448fd17531fcd57bdda352bf613d3fbfd617761fbcf1df6b9b73dfa9d07ce1a3742a295af7ac5ab5d7986c4eb3fec17f623a4fe85698de6ab5eed8ad6fcbbda3ff73b7de0768ffbb678ec1bb7e64e99b8ddde52b8ed6d37eba41a59770bc3bf49e36c52b6df52969a) else (if i < 23 then 0x914a898dc41aa271e73deb39df6b9e79d669a6bb35a44cf2dc1a6263e56fcddcbc8c7f4aaa215992d348a821efcbdafc4c32cf12cd7899544a098d841a42633d2779bb3337cfd99d9bfdcbeefcd8b2faf7646e9e197e49f26ce799cf692239995b25914a92dc324e13e94e66a76339cf70deb686b4b39e8fabc41a9279cfb39bd74896e47dae91ed7ccfb36b254993bc46ee3692f7666ee6efef9c337f6fdf86bcbb99d1920a93fc6d0d69cf99e5b4891f93cc337f5343325fad244993fc4d23a1868437cb29cafd80bc5ecf7b9ee33949f23a8da49ea2f80292244df2f53492f59be5ccac6d9334499248854997e49cf1ee7dfc5ebf197f48ee9ad5d348a821f5ee5f12cecc7e63e66665da253d32e7a3242fbb334bf2b764c6ecd7ffafedbf8eff9f3e522fe3e9236959ce3cdb79ce796ef3cae27cbef3dce6dd7cbeab244a72cbf87c6579ce2764da235512257996fc977dcb7e95d4df32ad4ce71e99ebd98e922ac9b3e4bfec57f6b3244aea7f995aa651326f2bbb29e364fc1b9279364992e451f257f629fb4d527fca74329d33df24499247c95fd9a7ec3749fd29d3c974ce77034d92247994fc957dca7e93d49f329d4ce7dc264994e44df253f627fb4d9224352be395323e27e39992ededfa5c5f0f99db233964ffaff49127150eb723638ffc2399afef7e23734216afefdebfffedbe3a0633c6bc1baf7865f81709 else 0xc1dc461aafb07ea44a23e5f9e799673e6f673a525295979657e294d03425d6cedfc7f977ba5ba43c55ffca97f835ef3452375242a5545295674aafb4ca7fda2feda74ab0d44aa6444afd3b65354d95d43457422552e67f255662fb9415d8b45722e59ee7b0eda952bf95d73e650535cebf4aa7b8a6adedace5d5a8da5e2a9192a7aae4f36a7a578d9f2929a9e91d35fe9e92725a5ee1c7e954956667686da6a44aa7444aa3044a1e2ab9522a8512287f6affb41f2a99d22a8d52288152ff580994d434542828ab69ad344aa104cafcaea40a0d858272daaf6fca6bcc954869947b7e1acf94d7f650a1a0d45f8586e2daa7aa3c28ad71fe546828ace96a3b0d45b5fca0a4c650416d2f9546299440c9afff5354e3a9f15bd4ea4fdb77b7f976b7b4f84399d73f295bd3349df4519ed2e3d25cd2ec3cbd1ded4ebfc7e3377d249a7bcf67decde7fa1c578c7c37b4364163dff57afb339ed7f076fc6fe1fafaf076aedb77bb5e7fafcfd7d7c3ff16f64c6f6be6b6ebe17a6eefdb96b93556b852520da9b1da93ddb6f827adb88f928c126a088d25d99df70c29927ae6eb4552cf76b748ba397e4dd2244a8a24438a352b66f3ec2277ae4f92cc742275573b671a2a9f765737c79934914cc7dc2449da084da45d5f49db323721d32a491b92a72949479236241deb1769bf197335b849f3dce659cf936a76ff8be46923b1869429ef))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x5f53cf74ae937abd4ed48fb29b2cc1522cbd922b79b3fcb4fdd97eb2e44afd67d3d834586265eeca66c716c3d696c9b3f29add9a9bacf16552265926f53269e7fa5c89159b49ab9449de2b3f6cffb59f2bf57f4d5bd3b94cca8466c25a5b26b99a1d2bad922a65522a79aefcaffdd67eacd4bf35654de7d5dc32795454b3537313b5b8545a255642254f9564e9157a4aa7fcab7dd57eae544bb1940a3da553ea9f2aaf69aeb0a6c1d22af4944e99eb2c7596fab4d846daf467998dc972af8dd3c667db73a57e2cb1fd0acb6a9cff9554914d63db61cbafb1b53d56e8299de21a5f5bc967d7f4de1a3fb3a6f7d5f87bd5726afc989e92b7e0dda495506bf334ba9ea73703615e4d496fd6ee60a59fee79db6e564f67beb6df509e13acd414ba1995f4be9b65fe9912a737e53965deaea7e5316177bac33e605e0d19b07ea14a0de59fa1acf97c101b30439453a654a841f24ef951fba7fd4ca9ff696aa00d52a1b94d586ca027273edd6679857e83cfe9d7bcd3cddaa5d2290d122a9992a74a856a2553fed5be6abf558aa5574a2553ea9f2a99c29ac60a3505350d9656e9944c99bf50ae505364fbd4156a8a81164b85ee792edb1e2bd494faafc4f6a92b6fca6a9cbf9554814d5fdb5dcb6f4a6b246c8f9506e9944cc9d356f2d935bdb7c6cface93d5356e3ef55cba9f199324ed233463e9daea376bfdbeff7697496e6e629 else 0x374ce61fcc4cdc178eff59b35f1aa660f288f98bfbc4fd86a93f712a9cced96d9882c923e62fee13f71ba6fec4a9703ad7b39dff5d0a266f989fb82fdc2f983a0f670b77d7e70c6ecf81cb79766bfedb7ac0f44b5e30bf703fb81f30f50f4e81d3795bdffec676c0f44bbee405f30bf783fb0153ffe014389de7faf6373ddffd922f34511e307f701fb8df2ff5074e7fd3b9feaed769a2ec064cbfe44bbde405f30bf783fb01132ff50f4e81d37899ebdddff6f773ddb77dbd373779e39bd4a4eeb649992ffd4227c54bbbd04979c0d4cb1fdcffed074cbed43f38054ee7dfbe6f7aa793b6bde9bce974d26ed4cd6d977a49972c973c5f0a265efedf3e6fbf5d12265feadf2fbc69bbf8a601337f30f532dcafbd08a70573cf73e1f676a9c1fdda0b709c7f53dff6de326fdc6dcf97cb5d373e73bbdba55ed2a55cc225cf97828997ffb7cfdb6f9784c9976ea97fbff0a6ede29b064cb7cc1f4cbd0cf7692fc269c184cb3dcf85dbdba506f7692fc071fe4d7ddb7bcbbc71b73d5cba259fd76dff5bb6dddcecfcfd8d9b9bb7d165522675957a4a99e4df2ae3efa455b24e5aa553caa46b1b6bab6f673bb3dece9a6f69a35d25b7ab74b7b33136fe61c9f39e8f5336378f8d99e77495f6bfd286cdddbe46cf7e99e4d9bdcfbf53e82939fe5372a54ef25ef961fbaffd5ca9ff6bea99ceb9cd953a117e94f7ca0fdb7fede74afd) else (if i < 27 then 0x15e5a473fa12bb6d966579a97e95cfe9b759fd39e9259de7cc6c67d96fd631a5ca5be667ee23f73ba6fec8a98ace34556e3b26665a26af9996f99dfbc8fd8ea9993a37c7eb1b39fe99c98e99dbcec5db39dd1ccf93b93897db67e5f6dd6d7dbe4f2e2e99bc864c55ee535e7972718edf79bef3ece6f7e39c331f2397ef8f635eaf677bceebf5ec764cc6e4c8e5fa3b7ddc3e7bb4ce1913af7ade313f72ffb89f31f53f4e7b74decedb7865bb63322646f290f993fbc8fd8ea93f727a9cce736d2c67fec46f2b46f29567cc7fdc6fecc748fd1bd31f9deb0bdca6285f694df218f91bfb0b3f465254ffc6f447e76dd5244616e2fa385fd9cd9814e51df323f78ffb1953ffe37441676a0c55745cbc1067376342a663529497ccafdc3fee974cc6d45f394d4ee7798b1c7d7f1cbd5d88b35db7f7f5fc53143219a37e94a74cc974ccbfdc4fee874cfd93d3e334643266562eaebf29c9ddc8e9f6d17171deb81d13322d9332d9ca983c664a2663fee63e723f6652a66332a6fe19d39c526392d39649998e991f99f79b397abebf94a4978bdfd67ae5e839b9fdf6266e67ab8d5cbc4d1f1727717cbdbdbe7ebf6dbfdfdbdcec8659ffb8b4eff7f7366f9c5e9c9b6fdfdbedf63d716edda5db0d8e3fc5ec9eeed2cd7be607d32e593001d32ed92fd9cdf559d302935b60de79cf5760720a4ce6799f5360b29e794e81a9d7f3f914ee else 0x69d2caa487b1b1da3daca4793abb796ef3ac53caee9f579e5699aac953a54a6395b1c3b4ade37922ec599fef354f7ae89ed7fbf730cc31cfed30e9bc660affd27c3579da65f25599fc4d95a1c3e43d5479e699af95590f331e1f705b95c950fea6cad061de9af7757c9c1f1fd0d9cda93299674e95c97b136f286b722a0d55e63a3a4febdaaf26f3ca8c753c6bde954a4395a1c3dcf32e6676bb4ba8a3a5a3df947746f7dfcde96f55364d18e7d9ce739c77bb598f99bc395edfe64dce739bd783a6be3eef39e55534798fd74c0dd9cdb295c76bbd55e6c69e33ffd3e45499cc769bc54ce6ef7ab6c66faa4c9a3a666e8979bd9ef72acbebf5dc764dd6b459d5444dfed6bc328fcdf6a71967a763b7ff61e6ed753b55a6fed45877dfabb3efa98b733a4d9a54f9cd52ba38a18bb3687a26cf7cba5ffff19ff2d7f7ff5355aa743c55258f2eff66db7c4ee862e6d832397339331fcf79e59879e6f94ce7d9ed999629991c3a3ecf5c1ee795cbb99a96cc2ff3aa044dcfe445f34bf7a3fb4153ffe8143a9de933d0e9d90e9a9ec98be697ee47f783a6fed129743a97cc3ce77377cfe44c1e347f741fbadf33f5874e9fd339ed1cbb35933379cffcd07de77ecfd44cfda1d3e7742e99f4ec1c5d4fe6ec96a9993c673ae67fee33f773a665eaff9c3aa73348529abb99cbea82f55de4b20a39f13f4ca9da2cef981fb9aff24b557f)) else (if i < 30 then (if i < 29 then 0x2c87499e3699d979cf334b31e99bbc899bfcbd69ff2cf0f6f3777bbb3b3b01d3ba28ffd7266d5a54cff573f62b6b9e5e94f5173d3773ba76c7d345eddceee70958ceb39d36fdcab7e3f380e5763e19b44569d3af3c6efeeefe763f6deabf9d02a6733db3f457dce44dde3769f383f7bbfb7d13376953dfed36787cfebbdc9d5ddfce4e9a9dce6ac74de2e44ddae47d13388593363f78bfbbdf3799d338719336f58f9cb4014ffb866a339e564edccc0f4ee29cf7a938e169e0a4cd3dcfc3db03a79af7a938af4d969767f274bc5dbc1c1ec1fbdfed71933679efe8eeec74fafd4ee7d3dbb1899ddb377593376dd33579e0c44dd9a44dd7fce17df07ee0f44ddb944dda744dfdbb263ca5d778a775533669333f37341baa0d789f6643b5e94ee3a66dcaa66beedff1fcdb3b7adb1dff6df2b3a19f6ceff546c9e6dbdcdd79b65b29a2d1f49342d1cefe6cdaf5761ae3be9d7bd78ea731eed9b97f9ebee715e3dec5ae4debe090698e79bea92d6f0b65667cffeedee930dd7773f6966672bf4da7b7ede5eef67b9cbfdfed7bfe6d19bfd3ef767e5c2fdba6dbddcef4fc5b959de376d284ccbfeb3f3f33ab3475986c917626fe76188ad97d66260d1d26df5737ef0f4dba9dd930799f340dd3cefc6983266952a6616226c7edff6db5e324fdbe7fdfb819525f02b5457d8ddf4941e5c7edcc1292dacad77bdcced53466f2ace769 else 0x499b3c6ffeef7e773f6eeadf9d6ea773c4506db6db474c7603276fe2266df2c2f9c5fbe1fdc0a97f78fa9dce94987a77ed762d25c6393267a74ddcdc5b26cf9b9af9bffbdbfdbc499bfa7fa7dde9bcdd774eef2d73cfdc9eb8d135133869d32d79dec44dcbfcdf7de77ee1e44dcdb44cfdc5d3f074feee77a7dd5233f7fbf5dbedf7dd2d6e7bb7386733d7e66f6c9cc4499cc4096cacd75f71923ffdd51a5f9168e5bb9922d1ea579cf44a3b3582d4674dfac9d2ca2dadf63625f622e51f953cdb79dee794d63b537333cf29ad763ddfdee6623f45326be6d9ceb3fba8cca9f16d2ef6fbd5a0fcffa2cd74432545f258f95bfba9fd50a97f6aba98cef5bafa936c874a1e2b29f2b7f653fbb1122a2952df73bb35beceb1929afdd72cd666cd1e2779b66bfed1ca53e45fecd7fc5a8f134a2bdbd49776cb844a8ae469f36ff799fb2d537fe634359d2927dbc5f438c9778aa44dcb844a98e471f377f7b7fb6953ffed94399dbba9d971f2ce6c1f2aed048c6f99b809933c6f0a276de8af7efddf7de67ecb244eded05ffd024fffbe614e5ba63b0d9cf9c3899bf17ee5463c2d1cfaab5ff73c176f6f991adeafdc80c7f93bed6edf2e33c7cc76faab5f79faeb9e03d6260d9b36fd6ad6bb9d0ccc4a31c9b693ce92a77fa567b53bb152ceeef316dd5f76563bcffbffa2cb649ee74da5bfe8ac76fdfd6ee7763fcf74dae4dbf1cc) else (if i < 31 then 0xc99376f09c9d5f9d7ad9acc76677e7ab530f1bf7dc6e7b7b96bd3fbfd7a3bb99eac5ededb666924eef7eb7efdb3a7af52fe9fede9c4d99a199d4d638eb7fd63b7d3fafad9bc7bbe5e9f8228f99cd7c3eebf7bc8eff7fcfb72c71f2dbacc962e6e69f5996383f4efe38ed779748c7e68b863c3b27eab366df4925e5569cbcd6f3bbfdbdc9a938799f679ef7f915272d18bb799a8a93ce764ec5c9fb02c933cffb7c2dce3bb78d935371c8bbebf99d9b794ec5c9bfebf97b727637cf4b3fcbf2f5cc9adf669ee9bc9eefbcbdcdbc5bafe7233327c7ebf9bcf47f1cea4d3764b22c8f9cbfbc9fdc0f99fa27a79774aed0ccf990c976e464595e39bf79bfbc1f39f52f4f2fe94c2dbb94b31d39599657ce6fde2fef474efdcbd34b3a673e9f6f6a59b7722227cf9cffbc6fdeaf9cfa9ba7e5e93cdb4fe67a9267574ee3e49913398df39ff7cdfb9953399153eb3ca7cfe367f3eeb95b9e3e77c9e373bc7d5bbfbf8b770377d7fb65fdbd8e9bbbbebbbdff2deff4b61e9e7d7fe71370ec76b35eafe79fff4bdcb473db2f71b3ade73dd767cdfb835338b9787a76f30caf4de779bdbd4de07ebf64d6ccb39d67f7c199c3e3db04ee074ebfe485f38bf7c3fb8153fff014389deb2fdfb11b38799317ce2fde0fef074efdc3d3ef744ed7e92fd90e9cbc70f2e617ef87f703276f6a7aee2dc74b78f6776d76b7474cc4643d62b6e3fab8 else (if i < 32 then 0x7df97ef3144ffde9d3f97496efc7a7e86c72e74edd81ef7eafcdf6e0fb767b9bed6ed2dbdd9a499ef57be6ed7ab6bbedbcdbcd7a9ae5f56e77539b35cfdaa426adcf867f9d3c6beca4599e3bff7bbfbd1f3bf56f4f37e99cf5d849b33c77fef77e7bbf6eab26e1bc771f6bbbdb7a7d9beba92654b3aa49ae8f9d1cc973e77fefb7f763a7feede9633a6738776227cdf2dec9911fbeffdecf9dfabfa7ed6996cc8fe9dd1c49f6d8d931b76a5235ab9ae4fad6a9913c76fef63e7bbf75eacf9e3aa6733d3dc135d23a6996c74e9dfded7dc77eecd448fddb53f6344b66c7be27bddfa749667b2778d2acce5a272f9edca991d8699d5fbe0fdf2f9ede899dfacba7f16996ccf0fdf7b4ce62e71e258ec169522361f7604ff677f6d9b4a77b72e76e9db1d7e6293a89dcaed35d1bdc62cdbb99fe752a5da75b0df26f77d7e739e7dd4c677eef66edc44efe16eeedededf7c99ee64eede4bd133badf3c3f7dffbb953fff7d43d9ddbb3d9b3db99ae9dd8c973a775fef7be7bbf76eaef9eb6a7337bf73b6fb979376bede44e9de5bd133bad93c50fdf77eff74eedd41f3e7d4f67f77e7b9ac59d3df7967bef69cf77edd459eb6491e74eecb4ceffde77efe74eedd4ff3df5a47536bbf7dbd37bb7cd1e9d416ad7064feef44ed9c44e5e3c61533badf3cbf7e3fbc11336b553fff8f43dcd9db299e1e3f5bdfceae4b6fe5e8faedfe7b6 else 0xe7367032fcf3643664e8bb73557d367c9ff9fa77e6d9ec3ddbf77a0a793a9ddb7cbbfe3eddddaecff0f45dcfff7abfbd7f70f2f972ce99dd6ed6efe76c86571f38811338f13178f2e4f9e7fbf1fd5a6f52b6932778f2e6f9e9fbf3fde4a9ff7c1a9fce149ef8f46c274ff0e4cdf3d3f7e7fbc953fff9343e9debf3fc1e49eedc69541e3c7f7cffbd9f3bf57f4f4974aedf6ff0dda834e5b9f3bff7497ea3ea4fa21b3ad7df176ca7294b79a37e92bff1d354ff0dbdd0394b17fbccde5b4b8d4a539e3bff7b9fe437aafe24baa173661b95a63c77fef73ec96f54fd497443aba6b951990e9edcc993e79fefc7f783a7fef1e97b3ad7ef331d3dcd93574fee244ff0fcf6fdfa7ef4d4bf3ea54fd334bfa7bf3bf3b159baefc6d7e6bb7a9a2779f2ec899ee0f9effbf6fdeaa9bf7d4a9f36cf9cafaf6f5fe9cbf33cdfbe2bdffe8f6f9f89c195d33921122d95b3feb9fd32e69927f6f33feb7d9b5992f923325ff6fffafe6b6274e6cc5b123c219217cf2fdf8fef074ffde3d3c474ae8748a4b25d3cc19327cf3fdf97ef174ffde5d3f874ce7af0e4c5f3cbf7e3fb759ee7ac6dcfff9a9496e2099e3c79fef9be7cbf78ea2f9fc6a7f3362fa383a778f2e4c9927fbe1fdf4f9ee0a9ff7c2a9fcef1fdcbf47e9fe9e2c9923c7982e79fefcbf793a778ea3f9f5ea65932cbf7e3d3fb7b749a444b9eba8b2779f2e6091eb441eefcf4)))))) else (if i < 49 then (if i < 41 then (if i < 37 then (if i < 35 then (if i < 34 then 0x2ec5105c4d5e363dfcdafde67eccd4bf39c5d02ec590be66a612af0e2c3d40ea7fab3b5d4db2727bc86d369967a5d9d485fcf3bf266548874fcce4e5f3ebf7f3fbe153fffcb4399d331b3e319397cfafdfcfef874ffdf3d3e6747e2fbc623b7c622687bc7c7efd7e7e3f7cea9f9f36a7735d8899ecb690ee86ffee7bbd3875f27fbd7d55073fa6ceab93f9bcde9de1d33dafcfab9379f9fc3ef9f3c7f5fb821e96df0f9ffcf3c9fd54d089fdebf5e3f9a9a063e0a7c1d7e4c1d7e47a39b89aec9ed4c9c3e7cfefe3f7bba7fef8e97a1a7ccd1c5c4dbea9dbfbd5e99ef009ae262f9f5fbf8fdf2f9feea9bf7e9a9fa6af99dbf8b9e96a329de738b7d9640d9fee09ae262f9feeafdfcfef874ffdf353fc347dcd4cb3b9e9a4abc9f5ee3cb335b3fba9133679f7fcf8fdf57eead47f3dcd4e83af9983ab298c594a483775ba2787b0c9c327fffcfe7a3f7c52276cea9f9fe2a7a933d36c5a1877d763ff77766e8eb4e1d33da91336d993ae262f9f44658f4de7cf1efd3eb527bf1f3e61933db5daf3674f7e4aedc14f53276c12953d5d333f07bd35af9fb7f5ec7a704df76253a751e2c82ede8e46a7efff1a362330fd843e4a54a26cef73693ab59ab48f5fef6a5fc3fdb65e1f6f6fefdb3a7dbc72da5b9bc9fbdecede67b3ef6d769bcdb6dfe1e9ea4ceadd399d9ddfddfbfb7b7ad9364f0ea692ace7fd3d9cef77d6db81d37e else 0x1cc9911cc9f5e9533e79fbfcfcfdfd7efad47f3fd54fe757dc5287fce0f4099ff2c9dbe7e7efeff7d3a7fefb697e5aadf09929258f8f7e7637bf38d763a364539c669692f0499db2c9cbe7d7efe7f7c3a7fef9e97a3a6be73647c7e2d4299b1af97c9e996f24f3f0797df2df8fe7f76586adf753277f7c523f9549ec5f9f1f5f4f656268a77936972d25f763c75c59a411d96d3d4dc9b86c62a646f2d4f9d7fbdafdb2a9bf76da9cce9712c7dc3404974dcc54ecf1f946be58e6a9f3f9e4af1f5fefcb0cd3ee974dfeea647e2a93d8bf7e3dae9dcac4684e2b167c4dfec582af49c7728d38b637e486ac266b84160ba74ed9c44c1e3e7f7e7fbd9f3af55f4fb5d36ac54cfa9a394abadbe6dce06a52145b3605c44c80045793a78e3a9d7fbdafdd2f9b980990fa6ba7a2b45a050448bd668e920724db9cfd8084831f8545d90574bb81c5369d7435098b0e594de63ff4d00e90e06a12a3fe3e6bfa1d6ed7bc9ed9ccf337052461fdcc3366baf4eafc43e665f3f8e49f1fd7ee8b3cacb91f33f96793eba9c889fdebb5e3cda9c8313014566ec51e62c8bbf4637c58bf87fac3d2563a67fa19bad443c86af29851a7f337f7317e97ea8fa1b034f89ad9a6135c4d66f37ad62ef590c7ccdfdcc7f85daa3f86c2d2e06be6e06af21d333d84ac262f9b2ea9d3f9b5fbcdfd98a97f730a4b7b08be66ae63d8b06e9b4e7035d98a8e99) else (if i < 36 then 0x7e491420fdb5e8b16c9d842a0f963fb6efd9af93fa7ba6293a27081daa3ee575f27bf6537ea8ea9fa2203acf695ff25d277d0a551e2c7f6cdfb35f27f5f74c4134547d9a6b4a2e1e1098fa920871f4d4103d99ff35e9a7507528af93dfb39ff24355ff1445d0d97eca6da83a54445e27bf673fe587aafe298aa0737d2bcbcd6c117512aa0ee5c1d2a1bf43b17d7ac8b35f2735f74c5374ae6f11dccc7628546de475d2c6df86679f6e20fc3ae950cd3dd3140dd55c0f9a3e6d79b9298a6e236435997fc0ccebd7f45f45edb300ba910e963ac9bbe6c7eec7f683a5feb1a9671a2ce96be63a09ae26f9bbe3a77dd227af9ff4f9d3c7bf5ff5e9efc74ffad4abcf9f3efd69d5873f455f933ef71a8b0c5ccd4c2bbdb7fbb9ef6ab255dcdd76e74a7a9d29343144599e3eff7ebfd58fa1feadb492cedd1cbff37f86f489b2bc7d7efefe7e3f7deabf9f56d2b9fece6dfba44f94e5f1f3f7f7f9fbed537ffe743f4d9fb95ea1d9eee766b8ab9f5ea1499ff2c9dbe7e7efeff7d3a7fefba97e3a7773b5b87c5225ca72244f9f1cf97364bf4f1dd1ef974fcdf5d3d574ae07cdf6313727e0f24995288b921c09ae264f9f24e5883a9d3f47f6fbd411fd7ef9d45c3f5d4da32447ea35737de20e9a54495265f16bf6d86dd3495793366ccde69967bd524a82abc97f5b9f2d25e31ca9565e3ebf7effb19f23f57f4c6db45a73a5a49be1 else 0xfe40a503c19fe49fe71c47de2b779394d255e9e7c8540379a8fe947ff2339526a5fe274a4ae75a30a73fc96c4e4565fd814a45057f927fa2f2351fc9a44807de89ca541eaa3fe58ffc50252a4d4afd53f444e7ee089cfe247bd175b89e5dfc69aa6e1c69bcebc913d5fe477eaf1fc7dfae7f2fdda573055454a66e3db94d23545db2f5a43fc9e3e892ade7ef5201bd3ebd94a45d3f5499ea520f9152ff52b6f3701c6d93460abfcd26ca494caba19fd04799aa9442e962d8b41e5a4dfd2467ed35fc0e67ba1a2ab1adb3623abfa797fd42bddedde6b8decdd2cbfed236d7944355667999a5fc327be77fa59f9ea17eba0fdffffff0a7ebf6d774db742c31fbbecf399c67e6d9adb23c6cc90dae26e792c9435693ed741eb29aece6ebef83abc96ce639ce4795abcc33cf66d19f64579d4e9955596ed3c977b0d449befe1d9bbdbe673cbb33a5ad9350e5e17f787b96bbe1708a6bd3495793205a6701264ff2244ffe439f0a9487ea4ff920bf4ff50751019d33dda702e5a1fa533ec8ef53fd415440e70c75679f68a077a802c8ebe4f7eca7fc50d53f4543e99c88ec003a9687ea4ff9a17e00f50fa58874cef06c8309a06379a8fe941fea0750ff508a48e70c07d0b13c547fca0ff503a87f2845a473c264b67502e8581eaa3fe587fa01d43f9422d2b960321b40c7f250fd293fd40fa0fea11491ce0593695f329d67bde61f)) else (if i < 39 then (if i < 38 then 0x95ba9ee04ff20629d54fd8dff9e92a157da8a4d4bf543b4a53b168ae5a55aaf42773d2645994bcf07996983e74dbdd768e8c7b50e16d3db69af42759c196ea2985dbea6a326fb7331ff2933c9b6dabeb09fe245534cdc6d97ca97225b29e9fe45705bc9eccd3f583e44f18dff932c3547eba4a154c4afe837caa605292329549ec5f4f18df5199182fca9267155bb89e909fa4b054a1ca5bf5b37c955faa90a4d45f4553740ef9892e766946051baa28a9eb09fe242f95ba9e5fe5a7fc5285ca3e5452ea6f1f54145d4f8546c95633a7a8ba9ecc56645b8fad26fd49a6a394aecce79979bb9eef7af213bb7deba1d5047f92155a01a5947d42a1ca54c84ff252fd2a3fe5872a9894faa7e889ce5457db5613fc49864b15aa909fbcab37f5f393cc5bf583e44f1867f922c3547ea98249c97f553029f9a22289fdeb59b88a8ac448d1e04f4e7283d86a823f29609ef93ce42759f3998a50c84ff250fd29ffe4672a9894fa9f6881067f32db6a823fc9741c99ae677d427301af67af9fa9087daae7c83c54bf2a7f169ef2053dece4672ae0a4e48f2ae0a4a48a0a3ab17f7d0a3f5141c728d05e39e09f98621c15e411fa0b7eaf1f474852eadf4b4d69c84fe6909f9062984ed28ea38206d2f5047f9247e82ff8bd7e1c6952eadf4b4d6903e94fe67465dd90b26b3de94fd2915b5b05f46d9ced86bb694b289dd9ee3b9fa707b2 else 0x2a54497fa5541f08d3749ba1b6100dcafb9319f8135b4fba9ef727c9c2e3d271bb1eab5675215c4fde20c2f5fc3680b06f25b5fc58d5bc455974ceb28a2babebc95571ba9ee07a28ab3c5d4f56baaa8b14f206f909fbb87e172149a93f2e5da573c84ff2dd450a213fc91be427ece3fa5da449a93f2e5da529ccabdaadba9ae04fb2dd202994ab0b753dc19fe439a2aee7a7018f7d2a89b0df205d54526a4e98aed2727561ab497f3267590a3afc53868bb6f5d86ad29f64b89b27cd15f293fcfd565713fc49d6a4a9c4475993e4481722ebf9507e90bf08783d99d7c98b92ff68dcb32f338cb2df24f97792a2a94c62ff7acf38652a13e331252c5b69f2dd362e5eb89e44a417e126c991d044d6f3a1fc208f16f07a32af931725ffd1b8675f661865bf49420b2625ff4e1e2d9894144d6512fbd77bc6295399188f69c84f08cb0d42581e7713d9c2f584fc24cb87a28d73a441f226f929fb8ffd1c09494afd1f53c2740ef949769b24471a44b89ebc4e7ecf3e65bf491a244d4afd29d3c734f8933969da3d10c6abeb09fe2477e0fcaf99230df29dbcaecc9be443c95f344ed91778d8633f47f29f243d538113fbd753c61f53816310a63b9985ef74b52a6f909fb0bff3d355ff1d65d139f3e96a55de203f617fe7a7abfe3bcaa273bed3d5aa909fe40df213f6777ebad2a4d47f4759b455334babae26f8936ca7ab55b92a) else (if i < 40 then 0x5a0f4d8756433f71c42485f6abb2ac3d8fe9a599aeaa6d4edb7a64b146ca266b1b45fa88da36a7ba9eccf39da7d136b19da7591a6d80ddba2a7df2345a5d953e294b1f2da768e176aaeb490bd793ce6e9ed93cbb34906e9ea668e86ab21d5c4f11b9ad5582f279a04d6b68dba604e5ea7ac61c3c45437f42570d647535d92d22b89efc4d6d6569de4ed7a3ae265f50bd5d9f8b18e0092a5580548a96dd766eebb1d5e4c44f523e41a7849de73ba76d594f5f4adb93d74bd59ee4953326cf76e6998fd7a7f3126beb51d763ebc92ccb2fd1b69a6c5375b24d79a6c3a78d2ccb5327757865fb287d894f7f92dd22b59165ea7af277762bc17707ead3bcf2bcbe9bbe64db7a6c35e94f329196595ec3195a82dac8b280d7931729e0f5fc2103247e4849033f41351f505e3a772fd921ebc97038ff36b22c4fd03ff079fd36eacf4b2fe99ced36b22c4fd03ff079fd36eacf4b2fe99cdd36b22c41c2f5e44512aee7b70112df4ae2f5dbc89b9af3d24b3a6759ceb43100abeb49586c0f59b399e7f605cd033ce42709eb872a5d5450b6870c67fd48b3049cb07e917ac863f5b77c895fa4fa4b282c9db35da41ef258fd2d5fe217292429f59750583a87fc24bb45ea41b89e3c567fcb97f8b12a529a94fab7282c0dfe644e11753dc19fe42aba8758a9eb09ae274f415d4f703d7f5e0356fdaa5025c1fa0d8226a552aa0f9794c7b4 else 0x2ffb8804f3bc5d8dfb93901811a4bcb2062c57b6daa416c3797e25ded5b43f713f0a8991398da57e141223eff361899f18d9cd8b757f25ea27f65130463e6273abe9e4c5aa96d56a19adfd237e2dab12351dfb288d91e9fc4a04631c62fe9608899114923c750b87c4c82f642131323bcee629a46c488cdc1abb1bef47213132fd1357221823a7c6aec47d148c91f7b95df39018990d899187c4c87430464e8d5d89608ca4c5e7dab27a2bb3f9132131f2901839e701c7c8901879488ca4b5a798b24f118c915363d7b25b4d304686f3ed4a0bdd4362e42131f2bed289741e8c91e9608cfc5a76abb98f8231b216fb95e5213172ce43625822adac5d25d21879c6ae6555a256531fa531b27b256e3d392d75256e3df7938af189e3708c8449d6ab54328f917ae5d5b2b669943c556a1995a0f5d0746835f413faa86224a79fa12c6b550cb1d3ac4c499b9299f7ea489d554dc9baaa56aaa66465f8cdee999cf87696bef38612dd4ad66fd0ad6466c7e9a4c764cddff5fa76fdfa773adc4e7f724fdfefdb617526f57bf72dabdb3e5143a2a88cd8743575bbfe9dfee49e67759c6fc7dbf45a7d7dbbcd2255c3ed7b9672926e87bbeb0ff65452ba9e5aa7b99ba8ba1db7f3eb6b24b69b9df3b56e83acda47332f3afd49b0e6705eafd9c84eb7f3bf9166ab73b843665e6ccdeb271532772355bbe9f554827e421f856bbeb45309))) else (if i < 45 then (if i < 43 then (if i < 42 then 0x31325d4f30461e5a5a225d4f304636a2f3dce63f31b2e6ef6a426264789c87c4c8774ed9d2d5046364db4ad87aec27698c3cb46a9995b0f5d86aec27f6511a23ef73fbdd9eef5657f7b89edcd63c2446b6f390188b483fbbdb88394ab556d6d45295cd8331325d4f30465e25d2f5a4d309c6c874b6dc67d3ddfb1350ced2e9748231f2fb743de9748231f26debb1e9a431f26a59b5f5d874ec27f6511a23f3b59ea8c9fcad87327449766b3d45d3340992e33c2446b6f39018d9557f128c91abab517f128c91f79987c4c879b89e7cb89e753a3f31f2bdcdbff374352131b28dae26afe9d86a8231729c8fbc9adce6eb7aded584c4c87b16ef7435f995b8f5a4ab497f128c91ed2a61abb19fa431f2c4a912b61afb491a23c3359d9a4ec3c48e056535c986c9876b1e708cece6d9cd734b1bddff523046aefe44fd281823eff380636437cf2d9d2c9f87c4c8fcf993dcaa3f09c6c86f3db61af527ea47c11889b1478e05f3bc9d8ebb9a901813a499c2371df42779c3dc746a35f693608c528cb25a8ffd248d9137ccf6feaeb4aff5d84feca334464e626b353456d6582d92e36245599b64984a76a7b18a24efdfd5d458ed3b2b49326c2bc987dbb59a62b5ab9dab4265b658d9db7ccfde67f3ee47c91859731beb5ae6fe2424c622e6b9a5a7f22f29a7b1ec27ea47c118794f6dae796e29c138bfbf12f613f5a3608c9ce0a9 else 0x3fb118d96ee793a0d5d04fe8238a51c332535c3af7939a1eff21c3923aba4ffbc862a4c372ae1ef527c1618c482bc6d5633f513f0a0ecbe0b0a4aff2effa49fa517058b6e9a4a49fd847e9b01cd34075dc6649540ffd843ea218352cc35573d3b9afe17b3e7c1fd577f8a7b2ee6d661fa5c3f2be74d48f82c39262162e1dfb28382c83c3920233ae8f32db8c3e4a876598ca93e136cb50f5940e7d54c332db276d769fcd967ad3c93f43db36ab9fe47dbdcdf2be5b357d6231726ecd628062d5e43cce6de9544dfd242bb5265bef6edbac6afa24b3dd36cb50e9540dc5c84b748692a89e1ed5b06cb30c25513da553357dd2a3300acb49f5d4b297ac5a562d93c474b5ac5a0689993e944624ed4bda96f45bce9914229f1611fb96e3b8a188505fac2dd92ed532ea0bb5c5be659155cba82df42dab65f1522f214a6a193d4411a1be505be85bd60c95ab13c349caa93821312af19e274e488cece6194a9cb44430462466ef3314655192d92045f09ce57498901879cfe9301532f5272131b2139f67a861aa65e97a8231f211fd9265a889da69c4746ecf96d3587543fd28240625e6f30c15ab5a964e27182311dfe97ad2e9a4ab497f9257cbd212e97ad2e9a4ab497f927ef4c6c81afc491e1223dfc18ff29018d9ce436264970adc7710ee9e76488c3c5d4d488cec5242dd3cb76989608c9c429696503f0ac6c82ce594cd83) else (if i < 44 then 0xd6a70db238c752577babcc8aa8f67c6635e9d932cb35fdbfd2ccf2e9cce699e73d3be779cfebf54c7790a3caf97a6ad26c218632cb6be8e077f559fd1a5aa8bf2b6da533ab8f4aef9aeeacc7d04199e535b4f0bbfaad7e0d31d4df95a2d20ee65f68f5596907f73c2a5a139bf5183a28b3bc86167e57bfd5af2186fabb5254dac1fc0bad3e2bede09eafa3a235e9b9cd041786a9ae9c0eca2cebf77c3d3f2eb322ee05aadff3dd7a3e4dd1a9a7f3e9604eeae374779ba798a937eee336bdacfe6ee7dfceff14335af18fb3cdd3adbfd3ddfb16f2f59e9eb3dd3bb5b8e7c93c0e194ae89e2f33bad1c57d4c0d95c9b89bbf33d98d4319ee8113c4bd7ecf97590d6176c09759891450c0ae9c7bc8e479c5ddfb747dd76c9ca4b3b7eeecfb7d6f2ba60cf732ebb2fc4e8b8d936c3b6464d99d732fb3719cbce3e4fe9eed328a48bdde1dc7b243a615af0aded6dbf5f6dcb599516532c732d4c7d14333a3cad004ca90491f8fc38f59b84d91a9ffef7afddbeaccc654197539f5562d2abea6d35aad26f3de7e920ecb70bbdbed6eef3354aba19fd847e9b0518c98cc50fd843e4a8781a23ab3fa3643f5d12566a8d653d3a9d5d44feaa31b967f70580687655246f77d4617656b3d351d8b910ecb74de6af29da15a8dc5c87686683d341d5a0d7d44316a58de9b2789b72c9d44f5d46ad29f0487e5bbd26aec27e9b0ccdf6ab25653 else 0x67bb9e675eaf6756e06079b691f3ca59cf5bfa6edb82c3ed5c9f67cda28abc8d9fd7bff5b3a8ff2db5a573a6dbc8a28abc40bfc0e7f5dba83f2fbda5f3db96ddce7a1b59549117e817f8bc7e1bf5e7a5b7348b797edf62c3b6d8ac47a8406d6451459ea1ffe017fc08d5bf4005b44059ccd9bac0fee665bf71d9b7f4b62dfd3eb7b2e2ec3bdd4a4fbfeb9931e49febb38a22f22cfe5bdfd6afa2feb65496ce59afa2883c8bffd6b7f5aba8bf2d95a573d6ab2822cfe2bff56dfd2aea6f4b65e99cdb77bd8a22040e9667f117f9e3e2b7bec8305bbf8afc2db28a24f6afbfc56da9480c593aa7abb6becd678b1009965751c35b7c43feb7b8ad2f1c26ebe759e76c2cda959eadf65acf7bcdec7f8feaee208fe16ff551fd9af71a82e8202f22865fd677f58ba8a1feb23496ceae7e2bbda3a2d399add73bc863f85b7d54bfe6bd5e43101de445c4f0cbfaae7e1135d45f96c6d2d9d56fa577547a3db3dbfc1fc490d7f0bbfaad7ecd7b0d31083a581ec447e42f8bc7fa821ee6ead7903f44564127f6af8fc55da9a063b4d29915636821afe177f55bfd18eadf4a59e99ca8f8166ae8200f228b18fe589fd56fa18b20ea5f042b6dc1955631bf450db83e6db8a559dcf3fcd69ed5d6a70db238c752577babcc8aa8f67ca65ba8a1833c882c62f8637d56bf852e82a87f11acb405575ac5fc1635e0fab4e1966671cff35b7b0bd5)) else (if i < 47 then (if i < 46 then 0xa2b480b92d4aafe7765c44bd0086f8ddce703813e277bb4521ca63f4377c86dfa2fa336882ceed771ec4f58f68d7c319ca0f7efaafd41035741fce0c8904cbdbf5f07ca03fa2fa1b5ad827d8996e1fc429ca862843798b7e869ff04354ff043dd0b9dd6e67ba4521ca501ea3bfe133fc16d59f4113344473029c3eb8e776d63394ff077b6a28332470b07c3ed0f33eff1065286fd1cff0137e88ea9fa0073ab7f31da20ce52dfa197ec20f51fd13f440e7fb4c17c421ca5084f21645e88f10c3a784127e886a9ea0079aa1f97d00a70beefb6cd663d4a210652842798d42f487c8e153440d3f4611aa798332688b2234d719e03794a0cf6f04fb60ff6e17e8f7ed7a6e05f8f6369bceb6f33edf87b3ef6c76e6456feb99d974a6d3b9be5ecfacd7ebf55cbf7db7eb79a66bfee102b59147e82ff802bf40f517505e3aa7335cbf4517bab38858dec6cfebdffa59d4ff9616d239df5453368b88e56dfcbcfead9f45fd6f69219defd319aed7b38858dec6cfebdffa59d4ff9616d239df59cad6b38858dec6cfebdffa59d4ff9616d279ae67781b6611cb42d0c1f2363e50fe029cd717f4b042bf8dfc0365157462ff7a01ce4b051de396ce596f238bbc40bfc0e7f5dba83f2fbda573a6b3c8dbf879fd5bbfbef35e6f238bbc40bfc0e7f5dba83f2fbda573a6b3c8dbf879fd5bbfd6f37eaacd20fc98b5ebd92cf25bffafd422bf else 0x67f82daa3f83c2d2b912caf31e28c38565eb356a510fdc1e28cfd1fff01d7e8deaefa00c3ac3b23b1e8810c32deaa1b09f81f21afd0e9fe1b7a8fe0c0a4b6742f673a0cc6eebef7a7b1bee215fa3c264be28d303e539fa1fbec3af51fd1d9490ce220fb43350d66b5498f0229881f21cfd0fdfe1d7a8fe0e4a486791819003e576dcae7f58947254a39d81f22cfd17bfe247a9fe15faa0b3035d1c28eb598a528e8203e55daad18ff12f7e96ea7fa1153a3fd8e9400e7a6ec3e1ec3b9cfe46eff6377ab7ff5c9f67cd5294729477e9c7f8173f4bf5bfd00a9d1fec4c3bf0e93765669ca31ae551fa2bfec3cf51fd1fd441e776667354a33c4a7fc57ff839aaff833ae8dcce748e6a9447e9aff80f3f47f57f50079ddf39ce518d8a03e551fa2bfec3cf51fd1fd441e774a06c36f084f40f54eb79d68c9148b0bcb06f94bf0327f485c31a7e9e75ce668c4482e5357a47f93f70872f1cd6f0f3ac997ed72846cb81f21cc5e88fd1c37760cdcef338db40a703bdb35ea31ca503cd79947214a33f4715df8135aad9391b41d71fec1a081de1a0b71bf414d586daefeb9c7ed70308c7a880bc46bfc36ff831aa7f838ad239dbdb7a5eeb192e208fd1dff045fd9af5181590d7e877f80d3f46f56f50513ae73b4605e435fa1d7ec38f51fd1b5494ce998e5101798d7e87dff06354ff0615a57336eb312a20afd1eff01b7e8ceadfa0) else (if i < 48 then 0xc6f0b2123ea2ca18229ae71c0227293efdae87dfdb777d9b6fd3a1b6dbbccf6952795a54e6e734a83c1d2ac7910a545e45d550b9cd2a70b03c1b28e13f54a5f248fd255f205e1629132d897364df6e051d2ccf6dbead670d572a5179a4fe922f687859a44c34d8f0b2121dd139c71112123fa84e552acf54a412f59f7c915f9629140d8a979da889466ade96c023ed3b45f8ed36df66ad54a2f24815ea2ff922f1b2489968c0e165253aa2b3489be13ffcce54a4f24a25aa50bfc917f965953ad19078998996e83cd28ab41912572a539d4a545ea85a952a50bfc8177959a872d5aa4815ca44637e59a5523454271aab4c156afe56a97af955958bd62a50f73c77d943557f55cbafaa4cb8f1cb3e55a558746557c92944d93b55a840e529aadc265e96a277147e7e52277a37e1737e59491ee1c7b3885e7f87b4990671c3f8a8dfeddf430b4bbfdfdbbc83e370ba3d0e8fb3e9749be31ebf37daf4f6ad6187dbd90c7a1c0e676b1aa30d67b3e9f4fcbecfef307b5fc0157c6161964e871f6e0766dbed2cafbb4099d38d7bf6fe9e1f87e78fc8dfcf6f8616961ece6eebf7743d5c6f67ebe9776eeb35508da898e5bd40effa5fcf7c0790c6ec9df5770015b3776ec745fcf917a85d1f67b8401940818a08b3b7283b5c4fbfc32c9c4d42f505cce97a16a887c2f216fd0c1fd6efa1feb09490ce19aeb7a887c2e663a0bc46bfc3 else 0xdbfa7d3ab70207cb33dfbeb376b7f5ecbb8cbccf9a67fa3b665ffbd4f5f3d8fe6585aa230f54197fc897f9658112d1a0785988fad239bdd5a567379c674d6fb7793d6ba51295172a507594f18b7c41bf2c528532d1b07859898ee82cf243f4ee4bd7d566ba5b461dd977062acf5cd7ffefc3fd329a71ff1d7f88d28cec3beb28432458fe19f7be74ded659d79e756cffb248152a4f54a0caf847bec8cb1215a8128df965232aa2f37f0a61ef757a99ae36bba4e2bc0e64be0a1c2ccf71a14482e51554a6efe1779eb58c3c51ffc81734bc4c97e67d2c70b03ccb10e12b55288183e5897a52f997f0912f687859a2b8ec49a589061b5e666b7859091f51816388e8bcadd7f307129517ea17f902f1b2428da8485bafe73d8416886079e6c7820e96671ece7c1538589eef44052a2fd42ff2050d2f2bd488061b5e26a2213ae73852811238585ea81795ff0817f902f1b24271d98bca120d36bcccd6f0b2112ea222314234cfd9141315a8bc5015fc225fe497156a4483e265221aa2b3293df3a4689183e57620ef733a94c8c1720b2af38592099653507420ab4cb03c2b10e11325132c2fd493cabf848b7cf17859a1b8ec43e5886e45f40cd96582e519a940891c2c2fd48bca7f848b7c41c0cb0ac5652f2a4b341cf0326ac0cb46b888cac408d139c7952a944cb03c51817a520f2aff123ef285fdb24471d9934a130d32bcac)))) else (if i < 57 then (if i < 53 then (if i < 51 then (if i < 50 then 0x3c71463ebbe9cf282d332b3b23f3cceb3bbf637efbe2d99af14e45bf349160791dff913f00f7f505e2655d705917a948c73523eb10099697f61ff90370455f205e561a977d5afad2b4223dd59795b6fdcb82d447e675fcbebec82f0bd07b5b478406c441da02e889cef0756717d1deddcef571fa5e192c4f9160798a04cbb7db6d763b16a680b6ef70b75ea83a4482e57d3ca8fc4338c0178897f5c1650f2a4534245e86112f0be1002a8ce14be71cb7cfa218e465a9d5efb8a71df9e7e39c051d2ccf3e7280769cbe345281eaa30e996079a15e54fe235ce46bfb6585e2b21795251a6478598de165235c44953142b48ffc3f72aef37c0f10ff8a7db5f50c541d0207cbf3f88ffc01f8af2f122fcb83cbfe234334e0f0b27ac3cb00f82f1538862fcda38efc3dbe23e7f0af36ecabcd42f591475ec7efeb0bfa6581aa4344c3e265210aa079ccbf5a5f7a7671d13fd0471df7e1bfa8671ef99c037cda413beaf60ff7cbeaaf3dedc8711ef9aff69d739e598183e5f5ec238ffc3d00f6f55f6dfa5d4f5f5a471e207859adffbef6b423f39cf3c87fe9e1f4a57dd491e7f1fffa22f1b23c0034e8f0b25fea4be77cf751479ec7ffeb8bfcb23c0034285ef64b7d691e75ccbf6e5f6da6d597f581abfdcb2255a840e5797451c7ffeb8bbc2c51799468a05f36a222da45a0f298c3b8e87a1721edaf9b5ee6abcdae2ede7eea6ec3 else 0xddc5bbfe7e67d6acf9c7c85c3c71fd3ef5a88f3ac2e8226f50807e822fe89705a941201a162f8b5041f70491097e80767107687db5b95a5c6dd6050e96679eb58b3c8c3fd71736bc0c97e6fd2f0b501d5de47df4288c1fe0cbfcb20605a98f000d8a9705884065eea941bef23faa23e2d30e08edd13dcf21768ce889e0d38e0062c4cb00d4d79e2b63444fb8f67c3dbb416a501d61749107a88f2efe2e02bec8cb7a14a0088df965102ad21341fe8f800fa05ddc7de9c597e5d271b5195e45d34f3d5a546febeffa9c4fdfcbb6f974fd5ef6976dd3ebd36fe2cbb6e37736ad7cd9369cde6eb3db749fd2efba22572658cecec83b3b4d2658ce3e967965b03c6b38cf715ecf9a1de739ceeb59d3dbfa58e060799696d76335a35ecf9acf339cce3cefa9e535a30e64b8e679cf8a04cb5324585e8fd581ac0207cbf39ee736bf1999afa58904cbebb14c87ebe9f7f69d916736dfa633d203dbbc6fe77b9e59765a9e3e961ea8677e5b9ff36cb53c9d51cfb148b07c9b1ea86fb3b4d4f27aac66d481faf63e6b2a5724589e22c1f20c4124589e2aa733b236685b4f41112f70b03cbb2164eba5d533e11999dfeeccc8fa1733aeb638a39e8a7e80ea284d2658dec563e49f8be3fae2f1b230962fb8ec3f962f3240230c2f3330bc0c80e752650c5f3a2f67ccf9ada25ccf6c1fa56df33a7e5f5f245e56477e0ba041f1325faa48e7) else (if i < 52 then 0x53768394d7e77784ab704f991e0b1c2ccf747ee99e329f1638589e0207cb33afb7eb313d65ba3be7eddc8e4582e50f29dbdd8836d3739ef97a9f829483e81170be1fd25ff449d8530e92db223d655ee06079e6ed6efba4a78c88f3bce7684ff5939eb2fb565f967f778344ec29ef46e4f465102e4a4f49d006a9470d727b725f96ffa3f77bdc8ed8e309a2fe07b50960b5a76ddb53a60314d8d39c5524589e618183e599e7363fe9a99e75dc6ed773fdf1653d0a50dea09fe00bfa650d82d0b07819818a444f01b99e00b1afbb5bdfdeebb8e7fabb4cb07cfd7dfad2715ecf3a6eb7f37ad606f59107a85ec71ff0457e59800834245e16a022f704904f7af2a5e7b8dbdebedf790fff75bcebb9febecdebf5dce6f7dbf4a501aa23efe307f822f1b23e0234e0f032001534f4e42b67b74f3deaa38ebc4101fa09becc2f0b52834034285e16a132f70491097e80de015c5f6e6e5fa14f3d6a5080faa8230f521f7fc4177959904034e69745a8484f0182c85b023d40af03b4beec1ce3a269a7fc8b6e3d872fabe7fa701d59eff33f66807dfafa3d0a50de471d3fc017f4cb1ad4078486c5cb0854d03d056480ef4beff50ce7ba7b14a03ab661e40dea531f3fc117f4cb8214a806416858bcac47112ae89e821490ff5380427e0504a27dda8671cf7390fd267a8af81510046fe265041ab003e49be8c9d79e0f23579b6f5cfafb else 0x23f48b72abb5aa5499aa549eaa5075ea5ff9827e59aa58342c5eb6a222d1934aeea6b45d94b67bd2764ddaac97aa5322512dcf54a5fe932f122f0b55a65434e0f0b21415899e50f2c937d17b4fb5ecc62a559dea66aa5279a942d5a94cfd2a5fd02f6b55a95a342c5ec6a282ee6925abfc14bda3b8953a714ddc1c694bd5a96da62a95a83c5495fa53bec8cb42a5a231bf2c45457a42c9ef7bd9fdc95e7cd9d644af8fb4390e61fbc4a2fec8bae9daddd6c7e1f4dced76d36d496dfab2f6b69beea6d777b77546f7b6bead676b7faecf2055a96690029442fef54465a0b2c852c8f7b6fe0e5280bac87796d09d7ecd00c5590dd7a3ac9bffc48d0634d7773d4049aaffb6fe90f5d2f377e61fb238d61779afbb5e74077e59d62ba9f06571e49fb23ac52fcbfa90d5eb939a4bb8c8cbf21fd92936e33cbbd5e56529f2c3e3bfddfdc3dd7ffc2e545e7fff22fb0a48e46559897fca942fbbcf9a67f743cd22fb6efe217c5eef417e372bc5f57a762b7e59d66d7d9c77eb9967e679faa2ebf2b2fc25ddddfcef5156f3acef07643fd537a02ecacbf28fd4a201bdb3c8e67cd7d1801eb2b48022b9cc97195f9635404156f3b7cdcb32cf07f4a0320fbeac020ae11550577d59fbb204f9117477fbaedf715e36bfeb79e6f3dcaabc2ccf7c9ee3773d487904cfbbf59cd3e9779ee9763d487944ce77906482e5ebd7bfbb1139f3f9da)) else (if i < 55 then (if i < 54 then 0xedece6edecbebb733e7f656d4b6e6e43556579b83db92fcbb92c4fa9c793a5faf55f593efdcbae5baa577bdab63d6535c4027bcab376050e96e776fcc5f27ab6050e961b629e5b8183e5353d65c5f2f1494f273d19d2b3e62bf6ded6dfc797a52a547954595eaa5fe58bc4cb4ab5a241f1321515889e52f2f697beb51467fe10bdaddf67ace6794f2bcb7f5bcfef73ceb3bdcd432658fe2bdfa725cdb74a5ae4655556dfe3de7ae4dfcd3354794acefacb1538589ecc97fd65b1ca2355a50a55deaa9fe58bfcb25685aa4583e2652c2a103da5aa54bf721e2b31ce2f53a153f4ecbee2d3dbfb770ef9ff6a4f1d329dcff7f9a8507acaebf5ece699d2862a4fc9dbfb7ca539b45315aabc54bfca1734bcac542b1a6c78998a0a197a4ac9edec32aba52a540a57eb14b05a5eaa5fe5cbfcb252ad6850bc4c4505a2a7947ccfbeece46528f1fd0595db0755ab56a56a5baa4ee5b10ad5dff2455e16ab52b968a05fd6a222f7d4ddb2e4fbed8adef6b4ad6f55e27a4adb456933ef89a59cdeed6d7df8b23fd76feb75f6ded6df0a57bbcff5a90a555eaa4efd2a5fd02f2bd58a86c5cb5454247a4ac928fa36c72734cd654b7579c72a5582ae969dca545eaa50fd2a5fd02f6b55a95a342c5ec6a282ee6925abfc14bd772a535d94b67bd266bade29e957dbd6df5b135aa75afef74a0dabbdeff7f75c9fceebf56ce7b9cdefb769a2 else 0x0b5442fa75969feabdedb6d3a50a5466b5a4993d95aaca72fb6aa5aa589dd1cbd2dbcc16aa47179bd3f5ec6ddebe1abad82da6f0cb067e5966c1fdb24ca7b25f96e9acc22f1bf86509f2b2a4c45ee35ecfa6dfef77fb3e6db162b5f42e9bf932e3cbb2562caf1848354fbfecd22fcb47ec3bb70ad2139d259dd3baa7ccbe2bf44e8fab653acf973bcb695d2d93255df2b2bc5eecc0e96ae0ee29bb799e2b5c4de19e329b57b8a73c6b3bcf76feee8ce29e58fdb2acf7f4364f77c6ea97657bdd595e3b1bf865596be979e6992e9674e60af794f73cef13d4cd73805f96dbec175ba916c5dbeda99eed3148359097255f96e934f2f56c7f67b57626d293c8cbf2fe1ebf6a66d1db26bf2cefb56d72b5fcc5d733cfd39de551aaa1bccce56599ce9534f365b57a54076435979e445e965d9497a5993dfdaa54be2c5d190b4f5736467959aeb4aff6aa320fbe2c5f8badf05a6c9babd5d49ed497b52fcbaccadfd6f3fbbcd7dff93bf3e33cef79bd9edd52d57395789cec296b0abd3e715e36a7eba1920996d7d93d9d6267be3ea86e3dafd7b39bbfdbf5939eb2e6f3acf93cf33aad7bca7ca8843de5cc6a2919eda92ed253d65f6ebda7bb79e4f3af3d439507b1a79ccbf294fa5f7b1ba5a7ac96da57dbd6bb2a2fcbdb994fe7a87e593aab2cb7c4f3f636e7b4c0c1f2acb2bcceee754bf4ac704f991738589e0207cb33afd7db) else (if i < 56 then 0x6c4085dd93a89ce902982b5528417984fe822f102f8b908186c4cb0a54dc3d0d64f6650057d3a996dbc72c42ec4a798512f41b7c915f9620ea50a0f5797e4f0376b7aeaea4566babe5fd174c37c9acb4ae94db7aaaa4e7773a1da13cf204fd035fd0f0b2041568b0e165032a64e8e957ae33bc52762b94a03cf208fd055f245e1621030d8a9715a840f43490bbbfda7a72a5ccaf6223b40d56a3cb6cb7b499345bad4229e421b2529ea07fe00bfa650932d0b078d9808a444fab720add5fedaafdc02b65b6aeae44d5fa95fd4af37b3ba753c8dfe35fb5a70af7e94c412458deddd655b9bba59765f615dc958a94208157ca2bf41b7c917859852434285e66a002d1d3404ecfc995f2979ead501e7982fe812ff3cb1264a041f1b20115889e7e657a59a6d99715294179005772ae9457e837f832bfac42121a142f335081e86920bf7fd900afd4d65929bbd9986a6fb5916a15ca83b8529ea07fe08bc4cb1264a00187970da8a0a1a75fb967258a57ca6e932a245c4964a5bc4809cae397f8827e599128342c5e26a122d193416e0fb80aafd4fee50ebc52ae6a2b9447aa2b0957ca1394c23ff0455e9620030df4cb0654e49e7ee574b77e2f5357aaafdab72b653e134c15286655b3ab565f966d8faaafbfdfef6e3dbd564b5f967ea7db7f59b7dba4baa5f6fdeed6d3c96a894ab7bbddfb9fae6f3381bfce32c745aa59aa3a else 0xa76a59efefccb39b67e6f91d65a5fc1fb1542d45b2cc9ee8655923944d56117e595ec0dba13880d32b81bba7bcbf43e6c7975587bc3ad400e44a2e3d89bc2cff44ee57427b161adab347cb6a3d2bae9488cd3ccb2dcfd02ac8cbf23c32fd98e5795ccf72855752b8a7bce769359b9e6c5e16f3b24ce7997bfa65b9be2cbf9ed56d5e96dd747ba45937a7835c56caed7bf69144aa651e7c598faa6712bc7a96ab2ba93da92f6b5f96ff02bcadb3d5f2793dbb29ca17f87c560336cf7aa7974528cf0b72e699cd0bc87bbe56cb748522943fa10f30d817ecedacafdcaf94eeaabc2ccf7c8eea97d5339d67fa3ecf7c8eea97d5f39d43fe8ae7f3db9cb379a6f37a1ee96dde73946aedbcbf439ef77abe4dab6d332d70b03cf37a76f376766582e599a788aa5a9fafda0a4528879ccbeeb9417dceae549007f4fcfb15bfcdb7b7593fc1c09e72c8fc3d7b95ff9aade77fd64f7c2628cff21cfe575f365e96c38086c7cb5ea960f4f42967ba7d8f5636cf6c4ef34a59efcc9e229443ce99a0acd4b3fa0e5f684e670df8ea3067c1cf7320b72394a03c5bc0af1fc8f37a65af94af34420912ae94e7f0bffa02f1b204b11d0a74fe697a1ae05d5612a99677516e850ac8a73341f9139a0d7e01ff03e26534209fd03fa034209fdb79e6d9ce73ceb39d67374209cab705fcfa813ca76d564a519a112a204fd03ff0c5fdb204156840bc))) else (if i < 61 then (if i < 59 then (if i < 58 then 0xec36904750ff4b7d817819293da996f7f46b4430677f6a64fe0373a94f8aff59339c430379047fa92f28785904af3460f0b2522a20e88954ce770e0de411fca5bea0e16511bcd260c3cb4aa990a1275239db6cb51c1ac823f84b7d81785904af34245e564ac5dd13a9fcce6c9ef507ead9b7a72222c873f85f7d8178590eb234245ef64ac5dd53a99c698183e599676dd78b8820cfe146f6bffa828697e5204b830d2f7ba542869e4a655657cbf45b8d7dd95f564404c495f21c6e64ffab2f102fcb419686c4cb5ea9b87b2a95295e695943a75a766b6ac4acf4ae34b2521111e439fcafbea0e16539c8d260c3cb5ea990a1a75279a446768b8820cfe17ff545e26539c8d2a078d92b15889e4ae5678d81ab25a9b60176a53c021ad95fea8bfc32523aab35d495d21a6db5bc8b8a29287a41076844e980aac38fd9bd9eb595dedd7525cad60d97fa367d1965cb76952b6ddb15b3455fd65ddfddd637d15cd62d5938d9eea296dde44a75d412b5ec6eefb324dd2bd97a3d1fc1ef3efb9b3d515c2d63252bd2530e3cd5b29b6720d5407acaf09db66dc30ca4a7ac27fa7980bc2c5f51bddfeff369935eabe51666c06ac0976566d76aa19265f6145a0e0550b5ec7ea514e5591e548d7aa29765b3e90c37aa5f592982f45a2db60ad253be5ba7f865c9b25282ac04f2b2e4cbf2a7c4beef336bbeec91d37aa5bcfff5b7c92be57f else 0x031da08a682a0aa9cd10d5348d5e7a76cb04be6cf832989e323b27f065c397c1f49469f76569ccd26ee9cfd89ed290d263d4335a8c02a208b505d574adc8040e96675724583eb6a9d156cbbb48b03cf30ce74546532ddb22d12d2f32806b08ab65f6ae0c96d35c23f30ca705dd4d24589e6e236be47dceebd9fe4a02d12d17a901532dc342d14d24588e52a3a65ad2cff2820e96673dafa996699160794d35986a2972b77cacd648abb1d5f28e486900f5a0c7284012996a5a995a0d588d6aa43f6357ba448a19ed8c66d040d5f3a8a69a015732a9b6fed582275bf2b2faba9273a506802b156b6478a4daba5296844d566a60e11ad915aed44076812b65d9ff030db8ac945323d76f5f435d29379d9558ae9159f61b5732a991f9030dd04ad413bd8cad91eb23c579ba92c84aed4ae176a570773bce878cad91f91f7eb5ec0744dae73f5b83ad117eb5ec07dcdf57c8feac6f8dffae53237d3f0eab3548916692a9b6564b85570aaed44078e597d1515b98954a5e46ddc996dc530e11e419fca7bea0e06519bcd280c1cb4ea980a0a75239d339449067f09ffa82869765f04a830d2f3ba542869e4ae52475b32b65d0401ec15fea8bc4cb2238a541f1b2522a103d91caf3c0d5325c576b54035a295ac2e106f208fe525fd8f03252ca73b5bc67c379d6bf2c8706f208ea7fa92f64785904af34d0f0b2522a60e88954be74b5) else (if i < 60 then 0xd29df1f263d878795ec41b63fad154e1858ceac7a1215148795e45175292bd642c5cf9680bea413dd255d1ac4284df432ae1bbeb994e22e1af7ebf7ed911fa0fa1efe7f477bc398001fa45dfe9459a7a60ec237e17d9d18f5b00bc39296084df5b44c40f298f8cf780e6ac048deaf781e639de2f82e92c443daadf672cb80524c8025c7fe7380f2f80677f51d73ee2878bbd050b5f9225d9ac3bc974de23ccf9f76cfc16f51ece3ec1fdfd38fc12b7f23d9c9db59f3fa186c7987eb2ec17b8e7aff62faffd8fc3d96cfa0f54655fbf7c369d6a7f79e1ec13a0dae7e3f4fb14fff2d68fb3e90f28b593e2f35c47c5a2f877bf76a87fff29bf3c4ff03d4e6eed86dfed4bb93dffef7cf275ef37af8bf05b8ef7c6f46b8f077e5d8f5f187df977b89bbedfff7cb89b935e498ca437a2efb2d4aa94469fe516986debb234580254ad84751a33aa463d9560a8a69ed6eff95ee75cbfdb637a0c8d59da8d7acad23a4f8b6509ebaa967fdfe7f37037ff6ea73da5e7766d89765bdfa7dbe974fb3d2e61bdee66d19f95b0ae52765cc23add6ddfe796d9f47abe1f870ddde375384b5897b0ee330ab6ce8fbb55caafd7dd71d696db7aac5c299c3b3fb3c5b284f5b7d5965b9f655ec29aaabddb3d5bc29a1ef4cbba5bdb3a8b6ede8f6ba36ef7fcfaf4daed9eae74afae744f350ce577a196904e8b51cb2864948d12a3a468589239aae9 else 0x9e57ad44255992c5f008bf67756585e8ab5fa09270e1117ef56ac9c257ae60c52ac9926cfceb577b5eb26a956449a61347888016e8be5c57d6609fbb12e3957a84df95952a2a1995ac20e72384539faf17bee6ea16cb2e7c0992ab244bb2f0c78f4a4625cbf30d72ef79ad4ab2241b0caeb12a2115906040e2e2dd61fd8e71dd93c8bf203facb9b83421330defeff766e5f31598d60011eca7637d208611e1f7b1aaafc2f6f09830588747fc820511d75c3d92e185af5836ecc7afd61a8c83fbe5c7369ad35af9bb601cd8ef3dca86cf7b9e0c5b5f555c7554f0a8b8787958bfd178fff86bc5b0e6e2d2b802e3654788f07b5ef70ac8c70ae11dd38ffb58bf787f5b81ca5fc4cb63fae5317e5a892251aefaaaa38215183be7f3f33d9fad617d5571d554fffb22d9ebb45fa3f24f0b30f6bcf0abdfaf5ff88745f5ab993e3f060e160d3bffac1e46fc78d4d18f5b00bcfa1619ab9d18e1f7afa8a81cfe71e57958878df7cb214efd7d0c7f5899cd9b1cf1cb95044c23c1c4c2d7ab19fae34765515b361cdc8fd6ba7f8cf78fc6c0f1c2372ac3692c2aab9bcddaec357cbea7e1e0f1c6f9afdfc39ae181fd5ce3c9ec6378cf83a11dfd32c95eb26451845f3831fd92aeca3fab974f23a12139fad1c40b73c98a92ec254b2a1995cc2523fc30fd1e509e2aba88f780f2987ee357d4a25414970f8c974e845fc1ff4b94509ea3a2)) else (if i < 63 then (if i < 62 then 0xf7b802006cbf6f2fc7fb8e17fe6185e3551f26cc0ff74a869d3f560fbbfd7854341e771ae1d5b7c858edc4c07e1f5147e5f08f2bcfc33a6c0e9c38f5f730fc5f65f68636b9db2f5714709d242bf67945c4d0ef7e1556ad35c3810cafcabaff00bc8734d602bcb08dd6f07198a6ce7ec77b58f9cc3edfcb7040c01be7dff1fe550c0f1e8f08f0ee6178ac9f2c5a08f0c2358285c07ee1748d977555fe59bdfc3a291d4934de38cc253f4a4724972e19d8cf35de03cad747e186f780f2aef1c6ffa845eb282e7f7e78e904f65bf80faa2aca7375543a01f0f26310c0cb33dcf0c6aef16aaa3044168ec7a523d54879de4737528d60e1ca4f5b548fea91ae8f661502fb7da4123e9c5dcfd552be1cef3b5e9684fe47e8fb39fd0778730003f48bbedfd3d52364dfed879145e371a711de9c1730b0df5b48c41f290f01bc0734672968e1783f689e25d84c6723ea85e37d0604bdc0824cc0f5778e24c20be0d95fd4b5eff6c3c5de827d5e11b3ee36cb492f976479a4a855c5ea55167fae7a54a42e267de14bb2321215ab080957906acf0b5085a4ab499354f892085484fa15a9244b3281fc1e0d8a579774fd3a285b65fcd23c122440a295644976cf6fadbc40cd4ab224fbb523fc5e54aa4a35ebd7415f2b8f9748ba2b4b0119e1f78a6a5520011ad16411ecdd6ad04216be60e5ab51294ab224cb575154322a59feebb79618d1 else 0xe6a75de2c7e5d9ffe9ab015ecd3b17409efda1be73bc0202a86980274a9de3cda1fe27bd17fc605e66b93c0be0fff465fdf2ac80da1cef93cafae5d9fc00a27e28cdb37bbefd892ebef40473759667019490ac22b2f873085293baf0f47d5e9d15d040071112ae22d558bf0c2a245d59f2a43e2f8444a5a85f91aab3f93d8b205e8112f52b41b5caf8a47996aa0c695601f73c5f79838a95c0a71dd8ef07f2ac54a97e25f840f278896c57974e6560bf0708214102444a1b28b5b72a42a1b2cf0ba04302a44711e4ab811fe0fdf977bcb5c4298df52b904665108a07f6fb83004674395ea29248c503fbf50a55f679b98a56ac3a187fc7abb17ec1aa55082f7184106883eecb95ad95cf5d89f1a77a60bf7aa52acf16723e452cf51df28aafb9baa56af7790d92ab12c2ef7eed3c9f21f758bf56e540185c655542aa21c186ec1fde9d39de31ae7b12f91f0431d65c69427ef82624df6d997c7fbf172b9fafc3b4366bb09f96f582184660bf97557d15b6b7c76d1db8db2f5a1171cd15a419dee7254b30f6ddaf0642180732bcfc5830cd6b20f9fb601c3cde1b10c1f83cd66f86ad11155705241890fdc3cb33c7bb01bc7ffcb26a587371695ce787972521b0dff3bad7594f6b8477d778dcd3fac5fbd74a543edcf0f2aef1f218ffac4605a6d51797bde1bddaca9362be7a8c1ba0c90ff0b332dff6a9afbd2eaeec51a80fec) else (if i < 64 then 0x6fbdb3c82511a02e35a88b2cfe08cdfa3e2f891ef5a94859d458bf2665314b7d5ea0b2d4a22e92981f508a207e5514a03d0a5216f73c0f10c40eecf79f7a442f427e55f416499181fdfe52934074614f11bdc0c83eaf4b5d649144be7ecabfe38168ac5f16183cb0df47bad0e578143cb09f44f67945ca2289f177bc1aeb97451212311d747f8f203786a807f6a317558221e7e9c5427d015f2d08769fd745009cffc5b3bafe7d3e1f6771b92ff100ddeeadf725eb66bbb3ea9475b788cba40214807696aff6046c67c935403b8379a92a0ee04f2e019897a9e0061208a0ce8a0f15d7a7db733b7f1ed7c18feaab015e07f534c243a50c803773fb050be498ebe011f24fc5517d35c0eb807b84aca7111e7084978aa35206c09b4f91eb20831fd5778ed7415d003c540a1a6f6e5b81537729865f80eb208308fe0c507d59bf9a9d9be3a54fd954e05d8a9ddb496a473e89dfc38f6be027f59de3355017008f9482c69b615e7bcef1cf7b002e827503ffbad497f58ba081da1caf94cafa4530af4bc1238f145d7c73ccbbcf513cf271c939fa8922cc5bc3bc7bae97f83dfcb8027e51df395e01350df044a973bcb9e007f332fcf3be33ae805fd497f52b2081da1c4f94cafa3550c03caf49b1eb5177f1cdf73ebd45d9192a463e2e3947bf4fcc339807f3727d7201fca1be1ae005504f23bc50ca007873beb900fe50df395ecd else (if i < 65 then 0xca82fb56e9ea56abfaf480de226b73bc44050a3c5eb3ee20178e4b65fdc255ad5e75c1952b5bc1fa8b9c7f52ad6eac1bab7eaf1ff480de628733bfb66acbbccfeb59fda007f4162aa4d06235a95401ca225aff9facfaba9ed50f7a406f91f776f9f068dd413dbcc6aa416d5ab5f2e4cbea0edae1323b78bca755ac4aeb75fd850e737e6df583f207d1702483c7fb48cd4a1417ab79e4a07bfeb97ed0037a0b1cd6e8fa3b6886bbec9715d7a0fb0f7a406f4142892ceb57ab2205a88b2cb858fdb1fa9be3fdd16a541d38bcda1c2f56f3cbfa410fe82fde22f31557b776f81fe0ddebf01c6d8ed720f0784480373f0cde4c04786b5638fb3b6886bbf0e0f1de127765e5dfea86367a06785c8057c36978f078dccc0b0278390b2fb2ac5f96b8e67875e0f06a73bcf957e5f80ff0ee5d786d8e071e8f08f0ee59f8455c5bd5fbfffe965a4541ae4932048f572fb8af02e08d6308937bf5af53c1f037d57f7f795df66f95ab15cafaa58a2bd2fa5f952f5580b278f9cdf1720abe8bb9ae2fdd37294059b0ecbf2a5be007c38bd5057fa76aa7aaf72cb9f0cf78b0f1fe76aa0b9db3d4c2b3f015b812aa97aa2a9808cf37c2ab7705c0fbefd5fff0febc04b91aa95eaaf3bdaef02aac252f09477e9a500861e35542f9facd8310635f7fc1c7755e4fc125e0fd786a808898fb17000fe2fd2bc3bbc0029ed38f800db0b35d1b19ae37 else 0xe025aa96497823aa067873488d5167974b54a0baf48f7ce778890a544d03bc11758e3787bc5f8c37c3c5f717c9252a507dead23ff29de3352a517dea524d03bc3e7589449de3cd233f44ef2035464dc1efbadb0e737dea52937e902feb17a83e75a936c7eb5288cafa6569fede730dc27631def5854bf1a644bcee46bcdc3aafe22d70bdce0831df779debbb5fee9bebb93fdf4deecf7ff3ed2cc8123f2e4229fa0bbe73bc22052942350df024d439de1cf117f45ef07e33cba5284b11fa17be73bc14752948350df08ab4a0cef19a34bfa51461fcaae842b374cff38b1d04f0287e55244110c08bd085bd2083c6cbe7974b51918214a17fe1cbfa65a949298a506d8e17a10b95f59b3f12c597d020ddbbf53ee723ec85b7e04d5cb0f241fcb81c73c9ad0f7e59217eda7e73987bf4cbca45a88b62bfbfe03bc78b504d03bc02758e37e3aa0f7e39e68a94a546a528425dfc4192f8b27e45ea52a9fa14a1da1c2f5011925059bf5625aa49f35b2a12c6a7912e3455598ad03dcfbbb4b2d354af8a8534d213ca900c1eef47054a4525f622916459bf4645a88b3c4db5c2ff004f459be3458884078ff79f46f40cf04278f0782059d6af4fe30fc0ab9ff140620cbdbff85cc2c6a3c812f511fcc2cee917ee7e0bea2fae3a6fd95c174d2a52aa2214a02cfea2548d7a56297a406f91043f5641524b86ebcbfa7591ac6865a94b01))))))) else (if i < 99 then (if i < 82 then (if i < 74 then (if i < 70 then (if i < 68 then (if i < 67 then 0x532706bdee52d60077dd0ddfc7edf6bafd80eabadd7e40a17ed9f55ac7cd79b956b58a5e2417f2f2cbd54ff542f9d6389cfb945cb7d217200fa7cefbe45a552f946f9de322dd8f7f0ee4ad4778a79ff2cb95aa4fcab7ce70d255f45312bcad2a559f8ad405f17dd7b9fe0761d4edf5dfe2aba9d2f797e6fb776e73df44a5237dbf99e7ba643f656f5c1b7e2a8e7eaae1974b6ebd5ed390cbf5781c9edbdcf7fbbdafa9eaa71aa9fbcdef3a5934dbeefeaa75f7cbe57ddc5de755bc197223ef1fcb90f9fef4a7ef9feb257e5c7eb9f537c3592eb9effaef3aefb97fbdce2ef77fd39fbe7f0c61f83597dc37f3f7dc5fc02ff777bf41baa73fadcf7184b8bc1f737f7eb93fb93fbf5caffe08c1f0dd6ebac06bee6fb730ccfd2c757bbdc22f17fe7fd5ab4a961fced74fdd95f7fbbf64dd54c9d9f6bafbe57ed03ad75d5a7fef47e07676bfdcb79df75c76a928ee5fafc3d9e6fef53adc2521f76de75c7c1fa976eb78bdae2f6fdce61a55ab56a5aa543fc997f56b54ab52559be391a8ac5fac4ad5a8f9ff7e5de06e8bfdddf46361bb2beffd5b64555c923a41f8ec7fea7eb9202527f2d6df9c83f4cd6cb6b991f7cd207589f9b2df6faeff41ebe5fb4b5c36d773985bdfd74bdff519a11452f8cbe5f7becef5de7e6beebbce7bee1f21f7afc3eb6c737f08b93fdb5ca0fe9037b9ffffdebf8991257ecec7252a505dfa47be1a else 0xaed7ebf517fb5cbfa5c2deec7ed7dc7a9d6dee1bce7bee4feecf37f787c3e1c1c8fd8291fbd7eb70beb96f389c8165891fb71f77ec97d5f9b800f903fb6a801720f534c20b4c19006fce2e572001f20bf69de315485d003cc11434de1c58bdce71f1bd2e2e401e90fc85250bec3bc70b902c711fc85bca9a0678808027180f4c9de3154880701fc80392b3607560755ed4c90548842448960ae40feccbfa65489602a436c73b4c65fd2224410a6436ecaf0b837fc2f6dff56070f7a20edfbfa5f0459d25c1ecc0de048c6f7fdbdf3597afe444de7a9d73beaee265be325f4d62bef53ad7b7bfebe5fb49ebfb39ccadefeba4ef7a7dfe68f7bbe6727d5fe77a6f3feebbce7bee0f877dc8fdeb7bb887dcff7fdbefa4c8123f2e2b57af7835e9f7f96a8057af5a26e1f9a81ae0cd3d35459d5d2e5e4dfa7bbe73bc7835a9a6015e8f3ac79bd714ef3ac374d297cb57bde2f5ff7c59bf7cd5ab36c7abd78fcafae56b6effdcf7af4fdd5ef7bcb913bfef23b874554881d42b5effcef779e9ca9006c957bc6aac5fbfe2b5a33e2f4202a45ee99abf900439ec57410cd30aa957bcd275cf1ba4c6cbb01dd8ef0729ec57419e57029681fd3e907e555e84e960bb60d9e71548bde295ae3c1524ff8e3798c6fac54b301ed8ef7d05a6cbf100e381fd7eb2cf1bdfffe179bee7f3fe9fdf57f8a7f6b15fd7ba3d6eafdfeb9e97276737bc) else (if i < 69 then 0x2661522779c4c9afd9f7796dd22779c44999d458bf3c38539f572779c4499bcc141335261534568fca49665a276172ffeccff7f98ff08c7e4ef2f93ca7d7bfecfb9f35228fcedcdfa4add9fb99dc77db5dceeacdb8666e3eb317335e068fc3efee98f8dadf779bf8dadfeeb71bfe5a66575673459245925cc8cb2f570fa9bf946f84733843a4feaabad679ef1715759f1dd2afec7245d221cab7ce315724e95a3eca582421d221fd4a17f1ad737dfedbfeae0fac2ebe753e20dc779dfe756f7fdd17c68bbd2232a78f5b27b72679ebbcff242e42925b9fa5f421edf5996f52ae47794dda79733e7d5c93d2bfda3959fc8870eb75de73c9ad2d22ebfc72ebf13ab2fa8a483da4fe0a920cafd77fdbeb944cdbddc86a2eafe2fdf73064e446de7d6c0f49e6bba70f598773bdc48fcb3cb75e3fc62f975feedb46f65b3bc671984b2eb96f789df7dc779df7e4fe70fa906c737f3b7d48db7e6a8c3ffc9acb3bf7cdfcfd4bc6fdd9e5fefc7231f27ff3d5d8fecd311723ffba31786d18bfdc7fbf5ed34372bd5e1346eefe6783b4ef5921df703da41d6ee73a13cb21327e8719e3b81d5e8cdd6f86c83b1c4ec5eab94c4cb3f8fe1717228f48fec29225f69de38508f789645d003c10c0538c27a6a0f142646e7713abd7c9a5488b944888fc8b7d59bf14a97397b1f8bd589c9b7e8ac1ebe7c4e07522b6cfdf70bbdb3eace6dadf75 else 0xd4be73bc50a90b80979a82c69bd7a8f1cd754aaafca87d59bf50e994fa6eafc6aac6a746a3f69e46d376e5e32ae537ed3bc7cb944aa9a7d5a6b9dfd2785fafb9f53a49532e521ae52fed131c5ea5444abd193cd394e0f0e6d23e697a1f8d6f2e511ae51fed3bc7ab944859274a4d033cd3d439de5cda274def8932da9b28a3bd299acd254aa314ca3fda97f5ab9448499442a9cdf14c5359bf42996928a57d1a0a697a5fbf6fb4f72d9a9bddd0081a9bed3e56738d6a5472053f19cec56a549dac6f5edad4af0ffdbe567afe4eb875fabe76b2fe2689a6bb6b2e93285e7a9debbdfd7e1475e4cb91905be7d779df28ee4fffeb7c7a96b940e9933af943fbcef10a2550eaa4a6015e9d88a6cef1e6d03e687af7ac5eaf35637acd9549a3d4c9afd997f5eb934809946c99d4e67885029acafa25cafca3f44969bf7e429a36ca3dcf49db61e38df6eb27a211365e680adaee59e6f4cb9789666fbedc5cae122550dae45dbd2affc96f92bf5ab2972feb97ab5069943a699332e13e94528994efe437f94cb236c7ab14f078f713d1f88bcafa654a9b709df29be4fca2144addc4ba7a16a5fe2aaa31b55f43a99b08478ca6a1d2286df2ff89d226f553c9d5f654618db74ade1e8535adab65d5786a3b6cbc3aca6f821a4ffb3514d3081b8f9b7f93d2489aae1f8d8bb60b5f0a2d73fab509687ca63d7bd3ed749bb337357b332357)) else (if i < 72 then (if i < 71 then 0x6548b6b2adfa0ffbb27e719221eb56d5e678eb5675a6b27ef361ff46efadeab2bc0941dfdfd3df2e431dceaebf73f63ba7e734f7cdaeb3aed773965bafb38e3cae453dfa19be73bc56b5a8a6011e8b3ac79b216a863ad3e17b05bf66bf39cbe5fa65e57ad4aa7ff48bf2972919c42738bc1e658b7b4e3224ebcde0410d5e671c42090e8fcb993eaa87f1e6cb8c6051863db956b568bdfe59be73bc6cb5aaa601de8d3ac79b593e83de998ff932cd652b4e5a95212dfa6fbeac5fb69aa5552daacdf16e54d62f5b336dbf33bd8759de56ad0f6319de7cbf255c8bb2a55932e4177d2d3fcb1b92bf5a32862febd7a26e69960ce19e9372f959de90accdf19a2543c0e3d159a8219d710695f58b937071cfc9e3cad92eaaba11b72f1c719bdab627caef9da6edbd676d649dbd8febb0b7ddcd26c4af9b032717ae70e9966cf973becf0b57b8c449b6d458bf70c9961cf5791912ae6699bfebbf5fcbf7b07dce90f77bfd94e4c6e2f6ffceb41d2739f4e34ab7f367f94bd9dbde97253c77bbb6d9b5dd2f5997b6ba7ddf6dcfb67f53b6b81de0ae03f44eb7afbb5effe132ed9e79b95a4a766b2999735254f21b2aed75ded7c9e296af9b6f6ef9321d1b43a55288ef71a51f966f6c6ec256ffeeaed7ddf49763be77aee7fe7c3efd1ab93f9d4e7fd3359bfbf3ddf5ba3572edecff4dffeffcff346bee6abffb9fe433b59c6b2e54fe else 0x1c0f3c9e6f7c3795f54b17ee75c939e675797b6d64dfb7e5dddded7d5b747bc36f77bf306e36c4ef25cb86c3e3dbdcd5c8a54abdb44bba644bb7fcd9b2daf779a9522edd5263fd56539f572fed922da932e7fdb7bbf60d4ef7b65f7fd3bcc1e1e05876fb5fddf6e1b52e38ab2565bc64b7b96fcb7a8cdbfbaeb4e753bf70c87bc9bab7d5f9c97bbfb67faff626647cbb9b6eaf852fbd2d756edfbb6b2533ac5edfe7da5e4749cd7b8707a3bf5c8f729d71f2e594ef29c9aef39b738f7c04d7a3e50baf33dd2cf980d042a82086b183d9f9e596ef29a9f76c60ec51b310df5392ad90753e20dfc0f65c0f20597c3f0bb73e4b6769af33b96f9de59b6d2ee7f6fa9ecb39cc7dd77fefeb2cebfbfaeffa54497f1342df9576f6cbe53fe2465ebe99af7dffb6d3b95ee2c76597fb7ef33e413e82eb96ff7bffe266e76bf43d9dd415eebfff6d4bd230fb6ba1857cb9ffdd5daf6d2397fefe5f4bae6fa3bfdf7b3a6d9b9d495b56bee1e3b2dee3b2a55a9ae5bfed3bc7cb966a69969a0678b7a973bcf96b5b4ddb9b6dae59b2a55a7edabeac5fb3644bb5d4e678b4a9ac5fb3ccf3f7b6fab4cd9ebf1555bf2e6d759be0e79a8bf2be7903bf2fdbee7edb6b2e5b5dac6f5e676cafef6b2ee72cf717f7d93e8c379ad9aaade47a2ebbce1be5b2f5df7c35c0cb563d8df06e9401f066e0c858f8e55af5b37ce778adaa2c753b71ed7fc1) else (if i < 73 then 0xa79f7d24fdc86c1f493f92e19c53a45df21522df5ccf3d2459de54fd482697dc2f1c59bbf8c62f571169d7cb3a7ff23d2e60f2f507f765fd02260da97ec60b4e39fd1226fd48c0cc21325c4e3fb2ee76837b1338fa1fe1faa55dfe97df257fb564c07d59bf7ec9170a897b60de970a2985d3cf78b0f182e3c029a75fbeb4cb6c23fb8ebb7f3bfbdbdb9edbbcbdf691f167fcac8b5c1979d22ee5f2978baeeff3ca08524dafff8e7db3bbdfcff237af795cfe255dec7de45a922765f046e7c965cfd38dae8f74e790f75e3ffa85f39b86edf5be7deb0a194f06afcffea1da5d2fd9dee7e5d6ebfb6f86d7b95e77ef7beac730ec53925da947be75bdffe6fd97cb2ef70dbf64ddbc7f557f89fbdf99add74770fff79b2b34f76796aafa72dff04bd64d84ac7c103f2eb983dffccd3a7cf7b80efd08df395e87ea02e0212868bcf96f597fb3cdc5ab571dfa7bbeac5fbcea67bc1ee5f49bd7c36484b7ae3bf4cd8bf87d6fa916bced75bc5e32eecf2e25f4e5fefc723592f5372ff2bd8fc42549bd64a95d7af54ff665fd92a45e7a559be34da6b27e49d22ee532af7d7b8be4fecb1bfceba75b0cf366041da452b990fb33e267a91e52af6afae58defd52aefb3e6f73555bafc3557ab5eb5cbeff265fd6a559be3b9a8ac5fadca652ed59a37f6be7bbf9babdb9bef8f854b97762997d7e577f95cf2574bb6db97f54b17ee7bc9da else 0xdeff11b7fe66f85e23102cb73e8cf05b679b5bff5d5f2d555bf593fc9bf7dcb7be5ae73dfd08d7a3f423d927eeefd1bb90604b92816e55b7a0e6d285a42df923942e24fd483a96b425eb8237f36b2eefdcb755329f40fe3efd08f7f728d8924c7311fab3056fda92e422948ee5cf7e7b54b0a71f49c792b624fbcdb13a967cdfe743e53896f49bcbfb3197dcff8e25b99f3996e422f417bcef58b2cdfd99f5d25d732d4ac792b6e40f950831fc742c694bba195e77483b9c6b2ec7bf88fbd7ed742cdfcc73bf3de4ee8e0584dc7f4f0a8b21e65a740bf95fb26e878c197efb5b65e56f212f59779d05f4ba4feb8c1097dc3a2d2bf33f8b5bafafb2d699bea79feefb340edfa7b90c73e94f397e46b8bf7e4a5bd2cd7c8bb8ecaeb91665f8fe15e1feeffa91b425df6c2c5e67fd749fa68c2c06737fe6b93fc76b2e45feeeb74f8bf1af48de475eb2ee6275beb914b1b1fcf9df6d64df36b92ff6da58ac25f9fd45ee5dc83b965724d3b164bce4b18e6c6fffef58de96bc22590ba98fd458aa25af483b3dfeb61973dfddc5ea542cb7084d244b641ccef41cce12c971044b24d3e17caf733d671f492eb3d1fa7241ca4bbf74fa91544cdff7be74bf6b6e167e24d3dd8ce0e6a5831fc9c4ea3f983547142fd7737fba44b2bd7e7e24d773ff3af8917576b99f855fae9baeb964a91cc1b855dd9f9acbd7fff365fdf2553fe3fd28))) else (if i < 78 then (if i < 76 then (if i < 75 then 0x73ea4bcf278954d47dcd95488fd44b3542f8be194e913ab26f0c53742d5147240c8323b27eb39da22c49477cf39ea20ab1112c4c5189544896d4885bc837d35c8a4aa447ba247cc95145b410fa088d855e1abe15a6a8442aa4478a254bba5404fb7aa442bea9526f1fb1b1906afdbbad52af5fafff82f07d6b6b0905d38f70c1966438b9674bb2cddd44822d4909361d4b91441e7713793f9208f41fe29a947e241d4bda926f4eb1cf7b4d24c9eef738e158842dc9e058b84c73dfe058822df9e6fd2771a95a27126c4966b9bc89a463f9e6cfc275bff14a17928e256d49f79bf966b19664b3bcbcf91e977e24b91479dcfb91b725eb6c73cd927e246dc93ac735168efeca5cf72b48c225d773f657d2bcffc4d55f694bd679e7f2265263b196acbf20e4ec2f09d65f73961232bef7a9b8ecd74de4236558a2ce74b5e43e9e6d7ee1390ff28af4f20a7ee3825f784e7334d23a337e33cde3d6eb42ae25df1cdfe37c5e7204bfbc73ccc77c202fd35c16e916b25ebfcef727c2e5df75fbbb7edcfe43b2ebf15fcab6bf90fb9a482da43e5263a996dcdbe96ef7bb7efd3a17749c0eb7dfddf5f8be5e594a49364dc07fb9e496efbf678ab8e55be7bb41dff423497ca5724f17927e241d4b7e73bdf271c1b6326f6d71c9e5c5cd65e9e2ed53da52da56fa13903ac74936e620c8e59b6be7d3b6d29f6498b39f2497794ede2fdf5c else 0x7a732764d42e112f9c6dae8414e2d441023f84c8fa8590439d8a48409536c72b532a95f5eb90349530bf4208af7e4558a5994ae19ee7399cecb5d39b428c154183e0f19e53993c34d51e424796f58b5302f9dae984ff019e8736c7ebe0c1e37dc4869e019e060f1e4f5696f52b62fc0178f5339eacf895deaffa5cc2c6539553d51f3a21a8764ebff02837dfa1de2226e9f481cba17ef34aa8df3cbb29847af2d94d09046025eba04eaa9e66a29a0c7e49151ae0d0e926cee0d7f01bc5f529505309e4d229270e2dd94b66f06bf87d3354bc3e531423004f3aedc419fc1a7eb93e1c469d4dd293acb07a7d733edb5ebfa2f5603affa0760ed83f7929bfecdb876fe761e86eb89d7ebfc3f990f702f4558f1b5007c87edae15d67bf9e6bcbbc2e0ec7ef9b3a97f70bd3d4d9fb0cfff1bb97d963d8e4cb75b61fd67add0e6763ec37881b25e95aa3af9bf9f59f7d5d7dca6c92dc3f963c015dae28a99404299206f5c91e8cebf272294a11b5c44664abee2334d698bb85dc47908f82693ba97babe66a21f5916a49bd5423842fe764a52332dc2b7b491d9125721f4947f4cb37d3d482b6ca6689dc58ae25df6ce7ba44ea2335966a49bd5423fae59bf71ec914bd2d11609b7bbea4b7ee83c5215fa65354213da20ef4bdc55a4872202fe73597a20aa996d44bc2f7cd71b1508bfb7b297f75c40c337d291df1cd591d31c2e0884c) else (if i < 77 then 0x679b4b93c021fb21440df00ac47da6dcd0d3080f38c2d3e002ca0078737265fa21c4395e81347401f0041434de9cef31278bdcff8a5c814442f6438873bc1cb88f48014d033c40c093c55fa973bc1cb877c8b9fbeacd557cafb922040ed90f210c809702f70e294b4f233ce008ef155fa50c80c7e5ac8aa9e2f6bbe6bab6dbeff197069ac7194209dfee3ad773eb53edf39bcd76930be19f55bda9dce492cba184107e08718e97c22b4d03bc55ea1c6f56f5a6aab3cde5108248c87e08718e5702f70af94ad3000f10f0567155ea1c8fcb39958b8a5c0e2584d0c10f21b27e2974f04a9be3ad5259bf1066556f36958b8a5de77b14cf150b64bea605baf9bfebf83eff3797950be1871082c3eb2095de0c1e2a2538bc39db5c083f8438c7eb2095a6011e2a758ed7c18c2acef7287ecdade9c13ad7eb79ccadb3dabc1718b7b91442f821c4395e09ab340df054a973bc12e6ae2a3b559da8f8f57a0e73ebac5c091dfc10a2067821a8d232092f95aa01de8caace305742073f8438c70b4195a6015e2a758e37a3aa7354cc8550429a12f82184265e0729c42987543a707845a0529a78992a5308f32774b0ead303555aa712ee799e82c74e397da713d20359c438bcd7544487a2da3bd8c834f1d294af9c3cf8d3e075e8c0e16df01887f70e1a5a3378b2788cc37b9569e2e530fe15bcda6b78afe2557aafea73096d78a932aa else 0xbc1aa579bf796f81a964cd8a553793fbf3d9e6fe6eb79b5ce6bb4993934b916835eb8710e7788ba94cc96a3225445367cbcee59bab91148956ac7e0891f58b9166c5ca316d8e17abc654d62f5a33ae1342f3452e59b362b5d88e185fe3e669de6f4b9d610c9a0274e94257795cce592e9953de73c59c720aac7396785fa04877ae3850bfd6dd7c4e5c7efbb57e7352beb724eb376e736d817537f35c9b533b50bfd6177c07e28203e57aeecda92db0ce309763ee1de82d906dce72b281d602dd7c332897f97796c65c72ebf3698100adf39ecbfbbbdba27cbbfbe54ec8fdddcc737f86b9bffbed7af01da03537f1eb2677dfcd7bee9bebefd46d87b9b6c03ac7c97dd7ddf480b99302f7fcbf0ef467be3b3297051788d6979be7755695f702ef7e5ca6040ed90f210c801727ee3be589a6437800119e07ef50d7c39bd7b9c1d7fcd7f5e3c7c5e9871006c04b5387a643781bea7a7873b8325cebfcf7ddfd366bcda5699ef8ad733df76dafdf78dbf95de7b975ce5c9a7e085103bc0dcd2c17a71f429ce3a5a94337ea0c47fcb834fd10a206781b9a632e4d3f8438c7fb6ea8c1aff9b2cdc5294d2221fb21c4391e971dba6147cb7aad41ae4e69fa2144d62f4e65f2d08e78e39dbbddaf469d6f819d4b2edb5ce63befb9fb9cb96fde3f00f7af331bab2ff7edae737e73f9aeef36975c997e085103bc0269e8698427a00c8037)) else (if i < 80 then (if i < 79 then 0x4fda244b4cd3e678a0a9ac5f96ccd512cebec825c36c6f5f56b7f3a49d95bdd41225a44b26d347e044cdd1cabcafcfcc56b46e22df5c9fd9c26086b315a12ee5fa7bf65cb26c456b9d632a199ad03aa395f7cc77da569a50662b5a11ea7edbeb5c2f41abbc753bc3291c894bc9e8901f82dba13b976f2edfddc86a2eb91cbfd34feb21b9cf5cceef3932be1b6edfe7c7ef39fd0dd09a0b7fd7b70989942cb937ad5cb7f32225cbe4eed7394e79dc3bfc5d6f69ad09addb6ac9327da3f98fbbdf3f733d97696e7dfe9ef7e974984ac6e598fb339fe6fe6e8ed3d5d69afb1d23f7679efb734c254bbfb9ff5f8c5c727fe6b914f9ef8bbded6f4a62fafde56864790f4ffc723df7cd37d7cdf52bc275192317fe7633cffdeb5c2ca692bd645cfeafc87dbcd85f87bb7fa66b7286335a19ad7137d7dfb9bce7b99c33cc25f7fdbef35ea373b4e639d773ef75d628d722ca90fd10427078d1e25e91c6de644c53050f58f0be8bf1ea6b783579a6e13de5bd64d9cd6665b3c6ed6eae2f74c9b8f5f9f63a69944b119190fd10e21caf59dcd3cac57401f04000af86d32868bc799dc8b7fb6de19f5faf754a56d7f92fd7222912ad66fd1022eb172bc6942dd977b1bcfeceeb1a384ce37ebf2d75de0be86c56362b562df2cd70266709e59dcb6e866972b332b99c69f6e4a2f543881ae035ab464f233c1a6500bc39f35cb49af5438873 else 0xe84caaf5feaed1965057202d35eafd5d175b4acd3277bfcecbde3a797359cbe4fdf2524bb9aa4ccf922859e77aee84e93c35c5a5f3cde59b5b63c699ccadbf4fd6babdcecb94cb379759377e5c9f648948c87e08718ed725dc6f92a0691ae001021e671c33758ec7e57c99bb5e67657c9850e8e9ef779d06bef47afd6d7351d2b64427cddcf3ad73e6926f9d6f2e4aaa25e5bbc528c9825aa2920ddff73ed7cff9b7a4fd55795cdebbdc9a5ab216eb4cdffc666e9d5f6e9dcecbeeb7e0f23d7fb975f6be5ab42df2eb763b2bd3ec7addfe72c9adfcbe99aeb96414bf6fbabdcef5123f4ee6841413925c72824e083221d9e66412d25ee77d727fe6bbdcbf6e3fdc52a6934b2ed3f7dc2fd252beb93fd7857cefdfeef7fb43eeffb6f3ea6bffef5f6d29ddb694b7b2f07dd39c4ec9122ed937bb5f4ed209c97bee5faf33cd7da905f59533b7ce996b932c89921f429ce37549964409679a067898a973bcf9b2b7b23ad35c37e7f497eb9228f921c4395e9660a6698077993ac79b2b73d7f97e4ab25c720ff1d67fd3f5ffaeb952a9943e69932ef92144d62f4bba44356d8e7799cafa554a9f64c97cff92994683e672e662f6b6d797bdd9cc77d7eb779bcb92f53aeb7d021cb27cbdcecb7ec78fcb9274bfacf70972c8f2bcec737d92253f84d0c46b932e014d070e8f33a5893763f6555db2cbf66eaeb94ae9922cf92144d6af) else (if i < 81 then 0xfcb874bf5cdf209ac775ca0f21cef13205354d03bcd3d439de9ce197c775ca0f2134f13205351d38bcd39426dedc26695a5c5adda035a7704b20b7441a7f1297292221fb21c4395ea4340af7a5fc28799aa6011e20e099c64b53e7785ccea4b9ebf5681c7359c78fd0a0b5c02dcd618ed9d23a2bd7283f8438c74b14d2340df04653e778f33a458bd31cbf35e76c698d6c295d1ec18f4b941f42080eaf5046d39bc1134d090e6fce3697283f84d0c42b94d174e0f044539a78f496395bd6194e795c569fc7454aa2fc10e21caf510aa5344d033cd2d439de9c1ead16cd5de7fb45718df24388ac5fa2140a69da1c6f3495f5a3b7cca2ddd9e27cebe42cf6f4525175562c2c7abafd9e295937fd5ebe5ac5aab956cdc596727dd6b4947f10eb768ab494eb5b35679b04b1cef5d41225a45742d3dff92f68fcff5cdfee7ed75c26f7e72ba2a54cb7b9df33cec9259769ee9b6feeefaebf99e72c534ba1a2999edf35979512d22997e98fdd4f49fbcbadf39d236e4bc9b7cef5efef77cd653adfe58c2dad333d7fb9eff79b8f29b54409c994c1f458bbf205f1e5badf6f524222c546bf7fd78dd24e94f6b750eacc9275db5cf7fbcd34b7cee4b2a45a3f8438c7cb9104b94cd300ef31758e370ff605a264367baeb92ca9d60f2134f17224412ed381c37b4c69e2cd837d5597cc666fe7971212282f3a094b1d79afd70992fe524b else 0x6b67c9b8e490255bafb3ba3c821f57af1f42080e2f5c3e9a2a7839ea6b7873b8b2cdf5c80f2134f1ea0599f61a9e8f4ac49bc3b5ce71caf3795c8ffc10e21caf5e90e902e0f92868bc395cf9fe555c919c5cf54388ac5f8fd44b32fd8c079972faf5c8fc8440e6b65785cba7ce5cfca8977646455181307aa4478fd777beaf73bb9b7fef6d18b757dfe1abd7b746edf5f76c37fdcebe0d7e6ff5a177b82d523291a2207e5ca764f77b58cde1e27ae353d0177192a6a2b87ba764a07ceb5cffa2b8b6a50ce7bfce7b2ef9d6f9e6d2a7544bca979d422d0ddff79beb11e2efbafbcdd7d343f7ef7a3de7e897ebc7238f46d2e5e6757b7eb86499e6eee32cb3a85c7339736bb7a8fc46fcb86c732845753d2e598653defafbcc903497699284f83c8ed72fb98c5fa6b924eb8a94ec9b6f2ed7975cb2fcb864c97dd7af5f3bfabdd5a2d4927d67352ddddb92e518355d67cabbe3e24bd6459a8aea945ccfe5fa54b794a8299733572a0287ec871035c0eb14ee5149d5f434c2038ef052e3a82903e0cd99def8719d2212b21f429ce371899aa6252bb9a88f8bdaf6138d173ecd5de7a93d83f5334a51c97d6f5aca53fa5d538330172a2221fb21c4395ea6707f4aa6a60b80070278a8f1d31434deec7151f99dbddb616efd77cd75ca0f21b27e99829ace6a516d51ddeff7b43aefa5c595104a4af67d8fd7affb4eb7d75ce63ad777)))) else (if i < 90 then (if i < 86 then (if i < 84 then (if i < 83 then 0xb974ae41eb9c5f16975c4b4bf9e6d6ef556f4b398fb930d6e3ecbabdaa6d29055e1a888aa2b428a712a9d0eb2bfbeadd86f8b10969b7b3f9eeda52a2bdd6ff5ca07d2af526c9552e2d6538bd1e4dc06c2944c29911a2a24ef2caf51c07f232dc6ce9cd4bf972fdf3e2e8aaec726e4bc997612aea24afa49692aea2a2a8a534afe1cbf51c7bbbbbfe66294610ce604a723df7e798fba9a80c737f4e5e3979e51435162d659e6b9fe41552d4c32de55c40535eedfc97e3567e994e8adf4dc97e2e2a4a727d9efb33cdfddfff9be3cc2ef7bf4565789debdf9275b908fddf02fbeb714b99e6d6997e5be2feef5bd4d7e396f2cd65877cc3695e6951dfb6a59c05762a4049a18468a0365548867e450d5ff6ddedd637db2dd7f76d3175d355f146492d0ae2c72684cb6ebbabf2bbf7e1b3b9eeefa99aa3abda9231afca421795eb713e7f15b064c3ab329ffe555cf2ad334f4551c986efae72be7546aa1f16c5fd359545b55c14cde332f821c4395e909dd205c08ba4a0f1e61cbf3c2e831f4268e205d929ed35bc482a116f0ee3bd2af3eb06addf808b139190fd10e21caf47eac57d24df2b3bd305c003013cc938640a1a6f7eaffab8a84cf1a97398e7b2666bfe35bfd7c4adb372f5fa2184e0f0c2e5a3a98297a3be86375b4451395ef9fd2aae475aaefa21c4395ebdc205992e009e8f82c69b5dbeeabdeae3a272eacca7397e else 0x522ed8e88f1f7d85da221b07f7a3b1cc1cb23dc6a339db18385ef836ad8d8fc35fdaeaecafdfaf7273c9b603fbcda1f1deb9f2f7ef5cf9316c3c6bbcd0d97a9e6a346bbcf0e7ea8c083f9fb3c14637514e3e576a7c4a50fbb0a13739fad1c40b73c991a4e873bda2acb94acb083f4cbfd75573e5692417f15e571ed3afe6ea2cfe482a535a0897578cdc64644b4267abb9d206675b8ff0f3391b470b4977c6cb8f61e3e59f2b2fe28d31fd682261aa882a922ca3fa71e84d74539ea257d4182f2377d3e7ca9fde828cc67ee9ca488a5e9162acb912cb08bfdf4415514588f1e1ec777d58a6b26aaefcd5efd72f6b18fdfbd0f773fa3bde3ad7fcb976c8e93a1b0eed102fec70b6f40d237e35d9d18f5b00bc396760841f49368e58259bf0a5a85c29e274a7e85fd15b7413ddac4e6d8d396cbaa94e6941fc386caaab4e65b5e9d46f27a69bd5ebf53627bacd74ea360e6fdf6460bf1adefef59b89d36d18fd9d99b0a50a47dfdcbe79e976c7fd2bb3d59b977ea725723dbf9f3f521ad3efdd932df92c5b9b636fd7d3f7f78af01ba7b3bfe93ecb11239cad9dcdf62cf1575ebb9d7d0bb32dbc0824684bd1d3072a8a1a420d280185ac56a46a3421e1749b126a50a4972aa29b2864f41015452335502a063d24afcc93bcd292e55ab2bcaf67b6744c292dd93ad394529a521a539ad7956ca4a8752e280d444fa1a2a82dba2845) else (if i < 85 then 0x952b453349b65b48b864abe6ab648b5686944bb3a4a85c29c2d96baebcd0d9eaa5555254ae14d5ec08bf7fe4f61222541155c4e9c3f6c474eb37cb6e89d64e46f891648b924b4cba6a2ec854259bf0c549bc144c91a4a85c29328cfff5fb42d6bdf4c8ffebb7decc30ed79115321292a578a3ae3117ecf48c0d45c3efaea57af36ab8c47f8b54bcdd55816be188996284951b95234fef5ab3d2f61222545e54a5163316c7091ad57eecfc9e73a8c5c86c4488a52346bfaf54a9b8d43e5732946956cc257229d522edfe08f5fcdd5192f74b69e1727e5520c86ad0e537309ce252ede1dd6efbdd95f22f92f2645afa837c2568d31886c5451cd4515b1967dce86ea6cad928f979a4b3785edd7385bbea473ddcbe5f7f8c564ab97721db7f3fac5644be7226eff6164a34a36e12b9614a5a838f6e34789318e83fbe5c90ed98ad31c2db2e5dfb9eec4f14267eb79b2b1acf1c61fcbe71a8e083f4cbffb45bc3ba61f0526ffc1dccd6afbb071e85402e3653f976144f8f99c8dcef2b4f810d5d930fdb8a70587f7986cf5aab9f217f1f2987edd1aff2c15527309a794174ed2d9d2e76ca8ce86ea6cf4d6b8e6a22d3f303fcb61acb9d6a353a988fc1992ff5cc111e1f7a9d45cc0ed38912dfc1bebdbbe378eea573379fbbac1bacec61a1b17d97e95dc18f1c34d1dfdb805c0abbf4a46c96d31c28f241b2da4e6528d57c9267ca5 else 0x31c1c6ec1fde9d39def12bf76ce59f98df081b97a665a68d68910d36b2354b3e5f8e530d43b66c19eec3f6c21847603f4367abbed4b61b3a9bcf8b16e2d877bf3a4c711cc8f0f29210b211a7b9e8215bfe3e1c8f8b6cb17eb5b1b0d5576a30c1c1ec1f5e9e39de0de0fde3a70537c2c6a55f393fbc6c6304f6438b6cd596bf4531c24636d778dcdf8218efabce5622f970c3cbbbc6eb90f1db1223c269f585a38c6c8916d984231b6c64ab878c6fcb0fccdbe21bd7d75eee2b1929c17d60bf7f05b8fd7e39de77bcf06fac70bcea1bb3b71f668f6cb4b1ad876c3f0b6fecf6d34d45e371a7115ecd4ec92d06f63374b6ca086cbca1b3f9bc5e918dbef6abb1545c6ae300865769291d643b3ebc71ffe1857353dcf86d75f635dec752db3edfd3c66b78fc1a0f2bb2c9c60f45b64d3fd8e8f3c30b574654bf9dc836182f2b25acf1aa7dd8d2b9f0e28dc35c3229eb5794a96554bfc178f94a8aa7e1e507e38d51d3ca08974f54bf9dc8c65546d2ab87971fa7a7e18d07e3d548c2a5e5ca785c3a57cdd5196b24375765fc61ab873c1db24946543fc8f8f57c75e59df15ee3651ba37fc5e8fbf903f0e6c4c8fd4636c46836c30b1fc6633f9f8c178f4b87f0e6dc8151fd746298b3d1bc14a5e8e64e514dce993db01f07bff026273d7d1c6cb0095f9b45ab4762a4584aa54de5aa3d2f5d11932dc9e2a4c2d766f52a917ee99014)) else (if i < 88 then (if i < 87 then 0x17ad6cd5e678352aeb17adf915ddb0c5f7ae7967c811231f6ccb6c3cd9b8f4a6cccf5c5ad637c75c2645b6f9cdd14d5416cc8379dfac5c2edfcb5abff31c6cb039c78b56ad89bfc9b13bfc38d886fdd2e471b0c1a606786daaa7111e873200de9ce3e5fb4d1c6cb039c78b564d03bc1a758e17ad1934b2d5c0302f6778871f6cdcb05f560e36d8d4002f59b54cc29b5135c09b1bfd32ccc1069b73bc64d534c09b51e77833cc8379c91173b0c126ebd7a60e4957b46a73bc6c71a8ac5f86942b596d9a09235bed85d8978b6c1d52f04bd63d6f3d64436c078ff7ba0efbb0dd103c1e6164cbd68eca453659bf7415fc92d5261fbef6caff00cf479be3256b87078ff7b474f40cf06e78f0783559d62f59e3e29ba9df1c6f2ed0ede36083cde7a52859311225d1d22be5aab17e215231e192ae05f579d92a9152e9971e49518a664367bb9bda254366bea1b3d52b4e32265b5294a27b1e17d93aa6595e56b4d629f2d981fd9e917b4c91dc7cd87e980e795b592ef54a2c03fb193a5ba7244c8834a686cee6f342255f0a26525294220ebe6e6a15aa28ff8eb7b6c5a1b17e0d132377136b758a52e381fd9e9280514c97e39548b650e381fde2a5b2ecf3a2a45b3a2545291a7fc7abb17ec5122aeb145516c3c67ac8562cf7a7a43372f51227334abc772c73aba8464367f37911532ac8c1ef7e95f1b8c816eb1725c5c1b0555aaa else 0xe919e0b1c683c7532dcbfa95caf803f0ea673cd5e2d4b4e8900db5cfcda59128b271fa7506d72bab25cb79c8de6ccc3ef4e36083cd395e6dd715e3bdcec1069b1ae095483d8df0145306c09b73ccc1069b73bc1829919a06788da973bc59313b31e6df6cb36a2ac1c1069bcf0b9118e9942829911aeb172789a9cf2b9548e91142670b91d9d0d92e2a8d7d43676b9522299110b9e771912d4658db81fdfe94ca084544b50f5b6704f63374b638414d0d9dcde7754a89103a5b88a4c65754f2ef78a969ac1f6a3cb0df53529a2ec7eb8c07f6ab2cfbbc282174b6f177bc1aebe710d92a8b61633d64bb4b462e4466cf7863c868e86c3eaf31d8b285db8ae92ad922ced6ce27f626c76d0fb694b3413a1b9759ce2ed84d999f39db6bfdcd71ddf48870eb6fdeb9c4c8ef6c1c6c306ffdcd344717682fbaa9f8d6afdfdf3c4cb9e43a7eb657d69fc7659e53f7ca5af3e36083cd395e88a40da90b80979882c69bd3bdd6df4c7f2f0e36d864fd422443ea37b178e4d15eb3cffb26ab1df938d8605ee6c38f2e1cdf9a830d36e778215217002f31058d377f73fcf36a7e1c6cb039c70b919a067889a973bc1099137b11e361f46fe260834dd62f436a73bcc354d62f443a2443e67062f41b82d85b7ccc6c87d53eef9b3e3cf2c1c6e57bde813998f74d1d2dbeefcdcdc1069b73bc6cd534c0bb51e77873c1af86e194b371b0c126eb) else (if i < 89 then 0x5c7eb9fb3429e94732ffb170349665b659ac35964a4a7da49e3f6c1c95c8e2aba7a4ef4971b0ddd38f28b3657ee7cde9e3d2a4649dbba749f9e6f84f99ef752ee7f0fd786e73ad32d7532a29f51162b66fcaa6f5ef3afc6d73b0b19c2dc31c6ce187b3e57d311b97dc37f330d93e150eb6ac73b0b5d3a4b461e398836d4d49596b3a9b3df4558d5ca97cefe14a4abb275b3b51cbed3af7dfd353b2edd4c8c1b6100fc6f066d46266b6f5e376b6eb1c6cedbce7605bafc3d9e6eaed6fcec5f78fd4710d8fdb1c6cb039c7eb14ee4fc99a0678c29ba1a6cef1b89ceda16f63e460834dd62f4642a5536a73bcc654d6af554a657e46586355b337fddaa9b16bd4f47696c6d7c31c6c9414335b7edb1c6c79cfc1b60eafb3fd9c1cb3ad39d8eec3f5cec8dddbf52cc91c6cb039c78b9348d534c0eb4c9de3cd256f3667c11c6cb039c74ba25322254eb897089527e539c99a0678c29bcd52e7785cce94944889d488da873a64bb9756775657460e36d864fd22254ea2a436c72b4d65fd22652e0d6e77c656a6d713b238e23737df5cebff08f055fac8fa9b3f97f35ce7bef33a21530e36d864fd7a244e8aa554a2a436c76b15c854d62f5a7a25527a64268c6c7596cebe5c648b934e89921eb9e7ad876ca1d2d90e1eef63a99cd4f661638de0f108235babc8a672914dd6af58a2a44768e3e92cf91fe0d1a6cdf164e3c1e37d2ab0 else 0xbef97315b8fc1b39d860738e972f350df07e53e778f932ff66afdbdff48de760834d0df06ade39d860738ed72f0d1330f552d3002f5f8053e77809d32fb3fa215b0d86b8ef7ac8d630f73c1d4236e27640c07b6086fbb0fd4640c0533f64cb97e0d4f590cd395ec008c7d360f2df084f385d00bce07810c0034e4b23bcdf7810c0f32d83c61be797830d3659bf80a99782c997da1caf5f825359bf860998ef4c18d9aa30be7db9c81631f572cf5b0fd98adbc1e37d30c47dd88023783cc2c8d62fc2a95c6493f52b98ef703c1526ff00bce1f4339e703c6cbce03401f080e361e3fd9639fdc62d3fdfea0c49deeef7fda66c8996ace77a90c88670360e36d81800af5d6a3a84c79bba1ede5ccf3c071b6ccef1daa5cebce979db9e2d991c6cb0a9015e9df3b69d830d36e778ed922d350df07853e778b3fa21db6ddff590ed9eb5c16b0e36d87c5eb6344cc0d44bbcb44bb4d458bf7cb94d7d5ec2f44bbc644bb4cc86ce768321ee1b3a5bc3b44bb6dcf3b8c846dc0eecf7c00cf761fb8dc07e86ce962f9497ba4ba525383574369f1730f1d22ed9122dc2f13498fc3b9e701aeb972dc1f1c07edf0b70ba1cef371ed8cfb7ecf3e2255bc66fcbfafb7dcfbcdef4f63d5c4fc9b63ededea745377be36cb9d9bfd9c6d970b3dbed956c96edb6b75d0fb7dbf5daeaa48d5e7f59d351d34b634bde75785d8f385b761dfeb68b2f7d))) else (if i < 94 then (if i < 92 then (if i < 91 then 0x2dffcdfb62362eefdc37f330d938d8d6ebe458e760cb2f07dbf7bb468e630eb64767cb3007db7a6c7f59af8d639d838d16635c9d630eb67cfd259fc5e95cc7dc67ce16aebf7c9f986f71753d85cb1c8ce1fd950693872931f57572c9cdc985e77c3b85d3e27b60eafbe571ee80576930390ba7df779e830d3659bf862998fabb100787ccb72e5cbce9179ef8b5dbf57502b7d7bffd025b1d731f0c8ce1d57b3a0c72bc773d5c9c5d5f2707dbf2e1025e78264e99d9c6eb737d3deb7a3872b0d5bfeb71b83672e1accec7c1069b1ae0454b3d8df06a5306c09bc3d97e5a38d8605303bc84a9a711de70ca0078737e39d860738e97307501f08653d07809330f07d753b8b8f8be97851f071b6ccef112a6606a1ae00da7cef1e675f8bd16ee36c57a315b56c0c1069b73bc82a96980279c3ac79bd759e760834dd6af624a26621a26610aa636c7334e65fd4aa662e67be5e26f72b7ccd990dbcfc77d4e67abaf8d8343ce569c4d9c3edc5b17aecee0f8751b3818b6e57b5fb80c73f51766b6f0372b075bfdbb066e0fff460e36d89ce3f54bbed434c0034e9de3cdebdfec7786177e1c6cb039c7cb978059f74b4d03bcdfd439de3b5fe6e03ed421db9dfe922fc0d5bfdd59e760834dd62f5ffaa536c7fb4d65fd02265fe6e0e04b3fe0f4f76f306cb5fd4ddf620ec6f0f27fa5bed05e32b9e4da99e7e6f5377fd390f7bedcd75f else 0x1e73dfac1c6cb0a9015ebbd4d3088f376500bc79bd8aa6de851f2da8a7c0c1069bac5fbb644cc3d4e678bca9ac5fc6344cbbccedef71717ae4471c2d926d9c6ef316276afcfb7e160e36d864fd6aa65d1aa6533286fb667e9a97a664de98accdf16246bd99732aeb57333d93315cce04cd1b93d265c2c876a511dec4db978b6ced021b6c49533f9aa46e6f9abcf5904df4900d04908dba2c1de76d078ff7c3d4617e9737e6393af761cb99e6081e8f30b2d58cf02cc4a95c6493f58b998c69180e36d89ae33df773a60e1c5e6d8e377f346fcc0f93d3f1759aa4e18d7f009ec85da8d3cf78b0f1d20f6f2614bc39fdf0a6db4bc79be361e3719799e8089d2600deffe13dc79de361e371cdbdca11b5cce9374eb73ba57ddc9b6f8fdbc4bdb791830d369f972d0d533329533235d62f674ae636f5793d933225932db3a1b355666832c47d43670b9a8c69987b1e17d9a2db81fdbe196a0b741fb64fe63902fb193a9b736ae86c3e2f654aa661b2a5397e668efefe66cbd95f199dc6fa2a77bb643baebeddce5b36e2de36ddd7f32defb6372d6385afda9275e16b7feb0a676bd799d968253a4fb8baf838fb8b05c637eebc9a3eee3e0d4cba976fe69f18aefdcd86a905537fa9c0d45ebef973b07119f3c908c7f53418fa0b0586986d285e785c7f8ffad5d7677dad5c7d717c62d6f5dbde64362eeb612edf160e3696b3e59783) else (if i < 93 then 0xa9cdf18e53593f6a4cc6ccd17da2c876ef196a0c74fa717a8e76274ab85ecf7aaee792830d3635c0cb987a1ae11da70c8037679a830d36e778b55ecfd1f644794dd61c6cb0c9fa554dd4044dc6f40cf7d57c340fcd1bf3cf646d8ea7decc3a95f5e37216de54dd278a6cd2edd1c1e9ef71f61b937e43a7bfdbf7f671ef66e46083cde7a549d1644cd0d458bfa2d94c7d5ed4a449cfccf1521d4cddfdc14cf74ac7a6f338fb35c9be316b91179dfeedc9b6926d333b1fce962675e8ec7adbcdd6f28e7b93b858e77dd3f9356a7af1a5ef87e1d2c6a44f6937c7fbceabe9e3eed3a7a4f3cc3f330b3feede1a93ce3a474f49b7ff99f5d71e82ee7d8eb532538da9a7b4dbe3eff89bce7dd8b8713b8bd9b874de61b27173da9874e6177e1c6cd69865b6ac5362f21c6c1fcdba1ab3cc96ce3ac7adafc610b38ddbe99ef7cde6948331bcef5f2933c93597e77c16df9fc2c1069b73bc9a8919ee9b7966b22e009ef066ce2968bc79dc9c9dca31cfc1069b1ae0954c3d8df0945306c09bb3cdc1069b73bc9a899992a90b80e79c82c69b15e23547af95b3b3cec1069bac5fcdc44cc9d4efbbe6e71cdd6e2efecd94b3db79dcceeab75ebe1f864b2e6b1d66fccd1f362e676e9cdccccc564fe294830d3635c06b987a1ae111a70c8037679b830d3635c06b987a1ae111a70c8037f3c62f071b6ccef1daa52e001e6f0a1a6f4eafeb39 else 0x36ae9ee17a5eb8e460838de0f0e2867b6eb2de0c9ecccdba5382c3e3724e0e36d89ce3c54d4d03bceed4395edcccddd999d6aee660834dd6af6c22a771e226710aa76bb8cfe6c9f9719e9b17e7c3f96bb236c7536fa69dcafa354ed9703fce679333afb39517b7bf24bf31796cb64ded6cd9eeeeac0bdf732313ef5d1feffd6cde6df1f4bf4622b2cdf7757eb7c3e0c5d9f6bb8d72b6cbb61cafbbfbbfdfeebe88f786753688df6fd6d6ee3df5d3792caf8e5ddc1b39d860f379f1523879533771533635d6af37f57985d3377593365d33d7948917e1fb8a17af2ff88547939c8dbafdfdb8d44f86f6c9d634c5fa53d6e0c1a9ccf6fe6effdacc3ceff4f7faec6fea8e7e59dadcedef217eedf43ced6cedf74a36cbb6dddb9e67ab6bb268a7df67a7b7a94adc6ce36c325bcbc3ee4deb789e6cf5fb996c15265bbb3618b6e2fb6a385acdc2d9d65973b6fb39ccd56a88d9d2cf6c756e7dd675783d971c6c791f2dbf8983ad1eaeaf33cdc1b65edfdbd7f19e836d9d690eb675d6b9ecbfaeb75f94765a9787d938d86093f5eb9aaca99ada1c0f3b95f59bbf8c7eebebec6ff6de3abbfd6d276bf09bad553818c3fb2b8d665d1d61e372cedecf696eaedf645ba7743a67b97546a71c6cb0111c5ed0d49bc18b4e090e6f5e43c72c071b6ccef17a26686a1ae041a7cef17a665e475743571fc73449b635071b6cb27e191334e19e)) else (if i < 96 then (if i < 95 then 0x8ed4fbabccd6fea6644bafaf1cb55ff8afb49057bf35972f19fe6cd6edfcfbd97c3339d8a8fdc2efff78e1dfe87a352c13b3e57a64b69a43f1eaf9ade7faacaff720b0b3addbf52f075bb89ef7dfe967e1604b0eb67abd9ed97cf94d1c6cdf6f3d3d682eb39cba90fcae64e360cb342da65e27ae5d0f3f39f5f2de6ff296b9f077fdcd3a7c355df3bfc7c1069b1ae0b50bf7bb643d8df004be196fca0078b36be46083cd395eadd405c0734d41e3cdb415d7ea7ce7b7c2c1069b1ae0b54b3d8df0785306c09bf3dd2eaed9c3c7c1069b73bc5aa90b80e79a82c69beda1fc72b0c126eb572bf5339e6bcae91739b53297078b3b1b79f66cd95c7b515eadd47bde37c78bdff766dbc9b6e6b2ae93e3adb3adf3852253e7d6f59c39f138f238d8605303bcc2e13e9caca7119ec8cdc45306c09bd7dd91830d36e77871531700af3b058d37d79d639624db3d0e3272b0c14670783dc2fd23596f064fe6669029c1e1f508f78fe43c860c468cf490ec3fc2c1069b1ae0d50cf7cd642d93f004be9973aa06785ccea971cdc1069bac5fe17c292a715333a1529be389a7b27e7133d70c4565fd1df875a7b79d63ebe86652ab33870e152eb9fce6f575fe208f6e96be779fffe3e26083cd395ee1c44d4d033cf1d4395edcccddd1f9cda939d86093f52b9cb809576d8e279ecafac5cddc1d9bae873f7ee3716f75cdd13f7ee37cff3068 else 0x27ca65e3604b14e242b263c6cc6c690eb6ccaf39d8f2a7a9df42d653f77ef3fdc2143a1b075bbd9ee37af030b99e83ad9e770eb67aba90f430194e0eb6cc73b0a587c9347335075bfeebebdfbcb5b385bfb61a3bcc7dbd9e7fb36d5bc97738724df3c27cebc3d5f78cb39d9c6d1dae85d46aea30f7ebf030db7f9f6d7faba6fdcde03247ed9730f95f2930f53c9c79369d0f67bf462e9d612eb9ea4aed26676efd389bb6d5e4c22f62ea5cb83d7ff3e9395dcdfa0c4edf57ffae61e3920bdf64cb61bdf7c070b0c126eb9730bf59bbe2aa9ff186534e3f2a4c3e5d4dc2cc54185b4dba9a5f66b83a776339343099e75c0c6fdc0eaee6fbcdfac264ebcbcbdf6b27071b6c6a80972edceb92f534c213f866bb2903e0cdc0d5e49a830d3659bf74099c34aefa192f8d6b37e5f44b977435793387074ffbed16a7ab69b7ebe9f25dddf3be99fe6ad06c5cb89e6ee7fb9237f57aaee732cf3544b6fc4e39d8602338bcbce1de9baca9822773b3efd4d7f0e67a72b0c1e61c2f70f2a62e005e780a1a6ffe4eafd733bde660834dd62f7202276fb827e7c1796fb27ec6536f569e72fa050eba9a9699f3c2f70d0ffecd7e19e1fb7e67db6a2c2ddf706297595ea6d06b98d37f23071b6c3eaf62f22557c2556bde57621c1c385cd6d7bfc53d2f6ffe14dee05a49cbfc6617677bcdbed5c0f6cd7a3b57d6c96c2def9b86edb0fd2ec197) else (if i < 97 then 0x883caebeab790f33cc96e73bb9acdcbd3d945faea6ab490f93ae243dcb9bade77d335f87a1794f8aabc90557123ccb305b9ef7348f13ae24692f25fbbd27864b979aae243dcb9bade77d33fbf2dcb3e47d5cf01b672bcd7b525f0d97ae24789661b686df37ef19bf4af3283325fc3d2ebf85b8672966f37949ecc70d17123ccb311bc12fef7fdecfc2d57521e95986d9405e663f168ef8f2a4b985a46779b35d607ade37d3912a5672f9bb1af72cc691e671f7eb6ad2b364fe1e57d185a0ab41576267c92f47f2abc5ba85dc6af2fdaf70997f6d21b61a5b09305b564ccad496a985d46aea30b5923bcb9aad6a02a6e57d73d6e760e3b8e77b89f47424beff255f97d162350d735c4f81a185d06ae830b41236db2f13926dfd3c87d749b3fed4affdd9dcc7e9f6cf921d73d471fd4a36cbd62cc0bdf497fafa763defedf6fa3473356cfc5732cec693ed5b5fd771b83e3ccce6928d838de26ce95532ccc1467136f5ad6f863adb2fc3c1c6ef6c19e6923996cb37071bc5d9ac38f6507e39d8d65771ea2aed6fdebfd9b8448e24d938d8323d4c9d37be301c6c59cf9e6cb5d51c6cd192ae263dccbab6fa842d26385bd3dc33cef6c4706b4acbd73172dfacb47cbf99e5f2b2d157f2cc6cd936079b1d26dbce1ae1604b0f93f93507db2ff35ddfd7e165b6bffdfd66fa8fd9f8addb257f2eb93575cc73ebfa3791a30fce164edf else (if i < 98 then 0x9f632e642c6dc6a93e2b556463a1a764c8a136f9b8cc72b3f3475698c7659e63f94756831f071b6c04879731e30e99836aaae0c9dcec90fa1ade7cf223638772a6efd4182564f85a986993af47d2b08db9b4c1ef9b7581cf98c18f83ed9d2cd9609ec18f1ee28bced30eaa68f8ea05d0a66fd5e9fb5e7f9fe660cb726db3b565c9767cd1da8653ce967cb071999eebdcdbe097b58fe14bd656b6b8d7d9ec2b79786753bf924fa7df5f2eeb75fabe2edc37ef1f0b57157d73379efba66c315709f9d6338d9a72c9c1069b73bc62e9149183ea02e0096f269b82c69b9be3dd51d31b7e59183df01b73e1ac792e39d8605303bc08a9a7115e61ca0078738e9f8f830d36e7781152d300af30758e172173616fe61768831f075b25a42a4a2e791e071b6c0487d7293207d53a6a6f16b6d7bf1c6ce164f971b0c18633781122f241b5f4c213f96685a9aae0cd39e6791c6cb0111c5e84c81c546f064fe6668529c1e14508f784e4ec6bc856189c0b7c18362e9c35ccc1061bc1e1a548e6a07a3378ca9b2d28c1e17139e7389d229cb65e9b61aa9f90bfec6719666b7fd7efd379f56cfbbb5edf4b7e325b32dbfbfe6dcfe3f1fdfa49dde7bfdf75bdfe2cedac4cfdba9eeb75fd5d4fdfbf9a74fd5e120bb37d256db667b67a5f30bf29ddad4ec9f7cd6b9d575fef01bfef1e972e443d0b02bf13972e245d4dba92f42c797f79f55ec5 else 0x56ac1b958b6cb27ed9ea16ce9bafb7f20fc0c3d1cf78373c6cbc1a4d003c191e361e47e6f46b13c73b5ef74ba643e96a806eb9efd99a65a3e5b2e671ebac752edb5e7f17c8653e1fd7cefc9a7b77b4bf59b95c73c38ab28639fb4883dc3ac72aef271b579cb0ceef482eb9f7423bd79cedb009eb856f7b9d15d59dffed3fe054ce96792e51c55c071367cbfa5cff72799f5ee0eee184c8f41137bc90f71c6cb9e6da0b392fc4dc7df8275bfe64e3607b2764b570af286dceb600af13becf6c39fbbaebb4fe066e9d6f95c7adb3e6d3a414ef3bec20da913f9733375ea72f55be723f0e36d8d400af8eca650c80e72be798830d36e77875542e038de72b7f33ef4aff058cb3d55027f7a0fc39d8605303bc3a2a9731009eaf9c6d0e36d89ce3d551b90c349eaf9cef75b1d679aed6935b67e56083cd395ecd36cdd492ad44ea1c6cb0c9fad5517dc533d99ed9eaf956b5ff01d7cef71f70b08d3adb3adf5cd65a79b739d860738e5782c84195cb40e3a9cad91c9730a61de3546f085caad21238d8605303bc14552e5303bc85ec8b610e36d89ce3d551b9cc399eaf4c3b7cd53946a51b9c8dabebff9e1eac939b51e9d9740fca9f830d36e77875542e738ed781afbc46f5669b1eb4640b913a071b6cb27e6daaa37299ac5f8a2ecec69167b22dbccf6ccee7abce372bbe023c5b9b38b5340d3684b37199a5afe439e78f36e354)))))) else (if i < 115 then (if i < 107 then (if i < 103 then (if i < 101 then (if i < 100 then 0x151ac82b70b0356f56cf3107db40dc2c57c11c6cc59bd5ebb9ce1a6e7d5f87bffd92b329fa33cd3c8e2df0043ea8c2185ecda30bf2e14c73397bfa454c9d9bf3e1e4e679ce34a529e46b05616e152b555873b0c1e61caf5c95cb40e3e9649a4ba7cebc864ee8f799d0836ca694f9dcac4160009a5732e9bffef7458857cfbfdff9faf7bff35f821fcffb4cffaca1ef7c3dcdc1189ec841f55d0f2717ce98e71e947fcfe360834d0df06a7e39d860738e57ebeb7ca73c0e36d8d400af66f8e571b0c1e61caf8eb3fe9b71b0c126eb57a6fa001af0b85fd6673ad5ce62c8c61d23e4cc152340b04e3371e17a8eb9bce7d639bfe9230eb670bd78d03a53c5142121cec6c1069b73bc62552e738e2793d7591f03b3bd21ce16fec2b67c1f8bfb381b0eb91a8be26cf57ec9fae660cb7b0eb6f70d39d8deef1a72f76fca642ebfc283d6f9bfa384830d3659bf6c45ab7299ac5fb16e728d2ea3f74b8e39688db3d157f2956e8a563acf7db372ec5cf2bc3bcd2b569a4b0e36d870064fe4836a8ef334af4de9931771369cb3d957f20d916d7e7334d6779d35caa5cdfb4df937071b6ccef1a2556bee75caec5c72b0c1a60678c5aa5cc6007832799d630e36d89ce315ab7299733c99bc5e27079ff238d86093f5eb56b9b2d5a6ca65b27ec58a56bd7c5e9c2cf2cde4225bb774f648dfacf5900d67078ff7b6643e6c967e19783cc2c8 else 0x56a992ca65b27ea1d229ace5d4ea06fda1f6be2dabb3ce11d34dc5e2be676b189956f96a2c0ec6f0440eaa6d80bca73c95f7f33864b67c73edfc72f5b64b4dc46c99e7f2fd0e5cfb5bccf6ad8c04bf9f9ad2b56e075987b65a1330db377f596ca55f9dd66f6ece1ac1f2e332fd947075ca35f75e2fbaa64d67cb9a4f7954d36be2b87c7d5a434a7ef595755b53a6f3155ba7f5775d1db884381b075ba6b9753ae7ca78aaa9d7d938d82063ba2ab271b0a56235f7e7dbdfc4e236629c5f53c3376b73f9e5f2e9bcffc9c6bc59daad89832dd71c6ceb7c73b0e59883ad5ecf35f7878cbf88e9e976ce87b1755a735995d9b8c2c8c1369e385be6531ed5c47d730e9534071b6ccef12244e4a0ca65cef1b82c2c7f53309e830d3659bf02111e54b94cd6af5edcf74ac1f21be2d7f67903e69ba1580ae0be2ad168efe9facfd9de6d5a104ed7db6ceb354db60708bf69b2d5bf5c72c19bdeeb44d0958f83313c91836a7b53deb9543eee33c1185ebd7fd36a6fca7cca53793fafd6e9a1fbd3ca1582dfc7afd72f9f7fd7ba1d6469598434ad77bfe4af4373b071e97a7a7d4d5bb046786ff6cef5dcb4df3bd70fb3d5d3f7f5e15c17640defef6fbb8cb9cc73b0e57b95ce9569e26cf59cb97aceaff09bc61c6c793f8e16d74658e79ce7606b23bc73550cccf69b85d76f956c6f0e367e67cb2f075bbe5ff2fe4d7719aff327c9f66e) else (if i < 102 then 0xd77db3cefc97830d36e77899223ca8721968bcd372b134cbb75fa6d0f6a66cf56be4f20d3c28017edca4892fe36083cd395e1f2207552e038d07909315f3278f83313c91832a5d482edbdc3ae7f5e3999bdfc3839295a63c9f5733e982c7521eb4ce1fe5653e8f830d36e7782d542e038dc72a0f0ffae69b830d3659bf5ca95cc6e9d7470bafe53040dda03f566f3af3a174ba8902d0853edcf76c55935a5b5f7fd7edd168926c74b3717a6c932d9d28ebf5a4c56fcb58e5e35c66ca13a5a8b43918c31339a8a647419929c3cc99aca95b09b3a6a87973e99a7299e65863a5834a9ee916f285e0cfb1055e0de71d79b330cb8fcb2c976f3ba8fd689d7f9da3f6131e54ed296175a67bdece553155e032cdc1967587b371ebaca9e96d2eb94c7306bfb7a96bca4a1aec93ad7279a27f9cad68decc6cb0713973b09d64cb2c17926d9df58e1ee5e5c1c6659b836d9d596e9ddc7dbdce0aa1c3d62bc19785b9f4db5853ce996a534d1c6cc96c8bae699dd9b947dca26b5a67fa3d7fa9305cbee73af79beee1f7305b5bd33a2b6a71e552d2d9c233b71e1e94b5ee93cde66c41f3ee99f7577950fe1f67a3c6bc2dd339d860738e5725c2832a9739c7e3da6959ae12cbea6c76b6779a5367ca7695acdbed5c0f5bc035cd5f0ee083526afa1a6b4acbb4e3c7a5fbe5fa3f0e36d868e25549e5329a7896657acd3bbf278f830d3659bf else 0x2067536b526f166ed7d165c0f76c75da96e907adefe38f950f391b42645bdfc777b3bce77bac92cd0efa4ce1559a8aa6c6a82b548146d05cee4b02559baf1f4685764abf519d2dbfce361b4db675cd777b5dff72c975b0cedff3e47133aa7dda6f5eb7516967eab8a63ca4d3028a404fa10e94163dc898fb9ead577cb53ed93eced631e3e7cd1e9d8d33754d99e960d7c4259779ee999675d6398aca7d7d9b96614d3333cd44659da63235851a420b68c7b3050c412bf2bef57512675ab7d7533adb3a4f3783adcdce54d3aae094079b484dcca8f8bcd714ae6ced953cb7e89a8a07adb3525460cbffd4d4e6165d533bc7dca26b4aced12fab466598adad697dd6543b05a008342159ee7bb60aa9ad55753662b6f9bb9e9de94db9af9afef90f67559ded9bcebed7d3a65c72ccb188d992a3d57c1318e06a8a7919575253fd9bccf6958d6f2e59d3b898ed9bf99049e7c7684d04bff7d8e511fcd2f97aa5831cfdb2a98e05cc9667bef6d5b1a265cc65a1b371b02507db37f3e9426713a9e95dd1192b7f2e5fa3a19ded3e9d71360e36e558f592c732f54cf9ceb7377b38dbd5c4c1a61c0ba4a6e34cdfcc73b93ed6d9ee03ce96fdaedb99aae69ba7e5e158b071992d9c74cbcb386ed7f4cdf7bbc29d7a2c634ddfcc57e3587f9cf365f9f20a7e1c6cb0111c5ea6542ef335bcd372dfe49b830d369a789952b94c225edf9c96)) else (if i < 105 then (if i < 104 then 0x2915d22b199244b29295c4bdd0090a9d2d60aa2559c93a6d47f89124b8c050092a91f35512a86413be70b54ba62491ac642591fff52b748235307fa113f4bc7ae99464252b8747f891240817954565e9a84a02e1eb975c4956b2c6bf7eb5e7952b59c9022e860d2eb2f5eafebf24f1128691ab9024929835fd7a354ee22576a34a36e14b972492080efef801c70b9dade7ed06e75f17df88f0f3399bcf09fe95fb8ab70f1b0741d836fa9ccde704f715954565c1a62a0954b2095faf249144f6e3476bd98d83fbe5c90ed96cd3bcd0090a9dade7c1c6b2c61b27eb65e910e1e773025427c0f4a3b9f26fca6b1f360e82c078d964bd2cd488f0f3399bcf09509d00d36ffc869ca6107092ce963e67f3390195a01287e5c76518a90495586f7082bb4890ac97a5c39c8ff023494025a844cdae9240259bf0252b59307412c942dffc1109d6ffbd9860bd5d265823fcf2ff6a3e3801ccfe2d4cd0ab193dfcfb9c2d5c92679fb33da97b3dfb97f03987eb6f84b3bdff70feadcc960dbe59af2cbe7257d1a7a9e6b37690c6d95c7634df3a6b15d6b7eff9ccdfc7e1f9fdde8c2aacb7c9b6fd4244b69fb385f3f720678bd41a79d077dd0e9769e36cd9543e1a0b8d8ac1d98e6f3d9ed3a446c5e06c755a679cad4cec8ed704db3d7c33fda09a1dff66b035fcd66d90a830c7dae6c39afefb1b9550c974b6f57d9e1b94f977f8afdf41 else 0x029704ef844df398206dc836d773f9f0f69bc56c1c6ce3373544d3d99253dff8ff57664e308ec906dbaf866c7bb26df3b59c7cff0a04c904e184208c1a1336088e09e6ed37d78fbc8420577212645dbe3f85838d9e924c201b8b85b38db041504f918b04c704ef84ed732a0932cce56b39241270108cf3f95e731040409360968b6cf9444d8bef69151370b041000168bcf9d5d9f2e16282d17839f077861c6c108864abcf733e5c2f2bdc9260da09deffa65f781bdee661fbf2bd211c04c96ce1d3d84cc08513826aca315b38d609f2e76a0e09600c6f3e2d968b04ebdf87910b4f4582bce760cbf79a938b6ce15827c879cd793b4198db09b272b041000168bc0c990fbbc3b14e903a713001071b0410c8fa952b5cf3e30274b6fbfbf965e9c0119160da09726e67b6f4dd1b3a41d6f0b041901c6c10505ac9553a41ce1c0410cc59a3c1041c6c104020eb17ae68cd7291402eb295ebde7a48d07ac8a6b383c7238c04395f2e12c8453659bf70e53d2024c89f0e093ee3e5f0b0f16a94281270fa8d73e66e1370b0410081cf2b57b8a245e86cc99a0d9dc0d0d93284d0d9ee7191202eb21db603fb193a81ce3774024367f379e58a16a1b3252b1f7a4890c74582583f1d1ed8cfd00972d4d0097c5eb49235fe435e7ee6d5b42ad9e6fc173812bcbf336dcea2d3c7c1060104c217ae72a54bb4924856b292302cab2450c996) else (if i < 106 then 0x82398f1c274eb0e6208060968b6cebf3382dbed765e1c7c1060104a0f1e6966cdf745ad609d25fe3b82d66e360830002d078b3ac13a48be396830d82eddc922d2b12bcbfc4d19c4e901e1b3ac1f69bc2ed1c043498e46a0e09c6c265b948101c8b0938d820800034de1ceb6ce9042e5ef871b041008173bcb9255bbfc83a1b70716e830938d8208040d62f60fa658e75b6f737387abe072e3674b6513fdfda9e04b91b0f1b04e99210d05f32e277e804df0bf0c10641eda5ea52ccf6cd9fab7402e078e86c1c04f76ffaa6b041902b0f827ec91af2be17d820a8bdb81e12e4cf257099cbef9a830082d9f590ed9dbe29071b0407bffaf62deb04b9dbcec1060104cef1d265763d24703d64ab97fb0a84042b10b2f9b68300de6e1fea9000ea900d345e3ebf1c6c104020eb572fe932cb4502b9c8d62ff7a74382a74336e076d878be7da2484014d938fdea255df277dff8ddeebc8d7edf4b505b38d82080c0e7d54bbba4cb6ce80486ced62fed42e804e9728f8b0471910db81dd8cfd0097cfb864e60e86c3eaf5eda85d009d225ffbb449c6d5cdfb2bc71bb489c6decdb1df2be97fbf7eb9b3ef3786b5512dcb726274826d8edcd1a163608722543a2d5930d3672b041405fa186505a3a4cbe64022e9d8be004b9e56c2e9c0459e78e096aae9604df9c8baf98ad98e05d51f96db93c38dbfce620e05e12acafae54432aad60 else 0xa923071b0410f8bcba299ba8699af977b9ff7ef7efb7f3d3aa7b07dfbf046fec7dbb68172bb3a16f7bafcc56c7eebd6eff5b07bf2d41c1af3afdbbfe52776733bd7ebb09c2d994f7cde978d862d5ab6082842da5bb9523042d093e997516132cfc38d88cd9a223742d071b7d65cc565f3b47d820a8af82d98209def9f79dcd7d75c43739d8f2f7f9fada3872fffb9e7f6eb35e7ffbc6960c9b3ae29b1064e5604bd8205826d8e6bff0a3c56c63154cc0c1068148b61982f76ce86cf5c2dc3dbf13667fdfd3e26083000259bf96e1fe55ce7291402eb2c50c6c107c33797f3a24783a642b3a642b3a24708e37b743c01c8922015164e3f42b999281e14b06e2475f29770b470e360820f0793dd332255330b3a113183a5bcdc44ccbdcf3ff5ee26c794f27f074822f74f4375f69b58b73f7fffb24f83647e7ebf5d9245bbecedc1debf7e795abdff99427dc0b1c7783872f7ddfdc2604559762b66fde5f9982c974314990b0415030e912ccb6fde6fae343df98fe82932deb10d464faa5255bd6e22b268049903e0e827c7310a475c9fc23037182fa3e38c1baa66183a0225383a9ba04b3f524c8e53e774ca01c8bd98a09167e5cda0633fe12c7adb1137010d4608c09809d209d5b0e02081a66aec104138cfa6dc7999c26df27b3fd1e47d8205826d87e73fdc8832064b22edf1bc36dbf091b04d518b948f04de53e97c9650e))) else (if i < 111 then (if i < 109 then (if i < 108 then 0xc5d0098209ea99d8e744126c33cc554432b81c302dd95e62e1041c04e37c3ab3be7e1c4c02e6585fcfd573e6d2c471e14787d906137010408092a03e1b3a5bcbe43d4eb07e7da2a6ef7bb3bd09fa9dad53304e9099932b0727c843c7f5f4995ccfc1265c08da95c2e18d5faebab2ddb60b7a3c2f9324b8c7c1060104a0f166eaca766b1edf1bbf1c6c1040c0e957399533e70a3d879a5339d495ff265ed07b3f7ee7f1e6f1591cfdd2a0094afd6afa8981801253cff23e9733376771faf07b8988c9c62400afe6608300024ebfc2e99b39d757fad988f15e9a5f7d2bde0b5bad7f132781304178ed5798c0d52fdf82a727071b04ca6cdfec68deda9edf77bed2b44bcd7b5a10e8bcfa770e4380be99df75ed9cfe7b5ed6a4694ef09d0dfe8804a07e79aa1364c7332fb13643e46d090a7ef59504c922dbeb26687961534f79df94b417df47562c1cc6d9b4e39783c0982dd3c5049c315b521c12ac91230435322b11be7fe7f7f973b14e90c5f7d97c737dc7bcc4c209b859d609be992d66e332cb8d659d60ec1db7dc7b367482f5efefbd13ac5392161370e1bce760cb220b26e00c9d2dfcaeffa95de62cadf0b69e75986d25db25e060830002d078737e39d8208080d3af6eca6656f97997c359eddaf53b59c56fb637410b3109aaab39d8208040d6af6ca286fb6c9e9a9c2bfd6c8476af30c1377b099623dbfb5b7f7fab6b else 0xf626c830071b04551aaa8ba5f5667b13240437b284209820394b6b98e03a3213dce320b8b96e646f824c7f2e0e369bcb4666750126508eb0415073d5c8aa3455974b6bcdb626c8e23e174c401764e3fbde6c6f828c1370af91cb907432df0c331330b3413a1b07f232fcae70105c5c695dde04db6f6621c8fbc702f183c01293375993eb39086e64b2f1e06c072798990998d9ee7110dc47fdb617d78dec4db0cdf4e3e220583f279785cec6ddb739e692dbe6fde1f71275938d49b0e620e020784b1392202bae1a5995e6eab22650c7221aef8de904df6dea6830818d2cd72757ae6282fb3c5d08a78e9e6f36d8d411df4c8e9920dfe5da72b0950d6ffc1e13f44dd8d4bf39db7fe77a0e364227388dedf2e6607ba76d64eb6cd139d862454d4916caeab49a9a32db9b87c15fcec6af1ad237c9923f97ddaecd23331b48020eb6756499e760a386b023abe5e497832d43b66fcef646f63d4fafafff148f2e262874360eb6b434d8711c9360cdc16623be30d9ba267f34ad7a98dad9f2dabd569aff1b1d39ee1dd96793ff4dc6d9649de0fed0dc3bc1fabbf84a9337f9faf7070fae9155696e22db3d1ceb6c6fedf4f5bb9ed1c1ff3731e6e4e17b44203026c8701a13b81db27dd3f9ff86e2fa0647d8200826c8b93eeab79db7795a3d0401d392208bef4fc9949604349b2f075b3dc59820d35c5696177e149a6d94c006413d) else (if i < 110 then 0x750917ec699d73612d976b8e3912bcb38e2b21739d996dde72ac8704b9e6e222c17dd6bccafbc9f69eb8e472cc4170bc50cf350781f5b4ceace4b75effce1a42533a41aee7320f7102eebdceedac4c902cd96827f3cd0992bbcfbf33501c6c39e660634950cf75ac70201d649de0fe1b3ac17bfdcc96f3070d41a6299dc015d310dc9ce02cb2bd733d0741229ccddd607036d8e631c0d992830d0289132437ceca70020e3608e67cf324e0608340d0d9e6996c10e4acbc7e66cbb4a6bdcc00ce96c9e57c4f0eb6cc73007700385bce9ae032e34990a7242835991c6c6fd4c801dc214f91a1a7fc64cb8f9c1c6c10cc9c2d67ed1c6c104020eb97a7242ece36cb4502b9c876ffb867ddcf6c199645bbef0992c0e4fe65efa97d6db67b10848beaa28ef81ac66cb112c2857cbde3f3856b98e0d78ee9dcf8416075f9e6723a04e1aad2545daac49b80e2cafb952661e3cb4bfaca9ccc76ef95491a199526ebb085abc892a6d2aa126f829af7cd306c10240d957813240419ae7409f87df33626b3dd83205c45962e8993997e6220a0b86864541a2a014c201b6183205c459634e912ad24d6044913ae94f74d56f5c14763a10b2b0992c6426d59499009418da52e545b4212647ddf9b8024c1bdb7349935dc5b9a6102de98e6b2b6cb7bf838d86c64d931399d830d82b434695a6fb63741e699091e190eb69beb4696d6254debcd else 0x5997ef65715656a66183a0ca928b04c9dbe7f2b66c4cc041a076908b6cdb9c519f04f192fe57684ec0c1060104a0f1e64c27c875b238d82060f4dba64b7eebef3cff7d73605fbe17c4659a9900026a0b5586b2aa5f5cf9731c0eb75122120c90cb7b8ed3d924225bce1c6c1040001a6f4e508272eb93cd2701071b0410c8faf54bbb64cb4c738274f67d0fdccddb7ddbbbc695b0f1f432f7f54b6b2e6b30c7cfe06c8a4e905be4535fd6e4ff935fa21f5d66dd2a5c7022e9ac90b5caf79e2267cdf253f7dbd64f0482b6a775fef794a7f27ede9bee92ff440c4e00814de41f79a74b7e90d5eacbf2af61390e87b4b4224e50f2a3c4ac6b3aabe9f7568cdca813dc8fdff993cd26923f49b67463eca113fc651c6cf5448c1df708075b3d0d63d7395ee77a2eb9b8c896797ac85fc6adef3309d6e3fa33410ac6d6e44c08149da09eebf3ca6c897e0db38674020e82cc7399e6729d71020e82b14b82ccd73404f96f334e0071029604273f0e360820008d37e7360fef0781a5953f374eaf6b484c90a7812cdfd382a016f2ce9f83313c910e86e5920eeb1a72b0bdd32741dc70b041008173bcd9e404b98e110e36082090f59bdfef77e63f58f73d41b4225c64b6ec95fb7a0864319109caac086282bc9759d224b8c9962309fe2d2de41e2408f25466c004cf6cb9de33bae67110489c202bf221b3552ef32267e3d68959ae2bb3)) else (if i < 113 then (if i < 112 then 0xfbac7a15f565c06cf957c6439ce029c92ee100eef0aee7bcad8acc3ed98ae22a5d86abe47a4127e0423adc977c95535f0536569645aeb2e8ab24075b1e3a01cd0938d87242425e6578955c73b005fcb2f7f778951c72201d9857c9b77a95f62af59c3f78ba0af5e4be27489a0117b61a1294710242bf37c5f52d9a2e0c7b658d4c10256b0e36f52b1afe10a43281c3d91c4e001b042ed9eadfccffc21733ddb4433d935ed64d0eb666358be6cd8a9971755e96d9bcfbb25c4f2fe300dd21b31cc01dac2edfccd3cbeaa5eb2a1313d40041de0d29d7df8d098cd9be9d805ec6ad33cb4130afb3de614b08b2c206c13341fec4047516cc4e2f13be5e0db8ce97ea6c757387205b9295a05ccf41706da1bb88c643e7caf276676124482e9ff7e0cec68574708e04ebfffeaeb70b6f7ade9621c8f51c045901fd1e4ef082049d80830d02c9c8065bced9d22ebcf1368704b7f139b373508704c9e53d87ec6ca0912d670e3608206000bc3939d82080c0395eb29225d2614ed68c9e037cc1741f52c9bbc996f36836f7ccfe2b01031b04c94a1085442f0b57ae8780f2020c892541aabc9f04c941404c90e9b7a5636083a0f292cdbed590d49701b30113246c9f8380eef2af9cfc3208a8fd5812ccbded54d6fa749ee604e94cafebdf92df7a9bc3f636e6cd09d2b99ecb8ae1403a144ee6dfef7ac59533193608463a6c73e441902d else 0x1fe6608b8b6cb17ef94cc916f226c0cd8a9e82a291d15de8075d8576c2be166a5c1a19a584ae4269b9ef092246c7a591a5234b0b0226584910426a0b5d85264241b9ef09ca65989b7182624fc5ab14af2218391b48cd09ea22c1fafbfc5a503e4c79798804db14ec3d614b36d8a8a04c9670a6e86519d2e5900932fbf388d98809f24f5341949127289c6eb3a0b7a019ae6f164465355f1634dd62825d67a38788bcac6b5eb963831370c782920aaa107ad9136872b7d4131594169489d3a1e52ab9f549f092e0bd4ad8e4e965dc7b1562366282cc72c404f9eca0f69416945e05980d9820ff32a382e82a05422f7b8210e9cd95947bb2151931412604e9c8aaa06282247936d9705ecfa421283262824c0bca2d0454105d0598e00aca3b6ff5c40435e5f964f34900e8f77002ae32ae921f99a0137010947c95b7a064823977539f045c86ff32eeed7295cc7e643b17c441702c28d30972cd41304330ab57490b0226f8fb66bd6d3726382928399dd7429f6cf9be2c5627f03ad7fb64eb9c349786f41674eaabd4d755f315e10be27e9982c28c2e289c16d45e25d98252d32e29d3556866ee7b8222fb7061cb135d85420226c87cd8d2afc8be00acb37eb7a98e13bc21c866e5607b67163608b2f98f7d12a03f0ac5c10601f265b985600c7c599224a090b834315b86b372b0bd455e46cc96592efc0d5e25f832cc081b04e1) else (if i < 114 then 0xf5b0826fe4ed73b04180025124208a6cf7eebab3adb73dd9eedfdb98e5b2c925071b0428b473369e830d0214e422815c644b96fbd321c1d321db6c3b5154208a0444918dd32f9f2cb3d999594b31e16083000543273074b66c49967b4fb6eef7be7b71b6dbecb6cbd9ba5b956cddd97443573074b6bc67ac0cb6c7dd3c9a6a98203b84e377ec97dbf027021b041d52aae27b136463f510a0a0f2f2e70d5ff811e16053385bc206010af49063b6b7422af66183804b2e39149e09605ece2957e0924b0eb662bfcc73b041a07002835f7e390850382628be4c4c918f8300e6ad733d6c231538d81cfdb2ce4100f3b222fc3e15071b04288cbc7048826ff1256231f271b0c1bc35cc4b08123608bedffc878f830d0214e422815c640b910eb96f137b8b0fb13755e0365b9b80830d02140c9dc0d0d94a24444a758f8b047191ad4314db0d5dc1d0090c9dcde79548a9f27151212e12c4fa29c61bba82a113f8bc12190f45854d3fc562d89c0ed9ee8911e60a3067a37988c1dbadca9b21769a2d4dc0c106010a2a0954b2052a44e8211d722f748242672b55c8ae524125814a36e12b9140d1433a2450f942572874829ea718af52412581f09548a002352e74859e17a8402916c30617d9ee8951a5824a36e10b54a054e040d143fefc48b67c27c136c7d9adb38225281562afa92b549fb3f95ce1475fd6d415b287fdfb71fe5821 else 0x3a8702319ba113042b4c3adbfa5327e8de9ce09baf148262020eb67036ef0f9d20d0d9029d803ab4f3154cc01113183a5bf87b2f1709eeb3695c7edf0fb3ed041c6c279120c7834ec07553b77c0938d820402124814f85acd36938d82040e13edf7a3adbe7d2d5ad0d7fcbe5415d5c217bef932d244178fdfaad4a0565856e7d254136fbcd26136ca3447dd93fe48d3fcef64de1f882590b5fbb3eea6c3167eb7e61cb75bdcd4cb073b6ef672d37cc0641e637db27d9b8e5cb3a0428105f30db77bbfde67ad88aef3d29262049c0c10681f564994dd61572cbc1b6cc961c04d51362364357d8668580cbedb73842b04c6093e09beb512856e092834d9920ef039d2dd00938d8204021bc4cf08aed1c38d8205826907502d1b8e5604b0e8524263074826f7e96958fcbf5c10f7db93ee2f79e2c9c8d830d0214d66b84df4ab67a7639d82040a150447b0b45b43a3f6b39d8204061bdedb6bfdb9e04b919fcbea7a4e377ccc6c10641bb9df742e160830005a2484014d9eef5703b9b5baa09071b04287c2eb97d50d99e04db6e9e5c9c4037dbe504edee562541cf09b6e5f24de2e256675b6787d9d6c69715cecd6783efbb1e886cdfec96830d05e25b67b73dd9822304c9256c10acbb39fc21e020a867737db838d820f82e13c8bac237b71c0adf9f98c0d015ead9e42d2b1f97f0fb5dde07dbfae087be618204ae1e82840d82)))) else (if i < 123 then (if i < 119 then (if i < 117 then (if i < 116 then 0x9cadbdde39dbda385e986024dbb7b2966b5f9b8d83a0602825c2f726288e0df3936ddccd3f99edde13c3d160922fbb4983a1c364712d8742c108df9ba0e76cdf0c3f273767fb6228315cc1348cf2e57d720da37c69dc7e15380868307498e1cb2d071b0428d060860f984037c206010a05d33051c2be35414fb6e4cbe666f5c18702d5242140a16a12922debfbde0a3598e472cca1800ec60e33ac601bbb1c0a6f850cbf054783498e06930f3f5a0b075b315bb242e639d86c30c06c59e7608300051b0c309b68840d02146a30779835db5a21732ae4d9d9878d83000561b69004f9be37c15be11d38146830c9c106c1305b7210a0501d6e306cb63581f5c51009d66ff39642c07110a431c1c615320b0882094c1284547826d8e67a1438d85088139a04b97e9880cb77f398804b0e3608504826f8e696838d82122658df19efdf6c6f82b74231dbe7c2c1961c6c10b48709daeddc7e311c6c1028136433dffd2e137c9c8d725228c6c51c6c10a020eb04dd61026085763775d339d8204081dad9fefc3001b08230c1df05261026c0ec7f934361240105f5fff75727e86e2f9de0fb87f36c82b5423dd3d9feedcc155612b4cdcf1bfef35536491052215bbf6fc3f6c5b4ebb6f8dea14b481270b2aef0cd2d042818ba424f85ee777bf3b2f9c3c6c53a4116df1713ac4092e073e1605b66937582dcce282760c9c6a160acd0ce else 0x60b68021ec8620b9acf75c6eb975d63697c30c66a392852be1fedd8440c0fdb99e832d9f75aac82cccd62e07b7f2ad1105b351c9fa85d70d41429c6d988d4a562f6f519f4ad6065780a6b3019c2dd767e8cd26cc962d81dd142c9dc46593cb7cb2bc87d9c20430bd5fdc4db667e320108a6cb90d1008507839db335bae874de53d22dc3a17cec6928d834d28b2adb3ce41501159b75fceb615c956cf0a019709c1cd09da9d6d9beb514026e0608300053a43b6dc72b0b53bdb4fb6bc3f74b61fe4e1041c6c10cc9c4d28b2619c2db71c6c99e7604bc2f406e150b01fffcbd98015329de0fbcc9689654267e3606b77b676679388040901075b5564cb7b6302aeddd924225bce6f360e36085068675fcee653e1fbcc96f9361b95cccd562788dd2a305d4b3e0b8a5a132306f73d5a885643530d139448c85d217a080535cc364c10229c6e8a1f7ab3905f25e6ab810d82819fddace1f7cdf5d7c51f3ff466bf19071b042884d3baf837e3204021118bed66c36c1d52dd9d7c2cbf07c5559c2deb10a03070b662856ffe2a30071b0a06bf0c817912948ad34d4c40cc16a849f56ff6925157dfeb3e2758e73fb367b2e164c3493077bf79524c50ccb6936027db74b555463ad29c0de2976d17b3ed24d8c9065ddd5c0df1cbb6f3e33633c17d49b676c8037582ec4e36e6dce5de7b727c7ddd6de364e390e3bafe71b62ef0311374) else (if i < 118 then 0x6c39a73c9f0a9f0807010aed47ed0b608562b6bca59c6cea407fd1546de666731364c171c3060130c1cc158a096a91a582c109f28fc2a742febcdf14070aef47c96cc40a99aef0c39fcbf1ba98ad5861d309f2af9f45821ca3d0f251c109b24d6b09bf43fb7b6ff79c608d42fa11301bb0c24a856282fc013204c2040427e0504826c8b64f029f0a1c04c18f9209d41fdf4d27e020300187c2fb5172ef479b4e903cd978127028505fed47d96d3141b65f65ba89a672b3b9097250ec4e998a9820499e9b00580124010a1957c86dc9bbc9d62c19654c95e347845e240a0ebf48d850a017341530c1b38245646be77a1a9ecefa53de5f40c0922db9bce760434e55ccb6ce7acd904582f51374694ed0aeb0419055a7026603567856a8e79f185f3f4964b62c4b855cef93c0a782c115ec0730017da5453814be1957c82d87c2370bacd07d56c83c47566fa2a9dc6c6e828281b869252acffdc8ffe292ebe6f8ce65bbebacd7cabbdfbab6eb4fb0f25bd72ecd093e7eebda1ea39059140ccec652619ded9407cc461f41b0ce3b0428ac8b15d65987008547844a96fd763b416235b0c233413dc7857d0e3614b22f27c8762d22db7a068c75939b2d6adc6c6e8286c175af29590f3a1bc309eedb599d04ff6bd0d950b251c9b2edee96e3e7ea6c6b8613ac81d9eadf9e6c1c321bbd58ff9382d9388f5f4efc349d2dd7e7df6c5432 else 0xb739b73ef950c83064ff78a1e67bbe402ba19a64305bfaaeac80be1e496febeb7d2a8437dbdf0b302fe485f3ff7df8b72ccf7941bff90e4c30f2822f986da4429564460b2fa45448c9167ceb85379bf0424f859e6cc9f7887427bef046b8c27acb60e113566843d6fef781bee0e80b7f4885b0f0b5efe885f53e1794d91a8389a2c262719ed36f0c7c89ddec63b3a569de5e4c444f397e4e90276b9e6ca175a92849e6664b9a77cfac6bbd8f9b664d4c409f79f76a79b23d411cdd16499194791f13b0d9a82274919659e364eb98778d66bd0526e0c9d6eb553e638294b325cd3a8e2e80092a26d19d92ed09ec01b3354a682142174949b0ee1ae83103f35bbf6d3f9bb1b3f572b73c67434b56df7651120c3adbbad64b3f2807a5a0b368aa0ab1d9d284b13b64be8bd979be6e3713005f3d1f2989d9df2d04ef47d98520f851fe23918f50783fcac2fe3de5d705f9fda6f785f2e59f77793d534180c2fb222bc9e39e1fe56f820085f6a3f645867c009b6e463f2822949040b909e204b0db25c1b365db3e91adcb733683b38dd7e344f6770b5b68248f26c2295f7e229c4d3660c9682af7a38819034b06f2b81c7328241f31014e820cff66d9beb7d728a41f0d1f30c14a8262b65cdf4b9f00020e85e08b9c5fde27c24180c2fbe2a442d6eeae2bc4c1bd1fbd2f369d2deb27c2bd2f369d2d2b4f02085c9ec1153814de17c9)) else (if i < 121 then (if i < 120 then 0xf8e2542529d22c0e02149ed357f28afcac1c732c54ea6705493181a013083a9bce5b7746e105610261367b1c6c2c3ca79f95ea05ae7d6db636c1309b9b808320d767067f250f71e1e6d5c355e36c2209d6dbefc1170e4e50f085fc573e14d2f90426486fb75db422c9970effd3be207361fddde702c2d9ec42f3422d74828b2ff8ec619f0acae79320bda57682f477dba595f85448bef09d059f0a3ed9940f7d3ed9c2ebc324adf3ebd647aa221c6c285409f07d25ffc82b9279bb60178e6f241bed55e80a3d6fcc913c9b6c3615ec4248b614e9119f7ae105610561367bf652a447c21df6c16ffb4de7b527418abccfa2423aff0b5da1a7424f82147943f0b376a2c24324f8b9c27bbb9ed3a78232c15dd0748277bdc63b91e0e76c3f57789b9cadd009e284c287edc2f1d549a12b143a41cf4b661b77ea390956f08cae939f95c20ac204f6e2a242ac5fa01378c68b5c81e5d53b8b9b15b6ccdd49f026285e782b302fd45c702fa4eb2109aae4be52e1bd4093cdad90de4c9fef205f7813142fcc3509ecc2bdae72415841e582c6d9344ef09a5414365d219cde8c9665bb70775eb00a6b823a64ee3f0241fefbfcdec597aeff3ebfc8f49e0ac9d70de73d4ce804f9744f859e04e1bab3823381655313a81516ab7ffdc25b2ebcbee6c32992e6792217c2c197864c472fd04782d962248dbe4d5778e753d6d9f2e12079f49b else 0x7633582078391bf0c2335bae878d2b2608279759f30596041c6c4291ed3eeb1c04e197b3011324b14e8a57bf6785201302455790880ab99e8320eb9b8dcb5157e072be1c750e3608d437877d2ae424b895ac9fd9f2de265de63e379b9be017e230a129c5b4b2e4e3601ec517d6d3c96c45f0052bc43189e6608300055bc1f55cc860b661b60c156c2c17104e4071856a2bac64c304c30a7128d02c44fc3e91e5d84280423ece9f830d05b5489057b26382381468849f95ec250bf97d22e6830d825bca4ad6f2855ccfc106010a630572f9e550e83424c8994b2e39085018384131415624c83a7cc30471a46df1c3f7ddd6ab30f895288dd9cd252fd09c00822cbe38d2eb61e320c81a47073d7cdc0621c8ff1e47ba725cb4c9c741804272b0a160f0cb74b6e449307c7160a227c5c40ac404f5e25854bf647fd96b7a4bafc6c106010a2c3c2671a2a3244aa25c5ce1e26c10042fc83a415b98e0ef9239dc2795fa4e82098215de1359276807ce9d34f84b919ccd3e32da1e05966715016d3f72a152dfc9c5172eae7071361494d9d0a77c4491a04a9af519ffde76eb3dbfaea62fa40df0c2fabe030e93e734f2465e9cdef726782bb060e80a864e60e86c3e8f96aa9266e53dbbd7b7665b13ac155850a9a09240259bf0558a72aa921e499166e5d385ae50e8043d2f4ce2d42c849fcf097cae5031a99ceeacdc8457a9a09240) else (if i < 122 then 0xff10a415015698f942ae17d9891788096aca0326a0ba70102043923e091e802b56c85ce18a1572cd41901515c66a48000e09b04256845dd11792b2f2c996f787b365a670b0e9ba82c417702ee4bdcec19698be90c00434d485c4e56497a3cb15431273827c483816ae22f5b0cf8534a9af5cc87ba8ac06a093b9cfcde626702bc4618ba6b370f9bb0fa53c61028ee76429f08bf47bd72b04c8936dfa42fe1c04065f48b71a97f185bc5f38014b024e7816f264065fc87ace1cc58535595478cf5c3341325b5608d4b3d4933d13142fe49fe792e10b9cac13683a41ce10102fccc06cc2043c1720f04970e804d97a360e36088422c13ab73542bcc0c106c1a013381d12d84ab2dbe658970aa79e75ff7202894870ff4c90b327be02a83babc27d6e3637815be117e2888ca697047ca14b78be10ace613d98264ad9360d009069d6de7fda5dfc86c817e33f075df834ed0e6eced80b96136aa26cc963eb9603936684ee597f7e2a31c17741d7801021478de4eb69e6c6db6960be9500f1b9796a35ee3247cc26cc204bf10c702ed5624cc264cf00b7134d05dc2510e4c749d85831f3141fab24f5c4fd5782ed488cb3cd37436e20580b3e5fa18558af009b30913fc421c01f42cd8cdc69280e5025a224dc50471a4b9ac9423cde5968b93ac560df97e218ef4ac7de4c230c1f2554b9403931e208e6b3a64cb3b07815064c3385b else 0x9ad217d668359a0beb9d579ff4d2377a88524643d1c9928c7d6c36b6c22fc4d1428fbc9a0af4d2f16499ce96cb90c824c874b6143e08de90c8644baa067cc00abf10470afd4a9daf25414b05eab0ad673a1b4db6f5978320b842f9b2add60c49a884ef1728479a5b590170b6f537892131f8c213a83adbbbb62924544d98807284a2bbf5bb4eab867cc60a71a4b99515332149e20a8a132cdf3d0ceb04e1efba824242d5864f588172a4b7dfd9bad56f7b4fbe75f73d9324a8f4abdfe7216857b42119be956c19008584aab9cf4de056f885381468489f535e30389bc109ae1a6c10ac219939c1f2642817069d60d0d976de3ad7c3d61bc9b3c96653c1bd90b0653a41ae7f73ca97e904d9cd7482fc4b9c4d369b0a3617de210daec0291f4e82ece224489c04d9714896d59ad9120516d215c307ccb67261a5c24a8262b65c8fa01c04ed8a3624c0042b098ad95e51ed400fd1c94ae43e379b9bc0adf00b7178a2539ecd85ef0c364c57c89e0b10d864035e10395bca8a83136457e40ab015b31d9c20ebe94780d966ae504c9073a5faf74294f954782f3413787ca1e70aeb930b98ae6070827cfb24a0be5a2eb8bc62cdf14639593124c5049b4e905bc548707f5c51ccb6e9045947e13e92ae0066032658a9504c90a1b2a75f1d2800edcccde626702bfc421c1874122bac2779c00af452e5e842903d1542b265e579265778))) else (if i < 127 then (if i < 125 then (if i < 124 then 0x029897afcd5c93c7c106010a2c8036bce093ed9bed365a9b80aac2c106010aa0b11754b2153a5b325a3abfd5e46c5db948b06d137cb7f71f57f82666bc3deee66d5ce175b190033f0858002debb041c00268c5f7664bc8ea21406125c14ab4fc792927c0b9c2cfe2404b0eb4840d0214403b663374b437c11b2d773e6c1070d93d46e32070f4cb6fa0a37128c0bc7a3ee794b3e19ce0757128d4b3bb4cf08f7096f1cec166f06be74e5b73b47471b019fc12329d830085e27b2bacafe7934693ef1f1946830d829568d38e96eb21402197ef67152f14a3c106010a2cac13b29facc0e55c4c50bc508cc64180020ba0258d22fc7e56c9d138d8206001b4e305912bbcd1ea6b160c7ef9746c678183008569475b8cb071a065f142311a87020ba04944824c4c876fe1c7c106010a2c80a67034839fa013ac7fd8e56083008563b4e2133901a6b3edfa75d737a4e1dbd756e06083000516406b16b5d5ea04f5e704f79477a3b3c0f2461e0d9f2274fad20469050e3608506001b442358bda02ad593f0b853f6b25db173608bedd9f95f454f0ddb41feae397ca0bb9339ab382338165532b84084d0d9af082309b3de4fbbf79e4db0aa389c4d9c122d0c749e5824a02956cc2472b8be2d538d82060a14dec82bd92043e27b8576fd7bcf5dd26814db62079df9b8c98c0980df80de46c6bfa96efc54a30c42fbc4e94043bef8f26c1 else 0x876ab38dd7db64b3b9f09b00b3012f64fe2678b3a124a8986435d7beb6c28bf22698391aa77cc804c368797f173816267e3347cb2ec7c2f0bdd1b2cd0268c56c79f0a3c6d048ee431e042c8006cc064c905b34da6f92132d616321db6b0e3608401b3e603660026034ce081b042c80c6be35db9a608d26122d19ede30a29ef9b96d5071f4d824c08228e46132d2140a1275a4882906859dff726782bfc263f0a27eb68f9f05b384195dc4d1e071b04a0f9440326c8b3cb81763fce986821094c1e870268c004c00a6fb44cd2da361a6c10a0009a4ab435c15a618d065aa1a3658ef66183804b0e8264b60c46e3501066fb39da769cf39bed4d307382992b78c6efc4e47128a4d769d0d8e6608360984d25c1ce85fc2cf68c1c6cc36cd946e3204081cda67261add0932dbd926dacbc30ee8c9c296c1084447ba3bd17242304288cbf597c1f49f042301a4b028b1f07010bc36896710b1b0428b0b053e1fb46cb9f43218309821782d138085060013408e6944cdff797f43bdb311a0a2ccc5c21d7e79a6301b499a3e56cf238d820408105d07c12d4d7d96ea3b515a82f1c6c10b0009a4a82359a5c24d8ae640b976fae645be7cfce0207010ac368df71f78d96b071a08dbf19bc108cb6bcc012cde257255d0e361640cb2d87020ba0f5bcf7372b68c168c1041c6c10a020bcd0938dcb9e5724ef9e2b7c739c4cf0468320ff65) else (if i < 126 then 0xb8151e2d515ab11422068313f044e32038385b72c9a1408b11b39d24c88ed5c58ad9726ec9d69280251a079bcf059a6c1de46083e06d4071025aece06ca6aeb0cc699b639a6c111c56a8932c9727d91c56583e9f0b1cc4d1367da19820d7d362c3d727b75859baca05cea6427b81980021a2719e71e19920efd10b9c505cc0a9906d9c042aaf982dd7c2682f5f0066032658a9b092a0982dd767410d6831f7b909dc0a8f1627aad8514a13b80466e389965c72c50a59ebb01d3ac1c315187e4fc0c166390945024c47cb6eb738d88422416e79a27195d3cb098015668e96f5ae160892fbdc046e8547cbd729961a70ed0816880988d1329f2c1413e4968597b3011300a3cd1c2d17d55781d4dce726702b3c5a9768b054b3e4e3601ec215d6db593453f0052bf488057bef241acc433801c5157e1b8a56b26ac337ac902e1a96271a6c2cd110ce4671022edbdb6ad586159a25c252fc606301b4d4d83f7e68b5578320b9e492e368b041307002b988568c36f085fc2d76d820c8911f042864e579155f800d021458c87fe620408105d0b2e2bc82a3ddaddaf00d2bd44804cb02cfab381a0428e47f7c2992858d032de78a2f702880963544b2c3d7f3d2649b7c1c042814a3256c5c863b1af79d395ace0f894321db5c04b9dc722818fc668ef66d89969527c1f0652bbb882756a8572843f5ab3da4cff495d6689cf031b325df else 0x1bf8b140cc36bc905bd85828be37db9be0bd902ff510ac3c943827e09015924b0eb6127e6183e04df05678a3bd0fa5c8876ddad112822c5e28462b3e041b041c6a9c6947cb8e1f5261e1c7c106010a2c7048d0091ed8e660838043222778a3bd0f69fa82c985ef9a16efedcb558070b04180020b4d504ed4d157e4873ecef6d0fe044b821cf53cd451b3bc91476bcf4b6cfa9224563a84830d02145868224ed4321aea2b39a35985e343913a3e117de5a1950a9720e4218bf7e068075f08c9961ffc90324148855fe521e185946cc1a7f2d0a5f62b39a3391358b62c5379a8a346f859f0bce768f357bab370ac70bc707ca8e76c3d57e8f9823d64c10b1f4aa990922df868bd198e45ef5ec04930bc807c292fe18793ed37237916e239fd795df98c0974a2bd1c2de515c9da986d78e16ec69320e51549ac9a4d4021e8c4cb53f9913a419ad65df3fbabf7abcf2f4fe5977ec77a7fce16ec47217ef45d36e38526127eca6ccc6c0b11ade4b7365e88a5f7dde0f389667c75b3ecdbf86824d994f7045d9b6c24afe75724eb603f8b5ff7bf7f88849fcfd9862ffbcf38d98c0992d1fe44b2e54f7d611c7c2a3f8248907ec77adb2c83472b922cf2a52470b301130ca3bd1c6d9df08b75b699996d5d85d15212fc7ddb8bda7531e5db79c9478badbfd344fbd6c76b361a15a06a55621f5be1d1aa8413ab126d8da6deac59ee7313)) else (if i < 129 then (if i < 128 then 0xc2ccd166be90eb83c5419010e4fa4ec95797271a071a877c2a002f00a3ad3cb4126de542ce69b82f41dc0a7fa859a2e04d7b9a718883791457584f25051fddc8d5253849270f519ce0b7960d1f0d2854183689a8901c6c10e4f1c5890236f8a19e972d5a2d87b8e4128262b4e2430647cb7ff8aad5c42ef8d2dea446d5cb3243f517fb54bfca8b7a0d0e71ed6bb3b5157e57c80f5d349bc77128db33d9380ebd15b2f9662157a2b1e0ed6c19f25800660326782fbcb39ba59c682878bb42a6391438044c00acf03ed4cdfafad01a0d361458e0d09a6d4db056582fac0f893c94ae76251f4af9c2c7153ece96f2be59520f4148829087f24df0a4e8ad7b93c7c1e67321db310f993c0e36608237da3b3196b8311738d8121dad13d37116a92f079bcf85444ca7a1c00681ca8535c15a618db63e442dcb0323cf87807b2fbcd1200889b6cebf0fe5fa6282dfb5938d830d059f0aeb6c43900b3fc4c1060187121ded87690e36083894af9f3b79dc361a85864381432a15d60b6b34832b643adbff80ac2428f8a1f6c2f77db1449b3941bb02ab1d1dede7e74e86ed8df65e480856a265f042305af0210e190d87b04110f2d0fbd01b2d1f7e32c1fb10975f0854fd50fe302f4737b6c9cb120e36085060c1275beabadb87da043483830d021654b2add1d68758a215fc505ba1e057a7f9a1b6c2373fd3f06e8fbb792557f8502947 else 0x81d02172bb8658a3d15c2040013420d6046b85355a4a889487f2a11eb6f73d200e82902fbc2172e60469f276b271b081e6f0f3395b3adbed436d340e02d038b45e5843700627107482f52921529342c0e57be18df63e04016821d1de87de68b91e8560b4e08560050e36d0de1079bf936d2701071b042880f6462374884cb721da68ed8532a3c2702880c6a1351a0aef28091da2e068ddf2f0a684c880cc216e182d077e1c8788090058e750488837c11bad13d7b7afcdd626682f0488830d021480584350ce7842a00998d17a42747a8321820fe525387d69b634417aa1521c6c10a0c02120a8659433902f547ca118a2ae12a25e290952b25529463ab929212cc1315a9154425c7ad510ea43399e44af3e44254b7f50cea86659c63e0a0a7d4507f943914a8021e0d0ca432b090ed892c0bd5071b18b216b74c8dbe08728aeb07c11428b0ddf1f0a9102b80b5b126b36acb07c1c6ca07188e66cb9e550a0a8062de63eb74288fe5080f0825dfd94f70d340fd144a3b268a21d9c2091097cce065b315b5654c82d301b30c1ccd166ae504c9073a77a6582812b141364ba42fedbb7824f8238ab83e673019800586125daca85950ac504f9bbca54339a096da086d2b50b860de30b1847d3c526099fb0c21fca112dd8cdc69280e5214a68e4a1eac8f2d58932ea7de28a09926a723c44cb34c7a16205ac8896f526e1103001b0) else (if i < 130 then 0xb30d130c2b0ca3c559be121f2246235620262066abd76586ea2ff6991e927ff4821e95e7f56e2cbcef3f7b0093b79360a702070168842e19a1a365dae4ed24e05000e28d46e892113a04a1a365a83b42ed4301d0642040013420d66829254b0991122d4d7dd838d0421e1a74887cdf7b966f11e22d1ecaf5266f27db4e829d0a1c0aa0113a04a11fca6c5bb2f6a1365a7ba1adc0a1c002681c42b2f5a19492a584487928412904c10bc10ac1041c6c4084841874b4bc7f4bb6936d27c14e050e3608587843f084c86c5bb2365a7ba14d403d38164003620d9152b2941029d1f253060db6924b56f2432547e340e310103c21781ee289d689b57d6db636415ba18dd63ec4c106010a1c0202c98221820f05a325a6387d69b634415a21bd90464b1fe260830005d0380404923943381f7246cb10351a3d757c23d9ba6ac9d410ea436ab4cc53a257a3510a7a5993b18fcdc65ea08d1e22479a6237014db46282cc9443a47c21d7db64c30991283f44733620702e189c2ddb342168a201014cb01262e5c24a8262b65c8f49d505ee73b3b909dc0b5451995d8a6b819bcd4de05ea08c1e224096e22ae36e5e91d22c181c2d410bbee0853c8bb331a5fa248817880988d9ea6599a1fa8bfd647ff1b17ed57f1607d76683002e1ecaf74c360e02d0de0a840e41e887328d02106fb46c43ac5ce8b295d787841ef2380850000d980058 else (if i < 131 then 0x583041a62fcd9626482ba417d26825a425ebb230e3204081050e0181644c86313e532ba809b246a2571350c88a8ccd4603612fb0d1d8106cc90a50944b832058217821182d004999783262c988d1881732454c40cc1600a3fad7beb2d7f84b9fc847f6839e12041c0701c6722dd91a627d688db65ea0aa206001082463328ca5444ba990a2ea390850000dc9980c63c10ba198664b13c44b7a218d9686484b969e8c438105d080403226c3981a4dbda056c819143d2dc63e361b5b818dc63e44330ae8b4bbcf4de05670a3b90fd1899f2c804d3b870293ad3c942c09582eb044a31194330e3159d2948c26044d340e01c1642b0fad54584990ebdde7667313b815dc68ee433f599f65da0de9177bcddee02bded3d3f2981eb3f63d000470712143de4cb6990a107088c9081d82d01732bd966c0db13eb446a3b1c00601878060b29493a584488996722145d573b041c002684c9672b29410290f8522c764833e59b627cba28dd65e68137010b0001a93a59c2c2544ca43a058d397664b13a415d268e9430570b041c002681c0282c9d493a921d487d468ea85bc1fa2572fa88db9cf4de056702fb8d1dc872af8c4c3c601b1f2d04a82743e7520960a2c1758a251482c25e350e010102515684ed089bfc6a1c00287804032e743ce0bce0ace046e364c7ca435909bcd4de056702fb8d15eb23c63c4b706dbc9d14e7ee8e4920d else 0xc01f7bc8feb39fec257b88577bcabed023fcc08771ac56758a92302912f5a138d40b6a02355bc4d6e9e93dd8a73d679fd923facd9ed52ff2b47ed1b745ecde65bb0a77e1a2dd4317e24a768dddcf608300051640e3101048c66418e33320a358ae47441f6c2c43c18772085e0856a8d75a50fd60afd97bf60dcff06fffeb73fdc11f5bdf5a61bd10aaf5a135c4da1804287008082463328c051304b325234d5f9a20ad905e2851fa501be9c9d2c660830005d0380404923119c6804c4da066cbdf10bd9a8deb01020e0181644ce64cd043107fed8bbddb5bf602dfd96ffa42bee3311e0c360e021480403226c3))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x14021094930e13920f059015918f0908030a8d8c0d0c118a8b898e880407060b86858412831687828117, 0x201048603850084830607058281, 0x706008a03048988090b860a08850584028387828101, 0x0, 0x201038604850584078382060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 21).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P21

namespace W402.LongestPath.Fixed
open SimpleGraph

private def archive : Nat → Packet
  | 3 => P03.packet
  | 4 => P04.packet
  | 5 => P05.packet
  | 6 => P06.packet
  | 7 => P07.packet
  | 8 => P08.packet
  | 9 => P09.packet
  | 10 => P10.packet
  | 11 => P11.packet
  | 12 => P12.packet
  | 13 => P13.packet
  | 14 => P14.packet
  | 15 => P15.packet
  | 16 => P16.packet
  | 17 => P17.packet
  | 18 => P18.packet
  | 19 => P19.packet
  | 20 => P20.packet
  | 21 => P21.packet
  | _ => P03.packet

private theorem checked_archive (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 21) :
    ((archive order).visit order).isSome = true := by
  interval_cases order
  · exact P03.checked
  · exact P04.checked
  · exact P05.checked
  · exact P06.checked
  · exact P07.checked
  · exact P08.checked
  · exact P09.checked
  · exact P10.checked
  · exact P11.checked
  · exact P12.checked
  · exact P13.checked
  · exact P14.checked
  · exact P15.checked
  · exact P16.checked
  · exact P17.checked
  · exact P18.checked
  · exact P19.checked
  · exact P20.checked
  · exact P21.checked

theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_of_wire 8 128 (fun order => (archive order).destination) (fun order => (archive order).read order)
  intro order lower upper
  exact Packet.exists_of_visit (archive order) order (checked_archive order lower upper)

end W402.LongestPath.Fixed

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := W402.LongestPath.Fixed.bounded_two_defects
