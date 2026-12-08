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

/-! A four- or eight-cycle in graphs of order three through twelve with at most two marked vertices. -/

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
        exact congrArg (fun z : Fin n => z.val) (names.injective eq)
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
      exact (congr (congrArg R (oldValue i hi)) (oldValue j hj)).mpr
        (real.holds ⟨i.val, hi⟩ ⟨j.val, hj⟩ known)
    · rcases of_decide_eq_true newEdge with h | h
      · exact forward i j h.1 h.2
      · exact symm (forward j i h.2 h.1)
  · intro i h
    obtain ⟨inside, known⟩ := Bool.and_eq_true_iff.mp h
    have hi : i.val < d.size := of_decide_eq_true inside
    exact (congrArg degree (oldValue i hi)).trans (real.two ⟨i.val, hi⟩ known)

end W402.LongestPath

namespace W402.LongestPath
open SimpleGraph

def Diagram.children (d : Diagram) (u : Nat) (markAllowed freshAllowed : Bool)
    (oldAllowed : Nat → Bool) : List Diagram :=
  (if markAllowed then [d.confirmTwo u] else []) ++
    (((List.range d.size).filter oldAllowed).map (d.addOld u) ++
      (if freshAllowed then [d.addFresh u] else []))

theorem Diagram.children_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v))
    (u : Fin d.size) (markAllowed freshAllowed : Bool) (oldAllowed : Nat → Bool)
    (floor : 2 ≤ G.degree (real.name u)) (short : (d.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21)
    (markOK : (d.knownRow u).card = 2 → G.degree (real.name u) = 2 → markAllowed = true)
    (oldOK : ∀ i : Fin d.size, d.edge u.val i.val = false →
      G.Adj (real.name u) (real.name i) → oldAllowed i.val = true)
    (freshOK : d.size < 21 → ∀ w : V, G.Adj (real.name u) w →
      (∀ i, real.name i ≠ w) → freshAllowed = true) :
    ∃ child ∈ d.children u.val markAllowed freshAllowed oldAllowed,
      Nonempty (child.Real G.Adj (fun v => G.degree v)) := by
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
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (u : Fin d.size) :
    (d.knownRow u).card ≤ G.degree (real.name u) := by
  have h := Finset.card_le_card (Diagram.known_subset_neighbors G real u)
  rw [Finset.card_map, card_neighborFinset_eq_degree] at h
  exact h

theorem Diagram.markTest_of_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (u : Fin d.size)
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
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v))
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
      ¬ Nonempty ((pathDiagram order).Real G.Adj (fun v => G.degree v))) : False := by
  obtain ⟨xs, longest, lower, upper⟩ := exists_bounded_longest G vertex floor cap
  exact closed xs.length lower upper longest.maximal
    (real_pathDiagram (fun v => G.degree v) (fun h => h.symm) longest)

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
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v))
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
    have hk : k = j := real.name.injective same
    cases hk
    exact bound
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
    [DecidableRel G.Adj] {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v))
    (order : Nat) (u : Fin d.size) (fronts : Nat → List (List Nat))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (floor : 2 ≤ G.degree (real.name u)) (short : (d.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21) (unmarked : d.marked u.val = false)
    (a b : V) (exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b)
    (separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3)
    (independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y)
    (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∃ child ∈ d.expansion order u fronts, Nonempty (child.Real G.Adj (fun v => G.degree v)) := by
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
  simp only [Diagram.cachedExpansion, Diagram.expansion, Diagram.cachedSurvivors_eq]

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
      · exact Or.inr (decide_eq_true (Or.inl (bit_coordinate (u := u.val) (v := b.size) hj (by omega) forward)))
    · exact Or.inr (decide_eq_true (Or.inr (bit_coordinate (u := b.size) (v := u.val) hj (by omega) backward)))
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
  let flag : Nat → Bool := fun j => b.diagram.exposed order j (fronts j)
  exact (BoardEdit.choices_diagram b.diagram u.val (b.diagram.markTest u)
    (decide (b.size < 21 ∧ flag u.val = false))
    (fun j => (b.diagram.cachedSurvivors order u flag).testBit j)).trans
      (b.diagram.cachedExpansion_eq order u fronts)

theorem PackedBoard.covers {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : PackedBoard) (real : b.diagram.Real G.Adj (fun v => G.degree v))
    (order : Nat) (u : Fin b.size) (fronts : Nat → List (List Nat))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (floor : 2 ≤ G.degree (real.name u)) (short : (b.diagram.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21) (unmarked : b.diagram.marked u.val = false)
    (a c : V) (exceptions : ∀ v, G.degree v=2 → v=a ∨ v=c)
    (separated : ∀ x y, G.degree x=2 → G.degree y=2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x=2 → G.Adj x y → G.degree y≤3)
    (independent : ∀ x y, 4≤G.degree x → 4≤G.degree y → ¬G.Adj x y)
    (free : ∀ e : Nat, 2≤e → ¬ cycleGraph (2^e) ⊑ G) :
    ∃ child ∈ b.children order u fronts, Nonempty (child.diagram.Real G.Adj (fun v => G.degree v)) := by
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
  exact allBits_hit (fun k => t.diagram.edge (image i) (image k)) 22 (s.rowBits i) j
    row.2 ((s.rowBits_mem i j).mpr member)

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
    exact Fin.ext (congrArg (fun z : Fin t.size => z.val) (placed.name.injective same))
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
    omega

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
  let flag : Nat → Bool := fun j => b.diagram.exposed order j (fronts j)
  exact congrArg (fun keep : Nat => (BoardEdit.choices b.size (b.diagram.markTest u)
    (decide (b.size < 21 ∧ flag u.val = false)) (fun j => keep.testBit j)).map
      (BoardEdit.packed b u.val)) (b.bitSurvivors_eq order u flag)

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
      · simp only [decode, data, dif_pos inside] at found
        split at found
        · rename_i good
          have pair := Option.some.inj found
          have same : d.fastChildren order ⟨label, inside⟩ fronts = children := by cases pair; rfl
          exact ⟨⟨label, inside⟩, fronts, good.1, good.2, same.symm⟩
        · cases found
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
    ¬ Nonempty (root.diagram.Real G.Adj (fun v => G.degree v)) := by
  let prog := program order depth storeAt read
  let real := fun d : PackedBoard => Nonempty (d.diagram.Real G.Adj (fun v => G.degree v))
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

def Packet.bit (p : Packet) (offset : Nat) : Nat :=
  if (p.page (offset / 4096)).testBit (4095 - offset % 4096) then 1 else 0

/-- Read a big-endian field. A decoded width is less than 128, so at most two
    successive 4096-bit pages contribute to the result. -/
def Packet.window (p : Packet) (offset width : Nat) : Nat :=
  let pageIndex := offset / 4096
  let remaining := 4096 - offset % 4096
  if width ≤ remaining then
    (p.page pageIndex >>> (remaining - width)) % 2^width
  else
    let tailWidth := width - remaining
    ((p.page pageIndex % 2^remaining) <<< tailWidth) +
      (p.page (pageIndex + 1) >>> (4096 - tailWidth))

def Packet.symbol (p : Packet) (tree : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0, offset)
  | fuel+1, offset, node =>
    let branch := digit 8 tree (2*node + p.bit offset)
    if branch < 128 then (branch, offset+1) else p.symbol tree fuel (offset+1) (branch-128)

def Packet.natural (p : Packet) (tree offset : Nat) : Nat × Nat :=
  let (width, next) := p.symbol tree 32 offset 0
  (2^width + p.window next width - 1, next + width)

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
  width : Nat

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
    ⟨i, degree, mask, countBits 21 mask⟩

private def narrower (a b : Domain) : Domain :=
  if b.width < a.width ∨ (b.width = a.width ∧ a.degree < b.degree) then b else a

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
    let width := chosen.width
    let j := nthBit 21 chosen.mask (code%width) 0
    let targets := (a::as).filterMap fun d =>
      if d.vertex = chosen.vertex then none else
        let occupied := d.mask.testBit j
        let available := d.mask - (if occupied then 2^j else 0)
        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available
        let width := if neighbors = available then d.width - (if occupied then 1 else 0)
          else countBits 21 neighbors
        some {d with mask := neighbors, width := width}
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
  (0xa0 <<< 4088)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 3).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P03

namespace W402.LongestPath.Fixed.P04

private def page (_i : Nat) : Nat :=
  (0x20 <<< 4088)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4e4b, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 4).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P04

namespace W402.LongestPath.Fixed.P05

private def page (_i : Nat) : Nat :=
  (0xa2 <<< 4088)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P05

namespace W402.LongestPath.Fixed.P06

private def page (_i : Nat) : Nat :=
  (0xb2df3ff0267d032e988728 <<< 4008)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4f4e8450834c824b8117, 0x100, 0x2008101, 0x0, 0x1020081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  (0x982f1f50dfaf5fb6e90e27fbca1f8c68763e548f37369026 <<< 3904)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1d1c4e86855084514c4b83828117, 0x1008102, 0x2000181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0xde8bc9fc27f45d55dbf4cbf8a433cd321e1cd59fa99fa544a54533b9e8c52cac0022c5927dca <<< 3792)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d204f894b8852871d1c854e84514c8386828117, 0x20181, 0x402830003820181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0x98369f7bfa5f7c4bf75bc5f895796fd5a1e51ebb8a752f2a7fb211482c933ae21c1240 <<< 3816)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x50524d1e4f868785844c534b83828117, 0x1008102, 0x30181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xd6eab9bf61007b35841457c426cd61e8d2729046cb9bb7b9229ba5b2af763eaf12e62bb4c8bd159f656d497c3a5c6fbff77fcb0387f4bf0785a5eee12e8008d209035915595eb9c8abe2e2f4c2ae8bf8c2ab5b5d3c3a3a85e5e3a24ff5bbf3022080a0258d52c3fd30a75c1a0e062ce8 <<< 3200)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x51508d4f548c1f1e218a89534b888b874e4d201d85844c8386828117, 0x104830002038281, 0x4050384830282008101, 0x3020181, 0x104038382028100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0xe781eed1bfe1ed2e69629fc25f1afbbb4953a94b4e096c2a6ed770c7aff871afbbb49d23fdc997aabca19f939a322c72fb104e19c2e9f49f857a9ea654791be2e9adbbe08b24c0a6f598cc604be4fedb66314526b6f599c053effbed8bef79c5876718458a54b30aa466a86fd31e8cdd7d2fb22bf88c920ceedb023af3ee023c2bd4124523453fc868df333b485c2b7dd2f311ac409885dfed3162688d9ef35b306315c1fed0a629a4989426d045a56ced1495608246648bf3e843146358add996ac <<< 2544)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x524c1d4b9291231f4f8f508e514e8d8c4d228b8a908921201c531e8685548784558388828117, 0x30182000281, 0x20405038384820181, 0x2030181, 0x30102820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (i : Nat) : Nat :=
  (if i < 1 then 0x6eda1f6926e65b17ca2c168f8a9ca9b0d7160b47c54e574c8d356aee4c2c4069ab3ca061b4d1f1528e35c5a2e1f553c5d36357723569ab6203347f14604d88b74e630b8f3154fdcfea798a9558f38a6152c58665f87a9027236061472a80fef17b7086960037523c5945809f356af1f5cc3107b3cbdda1c38836f0e6c85dd42385af262f04685df43a1bd259aff57d0e876b7a4211e8681063d6bbeb6fd166bc9b5f63b5bfe128f634fab01bca0850ecb42570da060a177a3961bf44382cab09cd9fe6bfedddea0cc13733d474388061fa101cb983b543651ce7b5a066dcfe0f382e666cc1633d4b7bba18836a6d4ddaa2b559eadadf483c3b0d5e231588de978f14b8a491b2a97c70d5e1b0dbf4f1e2975756154f6eae896aa6ffb89bdea4c3efed36410ef6ee5874129b3bedf66986fcfde1f787c21dec225bb9fba282ac6cefb7de2f6711f07ee84486cb75e5815edd6d8ba26d61ad28c47d7f1695363eb76d6ff2481c33f7ae2caf92f89a2456e9f836004c97c6c7c52e2325859f885a9955859dd3c51ead7a069e16d37945a016c615bb7bd50bd8c172afefec2fa0162230add1eab15bd1dcb675ce165fcbe42290b1f62e2cc70ba3f290b5f6b08f1a2c0af0c87dd485d4c3ec9b48cfd942cb71f211e34b0b1f63716051fba30ba3f21119859dcf55db61de5d15edd2d8c2e8ec5b0a0cf06e211e3f3853b3a66ebb1ef2 else (0xd8377ec3d94577ba0ed83625dd7450 <<< 3976))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x512295204c944b4f4d2192919390241f8e55528d54231b8b1e8a1d898c888f874e1c85505384568386821781, 0x301028300048281, 0x706048605858403000283828101, 0x20482030181, 0x401028382030081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402
open SimpleGraph

theorem suffice_two_nonadjacent_upto (limit : Nat)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ limit →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ limit) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : Dyadic G := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ limit →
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

namespace W402.LongestPath.Fixed
open SimpleGraph

theorem bounded_two_defects_upto_wire (limit : Nat) (fits : limit ≤ 21) (depth fuel : Nat) (storeAt : Nat → Nat → Nat → Option Nat)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ limit →
      ∃ out, (program order depth (storeAt order) (read order)).visit fuel (PackedBoard.pack (pathDiagram order))
        ⟨0, 0, .empty⟩ = some out) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
      3 ≤ Fintype.card V → Fintype.card V ≤ limit → M.card ≤ 2 →
      (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
      ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  intro V _ G _ M many cap few floor ordinary
  apply W402.suffice_two_nonadjacent_upto limit ?_ V G M many cap few floor ordinary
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
    cap := capH.trans fits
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
  obtain ⟨xs, longest, lower, _⟩ := exists_bounded_longest K a (rules.floor a) rules.cap
  have upper : xs.length ≤ limit := longest.simple.length_le_card.trans capH
  obtain ⟨out, ok⟩ := checked xs.length lower upper
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  exact not_real_of_visit K rules xs.length depth (storeAt xs.length) (read xs.length)
    longest.maximal fuel (PackedBoard.pack (pathDiagram xs.length)) out ok
    (PackedBoard.real_pack (upper.trans fits) placed)

private def archiveTwelve : Nat → Packet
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
  | _ => P03.packet

private theorem archiveTwelve_checked (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 12) :
    ((archiveTwelve order).visit order).isSome = true := by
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

/-- Every graph on three to twelve vertices with at most two degree-two exceptions has a
dyadic cycle, provided all vertices have degree at least two and all the other vertices
have degree at least three. -/
theorem up_to_twelve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 12 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_wire 12 (by decide) 8 128
    (fun order => (archiveTwelve order).destination) (fun order => (archiveTwelve order).read order)
  intro order lower upper
  exact Packet.exists_of_visit (archiveTwelve order) order (archiveTwelve_checked order lower upper)

/-- The cycle furnished in this range has length four or eight. -/
theorem four_or_eight (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 12) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  obtain ⟨e, lower, ⟨copy⟩⟩ := up_to_twelve V G M many cap few floor ordinary
  have size : 2^e ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding
  have high : e < 4 := by
    by_contra! h
    have power : (2 : Nat)^4 ≤ 2^e := Nat.pow_le_pow_right (by decide) h
    omega
  have casesE : e = 2 ∨ e = 3 := by omega
  rcases casesE with rfl | rfl
  · exact Or.inl ⟨copy⟩
  · exact Or.inr ⟨copy⟩

end W402.LongestPath.Fixed


/-! Local graph refutations with explicit boards and sharing of proved cases. -/
namespace W402.LongestPath.Fixed.LocalCertificate
open SimpleGraph

def Excluded (order : Nat) (state : PackedBoard) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V},
    Restrictions G a b → (∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order) →
    ¬ Nonempty (state.diagram.Real G.Adj (fun v => G.degree v))

def AllExcluded (n : Nat) : List PackedBoard → Prop
  | [] => True
  | head :: tail => Excluded n head ∧ AllExcluded n tail

private theorem of_member {n : Nat} {boards : List PackedBoard} (all : AllExcluded n boards)
    {board : PackedBoard} (member : board ∈ boards) : Excluded n board := by
  induction boards with
  | nil => simp at member
  | cons b rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact all.1
    · exact ih all.2 later

def fronts (order pivot : Nat) (paths : List (List Nat)) (v : Nat) : List (List Nat) :=
  if pivot < order ∧ v ≠ pivot then [] else paths.flatMap (W402.LongestPath.Adaptive.front v)

theorem split (order : Nat) (board : PackedBoard) (pivot : Fin board.size) (paths : List (List Nat))
    (eligible : board.diagram.marked pivot.val = false ∧ (board.diagram.knownRow pivot).card < 3)
    (children : List PackedBoard)
    (computed : board.fastChildren order pivot (fronts order pivot paths) = children)
    (all : AllExcluded order children) : Excluded order board := by
  intro V _ G _ a b rules maximal live
  obtain ⟨placed⟩ := live
  obtain ⟨child, member, actual⟩ := PackedBoard.covers G board placed order pivot (fronts order pivot paths)
    maximal (rules.floor _) eligible.2 rules.cap eligible.1 a b
    rules.exceptions rules.separated rules.near rules.independent rules.free
  rw [← PackedBoard.fastChildren_eq, computed] at member
  exact of_member all member G rules maximal actual

def coordinate (word i : Nat) : Nat := (word >>> (5*i)) % 32

theorem copy (order : Nat) (prior state : PackedBoard) (word : Nat)
    (checked : (prior.included state || prior.positiveEmbedding state (coordinate word)) = true)
    (excluded : Excluded order prior) : Excluded order state := by
  intro V _ G _ a b rules maximal live
  obtain ⟨placed⟩ := live
  apply excluded G rules maximal
  rcases Bool.or_eq_true_iff.mp checked with incl | image
  · exact PackedBoard.real_included prior state incl placed
  · exact Diagram.real_of_embedding (coordinate word)
      (PackedBoard.embedding_of_positive prior state (coordinate word) image) placed

end W402.LongestPath.Fixed.LocalCertificate


/-! Certificates for specific forbidden chords, with one simple path per rejected endpoint. -/
namespace W402.LongestPath.Fixed.LocalCertificate.WitnessRoutes
open SimpleGraph W402.EndpointMasks

def follows (board : PackedBoard) (last : Nat) : Nat → List Nat → Bool
  | v, [] => v == last
  | v, w :: xs => (board.rowBits v).testBit w && follows board last w xs

private theorem route_of_follows (board : PackedBoard) (last start : Nat) (xs : List Nat)
    (valid : follows board last start xs = true) : Route board.diagram.neighbors start xs last := by
  induction xs generalizing start with
  | nil =>
    have eq : start = last := by simpa [follows] using valid
    subst last
    exact .stop _
  | cons w xs ih =>
    have pair := Bool.and_eq_true_iff.mp valid
    exact .step ((board.rowBits_mem start w).mp pair.1) (ih w pair.2)

def veto (board : PackedBoard) (u v : Nat) (xs : List Nat) : Bool :=
  decide (xs.length = 3 ∨ xs.length = 7 ∨ xs.length = 15) &&
    (decide ((u :: xs).Nodup) && follows board v u xs)

theorem veto_sound (board : PackedBoard) (u v : Nat) (xs : List Nat)
    (valid : veto board u v xs = true) : (forbiddenEndpoints board.diagram.neighbors u).testBit v = true := by
  obtain ⟨lengths, rest⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨distinct, linked⟩ := Bool.and_eq_true_iff.mp rest
  have simple := List.nodup_cons.mp (of_decide_eq_true distinct)
  have avoids (x : Nat) (mem : x ∈ xs) : (2^u : Nat).testBit x = false := by
    have ne : u ≠ x := fun eq => simple.1 (eq.symm ▸ mem)
    exact Nat.testBit_two_pow_of_ne ne
  have path := (endpoints_iff board.diagram.neighbors xs.length u (2^u) v).mpr
    ⟨xs,rfl,simple.2,avoids,route_of_follows board v u xs linked⟩
  simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
  rcases of_decide_eq_true lengths with h | h | h
  · exact Or.inl (Or.inl (h ▸ path))
  · exact Or.inl (Or.inr (h ▸ path))
  · exact Or.inr (h ▸ path)

def vetoMask (board : PackedBoard) (u : Nat) (paths : List (List Nat)) : Nat :=
  unionMasks (paths.map fun xs => if veto board u (xs.getLastD u) xs then 2^(xs.getLastD u) else 0)

theorem vetoMask_sound (board : PackedBoard) (u v : Nat) (paths : List (List Nat))
    (hit : (vetoMask board u paths).testBit v = true) :
    (forbiddenEndpoints board.diagram.neighbors u).testBit v = true := by
  obtain ⟨part,member,active⟩ := (member_unionMasks _ v).mp hit
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp member
  change ((if veto board u (xs.getLastD u) xs = true then 2^(xs.getLastD u) else 0) : Nat).testBit v = true at active
  by_cases yes : veto board u (xs.getLastD u) xs = true
  · rw [if_pos yes,Nat.testBit_two_pow] at active
    have eq : xs.getLastD u = v := of_decide_eq_true active
    exact eq ▸ veto_sound board u (xs.getLastD u) xs yes
  · rw [if_neg yes,Nat.zero_testBit] at active
    contradiction

private theorem old_inside_local (size : Nat) (m f : Bool) (k : Nat → Bool) (v : Nat)
    (h : BoardEdit.old v ∈ BoardEdit.choices size m f k) : v < size := by
  rcases List.mem_append.mp h with head | rest
  · cases m <;> simp_all
  · rcases List.mem_append.mp rest with old | last
    · obtain ⟨j, good, same⟩ := List.mem_map.mp old
      cases same
      exact List.mem_range.mp (List.mem_filter.mp good).1
    · cases f <;> simp_all

private theorem fresh_enabled_local (size : Nat) (m f : Bool) (k : Nat → Bool)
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

def children (board : PackedBoard) (order : Nat) (pivot : Fin board.size)
    (endpointPaths vetoes : List (List Nat)) : List PackedBoard :=
  let d := board.diagram
  let flag := fun j => d.exposed order j (fronts order pivot endpointPaths j)
  let removed := vetoMask board pivot vetoes
  let keep := fun j => d.precheck order pivot flag j && !(removed.testBit j)
  (BoardEdit.choices board.size (d.markTest pivot)
    (decide (board.size < 21 ∧ flag pivot = false)) keep).map (BoardEdit.packed board pivot)

private theorem excluded_member {order : Nat} {boards : List PackedBoard} (all : AllExcluded order boards)
    {board : PackedBoard} (inside : board ∈ boards) : Excluded order board := by
  induction boards with
  | nil => simp at inside
  | cons b bs ih =>
    rcases List.mem_cons.mp inside with rfl | mem
    · exact all.1
    · exact ih all.2 mem

theorem split (order : Nat) (board : PackedBoard) (pivot : Fin board.size)
    (endpointPaths vetoes : List (List Nat))
    (eligible : board.diagram.marked pivot.val = false ∧ (board.diagram.knownRow pivot).card < 3)
    (casesOut : List PackedBoard) (computed : children board order pivot endpointPaths vetoes = casesOut)
    (all : AllExcluded order casesOut) : Excluded order board := by
  intro V _ G _ a b rules maximal live
  obtain ⟨real⟩ := live
  let d := board.diagram
  let flag := fun j => d.exposed order j (fronts order pivot endpointPaths j)
  let removed := vetoMask board pivot vetoes
  let keep := fun j => d.precheck order pivot flag j && !(removed.testBit j)
  let fresh := decide (board.size < 21 ∧ flag pivot = false)
  have endpoints (i : Fin d.size) (h : flag i.val = true) (w : V) (edge : G.Adj (real.name i) w) :
      ∃ j : Fin d.size, j.val < order ∧ real.name j = w :=
    Diagram.cover_exposed_endpoint real order i (fronts order pivot endpointPaths i) h maximal edge
  have old (i : Fin d.size) (missing : d.edge pivot.val i.val = false)
      (actual : G.Adj (real.name pivot) (real.name i)) : keep i.val = true := by
    have allowed := Diagram.geometric_of_actual G real order pivot i flag endpoints
      rules.near rules.independent missing actual
    have pre : d.precheck order pivot flag i.val = true := by
      simpa only [Diagram.precheck, dif_pos i.isLt] using allowed
    have clean : removed.testBit i = false := by
      cases mark : removed.testBit i with
      | false => rfl
      | true =>
        have hit := vetoMask_sound board pivot i vetoes mark
        have hp : pivot.val < d.size := pivot.isLt
        have edge : G.Adj (d.label real (real.name pivot) pivot) (d.label real (real.name pivot) i) := by
          simpa only [Diagram.label, dif_pos hp, dif_pos i.isLt] using actual
        have absent := Diagram.real_target_survives_cycles G real (real.name pivot) pivot.isLt rules.free edge
        rw [hit] at absent
        contradiction
    simp [keep,pre,clean]
  have newOK (room : d.size < 21) (w : V) (edge : G.Adj (real.name pivot) w)
      (unused : ∀ i, real.name i ≠ w) : fresh = true := by
    apply decide_eq_true
    refine ⟨room, ?_⟩
    cases h : flag pivot with
    | false => rfl
    | true =>
      obtain ⟨i, _, same⟩ := endpoints pivot h w edge
      exact (unused i same).elim
  obtain ⟨child,member,⟨placed⟩⟩ := Diagram.children_cover G real pivot (d.markTest pivot) fresh keep
    (rules.floor _) eligible.2 rules.cap
    (Diagram.markTest_of_two G real pivot a b rules.exceptions rules.separated rules.near eligible.1)
    old newOK
  rw [← BoardEdit.choices_diagram d pivot.val (d.markTest pivot) fresh keep] at member
  obtain ⟨edit,selected,rfl⟩ := List.mem_map.mp member
  have member' : BoardEdit.packed board pivot.val edit ∈ casesOut := by
    rw [← computed]
    exact List.mem_map.mpr ⟨edit,selected,rfl⟩
  apply excluded_member all member' G rules maximal
  have cap : board.size ≤ 21 := by
    have size := Fintype.card_le_of_injective real.name real.name.injective
    rw [Fintype.card_fin] at size
    exact size.trans rules.cap
  cases edit with
  | confirm => exact board.real_confirm pivot.val placed
  | old v =>
    have inside := old_inside_local _ _ _ _ _ selected
    exact board.real_old cap pivot ⟨v,inside⟩ placed
  | fresh =>
    have enabled := fresh_enabled_local _ _ _ _ selected
    have room : board.size < 21 := (of_decide_eq_true enabled).1
    exact board.real_fresh room pivot placed

end W402.LongestPath.Fixed.LocalCertificate.WitnessRoutes


namespace W402.LongestPath.Fixed.LocalCertificate.WitnessOrder13
open W402.LongestPath.Fixed.LocalCertificate

private def board0 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000140000280000500000a00001400002, 0⟩
private def board1 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000140000280000500000b00001400006, 0⟩
private def board2 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000140000280000500000b00001400006, 1⟩
private def board3 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000148000280000500000b00009400006, 1⟩
private def board4 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000148000280000500000b00009400006, 17⟩
private def board5 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a0000148000280040500000b00009400006, 17⟩
private def board6 : PackedBoard := ⟨13, 0x80800500000a00001400002c0000500001a0000148000280040500000b00009400006, 17⟩
private def board7 : PackedBoard := ⟨13, 0x84800500000a0000140000280000500010a0000148000280040500000b00009400006, 17⟩
private def board8 : PackedBoard := ⟨13, 0x84800500000a0000160000280000d00010a0000148000280040500000b00009400006, 17⟩
private def board9 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010a0000148000280000500000b00009400006, 17⟩
private def board10 : PackedBoard := ⟨13, 0x84000500000a0000140000280000520010a0000148000280002500000b00009400006, 17⟩
private def board11 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010a0000148000280000500000b00009400006, 17⟩
private def board12 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010a0000148000280000500000b00009400006, 17⟩
private def board13 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010a0000148000280000500000b00009400006, 17⟩
private def board14 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a0000148000280000500000b00009400006, 17⟩
private def board15 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001a0000148000280000500000b00009400006, 17⟩
private def board16 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000a0000148000280000500000b00009400006, 17⟩
private def board17 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000a0000148000280000500000b00009400006, 17⟩
private def board18 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a0000148000280000500000b00009400006, 17⟩
private def board19 : PackedBoard := ⟨13, 0x90000500000a0000160001280000d00000a0000148000280000500000b00009400006, 17⟩
private def board20 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a0000148000280000500000b00009400006, 17⟩
private def board21 : PackedBoard := ⟨13, 0xc0000502001a0000140000280000500000a0000148000280020500000b00009400006, 17⟩
private def board22 : PackedBoard := ⟨13, 0xc0000510001a0000140000280000500008a0000148000280000500000b00009400006, 17⟩
private def board23 : PackedBoard := ⟨13, 0xc0000520001a0000140000280002500000a0000148000280000500000b00009400006, 17⟩
private def board24 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000b0000148000680000500000b00009400006, 1⟩
private def board25 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000b0000148000680000500000b00009400006, 9⟩
private def board26 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010b0000148000680000500000b00009400006, 9⟩
private def board27 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010b0000148000680000500000b00009400006, 9⟩
private def board28 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010b0000148000680000500000b00009400006, 9⟩
private def board29 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010b0000148000680000500000b00009400006, 9⟩
private def board30 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000b0000148000680000500000b00009400006, 9⟩
private def board31 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001b0000148000680000500000b00009400006, 9⟩
private def board32 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000b0000148000680000500000b00009400006, 9⟩
private def board33 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000b0000148000680000500000b00009400006, 9⟩
private def board34 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000b0000148000680000500000b00009400006, 9⟩
private def board35 : PackedBoard := ⟨13, 0x90000500000a0000160001280000d00000b0000148000680000500000b00009400006, 9⟩
private def board36 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000b0000148000680000500000b00009400006, 9⟩
private def board37 : PackedBoard := ⟨13, 0xc0000510001a0000140000280000500008b0000148000680000500000b00009400006, 9⟩
private def board38 : PackedBoard := ⟨13, 0xc0000520001a0000140000280002500000b0000148000680000500000b00009400006, 9⟩
private def board39 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000b0000148000680040500000b00009400006, 1⟩
private def board40 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000b0000148000680040500000b00009400006, 129⟩
private def board41 : PackedBoard := ⟨13, 0x80000500000a0000144000280000500000a0000148002280000500000b00009400006, 1⟩
private def board42 : PackedBoard := ⟨13, 0x80000500000a0000144000280000500000a0000148002280000500000b00009400006, 257⟩
private def board43 : PackedBoard := ⟨13, 0x80800500000a0000144000280000500000a0000148002280040500000b00009400006, 257⟩
private def board44 : PackedBoard := ⟨13, 0x81000500000a0000144000280000500000a0000148012280000500000b00009400006, 257⟩
private def board45 : PackedBoard := ⟨13, 0x84000500000a0000144000280000500010a0000148002280000500000b00009400006, 257⟩
private def board46 : PackedBoard := ⟨13, 0xc0000500001a0000144000280000500000a0000148002280000500000b00009400006, 257⟩
private def board47 : PackedBoard := ⟨13, 0xc0000510001a0000144000280000500008a0000148002280000500000b00009400006, 257⟩
private def board48 : PackedBoard := ⟨13, 0x80000500000b0000144000680000500000a0000148002280000500000b00009400006, 1⟩
private def board49 : PackedBoard := ⟨13, 0x80000500000b0000144000680000500000a0000148002280000500000b00009400006, 129⟩
private def board50 : PackedBoard := ⟨13, 0x80800500000b0000144000680000500000a0000148002280040500000b00009400006, 129⟩
private def board51 : PackedBoard := ⟨13, 0xc0000500001b0000144000680000500000a0000148002280000500000b00009400006, 129⟩
private def board52 : PackedBoard := ⟨13, 0x90000500000a0000144001280000500000a0000148002280000500000b00009400006, 1⟩
private def board53 : PackedBoard := ⟨13, 0x90000500000a0000144001280000500000a0000148002280000500000b00009400006, 9⟩
private def board54 : PackedBoard := ⟨13, 0x80000500000a1000140000280000500000a0000148004280000500000b00009400006, 1⟩
private def board55 : PackedBoard := ⟨13, 0x80000500000a1000140000280000500000a0000148004280000500000b00009400006, 513⟩
private def board56 : PackedBoard := ⟨13, 0x84000500000a1000140000280000500010a0000148004280000500000b00009400006, 513⟩
private def board57 : PackedBoard := ⟨13, 0x88000500000a1000140000280004500000a0000148004280000500000b00009400006, 513⟩
private def board58 : PackedBoard := ⟨13, 0x80000500000a1000144000280000500000a0000148006280000500000b00009400006, 1⟩
private def board59 : PackedBoard := ⟨13, 0x80000500000a1000160000280000d00000a0000148004280000500000b00009400006, 1⟩
private def board60 : PackedBoard := ⟨13, 0x80000500000a1000160000280000d00000a0000148004280000500000b00009400006, 257⟩
private def board61 : PackedBoard := ⟨13, 0x84000500000a1000160000280000d00010a0000148004280000500000b00009400006, 257⟩
private def board62 : PackedBoard := ⟨13, 0xc0000500001a1000160000280000d00000a0000148004280000500000b00009400006, 257⟩
private def board63 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a0000148010280000500000b00009400006, 1⟩
private def board64 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a0000148010280000500000b00009400006, 9⟩
private def board65 : PackedBoard := ⟨13, 0x81000500000a4000140000280000500004a0000148010280000500000b00009400006, 9⟩
private def board66 : PackedBoard := ⟨13, 0x81800500000a0000140000280000500000a0000148010280040500000b00009400006, 1⟩
private def board67 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a2000140000280000500000b00011400006, 1⟩
private def board68 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a2000140000280000500000b00011400006, 33⟩
private def board69 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a2000140000280040500000b00011400006, 33⟩
private def board70 : PackedBoard := ⟨13, 0x80800500000a1000140000280000500000a2000140004280040500000b00011400006, 33⟩
private def board71 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a2000140010280000500000b00011400006, 33⟩
private def board72 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a2000140000280000500000b00011400006, 33⟩
private def board73 : PackedBoard := ⟨13, 0x88000500000a0000140000288004500000a2000140000280004500000b00011400006, 33⟩
private def board74 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000a2000140000280000500000b00011400006, 33⟩
private def board75 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000a2000140000280000500000b00011400006, 33⟩
private def board76 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a2000140000280000500000b00011400006, 33⟩
private def board77 : PackedBoard := ⟨13, 0x90000500000a0000160001280000d00000a2000140000280000500000b00011400006, 33⟩
private def board78 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a2000140000280000500000b00011400006, 33⟩
private def board79 : PackedBoard := ⟨13, 0xc0000502001a0000140000280000500000a2000140000280020500000b00011400006, 33⟩
private def board80 : PackedBoard := ⟨13, 0xc0000520001a0000140000280002500000a2000140000280000500000b00011400006, 33⟩
private def board81 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a2000160000280000d00000b00011400006, 1⟩
private def board82 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a2000160000280000d00000b00011400006, 17⟩
private def board83 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010a2000160000280000d00000b00011400006, 17⟩
private def board84 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010a2000160000280000d00000b00011400006, 17⟩
private def board85 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010a2000160000280000d00000b00011400006, 17⟩
private def board86 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010a2000160000280000d00000b00011400006, 17⟩
private def board87 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a2000160000280000d00000b00011400006, 17⟩
private def board88 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001a2000160000280000d00000b00011400006, 17⟩
private def board89 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000a2000160000280000d00000b00011400006, 17⟩
private def board90 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000a2000160000280000d00000b00011400006, 17⟩
private def board91 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a2000160000280000d00000b00011400006, 17⟩
private def board92 : PackedBoard := ⟨13, 0x90000500000a0000160001280000d00000a2000160000280000d00000b00011400006, 17⟩
private def board93 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a2000160000280000d00000b00011400006, 17⟩
private def board94 : PackedBoard := ⟨13, 0xc0000510001a0000140000280000500008a2000160000280000d00000b00011400006, 17⟩
private def board95 : PackedBoard := ⟨13, 0xc0000520001a0000140000280002500000a2000160000280000d00000b00011400006, 17⟩
private def board96 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a2000160010280000d00000b00011400006, 1⟩
private def board97 : PackedBoard := ⟨13, 0x80000500000a0000148000280000500000a2000940000280000500000b00011400006, 1⟩
private def board98 : PackedBoard := ⟨13, 0x80000500000a0000148000280000500000a2000940000280000500000b00011400006, 257⟩
private def board99 : PackedBoard := ⟨13, 0x80800500000a0000148000280000500000a2000940000280040500000b00011400006, 257⟩
private def board100 : PackedBoard := ⟨13, 0x81000500000a0000148000280000500000a2000940010280000500000b00011400006, 257⟩
private def board101 : PackedBoard := ⟨13, 0x84000500000a0000148000280000500010a2000940000280000500000b00011400006, 257⟩
private def board102 : PackedBoard := ⟨13, 0x8c000500000a0000148000280004500010a2000940000280000500000b00011400006, 257⟩
private def board103 : PackedBoard := ⟨13, 0x88000500000a0000148000280004500000a2000940000280000500000b00011400006, 257⟩
private def board104 : PackedBoard := ⟨13, 0xc0000500001a0000148000280000500000a2000940000280000500000b00011400006, 257⟩
private def board105 : PackedBoard := ⟨13, 0xc0000510001a0000148000280000500008a2000940000280000500000b00011400006, 257⟩
private def board106 : PackedBoard := ⟨13, 0xc0000520001a0000148000280002500000a2000940000280000500000b00011400006, 257⟩
private def board107 : PackedBoard := ⟨13, 0x80000500000b0000148000680000500000a2000940000280000500000b00011400006, 1⟩
private def board108 : PackedBoard := ⟨13, 0x80000500000b0000148000680000500000a2000940000280000500000b00011400006, 129⟩
private def board109 : PackedBoard := ⟨13, 0xc0000500001b0000148000680000500000a2000940000280000500000b00011400006, 129⟩
private def board110 : PackedBoard := ⟨13, 0x80000500000a2000140000280000500000a2001140000280000500000b00011400006, 1⟩
private def board111 : PackedBoard := ⟨13, 0x80000500000a2000140000280000500000a2001140000280000500000b00011400006, 513⟩
private def board112 : PackedBoard := ⟨13, 0x81000500000a2000140000280000500000a2001140010280000500000b00011400006, 513⟩
private def board113 : PackedBoard := ⟨13, 0x84000500000a2000140000280000500010a2001140000280000500000b00011400006, 513⟩
private def board114 : PackedBoard := ⟨13, 0x88000500000a2000140000280004500000a2001140000280000500000b00011400006, 513⟩
private def board115 : PackedBoard := ⟨13, 0x88000500000a2000140000280004500000b2001140000680000500000b00011400006, 513⟩
private def board116 : PackedBoard := ⟨13, 0x90000500000a2000140001280000500000a2001140000280000500000b00011400006, 513⟩
private def board117 : PackedBoard := ⟨13, 0x98000500000a2000140001280004500000a2001140000280000500000b00011400006, 513⟩
private def board118 : PackedBoard := ⟨13, 0x80000500000a2000148000280000500000a2001940000280000500000b00011400006, 1⟩
private def board119 : PackedBoard := ⟨13, 0x80000500000a2000160000280000d00000a2001140000280000500000b00011400006, 1⟩
private def board120 : PackedBoard := ⟨13, 0x80000500000a2000160000280000d00000a2001140000280000500000b00011400006, 257⟩
private def board121 : PackedBoard := ⟨13, 0x84000500000a2000160000280000d00010a2001140000280000500000b00011400006, 257⟩
private def board122 : PackedBoard := ⟨13, 0xc0000500001a2000160000280000d00000a2001140000280000500000b00011400006, 257⟩
private def board123 : PackedBoard := ⟨13, 0x80000580000a2000340000280000500000a2001140000280000500000b00011400006, 1⟩
private def board124 : PackedBoard := ⟨13, 0x80000580000a2000340000280000500000a2001140000280000500000b00011400006, 257⟩
private def board125 : PackedBoard := ⟨13, 0x84000580000a2000340000280000500010a2001140000280000500000b00011400006, 257⟩
private def board126 : PackedBoard := ⟨13, 0x88000580000a2000340000280004500000a2001140000280000500000b00011400006, 257⟩
private def board127 : PackedBoard := ⟨13, 0x80000580000a20003400002c0000500001a2001140000280000500000b00011400006, 1⟩
private def board128 : PackedBoard := ⟨13, 0x80000508000a0000140000280000500000a2002140000280000500000b00011400006, 1⟩
private def board129 : PackedBoard := ⟨13, 0x88000508000a0000140000280004500000a2002140000280000500000b00011400006, 1⟩
private def board130 : PackedBoard := ⟨13, 0x90000508000a0000140001280000500000a2002140000280000500000b00011400006, 1⟩
private def board131 : PackedBoard := ⟨13, 0x80000500000a0000140800280000500000a0000140000280000500000b00081400006, 1⟩
private def board132 : PackedBoard := ⟨13, 0x84000500000a0000140800280000500010a0000140000280000500000b00081400006, 1⟩
private def board133 : PackedBoard := ⟨13, 0x84000500000a0000140800280000500010a0000140000280000500000b00081400006, 33⟩
private def board134 : PackedBoard := ⟨13, 0x84000500000a0000140800280000520010a0000140000280002500000b00081400006, 33⟩
private def board135 : PackedBoard := ⟨13, 0x8c000500000a0000140800280004500010a0000140000280000500000b00081400006, 33⟩
private def board136 : PackedBoard := ⟨13, 0x8c000580000a0000340800280004500010a0000140000280000500000b00081400006, 33⟩
private def board137 : PackedBoard := ⟨13, 0x84000500000a0000148800280000500010a0000940000280000500000b00081400006, 1⟩
private def board138 : PackedBoard := ⟨13, 0x88000500000a0000140800280004500000a0000140000280000500000b00081400006, 1⟩
private def board139 : PackedBoard := ⟨13, 0x88000500000a0000140800280004500000a0000140000280000500000b00081400006, 65⟩
private def board140 : PackedBoard := ⟨13, 0x98000500000a0000140801280004500000a0000140000280000500000b00081400006, 65⟩
private def board141 : PackedBoard := ⟨13, 0xc8000500001a0000140800280004500000a0000140000280000500000b00081400006, 65⟩
private def board142 : PackedBoard := ⟨13, 0x8c000500000a0000140800280004500010a0000140000280000500000b00081400006, 1⟩
private def board143 : PackedBoard := ⟨13, 0x90000500000a0000140801280000500000a0000140000280000500000b00081400006, 1⟩
private def board144 : PackedBoard := ⟨13, 0x90000500000a0000140801280000500000a0000140000280000500000b00081400006, 33⟩
private def board145 : PackedBoard := ⟨13, 0xc0000500001a0000140800280000500000a0000140000280000500000b00081400006, 1⟩
private def board146 : PackedBoard := ⟨13, 0xc0000500001a0000140800280000500000a0000140000280000500000b00081400006, 2049⟩
private def board147 : PackedBoard := ⟨13, 0xc0000500001a0000140800288000500000a0000140000280004500000b00081400006, 2049⟩
private def board148 : PackedBoard := ⟨13, 0xc0000500001a0000140800290000500000a0000140001280000500000b00081400006, 2049⟩
private def board149 : PackedBoard := ⟨13, 0xc0000510001a0000140800280000500008a0000140000280000500000b00081400006, 1⟩
private def board150 : PackedBoard := ⟨13, 0xc0000520001a0000140800280002500000a0000140000280000500000b00081400006, 1⟩
private def board151 : PackedBoard := ⟨13, 0x80000500000a0200140000280000500000a0000140000280000500000b00101400006, 1⟩
private def board152 : PackedBoard := ⟨13, 0x80000500000a0200140000280000500000a0000140000280000500000b00101400006, 513⟩
private def board153 : PackedBoard := ⟨13, 0x80800500000a0200140000280000500000a0000140000280040500000b00101400006, 513⟩
private def board154 : PackedBoard := ⟨13, 0x84000500000a0200140000280000500010a0000140000280000500000b00101400006, 513⟩
private def board155 : PackedBoard := ⟨13, 0x88000500000a0200140000280004500000a0000140000280000500000b00101400006, 513⟩
private def board156 : PackedBoard := ⟨13, 0x88000500000a02001400002c0004500001a0000140000280000500000b00101400006, 513⟩
private def board157 : PackedBoard := ⟨13, 0x98000500000a0200140001280004500000a0000140000280000500000b00101400006, 513⟩
private def board158 : PackedBoard := ⟨13, 0x90000500000a0200140001280000500000a0000140000280000500000b00101400006, 513⟩
private def board159 : PackedBoard := ⟨13, 0x80000500000a0200142000280000500000a0000140000280008500000b00101400006, 1⟩
private def board160 : PackedBoard := ⟨13, 0x80000500000a0200142000280000500000a0000140000280008500000b00101400006, 17⟩
private def board161 : PackedBoard := ⟨13, 0x88000500000a0200142000280004500000a0000140000280008500000b00101400006, 17⟩
private def board162 : PackedBoard := ⟨13, 0xc0000500001a0200142000280000500000a0000140000280008500000b00101400006, 17⟩
private def board163 : PackedBoard := ⟨13, 0x80000500000a0200142000280000500000b0000140000680008500000b00101400006, 1⟩
private def board164 : PackedBoard := ⟨13, 0x80000500000a0200142000280000500000b0000140000680008500000b00101400006, 33⟩
private def board165 : PackedBoard := ⟨13, 0x80000500000a0200146000280000500000a0000140002280008500000b00101400006, 1⟩
private def board166 : PackedBoard := ⟨13, 0x80000500000a0200144000280000500000a0000140002280000500000b00101400006, 1⟩
private def board167 : PackedBoard := ⟨13, 0x80000500000a0200144000280000500000a0000140002280000500000b00101400006, 33⟩
private def board168 : PackedBoard := ⟨13, 0x80800500000a0200144000280000500000a0000140002280040500000b00101400006, 33⟩
private def board169 : PackedBoard := ⟨13, 0x84000500000a0200144000280000500010a0000140002280000500000b00101400006, 33⟩
private def board170 : PackedBoard := ⟨13, 0x90000500000a0200144001280000500000a0000140002280000500000b00101400006, 33⟩
private def board171 : PackedBoard := ⟨13, 0xc0000500001a0200144000280000500000a0000140002280000500000b00101400006, 33⟩
private def board172 : PackedBoard := ⟨13, 0xc0000502001a0200144000280000500000a0000140002280020500000b00101400006, 33⟩
private def board173 : PackedBoard := ⟨13, 0x80000500000a0200144000280000580000a0000340002280000500000b00101400006, 1⟩
private def board174 : PackedBoard := ⟨13, 0x80000500000a0200144000280000580000a0000340002280000500000b00101400006, 65⟩
private def board175 : PackedBoard := ⟨13, 0x80000500000a0200160000280000d00000a0000140000280000500000b00101400006, 1⟩
private def board176 : PackedBoard := ⟨13, 0x80000500000a0200160000280000d00000a0000140000280000500000b00101400006, 257⟩
private def board177 : PackedBoard := ⟨13, 0x80800500000a0200160000280000d00000a0000140000280040500000b00101400006, 257⟩
private def board178 : PackedBoard := ⟨13, 0x84000500000a0200160000280000d00010a0000140000280000500000b00101400006, 257⟩
private def board179 : PackedBoard := ⟨13, 0xc0000500001a0200160000280000d00000a0000140000280000500000b00101400006, 257⟩
private def board180 : PackedBoard := ⟨13, 0x90000500000a0200160001280000d00000a0000140000280000500000b00101400006, 1⟩
private def board181 : PackedBoard := ⟨13, 0x80000580000a0200340000280000500000a0000140000280000500000b00101400006, 1⟩
private def board182 : PackedBoard := ⟨13, 0x80000580000a0200340000280000500000a0000140000280000500000b00101400006, 257⟩
private def board183 : PackedBoard := ⟨13, 0x84000580000a0200340000280000500010a0000140000280000500000b00101400006, 257⟩
private def board184 : PackedBoard := ⟨13, 0x88000580000a0200340000280004500000a0000140000280000500000b00101400006, 257⟩
private def board185 : PackedBoard := ⟨13, 0x8c000580000a0200340000280004500010a0000140000280000500000b00101400006, 257⟩
private def board186 : PackedBoard := ⟨13, 0x80000580000a02003400002c0000500001a0000140000280000500000b00101400006, 1⟩
private def board187 : PackedBoard := ⟨13, 0x80000580000a02003400002c0000500001a0000140000280000500000b00101400006, 129⟩
private def board188 : PackedBoard := ⟨13, 0x88000580000a02003400002c0004500001a0000140000280000500000b00101400006, 1⟩
private def board189 : PackedBoard := ⟨13, 0x80000500800a0000140000280000500000a0000140000280000500000b00201400006, 1⟩
private def board190 : PackedBoard := ⟨13, 0x80000500800a0000140000280000500000a0000140000280000500000b00201400006, 1025⟩
private def board191 : PackedBoard := ⟨13, 0x80800500800a0000140000280000500000a0000140000280040500000b00201400006, 1025⟩
private def board192 : PackedBoard := ⟨13, 0x81000500800a0000140000280000500000a0000140010280000500000b00201400006, 1025⟩
private def board193 : PackedBoard := ⟨13, 0x88000500800a0000140000280004500000a0000140000280000500000b00201400006, 1025⟩
private def board194 : PackedBoard := ⟨13, 0x90000500800a0000140001280000500000a0000140000280000500000b00201400006, 1025⟩
private def board195 : PackedBoard := ⟨13, 0x80000500800a1000140000280000500000a0000140004280000500000b00201400006, 1⟩
private def board196 : PackedBoard := ⟨13, 0x80000500800a1000140000280000500000a0000140004280000500000b00201400006, 33⟩
private def board197 : PackedBoard := ⟨13, 0x80800500800a1000140000280000500000a0000140004280040500000b00201400006, 33⟩
private def board198 : PackedBoard := ⟨13, 0x88000500800a1000140000280004500000a0000140004280000500000b00201400006, 33⟩
private def board199 : PackedBoard := ⟨13, 0x80000500800a1000140000280000580000a0000340004280000500000b00201400006, 1⟩
private def board200 : PackedBoard := ⟨13, 0x80000500800a1000140000280000580000a0000340004280000500000b00201400006, 65⟩
private def board201 : PackedBoard := ⟨13, 0x80000500800b0000140000680000500000a0000140000280000500000b00201400006, 1⟩
private def board202 : PackedBoard := ⟨13, 0x80000500800b0000140000680000500000a0000140000280000500000b00201400006, 513⟩
private def board203 : PackedBoard := ⟨13, 0x80800500800b0000140000680000500000a0000140000280040500000b00201400006, 513⟩
private def board204 : PackedBoard := ⟨13, 0x88000500800b0000140000680004500000a0000140000280000500000b00201400006, 513⟩
private def board205 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000a0000140000280000500000b00201400006, 1⟩
private def board206 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000a0000140000280000500000b00201400006, 17⟩
private def board207 : PackedBoard := ⟨13, 0xc0000500801a00001400002c0000500001a0000140000280000500000b00201400006, 17⟩
private def board208 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000b0000140000680000500000b00201400006, 1⟩
private def board209 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000b0000140000680000500000b00201400006, 9⟩
private def board210 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000140000280000500000b00401400006, 1⟩
private def board211 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000140000280000500000b00401400006, 9⟩
private def board212 : PackedBoard := ⟨13, 0x80200500000a0000140000280000580000a0000340000280000500000b00401400006, 9⟩
private def board213 : PackedBoard := ⟨13, 0x80200500000a0000148000280000500000a0000940000280000500000b00401400006, 9⟩
private def board214 : PackedBoard := ⟨13, 0x80200500000a0000148000280000500000b0000940000680000500000b00401400006, 9⟩
private def board215 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000160000280000d00000b00401400006, 1⟩
private def board216 : PackedBoard := ⟨13, 0x80200500000a0000140000280000520000a0000140000280002500000b00401400006, 1⟩
private def board217 : PackedBoard := ⟨13, 0x80200502000a0000140000280000500000a0000140000280020500000b00401400006, 1⟩
private def board218 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000280000500000b00001400026, 0⟩
private def board219 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000280000500000b00001400026, 2⟩
private def board220 : PackedBoard := ⟨13, 0x80000500800a0000140000280000500000a0000144000280000500000b00201400026, 0⟩
private def board221 : PackedBoard := ⟨13, 0x80000500800a0000140000280000500000a0000144000280000500000b00201400026, 1024⟩
private def board222 : PackedBoard := ⟨13, 0x80200500800a0000140000280000500000a0000144000280000500000b00601400026, 1024⟩
private def board223 : PackedBoard := ⟨13, 0x81000500800a0000140000280000500000a0000144010280000500000b00201400026, 1024⟩
private def board224 : PackedBoard := ⟨13, 0x80000500800a1000140000280000500000a0000144004280000500000b00201400026, 0⟩
private def board225 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000a0000144000280000500000b00201400026, 0⟩
private def board226 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000a0000144000280000500000b00201400026, 8⟩
private def board227 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000b0000144000680000500000b00201400026, 8⟩
private def board228 : PackedBoard := ⟨13, 0xc0000500801a0000140000280000500000b0000144000680000500000b00201400026, 136⟩
private def board229 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000144000280000500000b00401400026, 0⟩
private def board230 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000144000280000500000b00401400026, 8⟩
private def board231 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000b0000144000680000500000b00401400026, 8⟩
private def board232 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000b0000144000680000500000b00401400026, 136⟩
private def board233 : PackedBoard := ⟨13, 0x80200500000b0000140000680000500000b0000144000680000500000b00401400026, 136⟩
private def board234 : PackedBoard := ⟨13, 0x80200500000a0000160000280000d00000b0000144000680000500000b00401400026, 8⟩
private def board235 : PackedBoard := ⟨13, 0x81200500000a0000140000280000500000a0000144010280000500000b00401400026, 8⟩
private def board236 : PackedBoard := ⟨13, 0x81200500000a0000140000280000500000a0000144010280000500000b00401400026, 136⟩
private def board237 : PackedBoard := ⟨13, 0x80200500000a0000140000280000520000a0000144000280002500000b00401400026, 0⟩
private def board238 : PackedBoard := ⟨13, 0x80200500000a0000140000280000520000a0000144000280002500000b00401400026, 16⟩
private def board239 : PackedBoard := ⟨13, 0x80200500000a0000140000280000520000a0000144000280002500000b00401400026, 272⟩
private def board240 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000140000280000500000b00001400046, 0⟩
private def board241 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000140000280000500000b00001400046, 2⟩
private def board242 : PackedBoard := ⟨13, 0x80000500000a0000140800280000500000a1000140000280000500000b00081400046, 0⟩
private def board243 : PackedBoard := ⟨13, 0x80000500000a0000140800280000500000a1000140000280000500000b00081400046, 32⟩
private def board244 : PackedBoard := ⟨13, 0x80000500000a0000140800280000500000a1000140000280000500000b00081400046, 288⟩
private def board245 : PackedBoard := ⟨13, 0x80200500000a0000140800280000500000a1000140000280000500000b00481400046, 288⟩
private def board246 : PackedBoard := ⟨13, 0x80400500000a0000140800280000500000a1000140000280000500100b00081400046, 288⟩
private def board247 : PackedBoard := ⟨13, 0xc0000500001a0000140800280000500000a1000140000280000500000b00081400046, 288⟩
private def board248 : PackedBoard := ⟨13, 0x90000500000a0000140801280000500000a1000140000280000500000b00081400046, 32⟩
private def board249 : PackedBoard := ⟨13, 0x80000500000a0000148800280000500000a1000940000280000500000b00081400046, 0⟩
private def board250 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a1000140000280000500000b00401400046, 0⟩
private def board251 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a1000140000280000500000b00401400046, 256⟩
private def board252 : PackedBoard := ⟨13, 0x80200500000a0000140000280000520000a1000140000280002500000b00401400046, 256⟩
private def board253 : PackedBoard := ⟨13, 0x80200500000a0000140800280000520000a1000140000280002500000b00481400046, 256⟩
private def board254 : PackedBoard := ⟨13, 0x80200520000a0000140000280002500000a1000140000280000500000b00401400046, 256⟩
private def board255 : PackedBoard := ⟨13, 0x90200500000a0000140001280000500000a1000140000280000500000b00401400046, 0⟩
private def board256 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000280000500000b00001400206, 0⟩
private def board257 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000280000500000b00001400206, 2⟩
private def board258 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a2000140000280000500000b00011400206, 0⟩
private def board259 : PackedBoard := ⟨13, 0x80000500800a0000140400280000500000a0000140000280000500000b00201400206, 0⟩
private def board260 : PackedBoard := ⟨13, 0x80000500800a0000140400280000500000a0000140000280000500000b00201400206, 256⟩
private def board261 : PackedBoard := ⟨13, 0x80200500800a0000140400280000500000a0000140000280000500000b00601400206, 256⟩
private def board262 : PackedBoard := ⟨13, 0xc0000500801a0000140400280000500000a0000140000280000500000b00201400206, 256⟩
private def board263 : PackedBoard := ⟨13, 0x80000500800b0000140400680000500000a0000140000280000500000b00201400206, 0⟩
private def board264 : PackedBoard := ⟨13, 0x90000500800a0000140401280000500000a0000140000280000500000b00201400206, 0⟩
private def board265 : PackedBoard := ⟨13, 0x80200500000a0000140400280000500000a0000140000280000500000b00401400206, 0⟩
private def board266 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000140000280000500000b00001400406, 0⟩
private def board267 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000140000280000500000b00001400406, 2⟩
private def board268 : PackedBoard := ⟨13, 0x80200500000a0100140000280000500000a0000140000280000500000b00401400406, 0⟩
private def board269 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000280000500000b00001400806, 0⟩
private def board270 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000280000500000b00001400806, 2⟩
private def board271 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000148000280000500000b00009400806, 0⟩
private def board272 : PackedBoard := ⟨13, 0x80000500400a0000140800280000500000a0000140000280000500000b00081400806, 0⟩
private def board273 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000280000500000b00001401006, 0⟩
private def board274 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000280000500000b00001401006, 8⟩
private def board275 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000b0000140000680000500000b00001401006, 8⟩
private def board276 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000b0000140000680000500000b00001401006, 136⟩
private def board277 : PackedBoard := ⟨13, 0x80100500000b0000140000680000500000b0000140000680000500000b00001401006, 136⟩
private def board278 : PackedBoard := ⟨13, 0x80100500000b0000140000680000500000b0000148000680000500000b00009401006, 136⟩
private def board279 : PackedBoard := ⟨13, 0x80100500000a0000160000280000d00000b0000140000680000500000b00001401006, 8⟩
private def board280 : PackedBoard := ⟨13, 0x80100500000a0000160000280000d00000b0000140000680000500000b00001401006, 264⟩
private def board281 : PackedBoard := ⟨13, 0x80100500000a0000140000290000500000a0000140001280000500000b00001401006, 8⟩
private def board282 : PackedBoard := ⟨13, 0x80100500000a0000140000290000500000a0000140001280000500000b00001401006, 40⟩
private def board283 : PackedBoard := ⟨13, 0x81100500000a0000140000280000500000a0000140010280000500000b00001401006, 8⟩
private def board284 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000160000280000d00000b00001401006, 0⟩
private def board285 : PackedBoard := ⟨13, 0x80100500000a0000140000280000520000a0000140000280002500000b00001401006, 0⟩
private def board286 : PackedBoard := ⟨13, 0x80100502000a0000140000280000500000a0000140000280020500000b00001401006, 0⟩
private def board287 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000140000290000500000a00001400012, 0⟩
private def board288 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000140000290000500000a00001400012, 1⟩
private def board289 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000140000290000500000a00001400012, 9⟩
private def board290 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000140000290000500000a00401400012, 9⟩
private def board291 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a4000140000290000500004a00401400012, 9⟩
private def board292 : PackedBoard := ⟨13, 0x80600500000a0000140000280000500000a0000140000290000500100a00401400012, 9⟩
private def board293 : PackedBoard := ⟨13, 0x80600500000a0000140000280000580000a0000340000290000500100a00401400012, 9⟩
private def board294 : PackedBoard := ⟨13, 0x80600508000a0000140000280000500000a0002140000290000500100a00401400012, 9⟩
private def board295 : PackedBoard := ⟨13, 0x80600508000a00001400002c0000500001a0002140000290000500100a00401400012, 9⟩
private def board296 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000a0000140000290000500100a00001400012, 9⟩
private def board297 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010a0000140000290000500000a00001400012, 9⟩
private def board298 : PackedBoard := ⟨13, 0x84000500000a0000140000280000508010a0000140000290000500000a00021400012, 9⟩
private def board299 : PackedBoard := ⟨13, 0x84000500000a0000140000280000510010a0000140000290000500008a00001400012, 9⟩
private def board300 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010a0000140000290000500000a00001400012, 9⟩
private def board301 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010a0000140000290000500000a00001400012, 9⟩
private def board302 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010a0000140000290000500000a00001400012, 9⟩
private def board303 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a0000140000290000500000a00001400012, 9⟩
private def board304 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001a0000140000290000500000a00001400012, 9⟩
private def board305 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000a0000140000290000500000a00001400012, 9⟩
private def board306 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000a0000140000290000500000a00001400012, 9⟩
private def board307 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a0000140000290000500000a00001400012, 9⟩
private def board308 : PackedBoard := ⟨13, 0x90000500000a0000160001280000d00000a0000140000290000500000a00001400012, 9⟩
private def board309 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a0000140000290000500000a00001400012, 9⟩
private def board310 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000160000290000d00000a00001400012, 1⟩
private def board311 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000160000290000d00000a00001400012, 5⟩
private def board312 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000160000290000d00000a00401400012, 5⟩
private def board313 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010a0000160000290000d00000a00001400012, 5⟩
private def board314 : PackedBoard := ⟨13, 0x84000500000a0000140000280000508010a0000160000290000d00000a00021400012, 5⟩
private def board315 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010a0000160000290000d00000a00001400012, 5⟩
private def board316 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010a0000160000290000d00000a00001400012, 5⟩
private def board317 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010a0000160000290000d00000a00001400012, 5⟩
private def board318 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a0000160000290000d00000a00001400012, 5⟩
private def board319 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001a0000160000290000d00000a00001400012, 5⟩
private def board320 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000a0000160000290000d00000a00001400012, 5⟩
private def board321 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000a0000160000290000d00000a00001400012, 5⟩
private def board322 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a0000160000290000d00000a00001400012, 5⟩
private def board323 : PackedBoard := ⟨13, 0x90000500000a0000160001280000d00000a0000160000290000d00000a00001400012, 5⟩
private def board324 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a0000160000290000d00000a00001400012, 5⟩
private def board325 : PackedBoard := ⟨13, 0x80000501000a0000140000280000500000a0000160000290000d00080a00001400012, 1⟩
private def board326 : PackedBoard := ⟨13, 0x80000501000a0000140000280000500000a0000160000290000d00080a00001400012, 1025⟩
private def board327 : PackedBoard := ⟨13, 0x80400501000a0000140000280000500000a0000160000290000d00180a00001400012, 1025⟩
private def board328 : PackedBoard := ⟨13, 0xc0000501001a0000140000280000500000a0000160000290000d00080a00001400012, 1⟩
private def board329 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000a0000160000290000d00100a00001400012, 1⟩
private def board330 : PackedBoard := ⟨13, 0x80000500000a0000140000288000500000a0000140000290004500000a00001400012, 1⟩
private def board331 : PackedBoard := ⟨13, 0x80000500000a0000140000288000500000a0000140000290004500000a00001400012, 129⟩
private def board332 : PackedBoard := ⟨13, 0x80400500000a0000140000288000500000a0000140000290004500100a00001400012, 129⟩
private def board333 : PackedBoard := ⟨13, 0x80400500000a0000140000288000500000a2000140000290004500100a00011400012, 129⟩
private def board334 : PackedBoard := ⟨13, 0x80800500000a0000140000288000500000a0000140000290044500000a00001400012, 129⟩
private def board335 : PackedBoard := ⟨13, 0x80c00500000a0000140000288000500000a0000140000290044500100a00001400012, 129⟩
private def board336 : PackedBoard := ⟨13, 0x84000500000a0000140000288000500010a0000140000290004500000a00001400012, 129⟩
private def board337 : PackedBoard := ⟨13, 0xc0000500001a0000140000288000500000a0000140000290004500000a00001400012, 129⟩
private def board338 : PackedBoard := ⟨13, 0x80000500000a0000140000288000508000a0000140000290004500000a00021400012, 1⟩
private def board339 : PackedBoard := ⟨13, 0x80800500000a0000140000288000508000a0000140000290044500000a00021400012, 1⟩
private def board340 : PackedBoard := ⟨13, 0x84000500000a0000140000288000508010a0000140000290004500000a00021400012, 1⟩
private def board341 : PackedBoard := ⟨13, 0x84000500000a0000140000288000508010a0000140000290004500000a00021400012, 5⟩
private def board342 : PackedBoard := ⟨13, 0x88000500000a0000140000288004508000a0000140000290004500000a00021400012, 1⟩
private def board343 : PackedBoard := ⟨13, 0x90000500000a0000140001288000508000a0000140000290004500000a00021400012, 1⟩
private def board344 : PackedBoard := ⟨13, 0xc0000500001a0000140000288000508000a0000140000290004500000a00021400012, 1⟩
private def board345 : PackedBoard := ⟨13, 0x80000500000a0000160000288000d00000a0000140000290004500000a00001400012, 1⟩
private def board346 : PackedBoard := ⟨13, 0x80000500000a0000160000288000d00000a0000140000290004500000a00001400012, 65⟩
private def board347 : PackedBoard := ⟨13, 0x80800500000a0000160000288000d00000a0000140000290044500000a00001400012, 65⟩
private def board348 : PackedBoard := ⟨13, 0x90000500000a0000160001288000d00000a0000140000290004500000a00001400012, 65⟩
private def board349 : PackedBoard := ⟨13, 0xc0000500001a0000160000288000d00000a0000140000290004500000a00001400012, 65⟩
private def board350 : PackedBoard := ⟨13, 0x84000500000a0000160000288000d00010a0000140000290004500000a00001400012, 1⟩
private def board351 : PackedBoard := ⟨13, 0x80000520000a0000140000288002500000a0000140000290004500000a00001400012, 1⟩
private def board352 : PackedBoard := ⟨13, 0x80000520000a0000140000288002500000a0000140000290004500000a00001400012, 1025⟩
private def board353 : PackedBoard := ⟨13, 0x80800520000a0000140000288002500000a0000140000290044500000a00001400012, 1025⟩
private def board354 : PackedBoard := ⟨13, 0x88000520000a0000140000288006500000a0000140000290004500000a00001400012, 1025⟩
private def board355 : PackedBoard := ⟨13, 0x80000520000a2000140000288002500000a0001140000290004500000a00001400012, 1⟩
private def board356 : PackedBoard := ⟨13, 0xc0000520001a0000140000288002500000a0000140000290004500000a00001400012, 1⟩
private def board357 : PackedBoard := ⟨13, 0x88000500000a0000140000288004500000a0000140000290004500000a00001400012, 1⟩
private def board358 : PackedBoard := ⟨13, 0x88000500000a0000140000288004500000a0000140000290004500000a00001400012, 5⟩
private def board359 : PackedBoard := ⟨13, 0x88000508000a0000140000288004500000a0002140000290004500000a00001400012, 5⟩
private def board360 : PackedBoard := ⟨13, 0x80000500000a0000142000280000500000a0000140000290008500000a00001400012, 1⟩
private def board361 : PackedBoard := ⟨13, 0x80000500000a0000142000280000500000a0000140000290008500000a00001400012, 257⟩
private def board362 : PackedBoard := ⟨13, 0x80400500000a0000142000280000500000a0000140000290008500100a00001400012, 257⟩
private def board363 : PackedBoard := ⟨13, 0x80800500000a0000142000280000500000a0000140000290048500000a00001400012, 257⟩
private def board364 : PackedBoard := ⟨13, 0x80800500000a0200142000280000500000a0000140000290048500000a00101400012, 257⟩
private def board365 : PackedBoard := ⟨13, 0x88000500000a0000142000280004500000a0000140000290008500000a00001400012, 257⟩
private def board366 : PackedBoard := ⟨13, 0x88000500000a4000142000280004500004a0000140000290008500000a00001400012, 257⟩
private def board367 : PackedBoard := ⟨13, 0xc0000500001a0000142000280000500000a0000140000290008500000a00001400012, 257⟩
private def board368 : PackedBoard := ⟨13, 0x80000500000a0000142000288000500000a000014000029000c500000a00001400012, 1⟩
private def board369 : PackedBoard := ⟨13, 0x80000500000a00001420002c0000500001a0000140000290008500000a00001400012, 1⟩
private def board370 : PackedBoard := ⟨13, 0x90000500000a0000142001280000500000a0000140000290008500000a00001400012, 1⟩
private def board371 : PackedBoard := ⟨13, 0x90000500000a0000142001280000508000a0000140000290008500000a00021400012, 1⟩
private def board372 : PackedBoard := ⟨13, 0x90000500000a0000142001280000508000a0000140000290008500000a00021400012, 5⟩
private def board373 : PackedBoard := ⟨13, 0x80000502000a0000140000280000500000a0000140000290020500000a00001400012, 1⟩
private def board374 : PackedBoard := ⟨13, 0x80000502000a0000140000280000500000a0000140000290020500000a00001400012, 1025⟩
private def board375 : PackedBoard := ⟨13, 0x80200502000a0000140000280000500000a0000140000290020500000a00401400012, 1025⟩
private def board376 : PackedBoard := ⟨13, 0x80800502000a0000140000280000500000a0000140000290060500000a00001400012, 1025⟩
private def board377 : PackedBoard := ⟨13, 0x84000502000a0000140000280000500010a0000140000290020500000a00001400012, 1025⟩
private def board378 : PackedBoard := ⟨13, 0x88000502000a0000140000280004500000a0000140000290020500000a00001400012, 1025⟩
private def board379 : PackedBoard := ⟨13, 0x80000502000a0200140000280000500000a0000140000290020500000a00101400012, 1⟩
private def board380 : PackedBoard := ⟨13, 0x80800502000a0200140000280000500000a0000140000290060500000a00101400012, 1⟩
private def board381 : PackedBoard := ⟨13, 0x88000502000a0200140000280004500000a0000140000290020500000a00101400012, 1⟩
private def board382 : PackedBoard := ⟨13, 0xc0000502001a0200140000280000500000a0000140000290020500000a00101400012, 1⟩
private def board383 : PackedBoard := ⟨13, 0x80000502000a4000140000280000500004a0000140000290020500000a00001400012, 1⟩
private def board384 : PackedBoard := ⟨13, 0x80000502000a4000140000280000500004a0000140000290020500000a00001400012, 129⟩
private def board385 : PackedBoard := ⟨13, 0x80800502000a4000140000280000500004a0000140000290060500000a00001400012, 129⟩
private def board386 : PackedBoard := ⟨13, 0xc0000502001a4000140000280000500004a0000140000290020500000a00001400012, 129⟩
private def board387 : PackedBoard := ⟨13, 0x80000502000a4000140000280000510004a0000140000290020500008a00001400012, 1⟩
private def board388 : PackedBoard := ⟨13, 0x88000502000a4000140000280004500004a0000140000290020500000a00001400012, 1⟩
private def board389 : PackedBoard := ⟨13, 0xc0000502001a0000140000280000500000a0000140000290020500000a00001400012, 1⟩
private def board390 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a0000140000290040500000a00001400012, 1⟩
private def board391 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a0000140000290040500000a00001400012, 5⟩
private def board392 : PackedBoard := ⟨13, 0x80800500000a0000140000280000580000a0000340000290040500000a00001400012, 5⟩
private def board393 : PackedBoard := ⟨13, 0x80800500000a0000148000280000500000a0000940000290040500000a00001400012, 5⟩
private def board394 : PackedBoard := ⟨13, 0x80800500000a2000140000280000500000a0001140000290040500000a00001400012, 5⟩
private def board395 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a4000140000290040500004a00001400012, 1⟩
private def board396 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a6000140000290040500004a00011400012, 1⟩
private def board397 : PackedBoard := ⟨13, 0x80800500000a0200140000280000500000a4000140000290040500004a00101400012, 1⟩
private def board398 : PackedBoard := ⟨13, 0x80800500000a0200140000280000500000a4000140000290040500004a00101400012, 33⟩
private def board399 : PackedBoard := ⟨13, 0x80c00500000a0000140000280000500000a0000140000290040500100a00001400012, 1⟩
private def board400 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000290000500000a00001400032, 0⟩
private def board401 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000290000500000a00001400032, 2⟩
private def board402 : PackedBoard := ⟨13, 0x80000500800a0000140000280000500000a0000144000290000500000a00201400032, 0⟩
private def board403 : PackedBoard := ⟨13, 0x80000500800a0000140000280000500000a0000144000290000500000a00201400032, 8⟩
private def board404 : PackedBoard := ⟨13, 0x80800500800a0000140000280000500000a0000144000290040500000a00201400032, 0⟩
private def board405 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000144000290000500000a00401400032, 0⟩
private def board406 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000140000290000500000a00001400112, 0⟩
private def board407 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000140000290000500000a00001400112, 8⟩
private def board408 : PackedBoard := ⟨13, 0x80000500000a0000142000281000500000a0000140000290008500000a00001400112, 0⟩
private def board409 : PackedBoard := ⟨13, 0x80000500000a0000142000281000500000a0000140000290008500000a00001400112, 4⟩
private def board410 : PackedBoard := ⟨13, 0x80000500000a0000142000281000500000a0000140000290008500000a00001400112, 132⟩
private def board411 : PackedBoard := ⟨13, 0x81000500000a0000142000281000500000a0000140010290008500000a00001400112, 132⟩
private def board412 : PackedBoard := ⟨13, 0xc0000500001a0000142000281000500000a0000140000290008500000a00001400112, 132⟩
private def board413 : PackedBoard := ⟨13, 0x80000500000a0000162000281000d00000a0000140000290008500000a00001400112, 4⟩
private def board414 : PackedBoard := ⟨13, 0x80000500000a0000162000281000d00000a0000140000290008500000a00001400112, 68⟩
private def board415 : PackedBoard := ⟨13, 0xc0000500001a0000162000281000d00000a0000140000290008500000a00001400112, 68⟩
private def board416 : PackedBoard := ⟨13, 0x88000500000a0000142000281004500000a0000140000290008500000a00001400112, 4⟩
private def board417 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000290000500000a00001400212, 0⟩
private def board418 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000290000500000a00001400212, 8⟩
private def board419 : PackedBoard := ⟨13, 0x80000500000a0000140400288000500000a0000140000290004500000a00001400212, 0⟩
private def board420 : PackedBoard := ⟨13, 0x80000502000a0000140400280000500000a0000140000290020500000a00001400212, 0⟩
private def board421 : PackedBoard := ⟨13, 0x80000502000a0000140400280000500000a0000140000290020500000a00001400212, 256⟩
private def board422 : PackedBoard := ⟨13, 0x80000502000a0000140400280000500000a0000140000290020500000a00001400212, 1280⟩
private def board423 : PackedBoard := ⟨13, 0x80100502000a0000140400280000500000a0000140000290020500000a00001401212, 1280⟩
private def board424 : PackedBoard := ⟨13, 0x80200502000a0000140400280000500000a0000140000290020500000a00401400212, 1280⟩
private def board425 : PackedBoard := ⟨13, 0x80000502000a4000140400280000500004a0000140000290020500000a00001400212, 256⟩
private def board426 : PackedBoard := ⟨13, 0x80000502000a0000140400288000500000a0000140000290024500000a00001400212, 0⟩
private def board427 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000290000500000a00001400812, 0⟩
private def board428 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000290000500000a00001400812, 8⟩
private def board429 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000160000290000d00000a00001400812, 0⟩
private def board430 : PackedBoard := ⟨13, 0x80000500400a0000142000280000500000a0000140000290008500000a00001400812, 0⟩
private def board431 : PackedBoard := ⟨13, 0x80800500400a0000140000280000500000a0000140000290040500000a00001400812, 0⟩
private def board432 : PackedBoard := ⟨13, 0x80800500400a0000140000280000500000a0000140000290040500000a00001400812, 4⟩
private def board433 : PackedBoard := ⟨13, 0x80c00500400a0000140000280000500000a0000140000290040500100a00001400812, 0⟩
private def board434 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000290000500000a00001401012, 0⟩
private def board435 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000290000500000a00001401012, 2⟩
private def board436 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a2000140000290000500000a00011401012, 0⟩
private def board437 : PackedBoard := ⟨13, 0x80300500000a0000140000280000500000a0000140000290000500000a00401401012, 0⟩
private def board438 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000280000500000a00001400022, 0⟩
private def board439 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000280000500000a00001400022, 1⟩
private def board440 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000280000500000a00001400022, 17⟩
private def board441 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a0000144000280000500000a00401400022, 17⟩
private def board442 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a4000144000280000500004a00401400022, 17⟩
private def board443 : PackedBoard := ⟨13, 0x80200500000a0000140000284000500000a0000144000280000500010a00401400022, 17⟩
private def board444 : PackedBoard := ⟨13, 0x80200520000a0000140000284002500000a0000144000280000500010a00401400022, 17⟩
private def board445 : PackedBoard := ⟨13, 0x80200500000a0400140000280000500000a0000144000280000500040a00401400022, 17⟩
private def board446 : PackedBoard := ⟨13, 0x80200500000a4400140000280000500004a0000144000280000500040a00401400022, 17⟩
private def board447 : PackedBoard := ⟨13, 0x80600500000a0000140000280000500000a0000144000280000500100a00401400022, 17⟩
private def board448 : PackedBoard := ⟨13, 0x80600500000a0000142000280000500000a0000144000280008500100a00401400022, 17⟩
private def board449 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000a0000144000280000500100a00001400022, 17⟩
private def board450 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000a0000144000280000580100a00003400022, 17⟩
private def board451 : PackedBoard := ⟨13, 0x80400500000a0000140800280000500000a0000144000280000500100a00081400022, 17⟩
private def board452 : PackedBoard := ⟨13, 0x80600500000a0000140000280000500000a0000144000280000500100a00401400022, 17⟩
private def board453 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a0000144000280040500000a00001400022, 17⟩
private def board454 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010a0000144000280000500000a00001400022, 17⟩
private def board455 : PackedBoard := ⟨13, 0x84000500000a0000140000280000508010a0000144000280000500000a00021400022, 17⟩
private def board456 : PackedBoard := ⟨13, 0x84000500000a0000140000280000510010a0000144000280000500008a00001400022, 17⟩
private def board457 : PackedBoard := ⟨13, 0x84000500000a0000140000280000520010a0000144000280002500000a00001400022, 17⟩
private def board458 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010a0000144000280000500000a00001400022, 17⟩
private def board459 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010a0000144000280000500000a00001400022, 17⟩
private def board460 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010a0000144000280000500000a00001400022, 17⟩
private def board461 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a0000144000280000500000a00001400022, 17⟩
private def board462 : PackedBoard := ⟨13, 0x88000500000a0000140000284004500000a0000144000280000500010a00001400022, 17⟩
private def board463 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001a0000144000280000500000a00001400022, 17⟩
private def board464 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000a0000144000280000500000a00001400022, 17⟩
private def board465 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000a0000144000280000500000a00001400022, 17⟩
private def board466 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a0000144000280000500000a00001400022, 17⟩
private def board467 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a0000144000280000500000a00001400022, 17⟩
private def board468 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a00001440002c0000500001a00001400022, 1⟩
private def board469 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000b0000144000680000500000a00001400022, 1⟩
private def board470 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000b0000144000680000500000a00001400022, 9⟩
private def board471 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000b0000144000680000500000a00401400022, 9⟩
private def board472 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000b0000144000680000500100a00001400022, 9⟩
private def board473 : PackedBoard := ⟨13, 0x84000500000a0000140000280000500010b0000144000680000500000a00001400022, 9⟩
private def board474 : PackedBoard := ⟨13, 0x84000500000a0000140000280000508010b0000144000680000500000a00021400022, 9⟩
private def board475 : PackedBoard := ⟨13, 0x84000500000a0000140000280000510010b0000144000680000500008a00001400022, 9⟩
private def board476 : PackedBoard := ⟨13, 0x84000500000a0000160000280000d00010b0000144000680000500000a00001400022, 9⟩
private def board477 : PackedBoard := ⟨13, 0x8c000500000a0000140000280004500010b0000144000680000500000a00001400022, 9⟩
private def board478 : PackedBoard := ⟨13, 0x8c000500000b0000140000680004500010b0000144000680000500000a00001400022, 9⟩
private def board479 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000b0000144000680000500000a00001400022, 9⟩
private def board480 : PackedBoard := ⟨13, 0x88000500000a00001400002c0004500001b0000144000680000500000a00001400022, 9⟩
private def board481 : PackedBoard := ⟨13, 0x88000500000b0000140000680004500000b0000144000680000500000a00001400022, 9⟩
private def board482 : PackedBoard := ⟨13, 0x98000500000a0000140001280004500000b0000144000680000500000a00001400022, 9⟩
private def board483 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000b0000144000680000500000a00001400022, 9⟩
private def board484 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000b0000144000680000500000a00001400022, 9⟩
private def board485 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000b0000144000680000580000a00003400022, 1⟩
private def board486 : PackedBoard := ⟨13, 0x80000500000a0000142000280000500000b0000144000680008500000a00001400022, 1⟩
private def board487 : PackedBoard := ⟨13, 0x80000500000a0000142000280000500000b0000144000680008500000a00001400022, 257⟩
private def board488 : PackedBoard := ⟨13, 0x80200500000a0000142000280000500000b0000144000680008500000a00401400022, 257⟩
private def board489 : PackedBoard := ⟨13, 0x80400500000a0000142000280000500000b0000144000680008500100a00001400022, 257⟩
private def board490 : PackedBoard := ⟨13, 0x80800500000a0000142000280000500000b0000144000680048500000a00001400022, 257⟩
private def board491 : PackedBoard := ⟨13, 0xc0000500001a0000142000280000500000b0000144000680008500000a00001400022, 257⟩
private def board492 : PackedBoard := ⟨13, 0x90000500000a0000142001280000500000b0000144000680008500000a00001400022, 1⟩
private def board493 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000b0000144000680040500000a00001400022, 1⟩
private def board494 : PackedBoard := ⟨13, 0x80000500000a0000140000290000500000a0000144001280000500000a00001400022, 1⟩
private def board495 : PackedBoard := ⟨13, 0x80000500000a0000140000290000500000a0000144001280000500000a00001400022, 129⟩
private def board496 : PackedBoard := ⟨13, 0x80200500000a0000140000290000500000a0000144001280000500000a00401400022, 129⟩
private def board497 : PackedBoard := ⟨13, 0x80800500000a0000140000290000500000a0000144001280040500000a00001400022, 129⟩
private def board498 : PackedBoard := ⟨13, 0x81000500000a0000140000290000500000a0000144011280000500000a00001400022, 129⟩
private def board499 : PackedBoard := ⟨13, 0xc0000500001a0000140000290000500000a0000144001280000500000a00001400022, 129⟩
private def board500 : PackedBoard := ⟨13, 0x80000500000a0000140000290000508000a0000144001280000500000a00021400022, 1⟩
private def board501 : PackedBoard := ⟨13, 0x80000500000a0000140000290000510000a0000144001280000500008a00001400022, 1⟩
private def board502 : PackedBoard := ⟨13, 0x80000500000a0000140000290000518000a0000144001280000500008a00021400022, 1⟩
private def board503 : PackedBoard := ⟨13, 0x80000500000a0000160000290000d00000a0000144001280000500000a00001400022, 1⟩
private def board504 : PackedBoard := ⟨13, 0x80000500000a0000160000290000d00000a0000144001280000500000a00001400022, 65⟩
private def board505 : PackedBoard := ⟨13, 0x80200500000a0000160000290000d00000a0000144001280000500000a00401400022, 65⟩
private def board506 : PackedBoard := ⟨13, 0x90000500000a0000160001290000d00000a0000144001280000500000a00001400022, 65⟩
private def board507 : PackedBoard := ⟨13, 0xc0000500001a0000160000290000d00000a0000144001280000500000a00001400022, 65⟩
private def board508 : PackedBoard := ⟨13, 0x88000500000a0000140000290004500000a0000144001280000500000a00001400022, 1⟩
private def board509 : PackedBoard := ⟨13, 0x88000500000a0000140000290004500000a0000144001280000500000a00001400022, 65⟩
private def board510 : PackedBoard := ⟨13, 0x80000500000a0000144000280000500000a0000144002280000500000a00001400022, 1⟩
private def board511 : PackedBoard := ⟨13, 0x80000500000a0000144000280000500000a0000144002280000500000a00001400022, 257⟩
private def board512 : PackedBoard := ⟨13, 0x80400500000a0000144000280000500000a0000144002280000500100a00001400022, 257⟩
private def board513 : PackedBoard := ⟨13, 0x80800500000a0000144000280000500000a0000144002280040500000a00001400022, 257⟩
private def board514 : PackedBoard := ⟨13, 0x80800500000a0000144000280000500000a00001440022c0040500001a00001400022, 257⟩
private def board515 : PackedBoard := ⟨13, 0x80800500000a0000144000280000500000a4000144002280040500004a00001400022, 257⟩
private def board516 : PackedBoard := ⟨13, 0x80800500000a0400144000280000500000a0000144002280040500040a00001400022, 257⟩
private def board517 : PackedBoard := ⟨13, 0x80c00500000a0000144000280000500000a0000144002280040500100a00001400022, 257⟩
private def board518 : PackedBoard := ⟨13, 0x81000500000a0000144000280000500000a0000144012280000500000a00001400022, 257⟩
private def board519 : PackedBoard := ⟨13, 0x84000500000a0000144000280000500010a0000144002280000500000a00001400022, 257⟩
private def board520 : PackedBoard := ⟨13, 0x84000500000a0000144000280000508010a0000144002280000500000a00021400022, 257⟩
private def board521 : PackedBoard := ⟨13, 0xc0000500001a0000144000280000500000a0000144002280000500000a00001400022, 257⟩
private def board522 : PackedBoard := ⟨13, 0x80000500000a0000144000284000500000a0000144002280000500010a00001400022, 1⟩
private def board523 : PackedBoard := ⟨13, 0x80000500800a0000144000284000500000a0000144002280000500010a00201400022, 1⟩
private def board524 : PackedBoard := ⟨13, 0x80000500000a0000144000290000500000a0000144003280000500000a00001400022, 1⟩
private def board525 : PackedBoard := ⟨13, 0x80000500000a00001440002c0000500001a0000144002280000500000a00001400022, 1⟩
private def board526 : PackedBoard := ⟨13, 0x80000500000b0000144000680000500000a0000144002280000500000a00001400022, 1⟩
private def board527 : PackedBoard := ⟨13, 0x80000500000b0000144000680000500000a0000144002280000500000a00001400022, 129⟩
private def board528 : PackedBoard := ⟨13, 0x80800500000b0000144000680000500000a0000144002280040500000a00001400022, 129⟩
private def board529 : PackedBoard := ⟨13, 0xc0000500001b0000144000680000500000a0000144002280000500000a00001400022, 129⟩
private def board530 : PackedBoard := ⟨13, 0x80000500000b0000144000680000520000a0000144002280002500000a00001400022, 1⟩
private def board531 : PackedBoard := ⟨13, 0x80000500000b0000144000680000520000a0000144002280002500000a00001400022, 5⟩
private def board532 : PackedBoard := ⟨13, 0xc0000500001b0000144000680000520000a0000144002280002500000a00001400022, 5⟩
private def board533 : PackedBoard := ⟨13, 0x90000500000a0000144001280000500000a0000144002280000500000a00001400022, 1⟩
private def board534 : PackedBoard := ⟨13, 0x80000500000a1000140000280000500000a0000144004280000500000a00001400022, 1⟩
private def board535 : PackedBoard := ⟨13, 0x80000500000a1000140000280000500000a0000144004280000500000a00001400022, 513⟩
private def board536 : PackedBoard := ⟨13, 0x80200500000a1000140000280000500000a0000144004280000500000a00401400022, 513⟩
private def board537 : PackedBoard := ⟨13, 0x80200500000a1000140000280000500000a00001440042c0000500001a00401400022, 513⟩
private def board538 : PackedBoard := ⟨13, 0x80800500000a1000140000280000500000a0000144004280040500000a00001400022, 513⟩
private def board539 : PackedBoard := ⟨13, 0x84000500000a1000140000280000500010a0000144004280000500000a00001400022, 513⟩
private def board540 : PackedBoard := ⟨13, 0x88000500000a1000140000280004500000a0000144004280000500000a00001400022, 513⟩
private def board541 : PackedBoard := ⟨13, 0x80000500000a1000140800280000500000a0000144004280000500000a00081400022, 1⟩
private def board542 : PackedBoard := ⟨13, 0x80800500000a1000140800280000500000a0000144004280040500000a00081400022, 1⟩
private def board543 : PackedBoard := ⟨13, 0x88000500000a1000140800280004500000a0000144004280000500000a00081400022, 1⟩
private def board544 : PackedBoard := ⟨13, 0x88000500000a1000140800280004500000a0000144004280000500000a00081400022, 5⟩
private def board545 : PackedBoard := ⟨13, 0xc0000500001a1000140800280000500000a0000144004280000500000a00081400022, 1⟩
private def board546 : PackedBoard := ⟨13, 0x80000500000a1000144000280000500000a0000144006280000500000a00001400022, 1⟩
private def board547 : PackedBoard := ⟨13, 0x80000500000a1000160000280000d00000a0000144004280000500000a00001400022, 1⟩
private def board548 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a0000144010280000500000a00001400022, 1⟩
private def board549 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a0000144010280000500000a00001400022, 1025⟩
private def board550 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a4000144010280000500004a00001400022, 1025⟩
private def board551 : PackedBoard := ⟨13, 0x81000510000a0000140000280000500008a0000144010280000500000a00001400022, 1025⟩
private def board552 : PackedBoard := ⟨13, 0x81000500000a4000140000280000500004a0000144010280000500000a00001400022, 1⟩
private def board553 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000280000500000b00001400026, 0⟩
private def board554 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a0000144000290000500000a00001400032, 0⟩
private def board555 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000144000280000500000a00001400062, 0⟩
private def board556 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000144000280000500000a00001400062, 2⟩
private def board557 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000144000280000580000a00003400062, 0⟩
private def board558 : PackedBoard := ⟨13, 0x80000500000a0000140800280000500000a1000144000280000500000a00081400062, 0⟩
private def board559 : PackedBoard := ⟨13, 0x80000500000a0000140800280000500000a1000144000280000500000a00081400062, 16⟩
private def board560 : PackedBoard := ⟨13, 0x80000500000a0000144800280000500000a1000144002280000500000a00081400062, 0⟩
private def board561 : PackedBoard := ⟨13, 0x90000500000a0000144801280000500000a1000144002280000500000a00081400062, 0⟩
private def board562 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a1000144000280000500000a00401400062, 0⟩
private def board563 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000144000280000500000a00001400122, 0⟩
private def board564 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000144000280000500000a00001400122, 16⟩
private def board565 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000144000290000500000a00001400132, 0⟩
private def board566 : PackedBoard := ⟨13, 0x80000500000a0000144000281000500000a0000144002280000500000a00001400122, 0⟩
private def board567 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000144000280000500000a00001400222, 0⟩
private def board568 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000144000280000500000a00001400222, 16⟩
private def board569 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000144000290000500000a00001400232, 0⟩
private def board570 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a00001440002c0000500001a00001400222, 0⟩
private def board571 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000b0000144000680000500000a00001400222, 0⟩
private def board572 : PackedBoard := ⟨13, 0x80000500000a0000140400290000500000a0000144001280000500000a00001400222, 0⟩
private def board573 : PackedBoard := ⟨13, 0x80000500000a1000140400280000500000a0000144004280000500000a00001400222, 0⟩
private def board574 : PackedBoard := ⟨13, 0x80000500000a1000140400280000500000a0000144004280000500000a00001400222, 8⟩
private def board575 : PackedBoard := ⟨13, 0x80000500000a1000140400280000500000a0000144004280000500000a00001400222, 264⟩
private def board576 : PackedBoard := ⟨13, 0x80200500000a1000140400280000500000a0000144004280000500000a00401400222, 264⟩
private def board577 : PackedBoard := ⟨13, 0x84000500000a1000140400280000500010a0000144004280000500000a00001400222, 264⟩
private def board578 : PackedBoard := ⟨13, 0xc0000500001a1000140400280000500000a0000144004280000500000a00001400222, 264⟩
private def board579 : PackedBoard := ⟨13, 0x80000500000a10001404002c0000500001a0000144004280000500000a00001400222, 8⟩
private def board580 : PackedBoard := ⟨13, 0x80000500000a1000140400280000500000a0000144004280000580000a00003400222, 0⟩
private def board581 : PackedBoard := ⟨13, 0x81000500000a0000140400280000500000a0000144010280000500000a00001400222, 0⟩
private def board582 : PackedBoard := ⟨13, 0x81000500000a0000140400280000500000a0000144010280000500000a00001400222, 4⟩
private def board583 : PackedBoard := ⟨13, 0x81000500000a0000142400280000500000a0000144010280008500000a00001400222, 4⟩
private def board584 : PackedBoard := ⟨13, 0x81000500000a0000140400280000500000a4000144010280000500004a00001400222, 0⟩
private def board585 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000144000280000500000a00001400422, 0⟩
private def board586 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000144000280000500000a00001400422, 16⟩
private def board587 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a00001440002c0000500001a00001400422, 0⟩
private def board588 : PackedBoard := ⟨13, 0x80000500000a0100144000280000500000a0000144002280000500000a00001400422, 0⟩
private def board589 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000144000280000500000a00001401022, 0⟩
private def board590 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000144000280000500000a00001401022, 256⟩
private def board591 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000144000280000500000a00001401022, 1280⟩
private def board592 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a4000144000280000500004a00001401022, 1280⟩
private def board593 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000b0000144000680000500000a00001401022, 1280⟩
private def board594 : PackedBoard := ⟨13, 0x80100510000a0000140000280000500008a0000144000280000500000a00001401022, 1280⟩
private def board595 : PackedBoard := ⟨13, 0x80100500000a2000140000280000500000a0001144000280000500000a00001401022, 256⟩
private def board596 : PackedBoard := ⟨13, 0x80100500000a4000140000280000500004a0000144000280000500000a00001401022, 256⟩
private def board597 : PackedBoard := ⟨13, 0x80100500000a0000140000281000500000a0000144000280000500000a00001401122, 0⟩
private def board598 : PackedBoard := ⟨13, 0x90100500000a0000140001280000500000a0000144000280000500000a00001401022, 0⟩
private def board599 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000140000280000500000a00001400042, 0⟩
private def board600 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000140000280000500000a00001400042, 1⟩
private def board601 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000140000280000500000a00001400042, 33⟩
private def board602 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a1000140000280000500000a00401400042, 33⟩
private def board603 : PackedBoard := ⟨13, 0x80200500000a0000140000280000500000a10001400002c0000500001a00401400042, 33⟩
private def board604 : PackedBoard := ⟨13, 0x80200500000a0000140000284000500000a1000140000280000500010a00401400042, 33⟩
private def board605 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000a1000140000280000500100a00001400042, 33⟩
private def board606 : PackedBoard := ⟨13, 0x80400500000a0000140000280000500000a1000140000280000580100a00003400042, 33⟩
private def board607 : PackedBoard := ⟨13, 0x80400500000a0000140000288000500000a1000140000280004500100a00001400042, 33⟩
private def board608 : PackedBoard := ⟨13, 0x80800500000a0000140000280000500000a1000140000280040500000a00001400042, 33⟩
private def board609 : PackedBoard := ⟨13, 0x81000500000a0000140000280000500000a1000140010280000500000a00001400042, 33⟩
private def board610 : PackedBoard := ⟨13, 0x88000500000a0000140000280004500000a1000140000280000500000a00001400042, 33⟩
private def board611 : PackedBoard := ⟨13, 0x90000500000a0000140001280000500000a1000140000280000500000a00001400042, 33⟩
private def board612 : PackedBoard := ⟨13, 0xc0000500001a0000140000280000500000a1000140000280000500000a00001400042, 33⟩
private def board613 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000160000280000d00000a00001400042, 1⟩
private def board614 : PackedBoard := ⟨13, 0x80000500000a0000148000280000500000a1000940000280000500000a00001400042, 1⟩
private def board615 : PackedBoard := ⟨13, 0x80000500000a0000148000280000500000a1000940000280000500000a00001400042, 257⟩
private def board616 : PackedBoard := ⟨13, 0x80800500000a0000148000280000500000a1000940000280040500000a00001400042, 257⟩
private def board617 : PackedBoard := ⟨13, 0x81000500000a0000148000280000500000a1000940010280000500000a00001400042, 257⟩
private def board618 : PackedBoard := ⟨13, 0x88000500000a0000148000280004500000a1000940000280000500000a00001400042, 257⟩
private def board619 : PackedBoard := ⟨13, 0xc0000500001a0000148000280000500000a1000940000280000500000a00001400042, 257⟩
private def board620 : PackedBoard := ⟨13, 0x80000500000a0000148000284000500000a1000940000280000500010a00001400042, 1⟩
private def board621 : PackedBoard := ⟨13, 0x80000500000b0000148000680000500000a1000940000280000500000a00001400042, 1⟩
private def board622 : PackedBoard := ⟨13, 0xc0000500001b0000148000680000500000a1000940000280000500000a00001400042, 1⟩
private def board623 : PackedBoard := ⟨13, 0x80000500000a2000140000280000500000a1001140000280000500000a00001400042, 1⟩
private def board624 : PackedBoard := ⟨13, 0x80000500000a2000140000280000500000a1001140000280000500000a00001400042, 513⟩
private def board625 : PackedBoard := ⟨13, 0x80800500000a2000140000280000500000a1001140000280040500000a00001400042, 513⟩
private def board626 : PackedBoard := ⟨13, 0x81000500000a2000140000280000500000a1001140010280000500000a00001400042, 513⟩
private def board627 : PackedBoard := ⟨13, 0x88000500000a2000140000280004500000a1001140000280000500000a00001400042, 513⟩
private def board628 : PackedBoard := ⟨13, 0x90000500000a2000140001280000500000a1001140000280000500000a00001400042, 513⟩
private def board629 : PackedBoard := ⟨13, 0x80000500000a2000140800280000500000a1001140000280000500000a00081400042, 1⟩
private def board630 : PackedBoard := ⟨13, 0x80000500000a2000148000280000500000a1001940000280000500000a00001400042, 1⟩
private def board631 : PackedBoard := ⟨13, 0x80000500000a2000160000280000d00000a1001140000280000500000a00001400042, 1⟩
private def board632 : PackedBoard := ⟨13, 0x80000580000a2000340000280000500000a1001140000280000500000a00001400042, 1⟩
private def board633 : PackedBoard := ⟨13, 0x80000580000a2000340000280000500000a1001140000280000500000a00001400042, 257⟩
private def board634 : PackedBoard := ⟨13, 0x80800580000a2000340000280000500000a1001140000280040500000a00001400042, 257⟩
private def board635 : PackedBoard := ⟨13, 0x88000580000a2000340000280004500000a1001140000280000500000a00001400042, 257⟩
private def board636 : PackedBoard := ⟨13, 0x80000580000a2000340000288000500000a1001140000280004500000a00001400042, 1⟩
private def board637 : PackedBoard := ⟨13, 0x80000508000a0000140000280000500000a1002140000280000500000a00001400042, 1⟩
private def board638 : PackedBoard := ⟨13, 0x80000508000a0000140000280000500000a1002140000280000500000a00001400042, 1025⟩
private def board639 : PackedBoard := ⟨13, 0x80200508000a0000140000280000500000a1002140000280000500000a00401400042, 1025⟩
private def board640 : PackedBoard := ⟨13, 0x80400508000a0000140000280000500000a1002140000280000500100a00001400042, 1025⟩
private def board641 : PackedBoard := ⟨13, 0x88000508000a0000140000280004500000a1002140000280000500000a00001400042, 1025⟩
private def board642 : PackedBoard := ⟨13, 0x90000508000a0000140001280000500000a1002140000280000500000a00001400042, 1025⟩
private def board643 : PackedBoard := ⟨13, 0x80000508000a0200140000280000500000a1002140000280000500000a00101400042, 1⟩
private def board644 : PackedBoard := ⟨13, 0x80400508000a0200140000280000500000a1002140000280000500100a00101400042, 1⟩
private def board645 : PackedBoard := ⟨13, 0x88000508000a0200140000280004500000a1002140000280000500000a00101400042, 1⟩
private def board646 : PackedBoard := ⟨13, 0x80000508000a2000140000280000500000a1003140000280000500000a00001400042, 1⟩
private def board647 : PackedBoard := ⟨13, 0x80000508000b0000140000680000500000a1002140000280000500000a00001400042, 1⟩
private def board648 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000140000280000500000b00001400046, 0⟩
private def board649 : PackedBoard := ⟨13, 0x80000500000a0000140000280000500000a1000144000280000500000a00001400062, 0⟩
private def board650 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a1000140000280000500000a00001400242, 0⟩
private def board651 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a1000140000280000500000a00001400242, 256⟩
private def board652 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a1000140000280000500000a00001400242, 288⟩
private def board653 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a1000144000280000500000a00001400262, 256⟩
private def board654 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a1000160000280000d00000a00001400242, 256⟩
private def board655 : PackedBoard := ⟨13, 0x80000508000a0000140400280000500000a1002140000280000500000a00001400242, 256⟩
private def board656 : PackedBoard := ⟨13, 0x80000508000a0000140400280000500000a1002140000280000500000a00001400242, 1280⟩
private def board657 : PackedBoard := ⟨13, 0x80200508000a0000140400280000500000a1002140000280000500000a00401400242, 1280⟩
private def board658 : PackedBoard := ⟨13, 0x80400508000a0000140400280000500000a1002140000280000500100a00001400242, 1280⟩
private def board659 : PackedBoard := ⟨13, 0x80000500000a0000140400288000500000a1000140000280004500000a00001400242, 0⟩
private def board660 : PackedBoard := ⟨13, 0x80000500000b0000140400680000500000a1000140000280000500000a00001400242, 0⟩
private def board661 : PackedBoard := ⟨13, 0x80000500000b0000140400680000500000a1000140000280000500000a00001400242, 128⟩
private def board662 : PackedBoard := ⟨13, 0xc0000500001b0000140400680000500000a1000140000280000500000a00001400242, 128⟩
private def board663 : PackedBoard := ⟨13, 0x80000500000b0000140400680000510000a1000140000280000500008a00001400242, 0⟩
private def board664 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a1000140000280000500000a00001400442, 0⟩
private def board665 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a1000140000280000500000a00001400442, 32⟩
private def board666 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a1000144000280000500000a00001400462, 0⟩
private def board667 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a1000160000280000d00000a00001400442, 0⟩
private def board668 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a1000140000280000500000a00001400842, 0⟩
private def board669 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a1000140000280000500000a00001400842, 32⟩
private def board670 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a1000160000280000d00000a00001400842, 0⟩
private def board671 : PackedBoard := ⟨13, 0x80000500400a0000148000280000500000a1000940000280000500000a00001400842, 0⟩
private def board672 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000140000280000500000a00001400102, 0⟩
private def board673 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000140000280000500000a00001400102, 1⟩
private def board674 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000140000280000500000a00001400102, 129⟩
private def board675 : PackedBoard := ⟨13, 0x80200500000a0000140000281000500000a0000140000280000500000a00401400102, 129⟩
private def board676 : PackedBoard := ⟨13, 0x80800500000a0000140000281000500000a0000140000280040500000a00001400102, 129⟩
private def board677 : PackedBoard := ⟨13, 0x81800500000a0000140000281000500000a0000140010280040500000a00001400102, 129⟩
private def board678 : PackedBoard := ⟨13, 0x81000500000a0000140000281000500000a0000140010280000500000a00001400102, 129⟩
private def board679 : PackedBoard := ⟨13, 0x84000500000a0000140000281000500010a0000140000280000500000a00001400102, 129⟩
private def board680 : PackedBoard := ⟨13, 0xc0000500001a0000140000281000500000a0000140000280000500000a00001400102, 129⟩
private def board681 : PackedBoard := ⟨13, 0x80000500000a0000140000281000510000a0000140000280000500008a00001400102, 1⟩
private def board682 : PackedBoard := ⟨13, 0x80000500000a0000140000281000520000a0000140000280002500000a00001400102, 1⟩
private def board683 : PackedBoard := ⟨13, 0x80000500000a0000160000281000d00000a0000140000280000500000a00001400102, 1⟩
private def board684 : PackedBoard := ⟨13, 0x80800500000a0000160000281000d00000a0000140000280040500000a00001400102, 1⟩
private def board685 : PackedBoard := ⟨13, 0x80800500000a0000160000281000d00000a0000140000280040500000a00001400102, 5⟩
private def board686 : PackedBoard := ⟨13, 0x84000500000a0000160000281000d00010a0000140000280000500000a00001400102, 1⟩
private def board687 : PackedBoard := ⟨13, 0x88000500000a0000160000281004d00000a0000140000280000500000a00001400102, 1⟩
private def board688 : PackedBoard := ⟨13, 0xc0000500001a0000160000281000d00000a0000140000280000500000a00001400102, 1⟩
private def board689 : PackedBoard := ⟨13, 0x80000520000a0000140000281002500000a0000140000280000500000a00001400102, 1⟩
private def board690 : PackedBoard := ⟨13, 0x80000520000a0000140000281002500000a0000140000280000500000a00001400102, 1025⟩
private def board691 : PackedBoard := ⟨13, 0x80200520000a0000140000281002500000a0000140000280000500000a00401400102, 1025⟩
private def board692 : PackedBoard := ⟨13, 0x81000520000a0000140000281002500000a0000140010280000500000a00001400102, 1025⟩
private def board693 : PackedBoard := ⟨13, 0x88000520000a0000140000281006500000a0000140000280000500000a00001400102, 1025⟩
private def board694 : PackedBoard := ⟨13, 0x80000520000a0200140000281002500000a0000140000280000500000a00101400102, 1⟩
private def board695 : PackedBoard := ⟨13, 0x80000520000a2000140000281002500000a0001140000280000500000a00001400102, 1⟩
private def board696 : PackedBoard := ⟨13, 0x80000520000a2000140000281002500000a0001140000280000500000a00001400102, 17⟩
private def board697 : PackedBoard := ⟨13, 0x88000520000a2000140000281006500000a0001140000280000500000a00001400102, 17⟩
private def board698 : PackedBoard := ⟨13, 0xc0000520001a2000140000281002500000a0001140000280000500000a00001400102, 17⟩
private def board699 : PackedBoard := ⟨13, 0xc0000520001a0000140000281002500000a0000140000280000500000a00001400102, 1⟩
private def board700 : PackedBoard := ⟨13, 0x88000500000a0000140000281004500000a0000140000280000500000a00001400102, 1⟩
private def board701 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000140000290000500000a00001400112, 0⟩
private def board702 : PackedBoard := ⟨13, 0x80000500000a0000140000281000500000a0000144000280000500000a00001400122, 0⟩
private def board703 : PackedBoard := ⟨13, 0x80000500000a0000140400281000500000a0000140000280000500000a00001400302, 0⟩
private def board704 : PackedBoard := ⟨13, 0x80000500000a0000140400281000500000a0000140000280000500000a00001400302, 2⟩
private def board705 : PackedBoard := ⟨13, 0x80000500000a0000140400281000500000a0000148000280000500000a00009400302, 0⟩
private def board706 : PackedBoard := ⟨13, 0x80000500000a0000140400281000500000a2000140000280000500000a00011400302, 0⟩
private def board707 : PackedBoard := ⟨13, 0x80000500800a0000140400281000500000a0000140000280000500000a00201400302, 0⟩
private def board708 : PackedBoard := ⟨13, 0x80000500800a0000140400281000500000a0000140000280000500000a00201400302, 128⟩
private def board709 : PackedBoard := ⟨13, 0x88000500800a0000140400281004500000a0000140000280000500000a00201400302, 0⟩
private def board710 : PackedBoard := ⟨13, 0x80200500000a0000140400281000500000a0000140000280000500000a00401400302, 0⟩
private def board711 : PackedBoard := ⟨13, 0x80000500400a0000140000281000500000a0000140000280000500000a00001400902, 0⟩
private def board712 : PackedBoard := ⟨13, 0x80000500400a0000140000281000500000a0000140000280000500000a00001400902, 128⟩
private def board713 : PackedBoard := ⟨13, 0x80000500400a0000140000281000520000a0000140000280002500000a00001400902, 0⟩
private def board714 : PackedBoard := ⟨13, 0x80000500400a0000160000281000d00000a0000140000280000500000a00001400902, 0⟩
private def board715 : PackedBoard := ⟨13, 0x88000500400a0000140000281004500000a0000140000280000500000a00001400902, 0⟩
private def board716 : PackedBoard := ⟨13, 0x80100500000a0000140000281000500000a0000140000280000500000a00001401102, 0⟩
private def board717 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000280000500000a00001400202, 0⟩
private def board718 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000280000500000a00001400202, 1⟩
private def board719 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000280000500000a00001400202, 257⟩
private def board720 : PackedBoard := ⟨13, 0x80200500000a0000140400280000500000a0000140000280000500000a00401400202, 257⟩
private def board721 : PackedBoard := ⟨13, 0x80400500000a0000140400280000500000a0000140000280000500100a00001400202, 257⟩
private def board722 : PackedBoard := ⟨13, 0x81000500000a0000140400280000500000a0000140010280000500000a00001400202, 257⟩
private def board723 : PackedBoard := ⟨13, 0x84000500000a0000140400280000500010a0000140000280000500000a00001400202, 257⟩
private def board724 : PackedBoard := ⟨13, 0x88000500000a0000140400280004500000a0000140000280000500000a00001400202, 257⟩
private def board725 : PackedBoard := ⟨13, 0xc0000500001a0000140400280000500000a0000140000280000500000a00001400202, 257⟩
private def board726 : PackedBoard := ⟨13, 0x80000500000a0000140400284000500000a0000140000280000500010a00001400202, 1⟩
private def board727 : PackedBoard := ⟨13, 0x80000500000a0000140400288000500000a0000140000280004500000a00001400202, 1⟩
private def board728 : PackedBoard := ⟨13, 0x80000500000a0000140400290000500000a0000140001280000500000a00001400202, 1⟩
private def board729 : PackedBoard := ⟨13, 0x80000500000a00001404002c0000500001a0000140000280000500000a00001400202, 1⟩
private def board730 : PackedBoard := ⟨13, 0x80000500000b0000140400680000500000a0000140000280000500000a00001400202, 1⟩
private def board731 : PackedBoard := ⟨13, 0x80200500000b0000140400680000500000a0000140000280000500000a00401400202, 1⟩
private def board732 : PackedBoard := ⟨13, 0x84000500000b0000140400680000500010a0000140000280000500000a00001400202, 1⟩
private def board733 : PackedBoard := ⟨13, 0x88000500000b0000140400680004500000a0000140000280000500000a00001400202, 1⟩
private def board734 : PackedBoard := ⟨13, 0xc0000500001b0000140400680000500000a0000140000280000500000a00001400202, 1⟩
private def board735 : PackedBoard := ⟨13, 0x90000500000a0000140401280000500000a0000140000280000500000a00001400202, 1⟩
private def board736 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000280000500000b00001400206, 0⟩
private def board737 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000140000290000500000a00001400212, 0⟩
private def board738 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a0000144000280000500000a00001400222, 0⟩
private def board739 : PackedBoard := ⟨13, 0x80000500000a0000140400280000500000a1000140000280000500000a00001400242, 0⟩
private def board740 : PackedBoard := ⟨13, 0x80000500000a0000140400281000500000a0000140000280000500000a00001400302, 0⟩
private def board741 : PackedBoard := ⟨13, 0x80000500000a0100140400280000500000a0000140000280000500000a00001400602, 0⟩
private def board742 : PackedBoard := ⟨13, 0x80000500000a0100140400280000500000a0000140000280000500000a00001400602, 2⟩
private def board743 : PackedBoard := ⟨13, 0x80000500000a0100140400280000500000a0000140000280000580000a00003400602, 0⟩
private def board744 : PackedBoard := ⟨13, 0x80000500000a0100140400280000500000a2000140000280000500000a00011400602, 0⟩
private def board745 : PackedBoard := ⟨13, 0x80000500000a0100140400280000508000a0000140000280000500000a00021400602, 0⟩
private def board746 : PackedBoard := ⟨13, 0x80200500000a0100140400280000500000a0000140000280000500000a00401400602, 0⟩
private def board747 : PackedBoard := ⟨13, 0x80100500000a0000140400280000500000a0000140000280000500000a00001401202, 0⟩
private def board748 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000140000280000500000a00001400402, 0⟩
private def board749 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000140000280000500000a00001400402, 1⟩
private def board750 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000140000280000500000a00001400402, 513⟩
private def board751 : PackedBoard := ⟨13, 0x80200500000a0100140000280000500000a0000140000280000500000a00401400402, 513⟩
private def board752 : PackedBoard := ⟨13, 0x80400500000a0100140000280000500000a0000140000280000500100a00001400402, 513⟩
private def board753 : PackedBoard := ⟨13, 0x80800500000a0100140000280000500000a0000140000280040500000a00001400402, 513⟩
private def board754 : PackedBoard := ⟨13, 0x84000500000a0100140000280000500010a0000140000280000500000a00001400402, 513⟩
private def board755 : PackedBoard := ⟨13, 0x88000500000a0100140000280004500000a0000140000280000500000a00001400402, 513⟩
private def board756 : PackedBoard := ⟨13, 0x90000500000a0100140001280000500000a0000140000280000500000a00001400402, 513⟩
private def board757 : PackedBoard := ⟨13, 0x80000500000a0100142000280000500000a0000140000280008500000a00001400402, 1⟩
private def board758 : PackedBoard := ⟨13, 0x80000500000a0100144000280000500000a0000140002280000500000a00001400402, 1⟩
private def board759 : PackedBoard := ⟨13, 0x80000500000a0100160000280000d00000a0000140000280000500000a00001400402, 1⟩
private def board760 : PackedBoard := ⟨13, 0x80000580000a0100340000280000500000a0000140000280000500000a00001400402, 1⟩
private def board761 : PackedBoard := ⟨13, 0x80000580000a0100340000280000500000a0000140000280000500000a00001400402, 257⟩
private def board762 : PackedBoard := ⟨13, 0x80200580000a0100340000280000500000a0000140000280000500000a00401400402, 257⟩
private def board763 : PackedBoard := ⟨13, 0x80400580000a0100340000280000500000a0000140000280000500100a00001400402, 257⟩
private def board764 : PackedBoard := ⟨13, 0x84000580000a0100340000280000500010a0000140000280000500000a00001400402, 257⟩
private def board765 : PackedBoard := ⟨13, 0x88000580000a0100340000280004500000a0000140000280000500000a00001400402, 257⟩
private def board766 : PackedBoard := ⟨13, 0x80000580000a0100340000284000500000a0000140000280000500010a00001400402, 1⟩
private def board767 : PackedBoard := ⟨13, 0x80000580000a01003400002c0000500001a0000140000280000500000a00001400402, 1⟩
private def board768 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000140000280000500000b00001400406, 0⟩
private def board769 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a0000144000280000500000a00001400422, 0⟩
private def board770 : PackedBoard := ⟨13, 0x80000500000a0100140000280000500000a1000140000280000500000a00001400442, 0⟩
private def board771 : PackedBoard := ⟨13, 0x80000500000a0100140400280000500000a0000140000280000500000a00001400602, 0⟩
private def board772 : PackedBoard := ⟨13, 0x80000500400a0100140000280000500000a0000140000280000500000a00001400c02, 0⟩
private def board773 : PackedBoard := ⟨13, 0x80000500400a0100140000280000500000a0000140000280000500000a00001400c02, 2⟩
private def board774 : PackedBoard := ⟨13, 0x80000500400a0100140000280000500000a0000140000280000580000a00003400c02, 0⟩
private def board775 : PackedBoard := ⟨13, 0x80000500400a0100140000280000508000a0000140000280000500000a00021400c02, 0⟩
private def board776 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000280000500000a00001400802, 0⟩
private def board777 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000280000500000a00001400802, 1⟩
private def board778 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000280000500000a00001400802, 1025⟩
private def board779 : PackedBoard := ⟨13, 0x80400500400a0000140000280000500000a0000140000280000500100a00001400802, 1025⟩
private def board780 : PackedBoard := ⟨13, 0x80800500400a0000140000280000500000a0000140000280040500000a00001400802, 1025⟩
private def board781 : PackedBoard := ⟨13, 0x81000500400a0000140000280000500000a0000140010280000500000a00001400802, 1025⟩
private def board782 : PackedBoard := ⟨13, 0x84000500400a0000140000280000500010a0000140000280000500000a00001400802, 1025⟩
private def board783 : PackedBoard := ⟨13, 0x88000500400a0000140000280004500000a0000140000280000500000a00001400802, 1025⟩
private def board784 : PackedBoard := ⟨13, 0x90000500400a0000140001280000500000a0000140000280000500000a00001400802, 1025⟩
private def board785 : PackedBoard := ⟨13, 0x80000500400a0400140000280000500000a0000140000280000500040a00001400802, 1⟩
private def board786 : PackedBoard := ⟨13, 0x80000500400a1000140000280000500000a0000140004280000500000a00001400802, 1⟩
private def board787 : PackedBoard := ⟨13, 0x80000500400a4000140000280000500004a0000140000280000500000a00001400802, 1⟩
private def board788 : PackedBoard := ⟨13, 0x80000500400b0000140000680000500000a0000140000280000500000a00001400802, 1⟩
private def board789 : PackedBoard := ⟨13, 0xc0000500401a0000140000280000500000a0000140000280000500000a00001400802, 1⟩
private def board790 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000280000500000b00001400806, 0⟩
private def board791 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a0000140000290000500000a00001400812, 0⟩
private def board792 : PackedBoard := ⟨13, 0x80000500400a0000140000280000500000a1000140000280000500000a00001400842, 0⟩
private def board793 : PackedBoard := ⟨13, 0x80000500400a0000140000281000500000a0000140000280000500000a00001400902, 0⟩
private def board794 : PackedBoard := ⟨13, 0x80000500400a0100140000280000500000a0000140000280000500000a00001400c02, 0⟩
private def board795 : PackedBoard := ⟨13, 0x80100500400a0000140000280000500000a0000140000280000500000a00001401802, 0⟩
private def board796 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000280000500000a00001401002, 0⟩
private def board797 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000280000500000a00001401002, 1⟩
private def board798 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000280000580000a00003401002, 1⟩
private def board799 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000148000280000500000a00009401002, 1⟩
private def board800 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a2000140000280000500000a00011401002, 1⟩
private def board801 : PackedBoard := ⟨13, 0x80100500000a0000140800280000500000a0000140000280000500000a00081401002, 1⟩
private def board802 : PackedBoard := ⟨13, 0x80100500000a0200140000280000500000a0000140000280000500000a00101401002, 1⟩
private def board803 : PackedBoard := ⟨13, 0x80300500000a0000140000280000500000a0000140000280000500000a00401401002, 1⟩
private def board804 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000280000500000b00001401006, 0⟩
private def board805 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000140000290000500000a00001401012, 0⟩
private def board806 : PackedBoard := ⟨13, 0x80100500000a0000140000280000500000a0000144000280000500000a00001401022, 0⟩
private def board807 : PackedBoard := ⟨13, 0x80100500000a0000140000281000500000a0000140000280000500000a00001401102, 0⟩
private def board808 : PackedBoard := ⟨13, 0x80100500000a0000140400280000500000a0000140000280000500000a00001401202, 0⟩
private def board809 : PackedBoard := ⟨13, 0x80100500400a0000140000280000500000a0000140000280000500000a00001401802, 0⟩

set_option maxRecDepth 10000 in
private theorem excluded6 : Excluded 13 board6 :=
  WitnessRoutes.split 13 board6 ⟨7, by decide⟩ [[4,5,1,0,2,3,12,11,10,9,8,6,7]] [[6,8,9],[8,9,10],[6,5,1,2,3,12,11],[6,5,1,0,2,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded8 : Excluded 13 board8 :=
  WitnessRoutes.split 13 board8 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,7,8]] [[9,7,6],[7,9,10],[9,10,11],[7,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded7 : Excluded 13 board7 :=
  WitnessRoutes.split 13 board7 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10],[6,12,11],[6,5,1,0,2,3,12]] (by decide +kernel)
    [board8] (by rfl) ⟨excluded8, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded5 : Excluded 13 board5 :=
  WitnessRoutes.split 13 board5 ⟨6, by decide⟩ [[4,5,1,0,2,3,12,11,10,9,8,7,6]] [[7,8,9],[5,1,2,3,12,11,10],[5,1,0,2,3,12,11]] (by decide +kernel)
    [board6, board7] (by rfl) ⟨excluded6, ⟨excluded7, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded10 : Excluded 13 board10 :=
  copy 13 board7 board10 0x74254b618a418820 (by decide +kernel) excluded7
set_option maxRecDepth 10000 in
private theorem excluded11 : Excluded 13 board11 :=
  WitnessRoutes.split 13 board11 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,7,8]] [[7,6,5,1,0,2,3],[9,7,6],[7,9,10],[9,10,11],[7,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded13 : Excluded 13 board13 :=
  WitnessRoutes.split 13 board13 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,7,6,5,1,2,3],[8,7,6],[10,8,7],[8,10,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded12 : Excluded 13 board12 :=
  WitnessRoutes.split 13 board12 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,1,0,2,3],[7,12,6],[7,12,11],[7,6,12]] (by decide +kernel)
    [board13] (by rfl) ⟨excluded13, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded9 : Excluded 13 board9 :=
  WitnessRoutes.split 13 board9 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10],[6,12,11]] (by decide +kernel)
    [board10, board11, board12] (by rfl) ⟨excluded10, ⟨excluded11, ⟨excluded12, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded15 : Excluded 13 board15 :=
  copy 13 board12 board15 0x84a96c398a418820 (by decide +kernel) excluded12
set_option maxRecDepth 10000 in
private theorem excluded16 : Excluded 13 board16 :=
  WitnessRoutes.split 13 board16 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,7,6,5,1,2,3],[8,7,6],[10,8,7],[8,10,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded17 : Excluded 13 board17 :=
  WitnessRoutes.split 13 board17 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,5,1,2,3],[8,7,6],[8,12,7],[8,12,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded14 : Excluded 13 board14 :=
  WitnessRoutes.split 13 board14 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,1,0,2,3],[7,12,11]] (by decide +kernel)
    [board15, board16, board17] (by rfl) ⟨excluded15, ⟨excluded16, ⟨excluded17, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded19 : Excluded 13 board19 :=
  copy 13 board17 board19 0x952d88398a418820 (by decide +kernel) excluded17
set_option maxRecDepth 10000 in
private theorem excluded18 : Excluded 13 board18 :=
  WitnessRoutes.split 13 board18 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,5,1,2,3],[8,7,6],[8,12,11],[10,11,12]] (by decide +kernel)
    [board19] (by rfl) ⟨excluded19, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded21 : Excluded 13 board21 :=
  copy 13 board6 board21 0x63a12a62c6428440 (by decide +kernel) excluded6
set_option maxRecDepth 10000 in
private theorem excluded22 : Excluded 13 board22 :=
  copy 13 board11 board22 0x74254c598a418820 (by decide +kernel) excluded11
set_option maxRecDepth 10000 in
private theorem excluded23 : Excluded 13 board23 :=
  copy 13 board16 board23 0x84a98b398a418820 (by decide +kernel) excluded16
set_option maxRecDepth 10000 in
private theorem excluded20 : Excluded 13 board20 :=
  WitnessRoutes.split 13 board20 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,8],[12,10,9]] (by decide +kernel)
    [board21, board22, board23] (by rfl) ⟨excluded21, ⟨excluded22, ⟨excluded23, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded4 : Excluded 13 board4 :=
  WitnessRoutes.split 13 board4 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9]] (by decide +kernel)
    [board5, board9, board14, board18, board20] (by rfl) ⟨excluded5, ⟨excluded9, ⟨excluded14, ⟨excluded18, ⟨excluded20, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded27 : Excluded 13 board27 :=
  WitnessRoutes.split 13 board27 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,7,8]] [[9,7,6],[7,9,10],[9,10,11],[7,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded29 : Excluded 13 board29 :=
  WitnessRoutes.split 13 board29 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,7,6],[8,10,11]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded28 : Excluded 13 board28 :=
  WitnessRoutes.split 13 board28 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,12,6],[7,12,11]] (by decide +kernel)
    [board29] (by rfl) ⟨excluded29, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded26 : Excluded 13 board26 :=
  WitnessRoutes.split 13 board26 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10],[6,12,11]] (by decide +kernel)
    [board27, board28] (by rfl) ⟨excluded27, ⟨excluded28, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded31 : Excluded 13 board31 :=
  copy 13 board28 board31 0x84a96c398a418820 (by decide +kernel) excluded28
set_option maxRecDepth 10000 in
private theorem excluded32 : Excluded 13 board32 :=
  WitnessRoutes.split 13 board32 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,10,11,12,7,6,5],[8,7,6],[10,8,7],[8,10,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded33 : Excluded 13 board33 :=
  WitnessRoutes.split 13 board33 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[10,11,12,7,6,4,5],[8,7,6],[8,12,7],[8,12,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded30 : Excluded 13 board30 :=
  WitnessRoutes.split 13 board30 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5],[7,12,11]] (by decide +kernel)
    [board31, board32, board33] (by rfl) ⟨excluded31, ⟨excluded32, ⟨excluded33, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded35 : Excluded 13 board35 :=
  copy 13 board33 board35 0x952d88398a418820 (by decide +kernel) excluded33
set_option maxRecDepth 10000 in
private theorem excluded34 : Excluded 13 board34 :=
  WitnessRoutes.split 13 board34 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[10,11,12,8,7,6,5],[8,7,6],[8,12,11],[10,11,12]] (by decide +kernel)
    [board35] (by rfl) ⟨excluded35, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded37 : Excluded 13 board37 :=
  copy 13 board27 board37 0x74254c598a418820 (by decide +kernel) excluded27
set_option maxRecDepth 10000 in
private theorem excluded38 : Excluded 13 board38 :=
  copy 13 board32 board38 0x84a98b398a418820 (by decide +kernel) excluded32
set_option maxRecDepth 10000 in
private theorem excluded36 : Excluded 13 board36 :=
  WitnessRoutes.split 13 board36 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,8,7,6,4,5],[10,9,8],[12,10,9]] (by decide +kernel)
    [board37, board38] (by rfl) ⟨excluded37, ⟨excluded38, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded25 : Excluded 13 board25 :=
  WitnessRoutes.split 13 board25 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board26, board30, board34, board36] (by rfl) ⟨excluded26, ⟨excluded30, ⟨excluded34, ⟨excluded36, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded40 : Excluded 13 board40 :=
  WitnessRoutes.split 13 board40 ⟨8, by decide⟩ [[7,6,4,5,1,0,2,3,12,11,10,9,8]] [[7,6,4,5,1,2,3],[7,6,4],[7,6,5],[7,6,4,3,12,11,10],[9,10,11],[7,6,5,1,2,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded39 : Excluded 13 board39 :=
  WitnessRoutes.split 13 board39 ⟨7, by decide⟩ [[6,4,5,1,0,2,3,12,11,10,9,8,7]] [[6,4,3],[6,5,4],[6,4,5],[6,4,3,12,11,10,9],[8,9,10],[6,5,1,2,3,12,11],[6,4,5,1,2,3,12]] (by decide +kernel)
    [board40] (by rfl) ⟨excluded40, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded24 : Excluded 13 board24 :=
  WitnessRoutes.split 13 board24 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,4,5,1,0,2,3]] [[2,1,5],[4,5,6],[4,6,7],[2,0,1,5,6,7,8],[2,1,5,6,7,8,9],[4,5,6,7,8,9,10],[4,6,7,8,9,10,11]] (by decide +kernel)
    [board25, board39] (by rfl) ⟨excluded25, ⟨excluded39, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded43 : Excluded 13 board43 :=
  WitnessRoutes.split 13 board43 ⟨10, by decide⟩ [[6,7,8,9,4,5,1,0,2,3,12,11,10]] [[9,4,3],[11,12,3,2,1,5,4],[9,4,5],[9,4,3,2,1,5,6],[9,8,7],[9,4,5,1,2,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded44 : Excluded 13 board44 :=
  WitnessRoutes.split 13 board44 ⟨6, by decide⟩ [[5,1,0,2,3,4,12,11,10,9,8,7,6]] [[5,4,3],[7,8,9,10,11,12,4],[5,1,2,3,4,9,10],[5,1,2,3,4,12,11],[5,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded45 : Excluded 13 board45 :=
  WitnessRoutes.split 13 board45 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[6,12,11,10,9,4,3],[6,5,4],[6,12,11,10,9,4,5],[8,9,10],[6,12,11],[6,5,4,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded47 : Excluded 13 board47 :=
  copy 13 board45 board47 0xb62928398a418820 (by decide +kernel) excluded45
set_option maxRecDepth 10000 in
private theorem excluded46 : Excluded 13 board46 :=
  WitnessRoutes.split 13 board46 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,4,5,1,2,3],[10,9,4],[10,9,4,3,2,1,5],[12,10,9,4,5,6,7]] (by decide +kernel)
    [board47] (by rfl) ⟨excluded47, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded42 : Excluded 13 board42 :=
  WitnessRoutes.split 13 board42 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,5],[11,10,9,4,5,6,7]] (by decide +kernel)
    [board43, board44, board45, board46] (by rfl) ⟨excluded43, ⟨excluded44, ⟨excluded45, ⟨excluded46, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded50 : Excluded 13 board50 :=
  WitnessRoutes.split 13 board50 ⟨6, by decide⟩ [[4,5,1,0,2,3,12,11,10,9,8,7,6]] [[5,4,3],[7,8,10,11,12,3,4],[5,4,9],[7,8,10],[5,1,0,2,3,12,11],[5,4,9,8,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded51 : Excluded 13 board51 :=
  WitnessRoutes.split 13 board51 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,8,7,6,5,4,3],[10,9,4],[10,9,4,3,2,1,5],[12,10,8,9,4,5,6]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded49 : Excluded 13 board49 :=
  WitnessRoutes.split 13 board49 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,8,7,6,5,4],[11,10,9,8,7,6,5],[11,10,8,9,4,5,6],[11,10,9]] (by decide +kernel)
    [board50, board51] (by rfl) ⟨excluded50, ⟨excluded51, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded48 : Excluded 13 board48 :=
  WitnessRoutes.split 13 board48 ⟨7, by decide⟩ [[12,11,10,8,9,4,3,2,0,1,5,6,7]] [[8,9,4,5,1,2,3],[6,5,4],[8,9,4,3,2,1,5],[8,10,9],[8,9,10],[8,10,11],[6,5,4,9,10,11,12]] (by decide +kernel)
    [board49] (by rfl) ⟨excluded49, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded53 : Excluded 13 board53 :=
  WitnessRoutes.split 13 board53 ⟨7, by decide⟩ [[8,12,11,10,9,4,3,2,0,1,5,6,7]] [[8,9,4,3,2,1,5],[6,5,1,2,3,4,9],[8,9,10],[8,12,11],[6,5,4,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded52 : Excluded 13 board52 :=
  WitnessRoutes.split 13 board52 ⟨3, by decide⟩ [[2,0,1,5,6,7,8,12,11,10,9,4,3]] [[2,1,5],[4,5,6],[2,1,5,4,9,8,7],[4,9,8],[2,1,5,6,7,8,9],[4,9,10],[2,1,5,4,9,10,11],[2,1,5,4,9,8,12]] (by decide +kernel)
    [board53] (by rfl) ⟨excluded53, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded41 : Excluded 13 board41 :=
  WitnessRoutes.split 13 board41 ⟨8, by decide⟩ [[12,11,10,9,4,3,2,0,1,5,6,7,8]] [[9,4,3],[7,6,5,1,2,3,4],[7,6,5],[9,4,3,2,1,5,6],[9,10,11]] (by decide +kernel)
    [board42, board48, board52] (by rfl) ⟨excluded42, ⟨excluded48, ⟨excluded52, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded56 : Excluded 13 board56 :=
  copy 13 board41 board56 0x74254b618a418820 (by decide +kernel) excluded41
set_option maxRecDepth 10000 in
private theorem excluded57 : Excluded 13 board57 :=
  WitnessRoutes.split 13 board57 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,1,0,2,3],[9,10,4],[7,6,5],[7,12,11,10,4,5,6],[7,12,11],[7,6,5,4,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded55 : Excluded 13 board55 :=
  WitnessRoutes.split 13 board55 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,4,5,1,2,3],[11,10,4],[11,10,4,3,2,1,5],[11,10,4,5,6,7,8]] (by decide +kernel)
    [board56, board57] (by rfl) ⟨excluded56, ⟨excluded57, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded58 : Excluded 13 board58 :=
  copy 13 board41 board58 0xc5a928398a418820 (by decide +kernel) excluded41
set_option maxRecDepth 10000 in
private theorem excluded61 : Excluded 13 board61 :=
  copy 13 board41 board61 0x74254b618a418820 (by decide +kernel) excluded41
set_option maxRecDepth 10000 in
private theorem excluded62 : Excluded 13 board62 :=
  WitnessRoutes.split 13 board62 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,4,3],[10,4,5],[10,4,3,2,1,5,6]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded60 : Excluded 13 board60 :=
  WitnessRoutes.split 13 board60 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,4,5,1,2,3],[11,10,4],[11,10,4,3,2,1,5]] (by decide +kernel)
    [board61, board62] (by rfl) ⟨excluded61, ⟨excluded62, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded59 : Excluded 13 board59 :=
  WitnessRoutes.split 13 board59 ⟨8, by decide⟩ [[12,11,10,4,3,2,0,1,5,6,7,9,8]] [[7,6,5,1,0,2,3],[9,10,4],[7,6,5],[9,7,6],[7,9,10],[9,10,11],[7,6,5,4,10,11,12]] (by decide +kernel)
    [board60] (by rfl) ⟨excluded60, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded54 : Excluded 13 board54 :=
  WitnessRoutes.split 13 board54 ⟨9, by decide⟩ [[12,11,10,4,3,2,0,1,5,6,7,8,9]] [[10,4,3],[10,4,5],[8,7,6],[8,7,6,5,4,10,11],[10,11,12]] (by decide +kernel)
    [board55, board58, board59] (by rfl) ⟨excluded55, ⟨excluded58, ⟨excluded59, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded65 : Excluded 13 board65 :=
  WitnessRoutes.split 13 board65 ⟨7, by decide⟩ [[6,5,1,0,2,3,4,12,11,10,9,8,7]] [[8,9,10,11,12,4,5],[6,10,9],[8,9,10],[6,10,11],[6,5,1,2,3,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded64 : Excluded 13 board64 :=
  WitnessRoutes.split 13 board64 ⟨6, by decide⟩ [[5,1,0,2,3,4,12,11,10,9,8,7,6]] [[5,4,12,11,10,9,8],[7,8,9],[5,1,2,3,4,12,11],[5,4,12]] (by decide +kernel)
    [board65] (by rfl) ⟨excluded65, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded66 : Excluded 13 board66 :=
  copy 13 board39 board66 0x63a12a5b06428440 (by decide +kernel) excluded39
set_option maxRecDepth 10000 in
private theorem excluded63 : Excluded 13 board63 :=
  WitnessRoutes.split 13 board63 ⟨3, by decide⟩ [[2,0,1,5,6,7,8,9,10,11,12,4,3]] [[2,1,5],[4,5,6],[4,12,11,10,9,8,7],[2,0,1,5,6,7,8],[2,1,5,6,7,8,9],[2,1,5,4,12,11,10],[4,12,11]] (by decide +kernel)
    [board64, board66] (by rfl) ⟨excluded64, ⟨excluded66, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded3 : Excluded 13 board3 :=
  WitnessRoutes.split 13 board3 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,1,0,2,3,4]] [[5,6,7],[3,2,1,5,6,7,8],[5,6,7,8,9,10,11]] (by decide +kernel)
    [board4, board24, board41, board54, board63] (by rfl) ⟨excluded4, ⟨excluded24, ⟨excluded41, ⟨excluded54, ⟨excluded63, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded70 : Excluded 13 board70 :=
  WitnessRoutes.split 13 board70 ⟨9, by decide⟩ [[0,1,2,3,12,11,10,4,5,6,7,8,9]] [[10,4,3],[10,4,3,2,1,6,7],[8,7,6,5,4,10,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded69 : Excluded 13 board69 :=
  WitnessRoutes.split 13 board69 ⟨4, by decide⟩ [[0,1,2,3,12,11,10,9,8,7,6,5,4]] [[5,6,7],[3,2,0,1,6,7,8],[3,2,1,6,7,8,9],[3,12,11],[5,6,1,0,2,3,12]] (by decide +kernel)
    [board70] (by rfl) ⟨excluded70, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded71 : Excluded 13 board71 :=
  WitnessRoutes.split 13 board71 ⟨7, by decide⟩ [[5,6,1,0,2,3,4,12,11,10,9,8,7]] [[8,9,10,11,12,4,3],[6,5,4,12,11,10,9],[8,9,10],[6,1,2,3,4,12,11],[6,1,0,2,3,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded73 : Excluded 13 board73 :=
  copy 13 board69 board73 0x84a96c398a418820 (by decide +kernel) excluded69
set_option maxRecDepth 10000 in
private theorem excluded74 : Excluded 13 board74 :=
  WitnessRoutes.split 13 board74 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,7,6,1,0,2,3],[8,7,6,1,2,3,4],[10,8,7],[8,10,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded75 : Excluded 13 board75 :=
  WitnessRoutes.split 13 board75 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,1,0,2,3],[8,7,6,1,2,3,4],[8,12,7],[8,12,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded72 : Excluded 13 board72 :=
  WitnessRoutes.split 13 board72 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,1,0,2,3,4],[7,12,11]] (by decide +kernel)
    [board73, board74, board75] (by rfl) ⟨excluded73, ⟨excluded74, ⟨excluded75, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded77 : Excluded 13 board77 :=
  copy 13 board75 board77 0x952d88398a418820 (by decide +kernel) excluded75
set_option maxRecDepth 10000 in
private theorem excluded76 : Excluded 13 board76 :=
  WitnessRoutes.split 13 board76 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,1,0,2,3],[8,7,6,1,2,3,4],[8,12,11],[10,11,12]] (by decide +kernel)
    [board77] (by rfl) ⟨excluded77, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded79 : Excluded 13 board79 :=
  copy 13 board69 board79 0xb62928398a418820 (by decide +kernel) excluded69
set_option maxRecDepth 10000 in
private theorem excluded80 : Excluded 13 board80 :=
  copy 13 board74 board80 0x84a98b398a418820 (by decide +kernel) excluded74
set_option maxRecDepth 10000 in
private theorem excluded78 : Excluded 13 board78 :=
  WitnessRoutes.split 13 board78 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,8,7,6,5,4],[10,9,8],[12,10,9]] (by decide +kernel)
    [board79, board80] (by rfl) ⟨excluded79, ⟨excluded80, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded68 : Excluded 13 board68 :=
  WitnessRoutes.split 13 board68 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9]] (by decide +kernel)
    [board69, board71, board72, board76, board78] (by rfl) ⟨excluded69, ⟨excluded71, ⟨excluded72, ⟨excluded76, ⟨excluded78, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded84 : Excluded 13 board84 :=
  WitnessRoutes.split 13 board84 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,7,8]] [[9,7,6],[7,9,10],[9,10,11],[7,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded86 : Excluded 13 board86 :=
  WitnessRoutes.split 13 board86 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,7,6],[8,10,11]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded85 : Excluded 13 board85 :=
  WitnessRoutes.split 13 board85 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,12,6],[7,12,11]] (by decide +kernel)
    [board86] (by rfl) ⟨excluded86, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded83 : Excluded 13 board83 :=
  WitnessRoutes.split 13 board83 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10],[6,12,11]] (by decide +kernel)
    [board84, board85] (by rfl) ⟨excluded84, ⟨excluded85, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded88 : Excluded 13 board88 :=
  copy 13 board85 board88 0x84a96c398a418820 (by decide +kernel) excluded85
set_option maxRecDepth 10000 in
private theorem excluded89 : Excluded 13 board89 :=
  WitnessRoutes.split 13 board89 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,8,9]] [[8,7,6],[10,8,7],[8,10,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded90 : Excluded 13 board90 :=
  WitnessRoutes.split 13 board90 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6],[8,12,7],[8,12,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded87 : Excluded 13 board87 :=
  WitnessRoutes.split 13 board87 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,12,11]] (by decide +kernel)
    [board88, board89, board90] (by rfl) ⟨excluded88, ⟨excluded89, ⟨excluded90, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded92 : Excluded 13 board92 :=
  copy 13 board90 board92 0x952d88398a418820 (by decide +kernel) excluded90
set_option maxRecDepth 10000 in
private theorem excluded91 : Excluded 13 board91 :=
  WitnessRoutes.split 13 board91 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6],[8,12,11],[10,11,12]] (by decide +kernel)
    [board92] (by rfl) ⟨excluded92, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded94 : Excluded 13 board94 :=
  copy 13 board84 board94 0x74254c598a418820 (by decide +kernel) excluded84
set_option maxRecDepth 10000 in
private theorem excluded95 : Excluded 13 board95 :=
  copy 13 board89 board95 0x84a98b398a418820 (by decide +kernel) excluded89
set_option maxRecDepth 10000 in
private theorem excluded93 : Excluded 13 board93 :=
  WitnessRoutes.split 13 board93 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,8],[12,10,9]] (by decide +kernel)
    [board94, board95] (by rfl) ⟨excluded94, ⟨excluded95, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded82 : Excluded 13 board82 :=
  WitnessRoutes.split 13 board82 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9]] (by decide +kernel)
    [board83, board87, board91, board93] (by rfl) ⟨excluded83, ⟨excluded87, ⟨excluded91, ⟨excluded93, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded96 : Excluded 13 board96 :=
  copy 13 board39 board96 0x74254b6106530440 (by decide +kernel) excluded39
set_option maxRecDepth 10000 in
private theorem excluded81 : Excluded 13 board81 :=
  WitnessRoutes.split 13 board81 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,1,0,2,3,5,4]] [[3,5,6],[5,6,7],[3,2,0,1,6,7,8],[3,2,1,6,7,8,9],[3,5,6,7,8,9,10],[5,6,7,8,9,10,11]] (by decide +kernel)
    [board82, board96] (by rfl) ⟨excluded82, ⟨excluded96, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded99 : Excluded 13 board99 :=
  WitnessRoutes.split 13 board99 ⟨4, by decide⟩ [[0,1,2,3,12,11,10,9,8,7,6,5,4]] [[3,12,11,10,9,5,6],[5,6,7],[5,9,10],[3,12,11],[5,6,1,0,2,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded100 : Excluded 13 board100 :=
  WitnessRoutes.split 13 board100 ⟨3, by decide⟩ [[5,4,12,11,10,9,8,7,6,1,0,2,3]] [[2,1,6,7,8,9,5],[2,1,6],[2,1,6,5,9,8,7],[2,0,1,6,5,9,10],[4,12,11],[2,0,1,6,5,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded102 : Excluded 13 board102 :=
  WitnessRoutes.split 13 board102 ⟨4, by decide⟩ [[8,7,12,11,10,9,5,6,1,0,2,3,4]] [[5,9,10,11,12,7,6],[5,9,10],[3,2,0,1,6,12,11]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded101 : Excluded 13 board101 :=
  WitnessRoutes.split 13 board101 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,5,6,1,2,3],[6,5,4],[8,9,10],[6,12,11]] (by decide +kernel)
    [board102] (by rfl) ⟨excluded102, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded103 : Excluded 13 board103 :=
  WitnessRoutes.split 13 board103 ⟨4, by decide⟩ [[8,7,12,11,10,9,5,6,1,0,2,3,4]] [[5,9,10,11,12,7,6],[5,9,10],[3,2,1,6,7,12,11],[3,2,0,1,6,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded105 : Excluded 13 board105 :=
  copy 13 board101 board105 0xb62928398a418820 (by decide +kernel) excluded101
set_option maxRecDepth 10000 in
private theorem excluded106 : Excluded 13 board106 :=
  copy 13 board103 board106 0xb62928398a418820 (by decide +kernel) excluded103
set_option maxRecDepth 10000 in
private theorem excluded104 : Excluded 13 board104 :=
  WitnessRoutes.split 13 board104 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,5,6,1,2,3],[10,9,8,7,6,5,4],[10,9,5]] (by decide +kernel)
    [board105, board106] (by rfl) ⟨excluded105, ⟨excluded106, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded98 : Excluded 13 board98 :=
  WitnessRoutes.split 13 board98 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,5]] (by decide +kernel)
    [board99, board100, board101, board103, board104] (by rfl) ⟨excluded99, ⟨excluded100, ⟨excluded101, ⟨excluded103, ⟨excluded104, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded109 : Excluded 13 board109 :=
  WitnessRoutes.split 13 board109 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,8,7,6,1,2,3],[10,9,8,7,6,5,4],[10,9,5]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded108 : Excluded 13 board108 :=
  WitnessRoutes.split 13 board108 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,8,9,5,4,3],[11,10,8,7,6,5,4],[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board109] (by rfl) ⟨excluded109, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded107 : Excluded 13 board107 :=
  WitnessRoutes.split 13 board107 ⟨7, by decide⟩ [[12,11,10,8,9,5,4,3,2,0,1,6,7]] [[8,9,5,6,1,2,3],[6,5,4],[8,9,5],[6,5,9],[8,9,10],[8,10,11],[6,5,9,8,10,11,12]] (by decide +kernel)
    [board108] (by rfl) ⟨excluded108, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded97 : Excluded 13 board97 :=
  WitnessRoutes.split 13 board97 ⟨8, by decide⟩ [[12,11,10,9,5,4,3,2,0,1,6,7,8]] [[9,5,6,1,0,2,3],[9,5,4],[7,6,5],[9,5,6],[9,10,11],[7,6,5,9,10,11,12]] (by decide +kernel)
    [board98, board107] (by rfl) ⟨excluded98, ⟨excluded107, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded112 : Excluded 13 board112 :=
  WitnessRoutes.split 13 board112 ⟨7, by decide⟩ [[5,6,1,0,2,3,4,12,11,10,9,8,7]] [[6,5,10,11,12,4,3],[6,5,4],[6,1,0,2,3,4,5],[6,1,2,3,4,12,11],[6,1,0,2,3,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded113 : Excluded 13 board113 :=
  copy 13 board97 board113 0x74254b618a418820 (by decide +kernel) excluded97
set_option maxRecDepth 10000 in
private theorem excluded115 : Excluded 13 board115 :=
  WitnessRoutes.split 13 board115 ⟨3, by decide⟩ [[9,8,7,12,11,10,5,4,6,1,0,2,3]] [[2,1,6],[2,1,6,5,10,9,8],[2,0,1,6,5,10,11],[2,1,6,5,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded114 : Excluded 13 board114 :=
  WitnessRoutes.split 13 board114 ⟨4, by decide⟩ [[9,8,7,12,11,10,5,6,1,0,2,3,4]] [[5,6,7],[3,2,0,1,6,7,8],[5,10,11],[3,2,0,1,6,7,12]] (by decide +kernel)
    [board115] (by rfl) ⟨excluded115, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded117 : Excluded 13 board117 :=
  copy 13 board114 board117 0xc5a928398a418820 (by decide +kernel) excluded114
set_option maxRecDepth 10000 in
private theorem excluded116 : Excluded 13 board116 :=
  WitnessRoutes.split 13 board116 ⟨7, by decide⟩ [[9,8,12,11,10,5,4,3,2,0,1,6,7]] [[8,12,11,10,5,4,3],[6,5,4],[6,1,0,2,3,4,5],[8,12,11]] (by decide +kernel)
    [board117] (by rfl) ⟨excluded117, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded111 : Excluded 13 board111 :=
  WitnessRoutes.split 13 board111 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,5,6,1,2,3],[11,10,5]] (by decide +kernel)
    [board112, board113, board114, board116] (by rfl) ⟨excluded112, ⟨excluded113, ⟨excluded114, ⟨excluded116, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded118 : Excluded 13 board118 :=
  copy 13 board97 board118 0xc5a928398a418820 (by decide +kernel) excluded97
set_option maxRecDepth 10000 in
private theorem excluded121 : Excluded 13 board121 :=
  copy 13 board97 board121 0x74254b618a418820 (by decide +kernel) excluded97
set_option maxRecDepth 10000 in
private theorem excluded122 : Excluded 13 board122 :=
  WitnessRoutes.split 13 board122 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,5,6,1,0,2,3],[10,5,4],[10,5,6]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded120 : Excluded 13 board120 :=
  WitnessRoutes.split 13 board120 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,5,6,1,2,3],[11,10,9,7,6,5,4],[11,10,5]] (by decide +kernel)
    [board121, board122] (by rfl) ⟨excluded121, ⟨excluded122, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded119 : Excluded 13 board119 :=
  WitnessRoutes.split 13 board119 ⟨8, by decide⟩ [[12,11,10,5,4,3,2,0,1,6,7,9,8]] [[9,7,6,1,0,2,3],[7,6,1,0,2,3,4],[7,6,5],[9,7,6],[7,9,10],[9,10,11],[9,7,6,5,10,11,12]] (by decide +kernel)
    [board120] (by rfl) ⟨excluded120, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded125 : Excluded 13 board125 :=
  copy 13 board107 board125 0x74254b618a418820 (by decide +kernel) excluded107
set_option maxRecDepth 10000 in
private theorem excluded126 : Excluded 13 board126 :=
  WitnessRoutes.split 13 board126 ⟨4, by decide⟩ [[9,8,7,12,11,10,5,6,1,0,2,3,4]] [[5,10,9,11,12,7,6],[3,2,0,1,6,5,10],[5,10,11],[3,2,0,1,6,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded124 : Excluded 13 board124 :=
  WitnessRoutes.split 13 board124 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,5,6,1,2,3],[11,9,8,7,6,5,4],[11,10,5],[11,9,10]] (by decide +kernel)
    [board125, board126] (by rfl) ⟨excluded125, ⟨excluded126, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded127 : Excluded 13 board127 :=
  WitnessRoutes.split 13 board127 ⟨7, by decide⟩ [[12,11,9,10,5,4,3,2,0,1,6,8,7]] [[6,8,9,10,5,4,3],[6,5,4],[6,8,9],[6,5,10],[8,9,11],[8,6,5,10,9,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded123 : Excluded 13 board123 :=
  WitnessRoutes.split 13 board123 ⟨8, by decide⟩ [[12,11,9,10,5,4,3,2,0,1,6,7,8]] [[9,10,5,6,1,2,3],[7,6,1,0,2,3,4],[7,6,5],[9,11,10],[9,10,11],[9,11,12]] (by decide +kernel)
    [board124, board127] (by rfl) ⟨excluded124, ⟨excluded127, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded110 : Excluded 13 board110 :=
  WitnessRoutes.split 13 board110 ⟨9, by decide⟩ [[12,11,10,5,4,3,2,0,1,6,7,8,9]] [[8,7,6,1,0,2,3],[10,5,4],[8,7,6],[10,11,12]] (by decide +kernel)
    [board111, board118, board119, board123] (by rfl) ⟨excluded111, ⟨excluded118, ⟨excluded119, ⟨excluded123, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded129 : Excluded 13 board129 :=
  copy 13 board97 board129 0x84a96c398a418820 (by decide +kernel) excluded97
set_option maxRecDepth 10000 in
private theorem excluded130 : Excluded 13 board130 :=
  copy 13 board110 board130 0x952d88398a418820 (by decide +kernel) excluded110
set_option maxRecDepth 10000 in
private theorem excluded128 : Excluded 13 board128 :=
  WitnessRoutes.split 13 board128 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,5,6,1,0,2,3],[11,5,4],[11,10,9,8,7,6,5],[11,5,6],[11,10,9],[11,5,6,7,8,9,10]] (by decide +kernel)
    [board129, board130] (by rfl) ⟨excluded129, ⟨excluded130, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded67 : Excluded 13 board67 :=
  WitnessRoutes.split 13 board67 ⟨5, by decide⟩ [[12,11,10,9,8,7,6,1,0,2,3,4,5]] [[4,3,2,0,1,6,7],[6,7,8],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board68, board81, board97, board110, board128] (by rfl) ⟨excluded68, ⟨excluded81, ⟨excluded97, ⟨excluded110, ⟨excluded128, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded134 : Excluded 13 board134 :=
  copy 13 board99 board134 0xa5b0c520ce848440 (by decide +kernel) excluded99
set_option maxRecDepth 10000 in
private theorem excluded136 : Excluded 13 board136 :=
  WitnessRoutes.split 13 board136 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,12,11,9,1,2,3],[9,10,11,12,6,5,4],[9,11,10],[7,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded135 : Excluded 13 board135 :=
  WitnessRoutes.split 13 board135 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,12,7,8,9,10,11]] [[12,7,8,9,1,2,3],[10,9,1,0,2,3,4],[12,6,7],[10,9,8]] (by decide +kernel)
    [board136] (by rfl) ⟨excluded136, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded133 : Excluded 13 board133 :=
  WitnessRoutes.split 13 board133 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[6,5,4],[6,5,4,3,2,1,9],[8,9,10],[6,12,11]] (by decide +kernel)
    [board134, board135] (by rfl) ⟨excluded134, ⟨excluded135, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded137 : Excluded 13 board137 :=
  copy 13 board110 board137 0x83998b524a418820 (by decide +kernel) excluded110
set_option maxRecDepth 10000 in
private theorem excluded132 : Excluded 13 board132 :=
  WitnessRoutes.split 13 board132 ⟨5, by decide⟩ [[8,7,6,12,11,10,9,1,0,2,3,4,5]] [[6,7,8,9,1,2,3],[4,3,2,1,9,8,7],[6,7,8],[4,3,2,0,1,9,10],[6,12,11],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board133, board137] (by rfl) ⟨excluded133, ⟨excluded137, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded140 : Excluded 13 board140 :=
  WitnessRoutes.split 13 board140 ⟨3, by decide⟩ [[2,0,1,9,10,11,12,8,7,6,5,4,3]] [[2,1,9,8,7,6,5],[2,1,9,10,11,12,8],[2,1,9],[2,1,9,8,12,11,10],[2,0,1,9,8,12,11],[2,0,1,9,8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded141 : Excluded 13 board141 :=
  WitnessRoutes.split 13 board141 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,12,10,9,1,2,3],[9,10,12,7,6,5,4],[7,6,5],[7,12,10],[7,12,11],[9,10,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded139 : Excluded 13 board139 :=
  WitnessRoutes.split 13 board139 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[7,8,9,1,0,2,3],[7,8,9,1,2,3,4],[7,6,5],[7,8,9]] (by decide +kernel)
    [board140, board141] (by rfl) ⟨excluded140, ⟨excluded141, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded142 : Excluded 13 board142 :=
  copy 13 board132 board142 0xc5a928398a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded138 : Excluded 13 board138 :=
  WitnessRoutes.split 13 board138 ⟨6, by decide⟩ [[8,7,12,11,10,9,1,0,2,3,4,5,6]] [[5,4,3],[7,8,9,1,2,3,4],[5,4,3,2,1,9,8],[7,8,9],[5,4,3,2,1,9,10],[7,12,11]] (by decide +kernel)
    [board139, board142] (by rfl) ⟨excluded139, ⟨excluded142, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded144 : Excluded 13 board144 :=
  WitnessRoutes.split 13 board144 ⟨10, by decide⟩ [[9,1,0,2,3,4,5,6,7,8,12,11,10]] [[9,8,7,6,5,4,3],[11,12,8,7,6,5,4],[9,1,2,3,4,5,6],[9,8,7],[11,12,8],[9,8,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded143 : Excluded 13 board143 :=
  WitnessRoutes.split 13 board143 ⟨5, by decide⟩ [[4,3,2,0,1,9,10,11,12,8,7,6,5]] [[6,7,8,9,1,2,3],[4,3,2,1,9,8,7],[6,7,8],[6,7,8,12,11,10,9],[4,3,2,0,1,9,10],[4,3,2,1,9,10,11],[4,3,2,1,9,8,12]] (by decide +kernel)
    [board144] (by rfl) ⟨excluded144, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded147 : Excluded 13 board147 :=
  WitnessRoutes.split 13 board147 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,1,0,2,3],[10,9,1,0,2,3,4],[10,9,1,2,3,4,5],[10,9,8,3,4,5,6],[10,9,1,2,3,8,7],[10,9,8],[11,10,9]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded148 : Excluded 13 board148 :=
  WitnessRoutes.split 13 board148 ⟨5, by decide⟩ [[12,11,10,9,1,0,2,3,4,8,7,6,5]] [[4,8,9,1,0,2,3],[4,8,7],[6,7,8],[4,8,9],[4,3,2,1,9,10,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded146 : Excluded 13 board146 :=
  WitnessRoutes.split 13 board146 ⟨8, by decide⟩ [[12,11,10,9,1,0,2,3,4,5,6,7,8]] [[7,6,5],[9,1,2,3,4,5,6],[9,10,12]] (by decide +kernel)
    [board147, board148] (by rfl) ⟨excluded147, ⟨excluded148, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded149 : Excluded 13 board149 :=
  copy 13 board132 board149 0xb62928398a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded150 : Excluded 13 board150 :=
  copy 13 board138 board150 0xb62928398a418820 (by decide +kernel) excluded138
set_option maxRecDepth 10000 in
private theorem excluded145 : Excluded 13 board145 :=
  WitnessRoutes.split 13 board145 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[12,10,9,1,0,2,3],[10,9,1,0,2,3,4],[10,9,1,2,3,4,5],[10,9,8],[12,10,9]] (by decide +kernel)
    [board146, board149, board150] (by rfl) ⟨excluded146, ⟨excluded149, ⟨excluded150, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded131 : Excluded 13 board131 :=
  WitnessRoutes.split 13 board131 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,1,0,2,3],[11,10,9,1,2,3,4],[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board132, board138, board143, board145] (by rfl) ⟨excluded132, ⟨excluded138, ⟨excluded143, ⟨excluded145, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded153 : Excluded 13 board153 :=
  copy 13 board67 board153 0x4298e84a96c18820 (by decide +kernel) excluded67
set_option maxRecDepth 10000 in
private theorem excluded154 : Excluded 13 board154 :=
  copy 13 board132 board154 0x74254b618a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded156 : Excluded 13 board156 :=
  copy 13 board132 board156 0x762d49418a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded157 : Excluded 13 board157 :=
  WitnessRoutes.split 13 board157 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,12,8,9,10,11]] [[12,8,7,6,5,4,3],[10,9,8,7,6,5,4],[10,1,0,2,3,4,5],[12,7,6],[12,8,7]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded155 : Excluded 13 board155 :=
  WitnessRoutes.split 13 board155 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,12,11,10,1,2,3],[9,10,1,0,2,3,4],[7,6,5],[7,12,11]] (by decide +kernel)
    [board156, board157] (by rfl) ⟨excluded156, ⟨excluded157, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded158 : Excluded 13 board158 :=
  WitnessRoutes.split 13 board158 ⟨11, by decide⟩ [[9,10,1,0,2,3,4,5,6,7,8,12,11]] [[12,8,7,6,5,4,3],[10,9,8,7,6,5,4],[10,1,0,2,3,4,5],[10,1,2,3,4,5,6],[12,8,7]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded152 : Excluded 13 board152 :=
  WitnessRoutes.split 13 board152 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,1,0,2,3,4],[11,10,1,2,3,4,5]] (by decide +kernel)
    [board153, board154, board155, board158] (by rfl) ⟨excluded153, ⟨excluded154, ⟨excluded155, ⟨excluded158, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded161 : Excluded 13 board161 :=
  copy 13 board132 board161 0x62906941d8b50440 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded162 : Excluded 13 board162 :=
  WitnessRoutes.split 13 board162 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,1,0,2,3,4,5],[10,1,2,3,4,5,6],[10,1,2,3,9,8,7],[10,9,8]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded160 : Excluded 13 board160 :=
  WitnessRoutes.split 13 board160 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,1,2,3,4,5],[11,10,9,3,4,5,6],[11,10,1,2,3,9,8],[11,10,9]] (by decide +kernel)
    [board161, board162] (by rfl) ⟨excluded161, ⟨excluded162, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded164 : Excluded 13 board164 :=
  copy 13 board120 board164 0xc5a82010d2839885 (by decide +kernel) excluded120
set_option maxRecDepth 10000 in
private theorem excluded163 : Excluded 13 board163 :=
  WitnessRoutes.split 13 board163 ⟨5, by decide⟩ [[12,11,10,1,0,2,3,9,8,7,6,4,5]] [[6,4,3],[4,6,7],[6,7,8],[4,3,9],[6,4,3,2,0,1,10],[4,3,2,0,1,10,11],[4,3,2,1,10,11,12]] (by decide +kernel)
    [board164] (by rfl) ⟨excluded164, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded165 : Excluded 13 board165 :=
  WitnessRoutes.split 13 board165 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,1,2,3,4,5],[11,10,9,3,4,5,6],[11,10,9,4,5,6,7],[11,10,1,2,3,9,8],[11,10,9]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded159 : Excluded 13 board159 :=
  WitnessRoutes.split 13 board159 ⟨4, by decide⟩ [[12,11,10,1,0,2,3,9,8,7,6,5,4]] [[5,6,7],[3,9,8],[3,9,10],[5,6,7,8,9,10,11],[3,2,0,1,10,11,12]] (by decide +kernel)
    [board160, board163, board165] (by rfl) ⟨excluded160, ⟨excluded163, ⟨excluded165, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded168 : Excluded 13 board168 :=
  copy 13 board67 board168 0x4298e84a96c18820 (by decide +kernel) excluded67
set_option maxRecDepth 10000 in
private theorem excluded169 : Excluded 13 board169 :=
  copy 13 board132 board169 0x74254b618a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded170 : Excluded 13 board170 :=
  copy 13 board97 board170 0x531d0c5a92418820 (by decide +kernel) excluded97
set_option maxRecDepth 10000 in
private theorem excluded172 : Excluded 13 board172 :=
  copy 13 board67 board172 0x4298e84a98b18820 (by decide +kernel) excluded67
set_option maxRecDepth 10000 in
private theorem excluded171 : Excluded 13 board171 :=
  WitnessRoutes.split 13 board171 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,1,2,3,4,5,6],[12,10,9,4,5,6,7],[10,9,8]] (by decide +kernel)
    [board172] (by rfl) ⟨excluded172, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded167 : Excluded 13 board167 :=
  WitnessRoutes.split 13 board167 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,4,5,6,7],[11,10,9]] (by decide +kernel)
    [board168, board169, board170, board171] (by rfl) ⟨excluded168, ⟨excluded169, ⟨excluded170, ⟨excluded171, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded174 : Excluded 13 board174 :=
  copy 13 board60 board174 0xc5a82010c8941ca6 (by decide +kernel) excluded60
set_option maxRecDepth 10000 in
private theorem excluded173 : Excluded 13 board173 :=
  WitnessRoutes.split 13 board173 ⟨6, by decide⟩ [[12,11,10,1,0,2,3,4,9,8,7,5,6]] [[5,4,3],[7,5,4],[5,7,8],[5,4,9],[5,4,3,2,0,1,10],[5,4,3,2,1,10,11],[5,7,8,9,10,11,12]] (by decide +kernel)
    [board174] (by rfl) ⟨excluded174, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded166 : Excluded 13 board166 :=
  WitnessRoutes.split 13 board166 ⟨5, by decide⟩ [[12,11,10,1,0,2,3,4,9,8,7,6,5]] [[4,9,10,1,0,2,3],[4,9,8],[4,3,2,0,1,10,9],[4,9,10],[4,3,2,0,1,10,11],[4,3,2,1,10,11,12]] (by decide +kernel)
    [board167, board173] (by rfl) ⟨excluded167, ⟨excluded173, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded177 : Excluded 13 board177 :=
  copy 13 board67 board177 0x4298e84a96c18820 (by decide +kernel) excluded67
set_option maxRecDepth 10000 in
private theorem excluded178 : Excluded 13 board178 :=
  copy 13 board132 board178 0x74254b618a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded179 : Excluded 13 board179 :=
  WitnessRoutes.split 13 board179 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[10,9,7,6,5,4,3],[10,9,8,7,6,5,4],[10,1,0,2,3,4,5],[10,1,2,3,4,5,6]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded176 : Excluded 13 board176 :=
  WitnessRoutes.split 13 board176 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,1,0,2,3,4],[11,10,1,2,3,4,5]] (by decide +kernel)
    [board177, board178, board179] (by rfl) ⟨excluded177, ⟨excluded178, ⟨excluded179, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded180 : Excluded 13 board180 :=
  copy 13 board138 board180 0x862d49398a418820 (by decide +kernel) excluded138
set_option maxRecDepth 10000 in
private theorem excluded175 : Excluded 13 board175 :=
  WitnessRoutes.split 13 board175 ⟨8, by decide⟩ [[12,11,10,1,0,2,3,4,5,6,7,9,8]] [[7,9,10,1,0,2,3],[7,9,10,1,2,3,4],[7,6,5],[9,7,6],[7,9,10],[9,10,11]] (by decide +kernel)
    [board176, board180] (by rfl) ⟨excluded176, ⟨excluded180, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded183 : Excluded 13 board183 :=
  copy 13 board132 board183 0x74254b618a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded185 : Excluded 13 board185 :=
  copy 13 board132 board185 0x74254b618a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded184 : Excluded 13 board184 :=
  WitnessRoutes.split 13 board184 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[7,8,9,10,1,2,3],[11,9,8,7,6,5,4],[7,6,5],[11,9,10]] (by decide +kernel)
    [board185] (by rfl) ⟨excluded185, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded182 : Excluded 13 board182 :=
  WitnessRoutes.split 13 board182 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,9,10,1,0,2,3],[11,9,8,7,6,5,4],[11,10,1,2,3,4,5],[11,9,10]] (by decide +kernel)
    [board183, board184] (by rfl) ⟨excluded183, ⟨excluded184, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded187 : Excluded 13 board187 :=
  WitnessRoutes.split 13 board187 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,9,8,6,5,4,3],[11,9,8,7,6,5,4],[11,10,1,2,3,4,5],[11,10,9],[11,9,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded188 : Excluded 13 board188 :=
  copy 13 board132 board188 0x762d49418a418820 (by decide +kernel) excluded132
set_option maxRecDepth 10000 in
private theorem excluded186 : Excluded 13 board186 :=
  WitnessRoutes.split 13 board186 ⟨7, by decide⟩ [[12,11,9,10,1,0,2,3,4,5,6,8,7]] [[6,8,9,10,1,2,3],[6,5,4],[8,6,5],[6,8,9],[8,9,10],[8,9,11]] (by decide +kernel)
    [board187, board188] (by rfl) ⟨excluded187, ⟨excluded188, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded181 : Excluded 13 board181 :=
  WitnessRoutes.split 13 board181 ⟨8, by decide⟩ [[12,11,9,10,1,0,2,3,4,5,6,7,8]] [[9,11,10,1,0,2,3],[9,10,1,0,2,3,4],[7,6,5],[9,11,10],[9,10,11],[9,11,12]] (by decide +kernel)
    [board182, board186] (by rfl) ⟨excluded182, ⟨excluded186, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded151 : Excluded 13 board151 :=
  WitnessRoutes.split 13 board151 ⟨9, by decide⟩ [[12,11,10,1,0,2,3,4,5,6,7,8,9]] [[10,1,0,2,3,4,5],[8,7,6],[10,11,12]] (by decide +kernel)
    [board152, board159, board166, board175, board181] (by rfl) ⟨excluded152, ⟨excluded159, ⟨excluded166, ⟨excluded175, ⟨excluded181, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded191 : Excluded 13 board191 :=
  copy 13 board3 board191 0x4298e84a96c18820 (by decide +kernel) excluded3
set_option maxRecDepth 10000 in
private theorem excluded192 : Excluded 13 board192 :=
  copy 13 board67 board192 0x531d0952d8418820 (by decide +kernel) excluded67
set_option maxRecDepth 10000 in
private theorem excluded193 : Excluded 13 board193 :=
  copy 13 board138 board193 0x84a96c398a418820 (by decide +kernel) excluded138
set_option maxRecDepth 10000 in
private theorem excluded194 : Excluded 13 board194 :=
  copy 13 board151 board194 0x952d88398a418820 (by decide +kernel) excluded151
set_option maxRecDepth 10000 in
private theorem excluded190 : Excluded 13 board190 :=
  WitnessRoutes.split 13 board190 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,0,2,3,4,5],[11,1,2,3,4,5,6],[11,10,9]] (by decide +kernel)
    [board191, board192, board193, board194] (by rfl) ⟨excluded191, ⟨excluded192, ⟨excluded193, ⟨excluded194, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded197 : Excluded 13 board197 :=
  copy 13 board3 board197 0x4298e84a96c18820 (by decide +kernel) excluded3
set_option maxRecDepth 10000 in
private theorem excluded198 : Excluded 13 board198 :=
  copy 13 board138 board198 0x84a96c398a418820 (by decide +kernel) excluded138
set_option maxRecDepth 10000 in
private theorem excluded196 : Excluded 13 board196 :=
  WitnessRoutes.split 13 board196 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,2,3,4,5,6],[11,10,4,5,6,7,8],[11,10,9],[11,1,0,2,3,4,10]] (by decide +kernel)
    [board197, board198] (by rfl) ⟨excluded197, ⟨excluded198, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded200 : Excluded 13 board200 :=
  copy 13 board128 board200 0xc584021914941ca6 (by decide +kernel) excluded128
set_option maxRecDepth 10000 in
private theorem excluded199 : Excluded 13 board199 :=
  WitnessRoutes.split 13 board199 ⟨6, by decide⟩ [[12,11,1,0,2,3,4,10,9,8,7,5,6]] [[5,4,3],[7,5,4],[5,7,8],[7,8,9],[5,4,10],[5,4,3,2,0,1,11],[5,4,3,2,1,11,12]] (by decide +kernel)
    [board200] (by rfl) ⟨excluded200, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded195 : Excluded 13 board195 :=
  WitnessRoutes.split 13 board195 ⟨5, by decide⟩ [[12,11,1,0,2,3,4,10,9,8,7,6,5]] [[4,10,11,1,0,2,3],[6,7,8],[4,10,9],[4,3,2,0,1,11,10],[4,10,11],[4,3,2,0,1,11,12]] (by decide +kernel)
    [board196, board199] (by rfl) ⟨excluded196, ⟨excluded199, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded203 : Excluded 13 board203 :=
  copy 13 board3 board203 0x4298e84a96c18820 (by decide +kernel) excluded3
set_option maxRecDepth 10000 in
private theorem excluded204 : Excluded 13 board204 :=
  copy 13 board138 board204 0x84a96c398a418820 (by decide +kernel) excluded138
set_option maxRecDepth 10000 in
private theorem excluded202 : Excluded 13 board202 :=
  WitnessRoutes.split 13 board202 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,8,7,6,5,4],[11,1,0,2,3,4,5],[11,1,2,3,4,5,6]] (by decide +kernel)
    [board203, board204] (by rfl) ⟨excluded203, ⟨excluded204, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded201 : Excluded 13 board201 :=
  WitnessRoutes.split 13 board201 ⟨9, by decide⟩ [[12,11,1,0,2,3,4,5,6,7,8,10,9]] [[8,10,11,1,0,2,3],[8,10,11,1,2,3,4],[10,11,1,2,3,4,5],[8,7,6],[10,8,7],[8,10,11],[10,11,12]] (by decide +kernel)
    [board202] (by rfl) ⟨excluded202, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded207 : Excluded 13 board207 :=
  WitnessRoutes.split 13 board207 ⟨9, by decide⟩ [[10,12,11,1,0,2,3,4,5,6,7,8,9]] [[10,12,11,1,0,2,3],[8,6,5],[8,7,6],[8,6,7],[10,12,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded206 : Excluded 13 board206 :=
  WitnessRoutes.split 13 board206 ⟨6, by decide⟩ [[5,4,3,2,0,1,11,12,10,9,8,7,6]] [[5,4,3],[7,8,9],[5,4,3,2,1,11,10],[5,4,3,2,0,1,11],[5,4,3,2,1,11,12]] (by decide +kernel)
    [board207] (by rfl) ⟨excluded207, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded209 : Excluded 13 board209 :=
  WitnessRoutes.split 13 board209 ⟨5, by decide⟩ [[3,2,0,1,11,12,10,9,8,7,6,4,5]] [[4,6,7],[6,7,8],[4,3,2,1,11,10,9],[4,3,2,0,1,11,10],[4,6,7,8,9,10,11],[4,3,2,0,1,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded208 : Excluded 13 board208 :=
  WitnessRoutes.split 13 board208 ⟨3, by decide⟩ [[2,0,1,11,12,10,9,8,7,6,5,4,3]] [[4,6,5],[4,5,6],[4,6,7],[2,0,1,11,10,9,8],[2,0,1,11,12,10,9],[4,5,6,7,8,9,10],[2,1,11],[4,6,7,8,9,10,12]] (by decide +kernel)
    [board209] (by rfl) ⟨excluded209, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded205 : Excluded 13 board205 :=
  WitnessRoutes.split 13 board205 ⟨4, by decide⟩ [[3,2,0,1,11,12,10,9,8,7,6,5,4]] [[5,6,7],[3,2,1,11,10,9,8],[3,2,0,1,11,10,9],[3,2,0,1,11,12,10],[5,6,7,8,9,10,11],[3,2,0,1,11,10,12]] (by decide +kernel)
    [board206, board208] (by rfl) ⟨excluded206, ⟨excluded208, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded189 : Excluded 13 board189 :=
  WitnessRoutes.split 13 board189 ⟨10, by decide⟩ [[12,11,1,0,2,3,4,5,6,7,8,9,10]] [[9,8,7,6,5,4,3],[11,1,0,2,3,4,5],[11,1,2,3,4,5,6],[9,8,7]] (by decide +kernel)
    [board190, board195, board201, board205] (by rfl) ⟨excluded190, ⟨excluded195, ⟨excluded201, ⟨excluded205, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded212 : Excluded 13 board212 :=
  WitnessRoutes.split 13 board212 ⟨4, by decide⟩ [[3,2,0,1,12,11,10,9,8,7,6,5,4]] [[5,7,6],[5,6,7],[5,7,8],[3,2,1,12,11,10,9],[3,2,0,1,12,11,10],[5,6,7,8,9,10,11],[5,7,8,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded214 : Excluded 13 board214 :=
  WitnessRoutes.split 13 board214 ⟨7, by decide⟩ [[5,6,4,3,2,0,1,12,11,10,9,8,7]] [[6,4,5],[6,5,9],[8,9,10],[6,4,3,2,1,12,11],[6,4,3,2,0,1,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded213 : Excluded 13 board213 :=
  WitnessRoutes.split 13 board213 ⟨6, by decide⟩ [[10,11,12,1,0,2,3,4,5,9,8,7,6]] [[5,9,8],[7,8,9],[5,9,10],[5,4,3,2,1,12,11],[5,4,3,2,0,1,12]] (by decide +kernel)
    [board214] (by rfl) ⟨excluded214, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded211 : Excluded 13 board211 :=
  WitnessRoutes.split 13 board211 ⟨5, by decide⟩ [[4,3,2,0,1,12,11,10,9,8,7,6,5]] [[6,7,8],[4,3,2,1,12,11,10],[4,3,2,0,1,12,11],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board212, board213] (by rfl) ⟨excluded212, ⟨excluded213, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded215 : Excluded 13 board215 :=
  copy 13 board205 board215 0x4194c74254b60440 (by decide +kernel) excluded205
set_option maxRecDepth 10000 in
private theorem excluded216 : Excluded 13 board216 :=
  copy 13 board143 board216 0x6290674254b60440 (by decide +kernel) excluded143
set_option maxRecDepth 10000 in
private theorem excluded217 : Excluded 13 board217 :=
  copy 13 board63 board217 0xa4a0e62906b60440 (by decide +kernel) excluded63
set_option maxRecDepth 10000 in
private theorem excluded210 : Excluded 13 board210 :=
  WitnessRoutes.split 13 board210 ⟨3, by decide⟩ [[2,0,1,12,11,10,9,8,7,6,5,4,3]] [[4,5,6],[2,1,12,11,10,9,8],[2,0,1,12,11,10,9],[4,5,6,7,8,9,10],[2,1,12]] (by decide +kernel)
    [board211, board215, board216, board217] (by rfl) ⟨excluded211, ⟨excluded215, ⟨excluded216, ⟨excluded217, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded2 : Excluded 13 board2 :=
  WitnessRoutes.split 13 board2 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,4,3,2,0,1]] [[0,2,3],[2,3,4],[0,2,3,4,5,6,7],[2,3,4,5,6,7,8]] (by decide +kernel)
    [board3, board67, board131, board151, board189, board210] (by rfl) ⟨excluded3, ⟨excluded67, ⟨excluded131, ⟨excluded151, ⟨excluded189, ⟨excluded210, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded219 : Excluded 13 board219 :=
  copy 13 board3 board219 0xc5a928398a418801 (by decide +kernel) excluded3
set_option maxRecDepth 10000 in
private theorem excluded222 : Excluded 13 board222 :=
  WitnessRoutes.split 13 board222 ⟨9, by decide⟩ [[10,11,12,1,0,2,3,4,5,6,7,8,9]] [[10,11,1],[8,7,6,5,0,2,3],[10,11,1,0,2,3,4],[10,11,1,2,3,4,5],[8,7,6],[10,11,1,0,5,6,7],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded223 : Excluded 13 board223 :=
  WitnessRoutes.split 13 board223 ⟨9, by decide⟩ [[10,11,12,4,3,2,1,0,5,6,7,8,9]] [[10,11,12,4,3,2,0],[10,11,1],[8,7,6,5,0,1,2],[8,7,6,5,0,2,3],[10,11,1,0,2,3,4],[10,11,1,2,3,4,5],[8,7,6],[10,11,1,0,5,6,7],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded221 : Excluded 13 board221 :=
  WitnessRoutes.split 13 board221 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,0],[11,1,2],[11,1,2,0,5,4,3],[11,1,0,2,3,4,5],[11,1,2,3,4,5,6],[11,1,2,0,5,6,7],[11,1,0,5,6,7,8],[11,10,9]] (by decide +kernel)
    [board222, board223] (by rfl) ⟨excluded222, ⟨excluded223, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded224 : Excluded 13 board224 :=
  WitnessRoutes.split 13 board224 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,0],[11,10,4,3,2,0,1],[11,1,2],[11,1,2,0,5,4,3],[11,10,4],[11,1,0,2,3,4,5],[11,1,2,3,4,5,6],[11,1,2,0,5,6,7],[11,1,0,5,6,7,8],[11,10,9],[11,1,0,2,3,4,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded228 : Excluded 13 board228 :=
  WitnessRoutes.split 13 board228 ⟨8, by decide⟩ [[9,10,12,11,1,0,2,3,4,5,6,7,8]] [[7,6,4,3,2,1,0],[7,6,4,3,2,0,1],[7,6,5],[7,6,5,0,1,11,10],[9,10,11],[9,10,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded227 : Excluded 13 board227 :=
  WitnessRoutes.split 13 board227 ⟨7, by decide⟩ [[2,3,4,6,5,0,1,11,12,10,9,8,7]] [[6,5,0],[6,5,4,3,2,0,1],[6,4,5],[6,5,0,1,11,10,9],[8,9,10],[6,4,3,2,0,1,11],[6,4,3,2,1,11,12]] (by decide +kernel)
    [board228] (by rfl) ⟨excluded228, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded226 : Excluded 13 board226 :=
  WitnessRoutes.split 13 board226 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[3,2,0],[3,2,1],[5,6,7],[3,2,0,5,6,7,8],[3,2,0,1,11,10,9],[3,2,0,1,11,12,10],[5,6,7,8,9,10,11],[3,2,0,1,11,10,12]] (by decide +kernel)
    [board227] (by rfl) ⟨excluded227, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded225 : Excluded 13 board225 :=
  WitnessRoutes.split 13 board225 ⟨3, by decide⟩ [[2,0,1,11,12,10,9,8,7,6,5,4,3]] [[2,1,0],[2,0,1],[2,0,5],[4,5,6],[2,1,11,10,9,8,7],[2,0,1,11,10,9,8],[2,0,1,11,12,10,9],[4,5,0,1,11,12,10],[2,1,11],[4,5,0,1,11,10,12]] (by decide +kernel)
    [board226] (by rfl) ⟨excluded226, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded220 : Excluded 13 board220 :=
  WitnessRoutes.split 13 board220 ⟨10, by decide⟩ [[12,11,1,0,2,3,4,5,6,7,8,9,10]] [[11,1,0],[9,8,7,6,5,0,1],[11,1,2],[9,8,7,6,5,4,3],[11,1,0,2,3,4,5],[11,1,2,3,4,5,6],[9,8,7],[11,1,0,5,6,7,8]] (by decide +kernel)
    [board221, board224, board225] (by rfl) ⟨excluded221, ⟨excluded224, ⟨excluded225, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded233 : Excluded 13 board233 :=
  WitnessRoutes.split 13 board233 ⟨9, by decide⟩ [[11,12,1,0,2,3,4,5,6,7,8,10,9]] [[8,7,6,4,3,2,0],[8,7,6,4,3,2,1],[8,10,11,12,1,0,5],[8,10,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded232 : Excluded 13 board232 :=
  WitnessRoutes.split 13 board232 ⟨8, by decide⟩ [[7,6,5,4,3,2,0,1,12,11,10,9,8]] [[7,6,4,3,2,1,0],[7,6,4,3,2,0,1],[7,6,5],[9,10,11],[7,6,4,3,2,1,12]] (by decide +kernel)
    [board233] (by rfl) ⟨excluded233, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded234 : Excluded 13 board234 :=
  copy 13 board227 board234 0x83a54b60402190c5 (by decide +kernel) excluded227
set_option maxRecDepth 10000 in
private theorem excluded231 : Excluded 13 board231 :=
  WitnessRoutes.split 13 board231 ⟨7, by decide⟩ [[2,3,4,6,5,0,1,12,11,10,9,8,7]] [[6,5,0],[6,5,4,3,2,0,1],[6,4,5],[8,9,10],[6,4,3,2,1,12,11],[6,4,3,2,0,1,12]] (by decide +kernel)
    [board232, board234] (by rfl) ⟨excluded232, ⟨excluded234, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded236 : Excluded 13 board236 :=
  WitnessRoutes.split 13 board236 ⟨8, by decide⟩ [[7,6,5,0,1,2,3,4,12,11,10,9,8]] [[7,6,5,4,3,2,0],[7,6,5,4,3,2,1],[7,6,5],[9,10,11,12,4,5,6],[7,6,5,4,12,11,10],[9,10,11],[7,6,5,0,2,1,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded235 : Excluded 13 board235 :=
  WitnessRoutes.split 13 board235 ⟨7, by decide⟩ [[6,5,0,1,2,3,4,12,11,10,9,8,7]] [[6,5,0],[6,5,4,3,2,0,1],[8,9,10,11,12,4,5],[6,5,4,12,11,10,9],[8,9,10],[6,5,0,2,1,12,11],[6,5,0,2,3,4,12]] (by decide +kernel)
    [board236] (by rfl) ⟨excluded236, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded230 : Excluded 13 board230 :=
  WitnessRoutes.split 13 board230 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[3,2,0],[3,2,1],[5,6,7],[3,2,0,5,6,7,8],[3,2,1,12,11,10,9],[3,2,0,1,12,11,10],[5,6,7,8,9,10,11]] (by decide +kernel)
    [board231, board235] (by rfl) ⟨excluded231, ⟨excluded235, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded239 : Excluded 13 board239 :=
  WitnessRoutes.split 13 board239 ⟨10, by decide⟩ [[11,12,1,0,2,3,4,5,6,7,8,9,10]] [[9,8,7,3,2,1,0],[11,12,1],[9,8,7,6,5,0,2],[9,8,7,3,4,5,6],[9,8,7,3,2,1,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded238 : Excluded 13 board238 :=
  WitnessRoutes.split 13 board238 ⟨8, by decide⟩ [[4,5,6,7,3,2,0,1,12,11,10,9,8]] [[7,6,5,4,3,2,0],[7,3,4,5,0,2,1],[7,3,2],[7,3,2,1,0,5,6],[7,3,2,1,12,11,10],[9,10,11],[7,3,4,5,0,1,12]] (by decide +kernel)
    [board239] (by rfl) ⟨excluded239, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded237 : Excluded 13 board237 :=
  WitnessRoutes.split 13 board237 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[3,2,0],[3,2,1],[5,0,2],[3,7,6],[5,6,7],[3,7,8],[3,2,1,12,11,10,9],[3,2,0,1,12,11,10],[5,6,7,8,9,10,11],[3,7,6,5,0,1,12]] (by decide +kernel)
    [board238] (by rfl) ⟨excluded238, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded229 : Excluded 13 board229 :=
  WitnessRoutes.split 13 board229 ⟨3, by decide⟩ [[2,0,1,12,11,10,9,8,7,6,5,4,3]] [[2,1,0],[2,0,1],[2,0,5],[4,5,6],[2,1,0,5,6,7,8],[2,0,1,12,11,10,9],[4,5,0,1,12,11,10],[4,5,0,2,1,12,11],[2,1,12]] (by decide +kernel)
    [board230, board237] (by rfl) ⟨excluded230, ⟨excluded237, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded218 : Excluded 13 board218 :=
  WitnessRoutes.split 13 board218 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,4,3,2,0,1]] [[0,2,3],[0,5,4],[2,0,5],[0,5,6],[0,2,3,4,5,6,7],[2,3,4,5,6,7,8],[2,0,5,6,7,8,9],[0,5,6,7,8,9,10]] (by decide +kernel)
    [board219, board220, board229] (by rfl) ⟨excluded219, ⟨excluded220, ⟨excluded229, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded241 : Excluded 13 board241 :=
  copy 13 board67 board241 0xc5a928398a418801 (by decide +kernel) excluded67
set_option maxRecDepth 10000 in
private theorem excluded245 : Excluded 13 board245 :=
  WitnessRoutes.split 13 board245 ⟨4, by decide⟩ [[3,2,0,1,12,11,10,9,8,7,6,5,4]] [[3,2,1],[5,6,7],[3,2,0,1,12,11,10],[3,2,0,1,9,10,11],[3,2,1,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded246 : Excluded 13 board246 :=
  WitnessRoutes.split 13 board246 ⟨3, by decide⟩ [[0,1,2,12,11,10,9,8,7,6,5,4,3]] [[2,12,11,10,9,8,7],[2,0,6,7,8,9,10],[2,12,11],[2,0,1,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded247 : Excluded 13 board247 :=
  WitnessRoutes.split 13 board247 ⟨11, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,12,11]] [[12,10,9,8,7,6,0],[10,9,1],[10,9,8,7,6,0,2],[12,10,9,1,0,2,3],[10,9,1,0,2,3,4],[10,9,1,2,0,6,7]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded244 : Excluded 13 board244 :=
  WitnessRoutes.split 13 board244 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,0],[11,10,9,1,0,2,3],[11,10,9,1,2,3,4],[11,10,9,1,0,6,7]] (by decide +kernel)
    [board245, board246, board247] (by rfl) ⟨excluded245, ⟨excluded246, ⟨excluded247, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded248 : Excluded 13 board248 :=
  WitnessRoutes.split 13 board248 ⟨4, by decide⟩ [[3,2,0,1,9,10,11,12,8,7,6,5,4]] [[3,2,0],[3,2,1],[5,6,7,8,9,1,2],[5,6,7],[3,2,1,0,6,7,8],[3,2,0,6,7,8,9],[5,6,0,2,1,9,10],[3,2,0,1,9,10,11],[3,2,0,1,9,8,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded243 : Excluded 13 board243 :=
  WitnessRoutes.split 13 board243 ⟨8, by decide⟩ [[12,11,10,9,1,0,2,3,4,5,6,7,8]] [[7,6,0],[7,6,5,4,3,2,1],[9,1,2],[9,1,0,6,5,4,3],[7,6,0,1,2,3,4],[7,6,0,2,1,9,10],[9,10,11]] (by decide +kernel)
    [board244, board248] (by rfl) ⟨excluded244, ⟨excluded248, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded249 : Excluded 13 board249 :=
  WitnessRoutes.split 13 board249 ⟨8, by decide⟩ [[12,11,10,9,5,4,3,2,1,0,6,7,8]] [[7,6,0],[9,1,2],[7,6,5,9,1,2,3],[9,5,4],[9,5,6],[7,6,0,2,1,9,10],[9,10,11],[7,6,5,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded242 : Excluded 13 board242 :=
  WitnessRoutes.split 13 board242 ⟨5, by decide⟩ [[12,11,10,9,8,7,6,0,1,2,3,4,5]] [[6,7,8,9,1,2,0],[6,0,1],[4,3,2],[6,7,8,9,1,2,3],[4,3,2,1,0,6,7],[6,7,8],[4,3,2,0,1,9,10],[4,3,2,1,9,10,11],[6,0,1,9,10,11,12]] (by decide +kernel)
    [board243, board249] (by rfl) ⟨excluded243, ⟨excluded249, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded253 : Excluded 13 board253 :=
  copy 13 board242 board253 0xc5a928398a418820 (by decide +kernel) excluded242
set_option maxRecDepth 10000 in
private theorem excluded252 : Excluded 13 board252 :=
  WitnessRoutes.split 13 board252 ⟨9, by decide⟩ [[10,11,12,1,0,2,3,4,5,6,7,8,9]] [[8,7,3,4,5,6,0],[8,7,6,5,4,3,2],[8,7,3],[8,7,6,0,2,3,4],[8,7,3,2,0,6,5],[8,7,6],[8,7,3,2,1,12,11],[10,11,12]] (by decide +kernel)
    [board253] (by rfl) ⟨excluded253, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded254 : Excluded 13 board254 :=
  WitnessRoutes.split 13 board254 ⟨9, by decide⟩ [[10,11,12,1,0,2,3,4,5,6,7,8,9]] [[8,7,11,12,1,2,0],[10,11,7,6,0,2,1],[8,7,6,5,4,3,2],[8,7,6,0,1,2,3],[8,7,6,0,2,3,4],[10,11,12,1,0,6,5],[8,7,6],[8,7,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded251 : Excluded 13 board251 :=
  WitnessRoutes.split 13 board251 ⟨7, by decide⟩ [[2,3,4,5,6,0,1,12,11,10,9,8,7]] [[6,5,4,3,2,1,0],[6,0,1],[6,0,2],[6,5,4],[6,0,1,2,3,4,5],[6,0,1,12,11,10,9],[8,9,10],[6,5,4,3,2,1,12]] (by decide +kernel)
    [board252, board254] (by rfl) ⟨excluded252, ⟨excluded254, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded255 : Excluded 13 board255 :=
  copy 13 board242 board255 0x952d88398a418820 (by decide +kernel) excluded242
set_option maxRecDepth 10000 in
private theorem excluded250 : Excluded 13 board250 :=
  WitnessRoutes.split 13 board250 ⟨8, by decide⟩ [[7,6,5,4,3,2,0,1,12,11,10,9,8]] [[7,6,0],[7,6,5,4,3,2,1],[9,10,11,12,1,0,2],[9,10,11,12,1,2,3],[7,6,0,1,2,3,4],[7,6,5],[9,10,11,12,1,0,6],[7,6,0,1,12,11,10],[9,10,11]] (by decide +kernel)
    [board251, board255] (by rfl) ⟨excluded251, ⟨excluded255, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded240 : Excluded 13 board240 :=
  WitnessRoutes.split 13 board240 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,4,3,2,0,1]] [[0,2,3],[2,3,4],[0,6,5],[2,0,6],[0,6,7],[2,3,4,5,6,7,8],[2,0,6,7,8,9,10],[0,6,7,8,9,10,11]] (by decide +kernel)
    [board241, board242, board250] (by rfl) ⟨excluded241, ⟨excluded242, ⟨excluded250, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded257 : Excluded 13 board257 :=
  copy 13 board131 board257 0xc5a928398a418801 (by decide +kernel) excluded131
set_option maxRecDepth 10000 in
private theorem excluded258 : Excluded 13 board258 :=
  copy 13 board242 board258 0xc5a928398a418801 (by decide +kernel) excluded242
set_option maxRecDepth 10000 in
private theorem excluded261 : Excluded 13 board261 :=
  copy 13 board240 board261 0x3214c74254b60440 (by decide +kernel) excluded240
set_option maxRecDepth 10000 in
private theorem excluded262 : Excluded 13 board262 :=
  copy 13 board218 board262 0x8398a4188204a98b (by decide +kernel) excluded218
set_option maxRecDepth 10000 in
private theorem excluded260 : Excluded 13 board260 :=
  WitnessRoutes.split 13 board260 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,0],[11,1,2],[11,10,9,0,1,2,3],[11,10,9,0,2,3,4],[11,1,0,2,3,4,5],[11,1,0,9,8,7,6],[11,1,2,0,9,8,7]] (by decide +kernel)
    [board261, board262] (by rfl) ⟨excluded261, ⟨excluded262, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded263 : Excluded 13 board263 :=
  WitnessRoutes.split 13 board263 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,0],[11,10,8,9,0,2,1],[11,1,2],[11,10,8,9,0,2,3],[11,10,8,7,6,5,4],[11,1,0,2,3,4,5],[11,1,0,9,8,7,6],[11,1,0,9,10,8,7],[11,10,8],[11,10,9],[11,1,2,0,9,8,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded264 : Excluded 13 board264 :=
  copy 13 board237 board264 0x3214c74316a48041 (by decide +kernel) excluded237
set_option maxRecDepth 10000 in
private theorem excluded259 : Excluded 13 board259 :=
  WitnessRoutes.split 13 board259 ⟨8, by decide⟩ [[12,11,10,9,0,1,2,3,4,5,6,7,8]] [[7,6,5,4,3,2,0],[9,0,1],[9,0,2],[9,10,11,1,0,2,3],[9,10,11,1,2,3,4],[7,6,5],[9,0,2,3,4,5,6],[9,10,11]] (by decide +kernel)
    [board260, board263, board264] (by rfl) ⟨excluded260, ⟨excluded263, ⟨excluded264, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded265 : Excluded 13 board265 :=
  copy 13 board250 board265 0x3214c74254b60440 (by decide +kernel) excluded250
set_option maxRecDepth 10000 in
private theorem excluded256 : Excluded 13 board256 :=
  WitnessRoutes.split 13 board256 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,4,3,2,0,1]] [[0,2,3],[2,3,4],[2,0,9,8,7,6,5],[0,2,3,4,5,6,7],[0,9,8],[2,0,9],[0,9,10]] (by decide +kernel)
    [board257, board258, board259, board265] (by rfl) ⟨excluded257, ⟨excluded258, ⟨excluded259, ⟨excluded265, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded267 : Excluded 13 board267 :=
  copy 13 board151 board267 0xc5a928398a418801 (by decide +kernel) excluded151
set_option maxRecDepth 10000 in
private theorem excluded268 : Excluded 13 board268 :=
  copy 13 board229 board268 0x3214c74254b60440 (by decide +kernel) excluded229
set_option maxRecDepth 10000 in
private theorem excluded266 : Excluded 13 board266 :=
  WitnessRoutes.split 13 board266 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,4,3,2,0,1]] [[0,2,3],[2,3,4],[0,10,9,8,7,6,5],[2,0,10,9,8,7,6],[0,2,3,4,5,6,7],[2,3,4,5,6,7,8],[0,10,9],[2,0,10],[0,10,11]] (by decide +kernel)
    [board267, board268] (by rfl) ⟨excluded267, ⟨excluded268, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded270 : Excluded 13 board270 :=
  copy 13 board189 board270 0xc5a928398a418801 (by decide +kernel) excluded189
set_option maxRecDepth 10000 in
private theorem excluded271 : Excluded 13 board271 :=
  copy 13 board220 board271 0xc5a928398a418801 (by decide +kernel) excluded220
set_option maxRecDepth 10000 in
private theorem excluded272 : Excluded 13 board272 :=
  copy 13 board259 board272 0xc5a928398a418801 (by decide +kernel) excluded259
set_option maxRecDepth 10000 in
private theorem excluded269 : Excluded 13 board269 :=
  WitnessRoutes.split 13 board269 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,4,3,2,0,1]] [[0,2,3],[2,3,4],[0,11,10,9,8,7,6],[0,2,3,4,5,6,7],[2,3,4,5,6,7,8],[0,11,10],[2,0,11],[0,11,12]] (by decide +kernel)
    [board270, board271, board272] (by rfl) ⟨excluded270, ⟨excluded271, ⟨excluded272, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded278 : Excluded 13 board278 :=
  copy 13 board233 board278 0xc5a928398a418801 (by decide +kernel) excluded233
set_option maxRecDepth 10000 in
private theorem excluded277 : Excluded 13 board277 :=
  WitnessRoutes.split 13 board277 ⟨1, by decide⟩ [[0,12,11,10,9,8,7,6,5,4,3,2,1]] [[2,0,12,11,10,8,9],[2,3,4,6,7,8,10],[0,12,11],[2,0,12]] (by decide +kernel)
    [board278] (by rfl) ⟨excluded278, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded276 : Excluded 13 board276 :=
  WitnessRoutes.split 13 board276 ⟨8, by decide⟩ [[9,10,11,12,0,1,2,3,4,5,6,7,8]] [[7,6,4,3,2,1,0],[7,6,4,3,2,0,1],[7,6,5],[9,10,11],[7,6,4,3,2,0,12]] (by decide +kernel)
    [board277] (by rfl) ⟨excluded277, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded280 : Excluded 13 board280 :=
  copy 13 board210 board280 0xa5b00110c8531d28 (by decide +kernel) excluded210
set_option maxRecDepth 10000 in
private theorem excluded279 : Excluded 13 board279 :=
  WitnessRoutes.split 13 board279 ⟨8, by decide⟩ [[10,11,12,0,1,2,3,4,5,6,7,9,8]] [[7,6,4,3,2,1,0],[7,6,4,3,2,0,1],[7,6,5],[9,7,6],[7,9,10],[9,10,11],[7,6,4,3,2,0,12]] (by decide +kernel)
    [board280] (by rfl) ⟨excluded280, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded275 : Excluded 13 board275 :=
  WitnessRoutes.split 13 board275 ⟨7, by decide⟩ [[8,9,10,11,12,0,1,2,3,4,5,6,7]] [[6,5,4,3,2,1,0],[6,5,4,3,2,0,1],[6,4,5],[8,9,10],[6,4,3,2,0,12,11],[6,4,3,2,1,0,12]] (by decide +kernel)
    [board276, board279] (by rfl) ⟨excluded276, ⟨excluded279, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded282 : Excluded 13 board282 :=
  WitnessRoutes.split 13 board282 ⟨11, by decide⟩ [[12,0,1,2,3,4,5,6,7,8,9,10,11]] [[10,9,8,4,3,2,0],[12,0,1],[12,0,2,3,4,5,6],[10,9,8,4,5,6,7],[10,9,8],[12,0,2,3,4,8,9]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded281 : Excluded 13 board281 :=
  WitnessRoutes.split 13 board281 ⟨5, by decide⟩ [[4,3,2,1,0,12,11,10,9,8,7,6,5]] [[4,8,9,10,11,12,0],[6,7,8,4,3,2,1],[4,8,7],[6,7,8],[4,8,9],[4,3,2,0,12,11,10],[4,3,2,1,0,12,11],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board282] (by rfl) ⟨excluded282, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded283 : Excluded 13 board283 :=
  copy 13 board218 board283 0x531d0952d8418820 (by decide +kernel) excluded218
set_option maxRecDepth 10000 in
private theorem excluded274 : Excluded 13 board274 :=
  WitnessRoutes.split 13 board274 ⟨4, by decide⟩ [[3,2,1,0,12,11,10,9,8,7,6,5,4]] [[3,2,0],[3,2,1],[5,6,7],[3,2,0,12,11,10,9],[3,2,1,0,12,11,10],[5,6,7,8,9,10,11]] (by decide +kernel)
    [board275, board281, board283] (by rfl) ⟨excluded275, ⟨excluded281, ⟨excluded283, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded284 : Excluded 13 board284 :=
  copy 13 board269 board284 0x11018b5250731483 (by decide +kernel) excluded269
set_option maxRecDepth 10000 in
private theorem excluded285 : Excluded 13 board285 :=
  copy 13 board256 board285 0x6290674254b60022 (by decide +kernel) excluded256
set_option maxRecDepth 10000 in
private theorem excluded286 : Excluded 13 board286 :=
  copy 13 board218 board286 0xa4a0e62906b60022 (by decide +kernel) excluded218
set_option maxRecDepth 10000 in
private theorem excluded273 : Excluded 13 board273 :=
  WitnessRoutes.split 13 board273 ⟨3, by decide⟩ [[1,2,0,12,11,10,9,8,7,6,5,4,3]] [[2,1,0],[2,0,1],[4,5,6],[2,0,12,11,10,9,8],[2,1,0,12,11,10,9],[4,5,6,7,8,9,10],[2,0,12]] (by decide +kernel)
    [board274, board284, board285, board286] (by rfl) ⟨excluded274, ⟨excluded284, ⟨excluded285, ⟨excluded286, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded1 : Excluded 13 board1 :=
  WitnessRoutes.split 13 board1 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[2,3,4],[1,2,3,4,5,6,7],[2,3,4,5,6,7,8]] (by decide +kernel)
    [board2, board218, board240, board256, board266, board269, board273] (by rfl) ⟨excluded2, ⟨excluded218, ⟨excluded240, ⟨excluded256, ⟨excluded266, ⟨excluded269, ⟨excluded273, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded291 : Excluded 13 board291 :=
  WitnessRoutes.split 13 board291 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,0,4,3,2,6,5],[1,2,6],[1,0,4,3,2,6,7],[1,0,4,5,6,7,8],[11,10,9],[1,2,6,7,8,9,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded293 : Excluded 13 board293 :=
  copy 13 board1 board293 0x21900162d4941cc5 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded295 : Excluded 13 board295 :=
  copy 13 board1 board295 0xb0432156a4a0e6 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded294 : Excluded 13 board294 :=
  WitnessRoutes.split 13 board294 ⟨6, by decide⟩ [[0,1,12,2,3,4,5,11,10,9,8,7,6]] [[7,8,9],[5,11,10],[5,4,0,1,2,12,11],[5,11,12]] (by decide +kernel)
    [board295] (by rfl) ⟨excluded295, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded292 : Excluded 13 board292 :=
  WitnessRoutes.split 13 board292 ⟨5, by decide⟩ [[2,3,4,0,1,12,11,10,9,8,7,6,5]] [[6,7,8],[4,0,1,12,11,10,9],[4,0,1,2,12,11,10],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board293, board294] (by rfl) ⟨excluded293, ⟨excluded294, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded290 : Excluded 13 board290 :=
  WitnessRoutes.split 13 board290 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[3,4,5],[1,12,11,10,9,8,7],[1,0,4,5,6,7,8],[3,4,5,6,7,8,9],[3,4,0,1,12,11,10],[1,12,11]] (by decide +kernel)
    [board291, board292] (by rfl) ⟨excluded291, ⟨excluded292, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded296 : Excluded 13 board296 :=
  copy 13 board290 board296 0xc5a928398a400443 (by decide +kernel) excluded290
set_option maxRecDepth 10000 in
private theorem excluded298 : Excluded 13 board298 :=
  copy 13 board290 board298 0x74254b618a418820 (by decide +kernel) excluded290
set_option maxRecDepth 10000 in
private theorem excluded299 : Excluded 13 board299 :=
  copy 13 board290 board299 0x74254b618a400443 (by decide +kernel) excluded290
set_option maxRecDepth 10000 in
private theorem excluded300 : Excluded 13 board300 :=
  copy 13 board1 board300 0x88642998b52507 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded302 : Excluded 13 board302 :=
  copy 13 board1 board302 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded301 : Excluded 13 board301 :=
  WitnessRoutes.split 13 board301 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,6,5,4,0,1,2],[7,6,5],[7,12,6],[7,12,11],[7,6,12]] (by decide +kernel)
    [board302] (by rfl) ⟨excluded302, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded297 : Excluded 13 board297 :=
  WitnessRoutes.split 13 board297 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10,11,12,6,5],[8,9,10],[6,12,11]] (by decide +kernel)
    [board298, board299, board300, board301] (by rfl) ⟨excluded298, ⟨excluded299, ⟨excluded300, ⟨excluded301, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded304 : Excluded 13 board304 :=
  copy 13 board301 board304 0x84a96c398a418820 (by decide +kernel) excluded301
set_option maxRecDepth 10000 in
private theorem excluded305 : Excluded 13 board305 :=
  copy 13 board1 board305 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded306 : Excluded 13 board306 :=
  WitnessRoutes.split 13 board306 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,5,4,0,1],[8,7,6,5,4,3,2],[10,11,12,8,7,6,5],[8,7,6],[8,12,7],[8,12,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded303 : Excluded 13 board303 :=
  WitnessRoutes.split 13 board303 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,6,5,4,0,1,2],[7,6,5],[7,12,11]] (by decide +kernel)
    [board304, board305, board306] (by rfl) ⟨excluded304, ⟨excluded305, ⟨excluded306, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded308 : Excluded 13 board308 :=
  copy 13 board306 board308 0x952d88398a418820 (by decide +kernel) excluded306
set_option maxRecDepth 10000 in
private theorem excluded307 : Excluded 13 board307 :=
  WitnessRoutes.split 13 board307 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,5,4,0,1],[8,7,6,5,4,3,2],[10,11,12,8,7,6,5],[8,7,6],[8,12,11],[10,11,12]] (by decide +kernel)
    [board308] (by rfl) ⟨excluded308, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded309 : Excluded 13 board309 :=
  copy 13 board1 board309 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded289 : Excluded 13 board289 :=
  WitnessRoutes.split 13 board289 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board290, board296, board297, board303, board307, board309] (by rfl) ⟨excluded290, ⟨excluded296, ⟨excluded297, ⟨excluded303, ⟨excluded307, ⟨excluded309, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded312 : Excluded 13 board312 :=
  copy 13 board292 board312 0x531d0952d8101062 (by decide +kernel) excluded292
set_option maxRecDepth 10000 in
private theorem excluded314 : Excluded 13 board314 :=
  copy 13 board294 board314 0x53316a4a0e101062 (by decide +kernel) excluded294
set_option maxRecDepth 10000 in
private theorem excluded315 : Excluded 13 board315 :=
  copy 13 board1 board315 0x88642998b52507 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded317 : Excluded 13 board317 :=
  copy 13 board1 board317 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded316 : Excluded 13 board316 :=
  WitnessRoutes.split 13 board316 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,3,4,0,1],[7,6,5],[7,12,6],[7,12,11],[7,6,12]] (by decide +kernel)
    [board317] (by rfl) ⟨excluded317, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded313 : Excluded 13 board313 :=
  WitnessRoutes.split 13 board313 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10,11,12,6,5],[8,9,10],[6,12,11]] (by decide +kernel)
    [board314, board315, board316] (by rfl) ⟨excluded314, ⟨excluded315, ⟨excluded316, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded319 : Excluded 13 board319 :=
  copy 13 board316 board319 0x84a96c398a418820 (by decide +kernel) excluded316
set_option maxRecDepth 10000 in
private theorem excluded320 : Excluded 13 board320 :=
  copy 13 board1 board320 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded321 : Excluded 13 board321 :=
  WitnessRoutes.split 13 board321 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,5,3,2,1],[10,11,12,8,7,6,5],[8,7,6],[8,12,7],[8,12,11],[8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded318 : Excluded 13 board318 :=
  WitnessRoutes.split 13 board318 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,3,4,0,1],[7,6,5],[7,12,11]] (by decide +kernel)
    [board319, board320, board321] (by rfl) ⟨excluded319, ⟨excluded320, ⟨excluded321, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded323 : Excluded 13 board323 :=
  copy 13 board321 board323 0x952d88398a418820 (by decide +kernel) excluded321
set_option maxRecDepth 10000 in
private theorem excluded322 : Excluded 13 board322 :=
  WitnessRoutes.split 13 board322 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,7,6,5,3,2,1],[10,11,12,8,7,6,5],[8,7,6],[8,12,11],[10,11,12]] (by decide +kernel)
    [board323] (by rfl) ⟨excluded323, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded324 : Excluded 13 board324 :=
  copy 13 board1 board324 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded311 : Excluded 13 board311 :=
  WitnessRoutes.split 13 board311 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board312, board313, board318, board322, board324] (by rfl) ⟨excluded312, ⟨excluded313, ⟨excluded318, ⟨excluded322, ⟨excluded324, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded327 : Excluded 13 board327 :=
  copy 13 board1 board327 0x898b5250731483 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded326 : Excluded 13 board326 :=
  WitnessRoutes.split 13 board326 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,2,1],[11,2,3],[11,2,1,0,4,3,5],[11,2,1,0,4,5,6],[11,2,3,4,5,6,7],[11,2,3,5,6,7,8],[11,10,9]] (by decide +kernel)
    [board327] (by rfl) ⟨excluded327, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded328 : Excluded 13 board328 :=
  copy 13 board1 board328 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded325 : Excluded 13 board325 :=
  WitnessRoutes.split 13 board325 ⟨10, by decide⟩ [[12,11,2,1,0,4,3,5,6,7,8,9,10]] [[11,2,1],[9,8,7,6,5,3,2],[11,2,3],[11,2,1,0,4,3,5],[11,2,1,0,4,5,6],[9,8,7],[11,2,3,5,6,7,8]] (by decide +kernel)
    [board326, board328] (by rfl) ⟨excluded326, ⟨excluded328, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded329 : Excluded 13 board329 :=
  copy 13 board230 board329 0x63a12a5b041010a3 (by decide +kernel) excluded230
set_option maxRecDepth 10000 in
private theorem excluded310 : Excluded 13 board310 :=
  WitnessRoutes.split 13 board310 ⟨2, by decide⟩ [[12,11,10,9,8,7,6,5,3,4,0,1,2]] [[3,4,5],[3,5,6],[1,0,4,3,5,6,7],[1,0,4,5,6,7,8],[3,4,5,6,7,8,9],[3,5,6,7,8,9,10]] (by decide +kernel)
    [board311, board325, board329] (by rfl) ⟨excluded311, ⟨excluded325, ⟨excluded329, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded333 : Excluded 13 board333 :=
  WitnessRoutes.split 13 board333 ⟨5, by decide⟩ [[3,4,0,1,2,12,11,10,9,8,7,6,5]] [[4,3,2],[4,0,1,6,7,8,3],[4,0,1,2,3,8,9],[4,0,1,2,12,11,10],[6,7,8,3,2,12,11],[4,3,8,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded332 : Excluded 13 board332 :=
  WitnessRoutes.split 13 board332 ⟨1, by decide⟩ [[3,2,12,11,10,9,8,7,6,5,4,0,1]] [[0,4,3],[0,4,5],[0,4,5,6,7,8,9],[0,4,3,2,12,11,10],[2,12,11],[2,3,8,9,10,11,12]] (by decide +kernel)
    [board333] (by rfl) ⟨excluded333, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded335 : Excluded 13 board335 :=
  copy 13 board332 board335 0xc5a928398a418820 (by decide +kernel) excluded332
set_option maxRecDepth 10000 in
private theorem excluded334 : Excluded 13 board334 :=
  WitnessRoutes.split 13 board334 ⟨2, by decide⟩ [[3,12,11,10,9,8,7,6,5,4,0,1,2]] [[3,4,5],[1,0,4,3,8,7,6],[3,8,9],[1,0,4,3,8,9,10],[3,12,11]] (by decide +kernel)
    [board335] (by rfl) ⟨excluded335, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded336 : Excluded 13 board336 :=
  WitnessRoutes.split 13 board336 ⟨9, by decide⟩ [[7,8,3,2,1,0,4,5,6,12,11,10,9]] [[8,7,6,5,4,0,1],[8,3,2],[10,11,12,6,5,4,3],[8,3,2,1,0,4,5],[8,3,4,5,6,12,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded337 : Excluded 13 board337 :=
  copy 13 board1 board337 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded331 : Excluded 13 board331 :=
  WitnessRoutes.split 13 board331 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,3,2,1],[11,10,9,8,3,4,5],[11,10,9]] (by decide +kernel)
    [board332, board334, board336, board337] (by rfl) ⟨excluded332, ⟨excluded334, ⟨excluded336, ⟨excluded337, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded339 : Excluded 13 board339 :=
  WitnessRoutes.split 13 board339 ⟨2, by decide⟩ [[3,12,11,10,9,8,7,6,5,4,0,1,2]] [[3,4,5],[1,7,6],[3,8,7],[3,8,9],[1,0,4,3,8,9,10],[3,12,11],[1,7,6,5,4,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded341 : Excluded 13 board341 :=
  copy 13 board289 board341 0x53316a4a0e101062 (by decide +kernel) excluded289
set_option maxRecDepth 10000 in
private theorem excluded340 : Excluded 13 board340 :=
  WitnessRoutes.split 13 board340 ⟨2, by decide⟩ [[0,1,7,8,9,10,11,12,6,5,4,3,2]] [[3,4,5],[1,7,6],[3,8,7],[1,7,8],[3,8,9],[1,0,4,3,8,9,10],[1,0,4,5,6,12,11],[1,7,8,9,10,11,12]] (by decide +kernel)
    [board341] (by rfl) ⟨excluded341, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded342 : Excluded 13 board342 :=
  WitnessRoutes.split 13 board342 ⟨6, by decide⟩ [[7,12,11,10,9,8,3,2,1,0,4,5,6]] [[7,1,2],[5,4,3],[7,8,9],[7,1,2,3,8,9,10],[7,12,11],[5,4,3,2,1,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded343 : Excluded 13 board343 :=
  WitnessRoutes.split 13 board343 ⟨9, by decide⟩ [[0,1,2,3,4,5,6,7,8,12,11,10,9]] [[8,3,2],[8,3,2,1,0,4,5],[8,7,6],[8,12,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded344 : Excluded 13 board344 :=
  copy 13 board1 board344 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded338 : Excluded 13 board338 :=
  WitnessRoutes.split 13 board338 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,1,2],[11,10,9,8,3,4,5],[11,10,9]] (by decide +kernel)
    [board339, board340, board342, board343, board344] (by rfl) ⟨excluded339, ⟨excluded340, ⟨excluded342, ⟨excluded343, ⟨excluded344, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded347 : Excluded 13 board347 :=
  WitnessRoutes.split 13 board347 ⟨1, by decide⟩ [[0,4,5,6,7,8,9,10,11,12,3,2,1]] [[0,4,3],[0,4,5],[0,4,3,12,11,10,9],[0,4,3,8,7,9,10],[0,4,3,8,9,10,11],[2,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded348 : Excluded 13 board348 :=
  WitnessRoutes.split 13 board348 ⟨1, by decide⟩ [[0,4,5,6,7,9,10,11,12,8,3,2,1]] [[0,4,5],[2,3,8],[0,4,3,8,7,9,10],[0,4,3,8,9,10,11],[0,4,5,6,7,8,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded349 : Excluded 13 board349 :=
  copy 13 board1 board349 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded346 : Excluded 13 board346 :=
  WitnessRoutes.split 13 board346 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,3,2,1],[11,10,9,7,8,3,2],[11,10,9,8,3,4,5],[11,10,9]] (by decide +kernel)
    [board347, board348, board349] (by rfl) ⟨excluded347, ⟨excluded348, ⟨excluded349, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded350 : Excluded 13 board350 :=
  copy 13 board1 board350 0x88642998b52507 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded345 : Excluded 13 board345 :=
  WitnessRoutes.split 13 board345 ⟨6, by decide⟩ [[12,11,10,9,7,8,3,2,1,0,4,5,6]] [[7,9,8,3,4,0,1],[7,8,3,4,0,1,2],[5,4,3],[7,9,8],[7,8,9],[7,9,10],[5,4,3,8,9,10,11]] (by decide +kernel)
    [board346, board350] (by rfl) ⟨excluded346, ⟨excluded350, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded353 : Excluded 13 board353 :=
  WitnessRoutes.split 13 board353 ⟨1, by decide⟩ [[0,4,5,6,7,8,9,10,11,12,3,2,1]] [[0,4,3],[0,4,5],[0,4,3,12,11,7,6],[2,3,8,9,10,11,7],[0,4,3,12,11,10,9],[2,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded354 : Excluded 13 board354 :=
  copy 13 board1 board354 0xa4a0620808531d6c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded352 : Excluded 13 board352 :=
  WitnessRoutes.split 13 board352 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,7,6,5,4,0,1],[11,7,6,5,4,3,2],[11,10,9,8,3,4,5],[11,7,6],[11,7,8],[11,10,9]] (by decide +kernel)
    [board353, board354] (by rfl) ⟨excluded353, ⟨excluded354, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded355 : Excluded 13 board355 :=
  WitnessRoutes.split 13 board355 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,7,6,5,4,0,1],[11,7,6,5,4,3,2],[11,10,5,6,7,8,3],[11,10,5],[11,7,6],[11,10,5,4,3,8,7],[11,7,8],[11,10,9],[11,7,8,3,4,5,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded356 : Excluded 13 board356 :=
  copy 13 board1 board356 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded351 : Excluded 13 board351 :=
  WitnessRoutes.split 13 board351 ⟨10, by decide⟩ [[12,11,7,6,5,4,0,1,2,3,8,9,10]] [[11,7,6,5,4,0,1],[9,8,3,4,0,1,2],[9,8,3],[11,7,6],[9,8,7],[11,7,8]] (by decide +kernel)
    [board352, board355, board356] (by rfl) ⟨excluded352, ⟨excluded355, ⟨excluded356, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded359 : Excluded 13 board359 :=
  WitnessRoutes.split 13 board359 ⟨1, by decide⟩ [[0,4,5,6,7,12,11,10,9,8,3,2,1]] [[0,4,5],[0,4,5,11,12,7,6],[2,3,4,5,11,12,7],[2,3,8],[0,4,5,6,7,8,9],[2,3,8,7,12,11,10],[0,4,3,8,7,12,11],[2,3,4,5,6,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded358 : Excluded 13 board358 :=
  WitnessRoutes.split 13 board358 ⟨5, by decide⟩ [[4,0,1,2,3,8,9,10,11,12,7,6,5]] [[4,0,1],[4,0,1,2,3,8,7],[4,3,8],[4,0,1,2,3,8,9],[4,3,8,7,12,11,10],[6,7,12]] (by decide +kernel)
    [board359] (by rfl) ⟨excluded359, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded357 : Excluded 13 board357 :=
  WitnessRoutes.split 13 board357 ⟨2, by decide⟩ [[3,8,9,10,11,12,7,6,5,4,0,1,2]] [[3,4,5],[1,0,4,3,8,7,6],[3,8,7],[1,0,4,5,6,7,8],[3,8,9],[1,0,4,3,8,9,10],[3,4,5,6,7,12,11],[1,0,4,3,8,7,12]] (by decide +kernel)
    [board358] (by rfl) ⟨excluded358, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded330 : Excluded 13 board330 :=
  WitnessRoutes.split 13 board330 ⟨7, by decide⟩ [[12,11,10,9,8,3,2,1,0,4,5,6,7]] [[8,3,2],[6,5,4,0,1,2,3],[8,3,2,1,0,4,5],[8,9,10]] (by decide +kernel)
    [board331, board338, board345, board351, board357] (by rfl) ⟨excluded331, ⟨excluded338, ⟨excluded345, ⟨excluded351, ⟨excluded357, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded362 : Excluded 13 board362 :=
  WitnessRoutes.split 13 board362 ⟨1, by decide⟩ [[3,2,12,11,10,9,8,7,6,5,4,0,1]] [[0,4,3],[0,4,5],[0,4,3,9,8,7,6],[2,12,11,10,9,8,7],[0,4,3,2,12,11,10],[2,12,11],[0,4,3,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded364 : Excluded 13 board364 :=
  WitnessRoutes.split 13 board364 ⟨2, by decide⟩ [[3,12,11,10,9,8,7,6,5,4,0,1,2]] [[3,4,5],[1,10,9,3,4,5,6],[1,0,4,3,9,8,7],[3,9,10],[1,10,11],[3,4,0,1,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded363 : Excluded 13 board363 :=
  WitnessRoutes.split 13 board363 ⟨10, by decide⟩ [[11,12,3,2,1,0,4,5,6,7,8,9,10]] [[9,3,2],[11,12,3],[9,3,2,1,0,4,5],[11,12,3,9,8,7,6],[9,8,7],[9,3,12]] (by decide +kernel)
    [board364] (by rfl) ⟨excluded364, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded366 : Excluded 13 board366 :=
  WitnessRoutes.split 13 board366 ⟨1, by decide⟩ [[2,3,9,8,7,12,11,10,6,5,4,0,1]] [[0,4,3],[0,4,5],[0,4,3,9,8,7,6],[2,3,9,8,7,6,10],[0,4,5,6,7,12,11],[0,4,3,9,8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded365 : Excluded 13 board365 :=
  WitnessRoutes.split 13 board365 ⟨6, by decide⟩ [[8,7,12,11,10,9,3,2,1,0,4,5,6]] [[7,8,9,3,4,0,1],[7,12,11,10,9,3,2],[5,4,3],[7,12,11],[5,4,3,9,8,7,12]] (by decide +kernel)
    [board366] (by rfl) ⟨excluded366, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded367 : Excluded 13 board367 :=
  copy 13 board1 board367 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded361 : Excluded 13 board361 :=
  WitnessRoutes.split 13 board361 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,3,4,0,1],[11,10,9,8,7,6,5],[11,10,9,3,4,5,6]] (by decide +kernel)
    [board362, board363, board365, board367] (by rfl) ⟨excluded362, ⟨excluded363, ⟨excluded365, ⟨excluded367, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded368 : Excluded 13 board368 :=
  copy 13 board330 board368 0xc5a928398a418820 (by decide +kernel) excluded330
set_option maxRecDepth 10000 in
private theorem excluded369 : Excluded 13 board369 :=
  copy 13 board1 board369 0xc5a92310404298e8 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded372 : Excluded 13 board372 :=
  WitnessRoutes.split 13 board372 ⟨6, by decide⟩ [[5,4,0,1,2,3,9,10,11,12,8,7,6]] [[5,4,3,2,1,7,8],[7,8,9],[7,1,0,4,3,9,10],[5,4,3,9,8,12,11],[7,8,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded371 : Excluded 13 board371 :=
  WitnessRoutes.split 13 board371 ⟨2, by decide⟩ [[3,9,10,11,12,8,7,6,5,4,0,1,2]] [[3,4,5],[1,7,6],[1,0,4,3,9,8,7],[1,7,8],[1,7,6,5,4,3,9],[3,9,10],[1,0,4,3,9,10,11],[1,0,4,3,9,8,12]] (by decide +kernel)
    [board372] (by rfl) ⟨excluded372, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded370 : Excluded 13 board370 :=
  WitnessRoutes.split 13 board370 ⟨1, by decide⟩ [[0,4,5,6,7,8,12,11,10,9,3,2,1]] [[0,4,3],[0,4,5],[0,4,3,9,8,7,6],[2,3,4,5,6,7,8],[2,3,9],[2,3,9,8,12,11,10],[0,4,3,9,8,12,11],[0,4,3,9,10,11,12]] (by decide +kernel)
    [board371] (by rfl) ⟨excluded371, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded360 : Excluded 13 board360 :=
  WitnessRoutes.split 13 board360 ⟨8, by decide⟩ [[12,11,10,9,3,2,1,0,4,5,6,7,8]] [[7,6,5,4,3,2,1],[9,3,2],[7,6,5],[7,6,5,4,3,9,10],[9,10,11]] (by decide +kernel)
    [board361, board368, board369, board370] (by rfl) ⟨excluded361, ⟨excluded368, ⟨excluded369, ⟨excluded370, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded375 : Excluded 13 board375 :=
  WitnessRoutes.split 13 board375 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[3,4,5],[1,12,11,3,4,5,6],[1,12,11,10,9,8,7],[1,0,4,5,6,7,8],[1,0,4,3,11,10,9],[3,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded376 : Excluded 13 board376 :=
  copy 13 board1 board376 0xa4a0e62900110d6c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded377 : Excluded 13 board377 :=
  copy 13 board330 board377 0x74254b618a418820 (by decide +kernel) excluded330
set_option maxRecDepth 10000 in
private theorem excluded378 : Excluded 13 board378 :=
  copy 13 board360 board378 0x84a96c398a418820 (by decide +kernel) excluded360
set_option maxRecDepth 10000 in
private theorem excluded374 : Excluded 13 board374 :=
  WitnessRoutes.split 13 board374 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,3,2],[11,3,2,1,0,4,5],[11,3,4,5,6,7,8],[11,10,9]] (by decide +kernel)
    [board375, board376, board377, board378] (by rfl) ⟨excluded375, ⟨excluded376, ⟨excluded377, ⟨excluded378, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded380 : Excluded 13 board380 :=
  copy 13 board1 board380 0xa4a0e62900110d6c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded381 : Excluded 13 board381 :=
  copy 13 board360 board381 0x84a96c398a418820 (by decide +kernel) excluded360
set_option maxRecDepth 10000 in
private theorem excluded382 : Excluded 13 board382 :=
  copy 13 board1 board382 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded379 : Excluded 13 board379 :=
  WitnessRoutes.split 13 board379 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,3,2],[11,3,2,1,0,4,5],[11,10,1,0,4,5,6],[11,3,2,1,10,9,8],[11,10,9]] (by decide +kernel)
    [board380, board381, board382] (by rfl) ⟨excluded380, ⟨excluded381, ⟨excluded382, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded385 : Excluded 13 board385 :=
  copy 13 board1 board385 0xa4a0e62900110d6c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded386 : Excluded 13 board386 :=
  copy 13 board1 board386 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded384 : Excluded 13 board384 :=
  WitnessRoutes.split 13 board384 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,6,5,4,0,1],[11,3,2],[11,3,2,1,0,4,5],[11,3,4,5,6,7,8],[11,10,9]] (by decide +kernel)
    [board385, board386] (by rfl) ⟨excluded385, ⟨excluded386, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded387 : Excluded 13 board387 :=
  WitnessRoutes.split 13 board387 ⟨1, by decide⟩ [[12,11,3,2,7,8,9,10,6,5,4,0,1]] [[0,4,3],[0,4,5],[2,7,6],[0,4,3,11,10,6,7],[2,7,8],[0,4,3,2,7,8,9],[0,4,3,2,7,6,10],[2,3,11],[0,4,5,6,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded388 : Excluded 13 board388 :=
  copy 13 board360 board388 0x84a96c398a418820 (by decide +kernel) excluded360
set_option maxRecDepth 10000 in
private theorem excluded383 : Excluded 13 board383 :=
  WitnessRoutes.split 13 board383 ⟨7, by decide⟩ [[12,11,3,2,1,0,4,5,6,10,9,8,7]] [[6,10,11,3,4,0,1],[6,5,4,0,1,2,3],[8,9,10,11,3,4,5],[6,10,9],[8,9,10],[6,10,11]] (by decide +kernel)
    [board384, board387, board388] (by rfl) ⟨excluded384, ⟨excluded387, ⟨excluded388, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded389 : Excluded 13 board389 :=
  copy 13 board1 board389 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded373 : Excluded 13 board373 :=
  WitnessRoutes.split 13 board373 ⟨10, by decide⟩ [[12,11,3,2,1,0,4,5,6,7,8,9,10]] [[11,3,2],[9,8,7,6,5,4,3],[11,3,2,1,0,4,5],[9,8,7],[11,3,4,5,6,7,8]] (by decide +kernel)
    [board374, board379, board383, board389] (by rfl) ⟨excluded374, ⟨excluded379, ⟨excluded383, ⟨excluded389, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded392 : Excluded 13 board392 :=
  copy 13 board1 board392 0x40044362d4941cc5 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded393 : Excluded 13 board393 :=
  copy 13 board370 board393 0x8398a952d8320022 (by decide +kernel) excluded370
set_option maxRecDepth 10000 in
private theorem excluded394 : Excluded 13 board394 :=
  copy 13 board358 board394 0x941cc552d8320022 (by decide +kernel) excluded358
set_option maxRecDepth 10000 in
private theorem excluded391 : Excluded 13 board391 :=
  WitnessRoutes.split 13 board391 ⟨5, by decide⟩ [[4,0,1,2,3,12,11,10,9,8,7,6,5]] [[4,0,1],[6,7,8],[4,0,1,2,3,12,11],[4,3,12]] (by decide +kernel)
    [board392, board393, board394] (by rfl) ⟨excluded392, ⟨excluded393, ⟨excluded394, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded396 : Excluded 13 board396 :=
  copy 13 board310 board396 0x74254b60c4131480 (by decide +kernel) excluded310
set_option maxRecDepth 10000 in
private theorem excluded398 : Excluded 13 board398 :=
  WitnessRoutes.split 13 board398 ⟨7, by decide⟩ [[1,0,4,5,6,2,3,12,11,10,9,8,7]] [[8,9,10,11,12,3,2],[6,2,3],[6,2,3,12,11,10,9],[8,9,10],[6,5,4,0,1,10,11],[6,2,1,0,4,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded397 : Excluded 13 board397 :=
  WitnessRoutes.split 13 board397 ⟨5, by decide⟩ [[4,0,1,2,3,12,11,10,9,8,7,6,5]] [[4,3,2],[6,2,3],[4,0,1,10,9,8,7],[6,7,8],[4,3,2,6,7,8,9],[6,2,3,4,0,1,10],[4,0,1,2,3,12,11],[4,3,12]] (by decide +kernel)
    [board398] (by rfl) ⟨excluded398, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded395 : Excluded 13 board395 :=
  WitnessRoutes.split 13 board395 ⟨1, by decide⟩ [[0,4,5,6,7,8,9,10,11,12,3,2,1]] [[0,4,3],[0,4,5],[2,6,7],[0,4,3,2,6,7,8],[0,4,3,12,11,10,9],[2,6,5,4,3,12,11],[2,3,12]] (by decide +kernel)
    [board396, board397] (by rfl) ⟨excluded396, ⟨excluded397, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded399 : Excluded 13 board399 :=
  copy 13 board1 board399 0xb52507314800886c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded390 : Excluded 13 board390 :=
  WitnessRoutes.split 13 board390 ⟨2, by decide⟩ [[3,12,11,10,9,8,7,6,5,4,0,1,2]] [[3,4,5],[3,12,11,10,9,8,7],[1,0,4,5,6,7,8],[3,4,5,6,7,8,9],[1,0,4,3,12,11,10],[3,12,11]] (by decide +kernel)
    [board391, board395, board399] (by rfl) ⟨excluded391, ⟨excluded395, ⟨excluded399, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded288 : Excluded 13 board288 :=
  WitnessRoutes.split 13 board288 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,5,4,0,1,2,3]] [[4,0,1],[4,5,6],[2,1,0,4,5,6,7],[4,5,6,7,8,9,10]] (by decide +kernel)
    [board289, board310, board330, board360, board373, board390] (by rfl) ⟨excluded289, ⟨excluded310, ⟨excluded330, ⟨excluded360, ⟨excluded373, ⟨excluded390, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded401 : Excluded 13 board401 :=
  copy 13 board310 board401 0xc5a928398a020c41 (by decide +kernel) excluded310
set_option maxRecDepth 10000 in
private theorem excluded403 : Excluded 13 board403 :=
  copy 13 board325 board403 0xc5a928398a400443 (by decide +kernel) excluded325
set_option maxRecDepth 10000 in
private theorem excluded404 : Excluded 13 board404 :=
  copy 13 board237 board404 0x63a12a5b062080a4 (by decide +kernel) excluded237
set_option maxRecDepth 10000 in
private theorem excluded402 : Excluded 13 board402 :=
  WitnessRoutes.split 13 board402 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,5,4,0,1,2,3]] [[2,1,0],[4,0,1],[4,0,5],[4,5,6],[2,1,0,4,5,6,7],[2,1,0,5,6,7,8],[4,0,5,6,7,8,9],[4,5,6,7,8,9,10],[2,1,11]] (by decide +kernel)
    [board403, board404] (by rfl) ⟨excluded403, ⟨excluded404, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded405 : Excluded 13 board405 :=
  copy 13 board229 board405 0x63a12a5b022190a0 (by decide +kernel) excluded229
set_option maxRecDepth 10000 in
private theorem excluded400 : Excluded 13 board400 :=
  WitnessRoutes.split 13 board400 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,5,0,4,3,2,1]] [[0,4,3],[0,5,4],[0,4,5],[0,5,6],[2,3,4,0,5,6,7],[2,3,4,5,6,7,8],[0,4,5,6,7,8,9],[0,5,6,7,8,9,10]] (by decide +kernel)
    [board401, board402, board405] (by rfl) ⟨excluded401, ⟨excluded402, ⟨excluded405, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded407 : Excluded 13 board407 :=
  copy 13 board330 board407 0xc5a928398a400443 (by decide +kernel) excluded330
set_option maxRecDepth 10000 in
private theorem excluded411 : Excluded 13 board411 :=
  WitnessRoutes.split 13 board411 ⟨1, by decide⟩ [[5,6,7,8,0,4,12,11,10,9,3,2,1]] [[2,3,4],[0,4,5],[0,4,3,9,8,7,6],[0,8,9],[2,3,4,0,8,9,10],[0,8,9,3,4,12,11],[0,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded412 : Excluded 13 board412 :=
  copy 13 board1 board412 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded410 : Excluded 13 board410 :=
  WitnessRoutes.split 13 board410 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,3,2,1,0],[11,10,9,3,4,0,1],[11,10,9,8,0,4,5],[11,10,9,3,4,5,6],[11,10,9]] (by decide +kernel)
    [board411, board412] (by rfl) ⟨excluded411, ⟨excluded412, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded415 : Excluded 13 board415 :=
  copy 13 board1 board415 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded414 : Excluded 13 board414 :=
  WitnessRoutes.split 13 board414 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,3,2,1,0],[11,10,9,3,4,0,1],[11,10,9,7,6,5,4],[11,10,9,8,0,4,5],[11,10,9]] (by decide +kernel)
    [board415] (by rfl) ⟨excluded415, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded413 : Excluded 13 board413 :=
  WitnessRoutes.split 13 board413 ⟨6, by decide⟩ [[12,11,10,9,7,8,0,1,2,3,4,5,6]] [[5,4,0],[5,4,3,9,8,0,1],[7,8,0,1,2,3,4],[7,8,9],[7,9,10],[5,4,0,8,9,10,11],[5,4,3,9,10,11,12]] (by decide +kernel)
    [board414] (by rfl) ⟨excluded414, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded416 : Excluded 13 board416 :=
  WitnessRoutes.split 13 board416 ⟨1, by decide⟩ [[0,8,9,10,11,12,7,6,5,4,3,2,1]] [[2,3,4],[0,4,5],[0,4,3,9,8,7,6],[0,8,7],[2,3,4,5,6,7,8],[0,8,9],[2,3,4,0,8,9,10],[0,4,5,6,7,12,11],[0,4,3,9,8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded409 : Excluded 13 board409 :=
  WitnessRoutes.split 13 board409 ⟨7, by decide⟩ [[12,11,10,9,8,0,1,2,3,4,5,6,7]] [[6,5,4,3,2,1,0],[8,0,1],[6,5,4],[8,0,1,2,3,4,5],[8,9,10],[6,5,4,3,9,10,11]] (by decide +kernel)
    [board410, board413, board416] (by rfl) ⟨excluded410, ⟨excluded413, ⟨excluded416, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded408 : Excluded 13 board408 :=
  WitnessRoutes.split 13 board408 ⟨2, by decide⟩ [[12,11,10,9,3,4,5,6,7,8,0,1,2]] [[3,4,0],[1,0,4],[3,4,5],[3,9,8,0,4,5,6],[1,0,4,3,9,8,7],[1,0,8],[3,4,5,6,7,8,9],[3,9,10],[1,0,4,3,9,10,11],[1,0,8,9,10,11,12]] (by decide +kernel)
    [board409] (by rfl) ⟨excluded409, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded406 : Excluded 13 board406 :=
  WitnessRoutes.split 13 board406 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,5,4,0,1,2,3]] [[2,1,0],[4,0,1],[2,1,0,8,7,6,5],[4,5,6],[2,1,0,4,5,6,7],[4,0,8],[4,5,6,7,8,9,10],[2,1,0,8,9,10,11],[4,0,8,9,10,11,12]] (by decide +kernel)
    [board407, board408] (by rfl) ⟨excluded407, ⟨excluded408, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded418 : Excluded 13 board418 :=
  copy 13 board360 board418 0xc5a928398a400443 (by decide +kernel) excluded360
set_option maxRecDepth 10000 in
private theorem excluded419 : Excluded 13 board419 :=
  copy 13 board408 board419 0xc5a928398a400443 (by decide +kernel) excluded408
set_option maxRecDepth 10000 in
private theorem excluded423 : Excluded 13 board423 :=
  copy 13 board360 board423 0x110c8531d090316a (by decide +kernel) excluded360
set_option maxRecDepth 10000 in
private theorem excluded424 : Excluded 13 board424 :=
  copy 13 board406 board424 0x8398a40254b60443 (by decide +kernel) excluded406
set_option maxRecDepth 10000 in
private theorem excluded422 : Excluded 13 board422 :=
  WitnessRoutes.split 13 board422 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,3,2],[11,10,9,0,1,2,3],[11,3,4],[11,3,2,1,0,4,5],[11,10,9,0,4,5,6],[11,3,4,0,9,8,7]] (by decide +kernel)
    [board423, board424] (by rfl) ⟨excluded423, ⟨excluded424, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded425 : Excluded 13 board425 :=
  WitnessRoutes.split 13 board425 ⟨7, by decide⟩ [[12,11,3,2,1,0,4,5,6,10,9,8,7]] [[8,9,0],[6,10,11,3,4,0,1],[6,10,9,0,4,3,2],[6,5,4,0,1,2,3],[6,5,4],[8,9,10,11,3,4,5],[8,9,10],[6,10,11],[8,9,0,4,3,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded421 : Excluded 13 board421 :=
  WitnessRoutes.split 13 board421 ⟨10, by decide⟩ [[12,11,3,2,1,0,4,5,6,7,8,9,10]] [[9,8,7,6,5,4,0],[9,0,1],[11,3,2],[9,8,7,6,5,4,3],[9,0,4],[9,0,1,2,3,4,5],[9,8,7],[9,0,1,2,3,11,12]] (by decide +kernel)
    [board422, board425] (by rfl) ⟨excluded422, ⟨excluded425, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded426 : Excluded 13 board426 :=
  copy 13 board406 board426 0xc5a928398a400443 (by decide +kernel) excluded406
set_option maxRecDepth 10000 in
private theorem excluded420 : Excluded 13 board420 :=
  WitnessRoutes.split 13 board420 ⟨8, by decide⟩ [[12,11,10,9,0,1,2,3,4,5,6,7,8]] [[9,10,11,3,2,1,0],[9,0,1],[7,6,5,4,0,1,2],[9,0,4],[7,6,5],[9,10,11,3,4,5,6],[7,6,5,4,0,9,10],[9,10,11],[7,6,5,4,3,11,12]] (by decide +kernel)
    [board421, board426] (by rfl) ⟨excluded421, ⟨excluded426, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded417 : Excluded 13 board417 :=
  WitnessRoutes.split 13 board417 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,5,4,0,1,2,3]] [[2,1,0],[4,0,1],[4,0,9,8,7,6,5],[4,5,6],[2,1,0,4,5,6,7],[4,0,9],[4,5,6,7,8,9,10],[2,1,0,9,10,11,12]] (by decide +kernel)
    [board418, board419, board420] (by rfl) ⟨excluded418, ⟨excluded419, ⟨excluded420, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded428 : Excluded 13 board428 :=
  copy 13 board373 board428 0xc5a928398a400443 (by decide +kernel) excluded373
set_option maxRecDepth 10000 in
private theorem excluded429 : Excluded 13 board429 :=
  copy 13 board402 board429 0xc5a928398a310404 (by decide +kernel) excluded402
set_option maxRecDepth 10000 in
private theorem excluded430 : Excluded 13 board430 :=
  copy 13 board420 board430 0xc5a928398a400443 (by decide +kernel) excluded420
set_option maxRecDepth 10000 in
private theorem excluded432 : Excluded 13 board432 :=
  copy 13 board395 board432 0x531d0952d8320022 (by decide +kernel) excluded395
set_option maxRecDepth 10000 in
private theorem excluded433 : Excluded 13 board433 :=
  copy 13 board400 board433 0xa4a0e6290620816c (by decide +kernel) excluded400
set_option maxRecDepth 10000 in
private theorem excluded431 : Excluded 13 board431 :=
  WitnessRoutes.split 13 board431 ⟨2, by decide⟩ [[10,9,8,7,6,5,4,3,12,11,0,1,2]] [[3,4,0],[1,0,4],[3,4,5],[3,12,11,0,4,5,6],[1,0,11,10,9,8,7],[1,0,4,5,6,7,8],[3,4,5,6,7,8,9],[1,0,4,3,12,11,10],[1,0,11]] (by decide +kernel)
    [board432, board433] (by rfl) ⟨excluded432, ⟨excluded433, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded427 : Excluded 13 board427 :=
  WitnessRoutes.split 13 board427 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,5,4,0,1,2,3]] [[2,1,0],[4,0,1],[4,5,6],[2,1,0,4,5,6,7],[2,1,0,11,10,9,8],[4,5,6,7,8,9,10],[4,0,11]] (by decide +kernel)
    [board428, board429, board430, board431] (by rfl) ⟨excluded428, ⟨excluded429, ⟨excluded430, ⟨excluded431, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded435 : Excluded 13 board435 :=
  copy 13 board390 board435 0x531d0952d8020c41 (by decide +kernel) excluded390
set_option maxRecDepth 10000 in
private theorem excluded436 : Excluded 13 board436 :=
  copy 13 board431 board436 0x531d0952d8020c41 (by decide +kernel) excluded431
set_option maxRecDepth 10000 in
private theorem excluded437 : Excluded 13 board437 :=
  copy 13 board229 board437 0xb525073148310580 (by decide +kernel) excluded229
set_option maxRecDepth 10000 in
private theorem excluded434 : Excluded 13 board434 :=
  WitnessRoutes.split 13 board434 ⟨1, by decide⟩ [[0,12,11,10,9,8,7,6,5,4,3,2,1]] [[0,4,3],[2,3,4],[0,4,5],[0,12,11,10,9,8,7],[2,3,4,5,6,7,8],[0,4,5,6,7,8,9],[2,3,4,0,12,11,10],[0,12,11]] (by decide +kernel)
    [board435, board436, board437] (by rfl) ⟨excluded435, ⟨excluded436, ⟨excluded437, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded287 : Excluded 13 board287 :=
  WitnessRoutes.split 13 board287 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[4,3,2],[1,2,3],[4,5,6],[1,2,3,4,5,6,7],[4,5,6,7,8,9,10]] (by decide +kernel)
    [board288, board400, board406, board417, board427, board434] (by rfl) ⟨excluded288, ⟨excluded400, ⟨excluded406, ⟨excluded417, ⟨excluded427, ⟨excluded434, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded442 : Excluded 13 board442 :=
  copy 13 board287 board442 0xb16a4a0e629062 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded444 : Excluded 13 board444 :=
  WitnessRoutes.split 13 board444 ⟨6, by decide⟩ [[2,3,4,5,0,1,12,11,10,9,8,7,6]] [[7,8,2],[5,4,3],[5,0,1,12,11,7,8],[7,8,9],[7,11,10],[5,0,1,2,8,7,11],[7,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded443 : Excluded 13 board443 :=
  WitnessRoutes.split 13 board443 ⟨7, by decide⟩ [[0,1,12,11,10,9,8,2,3,4,5,6,7]] [[8,9,10,11,12,1,2],[8,2,3],[6,5,0,1,2,8,9],[8,9,10],[6,5,4,3,2,1,12]] (by decide +kernel)
    [board444] (by rfl) ⟨excluded444, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded446 : Excluded 13 board446 :=
  copy 13 board287 board446 0x2190a00b16a4a0e6 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded445 : Excluded 13 board445 :=
  WitnessRoutes.split 13 board445 ⟨6, by decide⟩ [[2,3,4,5,0,1,12,11,10,9,8,7,6]] [[5,0,1,12,11,10,2],[5,4,3],[5,0,1,2,10,9,8],[7,8,9],[5,4,3,2,1,12,11],[5,0,1,2,10,11,12]] (by decide +kernel)
    [board446] (by rfl) ⟨excluded446, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded448 : Excluded 13 board448 :=
  WitnessRoutes.split 13 board448 ⟨6, by decide⟩ [[2,3,4,5,0,1,12,11,10,9,8,7,6]] [[7,8,9,10,11,12,2],[5,0,1,2,3,9,8],[7,8,9],[5,0,1,2,3,9,10],[5,4,3,2,1,12,11],[5,4,3,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded447 : Excluded 13 board447 :=
  WitnessRoutes.split 13 board447 ⟨3, by decide⟩ [[0,1,2,12,11,10,9,8,7,6,5,4,3]] [[4,5,6],[2,12,1,0,5,6,7],[2,1,0,5,6,7,8],[4,5,0,1,12,11,10],[2,12,11],[2,1,12]] (by decide +kernel)
    [board448] (by rfl) ⟨excluded448, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded441 : Excluded 13 board441 :=
  WitnessRoutes.split 13 board441 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[1,12,11,10,9,8,7],[1,0,5,6,7,8,9],[1,12,11]] (by decide +kernel)
    [board442, board443, board445, board447] (by rfl) ⟨excluded442, ⟨excluded443, ⟨excluded445, ⟨excluded447, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded450 : Excluded 13 board450 :=
  copy 13 board292 board450 0x262d4941cc520c20 (by decide +kernel) excluded292
set_option maxRecDepth 10000 in
private theorem excluded451 : Excluded 13 board451 :=
  WitnessRoutes.split 13 board451 ⟨6, by decide⟩ [[3,4,5,0,1,2,12,11,10,9,8,7,6]] [[7,8,9,10,11,12,2],[5,4,3],[5,4,3,2,1,9,8],[7,8,9],[5,0,1,2,12,11,10],[7,8,9,1,2,12,11],[5,0,1,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded452 : Excluded 13 board452 :=
  copy 13 board447 board452 0xc5a928398a418820 (by decide +kernel) excluded447
set_option maxRecDepth 10000 in
private theorem excluded449 : Excluded 13 board449 :=
  WitnessRoutes.split 13 board449 ⟨1, by decide⟩ [[4,3,2,12,11,10,9,8,7,6,5,0,1]] [[0,5,6],[2,12,11,10,9,8,7],[2,3,4,5,6,7,8],[0,5,6,7,8,9,10],[2,12,11]] (by decide +kernel)
    [board450, board451, board452] (by rfl) ⟨excluded450, ⟨excluded451, ⟨excluded452, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded453 : Excluded 13 board453 :=
  copy 13 board441 board453 0xc5a928398a008864 (by decide +kernel) excluded441
set_option maxRecDepth 10000 in
private theorem excluded455 : Excluded 13 board455 :=
  copy 13 board441 board455 0x74254b618a418820 (by decide +kernel) excluded441
set_option maxRecDepth 10000 in
private theorem excluded456 : Excluded 13 board456 :=
  copy 13 board449 board456 0x74254b618a418820 (by decide +kernel) excluded449
set_option maxRecDepth 10000 in
private theorem excluded457 : Excluded 13 board457 :=
  copy 13 board441 board457 0x74254b618a008864 (by decide +kernel) excluded441
set_option maxRecDepth 10000 in
private theorem excluded458 : Excluded 13 board458 :=
  copy 13 board1 board458 0x88642998b52507 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded460 : Excluded 13 board460 :=
  copy 13 board1 board460 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded459 : Excluded 13 board459 :=
  WitnessRoutes.split 13 board459 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,12,6,5,0,1,2],[7,6,5,0,1,2,3],[7,12,6],[7,12,11],[7,6,12]] (by decide +kernel)
    [board460] (by rfl) ⟨excluded460, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded454 : Excluded 13 board454 :=
  WitnessRoutes.split 13 board454 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10],[6,12,11]] (by decide +kernel)
    [board455, board456, board457, board458, board459] (by rfl) ⟨excluded455, ⟨excluded456, ⟨excluded457, ⟨excluded458, ⟨excluded459, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded462 : Excluded 13 board462 :=
  copy 13 board449 board462 0x84a96c398a418820 (by decide +kernel) excluded449
set_option maxRecDepth 10000 in
private theorem excluded463 : Excluded 13 board463 :=
  copy 13 board459 board463 0x84a96c398a418820 (by decide +kernel) excluded459
set_option maxRecDepth 10000 in
private theorem excluded464 : Excluded 13 board464 :=
  copy 13 board1 board464 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded465 : Excluded 13 board465 :=
  copy 13 board287 board465 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded461 : Excluded 13 board461 :=
  WitnessRoutes.split 13 board461 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,6,5,0,1,2,3],[7,12,11]] (by decide +kernel)
    [board462, board463, board464, board465] (by rfl) ⟨excluded462, ⟨excluded463, ⟨excluded464, ⟨excluded465, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded466 : Excluded 13 board466 :=
  copy 13 board287 board466 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded467 : Excluded 13 board467 :=
  copy 13 board1 board467 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded440 : Excluded 13 board440 :=
  WitnessRoutes.split 13 board440 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9]] (by decide +kernel)
    [board441, board449, board453, board454, board461, board466, board467] (by rfl) ⟨excluded441, ⟨excluded449, ⟨excluded453, ⟨excluded454, ⟨excluded461, ⟨excluded466, ⟨excluded467, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded468 : Excluded 13 board468 :=
  copy 13 board1 board468 0xc5a928398a008864 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded471 : Excluded 13 board471 :=
  WitnessRoutes.split 13 board471 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[3,4,6],[1,12,11,10,9,8,7],[1,0,5,4,6,7,8],[1,0,5,6,7,8,9],[3,4,6,7,8,9,10],[1,12,11],[3,4,6,5,0,1,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded472 : Excluded 13 board472 :=
  copy 13 board471 board472 0xc5a9283988500443 (by decide +kernel) excluded471
set_option maxRecDepth 10000 in
private theorem excluded474 : Excluded 13 board474 :=
  copy 13 board471 board474 0x74254b618a418820 (by decide +kernel) excluded471
set_option maxRecDepth 10000 in
private theorem excluded475 : Excluded 13 board475 :=
  copy 13 board471 board475 0x74254b6188500443 (by decide +kernel) excluded471
set_option maxRecDepth 10000 in
private theorem excluded476 : Excluded 13 board476 :=
  copy 13 board1 board476 0x88642998b52507 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded478 : Excluded 13 board478 :=
  copy 13 board1 board478 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded477 : Excluded 13 board477 :=
  WitnessRoutes.split 13 board477 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,6,4,5,0,1,2],[7,12,6],[7,12,11]] (by decide +kernel)
    [board478] (by rfl) ⟨excluded478, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded473 : Excluded 13 board473 :=
  WitnessRoutes.split 13 board473 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,10],[6,12,11]] (by decide +kernel)
    [board474, board475, board476, board477] (by rfl) ⟨excluded474, ⟨excluded475, ⟨excluded476, ⟨excluded477, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded480 : Excluded 13 board480 :=
  copy 13 board477 board480 0x84a96c398a418820 (by decide +kernel) excluded477
set_option maxRecDepth 10000 in
private theorem excluded481 : Excluded 13 board481 :=
  copy 13 board1 board481 0x8864298ec5a928 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded482 : Excluded 13 board482 :=
  copy 13 board287 board482 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded479 : Excluded 13 board479 :=
  WitnessRoutes.split 13 board479 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,6,4,5,0,1,2],[7,12,11]] (by decide +kernel)
    [board480, board481, board482] (by rfl) ⟨excluded480, ⟨excluded481, ⟨excluded482, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded483 : Excluded 13 board483 :=
  copy 13 board287 board483 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded484 : Excluded 13 board484 :=
  copy 13 board1 board484 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded470 : Excluded 13 board470 :=
  WitnessRoutes.split 13 board470 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9]] (by decide +kernel)
    [board471, board472, board473, board479, board483, board484] (by rfl) ⟨excluded471, ⟨excluded472, ⟨excluded473, ⟨excluded479, ⟨excluded483, ⟨excluded484, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded485 : Excluded 13 board485 :=
  copy 13 board1 board485 0xc5a9283988500443 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded488 : Excluded 13 board488 :=
  WitnessRoutes.split 13 board488 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[1,12,11,10,9,3,4],[3,4,6],[1,12,11,10,9,8,7],[3,9,10],[1,12,11],[3,4,6,5,0,1,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded489 : Excluded 13 board489 :=
  WitnessRoutes.split 13 board489 ⟨1, by decide⟩ [[4,3,2,12,11,10,9,8,7,6,5,0,1]] [[0,5,6,7,8,9,3],[0,5,4],[0,5,6],[0,5,4,3,9,8,7],[0,5,6,4,3,9,10],[2,12,11],[0,5,6,4,3,2,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded490 : Excluded 13 board490 :=
  copy 13 board1 board490 0x886c5a928398a4 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded491 : Excluded 13 board491 :=
  copy 13 board1 board491 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded487 : Excluded 13 board487 :=
  WitnessRoutes.split 13 board487 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,4],[11,10,9,3,4,5,6],[11,10,9,3,4,6,7]] (by decide +kernel)
    [board488, board489, board490, board491] (by rfl) ⟨excluded488, ⟨excluded489, ⟨excluded490, ⟨excluded491, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded492 : Excluded 13 board492 :=
  copy 13 board287 board492 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded486 : Excluded 13 board486 :=
  WitnessRoutes.split 13 board486 ⟨8, by decide⟩ [[12,11,10,9,3,2,1,0,5,4,6,7,8]] [[7,6,5,4,3,2,1],[9,3,2],[7,6,5,0,1,2,3],[7,6,4],[9,3,2,1,0,5,6],[7,6,5,4,3,9,10],[9,10,11]] (by decide +kernel)
    [board487, board492] (by rfl) ⟨excluded487, ⟨excluded492, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded493 : Excluded 13 board493 :=
  copy 13 board1 board493 0x886c5a928398a4 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded469 : Excluded 13 board469 :=
  WitnessRoutes.split 13 board469 ⟨3, by decide⟩ [[12,11,10,9,8,7,6,4,5,0,1,2,3]] [[4,5,6],[4,6,7],[2,1,0,5,6,7,8],[4,5,6,7,8,9,10],[4,6,7,8,9,10,11]] (by decide +kernel)
    [board470, board485, board486, board493] (by rfl) ⟨excluded470, ⟨excluded485, ⟨excluded486, ⟨excluded493, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded496 : Excluded 13 board496 :=
  WitnessRoutes.split 13 board496 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[1,0,5,6,7,8,4],[1,0,5,4,8,7,6],[1,0,5,6,7,8,9],[1,0,5,4,8,9,10],[1,12,11],[3,4,8,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded497 : Excluded 13 board497 :=
  copy 13 board287 board497 0x886c5a928398a4 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded498 : Excluded 13 board498 :=
  WitnessRoutes.split 13 board498 ⟨1, by decide⟩ [[0,5,6,7,8,9,10,11,12,4,3,2,1]] [[0,5,6,7,8,4,3],[0,5,4],[0,5,6],[0,5,4,12,11,10,9],[0,5,6,7,8,9,10],[0,5,4,8,9,10,11],[0,5,6,7,8,4,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded499 : Excluded 13 board499 :=
  copy 13 board1 board499 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded495 : Excluded 13 board495 :=
  WitnessRoutes.split 13 board495 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,4,3,2],[11,10,9,8,4,5,6],[11,10,9]] (by decide +kernel)
    [board496, board497, board498, board499] (by rfl) ⟨excluded496, ⟨excluded497, ⟨excluded498, ⟨excluded499, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded500 : Excluded 13 board500 :=
  copy 13 board338 board500 0xc5a92820c41398a0 (by decide +kernel) excluded338
set_option maxRecDepth 10000 in
private theorem excluded502 : Excluded 13 board502 :=
  copy 13 board287 board502 0xc5a92820c41014c7 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded501 : Excluded 13 board501 :=
  WitnessRoutes.split 13 board501 ⟨1, by decide⟩ [[12,11,10,9,8,4,3,2,7,6,5,0,1]] [[0,5,4,8,7,2,3],[0,5,4],[0,5,6],[2,7,8],[2,7,6,5,4,8,9],[0,5,6,7,8,9,10],[0,5,4,8,9,10,11],[2,7,8,9,10,11,12]] (by decide +kernel)
    [board502] (by rfl) ⟨excluded502, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded505 : Excluded 13 board505 :=
  WitnessRoutes.split 13 board505 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[1,0,5,6,7,8,4],[3,4,8],[1,0,5,4,8,7,9],[1,0,5,4,8,9,10],[1,12,11],[3,4,8,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded506 : Excluded 13 board506 :=
  copy 13 board287 board506 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded507 : Excluded 13 board507 :=
  copy 13 board1 board507 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded504 : Excluded 13 board504 :=
  WitnessRoutes.split 13 board504 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,4,3,2],[11,10,9,7,8,4,3],[11,10,9,7,6,5,4],[11,10,9]] (by decide +kernel)
    [board505, board506, board507] (by rfl) ⟨excluded505, ⟨excluded506, ⟨excluded507, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded503 : Excluded 13 board503 :=
  WitnessRoutes.split 13 board503 ⟨6, by decide⟩ [[12,11,10,9,7,8,4,3,2,1,0,5,6]] [[5,0,1],[7,8,4,5,0,1,2],[5,4,3],[7,8,4],[5,4,8],[7,8,9],[7,9,10],[5,4,8,7,9,10,11],[5,4,8,9,10,11,12]] (by decide +kernel)
    [board504] (by rfl) ⟨excluded504, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded509 : Excluded 13 board509 :=
  WitnessRoutes.split 13 board509 ⟨2, by decide⟩ [[1,0,5,6,7,12,11,10,9,8,4,3,2]] [[1,0,5,6,7,8,4],[3,4,8],[1,0,5,6,7,8,9],[1,0,5,4,8,9,10],[1,0,5,6,7,12,11],[1,0,5,4,8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded508 : Excluded 13 board508 :=
  WitnessRoutes.split 13 board508 ⟨6, by decide⟩ [[5,0,1,2,3,4,8,9,10,11,12,7,6]] [[5,0,1],[7,8,4,5,0,1,2],[5,4,3],[7,8,4],[5,4,8],[7,8,9],[5,4,8,7,12,11,10],[7,12,11],[5,4,8,9,10,11,12]] (by decide +kernel)
    [board509] (by rfl) ⟨excluded509, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded494 : Excluded 13 board494 :=
  WitnessRoutes.split 13 board494 ⟨7, by decide⟩ [[12,11,10,9,8,4,3,2,1,0,5,6,7]] [[8,4,3],[6,5,4],[8,9,10],[6,5,4,8,9,10,11]] (by decide +kernel)
    [board495, board500, board501, board503, board508] (by rfl) ⟨excluded495, ⟨excluded500, ⟨excluded501, ⟨excluded503, ⟨excluded508, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded512 : Excluded 13 board512 :=
  WitnessRoutes.split 13 board512 ⟨1, by decide⟩ [[4,3,2,12,11,10,9,8,7,6,5,0,1]] [[2,12,11,10,9,4,3],[0,5,4],[0,5,6],[2,12,11,10,9,8,7],[0,5,6,7,8,9,10],[2,12,11],[0,5,4,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded514 : Excluded 13 board514 :=
  copy 13 board287 board514 0x362d4941cc520820 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded515 : Excluded 13 board515 :=
  copy 13 board287 board515 0x41b16a4a0e628022 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded516 : Excluded 13 board516 :=
  copy 13 board287 board516 0x63a124280221b16a (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded517 : Excluded 13 board517 :=
  copy 13 board512 board517 0xc5a928398a418820 (by decide +kernel) excluded512
set_option maxRecDepth 10000 in
private theorem excluded513 : Excluded 13 board513 :=
  WitnessRoutes.split 13 board513 ⟨2, by decide⟩ [[4,3,12,11,10,9,8,7,6,5,0,1,2]] [[1,0,5,4,9,8,7],[3,12,11]] (by decide +kernel)
    [board514, board515, board516, board517] (by rfl) ⟨excluded514, ⟨excluded515, ⟨excluded516, ⟨excluded517, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded518 : Excluded 13 board518 :=
  copy 13 board287 board518 0x8398a0088644a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded520 : Excluded 13 board520 :=
  WitnessRoutes.split 13 board520 ⟨3, by decide⟩ [[8,7,6,12,11,10,9,4,5,0,1,2,3]] [[4,5,6],[4,9,10],[2,1,0,5,6,12,11],[4,5,0,1,7,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded519 : Excluded 13 board519 :=
  WitnessRoutes.split 13 board519 ⟨7, by decide⟩ [[0,1,2,3,4,5,6,12,11,10,9,8,7]] [[8,9,4,5,0,1,2],[6,12,11,10,9,4,3],[6,5,4],[8,9,10],[6,12,11],[6,5,4,9,10,11,12]] (by decide +kernel)
    [board520] (by rfl) ⟨excluded520, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded521 : Excluded 13 board521 :=
  copy 13 board1 board521 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded511 : Excluded 13 board511 :=
  WitnessRoutes.split 13 board511 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,4,3,2,1],[11,10,9,4,5,6,7]] (by decide +kernel)
    [board512, board513, board518, board519, board521] (by rfl) ⟨excluded512, ⟨excluded513, ⟨excluded518, ⟨excluded519, ⟨excluded521, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded523 : Excluded 13 board523 :=
  WitnessRoutes.split 13 board523 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,1,2],[11,1,2,8,9,4,3],[11,10,9,8,2,3,4],[11,1,2,3,4,5,6],[11,10,9,4,5,6,7],[11,1,0,5,4,9,8],[11,10,9],[11,1,0,5,4,9,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded522 : Excluded 13 board522 :=
  WitnessRoutes.split 13 board522 ⟨1, by decide⟩ [[12,11,10,9,4,3,2,8,7,6,5,0,1]] [[0,5,4,9,8,2,3],[0,5,4],[0,5,6],[2,8,7],[2,3,4,5,6,7,8],[2,8,9],[0,5,6,7,8,9,10],[0,5,4,9,10,11,12]] (by decide +kernel)
    [board523] (by rfl) ⟨excluded523, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded524 : Excluded 13 board524 :=
  copy 13 board494 board524 0xc5a928398a418820 (by decide +kernel) excluded494
set_option maxRecDepth 10000 in
private theorem excluded525 : Excluded 13 board525 :=
  copy 13 board1 board525 0xc5a92418820298e8 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded528 : Excluded 13 board528 :=
  copy 13 board486 board528 0x886c5a909214c7 (by decide +kernel) excluded486
set_option maxRecDepth 10000 in
private theorem excluded529 : Excluded 13 board529 :=
  copy 13 board1 board529 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded527 : Excluded 13 board527 :=
  WitnessRoutes.split 13 board527 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,4,3,2,1],[11,10,8,9,4,3,2],[11,10,8,7,6,5,4],[11,10,8,9,4,5,6],[11,10,9]] (by decide +kernel)
    [board528, board529] (by rfl) ⟨excluded528, ⟨excluded529, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded532 : Excluded 13 board532 :=
  copy 13 board1 board532 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded531 : Excluded 13 board531 :=
  WitnessRoutes.split 13 board531 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,8,7,3,2,1],[11,10,8,7,6,5,4],[11,10,8,9,4,5,6],[11,10,8,9,4,3,7],[11,10,8],[11,10,9]] (by decide +kernel)
    [board532] (by rfl) ⟨excluded532, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded530 : Excluded 13 board530 :=
  WitnessRoutes.split 13 board530 ⟨2, by decide⟩ [[12,11,10,8,9,4,3,7,6,5,0,1,2]] [[1,0,5,6,7,3,4],[3,7,6],[1,0,5,4,9,8,7],[3,7,8],[3,4,9],[1,0,5,4,9,8,10],[1,0,5,4,9,10,11],[3,4,9,8,10,11,12]] (by decide +kernel)
    [board531] (by rfl) ⟨excluded531, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded526 : Excluded 13 board526 :=
  WitnessRoutes.split 13 board526 ⟨7, by decide⟩ [[12,11,10,8,9,4,3,2,1,0,5,6,7]] [[8,10,9,4,3,2,1],[8,9,4,5,0,1,2],[6,5,4],[8,10,9],[8,9,10],[8,10,11],[6,5,4,9,10,11,12]] (by decide +kernel)
    [board527, board530] (by rfl) ⟨excluded527, ⟨excluded530, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded533 : Excluded 13 board533 :=
  copy 13 board287 board533 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded510 : Excluded 13 board510 :=
  WitnessRoutes.split 13 board510 ⟨8, by decide⟩ [[12,11,10,9,4,3,2,1,0,5,6,7,8]] [[7,6,5,4,3,2,1],[9,4,3],[9,10,11]] (by decide +kernel)
    [board511, board522, board524, board525, board526, board533] (by rfl) ⟨excluded511, ⟨excluded522, ⟨excluded524, ⟨excluded525, ⟨excluded526, ⟨excluded533, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded537 : Excluded 13 board537 :=
  copy 13 board1 board537 0xb16a4a0e629062 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded536 : Excluded 13 board536 :=
  WitnessRoutes.split 13 board536 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[1,12,11,10,4,5,6],[1,12,11,10,9,8,7],[1,0,5,4,10,9,8],[1,12,11],[1,0,5,4,10,11,12]] (by decide +kernel)
    [board537] (by rfl) ⟨excluded537, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded538 : Excluded 13 board538 :=
  copy 13 board287 board538 0x941cc5004432296c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded539 : Excluded 13 board539 :=
  copy 13 board510 board539 0x74254b618a418820 (by decide +kernel) excluded510
set_option maxRecDepth 10000 in
private theorem excluded540 : Excluded 13 board540 :=
  WitnessRoutes.split 13 board540 ⟨8, by decide⟩ [[0,1,2,3,4,5,6,7,12,11,10,9,8]] [[7,6,5,4,3,2,1],[7,12,11,10,4,3,2],[7,6,5,0,1,2,3],[9,10,4],[7,12,11,10,4,5,6],[7,12,11],[7,6,5,4,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded535 : Excluded 13 board535 :=
  WitnessRoutes.split 13 board535 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,4,5,0,1,2],[11,10,4],[11,10,4,5,6,7,8]] (by decide +kernel)
    [board536, board538, board539, board540] (by rfl) ⟨excluded536, ⟨excluded538, ⟨excluded539, ⟨excluded540, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded542 : Excluded 13 board542 :=
  copy 13 board287 board542 0x941cc5004432296c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded544 : Excluded 13 board544 :=
  WitnessRoutes.split 13 board544 ⟨6, by decide⟩ [[9,8,7,12,11,10,4,3,2,1,0,5,6]] [[5,4,3],[7,8,9,1,0,5,4],[5,4,3,2,1,9,8],[7,8,9],[5,4,10],[7,12,11],[5,0,1,9,8,7,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded543 : Excluded 13 board543 :=
  WitnessRoutes.split 13 board543 ⟨2, by decide⟩ [[6,5,0,1,9,8,7,12,11,10,4,3,2]] [[1,9,8,7,6,5,4],[1,9,10,11,12,7,6],[1,9,10,4,5,6,7],[1,9,8],[1,0,5,6,7,8,9],[1,9,10],[1,0,5,6,7,12,11],[1,0,5,4,10,11,12]] (by decide +kernel)
    [board544] (by rfl) ⟨excluded544, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded545 : Excluded 13 board545 :=
  copy 13 board1 board545 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded541 : Excluded 13 board541 :=
  WitnessRoutes.split 13 board541 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,4,5,0,1,2],[11,10,4],[11,10,9,1,0,5,6],[11,10,4,5,6,7,8],[11,10,9]] (by decide +kernel)
    [board542, board543, board545] (by rfl) ⟨excluded542, ⟨excluded543, ⟨excluded545, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded546 : Excluded 13 board546 :=
  copy 13 board510 board546 0xc5a928398a418820 (by decide +kernel) excluded510
set_option maxRecDepth 10000 in
private theorem excluded547 : Excluded 13 board547 :=
  copy 13 board1 board547 0xc5a8831040531d09 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded534 : Excluded 13 board534 :=
  WitnessRoutes.split 13 board534 ⟨9, by decide⟩ [[12,11,10,4,3,2,1,0,5,6,7,8,9]] [[8,7,6,5,0,1,2],[10,4,3],[8,7,6],[8,7,6,5,4,10,11],[10,11,12]] (by decide +kernel)
    [board535, board541, board546, board547] (by rfl) ⟨excluded535, ⟨excluded541, ⟨excluded546, ⟨excluded547, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded550 : Excluded 13 board550 :=
  copy 13 board287 board550 0x32316a4a0e610405 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded551 : Excluded 13 board551 :=
  copy 13 board508 board551 0x310405231663a12a (by decide +kernel) excluded508
set_option maxRecDepth 10000 in
private theorem excluded549 : Excluded 13 board549 :=
  WitnessRoutes.split 13 board549 ⟨6, by decide⟩ [[5,0,1,2,3,4,12,11,10,9,8,7,6]] [[5,0,1],[5,4,3],[7,8,9,10,11,12,4],[5,4,12,11,10,9,8],[7,8,9],[5,4,12]] (by decide +kernel)
    [board550, board551] (by rfl) ⟨excluded550, ⟨excluded551, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded552 : Excluded 13 board552 :=
  copy 13 board287 board552 0x5004432316a4a0e6 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded548 : Excluded 13 board548 :=
  WitnessRoutes.split 13 board548 ⟨10, by decide⟩ [[11,12,4,3,2,1,0,5,6,7,8,9,10]] [[9,8,7,6,5,0,1],[11,12,4,5,0,1,2],[9,8,7,6,5,4,3],[11,12,4],[9,8,7],[11,12,4,5,6,7,8],[9,8,7,6,5,4,12]] (by decide +kernel)
    [board549, board552] (by rfl) ⟨excluded549, ⟨excluded552, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded439 : Excluded 13 board439 :=
  WitnessRoutes.split 13 board439 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[3,2,1],[5,6,7],[5,6,7,8,9,10,11]] (by decide +kernel)
    [board440, board468, board469, board494, board510, board534, board548] (by rfl) ⟨excluded440, ⟨excluded468, ⟨excluded469, ⟨excluded494, ⟨excluded510, ⟨excluded534, ⟨excluded548, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded553 : Excluded 13 board553 :=
  copy 13 board218 board553 0xc5a928398a418820 (by decide +kernel) excluded218
set_option maxRecDepth 10000 in
private theorem excluded554 : Excluded 13 board554 :=
  copy 13 board400 board554 0xc5a928398a418820 (by decide +kernel) excluded400
set_option maxRecDepth 10000 in
private theorem excluded556 : Excluded 13 board556 :=
  copy 13 board469 board556 0xc5a9283980520c41 (by decide +kernel) excluded469
set_option maxRecDepth 10000 in
private theorem excluded557 : Excluded 13 board557 :=
  copy 13 board1 board557 0xc5a9283980520c41 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded559 : Excluded 13 board559 :=
  copy 13 board486 board559 0xc5a928398a008864 (by decide +kernel) excluded486
set_option maxRecDepth 10000 in
private theorem excluded561 : Excluded 13 board561 :=
  copy 13 board287 board561 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded560 : Excluded 13 board560 :=
  WitnessRoutes.split 13 board560 ⟨8, by decide⟩ [[12,11,10,9,4,3,2,1,0,5,6,7,8]] [[7,6,0],[9,1,2],[9,4,3],[7,6,5],[9,1,2,3,4,5,6],[7,6,0,5,4,9,10],[9,10,11]] (by decide +kernel)
    [board561] (by rfl) ⟨excluded561, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded558 : Excluded 13 board558 :=
  WitnessRoutes.split 13 board558 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[5,6,0],[3,2,1],[5,6,7,8,9,1,2],[5,0,6],[5,6,7],[3,2,1,0,6,7,8],[5,0,6,7,8,9,10],[5,6,0,1,9,10,11],[3,2,1,9,10,11,12]] (by decide +kernel)
    [board559, board560] (by rfl) ⟨excluded559, ⟨excluded560, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded562 : Excluded 13 board562 :=
  copy 13 board250 board562 0x74254b60443214c0 (by decide +kernel) excluded250
set_option maxRecDepth 10000 in
private theorem excluded555 : Excluded 13 board555 :=
  WitnessRoutes.split 13 board555 ⟨1, by decide⟩ [[12,11,10,9,8,7,6,0,5,4,3,2,1]] [[0,5,4],[0,6,5],[0,5,6],[0,6,7],[2,3,4,5,6,7,8],[0,5,6,7,8,9,10],[0,6,7,8,9,10,11]] (by decide +kernel)
    [board556, board557, board558, board562] (by rfl) ⟨excluded556, ⟨excluded557, ⟨excluded558, ⟨excluded562, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded564 : Excluded 13 board564 :=
  copy 13 board494 board564 0xc5a928398a008864 (by decide +kernel) excluded494
set_option maxRecDepth 10000 in
private theorem excluded565 : Excluded 13 board565 :=
  copy 13 board287 board565 0xc5a928398a418820 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded566 : Excluded 13 board566 :=
  copy 13 board408 board566 0xc5a9241882041cc5 (by decide +kernel) excluded408
set_option maxRecDepth 10000 in
private theorem excluded563 : Excluded 13 board563 :=
  WitnessRoutes.split 13 board563 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[3,2,1],[5,6,7,8,0,1,2],[3,2,1,0,8,7,6],[5,6,7],[5,0,8],[3,2,1,0,8,9,10],[5,6,7,8,9,10,11],[5,0,8,9,10,11,12]] (by decide +kernel)
    [board564, board565, board566] (by rfl) ⟨excluded564, ⟨excluded565, ⟨excluded566, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded568 : Excluded 13 board568 :=
  copy 13 board510 board568 0xc5a928398a008864 (by decide +kernel) excluded510
set_option maxRecDepth 10000 in
private theorem excluded569 : Excluded 13 board569 :=
  copy 13 board287 board569 0xc5a928398a418820 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded570 : Excluded 13 board570 :=
  copy 13 board1 board570 0xc5a928398a008864 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded571 : Excluded 13 board571 :=
  copy 13 board558 board571 0xc5a9283988310405 (by decide +kernel) excluded558
set_option maxRecDepth 10000 in
private theorem excluded572 : Excluded 13 board572 :=
  copy 13 board408 board572 0xc5a9200886441cc5 (by decide +kernel) excluded408
set_option maxRecDepth 10000 in
private theorem excluded576 : Excluded 13 board576 :=
  copy 13 board510 board576 0x41882c5a920298e8 (by decide +kernel) excluded510
set_option maxRecDepth 10000 in
private theorem excluded577 : Excluded 13 board577 :=
  WitnessRoutes.split 13 board577 ⟨1, by decide⟩ [[8,7,6,12,11,10,9,0,5,4,3,2,1]] [[0,9,10,11,12,6,5],[0,5,6],[0,5,4,10,9,8,7],[0,9,10],[0,9,8,7,6,12,11],[0,9,10,4,5,6,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded578 : Excluded 13 board578 :=
  copy 13 board1 board578 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded575 : Excluded 13 board575 :=
  WitnessRoutes.split 13 board575 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,4,3,2,1,0],[11,10,4,5,0,1,2],[11,10,9,8,7,6,5],[11,10,9,0,5,6,7]] (by decide +kernel)
    [board576, board577, board578] (by rfl) ⟨excluded576, ⟨excluded577, ⟨excluded578, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded579 : Excluded 13 board579 :=
  copy 13 board1 board579 0xc5a92008864298e8 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded574 : Excluded 13 board574 :=
  WitnessRoutes.split 13 board574 ⟨8, by decide⟩ [[12,11,10,9,0,1,2,3,4,5,6,7,8]] [[7,6,5,4,10,9,0],[9,0,1],[9,10,4,5,0,1,2],[7,6,5],[9,0,1,2,3,4,10],[9,10,11],[7,6,5,4,10,11,12]] (by decide +kernel)
    [board575, board579] (by rfl) ⟨excluded575, ⟨excluded579, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded580 : Excluded 13 board580 :=
  copy 13 board1 board580 0xc5a88531d0900443 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded573 : Excluded 13 board573 :=
  WitnessRoutes.split 13 board573 ⟨3, by decide⟩ [[12,11,10,4,5,6,7,8,9,0,1,2,3]] [[2,1,0],[2,1,0,9,10,4,5],[4,5,6],[4,10,9,0,5,6,7],[2,1,0,5,6,7,8],[4,10,9],[4,5,6,7,8,9,10],[4,10,11],[2,1,0,9,10,11,12]] (by decide +kernel)
    [board574, board580] (by rfl) ⟨excluded574, ⟨excluded580, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded583 : Excluded 13 board583 :=
  copy 13 board287 board583 0x8398a462d4900443 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded582 : Excluded 13 board582 :=
  WitnessRoutes.split 13 board582 ⟨3, by decide⟩ [[8,7,6,5,4,12,11,10,9,0,1,2,3]] [[2,1,0],[4,12,11,10,9,0,1],[4,12,11,10,9,0,5],[4,5,6],[4,12,11,10,9,8,7],[2,1,0,5,6,7,8],[4,5,6,7,8,9,10],[4,12,11],[2,1,0,9,10,11,12]] (by decide +kernel)
    [board583] (by rfl) ⟨excluded583, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded584 : Excluded 13 board584 :=
  copy 13 board287 board584 0x32316a4a0e610405 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded581 : Excluded 13 board581 :=
  WitnessRoutes.split 13 board581 ⟨2, by decide⟩ [[1,0,5,6,7,8,9,10,11,12,4,3,2]] [[3,4,12,11,10,9,0],[1,0,9,10,11,12,4],[1,0,5],[3,4,5,0,9,8,7],[3,4,12,11,10,9,8],[1,0,9],[1,0,5,4,12,11,10],[3,4,5,0,9,10,11],[3,4,12]] (by decide +kernel)
    [board582, board584] (by rfl) ⟨excluded582, ⟨excluded584, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded567 : Excluded 13 board567 :=
  WitnessRoutes.split 13 board567 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[3,2,1],[5,6,7],[5,0,9],[3,2,1,0,9,10,11]] (by decide +kernel)
    [board568, board569, board570, board571, board572, board573, board581] (by rfl) ⟨excluded568, ⟨excluded569, ⟨excluded570, ⟨excluded571, ⟨excluded572, ⟨excluded573, ⟨excluded581, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded586 : Excluded 13 board586 :=
  copy 13 board534 board586 0xc5a928398a008864 (by decide +kernel) excluded534
set_option maxRecDepth 10000 in
private theorem excluded587 : Excluded 13 board587 :=
  copy 13 board1 board587 0xc5a928398a008864 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded588 : Excluded 13 board588 :=
  copy 13 board573 board588 0xc5a928398a008864 (by decide +kernel) excluded573
set_option maxRecDepth 10000 in
private theorem excluded585 : Excluded 13 board585 :=
  WitnessRoutes.split 13 board585 ⟨4, by decide⟩ [[12,11,10,9,8,7,6,5,0,1,2,3,4]] [[5,6,7,8,9,10,0],[3,2,1],[5,0,10,9,8,7,6],[5,6,7],[3,2,1,0,10,9,8],[5,0,10],[5,6,7,8,9,10,11],[3,2,1,0,10,11,12]] (by decide +kernel)
    [board586, board587, board588] (by rfl) ⟨excluded586, ⟨excluded587, ⟨excluded588, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded592 : Excluded 13 board592 :=
  copy 13 board287 board592 0x10316a4a0e629062 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded593 : Excluded 13 board593 :=
  copy 13 board555 board593 0xc5a928398a008864 (by decide +kernel) excluded555
set_option maxRecDepth 10000 in
private theorem excluded594 : Excluded 13 board594 :=
  copy 13 board563 board594 0x110c850316a4a0e6 (by decide +kernel) excluded563
set_option maxRecDepth 10000 in
private theorem excluded591 : Excluded 13 board591 :=
  WitnessRoutes.split 13 board591 ⟨6, by decide⟩ [[1,2,3,4,5,0,12,11,10,9,8,7,6]] [[7,8,9,10,11,12,0],[5,0,1],[5,4,3],[7,8,9],[5,0,12]] (by decide +kernel)
    [board592, board593, board594] (by rfl) ⟨excluded592, ⟨excluded593, ⟨excluded594, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded595 : Excluded 13 board595 :=
  copy 13 board563 board595 0x41882062d4941cc5 (by decide +kernel) excluded563
set_option maxRecDepth 10000 in
private theorem excluded596 : Excluded 13 board596 :=
  copy 13 board287 board596 0x110c850316a4a0e6 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded590 : Excluded 13 board590 :=
  WitnessRoutes.split 13 board590 ⟨10, by decide⟩ [[11,12,0,1,2,3,4,5,6,7,8,9,10]] [[11,12,0],[9,8,7,6,5,0,1],[11,12,0,5,4,3,2],[9,8,7,6,5,4,3],[11,12,0,1,2,3,4],[9,8,7],[9,8,7,6,5,0,12]] (by decide +kernel)
    [board591, board595, board596] (by rfl) ⟨excluded591, ⟨excluded595, ⟨excluded596, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded597 : Excluded 13 board597 :=
  copy 13 board563 board597 0xc5a928398a418820 (by decide +kernel) excluded563
set_option maxRecDepth 10000 in
private theorem excluded598 : Excluded 13 board598 :=
  copy 13 board287 board598 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded589 : Excluded 13 board589 :=
  WitnessRoutes.split 13 board589 ⟨8, by decide⟩ [[9,10,11,12,0,1,2,3,4,5,6,7,8]] [[7,6,5,4,3,2,1],[9,10,11,12,0,1,2],[7,6,5,0,1,2,3],[9,10,11,12,0,5,4],[7,6,5],[9,10,11,12,0,5,6],[7,6,5,0,12,11,10],[9,10,11]] (by decide +kernel)
    [board590, board597, board598] (by rfl) ⟨excluded590, ⟨excluded597, ⟨excluded598, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded438 : Excluded 13 board438 :=
  WitnessRoutes.split 13 board438 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[5,6,7],[5,6,7,8,9,10,11]] (by decide +kernel)
    [board439, board553, board554, board555, board563, board567, board585, board589] (by rfl) ⟨excluded439, ⟨excluded553, ⟨excluded554, ⟨excluded555, ⟨excluded563, ⟨excluded567, ⟨excluded585, ⟨excluded589, trivial⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded603 : Excluded 13 board603 :=
  copy 13 board1 board603 0xb16a4a0e629062 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded604 : Excluded 13 board604 :=
  WitnessRoutes.split 13 board604 ⟨9, by decide⟩ [[7,8,2,3,4,5,6,0,1,12,11,10,9]] [[8,7,6,5,4,3,2],[8,2,3],[8,2,1,0,6,5,4],[8,2,3,4,5,6,7],[8,7,6,0,1,12,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded602 : Excluded 13 board602 :=
  WitnessRoutes.split 13 board602 ⟨2, by decide⟩ [[0,1,12,11,10,9,8,7,6,5,4,3,2]] [[1,12,11,10,9,8,7],[3,4,5,6,7,8,9],[1,0,6,7,8,9,10],[1,12,11],[3,4,5,6,0,1,12]] (by decide +kernel)
    [board603, board604] (by rfl) ⟨excluded603, ⟨excluded604, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded606 : Excluded 13 board606 :=
  copy 13 board447 board606 0x262d4941cc520c20 (by decide +kernel) excluded447
set_option maxRecDepth 10000 in
private theorem excluded607 : Excluded 13 board607 :=
  copy 13 board438 board607 0x898b5250731483 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded605 : Excluded 13 board605 :=
  WitnessRoutes.split 13 board605 ⟨3, by decide⟩ [[0,1,2,12,11,10,9,8,7,6,5,4,3]] [[2,12,11,10,9,8,7],[2,1,0,6,7,8,9],[4,5,6,7,8,9,10],[2,12,11],[4,5,6,0,1,2,12]] (by decide +kernel)
    [board606, board607] (by rfl) ⟨excluded606, ⟨excluded607, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded608 : Excluded 13 board608 :=
  copy 13 board605 board608 0xc5a9283980110c85 (by decide +kernel) excluded605
set_option maxRecDepth 10000 in
private theorem excluded609 : Excluded 13 board609 :=
  copy 13 board602 board609 0xc5a9283980110c85 (by decide +kernel) excluded602
set_option maxRecDepth 10000 in
private theorem excluded610 : Excluded 13 board610 :=
  copy 13 board438 board610 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded611 : Excluded 13 board611 :=
  copy 13 board287 board611 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded612 : Excluded 13 board612 :=
  copy 13 board1 board612 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded601 : Excluded 13 board601 :=
  WitnessRoutes.split 13 board601 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9]] (by decide +kernel)
    [board602, board605, board608, board609, board610, board611, board612] (by rfl) ⟨excluded602, ⟨excluded605, ⟨excluded608, ⟨excluded609, ⟨excluded610, ⟨excluded611, ⟨excluded612, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded613 : Excluded 13 board613 :=
  copy 13 board1 board613 0xc5a9283980110c85 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded616 : Excluded 13 board616 :=
  WitnessRoutes.split 13 board616 ⟨2, by decide⟩ [[5,4,3,12,11,10,9,8,7,6,0,1,2]] [[3,12,11,10,9,5,4],[3,4,5],[1,0,6,5,9,8,7],[1,0,6,7,8,9,10],[3,12,11],[1,0,6,5,4,3,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded617 : Excluded 13 board617 :=
  copy 13 board287 board617 0x886462d4941cc5 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded618 : Excluded 13 board618 :=
  copy 13 board438 board618 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded619 : Excluded 13 board619 :=
  copy 13 board1 board619 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded615 : Excluded 13 board615 :=
  WitnessRoutes.split 13 board615 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,5,6,0,1],[11,10,9,5,4,3,2],[11,10,9,8,7,6,5]] (by decide +kernel)
    [board616, board617, board618, board619] (by rfl) ⟨excluded616, ⟨excluded617, ⟨excluded618, ⟨excluded619, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded620 : Excluded 13 board620 :=
  copy 13 board438 board620 0xc5a92520c41018e8 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded622 : Excluded 13 board622 :=
  copy 13 board1 board622 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded621 : Excluded 13 board621 :=
  WitnessRoutes.split 13 board621 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,8,7,6,0,1],[11,10,9,5,4,3,2],[11,10,8,9,5,4,3],[11,10,8,7,6,5,4],[11,10,9,8,7,6,5],[11,10,8,9,5,6,7],[11,10,8],[11,10,9]] (by decide +kernel)
    [board622] (by rfl) ⟨excluded622, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded614 : Excluded 13 board614 :=
  WitnessRoutes.split 13 board614 ⟨8, by decide⟩ [[12,11,10,9,5,4,3,2,1,0,6,7,8]] [[7,6,5,4,3,2,1],[9,5,6,0,1,2,3],[9,5,4],[7,6,5],[9,10,11],[7,6,5,9,10,11,12]] (by decide +kernel)
    [board615, board620, board621] (by rfl) ⟨excluded615, ⟨excluded620, ⟨excluded621, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded625 : Excluded 13 board625 :=
  copy 13 board438 board625 0x941cc0088642a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded626 : Excluded 13 board626 :=
  copy 13 board438 board626 0x886462d4941cc5 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded627 : Excluded 13 board627 :=
  copy 13 board438 board627 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded628 : Excluded 13 board628 :=
  copy 13 board287 board628 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded624 : Excluded 13 board624 :=
  WitnessRoutes.split 13 board624 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,5,4,3,2,1],[11,10,5,6,0,1,2],[11,10,5]] (by decide +kernel)
    [board625, board626, board627, board628] (by rfl) ⟨excluded625, ⟨excluded626, ⟨excluded627, ⟨excluded628, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded629 : Excluded 13 board629 :=
  copy 13 board541 board629 0xc5a8a41882941cc0 (by decide +kernel) excluded541
set_option maxRecDepth 10000 in
private theorem excluded630 : Excluded 13 board630 :=
  copy 13 board614 board630 0xc5a928398a418820 (by decide +kernel) excluded614
set_option maxRecDepth 10000 in
private theorem excluded631 : Excluded 13 board631 :=
  copy 13 board1 board631 0xc5a8a41882031d09 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded634 : Excluded 13 board634 :=
  copy 13 board438 board634 0x941cc0088642a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded635 : Excluded 13 board635 :=
  copy 13 board438 board635 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded633 : Excluded 13 board633 :=
  WitnessRoutes.split 13 board633 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,9,8,7,6,0,1],[11,9,10,5,4,3,2],[11,9,8,7,6,5,4],[11,10,5],[11,9,10]] (by decide +kernel)
    [board634, board635] (by rfl) ⟨excluded634, ⟨excluded635, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded636 : Excluded 13 board636 :=
  WitnessRoutes.split 13 board636 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,9,8,7,6,0,1],[11,9,10,5,4,3,2],[11,10,5,6,7,8,3],[11,9,8,7,6,5,4],[11,10,5],[11,10,5,4,3,8,7],[11,9,8],[11,10,9],[11,9,10]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded632 : Excluded 13 board632 :=
  WitnessRoutes.split 13 board632 ⟨8, by decide⟩ [[12,11,9,10,5,4,3,2,1,0,6,7,8]] [[7,6,5,4,3,2,1],[9,10,5,6,0,1,2],[7,6,0,1,2,3,4],[7,6,5],[9,11,10],[9,10,11],[9,11,12]] (by decide +kernel)
    [board633, board636] (by rfl) ⟨excluded633, ⟨excluded636, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded623 : Excluded 13 board623 :=
  WitnessRoutes.split 13 board623 ⟨9, by decide⟩ [[12,11,10,5,4,3,2,1,0,6,7,8,9]] [[8,7,6,5,4,3,2],[8,7,6,0,1,2,3],[10,5,4],[10,11,12]] (by decide +kernel)
    [board624, board629, board630, board631, board632] (by rfl) ⟨excluded624, ⟨excluded629, ⟨excluded630, ⟨excluded631, ⟨excluded632, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded639 : Excluded 13 board639 :=
  WitnessRoutes.split 13 board639 ⟨7, by decide⟩ [[2,3,4,5,6,0,1,12,11,10,9,8,7]] [[8,9,10,11,12,1,2],[6,5,11,12,1,2,3],[6,5,4],[6,0,1,2,3,4,5],[6,0,1,12,11,10,9],[6,5,4,3,2,1,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded640 : Excluded 13 board640 :=
  copy 13 board438 board640 0xa4a0e6004432156c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded641 : Excluded 13 board641 :=
  copy 13 board438 board641 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded642 : Excluded 13 board642 :=
  copy 13 board287 board642 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded638 : Excluded 13 board638 :=
  WitnessRoutes.split 13 board638 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,5,6,0,1,2,3],[11,5,4],[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board639, board640, board641, board642] (by rfl) ⟨excluded639, ⟨excluded640, ⟨excluded641, ⟨excluded642, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded644 : Excluded 13 board644 :=
  copy 13 board438 board644 0xa4a0e6004432156c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded645 : Excluded 13 board645 :=
  copy 13 board438 board645 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded643 : Excluded 13 board643 :=
  WitnessRoutes.split 13 board643 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,5,6,0,1,2,3],[11,5,4],[11,10,1,2,3,4,5],[11,10,1,0,6,7,8],[11,10,9],[11,5,4,3,2,1,10]] (by decide +kernel)
    [board644, board645] (by rfl) ⟨excluded644, ⟨excluded645, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded646 : Excluded 13 board646 :=
  copy 13 board623 board646 0xc5a928398a418820 (by decide +kernel) excluded623
set_option maxRecDepth 10000 in
private theorem excluded647 : Excluded 13 board647 :=
  copy 13 board1 board647 0xc59483104063a12a (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded637 : Excluded 13 board637 :=
  WitnessRoutes.split 13 board637 ⟨10, by decide⟩ [[12,11,5,4,3,2,1,0,6,7,8,9,10]] [[9,8,7,6,0,1,2],[9,8,7,6,5,4,3],[11,5,4],[9,8,7],[9,8,7,6,5,11,12]] (by decide +kernel)
    [board638, board643, board646, board647] (by rfl) ⟨excluded638, ⟨excluded643, ⟨excluded646, ⟨excluded647, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded600 : Excluded 13 board600 :=
  WitnessRoutes.split 13 board600 ⟨5, by decide⟩ [[12,11,10,9,8,7,6,0,1,2,3,4,5]] [[6,0,1],[4,3,2],[4,3,2,1,0,6,7],[6,7,8],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board601, board613, board614, board623, board637] (by rfl) ⟨excluded601, ⟨excluded613, ⟨excluded614, ⟨excluded623, ⟨excluded637, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded648 : Excluded 13 board648 :=
  copy 13 board240 board648 0xc5a928398a418820 (by decide +kernel) excluded240
set_option maxRecDepth 10000 in
private theorem excluded649 : Excluded 13 board649 :=
  copy 13 board555 board649 0xc5a928398a418820 (by decide +kernel) excluded555
set_option maxRecDepth 10000 in
private theorem excluded652 : Excluded 13 board652 :=
  copy 13 board615 board652 0xc5a9283980110c85 (by decide +kernel) excluded615
set_option maxRecDepth 10000 in
private theorem excluded653 : Excluded 13 board653 :=
  copy 13 board438 board653 0xc5a928398a418820 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded654 : Excluded 13 board654 :=
  copy 13 board1 board654 0xc5a9283980110c85 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded657 : Excluded 13 board657 :=
  copy 13 board438 board657 0x2190a63a12a5b020 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded658 : Excluded 13 board658 :=
  copy 13 board438 board658 0xa4a0e6004432156c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded656 : Excluded 13 board656 :=
  WitnessRoutes.split 13 board656 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,5,4,3,2,1,0],[11,5,6,0,1,2,3],[11,5,4],[11,10,9,8,7,6,5],[11,5,6],[11,5,6,0,9,8,7]] (by decide +kernel)
    [board657, board658] (by rfl) ⟨excluded657, ⟨excluded658, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded655 : Excluded 13 board655 :=
  WitnessRoutes.split 13 board655 ⟨10, by decide⟩ [[12,11,5,4,3,2,1,0,6,7,8,9,10]] [[11,5,4,3,2,1,0],[9,0,1],[9,0,6,5,4,3,2],[9,8,7,6,5,4,3],[11,5,4],[9,0,1,2,3,4,5],[9,0,6],[9,8,7],[9,8,7,6,5,11,12]] (by decide +kernel)
    [board656] (by rfl) ⟨excluded656, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded651 : Excluded 13 board651 :=
  WitnessRoutes.split 13 board651 ⟨5, by decide⟩ [[12,11,10,9,8,7,6,0,1,2,3,4,5]] [[6,0,1],[4,3,2],[4,3,2,1,0,6,7],[4,3,2,1,0,9,10],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board652, board653, board654, board655] (by rfl) ⟨excluded652, ⟨excluded653, ⟨excluded654, ⟨excluded655, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded659 : Excluded 13 board659 :=
  copy 13 board438 board659 0xc5a92008864298e8 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded662 : Excluded 13 board662 :=
  copy 13 board1 board662 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded661 : Excluded 13 board661 :=
  WitnessRoutes.split 13 board661 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,7,6,0],[11,10,8,7,6,0,1],[11,10,8,9,0,1,2],[11,10,9,0,1,2,3],[11,10,8,7,6,5,4],[11,10,8,9,0,6,5],[11,10,9]] (by decide +kernel)
    [board662] (by rfl) ⟨excluded662, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded663 : Excluded 13 board663 :=
  copy 13 board438 board663 0xc5a90900443214c7 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded660 : Excluded 13 board660 :=
  WitnessRoutes.split 13 board660 ⟨7, by decide⟩ [[12,11,10,8,9,0,1,2,3,4,5,6,7]] [[8,9,0],[6,0,1],[8,9,0,6,5,4,3],[6,5,4],[6,0,1,2,3,4,5],[6,0,9],[8,9,10],[8,10,11],[6,0,9,8,10,11,12]] (by decide +kernel)
    [board661, board663] (by rfl) ⟨excluded661, ⟨excluded663, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded650 : Excluded 13 board650 :=
  WitnessRoutes.split 13 board650 ⟨8, by decide⟩ [[12,11,10,9,0,1,2,3,4,5,6,7,8]] [[7,6,0],[9,0,1],[9,0,6,5,4,3,2],[7,6,0,1,2,3,4],[7,6,5],[9,0,6],[9,10,11],[7,6,0,9,10,11,12]] (by decide +kernel)
    [board651, board659, board660] (by rfl) ⟨excluded651, ⟨excluded659, ⟨excluded660, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded665 : Excluded 13 board665 :=
  copy 13 board623 board665 0xc5a9283980110c85 (by decide +kernel) excluded623
set_option maxRecDepth 10000 in
private theorem excluded666 : Excluded 13 board666 :=
  copy 13 board438 board666 0xc5a928398a418820 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded667 : Excluded 13 board667 :=
  copy 13 board1 board667 0xc5a9283980110c85 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded664 : Excluded 13 board664 :=
  WitnessRoutes.split 13 board664 ⟨5, by decide⟩ [[12,11,10,9,8,7,6,0,1,2,3,4,5]] [[6,0,1],[4,3,2],[4,3,2,1,0,6,7],[6,7,8],[4,3,2,1,0,10,9],[6,0,10],[4,3,2,1,0,10,11],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board665, board666, board667] (by rfl) ⟨excluded665, ⟨excluded666, ⟨excluded667, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded669 : Excluded 13 board669 :=
  copy 13 board637 board669 0xc5a9283980110c85 (by decide +kernel) excluded637
set_option maxRecDepth 10000 in
private theorem excluded670 : Excluded 13 board670 :=
  copy 13 board1 board670 0xc5a9283980110c85 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded671 : Excluded 13 board671 :=
  copy 13 board650 board671 0xc5a9283980110c85 (by decide +kernel) excluded650
set_option maxRecDepth 10000 in
private theorem excluded668 : Excluded 13 board668 :=
  WitnessRoutes.split 13 board668 ⟨5, by decide⟩ [[12,11,10,9,8,7,6,0,1,2,3,4,5]] [[6,7,8,9,10,11,0],[6,0,1],[4,3,2],[4,3,2,1,0,6,7],[6,7,8],[4,3,2,1,0,11,10],[6,0,11],[4,3,2,1,0,11,12]] (by decide +kernel)
    [board669, board670, board671] (by rfl) ⟨excluded669, ⟨excluded670, ⟨excluded671, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded599 : Excluded 13 board599 :=
  WitnessRoutes.split 13 board599 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[6,5,4],[1,2,3,4,5,6,7],[6,7,8],[6,7,8,9,10,11,12]] (by decide +kernel)
    [board600, board648, board649, board650, board664, board668] (by rfl) ⟨excluded600, ⟨excluded648, ⟨excluded649, ⟨excluded650, ⟨excluded664, ⟨excluded668, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded675 : Excluded 13 board675 :=
  copy 13 board599 board675 0x2190a63a12a5b020 (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded677 : Excluded 13 board677 :=
  WitnessRoutes.split 13 board677 ⟨9, by decide⟩ [[4,5,6,7,8,0,1,2,3,12,11,10,9]] [[8,0,1],[8,7,6,5,4,3,2],[8,7,6,5,4,12,3],[8,0,1,2,3,12,4],[8,0,1,2,3,4,5],[8,7,6],[8,0,1,2,3,12,11],[10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded676 : Excluded 13 board676 :=
  WitnessRoutes.split 13 board676 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[3,2,1],[11,10,9,8,0,1,2],[3,4,5],[3,2,1,0,8,7,6],[11,10,9],[3,2,1,0,8,9,10]] (by decide +kernel)
    [board677] (by rfl) ⟨excluded677, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded678 : Excluded 13 board678 :=
  copy 13 board676 board678 0xc5a92800443214c7 (by decide +kernel) excluded676
set_option maxRecDepth 10000 in
private theorem excluded679 : Excluded 13 board679 :=
  copy 13 board599 board679 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded680 : Excluded 13 board680 :=
  copy 13 board1 board680 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded674 : Excluded 13 board674 :=
  WitnessRoutes.split 13 board674 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,8,0,1,2],[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board675, board676, board678, board679, board680] (by rfl) ⟨excluded675, ⟨excluded676, ⟨excluded678, ⟨excluded679, ⟨excluded680, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded681 : Excluded 13 board681 :=
  copy 13 board438 board681 0xc5a92800443214c7 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded682 : Excluded 13 board682 :=
  copy 13 board287 board682 0xc5a92800443214c7 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded685 : Excluded 13 board685 :=
  WitnessRoutes.split 13 board685 ⟨4, by decide⟩ [[0,1,2,3,12,11,10,9,8,7,6,5,4]] [[3,2,1],[3,2,1,0,8,7,6],[5,6,7],[3,2,1,0,8,7,9],[3,2,1,0,8,9,10],[3,12,11],[5,6,7,9,10,11,12]] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded684 : Excluded 13 board684 :=
  WitnessRoutes.split 13 board684 ⟨2, by decide⟩ [[7,6,5,4,3,12,11,10,9,8,0,1,2]] [[1,0,8,7,6,5,4],[3,4,5],[3,12,11,10,9,7,6],[3,12,11,10,9,8,7],[3,4,5,6,7,8,9],[3,4,5,6,7,9,10],[3,12,11],[1,0,8,9,10,11,12]] (by decide +kernel)
    [board685] (by rfl) ⟨excluded685, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded686 : Excluded 13 board686 :=
  copy 13 board599 board686 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded687 : Excluded 13 board687 :=
  copy 13 board438 board687 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded688 : Excluded 13 board688 :=
  copy 13 board1 board688 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded683 : Excluded 13 board683 :=
  WitnessRoutes.split 13 board683 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,7,8,0,1],[11,10,9,8,0,1,2],[11,10,9,7,6,5,4],[11,10,9,8,7,6,5],[11,10,9]] (by decide +kernel)
    [board684, board686, board687, board688] (by rfl) ⟨excluded684, ⟨excluded686, ⟨excluded687, ⟨excluded688, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded691 : Excluded 13 board691 :=
  copy 13 board599 board691 0x2190a63a12a5b020 (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded692 : Excluded 13 board692 :=
  copy 13 board438 board692 0xa4a00110c8531d6c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded693 : Excluded 13 board693 :=
  copy 13 board438 board693 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded690 : Excluded 13 board690 :=
  WitnessRoutes.split 13 board690 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,7,6,5,4,3,2],[11,7,8,0,1,2,3],[11,10,9,8,7,6,5],[11,7,6],[11,10,9]] (by decide +kernel)
    [board691, board692, board693] (by rfl) ⟨excluded691, ⟨excluded692, ⟨excluded693, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded694 : Excluded 13 board694 :=
  copy 13 board379 board694 0xc59cc520c4152500 (by decide +kernel) excluded379
set_option maxRecDepth 10000 in
private theorem excluded697 : Excluded 13 board697 :=
  copy 13 board438 board697 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded698 : Excluded 13 board698 :=
  copy 13 board1 board698 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded696 : Excluded 13 board696 :=
  WitnessRoutes.split 13 board696 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,5,4,3,2,1],[11,7,6,5,4,3,2],[11,7,8,0,1,2,3],[11,7,6],[11,10,9]] (by decide +kernel)
    [board697, board698] (by rfl) ⟨excluded697, ⟨excluded698, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded695 : Excluded 13 board695 :=
  WitnessRoutes.split 13 board695 ⟨4, by decide⟩ [[12,11,7,6,5,10,9,8,0,1,2,3,4]] [[3,2,1],[5,6,7,8,0,1,2],[3,2,1,0,8,7,6],[5,6,7],[5,10,9],[3,2,1,0,8,9,10],[5,10,11],[5,10,9,8,7,11,12]] (by decide +kernel)
    [board696] (by rfl) ⟨excluded696, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded699 : Excluded 13 board699 :=
  copy 13 board1 board699 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded689 : Excluded 13 board689 :=
  WitnessRoutes.split 13 board689 ⟨10, by decide⟩ [[12,11,7,6,5,4,3,2,1,0,8,9,10]] [[11,7,6,5,4,3,2],[9,8,7,6,5,4,3],[9,8,0,1,2,3,4],[11,7,6],[9,8,7]] (by decide +kernel)
    [board690, board694, board695, board699] (by rfl) ⟨excluded690, ⟨excluded694, ⟨excluded695, ⟨excluded699, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded700 : Excluded 13 board700 :=
  copy 13 board438 board700 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded673 : Excluded 13 board673 :=
  WitnessRoutes.split 13 board673 ⟨7, by decide⟩ [[12,11,10,9,8,0,1,2,3,4,5,6,7]] [[8,0,1],[6,5,4],[8,0,1,2,3,4,5],[8,9,10]] (by decide +kernel)
    [board674, board681, board682, board683, board689, board700] (by rfl) ⟨excluded674, ⟨excluded681, ⟨excluded682, ⟨excluded683, ⟨excluded689, ⟨excluded700, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded701 : Excluded 13 board701 :=
  copy 13 board406 board701 0xc5a928398a418820 (by decide +kernel) excluded406
set_option maxRecDepth 10000 in
private theorem excluded702 : Excluded 13 board702 :=
  copy 13 board563 board702 0xc5a928398a418820 (by decide +kernel) excluded563
set_option maxRecDepth 10000 in
private theorem excluded704 : Excluded 13 board704 :=
  copy 13 board683 board704 0xc5a92041cc520c41 (by decide +kernel) excluded683
set_option maxRecDepth 10000 in
private theorem excluded705 : Excluded 13 board705 :=
  copy 13 board287 board705 0xc5a92041cc520c41 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded706 : Excluded 13 board706 :=
  copy 13 board438 board706 0xc5a92041cc520c41 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded708 : Excluded 13 board708 :=
  copy 13 board683 board708 0xc5a92800443214c7 (by decide +kernel) excluded683
set_option maxRecDepth 10000 in
private theorem excluded709 : Excluded 13 board709 :=
  copy 13 board438 board709 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded707 : Excluded 13 board707 :=
  WitnessRoutes.split 13 board707 ⟨7, by decide⟩ [[12,11,10,9,8,0,1,2,3,4,5,6,7]] [[8,9,0],[8,0,1],[8,0,9,10,11,1,2],[8,9,10,11,1,2,3],[6,5,4],[8,0,1,2,3,4,5],[8,0,9],[8,9,10],[6,5,4,3,2,1,11]] (by decide +kernel)
    [board708, board709] (by rfl) ⟨excluded708, ⟨excluded709, trivial⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded710 : Excluded 13 board710 :=
  copy 13 board250 board710 0x7314831058b52500 (by decide +kernel) excluded250
set_option maxRecDepth 10000 in
private theorem excluded703 : Excluded 13 board703 :=
  WitnessRoutes.split 13 board703 ⟨1, by decide⟩ [[12,11,10,9,0,8,7,6,5,4,3,2,1]] [[0,8,7,6,5,4,3],[2,3,4],[0,8,7],[0,9,8],[0,8,9],[0,9,10]] (by decide +kernel)
    [board704, board705, board706, board707, board710] (by rfl) ⟨excluded704, ⟨excluded705, ⟨excluded706, ⟨excluded707, ⟨excluded710, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded712 : Excluded 13 board712 :=
  copy 13 board689 board712 0xc5a92800443214c7 (by decide +kernel) excluded689
set_option maxRecDepth 10000 in
private theorem excluded713 : Excluded 13 board713 :=
  copy 13 board287 board713 0xc5a92800443214c7 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded714 : Excluded 13 board714 :=
  copy 13 board707 board714 0xc5a9273148310408 (by decide +kernel) excluded707
set_option maxRecDepth 10000 in
private theorem excluded715 : Excluded 13 board715 :=
  copy 13 board431 board715 0xc398a4188205a928 (by decide +kernel) excluded431
set_option maxRecDepth 10000 in
private theorem excluded711 : Excluded 13 board711 :=
  WitnessRoutes.split 13 board711 ⟨7, by decide⟩ [[12,11,10,9,8,0,1,2,3,4,5,6,7]] [[6,5,4,3,2,1,0],[8,0,1],[8,9,10,11,0,1,2],[6,5,4],[8,0,1,2,3,4,5],[8,9,10],[8,0,11]] (by decide +kernel)
    [board712, board713, board714, board715] (by rfl) ⟨excluded712, ⟨excluded713, ⟨excluded714, ⟨excluded715, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded716 : Excluded 13 board716 :=
  copy 13 board438 board716 0x110c8531d0952d80 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded672 : Excluded 13 board672 :=
  WitnessRoutes.split 13 board672 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[8,7,6,5,4,3,2],[1,2,3],[8,7,6],[1,2,3,4,5,6,7],[8,9,10]] (by decide +kernel)
    [board673, board701, board702, board703, board711, board716] (by rfl) ⟨excluded673, ⟨excluded701, ⟨excluded702, ⟨excluded703, ⟨excluded711, ⟨excluded716, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded720 : Excluded 13 board720 :=
  copy 13 board438 board720 0x2190a63a12a5b020 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded721 : Excluded 13 board721 :=
  copy 13 board599 board721 0x3214c74254b60820 (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded722 : Excluded 13 board722 :=
  copy 13 board672 board722 0x8864298e84a96c (by decide +kernel) excluded672
set_option maxRecDepth 10000 in
private theorem excluded723 : Excluded 13 board723 :=
  copy 13 board599 board723 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded724 : Excluded 13 board724 :=
  copy 13 board438 board724 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded725 : Excluded 13 board725 :=
  copy 13 board1 board725 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded719 : Excluded 13 board719 :=
  WitnessRoutes.split 13 board719 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,9,0,1,2,3],[11,10,9,8,7,6,5]] (by decide +kernel)
    [board720, board721, board722, board723, board724, board725] (by rfl) ⟨excluded720, ⟨excluded721, ⟨excluded722, ⟨excluded723, ⟨excluded724, ⟨excluded725, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded726 : Excluded 13 board726 :=
  copy 13 board651 board726 0xc5a92008864298e8 (by decide +kernel) excluded651
set_option maxRecDepth 10000 in
private theorem excluded727 : Excluded 13 board727 :=
  copy 13 board438 board727 0xc5a92008864298e8 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded728 : Excluded 13 board728 :=
  copy 13 board287 board728 0xc5a92008864298e8 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded729 : Excluded 13 board729 :=
  copy 13 board1 board729 0xc5a92008864298e8 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded731 : Excluded 13 board731 :=
  copy 13 board438 board731 0x2190a63a12a5b020 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded732 : Excluded 13 board732 :=
  copy 13 board599 board732 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded733 : Excluded 13 board733 :=
  copy 13 board438 board733 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded734 : Excluded 13 board734 :=
  copy 13 board1 board734 0x8864298e84a96c (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded730 : Excluded 13 board730 :=
  WitnessRoutes.split 13 board730 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,8,9,0,1,2],[11,10,9,0,1,2,3],[11,10,8,7,6,5,4],[11,10,9,8,7,6,5],[11,10,8]] (by decide +kernel)
    [board731, board732, board733, board734] (by rfl) ⟨excluded731, ⟨excluded732, ⟨excluded733, ⟨excluded734, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded735 : Excluded 13 board735 :=
  copy 13 board287 board735 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded718 : Excluded 13 board718 :=
  WitnessRoutes.split 13 board718 ⟨8, by decide⟩ [[12,11,10,9,0,1,2,3,4,5,6,7,8]] [[9,0,1],[7,6,5],[9,10,11]] (by decide +kernel)
    [board719, board726, board727, board728, board729, board730, board735] (by rfl) ⟨excluded719, ⟨excluded726, ⟨excluded727, ⟨excluded728, ⟨excluded729, ⟨excluded730, ⟨excluded735, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded736 : Excluded 13 board736 :=
  copy 13 board256 board736 0xc5a928398a418820 (by decide +kernel) excluded256
set_option maxRecDepth 10000 in
private theorem excluded737 : Excluded 13 board737 :=
  copy 13 board417 board737 0xc5a928398a418820 (by decide +kernel) excluded417
set_option maxRecDepth 10000 in
private theorem excluded738 : Excluded 13 board738 :=
  copy 13 board567 board738 0xc5a928398a418820 (by decide +kernel) excluded567
set_option maxRecDepth 10000 in
private theorem excluded739 : Excluded 13 board739 :=
  copy 13 board650 board739 0xc5a928398a418820 (by decide +kernel) excluded650
set_option maxRecDepth 10000 in
private theorem excluded740 : Excluded 13 board740 :=
  copy 13 board703 board740 0xc5a928398a418820 (by decide +kernel) excluded703
set_option maxRecDepth 10000 in
private theorem excluded742 : Excluded 13 board742 :=
  copy 13 board730 board742 0xc5a80941cc520c41 (by decide +kernel) excluded730
set_option maxRecDepth 10000 in
private theorem excluded743 : Excluded 13 board743 :=
  copy 13 board1 board743 0xc5a80941cc520c41 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded744 : Excluded 13 board744 :=
  copy 13 board438 board744 0xc5a80941cc520c41 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded745 : Excluded 13 board745 :=
  copy 13 board660 board745 0xc5a80941cc520c41 (by decide +kernel) excluded660
set_option maxRecDepth 10000 in
private theorem excluded746 : Excluded 13 board746 :=
  copy 13 board229 board746 0x8398a41882c5a920 (by decide +kernel) excluded229
set_option maxRecDepth 10000 in
private theorem excluded741 : Excluded 13 board741 :=
  WitnessRoutes.split 13 board741 ⟨1, by decide⟩ [[12,11,10,0,9,8,7,6,5,4,3,2,1]] [[2,3,4],[0,10,9,8,7,6,5],[0,9,8],[0,10,9],[0,9,10],[0,10,11]] (by decide +kernel)
    [board742, board743, board744, board745, board746] (by rfl) ⟨excluded742, ⟨excluded743, ⟨excluded744, ⟨excluded745, ⟨excluded746, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded747 : Excluded 13 board747 :=
  copy 13 board287 board747 0x110c8531d0952d80 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded717 : Excluded 13 board717 :=
  WitnessRoutes.split 13 board717 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[9,8,7],[9,10,11]] (by decide +kernel)
    [board718, board736, board737, board738, board739, board740, board741, board747] (by rfl) ⟨excluded718, ⟨excluded736, ⟨excluded737, ⟨excluded738, ⟨excluded739, ⟨excluded740, ⟨excluded741, ⟨excluded747, trivial⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded751 : Excluded 13 board751 :=
  copy 13 board287 board751 0x2190a63a12a5b020 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded752 : Excluded 13 board752 :=
  copy 13 board438 board752 0x3214c74254b60820 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded753 : Excluded 13 board753 :=
  copy 13 board717 board753 0x8864298e84a96c (by decide +kernel) excluded717
set_option maxRecDepth 10000 in
private theorem excluded754 : Excluded 13 board754 :=
  copy 13 board599 board754 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded755 : Excluded 13 board755 :=
  copy 13 board438 board755 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded756 : Excluded 13 board756 :=
  copy 13 board287 board756 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded750 : Excluded 13 board750 :=
  WitnessRoutes.split 13 board750 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,10,0,1,2,3,4],[11,10,9,8,7,6,5]] (by decide +kernel)
    [board751, board752, board753, board754, board755, board756] (by rfl) ⟨excluded751, ⟨excluded752, ⟨excluded753, ⟨excluded754, ⟨excluded755, ⟨excluded756, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded757 : Excluded 13 board757 :=
  copy 13 board599 board757 0xc5a80110c8531d09 (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded758 : Excluded 13 board758 :=
  copy 13 board438 board758 0xc5a80110c8531d09 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded759 : Excluded 13 board759 :=
  copy 13 board1 board759 0xc5a80110c8531d09 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded762 : Excluded 13 board762 :=
  copy 13 board287 board762 0x2190a63a12a5b020 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded763 : Excluded 13 board763 :=
  copy 13 board438 board763 0x3214c74254b60820 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded764 : Excluded 13 board764 :=
  copy 13 board599 board764 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded765 : Excluded 13 board765 :=
  copy 13 board438 board765 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded761 : Excluded 13 board761 :=
  WitnessRoutes.split 13 board761 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,9,10,0,1,2,3],[11,9,8,7,6,5,4],[11,10,9,8,7,6,5]] (by decide +kernel)
    [board762, board763, board764, board765] (by rfl) ⟨excluded762, ⟨excluded763, ⟨excluded764, ⟨excluded765, trivial⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded766 : Excluded 13 board766 :=
  copy 13 board599 board766 0xc5a54008864298e8 (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded767 : Excluded 13 board767 :=
  copy 13 board1 board767 0xc5a54008864298e8 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded760 : Excluded 13 board760 :=
  WitnessRoutes.split 13 board760 ⟨8, by decide⟩ [[12,11,9,10,0,1,2,3,4,5,6,7,8]] [[7,6,5,4,3,2,1],[9,11,10,0,1,2,3],[9,10,0,1,2,3,4],[7,6,5],[9,10,11],[9,11,12]] (by decide +kernel)
    [board761, board766, board767] (by rfl) ⟨excluded761, ⟨excluded766, ⟨excluded767, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded749 : Excluded 13 board749 :=
  WitnessRoutes.split 13 board749 ⟨9, by decide⟩ [[12,11,10,0,1,2,3,4,5,6,7,8,9]] [[10,0,1],[8,7,6,5,4,3,2],[10,0,1,2,3,4,5],[8,7,6],[10,11,12]] (by decide +kernel)
    [board750, board757, board758, board759, board760] (by rfl) ⟨excluded750, ⟨excluded757, ⟨excluded758, ⟨excluded759, ⟨excluded760, trivial⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded768 : Excluded 13 board768 :=
  copy 13 board266 board768 0xc5a928398a418820 (by decide +kernel) excluded266
set_option maxRecDepth 10000 in
private theorem excluded769 : Excluded 13 board769 :=
  copy 13 board585 board769 0xc5a928398a418820 (by decide +kernel) excluded585
set_option maxRecDepth 10000 in
private theorem excluded770 : Excluded 13 board770 :=
  copy 13 board664 board770 0xc5a928398a418820 (by decide +kernel) excluded664
set_option maxRecDepth 10000 in
private theorem excluded771 : Excluded 13 board771 :=
  copy 13 board741 board771 0xc5a928398a418820 (by decide +kernel) excluded741
set_option maxRecDepth 10000 in
private theorem excluded773 : Excluded 13 board773 :=
  copy 13 board760 board773 0xc5814941cc520c41 (by decide +kernel) excluded760
set_option maxRecDepth 10000 in
private theorem excluded774 : Excluded 13 board774 :=
  copy 13 board1 board774 0xc5814941cc520c41 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded775 : Excluded 13 board775 :=
  copy 13 board599 board775 0xc5814941cc520c41 (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded772 : Excluded 13 board772 :=
  WitnessRoutes.split 13 board772 ⟨1, by decide⟩ [[12,11,0,10,9,8,7,6,5,4,3,2,1]] [[2,3,4],[0,10,9,8,7,6,5],[0,11,10,9,8,7,6],[2,3,4,5,6,7,8],[0,10,9],[0,11,10],[0,10,11],[0,11,12]] (by decide +kernel)
    [board773, board774, board775] (by rfl) ⟨excluded773, ⟨excluded774, ⟨excluded775, trivial⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded748 : Excluded 13 board748 :=
  WitnessRoutes.split 13 board748 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[10,9,8,7,6,5,4],[1,2,3,4,5,6,7],[10,9,8],[10,11,12]] (by decide +kernel)
    [board749, board768, board769, board770, board771, board772] (by rfl) ⟨excluded749, ⟨excluded768, ⟨excluded769, ⟨excluded770, ⟨excluded771, ⟨excluded772, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded779 : Excluded 13 board779 :=
  copy 13 board748 board779 0x8864298e84a96c (by decide +kernel) excluded748
set_option maxRecDepth 10000 in
private theorem excluded780 : Excluded 13 board780 :=
  copy 13 board717 board780 0x8864298e84a96c (by decide +kernel) excluded717
set_option maxRecDepth 10000 in
private theorem excluded781 : Excluded 13 board781 :=
  copy 13 board672 board781 0x8864298e84a96c (by decide +kernel) excluded672
set_option maxRecDepth 10000 in
private theorem excluded782 : Excluded 13 board782 :=
  copy 13 board599 board782 0x8864298e84a96c (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded783 : Excluded 13 board783 :=
  copy 13 board438 board783 0x8864298e84a96c (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded784 : Excluded 13 board784 :=
  copy 13 board287 board784 0x8864298e84a96c (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded778 : Excluded 13 board778 :=
  WitnessRoutes.split 13 board778 ⟨12, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[11,0,1],[11,0,1,2,3,4,5],[11,10,9]] (by decide +kernel)
    [board779, board780, board781, board782, board783, board784] (by rfl) ⟨excluded779, ⟨excluded780, ⟨excluded781, ⟨excluded782, ⟨excluded783, ⟨excluded784, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded785 : Excluded 13 board785 :=
  copy 13 board672 board785 0xc58022190a63a12a (by decide +kernel) excluded672
set_option maxRecDepth 10000 in
private theorem excluded786 : Excluded 13 board786 :=
  copy 13 board599 board786 0xc58022190a63a12a (by decide +kernel) excluded599
set_option maxRecDepth 10000 in
private theorem excluded787 : Excluded 13 board787 :=
  copy 13 board287 board787 0xc58022190a63a12a (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded788 : Excluded 13 board788 :=
  copy 13 board1 board788 0xc58022190a63a12a (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded789 : Excluded 13 board789 :=
  copy 13 board274 board789 0x941cc520c4102d8a (by decide +kernel) excluded274
set_option maxRecDepth 10000 in
private theorem excluded777 : Excluded 13 board777 :=
  WitnessRoutes.split 13 board777 ⟨10, by decide⟩ [[12,11,0,1,2,3,4,5,6,7,8,9,10]] [[11,0,1],[9,8,7,6,5,4,3],[11,0,1,2,3,4,5],[9,8,7]] (by decide +kernel)
    [board778, board785, board786, board787, board788, board789] (by rfl) ⟨excluded778, ⟨excluded785, ⟨excluded786, ⟨excluded787, ⟨excluded788, ⟨excluded789, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded790 : Excluded 13 board790 :=
  copy 13 board269 board790 0xc5a928398a418820 (by decide +kernel) excluded269
set_option maxRecDepth 10000 in
private theorem excluded791 : Excluded 13 board791 :=
  copy 13 board427 board791 0xc5a928398a418820 (by decide +kernel) excluded427
set_option maxRecDepth 10000 in
private theorem excluded792 : Excluded 13 board792 :=
  copy 13 board668 board792 0xc5a928398a418820 (by decide +kernel) excluded668
set_option maxRecDepth 10000 in
private theorem excluded793 : Excluded 13 board793 :=
  copy 13 board711 board793 0xc5a928398a418820 (by decide +kernel) excluded711
set_option maxRecDepth 10000 in
private theorem excluded794 : Excluded 13 board794 :=
  copy 13 board772 board794 0xc5a928398a418820 (by decide +kernel) excluded772
set_option maxRecDepth 10000 in
private theorem excluded795 : Excluded 13 board795 :=
  copy 13 board1 board795 0x110c8531d0952d80 (by decide +kernel) excluded1
set_option maxRecDepth 10000 in
private theorem excluded776 : Excluded 13 board776 :=
  WitnessRoutes.split 13 board776 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[11,10,9,8,7,6,5],[1,2,3,4,5,6,7],[11,10,9]] (by decide +kernel)
    [board777, board790, board791, board792, board793, board794, board795] (by rfl) ⟨excluded777, ⟨excluded790, ⟨excluded791, ⟨excluded792, ⟨excluded793, ⟨excluded794, ⟨excluded795, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded798 : Excluded 13 board798 :=
  copy 13 board274 board798 0x4298e84a96c00443 (by decide +kernel) excluded274
set_option maxRecDepth 10000 in
private theorem excluded799 : Excluded 13 board799 :=
  copy 13 board287 board799 0x62d4941cc520c41 (by decide +kernel) excluded287
set_option maxRecDepth 10000 in
private theorem excluded800 : Excluded 13 board800 :=
  copy 13 board438 board800 0x62d4941cc520c41 (by decide +kernel) excluded438
set_option maxRecDepth 10000 in
private theorem excluded801 : Excluded 13 board801 :=
  copy 13 board548 board801 0x8398a41882952d80 (by decide +kernel) excluded548
set_option maxRecDepth 10000 in
private theorem excluded802 : Excluded 13 board802 :=
  copy 13 board390 board802 0x941cc520c4152d80 (by decide +kernel) excluded390
set_option maxRecDepth 10000 in
private theorem excluded803 : Excluded 13 board803 :=
  copy 13 board776 board803 0x8864298e84a96c (by decide +kernel) excluded776
set_option maxRecDepth 10000 in
private theorem excluded797 : Excluded 13 board797 :=
  WitnessRoutes.split 13 board797 ⟨1, by decide⟩ [[0,12,11,10,9,8,7,6,5,4,3,2,1]] [[2,3,4],[0,12,11,10,9,8,7],[2,3,4,5,6,7,8],[0,12,11]] (by decide +kernel)
    [board798, board799, board800, board801, board802, board803] (by rfl) ⟨excluded798, ⟨excluded799, ⟨excluded800, ⟨excluded801, ⟨excluded802, ⟨excluded803, trivial⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded804 : Excluded 13 board804 :=
  copy 13 board273 board804 0xc5a928398a418820 (by decide +kernel) excluded273
set_option maxRecDepth 10000 in
private theorem excluded805 : Excluded 13 board805 :=
  copy 13 board434 board805 0xc5a928398a418820 (by decide +kernel) excluded434
set_option maxRecDepth 10000 in
private theorem excluded806 : Excluded 13 board806 :=
  copy 13 board589 board806 0xc5a928398a418820 (by decide +kernel) excluded589
set_option maxRecDepth 10000 in
private theorem excluded807 : Excluded 13 board807 :=
  copy 13 board672 board807 0xc5a928398a418820 (by decide +kernel) excluded672
set_option maxRecDepth 10000 in
private theorem excluded808 : Excluded 13 board808 :=
  copy 13 board717 board808 0xc5a928398a418820 (by decide +kernel) excluded717
set_option maxRecDepth 10000 in
private theorem excluded809 : Excluded 13 board809 :=
  copy 13 board776 board809 0xc5a928398a418820 (by decide +kernel) excluded776
set_option maxRecDepth 10000 in
private theorem excluded796 : Excluded 13 board796 :=
  WitnessRoutes.split 13 board796 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[12,11,10,9,8,7,6],[1,2,3,4,5,6,7],[12,11,10]] (by decide +kernel)
    [board797, board804, board805, board806, board807, board808, board809] (by rfl) ⟨excluded797, ⟨excluded804, ⟨excluded805, ⟨excluded806, ⟨excluded807, ⟨excluded808, ⟨excluded809, trivial⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 10000 in
private theorem excluded0 : Excluded 13 board0 :=
  WitnessRoutes.split 13 board0 ⟨0, by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10,11,12]] [[1,2,3],[1,2,3,4,5,6,7]] (by decide +kernel)
    [board1, board287, board438, board599, board672, board717, board748, board776, board796] (by rfl) ⟨excluded1, ⟨excluded287, ⟨excluded438, ⟨excluded599, ⟨excluded672, ⟨excluded717, ⟨excluded748, ⟨excluded776, ⟨excluded796, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem root_excluded : Excluded 13 (PackedBoard.pack (pathDiagram 13)) := by
  have root : PackedBoard.pack (pathDiagram 13) = board0 := by rfl
  rw [root]
  exact @excluded0

end W402.LongestPath.Fixed.LocalCertificate.WitnessOrder13


namespace W402.LongestPath.Fixed
open SimpleGraph

theorem bounded_two_defects_upto_local (limit : Nat) (fits : limit ≤ 21)
    (checked : ∀ order, 3 ≤ order → order ≤ limit →
      LocalCertificate.Excluded order (PackedBoard.pack (pathDiagram order))) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
      3 ≤ Fintype.card V → Fintype.card V ≤ limit → M.card ≤ 2 →
      (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
      ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  intro V _ G _ M many cap few floor ordinary
  apply W402.suffice_two_nonadjacent_upto limit ?_ V G M many cap few floor ordinary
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
    cap := capH.trans fits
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
  obtain ⟨xs, longest, lower, _⟩ := exists_bounded_longest K a (rules.floor a) rules.cap
  have upper : xs.length ≤ limit := longest.simple.length_le_card.trans capH
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  exact checked xs.length lower upper K rules longest.maximal
    (PackedBoard.real_pack (upper.trans fits) placed)

private theorem excluded_of_packet {order : Nat} (p : Packet) (verified : (p.visit order).isSome = true) :
    LocalCertificate.Excluded order (PackedBoard.pack (pathDiagram order)) := by
  intro V _ G _ a b rules maximal
  obtain ⟨out, checked⟩ := p.exists_of_visit order verified
  exact not_real_of_visit G rules order 8 p.destination (p.read order) maximal 128
    (PackedBoard.pack (pathDiagram order)) out checked

theorem up_to_thirteen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 13 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_local 13 (by decide)
  intro order lo hi
  interval_cases order
  · exact @excluded_of_packet 3 P03.packet P03.checked
  · exact @excluded_of_packet 4 P04.packet P04.checked
  · exact @excluded_of_packet 5 P05.packet P05.checked
  · exact @excluded_of_packet 6 P06.packet P06.checked
  · exact @excluded_of_packet 7 P07.packet P07.checked
  · exact @excluded_of_packet 8 P08.packet P08.checked
  · exact @excluded_of_packet 9 P09.packet P09.checked
  · exact @excluded_of_packet 10 P10.packet P10.checked
  · exact @excluded_of_packet 11 P11.packet P11.checked
  · exact @excluded_of_packet 12 P12.packet P12.checked
  · exact @LocalCertificate.WitnessOrder13.root_excluded

theorem four_or_eight_thirteen (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 13) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  obtain ⟨e, lower, ⟨copy⟩⟩ := up_to_thirteen V G M many cap few floor ordinary
  have size : 2^e ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding
  have high : e < 4 := by
    by_contra! h
    have power : (2 : Nat)^4 ≤ 2^e := Nat.pow_le_pow_right (by decide) h
    omega
  have casesE : e = 2 ∨ e = 3 := by omega
  rcases casesE with rfl | rfl
  · exact Or.inl ⟨copy⟩
  · exact Or.inr ⟨copy⟩

end W402.LongestPath.Fixed
