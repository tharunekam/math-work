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


/-! A topologically ordered table of local graph refutations. Every referenced
    row must be strictly earlier, and every child board is reconstructed. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Table

deriving instance DecidableEq for PackedBoard

inductive Move where
  | reuse (prior word : Nat)
  | pivot (vertex : Nat) (path children : List Nat)

def checkRow (n : Nat) (board : Nat → PackedBoard) (i : Nat) : Move → Bool
  | .reuse j word =>
      decide (j < i) && ((board j).included (board i) ||
        (board j).positiveEmbedding (board i) (coordinate word))
  | .pivot u path children =>
      if inside : u < (board i).size then
        let pivot : Fin (board i).size := ⟨u,inside⟩
        decide ((board i).diagram.marked u = false ∧ ((board i).diagram.knownRow pivot).card < 3) &&
          (children.all (fun j => decide (j < i)) &&
            decide ((board i).fastChildren n pivot (fronts n u [path]) = children.map board))
      else false

private theorem all_mapped {n : Nat} (board : Nat → PackedBoard) (children : List Nat)
    (each : ∀ j ∈ children, Excluded n (board j)) : AllExcluded n (children.map board) := by
  induction children with
  | nil => trivial
  | cons j js ih =>
    exact ⟨each j (by simp), ih (fun k hk => each k (List.mem_cons_of_mem _ hk))⟩

theorem row_sound (n : Nat) (board : Nat → PackedBoard) (i : Nat) (move : Move)
    (valid : checkRow n board i move = true)
    (previous : ∀ j, j < i → Excluded n (board j)) : Excluded n (board i) := by
  cases move with
  | reuse j word =>
    obtain ⟨lt, maps⟩ := Bool.and_eq_true_iff.mp valid
    exact copy n _ _ word maps (previous j (of_decide_eq_true lt))
  | pivot u path children =>
    by_cases inside : u < (board i).size
    · simp only [checkRow, dif_pos inside, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
      obtain ⟨eligible, earlier, equal⟩ := valid
      apply split n (board i) ⟨u,inside⟩ [path] eligible (children.map board) equal
      apply all_mapped
      intro j mem
      exact previous j (of_decide_eq_true (List.all_eq_true.mp earlier j mem))
    · simp [checkRow,inside] at valid

theorem table_sound (n count : Nat) (board : Nat → PackedBoard) (move : Nat → Move)
    (checked : ∀ i, i < count → checkRow n board i (move i) = true) :
    ∀ i, i < count → Excluded n (board i) := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro k ih bound
  exact row_sound n board k (move k) (checked k bound)
    (fun j earlier => ih j earlier (earlier.trans bound))

def addChords : Nat → Nat → Nat → Nat
  | 0, _, edges => edges
  | fuel+1, code, edges =>
      if code = 0 then edges else
      let u := code % 32
      let v := (code >>> 5) % 32
      addChords fuel (code >>> 10)
        (edges ||| (1 <<< (22*u+v)) ||| (1 <<< (22*v+u)))

def markBit (v : Nat) : Nat := if v = 0 then 0 else 1 <<< (v-1)

def decodeBoard (n base code : Nat) : PackedBoard :=
  ⟨n, addChords (n*n) (code >>> 10) base, markBit (code % 32) ||| markBit ((code >>> 5) % 32)⟩

def unpackChildren (width : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel+1, current, code, acc =>
      if code = 0 then acc else
      let child := current - code % (2^width)
      unpackChildren width fuel child (code >>> width) (child :: acc)

def decodeMove (n width wordBits : Nat) (wordAt : Nat → Nat) (i packed : Nat) : Move :=
  let body := packed >>> 1
  if packed % 2 = 1 then
    .reuse (body % (2^width)) (wordAt (body >>> width))
  else
    let word := wordAt ((body >>> 5) % (2^wordBits))
    .pivot (body % 32) ((List.range n).map (coordinate word))
      (unpackChildren width (n+2) i (body >>> (5+wordBits)) [])

def Span (test : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → test i = true

def chunk (test : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all (fun d => test (start+d))

theorem chunk_sound (test : Nat → Bool) (start count : Nat) (valid : chunk test start count = true) :
    Span test start (start+count) := by
  intro i lo hi
  have dist : i-start < count := by omega
  have result := List.all_eq_true.mp valid (i-start) (List.mem_range.mpr dist)
  have index : start+(i-start) = i := by omega
  change test (start+(i-start)) = true at result
  simpa only [index] using result

theorem join {test : Nat → Bool} {lo mid hi : Nat}
    (a : Span test lo mid) (b : Span test mid hi) : Span test lo hi := by
  intro i lower upper
  by_cases cut : i < mid
  · exact a i lower cut
  · exact b i (Nat.le_of_not_lt cut) upper

end W402.LongestPath.Fixed.LocalCertificate.Table

namespace W402.LongestPath.Fixed.LocalCertificate.Table.T13
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.Table

private def b5 (i : Nat) : Nat := [0x183418a1100a1,0x6198349ca1100a1,0x18660ca1100a1,0x60ca1100a1,0x18638ca1100a1,0x18649ca1100a1,0x61d86520a1100a1,0x187618a1100a1,0x618a1100a1,0x187418a1100a1,0x187520a1100a1,0x18861ca1100a1,0x61ca1100a1,0x18849ca1100a1,0x620a1100a1,0x18a58ca1100a1,0x18a598a1100a1,0x18a59ca1100a1,0x628a1100a1,0xa1100a1,0x61927310a110081,0x18761948310a110081,0x61d86310a110081,0x186310a110081,0x61d06310a110081].getD (i-0) 0
private def b6 (i : Nat) : Nat := [0x61d48310a110081,0x62187310a110081,0x187310a110081,0x62127310a110081,0x188310a110081,0x62966310a110081,0x62967310a110081,0x18a310a110081,0x310a110081,0x183310a110101,0x183310a110001,0x310a110001,0x183490a110121,0x184490a110121,0x186490a110121,0x62966490a110121,0x18a490a110121,0x490a110121,0x60d48490a110101,0x62948490a110101,0x148490a110101,0x148490a110001,0x188490a110081,0x188490a110001,0x490a110001].getD (i-25) 0
private def b4 (i : Nat) : Nat := if i < 25 then b5 i else b6 i
private def b8 (i : Nat) : Nat := [0x186510a110141,0x187510a110141,0x510a110141,0x144490a110001,0x6194449ca110121,0x6294449ca110121,0x14449ca110121,0x14449ca110001,0x510a110001,0x184518a110081,0x610a110081,0x18460ca110001,0x610a110001,0xa110001,0x183510c1100c1,0x60cc1100c1,0x610c1100c1,0x18740cc1100c1,0x187520c1100c1,0x18861cc1100c1,0x61cc1100c1,0x18849cc1100c1,0x620c1100c1,0x18a58cc1100c1,0x18a59cc1100c1].getD (i-50) 0
private def b9 (i : Nat) : Nat := [0x628c1100c1,0xc1100c1,0x61927304a3100a1,0x18761948304a3100a1,0x61d86304a3100a1,0x186304a3100a1,0x61d06304a3100a1,0x61d48304a3100a1,0x62187304a3100a1,0x187304a3100a1,0x62127304a3100a1,0x188304a3100a1,0x62966304a3100a1,0x62967304a3100a1,0x18a304a3100a1,0x304a3100a1,0x184304a310001,0x304a310001,0x183494c110121,0x184494c110121,0x61d86494c110121,0x186494c110121,0x187494c110121,0x62966494c110121,0x62967494c110121,0x18a494c110121].getD (i-75) 0
private def b7 (i : Nat) : Nat := if i < 75 then b8 i else b9 i
private def b3 (i : Nat) : Nat := if i < 50 then b4 i else b7 i
private def b12 (i : Nat) : Nat := [0x494c110121,0x62948494c110101,0x148494c110101,0x148494c110001,0x494c110001,0x184514c110141,0x186514c110141,0x61d45310c110141,0x187514c110141,0x62187514c110141,0x188514c110141,0x514c110141,0x145494c110001,0x6194549cc110121,0x6294549cc110121,0x14549cc110121,0x14549cc110001,0x61969514c110121,0x61d69514c110121,0x169514c110121,0x5a545418c110001,0x169514c110001,0x514c110001,0x187594c110001,0x188594c110001].getD (i-101) 0
private def b13 (i : Nat) : Nat := [0x594c110001,0xc110001,0x186484e3100c1,0x61d865a521100c1,0x18761921100c1,0x61921100c1,0x1864952110001,0x6192110001,0x18861d21100e1,0x18a61d21100e1,0x61d21100e1,0x1876192110001,0x61d2110001,0x62121100c1,0x6212110001,0x18a4850310181,0x18a4850410181,0x6292110181,0x18a5992110001,0x18a59d2110001,0x6292110001,0x12110001,0x60d4110141,0x6194110141,0x1875050610141].getD (i-126) 0
private def b11 (i : Nat) : Nat := if i < 126 then b12 i else b13 i
private def b15 (i : Nat) : Nat := [0x18861d4110141,0x61d4110141,0x6214110141,0x14110141,0x18750523100a1,0x18a50523100a1,0x50523100a1,0x14148cc4100c1,0x14148cc410001,0x1414912310001,0x5052310001,0x18350524100c1,0x18650524100c1,0x18850524100c1,0x6296350524100c1,0x18a50524100c1,0x50524100c1,0x141490e5100e1,0x141490e510001,0x5052410001,0x1835052710121,0x1865052710121,0x18a5052710121,0x5052710121,0x1885052710001].getD (i-151) 0
private def b16 (i : Nat) : Nat := [0x5052710001,0x1865a54110121,0x61d865a54110121,0x1875a54110121,0x5a54110121,0x1695050610101,0x61d695050610001,0x1695050610001,0x5a54110001,0x14110001,0x60d6110161,0x6116110161,0x61d6110161,0x6216110161,0x16110161,0x18358544100c1,0x18758544100c1,0x58544100c1,0x161510e5100e1,0x161510e510001,0x5854410001,0x1835854810141,0x1875854810141,0x5854810141,0x5854810001,0x18a58506100a1].getD (i-176) 0
private def b14 (i : Nat) : Nat := if i < 176 then b15 i else b16 i
private def b10 (i : Nat) : Nat := if i < 151 then b11 i else b14 i
private def b2 (i : Nat) : Nat := if i < 101 then b3 i else b10 i
private def b20 (i : Nat) : Nat := [0x62961100a1,0x18a584c410081,0x18a584c410001,0x6296110001,0x16110001,0x604e510081,0x181494c410081,0x6052510081,0x18110081,0x604a310001,0x604e310001,0x6056310001,0x18110001,0x10001,0xa010002,0x181584a01000b,0x184584a01000b,0x584a01000b,0x161510a010000,0x62961310a010104,0x62961310a010004,0x18a584a010004,0x18a584a010000,0x584a010000,0x60548310a010104].getD (i-202) 0
private def b21 (i : Nat) : Nat := [0x181310a010104,0x60527310a010004,0x181310a010004,0x184604a010104,0x184604a010004,0x604a010004,0x18138ca010125,0x18138ca010005,0x18138ca010000,0x604a010000,0xa010000,0xc010002,0x181484c010126,0x182484c010126,0x18a484c010126,0x484c010126,0x188484c010006,0x484c010006,0x125484c010000,0x484c010000,0x6052138cc010009,0x18138cc010009,0x18159cc010009,0x604c010009,0x188604c010000].getD (i-227) 0
private def b19 (i : Nat) : Nat := if i < 227 then b20 i else b21 i
private def b23 (i : Nat) : Nat := [0x604c010000,0xc010000,0x12010002,0x480c110000,0x1815852010009,0x18a5852010009,0x5852010009,0x1615212010000,0x1885852010000,0x5852010000,0x6052010000,0x12010000,0x14010002,0x6054010000,0x14010000,0x16010002,0x580a110000,0x5812110000,0x16010000,0x60148310a110104,0x180520c410104,0x600c410104,0x18049cc410124,0x18049cc410004,0x600c410004].getD (i-252) 0
private def b24 (i : Nat) : Nat := [0x60104100c4,0x6010410004,0x6118010004,0x18010004,0x600a310000,0x600e310000,0x6016310000,0x18010000,0x10000,0x604c220081,0x182604e520081,0x609815950620081,0x1826056520081,0x6098120081,0x18120081,0x18220081,0x618e120081,0x618e220081,0x6192720081,0x1876194820081,0x61d8620081,0x18620081,0x61d0620081,0x61d4820081,0x6218720081,0x18720081].getD (i-277) 0
private def b22 (i : Nat) : Nat := if i < 277 then b23 i else b24 i
private def b18 (i : Nat) : Nat := if i < 252 then b19 i else b22 i
private def b27 (i : Nat) : Nat := [0x6212720081,0x18820081,0x18a20081,0x20081,0x604a320061,0x186384a320061,0x18649ca320061,0x61d86520a320061,0x187618a320061,0x618a320061,0x187418a320061,0x187520a320061,0x18861ca320061,0x61ca320061,0x18849ca320061,0x620a320061,0x628a320061,0xa320061,0x182588a320161,0x588a320161,0x18a588a320001,0x588a320001,0x608a320001,0xa320001,0x18240cc120101].getD (i-303) 0
private def b28 (i : Nat) : Nat := [0x6090320101,0x1836090320101,0x60d0320101,0x6190320101,0x6290320101,0x10320101,0x18340ce120001,0x18640ce120061,0x18640ce120001,0x18740ce120001,0x18840ce120001,0x18a40ce120001,0x40ce120001,0x18349d03200e1,0x18849d03200e1,0x18a49d03200e1,0x49d03200e1,0x18649d0320001,0x49d0320001,0x18359d0320161,0x18759d0320161,0x59d0320161,0x1675150320001,0x18a59d0320001,0x59d0320001,0x1875950320061].getD (i-328) 0
private def b26 (i : Nat) : Nat := if i < 328 then b27 i else b28 i
private def b30 (i : Nat) : Nat := [0x61d0320061,0x61d0320001,0x10320001,0x6092320121,0x1835052320121,0x60d2320121,0x1875192320121,0x61d2320121,0x6292320121,0x12320121,0x48d0320001,0x48d0620001,0x18848ce120061,0x18848ce120001,0x6212320001,0x12320001,0x6056320161,0x60d6320161,0x6196320161,0x61d6320161,0x16320161,0x18358d4120001,0x18758d4120001,0x18a58d4120001,0x58d4120001].getD (i-354) 0
private def b31 (i : Nat) : Nat := [0x18358d4620101,0x18a58d4620101,0x58d4620101,0x163518e220001,0x18758d4620001,0x58d4620001,0x6296320001,0x16320001,0x60ce520061,0x60d2520061,0x60d4520061,0x18320061,0x183308c120001,0x183504c2200c1,0x183504c220001,0x60cc220001,0x60d8220001,0x18320001,0x20001,0xa020002,0x584a020004,0x183584a020000,0x584a020000,0x604a020000,0xa020000,0x10020004].getD (i-379) 0
private def b29 (i : Nat) : Nat := if i < 379 then b30 i else b31 i
private def b25 (i : Nat) : Nat := if i < 354 then b26 i else b29 i
private def b17 (i : Nat) : Nat := if i < 303 then b18 i else b25 i
private def b1 (i : Nat) : Nat := if i < 202 then b2 i else b17 i
private def b36 (i : Nat) : Nat := [0x18448d0020103,0x18a48d0020103,0x48d0020103,0x6292748d00200e3,0x12748d00200e3,0x12748d0020003,0x18748d0020003,0x48d0020003,0x48d0020000,0x10020000,0x12020004,0x4810320000,0x18058d2020169,0x18158d2020169,0x58d2020169,0x1635192020009,0x58d2020009,0x1634810320000,0x58d2020000,0x12020000,0x16020004,0x580a320000,0x5812320000,0x60d6020003,0x1836096020000].getD (i-405) 0
private def b37 (i : Nat) : Nat := [0x60d6020000,0x16020000,0x18020002,0x600c120000,0x6058020000,0x18020000,0x20000,0x604c2280a1,0x18159d02280a1,0x60502280a1,0x18151942280a1,0x60542280a1,0x18260523280a1,0x60981280a1,0x181280a1,0x608a0184a1,0x60921280a1,0x60981280a1,0x182280a1,0x183280a1,0x618e1280a1,0x618e2280a1,0x618e3280a1,0x61927280a1,0x18761948280a1].getD (i-430) 0
private def b35 (i : Nat) : Nat := if i < 430 then b36 i else b37 i
private def b39 (i : Nat) : Nat := [0x61d86280a1,0x186280a1,0x61d02280a1,0x61d06280a1,0x61d48280a1,0x62187280a1,0x187280a1,0x188280a1,0x18a280a1,0x280a1,0xa020801,0x604c428081,0x608c428081,0x186384c428081,0x186388c428081,0x18649cc428081,0x61d86520c428081,0x187618c428081,0x618c428081,0x187418c428081,0x187520c428081,0x18861cc428081,0x61cc428081,0x620c428081,0x628c428081].getD (i-455) 0
private def b40 (i : Nat) : Nat := [0xc428081,0x310a018401,0x18148cc428121,0x18248cc428121,0x18348cc428121,0x18a48cc428121,0x48cc428121,0x18848cc428001,0x48cc428001,0x60cc428001,0xc428001,0x6050428101,0x60d0428101,0x6110428101,0x6290428101,0x10428101,0x410e128001,0x104388e128001,0x410e228001,0x18149d04280e1,0x18849d04280e1,0x18a49d04280e1,0x49d04280e1,0x49d0428001,0x61d04280e1,0x61d0428001].getD (i-480) 0
private def b38 (i : Nat) : Nat := if i < 480 then b39 i else b40 i
private def b34 (i : Nat) : Nat := if i < 455 then b35 i else b38 i
private def b43 (i : Nat) : Nat := [0x10428001,0x6092428121,0x183490a020921,0x183490c228121,0x1835092428121,0x1836092428121,0x60d2428121,0x6112428121,0x186490e128121,0x6192428121,0x6292428121,0x12428121,0x1614910228001,0x4910228001,0x4910428001,0x4910628001,0x1835212428101,0x18a5212428101,0x5212428101,0x62948490e328061,0x148490e328061,0x148490e328001,0x5212428001,0x6212428001,0x12428001].getD (i-506) 0
private def b44 (i : Nat) : Nat := [0x181510a020941,0x6054428141,0x60d4428141,0x6194428141,0x61d4428141,0x14428141,0x1835112128001,0x1875112128061,0x1875112128001,0x18a5112128001,0x5112128001,0x5112428001,0x5112728001,0x14428001,0x610c228161,0x6116628161,0x18428161,0x6114628001,0x18428001,0x28001,0xa010000,0xa020000,0xc028002,0x300a018400,0x484c028005].getD (i-531) 0
private def b42 (i : Nat) : Nat := if i < 531 then b43 i else b44 i
private def b46 (i : Nat) : Nat := [0x62124484c028000,0x124484c028000,0x484c028000,0x604c028000,0xc028000,0x10028005,0x400a020000,0x4910028000,0x10028000,0x12028005,0x480a020000,0x480a020800,0x480c428000,0x4810428000,0x1815112028124,0x1865112028124,0x18a5112028124,0x5112028124,0x1444810628004,0x5112028004,0x144480a018400,0x5112028000,0x18448d2028003,0x6112028003,0x184480c228000].getD (i-556) 0
private def b47 (i : Nat) : Nat := [0x6112028000,0x12028000,0x14028005,0x500a020800,0x5012428000,0x14028000,0x600c228169,0x600c428169,0x6016628169,0x18028169,0x6014528009,0x6014628009,0x18028009,0x6010028000,0x6218028000,0x18028000,0x28000,0x604c0208c1,0x60502300c1,0x181300c1,0x608c0184c1,0x60903300c1,0x182300c1,0x183300c1,0x184300c1,0x187300c1].getD (i-581) 0
private def b45 (i : Nat) : Nat := if i < 581 then b46 i else b47 i
private def b41 (i : Nat) : Nat := if i < 556 then b42 i else b45 i
private def b33 (i : Nat) : Nat := if i < 506 then b34 i else b41 i
private def b51 (i : Nat) : Nat := [0x188300c1,0x18a300c1,0x300c1,0xc028c01,0x60d2530121,0x6112530121,0x61d2530121,0x6292530121,0x12530121,0x4950230001,0x18a5212530001,0x5212530001,0x12530001,0x60d4530141,0x6114530141,0x61d4530141,0x6214530141,0x14530141,0x5152130001,0x5152530001,0x5152730001,0x1835a54530121,0x1875a54530121,0x5a54530121,0x1695150330001].getD (i-607) 0
private def b52 (i : Nat) : Nat := [0x5a54530001,0x14530001,0x6056530161,0x6096530161,0x61d6530161,0x6216530161,0x16530161,0x1825954130001,0x1875954130001,0x5954130001,0x5954530001,0x5954830001,0x16530001,0x30001,0xc010000,0xc028000,0x12030126,0x480c028009,0x480c028c09,0x1815952030169,0x1825952030169,0x5952030169,0x5952030009,0x12030009,0x4810330000].getD (i-632) 0
private def b50 (i : Nat) : Nat := if i < 632 then b51 i else b52 i
private def b54 (i : Nat) : Nat := [0x18a5212030008,0x5212030008,0x148480e230000,0x5212030000,0x12030000,0x14030006,0x500c028000,0x500c028c00,0x14030000,0x16030006,0x580c028c00,0x5812530000,0x16030000,0x30000,0x18140101,0x6118340101,0x18340101,0x18440101,0x18640101,0x18a40101,0x40101,0x10038801,0x10038c01,0x60d2740061,0x60d2740001].getD (i-657) 0
private def b55 (i : Nat) : Nat := [0x6192740001,0x61d2740001,0x6292740001,0x12740001,0x6056740161,0x6116740161,0x61d6740161,0x16740161,0x59d4140001,0x18759d45400a1,0x18a59d45400a1,0x59d45400a1,0x59d4540001,0x6296740001,0x16740001,0x18740001,0x40001,0x10020000,0x10028000,0x12040002,0x4810028400,0x4810030400,0x5852040008,0x1875852040000,0x5852040000,0x6052040000].getD (i-682) 0
private def b53 (i : Nat) : Nat := if i < 682 then b54 i else b55 i
private def b49 (i : Nat) : Nat := if i < 657 then b50 i else b53 i
private def b58 (i : Nat) : Nat := [0x12040000,0x16040008,0x5810038c00,0x5812740000,0x61d6040000,0x16040000,0x18040000,0x40000,0x18148121,0x18248121,0x18448121,0x18648121,0x18748121,0x18a48121,0x48121,0x12040801,0x12040c01,0x12041001,0x12041801,0x6054848001,0x6194848001,0x61d4848001,0x6294848001,0x14848001,0x18848001].getD (i-708) 0
private def b59 (i : Nat) : Nat := [0x48001,0x12010000,0x12020000,0x12028000,0x12030000,0x12040000,0x14048002,0x5012018400,0x5012030400,0x5012038400,0x6054048000,0x14048000,0x18048000,0x48000,0x18150141,0x18250141,0x18350141,0x18650141,0x18750141,0x18850141,0x50141,0x14048c01,0x14049001,0x14049c01,0x6056950121,0x6096950121].getD (i-733) 0
private def b57 (i : Nat) : Nat := if i < 733 then b58 i else b59 i
private def b61 (i : Nat) : Nat := [0x6196950121,0x61d6950121,0x16950121,0x5a54040801,0x5a54041801,0x16950001,0x50001,0x14010000,0x14028000,0x14030000,0x14048000,0x16050002,0x5814018400,0x5814038400,0x16050000,0x50000,0x18258161,0x18358161,0x18458161,0x18658161,0x18758161,0x18858161,0x58161,0x16050801,0x16051001].getD (i-759) 0
private def b62 (i : Nat) : Nat := [0x16051801,0x16052001,0x18a58001,0x58001,0x16010000,0x16020000,0x16030000,0x16040000,0x16050000,0x18058000,0x58000,0x18018401,0x18028401,0x18030401,0x18048401,0x18050401,0x18160001,0x60001,0x18010000,0x18020000,0x18028000,0x18040000,0x18048000,0x18058000,0x60000,0x0].getD (i-784) 0
private def b60 (i : Nat) : Nat := if i < 784 then b61 i else b62 i
private def b56 (i : Nat) : Nat := if i < 759 then b57 i else b60 i
private def b48 (i : Nat) : Nat := if i < 708 then b49 i else b56 i
private def b32 (i : Nat) : Nat := if i < 607 then b33 i else b48 i
private def b0 (i : Nat) : Nat := if i < 405 then b1 i else b32 i
private def m5 (i : Nat) : Nat := [0xe,0x50,0x808e,0x40080cc,0x1005,0x50,0x112,0x8150,0x80400808e,0x280f,0x112,0x192,0x802008150,0x3017,0x8192,0x3801,0x400b,0x4815,0x802008296,0x2808010080082d8,0x50,0x112,0x8150,0x400808e,0x282d].getD (i-0) 0
private def m6 (i : Nat) : Nat := [0x112,0x192,0x802008150,0x3035,0x8192,0x4029,0x4833,0x2008296,0x8010060082d8,0x310,0x834e,0x4008386,0x3d4,0x40c,0x8e,0x504f,0x8296,0x2008040082d8,0xcc,0x296,0x20082d8,0x844e,0x48e,0x84c6,0x2004008510].getD (i-25) 0
private def m4 (i : Nat) : Nat := if i < 25 then m5 i else m6 i
private def m8 (i : Nat) : Nat := [0x1063,0x150,0x20082d8,0x5863,0x1063,0x296,0x20082d8,0x8550,0x808008592,0x5ce,0x840c,0xc047,0x2008646,0x881a04808008688,0x6d2,0x8708,0x74e,0x2883,0x112,0x192,0x802008150,0x308b,0x8192,0x5083,0x4889].getD (i-50) 0
private def m9 (i : Nat) : Nat := [0x2008296,0x808010060082d8,0x50,0x112,0x8150,0x400808e,0x289f,0x112,0x192,0x802008150,0x30a7,0x8192,0x409b,0x48a5,0x2008296,0x8010060082d8,0xf047,0x20087c8,0x708,0x806,0x848,0x808e,0x848,0x50c1,0x50c3,0x2008296].getD (i-75) 0
private def m7 (i : Nat) : Nat := if i < 75 then m8 i else m9 i
private def m3 (i : Nat) : Nat := if i < 50 then m4 i else m7 i
private def m12 (i : Nat) : Nat := [0x804008060082d8,0x296,0x82d8,0x888e,0x60088d0,0x74e,0x10d3,0x906,0x8948,0x58db,0x898e,0x2010040082d8,0x58d3,0x10d3,0x296,0x20082d8,0x89d0,0x10d1,0x948,0x20082d8,0xa0e,0x2008a50,0x20200a008a92,0x28d3,0x30f7].getD (i-101) 0
private def m13 (i : Nat) : Nat := [0x20082d8,0x801a09006008aca,0x160bb,0x150,0x8b56,0x400808e,0x170f7,0x2008bca,0xc06,0x150,0x20082d8,0x590b,0x2008c4c,0xc94,0x8cca,0x2d8,0xd0a,0x2008d50,0x510b,0x5115,0x802008296,0xa0100c0082d8,0xe0ff,0x110b,0x1b10b].getD (i-126) 0
private def m11 (i : Nat) : Nat := if i < 126 then m12 i else m13 i
private def m15 (i : Nat) : Nat := [0xdd6,0x2008150,0xe16,0x2018020082d8,0x1c90b,0x296,0x20082d8,0x1d0e9,0x8eca,0x2d8,0x1002008f08,0xe0ff,0x110b,0x1e8d3,0x1f0ff,0x8296,0x2008040082d8,0x1f871,0x900c,0x400904a,0xe0ff,0x110b,0x296,0x8020082d8,0x21115].getD (i-151) 0
private def m16 (i : Nat) : Nat := [0x20090d0,0x110b,0x110b,0x82d8,0x40082d8,0x2d8,0x1b10b,0x200910e,0x6009150,0x381203010009192,0xe07f,0x238ff,0x2915,0x3173,0x2008020082d8,0xe07f,0x2915,0x20082d8,0x240fd,0x924c,0x400928a,0xe07f,0x2915,0x20082d8,0x92d2,0x1312].getD (i-176) 0
private def m14 (i : Nat) : Nat := if i < 176 then m15 i else m16 i
private def m10 (i : Nat) : Nat := if i < 151 then m11 i else m14 i
private def m2 (i : Nat) : Nat := if i < 101 then m3 i else m10 i
private def m20 (i : Nat) : Nat := [0x934c,0x138a,0x93c6,0x4009408,0xc0200a009454,0x1488,0x14ce,0x950c,0x400954a,0x2b19b,0x2b919,0x2c07d,0x200802009646,0x800a04c0a810009682,0x2d87f,0x1712,0x1752,0x20082d8,0x2d8,0x1790,0x97ce,0x9808,0x93c6,0x808009454,0x1852].getD (i-202) 0
private def m21 (i : Nat) : Nat := [0x9890,0x319bd,0x200990e,0x1950,0x998e,0x4009808,0x19d4,0x9a10,0x9808,0x6009646,0x4816009682,0x2d8ff,0x1488,0x1a46,0x296,0x8020082d8,0x1a88,0x2008d50,0x1ad0,0x2009b0a,0x59ed,0x9712,0x1712,0x2009b4e,0x31ed].getD (i-227) 0
private def m19 (i : Nat) : Nat := if i < 227 then m20 i else m21 i
private def m23 (i : Nat) : Nat := [0x2009890,0x400c009682,0x2d927,0x2d9ed,0x371fb,0x379db,0x20082d8,0x2d8,0x381d7,0x802009c50,0x371f9,0x203002009682,0x2d973,0x371d9,0x2009682,0x2d99d,0x2d9c3,0x2da0b,0x802009682,0x2d9c5,0x9c82,0x9cd0,0x3a1ad,0x9d50,0x4009d8e].getD (i-252) 0
private def m24 (i : Nat) : Nat := [0x1dd6,0x9e0a,0x239db,0x1002009e48,0x3d21d,0x3da0f,0x3e1db,0x200802009f46,0xb020050060201c0082c0,0x2d8,0x3f23b,0x3fa3b,0xa00c,0x400a04a,0x800a084,0x41a47,0x1247,0x42247,0x42a3b,0x4323b,0x8150,0x20080400808e,0x2a53,0x4323b,0x192,0x802008150].getD (i-277) 0
private def m22 (i : Nat) : Nat := if i < 277 then m23 i else m24 i
private def m18 (i : Nat) : Nat := if i < 252 then m19 i else m22 i
private def m27 (i : Nat) : Nat := [0x325b,0x8192,0x43a3b,0x203008010020082d8,0x40a45,0x44243,0x42a3b,0x4323b,0x8150,0x80400808e,0x2a6f,0x4323b,0x192,0x802008150,0x3277,0x8192,0x43a3b,0x2808010020082d8,0x44a3b,0x82d8,0x43a3b,0x200a294,0x459d1,0x200200a304,0x234a].getD (i-303) 0
private def m28 (i : Nat) : Nat := [0xa382,0x5a91,0xa3c4,0x2412,0x43a3b,0x4008020082d8,0x23c4,0x44265,0xa444,0x248c,0x192,0x43a3b,0x1002008020082d8,0x24c2,0x2502,0x43a3b,0x8020082d8,0x42a3b,0x200a54c,0x24c2,0x4b23b,0x20082d8,0x2d8,0x43a3b,0x80200a594,0x25c2].getD (i-328) 0
private def m26 (i : Nat) : Nat := if i < 328 then m27 i else m28 i
private def m30 (i : Nat) : Nat := [0xa60a,0xa644,0x380c0300600a68e,0x2382,0x23c4,0xa6d4,0x2702,0xa74c,0x43a3b,0x4010020082d8,0x5ac9,0x4f23b,0x27cc,0xa804,0xa842,0x20080600a890,0x2084,0x51a3b,0x12c9,0x2ae3,0x2008020082d8,0x51a3b,0x2ae3,0x43a3b,0x8020082d8].getD (i-354) 0
private def m31 (i : Nat) : Nat := [0x51a3b,0x43a3b,0x20082d8,0x2902,0x2ae3,0x80200a94e,0x43a3b,0x80300200a8d4,0x5323b,0x53ae1,0x542c5,0x80200aa4a,0x5528d,0x2ace,0xaa4a,0x400a4c2,0x5623b,0x200200a3c4,0x280f01a0881400ab46,0x5728d,0x41a89,0x579d7,0x200ab46,0x581d9,0x180200ac42,0x41ac9].getD (i-379) 0
private def m29 (i : Nat) : Nat := if i < 379 then m30 i else m31 i
private def m25 (i : Nat) : Nat := if i < 354 then m26 i else m29 i
private def m17 (i : Nat) : Nat := if i < 303 then m18 i else m25 i
private def m1 (i : Nat) : Nat := if i < 202 then m2 i else m17 i
private def m36 (i : Nat) : Nat := [0x2c82,0x43a3b,0x20082d8,0x43a3b,0x82d8,0xaccc,0x2d02,0x180200ad4e,0xad84,0x1200ab46,0x41ae3,0x41b3b,0x5bae3,0x5c33d,0x20082d8,0x294e,0x200a8d4,0x41b3d,0x2009c50,0x80e00ab46,0x41b05,0x5cb23,0x41b4f,0x5d315,0x5db27].getD (i-405) 0
private def m37 (i : Nat) : Nat := [0x200af04,0x20080600ab46,0x5eb19,0x5eb5d,0x5f1d9,0x802009c82,0xc05814038080082c0,0x5fb69,0x300c,0xb04e,0x61369,0xb00c,0x300c,0x9a46,0x40100400a084,0x61a45,0x310c,0x5b77,0x80200b142,0x63379,0x1379,0x1381,0x63b79,0x42a3b,0x4323b].getD (i-430) 0
private def m35 (i : Nat) : Nat := if i < 430 then m36 i else m37 i
private def m39 (i : Nat) : Nat := [0x8150,0x8020080400808e,0x2b81,0x2b8f,0x4323b,0x43b69,0x200802008150,0x43b69,0x43a3b,0x20020380a008020082d8,0x6323b,0x2084,0x643a5,0x13a5,0x64ba5,0x42a3b,0x4323b,0x8150,0x20080400808e,0x2bb1,0x4323b,0x43b69,0x802008150,0x43b69,0x43a3b].getD (i-455) 0
private def m40 (i : Nat) : Nat := [0x203008008020082d8,0x6423b,0x2084,0x3142,0x6523b,0x43a3b,0x2008020082d8,0x43b69,0x200b2d0,0x6523b,0x20380200b306,0x2084,0x65369,0x3342,0x43a3b,0x2008020082d8,0x672a9,0x67b69,0xb402,0x2084,0x43b69,0x43a3b,0x8020082d8,0xb44c,0x3484,0xb4cc].getD (i-480) 0
private def m38 (i : Nat) : Nat := if i < 480 then m39 i else m40 i
private def m34 (i : Nat) : Nat := if i < 455 then m35 i else m38 i
private def m43 (i : Nat) : Nat := [0x8040280400b50e,0x3142,0x6ab69,0x6b369,0x6bb69,0x5bf7,0x20080200b604,0x6cb69,0x3686,0x808e,0x43a3b,0x2802010020082d8,0x2d8,0xb6c2,0x5bf5,0x6e23b,0x6ebd1,0x43a3b,0x20082d8,0x43a3b,0x82d8,0xb784,0x600b7ce,0x43b69,0x4008020380200b650].getD (i-506) 0
private def m44 (i : Nat) : Nat := [0x5fa3b,0xa084,0x70369,0x1425,0x150,0x2008020082d8,0x70369,0x384c,0xb884,0x43a3b,0x10020082d8,0x5c25,0x71a3b,0xa0080200b812,0x72369,0x72bf3,0x200b98c,0x73b69,0x200ba14,0x832080300700a009808,0x59db,0x5b27,0x74bd5,0x74a3b,0x633d1].getD (i-531) 0
private def m42 (i : Nat) : Nat := if i < 531 then m43 i else m44 i
private def m46 (i : Nat) : Nat := [0x43b69,0xb650,0x4009808,0x751f9,0x20200200bac2,0x633f5,0x5b69,0x7633b,0x802009808,0x63425,0x5b69,0x6323b,0x76c5d,0x7733b,0x77c25,0x3c02,0x43a3b,0x8020082d8,0x78a3b,0x2009c50,0x7923b,0x200bcc6,0x7a369,0xbd46,0x72369].getD (i-556) 0
private def m47 (i : Nat) : Nat := [0x200bd84,0x8020080204008009808,0x63441,0x6323b,0x63483,0x802009808,0x7bb69,0x63461,0x7c469,0x80200be4c,0x7d469,0x7c369,0x80200bed4,0x5c69,0x43b69,0x802009cd0,0x20081002024020140082c0,0x5fa3b,0x3f12,0x200a084,0x61b77,0x44cab,0x2009a46,0x7ecb7,0x7ecb1,0x43cab].getD (i-581) 0
private def m45 (i : Nat) : Nat := if i < 581 then m46 i else m47 i
private def m41 (i : Nat) : Nat := if i < 556 then m42 i else m45 i
private def m33 (i : Nat) : Nat := if i < 506 then m34 i else m41 i
private def m51 (i : Nat) : Nat := [0x43b69,0x43a3b,0x180200802008020082d8,0x7ea3b,0x3f84,0x7fb69,0x43cab,0x43a3b,0x2008020082d8,0x804ab,0x43a3b,0x82d8,0x804009ad0,0x80cab,0x7fcab,0x43cab,0x43b69,0x2008020082d8,0x8143b,0x5cd7,0x81a3b,0x80cab,0x43cab,0x20082d8,0x2d8].getD (i-607) 0
private def m52 (i : Nat) : Nat := [0x200c110,0x8020080a00c052,0x1b4e,0x82cab,0x43cab,0x43b69,0x2008020082d8,0x82cab,0x43cab,0x20082d8,0x5cf3,0x8323b,0x60080200c154,0x81207016009b0a,0x59fb,0x5c61,0x7eccf,0x5cab,0x7ea3b,0x414ab,0x82cab,0x20082d8,0xc154,0x200808009b0a,0x78cab].getD (i-632) 0
private def m50 (i : Nat) : Nat := if i < 632 then m51 i else m52 i
private def m54 (i : Nat) : Nat := [0x43a3b,0x82d8,0x83cab,0x200c20e,0x808009c50,0x7ecf3,0x5cab,0x7ea3b,0x802009b0a,0x7ed09,0x7ea3b,0x7ed2b,0x802009b0a,0x20081c020080082c0,0x4153d,0x4252,0x82d8,0x85543,0x43d3d,0x43a3b,0x1002008020082d8,0x854ab,0x85369,0x708,0xc2c4].getD (i-657) 0
private def m55 (i : Nat) : Nat := [0x43d3d,0x43cab,0x43a3b,0x2008020082d8,0x4153d,0x864ab,0x43cab,0x8020082d8,0x86af5,0x43cab,0x43a3b,0x20082d8,0xc388,0x43a3b,0x20200200c314,0x43cab,0x20080c0580200ad4e,0x5b3d,0x5c69,0x87d5b,0x87b69,0x87cab,0x8555b,0x43cab,0x200ad4e,0x881f9].getD (i-682) 0
private def m53 (i : Nat) : Nat := if i < 682 then m54 i else m55 i
private def m49 (i : Nat) : Nat := if i < 657 then m50 i else m53 i
private def m58 (i : Nat) : Nat := [0x8020180200c442,0x85571,0x85369,0x89585,0x89b5d,0x20080200ad4e,0x394ab,0x200810028020082c0,0x414ab,0x34d3d,0x43d97,0x43d3d,0x43cab,0x43a3b,0x200802008020082d8,0x78d1f,0x78cab,0x78b69,0x78a3b,0x414ab,0x43d3d,0x43cab,0x43a3b,0x2008020082d8,0x43b69].getD (i-708) 0
private def m59 (i : Nat) : Nat := [0x8020080202802009c50,0x5a0f,0x5b51,0x5c8d,0x5d2b,0x5d89,0x8a5b7,0x8a23b,0x8a4ab,0x8a529,0x8a9d9,0x8020080200c582,0x39369,0x20080200802030020082c0,0x41369,0x34cab,0x43dd5,0x43d3d,0x43cab,0x43b69,0x200802008020082d8,0x8bd3d,0x8bcab,0x8ba3b,0x41369,0x34cab].getD (i-733) 0
private def m57 (i : Nat) : Nat := if i < 733 then m58 i else m59 i
private def m61 (i : Nat) : Nat := [0x43d3d,0x43cab,0x2008020082d8,0x8c53d,0x8c23b,0x80200c650,0x8020081000c692,0x5a15,0x5c95,0x5d33,0x5dd1,0x8ddf9,0x8da3b,0x8dd3d,0x80200c702,0x200802008080082c0,0x43e0d,0x43dd5,0x43d97,0x43d3d,0x43cab,0x43b69,0x200802008020082d8,0x8ed97,0x8ed3d].getD (i-759) 0
private def m62 (i : Nat) : Nat := [0x8eb69,0x8ea3b,0x8f231,0x2008020080200aed4,0x5a1d,0x5b5f,0x5d3b,0x5d93,0x5e0b,0x3923b,0x80200802008020082c0,0x3ca31,0x8fb69,0x8fcab,0x9044b,0x90b19,0x43e35,0x20080200802009c82,0x5a39,0x5b67,0x5ca9,0x5d97,0x5dd5,0x5e35,0x80200802008020082c0,0x4b9422485a0f8380a01c0082c0].getD (i-784) 0
private def m60 (i : Nat) : Nat := if i < 784 then m61 i else m62 i
private def m56 (i : Nat) : Nat := if i < 759 then m57 i else m60 i
private def m48 (i : Nat) : Nat := if i < 708 then m49 i else m56 i
private def m32 (i : Nat) : Nat := if i < 607 then m33 i else m48 i
private def m0 (i : Nat) : Nat := if i < 405 then m1 i else m32 i
private def w3 (i : Nat) : Nat := [0x73212a5b062004a4,0x83a54b618a418820,0x74254b618a418820,0x63a12a5b062004a4,0x94296c398a418820,0x84a96c398a418820,0x952d88398a418820,0x63a12a62c6428440,0x74254c598a418820,0x84a98b398a418820,0xb62928398a418820,0xc5a928398a418820,0x84a96c18801290c7,0x74254b60c4009486,0x310025218e84a96c,0xa5b062004a44a0e6,0x63a12a5b08310025,0x73142010c894296c,0x73142010c8952d88,0x32254b620e628402,0x8398a1008644a96c,0x849cc5080432296c,0x941cc5080432296c,0x74254b61062004a6,0x63a12a5b06428440,0x32316a4a0e628402,0x418801298e84a96c,0x941cc52296c18820,0x4298e84a96c18820,0x74254b61062004c5,0x74254b6106530440,0x428c40098e84a96c,0x3100263a12a5b085,0x4188013152a5b0e8,0x730402190a94296c,0x83982010c854a96c].getD (i-0) 0
private def w4 (i : Nat) : Nat := [0x3100262154b61d09,0x4188013154b61d09,0x730402190aa5b109,0x849cc1008642a96c,0x74182010c855256c,0x83982010c855256c,0x941cc1008642a96c,0x520c40098e84a96c,0xa5b0c520ce848440,0xb52507618a418820,0x83998b524a418820,0x520c400a54b618e8,0x3214c74316a48402,0x6290620052a5b0e8,0xa5b1073148310029,0x531d0c5a92100864,0x531d04188014a96c,0x8398a4188014a96c,0x762d49418a418820,0xb5250c398a418820,0xb620e62906200549,0x62906941d8b50440,0xc5a82010d2839885,0x5218e848c400a96c,0x4298e848c400a96c,0x531d0c5a92418820,0x4298e84a98b18820,0xc5a82010c8941ca6,0x629d0920c400a96c,0x531d0920c400a96c,0x862d49398a418820,0x849cc520c400a96c,0x7418a4188015256c,0x8398a4188015256c,0x941cc520c400a96c,0x531d0952d8418820].getD (i-36) 0
private def w2 (i : Nat) : Nat := if i < 36 then w3 i else w4 i
private def w6 (i : Nat) : Nat := [0xc584021914941ca6,0x629d09510620056c,0x531d09510620056c,0x9520e6290620056c,0x941cc520c400ad8a,0x63a12a62c2010c85,0x5218e84a98b08043,0x3214c74254c58402,0x4298e84a98b08043,0xa4a0e6290620056c,0x4298e84a96c08043,0x74254b60402190c5,0x63a12520c400b16a,0x531d0952d8100864,0x4194c74254b60440,0x6290674254b60440,0xa4a0e62906b60440,0x3214c74254b60402,0x100864298e84a96c,0xc5a928398a418801,0x941cc520c400b16a,0x941cc5004432316a,0x8398a4188015b149,0x74254c5840531062,0x418820298e84a96c,0x9520e6290620058b,0x84a96c08043214c7,0x83a54b60402190c5,0x74254b6040531062,0x84a96c20c41014c7,0x74254b61062080a6,0xa4a0e6290620058b,0x84a96c08043398a4,0x3214c74254b60820,0x4298e862d4908043,0x83980110c854a96c].getD (i-72) 0
private def w7 (i : Nat) : Nat := [0x520c41018e84a96c,0x74254b6040629062,0x3214c74254b60440,0x8398a4188204a98b,0x3214c74316a48041,0x8398a4188204a96c,0x110c8531d0952d80,0x8398a41882062d49,0xa5b00110c8531d28,0x849cc520c410316a,0x7314831040c5a928,0xb52507314831040c,0x531d0952d8008864,0x4298e84a96c00443,0x11018b5250731483,0x6290674254b60022,0xa4a0e62906b60022,0x3214c74254b60041,0x21900162d4941cc5,0xb0432156a4a0e6,0x63a12a5948313020,0x531d0952d8101062,0x2190a63a12a5b020,0xc5a928398a400443,0x74254b618a400443,0x88642998b52507,0x8864298ec5a928,0x8864298e84a96c,0x53316a4a0e101062,0x898b5250731483,0xa4a0e628c800896c,0x63a12a5b041010a3,0x208083298e84a96c,0x531d0952d8208083,0x1010a63a12a5b043,0x20808531d0952d83,0x952d862900110d07].getD (i-108) 0
private def w5 (i : Nat) : Nat := if i < 108 then w6 i else w7 i
private def w1 (i : Nat) : Nat := if i < 72 then w2 i else w5 i
private def w10 (i : Nat) : Nat := [0x2190a662d4941c20,0x62900110d0952d87,0x110d8b5250731480,0x110d0c5a92731480,0x62900110d074a96c,0xa4a0620808531d6c,0x110d0952d8731480,0x531d8b5250310404,0x20808531d8b52503,0x731480088684a96c,0xa4a0e62900110d8b,0x1010a652d8742462,0x62900110d2a5b0e8,0xc5a92310404298e8,0x63a18b5246208085,0x20808531d0c5a923,0x110d2a5b10731480,0x8398a4004434a96c,0xa4a0e62900110d6c,0x1010a65250710d6c,0x7425462900110d6c,0x40044362d4941cc5,0x8398a952d8320022,0x941cc552d8320022,0x531d0952d8310404,0x74254b60c4131480,0x74254b60c4629001,0xb52507314800886c,0x310404298e84a96c,0xc5a928398a020c41,0x63a12a5b062080a4,0x63a12a5b022190a0,0x110c80298e84a96c,0x110d2a5b08041cc5,0x629062081074a96c,0x110c8531d8b52500].getD (i-145) 0
private def w11 (i : Nat) : Nat := [0x731483104084a96c,0x208107314834a96c,0x110c8531d090316a,0x8398a40254b60443,0xc5a928398a310404,0x531d0952d8320022,0xa4a0e6290620816c,0x20816c190a63a12a,0x531d0952d8020c41,0xb525073148310580,0xb16a4a0e629062,0x63a12a5b02029062,0x7314831212a5b020,0x2190a00b16a4a0e6,0x262d4941cc520c20,0x63a12a5b04101483,0x1014c74254b60864,0xc5a928398a008864,0x74254b618a008864,0xc5a9283988500443,0x74254b6188500443,0x886c5a928398a4,0x839885004434a96c,0x310405218e84a96c,0x110c8c5a928398a0,0xc5a92820c41398a0,0xc5a92820c41014c7,0x1014c710c884a96c,0x628022191074a96c,0x21910952d8731401,0x63b16a4a08310405,0x73140110c884a96c,0x362d4941cc520820,0x41b16a4a0e628022,0x63a124280221b16a,0x2080a63a12a5b064].getD (i-181) 0
private def w9 (i : Nat) : Nat := if i < 181 then w10 i else w11 i
private def w13 (i : Nat) : Nat := [0x8398a0088644a96c,0x3104052254b618e8,0x1014c7408644a96c,0xc5a92418820298e8,0x886c5a909214c7,0x2080a638c894296c,0x73140110c894296c,0x941cc5004432296c,0x6280221914b61d09,0x21914b61d09080a6,0xc5a8831040531d09,0x32316a4a0e610405,0x310405231663a12a,0x63a12a5b08310405,0x5004432316a4a0e6,0xa4a0e6280221918b,0xc5a9283980520c41,0x74254b60443214c0,0x110c85018e84a96c,0xc5a9241882041cc5,0xc5a9283988310405,0xc5a9200886441cc5,0x41882c5a920298e8,0x110c850254b618e8,0xc5a92008864298e8,0xc5a88531d0900443,0x31040941cc52296c,0x8398a462d4900443,0x31040952d84298e8,0x21918b5250731401,0x10316a4a0e629062,0x110c850316a4a0e6,0x63a12a5b00520c41,0x41882062d4941cc5,0xa4a0e6290620818b,0x952d81018a418907].getD (i-217) 0
private def w14 (i : Nat) : Nat := [0xc5a9283980110c85,0x2080c74254b60c85,0x886462d4941cc5,0xc5a92520c41018e8,0x941cc0088642a96c,0xc5a8a41882941cc0,0xc5a8a41882031d09,0x83980110c855256c,0xa4a0e6004432156c,0xc59483104063a12a,0xc5a90900443214c7,0x731483104094296c,0x952d8310408398a4,0xc5a92800443214c7,0x20810952d83214c7,0xa4a00110c8531d6c,0xc59cc520c4152500,0x4188204254531d6c,0xc5a92041cc520c41,0x7314831058b52500,0x110c8531d004a96c,0xc5a9273148310408,0xc398a4188205a928,0xc5a80941cc520c41,0x8398a41882c5a920,0x110c8531d090296c,0xc5a80110c8531d09,0xc5a54008864298e8,0x8398a4188205256c,0x941cc520c410296c,0xc5814941cc520c41,0x110c8531d095016c,0xc58022190a63a12a,0x941cc520c4102d8a,0x62d4941cc520c41,0x8398a41882952d80,0x941cc520c4152d80].getD (i-253) 0
private def w12 (i : Nat) : Nat := if i < 253 then w13 i else w14 i
private def w8 (i : Nat) : Nat := if i < 217 then w9 i else w12 i
private def w0 (i : Nat) : Nat := if i < 145 then w1 i else w8 i
private def board (i : Nat) := decodeBoard 13 0x80000500000a0000140000280000500000a0000140000280000500000a00001400002 (b0 i)
private def move (i : Nat) := decodeMove 13 10 9 w0 i (m0 i)
private def ok (i : Nat) := checkRow 13 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 24 := chunk_sound ok 0 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s24 : Span ok 24 48 := chunk_sound ok 24 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 72 := chunk_sound ok 48 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s72 : Span ok 72 96 := chunk_sound ok 72 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 120 := chunk_sound ok 96 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s120 : Span ok 120 144 := chunk_sound ok 120 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 168 := chunk_sound ok 144 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s168 : Span ok 168 192 := chunk_sound ok 168 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 216 := chunk_sound ok 192 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s216 : Span ok 216 240 := chunk_sound ok 216 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 264 := chunk_sound ok 240 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s264 : Span ok 264 288 := chunk_sound ok 264 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 312 := chunk_sound ok 288 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s312 : Span ok 312 336 := chunk_sound ok 312 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 360 := chunk_sound ok 336 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s360 : Span ok 360 384 := chunk_sound ok 360 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 408 := chunk_sound ok 384 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s408 : Span ok 408 432 := chunk_sound ok 408 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 456 := chunk_sound ok 432 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s456 : Span ok 456 480 := chunk_sound ok 456 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 504 := chunk_sound ok 480 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s504 : Span ok 504 528 := chunk_sound ok 504 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 552 := chunk_sound ok 528 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s552 : Span ok 552 576 := chunk_sound ok 552 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 600 := chunk_sound ok 576 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s600 : Span ok 600 624 := chunk_sound ok 600 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 648 := chunk_sound ok 624 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s648 : Span ok 648 672 := chunk_sound ok 648 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 696 := chunk_sound ok 672 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s696 : Span ok 696 720 := chunk_sound ok 696 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 744 := chunk_sound ok 720 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s744 : Span ok 744 768 := chunk_sound ok 744 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 792 := chunk_sound ok 768 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s792 : Span ok 792 810 := chunk_sound ok 792 18 (by decide +kernel)
private theorem checked : Span ok 0 810 :=
  (join (join (join (join (join s0 s24) (join s48 s72)) (join (join s96 s120) (join s144 s168))) (join (join (join s192 s216) (join s240 s264)) (join (join s288 s312) (join s336 (join s360 s384))))) (join (join (join (join s408 s432) (join s456 s480)) (join (join s504 s528) (join s552 s576))) (join (join (join s600 s624) (join s648 s672)) (join (join s696 s720) (join s744 (join s768 s792))))))

theorem root_excluded : Excluded 13 (PackedBoard.pack (pathDiagram 13)) := by
  have root : PackedBoard.pack (pathDiagram 13) = board 809 := by rfl
  rw [root]
  exact table_sound 13 810 board move (fun i h => checked i (Nat.zero_le _) h) 809 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.Table.T13

namespace W402.LongestPath.Fixed.LocalCertificate.Table.T14
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.Table

private def b6 (i : Nat) : Nat := [0x1a3418a1100a1,0x68ca1100a1,0x1a7520a1100a1,0x6a1a75a4a1100a1,0x1a869ca1100a1,0x69ca1100a1,0x1a849ca1100a1,0x1a85a4a1100a1,0x1a96a0a1100a1,0x6a0a1100a1,0x1a9520a1100a1,0x6a4a1100a1,0x1ab60ca1100a1,0x1ab61ca1100a1,0x1ab620a1100a1,0x6aca1100a1,0xa1100a1,0x69545310a110081,0x1a5310a110081,0x69d48310a110081,0x1a869d69310a110081,0x6a1a7310a110081,0x1a7310a110081,0x6a125310a110081].getD (i-0) 0
private def b7 (i : Nat) : Nat := [0x6a127310a110081,0x6a169310a110081,0x6a5a8310a110081,0x1a8310a110081,0x6a545310a110081,0x6a548310a110081,0x1a9310a110081,0x6ad87310a110081,0x6ad88310a110081,0x1ab310a110081,0x310a110081,0x68d83310a110181,0x69583310a110181,0x183310a110181,0x6ad83310a110101,0x6ad83310a110001,0x183310a110001,0x68d48310a110101,0x1a3310a110101,0x68d27310a110121,0x68d27310a110001,0x1a3310a110001,0x310a110001,0x68d24310a110121,0x1a3490a110121].getD (i-24) 0
private def b5 (i : Nat) : Nat := if i < 24 then b6 i else b7 i
private def b9 (i : Nat) : Nat := [0x691a3490a110121,0x1a4490a110121,0x1a5490a110121,0x1a7490a110121,0x6ad83490a110121,0x6ad84490a110121,0x1ab490a110121,0x490a110121,0x69148490a110101,0x6a548490a110101,0x6ad48490a110101,0x148490a110101,0x69d48490a110081,0x69d48490a110001,0x148490a110001,0x69188490a110181,0x69588490a110181,0x6a188490a110181,0x188490a110181,0x62166490a110001,0x6ad88490a110081,0x6ad88490a110001,0x188490a110001,0x6a186490a110081].getD (i-49) 0
private def b10 (i : Nat) : Nat := [0x1a8490a110081,0x1a8490a110001,0x490a110001,0x1a3510a110141,0x1a4510a110141,0x1a5510a110141,0x6a167510a110141,0x1a8510a110141,0x1ab510a110141,0x510a110141,0x144490a110001,0x68d4449ca110121,0x6914449ca110121,0x6ad4449ca110121,0x14449ca110121,0x6a14449ca110001,0x14449ca110001,0x6a54438ca1101c1,0x1a9510a1101c1,0x1a9510a110001,0x510a110001,0x1a4610a110181,0x1a7610a110181,0x1a8610a110181,0x610a110181].getD (i-73) 0
private def b8 (i : Nat) : Nat := if i < 73 then b9 i else b10 i
private def b4 (i : Nat) : Nat := if i < 49 then b5 i else b8 i
private def b13 (i : Nat) : Nat := [0x6918459ca110121,0x6ad8459ca110121,0x18459ca110121,0x6a18459ca110001,0x18459ca110001,0x6ad84518a110081,0x1ab610a110081,0x6ad8460ca110001,0x1ab610a110001,0x610a110001,0x69187418a110081,0x1a4418a110081,0x1a4518a110081,0x69188598a110081,0x6918a598a110081,0x1a4598a110081,0x690a110081,0x1a438ca1100e1,0x6916638ca110121,0x6916638ca110001,0x1a438ca110001,0x1a468ca110001,0x690a110001,0xa110001].getD (i-98) 0
private def b14 (i : Nat) : Nat := [0x1a3510c1100c1,0x68cc1100c1,0x1a438cc1100c1,0x6916758cc1100c1,0x1a458cc1100c1,0x690c1100c1,0x1a740cc1100c1,0x1a7520c1100c1,0x6a1a75a4c1100c1,0x1a869cc1100c1,0x69cc1100c1,0x1a849cc1100c1,0x1a85a4c1100c1,0x1a96a0c1100c1,0x6a0c1100c1,0x1a9510c1100c1,0x1a9520c1100c1,0x6a4c1100c1,0x1ab60cc1100c1,0x1ab610c1100c1,0x1ab61cc1100c1,0x1ab620c1100c1,0x6acc1100c1,0xc1100c1,0x69d48304a3100a1].getD (i-122) 0
private def b12 (i : Nat) : Nat := if i < 122 then b13 i else b14 i
private def b16 (i : Nat) : Nat := [0x1a869d69304a3100a1,0x6a1a7304a3100a1,0x1a7304a3100a1,0x6a127304a3100a1,0x6a169304a3100a1,0x6a5a8304a3100a1,0x1a8304a3100a1,0x6a548304a3100a1,0x1a9304a3100a1,0x6ad87304a3100a1,0x6ad88304a3100a1,0x1ab304a3100a1,0x304a3100a1,0x69184304a310181,0x184304a310181,0x6ad84304a310001,0x184304a310001,0x1a4304a310001,0x304a310001,0x1a4494c110121,0x1a5494c110121,0x6ad84494c110121,0x1ab494c110121,0x494c110121,0x6a548494c110101].getD (i-147) 0
private def b17 (i : Nat) : Nat := [0x6ad48494c110101,0x148494c110101,0x148494c110001,0x1a8494c110081,0x1a8494c110001,0x494c110001,0x1a3514c110141,0x6ada4514c110141,0x1a4514c110141,0x1a5514c110141,0x1a7514c110141,0x6ad84514c110141,0x6ad87514c110141,0x1ab514c110141,0x514c110141,0x145494c110001,0x68d4549cc110121,0x6914549cc110121,0x6ad4549cc110121,0x14549cc110121,0x14549cc110001,0x69169514c110121,0x6ad69514c110121,0x169514c110121,0x5a545418c110001].getD (i-172) 0
private def b15 (i : Nat) : Nat := if i < 172 then b16 i else b17 i
private def b11 (i : Nat) : Nat := if i < 147 then b12 i else b15 i
private def b3 (i : Nat) : Nat := if i < 98 then b4 i else b11 i
private def b21 (i : Nat) : Nat := [0x169514c110001,0x1a9514c110181,0x1a9514c110001,0x514c110001,0x1a4594c110161,0x1a7594c110161,0x1a8594c110161,0x594c110161,0x165514c110001,0x69165520c110141,0x69d65520c110141,0x1ab61d65520c110141,0x6ad65520c110141,0x165520c110141,0x165520c110001,0x594c110001,0x1a9694c1100a1,0x694c1100a1,0x1a5310c110001,0x1a5510c110181,0x1a5510c110001,0x694c110001,0xc110001,0x1a56912110121].getD (i-197) 0
private def b22 (i : Nat) : Nat := [0x6912110121,0x1a55992110121,0x6952110121,0x1a75992110121,0x69d2110121,0x1ab61d2110121,0x6ad2110121,0x12110121,0x1a548503100a1,0x1a748503100a1,0x1a848503100a1,0x1a948503100a1,0x6ad8748503100a1,0x1ab48503100a1,0x48503100a1,0x1ab61d2141103100c1,0x61d2141103100c1,0x69d2141103100c1,0x12141103100c1,0x1214110310001,0x6a14448503100c1,0x6ad4448503100c1,0x14448503100c1,0x695444850310001,0x1444850310001].getD (i-221) 0
private def b20 (i : Nat) : Nat := if i < 221 then b21 i else b22 i
private def b24 (i : Nat) : Nat := [0x4850310001,0x1a748504100c1,0x6a12141103100c1,0x1a848504100c1,0x1a948504100c1,0x6ad8748504100c1,0x6ad8848504100c1,0x1ab48504100c1,0x48504100c1,0x4850410001,0x1a45212110101,0x1a95212110101,0x1ab5212110101,0x5212110101,0x691875212110181,0x69d875212110181,0x6a5875212110181,0x1875212110181,0x6ad8752121100a1,0x6ad875212110001,0x1875212110001,0x69d4848503100c1,0x1a752121100c1,0x1a75212110001].getD (i-246) 0
private def b25 (i : Nat) : Nat := [0x5212110001,0x1a56212110181,0x1a86212110181,0x6212110181,0x6a18859921100c1,0x6ad8859921100c1,0x18859921100c1,0x1885992110001,0x1ab62121100c1,0x1ab6212110001,0x6212110001,0x1a8484e3100c1,0x1a848503100c1,0x6a121100c1,0x1a84952110001,0x6a12110001,0x12110001,0x6954110001,0x1a75a541100e1,0x1ab69d41100e1,0x69d41100e1,0x69d4140cc4100c1,0x1a869d69504c4100c1,0x6a1a7504c4100c1,0x1a7504c4100c1].getD (i-270) 0
private def b23 (i : Nat) : Nat := if i < 270 then b24 i else b25 i
private def b19 (i : Nat) : Nat := if i < 246 then b20 i else b23 i
private def b28 (i : Nat) : Nat := [0x1a7504c410001,0x69d4110001,0x1a858d4110101,0x1a85a54110101,0x1ab6a14110101,0x6a14110101,0x6a169504e5100e1,0x6ada8504e5100e1,0x1a8504e5100e1,0x1a8504e510001,0x1a85052710001,0x1a859d4110081,0x1a859d4110001,0x1a869d4110001,0x6a14110001,0x1a96a14110181,0x6a54110181,0x1a959d4110081,0x1a959d4110001,0x6a54110001,0x1ab69d41101a1,0x1ab6a141101a1,0x6ad41101a1,0x1ab61d4110001].getD (i-295) 0
private def b29 (i : Nat) : Nat := [0x1ab6214110001,0x6ad4110001,0x14110001,0x68d6110161,0x69d6110161,0x1a85852710161,0x1a96a16110161,0x6a16110161,0x1a961d6110161,0x6a56110161,0x16110161,0x1a358544100c1,0x1a858544100c1,0x1a958544100c1,0x6ad8358544100c1,0x1ab58544100c1,0x58544100c1,0x161510e5100e1,0x161510e510001,0x5854410001,0x1a35854810141,0x1a75854810141,0x6ad835854810141,0x6ad875854810141,0x1ab5854810141].getD (i-319) 0
private def b27 (i : Nat) : Nat := if i < 319 then b28 i else b29 i
private def b31 (i : Nat) : Nat := [0x5854810141,0x1a95854810001,0x5854810001,0x1a76296110141,0x6a1a76296110141,0x1a86296110141,0x6296110141,0x18a5852710121,0x6a18a5852710001,0x18a5852710001,0x6296110001,0x16110001,0x68d8110181,0x6918110181,0x69d8110181,0x6a18110181,0x6a58110181,0x18110181,0x1a860563100a1,0x1ab60563100a1,0x60563100a1,0x6918158d0410101,0x6ad8158d0410101,0x18158d0410101,0x18158d0410001].getD (i-344) 0
private def b32 (i : Nat) : Nat := [0x1a46056310001,0x6056310001,0x1a46056710121,0x1a96056710121,0x1ab6056710121,0x6056710121,0x6ad8159d0610141,0x18159d0610141,0x6a58159d0610001,0x18159d0610001,0x1a86056710001,0x6056710001,0x1a36056910161,0x1a46056910161,0x1a76056910161,0x1a86056910161,0x6056910161,0x69d815a54610001,0x6ad815a54610081,0x6ad815a54610001,0x1815a54610001,0x6056910001,0x6ada3604c410161,0x1ab604c410161,0x1ab6050610161].getD (i-369) 0
private def b30 (i : Nat) : Nat := if i < 369 then b31 i else b32 i
private def b26 (i : Nat) : Nat := if i < 344 then b27 i else b30 i
private def b18 (i : Nat) : Nat := if i < 295 then b19 i else b26 i
private def b2 (i : Nat) : Nat := if i < 197 then b3 i else b18 i
private def b37 (i : Nat) : Nat := [0x6ad8110161,0x6ad81518e510081,0x1ab6054610081,0x6ad8158d4610001,0x1ab6054610001,0x6ad8152106100a1,0x1ab60548100a1,0x6ad81520c410081,0x6ad81520c410001,0x1ab6054810001,0x6ad8110001,0x18110001,0x1a468545100e1,0x68545100e1,0x1ab68548100e1,0x68548100e1,0x1a162967100e1,0x6858a100e1,0x1a1100e1,0x68567494c410081,0x1a1494c410081,0x1a1514c410081,0x684c410081,0x1a140cc410001].getD (i-394) 0
private def b38 (i : Nat) : Nat := [0x1a160cc410001,0x684c410001,0x1a149106100c1,0x1a468506100c1,0x68506100c1,0x1a1418a310001,0x685835150610141,0x1a15150610141,0x685695150610081,0x685695150610001,0x1a15150610001,0x6850610001,0x1a15192410101,0x1a15a54610101,0x6854610101,0x68546490e510081,0x1a1518e510081,0x68546394a310001,0x1a1518e510001,0x6858751945100a1,0x1a161d46100a1,0x691a161d4610001,0x1a161d4610001,0x6854610001,0x1a468588598e510081].getD (i-418) 0
private def b36 (i : Nat) : Nat := if i < 418 then b37 i else b38 i
private def b40 (i : Nat) : Nat := [0x68588598e510081,0x1a1598e510081,0x685675992510081,0x1a15992510081,0x1a56856610081,0x6856610081,0x1a15996310001,0x1a160d6610001,0x6856610001,0x1a110001,0x10001,0xa010002,0x1a0584a010165,0x1a2584a010165,0x1a8584a010165,0x6a5a8584a010165,0x1a9584a010165,0x584a010165,0x68161310a010164,0x6a161310a010164,0x1a96a161310a010164,0x6a561310a010164,0x161310a010164,0x161310a01000b].getD (i-443) 0
private def b41 (i : Nat) : Nat := [0x68184584a010164,0x6a184584a010164,0x184584a010164,0x184584a01000b,0x584a01000b,0x6a161510a010144,0x6ad61510a010144,0x161510a010144,0x1ab58544480a010124,0x58544480a010124,0x58544480a010004,0x6a561510a0100e4,0x6a561510a010004,0x161510a010004,0x161510a010000,0x6818a584a010145,0x6898a584a010145,0x6a18a584a010145,0x18a584a010145,0x62961480a010005,0x18a584a010005,0x1a062961310a010144,0x1a862961310a010144,0x62961310a010144,0x62961310a010004].getD (i-467) 0
private def b39 (i : Nat) : Nat := if i < 467 then b40 i else b41 i
private def b35 (i : Nat) : Nat := if i < 443 then b36 i else b39 i
private def b44 (i : Nat) : Nat := [0x62961310a010000,0x18a584a010000,0x584a010000,0x1a1604a010005,0x1a9604a010005,0x6ad8138ca010125,0x6ad8138ca010005,0x1ab604a010005,0x604a010005,0x68581310a010004,0x6a581310a010004,0x6ad81310a0101c4,0x6ad81310a010004,0x181310a010004,0x181310a010000,0x6ad84604a010000,0x184604a010000,0x6918149ca0100e4,0x1a4604a0100e4,0x69181418a010104,0x69181418a010004,0x1a4604a010004,0x6918138ca010127,0x6918138ca010007].getD (i-492) 0
private def b45 (i : Nat) : Nat := [0x6918138ca010000,0x1a4604a010000,0x604a010000,0x1a1418a010104,0x68548490a010104,0x1a1520a010104,0x684a010104,0x1a1394a010004,0x6ada149ca010124,0x1a149ca010124,0x1a149ca010004,0x684a010004,0x6854838ca0100e5,0x1a138ca0100e5,0x1a15a4e3300a010125,0x684e3300a010125,0x1a1520e3300a010145,0x1a1520e3300a010005,0x684e3300a010005,0x1a138ca010005,0x1a138ca010000,0x684a010000,0xa010000,0xc010002,0x1a1484c010126].getD (i-516) 0
private def b43 (i : Nat) : Nat := if i < 516 then b44 i else b45 i
private def b47 (i : Nat) : Nat := [0x1a4484c010126,0x1a7484c010126,0x6ad81484c010126,0x1ab484c010126,0x484c010126,0x6a188484c010006,0x6ad88484c010006,0x188484c010006,0x1a8484c010006,0x484c010006,0x6a125484c010000,0x125484c010000,0x6952138cc010005,0x1a5484c010005,0x1a5484c010000,0x484c010000,0x1a1604c010186,0x1a7604c010186,0x604c010186,0x18159cc010006,0x1ab604c0101c6,0x1ab604c010006,0x604c010006,0x181300a010000,0x181300a310005].getD (i-541) 0
private def b48 (i : Nat) : Nat := [0x181300a310000,0x604c010000,0x1a1300a310005,0x684e3300a010005,0x1a138cc010005,0x1a140cc010005,0x1a158cc010005,0x684c010005,0x1a13008210000,0x68525310c010000,0x1a1310c010000,0x1a4684c010000,0x684c010000,0xc010000,0x12010002,0x480c110000,0x1a05852010009,0x1ab5852010009,0x5852010009,0x681615212010104,0x6a5615212010104,0x6ad615212010104,0x1615212010104,0x1615212010004,0x1615212010000].getD (i-566) 0
private def b46 (i : Nat) : Nat := if i < 566 then b47 i else b48 i
private def b42 (i : Nat) : Nat := if i < 541 then b43 i else b46 i
private def b34 (i : Nat) : Nat := if i < 492 then b35 i else b42 i
private def b52 (i : Nat) : Nat := [0x1885852010000,0x5852010000,0x1a46052010000,0x1a86052010000,0x1a96052010000,0x6052010000,0x12010000,0x14010002,0x1a16054010000,0x1a96054010000,0x1ab6054010000,0x6054010000,0x6854010000,0x14010000,0x16010002,0x580a110000,0x5812110000,0x6856010000,0x16010000,0x18010002,0x600a110000,0x600c110000,0x6012110000,0x6014110000].getD (i-591) 0
private def b53 (i : Nat) : Nat := [0x18010000,0x1a010002,0x680a110000,0x680c110000,0x6814110000,0x6816110000,0x1a010000,0x10000,0x684e520081,0x1a15212520081,0x6852520081,0x1a56854620081,0x695a120081,0x1a120081,0x1a220081,0x694c120081,0x694c220081,0x6954620081,0x1a55994620081,0x6956620081,0x1a520081,0x69d4820081,0x1a869d6920081,0x6a1a720081,0x1a720081].getD (i-615) 0
private def b51 (i : Nat) : Nat := if i < 615 then b52 i else b53 i
private def b55 (i : Nat) : Nat := [0x6a12520081,0x6a12720081,0x6a16920081,0x1a96a14120081,0x1a96a14220081,0x6a5a820081,0x1a820081,0x6a54120081,0x6a54220081,0x6a54520081,0x6a54820081,0x1a920081,0x1ab20081,0x20081,0x684a320061,0x1a5304a320061,0x1a5518a320061,0x1a5598a320061,0x694a320061,0x1a7520a320061,0x6a1a75a4a320061,0x1a869ca320061,0x69ca320061,0x1a8494a320061].getD (i-640) 0
private def b56 (i : Nat) : Nat := [0x1a849ca320061,0x1a85a4a320061,0x6a5a8504a320061,0x1a96a0a320061,0x6a0a320061,0x1a9504a320061,0x1a9514a320061,0x1a9520a320061,0x6a4a320061,0x6aca320061,0xa320061,0x1a8588a320161,0x6a582588a320161,0x1a9588a320161,0x588a320161,0x6a18a588a320141,0x18a588a320141,0x18a588a320001,0x588a320001,0x1a2608a320001,0x1a9608a320001,0x1ab608a320001,0x608a320001,0x688a320001,0xa320001].getD (i-664) 0
private def b54 (i : Nat) : Nat := if i < 664 then b55 i else b56 i
private def b50 (i : Nat) : Nat := if i < 640 then b51 i else b54 i
private def b59 (i : Nat) : Nat := [0x6850320101,0x68d0320101,0x6950320101,0x1a95050320101,0x1a95150320101,0x6a50320101,0x6ad0320101,0x10320101,0x1a340ce120001,0x1a540ce120061,0x1a540ce120001,0x1a740ce120001,0x6a16940ce120001,0x6a5a840ce120161,0x6a5a840ce120001,0x1a840ce120001,0x6a5a840ce120161,0x1a940ce120161,0x6a54840ce120001,0x1a940ce120001,0x1ab40ce120001,0x40ce120001,0x1a149d03200e1,0x1a849d03200e1].getD (i-689) 0
private def b60 (i : Nat) : Nat := [0x1a949d03200e1,0x1ab49d03200e1,0x49d03200e1,0x6a18649d0320181,0x18649d0320181,0x18649d0320001,0x49d0320001,0x1a859d0320161,0x1a961d6740cc120161,0x6a56740cc120161,0x1a959d0320161,0x59d0320161,0x6ad675150320061,0x1675150320061,0x1675150320001,0x18a59d0320141,0x18a59d0320001,0x59d0320001,0x1a361d0320001,0x1a561d0320061,0x1a561d0320001,0x1a761d0320001,0x1a961d0320001,0x1ab61d0320001,0x61d0320001].getD (i-713) 0
private def b58 (i : Nat) : Nat := if i < 713 then b59 i else b60 i
private def b62 (i : Nat) : Nat := [0x1a75150320061,0x69d0320061,0x69d6240ce120001,0x1a75890320001,0x69d0320001,0x10320001,0x1a248ce120121,0x1a25052320121,0x6892320121,0x1a348cc220121,0x68d2320121,0x1a768d2320121,0x1ab69d2320121,0x69d2320121,0x6ad2320121,0x12320121,0x48d0320001,0x48d0620001,0x1a26212320181,0x1a86212320181,0x6212320181,0x1885952320001,0x1ab6212320001,0x6212320001,0x1a848ce120061].getD (i-738) 0
private def b63 (i : Nat) : Nat := [0x1a848ce120001,0x1a85052320061,0x1a85052320001,0x6a12320001,0x12320001,0x1a158ce220161,0x6856320161,0x6956320161,0x1a858ce220161,0x6a16320161,0x1a958d0320161,0x1a96a16320161,0x6a56320161,0x16320161,0x1a858d4120061,0x1a858d4120001,0x1ab58d4120001,0x58d4120001,0x1a158d4620101,0x1a558d4620101,0x1a858d4620101,0x1ab58d4620101,0x58d4620101,0x163518e220001,0x18758d4620001].getD (i-763) 0
private def b61 (i : Nat) : Nat := if i < 763 then b62 i else b63 i
private def b57 (i : Nat) : Nat := if i < 738 then b58 i else b61 i
private def b49 (i : Nat) : Nat := if i < 689 then b50 i else b57 i
private def b33 (i : Nat) : Nat := if i < 591 then b34 i else b49 i
private def b1 (i : Nat) : Nat := if i < 394 then b2 i else b33 i
private def b69 (i : Nat) : Nat := [0x58d4620001,0x1a86296320141,0x1a86296320001,0x6296320001,0x16320001,0x6858320061,0x6858320001,0x68d8320001,0x69d8320001,0x6a58320001,0x6ad8320001,0x18320001,0x1ab68cc120141,0x68cc120141,0x1a349cc120001,0x1a35a4c120001,0x68cc120001,0x1a3508e1200e1,0x68ce1200e1,0x68ce120001,0x68d6120061,0x1a3584e2200e1,0x1a3584e220001,0x68d6120001].getD (i-788) 0
private def b70 (i : Nat) : Nat := [0x68d8120061,0x68d8120001,0x1a320001,0x20001,0xa020002,0x584a020004,0x183584a020000,0x584a020000,0x604a020004,0x18158ca020000,0x1a3604a020000,0x604a020000,0x684a020000,0xa020000,0x10020004,0x1a948d0020103,0x1ab48d0020103,0x48d0020103,0x6a52748d00200e3,0x6ad2748d00200e3,0x12748d00200e3,0x12748d0020003,0x69d8748d0020183,0x18748d0020183,0x6ad8748d0020003].getD (i-812) 0
private def b68 (i : Nat) : Nat := if i < 812 then b69 i else b70 i
private def b72 (i : Nat) : Nat := [0x18748d0020003,0x69d6148d00200c3,0x69d6148d0020003,0x1a748d0020003,0x48d0020003,0x1a248d00200c2,0x1a248d0020002,0x1a248d0020000,0x48d0020000,0x68d00200e2,0x68d655850020007,0x1a35850020007,0x1a36050020007,0x68d0020007,0x1a3400c220102,0x1a3400c220002,0x1a3400c220000,0x68d0020000,0x10020000,0x12020004,0x4810320000,0x1a058d2020169,0x1a158d2020169,0x58d2020169].getD (i-837) 0
private def b73 (i : Nat) : Nat := [0x1635192020009,0x58d2020009,0x1634810320000,0x58d2020000,0x12020000,0x16020164,0x580a32000b,0x581232000b,0x1a360d602000b,0x60d602000b,0x1a3581232000b,0x68d602000b,0x1602000b,0x5814220004,0x68d60508c220006,0x1a35814220006,0x1a35814220000,0x5814220000,0x5814620004,0x1605192320000,0x1835814620000,0x5814620000,0x1a86296020000,0x6296020000,0x16020000].getD (i-861) 0
private def b71 (i : Nat) : Nat := if i < 861 then b72 i else b73 i
private def b67 (i : Nat) : Nat := if i < 837 then b68 i else b71 i
private def b76 (i : Nat) : Nat := [0x18020004,0x600a320000,0x6016320000,0x1a3600e2200c2,0x1a3600e220002,0x1a36014220002,0x1a36898020002,0x68d8020002,0x1a36058020000,0x68d8020000,0x18020000,0x1a020002,0x680c120000,0x680e120000,0x6814120000,0x685a020000,0x1a020000,0x20000,0x684c2280a1,0x68506280a1,0x1a868566280a1,0x68566280a1,0x1a1280a1,0x1a2308a0184a1].getD (i-886) 0
private def b77 (i : Nat) : Nat := [0x1a2484c2280a1,0x1a2684c2280a1,0x688c2280a1,0x68906280a1,0x68946280a1,0x1a2618e1280a1,0x68986280a1,0x1a2280a1,0x1a3280a1,0x69d02280a1,0x69d48280a1,0x1a869d69280a1,0x6a1a7280a1,0x1a7280a1,0x6a121280a1,0x6a123280a1,0x6a127280a1,0x6a169280a1,0x6a5a8280a1,0x1a8280a1,0x1a9280a1,0x1ab280a1,0x280a1,0xa020801,0x1ab684c428081].getD (i-910) 0
private def b75 (i : Nat) : Nat := if i < 910 then b76 i else b77 i
private def b79 (i : Nat) : Nat := [0x684c428081,0x688c428081,0x1a7520c428081,0x6a1a75a4c428081,0x1a869cc428081,0x69cc428081,0x1a849cc428081,0x1a85a4c428081,0x1a96a0c428081,0x6a0c428081,0x6a4c428081,0x6acc428081,0xc428081,0x310a018401,0x1a248cc428121,0x1a348cc428121,0x1a448cc428121,0x1a748cc428121,0x1ab48cc428121,0x48cc428121,0x6918848cc428181,0x6a18848cc428181,0x18848cc428181,0x6ad8848cc428001,0x18848cc428001].getD (i-935) 0
private def b80 (i : Nat) : Nat := [0x1a848cc428001,0x48cc428001,0x1a360cc428181,0x1a760cc428181,0x60cc428181,0x18359cc428001,0x1ab60cc428001,0x60cc428001,0x68cc428001,0xc428001,0x1a15990428101,0x6850428101,0x1a258d0428101,0x6890428101,0x6910428101,0x6a50428101,0x6ad0428101,0x10428101,0x410e128001,0x104388e128001,0x1a1410e228001,0x410e228001,0x689a149d04280e1,0x1a149d04280e1,0x1a249d04280e1].getD (i-960) 0
private def b78 (i : Nat) : Nat := if i < 960 then b79 i else b80 i
private def b74 (i : Nat) : Nat := if i < 935 then b75 i else b78 i
private def b66 (i : Nat) : Nat := if i < 886 then b67 i else b74 i
private def b84 (i : Nat) : Nat := [0x1a849d04280e1,0x1a949d04280e1,0x1ab49d04280e1,0x49d04280e1,0x49d0428001,0x1a461d0428181,0x1a761d0428181,0x61d0428181,0x6918758d0428001,0x18758d0428001,0x1ab61d0428001,0x61d0428001,0x1a7410e128001,0x1a74850428061,0x1a74850428001,0x69d0428001,0x10428001,0x1a15092428121,0x6852428121,0x1a3490c228121,0x1a35092428121,0x68d2428121,0x1a4490a018521,0x1a4490e128121].getD (i-985) 0
private def b85 (i : Nat) : Nat := [0x1a45852428121,0x1a46852428121,0x6912428121,0x1a76912428121,0x69d2428121,0x6ad2428121,0x12428121,0x6a1614910228161,0x1614910228161,0x1614910228001,0x4910228001,0x4910428001,0x4910628001,0x1a15212428101,0x1a45212428101,0x1a95212428101,0x1ab5212428101,0x5212428101,0x68548490e328061,0x6a148490e328061,0x6a548490e328061,0x6ad48490e328061,0x148490e328061,0x148490e328001,0x1a75212428001].getD (i-1009) 0
private def b83 (i : Nat) : Nat := if i < 1009 then b84 i else b85 i
private def b87 (i : Nat) : Nat := [0x5212428001,0x1a46212428181,0x1a86212428181,0x6212428181,0x1885992428001,0x1ab6212428001,0x6212428001,0x1a8490a018401,0x1a8490e128001,0x1a84912128001,0x1a85852428081,0x1a85852428001,0x1a86852428081,0x1a86852428001,0x6a12428001,0x12428001,0x1a25854428141,0x6894428141,0x1a3510c428141,0x1a35110628141,0x1a35994428141,0x68d4428141,0x6914428141,0x1a8510e228141].getD (i-1034) 0
private def b88 (i : Nat) : Nat := [0x1a859d4428141,0x6a14428141,0x6ad4428141,0x14428141,0x1a25112128081,0x1a25112128001,0x1a45112128001,0x6a1625112128101,0x1a85112128101,0x1a85112128001,0x1a95112128001,0x1ab5112128001,0x5112128001,0x5112428001,0x5112728001,0x6a54428001,0x14428001,0x1a1610c228181,0x6858428181,0x6898428181,0x6918428181,0x69d8428181,0x6a18428181,0x18428181,0x1a26116128001].getD (i-1058) 0
private def b86 (i : Nat) : Nat := if i < 1058 then b87 i else b88 i
private def b82 (i : Nat) : Nat := if i < 1034 then b83 i else b86 i
private def b91 (i : Nat) : Nat := [0x1a46116128001,0x1a86116128001,0x1ab6116128001,0x6116128001,0x1845896128001,0x1a16116228001,0x6116228001,0x1a16116628101,0x1a46116628101,0x1a86116628101,0x1ab6116628101,0x6116628101,0x184598e228001,0x18459d6628001,0x1a76116628001,0x6116628001,0x6116728001,0x6ad8428001,0x18428001,0x690a018401,0x690e128001,0x6912128081,0x6912128001,0x6916128081].getD (i-1083) 0
private def b92 (i : Nat) : Nat := [0x6916128001,0x1a46052728081,0x1a46056728081,0x1a76918128081,0x6918128081,0x1a4604e3280e1,0x1a4604e328001,0x1a46052328101,0x1a46052328001,0x1a46056328001,0x1a468d8128001,0x6918128001,0x691a128001,0x1a428001,0x28001,0xa010000,0xa020000,0xc028002,0x300a018400,0x484c028005,0x1ab62124484c028000,0x62124484c028000,0x6a124484c028000,0x124484c028000,0x1a4484c028000].getD (i-1107) 0
private def b90 (i : Nat) : Nat := if i < 1107 then b91 i else b92 i
private def b94 (i : Nat) : Nat := [0x484c028000,0x604c028185,0x181300a02080c,0x1a4604c02800c,0x604c02800c,0x18159cc028000,0x1ab604c028000,0x604c028000,0x684c028000,0xc028000,0x10028005,0x400a020000,0x4910028000,0x6910028000,0x10028000,0x12028005,0x480a020000,0x480a020800,0x480c428000,0x4810428000,0x1a05112028124,0x1a55112028124,0x1ab5112028124,0x5112028124,0x1444810628004].getD (i-1132) 0
private def b95 (i : Nat) : Nat := [0x6a144480a010004,0x1a85112028004,0x5112028004,0x144480a018400,0x68d44480a020802,0x1a35112028002,0x1a35112028000,0x5112028000,0x1a06112028009,0x1a16112028009,0x6112028009,0x1844810428000,0x6a18448d2028003,0x1a86112028003,0x1a86112028000,0x6112028000,0x12028000,0x14028005,0x500a020800,0x5012428000,0x1a45012328003,0x1a458d4028003,0x6914028003,0x1a4500e228004,0x1a4500e228000].getD (i-1157) 0
private def b93 (i : Nat) : Nat := if i < 1157 then b94 i else b95 i
private def b89 (i : Nat) : Nat := if i < 1132 then b90 i else b93 i
private def b81 (i : Nat) : Nat := if i < 1083 then b82 i else b89 i
private def b65 (i : Nat) : Nat := if i < 985 then b66 i else b81 i
private def b100 (i : Nat) : Nat := [0x6914028000,0x14028000,0x18028005,0x600a020000,0x600a020800,0x600c428000,0x6012428000,0x1a46012128124,0x1a46012128009,0x1a46012428009,0x1a46012528009,0x6918028009,0x1a46218028000,0x1a86918028000,0x6918028000,0x18028000,0x1a028002,0x680a018400,0x680a128000,0x680e128000,0x6812128000,0x6816128000,0x685a028000,0x1a028000].getD (i-1182) 0
private def b101 (i : Nat) : Nat := [0x28000,0x684c0208c1,0x684e2300c1,0x1a162962300c1,0x68562300c1,0x1a1300c1,0x69da2300c1,0x6ada2300c1,0x1a2300c1,0x1a3300c1,0x1a4300c1,0x69d02300c1,0x69d03300c1,0x69d48300c1,0x6a1a7300c1,0x1a7300c1,0x1a8300c1,0x1a9300c1,0x1ab300c1,0x300c1,0xc028c01,0x6852530121,0x1a2494e330121,0x6892530121,0x6912530121].getD (i-1206) 0
private def b99 (i : Nat) : Nat := if i < 1206 then b100 i else b101 i
private def b103 (i : Nat) : Nat := [0x6952530121,0x6ad2530121,0x12530121,0x4950230001,0x1a15212530101,0x1a25212530101,0x1a95212530101,0x1ab5212530101,0x5212530101,0x148494e330001,0x5212530001,0x6a12530001,0x12530001,0x68d4530141,0x6914530141,0x6954530141,0x1a7514c020941,0x69d4530141,0x6ad4530141,0x14530141,0x5152130001,0x5152530001,0x5152730001,0x1a45a54530121].getD (i-1231) 0
private def b104 (i : Nat) : Nat := [0x1ab5a54530121,0x5a54530121,0x6ad695150330061,0x1695150330061,0x1695150330001,0x5a54530001,0x6a54530001,0x14530001,0x68d6530161,0x6916530161,0x69d6530161,0x6a16530161,0x16530161,0x1a35954130001,0x1a85954130001,0x1ab5954130001,0x5954130001,0x5954530001,0x5954830001,0x16530001,0x694c020961,0x1a56852430161,0x6952430161,0x1a530161,0x6954430001].getD (i-1255) 0
private def b102 (i : Nat) : Nat := if i < 1255 then b103 i else b104 i
private def b98 (i : Nat) : Nat := if i < 1231 then b99 i else b102 i
private def b107 (i : Nat) : Nat := [0x6954530001,0x1a530001,0x30001,0xc010000,0xc028000,0x12030006,0x480c028000,0x480c028c00,0x1a05952030169,0x1a35952030169,0x1a45952030169,0x5952030169,0x165481033000b,0x595203000b,0x1655212030000,0x5952030000,0x12030000,0x14030006,0x500c028000,0x500c028c00,0x6954030000,0x14030000,0x16030006,0x580c028c00].getD (i-1280) 0
private def b108 (i : Nat) : Nat := [0x5812530000,0x1a55810230002,0x1a56896030002,0x6956030002,0x1a55812130000,0x1a56856030000,0x6956030000,0x16030000,0x1a030002,0x680c018400,0x680c130000,0x6812130000,0x6814130000,0x1a030000,0x30000,0x6892340101,0x68da240101,0x1a240101,0x68d2440101,0x1a468d6940101,0x691a340101,0x1a340101,0x1a440101,0x1a540101,0x1a940101].getD (i-1304) 0
private def b106 (i : Nat) : Nat := if i < 1304 then b107 i else b108 i
private def b110 (i : Nat) : Nat := [0x1ab40101,0x40101,0x10038801,0x10038c01,0x1a250527400e1,0x68927400e1,0x1a368927400e1,0x68d27400e1,0x69127400e1,0x6a527400e1,0x6ad27400e1,0x127400e1,0x49d0030401,0x49d0030801,0x1a35992740161,0x1a45992740161,0x1a75992740161,0x5992740161,0x18a5992740001,0x5992740001,0x1a36192740181,0x1a46192740181,0x1a96192740181,0x6192740181,0x1865992740001].getD (i-1329) 0
private def b111 (i : Nat) : Nat := [0x1865a52740001,0x6192740001,0x12740001,0x6916740161,0x6956740161,0x6a56740161,0x16740161,0x59d4140001,0x1ab59d45400a1,0x59d45400a1,0x1a459d4540001,0x59d4540001,0x6296740001,0x16740001,0x6918740001,0x6958740001,0x69d8740001,0x6a58740001,0x6ad8740001,0x18740001,0x1a740001,0x40001,0x10020000,0x10028000,0x12040002].getD (i-1354) 0
private def b109 (i : Nat) : Nat := if i < 1354 then b110 i else b111 i
private def b105 (i : Nat) : Nat := if i < 1329 then b106 i else b109 i
private def b97 (i : Nat) : Nat := if i < 1280 then b98 i else b105 i
private def b115 (i : Nat) : Nat := [0x4810028400,0x4810030400,0x5852040008,0x1875852040000,0x5852040000,0x6052040008,0x1814810038c00,0x18159d2040000,0x6052040000,0x12040000,0x16040168,0x5810038c0b,0x581274000b,0x61d604000b,0x69d604000b,0x1604000b,0x5814240004,0x1605090038c00,0x1a35814240000,0x5814240000,0x5814640000,0x1a7629604000a,0x629604000a,0x18a5812740000].getD (i-1379) 0
private def b116 (i : Nat) : Nat := [0x6296040000,0x16040000,0x18040008,0x6010038800,0x6010038c00,0x6012740000,0x6016740000,0x69d8040000,0x18040000,0x1a040000,0x40000,0x1a148001,0x1a348001,0x6912028481,0x6912039481,0x6916548081,0x695a448081,0x1a448081,0x6912018401,0x6912028c01,0x6912038c01,0x6916348001,0x691a348001,0x1a448001,0x1a548001].getD (i-1403) 0
private def b114 (i : Nat) : Nat := if i < 1403 then b115 i else b116 i
private def b118 (i : Nat) : Nat := [0x1a748001,0x1a848001,0x1ab48001,0x48001,0x12010000,0x12020000,0x12028000,0x12030000,0x12040000,0x14048002,0x5012018400,0x5012030400,0x5012038400,0x6054048189,0x181501204180c,0x1a8605404800c,0x605404800c,0x18158d4048005,0x18158d4048000,0x1ab6054048000,0x6054048000,0x6854048000,0x14048000,0x681804800c].getD (i-1428) 0
private def b119 (i : Nat) : Nat := [0x68d804800c,0x691804800c,0x69d804800c,0x6a1804800c,0x1804800c,0x1a06016248000,0x1a46016248000,0x1a76016248000,0x1ab6016248000,0x6016248000,0x6016348000,0x6016648000,0x6016748000,0x6ad8048000,0x18048000,0x1a048000,0x48000,0x1a150141,0x1a250141,0x1a450141,0x1a550141,0x1a750141,0x1a850141,0x1ab50141,0x50141].getD (i-1452) 0
private def b117 (i : Nat) : Nat := if i < 1452 then b118 i else b119 i
private def b113 (i : Nat) : Nat := if i < 1428 then b114 i else b117 i
private def b122 (i : Nat) : Nat := [0x14048c01,0x14049001,0x14049c01,0x6856950121,0x6916950121,0x69d6950121,0x6ad6950121,0x16950121,0x5a54040801,0x5a54041801,0x6a16950001,0x16950001,0x1a950001,0x50001,0x14010000,0x14028000,0x14030000,0x14048000,0x16050002,0x5814018400,0x5814038400,0x6856050000,0x16050000,0x1a050000].getD (i-1477) 0
private def b123 (i : Nat) : Nat := [0x50000,0x1a158161,0x1a258161,0x1a358161,0x1a558161,0x1a758161,0x1a858161,0x1a958161,0x58161,0x16050801,0x16051001,0x16051801,0x16052001,0x6858a58141,0x6898a58141,0x69d8a58141,0x6a18a58141,0x18a58141,0x6296048401,0x6296049401,0x6296049c01,0x18a58001,0x58001,0x16010000,0x16020000].getD (i-1501) 0
private def b121 (i : Nat) : Nat := if i < 1501 then b122 i else b123 i
private def b125 (i : Nat) : Nat := [0x16030000,0x16040000,0x16050000,0x18058002,0x6016018400,0x6016028400,0x6016048400,0x18058000,0x58000,0x1a260181,0x1a360181,0x1a460181,0x1a760181,0x1a860181,0x1a960181,0x60181,0x18058801,0x18058c01,0x18059801,0x18059c01,0x1805a401,0x1ab60001,0x60001,0x18010000,0x18020000].getD (i-1526) 0
private def b126 (i : Nat) : Nat := [0x18028000,0x18040000,0x18048000,0x18058000,0x1a060000,0x60000,0x1a018401,0x1a028401,0x1a030401,0x1a038401,0x1a048401,0x1a050401,0x1a058401,0x1a168001,0x68001,0x1a010000,0x1a020000,0x1a028000,0x1a030000,0x1a040000,0x1a048000,0x1a050000,0x1a060000,0x68000,0x0].getD (i-1551) 0
private def b124 (i : Nat) : Nat := if i < 1551 then b125 i else b126 i
private def b120 (i : Nat) : Nat := if i < 1526 then b121 i else b124 i
private def b112 (i : Nat) : Nat := if i < 1477 then b113 i else b120 i
private def b96 (i : Nat) : Nat := if i < 1379 then b97 i else b112 i
private def b64 (i : Nat) : Nat := if i < 1182 then b65 i else b96 i
private def b0 (i : Nat) : Nat := if i < 788 then b1 i else b64 i
private def m6 (i : Nat) : Nat := [0xe,0x1004c,0x92,0xd4,0x10112,0x10010150,0x4009,0xd4,0x194,0x4008010112,0x6011,0x10194,0x7001,0x8005,0x900f,0x4008010298,0x40080080200102da,0x310,0x10354,0x92,0xd4,0x10112,0x10010150,0x4025].getD (i-0) 0
private def m7 (i : Nat) : Nat := [0x402b,0xd4,0x194,0x2004008010112,0x6025,0x6035,0x8010194,0x8027,0x9033,0x8010298,0x400a00c0180102da,0x38e,0x3ce,0x80102da,0x410,0x1044e,0x10010496,0x4d2,0x10510,0x556,0x10590,0x1001038e,0x180280105c6,0xb05b,0x1004c].getD (i-24) 0
private def m5 (i : Nat) : Nat := if i < 24 then m6 i else m7 i
private def m9 (i : Nat) : Nat := [0xb061,0x10606,0x654,0x694,0xa061,0xa065,0x8010298,0x20020040180102da,0x606,0x6c6,0x298,0x40080102da,0x718,0x10746,0x1001078e,0x606,0x7cc,0x806,0x40080102da,0x2da,0x84c,0x10886,0x40100108d6,0x90e].getD (i-49) 0
private def m10 (i : Nat) : Nat := [0x1094c,0x10806,0xe020018010990,0x9d6,0xa16,0x1f097,0xa46,0x10a8e,0x298,0x10020080080102da,0xb097,0x9d6,0xacc,0x298,0x40080102da,0x2c095,0x8010b50,0xb8c,0x10bc6,0x102da,0x2018018010c12,0x606,0x5097,0x40bb,0x40080102da].getD (i-73) 0
private def m8 (i : Nat) : Nat := if i < 73 then m9 i else m10 i
private def m4 (i : Nat) : Nat := if i < 49 then m5 i else m8 i
private def m13 (i : Nat) : Nat := [0x606,0xc46,0x80102da,0x40bb,0x8010c90,0xcd2,0x10d0c,0x2da,0x8010c46,0x14020010d56,0xd94,0x10dce,0xe12,0xe52,0xe8e,0x8010ed8,0x4018010acc,0xa16,0xf12,0x10f50,0x10010acc,0x3e05b,0x10008010606,0xf01d024038068010fc8].getD (i-98) 0
private def m14 (i : Nat) : Nat := [0x100e,0x11048,0x420e7,0x10d4,0x1110e,0x10011146,0x50f7,0x92,0xd4,0x10112,0x4010010150,0x4107,0xd4,0x194,0x4008010112,0x60ff,0x610f,0x8010194,0xa0f7,0xa0ff,0x8103,0x910d,0x2004008010298,0x200500800c0280102da,0x92].getD (i-122) 0
private def m12 (i : Nat) : Nat := if i < 122 then m13 i else m14 i
private def m16 (i : Nat) : Nat := [0xd4,0x10112,0x10010150,0x4129,0xd4,0x194,0x4008010112,0x6131,0x10194,0x8125,0x912f,0x8010298,0x80080180102da,0x460f1,0x102da,0x47059,0x8011216,0x4905b,0x10008011288,0x1146,0x12c6,0xa14d,0x10298,0x40100102da,0x1306].getD (i-147) 0
private def m17 (i : Nat) : Nat := [0x298,0x80102da,0x1134e,0x138e,0x113c6,0x10010011410,0x1048,0x110e,0x102da,0x1448,0x1488,0xa167,0xa16d,0x8010298,0x20020040180102da,0xb163,0x1048,0x53097,0x298,0x40080102da,0x11510,0x1146,0x298,0x80102da,0x154e].getD (i-172) 0
private def m15 (i : Nat) : Nat := if i < 172 then m16 i else m17 i
private def m11 (i : Nat) : Nat := if i < 147 then m12 i else m15 i
private def m3 (i : Nat) : Nat := if i < 98 then m4 i else m11 i
private def m21 (i : Nat) : Nat := [0x8011590,0x15d0,0x11616,0x100a014010011652,0x1698,0x5191,0x16ce,0x40080102da,0xb191,0x5c163,0x5191,0x8191,0x10298,0x40100102da,0x11752,0x4030011794,0x618f,0x117d2,0x600f1,0x1858,0x11896,0x4010011448,0xa00c02e0300300118ca,0x1914].getD (i-197) 0
private def m22 (i : Nat) : Nat := [0x1194a,0x1998,0x107cc,0x2da,0x119cc,0xa1c3,0x10298,0x40080100102da,0x7cc,0x680bb,0x1a4a,0x194,0x6a0b3,0x10298,0x10020040100102da,0x6a0b3,0x11ad6,0x680bb,0x8011b0e,0x11b4a,0x1b8c,0x298,0x80102da,0x6f0eb,0x8011c0a].getD (i-221) 0
private def m20 (i : Nat) : Nat := if i < 221 then m21 i else m22 i
private def m24 (i : Nat) : Nat := [0x14028011c48,0x721a9,0xb1e1,0x11cc6,0x194,0x741a7,0xa1f3,0x8010298,0x40040180102da,0x11b4a,0x1d46,0x1d86,0x298,0x40080102da,0x65201,0x1dc6,0x1d86,0x40080102da,0x1e0a,0x11e48,0x10011e96,0xb1ed,0x11dc6,0x11eca].getD (i-246) 0
private def m25 (i : Nat) : Nat := [0x1c018011f0e,0x7cc,0x1a4a,0x80102da,0x1cc6,0x1f46,0x80102da,0x11f8a,0x1fd4,0x1200a,0x10010012056,0x2088,0xb1ed,0x8011cc6,0x831b5,0x8011a4a,0x900901e028028012110,0x1f23d,0x2158,0x298,0x8012196,0x87179,0x2206,0x10112,0x10010150].getD (i-270) 0
private def m23 (i : Nat) : Nat := if i < 270 then m24 i else m25 i
private def m19 (i : Nat) : Nat := if i < 246 then m20 i else m23 i
private def m28 (i : Nat) : Nat := [0x1224a,0x2801228c,0x8b1ed,0x2da,0x298,0x4008012316,0x2348,0x112,0x8012316,0x1238c,0x2c23b,0x23ca,0x12406,0xb251,0x400200800801244e,0xb26b,0x102da,0x248a,0x124c6,0x10012516,0xb251,0xb26b,0x80102da,0xa251].getD (i-295) 0
private def m29 (i : Nat) : Nat := [0xa26b,0x4008010298,0x901a0140300102da,0x411b7,0x5251,0x2c251,0x2558,0x8010112,0x2da,0x12598,0x200c0100102da,0x411b7,0x25c6,0x98163,0x991b7,0x10298,0x20040100102da,0x9a1a5,0x126cc,0x1001270a,0x411b7,0x5251,0x991b7,0x8251,0x8010298].getD (i-319) 0
private def m27 (i : Nat) : Nat := if i < 319 then m28 i else m29 i
private def m31 (i : Nat) : Nat := [0x40180102da,0x9d26b,0x8012792,0x5251,0x5251,0x102da,0x100102da,0x2da,0x2c251,0x80127d0,0x18012812,0x12020040012854,0x410f3,0x651b7,0x523d,0x426b,0x62c7,0x10020040080102da,0x426b,0xa214b,0x80102da,0x651b7,0xa214b,0x80102da,0x128ce].getD (i-344) 0
private def m32 (i : Nat) : Nat := [0xa40ed,0x10008012948,0x651b7,0x62c7,0x2988,0x40080102da,0x29c6,0x102da,0x62c7,0x8012a12,0x4267,0x10008012a50,0x410f3,0x651b7,0x523d,0x426b,0x20040080102da,0x523d,0x2988,0x129c6,0x100102da,0x20012a94,0xab04d,0x129c6,0x2b12].getD (i-369) 0
private def m30 (i : Nat) : Nat := if i < 369 then m31 i else m32 i
private def m26 (i : Nat) : Nat := if i < 344 then m27 i else m30 i
private def m18 (i : Nat) : Nat := if i < 295 then m19 i else m26 i
private def m2 (i : Nat) : Nat := if i < 197 then m3 i else m18 i
private def m37 (i : Nat) : Nat := [0x8012b4c,0x2988,0x12b8a,0xb2e5,0x80129c6,0x2bce,0x12b4c,0x2bce,0x129c6,0x10012988,0x10028012c14,0x9014028070012c56,0x650f1,0x102da,0xa327,0x12c96,0x2cc8,0x12d16,0x8010012d54,0x2d90,0x12dce,0x2e18,0x8012e4a,0xba23b].getD (i-394) 0
private def m38 (i : Nat) : Nat := [0xbb0f1,0x4008012f06,0x2c96,0x650f1,0x8012cc8,0xbd327,0xbb0f1,0x12f06,0x2cc8,0x12f06,0x10012f92,0x4028012fca,0x2c96,0x2e18,0x8013012,0x3050,0x12cc8,0xbd309,0x8012f06,0x2f06,0x12fca,0x650f1,0x8012cc8,0x1002001308e,0x650dd].getD (i-418) 0
private def m36 (i : Nat) : Nat := if i < 418 then m37 i else m38 i
private def m40 (i : Nat) : Nat := [0x12cc8,0x12e18,0x2d90,0x130ce,0xc415f,0x8008012fca,0xc5163,0xc6095,0x4008012f06,0x70140300500131cc,0x188218230440c8178013202,0xc90f3,0x3286,0x32c6,0x330e,0xb393,0x13350,0x20040100102da,0x338e,0x330e,0xb39d,0x13350,0x40100102da,0x133c6].getD (i-443) 0
private def m41 (i : Nat) : Nat := [0x340c,0x344e,0x80102da,0x13486,0x180200134c8,0x350e,0x298,0x80102da,0x298,0x102da,0x13550,0x358e,0x135cc,0xc010013612,0x13646,0x3286,0x32c6,0x330e,0x40080102da,0x3686,0x8012812,0x338e,0x330e,0x80102da,0x12812].getD (i-467) 0
private def m39 (i : Nat) : Nat := if i < 467 then m40 i else m41 i
private def m35 (i : Nat) : Nat := if i < 443 then m36 i else m39 i
private def m44 (i : Nat) : Nat := [0x133c6,0x280134c8,0x28060012854,0x2da,0x63dd,0x2b12,0x136d0,0x129c6,0x40180102da,0x2da,0x63dd,0xdc329,0x102da,0x40100102da,0x133c6,0x2da,0x13756,0x3790,0x137ce,0x3812,0x1384e,0x1001388c,0x38d2,0x13910].getD (i-492) 0
private def m45 (i : Nat) : Nat := [0x1388c,0x18013946,0xc0080480134c8,0xe626b,0x39cc,0x13a12,0x10013a50,0x39cc,0xa40d,0x12c96,0x13a90,0x4018013ace,0x3a12,0x13b10,0x3b54,0x13b92,0x2c96,0x13bd2,0x10013a50,0x280139cc,0x134c8,0x48012f06,0x50060098013202,0xc91b7,0x2cc8].getD (i-516) 0
private def m43 (i : Nat) : Nat := if i < 516 then m44 i else m45 i
private def m47 (i : Nat) : Nat := [0x1914,0x3c06,0xa439,0x10298,0x20040100102da,0xf1435,0xf2435,0x80102da,0x3cc8,0xc008012110,0x3d14,0x13d50,0xf6407,0x13dc6,0x13e08,0x8018013e4a,0x2cc8,0x5459,0x80102da,0x2da,0xdc329,0x102da,0x4010012c56,0xb435,0xfa147].getD (i-541) 0
private def m48 (i : Nat) : Nat := [0x13ec8,0x4010013e4a,0xfc05b,0xb42d,0x13e4a,0x3e4a,0xfd459,0x4004008012f06,0xfe435,0x3f8e,0x13e4a,0xff40b,0x2008008012cc8,0x2202c058013202,0xc923d,0xc9459,0xca435,0x298,0x80102da,0xca435,0x4008,0x298,0x40080102da,0x1404e,0x14086].getD (i-566) 0
private def m46 (i : Nat) : Nat := if i < 566 then m47 i else m48 i
private def m42 (i : Nat) : Nat := if i < 541 then m43 i else m46 i
private def m34 (i : Nat) : Nat := if i < 492 then m35 i else m42 i
private def m52 (i : Nat) : Nat := [0x2da,0x18008013550,0xff487,0x103487,0x64a1,0x40080102da,0x202c020013202,0xc9283,0x104487,0x105431,0x106435,0x40080102da,0x104485,0x10008013202,0xc92c7,0xc93dd,0xc94a1,0x104433,0x2004008013202,0xc932b,0xc940d,0xc946f,0xc94a9,0xc94b5].getD (i-591) 0
private def m53 (i : Nat) : Nat := [0x1002004008013202,0xc9389,0xc9433,0xc9485,0xca485,0xca433,0x10020040080141c2,0xaa0a40900700a0180300102c0,0x1084dd,0x424e,0x14290,0x42d2,0x107cc,0x801001430a,0x10d4e9,0x1f4e7,0x10e4e7,0x42d2,0xb4f1,0x13114,0x20040100107cc,0x10f4dd,0x1104dd,0x10112,0x10010150].getD (i-615) 0
private def m51 (i : Nat) : Nat := if i < 615 then m52 i else m53 i
private def m55 (i : Nat) : Nat := [0x834f5,0x44fd,0x1104dd,0x64e9,0x1114e9,0x8010194,0x2004018010112,0x64e9,0x1114e9,0x1124f1,0x650b,0x2004008010194,0xdc4dd,0x40300400e0140080102da,0x10c4e9,0x1134e7,0x42d2,0x3114,0x40080107cc,0x10f4dd,0x1104dd,0x10112,0x10010150,0x83523].getD (i-640) 0
private def m56 (i : Nat) : Nat := [0x452b,0x1104dd,0x1144e1,0x10194,0x2004010010112,0x1144e3,0x112521,0x6537,0x4008010194,0xdc4dd,0x200400c0100080102da,0x4558,0x4582,0x145d8,0x100102da,0x460e,0x102da,0x14652,0x18014694,0x11b417,0x6555,0xdc4dd,0x40080102da,0x11b41f,0x10010008014704].getD (i-664) 0
private def m54 (i : Nat) : Nat := if i < 664 then m55 i else m56 i
private def m50 (i : Nat) : Nat := if i < 640 then m51 i else m54 i
private def m59 (i : Nat) : Nat := [0x4744,0x4784,0x47c4,0x6563,0x6567,0x8010194,0xdc4dd,0x100200c0080102da,0x4784,0x7cc,0x147c4,0x480c,0x1104dd,0x121561,0x10194,0x10010112,0xb57f,0x102da,0x657f,0x8010194,0xdc4dd,0x10010080100080102da,0x4744,0x4882].getD (i-689) 0
private def m60 (i : Nat) : Nat := [0x194,0xdc4dd,0x20040080102da,0x4882,0x102da,0x148d6,0x1801490c,0x4958,0x126561,0x149d8,0x14a0c,0x180102da,0xdc4dd,0x102da,0x14a44,0x2da,0x14a92,0xc010014ad4,0x4784,0x7cc,0x147c4,0x12c4dd,0x65b5,0xdc4dd,0x20020040080102da].getD (i-713) 0
private def m58 (i : Nat) : Nat := if i < 713 then m59 i else m60 i
private def m62 (i : Nat) : Nat := [0x4b42,0x14b8a,0xb579,0x14b42,0x10014bc4,0x700901601c028014c0e,0x4c4a,0x4c8c,0x8014cc2,0x4d02,0x14d4c,0xb5d9,0xdc4dd,0x80102da,0xdc4dd,0x400c0080102da,0xb5cf,0x1364dd,0x4c4a,0x1374dd,0x80102da,0x2da,0xdc4dd,0x4008014dd6,0x4e0c].getD (i-738) 0
private def m63 (i : Nat) : Nat := [0x14e44,0x4e8a,0x14e44,0x10014ec2,0x1002018028014f10,0x430a,0x14744,0x1f5cf,0x4f42,0x14f8e,0xb5cf,0xb609,0x8014fd0,0x20080180102da,0x4f8e,0x15004,0xdc4dd,0x80102da,0x4744,0x1f5cf,0x14161b,0xdc4dd,0x20040080102da,0x5082,0x2da].getD (i-763) 0
private def m61 (i : Nat) : Nat := if i < 763 then m62 i else m63 i
private def m57 (i : Nat) : Nat := if i < 738 then m58 i else m61 i
private def m49 (i : Nat) : Nat := if i < 689 then m50 i else m57 i
private def m33 (i : Nat) : Nat := if i < 591 then m34 i else m49 i
private def m1 (i : Nat) : Nat := if i < 394 then m2 i else m33 i
private def m69 (i : Nat) : Nat := [0x40080150ce,0x144561,0x10112,0x102da,0x8020018015154,0x10c51b,0x14744,0x1464dd,0x55ff,0x6631,0xdc4dd,0x10020040080102da,0xdc4dd,0x151d6,0x1484dd,0x1494dd,0x4008015292,0x52d0,0x14784,0x14d4c,0x14c64f,0x534a,0x1538c,0x10014784].getD (i-788) 0
private def m70 (i : Nat) : Nat := [0x14c649,0x14784,0x6010010014d02,0x8c1b81803201c0780153c6,0x150561,0x10d555,0x15149f,0x80153c6,0x10d55d,0x15249f,0x153431,0x40080153c6,0x154433,0x6010008015542,0x10d5cf,0x194,0xdc4dd,0x80102da,0x194,0xdc4dd,0x80102da,0x1558c,0x1574dd,0x102da,0xdc4dd].getD (i-812) 0
private def m68 (i : Nat) : Nat := if i < 812 then m69 i else m70 i
private def m72 (i : Nat) : Nat := [0x80155d6,0x560c,0x1564a,0x15682,0x80100180156ce,0x570c,0x14c4a,0x15742,0x18015784,0x57d8,0x56ce,0x1534a,0x56ce,0x8008014d02,0x5812,0x156ce,0x14d02,0x18014d4c,0x4c0480153c6,0x10d5ff,0x10d69b,0x2da,0x430a,0x80102da].getD (i-837) 0
private def m73 (i : Nat) : Nat := [0x50ce,0x8015154,0x10d6af,0x8013550,0x40380153c6,0x10d611,0x10d673,0x10d6c3,0x1464dd,0x102da,0x10d6c3,0x15852,0x10020080100153c6,0x10d619,0x4d02,0x14d4c,0x1534a,0x180153c6,0x10d629,0x10d6c3,0x2da,0x40080153c6,0x162673,0x102da,0xa0100100158d4].getD (i-861) 0
private def m71 (i : Nat) : Nat := if i < 861 then m72 i else m73 i
private def m67 (i : Nat) : Nat := if i < 837 then m68 i else m71 i
private def m76 (i : Nat) : Nat := [0x10d63f,0x16466f,0x10d6eb,0x594c,0x1534a,0x14c6a9,0x166673,0x40080159c4,0x168673,0x8014d02,0x20040380153c6,0x16965d,0x1696ff,0x1696eb,0x1696ad,0x16a433,0x10020040080141c2,0x280f00a02802c0300102c0,0x16b70f,0x16c4dd,0x112,0x102da,0x40100139cc,0x16d70f].getD (i-886) 0
private def m77 (i : Nat) : Nat := [0x32c6,0xb719,0x4008015b82,0x16f4dd,0x16f70f,0x17070f,0x15b82,0x2004010015c4c,0x172719,0x572b,0x10f4dd,0x1104dd,0x10112,0x4010010150,0x4719,0x173719,0x4735,0x1104dd,0xdc70f,0x1002004008010112,0xdc70f,0xdc4dd,0x240080500c0040080102da,0x1724dd,0xdc4dd].getD (i-910) 0
private def m75 (i : Nat) : Nat := if i < 910 then m76 i else m77 i
private def m79 (i : Nat) : Nat := [0x102da,0x17474f,0x10f4dd,0x1104dd,0x10112,0x10010150,0x4757,0x1104dd,0xdc70f,0x4008010112,0xdc70f,0xdc4dd,0x8040080040080102da,0x1744dd,0x5b82,0x1754dd,0x5d94,0x1774dd,0xdc4dd,0x10020040080102da,0x17870f,0x1794dd,0x80102da,0xdc4dd,0x8015e96].getD (i-935) 0
private def m80 (i : Nat) : Nat := [0x1794dd,0x14008015ed0,0x1754dd,0x5783,0x80102da,0x17c70f,0xdc4dd,0x4008015f56,0x1754dd,0x101a0180080133c6,0x5f94,0x139cc,0x5b82,0x132c6,0x5fc4,0xdc70f,0xdc4dd,0x20020040080102da,0x18058d,0x18170f,0x18270f,0x80160c2,0x32c6,0x14744,0x32c6].getD (i-960) 0
private def m78 (i : Nat) : Nat := if i < 960 then m79 i else m80 i
private def m74 (i : Nat) : Nat := if i < 935 then m75 i else m78 i
private def m66 (i : Nat) : Nat := if i < 886 then m67 i else m74 i
private def m84 (i : Nat) : Nat := [0x6102,0xdc70f,0xdc4dd,0x10020040080102da,0x1614c,0x5fc4,0x1864dd,0x80102da,0x18770f,0x102da,0xdc4dd,0x8008016196,0x180573,0x6206,0x16244,0x10016282,0x80301001c0200162ce,0x18c70f,0x16354,0x18e70f,0x63c2,0x8016404,0x1914dd,0x19270f].getD (i-985) 0
private def m85 (i : Nat) : Nat := [0x3946,0xb7d7,0x20040080164c2,0xb7e7,0x102da,0xdc4dd,0x300a0080080102da,0x6506,0x102da,0x16554,0x16582,0xb7d3,0x1974dd,0x4744,0x388c,0xdc70f,0xdc4dd,0x20040080102da,0xe7749,0x19870f,0xdc70f,0xdc4dd,0x20040080102da,0x16644,0x10f4dd].getD (i-1009) 0
private def m83 (i : Nat) : Nat := if i < 1009 then m84 i else m85 i
private def m87 (i : Nat) : Nat := [0x1800801668e,0x17870f,0x19b4dd,0x80102da,0x2da,0xdc4dd,0x40080166d6,0x19c4dd,0x19d5f7,0x19e70f,0x67cc,0x16506,0x39cc,0x16506,0x1002008010016802,0x100080101a018040016850,0x1a270f,0x15b82,0xb793,0x1a34dd,0x6902,0x40080154cc,0xd870f,0x6942].getD (i-1034) 0
private def m88 (i : Nat) : Nat := [0x1a670f,0x801350e,0xdc4dd,0x400200c0080102da,0x5c4c,0x132c6,0xd870f,0x69c6,0x16a04,0x1350e,0xdc70f,0xdc4dd,0x10060040080102da,0xb833,0x1a94dd,0xdc70f,0x9002004008013612,0x16b70f,0x139cc,0xdd70f,0xdd4dd,0x5833,0x4865,0x10020040080102da,0xdd70f].getD (i-1058) 0
private def m86 (i : Nat) : Nat := if i < 1058 then m87 i else m88 i
private def m82 (i : Nat) : Nat := if i < 1034 then m83 i else m86 i
private def m91 (i : Nat) : Nat := [0xdd4dd,0x4865,0xdc4dd,0x20040080102da,0xb87d,0x1aa70f,0x8016ac2,0x1ac865,0xdd4dd,0x4865,0xdc4dd,0x20040080102da,0x6b42,0x1ae70f,0x5833,0x2004008016bce,0x1ae70f,0xdc4dd,0x2803012004008013756,0x1914dd,0x19264f,0x6c14,0x13946,0x38d2].getD (i-1083) 0
private def m92 (i : Nat) : Nat := [0x13946,0x1b14dd,0x1b270f,0x57cf,0x40080137ce,0x6cd0,0x1388c,0x6d10,0x137ce,0x18770f,0x1b54dd,0x2004004008013946,0x1b570f,0x80200402c0080164c2,0x20901003003206c0980134c8,0xb435,0xb673,0x1b6793,0x1b64dd,0x172783,0xdc4dd,0x102da,0x1a04dd,0x8016850,0x1b0457].getD (i-1107) 0
private def m90 (i : Nat) : Nat := if i < 1107 then m91 i else m92 i
private def m94 (i : Nat) : Nat := [0x100080134c8,0x172789,0x1724dd,0x1934dd,0x40080134c8,0x1b770f,0xdc4dd,0x4008016e16,0x1b9485,0x100e01c008016e82,0x1727d3,0xb70f,0x1bb69b,0x1bc6ad,0x20040080134c8,0x172833,0xb70f,0x1724dd,0x1bd8d9,0x1be69b,0x6fc4,0x1c0901,0xdc4dd,0x40080102da,0x1c14dd].getD (i-1132) 0
private def m95 (i : Nat) : Nat := [0xb4dd,0x17084,0x4010013550,0x1c34dd,0x1c470f,0x17144,0x17182,0x40180171c6,0x720e,0x1c9865,0x80102da,0x1c170f,0x1ca70f,0x172c6,0x17084,0x4018013550,0x4008010020340400134c8,0x172865,0x1724dd,0x172919,0x64c2,0x1cc70f,0x8017346,0x1ce8b7,0x17346].getD (i-1157) 0
private def m93 (i : Nat) : Nat := if i < 1157 then m94 i else m95 i
private def m89 (i : Nat) : Nat := if i < 1132 then m90 i else m93 i
private def m81 (i : Nat) : Nat := if i < 1083 then m82 i else m89 i
private def m65 (i : Nat) : Nat := if i < 985 then m66 i else m81 i
private def m100 (i : Nat) : Nat := [0x10015fc4,0x20040300134c8,0x17289b,0xb70f,0x1724dd,0x1bd8e7,0x172929,0x388c,0x173c6,0x17291b,0x1d070f,0x40080138d2,0x17870f,0x1d1917,0x4008017490,0x8010020040400134c8,0xd08c1,0x1d34dd,0x1d370f,0xd0959,0xd093d,0x1d46ad,0x16a485,0x4008010020040080141c2].getD (i-1182) 0
private def m101 (i : Nat) : Nat := [0x10020480281b0140380400102c0,0x16b4dd,0x16b96d,0x3f8e,0x17554,0x4010014744,0x32c6,0xdc4dd,0x80102da,0x1d697d,0x1d6977,0x5979,0x1d7979,0x10f4dd,0xdc96d,0x2004008010150,0xdc96d,0xdc70f,0xdc4dd,0x6004008050020040080102da,0x1d64dd,0x7614,0x1d970f,0x1768e,0x1d070f].getD (i-1206) 0
private def m99 (i : Nat) : Nat := if i < 1206 then m100 i else m101 i
private def m103 (i : Nat) : Nat := [0xf596d,0xdc4dd,0x20020040080102da,0x1db96d,0x7716,0x7756,0xdc70f,0xdc4dd,0x20040080102da,0x1de96d,0x80177ce,0xdc96d,0x201c008013d50,0x1048,0x1d096d,0x1e070f,0x1e14dd,0x17888,0xdc4dd,0x10020080080102da,0x1e385d,0xb9b7,0x1e44dd,0x1d096d].getD (i-1231) 0
private def m104 (i : Nat) : Nat := [0xdc4dd,0x80102da,0xdc4dd,0x102da,0x17944,0x18017990,0xdc70f,0x80100201c008017812,0x1e796d,0x1e770f,0x59dd,0xdc96d,0x20040080102da,0x1e796d,0xdc96d,0xdc4dd,0x40080102da,0xb9dd,0x1e84dd,0x80040080179d4,0x1e94dd,0x1ea96d,0x17ac2,0x10013e08,0x1ec96d].getD (i-1255) 0
private def m102 (i : Nat) : Nat := if i < 1255 then m103 i else m104 i
private def m98 (i : Nat) : Nat := if i < 1231 then m99 i else m102 i
private def m107 (i : Nat) : Nat := [0xb9dd,0x4008017b54,0x811026030038013e4a,0xb487,0xb8eb,0x1d69b7,0xb96d,0x1d64dd,0x10796d,0x1e796d,0x1e770f,0x40080102da,0x1c196d,0x8013550,0x1ee3c3,0x80179d4,0x2004040013e4a,0x1d69dd,0xb96d,0x1d64dd,0x1ef93d,0x2004008013e4a,0x1d69f5,0x1d64dd].getD (i-1280) 0
private def m108 (i : Nat) : Nat := [0x1d6a1f,0x1f096d,0xcb96d,0x8017c44,0x1f296d,0x163699,0x4008017ac2,0x2004030013e4a,0x1f3a03,0x1d34dd,0x1d396d,0x1f4a3f,0x1f593d,0x10020040080141c2,0x40080c00a0280300102c0,0x1d9a4d,0x1048,0x80132c6,0x17596d,0x1f64dd,0x15812,0x10011048,0x1f7a5b,0x1f7a53,0xdc70f].getD (i-1304) 0
private def m106 (i : Nat) : Nat := if i < 1304 then m107 i else m108 i
private def m110 (i : Nat) : Nat := [0xdc4dd,0x20010020040080102da,0x1f796d,0x1f770f,0x1f870f,0x17e54,0xba6d,0x17e84,0x1fba6d,0xdc70f,0xdc4dd,0x20020040080102da,0x1fb96d,0x1fb70f,0x1fca4d,0x1fc96d,0xdca4d,0x40080102da,0x1fd4dd,0x8017f14,0x1fe96d,0x1fe70f,0xdc70f,0x40080102da,0xba89].getD (i-1329) 0
private def m111 (i : Nat) : Nat := [0x1ff4dd,0x4008017f96,0x100201803801558c,0x200a4d,0x20096d,0xdc70f,0x40080102da,0x201619,0xdc4dd,0x102da,0x1d096d,0x8018088,0x2da,0x2010008018014,0x15796d,0x15770f,0xdca4d,0xdc70f,0xdc4dd,0x10020040080102da,0xdca4d,0x4008180160180080156ce,0xb6af,0xb8f5,0x203a99].getD (i-1354) 0
private def m109 (i : Nat) : Nat := if i < 1354 then m110 i else m111 i
private def m105 (i : Nat) : Nat := if i < 1329 then m106 i else m109 i
private def m97 (i : Nat) : Nat := if i < 1280 then m98 i else m105 i
private def m115 (i : Nat) : Nat := [0x20370f,0x20396d,0x1f7a89,0x20496d,0x80156ce,0x1f7a97,0x1f770f,0x1c1acf,0x40080156ce,0x100200c020018142,0x1f7aa1,0x1f770f,0x1f7ad9,0x20470f,0xdca4d,0x10020040080156ce,0x206aab,0x1f770f,0x41a4d,0x40080181c6,0x2086dd,0xdca4d,0x102da,0x1f7ad9].getD (i-1379) 0
private def m116 (i : Nat) : Nat := [0x8018252,0x80040200158d4,0x1f7abb,0x1f796d,0x1f770f,0x20aad7,0x20b70f,0x20c959,0x8010020040080156ce,0x107a4d,0x40080b02001c0080102c0,0x11da4d,0x41b0b,0x20d997,0x1d04dd,0x1d0a4d,0xdcb0b,0x200400801194a,0x20e4dd,0x46b0b,0x20fa4d,0x20ea4d,0x41b0b,0x801002004008018406,0xdcb0b].getD (i-1403) 0
private def m114 (i : Nat) : Nat := if i < 1403 then m115 i else m116 i
private def m118 (i : Nat) : Nat := [0xdca4d,0xdc96d,0xdc4dd,0x4058010020040080102da,0xb4ab,0xb6c3,0xb92b,0xba21,0xbad9,0x211b2f,0x2114dd,0x21196d,0x211a4d,0x1c1b2f,0x1c14dd,0x212403,0x4008013550,0x213b2f,0x18508,0xdc4dd,0x8008018556,0x216485,0x8010020200080185c2,0x1074dd].getD (i-1428) 0
private def m119 (i : Nat) : Nat := [0x4196d,0x65a4d,0xdca4d,0xdc96d,0x10020040080102da,0x1074dd,0x65a4d,0xdca4d,0xdc4dd,0x20040080102da,0x20bb0b,0x20b96d,0x20b70f,0xdc4dd,0x2801002004008015996,0x10796d,0x10020040080101c0400080102c0,0x11d96d,0xcba4d,0xdcb79,0xdcb0b,0xdca4d,0xdc96d,0xdc4dd,0x4008010020040080102da].getD (i-1452) 0
private def m117 (i : Nat) : Nat := if i < 1452 then m118 i else m119 i
private def m113 (i : Nat) : Nat := if i < 1428 then m114 i else m117 i
private def m122 (i : Nat) : Nat := [0x218a4d,0x21896d,0x2184dd,0x11d96d,0xdcb79,0xdca4d,0xdc4dd,0x20040080102da,0x219a4d,0x2194dd,0xdc96d,0x2004008018690,0xdc70f,0x8010020240080186d2,0xb4b9,0xb93f,0xba2b,0xbb55,0x21cba1,0x21c4dd,0x21ca4d,0x21d433,0x2004008018782,0x10770f].getD (i-1477) 0
private def m123 (i : Nat) : Nat := [0x4008010020140080102c0,0x11d70f,0xcb96d,0xdcbbb,0xdcb0b,0xdca4d,0xdc96d,0xdc70f,0x4008010020040080102da,0x208ae5,0x208a4d,0x2086d3,0x2084dd,0x11d70f,0xcb96d,0xdca4d,0xdc96d,0x20040080102da,0x21faf3,0x21f70f,0x21f4dd,0x2004008018252,0x8010020040480158d4,0xb4c3,0xb6eb].getD (i-1501) 0
private def m121 (i : Nat) : Nat := if i < 1501 then m122 i else m123 i
private def m125 (i : Nat) : Nat := [0xba3f,0xbaf9,0xbbb7,0x220be5,0x2204dd,0x2206e9,0x220af7,0x2004008018842,0x4008010020040280102c0,0xdcbfd,0xdcbbb,0xdcb79,0xdca4d,0xdc96d,0xdc70f,0x8010020040080102da,0x20bb61,0x20bb0b,0x20b96d,0x20b70f,0x20b4dd,0xdc4dd,0x400801002004008015996,0xb4cf,0xb701].getD (i-1526) 0
private def m126 (i : Nat) : Nat := [0xb95b,0xbb07,0xbb75,0xbbfb,0x1074dd,0x2004008010020040080102c0,0x1d34dd,0x1d370f,0x1d396d,0x1d3a4d,0x1f4a03,0x1f58c1,0x1d465d,0xdcc29,0x2004008010020040080141c2,0xb4db,0xb70d,0xb96b,0xba4b,0xbb0b,0xbb79,0xbbbb,0xbc29,0x1002004008010020040080102c0,0x8c92f0e017c1b8210420580900102c0].getD (i-1551) 0
private def m124 (i : Nat) : Nat := if i < 1551 then m125 i else m126 i
private def m120 (i : Nat) : Nat := if i < 1526 then m121 i else m124 i
private def m112 (i : Nat) : Nat := if i < 1477 then m113 i else m120 i
private def m96 (i : Nat) : Nat := if i < 1379 then m97 i else m112 i
private def m64 (i : Nat) : Nat := if i < 1182 then m65 i else m96 i
private def m0 (i : Nat) : Nat := if i < 788 then m1 i else m64 i
private def w4 (i : Nat) : Nat := [0xe64254b63462004a4,0xc74254b63462004a4,0x12852d8d398a418820,0x1495b1a8398a418820,0x12a5b1a8398a418820,0x10952d8d398a418820,0x14b63528398a418820,0xc74254b6b06428440,0x10952dac398a418820,0x12a5b588398a418820,0x18d5a928398a418820,0x1ac5a928398a418820,0x10952d8d28402190c7,0x14941cc4188012b58b,0xe84a96c68c4009486,0xe84a96c694c418820,0x10952dac18801290c7,0xe84a96d60c4009486,0x16a4a0e62142010d8d,0x12852d8d18801290c7,0x10952d8d18801290c7,0x16a4a0e62142010dac,0x1074a96c68c4009486,0x62004a431d0952d8d,0x646b16a4a0e628402,0x14b634a1008644a0e6,0x14b634e62840219128,0x644b58b520e628402,0x18b5212418801298ed,0x644a14b634e628402,0xe6284021912852d8d,0xc74254b634a418820,0x644a96c6a0e628402,0xc7431ab5248310025].getD (i-0) 0
private def w5 (i : Nat) : Nat := [0x644a96d620e628402,0x16a49062004a63a18d,0xe6284021912a5b1a8,0xc74358b5248310025,0x1073142010c8952d8d,0x16c68c400948a4a0e6,0x16a4a0e628402191ac,0x62004a63ad8d42544,0xe6284021914b63509,0xc74254b6348310025,0x10d62d49398a418820,0x109398a10086452d8d,0xc7425ac5a88310025,0x6452d8d4a0e628402,0x128398a10086452d8d,0x646356a4a0e628402,0x10952ce6284021918d,0x1283994b6b08310025,0xc74254b6b08310025,0x16a4a0e6284021918d,0x14941cc5080432358b,0xe64254b6348310025,0x1283994b6348310025,0x12a5b1073142010c8d,0xe84a98b3142010c8d,0x18b525073142010c8d,0x128398a1008646b16a,0x10952d8d20ce628402,0xc74254b6346428440,0x831002531d0952d8d,0xe84a96c68c40098a4,0x8531d0952d8d18820,0x10952d8d214c718820,0x14941d6c69062004c5].getD (i-34) 0
private def w3 (i : Nat) : Nat := if i < 34 then w4 i else w5 i
private def w7 (i : Nat) : Nat := [0xe84a96c69062004c5,0x62004c74254b63485,0x8d62d4941cc518820,0xe84a96d6106530440,0x16a4a0e6080432918d,0xe84a96c6906530440,0x851880131d0952d8d,0x642b58b5250730402,0x642a5ac5a90730402,0xe6080432152852d8d,0xe86b16a4948310026,0x642a54b6350730402,0x10730402190a952d8d,0x83100263a12a5b1a5,0x83100262a96c69d09,0x110c8d62d4531d28,0x1093982010c8552d8d,0xe830402190aa4ad8d,0x10730402190aa4ad8d,0x10730402190aa5b1a9,0x16c6a50730402190aa,0x1283982010c8552d8d,0x18d20c40098ab52507,0xe6080432156c6a12a,0x110c8d62ca63a149,0x12a41cc1008642ad8d,0x14941cc1008642ad8d,0x12a5b1a520c40098e8,0xad62d4941cc418820,0x18b5250730402190ad,0x16a4a0e608043215ac,0xa41880131d0952d8d,0x14b634831002941cc5,0xa63a12a5b1a418820].getD (i-68) 0
private def w8 (i : Nat) : Nat := [0x18d29062005283996a,0xc520c400a54b634e8,0x8531dac5a92818820,0xa63a1ac5a92100864,0x8531d8d5a92818820,0x16a484021a08531d8d,0xe6291031002952d8d,0xa63a0831002952d8d,0xc520c400a54b63507,0xe62b58b5106848440,0xa63a1210086452d8d,0x8531d031002952d8d,0xa63b58b5250418820,0x64298e86b16a48402,0xa63b1ab5250418820,0x620052a5b1a4298e8,0x64298e852d8d48402,0x64298ed62d4848402,0xa4188014a14b6b0e6,0x8531d8d5a90908043,0x16a4242010c8531d8d,0xa4188014a14b634e6,0xe6290620052852d8d,0x64298e86356a48402,0xa4188014a9663a18d,0x14b6b1073148310029,0xa63a18d5a92100864,0x16a48402190a63a18d,0x8531c620052a5b1a8,0xc74358b524a418820,0x107314831002952d8d,0x18d398a41880152d28,0x16c69cc520c400a928,0x16c69cc520d0950440].getD (i-102) 0
private def w6 (i : Nat) : Nat := if i < 102 then w7 i else w8 i
private def w2 (i : Nat) : Nat := if i < 68 then w3 i else w6 i
private def w11 (i : Nat) : Nat := [0x64298e86b16950402,0xa620c400a96c69d09,0xc520c400a96c69d09,0xe62906b6350950440,0x16c6a0e62906200549,0x8531d0d62d2a08043,0xc7290620054b63509,0xa4188015250d62ce6,0x64298eb6350950440,0xe6290620054b63509,0xa63a12d62d4100864,0x64298e84b58b50402,0x16c6a507314831002a,0x18b525a8398a418820,0x18d4a0e6290620056a,0x620056c6a12a214c7,0xa63a12d62d4418820,0x8531d0952dac18820,0x1ac584021914941ca6,0xc53a12a20c400ad8d,0xa63a12a20c400ad8d,0x12d62d48398a418820,0x12a41cc520c400ad8d,0x109398a4188015a98d,0x128398a4188015a98d,0x14941cc520c400ad8d,0x14941cc520d6d60440,0xe62910952c620058d,0x14941cc52358b18820,0x8531d0952c620058d,0x8531d0952dac08043,0x64298e84a96d60402,0x12a59d06290620058d,0x10952ce6290620058d].getD (i-136) 0
private def w12 (i : Nat) : Nat := [0x14b4a0e6290620058d,0xa431d0952d8d18820,0x128398a4188016356a,0xc74254b6b02010c85,0xa63a12a5b58100864,0xe6290620058d5a909,0x14941cc520c400b1ab,0x16a4a0e6290620058d,0x16a4a0e629062005ac,0x8531d0952d8d08043,0x16c52507314831002d,0x14941cc520c400b58b,0x10952ce629062005ac,0xe84a96c68402190c5,0x18b52507314831002d,0xa431d0952d8d08043,0xe6290684a96c68440,0x16a4a0e62906c68440,0x64298e84a96c68402,0x83298e84a96c68440,0x128398aa5b1a100864,0xa63a12a5b1a100864,0x128398a4188016b16a,0x1073148952d8d08043,0xe84a8c520c400b58b,0xe84a96629062005ac,0x14941ccb634a418820,0x14941cc520d6c68440,0xe84a9662906c68440,0xc74254b6342010c85,0x2010c8531d0952d8d,0x1ac5a928398a418801,0x64298e84a96c68041,0x64298e84a96c68820].getD (i-170) 0
private def w10 (i : Nat) : Nat := if i < 170 then w11 i else w12 i
private def w14 (i : Nat) : Nat := [0xe6290620056c6a12a,0x107314831002b6352a,0xe84a96c680a620c41,0x62080a431d0952d8d,0xc74254b6340520c41,0xe6280221918d4254b,0x620056a4a0e62918d,0x831040531d0952d8d,0xe6280221914b63509,0x107314831040952d8d,0xe84b58b51062080a6,0xc7425ac5a88310405,0x128398a00886452d8d,0x6452507314020ad8d,0x64298e8480415a98d,0x10952dac08043398a4,0x110c8531d0952d8d,0x16a4a0e6280221918d,0x1074a96c69062080a6,0xe84a96c69062080a6,0x12a5b1a41882029907,0xe64254b6348310405,0xc74254b6348310405,0x128398a0088646b16a,0x10952d8d20ce628041,0x62080a63a12a5b1a4,0x43214016b16a4a0c7,0xc74254b6342029062,0x12a41cc520c400b58b,0x10952d8d08043214c7,0x1074a96c68402190a6,0xe84a96c68402190a6,0x10952d8d08043398a4,0x14b4a0e629062005ac].getD (i-204) 0
private def w15 (i : Nat) : Nat := [0x12a5b1a100864298e8,0x12852d8d08043214c7,0x64298020a54b634e8,0xe6290620052a5b1a8,0x110c8531d0952dac,0x8531d0d62d4908043,0x14b6350730022190a9,0x10730022190a952d8d,0x10952d8d2906730022,0x642b58b5250730041,0x83104063a12a5b1a5,0xa41882031d0952d8d,0x1ac5a9283980110ca4,0x851882031d0952d8d,0xe84a96c6844031464,0x14941cc520d6c68402,0xe84a96c6840629062,0xa63a12a5b1a418801,0x8531d0a5b1a900443,0xe6290620812852d8d,0x64298e8524020ad8d,0x64298e86b16a48041,0x64298e84a96c68440,0x64298e84b58b50041,0x128398a41882052dac,0x22190a63a12a5b1a0,0x432002d62d4941cc5,0xe62a50a5b1a101062,0x1073152a5b1a101062,0x1283994b634a418820,0xa63a12a5b1a101062,0x1ac5a928398a400443,0xc74254b634a400443,0x110c8531dac5a928,0x110c8531d0d62d49].getD (i-238) 0
private def w13 (i : Nat) : Nat := if i < 238 then w14 i else w15 i
private def w9 (i : Nat) : Nat := if i < 204 then w10 i else w13 i
private def w1 (i : Nat) : Nat := if i < 136 then w2 i else w9 i
private def w19 (i : Nat) : Nat := [0x14b63528398a400443,0xc7425ac5a8a418820,0xad62d4941cc101062,0xa63a12d62d4101062,0x18d41cc51900112d49,0x2020ca63a12a5898d,0x18d4a0e628c800896a,0xe628c800896c6a12a,0x128398a3200225a98d,0x14941cc51900112d8d,0xc74254b63441010a3,0x410106531d0952d8d,0x43214c74254b63420,0x41010a63a12a5b1a3,0x41010684a96c694c7,0xc5200221a12a5b1a7,0x110c8531d096b16a,0x221a1ac5a92731480,0x16a49d03104042998d,0xc5200221a0e952d8d,0x18d40c41010a63ad49,0x10310404298eb6352a,0x18d4a0620808531d6a,0xc5200221a0eb6352a,0x41010684a8a63ad8d,0x12818820214c75a98d,0x14940c41010a63ad8d,0x16a4a0620808531d8d,0x221a12a5b1a731480,0xa63b58b5250310404,0x41010a63b58b52503,0xe62900110d0952d8d,0xa63a12a5b1a208083,0xc7424626b16a08085].getD (i-273) 0
private def w20 (i : Nat) : Nat := [0x20214c74254b63443,0x221b58b5250731480,0xc74254b6346208085,0x1ac5a92310404298e8,0x16a48c41010a63a18d,0xc74358b5246208085,0x41010a63a1ac5a923,0xa63a1ac5a92310404,0x221a54b6350731480,0x107314800886952d8d,0x20214c710d6c6a12a,0xe62900110d6c6a12a,0x107314800886b6352a,0x435b1a84a820214c7,0x1ac58c41010a652507,0x20214ca4a0e21ad8d,0xe84a8c5200221ad8d,0xe62900110d6a63509,0x14941cc5200221ad8d,0x16a4a0e62900110d8d,0x16a4a0e62900110dac,0x4298221b58b52507,0x18d18820214c74254b,0x12a5b1a310404298e8,0x10952d8d1882731480,0xa63a12a5b1a320022,0xa63a12a5b1a310404,0xc5200223a12a5b1a3,0x620808531d0952d8d,0x1ac5a928398a020c41,0x1ac1882b5250731480,0x1ac0886b5250731404,0xc74254b63462080a4,0xc74254b63422190a0].getD (i-307) 0
private def w18 (i : Nat) : Nat := if i < 307 then w19 i else w20 i
private def w22 (i : Nat) : Nat := [0x221900531d0952d8d,0xc520c41020e952d8d,0x16a4a00110c8531d8d,0xc520c410212a5b1a7,0xa63b58b5250020c41,0x22190a63b58b52500,0xe6290620810952d8d,0xc520d2a5b1a208107,0x226b16a48c8531d00,0x41020e62906952d8d,0x18b52507314800886d,0x12a5b1a310408398a4,0x128398a4004436b16a,0xe6290620816c6a12a,0x14941cc520c4102d8d,0x1ac5a928398a310404,0xc520dac004474254b,0x16a4a0e6290620818d,0x41031a3214c74254b,0x16a4a0e62900c68c41,0xa63a12a5b1a020c41,0x18b5250731483105a0,0x16b16a4a0e629062,0x43214016b16a4a0e6,0x4d62d4941cc520c20,0x20298e84a96c68864,0x64280226b16a4a0e6,0x831358b5250731401,0xc74254b6344101483,0x1ac5a928398a008864,0x12a5b1a8398a008864,0x1ac5a9283988500443,0x110dac5a928398a4,0x14b63485004434a0e6].getD (i-341) 0
private def w23 (i : Nat) : Nat := [0x1076b16a48c4101486,0x1a418820298e84a96c,0x110d2a5b1a8398a4,0x16a48c41014863a18d,0x107310a00886952d8d,0x1ac18820290c74254b,0x16a4a0e62140110d8d,0x14941ccb6342029062,0x432358b5250731401,0x1ac5a92820c41398a0,0x1ac5a92820c41014c7,0xc5005ac5a92838864,0x20298e21910952d8d,0x221910d62d49398a0,0xc500443220e952d8d,0x16a4a0831040531d8d,0x14941cc5004435b1a4,0x62080a63b58b52504,0x432212a5b1a731401,0x221910952d8d398a0,0xe6280221910952d8d,0x107314016b16a10c89,0x14b6342219128398a0,0x836b16a4a0e628022,0x20298e84906d62d42,0x41014c74254b63464,0x531d0952d8d20c41,0x10952d8d20c41398a0,0x22191ac5a928398a0,0x62080a63a1ac5a924,0x14920c48398a00ad8d,0x20298e810c8952d8d,0x1ac5a92418820298e8,0x12418820298e852d8d].getD (i-375) 0
private def w21 (i : Nat) : Nat := if i < 375 then w22 i else w23 i
private def w17 (i : Nat) : Nat := if i < 341 then w18 i else w21 i
private def w26 (i : Nat) : Nat := [0x41014c71912852d8d,0xe6280221912852d8d,0x16a49062080a63a18d,0x531d0d62d4920c41,0x14b6350920c41398a0,0x14b635073140110c89,0xc74358b5248310405,0x221912a5b1a8398a0,0x1073140110c8952d8d,0x531d09510626b161,0x85004436b16a4a0e6,0x202914941ccb63462,0x20298e21914b63509,0x12a20c41014c74358b,0x645250d62c41014c7,0x43214c74358b52420,0x1ac5a8831040531d09,0x14941cc5005ac58864,0x20298e84a9621918d,0x43231a1014cb52507,0x202996a4a0e21918d,0x1ac20c41014c74254b,0xe84a966280221918d,0x14b6348310528398a0,0xc5004432358b52507,0x18d20c41014c74254b,0x10952d8d2140110ce6,0x1073140110d2a5b1a4,0x18b525073140110c8d,0x1ac5a9283980520c41,0x1ac08864280c74254b,0x16a4a0e6014831058d,0xe84a96c68443214c0,0x22190a031d0952d8d].getD (i-409) 0
private def w27 (i : Nat) : Nat := [0x1ac5a9241882041cc5,0x12a5b1a41882041cc5,0x1ac5a9283988310405,0x1ac5a9200886441cc5,0x43214c74254b63401,0x1ac5a8831040941cc5,0x1ac5a92008864298e8,0x43214c74358b52401,0x1ac5a88531d0900443,0x6d62d4941cc520820,0x410254b63464298e8,0x221b58b510a63a120,0x6208128398a452d8d,0xe629062081ac5a928,0x83105ac5a920298e8,0x8531d0d62d4918820,0x620812a5b08531d0d,0xa63a12a004432358b,0x620814b6348531d09,0xc74254b6348500443,0x620818d214c74254b,0x110c8d62d4941cc5,0x12a5b00110c8d41cc5,0x10952d8d20c41014c7,0xd62d4941cc520c41,0x14941cc520c415b1a0,0x14941cc520c4b63420,0x1ac5a9283980110c85,0x10952d8d3980110c85,0x14b63422190a941cc0,0x11358b5250731483,0xe84a96c6882031483,0x1ac5a92520c41018e8,0x16c684063a14929062].getD (i-443) 0
private def w25 (i : Nat) : Nat := if i < 443 then w26 i else w27 i
private def w29 (i : Nat) : Nat := [0x16c6882031d0a49483,0x1ac5a90929062080c7,0xe6004432152852d8d,0x1283980110c8552d8d,0x1283b58b514c008864,0x83104062a96c69d09,0x1ac5a8a41882941cc0,0x1ac5a8a41882031d09,0x41018e8190aa4ad8d,0x10730022190aa4ad8d,0x14941cc0088642ad8d,0x1ac59483104063a12a,0xad62d4941cc008864,0x18b5250730022190ad,0x22190ad62d4941cc0,0x1283980110c8a5b1a5,0x14941cc0088642b58b,0x1ac59483104063a149,0x16c694831040a4a0e6,0x12a5b1a520c4839801,0x43215ac5a92839801,0x14b634a41882941cc0,0xe84a96c680c520c41,0x107314831052a5b1a0,0x128398a41882a5b1a0,0x8531d000886d62d49,0x1ac5a92800443214c7,0xe6290626b16a4a001,0x14b634410212731483,0x410212a5b1a3214c7,0x1ac5a92740022190a6,0x1493a00110c8532d8d,0x1ac52cc520c41020e9,0x16a49d00088642998d].getD (i-477) 0
private def w30 (i : Nat) : Nat := [0x1ac31483104083a54b,0x14940022190a63ad8d,0x1ac59cc520c4152500,0x83104084a8a63ad8d,0x1ac5a92041cc520c41,0x1ac398a4188204254b,0x22190a63a00952d8d,0x1ac580225250731483,0x64298e84a84102d8d,0x1ac58022190a63a12a,0x128398a4188205a98d,0x1ac5a9273148310408,0x1ac00443214c74254b,0x1a7314831040c5a928,0x14b63483104a63a120,0x1073148d62d4900443,0xc52358b5240110ce8,0x620812a5b1a4298e8,0x1ac5a80941cc520c41,0x1a8398a41882c5a920,0x1ac0886b50128398a4,0x8531d09029631058d,0x16a02507314831058d,0x10731483105ac5a920,0x22190a63a12052d8d,0x1ac5a80110c8531d09,0x1ac5a54008864298e8,0x107314831040a4ad8d,0x128398a41882052d8d,0x1ac5814941cc520c41,0x128398a41882d62d40,0x22190a63a12a02d8d,0x1ac52c0110c8531d09,0x1ac02d4941cc520c41,0x22190a63a12a5818d].getD (i-511) 0
private def w28 (i : Nat) : Nat := if i < 511 then w29 i else w30 i
private def w24 (i : Nat) : Nat := if i < 477 then w25 i else w28 i
private def w16 (i : Nat) : Nat := if i < 409 then w17 i else w24 i
private def w0 (i : Nat) : Nat := if i < 273 then w1 i else w16 i
private def board (i : Nat) := decodeBoard 14 0x40000280000500000a0000140000280000500000a0000140000280000500000a00001400002 (b0 i)
private def move (i : Nat) := decodeMove 14 11 10 w0 i (m0 i)
private def ok (i : Nat) := checkRow 14 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 24 := chunk_sound ok 0 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s24 : Span ok 24 48 := chunk_sound ok 24 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 72 := chunk_sound ok 48 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s72 : Span ok 72 96 := chunk_sound ok 72 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 120 := chunk_sound ok 96 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s120 : Span ok 120 144 := chunk_sound ok 120 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 168 := chunk_sound ok 144 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s168 : Span ok 168 192 := chunk_sound ok 168 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 216 := chunk_sound ok 192 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s216 : Span ok 216 240 := chunk_sound ok 216 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 264 := chunk_sound ok 240 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s264 : Span ok 264 288 := chunk_sound ok 264 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 312 := chunk_sound ok 288 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s312 : Span ok 312 336 := chunk_sound ok 312 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 360 := chunk_sound ok 336 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s360 : Span ok 360 384 := chunk_sound ok 360 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 408 := chunk_sound ok 384 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s408 : Span ok 408 432 := chunk_sound ok 408 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 456 := chunk_sound ok 432 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s456 : Span ok 456 480 := chunk_sound ok 456 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 504 := chunk_sound ok 480 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s504 : Span ok 504 528 := chunk_sound ok 504 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 552 := chunk_sound ok 528 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s552 : Span ok 552 576 := chunk_sound ok 552 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 600 := chunk_sound ok 576 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s600 : Span ok 600 624 := chunk_sound ok 600 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 648 := chunk_sound ok 624 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s648 : Span ok 648 672 := chunk_sound ok 648 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 696 := chunk_sound ok 672 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s696 : Span ok 696 720 := chunk_sound ok 696 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 744 := chunk_sound ok 720 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s744 : Span ok 744 768 := chunk_sound ok 744 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 792 := chunk_sound ok 768 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s792 : Span ok 792 816 := chunk_sound ok 792 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s816 : Span ok 816 840 := chunk_sound ok 816 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s840 : Span ok 840 864 := chunk_sound ok 840 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s864 : Span ok 864 888 := chunk_sound ok 864 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s888 : Span ok 888 912 := chunk_sound ok 888 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s912 : Span ok 912 936 := chunk_sound ok 912 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s936 : Span ok 936 960 := chunk_sound ok 936 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s960 : Span ok 960 984 := chunk_sound ok 960 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s984 : Span ok 984 1008 := chunk_sound ok 984 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1008 : Span ok 1008 1032 := chunk_sound ok 1008 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1032 : Span ok 1032 1056 := chunk_sound ok 1032 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1056 : Span ok 1056 1080 := chunk_sound ok 1056 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1080 : Span ok 1080 1104 := chunk_sound ok 1080 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1104 : Span ok 1104 1128 := chunk_sound ok 1104 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1128 : Span ok 1128 1152 := chunk_sound ok 1128 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1152 : Span ok 1152 1176 := chunk_sound ok 1152 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1176 : Span ok 1176 1200 := chunk_sound ok 1176 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1200 : Span ok 1200 1224 := chunk_sound ok 1200 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1224 : Span ok 1224 1248 := chunk_sound ok 1224 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1248 : Span ok 1248 1272 := chunk_sound ok 1248 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1272 : Span ok 1272 1296 := chunk_sound ok 1272 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1296 : Span ok 1296 1320 := chunk_sound ok 1296 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1320 : Span ok 1320 1344 := chunk_sound ok 1320 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1344 : Span ok 1344 1368 := chunk_sound ok 1344 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1368 : Span ok 1368 1392 := chunk_sound ok 1368 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1392 : Span ok 1392 1416 := chunk_sound ok 1392 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1416 : Span ok 1416 1440 := chunk_sound ok 1416 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1440 : Span ok 1440 1464 := chunk_sound ok 1440 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1464 : Span ok 1464 1488 := chunk_sound ok 1464 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1488 : Span ok 1488 1512 := chunk_sound ok 1488 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1512 : Span ok 1512 1536 := chunk_sound ok 1512 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1536 : Span ok 1536 1560 := chunk_sound ok 1536 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1560 : Span ok 1560 1576 := chunk_sound ok 1560 16 (by decide +kernel)
private theorem checked : Span ok 0 1576 :=
  (join (join (join (join (join (join s0 s24) (join s48 s72)) (join (join s96 s120) (join s144 s168))) (join (join (join s192 s216) (join s240 s264)) (join (join s288 s312) (join s336 s360)))) (join (join (join (join s384 s408) (join s432 s456)) (join (join s480 s504) (join s528 s552))) (join (join (join s576 s600) (join s624 s648)) (join (join s672 s696) (join s720 (join s744 s768)))))) (join (join (join (join (join s792 s816) (join s840 s864)) (join (join s888 s912) (join s936 s960))) (join (join (join s984 s1008) (join s1032 s1056)) (join (join s1080 s1104) (join s1128 s1152)))) (join (join (join (join s1176 s1200) (join s1224 s1248)) (join (join s1272 s1296) (join s1320 s1344))) (join (join (join s1368 s1392) (join s1416 s1440)) (join (join s1464 s1488) (join s1512 (join s1536 s1560)))))))

theorem root_excluded : Excluded 14 (PackedBoard.pack (pathDiagram 14)) := by
  have root : PackedBoard.pack (pathDiagram 14) = board 1575 := by rfl
  rw [root]
  exact table_sound 14 1576 board move (fun i h => checked i (Nat.zero_le _) h) 1575 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.Table.T14

namespace W402.LongestPath.Fixed.LocalCertificate.Table.T15
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.Table

private def b7 (i : Nat) : Nat := [0x70d67418a1100a1,0x1c3418a1100a1,0x70d69518a1100a1,0x1c3518a1100a1,0x719c359ca1100a1,0x1c670ca1100a1,0x70ca1100a1,0x1c638ca1100a1,0x1c659ca1100a1,0x7198759ca1100a1,0x1c661ca1100a1,0x718a1100a1,0x1c85a4a1100a1,0x725c8628a1100a1,0x1c9720a1100a1,0x720a1100a1,0x1c9518a1100a1,0x1c9520a1100a1,0x7258a58ca1100a1,0x1c9628a1100a1,0x729c958ca1100a1,0x1ca724a1100a1,0x724a1100a1,0x1ca58ca1100a1,0x1ca598a1100a1,0x1ca5a4a1100a1].getD (i-0) 0
private def b8 (i : Nat) : Nat := [0x728a1100a1,0x1cc68ca1100a1,0x1cc6a0a1100a1,0x1cc6a4a1100a1,0x730a1100a1,0xa1100a1,0x71569310a110081,0x715ab310a110081,0x1c5310a110081,0x71967310a110081,0x71987310a110081,0x1c6310a110081,0x72125310a110081,0x72169310a110081,0x1c97218a310a110081,0x725c8310a110081,0x1c8310a110081,0x72545310a110081,0x72546310a110081,0x72548310a110081,0x7258a310a110081,0x729c9310a110081,0x1c9310a110081,0x72966310a110081,0x72969310a110081,0x1ca310a110081].getD (i-26) 0
private def b6 (i : Nat) : Nat := if i < 26 then b7 i else b8 i
private def b10 (i : Nat) : Nat := [0x731a5310a110081,0x731a8310a110081,0x731a9310a110081,0x1cc310a110081,0x310a110081,0x72583310a110181,0x1ca68d83310a110181,0x72983310a110181,0x183310a110181,0x1c96ad83310a110161,0x6ad83310a110161,0x6ad83310a110001,0x183310a110001,0x70da3310a1101a1,0x715a3310a1101a1,0x729a3310a1101a1,0x1a3310a1101a1,0x68d83310a110001,0x1c368d8a310a110181,0x1c568d8a310a110181,0x68d8a310a110181,0x68d8a310a110001,0x1cc68d27310a1101e1,0x731a3310a1101e1,0x731a3310a110001,0x1a3310a110001].getD (i-52) 0
private def b11 (i : Nat) : Nat := [0x1c352125310a110101,0x70d48310a110101,0x1c3310a110101,0x1c36ad27310a110121,0x70d27310a110121,0x70d27310a110001,0x1c3310a110001,0x310a110001,0x1c4490a110121,0x1c6490a110121,0x72966490a110121,0x1ca490a110121,0x731a4490a110121,0x1cc490a110121,0x490a110121,0x72548490a110101,0x72948490a110101,0x1cc6a548490a110101,0x73148490a110101,0x148490a110101,0x1c969d48490a1101a1,0x69d48490a1101a1,0x69d48490a110001,0x148490a110001,0x72588490a110181,0x72988490a110181,0x188490a110181].getD (i-78) 0
private def b9 (i : Nat) : Nat := if i < 78 then b10 i else b11 i
private def b5 (i : Nat) : Nat := if i < 52 then b6 i else b9 i
private def b14 (i : Nat) : Nat := [0x1cc62166490a110081,0x62166490a110081,0x62166490a110001,0x6ad88490a110161,0x6ad88490a110001,0x188490a110001,0x711a8490a110001,0x719a8490a110081,0x719a8490a110001,0x721a8490a110001,0x729a8490a110001,0x731a8490a110081,0x731a8490a110001,0x1a8490a110001,0x72166490a110081,0x1c8490a110081,0x72183490a1100e1,0x72183490a110001,0x1c8490a110001,0x490a110001,0x70d44310a110141,0x1c359d44418a110141,0x70d44418a110141,0x1c3510a110141,0x7114438ca110141,0x1c4510a110141].getD (i-105) 0
private def b15 (i : Nat) : Nat := [0x71544418a110141,0x71586510a110141,0x1c5510a110141,0x72167510a110141,0x721ab510a110141,0x1c8510a110141,0x731a3510a110141,0x731a4510a110141,0x731a5510a110141,0x731a8510a110141,0x1cc510a110141,0x510a110141,0x144490a110001,0x1c351127310a110121,0x70d4449ca110121,0x1c470d4449ca110121,0x7114449ca110121,0x7154449ca110121,0x7294449ca110121,0x1cc68d4449ca110121,0x1cc6914449ca110121,0x7314449ca110121,0x14449ca110121,0x6a14449ca110001,0x14449ca110001,0x70da9510a1101a1,0x715a9510a1101a1].getD (i-131) 0
private def b13 (i : Nat) : Nat := if i < 131 then b14 i else b15 i
private def b17 (i : Nat) : Nat := [0x725a9510a1101a1,0x1a9510a1101a1,0x6a586510a110001,0x1cc6a544418a110181,0x731a9510a110181,0x1cc6a567510a110081,0x1cc6a567510a110001,0x731a9510a110001,0x1a9510a110001,0x7254438ca1101e1,0x725a3510a1101e1,0x1c9510a1101e1,0x731c9510a110001,0x1c9510a110001,0x510a110001,0x1c6610a110181,0x1c9610a110181,0x729c6610a110181,0x729c9610a110181,0x1ca610a110181,0x610a110181,0x7198459ca110121,0x7258459ca110121,0x7318459ca110121,0x18459ca110121,0x6a18459ca110001].getD (i-158) 0
private def b18 (i : Nat) : Nat := [0x18459ca110001,0x725ab610a110161,0x725ab610a110001,0x1ab610a110001,0x610a110001,0x1c4690a110001,0x1c8690a110001,0x1ca690a110001,0x731a438ca1101e1,0x1cc690a1101e1,0x1cc690a110001,0x690a110001,0x1c4418a110081,0x71166520a110081,0x1c4598a110081,0x711a8618a110081,0x1c4618a110081,0x710a110081,0x7114838ca1100e1,0x711a838ca1100e1,0x1c438ca1100e1,0x7118638ca1101c1,0x7118638ca110001,0x1c438ca110001,0x7116658ca1101c1,0x1c458ca1101c1,0x1c458ca110001].getD (i-184) 0
private def b16 (i : Nat) : Nat := if i < 184 then b17 i else b18 i
private def b12 (i : Nat) : Nat := if i < 158 then b13 i else b16 i
private def b4 (i : Nat) : Nat := if i < 105 then b5 i else b12 i
private def b22 (i : Nat) : Nat := [0x1c470ca110001,0x710a110001,0xa110001,0x70d4438cc1100c1,0x1c3510c1100c1,0x1c3610c1100c1,0x70cc1100c1,0x1c97118a38cc1100c1,0x725c4628c1100c1,0x1c9710c1100c1,0x1cc710c1100c1,0x710c1100c1,0x1c85a4c1100c1,0x725c8628c1100c1,0x1c9720c1100c1,0x720c1100c1,0x1c9510c1100c1,0x1c9520c1100c1,0x7258a58cc1100c1,0x1c9628c1100c1,0x729c958cc1100c1,0x1ca724c1100c1,0x724c1100c1,0x1ca58cc1100c1,0x1ca5a4c1100c1,0x728c1100c1].getD (i-211) 0
private def b23 (i : Nat) : Nat := [0x1cc68cc1100c1,0x1cc690c1100c1,0x1cc6a0c1100c1,0x1cc6a4c1100c1,0x730c1100c1,0xc1100c1,0x71967304a3100a1,0x71987304a3100a1,0x1c6304a3100a1,0x72169304a3100a1,0x1c97218a304a3100a1,0x725c8304a3100a1,0x1c8304a3100a1,0x72546304a3100a1,0x72548304a3100a1,0x7258a304a3100a1,0x729c9304a3100a1,0x1c9304a3100a1,0x72966304a3100a1,0x72969304a3100a1,0x1ca304a3100a1,0x731a8304a3100a1,0x731a9304a3100a1,0x1cc304a3100a1,0x304a3100a1,0x70d84304a310181,0x71584304a310181].getD (i-237) 0
private def b21 (i : Nat) : Nat := if i < 237 then b22 i else b23 i
private def b25 (i : Nat) : Nat := [0x72584304a310181,0x1ca72584304a310181,0x72984304a310181,0x184304a310181,0x1c36ad84304a310161,0x1c56ad84304a310161,0x1c96ad84304a310161,0x6ad84304a310161,0x1ab61145304a310101,0x1ab61145304a310001,0x6ad84304a310001,0x184304a310001,0x711a4304a310001,0x729a4304a310001,0x731a4304a310001,0x1a4304a310001,0x1c4304a310001,0x304a310001,0x1c3494c110121,0x1c5494c110121,0x1ca494c110121,0x731a5494c110121,0x1cc494c110121,0x494c110121,0x70d48494c110101,0x72548494c110101].getD (i-264) 0
private def b26 (i : Nat) : Nat := [0x72948494c110101,0x1cc6a548494c110101,0x73148494c110101,0x148494c110101,0x148494c110001,0x715a8494c110081,0x715a8494c110001,0x721a8494c110001,0x731a8494c110081,0x731a8494c110001,0x1a8494c110001,0x72167494c110081,0x1c8494c110081,0x1c8494c110001,0x494c110001,0x7114538cc110141,0x1c4514c110141,0x71584514c110141,0x1c5514c110141,0x1c6514c110141,0x72167514c110141,0x1c8514c110141,0x731a4514c110141,0x731a5514c110141,0x1cc514c110141,0x514c110141,0x145494c110001].getD (i-290) 0
private def b24 (i : Nat) : Nat := if i < 290 then b25 i else b26 i
private def b20 (i : Nat) : Nat := if i < 264 then b21 i else b24 i
private def b29 (i : Nat) : Nat := [0x7114549cc110121,0x7154549cc110121,0x7294549cc110121,0x1cc6914549cc110121,0x7314549cc110121,0x14549cc110121,0x14549cc110001,0x71569514c110121,0x72969514c110121,0x73169514c110121,0x169514c110121,0x5a545418c110001,0x72169514c1100a1,0x72169514c110001,0x169514c110001,0x715a9514c1101a1,0x719a9514c1101a1,0x725a9514c1101a1,0x1a9514c1101a1,0x1c96a586514c110001,0x6a586514c110001,0x6a587514c110001,0x731a9514c110181,0x731a9514c110001,0x1a9514c110001,0x72545310c110081].getD (i-317) 0
private def b30 (i : Nat) : Nat := [0x72584514c110081,0x725c4514c110081,0x1c9514c110081,0x72545304a310001,0x7254538cc1100a1,0x7254538cc110001,0x725a3514c1100a1,0x725a3514c110001,0x1c9514c110001,0x514c110001,0x1c3594c110161,0x71165304a310161,0x1c461d6540cc110161,0x7116540cc110161,0x1c4594c110161,0x1c5594c110161,0x1c6594c110161,0x1c961d6540cc110161,0x7256540cc110161,0x72588594c110161,0x1c9594c110161,0x731a4594c110161,0x1cc594c110161,0x594c110161,0x165514c110001,0x70d65520c110141,0x71165520c110141].getD (i-343) 0
private def b28 (i : Nat) : Nat := if i < 343 then b29 i else b30 i
private def b32 (i : Nat) : Nat := [0x71565520c110141,0x1cc69165520c110141,0x73165520c110141,0x165520c110141,0x72565520c110001,0x165520c110001,0x7296540cc1100a1,0x1ca594c1100a1,0x729a4594c110101,0x729a4594c110001,0x1ca594c110001,0x594c110001,0x715a5510c1101a1,0x1c5694c1101a1,0x1c8694c1101a1,0x1c9694c1101a1,0x694c1101a1,0x715a561cc110121,0x725a561cc110121,0x731a561cc110121,0x1a561cc110121,0x1c96958740cc110001,0x6958740cc110001,0x6958861cc110001,0x721a561cc110001,0x1a561cc110001].getD (i-370) 0
private def b33 (i : Nat) : Nat := [0x715a5620c110141,0x731a5620c110141,0x1a5620c110141,0x725a5620c110001,0x1a5620c110001,0x731a540cc1101e1,0x1cc694c1101e1,0x731c8694c110001,0x1cc694c110001,0x694c110001,0x1c538cc1100a1,0x7156740cc1100a1,0x715a740cc1100a1,0x1c540cc1100a1,0x7156758cc1100a1,0x1c558cc1100a1,0x714c1100a1,0x1c5310c110001,0x7154438cc110181,0x7154440cc110181,0x1c5510c110181,0x1c56ad4438cc1101a1,0x715ab510c1101a1,0x715ab510c110001,0x1c5510c110001,0x715ab610c110101,0x1c5610c110101].getD (i-396) 0
private def b31 (i : Nat) : Nat := if i < 396 then b32 i else b33 i
private def b27 (i : Nat) : Nat := if i < 370 then b28 i else b31 i
private def b19 (i : Nat) : Nat := if i < 317 then b20 i else b27 i
private def b3 (i : Nat) : Nat := if i < 211 then b4 i else b19 i
private def b38 (i : Nat) : Nat := [0x1c5610c110001,0x714c110001,0xc110001,0x1c35112110121,0x1c470d2110121,0x70d2110121,0x715c46292110121,0x1c57112110121,0x7112110121,0x71544484e310121,0x1c55112110121,0x1c57112110121,0x7152110121,0x1c67152110121,0x7192110121,0x1ca58d2110121,0x1ca5992110121,0x7292110121,0x1cc6912110121,0x1cc6952110121,0x7312110121,0x12110121,0x7158648503100a1,0x719c548503100a1,0x1c548503100a1,0x1c648503100a1].getD (i-423) 0
private def b39 (i : Nat) : Nat := [0x1c848503100a1,0x7258a48503100a1,0x729c948503100a1,0x1c948503100a1,0x7296948503100a1,0x1ca48503100a1,0x731a548503100a1,0x731a848503100a1,0x731a948503100a1,0x1cc48503100a1,0x48503100a1,0x1ab61d2141103100c1,0x61d2141103100c1,0x1a76292141103100c1,0x69d2141103100c1,0x12141103100c1,0x1c569d2141103100e1,0x1c569d214110310001,0x715214110310001,0x1214110310001,0x7254448503100c1,0x7294448503100c1,0x7314448503100c1,0x14448503100c1,0x1c56954448503101a1,0x6954448503101a1].getD (i-449) 0
private def b37 (i : Nat) : Nat := if i < 449 then b38 i else b39 i
private def b41 (i : Nat) : Nat := [0x1cc6954448503100e1,0x1cc695444850310001,0x695444850310001,0x715444850310001,0x1444850310001,0x1c44850310001,0x4850310001,0x1c348504100c1,0x1c648504100c1,0x1c848504100c1,0x7258a48504100c1,0x729c948504100c1,0x1c948504100c1,0x7296348504100c1,0x7296648504100c1,0x7296948504100c1,0x1ca48504100c1,0x731a848504100c1,0x731a948504100c1,0x1cc48504100c1,0x48504100c1,0x1c54850410001,0x4850410001,0x1c35212110101,0x711c35212110101,0x1c45212110101].getD (i-475) 0
private def b42 (i : Nat) : Nat := [0x715c45212110101,0x1c55212110101,0x1c95212110101,0x1ca5212110101,0x731a45212110101,0x731a95212110101,0x1cc5212110101,0x5212110101,0x711875212110181,0x715875212110181,0x721875212110181,0x725875212110181,0x1875212110181,0x1c86ad8752121100e1,0x6ad8752121100e1,0x6ad875212110001,0x1875212110001,0x711a752121101a1,0x715a752121101a1,0x725a752121101a1,0x729a752121101a1,0x1a752121101a1,0x69d875212110001,0x1a7629665212110001,0x69d8a5212110001,0x1a75212110001,0x5212110001].getD (i-501) 0
private def b40 (i : Nat) : Nat := if i < 501 then b41 i else b42 i
private def b36 (i : Nat) : Nat := if i < 475 then b37 i else b40 i
private def b45 (i : Nat) : Nat := [0x1c56212110181,0x719c56212110181,0x1c66212110181,0x1c96212110181,0x72988484e310181,0x1ca6212110181,0x6212110181,0x7318859921100c1,0x18859921100c1,0x715885992110081,0x715885992110001,0x1885992110001,0x1ab6212110161,0x1ab6212110001,0x6212110001,0x719c56a121101a1,0x1c56a121101a1,0x1c66a121101a1,0x1c86a121101a1,0x1ca6a121101a1,0x6a121101a1,0x721a861921100c1,0x731a861921100c1,0x1a861921100c1,0x6a1864952110001,0x715a861921100a1].getD (i-528) 0
private def b46 (i : Nat) : Nat := [0x715a86192110001,0x1a86192110001,0x1a86212110001,0x715a86292110181,0x721a86292110181,0x1a86292110181,0x6a18a5992110001,0x1c86a18a59d21100e1,0x1cc6a18a59d21100e1,0x6a18a59d21100e1,0x1a8629675992110001,0x6a18a59d2110001,0x1a86292110001,0x1cc6a121101e1,0x731c56a121100a1,0x731c56a12110001,0x1cc6a12110001,0x6a12110001,0x1c859921100c1,0x7218651121100c1,0x1c861921100c1,0x72121100c1,0x1c84952110001,0x721a551121100e1,0x1c869521100e1,0x1c86952110001,0x7212110001].getD (i-554) 0
private def b44 (i : Nat) : Nat := if i < 554 then b45 i else b46 i
private def b48 (i : Nat) : Nat := [0x12110001,0x7114110141,0x1c5504c410141,0x1c57114110141,0x7154110141,0x1c659d4110141,0x7194110141,0x1c87154110141,0x731c86954110141,0x1cc7214110141,0x7214110141,0x1cc6954110141,0x1cc6a14110141,0x7314110141,0x14110141,0x1c550523100a1,0x1c650523100a1,0x1c850523100a1,0x1c950523100a1,0x1ca50523100a1,0x731a850523100a1,0x1cc50523100a1,0x50523100a1,0x14148cc4100c1,0x7154148cc410001,0x14148cc410001].getD (i-581) 0
private def b49 (i : Nat) : Nat := [0x5052448d06100c1,0x1cc6a14149123100c1,0x6a14149123100c1,0x7214149123100c1,0x14149123100c1,0x5052448ce5100e1,0x1c65052448ce510001,0x5052448ce510001,0x1414912310001,0x5052310001,0x7196750524100c1,0x1c650524100c1,0x1c850524100c1,0x7254149123100c1,0x7256350524100c1,0x1c950524100c1,0x1ca50524100c1,0x731a850524100c1,0x731a950524100c1,0x1cc50524100c1,0x50524100c1,0x141490e5100e1,0x71941490e510001,0x141490e510001,0x721a55052410001,0x725a55052410081,0x725a55052410001].getD (i-607) 0
private def b47 (i : Nat) : Nat := if i < 607 then b48 i else b49 i
private def b43 (i : Nat) : Nat := if i < 581 then b44 i else b47 i
private def b35 (i : Nat) : Nat := if i < 528 then b36 i else b43 i
private def b53 (i : Nat) : Nat := [0x1a55052410001,0x5052410001,0x1c45052710121,0x1c55052710121,0x1ca5052710121,0x1cc5052710121,0x5052710121,0x725885052710181,0x1885052710181,0x1c96ad8850527100e1,0x6ad8850527100e1,0x6ad885052710001,0x1885052710001,0x715a850527100a1,0x715a85052710001,0x729a85052710001,0x1a85052710001,0x5052710001,0x1c45a54110121,0x715c45a54110121,0x1c55a54110121,0x1ca5a54110121,0x1cc5a54110121,0x5a54110121,0x711695050610101,0x725695050610101].getD (i-634) 0
private def b54 (i : Nat) : Nat := [0x729695050610101,0x731695050610101,0x1695050610101,0x1c861d6950506100c1,0x1c961d6950506100c1,0x1cc61d6950506100c1,0x61d6950506100c1,0x61d695050610001,0x1695050610001,0x711a85a541101a1,0x715a85a541101a1,0x1c86a169504a3101a1,0x721a85a541101a1,0x729a85a541101a1,0x1a85a541101a1,0x1c46a1865a541100c1,0x1c86a1865a541100c1,0x1cc6a1865a541100c1,0x6a1865a541100c1,0x6a1865a54110001,0x731a85a541101e1,0x731a85a54110001,0x1a85a54110001,0x72169504a3100a1,0x7216950523100a1,0x1c85a541100a1,0x1c871569504c410081].getD (i-660) 0
private def b52 (i : Nat) : Nat := if i < 660 then b53 i else b54 i
private def b56 (i : Nat) : Nat := [0x72169504c410081,0x1c85a54148cc410001,0x72169504c410001,0x1c85a54110001,0x5a54110001,0x1c56a541101a1,0x719a959d41101a1,0x1c66a541101a1,0x725a959d41101a1,0x1c96a541101a1,0x6a541101a1,0x725a961941100c1,0x731a961941100c1,0x1a961941100c1,0x6a5865154110001,0x1a96194110001,0x715a961d41100a1,0x715a961d4110001,0x725a961d4110001,0x731a961d4110001,0x1a961d4110001,0x1cc6a541101e1,0x1cc6a54110001,0x6a54110001,0x7254550506100a1,0x1c950506100a1].getD (i-687) 0
private def b57 (i : Nat) : Nat := [0x7258651541100a1,0x1c961941100a1,0x725c650503100a1,0x1c971941100a1,0x72541100a1,0x7254140cc4100c1,0x7254148cc4100c1,0x1c9504c4100c1,0x1c9504c410001,0x1c95052410001,0x1c95114110001,0x7254110001,0x14110001,0x7156110161,0x7196110161,0x1c8584e510161,0x1c861d6110161,0x7216110161,0x725875850610161,0x1c95850610161,0x1c96216110161,0x1c97216110161,0x7256110161,0x1cc6a16110161,0x1cc6a56110161,0x7316110161,0x16110161].getD (i-713) 0
private def b55 (i : Nat) : Nat := if i < 713 then b56 i else b57 i
private def b51 (i : Nat) : Nat := if i < 687 then b52 i else b55 i
private def b60 (i : Nat) : Nat := [0x1c858544100c1,0x1c958544100c1,0x1ca58544100c1,0x731a858544100c1,0x731a958544100c1,0x1cc58544100c1,0x58544100c1,0x161510e5100e1,0x161510e510001,0x1c55854410001,0x5854410001,0x1c55854810141,0x1cc5854810141,0x5854810141,0x725a95854810001,0x731a95854810001,0x1a95854810001,0x1c95854810001,0x5854810001,0x1c56296110141,0x1c86296110141,0x731a86296110141,0x1cc6296110141,0x6296110141,0x7318a5852710121,0x18a5852710121].getD (i-740) 0
private def b61 (i : Nat) : Nat := [0x6a18a5852710001,0x18a5852710001,0x7258a58506100a1,0x1c962961100a1,0x1c97158a584c410081,0x7258a584c410081,0x7258a584c410001,0x1c96296110001,0x6296110001,0x72961510e510081,0x1ca584e510081,0x1ca5956110081,0x7296110081,0x72961418a3100a1,0x1ca584a3100a1,0x1ca584a310001,0x1ca5852310001,0x7296110001,0x16110001,0x70d8110181,0x7198110181,0x7218110181,0x1c96054610181,0x1c96054810181,0x1ca7258110181,0x7258110181,0x1ca7198110181].getD (i-766) 0
private def b59 (i : Nat) : Nat := if i < 766 then b60 i else b61 i
private def b63 (i : Nat) : Nat := [0x1ca7258110181,0x7298110181,0x18110181,0x1c860563100a1,0x1c960563100a1,0x731a860563100a1,0x1cc60563100a1,0x60563100a1,0x70d8158d0410101,0x7318158d0410101,0x18158d0410101,0x18158d0410001,0x1a46056310001,0x6056310001,0x1c36056710121,0x1c66056710121,0x1c96056710121,0x731a96056710121,0x1cc6056710121,0x6056710121,0x70d8159d0610141,0x7318159d0610141,0x18159d0610141,0x6a58159d0610001,0x18159d0610001,0x731a86056710141].getD (i-793) 0
private def b64 (i : Nat) : Nat := [0x1a86056710141,0x6a5a86056710001,0x1a86056710001,0x1c86056710001,0x6056710001,0x1c36056910161,0x1c86056910161,0x731a36056910161,0x731a86056910161,0x1cc6056910161,0x6056910161,0x70d815a54610101,0x725815a54610101,0x729815a54610101,0x731815a54610101,0x1815a54610101,0x1c360569518e510121,0x1ca60569518e510121,0x1cc60569518e510121,0x60569518e510121,0x60569518e510001,0x1c369d815a54610121,0x1ca69d815a54610121,0x69d815a54610121,0x69d815a54610001,0x1815a54610001,0x1ca6056910001].getD (i-819) 0
private def b62 (i : Nat) : Nat := if i < 819 then b63 i else b64 i
private def b58 (i : Nat) : Nat := if i < 793 then b59 i else b62 i
private def b50 (i : Nat) : Nat := if i < 740 then b51 i else b58 i
private def b34 (i : Nat) : Nat := if i < 634 then b35 i else b50 i
private def b2 (i : Nat) : Nat := if i < 423 then b3 i else b34 i
private def b70 (i : Nat) : Nat := [0x6056910001,0x1c86ad8110001,0x725c86ad8110161,0x1c96ad8110161,0x725ab6054810001,0x1c96ad8110001,0x6ad8110001,0x18110001,0x70da110001,0x711a110001,0x721a110001,0x725a110001,0x729a110001,0x1cc6854549cc410181,0x731a149cc410181,0x1cc684c410181,0x731a1418e310181,0x1cc6850610181,0x1cc6854610181,0x731a110181,0x731c86856610081,0x1cc6856610081,0x731a160d6610001,0x1cc6856610001,0x1cc68567494c410081,0x1cc68567514c410081].getD (i-846) 0
private def b71 (i : Nat) : Nat := [0x731a159cc410081,0x731a159d2410081,0x1cc6856710081,0x1cc68567418a3100a1,0x731a159ca3100a1,0x731a159ca310001,0x731a160d6710001,0x1cc6856710001,0x1cc68569418a310161,0x731a15a4a310161,0x731a15a4e510161,0x1cc6856910161,0x731a15a545101e1,0x731a15a54510001,0x1cc68569518a3101e1,0x731a15a546101e1,0x731a15a54610001,0x1cc6856910001,0x731a110001,0x1a110001,0x1c168d8759548100e1,0x7058759548100e1,0x705a759548100e1,0x1c159548100e1,0x70565100e1,0x1c159ca3100e1].getD (i-872) 0
private def b69 (i : Nat) : Nat := if i < 872 then b70 i else b71 i
private def b73 (i : Nat) : Nat := [0x1c159d03100e1,0x1c160d67100e1,0x70567100e1,0x7056951503100e1,0x705835a545100e1,0x1c15a545100e1,0x1ca70569100e1,0x70569100e1,0x705ab61d45100e1,0x1c16ad45100e1,0x705ab61d48100e1,0x1c16ad48100e1,0x705ab100e1,0x1c1100e1,0x7058a49cc4100c1,0x729c149cc4100c1,0x1c149cc4100c1,0x7058359cc4100c1,0x1c159cc4100c1,0x1c161cc4100c1,0x704c4100c1,0x70567494c410081,0x1c1494c410081,0x7052540cc410001,0x1c1494c410001,0x1c160d67514c4101e1].getD (i-898) 0
private def b74 (i : Nat) : Nat := [0x70567514c4101e1,0x705ab514c4101e1,0x1c1514c4101e1,0x731c1514c410001,0x1c1514c410001,0x704c410001,0x1c15954548d0610101,0x705655150610101,0x1c15950610101,0x731c15a50610101,0x1c15a50610101,0x1c16ad0610101,0x7050610101,0x1c1418e310001,0x70567418a310141,0x1c159d0610141,0x705a959d0610161,0x705a959d0610001,0x1c159d0610001,0x1c16a587418a3100a1,0x705a961d06100a1,0x1c161d06100a1,0x70587418c410001,0x705a461d0610081,0x705a461d0610001,0x1c161d0610001,0x7050610001].getD (i-924) 0
private def b72 (i : Nat) : Nat := if i < 924 then b73 i else b74 i
private def b68 (i : Nat) : Nat := if i < 898 then b69 i else b72 i
private def b77 (i : Nat) : Nat := [0x1c15a54610101,0x1c16ad4610101,0x7054610101,0x7054648ce5100a1,0x1c1518e5100a1,0x1c151924394a310121,0x70546490e510121,0x70546490e510001,0x1c1518e510001,0x70587518c410121,0x705a461d4610121,0x1c161d4610121,0x1c162187518a310141,0x7058861d4610141,0x7058861d4610001,0x1c161d4610001,0x705a75192410081,0x1c169d4610081,0x705a760d4610001,0x1c169d4610001,0x7054610001,0x1c169188598e510081,0x70588598e510081,0x731c1598e510081,0x1c1598e510081,0x705675992510081].getD (i-951) 0
private def b78 (i : Nat) : Nat := [0x1c15992510081,0x705665954810081,0x1c15996510081,0x1c57056610081,0x7056610081,0x1c1598a310001,0x1c1598e310001,0x1c15992310001,0x1c160d6610001,0x1c168d6610001,0x7056610001,0x1c16196910101,0x7058610101,0x705865a527100c1,0x1c161927100c1,0x705865152710121,0x1c16194549d0310001,0x705865152710001,0x715c16192710001,0x1c16192710001,0x705876196910001,0x1c161d8610001,0x7058610001,0x1c110001,0x10001,0xa010002,0x1c0584a010165].getD (i-977) 0
private def b76 (i : Nat) : Nat := if i < 977 then b77 i else b78 i
private def b80 (i : Nat) : Nat := [0x1c1584a010165,0x1c2584a010165,0x1c8584a010165,0x725c8584a010165,0x1c9584a010165,0x731a0584a010165,0x731a2584a010165,0x731a8584a010165,0x731a9584a010165,0x1cc584a010165,0x584a010165,0x7058a584a010145,0x7218a584a010145,0x1cc6a18a584a010145,0x7318a584a010145,0x18a584a010145,0x62961480a010005,0x7258a584a010005,0x18a584a010005,0x1ca584a010005,0x584a010005,0x70161310a010164,0x70561310a010164,0x72161310a010164,0x1c972161310a010164,0x72561310a010164].getD (i-1004) 0
private def b81 (i : Nat) : Nat := [0x1cc68161310a010164,0x1cc6a161310a010164,0x1cc6a561310a010164,0x73161310a010164,0x161310a010164,0x1c162961310a010144,0x1c862961310a010144,0x731a862961310a010144,0x1cc62961310a010144,0x62961310a010144,0x1c962961310a010104,0x1c962961310a010004,0x62961310a010004,0x1ca6a161310a010104,0x72961310a010104,0x72961310a010004,0x161310a010004,0x161310a010000,0x70561510a010144,0x72161510a010144,0x1cc6a161510a010144,0x73161510a010144,0x161510a010144,0x1cc58544480a010124,0x58544480a010124,0x58544480a010004,0x1c96a561510a0101a4].getD (i-1030) 0
private def b79 (i : Nat) : Nat := if i < 1030 then b80 i else b81 i
private def b75 (i : Nat) : Nat := if i < 1004 then b76 i else b79 i
private def b67 (i : Nat) : Nat := if i < 951 then b68 i else b75 i
private def b85 (i : Nat) : Nat := [0x6a561510a0101a4,0x1cc6a561510a0100e4,0x1cc6a561510a010004,0x6a561510a010004,0x72561510a0100e4,0x72561510a010004,0x161510a010004,0x161510a010000,0x72584584a010164,0x73184584a010164,0x184584a010164,0x72984584a0100e4,0x72984584a010004,0x184584a010004,0x184584a010000,0x584a010000,0x1c0604a010185,0x1c2604a010185,0x1c8604a010185,0x72581520a010185,0x1ca72581418a010185,0x729c9604a010185,0x1c9604a010185,0x1ca725a1604a010185,0x729a1604a010185,0x1ca604a010185].getD (i-1057) 0
private def b86 (i : Nat) : Nat := [0x604a010185,0x181584a010005,0x1815a4a010165,0x729815a4a010005,0x1815a4a010005,0x701ab604a010165,0x709ab604a010165,0x721ab604a010165,0x1c9721ab604a010165,0x725ab604a010165,0x1ab604a010165,0x6ad81500a010005,0x6ad81520a010145,0x1c96ad81520a010005,0x6ad81520a010005,0x1ab604a010005,0x604a010005,0x70181310a010184,0x72181310a010184,0x1c960548310a010184,0x729c960506310a010184,0x1ca72581310a010184,0x72581310a010184,0x729c968581310a010184,0x1ca68581310a010184,0x72981310a010184,0x181310a010184].getD (i-1083) 0
private def b84 (i : Nat) : Nat := if i < 1083 then b85 i else b86 i
private def b88 (i : Nat) : Nat := [0x60561310a010004,0x60569310a010164,0x1ca60569310a010004,0x60569310a010004,0x1c06ad81310a010164,0x1c86ad81310a010164,0x725c86ad81310a010164,0x1c96ad81310a010164,0x6ad81310a010164,0x1ab60548310a010144,0x725ab60548310a010004,0x1ab60548310a010004,0x6ad81310a010004,0x181310a010004,0x181310a010000,0x1c96ad84604a010164,0x6ad84604a010164,0x6ad84604a010004,0x6ad84604a010000,0x184604a010000,0x701a4604a010184,0x721a4604a010184,0x729a4604a010184,0x1a4604a010184,0x691815a4a010164,0x1ca691815a4a010004].getD (i-1110) 0
private def b89 (i : Nat) : Nat := [0x691815a4a010004,0x1a4604a010004,0x6918138ca010000,0x1a4604a010000,0x604a010000,0x705a138ca0101a5,0x1c1684a0101a5,0x1c9684a0101a5,0x1ca684a0101a5,0x684a0101a5,0x1c168527310a0101a4,0x705a1310a0101a4,0x725a1310a0101a4,0x729a1310a0101a4,0x1a1310a0101a4,0x1a1310a01000d,0x705a1490a0101a9,0x711a1490a0101a9,0x1a1490a0101a9,0x1c168548490a0101a8,0x68548490a0101a8,0x68548490a01000d,0x1a1490a01000d,0x1c46856938ca0101ab,0x711a15a4a0101ab,0x711a15a4a01000d,0x1c4684a01000d].getD (i-1136) 0
private def b87 (i : Nat) : Nat := if i < 1136 then b88 i else b89 i
private def b83 (i : Nat) : Nat := if i < 1110 then b84 i else b87 i
private def b92 (i : Nat) : Nat := [0x684a01000d,0x1a1604a010000,0x725a1610a010184,0x729a1610a010184,0x1a1610a010184,0x1a1610a010004,0x1a1610a010000,0x1a1628a01000c,0x6858a588a010000,0x1a1628a010000,0x1cc68548394a010184,0x731a1520a010184,0x1cc684a010184,0x731a15a4a010164,0x731a15a4a010004,0x1cc684a010004,0x731a138ca0101e5,0x731a138ca010005,0x731a138ca010000,0x1cc684a010000,0x684a010000,0x1c1418a010104,0x705ab520a010104,0x1c1520a010104,0x70588490a010104,0x1c1620a010104].getD (i-1163) 0
private def b93 (i : Nat) : Nat := [0x704a010104,0x70546394a010004,0x1c1394a010004,0x705ab49ca010124,0x1c149ca010124,0x1c162127310a010004,0x7058849ca010004,0x1c149ca010004,0x70567418a0101e4,0x1c159ca0101e4,0x1c159ca010004,0x704a010004,0x7056938ca010127,0x1c138ca010127,0x7054838ca0100e5,0x7054838ca010007,0x1c138ca010007,0x1c15a4e3300a010125,0x704e3300a010125,0x705ab520e3300a010145,0x1c1520e3300a010145,0x1c1520e3300a010005,0x704e3300a010005,0x704e3300a010000,0x1c138ca010000,0x704a010000,0xa010000].getD (i-1189) 0
private def b91 (i : Nat) : Nat := if i < 1189 then b92 i else b93 i
private def b95 (i : Nat) : Nat := [0xc010002,0x1c1484c010126,0x1c3484c010126,0x1c46292138cc010126,0x7112138cc010126,0x1c4484c010126,0x72963484c010126,0x1ca484c010126,0x731a1484c010126,0x731a4484c010126,0x1cc484c010126,0x484c010126,0x72588484c010186,0x1ca6212138cc010186,0x72988484c010186,0x188484c010186,0x62160484c010106,0x62160484c010006,0x6ad88484c010166,0x6ad88484c010006,0x188484c010006,0x721a8484c010006,0x729a8484c010006,0x731a8484c010006,0x1a8484c010006,0x1c8484c010006].getD (i-1216) 0
private def b96 (i : Nat) : Nat := [0x484c010006,0x1cc6a125484c010000,0x6a125484c010000,0x72125484c010004,0x72125484c010000,0x125484c010000,0x715a5484c010009,0x731a5484c010125,0x731a5484c010009,0x1a5484c010009,0x1a5484c010000,0x7152138cc010125,0x7152138cc010005,0x71563484c010105,0x71563484c010005,0x1c5484c010005,0x1c5484c010000,0x484c010000,0x1c0604c010186,0x1c2604c010186,0x1c3604c010186,0x1c9604c010186,0x72981484c010186,0x729c9604c010186,0x1ca604c010186,0x604c010186,0x7018159cc010126].getD (i-1242) 0
private def b94 (i : Nat) : Nat := if i < 1242 then b95 i else b96 i
private def b90 (i : Nat) : Nat := if i < 1216 then b91 i else b94 i
private def b82 (i : Nat) : Nat := if i < 1163 then b83 i else b90 i
private def b66 (i : Nat) : Nat := if i < 1057 then b67 i else b82 i
private def b101 (i : Nat) : Nat := [0x70d8159cc010126,0x7258159cc010126,0x7318159cc010126,0x18159cc010126,0x18159cc010006,0x701ab604c010166,0x709ab604c010166,0x725ab604c010166,0x1ab604c010166,0x6ad81500c0100c4,0x6ad81500c010006,0x1ab604c010006,0x604c010006,0x181300a010000,0x181300a310005,0x181300a310000,0x604c010000,0x1c1684c010000,0x1ca684c010000,0x1cc684c01000f,0x1cc684c010000,0x684c010000,0x1c1580c0101c8,0x70569514c0101c8,0x1c15a4c0101c8,0x704c0101c8].getD (i-1269) 0
private def b102 (i : Nat) : Nat := [0x1c1684c010008,0x705ab608c010168,0x1c16acc010168,0x705ab520c0101a8,0x705ab520c010008,0x1c16acc010008,0x704c010008,0x704e3300a010005,0x7054538cc010125,0x7054538cc010005,0x1c138cc010005,0x704e33008210000,0x7054438cc010006,0x7054438cc010000,0x1c138cc010000,0x1c149cc010009,0x1c149cc010000,0x705a738cc010005,0x1c169cc010005,0x1c169cc010000,0x704c010000,0xc010000,0x12010002,0x480c110000,0x1c05852010169,0x1c55852010169].getD (i-1295) 0
private def b100 (i : Nat) : Nat := if i < 1295 then b101 i else b102 i
private def b104 (i : Nat) : Nat := [0x1c65852010169,0x731a05852010169,0x1cc5852010169,0x5852010169,0x701615112010126,0x731615112010126,0x1615112010126,0x58544480a010009,0x715615112010009,0x1615112010009,0x7158a5852010124,0x7318a5852010124,0x18a5852010124,0x18a5852010009,0x5852010009,0x715615212010104,0x731615212010104,0x1615212010104,0x1615212010004,0x1615212010000,0x701885852010168,0x715885852010168,0x719885852010168,0x731885852010168,0x1885852010168,0x1885852010008].getD (i-1321) 0
private def b105 (i : Nat) : Nat := [0x1885852010000,0x5852010000,0x1c06052010189,0x1c36052010189,0x1c66052010189,0x6052010189,0x1815852010009,0x7318158d2010125,0x18158d2010125,0x6918158d2010009,0x18158d2010009,0x6052010009,0x701814810410186,0x70d814810410186,0x719814810410186,0x725814810410186,0x1814810410186,0x1814810410006,0x1814810410000,0x1886052010000,0x701a86052010188,0x719a86052010188,0x1a86052010188,0x6a1815a52010008,0x1a86052010008,0x1a86052010000,0x6052010000].getD (i-1347) 0
private def b103 (i : Nat) : Nat := if i < 1347 then b104 i else b105 i
private def b99 (i : Nat) : Nat := if i < 1321 then b100 i else b103 i
private def b108 (i : Nat) : Nat := [0x12010000,0x14010002,0x1c0605401000c,0x1c6605401000c,0x605401000c,0x7318158d4010000,0x18158d4010000,0x701815a54010124,0x729815a54010124,0x731815a54010124,0x1815a54010124,0x605695010610104,0x605695010610004,0x1815a54010004,0x60569500a310005,0x60569500a310000,0x1815a54010000,0x701ab6054010000,0x1ab6054010000,0x6054010000,0x1c46854010000,0x1c96854010000,0x1ca6854010000,0x6854010000,0x14010000,0x16010002].getD (i-1374) 0
private def b109 (i : Nat) : Nat := [0x580a110000,0x5812110000,0x1c16856010000,0x1ca6856010000,0x1cc6856010000,0x6856010000,0x7056010000,0x16010000,0x18010002,0x600a110000,0x600c110000,0x6012110000,0x6014110000,0x7058010000,0x18010000,0x1a010002,0x680a110000,0x680c110000,0x6814110000,0x6816110000,0x1a010000,0x1c010002,0x700a110000,0x700c110000,0x7016110000,0x7018110000,0x1c010000].getD (i-1400) 0
private def b107 (i : Nat) : Nat := if i < 1400 then b108 i else b109 i
private def b111 (i : Nat) : Nat := [0x10000,0x725c1694c220081,0x1c9704c220081,0x1cc704c220081,0x704c220081,0x70569518e220081,0x1c1518e220081,0x704e220081,0x1c16ad4220081,0x7054220081,0x1c1588e520081,0x705625152720081,0x1c15894520081,0x7056220081,0x709c16954620081,0x709c16956620081,0x1c2705a520081,0x709c16a1a520081,0x1c5709c16a14620081,0x1c6715c2705a820081,0x715c2705a820081,0x1c2705a820081,0x709c16a54820081,0x1c2705a920081,0x1c2705ab20081,0x709c120081].getD (i-1427) 0
private def b112 (i : Nat) : Nat := [0x1c120081,0x1c220081,0x714c120081,0x714c220081,0x7150620081,0x1c97154620081,0x7154620081,0x1c55994620081,0x1c55994820081,0x1c57058a5992520081,0x1c57098a5992520081,0x7158a5992520081,0x1c56296620081,0x1ca7156620081,0x7156620081,0x1c97158620081,0x7158620081,0x1c67156720081,0x1c67158720081,0x719c520081,0x1c520081,0x718e120081,0x718e220081,0x718e520081,0x1c659d4520081,0x7196720081,0x1c661d6520081].getD (i-1453) 0
private def b110 (i : Nat) : Nat := if i < 1453 then b111 i else b112 i
private def b106 (i : Nat) : Nat := if i < 1427 then b107 i else b110 i
private def b98 (i : Nat) : Nat := if i < 1374 then b99 i else b106 i
private def b116 (i : Nat) : Nat := [0x1c661d6720081,0x7198720081,0x1c620081,0x7212520081,0x7216920081,0x1c97214120081,0x1c97214220081,0x1c97214520081,0x1c97218a20081,0x725c820081,0x1c820081,0x7254120081,0x7254220081,0x7254520081,0x7254620081,0x7254820081,0x7258a20081,0x1ca7256120081,0x1ca7256220081,0x729c920081,0x1c920081,0x7296120081,0x7296220081,0x7296520081,0x7296620081,0x7296920081].getD (i-1480) 0
private def b117 (i : Nat) : Nat := [0x1ca20081,0x1cc20081,0x20081,0x704a320061,0x1c5304a320061,0x1c5418a320061,0x725c5518a320061,0x1c5518a320061,0x71566520a320061,0x715c162966494a320061,0x1c562966494a320061,0x7158a598a320061,0x729c5598a320061,0x1c5598a320061,0x715865a4a320061,0x1c5618a320061,0x719c559ca320061,0x719c561ca320061,0x1c6714a320061,0x714a320061,0x1c6384a320061,0x1c6394a320061,0x71967514a320061,0x1c659ca320061,0x71987594a320061,0x7198759ca320061,0x1c661ca320061].getD (i-1506) 0
private def b115 (i : Nat) : Nat := if i < 1506 then b116 i else b117 i
private def b119 (i : Nat) : Nat := [0x718a320061,0x1c8494a320061,0x1c85a4a320061,0x725c8504a320061,0x725c8514a320061,0x725c8628a320061,0x1c9720a320061,0x720a320061,0x1c9504a320061,0x1c9514a320061,0x1c9518a320061,0x1c9520a320061,0x1c9628a320061,0x729c9584a320061,0x1ca724a320061,0x724a320061,0x1ca584a320061,0x1ca594a320061,0x1ca598a320061,0x1ca5a4a320061,0x728a320061,0x730a320061,0xa320061,0x1c1588a320161,0x1c2588a320161,0x1c3588a320161].getD (i-1533) 0
private def b120 (i : Nat) : Nat := [0x1c8588a320161,0x725c8588a320161,0x1c9588a320161,0x1cc588a320161,0x588a320161,0x7058a588a320141,0x7098a588a320141,0x70d8a588a320141,0x7218a588a320141,0x7318a588a320141,0x18a588a320141,0x7258a588a320001,0x18a588a320001,0x1ca588a320001,0x588a320001,0x1c8608a320181,0x72582520a320181,0x1ca72582418a320181,0x729c9608a320181,0x1c9608a320181,0x1ca68982304a320181,0x729a2608a320181,0x1ca608a320181,0x608a320181,0x182588a320001,0x1825a4a320001,0x721ab608a320161].getD (i-1559) 0
private def b118 (i : Nat) : Nat := if i < 1559 then b119 i else b120 i
private def b114 (i : Nat) : Nat := if i < 1533 then b115 i else b118 i
private def b123 (i : Nat) : Nat := [0x1c9721ab608a320161,0x725ab608a320161,0x1ab608a320161,0x6ad82520a320001,0x1ab608a320001,0x608a320001,0x1c2688a3201a1,0x1c9688a3201a1,0x1ca688a3201a1,0x688a3201a1,0x1a2608a320001,0x1a2628a320001,0x1cc688a320001,0x688a320001,0x708a320001,0xa320001,0x1c15890320101,0x1c27050320101,0x7050320101,0x1c26a50320101,0x7090320101,0x1c57090320101,0x7150320101,0x1c648d0320101,0x725c65150320101,0x1c97190320101].getD (i-1586) 0
private def b124 (i : Nat) : Nat := [0x7190320101,0x1c95050320101,0x1c95150320101,0x1c95190320101,0x1c96290320101,0x1ca7250320101,0x7250320101,0x1ca5890320101,0x1ca5950320101,0x1ca5a50320101,0x7290320101,0x7310320101,0x10320101,0x70903384a3200e1,0x1c240ce1200e1,0x1c240ce120001,0x7158640ce120061,0x1c540ce120061,0x1c540ce120001,0x1c640ce120061,0x1c640ce120001,0x7216940ce120001,0x1c9721ab40ce120161,0x725c840ce120161,0x1c97218a40ce120001,0x725c840ce120001,0x1c840ce120001].getD (i-1612) 0
private def b122 (i : Nat) : Nat := if i < 1612 then b123 i else b124 i
private def b126 (i : Nat) : Nat := [0x725c840ce120161,0x731c940ce120161,0x1c940ce120161,0x7254840ce120001,0x7258a40ce120001,0x729c940ce120181,0x729c940ce120001,0x1c940ce120001,0x729c240ce120181,0x729c540ce120181,0x729c940ce120181,0x1ca40ce120181,0x7296240ce120001,0x7296540ce120001,0x7296940ce120001,0x1ca40ce120001,0x1cc40ce120001,0x40ce120001,0x7056249d03200e1,0x709c149d03200e1,0x1c149d03200e1,0x709c149d03200e1,0x1c249d03200e1,0x1c549d03200e1,0x7254549d03200e1,0x7258a49d03200e1].getD (i-1639) 0
private def b127 (i : Nat) : Nat := [0x729c949d03200e1,0x1c949d03200e1,0x7296249d03200e1,0x7296949d03200e1,0x1ca49d03200e1,0x1cc49d03200e1,0x49d03200e1,0x7158649d0320181,0x7258649d0320181,0x18649d0320181,0x18649d0320001,0x49d0320001,0x1c159d0320161,0x1c559d0320161,0x719c559d0320161,0x1c659d0320161,0x725c859d0320161,0x1c859d0320161,0x1c961d6740cc120161,0x1cc7256740cc120161,0x7256740cc120161,0x725c659d0320161,0x1c959d0320161,0x1cc59d0320161,0x59d0320161,0x705675150320061,0x715675150320061].getD (i-1665) 0
private def b125 (i : Nat) : Nat := if i < 1665 then b126 i else b127 i
private def b121 (i : Nat) : Nat := if i < 1639 then b122 i else b125 i
private def b113 (i : Nat) : Nat := if i < 1586 then b114 i else b121 i
private def b97 (i : Nat) : Nat := if i < 1480 then b98 i else b113 i
private def b65 (i : Nat) : Nat := if i < 1269 then b66 i else b97 i
private def b1 (i : Nat) : Nat := if i < 846 then b2 i else b65 i
private def b134 (i : Nat) : Nat := [0x719675150320061,0x721675150320061,0x725675150320061,0x731675150320061,0x1675150320061,0x1675150320001,0x7058a59d0320141,0x7318a59d0320141,0x18a59d0320141,0x18a59d0320001,0x59d0320001,0x1c261d0320181,0x1c661d0320181,0x1c861d0320181,0x1c961d4840cc120181,0x1ca7258740cc120181,0x7258740cc120181,0x725875190320181,0x725c661d0320181,0x1c961d0320181,0x729a761d0320181,0x1ca61d0320181,0x61d0320181,0x61d8658d0320161,0x18758d0320161,0x18758d0320001].getD (i-1692) 0
private def b135 (i : Nat) : Nat := [0x719875950320061,0x725875950320061,0x731875950320061,0x1875950320061,0x1875950320001,0x18759d0320001,0x1875a50320001,0x721ab61d0320001,0x725ab61d0320161,0x725ab61d0320001,0x1ab61d0320001,0x61d0320001,0x1c569d0320061,0x1c569d0320001,0x1c969d0320001,0x1ca69d0320001,0x69d0320001,0x10320001,0x1c148cc220121,0x7052320121,0x1c348ce120121,0x70d2320121,0x1c548cc220121,0x1c56892320121,0x7152320121,0x729c661d2320121].getD (i-1718) 0
private def b133 (i : Nat) : Nat := if i < 1718 then b134 i else b135 i
private def b137 (i : Nat) : Nat := [0x1ca7192320121,0x7192320121,0x1ca5852320121,0x1ca5952320121,0x1ca5992320121,0x7292320121,0x7312320121,0x12320121,0x48d0320001,0x48d0620001,0x1c36212320181,0x1c66212320181,0x1c96212320181,0x729a26212320181,0x729a86212320181,0x1ca6212320181,0x6212320181,0x1885952320061,0x1885952320001,0x70dab6212320161,0x1ab6212320161,0x6ad885192320001,0x1ab6212320001,0x6212320001,0x1c56a12320061,0x1c56a12320001].getD (i-1744) 0
private def b138 (i : Nat) : Nat := [0x1c86a12320001,0x1ca6a12320001,0x1cc6a12320001,0x6a12320001,0x1c848ce1200e1,0x1c848ce120001,0x721a250523200e1,0x1c850523200e1,0x1c85052320001,0x1c85852320061,0x1c85852320001,0x7212320001,0x12320001,0x1c258cc120161,0x7096320161,0x1c358d2520161,0x70d6320161,0x7156320161,0x1c861d6320161,0x7216320161,0x1c958d0320161,0x1c97216320161,0x7256320161,0x7316320161,0x16320161,0x7096350525201e1,0x1c258d41201e1].getD (i-1770) 0
private def b136 (i : Nat) : Nat := if i < 1770 then b137 i else b138 i
private def b132 (i : Nat) : Nat := if i < 1744 then b133 i else b136 i
private def b141 (i : Nat) : Nat := [0x1c258d4120001,0x1c558d4120001,0x7218758d4120061,0x1c858d4120061,0x1c858d4120001,0x72563504e2200c1,0x1c958d41200c1,0x1c958d4120001,0x1cc58d4120001,0x58d4120001,0x1c258d4620101,0x1c358d4620101,0x1c558d4620101,0x1c958d4620101,0x1ca58d4620101,0x1cc58d4620101,0x58d4620101,0x163518e220001,0x7098758d4620121,0x7158758d4620121,0x7258758d4620121,0x7298758d4620121,0x7318758d4620121,0x18758d4620121,0x18758d4620001,0x58d4620001].getD (i-1797) 0
private def b142 (i : Nat) : Nat := [0x1c26296320141,0x1c36296320141,0x1c86296320141,0x1cc6296320141,0x6296320141,0x7098a58d25200e1,0x7218a58d25200e1,0x7318a58d25200e1,0x18a58d25200e1,0x1c86298658d2520101,0x1cc6298658d2520101,0x6298658d2520101,0x6298658d2520001,0x18a58d2520001,0x1c96296320001,0x6296320001,0x1ca58cc120061,0x1ca58cc120001,0x7296320001,0x16320001,0x1c160cc220181,0x7058320181,0x7158320181,0x7198320181,0x7218320181,0x1c960d4620181,0x1c960d4820181].getD (i-1823) 0
private def b140 (i : Nat) : Nat := if i < 1823 then b141 i else b142 i
private def b144 (i : Nat) : Nat := [0x1ca7258320181,0x7258320181,0x1ca68d8320181,0x1ca69d8320181,0x7298320181,0x18320181,0x1c660d6120001,0x1c860d6120001,0x725835854820061,0x7258a60d6120061,0x1c960d6120061,0x1c960d6120001,0x1cc60d6120001,0x60d6120001,0x60d6320001,0x1c160d6620101,0x1c560d6620101,0x1c860d6620101,0x1ca60d6620101,0x1cc60d6620101,0x60d6620101,0x70583598e520121,0x71583598e520121,0x72983598e520121,0x73183598e520121,0x183598e520121].getD (i-1850) 0
private def b145 (i : Nat) : Nat := [0x1c162183598e520001,0x1c562183598e520001,0x1cc62183598e520001,0x62183598e520001,0x183598e520001,0x1835992720001,0x18359d6620001,0x715a760d6620121,0x729a760d6620121,0x1a760d6620121,0x69d835994820001,0x1a760d6620001,0x60d6620001,0x1c160d6720121,0x1c560d6720121,0x1c660d6720121,0x1c960d6720121,0x1cc60d6720121,0x60d6720121,0x18359d0320001,0x1c860d6720001,0x60d6720001,0x60d6920001,0x1c56ad8320161,0x1c86ad8320161,0x1c96ad8320161,0x6ad8320161].getD (i-1876) 0
private def b143 (i : Nat) : Nat := if i < 1876 then b144 i else b145 i
private def b139 (i : Nat) : Nat := if i < 1850 then b140 i else b143 i
private def b131 (i : Nat) : Nat := if i < 1797 then b132 i else b139 i
private def b149 (i : Nat) : Nat := [0x715ab60d4520001,0x1ab60d4520001,0x1ab60d4820001,0x6ad8320001,0x18320001,0x705a320061,0x1c168ce220001,0x1c168d4220001,0x705a320001,0x70da320001,0x719a320001,0x725a320001,0x729a320001,0x731a320001,0x1a320001,0x1c3394c120061,0x1c3594c120061,0x70cc120061,0x1c3308c120001,0x1c3508c120101,0x1c3508c120001,0x1c3708c120001,0x70cc120001,0x1c3508e1200e1,0x1c3588e1200e1,0x70ce1200e1].getD (i-1903) 0
private def b150 (i : Nat) : Nat := [0x1c3518e120121,0x1c3518e120001,0x70ce120001,0x70d8120061,0x1c3604c220121,0x1c3604c220001,0x70d8120001,0x70da120061,0x1c3684e2200c1,0x1c3684e220001,0x1c36854220181,0x1c36854220001,0x70da120001,0x1c320001,0x20001,0xa020002,0x584a020004,0x183584a020000,0x584a020000,0x604a020004,0x18158ca020000,0x1a3604a020000,0x604a020000,0x684a020004,0x1a160ca020000,0x1c3684a020000,0x684a020000].getD (i-1929) 0
private def b148 (i : Nat) : Nat := if i < 1929 then b149 i else b150 i
private def b152 (i : Nat) : Nat := [0x704a020000,0xa020000,0x10020004,0x1c148d0020103,0x1c548d0020103,0x1c648d0020103,0x7258a48d0020103,0x729c948d0020103,0x1c948d0020103,0x7296148d0020103,0x7296548d0020103,0x7296948d0020103,0x1ca48d0020103,0x1cc48d0020103,0x48d0020103,0x7052748d00200e3,0x7152748d00200e3,0x1c96292748d00200e3,0x1ca7252748d00200e3,0x7252748d00200e3,0x1ca5852748d00200e3,0x1ca5a52748d00200e3,0x7292748d00200e3,0x7312748d00200e3,0x12748d00200e3,0x12748d0020003].getD (i-1956) 0
private def b153 (i : Nat) : Nat := [0x7058748d0020183,0x7198748d0020183,0x7218748d0020183,0x7258748d0020183,0x7298748d0020183,0x18748d0020183,0x1c86ad8748d0020163,0x6ad8748d0020163,0x6ad8748d0020003,0x18748d0020003,0x729a748d0020003,0x1a748d0020003,0x48d0020003,0x715a248d00201a8,0x1a248d00201a8,0x6892748d002000d,0x1a248d002000d,0x1a248d0020000,0x48d0020000,0x1c168d00201ed,0x1c168d002000d,0x1c168d0020000,0x1c368d0020000,0x1cc68d0020000,0x68d0020000,0x1c368d00200c2,0x1c36ad00200c2].getD (i-1982) 0
private def b151 (i : Nat) : Nat := if i < 1982 then b152 i else b153 i
private def b147 (i : Nat) : Nat := if i < 1956 then b148 i else b151 i
private def b156 (i : Nat) : Nat := [0x70d00200c2,0x70d65400e2200e2,0x1c359500200e2,0x1c35950020002,0x70d0020002,0x70d81400c220106,0x1c36050020106,0x1c36050020006,0x1c36050020000,0x70d0020000,0x10020000,0x12020004,0x4810320000,0x1c258d2020169,0x1c358d2020169,0x71563480c120169,0x1c558d2020169,0x1cc58d2020169,0x58d2020169,0x1635192020009,0x72963480e220122,0x72963480e220009,0x1ca58d2020009,0x58d2020009,0x1634810320000,0x72163480c120103].getD (i-2009) 0
private def b157 (i : Nat) : Nat := [0x72163480c120008,0x1c858d2020008,0x1c858d2020000,0x58d2020000,0x1c36a520201a2,0x70d20201a2,0x70dc2480c1201a9,0x1c3480c1201a9,0x1c3480c12000d,0x1c3685202000d,0x70d202000d,0x1c360120394c120009,0x70d80480c120009,0x70d80480c120000,0x1c36012020000,0x1c36052020163,0x1c36052020003,0x1c36052020000,0x70d2020000,0x12020000,0x16020004,0x580a320000,0x5812320000,0x1c060d6020163,0x1c160d6020163,0x1c560d6020163,0x1c860d6020163].getD (i-2035) 0
private def b155 (i : Nat) : Nat := if i < 2035 then b156 i else b157 i
private def b159 (i : Nat) : Nat := [0x1c960d6020163,0x1cc60d6020163,0x60d6020163,0x1835814620103,0x1835814620003,0x7018a60d6020143,0x7058a60d6020143,0x7218a60d6020143,0x7318a60d6020143,0x18a60d6020143,0x6298358125200e3,0x629835812520003,0x7258a60d6020003,0x18a60d6020003,0x60d6020003,0x721836096020162,0x725836096020162,0x731836096020162,0x1836096020162,0x1c8629836096020142,0x1cc629836096020142,0x629836096020142,0x1c9629836096020002,0x629836096020002,0x1836096020002,0x1836096020000].getD (i-2062) 0
private def b160 (i : Nat) : Nat := [0x60d6020000,0x1c068d602000b,0x1c168d602000b,0x68d602000b,0x1a35814220000,0x68d6020000,0x16020000,0x18020004,0x600a320000,0x6016320000,0x1c668d8020003,0x1c968d8020003,0x1cc68d8020003,0x68d8020003,0x70da3600e220189,0x725a3600e220189,0x1a3600e220189,0x68d80400e22000c,0x1a3600e22000c,0x1a3600e220000,0x70da3601422000c,0x719a3601422000c,0x1a3601422000c,0x68d805814220000,0x1a36014220000,0x725a36898020002,0x1a36898020002].getD (i-2088) 0
private def b158 (i : Nat) : Nat := if i < 2088 then b159 i else b160 i
private def b154 (i : Nat) : Nat := if i < 2062 then b155 i else b158 i
private def b146 (i : Nat) : Nat := if i < 2009 then b147 i else b154 i
private def b130 (i : Nat) : Nat := if i < 1903 then b131 i else b146 i
private def b165 (i : Nat) : Nat := [0x1a36898020000,0x68d8020000,0x1c3600c2200c2,0x1c360106200c2,0x1c360146200c2,0x70d80200c2,0x1c3600a320002,0x1c3600e520002,0x1c36012520002,0x70d8020002,0x1c3600c120000,0x70d816016920003,0x1c36058020003,0x70d81600c220000,0x1c36058020000,0x70d8020000,0x18020000,0x1a020004,0x680a320000,0x6810320000,0x6816320000,0x6818320000,0x70da0594e2200e2,0x1c3680e2200e2,0x1c3680e220002,0x1c368162201a2].getD (i-2115) 0
private def b166 (i : Nat) : Nat := [0x1c36816220002,0x1c3709a020002,0x70da020002,0x1c3680e120006,0x1c3680e120000,0x1c3685a020000,0x70da020000,0x1a020000,0x700c120003,0x700e120003,0x7014120003,0x7016120003,0x705c020003,0x1c020003,0x700c220004,0x1c048cc220000,0x1c060cc220000,0x700c220000,0x700e220004,0x1c068ce220000,0x700e220000,0x7018220000,0x701a220000,0x1c020000,0x20000,0x704c2280a1].getD (i-2141) 0
private def b164 (i : Nat) : Nat := if i < 2141 then b165 i else b166 i
private def b168 (i : Nat) : Nat := [0x70506280a1,0x70546280a1,0x721c161969280a1,0x1c870586280a1,0x70586280a1,0x1c6705a9280a1,0x719c1280a1,0x1c1280a1,0x708a0184a1,0x708e1280a1,0x1c259961280a1,0x70961280a1,0x1c26ad81280a1,0x70981280a1,0x709c1280a1,0x1c2280a1,0x1c3280a1,0x718e1280a1,0x718e2280a1,0x718e3280a1,0x71967280a1,0x1c661d67280a1,0x71987280a1,0x1c6280a1,0x72121280a1,0x72123280a1].getD (i-2167) 0
private def b169 (i : Nat) : Nat := [0x72169280a1,0x1c972142280a1,0x1c97218a280a1,0x725c8280a1,0x1c8280a1,0x72542280a1,0x72546280a1,0x72548280a1,0x7258a280a1,0x729c9280a1,0x1c9280a1,0x1ca280a1,0x1cc280a1,0x280a1,0xa020801,0x1c1388c428081,0x1c1588c428081,0x7058249cc428081,0x1c1608c428081,0x704c428081,0x708c428081,0x1c6384c428081,0x1c6388c428081,0x1c659cc428081,0x1c661cc428081,0x718c428081,0x1c85a4c428081].getD (i-2193) 0
private def b167 (i : Nat) : Nat := if i < 2193 then b168 i else b169 i
private def b163 (i : Nat) : Nat := if i < 2167 then b164 i else b167 i
private def b172 (i : Nat) : Nat := [0x725c8628c428081,0x1c9720c428081,0x720c428081,0x1c9518c428081,0x1c9520c428081,0x1c9628c428081,0x1ca724c428081,0x724c428081,0x728c428081,0x730c428081,0xc428081,0x310a018401,0x1c148cc428121,0x1c348cc428121,0x71923388c428121,0x1c648cc428121,0x1ca48cc428121,0x1cc48cc428121,0x48cc428121,0x7258848cc428181,0x7298848cc428181,0x18848cc428181,0x6ad8848cc428161,0x6ad8848cc428001,0x18848cc428001,0x721a848cc428001].getD (i-2220) 0
private def b173 (i : Nat) : Nat := [0x729a848cc428001,0x731a848cc428001,0x1a848cc428001,0x1c848cc428001,0x48cc428001,0x1c260cc428181,0x1c460cc428181,0x1c660cc428181,0x1c960cc428181,0x1ca60cc428181,0x60cc428181,0x18359cc428001,0x709ab60cc428161,0x711ab60cc428161,0x725ab60cc428161,0x1ab60cc428161,0x1ab60d44310a020901,0x6ad83510c428101,0x6ad83510c428001,0x1ab60cc428001,0x60cc428001,0x1c368cc428001,0x1ca68cc428001,0x1cc68cc428001,0x68cc428001,0x70cc428001,0xc428001].getD (i-2246) 0
private def b171 (i : Nat) : Nat := if i < 2246 then b172 i else b173 i
private def b175 (i : Nat) : Nat := [0x1c15190428101,0x7050428101,0x1c26050428101,0x1c27050428101,0x7090428101,0x70d0428101,0x1c670d0428101,0x7190428101,0x1c95190428101,0x1c96290428101,0x1ca7250428101,0x7250428101,0x7290428101,0x7310428101,0x10428101,0x410e128001,0x104388e128001,0x731a1410e228001,0x1a1410e228001,0x1c1410e228001,0x410e228001,0x709c149d04280e1,0x1c149d04280e1,0x70dc249d04280e1,0x1c249d04280e1,0x1c349d04280e1].getD (i-2273) 0
private def b176 (i : Nat) : Nat := [0x7258a49d04280e1,0x729c949d04280e1,0x1c949d04280e1,0x1ca49d04280e1,0x1cc49d04280e1,0x49d04280e1,0x49d0428001,0x1c961d0428181,0x1ca61d0428181,0x61d0428181,0x7298758d0428001,0x7318758d0428001,0x18758d0428001,0x725ab61d0428161,0x1ab61d0428161,0x1ab61d0428001,0x61d0428001,0x1c369d0428001,0x1ca69d0428001,0x69d0428001,0x10428001,0x1c1490a020921,0x1c1490c228121,0x1c15092428121,0x1c16092428121,0x709c158d2428121,0x1c27052428121].getD (i-2299) 0
private def b174 (i : Nat) : Nat := if i < 2299 then b175 i else b176 i
private def b170 (i : Nat) : Nat := if i < 2273 then b171 i else b174 i
private def b162 (i : Nat) : Nat := if i < 2220 then b163 i else b170 i
private def b180 (i : Nat) : Nat := [0x7052428121,0x1c27052428121,0x7092428121,0x1c4490a020921,0x1c4490c228121,0x7112428121,0x1c67052428121,0x1ca7192428121,0x7192428121,0x7292428121,0x7312428121,0x12428121,0x721614910228161,0x731614910228161,0x1614910228161,0x729614910228001,0x1614910228001,0x1c14910228001,0x4910228001,0x4910428001,0x4910628001,0x70548490c428101,0x1c15212428101,0x709665212428101,0x1c25212428101,0x1c95212428101].getD (i-2326) 0
private def b181 (i : Nat) : Nat := [0x1ca5212428101,0x1cc5212428101,0x5212428101,0x70548490e328061,0x72148490e328061,0x72548490e328061,0x72948490e328061,0x73148490e328061,0x148490e328061,0x70948490e328001,0x148490e328001,0x705a752124281a1,0x725a752124281a1,0x1a752124281a1,0x1a75212428001,0x5212428001,0x1c16212428181,0x1c96212428181,0x1ca6212428181,0x6212428181,0x731885992428001,0x1885992428001,0x705ab6212428161,0x1ab6212428161,0x1ab6212428001,0x6212428001,0x709a8490e128001].getD (i-2352) 0
private def b179 (i : Nat) : Nat := if i < 2352 then b180 i else b181 i
private def b183 (i : Nat) : Nat := [0x1c26a12428001,0x1c46a12428001,0x1c66a12428001,0x1c86a12428001,0x1ca6a12428001,0x1cc6a12428001,0x6a12428001,0x1c85092428101,0x1c86292428101,0x7212428101,0x1c8490e128001,0x1c8490e328001,0x72167490a020961,0x1c859d2428161,0x1c859d2428001,0x7212428001,0x12428001,0x1c47054428141,0x7054428141,0x70d44388c428141,0x1c3510e228141,0x70d625854428141,0x1c35894428141,0x70d4428141,0x1c4510e228141,0x71181510e328141].getD (i-2379) 0
private def b184 (i : Nat) : Nat := [0x1c4510e328141,0x7114428141,0x1c870d4428141,0x1c87114428141,0x1cc7214428141,0x7214428141,0x7314428141,0x14428141,0x70d6251121280e1,0x1c351121280e1,0x1c35112128001,0x711665112128101,0x1c45112128101,0x1c45112128001,0x1c85112128061,0x1c85112128001,0x1c95112128001,0x1ca5112128001,0x1cc5112128001,0x5112128001,0x5112428001,0x5112728001,0x70da96194428061,0x1c36a54428061,0x70da9510e2280e1,0x70da9510e228001,0x1c36a54428001].getD (i-2405) 0
private def b182 (i : Nat) : Nat := if i < 2405 then b183 i else b184 i
private def b178 (i : Nat) : Nat := if i < 2379 then b179 i else b182 i
private def b187 (i : Nat) : Nat := [0x1c96a54428001,0x1cc6a54428001,0x6a54428001,0x1c9510c4281e1,0x1c951106281e1,0x72544281e1,0x1cc7254428001,0x7254428001,0x14428001,0x1c67058428181,0x7058428181,0x70d8428181,0x7198428181,0x1c96110428181,0x7258428181,0x7298428181,0x18428181,0x1c36116128001,0x729c96116128121,0x1c96116128121,0x1c96116128001,0x1ca6116128001,0x1cc6116128001,0x6116128001,0x1845896128001,0x1a16116228001].getD (i-2432) 0
private def b188 (i : Nat) : Nat := [0x1c16116228001,0x6116228001,0x1c66116628001,0x1cc6116628001,0x6116628001,0x6116728001,0x1c36ad8428161,0x1c96ad8428161,0x6ad8428161,0x1ab6114628001,0x6ad8428001,0x18428001,0x705a428061,0x1c1690a020801,0x1c1690c228001,0x1c16910228001,0x1c16914228001,0x1c16918228001,0x1c2705a428001,0x705a428001,0x709a428001,0x711a428001,0x719a428001,0x721a428001,0x729a428001,0x731a428001,0x1a428001].getD (i-2458) 0
private def b186 (i : Nat) : Nat := if i < 2458 then b187 i else b188 i
private def b190 (i : Nat) : Nat := [0x7118158d0228161,0x1c46050228161,0x7110228161,0x7110628161,0x1c46a18628161,0x711a828161,0x721c428161,0x1c428161,0x7114428001,0x7114828001,0x7118a28001,0x1c428001,0x28001,0xa010000,0xa020000,0xc028002,0x300a018400,0x484c028005,0x729c962124484c02800c,0x1c962124484c02800c,0x1ca62124484c02800c,0x62124484c02800c,0x1ab62124484c028000,0x62124484c028000,0x1ca6a124484c028000,0x1cc6a124484c028000].getD (i-2485) 0
private def b191 (i : Nat) : Nat := [0x6a124484c028000,0x72124484c028000,0x124484c028000,0x705a4484c0281a9,0x711a4484c0281a9,0x1a4484c0281a9,0x69181484c028009,0x731a4484c028009,0x1a4484c028009,0x1a4484c028000,0x1c4484c028000,0x484c028000,0x604c028185,0x181300a02080c,0x1a4604c02800c,0x604c02800c,0x18159cc028000,0x1ab604c028165,0x6ad81300a02080b,0x6ad84604c02800b,0x1ab604c02800b,0x6ad81500c028005,0x6ad81500c028000,0x1ab604c028000,0x604c028000,0x1c1684c028000,0x1c4684c028000].getD (i-2511) 0
private def b189 (i : Nat) : Nat := if i < 2511 then b190 i else b191 i
private def b185 (i : Nat) : Nat := if i < 2485 then b186 i else b189 i
private def b177 (i : Nat) : Nat := if i < 2432 then b178 i else b185 i
private def b161 (i : Nat) : Nat := if i < 2326 then b162 i else b177 i
private def b129 (i : Nat) : Nat := if i < 2115 then b130 i else b161 i
private def b197 (i : Nat) : Nat := [0x1c5684c028000,0x1ca684c028000,0x1cc684c028000,0x684c028000,0x704c028000,0xc028000,0x10028005,0x400a020000,0x4910028000,0x1c1691002800d,0x1c2691002800d,0x1c4691002800d,0x691002800d,0x1a46050028000,0x1a461d0028000,0x1cc6910028000,0x6910028000,0x7110028000,0x10028000,0x12028005,0x480a020000,0x480a020800,0x480c428000,0x4810428000,0x1ca5112028124,0x1cc5112028124].getD (i-2538) 0
private def b198 (i : Nat) : Nat := [0x5112028124,0x1444810628004,0x721a851120281a4,0x1a851120281a4,0x731a85112028004,0x1a85112028004,0x72144480a010004,0x1c85112028004,0x5112028004,0x144480a018400,0x1a351120281a9,0x68d44481062800d,0x1a3511202800d,0x731a35112028000,0x1a35112028000,0x70d444852028003,0x70d615112028103,0x70d615112028003,0x1c35112028003,0x70d44480a010000,0x1c35112028000,0x5112028000,0x1c36112028189,0x71984480e128189,0x1c66112028189,0x6112028189].getD (i-2564) 0
private def b196 (i : Nat) : Nat := if i < 2564 then b197 i else b198 i
private def b200 (i : Nat) : Nat := [0x1845852028009,0x1845992028009,0x6112028009,0x1844810428000,0x719a86112028000,0x1a86112028000,0x6112028000,0x7118148102281eb,0x1c460520281eb,0x1c461920281eb,0x71120281eb,0x1c470d202800b,0x711202800b,0x1c45112028000,0x711a0521202800d,0x1c4521202800d,0x711815212028007,0x711815212028000,0x1c45212028000,0x7112028000,0x12028000,0x14028005,0x500a020800,0x5012428000,0x1c0691402800c,0x1c06914028000].getD (i-2590) 0
private def b201 (i : Nat) : Nat := [0x1c16914028003,0x1c16914028000,0x6914028000,0x14028000,0x18028005,0x600a020000,0x600a020800,0x600c428000,0x6012428000,0x1c16918028000,0x1c66918028000,0x6918028000,0x18028000,0x1a028005,0x680a020000,0x680a020800,0x680c428000,0x6810428000,0x6814428000,0x6818428000,0x1c4680e2281e2,0x1c468102281e2,0x711a0281e2,0x1c4680a01840f,0x711a0484e2281e9,0x1c468121281e9,0x1c4681212800f].getD (i-2616) 0
private def b199 (i : Nat) : Nat := if i < 2616 then b200 i else b201 i
private def b195 (i : Nat) : Nat := if i < 2590 then b196 i else b199 i
private def b204 (i : Nat) : Nat := [0x711a02800f,0x1c470da028000,0x1c8711a028000,0x711a028000,0x1a028000,0x700a020169,0x700a020969,0x700c428169,0x7012428169,0x701a428169,0x1c028169,0x1c04910228164,0x1c06910228164,0x7010228164,0x1c0408a32800b,0x1c060d0228162,0x70183585022800b,0x1c060d022800b,0x701022800b,0x701042800b,0x701062800b,0x701a8281ab,0x1c06a1862800b,0x701a82800b,0x721c02800b,0x1c02800b].getD (i-2643) 0
private def b205 (i : Nat) : Nat := [0x7014028000,0x7014528000,0x7014828145,0x1c0520a02000a,0x1c0520a02080a,0x1c0520c42800a,0x1c0691482800a,0x701482800a,0x1c05212428000,0x7014828000,0x7018a28000,0x1c028000,0x28000,0x1c470562300c1,0x1c470582300c1,0x711c1300c1,0x1c8704e2300c1,0x1c870562300c1,0x721c1300c1,0x725c1300c1,0x731c1300c1,0x1c1300c1,0x729c2300c1,0x731c2300c1,0x1c2300c1,0x1c3300c1,0x1c4300c1].getD (i-2669) 0
private def b203 (i : Nat) : Nat := if i < 2669 then b204 i else b205 i
private def b207 (i : Nat) : Nat := [0x72121300c1,0x72124300c1,0x72169300c1,0x725c8300c1,0x1c8300c1,0x1c9300c1,0x1ca300c1,0x1cc300c1,0x300c1,0xc028c01,0x1c1494c020921,0x7052530121,0x1c2494c018521,0x1c25052530121,0x7092530121,0x1c3494c020921,0x70d2530121,0x1c5494c020921,0x1c56112530121,0x7152530121,0x7292530121,0x7312530121,0x12530121,0x4950230001,0x70548494c020901,0x1c15212530101].getD (i-2696) 0
private def b208 (i : Nat) : Nat := [0x70948494c018501,0x1c25212530101,0x1c35212530101,0x1c95212530101,0x1ca5212530101,0x1cc5212530101,0x5212530101,0x148494e330001,0x5212530001,0x1c56a125301a1,0x1c86a125301a1,0x6a125301a1,0x1a86112530001,0x1cc6a12530001,0x6a12530001,0x1c8494c018401,0x1c84952130001,0x1c85052530061,0x72141494c020801,0x1c85052530001,0x7212530001,0x12530001,0x1c15894530141,0x7054530141,0x1c2514c018541,0x7094530141,0x7114530141].getD (i-2722) 0
private def b206 (i : Nat) : Nat := if i < 2722 then b207 i else b208 i
private def b202 (i : Nat) : Nat := if i < 2696 then b203 i else b206 i
private def b194 (i : Nat) : Nat := if i < 2643 then b195 i else b202 i
private def b212 (i : Nat) : Nat := [0x7154530141,0x1c85894530141,0x1c859d4530141,0x7214530141,0x7314530141,0x14530141,0x5152130001,0x5152530001,0x5152730001,0x70569514c020921,0x1c15a54530121,0x1c25a54530121,0x1c55a54530121,0x1ca5a54530121,0x1cc5a54530121,0x5a54530121,0x705695150330061,0x715695150330061,0x721695150330061,0x725695150330061,0x729695150330061,0x731695150330061,0x1695150330061,0x1695150330001,0x1c85a54530001,0x5a54530001].getD (i-2749) 0
private def b213 (i : Nat) : Nat := [0x1c56a54530001,0x1c96a54530001,0x1cc6a54530001,0x6a54530001,0x7254530001,0x14530001,0x70d6530161,0x7116530161,0x7156530161,0x7256530161,0x7316530161,0x16530161,0x1c45954130001,0x1c55954130001,0x1c95954130001,0x1ca5954130001,0x1cc5954130001,0x5954130001,0x5954530001,0x5954830001,0x7296530001,0x16530001,0x1c1694e2301a1,0x705a5301a1,0x709a5301a1,0x715a5301a1,0x721a5301a1].getD (i-2775) 0
private def b211 (i : Nat) : Nat := if i < 2775 then b212 i else b213 i
private def b215 (i : Nat) : Nat := [0x725a5301a1,0x1a5301a1,0x1c26958130001,0x1c96958130001,0x6958130001,0x1a56092130001,0x1c16958230001,0x6958230001,0x6958730001,0x6958830001,0x731a530001,0x1a530001,0x714e2300a1,0x71502300a1,0x715a2300a1,0x715c2300a1,0x1c5300a1,0x714c020801,0x1c5510c018581,0x1c55112130181,0x1c57054430181,0x7154430181,0x1c559d4430001,0x1c56ad4430001,0x7154430001,0x7158430001].getD (i-2802) 0
private def b216 (i : Nat) : Nat := [0x1c530001,0x30001,0xc010000,0xc028000,0x12030006,0x480c028000,0x480c028c00,0x1c05952030169,0x1c35952030169,0x1c45952030169,0x1c55952030169,0x1cc5952030169,0x5952030169,0x1ca5952030009,0x5952030009,0x1654810330000,0x1655212030000,0x5952030000,0x7152030000,0x12030000,0x14030006,0x500c028000,0x500c028c00,0x1c16954030000,0x1c96954030000,0x6954030000,0x14030000].getD (i-2828) 0
private def b214 (i : Nat) : Nat := if i < 2828 then b215 i else b216 i
private def b210 (i : Nat) : Nat := if i < 2802 then b211 i else b214 i
private def b219 (i : Nat) : Nat := [0x16030006,0x580c028c00,0x5812530000,0x1c169560301ab,0x1c269560301ab,0x1c569560301ab,0x69560301ab,0x1a561d603000b,0x1a5621603000b,0x1cc695603000b,0x695603000b,0x1a55814030000,0x715a5581443000d,0x1a5581443000d,0x731a55814430000,0x1a55814430000,0x6956030000,0x7156030005,0x1c5580c020800,0x71560510c020802,0x715605110230082,0x715605110230002,0x715a25814430002,0x1c55814430002,0x71560510c018400,0x715605112130000].getD (i-2855) 0
private def b220 (i : Nat) : Nat := [0x715c15814430000,0x1c55814430000,0x1c56116030000,0x7156030000,0x16030000,0x1a030006,0x680c028000,0x680c028c00,0x6814530000,0x6816530000,0x1a030000,0x1c030002,0x700c018400,0x700c130000,0x7014130000,0x7018130000,0x1c030000,0x30000,0x7050030901,0x705a35894240101,0x1c15894240101,0x1c15954240101,0x7054240101,0x705845892340101,0x1c16116240101,0x7056240101,0x1c27058340101].getD (i-2881) 0
private def b218 (i : Nat) : Nat := if i < 2881 then b219 i else b220 i
private def b222 (i : Nat) : Nat := [0x709c140101,0x1c140101,0x1c260d2440101,0x1c97098340101,0x7098340101,0x1c37098440101,0x70dc240101,0x1c240101,0x1c36112340101,0x70d8440101,0x1c470d6940101,0x711c340101,0x1c340101,0x1c440101,0x1c540101,0x1c640101,0x1c940101,0x1ca40101,0x1cc40101,0x40101,0x10038801,0x10038c01,0x709c160d27400e1,0x1c270527400e1,0x70527400e1,0x709ab60d27400e1].getD (i-2908) 0
private def b223 (i : Nat) : Nat := [0x1c260d27400e1,0x1c370927400e1,0x70927400e1,0x1c370927400e1,0x70d27400e1,0x71127400e1,0x71527400e1,0x72527400e1,0x72927400e1,0x73127400e1,0x127400e1,0x49d0030401,0x49d0030801,0x1c15992740161,0x709c15992740161,0x1c25992740161,0x1c45992740161,0x1c55992740161,0x1cc5992740161,0x5992740161,0x18a5992740001,0x5992740001,0x1c36192740181,0x1c46192740181,0x1c56192740181,0x1c96192740181,0x6192740181].getD (i-2934) 0
private def b221 (i : Nat) : Nat := if i < 2934 then b222 i else b223 i
private def b217 (i : Nat) : Nat := if i < 2908 then b218 i else b221 i
private def b209 (i : Nat) : Nat := if i < 2855 then b210 i else b217 i
private def b193 (i : Nat) : Nat := if i < 2749 then b194 i else b209 i
private def b228 (i : Nat) : Nat := [0x1865992740001,0x1865a52740001,0x6192740001,0x12740001,0x1c259d0028561,0x1c26056740161,0x7096740161,0x70d6740161,0x7156740161,0x7196740161,0x7256740161,0x7316740161,0x16740161,0x59d4140001,0x1c259d45400a1,0x1c659d45400a1,0x1c959d45400a1,0x1cc59d45400a1,0x59d45400a1,0x709a459d45401a1,0x1a459d45401a1,0x1a459d4540001,0x59d4540001,0x1c26296740141,0x1c36296740141,0x1cc6296740141].getD (i-2961) 0
private def b229 (i : Nat) : Nat := [0x6296740141,0x6296740001,0x16740001,0x1c161d0030981,0x1c161d0038981,0x7058740181,0x7118740181,0x7158740181,0x7198740181,0x7258740181,0x7298740181,0x18740181,0x61d6140001,0x7058759500388a1,0x1c161d65400a1,0x1c661d65400a1,0x1c961d65400a1,0x1cc61d65400a1,0x61d65400a1,0x1a461d6540001,0x1c461d6540001,0x61d6540001,0x61d6740001,0x61d6940001,0x1c56ad8740001,0x1c96ad8740001].getD (i-2987) 0
private def b227 (i : Nat) : Nat := if i < 2987 then b228 i else b229 i
private def b231 (i : Nat) : Nat := [0x6ad8740001,0x18740001,0x1c169d00309a1,0x1c169d00389a1,0x705a7401a1,0x711a7401a1,0x715a7401a1,0x725a7401a1,0x729a7401a1,0x1a7401a1,0x69d8140001,0x705a76110038881,0x1c169d8440081,0x1c569d8440081,0x1c969d8440081,0x1ca69d8440081,0x69d8440081,0x1a76112340001,0x69d8440001,0x69d8740001,0x69d8a40001,0x1a740001,0x40001,0x10020000,0x10028000,0x12040002].getD (i-3013) 0
private def b232 (i : Nat) : Nat := [0x4810028400,0x4810030400,0x5852040008,0x1875852040000,0x5852040000,0x6052040008,0x1814810038c00,0x18159d2040000,0x6052040000,0x12040000,0x16040168,0x5810038c0b,0x581274000b,0x61d604000b,0x1c169d60401ab,0x1c469d60401ab,0x1c569d60401ab,0x69d60401ab,0x1a761d604000b,0x69d604000b,0x1604000b,0x5814240004,0x1605090038c00,0x1a35814240008,0x1a35814240000,0x5814240000,0x5814640000].getD (i-3039) 0
private def b230 (i : Nat) : Nat := if i < 3039 then b231 i else b232 i
private def b226 (i : Nat) : Nat := if i < 3013 then b227 i else b230 i
private def b235 (i : Nat) : Nat := [0x1c4629604000a,0x1c5629604000a,0x1cc629604000a,0x629604000a,0x18a5812740000,0x6296040000,0x16040000,0x18040008,0x6010038800,0x6010038c00,0x6012740000,0x6016740000,0x69d8040000,0x18040000,0x1a040008,0x6810038800,0x6810038c00,0x6816740000,0x6818740000,0x1a040000,0x40000,0x1c248001,0x70d20408a1,0x70d20418a1,0x1c370948480a1,0x1cc70d48480a1].getD (i-3066) 0
private def b236 (i : Nat) : Nat := [0x70d48480a1,0x70d88480a1,0x721c3480a1,0x1c3480a1,0x70d2020801,0x70d2031001,0x70d2041001,0x70d4448001,0x70d8448001,0x1c470d8a48121,0x711c348121,0x1c470d2041801,0x711c35212039461,0x711c35954848061,0x1c470d4848061,0x711c35212038801,0x711c35894848001,0x1c470d4848001,0x711c348001,0x1c348001,0x711c348161,0x1c57112040d61,0x1c57112041961,0x1c5711a848161,0x715c448161,0x731c448161,0x1c448161].getD (i-3092) 0
private def b234 (i : Nat) : Nat := if i < 3092 then b235 i else b236 i
private def b238 (i : Nat) : Nat := [0x7114448001,0x1c57114848081,0x1cc7114848081,0x7114848081,0x1c45212018401,0x1c45212028c01,0x1c470d4848001,0x7114848001,0x7118a48001,0x1c448001,0x71542480a1,0x71546480a1,0x71548480a1,0x7158a480a1,0x729c5480a1,0x1c5480a1,0x7152020801,0x7152031001,0x7152041001,0x7154448001,0x7158448001,0x715c448001,0x1c548001,0x1c648001,0x1c848001,0x1ca48001].getD (i-3119) 0
private def b239 (i : Nat) : Nat := [0x1cc48001,0x48001,0x12010000,0x12020000,0x12028000,0x12030000,0x12040000,0x14048002,0x5012018400,0x5012030400,0x5012038400,0x6054048189,0x181501204180c,0x1a8605404800c,0x605404800c,0x18158d4048005,0x7118158d4048000,0x18158d4048000,0x1ab6054048000,0x6054048000,0x68540481a9,0x1a15012040c0d,0x1a1501204180d,0x685404800d,0x1a16054048000,0x1a16214048000,0x1a16294048000].getD (i-3145) 0
private def b237 (i : Nat) : Nat := if i < 3145 then b238 i else b239 i
private def b233 (i : Nat) : Nat := if i < 3119 then b234 i else b237 i
private def b225 (i : Nat) : Nat := if i < 3066 then b226 i else b233 i
private def b243 (i : Nat) : Nat := [0x6854048000,0x14048000,0x709804800c,0x70d804800c,0x715804800c,0x721804800c,0x725804800c,0x729804800c,0x1804800c,0x1c36016248000,0x1c86016248000,0x1cc6016248000,0x6016248000,0x6016348000,0x6016648000,0x6016748000,0x1c56ad804800b,0x1c86ad804800b,0x6ad804800b,0x1ab6014248000,0x1ab6014848000,0x6ad8048000,0x18048000,0x701a048000,0x709a048000,0x70da048000].getD (i-3172) 0
private def b244 (i : Nat) : Nat := [0x711a048000,0x719a048000,0x721a048000,0x729a048000,0x731a048000,0x1a048000,0x1c048000,0x48000,0x1c150141,0x1c350141,0x1c450141,0x1c550141,0x1c650141,0x1c850141,0x1cc50141,0x50141,0x14048c01,0x14049001,0x14049c01,0x70d6950121,0x7116950121,0x7156950121,0x7316950121,0x16950121,0x5a54040801,0x5a54041801,0x1c46a169501a1].getD (i-3198) 0
private def b242 (i : Nat) : Nat := if i < 3198 then b243 i else b244 i
private def b246 (i : Nat) : Nat := [0x1c56a169501a1,0x1c86a169501a1,0x6a169501a1,0x711a861969500c1,0x721a861969500c1,0x731a861969500c1,0x1a861969500c1,0x6a1865a54028c01,0x1a86196950001,0x1cc6a16950001,0x6a16950001,0x7216950001,0x16950001,0x705a950001,0x715a950001,0x719a950001,0x725a950001,0x731a950001,0x1a950001,0x1c950001,0x50001,0x14010000,0x14028000,0x14030000,0x14048000,0x16050002].getD (i-3225) 0
private def b247 (i : Nat) : Nat := [0x5814018400,0x5814038400,0x68560501aa,0x1a15814049c0d,0x1c9685605000d,0x685605000d,0x1a160d6050005,0x685835814031000,0x1a160d6050000,0x1cc6856050000,0x6856050000,0x7056050000,0x16050000,0x701a05000d,0x70da05000d,0x711a05000d,0x721a05000d,0x725a05000d,0x1a05000d,0x1c06818250000,0x1c46818250000,0x1c86818250000,0x1cc6818250000,0x6818250000,0x6818350000,0x6818750000,0x6818850000].getD (i-3251) 0
private def b245 (i : Nat) : Nat := if i < 3251 then b246 i else b247 i
private def b241 (i : Nat) : Nat := if i < 3225 then b242 i else b245 i
private def b250 (i : Nat) : Nat := [0x731a050000,0x1a050000,0x1c050000,0x50000,0x1c158161,0x1c258161,0x1c458161,0x1c558161,0x1c658161,0x1c858161,0x1c958161,0x1cc58161,0x58161,0x16050801,0x16051001,0x16051801,0x16052001,0x7058a58141,0x7118a58141,0x7158a58141,0x7218a58141,0x7318a58141,0x18a58141,0x6296048401,0x6296049401,0x6296049c01].getD (i-3278) 0
private def b251 (i : Nat) : Nat := [0x7258a58001,0x18a58001,0x1ca58001,0x58001,0x16010000,0x16020000,0x16030000,0x16040000,0x16050000,0x18058002,0x6016018400,0x6016028400,0x6016048400,0x7058058000,0x18058000,0x1c058000,0x58000,0x1c160181,0x1c260181,0x1c360181,0x1c560181,0x1c660181,0x1c860181,0x1c960181,0x1ca60181,0x60181,0x18058801].getD (i-3304) 0
private def b249 (i : Nat) : Nat := if i < 3304 then b250 i else b251 i
private def b253 (i : Nat) : Nat := [0x18058c01,0x18059801,0x18059c01,0x1805a401,0x705ab60001,0x709ab60001,0x715ab60001,0x721ab60001,0x725ab60001,0x1ab60001,0x60001,0x18010000,0x18020000,0x18028000,0x18040000,0x18048000,0x18058000,0x709a060000,0x70da060000,0x719a060000,0x725a060000,0x729a060000,0x1a060000,0x60000,0x1c068000,0x1c268000].getD (i-3331) 0
private def b254 (i : Nat) : Nat := [0x1c368000,0x1c468000,0x1c668000,0x1c868000,0x1c968000,0x1ca68000,0x1cc68000,0x68000,0x1c018401,0x1c028401,0x1c030401,0x1c038401,0x1c050401,0x1c058401,0x1c060401,0x1c170001,0x70001,0x1c010000,0x1c020000,0x1c028000,0x1c030000,0x1c048000,0x1c050000,0x1c058000,0x1c068000,0x70000,0x0].getD (i-3357) 0
private def b252 (i : Nat) : Nat := if i < 3357 then b253 i else b254 i
private def b248 (i : Nat) : Nat := if i < 3331 then b249 i else b252 i
private def b240 (i : Nat) : Nat := if i < 3278 then b241 i else b248 i
private def b224 (i : Nat) : Nat := if i < 3172 then b225 i else b240 i
private def b192 (i : Nat) : Nat := if i < 2961 then b193 i else b224 i
private def b128 (i : Nat) : Nat := if i < 2538 then b129 i else b192 i
private def b0 (i : Nat) : Nat := if i < 1692 then b1 i else b128 i
private def m7 (i : Nat) : Nat := [0x1c,0x2004e,0x90,0x200d2,0x114,0x2014e,0x4004002018c,0xa00b,0x114,0x11,0x201d6,0x2004002014e,0x214,0x25a,0x20294,0x400202d2,0x18015,0x1401d,0x1a001,0x20396,0x1e005,0x20416,0x20040040020294,0x1e007,0x22011,0x2002b].getD (i-0) 0
private def m8 (i : Nat) : Nat := [0x20020020416,0x24003,0x26019,0x28027,0x2002002055a,0xa00800e008008002001c,0x594,0x5d8,0x20020616,0x114,0x1d6,0x2002014e,0x16045,0x214,0x396,0x20294,0x200400202d2,0x14045,0x18049,0x14053,0x396,0x416,0x20020020020020294,0x22047,0x2005f,0x20020416].getD (i-26) 0
private def m6 (i : Nat) : Nat := if i < 26 then m7 i else m8 i
private def m10 (i : Nat) : Nat := [0x2a045,0x2604f,0x2805d,0x2002002055a,0x600a00c006008002001c,0x650,0x692,0x206da,0x4002001c,0x650,0x2001c,0x20714,0x60020756,0x1c,0x1c,0x20081,0x2002002001c,0x81,0x78e,0x7ce,0x2002001c,0x20816,0x850,0x2088e,0x2001c,0x200800600208d8].getD (i-52) 0
private def m11 (i : Nat) : Nat := [0x916,0x20952,0x20990,0x9d8,0x20a16,0x20a50,0x6002078e,0x1001a00e0020a86,0xac6,0xb06,0x200af,0x20416,0x2a0ad,0x2055a,0x2004004002001c,0xb4c,0x416,0x2a0bb,0x2055a,0x2004002001c,0xb86,0x2001c,0x20bd8,0x60020c0e,0xc5a,0xc8e,0x2002001c].getD (i-78) 0
private def m9 (i : Nat) : Nat := if i < 78 then m10 i else m11 i
private def m5 (i : Nat) : Nat := if i < 52 then m6 i else m9 i
private def m14 (i : Nat) : Nat := [0x55a,0x2001c,0x20cc6,0x1c,0x20d14,0x60040020d56,0xac6,0x14e,0x20b06,0x1c,0x200dd,0xd8c,0x20dc6,0x4002002004002001c,0xe18,0x20e4c,0xe8e,0x20e4c,0x40020ec6,0x1201201000a0020f10,0xa9,0xf58,0x2004e,0x4002018c,0xf90,0x20fce].getD (i-105) 0
private def m15 (i : Nat) : Nat := [0x100e,0x1056,0x2002108c,0x10c6,0x1118,0x20021156,0x2a101,0x2a105,0x2a10b,0x2a111,0x2002002002055a,0x400600600a002001c,0xf9,0xa7,0x2018c,0x123,0x20ac6,0x1196,0x416,0x2a123,0x2a127,0x2002055a,0x4002002006002001c,0x1c,0x200211d0,0x18c,0x1196].getD (i-131) 0
private def m13 (i : Nat) : Nat := if i < 131 then m14 i else m15 i
private def m17 (i : Nat) : Nat := [0x1c,0x2002002001c,0x1c,0x1206,0x21250,0x128c,0x21206,0x400212d6,0x200a0021318,0x134c,0x134c,0x20021386,0x2a14b,0x2002001c,0x201801600a00213d2,0xa0f9,0x1410,0xa0f9,0x15d,0x2002001c,0x2006002001c,0xa0f9,0x144c,0x55a,0x2002002001c,0x1c].getD (i-158) 0
private def m18 (i : Nat) : Nat := [0x20021490,0x1c,0x20294,0x2001c,0xc00600214d6,0x1c,0x16159,0x20179,0x150c,0x21546,0x2001c,0x2002006002001c,0x158e,0x15d2,0x21614,0xfce,0x2165a,0x4004002168c,0x16d2,0x1c,0x20020f90,0x1c,0x2165a,0x4002168c,0xfce,0x2168c,0x2165a].getD (i-184) 0
private def m16 (i : Nat) : Nat := if i < 184 then m17 i else m18 i
private def m12 (i : Nat) : Nat := if i < 158 then m13 i else m16 i
private def m4 (i : Nat) : Nat := if i < 105 then m5 i else m12 i
private def m22 (i : Nat) : Nat := [0xb80a9,0xc0060020020ac6,0x6c04e06002000e0220021748,0x1796,0x217ce,0x17ce,0x20021808,0x1850,0x2188e,0x20294,0x55a,0x2002001c,0x214,0x25a,0x20294,0x400202d2,0x141b9,0x141c3,0x1c1b3,0x20396,0x201b3,0x20416,0x20040040020294,0x201b3,0x201d1,0x20020416].getD (i-211) 0
private def m23 (i : Nat) : Nat := [0x2a1b3,0x2a1bb,0x261bf,0x281cd,0x2002002002055a,0xa00800e00600a002001c,0x114,0x1d6,0x2002014e,0x214,0x396,0x20294,0x400202d2,0x181e9,0x141f1,0x396,0x416,0x20020020020294,0x221e7,0x201fb,0x20020416,0x261ed,0x281f9,0x2002055a,0x800a006006002001c,0x17ce,0x18ce].getD (i-237) 0
private def m21 (i : Nat) : Nat := if i < 237 then m22 i else m23 i
private def m25 (i : Nat) : Nat := [0x1910,0x211,0x21952,0x2002004002001c,0x17ce,0x18ce,0x1910,0x2002002001c,0x1992,0x219ce,0x40021a14,0xe0021a56,0xd41a9,0x20227,0xd60a7,0x2002002001c,0xd80a9,0x1c0080020021b48,0x1b94,0x1bc6,0x416,0x2a237,0x2055a,0x2002004002001c,0x1808,0x1c06].getD (i-264) 0
private def m26 (i : Nat) : Nat := [0x416,0x2a243,0x2055a,0x2002004002001c,0x21c4e,0x18ce,0x21bc6,0x1c8e,0x1cce,0x21d06,0x2004002001c,0x1d5a,0x21c8e,0x21d86,0xe00c0060021dd0,0xf019b,0x21e46,0x18ce,0x21e88,0x1c,0x1ec6,0x21f16,0x2a265,0x2a269,0x2002055a,0x4002004006002001c,0x261].getD (i-290) 0
private def m24 (i : Nat) : Nat := if i < 290 then m25 i else m26 i
private def m20 (i : Nat) : Nat := if i < 264 then m21 i else m24 i
private def m29 (i : Nat) : Nat := [0xfa159,0x1bc6,0x416,0xfc137,0x2055a,0x2002004002001c,0x21fd0,0x1e88,0x2006,0x55a,0x2002002001c,0x204e,0x2086,0x220c8,0x20040022110,0x1e88,0x2156,0x2190,0x2002002001c,0x21ce,0x2001c,0x1c,0x2210,0x22256,0x40020040022298,0x1161a9].getD (i-317) 0
private def m30 (i : Nat) : Nat := [0x21ce,0x188e,0x20020022308,0x233,0x11a197,0x22308,0x21ce,0x22308,0x20040040022386,0x200e0100140140021992,0x1808,0x233,0x23d2,0x2188e,0x40021e46,0x1e88,0xa2c1,0x2408,0x22458,0x2488,0x200224d0,0x2a2cb,0x2055a,0x8002002008004002001c,0x2c1,0x1808,0x1282c1].getD (i-343) 0
private def m28 (i : Nat) : Nat := if i < 343 then m29 i else m30 i
private def m32 (i : Nat) : Nat := [0x1e88,0x12a287,0x2055a,0x2002004002001c,0x12c2bf,0x200225d2,0x260e,0x22646,0x2690,0x2260e,0x400226c8,0x201000a0022714,0x2756,0x21e88,0x162c1,0x142fb,0x2002002001c,0x1bc6,0x142fb,0x2786,0x2002002001c,0x142fb,0x2001c,0x27d6,0x162c1,0x40020020022810].getD (i-370) 0
private def m33 (i : Nat) : Nat := [0x1e88,0x2848,0x2002001c,0x142fb,0x20022892,0x28d2,0x22910,0x16295,0x2002001c,0x1200a0080022958,0x14c199,0x29d2,0x1c,0x200218ce,0x2a10,0x218ce,0x60040021bc6,0x1521a9,0x14c19d,0x18ce,0x20021bc6,0x14c19d,0x218ce,0x22a98,0x60022ad6,0x2a10,0x22b16].getD (i-396) 0
private def m31 (i : Nat) : Nat := if i < 396 then m32 i else m33 i
private def m27 (i : Nat) : Nat := if i < 370 then m28 i else m31 i
private def m19 (i : Nat) : Nat := if i < 317 then m20 i else m27 i
private def m3 (i : Nat) : Nat := if i < 211 then m4 i else m19 i
private def m38 (i : Nat) : Nat := [0x218ce,0x200e0060021e88,0x4e02e06003a0300260022b4a,0x1c,0x2b8a,0x20021808,0x2bd6,0x22c14,0x22b8a,0x162331,0x22c86,0x35d,0x20022cc8,0x367,0x22d0a,0x20359,0x2036b,0x20020416,0x2a35f,0x2a367,0x2002055a,0x6008004006006002001c,0x2d54,0x14e,0x2002108c,0x2d94].getD (i-423) 0
private def m39 (i : Nat) : Nat := [0x2dcc,0x396,0x416,0x20020294,0x20387,0x20416,0x2a37f,0x2a383,0x28385,0x2002002055a,0x2002006004008002001c,0x2e14,0x22e56,0x2e96,0x22ed8,0x40022f0e,0x2d54,0x2108c,0x22f0e,0x60022f4a,0x2f8c,0x416,0x55a,0x2002002001c,0x108c,0x2001c].getD (i-449) 0
private def m37 (i : Nat) : Nat := if i < 449 then m38 i else m39 i
private def m41 (i : Nat) : Nat := [0x2fce,0x2300c,0x40023058,0x18419d,0xa00200230ca,0x1881a5,0x120160020023148,0x318e,0x14e,0x2dcc,0x396,0x416,0x20020294,0x203c5,0x203c7,0x203cd,0x20020020416,0x2a3c9,0x283cb,0x2002055a,0x2002006008006002001c,0x18e34f,0x20022f4a,0x3216,0x3e5,0x23246].getD (i-475) 0
private def m42 (i : Nat) : Nat := [0x3e9,0x22cc8,0x3286,0x416,0x2a3e9,0x2a3ef,0x2002055a,0x4004002002006002001c,0x3246,0x108c,0x32c8,0x3286,0x2002002002001c,0x32c8,0x2001c,0x2330c,0x60023356,0x3246,0x108c,0x3286,0x2040b,0x2002002002001c,0x40b,0x1c,0x23396,0x200400233d8,0x12012002340e].getD (i-501) 0
private def m40 (i : Nat) : Nat := if i < 501 then m41 i else m42 i
private def m36 (i : Nat) : Nat := if i < 475 then m37 i else m40 i
private def m45 (i : Nat) : Nat := [0x2d54,0x421,0x22d0a,0x345a,0x3488,0x234ce,0x4002004002001c,0x55a,0x2001c,0x350e,0x23546,0x4002358a,0x1c,0x235d4,0xa0040023616,0x14e,0x2108c,0x14e,0x364a,0x2043d,0x2002002002001c,0x3686,0x36c6,0x2002001c,0x1b82a3,0x374e].getD (i-528) 0
private def m46 (i : Nat) : Nat := [0x22cc8,0x2004002378a,0x43d,0x1be3c3,0x364a,0x2002001c,0x1c,0x3686,0x36c6,0x2002001c,0x461,0x2002380c,0x200a0023856,0x1c4325,0x108c,0x22cc8,0x4002001c,0xe00201400800238d8,0x3686,0x3916,0x232c8,0x40022dcc,0x1ca351,0x3916,0x23994,0x22dcc,0x2006002364a].getD (i-554) 0
private def m44 (i : Nat) : Nat := if i < 554 then m45 i else m46 i
private def m48 (i : Nat) : Nat := [0x4a02003c01e03a01200239d0,0x15c48b,0x15235d,0x15c48b,0x20023a08,0x3a48,0x23a96,0x493,0x2a493,0x2055a,0x4002001c,0x2a493,0x2a49d,0x2002055a,0x6004008006002001c,0x1d649f,0x3a96,0x1d8159,0x1da3c3,0x416,0x1dc137,0x2055a,0x2002002002004002001c,0x1de285,0x1523c3,0x20023c0a].getD (i-581) 0
private def m49 (i : Nat) : Nat := [0x3c4e,0x1dc137,0x23c98,0x1d8159,0x40020023cd0,0x1e80ab,0x1ea3a7,0x20023d8c,0x60023dca,0x60120023e08,0x3e50,0x2014e,0x1f42fb,0x4cf,0x1f61a5,0x20023f06,0x416,0x1fa2ef,0x2a4dd,0x2002055a,0x2006002006002001c,0x1e8133,0x1ea3e3,0x20023d8c,0x1f42fb,0x3f8c,0x23f06].getD (i-607) 0
private def m47 (i : Nat) : Nat := if i < 607 then m48 i else m49 i
private def m43 (i : Nat) : Nat := if i < 581 then m44 i else m47 i
private def m35 (i : Nat) : Nat := if i < 528 then m36 i else m43 i
private def m53 (i : Nat) : Nat := [0x4002001c,0x60080023dca,0x15c48b,0x1fe48b,0x416,0x55a,0x2002002002001c,0x3f06,0x2001c,0x3f06,0x2001c,0x2400c,0x60024056,0x4096,0x23a08,0x2050d,0x2002001c,0xc00800240d0,0x15c41f,0x15c41f,0x2001c,0x4118,0x55a,0x4002002002001c,0x15c41f,0x4148].getD (i-634) 0
private def m54 (i : Nat) : Nat := [0x20c527,0x55a,0x2002002002001c,0x41c6,0x3f06,0x55a,0x2002002001c,0x2420a,0xa002424e,0x15c3e9,0x8451d,0x4288,0x241c6,0x1c,0x2004002002001c,0x15c41d,0x41c6,0x42c6,0x2002002001c,0x2430a,0x21a0a5,0x2001c,0xa0040024398,0x43cc,0x4d1,0x200241c6,0x15241d].getD (i-660) 0
private def m52 (i : Nat) : Nat := if i < 660 then m53 i else m54 i
private def m56 (i : Nat) : Nat := [0x2440a,0x4bd,0x200241c6,0x80024448,0x1601c0100024490,0x4096,0x44c6,0x23a96,0x3f06,0x24516,0x4004002001c,0x3f06,0x4546,0x2002001c,0x22c259,0x200245ca,0x4096,0x23a08,0x1c,0x4616,0x2002002001c,0x1c4183,0x2001c,0xa00a0040024658,0x234351,0x246ca].getD (i-687) 0
private def m57 (i : Nat) : Nat := [0x234351,0x2470a,0x474a,0x24790,0x400400247cc,0x480e,0x1de27d,0x20023f06,0x2484a,0x4f7,0x2441a9,0x80020020024148,0x2a02602005002601c00248d2,0x8448b,0xa5ab,0x490c,0x4948,0x2002498e,0x49c8,0x24a0e,0x4a5a,0x5b5,0x20020024a90,0x2a5b5,0x2a5bf,0x2002055a,0x200600a006002001c].getD (i-713) 0
private def m55 (i : Nat) : Nat := if i < 713 then m56 i else m57 i
private def m51 (i : Nat) : Nat := if i < 687 then m52 i else m55 i
private def m60 (i : Nat) : Nat := [0x4ac6,0x2442c1,0x4b06,0x2a5c9,0x25a287,0x2002055a,0x2002006002001c,0x25c2eb,0x24bcc,0x260349,0x40020024c4a,0x8448b,0x55a,0x2002001c,0x12c5a9,0x2645a9,0x2002001c,0x12c5a9,0x60020024cd2,0x8441f,0x4d1a,0x2a5f1,0x2055a,0x2004002001c,0x55a,0x2001c].getD (i-740) 0
private def m61 (i : Nat) : Nat := [0x1c,0x20024d50,0x4d9a,0x24dcc,0x8441f,0x24e0a,0x24e46,0x60024e88,0x800c0024ed2,0x5d9,0x24f08,0x27a351,0x20024f8a,0x4fce,0x2500c,0x25048,0x284489,0x60020024b06,0x1601002001200250d4,0xc0353,0xa48b,0x16621,0x1836b,0x12c5b5,0x511a,0x20020020294,0xa48b].getD (i-766) 0
private def m59 (i : Nat) : Nat := if i < 766 then m60 i else m61 i
private def m63 (i : Nat) : Nat := [0x62d,0x2002001c,0x2002008006002001c,0x16621,0x28a3c3,0x26621,0x2055a,0x2004002001c,0xc0353,0x55a,0x2002001c,0x2518e,0x1c,0x800200251c8,0xc0353,0xa48b,0x294,0x2a653,0x2055a,0x2002004002001c,0xc0353,0x55a,0x2002001c,0x1c,0x20025212,0x26621].getD (i-793) 0
private def m64 (i : Nat) : Nat := [0x2001c,0x1c,0x20025252,0x16621,0xa0080020025290,0xc0353,0x16621,0x296353,0x26621,0x2002055a,0x2006002001c,0xc0353,0x1843d,0x29861f,0x55a,0x2002002002001c,0xc0353,0x29861f,0x55a,0x2002002001c,0x25350,0xc02c3,0x29861f,0x2002001c,0x25390,0xa00800253ce,0x29861f].getD (i-819) 0
private def m62 (i : Nat) : Nat := if i < 819 then m63 i else m64 i
private def m58 (i : Nat) : Nat := if i < 793 then m59 i else m62 i
private def m50 (i : Nat) : Nat := if i < 740 then m51 i else m58 i
private def m34 (i : Nat) : Nat := if i < 634 then m35 i else m50 i
private def m2 (i : Nat) : Nat := if i < 423 then m3 i else m34 i
private def m70 (i : Nat) : Nat := [0x1e0020025414,0x1660d,0x1660b,0x2001c,0x12c60b,0x20020294,0x8002001c,0x1602202e00c0025456,0xc01ab,0x15c353,0x165ab,0x14621,0x206ab,0x5486,0x254ca,0x2550e,0x2aa61b,0x2558e,0x1c,0x400200255cc,0x16565,0x2001c,0x2b0233,0x20025486,0x5650,0x1c].getD (i-846) 0
private def m71 (i : Nat) : Nat := [0x200254ca,0x5650,0x20025688,0x56d2,0x2570c,0x25748,0x2b0233,0x60020025486,0x5748,0x2570c,0x5688,0x2002578a,0x2be557,0x2001c,0x2c06d7,0x25486,0x2001c,0x40060025854,0x80140140025896,0x2002002002040002001c,0x2c61a9,0x25906,0x5948,0x2002598e,0x259d4,0x2d06c1].getD (i-872) 0
private def m69 (i : Nat) : Nat := if i < 872 then m70 i else m71 i
private def m73 (i : Nat) : Nat := [0x2d25a9,0x2d4351,0x20020025906,0x2d25a9,0x2d4351,0x20025906,0x2061f,0x20025ad4,0x5906,0x25b18,0x5948,0x25b18,0x40025b54,0x800a00a0025b96,0x5bd6,0x2061f,0x20025c14,0x2d4351,0x25906,0x2e25a1,0x40020025c8e,0x5cd0,0x25c8e,0x2d25a9,0x20025906,0x2d4351].getD (i-898) 0
private def m74 (i : Nat) : Nat := [0x25906,0x5b18,0x20025b96,0x2a6f5,0x2002001c,0x800c0025d0a,0x2ea08f,0x25d92,0x259d4,0x2a6f3,0x25dd8,0x2f0743,0x40020025b96,0x2f261f,0x2d06f1,0x25906,0x1c,0x25e94,0x40025ed2,0x2d06eb,0x25906,0x25f1a,0x743,0x5c14,0x25906,0x20040025948,0x200a00e0025f4e].getD (i-924) 0
private def m72 (i : Nat) : Nat := if i < 924 then m73 i else m74 i
private def m68 (i : Nat) : Nat := if i < 898 then m69 i else m72 i
private def m77 (i : Nat) : Nat := [0x2f075d,0x2f0743,0x20025b96,0x2fc489,0x25906,0x2d06df,0x25906,0x25fd0,0x60025948,0x743,0x5906,0x20025948,0x2d06df,0x25906,0x26012,0x60026050,0x608a,0x25948,0x2d4349,0x20025906,0xc00e00800260ce,0x6012,0x25948,0x2a6cb,0x20025dd8,0x2f0797].getD (i-951) 0
private def m78 (i : Nat) : Nat := [0x2610e,0x6152,0x259d4,0x30c2b3,0x4004002002608a,0x2d06cb,0x2f261f,0x2fc489,0x30e2bf,0x2c61a9,0x20020020020020025906,0x2f076d,0x25b96,0x2f076d,0x25b96,0x310351,0x2d25a9,0x20026250,0x84351,0x6002002608a,0x2f076d,0x25b96,0xe004002628e,0x2402a02a02001800262cc,0x1a813812007608a04c0da0026302,0x31a1ab,0x6386].getD (i-977) 0
private def m76 (i : Nat) : Nat := if i < 977 then m77 i else m78 i
private def m80 (i : Nat) : Nat := [0x5906,0x63c6,0x498e,0x7dd,0x24a90,0x2a7d7,0x2a7db,0x2a7dd,0x2a7e1,0x2002002002055a,0x200200200400a002001c,0x5906,0x498e,0x2a7f1,0x2055a,0x2004002001c,0x6406,0x4e46,0x20020024ed2,0x4b06,0x1000200250d4,0x644e,0x648e,0x498e,0x807,0x24a90].getD (i-1004) 0
private def m81 (i : Nat) : Nat := [0x2a803,0x2a807,0x2a80b,0x2002002055a,0x2002004008002001c,0x648e,0x498e,0x2a819,0x2055a,0x2004002001c,0x4d9a,0x264ce,0x40024ed2,0x6512,0x26550,0x2658e,0x1000600250d4,0x265c6,0x660c,0x664e,0x2a833,0x2055a,0x2004002001c,0x55a,0x2001c,0x26690,0x66cc].getD (i-1030) 0
private def m79 (i : Nat) : Nat := if i < 1030 then m80 i else m81 i
private def m75 (i : Nat) : Nat := if i < 1004 then m76 i else m79 i
private def m67 (i : Nat) : Nat := if i < 951 then m68 i else m75 i
private def m85 (i : Nat) : Nat := [0x2001c,0x670e,0x2674c,0x40026798,0x67ce,0x266cc,0x600a0040026812,0x26846,0x6890,0x55a,0x2002001c,0x68ce,0x2690c,0x400250d4,0x26946,0x2e02200e0026988,0x69da,0x6a1a,0x16861,0x12c861,0x6a4e,0x26a90,0x40020294,0x86d,0x2001c,0x26ada].getD (i-1057) 0
private def m86 (i : Nat) : Nat := [0x2002008006002001c,0x861,0x358685,0x298861,0x20025414,0x1c,0x1c,0x16861,0x16861,0x2001c,0x2002004002001c,0x6b46,0x35c6a9,0x12c861,0x20026bd2,0x20060026c14,0x20060160025456,0x69da,0x1682f,0x12c82f,0x6a4e,0x26a90,0x40020294,0x8a1,0x2001c,0x26ada,0x2008006002001c].getD (i-1083) 0
private def m84 (i : Nat) : Nat := if i < 1083 then m85 i else m86 i
private def m88 (i : Nat) : Nat := [0x82f,0x35868d,0x29882f,0x20025414,0x1c,0x1682f,0x1682f,0x2001c,0x2004002001c,0x35c6a9,0x12c82f,0x20026bd2,0x60026c14,0x20060120025456,0x265c6,0x6890,0x2001c,0x26c54,0x26c86,0x26cd6,0x1c,0x16851,0x6d12,0x2002002001c,0x358695,0x298861].getD (i-1110) 0
private def m89 (i : Nat) : Nat := [0x20025414,0x60025456,0x1c,0x20026d46,0x3200a0140026988,0x660c,0x25906,0x14861,0x208e9,0x2002002001c,0x6d90,0x2648e,0x1482f,0x208c9,0x2002002001c,0x265c6,0x5906,0x6dc6,0x2002001c,0x5906,0x2001c,0x26e0e,0x60026e50,0x6e8c,0x26dc6,0x26ed4,0x26f16].getD (i-1136) 0
private def m87 (i : Nat) : Nat := if i < 1136 then m88 i else m89 i
private def m83 (i : Nat) : Nat := if i < 1110 then m84 i else m87 i
private def m92 (i : Nat) : Nat := [0xc00e0080026988,0x8e9,0x14861,0x208e9,0x2002001c,0x26cd6,0x26f46,0x37c6f7,0x6fc6,0x20027016,0x6988,0x2704e,0x27094,0x1c,0x25854,0x40025896,0x1c46df,0x2001c,0x26988,0x60025486,0x200a00601400270d8,0x38861f,0x5b18,0x25b96,0x660c,0x26012].getD (i-1163) 0
private def m93 (i : Nat) : Nat := [0x40040027150,0x6988,0x2660c,0x5b54,0x25b96,0x38c823,0x26988,0x400271d0,0x388861,0x27210,0x2001c,0x400a006002598e,0x6988,0x27252,0x7292,0x26988,0x400272d0,0x5ad4,0x27252,0x5b18,0x25b96,0x27312,0x60027150,0x26988,0xe002660c,0x1a0025906,0x8c08805603e0026302].getD (i-1189) 0
private def m91 (i : Nat) : Nat := if i < 1189 then m92 i else m93 i
private def m95 (i : Nat) : Nat := [0x31a353,0x5948,0x1808,0x2bd6,0x22c14,0x2734e,0x20985,0x20416,0x2a983,0x2a98b,0x2002055a,0x2006004006002001c,0x345a,0x3488,0x234ce,0x4002001c,0x7394,0x273ce,0x1c,0x235d4,0x40040023616,0x32c8,0x209a9,0x7408,0x2002002001c,0x32c8].getD (i-1216) 0
private def m96 (i : Nat) : Nat := [0x1200800200239d0,0x7454,0x2001c,0x7488,0x23686,0x400274d0,0x7508,0x7554,0x27588,0x4002001c,0x239d0,0x3ae989,0x239d0,0x39d0,0x2760e,0x40027646,0x27508,0xa00a00c002768a,0x31c97f,0x3b697f,0x3b89d7,0x6a90,0x9d7,0x9df,0x20027752,0x2002002006002001c,0x31c97f].getD (i-1242) 0
private def m94 (i : Nat) : Nat := if i < 1242 then m95 i else m96 i
private def m90 (i : Nat) : Nat := if i < 1216 then m91 i else m94 i
private def m82 (i : Nat) : Nat := if i < 1163 then m83 i else m90 i
private def m66 (i : Nat) : Nat := if i < 1057 then m67 i else m82 i
private def m101 (i : Nat) : Nat := [0x3b89d7,0x7786,0x55a,0x2002002002001c,0x25290,0x31c97f,0x3b697f,0x1c,0x2002002001c,0x77ce,0x26b46,0x40026c14,0xc00e0025456,0x97f,0x3c0227,0x27848,0x2004002768a,0x1c,0x20a0b,0x3b4565,0x2001c,0x2004002001c,0x7892,0x78d0,0x25ad4,0x40025b96].getD (i-1269) 0
private def m102 (i : Nat) : Nat := [0xa15,0x2c897f,0x25b18,0x3c871d,0x25b18,0x40025b54,0x200a0025f1a,0x977,0x7952,0x27150,0x4002768a,0x3ae979,0x3aea31,0x2768a,0x20040027988,0x3ce5a9,0x27a10,0xa3b,0x25906,0x25948,0x100040060027a4e,0x5603400a0320026302,0x31a48b,0x31a9d7,0x31ca49,0x7a88].getD (i-1295) 0
private def m100 (i : Nat) : Nat := if i < 1295 then m101 i else m102 i
private def m104 (i : Nat) : Nat := [0x14e,0x3d6a49,0x2055a,0x2002004002001c,0x31ca49,0x55a,0x2002001c,0x97f,0x7b0e,0x20020024c4a,0x7a88,0x55a,0x2002001c,0x26406,0xc00800250d4,0x7a88,0x55a,0x2002001c,0x27b4e,0x27b86,0x31ca49,0x7a88,0x7bda,0x55a,0x2002002002001c,0x250d4].getD (i-1321) 0
private def m105 (i : Nat) : Nat := [0x27c0e,0xa00e0026690,0x31c97f,0x3e2a49,0x7c8a,0x2002002001c,0xa89,0x55a,0x2001c,0x1c,0x200251c8,0x20080025456,0x31c97f,0x3e2a49,0x7cc6,0x294,0x2002002002001c,0x25456,0x27d0a,0x7d56,0x31c97f,0x7c8a,0x2002001c,0x3ec97f,0x20025456,0x27dce,0xe00200c0026690].getD (i-1347) 0
private def m103 (i : Nat) : Nat := if i < 1347 then m104 i else m105 i
private def m99 (i : Nat) : Nat := if i < 1321 then m100 i else m103 i
private def m108 (i : Nat) : Nat := [0x203c0320026302,0x31a5ab,0x31c97f,0x3f0abd,0x2002001c,0x55a,0x2001c,0x31c97f,0x7e5a,0x55a,0x2002002001c,0x3f4535,0x27ece,0x40027f10,0x3fa537,0x27f88,0x40027fc6,0x31c97f,0x2001c,0x40140040025456,0x15cabd,0x400a49,0x20ae3,0x2002002001c,0x240080026302,0x31a621].getD (i-1374) 0
private def m109 (i : Nat) : Nat := [0x31a861,0x31aa89,0x2f0a49,0x40297b,0x40497f,0x2002002001c,0x2f0a47,0x20020080020026302,0x31a6ab,0x31a8e9,0x31aa0b,0x31aabb,0x31aae3,0x2f097d,0x20020020020020026302,0x31a6f7,0x31a93f,0x31aa15,0x31aaeb,0x31aafb,0x20020020020026302,0x31a7d1,0x31a97d,0x31aa47,0x31ca47,0x31c97d,0x200200200200280c2].getD (i-1400) 0
private def m107 (i : Nat) : Nat := if i < 1400 then m108 i else m109 i
private def m111 (i : Nat) : Nat := [0x1ac0ca07403001200e00c00c0020000,0x810e,0x2814a,0x1c4b27,0x2002001c,0x8190,0x281d2,0x2820c,0x412b27,0x28296,0x416b27,0x418b27,0x28352,0x4002838a,0x83d2,0x8418,0x2002844c,0xb47,0x8492,0x14e,0x2002108c,0x6002838a,0x84d6,0x28514,0x42ab27,0xa004002002859a].getD (i-1427) 0
private def m112 (i : Nat) : Nat := [0x600400801800285c4,0x430b5b,0x84b5b,0x432b5b,0x434b27,0x30e,0x28492,0xb67,0x436b27,0xb5b,0x430b5b,0x2002001c,0x28712,0x84b65,0x20080020026194,0x84b77,0x2001c,0x875a,0x875a,0x2002014e,0x2002004010004006002108c,0xab5b,0x43cb5b,0xab81,0x43eb65,0x20114,0xeb65].getD (i-1453) 0
private def m110 (i : Nat) : Nat := if i < 1453 then m111 i else m112 i
private def m106 (i : Nat) : Nat := if i < 1427 then m107 i else m110 i
private def m98 (i : Nat) : Nat := if i < 1374 then m99 i else m106 i
private def m116 (i : Nat) : Nat := [0xb8d,0x200201d6,0x2002004006002014e,0x1cab7b,0x440b27,0x14b5b,0x442b5b,0x234b73,0x444b27,0x20020020020294,0x200a00202d2,0x14b5b,0x442b5b,0x234b77,0x18b93,0x14ba3,0x444b27,0x20b5b,0x446b5b,0x20020416,0x20020020020020060020294,0x20b5b,0x446b5b,0x27ab67,0x22b8d,0x20bb7].getD (i-1480) 0
private def m117 (i : Nat) : Nat := [0x20020020020020416,0x1c4b27,0x202601201001400c002002001c,0x41cb59,0x448b59,0x434b27,0x30e,0x28492,0x436b27,0x41cb4f,0x2001c,0x28712,0x84bd1,0x60020026194,0x44ab27,0x21056,0x875a,0x875a,0x2002014e,0x200400c004006002108c,0x44cb47,0xabe9,0x43ebd1,0x20114,0xebd1,0xbf3,0x200201d6].getD (i-1506) 0
private def m115 (i : Nat) : Nat := if i < 1506 then m116 i else m117 i
private def m119 (i : Nat) : Nat := [0x2004006002014e,0x1cabe3,0x440b27,0x44eb59,0x234bdb,0x444b27,0x20020020294,0x200800202d2,0x44eb59,0x234bdf,0x18bf9,0x14c07,0x444b27,0x450b59,0x20416,0x20020020020040020294,0x450b59,0x27abd3,0x22bf3,0x20c17,0x20020020020416,0x1c4b27,0x2001000e01000a002002001c,0x8a4c,0x454b27,0x8acc].getD (i-1533) 0
private def m120 (i : Nat) : Nat := [0x8b0e,0xc2f,0x28b50,0x1c4b27,0x2002002004002002001c,0x8a4c,0x454b27,0x8b82,0x8b0e,0x1c4b27,0x2002002002002001c,0x444b27,0x20028bd2,0x460b27,0x100020028c54,0x16c4b,0x12cc2f,0x8c8e,0x28cd0,0x40020294,0x4688cb,0x28d42,0x28d9a,0x8006002001c,0xc4b,0x46eb27,0x16c47].getD (i-1559) 0
private def m118 (i : Nat) : Nat := if i < 1559 then m119 i else m120 i
private def m114 (i : Nat) : Nat := if i < 1533 then m115 i else m118 i
private def m123 (i : Nat) : Nat := [0x16c47,0x2001c,0x4002001c,0x470b27,0x20028e54,0x200200c0028e96,0x454b27,0x14c4b,0x20c6f,0x2002002001c,0xc6f,0x476b27,0x1c4b27,0x20020020028f18,0x47a961,0x240240100020028f84,0x8fd2,0x9012,0x200285c4,0x9058,0x29012,0xc8d,0x29084,0x90c4,0x14c91,0x20294].getD (i-1586) 0
private def m124 (i : Nat) : Nat := [0x40029112,0x14c89,0x14c91,0x14c97,0x444b27,0x416,0x20020020020020294,0x20c8d,0x20c91,0x20ca3,0x20020020416,0x1c4b27,0x400400800c008002002001c,0xc83,0x2914a,0x2918c,0x1056,0x2108c,0x29084,0x44cbc9,0x291c4,0x440b27,0x490b27,0x2025a,0x444b27,0x20020294,0x800202d2].getD (i-1612) 0
private def m122 (i : Nat) : Nat := if i < 1612 then m123 i else m124 i
private def m126 (i : Nat) : Nat := [0xcc7,0x1c4b27,0x2002001c,0x14ccb,0x444b27,0x492c83,0x20416,0x20020040020294,0xcb7,0xcbd,0xcdb,0x2002002001c,0x20cb7,0x20cbd,0x20cdb,0x20020020020416,0x1c4b27,0x600400c010010002002001c,0x838a,0x859a,0x200285c4,0xcf5,0x29282,0x9084,0x14cfd,0x444b27].getD (i-1639) 0
private def m127 (i : Nat) : Nat := [0x416,0x20020020294,0x20cfb,0x20d03,0x20020416,0x1c4b27,0x4002008006002002001c,0x9084,0x92da,0x2002001c,0x29316,0x8002934c,0x85c4,0x9084,0xd1d,0x2938a,0x93d8,0x202d2,0x941a,0x1c4b27,0x20029458,0xd21,0x2002948c,0x1c4b27,0x200400400a002002001c,0x41cbb9,0x94d2].getD (i-1665) 0
private def m125 (i : Nat) : Nat := if i < 1665 then m126 i else m127 i
private def m121 (i : Nat) : Nat := if i < 1639 then m122 i else m125 i
private def m113 (i : Nat) : Nat := if i < 1586 then m114 i else m121 i
private def m97 (i : Nat) : Nat := if i < 1480 then m98 i else m113 i
private def m65 (i : Nat) : Nat := if i < 1269 then m66 i else m97 i
private def m1 (i : Nat) : Nat := if i < 846 then m2 i else m65 i
private def m134 (i : Nat) : Nat := [0x9112,0x4a8d37,0x4a8d39,0x1c4b27,0x2002002002002002001c,0x29544,0x85c4,0x1c4b27,0x2002001c,0x29592,0x1000800295d4,0x914a,0x938a,0x16d4d,0x4b0d27,0x492c83,0x20020294,0x964a,0xd51,0x2002002968c,0x4b6c83,0x2971a,0x200200c004002001c,0x974a,0x2978c,0x297d4].getD (i-1692) 0
private def m135 (i : Nat) : Nat := [0x9112,0x968c,0x1c4b27,0x2002002001c,0x29804,0xd4d,0x4c2b27,0x16d4b,0x1c,0x20294,0x4002001c,0x600a0020020080029896,0x108c,0x29084,0x14d4d,0x20d83,0x2002002001c,0x4002803403600a00298ce,0x9914,0x285c4,0x9944,0x28b82,0x9982,0x99d8,0x20029a04,0x9a4a].getD (i-1718) 0
private def m133 (i : Nat) : Nat := if i < 1718 then m134 i else m135 i
private def m137 (i : Nat) : Nat := [0x2014e,0x2001c,0x20d93,0x20d9d,0x20da1,0x20020020416,0x1c4b27,0x4006006008002002001c,0xd8f,0x4d4b27,0x8b82,0x9ada,0x9b1a,0x4dad1d,0x4dcc83,0x20029bda,0x2002006002001c,0x4e0d73,0x29c44,0x4e4b27,0x2001c,0x1c,0x20029cd4,0x40080029d16,0x9d58,0x29a04].getD (i-1744) 0
private def m138 (i : Nat) : Nat := [0x4eab27,0x20dcf,0x1c4b27,0x2002002002001c,0x9d8a,0x29dcc,0x9d8a,0x29e04,0x29dcc,0x9e54,0x29e04,0x60040029e82,0x200201c00c0100029ed0,0x914a,0x29282,0x9f0e,0x29f4a,0x84ded,0x9f82,0x29fce,0xd8f,0xdfb,0x2002a010,0x1c4b27,0x4002004006002002001c,0xa04c,0x2914a].getD (i-1770) 0
private def m136 (i : Nat) : Nat := if i < 1770 then m137 i else m138 i
private def m132 (i : Nat) : Nat := if i < 1744 then m133 i else m136 i
private def m141 (i : Nat) : Nat := [0x2001c,0x84ded,0xa08a,0x29fce,0x2a0c4,0xa10c,0x2a144,0x289ca,0x1c4b27,0x2006006002002001c,0x50cd83,0x9f4a,0x84ded,0x18d83,0x50ee21,0x1c4b27,0x2002002002002002001c,0xa202,0x9282,0x84dd3,0x512d5b,0xa282,0x1c4b27,0x2002002002002001c,0x2a2d0,0x200e002a30e].getD (i-1797) 0
private def m142 (i : Nat) : Nat := [0x914a,0x51ab27,0xa39a,0x1c4b27,0x2002002002001c,0xa3d0,0x520e49,0x1c4b27,0x2002002001c,0x1cad17,0x1c4b27,0x2002001c,0x2a44e,0x8002a48c,0x444b27,0x12002002a4d2,0xa50a,0x2a544,0x2a282,0x1802002000600297d4,0xa59a,0x285c4,0x84d8f,0xaded,0x16e65,0x18da3,0x12cdfb].getD (i-1823) 0
private def m140 (i : Nat) : Nat := if i < 1823 then m141 i else m142 i
private def m144 (i : Nat) : Nat := [0x492c83,0x20020020294,0x52ec83,0xa610,0x2002a65a,0x2002002008006002001c,0xaded,0x16e65,0x12ce13,0x444b27,0x20020294,0x2a684,0x1c4b27,0x2008002002001c,0xe65,0x85c4,0x84d8f,0x16e65,0x22d4d,0x1c4b27,0x2002002002002001c,0x416b27,0x84d8f,0x22d4d,0x1c4b27,0x2002002002001c].getD (i-1850) 0
private def m145 (i : Nat) : Nat := [0x416b27,0x84d8f,0x1c4b27,0x2002002001c,0x8002a6d0,0x538b27,0xa754,0x84d87,0x22d4d,0x2002001c,0x53cb27,0x2002a7d0,0x1400200200a002a80e,0x85c4,0x84d8f,0xaded,0x542ec3,0x1c4b27,0x2002002002002001c,0xd4d,0x16e65,0x2002002a890,0x546b27,0x84d19,0x16e5d,0x548c83,0x2002002001c].getD (i-1876) 0
private def m143 (i : Nat) : Nat := if i < 1876 then m144 i else m145 i
private def m139 (i : Nat) : Nat := if i < 1850 then m140 i else m143 i
private def m131 (i : Nat) : Nat := if i < 1797 then m132 i else m139 i
private def m149 (i : Nat) : Nat := [0x84d19,0x2001c,0x54ab27,0x4002002a994,0x10002030012002010002a9d6,0x550b2f,0x550ee7,0x550ded,0x200200285c4,0x552b27,0xad8f,0x14e65,0x20ee7,0x1c4b27,0x2002002002002002001c,0x554b27,0xaada,0x20029f4a,0x558c83,0xab50,0x2ab0e,0x556b27,0x20040020029944,0xab92,0xabd8,0x20029944].getD (i-1903) 0
private def m150 (i : Nat) : Nat := [0x9944,0x2ac10,0x40028acc,0x562f17,0xac92,0x2ab50,0x40029944,0x562f01,0xaccc,0x29f4a,0x8acc,0x2ad16,0x40040029944,0xc00800c0028b82,0xba10c05e078082014032002ad46,0x56cc83,0x430c4b,0x56ea87,0x2002ad46,0x430c6f,0x570a87,0x572b27,0x2002002ad46,0x430c7f,0x574f3f,0x57697b,0x2002002ad46].getD (i-1929) 0
private def m148 (i : Nat) : Nat := if i < 1929 then m149 i else m150 i
private def m152 (i : Nat) : Nat := [0x57897d,0x6008008002002af42,0x430d8f,0x41ce0b,0xaf82,0xafd4,0x444b27,0x1c4f4b,0x20020294,0x450e0b,0x20f51,0x20f59,0x20020020416,0x1c4b27,0x2002006008002002001c,0x41ce0b,0xaf82,0x444b27,0x1c4f4b,0x20020294,0x450e59,0x20f6f,0x20020416,0x1c4b27,0x2006006002002001c,0x2b00c].getD (i-1956) 0
private def m153 (i : Nat) : Nat := [0x41ce0b,0xb042,0x9e82,0xb08c,0x492f2f,0x2002002002002001c,0x9e82,0x2001c,0x2b0d4,0x6002b116,0x20f8f,0x2001c,0x16014004002b14e,0xaf82,0x2001c,0x1c,0x2002b14e,0x2b198,0xa002b1c4,0x590e17,0x2001c,0x2aa58,0x552b27,0x1c4b27,0x2002002001c,0xfad,0x4e4b27].getD (i-1982) 0
private def m151 (i : Nat) : Nat := if i < 1982 then m152 i else m153 i
private def m147 (i : Nat) : Nat := if i < 1956 then m148 i else m151 i
private def m156 (i : Nat) : Nat := [0x2002aada,0xb252,0x2b14e,0x28acc,0x60029f4a,0xb252,0x2b284,0x2b14e,0x29f4a,0x80028b82,0x5400c018002ad46,0x430ded,0x430fa1,0x48afc7,0x1c,0xb2c4,0x2108c,0x1c4b27,0x2004002002001c,0xa30e,0xa50a,0x2a282,0x2b30e,0x200600297d4,0x430fc7,0xb34a].getD (i-2009) 0
private def m157 (i : Nat) : Nat := [0x2b384,0x2b3cc,0x2b40e,0x20080026690,0x9f4a,0x2aada,0x556b27,0x2b444,0x26690,0xb496,0x60020028b82,0x554b27,0x2ab0e,0x26690,0x28b82,0xaada,0x2b4d4,0x2b444,0x8006002abd8,0x202201e002ad46,0x430e65,0x5a8f37,0x430fed,0xb54c,0x41ccb7,0x8500d,0xb582].getD (i-2035) 0
private def m155 (i : Nat) : Nat := if i < 2035 then m156 i else m157 i
private def m159 (i : Nat) : Nat := [0xb5da,0x1c4b27,0x2002002002002002001c,0x5b0e39,0x2b64e,0x5b4f4b,0x41ccb7,0xb582,0x1c4b27,0x2002002002001c,0x5b6e55,0x2b70c,0x444b27,0x4002002b752,0x40120027394,0x5bd039,0xb5da,0x1c4b27,0x2002002001c,0x5bd039,0x1c4b27,0x2002001c,0x444b27,0x2002b752,0xa0027394,0x2b7c2].getD (i-2062) 0
private def m160 (i : Nat) : Nat := [0x16002b804,0x1c,0x5c2fc7,0x2002001c,0x1c,0x20027394,0x200203e00a002ad46,0x430ee7,0x5a8f3f,0x431051,0xb00d,0x44305d,0x1c4b27,0x2002002001c,0x552b27,0x44305d,0x2002001c,0xfc7,0x2002b890,0x2b8d6,0x552b27,0xb00d,0x2002001c,0x1059,0x2002b8d6,0x44305d,0x2001c].getD (i-2088) 0
private def m158 (i : Nat) : Nat := if i < 2088 then m159 i else m160 i
private def m154 (i : Nat) : Nat := if i < 2062 then m155 i else m158 i
private def m146 (i : Nat) : Nat := if i < 2009 then m147 i else m154 i
private def m130 (i : Nat) : Nat := if i < 1903 then m131 i else m146 i
private def m165 (i : Nat) : Nat := [0x2b902,0xc00a006002b944,0xaada,0xb98e,0xab50,0x20020028acc,0x430f4b,0x554b27,0x5cf05d,0x20020020029f4a,0x55900d,0x5d0b27,0x2b8d6,0xb8d6,0x2002ba44,0x20080028b82,0x200202601c002ad46,0x430efb,0x5a8f47,0x430fad,0x43105b,0x431089,0x5d500d,0x29f4a,0x2bacc,0x1c].getD (i-2115) 0
private def m166 (i : Nat) : Nat := [0x2bb18,0x5d8f4b,0x4002002bb44,0x8acc,0x29f4a,0x5dcf4b,0x40020028b82,0x2002002002016002ad46,0x5df0bf,0x5df099,0x5df00d,0x5defbb,0x5e0961,0x200200200200280c2,0x430f0b,0x43100d,0x4310a7,0x2002002ad46,0x430f17,0x4310c3,0x2002ad46,0x5e30e3,0x5e50dd,0x8006002002002bcc4,0x1c07c04605004a0220200020000,0x5e90eb].getD (i-2141) 0
private def m164 (i : Nat) : Nat := if i < 2141 then m165 i else m166 i
private def m168 (i : Nat) : Nat := [0x5eab27,0x5eb0eb,0x440b27,0x202d2,0x2001c,0x5ed0eb,0x2bdda,0x2002006004002660c,0x5f0b59,0x5f30eb,0x63c6,0x2be8c,0x1c,0x2beda,0x10fd,0x2004004002002bf02,0x5750fd,0xb0fb,0xb10d,0x5fb0fb,0x5fd0eb,0x5fd0eb,0x201d6,0x2002002004002014e,0x170fd,0x5ff0fd].getD (i-2167) 0
private def m169 (i : Nat) : Nat := [0x440b27,0x1510d,0x444b27,0x20020294,0x200200600202d2,0x1510d,0x1911b,0x15129,0x444b27,0x1c50eb,0x20020020020020294,0x1c50eb,0x1c4b27,0x1000200e00e00c002002002001c,0x574b27,0x600b27,0x648e,0x6d90,0x2648e,0x200400285c4,0x603149,0xb149,0x605149,0x5fd0eb,0x1d6,0x2002002002014e,0x440b27].getD (i-2193) 0
private def m167 (i : Nat) : Nat := if i < 2193 then m168 i else m169 i
private def m163 (i : Nat) : Nat := if i < 2167 then m164 i else m167 i
private def m172 (i : Nat) : Nat := [0x444b27,0x20294,0x400202d2,0x19153,0x1515b,0x444b27,0x1c50eb,0x20020020020294,0x1c50eb,0x1c4b27,0x200a00800a002002002001c,0x602b27,0xc0d4,0x608b27,0xc142,0x2c184,0x1c50eb,0x1c4b27,0x2004002002002001c,0xc1da,0x1c50eb,0x2002001c,0x1c,0x2c214,0x4002c256,0x614b27].getD (i-2220) 0
private def m173 (i : Nat) : Nat := [0x1c50eb,0x1c4b27,0x2002002001c,0x614b27,0xc008002002c2d0,0x6190eb,0x61b0eb,0xb195,0xc390,0x1c50eb,0x2002002002002001c,0x61f0eb,0x6190eb,0x620b27,0x6230eb,0x2002002001c,0x574b27,0x2c484,0x2c4ce,0x6002c514,0x2010002c316,0x608b27,0x1c50eb,0x1c4b27,0x2002002001c,0x608b27,0x202602000800200265c6].getD (i-2246) 0
private def m171 (i : Nat) : Nat := if i < 2246 then m172 i else m173 i
private def m175 (i : Nat) : Nat := [0x5eb0eb,0x2660c,0xc552,0x11c5,0x2002bf02,0x6090eb,0x62ce09,0x2c5c6,0x151d1,0x444b27,0x1c50eb,0x20020020294,0x1c50eb,0x1c4b27,0x6002004008002002002001c,0x630cf1,0x6330eb,0x1c4b27,0x2001c,0x6350eb,0x4002002c6c2,0x63c6,0x285c4,0x6090eb,0x263c6,0x6090eb].getD (i-2273) 0
private def m176 (i : Nat) : Nat := [0x444b27,0x1c50eb,0x20020294,0x1c50eb,0x1c4b27,0x4002006002002002001c,0x2c70c,0xc74c,0x1c50eb,0x2002001c,0x1c50eb,0x1c4b27,0x2002001c,0x63d0eb,0x2001c,0x2c7d4,0x6006002c816,0x6090eb,0x1c50eb,0x2002001c,0x200a018014006002c84e,0x5e8b27,0x5e90eb,0x6450eb,0x57921f,0x660c,0x263c6].getD (i-2299) 0
private def m174 (i : Nat) : Nat := if i < 2299 then m175 i else m176 i
private def m170 (i : Nat) : Nat := if i < 2273 then m171 i else m174 i
private def m162 (i : Nat) : Nat := if i < 2220 then m163 i else m170 i
private def m180 (i : Nat) : Nat := [0x200200200400285c4,0x122b,0x2001c,0x574b27,0x6470eb,0x2002c904,0x122d,0x1c50eb,0x2002001c,0x1c50eb,0x1c4b27,0x4006006002002002001c,0xc946,0x1c4b27,0x2002001c,0x64cfdd,0x2002c9d4,0x6510eb,0x2002ca42,0x121f,0x654b27,0x11c1,0x2660c,0x656b27,0x2cb16,0xcb4c].getD (i-2326) 0
private def m181 (i : Nat) : Nat := [0x1c50eb,0x1c4b27,0x4002002002002001c,0x33113d,0xcb82,0xcbc2,0x1c50eb,0x1c4b27,0x2002002002002001c,0x4550eb,0x2002cc04,0x85c4,0xcc44,0x2002001c,0x2cc98,0x100080026e0e,0x85c4,0xccda,0x1c50eb,0x2002002001c,0x1c4b27,0x2001c,0x85c4,0x2001c,0x2cd14,0x4006002cd56,0x5f30eb].getD (i-2352) 0
private def m179 (i : Nat) : Nat := if i < 2352 then m180 i else m181 i
private def m183 (i : Nat) : Nat := [0x2bf02,0x1c,0x66d0eb,0x66cb27,0x1c50eb,0x1c4b27,0x2002002002002002001c,0x66f0eb,0x670b27,0x2002ce54,0x674ddf,0xcb82,0x574b27,0x2cec4,0x2ce54,0x2002006002cf0e,0xe00200202a0140100120026e50,0x67b0eb,0x2001c,0x11c1,0x2aecc,0xaecc,0x2cf82,0x4002cfc4,0xd002,0xc904].getD (i-2379) 0
private def m184 (i : Nat) : Nat := [0x2d002,0x4002d04e,0x12c5,0x12cd,0x1c4b27,0x2002002001c,0x1c4b27,0xa008008002002001c,0xd08e,0x2d0c4,0x2aecc,0xc904,0x26e8c,0x2d04e,0x68913d,0x2d144,0xd190,0x1c50eb,0x1c4b27,0x6004002002002002001c,0x12b7,0x68eb27,0xd202,0x2aecc,0xd250,0x2aecc,0x4002cfc4].getD (i-2405) 0
private def m182 (i : Nat) : Nat := if i < 2405 then m183 i else m184 i
private def m178 (i : Nat) : Nat := if i < 2379 then m179 i else m182 i
private def m187 (i : Nat) : Nat := [0x33cb27,0x1c4b27,0x2002002001c,0x11c1,0x694b27,0x200266cc,0x1c4b27,0x2002001c,0x1800200201000a0026812,0xb2b7,0x2001c,0x3670eb,0xb2b7,0x121f,0x26890,0x1c50eb,0x2002004002002001c,0x3670eb,0x1c50eb,0x20294,0x26890,0x1c50eb,0x1c4b27,0x6002002002001c,0x132f,0x69707d].getD (i-2432) 0
private def m188 (i : Nat) : Nat := [0x6990eb,0x2002002d342,0xb2b7,0x1c4b27,0x2002001c,0x69d0eb,0x3670eb,0x69f0eb,0x2002001c,0x6a10eb,0x20026c54,0xe00800600200a0026cd6,0x33113d,0x5e8b27,0x5e90eb,0x57934b,0x579311,0x6a30eb,0x6a50eb,0x200200200200200200285c4,0x6a50eb,0x6a4b27,0xb21f,0x17311,0x1c50eb,0x1c4b27,0x2002002002002002002001c].getD (i-2458) 0
private def m186 (i : Nat) : Nat := if i < 2458 then m187 i else m188 i
private def m190 (i : Nat) : Nat := [0x6e8c,0x26dc6,0x2d002,0x6a6b27,0xd04e,0x2d518,0x172b5,0x2004002002d550,0x1311,0x6acb27,0x6aeb27,0x2002002002d614,0x208205e09805a03a01e0180026988,0x97f,0xf4b,0x6b31c1,0x6b2b27,0x575195,0x1c50eb,0x20294,0x1c50eb,0x2002001c,0xcd14,0x2002cd56,0x1c50eb,0x1c4b27].getD (i-2485) 0
private def m191 (i : Nat) : Nat := [0x2002001c,0x65cb27,0x60020026e50,0x6b4b27,0x680b27,0x2002001c,0x6b6b27,0x1c4b27,0x2002002d498,0x2d710,0x6ba9d5,0x1600e0020026988,0x5751a1,0x574b27,0x6b6ab7,0x20020026988,0x6bd0eb,0x5751ab,0x574b27,0x6bf0eb,0x20020026988,0x5751b1,0x26988,0x4002d814,0x200e002d856,0x6c4b27,0x680b27].getD (i-2511) 0
private def m189 (i : Nat) : Nat := if i < 2511 then m190 i else m191 i
private def m185 (i : Nat) : Nat := if i < 2485 then m186 i else m189 i
private def m177 (i : Nat) : Nat := if i < 2432 then m178 i else m185 i
private def m161 (i : Nat) : Nat := if i < 2326 then m162 i else m177 i
private def m129 (i : Nat) : Nat := if i < 2115 then m130 i else m161 i
private def m197 (i : Nat) : Nat := [0x1c,0x1c50eb,0x6c6a3f,0x2002002002002001c,0x6c8a47,0x202a01a00c002002d942,0x57521f,0x10eb,0x6ccfa1,0x6cf0eb,0x6a50eb,0x6810eb,0x2002002001c,0x6b70eb,0x1c,0x1c4b27,0x2002002002d498,0x6d0fc5,0x20020100020026988,0x5752b7,0x10eb,0x574b27,0x6d33b5,0x6d4fa1,0x1c50eb,0x1c4b27].getD (i-2538) 0
private def m198 (i : Nat) : Nat := [0x2002001c,0x6d6b27,0x6d8b27,0x2001c,0x1c4b27,0x2002db18,0xb27,0x2b384,0x20080040026690,0x6dab27,0x6dd40f,0x6d6b27,0x20026690,0x1c4b27,0x2002dbd8,0x686b27,0x6690,0x2dc0e,0x4002dc42,0xb27,0x2002b444,0x200a00c002dc86,0x3670eb,0x48f0eb,0x2dcc2,0x4002001c].getD (i-2564) 0
private def m196 (i : Nat) : Nat := if i < 2564 then m197 i else m198 i
private def m200 (i : Nat) : Nat := [0x6e920f,0xdd4e,0x20020026cd6,0x6d70eb,0x6d90eb,0x2001c,0x20040026690,0x6ed433,0x2c904,0x6ef44d,0x2002d518,0x67ab27,0x2002001c,0x1433,0xde16,0x2cf5a,0x7b4e,0x26e8c,0x4002d518,0x200a002ddd4,0x200200200203001601a0026988,0x575311,0x574b27,0x575433,0x6f3311,0x2de96].getD (i-2590) 0
private def m201 (i : Nat) : Nat := [0x331311,0x285c4,0x4002001c,0x200200a0026988,0x57534b,0x10eb,0x574b27,0x6d33cf,0x575449,0x42f0eb,0xb465,0x2002001c,0x20020020020060026988,0x575369,0x10eb,0x574b27,0x6d33db,0x5753f5,0x575475,0x575487,0x6f7381,0xdf12,0x2002c904,0x6fab27,0xdf86,0x2c904,0x2dfd0].getD (i-2616) 0
private def m199 (i : Nat) : Nat := if i < 2616 then m200 i else m201 i
private def m195 (i : Nat) : Nat := if i < 2590 then m196 i else m199 i
private def m204 (i : Nat) : Nat := [0x2006002d002,0x5d93df,0x701431,0x2002002001c,0x20020020020020020160026988,0x10eb,0x574b27,0x5753df,0x575465,0x5754af,0x20020020020026988,0x575465,0x5754af,0x20026988,0x702b27,0x70536d,0x707465,0x200280c2,0x2006002e106,0x5753f9,0x70ab27,0x70d381,0x70d4af,0x2002bc98,0x17465,0x10002002006002002e1d0].getD (i-2643) 0
private def m205 (i : Nat) : Nat := [0x1477,0x711477,0x575381,0x10eb,0x574b27,0x712741,0x5754af,0x20020020020026988,0x575461,0x2002e292,0x5ab4ed,0x2002010002002e2d4,0x200205801a06c0120120260420020000,0xe306,0xe306,0x200285c4,0x5e94f3,0xe354,0x200285c4,0x1c54f3,0x1c4b27,0x6002002002001c,0x1c50eb,0x1c4b27,0x2002001c,0x71d50b,0x71d505].getD (i-2669) 0
private def m203 (i : Nat) : Nat := if i < 2669 then m204 i else m205 i
private def m207 (i : Nat) : Nat := [0x174ff,0x71f4ff,0x440b27,0x1c54f3,0x200200200202d2,0x1c54f3,0x1c50eb,0x1c4b27,0x600200200a002002002002001c,0x71cb27,0x5e8b27,0x285c4,0x5f14f3,0x7210eb,0x2002e442,0x7254f3,0x2e4c4,0x728b27,0x72b0eb,0x20027508,0x1c50eb,0x1c4b27,0x6004006002002002001c,0x72d4f3,0x5e8b27,0x285c4].getD (i-2696) 0
private def m208 (i : Nat) : Nat := [0x5f11ed,0x2e442,0xe5d6,0x1c54f3,0x1c50eb,0x1c4b27,0x4002002002002002001c,0x7314f3,0x2002e64e,0x7354f3,0x736b27,0x2002001c,0x7394f3,0x1c4b27,0x2002002e6d8,0x73ab27,0x73d4f3,0x7488,0x73eb27,0x2002e804,0x2006002e842,0x201600c00c00274d0,0x7454f3,0x2e8d6,0x5f122b,0x2e442,0x7494f3].getD (i-2722) 0
private def m206 (i : Nat) : Nat := if i < 2722 then m207 i else m208 i
private def m202 (i : Nat) : Nat := if i < 2696 then m203 i else m206 i
private def m194 (i : Nat) : Nat := if i < 2643 then m195 i else m202 i
private def m212 (i : Nat) : Nat := [0x3cb4f3,0xe942,0x74d4f3,0x2002e9d6,0x1c4b27,0x4002002006002002001c,0x7512f1,0x156f,0x752b27,0x5e8b27,0x285c4,0xea8e,0x3cb4f3,0x1c50eb,0x1c4b27,0x2002002002002001c,0x3d3521,0x3cb4f3,0x440b27,0x1c54f3,0x1c50eb,0x1c4b27,0x2002002002002002001c,0x2eac4,0x440b27,0x1000200278d0].getD (i-2749) 0
private def m213 (i : Nat) : Nat := [0x3cb4f3,0x1c54f3,0x1c4b27,0x2002002001c,0x1c54f3,0x20020020220080020027952,0x1808,0x7594f3,0x7590eb,0x1c54f3,0x1c4b27,0x2002002002002001c,0x7594f3,0x7590eb,0x1c54f3,0x1c50eb,0x1c4b27,0x2002002002002001c,0x15b9,0x75ab27,0x1c50eb,0xc002002002002eb14,0x5e94f3,0x27a4e,0x75d4f3,0x75cb27,0x175b9].getD (i-2775) 0
private def m211 (i : Nat) : Nat := if i < 2775 then m212 i else m213 i
private def m215 (i : Nat) : Nat := [0x1c54f3,0x2002002002002001c,0x75d4f3,0x1c54f3,0x2002001c,0x75f4f3,0x7614f3,0x2002ec42,0x7654f3,0x7650eb,0x1c4b27,0x6006002002002002eb98,0x7670eb,0x7694f3,0x76b4f3,0x76d0eb,0x2002002002edc4,0x728b27,0x770b27,0x7734f3,0x7754a3,0x2002002eec2,0x7790eb,0x734b27,0x2002002ef56,0x72b0eb].getD (i-2802) 0
private def m216 (i : Nat) : Nat := [0x200e0020027508,0x204c04a02002201e002768a,0xa49,0x13df,0x71d56f,0x14f3,0x71cb27,0x77d56f,0x1808,0x7594f3,0x7770eb,0x1c4b27,0x2002002002002001c,0x1c50eb,0x2002eb14,0x6d74f3,0x77e851,0x20020026690,0x78100b,0x2002016002002768a,0x71d5b9,0x14f3,0x71cb27,0x7834f3,0x1c54f3,0x2002001c,0x2002006002768a].getD (i-2828) 0
private def m214 (i : Nat) : Nat := if i < 2828 then m215 i else m216 i
private def m210 (i : Nat) : Nat := if i < 2802 then m211 i else m214 i
private def m219 (i : Nat) : Nat := [0x71d5d9,0x71cb27,0x71d63b,0x42f4f3,0x75d4f3,0x75cb27,0x2002002001c,0x7654f3,0x7650eb,0x1c4b27,0x2002002002eb98,0x164d,0x75cb27,0x2001c,0x1c4b27,0x2002eb98,0x20080027394,0x785615,0x786b27,0x786b27,0x760e,0x2f106,0x261679,0x4002002edc4,0x770b27,0x7734f3].getD (i-2855) 0
private def m220 (i : Nat) : Nat := [0x42f4f3,0x2002002002eec2,0x78b0eb,0x2012002002f188,0x200201c01a002768a,0x71d5fb,0x14f3,0x71cb27,0x71d64b,0x71d66f,0x2002002002002768a,0x78f619,0x790b27,0x7914f3,0x79368b,0x79500b,0x200200200200280c2,0x200202000e03e00c00c0020000,0x5e90eb,0xf2d2,0x2f306,0xf34c,0x2002f396,0x79f0eb,0x2f406,0x2f458,0xf492].getD (i-2881) 0
private def m218 (i : Nat) : Nat := if i < 2881 then m219 i else m220 i
private def m222 (i : Nat) : Nat := [0x263c6,0x800600400285c4,0x7a74f3,0x1c54f3,0x2002f512,0xf512,0x21808,0x400263c6,0x7ab6a5,0x2b252,0x7aab27,0x2b252,0x40021808,0x7ad6d1,0x7ad6c7,0x7ad6bb,0x1c54f3,0x1c50eb,0x1c4b27,0xc00a002002002002002002002001c,0x7ad4f3,0x7ad0eb,0xf5d6,0x263c6,0x285c4,0x1c].getD (i-2908) 0
private def m223 (i : Nat) : Nat := [0x2f61a,0x1808,0x200263c6,0x16ef,0x2b284,0x7b36f1,0x7b36e9,0x1c54f3,0x1c50eb,0x1c4b27,0x8004002002002002002002001c,0x7b34f3,0x7b30eb,0x42f6e9,0x42f6e7,0x2f682,0x7b76a5,0x4354f3,0x1c4b27,0x4002002002002001c,0x7b8b27,0x2002f6d4,0x7bb6a5,0x7bb4f3,0x4356a5,0x1c54f3,0x2002002002001c].getD (i-2934) 0
private def m221 (i : Nat) : Nat := if i < 2934 then m222 i else m223 i
private def m217 (i : Nat) : Nat := if i < 2908 then m218 i else m221 i
private def m209 (i : Nat) : Nat := if i < 2855 then m210 i else m217 i
private def m193 (i : Nat) : Nat := if i < 2749 then m194 i else m209 i
private def m228 (i : Nat) : Nat := [0x1717,0x7bcb27,0x2002002f756,0x2002012010002b00c,0x7bf1c7,0x7c16a5,0x2002f682,0xb252,0x7c36a5,0x5fd0eb,0x1c54f3,0x1c4b27,0x2002002002002002001c,0x7c4e1d,0xf8d8,0x5fd0eb,0x1c54f3,0x1c4b27,0x2002002002001c,0x7c90eb,0x2001c,0x2f918,0x6002f948,0x7cd729,0x1808,0x1c4b27].getD (i-2961) 0
private def m229 (i : Nat) : Nat := [0x2002002001c,0x2f9d2,0x201200a002f854,0x5e90eb,0x5e94f3,0x200285c4,0x5896a5,0x5894f3,0x5fd4f3,0x1c54f3,0x1c50eb,0x2002002002002002001c,0x7d132f,0x5e94f3,0x285c4,0x5fd4f3,0x1c54f3,0x1c4b27,0x2002002002001c,0x7d30eb,0x7496a5,0x2002002fa88,0x175b,0x7d6b27,0x5894f3,0x1c54f3].getD (i-2987) 0
private def m227 (i : Nat) : Nat := if i < 2987 then m228 i else m229 i
private def m231 (i : Nat) : Nat := [0x2002001c,0x2012002002006002b116,0x5e90eb,0x5e94f3,0x200285c4,0x7d94f3,0x7d90eb,0x1c54f3,0x1c50eb,0x2002002002002001c,0x7db5ed,0x5e94f3,0x285c4,0x7d90eb,0x1c54f3,0x1c50eb,0x2002002002001c,0x7dd4f3,0x2002fbc6,0x178d,0x7e0b27,0x2010002002002fb18,0x2002046032032028002b14e,0xfc7,0x13f9,0x7e3729].getD (i-3013) 0
private def m232 (i : Nat) : Nat := [0x7e30eb,0x7e34f3,0x7ad717,0x7d085f,0x2002b14e,0x7ad727,0x7ad0eb,0x7e485f,0x2002002b14e,0x2002006008002fcc2,0x7ad73b,0x7ad0eb,0x7ad7d1,0x7e9039,0x42f4f3,0x7d94f3,0x7d90eb,0x2002002001c,0x7d70eb,0x2002fb18,0x200200200c002b14e,0x7eb74f,0x7ad0eb,0x7ad74d,0x2b14e,0x2004002fd86,0x7ef0eb].getD (i-3039) 0
private def m230 (i : Nat) : Nat := if i < 3039 then m231 i else m232 i
private def m226 (i : Nat) : Nat := if i < 3013 then m227 i else m230 i
private def m235 (i : Nat) : Nat := [0x15d7e7,0x78d7d1,0x1c4b27,0x2002002001c,0x7ad7d1,0x2002b752,0xa00200c0027394,0x7ad78d,0x7ad4f3,0x7ad0eb,0x7f17cf,0x7f3051,0x7f5487,0x2002002002002002b14e,0x7ad7b5,0x7ad4f3,0x7ad0eb,0x7ad801,0x7f7487,0x2002002002002b14e,0x200201603000e00c0020000,0x31f81d,0x6d76a5,0x6d6b27,0x31f81d,0x1c4b27].getD (i-3066) 0
private def m236 (i : Nat) : Nat := [0x2002001c,0x3eb81d,0x1c56a5,0x20060020020026690,0x72581d,0x608b27,0x6090eb,0x6096a5,0x60981d,0x7f8b27,0x2b4d4,0x6d6b27,0x748b27,0x7496a5,0x20022b8a,0x7fb4f3,0x7fd4f3,0x2002002b444,0x200c0026690,0x20020020020020140021808,0xc183d,0x6d74f3,0x434b27,0x6d94f3,0x20020026690,0x1c4b27,0x8002002001c].getD (i-3092) 0
private def m234 (i : Nat) : Nat := if i < 3092 then m235 i else m236 i
private def m238 (i : Nat) : Nat := [0x7ff4f3,0x80181d,0x1c4b27,0x2002001c,0x802b27,0xd581d,0x184b,0x20020020030086,0x7feb27,0x200e002002ddd4,0x80781d,0x4350eb,0x80181d,0x806b27,0x1c50eb,0x2002002002002f014,0x808b27,0x15381d,0x6d70eb,0x80b615,0x80981d,0x1871,0x20020020020020020027a88,0x1c581d,0x1c56a5,0x1c50eb].getD (i-3119) 0
private def m239 (i : Nat) : Nat := [0x1c4b27,0x3002201a002002002002002001c,0xabd,0x100d,0x1465,0x163f,0x17d1,0x80d895,0x80cb27,0x80d4f3,0x80d6a5,0x6d7895,0x6d6b27,0x80e8e3,0x20020026690,0x811895,0x812a39,0x20030288,0x816ae1,0x60020030316,0x6d7895,0x6d74f3,0x6d6b27,0x20020026690,0x18b9,0x81a8e7,0x81cb27].getD (i-3145) 0
private def m237 (i : Nat) : Nat := if i < 3145 then m238 i else m239 i
private def m233 (i : Nat) : Nat := if i < 3119 then m234 i else m237 i
private def m225 (i : Nat) : Nat := if i < 3066 then m226 i else m233 i
private def m243 (i : Nat) : Nat := [0x200200200303d8,0x20020020120100030402,0x31f4f3,0xc16a5,0x8581d,0x1c56a5,0x1c54f3,0x1c50eb,0x2002002002002002001c,0xc16a5,0x1c56a5,0x1c4b27,0x2002002001c,0x5d181d,0x5d14f3,0x5d10eb,0x8581d,0x1c56a5,0x2002001c,0x82381d,0x824ae1,0x200200304d4,0x800200200200c002b8d6,0x406b27,0x31f0eb,0xc14f3].getD (i-3172) 0
private def m244 (i : Nat) : Nat := [0x15d6a5,0x1c581d,0x8294ad,0x1c50eb,0x1c4b27,0x2002002002002002002002001c,0x4076a5,0x200200200200202c02a0120020020000,0x42f6a5,0xc181d,0x15d85d,0x82b85d,0x1c581d,0x1c56a5,0x1c4b27,0x2002002002002002002001c,0x82d6a5,0x82d4f3,0x82cb27,0xc181d,0x15d90b,0x1c590b,0x1c4b27,0x2002002002001c,0x82f6a5,0x82eb27,0x15d90b].getD (i-3198) 0
private def m242 (i : Nat) : Nat := if i < 3198 then m243 i else m244 i
private def m246 (i : Nat) : Nat := [0x1c590b,0x1c56a5,0x2002002001c,0x15d90b,0x1c56a5,0x1c4b27,0x2002002001c,0x830b27,0x2003064a,0x1c4b27,0xc0020030698,0x1c56a5,0x20020180020027f10,0x42f6a5,0x1c590b,0x1c581d,0x1c54f3,0x1c4b27,0x2002002002002001c,0x1c54f3,0x200200202a00c00200306d2,0xaed,0x1477,0x164d,0x18cb,0x83994b].getD (i-3225) 0
private def m247 (i : Nat) : Nat := [0x838b27,0x8396a5,0x82d937,0x82cb27,0x1c54f3,0x200200306d2,0x83b957,0x83ab27,0x20030788,0x1c4b27,0x600200307d8,0x840a47,0x20020120020030842,0x406b27,0xc14f3,0x15d6a5,0x1c56a5,0x1c54f3,0x2002002002002001c,0x406b27,0x15d6a5,0x1c56a5,0x1c4b27,0x2002002002001c,0x84590b,0x8454f3,0x8450eb].getD (i-3251) 0
private def m245 (i : Nat) : Nat := if i < 3251 then m246 i else m247 i
private def m241 (i : Nat) : Nat := if i < 3225 then m242 i else m245 i
private def m250 (i : Nat) : Nat := [0x1c4b27,0xa002002002002002bb18,0x4074f3,0x200200200201c0200020020000,0x42f4f3,0x31f6a5,0x1c59a3,0x1c590b,0x1c581d,0x1c56a5,0x1c54f3,0x1c4b27,0x2002002002002002002002001c,0x7ef7e7,0x7ef6a5,0x7ef0eb,0x7eeb27,0x42f4f3,0x1c59a3,0x1c590b,0x1c56a5,0x1c4b27,0x2002002002002001c,0x8477fb,0x8470eb,0x846b27].getD (i-3278) 0
private def m251 (i : Nat) : Nat := [0x1c54f3,0x2002002002002b752,0x1c50eb,0x20020020020160020027394,0xaff,0x105d,0x168b,0x1801,0x197f,0x8499d3,0x848b27,0x8490eb,0x8497ff,0x84a97d,0x20020020020030982,0x4070eb,0x200200200200200c0020020000,0x42f0eb,0x31f4f3,0x1c59f1,0x1c590b,0x1c581d,0x1c56a5,0x1c54f3,0x1c50eb,0x2002002002002002002002001c,0x5d18d9].getD (i-3304) 0
private def m249 (i : Nat) : Nat := if i < 3304 then m250 i else m251 i
private def m253 (i : Nat) : Nat := [0x5d181d,0x5d14f3,0x5d10eb,0x5d0b27,0x42f0eb,0x31f4f3,0x1c590b,0x1c56a5,0x1c54f3,0x2002002002002001c,0x200200200200200c002b8d6,0xb0d,0x10a7,0x1489,0x180f,0x18f5,0x19ed,0x31f0eb,0x1c59f1,0x1c581d,0x1c54f3,0x1c50eb,0x2002002002002001c,0x200200200200200200c0020000,0x406b27,0x1c5a35].getD (i-3331) 0
private def m254 (i : Nat) : Nat := [0x1c59f1,0x1c59a3,0x1c581d,0x1c56a5,0x1c54f3,0x1c50eb,0x84eb25,0x2002002002002002002002002001c,0x790b27,0x7910eb,0x7914f3,0x7916a5,0x793619,0x707381,0x794f2d,0x1c5a49,0x200200200200200200200280c2,0xb25,0x10e9,0x14f1,0x16a3,0x190b,0x19a3,0x19f1,0x1a49,0x20020020020020020020020020000,0x5c44081b21780ee09804e0440140240020000].getD (i-3357) 0
private def m252 (i : Nat) : Nat := if i < 3357 then m253 i else m254 i
private def m248 (i : Nat) : Nat := if i < 3331 then m249 i else m252 i
private def m240 (i : Nat) : Nat := if i < 3278 then m241 i else m248 i
private def m224 (i : Nat) : Nat := if i < 3172 then m225 i else m240 i
private def m192 (i : Nat) : Nat := if i < 2961 then m193 i else m224 i
private def m128 (i : Nat) : Nat := if i < 2538 then m129 i else m192 i
private def m0 (i : Nat) : Nat := if i < 1692 then m1 i else m128 i
private def w5 (i : Nat) : Nat := [0x39ac5a928398a418820,0x1cc84a96c6b862004a4,0x20e65256c6b862004a4,0x25073296c6b862004a4,0x29283ad8d718a418820,0x1d0952d8d718a418820,0x18e84a96c6b862004a4,0x2d4941d8d718a418820,0x292b635c8398a418820,0x358b525c8398a418820,0x296c6b928398a418820,0x254b635c8398a418820,0x1d097358b518a418820,0x18e84b9ac52c6428440,0x2d4c6b928398a418820,0x18e84a9cd62c6428440,0x2d8d72928398a418820,0x1d09539ac598a418820,0x18e84a96c7346428440,0x254b639a8398a418820,0x296c73528398a418820,0x35cc5a928398a418820,0x296941cc4188012b9ac,0x31ab5250731062004ae,0x2d4941cc4188012b9ac,0x20e62142010d8d7254b,0x2507310a10086d7296c,0x35ca4a0e62142010d8b,0x2928398850804362dae,0x2d4941cc4284021b1ae,0x1d0952d8d70c4009486,0x1d0952d8d714c418820,0x2d8a4a0e62142010dae].getD (i-0) 0
private def w6 (i : Nat) : Nat := [0x20e952d8e68c4009486,0x1d0952d8e68c4009486,0x316a4a0e62142010dae,0x2d8d70c400952a41cc4,0x250a5b1ae18801290c7,0x212a5b1ae18801290c7,0x31ab52507310a10086e,0x2d4941cc4284021b9ac,0x20e952d8d70c4009486,0xc40094863a12a5b1ae,0xc8e6b16a4a0e628402,0xc400948952d8d718e8,0x18e852d8d7248310025,0xc897358b520e628402,0x316a424831002531dae,0x1cc5080432250a5b1ae,0x35c920c40094c74316a,0x1cc5080432250c6b94b,0xc400948952cc7431ae,0x292418801298e862dae,0x2d4920c40094c7431ae,0x18e86b98b5248310025,0xc8952d8e6a0e628402,0x31ae41ccb5248310025,0x18e87358b5248310025,0x1cc5080432254b635c8,0xc8952d8d720e628402,0x20e6284021912a5b1ae,0x31ae1880129149418eb,0x212a5b1ae20ce628402,0x1d0952d8d71062004a6,0x1cc84a96c6b8a418820,0x2d4941ccc6b8a418820].getD (i-33) 0
private def w4 (i : Nat) : Nat := if i < 33 then w5 i else w6 i
private def w8 (i : Nat) : Nat := [0x18e84a96c6b8a418820,0xc40094c75b1ae42544,0x316d720e62840219149,0x2d8d720e62840219149,0x2d8d7142010c8a4a0e6,0x21273142010c8a5b1ae,0xc8a5b1cd4a0e628402,0x20e6284021914b639a9,0x18e84b5cc5a88310025,0x2d8e6a5073142010c8a,0x316a20c40094c7425ae,0x18e84b9ac5a88310025,0xc8a5b1ae4a0e628402,0x25073142010c8a5b1ae,0x20e6284021918d7254b,0x18a100864635c952ce8,0x212a59cc508043231ae,0x2d4941cc508043231ae,0x18e84a96c7348310025,0xc8d7316a4a0e628402,0x1cc84a96c6b88310025,0x25483996c6b88310025,0x29283996c6b88310025,0x358b525073142010c8e,0x18e84a96c6b88310025,0x250a5b1ae20ce628402,0x18e84a96c6b86428440,0x1062004a63a12a5b1ae,0x2d8d70c40098a452507,0x1d0952d8d70c40098a4,0x10a63a12a5b1ae18820,0x212a5b1ae214c100867,0x1d0952d8d71062004c5].getD (i-66) 0
private def w9 (i : Nat) : Nat := [0x1d0952d8d7148310026,0x20e6080432918d7254b,0x2507304021948c6b94b,0x250730402190aa5b1ae,0x1d09514c10086462dae,0x29283982010ca462dae,0x2d4941cc100865231ae,0x11cd62d4941cc518820,0x1d0952d8e6906530440,0x1d0952d8d7106530440,0x10a3100263a12a5b1ae,0x296c6b8642a50730402,0xc857358b5250730402,0xc854b9ac5a90730402,0x1cc1008642a50a5b1ae,0x1d0e6b16a4948310026,0x1d0d7316a4948310026,0xc854a96c7350730402,0x358b524a41880131d0e,0xc854a96c6b90730402,0x20e6080432152a5b1ae,0x212a5b1ae214c718820,0xc40098e84a96c6b885,0x1062004c74254b635c5,0xc40098eb635c84a8a4,0x2d8d720e60804321549,0x22191cd62d4531d28,0x22191ae62d4531d28,0x212730402190aa5b1ae,0xc85539ac5a50730402,0x1d0608043215495b1ae,0xc855256c6b90730402,0x1062004c7439ac5a545,0x20e608043215495b1ae].getD (i-99) 0
private def w7 (i : Nat) : Nat := if i < 99 then w8 i else w9 i
private def w3 (i : Nat) : Nat := if i < 66 then w4 i else w7 i
private def w12 (i : Nat) : Nat := [0x2d8d7182010c8552507,0x20e6080432154b635c9,0x1d097358b5148310026,0x20e6080432154b639a9,0x2d8e6a50730402190aa,0x316a29062004c7425ae,0x154b635c941cc418820,0x1062004c7425cd62d45,0x212e6b16a2906730440,0xc8552d8d7250730402,0x254b635c42982010d07,0x1062004c55a92e6b0e8,0x31ae4a0e6080432156a,0x1062004c7431ae4a965,0x20e6080432156c6b92a,0x22191cd62ca63a149,0x22191ae62ca63a149,0x25cd62d48398a418820,0x25483982010c855b1ae,0x1d09539ac5948310026,0xc855b1ae5250730402,0x212a7358b29062004c7,0x1062004c74254e6b165,0x29283982010c855b1ae,0x2d4941cc1008642b9ac,0xc856b98b5250730402,0x2d49430e608043215ae,0x212a5b0e608043215ae,0x1062004c74254b639a5,0x254b620e608043215ae,0x254b639a520d0730402,0x212a5b1cd29062004c7,0x316a4a0e608043215ae].getD (i-133) 0
private def w13 (i : Nat) : Nat := [0x212a5b1ae2906730440,0x254b635c520d0730402,0x212a5b1ae29062004c7,0x15cd62d4941cc418820,0x31ab5250730402190ae,0x2d8d714c10086452507,0x2d4941cc100864635c5,0x1483100263a12a5b1ae,0x14c74254b635c418820,0x2d4c6b8831002941cc5,0x296c6b8831002941cc5,0x18ae6b16a20ce848440,0xc400a507315cd62d44,0x10620052a5b1ae298e8,0x14831002952d8d718e8,0x296c6b8a4188014a0e6,0x296c6b8c520c400a507,0x18a4188014a96c6b907,0x292100868214c762dae,0x2d4908043410a63b1ae,0x2d8a484021a08531dae,0x316a484021a08531dae,0x1cc5220620052a5b1ae,0x14c7410620052a5b1ae,0x18a452d8d7242010d07,0x1d09080432296c734a6,0x18e84a96c734a418820,0x316a20c400a507315ae,0x1cc57358b5106848440,0x14c74242010c8a5b1ae,0x1cc5239ac5a92818820,0x10a63a0620052a5b1ae,0x1cc52212a5b1ae18820].getD (i-166) 0
private def w11 (i : Nat) : Nat := if i < 166 then w12 i else w13 i
private def w15 (i : Nat) : Nat := [0x1cc57358b5250418820,0x2d8d70c400a548398a4,0xc400a54b635c4298e8,0xc8531d0a5b1ae48402,0x10a63a1cd62d4908043,0x18a4188014a90762dae,0x2d4848402190a63b1ae,0x2d8a4242010c8531dae,0x316a4242010c8531dae,0x1cc520c400a50a5b1ae,0x35c908043214c74316a,0x10a638c400a50c6b94b,0x1cc520c400a50c6b94b,0x1d0c6b8a4188014a966,0xc400a54b31d0c6b8a4,0x14831002952cc7431ae,0x292100864298e862dae,0x2d4908043214c7431ae,0x14c7439ac5a92100864,0xc8531d0e6b16a48402,0xc8531d0d7316a48402,0x39a83998b524a418820,0x1d0d714831002952d86,0x14831002952d863a1ae,0x106200528398ae6b14b,0x18a4188014a98b3a1ae,0x2d8a48402190a63a1ae,0x22190a63a12a5b1ae,0x316a48402190a63a1ae,0x2d8d720e6290620052a,0x18e87358b524a418820,0x296c6b9073148310029,0x20e6290620052a5b1ae].getD (i-199) 0
private def w16 (i : Nat) : Nat := [0x10620054b635c531d09,0x10a67358b3a12a08043,0x2d8d718a41880152507,0x18e848c857358b50440,0x10a63a1cd62d4918820,0x20e6290697358b50440,0x10a63a1ae62d4918820,0x39ac5a82010d2839885,0x14863a1231002a5b1ae,0x1d06291231002a5b1ae,0x316a08043490a63a1ae,0x20e6291231002a5b1ae,0x39ac5a82010c8941ca6,0x19cd62d4941ca418820,0x18a7424831002a5b1ae,0x14c7424831002a5b1ae,0x10a63a1231002a5b1ae,0x212a08043214ce6b167,0x14c7439ac5a92418820,0x31ae4a0e62906b50440,0xc8531d097358b50402,0x14c7435cc5a92418820,0x18e84b9ac5a82010c85,0x10620054b635c531d28,0x18a418801524e862dae,0x2d4100864298e9431ae,0x2d8d714831002a4a0e6,0x2127314831002a5b1ae,0x31ae52d28398a418820,0x10a63a12e6b16a08043,0x39ac5a5410086429907,0xc8531d0e6b16950402,0x14831002a5a5063b1ae,0x1d0629062005495b1ae].getD (i-232) 0
private def w14 (i : Nat) : Nat := if i < 232 then w15 i else w16 i
private def w10 (i : Nat) : Nat := if i < 199 then w11 i else w14 i
private def w2 (i : Nat) : Nat := if i < 133 then w3 i else w10 i
private def w20 (i : Nat) : Nat := [0x106531d0e6b16950402,0xc8531d0d7316950402,0x14831002a4ad863a1ae,0x1cc520c400a9694358e,0x316950402190a63a1ae,0x18a4188015256c6b907,0x14863a1cd62d2a08043,0x10a63a1cd62d2a08043,0x20e629062005495b1ae,0xc85339ac59d0950402,0x2d8d72507314831002a,0xc8531d096b98b50402,0x39a941ccc5a8a418820,0x14831002a5b0c7425ae,0x2d8e6a507314831002a,0x316a08043214c7425ae,0x18e84b9ac5a8a418820,0x14c7425cd62d4100864,0x14831002a5b0c7425cd,0x14831002a5b1ae31d09,0x20e6290620054b635c9,0x18a41880152d8d72507,0x1cc520d097358b50402,0x14863a12e6b16a08043,0x14c7425cd62d4418820,0x2507314831002a5b1ae,0x18e520c400ad8d7212a,0x10620056a4a1cd61cc5,0x1cc520c400ad8d7212a,0x10620056a4b9ac3a0c5,0x1d06290620056c6b92a,0x35c952c2010c8531d0c,0x20e6290620056c6b92a].getD (i-266) 0
private def w21 (i : Nat) : Nat := [0xc400ad8d7212a214c7,0xc8531d09539ac58402,0x14c7425ae62d4418820,0x39ac584021914941ca6,0x18a742544188015b1ae,0x2507315cd62d4418820,0x14c742544188015b1ae,0x25ae62d48398a418820,0x2548398a4188015b1ae,0x35c8398a4188015b149,0x2127314831002b531ae,0x358a58402190a63a12e,0x18a4188015a98d72507,0x14863a12e6b14b08043,0xc8531d097358a58402,0x10a63a12e6b14b08043,0x2507314831002b531ae,0x10a63a12a7358b08043,0x18e84a9cd62ca418820,0x14c74254e6b16100864,0x1d06290620056c6b949,0x18e84a9cd62c2010ca4,0x106531d09539ac58402,0x20e629069539ac58440,0x2928398a4188015b1ae,0x358b53928398a418820,0x20e62906b525cd60440,0x1cc52212a58c400b1ae,0x10a63a12a58c400b1ae,0x254b3a0c520c400b1ae,0x254b60402190a63a1ae,0x212a59cc520c400b1ae,0x10a63a12a5b1cd18820].getD (i-299) 0
private def w19 (i : Nat) : Nat := if i < 299 then w20 i else w21 i
private def w23 (i : Nat) : Nat := [0x29cd62d28398a418820,0x212b518e520c400b1ae,0x212a5b02010c8531dae,0x1d095a8c520c400b1ae,0x296941cc520c400b1ae,0x2d4941cc520c400b1ae,0xc8531d0952d8e68402,0x14863a12a5b1cd08043,0x1d0952d8e68402190c5,0x18a419d0952d8e68440,0x1cc84a96c7342010c85,0x18e84a96c7342010c85,0x2d4941cc520d8e68440,0x212a59cc520c400b5cc,0x10a63a12a5b1cd08043,0x254b3a0c520c400b5cc,0x18e84a96c7342010ca4,0x106531d0952d8e68402,0x14c74254b639a100864,0x18e84ad4520c400b58e,0x106531d0952d8e68440,0x296941cc520c400b5cc,0x2d4941cc520c400b5cc,0x316a4a0e62906d70440,0xc8531d0952d8d70402,0x10a63a12a5b1ae08043,0x1d0952d8d70402190a6,0x2928398ab635c100864,0x106531d0952d8d70440,0x1cc520d0952d8d70440,0x2d4941cc520d8d70440,0x296941cc520c400b9ac,0x31ab52507314831002e].getD (i-332) 0
private def w24 (i : Nat) : Nat := [0x2928398a4188017356c,0x2d4941cc520c400b9ac,0x2d8a4a0e629062005cd,0x2928398a4188017358b,0x2d4941d8d70402190c5,0x1d0952d8d70402190c5,0x20e62152a5b1ae08043,0x14863a12a5b1ae08043,0x1062005cd62caa4a0c7,0x25073154b635c100864,0x316a4a0e629062005cd,0xc8531d0952d8d70440,0x18a419d0952d8d70440,0x296c6a507314831002e,0x254b3a0c520c400b9ac,0x358b52507314831002e,0x1cc84a96c6b82010c85,0x20e62906952d8d70440,0x20e62912a5b1ae08043,0x254b620e629062005cd,0x212a5b0e629062005cd,0x14c74254b635c100864,0x1d09518a4188017358b,0x1d0952cc520c400b9ac,0x2548398ab635c100864,0x29283996c6b8a418820,0x1d0952cc520d8d70440,0x35c1008642998b524e8,0x20e952d8629062005cd,0x1d0952d8629062005cd,0x18e84a96c6b82010c85,0x402190a63a12a5b1ae,0x39ac5a928398a418801,0xc8531d0952d8d70041].getD (i-365) 0
private def w22 (i : Nat) : Nat := if i < 365 then w23 i else w24 i
private def w18 (i : Nat) : Nat := if i < 332 then w19 i else w22 i
private def w27 (i : Nat) : Nat := [0xc8531d0952d8d70820,0xc8531d090082b531ae,0x1d0952d8d700a620c41,0x1d0952d8d7040531062,0x1d097358a5840531062,0x2507314831002b635ca,0x20e6290620056c6b949,0x1d09539ac5840531062,0xc41014863a12a5b1ae,0x18e84a96c6b82029062,0x1cc5004432296c6b909,0x20e6290620812a5b1ae,0x18e84b9ac5a88310405,0x1d096b98b51062080a6,0x18e84b5cc5a88310405,0x316a20c41014c7425ae,0x1d097358b51062080a6,0x25073140110c8a5b1ae,0xc8a4a0e6280415b1ae,0x20e6280221918d7254b,0x1d09539ac58402190a6,0x18e84a9cd62c2029062,0xc400ad4941cc5231ae,0x1062080a63a12a5b1ae,0x358b52507314831040e,0x35c20058b5250731483,0x1d06290620058d7254b,0x20e6290620058d7254b,0x35ca4a0e6290620058b,0x39ac08043214c74256a,0xc8531d095004162dae,0x39ab60402190a63a149,0x2548398a41880162dae].getD (i-399) 0
private def w28 (i : Nat) : Nat := [0x2928398a41880162dae,0x2928398a00886462dae,0xc400b08531d0952dae,0x2d4941cc500443231ae,0x25073140110c8d7296c,0xc400b16a4a0e6291ae,0x20e952d8d7040531062,0xc41014c74254b635c4,0x1cc5004432250a5b1ae,0x20e6280221912a5b1ae,0x18e84a96c6b88310405,0x296941cc500443239ac,0x2d4941cc500443239ac,0xc8c5a928398a0105ae,0x39a100864298e84a98b,0xc8531d0953162005ae,0x2d8a4a0e629062005ae,0x1d0952d8e68402190a6,0x2928398a4188016b98b,0x316a4a0e629062005ae,0x8642802e6b16a4a0c7,0x212a5b1ae08043214c7,0x2d493a18d70402190c5,0x20e952d8d70402190a6,0x212a59cc520c400b9ac,0x254b635c100864298e8,0x250a5b1ae08043398a4,0x212a5b1ae08043398a4,0x250a5b1ae08043214c7,0x1d0952d8d71062080c5,0x2928398a4188205b1ae,0x1cc520c4102d49431ae,0x10a63a1ae62d4908043].getD (i-432) 0
private def w26 (i : Nat) : Nat := if i < 432 then w27 i else w28 i
private def w30 (i : Nat) : Nat := [0x296c7350730022190a9,0x1062080c7439ac5a925,0x20e6004432152a5b1ae,0x1062080c74254b635c5,0x296c734a41882941cc0,0x1062080c74254b639a5,0x39ac5a92838c8530022,0x1d0952d8d7148310406,0xc857358b5250730041,0x1483104063a12a5b1ae,0xc8531d0952d8d70801,0x1d0952d8d70c8530022,0x2507314831002c6b94b,0xc8530041635c952ce8,0x1d09500c520c4162dae,0x39ac5a9283980110ca4,0x10a3104063a12a5b1ae,0x2507314831002e6b16a,0x20e600443215495b1ae,0x382010c8531d0952dac,0x250730022190aa5b1ae,0x10a6005cd62d4941c62,0x864298017358b524e8,0x20e952d8d7040629062,0x1d0952d8d7040629062,0x10620812a5b1ae298e8,0x20e6290620812a5b1cd,0x1d09004432296c6b8a6,0x1cc520c410250a5b1ae,0xc8531d0a480415b1ae,0x35c63a18b5240110c85,0x1cc520c400ad49431ae,0x10a63a12a5b1ae18801].getD (i-465) 0
private def w31 (i : Nat) : Nat := [0x14831040952d8d718e8,0xc410254b635c63a085,0x14c7410620812a5b1ae,0x2d4900443214c7431ae,0x39a8398a41880162d49,0x1cc520c400b16a4a1ae,0x1d0952d8d718a418801,0x358b4a0e6290620814e,0x39ac5a5400886429907,0x1d0629062081495b1ae,0x20e629062081495b1ae,0x39ac0880a5a50731464,0x106531d095a8020b1ae,0xc8531d095a8020b1ae,0xc8531d097358b50041,0xc8531d09539ac58041,0x2928398a4188205b1cd,0x443214c74254b635c0,0x1d0952d8d70404188c5,0x1483118e84a96c6b820,0x212a5b1ae0808311cc5,0x250710c853296c6b820,0x18a4188e84a96c6b820,0x14c742542190017358b,0x2d8d704041894941cc5,0x864005cd62d4941cc5,0x864005cd62d4531d09,0x25073154b635c101062,0x14c74254b635c101062,0x25073296c6948313820,0x316a4a0e62b5c101062,0x18e84a96c6948313820,0x25073296c6b8a418820,0x2d8d4a9073148313820].getD (i-498) 0
private def w29 (i : Nat) : Nat := if i < 498 then w30 i else w31 i
private def w25 (i : Nat) : Nat := if i < 465 then w26 i else w29 i
private def w17 (i : Nat) : Nat := if i < 399 then w18 i else w25 i
private def w1 (i : Nat) : Nat := if i < 266 then w2 i else w17 i
private def w36 (i : Nat) : Nat := [0x296c6a5073148313820,0x2e10c8531d0952d8d,0x358b525073148313820,0x864298e84a96c6b820,0x39ac5a928398a400443,0x18e84a96c6b8a400443,0x22190ae6b16a4a0e6,0x22190ae6b1663a12a,0x250732d4c6b8a418820,0x358b52507338a418820,0x1d0952d8d718a400443,0x19cd62ce84a8a418820,0x22190a63a1cd62d49,0x296c6b928398a400443,0x22190a63a12e6b16a,0x2d8d72928398a400443,0x15cd62d4941cc101062,0x22190ae6b0c74254b,0x14ce6b16a4a0e101062,0x14c7425cd62d4101062,0x14c74254e6b16101062,0x18e84a96c6b82021462,0x227358b5250731483,0x18e84a96c6b86208085,0x1cc51900112d8d7212a,0x20e628c800896c6b92a,0x4437358b5250731480,0x2507314640044b531ae,0x225b1ae5250731483,0x2928398a3200225b1ae,0x1d0628c800898d7254b,0x20e628c800898d7254b,0x39a262d4941cc101065].getD (i-532) 0
private def w37 (i : Nat) : Nat := [0x404194c74254b609ae,0x35ca4a0e628c800898b,0x39ac10404194c74254b,0x39ab6082020ca63a12a,0x2928398a32002262dae,0x2d4941cc519001131ae,0x39a208083298e84a96c,0x316a4a0e628c80089ae,0x18e84a96c6b841010a3,0x82020ca63a12a5b1ae,0x254b635c110d0731480,0x254b635c20808341cc5,0x316a4b5c20808341cc5,0x82020d0952d8d714c7,0x820214c740d2a5b1ae,0x254b635c62900110d07,0x14c74254b635c208083,0x18a4004e84a96c6b843,0x864299cd62d4941c20,0x22190a63a1c952d8d,0x22190a63a12a7358b,0x404298e84a96c6b843,0x35c93a062080853316a,0x2d493a06208085331ae,0x18a40044341d2a5b1ae,0x1480088684a96c6b8c7,0x31ae40c41010a63ad49,0x35c940c41010a63b16a,0x31ae4a0620808531d6a,0x18a40044341d6c6b92a,0x254b635c5200221a0e6,0x39ac59cc55250320022,0x82020d09514c75b1ae].getD (i-565) 0
private def w35 (i : Nat) : Nat := if i < 565 then w36 i else w37 i
private def w39 (i : Nat) : Nat := [0x250310404298eb531ae,0x292818820214c75b1ae,0x35c952d8740c4131480,0x1480088684b9ac5a8c7,0x18a40044341d8d7254b,0x250310404298ec6b94b,0x35ca4a0620808531d8b,0x14800886b52507331ae,0x18a4004435a9283b1ae,0x2928398a4004435b1ae,0x82020d0952ca63b1ae,0x39ac398a4004434254b,0x2d4940c41010a63b1ae,0x1cc5200221a12a5b1ae,0x296c6b8221a50731480,0x820214c74254b635c3,0x4042b9ac5a92839843,0x316a48c80089ae298e8,0x82020d2a5b1ae298e8,0x14800886952d8d718e8,0x39ac5a92310404298e8,0x35c63a18b5246208085,0x35c918820214c74316a,0x1cc5200221a50c6b94b,0x24620808531d0c6b94b,0x35ca48c41010a63a18b,0x39ac41cc55a92320022,0x82020d2a594c7431ae,0x38620808531d0952d8d,0x292310404298e862dae,0x2d4918820214c7431ae,0x316a48c41010a63a1ae,0x14c7439ac5a92310404].getD (i-598) 0
private def w40 (i : Nat) : Nat := [0x18e87358b5246208085,0x820214c7439ac5a923,0x296c6b9073148008869,0x4434a96c6b90731480,0x20e62900110d2a5b1ae,0x1d0952d8d70c41010a6,0x14c74254b635c310404,0x404298ec6b90952c62,0x1cc5200221ad8d7212a,0x20e62900110d6c6b92a,0x18e8494800a96c6b843,0x14800886b5250e6b0e6,0x86b635c84a820214c7,0x18a4188e84b9ac5a820,0x864298e84b9ac5a820,0x227358b190a652507,0x39ac58c41010a652507,0x4042994941c435b1ae,0x35c941d8b518a418820,0x4435b1ae5250731480,0x212a58c41010a63b1ae,0x1d09518a4004435b1ae,0x35c310404298e84a96c,0x35c8398a4004435b149,0x20e62a54b635c208083,0x39ac52c62080854a0e6,0x1d0952c6208085331ae,0x18e8494800886b531ae,0x2507314800886b531ae,0x14c74254e6b16310404,0x820214c74254e6b163,0x35c110d8b5250731480,0x2507314800886c6b94b,0x212a734e62900110d8b].getD (i-631) 0
private def w38 (i : Nat) : Nat := if i < 631 then w39 i else w40 i
private def w34 (i : Nat) : Nat := if i < 598 then w35 i else w38 i
private def w43 (i : Nat) : Nat := [0x35ca4a0e62900110d8b,0x86c6b92a58404298e8,0x212a598e5200221b1ae,0x39ac18820214cb52507,0x29283acc5200221b1ae,0x39a7314800886c5a928,0x212a5b0620808531dae,0x1d0952cc5200221b1ae,0x39ac18820214c75a928,0x212a59cc5200221b1ae,0x39ac18820214c74254b,0x20e62900110d8b6b92a,0x39ab60c41010a63a12a,0x2928398a40044362dae,0x2d4941cc5200221b1ae,0x14c74254b635c110c80,0x316a4a0e62900110dae,0x100110dcd62d4941cc5,0x358b52507314800886e,0x1d0952d8d70c4131480,0x212a5b1ae18820214c7,0x2507314800894b635c3,0x316a4a0e62900110dcd,0x212a5b1ae1882731480,0x14c74254b635c320022,0x254b635c310404298e8,0x18a4004474254b635c3,0x2d8d70c4a4a0e629001,0xc41010a63a12a5b1ae,0x39ac5a928398a020c41,0x39ac1882b5250731480,0x39ac0886b5250731404,0x39a31058b5250731480].getD (i-665) 0
private def w44 (i : Nat) : Nat := [0x39ac5a928398a008864,0x18e84a96c6b862080a4,0x18e84a96c6b822190a0,0x443200a63a12a5b1ae,0x4432010952d8d714c7,0x296c6b8c5200221a507,0x18a41882041d2a5b1ae,0x4434a96c6b8c520107,0x18a41882041d8d7254b,0x292800443214c762dae,0x2d4940022190a63b1ae,0x1cc520c410212a5b1ae,0x316a48c8531d00089ae,0x82041cc520d2a5b1ae,0x1cc52010952d8d1882e,0x254b635c310408398a4,0x8204254b635c3214c7,0x8642b9ac5a92839820,0x1d09539ac58c41010a6,0x1483104c7439ac5a920,0x864298e87358b52401,0x18a4188204a96c6b907,0x1cc520c410254b635c8,0x8204a96c6b864298e8,0x2d8d70c41010a63a12a,0x296c6b86208128398a4,0x39ac5a928398a310404,0x18e84a96c6b80110c85,0x443635c8398a402d49,0x35c941cc5200221b16a,0x39ac58022190a652507,0x1d09518a4188205b1ae,0x443214c74254b039ac].getD (i-698) 0
private def w42 (i : Nat) : Nat := if i < 698 then w43 i else w44 i
private def w46 (i : Nat) : Nat := [0x39ac52c0110c854a0e6,0x18e8494831040b531ae,0x2507314831040b531ae,0x254b635c8398a400443,0x40b5250731483131ae,0x8205a928398a41b1ae,0x2928398a402d8d70443,0x212a5b00111cc520dae,0x2d4941cc520c41031ae,0x40c5a928398a4189ae,0x82062d4941cc520dae,0x1cc84a96c6b86208085,0x20e62a54b635c310404,0x39ac00443214c74254b,0x820635c3214c74254b,0x2928398ab635c310404,0x18a41b9a0088e84a96c,0x316a4a0e629062081ae,0x8206b864298e84a96c,0x316a4a0e62900d70c41,0x14c74254b635c020c41,0x358b5250731483105c0,0x14c74254b635c008864,0x316a4a0e629062081cd,0x864298e84a96c6b801,0x2e6b16a4a0e629062,0x8642802e6b16a4a0e6,0x8642802e31d0952d8d,0x358b525073382029062,0x9cd62d4941cc520c20,0x10627358b5250731401,0x18e84a96c6b84101483,0x35c2190a00b16a4a0e6].getD (i-731) 0
private def w47 (i : Nat) : Nat := [0x40531d0952d8d70864,0x1d0952d8d718a008864,0x22190a67358b52507,0x254b635c8398a008864,0x2e6b16a4a0e2190a6,0x39ac5a9283988500443,0x1d0952d8d7188500443,0x296c6b8221a507310a0,0x221b9ac5a928398a4,0x405339ac5a92838864,0x8202906952d8d718e8,0x35c918820290c74316a,0x292310405218e862dae,0x2d4918820290c7431ae,0x221a54b635c8398a4,0x20e62140110d2a5b1ae,0x2d4941cc4280221b1ae,0x2d4941cc500443635c4,0x20e62140110d8d7254b,0x39ac18820290c74254b,0x38831040531d0952d8d,0x3062080a431d0952dae,0x820298e84a88362dae,0x1d09510c50044362dae,0x2928398850044362dae,0x254b635c21910731401,0x221b9ac5a928214c7,0xc41014884a96c6b8c7,0x39ac5a92820c41398a0,0x39ac5a92820c41014c7,0x18a00b9ac5a92838864,0x40531c432212a5b1ae,0x18a00886441d2a5b1ae,0x18a00886441d8d7254b].getD (i-764) 0
private def w45 (i : Nat) : Nat := if i < 764 then w46 i else w47 i
private def w41 (i : Nat) : Nat := if i < 731 then w42 i else w45 i
private def w33 (i : Nat) : Nat := if i < 665 then w34 i else w41 i
private def w51 (i : Nat) : Nat := [0x30e6280221910952dae,0x292820c41014c762dae,0x2d4941062080a63b1ae,0x1cc5004432212a5b1ae,0x20e62802e6b16a10c89,0xc8e6b16a4a0e610405,0x8647358b5250731401,0xc41014c7439ac5a924,0x31ae52c20298e849062,0x292418907314015b1ae,0x1cc5005cd62d4940864,0x40531d021912a5b1ae,0x39ac5a92418820298e8,0xc850044e6b1663a12a,0x2d8d70820298e852483,0x18e852d8d7248310405,0x4432254b635c8398a0,0x443225cd62d48398a0,0x820298e32250a5b1ae,0x8644b9ac5a90731401,0x316a424831040531dae,0x35c920c41014c74316a,0x292418820298e862dae,0x2d4920c41014c7431ae,0x316a49062080a63a1ae,0x40531d0e6b16a10c89,0x24831040531d0e6b16a,0x296c6b9073140110c89,0x296c6b90920c41398a0,0x8644a96c6b90731401,0x1cc5004432254b635c8,0x358b525073140110c8e,0x40531d095106e6b162].getD (i-798) 0
private def w52 (i : Nat) : Nat := [0x820298e84a96c6b864,0x443239ac5a928398a0,0x1d0952d8d71062080a6,0x1d095106e6b162080a6,0x86e6b16a214c742420,0x18e87358b5242029062,0x864298e87358b52420,0x20e6280221914b635c9,0x39ac5a8831040531d09,0x443735283998b510a0,0x212a5b1ae190a0088e6,0x140110c8a5b1ae4a0e6,0x39a1014c74254b61062,0x2928398a00b9ac58864,0x40531d0952c43231ae,0x39ac20c41014c74254b,0x30831040531d0952dae,0x39ab61062080a63a12a,0x2d4941cc5005cd60864,0x316a4a0e628022191ae,0x140110c8e6b16a4a0e6,0x316a4a0e628022191cd,0x212a5b1ae20c41014c7,0x1cc500443239ac5a928,0x35c418820298e84a96c,0x2928398a0088647358b,0x39ac5a9283980520c41,0x10620b9ac5a92839805,0x39a41882c5a928398a0,0x20e6014831052a5b1ae,0x296c6b88310528398a0,0x39ac08864280c74254b,0x39ab525073140110c8c].getD (i-831) 0
private def w50 (i : Nat) : Nat := if i < 831 then w51 i else w52 i
private def w54 (i : Nat) : Nat := [0x29283980520c4162dae,0x2d4941cc0290620b1ae,0x316a4a0e601483105ae,0x1d0952d8e68443214c0,0x1d0952d8d70443214c0,0x443214063a12a5b1ae,0x39ac5a9241882041cc5,0x10620b9ac5a928014c7,0x254b635c41882041cc5,0x39ac5a9283988310405,0x39ac5a9200886441cc5,0x39ac5a92008864298e8,0x316a48022190a63a1ae,0x39ac5a88531d0900443,0x39ac5a8831040941cc5,0x316a214c74240110dae,0x1cc52296c6b86208128,0x4437358b510a63a120,0xc41025073148a5b1ae,0x4432140952d8d718e8,0x39ac20c415a920298e8,0x1d0952cc500443231ae,0x35c41882c5a928398a0,0x296c6b8831040941cc5,0x2d8d710620812a41cc5,0x443214c7425407358b,0x2d8d7014941cc520c41,0x212a5b1ae20c4731401,0x254b635c41890731401,0xa63a12a5b1ae20c41,0xc41035c4298e84a96c,0x20e62802952d8d71062,0x254b6340110c8e41cc5].getD (i-864) 0
private def w55 (i : Nat) : Nat := [0x8207358b5250731464,0x18e84a96c6b80520c41,0x2928398a41882b635c0,0xc41039ac5a928398a4,0x4432140e6b16a4a0e6,0x1cc520c41039a84a96c,0x212a5b1ae00443214c7,0x1062081cd62d4941cc5,0x2d8d70022190a63a149,0x2548398a4188207358b,0x2928398a4188207358b,0xc41018e84a96c6b885,0x2928398a41896c6b820,0x39ac5a9283980110c85,0x254b635c83980110c85,0x10627358b504063a125,0x4063a12a5b1ae10c85,0xdcd62d4941cc520820,0x82031d0952d8d70c85,0x15cd62d4941cc008864,0x2d4941cc008864635c5,0x39ac5a92520c41018e8,0x2d8d70c41018e8524a4,0x39ac5a90929062080c7,0x1cc0088642a50a5b1ae,0x38a41882031d0952d8d,0x316a49483104063a1ae,0x39a83980110c854a96c,0xc7439ac5a92520c41,0x296c6b90730022190a9,0x152a5b1ae41cc008864,0x8642a54b635c839801,0x4432152a5b1ae41cc0,0x2e6b162190a63a12a].getD (i-897) 0
private def w53 (i : Nat) : Nat := if i < 897 then w54 i else w55 i
private def w49 (i : Nat) : Nat := if i < 864 then w50 i else w53 i
private def w58 (i : Nat) : Nat := [0x2d8d704432154941cc0,0x22191cd62d4941cc5,0x4063a1cd62c4321549,0x254520c41018e87358b,0x2d8d720e60044321549,0x39ac5a8a41882941cc0,0x39ac5a8a41882031d09,0x1d0952d8d7082031483,0x82031d03215495b1ae,0x29283980110c855b1ae,0x39ac59483104063a12a,0x316a4a0e600443215ae,0x39a520c4c5a92839801,0x2d4941cc00b9ac10c85,0x4063a12a5b043215ae,0x39a520c41018e84a96c,0xc857358b5250710406,0x254b635c520c4839801,0x4063a12a5b1a2190ae,0x358b5250730022190ae,0x8642b9ac5a92839801,0xc74254b635c520c41,0x296c6b8a41882941cc0,0xc74254b635c110c85,0x443215cd62d4941cc0,0x180110c857358b52507,0x2d8d714c00886452507,0x443214c74240e6b16a,0x39ac59483104063a149,0x296c6b8a4188204a0e6,0x1483105cd62d4031d09,0x1d0952d8d714c008864,0x2928398ae6b16008864].getD (i-931) 0
private def w59 (i : Nat) : Nat := [0xc4102d8d714c742544,0x18e84a960088642b9ac,0x10620816c6b8a63a12a,0x1d0952d8d700c520c41,0x1cd62d4941cc520c41,0x2507314831054b635c0,0x2d4941cc520c41635c0,0x2507314831296c6b820,0xc8531d095096c6b820,0x18e8005cd62ca418949,0x2d8d70408398a418949,0x10a63a0017358b52462,0xc4b525000b9ac214c7,0x31ae081073148312d49,0x254b635c1020e629062,0x14c7400227358b52483,0x254b635c20810731483,0x10a63a00110dcd62d49,0x39ac5a92800443214c7,0x2d4941cc520d8d70820,0x35c2081073148362d49,0x39ac5a92740022190a6,0x4084a96c6b843214c7,0x292740022190a65b1ae,0x39ac52cc520c41020e9,0x2d493a00110c85331ae,0x39ac31483104083a54b,0x10627358b5250731420,0x1cc520c4e6b16a4a001,0x292800443214c75b1ae,0x39ac59cc520c4152500,0x31ae10c8531d6a4a001,0x31673154940022191ae].getD (i-964) 0
private def w57 (i : Nat) : Nat := if i < 964 then w58 i else w59 i
private def w61 (i : Nat) : Nat := [0x106208109514c75b1ae,0xc8531d6a635c208109,0x250008864298eb531ae,0x39ac398a41882b52500,0x39a4188204254b298ec,0x10620810952ca63b1ae,0x39ac398a4188204254b,0x316a4a00110c8531dae,0x39a7314831058b52500,0x39a73148c5a92800443,0xc410212a5b08531dae,0x39a731483104084a96c,0x39ac5a92041cc520c41,0x39ac08864298eb52408,0x443214c74012a5b1ae,0x39ac398a4188205a928,0x39ac580225250731483,0xc8531d09508205b1ae,0x39ac58022190a63a12a,0x39ac5a9273148310408,0x39ac00443214c75a928,0x39a7314831040c5a928,0x39a008864298ec5a928,0x10a63a1200886e6b16a,0x18a41b9ac5a920088e8,0x20e62906e6b16a48022,0x14c74240110c8e6b16a,0x240110c8531d0a5b1ae,0x20e6291cd62d4900443,0xc410254b635c4298e8,0x18e848022190ae6b16a,0x20e62b9ac5a92008864,0x2d8d714c74254418820].getD (i-997) 0
private def w62 (i : Nat) : Nat := [0x39ac5a80941cc520c41,0x39a8398a41882c5a920,0x39ac0886b50128398a4,0x20e6291cd604435a920,0x10a63a12052c620b1ae,0x39ab60443214c742540,0x2d404a0e6290620b1ae,0x39a110c8531d0c5a809,0x39a110c8531d090296c,0x316a0250731483105ae,0x443214c74240a5b1ae,0x39ab60022190a63a12a,0x39ab60022190a63a149,0x2928398a41882062dae,0x3907314831040d62d49,0x10620814b635c531d09,0x39ac5a80110c8531d09,0x39ac5a54008864298e8,0x39a83998b4a80110c85,0x14831040a4ad863a1ae,0x316950022190a63a1ae,0x2507314831040a5b1ae,0x39ac5814941cc520c41,0x39a110d8b02928398a4,0x10a63a12a02d83105ae,0x31605250731483105ae,0x250731483105cd62d40,0x443214c7425405b1ae,0x39a008864298e84a96c,0x39ac52c0110c8531d09,0x39ac02d4941cc520c41,0x2928398a41882e6b160,0x443214c74254b031ae,0x2d4941cc520c41035cc].getD (i-1030) 0
private def w60 (i : Nat) : Nat := if i < 1030 then w61 i else w62 i
private def w56 (i : Nat) : Nat := if i < 997 then w57 i else w60 i
private def w48 (i : Nat) : Nat := if i < 931 then w49 i else w56 i
private def w32 (i : Nat) : Nat := if i < 798 then w33 i else w48 i
private def w0 (i : Nat) : Nat := if i < 532 then w1 i else w32 i
private def board (i : Nat) := decodeBoard 15 0x20000140000280000500000a0000140000280000500000a0000140000280000500000a00001400002 (b0 i)
private def move (i : Nat) := decodeMove 15 12 11 w0 i (m0 i)
private def ok (i : Nat) := checkRow 15 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 24 := chunk_sound ok 0 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s24 : Span ok 24 48 := chunk_sound ok 24 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 72 := chunk_sound ok 48 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s72 : Span ok 72 96 := chunk_sound ok 72 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 120 := chunk_sound ok 96 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s120 : Span ok 120 144 := chunk_sound ok 120 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 168 := chunk_sound ok 144 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s168 : Span ok 168 192 := chunk_sound ok 168 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 216 := chunk_sound ok 192 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s216 : Span ok 216 240 := chunk_sound ok 216 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 264 := chunk_sound ok 240 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s264 : Span ok 264 288 := chunk_sound ok 264 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 312 := chunk_sound ok 288 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s312 : Span ok 312 336 := chunk_sound ok 312 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 360 := chunk_sound ok 336 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s360 : Span ok 360 384 := chunk_sound ok 360 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 408 := chunk_sound ok 384 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s408 : Span ok 408 432 := chunk_sound ok 408 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 456 := chunk_sound ok 432 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s456 : Span ok 456 480 := chunk_sound ok 456 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 504 := chunk_sound ok 480 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s504 : Span ok 504 528 := chunk_sound ok 504 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 552 := chunk_sound ok 528 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s552 : Span ok 552 576 := chunk_sound ok 552 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 600 := chunk_sound ok 576 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s600 : Span ok 600 624 := chunk_sound ok 600 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 648 := chunk_sound ok 624 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s648 : Span ok 648 672 := chunk_sound ok 648 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 696 := chunk_sound ok 672 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s696 : Span ok 696 720 := chunk_sound ok 696 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 744 := chunk_sound ok 720 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s744 : Span ok 744 768 := chunk_sound ok 744 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 792 := chunk_sound ok 768 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s792 : Span ok 792 816 := chunk_sound ok 792 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s816 : Span ok 816 840 := chunk_sound ok 816 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s840 : Span ok 840 864 := chunk_sound ok 840 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s864 : Span ok 864 888 := chunk_sound ok 864 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s888 : Span ok 888 912 := chunk_sound ok 888 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s912 : Span ok 912 936 := chunk_sound ok 912 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s936 : Span ok 936 960 := chunk_sound ok 936 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s960 : Span ok 960 984 := chunk_sound ok 960 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s984 : Span ok 984 1008 := chunk_sound ok 984 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1008 : Span ok 1008 1032 := chunk_sound ok 1008 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1032 : Span ok 1032 1056 := chunk_sound ok 1032 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1056 : Span ok 1056 1080 := chunk_sound ok 1056 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1080 : Span ok 1080 1104 := chunk_sound ok 1080 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1104 : Span ok 1104 1128 := chunk_sound ok 1104 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1128 : Span ok 1128 1152 := chunk_sound ok 1128 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1152 : Span ok 1152 1176 := chunk_sound ok 1152 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1176 : Span ok 1176 1200 := chunk_sound ok 1176 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1200 : Span ok 1200 1224 := chunk_sound ok 1200 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1224 : Span ok 1224 1248 := chunk_sound ok 1224 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1248 : Span ok 1248 1272 := chunk_sound ok 1248 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1272 : Span ok 1272 1296 := chunk_sound ok 1272 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1296 : Span ok 1296 1320 := chunk_sound ok 1296 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1320 : Span ok 1320 1344 := chunk_sound ok 1320 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1344 : Span ok 1344 1368 := chunk_sound ok 1344 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1368 : Span ok 1368 1392 := chunk_sound ok 1368 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1392 : Span ok 1392 1416 := chunk_sound ok 1392 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1416 : Span ok 1416 1440 := chunk_sound ok 1416 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1440 : Span ok 1440 1464 := chunk_sound ok 1440 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1464 : Span ok 1464 1488 := chunk_sound ok 1464 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1488 : Span ok 1488 1512 := chunk_sound ok 1488 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1512 : Span ok 1512 1536 := chunk_sound ok 1512 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1536 : Span ok 1536 1560 := chunk_sound ok 1536 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1560 : Span ok 1560 1584 := chunk_sound ok 1560 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1584 : Span ok 1584 1608 := chunk_sound ok 1584 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1608 : Span ok 1608 1632 := chunk_sound ok 1608 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1632 : Span ok 1632 1656 := chunk_sound ok 1632 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1656 : Span ok 1656 1680 := chunk_sound ok 1656 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1680 : Span ok 1680 1704 := chunk_sound ok 1680 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1704 : Span ok 1704 1728 := chunk_sound ok 1704 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1728 : Span ok 1728 1752 := chunk_sound ok 1728 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1752 : Span ok 1752 1776 := chunk_sound ok 1752 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1776 : Span ok 1776 1800 := chunk_sound ok 1776 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1800 : Span ok 1800 1824 := chunk_sound ok 1800 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1824 : Span ok 1824 1848 := chunk_sound ok 1824 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1848 : Span ok 1848 1872 := chunk_sound ok 1848 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1872 : Span ok 1872 1896 := chunk_sound ok 1872 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1896 : Span ok 1896 1920 := chunk_sound ok 1896 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1920 : Span ok 1920 1944 := chunk_sound ok 1920 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1944 : Span ok 1944 1968 := chunk_sound ok 1944 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1968 : Span ok 1968 1992 := chunk_sound ok 1968 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1992 : Span ok 1992 2016 := chunk_sound ok 1992 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2016 : Span ok 2016 2040 := chunk_sound ok 2016 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2040 : Span ok 2040 2064 := chunk_sound ok 2040 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2064 : Span ok 2064 2088 := chunk_sound ok 2064 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2088 : Span ok 2088 2112 := chunk_sound ok 2088 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2112 : Span ok 2112 2136 := chunk_sound ok 2112 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2136 : Span ok 2136 2160 := chunk_sound ok 2136 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2160 : Span ok 2160 2184 := chunk_sound ok 2160 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2184 : Span ok 2184 2208 := chunk_sound ok 2184 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2208 : Span ok 2208 2232 := chunk_sound ok 2208 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2232 : Span ok 2232 2256 := chunk_sound ok 2232 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2256 : Span ok 2256 2280 := chunk_sound ok 2256 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2280 : Span ok 2280 2304 := chunk_sound ok 2280 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2304 : Span ok 2304 2328 := chunk_sound ok 2304 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2328 : Span ok 2328 2352 := chunk_sound ok 2328 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2352 : Span ok 2352 2376 := chunk_sound ok 2352 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2376 : Span ok 2376 2400 := chunk_sound ok 2376 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2400 : Span ok 2400 2424 := chunk_sound ok 2400 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2424 : Span ok 2424 2448 := chunk_sound ok 2424 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2448 : Span ok 2448 2472 := chunk_sound ok 2448 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2472 : Span ok 2472 2496 := chunk_sound ok 2472 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2496 : Span ok 2496 2520 := chunk_sound ok 2496 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2520 : Span ok 2520 2544 := chunk_sound ok 2520 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2544 : Span ok 2544 2568 := chunk_sound ok 2544 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2568 : Span ok 2568 2592 := chunk_sound ok 2568 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2592 : Span ok 2592 2616 := chunk_sound ok 2592 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2616 : Span ok 2616 2640 := chunk_sound ok 2616 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2640 : Span ok 2640 2664 := chunk_sound ok 2640 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2664 : Span ok 2664 2688 := chunk_sound ok 2664 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2688 : Span ok 2688 2712 := chunk_sound ok 2688 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2712 : Span ok 2712 2736 := chunk_sound ok 2712 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2736 : Span ok 2736 2760 := chunk_sound ok 2736 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2760 : Span ok 2760 2784 := chunk_sound ok 2760 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2784 : Span ok 2784 2808 := chunk_sound ok 2784 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2808 : Span ok 2808 2832 := chunk_sound ok 2808 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2832 : Span ok 2832 2856 := chunk_sound ok 2832 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2856 : Span ok 2856 2880 := chunk_sound ok 2856 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2880 : Span ok 2880 2904 := chunk_sound ok 2880 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2904 : Span ok 2904 2928 := chunk_sound ok 2904 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2928 : Span ok 2928 2952 := chunk_sound ok 2928 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2952 : Span ok 2952 2976 := chunk_sound ok 2952 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2976 : Span ok 2976 3000 := chunk_sound ok 2976 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3000 : Span ok 3000 3024 := chunk_sound ok 3000 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3024 : Span ok 3024 3048 := chunk_sound ok 3024 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3048 : Span ok 3048 3072 := chunk_sound ok 3048 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3072 : Span ok 3072 3096 := chunk_sound ok 3072 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3096 : Span ok 3096 3120 := chunk_sound ok 3096 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3120 : Span ok 3120 3144 := chunk_sound ok 3120 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3144 : Span ok 3144 3168 := chunk_sound ok 3144 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3168 : Span ok 3168 3192 := chunk_sound ok 3168 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3192 : Span ok 3192 3216 := chunk_sound ok 3192 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3216 : Span ok 3216 3240 := chunk_sound ok 3216 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3240 : Span ok 3240 3264 := chunk_sound ok 3240 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3264 : Span ok 3264 3288 := chunk_sound ok 3264 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3288 : Span ok 3288 3312 := chunk_sound ok 3288 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3312 : Span ok 3312 3336 := chunk_sound ok 3312 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3336 : Span ok 3336 3360 := chunk_sound ok 3336 24 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3360 : Span ok 3360 3384 := chunk_sound ok 3360 24 (by decide +kernel)
private theorem checked : Span ok 0 3384 :=
  (join (join (join (join (join (join (join s0 s24) (join s48 s72)) (join (join s96 s120) (join s144 s168))) (join (join (join s192 s216) (join s240 s264)) (join (join s288 s312) (join s336 (join s360 s384))))) (join (join (join (join s408 s432) (join s456 s480)) (join (join s504 s528) (join s552 (join s576 s600)))) (join (join (join s624 s648) (join s672 s696)) (join (join s720 s744) (join s768 (join s792 s816)))))) (join (join (join (join (join s840 s864) (join s888 s912)) (join (join s936 s960) (join s984 s1008))) (join (join (join s1032 s1056) (join s1080 s1104)) (join (join s1128 s1152) (join s1176 (join s1200 s1224))))) (join (join (join (join s1248 s1272) (join s1296 s1320)) (join (join s1344 s1368) (join s1392 (join s1416 s1440)))) (join (join (join s1464 s1488) (join s1512 s1536)) (join (join s1560 s1584) (join s1608 (join s1632 s1656))))))) (join (join (join (join (join (join s1680 s1704) (join s1728 s1752)) (join (join s1776 s1800) (join s1824 s1848))) (join (join (join s1872 s1896) (join s1920 s1944)) (join (join s1968 s1992) (join s2016 (join s2040 s2064))))) (join (join (join (join s2088 s2112) (join s2136 s2160)) (join (join s2184 s2208) (join s2232 (join s2256 s2280)))) (join (join (join s2304 s2328) (join s2352 s2376)) (join (join s2400 s2424) (join s2448 (join s2472 s2496)))))) (join (join (join (join (join s2520 s2544) (join s2568 s2592)) (join (join s2616 s2640) (join s2664 (join s2688 s2712)))) (join (join (join s2736 s2760) (join s2784 s2808)) (join (join s2832 s2856) (join s2880 (join s2904 s2928))))) (join (join (join (join s2952 s2976) (join s3000 s3024)) (join (join s3048 s3072) (join s3096 (join s3120 s3144)))) (join (join (join s3168 s3192) (join s3216 s3240)) (join (join s3264 s3288) (join s3312 (join s3336 s3360))))))))

theorem root_excluded : Excluded 15 (PackedBoard.pack (pathDiagram 15)) := by
  have root : PackedBoard.pack (pathDiagram 15) = board 3383 := by rfl
  rw [root]
  exact table_sound 15 3384 board move (fun i h => checked i (Nat.zero_le _) h) 3383 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.Table.T15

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

theorem up_to_fifteen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 15 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_local 15 (by decide)
  intro order lo hi
  interval_cases order
  · exact excluded_of_packet P03.packet P03.checked
  · exact excluded_of_packet P04.packet P04.checked
  · exact excluded_of_packet P05.packet P05.checked
  · exact excluded_of_packet P06.packet P06.checked
  · exact excluded_of_packet P07.packet P07.checked
  · exact excluded_of_packet P08.packet P08.checked
  · exact excluded_of_packet P09.packet P09.checked
  · exact excluded_of_packet P10.packet P10.checked
  · exact excluded_of_packet P11.packet P11.checked
  · exact excluded_of_packet P12.packet P12.checked
  · exact LocalCertificate.Table.T13.root_excluded
  · exact LocalCertificate.Table.T14.root_excluded
  · exact LocalCertificate.Table.T15.root_excluded

theorem four_or_eight_fifteen (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 15) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  obtain ⟨e, lower, ⟨copy⟩⟩ := up_to_fifteen V G M many cap few floor ordinary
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
