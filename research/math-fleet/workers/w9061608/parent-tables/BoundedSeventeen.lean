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
namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable

deriving instance DecidableEq for PackedBoard

inductive Move where
  | reuse (prior word : Nat)
  | pivot (vertex : Nat) (paths : List (List Nat)) (children : List Nat)

def checkRow (n : Nat) (board : Nat → PackedBoard) (i : Nat) : Move → Bool
  | .reuse j word =>
      decide (j < i) && ((board j).included (board i) ||
        (board j).positiveEmbedding (board i) (coordinate word))
  | .pivot u paths children =>
      if inside : u < (board i).size then
        let pivot : Fin (board i).size := ⟨u,inside⟩
        decide ((board i).diagram.marked u = false ∧ ((board i).diagram.knownRow pivot).card < 3) &&
          (children.all (fun j => decide (j < i)) &&
            decide ((board i).fastChildren n pivot (fronts n u paths) = children.map board))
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
  | pivot u paths children =>
    by_cases inside : u < (board i).size
    · simp only [checkRow, dif_pos inside, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
      obtain ⟨eligible, earlier, equal⟩ := valid
      apply split n (board i) ⟨u,inside⟩ paths eligible (children.map board) equal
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

def pageRead (pages : Nat → Nat) (i : Nat) : Nat :=
  let page := pages (i/64)
  let width := page % 128
  (page >>> (7+width*(i%64))) % (2^width)

def extend (board : PackedBoard) (u target : Nat) : PackedBoard :=
  if target = 0 then ⟨board.size, board.edges, board.marks ||| (1 <<< u)⟩
  else
    let v := target-1
    ⟨max board.size (v+1), board.edges ||| (1 <<< (22*u+v)) ||| (1 <<< (22*v+u)), board.marks⟩

def recover (base : PackedBoard) (parent operation : Nat → Nat) : Nat → Nat → PackedBoard
  | 0, _ => base
  | fuel+1, i =>
      let key := parent i
      if key = 0 then base else
      let j := i + key/32
      extend (recover base parent operation fuel j) (((operation j) >>> 1) % 32) (key % 32)

def unpackSiblings (size : Nat → Nat) (start : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel+1, cursor, acc =>
      if cursor ≤ start then acc else
      let child := cursor-1
      unpackSiblings size start fuel (cursor-size child) (child::acc)

def walkWord : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, _ => 0
  | fuel+1, prev, up, code =>
      if code ≤ 1 then 0 else
      if code % 2 = 0 then
        let v := if up then prev+1 else prev-1
        v ||| ((walkWord fuel v up (code >>> 1)) <<< 5)
      else if code % 4 = 1 then
        let v := if up then prev-1 else prev+1
        v ||| ((walkWord fuel v (!up) (code >>> 2)) <<< 5)
      else
        let v := (code >>> 2) % 32
        v ||| ((walkWord fuel v up (code >>> 7)) <<< 5)

def expandWord (packed : Nat) : Nat :=
  if packed % 2 = 0 then packed >>> 1 else walkWord 21 0 true (packed >>> 1)

def pathList (n width : Nat) (word : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | fuel+1, code =>
      if code = 0 then [] else
      let w := word (code%(2^width)-1)
      ((List.range n).map (coordinate w)) :: pathList n width word fuel (code >>> width)

def readMove (n width : Nat) (word size : Nat → Nat) (i op : Nat) : Move :=
  let body := op >>> 1
  if op % 2 = 1 then .reuse (i-(body >>> width)) (word (body % (2^width)))
  else .pivot (body % 32) (pathList n width word n (body >>> 5))
    (unpackSiblings size (i+1-size i) (n+2) i [])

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

end W402.LongestPath.Fixed.LocalCertificate.ParentTable

namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable.T13
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ParentTable

private def parentp0_6 (i : Nat) : Nat := (if i<3 then (if i<1 then 0x4c1805a02d02000ac15602801000ac08e0a506000a008e1ca01680800d602001581101c002b013819c10a0a41b380b404006001580a008e089014032005a04b033851c05a02b0351600056028023819015202807400b40960670b380b405606a042081005a02a0348d else (if i<2 then 0x5838160148240458160138200140238640100158238a30b00148168340138538629650158100158400158140238440538168728822320168200158140238448140640168258338a38168158353300158140220448140640168258320a28b20158c else 0x221000148240328421e58160138168200400140138338940168200158238320f28140100300158120348438521820150238100400158241f00148240168238538624450158140238300128220748100940168200158248e38150200168150320c)) else (if i<4 then 0x838902038168168200160220110750150200168200158218310f03030168140100100400168100338150200158c60168100138100528600128211504600168160240330400150128340960168138100300148648100140220a28140100300140c else (if i<5 then 0x2b009200a0044002d0096019c083802d005601a804101a216c000ac0248028011000b40258067020e00b4015806a010602880e181e2005a00b00148068014f060c016802c00900198040002d00920080043802a00400180015802603d800a8023006004d600b402002ca005a0130016804b00c000ac0210f else 0x168218300158220810158240320c00140238320411c5016814010043852060015824015842011061a948168100160460168230300140220a5016820015824832101015824834043810062170015823832016851813c730168260168200118600c)))
private def parentp6_13 (i : Nat) : Nat := (if i<9 then (if i<7 then 0x5a02500c8141005a01500d6015815201601cf752805a016808e0300158016805a020011405301800c5005801200800138080011008208482401648054010005a02500400158140015808a0a0084c0168098016808005009c0016805a023805601000ce060005602500d00b6005a0238e else (if i<8 then 0x168258338428a1ac48168100350100158248310818140a10b00158228320413c38168250168200158220318410910a00158248340168258338738168158350418510d18e1551d600158248340168258338418838168158350420518610f21018c else 0x4004e100158470c46a4e39e34028821482a0821825382d0940a816860188382d2dc3bc00b41384005810c6582808a188158480402108002808e190410255140b4258240400ac4002b08849ca296305868015847044214520b)) else (if i<11 then (if i<10 then 0x10c180029024018c10418b016009008002802203201cc10209000a40900650420d2805602b031820005604803282108c848001581240d0085052030c05204209100a408ba8601680b408206001381180c002c022818c2d602a02181803d402d01381000540ab0110d else 0x29c18c0e00f3081444002d02600b408c02001581201840e001401140c41aa01581200ce08401009905062a0015811c0ca084012830a2ce02c01501100c00ab01201040c012a015808c08002b052030005802001181081480c10700b9860632001600a408c0620140d) else (if i<12 then 0x730818900160138218300140238318410940a28b20c00148240338420518613f50168258168240338420500848938a30b28c18d00168258158240338410738828920a18b00158240338428518615e48168260168250320400750168260168200c else 0x1682c0941a4430a51863801684b0d421c530c43d80b42586910e294618e005a12433885146300148480ce214520c38d60b0140440c02a8638b)))
private def parentp0_13 (i : Nat) : Nat := if i<6 then parentp0_6 i else parentp6_13 i
private def parent (i : Nat) : Nat := pageRead parentp0_13 i
private def sizep0_6 (i : Nat) : Nat := (if i<3 then (if i<1 then 0x400804101121018102041810234101080c0810c080810204882023818102080840204084040409408040810404201020428202040840404087 else (if i<2 then 0x4006040920a0418102101810204382020808102341820224181020410102048011c0c081040420102042020204683020410108040810208087 else 0x22820820cc40608220408230220208248408c10208208e0840860823821820820a830208608210228218208c088102086)) else (if i<4 then 0x80880300820081008400830082008080808b058181008381008200810084820181008081808080ec04008080820100808a828100810082018080830100818088 else (if i<5 then 0x40401020040201028080201008042a01010040801008040c0200804020100818080200804031e0700402010500404010300802030100408010080406010082802060080406010089 else 0x42308481084a10842d1882109c2208821f0c4130423084c1204213842110427084411068120441705)))
private def sizep6_13 (i : Nat) : Nat := (if i<9 then (if i<7 then 0x80808401008100810080cb8200808083818080808080850380828081808080808584840081810081808080830081808080b80500820100808200808088808308 else (if i<8 then 0x4210860209481084410942108721384a10842178424084261042108421e0425084213882108421205 else 0x6021008102040810204201020440108080810204081e4140830204701021408202043010204101300438304041810204082022c0820204287)) else (if i<11 then (if i<10 then 0x8280808080870280818080808080828080808084810080828080808080860080808080818080818080d085008083808082008080820080808902008100840088 else 0x102040813804581080c081021008102180810208081021c08102080819210081021008102382010404088080c081020408102c0581020c087) else (if i<12 then 0x20a640208a08208208208e082082082f823020820820820820a408a0820820820823820820820da08a082082402182086 else 0x6540700200802008020080e0080200802008020a00200802008020081a00802008020080e0080200802008020e0080080200802008a)))
private def sizep0_13 (i : Nat) : Nat := if i<6 then sizep0_6 i else sizep6_13 i
private def size (i : Nat) : Nat := pageRead sizep0_13 i
private def operationp0_6 (i : Nat) : Nat := (if i<3 then (if i<1 then 0x27c8600da2e5c46398e64a50d4004c03562826400c04c02d00826cc420a3418e879c02601ab38cc01300d5820c828e71190c52043424e8fa002601ab1893511a0c4840b82d006244e4840a828e05a04e489a8009806ac724d646bddb0624205c16803122724205414702d027244d40409b8cc051c4d423a70f else (if i<2 then 0x1205004c040ba60a99a922082447004c22c41c09a1c8004c01ab12099001804c20e70201a2c4242304099ce71a482267004c01ab004c01ab040c840ca2a4014722a41bc301041f2470e9804c01ab0c4994468189040b8168018909c9040a8147016809c909a8004c01ab0c49900c8189040b8168018909c9040a9ce70104098910 else 0x4001e004c0202e640a9e022f60783c241fc80901c623d80130004c001305a09960261f48128fe004c006ac4e099601e1d8508e18e1108013001ab1310a76458f026460787210004c08d1455118013001ab0b326004c07eac016801b2c223d880262a078013001ab03832160c83fa01e25001301e0507ba819e602006004c005a017830699412378051c066b005a046f792)) else (if i<4 then 0x4812d60481f8416e80282e0ca703ca40f29008060685050a00fe807590004c006ac00e305590de0481f840ac301a901de803aa806a40579c16c80749c0d1d85ba01f8903a28172301a90216706420004c00130112903ca5320481f840ac34b9e69090832a21585079181d07055900e8a07010172308c941da6063241f6900130780ac301e1ca508d988916801306c0a92 else (if i<5 then 0x2201406240817016800c48e8560815014700b40c856602f26c1912dc0130500501890205c05a003121e1582054051c02d016158a0bc1ac20813022d806102e142b4c06b78233c0130008004032e3d49a462cd904242a044111403d6024706e41e1a6045000812d0241f8420095604bd0241f84743d9e0483f08507a0b10326380260013050e5061e91 else 0xe0548c040098be02de3fc013170050e0ada3fc013010152009d63fc030821d016810d6107b194119100180262680a368c2101081504d0829c212670d7105f942cc21a8a42014013000987ed3848087f98f02f004c3a0147a841202004c360140624364c08821d60c4d0800985e028f4484d08040314e105b283f0975c1196a260140130903b004c11)))
private def operationp6_13 (i : Nat) : Nat := (if i<9 then (if i<7 then 0x20060c064d8ea00c20038c0c260309808658259c0c26008360040002058c288188a482281c8c13c20d09e4458820b6324e938b6072301620102d840281e670013008cf9815e062d970b6072303e8805e7021040e2600130f60280130f20288204602d831854c2381c8d4a5ea58b6901281c8c1342371ee090102d14160720ab60b4511b4228d4b31aa100a3200a1e6712 else (if i<8 then 0x200694bca4a36903b8540414070619816a208198004c6c00a8002803081ba11ea13388380131a20282284701b803080ee36606e1b681980a004c6400b8e1b8540400c26220a004c6100a5402805a05002df056040a8051c01685d057721781aea040980a0a00c25a0c2004c5900a3402805a03002d7056060a8482a0147005a15215d405e10b1818260c09828c2150112 else 0xb10908e6002623e0282e821431a9c4ac144fc6861410062318406a4258a33f006371840c414cc4b01a9009440f00290c61868523f0a52a01ce80301a9008650e06b8178c14b0e6d6041109409310600600261fe028428406f986543c004c002d0020266143c00c23d81b04a205d01420070450400130f0014004c3b8051135eec45c1c01837020013000261ce028028e0628c4d49c136213)) else (if i<11 then (if i<10 then 0xa91300130c90144e02899130329c0954820280009800130200143e94d592f03806544b4004c2ec050c80a180cc2e9482850001314c014268a80098a480a10015601982704a28c6002628602aac050480a0518c0231801c6028769e1d400c202f929c83600200022827c050f00601051386686c2701298193343830a5c2d01a9008186563089c6101a900491120c0823c6472060761a46a293 else 0x1a83185062100c51001c74030179c64014144a6680506710002632e02978059c29200260b6029694308016002631e02958050600a09d1001043cc6d288da002630e0281405008da002600d290040b00100034280e31df8630b0c60342af631908030e8c602c400e070f9470013174014763980d0a04528002606e898d80bb68c63400c423195c03c480603428114a5994b0480600260560293) else (if i<12 then 0x2d403fa00602b480de8779532e2a6002614602964055081b4102fae3ca78792a0f2002627802a68052800a030152e06cdc0b001013501c0aa17ec4d2906a900d78e1a820350f0064c00d3401cdc03eb80602c42500280098de80a840147402a080bdc8e7211ccfe399107300131b4014f6028c4050180a2f034ee05800803a80e02f3a3452814a1890da0d1b40ae171c530179c6c014263693 else 0x400004001a01878018b4019a001ae001c0c018008100c02b262c9f22f99000ad000c0620800403f8038260189c018f201acc01c0c018050a3f471be840ab8408e240886408004c2b00296c028d80287c0283c02802028004000a810cc1cbcc1c80c1c832018ce0194)))
private def operationp0_13 (i : Nat) : Nat := if i<6 then operationp0_6 i else operationp6_13 i
private def operation (i : Nat) : Nat := pageRead operationp0_13 i
private def rawp0_5 (i : Nat) : Nat := (if i<2 then (if i<1 then 0x5184e02e83002cf3e08c0b95600a7c780132e2c003d714e014788300b3c361382e146027f08d980b84180b3c106059e07d9817026c12f8097093c043866e020c2cf009311f80438cdc020c59e00832cf003851b8010ecdc008359e0038a7681980db40b3060a03302ed01660c28066127401988fa00b306500330b6516001f25e0c00923c009c8ac1802449802f2138300904d80fc818002e409f047201b060900600bc802e0c240030472000c279000197c80006ce21c00170566005822cc02c10b3016082cc0b04059858201662c1005996080166b020045a8080066c02002ce001000b00010009d else 0x409303d6781160e2cf01a3c059e030478b3c04988f67808f3322f011e6616e022d0e2bc045839678069302cf00c12659e0116872fc022c1d678041aacbf0041acd5e0034f8b3c00351967800353acea9c00315d4583000fa5c24c0374988f005e8cc04f91d16601813a1343802f425c1806e82e8700dd0598180ba0a309c194130602ce81706059d02cc0c0ba05980c1f40b300c4e816600cbd01985c2da02cc0c17405980c3e80b300c9d00cc4c8ba014e0c574023062ce802cc0c5d004e0cb3a00560d672cc00308e4270060bc84e001a3900d8032f200b8064e15196602c29f1660584126598b0822c2cd609565e02c124c04ba82478049b04559781608a309c2c1126025d8213603eb040ab2f160813e146c0abc00aba3) else (if i<3 then 0x52600b818bc9f0460193c598180b1fc271711e2bc14613818bc0ccd8b88fc0b830cca3c05597818ba1d989701b842cd0609f842cc20c9f84261664ba841e2cc24d841e16624d8416697093841664988f841661649a841661069b841660724d8415e05b3584059a0c938402cd068f82af2b00a3828f00cc2d828300cc93828300668f825e0830ab825e00728d825593809f825581388f8251803eb3824d80b8b3824b8130b382458380b382419980ab824183309f824180cc978241806693824180598f822b0830a7822b0418a7822b00e26d8229c24c178226c05cb38225c098b38224c0f0b38223c0cc8b8223c0cc2d8222c1c0b38220c330a3821e025c8b82138830a382138418a38213820ca38213602eb38212e1262b8212e04cb382126078b3820970932f8208c20c9f8208c0725d8204d8b88f8204c5388f8204988f2fa8 else (if i<4 then 0x4970935196792623d3e2cf022d0ea759d5981168727aab022d0e5f55604583acea9c1160e59d4ba2c1c0b3a5988f1385b4b3022d0e9e946138834bd23d184e24da2cc9311e3f45592607ace8a71168715d14645838b3a28c274192742cd068f04e855abc2e16d0ab2f41897a14e4583967428c2741a3e82cd1e3616d059a0d360ba0b3419262f416645a1c5e82cc8b074dd0559160eb3a0a7458396740b345a1c4e816645a1cbd02cc834b8fa05597a0d1f2970263329e5160e0334bca0c3e130b39418461316724d8b81e2ce49303c3351c926078599f923cab2713f24189f0463e4830a309c7c8970cc4c8b91188307d67222c1c3328e4368305c59c84b8cc4c8b9093061991f21160e19a8e420c561f59c8368305cb3905d061316720971305ace40f0f95616c8174184cb39022c1d664f2038a70628e404583acd5c806930cca3900c4d5e15714f8230065e29b01f0305c52601b0197ab else 0x5466d0625d4eb38a2c1cd8b8cca78151845a1d4eb3810b345a1d269f80a7c59a0c931780a6c2cd16871380a5ca722c1cb380a5c559160eb380a4c53a2c1cb380a4c2acbd068f80a0c9b13e1eb38097a0c9313e9b80916874b8cca780916874b866a3809061f49a8cb3808da0c4ba8cb3808ad068f13697808ad064993e9b8086d0625d4eb38085d0649a8cb38054e368305cb38054e174184cb3804b345a1c4c1b8045597a0d360b804263329d069b8041668b43899b802830d8cca70b802368305c66a7802174184c59a3801131660b818b801078b3260c178002970934f8b380028b43a4c0b380024d825d4eb3b8)))
private def raw (i : Nat) : Nat := pageRead rawp0_5 i
private def board := recover ⟨13,0x80000500000a0000140000280000500000a0000140000280000500000a00001400002,0⟩ parent operation 8
private def word (i : Nat) := expandWord (raw i)
private def move (i : Nat) := readMove 13 9 word size i (operation i)
private def ok (i : Nat) := checkRow 13 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 48 := chunk_sound ok 0 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 96 := chunk_sound ok 48 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 144 := chunk_sound ok 96 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 192 := chunk_sound ok 144 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 240 := chunk_sound ok 192 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 288 := chunk_sound ok 240 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 336 := chunk_sound ok 288 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 384 := chunk_sound ok 336 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 432 := chunk_sound ok 384 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 480 := chunk_sound ok 432 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 528 := chunk_sound ok 480 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 576 := chunk_sound ok 528 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 624 := chunk_sound ok 576 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 672 := chunk_sound ok 624 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 720 := chunk_sound ok 672 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 768 := chunk_sound ok 720 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 810 := chunk_sound ok 768 42 (by decide +kernel)
private theorem checked : Span ok 0 810 :=
  (join (join (join (join s0 s48) (join s96 s144)) (join (join s192 s240) (join s288 s336))) (join (join (join s384 s432) (join s480 s528)) (join (join s576 s624) (join s672 (join s720 s768)))))

theorem root_excluded : Excluded 13 (PackedBoard.pack (pathDiagram 13)) := by
  have root : PackedBoard.pack (pathDiagram 13) = board 809 := by rfl
  rw [root]
  exact table_sound 13 810 board move (fun i h => checked i (Nat.zero_le _) h) 809 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.ParentTable.T13

namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable.T14
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ParentTable

private def parentp0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0xc5817010030016025032930016012822044053062817082012cb38170150100300158668170100300130220c00160148240450148230748170260340430c40170160359030136900160148240320550148748170260340b40170160358f20148c else (if i<2 then 0x48a01600580340588015d30c017005c024005801000c0060005801580920458152016839a017005a0200056054005c0200058022828001480900328716017004001401100170080016008a032028a0b000580248058043014a0620b940170040016811a01700400338100014808c0328e else 0x100160228320d30e00160140228440530628160822a5017010035810016025070016012833042b620170268170200128600160148240450148648170260340a4017016035ca00160148240328420650148228948170260340d40170160358420c)) else (if i<4 then 0xf9404002c01481201140a901483a0a0802b0170100058049064808005c04d017058005802803502241500c63a000b005006801602980580e5017751c05c02b010019c10002e07600a404002c01401a010a0e608000a409006513580b804006c01381000580450840d else (if i<5 then 0xa409006001481201d40280100180052189017013004008a053008005c04a09000b8094064194009404002e016019018002e025111a9d402e015010005204806680b804006701000b00920e0014811841602e01000a411a02e0100180054048032858005804a0328d else 0x1200ca08419400b808e02e02000b018002c02501948c802e024808005804506000b009258001501240d0085052313005a028017010010002901401a025202e02000b0050044044029044a0280100180058024035022414834001500a00d202e02403201c908b0160d))) else (if i<9 then (if i<7 then 0x2e0940b04402905c5ac1682e0800ac530260800a89002c08aba41582c040180168c41c00b82542505a1243002b0940b28002d0501a4170a604b8341702904e0803002918e0b0200282800a42282e3d409c160200d0280148b else (if i<8 then 0x800c002a0a680b830e02001600800d408212000b00500200450288b1802d01380800400290208300042040014810c0c21a501000b804006101000b018002c0248b8005a020014810414e02001500b80d20810b000a805c069041828550152001700b005a04c0300d else 0x150418500160248340108530c68120100308400170100340400140211750170100140450170600170268160248500160110340428512805430170140100108158100300160600158a00150100170430500158128339468170140100100400148c)) else (if i<10 then 0x1c8005c00b003582460058009c035808301440c0c191002e005601a801580a8ee4600b8016004b00ce021805000ed005601280338086014006b0017004a00cc0200125802e009a00b0025006201800ca8016802a00920194056002d00960080010002c00940184080002c0082081c1100567005c00b80238f else (if i<11 then 0xb804006c0a405980401a42f000b009402602102981880e27f300b809a02c025018c19802d01000a410002a01181a438002c02500a408c06206480b804406c044029831002e01601ac40c02c0258188505440016012805204603182081d202e01181081180a80630d else 0x3050170158100340100668170230300148218c38d20e00160240160220520118718158244848170160140300158668160250340430100620d60168100330100160600150110140449850168100148400160250348412110160250148200148648c))))
private def parentp12_18 (i : Nat) : Nat := (if i<15 then (if i<13 then 0x160250c00160251d04e30170268170260300660168200905800170168100360140100300740100158a38160240300171068160250340420510101760168148100438168218300160248330410c10160248101000150170220448118630710140c else (if i<14 then 0x2e05a1001704b0d008086126280930168290ce0b4250601c60b810023100600170240da090550c61c13281602408009c200220824249060905c08c100201000b42602c100528170200402001702c04023417040050428100b else 0x4d005c0100014804501c000b002400650108028c15102c000580128034802e009801a0074002e005801ac0b1818200585e0cbd0002c009401a4017004c00d002100510128005c00b003580830388078c016802800d60224051802e00940190181002c005201a4041d405005c00b80258068010e02800768f)) else (if i<16 then 0x1941043871d28f0c0580200149100058048012821405c04c034021024802b0238608046f0901700a804006805680b808802504000a008a18a01000b0094069041828805c28301701205c430001601280ca0830160308059307017013405c04803000a008810a0170d else (if i<17 then 0x260f1016024832841940014824032841851011af58170240328410160250348100160628718100d00160248160218528620160248328a18164850170170100360100550640720968170238300148228f58170220100160250348410800160250c else 0x1649739819909a03c4817025030840413817026817024030017021830095017025017026816060102110532d41d500170170268170260350100540100700170260350d60100f50101141221468170240338170260318400160248328410c18170c)))
private def parentp18_25 (i : Nat) : Nat := (if i<21 then (if i<19 then 0x2880b180580240384016005a034010b713005c017009803501100530188070025a017005c02680c0013008a0310040095028e0b183020d005d6017005001000c0016009407502060900854016805c010005404281400110082095805c010004a041014001700420338100016008c0308e else (if i<20 then 0x450c00a8170632180a423062058124320e0052120328845160b8260240400b04002c08a4a0a31623000b02402310c294624ea05c12c1204005812831882246500160460ca20c120c2e09c801604a0d22201704b0c820c928b else 0xc80e183c4100005802500ca042005c06180442b20b062d0005802500cc0428148017005803502460170095013805c0158094033810805001d8017005c02500c001700920750208090045601700880308100165005801480800120080012808803082480a082c022308c6240005c0130e)) else (if i<23 then (if i<22 then 0x841463009602d050100140a71860b8240602800b82686a1082819502d058110300ac05a1008392628121a52cc005c1341604a0d02185290c05a118170400583087002a08c1953502d05411c3002a08a1908602d0800a0228b else 0x2941860e26b500b809a02e024019c1080a301601200ca0810a000a4090065042028449602e02680b808802004000b808e0600a4059c3081a0204909c88c4652419280058049034021814a02e02601a010c0a206000b80980680410810445449017013405c04c0350d) else (if i<24 then 0x61a960168150230320400658748838928a18b00168140230310400148240318410a48b38c28d18e00150248340430520618714a58170260170240320400750838930a18b00170260170238318400160240328410b40c28d20e00160248340430c else 0x1705a258d44494e631ca81a4017098359145418e732093685c260d44494c629c68005c250d043948619c0150923410a520a)))
private def parentp12_25 (i : Nat) : Nat := if i<18 then parentp12_18 i else parentp18_25 i
private def parentp0_25 (i : Nat) : Nat := if i<12 then parentp0_12 i else parentp12_25 i
private def parent (i : Nat) : Nat := pageRead parentp0_25 i
private def sizep0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0x1c412042150c2108441107c51044130823086430846109421084820844189021088240842410422085 else (if i<2 then 0x4040408203e868108080810e0c081020808e08041010a0418102100810248182021808402040810e04101020409d060808804040840204087 else 0x102108523084211042c10483084a208434090220b8610882408424104382842108c212042128821085)) else (if i<4 then 0x9100c081020808124140830204284020808704040810204482020808202080e20c0808104046060a0808102042010204b8202140830204287 else (if i<5 then 0x1020c0810a08082023408202042030204201020448508080810604081861408302045020210181020c0811e0c1010e0808402040840204087 else 0x208250220210220208248220608218208c0820820c440608220408240230608208248408c1020820901021820820c6306))) else (if i<9 then (if i<7 then 0x210218409820210220210218209428408408218208e0822021023840840840e470a10210220210220210250810208a086 else (if i<8 then 0x40401010040c050100402010300c040100804500c02810060100818020400804020a048080203010040601008440803008040c050100402010300802010080403c61782802010389 else 0x10218081040408b0404087040408302048830404101160418102181010204081aa4c4880a0808202080890608081080808130241820214107)) else (if i<10 then 0x8010020080c0100200802008020300400804008033780c00802008020080c00802008020080a0080200802038020200200802008240200200802058020300a020020080201802008020085205802010a else (if i<11 then 0x4082084082402182082083182202082406102204082a822020823040820822040822020820be08a082082386082082086 else 0x3028408408c0821820820940860821021820ee28408408e08208408258408610228610209218408a082082702202102206))))
private def sizep12_18 (i : Nat) : Nat := (if i<15 then (if i<13 then 0x808180808085008200808081808080e0878100820100808181008280808100838080808081008c81810084008082808080808200810084818080810080810088 else (if i<14 then 0x1c25084410843410481084a310428104410842a384a1184210f923104a1104331882f1882408824185 else 0x140203008040c010080402010083802010200402010200802010080802010e804020600804020100814040100804020901004020102004020102808020100c640c010080402010589)) else (if i<16 then 0x208208818409c08408a0820821820840c02040823821021820903820820840860820900820840840c808c08218209a086 else (if i<17 then 0x228208208e082082102c820824820861020840980860820880820840e040408408208230208608268230a082082282086 else 0x8080808082808080808900838080820080808380820081008080808080ed098085808081008100820080808100810080808d8080848080808280808080818088)))
private def sizep18_25 (i : Nat) : Nat := (if i<21 then (if i<19 then 0x40601008140401008065e0800804020100804020e040040205008040401008040201008280c020080c020100804021b0400c04010080c02010680c04010082004010081002010089 else (if i<20 then 0x4820858109021094210866138c4118421084e1104210c427094210842708422084330842508421085 else 0x102044010204101040408118040810210101020c081e018081020408a0c04083020408102140810204608021808402040810204081981c087)) else (if i<23 then (if i<22 then 0x20828080840822020823020820825880820860820820820f208c082082096088084082202082c0e082202082302202086 else 0x10205b8120040810214081020430102040811c0440104042010204081020408102040920204081160408102042810204081037c0870204087) else (if i<24 then 0x308a0820820820820ac4820822820820820820900820820820c208a082082082082b02482082282082082082402082086 else 0x628024004008010020040080100202400801002004008010020040b00100200400801002004070010020040080100201c00801002004008b)))
private def sizep12_25 (i : Nat) : Nat := if i<18 then sizep12_18 i else sizep18_25 i
private def sizep0_25 (i : Nat) : Nat := if i<12 then sizep0_12 i else sizep12_25 i
private def size (i : Nat) : Nat := pageRead sizep0_25 i
private def operationp0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0x3f27434343ac004d020c42832283004d020c100f940fbb8a3baa22830401aca60801b3e3396743c83eeb41e844493ecb42e74408004d09673967004d020c1c5bb05681ea0c0ea80e81c901ea0c4a0c0d940d81a801c90c4a0c29364a39e8004d020c1c5bac56b16c81ea080e81c901ea0c4a080d81a801c90c4a0c292ca641a710 else (if i<2 then 0xad8c2ce710028244e805102d270681022834a1d22c860d52024a908d2c2c8608b3043270eda43fe91061c23ca08cac35c30013439c610e243b2808036004d0d70c2283001340c0d94032228309224004d0d68c3ae60f4a0384580134020c0b2183c6b08006004d0083036c710b0c0c0b88d2c3c6b0972035830ef9836a70de2c424310c18004d00134358300618228312 else 0x134020c7250601440a006004d00830080f8403e40a40a710004d0b39c014409d2035630f41c404700134020c1098c004d00830080f8888c2b630c691dd698fa2dd9d280134a04180134020c0616e2856807a8080e8072401ea03128080d806a001c9031280c2900134020c0916e34568e03e440f807a80c0e8a03a01c9007a80c4a0203601a8007240c4a030a4140c92)) else (if i<4 then 0x5f4a00134010600c0f941f3007a810a182001918b30b91017429fdb38009a00830132302fa506cce911522155a4cf18009a008312078c01ea05f0a8915200c30004d004180103e13130004d0030c0f7b000b28308a030ca0a71012158236c2f8870bca41c07424ca07ad200134010602056838191d50a0a00c004d06f4e020321f16025e9078160dc201fa4044270009a0083015b183d4813 else (if i<5 then 0xa03e580f801341c0193006312b0830c2e650013404018949c30018840c3745141163ce60c52c01c910810314b00830004d334d626660f31401a80072439a36762e316b008303dac0102e14e80be15085a8850c90018eb10292b0e8143d8a0dc94004d0d48c2143001342f850061832c70fd943a431500641cb10f9043650013435030e90c100a80134020c0d40c2b8312 else 0x1840ca8c0ac1009830081200d83bc90580e8004d020a30004d02c240440ea600a82c443ec3283fa70004d32514a480a8004d319148d40d8004d0140e8c80d9200ca280abac09812aa032a9042280e0458004d0004d0004d0d00c8cc0c831c9090468004d0020c0b8569e8498b00c9e00982d65041661fa008004d0020c1c849a6c51838631bc098004d0328c0004d001c90078c0704586c0c99c098004d0020c14))) else (if i<9 then (if i<7 then 0x4405d82ea7030280122c01c245300a82fc701c244fc0a81c4500dc300dc30bcdb81c2403308013890122c0128b01c450332900dc301c2400dc34c096850db81c244b40a8128b00dc34a896a10b2834050122c02d0703028012ca0326b01c240128b0140f8004d4780a8126b0230a02c24020a303ea702d8603ea7020a306c0182cc502c2402d8602389020a35845f8322a0004d020a302c241900c8004d12c0d94 else (if i<8 then 0x2f0901ce7034880156b0004d013430004d0004d18c028200e8004d0004d020a303b48023890080e8004d012aa0076401343032a90004d0254700f67032a9039430004d02547001230044303c83016a90220603107006080004d0020c0004d0020c02a2700764033c30004d02a47004a6013430004d02468004018254700f670004d024680040182547001230044353406808a101ca600dc35e175c409c81c4514 else 0x7f38241fa01b860411c80382801c141180382dc780382808090c914306801809358001344e8050004d00026802032038480070500b2200450c132db01a48018550053a005c480004d0120940849e0009a0020c00607c0ea8c0611401c242800340228401b8600764007a3007720069920128b00f7480c92805bd0031e900e8380d2a0025160180f807a3007720063d200f461a4b7c01d9002fc600ee6010b4005b2401dcc02ba715)) else (if i<10 then 0x1a8001c903c16838178018600bca0040180be9010e580c0b8042e80e850018600be9028a8036e70048480040000a114c218a4218a00694006a9006808a103006844068b40697406b3406808a111c2083c069c006be806808a1064208004d0fc919007b85020c5406808a10004d00c0e83c8283848806080004d03983011e70004d0020c021240bc218004d0020c0b02186406c9806808a101c240f0488070514 else (if i<11 then 0x3d40e0569e0b429e6047c4006180cb10004d24805007a8040740c0e847c4065880081014a2502c5001347e014080ed02c5096281f848004d06f8e001341ee60362107c18001346601401ea0201d0e1565885c01c9003d42a42e560b40c0d830b5006a000e4898169282f0061805e500be90e2071a1ce002687802803d40503a222ac50fc8981d0072400f5040fc8781d1405a0606c185a93 else 0x2d100788414c1021e5053040c3981485a28028009a001350ea3c0e65429610b0060026a08028009a8000a0200c1c860160206d041d8300e650310e0a6880f008a0018448a0780400269c8028281d704d211f100186032c409fa820648004d06bc400134ce014004d081cc0f93042e1c3e6c066cc1042c0026830c10009a5c00a00f5030c10020400134ae01401ea0201d001340400c01c913))))
private def operationp12_18 (i : Nat) : Nat := (if i<15 then (if i<13 then 0x34402801ea0004d33802801ea14c2e8104147c23807c347877b99c4a182e807c338cd7a1c2ea0013807c300b01019620206f8196202a0600e450046f81c860196201d8801ea92d502ad0698140b2c8028004d2c0028140e8740cab49d80102230738154a0004d001c9195fb82fe70004d041210004d288028094a89c0b801020004d2740283a82028270004d026e80080187801828270380106c0b8010200e8514 else (if i<14 then 0x16024527a0cf110c28938df03914127300c2ea00c5570ba02c50004d1d13501f0c002683c2ead85d01f0c072281c86016025e0ba03e1815c90305d00135ee4ec0c2e9505d5a0ba03e1806080405d0552817f38004d01d0a0013418175642e80f86072180580806a7021d202c04035380e4500d4e04c300a410200101cca0a018035380981022ca053180c75b58028009ad431a09030004d13 else 0x376b540028004d538678d0df8004d52c02d29a6821ca5201d81b61518a28004d510028a802801c90a002d00168080d801a8001c94f016cec17804a28004d4e002cdc318004d4d40286c02801c906402cc4168100d844f58400d801a8001c94ac16ca8178080c8283180f2601b610303982c87c8c8781b6100c01801230183f80f460004d001c946c838041080040000a15b0298b8228382280c2294c22807c314)) else (if i<16 then 0xee60010263caf84c0182b21037ea0004d027a30004d620028004d0040180a6101c01817e31a4eae04038198203821194bd81f2a18dfd81a2701d2101e62027c34b0a78268b5d4028004d1692a8004d5c53380b22034260004d5b40294c0282f6100123001020012302b41135a1930a8c30a78004d588029200280b220012301b6100f460272a013435681d825ab560028f9568004d0080cd501d82a685486794 else (if i<17 then 0x4018004d73c028280df34aaaccaa8004d0180d8780cf20aaab8aa80f462b010816a92a802f08bc858018004d6fc02a940282a27009a203ca3284b48012300f260004d6d80282a2726d8f83841264b480f06036016bc8894c0181b6124c66818a801d41027a300f46027a30226623181c5d79e8c1b828eb684028004d0004d67946a10df8338766c17840620004d660029f8029f55d97c798004d64c029e40294 else 0x2645c41218f078633d4018c418c01d909190b4ac659e000c8d0c6020028c82581205a0400a752bf00764402296000c654863007644807dc062a0fd9d30004d3f2014a50c6fb82926c14a5400e4800600ec800a611b050405f8cf79413552a80e7380a22001dcc020e800e7386f03267203798dc80bf1805b2402fc601f8a250755e000e02ad6778029886c40bb9c18019304d8820a0800134eb8050480dbaa55410742056022e59695)))
private def operationp18_25 (i : Nat) : Nat := (if i<21 then (if i<19 then 0x21b400135278050012300081002ea801fce00810c9208400100001429c829aba16c14092028494a400c820044e09200ec801da80408652337e02d924841a83418c0610c01dcc0403186031e340c68d00314c31803b2002c88030461047580c119131f2014c203031c5218c640c600ec800608004e1009e0c850a14243c8002685c4860048e0132300ff080670881081868c7803040027090b8038583c80026a1400a008d1000c215 else (if i<20 then 0x92a2c0591001402118acd1a6ac05ba9459930280180026a8800a1f8050f8b68002683c00a018195a4b68725b406324b3005033a8020410001353d8050004d4f20143006b3b9770240196a5d40013539805022e44e29d557316138350014400d2402400a068ce0899980026a6800aa700503c2b01e2581c2ba0009a9880283268d4706a01f8e5141f80f8525c0da0009a96802a800141000a0035003802caa0bc063ba028190143695 else 0x32af5b72e6439730004d59a015b300a01973019a200200c0c1a8d70676b4388fa1c400135618056a40280c1c4010e200288010e957a4047407600246001440020fc0010000142218308081ac6c0035980107c2680382802804e8857198fa80541064022319e702436d521b41c0da00e0a1d88bd4a1b45c0061186d0070500b7532d52600c101583c800269832da2996d14804d321b4500061506d23c01d8000c01c1402e140480195)) else (if i<23 then (if i<22 then 0x3f01c4c80e2100710058a008d480e0e20009a14802c122140718c278137b43883c69c01a9c258057a4d68061c5e70e20e87100e21003538030f2f107107438803538b035a108712b818bb80c41606273803824018035383800a0009abb802ba80143400ae918d288c680d3500013404c082781a80026ae400b229910004d3900149834a139a50120601545adc556028030004d380015bf54e47aa702bea5aae34001340d8052295e95 else 0x6014980228380f0004020a024014ada58058c447a0223c3111e0009ad180291a0148c02ba18090004d1f20148800a438153d809e7a02403785b385502aab6720140e4900738b006087446f7340f2050791e8199d20cf30066030330c00191600d050071c003d0c0180026b2800a6f8051b80281c0140600c060131a8ab8d29bc091078f9570016500c0146406b8d8352f4fd80404c6001e0008017804803538d61aafd08f0546495) else (if i<24 then 0x20140010001b022041ed0e0f78c07a0383d074018f600cd700740003e4c01802c50046a5c19bb9a4dd8ec6ec001349b80531802a6a0466301fbd8859fc429822147410a0009a97402a5a014bc00a2e00500c02a520465701e0008095404806d0bc109e59839da81c80e0e42c006600034d401eee00c016a525005011c823201760352539a90004d6ba014a400a0680544807eb21f5100fa4f87d0004d6aa0150c00a4d8050ec0295 else 0x200001000880311c018ce00c9d0067e0035ac01d3200fb10060014202002dda16dba0c28c06b3c800ac20068f003d38010004074a024150062b80323401ac400e8e007d30030052b73a0179c11f4108f5484790423c5611e0009a9f402a9a014dc00a2280508c0295)))
private def operationp12_25 (i : Nat) : Nat := if i<18 then operationp12_18 i else operationp18_25 i
private def operationp0_25 (i : Nat) : Nat := if i<12 then operationp0_12 i else operationp12_25 i
private def operation (i : Nat) : Nat := pageRead operationp0_25 i
private def rawp0_9 (i : Nat) : Nat := (if i<4 then (if i<2 then (if i<1 then 0x458003d715600a7c41802df0a700a3c276e01708300b7c16012eb051809fc10602df0136097c043837701060b7c02c146b0098bc5c025c24f00870ddc020c2df004988fc010e37700418b7c00832df001c29dc0043b7700106b7c0038ab6816e0c0a03701b680b7060a01b8176805b830a005b832800dc2d9458003e4cc1800923c004e45e0c00914609c2449801790ac180241383009027c08e4051827900a70ae401b0609002e0c2400af339000c08e21c000b82b7001608b70058216e016082dc058202dc160805b858200b71608016e582002dd6040045a808006ea02000dd80402dc201000b78004001600020009e else 0x40b83016f816e0602f02dc0607e0561262fc0a70ac1980dc1a6c3016e0605e02dc060fc05b8062780b70065f00dc5c47e01b85c2dc02dc0c17805b80c3f00b700c9e011830b7c01b899178027062df002dc0c5e00560cb7c005e0d6f5b800608e86c8f00fd0ac01817a0f0b702741560b17a8270060bd04e001a3a00d8032f400b8064e2a72dc02c5462dc058a4c05b8b11362dc1621365b82c4022cb7584af3300b094609c16127c08c2c249804ba848f0049b08af33016114e1582c227c08c5844b809b508930097610a70ac2c214609c58425c04db081b89f161028c29d4205182758409f051b080dd36161015e662c2016e45a82b30015f0538560160a304e02c141800b7825c01b0b04af002ae093002e2c11e00265a3) else (if i<3 then 0x4418370a3c41805b93c3c025c8bc2b0830a7c2b0418a7c2b00e26dc29c8c09bc29c24c17c26c12e2fc26c05cb7c25c24c2bc25c098b7c24c0f0b7c23c0dc2dc20c05b97c138830a3c138418a3c13820ca3c12623c2bc09b04bb7c0985388fc097026b7c09303cb7c08c20c9fc08c0725dc08b070b7c08305b9fc068f00b7c0608f0b7c04d8b88fc04d88f13c04b849b7c04988f33c049835b8c04981eb7c0478dc2dc045a1c2bc0418dcabc034980b7c030498b7c024c47b7c023cdc2dc022d0e2fc022c1cb7c01168733c01160eb7c0106af33c008b43b7c0069f0b7c003518b7c001a9cb7c000d56b7a5b80181ba4f811830a4b80360ca2e23c01ba1722c01ba16e01813a16e00c17a13438017a0ba1c01ba0a304e0ca098300b7a08c47827a4 else 0x51614e046e478ab027716e21c13b8b704988fc5b80e12ee2dc0389b70fadc230b86e24c25dc37097136e16e83028f0b712e12785b8830a3c2dc0b26d61305b92eb07d6e118b83c2dc24dc1e0b7126e0b74d825f05ba0c13f82dc20c9fc16e07126e0b701c97704c2dc4bb8260b725dc0b74184de05b841a6f016e9311f80b741897c05b8834be02ac832df00b741927802dd068fadc20c059d6e0038a76accbc014f52e12601fa8f006e16d41803724ea0c00dd1f4cc20c0afa66070126d3301062be9701361274af2b00a3a57916007d28c01f2de93602e16f4970260b7a4583805bd20cdc02be9060dc14748303709fa41803749d20c016e3e8bc10615745e00728da2ac09c47d14600fade89b01716f44b8130b7a24c0f05bd1160e02de88337015f44186e0a7a5)) else (if i<6 then (if i<5 then 0x44785b80c7f1188307cb7c4193e0464f10628c1393c41866146df0f8ab1b093c368305c2df09b2dc0c0bc2614e07a8f09303c6eabc23c6e2b0b708c4183eb7c230830fadf08b070dca7c22c1c2dc7f08b0706ea3c20c561f2df06d060b8b7c174184c2df04d8b81eb7c12e260b2df04b81e5b93c1160e372af0458386ea7c1160e16e8f03d660b0afc0da0c172df02e8324c2bc0ba0c262df022c1c6eabc070a70628f01b4189733c06c1843adf01a3c0dc9fc05d06498bf011e5b818bc04583adcaf00da0c4bb7c02e8324ccf00ba0c26b7c022c1d6ebf006970dca7c01741926df003d7acc2da93002e062e94609c0197a4f8118064e92e00d818ba29c2b0065e8a304e0193a1b8b88f06e866126dc17a14e158182e82dc3c2e0ca0a304e062e8230dd388fa07c6e2b0b681b8b88f1ba053856062e805799818b92e00d8182e0adc4180af82b708302be0a5c4180b7aa else 0x457822c1d6f8ab24c0f2df1561168717e28c8b070b7c51827419278934609c9770dd4e0392ee16e22c1ca3c2dc20d363f857a5c09adf0af11e6e16e15e1168733c29d061316f8538568324f0a3458385be14609d068fc1743828d3f82dd068f04f05b83d3645e0af5985c2dc15e668312f82ac8b072df02dd1e3616e05ba2d0e13c0b7419262f816e45a1c5f02bccd0649e02dd168713c05b916872f80b720d2e3f015e8b075be02bccd068fab302e0c15f54e4601b2dea708308c5bd4d82dc0197a8b0706e1475160e01ba5ea0c3e1305bd41846130b7a8301784d6f4cc034982be99800d3e57d2b06010eb7a5391806d6f49b1703c2de92e04cdc57d25c0986ea7a4982c0b71f49303c16e7e9160e02dcbd20c4f8118fa418518271f45e20c9b07e8bc1065193d13a0c046b7a2710608d6f44e10611ade89b0262dcbd12e16e060ba25c0f0b72744995e28c9e8931564f91d126078dcabab) else (if i<7 then 0x5060f878dcabc9c1625c1cb7c9713058dcabc6d060b8dcabc4e4583846b7c4e01a4c46b7c45a1c462f1bc45838bc46b7c368305c5ba7c2ea316e060bc2e830986ea7c2e830985ba3c2e15a3c9c2dc13468b070b7c0d916872e2fc0d1e02f16b7c0c4c26cb70bc068f1587cb7a26b700b818ba262dc0b818ba2616e0b818ba170b70d818ba0b70f0b818ba046b713818ba0462dd3818b91f04e01899b85462dd0609f853e16e8309b853e16e1069b8536097518b7852e87027c93852e1269f0b7852602dd068f8516874980b78516870126b7849b04ba9cb78497093518b7849311e9f0b78455a9c1069f8425c5ba0c938424c2dd068f8412e872bc938411687518b784045a1d56b782b70116872b82b3008b43b782af0116873382af01160eb782ab0831462f82ab022d0e2f82ab022c1cb78297458380b7825b8478ac2d825b822d0e23825b81168727825b808b43ab82538561069b8251827106978247a304e24d822dc9b04ba7822dc8b43817822dc835380f822dc4b849a7822bc1168733b0 else (if i<8 then 0x44f96e45a1c5f1362dc8b4397c4ba1c559269f1262bd160eb7c4988f559ba9f11687518b71bc368312ea72df0ba0c93518b7c25c4c8b55adf04da5d068f33c136974187adf04583add56a7c06d068f49adeadd188313e27ab72310627caeadc8b438b81fab712e264589eadc45a1c1b2bab70971322caeadc1160eaf23aaf33022d0e9eaac368305cb7aa71b4182e2dea9c2e83098b7aa304e22d0e6ea7c458386ea7a9b22c1c3729ea4c462f20c9fa9301706872de96e8b438981ba5ba0ca32702e96e419464e0fa5b8368312eae94609c8b4397a2f5184583ade8b72e8324c1ba2dc2e8324c8e8b305d0649b7a2bccd068f04e8af0ba0c26b7a29c2c2b41a5e8a70ac8b4397a27d160e16e8e89b068706ea3a1e372ad0627e85799a3c6c2da13e2ad4e062e84d6e834d81fa11adc4e8324e82dcba0c269fa0af3322d0e5e828caf55818ba0a32706872de816e8b43899ba053830755ade813835790eb7a03745834ba4e566af0018fa795991e560c04e56647805c19394620c1f1baae5160e371589f94187c261ba9e50614e1e158bb2 else 0x5462dd168749a7ea8cda0c4ba9cb7a2bccd168749a7e83eb755a9d068f94f85ba2d0e266e4ab539160e4fb79136af3322d0e5e445a1d46af331b8a4d462dc2e062e22acbc5d0649b7888d6e2722d0e5e215e668b43899b85160e1f1b9564e113a0c3d183eb782934e1582e062e092e9c2b0d818b8226579982e062e02a7045a1d56b78085195eab41a3e020b745a1d269f80556a74180fade014d82dd168713805360b722d0e5e014b8ab22c1cb7805069b09f09ade014193627c3cb7804a7518830dade0124c47a7c6eab8048c4189f55ade0122d0e970dca7804831192ea72de0120c3e93518b78046d0625d462de0117a0c9313e9bba))))
private def raw (i : Nat) : Nat := pageRead rawp0_9 i
private def board := recover ⟨14,0x40000280000500000a0000140000280000500000a0000140000280000500000a00001400002,0⟩ parent operation 8
private def word (i : Nat) := expandWord (raw i)
private def move (i : Nat) := readMove 14 10 word size i (operation i)
private def ok (i : Nat) := checkRow 14 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 48 := chunk_sound ok 0 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 96 := chunk_sound ok 48 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 144 := chunk_sound ok 96 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 192 := chunk_sound ok 144 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 240 := chunk_sound ok 192 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 288 := chunk_sound ok 240 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 336 := chunk_sound ok 288 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 384 := chunk_sound ok 336 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 432 := chunk_sound ok 384 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 480 := chunk_sound ok 432 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 528 := chunk_sound ok 480 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 576 := chunk_sound ok 528 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 624 := chunk_sound ok 576 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 672 := chunk_sound ok 624 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 720 := chunk_sound ok 672 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 768 := chunk_sound ok 720 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 816 := chunk_sound ok 768 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s816 : Span ok 816 864 := chunk_sound ok 816 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s864 : Span ok 864 912 := chunk_sound ok 864 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s912 : Span ok 912 960 := chunk_sound ok 912 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s960 : Span ok 960 1008 := chunk_sound ok 960 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1008 : Span ok 1008 1056 := chunk_sound ok 1008 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1056 : Span ok 1056 1104 := chunk_sound ok 1056 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1104 : Span ok 1104 1152 := chunk_sound ok 1104 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1152 : Span ok 1152 1200 := chunk_sound ok 1152 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1200 : Span ok 1200 1248 := chunk_sound ok 1200 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1248 : Span ok 1248 1296 := chunk_sound ok 1248 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1296 : Span ok 1296 1344 := chunk_sound ok 1296 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1344 : Span ok 1344 1392 := chunk_sound ok 1344 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1392 : Span ok 1392 1440 := chunk_sound ok 1392 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1440 : Span ok 1440 1488 := chunk_sound ok 1440 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1488 : Span ok 1488 1536 := chunk_sound ok 1488 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1536 : Span ok 1536 1576 := chunk_sound ok 1536 40 (by decide +kernel)
private theorem checked : Span ok 0 1576 :=
  (join (join (join (join (join s0 s48) (join s96 s144)) (join (join s192 s240) (join s288 s336))) (join (join (join s384 s432) (join s480 s528)) (join (join s576 s624) (join s672 s720)))) (join (join (join (join s768 s816) (join s864 s912)) (join (join s960 s1008) (join s1056 s1104))) (join (join (join s1152 s1200) (join s1248 s1296)) (join (join s1344 s1392) (join s1440 (join s1488 s1536))))))

theorem root_excluded : Excluded 14 (PackedBoard.pack (pathDiagram 14)) := by
  have root : PackedBoard.pack (pathDiagram 14) = board 1575 := by rfl
  rw [root]
  exact table_sound 14 1576 board move (fun i h => checked i (Nat.zero_le _) h) 1575 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.ParentTable.T14

namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable.T15
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ParentTable

private def parentp0_6 (i : Nat) : Nat := (if i<3 then (if i<1 then 0xb804002a04000ac04806a1d000b405404903302ac05404708500bc09a069043829839202f01681b010c267016813058c02e0255b0005a02a024819015602a023819025402f01201b40480a9063882405e02d0360a1c05a028036021064802f01601ac0580a90160d else (if i<2 then 0xa405806559500bc05a02003000b019c02d01001ac1120a7010039439a02e010019c04002d06000ac0942eb017008005408001680a80d608a20000b404a06b013829c18b00701780a804002e04000ac04c10e017808005408b010009808810409000ac08c0641568d else 0x8b1523159682e0540804402e0800b4250672800ac1504711429e9582f05a1001704819c0bc140200c009c638e00541183222805c1001682508822c530c505e41012ba57800b4148460ca2106482e0904981684930a090e20b)) else (if i<4 then 0x4701d400bc0268069010e0624017802d00d8081c016804c2dc000b4015004900ca0210065802a008804a8017802400da009005480c5041200bc016806c050a00b4025002d00480c90016804b00498a18017802f0098008001600a8005a0080030002e00960580016802900d800a4054824e005a00800140f else (if i<5 then 0x1ac10c0a5243128005a02602282240500c707300b424a02879500bc04002c04700b4040069043008029602001680a80d608a052088005a0260358218149204017813805a04b032833405c0260100180054046032040005602f035021814828001680a809208b0150d else 0x33015ac60178170100300148648178200168128330428520e30f00168128350168220140738830928148168330d24958178170100340100530600178268338b70178100340438150600150238331560178100338400168258331d40100168128c)))
private def parentp6_13 (i : Nat) : Nat := (if i<9 then (if i<7 then 0x186005e0134890002d004c011404580270088039c0178126005e012c01401a5005e00b4102002f0097201c017802d004000b8045802e0040009004000290090059c0c0002c005801a4017004c01900a38017802900800090054802f008000b40230148005e0134032002a014000b4025006604c000a80248f else (if i<8 then 0x248330429300168150228458550630178828178a25428178200168150248458150238320850178268b48c38d26420178258178270178100300130700168258350d48178170100400170158368171600168150248330558150750178268a48b38c else 0xa005a0ac3614e05e098100601560a01604005a124638e0052118f4a0705e0803508005a1257002b09219c4302f9da0b81006705e0803002d2000ac1206a10e0bc636cb05c0ac138681000ac2506610a53417020052200150b)) else (if i<11 then (if i<10 then 0x5a02580cc042968a017005401000d2054005e0200200016805402481160550058025021209380586d20054014005e0200100017809c017810e0a3805e020034001680520358114054818e073208001680520230112016804c033020e014028c017808e0d2e914017805c010004a0450e else 0x100838158200168250d0015014033814053226017813815020017850015023097017810033810016824832880015824813043052973816810016825034860016825835042a20016825833012852ca40170158230100568170100150400150b00c) else (if i<12 then 0x1d0017008001682c00168052034810c1a4805e027005a0250140016808c222805e0240040040005a015009204581540648b4001680540248114017809a033805a094805a023030e0d34516017805602500ce010005402481c00178048036805605480560f7005e01000d001680940330e else 0x1a810822001680a40880890520f2005e04e017010005a0c7017010005a0440b000b405406a0438290bc802e024808005a04406000b405206a0449d0005602a023822805e049033842424e144d9600bc05404601000a414002c02400ac29a02f013808005e0800148d)))
private def parentp0_13 (i : Nat) : Nat := if i<6 then parentp0_6 i else parentp6_13 i
private def parentp13_19 (i : Nat) : Nat := (if i<16 then (if i<14 then 0xa405c04d017373805a02a013808004c086010030005004401485a005a04601000a414002a02380ac0942a70168100052320015812404808501500ac85644a234921494928d01700a805204001482a41d402f02380b804002b022029804002d025819028002d0258d else (if i<15 then 0xc30150100130400151200170253248168170100338400150130860170100300130d20e00170250178430130124728158168200170240168750148200160b0016826016845017826d900170148140330140650178230168248b40168248330f30c else 0x5e026805e02080c0016805203481040a0005a01500920318102065005e08482460a102c2d506a80017805a0168054035005e0258048020014001502800150358017009a0350110053018001780980148114016019001780920170756017005a0200054056805a010004c040005c0238e)) else (if i<17 then 0x62805e0400f10800056022015022805e02703484242461418f600b404002f010018005a04a085808005e02003700bc040060015040404002d0b000b40520690410c9c04002f01000b811a02f010018005a029034820830002d01501240c20aa01783a42041213000d else (if i<18 then 0xc38100158250310151200158250310144b68170140200150178200400158248308b68170100100151038100170148178200400150148348408a50178200d10e0015811015045017813834884890a900170148178200408500150148348418508c else 0x6a1805e0280108080056020017020005810001580800c002c0e000b004002704500b404e060017049805616001680940d602e053903805e028010008010002a01001800520260b5808c0801c5010008005604a1310a0005e02a01000a015402b01000881000250210d)))
private def parentp19_26 (i : Nat) : Nat := (if i<22 then (if i<20 then 0x108100300150218308840100168250320408e0015817821045052061870b950178100160100340100770100168100330c50178100370169100178270168258348668170100308100500158120350f00168128210458120628120168920a16400c else (if i<21 then 0x238330408858100100168230d00168100168230528178208300168208b0016810833843050b83b906f38178170100140450100620158100318400158100308e00160148100300118610700150130309a70168100358411f68120100308400170c else 0x28c05e1381684b0c4328731007560b81584a0ca2b4170210d40981006004e0803002d096184d202d3c009c20ae0d540b417020054100138411da4141002005411c320813c00901704005a28860027088185a602d040080168b)) else (if i<24 then (if i<23 then 0x168026004680150066001780268013001180210064807380e580178104811181210361837100178016002500148044801780178025804700930016002580d60015801400340115801701340015801601638016802500177a4180178016802600338043005000770016002580338043005000d680178025803500438053006010 else 0x158063058e01680500230118013018c071078c017805a026011a0150198017809a0130044054831601783920f10b85b30005a025805402380cc0418144085005e0118084046815206381cc0818244124805e016808c031810406601cc1a3805a014008c046004c06301c608108cc0178e) else (if i<25 then 0x4e05e12c318800561283194d05c0a42002a0521a4751032400ac118271140bc13869212e301784d05e100168490c820c5114005a1281788914830c715c005a12c150470cc2087502f0441b4448a718c388f482f05a118310b else 0xcc0930286017830401780984f1005a025805402300c6040005402300c60a5005e01000da04481400168092124805e0168080016015818380401a30040016874601000486f0005a025805402300c6065005e02680ce04301440c3805e01300c8103005e121805c141005e026558c0178e)))
private def parentp13_26 (i : Nat) : Nat := if i<19 then parentp13_19 i else parentp19_26 i
private def parentp0_26 (i : Nat) : Nat := if i<13 then parentp0_13 i else parentp13_26 i
private def parentp26_32 (i : Nat) : Nat := (if i<29 then (if i<27 then 0x2a0401a4550c81cc0801684a0ce6101002d3c00ac1406a05e12c3102f0924a4a39638580b41002d0842981002d0941a4438a61846801684a05e108178481d20bc9382f2cc60bb502d0400a8230a005a12c150431540bc268b else (if i<28 then 0xbc0880a9016839820802a0a1809e85402f01600800d6020017032004012e016812c0d208601007b405c027020009014c02007000ac052043045029c1883a71e20f8005a04b01381180c40c701580b424c02e02386100501c2013e82405c02b02501980400cd0170d else 0x3400158140220450178248338848938a30b1013e560178138100468178230168100168248500168248318b0016824832041943816810016825835043051881890016825835043052061a410168250100140548100168830918100153000168250c)) else (if i<30 then 0x2c090d381684b0d421c520c20561203048d05c0a4230261000a824866254520178440c00b42506710c2893382e056100158461983a88302d05a118310a005a12c330824800b42586910c28ab258205a1281002d092324738b else (if i<31 then 0x21c1441aa01000b409602a02102a805e04d083048860002d02580a808c06206500bc09a1270a30588f41a06017813805e04d030033405c04c030053005a0400d06f0005e02e01580800d002005003b404e02003005a005602003000b0096227017812c0400870500d else 0x8004c100017011c04002f05000a841802f01000880400a406000bc046020043828005a0460110210146429220492405e02d010008004e0a00160080046080016011035c02d022018804002013500b804002a020009818002e01581b405c020014820005604a0348d)))
private def parentp32_39 (i : Nat) : Nat := (if i<35 then (if i<33 then 0x108200138220940100108200150220f0016825033a262332404760170118200110208668168100168178200168248600168250348c00168178230100400168248310408a38100c0016825034843051060a552632706f50178110100100408138c else (if i<34 then 0x72020100178015003680148016006580748081cc22801780170026803400170020006380168025003000a00017802600358044005381170017801700240010004000178026001000440010001600c680d600e480f3010002268017801680138020001500538060001500240032004000158024803180f7001700100015004590 else 0x940c0005a02580ce01401480610a442a0005a02580d4017809a034810e084805e01680d80c3805a02600c60410446121005a01500d80444887230005a02580d4017809a034810e0518252017805a02181180520184103805a01400d8042014606105c8181805e026805804600580640e)) else (if i<37 then (if i<36 then 0xb409606a01781341880e3017848805e343017813805a0881f1100005a04b03500bc09a06707380bc248143017813434402be1380bc09c02d025819019a02e012808004a08001501140c61280a000ac094067042828c59402f02700b409606906680b80400600158d else 0xe2c05c020015010814802f02000b409606a044828834002d02581a81060270610094c4e64533180bc09802f02000b4092740016812c0ce02b021031404e04509180882c402f01601b41160a7062d92405c02b022023405c020015021005a04b07000ac0941ca0100d) else (if i<38 then 0x320140100300168e40f29010168258350448100628100160920100161c00168248168228320628120168318a20160160340128f1012e650178160100128420510600168218a70168258348438528618141268170100110438168600158250310c else 0x2d0921944002f09c09c438a305a0b0d702d0961a4438a51863881784d0d6224538c51c0e34170270800a8220c81ce0b42394305e138361c205a12c3502005e3115002b094094438a418409f9582f05a1001484519c0b4250b)))
private def parentp26_39 (i : Nat) : Nat := if i<32 then parentp26_32 i else parentp32_39 i
private def parentp39_46 (i : Nat) : Nat := (if i<42 then (if i<40 then 0x198cd026a07d480bc09c02f024018810002502181882941610c0451c05e04e016812c0cc085051043405c021010018005a043030042024002e021818055402f027008005e042030009408412a017813805a04b05680b808002b02500bc5005442b05b16dc77000178d else (if i<41 then 0x538618708803e58170110100308100650718804750178148110100300108628700120200138210148e68170138328400138210300138140321958178108200160100350770178200138200c10d0017810837017820014873880016825b14b238c else 0x6900580120062802d00995f18017802d00920094020002e008e018c04080a0028c05840c0002f009c009c02000a7018a038c016802c00800218050002e00940780017004a00ce020c050844e005e00a40220060005400800140084014000a4024018d035607240f3820304420900356802e004e01080450f)) else (if i<44 then (if i<43 then 0x14021853062871812091011d650178158128200450520770178228300148230d58120200168258350420518120710129819900168258330168218620128818158220b1012fc27d00168258350448178260328410928a20b18168258e10168250c else 0x69110838178490d020c1784a1c40a8219400541243308314408e1602f0921984102d0961a8430a52800b42506610a2931582f09c0b4250661980bc2202005a12c3508914c308a002d096198418a204aba1833226800b4248b) else (if i<45 then 0x320400170248100428b18c00e70128178200130508600178248340400130218311c51d21e02c58170150210420508603350178260158220300178200168230328420508d20e08f0433441c500178168258170240300178250320918a00178270c else 0x5a02580d4043014a062005e081805e02680580c1005e0169a886b19b000168096035010e053018a072005e01600da0120306017805a036805e0228484017805a036004a01501960130086017028fe53805e0168096033810805001dc016009603201020500358017805a025805e0250e)))
private def parentp46_53 (i : Nat) : Nat := (if i<49 then (if i<47 then 0x178270300168250338410140f1100015825033843052861014023ae60168100168220318630170100118400168250338418f11000168250338430520618168234750168150238300150230328420960168200168230328418178611219311400c else (if i<48 then 0x2d050100168460ca39c8182e0401a0401a005c0a02002608a1887690a2485026502d058110300ac05a1008392628189b22e6005c0ac240650541001584a0cc208141623000ac2506610a2881404755a0b8150461142a0630b else 0x186070005e02680d20438146122805a024805e02300c4040005a023024a0a0005a023005c02380c806208c801780560160090030005802401ce080005a0b683160d4838e0f18400017809a035805a021818e0718ec7294805c0168098032010605001da0170098035010805181800e60e)) else (if i<51 then (if i<50 then 0x8714a310719012da0b8148430c00a4230e820e490a182d092190e002b0941a4430a418702c1702b092188400270881809682e0880bc200a005c11c302484cea11506c9dcfc1b92f43ec00b42586910e2981784d0d6224538b else 0x93005e04e017811004e04005000bc0900600b4061034040a21391188c6480017813805a04a033821814410c017813805e047012010005a0490328400052046032871c3c620001681180ca0841d40f147c840001681240ce08605283101c564a017813805a04b0348d) else (if i<52 then 0x250348438530620718813f60178268178250330420500858948a38b28c18d00178268178240330410500168248330428510d48e38f29019100168250348438530628718816658178270178248340420518168248328408a00150248328420508c else 0x1785c260d64514e631ca81a401789a361165418e732093705a258d44494e629c881a43d685c1589433908519d885252a32cac1b4017054248cc419447521093a88b1b00158a)))
private def parentp39_53 (i : Nat) : Nat := if i<46 then parentp39_46 i else parentp46_53 i
private def parentp26_53 (i : Nat) : Nat := if i<39 then parentp26_39 i else parentp39_53 i
private def parentp0_53 (i : Nat) : Nat := if i<26 then parentp0_26 i else parentp26_53 i
private def parent (i : Nat) : Nat := pageRead parentp0_53 i
private def sizep0_6 (i : Nat) : Nat := (if i<3 then (if i<1 then 0x6102204082c880820860823020820822840820860821820c020208220208238408408208810208a102082384084084086 else (if i<2 then 0x408338a10210240408208408248408610218209218408a1020823840840820ec38610218409a184088182082202082406 else 0x208280610230220208230608208380a08608258a10210208808209809418208208408408290a082082182086082102206)) else (if i<4 then 0x8280808080820100808180808e82808080808180808381008100808082010080828081810082008100eb08808181008301008180808301008100808381810088 else (if i<5 then 0x2082096182084082102102b8610230408210238c10208208c1020820ce08808209c38408808208c1020820a6182086086 else 0x40ba28408409008c10208208270408808408208810208381410210208808209410208408808209010208808208e304086)))
private def sizep6_13 (i : Nat) : Nat := (if i<9 then (if i<7 then 0x1808089818080818080810082008100818100818080ea098181008381810081808080838100818080808c02008100828081808084808081008200808082808088 else (if i<8 then 0x20825860820821021020a009c1820880820860820820ca09608a10210220208248610228408409e202082102182082086 else 0x10410f4820854508c2108c2109c4108c2130421105e209441104e2084410f922084a10842918825085)) else (if i<11 then (if i<10 then 0x808080898201008081808085818080808180808081008a84818080828081008081808084010080808080808701808082010080810081808080ce048181008088 else 0x228218208c1021020d040808408608270408a20208230210208258a20208228208208c0821020a0202102306102102286) else (if i<12 then 0x20081008281008080840081808081808085808100838180808080808701808082808081008180808080c807008082018080838100810081008981008280808108 else 0x208c1820820a208808408a086082304082082582206082284082096182088082082083d9208610220210280c184084086)))
private def sizep0_13 (i : Nat) : Nat := if i<6 then sizep0_6 i else sizep6_13 i
private def sizep13_19 (i : Nat) : Nat := (if i<16 then (if i<14 then 0x402080a640281820208084020808a020c1010a041810210082021c082020c1010204081031430402080812e04784060408508040810a04087 else (if i<15 then 0x186208823086a710423104a20882138441188323048110481104e1104610d0a20882508c2120421285 else 0x2040020080a01002008020600a008020080201002008020080200fd436818010020380201802008040080400820008020080200814008040080400808008040082a0200201002038060100201802008a)) else (if i<17 then 0x3020408b0608084040408102063070c08083020489004042820208083040428202040972c0c10110080850404081141008102080810204b07 else (if i<18 then 0x60a040820214081040620a0220181021008102142030404c98120c0810a08081020c08102281820210101020409b160c08102181010204087 else 0x6b0f86838301810081008281008100888181008281008100810083010081008095850181008301008181008180808282018080808b820181008381810081808088)))
private def sizep19_26 (i : Nat) : Nat := (if i<22 then (if i<20 then 0x408808208c2820820901820820820d630a10210228810208a102102d02202082484084088102096182084086102082086 else (if i<21 then 0x102042840604091080c0810c04083020430202040810207299060808202201010210101022c282020808108080810a0808102681010258387 else 0x12088082082082c080820a410250408e102202082102182083d3230a08608208e30a082082508084082202082f0e30a086)) else (if i<24 then (if i<23 then 0x10020080080800201001801002004008020020040080100206806001004004028030020040080300200402002002004010010060080080400200800d9400c00400801002004030010020040080100e00400801002004008b else 0x10220181020808102401810208086020c101020808102068810c0408102045030204081020408110140810204081120c0810404081024c187) else (if i<25 then 0x100820880820a43022040820824861022040820a409008c0820820900840820820de08a082082404082082082388082086 else 0x102080830205001100408108040811008081020c0810c10082020410106080830404b8108040810c040810204202020410104041810374087)))
private def sizep13_26 (i : Nat) : Nat := if i<19 then sizep13_19 i else sizep19_26 i
private def sizep0_26 (i : Nat) : Nat := if i<13 then sizep0_13 i else sizep13_26 i
private def sizep26_32 (i : Nat) : Nat := (if i<29 then (if i<27 then 0x821084a4084231058209821184210874418428384210842d094230844110421a10610bc2308481085 else (if i<28 then 0x80810080810081009784010081810081008300808081008702008100810083818080808080808088008200808081810081808081008100c302808081008d8208 else 0x1a182088082082082103e0610280248818208808208a08208280e30208208208e082082082602184086102086102602186)) else (if i<30 then 0x10228081020408402040c11004101080408102240810c040810204c05020c0810204504020408502040810c04081020408802101810204087 else (if i<31 then 0x20081605002018020080600802008020600202002008020180200802008020081c00808008020080800802008060080200c080c80c010020100200808010020080c0100201802008100080400802018a else 0x408e08610210288818408258610208c0840820820fc60818408e18408608230208610350a20210320409418408c082086)))
private def sizep32_39 (i : Nat) : Nat := (if i<35 then (if i<33 then 0x218208c28218208808208208340a086082f9650a08608220208299208408a08208210238208208208208319e184088186 else (if i<34 then 0x20480400806010020080200dc4080020080600802020020080203002008020080208816008040080e00804008060100200802008020084a070080080400802040020080202002008020980601002028a else 0x2382084082082b8208a08208220408228208208228408208348208c08208208e182082082384082082082402102102086)) else (if i<37 then (if i<36 then 0x1020c08102080820214082020408f02042010204101020c08104060810804081202018202100810204301020408126042010204302020c087 else 0x2a2060824023020820824020821021020823822821820a40821820860821023840820820de182094184086082182098586) else (if i<38 then 0x504041010204601020410106080830404881080408108080810a0808202080cc120c101020418102200810204082022818202080840204087 else 0x20824021020861027820820820900820820820ba28218208218208808208e08218408240210208210368a086082402086)))
private def sizep26_39 (i : Nat) : Nat := if i<32 then sizep26_32 i else sizep32_39 i
private def sizep39_46 (i : Nat) : Nat := (if i<42 then (if i<40 then 0x40201068041001008040801008040201008b00206008040201008340e02008100201008040801008042a0103818020101804020b0080c020103004080101004020100804034c0609 else (if i<41 then 0x2082092284084082083b1a2840840823022021025840823820881020b0302204082282182082584088084082182082086 else 0x6008020180200c081080204002030020080200802008020a8020180200802008100180200802018020080c0080200802008260580200810018040080201802008020080200802008020480600802008a)) else (if i<44 then (if i<43 then 0x20820840840cc306082082302086082582482082084084082682086082102182084082b82082282082082086082482086 else 0x20a208208608218208e08208210280208230208208230208208328220208288240e082082082382082084082082582186) else (if i<45 then 0x82808100808080870200810080840080808200808080808083818080808080880085808084008300808080808080808080ca0780838080820080808082808088 else 0x8080808081008200810081810080808e80808080808082810081008301008180808581008181008200810080ec8300808080808300808080808f868084808088)))
private def sizep46_53 (i : Nat) : Nat := (if i<49 then (if i<47 then 0x208c0820840824820820821820b228808209218408a08208209208208208608319008228208209208e082084082082786 else (if i<48 then 0x30082008080808281008080858300820080808080808085820080808180808080808080c48a008084008300808081008084008080808180808c81808080808488 else 0x83008080808088808380808081808080838082008080808c050300808180808081008080808080840080818080808080de030080808080838080808080808c08)) else (if i<51 then (if i<50 then 0x2082082a8c0821820820822020823820820820ac402082202082482182088082082082082082083e0208209a082082086 else 0xe022408302042010204081020408102a00860204081025408c021808402040840204081021408102040810220081020408103dc0890204087) else (if i<52 then 0x1020408102053810c040810204081020409a022c08102043010204081020408112040810204081033009002040810a0408102180810204087 else 0x69c00900080080080080080080080080480080080080080080080080080500080080080080080080080080081100300080080080080080080080080080080080a8030008008008008008008008008008008048008c)))
private def sizep39_53 (i : Nat) : Nat := if i<46 then sizep39_46 i else sizep46_53 i
private def sizep26_53 (i : Nat) : Nat := if i<39 then sizep26_39 i else sizep39_53 i
private def sizep0_53 (i : Nat) : Nat := if i<26 then sizep0_26 i else sizep26_53 i
private def size (i : Nat) : Nat := pageRead sizep0_53 i
private def operationp0_6 (i : Nat) : Nat := (if i<3 then (if i<1 then 0x4205001390250004e41e6a01a50250004e0126901eae0e99011811586042e0e7020a0115844ac401f4079a407c07a40414112b08850803a038e104b0865176acfdd87e8a002700934a0f58074e929c08ac40218073d135c08280456926b8895a4d1a301f307980f480828131a110a00e38412c100310ca0806d2418038e10ca3984a0020ee0e004e11 else (if i<2 then 0x1dc1c850c520063ca81730c6b8617d9c6b861f7b0004e1e80c7ce60a042004e1d78c01c70dc8c60eb205a8004e2078c004e00934004e1ff1c7f2d1c89c81ac001387aa300138024d04046022b1f318004e009342011808ac08109d78c37231648c65e72092070cb20eb07868211a4848b1c130004e1f21c84e820e2c004e0311c65e70a006004e06042004e0013870ab12 else 0x6042900e80138384b00138020a0013869c800138004e009347ba66e036004e001381001e60365ee8620363b490013828119738c68c61a318616c1faac7a231f2987ae81e88c004e00138004e1aa2c49061b8a0004e00138024d080462811808ac6a8b0dc8c080192419e801a6006004e0093420118c0464011920466a0b209b07be3006980feb0439c498716d20490612)) else (if i<4 then 0xc0e70082801158112b0301f0c1e600f48020a022560442800e38104b021940013801268507a900e9220465008c022b030212204201050022b0e021044ac30444180f8701f007a401050098d022140013801268020a0934e1982000b204a070940e1abac1342037237f13f0dfb42463049870918c0dfb4002705b480009c1f1242463037ed0930e1c72841b4876e70009c001382e81866a613 else (if i<5 then 0x22b0364348a01860018004e0024d028118301186a2b07c230004e0438404967046e33206483f2805c0306d8705ead0004e079e307d8706d870364304967073670004e0024d010118022b07a63001640004e0024d010118022b0364305b8a05384622508004e61b3b81010a00578702b07f4a0828703cc90004e07fe80496704a070004e07f690080187fe80496704a070004e0024d0387a860748022b0181094 else 0x438403a2b03b6a062240694706be805c430694706e690b85c8004e0024d182f38438408a0380164078018004e0024d0381185fc807bc406c6c080e40380d84384046e3049a7066e9248018016403cc905c230624406ba7062444836fa080186244049a706ba7411848614c07ecb07b480004e0004e06ba70004e05fa806aab04384072680808407dc3083270004e0024d07a830438406e480004e0024d52af294)))
private def operationp6_13 (i : Nat) : Nat := (if i<9 then (if i<7 then 0x1a6001c704f2a0004e0024d03811850118022b010108501083fc500801843a402001864630c30b8018504f6a077ab00164001850004e023c5043840496705dcb04ac80682b06eec0496769a54836430496768254e4859836430496704ac8049670004e05b6965254838ac0004e2480e867e807a49069e90900f8004e061e404384067c81500e87b0b0004e0500f8004e05c630380f836430004e0200f9000e94 else (if i<8 then 0x267200069808e060004e00126806046050230022b02d81810e90010030470300400c1ab2c0a00a2485280027000934080f504011801158080420602103010801050008ac0225603d66000e380421c09a088704a826b2a20be60e65800d06041838001380034c0004e001268008ac1020c0500502f2380069809e5405e4703d960212ac0f6d6084ca00027000934070f50381182008c008ac020210020a001158044ac07acc04eea15 else 0x3d6604ce4051eb0344303eac0004e043a4001a65280286eab07fa6020018004e05b23034430004e0004e04fe52639e8700185fe5043a407da76b9458004e05b23034430004e0281084fe5001c7001a6001c70418b074ca0004e0600507c0307d670004e0024d0004e07067082a40700d03fc50080184f2a056670752c07e0b0004e030018004e0201085b03001a604703077cb07f860004e04ce40004e05b0314)) else (if i<11 then (if i<10 then 0x9340022b070c3e1b80b8135140004e00ce0c050461f41c6076c610816aedb868001380024d0060467c9768008ac03383336a66028019dc1c6001c701b0a004b44013514076c612416b07b868177a0db06a81ee30e296781f91c076650f81668d3878001380024d37c59e0022b0ec71ed506a8148ac02a658001380024d006046038118001380024d008046018018148ac07904010f100180b9321660080b807c2004fe500f59804eca0147ac4c07896 else 0x1492c060253225120004e016b8c03383000138051cb00ce0c0522b01a20c0524b0156a0078c4019c8c2900182111450059819c8c2200181c498077ec0001392b3d58201140004e01f18c0672312a02e0004e000138067230208900800c95202e079270200940004e00093403383019c8c0004e00093400b99812c904180b8001380024d003b300004e0fc02e3e80b814f200004e006042043c401492c0754b020f980004e00ce0c0004e00ce0c0004e16) else (if i<12 then 0x1e5200004e0001380024d0001380024d00204606f0d1d0032053e90421720004e03e61e0f05c8001380024d15403204b85292122076a62ece460004e000934d29698060460332330a1ae064230001380024d0040460301180ea200200181b43406da702031003bc701899006d660040364880c80742404b243fe1ae2b80181d91403383322e1e05f2700f61803a6800ff94060452421ca04d2523e1ca0420c0001390180280013806ecb000138043c416 else 0x4843cf2a02a0009c0024d0ac3a7221822901dc780a8287404c03a0a3120004e000270441d20d6120004e00027000935840150004e00126802046004147180ddf8054124900009c072c700027000935780150004e0012681c1d33c38d0600e80027000138030036980d801050029343b0b9af87980c0759a0376801501b6a01991994ace0c948067a6036e3812d95610d904a4406c00c156240f10806683042129e60320e28c0780d15)))
private def operationp0_13 (i : Nat) : Nat := if i<6 then operationp0_6 i else operationp6_13 i
private def operationp13_19 (i : Nat) : Nat := (if i<16 then (if i<14 then 0xaf1c02a44004b0d540d78001380380b01ba280004e00cb8c05ac980013864be881251404884019b180648400cb8d2a9bd819210066c601f5240488401a6a007605000138069a800cb8d259bd8001385800e8129980004e01dc9c28abc819d9c0760500cb8c0281089203e4180eb5c02f4080a806b2c0004e0008282685c8001382580e89203a0542a07c17606bc7013a200004e074176f380a820d200004e0009341a85db3402a0004e0009341885d96 else (if i<15 then 0xa91005748004b0c2694a804b0cbb103806bac0b8288120a205a0700a910012c3006e28088018068b4012c307452a06b290146a80004e004b0c1914a93447a01aeb00c0a201aac058046056ea015da5adc048165940004e04a04601aeb015330012c33e6372012c318a43e049c701d1a0049c718ae3a012c33d637201b8a104042054ab006bac0556a01533002a44015330012c30151283c810804b0cef0dc96243e012c33b63725710f84252a056ea16 else 0xcc8c05589019a0c066430001380024d00204603bc7004b0c0004e0009340201180a0460281180c04603a8800200603bc700050c012c300158d8a807802e0402ac6012e9c01aeb05e0a202a654760320776821a43f1c3cc806bac14028806bac13028804b0d830d7cf49baca10399047a3894a80a9953d880815ba80798901369c02828806ab03481180a9100516901419c012c344a37202a4400a99404e480145a4012c30a852a02a44004b0c0f80196)) else (if i<17 then 0x542a0705dfda17860018004e054ed0004e010018020a03ac806de70205c8180e8370d0028d00a040590301b6a03546050a70004e0024d040c806d4302249035e6052e7041ec05be6068a70004e035e6008680004e0024d0004e0024d0081184447014c601ca301b6a0696703aa80392905589082e70780d0004e0024d0081183bc7049e70004e0024d01811820118281183a880080183bc7049e7014e701b6a14 else (if i<18 then 0xe51800138190213280f824f381dd200009c0201091c07c04b0c0298c00a0402c71800138035960542a0fc2ee4885e0009c03e0910c0740013803e960644302b650001380819001ca300d658155280f2d22485cc2de0c001380009c2280e910074001380a8542085dc450bc7e0060009c054ed000270040060041403ac8036f386e1723601d0028d00d658155280f2d20c05cbcde0c1960c0009c0004e04c0742403a0009c0004e15 else 0x5c0804b0c0298c00a0401654016a24035d6054cc01734815128095d000a0403bc480b9a40140802bc7000270144207d4bd05a480050213302e035d60556a00a63002810059500516900a63006bac0a998c8a5e80d4600cb8c014080004e4b00140e02c0dd140004e01c15012f1c014080548b032d1a2e8be0da4601f4b000270340425d01f0c00180502007dac0a8d40234300a330090a00b04e0004e0096180013804686012c315)))
private def operationp19_26 (i : Nat) : Nat := (if i<22 then (if i<20 then 0x1960c069270001380004e0780a61d82a8143a00004e00093407d0301429e1a82a800138039490040060280180eb20018a785c0a61682a8025140218400620c01567007c2001f080423be01f0800013803ce4014c2802184009c200344300f5100004e01b12801f080133900004e019c10010108133900418b01d3280004e00669c0078a00013807067020a900700d0001380024d008046038118008ac0201080561c04f6a01deac0016400a9118b80796 else (if i<21 then 0x14db4021a40320aa0674300671c0004e000934021a4006da8066430001380024d00869004b8500d69c388018001380024d0120aa0004e000934030d980071c021a40060aa1d807dc001e00b8100571c02a44004b0c01801811ea12525780d590009450063be2f0ef80251402ca80091242d8018068b40556a015330c22428153302889580a00601aeb015128058680074a40004e0001392b0498040420004e002514030e47e038621801806b2c0554a16 else 0x2e042d8288001385e8d297c2a62b02886a01ea4007cce01e00b810001380181089e2be0a00b806b2c0004e1600aa0666302081168c0d806620053a759e8420004e000934032ad14c0aa0004e0009340004e00618e5082ad1401e00b810021a005627006b2c4da2a800138020651300aa0274b00be9401acb0001380020a00fd0c1605f9200aa01acb0124900004e0001380024d00a0060004e0081941105f90c0aa0086801591c01b6a0001380024d16)) else (if i<24 then (if i<23 then 0x21340084d0001380080c8040a80400c80c6a40004e0140f60480184444a008018042a400f4703c086019568040320083d800488006cd03024602fea014a2c013e5000698001c70042a40080180ac980398c015f24013e500f8a405a648142ee0362b0106720100600c824033e80001380180280419403347000100000c11a60aa3682a8d801e68007b4a01e00b8101c01e0a8078fe01e74807c1801e00b8118e0a20980784c01e3e807a1a01f1580796 else 0x6c03b1a1e200e38104b02003242060865081908301ba66ea00d3001c70109a0213407f5ae913820540c03218d48004e4413dae44a085480f475404374656e44f4004e50005008ac18084d073ac0d9625fec0084020a004565a5feb0086281b8601f1a1e668395397aa601f007a401051e81b960e5425ea8007dc81d8e0f10071c08258100195103043284cc84200d962b92a03600d3001c713) else (if i<25 then 0x1cb615600aaa45302801800270060421401f5282781d9581c228a27810004e0002701e03a0e01d4ea1382800c001380de5a05e01719e6c008280c15007e670402e40203a0785448890838c491e06e0009c4680283153803b848a04f048e60002710e00a0c110008018315380aa988204f048e6000270fe00a004560281085839c4a1b2613470020a001158bc68e760370280f82c3cc2e1ca59351001e9001050de06e140e52a1a895 else 0x407c0e708051c20100180091001b34027ca0004e390014008ac080210b01086008400138040030900185000c008280045615818b600dc0a03e0009c6a80281000c007a4004146881b804c699e22ece03b00d421ecdd40e7080034c00feb02203004f14180030004e310014008ac040210601083408400828004565e81b81007c0c03e0901f04c090010500403e08684039c200400c0d3240c2580012201a6480b32403d84c824495)))
private def operationp13_26 (i : Nat) : Nat := if i<19 then operationp13_19 i else operationp19_26 i
private def operationp0_26 (i : Nat) : Nat := if i<13 then operationp0_13 i else operationp13_26 i
private def operationp26_32 (i : Nat) : Nat := (if i<29 then (if i<27 then 0x1050001381801d94a1685400c175080009c9280283a2301302403e54057e602cc28001380deda37b1383a2300c0060ec4a0020a1a80c42ed960301d04745009e28100280e8120004e440014004880bac40004e43001404bee025f704c090261497c27a0009c8280283a1300c0060d91880802837c68007a40d9580474500400c0e708002440580603a758001380fc5a039c2000271e600a004560181081808400828004567681b95 else (if i<28 then 0x800c6e0060804e0640101406404e940570e028e1009e28088a005d420436202785014b18086c4035c50296300d7140009cac802810086ae7ce073c403e8c020b581d2a80009c0004e540a84176082861b0004e037d693ac9a4f72906fed03676803b85461ff088018002728600a0045602010814084120420009c001c7023b280e7880c218058a1007708096880024402e8a01203800138040210f00f81ce100069807b960004e15 else 0x270154340d8107d9de801051f20623c0b933879814074800366e0190012201866807ca805d820432201a32815aa59a037078e6026e3800139960054e8788002732600a01755041080002731e00a0de9ac698b809e281431c0a2500004e6200140bb046c3151780c8147081d6840009cc080280cfb4a21e61b019013a51391c4001397a005035250063100c7980d08404027032628200320009c013c5034830001396e00503de815)) else (if i<30 then 0xd96bd63120009cf48028200849003eb201bf28dd800911000ae02057ee82b80ec5815729de5ab0004e38c064001392c7151f00eb7c067ae4ae0a2901b00eb0400c00139d200501a149b406d360320024404e07027343968b60009c5b073a6006417c29c642b068080002738600a8e019e08bb8002737e00aab0e74480cef05dc00139ba0055307386407506032002440b0018002736600a0d0c40020a6c00dc721720f01d2500d95 else (if i<31 then 0x16e845c89e8069180004e45000a0022b004042461a380082808802c4406e0342115c27a0004e43c00a0022b0060420301095068e0020a00c00b0b81b813e280342114427a6f83d805a057302e802a0d728a3804102b083d802a0d05942cb4c62b283d802a0d2b929ae80f6ab816802a0c00ee10096880302b00aa98013a5010f980809980968802c8800b8240089980aa9802c28009688025a200703003c09009688f88d880ad1c02c88280566013a516 else 0xad1d358c4803b840304b0021a0026224cc36201b2d004e940086800739c01ee6003388031c501c0f601f2a01421c02ec100d194050c70001392b80280069800e020001380189d82a0f67703d802a0c00ee1004e94008e700980801709004e9402aa600239c01709006cb5229508020060004e48400b208dd806f300004e18cc0a01ea20106b0008e70001380004e00d084008e7000138008108091ac0588a00013802ea10001381581880de9802ea116)))
private def operationp32_39 (i : Nat) : Nat := (if i<35 then (if i<33 then 0x260060004e06e037548dd801dac04c480ac0060004e0125eb518dd8001395080280a5ea1600d8120f6488899780f600a83001e280004e000138239d680013801e820081040078a0065a54881b8001394780280a5ba0004e51800a0552d0025ba0078a0065a54381b8140987722780013941802816f04dc89e8dc26202fc71ea4920004e4f800a0552d016f040300cb6027a006060260f6368899aa0f600a830070300262200602801b2d003b840086816 else (if i<34 then 0x5a6156014c600c9b4039a4800138001e95cc076018b5dc82d600812800100000e200a0520082c802a0c0783d9c80f600a830340f63303d9cc0f6000c17720e24582d8c20b60d02d80c0b600a83003b845e8de804e9402aa60099885c837801c300004e00ee98013a50a67860a03d8540f64003d9642266b83d802a0c00ee10099080076b001dad5d85888e566013a503a81b5b8c49480f602aa600b220059e7006cb401e420080840004e0265ea0076b16 else 0x1fc340004e65400a2380280e688058c164c09604c6a64838a0004e64400a1f8028008281e802e3c06e0180f80c1e6001e90008298c81be30076001c700412c1981f80665e0100d80238a0012201279c0774801279d868c0e181020004e61400a1380280082812802e0c06e0200f8141e60800f8007a40020a60006e0600fdfc0760917082203a001c700412c0b81f82c07e0695e8060360580d8121020290100e006036ed000138014a600050c0584e96)) else (if i<37 then (if i<36 then 0x6d800a4480280082843802ed006e4282580050c4182580048800143011b043facd800139af8028f83ab3c0e9800139ad8028f000a0020a0ec00bab81b80203e038633c64d23882580a4040100180b3a4014c60d82d601ca36980960004e69400a33802e9009603c8b01c6a8082c701ce09a18408001382fb29e8053e2e9e38b884a0004e0b400a062c80060362b9d78ac78e0446866c23e0004e66800a28802e6423e060cb0205280004e0001382580296 else 0x1609c0750c000138052a2000488073a218809e0004e74800a60802813f0402d2112a2960004e73c00a5d80281721806a6b7349d2014c6096007cb8fe834006046a1164b06062ea26ed660004e72000a03fa3000139c680295400a0004e15000a03001803c08529b9f0c1020004e0040060012200050c014c60080ba4eb9693804bbe812809b1c0004e13000a4b82580f6ac0728a00013849b2a800139b980292000a0004e11c00a076860166980004e16) else (if i<38 then 0x97080148600cda00148601ad85f390983c0060004e7c800a808028102a000cc21aa6ce02b6700519800f020052180324201a61c0004e7b000a0004e7ac00a0100180a00602b6700378400f02003784025c2018f84014860052183f001800138738e08090a004427013d2802f0278810202d214cc98e04f4a7808ee6ebab800139de8029b400bdd9f29b07ca0004e00a4046a84e81052c0748a00013800122000139d88028001386680281bf340012216 else 0x42c3138564da0d400c02c6806101d007730015b3a128c5801bc2008d0c00a3300004e42000527a00a0a40745080dc1c1d92723b20009109b8ec93655d0440ba01017499812c1402521029600fa58056ca12e5a90001384b120c958f992a2550001390280142080d808cc224aade56d1840080180009c80600a480014040c800041423a00a4707cc0004e11a0050103201f800c1880d9161f30001380b806c0224900009c7e600a01af31f89b48a3003000138fb8015f6a0e97)))
private def operationp26_39 (i : Nat) : Nat := if i<32 then operationp26_32 i else operationp32_39 i
private def operationp39_46 (i : Nat) : Nat := (if i<42 then (if i<40 then 0x46c08131200628820400a0421916d0076b11980140004e182281000138600374bf8ec97e3a34442365f000c70840802c429960c60002726696a9760050001391583762a9c38074160178a8005020860408014082da8af1382048584096a44d002811208a062484090b0810028113bcbcc03f08003b5888600b108a040004e4400dd87e64e0121421e96880009c87600a5600140414b00e9140001385500140020a1520051f81030c80bc72017a1e003a06006005020020aa17 else (if i<41 then 0x5811595610272000c4b840801408000138000910580a5800d5615c26e070206508408ab08100281000bf5001dcc0028cc00671c00e1680520b01200300013925870401dcc00117d003c08030c440086800009c35a48e6b026401f4b009c4e22ec32000270033c11a60d334a3e600e4180262248400300c204020338008684803230112b11f80140086847c09900e23b1e88b4008680019c48ee0060124623a80280009c8e648f1c82640004e47000531a00a8c482c1308a97 else 0x244003e28010094001220046c6008d8c000200002ca00105f0064a411420400a0401c081da430b378204fd8018af0810660660c800c0068803901d000ab0048674540cecd41750d4102001d18000c103107f1580c333879400a04008081058102005020028408290810d6103318204f18018014080001380f4d3432837801bc20104a0007810023a34bc007003c08016e484616180808102010213c2042d88acb40813a200624420400a0400009c0200367300440e04097)) else (if i<44 then (if i<43 then 0x4653f01d70411090c2182380524234a156017c581f8c1804e1000b004016c1290a98807a880729f347813403e4c51c00506a8ba0002728c9f183229d01689c0c15dc0004e51400546200a0b001406a4b005242358156000912868128261fb0001394280151380280430844a78b4189e4025e201e0ad00a4848817ac0d8558002449fe04b3f82240004e4fc00543200a050014001e90120059ee076028b8c0480e80508900211200027278802a0e0050001393b80140380297 else 0x862d95126ca00fd62b4802a8628710250e0234083fab887e2830001381f00143d8fc80009c0f200a054076ae8fc8761f900571c1d0094022aa276005aae46203400c0004e5540054e200a1b00153791486a22900013953801433802a6a2290ca452000b20024490620050001395180142f80285e2430161a15080ec073c200009ca7e00a9700142b802d3c03b0aa4860f456c0004e5380054aa00a14090c015a7000244a6604b4c88440680194b20f0001394b80140526b17) else (if i<45 then 0x5ac00900388800424403f83002aceb4e3c3698784170a8800f14007eb16880140004e5a01f901800600fd62ce802aba28716a50e000272cc8fc8b21f9162022030226ca84483b089002514000270558028aa38bb1e1122a000c2204480128a6322f60043437a1f58a2099008aa8a900140004e5840055421a22708a40016405c143afe11226000c2c844920003bd4006004a28021842963c500d62d5d8a75498c6801a4216a06a230bc6b8804d70279003888a3077443a3197 else 0x5ec00561200a4100140410680320d00980800800c001430002c800de3400027000122000286003eacbf023c7b84780009cbb600abe00147980280e08f00e11e00423c00164002e12ba62ca00b848090b280028600059000b948017290e60051ca69e00091000143002e9200db300390197199f806c1601729801541800fc92de025000100000609a583c80a0871aa0036e80042003280128a026112090226da8448ce003092112004a28021e42ce1630034843200446397897)))
private def operationp46_53 (i : Nat) : Nat := (if i<49 then (if i<47 then 0x6d047692c720002731480294200528207e0009109f812a2024f000138d000149d80293a03f27248a17c9140012213602567204a01395005a6900009cc2e00a000b200a3c4807a48018e3000027197b1b80009cc1e00a4a00159581f8060d892045e0002730480292200564a07e11c9c401709005282088116ac826c01a46008916bfe84601800c0004e11600507808645111c1d223808f94beec6a000272fa80290e0430688f6014a080880880f01161a41a4208340004e17 else (if i<48 then 0x32d202c11e0002733480281321d00e02ee102a402b030011ce0a011ee0023c269258011ce008b30df09440004e37a22b2ea4565d0045e809280308f6ea11e13023c014210011cef6ec5edc023c288478011cef6649e15823cb381eb6a03d09407a78400dfc8018011ce008b319189fc09001807ec62ba8b2000271af80295a0056ba456000910ab8128d927d000138d60014a9802b5622b2a2456000910a7812b520250091ac000270a580294a245c5e4a205000c03d0417 else 0x6ac215005f28f20017548bc82d18f78a0860ac5e4017ea6a4169008e0c04000c13057ea01f7000139a78014110c79b6169000139a68014008681b2247d2e0866c02640500a8002c80021a0013110d58e59aa3b700061433c11f46823e8c099006029a28574070258c904b74a097a1812c050568010d018800a01c9cc0004e6800050080279f82645f04c801013000100004738e494b80b08f72a11e64023c170478011ce38624ef749d40e88cb8e08f31211e0ec23c0078a17)) else (if i<51 then (if i<50 then 0x7100525802e81005603809ee800b001dac00ca538424086929900013848c0143300cbfe0b13f216218c2c40004e6dc00523800a46c0540004e3f60053e200a45c0142d00c9150153da026009b08041cc6d047ffdec9e01400c008686cc0993ca13204c264044cb6eb29b019891cf557c073198010d0fca4f7b082640504c9010413b2083af81040302086700325e00686c00e23001eed003000139ad8015e98028f500507000a010d20060018352152701b6f302641905997 else 0x2602f360e60229639480280cb88e4eca2039944007e923e005e46142068284b1022f2004501a08a13000cc5001a74003e70006003f491980280009ce2e00a8c00144d0028220052a802200cc40a9002808fd8e1e00a02e92b86b1d80009ce1600a52c0140b80b80009c29000a0500140980bf0424d28849a0002738080280e00501a02e20c0577e850a160a12781420002737c8029390050f800a16c86c2d00b8790152680220002009900580009cdde00b0300151509497) else (if i<52 then 0x1430028d600287780283b802801802940809a420088000402410058012e141b83687a824a3f024baf8248040248188018778018d4801a5f801bb680180078a23a802801969137802baa13ba3893b87413b80004e3a80028c800282e002807802933008ba5854a340548c505487405480004e3a300292f8028c28028640028280028018028c080992c80880004012b80580070c39d802a2c05e92985e82305e80004e39b0028bb0028ba80bb9980580004e1258028b88028b800b92400ab9680598 else 0x8000010004400c1e00186200315a00678000d5c001cbb003f3800600060804002d950796d40fe87421ceb000aae001962003e480040004e79119f95a00aaa0014e700291100509a00a09401401002f8800b00010000027251802a9e00521000a0740164f80981d00313000642800d66001cbc003f10006003b580004e29200537000a21001547809c92011ee61632402c5458588f50b112c1620002724580297)))
private def operationp39_53 (i : Nat) : Nat := if i<46 then operationp39_46 i else operationp46_53 i
private def operationp26_53 (i : Nat) : Nat := if i<39 then operationp26_39 i else operationp39_53 i
private def operationp0_53 (i : Nat) : Nat := if i<26 then operationp0_26 i else operationp26_53 i
private def operation (i : Nat) : Nat := pageRead operationp0_53 i
private def rawp0_8 (i : Nat) : Nat := (if i<4 then (if i<2 then (if i<1 then 0x4010e1db8020c2ef0024c47e00438edc0083177800832ef000e156e0010eedc0020d7780038af70002ddad1760c00a03b013f405d83028076036d00bb060a00ec12f401d8176802ec185003b093a007609b4005d832800762d5000ec2d9458001f2518138248f0009c8cc18009126002f21783002425c00dc82b0600904d803f204e0c024051813c8060013900a7057200ec25e401800bc802ac2f900360c12002e0c24000617c80003379000037710e0002e0aec002c11760058217600b04176016080bb02c100bb058200bb0b0400bb160800bb2c1000bb5810008b50100076a0200076c020176080401761008002ee0010002c00040009f else 0x422c05dae09b2ec170116176b80479765c022c5dad2ccdc01694e0ac0b4a302705a498025d523c009368ed5e00b4599b805a2ac2f02d14e0ac168a30270b44b804daa25c00dad126009768760ab0b42ac2f05a14e0ac2d0a30271684d803eb425c026da0599b82d028c14ea814604eb407627c5a02ec22d5014e0ad680769b0b402ccdc5a005da2d4adc002ce5585e00b29c158059418005dc9b007c164b801b0b259800af926002e2c8f000996458001eb22bc00ab9106005dc85c0461642b7600b215600a79083005dc82c012ea416002eb20a700a3904eec02c8260231641060177205c15859028c04fc808302ee402c0a352013609790087076c804182ee401b760b20097093a1) else (if i<3 then 0x42ec03013c2ec01817c2ec00c1bc2704b82bc26870017c25c1801bc1760600bc1760300fc17601813c17600c17c1743801bc1384982bc130600bbc1188f027c0bc12e33c0b8300bbc0a70560cc09c4782bc05d8180bc05d80c0fc05d80317c05d8019bc05585e0cc03b1b093c03b06c8bc03b069b0c02ec0c0bc02ec060fc02ec0313c02ec0197c029c182bc023060bbc01d85c2dc0176060bc0176030fc01760193c01560c2fc013830bbc00ec4c8bc00af0633c00ac18bbc005e0cbbc005d818baec001827a6e001823a33000c23a1dd800b7a162ec00fa0f05d813a0ac01817a04e00c17a04e001a3a011bb0b7a006c0197a002e01938aacbb0058a9c5d8058a6c0bb05889f17605889b0bb05889302ec5888b00bb5884f97605884d8bb05a4 else 0x409c41851e04e10628f027041947813602ebbc09829c47e04b8498cf025c099778126078bbc08b0705de04182ec7f01a3c017780c11e0bbc06011e5de03004ba4f018023d7780b8af093c04f83645e026c12eef012e1266f8097026bbc04981e5de02308327f01180e4bb808b4382bc0458385de020c1768f00f0539178069300bbc0304985de01362e23f009b11e27804b849bbc024c479be01260d763009303d7780478ec2dc022d0e17e01160e2ef00831666f8024c47bbc011e7616e008b438cf004583977801168737c008b075de0041accdf001a7c1778008b43bbc0041aed9e001adc2cf000d46177800628cbbc001a9c5de0006ab2ef0001abd77556000c2fa9c01185dd36097007e9709300374988f0017a4b801b0650ec028c9e8715e015743809f09ba5)) else (if i<6 then (if i<5 then 0x4dc041859e6e0070a3737001c53b97009b093cb32f0053e59809f08f29c01197794600f8bbc9b01705de4b849808f25c09817791e05189fc8b07005de419d802cf20c76015f9060760a3c8301d84fe41803b25f20c00ed27906005d8fc6620c057e3308302bf1981c049b8cc0418afc66007146e2bcac028f15e45801f8af026c1fc5380235de28c01f2ef13602e1778970260bbc4981e05de23c03b0b71160e01778833b00b3c4181d851e20c01da5f10600bb2785e0830abc2f003946e15604e23f0a3007d7784d80b8bbc25cb3057e12e2bc2af09702617784981e0bbc23c07616e1061d82af08307614f84181d8a3c20c02ecbe0b829c24f05610614f82b0418a7c15807136e0a723026f05384982f825c24c2fc11e07616e08303b28f0300459778180116bba5 else 0x45d812623f16e005bb5c5581062ef1461060bbc3b09709b70bb04988fc2ec0709770bb00e26dc260bb12eb08d761385c1e2ec09370782ec24dc1d91e093705da0c0a3c1764d825f05d897093c17620c28f05d84988fc1760b12eb05d8164dac1705d936b059adc06dc13aec561704c17625dc11aec271703b24c4bac0ec8f093702ed0609fc0bb10627f02ec20c9fc0bb0592eb02ec0e24dc0b82ec9b7017697093c05da0c26f01764988fc05d88326f01761069bc05d81c937016e05bb5c0559062ef00bb4988fc02ed0625f00bb10697c02b162ed7005da0c93c00bb41a3ebb10600b7aec20c02debb04180b7ab733002b6adccc00abab7013e08ea3c00ec2da8301d827ea0c01d897a83003b24ea0c00768fa6e1b09c169b8362b05a6e08302ce9b81c024da6e058136a9b80e025da6) else (if i<7 then 0x401160ebb67801741926ef001ecd6e16e0034f8ecafabb0180784f53600f8182ea4c00d80cbd49800b818ba762d0e001f4ec1743806e9760600b13d2e04c2ec1ba5181381817497007c066e92e006c0c5d176060b017a2ec0c0164f45382b0065e8a302700c9d138130769ba1d8d84983f43687007c2e85585e0605d0a7056060ba1191604e1f41b849bb05e82ec061e0bd05c1dd80b7a0ab0bc0c174156178064e828c09c0c5d04c180ec9fa08d0e04e1740bb030585e8170607651d02b09a1c2fa05382b031740761722c6e80bb03058bd015617818ba01d9b1711f401666e062e4b801b0305c8bc000d5bb901c00d832f200dbb0302e28f0ab053ac26c578ab05849f036176b084594e0ad6108728c14ec20daacbb0582bb106016705761f158160aec20c059c15d80e025d829d762b00b052e20c02ee09d91e0126c12e1760d858247855813b047609f146a08bb106055c117616049aab else 0x44620c1f17788b0707629f1160e07651e20c5181393c418760ab278830660faef106076234be1b4182e0bbc360c21c17785e20c9b07f0bc1065193e13a0c046bbc2710608d7784e10611aef09c106235de12e176060bc25c099d96784981e1daaf08c4183e5de1184187cbbc22c1c2ec3f8458382ec7f08328c09cbe1062b0f8bbc20c2f0f97784181666e5f06d060b85de0ba0c260bbc1362e07977826c099765f04b8bb00c9e09713058bbc1260b0bb1f824c0f1dabf0458387655e07adc160b3c0f05382d4781b4182e2ef02e830985de04b8982cbbc09703cbb2781260c3b23f022c1c7657e045838bb27c08b070ed5781160e1769f01c0a3064fe0368312e33c06c184397780d1e07628f01a3c0764fe0323c0eca3c04baec0c1780971305aef01160e3b57e022c1c5dabc03d385585b80789cb30b700e1560c53e01b4182ebbc0360c21d778069301da7f00ba0c265de01160ebb2fab)))
private def rawp8_17 (i : Nat) : Nat := (if i<12 then (if i<10 then (if i<9 then 0x56e009c1967abcac011aef5391806c5de9f05d8180bd38418a3057a4c0f03b28f4981e03b4fe8b15e26c1fd160e076147a2c1c01da5f4187c2605de8308c260bbd0603305d77a0c05e132ef41806e25dde6e8301660bcdd0601565f9b93602e2cf3712623c11e6e0985188fcdc097093679b81168709f3701a3c059e5e0c010ebbcb32f04b83796605c182bf2b06010e5de5581381ebbca72300d9779362e0782ef25c0983b53e4b81305da3c930700ed1f9260b01763f22c1c1d853e458381d8a3c8b0700bb2f90614604e3f20c118f05de418156178fc6683014e578cc4981e2bf1988326c0fe3310627c23c660347815f8cc034982bf19800d3e57e2bcac09b1fc5683009d778ac20c13aef158300875de29c08c16bbc4e8301197789c418232ef138418465de25c1c1760bc4b82ec061f89705d8064f12e04c7657e25c0985da7c498af1464f8930bb00c8f1261564f91e24c0f0ecabab else 0x4519160e0bbc51813a0c93c49a705625dc2ec9b04ba7c2ec9311e1fc2ec8b43817c2ec4b849a7c2ec45a1c1bc2ec24c47a7c2ec22d0e1fc2ec08b43a7c2e458af0abc2cd0603ebbc2cc4183ebbc2cc1168737c2bd2e04cbbc2bc9303cbbc2bc478ec2dc2bc4186cbbc2bc22d0e33c2ac5785c2dc29d06130bbc29c8b070bbc29c15a0c93c28d160e0bbc28c09d068fc2725c2ac2dc26870ab0a7c1da9c0725dc1d91e26c5dc1991611ebbc1769311e1bc1764988f1fc174381469fc1666e8309bc1661168737c15645838bbc15617a0c93c14e8b070bbc14e0ad068fc0da1c14ea3c0bb41a3c13c0bb1160e9fc0bb07a6c2dc0b35b85c2dc0b33741897c0ab0bd068fc05da3c6c2dc05da2d0e13c05da0d360bc05da0c9317c05d9168717c05d9160e9bc05d88b439bc0599ba0c93c057a2c1cbbc02ed168713c02ed06970bc02ec8b4397c02ec834b8fc02ccdd068faed0600af33acc20c05ebbab73300a327ac) else (if i<11 then 0x49311e9f05de4988f09f2ef1362dc0b76b88f059adc2dc2ad4e0834fe12e1768324f09305da0d1f826d0e59897c12e8715e49e0971768324f04b849abd77824c47aacbbc11eab15e16e08b43a8c2ef045a1c51977822d0e146bbc099664794ee04ba1cb324f024c47abd77811687538bbc045a1d565de0116875bacf008b43abd7757609311e2babb024c4797d5d8045a1cbeadc0116877756601168737ab3008b075dd5784b8498ceabc045a1c6755e022c1cbbaab04194617d5581160e2eea9c1160e177546003538bba974583805dd3b28c53825e97600f5585b4b82ec9b093a599b807136d29c15841a6e94604e20d2f4934e0ac4baa3755802ddad1764d825c9e8bb1168703745d845a1c1fa2ec20d560bd17604583aae8bb0116875745b808b43bba2cd060235dd166045a1cde8af1260797745788307cbba2bc1168719d15e08b072ee8ab24c0f17745585e8309ba2ac2f1064dd156116870be8a70568312f453801aacbbad else 0x445838bc465de22c1c3311aef0da0c170ed5786d060b85da7c2f0b9462645e174184c1768f0b82b479385b847a9c15818bc1f5e4981e5de0ba0c263b2bf0582b418a72f8271160e51bbc135dabc5193e09aecab27c8f04d1a2c1c17781b0601d5ebbc0d1e0198b5de04d3a2c1c2ef01b4184cbb2f80d916872e33c068f178465de03478ac3e2ef01a3c2f0f977801a9ccc46bba26bb005c0c5d130bb02e062e8982ec170317446870bc0b27a230bb4e00cbd0baec036062e85c5d81b031742e1760d818ba1705d86c0c5d09d762b0065e83cbb0260c4f41e0bb09831fa0ec9706c0c5d05d83c36062e81761e170317408d7613818ba0461769c0c5d013aec56062e15bacc4181570add661060ab85461768304fc2a3013eab2ee14f82ed061370a6c12ea30bb853605da0c4bc29b02ec41a5e14ba1c04f9270a5c24d3e0bb852623c1365dc29300bb41a3e14780b35b85b0a2d0e9300bb85168701265dc28b438049aee141a6c04f9270a0d2e01368f84a3013eaf5dc24d825d4e2ee125d0e051927092e126a30bbb1)) else (if i<14 then (if i<13 then 0x42f4fa4c0f2ef0b3371160e9fc2cc6d060baef0ab0bd068f13c1666e8f1b0b70599ba0c9317c1464e0d0e2ef0518af55818bc11aec2741a3f03b26d068f1fc0b33741a3c4f02ccdc8b4397c0a72cd5e062f029cac1a1cbbc0a7060eab2ef02706af21cbbc0764da0d1e7f01768b43899bc0560d6643aef0156af160ebbc055830757aeeb325c0985ebbacc0349817aeeadc8f2f06013ab701462b069ea710608c76afa9311e118cc6ea3c15617818ba8f01666e062ea2d0e05c1593a8b0766017aeea2c1c3b1589fa8307c762bc2ea0c1561e178ba6e1b5795825e9b84185e4fb3a5e1728c09aee966af0018fa7a5991e560c04e96647805c193a59813e27068e9382c4b838bba4d8b81e3b2be92e260b0ecaba4620c1f1dabe9168708c6617a45838a70565e9160e1561797a458383b27c8e9160e0599b97a3305ca71322e8cc0729c18a3a2e0ad1e270b68ac8b0704ebba2b1160e13aee8a75d80c3c17a29c4c167628e89c8b0708cbba2700d26232ee89713058ecafa25c4c161daae893060b703bba22c1c6629cde88b071984ebbb2 else 0x5769d060518af5da71061462bd769c20c518af5d938830a32fd764620c4f8af5d88c4189f2fd7612607acc9f5d825c4c8b2fd7604583acc9f5b80da0c4bbbd666e022d0eaf5993a0c046bbd5e022c1d76cf5586d060b8bbd4e368305c2ef5385d06130bbd4e0ac1e9b0b751845838ecafd461160e2ec9f5184583876abd4604e22d0e6f4f88b070ecabd2602e0d0e2ef49802e0d0ebbcecaf418146cf3b28c2710697cec335181c9372ed188313e27cbb2310627caf2ec1b418972bcb33726c12e9f2ad06136179fcab3712623cbf2ac2f1160e9fca72b08b072ef29c1588b439bca302722d0e5f23cdc1b2ac5dc76af4185382f17a8c22d0e33c5ea308b072ef1768b4384c1fc5da2c1d5604f1766d0625c1fc5d974192606f176418a3270fc5d88328c9c4f1761b4189727c5d82e8324c9f1661b4182ebbc5785d06132ef15e08b075db3c558785e41a6f15617a0d360bc5585e22d0e6f1560c01d5ebbc53a4c1c1da3f14e599785c2dc5382b22d0e5f13aec561069bc4d8af156062f0f1d95e830a3c3c3b2ad0627f0ed368324c1fb2) else (if i<15 then 0x566af4180a777abd5683011aef55a9d0603e5deab2ec8b43817d461768347827a7c59845a1cdf4f82ed069b05e9b0b33741897d3605da2d0e27a6c0bb22d0e5f4b94e458385de9715645838bbd2e1269f1d95fa4c53a2c1c2ef498a70568347e9303d4e1569fd260599ba0d1fa2d0e9303b28f419462bc4b93e8326c4f878bbd0628c2ac934f966af1069706f2b41827d465de55a9d0603ebbcab5384187d7794ea31061b2ef27418146af5de4e20c28d5ebbc9c20c51abd779362e0bb41a3f24c47a7c7657e4988f4f876abc8c4189f559779168702e59abf20c464ba9c5de4187d26a30bbc8305587abd778da0c4ba8c2ef15eab4184d8fe2b22d0e12ebbc4d85da2d0e27897438559269f1262bd160e5de24c47a8c76afc461064fabd7786d0625d4e2ef0bd064989f4de1741926a30bbc2c51a1cb313f84f9768324c5f09b17645a1cbe1362e23d5ebbc25c4c8b5597784988f579daaf08b43aacbb0fe11687538bb1fc15a0d1e26d2f82b419264fa6f04da5d068f19e09b4ba0c3cbbc12e2645abd77822d0ea31dabf026d2e830f5de0368347a4cbbb3 else (if i<16 then 0x436a71768b4389e1b41a3d263b2bf0ba0c93518ed5f84583aad5e46bbc22c1d563eaf5de0da0d1e931dabf036834789abd775769c8b071462babb4e01a4ca315d5b80d916872eeeaccdc1b41897575666e05d0649abaaf06c8b439719d51a5c4c163b2bea8c269d160e1774ed3a8c419362ba66ad4e8301f5dd2ec362722d0e5e92ea71761b031748d7622c1c599ba46bb09c45a1cdd232ec458395e6e8bd461160ebb674539588b4399bba26c1a1c762f51d11aec2722d0e5e88c2ed3916872f4275d8ac8b4397a0b33745a1c4cdd0235dabd56062e5461761e17031728b071f0ecab13945838bc465d89ca2c1c3e1d9564e48b07118ecaf2f22e83098ec5ea3915a0c3d38235dc89d061e8c1f2ee4368305cb3374f213a0c3d183ebb908d98da0c175dc82e83099666e9e41160eaf233377149a70560b818b892eac2f06c0c5c4974e0ac36062e22ccdc1e1b03171132ccdc0b818b8898b33705c0c5c42e2ccdc36062e1371601b030f2f05768309b14ea382ab12e2ed0649c15581168757aee0a9c1168755977054611687538bb824d8af1568347c114e9311eab2ee08518af55a0d1f0427d565d906a7820a72cd5e8347c102ed168749a7e056eb34181464f02b75980d1e0abb9 else 0x4bb45a1c4ca34fafa9f1666e8b43899ba4e830f4627d5ebb95993a0c3d183ebb91768b072eab0d9382a30bb45a1d269f829328c57aad068f829314e59abd068f821369741a3d5ebb821168753a8d5ebb815d84da5d068f2f815b826d2e8347bb815984da5d061ebb81559362ec8b43978153aad3e22c1cbb81519b41897538bb8129d06132cd6e9b8129cb357a0d360b811564d2e23d5ebb8113e8b43a8c76af810ad368324d5ebb80abd760ba0c932780a7c1768b43899b80a3c518af55818b80a3c29cac1a1cbb80a2d0e931788cbb80966160d5e12e9380956a722c1c3ebb8094e465da0c931780939160e28d5ebb80938069328d5ebb809369741878ecaf809261769d068f1f80916871713966a3809168713966a31780916870bcb9469f809160e518af55978089b4ba0c3cecb38088b43a9ccc46bb8088b0757a8c7cbbc0))))
private def rawp0_17 (i : Nat) : Nat := if i<8 then rawp0_8 i else rawp8_17 i
private def raw (i : Nat) : Nat := pageRead rawp0_17 i
private def board := recover ⟨15,0x20000140000280000500000a0000140000280000500000a0000140000280000500000a00001400002,0⟩ parent operation 9
private def word (i : Nat) := expandWord (raw i)
private def move (i : Nat) := readMove 15 11 word size i (operation i)
private def ok (i : Nat) := checkRow 15 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 48 := chunk_sound ok 0 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 96 := chunk_sound ok 48 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 144 := chunk_sound ok 96 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 192 := chunk_sound ok 144 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 240 := chunk_sound ok 192 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 288 := chunk_sound ok 240 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 336 := chunk_sound ok 288 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 384 := chunk_sound ok 336 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 432 := chunk_sound ok 384 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 480 := chunk_sound ok 432 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 528 := chunk_sound ok 480 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 576 := chunk_sound ok 528 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 624 := chunk_sound ok 576 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 672 := chunk_sound ok 624 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 720 := chunk_sound ok 672 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 768 := chunk_sound ok 720 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 816 := chunk_sound ok 768 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s816 : Span ok 816 864 := chunk_sound ok 816 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s864 : Span ok 864 912 := chunk_sound ok 864 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s912 : Span ok 912 960 := chunk_sound ok 912 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s960 : Span ok 960 1008 := chunk_sound ok 960 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1008 : Span ok 1008 1056 := chunk_sound ok 1008 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1056 : Span ok 1056 1104 := chunk_sound ok 1056 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1104 : Span ok 1104 1152 := chunk_sound ok 1104 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1152 : Span ok 1152 1200 := chunk_sound ok 1152 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1200 : Span ok 1200 1248 := chunk_sound ok 1200 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1248 : Span ok 1248 1296 := chunk_sound ok 1248 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1296 : Span ok 1296 1344 := chunk_sound ok 1296 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1344 : Span ok 1344 1392 := chunk_sound ok 1344 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1392 : Span ok 1392 1440 := chunk_sound ok 1392 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1440 : Span ok 1440 1488 := chunk_sound ok 1440 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1488 : Span ok 1488 1536 := chunk_sound ok 1488 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1536 : Span ok 1536 1584 := chunk_sound ok 1536 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1584 : Span ok 1584 1632 := chunk_sound ok 1584 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1632 : Span ok 1632 1680 := chunk_sound ok 1632 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1680 : Span ok 1680 1728 := chunk_sound ok 1680 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1728 : Span ok 1728 1776 := chunk_sound ok 1728 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1776 : Span ok 1776 1824 := chunk_sound ok 1776 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1824 : Span ok 1824 1872 := chunk_sound ok 1824 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1872 : Span ok 1872 1920 := chunk_sound ok 1872 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1920 : Span ok 1920 1968 := chunk_sound ok 1920 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1968 : Span ok 1968 2016 := chunk_sound ok 1968 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2016 : Span ok 2016 2064 := chunk_sound ok 2016 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2064 : Span ok 2064 2112 := chunk_sound ok 2064 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2112 : Span ok 2112 2160 := chunk_sound ok 2112 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2160 : Span ok 2160 2208 := chunk_sound ok 2160 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2208 : Span ok 2208 2256 := chunk_sound ok 2208 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2256 : Span ok 2256 2304 := chunk_sound ok 2256 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2304 : Span ok 2304 2352 := chunk_sound ok 2304 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2352 : Span ok 2352 2400 := chunk_sound ok 2352 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2400 : Span ok 2400 2448 := chunk_sound ok 2400 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2448 : Span ok 2448 2496 := chunk_sound ok 2448 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2496 : Span ok 2496 2544 := chunk_sound ok 2496 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2544 : Span ok 2544 2592 := chunk_sound ok 2544 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2592 : Span ok 2592 2640 := chunk_sound ok 2592 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2640 : Span ok 2640 2688 := chunk_sound ok 2640 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2688 : Span ok 2688 2736 := chunk_sound ok 2688 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2736 : Span ok 2736 2784 := chunk_sound ok 2736 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2784 : Span ok 2784 2832 := chunk_sound ok 2784 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2832 : Span ok 2832 2880 := chunk_sound ok 2832 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2880 : Span ok 2880 2928 := chunk_sound ok 2880 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2928 : Span ok 2928 2976 := chunk_sound ok 2928 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2976 : Span ok 2976 3024 := chunk_sound ok 2976 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3024 : Span ok 3024 3072 := chunk_sound ok 3024 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3072 : Span ok 3072 3120 := chunk_sound ok 3072 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3120 : Span ok 3120 3168 := chunk_sound ok 3120 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3168 : Span ok 3168 3216 := chunk_sound ok 3168 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3216 : Span ok 3216 3264 := chunk_sound ok 3216 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3264 : Span ok 3264 3312 := chunk_sound ok 3264 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3312 : Span ok 3312 3360 := chunk_sound ok 3312 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3360 : Span ok 3360 3384 := chunk_sound ok 3360 24 (by decide +kernel)
private theorem checked : Span ok 0 3384 :=
  (join (join (join (join (join (join s0 s48) (join s96 s144)) (join (join s192 s240) (join s288 s336))) (join (join (join s384 s432) (join s480 s528)) (join (join s576 s624) (join s672 (join s720 s768))))) (join (join (join (join s816 s864) (join s912 s960)) (join (join s1008 s1056) (join s1104 (join s1152 s1200)))) (join (join (join s1248 s1296) (join s1344 s1392)) (join (join s1440 s1488) (join s1536 (join s1584 s1632)))))) (join (join (join (join (join s1680 s1728) (join s1776 s1824)) (join (join s1872 s1920) (join s1968 (join s2016 s2064)))) (join (join (join s2112 s2160) (join s2208 s2256)) (join (join s2304 s2352) (join s2400 (join s2448 s2496))))) (join (join (join (join s2544 s2592) (join s2640 s2688)) (join (join s2736 s2784) (join s2832 (join s2880 s2928)))) (join (join (join s2976 s3024) (join s3072 s3120)) (join (join s3168 s3216) (join s3264 (join s3312 s3360)))))))

theorem root_excluded : Excluded 15 (PackedBoard.pack (pathDiagram 15)) := by
  have root : PackedBoard.pack (pathDiagram 15) = board 3383 := by rfl
  rw [root]
  exact table_sound 15 3384 board move (fun i h => checked i (Nat.zero_le _) h) 3383 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.ParentTable.T15

namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable.T16
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ParentTable

private def parentp0_10 (i : Nat) : Nat := (if i<5 then (if i<2 then (if i<1 then 0x480ce210b58300481b8120aa19039c8228a0600b8120671083341384424ef201702908e234138c794e0c01704d11c0ac6683009c09c120aa1906b0181ea05c09d227040600b41586c1140b8760272560b0b482d04e1b0168b else 0x5c010005c01500d4060005c015809404580600650900017005602500ce056005602400ce095806002700d4044014e0f50060017008e046804e06385900170052023811a013818e1d38060017009a047005601381da018009c03502d8018035401753c0017005602500ce04201980158e) else (if i<3 then 0x1cac05c020015811c14002e01581b005604406580c009c0670a3859830896001700ac08e08c015811c0c810b01801380d00870d400c004e06511380c04cc284017ff9c05e02c025823805e02a010018005604a075808005c04a0b2060005802403580c00940ca1768d else (if i<4 then 0xa008e0a801600b820e0289e500bc05804b033808014c0ee01780ac04006a055808005c04a094851c04002e02581a03ca020017090005802903580c00980ca074041824846d017008005c08701000b809606a044029c2c002e015812811603006500c02100300a38d else 0x100170258338420700170138358438520181f00170158250338558180228850938a30b2014f05817816023810015067017815833810017026034080016015823845854144017010015823850017015836015823865818027093a32a400170260c))) else (if i<7 then (if i<6 then 0x339348128200170158358440539b40178160200160238668758100170238b3817017023840017026033930017026035043b32b400160148228458180250340850940a3c468170138170100170250500170250320a00170150350430521140170c else 0x25003280420066001580240032804200b58018001280220047001280220075008400920155001800170012003200568012007281d400170014803680420222801700158036004500168282001700168036c5f30017801600258034005700178015001000338013805000158025003380a5801380100017002500500017002510) else (if i<8 then 0xe3405c026010018005c02a035040005c02b02501901560300750410b4002e01581280ce0ac01581200ce12b01801380d408805387a806002e023823404e0c716400b8052047046809c18e3a701800b809a08e015809c1da03002701a82d80300d500bbe4002e0158d else (if i<9 then 0xac08808c015832c06004e092851090002e015811011802b024019c10a0a40a580c009c06804387a004e227018013c50a02d16200b809a067016501005e02c025823805e02a010009010c0a001581280c814b01000b80940640f2880005802503580c00940ca0720d else 0x838170250b2814c158170158200158560158240300158240b58170180100440100180271340170100338100500179a20100150170340176150178160238328100160770178100158438170238728170260100438c00160148358439858100170c))))
private def parentp10_20 (i : Nat) : Nat := (if i<15 then (if i<12 then (if i<11 then 0x30005c01b80186747005e00b00250068015c00bc014002700ce0200015804700ca04a40178040005c012c0340087014a08a0017004800ce0a80016002a0092009004300cb004c04200938145005213300178027008a0080054802f008000b8012806c010e02940d301c0005c00a80238065015400bc0240f else 0xb88c002e01581280ce08606600ac0900670a580c009c06a0e500c005c06d124099c06004e16300c005a06dea000b805604703302141480ec01581200ce16b01801380d008705208a006004d012823004e02f18380c009c0300228e9805a3e501800a00dc0252420d) else (if i<13 then 0x99006004e92280bc05006001700ac094067042033005604809580c009c06a04382903d403001701b44d028701801345c95a401780a0080028023832c05e02c03700bc04006001600980d60870b000b805606c015812019603002704a028e389017810005c02b0368d else (if i<14 then 0x258350440521000170158250338558180220850180a40180c38d28e20186358170158138100170540600158138338430528d68170100170220500170130338180530621900170158230328420660158238958180270338d38180f30171128180c else 0x258339000160258338150531770178158100350438100758140170338100170250700170130350438531449538178250300170258341c00160148230458180260320850940130b38180250e30154368170100170228320638178100120400170c))) else (if i<17 then (if i<16 then 0x2f014e059c0178040038000b8015804700cc02b00158048021600c002701680052069c01401e600525f800170027008c01940560028008e019009400300090019001781c700600138032002f04cc00b8152802e005201a0017034489d400bc0160028008000ac023806601d20418015802c00d402000160f else 0x28005c0450320a8005c02b023019415802b0238190256030027061c34c1c501800b4448fe501700a4088060015811c0c810801781002c002e015811c11802b023819021603002701a01081a8014011006022701801300d42a4a0200a805002f020020005e02c0370d) else (if i<18 then 0x178160140348400160238330428a70178238100170500138130330421438168100170220500170128360430528180722100170130228460138638138830180238b28180230e25840170158248338178200170700158238320c68170100170228c else (if i<19 then 0x500550190016820e3a0005c015008e0330154017004a0338250017008e0c3806002400c8103044b4d5805e0160090010004805380580200054023028c010035c0178050020004a054005c0738056020005c02600d6044014a0f00058015008c0458060064004e022024e0a280482860e else 0x600e5004e01200ca0180088018055016385cd016005e01400400338040066805e014004c030004e02301d0017005c030005c02300ca0e0005c01300ce013014c06286d201780580238040057005e02400c00128280017004c036010e053018a2c2805e01500d0010014001700540360e))))
private def parentp0_20 (i : Nat) : Nat := if i<10 then parentp0_10 i else parentp10_20 i
private def parentp20_30 (i : Nat) : Nat := (if i<25 then (if i<22 then (if i<21 then 0x170238332640178158370170100170400170258338b3817010017040017025920017013835843bd20170150100170258338600170258340438c4810017025835043920017015035845054063d600170158250338558180240128180530180228c else 0x32c06010a0938511cc802e01501ac1140a80623d0005802a01301a410a02807580c004a06a044029c3541c80f388124da02e01480b808c08701700b804002e04000b809410601000b809418001701284c002e01501a810e0a61a500bc08e02e015010004c0aa0800d) else (if i<23 then 0x458138640738823340178160238468558178100120470170220700d38178270170238320660100800170260338421a00170150360450538625428158178230300170220750120100170260338420700170120360438521400170158250320560c else (if i<24 then 0x67020000b8015006a005e02a001800e733413b00017802c009601a804400a501880438017802b004e010001380aa018e042c014002e004801ac04200c7005801280100080005c012c035008403c000b801500440114029c06203c9005e009c0220088005e00800120080005c00900320180005c00ac0220f else 0xc009010a01385202c60288b600b404002f02000b805406a04384ac04002f016011c0400ae017810005012101000b8098068043878005c04c034021c78e02001780a004008d017808004e080017011c2c002e01501a805c0a8017039cc8002f014008011a02e0100d))) else (if i<27 then (if i<26 then 0x818144668170140100100170258600150178200400170158358148550641268170100100151738100170148170300170150350850178200b10c00170158250458180240750138942e00170170150350100650178200910a00170158250318558c else 0xd45705e15040318501004011a00158401408a5518705846204ca100401705625116556c5c005e1405810100160968505610058258c660058180d641cce10058158d618094656c0160602491618094750a) else (if i<28 then 0x402c0005e0160096047005e0150080015809406580400848240016006003580480550190146805c010005c02280c80608040080005c015809404580480650060084024a0a209c0017005602280c805600560218216018009c03203100d280580f2005c1118058ca06a0c01780580258e else (if i<29 then 0x108100300170150350840100170258318d0017015825031855818021085091e450178168100140100500160240100418160c70100178138200158238328718170260328b00160180358440538629f50178160370178100158100500160180358c else 0x100178100118400160258320418b00178100158218540170260338420100b0016018035843852061a52010270a800178150100308400158250318958100b4015820017026035042121130016011035818025065072081c968120100308400170c))))
private def parentp30_40 (i : Nat) : Nat := (if i<35 then (if i<32 then (if i<31 then 0x40ca9802d010008005c027033821421602001000b804c06c04382980600e512000b404002e013019c10c030062849405e04103000b8098068043888005c02702302200600c70180418060145583ac8374e02f016012c0d00ae01700bc04006801000b808e10a0158d else 0x118005c027010018005c027034021c048148010060434002e01381a004e0a7018011820cbe083500b405c020015010005c027033821825a145010008005c027034021c14624001200b804002e024019c1060e001701200ce0830d1070005c02703400c014e0300730d) else (if i<33 then 0x2804021c5002e090708f002f04e0803002808e3a0101250501043002b09019c4222005009c3388499a0b814020040200160460c00b8238663140981006004e0803002e08e19962023040080170480ce3801084005c120338b else (if i<34 then 0xa400d003ec0017801240054002c0244000b00056006b00170149c005e002c002500230005200cb00175dc0c005e002d00260019c010c00a00077000b000960067004300280035a002f0014001ac011400a70063003800558002f00160012000ca00ae001700130005200880053805a8030c01a00235800b8005600280032000a000400060001791 else 0x240768180270118210550640730f60181151231319414130180170150368150550768150238a6018015021831054904911921541d510180168258178240550180168378460148640c48178178361030168148360160250340758178949b68160c))) else (if i<37 then (if i<36 then 0x2a00da00a805500ed005404b0018002a008402240e481e211451980017004c0056012003380830144042c01800230084023805500c801ce0418091814204d400c0017004700c6020806680e7020c048c0a103c8005c00b0025803000860188063810d0056008c0210087034e161c018002e009a02380158f else 0x2e0940bc4403018e388187e005c130158480ce208758300441b8450a818e3988120a0600b82386215a31c731026500b8148470c42b41384220f11c1802e09a238158481da0c0270221142a0631cc06082913242d4c0c0170b) else (if i<38 then 0x786018008e016088401800580368119ae3005e0160096035015c0178054020005602501960718200016005603580600250194146805c0148080017009403101d4081824001700960180090055004e074020401489d8017805201000440400050021021a01780400138100017008e0f00e else (if i<39 then 0x158238858180100370450530618700170250330419450180170200168568600171c3816010030203016010030016a518100167400170260158238318658180270350430518c50180170218468538630711438180270170460178621b30180260c else 0x200130638180260100160520600170250f30101110102160168100170218310630100170260310b00170238318413150168100170230318410700170260158458180270350418950180170368430e30161019110180264c10170260158238300c))))
private def parentp20_40 (i : Nat) : Nat := if i<30 then parentp20_30 i else parentp30_40 i
private def parentp0_40 (i : Nat) : Nat := if i<20 then parentp0_20 i else parentp20_40 i
private def parentp40_50 (i : Nat) : Nat := (if i<45 then (if i<42 then (if i<41 then 0x300017009601300840170094075006002382900b380480d1108e4321100017009801580900318196018009c033810c0510310016038e0160090032048c013805e151805e0238604018004e036810e01744d2017005602400c80100054060005601400d40438146015839a01700940168e else 0x128005c04a017022005c02207380b8094143013d8a805e02c024818c0560a0016012c0cc0830b700bc05404703000ac09406708584a428602e02601a81100a7010038c48002c01481ac06004a06503a020e123014143405c02701000b809406206000b80841460100d) else (if i<43 then 0x19810818a016811c0c808001700980ce0820180b205cc30301600a804006001580a40d010801000902ce02080600bc052020011820005004308680b808e0200c380b404002e021828c18002e02601a81062e2017013005008a015010005c10801000c02ce0200150d else (if i<44 then 0x178150230148200150600158250330b58c4015822030017026035043853061163816815035041850017026035843051212221017025810016855063a900160158358180250338750838930a10140238165b68170258140238310100500180240c else 0x10c0510294018005c036838e016040c1111f810f3005e0170080047005e02680c0086805c02600c00c6005a02003c11f0005e01600940148040031804e0100180016009003381040d40056020005602500ce041005815205840158094034068001600960350110053818401600902470e))) else (if i<47 then (if i<46 then 0x100610d08170200109100160258120438530614150170100158400170158240328100500158110350438510c68170100170238500170250338431650100170260158458180270350410950180170368d30160f12700170260158458180270350c else 0xa008a0a706000b8090067042828c04e3491b0482405e02c021008015c02e01080800400aa01000bc04002b023028404002e08000b0096066041098c05e020015820404002e021008024002c025808010e020061008090002f013010005604606100b80960200438d) else (if i<48 then 0x430511509600170258350180530613c63d33e05160170118108200150238600170250100140538610e68168100168170300170250340900168170338100500170250342052132207450178150238310150200138200138a60178220300178100c else (if i<49 then 0xd44494c6021c17856250ce5699874a0c9049a17854240c45705c1005c1488017094651c017096353561088017094334d0100422005c258c5a005c1488c14880170847005c250c4c534e1508017096350a else 0x3180568063807181e3801800170026804700158024007680180027001380120021803100518085009400a200b10136014501520161817103620371801800270016802400568018002700360045005400b6001680d500180026810401120491001800168025803500160021807600158023803180b580c4fe0280178017002690))))
private def parentp50_60 (i : Nat) : Nat := (if i<55 then (if i<52 then (if i<51 then 0x30005c011c0318082019a039c134002e0052011c04680a7064e00c0017004d011c00ac0668030009c009c0118042019406b00e501e30404150c2b1002e005401b401500ac8e471d00017004c00d600c0027006a0110029c06200e302040628018002e008e019004180a201da041c09182c8005c00a40238f else 0x220550618713250178160258470178150200158250658748800160258118450540619368170100170210500170258350180540638712000170260358180270338418840938170218c18168e16116200170260358180270350440538618710b50c) else (if i<53 then 0x600170088046814e1038060026004a1420546018009c016811a1a10058025e98e017805802580d0057005e01500860118100015809403182560a40056020005c02600d4043814612204c001600960158088055018e071881a017004a010004a040005c02500c6094028001700960180e else (if i<54 then 0x2e0400b8238631043901704a04021c100c33800b825067106289c502005c1303583009c1a87503005c1b4b21830607081804eb860bc1606e05e08c2002b0863001604b0ce20ce47a2f800b82606b0601383508714830ca50b else 0xca6a39aca6c1805e0150090046005e0100046040005c02400ce0419e400170098035806002700d004381480610290018004e03281060f3806002700d804401441520060026806019180600270046046005a06401c8211006001680da018014b4b4805c0170096017008001201940868e))) else (if i<57 then (if i<56 then 0x420510850940a20b12f68170100170218310638110200170258350440538618711000170258180210550180740838918a10184b58170100158238318620178200170260358180270610f00170260358180270338738820918160228c10180168c else 0xb038602d02000b0b8002e02601a00580a701701200c4123013810830403002701a005c0a5ab500bc05804903280ac14002c025819c10602c0c700bc05604a03100801960e9083808808002e02581a038a1e3015010005c04c03582201442e0016012c06004c0350d) else (if i<58 then 0x300650100180128a38b18168203300170258180228550128738820180240180c18146b58178160238120100300110718150a70178158210100538178210300920a00160258120440511a41b29c10170260358180270338418840100160b38100c else (if i<59 then 0xa41843801704a0d02105120a45091d32282056094200850500807002b08f534170270800b8250641d041c1702e0400b8218a005c12c3194c2c66001704b0d421051b4305e0a01002b0942801584a25c5325102e0960c0228b else 0x4001780400158088051018001600960338108115005e01600800160096067005e0150080015809406581c00160096010011405404da017008001700960350060054018e2d013084d04ccb341cd40017805802580d00438146061005802480ca040031c0170098035806002700d40440e))))
private def parentp40_60 (i : Nat) : Nat := if i<50 then parentp40_50 i else parentp50_60 i
private def parentp60_70 (i : Nat) : Nat := (if i<65 then (if i<62 then (if i<61 then 0x2104d002e02380805c4300015008005804b03202081c810301401002c002c025819c10c0240620388c14621320729c05e02c02581a015c02f02700bc096068015810021a12a0a1858045a02e01080800c002d0218180210120017010c0c03ca01780800580480570d else 0xc02066eb01780b00dc02f010018004e040091050005e02c03700bc040060016012c0d00820b3860005c04c03580c009c067041042024e1430b12ca568eb635c0ae82c9202f016010c0c40ae017809c04006604000a804002b022029018602802004800560470330d) else (if i<63 then 0x510170240320900140238321751819905450178148140200138200158210810170238300c08158100100110500138200178108311700158238318410148100328402168170150200110200170258330928a00138210300170258338180530620c else (if i<64 then 0x6110050cc702f0561203388219a3ac84927286584c032d05c0b81084004e0803002e0961a84396c05c12c339e24000a02382c0802801704b0d421c5138a74ef0df0c00e960b8140450c80a01006005611c9002808e080170b else 0x520011807180170091001701b181c000170026003580440011806280720017002280a1801700c10017002289f20a00001700260035804500180026803280410094001700268032004180e280f2010180170016803680450052016100170015803600450052001700158036001541b30017801600258034004380520016002490))) else (if i<67 then (if i<66 then 0x118200170218b20c00160258318411760178100110420100170260310900170260320128518120712842932a12b00170260340170168318720128918120b1012f450178160228470178100158218528600160258318e58120200170260358428c else 0x12e05e0a022025088280158450c8524b418305e128f102e0981ac4228005812c340851491b017825040224530c205c13035085054100d002e0940b8220a505c12431123284097c582f0581203202019c0bc11840046108640b) else (if i<68 then 0x340400138228321451521602458170178140370118528600140218178200170240328420910a00140228321521609703c5017815021831056015822030017810013840017023832841851122130940513521d300178160250340418510128200c else (if i<69 then 0x6d004c0338018122424864980017004c00d6022805380c601ca0410017004c02c600c0016006e005801140668030008a0a08018002e005801b4057002f01d800bc093e107005e00b0025006401020280077002c0096019004080a0035800bc0160042004002b8012802f0080009c02280c101c000bc0248f else 0x310600170260320418511611700170238328180520170718180915f50168150238300170230328418510130180c60168200170230320180518180710180170341919a11b00170260358450530628720180270180b18168230180f10180170168c))))
private def parentp70_81 (i : Nat) : Nat := (if i<75 then (if i<72 then (if i<71 then 0x1800561283388614a3081404759a0b81382f0961884002e08818c9302005c10cd002e08e19041826514aa16302f0461b84002e09419c41be28000b82506710c29061826f980b41002e08a190180a3060388a302e040090218b else 0x2d098190418a01da0b82606a10828c601cc05a0a02002e09a190401072460b8100681007001702808009c23065104434951442c14281682c0881805602d08041c93140ccda175002e0561203282a0800b82586a10e298b10b) else (if i<73 then 0x84014603081c303a307840f80017004c00d6021c05300c501c800c0022814300600134033808403c4489c922926425064a80017004c00d6022005380c601ca00bc0268067010a028c0d20030009a019c018004e00da0a0c018002e005c013404680a701dc00c0022806302d806200d301c208c511240170f else (if i<74 then 0x200170228320418838178110120300120218760840170200b20c00170258340420519a31b19c11d00170258340438528620180238130a1813022e258170158240300158238330428518a68170230178100118210500170218310b00170238330c else 0x544d53d63572d81d900178160248330160258338418828140160218310500160258338430518611411500160258338430528618711e70178158238320558648738178220300170258340410f29019111200160258340438530620713868170138c))) else (if i<78 then (if i<76 then 0x2e05210c3002e08e1984292828e590c182f0500803002708c3b0849262845818002f0521141008004e118328831445b8c59a738a79100a20f560b8158490c4200138440c04b41704405e080300c005c11c3026850ea91600b else (if i<77 then 0x100016008e033010a0a7005e0238048020005c02181c0013808c032010616385c6180005c02600ce043014a018008c03102480a18e903b28f083d0005c02600d0043814c062805c02402480a1c414017805c02680ce042814806181c0097005e02680d6043814a06201c608082401368e else 0x661523207210305c11cb002c09619c430a4186cb01782c08c194420ce05e110138401400bc240603d08111056ab0f69ae1de005e0b02406710c28c7702f04a1104402e08839c819222800b02406710a2917602f058124328b)) else (if i<79 then 0x33405e0240130180052047030042824c1440b0092c4d22871528b0c5c002f014011c0ca08206680bc050026030009c08c0640840498284160017011c0cc0850520ba460e3251a18d8005c04a034021c14c0c5072040a65602f01601200ca08405183b805e02b0238d else (if i<80 then 0xa40b38c28d20e18f00160258350440538630720818913368170158250338430520600860950a48b30c28d18e00170148238330418510600170250338430528610e50f41039121219300170258350440538630728818915e60178150238328420c else 0x17858258d44414e629c881a9c17858258d04394861a1a95a94b4b0ed338af1c0017856250ce4314661216948a))))
private def parentp60_81 (i : Nat) : Nat := if i<70 then parentp60_70 i else parentp70_81 i
private def parentp40_81 (i : Nat) : Nat := if i<60 then parentp40_60 i else parentp60_81 i
private def parentp0_81 (i : Nat) : Nat := if i<40 then parentp0_40 i else parentp40_81 i
private def parent (i : Nat) : Nat := pageRead parentp0_81 i
private def sizep0_10 (i : Nat) : Nat := (if i<5 then (if i<2 then (if i<1 then 0x42148822084210a8a20842308427184220866308441384620842208c410c0c2084411044128822085 else 0x508080810e0c08104040ac080408108040810c0408102043830204101021c18102080811e0c0810608084020408202080c80a040810214087) else (if i<3 then 0x12080c0811a08083020420102040810258181021008102140810204202020410102080d006040930c080830204203020408704041810204687 else (if i<4 then 0x1020c101040708602041010270202020420302040850804081060808a040418102040810258182021c3010204081160c08104041010404087 else 0xa08208238408208409a20208218208208210370a08610270408a202082306082082788182094102182086082082502186))) else (if i<7 then (if i<6 then 0x2402304082082c0a08608208818209018208808208a08208209618208808208208362048818208808208c10208209c306 else 0x402010280402010082806010080c0201008040208020080201010040205010040201030080201010040802008072e0400804023f0480802020081002010082408030080408010089) else (if i<8 then 0x2238408810209220208210208360808208808208c08208208e18208408238608210209e18208610220208210210360a086 else (if i<9 then 0x102080830204081360c0810c0408102042810204082020c081040428102080d90604098120c10102100810214201020408804041810204087 else 0x608210300808408c08218209018408818208e10210210230a102103f8c0821840a218408608228210208a102082616186))))
private def sizep10_20 (i : Nat) : Nat := (if i<15 then (if i<12 then (if i<11 then 0x8020200c94080100804420801004020400804020800818020100804020400804020c02804040100808020100808021b020040401040040c020080402010083408010080406010089 else 0x2d0a08208220208220208220408208608220408348c08208208808208c08208208e08408610228218208408a102102286) else (if i<13 then 0x6082d840b02820820860823020820822040820860820fa2821820ac10240408a10208258408608218208208e08a102106 else (if i<14 then 0x20820a02020821820840840820840de60818408230408208260818208e102102082b0a082082182088082084084084086 else 0x208c0821020d830408210268408818208c1020820823820880820a01820880820821021820840c028808209418408c086))) else (if i<17 then (if i<16 then 0x4020300804220400804020300804060100808020200808021b0200402010200402010280402020081402010100404010280802020080626160300408010080402080100402040089 else 0x80820a42020822020821820820861020c2382088082086082b06082202082282082088084088082082f9418208c102106) else (if i<18 then 0x1210208a08208250218408a10208268818209010208210209e182084084086082182083396082202102202082488182086 else (if i<19 then 0x80810080890200808082010080818080820080808080ed0600818100828081808081008d82008100810084008300808080808601808081008180808081009808 else 0x10e080840208081020660504041012a1810106040870404201020438202080810244201040428102080870404081020470202080890404107))))
private def sizep0_20 (i : Nat) : Nat := if i<10 then sizep0_10 i else sizep10_20 i
private def sizep20_30 (i : Nat) : Nat := (if i<25 then (if i<22 then (if i<21 then 0x421b8828188240842718823084a20843959481084a1084262842109c4108421c10210a42310481105 else 0x202040810e0808102040910c08081040430202040810204081dc64181023c38304041810210181020c0810c0808102046010c100820204207) else (if i<23 then 0x408208308608209018408608209a08808208408a0820823840820820be30208608268c28208208c102082096202082086 else (if i<24 then 0x101000800802002008008010037d8038010020040080100222c03804002008008010020580280200200400809002008008050020040080100e00c0080100200400815006004008080060080080400400400809006004008b else 0x1020808104061080e04282020409528100820210082021828102040850204081284c182021c182020c08110080820208081200c1010808087))) else (if i<27 then (if i<26 then 0x20314885080c081160c0810e080820204085080c1012e583820210101020c0810228181020c08104040970a08082020c08102342010204187 else 0x1823c1010a10182021c203020408106040880e1818102040814a1c182020c0811614201020428202040880e08083020408a06040830204087) else (if i<28 then 0x9d01808088028081808081008083810081008080898282008080810085818080810081008080808982008080818080820080808081008100810080e702008088 else (if i<29 then 0x202101010214201020450402040830204081cc2c203040430104041012648301080408108040810e08081020408d040450406080850404107 else 0x24620942108644184260842209c41084211043c4082120421104e1284210852208c210843b10437385))))
private def sizep30_40 (i : Nat) : Nat := (if i<35 then (if i<32 then (if i<31 then 0x9703830281008080850484010080808100808e0403810080810080840080828080808085818080810081008100808080e582008080a2038100820180808e8508 else 0x161208086040408202080811208082020c0810206d29101c085040408102203860404081025c6060a040810214081020408904041010404087) else (if i<33 then 0x4082182082b0c10218208409008228208208a102083c9618408e08220208250408e10220208268c28808208c088082086 else (if i<34 then 0x800802800801801000802801000801000804001800800801000801000c360030008008008008008030008008008008008040010008008008008008008070020008008008030008010008008008008008008300128010008058010008040018c else 0x240218208208210208208298c1021020860823080820820820838b4086082384082102088102094102202082102088106))) else (if i<37 then (if i<36 then 0x81008081008281808080808080c3008300808080808581808080808080808080858280808080808080808087038082008080808281808080808a818080818088 else 0x1040410102080c60214081020448202040810204089080408102040811210081020c081024c181020c0810e04101020408202040812018107) else (if i<38 then 0x20081008281008080c282008080878280818080808083810081808080898300820080808080850081808081008081008c03818100818080838181008180808488 else (if i<39 then 0x209810208208228208209020210208408810208a1021021840ce08808208c08208209018208208208e084084082182086 else 0x409208610208608210210280a20208228808208a082082d8c2820820a808408a0820822840820840821820d008c082186))))
private def sizep20_40 (i : Nat) : Nat := if i<30 then sizep20_30 i else sizep30_40 i
private def sizep0_40 (i : Nat) : Nat := if i<20 then sizep0_20 i else sizep20_40 i
private def sizep40_50 (i : Nat) : Nat := (if i<45 then (if i<42 then (if i<41 then 0x70082808180808180808081008080808f0082008080830080808080810082008080818100818080830100808100cd868080818100838100808081008980820088 else 0xc0208083040418102080e2140408202140810204e87020420102040811004081020808116080830204081020809a121420102041810208087) else (if i<43 then 0x209408208c10208408209a38408810208610210388e18408608220210258818208228208209c084088084086102184086 else (if i<44 then 0x1408808408808208250208e08208208258408208c08208208238218408209c1022020820820880840ca094082102282086 else 0x2008080100200804008020080208006008020200200802020020080201802008035c8460081601002018040080a008020080204002030020080201002008080080200812008020080200806008021b8a))) else (if i<47 then (if i<46 then 0x208808408e084082083e86103c9608210230408208250818208a0820828a008408a0820822040821020a408408c082086 else 0x10204381020408202040ff0804101781018202386840604083040428102040910608085080410110041010404101301408302043810404107) else (if i<48 then 0x208238208408208208319a28218208e0861020829103840880820921021022020820820b848208c0880840a0082688186 else (if i<49 then 0x20820942020820820820fe202083b9858a08608208808208c08808208e302202082e9608a08608220208209008c082086 else 0x2008020083001802008060080206002030080080200802008020080200802008020080209002018020080c0080200802008040080600802008020680c008020180200808008020080200fb003802008a))))
private def sizep50_60 (i : Nat) : Nat := (if i<55 then (if i<52 then (if i<51 then 0x5020408102043030204081220c0810404381080c0810204081020430202080810358081120408102040810228301020408102040880804087 else 0x20820de18209e28218208208e08408208268818209008210208209e0822820820821820840820e2082402082082082406) else (if i<53 then 0x18080808082008100808280810080818080c9820080808d8400810082008080808400830080808080808400818080808080890401810082008080808400818088 else (if i<54 then 0x18a10842708822084c10842194421204212082108823085e20aca11842508421087a109c2108421305 else 0x102046830204483040428102040a7020438102040810214101020430102040810804101100410104040810c080820206d8702100820204a07))) else (if i<57 then (if i<56 then 0x4210843c290210a828084210842c08c21104210883f290210a4270846108601090210842308482085 else 0x82008100890080810082008080818080830080810080d00580808100830080808100918280808100808083008200808080840083008080808086008300808088) else (if i<58 then 0x1080c101020c0811c04181020808108041010406009021410104041012010082021008102043010404081020490102140810204182020c107 else (if i<59 then 0x102180810204081020408a06040830404181030430108040810248484060408402040810218081020408b1010181020c08102047010804087 else 0x1602006008020080a00802008020e00a00806008020680a00806008020080c0080400802008120080e008020100200802008020080200d2005802008020080202802008020083c008020680200802008a))))
private def sizep40_60 (i : Nat) : Nat := if i<50 then sizep40_50 i else sizep50_60 i
private def sizep60_70 (i : Nat) : Nat := (if i<65 then (if i<62 then (if i<61 then 0x10804101024c3050204081020c0811004081040408102040ce08040811804301020c08102040811a1c1010804081021008102b82030204607 else 0x20c41023040860820b010240408a0820820980822820820820820820820839880820d690408270818208218208a082086) else (if i<63 then 0x4020408402040810206f200e042810604084020408b080c1010c0420202044810204282020409610043010804081023008112040820204107 else (if i<64 then 0x208268a0820820820820820c2d9409010228208208808208258218208c082082082082082d2c082304086082682184086 else 0x40080400804008020780200802010020080600802010020180200802100020080202802008020080a00802008020080203004008020080205004008020080a0100201003e2816008020080202802008a))) else (if i<67 then (if i<66 then 0x21820822820820a218408a20208240208408408208209a082204082102102103586082508182082202082682582082086 else 0x3448218208808208208608228208208c0820820b218408208e082086082602182088082082103c0a08210288a086082286) else (if i<68 then 0x820080808080808c0a010081008087008380828080808080820080808080808a82008080868080850181008300808080808080808080e0040080808081808088 else (if i<69 then 0x8020200804021e0080402010080402030080412020080c020101804020a02008020101004040100c4c0c01008040201030040201008042e0400808020f0280406010080410010089 else 0x23020820820940821021021020e458209008208218409a096082102102204082082b82082082088084088084090284086))))
private def sizep70_81 (i : Nat) : Nat := (if i<75 then (if i<72 then (if i<71 then 0x1208208208608342640208220208220608230208210208248408228208208240208208210309240208408408260a202086 else 0x80808080838080808080808d0380828080808080828100808086038082808080808080808085820080808180808080808080d88a808084008300808080808088) else (if i<73 then 0x80808080808800808080808081808082808080808080808080920080808080808300808080808380808200808087830180808080820080808080808080f30308 else (if i<74 then 0xa08208290c10218208218208230208208208209a08208208808408608379208230208208290248818208808208e082086 else 0x80808080dc8e808082808080808602008080838080808080808084008080808080808d0200808080808400808280808080808080840080808080808095038088))) else (if i<78 then (if i<76 then 0x2021284210842161841184210842192822098210842108421086e8084240842a090410902108421085 else (if i<77 then 0x14020100804180102804060100814020100804020105804020100810020100804020100804160100804020101804020100c4810010080402010080414010080402010080402011509 else 0x102040830204381020408102482810204089020c0810804081020408102040c80c040810204803020418102040810c0408102051890204087)) else (if i<79 then 0xc0e08084020408102040810204081481408102048870404201020408102180810204081020408902040810204081ee1808102040920804087 else (if i<80 then 0x208208250208208208208358e082082082082082082e9a08208208e0820820820820820940820820820820f6282082086 else 0x5090012001000800400200100080040020290038004002001000800400200100080040020010008004002019003800400200100080040020010008d))))
private def sizep60_81 (i : Nat) : Nat := if i<70 then sizep60_70 i else sizep70_81 i
private def sizep40_81 (i : Nat) : Nat := if i<60 then sizep40_60 i else sizep60_81 i
private def sizep0_81 (i : Nat) : Nat := if i<40 then sizep0_40 i else sizep40_81 i
private def size (i : Nat) : Nat := pageRead sizep0_81 i
private def operationp0_10 (i : Nat) : Nat := (if i<5 then (if i<2 then (if i<1 then 0x341774858eea46018b006b1aa9183bb1bb9a8a02e7061b217362a9805a8018b03bb1839aaa172f80b83b2cd189d0ee26060805200dcc04002906d839ac81858402601270052005ee017b8002f020220dab0e0222fca000bc90008c6a80800839280c4803aa0302c000bc100894018012718fb80dab039280ea80c0b0002f18fb885a9269208d07000bc0dab276a8a4e912 else 0x28ba8002f00738080da7520002f00738100d860369b29020029d48000bc01ce1218a805ecc15201ac08032985dc0162018b006b00eec0802e5061ac172016a0062c0eec281720ecb2e6266060805200dcc04002806d839ac71858402601270052005ee017b80d4c0c72c4184836ac2008800bc31aa039280c4803aa0002f000bc01ce1818ab85ee0153f288806b0280c92) else (if i<3 then 0x4223a7730005ea3ae4611800bc039c306280d6060327019018b00d603bb010178c23008314018005e01ce20315c0360358200cac065a032031601ac07760602e5017724a00c58402edf068c2308005ca28e5d49bad3051800bc2019a00bc0c628aad4a14002f0017800bce015a20b001780738901540008017a89b8005e018b03c71c122101582ab11 else (if i<4 then 0x6032200c800bc01481a9988c431c3a03f28000bc280cc002e8c230049c010619c30002f2679c018b3202a97ab000bc01ce2802a9800a788c002f0073899e71c92838eb2109c8726000bc986e2481c99e7060029c060802a6a460041850061a4ac9d8a000bc01ce2790c002f007380ba72579c724a1c9a8002f00738100d8603699c706002016a2671c6a46020028c2312 else 0x5e007398cbdcc8088a00c000bc00e713054c60c3200222803070088005e007380c06c280d9d0a91952408005a0008cc1008022c403c7c0d0a00c0f32400178200c918860049c3c004698c0005e0062c4f318002f0039c02c9c3a358002f1329028c9c5253898ce12e5c1f7a04de60002f003162310c0017801ce060c5006b00c064200c80316006b0077608c430b001000bc00e7001ac13))) else (if i<7 then (if i<6 then 0x4380887809540008002f001ce0080d8018b29009bf808873c8074290002f0002f4e85dbe808891ab09f690002f001ce3a008895090002f001ce380088002f001ce4805db60088002f001ce4605d8700ab3808860008002f07eee096a90002f0018b0078e16048ac8618180a97009ad808838eb080ca0a0c7073e80002f001ce470608002f001ce45860885a90002f001ce0080d897ee4200785006077e80784914 else 0xb85e8f00d9180d801ac0280c8c05d8c80c8f00c8018b001ac0a80c8d00c80eec090768b8768200b858618a00b8016a0018b006ee080368780b80ecb068758300a8014800dcc0080080e6b0380985067082ec0a22b0002f08d2804e63000c40804e0002f050a7026840002f0180ca080bcd0098380c0808b0a1aa0002f0002f668088002f0002f1c00ae480887e8b095c70002f001ce1880a8002f001ce1700a94) else (if i<8 then 0x2042c990a2811c3fc9000bc01ce020369a28000bc01ce06036200d880369969020029a281429c002f007384862a017b3054806b0200ca617700588062c01ac03bb0200b94186b05c805a8018b03bb0a05c83b2cb989981820148037301000a01b60e6b1c61610098049c0148017b805ee0353031cb106120dab08022002f0c6a80e4a031200ea8000bc002f00738686292 else (if i<9 then 0x18314e0360358100c80c5806b01dd84e630062000bc039c5062cc06c06b06019480ca80658032d019018b00d603bb02017200bc4122508ce55401274dc69398ca0ce00c428539429ca14e866a2d22000bc2019c80bc056263ad4994002f2853800bc005e002f4405400bd43d6002f00e71602aa14e48008017a5f38005e018b03c7241222015804e11 else 0x93835301d504e632833800bc039c480d80178e0020358280cb006400bc200148009fe48062c0358078e3f040062c03580eec44220ff24e95694431fe48ff240290002f318580310a14e00c448c410e20005e280c80939398ca0ce864a337626dac005e9c47001780738024e002f00e722f8ce74e01270017a6139258e9c470093a1d1c005e01ce11))))
private def operationp10_20 (i : Nat) : Nat := (if i<15 then (if i<12 then (if i<11 then 0x1ca14fa829f5073450450a000bc0c065180add0130e7b040758002f710112819c00178002f6d0111419c3c148002f0005e0073800c5a0809cd0111398c0017801ce3c01390022001787f2e0005e2709c4b648002f0cc5280002c804df00889cc61419c1e750002f0005e1419c183687e490005e000bc00e70180d803581e4302731870008005e007380c06c280d8701b1e230500689ce413 else 0x52250000bc0039c050628382f41e0361101b001ac0100676a58a0a0190018b000d6003bb0020170016a000c5803bb001d96cd05a822328060020a61400106000938036ac0a6540002f000e701618a1501b0c80d86806c3c036003580200c8200641c03200316001ac0077600602e090170a00b8201300c0020f39a05a6503b260249140a5d40446501000414c280024e0672c029950236ac001ca04e8300083014da809d06000c415) else (if i<13 then 0x620003940005e057250001790817e0005e001ce0243141e17a1001b0900d800d6006032842d50018b000d6003bb0040170380b82405c005a80031600eec007658e017e0024e3785f8298500389c0a988082cd7e8c34000bdcb0b50446502a828000bc01019086ac04ef58000bc0005e0988e04ad301dd180024e0002f000e700c18a003580180cf28b140062c0035800eec6d42d4253ac0ae4a0002f032f3824730147960926b15 else (if i<14 then 0x5d39639ca5d49607001780738301b280da006e081c4001a08400b51f134804c0800a23280394a7d47bcd2ec3a26312dd6a4250017807387001002f00c5a1214e896748b2741a372d330c002f00e700310005e01ce0c06d119410014a440062000bc039c4862b006da036e01b01ac0c064c032031601ac07760202ee89601ac3a45804189d06100091 else 0xd005c0049c0005e0280c8c005c111940024e0002f021060000bc003160002f0a4054111940a61407eab000178007381354a0002f000e703e02a0005e001ce00c06c3602a8484904a440600041a0940005e9312c800178007381044e052ea0001781ffb80005e0968604113808002106cc0a0a40200541fd3813988044650080040049c0948800106022f58224a80005e001ce000728262b80d08a093ad000178003100005e001ce15))) else (if i<17 then (if i<16 then 0x291ac097870231940002f3030360002f000738040628140360580d8006b00180c8080320018b0006b000eec010118818468112148284580041800e870000bc001ce0180360800d822036001ac0080320400c94a13e0566b019db80002f01db1004046015a2c0678e0237b007a24011214056cb023830056eb0238b009927000394083e600201601c4800fb3407ecc0000bc0002f07c02e044650129100780081b1100002f0180334e9438000bc0480c96 else 0xbc001ce0d601abe0058000bc001ce01218a05bfb814036001ac0080327c1dc9ee13e0018b0006b000eec0c23c6009e480039404ea30004182e0058153940870c3b660ec0c528000bc0018b00049c2a0058233180002f6250320002f0007380406281c036001ac0080320580c9b613e0018b0006b000eec00402e220528159ac040460101180180081bd8c500c5826820018008760160520401539408cc6019421b6c0c819420091ed028fb00928c16) else (if i<18 then 0x4526825c300005e03000800178080320f1580002f027518239300005e09ae5000178007380005e0012746c22c129912e00b090e704d628000bc0039c85805800178007380301b001ac03c76013a8cf600b7a805800178007380601b0400d800d60020320f15804485025320040031408904ea33a002e2810ae600b05aa80437602892c0900109a85000178000bc0039c0002f000c58112147700b08a0b051630000bc0039c04ea315 else (if i<19 then 0x40331485681be8c09a690162300002f0007380180d8120360705080f0200586c02500c07d6700052000dcc1a811a044a500a01e6b04581f510010079b601a01a490000bc0580c8000bc0566b0101180002f01a0320012709e002738458129900002f011ab0089eb0000bc0002f18c01a0002f000738068654884aa0002f00073800b27015c1c00148013a8c0002f0200b80002f0256180018b001e380014822c11b3305a815a2c000e522810a05ce816 else 0x1602603c2801f61c0966401db94960078255182800880602627008a4e01e0192a0000bc0476d0000bc0588c08202205c690239b40002f0d801e0002f018022488078244200002f0007380002f00073831007aec01a0002f0007383905080049c428458b601eb7806816b240002f0060320012701623008aec0000bc919818000bd058068000bc001ce04a142001ac1facfe110079f601a052250000bd188568232991b4178000bc001ce46256e001ac16))))
private def operationp0_20 (i : Nat) : Nat := if i<10 then operationp0_10 i else operationp10_20 i
private def operationp20_30 (i : Nat) : Nat := (if i<25 then (if i<22 then (if i<21 then 0x39c12c0225bc03c057a800005e30618602c1480592a00005e000738000178001ce19e2f712002203c3480592a00005e000738000178001ce1740c30000bc000e706c0549700c30fc02202862005105010b100000bc000e72140528f70110000bc000e721205285f01321e0220428380002f00039c83c14a03b72838a9580005e0007380409420c0529073a10340264c14ac0002f00039c00603602c06c5c0548074d201000203ed400596d00039c01dc181640440956717 else 0xea240e00a83602ad7008d800160002f0007380b05ecac70e0a00a99a0275c8058000bc05b2e00e2a8081480000bc08c030000bc0018b001e39991568d6122c4061d361720200a97a026cb008d500160184b0171280002f000738f980782411c056080160a40002f0007380002f000738fa17a8284200002f000738f40608000bc001ce3ca1820002f0007380080d81fc3865008bbc01e05aea0000bc0002f000738ca16c81eb1c0a1883141820002f16) else (if i<23 then 0x31640817245404cf7008b0000b0156200001791685d9ea0110199ac046b480908b00005e6a4016000178001ce2f400b8590ee03a9480002f00005e00073876c04576805813f14a3738e000178001ce2180bb3a8022b9802c0002f00039c07817a8482ec1d00a9cd0115be016028728083c900005e008002000178001ce2d800b0215a0032e380002f00039c66814e6fc0456880580005e000738b3824d970539b9011596016000178001ce00401b04017ab1824d9305397 else (if i<24 then 0xf4060000bc000e700080d80b0d800f0200203300080080f4068c000a0048080002f00601912002e3f405511009b3400d8b001600c1600002f000316518172000179490088860154f602202d8580002f00039c64e12651830d9280580ef8e06243204fa41e84e280005e0007389382e43b00ab1c00b0000bc000e703905eb180930e002a80c0458a80580afd20000bc858045b600580f25401652c000179d400580005e000738c2824d8480580005e00073800806d8284997 else 0x8005f6a078507d870c04c028c1c0c07443041864a8005e002f00e7020368a100808be8187f24005e180c8093962308cd8002f001793d180c10002f00e7006b0380c012700178073803584f4600938688c3254002f00a41cebeb8d28e6d001786022005e01ce0093800bc039c080d9e04161b002900dcc2c46064a8005e406600a4000bc039c580f91))) else (if i<27 then (if i<26 then 0x5180381800e88060630481400612c0005e001ce04e8300612c0b5d40002f4b50c4000bc0039c0080d82dd702221c08a501e80980e4581bf0c0bb540002f0228400688c0309605c4a000178007380005e001ce00406c1fc380b5d40002f4550c4800020005e001ce00806c08036074d20100083ed400f0a00fb0e1b00980c258000bc0039c0080d800b501fc380b5d40002f4050c41c0020005e001ce00c06c0a0360701b03a6915 else 0x4380a8182c05c2b0912a67c7b870c30074409b060002f138208002f0002f03a8907dc8097631980a8002f05b0b071236424b87ce301c8b0002f001ce0100d9485e85b4e1380a9300080744060430002f09d2608fe80002f0002f0002f022c805f070002f0a38309763000a30002f038aa0080089763000a301a230002f0002f010008018b0078e118489100a8002f038aa0180087e290018b0078e020488180a94) else (if i<28 then 0x126480071200001780100c8110170108300431580a1ca00005e0000bc03005407eab1796ab01000200017806d2a00100102089c0505200100a80a5d40117ac0449500002f00039c00880c000620017a7000a540000bc000e700100d80301b02081c0504200016a00f89a014ba8011018000c400005e00073801806c0500d80b01b0006b000c0640500c8003160006b002809c0200b80a5d400880c009438000c400254e00028c00963a048028012020000bc00c0642180b97 else (if i<29 then 0x38819de9c005e01ce0406dfc38af50002f00e7181860146002f00e706036501b280d9d348400230013c28005181a9438901acd00179da8c70c8002f14064e190a5d400a309638712039585dcb3913800bd100801271101800bc039c09a318c1800bc82940800c4021da8c024e22031374000bc101941ac42e5800bd4606932400179b3281001a30311 else 0x30580170ac0001785c82080005e028d8c04b218270908b40410060b002e1580002f012c8615e082000178001ce0450bb088022000620051ca00005e00e2a80040040964303d01107824228810402ec454c18713e00200c16005c2b0122542e51ee0001780002f00005e02a02a25810405b0b17c49701562024926c0002f00039c0501760300541309080a0010000bc02d9700002f000316001e380102440180a81d12110608200352802ec45441870fe00200c25805c4a17))))
private def operationp30_40 (i : Nat) : Nat := (if i<35 then (if i<32 then (if i<31 then 0x620820060801759c0192a0000bc001ce00203601e0500890c071e3005f1c0002f0007380180d8006b0019fb807e10008008162b00192a01c60c0002f0007380100d80049c01f8400200207b8d0148940002f1bc0020002f000738001ac00e48c039030000bc001ce0080360280d8070180100080049c005ee007e100080080890c33002f8200a009010000bc0180c88c02e30009801a9401cac02450c06c640158a00002f0007382c008809ba0060e716 else 0x162405cc802431d66c538000bc001ce00403605a0e00789405a2400bc21da8f48160020002f0007380180d8005202d04680049c001480061160104ae8200a0090100182005d4700612c90a3f8000bc001ce0020360152a007e100272b00b7140184b0000bc001ce0040362505f8054a82402080612c050c40144140002f0007380150a0054a8200208000bc001ce01663401e05076082050008000bc001ce00603601c0600200201e0500200201f8416) else (if i<33 then 0x1ea140162b0aa93a0002f00073805b8e02e002005890172a0090a75131ce0002f0058ac2504d80bc21f40f480b314b58f6ad40020002f016d3805b8e082136200058000bc0014807a11a1e04d8760160184b0016240710300bc21ee0f481c40c08000866dbe0002f0007380104d85e12a071a3027a11d4cde805da005a8774e84a0002f0007381322584a12a050c4018894005890000bc001ce000520059ed0016240e0008000bc001ce00240e01e2516 else (if i<34 then 0x28a8a098ae80dab00899982149c011850033a800d660241b00002f00ce2001185003794032e701a528029b580bfa8019ac80cb9c030090000800090101800a098029b400ad2002ce200a0090102400a0d8029b000ad1002ce400a009010000bc0300987200a39802a2800aed802dea00a009010000bc0280c8d6146350068000bc001ce0014a8001ac00a1463204d91a00b09002eaa00a009010060b005b0b33092e0058900bc21fb0f48140900002f16 else 0x1001036ac20044002f1f04f3c003387941000920d903928062424818840112c53e5404401060024e015b80403c0dab401e57e06206959e8ff810010362805d39c87d875750c172d87f5a81a832990401e0413c00820091c5e20a08c286800ac15d04614168514990880010b4289951528ae857d204614080050991853cc0e3342ef5838cd1c54717928390405ea90b20e2e64a08c283e0a13))) else (if i<37 then (if i<36 then 0x80780dab490f2c881880d2b478ff80d8a00ba74607d8a128450fec481aac193ab88b8002f42801801ac0300c9105d9b058a796fa700c8018b001ac2596fa500cbd0138380b888619205c9d857a2168a180b8016a0018b388138f85c9f1689e80bb68148b0609685b9c95f9c00a801480002f038098018b02809991689880b848008002f0018b169689600b82800810098012700148005ee005ee00d4c2a8f394 else 0x6a001878cc693f286fe608ba167b0e84fe6001270002f65801801ac0280c8d05d95858cb19d8018b001ac4999de10138300b870618e05c98057c69a18016a0018b5d0138c05cc41a1db814880609285bc21a88014800dcc018008a86dbfbd280e6b09185be3d1810098012700148005ee005ee00d4c528f38080080dab038088002f4008bcf8f2810008806c80e4a00c484d01881808bc1ba80106001270056e14) else (if i<38 then 0x1460808002022ca033e90004100cfa40e0140372d00675006f880005e0180c84405c4602a075980816b4123ac000bc0005e0580ac011f4100020005e0002f0080040062c00f1c080488040540f12c104d47ac54800179e60061301c0002f3c10ac160020005e7680183344804002ea6d7068a83a1a3c0602609fcc08ce701f1501aa34126ce0002f027f30000bc0dfcc04fe6041c4827fb40005e00808800179ae006d661d0002f15 else (if i<39 then 0xc0042a00200316001ac1140969e04e090170980b85c05c000bd4a0030300083800424002002d40018b51009c01bb9420f5a081480017a7e0060158405149033252685da0764400106028b480041801a5604b06008b280f7a80005e98801800d6008032100190c80c800c58006b12a0270200b84405c2602e002d40018b49009c1e02f220290180a8240541e02a09dca03000828a4821a300ec588cbd68340040ec88020010516915 else 0x205581928809dca04000832510145258e1e541000806d58145258a1e503b22031b680020900117044ea044348000bd8200301165008c28193080005ebe801800d61fa22e0005ebc801827728045940555205ee6044a58000bd7200303b22008b28285340005eb6801800d600403200316001ac5a009c0602e080170016a000c5ac604f620290080a81d9101cc28022ca00082008c28046140005eac801800d600c032180190002f15))))
private def operationp20_40 (i : Nat) : Nat := if i<30 then operationp20_30 i else operationp30_40 i
private def operationp0_40 (i : Nat) : Nat := if i<20 then operationp0_20 i else operationp20_40 i
private def operationp40_50 (i : Nat) : Nat := (if i<45 then (if i<42 then (if i<41 then 0x17ba6006109cee8c4d80017b9e006020010016a03e168000bc241cb04f052f40041efb5c61b10f80080017b86006003580200c8240642003200316001ac6f009c0a02e080170680b80017812b1809e0a07859a7422d5000207684060010161500d3280d2da011650004100d3280230a018218197380ad280454e03d8c691244160020bd8c01a6b680874000bc0d9121400081805413b94022ca028c100017b2e006002d4ca81495 else 0xbd0980181032007cce00052000dcc00c40804f250cc18e7783c80a304032a7007ea003ead40c9a6040008000bc1180b8000bc0200c84002e03b42004594041ec02182cfdc778000bc0002f0000bc0c00a813c14faa448280020002f3e400605fe102002a08b21013c140538a00a3040002f01ff386f36780062c6e0128341220280a81feb807c6e00a30404b0601172c0890a027a940002f3b800600c270002080002f3b00060002f0193881eb3d96) else (if i<43 then 0x1dd98258008103a02a03eca08b2548008069ac0016a1b016e059ad01d6080280081e0261f80780a3040002f004594040e800459407386027c9d1f8b2812c180330820e0020116547065201c6a011d34068870000bc028c10000bc001480045940002f46000604f2500049c05787015f200002f454006028c1022d840002f44c006001ac0fe1823f2758000bd108018006b00280c80d494040c8010320009e201d58804ae600200207542013c94058cc16 else (if i<44 then 0x1722d49b0c823f1948c788000bc1e80a8000bcc141187402a8b007d144b6055c851091a778008000bd428019481761880a8f40226d8078002080526701962d3eb5ccf891e08b410000bd3c8019e61620002f1a001e0008202c0020002f4e4006075c2016db80018b03802a328088000bc0002f0020020018b2ba04a0a8489601720980a8b80225e8078002080338800379402eae0000bd2e80180062c2f061990172009824ac57203da90080032aa5e96 else 0x1002e471a18005a80018b5a004f67814818a0401de50004184308ba4809e014a1001f0c01029b7809e007c358850a01029b7809e007c35804a3b6b4eb8e09e007c36d442eeb827b5e042007c30061b55b9448161280794b354dde08b01027b1429cef8000bc0d00c94c0268380882eeba052a85549aa0002f09802e3700aa0002200082138086070008000bc2280b8ce02a4b8098000bc0400c88002e3100a92402679808800208478218020860198c16))) else (if i<47 then (if i<46 then 0x779400082006e0801da10013ac011210000bc2a01280f72402000804f2405bce00512401bc20118300002f00062c0062700813180925812002066a60115ac0002f00062c5b1a180602a01de516622e0232b017d280002f5e8006062810000bd7880180df980628100d004018060000bd758018006b00080c80062c0f001dcc04e0180b93e6860016a00062d70813dc0052034010150284c08b8000bd6d8018006b00080c80062c07001dac04e0200b96 else 0x181e295a8e815e1c0002f6a00060002f0000bc000e500a504032a708609ea0827801f0c0002f0060320008221222e0062700813001b82005f98004eb0060180198c01722c0002f0e27b6034010013ac01b820076840002f0f604b99a3380ed880008200663005c8b0000bc321ed8013ac0002f654006011850035980002f0da04a03dc9016db801de5004f24011850051240198c01722c08fc60000bc291ed80d0040002f630006075c200f724075a216) else (if i<48 then 0x6001f2f08b8160020002f720006062c1018b852c08b85001f2b08b82209e64077a5409e007c30014a80198c708bee0002f0a45e20e94f8000bdbf8018063a00198c00df180b94f82c08601ba20077040052a0000bdba8018000bdb98018063a0009528014a80002f6dc00602de72824120002f6d4006018e8018a84068279521de96027801f0c0002f01002a0c94f8061b400608001821ae8328056a8000820018200002f02009e01c6a011d340002f16 else (if i<49 then 0xe209e46027a141de8c827801f0c0002f0105a20380a8d00220502788809e43027a061de99027801f0c0002f07a57e1e0098f475201b82007684004eb005ca9de93d8000bddd80182657fdc8408000bddb801816db80715f8013ac170008000bdd88018d069e258078013ac054481020020002f754006062c1004614004eb005ca9d293d815499d1a628000bdd0801cd622e0002f73c006062e14ce22fcd84080b39dcc91c8000bdcb80189c17203d2516 else 0x1d0db07605a00c04c0d00980024e000520002f701a816801a988163ce00400400dab03000300bf280001781082980d00103e00202cbee008f2828031044bca08436412818bfc03102e54200c0440a80881305300a384044004000a300205303607e000518060298183570080a601814c0a81f80014600479800051802029808a9001e0e2ed81fc0120600641c7c668e028d1c0012700803100e5f2000178069ae00641c001238008535ec8a6800040001f0c01c13c0802797))))
private def operationp50_60 (i : Nat) : Nat := (if i<55 then (if i<52 then (if i<51 then 0x3168a604e04c2e40778701b01789e05202c30400148001b980e605a00c36c3881680201300049c000a40005ee06c02d00353110879c00dab06800300bf28000178328af8070018763ca1880c61c81880332b0040220046240008200a10e02352002843808d4800a10e85e0a600017a1680185400300062c14800e148138070170201860742e42016982d01707c02e000b500018b4200270301720e4b4c1300b8370178360520383041100a8002900037300f80b40286d97 else 0x400101b2a0014708000820096900000bc2d800c0800b80cd98026d2d22a8040002f0b094701602b219afc0400080005e15600604f8380a40100301514ecd6014708068eb013ad40000bd1e800c0008200005e8ee00604f7380016a013dce13605a01d7100008200005e8de00625800c0018b0940038d604e00c05c0280bc6861f00049c01d710060210051c201411c02843a308c480005e8be00621800c0018b0840038b604e01805c068618170b9044ad208405c0016a17) else (if i<53 then 0x3169a604e3e84066881480101500e50ca309a4051890076041e607a014708020008001461de672015648012060083141d629a00d1180002f0e800303a02e0b804c03c8c0105169771d2000178709e380005e1bee0a0540546e9e3cb447901d0212c9aa40002f4b00031ae0060300540e8088d43c70120020001786880180fedc94ef5e01005c0180a81401119678e01f2580840a0141ce021e8927814c0002f49c0030260b801470860a1480005e92e0060346480100097 else (if i<54 then 0x109940000bd44800c409f280014600481800017a8680181190c024b88028c4806d4a0051c20000bd41800c0016a00728600028c009030060c600005e9fe00649800c0018b1240039f604e00805c0016a0003169ee04f3d80a48e81e80014623607a000410000a300e5940138840001788a80180cb580266ac0524180002f11094900028c00017886801812692216a2e000518848cab861930000bd37800c8280180031620600736809c0280b8090171fe20203005c0016a17 else 0x55401daa635e0d400404de100005e00402a5d94e406cea01255a0000bc5c937c0002f5480032dea7201cb18000a300005ea860065a800c0018b168003a7e04e01405c0400b80d01703002e029d500018b0030170000bc045c080396300500100049c031a60acaa0d3043300978800c004034aa00de8200a38402000402b6a00014600028c008f30a6838c1507f0002080005180370d00565401f48d478074026c700005ea36006000c5a8c813807ad8024c080040540408b17))) else (if i<57 then (if i<56 then 0x139443770d60100543a0e680238c000208022c58088ea00005eb16006008f300120600c8c6b0ecfa00017ac28019ac7b9004cfa6a80b40542a00167d01e79c00017abe80181114e34605aea9e640016a0b602733e05a031c68011e600240c00020802f8380896c00005e025d3865a2540a28e010f840000bc00017ab480199000300062c63800eb281393611f0000bd58800cc480180031630e00757809c0080b80ea1617294e008f32acab18960010002080005180120617 else 0x4a195100028c7ea0e4011e600ae8e0000bd73800cfa80180005e3e600601cc1806d6c006650b8e7f2000178031ee002001000208002470520228066d0019d316f8074022c8007d1ab769ae0240040002f02a0170000bc77800c1380b9dc3e7004798020b50041cc00005e3aee120840540008217e11fb56926070004064435a86b30000bd69800c088c71cc41b39692603b41b7b35d80005eb3e00671800c093e11c441b004818000178e080181118e15039a6f9ffc0946617) else (if i<58 then 0x1e6353011420000b500098261005302402200051b06ae883b11d0000bd82800c041090020010940020228407400080701100978800c004011c62e061b00a3848981c401fc900005e4460060212680922800dad800e60d7d8fe4028e10210010119b00001790cb8380010438223e0324180002f5ec6ad088d5ab45ac40002f2100030201b8839ec407c8e000104bc63ae0940040002f5e000340e006000c5902801ddc02700a02e01c05c04f4600e6443ff42a01cc180632217 else (if i<59 then 0x27c5b901602e00017b288018120150a40260a809c0280080e01509c026234045388d3805d1c0002099180750b88f8087c600020885047c0002f00240c21402200e45805daa2645fb0000bd8e800cbbc2980238c4be43602ab38055a800b0120000bd8c800c028e100005ec5e0064642e4028e125421b022f0400017b148019130b900485a4452a40416a009b4201b9b404a6400002f24859b01d98c00017922acd80ecc64d29320040040002f6180030026080200070a82997 else 0x1a8c005d0b00002f01481395c0d3b4792680002f15a8018122088034621590d38022c8003e8d343a6b80002f15680180700b8041cc0085eb340c7980002f00b81380400ab3ea4980002f15180180962200a34300100a8ad0e680458b0088ea00002f33980180501380016a0d701394b8168001270ee829b360118d48119d0800c0880080074400002f14700181380b8538098a30089450cc80008203182280b822b2f00e91788f80002f32d80194100180018b140001b2b81380c04882c06198))))
private def operationp40_60 (i : Nat) : Nat := if i<50 then operationp40_50 i else operationp50_60 i
private def operationp60_70 (i : Nat) : Nat := (if i<65 then (if i<62 then (if i<61 then 0x2fc1a70000bdb4800c05bee00005e5ee49a0031380180600005e5e6006189045788d3af03bb7400c6016519768319de1b30000bcba800c2ca0880b7dc004fa4b98d6d728d3ae43bb7681f2b88004ce0298027420000bcb7800c0700b81a013001d11ac8a0c01a8c2d84cdd5e4ae02af4356a43850487e60db6054167548299eb05300ee2c032b5000744204053001d10b2920750829a0305358e8d6003a2391926e9c0534060a6003a200436800005e57e007a58e8c0436817 else 0x100100b9b400d0180002f338003012e30046c580002f000c10e160ca0203ff848f5800c100000bccb800c0234c00bed60000bc0001799480189837702805a0004137e83280005edf6006c8800c0018b320003dee04e00c05c050c788c62300049c228474599debe91cf0aa1e7bb814d8a80092f053001d1000017988801b1019961e77600d46005d0b000c4e10f1da038e300062700300c0000bc1d809d828d3bae06300b28cc0818cf80d980005e0de04e01ce180010617) else (if i<63 then 0x5eea6006000a41bc8d380005e007098014a85ba8d383a053e960a653414c0074400335a017a0c0001780234c00005e0000bc06805c0c9de800c1005a9a3cf8194a0b75800c10005f1c0026600002f360007001330015e38019c30036c4e66003cc8a540002f008017088542d5866400082001a0e0056a9ca80747588f800c1001110cd3920c01c8b0392150000bdc8800c5c8138122c268e0ca00e4580556720e6790000bdc6800c5881380734600400201b7680264217 else (if i<64 then 0x7940012562eeee80240074400005e0165a60ac04c22008bb40070100a60a014c518298d50f3f0e0a6eb800494829800e8800678c00dc13c08008009d600b39c52c8e40002f77c00322604e0313080b00880005eeee00622cbcc09008f742750013ace6820402ce739808127e47200017bb680190402701898401c044100248400531801e7d9814dc6800926053001d10002c4bb0835817053006a3002af4080a4380005e1e6822044a8401a8c00abd0014a1c00017baa80197 else 0x18806c10603a65809fac00e9d6027f300c46b40002f7cc0037e60060b400c038247c84a17de072013010000c40270830000bdf0800c00082005614f7e03bef81640002f7bc0037c600607400c0016a01b003f6e05203cb0c0700a80029002c05af680b4021538030130100b200416402901006e9c0000bc0005180603380b07f004b9c01f763d2a8cbcc145f4628a0004100356400875200d5900250400002000005e78600605805c280098ad0110099880145dc190bb97))) else (if i<67 then (if i<66 then 0x40a35b80002f40900183a0ad839a4a80002f21b0018380018012c7002c8b005f28008a2d00002f0012e70087e200002f402001a1580182289680002f400001a1380180260203004180290115283f8012e73fc8ea80780090b0e980002f3fa801a0e00180384400014820c816bf821d80260202884180290116503f8000823f500e8026e800002f207801a0701c8041ac0085cb00002f0228018012c704635e80002f2030018200018012c70060e701eaef80002f3ec0019ff80181c8019fe81c98 else 0x1cac005dcb23d30b80002f23c0e48590e480002f058001a3a0e48570e4a39129856129804dc105537885492780002f422001a358018528018520e480002f23380185080180e009a320e484f0e480202a00002f00306d00002f41b0fa80a00080002f419801a2d0018008f98012874178b484418880002f416001804b28007cae006c22002203003c6c00128741291680002f00008241100e80230900002f223801a232108026020000c400462c0089ab03e47a80002f0012c700002f00640418) else (if i<68 then 0x7b92980002f00f091a5c8e48798e481002cc4702c82982c8006a500058900002f25891a80274c075122893835801cac073929804dc1072b7880002f440001815883a530e48700e486f92480002f005c0e2508e486d8e4c3b82c86c80082a02c8006a500002f00180a86a0d5a4c1cf8006085551f986803280202a00470d00002f2488b380002f43380180002f0631b280002f2459cfc3102c86200083b82c8d3800c9d8008006a500002f24180181000a83800985d8d580008242b00e84c09698 else (if i<69 then 0x53ca005e240053ca09a001a7c03189903180002f466801a7a00189700180d0018078318028318008318014092768a3c620a38000a300142946089980142945f8998071a680142900600188f1a68000820000a300144945b897801449000cac00144900368c4591b1a6c80e8000200006a500602c81d02cc5602c88700082702c8006a500502c80e02cc5302c88400082802c8006a500002f26480180002f03782880052a001cac00002f00002f261309a608e4806000801cac00002f25e92998 else 0x3237180002f489001a9c8018011fa8079660079863758f880002f485801a990188022230008008014092970a38000a3001429002d8c001806004b6b48021380480080002f47e80182601a825a5a8000a30053ca0000820000a3004f6a47ab5080002f4798018aa81a8026220008008029210010008000820000a3000ccc0a680ea888e88a58e880002f473001a868018a38018198018050e88028e88026220018008000c40000e500534a46daa48029210010008000820000a300048e46a88298))))
private def operationp70_81 (i : Nat) : Nat := (if i<75 then (if i<72 then (if i<71 then 0x2f0db0018510018508188d990184f9018000820d800eaba00e80232b005f4a0081e54a449d803000ab745580002f4a20018000c400292100832400002f49f80180292100002f49e0018cf0188000c40029210cd9f7c9b909809800803fe400002f2adb73aad35780002f49800183f8018c8818802e4d18990780002f49500183c8018c581883b9188000c40029211fd83780270a00610900002f490001807b4d0000c4007b6d0000a30000c400c47c804004006e4c00002f29f3718bc37198 else 0x10893c805831add0318fa031818031800627105885b0a11b80f87bad98318f683181f03180052a00174900c0318006275a2a3db06081ad5031830031ad403a802a43000627032831ad203183110580062700204c2d010980002f0ea9bc8ec101862101861803b01081801831acc0318318318012610006275d034dac98318348318006275ce1078388318e4815ac681583101593c000b0d00080062700204c4af92580980080440311ba4280002f4ad0018de0018540018538188dc90188812198) else (if i<73 then 0x1f27b80780481e003ce88f79198f788f8f780002f4e6801afa00191700181a0b58028f78008f780264200100081784180294101680391282dac7b2887483f814803cdf032af283290f83288583280002f4dc801af000190d00181000180783280383280154a2ed0a5cd88a580d1ae87f8a580c0a580156a107801cd589a8000c40099af87c1af80881e8000a30000c400294107982d90298a80581ecd001e80158a1008019001a087609880281fae101fccc81f86f83f80080380002000062718 else (if i<74 then 0x2f50980183e13881247f835004803d45006ead00002f31a37480002f3193749363748391088083445fbc3a814c22d0221780002f501001932001835001800a1780158a03390892f908b1190880002f4fc80192d8018308018a313882f93880156a12b00180360702db1c802e2d09fa71928a718017c7004bac4f5a3b80380080002f12580189b818924a5c89aa5c82725c804f8b4f137080642400938d00002f0243d482380380002f4ed8018223d482180380002f4eb80191c818892a7b98 else 0x730008ef800984800b76800d6980080060800206d52694080d80080002f339001956001b3810285890280442300002f336001b3581f85600380002f334001951001b331029501028531028528038c514080002f33000194d001b2f10294c1028c210284e90284e00380234c00002f14900194891984b919d1612380a000803d05328b76d1424580002f5130019440018470018468038461238b892394192380002f32300194000184300193f1198b511984191984100380272b00612a03fafc98))) else (if i<78 then (if i<76 then 0x172a56ea6187e13d80002f54800187c8b780880787b806b5a04097704087a0408029c300616d00060803c83280002f173b0ab55b0a876040972032d4011d80fa3683791d80060800206d35192380442301a26780002f34f90296c90286f8068e200496b003b6588480a87ed38032b4b83296883286b8008390328011a100464c534a60e2bb6c80280080060853283296383283d032804bcb55593e80716400060803f03282b34f800608628120d2d0328408328d401795d017d2b01783401798 else (if i<77 then 0x2f37d8018150018148b691025f804fac5673818063c556635a80002f56500189980480002f00f80180f0b680e8058f5004d6190690910680002f560001b7380180b00180a8b6802263009805809042d5c8d4808005890804d5b03598c03590203580002f559001b6c80188d00180380180083580164b55609b88a9b080100588980480002000060818b14b808032d52032b658329828328f8832829032800608187086b6e13b81907ed4d832b6103297e0328f40328808008328328004eb18 else 0xbf007b9d8439ba84383484380002f58780183300180002f39a0019b70018310018b980792c0059b500480114100002f396001929a3882d0068b5805804c8c57fb8080714457eb6e80bb6e8005891ae93fd7c835818035923819d7b01980e0198448009338009c7800d8a00080058900002f38b0018ab80182200191d91a8aa00480274c00002f0a893981f00580002f57200181d80581d1229a2122c3691f80002f3830018a380181a0018a2939819005801768004c0d56ba65803800816a6598)) else (if i<79 then 0x1121004cad00002f01900180052a5a783abbb03a80a03a8e281bbb981bda501b80601b8210008df800951800bdf000dac80080052a00002f0d580184c00184b806947003801749004fcd00002f00d80180002f04800180c0018d0005d9a91ebae11e8d711e80002f5988018440018080018430068cb805d9603aba983a93d03a8d783a80002f59380193b0018c780183e00180200183d0068c580593800380002000002f3a28018c30019358069be805ba08048004cc00002f1bc80183680198 else (if i<80 then 0x1fb8439718438fe04387484384184380002f3db0019f800196e0018fa8018710018350018018019f5004bd700380002000110107781d8f601d9f201dbd401ddbf81d80401d8148008738008f60009fb000bd9800dc28008004eb00172a5ba93dbce13d9eb13d8ee13d87013d80002f5b780195f0018628018268018088019e6803db4840bc80409e50408e804087404080002f5b18019e28019588018e500185b80181f8018018019560049df00380002000002f1540018578019530069dc00598 else 0x2000002f3ef001a0c00198200190e80188500182b80181580180080180002000002f3ea001a0700190a001880801811801be780481100084680088280090700097c800a08000be8000dd30008004cc00002f1ff80197580187900183d0019fd804bdf803dcb043bde84398))))
private def operationp60_81 (i : Nat) : Nat := if i<70 then operationp60_70 i else operationp70_81 i
private def operationp40_81 (i : Nat) : Nat := if i<60 then operationp40_60 i else operationp60_81 i
private def operationp0_81 (i : Nat) : Nat := if i<40 then operationp0_40 i else operationp40_81 i
private def operation (i : Nat) : Nat := pageRead operationp0_81 i
private def rawp0_10 (i : Nat) : Nat := (if i<5 then (if i<2 then (if i<1 then 0x458000f5c4e19805c41800bfc3602705c2f7e005c2bc00abc20c00bfc16004bac1600175c15bf005c15600a7c10600bfc0b004dac0a700a3c051809fc04180bfc020c0bfc01f7e05c016053ac0136097c01060bfc00dbf05c0097093c00830bfc004988fc00418bfc0020cbfc000e2cdc0005bf5a007e05da003f04da000fc5a9458000f923c001391b830009126001790cc18009097001b905e0c00904d801f902b06009027c02390138300900a702b9005582f9002bc339001b0609000b8309000b73b8870000b82bf0005822fc0058217e005820bf0058202fc0582017e058200bf0582005f8582002fc5820017e582000bf58100045a804000bf80040005a0 else 0x40ac01817c0ac001a7c06c2fc1fc04e00c17c04e001a3c013bf0bbc006c0197c0061f02bc002e019395797e0059558bf00594f817e0594d80bf0591462fc05913e17e05912602fc5911e017e5911600bf590a32fc05909f17e05909b0bf05908b00bf5904f97e05904d8bf05904580bf59008b0bf59004797e590022cbf589f80b705896e7600589560bc05894e05605893e0118588b73b00588af0cc0588ab05e0588a702b05889f008c5887e0af05885786605885582f05885381585884d801f58816e76058815e1985881560bc5880bf045a880b73b05880af0cc5880a702b58805f845a8805786658805582f58802fc45a8802dcec585582f0058506000bf84f80460584d801f0584b800d8584b7000b38498005c58478002658459800afa4) else (if i<3 then 0x40069f02ff001827cbfc0035182ff000c518bfc001ebb22f0006a70bfc000d562ff0001abcbfacc002f2feab00270bfa9c01182fe8d849801fa27026c0ae899160017a17e00c05e85f800623a1722c006e84d0e0017a0d916007e82fc0c00ba0bf01803e82fc03013a0bf00605e82fc0061fa0bf000c8e82e87001ba09c24c0ae8260c00bfa08c47809e81b43801fa05f81802e817e0300fa05f80604e817e0061ba05f800c7e8170600bfa0561260be81388f02ba04645809e809c8b02ba02343809e805f8180ba017e0303e805f80613a017e00c5e80460c0bfa00fcd825e803f06c8ba00bf0302e802fc060fa00bf00c4e8027060bfa005f8182e8017e030fa00560c2fe800bc18bfa0019832fe4ec00182791b800608e46e000c2790f815830243bf000bb90cc00308e41e17e013a6 else (if i<4 then 0x425c5982bf0970af0abc25c0982ff09303c0bfc20c07e28f05e0830abc1780709b705e00728dc1564e027f055849817c15604e23f055809f23c1365b82cf04d8b30afc136053a8f04181f8a7c10603f28f041807e9fc0c01162ff030022cbfc0ac20c29f02b0418a7c0ac0389b7029c8c09bc0a709305f027cb70b3c09f1662bf026c05cbfc0970262ff024c0f0bfc08b0702ff020c0fca7c08301fa8f01a3c00bfc0608f02ff0180478bfc06008f2ff018011ebfc05191603f0138830a3c04e10628f013820ca3c04d80baff01305588fc04b8132ff0126078bfc0458382ff00d2600bfc0304982ff00c024cbfc030049aff0097026bfc024c0f2ff008c20c9fc02301c977008b070bfc020d560bf008307eabc01e0ab0b7004d8b88fc013623c4f004981ebfc01160e2ff0022c1cbfa6 else 0x4ec01062df2dccc00adcb733002af2dc04f823cb700a309f2dc01988fcab00272ff29c0118bfca3007c2ff26c05c0bfc9702602ff23c05189fc8b07002ff20cfc00b7c8301f828f20c03f09fc83003f25f20c007e93c6e20c02cf1b86c2705c6e10602cf1b8362b05c6e08302cf1b81c024dc6e058136b1b80e025dc6e020c2cf1b807026dc6e01062cf1b8020cb3c6e0070a371b800e29dc6e001cab71665e00a7c59916003f16604d81fc59809f08f156004ebfc5380232ff14600f8bfc4d80b82ff13004d88fc4b81302ff1260780bfc4583802ff10607e0a7c4180fc28f10601f89fc41801fa5f0cc4180afc3308302bf0cc1f5e05c3303809370cc07025dc3301062bf0cc020cafc330038a370af2b00a3c2bc8b003f0af026c1fc2bc02b22f0a70046bfc28c01f2ff09b0170bfa6))) else (if i<7 then (if i<6 then 0x44d82e0bf5c26c170bf5c1f5797e05c04f84dbf5abf118bc05abf0f85605abf0098bc5abf0078565aa701060bfa9b009f04da9710600bfa7e478024da7e24c025da3f24c04baa3f04f851aa3f028c53aa2fc04988fa2ac0830bfa28c20c0bfa275f85605a1f813e28da1f17e1185a17e097093a17e04988fa176005bf5a15e0418bfa14e1060bfa13e4180bfa0fc25c26da0f8bf08c5a0bf136097a0bf078365a0bf04988fa0bb005bf5a0b3020cbfa0ab0af04da09d7e1585a07e4984baa07e47824da07e24c25da07e12e26da056fc5d85a03f24c4baa03f23c24da02fd36097a02fc4988fa02ac830bfa017e97093a017e4988fa017605bf5a015e418bfa00bf4988f95d805182795d801b88f94180fc0a3941807e09f941801f897941800fc939418007e8f93b10600b793b05c138593b038024d93b01c025d93b00830b7a8 else 0x40174184cbfc0069f0fcafc00627166a3abf00181f33a9c0118fcb3a9b003e060ba7e06d0e01fa5f8182c017a5f80c1e01ba3f2e12601ba361343801fa2fc0c16017a2fc0c01627a2fc018172ba2f011a1c33a2b09305e17a2711e05613a2709302b17a2303c0bf13a1c1788b0aba1c011e5f8ba1b43801f0ba1560bc0c0ba14e056060ba14e056030fa119160270fa0bf0187817a0bf00c4c1ba0b83bf00bba0b8380fca3a0ab05e060ba09c8b02b0fa098300fc9fa05f80c3c17a057866060ba0330b91637a02fc0c1617a02fc0c0b1ba02f09a1c33a01fa7c0313a01f84d0e17a017e060b17a00fcd8b88fa00fc26871792e0036060b90efc4b801b90efc0a302790efc05382b90036fc0c0b90036fc060f8acc4f97e058abc9f17e058a4cb7016658a3cb700b35894e2cd5e05892615e0ab58827cb70b35857627c08c584f8b315e0584b71565e0584b7146138584af02b5f85846ea32cc0584539197e05ac) else (if i<8 then 0x420c561f0bfc20c2f0f8bfc1b4182e0bfc1b0558b88fc17a0c0a327c1785ca3093c17820ca327c174184c0bfc16028c1c9fc13e5f8180bc13a0c046bfc13883046bfc13841846bfc1365b998abc1362e078bfc12e260b0bfc12e17e060bc12e17e030fc126078fcb3c1260787eafc1188307cbfc1184187cbfc1062f118bfc1061f8bca3c1061988cbfc0da0c170bfc0ba0c260bfc0ad0609f23c09b1703cbfc09b03c7e97c09713058bfc08b070fcafc08b0707eabc07029c18a3c0701460c9fc06c5f94ea3c06c18438bfc068f1f80b3c068f01f8a3c068f00fc9fc064783f0abc064780fca3c04b8982cbfc049830fc8fc045838fcb3c0458387eafc03e761069bc03c4e2cc2dc03814e0ca3c0368305cbfc03498fc0b3c034987e0afc034981f8a7c034980fca3c0349807e9fc030f82ac9bc0306c15697c02e83098bfc025d7e060bc022c1c7eb3c01e2b2dc2dc01a5cfc0b7c01a5c0fca7c01a5c07ea3ac else (if i<9 then 0x46e045a1c27c6e034780b3c6e020cab2fc6e01a4c0b3c6e001a8cb3c5e830056bfc5e20c056bfc5e0c010ebfc5e083056bfc598380578bc59817060afc5683009cbfc56371060a7c5610609cbfc560c021cbfc5608309cbfc5381182cbfc4e830118bfc4e20c118bfc4e198830a3c4e106118bfc4e018498bfc4b8380fc93c4b8131f8b3c4b8130fcafc4620c1f0bfc458387e0afc458383f0abc458381f8a7c458380fca3c4186608cbfc41837046bfc4183307cbfc41803726bfc3e0ab1b093c3e019260bfc368305c0bfc360c21c0bfc360538b88fc334180a72bc330d94e097c330834d81fc3301a3c0afc3300d260afc33001a7cafc2bcac09b1fc2b08304ebfc2b04184ebfc2741808cbfc2710608cbfc2708308cbfc2704188cbfc26c2fc0c0bc26c2fc060fc26c05c7eb3c25c098fcb3c25c0987eafc24c0f0fcafc24c0f07eabc231060f8bfc230830f8bfc22c1c1f8abc22c1c0fca7c22c1c07ea3ac else 0x4017e8b4389e00bf41a5c2eaccbc009d7f55e56008cbfaab27007c5fd5391806c2fea5c0981f94f5260783f0aba9303c07e51d4981e01fa7ea2c2bc4d83f5160e07e0a7a8b0701f851d4583801fa5ea0c59802c6f5061f0980bfa830a705815d418461302fea0c0660b97f50602f098bfa7625c0985bd3b10627c08e9d84981e16f4ec20c51827a7604c29c47d3b012e126de9d80035396f4cc18010ebfa5e0c010e5fd2dccc12e06e96e6601464f4b7004e0cb3a579580235fd2b0cc41829e9583008717f4ab27007cbfa5581381e5fd29c8c0362fe9362e07817f49b01707eaba4983803f47d24c0f07e2ae9260780fd4748f1664d81fa4782ac9c4fd22c1c0fc29e9160e03f14747c0a71b093a3e0192605fd1ba0d1e004e8dd0609f04746e8301660ba3741805597d1b89b0172ce8dc4b81316746e24c0f0b3a371064d80fd1b88313e08e8dc3629c12f46e126078b3a3708327c11d1b82614623e8dc098a711f46e04b849b3ad))))
private def rawp10_21 (i : Nat) : Nat := (if i<15 then (if i<12 then (if i<11 then 0x4598418465fe2cc08b072ff15e20c1f17f8af045838bfc559260785fe2ac1792623f1560b05e9758a322c1c0bfc4e3f2cc22d617e45a1c05f0bf1168703785f84d8b88fc2fc22d0e0fe17e08b4388f0b91615e157859a6c05cbfc2cd0603e5fe1664b8132ff0b31260797f85984187cbfc2cc1160e5fe15e970262ff0ab0af0b85b855801abcbfc29d061305fe14e458382ff0a34583817f84fa8c8b02bc26875d805be134385782af0664584797f82fd2e1261fc17e9311e0de0bf45a1c04f05fa0d4e01782fc9709323c17e4988f0fe0bf22d0e05f05f906a701f82fc45a1c1bc17e116870fe0bf045a1c8f05e26c5985b82dc4981ebfc166970265fe0b324c0f2ff0578b30b85b82ac8b070bfc14e8b0705fe09c24d762df03f25c4d91781b4396e0b3c0bf4b8498fe05fa4c4786f02fc9311e3f80b75d85c2dc059a0c265fe02cc8b072ff015e8b0717f805fa2d0e13c02fd069b05e017e45a1c5f00bf20d361f8059a2c1cbfad else 0x50697004da3f4180af1668fcb75984182af2dd660106abcb7015641acf29c028d66bfca3013eaf2ff26c12ea70bfc970935182ff24c47a7c0bfc9311e09f2ff13617605bf5c4185b849aff09f17e97093c26c5d816fd70582ac9f51ac156a7041a7f04d97605bf5c13609759aff04b849abcbfc116875182ff045a1c518bfc116870a32ff025c8b16693c09709359aff022d0ea70bfc08b438a72ff022d0e14ebfc04988f59aff011687558bfc022d0eaf2ff0045a1d66bfabf4d825c08eafd2e12601fabf4988f006eafc12e1262fabf045a1c08eafc09311e2fabf008b438beafc01168733ab3008b072feabc045838bfaab022c1c2fea9c1160e0bfaa3001a9c2fea6c07c6e45aa974583802fea5c4181f8a7a7e538ab026e97e1168701fa5f825c24cbe97e09311e2ba5f822d0e08e97e0116872fa5ba0c015afe96683009cbfa5382b016fd69187e57845aa2fc9311e07e8bf22d0e017a2fc22d0e07e8bf0116872ba2dc12607afe8b341808cbfae) else (if i<13 then 0x4458383f28c9f0cc36538b88fc3305ca71322f0cc0729c18a3c2f7e1168707f0bdf822d0e23c28cbf0302c6f09d060b8fca3c2722c1c232ff09c458388cbfc2700d26232ff0984e01a7cbfc25c4c161fabf08d9822c1cbfc1f0322c2fc5f06d060b8fcb3c174184c3f2bf04d1a2c1c0bfc130468b072ff0460b25c1cbfc0fb324c0f2ff0360c03abcbfc0ba0c261fabf02c1564e0e9fc09a7458382ff01a3c5e118bfc068f1587c2ff01a3c2f0f8bfc03498cc272ff00d262f118bfc0349866232ff006a32f0f8bfc01a5c66272ff0036fd168713c00d4e66232fe9b05f8061f13a3f28c270065e8fc9f0460193a1f84e2e23cae84c0fc538197a0fc97036062e83cbf013062ba0f2fc0260cbe83c5f8260c23a0f02fc260c7e8265f817062ba0982fc2e0c8e80bc4c5838bf91f013806266e40d82f0187979007c060f7e6e15dadc4180af8576b704182be159916011ebf855e1260972fe1538051abcbf8546027d562fe14d825d460bf852e1269f02fe145a1d2600bf85168701262fe145a1c024cbf8516870049afe141a6c027c93b2 else (if i<14 then 0x54e17e030f05f4b8982c1f8abd160ecc02f2ff458383f0ac9bd160e09c982ff458381f84e97d0614e0b158df3b4180cc4bb7cec41851938bf3b04186651b7cec070a70628f330d94e02ebfccc2e28c09aff3305812e0ebfcbc2e518132ff2dd6600191abcb7334583003f2dc8f2f06013cb712601b065f2dc0518ac1a7cac3301a3c29f2ac5c0f1f8a7ca31703c1fa7f2741808c7eb3c9c418231facf2705897070bfc9c106231facf26c5c0f0fcafc8c4183e3f2cf22c1db8066bfc8b0706e11aff20c461707eabc6e4d8b81e2cf1b9361261397c6e25c8b09c3f1b8830db30afc6e1f2ac6c24f1b86d5e56097c6e1b14e2e23f1b84b88f1593c6e1061793ecf1b836558b88fc6e04583aacbf1b806934f823c5e0347815aff174184c0fca7c5d061301fa8f166af0018fa7c5991e560c04f16647805c193c59813e27068f15e156fc0c0bc5645838272ff156bf0187817c4f85f8182c5f139160e118bfc4e1980d1e28f1380693118bfc4d8b81e1fabf12e260b0fcafc4981e3715aff1160e3309cbfc45838bc462ff1160e1988cbfb2 else 0x45982e830997f8af0ba0c262ff1565e1160e5fe2ac1803abcbfc5582f20d361f8a74981e1fabf14e8305c7e59e29c599785c2dc5388b070fd5f8a322c1c3f2bf13e0bd168711e26c1a1c07ea3c4c599061197f8987e5790628f0fca74184d95e1f94620d2e27c3f0af419262f87afd060a70af0f1f96683053e1e3f02cd0697c3c3f2bd061478783f1568326f0f07e156834be19a8c22c1cbfc2fd2e04d563f85fa0ca32702f0bf20ca32707e17e368312e23c2fc4583aac3785f85d064988f0bf08b07558fe16e4583846bfc2cd362e0797f8599160e1f2ff0b30ba0c265fe15e199168717c2ad260e0fd1f85596e66170b70a741926159de1303f29d069bc17e9303d4e3782fd16871306f05fa0c9f2305e0bf368312e1fc17e5d064983782fc5d064987f05f85d064991e0bcd825d66bfc16e4bafc0c17828c9c1a1c2ff02f2e126b35fe0539583438bfc0a7060eab17f813835790e2ff015835990e5fe02ad5e2c1cbfc05583075797f807e9f45a1c4f005e2d0eb35fd6e25c09866bfadc25c098cd7f5b80693019afeaed6e000c9d7d5d9b802ac1afb3))) else (if i<18 then (if i<16 then 0x57e4e10628c5fafc4e83028ccf5f89c4185199ebf12623c8c2bd7e15a0c13e47afc26c5c478bf5f822d0e4615ebf01b4189733d7e022c1d6e57afc02e8324ccf5b89d060235feb32741808cbfd6602e830997fabc068f0a70cf5586d060b85feab022c1c7eb3d4e368305c17fa9c2e830982ff53822c1c7e59ea70458387eafd461160e1f95fa8c22c1c1faaf4ba2c1c1f855e9309722c5637d2602e0d0e17fa4c01706872ff3f2bc4185199e7e57820ca333cfca70ac20d379f94609c41a5f2fd3a0c0a315e5fa71061462bcbf45a1c4c03797e830a309c2f2fc9d0605197e5f938418a32fcbf22c1d6602f97e20cab2f04f2fc20cab2f0be5b84b849ab3bcb700d261567795e9311e1b0cf29cac22c1c5fe51a9c8b05e0fc9f3b22d0e04793e5b8598182f27c598af0305e4d82f45a1c1fc97068707e1579187e0995e9771f94e8309b15e3f19a9c0725dc7c2fd06558178f85f9065583f1baac24c0f5fe3353822c1cbfc5f9b4189703f8bf1160eaf06f17e12e264595e2fc22c1d5e1fc5f8368312e578bd461160e2ff16645838465fe2cc368305cbfb3 else (if i<17 then 0x48b4384b8fcb3c831192ea70bfc830fa4d460bfc8305587abcbfc6e8304f956a7c6e1062cd3e9bc6d0625d460bfc5d0649827cbfc568324c25cbfc568304fa8cbfc565ba9c20c9fc5645a1c25cbfc5397e4988f1fc4f85fa2d0e13c4f85f9168717c4e83028d66bfc4e20c28d66bfc4e10628d66bfc4e08328d66bfc4d82fd168713c4b8b34184cbfc4b8b322c1cbfc4b849abc7eabc49a1c5985e8fc498af45838bfc4988f5187eafc461064fabcbfc45a1c1b166afc4583aac2bca3c334fa6ca7093c2e8324d460bfc2e8324c28cbfc26c5c47abcbfc2615e2ad068fc25cb322c1cbfc25c8b16626afc25c4c8b558bfc22c1d5615ea3c20caf4b918bfc20c564fabcbfc17a0c9313e9bc13e5f9168717c13a0d1e126bfc1369741878bfc1362e23d66bfc12e2645abcbfc12623d667eafc11687518fcb3c116875187eafc1062b4fabcbfc0ad068f13697c0ad064993e9bc09b4ba0c3cbfc0971322d66bfc08b438bd76abc08b075baecafc06d068f498bfc06d0625d66bfc05d0649abcbfc0368347a4cbfc02e8324d66bfabf5610614e2fabf45a1c2601fabf2b4180a733b4 else 0x428d5e5f88355e0b741a3c49aff057a4c47acd7f827d562fd06a7abb5ba0c05395d5dadc4d80babeaed6e25c0995f576b71069701babb5b84981e57d5dadc20d3607eaed6e0347815f576b700d260afabb0b74184d8fd59abd06013afeabd568301197f55e5f91687017aaf2fc45a1c0dd5797e1168707eaad4e8301f17f5562fc45a1c1baab02711eb35fd5196608b072fea7c0bf41a6c1753e05f9168717a9b017e8b4389d4d80bf41a5c2ea5ca722c1c17f52e2ac8b070bfa970934f87e57d498a7458382fea2d0e9303f14f516874980fca3a8b438bd76055d458382bc59a5ea0d3613e1317f506974583f0aba8327c1564991d4193627c3c2fea0c9b04f8797f50627cb70668fa830538ab0f5fd2f418146a72fe96eb31b28c12f4b75980d1e0aba5b8b34184d8fd2dc29c3cab0b695eab41808d7f4af55820c46bfa568304fa8c5fd2b4180a759afe958b35388313f4ac10629d66bfa55a9d0603e5fd2ad4e1061f2fe94ea31061b17f49d06051abcbfa4e20c28d5e5fd27083146af2fe92e126a31f9674970935187eafa4b849856bb53d2310627d562fe916874b81f94f48b43a5c07ea3b5)) else (if i<19 then 0x57e12e260b5b95ebf02e8309adcaf5f80da0d1e2667acc9c8b0708cbfd46134e8b0705fe9302e0d0e3f2cf3f56a708327c5f9f94e159160e9bcdd7aad060235fe66ad4e8301f2ff2bcec368312e6795e760ba0c9333ca3179d88b0755e4d8fa2c1c3f2bf25c1b06871f9679269d06118fcb3c8c5fa2c1caf09e461f95e2e8324f1565e2e830997f8a74184c372ebfc538bcec45a1d5e274d9160e1fabf11a5d160e1f95f87e29c0d265e8fc33518ba0c265fe17e132741a3c7f0bc26b725c1d7f5ba0c3e13066bfadc9b1703c335fd4b8134e463f2cea2c1cd8b81f94f5160e6c5c07ea3a8b07330463f55d418463f199269e9d820c569f2f6f4cc36274182ebfa661755938135fd25c4c163715afe9182c97071f96748b074e118fcb3a4187c7e331353d20c3e1f8bd268e8da0c1706e8d7f45e8308c2656bfa2b4187a70465fd13a0c3d183e2fe88b07179b0fd47436bb2b1711e2fa174184c1ba35fd0ad061e9c11afe84e830f460f97f42366174184cbf92ac1e0bc6c0c5c89309c1971b86e42edc2c180cd7f0abc045a1d66bf854e08b43aac5fc2a308b43a9c2fe151845a1c5397f0a8c22d0e14ebf84b7418146a75fc22fd064d84fa3e1156116875797f0859a0d1e24cbfb9 else (if i<20 then 0x566bf06d0625caf59abc068f04ebfd5e5fa0ca32702f5797e419464e0fd4e66a308b072ff51966174184cbfd3eab2f08b072ff4d956930707e8fd362e23d463f2cf4d8b88f5187eafd260e29c5587aff4981e5651abcbfd1e14e560d0e2ff45a1d263309cbfd1687498bc462ff45a1d261988cbfced162dc1b41a5f2b22d0e05d66bfcab539160e1f2ff28c7c2fd168713c9c8b07146af2ff2700d2651abcbfc9b4ba0c3c3f2bf24cfcb741878abc931f966830f29f22d0e2e27166a3c8b070b71f5da6f20c3e93518fcb3c6e8309b1f57aaf1ba0c0dacd4ea3c6d0625d463f2cf1b4189717aecabc5d061355857a8f166160d5e12e93c56458393ea32ff156bf45a1c4c1bc55afcda0c4b87f1388b0728d66bfc4e01a4ca359aff13697418787eafc4782f168759aff11687539988cbfc4583abd463e2ff1160eab5788cbfc45838cd3ea32ff0f8668b43aac9bc36a70bf45a1c4f0da0d1e930fcafc360bd168753a5f0ba0c93518fcb3c2e8324d461fabf08c164ba1d66bfc22c1d563eaf2ff06d068f4987eafc1741926a71facf04cb7332ad068fc0da0d1e26af2ff01b41a3c4d66bfabf5645838538beafd160e5799813abf2b22d0e05cceafc4e45838a333abf1388b0728cceafc4d8b81eb72bba else 0x55e26d2e8347acd7f5469f558bf45a1c4e55e0da0d1e26b35fca8c5d0649a9c7eb391315e2c9743acd7f12b4187a70a359afe24e830f4627d5e5fc445a1c8d5abc7cbf881a4c7d1ea31f9670adcad061e9c11afe15993a0c3d183e5fc27ead4e458393e2f844d560b83438fd67085d561b06871face090e9c5c188c7e59c10ba0c26ac9c7eb3810ba70b06231f9670109b4ba0d1eaf2fe021168753a8d5e5fc041369741a3d66bf8057e4193e2ad4e1f00afc1369741a3cce0159ab41827d465fc02b313e5f91687178056613697418797f00acc0da0d1e932fe0157a7418146b35fc02af02e8324d66bf8054eab4f88b0717f00a9d064f857926ae012fd064d8a75185c0255857a7d06970b804569f116875797f008ab269711eaf2fe011562e8324d5e5fc0227d1687518fcb38044fa2d0ea30fd5f008579b4189759afe010ad368324d5e5fc015dadc9b1703cafc3))))
private def rawp0_21 (i : Nat) : Nat := if i<10 then rawp0_10 i else rawp10_21 i
private def raw (i : Nat) : Nat := pageRead rawp0_21 i
private def board := recover ⟨16,0x100000a0000140000280000500000a0000140000280000500000a0000140000280000500000a00001400002,0⟩ parent operation 9
private def word (i : Nat) := expandWord (raw i)
private def move (i : Nat) := readMove 16 11 word size i (operation i)
private def ok (i : Nat) := checkRow 16 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 48 := chunk_sound ok 0 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 96 := chunk_sound ok 48 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 144 := chunk_sound ok 96 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 192 := chunk_sound ok 144 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 240 := chunk_sound ok 192 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 288 := chunk_sound ok 240 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 336 := chunk_sound ok 288 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 384 := chunk_sound ok 336 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 432 := chunk_sound ok 384 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 480 := chunk_sound ok 432 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 528 := chunk_sound ok 480 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 576 := chunk_sound ok 528 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 624 := chunk_sound ok 576 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 672 := chunk_sound ok 624 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 720 := chunk_sound ok 672 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 768 := chunk_sound ok 720 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 816 := chunk_sound ok 768 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s816 : Span ok 816 864 := chunk_sound ok 816 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s864 : Span ok 864 912 := chunk_sound ok 864 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s912 : Span ok 912 960 := chunk_sound ok 912 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s960 : Span ok 960 1008 := chunk_sound ok 960 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1008 : Span ok 1008 1056 := chunk_sound ok 1008 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1056 : Span ok 1056 1104 := chunk_sound ok 1056 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1104 : Span ok 1104 1152 := chunk_sound ok 1104 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1152 : Span ok 1152 1200 := chunk_sound ok 1152 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1200 : Span ok 1200 1248 := chunk_sound ok 1200 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1248 : Span ok 1248 1296 := chunk_sound ok 1248 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1296 : Span ok 1296 1344 := chunk_sound ok 1296 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1344 : Span ok 1344 1392 := chunk_sound ok 1344 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1392 : Span ok 1392 1440 := chunk_sound ok 1392 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1440 : Span ok 1440 1488 := chunk_sound ok 1440 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1488 : Span ok 1488 1536 := chunk_sound ok 1488 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1536 : Span ok 1536 1584 := chunk_sound ok 1536 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1584 : Span ok 1584 1632 := chunk_sound ok 1584 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1632 : Span ok 1632 1680 := chunk_sound ok 1632 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1680 : Span ok 1680 1728 := chunk_sound ok 1680 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1728 : Span ok 1728 1776 := chunk_sound ok 1728 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1776 : Span ok 1776 1824 := chunk_sound ok 1776 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1824 : Span ok 1824 1872 := chunk_sound ok 1824 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1872 : Span ok 1872 1920 := chunk_sound ok 1872 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1920 : Span ok 1920 1968 := chunk_sound ok 1920 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1968 : Span ok 1968 2016 := chunk_sound ok 1968 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2016 : Span ok 2016 2064 := chunk_sound ok 2016 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2064 : Span ok 2064 2112 := chunk_sound ok 2064 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2112 : Span ok 2112 2160 := chunk_sound ok 2112 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2160 : Span ok 2160 2208 := chunk_sound ok 2160 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2208 : Span ok 2208 2256 := chunk_sound ok 2208 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2256 : Span ok 2256 2304 := chunk_sound ok 2256 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2304 : Span ok 2304 2352 := chunk_sound ok 2304 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2352 : Span ok 2352 2400 := chunk_sound ok 2352 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2400 : Span ok 2400 2448 := chunk_sound ok 2400 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2448 : Span ok 2448 2496 := chunk_sound ok 2448 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2496 : Span ok 2496 2544 := chunk_sound ok 2496 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2544 : Span ok 2544 2592 := chunk_sound ok 2544 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2592 : Span ok 2592 2640 := chunk_sound ok 2592 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2640 : Span ok 2640 2688 := chunk_sound ok 2640 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2688 : Span ok 2688 2736 := chunk_sound ok 2688 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2736 : Span ok 2736 2784 := chunk_sound ok 2736 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2784 : Span ok 2784 2832 := chunk_sound ok 2784 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2832 : Span ok 2832 2880 := chunk_sound ok 2832 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2880 : Span ok 2880 2928 := chunk_sound ok 2880 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2928 : Span ok 2928 2976 := chunk_sound ok 2928 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2976 : Span ok 2976 3024 := chunk_sound ok 2976 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3024 : Span ok 3024 3072 := chunk_sound ok 3024 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3072 : Span ok 3072 3120 := chunk_sound ok 3072 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3120 : Span ok 3120 3168 := chunk_sound ok 3120 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3168 : Span ok 3168 3216 := chunk_sound ok 3168 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3216 : Span ok 3216 3264 := chunk_sound ok 3216 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3264 : Span ok 3264 3312 := chunk_sound ok 3264 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3312 : Span ok 3312 3360 := chunk_sound ok 3312 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3360 : Span ok 3360 3408 := chunk_sound ok 3360 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3408 : Span ok 3408 3456 := chunk_sound ok 3408 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3456 : Span ok 3456 3504 := chunk_sound ok 3456 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3504 : Span ok 3504 3552 := chunk_sound ok 3504 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3552 : Span ok 3552 3600 := chunk_sound ok 3552 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3600 : Span ok 3600 3648 := chunk_sound ok 3600 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3648 : Span ok 3648 3696 := chunk_sound ok 3648 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3696 : Span ok 3696 3744 := chunk_sound ok 3696 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3744 : Span ok 3744 3792 := chunk_sound ok 3744 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3792 : Span ok 3792 3840 := chunk_sound ok 3792 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3840 : Span ok 3840 3888 := chunk_sound ok 3840 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3888 : Span ok 3888 3936 := chunk_sound ok 3888 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3936 : Span ok 3936 3984 := chunk_sound ok 3936 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3984 : Span ok 3984 4032 := chunk_sound ok 3984 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4032 : Span ok 4032 4080 := chunk_sound ok 4032 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4080 : Span ok 4080 4128 := chunk_sound ok 4080 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4128 : Span ok 4128 4176 := chunk_sound ok 4128 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4176 : Span ok 4176 4224 := chunk_sound ok 4176 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4224 : Span ok 4224 4272 := chunk_sound ok 4224 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4272 : Span ok 4272 4320 := chunk_sound ok 4272 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4320 : Span ok 4320 4368 := chunk_sound ok 4320 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4368 : Span ok 4368 4416 := chunk_sound ok 4368 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4416 : Span ok 4416 4464 := chunk_sound ok 4416 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4464 : Span ok 4464 4512 := chunk_sound ok 4464 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4512 : Span ok 4512 4560 := chunk_sound ok 4512 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4560 : Span ok 4560 4608 := chunk_sound ok 4560 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4608 : Span ok 4608 4656 := chunk_sound ok 4608 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4656 : Span ok 4656 4704 := chunk_sound ok 4656 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4704 : Span ok 4704 4752 := chunk_sound ok 4704 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4752 : Span ok 4752 4800 := chunk_sound ok 4752 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4800 : Span ok 4800 4848 := chunk_sound ok 4800 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4848 : Span ok 4848 4896 := chunk_sound ok 4848 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4896 : Span ok 4896 4944 := chunk_sound ok 4896 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4944 : Span ok 4944 4992 := chunk_sound ok 4944 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4992 : Span ok 4992 5040 := chunk_sound ok 4992 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5040 : Span ok 5040 5088 := chunk_sound ok 5040 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5088 : Span ok 5088 5136 := chunk_sound ok 5088 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5136 : Span ok 5136 5156 := chunk_sound ok 5136 20 (by decide +kernel)
private theorem checked : Span ok 0 5156 :=
  (join (join (join (join (join (join s0 (join s48 s96)) (join s144 (join s192 s240))) (join (join s288 (join s336 s384)) (join (join s432 s480) (join s528 s576)))) (join (join (join s624 (join s672 s720)) (join (join s768 s816) (join s864 s912))) (join (join s960 (join s1008 s1056)) (join (join s1104 s1152) (join s1200 s1248))))) (join (join (join (join s1296 (join s1344 s1392)) (join s1440 (join s1488 s1536))) (join (join s1584 (join s1632 s1680)) (join (join s1728 s1776) (join s1824 s1872)))) (join (join (join s1920 (join s1968 s2016)) (join (join s2064 s2112) (join s2160 s2208))) (join (join s2256 (join s2304 s2352)) (join (join s2400 s2448) (join s2496 s2544)))))) (join (join (join (join (join s2592 (join s2640 s2688)) (join s2736 (join s2784 s2832))) (join (join s2880 (join s2928 s2976)) (join (join s3024 s3072) (join s3120 s3168)))) (join (join (join s3216 (join s3264 s3312)) (join (join s3360 s3408) (join s3456 s3504))) (join (join s3552 (join s3600 s3648)) (join (join s3696 s3744) (join s3792 s3840))))) (join (join (join (join s3888 (join s3936 s3984)) (join s4032 (join s4080 s4128))) (join (join s4176 (join s4224 s4272)) (join (join s4320 s4368) (join s4416 s4464)))) (join (join (join s4512 (join s4560 s4608)) (join (join s4656 s4704) (join s4752 s4800))) (join (join s4848 (join s4896 s4944)) (join (join s4992 s5040) (join s5088 s5136)))))))

theorem root_excluded : Excluded 16 (PackedBoard.pack (pathDiagram 16)) := by
  have root : PackedBoard.pack (pathDiagram 16) = board 5155 := by rfl
  rw [root]
  exact table_sound 16 5156 board move (fun i h => checked i (Nat.zero_le _) h) 5155 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.ParentTable.T16

namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable.T17
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ParentTable

private def parentp0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0x2c0961a0438cd0581243414c06213c3588915031d1583105e1204702819039d9482f054120470281910201882f09c23c160280d24381884f0d6224539cd06282c17a47cce0c41782b0dc0ac558ee056120a68310561a8e50b else (if i<2 then 0x96034010e066805802480d00a6006202780d604481500638456018805e024011c014019007386520178054024011c01401902040062017809c047805801400d2087006202780d6044814e0e68062105805e1238cce018805e01580dc01581560770056096806201580d40d551000178e else 0x5ac06202f0370798e4002f016012c0ce08606680b008c12c018813c0d60870e580c405e06e043899c05a2a601781378ce02f01780b004002b043008005610c01781002d61ae01780ac08002b05580a00400600948bb405c020017812014002f02481a080002f0160d)) else (if i<4 then 0xb008c10c018813c0d00870d400943ce206014c92805e02f016008005608605283b005204001785ac30c1ce01780ac08002b055808005c1070100c3405c020017811814e020017813424002f023122c05c020017811814002f016012c0cc0ad01603b006204f0358d else (if i<5 then 0x178268331000178130348188540635058178178160360178200658740100a70178178338100178258700178158240458140641840170100178240500178160258338568160760188278358438c58188178371039132f2b000178160240338568c else 0x6b11029c8482c0400bc2406718a380178280d021d4402e0560804582005e1203392005e13033c258800b01406b11029e9702f05611c3002b08e3ac18820056200131a938e79b9682e04e0bc1008005e1208402e0400bc400b))) else (if i<9 then (if i<7 then 0x740082014580188017801200340042006700140022009400a201f480178015002400320057001400220084028400188017802700478016001400220044809700188027801200458012006481068018812580178012015203e2001780168025004700160025003200178096801880b5801880226c430017801600100017801590 else (if i<8 then 0x5e024011c014019007386520178054024011c01401902040062017809c047805801400d2087006202780d6044814e0e68062105805e1238cce018805e01580dc01581560770056096806201580d40d568c0017805802580d0042019a016009203401080b6006201200de01201560648e else 0x99362005e01600480178088040005e01580d6042028a0b0005802580c8107005e01780d6010005e01200c80828240017805602201160548188015085a017004c01000c00178090070005e02480d02c0005e0160096034010e066805802480d00a6006202780d6044815006384560188e)) else (if i<10 then 0xc44880300277ca805e02f016011c11802902000bc2161270b700bc05604001582ac0400e40100a2c04002f016012c0c80ad01603b006204f03585ac06202f037079094002f016012c0ce08406680b021803102781ac10e0a40e580c405e06e043899c05a2a40168d else (if i<11 then 0x178158358440522160178100160220538600178160220468160660188278338a38b23340100178160258320568160220860188278358438d58188178371138189320180274a34b00178160240320568160240320960188278340438e40179038c else 0xbc09202008000b00921890178080058048032030005e02c03680b00900cc018813c0d014801786107cc4000178134052048054832005e104017ccac05e02f01601b005e047030009021612701000c435c02f01000bc0880a801000bc0960680a380bc0400640e00d))))
private def parentp12_24 (i : Nat) : Nat := (if i<18 then (if i<15 then (if i<13 then 0x340016014823845854864073bd70178178138338548178100178220500178140340420f40178178100178220500178220968a2017813820013855810073920017813835843852270017815824033855813074083892015ef60178140100178428c else (if i<14 then 0x27280188027801782b2001880170036801880178037cd538017801600140017802000178025806280178080001780258034004380e500130022801000178050001780140034804401848017801400348044005381e40017001580100045801780178024004000178024003380c200178026001000438110001780260033833310 else 0xb80c002e01581b405c58001780b009606705680b01d803102781ac10e18b01880bc0dc207017813bf8002f016012c0ce086052831021a02c0230194318031013011411e02602283ac20e2ab01880bc0dc0870520d9c06204f016823804842601780c40da0300188d)) else (if i<16 then 0x529405e02901781a010002c022040005e02c025819015a02c07600c409e06b0b580c405e06e042081005b7e401780a008002c022032c05e02f01601b005e040065843805e020017820005e02b035880005e02c02582340580cc018813c0d614b01880bc0dc4890178d else (if i<17 then 0x421400178128220430528188726e58170158138100178220640700178130330420d68170100178120328420188800178120328420189b00178160258330428520768160228a60188128378128559058188178371431528188279820170238178c else 0x532670178178228100420100758140160200178228320188838100178220c00178138338428521949a3817810017845050017822220017815823845812063872882013d268170100178128220430528188720188b38178100120400178120368c))) else (if i<21 then (if i<19 then 0x24014800c00870024028c1398018002700dc00c402385a5006201183020031005c009c03400af0048039c018002e00de00bba55002f005800a0010002f010000bc015804700cc02ac06380e6035207180158024004000bc040002f00960428090002f0058012c03380ac0196039c1f0002c0096019c0150f else (if i<20 then 0x5e010005802400ce04201c0130005e0160096034010e06680580240258018809e03581100e5806201780900470050144005e163805f570005e0160090033810c0528188086805802400cc0c6006201300de013015006381c8144006202780480428060027805e1c38062017805e0370e else 0x6201780dc143854c16280621820062027408a017005202200c00178048034010a0520290017805402000580240180110005e0160096034010806680580240258018809e03581080e5806201780dc0440148144005e162005e023cb0801500500178080040005e01600dc017814e0b38e)) else (if i<22 then 0xbc40a031023099006202f024023c14e03001781bf15002e01581240ce02f01000bc10002f022050005e024034021414802a01889b405c02001780940ca08407000bc04a04404302940620e422000bc05804b033821814a0c408680b029803102781ac10e0a41058d else (if i<23 then 0x14005811c3308441c0bc1302005e1105002f08a190a382005e110e002f04e110438a518929c1682005e090368841c00bc160460ca2106682c2180c42796630a0c4e202ff000bc160470cc214520ed0584b01884f0ce69ce30b else 0x100178228320600178128330428130620e40168248178100178400178258320a28100178258340421000178258328422338158200178158358422a00178158240328558140740830928140b2014018ed60178160140128100178400178220948c))))
private def parentp0_24 (i : Nat) : Nat := if i<12 then parentp0_12 i else parentp12_24 i
private def parentp24_36 (i : Nat) : Nat := (if i<30 then (if i<27 then (if i<25 then 0x2a7005e01101830031008e0d941c2424b005e00b0014802f008a00800540025004000bc02580a0005e012c03281c0005e009c0358088014e031416502e8004a00800178048014000bc1e3002b00940180017802c0090019c05600cb01d0041c2a0002c004e01ac0440025018e00a808280260d5c00bc0140f else (if i<26 then 0x1200c814c018813c0d00840f4081c44c02f1328a11eca02f015012404002f02203101c002c02401903100200e000bc05804804680b009206408600c409e06804206a43901e499000bc050047033021419a029024019029203102300c009e02910400c405e06f0438d else 0x130228468538630180828922300178138230328568140740838180a30180c28d24448178160120350440128100300178220a00160120340128528621270178168230100400178230328940a00178128330428522200178160238330428668160c)) else (if i<28 then 0x1d00839c00017805002380cc05480500230210018809203280600d3838c0f2d7180178052017808a044004a01000c001780980a0005801400d2044004a06301ca136805e014004a010005e040005e0220200014008e012010a05203d0017004a010005e0220140017808a03202800178e else (if i<29 then 0x428a00178268330429400178138230468140228740838930a2bf40178178230470170100178228500178228c3817010017822850017826833042960017826812843052db20170150100178400178248848100178268c00178140238468148648c else 0xa00d002005000a02c8180014009c0cc03102283140483a91e40f9c80db8d01700a405e02f022821804a020017811414002f022860005e026033821814a26701780800ca2e0017809c08c08805383181ca40a01780bc08c06505380b804002f043008005e04d0330d))) else (if i<33 then (if i<31 then 0x48080002f016012c0c80ac01403ac21212494200b805604904580a004006504000bc0900640c5009c04006001781300c82670100a8005e02b036022c1520c8b0000b005204803382ac1920e80838492edc02f01581200ce08001581200ce12b01880a00800850158d else (if i<32 then 0x340420d30178248321100178140220440538625640170158100458178178240320528100178240320a00f00178260338426a28160148128200430500178248320a58178120358420f50170200178120360421640160128178220400178120320c else 0x4d0d6080528240400bc2606b1083801784c0d62205224005e0903608b148f001782b08822c540c71c93a81482005e090320c605a1141002f088300178490c880017828088224540c4f920b82602f05e090320a02100bc120b)) else (if i<34 then 0x2f0050011c0468029019200c40840031009e059c018802f160000bc0148020005e020c017804900400220010014100400600016004900d008b401780200050011c05080c0005e009c0368088014e0e800178028008e023401480c900620420018814753c1c400017802c005200bc012006c010803200178f else (if i<35 then 0x2f09a0a4448a84160801782c094180160481dc0bc1786005e0a0341c10400bc1606d0582b01884f5c00bc1604811a0b06603109e4a32382005e0a41002f1020806002c0921a0b682f0400a0238a005e09c3688814e0c5700b else 0x1204ce02001700a405e020017820018002f024019c2d402f01781803c420001780a00d202805400c00841072d000b805202f01000bc1000c107000bc0900670c500bc05e060101088005e02803480a0150030021041f3d802d01000bc05202001782000520480800d))))
private def parentp36_42 (i : Nat) : Nat := (if i<39 then (if i<37 then 0xbc0920680d1070005e02801580800c002f025838005e02b035822035402b01000bc056043045828c20002f015810c1160a31b3808005e02b035822415044001780ac08608b05483201c710d01700a0040020017828005402f010020005e0490d680b80400200178d else (if i<38 then 0x179901b5014810013810017840017821890017023810017824860017824831ae2814010010017815835870017815835844ba13b00158160218450160258318838100160148358448e0016014835844851d070178178240458118200728100100c else 0x22d005c0080017802400c8020c0708020024000bc012006401060f80017802c0096019004180cd00580430018804f00d6020c0d58031005e01b80420244005e013801202c335411c18017802c005200a80100020005e029c0100028004000bc0400160005000800178043014000bc026006305460b040100f)) else (if i<40 then 0x2f0980807310005812c33a0e0400bc1384005e09c338e305e080358843000bc1584711629c120e49540bc160200c00b0258ee05e080178441400bc158401162937002f0580803488005812c8702f056100458240800b8820b else (if i<41 then 0x258320418718160218a0016025833842051a12010230a40016025832041c470178158218300558188100300100140b48c18130105368120100308400170108100300178240740100178268b0017824834014011e850178168100300160100340c else 0x5805600620278580017804e02300ca056818e0730062092958e570588e0178058011804c0100100064005e0158040030005e02600ce085805602002c001580400318100017809803206441a00056016004e020005802380c80418210010028c0b0005802380c8041845401580400160e)))
private def parentp42_49 (i : Nat) : Nat := (if i<45 then (if i<43 then 0xed20a0801002f3000901702005e200178270da21ca116005e09c23087048318189058580b41002005e0943688614a4ac1002005e0b02308d0583301884f24ca801682005e09c2308d14e3189282f0400b0408a005e0b0368b else (if i<44 then 0x20c115004c01000c00138040030005e013808c046814e06307880118040010005e01400da044020001080800178050023811a054018e2f0005c0138040030005e02300ca08400400a082c0017805002380cc054018e018808c0930060021030a7904294016805c0100054020005e0228e else 0x2b050190140200c00bc140200c00bc1406820e480178280d021d412a005e09c1006005e09c33908040514140410c00bc140681069001782808e220120c706241891e4d05c0a0100201000b02306005e09c2308814e0c4240b)) else (if i<47 then (if i<46 then 0x18810002f01381a010e0a61d4808808040121000bc05a04603000bc04e068043829829002702000bc38a02202000bc09206814200b408e063014010005e028034822028002f01401a4110031024839c98002f014011c1120a8018811c20e1267453a99d8120b0170d else 0x8814e3ac8512728c5819602f05e0a01002005e1307482024a08014040058124340844400a01002f0882901384005e124341623000a4240671091b817828040180140450400bc240c005e0a0340863da0b4230201000a0100b) else (if i<48 then 0xb0008e010e00188013c00d600890053807340062004601158091c0c8e00310017800ac00dc002b0055803b80056004800a6800c40056006a00e500798108c00310017000ac00d400af001800128021a00300017801a8031600300013801b004139aa30017800b40098006700430028001dc002c00258019c010c00a000d6800bc005e0028003491 else 0x2b015603b80158048029a00c4015806a039407984230031005c00ac03500af006001280868030005e01a80c58030009807a6b60002f009a00b00248068010c03b0018802600de022c05480c801ce07ac018802f0090023805400c701cc0ba4017802a0090023801400c801cc0fa0018802f009c01980578f)))
private def parentp36_49 (i : Nat) : Nat := if i<42 then parentp36_42 i else parentp42_49 i
private def parentp24_49 (i : Nat) : Nat := if i<36 then parentp24_36 i else parentp36_49 i
private def parentp0_49 (i : Nat) : Nat := if i<24 then parentp0_24 i else parentp24_49 i
private def parentp49_61 (i : Nat) : Nat := (if i<55 then (if i<52 then (if i<50 then 0x178268148448178640188838934a00178268160248340430760188130378458548640738f58188178240470540638731748178150240470140640731f40188178270330578160238870188278358448538e6818823115923b238188178158370c else (if i<51 then 0x2f05812817849146300160290d6224c702f0541001784819638c8002f0961a4440a469a0b81484005e120338ea20648017849046220180431ce412c602f052080178800581243412d05e080140471400bc2686810e299400b else 0x18c00620080037808b015203200720100005e012c034808801480d2c018802f008000b805700c0005e11240178020005a01300570020005800c80198034006a1720017802000da19108f0002f009a00b00230064019800c4013006f011602900c58031005e01b804300a4048c00b40260030058800b61a30f)) else (if i<53 then 0x100400168a48170c42e60188100368100178268360430930100178268160460188278758841300178268340430524750168100178240500178268160248560188278358448a58188178370e48185c10178268160248340420500160248340420c else (if i<54 then 0x5e02680580220158018809e03581080a5806201780dc043814c103805e02204cc018009a162005c026dcd2018805c01000d60178040030005e084024e01780400368040050005c026049c0188040016011605401880100054090005e02480d00430148216805e0268058046005e0138e else 0x300160c78160248318178260140100538100720b00160258338421c70188158100340100678178858948a18178268358448538100721200178258138448538623568188140100470138100178400178268330c30100e0017824833473c824900c))) else (if i<58 then (if i<56 then 0x2160930288401005e026805802480c00160092086006201000de04403560e480400178450017804003401000188096183804001786c85c0005e02680520230152017808c084006202680c4018809e03203ce018809e12300600240548013c454018805801000d6010005e06400600100e else (if i<57 then 0x22cace5849e600c405e02003300b804006b07000c409c16f014808005e08001601240d008414680bc04002c024019c18c02d01000bc09a0a001781340d808b10000bc09a06c044029c0620e62c380c404006d01000bc09a06c081848005e04d01601181580310278d else 0x100838158100300158f58178240320400188210141749841931a20158100340107168178268160240560180140100338100600180258158451048170100340430500188220311940188248318138510188100358438500178238d00188130368c)) else (if i<59 then 0x14036010050017826a000188278178470170230768182a78160250188248100418138100700178248330d4018825830017826033843152161017826014010030014875884893a000160148238458548638735270178268160140100300170640c else (if i<60 then 0x6201780dc0c286c0017809a0160118018809e035810a095806201780dc040838a0f0a641953005e0170080047005e02680c0086805c02600c00c6005a02003c1a500062017005601000d0010005a0638040096806001000ce01700800f5806001000cc0138040060005e02506100170e else 0x329618178100178408100178700178258342100188278130200178228710178258100b08178d00178258120430528626550170100150100178400178220900170178248308568170100178400178248328d50100178268160460188278358858c))))
private def parentp61_67 (i : Nat) : Nat := (if i<64 then (if i<62 then 0x200c03008782c0400c42682004c280130412940b4100201000b02206005812d4182f0980bc200ab6800b02206105e100178412000b02586605a28707031040080470310820801012a0400bc1002f08a2841002e2000bc258b else (if i<63 then 0x30021e02f01100bc0980670638384200022017813004008706080bc0800210a000b008e0660408fb006202003780c40400270100280044020017811c140027020881044003101001bc04002c063838005e04d010821c14c0c407080b5012820fb480c405c0200178d else 0x41c06204d010020005e04d033021044824113000bc092031044029818858d016808005a02f02000bc09a068043840005e04d03482200620c711000b405e046010020005e04d034021c28e0200c000bc09a06904400c418ea0a5132902e54031015808004c0400178d)) else (if i<65 then 0x408670170100170148200178240650700178248340d58108200178248100440529540100108200178229b0017824810014054062a862932a06660188168200470188100100140518108200178258348100540100e00188240188200178268320c else (if i<66 then 0x413940062002e0026801ac011000a00077800c4005000200010000b0014000ee0086804a80292016600c000a38005e002f0010000bc005e006b0040000bc0096006900a6000840080002f0024801840410002b002080180005e004b003080b80005e004b0017000ac00d000200074804040050044d023601224094c04c003b6800bc005e0049003391 else 0x440718c543218cc001780980178116018805e03702070c2805e0270050046805401000c0014025401680600100100017808a017044001780620370104017c8c6017805401000c00168098077004001600920b68054010005c040005c0248056135005e010004a046804a02001c00188e)))
private def parentp67_74 (i : Nat) : Nat := (if i<70 then (if i<68 then 0x13811e02c024818c21c031027808c1160a9063838c41a22b123898f40e031013808808002f01581b80560ab091850005e02b03700ac0860cb12700ac09006001780ac0d408701781301c63ad018809c04402003000ac1860e0015810c2d418001780880dc0220538d else (if i<69 then 0x20e01202f01501200c60800168130062043054031431c1a80e2878005a04c018811c044083074041661003102781b404604001881380da12b012810005e04e03587a440e02d021018006202f027023c05804907700c409e06b044829c35a1cb0f3918c9000310178d else 0x188268350100188278358448918178148200440e10f0018827835842cf38178178200450178100300188278358b10c0018827835844854063e21e30018827835844854063871ee58188178240318400170240318970a40b38c18d00178240338c)) else (if i<72 then (if i<71 then 0x55c7580005e02680d8018809e014808a030005e024021a095805e0178080044014a061006202780d604401400c0006202780d00438694018809e01780800568196012005e020006202780d6070006202780d6113848a131805e017808001181580178680018809e035810e05281863b48e else 0xc001382520a0804001486da017004201000c001780900740200017008603009d401780400178098013008001781960738040093031c010005e010005e04101400178096033059401780580200058025819c017805e03581000178096033839a0170080017808c0308a8052214c15628e) else (if i<73 then 0x980178080055818c097005a01500400100110050005e0268254010005e010005e040005e02580c612204c601400801600062027805e0230144060005e02580cc04281460608b142d08b81023805e01780580240056020005e02600ce09702940b183000e7005e025805e02000500100e else 0x10005e0490c28680062047031020005e0460138214bd602f01780b00ce08006700bc04002f040009c0801a20e000bc05e04c01781001560ee017808005e080017812c0c21e710000bc09a06c018813c0d60eb018813828c161594ad1d6c6b815d069a406204f0178d)))
private def parentp61_74 (i : Nat) : Nat := if i<67 then parentp61_67 i else parentp67_74 i
private def parentp49_74 (i : Nat) : Nat := if i<61 then parentp49_61 i else parentp61_74 i
private def parentp74_86 (i : Nat) : Nat := (if i<80 then (if i<77 then (if i<75 then 0x320188240100400178238100428518d00188240338100178218710178268328b0017823833042851a65271a807550188180200160100108400180208a78148178310178260100100808178a00160238100431968188100180100570150200110c else (if i<76 then 0x438500180258300148b78178258140200170200178831469559649739819909a02d68170170108200138100300178248960178248100100e10f00140238160200500178248330409a51b39c19d09e04c58188180200170100300168870140228c else 0xe620e7000178026803600458018802700340042005180a480178027003400e400188017802700478016002480770086809580a200b181a201b18017801680250047001580140076801780258014004500c45903001880178027003680450053006000878017802600178024003000658074008380930127001880140010001010)) else (if i<78 then 0x2e0401801692f0581243308505e1303190005812c3308359c0c42782005e110318e52000bc2586910828e458240800bc2686c1160c4270e42060bc1306ec879801784d0d822c1884e0c84181804b2c80bc1686e3c60b4260b else (if i<79 then 0x1ac106020017043805e02302000bc088063074008c08002f02581a01061c40f000bc09602304402901863cc0178080058044031831004002f02681b02c002f02681b01080a30179820c4c64233000bc09a06c04400bc05806308200bc28602fa1500c405c0200358d else 0x230940a30b20158250300178268343060188168100358578140118200428520600160248330419049131210178268360458548640730178920168100300178e18130202300178268348178540168220830180268b20178d1816e258178178260c))) else (if i<83 then (if i<81 then 0x19010224c018808004008b052030006204f01000b014002f02681981080a301783849484c1270679b407a2001880c005a02001482300400c0017012429a02f02000b439602301480800c00a00140aa85de02f02601ac1120a80620f3805e04d03580a00880600178d else (if i<82 then 0xc409e02001782a41900e001781200cc0840509ba8e0872086580c409c02f011010005e047067008c20a12001881200c602f02000bc09a06804382982c4180017812004608705303107883e120053a806204f01501240c4080015808c08002c02203101c002c0238d else 0xd20e08f03a70188170248100100160600168218300140218d60e58f21009104c60188180100300188248100878178118210448528178260340420a00178248100440520608101a70188100328188278178400178258340430520100708f09000c)) else (if i<84 then 0x2f00de0234121802f005a011004680a6ec0e00c4017804e0056012803000cc00540100094802d009800800178040018000c00158040011600bc02002c0006000ac025008d005a011c075802f008000bc027018a034000c0016806e011802902a7803100560100017802a00d20080050002c009405b00c50f else (if i<85 then 0x39406202f037859006204f0e180ba09402d015011c0c002f024019010612c016810005e04d03280c4148031027840c05e2a31610b8005e04d036022c14a0c4018813c05a08e0b180bc05e046a82548ea8002f02681b01160a6062839006204f01700940cc0ce0188d else 0x18861813165174183017814022830016021877080017826836044051a612700178240328170520188718135660188268100178268360430528188720188918180e30170100178258318600178268360458540619b11c00178268340430178218c))))
private def parentp86_92 (i : Nat) : Nat := (if i<89 then (if i<87 then 0x168200838930a0403412c200188180278368140200188250850900178268318410f70188258340428188250300178268340430c10d00178240330420188240718178232668188270138178220100418630100178268360418c00178268328420c else (if i<88 then 0x243005c01340338086ab1200c4017804d00ce021805000ee006201340360084014603000e6802e009801a804200a301800ab0018804d00500100017004d00c802000938143005c0080034008003c000c4027003100900180017804800cc021001880c301c206b40e501e404001aa8016802c008801800560f else 0x3f2c05c02b024018005e046032020c25a02e02300bc04002304000bc09a0630a000bc08a06401881240ca0e31b30e0c7443c001781340d808b05303141c803102781942c7507a92d512ac758001781340d808b05383181ca03002781b42c803102781b41160a70628d)) else (if i<90 then 0x45854863961816810017023053060015822013cb68188270138200178268330428188620188818d38178110178260318500160220318a60b40170200e20f0017826836044852061a33241a512600178248330428180278720178238a18180238c else (if i<91 then 0x7b2fc1fd00188278160248330170258338178100178238548600178260338d18e00178260358439628188240178258320600178260358438532212300160258338430522b70178268358448538628720188278368458548638728800188278368c else 0x300138208a28b21141239321418178140100300160238330860948a30b10c02100178238180218100630178248318100b28180278348f2100e15817015824831040013822030096817022017810030060017023830134143952160784f93fa30c)))
private def parentp92_99 (i : Nat) : Nat := (if i<95 then (if i<93 then 0x6202700d004284076c50062027805802480d0042806202500c40400248018809c033810805003c2100005802580d20430148061865c017809a0358112053804802180c0093006202780da045815206381c6080824013285061508bda018809c0148086030005e02680ce04300620248e else (if i<94 then 0x33042852014013833891ab60178160248328400160238330420518b70178238120200178220318800178238328420519939a19b00178268360438530628188278330410b20188228e1d54562d725800178268360440538630728180270340b20c else 0xa41823825602f05e0b02308e1503107012e05e110138401400bc240604909914074aecfe1bd1fc005e0bc2606810e2946210e05e0a02206005e118328841465201684905e110300c51c00bc22864106b1d71b026400bc240b)) else (if i<97 then (if i<96 then 0x80844002f02681a010e0a606283902065492b39614b465c001781340d2088053831806204f036822414e0c30d287103c78ab01780b809806804282901820e009700bc054047031820005e048033821814a1690c4069038602d02501981040a014000bc0980680428d else 0x490c820c178480ce4001884d0d221c528c11c09341782404e1004002908e180951462c8601f5c0984f11631c8006213c1482f08a190540c31c4400148480cc2145220d05e0a01284005e110318e005011c32884146720f30b) else (if i<98 then 0x34844053863072081ad70178268358448540638730828918a0b868188270158250338430520600960a50b48c30d28e18f00188270148238330418510600178240338430528620f51041139221319400178248340438530628726360188278150c else 0x621709a361145498e7320a9005e270da45954641ce834de17098359145398c72a0690058250d24414a621c680058258a)))
private def parentp86_99 (i : Nat) : Nat := if i<92 then parentp86_92 i else parentp92_99 i
private def parentp74_99 (i : Nat) : Nat := if i<86 then parentp74_86 i else parentp86_99 i
private def parentp49_99 (i : Nat) : Nat := if i<74 then parentp49_74 i else parentp74_99 i
private def parentp0_99 (i : Nat) : Nat := if i<49 then parentp0_49 i else parentp49_99 i
private def parent (i : Nat) : Nat := pageRead parentp0_99 i
private def sizep0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0x4210902109c210842140c211042138c211043318424104260842108822085e61044108c2120821085 else (if i<2 then 0x102042010204381020408102201810208081021c1810208081260c08108080810c040810204101040408e0c08082020410108080810308287 else 0x4040408130140810204181021408102042820204082020c081c2303830404182020c081022820104042020204089080c08108040818214087)) else (if i<4 then 0x10214081020410102080d11a181820204084020808102282010404182020808c080c081080c0810604095080c081201008102080840204087 else (if i<5 then 0x1020438202080810308482020c081020808e040420302043830204101025c2030204904020408202140810204202020408102482010204187 else 0x42161481084251042168c412902109021084c20842181821184261882208421b9c6208c2140c41205))) else (if i<9 then (if i<7 then 0x4020b0280802010080c02010080412040080402030080402160180402050180402010380404010100402020080c04010083806010081402010100404010180403861401c0c020089 else (if i<8 then 0x10208081021c1810208081260c08108080810c040810204101040408e0c080820204101080808103302810204085020408112080820204087 else 0x1da3c4830204282020408108040812208085080808102201810204082022c302020c081080408182140810204201020438102040810220187)) else (if i<10 then 0x21820fa5060822021020824880840840840a2808082084088082088102082c0a082082102302082082284082084086086 else (if i<11 then 0x821086441842160c211048108421bd8810846109421084820844118421a9021090210942108441105 else 0x10404181024c284020408d0404181021008102080810228083020408202080e018080850204101020c1012810181021420102042020204307))))
private def sizep12_24 (i : Nat) : Nat := (if i<18 then (if i<15 then (if i<13 then 0x101820820820e420408250818208a102082c102060821820824080840840823040820825880820840820840d4586102206 else (if i<14 then 0x1002020081c0401020080201f78f01a050080c0201010040a0100804020a0080c04010280802010081804010080402150180802080180402040080402050080802010200402010089 else 0x22840840a620208210228208208810208608390e08208208220208248608218208208c10208208c08408408c102184086)) else (if i<16 then 0x343840821820a42020821022020822840820840fe2821820bc38408608209018408810209c182084088082088102090106 else (if i<17 then 0x2406082084083b9828818208228408209c38c10208408c1020840b830208208218208c102102088102082182088084086 else 0x360c0840840a438228208408818208c102082082406102086082506082102082102e1448608208408409218408a102086))) else (if i<21 then (if i<19 then 0x404010100402060100406010080c02010601004010080802050100404019809418030100410040080402010080402110380c04010180402010401002010080402010300402020089 else (if i<20 then 0xc282082082c0a08208218208a082082306082102102103e0e08208208220208240408408208240210220210258e102106 else 0x40820821021820d448208c10208208e282182082c8a08208218208a0820823040820821021820d6506082304084082406)) else (if i<22 then 0x2182092182082204083ea408238610218209010208218409e30a102082406082084082d8e082082082102302082082206 else (if i<23 then 0x1421086a920c212042120c2138c2108437314410860508421104610844110786084210882408421105 else 0x4020408704040820204a81100c10108040810c14081020428102040870214101020470402040820204082020c101b03c40706080830204087))))
private def sizep0_24 (i : Nat) : Nat := if i<12 then sizep0_12 i else sizep12_24 i
private def sizep24_36 (i : Nat) : Nat := (if i<30 then (if i<27 then (if i<25 then 0xc020101804020100e4c68150200404010481006010081002010081c04010080402010081c080300804040106004020902004020100804020105008020101004040101004700d0289 else (if i<26 then 0x4250842108441087cb09061084810844180c21204212842108421e942108481084c12044128821085 else 0x208208408209c2020821020840840820ee8840823040860823840840820a040210220208208c1020820aa282082088086)) else (if i<28 then 0x8088020080808180808280808100808080db0901808083010081808084010080810080809887038181008180808300810080808a048201808082008080850188 else (if i<29 then 0x4a10842b184230842108783085041842308544184250842130441086a718823084830852308441085 else 0x8100810080840100818080810080808080c00f8901808084020180808180808301008080808201008084018080808080808f8200808087818100830280808088))) else (if i<33 then (if i<31 then 0x2508082084082082e0608240408220208238408808208408e1020820825080820820820830900820880820a818208e106 else (if i<32 then 0x208808208e182082082a0610258808208a20208208a08208351218208220208228408208e08a102082510182088102086 else 0x441698a1084260842109841084281842108437290410a8241842408427184210870131041084a2085)) else (if i<34 then 0x1800800801000801000801800800801801000814008001801000803000801000801000801000802000800800806002001800800800803001000800800800805801800800801000801000801000800800c2505d01300280100080080080c0008c else (if i<35 then 0x210208314230208608238408810209240408408608250608210218208334a50610210220208260818208e102082102706 else 0x8d0c8502818100808200808082010080808481008100818080808d05828181008080820080808201008080848100810081808080c00787038181008180808308))))
private def sizep36_42 (i : Nat) : Nat := (if i<39 then (if i<37 then 0x102040aa1818101060408504040811c1c30302040810c0c0810204386040408102201810204081031c604060808706080830204305080c087 else (if i<38 then 0x20a640e18408608250220608220208260c28810208a1020820a818208808208c28408208c1020820f018208608230a206 else 0x380c05010040201010040a020080402170280402010080802050080402010280802010081002020080403502786828040180802060280c04010082408030080408010080402030109)) else (if i<40 then 0x21020880820aaa0c08810208a10208240608208408290c102182096206082306082083b0e102086082486082202102086 else (if i<41 then 0x10204181021808102040820204281020408f08040810c0808304040830404a82020488604041810210181021808106080ed1e0808c0404207 else 0x818080850200808080808100808080eb218281810080898381008200808081808084010080820080808094880380828080808081008082808080808803028088)))
private def sizep42_49 (i : Nat) : Nat := (if i<45 then (if i<43 then 0x2206102a1218408a102082092182084084083a9038c1020820985941820840860820c040e182082082686102090102106 else (if i<44 then 0x11a0808a0404383020408102443860a08081022408706040810204c070404201020410102342010204083020418102040d840182810604087 else 0x202441011c1c10108080810214101020409c0e08084040408202200810a080810228181020808202040c7200c101180408906040810604087)) else (if i<47 then (if i<46 then 0x10c08081020418102058090204302020408108041010c042010204901021c085040408110080810604081140c081020c081020408103e9887 else 0x102040810207ba20c142030204101101c08502040812210181021808402040810a040810344702022c084060408504040811c041011408087) else (if i<48 then 0x800803000800800800800801800800800800808003001000801000800801800800802001000800800800808802001000800801800800802001000800802001000800800de90030008008008008008030008008008008008060030010008008c else 0x1020c0810808081020480404040830204202020418102069810a04081022010102040810220181020408102201810208081024c2010204187)))
private def sizep36_49 (i : Nat) : Nat := if i<42 then sizep36_42 i else sizep42_49 i
private def sizep24_49 (i : Nat) : Nat := if i<36 then sizep24_36 i else sizep36_49 i
private def sizep0_49 (i : Nat) : Nat := if i<24 then sizep0_24 i else sizep24_49 i
private def sizep49_61 (i : Nat) : Nat := (if i<55 then (if i<52 then (if i<50 then 0x104041010404081a4042810204088040408102040880604081020408806040820204093080408106040860204081020c08102048060404107 else (if i<51 then 0x2c2308425104217142308421304210864609021084290882308421f2062090210ac83084c108421505 else 0x701008080808080830080808080840200810080810086020180808383028201810082010080808c0082008080830100808080830100808080820081008100ce08)) else (if i<53 then 0x21021020b210230a082082512084086082082302082082a881820a00860822820820881020840e6094082082282082086 else (if i<54 then 0x8180808280808080830100808080818080818080818080d388810082810081008084010081008180808781810080808181008300808080808680810083018108 else 0x8300850118822084a10843928822088210a0210844109c220842190c4140c41204211048108421c85))) else (if i<58 then (if i<56 then 0x10204e010c04083020428202040810608087040408302041820204b81060408302043810210081020c08106040820388582020c1010a08087 else (if i<57 then 0x1020798a04042020204181022418202140810204c05080408114101810214081020440102040820204a020214201020408b020c0810604087 else 0x22840840900820880840820822840840da08608258a10210228210209210208220208290208409010208218208a102086)) else (if i<59 then 0x2102182092084086082103402582102184088082090082282082082502284084082082406082082082f8268a102102106 else (if i<60 then 0x40080200820008040080a008020080202804008020080200802080060080202002008020200200802018020080384852040040080601002010020300400806008020480400806010020180200810010a else 0x25861021840880820a808a0860822021021023821020820e840e18408608358808209018408808209c682102202082206))))
private def sizep61_67 (i : Nat) : Nat := (if i<64 then (if i<62 then 0x208341240218408608250610230208608230218208270208a086082302084083a8610228218409a608182086102202086 else (if i<63 then 0x8b828200808080808782808100808200810082808080809081008682018100840201808081808080880100818100808480810080808081008080cd0382820108 else 0x90208085020408102043810404081029080f0e0428102040870204082020498902080850204081040438102041010204081841c2840208087)) else (if i<65 then 0x14430585020c08102100810220086020808102182810604087020c1010204081034c18102a020304044810e04082020809a02180840204087 else (if i<66 then 0x4ae00c004008010020040680600800c0100100200400801002004008270420240400200200402001002004030010080040080100e004008040020040080a00201401001004004008020020040080100200415805002004008b else 0x4210a42209041086e1104a2088281882408826104220f0c208c2120c2140c412044148c4118422085)))
private def sizep67_74 (i : Nat) : Nat := (if i<70 then (if i<68 then 0x2202082402102082082082083e2240230408408208e1021820825820901020860820a850a102102086082090102102106 else (if i<69 then 0x2c1608208e08608208208209208a084082083c0208c08808208c0880820829820a0182086082302082082082082a06086 else 0x4262842109461084250842198c2138824084213842108421404210842192021090210842109421085)) else (if i<72 then (if i<71 then 0x67e01009ac0206008040601008042203008040201030040201008040a010080402210080c02010082c0c01020040201020040201008040e040080802020081c02010080402010a09 else 0x40821840983040860820880820d65940880840821020944861020880820a828218209010208808208c088082082082086) else (if i<73 then 0x3020408146201820204181022440304042010204083020468106040810e0408102040810206a0d1004301080408102040811a043810a08087 else 0x608209208208a08408350a102082386102182082e0c0860820901840880820826020880820860820820820820de08e086)))
private def sizep61_74 (i : Nat) : Nat := if i<67 then sizep61_67 i else sizep67_74 i
private def sizep49_74 (i : Nat) : Nat := if i<61 then sizep49_61 i else sizep61_74 i
private def sizep74_86 (i : Nat) : Nat := (if i<80 then (if i<77 then (if i<75 then 0xa020808602080810244081080c08108040810c04081020408103784810e0c101060408f0404281060808202140820204b0406080870214087 else (if i<76 then 0x228208409208c0880840820820820820bec9008c10218208a08610209408608228208208208208348e08a102102f02086 else 0x2140020080203002008020080202002008020600600802018020080200802008020081a0180200806010020280201002008034b80e00802008020080205002020020080200802008020d81401804008a)) else (if i<78 then 0x8220b4210902109421085c129021084c1084217058108461084820843208424084230848208461085 else (if i<79 then 0x106080960c0420102043810a04081020438104040810248284020408508040810e04081020808102046010204202020410104062880404287 else 0x20823820880820e42040825860820822820820820a20820820821022840840860827820840860821820840840fe382086))) else (if i<83 then (if i<81 then 0x4021301808020100834020301004100100804020200804020100804030f0b0240602008080203008040801010040e04010040202008040e010080402010084802010300402030089 else (if i<82 then 0x218408208c082082082083082e0a0860821020a608240230208208208e0840820820820d00a0082098282182082282086 else 0x208291808818408c082182082082083d0e10220210290608208a082082402102082102e84098084090082082102082686)) else (if i<84 then 0x402010300c020100807c0290081002010080c0201068040803008040e030080406010084c06010080c0201028040601008040c020080402010802802080100404010180402010089 else (if i<85 then 0x810208608210331008228208209809408210218208408209e08208208a084082206082082c0208208209608810208a106 else 0x210208270c08218208230208208209208210210210360261608208210210210268a202082382082082082802082182086))))
private def sizep86_92 (i : Nat) : Nat := (if i<89 then (if i<87 then 0x808080808080e107008082808180808082808080808b8080808400808280808080808500808081808081808098008a0280810080830280808080840080808108 else (if i<88 then 0x1402010080608060080402010081c02010080402010380402010080402200081c020500804020100814040100804220105804020800804020200804020100804020b0200402010189 else 0x5440208a0820829024061022020824020880820820820980820820822020820820820ae082082082202082382082082086)) else (if i<90 then 0x20825081820822021039825824820821021020ac488082088082082182082382082082082082682082182086082182086 else (if i<91 then 0x80e18094808089808085020180808082008080808280808080860082008080830080808080808300808080809000808080808087808080808080808380808088 else 0xc21084210b4e209021084210862120441284220902108437404212042150482084810842108421085)))
private def sizep92_99 (i : Nat) : Nat := (if i<95 then (if i<93 then 0x402010080680010b8040201028040201008180201008040201038040201008040216008040201020040201050040201008040201008040201008c8020f008041801008040c010089 else (if i<94 then 0x208810208351408208c08208209c08c08808208c08208208209e08208208a0820821820820820a2082082082202082286 else 0x10204a8806040810204089020c0810804081020408102040e90e0408102040a312040860204081023008402040810a0408102040811404087)) else (if i<97 then (if i<96 then 0x8480808080808080808080808088008080808083808080808080808080d384008080808080808e05008080830080808080808080830080808080840080808088 else 0x208808209008208208209a4060822020820820820820820fc09c20208208208c0820820b468c08808208c082082082086) else (if i<98 then 0x10204081022c08102040810204081560438102040810204081020409c02340810204087020408102040810204088020408102040e20240087 else 0x314e0120008004002001000800400200100480040020010008004002001000806800200100080040020010008004022001000800400200100080040120010008d)))
private def sizep86_99 (i : Nat) : Nat := if i<92 then sizep86_92 i else sizep92_99 i
private def sizep74_99 (i : Nat) : Nat := if i<86 then sizep74_86 i else sizep86_99 i
private def sizep49_99 (i : Nat) : Nat := if i<74 then sizep49_74 i else sizep74_99 i
private def sizep0_99 (i : Nat) : Nat := if i<49 then sizep0_49 i else sizep49_99 i
private def size (i : Nat) : Nat := pageRead sizep0_99 i
private def operationp0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0x142029078d81b7e068808b42010aa1df287180830022d04fb4280f981fec876da1c201eb0083013ed2c1da13cc367e2687ec41d601c9049b41001a624a12ec227d2100d806a001c9020bc082f047b43fec167ca080184930300c801403fcb04006889184b2c100904ea40050040320187006a0078f0202e124c0ff2c13a9047303fab02006122b03ba03ec90fe28138812 else (if i<2 then 0x241e3606df61a2022d08042a877ca1c6020c008b413ed0a03e607fb21db6070807ac020c04fb4b07684f30d9f89a1fb107580724126d04006989284bb089f48403601a800724082f020bc11ed0ffb059f282006124c0c03200500ff2c1001a024612cb0402413a900140100c8061c01a801e3c080b849303fcb04ea411cc0feac122b03ba03ec90fe28138800140024f12 else 0xf58083027da13cc00b300140049e4880b83c5e0470023022d0c085a0420418022d09f68603e601f01eb010604fb42798080ecee18061d0994aced59259c90c00a092ad5af60093cd0f1772c0127941e2041813ed49568c03a00a0024f0c08c01401003ac895c94007ad26d8080dca35ad9a800a0024f00d400140049e01c959d680140049e508091)) else (if i<4 then 0x30211204201060022d027da0403e0c07c7e66550032778c00b30136709990001403c968a94c0049e1c1e201278024f14a54360060106013ed0701d0059800280024f03023001400400caba7003d604f304ee18a76e0f9d62be2800280024f002cc2c38c00280024f0045a0014001278016612c8e2bf3000280024f002cc001400127838808b0f11604601168101080418008b409f68100f93 else (if i<5 then 0x127808b48015005001278a18ef60e0801bf430202a92920050012784202041813ed3d268603afccca86f3eb600140049eb10300280093d4d8e0050012784046302301eb56a3006a12050ad0c00280093cfccc005001278e202c0f160118116840420418022d09f68603e501f01eb010604fb427989de300b32600600a0024f204054046b023022d11 else 0x1600ea480cc500b887090b22a000500024f2180cc200bc8801800500024f1f06d9e80cbf00b885280a2cc087090b72b0b1c9000500024f1a00cba80b800500024f0776a3880b83801800500020c340768700e9480cb500b800500024f030119e0688005002001a700b88d4e0024f043ec001eb000505580a8180d8c80bad00a8458b0930a000500024f00050000500024f07e8608a0808a69000500024f0005014))) else (if i<9 then (if i<7 then 0x3e1db580f807ac020c04fb5389eb61db280f84f3101f8c4276787ec003a01c9049b41801ae24ad89284bb0a1f4b025a100d806a001c9020bc082f047b43fec1a7ca79fe82006124c0e0320050140063fcb107f6080184b2c100904ea4005004006080c804905e87043b49ee817a1c97aa27ba0110c0f3ac5e87006a05e8704624862b0ce1043ad2433000500093d607892 else (if i<8 then 0x4fb4b07684f30d9f89a1fb107580724126d04006989284bb089f48403601a800724082f020bc11ed0ffb059f282006124c0c03200500ff2c1001a024612cb0402413a900140100c8061c01a801e3c080b849303fcb04ea411cc0feac122b03ba03ec90fe28138800140024f18202b878ec1b7c811808b42810b81df7871e8042020c008b5881084fb5789e8a03e787f92 else 0x4906b84249b4b5cc00140024f0014000500093c40788e03a920f0a006005000830100e80140928c00140024f2d62c00500093c081197a1c480180140024f040461811807ac180d97a1c9ee824caca98a2cd1c4d8900140024f006a000500093c01c929d3400500093c5080a41e3606df61a2022d08042a877ca1c6020c008b413ed0a03e607fb21db6070807ac020c12)) else (if i<10 then 0x1061d12c0248a5cc286400140049e10119808e9428e003020c09f68e03a030e005001278604600a00801d6d3807acbd0e01244c8380140049e3880ac3c56046045a10108106008b427da100f80f58083027da13cc009200140049e4080b83c5e0470023022d080840830045a13ed1007ce03e801f01eb010604fb42798080e80c3848acbd0e012411 else (if i<11 then 0x1278204603d601a82f43a59a1609a005056c380491694e005001278c2028023022d080840830045a13ed0407c061c0248904800280093c81016878bc08c08b4302160108106008b427da180f9807c07ac041813ed09e6217ac0418744b00922973160030050012792202b0237011811688042702150108106008b427da100f9007c06a10b1685eb11 else 0x1279fc1c0392005001061fc1d2112ad6d0028008313548012400280093c6101022d0c084a0420418022d09f68203f35489da33a661600600a0024f01168404220217f074d5221fb0024874cc26c480140049e1080810604fb4401f7a2d53920803af45a85eb00c39f5315fd60050012797a1d5d8800500127a9ea003500050012780140bd0e005011))))
private def operationp12_24 (i : Nat) : Nat := (if i<18 then (if i<15 then (if i<13 then 0x500020c2e87ffd0708200e9a80daf00cde80b8464c000500024f46068bc80b88a4908aaa000500024f00124000500024f1906d9280c80124086e80874908aaa000500024f00124000500024f001240a32b000500024f3a068800504280b8aea4079691e00b800500024f36068801eb1b80b80124000500024f018118a06db206887969478018200c9680b801240862b04a2a07eed0aee4000500024f0005014 else (if i<14 then 0x5d0301801860ca097cd060ea0012408665001240014509fab09fab02f850448d090ec0a708101f2800500024f1b00e800500024f000500024f1880ec600cf580b88a8a4b0018b0c3000500024f000500024f4186dac00dc080c800500024f3f06da980dbe00ced80b885480a2ec087290b74b0b1e9000500024f3980c800500024f3800ce780b800500024f0af040786a6500b800500024f0020c6300b8480194 else 0x644f9c1e39c146d80b76b051f582dfa8000a00024f01c404181e20c0230022d008084008300045a013ed00c07c0a03e003d60020c009f6804f300a7ca00187000c38001400049e070808543c42e0461c0231081189008c008b4040210b810870084008300045a0981086008404fb41013d0a89e80c07c0e03e003d60020c004d7804f300201d0900e829f280a0060030e0122b000c3be81f20c0d4059c401000c27e2c0b3880080195)) else (if i<16 then 0x19c140948d0001400024f1f67ce0005002bea8060ea0001400024f00e202058788180460022d0040420020c0008b4013ed00403e001eb000830013ed004f300080e804a1c060ea018f90094ad55e7c600050000830060ea0190940005000093c01080800830013ed0258340080e825fb00b00b0001400024f0001400024f002046089860001400024f00c202050788008b4010108008300022d004fb40100f8007ac0020c004fb4013cc019c14078e716 else (if i<17 then 0x53c380140049e18119008c0598ba060801b0751bc1d3798a80b5be280140049e01241800c0140049e081180b3004913f96aa6600280093c2023014500920051400a0024f0808c05140248014500280093cb1018078c008e00472023022d0c08580420418022d240844fb4713d100f80f580830135e13cc00b31740c200385cb4305ac9b1460ab02d11 else 0xb3013e30000a00024f02e8180051400248000500485582aa180600300050001278005140024800145056128001400049e001240002800093c01023053e5000a281d7b81300307c0504d220001400049ece1738002800093c00248000500012780404603023093e7059b2014f940028a075ee0009201552c136940005000127806046040230016602e81804006002480014503e128295b4000a0001240002800093c020230022d15))) else (if i<21 then (if i<19 then 0x1a21008f6401cb52011cc28e7de9a857818b2c059e4266156059e40040069905581748c01801a6c15200124018c2c0062f027fb0095c6018c2c010ed004c940630b027fb00630b01cd30025a80130b40912c02a8980005000093c0005000093c0f0788060460181183603a0600a0005980c0018203100ab87025fb00005000093c0005000093c0800eeb26460005000093c018118161e201811829a180400e80061c000500008300200e814f940018716 else (if i<20 then 0x2ad340005002ce1c001a800061c0630b4a525a0005000093c0488081e1e2080118240460022d006042060108008300022d004fb40180f80e03e001eb000830013ed00603e013cc00227604e460006a0000500150140005000093c068808220460c011844046138118520460022d008042050108380420020c0008b40e010804fb40c09e80603e0500f83a03e04e46010006001a86741d208fa50006a0001a802463c00187015014001a8001e3c07d8c16 else 0x418004fb4009e600223a80147501748c00400c0630b002011027fb00320280982c2c33df4293060002800024f00302301391802e9180a626013d8c02acb405a64000050016890020b8d0364ac0005000049e0122020383c4080118110230008b400c084060108004180008b4009f680180f80901f0007ac001060013ed00279800403a00c07404e46000350004820054f3803f6700c24801901404f6300780846592b01e020051c680b78c01481802e02c05483809e4517)) else (if i<22 then 0x594681748c03003bc854800920005140225a0134600876804c94110180736d01e9681afa0130180b5ab04000c2af9415d0800050001278001400049e001240002800093c0302304e46000a2818c2c002480014504e1582d918000a00024f00408c00514170dc0005000127806046ac0bb0016602e91948022a10110005000127814202100f10a48c84646420046110230022d008084008300045a013ed01007c1a9020901f001eb15 else (if i<23 then 0x140020c0061c59e400490a00c2a69cb90600140024f2202200500093cb94f1a022ac6500140024f0049000500093c1011e617601872cf395808a879cac4500140024f04046022d0049000500093c4080a9f30401192046022d04042020c008b413ed072965d2302006880c2cab400500093c4880940465011960466811808b4101080830022d04fb4080f8061c87ac12 else 0x1400024f01748c001240001400024f0040460a96f01748cd7054a8a022079c60280060ac050269900005000093c0005000093c001eb0004900a8c50001400024f003472001a80e74260005000093c069680005140630b01f115b71718001400024f002046066c7018c2c0005000093c01811808046028118007ac09566018aac08c2e018bac00145018c2c0012400051406e680271b40a84c02de980b9c50001400024f0001400024f0a60220300196))))
private def operationp0_24 (i : Nat) : Nat := if i<12 then operationp0_12 i else operationp12_24 i
private def operationp24_36 (i : Nat) : Nat := (if i<30 then (if i<27 then (if i<25 then 0xcc980280b404652005a0400401330e15600804cca008804652013fb4048b600005000049e02383c6fdcc40aaa601714a0001400012781500e8000a000093c09c07405d230000a000093c0069381100ea3e95322f2da0470780f00180f34c02a2940002800024f000350000140001278080e452531d1c40060002800024f00302300804601008c0a64600d01d013918000c380005000041800389c01c07404e46011f4a00061c24c00c05d231af0a901593004e0580aa4617 else (if i<26 then 0x5008cf3f8628008300022d004fb54aa32baa19aea131880f7a0668c0281341e809b9e022061450263b5fb1f082d5240005000093ce4008e4538e0005000083004e6638602209ea66e526e0005000093c040808160460022d00804203810cbc18a0020c0008b4013ed00603eda066812a9c04e663620220005000093c070118240460a0118301820022d00604204010c9818a04aa700c00608fe6000724065ec000724001a80007240126d0047b4be85896 else 0x40231e81820011684294281169a02cc383bc04d410088000a000093c01808c038118e90c10008b4004084001a801165a02cbb8045a680b30e0e10134e8022036148098cd016c188d760a03800c0aa0601710a0e97020002800024f1fb011000140001060fc066809ccc023f1418804cfa008813a5802d89c0002800b9860dcb9500014000127805a041310134307ba0002800024f1d80c109c02a75804d880088000a000093c02840426d5d80d0230961820011680201097)) else (if i<28 then 0xecb60880b8001400024f00c0460686898418e001c916816bb887d813a180380b968162068cd0282b80180b97002b250098084a80572d0001400024f164026079e602a39464d218001400024f019e200005002493c069c8023abc04e66023f1408e2f14802606de90282340aae602e3940005000093c0005000093d4e808800140001a801509408f8429e027658088288a00aac602e3140005000093d4f0088001400024f2140274d0088001400024f16 else (if i<29 then 0x5360260005000093c0022d20802b4b0098001400024f0941a27f8638008b548557d1e19f473cb88802e7c80ad16026067a80001400024f1e802a0682901a7a80005000093d768098001400024f59c02608ae901a7a80005000093d728098001400024f0008b47180acea0260005000093c0022d4e219e6e80acde02605f44017e14097680001400024f0001400024f012b1c097070001400024f0008b40005000093c00dc802c1a20022d002042001c916 else 0x7ac0b1a65cd68a046a902402137a43811aa4001eb5a61d60896657202e001eb007cb0001eb0080364180ca7002f6500a8080ac06daa0289240005000093da000982d0180b9a70001400024f65a0260005000093d950098001400024f37018e4100bb2202b920098001400024f000141900098001400024f1101a2d68638235b83b00bb0a02b8c00981b1280005000093c8980ad4a02608ce70195200005000093c0b5080001400024f0008b48480a96))) else (if i<33 then (if i<31 then 0x3219990001400012780181183a0f188c176041818044aa03b01d19203710404405e640000a006203a31006c094090169d09a95c601400c0005000049e2e60330d40440958801690ece55c20002800024f00895485c02204f028bcccd8000a000093c0603c5dba1d81601d2bac66588064000500004182981feb243b60487081a01d14a0365680657600bc1b011000140001278040118e20db4301a2000280020018de01949d0920350700024f0db0db81c056042828046a917 else (if i<32 then 0x1c80199140220002800024f10e01b90c0220002800024f1c00db9041766f8065a800bc7f01101882003c66006569015256027c240002800024f1b40198ec022059f280005000049e35e0331c40463d4cb8000a000093c0010619e00bc6b011017b1404a2500b5290153d5ac15be01400c0005000049e1d20371840440005000049e8bc1761440762e008812e9002b3300002800024f4570bb0112a915404409e6601595400014000127a280088000a000093d1342ee2600897 else 0x3d2e502c825816b740a66501708c0001400012791b0768b301d9840220002800024f2310ed15c03a7e80665e0088000a000093d2e42ed150768a701d96c0220002800024f0a30f1964176284074f680cb7f01795c02203425008beb0000a000093d2a42ee5400881128c03a5c605a1380005000049e9440220002800024f12601b93c0220002800024f1d80db93417648006cea80cc970110195a403d06009f4a0000a000093d2442ee48008e8199500014000127a4605d97)) else (if i<34 then 0x49e00c04602008c0022d001021012a9c00800c001a800105e0047b4000c38001a80023da0084a802b968078a70000a000093c0002800024f00954e0007240273300662c003c120019300002800020c00954e013998036f480a08d0000a0013998046418084630000a000093c00c08c0022d00035002320c0002800024f00602300e0460011680081080954e00200602733000801811906d8a01a005a0801ead00d91800014000127a6805d9570ff99c022045140299f297 else (if i<35 then 0x127808b4102101c92ed323c8c58124fcd48a60800600a097282ec3157b000a0024f00280093c10235d8603f400140049e28808116840420418022d09f680140049e30809808c08b42021020c011684fb4bb0c2283109515cb4f14e00500127878240c980050010612a9c03506de95046801400350018700280093c3023022d00d40061c0350005011 else 0xd4008a0c0405606daa0512482a71c000a00024f64a624001400049e08d6e16c05c1b128000a00024f6b134cac006000a00024f00c08c00724720b5068cd0505709c0324d0170202b036d50289241538e0005000127af93121078600050001278235b80f01706c4a0002800093d974d3050018002800093c03023001c90142d41a3341415c0100c80405c027100e4460212a02b9681e29c000a00024f00028016a1c0bb4c0005015))))
private def operationp36_42 (i : Nat) : Nat := (if i<39 then (if i<37 then 0x93c1680d8e603215801802710071e30284a00b6a968f6ce0005000093c0af460001400024f002046001eb0ea03202fe801c41c0005000093c010118040460a88300040c0005000093c010118040460a88300040c022830001400024f002046001eb03a0364100c8001400024f004046020118007ac0180d89203200103002710072030285a00202b0001400024f0080ac0005000093c5f8158001400024f01acb8025eb020c8c06f4a0001400024f16 else (if i<38 then 0x127a70b120d09408beb004e2008a0c000a00024f0002800093c00206009c402400c08a0c000a00024f35c06c001400049e5100d80081823b8c14bd00238c0002800093c1c0f10d80e8002800093c180f10b80ea5406c2a00601388000500010600040c000a00020c0380740040c0450600050001061741fe0801d5c00d80028000830830ff0180ea0406c0040c03e5800050001278f80320d8d6084036d549c23c0c04bd60005015 else 0xaa96026d280002800024f00102300049000081801e67000e540001400012780081180024800040c0002800024f00602301a1e203808c0881180045a0040420010600022d00e03100603e02807c001eb000418012062009e600080e800248005f9c00bf38060ea00300ec4c01a005a0801ead00d91800271005b81809b0a0000a000093c01141808d29016ad400014000127801ac4811a5202d5a80002800024f00020600014000127800ac4800206020e0c00ef500005017)) else (if i<40 then 0x93c076e4013b280280180014004eca00403a001870096a00262c01bdac085670001400024f0020460600a0001400024f34805608763005f9c0005000093c0101180404609a8400061c00fa4000490033e8012f340910c432fe2000500205280080e813cb00978b0001400024f0183a80005000093c01011b14056001eb0183a8025a80130b40912c414fe202001800140081aa00a03a0005000093c01011af8056093e702cd90001eb004f300012416 else (if i<41 then 0xa00e81b8ba85202680005000020c05082680005000020c00600e81780b8170ba84d826803c644000fb84c00180005000020c00180e8130ba84982680005000024f0020118051ae8ef015806a0e00024f358015800050001f2c00094500200d8001030013040ea9ac800945003c643fe8fb84000180202b006daa0083c30089c700005000024f0001a80067a800005000024f00022d00005000024f0001c9008923001c440379ff8009450025a80023cd0000500023cd006cac10cabc80005018 else 0x101080020c00022d07181880005000024f00201180201180281180022d000187002ae4000801802f23035006ae6006800b41001ead006c8c008383003c644178fb9142c4800945006268009f2938acc880005000024f006d2f02d00b806208003009003009006208009f093764cb80864300005000024f00a6a30278ba815001800945003009007128008c6700005000020c02380b8230ba859826806c082a623980300180005000020c01f80b81f0ba8558268033e800728700005000b6e318)))
private def operationp42_49 (i : Nat) : Nat := (if i<45 then (if i<43 then 0x1a1580ef940405600050001278080ac0be8805f850002800093c000a00024f00808c008b404fca050018002800093c0202301811800c3a181f2055c80080181791801fa00ddce0212a0002800093c030230022d000b300bc8c109c601e870002800093c040230301180116804042004180022d3e80c40ab9004254084630002800093c03023018118011680061c055c80614504c76800140044c6758018002800093c030230022d15 else (if i<44 then 0x10bd02120c058a22ac55a803c9001ae9d5593140005000049e05e86600c08c0022d0014d300ad1002fa2007405000f520001400012780101180045a009598003d48108018000a000093c0780ac0181180045a002522014028007a900dc9002871cef66140005000049e01a4b80482e403c8857f26901e0060002800024f00302300604601408c001a800030e0006a00182bc068ed01419c00617a0082e648806801682001fa00376380202b12a51300014000127802f2317 else 0xd8d63f4a4e003d4803c885cd269017a9002f72809e863a999300014000127800811804acc0d6a520002800024f0010230006a00354700e801800f5201b8a0050d39cd4e48000a000093c00408c00187007910b764d201dc28c393698600300014000127800811804acc0a601e0002800024f002023008046000d40bb87480d51c00093c1282f424807804056001ea4041e1803c885ae269020f0c06000c20bef8000a000093c00c08c051b783c14700a01400c2f41c85797)) else (if i<47 then (if i<46 then 0xb800d0001400012781d8158b44e90721862c82f403ca90b000d9be51e0d000c01f2c0106c60240060c20840005000049e05a056298514158618a40bd0193a00441480005000049e017d947300340005000049e000724012c3005ea40987e112ea52039f284ab9d8000a000093c00808c001c9004b0c0001400012780101180039200961804030c0785880e0c30001400012780181180a02b000724000d40001c90790b100a1861f82f44f006a7900d8aa01a005a0801f2c17 else 0x7e0c900c02e2b80347b00699f00d55201b13003400b41000e5400d1b4024330062080000a000093c00106003ca950728f007ab401cb289e94b8000a001b33c029918338648e0011007ab40310400005000049e1b602202f3202fac58000a000093c000e482d864806003000140000e482b8648d00c319e02200395006dc901441080939600f960064e800beca000140001278045a30000a000093c00408c001a80c00bd020f8c2f8ba40b1244b9ad10078a4035e425da8197) else (if i<48 then 0x201901c0060092600300c8000a00524ca00800c08891802596004024080fcc1181e80201900061c000d400078f0010170049300709940d81e80239803251600400c0122b001dd002a29e050a2409820802017000598000c38011cc00e28b01a082008a6803d0c007dd40046ac000280038028062c1004aa401ec7003da8007b9000208a00020000b4100c00d02e01a57c0351a006b8300d002d040d00344400699c00d4fa01b0dc03400b410000a000093c3e80ac0406997 else 0x6e265da07a08e63594581003048ac0774338a7e6289ca0820805c01660030e0473180a2ef8208229a0f4301f75011ab000a0b200b60b0412a907b1c0f72150114005052005008b414084b877a80e3901b201060022d480d9920621407c607f9a0ed5c1c200f58020c420312e1db000cc807ea40eb681be00e48126d020032824a0976091f48301b521f600d4001c90105e020bc943ec005013)))
private def operationp36_49 (i : Nat) : Nat := if i<42 then operationp36_42 i else operationp42_49 i
private def operationp24_49 (i : Nat) : Nat := if i<36 then operationp24_36 i else operationp36_49 i
private def operationp0_49 (i : Nat) : Nat := if i<24 then operationp0_24 i else operationp24_49 i
private def operationp49_61 (i : Nat) : Nat := (if i<55 then (if i<52 then (if i<50 then 0x570028022d00810801c9087cc0834609d8153b9b874ec00050520028022d028108b87794071a406c8020c0022d2386ccd8188280f8607f8d07697070801eb0020c4a0188b876c90198807e920759a06f801c90126d010018a092812ec091f48180d9487d801a8001c90082f0082f1287d800500100c870018124c0300c800503d9328100188891812cb01009101f9ba81e8100c80187001a80078f0080b8124c14 else (if i<51 then 0x450d76abb80050758029380d83001800500020c1e07f8100e9080d846ec0934b70ce6800506f8029200ceea8883801800506d002801eb0180d8a00c83606048cb0942a69cc380050688028a7ee0a80be726785001800506580288b6d08dee08bad63c348180c8100b8360604baa07ead0a4a7000505f802800500020c001c908346095a90b2cd00050083465b39b800505a0028022d001a858b9b8a26d0005014 else 0x418000000000008b4000000000f40bc00000000958188000000000b01f000000000241fe0000000007007c000000000f80f800000000000a00000000024a00a0000000001c00c000000000680d800000000160030000000003200600000000000f58000000000020c0000000011e031000000000026bc00000000470524000000008d819800000000000a00000000023200a00000000000e48000000000126d000000000000a0000000000080360000000000106000000000012ec000000000000a00000000000000800000000000030000000000000a0000000000001e800e2fa14401440000000002d13000000000059a20000000000bf520000000000014000000000019510000000000005000000000106005000000000008b40000000001008400000000070108000000001102100000000000830000000000011680000000005010800000000fe0310000000000603e0000000002c07c00000000001eb00000000000418000000001f2062000000003e00cc000000000100e8000000000501d00000000011e080000000000028000000000049e1000000000002cc0000000000ca880000000000fa70000000000252237)) else (if i<53 then 0x468481f1a8050b7001c9000280001400a8940806204834826b24000a0b18028011682920808f04077a2000282ba00a0045a01010801060008b55803100bc081d40800141540050022d02cd1011e0806544070e604dd58001414c005059a20002829200a0045a01810828084008300045aa181880c07c0a03e003d60020c4f80c67a0660d282080420002827200a0045a0501088c3bc520422c0210005001400c3e036240031380195 else (if i<54 then 0x6b8014008b40302109010801060008b5a80310180f83407c007ac00418d1818e880cc0403a0401d05d450002815c00608f4400166000b300ca88089980608a017d380ea040b344042a502cd1010a940b44c05a2602fd49020060b344042a50157c410a94025f1042a502fd481d630095d808d8e0405101d7158051f0500183863008d2d7c2a7000505e80141c036000a00016601951000141740050022d004084202080c6c2075a515 else 0x210281d5b00981af5abf83800c00141e80050a5a10530282db180ba8a00187007a0800140004180180e82ea280ca8809ed8063810401101f21c1004407525000283aa00bd451b08001800283a200a0c7020a58101d508175140030e00f410002839200a003d609e250248700061c065440552b031d081d4141120c09b2a058b2800141bc005000506e80142918808f44077c2105e4c00141b400505982023d136243e1a0030005015))) else (if i<58 then (if i<56 then 0x492e047c200ca880005045400a0022d00c042050108001400180180e0060020c0008b499017c400620280f800140088820007240126d02218805a460006a005a4601691801001a1413e0884201759408e4f0001400005041c00a0022d004042070108007240126d2261f605a4600c00607b2f0006a00082f0047b43a8018175940100180c20a047c2012804049c1003d04032a200af2003aa10166080878c0166080698601519c0598201a6180602a16 else (if i<57 then 0x4dc07a0100b80ca88025ca012c240410501fb3403ac1016588089a608c0060410500eb0406446015bb407ca70001412e8028001400922f023a3c001a8005a9406f290281b400050020008001a80175940a18601929c0005049c00a0022d000141258028008b400cb08165880005048c00a0022d01d094001a801759400801822f34067670006a0066ac019fa00005047400a0022d02c28409d610001411a8028008b40181080a0420020c0008b51781896 else 0x1a8b8059020101140618701011406187012ca41f083d4cac25680181a93951802823b080af260300361a00c94c02a032a200afa00214c005a94037a80001414b8028008b40101082a0420592200eb8406166019f200408501919c0408501a2b40868602279c07cc8000724099e2008d2c0d05a9181f60234b015d380b00182228805a6602602e09058820b04008018006a0001c90020bd3b81e816162000504e800a0400b8006a0001c90f01f6012cb16)) else (if i<59 then 0xdd20037a800a124037a8018a240700b00df207800d818a24065aa019624010b28b8f9e0680900e9ac0208d5bc64e0686a0e614608c0b3dcff609d4102c6141fd728001416a8028d20369e80a8188a03300dda0b060005059c00a0020c1a802e9a80a8260060005059000a088e202bd980a6e80008305407f83403a2b00d99002e000500008305a07fa3a1c20980e89e0366080ba4402a0005056c00a03b0101640804045020418061a72381c605fe616 else (if i<60 then 0x41865a062cb00cc0406a0000a065200a0011680081080041801800ac900c40180f80601f0007ac0010618f818b1e03300403a020e30000a1184067006b84005119aa40da2806700288cd44c7c01037a2f06700288cc40b7e1dbd4a3906700288d0e0a9524033a1b02900288c01951000f4100741600d81801b03003748002d4a005a94060d9400f410000a001a28600b528031b281236500e92c025a4801f4e001e8200d99c033360016a500969200d81800b52800f4117 else 0x5140214c01b82c000506d400a006ab000141b3802800141b28028007ac0254600853005fe601b82c0a106000141ae802800514000506b400a088c2012ca4000506ac00a000506a800a04b29008006001660064a4032e20094080558c00221c01ee6000141a4802800141a3802803d0400887000141a1802800140000a100c0ac0714a0001419e8028001419d80280ea8400145007b980005066c00a0022d0020420020c03200b9881880403e001eb16))))
private def operationp61_67 (i : Nat) : Nat := (if i<64 then (if i<62 then 0x8dac01f4e14a2ca008870082340340a04a03a072a9000140040c1000140040c100028401ee6016bac0208d0001400208d73864e10801800140048aa03c03a0005072c00a0020c7280620208d04a03a0208d72064e0600180928802781000141c5802800284000500008300200e810304010c3800284008870095180190901ac3802c6c01abb8024c2007b18006ab007b980214c01b82c000506ec00a00145001aac024c2009e84000506e000bb7ab096 else (if i<63 then 0x1de2ca007e800b234000507d400a06d8f01b53df38448660060208d000141f180280083006cef00061c024a2009e040064c00590400050000830027e504a6c2000a1001fa000cc11ca38e025ca01c28803ac10104140674700b2340a82c000141e5802809f9400050009f94000a10260ce025ca01c2880660c015bb40005000083006767000141de8028008b40201080061c040e100cc08000a100030833833b780ce00a2300cb8800f41005a940088716 else 0xc38e0109a403bc10065080000a085200a0cc7bc191b0801e8201200600b40800050422005008b9c00400c0258602936100cd08012710027c1000e540078a402f168000504160050008b4000d40041b48000a082200a001168001c9004b0c0046d2004da40072a003c520178b4033930dc2828000a080a00a0011680690d00e8c200f01c714a4c000503fe0050008b4000e480258600100301d18408819c7509f98b06700288c01981000f410074961f852a00b5281e22897)) else (if i<65 then 0x142009308013d08006ab003bd48d261e0002823380281e37d8ca13a000282318028123870326fa003558100018000a08ba00a03a408059c381237d0c8026003558063280ee0030001411500142f0098000a08a200a035570001c90060b500a6fa15c04c1783393913f3620ce005118033420511fb2982ca00395001b4500595e00300401ea300214c43e7030001410f001401fe900b88200072402e108025860042980803de032840001c90000a086200a0ec7bc00f4117 else (if i<66 then 0x800002843e81445b8288630510060a268014400a230066c400e2a4010b60016a505a4b73622ca01c19c168338b10671e40ce6104fcde033801446009288013c080064c0000a092a00b2502940005049200502473a07406c0064c01b0030001412300140c00d8000a00184212216dc780018000a090a00a010048000a10000a090200a03a5080064c47e0a5028d180514400400d80014206212a02c19c198338f30672c027e6f419c00a230000a08e200a0a0e1c1380b97 else 0x4ee1f99da0df3b01041080b8000a09d200a001062738188003d60008313900c67181981800300bb0c0c913400e610303710082b8007b10017260000a0003d8802a44000e61001ec400da1c00b93000f62001ec400398401c34803788001ec403e78601c9500e8aa806a4200040c00ba30011680000a002e00a02187800103002e8c011b31300704001030022d000271000ba30009c4003173005d1802870400103002e8c0152a0019e94054a80047a500271000ba30054a817)))
private def operationp67_74 (i : Nat) : Nat := (if i<70 then (if i<68 then 0x2000e40047b452c267001001818047400493007a005000050017000ca4a4ca07603d012091816048c0e607a52003d00180c815006400061c00138800228314687e40006a0000f1e00080b8009260a2a4ca51403d2898378000d40001e3c00101700124c143899408624650c03d0011cc1428a2c01200600138800624814195f400bfa00000a0281802804c05ca020de0024560009c4001141801ad09088437000ee813e853c9f20de001dd027b8a780b03b49ea5120013880045e313c911401170c4f046100228319 else (if i<69 then 0xa40030007240093685e81c81512513e24a0002822095780041816e00a26807c0700188100316607202c06c3f00d8000a015e00a004e203d001804506ab23f35601bc010018750030027101cc00c0380c80bb4c14694a000d40001c906d12313e07a02ec30030018003500247bc009262a381e865019008a0d511ce6a18fc8003500007240041784881c8023daa7a4ce00400c0124c08c0050001414e09944481e83812310e07b4d00f40c00cd3206f0006a0000e480082f17 else 0x590030b003e0393300020c0fc005b520620a807c1d00f80b942028f29692904077ed0f42058e640600106078802d9e03103e03e2ec07c02283000418b32062068ad405ac801499401e43400106072802d9203102603f6407e40020c0e0005b1a06203807c0f00f84f0ed0d803f6201bc0020c0d8005b0a06201807c0b00f8590ed0c803e2d807c001eb000418afa06209c07c5880f80135eaf229208c2645684cd7603304003a1a43ac5480e8000a0ae200a06c00c3380b97)) else (if i<72 then (if i<71 then 0x4130018000502f600289e8028009c4084001804b6a2f3ab780280180020c2f201884700f88080f802c0900020c2ef81886095aaee92280600180020c096002aec81882d00f84580f86595a80020c093002ae981884300f85a00f802fe803100180020c2e681883b95a82f00f807107009a0200b08100020c08c002ae281882300f80020c08a002ae081882100fadf90e807801805c6100a4ea00208480020c07800f80816a00020c00020c083802ada01881a80f84a80f86800f87300f8033c718 else 0x3d60221d601006c006cc0000a00020360240580784a0013880700de00028311802e227872e69fe004e239616ee1e06f0600de004e20050a80000a0c3200a025b5007547000418c2a06201007404122008bc62c68de0285400238c00dd160001418300170596e8000a0c1200a05151800e82005fd0012fb58116140005001031400203a027a60000505fe005bfaa42000282fd8028003d600061c02a85809b0a0000a0bea00a0041d40198a00506fbe205a00c0b56b00197) else (if i<73 then 0x418cda0623fc0c40100e8002cc00221c037d1802502006056004a32bec20c0005066200536600a00f7300238c00dd160001419700140005065a005cb2abe01ab09750418076c634e10619c8840238c1a40050001419400140016647c7b3000141930014001eb0002cc3361ca000280000c22f814d32e00615c1bc01a01001388008635900c940624863e57d0001418f001406d0f01e0170080ea0741d71b83784906f0001418d001400050632005011830043640b2bed97 else 0xa0d5a00a7f8c0cfe844804bd601921c0326381a9518000a0d4a00a00d350fa822801cc200898c003f4002c8d69e319d3a11202854405b0c013ed6000141a60014007e869608901a2a3a509ac007e80000a0d2200a0010634781893903100203a0182600716b0000a0d1200a000283438028086ce000285a10224000506820053a600a001060e8802e7e03100203e000f581c002e7a0330022a20005099491f85a141cea0de71800c4303780138857e3220002833780297)))
private def operationp61_74 (i : Nat) : Nat := if i<67 then operationp61_67 i else operationp67_74 i
private def operationp49_74 (i : Nat) : Nat := if i<61 then operationp49_61 i else operationp61_74 i
private def operationp74_86 (i : Nat) : Nat := (if i<80 then (if i<77 then (if i<75 then 0x471847e00a0329407f28c8000a0dd200a02050805942238237006f2c011c611a80280ca5001879c0002836f802800206000141b7001516802a2c237000141b60014045c300616b44e46e00081819037ed206f1c80de004e2000f622205bd00da1c003f4001a8a0870e5006a280453e44207280431a000141b10014000506c2005012da8001060b50188000a0d7a00a000280f8a5a80349400061c1185ac007e8005e8600360800e530022c700a746406a2a012f5824a9197 else (if i<76 then 0x164ef005c982e91553e8e58000a002203600028393802804012e4a60e000f5b918198000a0e4200a1400540403782d06f1680de39c5078d837a6c0032580de004e2002243004984e2a00600355803ba71252cd000141c40014023070000a0e1a00a011838001c900d65ce126120035592c84e80774e4ae13a45cb340005070200500072401c0540028e04706f1aa283bf01bd2680190d06f00271000b93042a2a806f10003984017b1800050244005001ea5bc022c0f83797 else 0x76e075000141db00155e8028250050007ac08c017b381980b0fd026742048074001c901d03956607200806c001a8000392030072ab80e4011ed75a26702807a04c0f55481ef5603d0066fe0080640083a80020600d50400866805047806a820153a5d306f4035410000a00153a5d206f401047c5b5ef000100000509c883287206b0920a603814d48800a5d053000141cf00140020c73a0310d20629b80c40200e83d0190ca02e308054009c4004c1600de20007b1006fea17)) else (if i<78 then 0xa786010c9c029e180432700979af52b0e02c00c312c38000a0f4a00a17c014035410000a00b800a00c07402aa4000206013cb0bb80140978b0000a0f3200a019610035410b97bb000141e50014001eb2e44f100cb0800c038072870496e9000141e300156e8028450050007ac10c017c381980024800d50400081bc1825810b56078436000283bf802ad000507000a000f581b002f7a03300803a006f0800e82005dc600cb08000920174d680024800601c0ac6f5608de97 else (if i<79 then 0x401d02473c0008180354100ab58026fac28e73c000507e600500cb0801aa08076a47e27b9000141f8001400bdc80035013037a25d494000507da0050007ac038e080760e00658400e52c03894009c4d0000a011800a01961003541013444000141f300158e802885005000141f200158c80288100500049001aa080472d7c224301c0061ec90c000507be00561e00a1dc0140442400fa5af72d33ee14ac032c200024800d504000280033e800718200e6080271200398217 else 0x580e80480c9bf130800124072b7d8720248000504138029bc00280080c802c4a0038e10039a200538300a9398056cd0076c440ebf9815bf9a1bbfb86aac08000500698028692b59b41e580010340a13a8108018000504088029b1002865002801939802139804139802aa41ae2378032c20017e70081280001240604ae800103401825803b2c0000504000029a88028001c905c01c8001a81a681e807082000de1000e82002aa40001240584ae803541008e6f0030090000503f800285500298))) else (if i<83 then (if i<81 then 0x9491d8000a10007e8002b240022c70000505bfa4a891044802c4a1db9c68056cd00005008e8028000504300029d88029d806e8017e70001030000500000c242c83a88980185203a909801cdb801800945000de1000e820017c7002ee300235a8017c7000050002ee30048ec002a29802ee3081ac6802aa4003849003bcc002ee30017c70039cb0037680020cf000e8207c9c780005041e00287b00280380e80a80d82300c87911d80005041a8029c30028001eb02007e87635580005041780298 else (if i<82 then 0x2000028044040000504558029fe1708b21708000504538028044441fb93080012403f8b781b03ac5083a83e03a8009450d30da8007a900262c0ab16c80005044c80280018700344c0a896a8d384580262c1f28028a6970805c010a5bfe8000504470029ef8028278af8a326a8a286e8a216c800050443802804444008f4300428e09f06e80012444083a89d80184683a8009452448d28023cd1e699089a9909e598d8007e8001e8709893780005009780289711d896844800050095802801a4a18 else 0x47703a8d400185783a800945002ee3001d2e002ba4003849000e82004eea00005021a80283203180288b2190e980064c00f83a82003ac6e03a8cb00185203a800945000de1000e82002ee3000e822131058017c70021ae00072a00346d0c518aa71989c6684b8000504658028c28028c238b8c191d8000504630028022e7006d6f0121bf8be91d80036400026f00072a00262c034aa580262c20680280005045c80280005045b802801fe900104ba031308076210033420468b780880180262c18)) else (if i<84 then 0x4972e6a3fae58f3a0c80356100005023d8028005ef0010428f0a638000400000c20ef0368000a101b02b81282b86d02b8003640ec0ca80902a8005030190c48000500000a123483286302b8003640000a10680fa86002b8000a123103286202b8003640000a101202b80b02b8000a10180398e18008005a80000a100094500483a80c03a8de8ca8005870018e82288ec8128d7a278d7b088c0800945000de10071cd802ee300060d22405680384900060d0020cf2221ad80c20a80f83a83983a98 else (if i<85 then 0x145002f030001660234db8032e20010018042ef00194925c0cc801ee6005aeb4b1a668030018000504b000281d2aa800124003561005dca4adbd68000504ac802a55002802f0300100180012400062f0010ed003561008881a511209051208000504a6802a4f0029030028128028031208032e200200180604a4a2b3680604a0035610060aa249b1d806f842488418fc84180005049e002a468028fa80280a0028068418008418032e20050018042ef0000504990ada41a0980012400014518 else 0x801803561133a63cd595080c801804de400828d4d3bfaa7c3da80005012f80292f413a7a3da8000504d0002a7880292c80292c18080356112b1508000504cc80292998080014512897d8032e2000801803561126a6380340a0358028072a90000504c6802a6f002923002808b0d002f030008018032e2000801808b8d00b32e004e0400826c0000504c000282d00282cc128000504be002a6680291a80282a00282999f8035613a59388000504ba002a6280282699f800166115cda91507b98))))
private def operationp86_92 (i : Nat) : Nat := (if i<89 then (if i<87 then 0x67b14e84884195381ba9e81b84281b9bb801b1a801800887002ac415029685fa978028ed007001803b4314d91e94d20e87321580254629726185b2aaa961a794a003802c6c294802ceb16d80a00180534314738099128b8000504e8002a90802a9016285416285396d8000504e5002a8d9628519628032e2001001c1684880356104f3b993ea6380302b13d80280714a0000504de8028001240093a50035610095040000504db802a840029380028035610000504d9002a818028001450032e218 else (if i<88 then 0x358108403d97383d973248882a648000400000a12f003289e039970000abb00081e82d80088709b8e7984985805841ab804196c0418220418008871818aeafe9658128a5ab484196884182a04180072a077002801e2900e84180088764fa87afa0acaaf84183f041aae84b803823000887043041aac84184194c800887385afd802c6c2aa002aa99508000504ff802aa806a86c1628033420038388348bc86a004af68ac801841aa404184004180184100088767d3d3aa184184604180088718 else 0x1e87005b2c5362868030018000505348028a1ad881f2d8803581005deb5323f180770400a54d00005000358100005052f002ad780280358100005052d0028182ee803302001801898844816053803581529937986937896137800050527802ad000298400289380280313780093780330200180180f11480e853803581522044aca84497e84488e04480005051f802ac800297c00288b802806844802844801a8a1798d8ac48d8d1b0d88033020030018051148869148040cd96fa6c80305398)) else (if i<90 then 0xc4824aff824d56024803c2e0000500001030c1a00d538258c0ae38000500bf80280012455102480342b1ad8028072ca03ab8280005054e002af68028389a0808dae54c002808dce54b002813d06804a850082ad0000505488029a58028b503d8000501a40029a3c148b341483094f8095246a5cb38144a6d43268800050542002aea80299e80282c002800a68808c4702a94f99c14fae714f80005053d0028280028279a0801a8a1988d8ae38d8801aaa2e28cd800124001aca1958c580358118 else (if i<91 then 0x37c801dfb8018007e8061002802c8d57498c813801804dc40090018e02bd8096c3008aca0000505708029cd9639cd04480005056e8029cb8029cb163d6d2bd80005056c0029c90028d88029c81638053630551638000505688028d58028531638000505668029c38028d30029c29638d21638d198c8000501c08028d00029bf9638cf16384c963800050560002b088028cc80284a0028cb9818491818033020070018479148c916b8468cd8c80448c7a6c8450538001240441819b599c84302498 else 0x7e859682288180180e809880808b3d84e9f184e87f04e8036c300730d0007e80488448000501ee0028fdb979ed39787a84e9ec044d8e16780f28084316780005058c002801a4a1e88e28001870140d1801a6a3320df8048448049a1011846801a8a1e40d8b2f0d88018448708089e20048017810055cc5832b2ee33ec8028018007e85810449de04484b044805b4b5e09888084440007e804c844838bd58007e86df169d7b84484d8448e801d9d781dd7981d84201d87e801939001a0f80198)))
private def operationp92_99 (i : Nat) : Nat := (if i<95 then (if i<93 then 0x2807924107a0f25180105380080780004009f80480060d5b3056a1e9a491f8568036e509c80ab599a58131a58459a58007e809a002a0b856dad844a0a84483904480400180005020880291800289580289500a916808a060078000505a7802b50002914002a0d0e68007e820284491204484e844802ba408e809b4b8c288d85288d0dfb4a04488c055da0106b4880182910688a00990b807b468048006ab1fa002801dea5fd2b488698780005059a002b42802815140806a6e59800290516398 else (if i<94 then 0xc29a18221a1801bab004248020bb182020b81f807801e48005b6d5d2aba80400181d2ba80005022e00281b8ea93d2da8baada81a007805e0c5cdc118076855ccbdb8000505cb802816aef8160078000505c98028148ea8b42ef83123e813007dc714d93414d8000505c5802b6e002a2200280f8ea80314d802f630020018ad91c80d054dc111c80332200b80780b05380a807dbe845a1b84592b0458000505bc802b65002a19002806802803045800845801b8b3620cedb88ce803a1080332218 else 0x16484584200181d8458016e10007a900306d5f418b83f18b80204bdf284595f84581e845805bac5f0c0f8084245efbee8103ee8007a924b98bded84582304595a01fdec01f81801f86700199b001a6d801e318018007a90000505e8002a450028328029541828d198283118280344c0072eb02fb8ca4138c8000505e28028cd9a182d1a182980882c00780484602b16a8093c523c56ddde4b4811cb4ddd28e8000505dc0028271a1808cc802600782596aa3716ab8216a8000505d800282300298)) else (if i<97 then (if i<96 then 0x10f168800050616002bbe80286080280c80280c0eb80b80985e8088fe007e1204bbba84b97e84b90e04b80005060f802bb80028fa002859802805802802b840048098f79239790d08f6a83802855e0a1238018098548088f40078000400007a93ba9a38118a9e06045a6304597284585000181b84580064c001dcb00d045a5f9a684d1a680005060080284b80280600b84a80a8ea009ba7052a5b052848852803643047852969045dfb18680aab381a1868007a93b80b080a0a9df8045a5504598 else 0x29485682e85680005063580288080282c80280072a4bbaf18058abe3284bbdb04b99f04b82900180e84b801681005bcd0083a462ec0e808c0e80072a62d04bbd584b81104b922821bd4021e2a82180b02183400191f0019bc001c04001e3400180072a19400280346d00005062500281c80986f80881b98aa8098acbe18980005010d00286c80290c1a281800986b008801e29005e2d00766661dbfc80005061c802867808907007800050066002812002811809864808904007e18168bc096898) else (if i<98 then 0x1428028a200284e00281c802801002ab2007800050653802bfc0029c000293d80289d0028490028178028018029bd007bf80048000402ab8048016410b1023938023aa9823bf4823e4b02380482381a0018ac80193b801abc801c0e801e4e0018006ab2a4002801dea645987bee187aa218792f9878a918780005064280288d80283980280800288c00992b808e3f84ebe804ea9c04e92984e8b104e80005063c8029278028870028330028018028858099250088000401a600480060d3e085698 else 0x4000004001580181a80182f8018b38019538019d5001ac4801c0f8018000a14e1032bf4035a3a83997083f94e8009d0000abf800c0a80080004000c8018280018580018ab8019e1001abf801c0a001e5d80180060d65c056c04856ab88569c80568ae8568518568250568000502b58029c500298)))
private def operationp86_99 (i : Nat) : Nat := if i<92 then operationp86_92 i else operationp92_99 i
private def operationp74_99 (i : Nat) : Nat := if i<86 then operationp74_86 i else operationp86_99 i
private def operationp49_99 (i : Nat) : Nat := if i<74 then operationp49_74 i else operationp74_99 i
private def operationp0_99 (i : Nat) : Nat := if i<49 then operationp0_49 i else operationp49_99 i
private def operation (i : Nat) : Nat := pageRead operationp0_99 i
private def rawp0_12 (i : Nat) : Nat := (if i<6 then (if i<3 then (if i<1 then 0x4021c086e0106030f00580a758020c0c3c00fc302e004d825f0021c21b801060c3c004b849e0022c86b0010e21b800830c3c0024c47e0010e43700083187800270c5c0010661e0003e19680c306014021809fa00c306050043026e801860c140061830a0008645d0004316a5160001f2478001390dc1800484b8006e41983001209b001f902f06004813e008e40560c012028c0279009c18048030005e4015605f200578339001661bc8006c1824001767f2000b8309000019fc8000070e0b0c000b0461800582186002c10618016080c300b04030c058200c302c10030c160800c30b040030c582000c32c0800116a020004350100010d804030c040200030e0010000b00010000a1 else (if i<2 then 0x4af0660172ac0bc05ca3009c1726c007c5c97000d9724c004bac8f0009371767e005c5986e01715e0cc05c5581781713e008c5c4b80136b1260025dc2cc370170af06605c2ac0bc170970026dc0bb3f01702cc3705c0a3014eb027c028dc0618116b01767e05c05986e17015e0cc5c05180a7700c3045ac02ecfc1700b30dc5c0186116b005d9f85c01560af70030c45ac00bb3f170018645aabc198016a3009c05a8300030e9f004605a6c007c16976000b7a5c003616930005c5a3c0009968b7000b3a2b0dc016883000c3a1f015816859800afa1060030e82f86005a0af002ae821c010da0830030e81e003e5a0580136a8156013aa0558029e80a700a3a020c030e8058051aa0146027e80470c05a2 else 0x401860303f006180613c01860066f005e45833c01383030f004306c8bc00c30183f0030c0197c00af060cf002b060c3c00865c24f001860193c005e0c30f0010c4c8bc00330630e8ec000c2ba1f015830286e001823a0f86002fe833000c23a0cc0006be82712602ba05e0006ae80ac01817a01f0c308e804e00c17a01380068e8015c30bfa00307c0be800c0f833a001f91f0e8006c0197a000b8064e2b330c0058abc6180162a3030c058a7c06181629b00c3058a5c0186162930030c58a3c006196229c6180588a30c3016226c0c305889300c316214e6180588518c3016213e18605884980c31620a330c058827c61816209b0c3058824c0c316208f018658809b30c162012e6185880498c3162009330c588011e6196143176005850c2ec01614300bb05850c002ed612ecfc005a6)) else (if i<4 then 0x40106219678020c186af003c15e45e004d8b88fc009b11e27801268623f0024c479fe0045838c3c00835986f800d3e030f001827c61e0022c1cc3c003518187800628c30f0006a7061e0006ab0c3c000c559878000d5e30f0000d6661d86027c023abc0056187558013830e9b04b800fd30c00c01ba6180060474c3000609e97093000dd28c027060a28c02706144e04d80ae86c0f0061d0b916001ba13825c05741b22c007e830c06007d061806013a0c300602f418600606e82ac0bc18504e12602ba09b06003f413060030e818603007d030c03013a06180302f40c300306e81860030fd02f04b833a05c18018740ac24c0be81388f015d02322c027a043438017408612605e80c301807d018600c17a030c00347405f80070e809c8b015d010c8b00fa021846127403704b8ee80460c061d008623c13a7 else (if i<5 then 0x410604314f820c04328f030045861e0600458c3c0c0045987817820c2af02f00e136e05e00728dc0ab27013f815612605f02ac09c47e055809f23c09f2ec16f813e2dc2cf027c0ab53e04d80b8c3c097093067812e04c30f024c0f061e0458380c3c083043157810604329f020c030cfe0347800c3c0608f018780c023c30f018023c61e030023cc3c05c15e12780ac20c29f015820c53e029c8c09bc05384982f80a3013f0f013602e61e02605588fc04b813187809311e0cf012607861e022c1c0c3c04184315f80830432af0106030d1e01e029c8bc034980187806093030f00c024c61e01464580fc027106147804e10628f009c10651e01360973fc025c09987804988f0df009303c61e01160e0c3c01e055917802e2dc24f004d825e1e00970933fc012607987802308327f00460392ee008b070c3a7 else 0x44d80b8187897026030f1262dc059e24c0f00c3c458380187883021829f106030c09e20c0430a3c41804313f8830030c4f1060030c9e1ba0c00b3c370d84e0b86e11b30170dc1b1582e1b820c0b3c37038049b86e03809770dc041859e1b807026dc37008316786e00832cf0dc00714ee1665e00a7c2cc8b001f859813607f0b3013e11e15e0055c3c29c011987851803e30f09b017061e12e1660afc25c09818784988f009f09303c061e1062180b3c20c10c157841815e0cf083021853e106030c17c20c05986f841808628f08300c30be106006197c19883015f833038093706603812ee0cc0418afc19804195f8330038a37057958051e0af22c00fc15e12602f82bc0ac26b05781360fe0af00ac8bc15e01464f828c04f8ef04d8b7059e09b0b30afc136097067826c053a8f04988f015e0830860afa7))) else (if i<9 then (if i<7 then 0x4030d36097c030c4988fc030c4189fc030c2c49ac030c20c9fc030c1069fc030c0e24dc030c0725dc02ecfc45ac02dc20cc3c02bc830c3c01864988fc01861069bc01860724dc0166418c3c00c34988fc00c310697c005dafc5ab0c10600bfa8b0012e93a83010c0a3a83008609fa830021897a830010c93a7c028c09ba5d9b800afa5d8498017a5d8051827a5d8029c2ba57800acc3a5580138c3a5380230c3a51803e0c3a4d80b80c3a4b81300c3a4797600b7a4583800c3a4190c00b7a4182180aba41810c0a7a4180860a3a41804309fa418010c97a41800618fa3b10600b7a3b08300b7a3b05c1385a3b04180b7a3b038024da3b02e1585a3b00e026da3b00830b7a3b00418b7a3b0020cb7a3b00072bda2dccc00ada2dccc00aba2dc8b000fa2dc04f823a2dc01988fa2b16e00a7a2ac009cc3a29c0118c3a28c01f0c3a8 else (if i<8 then 0x40f8330301756e28cc3016acca318602d5989f18605aaf27c30c0b5464980c316a7c2cc5782d2ac5bacc05a4d8b70598b45b89b30c16546af06602ca316e2cc0592ec9f0230b25d8af330164bb13e0462c97614e1585916e28c270b21ba8cb3016436a706182c86c14ec30590ab09d860b20af1464e16410e2ac15ec809b1730c5900dadd860b2009accc3162c3041805dc55601060c38a9c041818714b8830030e261841805bc486051853a88ab020c1871146106030e2186083057c42bc0830c388538418187109f20c030e213e014645c42189704da883c618049b1078618093620f0618126c41e030c24d883c030c49b106188302ae20c30b024d441861360978830c0e049b1061812623e20c300e136c41706184da882e030c9b51055841830e208625c26d440c301c25d8818601c4db102e0c309b6205c061936c40618830a3880c309311f1018610628e2030c10651c40559060c3ab else 0x406c1843861e0353821828f01a3c10c15780d1e0218a3c068f00864fe02b41827c8f015820d3e47809b0721897c04d81330cbe025c4c1630f012e0e21927808b0710cb3c03e30cab53e01f0c355a9f00da0c17187806c5b8b88fc0360c21c61e01a4c8602df00d2621816780607c2cc9bc02e8309861e0136c30065f009b0761817804b9860193c025c4c1661e012e079864f0093058c31f80458390cb7c01b4182e61e00d9762e23f0069710c1678034b810ca7c01805d6661e00ba0c2630f003c5e5d85b80174184cc3c009b174385e001a8c432ceab00271767f5460138019ba860ba1c00dd4302322c09e93e0138034749f00460193a433609700fd17806c21a8e8ac4781782745612605e17a28c02700c9d13e0138068e88c0f010d2f43304623c37a1588f02f09d0760973f06e82ec0601e7f41707010ca3a0ab02f00c9d04c1808628e8260c02193f40b830218a7a05783300c9d0219311e05e80b30dc032728b1d8007b7ad)) else (if i<10 then 0x42cc0b83057e15a0c02730f0ac20c13987855b0c01817c2741808c61e1388304630f09c20c2318784e083118c3c26c18600cbe1360b06183f09b0172196f845838860b3c22c1c21857e1160e0862af08b0702194f84194601397c20c561f061e1061787c30f08306e1198783c05382ca3c1b4182e061e0d86e0832cf06683014e578330d94e097c1980d1e057e0cc0069f2bf05d0613018782c053838a3c1601460e4fe0af2b026c7f051806cc33f82741808cc3c1388304661e09c20c2330f04e08311987825c4c160c3c12e0c300c9e097026432df04982c0c31f824c0f10cb3c12607830d5e08c4183e30f0458384315f822c1c10cabc1062f11861e07c19841a6f03c0ab0594f81b4182e0c3c0c8b43005de064582182af0322c010d378181702ac93c0bc419360fe05e08328c9f02e83098187816029c1ca3c09c418519fe04d81e30c4f025c4c1618781260790cb7c08f2186e16e0418dc2b30f020c662718780d86194ea3ad else (if i<11 then 0x4761260785be3b08327c08f1d82e14e1278ec1060af33c760347805be3b0006a72df19883015e7f8bd0600acc3c5e3b083055e2f10602b30f17820c159878b73300a327c5b83802cc5e2dc013832cf15a0c0271878ac371060a7c561b841853e2b08304e30f158300871878ac106138c3c5381182c61e28c0361867f13a0c04618789c418230c3c4e10611861e26c1c08625f13602e2196789707010c93c4b81e030c9e24c0f01868f1188307c18788b070430abc4583810c53e22c1c04328f10651804e278830cc118c3c4185581789e20c1b82330f1060cc1f1878830431589fc4180ec4f9fe20c03f13f0f0f81563612786e83478013c3741805597e1b89b0172cf0dc4b83166186e25c098b3c3712607859e1b87cab026f0dc24c0f16786e1064f823c3704c28c47e1b81314e23f0dc08b4384f86e034780b3c3701065597e1b8006a32cf0da0c17018786c184380c3c2e0af02655e1665e09706f0b32f013e478598380578bad else 0x40c308b4387f02cc3710697c09f057832af018624c47a3c059a0c2630f016645838c3c057a2c1c30f010d460724dc030c831f25f00b74184cc3c02dc8b0730f00b345838c3c01868b4384f005ba2c1cc3c01565d832deaccbc009cc3aaf2b004630eaac9c01f0c3aa72300d830ea5c098430afa9702604329ea4c0f0430aba9303c04328ea2c1c0860a7a8b07010c28ea2c025cc30fa8b00499863ea0c3e1300c3a830b70058eea0c230980c3a8304315827ea0c10c2b09ba8301982e30ea0c007e49c3a660c008730e978300438c3a5d84f80c08e95e56008cc3a560c021c30e9564e00f8c3a5581381e30e94e4601b0c3a4d8b81e030e93003f0c5c5a4b8130862be926078430afa4981e0862ae9260780619fa458382182ae9160e0430a7a4583808628e90627c0118fa41851804e3e9060558178fa41810c2725e90602bc198fa41805986e3e90600ec973fa3b41a3c004e8ed0600af33a3b26c05c2de8ec4b8130b7a3b10627c08e8ec26c05cb7ae))))
private def rawp12_24 (i : Nat) : Nat := (if i<18 then (if i<15 then (if i<13 then 0x45984988f0df15e20c1f0c3c5783303893715e08b070c3c56432dc116b1564981e0c3c5581781c93714e006ab0c3c519160e030f13ea311e02bc4e21966116b0c312623c23c30c45a1c06f0c31069701bc30c22d0e07f0c3045a1c23c30c09311ebf0c3022d0e27c2f09f0b30b70bb04988f3fc2dc24c478ef0b7022c1cc3c2cd0603e30f0b325c098c3c2cc4981e30f0b3045838c3c2bd2e04c30f0af1061b0c3c2bc19841a6f0af0660724dc2ac0bc41a5f0a74184c0c3c29c8b07030f0a3458380c3c27d464580af0795e0cc24dc1e2cc370937078af06624dc1b828cbb0b7066458478c3c1868b43804f06191687017c18622d0e06f061822d0e23c17612623cff05ba6c05cc3c16e4b81330f05b89303cc3c16e08b0730f059a5c098c3c1664981e30f05986e20c9bc1661b81c93705783310697c1564583830f053a2c1c0c3c0dc8b08f30f030d1687013c0c322d0e05f030c835380fc0c31e09322f030c45a1c1bc0c3106a704f030c24c47a7ae else (if i<14 then 0x45186185893589f061841a6f13623c0ab4be20c2cc498c3c1605593ea35826c12eb330f04b849abc61e09311eab0c3c11687518187822d0e28c30f045a1c28c61e055a9c1069fc0970935998781168753830f022d0e29c61e045a1c29cc3c04988f59987808b43aac30f01168715661e011687578c3ac329c028c675864d825c09eb0c9311e00fd61826c12e33ac3025c24c67586024c478ceb0c01168719d5b826c05cc3ab700458398756601160e30eabc04583861d5581160e0c3aa74d80b818754e08b07030ea9c00355861d51800d4e0c3a9745838018752e008c41a7ea3c0d260061d30c4b849827a6189311e0474c30a3013ede98613609717d30c24c47827a61845a1c03f4c3041adc06e98604988f17d30c024c47b7a618045a1c5f4b341804e30e956179f822d52ac1069f02fa51804e20d2f49c432cc116a91e8c027126d218538ab093a30c4988f04746188b43806e8c3045a1c11d186024c47b3a2e2181668b545b824c0f30e8b701160e61d166830118c3af else 0x409a74583818781182c970730f01a3c5e11861e03478ac3e0c3c0607d988f18780ba0c26432df0163b4182dcfe01b22c1cb8c3c01a8cbc3e1878034b90c6e2af006971b85661e00d2e33138c3c00d4e6623187800d566e2730e9f0618062309d23c0bc184c1fa4329c2b003374860a304e062e87c6182300c9d0f8618460193a1861708c0327430c17138064e8563604c865bd08c6184e0193a1186189c0327421971322c06e84325c06c0c5d07986013062fa0f18604c184f41e186130607e82192e06c0c5d02b0c35e0193a02f13160e187403313160e30e43703161e00bc81f06601899b903605e030f2f15d81362ec3162b704d8b9862c4235b94e618585664580479870aac014eb330e1538051abc61c2a3013eab0c385360975181870a5c24d3e030e145a1d260061c28b4380930c385168700931870a2d0e009330e14185582bc4bc25dadc0106af84af09304b987094e0146b330e128c04fabc61c24d825d4e0c38497093518187092623d3e030e124c47827c61c241aac15e0a384834f805192f08b7598041aae116e02ac8359c228c4785989fb3)) else (if i<16 then 0x483015861af1f8ed0603312edf1d8830a32717e3b0faccbc09bc761361262f2f8ec20c2f0fadf1d83e578d849e3b022c1caf33c6d060b8219578bc458382b30f1788302730d5e2f01a3c0acc3c5d061308615f8ba0c2604329f16eb3000c8d5e2dd160c007b3c5b99a2c1801f8b723cbc1804f16e05c1a7c11e2dc0518ac1a7c568305c4314f8ac8b0704e30f1588b0709c61e2ac6c0990ca7c53846218991789c8b0708c30f12e5783300c9e24c0f1b8acc3c4981e2cc374788c4183e186bf1160e3309c61e22c1c5e230c3c45838662318788b0704328c9f0dc9b09309cbe1b87cab1b093c370dabcac12f86e1061793ecf0dc070a3064fe1992623c0fc3c2e830984315f859abc0063e9f0b323cac1809e16647805c193c2cc09f13834785804e831464f0ac8b0704e61e1588b0709cc3c276e04583987845838dc2b30f08b071989c61e1160e1b89cc3c22c1c2194e578368305c432cf0660b94e2645e09c8b0708cc3c1380693119878268d160e030f046dc1160e61e08b071b8acc3c0f85984b833781b4182e432df0360c03abc61e05e1728c4c8bb3 else (if i<17 then 0x430d160eaf013c30c6d0625c23c30c4b8991627c30c4583abc1bc30c24d0e270bc2e21966418a7c2dc458388cc3c2dc368305cc3c2dc174184cc3c2cc6d060b8c3c2cc6c18438c3c2cc068f27c37c2ad2607861afc29d06498563bc27c1462c1cc3c1868b4384c1fc1868b0755813c1866d0625c1fc1864583aac17c186419464e0fc186368312e23c179b04baccc3c16e368305cc3c16e174184cc3c1563b22d0e2fc1464e0d0e0c3c0c32e8324c1bc0b74181b86bfc0a72b06870c3c0a7060eab0c3c09c1abc870c3c0560d66438c3c055abc5838c3c0559783438c3c0558307578c3c02f06b721cc3c02bd662c1cc3c02bc183accc3a9713058218aba8b07660178c3a8b07218dc0aba8b0702189c9ba830d878430afa661b29c05cc3a661714604cc3a5e1728c098c3a5dadc00193afa5d9ba2c1800fa5d9b802ac1afa5d91e660c013a5d91e005c193a4e8301190cb7a4e1061190cb7a4e0b12e0e0c3a4e0831190cb7a4d82c2192e27a4982c1661b8fa458386e09cc3a458383708cc3a4183e30c118fa4183e186118fa4183e0c3118fa4183e030d18fa41823186138fb4 else 0x54e08b0710cb3d3e22c1c10cabd3645838218abd364583810ca7d2e8b070430abd2e8b070218a7d26034b8860b3d2602e0d0e0c3d2600b83438c3d26005c1a1cc3d1e158ed060a7d0cab0bd0609fd0cab0bc4189fd0c4b826c1cbbd0c15e20d2e33d0c15617a0c93d0c14e0ad068fcc312e2645827cc31065799813cc30832bccc17cc304620c4fb7cc304583adc23cc3017419262fcaf33022c1cc3caf06624c47a3ca72b08b070c3c9c618832cc13c9b0668b4381fc9706870430abc8cd825d4e0c3c8c30c832bc0fc8614e15a0c93c6eab09303cc3c6eab022c1cc3c61a4c0f5981bc6192e2645823c61906559780fc618971322c27c6188b075981bc6184583acc1fc61820cab2f1bc5ea308b070c3c5ba4c2703cc3c5b88b0709cc3c5b8368305cc3c599160e118c3c5986d060b8c3c5799822c1cc3c5785d06130c3c5592607861afc5583007578c3c53a4c0f061abc53a0c1710cb3c5388b0710cb3c5385622c1cc3c4d83438430afc461862710697c3c865ba0c0abc3c432cd060a7c3c218af4189fc3c10cab4189fc3c10c55a0c9bc3c10c2ad0697c3351845838c3b4))) else (if i<21 then (if i<19 then 0x4568304fa8c61e2b22d0e12e30f156619168702f89f061a2d0e13c4e08328d6661e25c59a0c2630f12e16e45839878970935390cb7c498af4583861e22d0e06c5bacf10616e931198786ea34f956097c370831669f4de1b4189753830f0ba0c93518187859abc41a5c1bc2b22d0e12e61e13623cbb172df0982bc55a0d1f84b89916ab0c3c24c2dd160e61e11687560af29f08b4383e2dd6784195e97230c3c20c564fabc61e0cd3e9b29c24f057aad061363f82741a3c24cc3c13a0c9312e61e09b4ba0c3c30f04b96e4583987825c4c8b578c3c1262dd160e61e08b43a8c432cf0419669b27187820c569f578c3c0bd064989f4de04da5d061e30f025c4c8b5998780da0d1e930c3c05d0649abc61e02b41a3c4da5f015a0c9327d37809b4ba0c3cc3c0368347a4c61e00da0d1e9330eb0d7a0c02ac67586bc41815633ac345a1c2600fd6192e126230beb0c8314e0ac1f5860ad0609f23ac3045a1c4617d5b95a0c02730eadcac20c1398756e2741808cc3ab713820c4661d5b80da0c1730eadc02e83099875664e830118c3aab0da0c17061d5581789311e8ea9c6d060b818754e174184c0c3b5 else (if i<20 then 0x55eab41808c61eaf1868b43804f55a9d0603e187aac30d1687013d5618622d0e0deab02711eb330f5396e04583987a8c5ba6c05cc3d462dc1160e61e9f01868b4384f4b94e45838187a5c559160e0c3d2e05ba0c2661e9702dc8b0730f498a745838187a4c0f5582bca3d2602dd160e61e8b43a4c08629f45a1d26021947a2d0e4990c0b7d069745821855e8326c4f87830f41829c558798797a0c0a3538c3cbb5b89b01757e5dadc068f02bf2ec5ba0c13e4797616e8309b1fcbb0558795e16e57aad0602330f2bd560831198795a0c13ea30c3cad06029d6661e5608314eb330f2ad4e8301f18794ea31061b0c3ca30932ec3e5be51825cbb1f2df27418146af187938830a3578c3c9c20c51abc61e4d88f0b3172bf2310627d56187916874b8218abc8b4384b88659e45838b709730f22c1c2dc4b9879062325d4e0c3c830fa4d46061e418518b71663f1da0d1e026d2f8ed0649813e9bc768304f8ab53e3b41814657aaf1d91687027d378ec1069f156a7c6d0625d46061e2f4192609730f17a0c0a3539878b759a0c0a327c5bacc068f055e2dc59a0c26c7f16e14e1e5585b8ad064984b8c3b5 else 0x4cd5a9d0603e30f30c971305adc23cbb3f1160eaf06f2710cb31b41897c8c30d160e5784f2194609c8b4397c618da0d1e2608f1716e8b0709cc3c57998da0c1730f15e3b0b1268733c4e219662e8324f1360d0e431b8abc46432dc4583aaf0fadc2322c1cc3c272196e22d0eaf09c5c61a2c1cb3c2330ca71322ccf05b8785c1a1cc3aaf10c97036062ea0c1190c6e1eaba83046218cd1e9e9986c4e8305cc3a6617559381330e939160e1190cb7a4e22c1c46432de9382c4b8390cb7a4e01a4c46432de92e260b1b8acc3a4189f5e0cc463e906146cc37138fa3b07c5e8324c5e8bc76830f84caba2b4187a704630e89d061e8c1f0c3a230592e0e432de86e1f15a0c9317a15a0c3d382330e84e830f460f8c3a1306158ec8729e846cc6d060b8c3a0f0579464e062e8236e368305cc3a08db85d061330e81c1b069310cb392ac760704c18be4432e260b5981b8556045a1d5e30e153822d0eab0c3854e08b438ab30e151845a1d4e0c385461168714e30e151845a1c29cc38453a4c47aac30e10b341a3c498c3841868b4384da5e105ba0d1e24cc38415e9311eb330e1051abc61906ab82b76188b43806e0add8608b4382382b357a0c02730e0acd5e20c09cc382b330c45a1c06e0accc308b4381fba)) else (if i<22 then 0x4ac8b43817599879588b0714eb330f2ad4e458387c61e4e8324c4b90cb7c9c8b07146af18792687178ed162af24c862dd061e53e498390c5ba2ca7c8b43a5c8637157916874b8dc2b30f22d0e971989c61e45a1d2e218cca7c8b070dd4e4b9878ed162dc1b41a5f1da0d1e2ac4f91e3b41a3c29c9b1fc768324caf1464f8ed0603eb755a9f1d820cb34da9dbe368312ea310cb3c6d0625ca32196f8bc4583946a730f1741926ac15e53e2dc2c1acc12e93c56458393ea31878ab30cba0c9306f14e28db9160e61e27c6cb722c1cc3c4da5d061e2196788b43a9ccc4630f1160eaf518f861e22c1d56af118c3c45839669b2718788b0719a7d4630f1160e2ed7e5193e1741926a310cb3c2e15916875198785985835784ba4f0ad068f1362e61e15a0c9327c6cc3c22d0ecc5b94e57845a1d566e2730f08b0759a9c8c61e1160eaf5989cc3c22c1d56af2318784583aac7d5e30f08b072f29d6661e1160e57acc8cc3c22c1c6ea353987826a330d160e2df04583add564e61e08b075791accc3c0da0d1e26af18758622c1cb33706eadc4e458384661d5988db822c1cc3aa309a74583818753645838dc2b30ea6c8b071989c61d4d9160e1b89cc3a9302e0d0e2196750ca70564583a6e9baf55a0c04661d3723ca70608cc3bb else (if i<23 then 0x4ad061e9c28d6661e4e830f4627d5e30f116872356af1f187845a1c9d7acc8cc3ab72b4187a704661d5993a0c3d183e30eacc46dc6d060b987566236e174184cc3a26579982e0d0e61d0baac360d0e432de4930723218dc3d570a8c5ba0d1e24cc384bb13e8b438ab53c21369741a3d5e30e108b43a9d46af1870822d0eab53accc382b75e83028d4e61c15b826d2e830f30e0adc06d068f499870566ad0609f518c382b30368347a4c61c157acd4e08b0730e0aac8b072dc4b987055625cb722c1cc382a755a7c4583861c15389316e8b0730e0a9c2b418974d98705466d0625d4e0c382a324c2dd160e61c12dd061330c4fa6e09568312e9b2196f04a71569b22c1cc382519388b43abc61c127c55a9c8b0730e090c28caf55a0d1f0461a6d2e8347823822ad0649a5c865bc113e8b43a8c432ce08569b41926af18702b761906559780f815bb0c4583acc0dc0add861160eb307e0566af01a3c1398702b330d160eaf013815998622c1d5e0dc0abc61a2c1d5604e05561865d064983702a72dc174184cc38151abccc1160e61c0a8c5b8da0c1730e05462dc2e830998702971563b22d0e2f8149838a71561e61c0a4c0f2b28d5e30e051e14e560d0e187028f0559783438c38145a1d263309c61c0a2d0e931788c30e05160e29c558b987028326c4f861af0b81418a32722c865bc0976ab0479baf0b604af5588b071198702579464e8305cc3c1 else 0x53645a1c9d7acc8cc38546a74d91687578c3853e22d0eab53accc3825dadd46af418971b81619168753accdc178153a6d2e830f10cb3814f88b075791accc3814d91687559b89cc3814d9160eb353918c3814d9160eaf5989cc3814d9160e3751a9cc38130d160eaf59a9c13811f5b8a34ba2c1cc380976ab1f17a0c9317c8))))
private def rawp0_24 (i : Nat) : Nat := if i<12 then rawp0_12 i else rawp12_24 i
private def raw (i : Nat) : Nat := pageRead rawp0_24 i
private def board := recover ⟨17,0x80000500000a0000140000280000500000a0000140000280000500000a0000140000280000500000a00001400002,0⟩ parent operation 12
private def word (i : Nat) := expandWord (raw i)
private def move (i : Nat) := readMove 17 11 word size i (operation i)
private def ok (i : Nat) := checkRow 17 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 48 := chunk_sound ok 0 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s48 : Span ok 48 96 := chunk_sound ok 48 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s96 : Span ok 96 144 := chunk_sound ok 96 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s144 : Span ok 144 192 := chunk_sound ok 144 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s192 : Span ok 192 240 := chunk_sound ok 192 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s240 : Span ok 240 288 := chunk_sound ok 240 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s288 : Span ok 288 336 := chunk_sound ok 288 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s336 : Span ok 336 384 := chunk_sound ok 336 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s384 : Span ok 384 432 := chunk_sound ok 384 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s432 : Span ok 432 480 := chunk_sound ok 432 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s480 : Span ok 480 528 := chunk_sound ok 480 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s528 : Span ok 528 576 := chunk_sound ok 528 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s576 : Span ok 576 624 := chunk_sound ok 576 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s624 : Span ok 624 672 := chunk_sound ok 624 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s672 : Span ok 672 720 := chunk_sound ok 672 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s720 : Span ok 720 768 := chunk_sound ok 720 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s768 : Span ok 768 816 := chunk_sound ok 768 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s816 : Span ok 816 864 := chunk_sound ok 816 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s864 : Span ok 864 912 := chunk_sound ok 864 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s912 : Span ok 912 960 := chunk_sound ok 912 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s960 : Span ok 960 1008 := chunk_sound ok 960 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1008 : Span ok 1008 1056 := chunk_sound ok 1008 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1056 : Span ok 1056 1104 := chunk_sound ok 1056 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1104 : Span ok 1104 1152 := chunk_sound ok 1104 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1152 : Span ok 1152 1200 := chunk_sound ok 1152 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1200 : Span ok 1200 1248 := chunk_sound ok 1200 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1248 : Span ok 1248 1296 := chunk_sound ok 1248 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1296 : Span ok 1296 1344 := chunk_sound ok 1296 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1344 : Span ok 1344 1392 := chunk_sound ok 1344 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1392 : Span ok 1392 1440 := chunk_sound ok 1392 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1440 : Span ok 1440 1488 := chunk_sound ok 1440 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1488 : Span ok 1488 1536 := chunk_sound ok 1488 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1536 : Span ok 1536 1584 := chunk_sound ok 1536 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1584 : Span ok 1584 1632 := chunk_sound ok 1584 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1632 : Span ok 1632 1680 := chunk_sound ok 1632 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1680 : Span ok 1680 1728 := chunk_sound ok 1680 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1728 : Span ok 1728 1776 := chunk_sound ok 1728 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1776 : Span ok 1776 1824 := chunk_sound ok 1776 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1824 : Span ok 1824 1872 := chunk_sound ok 1824 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1872 : Span ok 1872 1920 := chunk_sound ok 1872 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1920 : Span ok 1920 1968 := chunk_sound ok 1920 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s1968 : Span ok 1968 2016 := chunk_sound ok 1968 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2016 : Span ok 2016 2064 := chunk_sound ok 2016 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2064 : Span ok 2064 2112 := chunk_sound ok 2064 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2112 : Span ok 2112 2160 := chunk_sound ok 2112 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2160 : Span ok 2160 2208 := chunk_sound ok 2160 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2208 : Span ok 2208 2256 := chunk_sound ok 2208 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2256 : Span ok 2256 2304 := chunk_sound ok 2256 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2304 : Span ok 2304 2352 := chunk_sound ok 2304 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2352 : Span ok 2352 2400 := chunk_sound ok 2352 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2400 : Span ok 2400 2448 := chunk_sound ok 2400 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2448 : Span ok 2448 2496 := chunk_sound ok 2448 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2496 : Span ok 2496 2544 := chunk_sound ok 2496 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2544 : Span ok 2544 2592 := chunk_sound ok 2544 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2592 : Span ok 2592 2640 := chunk_sound ok 2592 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2640 : Span ok 2640 2688 := chunk_sound ok 2640 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2688 : Span ok 2688 2736 := chunk_sound ok 2688 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2736 : Span ok 2736 2784 := chunk_sound ok 2736 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2784 : Span ok 2784 2832 := chunk_sound ok 2784 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2832 : Span ok 2832 2880 := chunk_sound ok 2832 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2880 : Span ok 2880 2928 := chunk_sound ok 2880 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2928 : Span ok 2928 2976 := chunk_sound ok 2928 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s2976 : Span ok 2976 3024 := chunk_sound ok 2976 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3024 : Span ok 3024 3072 := chunk_sound ok 3024 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3072 : Span ok 3072 3120 := chunk_sound ok 3072 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3120 : Span ok 3120 3168 := chunk_sound ok 3120 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3168 : Span ok 3168 3216 := chunk_sound ok 3168 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3216 : Span ok 3216 3264 := chunk_sound ok 3216 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3264 : Span ok 3264 3312 := chunk_sound ok 3264 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3312 : Span ok 3312 3360 := chunk_sound ok 3312 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3360 : Span ok 3360 3408 := chunk_sound ok 3360 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3408 : Span ok 3408 3456 := chunk_sound ok 3408 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3456 : Span ok 3456 3504 := chunk_sound ok 3456 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3504 : Span ok 3504 3552 := chunk_sound ok 3504 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3552 : Span ok 3552 3600 := chunk_sound ok 3552 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3600 : Span ok 3600 3648 := chunk_sound ok 3600 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3648 : Span ok 3648 3696 := chunk_sound ok 3648 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3696 : Span ok 3696 3744 := chunk_sound ok 3696 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3744 : Span ok 3744 3792 := chunk_sound ok 3744 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3792 : Span ok 3792 3840 := chunk_sound ok 3792 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3840 : Span ok 3840 3888 := chunk_sound ok 3840 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3888 : Span ok 3888 3936 := chunk_sound ok 3888 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3936 : Span ok 3936 3984 := chunk_sound ok 3936 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s3984 : Span ok 3984 4032 := chunk_sound ok 3984 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4032 : Span ok 4032 4080 := chunk_sound ok 4032 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4080 : Span ok 4080 4128 := chunk_sound ok 4080 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4128 : Span ok 4128 4176 := chunk_sound ok 4128 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4176 : Span ok 4176 4224 := chunk_sound ok 4176 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4224 : Span ok 4224 4272 := chunk_sound ok 4224 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4272 : Span ok 4272 4320 := chunk_sound ok 4272 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4320 : Span ok 4320 4368 := chunk_sound ok 4320 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4368 : Span ok 4368 4416 := chunk_sound ok 4368 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4416 : Span ok 4416 4464 := chunk_sound ok 4416 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4464 : Span ok 4464 4512 := chunk_sound ok 4464 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4512 : Span ok 4512 4560 := chunk_sound ok 4512 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4560 : Span ok 4560 4608 := chunk_sound ok 4560 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4608 : Span ok 4608 4656 := chunk_sound ok 4608 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4656 : Span ok 4656 4704 := chunk_sound ok 4656 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4704 : Span ok 4704 4752 := chunk_sound ok 4704 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4752 : Span ok 4752 4800 := chunk_sound ok 4752 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4800 : Span ok 4800 4848 := chunk_sound ok 4800 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4848 : Span ok 4848 4896 := chunk_sound ok 4848 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4896 : Span ok 4896 4944 := chunk_sound ok 4896 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4944 : Span ok 4944 4992 := chunk_sound ok 4944 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s4992 : Span ok 4992 5040 := chunk_sound ok 4992 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5040 : Span ok 5040 5088 := chunk_sound ok 5040 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5088 : Span ok 5088 5136 := chunk_sound ok 5088 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5136 : Span ok 5136 5184 := chunk_sound ok 5136 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5184 : Span ok 5184 5232 := chunk_sound ok 5184 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5232 : Span ok 5232 5280 := chunk_sound ok 5232 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5280 : Span ok 5280 5328 := chunk_sound ok 5280 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5328 : Span ok 5328 5376 := chunk_sound ok 5328 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5376 : Span ok 5376 5424 := chunk_sound ok 5376 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5424 : Span ok 5424 5472 := chunk_sound ok 5424 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5472 : Span ok 5472 5520 := chunk_sound ok 5472 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5520 : Span ok 5520 5568 := chunk_sound ok 5520 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5568 : Span ok 5568 5616 := chunk_sound ok 5568 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5616 : Span ok 5616 5664 := chunk_sound ok 5616 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5664 : Span ok 5664 5712 := chunk_sound ok 5664 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5712 : Span ok 5712 5760 := chunk_sound ok 5712 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5760 : Span ok 5760 5808 := chunk_sound ok 5760 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5808 : Span ok 5808 5856 := chunk_sound ok 5808 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5856 : Span ok 5856 5904 := chunk_sound ok 5856 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5904 : Span ok 5904 5952 := chunk_sound ok 5904 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s5952 : Span ok 5952 6000 := chunk_sound ok 5952 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6000 : Span ok 6000 6048 := chunk_sound ok 6000 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6048 : Span ok 6048 6096 := chunk_sound ok 6048 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6096 : Span ok 6096 6144 := chunk_sound ok 6096 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6144 : Span ok 6144 6192 := chunk_sound ok 6144 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6192 : Span ok 6192 6240 := chunk_sound ok 6192 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6240 : Span ok 6240 6288 := chunk_sound ok 6240 48 (by decide +kernel)
set_option maxRecDepth 10000 in
private theorem s6288 : Span ok 6288 6311 := chunk_sound ok 6288 23 (by decide +kernel)
private theorem checked : Span ok 0 6311 :=
  (join (join (join (join (join (join (join s0 s48) (join s96 s144)) (join (join s192 s240) (join s288 s336))) (join (join (join s384 s432) (join s480 s528)) (join (join s576 s624) (join s672 s720)))) (join (join (join (join s768 s816) (join s864 s912)) (join (join s960 s1008) (join s1056 s1104))) (join (join (join s1152 s1200) (join s1248 s1296)) (join (join s1344 s1392) (join s1440 (join s1488 s1536)))))) (join (join (join (join (join s1584 s1632) (join s1680 s1728)) (join (join s1776 s1824) (join s1872 s1920))) (join (join (join s1968 s2016) (join s2064 s2112)) (join (join s2160 s2208) (join s2256 s2304)))) (join (join (join (join s2352 s2400) (join s2448 s2496)) (join (join s2544 s2592) (join s2640 s2688))) (join (join (join s2736 s2784) (join s2832 s2880)) (join (join s2928 s2976) (join s3024 (join s3072 s3120))))))) (join (join (join (join (join (join s3168 s3216) (join s3264 s3312)) (join (join s3360 s3408) (join s3456 s3504))) (join (join (join s3552 s3600) (join s3648 s3696)) (join (join s3744 s3792) (join s3840 s3888)))) (join (join (join (join s3936 s3984) (join s4032 s4080)) (join (join s4128 s4176) (join s4224 s4272))) (join (join (join s4320 s4368) (join s4416 s4464)) (join (join s4512 s4560) (join s4608 (join s4656 s4704)))))) (join (join (join (join (join s4752 s4800) (join s4848 s4896)) (join (join s4944 s4992) (join s5040 s5088))) (join (join (join s5136 s5184) (join s5232 s5280)) (join (join s5328 s5376) (join s5424 s5472)))) (join (join (join (join s5520 s5568) (join s5616 s5664)) (join (join s5712 s5760) (join s5808 s5856))) (join (join (join s5904 s5952) (join s6000 s6048)) (join (join s6096 s6144) (join s6192 (join s6240 s6288))))))))

theorem root_excluded : Excluded 17 (PackedBoard.pack (pathDiagram 17)) := by
  have root : PackedBoard.pack (pathDiagram 17) = board 6310 := by rfl
  rw [root]
  exact table_sound 17 6311 board move (fun i h => checked i (Nat.zero_le _) h) 6310 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.ParentTable.T17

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

theorem up_to_seventeen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 17 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_upto_local 17 (by decide)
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
  · exact LocalCertificate.ParentTable.T13.root_excluded
  · exact LocalCertificate.ParentTable.T14.root_excluded
  · exact LocalCertificate.ParentTable.T15.root_excluded
  · exact LocalCertificate.ParentTable.T16.root_excluded
  · exact LocalCertificate.ParentTable.T17.root_excluded

theorem four_eight_or_sixteen_seventeen (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 17) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G := by
  obtain ⟨e, lower, ⟨copy⟩⟩ := up_to_seventeen V G M many cap few floor ordinary
  have size : 2^e ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding
  have high : e < 5 := by
    by_contra! h
    have power : (2 : Nat)^5 ≤ 2^e := Nat.pow_le_pow_right (by decide) h
    omega
  have casesE : e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases casesE with rfl | rfl | rfl
  · exact Or.inl ⟨copy⟩
  · exact Or.inr (Or.inl ⟨copy⟩)
  · exact Or.inr (Or.inr ⟨copy⟩)

end W402.LongestPath.Fixed
