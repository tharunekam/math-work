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

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  (if i < 1 then 0xa34259e89cf32aa5595f6d43e57cb6fea5dadb5f753dcaa14b7626df29e577f50ed5dadba5ee550d54e3fe41faa4eaf1ccb2ddd2d7c4f33bdd8af9be4a39ea27f88b231ef72a732be0bca579d18deb3d5bb676d6e65eeb4c3849b7cc799dfd30ed9db5b997bad30979fa84e8c5d6cce1c00c1adbee6132d59e27bded13585e60deddddbaf9350b3fc46cb8f7ffc49870edd7a1192a658e7d75b56f7f4cf39619bafa727d6b5b54efecfda715bb7a55d39cf4e77beb4c249cb0eff706b93f64ab139d2bdd58f384f3f92adce77badff12739273b5f12739f14922a569d7ec92756f3831cbe493eb705a39e517dba7deb62c7df184e7f57f2532a1caa47e2737fcbfecdd34d56fbff98b3a355c7fc8ef6fc4f2b7fe9e8b7ffb55cbaa695fd9c263ef867dfdfeedbfe2a5ff14e4036ab9e5e4e688da53c3dccb87531ccbc549c57314f0538af4ffde669ff6bcbef47ba13be3ea1a17c718e9b9a411fe4205260d369a4d22cbcd8af7d348b2db7b9a41c1b25836b1457de0852c7d628afb616ec506a0a245a80cb66a721d3eaca5f0103ebd57ee6ee0e7139f1c005d6a9398b490709f5838cf0939eabd79bc7893019837e229c2738f834f51a1959b07166cf80ac91640e386683a2298f3456e5835ca75c0cf229a716d8a9e18e62b19783556cf1f60e6c833c426699e789f9967d4feb13cc446a9a5c73a6d6b4c32c374d70c7281 else (0xb4cf44aacadd7ebd5411895afc96c1d7b98e1b5c2e9708b2f022bdf5d2c1164a1400637024f44b86d70b84569e24526fd708af942800d7f2627ae62d40a07ac5cf555559819738c56fce27aa807219c31e32726f5579555aaa17915a5b77907192ea0deb8970838789028d9b3d455aacddffd872ac3879e681dc1bea3dd7ab265c55922349955823ba02e1f541ee681ba550cf7415daa8366099cae6abd977ee3800aa454fc2635568ad7405e23633cfdabf9d7aac90b2f32f2aaa6514504d39e8b1637cc4c72b5b276ba5a8a0031f150beaaaa9a806bac83664b5cdad54d450f78e60dffc4b5a85a93f0a9b5ae6d4512d6c1a8ee0d4e444f2b4bae96b06df32d6ab6b60d6aca96c81ad7949aed6b06d498e51a2394156cb8ca1dbbde3800d715630eeba5c0d407c4025c552d736a36e6125a8003513194cacf555a35b4b06f56a1e6cfbf55a324d71ae5437ecb5c9c64e4703500716b8ab118c75ad8b81a80507e318d22226655388eb5b4749855950b6f2ac9ae46870351438c5ae231fd925562d6c5c0d47198ccdc611e444caa611d7163433f3290d0e470351439fb8fabe3e54ec671dc3d110728e6555935c9f2dd30122e198e61a8620 <<< 568))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f5522979653564d1b1c20939492959151258f248e4f548d4e1e4c8b8c8a9089231d8752504b21858684835788828117, 0x402030182008381, 0x203070605850484830086828101, 0x70605850484038382028101, 0x1050284038382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  (if i < 2 then (if i < 1 then 0xbdbce7ba9d9de658f5be99e9aa7aaad1aa374acf1455155d793731ac7cf60b7d33d354f54555a3546e94559e2a2abde139c3333c6e58d5ecb30e7b06dde396b60efbff2d93ba0293488bcbbebbee2ba439c27535971d69e3d0077e4ea61d793acb7cb48737f338ec893de1de2b6338ebaebc569ca5c9ef0de715d9d79bf9dc9d45921e7c9d4d7843af37f36e34e933799c2ee5eca43c6ed8e70dd53b5a3cafcdba98a62c026a07334126b9977d6d83d2dd074f564d03a094b159bc582c53564e2b136fa07a0a9eac5a0540e964f160b17b079252ae14c72d13a09d4e2c5ce13acb8ebcc85cd8326ace4431b88b97c59ad15673e4d422d571e709d5e39e076dc39c6e149f1c196338b29b0dc83aba654f1654e21bb7605929ef1f1b6b7366e987c70dc8678b771209c2435f1a9e24b59267cef02521af69df1e2762b92d1d223894f16a90e7c9d22ebce3de1243afb5e63d8abe912bea16be6f3b9386be357e4ea6bcafa817795a38da98f8de32624b6375dee78e3c6bc6db37aeb1c86f71be278ef8f731d3a90e84d09d7ce3a772594d4af8dc64e8ca1cb2682c9f93b1d4ecf1f1935c93e9d62abc4fa77f1b636927de76789f79d964ede49d893b3ce12763c179413d5964b471189649b8cf927a6e0c79927e1a38f9b7d3a8d166dd250d9f95b2c995b3a54c7cb9677ed1a88bb63a95f1b1f1acc58e6fda33bea677dc4b5d8c else 0x94f7517bb8cfb5e19db9c789094d78633ba528bb6df4a7ee333bedbf778fdc673818e32bc3e958fb5e1c7185e738f38b155577d61068ed59fbf72d3cd566ace7ccb4f3559ae5ce1cdd3595d67378db9e3bccfb576fa7efdcdd778d5dbe9cf99b5213283a9cf75db4d59941934f0cfc8e09e673b666db61e54eedcaf95c853e7b1b276e2e1c03e7b1f7576a1b0f3b6dcae47b6dddaedf6eedddf483db00b738925d35de78b8651ad1ecb1f6ddd2a2750b6c53c338c3d99344655618c563ea8d96d2c9f846bb37e463d6564fc5adca36f1d72b3651e43c7a45e3118037c37f059f41258937b1ae11b8dc7a3b450c2d8331eba72be0bc1f8271eb6cd3135370662f21f62562835cae640b602752dc2cd66f42d0a692d8f2e8b1def572ba47950a2d2da4b4b5a2e507e1492dc2cde94a096c77dd143863d59ae51df5043da4e4b59a0b94e4f8f0bc785e78bb6d39e2c5d925a062df027f85fff838d2c5648205fc3fd8e1dc47a8e0e50a695532e63941bf93ffe7ca41de13e7cb8a27c7edf97e3f34a3f6120db099fffd8e11e8e507e95cf33cc672d127dd9dfb96e51ee5cc000f82fee4d91e920f33f146fe7e95ca170cffb27ef26be71e69f1e486fec73419389fe79f4be41e7c99ead310fff2702c66ba41ea5b177ee807583a5dde03ff99feff1bcb3feeb1e96d1fa5a43f2872461ae0cc7c89efe5fd7f34837b3483c32394c1) else (if i < 3 then 0xeeb987d02cef86e29ef8d9bfbff77c6ebf3c2cd3b16e999b398462827cf13b5d6120c48f3db9a9063e31e36779efebd520c4c39d51f3c6f92d678f54ffb3bc6b87543aa3d1894bc33c34c198bca5587e0f22fe4353d70797dafd9fd48e0d2fe5ed7da46db4911e5d3ca3bdea91a91a9223c97170029d3c84c79409236c77dd3ca3863d524477cb8b8016f2f2f27d8f5bb01d183bfa57efc76001f1df91e61ea922bf2d806afbcf386e9f7dfe8b80638f317bd7a37f27ffefdf3e2e03b93fa0f495f9241e6327f05cd4b439b9e857bbfd7eafcfbebd23a25fb0fa93c94a203ccbbc9d449a0bf3e4ffe15c07ec25f697e545c00faee4af78f4907983ba7385ff35379ab87a2a7dafc02c291c1f3e7a88bd99be715fa3043fee15fcf37ff5d81700ca0bd73c1e89c2bfcaf58b192e58f4afe03cdce01e625117a3325ce0793941e7c5ffd92bda0f5e91e0fdfb74fbb6df7307cafe4c5c3ce1908e6aff83c17ad18ea7ac2468cd45a48db900e4670f64b55254788f95f96c06e2a78126578765a62a79192bc173a4eab4bfadcff0d9201d4fe820e9fc867fafbb4b9cbcbc72af77e9af17e1854f33945c763f2e7df6bf237d62d4124eaf058e1758e49b6dcafb852457e917ff64fa1a508f15fac7183b0d1371785b33fca1e25f9537f0bf9e503a5cb6d2452447916162e00536953716dfaff2bf545d802edcf93de3de2b802fc4b3 else (0xa7966a97d52f66388ecc0fb0e60bf9f24bef41fb0902e50f92eb5eb49365925f816012482fb9e78d51efecbbcbf34923788cb18729705d422dc97ea5f82fe05f78ab6349225c171d8b0a7c8b9be3dfe85f505f565f507be809323c4beb1ca73797bf9f8869e556a3cbf2ea36fb0dd5c0174af4ee41371eaf47fbe8fb0b802ed5edb8fe4b4bcbbda03c7b797925debdeb8fa0ef698f434acbad71e631349017f331ea2eb5eb682e01a0447f3d45babfa17e97c87c97da5f3d2457f16faa117de049d5ee230bd6d0faf15fcda7283bc6c630d68118bef2a529762f63e57b1c61a5578987b4a8eabed9748f169e4703dceea9a54d34775270d02c029120891c46113d61f2325fa34f4eedb7c8f129c7d7d901af83311192f4d34d02c91ecd286800ee90be917b005d5793eb25d4d2a701c340b00d292e914f2b125f8b81a006968b4b171844962b119eb06a32d3d0c57aaf354caf5175141c340b171fad2948514eca92bf897e2d02c78af58adb4671cc6f119eb06232f576de57c32a850e068162e109db2f6bec6c08448a3189245223062f7d8c2f517534a926528494c168d63287c3a3885432 <<< 720)))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1c994e26561b974c969895255422579392949120238f1d1e51218d8e8c908b524b8924535088871f4f8555868483588a828117, 0x5010284048303008281, 0x607058604858402030083828101, 0x60705858404028382038101, 0x5018402830382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0xb8dc2156b467aeca4689744cd44e6afca3bfebf7b51ea97ffabdaaed5fdee4253ea9798f52be7dbd5faf1faea4a4364893e252c7bc9c17c5fef69bd4faaf1ed476a7df778be487d4fea9f6f521faf17ebe7c4b09a4ffc276d27fde32693fdf84ccbc5e7f9a4e70ca5d3986a4af65342930693c792b544e60f141386f9fe8a74d956b2b17eca7e92e709e954bdfd25be026d978a92784166546d013f778099b75a2ff6496d97595a9d52f86ea99c7455a7a579efe70be78cac8529c96fefbf1735a5d6f82fa525a626a47d15a459d2dcfbecbb19fe5bdfd3306b37d27aef2d33e2d0d4982d95b2eb29b53aa75431f16e923145d192306fd29246ba8bfb33de66494c66ca53aa596eebb386f8693070fce1d75172690d17f061e31e0cbf5d9c1ee38b39ada67bcc33d3db5cf522be6dabdb7edc7dee914efad51e3d708df68d4efd46a553291d9a69fdedafadb57b6fdb8f7dd2a9df5b7ae3da453bf53295f1aa4e7b3d46c174854bfbed39ecf521732e5a7498a45f61ee289b4ef8d93ef7f5f39c26bd93cbdfd7cc4f6ecf6696cb395a99a70c746da6cdfa07663f3d3e5ad22e7ea6502f7e89923126ab37defe9555309dbed97dcc06ce045b4be93b7f96a631ce693e435260b3a4d9dc0c734cf23fdb039db0cd375fa6b7967bd1fe7b49836f4b8a637db695ada5d7eac52fe8f523eae975b7fd7ba52ed85a99a669486bfa76f else 0xf2192a734a4db8e6d4939f304ae949dbf6c0e668fc3699277671edc6b9ed291767a9818f80035b8fc67afc73c7e7207798d30ba0a6b073c7c426e17799ec1bda08d589ffd7762ffb6126bf586b15d81e9e4137efddfba0d1efe87f447b63bf586b15633ffb34f30de66bf0f36c848f2efdff69ea78f7f6f869e5e5cce87e10bfd869fc1bf07e8447bfa27d15ed8ab1964bf58eb2160390293e068d83f62fedec6fb064f7f58cb15f03426dfcbb52d4ea57276a5e22136fe5b518ab17fcd27c0da7713bffb23f85b317b4dbfe93f6d3fe62f7c26fe9e5fdfdff0cc57fd26dd6a2876fcc5b17fca4b0b1fe1a39eb09b75a8a3e571b5397fb90dd636eda9e609deb1dfbcc353f960e3613d88b075e76da40ac8ff85321fac8592ec274b11f3895858f7f4a7f854418613fd8ea53385f81492f54770c37fa4d3fb4c0e6cab20f438f7f5624bd50bc1ec9cdbbade9d2c1a583af7f7c54936eea53a6dd3b7f9c4b4a4b0311530317f7dce12c0a7656853f7fab26a4596b5bbedf84b1925b5b6d27fe92c7c5ad68097f8d9452d6e95142647dadfe5098eb13efe9f3bceb5bceb77fa4dbad47ccedfe74f94920d93a75bff864f8ff0c9f14a7fa7f86b29d9a265df31ed24b070bb195ffac7692ba8c3e71da4aee10477fd393dffd366114adbbe9ebd7a4c8b70bdd3a5834fd97cbe5f3a304960638318fd40d309fb3b31a752f1c30b5bf) else (if i < 3 then 0xca13033665bfc36d47be9dd932750d9dd463d6d28b2c1c3b8ee6a73f2e960e0dfdba5ddb0b1f5dde6928a9fb34e9454b075daefa6ba5a5170fd9d3697732ee77e9457bb4fd457bb4e691722e162a85fb4da2f453f42fda4b746ead42a163c3f1de502818c1c512b9754af8c7f5346668ff0d6ecc928f711359ee97f8478b3edb53fc35319a63b53a86d00dd1e37691ff0dd436d4da90192c556e6063a036f31df6cce58cc76ec6f57ca777df1bec2750bba68dff8effdbbf848676df7f3142e34e90e3ced4d9f314f98e34edfe81cb139798efb69b3c6ff46b0f285d1299f192eff3b77dc6c2cb0ff1efbe551cbcc5e61878dbb1a8698635ad31db987f8f4c71adce3dbbfe0bdc7ff0bff6ed3158e77275beda4e4a958a1542a531ce3e62831ff0f31418a6e9f2fb09df31418a92b8d68f79c5563c56e58fa34e83fe9298a051ba5a71e557fa4b69e2d85bacabf79cad4cd32c7d1a741ff4c5028dd2d39a656ffa6395a78e19e76a69a7d988ad59e5cb4ff51b773f6ff9ebbaae607aecd6cd05f79a7fdebb334d6e3dcfde1ce67bb99a394cc270e951ee7efc6ae3bda665cd4b945a78d36578728b2efee7e934f7269a394cc270e951e4fefc760977b4c935c937e9b2ba89bfddadbda68bfd9c8bf5d4ca074fdf9361c66e5bd79c7cae29db7ce694b929addce3c79bce3f35de1b1f2a7fb457b9714ef9c7e2d6b779fbe999a6 else 0xbefa4d795a62ab2ba7498d0be697fe9a72f2d7a4c7e69be95ccc4d263733c96d36d251ebd7d22ab654776d276de2f49dbcdeffa9e2278b3bb9d9eeadf7e01b83de61ed6bf562bdf1ee9e186667da50b32a1df7da676aac7681dab773bd6ddb75dcd7dbb7ad6f6dd76c27f6ef8bef72f2d79522a2803e9e8bd7fd3a5e44345c969011f77b4bce679d9369e333c3cfae9311acad65fbf947df34d255b785a6693f7d2ff795dfef6ad936e355f4773d542f164ab14779f3b7637bf52660a8b1753f79576d7fdfaafabff4ab9d7d79f9ced334d7fb68acfcd7fb9662fbcabe9afc29f6e80f72f2d57571befdba7ecf1fb97927572eb53bfbcc5fa0a5e74f1bce5a81ae7d7f2f2d7b54fdb4553e5e443e1df7372f1b4f45622b79d3163da55f02e6a08eae61f6222aec330f2e7f8a922553e16e17e17609c553d4d84982f0e62a458092bf5fe09c5c27c564618358db8f3c0e5d3a9de70a38c74e9c22ffcdfa71b4c2fee34ffc9f6afeefde45089091e548a44716a7ff807605778891a056949e915f8819818fc1fefdfd48a458cf61d7e3d10bd637eab151c5d8048a458889ef6152291602c757a38bd009148fb48a4572c657a0e6d74a679532269a9ffe01d8110a8d0334adcafcfaf842a3f07fbf7f53ac67b70bf3e875ea7fd55a89f76f93658a8858f74cb01632b513ef5f26cfb4cae53ab506ee127af1cbd765f05a42adf068)) else (if i < 6 then (if i < 5 then 0xfed3d789855cc2804521d1e00494f8eeb5a4e9993d38416b85394fe27fbed2bb32bb2223debd2472a757abfc4dc06bf9f4e0ff4fd3f403afc39868b03f4ee7fd8762bdd72c558c89f7affdb0162ab9047fd01fc693f9868f2fbc27eb544273b61f0710580827fbcb1bc07a2165eb04957b9607b17cff602c54f41d3049c3c7f06a83b17f9868f762a2139e86f6c658a83c0d09e78f09db70fa70f3111fe27b1ff56fcfa8bbedc0530191e0e784b12ad02ed04e622c8c0340b09c20f04e9e3fe2fb1b3d45f764a938bf8a832bf859263bf597f9a39e105e9dd45818de396588f799e6163cac6590dd19380ddfeae1e63a3afafde0ffc43fd3db3166acf40b7c5fe0dd357863c2dc2cc752639e0cac6f848954cf3111bfc7233106bee85a7feea9cfbff73edfbb1b3578f8f3832f791df5c9274f5becdf042108f125d5597ae64e39fff1dffb029d7033d2c8c712acba590b5106ba536826ab1d64baf81a0849e317f0c41d0a84d0ae6a60199d21562d201d5afb9f7fef434e1e1eb76cbcb333dd9cb3549ae1c9314b4b2f4ccd73c7bb4911900ccfcf4e15b4b336c6414b48902da58c8244f96dc01bde94da58996322414e9c02ada5974b11031bd99917ef493f2c7ca4c49f81c318614ab1565a2c5ab3162a0a9b6017887147d498cf520070742361d3effa761c2c7c536d25130b19e3ebbca75d50748e2d53a89c5c2f51606f else 0x166729f46609c62b56bcd7b7ecb41d6f937eec0084e318f6d0c2d57a0ebe5a0eba76f84024c63db255a83d7d2d075edafbad4b881bde75f4ad6fcbf675d262cb9cb4d1c60a9f7101f4bf125ebbf7578ff70eae229969d8ba33bc996cf2e1067b33aeb1dbff198fdea9cfbff5e3fd5fbc7778472f99d5bbcf08b587bfdc48b3148b2f1cdab76327ad980b26dd79f0e07eb21d3e58dc8c075e60eaed44464d715de596f0e069f2cb4021c5d819933704e2358aa752639b86964dad0c03dd3291d4d0ed33fdc0c3a9937b23f5c54b43b6af113d77dced48a636074b438193dd87d8957bc67a892f0c0c27c55c1675dc6c9eab9cb1a8e2c3ae6351833aa5ac859385e9ae2b188b278199c18ae63a7a6e0ba2e16578bb9307dc434fb8a75442c3838cfa6d5004cbed72e3e1693fcf7f53abd4ebe957addf49354f4f47176c17a27bdd7a993d1c4f87c0053661a706e2479fcfd2a99fd4ca65f470f5bea89f76e042c7ba653a27cf87c005b46e93be43979ca5ebe7c03cb4f09a9f1bc74c8983e003a3ca470faf7dce9b14857c3e8d3bed003e958953e8ef9025cf9cb98e391caf800d7e0b3c843eeaaba09ec7f7d2ab088b45eec744f9f0f802ec6be7d7c81f51d5270e2ff1be8583e9ef7109c7c3e01e74f516f8821f00df097dcf2fa7af8ba4a702625afba5f5cc47129cb2d3fe7c2b7d299697be1f00d7dbd26dc066afa86278bf) else (if i < 7 then 0x349e53ffcc44bfaa3e01cf09375afb5d1f007ddf7e13879e5e74e1e167c4837c270cd57d19e5f708e47c0323befcfae1432b1afb7ee741c3a85ccbe95e04f94ffd75e5c95d56af3e9697b53c0084f970e672cf72f3ec26ea9ef80347c5f387975e9cb4c072027ae3fc7403d2b32d1b5f56d1dd3d89ef8859f7053fbbe1f00d7cd5f62afa8968e00fafde92fa42fb85f70c0d84dc096bee96a2ca5f50fa44fab16311652f806ebaf4c2ae25f946affcf3356578d0b5e7b1bea4a7a335b04cddf9d3ddf0f8df697c00446a7dce444d1118760163e37f5d3a38d82be8d3beb5d7a395f49ebb018e049c74cbe1565fe2b76c45f79d9b97b2fbbdf703e8defa7b205b8adf3457de2e3d3aab2f6bb97c004a6e71808a60e7c3c49efcaecf44bc1830d7c220670bb1f7407b97dc1ae8fa132c773cfb825f446ef37ff3038ebd808e03bef03fef94e5cf5609948b8ec45fed94e16535856a2fbc5c995f88ddf4ad6db58062afbc589d5983b09b117d5e7c6e74a89dd2bcdc6c6f283ddd83d206bbef163c56abdb7575aaf444caad656aa91c573355f4ad583ec1d68f41d7357de3808c2f580acc5c29e38f600c38f1e004be8ee580819f0062abdd5602c047116163e0029ba0270894d52e7afa33612fa6b89d3ee77c00bb7349c226b5573e6258f8017c37f49778e42ef06be13a2fb39d36e10a4d4fe7cf2e6b55a6972a2ecf3b5d8b91 else (if i < 8 then 0x81a585fe2fa527089afe97c4f8073c256505f4889058f800ea92e4c5802cedecd72eb7d616024be07dc658f802ef17be2e40cfe97d25d62c5c9640c5f0166be2e565d05dafad0561f9f3ea8bbcbb9f5639fc110aa2505f2a75f75092bee357ef3f8a55e97e2ebae3bcafcd72f81f46f03e0b9e2059d8e2c5725f8ba3c2fbcb38bf588b93e3b717392e565f00e32e6cfa6c041f7391d40aec74446abcf8451b3dffab30212a5cd0b8165f446e36025f8b15e13e2a70c6470972c5cb39b879fb383d7d29f3addabd617f5a09f42c71eae20354b8431657d5ac0ea91127546d8185eac4b1f002e97d4f4f74e003103ef117c3a6b1d859becac2f4b1f002ed7d6ee2d257e2ab0122f2e310071f801248bcbbc88c458caf1123b03075564244b3548adf4a8b00cfc6c274dfefa7c580bc7a4be887a525662b83d21385f45f2e34915975972a2c7c3571b74e12e1245cf8b00fb8c88c2c0f17c97212cb903385f45f2e34975beacb1f0c5c5ba70970013ee02c7c17b67f8b4cf55f52d58bee42f93f594a37f3b5ebee3478eda7e7acd5f5c66196dce4b9597c0fb81f5b8d90bee3fd672faed007819626500331f84b3d2ee7d72a52549b3fac04bb1f588f09a9b86b1babaabdd9158b255cf00aeb20572a1c2fa524712b955df6ec6c70e0078c4258884097c05d3d8b83153765de2785c8805f2e3957220088aae7ac0f1aafdd5f3bee else (0x25758d3e073ab953ead8eabee657ab081f007bec9f5bef3ccfa92a6464be42393c4deed3238d4bb553650a537fdda64be11c2f7d4604f7d4d1697dc4772bee202c7c491140800ae585cb1f5dbfcab95902b9a14c8cbed17a234ac3b0f801155c2bd5922a57532d65e1584002292e914d17e957c2938520022d16df48c924f12041fed29227900044301046e44a520ac2c01630bd83e83de7d494e4648e4bff550a384b36aa644dc0fdb9c8c97a234405923988a080092485c91f5802eab851de4ba88a8a120ac202c02c48a5f5229d17e92f84a12040062afad16963e187ed0f5de8fde7d494e465f722f495f5570abdcbea8ba9f8905610163e0c55d25d2fa914cbee12f85204058efb33d89ec8f7bef3e5f69f8ac2c7c4483048fc285610163e1c6e35461f545d4454c64d52ae8e7a2f3fd3fa4f2bdffbbe <<< 1592)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f529b5856259a9955201c515027969597949893241e1b549023918f4e4d218d8e8c928b574b53892688871d4f4c8522868483598a828117, 0x2018405830403008281, 0x48702070806850584038386828101, 0x103070806850584830402828681, 0x2010384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0xcef3a83b21e092e34bbc4c5fa7450a874b5533c2a8b556caab3d61a2dc797c5f584fa4c715b92ed712fc584d89dfff7ec8ac9f3f159a0c62d37df1a366d0fc49a9ea3f8a899b02306b3521142ca1d9cb50291219250d8927299494e51a19dc2a627a11e9285e9c5354f128c54cd57fd5591892ce78338addf7c66335a4624b884cf8a5b352199a72996725350cc93c954a1d3125dc2a4219e5342f54edf85437c37ee190efea165eaa5bfb90e4a61617338677f56b585fe74a9c2cfbf35961f37fdb9761521d536bfd443bd81fcba52ac3fff2eb19aa219c84964aa4ae50e9094ee424be2885c6a766f4a95ce4b25525729094ee4b929417d55faba8b95417d2b571ac895f12bf2e403c5af44bfdca4c7aa0bfe5fe1e5e8e9dff5682f7c9605c7d9b1ad8938f2f4635cc033fd517957cf79491de875417fe1e5e8ee4ff385930ef653e5e8cf79bd2b57a494b615bafa5eaf5a6ac31631d04a7281dc2feabc2b1e992b9e4ce4d2542a37744e585f5573e4c82fd55faa2d6f47cba1fcbd1ea82f9969dee7acfa68af49de85e596bef847c17066356b185b442fa4fdce52295d5b05c7c642668b773b50d65c7c8d35dff590b8f83e3d2e57b9af94170e043beb7d16443be4a7585c1984389cf523bfa95c34487f58585d21c92ef0e961744bbd859b7870b0b43bf384359656096e18585d19a9abdca49fe615505850c3bf985a187 else (if i < 2 then 0x7e70b0f82f1761f1fd05d8550a43f145f053e77ac2fc57b5975f794b9a2c64335925a5fc5299ae23135e43b9189c84c4e64b48c15892f21299484a4b4e7721293531e3d7a715355c4b315b35dff55e6664c39e29c5a6fbe346cda1999353147f14f66b4a66ace659cd5225325725d296a34d77213129e5485f8af6ab12c2b5297fb949698feaed7aad4bb98f97e50f64b42fd6046672ddfd51591fccaacf3889f7e76bb2b377fd75f9d64263aabd7c1779dfe1e2fde774c3f9dfb42ef45a35e2dd5f5573a453326b27129a9ea35329ddcd523e3085f069d35f3c9bc9c4a9ddd1a99c9a05e9f2f47d5179575be9eb0f21bd71a77e682fcbd1bebfceff0d28dad2b9e71e1d77e1f3b8ba570fe3eaae1f87f9942efeb8cf2cb3cbbcb6a7d57a9553bdaaf54feef5f4f3f9da3dc72e4f8b8ded77a2dd5ab15aa3f85e057bd3ef94a5dd6b77e777ebc9f6bebfce2b0a710e257fa95f96b434575f95a538de10017d795a5389f7be5d42fce3dbf282cfd594aa56b8b0be007fefb7a7f3ff7c05ff75fd4337f07b997d09ffecb1d2e2f8c2fca8beefff77a2fb6b38fe7702e35c8c83483cae35c8b99ddc0b85712e35caf107af305ffb40d3fd0fffe72fa162cc44c4cb3ba190990a95cca55d2eee45ccb9d743f7bc87387f6365873b5fddaf9a54399e41642254ab9dddc8e4d935e98ee013fd5cb747714ef37ed7695ef0bfbe8544fd else 0x65af46da05ff94ab58b3753112ce95722e7642242655eba1dd2ae454ae76d6be360be0eafe3ee8075bfc858e6f22232133b9d90890a95d0ba5dd4abd722e7790b0be1e223fd13dcffbb9d8c53dcbe1df2170bebf9c79c67fa320e4fe74fb597bf2375fe3b771f1f9fa43c647bbfe225df3f09abe366bc3f777af15e4fd85f957ff7957a77ef85f0fe4617eaafe77c896be24fe6fdfd2f2ff44e1c777663cabe366c6520f2ff528ed6bfb0bffbcabdd1e2dd9fc930be257b8b0ec8777a3f70b7643bd2bbdfdfff9e0cf7dc8ebbfa5be9762f178c2f4bb178a89b78af1fca17c7fefbb3379ececfcf25f7c311d8194bc32bb935b29726f7197dfca5e8e4393bb89e28fefd1f84a857dafe777b2f95f4f12faf31cd3f4ff72b186ee66790792204ae55feeefb5fcb99fb0478bfad36b0f30cb0e6c6ef865b470098d61f7acf87a4b147fab4653b9e4368fd1fc7f39f0b95906907950c211733b845cac70418bc92859f43a675da4ceac759f3fc6fd4335360fa09e4fe41a543b430395dd329b0b9e59056ee0dbe1de3bceaffafdf285027d0fdf9fe862bded0ff32d5905a5c741fad52e78beebd737e4023f7e55eeee656be0085a58ba0fd2cf9632eee67e8776a51ee9cef90a85a9c71fd2e77ee97bdf7750bebef2c5d2ba7f2d2f211afe5daf3d8ce5decfbfa9476b5fd5e17d7e3f2af4ee9dbdf9c2deeddf1fbae34bc541e737)) else (if i < 5 then (if i < 4 then 0xcf46bfb9d88559f8458fa3bf1c5f2a2d637d32ea43f98e5dd516e8b4ed5defdebcbba21184c329532bbddd5b1c1662d530f59f0a284fd4bba2a1c9d85b872f46ef4e5ca98616970871a3b5aeebdd70b4b0a1877bdfbe16b554da9c5e5ced7bfdcdd59f845874e3577fee31d8e8aacf87cc78ef0bcf1e3e58ee9ab453eb8f7edd57ee8154ab78f5bf574eded80aefae1e42ce7ee2173bfddad1af742e77d69ac22161df5eb45a78bba0d432b78bbff7ad52ef0ed69d79bbff6b5ef6f17feb3e1450ef533c5dfcc75bcb7937faf0b4b8438f4c63ba07cc2dd4efad25ba9df5b52dd6ef0dda97bda5d6f26361f27e11614e2771afc553ba47d7754577ffeb455907ca2da9db8b1ba9dfdeb0f09f953985a753929dc3c2a728dd5a0587a13f656370f43e55587a13f86567786161e87747f7af58784fd29cbb1dd4e6156561e84fd3b1dffd8362c3f04f9b7a9e18138b0fc1df9beab50f30b7869d8c3d61e13f48b5354f5770f092ff2b0f43b87a1e6f5acd6d42f1d73d61e73e1530ee1e7530f90aa83d0a985d8efac8bc14d561e85ceee1e86ac4b83b13dba1723570d0e9eba552a07b2f1bc1245be9a3663f47f934dafee8dbeaf2f7170ae3fc7d21f16f2ec7269ab5f976e918657a35dfbed691bc68de9a2acfde98fe5df1de9cd977c9afb8feef4e5c91e9aab8b68dd5b7dd2b7c1b4f7038cd1e7573fcd2177f5d147ee9d50a else 0xa47fff056ee271eb4dd3bd38f3d8a3d5cff3485dfd7451fba85522fff82e2ff95fa434dc4def3f52fe57aff4855cdcda375ff4ef79636ea9ff82e2f5b2e69ae3b7b793be1b839a9733a5cede7ff0e8affa79ed3c33a7876e2d3fe3b83d387dfffa7ff27707abefeae447aabbbbb8eded6da4bfd554dc5a5cfa7bb74ba58f3c53d2b2e657697570ff575beba75b70c74d6af1fec5e2bc1a9554f67a1df8a31dc0fb4f001a6005a7fe9835e9d68a41255ab8ddd7ae15c4f2fb5f0c1ffa201df6f0131f8de16ebd70be5e845fc05af860ef902d7ff2dcf80d8fc6f0bfd1c5eb7f9921c73b5af6ffaeb5ab85c7932d7d3e772f1b1ffd16ff3b5f5726dc6c7b42e2ca5b83a7ab678be7e1fc16fd7d060efccee0e9e375c79be3b83a78ebff21739beaf2f8ebf194f7000d417841f0fee1fdd7ae15c4ebd7043bbff2bf4029baf7ab63cb60efe1231f14cb67441e04399d0e77f5d687f5eb0f488761ddcee073c4bccaceac43abbff62f077f0998c72d9dc20f007cf4a9f7ffe4fdf0ff00f4a1ddf9959d653abadfc9cb675b40f53d5f7f57223ccacebfb4baf587abdfaa7e32aa83a8521ecb0f43e315116e05bc1819fa2dd80cd5ffb9e98fdebeb3eb39773befab1afbada706067e9dcf7aaaf3ef25bb83033cc65dcf7c5aae2dc1f8c373dc584f6b22e00be0370fe6b8bf77121ff8f5acb01f3dfb7fb556b2ca458bbfccf6b38510) else (if i < 6 then 0x25906ee167f012b983be18826ee34ea7ec11133679fb2e2d0297c7c78d7bbb912ff1a675abbf8df8c3d4374cf9658478a5d9fbf8dd36372ffee59fbefd8f7e9baad7ecbb145d6efe4ddd8e36d39b19e03ab1acbe026c6e5cc13fab1b1ae64973f65c25c58cb9fe6cbb125d47aef5c779d598dc0eb5765f027f2cb0ca2fcff1ebf5db97597f709f1b95e78ac764ee94780f8a90b89c7144a25deab2e12f01deca14a9708707e1162b00d0f664815582301303c769aabc1382b07e33a9204b54fb55f3e2bd0f7fcd7a8f1766e0ff866ebdf394af2ef28be62b41f2d53ff359fdb08d8e6bcc43879877ed73ff06bc7f7ee70879af31f283fe5b7ff376507ffcd7537e5b683dac412e69292b5144cdac468d89495af5f36e8bdac468e9bbb376d7bfdd56349292a95a8a2758bb9bc4aa9f6b115b13e4aab1276afdac462ff6076171ae6bf707cc09292d0ce4f9c9495c19706629292a6552d4536e4a4a956eecdb1292a255ae5532d452664a4b29292a957289630aad67b9a7add4899b5ea346fadb8d76766e9af51a3b6bcdcde35dafdd5e74a0552dde89de2f26fd32abdaf815ba0cabcc98aef6be062077df1b819813d5799053d56b83e29ea9502dde9b13f2996bd8ce7a895cb9140b77a4c4fcca7aa97028163f62171fe96e1c74b82e274ca89ad5310ed59b59d63bd75a27bcae3f8e97cdae3fe5985c7fe4506356e95af4f0 else 0xd2b5e9d37b083dbbffbab5dfabcb61ac7e4ec2d16274cedbda6f45eddfe76b539b6b0f5ba0512a9d1d5fb7917bf42ffffa7603f30f2efc21630f383fe86e4fe544dc2843eca4e4f8aad722e55bbd378e05af633b81722ad6ef49e4ae05caab58af2303fe7f0db0888e6cf9b0f7b126b0f7f08b6c35eca6bb629aef035dcd9edc1ee7f74fb0e05ce9ab5eca4b898a5b7479bee84d588d705fbfcfcfc11844c7fc62ba16bce4c4b5d9f9dceba16bd94844ae758e4442fbd87f387163f13ae1ff9fbec61c2d2c52b10e17f3f2c56dee46b0a98f7c7e8af3b5f021e27f0d5c3cd7d823e253cfe1ab6bea3190bd7f3dbf7c8cc389bf1e53b73d2fb52e2a6fd8cf3bff52ffff3f8ddf3df0c23a383bfefa3f93ee454e6e30a13bad76aee5bbd2192bb1722eb5853ed3f2175f7c7ef93ea7516fb8c9f95746bafd86b6ac61c12bf8e85db1f682fdf4b1910d7db1ffac7d60e4cceeb498bd489c5f6fdfffb049c98c1cc393da979c2fefbb5bb6abefd7f3871722ef6dc8bbfda8e2197dbe61f7dcca9ce3970f6bfea898a1f08e8fdfcbb0918c7eedffbdaffbebf2bc163ceb7561d4cac60161aed4776b17f7f4b1dfafe71f90beda47b7e12298ff5c1c1f49fc28d64238f943f0aeb0230ebc6a5bcf8717a7f7e8ae754fb755df898887c8f8f16eabd7fdca5d2bbd624aefdfe7d7ebca76465eb998a772f5c93ab74fd14469ebac38fae9))) else (if i < 10 then (if i < 8 then 0xd8787f9d7eea61b742c60836f98373f5ebf7530910bd76e4584bedb69f9859b97ae49c4785bd76db6a1ce2ebf729215290bad73a536461d7873e0afd7afdc854e5d6b9d6dffd65614e48c94e087d93c22e6499697b3625815204c606289330db816aa5069b70334c99a81ba970ba2d36f2733bc19fcc56bce4c2b5d9f988796152e45af649495ceb11fdbc9c10ffa2b5d129bb6b8bd985796152d74d1292b91626eef04306d1eac7f3bc1b312dbc9f95589de598f3e64abdbad96573e8ee5bcffaecfc3ea7c27030e13f6e0b1a85f7c3a7ce1d21f63995e0825923da42289f9cf1ff39f87fd704e0cf487ce6b1cca934b451fcb7ef8746b0c12c04f870c163732bc104b452e1c23c67a97dde2aa602442a718a98b7dbe67f376c79ddfadd584dd74d8ba2f39c717ddb9f8d3608602aeb4948c6152512abc19e3634bb5b630554432c971b16c443ade323c62c72c79b122d6f1b4ae7c359b8043c140918c2c4a646dc0bc65c19b81c19b0f4fd36e05e3d3fb04cb0dde6e4fff6e07066c473b702c35846e74fae57f383361dff3d02f19d35ae61ebf82aa7b783eb986e7fff6f0586ea5209b6f485e9880b1498aac3b7083155bc6573cae7c41354484c3ab0efc158cea5e0aeadccb9b43a2bdfd77a670f4ef691d68ef603eb3713b0b3d1ea0eac39b88398740407dd3f0edc0fb66e208fbaefc1be6ba3054ba954b510f9531c89 else (if i < 9 then 0x448f88d623f664eacdaaf757aa4649dbb7dac462407785df1ba977a3e54883ab27ec7c48aea552d453606aea4d512ddd9cd5d49abb577a7ad4430630d0f4bb5fb61e7f8cfeb1f3f589ee8ecf4f5ba83b61316d7a8fc7159fe380648835ea312e3ba87be37b23bc348baad8ef0d15deb77a6ecf7cd1dab5ec673d3d752f6552dde1831869756017e7f677e7e82f0761bcb6e1cea9752d7b218318e5d95fbe1bcb1dd728be5c7e9e5ddac7e2d75fbb194afb4761d563cbbb705cc78c55ed57cd75ba91d6b70ed5233976145fbf6ea392c34a7fbb7d81da9fc75a90edf5796c785df9e1bf36a5c8c058e73f0ab1ea89569af0a3157eb2b1d19f0aad8c61adab77f9dac7cb76e476dec7609ac3d9eaa46683af3191d57fdd8d43f047cb7c78f95d198c3d86f85e6c57c2dde9941dd0e6bd8cef9477847c2f35bbc30630af181e61cf94294823e6434a339da99823ba1bd5758c8e17effe30608ef603eec56bce4cd35d9f9df2b5ec860c63935af360f58c5629bed87bfde3abc356c7f85e6c13f4c5be713e5f86adafa8c6272fd9d6e6fffd5d3101eeffd8fae47cb839bfbff05fbfed103fec17b6fefe8fc5ba63e0e55da5fffff6095cd105fccefc5febf9000b77860c63077e742e0f588f98c77958ee032c7cc7e2edf69fc85fbb77603b9b9a6fb73d53cbb8cea96bce0c18c61c2ccd4ed768060c62f2c2fd5863a5f56b72ef5e else 0x6fbe6f7c477868a6c5e55bb303bd8b1d617e0d56ec7f1b877b27623e6b0d62ff1b0bcdcd632440d7ef9aedd2acf9563b6786cd8eac7cd57a19d42f3474d82ac630b51d2f585783a6f2ad86b16abda96fdcc89d88e9fbf5e6ffc3a1548cb54bffda8f3dddfbb7375ecb076bb7d6b7fd7758b74f5865bd8c18c57d00dcc881e44745d220c70e2e563fc388e8a77620016bce0c18c3efda7cbafdfd63ea43e30c723d60af0d62eefdcc887575e76bb3fbff58b5e8f5bcecb71930b7d830f97ef9aee5cbeab7a86eedf87df7ee5f6286806bff0dcc55ad7e2fbb537b99a6a2767b1806e72fb81ef0beb11f33595f588fade75fe073e70e0c3e5630407c4d76a07b5f39621b5a8fed6073ff0bcd370c0e8e9af4881edfce6f5fee663dccd377471bef0ab0e4c4f6fff7661565c9961fe8f82ab0e4c358818318bf7330dcd7fe15238ddabed72230ef4bfd969ab6782f3dc7cb0d7a4775aa29b5457458ff6cbaddba3f386c7eafd8637739dacfd1567dad1f7eb3d18dd7d57796c74b86c52b431abf9958fae55bcd7edac18ce587e1752d46e2476a7fd785deb538f99c2f678367bad466e1c38975e7ce1ac337407c76dd9c9e8ce0b9da8fd4e640b4d8ebc7419f1d88f5c56864179a3e6ba311fd8ec00e90ad0c1d86bf5d6c732d363e666f5a15dc82f847d279623fb1f58ab791eda5f39b1d78e8067006fb47ed31ca98ba5e58edc9)) else (if i < 12 then (if i < 11 then 0xa29d1d1524e6d7295af3830630dc996baf736e871530ce677631b8f9658d4add4e6dabb198ba9efb89fec5ba3fbf75a3abcae030fa7ce1d075f313782c32ac0306d8b1d90ce6fddc8b5ebb4c51d01b852e397ac1bb986c66fd3e7cb63be3e356b73ce9faca5b53a52ddf078a9698ec67af96c740e28b36bb1d2e363ceb635e90bb715a52b1af3e57161b93c06b911fb4c7aa71d3029edc56755cb8332b80c697060767c7de6e3daba1362630d54f6ae7c1995c0634bb96fe0e9f28fda64ab870760fc55e3e5b8a5572bb3163d7b9586f5702980d5c4bb1199d57f35b6807df882dad81c42e86c06d0e8b21d9b89d8784e504ae83ea56ee5c0e3772ee47ca09ca8ae05c0b51040203186871037eedc9ffed8f70953c23e571c5ba61018c0497c85f38e5bf38e5bf084af1f74203180943975e9080c54f385e90858fba333dddfbb727b5fafb84a9e38b74f18ef623185b8707b4fac2f4f6bf1f7095e318c385a580631df0bd3975f3fa42030250f1c2c270586b17ce177a4251dfbf08e84644fafddb93705ac2e9cbb5fc38faa262f41eed5ac83b918c2af69efbf5c875848c71aad8406520128020318c1c13a2128c24e39f98584e08f8210b09d41f3074349fba5c3724246e056a316799ff16b8109ed362da2d8ebedc2db1dfac779c09dc46d683af094095f8f55213da6cf772d84a01d07ae0961b07584a51d2bb69d8096e else 0x42779d589425258ec37c02b56992e226d2d84a01d019104ef0fbd6b3e5b1d48faf75f5bb919f013b509ed32ac25c7cbc909ed223c2dc675a69bf6d87c9cb9a0973f03bcfe7db8103ecf84bc31467cabc3354e7db79e2db43a275616a9528080c6024238636dafdbeffc2100bfe1c67bb5fbff1dfb0f757b733df87e5dbeedc2d4a0203180928e5fdf05fb84bc9403a5ec4ddbfeef2f0968986a3e4705fffef0609539568985bed6222274a65f073f9e5c75505ede3e530e6c710fae32f18f17b2318c8b85956cc25831f2e18530971078787bd077c58999bed5cf095184e51430e5c71ebefe13bc50c0e96c760de5ed3ff0bed093f084eeb1c5fc2fb58fb85f6f0b03b16bbdac4c9fdfb8ecf84b525461232b94501077e3aeb09405778a020c3a17c7b4e9bcdfecb92a3a40949a56a91d1b3b51d1a4c44d746ef34731b82596cae595401281c88e782e64747a5ec8e68557d1f3dd1d13ad4e9b8d1c3e10930e64a9111f9d14ae424c399260f8b3ac31da38a06ca96a11f251d1452ac484bc304385bb88ef0bda12e9f957b089df0a3b4455e191de31b4108a8e9caa547cb6d0e895612a8c080c60a84242385a1f1deb4743d9fba945809cc47dcf6cd1f7577a2c2ec238c203182a5092b4bcb30a151f717611ce54e12d131c655fa3b1e8eeb9b1dc35ad1df691dcc8b51e50a1d1ce54e1272ad104117b5889b3a27bf84b0c55e) else (if i < 13 then 0x3a2f9c8ec98411c65468c083039424a8e5fa2f5c431d784604186e371184b90aa39fbc2c25b31d83a987790fe16972ab08f82c23a1936b47c9471951848d1810181252a5472fdeb477844604186e30e8d17b4f68f82138210ce33b47c9471951848c718406151f5d68ef088e709403a0080cafd1dd701df7865a39c740101897da52fde3ee2f33cdfecb152d9094855272b7e2b9c8b51a878b9175b8dcaaf7277f1b990946d46678b0d62268715ae851f84987334c6af0739b09cb2b968f961280741d72e472c1752a32d56128d1f0fbfd8ec304bd3630aa3e604e60e6fd37ab91f2cc51d98611f717b8b94aa3f2a60930e6699528223b38d125481241c8d20b07439d5f9fb4711f14d8a3e5b69060f1183182a1090b43ab1d68e84fa182d614fee9fdc3e33c18c152b4b9330ad9dc9fdc3f8279f6568ec7b0d62da87bc2ca9cfe09e0c3ecba2f6eecb67f251c6788c18e9c0494f96b33fb8c59f78347c1b47c92a33c460c71fabf59e5ff658816c954997e7d2ad4613a9c62896eeb50da3b1e7d8f2baa324c6b3095c55723ae3c080cb3c60fe604e60e6b47cb3c0858f413456918333ada2d9512388f88e0f11850c264a8470b430b7d68e84fa1383c616a395a5ef0aed1f70e0f2ce2cae49fc93c4606f7a7b83d2797fd93a65b23a425eff15523a16a1b38b09a2b478519d553d8488a892870788c280830628e10908e1687 else (0xf59ac250a50e0f0a1835472849472b4a1fdcfeecf4fe2f0dfd9096b6474812911d20573a9a5b1c412224383c46140406224f851c25421211c2d0d8e842509c1e140410fbd7d4fb87c8f51e83c5f63d121e2302032c2848943c46140406 <<< 3352)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f50249d4d289b219c9a274c981d1e4f259697959994225259924b5854908f518e261c1b538c8d8b918a938956572055234e868587845a8388828117, 0x50085040206018303828481, 0x588020809078685068404830387828101, 0x103090b0887078606858405830482028881, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xef7dea0b50e293f2f54ba26abb54fd7f6a1b7eced54dfdaab3e20e3580dea7d568aef59b5adc85f677a70f1c5c27d7c0b7af8c6f8ced7878e300d1bf4b7a2bb500bb54dcf3bb6a223a0bc4dc4fc848cb7316c405bd6d6e4a9f97aa6d13d5daa8ebfb53676aaafed5d9f10b1ac16f55eaf4597addae6f43fb3bd7898e3017ebe09bd8c637c83b622638c84487e9011dda909dab19e776e4548a13c4fc57c86904262da8280b7362687e695afc6a8cfeb8fdb73d5317eb8ba2661d31fb6fb6bf6dcef345f3345d78c5b735cbf16ddd09b7ea4ed6414d05729172f480ed56d5f3b8084f15f1672dc86c5b9010509a54c3f85569dabdace770de2ce2de44620a121b5c07f0e3653f871ba03fcc6a80fe1c7d55d173e2e9567474ef1f85e13eb30c2c5517bf207cd8c635c5c42cf553bf855cbb968bc9745b3f71115e2fe30e424762222a32dbf42b4f5b8772f17a76c36c79dc6483c63c65c9162323a41af0fe58c6b609fd58e8cb290224122dd01fa67463f8fb1cb1efc58f8de6c78c223b630df0319328d3891f881aa29f035cc7ac67e3561fcb18fe3ff64db80303e27dbd837309eb669a63f1925e12dccddf6dc0181ddc548fd14fb6eaac63d70fb6f0810c6bc3ad2c80eb4fb6e80d440d03f561f6de1038635d3d536c2042498b739d37f14f4f5985fa7b5d2a76f65a8c2ac2957a8c39d6dcdebbd7b77e8c2f65b663fd9cdd else 0x8f68dde471c6a4bebe6ec0cdeda31be55db66ec11c71bb7608a57f4b7251db26ec0ced7b724de5bb3bb72492c8cf17b7638cdb9e5b91d2a9262dc8a91467a77e5ea9f45d576abfafed859dab2bfb6767c49675916f65ecf4697b5db61927f677af29be372bf5f126f7118df2eedc14df1c944bfe91d2ced81276cc679dc54aa6124f17717f24d2e8cc5b9228e8ad89d3f3415f8d5b7f5c699f2ebd5ae4fd2bf51837674611191d6efb2dfa57e88cfe3353d7fc5cee2fd76f61dfc059e22cfecbf1a19efd2d363c72b5d1b6928edbedc73b934a25de38e39e4c3126944b25da5a43f8b5d3b6fb71cee5de38e39e4c3128964bbed69ec74b73a3a63f2de59f712b92d8a9b8bdf927f130967ab4dfb1bc6bdf1d96db9d5d5986e6132f1cf1df259329a62593298497d0dd3dcd8ea35ef8ecc36ef4ede6def3b9a4e3c7bc7dc994eb1329b4e343a87f1792bddce3c7bc7dc9d626d38d3013407f1d337a8eb789fa7b5e8f6271f7b4f47fd203fae89d18d901fa7a3efa67f1b2d2cde379b1e91679e3f89e6a7fbf8ebc7a00175da9031e4fa80c49ff5009e0abc7a031774d38ee84f02702f284a2314366c3f8fa45ef353f4e3bf83a71bf1e901f8d6137f1d9813c1ec750b125f12c9f511a29fc64f5a625b5e149cfd24deb8c7e692d3d98758cfe38d53d9fc71eb4fe33da89fd5519fc71f99c44b3377c9609e0f610f1b9550143fa) else (if i < 3 then 0x29f25ade3ed894fd24dab18f5c3e4b849c31f6e4e68d7875a5901f25a27a3d8893d554f93d1ed449eaec3f137f5d3dd12849c2870c7f1a30f66870c4b3ab4fd4ef62f2cc33eccf17f24e9dc03d5d358d7d4075811ba79ffe81b9ff903f96132f4a07e93ca33b57b7f1dd193cf1f9fc2063820fa80f27d4051d89a4fa80a321279e8af7e47fe5cbd3b01b11cee7947782382794862793ea3b27534b30aa46af0b36a682b26dfd3b5db7fcee79e3fe00e4fb1153cd6b837f27e6c13e279b27dbf1f8b9de698df8ba22b353f576e419176fcafeaed279d80d88e7747782382794862793ea3b353f57550a84fe34bf4fd8023203bcd343b5ef708f6627ff089d3b15b171dd29e0b47c70623bca3a96c4fa8ea4292a5360887f1139f9f1487212773f88acfcf8a4b58a87f1e11714a51fecd248cfe38d8237ea17ae19d2bf0e294a5b253f48b17cc5299b0fe3ab0fe22f38db8774cfc38a529ad62f7e78e8e3ce3e421e9222fa49b14f541929fc7138f48cfc51feca7e7e39f23df138c8f61fc71c8443f8f3f39089cffe3fddf9f19bbf8727cb4ac6fd29f95ea5632222e2714aca8241a74fa56635cde94fc52beba7bdc246a2592a18a82a2a543961f8de2ff892ce4eceaed6757859dcd8536527c15af3b8b734a9fd8ef742fd0d55fe813a2b286407661b6190ca7480536b80e93e1ae3914f263afbf86bd602b1fba8a8aa9bc528 else 0x6f022b63934a9a86c545554d28aa9a03d14effe4769904faf4ec321e365d0de7743559e17e1ae50d596269435155664a18c4d6f73674bd74cddf464ea294e15e1648d3615ed951b3145244bbfabba7a9943209f5e934a1bb0db2fcee6956785f86b94356589a50d45559ca82626b7eec689bbe8d130e56b53f93b39777e5f134a260a343bdfb026aecd9bb82f43f44c21e34ec36cbf3ba1ad902b3c4bc2fcab314351144c21e1156c6c4a9e15477706ea99c38a928ae418e77939f3979cac551ae9e56c2fb1e7e7e5f156642edfc71e92b7e2d9f65a84a9fc4d673737578cd6e739cc3e6e3bcfab7f5808cdbca7375b787b87f95e62b2ae27d5b575a4043f59c8cdbdc7badfade37e1fe22072bec56d5d6b9017990e1953cf627f98af359f87d6713e3a53515ac2cb269fc71a4d1dcfade7bf330c729873cdadcf19b0fe3e9f2f75efaf4ca33ead0c64933f1acfefd9d8f3ec440d9f3f1b11076888596115f5a01681644404fd9d4a208b8b40251ca9fb3b3e88b8c987cd6356a518c9a7f1e98f498b3dac57fecc3ea3bb8974c7bf171517280fe3bbe3377eef4d659afcbe4c57b1bcbe94fca3721dd7b19121714c5355144f0dca9f8c987acd715efae9eb7bf88180b0bd0c65e587eef5e863269e357bae3fefe29ec7b877c9e52b1d0875552b5592dd1101a6b6a882b0f3799e69442f9635f5fbeb1fc8ab402d02c52b49ea8)) else (if i < 6 then (if i < 5 then 0xad00c9df270e4883e9443fb9385a01e2227111791616825a118b402d06e5441c4d4f93e1cbf72b8eb6f93ef8977ab6df273a543582d3592b44f837273850711078887c8bb1606826295c282a544d00d6b93e6d55ca7e62ab947699cefa2e3a7c7299396b1f99e27c9f0a54597c98ee4fbf2b7c9f0c64d93302fd7622f5049f3d86cc4c1a33f7984467efa8de5318b6611547680d0f9e89b21984467ee95d9cc5b3851dc841953c6a4656711926b53e913c66c3e8585c64fe98ebcb4fa4e632467e3303df4ad77f1cbe4c7bf8f7ed44ad953f445c64c03c7d2b51d167c9e12b09b8c8579ba7d9454dd5e4101586295a4dd24bd3be9bb4f6f03ca0314d9f5d34ff31936fd3f1a21bf1a3be4f495ae49ea3d6df2712545cc6a9d6f0296c7aedf4e6354adf4b63f4ad46aef93852a14d849eb927093d452b8537869a78a2712545cc68dbc613a0a570f31a27bbf1f93d256a3553e7b0d9841c4fc627d457e7b51ff5c3e7a16c8506189fce5a7a53d1469953c01ee18fd2311f7e4f09584dc0789e0b750df7d3963a55dd24f4062452dd44fa31ca09431d47fd3041b788db1fa1e0aa9fe692aa7bc6df6dc93c25613708aee8ca9ad02f4efa56d7d418c2c450772504c50ad3edb0d5f1a6c431d69f6d852a3885f458ee3e9b180c9df6d8537290dcae357c5b610109ca873155bd4b6d062db41f56db7063453edbc357c5b786bc3d6b else 0x6f0a7316de1aa9f6de14ddc44feb62f809a3bedb093d6f1eb433892deb5b682950c7d8b6d052a68d74ebd661d7bedb093d256a2db0a56bdc36f0a6e63ee9b7852b516de1aa80e3edb418b6d06ba55df6d852b49ba8b6c295aca9f6de14d8634edf6da0c4be2cb7db7862dbc35f7db67270a5429ec5b674f68549f6de14f5798b6f0c96fb6d052a14f5798e51df6dafa7abcc7ad87c19483ec1b785098b6f0dac597149ddfdce0b393ae5fe977ccff2698974cbd6dfb9c1cbd7cc4bb74b136dfba72f2f9bbf97d3fbf59d0dff97d7d4fdf8d36fc6e71fbbf95d6be7577cc3da5f739fc9d626534f5b7e575af5f3132cdb7e5eb9bbfae9fdface86f4dbf1b9d0abffc9dfdf8fb80b94162693aebfefc77c7dc9d6269addffe4fbc4ebf8cdffcbe8920d7d77b9d8beeff2fbdf72758cddfcbe9fa6df8e2fb4fd9ccc0b330cfc2fb30c50567eae497f1aadf6753f48dd2c75d9b1a66a9bf1b92fd3f2f0cc0b17eb9f85f38c5052ff5725e3f1aadf2f1cfd23d763f8a66a9bf1d375aab7f5c6e7a2f401f9fd1fc58b854497a02fc760f1ff304672773a068a1a8addff2f1b643a258b63aff992dc10f7c5b14369bff325b821ef8b6286dd17f32e8962d8d125ff297a3d67aca277ee8ad12fd9c9dcc6ce3d8b9ab7d9d478131ff359ca167767377fcbc2850ee5e1fe6a1677fe6ee85f70615f6728598a16a896b7fa14b1429eaec7fc) else (if i < 7 then 0xd6618ddff2fcb145fb32c7fcd8ddff8d7c3b553f1bad8fadbf9980ec6a8af619b1bbfad876a8afc6e9faab7fc6d60dae771aff286c43ca26ae9456946763363c85a07641154e4850b83f94e628aa3296a7b677f3710d145699d0eed5b7f3710d1457c363a4391f4efd270a2c509199bbe8d9ab445faec03aeb53bf57681a2c54915b36fd5d19bbe062ad2bb04eaa77fe3955e3e818f8442515fcbbb58b170acbfea57a2134efaf9fcb0335500fff486aa91afc479fe753a7f74b3d26dbf4855afc68eff31aadfd71ba58a65821f8dbb1e9f3715657840ccfefef9f0b5b78a2c44160478873fe4222f03767721f8c6754df21422f017cb7677f90a76f4dfe42fa17e96e86e9a11bff21422f017ceedbf479868bfc85f42fd25e4de9ddbbf3e8ef97e4ba6822375bad893475fbf477cbf5f7fa3d6c59af816eb6322da989a5f1aaaeeff32bc5685f2afe62122233277f6ac85b8b8b791188490f9adfba6c672e91bf8ab956f310911ba2a9ffe2af6b485902e2fe466212234ab17ddfe65b87cc44755ba7f997e2c86f957a4b1228c83fd3bf9d7f3119922bf1cfd3f8e9a62f45ffcd890e7b59253a33bff6d8a6699b6e2cfc256edb47d5c6ae624d2c985b7f5a23445fdb6813e91a64b407a34d7ff9db96c7312cb6da09b7e4cafff0b7e6259b9b8aa3ff8b9318e62616dba54b975dc749696f1781ba46f96c670adb79cb61b695 else 0x1319445b6627f748dad49db4bff6d85b629fd0df57290c4b261cffb6d570b789648790ecd6a8d117f95bc4b34c967925f7fa77e7f6ade2596dec922bf85bc4b394947b5ad59b38a62d6a9ab38071dc937fb6c4462d55176fdf891bc40bd156f91aae16e46d8246d857e259932fe16f7e2596da1b6cedb5193bf877e2424a3bf1eb95d237db6804680db4a891b20446607c8fdf156dc5d15d7fedb7288dca6ded891b244db25174cc749691f0dbc3d550bdfedb40d5744564efdd9c68ea24b3cf72ee7edb0b6c4462becff4ef91a75f891eca3bedb2c79cffb6dc923d1753bfc3f65f36f397d1dfde36b70d3b8030260963d494848c45228b6dd2b67942c37609e19c5a90aa8786302e00c77a8737f86fc57a7a14b4f59a880d16bdc8fb9c5d5756cda568f5ddded7f2c9afc5a347b91ab67b57edc13f7b91ab97aeede3dafe1f1bc6b30bf168e436f59b785531ef723db079f7e77cde6f7c498c6f8a9d76b83cf19868bfa444ba797e2dac2abd777269b4921afc5c5803cb7261150d73b27dfc37aa5ea6858d3d6ed173daa3ee719d5d5b4695b3da6f77b35f2caaf5ed1b3db03570f672f6e4afbdb03578f6b1dbe7b3bf0fcee759b5ebda3c11bd6edf174dfbdb03dc099f067bcee6f7e4d8c6f924f3b662678d04497e91530a12f5edad2ebdac772a9d49a22f5ee2d0de404da491172a529fae09e87942e09bce97acad6903))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x90d73aacb7e69cb7bbbaf97268efbdbaf2859adfca16fef4edf72c5c9fcb80c4d04044f7aa6829f04e01ef5fab6f8799f396e3dcfad9a7f2e0302e34b82fbd7ecdbe1e5c7b9f32c4f818258dc4497fad034e3d7e569f9cda7ff6711c139787fd2552ebd7b6e5ed63b954c2f5ee392ef2552e985cfce6d939ffeddd5e6bfb7deffbc40fbc7ef27bcbef0b1b9009d3813c2ee85bd3f71ed65b07019ecf03d9cdd87f1057cc7a228bee154c286a12f6b2e036e8b9f95f31e7942f2a984ea84b9953f81b276a697b596df3d9cddcaa757b5971f72553ab9661fedce55df9ded8f6ee5ced87f036c571bbd9a0e36e4aae75c3fdb1ed972e766c9d69efbf7bfff6069562571829253ad39425cafbf3b87f3d9732cb4bd3cefbf2cfc3b524a60eecdb49d5bf4ea0f49c84c9c7931fdbb2febd2765fd9ce93b57ff9c0eafac27ec1638787206eddffd288a2af5ed857b58ee84a22f5ee05e509445c27ef3d80f7fb63db9ced81d6ac3fdb1ed9392407dcc149299655bedf9d973f1d3260e785b727cbc1d822f051c42f7e5fb9829da9253b529c26efcec9e773bfedc9f2f045c92fe526b877df9703eddba4eae9952aeedd9529fedd5e5dc0ff6e77b098e09cbc139720ae7b291f97eb2bfcc7bf2524fded8bbc71ca425573db7fb098c9fdf82ec2a3979b523f2fcbf5f6791bfc13e2f7495ed39c14dd173f37e93e6d495ca7bf39e7615 else 0x136eef69ce3ce52536b982946def304c03cb9aebeeb4fcc2a327a4feb929cb9961fec2b24bcb94ca9e2b9726c3f27ebed49bbf9fafbf8f7ed4d3ee75f93b2a60fc1c95fdbb2a482f4d878c9d42c6437eb7aee9be7b8751df42e1710a27b58df8e0c537d0b485abc769ed8a17cfd0f690b5dada0fec4349d4532a538cdd83a4ea699528a7298a7ae78d9dcfa2946db9ec2161371d4779fdda0b28e70f7bd5529c1ddba4ea6927534ca93fbb7530c6193b2a39c73f27b3d942ca6e77454bbee0f690b49baed8ee90e5bd138ae267d1df2709e87771f6859abbe4e14285cc1492c971596114a5e79cb680d6ea24a566fd774e5231d71ab13ae77d4094b203ae3453ac55a2e8eb07267e5dd7edd23f57875f9ff690cf45c2763e775691cf45c65d4767d9d975a19b9cc9c0427329150b0fbccac920681732e0d071995137b2c697fb59e4d27a492f6b2db37b39bb244d24bdac914e545732ffd5da5ec9a6d9bd881eda125ec9a229c935cd3fcfc1ce557fb9fb7f72bca5fedb997fdc959eff9dbf87d7c3f73ee7fb69d7dcb2dfcf732db2aeda7f0f4b9a12f26e596fb9914fbff3dee339a7b618246b2dfcf737ed8658e99fd877e7f4a579fdbc1425a25adfb61fb6e6091897bd2bcb13cefcbd8183997f3f5386af53f7bd965f9ff3ddfdbc14eb7fe0a129e714506de7cff9764879889e43c6affbbfb4bcecee0a4be559729e9bbf) else (if i < 11 then 0xbf6eaf81c7779fdbcfaf3fe7b9dbb0749d4d6da53a8be7f6c18b3f7ed86f6f048de5e5efdfe701f7a4f3e63bfddfe727194f6dd95cf06849ce61e84b727b1d93b773ffe0073c342fbfcb92cdbd7ff8339bb9732ba4b35f045773cf9e70cf37f973affcf3af9726bf703dff3aa1161152d27dcb6ddf4f7eda855143a9ced154775ce8efdb50ea72fa84db15fc14c3c14bf7dc7bb72746de5d38826aa1166349680b763b296fa84a9d34f19afa754dcd3465f509dc52fd3f509d3af2e0cd2d7127f04569fa75c14b5c7a7d5ff4eb4fb8f54f156d3a14e89ccd4c4249610b0063b296f576d3aa6b32e0cf285a2376cdeebb9465fb77dc55f7bebbffeb33b8b3f822b7facce4971e9ff73333308aaa612b09380313971d7acf8d71b9e9dd56b9111709f858c29e3bd5de0ed15985e1d14a3f1b1651f0e8f62ca3e6e3c362e8a5635e3c3cdc37e9aff30bff7f060c3d798675daae62f1312d1876ea3f0fb75bedd6fb753d3fffdbbb761db63958e3946fd27f4bd7777be3bbd75c495f8b4278de7b8af7e1bb17b87762f70dee4625b5a4af6af7e3b8da6b7b33bda01bdda8c4e3cff54c39ae8f7814bdee4624f5bd776552637b5fc5530f3dc5535bda6f675ecd7c5732fc389dd692a92fc4c52b64d276aab1447b91f49f60e5276a5ef722fb16858bc7716fad530f5e62d0db2ab5862d0cf6c0fb072a9ef6c0bec59718bcef434b72 else 0x37f5bdc8dfbf82afe5fad8b4c25eefb175d6b097f796fa5fae7e379eea3f1a5fb025ab8b14ae7e97eb9fba4ac08f849cae658a269fa4fadab9ee24adeae2fc5b11149dae6dee424ab8bd771ee92a62a4aaa8ebf1303c777ee9985455708f87af303cf463ba3af6b260aa72e685dd1e27b6a4a4f74b51d7af30236307b1c3542cd8bd9d3cb1dd55475ed64c0b8ae7ea1f74952d4c51d7af3060fab1d95aa1774a55152f7e1a71dd1d7b5930768bdd1f0f67398304da07aabbae69eda8abf78bdd315a5ebcc1bb7e96b08f87b5930237bf0ee99a7b6a25b57eeb8bdc84af7aaa5fb03843d17ed5084be716284ebb3bf506c8ab956d586df97a5c7ae7dc9bbe8b9ab47ae501beffedd74b2e3f7d96fb9407ff62e5f6916ed117357eef60614cb2e581be3425f8c658bd356bf7bbae63427d7eff45da2ebf5d3490868c92571cc684bf1a3606d73477c851fbfce3dc67a8621d0963c3cca237fcefd8bdf87a5c447f86e3066a16d8a693c65fbfedbdc672cb7dcbb2f68c0e28bda65ad0293d7f0d1f5baae9eda8e29e316884b1ef310438ae58daff6b120e8c5ed38de6e417b59303038f49db1f176e9d5cb2ff73c690c6eb913d81838f47af2d694bd52c96bee6b4c5ea9cbd73563a7f6fbac5a6dc46a9d3d4d58e0bbf417f62e9b888b1742eaf6ecba5f3f468bbb2d271f73f57eeb9039f73b753ddd6fd90c6beeb7c0c56310a84)) else (if i < 14 then (if i < 13 then 0xbcc1e2f59bff358e32715da39e358ea60729efe6b947306c97f4b1d5829da8e51c850b013c3d27093a36fb05bcd46e0c4aa12c7bcc8a90c5cc5b4ffbce892df725a1698bbec579e8ff977e7f39da2b4fe5b92d0b4ff8864258f798651f01e0863d61396fe9fb8f6d37b473962f1b87f548d8aea3702a7051b76eab6f068d927b44ca2e7749c13e27b90e5a192d62983614b04d537bd119c57f314486d8b7cfafbdd0fda5bafbdd0b4d8b7cf95375a9aa6bf1314a1695c382d11ee45e758b428b685beb8b14a1695a54d5356d7e214146071e1d4a7e5b1d42d7a71cc78c5b836eefedda56d7af0a0a30382cb4d3f6ecc735ecb763d2f69c141460705e1ace6fcb9d63934b898d987edceb8c1377f371ade453f6c51c17956fdf970776a5d853d7614f76a74ebc6fedfe771f4c5ea736ef411460705954fde7a29fb737e3146073b61f1460726c3f6e7452b39bf67cecfc74e0e705e1e987c5a0ea757171ee5d987edceb82f2f9defe39b6d6f028e771cfdbefc9f8c59ade3eddafb7315ebe2da1981cfe63d5fbdaba71fc62f14ba27c7144062e52eabd85f45181c4cf79e6efe6b138bc2282f0ab3d305c5ee5e02f97ded4bb0f3b8feb7b60705bc22df46245bc687beacb82d05330c0e7971634cc2de177028e5a7859eb3e023dbaefa3a5440b3aefc7d7016b1d91075debdaad10965fe5dc887da051fdbff3a85345f79b561d else 0xdfcee6fe5b17bd81c9bbe28c5a105ae197a672ffc75aff6c5e0ee8a0b5ca7fe2f20a0b7318b8c2f2317216319ca2622fbcd78ddff8c5bdf3fba69742b82dc6c1df16ca10b7995b9d81c16d0e2d7981471b8bc9bfe5b82dd952c6724b6bcc3e3b986ff5bce3638fa68e0b5e62bdd21bee3029feff5b9f013b4eb1d4a4df73ee306e931770aff4f88bc0a714beff39f17905e71471e93cabe45e4b7dba5cff6383b75df9c9ae22fbcc9981f1730ffb237762badfa60c46f5dbb75524f79f3985645f798ce12716ee75e2a3c0c55ba8ab73cb15f52ee9c5fa7cb4858a528eb5b17845e4a30cf52e057e0b768916e3a8b6d254cc5ddd3edb40e18ecb6d0195f7f6da0963b1331d3d2302f6db5ec2bcaa528bc1de8997fb450b123f77e2c1386e31682c56f3deb5dfb3143fbddf49f4cc24a8e0a30382c2c4390adfb46d5fd09ab1651276afabded0299e9984705181c165625a86a7eda9631f304f354bd81c7e3b09a7ede347e77133dee47719f3979d63aa77bf65cfcf479b370f0c5e9166479181c2b8e8db7eda3f1a3828c0e56753e8f70d1c73ad3cfcc88119fbce4415ffcd680f9b11460711cd1103f6a208b2ceb407e78b5516470597a77ed8bc628c0e31cb353e2dc314639deeeac7bcf553f6a208b3ceb407e7b039d30fdb146073f6f1c916e0a6d107f6a210b2a3de69d435a07d1e3624711e5b826fa3f031c6c0e2522c) else (if i < 15 then 0xbfef3b07416b862d218a1a3f1b1c6659b1ba82d4459d0fd1e616607d1bed5492b1c82f24b4c4d32ba5258e3358ee772845b58981c1e77fa3f2ac66741811f818bdee313b026b9a55638e5ae2c4dd5b795faf2c711b5b10708e4a957d16662632b7444332da011666263582110f8b53a52c5245a48ea7bdeb0d58fed748f10b10bdc8fdd39e245296948e747ee48ee33fdd7d31c42f11bc1951c1460711e1161621786975bf6bc9c1d22ba917d0dfa360de11c1460711e5165796c789e1ed153a917411e8c93e913b9d2de2adb03930db7edbf1d74f1d6d227479dc37ef7234ffbb6c5af7771b1d5dd63a85af24469038c4a2ca912c8f37e92114fc24028c0e3d1ba10649505489e6a7d1ef98b70c53c123dafc51caa9f3389f8b93f1712282c0e24708a78a9e4fff1bda591c47b477f35eaa8f5d9dc6f4962f4a3f4a45e116aa914248aea3ca8fd8917151e748a6297a4468f1a408e3039cfd223478c58d1c144796e33be8fc02f023828e7d23a11c71227e86f7c5e047051c7a35d6f8b74851c16975437c5b4f388fb58f49f79d206df50f27edfe0fda98caf917911f92c51f5a32fc67de8a953dd698a035feb4d45e37e36ff3987b91a28f682cc91dddce9b70c750b5eeee0cc865b70c7577659045af399a6d072fd62f1a450e6ff8b7191ed4c29ad0548a60b4c626a957f78914b32cfa6ae923deff23f238db03038915c else (if i < 16 then 0x40453deb1323f724776321a63dee3245f3638122e3245518b8c917cf5a928fc02f00d847181ce2ff622f723f724772408e0a1cfd6b48bc0fc62d0d20cf585bfa18ba8917411e60e27ee488bbd597fe3c539e8f4a5551fb87a4e8007a5be98e23f83981c1460711e1161786801be3f0ce023d747ae66bdc51eba917d103d0303c628c0e23caf2d6053c10f5c32a44e3d05c92dee87b9e3f1b8f72df8e60e9f1eb8913a3ce3d04507bca81ef7237f023d2748f687a387ba63c69118e38c4a2ca3cb90adf1eb94623cee3d1a41ac657a80bd63cf653e3da0ce647a0a4505c17847e1f743c6911a3c63828e11f44f53f6dfb531f5f28fc95b2f7bd415f8c5ae7400a98bd75f8ef048ca3f1bf191d723dc57ac6f7b24047f4798599e63884e6a4a7f2fd68fc63d0c7a60b4c626b3fe914b1e96451c707ae0b5c6dc5eacca3fa3cc2ccf320a045dea9eefd2221e20e2c6fce1d2922247e748ee0e92183890303886a3c2c42f0f565be91c23f087c21c61838c0e1e5895e59a9ee922b83d703ae060e656fa45cf1ee7b8f72f9f7a3d243a4a446389017c0b2872fb81eb81d71c470a7a77a8f9af6dfb53115f2c721566fee6465638df8fa54baf5de35ee6c710fd1e66267988a75f860e381d305a631323c5deb2d3f488878800307120709a9108b0b10bc3534df48e11f84003071c36a44a2cac4af28a16f59f54f6cf6ff6dfb64d7cb else (0x1c82f22472028b17a562247888800183890238c0e77be7e2c4d800060e2408e0a154384828f08b0b10bc2cf92f42f57f1bc2f29ed9fdeedb110b123c4911252baa5a2263d17d5bdbbc7f03c8fb6780 <<< 3464))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x110c59a40804a243a3a14ba0299f9e559d1c231e9c9b9a585b9953565797504e9520511b4f93949296919890541d4c258e8d262421228b8a8c89284d8727521f8685845a88838f828117, 0x20685010084830504038281, 0x488020809078606858405830387828101, 0x1030a000989880b8708860706858405830402828a81, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0xefbefac23636993f6fb197d9ac67abcd1ac69a85aa06babcd9a080a5b72efbe70dd976d6fad8e1d33d5fb2ef7a3852e3973e7a33d9f37260dabba39c3743369abf8e8e8a74b130b4bf7da297375b0b64dd5f2c5b577b3bae9eecc7ac9485d1dcf3cc376ac6cdb9d74c37bad76ed3762c2b2b36c7ecda1f3ccec0b22ee5fb8677ae199d4e2e958976af5e5e2ef5d0bad7cc9963f6331382b983292af2963aa58edf633fb458d3579ab58d750b640db579bb52df977dd0e1c32edae35b1cba67abf6585e8e54b9e5ce87a34d9f37462dabba3ac375336babf8eceaa74bd59185add2fb552eaed616e9bbba164dabbda5db4f7865d66a42ecc0f3cc37abbd6566e0eda61c5dabbf69bb96359d9b73a59b53a1e677ab12ccb02e970d2fdc343b1c5eaeb59177afde5f2c2ba976ae8726647f7edb306d9db633f468dda4feff71e5f2e86c6719fd5270ec69c79743534a3fbb521ed776b3fbf5ef987bc372ea5eee567b43dffd38f39467df5779ff9b27cfbeffceda3fbd0f6ae8af2e8dab1f7b574579aacfbdffcd6cdbf267dbd1ada6ca25215f77f307e9be66d736cc677cba175b86cc36e2f9763cba1752eb77a3f2675675539b4cdaf19df2ea70d786cc5f2eb79742ea6a80ff3933c7e5dada658c79743280fcf869c35e2ea797436407f5b4ca62c797432ab3abda75e5326f2c1bd30b5fe4d8ade60b21b3ab7983175bcffdb2 else (if i < 2 then 0x5dbd2eaa6f30652bdcff76b4cb19559e354c19e24db19e326e306d938206fdf9386adc4c1adcadf2a32a319398ba6c4cdd186937561719ddeb0ac8e1d70ed8bbd61595e5856258d645eed6e11ee5adcf2a3193a0ba6c6cdd66ed8cecae1db0ef8b12ccf2c4b1ac8b2b551fd7e6ac7ff28b96399407edf786de5031e7280fde951945ca62e73983fccaade503dce5d5d3943573073f963786ae9de1aaab274df9749d45e6ec964ddddd3297565dc591e595666bc7e5d275176533e1db0ef8b22ccf2cac119f949c38f2ed6c6e47f545ec759558f2c8ef01f9625563cd72d1fc7993ac594ef0d5cc1b68ae57aa76df93be77518e9a9e298edfbd05f66d67de5dd66758f6bc7e5ceeb4b18f3059f777a63ae3cfdddc58f3f828fbbb858fce3ce544119f64a4b1cd9367baf3063f2e775a58c79777a7db963d9ddde58fceeee963e1c599e5ddc3bd1f777ac79c9dd1f76d3a65573bc07e58955cd711fe6c80f7876f9e658d5467866ddbdf97413c3da3ba8c7465a72ef5976bc7e5ceeb4b1cbbed051f7770f2efe1aa88319403b1831f973db4b1cba36ca3ef7858fcf2cb5ab1f7be5dde58fcf2efacb17a8824a6de1a0929a4cdb3ede8828de8ae60ae60ae60753dffd54f7ffbd15cc1535c67d04f1bd17a9a9b539f3a7776a45539c13c67d04f154f1d5bbfb3d1be970cbba3a59f37777ed5dd1e61cdeaafe5a69d2d0c2f3ef54b else 0xdc2f937d635ab6aef746ba61f9b376f34b0bff3cc36e66fed74c006b5bb69b32dacddda59bd31b8ceef5b16f5a5c3861d316a5b96379772d0b32ef7b77edf637fb858e9579df58f350bd40f7579f352fb977d8dc3f65db5feb600e99eafd96f7a00a40e5cc6f474b3e608036aee80e1b43379abf811a2fd204c2f2ccfbbd20dad85f26158d02dabbdd1aefe180f412f0846e79e61b6a06cdf9aef87f6b5b769b620282b37c66a4ddd8de67004116e599c3a3bdc383538b4a04b6aef79772deb42d6b1b937c7f6c16c70e8e9d1df1e5deb336383bfaa52f63be3cb33bcb941d53bc7ddd5dde42b1aeef30f9685ddb96bdd1ddffa71e72bbeefaef0bcff9fd91df77ffe76e3dc1dd566af2cdb56beeeffcfbcf3fadeb7e4f7b6e3b7d39be4df719da96c70fb87ec5a96d796b5b1de8fc9ed5da329cdf26fb8ced4b6387dc3f62d4b6bcb5ad8d4f71f9621f3ef9be328bc79ffbeef8de5471e7f9407e53173bd5945ff7c3552556f573fddee258ed476a207edf93feb60256640518d36f660a60f19db902700f01316e5bd03796f405025a76b7f8f0190245530520e7a604cc24c2e3382380b80d882bc80a068235d1fa730930b8ce08e02e03620af206823bc06d80ff3563f6f5d3cf84b7df18f3fed01fc79ca03f6f298b9955bd5ffd74ef5650dcff70b12c76a3b515d3da8ae9b036fdb0fb3b044e0ee04e05620c84bc83a10b)) else (if i < 5 then (if i < 4 then 0x6ec01e3c45bf6122e522e34c2198a98bc6708429c0bc0cc42de42109429db47f9f15cfea17bf2e05a6f4b2da1803c82dab768fcba58c79f038f3fca88233f2c7364b67f9831f9702db2a71e6c8cfcace72a3fd32ab9de02b80fcb12ab9825a3fccb1be2b8665dff6a37c7bb7db680b40aa5e7e44b1da8e7e02842dc83327fdbf574413034efdb5fd6f48b21b7edfbb7d58fefdb71f6a6c86d517d9fbefd5d1bf5746c05fb0368a8ce60c83d662475af5f8beb90cf675e82ebdb5d83765aebd705dd63bb0ff6705ef7e411dbecefd39910ba06d26482d0d790ba06d270b4351170481681740da60982a1686b882a1686a24f20a85a1a88222f60dbf10e0dbfe74c3991c12a73273298ce1a88a26e0960a621a88226f22488b176f8ca8b266aa8caedf0ccc577f7b331c9cc89e29cc94c9e3386a24e07609e220893c88a1ad50dfce9ce78e72976ff3ffff9fed1d1fb096eb8a1b911589ebce7874b1356fdb259ce19934eff0e653056989332d32fcce248a22ce0a88d305c45c4451244d1679114551476e3f9922972f953c88a12ff9febd98d7b3b28edc5272950dc947f2269aafb5ebb5ea52457e54f5e730096c8b45eaa9ccb8a5266051e452938a22a8bb83025414a60c89228e2248a22a8c3c892288b22ee44d1fb457a97ea6333260c45d18791445dcca95cfda318f22ed547f2309ebe45d12dcac8a33f8f3913dfb0c6f else 0x33d7235c5f759bd530e234f22e8ca34c58fcf83183788d3c8bbb68ff3651fd4605de9b646f8beeb399c9298f22e8d236d872339836d151ddfb47aceea7e480e3dbafbc4450ddb1f1fde4751f62c7fb621d98c79037b467f78b963912dcb1e12d130db751d23fc3775a071403c8923cc44d1fc79ccfa3f69038f28044b72a3f689c905f5f39253912502c44c07f9ce03f6907ca0912db2032a739837a229401b7693dfbd4f9c920fb0314376c0e539ed8fe748e52aa796277b3e3959639aa4294fe78e738bde761cdab1fbd4cbf9ce8fdaf3bd194376abb55943675650dbfcb9a69b61bb622aa2985b5ed88a1b3c678b3a2a33c54e260cf0c0d5307f3714d54c4e61bbffce9aa60ed8e8f5fc9fb670551dab5ebb484ea85ebd7b486ebc90fbaf3982488e0c8e6f8791d8d55e3922755abd05ab5d915016ea45d6d9abb23385b6c6448dfdacc91d919b8ca50a9a150b668645b346225e23512ce88516fa2911a8cdc2310ca210b714328842d45bcb6a8651085a85512f619bf12183539a1e689c67443844e1158a1544bca19443161be9b75fe62eaf1bd155194cdb68aaecf0f295e1d8c4cbbfb1b77edc0273a69bb19a1a687c676f50ce10f844e2dea21e5d8a154339e1869fe7f536c7f5f900a35b29835f7727e5dafaf9756f9bf900d56ad0102640fe5dab4dfa0546fa53004029303343710f3a15f4321b70870275f10240a) else (if i < 6 then 0x88678876f40902a37d00142b9018fda4375f544e3ca154439a18a77ed2271e510d58f44da457546491bd17bafca2546316bd158f3da76ff201b96ab46c7ea47a6d243aa476df52493b6fbc93f2f137594aa9a734a4d2bc4b4e947d2a95dc2592489b8a451352af28e52289a93528ee511fa9269db7c929eaa525a92a539a56696e674ab84b24eb84ba4dc526a59e524a4ded424d4a29562499353d293e12b84b6295794a352551fb496ebea97d792638b217a96dd7e52aa5d8acfe3cee5cae7ed25bae497fca554b39a58939e97b49897f29776a611fb499ebaa9e530a536ab338cfda4af294629b3e86e8e6a4aefe499d6b926b7a6f24e6d5aec9df6f2eed8e530a654db163f2e9631e5b1fda7dce9eb6ba63cfdb35b1ca8fda7deb926b8bd3b18e34dbef24a72d8a65177380fda7de5b1de60cb1b7bf7a9f7de18f37143722ef6c7f7a72c72ecd75b9e3f6bcc547b635d394a6d58fdea64dbc35bd4f2ec73a3f6bcc567b6a1ba39f1d7a9403231faf5f9f8be8bbbcc19622940ce78aa9dcc26bfed81062861576d32eaffbff8a1b2ef239d3096fb4d6481edab4f9a9fb7643f43a80dec95e38d4776dd5e4d7b69c453b1173bc514e13c94536e12a86a265c5b51c528f2d3e500b6a38a294eb177da7cd369f3345cd2b8cef3ca51c25709ac532f2d3c28a528e7807a7da7875e5306bf3f69cfb4e0654ebef0bbc2c14c0237d else 0xa7fd48bdb7552576dd5e4d7ec9ce04a2a8d3c14da7f85f89839a7b99de5de784eb84f26dc27132e294536f2d3de8a528a2a8d7e0094eb5038fa0e880af642743579425101541a3cef29df42d647ff23ce726725a99ebe85af3b4fc7da786481e8b7fcb4e0500e7afb4f0f2d3818ae76500b6ad343036c7d1949207a394657b213a45406db42cfe86c22d06e283514f28ca20141a8450ad68447d19eb6a153aaf42536a193aaf9f08bc233145bca338908ed98354f085514e68526a7a185ab8f22d58a4753e2dff1e45bbf6d1f47d100de8ee521440533b3e97af297ac519f4bf3f3b7bed3e6481e986a45eabb94028a73c7da7cf3150eba7da7cc9b3f5ebf3f75ebadee6cf80d5a682b48903f6f76a608e6d456d9bf78a9dbdab438a037a1d0f77fc5d2a011c7969b0ad900b6a38f621bf99dfd1161749d14e119847e28a51cf238a2945bbe3ed370ba4ed3ef03307711c790b4158aeff418d37c790b6b86fbcbb4ffc797535f7c07cb4d856d132f15f50533b4db0d78198ba6af10b7969f42be9d4c1af80f0b4fa15f5b7a7c32e1af174f9753cb4f10af13c6c956f651871e606b77c756c65240e3cb6364edf18534e3ca69db8f8520cf4f32d7e2d4501cb079756d988a78e9626c71df01fed3e457c8ad9a6c03c1380ff69f2d3605f187dc07c5d3774f8067969e115e115f4d3e9b1ddf63e03c2d3e857d4f80f8178ba7c85))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x3cb4f10af10335ddf01cfb4e0457867c07c0bc5d3de14f2d3208ae0419ac396ef8ddf174ffe76b547c2288750ca02bca1d4332d7f9cf5f12ede41b435b03c7c4688ca3b29a84a6f5fa85a6f5fbc8ac413063ca328eca04214ef47c47ca32cecb76c4b18f28cf55c27c478519e9d96c794671573a7c47871e609353e23df8f300947c47d233cbb3cea169bd7b4f663ca3385d9c214e7678b11e1467ac7946716f3a78c11cfa33871e51981de4d4f8a545a9ca55ce4753e29fc5bcf39c27c53cf360ef0539dfdfff6c450dbd35d1bd3b7a927f01a34d0568eba6e57f6a43101ff9d2dabaed0c3946b5fc54f2d3615b3aec28f6efbaee2887d01698ef443e5d7ff5622c01d20d7bf63cee123f1520b4c7975fbaf1f05a63c81eefa74537abf8f3fc79f82b9622ede88baba22bbfbfc3ae5bf9ce1bda6bfe6086fe77f35cecc948bbfbbaf842672f105f5cc3881bcb235bac7c06d97e3cef15f01ff0f1e585831f01b677e3cb26d7357c25e7dcb9f84b584df01b34dbf880db980357c07d34fa75d71e6cb9fd3e03c4d3c58f3fb255bda07de72e830fa9ece03c4d3c58f3fca5abe8179cb105df4121b48a1b9b219d14ecd276ff364edf1f79cba0ef80d9a6c2b6cbf1e5a7d582abe03e9a7d0afa0d71e5a78b21a55be32f365df1f469ed673da1bf9ca872c3b94edf19538f3977c07cb4f915f2ebf2036c407c80db969e115e175f else 0xef8f7201f4d3eb1e6bd31d015add23e03e9a7d0afac7969e282ef80e05a7022bc38f2d320be6096efa0abcf692bbfce58f88d119476501a97a9bdcd3eb913506843bd1f11b450d2c73f11f5cfebb19e813b6595d1f11b232d1434b1cc109f11f48cf5cba98274f88fae6c9353e23c3cd947c47ca33cbb3c8379e44ea83afb388fae7fbb5b3e23e919eb9ae74f88e0519c3c81ed94c50d9cd1db0c9adce717abb2f9776c0bdb7be0be286fef24a678ce2fdb4068d3415a3ae8254bceba286ca9ca9cefde4948a8ce68de51739a2b98339832a65d14373f6fa03ac0b5a0eb039b8bb5536488bdfbd76dd0537becbf2bb79c991db7edbf2beff7783941395efaef1760bf5531515feef872b27267a572ad151052c8d72ad049cc20b131515d305cdd48a8d54b5d2c73225db6e8a8b2445d9e905f94e5bdec8def6e4118a8d54b151ae8cf4aeedb7b22c54de9edcf68d4c6cce58592d7f7dce4ea79d8f13b1387bc3e62c4b5bcb22ceb532fffedb9d5db3b1d67c3c61ef16a7962591676517f9f0e7875c591e589bfd7aba4e62ba7f5755d4e6eb378c676770f187bc5a9e59167767faf4e6eb378c676770f187bc5a9e591676affebf3eebcb8882fff971215ac1afc9e0a5cf87bc3e62d6f2ceb5329e36ddfe64f1e0d7edbdcf87cc3fe2dcf2d4b5bb6eff3b7bf7fadeff294bb7e5c60a0950a76b2fb5f7c94a5f2e24297efaff2) else (if i < 10 then 0xe242ee7fb5fc801e7684dabaf51aa8e8161e208f2de81a08cbfee7cdb09b3b7b67a7685dabaf51aa8e81b1057903411056517f627a06c415e415ae6bfe3cd93cdfebb9db0366c6d3eedd7dbebcd724e7f997edd7c0e9cd724e7f9955fe5c4415ad9afc8014bd8131e5bd03653c4001c14ef234dfe6413d9afea0ecbd0bb0463c8320ec01dc174de469bfccb566bfa8433609e421a44dafdcd5baba8566ef37a8872ee5bbc84b2ffb9f2ddef715c116ec0c3e5bbac25d9fdff3beffccbb3e945ff7f87cff971215febb76ca2bb82ff715f1e425cb98d93a565ab5fb9b375ba796f65ff67f607f77fe419ff2e24296bedd6e9e6575ae70dfe6cb9d4cdaed7f7faee6add508af20acbfee7db77908f3c82bfbfd76ea845797182fd5504579718208d93c0afb75422bcb8c102b4eb9ebfcb77db3ad7f7edde7905f92ffb772f20bd6cfb955fe5c485f73e5bbcf2e38a37876bd5bb600ff609aaba981b30d30ef67198a034197b82c07c40d067905425c826ff6eed9c79de5421d977fb4a6e3cf6819677cd41b7fb67fc81ee5a6d72bbfda5379b23bb40edeff6eed905af20bb569d8f681ed9aa7bd53acbb7ed9a9fb7e1f2e32595dfb2079713176ccb36676f7db69cb8c955a765659ed9dfa5ddbaceb3b669ffb74bb9f7e6fa63cb890b2dfe503cef7efddb32eb006cabd9fdaefdcb8c165d3fe5dcd99de5421cf209adf66d6d6d6 else 0xd6df67a86eeffb74839e7b4837ebdcb74152e76ee3c83212d7dfbfed99877b0816056212f20cf69206cd7f607ed038f20cca78de78ed97bb6aeea49bf5abdebea1e9ffb702d750ac0be6f51f09de42505dafbfdba5d8f2f7019730b96be0b6e9ed03cca7887bcf165cf9ed97bb6acd4d8cf4ffdba5dcfff6b97e3cb890b2d7e59e65ddb3bee9ff9cb5fe659dfacea75f7f1e5c64a50fdb5aba5d6af7ae9cdcbaffcf6ebf05a835797bb6aef767fdb17fcfb872e242df7f7d6e416bfaaaaac06af2e3040dbd75f7efe5dccb50699680be6bee9e9ff2e3aaae76525ab5687b665dd7d72eae698275eccfaffae976aeb6f60c592a7d75bbfb3bad9aaeda5ff5db77aa59adbcd603c19db157fd76eeda5fdbd574131d75c131f5b2d2376015db4d8dd0ff7c15a15574c580af662c0c0971014250b79094298bbf7c152299e38a62dec24331814bd840b02f101429e4250b5eeedd7efe55f3bcd32adbd94cdf9807b0816016202f2deca2b7ffd2019e1029827b0a0cc500af6122c02c405e5bd0977002e1fef8298a7b081605e202853c84bb01777f15d7c56b16cfb8f212852eddeddf98a7b1c58178853c84b1457f1e7b676f75f77f7ecf87c79976f3acb1af0fbbb7b7142fb85fefef8cc790b5ef3b3f042322bb558cf6bdf54c7aacce2affb767159577fbcd3b354c602f6e8a1b39ab55fb676ce6abfff70ecee7bf6ffbbcfeff)) else (if i < 13 then (if i < 12 then 0x79a72fcfaa98f2faa0e31ed2f47aeefefed10962d91c441e43d107b10df8ae8a759917b0816096222f220c557e645ec1216096222f220ca66fdb23db3da071e44165fc1fb5c2b2eec80328aafff302f6102c10c43de401df693a769e9254ee035c5feff590c790f779ade34b2f4ff5732faee20d34b647b4cdc87a20f5ff38a67c3f2f75ef67776510d717f65c06bf3bcd6fd67e069deddd3fc79d944acfd2cbd91457d9e55e5c4859cd4e872e63a6aeff6cf5f668d134bba6ff5599c533edefce2afd9fdb3f8eae9cba299c55fef0b7f9c56f244f76fff17e7157bdefb7be2369155cd1db485929fd97e077ad4dd83a45bd46c21c8759da87bd9bb7d97a359065e8c790f62abf8f2cb8365fecb918bbf8f2f7e57df65e565e5c7982a94cdfea403b14cb217681e43d0e84883bf3b7597943b7a40965a4a2a0fff56ec7976acbf2bda169da7a4251978606e174fe1d80b7e5965c8bbfcd7d5cd618c20e7fb2fc65f41deb60de43bf062e77b77f58de4310eecafbecbc4cbc5cb2ff9fafecb90e59fb197b19733d23ccf9fd7dfe42e918d75add405a00d1a69dcd93fd9feba3c877a747abcf5994e5d131074c4d2fbd3a32bd1fef7329cb8c1074244dcfd9f34e8ca5e05a55c5cddaca72e30402d7df67cd07495cb3ff83a5294d3b657077d9f34e892b965f99ebecf159cef15fe6ca9d1bb33fd9f0ee8ca8762398bbecf12fcb else 0xdd7444dd9f0667fba22cc3b29cd9f0dd28751b2bf0e929d12572e389d10910742451b11242280d47947348d91d8baa8c3402a3ae8fa91b2b02f90b5fa1747d4efad17ffd6d478ba35d6d94651b6db5ea1717569923dc9d5e353d682026fb0759d67653254ff5058c1e1d94f05d36798b0b38c2e2d9f9b28c147552d8339de61b67fe4cbf6e049e2841bb29006a016f07d0405224c91f26083b1cbb6b6d303b089cece62ff64413c5491324742462be64c434c91d0a3a539d995317fc2c295e90144d3c548206610f328d288a03a648a9eabee9d06afb50ae89d6124dcbb19c4de61b621e88b36d06ae1f419766d30844974a78a6d4c2b4a73b3b022089ad8ba53c586a75a0ae2ea409015d8ba5268d5bfadace53a3656db4631edb8d7a85c8c547bd3afcea7dd37f83aceb3b2992a055058c3e582b807fb38c1d337572e3151e1ba6d873137cc36effc98d7b7064e7a10ec15804d013788682029226303e4c126072edae34c2ec2662c6730efec89273d4933181d0a1872e6544b4c60742c0a98b198630eff0b82d7a409154e7a9061ec21a641b11340b4c6054fb5f75682d7dac5b43eb094015819c3de61b722289b37105ae1fc1560da6208a2ea4e7a6d6d2b6262c67614490f5b975273d86b76210e2eb419025817524b1ae3f1b65d296707b39fce62cb0db8bad762481b1dfbcdbee94b3c665d9cc341871c5d8b024db1d) else (if i < 14 then 0xfcfb5c9b75fd732e937bbe4c9b63eeaa1c1ed82ba141d3357471bbb16048ead39fb1c5df75d4cbbb3890c9f53947e3e7ceaa3b29aa09d9e8cd50c8ecd39fcaefbaeac15e92193f6b647f98eeaa3b28c34230ed9af718eecb13e4ca1be439fb6f5f8df68c0ffaad5c0817e9c40e1d3b0c09983c0602da6d8b7273d30e62c676c415064e7b0fb8b7204b624f7da1ffa83cfb30df40fa011bc4e9d1774206272923e489093efca6bd03e5692d39807689549e5c56b096e18a8cedbdb4d614fbc3632f0d0c30fe2fb389b8e2288ab329e586b7be063be3ef97be712ae0cf9b19d9c5ee2f71244f6927f6ed05d0fd23720a8b262ca65f8603ee61e00f4c39b335f6ed05d0fd1a45f48dc82a288c22c98b2c1074fac7e228aa1fa2089a1e933211fda441dc4a34c43994c15a62088a62ca644c39b388a2888262cb04711344126547e8991eec6243281eab08efd1cc90bab57a0a7c67114c5960a622289a4d28fd330d04c918005ce229873b04b11149051f9cc341825888a4fc7f25414f2b7702edc5a04b74c4589c4d154c4e609ba7d63f12d1249513df80a60fd8bee9165bb81774eff49356b49dbfa487744ceaee9c7ddd768474f2dec7e0ee93d9f38327ee9c097606774c418f211dbb4f20822492e2d81774e8ba0e83b4e8bb4e8836b28aa8d85ff4188f67d5e67ed0ca6e94bf8bed26a799ba62e8ca73d3342e98b19c5d1a46 else 0x539ec1a1871174611948d3a7fe4637f86b4369ba73bba2ec465269408b651fd29ba73baad2ac491407f4c5d5624bb57b1fcfb3c1ecffcc2ae4bb1a622c6756a983bfa6a35bfa1c4ff3c5dda77f56b49db4908289e76eebb18905f4f2e547f4a74eb2a24501f21ee329798fc33d84bb19d516369edfa31f3f136ceba4368effece19ae54e917145ba77391b92794f93ff20ce9e5bb19d51634c598f3fa53f3c8328ea4b901a240ed3b3c67833169dbf993f34146d9e3fa745c64fb107b6e21427a1744326deae8b1b22bb4eb43f69daba742a864e7b088c50aa1943a4f43e8884ecd3cff66aea6874c4e4d11c44986c0c33f3fd11a443a62cb08874fac7e87d43a4dd11bfa22534cc4e4d14884c33f3a2144a62cb08ac510a2525d8aeef44dd240ce61a0c22b144a4f451cb92e927c21d255e2a60131e8bd11893c317a2f673139846628b499a311f9cc341846e28c49bce9e8d9cc15f611d8a3525d21656da3d1dae4da8fde90d29ba738bef689be3e4fff645751cf723ff42463f5a0ef6d24854e76ed69a890d0e9dfa177a2186126e67f449a037e90d395b922493496a177143a9146127e8e86539f83bb39feabf4109dfccec31bb7b55fa74486c7239e3786d492477ff38c26273065d3eb1f83e8c683a309107bbf7e8a0fcf4103f5bb5a76de9cc4e60ce287f20e8c24af5f3d883f27b2730d06046287f20e93e83fd3982)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0xbec0874e4b1fa1fa41f50ff81d21914decc5777e3dd240e24383ba454ee927c19d255f6f57df8c3a0fca0ec0cce627301f143d6ce064821bb43c7ee9126269af104ba4309ba449b3a7494e40a7fd8463e115d549900cd5b22ba65fbb1a63143a4ce8fe9d763121bdd21651e3bddfa283f3fd22ba47f46d3c9e5b67fb7ba47f4f5934a07915dfa0fd578fd9167ac8d3a2e9342db6f678bbaef10d3e2ee88c6dea88cedeabbb3c5873a47693ff8d019f5141d51d5fa3bcf1042df7a24b4a095f9caa077e3fa8efe91d27a028a3ada53abb2a4fad1049875fe892dabaf518a05223b77efd1e9bb424e9d892ec1be5838f127f1c49afbf1f32698776875bbb1124823a6ff1d6ee3ff2c7f3e08a8857fdfd24ce8fd771922f517b886e78cf55eefd776aebb50c693c9a501ec167898ff3d64f92eecf1a75788bb4ed4471e948ecc97f98f46afa22d741d51d51eae5e83dce9bdda4b3692cd5cb3574fc9e4d07647587ac41edafbff196ee21bdec7d208cba6be335223ab677fa9a16f28ef23292ec45a0772d303fbb8ffb9c7678bddfd3a2ed3af7678ae68ca9f107e34a2ca0d1e4452466b337baebe6edbdf4495bfe3103cd1ebafab3da0a28f2661a3d7cfa0b2ea270e7182b42505bacf488285415ab8e1f6fd5db8645140d2b22ecb167209a2354f4175ef8df030eac73d4c88ec68374b7eea5bdbed4ec5be800df6b614028ed6f else 0xb6bad76d2fb634ba3755bfee725f5c39bd60053614c594dc8c39b302deb0a62c90462d28024cfff0e6e587aa6613498030607302d2b7a61344118b0a0093b9cbf7571f1259bfdd5dd9c497753ff5c5d77133af2d30e9cb5dd1673e8f176bd555bfe3933ff932badb953fc7a3d3abb48587abb498c9a51dd8f1ee99bdea8f5e964525be5f8932d7e3a0b244cee3295eefc7e9d214ca9a5c1efc99e60ed5d480ff5dd64532c3d5d74dc4ee03e431265aff4933427a7f8fa6748527774a2e99b2d7d0512448b8ca34f4a33a7bb1fe483aca35753ef7fd6653d217575db0872f41715d22eba4f40e93bc27fd666ad5d97fcc406964525b9091c65d3acea7a74486dd36d233fe8c7eb61f797e765d26d934a3f1c974ccc3a715f6026e3febd76fb93d2446fd33667f3fe3a0ec441e99b22ecb73fe392cba68487fa2c3f749e4906fe4fddda76bc5c82dd3bf3e9d1e2eef24edff1cf1b0a9061fe39e941bf8e7a585f9e961520dbfcf530f94879243f9c020fe13e90f96f5703da2d241f9234251e894cfb55dd52b9f74e7d6fd79f74e7d6fd3666882b47af559479eb1b475be185976d361787f8ce75d1ebd7aba6786d316482311d49bf5d0a30ed33bfdee925712f77faeae187e30fdd7484ccffa3a5a4aabfd127fbdf8c3b0ccfffbafd5d8bdd74ace5e2db9d974858c4d28a71e3dd337f4b2f71379d4c9eebd3899fce12f769d6f) else (if i < 18 then 0xf2e9cc473affc39e3c5d7bbbc7bf1cf18b230ecf973d431e49f18f9f18f7bf6cbae9ddf9ef253f9ef27f672d7cf79366ad7cf7906175d3e48d2d47af3edeed9bdf96463ea1587d6ebea4a528c3cb347987957d7d79f730a1afa5508a0a80b4d10b5fd79a5cc4e208c52c92e8afebcd2e61124118a59253fc7a20bebaf65d7bab891d09bbf7c171189348aafbf5f7e3e75ddd892f6bf775eef80a654af5f3359097769d1769d9e7e78dd7405a123d1eba79f5182368f3d7be6f824334ffd7abd28ebdd82196e2e82bd5d1fae0fd5add0aedb582e0b3eea9705c3dfa1d05a69ab74437576e894169d71eb8ab705eca305c0bd90223df44a2941534d7e68a3089208c51292e8afcd1461a04118a25251ebbf45ba6b3da318f4509bb777d0a8d5054a2d4cdeefd1ea0a80b4a3d71e3f5efffa305a4f457ffb34eeadd7ad4df7b472e950b4d1aabb917fbabd7babe9c4885db7fc7bbb121cf5d59c4d9ffd9c499eff890c8871d1fbb5d5fc481fb641c740d3bbe8cbab45389007638852e8aeefd14f4e2438fb3fe8a7121ca7722ff46c8d42fab7e905d05cb988eba1748405fc49a37f1f7b90b32dd8b7309490cb75f7e0d82e089f05e242d3641975e9c4c61e8f7674536e7099f6f757d5ff5dbf5c1bb3c17d24e947af3eeece798e4bbbcd1d59cfbe966fa3879752c3442d1d34d1aea972f82fd6afad5faeac8d5b6ff05c3c721c else 0xf1c4e5ff6afed58827c871d1ebabe0bfe0d9123a675a7f6afed5329119b74553fb57f6a9058521c7e5ff6ae16a89f21ca5f72115d8a4283144551d54f6dfbaf890be51be6f920752541da2168eca50db1d02883d44592fa2ec063c7eb05eaaf98705e6633dd4fa3705d79f4682195d9406a216895a20e9df517691be8ff4850919424a13a24dfc42cd28fe215f984ba4f694a5b4c517f8ae9e75a65ff44f67439e1bf11edba41482789fe2a948a5d4ba648bdd5e8984c3f9fb6a6ab626ce767317fb29a4f1529b324744e18af9a7535a648e89e39d9a7cc5ff1409ea74a494929d4f13fc54d2698530a6d7f843247a71f9e9e4b6a594fea4ab0a5d32bf885e26a1a5d4b2ff15e974cecefc7e5349a93520a714ea78a6914da73b34a2614c29a524a59482789f8fc21f3248efdb9ca3f9c294998a8f930977f09ded4c56c4c989b9cc35fb2984e7a94c98c0e89a30e5cd3698d3181d13862c669d30eff13c9caf44ea6d39e7f10d34e2657f10c6303d34fcf4fa775375853c975fc2e3cc34b29d5fc43612e9cbbf886a692534a7939e9a4d3298b19d30a6d4b2924e79f8fc21fb5a4e3e79699914c594d2e61cd9cc8a964c593f1f84c92f5f3903907e12c8ef988d7e10c9d5262be721f225b4f5e51df7e10e18c9db75f3903904bd094f7928ee91034be9eb7e1e8c92f1e983cba4a59c1f4a4b77f7e11fcd36265de9ad252ccb)) else (if i < 21 then (if i < 20 then 0xa6457e1374d973d25ccf29e8a9391f3cb1d2d4d49d0496f466afa734896daf5f3908e720fc219d4e7f2bbe98af4bf097471e764a193cf46d758f9e58fa725a89ba1137b5ebe720fc219d52d539f7e1b5b4bfe84cebbf946f76524577e9dd7d3daefe477fcf24fa7494bba409ae1a797f10d84fa628fe21a9a614ea73d35018b19d30a754f29f4e79f8fc23652ee7ffea7d8fea827f3b932bbf9ca59251db5331f6ca10c43e78fd94e89e54b1762ce86fe144c27e9a7531653501873674ea9e53e98b27e3f087ab24f6fd1bfd30fc27a7eeebb1398681f8fc25947efeea9f84fd1477acf8f612ec3fe19633c54a0dfa32a74c74d131378d94e72ebab44f50e9a83aeee9bb0fc2675776cce98bb49dd3cb7b1fa32a7568f67c9761ff0fa7afdfc927913e924a0da62abb3ebbb3e3d37a9aa78bbb3e83aee7fc3b145fa146fff4eff812cfcfda549ccd4b77c6a63827f90bea7bfd3b4e3c0a2db151a51dab57485954d46a9539e9a914a98b19d44a9152aa75469cf3f1f84bbac51c7e4a4d3a8d30e73f1f84dbafbf8c827f7ff912da7feea48fdf52bf9274532b54e94cc594d5061cd9d48a9553a62c9f8fc26947f352ecd4d14cc39d35418034cea454aa9d30e73f1f84db67c9551f8e64721940f564a5dfa345fccfaab9718977e12547e730d03f1f84325d947f3aaea9f84bd8fd1d3b4c1ecfdfefe7064fc7f9855c99e2cc69 else 0x55d8a94dbfad51aefe67f9e3b9538c4bbf8969769853effea8d24b1fbbb35443f08dabfe5951efd776f17761f84325a934f2e547e5cfc26901f9718c87f363f08a2dce03efe6c7e10f7194af63faeff9619ecfbf940e0c9f30abfc9760c563f8ab7f284b19e25acfa58d2a53ed0a5477adaa8dfd7bd4df99b6ce51ee921b43fe452d72a748b516ca6d7f8f26f55338fd31a40539694ba795f9ea4bf3c8a554e92e54639a4051ff64bb4c28b74c67da625d9f67cff3efe71976fe9fae7d9f3fc31e6d319f1e27f2a698cfb4c67dad03be3451c4bb6d12ecd53b2a25faf468a3add155fa156fff259a159ad5a90dae8de72566ea56fbb3a95cbdfb5dff1c95e9393d252cf0eeb0f753aafce0921bdfc153552ab55c9cf4d5662c6755aad55eaa939e7e3f09eaba159af973f844afabb5f7e55ed0af475b7fd58ad61e4b1d9f53faaf48ab4c594d5890f461cd9feadd576abf557a456aae55eaad3164fc7e1143a7fd4acdfa3fd54d7e72046965436d0c97a3d154f7e7e12eb32a3f6efc26901f26701f7f363f09a55962583c3b55fbfaf542e9ca1b3fe424b1f7fd6fc26747dfcd6fc25547ac32efbfeb7e1157a795f95fef8cfa5ddff9e853b72b318ac586f72c7f42c9ff4ebedf7ffb459e3edfe26549c9eca7f6c88cf0fe73e9facb54fbf58eacb5f84f595febefd9acfecf4813bad3f4e94acb65da637c4eb34c4e3f1f84bb) else (if i < 22 then 0x963a8b76e3f2a65d9f12bd7e5c49539c16fdfa1197d668b564ce8b516989c7e3f09761fe12bbbd191ee91b87e1209dbd66fc25d227d74ab812fffd98feaa7653fba55761f847fc7fd01ed55f4fc0b48a7d3c84b01fd307ebfc83ffcff39a2823bfff5450b4475075d6796167ffa85aaa57f8bd747a90d83f5eebb2a143b766f51afbca25f481c169dcefd5fbfe48fa76bfdff3ad35614e9facf569ab0f362da2e807f3abf08b3568ac2c73afe263eb5567b0f52d76f8bab54fa7f1630adbe8fd5a6bfe154d9fe7bf4f4a6efb121f57690525a82bb4b4d9471eaba97f33bf9653ef7f05fb96b8e69fe674c4b9fca997cbb4c65ff7f1786687f2623f5ff677ffa625cb3d7e126b7ffae1615bdcffe2a6eb0aad6b97dd4bf99ebbf7a7d72b4aac32b75eb8d59d5fe0c9eb47fc6b0b2d6d451d67e12eefac2c459ea9f6beffdf8ff8953e54abf09763eff00fc21bd5838f52ab0ac1df5751ff12b97e114ba6eab4ff7e7791ffa23b45827e25950aa951ead9f9e354d11f45b509f54a8f56cefdfa23b4585cf12a547ab649763ea9a3fe9cb0a3a7cf7a86847f7d58afaca1fe7d42d7df3c496aad927d6cbfe9ab09da3fbad954b977d6d43c4a1aaa6ab649e795345b3e9ea293f4a1aa3d5b2ffbd3ebffa48d2078069d0debfdf9ff6333675febbfc2ab76ff5bbaa29bf6befcff0aff317fa75980da33520bb6f9e0beef961fe76c4a else 0x6d3b4e0d5ff101574ed7dfabf403af5febe9dbf6be587fd8782ff4e1e59bc37535eac6beeffb4ebfd7ae8d60f7ed77f1607f5fefcfe2c75f5f7eab1f26fd666fd2747fedeea0b63664826b687249d9cbbefc2597599a8feffc873995df7e10cd9a74b3b7be3d521ce3f0c8d59ff4fe64d32369c43df96befc2193e534d131775a07fcc8d6ff7e12534d1317606e413daa5d3c6149e97f34d96daa653ceff196a9a6534d1b5b42d369e31ea04d29d7ca7a1918e41fe30c8c6e7a6d0a644f1a0281569fe078121c83f1f52d3aa597faedadb3f4ff42075dfcdeff27f4069071cb5f7f1dafc267729ea652fd1e97f1dafe28dfc7691fc425fb62ff1adf4cdf7d3fe997f32932d7c92abbbf7e12c8bf00fe19d7e103dd3200e926d77016fa5c011474e9663bf8efb6427fc77f21d1bb4fe6fbb0fe511ef68cc012eef8f7f235a3da714fcbf4c2ff1ac14cffe7b5b2c4328c9c554ff7609945fdf8431ca7ab4ca45ba8a36df3efe6f1e43d2777bdfbf89a8ff2779f7efe19dd71ef24e876ce8e8faa0e96902a15fe9fc1abb7d49bab67f40e3a1ad2833164f49c35ba6941262c9f8fc21c4d23bfa4269c4cb7fbab7e134ccd07f8efe53d324debab41ba72cfcd38e1f6435394a796fefc26aed941272939ce3f34e8e6105dc722eea3b2640d883eeff5656d58efe20b6f233dbf089e77efef832a137cbf8947fc12fee48ff4848efc))) else (if i < 27 then (if i < 25 then (if i < 24 then 0x2002fe50eefe3994c8d94d332ed3b3eb738e8e8f66fbb3fa2fe46a3769ff1c3ba3519802326dffe391ded9ff7f8121c4efff3daffa49a6ff2c90e76abb470d9f2929b34e5419134998eddd6f1f7fa72a0c211a4cc77655e9ca3b782df3e7bb2cc3648939554ff7010a0092edb6d34cd93d34b75145f9b1ebf465cb64f1b62464d7ffbb9fbbdfd164e03d31ffbf7cf7913b4253ef7ed963d31d057cb8882d6dd6c74ecfade58d3a17ee63dfb4eb2706bc77f973857b776ebfea8f7fafbf5f9c63f9890543a7f3ffbbf36b1bf5feb8e561e55ebc7bfe6f7fdfe62d0154a7f3b69d1ba9fe8ebc7d5da4c7285279da280c069677501d2fc26fdfa2c947e12bebddfee9951ff2134ccbaeea525feef77577c95f29dfa028713ddfe9d2cf449f7bfa344f1b251daff7efd1a27a49f407daf993a5fe5c880df4a7d22a0294fbdfd13d2c9fabef9ef64cd11fc90408ac6274e3faacfdfe60e6f4ebfd7aee7f85bfd38eebd597f154fe776f5ff05a00b05fe9fc06a0a92095ddffc8fc25ba2e8fe5f7f9ed38e1ff757a61f84d22bbbfbab7e12dd649d00e38d07a71fc20ff7e7f2a6b9cd9eaeebfcf9e2d3aff5ec9a50163c77fab3cda22a75fe9fc148f51db403a49baa9fe8efc01f5bff5d5e93193f1c9b2a7b1cf1c480638e1fedf3293f18b0a40385be75d3175672280ec269154fe01fdbe41f93e438f3a80e3ef0bfe2c9cc0176ff2 else 0x144653e0157f2653fc700e66feb4077bf9dff1c029970eb68f2d97fa7f04a1f46ca3b691bee9c0edf812fe236acf3aedfd0ff11a76be59aee6fe983364beb25ed03472ff5ae8d3449502a91bd69d067bd7f151bf592e3967ef7cd59aee822bfae01d1a3e6bf6d5a29aacdbc215d7aeed3afdafe46f28f4f0bfc634d1b2882a045100a0d7d4efaf9d5fbc4502915c5073fead54437f0b8c3a85e451575242f74e1fafe7eeffb1f84bb2789158af21ca282743e73a8a885e5150b3f484a128f2789fe29158ac1f45610c910a11fc42a2a216184a12a0d7f8a4562a984a1287a3c9e24508a1f843e760affd143f239c15a98907f2559fcf620994a5d30f4e79142287e1115f77c7f2a7b62519975331648a1143f088ae13d5510dfb74544322b9356b568838e547d15d4fc2194af63f4515964575a28ba8f91146defd9e8ae17fc81f54504fdbd145733feb7e1115ca1fa795f97bbf6a7903d451f7f24a287fc64b88639a4576698edc8a9125418a4dfb4c18a4454dfd0efe83e8acadbf6e095158a8e7043dbb9ff7495ddfc153454420f273c8a1143f08aaa04e9ff5e3f1e9989c4508a1f84d28fd330d0228450fc26da3e64723f0f555dfd54dba2b3a8ae4222b87b51f7e10c97951f7e1115ca8a3f441ecefa5a99e915d68a8867fc8fc257fbf22b212a1ff207a8aed3c30b8790abe0cdfa2ad051a4055db28acf57fa528a89) else (if i < 26 then 0xed5048a1f84f3fe84d3afefdf88369989c4508a1f841cd3ffd197a9fa2825eef46fd15c28a3d1e8ae6a527fa12e8ae9d5e8afda931ae4cca5b515f6dd15f3d3496d4bec3868ac0a2b3df4be93d2fa2636aebf41d515c7ab932e94c34545918ada20f6450fc25dc8ac8a2b9515fdfffcb1f457174bf09a51f45749921143f088abbfc5bfe33d57bbfab915864570a28457f167e4451e2115edffc77d1254450fc2778bfe8a2ba5249f8128e2ef524a28f423be892a228bb9158bf8e5115e2befd1495cf13bd4504d31f1ca3be88a2ad7c717fd238d9df495026a395493f7ff491b81e01aa65df7e10e31fcc56ba722b108acc1ca41469c8aca686f5ac935d1520a2a46394fc144bd1598457b67d7bbd598254569fdb30fe995254450fc26defbf8f04504fa284567189fff639cff879548ae07f37f6b114104d7e22b393efff3da44549865160fd38dd1f9b1c7efe6f4504ef5fca0445722569d5e0714569fdd0553fa2bbd1537eae4567db7004503777d150a12287e111510e8acf7d14111424694d15c88a29f6ffa2a2c9fca64333a2b188a941152ceceaedfa3bf928e3ba3f7d15de8a9bc2523dd49d29f7bf454808a89a45453bf92092cefdb28a8b6ed8ed8dfb64229094ea703d3f9ed29fd25efc822b8edf6488acf3fcf7686fa287e12f77d159545732282228fbfe3bb00f5332deefa287e13bdfa493c6f688a11c92d6 else 0x39cda2b10f7ad15c064645639ff633ef53a3cd27ff424930df4a22ba926a4527d158031908a1f84bddf454888a088a3effa9143f09defcf50f28a1fc62923cbedcca08ac122a70d39151306255159445721ee9fad169e27b48f7bdec5618ad7fc48ae267e2ef1feb462f69f451d68e7fd6f69d51892515a7f04d04e9de154fe38b3d04e9f4548e8a1fe59147c4ea8a2eefb3d04e88a9a1ed69fc7167a3f9dfa9d07515a7f31504e9de73fa2b1678d17e7eff2c48c469c64697dac1f6e78edea8d82eab3ded7dca2b3073797551a8a94673303f882b48de74e3b6454be767cc86bd470b28ad60a36d04e813462a46e2ef4f0a2b180f4134214abdf5cedbf7fa09a21ebfe26be2a053fcdd04115e9156b5abed5159d45607afbfd3fc1fc3e810c3094257f8a45629ac450fc222bcbff3989dfa360af6b6a13486fe70454e0d62287e1115f5ffdb054790b5450fc21e3c8bc7ecf3cafc204e9921ac368457a3ff46af3121d69c515fb3a5fcae8a1f844353b21f7dac450fc254928fa2a7022284574c18f49d1eb450fc27e8ffb929ffbf284b22bea2bb2fdff622b1695d6bf8fc22c69dbbf4515866be36b1143f08ff976e3e8ac5b5847fce65d09d3fecc7e8a2b0dd665f450fc2764b23efc24547dac450fc23f92d2ba651fd1b5454ea28b5e19ac2359495fd17f2fd0965628ac5fd2bad78a457c6b0896a4bbed79e4571b588a1)) else (if i < 29 then (if i < 28 then 0xf84483f6b11424f4fffd1b56b9d51533b5e751411147a47f45fcbe8a9a52ea2bd9f812b584ec2a62f7f888ea66ce6b91daf8d15f9ffe8eff368acdbfe55153f2c22b23d2724d7dc8afe8a1aff22bf3af593636c085ff222b92c75f6c487a8ace1e93c76c80b2ff8d92cee42e90b7db75472fff042ffed3fd1ebc5af3cfe6f23ffff4504451f45703f9bc8ff157e865ff1dba457f1623080d2005ed89492ff89fff045d74f0bd6db77f9db6fc93515f9ffe0f5ffe03aa0a96c80a28afcfff3ba807ebc222b95ae7345705b2a90515f1ffc77500e91848bea8adb34e57359db56722b292cf4bfcf3f88345441a329197095fe25158903a2097fc0174efa67d070a1fd1b7edcf5b17b6b114317144ff5ba3f22b39477eaa62a28a93d8b188ae26be2f48d1457a6bf6fec8ab317777fa7f834548fb524d3e8c8d424face73931c1c997dfdd8b17ca456bf68a1f84ea9287b28ae0a68a90d8b811ca49367fc48ae26be26bc531628f0b5f13162a1df99158b95ae55457f0a58a607f81496dd4196efd0d46b9fd8a496b886628863d2fe486beafc3effb7f38f3d28a92125a8a1f97c5eb9ce3fceb1442f28ac61c0a2bff3b2ff88c57a2b1a63839d7315efe2c0cbf0f5a3d158a3c28ae262c55a99152147f9b0ad6bb3fe2367fc48ae2f17b2b7a3158d9158a6bc52474fb6b11446923c0ff108ac435e205566a0d518bfa1b5ac450fc else 0x232e82ea035eebaf63664126a8ae46be4c9b3eca093c68ace1e9d94128a8b83c6d654edf6504a2b8cf19e975ebaec64863a1f5dcd9ee8d7fa177457e7b47fd48acf437b47fd48acf6ba4139c87b2dd53d28acf3fc53f09f1745ea8a1f8462c622b18fff58fffc33337fab065f62e4bdb3178c512ecceba4133f2287e118b38f69b1dd04b16a2b81ff03fceb59b0b20962d6bfc8afcfff1fccaba7d3b6bde6aa7f4572b5ce6d7c08ae062ca22b81ffe450c594fb5c4c22b97ed7c88a115969bb6c30825aff22bf3ffc7f3ae9defdff2a2b16c58b457035cdf7720bea2b31f4572bfcb11af142bbb282515c078d1583ef7efe47629a5fc8fd682a3afa1fca9b2825d766b8b16bfcd7f9dbe8f73f363720962d6bf88af8ffe3a68cb403a46d4914f0bfc4a2b12d78962c601a0e8326ddf4274fd18d01d15e98b9d8bbba8818c51e118c57c1b5f9c368a9f9fcfc64807a035118b588a1f846bf28af27cd61f7e810c5d8c53a55e718fe624500f46b1143f08d7f4fda8447a0688c7f62fe30122d7df843259e3451b5071f18fec5fc6020c4ca0fa6487e0c1488f8c6268f758a457fd431ed8bdb1041fa22be8c7df4051ae97e132c7c1a9f20c6058b02fc222b846385147a1e8da9c4a2a69629158b1831ed8bd8c0c43f08c4076806b3ebdd8d9819356be4a9e3f4a013c68ace311db23e9ce9e3451d00a096be33c6cf69c62453987) else (if i < 30 then 0xe05bd0383a31ad7f915f8fe675d55e8f0864635aff22bf1fc00babd36518bd77d6b87f62f407ea97d62e76be562c581e2cd9ff15a9e71a463b9b35b28063108a1f846446d4a27cc0ebbe07c37df4c8a079d03ce36500fda287e10214427eedc78103ce36518bf933d7c0e4f2192e7f81e240fd8c7b62f68a08254457d03fbefa079c03fe4ef08fb16258bdb5fb0311420e831ee2efb1442317f03114578fb142e08a00e43fb1442314c2e8d42e89ebbb5eec6ccc89aa1d0176fc3005089e3ed96c4e766d3edec5dc31dc07dc0622827c0e500308078c45631ffe85d41d04a0f511347453bebef77e31e80fd3abd3a8030607e118d62f28af2ffc9f363a6f8c7081f0bab85d4018fc202ac5f515f5ffd3f7c081e25d589030606b08d6066b56b7eb6ebaf5eec6ccc69abfe445723172373dcd800bab59a8c5f115f1ffc69a35faefae94fed7e98bd0c7a6c1d401830310d6100fc8c7962f2d7e515e5ff93e7277df62e118e16c1d401830100fe8c7d6bfa8afaffe9fad6779ebed78918c4b60ea060621143ff68af6c5ec63db67bf8c671b0222871a8dd10d45e87e8ae836bdd8d8b326aff9115c8d7c831c807c8f9a599a56cd18f8c5f1afe22be3ff8eca22bd77d679fe8af4c62397500623a8c422823b903f22eb5f945797fe4f97e39d61d1dd1cd65d67d746b8d7febbeb1fbe18c750148c0c43588a0823a05a1ba29aedd6 else (0x4d75ebdd34efb8e68ffd22bd35fa62f49142577a8f465703cd40eb46b068b6ba740f5b358f5f6b8d <<< 3776))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d0804a5a44ba32aa2a15aa0569f1e50549e9d9c5b5c9b275321995128971c98962025945995939a924e29901b524f8e248f8d2226574d8b8a8c89581d4c1f552386858784888391828117, 0x30102858404830600058281, 0x30400058988090a088607850684028387828101, 0x102090b0887078606850584830403828881, 0x20103850484830682050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xfa5fa4c3ed8f3b24db65e0cd933e8d1b591a7ff756ad3fe51afc7ffecd8595fd9b7937158dff83872978714cedb9b6c6828e4996eae7b6c0bba6dd9765dff44f2ea5b58dd13e91dbb72ff1cbbfd0a7e94e8a144ca7077b5fef1f2c2c9e656be2a7e7558a70ab369de3cabf64f0581eb27393d9787c4fa6cfa49d4c0dfb6c0eefdffa55da7f4f7ff617026db4d1da96dfe7ed5b7b34253ddafff2bbd9b32fbbc25779eec80c3e2b4ddefcfe9056a9daaaafbe1d925597ab569eef49cf86fbbda9296acf79ef2d852c72752399072d53c202a29edeb4ebe2a6af2beddc13a94e89ca7f77aeaaea9376f48525bb4a8a96eac56f505295a54d486995a561a674d571aa62b6aca9eb4eacaacb6aaa9cb0faca13933584836db83fec6b07fde3f3b55d9a7e3dcb680b6cf1a387c7c7fff0ffee1d7af6cd2595fd9ab935958d9f836f29786edb9ba58de51c126dd5c75dcb6ecbb2effa279732dac4ea26529d272eff428d3ff61e6e9b492e91d7b783b5aff77f96164f12b5f151f3aabd38555b4eccd23c2b764ee581e725b93d1787b4ca6cf84974c0d9b6c0eefacd3ff47e5669fd31ffd85b4939b4decbda90dfe7ed59539ecd2d57bb7ffe567b3be5f7404eef3dd90551f1596eebe7f554a76b2a9a40f8746aab0f575d1e7bbd25be1b2e82a0ab2b3de7bcb894b5c974a775d483b0f2c3e1e5494c6f2075f151579586eda974a724 else 0xb533bbd95715f559bb6355546ee69ea83ab55bd95354e48151549a6e6aaaed33a52b6d5255a5654c5a75656d555215352d4d726744f9858d140e5976da7878355f4d74d954b756d485254a76689938d166816da6fa6aa6baa53aa4292ff6944e5b255b6dc0d570b5559af3d77fb16bafa4f575495296bb2b235606b96d7fe0d969b716eafa675e94d35d36d531d52d4d529cb327065b75e0d76b5d529db5c8d6dffe0d15d5b7cd138b422cd01aaa456c6cafe3b70eada91e52d48eff09aebfec8d18d0d7f48ffd756aea91bf633e9f5b36346cda5e70a736e80c778a6b76ea6f4deef4b531bb85dc6b7a5a9ca834df4e354c53550754b53d4e71a270b656736d578ddba9bfbd2d4c6ed9770ade98a729ed37d3855354f754c52d4e7fe04fbded9ed55d7dd0b0ec00185b2c6b07b6674e4da138b75d1bd35a6fa70aa6a9eea9cfb813df76ebb7d6f4e69be9c2a9eea9aa73b604df4dd4df54e754d66377adfa7d700ce1eb8ab3aaf4e541a6f8e4a1d4e7a74aca9f293aca7f28728a9ea829cf96f09da8ce9f5c03384f6e9c72cbf762b2eeb85aa7aa0e389ffb287b6470cdc77bb67ed462e49cf746baca8f28a9bdfe89f6135d70513b51db8e8138eef6db81ed59d59d58e813ef4a629cce5bbdeb90670c18d8d39c31a738634ed5a477269d3eb9eeba0fc3a5bfb9de2a0e544e4e25ebadf5eb858d2a9ddea4a9aa0ddd6eed5b) else (if i < 3 then 0xd49535415569c69daaaaeaa4a9aa8a82d75908e3eb9ef874ca89f1bbad3b77a93777bbc56f5254d5555da73a76aaa2aaeaa6ab2a4ffa2545aeaa2a8bfe1393997ae819c2baa92a6fb8138ee8df4e74e9553755272c09f873b7f5d2859e855d5495373d027dabdd0abae0a27d87b54fb999e67b567575da033aacd0239cd8e899eeebd70bdd8e1ef8cfb567562ed77f2d02baca9f2af29aaacfc66ca5519cb1ac744e7063bd8638dd5d6e8fb0f61876e0517276d3e5dcbe3830bd7897c1e793d25aecf2fccaf57565a7ba7caab2aeacab6eaaeac2b4d8ee13e65f1f5e65f7dde962977b586b7ac2b4d3dd3e55615b75585655a79664df4f34f555975586767944fc3d5bdb7bbe9f29f6ab2ae3aad2b6e38136b7d3d53dd569d565b37a26fa7aa7baad3aacb33fdeb4faf7b3e55a707c5773a557d7b6674e6f1018e957ed3c55595b755a56d57557ac84faf1956debd85f4f94fb556b2e3aabab4adbcac955b5f4f14f7556b2d3aabb2abfaef11ee9f34fb5956fcb9cadf96dd655f969e544faf1957455e97d3c53dd55b4569d55dca8e5993ef7bb70d75db4c8f1eec82fbb70d75f7641706bfca12ab6f0f77d3e53ed55a8b4ae3aada99d94236fbcabe737b4aae8e2f895aebd6da7da7eaab5575d5695b571c689be9ee9f2ab6eab4fbb67f07bc9f112b14e0fb9d3ebf2b3aaaaceab8aeb8e04faee1ebeaabaab2b8d9913ebb8 else (if i < 4 then 0x2b35d7dd99ee1db023bac79cde53ec3daabaac33ef2ada70ca7daa7d790c342df72d354dce1655e5d34faf9ac859a02451568b34b1f538e5f5967ab31d3eefaeab6a45966cb8acf5909f5f3245bb7db139f5f42baadab8f2a23e7bc91a2abe7d8575ff4728658129cf284fadfb3e48b7afa19c2baa7291e9714deda89f5bf2468acf94ea5754890ace8cffa7fc237fbc91e557cacf99aea91a2b3a38212916ed99948b7b56cf56e0ceac7702cd918f6139cacc0597ad18340b377b96d4d32a2b4a42aaa9b19fd8638d8e325beb4ecfb1a3fecb8ed472d030e818d18d16680b4f2d62cd030532d32cab0e7d81993ff7d7fe5f267b999516365033eda8da9cfb6a7cb9061dccdb53c2e9733053e5e53ff53c68c5e91cb58e67bf82133fe9c34febecc7ec5ff58812b2a3d876fb0f5042ccadb030656285b643bc5951ec3d872cac5137a8a1b51fe8e1b48d11f2482c093b24a2f097b261604ddb60774e207ff493b49fff891c28a56943b6ff3f6a5ef650eea3ff89dec9197dd48c3bcf7653f1296e95e7f4a8534ed5e4c9f09450c49eea646963e136eaa4293a65de7a2416522b2f719f1a53c3f923aebe25caf377f234b2948a42962bddde4096a629ab741286e924eeb790a609a2489434844cd2295b5234a9325792475254bd29481217a3fe9b68310b87c7c7fff0ffee1d7af6c88595fd9179231588ff8247297849db886b else 0x625144b24f3d5335d376ecbb2effa2794e2dac29a93d693e72eff41657ff61e21aed226ac50ede0a36bfd4be585929cad7c4b3fea655e1306d28c5331ec948b02a62672552f0ac4f5d95c89ab811f6d81dd63ff498b4b24effec290452da4aed236ff3f6a52f64420bf74affc62f652cbeeb453de7bb2d97be268dd43cfe954befda5c9d3e13c82e66f550d3dd5099f08f75b2b4c533ef3de530a48389af148d38eafe154b5276f3a75f12c4e1346e904d7a4d2649fbbcdd394c5ba3905cbe974e2a4add482f7942529d25896b49241732690495366a489aa6693a40ea42982469724c9439208442c5135b45e1e08d791b48948f52675244952376447445b68d7d23d24549dd4952671df2e5dfd1822390570a44220f3d74ac526293f575274a120eca512083ff049b5b4957d25d2654add4a1294a9cae923af049b5aea50e2937cb6ee50b364cb6edb3a2511ffe0975d4a9f3089641525af64cf1d497c95a4bdfe513083f92ffedaea4bbf13483cd759b13b4fa9fba7f45097ee5ed2f12f6ea34a461dde5cdd4eea95bcb9314cda52a54a97a6099ba9726498b8d13965f44f99ed5e3750a51ef2e6ea5753ade5c98264d28d29d4bd32752e4c5307fed01836bdfe9e13ef7aa015d4bd8a17518a54a7a54ac99f193ac98718b146ea514e9534ab5934e3375931e3272c09f54a855d4c59c61965e399d37031aba63795209da8f))) else (if i < 8 then (if i < 6 then 0x54c3b2a78d7ae17bb11c5f6a6499b14f1540edf55558d55d64cf8d38cd3471c4ffd955d320bbbfd1153d876d75c144ed476fb54fb998e67b563575d027a7e303171aba637b5745547aac18c32ab1865a860cbc6090fb0c61c95f4f458f8f64b25876c6eb85eec40d5bbcddbad5d6eb79ba709d34b34b753a75374e5384b7ac5808b3d16bf8dd6e973beebb75eade729da7ad2d52e54e93b753c4e5346ca27a2d7e8b733beeb975dade729d278d2d52dd4e9d4ed3971c0f3813ef7b66bd371baad58003a6479da00e58b562da7a2e46c6ab340486eba76d2f2322a5fd00564ff8f9d64eb8ef8f38e93b4f58b7d1711832f18a43dd764efba2f469c6e486bac9df1ef1da7acf4fb293c71aa7a2e23d82fbfeaf3b40243ec3181bf60cbf61653b2069f563e3dcb408bbd17bdb5fe1e9b85ed95b00138eadd4065f79bb7023ea5c0cf9ade6e9ea7c9fa02697a80ea6e9f27e809d4f900a7a9b7728458f57b5b5ff6ce600a077dc0ae075bcf50134bd40753e404ea7c8053d7cd1276ea769dbe6138f7f974a358bdefdbd759e98135d706d01cd97d7747a51ec3fafe9c80a5f40397ee5da0434ee9915013a80501b6427d55de8105f407409501ba9a201404c55b5b81403a04d02d6409c0375900f009ca8e5993ef7bb3075d76dec9aebd34ddb4df74db5e509f0057d01d02540280dd404ed9935d72a267602b4057500b8e07bb1ba else (if i < 7 then 0xdc36604d75e5bd135d67a7cfb575cbe946d9690f902d3d689e807f1e5fa1f52c044f6e30f1ed003dbd656617bb373a8095fb00d3eeb00427dff7bb0198bec2a02758a5d00e9bdb5013acf2a27d03c026bac03aeb3fe8e50cb0390204f5a3a02ff797edb03537d8575022054bbb6b257fd1f56bacafe95759da85ba7fa30513ec367c09eb42fdabaaffaf6895ff35d57f44e7bfc227fbcbfe4fbcf65a3f6a72eabfa3ed138f2ff9c615d57f448faca2222ffaaea024fbce084f5a17eddbd68999f7ecdc29eb8ded5d31bd874a121c61b6f82f774a089db703fd381ff4e5b6459416a6cafa016c84f4f5f402ce48689ff44fbc6cfb022eeb4728658126cf284f4f2da74a22196dbcd13d3d7de941172fbfe13ef1b517e9ec221c9b5402f5a002f98496d17e9ec36da98dbb2cbdb70396ef630f3572ddee94744efef32f2d031edb1b1ef30c3b99871b0c31ec10c7b1eb28487d66d8f72d0083baa0c6e6f5eeda9e6fc7aca36d63053eabec34e2b5b1eb28db1b1eb28e5a05946da0615f0e6fe0013fa0bd68eff7fdfce9f41bedde69d81f7994e6101e2076e1004a504812807eef022066e1404a5c2c08d4095bc0882105341204a505811a81103207414ea04412821e80ba73074f1c6edf011027b85780bb8679e81a0aa50761e043e03f5d7c41cdc3c154a100520eeef0320d6e16086e120c6b781905a0f410d04d0654128390 else 0x5ba81903a0a410f1ec61951b68dfe8caec604af1ba7346ac78dc1e823bee1370aade4a81d04b411415503209752541081dff8d39a3562ba92b96fb4d7599aeb3e51827f41fb7ae16a0654999e3d9ed4dfbcf58992573d632dd85a78f4f6f84680fdc23c04dc2bcf40b04528330f019f01baebe20c6e1a08a5070210677782db84819b83829ade0941a819a07a0aa81d062097525410819f28c13b03eedeb85a8193d73c2ffd8c31dce9f7e495c6139a35032ef1baf503f792b708b84d6f2540c821a07a09a9ea08752540e819c919137d2f503d40cea7ae7bb937d2f503d40cea7affa27d967a057525ecace39937d2352f54f5d495e28d6c4c3b407f5ea04f1d073812b92369f41fe2112fa69b781d813414066a0640e825d40c821e309efb83dc22b781da08a09a821d40c81df344ebb513e83fbe04504819a819043a81903b3effee03fa11e7f79ed1e04ee81219d39855031a38ee06c161d2ac68b86025a0d474a83b41f59077035d640fc08e04f02f80e82104a0c7c8469f4279e3b77fc2dbbad1d1742411d960682b2a57ad9ecdcf596a084f104bd213b762fff35d97db984d02baaf2788215271b24d9aebee37fd82524f9aeb3fe90377f847ff577f4849e75753c73a26bae084edd9ff6fef3d027b673ddec71b3d031a3ad1324a81d9fe8d77b35d4e3fb760a7fe81ff50053c57e363fff40ffa86ddd21ef63fb763f)) else (if i < 9 then 0xcc13ff855435b4173fa19f1f7f9b232ef7ffd18ef47bf3e86863b4de1c0d7a077f8dbffc8f1f723e36e0ce906f621e1c74cb88035ef06a0e6e1e0ba036971105a0d6a0ba836b782d06a0f420d0802e80da50882d06b505a0d420ea0b41a83907bd0334fc07e5d9086b047e34f8dc4a84fbee29715ade0e4208490a342742b507211428ea10426849e3038a7994e34ebc7ac86347fa32d1bcd1feece0c52c84cacab0f179d39bd3f1a71a7c6eb341fdeb2dc46e255bd6507211683e84aa70845d5650820e7382853cca6cfd6cda73fb884e2f4fcefaeab29a50bdc129f7bdd027dddecfbdd00e5999c758ca06cd8f5a7d50f9761965dfe5cd85fb2fa78dd56967beeb45f5cfae1e5efc6a5f7cfef2f4be870839a592fae7d41e5efc6a5e97d0d1073a97a5f4394e1c954278acc6bce1a59a5aa9cba9c39acdce9be96a83ea0e75397fad04fe879e35d41cf194df41f4235083a839e9ab4d7534eca4789e360784fa23f9b0b0094bf61ffbbee2610a5c5020d4215bc2084509b42410a50a041a84109ba8410921171a27d11e0befde0124845efb89842b7140835085ef082117fc026d09042b428106a10426ea10424845e2236d4825df713b8a56f09b42942b50a3a84909bfc4d13e8a705f67ba15d426f1b26fa14a15a851d426e3bb93c76c4e3b085575cf69c8295d78ed899eddde689fe2a9cf74350a212eff6679935d78e9 else (if i < 10 then 0x935d73dbba7d132cf7438ee17fa30ee174b33dd0e9675dc2fe2ba7d16f90bee9f90c6f7aa15750aa1642ef184df42f43150bba859307dd7f1cb8a3717831433a1aac867830eb216e0bb9513e8bff818e9f88cda533d90ca859d42c85d0c39e04f1dc0e3b7d575c109f7f2ee38d8e81c689f7bd87b575c0ce89c740c777a72ec777b2ab2863a067ac2cf71dc0eba067ac63a07917d3e8c7fdf419f3f1cc69fc71b8e375974c2cf60fdd42e8610cbd06427d1adf1f46c2ba8650d2a1c9ee709aebc688e15d429dfe11c7d1afd06ff5a73bea1a750ca1a731a44d75e3641baeb88e227def615d73b26ba9c7067a7dffdf4ff8ffa7159bbd9ed4ded506b1d033d6167b3ddef47431d40e199f8f4ff75f0c31642cc9299a33ecfe905a4f1f78f2dd05cbcea1eff9d42cff78b6c79eb8e32a531865d8d3e7400a7065c3ac60a6cfcbb1a705338d3ccebce3967b9bce3bd7adfe8c69c69c69b3cb68796ecb33e8af5d7ce11fd7a3f7063ee17c41540a7710dfd29ffde6532bbd60cfcf3b986a167b4577861b8f2ed0194b8faea0c755da03297aea0c430879a1f0a517680ca5100515d418d428aea0c43087dd428aea0c43a879e3d3e86a6dfff5b805ea3341ef003701b8f56f01a1843ad0250cd418ada1875002037381bd3cbe04fc2c5b80699ed03a9ba634e529aea64cff87bbbd9f7ba07c71ef8d9ac4fc402adb66b1fe040f252d else 0x3ea9fc39d3af458e5effef3232e32a77dd40deb7013774046f5bcdd003004df803d404649bb6f5324dd32a005d4c9374ca85e801fea013eac7256a6eea6ee6b0521642cdf403405500ba801e38d37d00d015402ea0071dce925495aeb9ed9c13a1bf12be56027d01ffbfe05895d400805ce535d78dc1aa17f7f91624a92bc80427d02fe69e809c03ddf70d01d2e28037501d2f01a13685003401d28640280da80501a187500a0341884db289f40b8069df704b86e852f06303427d428017e3500bf109ba805f880d0639825b5206df42943350c3a84de3b3a937d0a50cd430ea137cd13e8a7e833f3df8d426861cec9aebc7326bae629659baeef5833fc8da02698f79e9f453ff1edee17f1fdee174b3ad3a84d0ea1e7384d75e3427d26bacf57044fb2ff0c1a0791444fbfeff4acb689ef870938a741ee144e2dc47ff4a65750ef707e02b6b9fe7fc81be74f9ebc3c8158401eea210ea1e575a8750f2ba815103a9c583a8795d43ef4e902bdf77eb8356f02b40d43f50f3aaea057184f7ddfae0d5bc0ad0350fd43ceaba8159e3749c5efa7ea06a815d4c6ebad98d37d3f503540aeabac9c5ce3fa8b6396938b747eeab438f5c5dbaef779c5ae0cab4b8faab5bd550f343f44155543eea71e9755540a879e52938f5d1db9c69717eeabddf706b8fd6f0f343f44150fba9c692aaba8150f3b6eb476be9fa81aa05755d793f3a)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x6fa06a1fa879d40aedab4df40d43f50f3a815f20c1214ae7fa852beca4e3d575c1749c6faef6d09938f5d3fcf015d81b49c79e83fcc938d10f50e2dde71e4e2d753b906886f0fb08041d4421e75a8790f5040ea71a21e43d438f46487dc54c24e3d583e4137bee41721ade13440d10d115442ea71a41e43e881b2e93890f420e710098bdf752b90d6f103443445510ba9c4021f4c51036295ee9e9b2b17d10510d440ea1f412f90a090a543b509ba852a1dafb2909a136bae729aea63c1b42684dd94824014c22a9eb7cd0e1936c7b0d3c37c20a210da1d6a1b43a881d40140a21d43ee344802d68543dd7d0e50f543aea00f414436d989200f5d057803d5f43943d50eba803482886db3549be856872a1b750a3cb6d49be856872a1b750a3ca890079e82bc02803cdb02be0e50f051a8510eba80344288050db9d900801eafa15a1ca86dd401a41471d520a80346fa1ca1ea875d401210db072bacccf4ff3d3e7bea3d20aa1c513e9847f6da07b2eb2db696902b9c2883090ec48be6469b5b506bdbb51ecbacb3ceaa8a1f750558e2c9f60f2207a076938f788ffce9c18b6a0f4174bc3cd08510543eea1e6cd80601ef1801a9ca53707a10a1fa879d41ea9b8ba04df42143f50f3a83d9b2120ab82e9782bdd06508541eebc770016a9f6324da6354df4dd4e9553754d66edd1d28334215907f02dd653794dc129055c095e38 else 0xd3204a811ca18d1c78e36f8f59471ba4157aeb9e346e58f60adbaebcb1a562eb682bfd75b35657a3544b78f4a7d6c67bdf7d3653a55468a6ead296d8ce137d3653a554dd52dc72a6fa6ca74aa9baa5b3ca12715cdb1f7d3a53c555dd52d535aeb34a9aeb19ebacce5ecb633690558e2c9f6e2d91bdebc156a74a78aa8d95dd415e8e3d25aa6f26c29057a38f49f6be9d29e2aa36577505691c6929bb5c934905691c6927febb5474a78d3e56547f2df28fe57759054027100a4f02a44712253766abad3d2caeb9772826523682b48e3493f4aee91e29f34195905f2dbac82a01388054f8152238912bb96f54d75ca1cae9f7681aebb6326d3a6ad1babaedab4d75cbb062e74a5f7274d20ab1c593ede1e3695f4f9419551a2ba0b75057a38f49fe96dd9e0a415e8e3d27fac3d7d3e5065416ea0ad238d24fd25b727cbad35d76ba42ed750bbd31a6bab5c1c72d5a42ad750ab933e9057938f29fe4e2c0ab5e0af20ab50627fda1051ad546a0f7505689c68a7e89c7a057a05b8860482bd1c7abe84285aa157505691c6903db244f44b79363f06e5d890120af471e93fd5f42142d50aba82b48e3493f481ef2ba415213890a7e8815be81a842a0f75054027100a7c840aa63cb7ba7d97bb31f5d7a6d5d35d6d73bf28483a800a18d336dfc69f76597d060e956da05545d41d40050c6898815c6890758016e8da1e830575077a4) else (if i < 14 then 0xc40ad8db1241de8016aea0ed2e5aa25514facb15a8afdb59eec195cb68ab289075801631b5546da83bd003d72c49077a007a31b57507690034975e5aa4d75db6d49aebb5120ef200f263e736bfc69e8e40a2d75076880344c74529cdad920ef55d41da58e214d131c5b5920ef400f55d41da400d2b35490748401a35d41d0080242cf49c593ed387ba3314eda072d638ee01b24ae7ac63b375b39272f09d3de06f16d3a4122bc68f7ba433bf1da52cdc5b358c77172fe57e5f8d24ab5ddd9e4fe80aa1c513e81da58e9fa53c6fedf1e34f1a73d1f1a7b7c4329c5241564fb076ca7da82ac7164fb076ca6f4e9057b10a0da012959d444cf18285015eec71090252bae3252a4877d8776c3bef942594094aeaa1d648ea9825204af1c6025408cc66d678b8e938afae699ebd67f5ecf0acf5f7d74ccf2d52aa4eaa4a9b9c17a9b4a399ffaaeb1d0ffd575938bd9093fb2fd2baffa263b9fd9615fa4ff780aeb2b0abf2c515dda127f6f695fa7af199eaeaaeab772919d14dc109b3d7df7a7da73d5a57e96749fd8156eacd941e3b840778b8c6a9fd9975507940ba9c6535d6331fe902b4abacff872eca8c1093ff40af4077fca4ff479749fd815638b6ce2fe38d9535d415e941ce127feabae3749fe882bfd75ff293f9082b46bae374713fd2057aaeb271e7677293ff40af471e83b5aea0ad20ed78dd21dbd750edf2b9ba49fe else (if i < 15 then 0x902b48e34abac82a010548b682752341fe902b48e34abac82a010548bfc3042415e8e3d71c622a7194f4802bd6dd27f60558e2c9f6a9fd93eda82bd1c7ace127fe93fcd75c6e93ff55d5429394a4ffd02bd1c7a4ff553ff5a82b48e34bfb7e93ff20af271e53fc877c9fdaa7fe4feda82b44e3453f443ba3638849ffa057a38f55d415a5c6521dff5d73ce9aea0ad1e522ba2b2ca1df3c99824ffd02bd1c7a4ff553ff5a82b48e34b8ca7ddcbaeb9e74d750568ed749fc8415213890a7e8d4fe43a82a0138805b7b71bf07482ac7164fb4c9c7a99eb0ce13953968120ab6cd158cb40cf58c758cb40f619efb67bed96811df2a7de25b637d9b8b651b5e1370507160edac86581efa7763819601e533d731d21b6342e27e8293853d698df8ed29b6ca9edb37e13a1ea12430e6f0ec9e6d3e1376bb0bf3f1dc4dd2d6cdd65dedb65d826ffd7c95dd093d69b375b0dffe9e3471a36a795d66a5caf0b3fff8d196d3f86fda9c6ec37eed9a965b89b6c521dd69b3642b2d825b771b826edb148763759b6a7fdd709b8ea596d3fff5225796eb7fa76a795d96c8be0fe3465b021ffdd725a28bcb47c37f5a7fefde1bf8d04b4c752b375b96eb61bd65e54f2fda9dbc10e1bfa775a6cdfa487ad2b14db52f3759badcb6e659ae1bf8d1d692da63a972d92edb75826e58aa8d9badb6dcdc6809bb62f5a52dcb52b375b6dd609a7cf2d4f6 else 0xa7776d801acdd656796eb6e84de3465b22e1376d801826ffd7f96a69ce4d9645f5dde9dd3b96a7cb6006dd2d70796a9743b7a749aaa2ab3c68b28b28cb69ec69e3479d4c81b352caeb2ec37ceeab54275628a2a43f6ca8bd9939f3b9a7d6cacf7a4376fbb96b7a42a2d3925d29d52daa5aa8ea90a5a9ca8befcd8d2eb6d9cd5f7ddbeee5adea2d3925d29d52daa5aa8ea90a5a9ca8bee5cfc34f9eb6d9de90dda6edf5bd39a6fa72aa5aa2ea90a733caaddf7bfc777ff798fad32ad67e1b3e1bfbeee5775adea8d3ad3bd559d52d4e545547867beed976fade9cd37d395545d52d4e7fb679f86faea9ccd754320bcfcfc754beff3e7f294ee6cef4b6ed976fade9cd37d395545d52d4e7dd63cdd3bbafbfca53df76cbb7d6f4e69be9caaa2ea96a73e6e9d777cd9d6df3d3f0d9eb7dcbb7d509125a9cf2dd0faf9feff3e367adf72ebaa101273efe329aea8405e1bf9f3b9cbd75acf077b5bd458e54f2acd559587554559517df9f2e5b0d76dd78786d783bdadf1e69e959aab2b2eaa2aa2acac3ee5cfc3961ebd45a72a75aaa3aa8b66973f1be9ca9d6aa8eaa2e0deb9f8fd19dddde1b3e77777deeb39f7b3eddf3df1f872e5948f6dc64f3baf994eb66d3935d7dff329d6cda726bafb54d754320b6973e773bfaf372ef5669de9eaab2eab0ab3efce3d6ddf86fa79a7aaacbaab2b0fb29b356c365b77aeaaceefc3bfbac73))) else (if i < 19 then (if i < 17 then 0xf9fcae00b8ecd34d75f7f95c14a63b34d35d7eaf3cf94eae17ac9de7ad1ee8769fbb6baa77959575f7e51f29de70bd64edbeb462fdd67abaa76dacabaf07a9dcfd35d575c6735d72bb07ceefbd94f2d572bbdcb9486bad9a5cfc6baf2deb3067770f2cb87be8e5b3e396feeefc53bbdcaf0f528d53bcdf4fd4ff55e755d72e277d9652e7ca75b37efeef1f0dad754ef8bafbf28fb4ef7c1fad6baa748575e19aeb8ce6bafb294ef79bf7e1b5d575ddf8fb773f3c69aebb5c98f76de7ca354eaac56c7efed98d9ee2ea9de563caebefca3e53bdac79b1fbe366a9db6b1aabaceea75562bc1fbdb354244b1e5759ff9eb15fefced50912ebff7f777e2b1debf4a947cd754245f5d9ad4d759dbb9f28f94ef35d7df947553b6ebaaef65573e51d84edfaebefca33b4e85ebaffe65da1ee8dcfc7686e7e7a37b2e7f294a3be9dbf5d76ca8cc8c3a9d26aebeff2932ed9528e79a74675d7ddfadaf9aebf6ccb8febef0cee7ed9ff79a3ad1e2baddfa90177bbd79ba0dd0d88c6e90be912c48a902abcaeabeea4093b93f69c5fe8fd370ae80bcb1881520d57920755f71dd0edf7b6ba6efec6121520557dd57998ffd21fd03e56019acaff2fbaa1225f7ca069dddbbad7d907c6b959d68d4815eeff252704a76eed99ddcb719755f787ff4d675426595d35d5088a7cb9e9dbbb3f4cf5a32b39b7d354264baff929b8253b776cca93c3 else (if i < 18 then 0xf5cfae759aa93acddcd8c202a74d3f5657794dd5080949ca735d71be67839cf7cd7542459777ceb38ee876f7cfbacf4b549f0e7fb9dce9e7b83f727feb9de7ae80a6af2c4454e955e54dd5755f58ee790b3cff759e1f63d3988276cac39bcaefdd9d3b777ddd2efcc628377f5d58c48a9faabaeaa6af38253bb674ed2fdcee74bbf29ac67153a554dd57563b9e48fbd6763ac5afbac73ff73d21f574fdccf07eb5f5fed29d312d7b7140fd2cb5ed5eeaeabaafac773c99e19f5fb7bacd755d719cfbd5d707cfbdec72d572bbe8cfbdeeb387a797cfbdec7d8e3d96fefbdcff7b6ca52eb3bf73975df98c40a9feabceabacddf98c242a7fd205657f979d50809759bbf318d953fe902b2bfcbcea84c9759e7f2d57dee7b120cb816e529f7add4adc1fbddcbe7da9c6fd754244bafbac7efb71d639e514dae4a670f60f9eed7fafd36f656a5553ad8fffdb3a5997fbb97cda1eaa7e57963b9e54f0cfbca5e7af6b3ed9aa1016339f7b55290e0f9f794eb97ff9a9f953acffcf53aff7f77b2e9dd7b2fb5d50912f3ff7f7dee7fbd6ea7dfbb3a7ff7bb210b8d75f65ca446e094eeae5e6ceb5b5b3a7af75e5c6baa132e52013cff7aceffca0fb2e79633d79758e2b8a9294fdbf1fab94e0fbdb3b9ff7777ba02f2cc4574163206e84bc902c48a906a40eabcafa42f1e9ddddf7bba0338815d058c506e8440b119520d481d57d2158 else 0xef28053bb9ed81accafbee8d3d102174eee82beb38815d018c506e84beb1891520557dd4812171c5f72b1f9e8810ba20e5f481ee82bef4d84459c48ae80c62c37425f58c82a40aafba90242e2812fb6777ba0b38815d098c506e8642b18915215485d481227def3dc107c677217643f3dd913e3e7bdd0ee8a42b111521548923485d4915cee9d3d90bba1b39c574463121ba291ac620548952148dd4892478e54dd098c242a43a913a90b83a777e33fbf19dc85dbe7ae86c620548952148dd48999f19c50a5f8439dc89bb7452358c40a912a46ea48b1afe3f46777b66667e8449eb671bb2ad9a670ed5c481e1967754567ecc903974b320ff72e56676e90d3d25974f17276ee3a4e55f0e1c5edc38bcfcf2b0e2cb3e58f38a2d273cae1e1ddc51e93c39e573f2af3cadde9c494dde9dc395783f563ceeceee3a4f0fda4029b493e32bbf577d5d297674c44549752a75297a25695d80d760aee96ce20574c63141ba695ac624549952b752a4b1e354f74b67090ae98c6160dd34ad630a0a932a56ea54963ee8d2bbb374be9bacc620549952b752a577f14f4aece976005dee1347dcab3e57603e9b62f74a67102ba5b18a0dd33a26dd62c4a963122a4ba953a94a56e3308d3a6b410a784ab32e5764174b63102a4ca95ba9538e96aada76fae7c25f4ee74cf6187aba9525694774e9e375bf1d56e96c67152654add4a95ddce3)) else (if i < 20 then 0x9535d73d2935c1d3cfb767df494b3b6cc652cedb3193332c3d2c9d233f5cf86efde79559d509126bfbc1d39ef2b3905ef65dfb637ff79ef2f09cbf5ce1e6602c3dd23ef71dc1b1ba5fd73e35d58d7c74b49679fe3f5c6a9e9dbbc2cd3a25d27dee1e3a1673c61ef673c6050c849f099fd356bb549a74ec76895df1e6ee3759a4daaef6edaf9d0f8dd9e5638acea2abd3b5b28c740ddb5dc9dc71b3d2b1dd2e38da96d3771d2aca3766d7878ddd39776b3cab2bff5da4ee9dc6ecf2bce87872b3caff0c38b83d8907f4fc4aaefcfe8dfce87d3b3ca9eb660edde9dd3b758faced7da89c28d1729d99249fe7ebedbf0fb4314e906bf13eadd4a581884a94f4a8b955c6b2b9c67cb8993aa1a4bbe97166746293f5a97abb4f72b97c93ec13ec5df58c40a942a5eeab8aefcb260ca74d680745dd1e4fb2e6baa122b34b5b7b3e77c93fc27f5faa1d21f5f1da03dda13dd66cdefd577d13d8bd47ba7493eaf093ead7527dcb3a49f489f4abaaeed311160e9279b7ef849e4dc6524f1631196729278b188c989913fffd50ef927987b0f759d577f60e9f604f92d9c98c82279cb3b936a6ef7e7f674d752d7b27493fc668b6aefa27efdc93cc0bd5dfcc7b95dd02ba7da827a9d452a1050a29e1bfbe577e187ae0e06122d4c2c9ef470d2bbb0bbb15d78d52613daea4f2327fe4f3195dd530972eead754245674aeeaaeead7567ff2ef else (if i < 21 then 0x77293fa7974aeea98400bbab5d577e6729aeb8e54d75daa5dd530ee1ef930946a61a5c7a4c3272bab1d3b7f28f7c984d3530d4dbfb41293d152bee56df2bbb0bbb15d49fe470aea8405ca61ba3125e9ad06e8c457b7a7a4fa2a34fb621d5628a7455a234fb64694ca25516e89d48ce5fe50f2614fbb6a8508e89342da354fb62aea8a5695d1469f499f73446afd6bb1b77cb7e7dfe8fee0beba367959c3e5c7cb9af3cad7acbfddc9d32677f752f9e7958ec5ba1f2edd6ed3c67de68f2f28cf2953b3d0f068df2f9a41c342c7670f3db3ce53ef2885852488fb993a27cf4a5fd4f592e52cb1394b9b133d8958ddd65e553197592e52e524eeda5f3dbb692a77cf2effde39b7ee4aa8c68da834ec1d83bcd183be557256dd6becaea7de2b1da58e5dfd655e6a38ef8edd8acabcad2b02dd90bc351cf7fec6ab2afa7d6be9dfe9e6cabcf7c765c561ec6ad975474a53f0b6689a2fa5697ac5f27846001a71a3dea1450a73759460e8e2f9e36c06c973016e6e50eec067bcf04720429bdf040b71f23b082b1e11f20d8fe93fecc41f805b3696ea05b960408bdf2a2d84d927cbf7caffa67e9efe9a7e9ff80a0173c11d42f480ae07a60e81069c6882bbbaaf2edba066dc5a96a7f4cb44c1ca14d9389c0452e1a69dcb9f2636e7c45f6e555553fecb0a3b38f9319740e34a65cb6ada05e78223e5bbe30202f0e002903ed76f7c731 else 0xf2c36e7c5c419f81940150f696c41e7baf611067f7cc0d0978ed48429adc47976dcf9c1a130851e1fb74a52907afa5d840014e42240e5e11e029ca5e05411407f3c1105823c0ff1d44b25512a868df717043b725512a80672ecb92a8954ffa279072d825814f013a50a0010b765c9544aa7fc280212e7c98ffdff92a895478220c04bbb7809bcf7433e216ffa1a787f80d8497d282618ef032a0f8a5592ac16f758e3abe5477a529481d7204067bc4b5ffc18ada4e3a5e7b7be5fda8392d5f4bba725512a8015e08ecb60d5f2bee049544aa0292de7823b05ada175e7b77c7cbfd56ebda94a520c4268297d2eef89544aa06afe02c16dc312a895408a74adf3c11e56c808caaa004155a764aa255035705f3c11e0040c869d410ebe294a526885903a006eaa9544aa1fa0aad0025512a8054149a777a529482550402aaafa577101a154e979ede94a520242896a0b4fd505f4a9c4f90821a6a94a527a83d092b69a2a0b9bdc74a53f0d66ebcd2d3b58f84f98f138f1efc74ce6eb28c1d156c5845b5bb25cddcdc6fdd961f2a22ebe63f2a2f7c01d2e45e3b7bf15cfcd459b4b755fd002f7c656d80d8044f8d7be33bf4ffe9d7e99f006f951d41349bdcfeb83a001cd407ddd6b976dd0176ecb65a0b6b9689270b800add67973e307b73e14f6dd2737cb0a0338f8c1e5d01ce6b974be5440837f2e1d5682676e7c3a638a9bd72))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xeffb2d1cb639e1f1837ca88156af87cf6c2df26fb061c3ca9d06f8ed482eb70c00bae5fff56d0102eaf9af6e9c82979f766f3aaf20b2042f9bbc03394bc07002a9dcf98103c19c9de7a86eb37e0e5bee200076ecb63cfbfec4d43b71db9765dff63cfbfe89e570b6016037c82eb4187483fb2e9ff8516c03cf8d77feffde763cf9f30208807bb78013e58e84bc41fff426f9dfc05002bcfa01047bc091a3e3507fbac55d5f1b0ef31a9fae45209778a53ff8235b400095f2c6f7c77ed4109faf3eee00409f2f981d9040cbe39775f284069ff3e60764903a105f2c6e08f8efea03af699a7082d285e7ddd254909dfc2a011bacaba0c48128e7cc0f2f04957902a7499d69ac8d09dce39f303c209da1375003af89927283d31481ba0a7a5a99d69c1513d4cd20eef584049a27ca52f3ebb59e20e55d7cb1bd4d3741a9fa70a7a94bcfa9ad6d052136a98aaa9c805284814a5cd9ac2736df6fffbf372fe299cf23ef7cb2bb7be39b7a629cbe59537fe6c68e5531b74e5ce4dae9f8f7be34176f7c102ef4e5f1cea6faa72e79ce9f8b9e6539ffc5e1d731ba6ae64de139b87b7fcdcb94fe791f0747cb1bdf2ca9d54daa7aa6aa2e2573cff67074fe6e5be9bc3b7be3414e95535c783ffba04a5513a987093bd3c556af9635713b9e7f95d29954fae78bc2f8221d5c783fcb684e6e1f9452a89d453a598b9ece4be53b8a7db4a3ae else 0x7e9564eb55c8ed5732c694ad14ed1ab8f3fb6f13faf3f3f9cef7c4fe6e5fc7f372f977241dbfdfc7f442df8d2b7ddaf8cf71490e29c0a1cb6efd83a96fbb5615b4b579f774ef0a5753284b79f303ca49491f18d2910cb9f303c2a6baf8ada66dd51628b7431a52aac516e86299f77ac2b691af3eba210250be58deb0ada409926891af3ea44aac2b69025a99a46b936af939dde620fd3689f4d7f4e5c7c6c3b24f32767c3ff7c1026ea514c8eee3e361d9534abfd633e1f4f9e7c1a13cf3e1f4be360f8cfdd674b5ff9f041fd2d9ba715ecb1269ddef8e6def8607796bd53bbe39b5ab866be5977548b3e2e785ce65dd8306ebd17ce7bc7bdc284cf9f1e08925a9dd693a2d1d71ed4f79f1e0f0b7a00f203b0f6102c7bf7406017404007c64ffaf3c6b53d4e9badc5d0177d3601f4e7e993bad00c0300f5e7f73fb9da75ddf2649cae18a5abe595d3b4a46f77c780a17c736f892409f2024c79c584f50025abe5953ca87aac9c278ac719a74ac2e66f213bd053f9bf7d73bb4817c9cee9de14aea6f8d845431a52cbe361e16b5d7c4e5bad18d296cc539eef385f2caea466be39b7902649d262be5952954812d4e5315cc90512f03def8e752754b5726481d9074fca77152fd740e4a7ad2a7fa3359b819ad4be3b7098f7799a72be595d6df1cdbcb5314cd394e97cb2a54a96a6299ae6fa2792762da77be39d7527c11a6f2d7) else (if i < 25 then 0x3e315f1cea4ea96ae724e44a75bbdf1a0ba93e0817798af8e752954c573ac27e76bcd8514ad5cc9534fcad7ef7ada7f37ef35c97dbc5751c76e193ae3bebaf5e769eaf9654bd5394e93b4f573b73ab8e91be88b5c97b7c7e3def8d05d7df040bbcf97c73a97ea7a9f2e1073eaecbc89cd7e5de7cbe3414bf53e5ce38137be08194bf53e5c7de9f9a4fadb746faf2dd1be97f9b09429bf40f8b93f349f5cbb0539e5f69f3fd7f4f2fde009f00276d400b99d5e2f2fc1d267cfabd57027e77a8697361285200dee4b9870267e693eb7d3276f55cd3cd46fac82a6753eaf34afe692853fe16f024403e6a0cec7d6736b2023901482c6747320609e3e01e20f267e5cdf64907a730d101ff840409e3e67e4fbcdee71a2796c242e61a278f96a7b599e3fcb036c092df333bd393f1e5dcbbf37efe3cb881334ede0bd3f2bfe2aefefcf7e857fa36ef3dd68fbdb0b5b7c78fa876cf99fc7996fc6eb2798789f20a6e1941a0beef04ab6bcfae1cf96379f20a41883579f506d4f904a0a56d05a0c5c57e7ff93e69f95ffdeddb056f34790b2fcd5b8eed60c2ec19886cbf32c32ae0c2beaf1ae797782d062f96541953e4128290620b5cdf41cd365a44a55af7c68297ea7cb9c7026f7c103297ea7cb93d57c27e7dbb6e8f36128527e693a5dae40aed730e04edba339feddda7cff5fd3b7fcff433886f50ec43a5cd73cb7c436a0b4188 else (if i < 26 then 0x35726f7c682831434ab20be05ae2df3eacd5cea1813b7feef50d2cb7476dd197276dd1725c9be7e693eadf6ef1c1482df219a76ffdedcf21eb476fcdf26f9b40ca9df96f917d64e4cfe4b3fed9fceab87dcfab8213f3dbbaca67a8769e697353b767eb753eadc3c14a87af34e7967ddb6583ba05cfe4b3f5ba7e771ece8737d103edf3e3eb6796e4dbf352b763ea39fc40208fef8f90596fc9f79db2dcce89fbed96e4cedd272df33f7fde7eb682d06bd96a2ffc891ebfc4fd9b70fd8a7eff612ede269fcdcb09f5b15fceffcf21c45bfe53c772fad360bf57eeb85d461215eef08a1242a85979f5c482cbe58de134248550b2115e7d424146a1342885908ae412fd13e429f38d9dbc5526afcab24dbbe5c7cb2b8be865f1e07c736f83412e0a71af0639c092144d50b2f96542aa1eab26bc14e35428b98ab69fd15f99dd378ba7f37ec0340a276f78510b2145f2cae04f8e6de05a05902a015f2ca80aa07a01d00ae7e42c027408b42a78f7be34175d7c102ef0a2054f17c73a976a78b9d57427f7ffacdcb3baf3617361285800cefa6cdcbbe64ed3c792e0401f8e20dce1ef02af9397597c67ef02a70be5952cd4e17335944f7be3417067c102ef02af8e7503540ab98ea901bbdf0afae2af8354de145f0c12856a145c9f22a882ff1c7dcf233a0dfcfeffbdf4fe6a7c7cc93db398c229f2cbab9d4734f34b9a9c477f3519 else 0xdfcd283df79fc93998f84d9ce42073c10cfc917ed5df3fb59e48f5946d460a2cbb79227f3b1e11779edff87ad92f0267f16c9f8c38143cf73fb0a7abf05539bf916dbff32a8580acb3cee62c460db8055d788511a264508ad79f51109da88911a2745085510ae4fe8b6df9910f2ede469367e55d26ddef939724d13be360f8cfdf226e7046be59512287aac857845c6dc23e0aa224d911ae1cf63d3f2aeaf7fd23fd24fbfd93ef28489bac27e6af6f1a7b7bc4cbe4e5cac4ebe33f79b227454be5952bd44689d1326cb964a77aba7bdf1a0b923e081779b2235f1cea57a9b2e4ef574f2d8277bdf0afae49a277c1b01f06a9be4db84dce1b2235f0c1295d42655936e365c97bed0b2e9c38b7be3414af5365c791ccefa7cf76f9eb15f4f924ff24e0da6f284fe709d11a0d7bc4688d7c9cb923e33f789913a2744c88d7cb2a24a83e80f446b841de440273feb84e6f942449d2ab982521eae084f9ff3c0d41ecf993ffd8382778fa5f46ddf25f093a68a2f0f2265f27287ea2743cb99d137be34143f50f2e3de5f4fa8fe9f24fbf7c7e44ddcc4e5bf5691374279737d00ea09bb384fefcc1c0fd265cc344f10ff20eee38136f3f61ffbcffcf4efa7cf3c873ff3cf21e1e54f9e907703783cfd43e7e47ff78906fd9cdc415c3c20f3c0a04abf8b579edfbfb91373de14220bd43c9aa6c895720f9cdb7d36af9617be4e513287a))) else (if i < 30 then (if i < 28 then 0xac89784ab820ec7a7e498e7cdabe585ef939453512a6be450b9f90fdd9cf7ca0f2f9eb09fdf1a6fdf7012b94a78d2e019316ce9f952fd9cf91079cc153e220d1bcc51079022f93940b5314d6a6de408b867cf79f9a4fa39f57b8fff2849dd41b5e17c97a9aae6744efde6ab8f77d39cff87aa9691079e1e696dab7349429be8015395915002b964273fdb2dc57e04b2e61a244889de381220fb2736b5939d17c97957a18bdd4a7f7f7dbbeff739a882a0ead8afde6a174e6fd7b196fdce7dfb252e3f8720103adbc0d3daf9619df67f1ecf694f90549b65e1f6a025c07759d3fbea07816d404b8f7ea0612294d9df28aee4c82d013b7486e873e441e436d4e7c883cb9f8061c64237292a31d437471ffe0e9fbfec41e7af4883ccd03cfcff60e55ee7b539a882a0eaf3056e384a1db67592fffffe55ea20b83ae09e939b082c0eb3988569f9abf939bf1a543af205cfc8652973fca4f7cb9b0600429868c84427e6afa27be482ae02fb0d13fe13f357d17021d3861676d459d95125b4b25fd3b903674fcd5fc9ef9105f9b8b55b5cc904011489cb767204f37abe92dd9cff09f9abe89ee8b841d3b74cabf939f2185cfc87191b3220b399c27e673fc30b91f1c882afe9c935ae5d86138d166ca37fc2c30c68cba7e6afe4f7c9cf9107973384fcce7fb92e105013d6427e6afa220fe0ebb98613fee93f438f9d5a4e9ffd3f283 else (if i < 29 then 0xfb57f27be441e41de48173f21c64a96b21107e6afa220fe0efee021f3749d20c6562877406d2f50a0518f3f349a039102ae9ea728813140cfdb5283ba94afbb9ad395fa14bb9bd4d29a2e3b9c5315ca6e6d5777ba15bcf6be4e7778f0fb7407c6c2252e5695df1b0f0b5aebe272dd6972b4b6b89cf779b2f96577d295f1cdba52fa74ae2f96492555d394a5733f9ed7c44bbbc787dba03e16844a5ca52bbe168785ad75f1396eb4b94a5b5c4e7bbcd97c4d2efa52be181dd297d3a5717c4d124aaba7294ae78789f3d77dba02e2f8e724955f5cda7377d7c103124aae2e4cfd5f73cfcac79b55b912e2e4abbfeab79fbd5ccfe6ae4fe771ecf36dbc7ef67ddf7ce8b681f5cfe2505a57e4b5d4faa529b272b9be8f1fbfd1fcd1a6e94f8d024956e4452b994a6d6ae6774f54ad3fbe6a1b8037dc0365cc374cfc7c5bd0297ea9515ed6adc89cf18b575b7c3ae492adc0474b994a6ae66b7feb9fc5c0a9dae78efa3f346ca535727f21bec9faf7d19d3e3f47aae69bd246e6386e9c3c76fd572b36b6bcbdb803f2666e5e93a725b4c339fddad274dade923700e5f2e619ccfe400d4f1facedb6a9df3fbebdb687bf17b5f1cdebcf3a737d13573f346fbaff3caa7effbdf8bd7bbae4fdca6bdbd79f301f1cd73ea013571f3bca79e2ccffbe77e2f5e70eb9e2c9edca7df2e4f7f6cfdc41e57feefd65ce53973afcafe8ccd255bcf else 0xe437d9cddfb5fb7376da1b720ecb7220f3cdcdc01e33f905ffbbf596e00edce9e3a39d77e5f2dc012bff7ebe36372195fd572dfff10538cbce54fefff021949f9104cd29772d9eaa74e009db3fa13f6159865e2fd0dffdfc3b778217cb2b84be39b71104a085f2c924a825062105cc7a7cf4fdc05473af4feffd93fbe3a3b99ca5c4ca76f7cfedcff5cfeeae77f5e9fdffeaf6cfcffc3cf49eeff003ef99edfcaf1e9edcbff2cebce6fa3ebfbfd1fcd1bef0266ae60e9fbf5ef8a646a99cf29ef815fbedab983a7af4fedf181cbfe8f780da0d99f9feed88f6f0f6f30aebc214525bd19f9b98f4a651ce1ca5214aa669392e6ddc3293f239c8114ca00d0120c7b026e053e5268754df290abf95fe2f87e08afbdf272e2af8cfdc584343e4208517cb2492a1042ab9f9953e7be3def8895d7df0af6e227cbe268925420b8f0efef3d6e7e57c40dadc44f97c9c492ade91f2105ca5f9f9a67a3af56ff5f1af9bb9bb3d0db90411f9efb2df7d9cdce63d3f3e362651cc3299b3a7e69922faf3b1ce32ff29f9b9299a1c3f5a4fc9f98814ca1f3b97c22fd7356e44e3c3733b854d53aa6f95b81d9b6ac78ef8ca66aca6681abc95bee5d002934df29fcaff21def8895c05f0af6e10005f134492a075cfcca9f3df1ef7c682e02f8205dc2000be39c92540eb93ba70ef967302b3e67b9642ca4d27bf70086949a1d52533f620df7041)) else (if i < 31 then 0x92934fa32992edd0da754acdf58a7f33ac5fdccfece93ac53dcdc2c2052901d37b597817909203fdf830bb8cbe4e24954c91053482e8617007d6f21240734b8cbe3409255324c14d60c2e3cfb07c80f209e53b7c80e517197c44924a8617339cdc65f0af924a86171e047974f8d954dc65f1a0492a185c39e99f19bad3e3409255b911cae1f74fe6578c80e01bb43e2249255b5c797edf203c9fbb43e3409255b5c79a7868ef93afa03f3c20d5f2c3878c1cfba5759d203ff9ad2ea72b9c64f23eab4533272edcab4c1d2144071f9d47fdf2750f80ffb8f0dd9d3573aca64074e107a99cf29fa1da4fa89943aa00e8db3203a59d27de40746de323a99bc83cf1d6cee5a0729cafd00744aa46f3ad3b59fcaf7c37d6e3e5855cdc8062a826740151ba2753bb449d7c39f215f4e1cd3867e67b773b551dce2064a680ca00e8dd234057e9cfddd584828a5401d1568dd3e934473fb756b49ab6eedff0ede63f0f3b782de7edfb9072f6a1af32b2a6a7bcf58a6ef3fe3c241455a353df876c1dcf6b2c3770ff3f85a869a9ef3d569f682fa1b92ac86fef8efedfd8f7c2963d6437f63db9537f725a77c71e29a795e461bf777f650db19e4e534dfdf1b28dfdb7eeefef8fc4e69f1dfd651bfaca37f65ef1bfc7fc31e78437f6efc7e2f087f4aaa7c7767e3bfb776fdb0774a698f72bada54aa773dfffab503dc0f1e7be9b590b554f else (if i < 32 then 0x6d642dfcf7d3f703a81f7cb179eb43438a8be9352af00fce18fffdf7d1dfb97ed2f01efd4ff363cefda77ee5fb4b52478220680968ea07b9efa7efbeaaa55acc2b8740f54ee16b142ed0355cdba082a700aaa956b2a1a8fb9fe40c9ac4180de1f4fdff22a4d616b81bd3eab473e8641bd2a9d973e2e20da351f3c113dafffdfa1b9cb9f0e981b66b13b7ca89ed7d1f69e6e20b7b4cf01cd0e90579c81f4fd83eab51f3c1040bcf5ac85d1087d787f8104aa7107073bc551297ff81aed642f7aa240f61d5479bde7ad0e2a24086d7d26a55dc72112a71075abe4d73df4fd83ebef24b36823482b9124011a41ce2a54828f04487154e72876122a7083bc433454a94d5a8fb0ca441c066d0d688482bff9f261e08205e7b7e89482bff9f2fed6483841ddea8bcf6f78c6e42a8bcf5c20432be9771a84c41dabe5473943e9fb07d7b723afe4082a41ce2a55e08ec89cdcf950f95f72985441c24ed44f47152a19e7823b12f3943fff60fa76e694fc810714af3dbaaebff9f2ff456274d29ceabdaa8861122fa4d4aae32a9729b91ad491e08f32929e68954e157062be20243eb590babfbf7fb4348928f3e6b21ae0653e08e8d6433e60799494f3448ab8055f10a21fa358b8eaffeca7b01be33f3662f6902f963e697cc30136c0fb4e579f3590d7156b219f303cca4e79a24294f16b171d4de9f9ed68b51be74f6be4e358a25ef8d else 0x84b455f1b0f16b0d3f5cd625f6b5965e26f4e1fcfcf72fb5ac3f27fe247b2c3593997f9a3c7cd6d61a2f65a545f26c8d937a093881b113f6b53e9f111202e376cfed79e90567f2979a9ca47420ef0892a9c0e4469a75ea89a2d0d0a88350e268b52aa588b4a9c0f4d3af6828a2a54d2ad493be5538838428a534e7151204368a1345f4ae93a0329b9a5de0806268bcf6fe7bfb012729a584a82e8a9620e54481032194d1374a17d26868718e49efb65525ebced4a4f0e4b1a77ad51fddf6bca368e57c3046868736ba67ffbcf1a1cf293a77ee07b8bdaf857b3959d68dfb62f5a39b7d1c79e6094edddad65fc9ba50d893feb9780da1c7dfca52d0e4cd8b1e77f7b0780faf4b439397f7f5e9780cddc96bf3d497d3227e8cfcd26fcbe65a8a76b79ea4bebb52ce7a9333ce86a4be99450869f5d9ca547819e60d4b270f26b2937e742525f4cde89b4efb3a7af24ad0e3c0d293aaf309ebd3cf39b24a7290bcedca4b5ca75faa4dbcfcfdb25a1a1cdd52f6d4b4da99fcbeeb438f08cfdde13f173ee40b503457bdf1a0686873294fdff20535db9a1cceeb752ae0ba5fddbcded0d0e1b75bcfe40a6ad40ed06dd6d5fbe7e2d4cfaf7e50f3a73f3a5a8cda1c4b4a39e553f16b28f754aed4b4ee99ff7c947f6a2573f3a5aced6870a39e2c9f5b15f5cfe62fdda1ccb2e77f3438f9cafb583e5e46e6f89fbf5e0ca9fcc5f8e084db)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0x58acf377e437e8a51654b34099928f0e353f9fc814d5a81fc6b251f552cd1f9d2e4b59a34952a946828f38652473facb509344fda2103bfbd81b2d1ceb8a4b5cff92553f5eb5170caaaaaf8746b1444d88bb803e59305ea69faf964d0d0e3ca7eae92d0e653968726002abdddbaf34392aabc9f854d79a7d794e5c9e0e87ebcd3bde79333c2a6f074f19f9f6f9e6b20af7cb268687136678f7b89db3b68f7b4343932d0d687bfe1da6f7c681a1a1c4d82da843c67dc5c6df6dbda1a1c29a4f8cfdf1b7cf3426c073dd2a77003c5dfeb9ed49e7844ffb200dd80feef889cf5e93fe73dd931e179d39c003da3ebb7fa2e7dde04dfa37d76ff77e9c7febf687c4237e8cfdf7e1525e6893a12f1539db977b57d72d0e7e4d4ab01f6d694ab832beb0332f0a39b7631fffbe2faef02a4f70079b76b2c7b6bdbcdc92fdef34f4d0d0e26f35a1e32d62e2d46cd0e4fd6a7cd0e4b503344c9fad683e9a6d27ee40fb0cf94d295a1cdfdbab4fdfeec487eec485f9ff11d774c5c1fcef6a4bfe49a5a6afae7dedfdc3879fd3439113e54bdebcc57c681a1a1cc7a7ed4b7f7b8bf9d798af8d0343439677552d3f154f4d0d6b61ba7074fcedde1468931e7d973f3b7c7eaa53e2d0e59ca5e7af4de774794cfe76f8da5594df5c37881686870efa8025a9b98d55292e59d2e3597a774fae53644d0e16d6d6653749ad07d33ba343877c774792 else 0x7d72d6a3435a92fb2e5a75c7bed39e77bf9f4f07eebeafc067ddf2b70f3c93e38f3ca5e6fce1aa4b5cff8e553a7ae85e32b0fe5785e7345ef938d0d0e5ba959a87f7ee7b53e9793cc5a396f7c681a1a1cdf95e337be224d0d0e5ba959fb0553f95fc7c665ad07d34da1dd1cb169db66fc58a6ea6e826ea78e1ae077c76cdf1dde5fce1ea4b5cff88928a24d14e9eb514833f7dc815af8d0e3c9e7343d8e6b4392b5e56b41a1cdf952b516b438fd2b5fa24ad7af19bf7d77b98043df29b4012b5e927a77f3f26e926fce595959d6b3bafd765d9593ce06a4b5cff88536a14d12693f74d84c19e41de79d09496b8de806a1a50a291cd6be83becbd5ab449ddfbefec7be8bcefefbf9f2b7efbf9f2b55d0129a9dab4831012d0e7dbc102fa251407d0e68a943b7e924fea54558aff3ddddf9586f63b6d7bdf29ebb7760779eb590ade42fc87beeb7bdf22afaedec76e0e71b1a1c36785f49a95457ef78a3bc2885172865a8fb08d15a1b374dd79edef97f6a6e9ba1a5f49b955d61b923c11d86de7ade42e871bc59fb40c8190d2fa4d4a9b954070770390df36780f0cad642b790be21841cb52a6e55de144289b26e8197d26c6c6871fcf0579b6b0dcfbe7b7b52ade0f9e75cfe7f40f4bcce7c41cb590cde43779bad64201979f36363438dfdc612d4f72a79fd1603dccfc865de2d6288de289de6ebe5936363438de8e0a25fc3c) else (if i < 36 then 0xff9071f6bfac69b7f9b53dcb17f39f25f1cb68708dca89b76c68730604fcdb3f323ac27e6d41ed8d1f9463812e61c099b7dbdbd56b5df71a1cc61b43f21f90f289a6dfe6d4f7a52f946dea76fcdf1137c9baf59372f7f4e4076b269bdb96c6871bd537e7d5c109b7dbbac9b3f28971b3af4f3cdead8d12dc12d0e35ab2d92d4f65c7d4235a1ce8b1b7c310fcfadf9cf06fb43c1bf9cdc9bda1e05dbbfe37e73c85a9eda159b7ffd97f5e6b2a1e20e71979d6fee8349cbbddcbdfb1535e5dd3fa677bb573f86f6bbc3086579f36363438dfd36e7ff60c84dbf3de3ae94ffa7a43dccef7cb26c6c68737d13d06b065ef7c739b1b1a1cf23489b7eb5bc0ef03b93f334d26c71b30513f37f0f03fe4032b51cb8fb5ffa72fcb9a1c6f47a513f83583346c6871e0bca896c6871bd5c109b76f55f73f28973a0d0650df57e41f17f8376f2d8e3ea37a9073bcde8d4b432b634393cf78e9ad17d40dae74edf0fc58cf06fe73c1adcefda3f39e056e7fbe1829fce7843b0d41cf9bca5bfc6cee1d7816df951ffbcff5feb5ffefcdabbb9059f873b9b0bbc3887d79f363634390777106fe6f112dfdcd475215eade4a07d103df2e3e593636343814e7ffe4834dbbcdfff37093590cdea38de8821e94069782db3a84e8376fbbe715bd136b36421dd6f59ad6727cd1f9dd39b3ea453848fb7faddbdf79f6fe79d60fe8489799c88b847ce else (if i < 37 then 0x78b53e687211f3df243c77d2de965ed8d0e7e1266e62deab7fdaff9427e6defcb63439be89e94b70a363438ddda95b5a78289f9b64fccd2dcbb0fb634392dff6b45f51a1cde4a1d3b053b52f0288fa127526ff3794b7b32dfeeff9bcd5bdf7d7db06dfe7e93da3fe7d4a36ebc0adcaeddacb1dbf2f7ca712d3f236f660d985b51dca448ed85fe86e10ff45bfe50dc34fe1bf821a59fda2544ebcf5ac98e6a1b85f7d3da2544f47cb16b1b46f22c33423a0669dc97af052c25a37237f1f334b3e4a91a085b1a1cac446bd852e19a886ad8d10244366c6873f39b98e50854d6a887cb8d642b7a70ac2940cd5b1cd8b34b5fc29e433e5a1cf4b42443e1a1cc6423f10b9adf68704356bfcb5210c51b20cfccd28f2912d042bfc36428865122d0e6f55dcfb75c7fea586f11f757d437b996eb3c94b57d7e74eb635b601ba0e5e6beac7db039c3fd25efaf673c20dce1e6a0b79e24a3cd79e19a60fb76e006798efd65365be7fdc3db3f6ccd6f895b7ef6512fb7cb26c6c6873cf4b58893588935938e75e96a7fbad9199a81addc6e7890f6d67eedc24d9feb96e2973cf565b8a3bb4f0cb5bf6ede58c94c81c6e798fcb50038dc193974b50325fe6a089b7e1b7e1acfddad0e6ee6e6c680ebf9d2e4b98652f0a352cfc8364b707cfb74d4ca8d49ebd3e7eed424d0dc0ffe73f76a29e0d92d6fa42d12d400debcb47d16b61f61bd4fd else 0x530a2df3feb4aff5ce1f6e2ff16871b81bf3a5b1a1c6f21db9f4b634392de49b79dad0e37908634fadbd49718c92fae5bc9a6871b865bcaf996f2bed6b3f76b43c79b9b1a3f3a5ad573294b8dc73673524fcda077eddad4fe5e146a58d8c71fd3ebacb5a8d0b6cb53696a068f8dc5ec53ee68be4ab438a94eca5fa001b5ff314fa864fbc27a73da1c6e7cd4fba634b70a363439d7a5ac449b1a30dd32de49b73f7851a1cdf1b23dc5644ef5e6f4faf0a1ebdd78a76dfd14c81c033f9d2de4c37137b63438dc680beb384756e7d83a58d56c6f51c6cacfddad063d5bb63408196c913afa66540a2d0e59cb8bea9ba65dfafa1c7eab13f60e065a1c96873af4b63461ba65bc655bdb68ee0f3f50c6f0cdad8d7d6dc001941694c85c6f208df9b83df2026b2d6cb5376c686b3830ca5b240cb43ef7ec3ebe9314ef04d5bd46c96342bfa941a58a7d73ef05292de329fab02065cfd07629d6df63fbfbefefbefe79dbe87dc1cfdcb5dfdd2bfdfb1dfcfdf7345f257f53842b7cff8da8634afd55e7de6b40c7d7898d20536353e96f249a81a066fb3c7eb6c73f3a5ad571b8d1b8e7ea1f3f731dc71ac85e42aedfdcf6e5c63e1f9e06c035fad6dc87f46c46b7cff9228634ac696f55ad031f3b0e6162c7f6a7d075b814c65b079712df263468a7dfd20235be62865431a1b290efee7dbf3f95dcf8d2d4696779dc12dfee370365ffb))) else (if i < 41 then (if i < 39 then 0x14ac488ca44d65db7a7fa880858dd37a02dfd8a96f8ca80ea18ec7ec56b140da5bbad4b65a95be931eccbeb67ec30b7cff12e8b7431a0769f6d868be8b72c5ca052862aa3f49d6dbe4fca73529b57f0d4f826ffe6b69bdaebdef5ab7936fe2d78f3ecb71f7b89dbcdcdc0fba513dc1faebb95ca34beed4c5b90da586a7b83beed45fcc1fa4d92d7b4b5364d92d5f49a95372a289578142d4b56b215bc85f12d4d9364b509ad4a9b95140d8d0e37e5af39a769f957dbf6fe6e367b4d9365e68d460dc60511878146b1436f143f1364d909ad6433790c50363438dfd6beecae1053e6de497fb9b889f57ee50363438fa6fb190c84fcdac405e46d8d0e1b73c113071f54d90c2e3dbb0f421b444dcfbffb5951f710f352af38bbfb3a5a85f8ee5efd9236a7a5036343811a7412d2d4fbec89a90885281b1a1cfe4412d0e4cf284246a7be69281b1a1c7daebd096d4a3fb67484266c70a347f3bff67c7b4f0bd368a0b782ef6b5963f76a57227ee7dae63096e176a176a43e7bcf076c5b46c6c6871bfbd3a5a90940d8d0e35abe613f171ad778743bcfff62809c3496d9b1a1ce852896c68738d13f36a56d8d0e35058a39e119b59dd2deb5dde94b634393f76a276e77cfb56b45a3ea53384abfb16a2a585e7cd1bad45387e453cd051f3c70f3435210bad0e08a9ef4da9469940d8d0e2abd612d4aca06c6f20f294b8de641ef3ff else (if i < 40 then 0xebd387fe7bad8d0de88419725b27eede7be0fe794673140d0e1414ed3cdede474b72a6fdb5ecf6e28ab6344b7a0d68363439ebce96f41ad03db3639045bd53da39fe12deab5aae043ba74b5a07b61459c93da38b1cd69947f6ffb5fe5a9089e8d91e66d4b79f65b9e8496871af6ff03a9ead0e7d88b72833a147fe3ffeedbba47af61bf7f37bb6b6bec3e299c9bdf6da5ab5a8dea6cddeda704d6e7932f0338fb2fa7eaa526dcd9b6ae185ad34db6427e5e065bd171379f66d8a06d6f45ad14db04a8fb2a34ecdd6c4c40b5f8b56befd721dab5bff16871affd7a5ac449b1a1bd6c374cb788934567e6d6fb7a0d687377373634029f53b4b5abc6cfc839fe53c6c73a74fdff20e370796f351cca67c6c96b7dad068dd08ad69db885993ea724ef6d7c46b5a4d7f59532866d6dbd0916b48a348174f7edc4acb793ce1440ff7082fb7f355a5b543d5bfcd7e365afca758aed683717a6d1c39a5b5a142dfe6bf26d14fd53a7d7251aad682df9e7c9464db635178268de81440c513e6e7c14a5b7c555bfcd7e4da29d29d25a95be999fd39fb2fb4e144d9b9b67296a6467fdb813d761fbffcaf3b827346f20ffe5798e576ddd25f1b7585bf8d7c09a9b436a29d3d791fbf1ff8ff937906b7bc99e37f6ddc7dbefbfc6d7a4b8ff1fe92c3a4fc5bcc66fba2bafe79fb7296f50a353fe8667a1ef795a887346fe715a2eb0cfedf0cf3 else 0xff7bac33f6e2039ab7ac51a0de87dad0416e78194929f68a105b9e03526a1254e6bf491623f65a8bdb829bc84bf5dd6f43e7fbf30f9aa7b281a1c54d2e217a062a0d1d65c039bd4133c6588966e79c38f70fcf871e6e0fcb09bd4c453caa0d0dc3f97fcca324b0d52f66b48a34950ed82a09eddf8b701fddb1a24e7bec29b99363470caa0d051f678f77b5a4de92a1fa31d867865cfc93c36dc4c115ecd6937a451a4512a7d128d2ebd273c50385121ff4769466a94658b72d7903f8dded395f65b821e0528855bffbb3f154f0d8d0f02944afcf8617ca79ede16ffaa6837a16e9eaa6cb71135a4de9029fdebed1c2d47d861aebc2acaa0d8d1c1c0e56ac51654b3d9a95144a95254fefb3bc9cf27f140d8e2a7afbbc89b83ca20f6e6013e7b37a451a4a8140d8d0e2ef1d71df31c99df6ca4cbd5bd428d4c9b7f070265f4db9e4aa406f0338fb3d1f849abc24cbe6dc940fa72a9b3fd6ff0932de9be9c9445af0338fb299c99678224a07096b2f272a7ae061cac61bf8a35e65502ea95d3c36f046265539bfcd7e7fc9e859ef95495f6f5f289f02573de26bf594aa65e9464acb435ff074b58890259548cca341ad0dd26a2ed5f6dbd35491f9f9fc87c5ce126a4c94653140a92c6e58d7ed9c3c7e5495eef0beabe5e363438a93c629c13c9954e6f49ad26f4a2e2a467ba174a3faa49da9db470932a9c51f9bfcd7e7fc74a5)) else (if i < 42 then 0x7a49ac6b28d554c866c701f4e0b64c947e6ff35f9ff265127d5354b7aa512b6f41527c99ebf389bc2a472454f7bbe5bd50bd9c16ad41ed4f839496f54a23328d068e0864caa7147e6ff35f92a893453aaad25ead58a2ca96e0d472aa735728baa5caa8d64294642aa642b1e27ef9b5ff63bfb7f2b7ddfdec5e76de4194641bed24f38a8140d0e766a8e9f77d16e5251294a55341bd02c552c503638c72c25747d26e54512afa4d76b3e1d8934be51df6179549ef17f2c7be6492c6e7b9c9e44bdd673d9bd228d2fb7f249537e9ab2af7ea5be8ee4d7814a2152895b521dd7814a215dcb4f2128fa492128b924afac0b39e072aa2f2aa940d8d0e14796fcbf9b1db4c7fdd28375e0595e4a06c6870a3ebfdfe9611357a9fb7895f55a1ce328fe498b9bc0c50363438f05be9e00a296f11279814049a6a9a6e141e42c27ad5c74224fefaa503849129573c112492b6c71b225947f7d5281c7b7d4427c0961fe326e10fb924f423dfb794aa7ec30eb3c3ede4cbcf89068703d46fe927dcfa7c09045240a06c6871e4dc44897979837b6f3624ff9427f6f3554957c5e6ad8d0e37a249a383a493fcb794e48141249a848140e127f54fee141ddfe7c493641f555eebed64c926477ede52dcd493d9205038dfd28fa49f73e9f1fd940d0e3c9bac2552336e03fc903f9ffe0e954ffd7c9242d849fd53fb7fdc6c829e24c926c83e8de9 else (if i < 43 then 0x127b28f6d7b240a0714d27e5ae32e63bed95557a946a7f76f6a58be9b73c928d5241c243a4422bcf5f4ed412cb79fce14169ec149469be9aadbbc920579c60e9248a1c6c242d2395251a2ab692894140e12056da83d24e28fcdfe7fcaaa756d3b2f249c51f9bfcff9694ef51bdbd528d0b509a49c51f1bf8ff0994ea2c5093d7d26fed93d52bd6e797d728f4a9ae49bdcf7d73941caa6baa6f256f2c72c51283d4a06c6870249fa045fcf279d249a3b9ede0554dc5aa250503634387c9e2ff7cc23d924f12bf927f4a090733947f24d3241b1a1c782db090ef88e49294a94fd6a902b73e4af649ec90541c00d1bfa95f7148d2493c24fea8363438075e4d9a592f2f3079b257f6cac7f05a49ed53da504836022849f78a66906a0d5286c72c844d24c5c1acde6c712a0b8a6a9fc90715030e01f18f26f31df6cab0bd4d52d7cff66e5a4e17d3543a3c8952f3d6c517bb9767b2652b8a3f0017fc9ad65bd52895924ad2a5694120493ce3c58b2ee93ab157db02d52a46952c6e58d7e6ca66ecdcbcaca52b5f9468a876992d69aa1fb2b547600d4249611d153d7d279f1954f41453bd73bd3eba74a8dd54de4e94acd1380a2a83634384aaa796fcb5e5fcecf5a553453b470fb718bcb1a13bd920d8d0e2eaa9f5bfad7d7fb4fd2a9294e94927b54f648363437f52154fa49f53bed9d2a99089d908e373b6a7786129d906492154 else (0x90b6147f54fe49ffe86995494924a53a52a9ed38241a093da57bcfa553210932113b21153f920d0d4cde43249908a9fd779fe97f057819c67c99cc77dd657ab5a8dea2a6a27be195754ee2ea2a7e6ff35f94abe2909dd153e37f1af8ff14bcc6928f4a9e92bd277a581384a150281b1a1cfa4dbdf251e893d240b0270941205038b4a57924f251e5bf2d797f3f464a2524929481604e0906c6fdaa7b24f695ed23db8d88f2ff00b835c75cabca3c91df465ea516581384a0902812248952424922a491b9238dfafa4c9596bd37e920581384a090541b1a123cac794d493caa790fadf96bccb5a2902c09c250483628710f2e72df11733cc72474b56581384a090541a232bd11130581384a090540a06841fa5fbbd1bf451e953d29aac84134481604395f92f8db92792b93b92393398e <<< 1664)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x501b26ad120f0aab0c0ba908aaa8070304a6a50ea7a4a34ba25b57a14ca04d519f9eac9d27561d9b9c9a5855291e98974f2b95231f539493969299911c4e8f248e5c2025282a218b8c8a8d899088525486225985845a835d87828117, 0x203010484858305068281, 0x3000a0b09890888078704868a850506028384828101, 0x130e0d0c8d8c0b8b0a8a890908880787068685058404018303028281, 0x20103850484830582060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  (if i < 51 then (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0xd5feaf80d00750126d05d48317207858047da130a0565fb0b2f385c83082bbce153854e1650dd3dff628a43a571d7bcebd569fb1406d3287063643607e9d34d22057d1c11bfbafafde25a676ca809e41edf2a7708a6588a3f4e88af9162e22fe0c55b1de68a1d0643ed646bccac758e48ed23689d48e60e788e96dc8a478a7b4bdc19bbc8fb36a032c20c1885578a1fb1479dc5b7a26a70222f7b65651bcc92fbcfed96ae57576fa1c4aec7901da8e5bd234a555894a1d1158fd524d3d8f44ac791e95e893661eb169d4b64753d8ca2663d5cb1e5d47eaf0a04066aae55f44d6452be60f72ea64cb581489d67e34ca065926913e8f1fae5a78f57432b532a895444a5950f151ad4ba5763857edcaa0a7f1cabf4aa32b4b429755f5c6969d2feaa53d8f342975169d1a54b2a8cf7c542b56c99483ad1ec6cf6a59abd5cb7abe6033ee5105a5debeff1532aefd2b0934a46891a9e45ff8acd32f4b4c5a35fb1e0f531f2205075a9cd7b6f55cc87beadb15c7984d7d5f7bd139219628cc0fa3629041a1da7ffad7dee86d6a6d51b346bd3c546eb35ae4aa3436e29eadad375d6dd3c571a0d15142609b63ab592a0bd919ac5ca2fa1f7a14487d5b57fe0cdf43aab11685222b73bd435f7c874a2281ae9b49ef97d1b3943748a20ac06a1208586fbe6c3a42598d7fd4152ec7507b97690566ad37d519e8bf2f0dbde8d4d30b59487a else (if i < 2 then 0xa3e815acb75de1998cc1065b50bb6ebe91192f51d65a88428ddcb836bc81c93d95d69f30e9f086dd58ddb7836a1efa09612db6f62b7fa852c85b4b11087a128eb0e9f0b60ac3423aa84a96a42c0577a1080b450b7a149aa62b37a72d3af6aa94b654158c85212fc18396aa84fc1d15495b6fe88b5d6f28c842b37862cf5a0a1aa2baab98284e506b20f0229092be8e05775f5f02f4fd77f6da280660aedf2a65886be887790f2e221e08d5b1de68a1d04822d644fccac758e41ed22948ae5de22c5b7220bd818834d1da26e5ad066af11af628f3b8b6f1bd073bdb2b23be478913bcfed96af3abdfd0ae3c12ed1f2de81a20a1d52e940734a7f54854f63d10f1e40a57a24842994ea253d8ca22ce3d5e14465b5572afa23b0695f72ea64c451e9121168b590a9f49c79814ae535f7b96ddf65b6a0e0a43e912a8d814b283e3aff1c2bf6e562972abd574a630da69ba6fae34b2e9d4c4d6faffdead71e65d1954b298c07c506b4ec8b482d8d9ed3f337ab96f50c8ecfb94186577afbfc52cabbf4a8a15291320fa7910fe2a54cbd29a651a1d8f0428af909282ccce685b7a6e60bdf55131c7925afabef7a2721a2c475811468d204a6f69ffeb5f7ba1a7a9a746951a14f11eba956ab2a8c31b86fab4f4dd59a94f1554d688f05b031a3d5a915057c1ed620516033bd06a0bead3bff50925befa0e3458b2d5ef555f7c194a21ac else 0x974d94f7cbe8d90863a43429476a0b4a7df345d230c66bfe8da7a15dcbb4a031d65bea1ef44397ab7bc3e9a6c34214f7d04b3d6b3bc4327307d88d480d4afa44613d436628ea7f72e56bc86095acb1565f30e9f454b585db795aa73e871256a37a637fab0569ad852de8d202c3a7c452161a93d551141529623d120959c87bd0a46515476f56acbaf686b490a584a0212fc19759a85bf080e5096a3f86ad05aea7a92aedeb2c05350c4214155710644e507abd08e84ffd843f09f857e12deb2ba10d399357a0fd08ffb5df847c27f086f595dac1d139422cecfc76427c7dfc2be17f8537ae84212abd8d9023284d9d90aabd0be867fd85bf0cf86fe18de1084a1485b8e64e509b3efe15f0bfc29bc210969d7204e50aefe17f0cfc2dbc250a7dd12ad56ae0155ffef5b484ab75709efe15f0bfc29bc25aec814aef5b7e00d5fefe17f0cfc2dbd6cf550a788369cc1e5e5e5d21659d38e172c2cf60bdead68640d21ab3ebdf2fd3590c7d06c0ea83fd0874442d0eee5d0303e9f1240edbc1afa13beff559427a26b503e9f145a81ea175559417a201af4382dffb590a50143435f867c3bf590e5090d6f0a4310f42dc02d139864bc72f4c2df41b03aa0ff421d11e5d0483e9f13dbc1afa14beff5437a281f4f8a87a87d5509e8806bd0e417fec2d405110d7e19f0efc3943435bc310f42dac3204dbbf113dfc37e1df86b78633)) else (if i < 4 then 0x216e21813686a7de81443bde81807de00c042c8dbbe51867550d43de88f44bfec310d43d417e1bf0efc35bc3d40431cf02690d4650eabd10e88ffd8621aa03f0df877e1ade1e863486c09b439357a21d11ffb407e23f12fd05bc3d4077d1347dc10c046c8e985d3d6ba7d6dd02ba6ddf28f4fd094a07779ee0197589a71fc368eddf5ef3d91abdf7fe39757beffee50390790baf40505427e290550bbe2d717fe50391b901456f942e445094367313979747e8529cb0aef74a053d8aa70da3aff1a7b9fefaf2fbfffeffbff943e44e43511be513911de2a136d38e585d1028874b1858ee45630b0cbc772282d6f05d2fcc5e04d8d0102a875bf1c89bf1a242ed7edc0ac61136d28dc17640a5e814cf226fdb813ee8940a21d31d91bd029b7026da43140a4dba04d3a063a04865a730d97974d1974c82d41511f223a6c892cda289c45cabc2df85853ea82f467e3491d5519e8df473fed054952df8d7c73f415214b6f465294955ee30825a7e85e0cd435e86fa39cba0ea553e3db7921f43f7dfea9cf47d2a9f404a53baaa6bd1b487a3298ffda5a9ea43f19f8e7e92a7296de8ca5290d62e89b4653cb56efe35f1bfd214a6f4966519ac5c271a348cdba055e5a7f11ab2386e0f86c8f690a4bf1af8dfe90a537a4b9e04aba6af467a35ff692fc6be37fa537a4292e23302701a4f7f1bf8e7e96de94dba04f7f1bf8e7e96de94 else (if i < 5 then 0xef1b44e3bb9d8d5b1d919bf6e8138eee738538d1a694c1be239647dd3ee9c3646dd03a3a96c1ef8fdd03e83297c9fc96a737ca6726bbc7426c65e14a3512e9ddc7b965b03937a0f5b4a352dd91bf3c09b3c392eb7d744d9a35afdb813ee89b6946b25d31d91bf68e409c29486671d025194c711fd36a06f746fd032a0f82178fdd1573d80ca87c5113e5152af72cb61f55612c3588f519834ea3b05ffb4f582b0961ac458cfd03e8ffb056337b05612c458aa7bc50027c10a73d80cd0e5d1da8b2e8d11aac2588f517a8dff6c251d62bf46fa3fec158cdec1584b1162be50a64e6872d12b57a8bd46ffb6128eb15f8c7d0ff6137b114777d13e1cf2d129dd22a89f018e28690e6ab09e87f517fed1d612c47e87f45fd88de8e872c2700f813e23157a87d45ffb623f45fa37ec56f47584b11e3b513e3abd18ea1ffdb09fa1fd17f6237a3ac277c27dd1ee547df860c4f1a68edd91f3b83fbcbbf0a26fad0f4f24545bc9d4cd1a5b016275941f1f2a2dc0d28ac367ca3c057b94b3a70d5ba90c57b62ac0588b1dfa47d27f4eb315622c86f62ac058ea77714509e48c84eb66912d8bd6a34b53bcd3e69aac57a92c7a75298effdb1d64bf4afa5fec758ab29bd8eb2164be6c94ed59a34babd48ea4ffdb15643f49fa57ec96f62ac7590ca761668d2e9dfbd7abd488937f52ae9743be98a7a2ee58bccaebd8ab25fa544b62f32fb else 0xe9974dfe599ccb6f962f321652c558eb25f344a760e68d2f9519d357a90c5af5258affdb15643f49fa57ec5592dec558eb21c68f3993b75fefe8df48fd8edec569d322377f48fa4fec86f63b39e5f9dd87cd3a7e520253ad9a4cbd2949ee94b4b531aaca7a39d1dffb642c9594a63f1dfa5fe9da994dec8592a5a9885f6308389da731d97976765253b0aaf52932bd4b4c7fed31653f4bfa67e9d8298b2dbd31642c9594e144a76aabd1dea4ffdb21fa4fd2bf64b7a62c8653b0b11d44a253349979767b52a5f6c8592fd2be97f872ca6f642c970c0944b77f49fa57ec96f643c722513073cbefe93f4afd92dec8669c089289a734a9797dfd2fe99f875596dec9594ef0f09e54275ada6c6167b9158c298949d44ed57e781367de5df85137cdfb7026da666795129d6cf2f2d89da7ca41cfb0fd29d46153c52e8f0a7d262cb19fd3d63acb6f615994b0bb8c253addfc1fe8ffa7d98cdeb3e6880e9d83dfd1fe99fa7e0b2dbd8cd747986381be89eebb26ff3094eb30ad823cb616aed856633f47fa67e9f463d996dec643fa9a253b058583dfd1fe99fa7e963e0b2dbd8cefa27bcf326fae111d3b4b0b4f8a677f4dfa77e9f563d59adec2c165acc77a404b0ade3b185630a673c09616fc2960b7ce14f8efdb812c0ab2ab6e812c2db29d663bbd074ab440a27518540ea7686b0db8a06a92cab461510fb88704ab64eadb96a7))) else (if i < 9 then (if i < 7 then 0x7616df88a2255d4816f74dfb702b1a44aba902c174bd0fb6e04fba255d57a4f6da3cc31c0f30af03ce648653dd216fbd3243281749f30956c8166157b48519bd02cc2adb4561889575206abd03540d570aff744aba90355e17d8c255b275afb689bf0a253b4df29f5db4570956c8164eb30ad7b0ad85129da6f0def344aba985a43ab7eda2509f70956c81661583addde816615ada3cd12aea0ed37863b6890aa225132932154944a6381215644b4aaa029cb09603b00d3a8178066b3f5f3dca8c3b7d1be8b21a14f887561fa08e36413f7dbc53415f7282febeff1192aefd23548e97940fe2834cbd2124f63c80f9112888936de9182a98e0752f1e0aa57d5f0553de89c930b1b1028c0a7c4595d215d5f7ba1954f7c154dbc88e324fa415d3f141a3f69bebc2ad3a55d3fd595a6ea0cda78a7301a28314599d5a695052c9ed680514d9dde93fd42accabff52a0553df4b318aacfef5f7ccea514fd3487be5f46ce748ca3350b8553df331d29b5ff53c2a88ddcbb4a8223ea9ef45797dd01129a614a02cf7d08a1ad1778a69a8542a8cdafa50ea905518eb3144ee5dc920a43399f489a15c9fcd1a7a4065acd7b68b7fa852ca5a8a7bd400aa33e9f4b0aa33d4feaa14b4d672cc7a9884a1bd1361ac76f0caf614b05465a2b29427e1a1cb41f87a62cd7f0a52569288a7a1cde1ab014850165a18ee0bd39436c8740fa444afa else (if i < 8 then 0x3827dd7d7c14d3f5dfdb68a02b90fb7ca99622efa233e468b88ef88156c779a28744140d3650bccac758e6076944a523073c52cb6e444cb09b069a3b63e486e989d578a7fb1479dc5b7a868a3ded95952f2a64c7ef3fb65abceaf7f4918f213b550b7aae8acc3bb42b41474b53aa57a7b1e8b18f27d6bd1250168d7ab34f6328b538f578516c373eb957d171ad5afb975326caccac5d6554377b06bf5ec79ab5ae535f7b96ddf65b6ab643532b17e8dab5b2ade3aff1c2bf6e562c0955eaba582d869a6ec2f5c692057ac16937d7fef56ba9902adfad960b55f156ad8799558978d9ed89885d5cb7b173319f7289adfef5f7f8b00abbf4b19835a508932be477f8b1e997a64346a45ec7901653e444a2590788bbf7b0b359efac968b8f339afabef7a2724f2c5498817235e08b4bb4fff5afbdd048cf245c8f722dfc54eec7ad952a8d19b8bfa9232eecb24dfc594d268a9a230548dd5b1ca833326358e9466a377a17603ea48c3fea41683efa2891a919c4aef50c7df235e88bb79d36fbdf2fa36ea8ce91743598d428cf7df119d29adb6bfea835143ee5da555b8901f54c7a3bcbc335de997d36c280b51f422444974de3b9a6c546cb52a9275fa596bbd5820acc5a9dcb832fc934832f2da481cd8bfd69a0b5fb6f065da6fa51672496f68b7fab592424d5a0f53d3d6c5fe80cd5b0b3baab1d602cf5b2f5050921a994e89b else 0x2d652cc6f0cb9035f6c348ea1ad753d427e1a1c90944a7c3d2560a497f4848a9316a2ce439bc356aad251940580863886840ec03f6511aa1cf44fa29ff686fc53e2bfa23787280a1286d21ee82357a27d14ffb437e29f15fd11bd094370db2f3d5898414e58d9456cecfc7645fc7dfc67e35fa4b7a228ca4219d8ca0ae1d945ecec8cd5e8d7477fed31f8efd03f4f6f4652149531c6e9c3b28bd919efe35f1dfd31bd19497017b654f79871de32a7a9ce8359477bfa07d07f6037a629efb841d0caa1570408bfde85a53d42eae5100337a16fc0362f7f41fa17ec16f42cf0c580c0dea0c42fa25d23f963f30dbe581cc178a169c11367d95228ebd034a5ef4ca06e4db019ec0535ee4e979e5efd9ac74dcf761d363acd7d27c50a947d29754da1dcba2a3469155a54f4ad7dfeac759ab55eab3469f5768ad5eaac35a8f5499ef541a6ffdb1d66ad25acb3dfa87d4ff63ad05aab49bd86b35672d159ee08889dc91f7274cd3f49f142a51f4a5d53e5d151a34faaede67be95afbfd5aaf559a34fabb456af5566ad47aa4cf7aa0d37feda4b5967bf50fa9fed05aab49bd8eb35672d159ed0c09cfb7646756fa376dc295dc9161abde7edc9d2334f672cec740a1ba056a013828d919687754bb682d17ea5f53fda0b49bda2c52abd538a815f01d55bab50efd4f05d5796af5ed47eaa0f82fab5d63f96bf355be5a6b5b9a4b518a7)) else (if i < 10 then 0x9757aa91542be03aad757a1dfa9e0bab12d6ebdaafd581f05f57bacff2d8e6b37cb516bf34d6ab8aa409c156c8f6d47eabf56fdaaded4671ddcfbffeab6356c7646f9c36474da8fb5509cfa9562cd5c3d2c341fdaab5dbdacc51caadd578b1f59bad7f2d5e6cf3556c37cb5b9aee1895f6354b3faba22b67d9ab877f58facfed86f6b2d777aba26c6ad5eee78eee7868137edd02665ace799bb6033ab7636f5709cfb2d9f46a53bbec6161978ee451632da94beba272d9f6bf7604dfb7027dd1396cfb352d8ec8dfb7025a749c74099ddf9732cf5aceec69dca88ce15ee018429a395f8ea1432f38610f2aba7357c15dc68dcb32f3cbb3c659eec38ad16ea776cd57859efe4d5a5adde96db0fab616d3d5bfae36baab596cbd5deaf7fdb616dadd7eb9f5efdb0b696eb7b596cadc5b6b07b8ab845adcb7f4fd2e45da97bd2ff581cba305bd4fb0b6f371f4c3beff5213d61b7a9f62379217556d2417abedc7aba407fedbe90d6e3f5dfb03f6ea425bededa5b6b796e34289cf9a6b4d69bc56d1382e6dcbb2f3de71dcbd33d5b8f577ebf55b6b75eb03ac1ffb6f2407ebff60fedc480dedb5bab7d6f3860335f7813b93bee5c91fdecd5b6d0c89cf42cf69376ea1bb61b3d0a8604e7dbb233aa77275869dcb92335d6614e14b5bab5e09c17d38d1a58157969fc5836470d916f776df480fd7fec1fdbe901bdbcc5f60daaf5811 else (if i < 11 then 0x8215f01d615d8743bf53c17589242ebc82fd840f82fb0eec5fe489c426f920243e6fa4177604e3459d5eb03ac1ffb203f60fd85f905bdbe901c702706027bfb07ec2fc82de4077b05138eee76356c76466fdba04e3bb9ce14e34699019dcc14670c21c585647d5bb4c3647dd38681ed869dcc48d9d5855d629058c6fb1eec8fb26483c47e20a466f920710f889c404869158c1c1889c68213bb6471a1bb420d3b9feec2fb0f965923883d7ceefb2c2dd979ef38cb752133b9871b3ab731519c2babdee01432f386106b752afa7518d876e63fdbacf8b21b0f1594e1979efb75b9936d6b9123aa915232d87ac9eb2bfedb0925fb2becbfc8a91d25379196c248492b53bcc22cee637c3bd7ac7fb22a915eb27acaffb23a497ec8fb2bf232496f22a4848efba2488ff7911a164911222446488911223ee13a9dcc64610fef22b18dd63c647d937657f249e2437c91b88eeec09efec7fb23f23b7919a144eec6ddb019e66ec6ceac2a9d4e1d3bb1b6ec8eea3063871c6ce19c37e813e69f7a056c8d3a8c9c3b9328b2f53e740cba185d65d9666a7cb352c1ea59c96a772961ab729133bb2524b498935fb2fecefc9092525a4c49ade4b494f16484ea32b4b2f4b32af59dd67ffd929273f67fda1f9252524b49ede4d49cc6555eb2e3302be03a1776750efd4f05d67c937af0a7e160f82fb3aed0fe49fc4d6f925a4ee25214e3479 else 0xcc9d3efe17f65fe4a6f0a69dac9efe17f65fe4a6f0a67cd3a7e42c275197c99858e59229b99d2f3cbd2cf21a436af5a04da75a24d7fec96935272507eccfb3ff2524d49cde4d49e92da59732776590defec4fb33f25b790dc58889caccdace97d92d26bf677d9ff92d2737935c30278e04d166764b7eccfb3bf26b792df3b51347dfd99f677e4d6f25b324877d3630bb9fb32c614e5df3a9c3b2e491da7ca44b7db274ea77333e1c47a78b39a7d46dbedd91853e95196931fc2926ad36f25a4d48fdc53027539aa6cd703bfb33ecdfc98ded35b692d8a9b973cd74f59919bf675d9ffc93b89adf24be263e689cd99896f7f66fd9df935bc96e751318cceb3633becfbb43f927f139be499c4d6ba3cc31c0dda6cf984ea48f6c19b2e9a7b23d898fd9bf677e15626b793167f536491eddfd43ecdfc2ac4c6f67b247ddd508cdfb3aecffe42b713b82b7135be59fc4c69a16a5746fa2753dd20e13a923db0504853e99bd91ec4c7ecdfb3bf0aa33d26b7931ce89c142fa43db3dfa87d9bf931bd9eb77ab8450dccde47d33833a078fbfb3fed0fc2aa4f6f2624d49ce744f7f66fd9df935bc98877710f44f7f66fd9df935bc9892da164e7bfcd5e7bfb118376fcb06edd3f3dfe6ae333c7b64b2b777fdff07af6478ee0f8ec8e1b83929be75342923da56677636156ea3386397c71b0863a06da29d37783e960d1a946b508f4245)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x3b6537b7db129c356a70bde14b06cd4a35abdeed373d36f6b57ca584b06cd4b11ebee9cf2dbaded4b56c044b075353535ad7b535465b5b4dfee8960ea6a6abdbfd18041a375ae12c1b352c47b5f17983a6fe34491f4decaedb992155db44fb84b06cd4b35ac47b122ddded4b4b0d6d50874ee6777cc0b60ad45ac91d59dd44b396e3843cecf6fa67703fa758f3a0111c7748dba6f2db52338a5a70ecfb6a7d36853bd56358f0aea0169cfb0e9b2b73a8bb6b0a81ae8a589883d4b0b7ba35ec9d8a31d5b5b17e5e563d1d3db702c322163ab5ac9f4f6edc2888fbc2a19dbf0b5df4f50c2a7a9e22769b71222487d3349158cea99fe9a1d68922a4eee5d1a44fa7da650edbc4d7d35090df7fa911242537ad46e5089427d3ed56e5089427a53eaadc488949eb409af59c517fedb8911242504a8935fb3bed1fdb8911272534a0de4849893d26bbba68f4aed4c9f7da59b5ff59dcbb4b3fd7ad0e5f793e9a64e7d33e342a68fa6975a64c4a1dcba334a34fb50a5db789efa6adf7fa951eb54a34fb58a2953aa93529bd6713deb4098ffd9212925549efd93f66fe504a8931bdb893926a4875f610c68a746ae8c6ec2084ebba74fd09c5da993e99bd6772e8cf2653ed0dbcdc7d346fbfd4a0f5a24ca7da44c4a1d549ef59adc7aba4e7fec9a9456e3f5dfb3bf2425049ade849316e35e34f7f13faefedc6f4271db69efe27f5dfdb else (if i < 14 then 0x8de84cfb13b9bdbbf9a3dafebdf277bffffe50b909be50b909f62613e977f6e37a53bd74a6c6955eedb634a99bf6e74cb71deba1362842a58c2c7716b18538ee2d2854bfdca69e42b63b177cf732dc7589e9cabb4f6fc8cd929cbcba3d2cda99defb4b3ebfeb43976968faf5a5cbef28d34db8921283e9a31a5534fd353ad527252ee5d19e53a7dac54edbc517d35efbfd4acf5aedca14e9f6c3728534add55b892127a557ad028bd69139ffb6e24849a9512ba517ecefb3ff6e2524ac939bc9894127a4d7dae84dacdb174b3a2fe4c49ade456dc2afb0861b1dbe53ddb9d37ef84d8bdb94efdca6dd8b6e5afceec174275b1bb31c69b536819c34c8afa66c6754cff4d0eb479746913e9f69ede26be9a97dfea454a6f5a84fa7daa4f4a7d5598949eb409af59c517fec8a9412a24d7ec6fb3bf2725349adecc49893d22b8a6a275b1bebd82b59a9aa4c7aceeb3ffec8a939fb3fed0fc9ede4d49cdbb393b99c1bb69aa935eb3bacfffb273f67fda1f93dbc9a939d6ceba258d7eb67a26dde83efed0fb47f283793d6676366bcc9abd6875a3ff6507ed1fb4bf28b793d2824d6685135e818f3312739d93af60998ebdd13db3e64ebd82d7ba272cc9d7b05af7442775ba26f85764eea9994af67bdee4dad9f60bdeb16feeb2bd016736816eb2dfb7f1a3168e9f6d24d2d3d42f2975ad3fee8b69cfa8b53dd186c060d5976eec2 else 0x52eaa534a8f5add6bffd945292534a8959fb4fed4fca294dbca8955293ada4134b4f6e8656a6eaaaf5abd6b7fd94929a557ed3fb53f29b7951293ee89fefa5a689b5a9eda6af5abd6b7fd955fb5bed7fcacde544aadad5b41c9ad40df09a7b7428fbd4eba268f3d91bed6bd03dd1af600a3d5b634ce1b01f6ce0da97bb4db5b68e52e52c29eb73b2ca5b7edcfb77f2c2594b8de5b75b64272eaf5b9d6effd971fb77edefcbade5b4b8b79dd993dfd7fedcfcb6dede4a1d8c22fd5eb73addffb2e3f6efdbdf975bcb6971d6dc44e5d5eb77adeffb2ebf6f7dbff979bcb8975b5ba89d7bedf159abd6f75bfff65e7edffb83f2fb79752f25be2b38b7113837a5f65d7edefb7ff2f37975d6de813dfdbff707e5f6f2f36b7e04e7bfafc777f707dc3f981bcbe977a9c02a334b7b6a75e5e3b23dff4ec8f7f7058c2cf722c72f534c2f9d4d3d865e997df6e0d34f6d9470e5716e7187a725b4165fcc298dbcc4ee84d2dad6b8a81dfdc7f727e636f2ca614c4a538593dfdb5f717e616f2cb5ef9293dfdb5f717e616f2cbbe89ce14eec35d93795fab846d66e2ddfdc7f727e636f30a626da273edd577f717dc7f989bcc2ef7104ea6c6157b238ec8cdf37cf73a9a7b2e9e930b6ecf4eeaadd035ec053d6e81b68d7976e81bdc5a75b8fe5e5d8a35ef08142857a17e9625dd89614cee7204e5edc0a789fc50a15e97b2589457a5fee)) else (if i < 16 then 0x89cbbd93dae13257a17e9792dae892bd2f895798fb184ebf285af8cc2febbf6d05fad6d009cae4d70b14142c57b5e57b6ba26fdb46ec0f709f709cb2bd8bf6eef2bdb3a275e9b7d39937cc72d3c4ee2f2524b74ee672b4e4a2961ab43e4ac9412ba616d695024aace145ad64ee861faf1b5e8387e7f5ea1af41cf96b6bc6a7b0fdf2a14e1faf1ac7e7d429a10cfb7429eb1f87d8f9cdaff5e83b703c5b13a8d9c7b5ec9d8a396816b739116d536d25da58c2e59d8b7b6bceb70ab96bdc2a6fb0df45b95ea584b6979eb7fee62f7552ebd73f5d1ff6584b699533bf737dd1f9612da5e4cede5d4cc995dcd9d3c5bdf0a75e35b7e9fa6fc7354e7f4e8eba79747519e9f75ede32be9d97dfea6b7aec33d3eed33a6beaa5d4d4f5d0657ae634bff6684d8995fb9bee9fccc9ad34379752f2674caeb83669ee5382d27fbdb2ebee30c28ae8c746f745775b0529c61bd68271eb6fb0de85cb14bbdc6537d774df3c7fb996cbad6b4d96f63d8f61a85adff9d3a65d4bcfa73473d4e8f4e9eba8bd4e5d1d668a7dd9b78ccfa76df7fa975363d769a29f771a13675535bd74999eb9cd4ffd9752f2694da999fb9feeafcba97933a6c4d2de654d0999b60834f72825fdfc771cadbc13a5bf6ee03d979fb7fee6fccade5e493468bbd48a71655db796c5927a6fdb9d38eedb2d177a904e3c5da586542e58a49e8cabe6fae536ec5976d7cf else (if i < 17 then 0x7338f4e3d4292ead178f4e9fa528dea9bfe9cdd73f2e8e832d7ee9dbc5d7d3aafbfd4d2f5d465afdd6654d3d54d0f5cc5d7ade33bff6664d4975fb7bee7fcbc9a53337b4532a5d715209b7caaeb6f46aa5d7adfeb9bfeccafdcdf73fe666f2ea5e4cadbb1d2557737c0ab4aa5e7adfeb9bfeccafdcdf73fe666f2f2654aad6df09b5cdf742dde59d7bfb67c7bfb9fee8fcca99dbccceb94b6b555eb9bae7ffb333f73fdd1f99dbcca999ddab4f7f737dcff999bccab47b19345998e62aad14bc9552abc5ce136ba3eed85cdd218681ef40f533bd747dd554d0f5d7d767fd9a535bf757dd9f99d35b79a13526970a275ba237bd00cefaf5d3f755533b9d5d75f5d9ff6694d6fdd5f767e684d6de6773a8d49a5d6e8baa47493a9b9d4cdceb02752a9a5353d7575d7ff66a7eebfbb3f35b79a53524e6b752263aec7f7f767ddbf9b1bcd6ebb249b4abd6775d9ff66b7eecfbb7f363793535b86ce4ebc6efecefbb3f35b7935b771c8ceefeecfbb7f36379ad9f744ed76590b7643fbcd69a7abb2dcc9dd677f767ddbf9b1bcd6ebd327bfbb3eedfcd8de6b666d765f3236ef3f6ddc024d6dbbb76fdea099c340f7a01a5b776eaf1b7685af744c28cdd85af60ada566dd90dd66fd82b760b0fdd66eb30ff7a072d82b7643759af60ada6dd90c3f5ec172d635ec161faf60add90a164ebd82b7642b76e9c5ddb94b8bbec06a79516e else 0x81a5e16756fe52c356e34eed07af1ecde9c1fbc7ef2fcda9bd38b79c1d6ee096d5aaf5e1d78ffd9c1fbc7ef2fce2de6f4e0b499b54c271e9abd7875e3ff6707ef1fbcbf38b79bd383ae89abd7875e3ff6707ef1fbcbf38b79bd383aec930d6af5e1d78ffd9c1fbc7ef2fce2de6f4e0eedcb23c3bfbc7ef2fce2de704dbd8bb913b5e323bfbcbef3fce4de716dc092a3dfdabf797e716f2a338b576a75e5e2f2b23dfff79c9538e3d7cd0e9d33931abb5e499e3b01aefc36166ef3daf481edebe4e3dea6ce8f2db46eab7e819c2ef62153af73a31f1f7cddf5fc9d38f3c744f0df273e2150edc724ea9dddec3d36bcfd9e1e72e3650e94eefb12b75699dcf309b33652dcbbd1d8317c7a6ba71eb339762f3dae93650e94bed7b04e3c74a5e73eae13666cb5e49a6da27dc26c526cb1d29ddfba89365af9c595b6c8daf7331dd666171e69326c484c53b758e347bd9ee3462f4d3ef50b7333f38a715a4e7dba15d1af1add00ab6b1fba066d466eae8cfb8f963b9681ba16df9f6bc6b6fdd0b71b9681b71ab53467d6e31639a94f7a06fa37428bca63d751f1b9f3fc3e1cbc1f5cb6eedcbbde115e9630b8befe14eedcbb0c2b738bacd7c79eaa784f29e9eb78f14ebf0f0fe78af6784f49edfbf0f14fbf4f0fe774f09e53e379e13d25d4f6eb6f69f17c71d438ea186fca066fbcb58ababd4eef5f9f7ed53d3d7f75ffff67c4fcf))) else (if i < 21 then (if i < 19 then 0xdfbf7ffe774f69f9bcf49f53e36c1b14f6b213e0f8cbafbd3eff3d379dd69d3cca7bfaa7df1f9ddbda6b41dea253634aaf76db6e9bf6e74ccb41cf67a73d03c38736ddea2135f67cd8a77754e58ad8e69f12e9e6537fb94dbb16d8b5bbe33dfb6e9cfa666dd8bafa5a0ce7a05706a3e5474ee54fe1f5eacb4ebf5c69d6ab4deb31a75ebe1a6fed3bf6d35b69ddfae34ebf7c34dfda6b613bb7b4d25adb6b5409c3f9681dfd67eb9fb6dbdb0971c363a73eefeb3f5cfdb6ded86ddd389b4b653fdf3164e69cdf6b89b717bfffd7b1676d15e2b01fe5b7cdb6f939acda36f8e69cd6db2735a69cd39be5042704ee4c776f32fbeaacd7a9dd5cffb6dbf5cfb33f25b7b356dbc53913ed710db6af573accffb25bf667d9bf931bdb692db572ea9199bacdd0abd66f59dff64d7ecefb77f2e3793126baf7b526af59bd677fd935fb3beddfcb8de4c49a9adf744f166fdd67f7931b6c9dd66ed0bbfb37ecefc9ade4c75e6466f7f677dbbf971bc9accdacebf061b778636b76cf4935b7799b7ee4d3c7e64ca5aceb71bacce586c8672c3643968186c861b21af60b8fe14fba0b8eeb35ec16bd82c36419bd86c871ff7d35f6ba3c13b2f77f96efc2fdd0cfb6d3fb35bd9a971b538278e5f7f6efdcdf995bcb8eba0a94c2139f6bd80efeddfb9bf32b7971b689efeddfb9bf32b7971b6c9cfb5ec077f6efdcdf995bcb8ebcc26519bd35 else (if i < 20 then 0xa76db4eda259bdb71a3359bdb539139c898c66e70c358dfa0672dd098ddafa39a4a258697cdefb742be6075b8d85f85f5f303b8d32cd77435e36ba16a15696eb9e6185fe7f8c38a7267dd1cb4032f7b7322851bf40cfa83e11cb40cfb07dbfdd0b5098dba471a6becfbcfdb7f1a73e66f694e938d77337efd82d6fcfba923adaa133b8b23eba77e71e5e585e5f5f8d3cb3b6e76fc223f552ea7b48e9e5ebf49943dd3afe2627b7f2654f75ec989ed23a794fafdfc4ca1ee9f7f9313dbf9313da7e6f2627b4f29f13ebbba7c1f5efb2bf75bfb9f3984ebc6b741abd7ef5ffff67d5889f9fbffe407e7d4fede794f89f9c21271d354bba7afaebf7fecf8fdfbf7f7e7d6f3ca7c77ca7bd774e57d5561570dafabd7ef5fdff6795889f5fa2fdf5f9e5bcf8b11e38d357a8bd7d7fd9e5fbebefdfcf8dec44f2ef4509d7ec2aebc6b185630b5e2cebfbf8ca6fdb74ccebff7cc2588f145d271d3b9f5d854d687e8cf3d6bf534664585c616a976ac24f8f5bdd72dfdb0927a647ee53cd3efd3cbf9e53e379e56125d4c8f96f14ee72fd6fde64e30b57afeebfefec9e9f9fbfcc94f900647f3227f6f3227c4fa9f9a5cb65a75fd5ebf7afeffb3ebf7f7dfff9f9bcf89f530d7cbf5d3adfdcb4d5ebffa407fd9f527a7f7e407c81fc40379f93fb4ead3afeaf5ffd203fecfefc80f903f8806f3f27f4c34d6ffb975b4fb849d2e61aff7e else 0x72930d7b27bf687debf9d1bc9eefba75efeb3567cea604e77ca7bdf0938e0fbed7e61a779b40a4c34bedbb74a6f27f7b96774df4f4ee687e5844fa55ebd49f5c3ba4013dcbfc9f7c3fb27a4fa1fdf9004fae1df2049ee5fe4f49f4100de4f49f43a27f707a84ee203d5e903d20afec40bf208ff4f9067f7f3fa209bcfe880440bc6e9dc407abd207a415fd8817e411fe9f20cfefe7f441379fd100881789016ba777eeb2af481e905ff6205f905f20ff104de201102cc204a2995e905083f9097217f9109c20dbe4f4b1e82078f49dd104c9453d251694809dcf8fe1e44127a41d5102f4823bd3a421ddfcef5ecee882441bf20cef4f908777f3ba20dbcee881441383e113b882f9d357a41f484ffb106fc84f90bf8846f102882441bc71277105eaf483e909ff620df909f217f108de20510488378ea93bbeaf482e907ff6209f907f213f106de205104f9dd52777d5e905d20ffec413f20fe427e20dbc40a209f344ee20bd5e906206bd21040bf881bf6205106fc841035f90a205fc40a211bc40a209106db6420aaf483e909ff620df909f217f108de209106e1aa420eaf484e90bff6211f90bf21bf10ade20d108e0425d5210a4da1369dfc86f90ff8866f10adbbda93dfc86f90ff8866f10adb8924d49aff7935e443233971d90dba06bd82b76e3790fa777fbeb14d1d8977ba13c7fbbd35b6137cdf607bfbedf97af1b)) else (if i < 23 then (if i < 22 then 0x6e816e91efb7433ef7db740f444495eacda6b227eea4989196d519b6b2c720be3c740e5dddb0f2c2fae9b69b6923acda4888e237107bacd6ca221edb288848c90526319a22388ddf228e888848cfecdb08848c905112decdb08848c931ddd2cdd641539abd66f489ffb110fc89f915fc8896f66e5931110eb837a9e6517eaf59bd227fec443f227e457e225bc98888670668495f4ebfabd227a457fdb6748897e457c8bfc4537888444bbe536efc02e354dfc61257d29d5abd227a457fdb6748897e457c8bfc4537888444a4cec241f4c2a9abd10eb37fec98fd9bf227f110de1e9319a843acd57e0ba44dc8aa1dfa9f05d22e444f5e221f9120fc17c8ab919fc88be112df21fc22b898888778814a769b0cda572d6499d37e354dfb72a70df94990f71100c28d7d3afb8d1aee9dacd8a9d5efe44fc8afc44b78886dc6844f7f22be45fe229bc44be71a53b4f7f22be45fe229bc44bc75662d2675fd0a539d7d257d398fa43f8989b9cc41255a95f07ca37ce9aa57d2c57acdebbffedb3a53962a6e7eeff915f87ac5444b7a724c4dcf110092be0da3e9aa57c14e7a8dd66ffdb670498fd9bf77fe9c9b9bd8a931c32a6af47fa8dff6c57e8df66fe4c6f4e58aef94e1bf00be61257c1abd1fea37fdb67058afd1becdfc98de9cb150fee3a54f7f10f8ffe9cde1ec10e8fc46fb36eeffe4ddc4c6f94ee62bbe53ddb54df42125 else 0x7c166d73a7cca4af2166d59b83bfa59b566e9673c47f495f4b36dad1beed07cd3a6cdd56a7a7cfb09f3ec5eaace7a86c5a759ac57fedb3562a4c7ecdfbbff62ace4dcdecdd4c5584931f28652cdd5ad1bb370aaf53facdffb62a4c7ecdfbbff3737b37098ab392634dcbd259b85ac23b3645523753d599759b777d0efd499748a95f8ddd7ae931fb341997ddf722ff9115c6e6f966f815f98bc22799b225d6724c6908b2d3affbfa37d3ff6737b15c7bcc12e90719b85a51b5fb37c0f2ea93facd5665d77dc8aa1dfa932e82c889ebcdcfdde0ccbe455c8bfe44570896f966f8162f33b94e66c898a931373882daa88dad3fe7677f66fddff9b9bc98e2cd0f374db4f7f77fc8afc44b79b9a718445376ad1dfdfc89f915f8896f1109f9a7569efe44fc8afc44b788871e966ead7fe762eda7cff9227495f4b36d948a3ca4cea146b86ec0d3393a59ac47975323aba5e65c492909aa57d2727aca2653add2637f6d9a8894989c92e3f5a2ed3edd3a53f66ea2625c6f66ea11293124ad9695a2966eae4cadaff753b68e4dddb6821357af3ebdafeceafdec5db7df474b7ecdc23cb7b3708929713927571655969b7fbfb77ef3fce4de5c696eba6d79f2157bfbdbefafcf2de7577634f7f7b7df5f9e5bcea87f4e3ab4dbfdfc43ef6fceade1ee3d2cdd3ac43eea72ecc9eb37059b6abd6807d7af60f6efa0faf61e9d58f60fe3cf) else (if i < 24 then 0x7df474a87b67fb37043d66ea3cb7b37043d66ea27a7570100966ea4d6af5a1d7b7fd9d5fbdbefafcf2decdc227a7578c9128c2659b85679efdac6bd60acf1150966eaf286557ad0ebdafeceafdec5db7df474b7ecdc23cb7b37098493d3abe6e966c875b43eea59be06af5edd7d5fd9e5fbe8bb21fb78e921fd9be04badecdf024f4ea9e54b7ced74edd4fbf8e7da1f93dbd2dddb974f7f1cfb43f27b7a5b2cdc24d711c0963d32b42cf5ff9a76b7939efa97d93d2eb1bc4fefbd8e893dfcee93d3ab7b1e84f4bae144b1eddfda1f6f7e5d6f63ea27bc5a11258f6efedefbdbf3ab7b1f5175f3aa045044771b19146cf5364f1a258f6a212c2eec21fa1fd27f6437b1f5042c27ce24b1f56b09fba9efe87f49fd90dec7c2085849f1f3aa4ebfefe13f43fd84de10d3baa4ebfefe13f43fd84de10d344b1f4eb09f97dc43fa49d2a10fe77a842c86f63e0842c26d09648857bfa1fd27f6437b09c3112684f73df0eb76e1580d3258fabbfa1fd27f6437b1f0984f1d5258f83dfd0fe93fb21bd8f216129dc215de87a59b6d7f62966eab14dbf625b92616bc26475896ec2cf2f0d5b1a79538683b924276d3d9fd66eabf0a273dd86f47515d62c138e76397977f9a259b6cbbd9290164733754e7bea86bd7ef9bf6d12cdd5afd9b85672ce75e04d9a8b3754e7bfc9c6edf00659b69cb10ca7772e66ea45674dacb09d502cb6aa71 else 0xa336821e9e22c434f0d118c74047ec3f753e8602d222417f42588888515476f38d99b610f64577066938eb66dcb14efe31f1ffd39bce397b608eeb8152942538691c460259bafbf8ffd0ff6137a738492a9bc6ca6c69586fc02d754dfb72a652992c53b837f1fba1ff2c2e4e6ff34a3f71c5ae84a6b180c28d7de6071cbe3730edc68d7d4c35f79bb1a1b94d7d2dad2cda887afa1b24398fe47e5addb6b4887aa53f18fa1fe85a5296137b374a728edb02cd29941866dfbf8dfc7ff4e6f4a60df47e21fd12e93fcb23986df29dcc2684a59b7cf99bbd9b7e3096d60887bfa1fedb583f43fa27e85829cb0dbd84d746f94f75d537c1f6d60fa43b69c29ea236b0584c43fa4dd2bf942c164f2160b21be587cc26984b6b04e35ad0ff7f44fa4fe8582c86f612c353bbcc9ab44a77c259b7cfbb966defae52cdd77b7d653c7a5b5a4e3666dab1ffe6fefe87f44fd0aac4b30dbce3a939613e60cfa6b941fefe87f44fd86dec26219c7099b85d44893f4aba5ff2cae64b7c9c7c0b0f8e3226435c3cf6346f84b6b06da7bae537eed97b69cf71fd77db4f9e96d6938d99b610f6c11134f93110fabb6d6910f661bf44fa4fe8556250445990de71d4cdd4c36d84b6b0443e9efe89f49fd0b4b21bd86e174f7f44fa4fec86f61b5ca4e383dfd13e93fb21bce32161b85d110e3aba9312be9774ffe59dcca6f938e6b238e384c965b521))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then 0xa524a4e3a99ba843dbbfa57d2ff111665379c7099b84c975dd3dfd2be97fb29bd92e3704d24e384cdc210fbba1512be9774ffe4446e677088dcca6f938f8166f8109e38c899b2264b4c18d481471c266e1087c2ea3c4afa5dd3ff9677329be4e3e059be058dc719133644c96b86f84b6b07b6ed35ca70d8bbe6947d2dad271b336c21edb7b0fc1282dc0f496627b6d6910f6653f4bfa7fe855111464ace6f38ea66ea10fa994db096d60ee4a7f7f4bfa7fe85a592b39bd94e174f7f13fa57ec96f425874df2938eaec954c65271d4cdd421f56deefe27f44fd86de71c266e1087c2426b13d271d2cdd221f49c6ddc44fa5312a222bfb12a222ac96f38e0b370443e09c7530de2881271d4cdd5dfd2be97fb29bce384cdc264bae52cdc1cd2ac5f7f4bfa7fece6f64aca6dce9f1f7f4afa5feca6f64b42e938e0db79c64271c1f324fa321613425271c2b6f9b758f1db7f8e8f5ec2f8fca0049c753375087d5dfd0fe93fb21bce384cdc210f84c275ca59b83dfd0fe93fb21bd84db9d3dfd0fe93fb21bd84cd3749c642cd90887c1efe87f49fd90de71f02cdf0221e42c2425938e13370b7856938d99b610f6dbcc67b10fa6f3ea726bcbb129c34de3a6f1d371cbc34dd70910fa76f767c4f8dfc68938d843efc32ef6ba71b5b0938db6f71cbc74d2e37b36d387f8efdb449e2a7ba91aa8b59b702443e8938d99b610f6966ea0 else (if i < 27 then 0x971d03cef2c6eab8d5c77c7839b6eb1386f2c79de58a758db0ce05150babfdd0c69cf96b634e7d9f1469af1b0a78df9f2d4cfb7437d017d885276f67d9f05f7c3255ab6a857a1c68cda087a294ec8896d23b71329a70797d8e9b69c29c6f96d6942ea69d77db7b6b7a174ab566dc43dd4bdecdb887bebe9574b6aa21eaa56c7674de21ebc44c255c16d5d4be74df6c36d15dde612ae0f77a177b94ab21bf8e855c2609ab8221eea5eff70957054bde85de652ac873a6faeaa652ac873a6fe227a55d2dab336b6d3db6ac506f66d7116095705b5a8af6b1d7f986da375d2ac86c75f5a184ab82dad457b14297eb94ab216d60df1255f037a2f6da375de613ee12ae0b6b51c6b79c6ec2e82cac84e3b7bbf6c31a3cf72cef3d5d0507cdd252a5b494138d7da1c692950a149e58d2d0a9c74b0b8fcc987514138d7cf4aba5b562bd843d7da1f363795ec21eb6c255c12be938d59b710f7eefad28255c16d6a2bea38daf2beadd296d67df12d590df2ac85b5857fb84ab82dad457d57b27a9ba4c49b686c59b5e58d2636485a99b5c7a55d2dab1c6ccdb5e71b336d6c255c138e952f7d72956437e1095704e3a59ba54bdfba537f18572d7852c4af184ab82cdd221eaa5ef4564443b61ba8952b5f4aba5b562bd99b610f6bd9b610f6c212ae0b374dfba537b29f72d785c6085d2ae095eccdd221f4dfe612ae0b6b5087d2a56fd72 else 0x95642dac1bd90cb19db0dd47be92fdbdf4aba5b562bd8e3610f652dd981bcaf610f6b612ae09c74a9a71a6ff3295642a6fbe55c110fa6f95705b5a94d37ed84b72866a3028c7a25d248a9a996e50cd4663c6896e58d2d764b73579d525b966132c0a4b02cc7a25d31a25b9663da660982b692ba7159a88742d82dc778031de53c072e29e77cb0f7b0a9626d09c9ad26a215a472f3b57b8f9d9b6ec68df4e1a971d96c7522b3e778bb6655a7bd7ce6ecd1689b635b86a58d3bbb7d33ed07ecd16b43c29c50dde68d7457baa5b757baa0535eea9ef52d9d7b08c04caecefd74351692cb7ceecd8ef3b5b772d4ebdc7cf4efa6ba70bd35db7e3a3eee4d70c5d7422d3775b75a16eaf4761487776ba3776ba116a15dae8af4739b8eeffb34542539a55565354d76853edbb5d1b3c352c6faf53c352e3b2db360bae8c6fc36130d84e3b75b3f3a3f2d1f1bd35af522b3b3d745b72ce3f5e2ecd168135ddd5e2efa6bc509b145d00e0b4413533b215b217e02de1aa12853d0ae85ffd853f0bf8f7e9ade128539fcd00af5425e85742ffec29f85fc7bf4d6f09429cf2e7c3e01557a17d1effb4d7e3df41fd80de128529af9d327b9feff8558ece17ccecc25cc2a578e6805ff5e8f7d06a853d0bea17fdb0160bf41fa17e9ab05bc29603673805d96f5e8f7d06af50ba87ff6c0584fd07e87fa6ac26f60ac06b1ef3dfd07e85fb05bd80)) else (if i < 29 then 0xc41ee217d0ee8bfcb13984de07c1305f7f3fde9bd5cf53e6539c6af47ba85ff6c17e85f43fd84de9ab05cf58f774ff7e7fe653c75babd1eea17fdb05fa17d0ff6137a6ac17ddd3fdf3a9f7d3b3cfbfbfcec87ac1eee217d0ee8bfcb13984de078260b84a7bfa17d0ff6137b05ce39ffbe9c2efeff3b21eb84a7bfa17d0ff6137b05c355e3ad84f6797efa7c10adefef60b84a7bfa17d0ff6137b05c3721e3adfbe9f3f7e7dc6cf3f86cb6a70bbcfe942d4cecf650fc3e08bed1f72ecd22b2c6eaac27a8fd49bfb612c87e86c7a7d258efec7590dec758cb09cfe69b32a1d9d5ea3f522fed8efd21854fa4b09fd84b21bd84b1963b9e5cf87976543b3abd47ea47fdb1dfa47d27f6437b09632c778e973e1f0d5ea1f51ffed8cfd1fe91fb1dbd84b19dfb573e1b77f146c7e776cdfb57f439cedb1d63b384dfe7e6f9ee669b366c241ea78e8ea21fb94ff7f1dc727bfa3fd23f63b7b19cffdca7fbf8ee393dfd1fe91fb1dbd8ce754f711fe91749fe591cc76f03e098cd32d4cd5ea3f523fed8efd23e93fb21bd8cb1dcfe6af51fa91ff6c77e91f49fd90dec658ee729f047efe91f49fd90dec658ece7ac6a753e6e102e1bd4d3dfd1fe91fb1dbd8ce7fe6e1054c37a9a7bfa3fd23f63b7b19cfa78e2e1a4fa47d4cf8246cd83a3349acf18e5d94af1f6c7625fd3192fec7592b2dbd90b256539a479ca936767e3b295e3ee25f else (if i < 30 then 0xd3192fec9596dec8592b29b39b527f7f4afa5feca6f642c9709cf7f49fa57ec96f6433bd27ce69572fe56b27b19edbe73dd96590e7973b7ad49fdfd2be97fb216537b25e3a5cf87ca4de2defe95f4bfd94dec97ced59bd9b52bd9e7b61dfff4bb1d9c2f64b3b39b7d8fcca583d9e56948960d72a555ea5f533fed96fd33e9bfb31bd838ac9594b2dc12af47f878efdda63c88e72c65a99cc56c5f7f4bfa67ecb6f44594e7f39456cfbfa5fd33f65b7a22ca6ce7bf8afd2ff6537a2384e7bf8afd2ff6537a239ca5836ca2b67fde88ce776a6dc69efe2bf4bfd94de88d3724baa15d4cecc1d0c1ab1ab80d7cecf1d1fe92dec1d2c6d292e7f384183a58daf01affa4b7b072d8d9692c1a60e96357f9bc09131b4f8e766c6ae297bfbd94a4f71f416778979d9e7b97cca0bab6766c6acccd7631bb31295e86a7c20d583a58d5efe97f4cfd96dec1c5653a736f77f4bfa67ecb6f653673dfd2fe99fb2dbd94f9f9636cefe97f4cfd96deca71f62d3d2371d6a7c2c1c5efe97f4cfd96deca77ecd4f9dfc51607870de8f62f53da9960e96369c11bf7f4bfa67ec5596dec1c16360b29cfe5838ac6cbc11bf7f4bfa67ec5596dec19db1a76ca507b1ab532c1c86367e1fdfc4be8dfb15bd8330634fd05cfe5833b63797c3fbf897d1bf62b7b07e658dfaa82d7c9ed30cf46d4e1b836a6dd1b396a7cca5839ec6cfefe25f40fd3dbd83 else 0x3f634fd05a72a09307ceb1a4ddfd03e8dfb15bd83fb8c6f3a9ee7fe6482d3952c1ff3637b3efe25f40fd3dbd831f3637f9a0b9edd537cf7f12fa07e9ede82e625b6f5bd4e2e080bdb8be1f3b274d9c6c9d9ecf7d94eb3cb5944ed9f1d0f7d9b3e3a1efb367e1f3b0fc743a1f4efaa7a9f0f9d4b4232aec25d9ceca665ea26e5e9b2d663e93e2854a3e94faaad0e5bdcc566953eaed4edbccf7d2c5f7fab5deac332ad2a7d69995692d7eaacc5acf54d9ef541aaadec7aaccc5a8b6567ab48bea1fb31682d759edecb59cb496ab8a669a29beebaacc7a9fd505a283d51662cf56f45f4dfd98dece5a0e1b2147ab69ba6af537a9eb40c1ea83395a0417d3ff6737b3167bbe5347dd69ba74a7f5419cad102fa8fece5a0decf597d8c9bce374f53d68085f50fd9edece69ce9ef7d97fb4fd3b9403534a8b3f6837b3d6675724777ca753dcdfbfa597566559d5b14632965e9bf6dd5ca597a599a6f6669db77b94b334b3b4deccd36758c69d299d4d965f2c32d5a3c5f4fba87f2cbe67f32d673781326638dd3d4c5a1845f4dba7ff2cee663781e8996ce3b71defb2ff699a72e94d67f2cce66378132ae494ef94f79ec7eecedfd28f465d3bae528f6bf6ddee528f665dafb231eb3b3dc376c3a9894ad102fa6fe94b31bd96c1babd4c5645d4dba7ad01dd68103d5096772c3315a0217d36e9ffcb3b998de078265acf719cf53168))) else (if i < 34 then (if i < 32 then 0x85f4dfd98decb70be71d23bbf7f4f78cbd66fb299aacea694d0fd98de8fd3d4d5a0217d3eea1fcb3f99cde07826635fa733ddf8f6ab3fdfbfe7bc36428f55b3fe72e9e47ab2eb63a0fdf5fce5a3e9bf6cfdfce5a3e965e9bf1efe7dc26ffebe9ddbc25a463633b299ba1a89a8af116f5596b31457a9bd4f5be07aa08ab395a45f16fd15bd96b3167ab76a4359f70effddb61dff86f5a7c3ac76e85f34e571ff7c1ad3b4b4e56c78f4ea07550d7a1dd165a2c3d4c4556f82f8b7e8ade1ab2ddf29d4fbcee3dfcfb8532d8cd5e8774596890f531155a205f16fd15bc3565ab76a5019d4f9d57cdd86b1e3cf58d4ec77f4fbeee6fd4e7d97c7bd076c67976a08b11cc5ab3bb7fefd5a6c81da517a9880b115bd17c47f62280de8ab2d5bb5286d9ce623b314b5fd1643568817d17f43588de80a2b84e7a22b40c2f8a7e86de80ef11f39f67b97d8af0b76df39eecb3a9407e233a7605372821f4e76dfe7e6f9ee6673d6775a80e3bde39c7776a73ee3d9f23f71ed8cea08e6297822aa1bd16ea2ad141ea6202c4568917c47f43501bd1565b39ee6fbb16af4455f05d14b8b2d02d968183d45945e5843568105f14b8b7f28bc86de078240588cf2ed223cbbbf229eaf4595cae835d156800cb4011ea64a0731396101555a3c5f06b88ff287c81c86aade04c91565bf069cf7823708db0e5040e8237ed9ceedce255569063c1ee329 else (if i < 33 then 0x9a41a567d97944363a9487a28b7f17c5ae33fca4722b78122550f50dcf58d8d1e1ac6a51a94dc10ec66cf3d8bef7fdf6738e8fddf3bfa7bf329bf540db1947d01b5c027eeb3c7474887f5ff521ede1ba4215bb5298d9cea0486e9a443fe1ede1086e2c09fe6f03c16139cc437f787b3043314b97ff7d0f9cfb38d3e8687f6f9a15b3c1dd1ddd874ea0867d80a7c7b3de14f42dfca2f22b781220f50dd5b3b7b0ff599cf7d3bc3f6c6753979f67c1bdc7b6328f89d105a205f14ff5286de1ef8e76f744168d97c52e2dfca2f21b781320f756ce7d9c7776a73ef37672f320e763be53dd754df5f30dce5a90c77f486e9dbdd86ec81bb1c3fc77cdff0fd8cadb595a11ea1b556bda3d6ce59550daab5eebf956f9ef08cfbf96569947aab5ee8e5693b2b423d6c77bf9656206d436beb2b49c36aad7be3f21bbf3dafc67e7e436eae9ef632b78365627763af9bf8f51cadf597ce7b9beec5bf8f4b2b2ec75f88814b2bc4d8ebeb94b2bc4de1fdb1c7a5698b2b111f4df5f6d96776ebb1ef5e3f37ec6be9656223e90dd3786ecf329654b15bdfefb6cb75d675f4b2b486e9bf6cabef7f5f4b2b606ecbfdf6c6595881ba55d3786ecb3965690dd2ae9bfc72ae9be595b03762bb2fd8f994b2a58ae2dfa041b4b2a964528e7645b645f646752b5ea1d4558b22ea22dec7a8ac356917d13f61b7a2a8ca4298b11d7d3b22d98bef5e8cf else 0xc76a4462fb2ea2ad141ea5a62c456f65f1dfd214c6f4551961aca56ef62c5398bdfe673f466fdf54f7be539f22d3de77baa5177df9e8d3b85a1602f55dd1c36aea1962c48ba3ab4587a8898adf05f1dfd31bd154652161b43a767b3d9e7d386d5e18b9f6bd573cac3e770b42b45e522a8cfaf467e3b522317e0ba8ab4587a9698b115be0be3bfa4298de8aa33bb7d11dd82c3594e02d2e8e7645ea1962c48ba3ab4587a8898adf05f1dfd31bd1948586d0e9d9e7d6ef48dbb4ab68b22fa73b86616ce88eecd8bb72a26c7345aceedffbf6a4b48752c358be8ba98b7c0f5353161acb56917d33f61acb6f48531622ca598a1f6ee9d7ad6bba88cad275b66bd56a1d62c40ba88b4507a8a90b0d5bd97d13f61b7a4298b11d79536ed2d432c58085d1d5a060f511315a0417c77f4c6f48586efe9cbf766e94df86e439f6e8ec0ce9cec8ed144a28b525b0d622c5881751168a0f5153161ab7a2fa27ec36f4c594b11dfd3eecd3dff3b3b745f7569efe9f767bec0765e9449d945cf3ea4b62c40ba98b4507a9acb568917d33f65b7b11652cc56c7b76974ff9cbcf59ef77cdf3b1bf777f3af55f70d7faf2bf9a71b7475eaab77d16ca5cadb56d4c5d5b1b1d9e8763a73d0f532b4a2c758e9c343c3f635cf632b4898b2ece0915b1defe56f4cc5f69133bf595a45ddd3797b3391b997d865cad92b483639e7e7a5d7a5cade52ce56f)) else (if i < 36 then (if i < 35 then 0xc5ccbf4e6f9cecb1cca6fc7ace56f06c5f15b1bf632c5fe0ce0918b7facadf596391b2efc32e56f2bb1ce56d56737e12b3db295b196cc9b3d4fae7b3d9dda9c31a56f512b7835bc544b9d9eee4356a6e4ca4e7dae7ae76c32f2ed867d4686a32c46442a86eca6e09f49ddd676e5316943ecf776bbadcad7f6e5635ebb96ec1429367bbb5dd6e53174e8512bbe2a7a73b2abbbbdf7b56db35af52bb5162fa2eac2df03d5a6bab48beb1fb5dbda8b556b2d9772ae9d6ad5ad77355d7aad4aec5891756168b0f569aeadf05f58fdaeded575eaad65b2ebaa6dd783e7b52b316041755d68203d586b2b448beaffb59bdaab5dcf469dcad0b5eb5caca95daab16205d585a283d5a6bab448beb1fb5dbdaab596ca1fb9a9d3deffbf8e2e7dba3ef83facda2e795c7e772942d7ad7b55cd15a8d4aad1776fa23af7ca562c48baacb4587aaed556f82fab7ed56f68a1fe09a8b59c2668a6ed68cf4e2a52f4e792a86cf5352b316205d575a283d586b2b448beaffb59bda8b556bbcbb7e8f86966456d1e2abeb21fb43f53176d956e5d9e87d57d4b555bd17d63f0fcc6aad76f6b2d2eddd21f3a0ff00b6ca9598bfc5d575a243d586b2b440beaffb59bdaab5d0fccd79521fe3190f52568085f56fdaadec86dd28dcef49d3e1b0ac8e56357b74a6f9b3be7b990f98b21f493b190f915956d2aec59a72eeac3556b2b440beadf87f986a else 0xb7b5d5b96ccdff21fe9bbe319bf615b7f4d857472b1add3dccb55b32f3ebbd5b4e2af47b1472b1addba56ce6fdb74e3a3ccb55e2ad2fd643e41a9cf3faaeb440beb1fb5dbdacad8f8696bbeb21f27effbf777f21ff59c76c35fb17d8cdfaf2bf9e3b61f08f1cadb56d4c5d5e1b1d63a73d0c3fb532b4b969458eb1d3c743d8f1ff73d8cad2262cbb38322b63ac74d7f36d9eb2b48bb69771cb95b256907873cfcf4bf7a5cade53c7bba56f017ed94c87f6bef1cad3662f8abc3fa6f95bca78abcde1fdee52b7cf5ed6ef1e3d5f78e58be2bc37ec658bfc19c1918b7cd8e6a65dfc72e7c3e39bf8cbc7b652b632d993e30fef7fb1cf67b768f3c6ef1cec656fca98933b95f6cf08d9d9ebc2c23a7af0b08d9b495a9b962936cece7087bbacf4f3ed7a1610f773496a2bb1689a87916eebbb3f187db8c30b75fdb95a57bde87bbb775b95a75c396c9d0f4bd2b6965d3657f776bc2c23bbb08d9db759ea708d7fa6d25b2e85a38a0d10e94413d643f687ea686ae8a2de8bec0fdbede86ee14d21fe0c3fc554c062c40bac15a283d611015a245f60fe406f6fa4175d521fe52a603160217582b40c1eb0880ad020bec1fc80dedf48287c8c3f787cc75f487ce83fc0343ca54c062ff17582b4487ac2202b440bec1fc80dedf482adb38f4d4c062ff17582b4487ac2202b440bec1fc80dedf482f9ab3d1a43f27ac05a205f60fe406f) else (if i < 37 then 0x6fad0dc87d39ef7977fa1f7c52c5137ca1ad0ef1b4d0fa6795e7e43fc1f2ea8518b102eaa2d141eb01a6ad122faa7ed36f435be87ece3325d376b4dba07e0f91497eb21f2068483aa8b440beb9fb6dbda6ebe90ff28d0f519c7aa8b4042fae7edb6f69bc7b8e964956d14553559dcb9b5dc1fab6f65607e9146fb7b6d07b774b43375ae556dda5eb016fe2fb07f2037b4339b6b7d686671e9dcb9b73007ac15bf0bec2fc82dedb5be901f1ef5cd397628b144eb94e5df6ca6f9ee58badb6b16655f6decfb7d7e746e3bad6e967dba3af55b76975e93c77c21d85cd56765816e561bad07cbbd3058b34fd236101bdbeef19d3628af47f3b975b2db74cca42c5f82b76970df057ceab9f61a3b173355dff3ebe6337f8db0eab6ff1e9e8cad182facfed86f48658be0b6f6fba6becfa88cff2b6d5b5317565f77d8e9f7445962e65fafa569b5f37f1e95a62b4dafce5eea95bf82f6c77b94dfefa58be2b2fbbf8ca6ff329ee5a1db1fe5693ad2262cb9b75f6b3fcd92d8ee3d2b7cbadf3d7fbe962ff036f173de08bfcca6f9ee56a7bffe5b75f2b32ff95b2569065ebe95bca57c1fae2e34352d4686002a42d0d5b2c0dcc1daeee3b84b43030cadb8be749a1f7ec7cddc7298b99afbce933afedb287d0f69adb5a6c90169adb5af462e9d0c266ac1a23d11a8d2a69179686c6ce96862f4616f25f42ba77f2cde60b781841fa98b3 else 0xa475b3d67aacff7ebe9e815a0017c63f476f015bb7ca73dfe6729ff31d567fbe9fa3100b428c2ae7954fcb4321a191d02b440be31fa3b787c898bf0402d0d980139e8c2d010be85fb05bd1de3873d185a1c05f42fd82de8eb17d2f99884a2d25ddad083a2deae9f016860ada201686c6ce967d03f536a9a06043ac6a06d1a94068cca68045144a2b469d11a9f05d5656da1fa483a51f4b675779ec4ec6569387f89479377c7e43fecfbb7eb990690183fecfba7e56f5a1ff67dabd672b49c3e6a419ff79fcf75f9069e390f9a9066a8f3fa3b1c1fd6fc87fcef6c5eafe8e43e6a419aa3cd5b328ed1e7ed0eb7e43fe75b3e63bd578f4ad3120efbf194a3cb6ff3952d98813665dc7a8e6db2fb7f8f4f77e329eef6cfce317883e4f55f3d2b4c43f69076a3efbc83102b6521f2d47cfbe763e7a56f97479ddf3e7a9fd565698b666deb7ec71e95be5efe329bf40305a1d462517a24514a27d3402a12caa3228dba014d0052d4f598b696fadaa33289f4d5f08d90c81d903fc38f3fd46c5e57be5e3c7ada1fea3973fd44b95f7b96c762fa3789a1e6142842e79869dbcff3196f1cb7f11b1a44d1e855fc4632a1d50bdbcff314c9e345efbcd1bf9fd553cff30fe22e3368e67f98a68f39586c3edcae5b21821238e8743bcd74ee25868dc746f75fba3ce560868c743a1dc6b7fcfaf46e54575bfc7d0ef35d3b896395ef46f75f1)))) else (if i < 44 then (if i < 41 then (if i < 39 then 0xd19e75e7a9ca79cedd574a2d7bf45cff31ed1d0f1a2d8dba1f2a18dcf1a2a28f6c363428afa8514f25f53db179cfb49d8e572e64725f3fcc724943c68b6d0c8e78d150a31ec7b63850c1ed8d795c755f7d5e56fd576d16e57bee343c63b636eaa97de6878c73197f98a1472ec28e5db17d0c2ef343c63a94245b9586aaf18e7f987f101cf8218721cbe178a3f14b27f23ed3b453e3ba5d854cf0671caeca19d15792e68c0d5d30f577d9bcff514189b8e061b84462bff8d5e526a73fd46555e32e5ed3e78c8d8e2275162b1b9fc4796314d578605b8ff1dc98ec7f23ed919a54c24caa57660a7da6c540ee0e6a875c3aef1dfc21cbbde560c9fbefcacae327fbf7fafb1c45a72a3575d5c7572517f047530276af4eaf3a59644e7f1119954855c286951a546368dfd244b90af1877912844d0e3fd454cdf3c4ba3fcc53cf11790ee0e6f78d851e3ef19dc3c934731e6fd08fdbd804fe2272de303a6e1269d67133a9e0ea0751fe631e69f3c45c994c783a81d469f3fcc3f88e4cf290ee0e49992e79b1e268ff1c44d0d4a46878e9f78e63fd87e4ddc4da1128c6a6568bcf6ed2f7cf1ae7fc0d2d328f3fdfdf4d2f1e0bb53df72ef4d52973fdff1a3574d6d5c7579d5ef76bf5b1e79e3814f10f9e31fee82a51ff82ed52bd0a547f3f95a61c872505f0a8b45a94f2d8227afe47936746d59c947ac34b7bb2837346ebff8d96f7 else (if i < 40 then 0x99586feb0e0c5ced2dd24d0a1cfe229709135963776f0c0b71fe3b6b898fe4638ca7d578f945f2d2b8b6f6a698e4edfea2cb97cc9fefdfebf573736af2f3df4e72e73f88dee8c4c63a43b8392e5cc74a1d1c855e33f54d6a79a54c7a3ab1e2cd2bd126cdc3253ada24a55ea79a4bfcc63cf117c783a81d424258eaf0a2995b9c7f98afa324adc55a57c62e7f111941dc1cd9bc604b9a1c2ed3ed76a259ec78d147f98af9e22f5f3fcc3f888aa1dc1c953a8de35965aaf3dbf4b94b3bdff02ee9f50ed21da71a4c94bb97aeba7b1e7fe0bbb0d547f3f65d6545f0b4b548697694b108acbf91f16f5328ed3476974b092faffa7ea5def4e032a5de7f3df945f50eb0758abaca9dd952b1a464ef1b09f5d2e56125e6beecbf52ed5c8df35f69b09afcb98aff615f3c5c4c953254d152a57c5c0c25e7bea5171a6ee57f3fe2e627a5f5f0bd340b6976b8b708bcd06f66fb8e046030ba8d849497f9aaa424c6b918664ef5293ef89f5a2d30e439272d45e7bdbfdfd18721c9352b2525f0aa550ea0750a6bf88d2ce612485febfac90ea0750ceb539fc469678721c925352f3deb2985adfefef0ea0750935d30e439262594bc9397c2a994db4bafa5c34bd6687503a8d34d5726a49e7f11c95088c985961734935736ebf4325a65b9339fc47a530e439352656f355ef0ea0753d4390e4aa945212d27aa6cd4b0b6ebf4e23a625b6b4b else 0xaa8721c929332df490b097c2ea19153026a5a6bcf7b0e4392225c4d8b51262cd584be17c3d9495d21a5b7f632504a893d24ad243973807e9487c10d2179a78a3f14b27fc789defac29e7841c1ce4a9a2aeae973577d9bcf195a0c0d3c5868abca4cde78cae56271972f6973c1c9b1c42ea2c37fa8f2c529aaf0874b8f178e4c663fe3c63f8de03660c8ed25c8a6c16afbdcd1e183fcbbde56085f7df9593c64f1af78ced8e225f951abaeaf4eaf3a594ff5119755b75c2823d58da77f46610aedbbc5c215485a5c78cad4cdf3c4aabc60e9e7813d2c868f1f7835787922ae63cd4aef4927fa89d370915eaad3d8ef3457bf4f0f183c79e04f132b8f57bcd1ef7e9e25e306ff51c99c52c4a93325cf3653a83c5e085a4875fa2e2cfc4bacbc60e7c6ff51199e3783cf95a0ff37768fbe783d2f1b0d2d22873c6be9a7ce16dc2bb4fdf72ef4d428f3c6bf8d1aba6aeaf3abdeed6eb5fcf3c1fda79e0e3fba0a757800176a15aa51abfebe56925a4f5e7d45a043af96b93117fdde4d8d1b367250eb0d1deeca0dad3e5b88b2ddf32b1d638b7da5b848a93f9ff0296f13519ede11a771e345b5bec7fdd8e029755e2d3e507cb46e2dbdc3a638bb78e15971f993c77de397abb39357afd394b7cff81bdcd898c73a5d4b7730d6874711538cbd53569e23d71e8e8c78b15af449b370c55eb6490953a9e23af1aec79e070e3d5efd9f7)) else (if i < 42 then 0xbdfcf033052bf5785108abce3c6babe8c82af152b5f17f9ff023252eb66f079cb7a5c2e57ed621a58ec78cd578d757cf0386be78d73fe046225d4a7d46f0c42b238ff637e96a1637bc782ee7f5c77d9fc6929d6feb529ec79e0205dd253abff7d96a25af3ed238df4b95a5804555ff77c5bb4ca3a8cdde9cf6e8697cf004bd3acc69739ffbbf283ebd9535a5f76975eb45213138f149afabef7a2726995bba94719aaa5cac721a3b4d84d7e5bc778e657cf07eca18250a99aa975f17392d7fb1f52838d37663ff7f8ba58899979f7a452ca5cae2da231b41bb990e3811249cd1b0928af19eaadb4c2b917097dea517df312b459891526a435fec7b78efd1a42d44aa92d79f54aa909817fc0d2c4612475e397d64242655a9cff81a598915242535fec7ac9616b78efdff9238915d34849896131a4b5e7d5325a6971f4a8677acc485a494ee43491cff81c94c88a979961730529f34ebf4225268b92f9ff03d21a454a49a1bcc4dfffaa42544a0b6d613d4366a575a75fa71192fad3585d552124a6459091d60af3eea11112ea535a4bfd8f6909092da695a892d66ac15e7df42652565be965fd8c93d4b588921612c15ca47026d42ef8be087cf62eab057f0aff65d4578e6f6c1588bfd97d0984fec2582b9e6e97f0b55e39dd4278634f6c15e39df42fd82b9ef3a7f73dca7c2f30fdcc2e9ede1819f42fd82b8fe39f2314209 else (if i < 43 then 0xb50fe11cb78e63e2fbc27f10f23aaff65d4578e6f6c2588bfd97d0f9efc8e7fcf7d68612e25f3cfe94374da8bfc2f182aaf1a0ea3bc302fb622c65e39df45fd88b8fe3df22b4509e5cc1a3c8eca3bfd8f6ff65f49633fb19642e3079e7f8dd36fb0aafe77b78d07d0ff612e3f8ff68612f8a97460d1894c11e2f8de39afe85ff0ff632e313a994474bb306cc4b609317d7b78d07d2ff642ca5c89297abb786067d2ee9dfcb37994b98e34a5e0b07058983862f6f0c0cfa5feca5c79fbe43db2a5ce84ef3dee89e4a7ed8ef545cb37b4727de1e4f82ae4f9ef2b9bcf51f060279ec5f061a79ec5f3d8ba36a2f3ea988cdabfe06962b5178e5f58ccda90f9ff034b1dfec7ac86a5de3bf791e9a6cd5a6b51232f3ea98ed4a7a647592d4a1112373fe0462b5388f5fb29a942473fe07a65df7fab3569a4a7acb6a508f5fb31a9423a4aeaacd5a891524af3eeb19a89117fb1ed9ab5121a4849691579f7d3bf69ad448c92966ae44eb553ec43bbcf6fa3cf7b8f9ee51e0aa9f0f9626f3de1f3de1dec59de2c67f9c8c7f4c8d5c327573faffa595f9258caabab8eae77232fd7ff7dd91eb45917667be783d2f1b078cff7766fbe7860fd1c92faabc737b78207dbc735c23aff655322332f786106ae19dabbae3c7834b3ec3433c3171e18cfd68c69133af26ddc23f3c7834b36ecef6d3c45d6f0c44e5cf0f0fe5cf0c4478f03c737a else 0xd4bb57df3c31feed629253ae969cb4f9a9c4deaa455e39bdbc103eda893ddeceef1cdbff22ae34d6a24c5fecaa66c687ab845bfa6a586bea183d6c46cb4f9a9c54ef522b548ab8d4a1392673c78233c9a94ebf6746ab4f9a9c55e2bd48b72bf3c783d35aeda22df93736dedaddc57da456ede2e376e96df5922f167bb2b3ffe57494955eb2e3588bc5ded5dcd7d5cb94ebf6d46e173bb2b5cad729a4aeab2d3e6a71178a295171a6b5124a5049abfd9759576714aef1e0272f1cdee5a7cd4e25a584b69379c69ad448e95d2ca495fecbeaa1da88aff245e27a555a9c464989296a2e5aaa13a18db0c7e0c80c740a37f9ca994f1b0d2cb78604f598f1b0d2cd78cff59cf0c1fbc9b4d322a4c5fecaa66fa67759e4a499cf1e08cb26d3ed02773c783d346fbfd48e941eb449b4fb489a943aa91525a4f5fecbacc252f1cdec8a92527251496bfd97d8df91d2625048ab98b1913cd91a8b2aa92578e77594f0c69ec92bc73becafc8e925737d93dd2c8bc8db7b7d13cf88b5ee5cc6c922e97296369c8cad8f065a79eddf0666d7de2cdaa4a498bfd9759af1cdec98bfd97d9bf9252524b498b9c289f0655acce494974f5eb37eceaa496ddc01e39dd653c31a7b26a495e39df657e4b79d44c492b9e689f06570662aabc73bacd78634f64c5e39df66fe49496931736b2827853c20e46639ceae156babcc38435c3166e9d86768f0))) else (if i < 47 then (if i < 45 then 0x67ef3de2d0e0d166fd02dd80a2d2aa4d49e9457fb2eb39e39bd94526aff65f677e4e49e935728edab5e91c288cee6cfdcda0155e39dd693c31a7b28af1cefb4bf2724f4a2b9a36d9e788bcf8b4b3d13e2d0aa4f5e341d683c302fb27af1cefb43f27ae6bc09f1d57860675a0f08d3f64f5e18d5f687e4f5c7ce8d0f3dee54d34b4ac8d5f1f3ab855aea737b4c2763e378e4146bdd389b7a7c6e13f9f2f9c38435c3842da2b6969d0d469f796afe0d6494fad6bcba3e52f2d84b53bb29a564aebfd97d57f2a2555a8b96d5a6f2fdfda7bf035ee69bf899cf8bb5542727853a755c8d4c9f34e9b92e72c0972745a94ef7d2f00c1cdaaba687d06aa785324ca946b5d35499ce70a235e4996b72dca6c8d8e7b76e5309e149334dba6b9c289f093305c9266a738591b24cc0731872a25cc613c2928e9ae97385936ebee72a2bcc9e14b91b4e5708dcc9e14f0e2669e10735d13a2e493a8e50a24a0efe9d8e8916a4ca946ad4af7cfa33f45a7db1b719a94738511a251b7ba5ca5bac970a34971a9d8c276245d24cd3ee972379ce1646fb9a2fa76d0f3bae13b1266928e9725c27f3e97c5e6d0dc1a5b5f52e0462e1a06be303adc38bef0eb7edfc740b7fcf59714e471d3fefb63cbaadbd91c96f68ec7072a3c1cd839c384b1a385266ea7b85266ed6e7e1dd97a7ca8e54e5747ac74d8cad3312654ccbcfaa7518ebe9d7d761a79ff else (if i < 46 then 0x23b4cdc6aa7ddc63a9af9ff03d3befbbc3d4c69b9ebbccb43354d548eb37f766ec13756a98931a654cc9b579f75dc664d8bfd8f6624ca99935a6a4dabcfbee3fcc6995332694dc9897195cfbf171e9d0e4c9d6e6e1dd4f6b756a2ebd7454ecaa634ca9a97fb2eb91e39bd995352635fecbee4fcd298d738504da5344e5d578d0759cf0c0bec9abc73becefc9ab9af026abc3033ace78469fb26af0c6afb3bf26ae6fc89e1bfb19676b38272f9c29d91725c9a79ce5812e73ab7c279f51eba09b5ee9c4dbdcaa26f3e5f3856e4d3934ff0752793acb86add76e9776ba2c681d9b136aff65f76fe6d4d8b93b0edc30b9bba5d536af1a0ebbeef0786103c302fb937f386e5e39df7787617f26de3771b5372e18b9f171772268bbfb372f1a0fbbff372e6bc09ede1819f77fe6e5c7cedf8134ef9471dfc29f0ce9eba2a78393632f24d9dc29a7b7bc534796f1c8e7bcbe6fa77be9c32ce0bc03073dbc34e4dba26c3c7c1e5cf9febf2bcec51cfb07a4bd33536eec3b68b7761d7452eb4f3df6ebf382724e69a972761e38616879f3ee70ede341f7a07617f272e39f1c939ae18f9f177c27853cfa9a7bc289a69730c09e14b91e6e3fcff37a06b85b56d7ae9c99d6f6e1ddcf79979f18ea6fad74d531773dfea55c8f7d8d3fa397429e7c6fa73cbe707383e111f34f65f3e31d8df6e7073184e4e598f4d5738512e6ba24c7bdc0e else 0xee545799273ab9ef6b25cae11e9a397cf8dfa79c1cb689e7c6fd3ce0e73dfb35f7993ce0e4ec64db4739c37f4e4e8eb7773154c7537d4e95ecd69a9e0eb447665d3c63b1bec74b392e72b25c3a76309d1cb3169edc7d3b6879d9beb3aff2dff14c5631d8df473dc238f272cc7a4dfa5c3771d2af8bcdc9b875b0a7b7d545eb1f59261761f76f78743f2dd4abed89ebb23f78c3de29efbc1fd91ff84302003990247eee12af8407707fa6c9024feb61e3f16810993e758a30fe7beb9553da7c4fa93d79f7586ff63d9ed10090979f7d867d7efc3e27d44024f484b9187b0d0f2fdfee35f5a40de1af3f6ef0d79fc8416c6de27f78107e765f853c29f3b2f5f702137ba30c6d7d6c3d10bd2199585f21e111d922d5649fc20b9c27a2097fb2eb26e41bc781e39bdc887441738219242ff65f64876af9072207841f084e247081441a215242e60c9d39085d1e04327c7cf6ec423ebd21fe445510888579c1fecba44bc737b10e8885fecbe440857f108885784043221d739c38dd085e6436e643dc06a8855e39dd219e18d3d8855e39df21bf10c8855cda4304f1bb853cf71faae14d9739efa71af40ded409e14f0e10b5ec42f6dee3845de7f87e7b8feba7cb78210fee9d8223dcac913c08a07df5443aff65d221e39bd8875fecbe447e2211128875cb48844f02270886abc73ba453c31a7b112bc73be457e221e750895cc3548)) else (if i < 49 then (if i < 48 then 0x44d578209d229e1e6fd8895e0827c8afc44ae6f22993ef72bf74422f27636919f811a1f88b4462e7be84668237635f7891d429fc46223573084237c3cfb9c3b78d07c8efc46ae7387086b86d23b4e4d0fa14f8caaf9fe1ce46b1c29a3cf6efc75f79fe54b96c2747c7c3b841c8f1f3fca972851629e647ed7dc3b08610107dc084dac90c5f75f618d921b6d2e09c848985f6497e5fcacd049dbfb1f0f2a048f6425287892ee04aa7086fcea17f3d8b125dac96e1dc684c35129dedd3b9ee27c25ce5be5c37bcb025c2dda2b768a8931926678933dfe96a89044a225512c8975e7dd245fec7b12489444ba24179f7c9112afe24d12a9a1120b9091f649ea494f692e3860f98f9d27ce93c898db756a49af69363e7b9505aa506da2139b1df74e4274497702793efa5c7d53efb95fe1a765f813e9d7e2778497702813c7e8c4975250fab227b84ff3827913ebfd974a2b946f1e078e6f7224b84ef09fe145ce09244ea27d142bfd97ca00ed5fc89ce13dc28384ff09c44f228113eb874ec09dd390a030df60a1d051092e141dc0a34fbe143dc4a4fae9aa27d144bfd974a078e6f62851448a344faff65f283f13eb9c653c0a04f3dbbaa27d78e774a078634f627d78e77ca0fc4fae4f02813e77c9da3e7b775644ff3827d78209d282e513c3d41e1e6fdc8a1e704faf0413e50074cbf913fc27d737dd3c29efcec36d93de92803 else 0x8dd3cca22aaf1a0e946f0c0bec512f1cef947f8a14512e3c8f7e34f7e7783b6f6f84fbfc9d8f0a7be39fdcb9c4a2d390a3b7bc0a413fc28d144d51468a35fecba503c737b13ebfd97ca0fc513c2027d708bded8c13a3aff9ef13732837e27d7384a141dbc3033e51fe289737ca747be7be84ef8428f853efb9f77e70b6f4291cf72e7bc4dc316da5f7d25284f2a5e5f93b0537814fc0a84be08a6ef129ea8a74532ff39d29de33fd8a54532ff65f29bf14ab96d13e7bc94db86d35578d074a778605f629514cbc73be537e29571efbec9edf0f694da727814e9d7e1dc29bb8750a69cbab6e9b869b869be74d721506ca73dbbf7d429e796e70a0f1414fd6c27875397c20e1c29cf7d50e1a06bfe309c997195c6e79513c29cb735e04b9c213ae1bfa7df4bc8747275ff8dfebf8fbfd2d18a5af74d5dce8b9ca36e0772e5b09d1f18a5ab9cf7d5013dd33e3a3f7c2968e0a5e7c5e0edde69b61cfe9fe7dc6931d9f6edd027d3be723c78f63d6d1cbf9717efadf3c3b84a2674c352fe9b5d1ec95251e7fb1b1473a45471d2e78ee2d2ecae3425fbf2ec25630b4ba725bef9f30f767044e2784a29a179f7d80677f2fe933a685beb9181c9d1b174f8f1a638953ed2a869e2fdb81569d7e27688499fb809a7cfe999faabfce75d17279e360f19fee455721709de705528499d7fb2fba03b57f285c67e424ceb85fec04f4e4747227) else (if i < 50 then 0xbf2ed897f4f22af48a5d3c7fc959ea8aa5fe73a5589cd2f19fecce89cd22ad154bfd97dd1f97f0455a675ce70a1292fe6b9b1e3cf7c60f2fdf471e2976d8497f079773dc7e8dce1716298ca4bf83cf71fd7a03859496f3df4e35e81cf71fd74f1e9c8cce4d3fcb8bfa75b6787770dde74b6ad7426a92d2c2595fe73a55bc67fb25a272a584552ff65f667e59496b84ce7bcf26663c56dfe5d6d24be71f7e2cc09c9d8bca362292bafc3ba8b375f76271262ff39f66fe4c5cb689c9a7bb78d07d9bf93171eef87be89c91495db4d3bb0f76d93c7761708eed64692fe9e5daff975bfa64a6aeba38d18680e70a0ad4f364f3df245c8cba72f9739e6136fd093861e25772a244a54f15b7dcd7812e6fe9e5dafc5333c7e8c8f5ecb0d1f78d56e053a473d98b7708c3b1aa9d238506ba7965b25ce7d3cf7d50e5db6923d3ce5f6e7984f2ed7ee1879fc6f3df5408fcf8baa66ce4f1e7909b9d1c9c93a5cbf53757c5ae63e3f2f3db1ac7e61d3e5b3cc3da623b8a2d0ce375e9697e74db7e14faede79af3dc4ff2422852b2584a2b91b3274b17ede9b5c29d7b775b93cf6ff39f76076afe450d4b3c6be14342ca6b5c37771e9c8dad13a692fe9d2ec7fd3f4f9b0ff473ed7dd9652fe935aff39f6d7e48a8a1d2784b2b8f7dada09d112b52b3a7cf9ce128f913d7d7ce4b9cf7d09de4a8497f074f9f77c2e2f50b3d5ca4bf82e3fd07 else 0x36d5e26a5bfa7212db1d13a692fe937693a584abd97f49bb4bfce7c96fc915af84aae7386b909f719319da8e13a27da95abaf71f7384a35f5ee3faf7d38735ca5c11d6b653a259af3df29b9efc5cb9c740d3e1b1dc69e7bc4dcf65df7efe9d12fe93769dbde3f532b625c282853cd92e4e8b961a3f8750a79f18fbcebc5ee7dbbe8e7dafb8b6a91cf8d8f0ed7dbe8c69e7dcfbadf9d0e4b7fcfd3f6c687e8e4e4f1bb8dd9261b9d2a5fa9baa4cad0ec255f97fb8ca4c7ce73dc4f86738e472473727f7a1d625e634c6989bac4cb186c6eb132dc29aa435cc189a744cbdef0724c3a4dd7265ea8ab68773e739c31949bb6b95ca499b5ca496039d39504cbe2f409d132f187078d2e095ee544b95c2744cbdb130e09bb5ebe70e7d8e953a2e53beb54b9ca1c7a9a38f63471ba744d6f0e709dd5b3e34e88945cf78d3a3cf9c2771d2bc7a6876c744997aa677876be73167816e92e46e50e72b84e89d349335b84eec74a970bf5a7a744cbdb1c2830e92fe9aa544dae38a7be739c35c8f09870233cbfa9cb613a25fde6ebd5724bf98e46a97f79aa8e4a12e63dca12e61471de46af0b9430a0995c7a7476265e30e93a693769aa755cb613ca8376fe1a3b92e152843ee30930e0932fe6973942be6235dd3a2714a1573dead2695cafa7604f24c3a4e9a4bfa499a509739c35c8acf1841330e09337b85b4bfa7ddd1886979f39ca1)))))) else (if i < 76 then (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then 0x36245da8a4a92eae4d86a948a4a39e689b1270dfd4d1eece7994d13624e616492eae4b98d01cc976ce73ee1dafbcec650ef3b8d72fd7d4eefd43b18082ed7dc748e1d4d5c3abbf1d97d7d6c3ed79c92626e595730d4e952fd4dd52654bd5eccc8984a297bb0e9c96569375cbd7b1cf88e7194bc8195a4ddafb73ddd2fe119582e4bcf995b8dd7b1ce3df16904e4b2b04c3a7dfb8f34db43f99ae1392cac130e9376b70bfc51e79a6d871ea687f0b4d15c31a38f7b83f85797f1e9c9656930e9265cbd7ecfcb8d4e7be3031536d1155958474db639c8d2c90dd4cad461d45ebb9ee1392cac130e09d2ee1479e691a4cac23a6dedc3a571e9c9656930e93a692fe9f7e6ee72d84e49d3797f79335f0d1dc7914b2b517f79de8e7184b2b04dd7266b7093c515efb60f2f2656be9c9656930e92fe937697052f4e486ea656a37692655cf309656098704997709bdee52cac130e09bb4b9c6e965484c321376f725958461c2376e71efef839f7d2cad261d274d26ed24cd2e11fb8c20732b04ddbc99bcbdadc791351f308c865609870499bcbdadcb651944ccb2f61b861c1a6e8ce65484c32170bd57dfa1a593b1f2de95876f71a70e11ee0e7d7f9d50c0ec4c499a9b12ea66a56de81c6e6576c6def302ff79872d1f63b1b7bddfb6fc9d8f986470d7def02be7c0a5c754e5804cec9f3aa6c72763e752adce1b1c9b7b26de2ff63a else (if i < 53 then 0xa6c7976497696f7174079d8cd8756ded8d708ebb7b0a3276385193938515ec0ec441a6ca1429a1a21cecd2d455f27643d82a2d1a2be4ec8b31168d10d7c9d91c6128747c94fa6c8a329e08459735a1d8af74995f045e70a37f9ca92de361a549e1813d763c6c34bb5e33fd773c307ef36d74d849968c44d8bfd954edf4eeebc1a29b39e3c1148db5fbc8dfcf1e0f4f4beff539bd7a1b6bf7a9b539f5532ac44d69c57fb2ebb1a2bc737aa465588b2937a744d6bfd9140fd849b139ad15cb7e4cad1bc44aa43781a1a515e1d4fd4b781a1a549e05ef5d8f0ebfbcd75d32a2d15e2695297a6af5d8c45a3cf0463922a0a95fbb4d7cf0463d3bbbbfd4daf5dc54afde0544dbd54cb46526c5e269d4b622f040fa8a65a30935a6f594bc4d0a07ed14dab11734a1c995a28b54cb4622f1ceea5bc31a7aa4c4594bc738a07ed15ca67355e1819d4578469fa96c45e18d4503f652e6ff932bdd28b69f6f7a4b9d852d2d5ebb0a8bc738a07ed14d6b96d78c985cf36dff3de3b4fb7bf932ac2a32a963adaf6cb1ab1f932ac2d2e5b7f7b675fc995615995a5cad0d5973ce1cb667a96f1ce281fb2972df9ea5bc104281fb2973f9e76ce5d0aa69ff0b09af2a79c3d21e5cef8f8a5f052673ef0f0c5d2d5c9e5dd7332968a545fec8a07ed14a89957225f82978f9c0fef5ab2d1e71a2bc738a07e17222a2e5bf2fe1baa5c37a2de39c503f else 0xe1bd16d15cdf39e1b618d73ce056d3e1e18b6dbcfb845c9d3ff85bdbc030f38ddbc35b1cd128bc28d3cbb7eda7fd112eff976d3a54a35761cde1e70aaf06bbaecbbb5e11007843a7aee932f1b39c32a6b5e1818503f0bf046d5ce7a36573476786abc683aedbbb9e1840f0c0bebc24dbce1b178e7140fc2e446f5cebb679755731f97394e5c8ee365b83c1b6efd0376f0d6c731965cf0c5ebc9e340503f38ae4f5e4f0c0c281f85f8238ae5bf3d793c3030a07e715cfe785b2e5b765efbb2e69de50caf2dbd3a3ce1a755ce1715df329c7477183dcae9736b634e8f2eaae72bb44a2e5cf0c5a338e8ef7fbc03072df9c747edcdfd257b776ce5c7ff0d53632e7567964f83d39f697ab0a5b3e9edf9c539a744eab93e0f2f1f387879d9af45fc2e44e5bf3934bd3fe735cc673fb9473a3e3fdcf339fdcdbf2e4f8ec425caf2b2f851eba33d7a3c1ae281f9cd71fcfffcf46a174f387a7a4f3875eaf06b8a07e17e08e8b8ffdec2e7956fecb9b16776fcf78ce7ba39d1ef6f70b8b8b0bc2cb9d6ee5cf0b39c185acaf6afeab9473ce1a355c2bef9f0f0d66a97b2dc9616df57344a2e5c7a996cc2cf2be2b9472e4b9975f21535cbde54b95f16dd128b2c2c173289ff37e8d8ff09734b0ac57b172dd95efc28ee5a6b9a650f31ebca05ceafa7279c1858ae7baa79c18596e4f8585e99c79f94249ef88f46173caadffe72585bcaf)) else (if i < 55 then 0xbfbafa725853f70a1ebfdf135c67fcf747fce8f381736f7c28eced4e502e77be24d1fd630b7fd913925eb95f79737f65cee195b7e4bdbcaf8ae5b397395f2e3facf5fe762c2dbdf0a3b9734cb9cfeb2da74ffe153fd911f9f2b8656df9d17396cbcb9e75adbf2e7fc28b69ef4ebe9b1ec299b8fa9f236590615834b2caa39c8ced1d0dcd8ec6838be4f3730611e16552da614cabfd975ecf1cdebe0b69d57fb2281f93530a654eeb9876f94f3ef79dceedbd2e7be9c9afbf730dd479c75c76f4e8e4f3870e7270cdd7ce5b29e7dce2e708d71e7dafabee1f8470d550e947aace8e8fee575cf0eeb39e1818503f26ae708eb8eabb7a7479f395c79f70eee8e7474745cf7d3a3a3cf9ce7dc3b9f708ebeb61a251ad9676ab3ab3736ff371065736c7862f3de1143f5d4bdbf3b3f2da614ca9d573851eba3ff3d1bd685d1b9843859e1e0e2653fd733c680a07e172230a655cdfd3a3b1f5b1421fc2e1aaf3eb634f57e87cf29d5638b6ff5ccf02f8a07e1794655cdfd3b7bbdbdfeab3b1c2d9ee9edbdce64a50f1abfd565cd128bd65d9ca1edaf43e70c926ebafeaf3dd6dc43e43a69734e4f0ee1acb9eb287e3c9bb5c926e7b865ee77ca1fc5f0d21cc31e5ce1d47671cc4db1373dc9723d89b23730eb343a69cb9eb24dcf723e09be2dcb3c652e4b94f599372f94a50f19cb39739f70ec355b2f9e1dafb08d97e7f3a39287ab6 else (if i < 56 then 0x24db12addebe26df851de5e30f5e50b6aa70095d876329725cf7c1b497095bde54f29d3fe747624adfd92b9fd61377c0e256de1acf5ffff3d8b780606fa39fc92b7f7c28ef550dec3a5cffdf3512548df2340761750f43c0d8fbd87c9d8d955a1f6f6c6ded8dbd67b1df664786c70eb3c38b2ec70eb3b7b6250e935249d74595b2da3ca50a11e9c1d6536be9c687c080aa794e09fd7fb2ebc5e39bd7d1c17fb2281f9e5739e54f86abc4d3af178207d7d1c1789a140fcf2b9435a97fe971fced0aa747479c1cb75bd12857d672723c743eb63c080673e3cf75f4705fec8a07e7f4f2b9a3c28a1073cd06aec3a723af83c5154d4bc683aeb78605f5f46a5e39c503f382795ce195c7b6ca745ce3d355e341d75bc302faf1352f1ce281f9c1736ca5c9a9d6e49aa9c372eede01861bde5db9d75ce491e6a47d543b9ec4faf0d89a1ce391e247c1e1657ee61d3c7288f2ee7ce72971e9725cf39dc7a7279f39ae55ca5ce7ba470c49f1b9cfb8761aaf0eb63fce4ec7250f5659aabdf0a3bcb970d5d3926ebb93e60e3cab479687b1a1f936f64cecbac84face8ec3ebc7ce0dba78ae7480971e39c503f0b9136d3fae3f9bdfd3de12973f9f1d8f43f4bdf57248feedccb9725cafb8ca100e68ec7cfecc9091e9c192596211dff3eeacb10af020c7b9d1710f4f3d2f86c7e594d23c80914105a327476397c72bcdde593f65a821928 else 0x5384a45435454af134e906f040fa420825e268503f106b9cf2a6abc73ba41bc31a7a420825e39c503f106b8ffa5c7589c925d3bfdcd9887784ad98886d98897dcf659822928525cd576483116942847a4fab99385d8109f64851189429fcf9b37ddb7b9f708ecc46a47a77eb3a3ce047c5730e9e7c47cb738f4b92e11e65dc2188f3572dfe3d2e6bc523fc950fbf27dd7a08728bc3b648828548f5d7d6f1ab9f2c8fabc7c61c3b09ecc473b24497d0e4934e01e5a48a9d8893799161e1f0f32316249a246d511688c5fe73a463c67fa470964452231116bfd9140fc46ae127b2e44dbcc8b0a3aaf1a0e918f0c0be91a5aa08a445af1ce281f88c5c79f6ff9ede534fc89979c2abc44badb7817bd22c4d25a5e268503f114b96ce44cb55e05f75b6f0ea9e9162692d2f0410a07e22971fc23cbbf9d1e75f7b654d76e1dbf2e4e8b9a7c6a9d86d927cff381ab2a891754452f1a0e916f0c0be9185a4452f1ce281f88b5c2a76fca924c4f79c35efd61f1abf9b71a9af6cb4e117a2fe73608cf1f3234089443f5d55e341d62dc8e786103c302fa47c88ce43f9b11bce08c79c75c488bc738a07e172211cb86ae8c5d7bf587e71bb739e569236444b9755e225d239e05ef48f11abc4d0a07e23971e5f4fc8896abc683a473c302fa4788d5e39c503f11cb8f3424e51270f491daace423f27472493ab2921cece7b13f88e447ae68e))) else (if i < 60 then (if i < 58 then 0x493d0eee3d3908fc848749311ebc680a07e239124b9ae4f23db29d1439fb9e766a5c24c50a7b78677394d74f3229bfa493effba7179a4eb63c3b0d575447ce888b6493e968ff0b9138fe6f8f4243a49bc3030a07e17e08492e6d94b9bfa7be7dafad89269664550fb9ebdc36b9e53a2515fce7d8da7386768e4a1ea23ea24ead543bac74eaa5a50fd291fd2f7973aaa1cbacec7718ca1cd3dfca1fc17bf79f14249c6d923cd3bb314492731e534fc92650fe1ad9c927d23fd970a3bd3cb284b2ce9a6dbe8f4f2f9434e5a68761396628dee36f55b1e47f76e4a1cb88fb9ce3d3a2fe7324bf723ca1cd7223ce5e4649ccf7c47ccd0e0c9d3d89272b636f12753e06424fcedeefb3274dfce3e1926fb24a9b945585424d03a9c058bd649e888da2237734358807aef11180c25fe70a07ec24dcb8223b2e49e88899f3eea1bc680a07ec25c79f3ca71f927a223788894750de224503f612e5b3927bd437817c503f612e3f847977f24f4444a39f636db8d87cf9b5c623c6af4873b1d1111bc447b5f145eb41e340503f6224f5c111cfeaf1f9d88888a2f515e05f140fd88b9fcec44445171b4e7cfed67d6229e59111bd0fd775a0f1a0281f85c889eb823bb9e57ac888de223c0f431e224503f0b5c797e3f222304447cff431e340503f0b5c79a7ac888dfa6223b2e855222273cfb603347ced171d0ede9bb43270ef31bedec8ef else (if i < 59 then 0xc3bd44454a1da3e752a7b272726dec2ec927b936f6176cb4098a5a57a136823688b4d50e77287b7274493a4446aa1c253c773d89730e943f3da249c3a1c47ca708fbf8e54a1fc5b92222416d7e3729e9d124ef1112e23e539ae44991d75e3d287e79ce32972be23ee1294b3ee50fc7e492643c39cae5287163d124cfc8f26729e9d1d123e7398f4e8b847c01119946c679ebdc3603875f222250d450fd75047fa3b1c93c3e75223d08f8024a9936f64ec69bb471d81d891f2326dec2ec9d8e1768ec69b38e511f232763c72b6554bc97284aa1268974e0385dcdb7619d86734d23ed129b49fb6ab99737b4d23ccc4a65b847cfc597e5a691fe05c2878d23fc657f3b169a47f817095d473c6869a4793b9afe5ce5fa72d348f271292de75b9c7e5c284a3d486a1e7cb4d129bdcc6aeaa4db713f288fbc4a60f3adccb9129237397c93fde894c372d9cb8dbeefbaea9d8894ca23ef27e0b85aef3952e65d754e8b8253f1fd76570aca150f7424d08b44ba6813d8f2d81b7b0bbdee13936f353009f8021d37d2fc933b2f8b926970bb8e55fb7bf6a4930bb8e6e86214542a31a81742fd09340da27d357c4f518d197e0cda59db94ac35e26d9656c66dbf91ba5aed9e7b398f137b6b38b7c89bd959dedb7bccac37d1cb8b5de654ca99587020b94c9a3f5b0ddd96be6d3464e5e9e5af9bc713ce277ca8cbd0e84857b6cf48cf1757 else 0xf0786cfc1f395f9f204994d9af3d48a1e2988cf7fa7def9df220994d9af3d48a1329b232bcf4d343c53666fa080a087a133898e597133a5c5f09795696e97d2fabc91fc452e0233d64cfddbc302dc7f8edaea619eafe463c0cfcbc5c78be799d5feebcee2dbc81c67ad38067ac223b7fa8b24719df327fbf7fafd5dbabd7e88f2f25e4b9cfe237b7f19eb09333f172e21e9438b49698db33f17baa2209a935a78cf55fea17fa85fdf506765fc363233d5c11b4e92c574ae887ea78cf57f98c78cf5788be3c564cf52b2bcc6bc233ed8d733f38ff30bfd446c19f843d17f7cfe2212e67eb378c0973438b9f2604af63c67a892a3fcc499fabe33d5fe61fc4424ccfd46f1acb24cbcf57f85b935ea67df8d2bc5a2fa49bcbc133c7b1e7fe0b93a26a8fe7ec9366744c2f84bcabd13267a88da2f247f1109f33f099e5cde4d633d443abfe174a033d446b8f19ea7857fa85fdf727c919eabc4184c685c84719f84e76999dafcb98aff615f3c5c44fee13f413145cf1275e7abfc2dca27f3fe2519312622717c25e5509d267131bccf57fa8aa674b4b9f6d99ea4d44d5d7f7d19c287a8944674492f3deccf77fbfa333a25d142be15449932867a93282017f11a48133a575febfad82650cf52650bc892e7f11a5be6744b226979ef49733ddfefef33d44b57492e4c4ce93112a88d4bcbe12f2aeb7c99433d499413288057923f88e)) else (if i < 61 then 0x440919ea6964cfc5644d72e7dae67a8a2b97b9fc47a7519d3c24d57f85bccf5f52626749888744fa5a4d2af2afb38cf537a25aebc92a93133a4c44722712ba565f0bad733a5f44f220179ef5b04c4ce9312e226112497926a565f097171c7d39b374e4673c8f0fd3f5ded7c4d72b6c9a93579a2fec34b75fea237dff1e9a3b7843a5c8e05e0a7f17475e37fe7716deead1e1dbc656cbe7c9024f1af78ceeaebab8fa221fea3791da11e5cb9beb43a3c046f5449d3cbc60178caaf13b970f15e92d4f3c60f1e7813d8f1369cf0abc284c38f1835e30109912555e276ff5109a2e697173e4de3c23aaf1839af9e306ff5108fa3783cf649d7f9b5e287727fd71a57828bd2804037af0512e4089fabfebd92804e2f3e5fe1bd13a78aaff0cff810a213dcb9bc9fc2495e00d74a43c38f19d5e360bc5a393a09782502734ae47c880ed3fde3995f3c1fb1478228ea272ab9e240bfd8af171b94affdfe2530805e7cbfc34206f78d85537ae4780a4ef52d2bc1ac5ca25288e5fec7b78efd189a4522f3ea88f26d39c8d2bfe069750985e397d2649b4e7211a88ee7fc0d24709944faff63d269e3bf7899ae92689a93512a9e111abcf97f86ebe49b4e722b227934abfc33fe0726b916af225d13fcb9f6d8a5b9e39ff03d3a8ce8a5578b8dfea4d49a892451a6f4d2aff0df7417d13375fe1aa93526a21d1008984b4bcfbadb2f22852 else (if i < 62 then 0xb2ff63d93526a5c44e22393c2674b4bcf97171c7dbc59c13835fe8e56df3ea7b86c5e96e9592d2ff64bc5cbadf2b5578c23c78238173ee82f73c783d3a97835b7fa95934abc5cbeea2d50b975e30954b499d7fb2eb74bebc737b2b25a4bc9a52e2ff64b8b8e62d729a2dbf7b5154b4bc73badd78634f65a4b8bc7397171ca73a6abc3033adb78469fb2d2f0c6a5c5c737dd347dd6db29d2ddecb8bc7397171c2b73e5e39d3dbc30317171c7934f7bf62dcf6dd29d1e1b174ec5ae39eb86e47cf780cb5cf97bee9ee5cdf29d12b50b542e52c69586e47daf1499731ba4ada5cdb9d5dd1bba256b16b4b8bcf17cbc5ae11b7837fe0e0ebce7472ba38c3278baa2d52fa674d2bfd975d0f1cdecbc97d34a675fec97171c5fd4d3746fd578d075c0f0c0becbebc7397171cc1c16cf86d9be2ef7414e8d1f74baae47de174b95bc0270f7f0dcbb43e796115b53f88e902f19f791e9223b3c220110ebfd92e2e3856ee328f9c63a081d2443c6bfc91d16a88d5e341d239e1817d880443a23578e72e2e38fed5e7f8dd3c362fb78d02e2e39cf39f1d8147f1fbe53a2fe77bef1dc8f9ef01e174b92e7b4109db515a86fa618be378e6f3d8ba717c6b8e1bfb8ca724ada7b78d02e2e38fed77dd3dd78d2e3cff7ca4df6f1d8d2a5cde4084afbc9b42b50df46052c614f194af864dd3db8bffe56443a11cbe3937538bffcaff67eee95f1c else 0x9ba9c10fd8ca57c326d8ad6736dd5ca110be1936c56b1bece79ba49ba9815717f905fd4e523e74126bfa6f0f9fd925b67e7fc2bcab326134df8def21f77f0d8bdf9c7d68c4baf3ea9fcbfd73fe069265e397d2697fae3ef3fe06926dfec7a4ebc77ef1394d24e89257f8412e89a5e7cbfc3749b1255130aff0cff810995cf93e24aa26b9ff03d140bc5c6ff55fe104fabfc37ca0125513975fe1aa89257f8412e89944f2f3ee9342617fb1ec492bfc20974fa89a44fa26579f2e2e38cda734ecbefadfc10935fec579676bc499e39cb8b8e6374f6f0c0c5c5c733cef64c04aff62bcb2dd8b5c71fe1ed264268dfe72a269e361a49b78604f49d78d86927de33fd281e183f789fa692804f2ff64bc5cba4f89a578c23c782136b9f2884f73c783d148bc1adbfd451abc5cbe5209faaf184aa271142bfd9749d134bc737b13289e451a2717fb25c5c737d13dae2e67ae6d86dcc95fe56573126b4ec937993a9f725f3a893f69416004e7792892263b96589feaa279142bfd974a278e6f626913889e450aff64b8b8e426f413be49fd4debfd7d595e392e2f1c978e774a226613c31a7b9139c27b850f3827113c8a15e39cb8b8e524ea24df6f1da514bcf7f831aa28578d074a278605f79e8028578e72e2e390a2f0293cffb2951228faa29ba53d454d3b2229b9cdf09f0e74f8c5457be7dce8a7136f429fc6e0a1e7cbaca2d3e1)))) else (if i < 69 then (if i < 66 then (if i < 64 then 0x5e7b69532f3d03495427df250244c7729762a1152bfd92e2e39099d15fe6aabc683a5493309e1817dc8a8e70542f1ce5c5c72dab4e98efed3df802679f17695213e1d35e2e55499858ec8b96e04e9d1b9c8aa812e6f84e8afe3d7c71515c7645e2174ec8ae73a21562a28e0a8e7cbdb8122a55f35e470aad1d9f86d2b25d1bc001150ae6d2a74d0a73a7cf099a8a1ad45689f499abdd3c32cfbd9e5e7962878567391fda3e4a0dcafa753f742ff5ee6256842bbcfe7489fe143a6ba4522e6744f3c2146b87de5e615e648ab452ae47f38be2f2a273a44e56c65b94e04e74b909d133414341514ee45455c15147fd45c5c72874af3d1328a14542b92bdc4ca2a1139d5c257f1e266a2a1e1448a8a3e97c3b2504e4289e5ba79ed06fea7f1ecf78833dc62929372a2c14b12814c8f77582b16297b9626529b269e5e42bcfb32bd34f665825fe8f1bf32c534f665940e1a463a45259ecfde4d6fbe8e529798692d057ba4b014abfd8f6f1dfd25a8a1455a29515ebcf97f86e9582868291166aff0cff810a514bcb9f2c055f3fe07a2d178b8dfea28d14a8b357f86f96829682d2abfc3551428a5457af3ee960295148bfd8f62851468a545922ad1668af5e7cb8b8e7328b525204f86abc73ba52bc31a7b148bc7397171cf729cf405c733d9eb619e816f7b84f873a571cf59ce9ede0d72e2e38bf885e2416f50d8b5f408ee7df81 else (if i < 65 then 0x4a13994c97fa3c69d2560a55fe7178a274b078d842cd73e5a3c6c3d16cbc14fbfd45aabc5cbe5b0abaaf184aa2cd7fb2e9582c978e6f629515e8b5455aff64b8b8e70a27494cf1a05e0a874ac7861042c173e59bc3083d168bc20577fa8b357835df2d052d5783d554592f1cee94c2bd78634f62ad1668a55e39cb8b8e7bb2571caca644e6562749619e80fe1fb1568af5e39cb8b8e6fb26c6df2e73cc95e472b9be895f1452d6c6acb95d90acce914ba5c9ce9c695fe56452ab98961a732cd2bfc3512d2a2db0d80b760302de5db97cb4d5fec6a8b345b2ff65d2e1e39bd8b2578b80b345b22dd7fb25c5c733a2692d32ff642cd5e5b55e39dd2dde18d3d8b3578e661b8061c2d978e72e2e38fe2e92d1139d2bfd8d578d074b778605f62d978e72e2e390b7ccb84fba7d9728916fd5175dd25dd91aa2e79cdf09a31755ee9c4dbd9c3955c3185b73e5d65de9f02f33d0bc0bdb4bee4cee5467bfd364e9f4bf170e0604b5fd9f0d36dcb136e9e98bde917fdd2705fbd8bb45e22f517c8bf44daff64b8b8e6709f027399792eabc683a5ebc302fb1368bb45e2f1ce5c5c7129e762f8b9d106f12f134f605ecbd35e5b55e341d2f9e1817d8bb45e22f578e72e2e38fe2c57f3e2e25e224ad4a2d7da5ecbecac8bc5e340b8b8e70c09ede1818b8b8e0a3eb70268fb786062e2e38f9dbf0270cbb1b916d6b84d0cb5e2e55499858 else 0xec8af1cd725c85269f29512f5cc302794978e763b22bce5c5fe77917d025ce7a06f2fc27c3e1a7a6898223b515ab8ec8f6bfc7dbb83bc5069d91a74066ea5ce744b99ec8f873ab0dc6b1dc6b9e9185139ee0ee202be6e1812bc72f1d9170e54e1912e15b9f2e45eabe6c11f0f2a6270bc57c72b2b9edafa7c39e8591e7e185e9cbb3c0c32d7f675e36d97a8bf7ef35c73d70ab8606fc0dbb312b8f2fc2adfc2eb9f177c26c65d8c25cc30276c971c5fe778644b92bc8e17d4feda769849ce978a1e197b64b9598776adb25cda6269a7f3a786dde5d262e2b545d54ad5a063153ab0bf5cf74f0cbc359189c2eb862f399c27c0c0a14f390baa95ab55cc689e662dfd23ec622e6662a218f429a7b1e17562b59796b94d93c36edcc4c80864f873a44cd85d69a12170b9c289733b2173ca816f41758056d02de8e2f30af3259a8b95cf7b592301717c5e49c89a785dd6c65b92e53819e44b8be4ef2e34f87c2be08afa8baa95aa30ebde4f0e5e5a2d53923155c5cce13e15f185d57b71e518d11e7cf2dc91754739d86e70abbc797f56bf878ef1755175672dd23bc7899d9d10b65f185d58ad6b1271fc5e2d764e196e3fb6187d8c27c22bf4d8938fa76d0f3bae10baf0f857c515fa45d6918775c733a245d69736f48bad2e6181cb55cec8608bac071ff7c5b77bb046b22eb738fa57987bcc940d2b8f285f15f1657968b345dd1)) else (if i < 67 then 0x9b45f1e08af822bd1748c3573c53a7211cf2d5f763feb9ee3027dd92c34f12d0364bc5f768e3e2cfac7652d39f7187187131833a462f6748c5ec7ac98c2c5b4b2f8f5a6572674d46588d5fec5cf511a8b3462abfc37ccc5fe1aa88d4652f3ee9962ed18abfd8f62351768b3462a32d194bcf97171c8476c969e05e61bab61bab2f85e1b1dc0c64e74e5e5e74e5e74e5e932c59a3157f9c5e289d3304fe10b3a3c6c219ab90ce1975f467dcd0e468e5e0e02f05157829f78d07d1a3233fbb194ae2e0ce578b97ccf11d8432aebc612ac8cae7066aff65d33899a8662f1cdee459f0c5e195c343866f382cd18a8cb46723357fb25c5c704ff3efacc6d38fd932c592fe8d7f86e525f3b4967c4cc96fed70cbe1a6f63291648cb5fec97171c35b9d09547f17c06eca47676f0c0c5c5c737d90b3e1bfe07e389899689db96bfd8f6f1a05c5c738604f6f0c0c5c5c72dc09b3ede1818b8b8e6f84e8d8c25c9736e04e8af9b2bfd8af96b9ecccd392f3dd9e74f1cb7f6bb64b9eab8e6709f0337b78d02e2e396d13dbc30317171cae88676833f1343577f633919ebc6817171c18bcf8bbe13a39d36309738d139d2e4b92bc8e71fa14e3f2b9bccfd3938fd8a57c118b51975ef2571733848bfa58a57c6e796b8e5741ca99d11e76295f1865d971c7f175c27276c862e9717984af8bb689b7d7968ca57c79b70271c09d0600b3ed9e1b else (if i < 68 then 0x6340b4f9d38f70dbbe265d8ecbe7dee9ce9195c3155cd2634f819792cdbe4afec6c76c9987a7457f98d0fbf0f81a190d1c23cb868765af22ca68e74e4fbee7db3d9e74d3b21ecd2de3f7d9e81ecd3dc4d4e23ba8c583516234bbc9a7c4ff72a469f551948cf468234d1a4bcfba65bfd8f632d19e8d0469a349194bcf97171c865ec99949a1fce93e60f2c79d781a30d3197d569ec93db95f94ecbe74fbec86af0e12da38539d3e497f92f84bc9c65f09feab234384b73834112cbfd974d6266a78e6f7232f8f7c25b86af3832d3da2591aabfd92e2e39cf865708a7dc27c39d2b8e7194e7a076f0c0c5c5c737dd39e819ef93bb7a5c642be8c1274d2fcd4917b445450f688aa0a86abfd975f8f1cdec4522b2822a82b13daff64b8b8e7382f24e3747e6778a8ad578d0748b78605f62b1114bc7397171cf3ab422c5456abc0bee92ef0ea9ec4b2f04117171cde4bc69efcef076dede5684e88a8ad8c25c9736dd3a2bc4366724afa97c7150ae2fbe96c04f2a791989e06b55b91ae97f55c4d80c302a8d65fe73a6bbc67fb1ae8d65fec97171c5f0f69afa7c2c8ed9e74fbe13f6a72d7fd51436733848cca7bee72aae71a25ce54449d1f6516cba760bdf79f13fce7184fbea72dc11dc28de544e8e749368e4b9bfa7c362587aff47e3a31788d6af74d5df28afed7084f87df0d6ab8bf8b154d252327695691ad7736ef929230 else 0x9706b73e2fa30e7919bf25fcfe66c2ac1b2793a22455e57b35f0bc3b3d9aff01b3f08ccef024a9ec9c9c2360cdd99b49799f136c29372765f3edf9dbef199d64cde7db379ef2ef3b2630fadf2673376f237751dbdc3b337a75837d19ee31a4e0b7b972f211928d3579f7e3176f232b77cbb861679db7b0c2e19dd3846ca37dec6c22451b28cc46f237d1c0bcf97171c8496c9b3e17f20bfd861ef24c2386ead86eacbfc0526fec7c45af2c5f0b97fef3ae4466f0e07061b4f81b7de670a72dfec178b870ee14f0a78607186271597cbe37af87cbb2f9772e1b688bee06e279776363b81c69e5dd8d8ea4e4fc8e5d9fe4b37b2495aaa8d84702ff39d36499a9e33fdc8dae1b7c38b871f0d8e706d236d1c48e346c2ff64b8b8e733677184e66da57965578d074dc78605f63691b6bc7397171c9ccdb4e5d57817dd370993278754f7236b86df383691b6bc1045c5c737ca579b2f10dc6a9717f00247988afa062f61d38a2ec9c79fcfe3d9dfc7f336df5588bfce7515e33fd8da588bfd92e2e39cd1438426abc683a6dbc302fb1b4bc7397171c6274bdf8f1328f2099c7b273bf977145d390db79e89fbec9b9a0e1140ecf6633b46cf6636f861d332852fe0e9d63819e5a6f143dfac698c4a0da4705061b547022811c147f9ce98a28178cff636918f41408da463a3117fb25c5c739c2143998a9f36557860674db2678278469))) else (if i < 72 then (if i < 70 then 0xfb9189c36b9c1888da5e18d4b8b8e099ef323c523e5e7d49b77c9dd3e470e1c0d57f807817dd384993278754f7236b8707383691c0bc1045c5c7379b6e97f099d34eff8379e34b8f75e49e6e870e8e671a76e28c3af638918ebc6817171c86468f6f0c0c5c5c71e47bf1a1c79d2bfa6a77f84fe7ab6d39021cda399ce9b7c7375b48e6eb69f3b808aa5ccee171416cd084f873a785ebe38c3471be73ff17af9c2dfd9c1e7cbef7df895613e19d1ccb94bfd1be0d139c65bb4cc4f62e11cc8cb5fe717171c95e73dbc6817171cc289a4b9c2e29dbc6817171c85cf6f0c0c5c5c71ef2f87bccc44ecf3a57c5b1ab6d39f4f2fce9b3d9af173a14aff0d51d04cd58e5d09133439869abfd8b87473a063538d92e2f2b8f573898e139d3a746e08ee16cf984e8e396bfd96396bcb5c874e9af0c0b5e39d8e5d092ff62e09fe18ddc8ea448d9ad9b9bcdad392363bc34f4f7344d911d61cd5e9d793c3a68d7968e75717338489ba2f8ddb89cf3b17c5ce83951fc5f1b20fb98427970e6af6e2fe2c71f0a6657c6b121d4b839b9f166dfb31d2af8f41e7a797bfd8f2ecc9c4bfd1c29c4df0c657c11ccae4e8e5e3b1d47cbbfc6a9c301fd9bcf5e55813813e1c738733ce8152f184f869cb5f18732fe145ea26f86cf3e1ea89c9c9796f1ecfb6fe725f748c5b8c2becf4462dc6157c4aac9cf4079ee1ebfd1f0a7c97df4c6e32b827f86 else (if i < 71 then 0xe230af498fd9bcf351928c2bae390cad937467d17f803ca316c30ade5f5f853b31b9c27fbb1b88c5d0795fe717171ce7dc6123174f6f1a05c5c72462eaede05f2e2e39be5231707baea9733a6de193cbe8185dc5f5a76faf8590d0d07209d7663174f927b8b4e1b6d3ec47b1c68c5d22757f9c5c5c739c2462e076f0c0c5c5c733c8a7615ef596a0f2fdf479e17ddbcdc09d98c5c1b18b630ab948c5c1b6973c9c9a721cef3dae8d0741491b9c31748c2d23991cf4ec73239d18ba461691cc8e7a3fce2e2e382eb9efbe11a7a230b057c7b1859dc3028f1637dfbfa46169f1d8a6c49733a05ad1fc5cf8f1cbb1488ea2e39b689199515359185a2668155f66be7af39d118b6a1fe7f4de00089fedbde7c4ff579db7973a5b4ececf47c3efb4741834c3c34f0d17269f181ccdab36e316a30aa26eb5983ea8ae499a862f50ee32717f33eff9d3c6f11dc30bbcd34389941853a705d70b04607390afd92c45dd2c97943fd99bb97b36c30ac26ed924ab2f27739b2f7184b37489bd2bcb1cae52bcd9c18b6a613b318ba73a5cf729d9b826ed8c27dc99ba73a579638bfc28aeec3a767a3cba9a04f230ae26ef9de265739c2b9489bc5738e12f998c064309fd98a9a337004de238bdf9438f5342fe1f8954e9622275133572bc684f0db44ce973cead22d173dedb4b9421237517ae778995fc80a9ee24d69a0557c92570a9e66e91 else 0x377afea8ba5ce70ae5226f6b877659b819e05bce2f995c056d17be3a548bad2e53beb54658badee79ba7662cd1c68baab93a2e1bb97f33ef184eabf84c5dfa683e3e88b0e1ad466e9185a4ef41acb9cdf00bcf613ce0aeec210aaa1fca81428c2de26ee35972144bfc039ce428784cf72269d2795c5e46bc92bba3eb662991ad572145a2e7bd5a14e361717df257a0aaa54571328295196b9f29a725e5be7bc226d5f589fbb36a316a30aa26ea2d6bddbd2bc8458a34d18c8c0571739f489fb09bb39227ed9d3639c913f61856717d02d7a16227e830aa2d6b0b2ceff7e2d6ae712d34f844fe6afbc4fe918b7137716b7b695e2664cef7fdf62c7858ab8e7384b9231299e05bce0a8ef32913fa44debcf475c73ddc2ad913fb84ddec738f75f32b2a405cd39ca15827e40e0c5ec72a16427f0462e1b9cf4a85a89fca717bbcd31a8b8f3ca8dd13f2266ea71797e3a542e860d451bcf6abdc27c227e7abe189fc1705473cd36c3cf6342fe1fcdd281a471befd71e41ef1a5030571fdb4f9e9c979eafbc4fe966e91857f7fc29185cb8e0c3e5f33dc04e517be3d3e113f9abef13fa462e9ecdcb9ce12e6109db25f0c62efedc160c8c5def7db0797d7d22d742fbc4fe966e918ba4616916b75c739bbc38ca571cdb74b835bb084ed92f8631778c2deb8e3c8859f79842744fe08c2de26ee2d75b82dbbdc843bc6e84409f908c2d)) else (if i < 74 then (if i < 73 then 0xee73c685209fc266e10c2dce3dd7927bba45e272d2b8f205f7bef8548a4a15e82aa82b55f07566c4e4bcb44da3095e44beb11c89f59a8c546122d55c95f00475062d061505ad052f42972451599a8b5657de23a831516aae79e9c979e8c2baf2c5f788ea89fa8c546122d55c16fcf7f6518205257c811da9e5fca1392fe3579b2f8623b4c11145cf2fafa725e7abcb17de23aacda8c5a8b5657c316ae109df25f0df3c522f7df07957be916b45f788ea89fa8c5a8c2a8b55706cf7984e4bf8d5f0c4fe9185716acaf902d682fb9f3deefb56e2876807262f5d468935b3c59da689470a5ab228b9c144bc104e9564c993c3cdfb22cc85122a978208b8b8e5376f94d1f75b374e928fb22cc8512f04117171c79e6374f6f0eaa5c5c71fd64f6459939eca3d3974d8b8e3cf37ca7b5ff437f4936a4ca8a2af6291c6524dd2e6dbab91728bfc22fe6b8b37facf06751736ed67b26a5c5e39cb8b8e3e7e329ede1818b8b8e4f645f04e7aef8c9171b1b5fc1f16779cbcbf4ddd57b2e2f1a05c5c73559733a3d77cb8b77ff3964ca936a45b67476bc706be10f45ffc17fbdc63fc916d9d1dfc88922d3dc65c10fd8911f525a5f0d86ff250d9c7c8b6ce8ef8f4b8bfa9a6dd49797c75e59a92fba933bbfa7df7784a5cd44437af864ca2653d78f1e28fe19e60bcb37f4f2eef094b9e652e355ac77ff250d9a645b63dc62369d466b017 else 0xc326d1ab4d578f488793f6f02f97171c7f0dbe53dd754b8f30dfd2c393edeed8727f3297351044025ca087b2653f92849ec7398f49433843e7395f0a3a7994943c113315c5fc46a0e88e57e60d7d2b65caf9fa2b57367339c1799e96df879776bf9726a5a5fec97171cd98925796b2a96fcf6f1ce5c5c72674f3b7b5c5c7274d717f0d9a5ab4e48b86339e79d5339e340b1db13513578e72e2e394e5c45e0ced536de1818b1d9352d2f0c6a5c5c70a8ef677922d9a2f052bad69b129a64d7194aff47dbc6817171cb6ecb170efba48ba32e7c3a7cbaa457195d972bcfd7fa36253b22c89e01838caeca8baacaf9fe3cece70d3f0b565b4ffaae39cfa4afbfb78d02e2e389ab579e55bfa69f22ea83d4ffadba3b92e6cc4babcb57c2b7e755e7fdbc303171fd62e39aaef9ce6ce57acafe008b876d9dbc6817171cc72e7b786062e2e38ffcaf95bfe57f8a22d9736df32b8737d77e54e8f3cee1bf077ab657f01e7f4de399ebaadb4ffaabcd73fcad5ee67c6bfcdb572e8738d5d6c4b57ebc43dc14ef3e9cec2bef626872994e76392e2fe4179fcf85ab82e696df72c4db55ce7d2c4c1725ceb7658923aae3574f294b9de7f3e326b6e86e62df3972b9cf3d0c9ab85eecadffe57cfb1de3b1cd5b312c54b116dcfa4afbdaba189a1c9717f3054eaf84e53bceee1bc8cb481e7ebfa05e7ef2ad3fe461696aed2d6f22db9f4b570) else (if i < 75 then 0x5c2d7779d5c375a7f59f6dcf0ecec2e6922d0b9d9d5dd3b2b2e3c42299ff245b73e973d7f95fc0785abb589b48b6e7d2c4c1717fc7973f95fecc8b45e2caf959b815363a4a9836d9efdce0e8bad773ce0e63e4aa56cb95d784f38117e01ccfff95fc02fe499497d798573fe57f524a5fdc3fcaea2589f57e7dc50583ab3422b3916b6cb4cc1d3c8cb0ae252ff38bc513a16f1b05be1d73ecb78d87a68af053d33e07d3d323e4f09415e2e499ecaa689297fb258ef232c94852734a0bfd92e2e38f29f4173832db6ed8764a5e39cb8b8e6339ede1818b8b8e6ff922eec2f97354cb9c9f55c730aeb90573cdb7fc9175617cb9f68ce4855095422eec2bdb25e21b5f8b1a2fee17f22f27b30a5e69eb8ce571cdff245d1c36eb0be5cb3252f34d55e79bfe48b6e1b7585f2e7b0b54b9665042a9fd7e2d28bf9ab217a73919747e0d1f7dce395e8bfcce6f98bcb59257544092939aff64b1d929282734f08805fec97171c134e1d3b597a73b04feaa7477234783d11ef9c9cbcf17df39cae95bc339bfa72495522ee9f0b84ae7cb5f034f3f9f065e0f96d440bc68163b252784402f1ce5c5c717f2146d1a69529f0cd189e73b6ab85ca612ee7279edbb9ca73cf712734ff9f0e78ad1de45dd196e3479e6c5aa6738a4735c97354dbb3916b5cbe1d47e1cf1533d070ee1bc234fb07971c4ced9cf872e9f5c7021a7e7c2b8e3ca65fc else 0x32e39fcaf2ec2d5c972bfdb395fda4faa67c02e59e747ae5ffb6a95c7f09c346f5cbd5afdbeef5cbc3fd73a1e211c3467e9b319abcd18381fc09e16678a45d0b95f8ab76ce657336eabd6723d0e74ece6e1adbc6817171ce7335d37fc7664916d4eb494efcaf535bbfa533148b65c836e6771597f9edb74d9ce5e78ba797c37c67af793171e5c5ceb2d7ee7268cb59796bfd896b5d7e2dea15c459038c8672cb5bdcc397924e3c2a6984a56d8e2672f81a52657f6ce7a7677393e12d6d22f8070a0e3dca52e057323bad1e77ce4f0d8322fc039c35797386e6f245f8073bcfe79e865c48be01c5fc857392e2e1aeb2e72d3337a7c364a4b9b325caf7529731e1334fb76cbe645ad57c04cd596bfccf0e4cdabfd895b496b4df638b562b588b65c4ced9ce5e596b6916d4fcf85790116defe7c3ce0bc59d7c55f01e538103e532518c0b5bc8b6ae725ac122db491f3ce0bc5c591bc8b6f493256d6be22648862e90ada5ada45b2e2f97cfe57c922d9e7615dce62c911dcf958ce42a6645b73be579b056295ecf235fc06ab2be22648b2d7191cf959fca6612fe184dd972b9c89bb7b9ca67c2afe5d71fe56cf3a3bcbe50960e215b2dc5fe9fb960eb2b789725ce1a37796bfde6747af699f76be770d1bbf55e43cfa452e92d684cc57031c656739d8999ae3cfdffba5c2b761d673cf62f3c572b959cb9d0d95f128cf091642e73))))) else (if i < 89 then (if i < 82 then (if i < 79 then (if i < 77 then 0x99d15f2b1eb395f132d789ad8e717c4f5cfe57f2d6caca4cb8f3f5e7ef2a9a310095b4afe1ecbd645aa9940a4acae3c93d64ad60a4d6ae3e46795bfe4d7635aff2cffd5aace48b5aae3e46757f392149595c8ecc95cafc5cafa9f23de547cae3fcaea102cd5f73069e285eb3a29989e09dcc8f1cc93673808eecf159bddb35124bfd92e2e391397f994ca5447bc68163b22c88472f1ce5c5c730e9e7ac5447bc68163b11cbc7397171ce3db48fd2bc5caaac117c038be37224dd2e6fe94c89e08ea91772e4261c11dcf9722495f367274c472b9e88f9d3d3ca49f1c5ec8b22124bc7397171ce3c281dbd2e32a8f29f5fe7274c8bbb9fcf85c849db6b9ce69cfc7e48ba17f6ebe57fc653cf7542bee7f92f126bb9d3656dd3d3cf12aac11640e73e9ceccec73194af183cec72595f4ce71e4ccc5e7fca53a6b6c7385d2e5b72678d6577709bf0d9b2be9f9c3841ce64ee97178aaf1e9d1f0b8bfdeb2a9eb3a6bc5c5c3657c5db2be032b57813f67a6c1dc266dd917084f2b4c9ff517171c65732a8f29f44fce9b0769f970db5ff5595f1195225c0844f73e571e9657c139b653e2132be0265195460a2655c7924ae6a3b862abf3ee10e8553485e729c8ff7ef0915e75e522070bcc9f59fbaa280fc8875fe7163b3f221d13c89f5fec97171c793f0ca91174e75e57ff32217511837d78892c767e443a22d789a2e2e38fcfe777d else (if i < 78 then 0x53c373722eee1b83774d13e0ffa707979f9e0ff0e707989fab5110f1a058ec8b847e595e4843af1ce5c5c7339659ee8bf9f9e19596229cb12cafed979f672fe7248bbb6ca9ad7f92c3e725ca6b973fd2fcfe725feb995aacf55e15916cb99d1de5c8aea70d1bbcbe3d2ca977bf71a2ed979e9f0ae38caa5b23fbb65367aa916794dcb600a8767fceaacac822d9725c97257fd179791347bffe7c2cafca5cf3d2e4af99962b15fcfcaff28bcfa9ffe6cc8b65ce3d2e6d94d9917de4db395fc7675772ca9732a274e32a73c7e2932a380e71caeda2b2a7e73a452d564722bcb4e2857649c95f013282028b9a8c5184afcfb986b568c1a05533422f59f044c9c922a6ddda559337edeed869b701aabfce2e2e399739245c3ede340b8b8e3cf96944d98e05e7cf29fe53221c45dcb9b658d69916695fd5ce4ae3c9fd6227869c136fa5657e1766dc2657c93c6817171c5b12cc63b15a3cb6bcfce4bfef9c936fb54cd5dbc6817171ce195eb234286df03cebed3309e224b8b8e65c8d0a76f02f97171c7f0af2f97edf57aca6631b7d2f3ac8bb8e3d97299fb9c37989696d98e27ce57a794f3adcb3ebcfd66ab2b69b74880d554401a64590391e95595f4e6dde203d2d1d0e22c85c36d2cc72a99cbf9f5e7d9fc9b65bcf431a8b873e5fc832b27d63fd7f9910183a699e05c655d7f1e67a7ae1d2cafa636ef4ca38bf99e3dca4bfe8 else 0x71ca972595225fe178f7ace888097391d0e2ff0be72bd6745c84039eb088731e3bbab3e24db75f01328caa1b68727fce8f5b379f3ca65e786b74fd67d6116be2a654db5396a95f2595760ef95f11330bcf49b70d7c465601c97904af9126dc9393a84609b57e7dc4c58942d51834fa2eab2be01b7491357aaff3244a59caf886d96913228c8b6cfe48b65f25e7cb493c652595cf3e794eab26dc17195227f1f8f6ab2be23844a5b2642fe3ebe373a8922d55f8a942b504cd0e54cd9a5dcb2bceb2b6880da22f6d55822c81c9657c0b2a5a20305cb39657af1013311797ceb717f8f4ccfd33cabf9f5e7dd69d354f3adcb76aa445e2f3adc117835d5d6acb2bd7b2b7880de22f05ccb97397d9c88b91b87d7ad7e39522027e22e46e1fe8bfa0eb6e3bd95ebd95bc406f657e139671e62027ecafdd7178ba698a17865772203788bde45903922030dcd314cafead7f0f8eb52e57ad7722033dccb973518c2955f9f73012f50b943650f746250994cd04a5795b2b6913688bdac8a3c8a57f99656f2260ffeea95fe6595bc45e08bfb1ad99d4452bafb0e9408a346877a3029abe13b0a531b161bbacd0b3f66859e85365e6da5bebfc2a17c2e8762178ed9a178542cbd976a14f10b23450b2d0bfde87217d8e87aa14f3cc10be1b66bf8faabfeb210b8576ccb89717c25e54852aeb610bdf2fefb937497883210b9f7c15f90bdf2f)) else (if i < 80 then 0xef9fc447d69f8bf1e7abfc2ddfcfe7fc4803daf84bcaa3f28dfe6aa9d13a2e425cfbdeabc5c1728bf9e7bdbfdfd19f57c2429575fc744e8a1491fc469268f2bcf50be16efa428b3e99792f27744caf84bca90a551be6be35a79e423d3b0b89fd5fe150be17d4d89b12ba25935abca90a5554e89d13da7d4bcbe1210842e38fa6cb62723750b26bfd46fd3fa942be5762f8da9d4bfbad1dced4bccf1bf967707adc5b7e750be9ed32e26c5e7cbfc3217c347c173908f4fa5e2e285171f52e26c4f2aff0c85f0d54b89ad3baf3e421085c710b6e0dd09d4bfbadcec0e70cf334dfe7178a2214513eed78d87a7c2f053d0a0a7fa9dd5e2e485172aa6b4d8bfd9210842e388583be89e70421736e64a112fa1fc3f383c4b571c7caadd9a75285f0dca583b65a17e9a144479490b0f6c90842171c66b8a72250bec676e5a10b8e6fc0942fde4239e46d7c04e4e196bc5caaa108439cdf48c302794978e763b228439c9f9025cdf09c942fb1a3428b91dea842e73a38512851ce717cdc30279efd37a1473908710a24277e7cb93da844e4ea50b2d7c742173dbe34e5e4f0e7f75cf9fe5f0cb4296eedf5a7d4d8a145c971c9a7fd743b70d7e9a5085c710b14d7cf8bbe1393cf90b1d085ce6fc4618128598b8e2144876e04bcda669fdb4a163be62e39cdfc0ff5984276901a7528582be21aea77ad74eecb42f06bcbd087212f949ac9 else (if i < 81 then 0x5f2cef45c717c5e44e2250a5abe5336a858ee67812bc8508710bd62f92842e6fe9d4bfba35d4ef53fd5085cc2aed7f0fca2bf8f42376cc3f9f3ff2162af8af8b2cda09ba2113a97f74f886b5085c739a7679d63453c5cee10ddcff49877083fd278b76743b3649c5fc868281e45c39fe432e87cf1eb250a148579f6ea73d8bcf62f7145033d22bd23128f61fcf762e1bd45cf72ee1bc7cfa37cac673cc3d148281f51408a357f8642f86aa6b44fa28979f210842e38236857e7dfc5d813948eaca04eea799420feb7d44fabc5110a2895446a2817fb2421085c738513a84708d7994184fbeabc1504282a15446aff8c27de753c7390842171cf6472272dfc3e1bb0eed0171c942171c97f8f5c71fc86fa257c5e7c236a842e2ff0f2844be87f0f2b8e3e5564769c7f67a39fee2813bef5fe1b4d7f9ce55f1cbe1a6e196851595fec5085c710b077513894397fb2140af2daaf1a0421085c71fc5e250a2746cd7fb142171c42c5de5184e8a10b9ce8852392845084e8a1642ff62be5ae4eccf7442ca145cf931f997b695c42f0f2e7a28f6cbdfae2f2d11b4e707fac9e15678c842e39bfa72d790af82236a28aa842e6e84e5af8ce217e36ea257c6145571fc5a162af8b2bcb450284428657c17c411aae39cf9e75c219d0f84ff49c21bb9fe93811c19d144a3852e829857bc76c797ec94f90a85e57ce35fe82a5e45c7b8750f else 0xe3dc3acf8773d8014bcbcf90a7de3142efa17914f128bf0a50be7b029a157c297aa8a7454228579f210842e390a2d929b2d0a45baa42f8042c2e2546cfdf038770ecb7c214a8a77d452a2955e28885144ab229f8fb47053be68e15678cff6484210b8e1739f7fb7f69d9bcf7257f4f43f0f13ef9f7982e3885825b77507b5fc5d084e8be64eccf34737436d1c2acf1b087386de8dca14a145cf53cf0b52bf89f1af8884391f593e70b457cb5c71728141a7528582f8884429b244cd10b19f2dc942c37399359e7429dc0a8dc20ff499d1c219d15f7083fd267479fe10c9d4fa2a6797e8ecf77bcff24f4af2b4295d9f9815fb876ea69d90e5dc9f7a7c955d0a6657ed342959eba9f2e772e5e5a8450c29153c842e390aadc55ab668585b3c9d495ec8538e14eea7973fb4f2567e14bfd68aaee14e9d5154bfce210842e39ccabc853161a85bd7df8a204ceda5085c738512842e388575e56be1efa24af6423695ba76792bfa7155dba9b3a76ef97210bfc35093884388582657cc27752bfd9639684383a2857ee4e644eea5c42c5dfd334685f0c2b2a842e6e84f685f64e79a25c5f1657d485f6484382b39f164caa111cd3922ab90b057c14217354574e82c10a7a85ecf6fd8d3f5285938f2f2242dda2f22dbfbe343e453a2a2fe258b379e7bba59e461e851335e75e7d0a6657e3d34338545e457f0b0e5c5c72276d7dfd9b))) else (if i < 85 then (if i < 83 then 0xfd7217c021612146db64b01554d4e4afea051510a71a97f90e1d962a2dc0ab4f9f2bf2f29cf794f3df811e3b0a7aef5e14bfd69eba3ec55738842e39ccabc8531f303dd0afcfe3f7ca45460a10b9b72a66bf5c151dc5f9a6b2cb68d659ec9f25a229bb52f10816341654166a10b8e7084e8f9a375fcf9085c71ee8524db08590b0775fcf9ce12859e7438b9cf65f86e3fbafdbc2c142debef7dfbfa6c52befb14a160a10b885830b4d1f1d8a571cf309d1c72d0b1971c42f1657e5e5a28ddb44bca8585667275285882ab854590b05f1171ce7cf3adbd5fe1cbf9779d1ebb83ec3773fd274a4855e4af2b4295e3e28b97d828ae2a2a2b6b5fd0e3dd9caa842fe65791a10e47e2f8628ac2b6dc29aa2adcefddb2eb8e73e4298e308566a57ca15ba571c5fe14dcf177e9d48adbeebd0873842456ec421cae52e2f99e6e9133519ea10e4899a38bf99a756913f5717f462b75c8adba114935a750b142f9a5f08585171cccb1095f2456e85c73090b26167cf62d7900adaae39cf62e16a2b6a85e1dc15b55f7f22d8257c261d50b05c9733a25876729b25c5f0d085cf96f285acb971455151515b51475421739f214c61705cb2e398c2454695c717f85e52915182e71aa5cae12858a5cd22a348add2e217c2aff0afe3e5c147dc7a50b78adb8a3ba10e3dd7cc42ccdb042f0ebf879145515b7421c1455f3d285bcb9a4545d085c7 else (if i < 84 then 0xffd4ca4b9a571c5fe417cc42cc914165c42debef7df26ba30e82d688444442d6fb0ae9711448a85085c7343b1f033fe3cf20e1cfe117dfc39f76a7cc32f8779865d0fd4e5afe01fc865f1e3bb9be3f9a29b846afbb876a5fc2702036a72f323bbe03cd17dabe0702876a78f67f32e3cd17dbe68ae1a97f94cbe3d40a3f7f0e7f09c39fc2574f2870ef78dbfa73fca5b70ef25ca3873f84df0171416b414e9e95c62f2ddb00e5750b9f759d1ce546d9afebf9c3868b558aaf1417fb2421085c73df4affe0bff6affdab8e2f16edbd39f0aca2ffdabff6b911b2d7fde71717f84429e04b47dce8afe4dcaeb95fd52e38b9efbb95e260e2ff5f97c3b757a3a2282baa0ab39af2b6685f30bfafe707f4abcce9fcec78a22e38853cc1b1e5f357f9a5c710bc66f9caff8bab672d7f9a7f274fff85332814728f6f63c57e5fc313772fe237f59ce8affda85e1d0842f3d3b7d0b2908dbc858d670450bc7a10e2ff09659ddce8e4afebe8c272f9c0275b46ce155e7d2bc50b3b0e884ef5c73194af053571c5fe8a72dc5cec42d17962e77bbe50bc904e0b885e42b9c84e1b8b965adfce5d8eb1c13626d908e7d2c3c709d0e6329725c26f2f3f7957aff213b508e7d2e6eabb5f333dd6bb4eae33fe508e7d2e41f421cfd7c87c8fe57f241382843cc0369b0ce2e285cfbbc5b1eb3bbdfe0f274d7f9bdda26eb33daf4299a10b8e09879 else 0xf4a17cc8b6c7aaf1a0421085c7063a853edaddd2bc5c9a3a908710b197c6e574b91ea851722e51085c72874e5e4e9a10b874e7c911d4f542c4dfd2842e6e90b776dd28450e95beab97ae3fecfaeef968c8f8e87a3b79085c71fd3a14b10bc821799ddf43a5a3e8f9e868521e32fe72f4d08f58ddc2d710be439cc59aff12be5671dd5f5ebe2fb9ddfa9d3d3dd7b46c8438b709aa7acaff3793a6e4e4e5e5cb99c7457f1939d9672e7891fc79792489cb2f3f9d135a85e1dcf933e39bd0b016d56396c37c4b1c74b210b8b73ca78fce8ad28e702bef421fc8facaff36bc5c4afb50842c6942c45a4474de842e4a17c52fe19739f4a1628b6dae3cbeb978e73e42cacec71e7e85f7cffdc74ee3de3f59d1710b2b9cc59b63a79c786f948853f79578e5fca6eb34ce9a5087974a1085278f55a922812ba842e5126f609d148bee5a9eb3bbf456c4c9dd6738210b8e214f979f6ec6942171cda52e95ffc178892f11268ea421ce574b922928842e392b4dd085c9d17f83363e61a968a8538973759ebc2bb3e701477cf6becf9f6de79d3fd6a10b8e75db39f64b0eabe1f3870d0ecd0bda73c568d90870f2f2290a57c9b368cf1cdda06aab7a142173e52ceef42c026eacb3655085ce7d2b8e1b3b8f4eef3659cf3579e5a885e6979fbcab6ca5fca0a3aa112f2fd5b28580f86b509b442170ca8a4ee3d2f9284384da214dde4ae71e)) else (if i < 87 then (if i < 86 then 0xd179d9372e87ad83c39fe95f17cf70ef75937b61cc285f4ed9d0512fe54662331142a10b8e4a10b8e6d28b4af01e17826cbc5597801955ce574b922877a10e6a8a29d05273295d92853e4280492291146faa141505c710be08d9c85e3dfe037f4ca17fda11cfb847aed9d05273295d96be50a4451ad1a38bff07294b8b928588858e286a6caa10e70ed1cddbdf3b627d5f096a6aa61aa16250e9dbee2df25aaff2bfcda1624b885fbebe3216365f1ed1e1ddec388b6ad4f59d15fc9a10e4b99743f61b87964cab9c3b3fd87d2d42dab9b113ebe06adf59d142f6cfe4d0842f0cbf8642c87356c7f214c90bd54a16439a0a035af3be0516dd5e1db132f3f5085eb7bcc39ff556f15c3b38ee8ec7757b1f1f129030ece2f95874f0ef5143c4df27b0510a850b9f715e826a9ebdce4af864dd426b554d8f1adcbcb8afc84391b026b05ce7d285f32be509ac8f1a10b8e217b4393c7a49b28dd8ae4b9e72a44d62391e626be95c95ce94b3557ca429b89af4b55c42f825c5e7dd9d6bbbfa544b46464dc226cdd08716dab829390bc87a2a756ca1603e1ad4135442215a858ab5508f3d28588f92b61210e6f909aa4a16239a9942c45a8e3ca9aba10a6d8fead97c9135812e2179242c2d5a7dae856f3753944da2f24e3d4d79fbe1217c067fc7b53c389b479dbe5652d38f6a7cc7cf63cbe02fe4760b615aa173ee09a09aa742b545 else 0xc48adae4af385f0c50e9f12e56e5a8bcb9c143d0ba15bbc6f2be50bb6870b844d64b9662c55e7cd1d54a96160adbf9e2f0d89a1cbcfa15c858ce2e6a8b1fe7444d79342c0143a450eaf5e7d2858a2871f3b1c143eec27bcf48a1c114390e2dd2853e85921620a1de287d2a10e214f979f3ca7f42c4a05cfdf584f13760a372f1c5135cfe1f4459d16d84dc0e856c1482a942e5a87a44d5050d05bb28580f8626b4b9c3b3fd4e8e8ea747dec0e87dfbd271da216b27d4ec15685cb509b41434d5b265d226b1d724cbad0be9d0bc363fb0e6156ad2226c897fbb2d3b0db3dab6696e82873787689b29b137285c23a8286928589b1132ad468b462d116b9abcb6292f8a4dd62875a14d505717360485b285cfb8ab4131413541614d0d6e1cbedcff2d7fd3f3753a4f2d81db9b97fbcbd7fb04295be50b3a6a3738765aff6085ea7fdbd97c79fd86c3b586a173ec3a504d505450269a110d6be0956813417146ad04d21aeaf8765ce477f8bd50bdebe8429f0d24f8d19d38231d0b1f7bd767d6d011e1e9c27d1e3dcfdd6287c908f7c11e1ec76c91e113da1fe372fd9264230b4d0bd0214d7457f4e85f33a285f33e39dd88e5026b78de7e85f013a285e11cb054ed1428ac7e261373466e44c2261372f84852a0895692b0dc9b979ea17c2847c2e99b91308984dc8ab5f09795214a82255e8995fe150be17d4dc9b9130af2a42950) else (if i < 88 then 0x40842e3885a57d36bbf4e42669fc634959f18e7b8c09868c4c226179a217b008f61a4b17f9b428a184450f4c4c2261160bcf97f8642f8608f86f44caf171428b8fa89857f8642f86081085c710b6afb6926427250be490bd13e2e8d74040842e38f874252f30d179838f918962134fe4847a27c5e1da347bbb3dc51e4610210b8e098e7f11be534f847c0a119dd2e0448df23796812bef5f1c5851085c916147245851c08f53b6e95e56f2a422657f050b57c51308b0571c673453e16fb35fd4efe5fecac171823ecbc211b97f855e55e15fd38463af6b69f77e7a3d7cf21d7b175f2f3d081085c70854dcc3d3a2be0db4af3ef02ed7d0bc845d3eabc5110a28810210b8e565d84aff63a2bcb1085c737ca50808f9dde5e04a1783f1aff62bcb39f211ce485120f25e842fb53e15e7baff9c17feb081085c728510bf7d0fe1f9c1c7cada6069aff52be2210e6e84db72f96b8e15d5ca1d1b0bcf7c6f88846e304257fb07cb421c42f0dca8979138e73e5fe0840bb882779ee10e10b7abef747080bced25ece4a17a9f7fba21050ed746c98411e43457958c1e42956705f1f7477475fd1db4e4ebd8b42909a1b5d303869085e1fcf9bbb86f1f72a50bd99a382042171c1954ddd3e3a3429f68d1af21b782042171c5f17dc26da50a39885f63a36d2b8e2f8efe759dcfbe930c27450a7ba39c2da50a267af6ec2042171cdc6222 else 0x50bc8e83150a56311081085c735d13ca95e56fe202042171c5fc58c3e7f22f95b4c4d3eff38a140a0f1a17c32f881039998a136dc85f64be5840b8e2f2c42f51ca8dd086368af96b8e195b68942fb2081c42f815fe079513a285f62e4b8118ab9bfa6c5211e1fc6f88853d08108ce134e1217d8394e64eee428e6382499dd09f1b8852442c5187cf8bbaea14f082f134e7cbe57085bdcf97f77c216f7a734e4a17a9c79e4211e485e3b249f2878c2325f26dc0d1d4844afc2bfc07868f1873e0890a14850a7de7d0bcb9bb8d08bcaca10b8e0a9a66e9d39285102f1a148823c96ba68d0bec82042171c42bed8484783f0eba5c42f83c652851cd7043a2f39f7ed2234f8fc611e9c23057f8608108710b04e0c8463210e72a25c42c5def1d3629d9a17c3040842e6709188a17d9210e2f2c253b689dd4db738118221f9f176d13a2102101186f9743a767a93472160a10b9ba136dc858c85211589c39f0facb9d9afea423274d0bf7f760a14730235a16b5f6196e10210e478eccd145e2e5a743d0bc2046021602f8665b040842e399ba7484602f8665b2e398910031542f16bf9f42cbae12be5196ab8e087eddd3b35fe490b00cb608108724cb4421c3472f8a11bd0b7afbf9427c6119e85215f0820724207250a68e2161a10b9f74ce4a17a9b044742cea310fc119c85ad7d62f2e65a840842e42210b005e50cb4081cddd36)))) else (if i < 95 then (if i < 92 then (if i < 90 then 0x3c23c5af802f2c65b210e48bca3936d3922f2865a3821f895c11bd0b7befdb094290af21185508108dd44af2c185691854994295af3408c17c1d58889c942f52684caafadf633917899542172154f86cea210b8e67d3ae95e5abe03e1b3a82f288439595a12be2be5339421c08f06fe1fdc257c57ca178b82b39fc3cbc81c97ca672e1a3a9e932d1f08cab9ae113df24cb4705e211b5f6b9a0ad5e505d4ef4ce15dc2f3af5f371a3dc17f11c3b7471a36f506f7bf747746bbb73e077c095db6fe1d8d1aff386f878f384e70d7fe1e58de35fec287afe1c40ab8e21f2676814372be22162651d130a14f2977ffe7257c55fc1a10b92e4b928452417995cca4c8b057c34cb6258f9a342171c4cec4c3fab677633f8d7f0c9967f06b8f999f4bfe73fe2b82c39fd0b899c99a1fca3e4e51d166a161af866ea0b0a361caef168a160881a0c2a3628cfa332945432ac8b657dc8745f6fac88d57cfd143af87536d9ce0842e38befdbd2bff82f1125e2241038858dcae97250a22410210e74829d15e22da21180bfaf9702070ece6f7d3a2118abc50971cae52e6ee9b6c081c42f1e76e5fe1e5c5cfe7457cf42c0f1f38db67380408466f7d3a21038bcb17f17bba57f316d88438bf26a76e103cf2a5e55b3212be1e58ba6b1effce8a11bba5ccb176af8a9ba0d54f23df2b0c5eabe12fbd8eaf3d43a509e58be50e8be0b8f95962fd5 else (if i < 91 then 0xf0bb3ad33e9089938b89dbb56e595d43a2fbd79ee51f180aff616ffd227457f00bf9299734360562bfc1be5f8fdf50870ee576dca08882b2745a94fc934510f072bac5e285b97dc2615f70557ef6d39dd84859e85814685172d56c7210b8cfed9ce8a1799b6c5e72842e2f2d5f2bdfca17f37382e2f98f29a7e50f72178042259ff46843f91ef4eda10bda2fed35e8c85cbfc16ceda10b2023e9b37be9942c5d766aae2f2c5fc794346ee9b6cd56db3c68438949db83376d94a11ab06e9ce8a167af80cfa2e6ce7450bccb3e8b9efe45e65ae21602fb9e48118939f4a179867d24ebc1184f25ca366550b72fb99f40ad5e82fb9a1e11f341180858011ebea847d92108438259089f214f97353dcf8d0b1423e6f841c08f3411f7685e3d717f5e29288581d885afa68ead95f0023d7b3e86aa211fdb4217a6d7a321768a144f452b9f4af8a1114267d0d54421ce52967d9c3573c93569f68d5a657312942dcbee67d02a9d0bb652be2a14ad0b00d5b52b684035d710a78bcf232d7f9b42f99356f4ade2bd735e54af926ade95bd08710b97f0885278f742f9942c44ac1421c089f214fad972f95f250a648527356f081c08f2485e190842f09d7f6ad95f150a56be03e1a569d142f5d6d1ee0be685753ccea39b3d5b23855f152b1f467564f8412fe1d7c47ca4adeb8fe40edcf3870226cf84b9b9ee59c57cd5e5daff47c3e1d5 else 0xabf16df7b03cb37475fe56e1a142dcbee4c59f43ad02a968e97dd32bcacd5b52b6a1065e089b3c936fcaf32356f42023c33cb90a69fd754aff32f946ade95826aecf2a578d79aa472958a65efe3d97f997ca356f4219dc11f4faf2a4d5bd2b7a176b4ffba411b74738f87c3ff8787671aebe1da3a3e37992f2ef0f8f1b822695e53c87c6f8bc3b4738e71dd2ce3a3e1f0e3778d0fa9ef1a1f6521843a85b0dc8650a143ed1329a03787176bcb49d5bab76e93cb634cb9db9a25e1dfc87a343bc562bca4328cea1da8d557c0665357d5acbfa689101b8592f2d429f06fc33d90b08370ac11db257ce42fb0a04bd8acf79d836c85367926826447211a9195ec859c119c1b9db35fe12aee92f21bc43f6a0b846106cab972f94be52119285e55795d1af3d42f7daf12dde58f91ebcec23df217be5fdf23504c221dd311a89851946a098446af84bca90a54112a0d034081085c70234a1695f4be9c088d3908e794bc8e8763ee624c86d9e82957d0852c131c2928235d311a8a44525046af345fd8217b008f601a06810210b8e046d42dafb71238214b92fe9423e4b64a6d114bda95fe610bd13e2dbfa2fbc2042171cdd2858217c13f86d190d02042171cf658ba7473d8c5c737e34a11bcb474e7b181a211cf1978b43e1ef2d4a422224846eba5c0d2b2dc21778979dfc3069a22ef823d106e3e986c990a4dacbcc1a210b8e08de)) else (if i < 93 then 0x7f11bcbd29c7f66842e6774db7381b360dc508c59422744227eb9bcbe090dde85bd7debe38b6a210b9c2522da8e7bba17ee06e1c3010b105b51cdd295fde8b6a395dd22da8e0bfe08f7085ea65795bca90895f7be288d4345c71eda48e85be830422599285b752bfd3217bdd4af172181d961b921be897f855e541bb30a50bcbbccfdf214aedd8bd7bfd35af3d081085c7048510b686edd648e95e7c1b86bc8434081085c71e4db8c1215ea165d0ba437ea978cf86eff708582ff621b365e58b8e430d085c737ca508de6204aff62bcb034423998a4bfd1f094868e0c4e5e2414c218bca9e1b0ebcf437082042171c0dc17cada6369a3428b8d1a145c72d0be1834081cdd0863e8a17d9068b8e06cb24340dc13f3ca89d142fb17037142315737f47f86efd486fb10d93040844320370f52e6b84fbf421cb6c17ca14910b1462f3e2869e8bf99d9325fe590a2e5de986cb10a588439a0cb18289b5a4af2b0d9672f088db5b8e323b52bfa908c90ddd639795c8caed4e7a0210852ac2908f2e85e5d7f2ef33126f2e5e56846fbf97214f43442171c123408da1bb75f4e8a14ed0a7da61be6c34081085c71e4cc2423d088de7df8a184e8919429e86e0a10b8e0460eb5344a17910dc642171c5fc5bcc1795db4486e3210b8e2178b7983e1b4bb7d121b86111424237593a2e06e7ebb22986e3b9b58fa68c225dcbd7fb2423c211 else (if i < 94 then 0x821a04084381b828583851211941a040843811f0285f02bfc0c840e6fe90ddfb30df1ef355fde86e7847db86fb1a3a3d486ced0a7a1a040842e67090dc30d10871fcb214b0b8eda022213cf2f53af4ddd08dd0dc3d1088812f1025e2e01100043603ee1706cd68d0bec03408171cd760bf5fcb2f2cc73243605ea14731c0dc4089206cb35e64e8a1472d70370423057c5849047c0868843846e7c59a3e5fa21021118e1bbf97d1a14857c142173544e4edf089a86fc75b839285f6027979f68892453285ecc36599093322bcad0a5611e9b52be6044ac23d378423e98375846cd2e5ae085f65a95e4faf480df82089086fc32f3e429f068b8e33699a769a24f887e42910479208c313c840842e396c213e1b9011e4d7f6610210b8e0c2a214fc47bb4900853afe4386c5844db5d21038bfc1d728602fe997fdd5c70e48464ae6f7984f0d8b0dc70810811fc85f075ca50a39ae3fd00468ddd3b7c3700230eda74d0bec82042171c7936729c90df24842e38852ba71a437e79085c7022ecdedf090d96db4e7bfe018408457289c1becd0a39ae0bee7dfbc90d3b379aafef7257f4fe108f7e11260d1085c0dc142c1c28122847c0a17c0aff02fe2e423d621143a650a5d461b2142c10817374212585c858c1038fe34e5c11210dde22911fcf86e041d22e76685ea68d0a2e226efa90dfa6a35e561192bcf44ddc23586ca97d826 else 0xee10210e1c29cfb5c275226f4b81b3f13adaf1095fc989bc108171cae42fd27285310dde4a684232f0a979b192a1066cfd2be189bb040b8e5b0908c85fc989bd4102e381b3108d1b9cba423017c3137642171c0d98d7018ca178b0db9bd277151d7d38538de1bf621b3e1376421c32734d42debefe509d9844f4367abe1040e4af9284392e2f86842e7d526c7a17c748bb5080dca0dd611ad0b5afac5f5c34081085ce7dae121bed45f69421cae4cd5ff450b010a6211313aa1ba334ed2118085802fac10210e21484366319e858a2fa884381bbf73574d8f0dde8580be00beb068102e38f26ce539285e485f583473ddcd269c6942f9e0d1c5e2302fa8bc8453a1b31ad4c0b8847c086dce288de7f1f22face2fe7cf0fb84a1628bea868e34b9fc7d754b8cde42c3d7d2be00beb0688438f26917d470a9c11bc457046f42debef7df285215e42c2a040846ac8734621f9f250a7a24d0dd685ad7d6fb046a1a210b921b80be03e188da210b8e669da4377a1602f802368842e216606cafdc08d408f061b77f0f284486e1af8a842e6ee95f01f0c46d034421c790d6a6024542f06fe1d0bca7b84af8af942350d1c08f06d2e7f0f5d52f2011b571fcba17d04be5068e3379a7c11b50b6bed734273e02f2808941813fd0bb4caa7786cdb875bf47bb1a8f876ec6d71a0c7f21180be03e0068102e06c94f545f3023097c27c2703))) else (if i < 98 then (if i < 96 then 0x7587f11f995cb721f680710ebd50b102313110f6450522f86853cfe437150b15085ccfa5c896e6be97195d2844caf8ab9b92c4603662c19b2c8166a17f03e1d98b477f4a101a56d5f662e942c37c3fe4fba9085cdcddd27d91388537d7d27d91385ce942257c57f0c1f60d171c7c90fe0fb3f88b3178a16387de5085c72437272cfbad72cb745ea118685861f62a5bf08f2885e20364ef78de793af82f932d6a381e868b8e36a9a442cab8b643790b72fb9f721a225d564371446e9d986fcc2f13ea3137bc37017f5e2595c733e13ced94af0534207023e8e420421c5f7efe942020fe437157cf08c042c03ee7a119f486f8608c5710a581bed60a0464a1629f642e6be90df0c7df008438fe310143e08c45e55b3120b2aaf9685861b23f623ecc57a1bcf90b5bf911b96bfdf6ee972cc613be3284598c350b148ea0680d96214b17dd488fb2283110de42c25f09f0846292af3d0d9e2d47cab2343150de42c25f08bfbbe97667e43790b097c27c25a8858b9f9395a885a6cb2063a1bdbba43664e3fb249e7c52bd2cb3c5f21bc11b90b72fb9f71510ed4c1af43fd6687847b208c00df86aa841f74a10e06cf0e745f02422581b11108f8a421c0d9e7aca17cc9f6ce06f8d42c7dddeb2118a7dd484386743712508717e42f1e5650a7d1aa1becd0b017c00fa21165ae26d08dc85b97dcfb83e8c1d5d42d5642314365626ea11 else (if i < 97 then 0x807c423d7a355c2776a6437e6437ec89d8a1038b6f0d93ec45321f2e275c5cd10b0020e7c70437e1e73ed56423c3044508495171c164840bf8f08fdf5e7c2b68b9aa17fe4231437010b003fc01f74f3e90dc50ff50e06fb9ddd21b88858a1fea0fba9c5f84ba85ee583c853ed89c90f972febd83a058d10b01e53fa16206e20b8a597008a4378237216e5f707518340aaeac1fdcaf8a852b0895a1602f801bebcada767285f32be286fcd95b1e753211f3256c75c0f94659292b7ae0d94081a214d973421047ae5f34376844d9f09c3b52cb2da686f046e42dcbee7dc5c43e88d40ad580594175e56852b0d9593b686884381134429a3c8982fe8ccfe8c97fadca95e641b32276f0d02390bc23cb347873ced7f8308cd5f6844a0365046767ae4ff4af360d9c3ced7f8308f837ca5e50112828516d6bcaec8bb090de08d885b1f61752a503a8154817443f45e7611f061b285b9f24227ade59239450b143407508c9dd1449997b2f8411250d16e0c42248c65b547c210d413f42bd357c37c711f4a53570b773e46d96bd2b7e164bd8230834d0a8d595242bd90b39ab9cc9ed4196aca9ab2aedabef437deafefac2fe5e42d59186f876af8748a34d64a1a040842e3811a50b4be9e233a6b4aef23c8a8fe95e59b2c7130d7ebc5a08d464a1a040842e3811b5f6d694118f92fe9765a3a22952873577a17a26ac9d085c735ca345 else 0xbe09ab360d02042171c7f16f87bdaa5235542171ab8a1b8b2844ae7b6c04d7efe1b26bf0d8a2be2868b8e357d2b279fc44e8a10b8e4b57f4c205c7020de9412d5de85bdabe89ab270d1085ccdba52d5c342c40d10870d2b57daee6f14b57e09abeb83473ddd2d588e868e17390b275ca43470bbc85ee17f532844afbdf14345c7080fa60ce88955abed352d59ea17a96aeeb1cbcadabad795068842e38dfa216d6aedb7a579f06810210b8e3c9b5b008a0bcc10b2e85d2bc67dabbf184b5642bcf5085c710b05ab83bfa4377b577a10b921b86d5c85c71ab821b8321b2b4224377af3d5cd534676fb57e3ad8bfc63cfb44642bcaf25ab3d42dabcadabac236068b8e0c9a046d6aedb7a78d211ef8230c34081085c71e4db612d5f66111180d1ce725c08f4240e7dfbfa5abbf52d5f1ed590a10b8d5c10dc142c194224377b577840b8e041fc6ee9eee79b068d5d611ad0b586ca83442171abb77746f3577846021600688438f26429086cc5ab318e108c242c00d9f068b8e5bd1cb92fe94367c1a38f26307357d0a16f5f7ca1484367a84470e4b1a8f2942f3e11e7dbab575a16b5f5bec0d171cd08ef8011283122828d2a4f0e79d847985f686ca1ab287c07039687080e26f2dda01d217a8462561ffc6465f0d0a792d5c542171c95f1573745bebcf5f0fc65477f4a10b81be576dd2844ae788c95d08c37c30eb6aad5f0af)) else (if i < 100 then (if i < 99 then 0x38dfd2842e6dba571c083dfc847ad7f0c1a381dc1da1fca3e4f8d928461875bfddd6c65ab324299868843885e517f10d593b5669129e4ebe0b5d6a81a2e38fabc54480b578237216e7dc1ca2d42e9e21e505abc11b90b73ee4851757faa16908c56afb342c00df860d36721b172421ab1296acf17c06acf3776a8665abf30858a1a38be286e22178f6af8cd575f48478642c50dfb20d1c42e7f1811e3d0bdcecf5f486c739c428c3b5713ea7e2b05c5abc11b90b73ee5a88a9a10d956c8b78af1917c35a81b3e7cb08c395ff6c37c4047908c05fda217b4089286cf9aa068b8e6c7c5825d5abc1184f86b512142e7cb42f281be188f56acb10a5abcb768cf8c75e56852b0d9eb5442250a641be465ab34429df8b20c0b578236216c7d8c95334855340eb197c10894b565814b390b5edabe1747219ab406064a8375046a4457b046706e7064a720a864a82353571d0ac17da97c7150b571dab9de179e044f5abf0a8940b430081085c71b089c4b2be9f219a4330740a864f57d0193c44a066b081085c708494d7dbee1129a7444a06ef0c171cb6505433c786010210b8e3f8b9081c08227afbc3071b8eab15344376844b324327a5e7c22dd794afea5abe8837706eb6a8b8e162885b4336e0b3a7657423df3728d502042171c108bc9ad5d2445e61219be0a86ef0cde1038107718743c365885e1a87a17c1044d423e39abac2 else 0x35b54421c3dd1abb75b3b4e0d14afef8a146a8b8e71846886e1b57fbdaa2e3819e2dabe86de8d4f56afdd84603545c7179d93790b157356c864a4335a16b5f5b5442054d336ae90cf840cde8580d5108738499cbcdb8c2278645c1aa210e06caf5b634a1602f80843c8432576f46c867c22f80d51c790f282250afc85b5c612d9e24f09ae67f2dda01c2d7a9214d7dfd10c64a4b5f0e770a8b7179ec840e0412d5922f82cb43471b4ea87a8a534d0ce08dc2097dc16f72118a1b2b6ae0046035471ab3cd7c5058ab57e0571aa6cdb0a255f2c41d43246192c42962fba06067980df3010381074568a31090ddc6157dc9b4d5b2be2844ad0b017c06a99f339429b38d53534530a6af87ab6423e650b15aa38d517f0ab6b293b126a9b9079a357c8356585aa2e6ac9f141eabd90ac1960c1aa211a9a32c2c75f056a3547c808c14dc1dfe19f24d5f92d8caf2c4296354421f2023c3864f72ca8a262adad3aa1bb10a4ae35756af8fe9cb575066a0ad5a890f8e23a82650dc70dce6ae731e814060d502042171c6b21ba50b4afa5f4d291a5ab821983a97f0ad5da2ad0d96357da05018040842e388686ed42dabed7dad53a29219290a94866b6aeb6a81a040e0aea0aa4376b576b2de3d219f0819bdaa040e214ed79df284867c186485ab216a8e046086e0b570573e992d594854a5abac37585018040843576901b7a42be10280) else (if i < 101 then 0x81c5e76f266afa196afc205018040e21f3ef0d083c2238dbc6ae0fe5bb403b1d7aaf8885881b8880b31d2208685724d0377216e5f7132ba44596b2a81bb90b72fb9f7133515681bab57c53d643753575066a4ed5b034bc8df1d3a54dea35751d10db3573833393a529c060d503442171c0cd2d5d21ba4234a1695f4be9c523486e0b57053b053b5860d51085c70336b576846d42dabed7dbbe112dab3c4e9e27485aa210d5f4a19e953bd2f5325ab290c94a74a4335a70d5034421c31d10b686ed6aed4edbe7a5ab3c4e034421c089da14ed79da76fe5094ef8349aa70e2160846086e0ff21b290c94a74a5abad380c0344217023686ed6aed0cda9db7cf486fc235778688438113b429daf3b793060cbe7df29df06d590a708441a0d94b56529d290dd618354421711f84a7113850f25713b9a1cb7680763af55f110b102311ab881989bffd594b570c230d0b0d7c34ef4e19e9dabe9fd0c32d4ee6aee0ddc11b90b72fb92ebf1b890be7046706e735739380c034081085c47e896bfb408f20d5f201a210e274b1bf46acb03658112c4bd4f9d0703656d595a7010211e931250cd8d5d81bb0236216c7d8c0d3abe35aac86ea6aea0ad486270143540d171c64a19a5aba4234a1695f4be9fe20b56521529431380a0345c42da1bb5abb5baa1ed90af83431380a22506ca42a5286270d50205c70200789fc22f85af15b83b937 else (0x96ef826a81d80a1f066e6aee08dc85b97dcfb8206551168d59606cb10a59b43fc160d95a189c0501021cd1ab340d9a044d10a69aa1e64a87c1740cd8d5d811b10b63ec08d5abe19dca16a08d4922189c0501835408108710f4a76962ad5d21ba451a85a57d3c9074a160a488627014060103887b53b6b57686ed08da85b57da842e353991c13c65e2ff22707f23f680a602be221623450dc46ae2276221e227abead5f10fe57d485a82c4910c4e0280c1aa06810210b8b2c753b4b5d6ae90dd211a50b4afa5f4ed07d2be0a160a488627014060d50204211543d6465abac375846b42d6fad5e6df1179078b7c4ae69720725703c13da01165ea858211821b82d5c14852d0e757c1b56c878162189c050183540d1085c49ba1dd9e865dab70db845d0aef7714e6271b3842f23711f99dccbe4de079e9abfd17a2fa823506ea612c659a8ac4d69455403887cc3e37730793382b93b92782f95e0 <<< 1336))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2757545123b1b2b05baf1b28221cadac5aabaeaa2a1e4e5029a7a8a6130a0ca4a30b4ba20908a00f9f0314059d46079c9b049e9aa199985c9758964f1f95564c9493a592524d1d9025218f8e918da98c532c208a5d892659552b248687858884835e8b828117, 0x5020486850301078306828481, 0x7068a00030489880a0b860908850584028387828101, 0xe0d0f000c8d8e8c0b8b8a0a890988088707860685058404018303028281, 0x605020103850484078386820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  (if i < 66 then (if i < 33 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xf4fa206a836a1276ee85f686ca1d8bf86910c6fc78a2677d73ed15e22fe8cf68d69fb387cf7ed1da23fd7948367e1c7efed236774969ffcf9c7fd79cf0f3ef67749b22e892894e7d782573ffd7cff871e1c312dcfafce75cebce1c7f4bcf7f3debea9865bf3aff3ef9e782671fffe3f3826ac4df139a7da7627acf13feb647577f5c506543145d28d9cff7f55259d314aca5b3cd9ffff45059cd9efaf209f8a9599fc14cc9ba29f3ae0a89ceac8eeb15395568ab08ff6ac6769a59aa77d13ccf313f9fbe9cfdf456ffa2bac82fd9cebc83d33ebe29813f1b2ae55f3161981534b3b46768ccdbf904a815628f904a025991d55c3958e10fa638b2646d8fccf3ebc7e7ce90da3234f20340bffa8bdf088b3a6cf96510da52cc43f1f9f2cf7f710a7967bfbe7985532b496cf10dcc8eec38fdc1a8cfd229f0e3f38fffc4b50950128ccd345ad8b6e2df1f9f5f1718fcfafd573ff175ef98ad3c5d8cfe366bf9c62b6e2f3df3ed7a35fe41feb67a5f717f401873c607fe7dc7282b4e2d87e835418a68b9146c5ac5d8b7f9c78adf9c57b0005ff9af7e62e3faff5e471f55eb368bfff8f101f3e710267e982819ba589cc81c04b3233fc5d7bfa82c0616b580f879e50bfe0306d103f8843288d3625682710a0aa4b33f543ee14dd82ae82f8190346ff3b17832e1faea60756b607e143fe1aedec210bfe47da10f88883285aa369eb8 else 0x1c3be90fcafb1b3b4f304bca0e9de6c8b28ea50206a3bf8d9d7cc4f0f7f9efe431417f78ad1ef14d5dfbc570f78ed3ba33f3c6cea8ba45fd9cd94a0a590d48262bf8ffaf9f3dd07a907442d1034b16d80a330f69942ff9e0ad7d45bcf3e0ba0f4a4e9c18efe52d4e685f1f949d382896a256960b8ab82d9977b4c3294895663fcc4ca53fdfe2a8b67de06257fbfbf82ddfc190350d4c548cdd304e600f8fb1a475131fe459651c12b16e97f4c5be303ad686d1cf91b7bf7f7caf1ae9118ca510d481e93ff2c93dd10f7efee9ad49aa266898a6012c938d00fbf7ec07ba69f3c14405300106510e2a763d196471f6886529dfb4afaa5d9b7b5ef6128450d4f0159ba7aa7005f3144c97e631a7df30251a835228d27fdc61f7445310764113461f2956b9b257c6de8929250cf89063505d45b9438cbeec955947c48b2486bde92a9058df9b255f15cda8f2967b8e348e64afc8c5796e5b69e5b110506a390d7b46b168945967e860e51ec4708aceb947802cdbda5d22d2719e52eb20b77e6c95462b94884a8a6592f0c52decb53e9e0f501566feac95462adaf68e6a46d403cb5bcf7694754d204b6b48a671412cb53e8b0b518b2cb4fe6d082a87405651675a44b2a8facc2c5690c0ea251659079084294b56a08a154cac659b5a962bf433268d2cbac77e8766967d03508fecca81530a216e5a5633cb1164514455065bd6c5a1) else (if i < 3 then 0x62bd21677436887888c1139e3c38f9c3ce188af39d73af3871fd17119de6bea8d6afcebffbe79e08ec7fff823ec487123a624bdf893f5b1ad94a4e895647fdfd52d12ed16cf3647ffd13167364bebcb2df8a5f04cb1dd1359d704dce75636eb13994ee89e66fe27f0fbf7d140c92c6b449e7ef9fbe8a1ff45159663ece75e59aa67670f899c6d2e54731499b294d2cfd1badf52c5332d5652b2cb5196b31b5570c4ae54f8fcf9d3efe73cd98a00d18d4a5463f3e7b8353cf7cf367691520d46668c6b32f4fa6bc82d27bce1a5335bdfdfdd90a4466105a68a6b155e2af1f3ce3f3ebc559e78adf7cc269e2b833f1e3c35e2bfdf3ed601bfe6b67058e3e2ca967873c7e7dc3e8134e2a84a81b40ba68ac056c53457057f9c78aaf9c561dace2d2a1bfe696b9c5b7f5febc87beab064115fff1e2b7f3e715c32f4c130c852c48e57317566433f8adf7f55dc5e055ac5ee1e791bff17803417fc57cd086b622697f88033b49a8eee05dd827a80780500c3bf3b15e18e1fab660256b602e11dfc35f7ed7c37fe44da5a7c181991baa0e9eaa7910f42fe5638d9fa79809e4669de6c85284a52e80510fc6cfbe628047fcf7f2008c7f78a111f05d5dfbc5108f8853ba0bf3c6cfa81a45959cda280b61ca40709fc7fd7cf9ee33a866837417a58aac021b5ed1c37fe79afa84f9e7c0a19d287a702fbf944d39a0ac7e50f4e04226888a else 0x581412e0aa6c7b46b452225b7fcfb47367f7f862059f780488fefefe04f7f0359547298a5990a6091c17b8fb0e425119fe429687044c55a2bd196f858835a0f423e439efdfdf2af80ad141ca41043ff962bdc79efdfdd1da91d446d1194c17ed6e3167dfbf68cee8e7cf16ed74c118cca3ce29a6a43df68b68a77ed13eab0641ed7fd840d2394f176c853d522c5af9caf411067dfd54b8d8b568629c5bfb85bee87a62b70842df2886b9b16f8c1d4322cf8a815502e55218fbb16ad0f88962a02f7a5121508fcd8b5f15a22a25ee3cd2c98b7e42ebc88d3cb288ca8f431ed2a8b43dfab40913628d8becfb950326b20f69141b494649452d0b3ff9b16a175ca259c500cb17c0144fb214fa4c0d04593fab16a28813da18396b79423cf71051c832c5690cc8a30b214fa319e504b20b17f36611d471015926922d2892da86348a6691f429687966d67544d6acb236a35085935ad697e8963a1ab62d4fd10deb2eb2a8d3fb722ea3143acfac558ef2c64150959941d6516416871434d9ce90f488feac77e88fa27f6879632c770ce9ce90f488feac77e88fa27f6879632c774e1f10f3bf74469ce91348afead2fd15f45fed4f2c75a16958bf8e21b74467489a457f5697e8afa2ff6a7963ad0b4b8e73a445227fab43f44fd15fb4bcb1d6870c4467489a457f5697e8afa2ff6a79685a5c3efde58d5d11366bf457d17fb53cb1b4)) else (if i < 6 then (if i < 5 then 0xb42d2b1bfcce7489a457f5697e8afa2ff6a79685a5f3112c6dfa22ace748ba467f56b7e8cfa37f6c796367b4ad4b5bba1f3d11566c45e1d119382373dbf477adb7fbec8eebd7747f490e9238db9f125949fbf894ef49564bf3f12dde92f9f2cb53cb62dab72cabda5a25f298ed3349a6ea326b2ff9c4a3314fa6d99fab2cf69ce79eed8b6acdb49c6629f4eb30b37f9b62dcb28b34d23596692ac9bfd5b9649665671651fa4fe94fdb565d66d64de5b96456556c5927746cec8ee91f8fc496527efe253bd2573f12dde92f9f2cb53cb6acabda5a25f298ed3349a64d65ff38946629f4db33f5659ed39cf3ddb966da4e3314fa759859bfcdb5651669a4732cd255937fab24b32b38b28fd27f4a7edcb2eb36b26f2c8acaadab24f88e9ebb23f36e691f492feac8bf497d27fb24f2dcb22ff3effcf56da7bedaf996db738a3a7a47f492e9278253364564da495257fab28fd2bf4b7edcb24b2af2c9ac8aca3d67747efc12587bd24fe94cdb9645a47d24bfab26b22fd25f4a7ec92c9bcb72c8b867af48fce925493feac93f49fd29fb72c9bcb22b24d67af5e7aedeb8623f7496093c529ed2b9f5dbe7fdfe774b63f3e7a4befdb9cb25ecaff2c92cab498899657f9a4d7137ebfa718922acb2becd7f2caaccbf4d44db2becdffd39c4eff2c8fb25ecb7b39ec8ac92cb2cdbccb2becc2cd2caacbaccbda4a76ee97e704c367d59 else 0x65977e97fa67f661e59759677f9c7e7fdb12f9d2622679a4d7137ebfa7189c0ab2cd7f2ccbf4d44db37ff4e713bfcb39ecdbccb30b34b2eb32b77f8989dd339b30d26a937fd59859a7e99fa6ff669e59959869333e729ae59977cf33ccb314afff4cf2cc34999ebd77cb2546469ebca6b964d65d66589ae93786591a733d677b255e71cefe71cf564a9bf964e99f99eac8dbbf2cbdbacf39f79e7bcf5eac953af32c953964df5f5dbfced6da32b46468cc52b3b77f32c8d39663fcced6db32b4f7e595a778936dc1656ac8e9e595ad7be72cad191b72cad191b56251b74b2b56474b31a79656bd24b7f9e25b7f9b1313a267aee9cd3d764eb13f44f77f2cdace3da7e2832a1ed454a300fce290069f52817d59f7b5373cf766105694ccdd0069f53b37401417f366d671046944cfb4a0037fab36b388120cb3efd41f51fecc2cda0082a04f2ce2cf202b3eb5fe89989ce93f8f1f8a0ca87dfc5177a51e7e293bd2973e4129e59e40ded4914b95376a7a5400a0bf9c510357ea907fa823daab9e7b84b4aa67aa0d5faad9ea83213f9b3c81210d28c11a5280bfd59e40107429047ea1fa8bf67905425017967d03409007c504f4a1d9458a8f300409a50d28ffa80a04fd47f527e06f20280204ff3eff50cf5c6cfd2be28a7ab3f6e7c504ce8a3c7d293152edcc0904694d4a7fea048220cfd47f53fe06833c8220a813d67751ee) else (if i < 7 then 0xa4ce94b4a6fea0afd4df53fe0481a0cf20882b8e74e74a3a527f5037ea4fa97f04790240ddb39d28e949fd40dfa93ea5fc11e4090369473d71527206cf339cf3d77c8152bffd49c81bd77c52452e2a6f14f4a8d153dfcf9dfe7befefe7308695515611fcd2b39f5fd5ac49176aea82a10fffd642ff90b7f90cfff9ac85ff216ff219fff2cfff9a83a16fffd7ffff90df0d79908f0a437c2109435a554edc557d4129956045790a412816c55ede67acef04aefe7cce8a5057bf20883533ef3cf79ebd7af33cf5dffceddacfd0228134aced09a73d6748457909ff33a59fb7bf3de74b3f82115e679af7cfbced67ec114e422805fef147b59fc108af358a5dacfe908a84e9e7aefef8a9a7653fbf4a906fdd55d6ce0ac641cc190b69234adfea12863f56fd5df8421286bc83216b20863a67a48f4a7ef4a9fab33a56d2bbfa85a1afd59f577ec820c8421af21885b667af491ce94f4a9fea10fd53f567ec8216f20c84359ebcf5dbd5957048cd9e92db73a53d2a7fa843f54fd59fb2a85bc83210ef9e92dd29f3a54d2b3fa85bf567d5bfb2a83218f21085ba673a4b529ffa833f53fd53f843cb2a83312d3d7df99c14fd7454d9eb67c564fb56e55db77e7d2bc33fa58067e8b1097ae1c212e3c554ce3987a2084b4b2a59ff50f425127eb3fad3f0e44113790c43d0944512417f4554f4adb15fb730c69654b3fea1887224fd67 else 0xf5a7e26f21887222893667a56e618d2be965fd445facbeb3fc49e4310e4459e95b87390cfe431a57c59067f34b3e2d3d7f5ab13915644ff9127eb38b414ffad78b6fe457c51e6433c45134310e449b33d2b730c695f4b2fea1888bf597d67f893c8621c88b8ecce74ada57ff50e7eaffacbf11790c439c315b9d2be965fd445facbeb3fc49e4391166bff3667a57f4b2e967988b4b4a5aff5147eb5fadbf0e44915791144d145b7fac4762af8b29dfbacf45a328e62489b495a5a7f51244dfad3eb5fc51e4496511377c803980b495a50ff5007ea1fa8bf0179651007f9f79e714acedc14398034a1a517f5017ea2facff127900405df3d73a50d28bfa80bf517d67f893c80202e99ce9434a2fea02fd45f59fe24f20080bfce9c31439d28a967fd449facfeb4fc4de40512628bafafde7159e7877d7acf3225e24c5a6cb5f7cf7fbe1f712a8778953dacebfb29fc8a224f5c567670833efbecf6a79cc2e9b2d589eceba6ce29eda20f8b19a84a28b3a883f4f7d6df85d855e42ec28882cea17fa27a7685db158d9c16d98834b10bd14b709b7f509b0aa2cfd6df5bfe17a859e42f50822ad98b1d96c17839d2dfce74b80bcda5c84e0ff509c116461fadfeb9fc2e4230f2172117459f3671d642f56dc7cf99e6cc85dbc5be3f17198b22ed2e6975fd42682c8cbf5d7d77f8d3c85ea1645d184656efc321783e2df3a5c52e7fa))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x84e916461fae7ebafc65e42e422c8ba30d677f3d679f16f171b42f4ecb9627faec5d35fe60ee632d2a02f6d2ec26bfd426a308ca34fd55f5d7e178232f217823083a12d2a242ed95579cae76f2128c3d642eb9f33a6cf339c87d452bc8a69db3ccf155b7a83d2bff5097ea8e41da544faf7ce9ebbd91597a02d02e80d4f5e9dadee520ce3cb308722cb7ba2427d7b76b2f606af692dbebe598b322e39eacbea05af5e598d59c4932faacf9e659e598d5de764fb2f82cbea06bf2cc6a647f3b38ecf9b33b7af3da4a79f79dbcb23e0b5b1253ebdb3cedf1553d416c175ebcc58733de416dc84f85d71554ecb565f4b2f60bb770bfe598a075b6c85ef669e677c85e906af21da339675e74f9cfccb2f605b035bd7cb31416b6f906d3cb7fd9965f572cc5b39e7bced65ec0b60bb63e598a6d65f4d9965f572cc583d0bd39cf2c85194a721ccf32ca539c33c48f3ef8e79ebdf3c3b74e73fcb5d197a02d02e80d407a559c41ff4cb5d81aa0f5a4ab3ef2ca3665aec0d7ebcfbcb5eae65af7035f9e6cc4ab5e0b2fa7df9f1332d7a997b7bf38c0a95b39f796bd4cbdb90bf663fcc4cb5c8597c1e65af444db5d997b02d693b670f2cbd99c7ccb5d997b02d82edefc85db7c82e90bd3d79d313ad7821797cf78a06bc165f0417042f041b4f217835ef9f796bb32f60bb035b965ec17606b00fd996bd40da7906d2ddf865ae43cfbcb else 0x5e0b2f8217820d83cb2f82178358a36bd2cbe905d217a41b483e9e597d217a77c82e907d3cf996bd40fbf9e931e6cb6b9893b23b0ecb0d3677e9dd678f4e16352e5ccdabab3efbf4f8bbdfa7dfdaf22f77e1af367fe97dbecffe46ddfdf3c3a2f065b17f003ce3c4079c700b9af7e7e0701067e467ebea0a82fff1e3f01bce20f804581302b3e70fae05a02d60661e781a8aff0390df8878fb608571119aa3b70f6ec04a84f8290573b05b9c05fe318e0cd6b60d61477e1ada1fd8d8ed51bfe502d0e7c760f0cfa36a98a7ac76b06539f91f1dae3f3083ca269de10d940299a500a7bf1f9845e7bf919a227fbc231ed5dfbc244f53ba53f319a6350a93a42519fb3851f41eb22e9f10407f94ed3bf7f7efef5a1e41a88a40419fc69da583d813764e8dff3c28afa94f9e7c2a406952d3857dc674f954d39a2ac7e54b4e132a68a8a58549d701e858a6fe7984ea7ff7f9424d9f7828a8fefefe14f7f0b5174c431114c02702ec70bd55fe15a31efdd5bfdd1cab7f00dfd2cf719b27aeacfaab2941e3344cbe52af7efef91619a782e8ca2b690354bfe7fefdfdd1da91d45551594c06b84dd95e342bc06ee8ed3caaa98180ea99711a19a21180aa5fec9bd4c510f6130c90bfdd14f7475ff80c3bf8c6df39a614cd3e16a055afbc19555312119506f95435cf18ca8f540f8083344129372063344bbeea57c1051bde8506689c50) else (if i < 11 then 0x5f9f83032a9154bdd10d04e6377e466888a79194754028c52ef60233453ab07e129b606a85c8c2bebd8e27da1d19a2a6a8f52ff98dd7220926544aa7d374f89abea9cfa8dd518f6bc1952aa61e52cf2334ee328ea9e51ca291b6978895374f852514da37f98ca3aa6942a93524d2f902a9944340490552a3de522aa6b51951aab94129c512a05f810faab508fc010ea2d57bfa19562b152e8da3ef2328f29d532a0d4023aa05b5753baf345f45fe0019e3c38f9c3ce1803e73ae75e70e3f81403ef35f50440fe75ffdf3cf005c7fff803580fc08d3027df815eb1dd390b9d03111fefea1b0387f4e79a23ffd03ece689faf28dfc43b0101e7411ceb8094e751dc9b04f229a0aa4be0b61f7efa0ba251dd302b3f7cfdf418ff419b28ffb39d7948df3b387c10c6807235306f345d74a5aa85d3f1c83a8dba2ef28daa3748ee7d70c0cc8f63f3e74fbf9cf347d53151dad0fe3f3e7ba76be7be79a52b0813b54854777a3abf11f29cacf79c343a827bfbfba1eb00f0a72ba0ed843e1163e79c7e7d7891f9e127be6a0af84aa3fc78f0d784def9f64ea4ff35b381463e14d1561cf1f9f75355415e10aa6aa4aa8aba11a71b07612a87fce3c48b9c49fb2a8575527f9a2cce16ff5febca99f52743aacfff1e25de7ce25e8eae01e87ad81193086366547fc24f7f532866a1df61a61e79597f86698aabbf1351f548d80146d89ba52 else 0xb355a4bd392fc0568e38730e94bf9d84ca370fc9261dd6b61e615a7e1afbf66ab2ff2aa68afe7a9d6565ad757f51e953faf3f2518d2d5f30efcac2bde6ca855dde8c530a9ff1a59f305d51fe7bf94baaffef06151e9ccfefde0caa3d4f7eeb9fcf1a595c5e14d9cc7ee9cdeb3bc3e507e3febe7cf75867ac2eb2babaf610e07e847b05597f9e6beac079e7c6056196bebf182efe480bf34c0e3f2bebf0fc80bafef6302a0702141bd820fde00213fcfb0541ff7fb06b867de1cafffbfbf8c077f184462b3be21a87be01181a63ed855ddc83ff2a147dc00211103e41effb04a76b4c32edf2a57bf7f7c9343c1fa2cef1875f7f91b7bad5efdfdc85cf216e425c83be06c8271ab5f7efd81f7215f3c2e415f003482b5711140aa67d810fbdfb00f52743d3b36ecfd62acefe1921e9ea10377f39344da9d7dfd47318ddc7e90795bfdd44fbafaf89727d513e57ed731bd78d3caf556be0fab15c53240a37dc6ee3ef80036a61ef432bc53ff98ddfc24542403dd6ad148debe545af9545fca2d582432a37b0c20a8a6a7c9132aa983437e96722e8a50ef610ba682d129028fa96fcc6eea2d790049ab7646fd2e901e87bfc2934a6d457d46eeab532f6bc52a82795dbcf753a42a9d46da5e22157a87bfc0d2aae543a37f9a3d5a2b3530a25a08402a9509451d280522ad950a3ef292528901aea8d564908a7d45282500fc0079522)) else (if i < 14 then (if i < 13 then 0x83a2069f5fa194728c562fe8555c906af94b2368f3c8ea9c540a414f28b50e8fb8af22f821ce9534bffea3cfd7ff00fc7de4211e7054c5fb2ee7401403fd500fc07e05fa05e47d403becb553c45c00dc05977702d39a01a03a04fea80506fc07e09fa0de502a0940237f8e2f3701ce80a80ffaa09f81fc13f41bca0140a8271ce7403405fd502fc0be07fa09e500a05dc070d9d3870c02ce80e813faa0df827c17f423ca0941ad34ef115b81b557404b35413f03f82fe84796ad283504b57f9806d5bf404b39d02d037f542bf06f83fe86796acf41a8450ac04ce816037340fc08f5fec4e82a09943ff2867e0ec3d05f08e057f289f43bcca15447a11432c6a68879b4170ee0db83e1f338845a13d055a17ef8d0ca29f03321befe0777a0f467e7e0877a11cf94853ca1142a86514a3dec4208e44bb13a1442511aa47f381c92a7c5527f5483d8b73cf742a956859254f8ba494afe68450aa194528e528d03241a0f46bfd508a194629352ca39f82fc37f48a95518f286514a2d47a85508ee0b38fc06c83fbf817de8333f037bd0767ca369e518f61b03b21fd88508a29477e702d1f5f89243ea8d7b13e79ee92684d1f5f8a23d497e68b522d06235a0e453fd50ca4149a8d7e0ff0bfd1ca49453ca154628b50cfc1a7dedf36eb6d895acfbca15f01a6d07f6178770c437e00e84fcd17f9a2d43341b41dfd516a35f877c3ff4 else 0x528e7945a86518a3580fd05efce515fca29a0b81a33d0141dc0ff5fec4e0542128efe51afc3987817c3f823fca43d1cf328c51fe8a51ac0bb7877ee1b9cf341d03c67a02843823ebfd89c0a84a521fca3df8830f02f88f04ff9497a41e6519e8e523e8c51aa3dc4366de1dc3b346b41f421fd51efc43e23fa41e51aa3947b03bd87ce4428472258d21fcca47d22ff36f0a4695c759c3ca37eb045235e7b129b7b89dbc05109e8b7ce75492937e19f13fd24f293516c0cdc4f0e742905467a0285b82febfd89c0a86252dfca55f8b30f02f8bf067f94c7a59e6528a5fd26a55dfe71f9fd0bfe0a415dc5b3a17a18fea9552efc5be31fa5de52ca55a169f38f22fe7c18e52ca5ddf3e71f39179e7e313bf1a569e0cf38f34c7c194ad394afd652ba79aca599ce6defdc5f1a4fd2aa5da1a9b76d0b448d3b1bcd0bfec72da47d35fca4d4d29b60e6fb4770a469bf99f336d236ee8e7949dadcf39f794b28f79ef285b25de721f36d194e08728f71cf3f109df850b448d1334aa69e799df5f39e3acf36d33fe677a16dcf3de0a6f42e0a474f35ef9f79dc5d0b648d93354abca5948d91bfeecd52b03b7a174a474a674f35946511d49946533946699f5cf5df850aa454ca8f77cf542a9966da3ffbcf5de85a265f781bbd0ba7f81fbd0b54cd6c109dc4baee2ddfce3d05ed18ebd74e944bb856236977ca6bd2ffe522a554ba897b1) else (if i < 15 then 0xe83f920ec868892b44ffe708d414f92287ea9e7b25e79ee9152ea91a125053e4aa0523f9a5d51b4429e687d44ff54aa97542a914f3f1ff917e9553ea4550bca5d44a9d540a79637e81504b116f783de7c1fc90553ff8fc20c90fbf845de88f3f093bd12e7ca929e53ca8dec7e126497b26a2750aa4fce11296bf28537d546f653cf3dd50d14a96bf2a52aa8fcd44a9da2351b448a17faa55502a6552a8df90fc8bf4aaa4550a85e53ea79512a07e3f36f84129ff99f7aca79d07e7720b487af94faa07b22847924ec9689b384ea4a7ca2aa27b29e79eea868a5494f95291547e6a7689544d11a99fea9f54aaa5513f20f91fea3550a89e540a855229f77cf64136f721b48b7d540fc87e47fa89e540fc8678479a8beb332a07e4336d3f4e11ca8bfbca7edccd6653ea81f08e6d24ebb92a8ff126d3bf427dea4fcd4aa99a28a29feaa354aaa1f94fcabf54bca9152aa654eaa184b6f1b1adbf39e689a138cf4051470a7d7fb13815154aa3f953bf2861e05f29e15ff2aaf543ccb1b4a9954fb1b529553b6e7126c49f428d0a73a2aa2bfeaa554eaa9f937ca3f53bca99542a954ae24d3a7727ce8a28a7faaa1f94fcabf54bca9953aa868a274efc94f2a8614fb2acf1f3392b9f7e654f4f659fa97f955b0b325b30bb12ff3554b92a861cf8634650cd8d22ecd34efdfe7cd726b0db354b46f0e163e33c028cb873ebfd8922a3 else 0xa9577acfd71fcab959ab17e5ec322f9970e7f95c7ac5e6553eb7573ea956cab985f6997af4f5d38f137deb1f56d32713caa69455c39553ecaebbd4ead15cfaa7f9915a2b6ab7f557ad956d16eaa9fada7aee5489fdea2a2bd5bd2bbd70f3cce9af9df5f30bb7cef51537f2aeff32a2b73cf795160ac1e6bdf3ef3ca8acb356f55a3cacd53ffbb314a4cc28dea2d2b256f5e68c277a955bd271f9952e9ce77a96b3ea4d3b98a27f4a895aaaa45595122bfde6da8a8aa7de6da8b4ff0ceda8aaaa702b9d0d2cdb4b36f7174bb6534ce46ebc35eeb352cd1b7ce16bf9a69a1ba39feab352cadd5c3f38f9cfeb356aae1e52cad14d2b751ff60dc34b4d7af5f2b47b36871939ecea8ef3878b9a7cf6ab77b3ee79eeb457ad1f2e69f3f5cabdfcd78d1d2dda385dbfd568ae95f2b77e71f3bfd68ae15eaba795aab956ef66b369b6ff0e2de755aab77e6df38fd6ef2b57e6d3c38cd6ff59995abf369b7bd694e1c66b7fece26dad2dccd66568ad5ecd6773951be7c24cf3ad570a8df927ce7f5c3ca8d8499d1cc3a19e80a3be1e7aff62702a3d95dff2ba7e76c3c0be79c3efe57bebb7995cabcf5c2ba6dcf947db3ce8e68ebfaae5f9d7ceff5d3cae15cbf399e1d66b9facccae1f9ccf3e5694e1d66b9f9deb4a736e74e9e7bcef5a5b9acef9df3369d7aecf5d367cad15c3e1dcda79bf73deb9ee7d6f0a5dcd554d0ffdf16012ed)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x830c6fc18147fe697fcd78af55fa40347abda5304bd7faaed5eabf4817ec17d83fd7aaf9209e576af55fa402bc481743c9c4f713e4e36ed1dea99735eb47f4c07f55e2bd538afdfb01f607f201e578af54e2be57ec1db699739e68f61f0cf4051ff180f5fec4e054c0cafff95f3f3f61e05f6038c17f240fafde657a901ebc57ce27b61f4e3b4fd334ce980a607fa900fd81fb05f902f2be57e900e19c699ae747f4c07f55fbf603ec0fe403caf95fbfcdb4cd2b66b61fceec02f3f13d57a2ae6bf578d185303fd4807ec0fd82fd7e902f2bf578b30abd201c33bc56b9d185301fd57efd80fb03f900f2cc2af57ee2999b7872615cd5ed3014c0ff5201fb03f60bf205e55eafd201dffce9d336d40e7443461fd55efcc3ec07ebf79502af6cca85ce88688bfaa85f917cc3f57bca8150b087d48adfbe061ef67347ffbe580c5819aef57ff32407900ff3d77db5dfe12029eecc7e3ac60b7efdfce99e530a83eb0679202bcf6c0cdac1ce3df9efeabaa5ac275c7fe76b0bd716197ef8c02594bb851ff9e1aaed20d2155fbf18fb0dfaeac41a42bc904906afd4babafd0627c602df55d5b3b586eb9d30f4c47f55dd8854877ec37d88fd75a887795fa43242b180b6badf39d30d18719e80a6238c4faff62702a62a577bc88fe577bc877ec430f02fb13c62ff95d67915ebacf221e6486489f21521db336b0cbac1b58721699d30 else 0xd4c47f55de090c90efd88fb13faea42432443c90a90ec61975856b0f9d73ce9888c48cf605315c62fd7fb139153192437915fc90c912fd8761e45f62b8c5ff2457912f3244245f90e90cf9b38e6de76672c3db5d5ad623af5f38b13e7062978ef5b3990e912d1b90f4a62c877faaee843a453f62fec67e43a45bc90c90e912ad922942fe195d6ab4dedac5ce8ca987feab64867ec3fd88fc87795b2b148665758569963c9bad9ce8de30e33d814bae311ebfd89c8a98a958f90ffcac5197eba61e45f6238c5ff245790ef32b1f219227d62ad919708853cd677efe70caead6ac7af8ba5c3988232d1951bff51056cfcdfe73faeb52e1e44119562ad9eb39d2c6975fd465faebe65fac5e44119545fe2c62eadaeb4da65d73a37ce8e5635a61d62ff55dd562ad9219f9bfcf3f5d60ac55dbcac55c2b67ace746546ffd56cfcdfe73fae1e562ad908fd1532bad4b573a32a36feab756afcdbe6ffad9e562ad5215f994d86d9ad7eb366562d194fafce7936f3e1bf2b556cc36b7a58d65ebccdb9cf4f36679eb3cd99d3e71f2c6f5439c9075e614aead937e5634f9c72b1a5563f5acf30e56fffcf2b77d4e26de6bab5bb0f18df8d62ae194953ae9c79cdbd2b1671f958aa8ffe6ddb58d684e6d39deaabef555faa3e8aaa2ea84053b3e5d7d95d69f6c27ac80f5eff289534882bd483746126d61baa3ec4056d61faa15e5136219) else (if i < 19 then 0xc587947ea555b944ea4d5bccdac423f52aad67944ea4d5886fcece3b3e6c61e560910a169cf79e70caa5e7de79f5c908db42b6c86fb01a7d7d5556563ca6acac7c2a9556ae535aa16f33de6d31556ae535a953f866dae5e53569e7de6df3e67d7bd1f6555880b7654af7944d135410b43a47e9b78542f329d5137d3368f23f5101a7910d085fce79cfbcdb5daaf79ef28fb2aacbab2d9e51344d5253d46629dac734fbe73e512883f0a9963511f45551754202892a550ea595ebca99e677dbc38d25f0218d647d080aa4ab5e6d906a89e6c179dec6b23ecbaafb1beea27947d934a67f0ca3eca27947e8f7947eae651fbb947eec30698d828fc15569f7dea2af28fc1ec6e58da91fa95565d5f947ea5d7f964a9ef3d58da91fab94d7f749d2b87cc49a96ca270149de8fb2aac405568f28fb2aac40555dfef28fd4aad5ca3f578373d58d647d9756f754bcefd32bad3ca1d95f57bcb1b051f82bac12034f35ef9f7963591f65559756202c92aac5e51f6202ca0fd32bad2406958bcd98408fc12032f9f767e958a0636947e955695d692034a4b4f28fd2aad3be74caeb4a4b4f3e651fa925bf943b66578d6508a7a8cc5041984284a42242593d410a6394253cca134b31a6738b142553da598d3eb96328f554ae920149289513f2aa524c4cb1a8ba524a25c32c6a23e8ba4805128afe38b6636947e944b9cb1adee8ca779635 else 0x15545d5124ca4996353de58da555a575a7f81ac6aa3eaaaaaeaa92accb1a9a084dc3fe7023df8545f9dbdfb91d6de7b1361eb77d7dd3ca79efef86efc9ed2af5a7bf1a7952be15a96b930f7f0cbbd1aabff3f0dd4af7a3ccf95dd3ca7952ab67b3787993decfa8fd3d458abcfce192f69f6157df55dbdb0fcf3dd4a90cd30ebda7d895ea437e69e54aad1211a355db478b17faa7957abe488576fcc3e65faf121958bca7952aaa56cad157b6934dc57bf083b81862650d7b37f53cecf7b3ef0ffd5858c3e6b1a7d89f7a62b162fcd73c6453e3179633dd6cf86fde98d22ff3f18eeebc68f73e5794f2aa5bd235ecf576c3ccb1c423db0b4c7aaa8b648dfce1b9094fb20afa91df55dbd98112f3cf764522157b4604253ec4908abff35521290c91891ed30abb68f16cf3555245a472442bb7e6eb47e6abe7f5ea46aaf568f2b148a578908ad9bbbf1e16f7ce36450777b53722e41eb8fc4964c3dfc32ef46b9f86fde8f33e5774f2dead9ed210df279d9ed1f2c55dfe70c9794f9faf7eab67b6179e7b908d30abca7d875e2427e612ad15f34aa5b346ab17faabd5ea432b47e61f32fd76908ac5e5915bd0955ef8909ce9254aafea12fd55f30fd5ef2c8a12e39ce9254aafea12fd55f30fd5ef2c8a12f79afd25f557e12f2c8adffb7cf99ce921492feac8bf497d55f84bcb7ac8bda4241eb77049357d5917eaaf987eaf7964)) else (if i < 22 then (if i < 21 then 0x50940da494f9caab909670f9e6739e6591a7892aff5fffe5916925375bebdaab3e4259e67bcf3155cff20f56fa3234ab23f2df6e6b150df6646dccf376512d2437fd2580562610cbb35f537ecf3b3df0fbd4fe30b9abe9f61fde989c58af35cf1912f8c5658bf75a3e1af7a6308afcfc637baeda3ccf95dd3ca596f48c7b175b30df278be7b3fa63568aeff386abea7d8e44d48cfaad9ec288879e7ba4d6f486512d2417d4f852f96ffcd3490891691ad0a2d9a1b5a3cd48a48c512a69f852c5f8daf5fd91578aed6f534f2af48952ca4d44bda427aedafd25f0afd12f2c8aa376f9dfbeb3d79db3cd65be9ccf33ba426e49221e827cdde71b22f815914f7f05fbd0de7e1277a30cf957d3cb22a8dec91114861932ecd68dd2cac7f382eb4a7cf16df557bd9ea21e79ee88578d1ead29f3e5a2bcfcd91534aeda1b57b4609679aa4d5b2bd55efc51114f8ba21fd10ac55e2967964544289546a6949b8a4a6e09b42b614e85f6e688686e893faa8df927cc3f4b2af7944289526a6951bb66d0aeb68a5bb79d0bd0dff54d3f1bf927ea37944a9352ca69eb6fd73d7addbb9dc156f6f829370bdbb788ddc49b1825bf34b29a685e86ffaa69f8dfccbf58bcabd4b29a591fc7767af5ce85e86ffaa69f8dfcc3f57bca594d3289512ff3ef6e79bbebf8bcdddbe5274af3ccca4e9ca4ebb6be0dcdd49db949dab377accfae6eed6454 else 0x9a9652dfb6526ce349bfc30b77591aa4eb376dedb852deddb8994ee6b71bec78b6fb8f76e07d3bf73fdabbfcd68aed5eabe68d6985fea423f617ec3febc486795dabc57aaf95a242371ace079dfa3db7b9f61dcffb617761fdfbd313f62b35dabd57cd1f5317fd48948a7ec57d8bfc8848a795dabc57c90caf5225ef3bf7dbafcf3e7bfaf1e576e0793ecf763e5e7dc7bb3139d3154c5ff5229fb17f633f22122de57aaf1225229f5cdbbbd6eedb8f76afbe8fe6eddf7e6ecf5ebcdddbeac4ce1b7870af9bb3d7aaf9ebb70dd5a7dc6bb486fe8ffaeddb87c61e7db15c62fd58cbb831b77ff7dd8ed98fba44fe0c537ff5cc8dfcc8a48c48d489698ba643fa91a91efd90fb23f916918920f246a44a45247b767062927f8c847a617762f763089fdd8dcc8948a698aa62ffa914fd8bfb1df90891891af245a44a452a46dcf5df9d12d30bfd4847ec2fd8afc8979522422b1fc49630a17abd7ef962b3225a62a98bfea453f62fec67e45bc912914dcc54f4c5f5dd8cf6c6eec7115ebe7ae645b4c5d319fd48b7ec67d90fc8f7923522922dd98b9b736b18b46de74c75321fd48f7ec87d91fc907922d5a246a47a44fcef5a2b4568e2c54edb78319bb1d991691ad3194c87f523dfb21f647f241e48d48b48f6e63273eb9dbce98ea643fa91efd90fb23f920f246a47bb66de7d31d6f3a642991fea483f647ec97e48bc91a91e92) else (if i < 23 then 0x917f86578af1bbcc633063abeedffbfdeefaf164273237eefaf9923fc8f6323b70e152791f4afff643923db990f5f5cfaeded9299e3273e3295e32b3524924dfb27f653f24de4944926dce74c9d329fd4937eca7d95fc947924924d0377ce74c9d329fd4937eca7d95fc947924924df339d3274ca7f524dfb29f657f251e492493679921bfc64e329bb2b6f3251a65a997fea4a24b3f657ecbfe4b3c92a928ed9eb991ee74cad32dfd4957ecb7d97fc967925125523da6427ce79657cf8cb724a24abbe7cdde6dcf3be7ce2caf36e79ce79db3cce596923e9e32f523e9fff8ebfedafffd7ecc664b7f24b33bb2f24a3e7323d25da6566e6637eccce125feef521a848d3d59aee487f19bf5efc7deef19ce497498548924934936daccce59bf59234f5f24d249202f8a29ea48d3af24939e39e7bcf5ebc80fdca29cb378486a1234dfc934924ad5f3243537f33cc931f89b4e599cf690d6dfc930a92d199bbbc86df6f7f339cefefe66e66f79236ee46bc9349256bb3cf7ced91ae7de49648d79bb3cf79921ac4ab8f9eb3b486b6de70cf3963a7664ee9134e32dc924a91255b99392269cf99e76cf2497e199e6e64f7fab2d8fceecbfd9b9dd9cf3733bb79273d63421a848d094a549978cd12cf324cfcdacbef21a848d3925921aa4a7f8cbcdccd6fe563621adcf24ca435bba669d6799e6bdf39eb3de771a21ac48d894a91 else 0xef299486b12369e48bff766a93cf59e6dcf349b8357319bf6917eb1d243692474929a7921b492ad3213732db495f5da44d08da4924dcc74c913499c73757769f2a1a673b57752274cc924fae7722ecf3662b358a43248a4a24d24d7e39ba48b776cf5245ebe67a92290cf79dd9258d086a128c928fb8ad27f8b6dd93dab1a90d5252b85635b996dbef6e7ae1ebb6e66b6f4cf616ffc3d7d7cfaf7f5ebb77dbae76f0fafae16ffc76f0d79e33fb7af5df634136b4377c8c571cfae7cdde67cf7b9a247d37e3c7bf4eed1dbd3cecd25cd2e3d29e51f49d34d35b293fd79943f8b4b776f9b777db4fead45bf1a9e35453ffafc940942946952f6d4150c6a4a0fcb5450d3b6ae9ac286854fe71ad283caaa7dae286855fd4a0a150f6d794cf1a7e7b94694895cc6bca6fafda7282850d0aa4aefcca04a14a34ad69ab28285434d4940958ff528128528d2ad2992a1fb4ff6a7f2812852a52b92a1e4a04a34a44a74aa4a66d6867669554e9c7e15e5a72929efe351de9a929299f8d577a6af3e4aaa792912a5edaa8d5e5acedada6b8a74abfce3505653ed795bf52a9edb0e79ee52257b4d81594fb6256257fe65225425734d4954d35653bfd4a44a64ad4b04aa7ed2fda7fcab4af4a67955254a54252375234ef35f897caff553ca45bba77f9c7dfced62534d094e25796979552523a676f3e6799e7f9e5234aa47eb0af1a46dcc1))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x29e6e6967469f7efdbbf76a3ae9d3e4633d24e3299f1a9cb55efe356533de9accfc6b7bd35d9f256d3c94c94e906958f6c246b4a6fcb5ddb5f4d815495bf9c6aca6f2ba9f6c4affa94d42b1edb2e79ee854b16818a6a15d4fb645350ae50bf994c94e956960d3505350ac69ac2992a9fea53254a57a58a55bf6abed5fe53256a854aa792992a120d29d2a5dacdd3bcd7e9cf837e857966dd3e2727a06c584db9a1520da06a69ffa94cfda7fb51f94ef241a854a6539443301b107cf9aca19fe50d4aa17eb0190d5e603ec3ba776131e5a7aede6539e537a71299fe659bbef49519ba14d4ac139e50dfb6be674f566edb79ee9fa560eed66f494d5e610337a79eba34f36b5095a4dde0b7929e98fc6a72d57bf8d5f7a6b33f1adef4d767c95b5f1ae29d29e8563db5b1afcb61db634d915495ff9c6acb0afdb12c7ea573db67c6d38daf72c98d9967f4da46d8b4fa96752ceb994e94f42ad2c1a6b0ae69af2a9fea53a53d0a94b14b54ae7ed57dabfca74a7a15e964954f254256255a54b8b5137353b354547932dcd5e74d6535bfd4ac7ed6fdaffcae792a52652a92ad2b1d9ab9265b5ac26684ca4cb9d35b4d7ff52b9fb5ff6c3f2bde4994ab499b15895cfae76932f52659265265f1ac9b9add9af2b3c996d6c316c766caee65625834d8d367fd4ae4b27ed9fdb4fcb3792b92bd2c52c12c9bb28fd44ebd7a93ae74cf535f else 0xfd4ae7ed7fdb0fcaf7947e113a95cdb9ce99ea6bffa95cfdaffb61f95ef24ea57253fe3929e853bfcfbdd9e4997ecf46beddcd86d2bff69574e7998d8f3736538f9ef3c961fe3631b3b774abb7255da3696f9acedeb33b676fab6b1b6ba4ca53a55a4eb255a4efe32adfe4994a7a9575265265d1b79b9b8dfdfcecdcddb65bff6dd79f25ba5c3db771bccb7bdb7d4dfe71c02f69f706a5dbdb85cf3dcb84c169c22f69f70cbd4c1fccb74c069be2eda6f0bf7fa96e97c984976fdbcfb7ff97898297cf25c25ca5d25ea5dbbb733e375dcb97cf6ddc6f32def6df537f9c700bdafdc1a976f6e173cf7305a708bdafdc32f5307f3301a6f8bb69bc2fdfea5f26125dbf6f3edffe5e260a5f3c972c97497a976dcdd46ed274e9bce9bdb693a77a6fbedfe74e05383fd4be4c07edffdc1fcbd4c07949d0bb4bc52742fd2f9949b6eea4d49be3793737bd7db7dd73f7f6dfddeb9978d3814e0ff52f1301fb83f70bf305e4bd4be4bf4c06eca269d7aefeb9d37f4e07f52fdfb81f707f301e51342f92fddf3d37f6fae79d3814e0ff5301fb83f70bf305e4be4bf4c076c6fedf5b79d3814e0ff5301fb83f70bf305e4bf4c07adbfe6b7679cb81cf6e0ce7d7770b670f3a982fdc2fb89f986f260a5dff9db3d73a70a9c4fea61bf713ee2fe623c982986dd9ce9c2a713fa986fdc4fb8bf988f260a61a5fb359ff8e17dc4ccc1fe64c37) else (if i < 27 then 0xee14f9f3d7a9814e799eb260539f79e64c0a726057cf79de605b9302d359f5cdd92fd92ed30130592ed307e67bcdd2ee9eecc53f8e0ddba5dd6e713df6eddbdf6f9b9c5e9c6f36f7f7efb4b8ff5986ecdcdbdfbf6dbf7ebebdbd7c7127171f4dbc5c8dab676e26f6fdb939e8e57ad6df8b97a494bfbe7a399bf7991f998e994996d39263529cd319fea63263a652663f723ee6fe63264a663c98cad932932d32131db8de7171d1f6e9c8ddc929bfae2e5666326434e3d393fd4c87ee4fdcbfcc74c94ca7947ea319321453fcf5f7b75db3885dbd1c7f7d1c8b79e74e4d395fd4c64c97ee3fdcafcc97945263a64263376710bc5c74550c6a674174e3ff5319fb8ff723f31de51498cdd95f38fae2164624d56de747f4c6ff5452463f0bfb1bf918f24d695f28a6dc0beb9d1fd31bfd48c7ec6fdc7fcc6795f2462b6fc4fe672c6d73ce9c7a723fa98efdc8fb93f990f246263263bb6578dbcede747b4e3ff5319fb8ff723f31de7aaf1319ceb47b3edc7d3bfae5c8e4c64c76ecf5ebce7b67af5e638fef97231f339ce3f7e6ecf3be79df8e7172795e53ee554c86bc992e2e4fbe7d6dddf6e567db9738b993cf1cdd39dbc5cedb998ec999fe391bebc7373a99a98efdc8fb9df99699af265a66263b6e5534ce8aa9c8fea63bf723ee67e65bcaa531d66fd9676ccce79d25e939fd59b7e9cf957ea97965966dbb12fa73a4e515 else 0x7f554bf2afb91f98ef2cdaa94c3ff1390ab2e45df582eacb99bb9a524833a73a9cffea65a673f733ee7fe63a673c99a996ece64f5d1cecf4992e74e7d3a1fd4cd4cf7ee77dd0fccf79339335bb1ced39d39f4e87f533dfba1f747f341e4ce4cf7773e73ccc973a7429d1fea683f747ee97e68bc99e9a0ed9e9d033e99d3a14e8ff5341fba3f74bf345e4cf4d04aaf32fcc969ab9cb95e71e5ccf3e3a1c99299699edd9e74cf9e67998e579cf1f3339733932d8e662e84e7cdb66ff2e8f25553c74aa5553fff7d7f29ff1ff5fba7ccf267a68b38ba138ba52cdf9549a4d3a738ba9efb3abdf7758d4fea6553b75ede661ffb763a76719a7f6cd8f32bcd6fe4d44d559b4d64d76dcf5ebcb2af79ebd79896e663a9a4caa6fc6b67aefe64cc59b76cc9954e4d3ff339ec6e655bd6bc795b2cdd90d4cd78f793455e539ef3ebea683d79b73ce4de6df5e39bc998f59bb779c73ced9e7184d36556fe9cddff7467794dfa3a5a3a84bbb76662ef3dcc3a195434a95de6b3c758ccaf326afdaeb4f3a3ae6550d2a726b286f137bc9954e679932a9cdd9d01f1f9c7c75f79ade61d0caa6fe50c9955b701f1e330f5995af99e679543de4c3a1954dfc9955f265da79357cd2ff0a66bce930edcf31cc30f7fbd79ee87a4f35ef9f59ec2279e3adb4c3b195634aa553c9aa99569e579feeca53acf36e79bb3a79a4ac3ddab1b187a4cad269)) else (if i < 30 then (if i < 29 then 0x69e7acf26634d5cedc7bd7cada9212ccedc7e54149df8d7d45b5025f5219b8df7fbefd24e3b56dffedc7266261a65269268369fcced30d349f7930d99dba4d0fef3757df261d0d26667dd98a1876fe2676916c987534ab333f3febbfcc84d276e39d955bfcf4cedddba6db2f5c7e76efd3bf196dfe7beddfbf9c7bf6eee5edb7a74dbf726696f67377dd30e9deeeff7c66650b6f2da9be798e6990e0eb4daec5dee315e7be9e7fb9d9ee31a78ed77b9dbee31a76f5da6cfeced14293f4d1a2295bb679dddcdbe6c946f5ef6c9fa1b3f26dff1ddb7a3bdbfcf1dfee6ba6ca6da6e34ee9b543669f780daa1b34373f3369365375a778d7a53c26bbfd4d74da4d94db4df4e07ef07de1fcd74da4d94dc4e07935d36d37937537db9d89b1dbd3e74efdfa74eceee8ef79369371eddffbc11e1cbc5dbc74f26797964daf38a9f79aa703dbc3cf3dcda4e069e138a9f79ce24e0fccdc4e569e336a86fb4f01b49c8ff536937138d39937dfbbbf783f36938538137de4da4de4e24dc76ace9d9a4ecedf5d9ddcbbfe7c7836eddf536937137dfbbbf783f36937de4de4dc57f4b33d73a6029dbfea6d3f76feeefe6e3cafd36945b4193e76e580f3e3b7cafd369db3ce5809e7eedced45d3c776ba73373d17f5945e9e6b2bf673f5cf545a6d26d7ff28bad3013b3bbb7b77f3f6f02cff69bdfc9b89bc9be9314b33cf79d999369e49872c else 0xccf1dbe4da74cf3f76e76efdfd76ace8bfa54de79e64cba2fffbcf3b56765fdd16f3eece52b13bb567a57fa792ce93b6c9314acc0c9dbbd66afd369b0d26d6039eebfa795fabfa76ccc7332edf6eed3bf9c780dcafde1a996f6f173cf75fabfa1c2d3c46e57ef19b89c3f99c0d3ba65b4e61beff4f02fd5fd0de4e24cb7ee67ddffd7eafe86d270a6f3c9309b8996f8c04ed2a1f6ccef271d9a9bb9d3994edff5369fbb7f777f371e4984a84cb4da48a77c938f4c5db27299d3534e67f532dfb99f76ff369e48a4a84cb7697d4db2b4a138f5afcd7ec5fe453cad1fe6bb679271ecd66d62cd7fd9a92b1cebe35bb73df52292a12b1fb53f6b7f2292b1e4a876c93fabaf5ce98ba6a7fa950fda9fb5bf958f245254374cda2fffca0d5fbf62e6df1a9cca8fbb3ced9e66b32453f62e6dedf3d76ad29cf3373533bd694e7de79db3c951fe522f62536f6ad2dcad2c9fa4d67d482353b4af49c57ead12299bbe568915f1ad5fd3f92715fd7ac6c09c49c49c49c6c6fe6d7336738b77b6e2dddf7eddbf5fbf73352dda777eefe74f0d3c5fd4cb4cd4de4e17ee77ddffccb4dc4de792dd369381335d1b89edccf732def4e77ddbce9dda77ffa9b49bcfddbfbbff99a9bcf265bdcdc4da7673239c6252d76ed777a9894ce9dfa787fa9c0fde1fbc5f9c2f26d26e26f2703764c47dbb66d50c473a76e9ddfea6e3f777eeffe6f3c9b49) else (if i < 31 then 0xb8fae3b6623d64c44c47b7766d77f6784bc72dee7a6a6f2703f787ef17e6f270bc9c0ed92fe9d74e74efd3c3fd4e07ef0fde2fce179379381bb1df2feb9d3814f0ff5381fbc3f78bf385e4bf4e07ee04dbe3c399c1f7679db3ccd664bf7ee04dbdbd79e74daf0cf3767a78b9385383fbcd67d73de7adb3712fdb73b4dc4bff9fe7af5eb376ec7013e77f7d9e1eb6f4ef2dffbdbbbebb9b8ebdfd65fbd77703778bbfbf5b7dbc73e3c9773e9e5bb9eef367e3cfa73ceb5391395399fbcdf79ff38d391399e4e34e5767927ae64fdb3ce9e5a79bfa9cafde6fbcff9ccf272272b7596a6f9f3e673a4bd3cbfd4e47ef2fde6fce579659391db394bb2d4ce92f4f2ff5391fbcbf79bf395e5964e476c990f9ccd0ae7497a727fa990fdc9fbcbf9c8f2cb264374dea1c7ff4bcf9ebc7273323e7af5bbccdbdbcef9ebce99e66df9accf5f2cb3f4bcf3776727bf9ebbfc9c54e799b9df9ebbbc87153938db73bce2d7cfbcf33c902fbc9c54e76ce938a9a79bb182d2715f9f79e679f7938a9c9bdfdbbf3d6bc9c56e52549df66b3ea273b3c868be6c7489777ed38fe4e3f3896599fe6e662c9acdbf2712cb7cf7fff8ebcf7eb3e7ccd998f22f8e9e5bbc79badaf3f7d3bd67feb38d6d499a1994d9cdefee92ff57a3adbefb77eef4e9266b6ededc5ea99bba3d7bf3fbd967b7b6edcf71b0f53abe77766c7acd97a9d5f9d9cf07693c9 else (if i < 32 then 0xb6e7dfae8f5efeb6e4eafcbdf5e3e199b29dcd3df4f8ff53b53613c1fbe3f7cbf3ad3b53613c5e4ec4d94ef4ee4f06d76a419d1ecdb77bd3dbf7bb3675a4f53dffd4ed4ee7ef77deffceb4ec4ee79164eb59d4ed77cf69ef7b96f73d9dc59a7b7ef7674f7d3e1fd4ed4ef7ef77df0fc593ad3b13bde59d4ee4ed6b3779b96f3bf77b33a7b69eefea76bf7bbef7fe75a773c9d89dae99dbb3d9b3db9d3dd4f7ff53b9fbdff7c3f3ad3b13bde4ed4ee69ec9f7edededee16fe4ec4ed66ef7e674cdde739e7d7776ff20d5ba75d2a75fe99bbcd62dc1b5dd3aedc893a29e6d7b19d6ee7727ba7b4d9f677f64f60f761235269c18e251ee762ceb4f7fdf0cc9669f1a7cbfa9d89de9e2fdf0fbe5f9d69d891a9dc9e2f275aceacd278277b6649a7dfbd27bec7664b34f653dbfd48d4ec7ec77dedfd9d4ec796693ad235c13d3d73a63a9ecfea75bf7b3ef6fe763c91a9d6fae49aab35526ab731d9d8f6491cdde98fcc9669eda7bffa9dcfdeffbe1f91c9def2cd27627738673a63e9edfea763f7b7ef7fe773c91c9d8fae49aab35426a9eb9b7d7adbbb6b1f77bce126ab6ebf7b7ef7fe773cb349d8f59ce9374f6ff53b1fbdbf7bff3b9e59a4ec6b3c9d7f86cfad26a4dacf359b53776ef5e59a7acddbbcedbbb67aede67bf59e499adddbd26eed9b7b76fbe0f6cdaf7eef81dd4ee7726ce8a7c7ef9674f9d3e9fd4f14f37ef97d else 0xf4fcee41b41e09e6f279278bba9e4b449a747bfbd3e3f7cb3259a65e9f3fea78a793f7cbef9fe782793c92c9e2e99f7ef4cbfdf1ce9f2a7cffa9e09e4fdf1fbe7f92c9e4f278a783a32f36f3a7c69f2fea78bf7cbef9fe793c9e09e296949affcf6dace79e75fbe3f7cbf3c5e4f07ace74f8d3e5fd4f17ef97df3fcf2793c13c5db2a44887ae74c4d3e3fd4f07ef8fdf2fcf1792213c125bcce674626bfefafff65f3223f992599b7deb3ff3f62799e632fdb9feb3952d122139d395c1899f6f8ffedf2bbedf3cf3cbe95f6fafaf9ccf369f4a7dbfa9eafdf6fbeff9e09e89ecf279279a7abbe6d7c6efba59b1f33bbfa7bf34d34fa53ebfd4f47efafdf6fcf04f24ee4f5793cd3d1d33efd73a7be9f1fea783f7c7ef9fe793c9dc9e0e9951b9a6ab437449fd546fc93ef7fe773ca6951b6673a1ba24feaa37e49f7bff3b9e534a8d4b5bdeccfb174b39d0bd0dff54d3f1bf927ea3794b29a76c17dfd73a1ba24feaa37e49f7bff3b9e534a8ddf06fdfae74494f7ff53b9fbdff7c7f3c1e5469dcee491efcf3eb9d3e34f9ff53c9fbe7f7d3f3cde4f04f276cf4f89e14ce9f1a7cffa9e4fdf3fbe9f9e6f2782793b6526f5afdf1fbe7f9e4f27831f1381381381f57866ce7efd66edd99ce72f9f2707fbdbf7affcf5df4f0cfaedddd3efebb7cdb9d3a790a7af7db3decd9e677faf99f7c367d5573bbe8643664f3fc327036e7)))))) else (if i < 49 then (if i < 41 then (if i < 37 then (if i < 35 then (if i < 34 then 0x7ed381dbd677ef9c3dfde7ac92a60e4f36d97a7bfbfbdddf9d9d39ddea4ceae9e1dfb6cd9b766defb367decedefbc99b5bda72bc7d3adbef6f6f1f5eb6fdc35f6aef5f8fb49ab53a6973ef6ca2544a3e84fd3023361affefa7468ede2ec8e251a75362f74d707aecf5b79faf35bd073f335d3d95126c27534fc1ed4a7e4f67f3dab53d93613e1fbf27b53efd1ecfe74d8f65449f2f26ae93d93613a93dd3e1b48e6e7677ff63d777185a6cd333a9a7e29f9fea6c27527c3f7afefcff27c3c9b08727ba7537484a598c29ab8399af834ecd3d7fd4ea7ef5fdf8fcf7793613a9fbb335b33ceef5c9aba4e9b9b34ccd7d34fc53f3fd4f87efcfdfafee9f2f26ae09ee9f0d64d9b738e79d326ae9b9f8db99afa69f9a7ebfa9ee9f2fdf8fbf5f9f2f26ae09f09ee9d5fbdba9be4d5c1ccd7c1a7ae9f8fea7bbf7e3efcfe7c3c9d49eec9ab8397ae4d7c1e4d7c1a7e063a0a9f9e3f5ebfd89d054fdc9f3fc9f0fdf961e82fbf5c7f3f93efcf97993abcfaf3dd3e19ddebcf993abcea63f07557dbd7ff27538bd7beeff86ee90b6ec99885d73a7369f9fea7c3f7e7efd7e7cbc8726627c3b62bc2f7e74e6d3f3fd4f87efcfdfafcf9793313e1b339d39b4fcff53e1fbf3f7ebf3e5e4cc4f87486526bff3fc85d4d9a56799366dc87b72b24d5d3bab7fea403d2c0eaf12a666be90c52ed0c539bfd4cc7ee6fddafc3d365e4d5c10c52e else 0x998e8ad935704e9b6eb0d863ae66be087b4b0a737fa998fdcdfbb5f9d3a92e9b2f26ac843d331df26ae0e66be0d2c2863faa5df8c7dcdfccc790f52ed67af3664d5c13a6d99af834b0a18fea977e31f737f3a75198f26ac843d4ba19fa673a56d2c3fa87bf587c63f4bbc8621ec56e56143031c8a9cde3b5ebfd89c8a9eb9367f9331fb9ac3c8beed71f9fe4f8f365e643fceaf4ba6633ccfd61240537f3ccd99ebcd76e1dfa6b3efea3126ae0900ed0f43fe64d590e8b0935749d36c581bb7405d945851f838480fd9cdb2407928e66bd4804055ab4a2a76bfa9009989b2fddafbd7f9d3a8ea7935704804cc405365b14526ae0dce6dbba4a399afa4cc56ad3b54f5ff53a9fbd7f7e7f3e1e4cc4d94ea70b16846b26ac86e437b6388d72c749af82c5fe4d7c162b4e68c4ca9dae3d7ebfd8932a7e64eafe4d97eed30ccbef5f1fafe4f9f3a9e658be46f9f1ec54cc4d970434dcc71297ce9cda76bfa9b2fddafbd7f9d4f246a6626cb8c94d3d6dd911a4595cc763f7252d973679a76862654f5f1f9f5fec49953f527c7f2753f7ad8665f7e78fdff27d79f0f3246f999e7cf91a9b29d4e2c74736e76b3a7ae9f9fea7c3f7e7efd7e7cbc9b29d49f09296669c5364a363d738bf37767e8f8f252999f0ad5a7e69fbfea7d3f7efefe7e7dbc9f29f09f4e0fc8752dc57e74fd53f7fd4fa7efdfdfcfcfb793e53e9f5c91c91c91c) else (if i < 36 then 0xe19ba4a5735ab46d4c7ff5239fb1ff7ebf3e5e56a91ce3252d9f5b7fc9ab824a52bd6799e6cd6c36935749d36dd8f66bf1655249549a0ee27d7335ea4724a34d5d3f5cd4f97efd11d4fbf6473f9d3a88e5249f4f26ae091c928b289549f2e0273731f6cd07ae74d5d3f5cd4f97efd11d4fbf6473f91c9f4f2472ca25527cb8b573773a7ea9fbfea7d3f7efefe7e7dbc9f29f49a15e9fabb866e7eed9a15eb99f4d3f74fe7f53edfbf9f7f7f3f1e5944fa4fb6dcefeb9d2569fbfea7d3f7efefe7e7dbcb289f4867ff3bf1cddce92b4adfea18fd5bf7eff3e9e59443134299d7a4ae776dddc55b26aefb9fbb7bd2b4ccd5c0c8b1af73e935f453f87d569fd3e9fcfabd4fa4fc7efe9f55fbfc7d3f9f49faf27d27da7e3bbf926ae093ae66be92c1a67a9b1fea583f6c7eec7e6bbc93a960e91ba00b3ed455ff4d7ebccc07f993564236e8a29b9796d3e9a0f5cd50d14d33dcd50e93afc206e9f6786dfc6d275e46d542876ccdc116fae74534cf735275fb3c87a7db143bfa1d2c1e50eaa1275116ccdcb2b7d73a08a29feaa87e53f67bf275e44543aa86dca7ed9d04514ff5543f29fb3df93af287550a7e935ff993d10d4f4710892fa98101e2e4a6b9a7d5434414cf7f5275fb3df6c7f2c1e550a7d275df25f69cf3a20a29feaa87e53f67bf275e53eaa1d08273a29a67bfa93afd9efb63f960f2a849d6cb1e8b5fd2014497e else 0x1fe6bd679d325f699305ce9114a1fea00fd43f29fd50f2c7401b3260b9d222943fd401fa87e53faa1e58e80275b664c273a445287fa803f50fca7f543cb1d0070ce7488a50ff5007ea1f94fea87963a009836cf0ce7488a50ff5007ea1f94fea87963a00ec889ce943453fd550fca7ecf7e4ebc802a877a0689f67750ce7405441fd53efc83e53faa1e502a7dd339d015107f54fbf20f94fea87940a9f43fe4f24f24f2601675a20935749d36b8a70e1bb967b787fe1e55093ada533bb3c67bebd9b1dfebe49d4b077c9d36e5955994e9d57649fd166cf33ccab9547ce39e66cc9ab83efebe6ec9ab21e74ed935643c992e726ae0dc96c3cb2add9e6679c39cfbefb312c74db74d7f6eba7f0ffffdf0fba7ea19e9fa57fe77b32fca5997966554394d736d2fecbd2cddeb8e6dddebd42fd97a7bf3a62b3adb12a1aba670efc35ed6724fd4d5a1eb4d862e94294aa9947d09fa1ab4c49ca26cdbf0a46936d1c70f3b652ff52910f52ea99543f5da494bd3ebd0152efe7ad92e8e3c93fa4f5b25d54234db93d6ea654540573a5dd2f7faedfc71faf7e47fed513c9ebbc691c6eaa69fc5d9eb875d17b24fe9c08eee744f453fd4a4d2a2550fc8fe53faa1e54ca89de0748a4c91f35f2a27f927f05454a81fd65454e6cc93fa7305ae74a4a27fea5269533f27f94fea8790354c8e7e955d29493772bde471ce79fe49fc103a540fe)) else (if i < 39 then (if i < 38 then 0xb207a79f3beed99d284b69bb86ed9c6df4055b5b91d24fe93d6bb290dd6574e64fe903694d4bdfea52691c7ebdf82fe847927f04f5d20682a38ed24e9862909f90e64fc8694d4bdfea5248471faf7e0bfa11e4151c62989fe0395ed028c741513f0a7d7fb13a0a8aa4a4e02a8fe4a4e02a67e4ec3d05f29e167f2abf543cc8e7aa7d08a99faf67af0173427d67ae991c74c93f826adb327f0681689ffa94982a67e4ff29fd50f24fc8508a99f35927e43cf99e60293f826ad883724e4fe0d148c48a8ab859ebfd8922a2f92930557fc94982a97e54c322f967184fe483f55bcc93f3f537abbc9f90aa154b8649fc1356db5754ce89e8a7fa94982a87e53f2afd52f24fc854caa1427d94a5015a15927f04d5a1eb7dbb13f27aef9ebb7999e7ccae94a3a649fd26ad8f5b6456cc9ebaa8a73356c946854f5d14541f6fea52543eca8552fca7e55f9eba952f24fe09eba928aa1b054669762e89f90e7453455fd4a490aa5f957cb3f55bcaa154b0a49f909eb85b156792ca2f189951df184f5fec499532925260aa7c83fe4a4c154aba7e54c332f9df184fe483f5d3cc9ebc0557e49f9eb22572a97cd9c6cd345524fe09ebab6d9b3c93f21f33b76f326aeadb8529ea96c15927f49ab63d6de1507b8c8e76dddb743e989679f0bc945964d27327f4aa555aae68b1534a3b54bfd4a4a87d152ae9f9dfd84fd52906f24fe09eba95 else 0x2ab955aba76c93f826aeab4b3355b459477fd4a4d2ba7e77f613f20de49f90aad5d3be73a2ca3bfeaba7e77f613f20de556ae9f339d1651dff55d3f3bfb09f906f2ab574ef85993ba6106381531fc653d7fb1381533d249ff2473f63d87817d94e345fc943e49bccaebc9df20d2399affce07724fe09ebabc6103dda693993f834c7d329fd4a4d241a49bf653ecf7e4ebc9eb8441a47249b7649f90e74c2531ffd4a49091cfd8ffb29f926f241a4738da287cb24fc84f5c2d913771e58420dcb084fc8698f18995329c67bd7fb12654d1494982d1e4eff25260b4249bf6518665f67b8d1ff251793af327af0168f20fca1f3d644d091c926e117a4449eb85e2e36ddf2695b2c2531e3132a6538cf7aff624ca9a29277f924dfb28c332fb3dc68ff928bc9d7993d7808bf907e50f9eb221748e4935947c4a9a4d649fc135756fdfc93f215cd279bb8649fd26ad8f5b68b8653fc3a0a5967327f49ab617572d2ae984e6a52545d20dfb0892a7d8f01a7e7aea239e49fc13d750bab942920ddb24fe09abaaddaabcc29a55d2e3fa949a45dfae3ec27e41bc93f210a45ddf24fc873a55d2e3fa94921177eb8fb09f906f2148baaba564f5d3cab287ae09eba7155c9ebab2b8ab2ce745945bcd558fcb5256fb08036fcf5c220de4f5c217556ab1ebb71d2e3c2c927f79eba4f5b13f81993fbca0d10b6a19b74d3081f54a57f49542a) else (if i < 40 then 0xb4c794970faa52a526820dfac12550aafd56035e7f3d704f5d414f27ae09eba95887ba2ae49fc13d75114e64fe0d2c28b7fa949a522ab1f897cb7f563c9eb841ea45bb24fc873a585097f529242917e25f2dfd58f21ea45db39d2c284bfaa45f897cb7f563c87a917eb09c04b348fd670c87b650545d2a87eb0927e43c03cd05f6e799b3590f6c5849ebab0031b4ce59673a4bd2f39a9bc8dbf5e24adf1201b7e7ae1245e4f5c2412cb236dd9ce92f4bcfea36fd79f03fd04f2cb236ed9ce92f4bcfea36fd79f03fd04f2cb236ff3870c9eb21d92f773a5e501f35413f0349487e240321fcf5e0291793d780b2c8da825a19c35e599691324fe9356c7adb64be9bbebcf2bcd3ea0777c12b7677f27aea6591b522dd927f4f897d28fb6578752753cb2c8da7c3a6794db275536c9ab6d12fcb2cc9eb63d751eb6b12f3a7d78f99e676cf263395e49ed54bd793db4a5f4f596da73be79d84a7413e524fc4e4d5b1eb6e76dd968a5480552a09e0188b9f5dbd505f26aea3d74ede69656d4dfc9eb8222dd93575640d57427f43453c1cc67aeae504a6db686b4da079f28255adb9114f5c1db26ae868a69e6e9034bb3cd99e6ece93d70b49ebaa76e168a72d1f4b293e955d5a34f27d2abadd806d1a59a79db136d1a79df3cc9ebaa736da88fa451b6b26ca46b1647adb4e6daaae99a5e98f3dacb2abf68524c4713f4356874d0f5a else 0x953b4be6b851f427e8254f5e9bb552377321527ebcd6c5e6643b873ab6691bff3b74ec8d9af5e70e6b049fd3a2f3347daac836eb5f39d9bb6246bebf3b71dbaa89bb9a75a9eba5254f60febbb876e9272967bedc35522cdbb7d7d5af4dbc76f9c75679ee4fe9dfebb753574d88ca8a243513edbab2df77bf5267561dbefdf4f727f4edc3a77fafd76faf5dfcd64c7a4e9c76664add06fd64add1286f3be9676f89c99eecdf86564a6aa56aabac94d559d48eaf799929b494cacd3b10c556b2ca19fa72462a8fa13f4356874d0f5a095196a553c9469b6b2d5e57a918f3254abd649848c70e389f18a93f73d6e25752d393d6e257bb231a51f5356a25565aec67918d2255dacad22586243ce723121e595fb16b231828fb9ab765afc8c60e9918c1e7489d2bef23121e46243dd0b4aedf38646304d5bb2d76353918c114fb298a7b5a48c48791890c8c701e7391890f2312113f9b32b7ab2dae7c5a48c60895d8d4e463074c8c48791890d991890f35db9f7918c147dc4aec6a72318225713fd32312147ef1bbb1adc8c486ca429e6ce3b323121642fc8c4870b753c921491890896fe621c63044afce9918d28fb1d3512ab2d7e23fdad196ad596aac5e4e9ab73623e463051f627ea257f758bcdd9189f8961f3ef2312147ea58d3991890a3f713fb4d5de257e79c316a4dab6572c06b2bca411189093fb8d5dbcf30488fb2f))) else (if i < 45 then (if i < 43 then (if i < 42 then 0xa9e09c8c60a3f513f612bfbf38c1296e79ae6d4f7918c147ea27ecb1a7292ff2a7a5b9e622c62424fee65aeb1b735918c947eef367decf7cdbd958b66542ab9dabb5629ab5db87c92b6c32492b3bed58d4d5dfef248ab1a7764a98649b594562e3922d58d65634356b624e4634a3ec4fd8f5afb4aefef6cc37918d24fd8f5ab28c528c6093f6356a74dcc37927f41d37c299a41318909abb8e9dbcf3058e47b18918c147ea27f51ab63d6fc8c6093faadc93f9fcc8c4879f2c9d2dcf37646380f3ef231828fd44feae463052ffdd1b4b73cdd9e6ec8c701e6b87c986c93565058ec4c34e9a9d35c3231a49fb1ab612a9c4f231a49fb1ab612aed918c127f49aba4f5b895f93574ef167bc8c484d5de7aebe6dc9abc8f9c7231826ad8e9af26ae8db231213574f3bfcdbdf2313f3a759eb87c9eb879c8c48799f7918c127f51abab918c127f55d91890f3b646243ce3920934d3453d6b7649743287adfcc9a89eb5f3231a51f627ec74d8f5b5596af231a4e9b1eb6df2318274e93d74fbf2318274e9d2ce5013fbddd367dcb674c8c609d3a4f5d2255e46304f5d323183cd9552d4d656b54a3988dbbb3f488b1890f3b646243cd6dc9eb8f75756ef9eddfb73ef231a51f627ec6ad8f5b095996ab43c8c6927ec7ad84adb646304d5d2d94e77c8c4879c786462426aefe6b2313fe6dcf3a23646304f5d225a5a1e46304f5d3231 else 0x83cd94e52cc8c60a3f509696429c8c608969b73cdd4252ec8c484d5d3c8c48769eee1077dc0a97646243ced91890f28fc1df23121e49fc1ac8c6f47e927f49aba4e9d27ae912d2cb57927f49aba4e9d27ae9df112318274e965aab150cf3e625062428fd437558d396cf6e74c469da89a86592fd11f231827ae965aa61a8679f13b2312127f5321530e9cf7918909874e59cf04520d99251651433ef6624463044b49c4a19e6ec8c484e279ef12a312138a9ca49c313ab950cd65be85b50bea111443d196a4a212f52f165ab2df42da8cb559165bec5b50bea32d52ed92dac5f5088a1b8e396fb11169f221499ce5bf496da4bed2446943e9989065aacb574c4932d565aac97b2d4f549cb0a30a3d27d3553a53d51250cb36cb0d51e9ea89286744bc8c50d54e950cb36ddb324fa6aacdb6eef5b26b52b24fd4d54e96dce3ce4d5628062cd6e7231627d355bbef2cdbd7de49fab36db433fc9d37a96cd9f766d27db32c3547d0e94f550cb36e193ca9865874a3e8cdb328fae330292c3832c3828fb1d2e166292c3828fd474bef2c3a51f666deeb2a7f877d51f7c3e7be1afb9d37355c32c3518a23e84fd0f544966dc7540d31cb0e947d89fa4a4e9b6587051fa49faeff2afa4b0e0cb0e0a3f513f63d5c62b488c61c127f51eae72c3a462c8fb4fba3a92c321ff1e9a93f73a5c5332c3518a23e84fd0d5a093e76ed918b13f) else (if i < 44 then 0x5356b26adfccb0e927ec6ad2bbe587049fd26ad4f5449d2cb789279bde586a31447d0d5a1d343d688676c8c58d5aa19df26ade74cb0e918b1d353d6b6517467df7465265870658707f961ba3ea4fd4d5a9d353d6a86625d1f54336fab33aa281874a3e84fd50cc988c51b0e947d89fa1ab5433ef6eeddbbb70cb0e927edef326ad5ad3a6be2a2d56f539751954c6cceadbfd7aefffa9914db8598fc38f1f4990ca04d0caa33343d1c7d432c732655199b5dcf6f5dbd6de0aaf15a643b2c71ddebd488a32ed9efee4e3bc9c71b32f739dd964643b6c938d8b4efcb2eb32f70ca62b6f7dfbeceeb7b3a49c6cd77d74fbddc579e4c87b9caec05014895997c076610d5997cf7ebdc41381ee19438dd933bf9bb8c9950d4c7dc5d1ba332f9ee84a190e3cc9e7b8b53bddb39e9ef5f216fbddd3bfadd3cdb38ff15a3314ffcedfe76efeacbd36e3ee37a998a79b7774e3ea4e60e9f3a7a9d14d3e7addf3dfaa05ee22b32e3f3d7cf7eb2cca0e9caea9861704cdb9e935a2a3af9ee0ed2b3ead0bfcc1da5452bbfa8621afd5bf577e1686bcb3283a18f59b135a2a3cf7076959f5685fe60ed2a295dfd4310d7eadfabbf0b435e59941d0c7acee9aef4a8fab33a56d2bbfa85a1afd59f577e0e86bcb3286216cd26a7af9caa390774cf5ebcf79e73b3de799e6cce9f2ccd2bffd35cb32d9e935667cf6a88accab7b5752c738b20da7d6 else 0xd50b7b5bf3cf716696e1b4fae03516fcc55a5705b4ac117fa8822e85bf567d63f8622c883c83a1a85ba67cf6a88accab7b5752c738b20da7d6d59ed6fcf3dc59a5b86d3eb80d45bf315695c16d2b045fea208ba16fd59f58fe188b220f20e86a16f8a89ce9594adfea18fd5bf577e1af2168631599d2b463a0a95dc58faff6274156443f90d7eae61e82fac78b2fe447c41e583a08310d7bcd7eadfabbf0d790c41ffcdbb33d7a5477a56fd5d9d2c6965fd435117eaefacbf0c445e41d10435ebde6bf547d5bf863c83bd7ad99d3a2a3bd2b7eaece9634b2fea1a88bf577d65f86222f20e8821af79afd51f56fe18f20eeea8f7feccd7bcf5af6ad9e95da2c6ce759e7eb261c2fadb8b7fe437c5bc351579609108b67cdbeb6aba73a590c48a96dc5bfaff6248ab22dfc8abf5b30c8beb7e2e3f917f167960e04228abd77db9ce9654b6fea2afd6df5bfe2cf2228abd673a5952dbfa8abf5b7d6ff8b3c88a2af59ce9654b6fea2afd6df5bfe2cf2228ab3eb9fe43199ebbf4f4add3bece2b2b73efd2db6f4b7d971bf65e6fec0bad9cc5940b40540bfd508fc17e0ffa19e4551646d40a847acd8b6c362df7e798b34b7a5e7f51b7ebcf817e8179154591b7acedd96dbf3a5bd2f3fa8dbf5e7c0bf40bc8aa2c8dba673a5b52dffa8b3f5bfd79f8dbc8aa2cd679f5cedc382db6efa5bcf59caf391b67960e05667af5e679ebb67)) else (if i < 47 then (if i < 46 then 0xbf22d4afff5bf22cd9ebb598fc20cdaa7ef3d6bf5bfd79f8dbc8b3a673a5bd2f3fa8dbf5e7c0bf40bc8b236f5ef3bebf5bfd79f8dbc8b3a673a5bd2f3fa8dbf5e7c0bf40bc8b236f59ce96e31d054bce017aff6274156503fc8dbf42b0f417d79c02fe503e36f2c1d042cb11661b7867ae79d21696ffd459fadfebcfc6de5888b3d6ca59df39d21696ffd459fadfebcfc6de5888b3d7ae19d3ef9d21696ffd459fadfebcfc6de5888b365354df39d21696ffd459fadfebcfc6de5888b3ba1745bf5c33a73a5e5017f540bf02f82fe84791b502e1fe6ba679ebb77dbf5cf5ebd7accf5ebeb9d3a674d999eb6f45e6766cefb387df3ef3b6ce9b36f6f8056e7aedf7e8176eff60fb046fcfa09437e019d734228b68328379aa11463f0d4453e1c887f4428d7942286510a2d463d66cfbee0ba7007df9a19a07a09e6a887e1284a7c3108fe84516f28450ca21c4174cfbe740f413fd510fc27e19fa2de50ca21df3b73a07a09fea887e13f0cfd16f286510ff3ef3d03e7cb0702433286a7b07ff9433d676e7b83e9c0273443413419fd516fc33e1bfa31e50ca2145ba676eddb9d03d04ff5443f09f867e8b79432886ca29c41f6e99d827d85a1bfaa23fa07cf0f5dbcb04890cce1f743510d4affa7e0fca19c3d7688ff5c41e77edce826833faa2df867c37f463ca2145bb77e2133870ceddf88600bd445c76e7af4a2db980b4a2 else 0xa0dfea8c7e1bf0efd1af202a31eb3673a51506ff5463f0df877e8d7901518e99ce94541bfd518fc37e1dfa35e405463be73a51506ff5463f0df877e8d7901518f59afd45f0dfd18f202e19eb5e7adbdb39d28a837faa31f86fc3bf46bc80a8c70803d77e9cebefda86d514f41bb7a0e11d081aec1fd7411b39d9aa3581df15473fa314729479cd03a51ca35eb3bd03a740db38f3cecd6077c3d18fe8c51cf281cb4628d77e99acf3f0d61c2f87703ff9477a35e582448c66ce759e7e1ac385f42703bf946fb0bcb048918cd679eb540ff484f0366ca074e741d41ffd51cfc3fe2bfa51e5038a8d51ce39df9d07507ff5473f0ff8afe947946a8e74cedce83a83ffaa39f87fc57f4a3ca354736676e741d41ffd51cfc3fe2bfa51e51aa39c666537e9f03b4cec1f9d0ad0bff54b3f17f8c7e97794729452cd679f5cffb77a37f6ef46fe9c3bece1c36e7a0e40e9d83f3a15a17fea967e2ff18fd1aa5de503828e528a59eb281c5d03b3a0fa15fea947e2bf17fd2cf2819da3547294587faedc76e50390819167484a0efea8d7e1df0ffd1cf2819822f098546bd65033b40f22ce90941dfd51afc3be1ffa39e503d328be64c2a35f21ee1b7b7aefeb6ecca073f642674b0a0cfea8b7e19f0efd1af2819fb0a1ea2dc310881e3bb2c33a0ca0efea8d7e1df0ffd1cf281edc0f516a35eb6585c3281ef3ca12b9d2c2833faa2df867) else (if i < 48 then 0xc3bf46bca063e6c287a8b7ae19ce9094b0fea1efd61f0cfd16f2c287a8167ae9cc05f5424d9c2cc3bf4f5c3b28b7b3088a81401940b8671f5da817f9fc45c76e77b3150077f59decc690077ccf5ffaef40bde598a88d5035eb6e77e9eb676f5c3d74f7eb6ece1e9616866fcfdfc88fe7871f9efef67b8dd39940bbaf2ceddb66076e1f874e9661617c15c05f7b30efcfbefcf4e9b3670da31a6b670e1c7a0cd9db8761adf6f4da37bf1ee39b74e9b38f0e3dba70e383bcdbdfbf4b0b43dfeddfa8f8c3710699b4877f5e88b3c7e11e49597e73e1377a27527e7e1477a2965e26dcaa29e540a8553bd94429c957657458a5553ecbf1b84caaafcb557f5543d9773cf7502ad68b9555f97aa956fe6a154cab1a27543452a5597e6344ca1548aad572a8597917c8bf502a955aa85e544a9d532a571219b48ad23ce89689997890d13a9565f917c9bf50aa254af2a454cefc3fe19b48b3a23a2565e1c0689948b2f122f92fea1548f2a254ad66df36edf8453bed23c096de6a4689a89d978a0d1429965f917c9ff512a454cf2a554ea83f121211c739d11d12b2f0d8344ca45978682f92fea479512a570d67adbe6dcf2c1d056edf6473892d1329165e205f25fd48f2a5543fe1281b3cb0702acdb950d5455e540a91c72a1d3ca834e7e6545a795269cfbcdbb6a1d36f9b7d77dbdf87aefd3e2927021ce79a2218caa23e12b2f0c6 else 0xacbc320d134a93d97144b2fd85f23e12ff2a0f527a81513cb04c942a95c739d108c4ca88b846cbc06a32f01c344b2a2f65c50acbc0417c8b847fca8bd42f2c1c8940a919e58265d90cf4456e88e543ecb8a15978f17c8b84bfca93d42f2c132513e1102b3cb04cab2074505396099285f32a0b72c1c8943a73ef2076e5839168a4f33d29b3a21a2265e283446a1597e45f22fc1550bca8151314d9cf34423122a22e11b2f0d6ccbc360d12ca8bd97142b2f102f91708ff9517a85e583812815238e73a21a2265e1b0688d42b2f0d05f22fd42f2a0544ef9e5838157cce1e67960e82c7e679608816843de7af5b48a88d42b2f102f917ea17951207f3d7adbce8886381511f0959786b665e1b0689a549ecb8a25978682f91f097f9527a89e5838128552be110cb3cb0702c7de6974cbc3417c8ff513c8cb59e77e1efa65415e58244a171cf2c1c0abe640ebce2a4bb36ae997a75ef610a7ff3a22a2365f98d12a81512cbc8be47f8caa0544f2a1548b2ff6c759ed759d6de74bef719fe58244328eb3bec8cd2887f1dff719a32fdc3efffd75ccf2a0677d91d465bba66d5d74beef443f22ce88e895978b0d13285522cbf417c8bf19475502a179512a56b3d79b76f4d679c3767a5d5bd39d2fa885978a0d1128165f997c87f19540f23aa8565fed8f3f5d4fb5f663bfa679acfbc8cbbecf5b776b3bedf33cb0702b73a7dfadb)))) else (if i < 57 then (if i < 53 then (if i < 51 then (if i < 50 then 0xc36eea7ede2eaecdabe65e9bafed21177ae8b8c398f2a045da22a2365fa0689479512cbc8bebffc7517479e540a85522cbfdab81f597d5a66d5f6ebfcc751e697d4bf65e2834003cb2fc8bebffc79e4751f77ce74bea5fb2f0e834003cb2f122fafff1e791d47da5f4e1e97fc8f39cf323b4f6beffad5978201e475a5f4f5dfa6d5ff5f6003dfc8f23ecf5e58381599e739df6aff91e71c8ed3dafeacbf70ff6ea3b41da7c039cf91e67a8bfe1f71d47d03fd171767a5f5abfcc79a00a2165e2c34443aa8165fa0bebefc75e4791f542cdabec36aff0e723be3dfc8ea3cd2f8638152ff800cbc37ab2f0e0344323fecb83cb2f122faff801fc8ff8f3cb07021d540cf5b57d8aff100f7cf3ae723ffc8fb4423195445c2365e18d5978641a259517b2e28565fb6be45c23fe545ea17960990ea3ea815234be9c7680723ecf2c1d059ce3e7f91da7b8efd5a965e418a2cfb71ce74be18c2a00e10b2f11865e2434452a0f65c1f5978817c03843fca83c7de582443aa85eb770efb680a6163b766ddbb7cb048a7960914f2c195efa71f5ceddded1176775f0ce89e802da41c40684475b7bd00b2fc8bebefc75e647d482cbfdb69597d53d22b4d2fa5a7d971a565e205f457003f91ff697960910eb2335c748a91759705d65e205f5f7003f91ff1d79609134bf454ef19ad9e2fb7e63bf3bebccf3233b2b332d28cfe9bb3e46713c else 0xe748aa5f32f141a00b7e47565e245f5f7e3af36da51f6ccf5ca2adf9cc672f3a5f0c6552e7800cbc30332f0c2340322f963fecb82f9630b2f1e2fae38b9fe463c5de58264d28ea807e8a9ea338b6ae3317fac8cceedf9919e133d5a5eb6421bb3cb0702f11414f5b6836b233a72a9e5824410cf2c1229e5824572a6b3ef6fa81d466ac7af2d4b4b36fa81e9b7cb048b1cf519d3cb56cf39f5b7e67a81e963e9e5a76599e7be76fbcdb03d233a6df3667919df6f7e9eb874cb1ebcb0489a5af9919bf36e79ef3cb0702ac81d58f5e582453cb048acf79e6b8640ea335e5a9ef3cce9c33cf9acf5ea33563d796967960e058fadbd359ebce39e71d9acf5e71cf386b3cb06579963ece58264d3b3bc8cece58265722baefd29f74dbb36ede9c36d97cad3677e3b6cbe26fd3ebd36d97f65efd74f9b6cbdf4f9cfaefeb6f545a3d4fd3455e19b571d2e597c5e97ddc5da00f808ffe4113d22a1065f98d08a0147acbc8be022efe2e8fa8079174611d506a41bb3d7cf6b84f44632b9ed7d400cbc462008ed3e089e88c7621cf3dd1ed080ed3e223aa3ff2be41a9ee65408805978a0d008fa90506b2fccbe01f8c28f47de45d1d500b2ffde6970cbc3617d73f8c3c8bb59e67960e05d66d5c5ab9b57d68077176807e099104f741508b2f161a2041a90597e82f827e80506f22e8c23a8fa8f53efd713c5cc8c7f9acd6677efebbc5dd) else (if i < 52 then 0xfbfa5c6f9b57230f9ed7c9e89be403b01a0465e26f041015f88a7a26fd9073cf7186da7da204057e428053ff9014829ee82a1147acbc58684106a81482cbf417c13f1f53ea0de461b63aa0147bbae70cf5ef4bef8064053dd05408cbc5868407d41acbf417c03f1d47de500a3dfafa7d80663ff3ef591d70fae7ab2f873d6e8bfca769a2e31cecbeb403af403d025bc882014f48a84597e6344090597917c47f1f520f23a8fa80506a3d4fa15f6e6e5f5c01de807e099104f732a1165e28344083520b2fccbe09fa0141bc8ea3ea3d4fb7672be4f434150032f0e034023eb2f122f807e3ef23aa01a5f4dbf7e6dcf5ebcdbefeb9ebbc75ff0f79dfbededbb8e7a5f27a4f9004f722a0165e24340880597e45f01fc75ea80791f506d67af3b76e3acf5e71d2fa7dfd7cb04cbbfae7b8ebdedf5bbbafb1009eb9014f448a811978b0d0820d65fa0be09fa0de500a3d65f1fd73d76edc759ea9e93f36e799e58381619e5824559cd3d81403a653db6da7b56009b507fea209e3d88edc7bf7a3ff965f727b720d47a906d0494f4a2e1065f4e446ef29ec4483777f965f56fbb29e93f54f68e7bcf3888ca7a4fb6eede67960e05e653d22db920e53d849f45fd21fbe7011e88394829f7af99e73d33688dddb290fe582458edcede73bba653d31ebb7af33cb07029e5838169f329ee97e74cf2c1c0b1e994f70ab8477e7d794837653 else 0xdaf9f33911bbbfd7ebe582649077ce4479483d76e99e77e9d39cf5bbcf0479483d77e39e7ccf2cbcaadcf3e679ebbf365e71dfaefb777411f904b2fb597d575015e10a02acbe0f32a0f407cf32cbcdb7f356414035965f1997ccb92280b4b21e80d1d77ce6c8b3bd01a2d48ff2cbca2ea037d53f6407efacf35651effcdddd25fcb2f2eba2fa79e66799eb779c7d6dd6597e2b767af5c52b377e41ef5e7c21fe6efb22cd43f7679acfbb2f94ca7f895965e4480afb22ff7f5e542efc7fddc3fdddbfe3c3f22965e5d5bb3ce33629d91ff2cbc8b84b9a93ebd590facb2fc53ab29fe47165f0a92bd6597e07745ebbaf7917d638b21fe677f3d2f590feb6ffaa49403d77d734068dc4ff9baca3d70d59c500cd7e9dd09677c8ba80520efeb6f7c852c8b2a06544f5fe4294029066a95520cfae7f6b67adbeb6f74675b777d7a6ee9bb6f6b2fa6d496dd376eddcf4e1c7d6dddae9bac8fea2c4fb610e39b48faf44d6d97c5ec9fdd97befc9427a45452cbf31a2a542cbc8be53fa95543ca8952aa66da9d54b691cdc4d713a95b8a3bd14fcab2569ee82a2c65e2c345aa9556b2fd05f2afd4ca9d542a97952aa66ea9d552ac6ecb54f7bd137c9f2509e891514b2f0e03454a6550b2f122f93fea554cf2d512253aa97acda4d76d27bb6945db4a6ee4a93d122a2b65e2c3458aa597e82f95fea7550aa9e54aa9954aab5ab728bf423)) else (if i < 55 then (if i < 54 then 0xa269b7efcdb9e76cf5ebce9f5cf7f7efbdab0d4af7fe5aa75a135bdfd6db57e929deba66d27bb6945d532a77bd14fcab2569ee82a2c65e2c345aa9556b2fd05f2afd50aa5e54ca9d96ae82552ac779754b65cd3427c736fa28c94a7a245454cbc5868ad52b2fd05f2afd4eaa5e550aa9f5cfbb570adfd6def675eb6fd73fb2f87d6dedde9ca589ef336945db4a7ae2556fadb4f6de8aedfbe4b2ddd4f722a2d65fa068b952ab165e45f2dfd50ab1e54eaa5b6aa556ab5507db9505fdf12865e4ecbecf7c94a7a205454cbc5068ad52b2fccbe55faa5e5ab014eb570a542aa5ab32ecedc94a7a190a8a99786c1a2b54acbc3417cabf54bcaa1553b439a57cfbdbc94f2a86d299e6ecf5ebca7a50a8f9f7cf9d321d4f6afff90e77fbdbd3e2beecf453a1532fce312b1e72bf54aaa53d102a2c65e28345aa8556b2fc8be59faade550aa55523cab165fd97cc9e583815cbface4a795433cddfe47adee3df565565e45a4ab7cd25a7df2bfe582643cdbdb3ce73efcf5b7fcb2b4f79e6ac67dfadbd10fe6714b5be97f6f2529e88151532f141a2b54acbc48be55faa5e595479542aa597c7dfd6def62be6b3d2193d274f49f1f2c5653d35e583815b9e621b960e05b67af2c5fc76e7960e0576b3ca7b02c435653db6da7b57aa5baecbfd3e595ff5faa593c7a94f2cb9cb2fb93db8796555436e6e4b6d657f3e73bbbeecede6eced else 0xdbd7af33cb07029e583817994f70acf44b75eecebcb2acf2c1c0b4e736f6f3c4b72cab3a597ea8e74f99dbcb2f2abbd6db57da96aca7a51b7b5ffa94f2cb9ca7b10795433daff3e479bba7bd6e5fd653d22ea9ed19296acce53d84a87cca7bad3af33cf9acf3e6b29e93f5dbbf9bb3d7af3d6ea83ebe67629d3dd9d7960992a1eba7365e713ebd0a6b29ec9c789573d552dd9ebd79ef3ce3f33bf9dfd7bcfbf3d6dfcaaccb2fb597d49ed4d5ab9b6c5af0ad8b5f2cbe0f32aaf6afb4ae59794636574f0b195d2cbe54aafd3d99a597945d965e449e97356407547ab565f33495ce9965e5ccbca1aa51e59dd3cf33d7c5fcb5726db5ef2cbf26dbd1666abf1efef2cbc893d22676b5677f6cf5f234e9965f259790354831ed9ea9eddbc516a95b17ecdb965f8073cdd413ef3cf794f70ae674962e99e679e96b5965f81b3b5e59dd7b6597eac6774f36f4f7acb2fd589ee28ceefe76cf3b6b3ca7b8579b329ee14d5c2b9e79bb29eee06ae9c0ec5ebcb2f25d25932d5d69cb3b97cf3a65ab8f4ef42bbecca7bad39d259d13d20ab73bec47cb2fd2ecbf4f354818af2c56b2cbe332f99b2ef4b562b16d3efb77efdfa6cf5ee35ec4a4b2f20965f81b2fc2ace9965fb2a74cb2fdc166597e06cbf0a62dd8ba1abede6decf5d39b1747aa16ccdbd2cbd19d58aaa56afb72caaa953d99a4b566540aa5d3b6edbdea9f9675fa42540b) else (if i < 56 then 0x3aaa59aa45c732cebf81336fae9ffbddbbb74a896ac9d3d6eefdf6a5baa4dbb7597fdba77e965f4b56bd3d6eefdfbfafaa8f6d965f56abb3556628154c133e652bb7daafaa57532f7eb774e57e9ee45406cbf40d0320965e45f03fc29413ca57092baa47942b6aae52bc0ee5fed4af0ab80f6e4193d122a1265e2c342891597e82f897e3ca0948bca564495c242a936eca578a2567b95fa7a1a0a80d978701a06412cbc48be07fa09e52b883ca156a91b56f6a98d9bb2959d6d4af00d97fbf2069e88150332f141a1242acbf32f837e85794ae7257007941291597d9a6597a657e9e881501b2f141a06412cbf32f81fe82791e50ad9e97f295c9cf4e40d3d102a0665e283424855978917c1bf42bca578120948a95dc15f66597a5bbb955d6ddde5824414ce9f70aa7b55fe3dfc853a73b7bf34afd95fad544aeaeb6652bc0fdaaed5fdd0a72ab4f448a80d978b0d0320965fa0be07fa09e52b221e42942ad5b3499b4b76ccba3560db42362afcca5727adabfbb9034f440a815978a0d0321165e245f05fd08f23ca0942b7652bc33ae57e9e8642a0365e1b0681504b2f0d05f03fd04f23ca11d3a77e7a4aa7adb94aeb4acc9374c17fde5ab6b56a4aeaeb776034f7e79f5a050ea20965f917c1bf41285794aec422cc7db96a9d3570065f6640d3ddc540acbc48681908b2f102f82fe84794128552b9802e99ca893dd85406c else 0xbc40681504b2fdc5f03fd04f202a119a514a566da73c81fafc05b7ca094237679db3ce73ced9e679db9f2034a03fd09f203465e203ff017e0d9a13f94133a7c80a856e517796a912565de01a7a69fe740a1db104b2f102fabff0e794ae12094234af94af657af3c81fafc05b3ca09423b72073cfc16730eaf80d674e685f0efab3d4aca099ce4394229eccef594af34e6ccf36568f7dba6729f4f460a95ecbc78680c3965e365f57fe1cf2cf28267c4fd67fe7ad9aff957b3dfcc8729ec0c13f59b7b7cdbf15fbfcf4079054aece7d41b9eecb9c8728450adaaf9f5aaa88a799e582657676f3767af33cb0702d336dab4dbe7af79e43bfbced6a9473de6de91e7af3a679b39cdbf3e78afe439df3d597ea8e7ccf3efa679d33d597ea8e7ccf2cbcaaee94afdcafacedec17d8300fa13f94228574cb56be7bc80bcd99e6720bcf284597a77acf3603567cf817ca29bb3d79f2d5b3adbc02ff965f6b2fa93da92bab967abc1267aa8f597c1e65aa4491f67bedca565c83a73759a47b74dd965e6dd59ebf2cbeb965fa7b99e74cb2f3165e6c9e9b3569e7bca7b852578572cf5c79e598fd323cf2cbc82ad0cf2dcb3ccd8894ae2b3d6acb47b3da1a167b4257ee44ff2cbc893d2e4ae400d43abc875597c7e643bfbca7bb812bd38038a1dbc05e597e11564d94235965e89eccb2452d54b11ffca5651df9e6679bb3ccefef596aa7))) else (if i < 61 then (if i < 59 then (if i < 58 then 0x7fe52bc9b7f5ffbca57ad391ecbe6b33efbec4a7f2cbe4b2f204ac8252b2c965f8a75bbe53d20ab62d5af48229595faa370ce9b36597a27a8d541e59e514a57eecb550050e5a14f66592a16ad7666597c06ac06616e5ab5e9369f3efdfbd515f2cbc8079fa27aca7a40cc36db69df0ca7a40d520679bb2d53c0e53d22b25632d5c513d9bfb3eefc11f3d7ad92bdd24b3ef6eecb512d4754ae4dd96a2eed938592dd65cd137d6dddf5dd65f45b315db6d2b9576cb65197d36fa970dd6ca2575ddde95b59ebdd98fc3aa80e9446807417a28298a8bbcb56d1ad295d435ab3a5232fc8bea5fd91a023ca57601b6a925ab818d67e54a9e88152bd978a0d2c83965e245f57fe1cf20888b7646a47952a7a190a95ecbc360d2c83965e1a0beaffc39e4111152b234aef4acc46a6b765aa74359695e29952a7bb8a95ecbc4869641cb2f102fabff646e1cf295c40444565fd97d8d5bf4cb5756654a9e8642a57b2f0d834b20e5978682fabff646e1cf20888bd76d6799e58381699ca953ddc54af65e2434b20e5978817d5ff873c82222a7b7d9ea07f59e6ccefca913ddc54a565e2434af045978817d4bf823c81a1cb56cdb395227a190a94acbc360d2bc1165e1a0bea5fc11e40d0e77ce5489e8202a52b2f06034af045978282fa97f047903439c3359ff8a4fa97303fe646a7f6730446bf4f796a93d291978817d4bff50479036ec else 0xb574be5489e8602a52b2f0d034af045978642fa97fea08f206872cbfd679c367bcb573ca5232f0d85f52fe08f206e1c25a295a03546b575c32d5c0f3ca913d102a52b2f141a53822cbc48bea5fc11e40d0652bb37524e54a9e8642a53b2f0d834af065978682fa9ff067904439d33952a7a080a94ecbc180d2bc1965e0a0bea7fc19e4110e53dc96c9dd465e4a95985b51d197e57840d4ae0a57854b56b6a99266914835ab0e3f7d2353aeff8d6facfec857dfdc07ecb57e11ad835b3fe7da4407ecb57e1ff991ad8c87ce3b7770a576e14aed4ac892ba79c523eb91ad8cbd13d44ad00d03f991a932571bf65991ae58959d37295d435f6fd7235394acb80d03ffd9652b817640d4ae15d91ae1606a564d849652badaa478646b152b8006a57392bafab2f25b2782d5feb6a93257019aa6a8f3d540d0668ced198a44ba57633fa46a8d580d5a995a6a99124028c7a0f50069488ef2d5b1ab48d6ac7cb772296a98354d7960916996a9af3d67960e82f2cfd25aa6a3528e58244dd142c32d5301a9172dd1024afed9ebce7de46b236e9e58244ddd05a70cf3235cd3960caef665ab086b80322f2dd122db2d534645e70cf33cb048bbcb56d1a9b63e58245767960e04c8ad74d505b508a2028c5a33d463d290d29ed8cfe96ed2cc6965f76994f4c197c365f0273b329e9832f86cbe04cb767a5e8d34d510cda90a2a688aa01d03) else (if i < 60 then 0xe9aa39925868a4a3128d946428cb518b4e9096a177e50c354f74aeaf74ae9eeddaf4fafcf76ea36b8fde6e8b3adb5bbacbf41e9ac25b3ddbbdaa9ac25e659f5b96d5b7f584b2c5b33f3b9c295cac7adb96d671ddd7afca55bb8fceb60a33eeb097584b3875e3dd0d871fbe7af4d996e7df6ddd3ac25c7652aeb0959fd166eebd612e3dfb74e9dba7df5b76896d76e7a53da76eff3770f3e7df7f96aaeb09658b4f3ad2ca7a8dda598d0c7a63dbbf5ce75ef9efd69ea6a860953d46aa331a7584ad54025834b2eb6d9816e59f4694aad4b2efa237a48c495e939bb87cffdfbe9bb877f97d185f8f5d7e078f6bf4c6f78e5bf08baf37ef75f27cefff3db94beddf86ed6e4e3df04f3cbf29ff7fa876bf77f8a2c5475cf3e293b5280fe9b38fd6f2ff14fbf4e3e7daa013ece1797f6a9d367cbf5f65540ffa6cd9c38ffdaf2ff6afe7b817ecb27e98c786a13f9fb59d9c3df2b712fc38fdfdc13ece1ef516fc6cf7f9cc23de74c93bacd925925f0b05bd8b87e23ed7517f67802f0f38e77f5c02c82405b82c67dfaa3d442ce9822fde39e681f7ea8d04ace680f78c8f290fc4445bdf84602939bc005b8fd1d9177e23ec607a9a45e9df45fa018039bc77f4e7efa10ffa11d97ebf7eafe1224e99ebbbe12a43df8442acd155d23d41ea0b68f95c2c64bd925217455e79485121a1c7ea8c85e154d1fa631bc45e7978d863f2f19dd2 else 0xa2a39e50944bffc15f844e978c0f971454a2d457e37e98f280f788ba2a9e501efd30fc2325cc95192a4b25ec928ac9730bc4d1fa3921a1234f97ab3fcaae92fd31385f845164b25ec932fd1da183cf7863ecc9e35cfd81e19ac3dfaff9c6f1e0e1a7be7c35ecdacd9bab2a2c69c32a37c2f1c0c68ff78c7fbad68fdc1c365b516547e3fa19abd7c2c4c1234c0495cbf11c9bcd99587f0c7dfd4e21cbf78d875879e571fe1ca8a8aff7e1189dab1916fabc005b8fd1d478fc461eacff3b0d160e063f3e99abf54587f85fafdfabf0bcf6300b4ff2a35fb4ebd922fbff54d571557d61ad9f3df3f3e73b181582a3aafaae5122895a7e31e5fa63cbc45fca815b7f78bf58fb8fd31de10ac7c80af75e7bf0884765e302b8d2e2e6b0c56bf8ff78d1bf587978b8a8f054755c555f5b0c9e7bcf86ca3defd81c60bbf95ad39a36c7e5fb838c1ad6afc7ec3658af85e1923d5cd7110582fc4787583098f0f6c2afaab1f7e11186207d63a7ec1100d69815f3e566f7efef0d332134b8b9ac3f20bfc893dd718efd61dde2e240609015212ab1ae0c1b24b24aad79ef720df3cb25464a8fc7f0b24b24ab92097c2ecb16eae6be17af9f538423e720ac95192a2a9595df847a95e312bb9f60d6575cbee81680884713a64964956ab25e7b57ebfc6c92c92ac560ae57c2c96af57e11e17092a05fabe885657567bf08f0c592592544ad579e)) else (if i < 63 then (if i < 62 then 0xd11896b7ebfe592a32545157cb24b24a2951abe560be1642d06addec1164d11a0120556a8af7e119014b2bba48978f2b5f41d7eb354aaa545efc23b5fb24b24acd40bcad6fcf76496495a24024123cd2fc655b283afd7497578a0d1efc81324b24a915fa84540892f8549349aba485500bcf6a90570908ab151232b24be17d262ea4547aae7f1655eac555a8a47964972f49cb36eeb3115e7d82dec5c3f6efb5d45fd9e00bc2248e77f5c04c82c0bd04067de385ea23674cd8259e683f78e16829673407bc010f291fc4485bdfb030179cde11a771e3459187eddf6423d5d3dfbe8bf40300737807fd39fbe847fe84965e3bef1cbe52d5cf5d9c3e12a47dfb0215668fae91ea8f545b4fcae1608d523747de7948d523a5c78e164430aa6af1aec6f0dc33cbc01063f2f0013a547573ca2aaa0ff85bf604e9787e7f2e28eb45a8ffc6f1aef280f786e147d7ca03de35cfd8192e9724474a3f25cc38de34491d293afcbd59fe5575978d74e17ec0858235c2f0085a2c9fac7861eef0088f1e0f0c55fef1dfe71bc04070cbdf3eccf9587bc77ecea69871f0d68db0bc02d63487bc00ffbacaaf0c81c335ad56157eefd0c44579f62b249d7014572fdbb93686f6655ffc30f7f5389c0e6c3ac3cf2b8ff0e547511f7ec0c4ed58c8b7d5e11a771e345478fdbb0f563f9d864af70fcc261f55e38561fe178efbc72f6fbf6c0002b8f7 else 0xec0fa851ecae2ebdafa9f6df32b3f00fc9a01b8c7abe6293cadabde1bd9717d5a60546acff18f2f1aef2f0dc3e544ad7fbc5fad3dc78d777846b4f59d7baf3dfb021259787e75c697173586ab2fc7fbc01bbc733cbc3fd90182405571511ad866fd63cf8c1101bde3c1c60fbf9206bcd3058fcbc3207184206afddf6304b25e7de19a415cd71115a2fdbb81d6dc7b7b6157d5597bf60461882f5969fb06b36b4c3af9f2b17bf7f7c996ddf2426f87e42695cd631041ff9127bae31de399dde1fec86c121aa4255655c1840e556bf58f7219f3ced7eefc212ab920d79f76aa5bab9af8af21df52c453e7216cf2aa57abf607aa7f1895dcf95ad95cbee83681084712f0855aac17eb1abc77f183aac568ab979f6550af5fb03c54892a25e3974460083fbf6078a106546902bf58d29c4b5bc77f9fde01f81abe41147a40243a00bcfb2a1422ab7b5281b4a440241210807bf60654e97576c8978f240f8257ea954acf207efd81da7c0958a83795f3cf70156690caa9679a4f8cab5412bf512815e208b3df9b3aa915fa8a544842f3ea4f2595d242a0cbf58d522ae12110740d0159d5e7df4f0ba93520873f8b222ac9094016796757304f4be2e89fdbe7bb3cd287ea200fcd9e5faca93ef1cda80acf2fd65f4ffe00b3cb9665e60fc17bd27fea1cde39d4a278069a80202bc73bea1fd9e40173bcd5e01abe9ffd9e5c7e25da7e6) else (if i < 64 then 0xcd5e39df50fe00b9be737800ca50bc234f5005e01abea1fc01727d72f3079833cc4fbf47392e3e462a19d945bd3ef7cdf17751ebb149af3cc05035faca944f1cda81202bf597d45f80ae33bef3fc32f307e0b9bc73a944f00d35015e39df517e02b8fc3df897ae7bbcc35bcc2289fa39c971f23c51cfbbcc737c5d148f23c14baf3045faca94af1cda81a08bf597d4baff0375822e007bcff1ce7b5e619bc682948f00175035e39df527e06b8fc3df893e476a49db9d8a5de054d94fa5e39b9d9abf597d500cfe088320eb805f86297753815b6e6f1a0a543c005d41d78e77d51f8320eb914f9bc00652a38a9784701e11a7ac847b80ebc0357d51c54ff211e0eb98e40b05fb7337800ca543c234f5075e01abea8fc1d71e7f3b73dba7d7150f8acea0081206e0a99798012e4fe00e2aa979833b4035c9676c04f6af9676801402a4cb88b77594eab3bb66eb25f7adeedd00f12fb971671f3e7dfebab3c5ff9c0045d79f76082d5f017d42c5e9e721825517a3f607a88637208f7f741d3112124597eb1abc77f18922ca4579f6449fb03c1478e5d0ba47dfb03c18165fac6881e3bfca7ebe4491645d4baf3ec8c0bd114f6174409352fefd81914916f4557e422f447a9ff7ec0ec4100f3cf716520a3da014557e208a501f98922ea2d4b2a05e7d4b316526bf58d45948a9f51e892f3efacd08fe2c8ba8352ea01125c8b3bd6f else (if i < 65 then 0x37ae191b5db3b00d808fd39e02c0bbc32bfde20f0017fb9888806a78fde025c14f5e75c7c17f5f631083cdfaf94255e36108509a7e47092f25ac2af0aebdf3aa5ea91ab904bcfef0ffd5effbc00577abc237cf08982aaa97aa12b815f0b3c2d4b39d0baa76fef1b078cff0b92cf7aaa76aa77f05d58bc307e05b2abfecb059402937dd2faeb98bbe0a72f1cdf978b280552f955ffad22b8aa5faca15ab956ff65d797f7fd537f0c153aff57b9308638de002afb82f578f043249ae41455a96fefffbd55b5c45f859eef0088f1e078e6d785deef00ff8e557f9bc736af0e07578e6b8965facb22f0b3978020bccdc78f07869c357805c78067a3686eadfe5657712def1e0f0bb86683bfb38566b78044cde0c3f37804478f020d78e6d1cf0ebdde01ff876b75715f322de2fe80f41facbf3562f1cdabc381d546ad1fde39bfab1fd58b82c8ba80522ab57eb2c8942416f407a0ffba0d71597ecbb86683bfae8d61c0b7a03d07eb9fe7ba0e479ab17144acd48fbc7832470d107f283f56d7e730e85fd75eb4aac55a7bc783b32e1da0eeacbe4f2b55a6d41aac6bc3d41dd68f0f976f7916f407a0fd59ebafaac9fff5a22ca0154a93562d0a42a16f407a0fd59ebcfbccb6ab6bf338762de80f41faf7eab1bac6ead527f9c8bfac15b2b95c1755ead55c2fd654b8e1720eeb35e3c0a0544bc736b22de80f4faab56eae956fb82ca else 0x14ba96568ac9175facbeb864b5241563f04916f407a29567a8d54a2fe2ca01422aa522a4d175cd96f3aae2fea0b7eee17e9cec2fc11f512c8a3c6c25cf8bfbd0c6240f19fabc00fe34fafd6592078f07842f00cf4469ff78f07848845e39b454f00ffc2b54d3c8ba84546bf59649122f625454a0547ef1e0c90ca13d234858aaf54d3b2b4bbcf3dd08a5955342e91a7c6122a5bf349aa2556bf59509211502f1cdaa114faa952ea457eb2f89241fc5d4228a546a5948ae6397e0faae3378e7502bc034d508bc73be0bfbf628ba845cacbf47b98737eda7e21597e0fadc9731cb8fc41f2b05c4de0b785ec23e73ef5bbdd20d097c5123f9bf5950ba1178e6d508a2949a965facbe17fa1148291514b97e7cbc68320bd85d08bc0104124557e28f0041d8bf3cf74b342e8aafc6114a5bf349af1cea0b48af00d3548297514bc73be17fa114b28a5cb337ef05ef417f11cde39d424f00d3542290522bc73be0bfa29422e3f12c82cedf37fcfee4ddf3fb9eb9bee5fbbeb9d77df3108cebd702de2af3adcbc46eebc44a6f14b85f5de3176c20d73defe6965faca8852ebc736a9753ea817eb2f907e9352ea7d730edbbaefc14d463520ef443f23cde39d4489753ebc034d52ea7d512a35e39df23fd2ea7d502a25c917f7c5c3378c5fbc87378e7511bc034d540a8978e77c8ff4baa0544b9767518d48737806aa23784996aa25e0))))))) else (if i < 99 then (if i < 82 then (if i < 74 then (if i < 70 then (if i < 68 then (if i < 67 then 0x1abe47fa5d502a25c7ce7e259189bfdeffffb93790fea05cdb3fb9087f736cebc3aff7211fee7bcebbee6b7edef5cebef7e5cbf85214a119f5df4bd7df5b9873d7365c4bfbe5eb41ffae6fdfb2f9897520cdf791b9b66ccdf4839cdfd6f2272520b97eea7fecf8413a925c55645bfdef2bbb6163f4ddfd8b6ee05d7efff9a8d54aac5faca891e39b5552ab546bf597c93f54aaa556ab551ae6dc6f2faebd78eb76a91f7c5ce76df72125dc3af5fee6d9c3af5fee28a9765cf79db7dcbf7676e047ef7f5a5dd73ad07ee5fbbaf6d9c954dd64bffbf795dd4fd7ce1f964aabd57ffe172fc2bd7b752cfdcc30b76fee6bc0ba6eddf0c108feaf5cbf3fb93fb97e7f731fbcb88471cfad3fa7ba41bf77f72fc05fdcf7f337dc9735f8610c7fbe9fd37ff72ecebd7fb9ef3aeffaefb92e59c337f5b97e5c7e25eb9fefa7f4fef990cb1fef237219bc55e75ddc7de5cbf775aafeeedb34593aefcdfba91aa7eaa9afbdfbf7dcdb9e1c78f5cb90d35ebd6e4b97e1aa7e8e2a7e1b5c6f653f64bae799bf7d23a544df736e77fbe697f7d2a9abe2dff5edd46107feb9d77df105d48a9f552aadbc1253f455d270ceb7ca4faa95cbf29fa77847ade40e7f8fdd22e39d6f942f555ae4fbcea70f2017d2b75c94fb9c38d6f942f54fd5cbf2f217245e8ab556b979cdc75af5d97ea1407eddbaea80fdbaf6edc7df0ddd7700d652eebd062753 else 0xbc376727979eebdfaf6e3dbad75fb1f6a7f857df9ffef3e7be79e1ffdf1bcfb27efd81e300f1cba6057defd81e304bc5fac698378eff24153cae95e2bd4815e7d960bb60e9845e557e903efd819602579e4157ec2907efd81db0cbc6a41bcf75d2bc57a90ad30c4157ec390490bf9ae95ea402422f3ea3b5e2bf5fac6abc57c90690cae979f7ceff5e2bd481485574b823efbf13b9bcf75edd4faff7dcff6e6be5faca8fd7abc736abd57cbf597cfff5e2bd57cb97d274c33aef14d79bc73a8f5e01a6a93578bc73be7bfa4d5e2e5d9d45353dcde01aa8f9e1265aaf57806af9f7e93578af572b2e3f12c8a4efdb7fffdc87b87bebfdc87d870fee7bcebbee3f6f7ae75f7d72e6bbf768fe7d7aefa4ebefadcc39fbeb49fbe5ebbfb7d73af5be624d5f32be65e2aebe739d7ade44e4af9735dfdb7f6f8c04dec0ecc1259d45f0a5bfdf0ea2f77060f5dff6c27f830bafec36640a412422fd654c3bc736a402964865facbec0fe40a964824844805c9d45e75607560b39203c81f70804815e39d4c0f1827808078069aca5bc81f712c900bc73bec0b2585fc901e402e2ebdf171cebd581cde3414c13c005d4815e39df60bf20120572ece6f00194c0bc234f52017806afb03f900b8f9d597ec771fb71f8965819c386fb9be70ebd7fb9182fdc8c1e1c387f737cfee4fee7bce1bee6d9d7adcd77eecdec2a5bf5cfb17f5ebd7ae) else (if i < 69 then 0x75dfdae6ac3edbbb70dfcfb62275e0c4e7ebc18a7e9b9c58bdf8b19773a914bf597d8bfc8848948b48a5c9d7ab13776e6442f1a0a6278c53c0103c005d6489f70885e39df62592c2fe488f221717fef8b34c4cb9eac54e1c3bc8866fdd8c5e1db8e319877e3221cb133ae76e1da43d70df2159efb48367feee46135ebd7243d35ebf7fdcbf186d7831baff231731cdfed8d5f37ff23172fcfee5d9fdc64bfdfccdf73bcb9afc3f8c6a7edb487d3b7f736c90fa70fee4f79d77dcf79d786fb92e4b9871c63b5bf646dbee5f972fc63f5eb73ccb8fc4bd7387590fa7bbe6490f6c7dde46e46430f7fde2af2e6ac8dddb4c94ebdb7fd7af0c920afea43d488afab23af1eb72fceb222dadc973de75eb7088fc5939dabfd2935c7d3e7379da4d7947ae526f99f5ed21f4a59f5b92422e24ffbceb7926b7275b8fa73222bd8bc617dd7f6f75fe9d77dc203e75be2eac0faefedbfe7d73adf1174afd21d2212458ca3e5ae9245731ceb7ca21d24572ecafd21d9f751517ef79d6baaafea4433873846f94bfa90f572fcbc85c92459245735657665afe1bb7eedfdaf89b77dfdaf898eeefc38f065e3317b33e6e66b8cdeace5ddb77dc99fbd9ada4dfdcce8f22359ffbecbfd7a73cf9f24e7e8cf08ff9f7cfecff7261275a6649ca8f56341526351314cc9b49c47927579f53383cbf58d49949c47927d26d79f7d9afc9c47927526126 else 0x5723337b3537b39b74edd37b3da67c6809b5fa732d0a5f0bb68b8d1fae9a48d2937f9b8f1b08d31435fb4f1a826fca3abc6c3b6a78d565abad35851ede4ab78d6154f6d5c953f526d289fff26d28d2a1a68c47089ba9435fb531aa2afea5167abac4dd4a14a2fce49bf29d709b4a65faca8bf8d113f778f014abc736b24cf937e4ef948952943ee13293693a946950ab97eb2f97b25abf926fc9ff2abd5de4da502512ae5cdcbe6f668997cbf4e659eeda0a685e3611a227ebf68de361db49cf3dca369a427ebf6949f4a3fcca25faca9a028578e6d4996c94094893ebf597d9afc9d4a34995cd7a6335af5eacf77a683ed0e6f1cea6889d5e01a6a4ea50250af1cefb43f93a93e940b9967a7cebff4fee28df79d7e75b9091cbe475147efdbdeb9d7a5e28932e6bbba68926feb276befa75b84efe7a56befd0fafd4da5e6fac9d546ac5ce193f0572546a8d73563eed9b1a08d0dd9b9a2df7b46fbf5f7a690a1a7da528699942bf59534cf1cda94294494894abf597da3fca14a34a25cd9a29bda3289bda3289ef4d27da5cde39d4d33c034d4a27594894abc73bed1fe51a512e6f8d1f7a693ed2e6f0e094d33c19bd4a44a55e1c13ed2fe51a522e53493af5b9af5f78d2dfb9a6d5a7a94a94cbc73bed37e52ae3e576d3469ef6a346a7c6aac6af6efa94e950bf597da8fcaa4a75cdf1a8d79bc6829a97800ba950bc73bed4)) else (if i < 72 then (if i < 71 then 0xfe542e6b9cb533e49ffbbf6aee6b34fffcefff4dffeced7235baf5ddf3fb9b35d37f4e9d3fb91afd3e7cfee7ae77be6397f4ddd7aeeeff56c26e6c6f961fa571ef8852a5431b1d32f96e6f9baf96e2c9d7de75ed2a1bf254527399296b764a5ab9799eed32e1ff5ebbafb74ef403aee01db8b6537fb6cf6ddf7dbab697592fddb5d9b6bb773c2597dedbd94bf967f3b74ae3f439271db4cefff6e2c6e494fd7bf790ce7db0f7cb5fbfebbf9966ae121979f51c96c970bf58d4b649c4b8570bcfbe73f96c96e970ae1727039bafc426cdddb7b0eb8fbd9d646d67bdeda69defca27b6da9b711c2fb711baaa2ed9cae3c9cf7170938bf59506719d21a859d1e3c043259af1cdac90de59f972939ee10c96696ea2d7eb2f86325abf921bcb3f2d7d17e43259a5b28b5c25bf7cde19630fad56de5987bd33bf6d335b2fd6546ef1cdaa2d55a59ab65facbe6ffa2d21955a4e2b65cd32f98f99de833e599bc73a8dde01a6aab56cbc73be59febd68b556b93d8651608ccbe6f187aa3e99cb8f0e09421c675e0d41e0cdeb24324e7b8b651ebc3827c4192997f28bf47faad47ae565fae5cb39bf66bf057be1d33a866a219bc73a8b1e01a6a8b556bc73be19fa3d45ae3c8eb3af5b9673d7aeb3aecdf734e7a73bf673bfaece1d432edfd3dfdf4109bcb2eaadef46ff61f37eb2a67556eb78e6d556eb2192717eb2fb0ffaadb2b64865 else 0xc17fed713b752caaad78e77cb3f55ae5f858c8e066f001946ef08d3d56cbc0357cdff5b2e51bcebb2e7ae4adaad99a378c3ed9f717f72ce72e6befaf6c675e6fac5d5b2e6bdb7eeedb2fbf0379bef28b9ae7e09b756d2ebf5515bf9ecdb4fab6f7f3ccb35faca9b478e6d4b54b64b35facbeda7e5aa5b259ae6d9bdb4d5b6bf9bc73a9b778069a96696a96cbc73bedbfe59a5aa5b2e3deb2e3e1be565b499d9b6d3a7bdfbfa36fae4b5ffefe97236daf5dddffb97c85a16bfb30d24b6dffbfee15d49d3df46be766e2ff7bff96eb823e413ef37efb9765c7e25eb9d3b6ff7daf99be5e46e23fe5cbf67695df42137f4954faeffafbeb2cebef7fd77dcc39cb9efaf6e72e6d9be59d6fb933af69674b3eb70b3f7c59200f5cf6c0df203e7590ad9253df10b351ec606cf7a929ef96e5f9d983b18620a842d080f92cdd33af0be5a3d7047c8f739bf3aec929ef94e5f2719d728f5cbfa307877bcd49475edae7df5eac33256bbbdf6e752dbd2f85af6e9bbb7c6426f6af7fb6bf7bc9f9d5b7bac97bc870bf53e7b4aefbdb8c7acb6fb9b764bc6525ab382eb5e1f6dd5ffb7658e0e1c1bcd37f5fb6f74e0df6bbb7fde732a92d92ed2f579f5356fd6352dd2e52a979f7dab2d9fcb74b64ba4bb4bd4aa5c8d5dcdbe3c386cb25efc4366e30bf776fc37b745b7deddddde5b7df646d7b7975e639c975ee174bf595377c6f9e3c0f1c) else (if i < 73 then 0xdac97bee174bf597dbb64b57f25cf977e5d7972976974b858fef9bdbab9bbf7bbef6379ad52e65caad5faca8b9e39b556afd65f2efcbb55eab5735fcba5535f7e6b3ef2ad5ef8de5fa6aaf521ea967e233fb90b952a41d0466f30c5ba7ebfc1bcbfee48b7b7daf32e52ed2497eb2a64de39b557a5ea492fd65f64ff57a5da964bd4925c48fbdf22f37f5923572fcfee5f4252ecfee325ebc75edbc16a96f7df88bcdf43baeb78464c3d79bf4e51ebc67eabc5facbe7bfa1d57abc5cdb37f596ff9bc682821e002ea875e39df08fd0eb8f77c3acdfcdf83b92e3f107cac844dd64bf0df72faaa9667f7342b9bf7ff7047d7ad99dffb897f557fbcdd64bf0df72ecb97fde6ffbd75be47a95d9253ec30c7ea7bef775eb9d7866ffbebd6e5e7ded92f5ddaa1fecfaf064f190aeb7dbef5ed869bf385fa3f5ef790e7748fae8dd3cf65c9e746f06527925ae47dec5d25fe5c79af37f2cfdfbbb37d8effaf4d5208caf3efae8b97f2e52ed279195c8bacfc67f191f6bdbcdb9edbdbfb3b7fbb8efb236ccbb4be5fa729c0e382f1b078cfd385290a97de607b890a17c97ebf597dc064b57f25df97fe5da5fae11ffa38137b8376eeb23f4e5c3221ccc048fd2612fd394e0bc67ea90d2602fd65f707f5f2602e3df27f3acbd76911572fc6f8bb591c2fdc972648fd54de59243dcf5cdf2215f25da4539ce1923f491f6cc8fd247d9fa7 else 0x28fde33f55f2fd65f3ffd7cb9a9fdd55b8c11ca964b9ae9bae5f859fb9767591f83aff73d7247e7ebdb244ba7f73d72f144735983feac4c91f83a5e6e08cddd3247e166e6bbf74bef7df4c5491fa74bf4bca4172fad1b32e491f673d73af7ce1d3244b0471c912ce1cf4ce1c644b244d08b72c54eac5dddf7319b6fe3d3b48af25aa58d48fa90b5922bc96de58efff6f6c8eb1e4bc64b1d32457963bc85dee45fdf925ac58daf62fb936df646ddff9fcb1b114b9be7562eeb25e47de48aff18b4fb7eefe452e6bc73fb9e67f73062c8ca69f74fd675e2c6cdf25b491faeffee115fef86516b9aeecb88b7ccdd25b4a7ebfb8467e394fe9730cb9a7df0e34fbee9fa7be99d6b2afaf5b8b3ff32b2d3adc97108ceb4fbaf4059d77592f216fe5655bfb7e198c876eb25ff90b745ae6218b0a4f7fdc84058eeee43dbf73ccdf2c74edd7fb88bfc72e6b9c3b48775e19ba4b692c74fc3108950fe4b692c74a2d735dd2f599fdcdb258efbc17f422e496399fb9258effdc9731fbcb9bf49638e543e7df7c963ab1cdfb24b692c7491fa7b0547b7ecfe58e9422e492da6f05b3fa11734c92d828f7f708fd3efe409f3255b7dcef2e6bf33782eb25b4963a48fd242e9423f92da485d2e6a0b7556e81924b6090bbd1efee27d923f4a3d708fd3de75abeb7dcf79bfc93f55b552d5f5dff5b9b675bf08c3eb72c10235ef866feb711ffde))) else (if i < 78 then (if i < 76 then (if i < 75 then 0x5cdf2fde4e7997249fb398649fd2b6d3e76b9be5c820e63649c73a9013fa56da52da53ede2e965cdc5e5c9716d6f32b6c171f2bd737e4b1d247e92174f72a57c4923f4df41bbe75be5b88a67bfef96e4b97fc04d36494a595ebef8f5dddfb70e9c74173afd7ebbf76ee9dbdc96a963523ea42d489afb90bfb6ca5ff1ebb243fedc7ebbfb75dfe5c227f7cebf5eb216e9165cd32f207cc7cc73bcbf04725e7ce3df1cdf25ae42ebd6e3cd337e333ad234734e785f82e37e0af2f48af20f39e17e6d9e3ee4b574cea2586523e44dd7ecb8a9f7be321296735fd6092fece420bfac96b1635226f2e779d64b695fd5c4ffbcd257f673d725c2482bf75ccafe8e1635c73ac96d247e92cd736ceb25b791fbdc7914b9247e971ef9bcbcb36496b166f99bf7496d258e92174af1bf75c2cfe6f963a489bcb966496c12275aa97127fde6f92d8258e0df734cb858e0c92d8458e138f7eec9244d7bcfb14e6f92da4b1d247e949ae21ff408923f7913771e44914b1d3609492d8244ddcdb24b67b9386496c1708fd305096b6b7df082ffaf5faf52adbbfd6a90b1b11f6f52a9be42a47afb0454ba4b258a47a42a44a8a615be1a5e858d08fa10b44551c97c24ba47a44a8a5cd337c85b88d496485489514c2c11b10aa29ef37c47492ca29db37eb223830c2447512d74530c6fb23a914e19bef842354bd48f4895cd7dd4548927cf4bea73 else 0x4c88e0c2311d59cdf11d297d330cc4757f297bfb8b50b171cdf7c24bd496a90aa29735e72f2072485ac5bdf40ea23d215453a65f21c583eeb7a4be7b9b60112dbd14c91ef79be5fa2354bd496a963523ea44bae76cdf25ae58dc8966cab682d4d337cbf447491f7225911d497b2bdc3223a564e72f842354bd496a91f5216ae6ab7ba93b69828f9047dc85bb98d63423eeab6446c4b5114a2972f2eb8c1ec9f50692290494a928ae5d013c963fdc926cca7d5d7d9ff5f99bafa35ae9251b8837ec63670edd7ad61fb675cbe4d863d997bbf1ff0cfbd9d4d30bf7973a9befc70e2ebccb6b9ebf675de1da7ec807501b8f55f402f790f9c3bf7e9db86ee861e76f87dbecbf29793fd80e76a0ff3a60f5a2bf5edb3e737d7ab0ac93d24d9d461c3eb97e1afc19c4ed3a4f002314533ebc54337df86bf0664bd92d0e2729d2e409535029f5c51bf0d7e0ce26e9d0e01a15497e0c9aa2669eaa4ea0eb256004094dd9f27a8429bb3cdfa84af37ea1cb81f4e92622dea1df3728f0bf4e76a8213a1fd5539553c6c25cfaafde95f8ac9e33f57801fc622bf596564f1e0f069e019e86c47de3c1e0ebc736879e01ff84e9daf902538bf59647421ed5343c99539ef1e08341158c429bd3b5ec9c39e79ee14a99a558457eaf0842bf30953490ebf5952a532bc7369540488a9d439085fac8843f0241d4e21484ae6d9c2f112ed46427737a) else (if i < 77 then 0xaa32a9786d0973eaaf7a55e2af786bdabc15fe30e5e269957bc38c78b278335a1a0ef78718f06de1c0e875e0d3f83c9caf94d2f134c8d83bdaa2874454d7bc38c45903d213a77d394ec7829e79ee12a75a5503d3eab07427f308532a99789a52a04578703a548729c429075e268421f8129a425085cc5473aaa3378e752a5e01a695410bc738843f07425730ceaa8cde01aa952f0932d2a8217806a210fc1d095caceb730e7af5f8a89d553b2aaee612bc73a954f00d34ab095e39c421f84214b9b71817bcdab3adcc79ebd73ac1e9adcd7e28f7ce2a8cc1d78e752a1e01a69520ebc738843f085cdb39bc38252a1e0cde9520ebc3821087e10b959737ff3ef8ebbff9ba05a6be640b15cf147be75d8a8b95366f556610bf5952ade39b4af074297eb2210fc1d084250e5c8a8b9539cb8f1cea557156f0100f00d34af90af702578e71087ec8488210e5cdb3aaa6f5566f1cea55bc034d2bc2978e71087e1084a1cb92e4dca9bd559fe10b9376cd9bf3ed53eb73d73aeedf094219c79a0697f1efdbb6bae6bbf6e2a98aace5c7800ca55f15ef08e03c234f4b290ef70297800c210fd90e0422b9af7c55cdeafbb9c877b81cbc73a95fc593c0403c034d01488fb81cbc738843f64244815c8affdc8b2731ef9cde341404f0017434815e39c421fa6572737800ca02e0d3c2380f08d3d0dca67dc40af00d4421fb21c0934b9b67 else 0x37800ca0278469e86902bc0351087e995c9736efaef9737e73aeedf72fab1b33aff7003fde6fb99cfbb9ef3be65cdb2e4b9d816f9d46afddbb9de3788ed0f2654e2fd64421fa694eae41ad7acb4761ba1d971e39c421fb21224d29c5cdb2f9afc1a86efbc738843f4d2e639a1b7806a210fd34b8fc470cea3743a9a5e39c421fa7172ccd0dbc0351087e9a5cce75b9e75df9db78dfaf6df73d73adf89e69a5cd6b36fdddf7fceb5c32b873787aea1b7843a687534bc0061087e9c5c7e3f5d7fcd7c1b9d79bc3d750ef079e11007843a689e53bee2717800c210fd90e04a65c7eef02f7955675e79b97d688170597323bbe67f40ebffcf70293b980f4ddd77dc9c73ac0b6b9876dd4efeb9bee7bcddf7726ebf13735a01df07aedfbbfb9867f73ccddfdc84ee5fbbb7ca2dbbbfbcb9ef3ad008169f3eb725cc69677f99728337cdd02d681b272ce6d902de81dee639730ceb02da9cdee7ae50382e2077c17d6bf503b539b5cf33775816d736e37eb24b7be52737eb5fb7e5c4e7cddd6bf5038ae7748a05f789673ac0a729cc573de53992e59ce5c795742e974029a0c619d4b6fde69e6e35f188ed8b562b3592e45f34213ae335a2fd654c6ab178e6d31cac566918bf591087eac56891491ab9be5cecb67534425326ac94ca98b78e71087eb3568914b939349bbe65c9bb76efee6d9f3fb9337558acd64a9816f79bf79a51abc)) else (if i < 80 then (if i < 79 then 0x738843f59ab45cf339bc00651a3c234f46ab35e01a8843f5a2e4f6699cb932b37269866ecb9de509672670cdf22d562b36566ce80bde752dbf7ee34c381aebcefebcb177d92d94c62b17eb2210fd66ad122922d72ff9d7564a75af5f9fe16dfbb7c89d79bc6828d386af0040f00174c5cad3dc59af1ce210fd9091114b94693af6f9f5b8c9742fae6eedc6b36566cdd964bde53de1a67935786beaf18bbef0580f05534c64dec6915ee2d178704210fd90ca22d728d675ef73d739e6b473a35ef3befdf725cc339cb9e7bcb9dfd73771ad195a3386726ba67fbb875fd8bc7dc8affe5c64bd92a62c5cebfdcf3376fe17231975c22bf5cdd737cdf73d72fc4f0f796468e5fdfa624a6fedbd8beff914b9e67f725c8c5fffb9bf4b254c73fb9e67f7231dfb9ad6d5d38e6efee69f33fb98e5c64a9874e9f79efe7d6e69973d733fdfbb8ff9a37d32c96adbad09ad696f5dfc3bdc794e39d7eee4cb2522f3b75cad37b92c948909b7d77f0b9ad00dfd39efc7e7df6e1bbe3239efce5ccfb921eb4fd3bf1cb92e6ac8dddf2e6f973ba1db821f90e8c94b891c29c33b75bcab412f5cebdb7eea115a2b66509a56da77ccf795a33ad09a192a639d6b456cb25cf67bfae52ea115b38660c2d99f5cdf226eb456cccfafbccad1cd44e047d3264ba42512d4bd959da4f3b7565f6f6cc325c8bece12d5cc965faca9a078e6d34c4b24da4f else 0xafd64421f92c92e94ab9ae6ef6cbb25d55f6633789a5338f0e074d012e936bc4d0843f25927d73ecbcf2c87209f7acbf7492cb8fc77ecbcebd7cb21c027deb3af592cb9b77ebd777ccd9bd97d7b6f662e672e683469992ff7cc9649f4a55faca99778e6d3544ba4b2fd64421f92e93693e94a952b9aefff5d37fd6f10f725cb24a7ef9d7732b9bc73a99778069a660965e39c421f92892eb97f4e7375cd33ab2b7b2f9bc73a99878069a670944964975e39c421f92892c936b99ceb73395f505a97dcd33af5fee7bc909d24e5fbb37d92e12c94e9cd37df0b2b794b6dd296d5fefff6beaf3b6ffee43fbf7eedfef7c85d73fb9be52d22fdcf7d32e4b93a652dc3f6ebfdcbbe67f727de75ed21264e6d92132084e82725c92131484e64e3f12f5cebdba6fbf1464b9ae99befcadc972fedd7aecd32b3b76ebf22db45abef675b97f3df2e0b7eecbce9d6e5f9d6e66fcdf4ceb16b25a9adcbbde5c7955fda4b7f9cfd73ef7df0d92a25a82c928c5bbe525aa4a2e6f9d6f92e673adf3dccd2744b6d251736dfd7af4be069d77efe9e850987c65675ebb997ce5c78e75331c671e0201e01a69a0926fdc25d78e71087ec84889649f5c7e37599737cb94cbcebdbad64fbfadcc99c6635b9be5cdf3a5c5353ce984ee7ae7592892cf4caab94b52f2fde4cb5973793adecbcebf7732cd4a5b175dfdea352d20575096d1aefef5aa4ce8) else (if i < 81 then 0x4b52fe9209d7af791d4b093a2f28121297e76f66cc97557d83cde2694c7bc381d32e412472f134210fd6a92cb9ae7b3664a205f60f378e7531ef00d34cb90491cbc738843f5aa4b2e4ceb734cdfbf75cdb7592ccea50b7f6944ed28dd77fbf46c52242526fdfbae5f105f2bb58f4c194c90944b5298f9bf7efb97f3d33ad2d8ce5df3a65cd77efeff5ceb7c94b6e239df3adcbfb494fdd8fe99729d212959735df9e99a2a14b532ce799bfaeefee6f9bee699725c9ce33dfb9b74ca5a22be7f7265cd77eeedf5cfffc682ff9dfd34257a42512d4f5ceb1049b67355beb94b48a76eb107f94b4d67d7296c5cd56b9aac55abe5efd3759299efdba7a2c2c56755152f4f62ce4eb7ce2d9dda2ccb7a3f595346f1cda690a14a25fac8843f28d7145fbe75dcd16ad1e9cde39d4d23c034d34a50a51af1ce210fca24a45c79f565c794e19d65b3996f4789a5344f0e074d1942bc4d0843f289736ce6f0e094d13c19bd34650af0e08421f944b8fc11e5d296c8d696ce735bf1cd38b453af378e75346f00d34d2144bc738843f28d72b3ad2d98e61cd2dc0b5a0d08fc759731c68f5ebb9a4ce5c78e7534bc699e0201e01a69a7928fca5f70a34a45e39c421fb21222997127f1a44b7204b70a735a0dd5a5c5a6926dcde2694d3bc381d350532f134210fca75c797e19cde39d4d3bc034d350532f1ce210fca75c79a20df5cbf74b8fc else 0x77d73ae65cd7b74efbafd78f7df64a4a1095c5a5ef3ab4f7efdd516d516ace9a82997eb2210fca75cd77fd6e61dbbd9df95171ecde3414d3f1a8780207800ba6a64a7f70a65e39c421fb21222a173083535dfa53ca5a6f7dc9514a33f5833da9e75dcd3e178d13f6da8b8fa8b92b25a69a8971e39c421fb212229d71f8de99cde00329a8e352f08e03c234f4d54951ee14ebc0351087ec87022a57339729a894b754fae5cf5c94ea8a9a45d64be2e3bbca675d3518e592dbdd2d35677d92d4a2d5bdfa3b5fafd77dc964b8fcb25c97d72e6f9bec948aeb24b9a65f8cb92fd78e3cf8849269973490ccfbfade5386592e3d754528736cb8fc46fca8b76b7339735ca8b32ce3eee69964b87e7b75e6e5d2468f23c7eb97e8e73d7aeff743d3d7cdfbbaefe211eb9bf7df0d2d429d97ca4b54a7d2e6f9d6f92e7bcebfe70ca5b6b8a2ff5ceb7ca064a77bb8a2a6927117d053e37ae2e1cd587bf764a75c7e20a29132522db877a1f56f7e0dbecefd376cf7f5ed46b7d7abe1df57b7186def7f9bbb73afbe77d78f47a47a30815145467697a8fc5ccea7cb8557b6e64084fcc8f5fa7299078cfd324bd48f5fac8843f55c9c915c55fef95c39bc6828f9e002e9905eaf1ce210fc8f5c79f3ca71ceb5c39bc44a8f9e1af69905eaf134210fc8f5cdb2b873786bea39782a9a3e5c2f0e08421faf571f823cbab3af5b2590e4b8c9676b)))) else (if i < 90 then (if i < 86 then (if i < 84 then (if i < 83 then 0x7e39a7ccea72a2e3eabdeabe5d9bc6828f9e002e9905c2bd5e39c421faae5a47ae2afdf95e3951445b3786bea39782a9a3e5c2f0e08421faf572b3adc4d7bf35fe6b66b2e79873a9f14ca8b8faaf7e6f1a0a6438c93c0103c005d33b2bdf247dc5ea47af1ce210fd9091138b80dfad06ebf32abde30e6f112a48bc35ed29d905e268421f832e3cbf1ce6f1a0a48bc005d29d905e39c421f832e3cd145cb5459535fdc5161faa4675be72aeef86c951454f33adf25c55fe9f32abc364b0157f3e71eb951742caaf3192daaba39aa9efeeb9b3e1f7bbf2abbb6ecb8426c7e20a2d4946f155d375316df7d72ddb37d6edddf65f0d457e86485536a06884a149402a76059ca5b6df51695e69c37c8765cdf296e3d7d45beffee25b7e99d6e6994b71ebfb02dffd08b97592dfeb9d786545bff72ecce39bffdffdcd33fb9e7d724a2a2e7ec94ddf8a4e997e56e397fced5e53405ce52dc3d45215e49f6b9e652d163514e579395e4e7f730ca8a9fb98e7f73d724a60ce10462966febbbb7b1cf5cbe1af34a5a8a2a2ae9296a4af24ea2a6197c94b6e72ecaae8e2f3fd72f94bcde96cdc32f2071cf5caf24ea2a21199c244296cc04d1ebd38652d2e55c926f52a7da05cffd6bda252daeef9b3b76909b1f886ddeafb2bebd0a912a728b4a28a881a5e05296daabdbaece3d630b98f394b6f55efd6e6f94b4b5c97165f9ceb41ae74b9 else 0x4528ba2da8a2a14f440d282e75a8a46c95d79a531a529a5294d33ad92d294c74b667afbcb25ae592d2bc93ccaf243d062a503523451510f464289ba22a97a4506a129b74e121346aa456ac8501280d421a8a2a07d3d14b682408bc2db30b7d9dbb5e57f12cf6cd9dad9c2311cb3ee9bfb3a71bf08af7f7d3d76f639b5b2cf92d93ddefd31a523f9fbf3d7225a77e979bd5b32bfdc776e979bedcdf470aa5b0999dfd186dd3899bf5fede1abf6064df6f0e36ea74cdba2736f5ebd59ba6276fd4e9b5654eabaa6c38fc41694ea9ba6c398d6d4eacdd13745bd15fe8a774e2295ca8a5f09b25588e36491f84606739bc005b8fd1d9357e230df4b670ec2f10ed0e1b3ae9c876b9fcd73ade3bfa73f7d0fbfd186b2fd7efd5fcae6ab2a6587d77ece1f18845511544dfbf08cb12b9ac62915e8a48cae97ec68c82de9fcae7d377232f18d457a29e53744de871faa32c922a88aa612268fd318de22f2b9fe5e3618fcbc677490b471b39f3f08f5b6706d2b9ab67424b6464dc8c5797085a532a48fe2ceae6afd31e575ef1172469e57355d7bf4c3f08cb4ab9aca2bd73e8a491c9730bc4d1fa3937a1b0fb504a7c6a573e4e513746c1b39f3f088ceae7f0bc6b346a9e7ad9d0bc6b3c6c31f95ceff7f2b9def1a1cdfb03b6c97372afdfafeceada5fc38f8dad36f85e3818db39a3c63db21cccb1a3f7071b22da857d1f8fe8d82e52) else (if i < 85 then 0xa57c26c9578d52e6a42d1b248fc2316dc9464abfabc005b8fd1d4dc3f118dc957ed9171b1ac6cebac1bafb793357ea8e37bedbeb1bfc2d9138edc05cd4a9f7e111c15cff9219fc88a953a3d6b9ac61cb3f303f2da2e6b8d6f46cea86cea86ce7d2d9d24e1794a7097352152cff1add7e98f2f117f2b9aaf56c98f78705a7b8fd30d9d510f8b4f2ce8d9cf9f84461973f65e30254e871b0fb6acddcc1ff26051fa63bbc45fbbf4c3f088e1ae7cb1fc6f1acb1b279eb6742f1c4eeb9dfe5b22d1cd38ad90ec9e5fb838e318947e3f638a8a514962be1364aa36461ff6e22e74b64c5faf3b71d7297ab64c5f8f7e5cbdd73a4be5b38d7ed85374b9a978f92ad6cea86ce7d96b11545cd51546c88318d56c237a8af45262ff9225fd9bdefd61dde2e25ce0973530ead860c52e527179eb6742f19d5cd5f8fe0df2e529d2257c26c95462973e5438d9b4af5fa6b34528a48c4865c8c3ae7c9cfee57ad91706c3163514ae5452522612f3dabf5fe3452b9514928968918be1658d5cd4bb5f8478cab36af57eafa3e5cd4c048cf7e11e33a8a572a2921531179ed30ccdeb7ebffc8f4bdd642fbf5ff8c32295ca8a4914c14bc49c5f09b2554c82e6aba4c4b928b6491f8464ed6896ecb37eb74c4f6c3e9c45511542212f6e47fbf08ecd514ae545255a5ead9d0bcae6bd9c2295ca8a4b34b9486568b64abe6ab64b8485bb64933452b95 else 0x1490e97e912af566d7c2a4e2c92d93115d2f3daae54da54a58a46247ab459b5f09b06c1c7d3d2726f0bf071fb03d99ce4d514ee6e8a514bcd1b3986274fd5181dce6f0874b8f178c9f3f63c61f0bc33668c43646fdc8c4e6f003f9fbe8c57fa31b65e35ef19de5757cf5f8c83f544649b21d3c87ab61fc655737246b19d5cd573a5c78cae5a5c248d5e3078de1a7a71f9787abd24655c6c89dbf544f9708cad3518de307e5e1a78a4af978c1bf5465a99457eb29325cc38de2f0b9d2d87daaf1ac252b2f1836c89dbf5446570bc3f3e8d83f4db6450fc6c9b22b0f1afc786bc6d3df3edb52c7de35f6756df8dc537385e1ff71bc3e3b641d2969578600e36a5c54b1abf6be8d915ebcf9b3a1bc6c08cab67433f6062dc94ecd5e11a771e3454dd3f6ec6f0b3f6c87adb1b46c8f661fb7b31beabc70ac6ff0bc77de397efdb8057fbf607dc129192bee5ed7d71be2dbcc0fcb6f8c87ab646c1b2384d916896c8ca385f569c22312dbf190ebc6bbcbc370f92256ceabef1882dfdc78d73646c23145bf96d56c8b43f604636cbc3f395fa5c6c23705a7e3fde00dde399e5e1fecc1c1306a57d5b0b1b57eb16c8b8f1c3efe5b21e8b9a711b21092f2f0c81c714c3abf77d8e2168bcf9b3a1bb6d4beab67433f604718c2f6c3ee196cb6430d538e5f3e4b35b2360d91688da665a6971b08df989fe56cf72bf1de399dde1fecc6c131)) else (if i < 88 then (if i < 87 then 0xaa5a55b0c1c52517eb16c8b8f1957eefc1c82a531179f3674346a8ab732c77bc4a332712f57233a4a7f72c56c87ac6c3165514eb2a12c57eb1abc77f1a2945253a5ba4a2f3ecb2a5e2fd81e350b64895e3974c5180929efd81e3528a756b137723130d7eb1a1c5b6b78eff28aa156a6ebe0e22945252260a5f2542f3e6ce86a634884c24a75b3a19fb032c4af52e595b790e987ed87cdc914c7b919efd81d9f229d6b4565e59a63ad9171e7ba294525b26324e2bd5b3a1be664325da9bbb6743668a51491e97e952912ad979f505ae92e13152217eb1aae52bd2d12512315928a5e7cd8360e3edd02e6f1cdfa99be2e3592fd6593578f0786ef00cf474b4f78f07876b25e39b47cf00ffcaf6be1f26d592fc1574bf593645ca8ed6cb64611e3c10ddb0fb0ebaf78f076c43643d6f3dd64bf0521d6c8b97d885ed5b23099a6d592b94865faca8716cbc736ab457490ea6d7eb26c1b07311c97983cc3378e7519bc034d564bc739b06c1cc32fd1b9bc035519bc24cb5592f00d4d8360e565fb0dc6c1f8778672f30c0d5b23419ad178e751abc034d568bc739b06c1c4dfbe5e39cde0032871e11a7aa6d7806a6c1b071e4d2fd86d838fc3bb1c9bf89ad568bc739b06c1cf3bf5acbdf2e5cacdf7983cc16544dd1cdf9b645265cc737d65a5ccfcca6f4b8d93c6ccb6c1f2311c86779aef7c5b0dd15f9ad17eb2a3578e6d56cad17 else 0xeb26c1b071b394e186afc17378e751bbc034d56cbc739b06c1cdcdefbe2d1d4df7983981de7be5c6c1f23c3e9bef3ed5876ccc7c5bd8821bf46270e643243a442fd654c3bc736a432fd64d8360e26ff461e3117b139910bc73a98978069a910bc739b06c1c7e6af3fc737f378d05312f0017522178e7360d839adf1c2e8fc3e65e60d838f91dab26fbcfb35ed1e478b137ea432442fd64d8360e2f7f4cdfd6bdd39bc6829897800ba90da4885e39cd8360e3f35acaf7539e65c79fd657b67e3ae4b94c3cdfdfafd6f8a9ba2f68174734cdfd6f306c1c6cefc8c4b9de6feb7088f4dd71cdfd6bdb399f994dd82ece59971b3a41b394b60f6dc726f627ced6ce22d92ae98adb85b2d831af3e6ce868c86378cf66442e464bbb643d63618b2ad910e7eb1abc77f1b6742128bcfb2cabf6078cebc72e9a5253dfb03c6a1fac69a978eff25457c6a4885b3a10894a75e7cd9d0d4d4138b67433f604675b0fb5444508ca94fefd81db58462d9171e7b910912922956b67437d8d2a2ed9d0d9910b674211e948952bcfa9892717eb1a91292894e918910bcf9b06c1c12a6ab36cdfe6313b3159bc73a98d78069a912918bc739b06c1cc739bc0065314f08d3d4895e01a9b06c1cebde315d76d5e39cd8360e3f43ecc6cdec879cb25ab2bd70675fa71b22891a5cdcfb50d90e8b4d4e2d53c67eaf003f8ca95facb2d53c783c6b1e019e9) else (if i < 89 then 0xb02a7de3c1e364f1cda6d1e01ff92ce9e36847a4a258afd64d9172a6c8ab5b2308f1e08d6361f6d49ca963ef1e0ed9d2a16c87ade7b91e92894e938b645cbece96756c8c26647a52257a5a2fd654c8156bc736a4a254a58a4e247afd64d8360e53213af3bee75cf3973f9bfac8fa55f008ffeb5cdf3737e238b213d7a656c6776e0d2e6522fd654d2bc736a4a24e2522fd64d8360e465756775697bb643a87da88d489489494ce5c78e752cd9bc278069ac939e527950897b84e252253a24bc739b06c1cc167366f25cde39d4cebc034d548938bc739b06c1cc92cf5dbddc8cef5c3eed839adb31c9cfdb3af0eb6c1cf796c1cdb7e5b3314946c1cc3d7c69676f4d46bb1a9dafd37b3556358467e654a55afd654c6bc736a53a542462fd64d8360e4636fa1ed9cb8f1cea6a19bc278069ac94fee14ebc739b06c1cdb8f0d71d48ff7c5ce6fedeae6d9c3af5b60e7bced6c1cebb676e3f5b66662d466f0c60f10b6c1c8d4edb253d3dff73aedcb513b5b27bb4a4ae1ef7ca95c8d55f43d9b3a6b59494d6d8398e361b4a4d3b5b073acb60e153ed930f337dc971b317de5b387e16c1cc32d9cb1b0736dfc3aeff5a6ca6fb66211f5292a53d732ad736e78fdf0e72e75ef994ff8e6f949a7bb9d64a4d2e3e9cde77e65b3288fd3ddb07149efa4a7abe2c8951c6c3f9ea47d4a4a9635ac59b665963470b1ff3247e92934fbb97e5c else 0x7d2f8bb6fe1d765b388f5d7875de4b634bd351d3597f5e8da4eadaf5dbb70f5db7b6ed966c95eddbb370d9c6d9bfd9b96ce37b3745a7dede3eb6c94f5c3df6f4debccf7dfbfacb6fc65b25e2f3ecb7cfd81e37ef1cba700bdf7ec0f1c12d97eb1a709e3bfc9834f1c22d12d92ed2f130179f3674353825a54bba97942f96ce867ec08dfb61f70cc0f7ec0edc46c8b8f3dcb64bb4c35b3a1bee218376ce86ccb44b64bc4bf4c25e7d4db97cbf58d4b44bb4bc4bd4c04c34b65e7cd8360e6bc1b59eed90f5df6ddb21fab378e75378f00d352d92ed78e7360d839db6f39d5e01a9b06c1c992d9edb79e9bccea5daf1ce6c1b073ccf5cde1eba9bc7843a6a5daf0018d8360e367086c8907ae7ac96896ca6fdf7eede490ceadf3f2dc6fd3996fde361e380f00134e0bc6c3c709e33f4e1bc00ff26153c70ef982bf593645ca9c22fd6c8c23c782380d87dc4307de3c1db8ad90f5bcf72f53116c8b97dbe30aad9184cef980986bf5953825faf1cda97c98297a980bf59360d8397e71bc6832df3c01078dfbc234b4e03c01078e0bc005d384f08dff260d3c708c05e39cd90f5d4e097cb643f53c04046fdb0fb86607bc04076e236421d3cf730d6c87aefb8860d5b21fab32fd30978e753805f2f00d352f530130d2fd78e7360d839de6af00d4d8360e78df4dfdbaf66ff32f978e7537ef00d352f978e7360d8391bfcb81573f9be))) else (if i < 94 then (if i < 92 then (if i < 91 then 0x5fd7dcbef790d37f37f5e6e799dae4b9325ed0bea57ff2f0c60e62df4dfdb56c306ff7f4e03f4be0e0e65f2602fd654dfbc736a5fa5f2fd64d8360e759ddbfd5c02f92fe9ddb21d43ee0e65f3bde39d4dfbc034d4bf7598097cbc739b06c1c7e178677ecdfebcde39d4e03c034d4be4bf5e39cd8360e46ff0f6e06bbfd5b072b37f0b66617f5730cb85f7be5b618381b75f8e0ceae175bdc3e9c4d9c56ce43838dafab674e7dc7cfdb90d9ccb7726fe2e57be662a64afd654e33c736a60a61261a62264a62afd64d8360e759d79bc73a9c278069a982bc739b06c1c0565b317ac536ee16bdf875e6f1cea70de01a6a60a612f1ce6c1b071f8597bef8b8b853d7070f330978d05386f0017530978e7360d8397e737800ca70de11a7a984bc035360d8385a7ed9c39bc006536af08d3d4b45e01a9b06c1c7ceace17236b871ebbfd5b072387aeb3d7d73ebc6d9994e26785e02e1f2db07275f5d9c5c3d77bc720c3a7bd5e18c0c1f731d5b02fdbfd7b70275f5dbb5f89e17e9bc5c2eb7cc870710bbfa982986bf59360d839e77dfa70b3930695780ee71e5fbea607be2d3853b7ce785c9cdc97275f5312987930695fde18c1ccb853d75716f989f7cbfae16ce67dcc75ce9c59f25fd7cb60e639d5c63168d839d638daf597f6c7adb0730cb6747b60e638e46bbf7db072fcb60e758e4ebd6d838d930f337dcef2e3662fbcdff2d else 0x8397e5b396360e16df2e61eb2e3664dedbf5d6627c717d5cad7d67d7d5fa8f7f5c785e286d9886050bfa1834f5c708c9f31971b073f9be5ed4c0a97f5305a986cdfdae189fe66f97ba4c0d3eee3e9abcee37c6058bfb38f8bab84f3a2568d999d76b670aeb7f6be17592daaf85632d37b6ef2df3d7dd36dee2365bceddbeae3b64bb772afac69d195fd9cb66fefe8e667e39a5b261a64a652f3e6ce86a739b3a19fb0239e64fb61f740b6a19befd81dba2d9171e7b98698c9a0b67437dc432686655b3a1b32d932532933d79f536e64a672fd63532532933530d2d979f360d8391b7bdc4db8f6f9bdc7da53bb74e37e9ccb511cabdcd71e361e39dc73de1ffde00269d08e8999771e361e39bc74bdba6f0fd39bc14266f0fd2f1b078cfd3a85dc89e007f8de1a49a75f1d3930fcc6f347f378e6d5e1c0ea673f73de39ad8360e18698c998bf593645ca9c42cf08cd5b2308f1e08e699cb61f73a39e637977e61d4c3f78f076de71d2cba8d90040d90f44d90f5bc9a6f6ea49a3f53496c1b02ed6c8b97dbc4de11a576c8c265d2931bcd04ce5c31933d3357eb2a7399bd4662f1cdac98de64a6979a7e66fb863253a61a5da66afd64d8360e167efbfc6a2716f36e9c6d922d1c47e47a7171efedccbb4c34c65faca9bc78e6d4c34c64bb5fac9b06c1c0a7a82d1f85dea68abd79bc0065378f08d3d4bb5e01a9b06c1cacdf731e) else (if i < 93 then 0x39ebaf4e6f1a0a6f1e002ea5daf1ce6c1b072fc6f337800ca711e11a7a986bc035360d839b6737800ca711e11a7a986bc035360d8394e24f56ccccdc9c6e672e361fcdfc661d6b2e4b861fbe5eb7eacedc79dbb394cdfe2e6edd1ce7e6bbefd4c94cc4cd5fac9b06c1ceb3b395af4735e2159bc6829ce7800ba99299899abc739b06c1cdb39bc0065394f08d3d4c95e01a9b06c1cf31ca9d9cdc79bc6829ce66f09e002eb266799bee19899abc739b06c1c29fdf167ce79735c933295fefbc318394e6cdf79ee9db8db310c6afadc73ace96ccb31abacd1f6c1cf26253acb66598d66c1c7e17e67498da7371b261de74b8d98b3b71b8d87dce9bf8efe3dbb4a7a98d5332b58e7dee821ed7f599ffb7494f473ace931adeee3f0b333fccf3a4a7d3eee3e9abcefbc737694fa4c6d2e187efa5f17a6a35f9d37de758b8937b8ef2d6cddb7aece8752696ce1f3b336d92b6c9edfe9d17916b31bec935fb38f3a6c74af74cc1fddd4c1d52f1cccf49a4d45e7d4cd9a2bf58d4d04c64d149a5e7cd8360e466ef71f6f7dbbfa7437e931bf671efe9c1d1edd26c8a27dd54de1672e3f5953accdea78e6d64cff31bcd0f347cd5f70cf4c64d04d44d55fac9b06c1cd64d7944f6d1cf5eb578e7360d839a6737800ca71de11a7a98cbc035360d8392e7ae7acf5eb84a27768e7a71fa740c6a19ef76c8a27dd1ccc64c6a3f59538ef1cda9 else 0x9ee13413197eb26c1b0735b64934c71f574357475e667af1cea741e01a6a68267af1ce6c1b072cc7435e6f0e094e8bc19bd4d05e1c11b06c1ca74675b9673a74a75b64dfae6e69cfdece72e3611d5d668d2bfbc3183855ad9bf06b276dfdbb3adef66fecebeb7e8cbf9bf5953b0f1cda9aa9ac9aebf59360d838d987975a76945fb7aebfecb9d675b60e699d6d839ef1d7dbdf5eb6c1cd33afae1ead8389bf2d1f796c1c973d7875d67d6e756ccfd2d9886ad5cc39fbb67359d6d9c2cd5a386afbe2b61836bb5b26156c99fbf56c9e78eb4deec3cb5b326ce36cdc4aa9b7a767dfa768b26bab679edbddb6cb364af7ed6ced3cf4ed7e21efeddcda597e8eea6fecfaf7f4ef3cccdaff6efef6cca9c1e0d653fac534d6c9f6864fd4b8fdfdba8d9c934785f82faf178afbe1178994d7335d36937537d38579f537afd6353653713753793852f179f360d8391bdc5d8eaf2c79d3f53deed6d66fdf88367586f788beeedfbffbbbaf1cb6cbb6728dbbf6d9c5e0c3b77e75f7cdb22246bff4f16dde6cfdef1f5def132373df0baceeeed96ced4db66c7931bf24bfb71795b3af339367ce3f70d94e35faca9da66f53c736b26bf9c3e7179b9e71f9c9e6cfb86ba70a7126e271a7226cafd64d8360e6aed699d9ddccdc5e39d4eebc034d4dc5e39cd8360e4e72e3c38253bacdcc9e0cdeb26e7b86e2f0e08d8360e4b85e7ae19eae36)) else (if i < 96 then (if i < 95 then 0x6830ff7ce37e3fd1cd756f71e37e3f87ae9b1ddccdc5faca9e278e6d5709b89c2bf59360d839a9cdf9d1ddccdc5e39d4f13c034d4dc4e15e39cd8360e2e3ff9f77be966e8f20fe75f5e6fcb92e150e8733ab5266e8eb639db7a775f81dfd65450cd733717eb2a789e39b52a13353712a297ce15fac9b06c1cd71a9ce5c7806aa7399be04f0932d64cdf70cd5e01a9b06c1c23fec90f48c460c863ce48ff708f5e1c1299066e64f066f5923fdc23d787046c1b072320e3ddb2496639dd7378d053baf0017537178e7360d8391ddd79bc00653c4cdc89e11a7ac9c3ee1c2bc035360d838f238f1399cf5d6e7532285f3adb3ade393aeb2e6b6c9db66f7df8bc737de7bd4ad5e517b5cd96cf6791b3b8b079732b53917e9ca6b9e33f52b57eb26c1b072fca1ed9bc6829ae7800ba95abc739b06c1c7c3d9ae2eddf39bc0065378f08d3d4bb5e01a9b06c1c2b7e77cead715b4cde3414d73c005d4ad5e39cd8360e46bb37800ca6f19be04f08d3d64bbf70bb5e01a9b06c1c7bff35d357c3acdfd77f0b996f26fdef2f5393f0f5dae275ea62d34cb60e364aefc90ba9cb32e683d3d6fdf6c1c4df97cd99ebd7ab60e4b60e167e9dff79eb85b072ff5dbadb3b020f7afacfae7adf9eaf1439ab6647ae5b3132c357ae8dfe178ffefc2fda8d839337cd9fbfcedd66cfe192f9735bf5790b4aff85fb51cafaf4b64a6fed6ccabfbd48e else 0x97c12efdb0ed869bef2d6cc9d6573b7acdf6c0d5becd7b671766fccb495ae0de14fe6f2f3dc5bfd7d65c381c1c6257de6b55c25725f262af3e6c1b07237fd3986bd0a65e59976270df2d2c6adb677efbe1197ecdfe0f0df7c2f399969aba0e05fa729e566f53c67eb26f79c1e727b86f2702722fd64d8360e6bd33d7af4efe6f1a0a785e002ea6f2702f1ce6c1b0727ae6f0d7d4efb3732782a9ac9bdee1bcbc382360d8394efcb64435cf32e7ae7af53792fbe76e9eb85c6cd06afe99bef3dd5df2e9ebb769aba716edfb4f078733793574974bf4e5376b8d2f19faae349c0974bf59360d839ae4d5c0cde00329bb66f813c234f592ebdc2e97806a6c1b07276bdfcbcbeb64c2facdfbe6ae0edc6f0c5ce79930343963773ab8665f9aba4d5b1854ccc24d5d3e4c2a3f4e5386f19faae2bb59bf3097eb26c1b070c0f7bd61cb64df0b92e361aeff57df4e0cfacd5d39e9f37f3db85cea622fc2e4d5b69b38fd6e6726ed4aeab92e619d2e46bf670f9d36799c3cf530295ff93097ed4732e0cdfda6ab7f6d9f7fdb30f0ebf730ea6ad485ae1d6d9c9db38cf7d5c3eb7cc2f34d723877c95b6db37f9ebd7dcc3b1ab6bf85b3b5bcdfebebfe5b07357334c987a5b073ccb60e4e1930f490ba7ab60e779ead839eb930f07ae39ebd5b071b3a14c2fdf37ef753d642dfa9a7f2d839afccb60e696cccc663b242e2144b60e365ca27) else (if i < 97 then 0xdf4e16ce0fa39137faeb73cc7535b92e7f25dbadf8d98ffa66fdfdbfb665e1d7df5df32fdb0735f9930f4b60e11acedb261d9b0736d96cccf257d1b2f2e599bf7cb4acdf7231d7cb4a6b70c4f6ce33dcd35b38262d84fab6bacc3d26ae92d16c1cd5b56c9ecf596c1c30be379d4c3d32d838d9248e44b8d9bfde6fed2aea7157d6d8397e50f638acd9c51b0737cb963992e6196cefc6c1c32fdb3a866fadf5367146c1cc3255e96ce28d838d92e6cc3c3eb871d75f5bed93c6ce3257fc6c357334faf6edef3d76fafa97f4bdc02cd6cb364afd71d4731d92cff6e9c7dcd9fdafd4feb349d7873cfd6d92132fdb3612b430e86ad085a1814f5c730d3562d1975f25ffbe2474f4897be7b8e360e7d6737de5a6026aad9acb3b92b530ea6ad485a996d4ca4c565b30095b1ab6216d7f9970affdf26adc85bac5abf2472fc967625741aba085d1571efe64b3d26aebf771e691c62cf71abbf972562a91d337de7a605db37967a485b9a4f2f88e163f665e40d98659e92175d5c2cfde7fef2fc11b31cb3c12170dc7ec4979f3662967b885bf2e3dfc253328f34abf19ef37df86b661967824ae970d5f527bcd2b671bf05c7de4b3dcf2fb337de7ad9bcb3d24ae9a974b8627bdfb252f6924ae138f34f79e5b30cb3c125705c9ab8a4f79a1875f337de7ad9bcb3d24ae930f49aba6ae5f943dbddcacb93be796cc330f79abbeae3c88 else (if i < 98 then 0xc55ef5797f792cf492ba4d5d242e9713bf020b3d442e971eefbf01ef5f579d6bcdf7c94eaddd29bf305f7ab667b66d257db30b125efd749abfdf4f5dfd75eb9ebafd4caced2cfebd75dfbfe7dd49fafdf1e3cf6dfefbdb325b327e4bdf5ebbfb6cf579d3efd77f6b661967ecbf909faa619b5eb69c229d38e73971e1c1282d9bca78337aa0e648a5e1c11b06c1cc359c2e36187c0b9c1856c86bece484f70845e1c1298566e64f066f541cc8845e1c11b06c1c79e639cde0aaa98566f913c2f4b541f22211783386c1b071f964e16c1cbfd7b6166f6a3ad5073229d787046c1b071e792e4a2aa4255b071f836817e66f617321178e7530af00d3521178e7360d838f9f8e737800ca615e11a7a908bc035360d8392e79ace1731bf03d18597e1bd351dde39b9bc6829b266f09e002ea839114e962bc739b06c1c9729a8d33d6f90957316ca6fb9e37737d15570b1fef37dc2ebefa75eb2e5fdfa74f92bf536778792becd9d7b8b656d64be18fb597e0dbdceb9e9971b07c96ce5386dad17c76c965b5b36d72cb60e69f7f5efbe9d56fa6d005eaf868aa0ed3ce8be21e8fc19e60d92c9ded838fc198cf81759befc1b4b98db0d247af9369985af8642518d4efa672876323f27cde1afa90ecdcc9e0aa6a83990ee3319787046c1b071f835647f9639e65c7985647f3b372ccb8f936a1c864a7a16364552b3ea9c66d2c642e639f else 0x54e3368fe739e4afa59971b384360d34b5389b5b3c02be2b37ceabe7ce6ccfbc2db26791c6ce2e8a5fac9972a3aa6d7eb26c1b073a910b64b41e9b66f546bcaf81d78e732e547578e7360d839fca0f74d9e9519b93ac1e9effebab8d9c1ba54639d57c3b4caf9e39ccb951d5e39cd8360e618bec85bc03532e5514bc035360d83812d2aa5c086f54e31da630971cd9caa9e340cb9541c882578e7360d839b7795ad65cdf3adb3a8db0701ff7ced701ffb556f9ead99ed933c57d51d5fac9b06c1cea44ad92d4cd36cd5e39cd8360e5675b93d6ae79d6b175ef9caf9e340cb951d5e39cd8360e6d9caf9e0031972a3abc035360d839fca0f72750d5b38c05ff4aef337f2be78d032e547578e7360d8398e72be7800c65ca8eaf00d4d8360e3f72be552fa75e3733973f91da20ec3bef14a4d3e6b3adc7956f9d6e06feb4ebbafb396ccfbe13af00b6ce6d28af70b564277b60e364fe5b27f87ddcc42f390bdae6b96c1cf790bc3711f4c884e1eee05e9f7972ff5cfacb6713075cc5512e7996ce54e03fedff9dd5159d7b6f85eb09b0ed9cd73b42f7b92e48efceb09c571b27ef2ac73adc8348fb3986b28ac3735cb959bfb4777b9afcced71f3e65c8177f5edb2e75aceb71e6b2e5a3659ad9efb96e806ae943a64bf75e3bc7136bf4e6471e361e193c004d1abc6c3c3778cfd1c3c00ff2b7af9bce16ead97eb26c8b951bac56)))))) else (if i < 115 then (if i < 107 then (if i < 103 then (if i < 101 then (if i < 100 then 0xc8c23c78197e966c3e64b6f78f07670d90f5acdf48f674b75b22e4cdf22c9c5e7cbd568ac57eb265caa6d5b2b956ebf59360d838f29f07275ebc993c739972ab15e39cd8360e639d79327800c65caac57806a6c1b0725cecca75ee6b55a2f1ce6c1b0737f94dfbcda5ca359d77d634737e6d910df257d9b39c36711793e94daf34f38e6a83e44f0670d8360e4b9a562bcd3bbcf25cec72b37dcf3a568a6e95f257d1b38d68398e4bf7a32e8d726eb15fac9972ab456cbf59360d8384a3bff9d683c2bf2e64ca6ff7721aefded8390df7b60e7bcb60e6fac97ef56ce28b1ab90e1b38fb8b1f7cb6c2fe16ce21bdb3031f59d793278e732e5562bc739b06c1c6ce212114c5533ad078bd70b60e23e9bf39d6e7bcb98e7ae171334eb0402315cce4231dc6c862ced53a67d65fb8f01a00faa657eb26c1b0719bfeb38eaf1ce6c1b071e5f866af00d4d8360e3ca77cebeb578e7360d8397e6af00d4d8360e3cf7f941ee798ce17270f5df541c89e18c1cd3d7cefa1acff4cfbcf1f825ff3bff7faf9dfbfcf578845f7febfe932579a006041acdcf994a66c83d099f7e84e86bccea74b9a64e9e340cb955caf1ce6c1b07358552b156e61056be429a534ce79e6e4e1f39b9d4c45fa7b39734ce1f20ba3cd5e18c2a83e04f02d8e3ccd33fa29b392fdbf875f7d6e1aceb9ebd59bc56c1cc1572cdc40db0731cf566f35b0702bc81a15 else 0x6ef6c927f3af19774dfef25fbe5b072fcb677e360e6f6c956fd7859bf6cc0c5573bc236b60e79ce75846d7168e3f796c1cc69bf0afce7ab99cf56ce26995ce957be5b073ccb98cbb6fefef0d64175ce1f5f7d3d5b30fd73bdfb4dcf5cef66f7846b05b4d7d7a7ae971b07343afe4bf77ad34845969641dbad77f9f2fd7afc7df8215cad3fba1e9d6af3f7953ca7cca6f6ad37fbd5e18c133ee3e54b9de537b6a83913c31838f95d044ebde9bc1725cbfd5b269bf0807b64d35eb6cdbd74e105a6dded9cffae9ef68d12abee00a58a19be60379f6d7e21bf2c14af7dc5eafd64cb9541e1102bf59360d839e30537f2c2cb8f1ce65caa0e44422f1ce6c1b0734950e737dc4d51e53e65b389e36c1c8c2b8d99559735a75b187ce76e9e988bf8c87f735cf5ead8398e5b0737ceb6c1cd72d8389adda59bcc6c9ffbce9f2e5f9736b37c3535f9c6236e2c4dfdbe7f73562a5b071b22aba6320d838d9d7a9aa78cae73a75b9a65b071b3884b81d5d77f5a75b15f3a6535b7595f57e4a435a7d7cb8e26bd354794f9acb674da6ba2f5ef735ca757094fd32e3f2c11ace6e6fd69d5fa56c597f37db30135ab68759076eb5d29a9fbf048cadf6cc5bfb5c0efdf2e7996cc44d4bb6f572fced737cb66438f3f7953ca7bc806daa0e44f0c60e2c6af95699186b67bee2c54dd311ceb3ab2dbef6a1fd06ead4e5ac29d2a17eb265ca92a956) else (if i < 102 then 0xbf59360d838f27bf3bcd7a6596789a32e54955e268d8360e3ffae5fba5c7e3b4cb4a6b1afa6a5283e00e5fcd35c05b0f5ceddbac9576ca67539a77b6766ceacb12ae5969dae3c739972a83c225578e7360d839d32dbcc6a3671ffe507957f799eef3416ce6cd93eeb5941e1eb733c2d9d252e5716a2b3ad35b5b30f7e1ee9bf73ae7be5c30a97f3dfa675a6ba2dc47b9d99d69ae8b6cc96c1c4d536a99ce5358dbf4b98597c12bd6c3a10acebd7ddc9d6e599d6d839b65c6c1e5e51e8ef59d6d92172ccb649db0733971b06cccde68ad9c7fa27972ad93ec1a4aca6ba9b7bf06734cb92e6de9a9aceb71b3877596c1cd32e0553155cede7ba6756129ed541e13f6a39d7f9d68fda83b6f972ccb8fcb30b3791de70d5e05b1cfe085f216e99e4a83a56358e699729ae97379a8a6b3095ba9ac99ccc329994147a6a83913c31839b4a8a513ca665ce3e558cb6fc5a4f5eb289d2d936c7a71b3746c9268d1edd77f5f5b5a93556cf7dc3e85d00289ba74a1f33a6f563fa0dd4030e5af0b47d7e9c65ca95cbf59360d839be6fa0f0f2ac78d032e542d78e7360d838f3e65e51fceb41e52c782e933579f3ca6959283c3df9b99e3f5e73adcdb2e485d2a83913c31838f27f3159390078d032e5507221f5e39cd8360e32f89a4dc7e01283c0df2e46bf56ca6f6d0a65fb7cb34b172d3bc681972a83c229978e7360d8397fcceb37dd7 else 0x969cdf5e224cb95299789a360d839be4df72d3bc35f32e54a65e1c11b06c1c7e0af2f965f39c7f58e357ccdf4d632c7a9dc2bbf7cdf4d76e38cbcb749c2d9971b058e1e5a79be6aa99dbaefd96ce03eed9d63eb973ccdf4ce3a6a40b1ca6c1c4d5db387b37b7cef94cf532c792f558e5360e36719d3eed9da1a35f2e7f2b19d15de9a9136742e9f337db0725b071b3a165cc65a2b1d5f6be6796cc058ea9b2fd1c83a57af9d2fc11e5d8f7bf044d68c7e74990f99bed98b8d3592e6f8d95f6cc9bfd53525719798a6ae018137cd5a392d988b1cc725ca6d3d7bece9bed9d55670ff9fe9aafb94de99d9ebbf9b662367555ada90ab67bee59213408a0053b54d67d69adad986546ab2fd1ce4a6ba2dcc73b535d16e6d4d4ffcb605452b3ad078a9ae8b73c95ed6cae14d7bcf8a8cc4d489b0794e0aad354cecdad83374f3adb3a53d7b75a671275f5bef22b410c05b3c7680b421a853532a69d6544cd33334d61969b7d7dca8a39d6759699ee799725c4d760e9994d75338d9d1ecde7e331d6ce3ed93eb57c57ad9efb98c83d16940ea14f408a02d3a43ca6b8ea676951b75e6fda7daa3371e4f3dfceb075c972ff5d7b77cd75b64d1b36cebf2d9d51bf4a7685461faf9b55024bee5cd04681542ba8c6a68a9a55e14cfa0ecd92ac7be7bcb377c7df5b64421b390f958fe3efad07e996da756cf7c065d1d76e166f526b536720)) else (if i < 105 then (if i < 104 then 0x41dfaff877f9941b9e7df5b674c950951bfbfe9ac3e6dac730a8906dd6fc35b066ff1d9aa0fd337c3ddb04d78eec4cad9c675a756ce0c546a4d39e3d6f8ed9c18a8d0b1a3e54d96ce369970edd77d0791ad48b6720f7f385b39fb64442fdb6c9b7ac2a8cdefdf9e1c7dfccf9efb7d6156b3adf34765cd9c69076b3e6a9a7d15772be2caf59be0d96ccadfe70ffbdb3846feb8739f097fb3d7ba93db39f67925c2d9cfbfc3d19abd04c2dfecc01383e6afff2fc2358265dbd6098bdffd60911fcdf42c9127430592b25f09b254092aecd44a825404923f08f9cc3a597ac9048bb82706f589504a91865c7e58712a0950139f3673e96ce927010a69c86fc6fd3009d5009cf9b39f3f088d42cbd64d978c0820e361f6bca6ff2b9a3f4c027540273e7e110e965eb271bc6b2c6c1e7ad9d0a09d0bcd36cd90ec9e5fb838dd96b47e3f6449124af5f09b254092aa6c165459515f704e7cd9cfa36d841071b0fb78afb95fe09cf9b39f3f088df175fe706ede7ad9d0bc701f8fe0e089224974be1364aa37625e24e357afd3598922490ab918612f124bffeeaf5b22e0d862e02c9592b95e7b57ebfc6b256495c97ebe1024aa8e965459517082491f847872b256494e97abcf413a17f303582742bf5ff912564ac9124a64bb570be1364a81255f3912a0950c0b82491f8476d3ac95925aa602d9d0a09d0bdc49592b24492192bd21529 else 0x96c95024ab2c3092b2564892b44ba572ae17c2040106c1c7d3a2ce6d33bfbc123817fce6d92ab4d5e67e5e43fe3592b45e7c09d0d47209d0cfd81e1d3f588245c790487a1f2b25b3a1168ae579f36743027437ce813a19fb03b61db22e209171eed9d08432d9d0c09d0d9ac96ce845a2b8572bcf810041b070136ee6738dfa701228946af1b0f0e5e33e090e9fc824203de570bf593645c8122e5f39048c23c783b3a6c87ad0487adeeb95b22e409172cd68ae17eb2040106c1c04c1a359cc10041cce413a55c95a50106c1c9041b0f0d6413a1bddf4b6676e7209da609111c0e965f9fbfbb67402e3f35c2b95fac810041b070130713a904eb1c3bb0f990cbc68010041b072b209db98413b79cd79c82758e16c8b939af7cb60e7bc82454f0b9187dfeb048b962d3e6f0c60090e6ae7f209d6385b31ca6a821385c04cd8d3e16cc9041c21bdf2fb61e6de1b785fa6ffde09da6092dc2b2f5c3e73cfab6488106c1c8677f03978d18262e1f2d9d5f9bc68010041b070131569ef8b4d44f96c8b966093404010735ef9f38c10701224396be5cc32092a73ed84ef04c7048b914f5041b08db3858b1b204c929e8d83853fbe5d641272572084bc8fd737ede6098e0836131a8c2084e104c9040aff7c9cb5f36db27b6c86afdb06c98e304e6657fff8df5392d9d3443537e36c1c6cc59bf6f0f973d736c86d2098f34d84ef049702) else (if i < 106 then 0x60ad2a4354aeafac125ee020e6fcdb383cb96df9515de098ad98af8b9cdf0496ae6a098ee759049c2e6ce5b904e08b9d2e0264be4c3a5a5086a15f4041b072360d93d5a24325720836161acdedd826482726b7dc12556b78f33e9bebf7fb97bef21ddbec6d9c48bb71bcb2df5c6d9c44bbff25d209d085da5eaf3e6ce8604e86fb7c09d0cfd81db80d9171048b8f72e904e842ed2fd6ce8604e86ccba4bb4bd5e7c08020d8385b504bdf7e8dbceeddf8df77f25d25eafd38d9144048a27dbe78d876e03643a78243a7f72fd6c8b90245cb32e92f57eb2040106c1cbf3e5e340d90ea0090ea1f6ede0083b6f9b2102b04840afb97ab643d70243d7665d2f1ce040106c1cedbb904eb2df6fabf07041b0729be9ded90f5d98200839aefcb997025cfe4121eb8bda820d817bef21ac97e820f2b9041b0a6fa6ff7041c6ce878e00274ab9fcdf6cc52eaa5ed4106c1f00bdf04e877e2325fd01092e9041b0f1bb9049edadf3f51b674362e07be7a3837f7b6758e65fa602fd6408020d83809836e71701b3ac8bf5b25b9bc73810041b071f85e2e04e96ceb1cde34008020d838098b1c1048b965c2c6090e6ae49834041cedc29bf6c13a1b1e904e9cd1c4bfbc122b2d92dced820d8396e38ba413acb378d002008360e3662db8e35fd209d65a74df6c96e6f1a0040106c1c7e165d7be2d38f3eb6c8b96608020e6b04e271c8f3982 else 0xe65c9973ee54df048b918d5041b09bf6dc31bdf2eb2642083c8fd737ed8265820d8471efdb327df269c99c76dfa8c1304c1ae661a08020e5b9d209d80098c60d4107013b1adc712fe3306da5c7e16098ad98b1ca04c773ee5c824f5b304baa9835322a08361a6bac1383efa82710323fcc975a410737c820e3e904980262be2d65b25a5fa64d410eb2d9382fe98df43e3fae6fdb6cc12e9305041b090493174c982995fde6fb66297550426dcdf7d2f8783771c0bdc2794f9dfab95e7f7eb1ddccebe5b24d9f5ebe74736f824fbfff7738bb5695f37f4742f8274f0274f796ce25efff3dccb4cc4cd5b3a1813a1b330532532d33d79f02008360e470b77295f47e2064be18192992bf4e364510122891cc043b7378e70243a2b643a2b643a78243a7f79337c106c0cc5b22e409172ce55fee196bf5902008360e2d3df7f6613bf3ddcc2f56ce86cf78219b6488106c1c04c15636cc5a3f0bfe6d8265820d84b60e564109be23a9b0c96c6fb7f5eb36e7f9efbff7238dafaf9f7f2d83937c4757dcd9df7f9de0982d982afa820d8473b5f56cc657d1b072d7423a2d98cd838fc2c131675993e092d042395bba52d848260abd562d878e9cdf794d9c209bb7ebd33677752febbfd3aafc1412dbf075bff6ebdeec756ccaf7b6fa1b32b1768bb7dec6f04bfdf077baad3f3b7eff77effb977f99a69a89b29babcf810041b0723a9))) else (if i < 111 then (if i < 109 then (if i < 108 then 0x6bab7f7f5bfbdb2396097b37c130af76846cfd2b9c9a9e6cfb86a26cafd6408020d839abaa09310b4137b66fc5593bf5daed59c39779f95666ca6eafd3808020d8397e7378d002008360e025db256d98759eb6f0ad2ce65da9ffaefc2d9d0ce0260b22cb60e7bce17013169253ac13bdefeff58274367bdcb71dec609d658dcb32e3662d99be09d659b809c2c4bcc77d737cd9f7c5904eb173f9f7e77fbe112b3235042391ac121c525b319c04c5d32d98c08397e3b4d9c61c2c5647df17b494df794f5361796826ebdb22c90495f57e0a096de44336b12f33c76413aa797ea00488fe0d9df04e69a4d65e7bfe9ced75df99be80430e77fabce8105a7bcd4bb4d2be77df9edade68ecdf6cca041b0727a782df2fd5c09857ed7841308127137fad5b0bde2b7d5f9a5ef188d9fa57d7399be9c2bf4e02008360e6af0024c6c988897bf0fa71673733973ef2cf5312808189fa6afd4a09a0d2fd1c59f1e6f1e77e3f7bd05e26ff95d439539a873d0ae733953957e9c040106c1cbf1bdf1e6b76caea66f1a0040106c1c7b824932f3c7a0bb6ddb2baae5f8de1c295da085c26c1cf5c99f4f5c743c827072b9399904e3053ad9dfa09bdb37befa6a27d7eb04e3de4cb5b3a1b3ea092804010701306d98747e171c4d2e673d5cf5f58e6024c1c7ebeb33a7ce3041c04e1625ed92d301cb8324455cc336c1244e7d899ea098209d0c5 else 0x3d4106c0946d9a147e1796565cd32098c53d5b072f9b34049694c94fef8b2092d301043d5a79b79db7ea3eb9c8260820d84706fae286fff9d37db21db8131a70c8263020447be1e4e63137ffc1d19ebbf5f4ed6f6ceb1c3ddb226e695591ae0f07f7faf937934af8bbfac13bdcd0fee09d64d9c64dff9367d91dee391d1bff9a56bddaf2d9da987aad347f26bad930be2366c1cd60931c71d834b4b60e367428262e8f14ffafaf4f3df646f6ce6fb6432d8397e4e5ab23b086a360e7996475b60e02481b3323cdaedd973f92c937d21aafc6ce5fc1879bdb329a9ab4eaca16494d4562d839d16ceb646da77b60e6f2ed8d382742360e7ae77fdb39bfd4d84df4131efc6f0d95b072dae5df20998e4cdf11d4d8366f9e8ea7085d3cfb8262ae5727d72c8d813068ea6ddf04e98def1a22c75026b2eae695591aae2b2092134b7820e020e6b0498d937512f7e1fde6db92e639b7ddc6ce8597273f5820e2e3f4cdb04dec8dd717b6fd47dc1071eed99809999827076ce0f1b2646e0839eb9359379312c083f102c7fbc821666fdb04de5d695c5c1070aefc32f2071b3a41b33013330cdf327490cb91af70138c826f6cdefbe36417404c173ee2c826b6cd6b4b975534aac8d5735041b08e502601756646cb9b360e2e7f4c826f646eb9b820e3dc13323ae0986b4b3920982084b2370424137b66f5a58baa1a55041b0730c826f6) else (if i < 110 then 0xcdeb4d25d69646eb9bb60e191e0999e64137b66f5a6934b4820d839d3931d9646cd838f87bcbb6b2e698de02619a5bdc359934b7bdc124809bdf7d6412425b542ea58d41099049596d42c692092b0ba16347c1f5564df794ae134904d624ad12e93496455c2083611b204c012a1a546468b8a020627e9993892e96455c2083ddb32636f37df80974ae1904241378950d24106c30cdf79a826f12aad2a692c8ab85b0eb2695191a4995ef76cc9ccafa4bcbe3612695fbcae2809bc4aa5d54d2aae1043a72e6f9756041f8dce98ed7e0986b85f3e3bd7c85c212b16cc61af88ea2ea8b84107bb66d7da9ef65fee4c09209efbb4596196ccfdd67b8ff76c8b90245cb36ce2e24a797eb2040106c1ced672d9ccc106c1c9c8fcb64fca7a1914f21dc01c8d46f6c1c99352824a79049e332e09ace5b3800770073ccb60e4f7ce5c996ce00ccbda6b4cb667ebcace4106c99e6d9d0408360e024f37ce608360e0270cace37241389020d8392d9c031e6d8367060ddcd9c2241073d73bdb22ce09cdc10d315c09d29a6410d07f396ccfd7bc13a1bfee09d641d2070ac75cf50496360e6396c1c5033bfcfbb9209cdf32768d92c904cacedcebdee02710f32e7ae413a53421aceff5eb7e4acceb4f5810735cf50bc7041cc72e4b89ef6c9fbcabcd67dc122e2e6b90487ac72de6d999d73212b8eb3bc12398e6b972d61739d69ec170975 else 0xb32bae5989d6e36722f32e55b321f22b209c481071e6ba33deb96ccf04c06654f208241ee42d2dfe092396c9b824d25997bc826208acca09913164087afb95ecb6645c22b4413df7583fe677efdf9bf5902008360e118eb904e4d9bc73810041b070dc4127d3bdb0721aeb0e92e5860e913c31839fcef216a082d3df2c81a7904c486baf4e373f95a58107ef0f36e7378d002008360e3f2704960271004e336ff90434d7cc824bb1820e02719d72e69973cc820e027486b30d7e896ccaf3eb9ea09d14084ce4d6c60a4133fae3d60933efadc65fc87a7996c8b8b92e7ae75e39d7630d3d5b0708f71d8c44f56c1c65fc13a1ec6374b6493f9226cd93f9df8fdc13a8dc8c56f7e9ab3a6bacc4a3f2504e22b4b4870e3961aff2cbead5907e4ba7791fe44d81004e0c44ff92ee9bde7ef2a794f7fe75a7b682044fd6dbf753f2cd67229ef7cab590ace922705c2add665d1fa25f93ffe4d65f53e45b904e8a6ce0cfc7306b2e6b4bf5f732f4f1b095c6bbdb7ddbcddc0f7df67482734ccb64bb4bf5fac810041b070127cd93eb7282504e6f1a0040106c1cce5b2224d9d38e7bcb900c122251b70e1c73f95c5faab286550b6a0200999a65c417be5f60737dff3cefeb7e4ba6dbf46020d838b275c8274ce6f1a0040106c1c04e6857fe92f1049f519cdb6c8b9076a041c04c6cb6f2e7dbc9048b92caa08361a656567165ef9759)) else (if i < 113 then (if i < 112 then 0x2d9041e4736c3a460836193395c57aefdfe64e143a40e18acb9eb9d209cde636f6c39b7adf92dfebaf4ce904e69e74fad654edbdcc1258fda80832fc9caff2ee80839f6c241301b30197d490d5becd92f2a0836063a5b7e9904c4041c9049fbcaa4125890c02f28087ae570b2f4485104ac9041b03012bfeccf73668f396c9bbc9521f74c17c039e8cd64e61d22592b25e39c08020d83939bc00602008360e672d91a06cec873de5c904875073b339f1b7048736f1bc2ed2d9ce5b06c8c9020d83809d0482f04e1efd0159041cf5c82196de7a6f0bb7aefeffeb048e707485c6cee0f79f2e4824616776f2cae743c688bba16d7041cf5ca095925b208773756cea97ceb80d5ebe132f4ecc167504c4fe4133c106c2b2084b61deb3af3041cb33adc65e809dbed98c098ddfd7290dde4100d413132aeba5eacbd3ccdf2eac1dc01cb321dd00e32f4f5cb2fbbcd9965e7571998acde68b3566b60e4dd65e933d43b4dd3317c2ffccdfead92e041b004e1cd9c38132a410fe1a2bf5360e6b25104c8d657b0c2e9a2df5c537bf42027194121ab617019a4827bee4f50aba783f9cf52af6957ab7c957981d20721c9578f7f7b2fc05b0735c9578655e424272d83809cd013a1e5b0724abe8b2ae45965636055f53957c97dc3a42e027417ae4ab865d2ae28ad93ecc8aadbce7aef0ee00e12ec929e09c43c657f96cc065f5157aacfb else 0xe1041b08cc32f8255e0dfc2e5996cc465e45bdb072b3865b3134b890a02492597c0c6085b965f20106c1c50a3fa0127d8ff9b2083616677b60e566c821bc138ea9b77eb3ac00bec8afd2d87cc8260242855d13cb6170fb22827bee666855d3292ed35282d9255ed4169c282e8cc282997ee20be115f355d7d4abea7416f48697349ceb64fbd73af027562cbef96c9f42d79d3928293826376dbd66fbf826020b4957ab30433041cd7209d3282c7041c4173b647ecc9572edee32ff865c049f5377398264a0b7957c94107013a0991f92ae32ae0270f7e80049f364f9e53504c4f56f3bca0ae098055d1054042dca0b4c8262322821a4cf5e70d93679248262a0aac8e9042641311915b27b9495cde910827b2f42052ae882a332ff20980d98055e941694f6a0ecf904c472cc82623662157bdc65e9e4d84abde092f049f5b92ae5a1d3899416941513d4b7726813d97a10aa0a9282c770138363b95e6bacbc8887a3675d8262dd34165f356544166fae19a0b7a0b36e9c2827919441534ff20988d988f3fb320990e5d21965e8a670964ca0a8d8364b613dec14db048879794c3e505afcfbfac122ea09cd481b391822af14abc54f6282719b9865ca09efb9414226855d0b6a4210495826020b4b23a591a5c7462209efb96942ae84a5191a5c6a16bec276855d07e85dd191a2829e8acdc026f216c94cf97eb16c8b8b60e61f) else (if i < 114 then 0x2158fe71fbfd87b215d4d65f47e15cf9b39f542ba9af6215282582b3add9c736c1277cb648fcfe43d140e054a0540be1364a82a55189eed91706c3162940a8179e85742e3502a04895f081254152af18a79e8274285742f950243a43d140912be1364a81254152aec8552b674282742f721d21e8442a05b254092a0a0106c1c04d2d9a76219bcaaddbc18879a367300ae61189eed90e9cd862c53f4d85450f1912bcf813a182ba1bc629fac4122e215171f2a94895e7cd9d0c09d0c15d0ddb1443ad9171048b8f754a44244ad9d0c09d0c14020d83809b5b36e05537b10f8b7b136fb90e910b645c8122e414020d838f87fcdfbe083612084bcc35bcc1b071f2316225f16f824870bc8c28041b07153efc22b2f30041ceb2fd1cd83815236c3d73ade600838f914c4cbe2826385008397e5f830270a041b073ccbf62b60e4b92e05729ce5e60099e14392e4b808361f62a42b7b66390f40a0106c25b385360e111f85f0de7f2f2a0a010f56364137be2aa521d041b0227f0db97ec77e3843b20986a9a3cddc7b60cac67bcb67430574374d9dd6c955bbad9cbb6ecdbb6717bbef7eeb64f7b96496cb67430274305008360e1314b5999d9b32c9f2fd38d9144048a2054513b6cdb21d3c121d3fb964b645c8122e414020d839e3673b428041b0725c9b2e598dbdfeed93db7adb3baeef76c8a202451028041b073ede46f82b0f5 else 0x820d84821eae048261be87e0fadb07de5dfbf0971f2b2de4d9ea15d0c0989fdf0a1cb737c2bac8132ef820d838b87d7367a820e021fc39bbac106c25c9042382d93db7675be2050d8396ecdf6c881ebbef8367cdce1597c6d6d987675b6756e2e24df2e5b609cf412556eeed04e5db37409c5c9e6edb049ed9507db92e7c28041b0709aa5b9b3b70f5eed9144048a205008360e142f79dbb4106c1c6cc77e3a4a7befc19b9049edbbfb6edbd614020d8396b3f3ab4450b7b4450a14020d839767ab64adf846bd614020d838d9c2c9ef7e23eb97d0fc1f5cb8f95967e6f8274302624850e4b60e5b8d1027590265820d8381ced8af04cbc214020d83809d02d9d03ef20994d8392e0562851eb9be093604cb04238b7edcb808566d85743366213d5041c96ccb6c1cb7215d64d9964f58106c1c0492026293def8ad87ae6fdbb77db305f1028043acbe5b8d927db37e64106cc372d67efb673b04ccdbd75cb617eeb67316cea3ebb5f0b5982f8e14df6ce3f8de43fd97d44a36c1326cdfb3641257d6e8565054aadfafd7841242d93ef7b215c5d41e5cb7f0dadd5d2e7db3a7adf3ee14020d83869d3ac854f8124214020d838097cb75375c04e83c72091276c1c04edb30fdf7e5c69b3ee09172f7bf85b3a181311c04c15f3b43a809d02d9d0209d0fef3670b60e02628214af9be09cdee82753fadb3a4c2b0413a19b3102873a)))) else (if i < 123 then (if i < 119 then (if i < 117 then (if i < 116 then 0xced0ac60a1c6c9602728cedc827593665b60e173e09240ac1317df16413ac5c6c3f9b2f37b77ee854f42ba1828042dcdf0aeb27012484ba1def8b6ebb4c5f6c36fbf5b215210493655f3fe1bcfcdb4125615ccedfed9d33d42b5826cf387fbe09d2f6ee82757f7fff50501246143937fecc026102605dfc13082b00130fcfed9da814020d839d375377685600261dd04eb20a0106c1cc5c62852728d9c7c132efddf33641328106c1c317edcedda0987b4106c1c96c1c2e7db3142b7826f6cdfef19df582612828d8396e6f826485008360e4b8098f377cb80987eb9049a138850d838147ae6d826785484124c0982080b3215c6c131a41071c04296f36fd60910c5f58135b66c306e1d50a010725b30c106c1c9306814381de15bc137bef90490b6610500838d87d9d9e42a73215adb359877306a14020d84689b300c1b05008360e7596cc0306cd839e642b25b315b070b5a3f0f93068e49834705bf0c856f0a1cbb1b60ac330ec60e80a1cc72e498350adefbeb2d92126aa1402124d50287c1f566e6cbe4b64f4135bec25130d3050a0106c23740980f8660d028041b072dcbe1987430680838157edc697ca30d727de5f28c34c15c312862fb6737273f0cdf6ce7a09bdf08c142872d7164c3a18349bb2f9260d1c313deed993fcddc6d93f30d8e2826f7c2252860a0838d9b5f6b96b2b7db2460985e38dadb39debdad9c else 0x741331f02eb671febae390e364e36ddd7d7c727bdee5dce6364eec827503c876b6497dc13336e3f3b6cbf10d5cdd5d06c9d824edb3176d97e20d9cd23a4655b574db276093b6cc504c5279bf773049c364e1b267b33fe758273eebdf575192f66ff549a816cc404c4dd38a941279810cbf060a1b07302afe6f8562b67030a010eb2d9c55c507bf2c7c9ddd521d6cc366ed8b11214020e337f8bad38428041b0719bf66f43f1fc5d7f5cdf7e1acdd9f81820d81abe6255f90b37a1f8a6e9c22104c36cc3505087a215dc84894130d534356885a3df70623135a8a0b3e4b5d302add882756cdcc951b36f996ccfbe153e6ce5f67685008360e366fce5b2224d9ddae02637bcb64555b0701090488936776b6776b60e36742658996ccfbe09d321580d9cbff1fb050e106f4c24b60e7996c1cb72d9c61b2284d9ccc106c1c04e1e41fb6743fbcb64fdb3bb5b072dcb6433a05008360e0264051eb9b6d9dda09cdc10997010acf56c915b6ce5fb759115041ceb3adb2284d838d92c6ce173adc223de54d87ae5b33db39785008100db96c8a1020e367b64ddc5fbd3004c2d987bcb27ccb9365c49d2c14dd812d96cc26cde867d72d9c01b3a6805706d64a9f516f2f564a8d986d9c42410dd785fac951b30511adf2b7072ed6cc2cc8aa759f2d839eb9fdc04084ddfee12b8592a3660cc39736d675b96e5cf7acb92086ec2180b660) else (if i < 118 then 0x32546cdfe7d72d9d34fc4e5f8f38d98293ff58bd1b321c6c9edfead981ac13866b6ceae7e396eeedb2c951b250d9d06bff049d59dbee09c31b3a0f5929af75c186826e6cdc6a2d9b93758c067adb222d76c8272fb214360e7d85c73d4133c2b03562413b76fd964a844785008759d6158bac28043bceb0411f46cc0794ed9d6152c6ce0c145990a31edaeb7e3e09cd2ed75bf2b04febb6badfbbcad7acebbb65cef8e6eb92e2ffc8fdcf2a2569b88182826e6cdca9a26f56473cc8567dd0ac0b37c2872dc85719be143845a57d013007ec15c182a7c093ef5c854b2cb664493f5f189fe7a8567856036602a7559041b0aed04e697413f5824590cd7aceb6cc554e4360e7bcb92d92c0405fde53face9e1a7ae76b644582b3c130153417a050d848bf0e0a245e8447e3954c65192cd6c9bbc96dc857190a01240158009b9e4920988a994eec507209b9b372a689ba655fb641316dd947ed5f5028701278d93c904e9b47ef7251fbc287013020e0274ddf1fd409928fc1041c0a9f024fb6c8264850e0270404c2043201fc8262854ac2b01b3011fa428d609cf76f7bfb43bf096b4db209c151f2d0a31c82459faff209d36158ad98baf1cb9fc3f0ae990ac46cc947ef0a0714dfbcfe42a7c28ff209c182a5916a098a15ccc1300106c371c164137366e66d54d17f40ea6c9ca5bcb66285600bed47ed0a0107089f0a9f3ca7396c else 0xc917de143815c19e5c08024f2b2d9d362fbdc227eb2d9d362fbd1fbdc1c42baeeed642a4e2fbc28041c227de5f9c8be0850e02009f4bdf5cb662824ac1301f0d1fa428d7b7bed966ff0c824e01311f2428731cb8f2064b031988a3f72a68c960364d9c227e5f29c2268f24685b0b77f644e3d78db3833673cbad913edb65b3c125dbb004e209b940909422283f466e9b007c8645f6a3f68500826fe51f9ee3c92b22fbc28041533d79779fe5f285f7a6fdf905d7e53dfec2ca3f78508f9123fe51f82085d947ef042ddfd989291f3d5f0013376ebe79d98bbe643bb184d2d9b10aaa68b3a0a507283f4bd6badb3a0c125176df564b43673cb772f5b3b19b3f6dbf5bf30331e81aeeb04949174221684a35b301ec09ed929dd1262a09802e8e3acd25b39482633e55ebd6c9e02605bd668d7798eb64e35996917422a8d9b0131f7994914916dd1c413db2796af7799f404c4d669b8fbd6baccf779a4b66e64928a975a16c9e6b27904e7e394f444c5ede69a5b363ecdd897c0c6fd39e7162c2a289831ad994173ef585e8efb5f0b085487f0be8e0be81f7fed643685613e160cb7ac2b846f0be277488f7c96c9e854f42f09b3785eb7c16c94854a42f0b46649542a46d982f82f2304c0ef9bf4179cf2cb7f87dfff385e42f300bdfdb37842a7debeb6f491ebe80acaefa5b30649aa12b40be7be6a178ff6430c850f93eb739b7)) else (if i < 121 then (if i < 120 then 0x9bf47920e1f2d9d653e778574dbe8d2462d98247d02f474c8697c1c2172279e69229c3e6bebc2e5bc2fd7fab1615a8135365813382b3bae1049e854f74f904e84c3de70dd7c90a9ef4c8bf3effae97c5defcfbfe41023fee643a826b0ab05e7770bb65968cde9c215d3614549af04e34d9c682e541584172aebdc2ec0935cc2f1413785f20ef9f4cde90adcd9340bde152bee4aa0921eba42f705cd42f302b785e2826f049ddccb6159b8b3bd5e5815c8bc67813a05fac42a2e2f604c20ac2959f93ae8cf0560939ea771b664bcf413a142ba149d5f1c2ed87c284e209d0ad9c9b78573f6ce7e0913bc6bd778274d05dc13282a7d39ebb7bc2b9f82443c2a276b3f0437914824f42a7a15d0bff3a42a2cfbc8a4127b5e74dfb6fc1f61dc247a452f67b3661056105e17a9f11e914b64842ec15366c9b3c91cc6f3d0ae855ed1b246f8e1760bb79922bc8ff257df00954286c1c22aa47d6ebf3ad24c3ebc2d93e7d0f94d93e0a9f059df0be4854f895a5db77f48276a5bd2093e7ca0a9f61ecf82f8b82742d42f342ecd9c202e7ddfd617320bed3ff0e97c922b45db76f482604f9d2143e57fc85f0504e0e17c1efdbd609226ce355c3d5e6e1710f257f0667d72083809b9b30c136b66d7dae05ea959fa73c2c6c1c7b3661026105e146775bce9b3a0813a08131490567ea542c731cacfc8af257d39e14020e2cd2292554e2f8 else 0x4092a0a95784dcacee9ca93150ae7c09cf9f842cd4e24c2f3d04e850ae85d3e56691491e92aa728a55f09b254092a0a9505815ac135b66b7d7bb3de56692aa968f3e6ce8604e860ae860b02b7826f7de9c5e46f234e7930e03befac2f00da42fa6aebf3deb76deff19f59a4aa091447ca7d0d99414367170ae2e17c5c9df52a1723f6d01156796051eda323ecd9c914bf8349dce0768275913de158209824efa9527dc3992efe0985b413ac82f04106ce2e15c5ca24a24a3a271263c2c0a0106c1c6af4b7a6bd97f64bf5458e2f504c40ac4c527a260717c3049e4b674cbf060a1b072428041c7c9b45c72ba471effc82106dc7c3d07471ac820e361ebd238be2c82009cd02f25cdd98d2895f830abd6ddf7c3f16da47104c37c3ac8245641314138185008392e4b99c82434e850e5f97205630a0106c1cf5c85f2d64aca5b820d83e6227df90b25ec959f846814388263b2579048b5050d839fce3e428042d8e5913efc442cd028710ac304c364ac2b6a8571404e10172c6c150cb661b660c85cf5c15b05008360e68931c42b05f0456cc9d3d617c51e60e3e4b2b4c529a130e217e09b9b373ee65d26def2d99fac95b824e42a7d8737d408360e751cbe72e05751cb8d9beb20839eb90a889057450213208567bf578a4eb1241301b397e1041ceb3eed91426c1c049605f359972708262b8d87ae5b33c2f01b397820583376) else (if i < 122 then 0x5b38c3645081073bcb643a6b8e201e9303944b55f2c130c2e47dacf48e217ef90d56ac938b96e5cd2394acb9a47104c54d225a02e58092c6cdd82cf4011c42fc1309b309f08a5518fae5b38005e23674d33ccb88d42e78d54f5c4fb2fa41311f83859d744c0e51c25dd034710bf04c26cc2456ed02c710bf04c26cc27c24e35ea396971b0f50e90b96b66d6c9eb64ede78140201781d74171ca3e2f797e54e68363960b93e96cc26aa3661b980edece6d04e83df75f0337e816cc8dfa5fde76d9d0609d06093ad6482d913e6ac10be784ba17c0497a68c88e217e15b8137366e7dc2ab3ba802be27b3904cff7048890272ff759ea70a9758e6dbb24ad8121d3813a0c106c1c0bc4235b73ac1228408360e367ad904e87049f020173c04c26cc0cc2f1010ce413a6813ac9c0be192e79fe42f14133d93d4b3d408565b3241335ccf7854593585c51cce7ac85f0664f216784e024b01385fbc85f1971ab7485f06041cfe42fa6d93c8042bd77bf48bf02964e78e02613ca50fbbf970b3a68b61c42b7026e6cdcfb993a006aca87bc85cafa93485cfb0f522ae1638487c8273124315cba39764e5c485d43404c090be9896c1cebde42e7017c482bae9b070a665b387f796c9f2b29217d15d845642b0090e00486ac615159041cd72158ae15cc8562b801e093e9243201070baa02603ca6a09881789d917ae42f998560115a410ff else 0x78572679e565b242153d9042e8e552f40ac07927ac2b1274181c42fc2b7026e6cdcced00281d5fa7b2a1904c50a95826036600ae923ee1475904e9b6cc515c7f7048c55b904e9b04c52431593946f1cd62bcb82e5abea024fb7c827060ae980b93eb0ae7a17c7813342f7854f99442f7faa573904c50ae66d98047e9eb209c1db315b00ae4576413838aca5b39105e0364d8100b9ec8574c360cef85cd9e53a278710bf0adc09b9b373ee44ac9d10f40ed515ed98a092b04c024368aed041ca08f5cb662824ac2a56172b6cc07c315d2160512d99ad5964871d9049c4824e2ec824e1f29c0ae0d21de17360a9b364d9c4bfc8274cdd904e997ca737fae413a65b090bdc15366c9b3c91bd6c3d73ade76d9d0609d06172864f2c1399921ac106c1aae09c19b38305e539f4868143885f856e04dcfb9aa848500196c95be1921b4576821e7dfabf4a824933df775be4f7b6fd5bad9dfb7a47281584f86d5424282baefe104eb0c3ddf2c138a0ae24921331595b9a4710ac67c86ab4ebbf5bba2847280984d542429b6bbdb3aa813c2f831218937f5b67001595b9a472817ef84a8490cd6adb2f942b8208397f5b64d1b3a67adb0ea054b4125af9d4afd0a4710bf0ac07c06aa4b64c890de083e14b674c824c890cb96ce9964f1d2f40a9abc8f42d1c42fc2b6366c7d8c92c9d1434652887a37d2f49f579deb0b9a3568d617d29a))) else (if i < 127 then (if i < 125 then (if i < 124 then 0xc1268fef3b04944ebc2fc4304ac5ef96fa6b6ce40df80d98c0988c9bdf7920b64d8126ddf5bcd76f57b8273e0492bd82ec4da16020d838d5e28b2b47c26c95024a82e549c7d022c1d9c489a30adbe479bffbe43d9b3082f09a0d4d08842b5365813382b39a33b90bca97e3ea1fb4ddf054f4959fddbe083617db256b3f850b3f59ad02da8b3542b401605008360e056904d2fa74229f0d1e46f2c0b3a37794f704e7f504ead5b5166b401605008360e056d7dbe1a437d775faedb3a6013913e2b46385008360e5d87fac13a09f833470a6802c0a0106c1c7e16f874c4c824449a00b02871a3142f165a071b08c5b476985008381676c74f97e0c166bead1bc2b9105e3b4016020d838d1c9567efc228d25a00b028041c68c50bc504c5ce5c0ac9fb213ac2c0a0106c1a3142f1567ef97214021eb968ed36895820d8346191fef934693e7afac2b7be28500839d3212fc19b07174b4735b4ee76bf066c1cef196708ff04cbbb3d4287175e09ce1b394e73e7abcc02871a3a06fcbf47020e3463dd970106c3e772d1bc137b47433663b4014020d84b40e4b40e2cfc2b9c0272979fcb44ac125614021eac84b66f7c56802c041b0eb2d0058083f0390b175e15c6de6ee3dbc6626f8571ff7b77c136db048b95d6ce4d5bf3a5a325b3a15b25417b1a00a0106c1c2aa809b5a36ed9bed93e0bc36802c0a0106c1c7935ccdaf979802 else 0x65ff208346f04c9c737c2b9eef24579ecb8d93d0bc20a0106c1c04c168c1682b37f7bcf5a00b02872dcb4016360e5d2557e2cd12c0bcb68c10bc19bf8da071b0968df771df68c30a010702cecfe75b64ae6f970b64aed8245c9a35824a9a00b0106c1c2fa815b5a36ed9d7d4127cd005814020d838f26ce5a399b401639ae7d7215ccc2c0a1a31db3bf497f7df4c94e608340160500838d1821782098321439fcb46fbe153b0b028041b0b719668c30b01071f8b024b1a3042f0491f7c59bf8c2804232417bda37b4484106c299c8cee30bcac6d92bd2d93d0ad6172a6cd814020e346d96cc36c1c8cf62cfc85cec1254d98608360e6d8d069d7a42871e4c4efc6782b998273304ded9bf39c76da39fb661050e3460cb664820e4b808361f68e65a3a15a068d615ac135b44a9a00a0106c1a36dad24cb46f0ac004c06802871e4c09216898ce3f7681cbb3c8260344f9a0041b071e4ddc9541385bf0f968eb270a3f26fc2b7826f7df59689082485a27a140212d13468e22084c824d1f07d5969bef290ae3ed192d12268d609adb35bec6802c041b08ce3460026036603e1b4008360e6bdb2163612d13926fda345b904c06cc06802c041e43ee48d0c6a3f0796cc56802cdb2d1bdf0c2c72ecb47337e261638177f7968c304c87ca71a399826f28bc2b6bed7356498a824a1b37826fe642f01b3009bf0b9b364dbd78db36a87) else (if i < 126 then 0xdf25b331f09c68d695f4cfa43dabf5432857a8562788bb2b65f0c1279596896df68e66fc182872dcb9045cdb2143890fce5a399df71a3b865c6c25a31428041c7c9b64d2f3d7c3b24435968028702f8ae72d038d8592297c7fe428041a38abcf02cb0448d42b0df0daaddda382bce2b2d005814020e67fc85814020d805f1579e56428041f91c820d8762dfc85f0368c5688b902703041b068e392e4b9208357b5687e3fd8d4b4016360fc52c2259a1586d56adbdb2e027146ce10d12c6c1a27961a2e90ac37c36ab2568a1b7e15c5013843cc1a24ef7b0588f42b05f0533459dbd615c21e60e3e4b354b068975a3c2b7026e7dcd48157d5172d1ccda3001301b3978596e413142c9f32d18809881608ed701a9629d7cb47856e04dcfb920816aef5968e66158009cbd39571a2796e412284d838b76ecb474c0245093966c1c04f7e1815c3c13a1db0eb590ac5725c9689e36604b8134a51d8aa27168f0adc09b9f731680d4167d72d98a092b0a958260366005f2f68c2d72d98af2a049c6d90a9c05c509c0bd1ef2099e1719e71a2210098817b42a6ce05caba5958b727d7c362d3d72098a17d36d1c41c0b9f3e58561cd927972c93a8561c116c9a639b69ccb0aea66ce0ec5a0271406de08360e41d6c9a05cf9b071a258092d6c96e72d98ac5d58ec8249db3118b40a1c9725b383820e344f01383062214b15a512d1e15b8 else 0x1373ee59acdea68d6d12ab1384aad1e15b1f62556aa0151a366bc7d6fb44d3bfad8b47c979dbe53175da8bdb7dfc1252d1855d6d9999b6758bf09d6d1cbda30c1301b37024a5f22c922b47832cdb7ac77e9048823f2a7c1c617d4fe5b244fed192098cd938cffb2f86d9cf9f84887fbff75f8b3f60eb2457e7af246c9b5d04f794d92468f8dbecb3757c6689f3e0ddf7a5885e36b7e4ad110b6ccc6cca7e122685e3365df47e2147ec16ce7f7ac77e97e54f2fcfabf7abfbf35dd69a413a91f953cbc4e821404d9aac4915e52093c66ee1786d98dac915e52d1cbda274098cf95d79fd39e216792337ed9387e12f297c80bc3049c05eef458e19bd68f82d9290a94a1f0bc1643d82f9e8573d6ce7a87c70bc70ac70b3ba57f368e7bcf059f846a3a879532cb6581339a3392bf6a5d0f2a7c16c9485e121e55f8548413290fc1f96c9085f0768e0f78b21e420970a95a1e57d113e3a9143e38559a3392bea1a32d44e22685814020d83843a562492fa6c4bcf6b4791bcb351d43cf51c824b04fed0f6ce3e87e457d1d44e504d0b028041b0708055cbedef169aef85c982fa690fbda378272243808360e6d81e09d048702c0a0106c1c7e161521f8ecb47699c6a1c041b043e2b46285e2c8212d1da6d87c8a50fbda37856f04de083617e12b60e4b921590e02738943cac10f52f90bde09bdb37be2858d85b90bc36cc40b1f81b)) else (if i < 129 then (if i < 128 then 0x472950f8572579bb8f6ef0d33f37c2b6a1f9a757e0a15b50fc15a25887d6d1adb25416020d83833404da87dbbaea5b27c1605008360e12cbc9b637472f30fe50fd54085f9710fbc1327e1f2d1bd0fbd0f21041b0870d190e21f05a3042f065a25608485ef68ded864ee7e7ed1d1dab02bb41399b44b17df7c2f6a1f82824ac80ffdb3a642b83346b0bd6152a43814386851a36dc793b9faf943808360e6987ed1d12870106c1c43f0b90436ceb0a9f050d838d93b5df8262fae50fbfceb6890820d1bc2f7b8087cf2303cb2d443eb68d615ac13585ca8106c0a1a74c4485cf9b072fa91671d313ad1d12d8381731b896313bda378260360e3c990f31db2173e6c1c7937bade8a4f04df287908248410f5259bef296ce3e15c7c2f94a1f2576ae943c890fac2f5856b04d6d9ad0e05814360d1ad0fafacdd43ef0ac004c04381439a642bb7828689ca59bb3bc2f782603660058f2196cede0b1a2572166f9b215bd0e38d933db2871c79b345d0fc8577e15b5b36bed710e0d7a8bcabf54fb17f54332cbd546a4ded2f82ec4d5aaf87fcb470643e2b4628212e4b8872d5a2d979ea1f8360289c5f1e4106c1c90a889361854280d1f0d96b7e09c510f27493825d5c8dd1f05254f585714798388719a7b4de0a259a87f0adc412fb869ce42e56d12b43cada3002f002a7c871a071a279757c94efae4109041c583eb90be66d1ccc2 else 0xb0013010e126f59688ac0562a1c734cb443c726a92098ae27dea3289d5f2c8eaa1e4684a21e58092c6cdd82d11ca1fc2b09f0926c5d347180be30d860bb5d286a06d099a3354cabbf904c50a9585cada25615800980173e683ab38824f82b7dbfe42ba6413142b8182657aa773904c50ae66d1ccc1301b302dc854565b315b06ce7c0991209c1da268b2a344d10f340df794fd5d82f08050fe8842b73ee62d06a8a050e5b96ce68871a06c1c7cb0ac366b125b0bb802910a1fdf0d8b42117cb0ae2887e0dbc8746b218bb17150bdc092d80e092b43cad0e021804a9143f907457d0a0a3ec65966a8ce507f4b25443eaf449e3943ea10d57a5c4254915a31c12c2129b93a462955b25209295ea212aea218a17c542f90339465a82021c0a0106c1c52a17a4134b6697d3825e50f8221837a74427ad19809a04278ce5043588014020d8388042f6826d6cdafb7d713ad1bc137884850e758000988871c7e072d186e21cc80c884a6f0f2dd68e0a21d0928ef0a1a35a1c6802870c2a33285ed68da21b74c88742346f68028041b0701276d93bf7910ded0360e056085e0b460851eb968de87ded1216801043ef68de17be5c04293522129f582741027067043585eb438d0020e346d43eddb3a5b39f3f0e681b071b276f26904e67221bc2f90820e203df7b61ea1f28794884a5a35856b04d620340140205cd1a35886bb7221d081) else (if i < 130 then 0x5800980d00500838f21e8487d795b2e85cac436cb46f10028d3287e8410e840aded0020e364cf7ca1e2e008366d707167fd57eb1f17f64fd8bfaa19965ead9880988178824faa531b38b3c85e0be0b412d1c182cd2915e6ee32ae29640221e8ca05ee04dcd9b816b8a5d9951540bdc09b9b373ee05d5498f5cb662824ac2e56212b04c0101a2682134db2d9c182e70203673443f289109c364dbd7217ca44394cc8262b44d0137629a47221e8da05ec6cd8fb193597a0a51a357a253ccb46a43ea10d4c96abad9237c753d1a3510cb46721f38433992040438d005008360e21f4b4690bd215a4134b6697d38a625a3050f822182c902021c0a0106c1c43ed68da15b4136b66d7db589d689e21e78213c1010e340e3472543f2564b92b60d0653f2d1291094b252910d62034016383d404da17b5a36b25b6cc884f043785808360e054ec1276d93b64b7fbcb474188484406c1c04c10ac10bc104294128794884a59294a1f5b2421c6802c0a1c0ada17b5a36a1f6b25b6cca1fa1043a11a00a1c0a9d824edb276f26f5ca1e2de2116f967bdf7c88741a1e42d038d87d4d2d1291094b252968d6203401402064d00143ed423ba865a3a1043a1192e8468de20050e024ede4da65a3a1192e8468010702a76093b793007b3fefbc2c6ef5e7951e82f47f921e99f62fea8665d7ab66202620562346221f12be59c5a30c2b0c130db3 else (if i < 131 then 0xd92e4e87e4ed1c9db06b7c4633cb25ed1b82f7056e04dcd9b9035a47c4c366e04ce0ace0bce43e73240808702c0a1c6bf89d04e6815251010e050e3252c4851a258172c0a9620753e74824ad0f2b101c6c3c4f82a87dcd1b82f7056e04dcfb98da82f57a21fbc85ea68d487d421a993d4c982021c6802c041b0700543e968d215a4134b6697d358a043ca44252c9ca5931a00b0107013685ed68da2cb27b6593e8364c722850f291094b272964c6802c041b073d545217296894884a59394b26080870106c0b1a346b43eb10d6c96bd3217d0821d08c98870100a99b64cde4321717004003df6b31e98f2d3d3de2be0decd7b17e90dda659f593f43ee68dc15b8137366e7ddeb90495854ad0f2b64c1010e344d04268c94d259310e339411a344b02e58092c943cad9302873b4d802c9f89d10fb9a37056e04dcfbbb4e80a33443ec68d815b1b363ec62d3d1419c856a0bd4d1a98c326324080d00581438c9e964b4886968d217a4bc4134b6698a10bc1630c98c90d00500839eaa290a94b44a58c32632408016020aaa05eb68d687d621ad92d72c601071c04129e83f647c89f4bf8d7b2bed7faa30016cc404c45321788d188c96232789949002d182178215820834b94500ac96c10d8d1b02f610346cd8c8ac8501357a246b209a82b533e31864c6481010e05814020e330b2eb25a42568d217a42b482696cd2fa6413058 else (0xc32632408014020e360c1e31e3be42fa6fd9df02f65bdbbd8bed7f1043d04ce64c6481010e0201eb8d9abd10dfcb66a04d4c80c6193192040438d005008360c6d2c9e91b50fa51285e90ad209a5f4d2325b30413058c326324080870280418dac435a1f5aa10bd615adf5b1fc1fd73ebff6ff0cf0df67bd9af60fd505ad7a856085e087287c1432c6c1f4447ae58a32033e31864c6481010e3401605008360cfdd8d764ae21743dda2e1770abb65deec45b7d17eb4f22fd59ecdfa23d99f673da7d83de9e9d6c45b35026a0bd438a1f5122930928a7556ac7187c0fc23d0beca7b57887b25ec9fb3fec87b1fc0 <<< 2200)))))))))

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
