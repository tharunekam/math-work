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

private def rotationCuts (g : SmallGraph) (order : Nat) : List (Nat × Nat) :=
  let cuts := List.range order
  let first := g.row 0
  let last := g.row (order-1)
  let backCuts := cuts.reverse.filter fun k => decide (0 < k ∧ k+1 < order) && last.testBit (k-1)
  let frontCuts := cuts.filter fun k => decide (2 ≤ k) && first.testBit k
  let cyclic := if first.testBit (order-1) then cuts.drop 1 else []
  backCuts.map (fun k => (k,1)) ++ frontCuts.map (fun k => (k,2)) ++
    backCuts.map (fun k => (k,6)) ++ frontCuts.map (fun k => (k,5)) ++
    cyclic.map (fun k => (k,3)) ++ cyclic.map (fun k => (k,4))

def rotationImage (g : SmallGraph) (order rank : Nat) : Nat → Nat :=
  let (cut, form) := (rotationCuts g order)[rank]?.getD (0,0)
  fun i =>
    if order ≤ i then i else
      let swap := form.testBit 2
      let low := if swap then decide (order-cut ≤ i) else decide (i < cut)
      if low then
        let j := if swap then i-(order-cut) else i
        if form.testBit 1 then cut-1-j else j
      else
        let j := if swap then i else i-cut
        if form.testBit 0 then order-1-j else cut+j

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
open W402.LongestPath.Adaptive (SmallGraph imageWord rotationImage selectPath absolutePath front)

def fromBoard (d : PackedBoard) : SmallGraph :=
  let rows := (List.range d.size).map fun i => (d.edges >>> (22*i)) % 4194304
  ⟨rows, d.marks⟩

def Packet.read (p : Packet) (order : Nat) : Read := fun d position offset =>
  match p.step position offset with
  | (.copy earlier code, after) =>
    some (.reference earlier (fun previous current =>
      if code = 0 then id else if code = 1 then (fun i => if i < order then order-1-i else i)
      else if code % 2 = 0 then rotationImage (fromBoard current) order ((code-2)/2)
      else digit 5 (imageWord (fromBoard previous) (fromBoard current) order ((code+1)/2))), after)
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
  (0xa200 <<< 4080)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P05

namespace W402.LongestPath.Fixed.P06

private def page (_i : Nat) : Nat :=
  (0xb2df3ff02d9f406e9e8728 <<< 4008)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4f4e8450834c824b8117, 0x100, 0x2008101, 0x0, 0x1020081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  (0x982f1f50dfaf5e5b3a42c4ff7942f8c684b1995374d26d704c00 <<< 3888)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1d1c4e86855084514c4b83828117, 0x1008102, 0x1000281, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0xde8bc9fc27f45d55dbf4cbf8a433134c87840d5986a67eb8960a3cee7ad342d00a15b10141ee50 <<< 3784)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d204f894b8852871d1c854e84514c8386828117, 0x20181, 0x3048382020181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0x98369f7bfa5f7c4bf75bc5f895796fd5a019442bbf3a97953fd9652d92675cc40124 <<< 3824)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x50524d1e4f868785844c534b83828117, 0x1008102, 0x20181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xd6eab9bf61007b35841457c426cd61e8d272904f65deedff245374b6597cec7d5e25cc576996bd1627d97da92f8782d6fbff77fcb0387dfe0f0ad14b848f01032b1105b22c20112e722f7a5abd30c205e09617dae9e1f8f0b2efce48bfeefcc1c4cb0480afaa56fb6183c3b190d052ae40 <<< 3192)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x51508d4f548c1f1e218a89534b888b874e4d201d85844c8386828117, 0x104830002038281, 0x403010200838281, 0x3020181, 0x104038382028100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0xe781eed1bfe1ed2e69629fc25f1afbbb4953a94b4e096c2a6ed770c7aff871afbbb49d23fdc8854aabca19f939a322c72fb104e19c2e23d27e15ea7a997f232f174d6ddf0459260532eb319840ff27f6d90c628a4d6c9acca07fbfee8d8bef79c58767186b14a966055233566fd309a3375f4bedd7f119242f76d813af3ee0bc2bd408905214dd79050be667290b856fba5e6234a21c42eff69808268858ef35b11b7c1fed36da49b4ed3694b1b4d2ac3246648a9cfa1d9cc0d58a5c992a40 <<< 2568)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x524c1d4b9291231f4f8f508e514e8d8c4d228b8a908921201c531e8685548784558388828117, 0x30182000281, 0x5040384008302820181, 0x2030181, 0x30102820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0x6eda1f6926e65b17ca2c168f8a9cc26c35c582d1f1539874c8d356aee4c2c4069ab3ca061b4d1f1528e35c5a2e1f553c874d8d5dc8d5a6ad880cd1fc51813622dd398c2e3caa9fb9fd8f2a9558f2a6152c58665f87a9027236061472a80ff1c87b7086960037523c5945809f3a1abc7d72e29ecf2f7689c4e29b7873642eea11c2d7e0bafc8ed12efa1d116d66be2be87446d6d8847a1a0418f5c3beb8b6b35f15f646d6d8947b1a7e160379410a1d9a84ae1b40c142ef472c37e88705956139b3fabff5ec7a83304dccf51d118a0c3f4203973076c21b28e73db140cdb9faf382e666cc1633d4b7c6eac536a6d4ddaa2b559eadae3de41e1e872bc462b122df8f14aa491b2a97f121c2f0d8716fc78a5e8756154f762ba25aa9bfef995eb4c3ef3a6ca43bdd8e5874129b3b7ee44c37f93df81efc0f0877bda26bd87efa041563676fdf85ee488f83f7744766bd1cd033dbae2f83a26d61ad28c47dbfe0d2a6c7dabae3fc4903867e62f959bf84d122b5fad801325f1b27c52a32585c9e2174195585c979bc51ead7b8d3c2da7730b402d8c2d5f7e942960b957f7fc42fe602c44616abd562c5f1dd0d9d7384fdf908a427cb8b31c27e521747ba211e346819e1911efa685f4d88f2da467e613b8f908f1a584f9ab028fcc27e4223442e4bc9ab6dd0f7368cf6e98be10be8364361419e0dc423c7d84d699daf47dcd56efdbf (0x5c58df1a0ee83a26ddb460 <<< 4008))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x512295204c944b4f4d2192919390241f8e55528d54231b8b1e8a1d898c888f874e1c85505384568386821781, 0x301028300048281, 0x7080587068685038404830082028101, 0x20482030181, 0x401028382030081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0xa34259e89cf32aa5595f6d43e57cb6fea5dadb5f753dcb0884c5d89b7ca795dfd43b576b6e97b961115538ff907ea93abc732cb774b5f13ccef762be6f9287d46ff11643dee54e657c16a95e74637acf56ed9db5b997bad311849b7cc799dfd30ed9db5b997bae0c416bf509d18bad99c3801835b7dcc265ab3c4f7bda26b0ae0deddddbaf9358bbfc46caf7ffc49870edd7a1192a658e7d75b571dfd335cb0cdd7d39beb5adaa77f67ed38addbd2a4e3e9cf0efad309273bbbfdc1aa9fb2549c4b1dd5c1ce135fc95271eeb8ff127193935f1272be292454ad3afd92456f383157c922b705a39e517dba7deb62c7df184e7f57f260cc2232a91f89cdff2ffb374d355beffe62ce8d571ff23bdbf1355bff4f45bffdaae5d534afece131f7c33efeff76dff15aff8a7201b54f97939cc8ea94d1eacb875315978a91538a7829c57a7fef3353fed7c5f7a3dd09df23f088a17c718e9b9a411e9c840f92e35369a4d40bf363c7d348bdb7b9a41c1b25845ac605f821e3eb145ec2dd8a0d41448b0198b35390e9f565af8081f5eabf2e6ee0e7139f1c005ea9398fcd20e13eb0719e1273d57af378f1260338767114e139c7c1a7a8e632b360e3f233415923f1038e19a0e88a63c9a42e32c1aaa75c0e4c8a6a316d8a9a3158ac65e0d55b3c7d839b20cf1099a65f13f32cfc13e95897111aa6a1c3d36b869c3961bc1aa31540da6 (0x7a25576ebf5eaf81d895afc96c235ee7389b5c2e97102fc08f1f5d2c116a140037024f44b88b5c2e205f891e3eb845a85001d1f9313d73160502ec5cf555e60655c62bb39c4f5500e433863c64e4deaaf257d515f407995cd6dde41c64bac3b2b897100e1e240a366cf516ae476fb0e57770f3cd03bc3b351eebd5c4ca95f8919a6caac2078680b87d507ab40dd2ac67c3415daac1610678ae6abd977e5c700123e99c26357d995d1a02f10997f6afe75eafd28965e4cbf7abea4cb28a09a73d162ef9898e61adbb9752d45000f8a85f555b500d7a241b325af235b6a287b4e70ecff12d7e80d49f854dad791a8a25af7351de1d07323795a5d74b5c1f996ab5ee6b352d9035fbb526bb5ae0d2639428682ad970c3b77b2e003554c3bae9703501f100970b5e46a36ac24b50006a2732d959ec2bf335fcd60dead43d167dfaa5941aa6ad0dfb2d570b91c0d401c5aaa431d6ab81a80507f31cd323276553903c1afe67506214d0b6f2a5aa68703514385aa1fd9254b55c0d471c8390de619e646caa6207838fc1433f3290d0e4703514395c2a42583b99e778f6460d1ccbc2ab6b6fa1bc1809978ce738d63180 <<< 664))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f5522979653564d1b1c20939492959151258f248e4f548d4e1e4c8b8c8a9089231d8752504b21858684835788828117, 0x402030182008381, 0x8070687058685038404830082028101, 0x70605850484038382028101, 0x1050284038382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 0xbdbce7ba9d9de658f5be99e9aa7aaad1aa374acf1461485635e4dcc6b1f3d82df4cf4d53d515568d51ba515678a90ac7784e70cccf1b96357b2cc39ec1b778e5ad83beffcb64ee80a7e9117fbbebbee2ba439c27535971d69e3d0077e4ea61d793acb7cb48737f338ec893de1de2b39c75d75e2b7f29727bc379c5789d79bf9dc9d45921e7c9d4d7843af37f36e34e933799c2ee5eca43c6ed8e70dd53b5a3cafcdba98a55804d40e66824d8ccbbeb6c1e96e83a7ab2681d04a58acde2c1629b0ca31589b7d03d054f562d02a074b278b08631d83c92a15a52b9689d04ea7162e709d65c75e642e6c1935672218dc45cbe2cd68abfcf93508b6971e709d5e39e076dc39c6e149f1c1939c597ec3720eae264f165a1886edd8164a8ef1f1b6b7366e987c70dc8678b771209c24457c6a7893159267cef026088af69df1e2755725a46911c7d3c5ac10e7c9d22ebce3de1243afb5e63d8abe912bea16be6ffdc9c35f1abf27535e57d40bbcad1c6d4c7c6feca224b3baef73c71e35e36d9c75d6390dee37a9e3be3dcc74ea44684d09d7ce3bfb92cbf52be37193bd979cb2682c9e9cf53b071f1935c93dd62ac713f437f1b56d24f4e789fb8760651b79273274f3849d5e0bca09eacb25a388c4b24dacf927a6d191cc93d68e3e6df4ea3459b749413d5964cace9531f2e59dfb46a231b63a95f1b1f1afe2c737ed19df533bee2 0x5aec64a7ba8bddc67daf0cedce3c4882a2bc319dd294636dbe951f7199df6dfbbc7ee339c0c8c65787d29fb5e1c7185b9c79c58c2b0bc7ac20d1dab3f7ee5a79aafeace7ccb4f355fd72e70e6e9acaeb39bc6dcf1de67dabb7d3f7ee6ebbc6aedf4e7ccda909941d4e7baeda6acca0c9a7867e4704f339db336db0f2a776e57cae429f3d8d946dc5c3807cf63eeaed4361e76db95c8f6dbbb5dbedddbbbe907b6016e7124ba6bbcf170ca3a88e1c7db774a89d42e2c53c338c3d993447eab0ac563ea9165b7d93e91d4b37e457acac9edadca3b1c75cacd947a84c7a45e3118037a6fbcb3e824b126facd691da36bd1da282b2657ae9cae969e92fadb39324d9368cabc87d8958a0c5cae640b602752e70b359c742d0a69f6c5f458c3d5cc3a45d0a2d2e292d2e1a43941f8524b8c2ce3a52825b17d1430f5670e517410f8a4e82e19a0b94e4f8f0bc785e78bb6d39e2c5d9416818c5f027f85fff838d2c5648205fc3fd8e1dc47a8ba14d30d32e7dca0dfc9fff3e520ef09f3e5c513e3f6fcbf1f9a66fd84836c267fff638470ce507e95cf33cc67f6893eecefdcb728f72e7c003fc6e7726c8e1a41e67e28dfcfd2b942e19ff64f726be71e69fef3e1bfb1cd064e27f9e7afa01e7c99ead2a1ffe4d0d666ba41ea5b177ee8076b0ec8dde03ff99fefeb7967fdd57a5b48fa5a447ca1c914d68caf913dfcbfafe6906f66907) (branch 3 0x86475480f75cc3e81677c3714f7c6cdfdffbbe375f9e1669cdba666ce610d04f9e276ba52064709b735209f8c78d9de7bfaf54819873acdf3c6f92e19bea9ff6778d69d68bacde8c4c174ce9a5195794ab0fc1e45ec629eb83cbed7ee4fa91f8c4bf05ed7c891cdb49117d3ca30f548d48e12445ae2e003a79098f281248b62fa79461ea9222d71700363979793ec5dd80ec4077f4afdf83b78038eefc8f30b4915fab400bbef3ce1ba7df7fa2e018d798bee2f9b7f27ffefdf3e2e03b93fa0e1a57ea401e6328fc17352d0e6e7a15f6bfd7ed4f3efaf48ec25fb7bea4ff294783ccbbc9d449bc6e67c9ffc2b80fd84bec4bf54cb8017dc95f7070d20f3077939a5f96d4de6ae1e8a9f6bf402c291f8e43cf5117d6cdf38afd88087fdc2bf099bffaec0b8065e37173c1e89c2bdafa835992e58f4afbc3847283cc4a3d7cd992e68704e5079f17e7192bec03d7a46f3f8fb74fbb6df730720bf04c5c3ce1908e6afcb0de5f511f75feb091c0c15169236e403a8a711d92d549508e417ead006d54f024cafe76069553c8c95fc2ea0ed2d2feb73fc3650013fa0f1d99e433fd7c9697397978e6179fd35e2fd17aa799ca139fcb9f7dafd457d63150493abf85c43a7926db72bee149257c2bf38ca3d0d2881857c2e28ea6906d5e16ccff2859774dfc2fe7940ea5ccdb4914920596162e0036953716dfaf6bd97ac02f633e4f78 (0xf78ae00be00b3a7966a976beb6388ee403ea73e3739f24bb07ec240b943e4bd45f51244b24bde2c0249e372e79e354719ecbdc2f84493dbfa3f630e52fc3422dc9697bcbef172ac58d24897e13aac29f216efbfd0bece2e4bece3f47d01268184bc2e60e8bcbdfcfc434bab51e5df5191f4b795c016aeee41371eaf9bfdf7bea5c017b0bec5c7f25a6e17b8d01c076f2f24bdc5f7171f78ef8a63d0d350bd45c79589a480bb98f517a8bea341700d023dfffa8b785f862f86be43e4bee6be7a48aeb79a117de049d5d215f51a1f5e42eb45dcec630d6810df795294b575f42f2e29a378987b44e7ed97502da59c0e30eed269a4d311d270d02c029e907a47e8f91feb0fa0602f8669c3776dbe425463ebec00363c198884b5a2d02c90b45a003a4b95e405b793eb25ad1701c340b00d12d0f2b125ae06801a6c0d82c5c61e92fabe8ffac1b03034e18c85dbcd532ba5a5070d02c5c7eb452143b2a4ae96b40b1e42fa8351b7b3f73edfd1ff58320607b0ee2f2be19542870340b17084e4b5742043d22f63e927a9e8f86f7d8b5ecbb69693425104c182ded7d979fe77b8f2bccf0 <<< 760)))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1c994e26561b974c969895255422579392949120238f1d1e51218d8e8c908b524b8924535088871f4f8555868483588a828117, 0x5010284048303008281, 0x7080687860500850403848382028101, 0x60705858404028382038101, 0x5018402830382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0xb8dc2156b467aeca4689744cd44e6afca3bfebf7b51ea97fdabdaaed5fdee4414faa5e57a95f47b7b0fe1e3f5d826088b2449f12963de4e0be2ff7b4dea7d578f6a3b53efbbc5f410fa9fd53edec10fd78bf87d1e2584d27fe13b693fef19349fefc2665e2f3bcd2738652e9cc35257b29a1498349e3c95aa273078a09c37cff453a6cab5958bf653f497384f4aa5efe92df0136cbc5493c20b32a36809fbbc04cdbad17fb24b6cbacad4ea97c3754ce3a2ad3d2bcf7b385f3c6564294e4b7f7df8b9ad2eb7c17d292d313523a8ad22ce96e7dd65d8cef2defe989acdf49ebbcb4cf8b435260b656cbaca6d4ea9d50c7c5ba4868ba32449bd4a490f517f667bccc9298cd94a754b2ddd7670df0d260e1f9c3aea2e4d21a2fe0c3c63c197ebb383dae2ce6b699ef30cf4f6d73d48af9b6af6dfb71f7ba453beb5475eb846fb46a77ea352a9a1246cd34fef6d7d6dabdb7edc7bee9613beb6f5c7b4909dfa9a12c78d5273d9ea360ba42a5edf69cf67a90b9972d3a4c848bea7b544da77c6c9f7bfaf9ce135ec9e5efebe627b767b34b659cad4cd3863a36d366fd046cc7e7a7cb5a45cfd4ca05ef51324624e959bef7f4ad2a613b7db2fb980d9c08b697d276ff2d4c639cd27c86a4c16749b3b81919a6791f6d81d1b619a6ebf4d6f2cf7a3ecf69306de95a637db695ada5d7eac52f68f523eae97eb6ffaf7e94c6d85a99a669 0x486bfa76ff2192a734a4db8e6d4939f304ae949dbf6c0e668fc3699279d9c7b71b19ed291767a98191e000d6e3eb3d7e39e3fe3207798d30ba0a6b073c7c426e17799ec1bda08d86277f5dd8bded849afd61ac57607a7904dfbf77ee8347bfa1fd11ed8efd61ac558d1ffb34f30de66bf0f36c848f2efdff69ea78f7f6f869e5e5cce87d218fec34fe0df83f4223dfd13e8af6c558cb25fac75910c08c8149f0346c1fb17b6f63758327bfac658af81a136fe5da96a752b93b52f1109b7f2da8c558bde693e06d3b89dffd91dc2d98bda6dff49fb69ff317be137f4f2fefeff8662bfe936eb51446df98b62f79496157f868e7ac26dd6a28e95c6d4e5fee43758dbb6a798278eb1dfbcc353f960bb09ec4860cf9db6902b23be14c87eb2164bb09d2c48f38986157bfa547f0a8829851fd8ea53385f81504c754769871fd269fda6074595641c86bdfd5904bd50ba3e24e8b775bd3a582b07ebdfdf1524dbba94e9b74edfe712d292c062a604dfdf7384b01d95a151f7fab26a4596b5bbedf84b1925b5b6d27fe92c76d6b404bfad9452d6e951426475adfe5098f0c4ebfa7cef3ad6f3addfe936eb51f44edfe74f94920d93a75bff864f5fe193d529fe9fe1aca76689a1de323b492c157395ffac7692ba8c3e71da4aee104777d393dffd366114b16efa7af63a4c8b697c69d2c17ecbe87d0fa346092c078318fd40d309fb3) (branch 3 0xb31a752f1c30b5bfca13026ccb7f86da8f793c6c993a86ceea2bd6d28960aebdcd83a3e5d2c1937b6e9756157d77f334944fd9a74a2582f6bbe9ae96944fd9d36977e25d77e944bafd45b8ee8669172258b0863ed368bd12863ed25ba3756a184311e1ef79412822307144ae5d52be31fd4d199a3fc35bb324a3da89acf74bf947567db6a7f86a6334c76a750da01ba3adda47fc3750db536a4064c4556e6057406de63bed99cb1991b7637b0fa13c6fbe37d49e10bba68dff8effdbbf848676df7f3142e34f04463ced4d9f4453e638d3c5fe81cb139798efb69b3c8bfd1ac3f8431a2533e32637f9dbbee3617c30fb1efbe551cbcc5e530eb6ec6a2298635b14c76e61f63d31c6b7e31eddff05f18ffe17fedda62b1cee4fd6fb69392a85908614429832338f98a0aff8798a0aa6e9fe1f5277cc5055495c6b47bce2ab1e2b72c7d1a741df494c5028dd2d38f2abfd25b4f16c2dd655fbce56a669963e8d3a0efa628146e969cd32b7fd31cad3c70cf3b534d3ecc456acf2e5a7fa8dbb9fb7fcf5dd57303d766b6682fbcd3fef5d99a6b71ee7ef0e71eee7c51ca6613874a8e73b7e361c8ded332e32e4da78d36574e7f5977f73f497b93a14729984e1d2a389edf8ea2637b4c92c933a6caf489dcf76b6f69a2ff6722fd753281d3f7e4d4e44dcb7af38f95c53b6f9cd2972535bb9c78f379c7e6bbc363e54fd68af72e29d 0xf38fab5adde7efa6669afbe935e5698aacae9d263431e697fe9a72f2d7a4c7e69be95cca9a4c6e7c725b4db4947af5f48aad951ddb49db78bd276f37bfea7889e2ceee767bab7df806e0f7987b5afd58af7c7ba7861999f6942cca877df699daab1da076addcef5b76dd7735f6edeb5bdb75db0a3f6ef8bef72f361e6922fea00fa7a2e5fd4e97988445e35a4047dded2f3ca79eb4da78ccf0f3aba4a8d656b2fff7f28fbe69a4ab6f0b4cd276fa5fef352ff7ba5b26dc6aba8ee7aa8638b25554779f46dd8def549982a26ea7ef2af62bfefd57e97fe9579cbebcece7699a6bfdb4567e6bfdcb317de55fa15f853edd01ee5e6c2bd2e37ddb74fd9e3f72f3262bcb56a77f798bf414bcf438de7915035cfafe5e6c3dd29fb68aa7cbcc4270efb9b975b4f455456f3d08b1eaaf797350475717cc455eb194f369fd54912a9d5aaf5724d553d4ca44b5c6a458124cbf97f44d5c27c564618358db8f3c0e5d3a9de70fee31e869c3179f37e9c6d30bfb8d3f727dabfbbf7914311c92795229205ea7ff807605770c476815a52724b5f3033027f07fbf7f5229218cf61d7d7a217c31bb558b02fb0091490c481f3d8548a4860431e17a2fd0091491ed229217431a17a0e6d74a68e54d02f53ffc03b0230a76819a56fc2f9f5f0c29df83fdfbfa9e18cf6e17fc7a1d7c27ed55b02fb7c9be18b03e7ba6860431a16a2fd7c9be3da6)) (branch 6 (branch 5 0x85d09e16a0ddc24f5e2faecbe0b4855bc0d1fda7af175730a0163cef0024a77bad8a4e9993d38416b853a13f0cf9bed2b995d231197af49169d5eafe19b006c7e7d383fd3f4fd00ebf0e61a2c0ed3b9ff61d8af75cb156322fd7fed80b155c823fe80fe349dcc34797de13feb545f6c3e0e305787cf7963700f45fac127cfb96073178fe602c54f41d3049c3c7f06a83b17b9868f762a2fd0ded8cb150781a13cf1e13b6e1f4e1e6223fc4f63f6adf9f5177db80a6032381cf0962696817682731219140d02c27083c13a78ff8bec67a8beec9849f3fc54195dc2c92bbf597f9a39e105e9dd45818dc3c89623de679858f2b196437464e0377fab8798e8ebebf783ff10ff4f6cc59ab3d02de1b9e0dd357863c2dc2cc78495cf06556f848ca533cc446ff1e333106bee85a7feea9cfbff73edfbb1b3578f8f3832dc8efae493a7ade66f0210847892eaacb79938e7ffc77fec0a75c0cf4b22b89565ac886a4035d29b413558eb2635f0341093c63738620e854268573528199d21562e8005ebee7dffbd0d38787ad596b31eece866c24f9e1c92a96965acc79e3dda502c0ccecf4e15ab31634029691ef2d58d00919e96a01f9bd29b4b116340f7a9d38055ab2d624018dccc46e6f493d63a92a4f478118614b0c5865c0d65ab3162a0a9b60178871fdf52567a90037ba11b0e9f7fd3b0e163d536d25130b1a38faef29d7541d 0x2462d53a8a3170bd4543f3166729e4ca26b15ab5e6bdbf65a11adf26fdd801f2c63db4296abd075f2d08d74edf0f9631ed930b507afa5a11af6d7dd6a5fcef79d7d2b5bf2fd9d7498b2e72d381e202a7dc407d2f8648ebbf7578ff70eae229969cdd19de4cd89e5c20cf6675d63b7fe31fdea9cfbff5e3fd5fbc77784791e6756ef3c316587bfdc48b31490cb79b56ec64f5b302192ebcf8703f5911a7cb1bc66046bcc1d5da903e75c577965c70e069f2cb800f9ec0cc99f904e2358aa7848f370d2c95a140f74ca47a4d0f60cef7030f4992b23b5c54b43d8abc44f5df73b52298d23d0686f327dac3ec5fbc67a8a0b580a76ae0b3aee364fa57396368f161d731bfb06754b864432697c1b18ac624b2659938ae63c9f26eb9790ee16578bb9307d63e9f7853aa3e7838cfb355401343efae5c7c2d27f1f3fa9d5ea787d7eb77d7aa7a7c0bed82f47cf75ea683d16f87c003661a706e32267f3f4aa68fd4ca687d7eb7d517db81f3dd342745be1f001b146e93be42f9ca5ebe7c03cb4f09a9f1bc74c8cbcf800f3bca470fb71f79899a42be1f63437da007d9506527d8ecc812e7ce5cc322df0017f82cf210fbd2aba09ec7e7d7611168c7763a2df0f802ead7cfb7240fbfbaa4e1c5fe37df2fafb8b7c3e01e74f516f8821f00df097de64beb7c5d25381316fadf6d3123129cb2d3ee7c25f65096973e1f00d7dbd26dc066) (branch 7 0xc3efe6270dccd2794fef311973aa3e01cf0937eb5f6ba3e00faefc270f3cbce9c3c2cf8906f84e19aafb1992fbc01e33e0191df7e7db43f9955afb7ee7413a85ccbeca9813e53fb5d79725755abcfa5a5cd4e00213e5c399cb3dcbcfb09bf54f7c01a3c37270f2ebd396980f1813d71fc3ce07a5665a2bed468b4f6273e2167dbd4feef87c035f35798b0fbfa5a281f6e6f497d901f780fbc081b09b42df5b521950fbf9f6427da835988b297c0375d7a615712fca3eaffcf3356570fa1b0f398dd5253e07c56c13377e74f77c3e37da5f00188aa7dce4626062287ac0591e37f5d3a160c3ec686fad75e85f64caec063819307a12f855f0feab76c45f71df172f65f7b8fb79f6371f678902daadf3457dc13e0ed2b2f6bb97c004dce3018a4073e1c3265f95d9f0241830d7c33f670bb1d7407b97dbdae8fb09831e33cfa65f622bbcdffcc0e3b71810378eebc0ffbe53973d5826521398bfdb2a30b2a2b0ad45f705342f6377cad6b00c55f7053c2c4e53317d5e7c6fc69519d295e6e36379a27c6ec1e9035df709792b657cdbabad95f2312d55ad0b61548f0ae66c2fd05ab07983e9e8f41d7365f7092297cb02566cdc29e38f600c38f1e004bfbee580819f0062caf9d5602c08165858f8006e809c22ea979e1f632b097e85719c9f798f8017b19a4e1175574798963e005f817f497b83c62f701af86722fd6e74db8614 (branch 8 0x6d4fe7cf2f345569c1765eb79daec5e44034a97f0dca52708bfd2fc27c039e12b3f8bf405963e002e4bc945802cedecd72f51f6b16024bde7de2163e00bb86e3e2e40cfe9765ea0d65c9640c5ef166be2f2a17fc5ec3ed80561f9f3ed22f70bda7da83ccf0442a8c9c5f909e1f7a43243ef115f3cee2957a5f06eb8ef2bfe2b97bcfb1b807c1728219d5c58ae4be0c785fb859c5fac429dedc5ce4b4bde1e2179a9f66a020eb9c8f4815d8f03115579f0c5059effd594309417998b97d88ae36025f055a9da9c31a07c97f2ba19d170f3f6707afafceb76af585fd6827d85831eae20354bc214595f56b03aa46243547e30257cac92c7c00b5f3d3dd3800c40fbc45f0e9ac76166f32a97c163e005ec3ed8dc5a4af6ab0248dc2ec03c4f002491b85ee11658cae188eec0c1d559104656d52351f596019f5b09d37fbeb2c05e3d25f62134a4acaae0f484e17d65d91a85ea17658f86ad6dd384bb2ecb00fbc422d81c3724bc8059720670beb2ecbd47da858f862d5ba70976fb78b1f05fe33f86c19cabaa5ab21f78c5f8dfaca51c7e76bd7ca3aeda7e7acd5f262cb8b9c9697bcfb79f6c636443e7f59cbe9d0078196267f00c7f0967a5af9550934937c7eb012d7ca353685c358dd5b5eec89132ae40af50815e5216fac8b57777dbb1f82f003c63e48f92f78bd0ec5c18aa6ecbb1f25e42017e46395790803110af3c30387 (0xd57eeafcc7d6af507d3e0798af293e963c2bf6995cac207c01ef32796f3ce33aa4a9a07c17e311e3789bdda642a636aa6f8430545ff76992d0bde51433c7a9a2d2d215690163e2484800ae4b97d3bfcab4815e662a242f92d21561d4f8010dc2bd592156b2d65d2b0800425a1a2fd2ad48a40046c0d8be9192452041fed2912000c4200823721482b0b0058c2e60f20e79d5253a07c11e35ffaa850966d54d033601fc5ce425a42405921212002492e5f480b6e147792d2128482b080b00b1217c8745fa4b4a12040062c3ed81b058f861f34397723e79d5253a07c3ef197c130f9b855ee5f25afc482b080b1f062ad2d7c865f25a90202c77999cc4e6473de79d2f97e2b0b1f1120491f850ac202c7c39171aa2df597645b1a0d84b0e8e722e3f93f24e2b9ff3bc <<< 1728)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f529b5856259a9955201c515027969597949893241e1b549023918f4e4d218d8e8c928b574b53892688871d4f4c8522868483598a828117, 0x2018405830403008281, 0x80907880305068786000485848382028101, 0x103070806850584830402828681, 0x2010384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 7 (branch 3 (branch 1 0xcef3a83b21e092e34bbc4c5fa7450a874b5533c2a8b556caab3d61a2dc797c5f584fa4c715b92ed712fc584d89ddff7ec8ac9e3e6b34138b4df7c68d9b43ea4d4f847d15144d81146c4d48450c4a1e272e104248219250d524e544a4c1d08e033b858320f8091d250bd38a6a9e2518a99aaffaab2264b39e0d18addf7c66335a4549711067452e26a4344d39512ce4c1b01992792a943c1904bb85822034729a17aa76fc2a1be1bb70c877f50b2f552dfdc872530b0ace1a37f56b585ee74a9c2bbf35961dbfedcbb0a90ea9b5fea21dec0fe5d29561fbf9758cd510ce424b255257287484a7721263c510b8d4ecde952b9c964aa4ae52129dc98c94a0beaafd5d45caa0be95ab8d644ae895f97201e2d7a25f6e5263d505ff2ff0f2f474effab417be4b02e3ecd8d6c497cbd18d7300cef545e55f3de52477a1d505ff8797a3b93dce164bbd94f97a33de6f4ad5e9252d856ebe97abd69ab0c58c74129ca0770bdaaf0ac7a64ae7933934950a8ddd146585f5573e4c82fd55faa2d6f47cba1fcbd1ea82f9969dee7acfa68af49dc85e596bef847c1531d5ac616d10bc93b73a12295d5b05c7c62625c6e76286b2e3e469b1bfeb2171f077d2e57b9af94170e0446fadf4591f0df253ac2a62859cf8491bfa95c34487b5858550a4c6f0e96152637b0aef0e1615df9c21acb29262e185854c66af72927b985541542efe61685d (branch 2 0xf9c2c3a5b761dfe82ec2a8521f8a2f829f3bd617e2bdacbafbca5cd163219ac92d2fa294cd711535e43b9153909907325a4515525e42532909497073b90949b06471ebd38a9aae2598ad9aeffaaf3264c39e2a3169bef8d1b3686609353211f453e26b4a89ab3a259cd84905325725d29708e0d77220c82a395217e2bdaac4b0ad4a5f6e525a63fabb5eab52ee63e5f943d92d0bf5810ce5c6fea8ac8ee655679c43bf3b5d94ddff5d7e759098eaaf5f05de77f878bf79dd30fe77ed0bbd168d78b757d55ce914cc9ac9c4a6a7a8d4ca77735491e3085f069d35f3c9bc9c4a9ddd1a9a326817a7cbd1f545e55d6fa7ac3c86f5c69df9a0bf2f46faff3bfc34a36b4ae79c7875df87cee2e95c3f8faab87e1fe650bbfae33cb2cf2ef2da9e55ca554ef6ab953fbbd7d3cfe768f71cb93e2e37b5de8b756ac56a8fa17815ef4fbe529775addf9ddfaf27dafaff38a54b0e2577a95f96b434575f94a97784005f5e52a59f7be5d42fce3dbf282cf6ca552b5c585f003ff7dbd3f9ffbe02ffbafea19bf83dccbe84fff658e97174617e545f77ffbbd17db59c7d3b8171ae4641a41e571ae45cceee05c2b8971ae58e20f5e60bff681a7fa1fffce5e4311662262659dd0c84c854ae652c3a5ddc8b9973c3a23ef790e70fec6cb0e76bfbb5f34a8704f20b2112a5873bbb92326c9af4c77009feae5ba3b8a779bf6bb4af785fdf4308 0xa3eb2d7a36d02ffca616c459ba9889674ab9173b2112132af8743ba55c8a9873c5ad8f1b05f0757f1f7403adee42c73791119099dcec844854ae85d2eea55eb9173c721617c3c447fa27b9fb773b18a7b97c3be42e17d7f38f38cff4641c9dce9f6b2f7e46ebfc76ee3e3f3f4878c8f77f444bbe7e1357c6cd7876eef5e2bc9fb0bf2affef2af4efdf0be1fc8c2fd55fcef912d7c49fcdfbfa5e5de89c38eeec7cabe366c6520f2ef528ed6bfb0bffbcabdd1d5bb3b92617c4af7153b1dde8fdc2dd8ef4aef7f7ffe7833df723aefe96fa5d8bc5e30bd2ec5e2a28b78af1eca17c7fefbb1bcf6767bc97df0c4760652f0caee4d6ca5c9bdc65f7f297a390e4eee278a3fbf47e12a187dafe777b2f95f4f12faf31cd3f4ff72c461bb9a2790792204ae55feeefb5fcb9a3ec11d5fd69b58798658736377c32da3804ad61f7acf7a4b147dab4653ba390da3f47d1fce7fc1cac83483ca87e011733b845cb11c1055e4942cf74cebb1268d58eb3df8dfa866a6a3ffd3c9fc834a87221cce5774ca6a5d1cb20addc0be1de3bceaffafdf285027bf7e7fa18af7b43dccb5641695e83f5b09678beebe1cdd9008fdf957bbb995af8021695e83f4b39632eee67e8776a51ee977c8542d4bc7f4b9e3ee97bdf7750bebef2c5d2ba7b2d2f211afe5db1cf633a1df13efea51dad7f5785f5f8fcabd3ba78bdf9c2deeddf1fbae34bc61071)) (branch 5 (branch 4 0xcdf3d1afee7621567a89fa3bf1c5f308a71bea25d487f31cbbaa2dd16276aef7ef5e5dd108c26194aa2577bbab88e0b2ad5443d67a893f14bba2d8327616e15e9177a72e54c30b4aa17476b6375f1ae169542ef7bf7c2d6aa9b52de5ced7bfdcdd59ea25d2eaeffdc63b1d149f3e63c7785e78f1f2c774ca29d71efdbaaedd042a55bc7adfb0e95ed41637d70f216747dc42e0dfeed68d7ba1706fad358442fc37d7ad12f18dd0628656f18dffbd6a977876b4ebce37fed6bdede31ff59ea277a99e31bf98eb796f28bfd785a550be98c7740f985baa37d692dd51beb6a5bae3786ed4bded2bbc98d874f512a59dc70fc8551ba48f5dd515dfffad15641d44a95c55ba9c9f7ac3a7aa585a7532546e1fe0a70237568161d3d2ab70fb0795561d3d2b06f0c2c3bba3ebd7ac3a7aa57646ea7042acac3a7aec8dffd8355874f77a9e1813561ddf9beab50f30b782ec887ac3a7a899aa7ac6e1fe04bfcac3bb87d839bd6b35b50bc5e7ac3a7aa5dc3ff14fc3c85541d52bb237d645d15155875cf1b87d82ac4a9ccf6e8972455c343a7ae954a81ecbc6f04916fa68d98fd1f64d36bfba36fabcbdc586e3fc7d21f16f2ec7269ab5f976e918657a35dfbed691bc68e3a68ab3f7a63f977c77a7365df26bee3fbbd397247a6aae2da3756df74adf06d3dc0e3346eae7f9a42efeba28edd3aa1548fbfe0b177138f5a6e9de9c79ec4e 0xae7f9a42efeba28edd42a9177fc16aff95fa434dc4def3f52fe57aff4855cdcda375ff4ef79636ea9ff82d5eb65cd35c76f6f277c3707352b3a5c1b79ffc3a2bee9e7b4ece9fe1b7169fb1dc1e9c3efffd3f793b83d5f7f57223d55ddddc76f6b6d25eeaaa6e2d2be9eedd2e258f3c5474acb995da56e1feaeb7d74eb6e18e9ad5d7fb1755e0d4aaa7b3d0efc518ee07da7800d3002d3ff4c1af4ec32092ad5c6eebd70ae2797daf860ffd100efb78098fc6f0b75eb85f2f422fe02d7c3077c816bff96be0363f1bc2ff47172dee6486b9dad7b7fd75ad5c2e3c996be9f3b978d8ffe8b7b9dafab936e363da171652dc1d3d5b3c5f3f0fe0b7abe83077e677074f1bae3cdf1dc1d3c75ff90b9cdf5797c75f8ca7b8006a0bc20f87e70f6ebd70ae275eb821e37fe57e805375ef56c796c1ddc2457c532d9df20f990b3a1c1bfaeb43daf587d990a1e373b7ee7898e65676ec85bbff62e8eee132b1cb676820f983bd2a7dfff93d7c3fc03a1e37e65677a9babadfc9cb677b983ee1d5f7f57223ccacef3d52ebd61ddfaa7e32aa83a8521ecb0f43b8a88b702de0c0ced16ec066afedcf4c7ef5f59f59cbb9dd7d58d7dd6d383033b4ee7bd5579f792ddc1819c644bb9ef8b55c5b83f186e7b8b09ed67cb802f80dc3d9ae2eddc487ee3d6b35f7cf7edfed55acf53458bbfccf6b3414409666ddc2cfe02573077c3104ddc69db6) (branch 6 0x7608899b3cfd97f2d0297a331e35f1bb912fb1a68d6aefe37e30f50dd33e5961238a5d9fbf8dd356e5f7dcb3f7dfb1efd3755afd97e922f78dfc9bbab8db4e6acf01d58d65efc9ab72ff413bab1b1ae8925cfd9697f2c65ff3e6cb4bdbbd77ae3b8eddb1b8235abb2f7e9fcb2c3422ecff1ebf5db97bb5fdc27c6e58e78aaec9dd28d0ed485fc9c7f28944bbd565a5d077b2852a550a7a89ac033d992055242111bda6aad25293dcea4812d53ed57cf8af43dff3794ef1766d01fe19baf7ce52bcbbca2f98ad9be5b70ff9bd79b611b1cde4ba1c3cc3bf6b9ff83791cefdce10f3792ef941df2d93fe6d6083bfe6f14c7cb6441cde8e2673494986b899b7a3b46c4c130de5726dd1737a3b474d866edbcbe6eaa7492930a56b89d62ee6f12c29e6f4756c4f136aa64ed5f37a3b17fb03b0b8d735fb83a6049498a19c9d392930e0b704c525261342a86b9b7252612c3619b625261142b872c265ae4cc9498949498530ba112c6155acf8cd3e1ae266de53b46fadb8de3389ba6f29da3b6c3378de35cdd5ce9410a96b89de2f26fd342ae6f2fd5ba0c0ae64c5773797ec40efbe37033027c2bc120a7c2b8707453e14c2086b9b13f02686c339f08a174392102d72627e094f8550e0840b1fb10b8ff4b6848e9705c4e995137b498876acdbd70c77aeb44f795c7f1d2f9b5c7fcb30b8ffc8a0756e95bca6434ade5313730839b5 0xe7eead77eaf2d86f4e64ec2d133a68db7b4dc8b9b5e73b5a96dbd195ba0512a9d1d5fb7917bf42ffffa7603f30f2eec21630f383be86e4f6544da0a10fb29393a2ab5c8b956b9bc702d867702e455ad72792b8172aad62bc8c0ff9fc36c22239b3e6c3dec49b10f7f08b6c35cd76c5378ef9b0cf6e0e73f3a798702e74d5ae4b89c32dba38de7426ac46b82fdfe7e7e08c2263fe315d0b5cc4b619dceba16b90895ceb1c8885f7b0fe70e2c7e275c3ff3f7d8c385a5f94ac4385fcfcb15b7b918b0a98f7c7e8af3b797e8789ec3570f379ae23a253cfe1ab6b63217afe7b7ef90c389bd1e53b69c4bcdb462a6fd8cf3bff531fffcfe377cf7c308e8e0effbe8fe4f39214e0b8c284eeb5dabb96b90c95d8b9175ac29e6fe72175f7c7ef93ca7145bee327e55d1aebe61bdd0c61c12c7e3a176c7da0bf7d2c64435f6c7feb1f583919dd704e1f5226afb7efffd824e470730e4e6da39c2fefbb5bb6dd3bf5fce1c5c8bbdb722efe6d922197dbe61f7dcd0a7063970f6bfea898a1f08e8fdfcbb0918c7eedefbdaffbebf2bc163ceb7553aa256300b0d76a3bb58bfbfa58efd7f38fc85f6d23dbf091511feb8383a93f851bd3d1c7ca1f8575810badd4b79f0e2f4eefd15cf0a79b543bea6221f23a3c5b543d7bdca874c3be1892bbf7f9f5faf29485eacc53ba1eb809c36e9ea2885eae1c7d74ec3c3bcebf752dba218c106c9c))) (branch 10 (branch 8 0xc1b4e6bd7eea5217aae48612f3646fe730b357aa4d4785bd56c8db067175fb9504429485d6b9d29b2175ae74aed7afdc8852bad73ad93feb2a94a4253821f64f0f97324d0df8ecd898815204c8818a24ca6c902d54a096c90334c99303752e1745a6de5199de0cfe62b619856c7310f2a54b916c29495ceb11fdbca3043fe8ad866edb1cc2bca952d85292b91626eef04306d1eac7f3bc1b312dbca3e5533bcb0479f3255cdaab2cae7d1dcb79ff5d9f87d4f04c38709fb7058d42fbe1d3e70e90fb1ccaf0412fda3da42289f9cf1ff39f87fd704c33d21f39ac732a4d2ec51fcb7ef8746f4504c33e1c3058dccaf0412ec52e1c23c67a97dde30a980910a9715316fb7ccfe6ed8f3bbf5baa936ac4cdd179ce38beed78d3510c055d693043854944aaf0678d8d2ed8b630554432c98c6c5b110eb78fd9e3f2c72c79b122d6f1f6439e9bd69008782820870b12991b7043c5c19b823066c3d3b4db821e2fd826861b5d34fff6e08c19b11cedc10c37a19b4d4fae57f383361dfd3d02f1537b6987af60aa9ede11eb9869ffede10c36a6a413647a2f4a80b14990a976a81aade2b9d73d413545011752ef4a73a9782bab732e6c43d8af7f5de99c3d3bda47bc0f08f553686ec2cf81e283ab0e6dc1cc3a0203b3e5db23d686dc11dbbe4de367460a9752aa1ac7731c8a1140edbd1dfb327560b55ceae556324eddbcde8ec480f0 (branch 9 0xef8dd4bbd1dc883ab01f907715d4aa86b9b0357526c2286c339aba9361db0ef83d6b1831867a5dafdb0f3fc67f58f9fac4f8d1d9e9f0d63b98b6f29df8e2b3f879864883794ec4b8f0ef8dec8ee45d5641dc577c35cdd9ef9a3b61b0ce7a7c3aa1ed0a96b183186fc6ac02fcfecefcfd05e0ec3796da12754ba96b18318e5d95fbe1bcb1dc5f2e3f4f2eed63f16bafdd8ca57da3f462a7cbbb705cc78c55cdba735d6ea47bc3684b548ce5d8517efdba8e4b0d29fcede607ed0fc75a90edf5796c785df9e1bf367230163fe1eaa7d512a5bc840c55dacac7b21eaa4630dee86d79ced63d28ed47eecb1fa09bd1967aa919a0ebcc647b97fdd8d43f047a51f1c3be8cc61ec37c2f388af85ae6507e21a6c33be51f9067c2f35ac60c615d607987fcca14a411e968694673b533047e218eabac6470bf7ff183047847715ae669b0cef95ac60c63935af360f58c5629bed87bfde3abc356c7f85e6c13f1316f967cbf0d5b5b189cbf675afffeae9880f77fec7d740f4a41cdfdff82fdef6881ff60bdb7f7747e2da907a032aed2ffeffb04ae6882fe677e2ff5fc8005ac60c63077e742e0f588f4b31de563f005ac7a59f8bb79bf9e42fddae03b9b9a6f369c551cbb8cea96b18318c385998a76b18318bcb0bf5618f68f56b72ef5e6fbe6f7c47714dc3e55bb2878d8eb0bf06ab7647e370edd903d30c37a53f1b0bcdcd632440d 0x7ef9aedc4a9f2ac7ee4c366c7563d30af10cea179a3dab0558c616c0f68eb0af07b57956c37a515736d17ee67c9d88f6cefd79bff0f60548cb54bff9b64cf777eed7af6583b636fad6f7aeeb16d49ac32dec60c62be806e6440f223d8ba4418e1c5cb11fe1c47b14eec4002d630630fbe6fe65d7efeb1f521e8a18e48eb0574de94bbf733e43dd2bced76777feb16f289ade765b8c985bec187a53df35dd0e5e54ea1bbb7a1f7df39798a1a01affa6d2ca9d7e2fbb5fb9989a5d9cc601b9cbce08ef0beb11e96d657d623d55e75fe073e69c14f98630407a1b5da81ed7ce0621b5a8fed607fcfe179a6d303d929af4881edfce6f5fee657b9989ac7f47daa97233dbff9d98554b92587fa3d00aa9c94d6306317ee6535bfe9540fe8ed5f6b91187725eecb4d86c1c179ee3e586bd23c314dc656163fdb2eb76e23dc363f57ec31b5b73b59e9585bd89dfacf4636acd57796c7b461b14ac431b7ce6563d58561d7edbd0833961f85d4b2e281fb43fd785deb23d2dc2f678367bac9b2e1a975e7cd37a29b4f0f46364b393d19c173b51f29c1205a6c7be0ffd9f1fa3bd7158864179c0e5d131fd8f5f0f662b10c1fa2afd75b1ccb4d8f4b66f5a15860be2072f298fec7aa8ac31eda5f382c7be0ffc338037da3e64e853f2e97963b72622a347457da7377a52b61183186996baf737095fa19cceec6368ccb2c6a61a79b6aec662)) (branch 12 (branch 11 0xea7bee27fb16e8eefdd68eae2b0b0fa8f3873d7cc4de0b0cac2c1be941fa7b39bf7724361d3147fe3694b8e5eb06d6d86c66ed3e7cb6371ab8693bf9d652da9c4a5bbe0f152c9ce7af96c7fe717cb36bb1ed18d8f3ad8d7a42edc5ec82ab5e7cc38969e035c88f993e14bd3029edc5eb856e0ccac2c697050e472da32d5a6fc98c3553dab7066561634bba1bb83a7ca3e652c385393dabc6b8956bb2ac6fb954dcaf329cc6ae25d88cceabf9adb403efc416d6c0e21743603621ec590ecda1bb0f09a4826f507d4addd2e09c6ee5dd03b09715c0b821ac201018c33881bf76bffed8f709b8708ef8e2da902031809f8f217ce396fce396fc2137c1d8406301360cbaf484062a8e70bd210b1d8ccf777eed7dafd8f709b871c5b52631d8c616d3839bf9ac2f4f6bf23dc26f8318c385a5cc318ef85e9cbaf9fd210181360e38584d00c37a539c2ef484d92fdf847b00c89f5fbb5dc16f4469cbb5fc38faa262f41eed86f4f3ba0630ab9bf97dfae43ac27d07f454840652013fc1018c60e09a8026c813f83fe730b09a007a0021613530f4b0f60a4fdd2d3584fa3815a8c59c677c5ae0427338b68b63df2dc316c77eb1f9360928e2b41ef813fc95f8f5521399cf772d84ff0ffdeb827a2b07584da07b43b76c6027bc026ba754ca1366b1fa2be015ab29589b4b613fc3ff19f209ae87aead674b63dc07ab2ebeb776519f013b 0x509ccaa52bf2f2427328d5ae75a69bf6d87797366973f03bcfe7db7e81f67c2790a28cf95e429b70cfb64cf16d887b13aa56ca5928080c60223636dafdbeffc2100bfe1c67bb79dcfc77ec3dd5cda5bdf87e5dbceda5b0501018c04fc0ff1fbe0bf709700e97b1376f7bbcb825b0db272382ffff78304afe156c2de6f47444e94cbe0e7f3cb8f7282f6e1db0e6ae21f5c65e31e2f6818c645c2caf7204f420f4a430a612d41e1e1ef41df162666fb5747095f409650c396b8f5f7f09650c0f68b1fa11e5cdfcfe17da13f9c212d8e2fe17dac7dc2fb78581fa517737a424fefdc7612cafa04fa156501077d75d613fc559404187443e39bf89b8deecb92c0f6609b3695aa48d1b3b51a92a26ba3779a34d49896ca4aff04ff39207fc82e681ba5ec8e6155f47cf746bae13c1ae8e1f08446a5823e47e0d14ae42235227fcb3ac31da3606caa1ac768ee295e9009e42821c2d851e1ed09e27c2bcaf44ef851d95e4291f9166c4108a8f6c2b6847a51b10f62552965181018c148446b3e3bd68decfdd508a82696473ed9a3d70bb9152ea47f4080c60afc04fc37e3966142a35728ff857f025b1c655fa351f8b918ee1ad68d47e19036c99428747fc2bf813f8558411737a3a6ce89efe13d145791a8be723f520411fd0afa23020c0ff013f08ff1f45eb8863ae9181061b4571184ba02c23fe778584f720fd09530fc8f7f0b4aa) (branch 13 0xaa47a01847b049b5a351fd0afa04fa230203027e0afc23fc7deb46a3020c368a1ec88b9bf968f4004d0010ce33b46a3fa15f409f41fd02030afa75d68d47fc09fe1ff82032bf468ec65a3fe0ffc1018979bf05f3c79c5c671bdd962a86c013662b66e56fc57391654471722eb8c6e557c64efe37321164ce1537a3a68715ae851f0446b26c3c2339b0894a3427f87feeb9740ff105d50a3036e811473dfec7e8a09e52b18551c8491cfe9bd5c8d3147eae611eb65f18b94aa3e29088d655420f91d831a24a4223591277c33abf3f68d3d9b147a51b12093c460c60a422ceac75a34f60b7a20fd707c9ff43c18c15f86fc64cc2b67727a7e803cfb2b46b0de946d83bc2cafe1fa00f061feac45cdae25b3d47f43c460c74d04fc1ff8accf58b3d47a02d1a57d0f11831c7caf96717dd962086c056cd97e7d2ac84d4dc628a1b5c36c168d3d2b540c931acc22528d3c080cb3c60f909239b469e042c6844a518333ada2d94a34f4e0f11850c264a46b30b7d68d3d383c616c0ff0df8ef0aed1a70796716527a788c0dcf4e70724e2fbb274d0d807b3131dfe2aa46b3671611293c28ceaa9ec225294383c4614041831468446b3facd6114a1c1e14306c23fc04fc0ff0df80fce7e76727e1706eec84b86c03d9826cc8f660b19d4d2d8d08921c1e230a02031127a8d29088d66c6844e0f0a020879ebca79c3c4728e41c2eb1a487 (0x88c080cb0a12250f1185010180 <<< 3992)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f50249d4d289b219c9a274c981d1e4f259697959994225259924b5854908f518e261c1b538c8d8b918a938956572055234e868587845a8388828117, 0x50085040206018303828481, 0x90a088907880487050686008503848382028101, 0x103090b0887078606858405830482028881, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 8 (branch 4 (branch 2 (branch 1 0xef7dea0b50e293f2f54ba26abb54fd7f6a1b7aced54dfdaab3e20ceb01bd4faad15deb36b5ba02eb3bd3873c5c2757c0c5ebe31be33b5e1d71807037696f81636a018daa6e8e776d81207805e26e27e4281a1b98b64010df0db17254fcbd53689eaed5475fda9b3b5557f6aecf8853ac16f55eaf4597addae6f80facef5e24f180bd5f0517b18c6f9076c44ae32120876902078da90a36ac68e776e81608c04f13f15f21c108098b6c03004374589a1f9a56bf1aa33fae3f6d7aa62fd71744cc3a63f6de6d7edaef345f3345d78c5b7e2b97e2dbf9426dfa93b59053415ca45cbd203b55b57cee0213c57c59cb721b16e404180a29530fe155a76af6b39dc378b38b79118828501c5701fc38d94fe1c6e80ff31aa03f871f55745cf8ba559d1d3bc7e1704facc309aa2f7e40e9b18c6b8b885f1d54efe1572ee5a2f25d16cedc44578bf8c39091d8888a8d0dbd42b4f5b8772f17a76c36c79dc6483c63c65c9162323c108af0fe58c6b609fd58e8cb290224122dd01fa67463f8fb1cb1efc58eef363c6111e2c61be039328d3891e881f5453e03cc7ac67e3561fcb18fe3ff64da808ecfb7b06e984f5b34d31f8d24b8286e66efb6a023bb8b047a8a7db5ab18f5c3eda80c6bc3ad2c80eb4fb6a03103e81eab0fb6a031ae9ea9b50124c5ba33a6fe29e9eb30bf4f6ba54edecb51855852af51873adb9bd77af6eed185ecb6cc 0x7eb39babda377119e3525d5f3750d17b68c6f9576d9ba88d71bb751182bda5b9291b64dd4346d7b724e396ef8ddb92505a0678bdbab8cdb9e5b91e0ac1262dc8b046068e9df97aa7d1755daafebfb61676acafed9d9f1253ac8b7b2f67a34bdaedb0d04facef5e5278dcaf57c4a2f7118df2eedc14fce392905fb48f05a36c0946d98d1cee2c15831049e2ee2fe49c178198b741181e058b13a7e682bf1ab6feb8d33e5d7ab5c9fa57ea306e74611191d6eeb2dfa57e88cfe3353d7fc57717abb7b0efe02b11733d97e3433dfa5a6c78e56ba36d251db7db8e7726944bbc71c73c98624d289682f14b487f16ba76df6e39dcbbc71c73c9862512d05e3dad3d8e96e7474c7e5b8b3ee257259a9b8bdf927d130967ab4dfb1bc6bdf1d96db9d5d5986e6132f1cf1df259329a62593298825d4374f7363a8d7be3b30dbbd3b79b7bcee6938f1ef1f72653ac4ca6e0e450ea1fc5e4af7738f1ef1f727589b4e453013407f1d337a8eb789fa7b5e8f6271f7b4f47fd203fae89d18d901fa7a3efa67f1b2d2cdbbcd8f48b3cf1fc4f454ff7f1d78f4002ebb52063c9f501893eea013c1578f4062ee9a71dd09e04e05e5094462871361fc7d22f79a9fa71dfc1d38df8f480fc6b09bf8ecc09a79ea1624ba25a0fc223453f8c9ba625bebc2937a49bd718fcd496ccb30eb19fc71aa7b3f8e3d69fc67989ffaaa33f8e3f32c4b44ddf24) (branch 3 0x934f286ee5610210fa8a7c93bc7db127a49b5631eb87c924d8fb726c6bc3ad2c80f9249a79893faaa9f269e624feaec3f137d5d3dd1249a86c7f1a30f6686c4b46ad3f53bd8bcb30cfb33c5fc93a7700f574d635d501d6046e9e7fba06e7fa40fe58512f4a07693ca33b57b7f1dd193cf1f9fa40ae083ea03c9f5014762693ea028c8507a3a2bdf91ff972f4ec06c473b9e51de08e09e52189e4fc23c49d4d2cc2a91abc2cda9a0b126dfd3b5db7fcee79e3fe00e4fb1160f456b837f27e6c13e279b27dbf1f8aef34c6fc5d11626a7eaedc8448bb7e57f57693cec06c473ba3bc11c13ca4313c9f84789a9fabaa85428fc697e9fb004640779a6876bdee11ecc4ff6113a762b62e3ba53c168f5c188ef28ea5b13ea3a90a4c25458221fc44e7e7c521c849dcfe22b3f3e292d62a1fc7845c52947eb349233f8e3608dfa85eb8674aec38a5296c94fd22c5f314a66c3f8eac3f88bce36e1dd33b0e294a6b58bdf9e3a38f38f9087a488be926c53d5064a7f1c4e4748cfc51faca7e7e39f23df138c8f61fc71c8443f8f3f39089cefe3fddf9f19bbf8727cb4a77e94fcaf529c888b89c52be1412114e9f4a635cde94fc52baba7bdc246a259298a82a2a5606587e378bfe24b393b3abb59d5e16773614d949f056bcee2dcd429f58ef742fd0e157ba04e8b1286408d986dc090ca7480538ae03a4f86b8e453c98ebefe1af5810 0xb1dba8a8aa9bc52871c08acf2695350d8a8aaa9a51553408e8a77ff23b4c827d7a76190eb65d0de7743559e17e1ae50d5962694351615a24a18a9adee6ce97ae99bbe8c9d4529c2bc2c91a6c2bdb2a365514912efeaee9ea650c827d7a4d286ec36cbf3b9a559e17e1ae50d5962694351615a32a09535bf76344ddf4689872b5a9fc9d9cbbbf2f89a5128a450ef7ec09abb364dc17a1f22521d69d86d97e77435b3f959e25e17e5598a1a88a2521d22c36458953c2a8b706ea9387152845720c73bc9cf9cbce562a8d74f2b617d8f3f3f2f8ab32176fe38f495bf16ceb2d4254fe26b39b9babc66b739ce61f371de7e16fab0119b794e6eb6f0f70ff2bcc5655c4fab6aec52021face466dee3dd6f96eb7e1fe22072bec56d5d6b9017a2438654f3d89fe62bcd67e1f5967c74a6a2b54b2c9a7f1c6934773eb6f7e6618e530e79b5b63361fc7d3e5eebdd5e99467d598c9267e359fdfb3b1e7d8881b3e7e36220ed110b2c22beb402d02c88809fb3a94411716804a4654fd9d9f445c64c3e6ab56a5223269fc7a63d262cf6b15feb30fa8b712e991df8b8a8b9407f1ddf19bbf77a6c4b35d97c98af3bcbe94fca3721dd79c890b8a629aa8a27071953f1930f59ae2bdd5d3d6f7f10282a5e632f2c3f77af31934f1abcc7fdfc53e23dc3be4d4a7a10eab0953592dd1101a6b6a882b11cde679a510be58d7d7efac7722c3402d)) (branch 6 (branch 5 0x2c52be93d515a0193be4dc9107d2887f72780d00f1113888bc8b80d04b42316805a0e32a20d4d4f9372fdcad75b7c9b12f1d5b6f93529ac169ac95f44f3b7279817f711078887c8bf82ff341314ad81054ac26808ad727cdaaaa7b155f8478a673be8af4f8e53272d57e6789f26a5397c98ee4f7ccadf26c64d93285eaec463a824f9e5b1983467ef3088cfdf51bca6316ca4551da0343e796c661119fba56edcc5b360477210654f1a90acb1926b53e90c66c3e84ae327f4c75e5a7d258c919f8cc0f7d29efe397c98f7f1efda895b2a7e88b8c98075f4a63a2cf935294d7215e6e9f65184d9bc82042c4452be937e925e9df4d53e2f03ca0314dccd74d3fcc64dbf4fc6886fc68ef93529e49fd47adbe4d4a798d53ade052d8f5dbe9cc6a95be96c7e94c6aef935294d49fd724f009fd452b604dd829a78a26a53cc68dbc613529e6344f77e3f26a531aa9f3cb6282cfc627e1163e798ffae1f3cb6282c4ffc65a7a53cc69953c01e63f4863efc9a94a6a1b3c16ea1befa72c74abce927f40548a5ba89f463941285751ff4c106df93711fa1d1594fe3505613de36fb6a4d4a53545774685386818e9df4a57e1050aa283f92504aa15a7db5abe34d88575a7db54a62175163b5f4d4064efb6a9aa4372b8d5f16dc0020272a1caaadea5b58b6e80f56dac68a7db5abe2dbb05787ad6d5398b6ec1553edaa6b113bad8bd051 0x477db526ef1eb433525bd6b6a94c7d8b6a94c6ba75eb30ebdf6d49a94c5b7012bebdc36a9ac7dd36a94c5b760aa80d7db58b6e80ae9577db54a5358b6e0257d654fb6a9ac69dbedac4bd596fb6b16dd82befb6a4d4a53d8b6e627c50a93edaa7abd116dd824b7db54a53d5e88e51df6d53d5e88f5b0f4660847b06d50a22dbb05ac597149ddfdce0b393ae5fa977ccf72698974cbd6dfb9c1cbd7cc4bb74b136dfba72f2f9bbf97d3fbf59d0dff97d7d4fdf8d36fc6e71fbbf95d6be7577cc3da5f739dc9d626534f5b7e575af5f3132cdb7e5eb9bbfae9fdface86f4dbf1b9d0abffc9dfdf8fb80b94162693b1affbf1df1f727589a8addffe4fbc4ebf8cdffcbe8920d7577b9d8beeff2fbdf72758cddfcbe9fa6df8e2fb4fd966059967e17d9c08a0acf55c931f8d56fb2cfd2374b1d766c8a66a9bf1b92fd3f2ecc0b1767e17ce445052fd5725d7e355be5d9fa47aec7ea99aa6fc74dd6aadfd71b9e8bd007e7f47f163e6892f405f8ec1e3fe608ca75d03450d456eff975b1d12c5b1d7fcc96e087be2d8a1b4dff992dc10f7c5b1436e8bf99744b16c6892ff94bd1eb3d6520ef5d15a25fb29d63671eab9ab7d963c098ff9aca84eecfc5dff2ea13b97c0fe6a13bff37742eb830afb2a13142faa25adfe84c50b32aec7fcd658ddff2ec517accb1ff36377fe35f0f1553f1bad8fadbf9980f11aa2bd866c6efeb61e2a8) (branch 7 0xafc6e9faab7fc6d60dae771aff286c43ca26ae9456946763363c87dec822a9c90f9e0fe5398a2a8ca5c27b677f3710d145699d0eed5b7f3710d1457c363a4391f4efd270a2c7ca33377d19ab445eaec046bad4efd5da068b1f28ad9b7eae8cddf01ab4aec146aa77fe3955e3e818f8442515fcbbb58b1f365ff52bd109a77d7cfe580d5403bfd21aaa46bf1239fe753a7f74b3d26dbf486aabf1a3bfcc6ab7f5c6e962996087636eaf4f9b8ab2bb000cfefef9f0b5b7ee2c7c85423c439ff21845ff9b9dc87631a354df21a08bff175b9dfe434d6f4dfe43dcc5f706e6e9a11bff21a08bff17776dea3cc4517f90f7317dc0bbbd3bb7767d1df2fb35d34111badd6c4a28ebf7e8ef977bfd1eb62d15f03175b1918b53134bbaaaeeff32bc5685d2afe62122233277f6ac87cf16f22310921d35bf74d8ce5d237f1572ade62122374553ffc55ed690f9e2fe466212234ab17ddfe65b87cc44755ba7f997e2c86e957a4c448a320f74efe75fcc46648afc73f4fe3a698bd17ff362436cb59253a33bff6dc299a66df444fc256edba33571ab98934b2616ded6891445fdb77e9f48d325a047469afff3b72d5cc4b2dbf2dbd2657ff85bf312cdcdc551ffc5c98ae62616df5152e5d76ba4b4b75781ba46f96ace15b7d985a9b74944c7c222db944fae91b5a946da5ffb6adb853fa1beae522225930e7fdb5c2de25921c4376d6a91 0x445fe56f12cd3259e825d7fa77e7f6ade2596ddda48afe16f12ce5251efad6ad16714ab5aa6aca0bdc937fb6e111c2d55178bf7e247e417a2adf23aa30b723e6008f982bf12cc997f0b7bf12cb6e846dcc6dd41277f0efc483477e3d72ba46fb6efc477e6dd25123f247281e23d7c586d6e8aebff6df4911f4936ef1123f2dad174cae92d23d36ec1d550bdfedbbf6aba22b277eece34751259e8ee5dcfdb56dc223857d9ee9df23a6afc48eed477db58f39ff6d48edd753bfc3eed7cdc7397d1dfde36b70d3a8088927d49448e114c28b6fcdb3ca12dc93596d4855435845407bd439bfc37bbd3d0a5a7acd44068b5fd1df738baaead9b4ad1fe777f2f92c9af7a347f476ad9fcae6dc13e7f476ae5fe76f1fcbe43e373acc2f7a390e2f59b78560c73fa3bdb073efcef1b9bdf1288c6f8b075dae0fe38cc3817b48905e0f43ded61587f9dc9c1b82501af7c580472dd0620580d73b27dfc37bbd4d0b1a7adda2e7f29df738ceaeada34ad9fe777f15c96557bd1b3f97ed5c3f8ca6dc95e7f2fdabc7f9dbe7f1bc87e76759b5ef478245eb76f8bc1be7f2fdee049f067b8ecdefc9c4637c941e76cc4f8e341209769160c42143ded69787f9dcac1d827022f7c5a1c72041b825022e54a53f5c13e84ca1704de74bd656b481c86b9d565bf34e5bfae35f2e4d1df7f3a9942cd6fe50b7f7a76fb962e4fe5c0334100bfb4a6829))) (branch 12 (branch 10 (branch 9 0xf04e01cfaf2adbe1b3e72dc7f4e56cd3f97008ae9705e7d7966df0d71fd3932c4f809277120977ad0171f5e4ad3f39b4ffece238272f0ffa4aa5d7bdb97f9dcaa617be392ef2552e985cfce6d939ffeddd5e6bfb7deffbc40fbc7ef27bcbef0b1b9009d3813c2ee853a7ee3dec1c067f1be7f9d87f10578c7224a2f385530a1c212f7c06ddf3cfcaf18e3d285c55309d8425cca9fc0d93b534bdedf3fcee553abdf1f72553ab9661fedce55df9ded8f6ee5ced87f036c56b77be36e4aae75c3fdb1ed972e766c9d69efbf7bfff606956256b0524a75a7284b95f7e770fe79732cb4be9c3bcfb44fc3b524a60eecdb49d5bf4ea0f49c851271e831ddbb2febd2765fd9ce93b57ff9c0eafac27ec1638787206edddfd288a2af7b0aff3ba1288bdf02f284a22e13e7ccb01eff6c7b739db03b1561fed8f6c9c9203ee60a494cb2adf6fcecb9f8e993073c2db93e5e0ec117828e2173ed1f73053b524a76a5384ddf9d93cebbfedc9f2f045c92fe526b8779f68c0fb76e93aba654abbb7654a7fb75797703fdb9dec2638272f04e5c82b9ef848ecbf595ee63df92927af6c5e38e39484aae7b6ff613193fbf05d85472f37091d97e5fafb3c8dfe09f17ba4af7c14ddf3cfcdf24f1b525729efce79d8544dc6ef7c79ca4a6d730528dbde6098079735d7dd69f985464f49ed72539732c3fd856498e5ca654f15cb9361f93f5f6a4d 0xdfcfd7dfc7bf6a69f73afc9d95307e0e4aeedd952417a6c3c64ea1390dfadef4df3db06a3be852e21613ddf8e0c53790be90a6f1da7b6285d3f43df485f5dada0fec4349d4532a538cdd83a4ea699528a7298a7ae78d9dcfa2946db9e5094d7a8ef3fbb41651ce1ee7d5095183bb749d4d24ea699527f76ea618c449d951ce39f934f284a6bba2c178f707942535ed8ee91196f44e2b899d477c9a79ddc7fc426aef93509730524b25e15961212a1f3272da035ba892959bf5dd3a122bae356275cefa812964075c68a758ab45d1d60e4cfcbbafdba47eaf0ebf3fed219e8b49d5f3bf5691cf45acba8ecfb3b2eb43374664e021466522a153fe66564902418ccb8341acca89bd9634bfdacf2693d2497f9db37fbd9226925fe514e545732ffd5da5fe76cdfef6d092ff28a724d734ff3f073955fee7edfdcaf297fb6e65ff72567bfe76fe1f5f0f9cfb9feda75f72cb7f3dccb6cabb69fc3d2e684bc9b965bee6453effcf7f4539a7b618246b2dfcf737ed8658e99fd877e7f4a579fdbc1425f449dfb61fb6e60918973e92f2c4ddf97f9732fe7ea6d5ea7cfed6b2fcff9eefede0a75bff0509338a2845bcf9ff2ec90f3113c86eaffbbfb4bcecee0a4be559729e9bbfbf6eaf817bbcfede7d79ff3dcedd83a4ea6b6d2a3517cfed83859fbf6c37b78246f2f2f7eff380f3cf3e63bfddfe727194f8b76573c1d049d1987a12) (branch 11 0xdd079ec9dbb9fff0039e1a175fe5c966e3afff0673772e6574989af822bb9e7cf4619e8bfcb9d7fe7a35f2e4d7ee07bfe75430b08a9693ce5b6eea7bf6d4353286e4e768aa3bae7477eda86e4e5f50cad8afe0a61e0a5fbee3fad24e8dbcba7104d850c2cc692d021b9eca5bea0a7654f19afa76a4734d197d41714bb4fd414ef6460cd2e1c49ec115a7e9de804b871e6affa7793c71f5378ab69ca761399a988504942407b296f576d3b522cb833ca1688ddb37b728cbf6efb8abcfee8dfff595c59ec115bfd65250e3cfdcccccc22c2a294a4a033971d8eb3e35c6e7a76e56b91205a4fa58a53aef57783b456617874528fc6c784661d1ec784666e3c363d40955af1e1e6e1bee15fe617fefe0c187af30cebb55cc7b098c8a30edd47e1f6eb7dbadf6ea7a7fffb776ec3b6c6d0c6c928dfa4f697f9ddfef77f971257bd09e379b8af7d82ec5fd09762fe847f47625b5a4c3f95c7bb8da6b7f138ed00df1b5189c79faa4b9ae8f7fe52e7f47624f5bfcecaa4e23f97c8aa4bddc5535bfcecebf8ae45725f60c4eeb495497b62f64d27f15618b7f477d27983949fc52e7f475f63e62f3716fad517b62f6556a98b7f2fdf60e5539fcbf5f63e62f98fa112dc8dfd6f7bf7f055ecbf5b1697f97d8f562d297d796fa5f2e7637bba8fb225f3025ab8b17cfd2f973b7495811e927e173e18bd3f49e5b95ce71256f85c5ef622293 0xf8b9f8fe8e495717f9c7ba4a98a942aa8ebdb03cddfba62a90aaa3af6c0f99463ba3af6c154e5cd0bba3e13dca4f74b51d7b6046ac1ec6c1542cd8bf8d2658eeaaa3af6c0b8ae76a1f74952d4c51d7b60c1f563b2b542ee94aa42973ec14e3ba3af6c1da2f7475ed8304da07aabbae7d3daaf5e2f74c5697b60ddbfe969475ed811b9f60dd33e9ed2dabf75c5ed2b9f5425f303843917ad50850ff18b14275d9dfa83645b72adab0dbf2f4b8fadbee4ddf456ad1f5b501beffedd74b2e3ef965bee501ffd8f4a76916ed115abf77f9a65972c0df1a12e8d0c7b42ad7efeb8731a13ebf7fa2a8afeba692181464930e398d09751a469e68ef907bfce3fa29f4f621d096383f89446ff9dfb1edcc3d2e2247f0dc60cd42fc6249ce5fbfedbfa29cb2df72ecbda3038a33da65ad0293fafe1a3bbaafcbfcb8a758b44258e7484078572c6d7fb58908d18bfcb79b905fe58181c79db1f176e9d5cb2ff73c690775cf97f971f465796b4a879b25afb9ad321e797d6dab1d3fb7dd63e5c46d494f535626efd05fd8f5238890c7a7aeaf6ecba5f3f46c2eecb49afb9fabf75cf973ee76ea7bbadff842b5f75bff98d5d885425d0dbd66ffcd63642785768e78d637260729efe6b947306c97f4b1b960a76a3947216030135e7093a36fb05bcd46cec4aa12c73a8b041b98b69ff79d11bee4b42fa625897d19f977e7f39da2b4fe5b92d0)) (branch 14 (branch 13 0xbe9fb10c84b1ce8d08e86907d6136fe9fb8ff2fe469cb178dc3faa2c6b846ce54cea36edd56de0d1926a228aee93f24fe5fe5cb4325c31f235295138538ef446715fcc51222d8bee4ebefe9efda5bafbfa7ad362fb939539d6a6a9c3db162df0e0b6fe8ebceb1f22fcdf5c58b16f4a9aa70b70f62828c0e3ba94fcb6372175d4e398f18be80b777f6ed2b6bd8a0a30382e4534fdbb31cd7bc7a5ec505181c1760ace6fcb9d6366d2e2645987edceb8c1377f371ada29fb628e0bb42df3ed183bb52ec29ebb0a7bb53a75e37f6ff3b8fa62fa926ddf400a30382e429f3e6514fdb9bf18a3039db0f8a3039361fb73a2959cdfb3e767e3a707382ec1d30f8ba0353ab90e3fa52cc3f6e75c1768f3bdfc736dada28e771cfdbefc9f8c5cab78fb76bedcc5df16d81cfe63d5fbdce3f8c5d8a5d13e38a2031e925d85ea5f8146071339f326efe6b1982ec0282ec0ad1d305c87f4a602f97e3b52ec3cee3fadac0e0b62fb998c65b743df565c17402653039e5c5c44c56d5d451cb4f0b9959f011edd77d1d2a2059d77e3eb80babbb220ebbd7beab442597f977221f68181f9bfb3a85345e77561ddfcee6fe5b1edc60726ef8a31e41859331d3397fe3ad7fb62e77745059a7fe2ecc282fa598f450bb331e8e58ace5131179dbc6effc62fb727f74d2e85705f4560ef8be1042fb295b6c60705f2182eba60519dc5d9b7fcb705f582 0x956724b6ba3bdcc37fadfc636364e9a382eba635d7486fb8c0a7dbfd6f33013b4eb1b9295df73ee306e9385dc2bfd3e22e729e14beff39f1766176c1471e7957f81766b7dba5cff633bb75df9c9ae22f3a988edcc3fec8ddd8d70df82c188debb76eaa49ef3e730ac8bce99525b773af151ce635575156e7962d4b7a9c5fa7cb488634928fd6b63d802ecd4619ea52af36ed122fca8c5b4984cabbba7db681a6376b6d01f0bf1fb6d050c6ec995d3d232c5de2daf52be429640b9dde8997fb450b848fbd7e2c1386e3174031ad33df5977ecc684fbfaf12793252651c1460705587215bf68dabfa13563c21a76afabdfc8026726523828c0e0b90c6454353f6d4ab1f304f354b981c7d92c269fb78d1f6c71339fd1ddc67ce5e758dca77bf65cecf47cacdc3c3177017291f1981c2b5d1b6fdb47d911c146072b3a9f47f42238e75a79f9910233f79c882bfd9ad01d36228c0e239a2207ed441172275a03b3c5d502e3382e474efdb17641460718da26a7c5f420a31b63fae1639f32aa7ed441173275a03b3d81ce987ed8a3039fb78e48b70536883fb51085c847f654ea1c340f23e2318ce23e45c137d1f398d9181c4a817f97f9f3183a0b5c3174731a111f6463643313637505d402e621f23e50b940f2375aa92618d985d9a5a626a2574a4b09aaee772845b58414f46ff47563e2741c147ce63db8e3198c09b19a561865) (branch 15 0xae2c4f56de57ebcb09b86c80547254abe8ab09986ec221f12da0115613490c21ead4e950c7c8bf23c27c77ac3563fb5d23e10b842ef48fbd4e7891a496a1236c47de9237a33ddd7fa636217623726651c1460711d156176975bf6bc9c1d235c247b98df2351ba4705181c47c81721f22c789e1ed153a91e9e47949e48cc73a5bc55b607261b6fdb7d92ba78eb691988f98e1be7f4769ff76d8baebbb8d8dcbbac6e42eba48c4481c63205c848c891e6fd24229f4900a3038fa2ba10649841848cc9a9f47f720be8414f048fe5f051caa9f3353f1727e2e246806071236014f153c9ffe37f94711fc8d7f35ed1f5c4ee37b62d1ed22c5d5091a09235c23e423ca47a211f31234b297246223e22408e3039cfd23111f105c4470511f22e33be8f9c2e723828e7d236e471c48cce86f7c5ce47051c7d1575be2fa8851c15aa1be2f93a711ff1639279f31206de50e27cdfc0f5a98cc3fc0bb323ecd628fad1974fc7454a9f1ad31408aff5a6a2aeb7f1ca7f4768a3da0aa43dce9b658dc85d75ddc1990f86d96372eecb2102eba7334dc03f0fba0aa44cdff17d148fe528535a0a9122cb1352afef12132cfa6ae9239fe51f6671b7f981c48d6c81029ef5851d487190fa639fd1491ee462523d14916c7a292275a94a3c8b235238c0e717fb115475214811c1439dad691574594833d621bf6e63d4c90a3c8784f290f7ab2ffc767 (0x3d1f492ac23ef43ce8007d28ff4c6c47e4e48e0a30388e8abb400df1d9c047d703ce6bfa207d7091ee640e40a1f105181c47c87c8ac0a7821d33091983e80724b7ba1d1f6471fd28fb24c1d3e3a91988f983e80141fd9081cfe8edfc08ee91fc8651c3fa907c448c41c718c817207c8c856f8ed188f98e3e8a906b1987d3c2ee83e6594f8e9c47d0091a01c17601f60f743e2246223e20e0a384791394f9b7ad4c7e1fe11f66ad97bdea0ae8badba0054c87d70fb25e0919475d233c8fe887d5dbdec9011f91d1574e40519a9307fe1f74474791e459626cffa423a451c707d6c2eb66d6f56651f91d15750600c2ef54f77e908e86e37db03d2491848fb6246f41c860e240c0e21a8eb0bbd596fa423a1a1e2060e30387a18c87c89a9ee9211d0d0c1ccadf48475c7f4a73ef47435231071202f42e40791ee07435c470a727728f1ae6deb531187f863662b137f73232b0bbd2a5e1f5c71af7363887c8eb0ba460ec7c3071c0e4596251def5969fa423a00183890384d4845585da9a6fa423a001838e1b848c817218c87c8142dcb3ca9cd9cdfcdbd6c9c3fc31b30bb3246cc0c0afa5614748800183890238c0e77be7e2ad800060e2408e0a15434828e8ab0bacf12e42e57e1b82e29cd9ddeedb162da3da45a542ec25c0906391795b9bb87e0388f36700 <<< 216)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x110c59a40804a243a3a14ba0299f9e559d1c231e9c9b9a585b9953565797504e9520511b4f93949296919890541d4c258e8d262421228b8a8c89284d8727521f8685845a88838f828117, 0x20685010084830504038281, 0x80907880387050686008504848382028101, 0x1030a000989880b8708860706858405830402828a81, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 15 (branch 7 (branch 3 (branch 1 0xefbefac23636993f6fb197d9ac67abcd1ac69a85aa06babcd9a080a5b72efbe9c3765db5beb63874cf57ecbbde8e14b8e5cfa3a33d9f37260dabba39c37444da6afe3a3a27a58985a5fc7b452e6eb885b26eafa18b6aef6775cfbb31eb24c2e8ee8e7986ed86366dcebac37bae1dbb4dd90c30cb136c7f13687d1ccec10c90ee87ee19dec6199d518ba618a1db0f5e5e43be1d10eb87d12658fd8cc4e0ae60ca4abca58ea963b7d8cfed1634d5e6ad635d42d9036d5e6ed4b7e5df744e1c32edae35b1cba67abf6585e8e54b9e5ce88e8d367cdd18b6aee8eb0dd5136babf8ecea9e97ab230b5ba63daa97576c42dd377744326d5ded2ed9f7865d66985d98239e61bd5df0cacdc1db587176c3bf69bba18e19e26dce989b53a2399deac50cd0c10e970d2fe30d0ec8c5eaeb864877c3f797d0c30ea876c3a2326647f7edb306d9db633f468dda4feff71e5f2e86c6719fd5270ec69c79743534a3fbb521ebbb59fdfc3d987bc372ea5eee567b43d7a71e728cfbe779ff9b27cfbe79db47f7a1eae879746d58fbd5d0f3559f7af35b36fc99f6f46b69b2894857ddfcc1fa6f99b5cdb319df2e85d6e1b30db8be5d8f2e85d50eb8de8fc99d59d54e6d336bc677cba9c35e1b317cbade5d10ea8aa03fce4cf1f976b699631e5d0ca03f3e1a70d78ba9e5d116407f5b4ca62c797432ab3abda75e5326f2c1bd30b5fe4d8ade60b2 (branch 2 0x1b3ab7983175bcffdb25dbd2ea77983295ee7fbb5a658caacf1aa60cf126d8cf19371836c9c1037efc9c356e260d6e56f9519518c9cc5d36266e8c3537561719ddeb0ac8e1d70ed8bbd61595e5856258e1921eed6e11ee5adcf2a3193a0ba6c6cdd66ed8cecae1db0ef8b12ccf2c4b1ac90cb1551fd7e6ac7ff28b96399407edf786de5031e7280fde951945ca62e73983fccaade503dce5d5d3943573073f963786ae9de1aaab274df9749d45e6ec964ddddd3297565dc591e595666bc7e5d275176533e1db0ef8b22ccf2cb10467e5270e3cbb62c6e47f545ec759558f2c8ef01f9625563cd72d1fc7993ac594ef0d5cc1b68ae57aa76df93be772c6ea78a637f7a0becdacfbcbbbc99d63daf1f973b99631e60b3eee58dc79fbb9c79fc147ddcb1b8f39510467d919639b26cf75e60c7e5cee658c7977709f6e58f67772c6eeee9639c599e5ddf06f47ddce3ce4ee8fbb5e9955cef01f96255735c47f9b203de1daf32c6aa33c336edefcba09e1eaee58d657977c32ed78fcb9dccb1cbbfca0a3eee7977fc1551063280764418fcb9eb2c72e8db28fbd58de595ab1f7abb9637977f84b17a8824a6de1a0929a4cdb3ede8828de8ae60ae60ae60753dffd54f7ffbd15cc1535c67d04f1bd17a9a9b539f3a7776a45539c13c67d04f154f1d5bbfb3d1be970cbba3a59f37777ed5dd1e61cdeaafe5a67a5a185e7dea97b85f2 0x6fac70d5b577ba35ce1f9b376f34c42ffcf30db99bfb5d60035c376d36686d89bbb4c4de98e319ddf0d90df0d2e1c30e98b5437431bcbba1a219a1df1dbbf6fb1bfdc2c74abcefac79a85ea07babcf9a97dcbbec7387ecbb6bfd6c01d33d5fb2def401481cb98e3a3a59f30401b5774070da226f357f02344f48130bcb347bbd20dae217c98563802dabbdd1ae7c301e824c211ba39e61b6c01b37e6bf4c3fb5c36ed36c80180589be3354ddd8e399c020121ba199c3a3be30e0d518b4c01436c3bde5dd0df0d10d70c71937c7f6c16c70e8e9d1df1e5deb336383bfaa52f63be3cb33bcb941d53bc7ddceef2158e1dd30f9685ddb96bdd1dcf4e3ce577ddeef0bcff9fd91df77bcedc7b83b9667966dab5f773cfbcf3fadeb7e4f7b6e3b7d39be4df719da96c70fb87ec5a96d796b86c8de8fc9ed5da329cdf26fb8ced4b6387dc3f62d4b6bcb5c36454f71f9621f3ef9be328bc79ffbeef8de5471e7f9407e53173bd5945ff7c3532ab7ab9feef712c76a3b5103f6fc9ff5b012b32028c69b7b3053078cedc8138078098b72de81bcb7a030050d3b5bfc780c8122a9829073d302661261719c11c05c06c415e405038048ae8fd3984985c6704701701b10579038048de036c07f9ab1fb7ae9e7c25bef8c79ff680fe3ce501fb794c5ccaadeaffeba77ab286e7fb858963b51da8ae9ed4574d81b7ed87d9d822707702702b1)) (branch 5 (branch 4 0x6425e41d0886dd803c788b7ec245ca45c698433153178ce10853817819885bc842130151b68ff3e2b9fd42f7e5c0aef4b2f943008e417cab768fcba58c79f038f3fca88233f2c7364b67f9831f9702b9538f36467e5673951fe9955cef015c07e58955cc12d1fe658df15c332effb51be3ddbeda82a14de7e44b1da8e7e032112dd00d127fdbf574413034efdb5fd6f48b21b7edfbb7d58fefdb71f6a6c86d517d9fbefd5d1bf5746c05fb0368a8ce60c83d662475af5f8beb90cf675e82ebdb5d83765aebd705dd63bb0ff6705ef7e411dbecefd39910ba0da9920b435e42e836a70b4351170481682e836b04c150b435c4150b43512790542d0d4420463b06df88706dff3a61cc8e0953993994c670d44604dc12c14c43510813791281188bb7c65459335546576f86688aefef6663939913c53992993c670d449c0ec13c44112791180d8aa1bf9d39cf1ce52edfe7ffff3fda3a3f612dd71437222b1475e73c3a6226adfb64b39c33269dfe1cca60ad312665a65f99c4914816705446b05c45c4451244e059e445158148db8fe648a5cbe54f22284c7f9febd98d7b3b28edc5272950dc947f2269aafb5ebb5ea52457e54f5e730096c8b45eaa9ccb8a54cc0a3c8a54e288aa2ee0c0950a560c89228e2248a22a8c3c892288b40bc644d1fb457a97ea6333260c45d18791445dcca95cfda318f22ed547f2309ebe45d12dc 0xac8a33f8f3913dfb0c6f33d7235c5f759bd530e234f22e8ca34c58fcf83183788d3c8bc6da3fcd947f518177a6d91be2fbace6724a63c8ba348db61c8ce60db454777ed1eb3ba9f92038f6ebef1114376c7c7f791d47d8b1fed8876631e40e3b467f78b963912dcb1e12d130df2ea3a47f86eeb40e2807912479889a3f8f399f47ed2071e500896e547ed13920bebe724a7224a0588980ff39c07ed20f941225b640654e7306f445280371b49efdea7ce4907d822286ed81c79ed8fe748e3553cb146f67c719639aa4294fe78e738bde761cdab1fbd4cbf9ce8fdaf3bd194376abb55943675650dbfcb9a6b6c376c4554530b6c76c450d9e33c59d1519e2a7130678608aa60fe6e29aa989cc377ff9d354c1db1d1ebf93f6ce0aa3b56bd76909d50bd7af690dd7921f75e7304911c1a0737c3c8ec6aaf1c913aad5e82d5aec8a80b8d48badb35764670b8b632246fed6648ec8cdc652854d0a85b34322e268c44bc46a26274428b7d1488d466e1188651085b8a1944216a2de5b54328842d42c2263b0cdf890c1a9cd0f344e33a21c22708ac50aa25e50d08888b0df5b75fe62eaf1bd155194cdb68aaecf0f2abc3b22265dfd8dbbf6e0139d34dd8cd0d343e33b7a867087c22716f510f2ec50b0868cf0c35fe7f536c7f5f900a6b894c1afbb93f2ed7d7cbab7cdfc806ab5680814481fcbb569bf40a9bea980201530334371) (branch 6 0xf3a15f4321b70870275f10240a90cf10ede812054df4010858c80c7ed21bafaa271e50aa21cd0c53bf69138f2886ac7a26d22baa3248de8bdd7e512a318b5e8ac79ed3b7f900dcb55a363f523d36921d523b6fa9249db7de49f9789c6b295534e6949a578969d28fa552bb84b249137148a26a55e51ca45135270948dca23f524d3b6f9253d54a4b52554e6959a5b99d2ae12c93f0c25d26e29352cf292526f6a126a5212b1124c9a9e949f095c25b14abca522a4aa3f692dd7d52faf24c71680bd4b6ebf29552ec567f1e772e573f692dd724bfe52aa59cd2c49cf4bda4c4bf94bbb5308fda4cf5d54f298529b5599c67ed25794a314d9f437ddcd495dfc933ad724d6f4de49cdab5d93bede5ddb1ca614ca9b62c7e5d2c63cb647ed3ee74f5b5d63cfdb35b1ca8fda7deb926b8bd7631c6a2df7925396c5328bb9c07ed3ef2d8ef30658dbdfbd4fbef0c79b8a1b9177b63fbd39639766bae33c7ed798a8f6c6bae529b563f7a9936f0d8bd4f2ec73a3f6bcc567b6a1beee7c75ea5011231faf5f9f8be8bbbcc19622940ce78aa9dcc26bfed81088a185636d32eaffbff8a1b2ef239d3096fb4b240f6d8699a9fb7643f43c2037b2578e454776dd5e4d7b69c4546c45cef2114e13c9484dc612a86532e2da8e2947969e02016d4714529d88bbed2d369e04d1734ae33bce0251c25709ac532f2d3f022a12919e01ebed2ebc 0xa60d7e7ed32d3d0254ebef0bbc2c14c0237da5a917b6eaa4aedbabc9afd939c0a1154d3cea6d3cc0bf69839a7b99de7a3cf64eb84f26e309c4cb8a514dbcb4ff88a528a2a9afd80a13b15038fa0d403d909d0d3ca12901e08347a3794efa1591ffc8f39c99c96acf5f42bced3f1f696481e8b8ff2d3d0100e7afb4bcb4f408ae765016d5a68881b63e8c6481e8e8464f642748c2036da167f436116837141a8a7946520141a8450b15a111f463b50a9d57a12b6a193aaf9f08bc233145bca33e2423b660d53c215454668526a7a1859c7916f08a4753e2ce3c8b7f9b68fa3d4037a3b9485202b3b3e97794bf84519f4bbcedefb4b240f4c4548bd577280514e78fb4bcc543aebed2c9b3f5ebf3f75ebadee6cf80ad28ab1207edeed4c11cdb02b39bf78a9dbdab439080de8743e37fc5d3080471e5a7c857c900b6a38f621bf99dfd1161753a29c23308fc514a39e4714528b8df1f6942ea769e260660ee238f21700b115dfe831a7d31e42dae1bef169e663cbaa2bef80ad28ab132f1598299da7cb0d78198ba7c1e216f2d3c215e13aa20d7c0569455dbd3e1970d78ba780ea7969f8857e279164ab7b28c38f3035bbe3ab63292071e5b22c9dbe30a69c794d46dc7c29067a7996bf16a280e581756d988a78e9628b1c77c056945515f269f201e74e03cc69e034f902fb61f701f174fa3a7d819e5a7e015f805784d3c26c8))) (branch 11 (branch 9 (branch 8 0xddf63e02b4a2acf80f8178ba78014f2d3f10afc40d15ddf015a51567c07c0bc5d3fe053cb4e400af40068ac396ef8db8ba799ced6a8f8428750ca01e50f086896bfce7af893c83686c581e3e22a31763a84a6f5fa85a6f5fbc8ac413063ca329d9410853bd1f11518bb1ed89631e519c2ae13e22a317638f28cf8ab9d3e22e3cc126a7c45c79804a3e22a31763a85a6f5ed3fb63ca33e0767c014e7678b11518e3ca33e2de74f1822a31c7946740de4d4f8a22cf2958ce4753e288b3ce709f1479b077829cefefffb62286de9ae8de9dbd493f80ad28aaeb772bfb521900339d2db0eb9861d08d8afe2a7969f215f275f90a3dbbeeb45203e816b1de887cbaf99ab11600ea0d7bf63cee123f1520b58f2eb6bc7c16b1e40f77d3a2b7abf8f3fc79f82c6588bb7a22eae88aefeff0eb96fe7386f69aff9821bf9dfcd73b32545dfddd7c213397882fae61c40de591add63e02e5f8f3bc57c05878f2c31063e02e77e3cb26d7357c2639f72e7e131584df015a5fe203e5cc01abe02b4aeb71e6cb9fd7c056971e7f64ab7b40fbce5d061f57b380ad2e3cff296afa05e72c4177d0486b143736433a2bb349dbfcd93b7c7de72e83be02b4a2ae5f8f2d3c2b0557c05694550d8c7969f8b21a55be32f365df1f469ed673da1bf9ca872c3b94edf19538f3977c056945575a03e5880f0007cb969f8057e075fc1be3dc8056971e6bd3 0x1d02c56e91f015a51571e5a7e282ef80ad28ab8f2d3900fa2096efa09e7b495dfe72c7c45462ec419bd4dee69e172270838088de8f88b1434b1cfc45e7f5d8cf413b6595d1f11518c50d2c730427c45463cbaa209d3e22f3649a9f1179b28f88a8c5d8833c89f820fc3d9c45e7fbb5b3e22a31e6b9d3e22a31e40f6ca6286ce68ed864d6e8ce2f5765f2eed817f2def82f8a1bfbc9299e338bf6d015a5155d689379d7450d9539539dfbc9291519cd1bca2e73457306730654cba286e7edf40f2c12d700f0c119b8bb5536488bdfbd8db7414defb2fcaede72648db7edbf2beff7783941395efaef1760bf5531515feef872b27267aae55a2a20a5922b956824e6105898a8ae982e6e62a3552d75639912edb745459222ecf505f94e5bdec917bdba01222a3552c54d74cf55ddb6f6458ab7a7b73d5aa236672c2c96bfbee72753cec789d89c3de1f31625ade591675aa25fffdb73abb6763acf878c3de2d4f2c4b22cf128bfcf873c3ae2c8f2c517faf5749cc574feaeaba9cdd66f18cecee1e30f78b53cb2433c6cff5e9cdd66f18cecee1e30f78b53cb2433c55ffd7e7dd7971e3fff2e3c6d60d7e4f052e7c3de1f316b79675aa253c6dbbfcc9e3c1afdb7b9f0f987fc5b9e5a96b8db77f9dbdfbfd6f7f94a5dbf2e3c60950a76b2fb5f7c94a5f2e3c65fbebfcb8f1ee7fb5fc801e7684dabaf51aa8e8161e208f2de81a0) (branch 10 0x8cbfee5b613676f6cf4ed0bb575ea3551d03620af2068220aca2fec4f40d882bc82b5cd7fc79b279bfd773b606cd9169f76ebedef35c939fe65fb75f0379ae49cff32abfcb8f1b5b35f900297b0263cb7a06ca78800382a3791a6ff3209ecd7f50765e85d8231e41907600ee0bade469bfccb566bfa8433609e421a44dafdcadcea159b9bd4439772ddc00965ff72b73b8ae090dd30f96efd025d9fdff3beffccbb3e945ff7f87cff971e37faeddb28aee0bfdc57c790972e63893a565ab5fb95b9e9e5be25ff6740ddff9068ff2e3c65afb73d3ccaeb5ce1bfcd973aa26d76bfbfd772b7210f20b12ffb95b90879058fdfebb7210f2e3c7f55410f2e3c42364f02bedc843cb8f1058a75cf5fe5b9b3ad7f7edcf20bc697fdb9e417f467dcaaff2e3c7ee56e7971e31bc3b5eaddb007fb04d55d4c0d9869877be731406832f7c701f103419e416025c826ff6eed9c79de5421d977fb4a6e3cf6819677cd41b7fb67fc81ee5a6d8caeff694de6c8eed03b7bfdbbb6415e4176ad3b23b40f6cd53dea9d65dbf6cd4fdbf0f971e395dfb207971e3db32cd99dbdf6d7971e3569d9e12cf6cefd2eedd6759db34ffdba5dcfbf37d63cb8f1cb7f940f3bdfbf76ccbac01b2af67f6bbf72e3c72e9ff2ee6ccef2a10e7904d6fb36b6b6b6b6fb3d43777fdba41cf3da41bf5ef6ae82a5ceddc7906425afbf7fdb330ef7c702b10979067 0xb490366bfb03f681c7906653c6f3c76cbddb577549bf5abdfd3a87a7fedc0aea15815bd47c2779094176beff6e9763cbdffb2e618cb5f057a7b40f329e21ef3c5973e8ed97bb6acd5b19e9ffb74bb9ffed72fc7971e396bf2cf32eed9df74ffce5aff32cefd6753afbf8f2e3c650fdb5aba5d6af7f4a7372ebff3dbafc1506797bb6aef8d9ff6c5ff3ee1cb8f1df7f7cf20afeaaaab019e5c78836f5d7dfbf97732d41a65a056bee9e9ff2e3c6ae7654b56ad11db32eebeb975734c13af667d7fd74bb575b7b062c953ebaddfd9dd6cde0edabfebb6ef54b35b79ac07833b62affaedddb57f6f55d04c75d704c7d6cb51bb00aed763743fdf0568555d31602bdf1c0c0971014250b79094298bbf7c152299fc662def9cc6052f7c702f101429e4250b5eeedd7efe55f3bcd32adbe25337e601ef8e016202f2deca2b7ffd2019fc6609ef9cc500af7c700b101796f425dc00b87fbe0a629ef8e05e202853c84bb01777f15d7c56b16cfb8f212852eddeddf98a7be38178853c84b1457f1e7b676f75f77f7ecfd331e65dbceb2c6bc3eeededc50bee17fbfbe331e42d7bf633f3a11915daac67f2bdf54c7aacce2affb767159577fbcd3b354c602f6e8a1b39ab55fb676ce6abfff70ecee7bc8bfeef3fbfde69cbf3eaa63cbea838c7b4bd1ebbbfbfb44258b647110790f441ec437e2ba29d6645ef8e096222f220c557e645ef8)) (branch 13 (branch 12 0xe096222f220ca66fdb23db3da071e44165e507ed70acbbb201128aafff302f7c704310f790077da4ebb4f492aee035c5feff590c790f779ade452cbd3fd5ccbc2ee20d356c8f699b90f441ebfe714cfd3397baf7f6eeeca222b8bfb2ffdafcef35bf867e734ef6ee9fe3ceca2619ff065fda28afb3e5472e3c739a9d119731d6aeff6cf5f668d134bba6ff5599c533edefce2afd9f88cfedd5d3974567157fbc2dfe715bc913ddbffc5f9c55ef7bc47bed1b48aae576b0b253fb2f183b85a9bb076445ea3610e43bc9da87bd9bb7d97eed64197eec790f62abf8f2cbd119798cbd822efe3cbd6befb2fd0cbf463cc154a66ff5201dd499720bb40f21e877887729dbacbf4076f481432b28a83ffd5bb1e5dab2b5ed0b5da7a42532fc10370ba7f0effadf965cb68bbfcd7d5cd61910839fecbc665e10770b60de43b9418b9deddfd63790c43bf6afbecbf132fc5cb2f327ebfb2f5ee59ff665fd997b8748f44f9fd7dfe42ea31aeb5b905405697b9b27fb3f21d087709d1c2bcf5994e5d1e21de2d2fbd3a3b4747fbdcca72e3c43bc5b9fb3f72743781695717376b29cb8f1016befb3f720ec92e59f99074a529a76cae0efb3f727464972cae7afb3e2adcef15fe6ca9d1bb33fd9fa63a10ee9dcc5df67c4b397bae86cf8333fdd087766e6cf86e980e5b3c3e1d924e8c92e5c78ba3c43bc6362248420cbc5cb1b23b1752c28 0x12eb5f546cac12fa42e5fc85d3eaefad17ffd6d46fa35d6d947c6db6d7a85c5d5a723bdc9d53a9eb410137d83aceb3b2992a7fa82c609764f82e9b3cf8d9c70b81b2db25825d536c19f1e61b6733939796e049b841bb2a00d4031783e8202912723be4c1076465db5b698236113e339c5f3644137491391dd091c57264c434e477428e94f8cca9c5f3858527a40604d37482068843cca34c08c00e9c8ea9eabee9d069f6a15d1398493743b227138e61b6407c08b36d06f0c3e8343b3698440943a60dcda9861a60f8cec10210270d90e94de1a9d700b18baa00a0061d90e949a356feb6b37d1b2b6da3e36dc6bd42e4714ef7a75cea7dd37f83aceb3b2992a055058c32c13807fb38e0d29ba72e38a7786e9b61cf8f30dbb99c9c6b2dc193708760f0804d0145e21a080a489c5fbe4c12608cbb6b8d30c6c267c6738779b2249ba499c5fba143872932a25a717ee858160f8cc31c3bce17059e9028154dd20c3e210d320d9027005a717ea9f6beead059f6b16d0f984a00c3044e1f1cc36e81181366e20be187f05860da6210290ea83736b6986c83e33b0c09407c3743a93786b76404462eb80680286087524b1ae3f1b65d2967a26ce7f39bc36e2eb5d89206c77ef36fba52cfc872e2737871c5d8b024db1dfcfb5c9b75fd739704deef9326d8fba93d136c15d0a0f0734ba38ddd8b0247569ef9638bbeeb4e5c6ce24393) (branch 14 0x953947e3e7cea5d8ea82762734a191d9a7be6577dd6b03d243939b5b23fcc7752ec585230ed9af718eec49f2650df21ef96debf1bed181ff55ab8102fd3881c3a76181330780c05b4db16e4dcc39f19db1058064de1f716e40a1b127bed0ffd41e7d986fa07d008de274e8bba1037491f244849f7e535e81f2b4969cf889493cb8acc25b862a33b6f6d3585391c36333c343130fe2fb389b8e2288ab329e586b7be063be3ef97be712f0c19f3633b38bd8bc89409ed24fedda0ba1fa46e4151683732fc301fe870ef83d3e3335f6ed05d0fd1a917d23720a8a40c40b26f041d3e38fc4645643f44204e03d266423fb4883b8946988732982b4c41114dcc89f19c45148104de08e227020932a3f44ddd8c487278dd8477e8e6485d5abd053e3388a6f05311144d26947e99b9923e3388a6f04b11149051f9cde09622293f1fc95053caddc0bb716812dd3116271345537826e9f1c7e25a2492a27bf014c1fb17dd22cb7702ee9dfe926ad693b7f490ee899d5dd3d72eebb423a7e8bd8fc1dd27f6f9e884fdd3812ec0cee98831e423b769f98411249716c0bba745d0741da745da7441b5945546c2ffa0c47b3eaf39f5a194dd297f17da4d4f3374c5d194dccd0ba7c6717469194de0d0c388ba308ca469d3ccc8c6ff0d686d374e77745d88ca4d28118b28fe94dd39dd56956248a03fa62eab125dabd8fe7d9e0fedff9c2ac25 0xd8d311633ab54c1dfd351adfd0e27f9e2eed3bfab5a4eda484144f3b775d8c482fa7e8ca8fe94e9d65448a03e43fd1bf31f867f625d8cea8b1b4f6fd18f9f89c59d7486d1dffd9c32e54e917145ba77391b92794f93ff20ce9fa2ec675458d31663cfe94fcfcc328ea4b901a240ed3b3c6783985a76fe727334146d9e3fa745c7272c41edb88509e85d10c9b7aba2c6c8aed3ad0fda76ae9d0aa1937844628550ca1d27a1f44427669e7fb3575343a6e688e224e1af1f19fe88d221d378443a7c71fa1f50e937446fe8894d3373452213e33a2144a6f08ac510a2525d8aeef44dd240ce6f08ac51293d147b612e927c22349578a9804c7a2f44624fc117a2f6737846628b499a311f9cde11b8a3126f3a7a36737847628d49748595b68f476b936a3f7a434a6e9ce2fbda26f8f93ffd915d473dc8ffd0918fd6836da490b06eed69a890d0e9dfa177a2186209b99fd12680dfa434f68b922493496a177143c2451849fa3a194e7e0f1b39feabf4109dfce750c6eded57e9d121b1ec19e3786d492477ff38c26f065d3e38fc1f46341d184883ddfbf4506f4103fe176b4edbd39bc19c50fc007461257af9fd9069fda7378118a1f800e93e836737810e9f1c7e87907d43f281d21c883e9662bbbf1ee9207121e89748a9dd24f834692afb7abefc61d06a0fc81a273780f8a1fc2ce064821bb43c7ee9126269af104ba4309ba44)))) (branch 22 (branch 18 (branch 16 0x9b3a7494e40c1e658463e10eaa4f7e39a5b22ba72f2ec698c50f04ce8fe9d763121f4ba42ca3f25eefd141bfd22ba47f46e0fcde5b67fb7ba47f4fe84d281e815dfa0daf1fb22cfe8469d1782685b6decf1775de21a7daee88c6dea88cedeabbb3c5873a47693ff8d019f5141a8e7e8e9e2085b91d125a504afcf6840efc7f51d291d27a028a39d29d5d952785a20930ebfd125b575ea3140a4476efdfa3d37684a34ec49760fa6583d704a3f1c4a2befc7cc9a61dda1d8bbb1124823a7d3e3b1771e6658fe7c10883fefe926747ebb8ddea2f710fa1f90ddeefd776aebb50c6a0fcda501f1059e263fcfe84f92eecf1a75788bb4ed4471fc123b325fe63d1abe88b28351c8f397a0f73a6f7692cda4b3572cd5d3f279341a8e47920f6d7dff8cc5dc43e97b1f482331a6be33e04473677fa9a1651c8cc12ec45a078cb4c11fbb8f32e71d9e2f77f4e8bb4ebdd9e2b9a32a7c41e334a2ca0d1e4452466b337baebe6edbdf4495bfe38807347aebeacf6828a3c9cc0a3d7cfa0b2ea27a61eac2a9282dd67f010842c02c55c7a66dfabb70c8a281aac8bb2c59c82688d57a0baf7c6f81875639ea64476341ba62fdd4b7c5f6a762df40117dad8500a76c5f6d75aedabed8d2e8dd56ffb9c97d70e6f58014d853e33723e7302df0c29f14118b4c0024cfff0e6e587aa67c6600f9cc0b4c37a7c50462c300093b9cbf7571f1259bf (branch 17 0xdd5dd9c497753ff5c5d77133af2d30e9ed577459cfa3c5daf5556ff8e4cffe4caeb6e54ff1e8f4eaed2161eaed26326947763c7ba66f7aa3d7a591496f97e24cb5f8e82f126771f1bddf8fd3a429ca6d2e0f8f933cc1daba901febbac8a6587abae9b89dc07c8624cb5fe926684f4ff1f4ce90a4eee945d3365afa0bc49171f1a7a519d3dd8ff241d651aba9f7bfeb3949a42eaebb611197a0be2ba45d749e81e09de13feb39a5abb2ff9cfed2c8a4b721238cc69d6753d3a2436e9b6919ff463f5b0b97e765d26d934a3f1c974ccc3a7a97d809b8ffaf5dbd27a488dfa735b3f9ff1d069107a735a2ecb73fe392cba68487fa2c2e93c920dfc9fbbb4ed78b905ba77e7d3a3c5dde49dbfe39f91854830ff1cfe0837f1cfe0c2fcfe0c2a41b7f9fc985482487f3ff20d27d20dbd5c0fe516920fc91a128f44a67daaeea95cfba73eb7ebcfba73eb7e9b33441628f5eab28f3d63703b17c30b2ed761787f8ce75d1ebd7aba6786d3e282311d49bf5d0a311b4ceff7ba495c4bddfebab861f8c3f75b0999ff474b49557fa24ff7bf1876199fff75f0aec5eeba5672f16dcecba42c62694538f1ee99bfa597b89bcea7271d7a667f384bdda75bc3cba7388d3af990e78f175eeef1efc73f20b230ecf973f90c24f8c3f1877ed975bddf9ff094fe7fc27f672d7cff84d9ab5f3fe106175bf24696a3d79f6f76cdefcb231c842c43e 0xb75fe494aa30f2cd1e61e55f5f5e7dcc286be9542282415d10b5fd79a5cf8a08c52c92e8afebcd2e7c5046296494ff1e882f0baf65d7bab891d09bbf7c17a7624d22abefd7df8f9d777624bdafddd7bbe030729abd7ce6a1097769d1769d9e7e7e475d02d123d1eba79f5182368f3d7be6f824334ffd7abd28ebdd821cb48ba0af5747eb83f56b742bb6d60bd0b3eea9705e997e87415d356e888babb744c02d75c7ae2adc17f6a305c0bfb4088f7d128a504e9afcd147c5046289497457e68a3e2823144a4a3d77e8b74d67b46447a284ddbbbe8546a8268b544deefd1ea090568f5c78fd7bffe8c1693d15ffecd3bab75eb537ded1cba610ae8d55dc8bfdd5ebdd5f4e2442edbfe3ddd890f7abab3367ff671267bfe24390c7ad47eed757f1207ed9071d035ddf465d5a2a31200ec710aba2bbbf45474e243367fd151890f66ee45fe8d91a85e15bf482e82f89c46ae85d210179449a37f1f7b90b991762dce12810e5a57df8360bd089f05f890aec8343af4cc61e8f7674536e7a367dbdd5f57fd76fd706ecf05e124ea8f5e7ddd9cfd47b17779a3ab39f7d2d17d1c3cbaa18542ae9746baa5cbe0ab52d5cabab2356dbfc158e43de8ce5ff6a5aba713e43d6a3d757c15836448e9ce8a7f6a5ab32088cdba2a9fda96ac80618219cbfed4b5627843d9afb908aec848230a29753edbf75a8551adf240ea491d50abb1a1b63)) (branch 20 (branch 19 0xa060423a88b25f45e2031e3f582fe55f30f42f3319eea7d1bd0baf3e8d04330eca06a42d2569075df517691be8ff4850919424a13a24dff8cd28ffc5f984ba4f694a5b4c517fe7d3ceb4cbff39ece873c37e23e6dd20a420dbfba5229784bc1c8ebdd5e8984c3fcfada9aad89b3e339c5f365349ba536723ba270e2b934ea6b4e47744f1f19a7ce2f9c5027a7a524a4a13a9b7f7349a6213109b87f6723bd38fcf4f25b52d69fd494c2974cc3ff1e26a1a5e12cbfbf4ba67677e3f29a4d49c24213909d837348a6e0f8cd289853109a849425a1209b7e3f08592477edcdbfba526714ef930977f84e9b5315b1327c67386b9b2984dd29938bf744d1c3949a6d31a717ee89c3e334e9c3bce279393d13a9b4dbfb9a71330fece2fde9a7e7a7d3ba9b9853c9787fe3cc34b42757f784ba73d1fdd349426a13d06e6934cc1f19d3109b84b424936fc7e10f22b49c7cdd339106e6973e339c884b26df8fc26497af9b3d79f84b23be71187e10e4d5498af9ebdf225b4fe99477df843d28e4d6dd7cd9ebc97494f7928ee91034be9fd1f87eec92f1e9837a4a59e89d292ddfdf847f9a16265de9ad252ce5c1c887e1374d973d25cca7eea9391f371d2cea4e824b2734be9cd225b6bd7cdc73d79f8439d07be6577d30f4bf097471fb1928e4e1fbb6bac7cdc7d392ca6d226f6bd7cdbf0873a12c9ef8fc376d2ffa133aeff282f7652 0x4577e9dd7d3daeff231ffd924fa7494bba409ae1a797f784fa629fdd34c29d4dcd407c674c29d53d09f4dbf1f846cabb9ff32a7d8fea827f9d84caefe729649476d4cc7db121c4333c7eca744f2a58bb167437f784fd34ea6e6a03e33a754f427d36fc7e10de49edfa37fa61f84f4fddd762736fc7e12ca3f7f754fc27e8a3b859f1fd89761ffc12c678a941bf4654e98e9a26f1b29ce5d75689ea1d35075ddd3761f84ceaeed99d317693ba7e8bd8fd1953ab47f6f92ec3ff83d3d7eff240fcc9f492506d3155d9f5dd9f1fc2f5354f17767d075dcffe0d8a2fd0a37fca9dff392d1f3c8a549ccd4b77c6a63d09ff5ebea7bfd3b4e32a2db151a51dab57485954d46a95373522953e33a89522a554ea8d36fc7e12eeb1471f92934ea34dbf1f84dbafbfc6389fdffe44b69e66ea48fdf52bfc90d14cad53a53373541f19d48a9553a6df8fc26947f352ecd4d14cdcd507c67522a554e9b7e3f09b6cf92aa3f1cd90e4f1bc94bbf468bfcccd55cb8e258fc24a8fce6df8fc21c94b28fe755d53f097b1fa3a76983fb7eff7f3d109f8ff385584cf16634aaec54a6dfd6a8d77f999f3f25ca9c712c7f8954bb4c29f7ff5469258fddd9aa21f846d87ff44a8f7ebbb78bbb0fc21c945269fa32a3f2e7e13480fcb8dbfcd67e1145b9c07dfe6b3f087fa377b1fd77ff4433fb7dfe4f1e884f9c2acf92ec1c559fe2a8ff27a58cf12) (branch 21 0xd67d2c69529f6852a3b85b551bfaf7a9bf39b16728f7490da1ffcca572a748b516ca6d7fd709bd54cf5cd31a40539694ba7e87e7a92fcfcca554e92e5463dc9014fff697698516e98cfb4c4bb3ecf9ff7c7f9c12edfd3fe19f67cffa51fab4c67c7e27f94da633ed319f6b40ef8d14712edb44bb354eca897ebd1a28ef2e8aafd0ab7fca4b450acd6ad486d746f392b3752b7dd9d4ae5efdaeffe492bd27b269296677587ba9d57e70490defe0a9aa955aae4dcd567c6755aad55eaa936fc7e13d5742b35f2e7f84457d5dafbf2af6857a3bcb7fd58ad61e4b1d9f53faaf48ab4dcd5890f13e33fd5baaed57eaaf48ad55cabd55a6df8fc22874f32a566fd1feaa6bf3d788d312a1b68e4a68f4553df9f84bacca8fdbbf09a407c99c07dfe6b3f09a559625833b55fbfaf542e9ca1f27ff31258fbffd1f84ce8fbfcd47e12aa3d61977dffe8fc22af4fd0fcaff7c67d2eeffcfdca78b9598e2acb0dee58fe8593fbd7dbeff95a2cf197fd42549ec9b29fdb2233c3fce4e9facb54fbf58eacb5f84f595febefd9acfecf48146eb4fd3a52b2d97698df13acd36fc7e12ee58ea2e36e3f2a65d9f12bd7e5c49539c16fdfa1197d668b85944e8b51706df8fc25d87fd1abbbd191ee91b87e1209dbd66fc25d227d74ab8143fe6598feaa7653fba55761f847ff27f407b557d3f02d229f4fcc4b01fd3065ff5e7fca7fddb450477ff 0xea8a1688ea1dbd67961e4ff9542d5530ffaa6ba3e121b07ebdd76542876ecdea35f7944be903d0b4ee77eafdffcd1f4ed7fbffb169ab07a7eb3d5a6ac26c5b45d00ff3a1f8459ab4561e46dfdfd6aacf61ea5aedf1756a9e13ff1856df47ead35ffc0a9f27f7fa7a5377d890fabb48292d415da5a6ca38ddd4bfccc7f9609f8efe0bf72d71ee4ffb8698973fca6cbe5da632ffbfc5d8e673fc9647ebffdbbffd312e59ebf0935bffd70b06f73fe32a5582b572fba97f9995dfbd3eb95a2b09baf5c6acfc1ff4427ad1ffc8b056ad147793f09777d609167aa7dafbff7e3ff8952a961f84bb1f7fff3f087d2ac1eb8a58583077d5d4ffe25743f08a5d3e8ab83cc7e7791ffa23b4b083c64b2a1552a3d5b3f3f22a547ab649f54a8f56cefdfa23b4b0f43f12a547ab649763ea95ffe1961475f3fe28523ff4d58afaca1ff7c50b5f7cfc49656c93eb65ffe15613b4ffd16caa5cbbeb6a3f128554ab649e7952ad9f4f5149f0942a3d5b2fffc4fc3fe4123481e70d4686f5fefcfff6668b3aff5dff4856edfeb775456fdafbf3fe90ffb75fe9d6603699aa0bb6f9e75f77cb0ffbc58940da769c1b0ffe20274ed7dfabf403af5febe9dbf6be587ffb1e75fe9c3d0cdecdd5af5635f77fda75febd746b07bf6bbfc578cdfefcff160d7d7dfaac7c9bf599bf49d3fe23dd416c6cc9083e1687249d9cbbefc2597599a8feffc87bb6))) (branch 26 (branch 24 (branch 23 0x577df8439ada74b3b7be3c90f767e1c8aacffa7f3930722b4e21ff32d7df84393929a689c5d2b40ff9c8ab7fbf0929a689c5d00e3209ed52e942a0fe0ff342cb6d53295ff56b54d329a68dada169b4a3d21354ebe53d1c8a3d79ff5639147d0fe16853225404854cff03487af3f1f55a754b2ff5dbe16cfd3fd081d77f9b8ffb27d01a41c8cb5f7f8ec3f099dca7f03e3fa3d2ff1d87f8a23fc7608ff106bf6c87f2df39befa7fd32ff320996be4955ddfbf09645f807f8670fc207c699009d24daee02df5700451d3a598eff1dcb6427fc77f90946ed3fcdcbb0ff28079467892eef8f246b81ed3d49f97e9887f2c139ffcf416c487c64e2aa7fbb04ca2fefc21c720fe5a6523375146dbe7dfe6e0f21e93bbdefdfe2651fe4ef3efdfe19c6b8f7009d0ed9d1d1fe083ab48150aff4a1b0ede149bab67f40e3a1b14a0cf8bd270d6e9a5049f17e3f086691dfd2134e265bfdd5bf09a66683fc77f949a649bd7568374f6a7e69c7a66c86c19a796fefc26aed9414199cf767e69d1ce1046e3917751d93dfb620fbbfd595b78477f8816de46711f844f46fdfdf072989be5fe24cfe65fdc91fe9091df840087f93dddfc7394846cad332ed3b3eb73d6a3a3e26fbb3fa2fff7a3769ffc90ee8d467891936fff1c8ef8b3feffa010cefff3d0dffe04d37f96487bc55768e1b3e5256cd3950721b4998eddd6f1f7fa72a0e1076933 0x1dd957c1976f3adf3e7bb2cc364c4925553fdc04280412edb6d699b27a698ba8a2fcd8f5fa32e5b41f91b12326bf9ee7eef7f45939c7f08ffdfbe7fc2276894fbdfb6791fc23a0bd32e220b5b75b1d3b3eb79634e85fb98f7ed3ac9ced78effb61e90f7d1dbafff28f7fafbf5f9eacff30905474cbfe46fcdb11bf5feb8e7843cabd78f7fcdeffbfedd680aa52bb5e8dd4ff475e3eaed26394293ced1407fda59dd407e0fc26fdfa2c94fc257d7bbfdd394cffe62699975dd4a4bfddeeeaef92be53c7d0099eeff4e967a24fbdfd1a27e464a76bfdfbf4689fc09f40722be64fc1ff6c22037d29f48a8069f7bfa27f064e557df3fe3277223fc8e2047846274e33567effb71ee9a75febd773fe917fa71dd7ab2ff1527f9d8df0ff9d6802c17fa50384132095ddffc8fc25ba2e9fcbf9d38f4cfdd5e987e1348aeefeeadf84b75941d00f92341e9c64423fbf3fbd73dd0fe5dd7f67e2d3aff5ec9a501e466ff5679b4454ebfd28540f2ed40d937553fd1df8016fe55d5e93193f1c9b2a7f23de8c8075a3d33edf9904fc62c2a0016fce8d317567b0203f6269154fe00b7e407c9f2193a80f93bc2ff8b27d401e8de805232be01e0ff25a9fe3807d4dea03fc7f3f8e015970ec5a3cb65fe942603d6c5dac6fba703c5f8143fc462acf3aedff73fe9da76be59aee6ffc20cd92fac9c1b40d1cbfd6b5a549214c6f5a7419ef5fde) (branch 25 0xfd64b8e59fbde0d59aee822bfae01f768f9afdb61a2b559b784275ebbb4ebf6b98de51f07c5ff8b4d36520a82290108387d5df5f3abf788a0522ae0e7ff96aa21bff18750bc8a2aea485ee9c3f5fe7d77fd8fc26764da2afc8728a09d0f9f14578f28ac2cce90942607936fed15783e8ab391d0a11ff8a2bc6184a130835fda2ae984a1301f03d06d142287e10bb057fe8a1f91cf42b5388f3fc92b3f9ec413294ba61e9b4508a1f84457237c7f2a7b625199753368a1143f088af80dd4437edd1568af9b56b5688391951f457e4fc21bbd8fd14576a457e88a2ea3e4451b7bf67a2be07ff307a8a09fb7a28afa9ffe8fc222be80fd3f43f2f77ed4fcc1ea28fbfc90450ffe425c431ee48afdb4c76e456434a838a36fda60e28c8acdce877f41f45768b7edc1308ab8e7a10f6ee7fdd25777f054d158830f26d142287e1155413a7995e3f1e99b4508a1f84d28fd3368a1143f09b68f9b23f0dd5dfd54dba2ad15f31115f076a3efc21c94ca8fbf088afa1147e883f93bead4e7922bf4455bff99f84aff7e4575e950ffe60f8457f07e085c3c855f066fd15e5051a4055db28abaff4a51589d6a82450fc279ff4269d7f7efc41c53368a1143f0839a799e8cbd4fd1412f77a37e8af81147a3d15f55293fd097455eaf4572b52635c9994b6a2b916e8ae37a692da97d870d15d01157f4be93d2fa2636aebf41f822be4d5c997 0x4a61a2ace2b1441fc9143f097722bb022be845731ff332c7d15f174bf09a51f457e06d143f088af47fd51ffc86ef77f5722ba522be04508ae60b47c88a3c422b88ff8cef524a287e13bc5ff451569283c60947177a925147a11dea494517722baa7c71457b57dfa292f43f13bd4504d31f1c5dea28ab5f1c5ffe038d9df49504a38a49fbfe4123703ce1aacbbefc21eacff30ad74e4574e4576e3d9a0a34e45766d0deb5926ba2b201159147b37e0a25e8aedc8ae233ebddeacc12a2b4bb30fe9984952287e136f7dfe3bc8a09f4508a9628fff639cff879548ae73fcdced6228209c3f11533efff3d0c88ac963e2c1ca9c6e9f9b1c7eff3711413bd7f93c4457cc95aeaf038a2b4bd0553fa2bfc4566e6ae4577c6df122822eefa2b0a09143f088ac43115debe8a088a12334d15f3228a7dbfe8af17f948439988a94564f22b2c367576fd1dfe491eb5d1fbe8aff1159b81291eea4e69f7bf4577e4562648ac531fe471259dfb65158b576c76c6fdb2115094ea703d2bd69fd25c4f208af92df6488aef4ffbd7686fa287e12f77d15da115f52282228fbff92ec03f81cc8bddf450fc277bf4941f91ed22847412d639ee88ae9cf7f445738e4522bad3ffd99f7a9d1e693ffa124988be94457e493b48d93e8aff8f8a287e12f77d1590c8a088a3efff2450fc277bf3f90f28a1fe31048f2fb7393c8ae848acded39158971c4a)) (branch 28 (branch 27 0x115d9915f3199fad1695eb1ef7bdc558e2b0ffe2457c4cff1778ff5a317afd1475a39ff5bd7aa3124a2b4a1289bde154fe390cf4275f456462287f28a3e27e08a2eefb3d09d22b339ef853f8e433d3f9ea741d4569589137bce7f4527e445bf7fda89188d38e454bed60fb7336f546c17559ef6bee515db8f74cbaa8d456504e6dfe205691bce9c76c8a97cecfdc03783d470b28ad605b51342562637177c1f1457883d09c0442563beb9db7eff413443e1ffc4d7f15029ff9d04115c245795ad5f6a8ab45740ebeff4ffa27c3e4226184a130fed156d62287e1114bf7313bf46c15ed6d426a1bfb455b588a1f8445721ff22c151e42d5143f087e4c8bc7ecf36fc204e9c8e6b0dc22bd1ffa3579c47bad3908ae5674bfcac450fc221abb21f7dac450fc254928fa2ac88a1157063d2747ad143f09fa3fee4a7fefca12c8ae422a6fdfca2baa2575af8cfc22c6bb77e8a2a5afe46b1143f08ffe8db8fa2baa35847ff61cb809d3ccb31fa28a9eb39788a1f84ec9647df848a8fb588a1f847f92895d3941fa36a8ace81486be94d611aca4afe8bfba12cac845754fa575aed15c66b0896a977daed15f23588a1f844847dac45093d3ccfd1b56bce84566635da282228f48fe8bfb455a5e115c43c6095ac27615317bfe9d1d4d16735e4635fc88ae53fe5477fdd115dd1ffd0a2afcb08aec1d27b135ff48ae62286be522b94ebd 0x64d8db0221ffcc8af9ac75f6c487a8aeec7f03f25b202cbf5925dd01750b7db75472fd0887fc8a7fa3d78b5f8bfcdc23fe67d1411147d15ce7f9b847fd4afd0d0fdb748aff1601880198017b62524bf5ff30121d6f85eb6df47fde2dbf24d452fd0f87f207e082ab64051452fd77207c2f088a5ad4573ad954828a5faee40d8c245f5456d9a72b9acedab3915d9a59e97fde9fe2088ac4111951970987fe28af103a4143fe705d77d33e83850fe8dbf6e8eb62e23588a18ae27fadd1f9157477eaa62a28ab62eac8af89afe2f48d145709ae5ff922bc98bfaeff4ffa222b2336a49a784722a849f59f1e4e37dc9cbc7fe8c5d53948c35f11143f09d5250f651534d15908c5ce47424a0f93ff8915f135fc4d7d498ba91b6bb62b877e72218be86bca84548543165f3fe8092dba839697e86a6bcfc62c906bc4298b10a3f83fc8e6bfcbf0fbfedfcd9fc11591c92d450fcbe2f5cf8bff162f1e515d58f40455f3b2fecf8a2bac1c6fb9d73e2ffc4e5e43d68f45752368ab62bb5391090a7fdd02b5afc9fd9f27ff122be2f17b2b7a62f2368ab6bb48e9e23588a23491e73fe9c8ae9cd7d385619a86a98b9886d6b1143f08cba0ba80d7baebd8d990507c115f335fcd9367d94125457763f86ca094562dc7e46b2a76fb28251494fe0ebd75c9c8e63a3c2ee6cf746b617745729ecbffc915dea1bd97ff922bbd6ba420f8c3d96e) (branch 29 0x93e28aef4ffa93f09f17817f0450fc2314a2a5fcd8fffc33337fab072f18be6bdb38bb316258cd3ae9083e28a1f8462eecf5d8ee8258b514bf5ff786b3616412c5ad6a297e95961d3c276f8779aa9fd14b5ad7ce457398a5152fe51431766fb5a8afa3ed7f32284576a9bb6c30825ad452fd2badef7efd452c4a2b9cd79b97720b908a7e8afa1ff6a235f5215dd94128a4a8a9ef7efd625fe4675a0a9d7f73fca6d9412eb5af1606be535cbb78465f9b1b904b16b5a8a5fae959503a8da92307c5ff8a2bc5afc58bc40e01e01a0bdf4274fd18d01d15c262fb18bfaea2063a91b18bf836bf386d159f4ff3e8e4703c834a321ac450fc235a8a4b587dfa04317ecc59cd579eacff3091403d3588a1f846be41e454223d03446398c5cc180916befc21c943f2228da838f8c7318b983010633201f4e473f060a447c61a3dd62c887ff90c7118b88c4107e915c818e47a028d74bf09963e0d5f20c74062e80fc222be018f81147a1e8da9b455b16443175618e23171060621f846203b40359f5eec6cc0d07c1afe6a9e3f4a012a2bbb311db23f07bc1f91147402825ad2b3cce319107b73f02e3a07074635ad45256787578747843231ad6a2928043ab84d94c4f7d6b87f6240da5f58bec6bfa18baa01f543e4ffe2b53f60d40c7f4d9ad92063108a1f846446d4a2581d77c0dbefa72200fbc01cb6501f11143f081108883c8db8 (0xf0206b62c5cc267af81a439293fc0d03e20c7118b888a082548ae401f23df40d03e613bc23ec4b1711af880622841d0c7122efb12c5cc03114578fb128a00f213ec4b15ba350ba27aeed7bb1b33241f043c00c6df8600a112f6cb641ef1369f6f624610340c4504f81a06100e5152fe6175074111e512ba1efafbddf8c206ba9750060c0fc231ac4a297e96c74df1840d752ea00c7e101618b908ae43fe41e4781035d48183035846b0335ab5bf5b75d7af763666383e0ffe6457ccc5f33747736002ead66589452fd69a6b7beba53fb5ac48c2d83a803060621ac201a30b12d6a297e97277df624616c1d401830100f9031c86be422b90ff90790d6779ebed68c2d83a818188450ff888ae2317106388d9c4f8c2d8111438d46e886a2f43f45741b5eec6c59a0f83ff9915f335fcc31f301fccfa2966695b3461625ad452fd765229efacf3fd14b188e5d40188ea6211411dc81a2eb5a8a5fa57e39d61d1dd1cd65d67d746b8d7ef7d63f7c318ea029181886b114104740b4374535dbac9aebd7ba5efb8e6dfda2adaed8ad230130ef847c0cc381e6a075a358345b5d3a07ad9ac7afb5c680 <<< 720))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d0804a5a44ba32aa2a15aa0569f1e50549e9d9c5b5c9b275321995128971c98962025945995939a924e29901b524f8e248f8d2226574d8b8a8c89581d4c1f552386858784888391828117, 0x30102858404830600058281, 0x90a088905030604078887860085848382028101, 0x102090b0887078606850584830403828881, 0x20103850484830682050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 22 (branch 11 (branch 5 (branch 2 (branch 1 0xfa5fa4c3ed8f3b24db65e0cd933e8d1b591a7ff756ad3fe51afc7ffecd8595fd9b7937158dff83872978714cddb9b8b1a0a39264f573db605dd36ecbb2effa279752dac6e53e63b76e5fe3977fa14ed4e542532783bdaff78f96164f32b5f153c86ab13c2acda778f2afb93c1607ac9d193d9787c4fad9f493ab037edb03bbf7fe9579a7f4f8ffd85c09b8b4d1da9717f9fb56decd0951ddafff2bc766ccbeef095be7bb2030f8ad45defcfe9056a7b55617df0ec930b31d5ab4f77a4e8f0df77b5284b859df3de5b0a58d4e98e641ab53e1015213e2f5a8d7c54e17a17dbb827553a27427ef7aec2bc2945dbd221262ed2a30971ab1c2f5084a85a8538486995a8588a674d85c8aa642dc2cc27c34eacc2b4370ab09d0c47aca13933584836db83fec6b07fde3f3b55d9a7e3dcb680b6cf1a387c7c7fff0ffee1d7af6cd2595fd9ab935958d9f836f29786edb9bab1bca3824cf571d772dbb2ecbbfe89e5ccb6b13a53269d272eff428cffec3cdd6d24b98ebdbc1dad7fbbfcb0b27895af8a8e435579e1556d3b3351e15b72772c0f392e327a2f0f6995b3e125d606cdb60777d66bff47e569a7f4c8ffd85b493a2d37b2f6a445fe7ed59539ecd2d70eedfff95a3b3be5f7404edf3dd905523c5662eebe7f5549ed65538207c3a35c1623abae8f3dde92e3c365d054215a1677cf7971296b52e69dd7608370f2c478795284c 0x8bc8235f15185e8586eda9754e497099bdecab90bf0ad176c6b82a45dcd3e142356b85eca9b09d0410a30a4d3735c15e299d2a16e2a930b50b30990d3ab2b70ab0910a709709b1933a27cc2c68a072cbb6d3c3c1aafa6ba6caa5bab6a4292a546cd13271a2cd02db4df4d54d754a75485263fb4a272d92adb6e069c2d55669ebbfd8b5d7d276baa4a94b5b9591ab035cb69e0d969b716eafa66de94d35d36d531d52d4d52a32cc9c196dbc1aed6baa53b6b91adb78345756df344e2d08b34069486c6cafe3b70eada91904b5237fc26baffb23463434a43d756aea91ee58cfa7d6cd8d1b36979c29cdba031be29addba9bd377bd2d4c6ee1771ade96a742834df4e354c536141d52d4f84e8c689c2d959cdb55e376ea6fef4b531bb65dc2b7a629d09ed37d38553613dd5314b84e8ff813ef7b67b5575f742c3b000616cb1ac1ed99d393684e2dd746f4d69be9c2a9aa7baa747b813df76ebb7d6f4e69be9c2a9eea9b09d1b604df4dd4df54e754d898ddeb7e9f5c03387ae2aceabd395069be39286d39e9d2b2a7aa4eb29faa1aa329ea829d1e5bc276a33a7d700ce13dba71cb2fdd8acbbae16a9ea838e27feca1ed91c3371deed9fb518b9273dd1aeb2a3aa2a6effa27d84d75c144ed476e3a04e3bbdb6e07b567567563a04fbd298a73396ef7ae419c3063634e70c69ce18d3b5691bc9a74fae7bae83f0e96fee778a846) (branch 3 0x544e4e25ebadf5eb858d2a9bdea4a9aa0ddd6eed5bd49535415569c69daaaaeaa4a9aa90a10d6d908e3eb9ef874ca89f1bbad3b77a93777bbc56f5254d5585769ce9daaa90aaeaa6ab42947fa25462baa8c28c7f84e4e65eba0670aeaa4a9bee04e3ba37d39d3a554dd54a32c09f873b7f5d2859e855d5495373d027dabdd0abae0a27d87b54fb999e67b567575da033aacd0239cd8e899eeebd70bdd8e1ef8cfb567562ed77f2d02baca9eaaea9aaacfc66ca5519cb1ac744e70637d8638dd5d6e8fb0f61876e0518c9db4f9772f8e0c2f5e25f079e4f496b73cbf32bd5d5969ee9f2aacabab2adbaabab0ad458ee13e65f1f5e65f7dde962aef6b0d6f58569a7ba7caac2b6eab0acc2d472cc9be9e69eaab2eab113b3ca27e1eadedbddf4f94fb559571d5695b8c7026d6fa7aa7baad3aacc59bd137d3d53dd569d566267fbd69f5ef67caaf07c578ce9559f6cce9cde2031b2afba78aab42dbaad2b6abaabb6427d78caafaf617d3e53ed55b92e3aabab4adc72b2555be9e29eeaadc969d55e2555bbc47ba7cd3ed655a57355b34b6eb2afab51ca89f5e32aaaf57d3c53dd55bc05a75578ca8e5993ef7bb70d75db4c8f1eec82fbb70d75f7641706bfca12aaf87bbe9f29f6aad4b4ae3aadc266e508dbef2ab9bda556717c4ad6deb6d3ed3f555b82ebaad2b6ae46344df4f74f955b755a8f76cfe0f793e22561e0fb9d3e (branch 4 0xbf2b3aaaad1aae2bae3813ebb87afaaaeaacae36644faee0ad15d7dd99ee1db023bac39bca7d87b55755867de55670ca7daa7d790c342def2d354e3385957974d3ebe6b21668090aaab2d8fa9c72facb3d598d9f77d755b52392cf25c5676c84faf9921edf6c4e8f5f42baadab8f2a23e7bc90aabec2baffa39432c094e8e509f5bf67c90fafa19c2baa7291925c53776a27d6fc90aca9d55d523002cf813fe9ff08dfef242aaacb35d523c059f03042521ed999487dab67ab7067563b8166c8c7b09ce56602cbd68c1a059bbdcb6a699515a5215554d8cfec31c6c7192e7d69d9f6347fd971da8e5a061d031a31a2cd016a396b166818299699655873ec0cc9ffbebff2f933dccca8b1b2819f6d46d4e7db53e5c830ee66da9e174b99829f2f29ffa9e3462f48e5ac733dfc1099ff4e1a7f5f663f62ffac4095951ec3b7d87a8216656d81832b142db21de2ca8f61ec39656289bd450da8ff470da4688f92416049d9251784bd930b026edb03ba71047fe9279a4fffc4918514ad2876dfe7ed4bdeca1dd47ff13c7648cbeea461be7bb29f894c5d2bcfe950a67b579327c25144449eea6470591e136eaa4304f065be7a24164c565ed33d349f0fe491aebe25d0bcddfc8e0b2a914860b217b7bc812d8318358ba09445d249e35bc853083482482869089a2914ae2a469541942f4123a92c17c14c10410c747fd36d062170f8 0xf8fffe1ffdc3af5ed910b2bfb22f2462b11ff048e52f093b710f0b128a25924f54cd74ddbb2ecbbfe89e538b6b0a649e693e72eff4164ffec3c43c369134c50ede0a36bfd4be585929cad7c4b339a994f098369462998ee4a45815313464aa5e1589f86cae44dc3023edb03bac7fe9319a59278ffd85208a62d257691c5fe7ed4a5ec8841d3ba57fe318eca597dd68a77cf765b2f8f1348ba879fd2a97cf69741d3e13c83a19c7550d3dd509a3c23dd6cae0c60cf7cf794c2920d2698a469a753e154b609e2f3a8d7c4b20e20d1ba41374a4d26827def378398318ba390742faba715415c6a41d2f2882983a82c82d692483a19452092c1b454920d60ce09e081d4860c208e0ba09a0a2324108858a26b68bc3c11af23691291ea4cea4892a471b223a22db46be91e922a4eea4a93463be5cbbfa304472070a442207ae958a4c527daea4e94241b94a24103c126d6d255f49749952b75284a52a8cae9237824dad75287149be5b772859b265b76d9d1288de0975d4a9f308964092bd933c7525c815a4bbfe513081257b6ba92fb913481aeb362769f53f74fe8a12fdcbda5e25edd46948c37bcb9ba9dd52b797263066d2952a54bd30833752e4ca0c631a272cbe89f33dabc6ea14a3de5cdd4aea75bcb930832694694ea5f064ea5c98c1847fda0306d7bfd3c27def5402ba97b142ea314a94f4a95933d3275930d3188a3752))) (branch 8 (branch 6 0x8a74a9a55ac9a699bac98e99465813ea950aba98b38c32cbc733a6e063574c6f2a413b51ea987654f1af5c2f76238bed4c933629e2a81dbeaaab1aabac99e9a699a68e389ffb2aba64176ffa22a7b0edaeb8289da8edf6a9f7331ccf6ac6aeba04f4fc6062e3574c6f6ae8aa8f558318655630cb50c1978c1223d8630e4afa7a2c7c7b2592c3b6375c2f76206adde6edd6aeb75bcdd384e9a59a5ba9d3a9ba7307105bb62c0459e8b5fc6eb74b9df75dbaf56f394ee0f5a5aa5ca9d41dba9e41cc1a45944f45afd16e677dd72ebb5bce53a4f1a5aa5ba9d3a9dc1cc6381e7027def6cd7a6e3755ab00074c8f3b401cb16ac5b4f45c8d8d5668091175d3b69791c054bfa00ac9fe9f3ac9d69de9e69d2769ec45be8b88c1978c5223baec9def45e8d38dc9115d64ef4f74ed3d67a7d949e38d53d1711ec17e3fd5e7680488f618c0df7065fb0b29d9034fab1f1ee5a045de8bdedaff0f4dc2f6cad8009c756ea032fbcddb811f55c0cf9ade6e9ea7c9fa02697a80ea6e9f27e809d4f900c1ec1b6f28458f57b5b5ff6ce600a077dc0ae075bcf50134bd40753e404ea7c8060f63cd12771a9dc1dc7984e3dfe5d28d62f7bf6f5d67a604d75c1b407365f5dd1e947b0febfa720297d00e5fb976810d37a645404ea01406d909f5577a0417d01d025406ea68805014455b5b81403a04d02d6409a0375900e80a32a39664fbdeecc1 (branch 7 0xd75db7b26baf4d376d37dd36d79427c015f407409500a03750146d9935d72a267602b4057500b8e07bb1badc36604d75e5bd135d67a7cfb575cbe946d96911e40b4f5a27a01fc797d3e6c044f6e30f1ed00476f595985eecdcea0257f900d3edb00427dff7bb0198c7b0a809d6297403a6f6d404eb3ca89f40f00a2bac03aeb3fe8e50cb0390204f5a3a02ff797dd81a9bec2ba81102a5dbb592be9f35d657daeb3b50b75fe8c144fb0d9f027ad0bed755fc97b44afb5d57fc039dff089fef2fa7cf65a3f8a9cbaaff81ed138f2fb8c2baaff8047b6511117daea0283e70427ad0bef6f5a2667dfb370a7ae37b574c6f61d28488c61b6f82f6f4a08a36dc0ff4e07fd396d916505a9b2be805b213d3d7d00b3921a27fd13ef1b3ec08b7ad1ca196049b3ca13d3cb5e944432d7cd13d3d7de94116afbfe13ef1b2befb088726c805eb4005f3092d57df61b6d4c6db965edb81cb77b1879ab96ef74a3a277f7998e5a063db6363de61877330e361863d8218f63d650911eb36c7b968041bd5063737af6ed4f37e3d651b6b1829f55f61a715ad8f5946d8d8f59472d02ca36d030af8737f0009fd05eb477fbfefe74fa0df6ef34ec0fbcca73080f103b70802550481280fbde0440cdc2809570b02350270bc08822014d04812a82c08d40881903c029d4088260111d0174e60e9e38ddbe02204f70af01770cf3d03415341d87811 0x1e03f5d7c41cdc3c1554200a8076f781906c5c2c11170906456f0320b807c021a09a0ca82601d00b7503207805402238f630ca8db46ff4657630258e374e68d58f1b83d0477dc26e155bc9503c025a08a0aa81a012ea4a82200f1ff1a7346ac5752572df69aeb335d67ca304fe83f6f5c2d40ca944cf1ecf6a6fde7ac4c92b9eb196ec2d471e9edf08d01fb847809b8579e816089a0cc3c068f01baebe20c6e1a08aa0e0440337bc1717090345c1c1515bc1300d803340f415503c032012ea4b0088034794609d81f76f5c2d40c9ec6785ffb1863b9d3efc92b8c27346a065de375ea07ef256e11709ade4a81a010d03d04d4f6010ea4a81e00d1923226fa5ea07a819d4f633ddc9be97a81ea06753d8ff44fb2cf40aea4bb959c7326fa46a5ea9eba92c7146b6261da03faf50278e839c095c91b4fa0ff10897d34dbc0ec09a0a033503207412ea064111c613df707b8456f03b4114135043a81a00f1e689d76a27d07f7c08a09033503208750320789f7ff701fd08f3fbcf68f026f4090ce9cc2a818d1c770360b0e956345c3012d06a3e1507683eb20ed06bac81f411a09d05e81d042094191e4234fa13cf236eff85b775a3a2e8482372c0d05654af72cf66e7acb504278825e909dbb17ff9aecbedcc26815d5793c410a9463649b4575f71bfec12927d15d67fd206dff08ffeaefe9093cdaea78e744d75c109dbb3fedf)) (branch 9 0xde7a04f6ce7bbd8e367a063475a2649503b3fd1aef66ba9c7f6ec14ffd03fea00a78afc6c7ffe81ff50dbba43dec7f6ec7f9827ff0aa86b682e7f433e3eff36465defffa31de8f7e7d0d0c769bc381af40eff1b7ff91e3ee47c6dc19b20ddc43c38e9971006bde0d41cdc3c1740dab8882d06b505f006f0bc1683507a1068401740daa1105a0d6a0b41a841d41683507403e3a0669f80fcbb210d608fc69f1b89509f7dc52e2b5bc1c841094051a13a15a83908c051d42084e0251c60715e6538d3af1eb218d1fe8cb46f347fbb38315642656616238bce9cde9f8d38d3e3759a0fef596e23712adeb283a022d07d0954e2022eab284201d19c142bcca6cfd6cda73fb884e2f4fcefaeab29a517c6094fbdee813eeef67dee807313338eb1940da2c7ad3ea87cbb0cb2eff2e6c2fd97d78dd56967beeb45fc33eb8797bf1a97f4cfef2f4be8e201cd2c97f0cfa83cbdf8d4bd2fa348073a97a5f473071192a84f1598d79c34b34b553975388cd66e74df4b541f5073a9cc7f5a09fd0f3c8aea0e78ca6fa0fa11a841d41d1d3569aea69b948f20f22c0f09f447f361601297ec3ff77dc4c21571408350870bc2084509b42410aa140835082137508212808c6344fa23c17bfbc024908c77dc4c21c2e28106a10e9784108bfe013684821c285020d42084dd42084a0231c446da904bbee27714ade136852856a147509404e3f89 (branch 10 0xa27d14e0bdcf742ba84de364df42942b50a3a84e31ddc9e3b6271d842abae7b4e414aebc76c4cf6eef344ff154e7ba1a851096ffb33cc9aebc74c9aeb9eddd3e89967ba1c770bfd18770ba599ee874b3aee17f15d3e8b7c85f74fc8637bd50aba8550b21778c26fa17a18a85dd42d0611eebf8e5c51b8bc18a19d0d56433a187590b685e32a27d17ff031d3f119b4a67b21950b3a8590ba1873c09e3b81c76faaeb8213efe5dc71b1d038d13ef7b0f6aeb819d138e818eef4e5d8eef655650c740cf5859de3b81d740cf58c740f22fa7d18ffbe833e7e398d3f8e371c6eb2e9859ec1fba85d0c2197a0c84fa35be3e8d85750ca1a54353e3384d75e34470aea14dff08e3e8d7e837fad39df50d3a8650d398d226baf1b20dd75c47113ef7b0aeb9d935d4e3433b3effefa7fc7fd38acddecf6a6f6a8358e819eb0b3b9eef7a3a18ea070ccfc7a7fbaf8618b2166494cd19f67f482d41e47bc79cba0b979d43dff3a859fef16f23cc971c654ac6197634f9d0029a1970eb1829b3f2ec69c14ce34f33af38d59de6f38df5eb7fa31a71a71a6cf2da3ce5d9667d15ebb1e708ff8747ee0c8f70be20aa0a6f10dfd29ffde6532bbb60cfcf3b986a167b4577861b8f2ed032ae3eba831d57681957aea0c430879a1f0a52ed032a88028aea0c6a145750621843eea145750621d80f471e9f43536fffadc031d46683de008b80dc7ab7 0x80e030875a04a19a8315b80c3a80200719c0debcbe04fc2c5b806b3da075374c6b94a6ba9944ff87bbbd9f7ba07c71ef8d9ac4fc4030b6d9ac7f81047252d3ea9fc39d3af458e5f1ffbcc8cb4cabbeea06fc2e026ee808df85e6e8018026fa01da02324ddb7a9926e995005d4c9374ca8be0011fd4027d58e4b153775377358290b405a2fa01a02a805d4011c71a6fa01a02a805d40118ee7492c12c575cf6ce09d1be92c795809f407feff816258d400805ce535d78dc1aa2fdff22c8258258e40213e817f34f404e01defb8680eae28037501d5e03426d0a006807543201406d40280d0c3a80501a0c809c5944fa05c035df704b86e852f06303427b428017e3500bf109ba805f880e01919825b5206df42943350c3a84e38ecea4df42943350c3a84e3cd13e8a7e833f3df8d426861cec9aebc7326bae629659baeef5833fc8da02698ef9e9f453ff1edee17f1fdee174b3ad3a84d0ea1e7384d75e3427d4d759eae089f65fe18340f22889f7fdfe9596d27be1c24e1e83dc290713c47ff4a657603bbc1f80b16b9fe7fc81be74f9ebc3c8158401eda210ea1e575a8750f2ba815103a9c720ea1e5750fc74e902c77ddfae0d5bc0ad0350fd43ceabb0058c613df77eb8356f02b40d43f50f3aaec016278dd271d2fa7ea06a815d4c7a2ec598d37d3f503540aeabb12709c671462c72d270f47eeab4713c5dbaeef79c72b8)))) (branch 16 (branch 13 (branch 12 0x32ad5c7d55adeaa879a1fa20aaaa1f7538c92eaaa81603d1ca5270f476e713c5fbaaef7dc1ae3f5bc3cd0fd10543eea71e12aaba81603d1b6eb476be9fa81aa05755d8e4fce9be81a87ea1e7502c6dab4df40d43f50f3a8163c8304851cff50a70f6527192aeb82e938f71777684c9c3d3fcf015d81b49c3d07f9941c487a8e39779c640e395d4ee41a21bc3ec20106d10879d6a1e43d4207538f003c87a8e3246501f8c54c24e1b07c8271df720b90d6f09c081a21a22a885d4e3c20f21f810459749c3d0839c498c77dd4ae435bc40d10d115442ea71f800fa630208b14af74f4d958be882886a20750fc0263c85048510ea138d429c03bc3d9484e02715d7394d7531d0dc04e0271b2904801c22a9eb7cd0e194db1ec34f0df08288436875a86d0ea20750050510ea1f8c68900368543db7d0e50f543aea00c90510dc59892007a0af004df43943d50eba803c20a21b8b3549be856872a1b750a472db526fa15a1ca86dd4291ca89003d05780600136c0af83943c146a1443aea00f00288050dc6764020037d0ad0e5436ea00f082918ea905400df43943d50eba8030006e20e575999e9fe7a7cf7d47a4149c29ee11fdb681ecbacb6da5a40b39c2883090ec48be6469b5b506c76ed47b2eb2cf3aaa301f75057238e49fc83c881e81da4e1c47fe74e0c5b507c02eaf0f342144150fba879b3601807c71801ab94a6e0f42 0x143f50f3a83e14e317409be84287ea1e7507c4d9090520babc1594a0ca10a83dd78ee002e14f71926d6354df4dd4e9553754d89bb7474a0cd085641fa0b7594dd538c12905204e1c71a6409c00919431a38f1c3c7aca38dd20ae95d73c68dcb082bd4aebcb1a5615b4159caeb66acaf4d525c71e94f6c67bdf7d3653a554694dd5a52e2c6709be9b29d2aa6ea9718e54df4d94e9553754b89e50938736c7df4e94f1557754b54e1adb34a9aeb19ebacce5ecc58cda4149c29ef16c8def5e0ae54e94f1551e4aeea0ac91c6492d538e4d8520a4e14f6fa74a78aa8f257750578471e129c6d724d48293853dbb5474a78d3e5654656f54734aeeb20a938949d0560238c04a71b355d69e96575cbb94132a368293853dbba478a7cd0656417ab6eb20a938953d0560238c04af196f54d75ca1cae9f7681aebb6326d74d5a37575db569aeb9760c5ce94bde4e9a4149c29ef878da57d3e506554695d05ba82b2471924fc92dc6cf0520a4e14f70f5f4f9419505ba82bc238f093fc25b8c9f2eb4d75dae90bb5d42f1d31a6bab5a1c72d5a42ad750ac64cfa4149c29e9c720572bc15900572a0c4fcc50828f0aa8f007ba82bc038f013fc038c902b240b8c43024149c37d0850b542aea0af08e3c207c59227a4b8e4d8fc1b97624048293853dbe84285aa15750578471e127f840f8e5748293853d02c5f40d421507ba82bf0071f80) (branch 14 0x4fc000584c8e5bdd3ecbdd98faebd36ae9aeb6b9df94241c80131736dfc69f76597d060e956da05546350750028c693102b8d120e400f46d0f4182ba83b2498815b1b6248390035d41de172d512a94f6cb15a95f76b3dd832b96d1565120e40098b551e5a83b2400c972c49072004c5aea0ef0801e12ec72d526baedb6a4d75da89072004c5cdaff1a7a39028c5750778000f00c7c04a736b64839aea0ef0b1c429a4c8c5b5920e400d750778400f0acd5241c801aea0efc00030033b270a7b387ba3314eda072d638ee01b412c67ac63b375b39272f09d7bc0dd2dae9048e1c68f7ba433bf1da52cdc5b358c77172fe57e5f8d24b0d6f76793f4149c29e875b1d3f4a78dfdbe3c69e34e7a3e34f6f88660e2a41529f21d953dd415c8e3927f20ef2537a7482910c036809559d44513c60a140a6c7109025575c64a5521d43bea075e5096600955d5436c91d56094813871c602700244c66d678b8e9387d734cf5eb3faf678567afc7ae999d5aaaa93aa92a6e705eada51ccfdaeb1d0fdaeb270d9093f57eabaffa263b9fab10bf53fde02bacac42beac52bbb424fdf695faf5e333b5d55d56de5233a538c109b3d7e3de9f69cf5695fab3a4fd053d59b283c77080f1c5c6354ff932eaa0f281757194d758cc7e829aeb3fe1cbb2a30424fd052078ff293f79749fa0a4e1d9c5fc71b2a6ba82b24a0e7093f6bae3749fa0a6ba (branch 15 0xff949fa0a6bae374713f414d759387677293f4149c21d6ba82bc20ef0e374875aea1de995cdd49fa0a4e1aeb20a905602da09d51a0fd05270d75905482b017f860848293878e31157194f48029dba4fd05270a7b53fe49fcb505648e3259c24fd4f6bae3749fb5d542a72949fa0a4e14f6a7f92d415e11c785fdbf49fa0a4e14f43a9ff2a9fe40ff96a0af00e3c04ff003be058e2127e829386ba82bc2e3290eb5d73ce9aea0a7948ae95a1980ebc99824fd05270a7b53fc96a0af08e3c2e329f772ebae79d35d414ed749fa0a4e14f6a7f8035057e00e3f00dc76e37e0e905270a7b3271333d619c272a72d02414ecd158cb40cf58c758cb40f619efb67bed96811df2a7de25e58df66e2d946d784e30507121d9b219607be9db8e065807959eb98e90db1a1713f4149c29eb4c6fc7694db654f6d9bf09d1ec84a43139bc3b279b4f84e36bb0bf3f1dc4dd2d8b37597776d97609bff5f258dd09475a6cdd6c37ffa78d1c68da9e5759a972bc2cfffe3465b4fe1bf6a71bb0dfbb66a596e26db148775a6cd90acb6096ddc6e09bb6c521d8dd66da9ff75c26e3a965b4fffd4896396eb7fa76a795d96c8be0fe3465b021ffdd725a517968f86feb4ffdfbc37f1a096b1d4acdd6e5bad86f597953cbf6a76f04386fe9dd69b37e921eb4ac56da979bacdd6e5b732cb86fe3475a4b5c752e5b25db6eb04dcb1551b375b6db9b8d0 0x1376c5eb4a5c65a959badb6eb04d3e796a7b53bbb6c00d66eb2b472dd6dd09bc68cb645c271b6c00c137febfcb534e8c9b2c8bebbbd3ba772d4f96c00dba5b183cb612e8ee3a749ac28aacf1a2ca2ca32da7b1a78d1e753206cd4b2bacbb0df3baadc027c18545487ed9517b3273e7734fad959ef486edf772d6f48545a724baa754b6a96aa3aa4296a7428c7bf3634badb67357df76fbb96b7a8b4e49754ea96d52d54754852d4e8518f72e7e1a7cf5b6cef486ed376fade9cd37d39552d51754884e89e556efbdfe3bbffbcc7d69956b3f0d9f0dfdf772bbad6f5469d69deaacea96a72a30a91c33df76cbb7d6f4e69be9caaa2ea9709d1fdb3cfc37d754e66baa1c7cfcfc754bdff3e7f294ee6cef4b6ed976fade9cd37d395545d52e13a3dd63cdd3bbafbfca53df76cbb7d6f4e69be9caaa2ea9709d1e6e9d777cd9d6df3d3f0d9eb7dcbb7d50e296a73cb743ebe7fbfcf8d9eb7dcbaea8714e7dfc6535d50e3e1bf9f3b9cbd75acf077b5bd458e54f2acd559587554559518f7e7cb96c35db75e1e1b5e0ef6b7c79a7a566aacacbaa8aa8ab2b11ee5cfc3961ebd45a72a75aaa3aa8c59a5cfc6fa72a75aaa3aa8c60deb9f8fd19dddde1b3e77777deeb39f7b3eddf3df1f872e5948eedc651ceebe653ad9b4e4d75f7fcca75b369c9aebed535d50e3b4b9f3b9dfd79b977ab34ef4f5559755855a3df9c7adbbf0df4f3))) (branch 19 (branch 17 0x4f555975565623d94d9ab61b2dbbd7556777e1dfdd639fcfe5700631d9a69aebeff2b82958ecd34d75fabcf3e539c2f5939eb47ba1da7eedaea9d9059575f7e51539c2f5939eb462fdd676baa77a8b2aebc1ea773f4d755d719cd75caec1f3bbef653cb55caef72e521aeb66973f1aebcb7acc227770f2cb87be8e5b3e396feeefc53b7dcaf0f528a9cdf4fd4ff55e755d8cb89e3d9652e7ca739bf7f778f86d6baa765975f7e51539e0fd6b5d53b002ebc335d719cd75f6529ce6fdf86d755d777e3eddcfcf1a6baed7264776de7ca2a72b0d8fdfdb31b3dc5d53b20b1905d7df9454e561b1fbe366a9dea2c790baceea72b0f07ef6cd50e2b1905d67fe7ac3fdf9daa1c575ffbfbbbf158df5fa54a2d75438fd766b535d676ee7ca2a735d7df9454e6baaeee5573e51539aebefca2a735d7ff331b43dd1b9f8ed0dcfcf46f65cfe529454e6baed951991539aebeff29331b654a2a735d7ddfadaf9aebf6ccb8febef0cee7ed9ff79a3ad1e2baddfa901777bd79ba0dd0d8e77485f82258e348155e57617dd48209dc9fb4e2ff47e9b857405e58e348355e481d57dc7743b7dedae9bbfb1c6902abeeabccc7fe90fe81f2b00d1595fd5f75438afbe5034eeeddd6bec83e35caceb46a40af6ff92946094edddb33bb96e32eabef0ffe9acea871cae9aea8719f2e7a76eecfd33d68cace6df4d50e2baff929c6094edddb32a4f (branch 18 0xfd73eb9d66aa4eb3773638d3a69fab2bbaa6ea87152729cd75c6f99e0e73df35d50e39777ceb38ee876f7cfbacf4b549f0e7fb9dce9e7b83f727feb9be7ae80a6af2c71a74aaf2a6eabaafac6f3c86279feeb3c3ec7a731f90db2b0e6f2bbf7674edddf774bbf31ceefebab1c69faabaeaa70bce094eed9d3b4bf73b9d2efca6b1c69d2aa6eabab1bcf248f7acec758b5f758e7fee7a43eae9fb99e0fd6bebfda53a625af6e281fa596bdabdb5d5755f58de793470cfafdbdd66baaeb8ce7deaeb83e7def6396ab95df467def759c3d3cbe7def63ec71ecb7f7dee7fbdb65296d9dfb9cbaefcc71a7faaf3aaeb377e638d3fe902b2bfabcea8715d66efcc71a7fd205657f579d50e2bacf3f96abef73d8f7b2e05c6529f7add49e0fdeee5f3ed4e3dcaea8715d7dd63f7db8eb1cf28adae4a89c3d83e7bb5febf4dbd95a92a6d8fffdb3a5997fbb97cda1eaa7905e58de795470cfbca4f5ed67db35438e339f7b552707cfbca6e5ffe6a7905367fe7a9bfdfddecba775ecbed75438af3ff7f7dee7fbd6ea7bfbb3a7ff7bb210b915d7d972911c6094eeae749b3ad6d6ce9ebdd79722baa1c7948051cff7aceffca11ecb9e5913d79758e2b8a9294fdbf1fab8f07ded9dcffbbbbdd0179678dd058e77425e481638d20d481d5795f485e3d3bbbbef7740678dd058e77422058e3483520755f485637ca014eee7b606b32befba 0x34f44085d3bba0afacf1ba031cee84beb1c6902abeea4090b8e2fb958fcf44085d1072fc10477415f7a6c222cf1ba031cee84beb1c6902abeea4090b8a04bed9ddee82cf1ba131cee8642b1c690aa42ea40913ef79ee083e33b90bb21f9eec89f1f3dee877452158e348552248d2175245737a74f642ee86cf1ba231cee8a46b1c6912a4291ba91248f1ca9ba131c690ea44ea42e0e9ddf8cfefc6772176f9eba1b1c6912a4291ba91333e338a14bf0873b91376e8a46b1c6912a46ea48b1e678fd19dded9999fa1127ad9c6ecab66b3876ae240f0cb3ec28c3398992072e967deff72e333b7486baf4965d3c5c9dbb8e93957c38717b70e2f3f3cac38b2ce418c8628b49cf2b878777147a4f0e795cfcabcf2b77a71256ef4ee1cabc1fab190dd9ddc749e1fb480536927c657730bb92ba52ee32638d25d4a9d4a5e895a577f08bbf92ee96cf1ba631cee9a56b1c6932a56ea54963c6a9ee96cf1ba631cee9a56b1c6932a56ea54963ee8d2bbe85d2fa6eb31c6932a56ea54aee68a76577192ee3e5dde1348f72acf95dfc274db17ba533c6e96c73ba6744dbac59054b1c692ea54ea5295b8cc235d35a085784ab32e577deba5b1c6932a56ea54e3a5aac5a76fae7c25f4ee74cf6187aba95256946f4e9e375bf1d56e96c71a4ca95ba952bbeb71ca9aeb9e949b183a79f6ece53a4a59f519e32cfa8cf1678e1e964e919fae)) (branch 20 0x7c377ef3caacea8714d7f783a73de5678fbd977ed8f73f79ef2f09cc7d738799e387ba47dee3b836374bfae7c6bab1e663a5a4c4f3fc7eb8d53d3b77859ae89749f7b878e859cf187bd9cf18143212ebe133fa6ad77824d74ec76895dede6ee3759a4daaeeeedaf9d0f8dd9e5638acf8caaf4ed6ca31d0376d772771c6cf4ac774b8e36a5b5bb8e95651bb36bc3c6ee9cbbe96795657febb49dd3b8dd9e579d0f0e56795fe1871707b1ef7f4fc4b0bb96fe8dfce87d3b3ca9eb660edde9dd3b758cc33e97da89c28ab8f664927cb7ebedbf0fb4313d20d6689fc8ba94b031c694f4a8b9c171acae699eae264ea8715dc92e2cf13149f6d4be175f72b97c93f9c4fe75df58e34a152f755c575b260cae9ad00e977c0e4fb2e6baa1c6cd2d6e3b3e77c93e589f25faa1d21f5f1da03dda13dd66cdefd577244fc8bd477a7493f91c24fe457527f5ace927f089fc2aeabbe931c707493e2afdf093e0ae32927feb31c739493ff598e2c7127ce7ea877c93e1ef61eeb3aaee6b074fb027fa559c98e24f8c19f5a6d4de3bf3fb3a6ba96c764e927cb334b6aee489f7f724f878bd5dcd30caee78aebed413d4e549204a1f0dfdf2bb9630c9707030e3a98724f7a38695df3977ceaebc6a930c715d49f0213e709f104aef906186977c8aea871b3a577c85df22bab39ce5deee527ecf2e95df20c31f2ef915d575ce535d71ca9aebb54 (branch 21 0xbbe4186f0f7c9860ed4c3c2e3d261f4dabab1b3b7f28f7c98626d4c3c6dbfb41304eaa70f72b6f95df3977ceaea4ec70aea871e530dd31823a6b41ba63fa9b7a7c13f80a35f6c43aac2a6aaa8bf6c8d298a52b6a7319cbd4130afbb6a8246a4a5ab4fdb15795192b92ba51afa4cfb9a2357eb5d8dbbe5bf3eff47f705f5d1b3cace1f2e3e5cd79e56bd65feee4e99337fba97cf3cac762dd0f976eb769e33ef34797946794a9b9e878346f97cd20e1a16373879ed9e729ef9442c292447bcc9d13e7a52fea7ac97296589ca5cd899ec4ac6eeb2f2a98cb6c9729729276ed2f9eddb49537e7977fef1cdbf725546346d41a6e0ec1de68c1df2ab92b6eb5f65753df158dd2c72efeb2af351c6fc76ec5655e5695816ec85e1a8e77ff6355957d3eb5f4eff4f3655e7be3b2e2b0f6356cbaa3a84a9f85b344d21eed2f58be4fc6001a69a5f7a8528573759460e8e2ff782d80d92e602dcdca1bd80cf75ff1dc810a6f7e2e3fd1ac20ac7e3e41b1fd4ffb3107e018b3696ea05b960408bdfea75b09b24ff5f1feae7d33f4f7f4d3f4ffc0500b5ff1dd42f480ba01eb0740834d34b056f755e5db740cdb8b60b60feb2d13072856c9c4e0226e1a69bcb9fe976dcff22cdb9561560ff72c28ece3fd2ecba071a4e5cb70b7005d7fc747cb77e20297001303ed76f7f9cb3f1db9fe5c00cb06480a4f66d883f1d7b0883338ff5fb425e3 0xb52109d6e23cbb6e7fb7da13084bfef2dd294a807af7d840015c84481d0fc780a729781504503f5ff1d05823a0f9ea2592a92a8d22fb8b82236e4aa4aa03465d972552557fd13c8396c12c0a484e685001016dcb92a92abfe1401096bfd2effdff92a92a9ff1d06025bdbc04df8e867c42d9cd0d3fef380d8497b82618df032a11e295c92b905b2958e3abfd4eef4a52a00f0e4080cef896c7fe0c4da4e3a5f8deff5f2d41d05abdf74e4aa4aa00c3fe3bb2d8361feae5c092a92a81505baff8eec16b701787e377c7faf9aadcf6a529500c809c0297beef89549541ae9e02c17170c4aa4aa08c1d42debfe3bcad9012255600100a9a764aa4aa0d7405ebfe3bc0081a034ea088d7c5294a83480b401e000dd552a92a8fe015c28012a92a80b00a834def4a52a0130a100185587bbb880e02b0750fc6f4a52a00501482d805c1fc282f74e27d01080d354a52a0f601f01285b8348505cdee3a52a3e1acde1eed3b58f84fc6271e477e3a673759460e8ab62c22dadd92e6ee6e37decb0ff53a2ebf1e545efc5c8bc771df8ae7e6a2cda5baafe8017bfcca2d80d8044ff35c7f99c7d3ffa75fa67c01bfd4eea09a4dfa1ff0c1d000e7800f7bad72edba02edd96cb416f0cb44938870013759e5cff304db9fe29d6dd273396140671fe60997407399cba5fea740837970ea682676e7f8e947126f3977fd968e5b1cf0ff3047fa9d))))) (branch 33 (branch 27 (branch 24 (branch 23 0x2ad5f8db0b7e3d830e23953a0df1da905cdc30031ae5fff56d0102e5fed65ba740297becde75c390590221f8f00ce52f01c00e09daff5fa0783353a7a86eb37e0e62fb8800236ecb63cfbfec4d43b71dc65d977fd8f3effa2795c2d80580d905cd061d403f72e9ff8516c03aff35affdffbcec79f3fd7e82201dede004fc7425e20fce684dfeee701400af700823be048d23c6a0fca562aeaff35eef31e07f0e452096f8a53ff82336800130fc6f7f9de5a8220fd7bee004107d0ff5fbb2081a1fe72975f28801c1febfd7eec920780843f1b823fcef3501cf699c1c402e0a17bee92a5013e9e150091759578064104146bfd7ef2f0495d240b07506734d647013e871aff5fbc209dc04dd4011af89941cc03e0c6081ba0a7c16c19f0a705483d833820def5880141a41f42543dddacf201d0af0fc6f53837806c1fc1c427c252f74d6b700a809b54c85584e800c144104252e6cd6139b6fb7ffdf9b97f14cd7c09def776f7e37a629cbdd37fe6c68e5531b74e5ce4dae9f8f7bdddbdf8de9cbdd37d53973ce74fc5cf329cffe2ffb8731ba6ae64de139b87b7fcdcb94fd7c09c1d1eef7ba75536a9ea9aa8b895af8f367074fe6e5bf88ffb8bdee9d2aa6b8ff9cfee81294a738709397fe95abdd5c4ed7c7995d298a7b9e2f0bdd5c7fce796d09cdc3f28a529ca9b662e7b392ff531c53dda51d73f4a539ab91daae658d294 0xa73571f1e5b789fd79f9fce77be27f372fe3f9b97cbb920edfefdbfa216fc695bded7e3c52438a70286adbbf60ea5bded5856d2d5efba77852ba994416ebfd7ef2925247a63348865aff5fbc2a6baf8ada66dd516296e8c6a9556296e8c60cf7bd615b48e1eee88409443f1bd615b481328348235ee912ab0ada4096c19c11ae4dabdf779883f4da27d35fd3971fe6bdd927993b3fc7fc7f8010ba945323971fe6bdd9534abfd633fc7d0f3cff0a0de79fe3e83fcd79f8dd674b5ff9fe00f34b66f2713d9624d37bdf8defcef2d7aa777e35ab866bdf7548b3e2e785ce65dd8306ebd17ce77c7bdc28833d7f9df4492d4ee693a2d1d69ec9eebfcefbc2de803c80ec3d840b1ee63406019d010027c64ff6f3c6b53d4e9badc5d016fd3601f4e7e993be140300c03b79fd9fc9dc1d6f7c9949ccb86305b0f774ed291bf47f9df1443f1be249049f480a4c75c5883d800416af74f2a1c6b2712792b1a670750b0b99bc84ef414fe6fdf5ceed205efba77852ba9bfcd7a2a18cd2cbfcd7bc2d6baf89cb75a31aa5b31839def3887bba919c3f1bc813283a8315ee94aa4096c1cc18ae6482897fc65ef749d52d5c99207641d3f29dc54bf5d03929eb4a9fe8cd66e066b52f8edc263bde669caf775b7e3796a6299a729d2f74a952d4c5335cdf44f24ec5b5def77527e3796b9f18af749d52d5ce49c894ee5def77527e3798af74a5) (branch 25 0x5315ceb09f9daf361452b573254d3f2b5fbdeb69fcdfbcd725f6f15d471db864eb4ef6ebd79da7abdd2f54e53a4ed3d5cedceae3a46fa22d725edf1f8f7bddd7df8de7cbdd2fd4f53e5c20d7f2365e44e6bf2ef3e5ee97ea7cb9c7026f7ba5fa9f2e3fb53f349c96dba37d796e8df4bfcd84a15bf40f8b93f349c972ec14e797da7cff5fd3cbf78027c009dc5400b99d5e2f87307499ebf91d57027e77a871e6c250a8037b92e61c099f9a4e4b7d3276f55cd3cd46fac81334f9e695fcd250aff85bc09100f9a8334f9736b2023901481335cc818278f807481335cdf64902e61a203ff080813c7ccd3e6f738d13cb6121730d13c7cb53d6678ff2c0db024b599de9c9f8f2ee5df9bf7f1e5c4099a76f05e9f95ff1578fdf9efd0aff46dde7bad1f7b616b71e3c7d43767ccfdbccb7e37593e1ef13e414dc3283417bde0956d7bb873f1bcf90520c806af741b53e4128295b41700c5c57d7ce64f9a7e57ff7b76c15bcd1e42cbf356e3bb5830bb06621b2fccb0cab830afabffa33cbbc168317ba0ca9f20941483105ae6fa0e6b65a44a572bdee97ea7cb9c7026f7ba5fa9f2e4f55f09f9f6edba3cd84a153f349f0bb5c815dae61c09db74673fdbbb4f9febfa76ff9fe86710dea1b8874b9ae796ff218a82d0620d5c9bdee831438d6417a0b5c5bd7f226ae750c09dbff77a871cb7476dd197276dd1725c9be7e69392b7dbb (branch 26 0xc70520b7c8669dbff7b73e00eb476fcdef9b40ca9df96ff453ac9c99fc967fdb3f9d570fb5fc8c109f9eddd6533d43b4f34b9a9dbb3f5b4f9b8782a1438f9a73cb3eddb2c1db02e7f259fadbf9dc7b3a1cdf440fb7cf8f9cf2dc9b7e6a56d3e5cfe201047f7c7c8392da7ced96e6744fdf6cb72676e9396f99fbfef3f5b416835ecb517fe448f63f89fb36e1fb14fdfec25bbc4d3f9b9613db62bf9dff9f00622dff29e3b97d69b05fabef5c2ea3090aef78450921542cbddc482cbf1bc268490aa16422bdd09051a84d0a216422b904bf44f90a7ce3676f1549ac7cab24f2ef971eee2fa197f9df3f1be0d04b429a6ba18d70248513542cbdd0aa871ac9ae8534d50a2e62ada7f457e6775bc5d3f9bf601a0a41dc778510b21487bb813f1bc0b41640b0015ee80aa07a03c00573f216013a045a153c8ef7bbaebf1bc288160f17ba5da9e2e755d09fdffeb372cef87361736128720044efa6cdcbbe64ee0f1e4b81007e38837388ef02af77597e37815385ee966a70b99aca27bdeee0cfc6f02af740d502ae63aa406ef7bb8abf1bc28bdd0ad428b93e455105fe38fb9e46741bf9fdff7be9fcd4f8f9941ef27318453e597573a8e69e69735388efe6a33bf9a507bef3f927331f09b39c840e78219f922fdabc79fdacf247aca36a305165dbc913f9d8f08b7cf6ffc3d6c978133f6b64fc61c0a1ef3fb0a7abe8560e7a7916 0xdbff32a8580acb3cee62c460db8055b788511a264508ad7ba2213b51122344e8a10aa215c9fd16dbf3221e5dbc8d26d1f2ae93cbbdeee49a277f9af3f1be44dae08d7ba2450e3590ae88b4db447a154449b2235c39dc7a7e55d5fa7e91fe927dfec9f794244db613f358ede34f6f78997bb9589d7e379b227454bdd2bd44689d1326cb964a77aba7bdeee48fc6f36446bdd2bd4d97277aba796c13bdef7724d13bfc2bf3f1be4db44dae1b2235ee95d438d64db4d9725fa6d0b2e9c38b7bdd2bd4d971f024cefa7cf76f9eb15f4f924ff24e0dade509fce13c08e01b1de234470f77247e3789913a27813408d7ba24a83e81f0235c20df220139ff5c2737ca1224f8557304a43dc30427cff9e06c03d9f327ce6c1c13bc7d2fe05bbde1274d145e1e44cbdd0fd44e879733a26f7ba1fa87971fa4bf89d47f4f927dfbe3f226de6272dfab489b613cb9be807509b7384fefcc1c0fd4cb98689e21fe41dbc7026de7ec3ff79ff9e9df4f9e7c019ff9e7c01c3ca9f3d20ed06e879fa87cfc8ffef120dfb39440e1e103c0a04b0fdad5eefdfdc89b9ee8a2041d2a1e4d60da04ab907ce5df4dabddef744ca1c6b225d12ae08371e9f926396d5eef7ba29a89535c80a173f21fbb39fa6507c393d613fbe34dfbee0270ca53c69700d0631674fca97ece5103982a7c4413798a20c80117ba05a98a6bc0db20045c33d7e93f349c91cb))) (branch 30 (branch 28 0x7b8f9cca1276835e17ba9ac399d13bf79aae3f47f1273fe1eaa5a440f0f34b6d5b9a4a15be801572b22a0061cb2139fed96e2be82625cc34489113bc702441989396d64e65ee55e8c5eea53fbfbeddf7fb9ca2041cd8afdf1405e0e7a75ec65bf739fdcb252e3f67201039de069ed7bcefb3f8f67b4a7c82a4f2cbc3f15012e03b6ce9fdf503c0b8a80971fa75030914a6cef945772641700276e90dd1ca204371539c808320e7e01871908e3292a44750dd38f9cc1d3f7fd881ebd2206681e7e7fb0742ba7a9ca2041cf3056e384a1bb67592fffffe55e44120e904ec9ca2041cb988569f9aba72f1a5436f20873f2194a5cff293d5cd8300215868c84427e6ae9ea41c1c05ee1a27fc27e6aeb810d9c30b3b6a2ceca892d6c97f4ee411674fcd5d3d440f3716ab70e6482008a89cb7c9c813cdeaeadf273fc27e6ae9eae106cedd32ae9ca18873f21c646d12205cce13f3394310e47c7220abae49ab976184e3459b28dff0b0c31a32e9f9aba7a9ca205cce13f3395c97082813b6427e6ae881072e6184ffba4fd0e3e75693a7ff4fca0fed5d3d44083920873f21c64a9cac8441f9aba2041cb8088f3749d20c65613b41adea141488f3f349a07408215d3d4e510262819fb6a508dd4a57e3735a72bf4531b9bd4d29a5c8dce298ae56e6d5777ba15bcf6bf1eef1e1f6e80ff35e894b934aeff35ef0b5aebe272dd6973852 (branch 29 0xdae41cef79b43f1bbe94c3f3ba52fc1d42e2fc524aabc1cc14ae67f3dafc7bbc787dba03fc59e894b934aeff167bc2d6baf89cb75a5caa5b5c839def3687e377d2987e774a5f83a85c5f8a495578398295cf0f13e7aefb7405c5f8a4955f5cda7377d7e29255717267eafb9e7e563e2aab7c5717255dff55bcfdeae67f35727f3b8f679b6de3f7b3eefbe745b40fae7f1282d2bf25aea7b5294d9395cdf478fdfe8fe68d374a7e29255be252b994a6d6ae6774f54ad3fbe6a1be3bee01c4b986e99f8f8b79e297ea9515ed6adf173c62d5d6df9a4956f99d2e6529ab99adffae7f1702a76b9e3be8fcd1b294d5c9fc86fb27ebdf4674f8fd1eab9a6f491be386e9c3c76fd572b36b6bcbdbe3f93338cbd27c492dac339fddad274dade9237c72f9730ce67f2006af1facedb6a9df3fbebdb687bf17b5f8f5e7c64e6fa26ae7e68df75fd7c253f7fdefc5ebddd727ee52f6f5e7fafcfc5cfa804d5c7b29d7feb67fdf3bf17af3875affd69edca7df2e4f7f6cfdc41905f77eb2e729cb9d7e57d99a4ab79fc86fb39bbf6bef376da1b7c7b2dc88321cdcdf1f19fc82fbbf596f8f6e74f1d1ceb7f2f96f8cafbf5f1b1be32beb96fff882b8cbce54fefff02225272d104cd29772d9eaa6f004ed9fd09fb0acc32f17e86ffefe1dbbc10bf1b84bf3b88825042fc524a825062105cc7a7cf4fdc054e75e9fdffb27f7c74773394b89 0x8f6f7cfedcff5cfeeae77f5e9fdffeaf6cfcffc3cf49efb9c00fbe67b7f2bc7a7b72ffcb3af39be8fafeff47f346fbc099ab983a7efd7be299fe84cd79ef815fbedab983a7af4fedf8e5ff47bc07141b33f3fddb11ede1ede615d78415286f8cfcdcc7a5329ce1ca5214e099e1392e6ddc3293968e720484ca01a02418f604dc0a7ca4a74ef948563f2bfc5f0fc115f7bf1b8abf3b8b0868f9082145f8a495082155cfcca9f3df1ef7e375f7e77113e5f8a495082e3fee3f79eb73f2be208b5b889f2fc524ab7c4f9082e52fcfcd33247592b7faf8d7cddcdd9e86df1823f3df65befb39b9cc7a7e7c6c4ca730ca66ce9f9a6602faf3b1ce32ff29f9b92999ee1fad272d3f31042651f3b97c22fd7356f8b8ffb499dc2a6a9d3be56e0789b6ac791be3299e44a6678d5e4adf72e8014977ca7f2bfc877bf1b80bf3b840017e292540eb9f9953e7be3defc6e02fcee10005f8a49503ae4ee9c3be59cc0b13e67b9642ca4b3dfb80434a4a74ca666b106fb820c9497e8ca661add0da74d66fac53f99d7cbf1ccfece93af94e39b85840a5400dded65e05e425003cd7e0c2ee32fc524aa66020a78417430b803db7909400f135c65f8a4954cc1414f2830b8f8eb07c80fe813cedf203c1d7197e2925430b99ce6e32fc524a86171ff0cf86a7c6caa6e32fc524a86170e7667c66eb4fc524ab7c4e570fb67f32bc6407f80bb43f14)) (branch 31 0x92adae3cedf203fa797687e29255b5c7c4de1a3be4eb30037841b0fc7878c1cfba56d9d203735a5d4e5738c9f02755a29993976e55ac1d214407ffc3affe77c9d7ef006b8ffb4b3a6ae7594c80de107c266bcfd0ed27d499475403a6d9901d59d27d9001d36f191d6247f7bcf1d7a1b9681ca742fa035298de75e25acfe57be1beb71f8d5cdc8062a8419a025b539eed1275963942b9270e5e19f99ef473b55237388192941880d6d8d0154e5dd5848152406aaadbf49a239fdbab5e135cb776ff876f31f879dbc171cfdbf720e5ed7ecbccaca9abe7ac4eef3fe3c2414ab4d5fc3b60ee7b5f57b770ff3f85afd9357cf559fb417cf6e4ab21bfbe3bfb7f63df0a58f590dfd8f6e54dfdc969df1c78a6bcaf230dfbbbfb286d8cf830a6b7f7c6ca37f6dfbbbfbe3f139af8efeb28dfd651bfb2f7ff67c7fc31e7fcf6feddf8fc5ff3dfd2aa9f1dd9f8efedddbf6c1dd29ac7b95d6d2a55379ef7ead40f703c79ef6d71aaa651ae37f3defdc0ea07dfeb03f1686871517b6afc03f3863cfbefe06fdcbf697fc26fd4ff363cefda77ee5fb4b56ff8e81a025a3a81ee7bcfbefe42a706bec15c3a07aa6f0b5c7b40d2e6dd041534052a9c1afa9cd7feb9fe40c9af90501a5e7dff22a4d7c5ac034bf90d1cfa1906ecaa6e5cff2e006cb5ffa7fc74f6bcfbf4373973fc74a06cb5f2747fa9d3dafe07b4f371072f699e039a1d20e1 (branch 32 0xce40f7ec1fc86bff4ff8e205f8b5c74421f97fde7020954d20d0e6f8aa252fff03746b8f7aa240f61d548e6f7e2d0e2a24086d7b6afb8e42254d20db57e3cf7bf60fe66f24b368239209c892008e4835c54e0414ff8e90e2a9ae50ec2454d106f8866953814f06bff5865220d0345a1ad109070ffcff4b9ff1c40bf1bf44a41c3ff3fd7cb5920d106f7aa2fc6f7e7721545f8b8408657bee3509883757fa9dce50f7ec1fccb723e1f9020920d715383fe3bb227373fd4e7fab972985441a24dd44f2e2a700cebfe3bb12f3943dfb07f12dcd2bf2041a52bf1baaebff9febe68ac4f2693ceabdaa8862048bdb5771954e853d08e1ab7fc7799494eb44aa68ab4313e20280fad71d5e7dfed0d40917b6aee0653d88e9ab7fafde65253ad122ad014f885203eb5c757ce594f6037b9b317b4817bf34bfd840145b03ed395edabb8ab56ff5fbcca4e75a24293e2d71d4debf3daf01aff6674f6bdb577bfcd7a5a2aff35ef16b8eb9ac4bed6afc4dde1fcfcf72fb5ab7ce091ecb0d5e5fe68f1f35b5f1a23b2d2a2f647126e893481b113f6b573e22280169bc59fdaf641c27f297c5073046906f844954d07488e4d36f544d168685441b01c8345aba588b4a9a0f934dbda0a295381a706afbe553483443229934d7151204370288345eee93a0329e869d1ff1c0c8345f8dfcf790141cc1a7212c02e9539106aa24081a0330689bc1 0x42f6d0d0e31a93bf6caa50fc39da949e1c9634ef5aa3fbbed79471395f8b43439b5d33ffdf1b3439e5274efdc0f717b5f8ce5675a37ed8bd68e6df471f1b6094edddad7d7c9374a1b127fd72ff846871fdcca52d0e4cd8b1e77f7b07fc275e9687272fefebd2ff8437725afcf525d228fa33f349e9cbe65afe86d6f3d4975ac2dcf526679d0d4974a2486bebb394a9ff14f879ac2d3879362527a73a1292e9bca6d77d9d3d79261a1c7fc54a4f90f87a7af4f3ce6d2539485e76e525ad53e1f549b79f9fb64b43439baa5946a4da73f97c06d0e3f19fbbfe93c5cfb90435f8a8af7bf1686873294fdff2053c36e68733badd4b860ba5f296f37b434386db6f3f9029e0d7e31a0db6dabf7cfc5ac49d7bf287c64e7e74b5fe468712e0a35f094fc5afa89baa5d1a93b9cffbe4a16bf90e7e74b5f761a1c28d7feb4fad8afae7f317eed0e65973bf9a1c7fb90fe960f97c08e6f89fcfd7832a7f317e382136d62b3cddf90dfa2942a9c9a04d1250b8d63c9fc814f06bf19e359285539347e74b92d7da0a4a954a6828c8619491f1acb5fa2689fb44208dfdec0d968e75c525ad752614f25eb5170caac2ac78746b8a6f1ee00fc582f534fd7e2d0d0e3cfd5d25a1cca72d0e4c00558eeedd79a1c9555f0670a9c3cfd794e5c9e0e87f0f3def8da667854de0e9e33f3edf3cd7d02bdf8b434389b8931ef713b676d1ef68687265a1)))) (branch 38 (branch 35 (branch 34 0xa9f7fc3b4defc5a1a1c4dfca35f9ef19f7171b7db6f686870a6a7c67ef8dbe79a137f093dd2a77003ff6bfd73da93afc4ff7200dd80feeff2249ebd27fae7bb263c2f8c9ce001ed1f5dbfd173eeff86dfa37d76ff77d9c7febf687f9076fd19f7efc2a50f2939e97fe939db977b57d72d0e7e4d4b8407db5a52e1832beb0344bfe99cdbb18fffdf1797fc424ef0079b76b8f6d7b79b925fbde69c5a1a1c4dd6a7c65ae2d7fa9a1c9fad4f5a1c96bf14d1327eb59e7f1136a7ee411ec33e534a568737f6ead47dfeec600fbb1801f5e48f86e98c60fe77b525d496d357d73ef6fee1c3cf926872227ca97bd798afc5a1a1cc7a7ed4b7f7b8bf9d798afc5a1a1cb3baa969f8aa649a1af2b0dd383a7e76effa668931d7f41cfcedf1faa94f8b4396729643af4de76bccfe76f8da5594dc970de20e2d0d0e1ded004b58b0c554a972ce971afaf076fd729b809a1c2de16b329ab59e7f10ee9a1c3bd3b5e7eb96bc6686bc697f41cb4eb8f7da73e34dfcf383f75f8fc067ddfeac61e7bf8e3cf6f8b39c35496b5d398537d742f19588fcaf0bce68bdf8b434396ea5c9a9dfb9ed4cbe0c98b47317bf16868737e578cdefc5a1a1cb752e4fb82a9fcafe3e332d679fc44da3ba72c5a76d9bf162775373c9be378e1ae077c76cdf1dde5fce1ea4b5ae91414292a9beb51483335f72085acb3438f8327343d8e6b4392b5905acf3439bf 0x2a56bfb0d0e3ecad66a24ad64bc66fdf5dee6010f7ca6d00a16b2493b3bf9f537c24dcb72cacaceb59df0faecbb2b279c0d496b5d218364a54967ee9bfa40620e79d09496b4dd032689431cd690732eb4c49ddfbefec7be8be34fbefe7fab1f7dfcff5615e004a6a76ad20c404b439f6f0410fc4a281f4734a94771f4927f52a2ac57f9eeeefcac37cfb6d7bdfea6576eec0efc5ae2df1f90f7e6df3f9157e6df3edc1ce3634386d3c2f6d5c57ef7fe7778510a439432d7feb08d15a1b374de1f8deff5f2d4dd3780d2f6dddd61bb7fc7761b7e2df1d0e37f2cced0320680d2f6d5b7701c1da0eb0deb6780f0cc35c5be3e2188072d5b77de1442906d06f00687b6c6c6871de0af36d61bc75f3dbdabde0f9f1973f9fd03d2f8927c41cb56ddf79bad7d06032f6d8d8d0e3798c612d5e54f3fa2c07b99f90cbbc5ab6efbcdd7b6c6c6871bf030512fd9eff20e3dff58d36ff36af2c5fce7fa598e5b43847195136ed8d0e60c09f9b67e647584fcdab6c68fca31c09730e04cdbededf90d798feb34398c3687e43f21e5134dbfcdabe94bfd446fc6edf9bfc891eebd64de1c7c93901dab6fd496c6871bf20df5fc8c109b7dbbac9b3f28971b3af4f3cdd6c6896ff20d0e35e44b64b572e3f8c46b439d1636f8621f9fcafce7fcc7b43fe63f39bc15ed0ff88dbbfe37e73e006b9da159b7ffd97f5e6bea73fefb9c65f196fee83) (branch 36 0x49cbbddcbdfb1535e5dd3fa677bb573f66fd2ef0c2195edb1b1a1c6f306daf9cb06426df9efff2e94ffa7a43dccef7b6c6c68737d13d06b0663bdedb1b1a1cf23489b7eb5bdbfe31c9f99a784d8e3660a27e6fd9eff20195aff838f7ffa72fcb9a1c6fc0e944fe0d60cd363438ff94ca896c6871bf230426ddbf21fd6fca25ce83419437d5f907f97e41bb796c71fc66fc6839de6f4d6180cad8d0e4f3dffe4d780fe306d73a76f87e2c67fcc7e73fe61bc69ed1f9cff886f1e6f860a7f39ff3dd86a0e7cdedbcd1b46e1d7fc45bf2a3ff79febfd6bffdf9b577720b3f0e77361778710faf6d8d8d0e41ddc41bf9bf9116fee6a3a90af56fe9307e0411df2e3db636343814d7ce7920d36ef8b3ff37fa26adbf19c6fc004474a0350ff946cea13a0ddbeef9c56fc036e4d908775bf29af29c9f347e774e6cfa914e123ede6addbb7c75bf9f1960fe84897c49222d11eb9e2d5b43908f9eff47bc77d2df8597b63439f8499bc40df90de71ace6509f9b772d8d0e6fa27a52dfe99b1a1c6fa35851af130513f36c9f99a72e5d87db1a1c96f38d780fe33439bc943a760a76a5ff1023d849d49bfcdedbb96f35dff37b6edfccdb06dfe7e93da3fe7d4a36ebfe21bc296ed7d60dbf2f7fa9825afc8dbd9836616d47729123b617fa1bfcf7fa2dff286ff64fd9bcb085b3fb44a89d7b6af9a86ff59be9ed12a275edab6fe8a06688e (branch 37 0x8335dc97af05390969bc08fdbe669c9fe9411c0221b1a1cac446b28144328856c68812215b1a1cfce6f10650854d790215c6be8437e242b0a2195b1cd8b34b59c0a2195a1cf4b42442b4398c847da1735ee3438215ace4b580030b6419f99a53d8968430f9636428865122d0e6f55dcfb75c8ffa961bc47bd5f50dfad96eb3e082d87f339d3ad8d6d806f00e87c51eac7db039c3fd25efe659cff9e6f173e2805c73c494f8a39e19ac1f6ede3e6758dfd65365bd7787b67ed99af704b16fdeca25ca3f16c6c6873cf4b5f2226be444d7d3673af4b58f375b23335f8ab771b9488edacfddbfd1367fae5bfe839e7ab2dff3bbb4f0cb5ee5bb7f5824a78b8dce3f2d63e71bfcb4e5d2d7e292f34d7e3a6df86df86b3f76b3dcddcdcd8d01d8fce9725cc3297e2d616fc8364b6cfb74d4ca9ac195e9f3f76bf44d0dfe33fce7eed7f438364b5ee242d12d63e6fcc968fa2d79cfe737e37ea98516f5db4aff5ce1f6ffb9e2d0e37f8afce96c6871bfa18de3a96c68725be2dfdd86871bfa0c633f5b7e34b8c71fae5bfa64d0e37fb06feae4cb7f572d6b3f76b3de3cdcd8d1f9d2d790e652971bff859cd606fcda077eddad63c97e2d6166c634fe7ebacb5e3342dc4b58aa5afc547c6ffb8c57dcd21fe943438a95d94bf40036bac3f50c9f784f5cf6871bc74d63ae98d2dfe99b1a1cebd2d7c889b1a30dd32df16f1e3fe99a1cdf 0x1b23dc5644f1d79bf13af0a23af75e29f51f2453c5c0347e74b7f4b9bfe57b63438dff9817b6708f8378eb074b1e43637e338d959fbb59e63256ed8d020896c913c3f88654145a1cb39721f89bc196febe871faac4fd8381ada1c96873af4b63461ba65be2dfa8d1dc1e7ea18dfc66ab635f5b78f83360bb29e2e37f408df5bfce3fffa6b2d7a0d62c6c686bedf6194b648196879fd87d7587bc13c1bf19b258cf57f52834b0fd73ef052a5be3fab02065cfd0761eb6fb1fdfdf7f7df7f3e3479fb83a3ee5b1bfba57fbf63bf9f7ee690ff4a3f53842b7ae9b262d7eaaf3ef359e31c97898cc0a6c6a65be2d7e2a066fb3c7eb6c73f3a5af21c6ffccdffc3ea1f3f731f59c6a790abb7f73dbc3463d9f5ff15806bf5adbc01fa36235bd7521316b1a5b5acf18bb0e6164319c6b1d41d6d3160f2e416a634d14fbfa4046b7ac26498a6ca43bfb9f6fcfe5773e34b4d9de7704b571bfc565ffb14ac264b5f5d1bf13f51010b09bd02dfd8a96f4c907263e77ec56b086d2df61a99697f0984c96cfd8616f5d4b56d3143afdb61a43f16f8ae50528c61523e93adb7c9f94e6aed5fb358e8271ff9af49bf4baf7bd6adfd347ed6bc79fd06fff5ee276f3737f8cdd28e383f5d772b945fddac40de00b4b0d638c1df76bfb9cc1fa4da4b67b4b5364da0b61edab6eca2fc0a16a5b0d716f8f896a6c9b416c04d6adbb281b1a1c6d69cd))) (branch 41 (branch 39 0x3b4fcabedfb7f371b4769b26d0f6d5b76517e051ae2df1f1364da026b56dd940d8d0e37986b31b2b8414f9b77fee6edefee50363438fe23f9d90c84fcdab7c08d8d0e1b6bfe3a60e3d9b2185c7bec3d086d11378ebffb5f53bee21d6afce2efece96bf59c772f7ec91b5cca06c6870235d04b4b57f644d60010c140d8d0e7f220968726794212357e69281b1a1c7bebd096d4a338d9d21099b1c28f03f3bff67c7b5e17a6d1416e85e3b5ae3f76b0a489f79f6b98c25bfd635fac6b0079ef3c1de45b4d8d8d0e3798e9d2d600281b1a1c6bc8f309f8b8d798ffb80eebe7362809c3496f26c6873a14a25b1a1ce344fcdac28d8d0e35f94146bfe826d6774b76d777a52d8d0e4fddafe6378d39f6ad780d1f5299c255fd8b5fd25887c74d1bad5e1f914eb41465bc70f34358002f0d0e08abde9b528f10a06c6871563ac25ac28503637f413294b8dfd8e3dd7ce75e9c3ff3dd6c686fc00844b92d93f76fef660fe7947dca281a1c2829da79bdbfa352de126f28d650f5142d8d12de79acf363439ebce96f3cd678f56c7208b7e41eae7f84b7e435e43810de9d2d678f5142e49eae2c6b5e214671bce359c96b0009d6c8f336a5bafe8378e0250d0e35947cb0753d5a1cfb116f0719d146738fffbb6ee91ebd86fdfcdcdadafb0f8a66a6efdb696c35e337e36cddeda704d6f1b4cbfe29c7f41fc4f552936e6d36d5c30b4a6ce (branch 40 0x427e5ff14b7c5c4dd7f42d8a06d6d694d9094bfa0a35d9bad89881692d86b31f5c877835ee7c5a1c6b39d7a5af911363437e561ba65bf91134567e6d7b8de79acf737737363402a3d4ed2d791c6cfc839fe53c6c73a74fdff20e37f9c2dd6bfe1299966c96bdc6b3cd1ba11869b710b327d3c93bdb5f11ad2d67166131338adb7a122d251e102ebdfb712b2dfd3a70a3f19f70843fa9f355ab6a87ab6b49b4352a7c22bb59e6ffb89b4e1cd5b5a142dad29aa9e4a9d3eb9285acf2de439f250b635fdc04cb7251f8a28c74de3a0a55b7c555b5a5355369d25a5fc4334e597f49c2896e7394b499adfe1bd761fbffcaf3b82732dfd04ff95e6395db77497c6dd616d6909c26a6ca9bebc8fdf8ffc7fc9bfa08b7ed2676dfdb771f6f7eff1b5e92e3fc7fa4b0e93f16fec537bd15d7f3cfdbe2df8c51e37fd0cce7def2b510e736dcf15a2eb0cfedf0cf3ff7bac33f6f89ce7dbf28a33cde7bed68210df10cc1257da28421be20d826a24cf9ce7fe922c47ecb517b70537c6fd775bbf9fefcc3e6a994281a1c54be217a062a0d1d65c039b913471962259bbe1c7b87e7c38f37796137388a79541a1bbcbfe651786a97e4d78451e12a1db05413bbbf16ff09f76c68939dfb0a6f11363470caa0d05133c7bbdaf09bf0950fd18ec33c32e7e49ff68dff28230fc9af09bf08a3c228c24f6517d7a4e74a070a3007fa3b4a3ed4147d 0x606f0c3fbcfdb77b4e61fd06ff1cff8828fd4373bb3f154ecd8d0ff8828c29e7c310ff5327b785b954cf379eb74f854f41bb6bc26fc20547ef5f68e16bff5861aebc2ad0a8363470703996b9147254e4f6d5945aa5be53b3bc9cea7e940d8e2a64beef809bfce147e71bc3c13d7e4df8451e12a050363438bba75a77ac6a66fdb29343f06fc628f1b26dfc1c09975bc6d2a9f847fc538fe8747e126e1c24cbfdb49281fc4954f43fadfe1265b5d928fec3fe29c7f41335325ff1d250384bc25f0615475c0c3958c37f144ccaa05dc0aebc36f046265535b5a5d4f80b477caa3dbd7ca388261cf789ba7594aa251f4a25a1ace60e96be4440989544a33cd67b749a97783fa8daa93e7e7f21f17384999928fa94502a4b72d4ece1e3f2a3bbc2f2ff5d9b1a1c54c6cc3c13c9954d6d696fc28b8a8ee85e0a338a96d63468e1265534a16d6974ea12b2493c235942a9c5b1c07d705b264a16d69753149c95354b6942de79538a664bf389bb2a7fc08abdeef96fc80bf2705b0d7e71ac741ca96d284a33cd1c10c9954d285b5a5294954f82ad4bad250aa3c1a8e65535ae851d153a15535c4a38aa7163233f7cdaffb1dfdbf95b31bfbd8be346fe82147d047f49275c540a06873b35474fbbf16f894714a854cf379e2c8544a06c718d5882ba7f09bc245184be935dacf87624bf9477b5e854e3c5fcb1ef9926166f8e727c04bdb6)) (branch 42 0x73f26fc228f0bedfc930937926b92aefea5bdee4d7fc4147ea0a30a3580375ff1051fa8dcb4f800a33049800a3a12614eb02cd7fc6154af4aac940d8d0e142daed8eda63fee941baff8895e8281b1a1c28cc3e63fa5844d5e7f6f6f6d0e71947f24f9723d940d8d0e3fe51fc4c01452dfc889eca024f1153c470a0f21613d6ae3a112671eca07093f9055aff8e924c28d8e3644b28ce3d940e3dfd4427c0961fe326f8fdc931c0477f6f6a99ac30eb3c3edfd307c744834381ea6f304998cfa7c09046090281b1a1c7c15c44897a1f0f37ea3d92673284feded53097c5edb1a1c6fc024f03074926725bfa9848141249e31205038499c54ce3850777f9f124b07aabbd7dafa6049f46bf6f6de2824ca1205038de60a3304998cfa7c7f6503438f82bac2553fc8dfe13f240fd7ce60e954ce75f24c00d8499c54ce379c71b20a789324960f5bf08932851946b2848140e29c13ead6996b1bf6caab0fc0a3c6feeded4b175bc6d251e4120e121d221187c70fe25a82596fefd38505a7b05250baab3de49f887c5d83a493f9ce36121691ca92855664a307140e1205716a0f4934a16d755613b85a765e4934a16d756a13b251bdb4a33d6a134934a16d749a13958a247e937f6c9ea94ee797f30a324a9e6127b5cf7f30e601d0a9e62a7b495ed2c6ac4a507b050363438124fd022ef279d248ee7b7fc42a7acb5494140d8d0e1f4 (branch 43 0x1e43e63cc23d922959c24ce25048399ca3f9278848363438ff946c243be2392294fd6a9f886f1d256509328482a0e0069bcc25663148d24892671506c68700f0f82b34b25e87c3cf6959c6cac7f05a499454ca250483602289331c533483506c250d8e59089a48b56d8e257e5229aa67090715030d01e98ea6eb1bf6cab10fc0d60b63cff66e5a4e17550e8f22550f8e1b1463bb9767b2652b4a1002ea6c565b4a1245294a09024c6dc78b2198dd27858e0fea0178254a54b72d4b6533766e5e565295a545543b4c969543f6570a3e701a89248e551fa4f3e32a88514e79de9fcc4ec246f0a9ed274acca70148541b1a1c255516d697767ad2a8a7387dbff03e16684eca120d8d0e2ec2a661bcc35987cc53f4aa29c926515328483634379848854cc126613b31674aa29cb8de346b1a6184a7249801530036146715338499cfa1a65512453954ca2704834126512b299f4aa248a72a99c241a1ac48f80249154ce2eebe60bf42ba0cd33d4cd637eeb30fc1af19bf1953c64f8f0cabaa76972a8b6b4a970f1484ed545b5a5d52c8469285514a539581384a150281b1a1cfa4dbdf250922902c09c25048140e2d29492250b6b4bbf464a12452058138241b1bca2a6509328959448ca38d88eafe80b435a75aabaa3a91bf465d285604e128240a04894a92495496e5c6dfa4c959696d481604e128241506c68485614d4915443e (0xb6b4cb4a40b027094120d8a1a43ab9ab7a45aceb1a91b2d2b027094120a834465751130581384a090540a068423e97eef6dd945aa5a9e7d5a0210690410c086abea5e9b6a4ea56a76a46a66b1a <<< 3480)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x501b26ad120f0aab0c0ba908aaa8070304a6a50ea7a4a34ba25b57a14ca04d519f9eac9d27561d9b9c9a5855291e98974f2b95231f539493969299911c4e8f248e5c2025282a218b8c8a8d899088525486225985845a835d87828117, 0x203010484858305068281, 0xa0b098a088907888705040686030085848382028101, 0x130e0d0c8d8c0b8b0a8a890908880787068685058404018303028281, 0x20103850484830582060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 50 (branch 25 (branch 12 (branch 6 (branch 3 (branch 1 0xd5feaf80d00750126d05d48317207858047da130a0565fb0b2f385c83082bbce153854e1650dd3dff628a43a571d7bcebd569fb1406d650e0c6c86c0fd3a69a440afa38237f75f5fbc4b4ced95013c83dbe54ee114cb1147e9d115f22c5c45fc18ab63bcd143a0c87e2b235e6563ac7247691b44ea473074711d2db9148f14f6972193e47d9b501961060c42abc50fd8a3cee2dbd135381117bdb2b28de6497de7f6cb572babb7d0e25763c811b51cb7a4694ac0c4aa1d1158fd524d3d8f44ac791eabd126cc3e58b3d4b64753d8ca2663d5cb1e5e11fabc28101935cabe89ac89af983dcba9932e181313acfc699219293313e8f1fae5a78f57432ad9529528936543c546b52e95d8e15fb72a829fc72afd2a8cafc1a13755f5c6969cdfd54a7b1e684dd45a72d29b2a8cf7c542b56c995075a3d8d9ed4b357ab96f57cc089f72882d2ef5f7f8a99577e95849aa46891abc8bff159a65e9698b4d7ec783e1323c88141d6a735e77aae64477d5b62c63cc28afabef7a272432c51981f2d89820d0ed3ffd6bef7436adb52d996bcf8a8dd66b5c9546871714f56d7e175d6dcf8ae341a2a285104db1d5ac9505ec8d158b945f43ef428911eadac9fc19be8755624342622b73bd435f7c873445035d369477cbe8d9d086e9144186045424110c38f7cd88d212cc8affa82a6463c20f72ed20acd869bea8d1d17e5e1b92f469d30b (branch 2 0x865407c28fa056b43763786663441065c542edbc1e911931d475a1a901108ddcb8370720724f895e1a7cc39f8436f031bb6f06e00f8f412c286db7b162ff50a864436a189010f4251e1875f0b60c30e023aa84c25c244302178e8420434602e3a149b0990b45e9d0d3c1dab0950d9841863405404bf060e86ac2147c1d161261b6fe890d786f42340442cde190cf868421c290bc2b198284e506b20f0229092be8e05775f5f02f4fd77f6da280660aedf2a65886be887790f2e221e08d5b1de68a1d0482315913f32b1d63907b48a522b978e22c5b7220bd818834d1da24ad3066af11af628f3b8b6f1bd073bdb2b23be478913bcfed96af3abdfd0ae3c131b47cb7a0688287812ea80e694fea90a9ec7a21e3c8155e892112993d44a7b194459c7abc288cb4d72afa23b066bee5d4c98908f312116569429fa4e3cc0aae535f7b96ddf65b6a0e0a80f989546c09b283e3aff1c2bf6e562972abd574a630e29a6e9beb8d2cb9ea626c5f5ffbd5ae3ccb9654d94c603e2835a7645a82d8d9ed3f337ab96f50c8f13ee506195debeff14b2aefd2a2855489907d7910fe2a54cbd29a65343b1e088458f212505999cd09de9b9831df5513231e498afabef7a2721a2c4758112d198129bda7ffad7dee869db4e5a52d09f11eba956ab2a8c322e1bead3fc2eacd49f1554d688f05c40c68f56a45415f07c5620516033bd06a0c7ab4 0xf27f50925c7be838d198b2d5ef555f7c1934435931a6ca8ef97d1b22031d21a1508f1505a547be68c691863457fd1b4f80aee5da5018f0cb7d43e3a21cbd5c9787ce9b0e02213df412cf86b46f10c9d107d89152035307a44614750d9908f09fdcb95c1c86095c12c5865f30e7e8a970c2edbcae04e8f438930d46f4c8bfd5830d386c425bd1a40861d7c4522187093d551210612a1891d1209867407c74291a11611e2f57032f076870d280a861420404bf065e19b0171f080e84286a3f86c3421af09f0930bb7ad0c084d80c808841856310644e507abd08e84ffd843f09f857e12deb2bc0445399357a0fd08ffb5df847c27f086f5a178ac1d139422cecfc76427c7dfc2be17f8537ae842130af636408ca1367642aaf42fa19ff616fc33e1bf86378421285405c639939426cfbf857c2ff0a6f0842629d7204e50aefe17f0cfc2dbc250a8f744aaace0155ffef5bf00956eae13dfc2be17f853784c57640a5559c01abfdfc2fe19f85b7adee2a8547106d3983cbcbcba42cb3a71c2e5859ec17bd5ad0c81a43567d7be5fa6b218fa0d81d507fa10e8885c07772e8181f3f1240edbc1b1e84efbfd56509e89ad41f5f145a83e10baaaca0c7440363a1c171ff6b214a0421c06bf0cf877eb21d08501ade1486407c05c601689cc325e397a616fa0d81d507fa10e88f2e8241f3f13dbc1b1e852fbfd50de8a07d7c543e10fa)) (branch 4 0xaa147440363a1c831ff616a0422406bf0cf877e1d08701ade1901f0171586409b77e227bf86fc3bf0d6f0c8990b710c09b4353ef40a21def40c03ef006021646ddf28c33aa86a1ef447a25ff61886a1ea0bf0df877e1ade1ea0406467813486a328755e887447fec310d501f86fc3bf0d6f0f80c8a43604da1c9abd10e88ffda03f11f897e82de1f0811be89a3ee0860236474c2ebd6ba7d6dd02ba6ddf28f4fd094a07779ee0197589a71fc368eddf5ef3d91abdf7fe39757beffee50390790baf40505427e290550bbe2d717fe50391b901456f942e4494250e27313979747e8529cb0aef74a057b154e1b475fe34f73fdf5e5f7fffdff7ff287c89c86a237ca27223bc5426da71cb0b501436c6163b9158c2c32f1dc8a0b5bc16df98bc09b1a020286df8e44df8d1216dfb702b1844db4a3705a80de8159e44dfb7027dd1280a1b8ec8de815b7026da4314066dd0269d031d024319cc365e5d3465d320b505447c88e9b224b45a289c45cabc2df85853ea82f467e3491d5519e8df473fed054984b7e35f1cfd054884b6f4652a12615ee30825a7e85e0cd435e86fa39cba0ea54fc7b6f2447a1fbeff54e7a3e955f404a84eeaa9b1d1b488e8ca647fda5c27c243f19f8e7e9309d096de8d095091158ba26d194f2d5bbf8d7c6ff48529bd2626519ac5c271a348cdba055e5a7f11ab2386e0f86c8f690a4bf1af8dfe90a53 (branch 5 0x7a4c67812afe157a33d1affb497e35f1bfd29bd22126311981380d27bf8dfc73f4b6f4a8b7409efe37f1cfd2dbd2a378da271ddcec6ad8ec8cdfb7409c77739c29c68d34a60df11cb23ee9f74e1b236e81d1d4b60f7c7ee81f4194be4fe4b539be533936378e84d8cbc294652deee3dcb2d81c9bd07ada519b7646fcf026cf0e4b6fae89b3466fdb813ee89b694652dc7646fda390270a52199c740946531c47f4da81bdd1bf40ca83e085e3f7455cf6032a1f1444f9454abdcb2d87d5584b0d623d4660d751d82ffda7ac1584b0d622c67e81f47fd82b19bd82b09622c584f8e28013e08539ec066872e8ed4597468915584b11ea2f51bfed84a3c315fa37d1ff60ac66f60ac25890c58f285327343968982af517a8dff6c251e18afc63e87fb09bd8908f1be89f0e796895dd22a89f018e28690e8aac27a1fd45ffb47584b11fa1fd17f6237a3a1d0c28c03e04f88c55ea1f517fed88fd17e8dfb15bd1d61431238ed44f8eaf463a87ff6c27e87f45fd88de8f0c28df09f747b951f7e18313c69a3b7647cee0fef2efc289beb43d3c91516f2739a34b604313aca0f8f9516e0694561c4f94780af729674e1ab75218af6c5580b1163bf48fa4fe9d898ab116437b15602c784eee28a13c91909ce6912d8bd6a34b53bcd3e69aac57a92c7aea531dffb63ac97e95f4bfd8eb156537b1d6443263cd929ce68d2eaf523a93ff6c 0x5590fd27e95fb25bd8ab1e191129ce68d2e9dfbd7abd488937f52ae9743be98a7d0bb962f32baf62ac97e9512d8bccbefa65d37f966732dbe58bcc89654b1563c3263cd129ce68d2f9519d357a90c5c1d4962bff6c5590fd27e95fb1564b7b1563c32231a3ce64edd7fbfa37d23f63b7b1629d322377f48fa4fec86f63c4e797e7761f34e9f948094e734997a5293e34a5a5c26455653d1ce8effdb2164aca531f8efd2ff4efc994dec8592a5c26405f6308389ce63b2f2ececa4a778557a949983a9698ffda62ca7e97f4cfd3bc04c596de98b2164c32a30a2539abd1dea4ffdb21fa4fd2bf64b7a643222539c4751288e6932f2ecf6a54bed90b25fa57d2ff0e86537b2164c6181288f7f49fa57ec96f64471c894473cbefe93f4afd92dec889a70224a239a54bcbefe97f4cfc3b032dbd92b2a378784f2a139b69b1859ee45630a6252729df95f9e04d9f7977e144df37edc09b69999e544a739e5e5b13b4f94839f61fa539613e29747853e931686347e9f0c7865b7b0b13296177184a73dfc1fe8ffa7e26337ad1e6880e9cf7f47fa67e9fe032dbd8d15d1e618e06fa27baec9bfcc2539613823cb614f6c2c4c67e8ff4cfd3e98f8996dec680fea6894e584f7f47fa67e9ff831fc065b7b1a37d13de79937d7088e9cb09f14cefe9bf4efd3f031f0335bd85e032d6646f4809613e3b185630a673c09613852c18be70a7))) (branch 9 (branch 7 0xc77edc09602ca6dd02585fc4a72c777a0e955405396121cf6870c38b8a06c24c4ab2c2943ee21c12aa9cdb96a7761717e2288955407dd37edc0ac6912aa8085d5e87db7027dd12ab7a4f6da3cc31c0f30af03ce64863ee90b8f7a648621753e612aa80b09ed2211a2f40c4c2c16d15862255501bd03f281aab7fba255501bc2fb184aaa737db44df85129cdf29eeda2b84aaa029cb09bd858b0a2539bc37bcd12aac2439bf6d1284fb84aaa02c2439eef40c4c2c56d1e689550e6f0c8db4485288a633214ca238e0485288caaa029cb09603b00d3a8178066b3f5f3dca8c3b7d1be8b21a14f887561fa08e36413f7dbc53415f7282febeff1192aefd23548e97940fe2834cbd2124f63c811e444a2224cef48c1558e0752f1e0aaafabe0aaf7a2724c2c6c409604fc4595d215d5f7ba1953ef82ab6f2246324f982ba7e28347ed37d7855a74aba7fab2bf0ba83367c53980d1418a2ccead34a82964f8ad00a29b3bbd27fa85626564fea540aaf7d2cc98aacfef5f7cce9a29fa6911df2fa3673a4651a2a170aaf7ccc8d29b5ff53c2a91bb976950448f54f8e8af2fba0224e9852810cf7d08a1c346378a69a8542a99b83d2875482a98f0cc844ee5dc920a43399f31342b93f9a33e901970cd7b68c5fea14b2a1a909ef5002a99f5f4b0aa67c27f550a5a70ce866475310a10e3a26c3863c5e1983b0a58308d0d18654213f0d (branch 8 0xe86847c3d3219afe14a4c34a11213e039bc361810910810cb80c8dc17a7286d90e81f48895f4704fbafaf829a7ebbfb6d1405721f6f9532c45df4467c8d1711df102ad8ef3450e88281f85942f32b1d63981da512948c1d1c52cb6e444cb09b069a3b63c86cc4eabc53fd8a3cee2dbd43451ef6caca97953263f79fdb2d5e757bfa48c790a36aa16f55d1598791a182828e96a754af4f63d1631e4fc15e892812d19eacd3d8ca2d4e3d5e145b0d9ae55f45c6b4d7dcba9936619931759521b2c19faf63cd5c15ca6bef72dbbecb6d56c87099317e8dab3655bc75fe3857edcac5812abd574b05b114d37617ae349027ac16945f5ffbd5aea64096fcd960b55f156ad879958225e367b626217572dec5ccc89f7289adfef5f7f8b00abbf4b19838294224cc1e477f8b1e997a643470117b1e4086547911289641e22cef6166b477d64b4631e67457d5f7bd13927962a4c409234c1169769ffeb5f7ba091648923c9167c54eec7ad952a8d1a2e2fea48f52ecb24cf8b29a4d15344882a46ead8e541999322b1d28cd46ef42ec08f524789fd482d08f7d1448d319c4aef50c7df234d1176f469b7e3be5f46dd846748ba1c3322a1467c7be234694d6dc57fd506a421f72ed2aadc8203ea991d1de5e19fa5e993a6d884086a3e8448904bade3b9a71151b3152a927f4f4b2d78eac1061990d4ee5c19939269066496d41039b13f5 0xa68435fb6f066469c7a51674125bda317fab5a09104d8683d4f4f86c64fa03361b10ceeaac7860433e1b31d4142821c265744d970ca86645e199081fa76c3823c21c35e13e109f8687410a112be1e930c1824bfa441160990d48674073786c3561a508d0810c080c8c434207601fb288d50e7a27d14ffb437e29f15fd11bc394050a10e290f7411abd13e8a7fda1bf14f8afe88de85087186d979eac4c20a72c6ca2b6767e3b22fe3efe33f1afd25bd1146522033b19415c3b28bd9d919abd1ae8effda63f1dfa07e9ede8ca429309918dd3876517b233dfc6be3bfa637a3293180bdb2a7bcc38ef1953d4e741aca3bdfd03e83fb01bd314f8f7083a18a1382045fef42fc13d42eae51003142700d8bdfd07e85fb05bd0bdc0c5811037a8310be89748fe58fcc36f960730638a169c11367d95228ebd034a5ef4ca06e4db019ec0535ee4e979e5efd9ac74dcf761d363acd7d27c50a947d29754da1dcba2a34662ab4a7d2b5f7fab1d66ad57aacd1afabb461abd5586b523aa4cf8ea834e3fed8eb3569435a19efd43ea7fb1d6843561a4dec359ab3a1a30cf8c11113b923ee4e99a7e93e2854a3e94baa7cba2a3467eabb799f1e95afbfd5aaf559a35f5768c357aab356a475499f1d5069c7fdb4a1ad0cf7ea1f53fda10d586937b1d66ace868c33e28604e7dbb233ab7d1bb6e14c1b922c357bcfdb93a4669ece59d8e8143)) (branch 10 0x740ad4027051b232d0eea976d05a2fd4bea7fb416937b4622955ea9c540afbf7556ead43bf53e05d5796af5ed47eaa0fc0bead758fe5afcd56f969cb5b9a50d488a79757aa91542befdd56babd0efd4f8175625add7b55fab03f02fabdd67f96c7359be5a92d7e69c356315481382ad91eda8fd57eadfb55bda9138eee7dfff55b1ab63b237ce1b23a6d47daa84e7d4ab166ae1e961a11fb556bb7b598a3955baaf163eb375afe5abcd9e6aad86f96b735e30c4afb1aa59fd5d115b3ecd5c3bfac7d67f6c37b596bc6f5744d8d5abddcf1ddcf0d026fdba04ccb59cf3376c06756ec6deae139f65b3d6a3ddf630b0cbc77228b196d46fae89cb67b7eec09bf6e04fba272d9eb51c7646fdb812d3671d026777e5ccb3d6b3bb1a772a233857b80610a68e57e3a850cbce1843caae9cd5f05771a372ccbcf2ecf1967bb0e2b45ba9ddb355e167bf935696b77a5b6c3ead85b4f56feb8daeaad65b2f577abdff6d85b70dd7eb9f5efdb0b6a1baded65b2b721b70c1ee2ae116b72dfd3f4b9176a5ef4bfd6072e8c16f4fd85b79b91e9877dfea427ac36f57d88de8217556d2418eafb723aba408ffb6fc10e1b8fd77ec0fdbb04286fb7b696dc37a1b914289cf9a70d3869c715b44e0b9b72ecbcf79c772f4cf56e3d5dfafd56dadd7ac0eb07fedbd0407ebff60fedc82037b6d6eadf86f46180cd8f7813b93bee5c91fdecd5b6d0 (branch 11 0xc89cf42cf69376ea1bb61b3d0a8604e7dbb233aa77275869dcb92335d6614e14b5bab5e09c17d38d1a58157969fc5836470d916f776df480fd7fec1fdbe901bdbd117d838aaf58118215f7eeb0aec3a1dfa9f02eb12485d7905fb081f817d87762ff244e2137c902487cdf820c6ec09c68b3abd607583ff6407ec1fb0bf20b7b7e08118e04e0c04f7f60fd85f905bc811bd8289c7773b1ab63b2337edd0271ddce70a71a34c80cee60a338610e2c2b23eaddac3647dd38681ed869dcc48d9d5855d629058c6fb1eec8fb26483c47e20a466f920710f889c404869162307062271a084eed91c686ea417b9feec2fb0f965923883d7ceefb2c2dd979ef38cb752133b9871b3ab731519c2babdee01432f386106b752afa7518d876e63fdbacf8b21b11c5653865e7bedd6e64db5ae448eaa4548cb61eb27acaffb6c2497ecafb2ff22a47494de465b09220930d4ef308b3b98df0ef5eb1fec8aa457ac9eb2bfec8f0497ec8fb2bf234125bc8a92208f1ee892247f791228592448224112248904482247b84ea773191843fbc8ac63758f191f64dd95fc927890df246e23c6ec09efec7fb23f23b791a28513bb1b76c06799bb1b3ab0aa753874eec6dbb23ba8c18e1c71b38670dfa04f9a7de815b234ea3270ee4ca2cbd4f9d032e86175976599a9f2cd4b07a96725a9dca586adca44ceec9492d2624d7ecbfb3bf242494969312 0x6b792d254716484ea32b4b2f4b32af59dd67ffd929273f67fda1f9252524b49ede4d827446555eb2e3302befdd0bbb3a877ea7c0bacf926f5e14fc2c1f817d9d7687f24fe26b7c92e49dc4a80a8c68f3993a7dfc2fecbfc94de1514ed64f7f0bfb2ff25378544f9a74fc8584ea32f9330b1cb244ee674bcf2f4b3c870438abd68136bad126bff64b49a939283f667d9ff92926a4e6f26a4f825c52cb993bb2c871dfd89f667e4b6f21c62c444e5666d674bec96935fb3becffc96939bc9b18604f1c09a2ccec96fd99f677e4d6f25c79da89a3efeccfb3bf26b792e264913be9b185dcfd99630a72ef9d4e1d97248ed3e5225bed93a753b999f0e23be2ce69f51b6fb764614fa5465c1323f0a826ad36f25a4d48fdc53027539aa6cd703bfb33ecdfc98ded35b692e22a6e5cf35d3d66466fd9d767ff24ee26b7c92f8991e689cd998971dfd9bf677e4d6f25b9d44c88cceb3633becfbb43f927f139be499c4d8ae8f30c703769b3e613a923b83365d34f647c44c7ecdfb3bf0ac44d6f26433fa9b248ef7f50fb37f0ac44c6f67c491dea8466fd9d767ff21524ee0afe89adf2cfe2645342d55d1be89d4f748384ea48ee0a090a8f4cdec8f8898fd9bf677e154cf49ade4c8ce89c142fa43db3dfa87d9bf931bd9f0ddeae1143733791d9c19d03c7dfd9ff687e15809ede4c49a93a33a27bfb37ecefc9ade4c80eee21e89efe)))) (branch 18 (branch 15 (branch 13 0xcdfb3bf26b7932097142c9cf7f9abcf7f62306edf960ddba7e7bfcd5c6678f6c9695bbbfeff83d7b23c7707c76470dc1c9517cea685247656677636156ea3386397c71b0863a06da29d37783e960ad45ac91d243db2a2f6fc5894e1ab5385ef0a582b516b3deed373d36f6b60f29612c15a891df74e796dd8bda98ab6022582b516b37b53f28cb6b37fba2582b51bdbfd180415bb15c2582b5123b7c5e60b7f1a248edecaedb99214eda27dc2582b516b247490f77b5314b0d6d2437b99ddf302d82b516b2475677512ce96e4e10f3b3dbe99dc0fe9d63ce804471dd236e9bcb6d48ce2969c3b3eda9f4da14ef558d63c2ba805a73ec3a6cadcea2edac2a06ba2962620f52c2dee8d7b27628c756d6c5f97958f474f6dc0b0c8858ead6b27d3dbb70a223ef0a8676fc2d77d3d430a9ea7889da6dc488921f4cd24608cea99fe9a1d68923013bb9746913e7ed32876de26c7a6a121beff5222484a6f5a8dca22513ebed56e511289f053eaadc48894a3ad026c759c518ffb6e2444909420a904d7ecefb47f6e24449d0538283792126413e09b1bba68f4aed4c9f7da59b5ff59dcbb4b3fd7ad0e5f793e74c9cfa67c6854d1f4d2eb4c99050ee5d19a519fb50a5db789f1e9ab7dfea547ad528d7dac5182a75526c14e3ace27c75a04c8ffb24414a0ab04f7ec9fb37f284152098dedc82741360911afb0863453a357463761042 (branch 14 0x8d774e9fa138bb5327d337acee5d19e4c9fb436f3723d346fbfd4a0f5a24cafb4899050eaa4f8eb35b91d5d2747fd9360a30dc7ebbf677e488284135bd0a0990dc8af1a7bf89fd77f6e37a1463b6d3dfc4febbfb71bd0a27d89dcdeddfcd1ed7f5ef93bdfffff285c84df285c84fb1309f4bbfb71bd2a37ae94d8d2abddb6c695337edce996e3bd7426c5084d8c2c7716b18538ee2d284dfee534f2138ec5df3dccb71d627a72aed3dbf23364a72f2e8f4b36a677bed2cfaffad0e5da5a3ebd6972fbca33a6dc490941f4d18d2a9a7e9a9d6a93a0a5dcba33ca73f6b153b6f1463d35efbfd4acf5aedca29d7db0dca29c15baab712424f82ac75a0518eb489d1ff6dc4909360a9057828bf677d9ffb7129415a09cde4c828413e09b1ed7426d66d8ba59d17f2624d6f22c5b855f610c363b7ca7bb73a6fdf09b17b71efdca6dd8b6e37e7760ba13ad8dd9918d36a6d033869915f4cd8cea99fe9a1d68f2e8d227cfda7b789b1e9a97dfea454a6f5a84fafb549f053eaacc4a51d681363ace28c7fd91528415209afd8df677e4e829c135bd9893209f0458c53513ad8df5ec15acd4d5263d67759fff64549cfd9ff687e4f6f26c13a2dd9c9dcce0ddb4d549af59dd67ffd939fb3fed0fc9ede4d82746b675d12c6bf5b3d136ef41f7f687da3f941bc9f0ccec6cd799357ad0eb47feca0fda3f697e516f27c14209b134289af40 0xc7998939cec9d7b04cc75ee89ed9f3275ec16bdd139664ebd82d7ba213badd137c2bb27754cc6bd9ef7b936b67d82f7ac5bfbacaf405a336816eb2dfb7f1a3168e9f6d24d2d3d42f2975ad3fee8b69cfa8b53dd186c060d5976eec252eaa534a8f5add6bffd945292534a8959fb4fed4fca294dbca89560a51ada4134b4f6e8656a6eaaaf5abd6b7fd94929a557ed3fb53f29b79520a51ee89fefa5a689b5a9eda6af5abd6b7fd955fb5bed7fcacde5482ac5ad5b41c9ad40df09a7b7428fbd4eba268f3d91bed6bd03dd1af600a3d5b634ce1b01f6ce0da97bb4db5b68e52e52c29eb73b2ca5b7edcfb77f2c2594b8de5b8d6d909cbabd6e75bbff65c7eddfb7bf2eb796e0b90de8dd993dfd7fedcfcb6dede82876308bf57adceb77fecb8fdbbf6f7e5d6f2dc17235b71139757addeb7bfecbafdbdf6ffe5e6f2e41762d6ea275efb7c568abd6f75bfff65e7edffb83f2fb79760bd05be2b462dc44e0de97d975fb7bedffcbcde5d8d6de813dfdbff707e5f6f2f45adf8139efebf1ddfdc1f70fe606f2fc177a9c02a44d2deda9d7978ec8f7fd3b23dfdc1630b3dc8b1cbd4d30be7534f6197a65f7db834d3db651c395c5b9c61e9c96d0598fcc298dbcc4ee84d2dad6b8a81dfdc7f727e636f2ca614c509518593dfdb5f717e616f2cc57be4a4f7f6d7dc5f985bcb31be89ce14eec35d93795fab846d66e2ddfdc7f727e6)) (branch 16 0x36f30a628b689cfb755dfdc5f71fe626f30c6f7104ea6c6157b238ec8cdf37cf73a9a7b2e9e930b6ecf4eeaadd035ec053d6e81b68d7976e81bdc5a75b8fe5e5d8a35ef081412ba5f6c4bbb12c299dce409cbdb814f13f8a095dbd931128aedfee89cbbd93dae132574bede4b8ae892bb7c4abcc7d8c275f941be330bedfb682fb5b40272b935c2c50504aede57c5ae89bf6d1bb03dc27dc272cae97deef2be2ce89d7a6df4e64df31cb4f13b8bc9492dbdcce569c9452c35687c959282574c2dad2a04956670a2d6b277430fd78daf41c3f3faf50d7a0e7cb62d78d4f61fbe5429c3f5e358fcfa8534219f6e853d63f0fb1f39b5febd076e078b62751b38f6bd93b1472d02d6e722436ab6d25dab185cb3b16f6d79d6e1572d7b854df61be8b72bd4b096d2f3d6ffdcc5eeaa5d7ae7eba3fecb096d32c19dfb9bee8fcb096d2f419dbcba99a0cb1b9b3a78b7be14ebc6b6fd3f4df8e6a9cfe9d1d74f2e8ea33cfdd7b78cb1e9d97dfea6b7aec33d7dda67835f552ea6a8eba0cb1d731a63fecd106c832bf737dd3f99a0d70686f2ea5e833c19635c1b35ee5382d27fbdb2ebee30c28ae8c746f745775b052b8c37ad04e3d6df61bd0b962977b8ca6faee9be78ff732d975ad69b2dec7b1ec350b5bff3a74cba979f4e68e7a9d1e9d3d7517ab974759a27eecdbc668f4edbeff52ea6c7aed3457ddc6883675535c75d2668eb9 (branch 17 0xcd51ff65d4bc9a60db0667ee7fbabf2ea5e4cf06c834b79960d10668b60835ee504bfbf8ee395b78274b7eddc07b2f3f6ffdcdf995bcbd049a68c6f5229c59576de5b1649e9bf6e74e3bb6cb45dea4138f175b0ca85cb1493d1957cdf5ca6dd8b2eb7cf7338f4e3d4292ead178f4e9fa528dea9bfe9cdd73f2e8e832cfdd3b78bb1e9d57dfea697aea32e0fbaccb069eaa688eb98bb1d6f19e3feccd06a82ebf6f7dcff97a0d30666f68c1960bb18a904dbe558d6de8d54baf5bfd737fd995fb9bee7fcccde5d4bd0658b763a4ab1b9be055aaa5e7adfeb9bfeccafdcdf73fe666f2f41960ab15b7c26d737dd0b779675efed9f1efee7fba3f32a676f3346b94b6bf2abd7375cfff6667ee7fba3f33b79960cd1bb569efee6fb9ff33379961a3d8c9a31331cc55868a5e4ab0558e2e709b5d1f76c2e6e90c340f7a07a99deba3eeaaa687aebebb3fecd306b7eeafbb3f33c1adbcd09aa0d318513add11bde80678f5eba7eeaaa6773abaebebb3fecd306b7eeafbb3f3441adbccee751aa0d31add17548e92756e753373ac09d554d29a9ebabaebffb353f75fdd9f9adbcd306a827456ea44c75d8fefeecfbb7f36379ae35d924daabd6775d9ff66b7eecfbb7f36379360d7186ce4ebc6efecefbb3f35b79362ddc7233bbfbb3eedfcd8de6b89f744ed76590b7643fbcd69a7abb2dcc9dd677f767ddbf9b1bcd71af4c9efeecf 0xbb7f36379ae266d765f3236ef3f6ddc024d6dbbb76fdea099c340f7a01a5b776eaf1b7685af744c28cdd85af60ada568b7643759bf60add82c3f759bacc3fde81cb60add90dd66bd82b69b76430fd7b05cb58d7b0587ebd82b76428593af60add90addba71776e52e2efb01a9e545ba0697859d5bf94b0d5b8d3bb41ebc7b37a707ef1fbcbf36a6f4e2de708d6ee096d62abd7875e3ff6707ef1fbcbf38b79be0e10d289b54c271e9abd7875e3ff6707ef1fbcbf38b79be0e11ae89abd7875e3ff6707ef1fbcbf38b79be0e11aec930e0abd7875e3ff6707ef1fbcbf38b79be0e11bb72c8f0efef1fbcbf38b79c20dbd8bb913b5e323bfbcbef3fce4de718b7024a91dfdabf797e716f2a44e2d5da9d7978bcac8f7ffde7254e38f5f343a74ce4c6aed792678ec06bbf0d859bbcf6bd207b7af938f7a9b3a3cb6d1baadfa0670bbd88587af73a31f1f7cddf5fc9d38f3c744f0df273e21613b71c93aa778dec3d36bcfd9e1e72e362747bbec4add5a6773cc26ccd8db977a3c418be3d35d38f599cbb179ed749b13a37daf609c78e8de73eae13666c6f24d6da27dc26c526c4e8f77eea24d8df38b2b6d91b5ee663baccc318f349936242629dbac71a3decf71a317a69f7a85b999f9c538ad273edd0ae8d78d6e8055c563f740cdf919baba33ee3e58ee5a06e85b7e7daf1adbf742dc6e5a06dc6ad4d19f5b8c58e6a57bd037))) (branch 21 (branch 19 0xd1ba145e531eba8f8dcf9fe1f0e5e0fae5b8ddb977bc22bd58c2e2fbf853bb72ec30adce2ec4d7c79eaa784f29e9eb78f15d7e1e1fcf183b3c27a4f6fdf878afbf4f0fe774f09e53e379e13d25d83dc6b6f69f17c71d438ea186fca066fbcb622afe5ea777afcfbf6a9e9ebfbaffffb3e41f9fbf7efffcee9ee0fcde7a4fb07c8b60d8af6b213e0f8cbafbd3eff3d379dd69d7994f7f54fbe3f3bb7b4e1a11bd44a6c6955eedb6dd37edce9996839ecf4e7a07870e6dc6f5109afb3e6c3ddd53962b639a7c4baf329bfdca6dd8b6c36ef8cf7edba73e999b762ebe968339e815c1a91e5474ee54fe1f5eacb4f07d71a782ab4deb31a783af869bfb4f276d35b70777eb8d3c1f7c34dfda6b620eeded34970db8ad50270fe5a077f59fae7edb6f6c417230d8e9cfbbfacfd73f6db7b622ddd389b56ca7fbe62c9ce0e71ed7136e2f7fffaf62ced9abc56047f2dbe6db7c9ce19b85b7c73839c36d939c34d39c1ce3ca084e09dc991bb7997df5566bd4eeae7fdb6dfae7d99f92dbd9b0db8e29c89f6b886dc55eae7599ff64b7eccfb37f2637b6e09716ae5d52333759ba157acdeb3bfec9afd9df6efe5c6f26413635ef6a4d5eb37aceffb26bf677dbbf971bc9904d835c7ba278b37eeb3fbc98db64eeb37685dfd9bf677e4d6f2646bcc8cdefecefb77f2e37936266d675f830dbbc31b5bb67a49adbbccdbf7269e3f32652d6 (branch 20 0x75b8dd6672c36433961b21cb40c36430d90d7b05c7f0a7dd05c7759af60b5ec161b20cdec36438ffbe9afb5d1e09d97bbfcb77e17ee867db69fd9adecd4b8da9c13c72fbfb77ee6fccade5c8d74152b084e7daf603bfb77ee6fccade5c8b689efeddfb9bf32b79722db273ed7b01dfdbbf737e656f2e46bcc265337a6b4edb69db44b37b6e3466b37b6a7227391318cdce186b1bf40ce5ba131bb5f4734944b0d2f9bdf6e857cc0eb71b0bf0bebe60771a659aee86bc6d742d455ab75cf30c2ff3fc61c53933ee8e5a0197bdb991428dfa067d41f08e5a067d83edfee85a898dba471a6becfbcfdb7f1a73e66f694e938bb99bf7ec16b7e7dd491e1b544cee2c8fae9df9c798e585e5f5f8d3cb3b6e76fc223f552ec1ed23a797afd2651eebafe2627b7f26603de0ec989ed23a794fafdfc4ca3dd7dfe4c4f6fe4c4f69f9bc989ed3ca7c83ec6ee9f07d7becafdd6fee7ce6146bc6b741abd7ef5ffff67d58907e7efff901f9f53fb79e53e41fa30849c5aa5dfc3afaebf7fecf8fdfbf7f7e7d6f3cc1f237ca7bd774e57d556160c36beaf5fbd7f7fd9e56241f5fa2fdf5f9e5bcf90c48e38d357a8bd7d7fd9e5fbebefdfcf8dec483cc6f4509d7ec2c1af1ac6158c2d78b3afefe329bf6dd333affdf30a188f145d271773ebb0ab5a1fa33cf5afd4d1992185c618aa5dc0c24f8f5bdd72dfdb0927c191fb94f35f7e9e5fcf2 0x9f1bcf2b092ec1923cb78a77397eb7ef3271862af5fdd7fdfd93e0fcfdfe64af900647f3227f6f3227c4fb07e8a5cb65a75fd5ebf7afeffb3ebf7f7dfff9f9bcf907d830e0f2fd74eb7f72d455ebffa407fd9f527c1fdf901f207f100de7e83fc53ab4ebfabd7ff480ffb3fbf203e40fe201bcfd07f830d6b7fdcbada7dc24e898707f7e72930e0ec9f1f687debf9d1bc9f1bee9d7bfacd59f3a9813a37ca7bdf0938befb5f986bbcda05261abedbb74a6f27f7b96774df4f4ee687e5844faabd7a93f061dd2009ee5fe4fc987f64f49f47f7e4013f061df2049ee5fe4f49f4201bc9e93e8e907f8c1ea13b880f57a40f482bfb102fc823fd7c833fbf9fd104de7f44040818e374ee203d5e903d20afec40bf208ff5f20cfefe7f441379fd1010206389016ba777eeb2af481e905ff6205f905f20ff104de202040c4c204a30658e905083f9097217f9109c20dbe4f50c7c22078f50778105125183d4146294809dcf8fe1e44127a41d5102f4823bd74843bbf9df07677441220df90677af908777f3ba20dbcee8818105183e113b882f9d357a41f484ffb106fc84f90bf8846f10288281071c71277105eaf483e909ff620df909f217f108de205105020e38ea93bbeaf482e907ff6209f907f213f106de206041479dd52777d5e905d20ffec413f20fe427e20dbc40c0828f344ee20bd5e90620707484102fe207276205106)) (branch 23 (branch 22 0xfc8410383e428817f1028846f102882810716d9082abd20fa427fd8837e427c85fc42378828107186a9083abd213a42ffd8847e42fc86fc42b788381091810975484293689b5dfc86f90ff8866f10b16ef6a4f7f21be43fe219bc42c5b8924d826c7f79363910c8ce5c76436e81af60addb8de43e9ddfefac5347625dee84f1feef4d8b6137cdf607bfbedf97af1b6e816e91efb7433ef7db740f444495d66bac89fba926411a1b54cd9b2c720c78f1d0397776c3cb0beba6da6da48f0cda9111c46e20f759ad98110f6d9811091920a4c633444711bbe451d20442467f66e211091920a225bd9b88442464991bba59a90613a2af59bd227fec443f227e457f2225bd9bea13204446b837abcca2fd5eb37a44ffd8887e44fc8afc44b793204444e0cd092bbafeaf489e915ff6d9fc044bf22be45fe229bc4440898df29b77e0171aa6fe3092ba9d82af489e915ff6d9fc044bf22be45fe229bc44408982676120fac2a9abd10eb37fec98fd9bf227f110de1f04c89a843acd57502e913722a877ea6a05d22e444f5e221f9120ea05f22ae467f222f844b7c87f08ae2640888de20529df85866d2b96b24ce9bf1aa6fdb95386fca4c87b88806146be9d7dc68d774ed66c54ec1dfc89f915f8896f11116e34227bf915f22ff114de2263ce34a77e1dfc8af917f88a6f1131c75662d4cebfa14a746be92bb98fa43f8989ba33104 0x957015e7ca37ce9aa57fc18af59bd77ffdb67f04e58a9b9fbbfe457e1eb15112de9c9320dd1c44024aeda3e9aa57f0139ea3759bff6d9f0098fd9bf77fe9c9b9bd8b04c8c32a6af47fa8dff6c57e8df66fe4c6f4e862c6f94e1bf00be612576af47fa8dff6d9f018afd1becdfc98de9d0c580fee3a54f7f10f8ffe9cde1f1043a3f11becdbbbff9377131be53b98b1be53ddb54df42125759ae74f99495d66acdf037f4b3566fe0ce8e23fa4aeb35d68df7683e69d366cda9e9f3ec28f3ec5eaace7a86c5aeb358affdb670315263f66fddffb156726e6f66fe4c558504c8f28652cd75a3766cd5ea7f59bff6c5498fd9bf77fe6e6f66f84c559d04c8a6e5ea59aeb08ecd9a91ba9eaee2eb36eefa1dfa9b8ba454afc6eebd7498fd9a0ee2fbbee45ff222b8dcdf2cd95f98bc22799bb09759d04c8a422cb4ebfefe8df4ffd9cdec58c7bcc12ea0e335d28dafd9b3cbaa4feb355dc5d77dc8aa1dfa9b8ba0b2227af373f7783b8be455c8bfe44570896f966cb1799dca7337613152641ba3105b5511b5a7fcecefecdfbbff37379323166879ba6da7bfbbfe457e225bcdd14e3088addab477f7f227e457e225bc4441fa29d5a7bf913f22bf112de22231e966baffcec5db4f9ff244e92bacd7291479826750a35c3760699ca34b35891cba991d634bccb90498214552bfe0727aca26575ba4c6fedb38044a4c4e4971fad176b) (branch 24 0xedd3a57ecdfc898971bd9bf90894989261b314ad14b35e4cadaff753b68e4dddb6821455ebcfaf6bfb3abf7b17717df474c5fb37c23cb7b37c224a5c4e50758c59565a6dfefeddfbcff3937972296eba6d79f2160efef6fbebf3cb79d637634f7f7b7df5f9e5bceb01fd38ead36ff7f10fbdbf3ab787c63d2cd75887dd4e5d993e19b2cdc557ad00fc1d7b07b77d07e0ec3d3ab1ec1fc79efbe8e9803db3fd9be007acdfc8f2decdf003d66fe44f83ac602012cd5362af5a1d7b7fd9d5fbdbefafcf2decdf089f0758e3244a6144b35b3cf7ed635eb0568e22a12cd7ca1955eb43af6bfb3abf7b17717df474c5fb37c23cb7b37c26124f83ac79ba59aeb687dd4b366af5edd7d5fd9e5fbe8bbb03ede3a6c0fd9bf002eb7b37e004f4eb07984b8f3b5d3b753efe39f687e4f6f4b8ddb974f7f1cfb43f27b7a5c4b354d8c470258ee56859ebff34ed6f273df52fb27a5d63789fdf7b1d209efe77827a756f63d13d2ec6144b1defed0fb7bf2eb7b1ff227c716844963bdfdbdf7b7e756f63fe45d8f3aa045088ee363229b3d4d93c68963b442585dd843f43fa4fec86f63fe410b0a3ce24b1dd613f753dfd0fe93fb21bd8fe1042c283e479d5275ff7f09fa1fec26f088a77549d7fdfc27e87fb09bc2229a258eeb09f97dc43fa49d30043f9df0042c86f63f8010b0a2d09648858efe87f49fd90dec28c3112689f19ef875bb7 0xac06992c77bfa1fd27f6437b1fc261471d5258ef7f43fa4fec86f63ec06142770858de87a59aebfb14b366c536fd896e4985af0991d625bb0b3cbc356c69e54e1a0ee4909db4f67f866fe57e144e7bb0de8f08b1ac58271cec72f2eff344b35cbbd9304086473359cf7d50d7afdf37eda259aebf66cd9cb3a75e04d9a90cd673dfe4e376f8032cd672c43427772e66ca2b3a6d68613aa0596d27159a8877c458870788a2318e808fd87eea7d0c05c1120831fa14312044422a8ede71c4cdc421f122bb83349c566a58aefe31f1ffd39bce3ea6d823c6b8152a84a70d2388c04b35efe3ff43fd84de9d18492ab78d94d8d2b0df805aea9bf6e54ca53258aee0dfc7ee87fcb0b939bfcd28fdc716ba12a2b180c28d7de607178dcc3c5c68d7d4c35f79bb1a1b95afa5b4b3510efa1b244663f91f96c5db6bf010f8129f8c7d0ff42fc1296137b37f04e51e2d8166a9941866bdfc6fe3ffa737a5441be8fc43fa25d27f964730dbe53b98514252cd73e66ff8cd78c25b48877d0ff6daf03e87f44fd0bc04e586dec28ae8df29eebaa6f83eda7d21db4e14f511b5e0309887f49ba57f2852c9e42f0190df2c3e61453096d2716b43fdfd13e93fa1780c86f612c384eef326ad2546f84b35cfbb966b7d72966b7b7e1951c7a5b49c566b58fff37f7f43fa27e8581898986de71fc93961479833eb5ca0ff7f43fa27ec36f61444338))))) (branch 37 (branch 31 (branch 28 (branch 26 0xacd7a89127e9574bfe595cc96f938cb0f8e3b099115c3cf6346f84b69b69eeb94dfbb65eda73dc7f5df6d3e7a5b49c566a21dc11134f932043cf6dafc043e261bf44fa4fe85818942231321bce3f9337f261c5b096d221defe89f49fd0bf06437b0e30ba7bfa27d27f6437b0e2b949c5efe89f49fd90de71d80c38c2e888717a9312be9774ffe59dcca6f938cb238e3e132625b4d292527159a8877bfa57d2ff1118994de71f099be132635dd3dfd2be97fb29bd9318dc13527159a8877a1512be9774ffe4444b3b8447f4ca6f938cb364278e3b099bb099314c18d5028e2b3510ef51e257d2ee9ffcb3b994df271966cb1b8e3b099bb099315c37c25b4f6ddad729c362ef9a51f4b6938acd443bb7b0fc1282dc0f496628edb5f8087c4ca7e97f4ffd0b0088a64ace6f38fe4cdfc843fe4ca8b612da77253fbfa5fd3ff42fc192b39bd95185d3dfc4fe95fb25bd0a1875be52717b255632938acd443bb7bbf89fd13f61b79c7c266f8421fc2428ac4f49c566a21d38e2ee227d2989804460fd8980446064b79c7c066f8021fc038fe4c38e288127159af7f4afa5feca6f38f84cdf09931ae52cd734ab17dfd2fe9ffb39bd92b2a2dce9f1f7f4afa5feca6f64c50ba4e2db79c7601c5f324fa64430a284a4e2db7cdbac78edbfc747af617c7e50024e2b3510ef7f43fa4fec86f38f84cdf0843f84c28d72966bdfd0fe93fb21 (branch 27 0xbd8516e74f7f43fa4fec86f6144d3749c566a21defe87f49fd90de71f80337e0021f6030a02624e2b35de15a4e2b3510eede634f621ff0bcfb0728af2ec4a70d378e9bc74dc72f0d375c2443bb7bb3e41f22fe3449c510ee1977b5e0e2db0938bb7b8e5e3a69722f66b387f8efdb449e13da465159b702443e6938acd443b2cd90971d03cef2c6eab8d5c77c7839c5bac4e1bcb1e779629d636c33814610babfdd0c69cf96c58d39f67c51ad78d853c6fcf96acfb7437d017d885276f67d9f05f7c32555b495d38acd443aa3d9120b70478b8994e0e11cbec74db4e14e37cb6a50ba9a75df6deda942e95566a21d51bd9b9043e4d7d2aada443aa363b3a6f10f8388984aab6951ce9bed86da2bbbcc2557bbd0bbdca556fe3a15709826aa21d51bfdc255546f42ef32955ce9bebaa994aae74dfc44f4aab6966b6d3db6a4a117b370622c12aada4aed8ebfcc36d1bae955b1d7d68612aada4ae942afd729556d37c4955bd17b6d1baef309f709556d2716f38e46174165538bddfb618d1e7b96779eae828479ba4a4db49420e383da1c6929250a9e58d2d04e3f830b8fd12614a10717cf4aab692ba21df687cd91795f1087c16c2554ae9c566a21deefad282555b495d38b795ff2dd296d37c4b55be555b4dfee12aada4aedec9ea6e93126d4d90cdc1cb1a4c6c90966b8f4aab6938acd6f38e266e2b612aa71546fae52ab7e 0x1095538acd546fdd29bf8c2b96bc29623c612aacd443aa37a2c488876c37512a35f4aab692bacd443b7b371087c58425559adfba537b2a3dcb5e17182174aa95d66a21dbfcc2555b4887546fd729556d37b22258ced86ea3df497df7d2aada4ae9c510ea8f6608bcaf8843e2b612aa715471a6ff3295551be55443b7caab6951bf6c25b8999602c752d922c9aa65b899966471a25b89a62bb25b8f9d525b8b0996032c058ea5b8d12dc58eccc13056d2574e2b3510e85b05b8ef0063bca780e5c53cef961ef6152c4da2749ae49b2216691cbced5ee3e768b6ec68df4e1a971d96c7522b3e778bb6655af7af9ce3668b49b88d7186a58d3bbb7d33ed07ecd17050f0a8c50dde68d7457baa5b757baa0535eea9ef52d9d7b08c0832c6cefd7435169432e3ceecd8ef3b5b772d4ebdc7cf51be9ae9c2f4d76df8e8fbb935c3175d08b5bbadbad0b757a3b0b606eed746eed7422e00aed7457a39cdc777fd9a2c04c1ce0ab0b426c26bb429f6ddae8d9e1a9637d7a9e1a971d96d9b0635d18df86c261b09c76eb67e747e5a3e37a6c57a915a367ae8b6e5a31faf17668b4138377578bbe9af14271145d00e0b4413533b215b217e02de1aa12853d0ae85ffd853f0bf8f7e9ade1301519fcd00af5425e85742ffec29f85fc7bf4d6f0980a8cf2e7c3e01557a17d1effb4d7e3df41fd80de1285426c79d327b9feff8558ece17ccec)) (branch 29 0xc25cc2a578e6805ff5e8f7d06a853d0bea17fdb02182fd07e85fa6c305bc2a1811673805d96f5e8f7d06af50ba87ff6c08613f41fa1fe9b0c26f60c3022b1ef3dfd07e85fb05bd811107b885f43ba2ff2c4e61378185831efe7fbd37ab9ea7cca738d5e8f750bfed82fd0be87fb09bd3618319eb1eee9fefcffcca78eb757a3dd42ffb60bf42fa1fec26f4d860c7bba7fbe753efa7679f7f7f9d90f583ddc42fa1dd17f9627309bc0c2c18c253dfd0be87fb09bd8319c73ff7d385dfdfe7643d7094f7f42fa1fec26f60c61aaf1d6c27b3cbf7d3e0856f7f7b05c253dfd0be87fb09bd83186e43c75bf7d3e7efcfb8d9e7f0d96d4e1779fd285a99d9eca1f87c117da3ee5d9a45658dd5584f51fa937f6c2590fd0d8f5f4963bfb1d6437b1d63430a33f9a6cca876757a8fd48bfb63bf486157d2584fec2590dec258d0c78cf2e7c3cbb2a1d9d5ea3f523fed8efd23e93fb21bd84b1a18f1c74b9f0f86af50fa8fff6c67e8ff48fd8edec286346fdab9f0dbbf8a363f3bb66fdabfa1ce76d8eb1d9c26ff3f37cf7334d9b36120f53c748d443f729fefe3b8e4f7f47fa47ec76f63467fee53fdfc771c9efe8ff48fd8edec68cea9ee23fd22e93fcb2398ede061634532d4cd5ea3f523fed8efd23e93fb21bd8d0c78cfe6af51fa91ff6c77e91f49fd90dec6863c6729f047efe91f49fd90dec658f139eb1a9d4f9b840c61bd4d (branch 30 0x3dfd1fe91fb1dbd8d19ff9b841561bd4d3dfd1fe91fb1dbd8d19f4f1c5c349f48fa99f048d9b073669359e31cbb295e3ed8ec4bfa6325fd8eb2565b7b2164aca8cd23ce549b3b3f1d94af1f712fe98c97f64acb6f642c959516736a4fefe95f4bfd94dec8593184e7bfa4fd2bf64b7b22277a4f9cd2ae5fcad64f633db7ce7bb2cb21cf2e76f5a93fbfa57d2ff642ca6f64c71d2e7c3e526f16f7f4afa5feca6f64c79dab37c4da95ecf3db0efffa5d8ece17b259d9cdbec7e652c1ecf2b4a44b05ca9557a97d4cffb65bf4cfa6fecc6f60f90c95950cb8c12af47f878efdda63c8919cb196a67315b17dfd2fe99fb2dbd1165467f39456cfbfa5fd33f65b7a22ca8b39efe2bf4bfd94de89184e7bf8afd2ff6537a24672960b9456cffbd119ceed4db8d3dfc57e97fb29bd1229b9263542ba99d9839982b19c06be7678e8ff496f60fe0c6fc125cfe70830563380d7fd25bd83ea31bd44960d305633fcde061637e1e39d9b19c52f7f7b2949ee3e8313bc4bcecf3dcbe6505d5b3b36333335d8c6ecc4a57a1a9f082b05633dfd2fe99fb2dbd83e432a34e6deefe97f4cfd96deca8b39efe97f4cfd96deca8f3f2c67bfa5fd33f65b7b2a31f62d7a46e3ad4f8582f7f4bfa67ecb6f6546fd9a9f3bf8a2c0f0e1bd1ec5ea7b532c158ce08dfbfa5fd33f62acb6f60f80c6f019519fcb056338237efe97f4cfd8ab2dbd83bd18d 0xbd195083d8d5a9960ac670fefe25f46fd8adec1dbcc6df88319fcb0563387f7f12fa37ec56f60ea60c6d6a1062be4f8a619e8da9c3706d4dba3672d4f994b05633dfc4be81fa7b7b077e31b7e20c539504982b19efe81f46fd8adec1d6d98df384f8cffcc90629ca960ac67bf897d03f4f6f60e9f231b5e4418cf6ea9be7bf897d03f4f6f418cc4b6deb7a9c5c1017b717c3e764e9b38d93b3d9efb29d6796b289db3e3a1efb367c743df66cfc3e761f8e8743e9df54f53e1f3a9684655d84bb39d94ccbd44dcbd365acc7d27c50a947d29f555a1cb7dc22b34a7eaed4edbccf8f4b17dfead77ab0ccc0d2afad333034a1afd5598b5a3aa6cf8ea835616c7d56662d486cc33d5b0fd43f662d086bc33dbd96b3a1a50d5714cd34537dd75598f53faa0b63ea8b3167ab61fa6fecc6f674341c36428f56d374d5ea6f53d6c7d50672b61fa7fece6f66433ddf29a3eeb4dd3a53faa0ce56c3f51fd9cb41bd9eb2fb1937a31ba7a9eb61fa87ecf6f6734e74f7becbfda7e9dca01a9a5459fb41bd9eb33ab923c6f94ea7b9bf7f4b2d662ce6c518ca596dfb6eae52cb598deccfc36ddee52cc59cdeccfc2ceb18d3a533a9b2cbe5865ab61fa7dd43f965f33f996b39bc0c2cc71ba7a98b61fa6dd3ff9677331bc0c2cb671db8ef7d97fb4cd3974a6b3f9667331bc0c35c92a37ca7bcf63f7676fe947596f75ca51dbf6ddee528eb2d))) (branch 34 (branch 32 0xbec8c7acecf70ddb0ea6252b61fa6fe94b31bd96c1babd4c57617536e9eb689d8b63ea84b3b96198ad87e9b74ffe59dccc6f030b2e19ee339ea62d87e9bfb31bd96e17ce3a4777efe9ef197acdf6533559d4d29a1fb31bd1fa7a9ab61fa7dd43f967f339bc0c2cc6bf4e89eefc7b559fefdff3de1b2147aad9ff3974f23acb6c741fbebf9cb476fdb3f7f3968eb2dbf1efe7dc26ffebe9ddbc25a463633b299ba1a89a8b1c45bd565acc515ea6f53d6c7d504559cad87e2dfa2b7b2d66433d5bb521b13ee1dffbb6c3bff0deb4f8758edd0be69cae3fef835a76969cad8f1e9d40eaa1af43ba2cb63ea622ab61f8b7e8ade1b0cb77ca753ef3b8f7f3ee14cb63357a1dd165b1f531155b0fc5bf456f0d865ab76a5022753e755f3761ac78f3d6353b1dfd3efbb9bf539f65f1ef41db19e5da822c48cc5ab3bb7fefd5b752076945ea6202c456c3f11fd88a037a2acb56ed4a1c59ce623b314b5fd164356c3f45fd0d6237a028ae139e88ad87e29fa1b7a03bc47ce7d9ee5f62bc2ddb7ce7bb2cea501f88ce9d814dca087d39db7f9f9be7b999cf59dd6a038ef78e71ddda9cfb8f67c8fdc7b633a82398a5e08aa86f45ba8ab63ea6202c456c3f11fd0d406f45865b39ee6fbb16af4455f817452e2cb68ad4b63ea2ca2f2c21ab61f8a5c5bf945e436f030a043119e5da4479777e453d5e8b2be9741ae8ab68814b63ea64a073 (branch 33 0x1396101555b0fc1ae23fca1f20721aab7818516196fc1a73de08dc236c394103a08dfb673bb7389555bdec783e3194cd20d2b3ecbca21b1d4a4474516c3f16b8cff291c8ade061550f50dcf58d8d1e1ac6a51aa9b8223633679ec5f7bfefb39c747eef9dfd3df994dfaa06d8ca3e60d7009fbacf1d1d221fd7fd487b786fe010adda94c8b39d4090d6910ff87b78421be4409fe6f030e139cc437f787b3043314b97ff7d0f9cfb38d3e8687f6f9a162cf077477761d3a8219f6029f1ecf7853d0b7f28bc8ade0610f50dd5b3b7b0ff599cf7d3bc3f6c6753979f67c1bdc7b6328fe374416c3f14ff5286de1ef8e76f74416c3f14b8b7f28bc86de0610f756ce7d9c7776a73ef37672f320e8d8ef94f75d537d7cc38ce5a90c8dfd21aedeec37f681bb1c3fc77cdff0fd8cadfc32b323a1aaaf68f82ce59486aabdd7f2ab9ef08cfbf965328eaaf7472b6cc6566476c77bf96578c1a86beb2b6cc0d557be3f21ae7b5f8cfcfc86aabdec656f8232bc6eec75f37f1ea395b556be73dcdf762dfc7a594d8ebf1102965363afae52ca6f0fed8e3d2b6e06578c8edf5f6d96776ebb1ef5e3f37ec6be96578c8e86b786fede652cadacab7fbedb2dd759d7d2ca435bf6cabef7f5f4b290d6ff7db196578c1aaade1bfb59cb290d556ff1caadf2ca43555bf63e652cadacab7e8106d2ca6c8a51cec8b6c8bec8cea56c950ea2ac5c3d4 0x45b1f51586ad87e89fb0dbd15465214c588ebe9d916cc5f7af467e3b5223170f5156c7d4b4c8622b61f8efe91098de8aa32c3594addec58a7317bfcce7e8cdfbea9ef7ca73e457de77baa515bf3d1a770b42c05eabba386d5d432c5c3d1d5b1f511315b0fc77f4c6f4551948586d0e9d9ecf679f4e1b57862e7daf55cf2b0f9dc2d0ad17948b08d1ebd19f8ed488c5c3d455b1f52d32188ad87e3bfa442637a2a8ceedf447760b0d65380b4ba39d917a8658b87a3ab63ea2262b61f8efe98de8ca42c36874ecf3eb77a46dda55b35917d39dc330b67447766c5fe32a26c7345aceedffbf6a4b48752c358b87a98b63ea6a62c3596ad87e99fb0d65b7a4298b11652cc50fb774ebd6b5dd44656d98b7edaf55a8758b87a88b63ea2a42c356c3f44fd86de90a62c475e54dbb4b50cb170f4756c7d444c56c3f1dfd31bd2161bbfa72fdd9ba537e1b90e7dba3b033a73b23b45128a2d496c3588b170f5116c7d454c586ad87e89fb0dbd31652c477f4fbb34f7fcecedd17dd5a7bfa7dd9efb01d97a512765173cfa92d8b87a98b63ea6b2d5b0fd33f65b7b11652cc56f32dda5d3fe72f3d67bddf37cec6fdddfcebd57dc35febcafe69c6dd1d7aaaddf45b2972b7f0b7e4c5fcb6363b3d0ec74e7a1ea656d9d63ac74e1a1e1fb1ae7b195b613176d670486c77bf95be94c5fb344cefd656d85ddd3797b3391b997d865cade82def)) (branch 35 0x6c73cfcf4baf4b95be4d672b6fe62fad7e9cdf39d963994df8f59cadf0462fc4b637ec658badf670486ff595b556b1c8cdf865cadf28d8e72b6ab39bf0959ed94ade52deb4d9ea7d73d9eceed4e18d2b7d3a56f822df128973b3ddc86ad5b932939f6b9eb9db0cbcbb619f51a1a8cb11910b950e7653704fa4eeeb3b7298b343ecf776bbadcad7f6e5635ebb96ec1429367bbb5dd6e5317f0d0a2577c54f4e76557777bef6adb66b64a95da8b170f5616c7d5a6bab61fac7ed76f6a2d55acb65dcaba75ab56b5dcd58d7aad4aec5c3d585b1f569aead87eb1fb5dbdaaebd55acb65d754dbaf07ef8a9598b87aaeb63eac3595b0fd5ff6b37b556bb9e8d3b95a16bd6b95952bb5562e1eac2d8fab4d756c3f58fdaeded55acb650ffe9a9d3deffbf8e2e7dba3ef83facda319e571f9dca50b5eb5ed573461a9152ab45ddbe88ebdf2958b87aacb63eabb555b0fd5bf6ab7b450fc2d45ace133456ed68cf5c54a5e9cf2550d9ea6a5662e1eabad8fab0d656c3f57fdacded45aab5de5dbf47c34b3242d9bc557d643ff80ffc98bfc5956e5d9e87d57d4b555b0fd63f0ff59aab5dbdacb4bb77487ef20fdfcb7ed52b3170f55d6c7d586b2b61fabfed66f6aad743fd6d79521ff1664475256c3f56fdaadec86dd28dd1bd274f86c2b23958d5edd29be6cef9ee643f70321f493b190fd85655b4abb177372eeac3556b2b61fab7e1 (branch 36 0xff2e6ab7b5d5b96f5b7fc87fd2bbe319bf615b7f4d857472b1add3dccb55b32f47aef56d38abd1ec51cac6b76e95b39bf6dd38e8f32d578ab4bf590ff7b539e7f55d6c3f58fdaeded656f330d2d78f590fd99dff7eeefe43f556e3b61afd8bf609bf5e57f3c76c3e11e395bf85bf262fe5e1b1d63a73d0c3fb532b6da5b6758eb1d3c743d8f1ff73d8cadb098bb6b38321b1d63a6bf9b6cf595b6176d2ee3972b7a0b7bde1cf3f3d2fde972b7c9bc7bba56dfd7ed94c87f6bef1cadba98bf12bc3fa6f95be4de2af3787f7b94ada9d5ed6ef1e3d5f78e58bf12f0dfb1962eb7d9c190df3639a8dfc72e7c3e39bf8cbc7b652b794b7ad3e30fef7fb1cf67b768f3c6ef1cec656d64a624cee57db3c236767af0b08e9ebc2c2366d256adcb149b67673843ddd67a79f6bd0b087bb9a4b515d8b44dca1e45bbaeecfc61f8b8c30b75fdb95a57bde87bbb775b95a75c396c9d0f4bfc16fc1975b2bfbbb5e1611ddd846cedbacf53846bfd3692d9742d1c5054368827ac87ff01ff9343f2e8a2d87ec0fdbede86ee14d21ff040ff8954c062e1eb056c7d611015b0fd83f901bdbe905d75487fc9aa603170f582b63eb0880ad87ec1fc80dedf48287ec40fff03f706be90fde41fbf9a1f26a980c5c3d60ad8fac2202b61fb07f2037b7d20ab3c7a6a603170f582b63eb0880ad87ec1fc80dedf482f9ab3d1a43fd0eb016c3f60fe406 0xf6fad0fe90fa73def2eff43ef8a58a26f9435a1de369c07b9e579f90ff8272ea8518b87aa8b63eb01a6ad87ea9fb4dbd0d6fa1ef1992eb76b4dba0ff03c8a4bf590ff79a1ef75516c3f5cfdb6ded375f487fc99a1f4ece3d545b0fd73f6db7b4de3dc74b24c2d9a8aa6ab3b9736bb83ff2dbd9581fa4537dbdb683dbba5a1ec6b5caadbb4bd602d87ec1fc80ded0f69b6b7d687adc7a772e6dcc01eb056c3f617e416f6dadf480f8f7ae69cbb1458a275ca72efb6537cf72c5fd1b6b170d7db7b3edf5f9d1b8eeb5ba59f6e8ebd56dda5d7a4f1df0876173559d9605b9586eb41fb6bd3058bb9bf48fd880dedf778ce9b1457a3f9dcbad96dba6652162e1b76970df057ceab9f61a3b17d6d577fcfaf98cdfe36c46ab6ff1e9e8cad87eb3fb61bd21962e1dbdbee9afb3ea233fcadfc2df9317f2cbeefb1d3ee88b2c5f5afd7d2b6eabe6fe3d2b6e05b755f9cbdd52b6b7d7b63bdca6ff7d2c5f8965f77f194dfe653dcb43b63fcadb316d84c5db4db7dacff364b63b8f4ada962da9d5fefa58badf36dcf7822ff329be7b959f7ffcb6df2b32ff95bd05bdecbd7d2b7c9abe0f62e343f25a9a1ff02a42d0fcb6581b983b5ddc7709687fd8656dc5f3a4d0fbf63e6ee394c5f5b5f79d2675fdb650fa1ed35b70d38920434d6dad7a62fe1a184cd582a3a8cb49d22f2d0fd9b2b43c8e8c2d87e8574efe59bcc16f03087fe4c5c2)))) (branch 43 (branch 40 (branch 38 0x8eb67acf559fefd7d3d02b61f8c7e8ede02b76f94e7bfcce53fe63aacff7d3f462021a0b0b067954fcb43ce6879dd02b61f8c7e8ede1fb098b8405a0e004e7a30b61fa17ec16f4778e1cf4616c3f42fd82de8eb17e91e6621296d91bb5a1074b7d529f021a1e02d9a01687ecd959f41ff936ab40c08758c86ad4415995a01145115569a8cfc175595bf80f482a3ad9fcbbcf627632b6cc0f51def8fc87bddbf5cc82c060f7ba7e56fac07bdabd672b6cc0f482f79fcf75f905f1c87a4151da3b1c1fd6fc87bdb17abfa390f482a3ad9d9dda3efc6875bf21eb67e5ddeabc7a56dc0416fc6528edfe72a5b385b3b6b8f51cdb65f6ff1e9eefc653dded9d4d98bc41755f3d2b6e00f482a3b79070db290f51dbe763e7a56d4b11dbe7cf53faacadb81b3babd6fd8e3d2b6a597f194dfa0182d0e588aea42a29f5a01509652c85b680e8029729f2cc96d4b7e5b54cca4fad5f08d90c81d903fc38f3ea9db17da9be5e3c7ada1f54ee5cfaa74b95f7b96c762f9b789a1f6f50a10b9f6f69dbcfa9765be17f876c691347a157f87632a1d50bdbcfa975327d342f7de68dfcff52a79f52e7f875c66d1ccfa9753479cac361f6e572d90c1091c743a1de6ba7712c346e3a37bafdd1e72b043463a1d0ee35beb395e8dca8aeb7d4728779ae9dc4b1caf7a37baf8e8cfbcbcf5394fbc36eaba516bdfa2e7d4bbda3a1f4d0b636e87ca863 (branch 39 0x73e9a15147b61b1a1457d428a792fa9ed8bef0f693b1cae5cc8e4be7d4bb924a1f4d0b6d0c8e7d342a1463d8f6c70a183db1af2b8eabefabcadfaaeda2dcaf7dc687d31ad8dbaaa5f79a1f4c698d0fa9750a39761472ed8be661779a1f4c6a94245b9586aafa634fa973fc383a7c10c390e87bf147e2964f87da768a7c774bb0a99f473672bb2867455e4b9a303574c3d5df66f3ea9d4189b8e061b84462bebc157949a9cfaa76555e32e5ed3e7d320b1c44ea2c56373fc3bcb18a6abe171f51ae4c763e1f6c8cd2ac24caaaecc14fb4e22a077075d50ec81d91f4ef30872ef7958327efbf2b2b8c9f57c7d572c7116b951abaeae3ab928bf823a9813b57a7579d2cb2273fc3a332a90b061434ada52c69dfd244c842c918779128892e3ea9d5337cf12e9f52ea79f48b243b83aef7d35ea3c7df0e1e499731e6fd11fb7b009fe1d396f874dc24cf59c4cea783a83a9f52ec79a7cfa4584c9c783a83a9a7cfa973fc3b933ca43b83ac992e79b1f4999f51a224b526343c74fbe9cb3e1fc9b64d9224b1a72b45f0dda5ef9f4d69f57ed2d328f3eaf97d34be9df5da9efb977a6a94b9f57ce346ae9adab8eaf3abdeed7eb63cf3e9bf53c43e7d31cf741525f5bebb54af25297f9e65698721d0505ee8b45a95e5b044f87c3c9b3a36ace4a3d61a5bdd941b9a375f5e0b2def32b0dfd61c18b9da5ba49a2873fc3a9709136258dd 0xdbe171f51adae263e18e329f55e3e518f2d2b8b6f6a698e4edf54eb2e5f327d5f1f55cd5cdcdabcbe3f4e72e73fc3b7ba313223a43b83acb990c7543a390abc67ea9ad4f34ab1e8eac78b355e89366e1927ada24c157a9e6943ea5d8f3e91663c1d41d44882c7578514cadce3ea5d5f46495b8ab35f18b9fe1d1941dc1d766f84b92e1767ed76a4167b1e3453ea5d5f3e91657cfa973fc3a2a877075953a8df0d96abe1bf4b94b3fe3eafd774fa877e01df86349926ee5ebae9ec79f5bebbb0d52ff3cb2eb2a2f7a5aa4382ed52c422b43e1f16f5328ed3476974b092faf87d4bbde9c0654bbcff3afca31ea1d883b1157f42a7765498d232778d84fae972b092f35f765f92ecb91be6bed36135f973c87c35f3e970192cc926892a4f8b8184be1f528c634ddcaff3cf17313e0bebdfa6816e0bb8316e117a2837b37e31c08c061751b09292f86a90a0c70e461993bd4a4fbe27cd1698721d04e86a43e1edf57ca30e43a09b0568292f752a87507514e1fe1da59cc282443eab9d6487507519e1a9cff0ed2cf0e43a09306a5f0f594c2fd1f57cbc3a83a8933a61c8741320b305e8272f75329b705d8f4b8698eb343a83a9a706ac84d824f3fc3b92a111a0c312c2e6941ab9b73f4325c19721339fe1de94c390e8352656f3564bc3a83abd4390e82ac1460850d27aa6cd82c436f07d388f06286dc34baa8721d04a833437e09)) (branch 41 0x10c287bea19160c106a5a70f87b0e43a08905c83643520990cd8612f7f0f65415e08705b8fd8d05082a413e0930d280e5ce01fa5223c10d221efc51f8a593e189defac29e7d006f39c953455d5d2e6aefb379f4ca283034f161a2af293379f4ca32b138cb97b4b9f4790b1c42ea2c37d53bcb14a6abe171f4bbb93198f8631fc6f8706476943914d83157dee68fa1079cbbde56085f7df9593c64fa6b8fa6716388993951abaeaf4eaf3a594faa7465d56de0c2823cb1a77f46610b236f245c2160214b8fa6515337cf12b03e98253cfa29d4b2228f1f7c3879225cc79a9837a493ea9d3a6e1227aab4f63bcd15efd3c3e98263cfa29d13271eaf79a3defd3c4be9823ea9dc99c52c4c04c973cd94ea0fa5dc42921cfd17167e25e097d3049f1bea9d199e37c395a0f86ed1f7cfa3e83e9af69691439f4d729a7ce16dc2bb4fdf72ef4d428f3e9ae71a3574d5d5e757bddadd6bf9e7d1fe29e7d1e33dd05397d3febb50ad25197d6b32b492e09ebdd16810f0796b93121f0f26c68d9b392875868ef76506d69f2dc4596ef9958eb1c5bed2dc246027f3eafd4b789a913dbe171f4d0b6b7d8f86380a5d578b4f9423cb46e2dbdc3a638bb7d382b2e3f327d3bc7d394d5d9c9abd7e9ca5be7d5fb7b9b132239d2f016f2187050e8e22a7197aa6ad3c47c18f47463c58c15e89366e18a7ad9244153a9e23c3e9ad63cfa2e063d5e (branch 42 0xfd9f7bdfcf033060afd5e14422af38fa6b55f4641578a935f17f9f57e8c94bc166f84b72e1727ed621c163b1e33607d35aaf9f45c0af9f4d69f57e8c44bc053ea37c36471f0dfa5a858ff1f4efaee7f5c77d9fc6929cdfd6a53d8f3e88fd77494e5f5dcb2d44b5ef48e37e0b98296011561f0f8b769947519bbd39edd0d2f9f4422f4eb31a5ce7d76bf2847af654fd12fbb4b9eb45220c518f14a2beafbde89c9a656eea51c66a92e4c721a3b4d84d7e5bf31f0d7cfa3fa142ca126694b9f17392e1f0fa94231a6ecc7d773c5d2c48332f7e914b305cc18b688c7141bb99118e0449274d1b0928af86ab6e0c30e45c25f7a945f7cc49a2cc48c04d821c3e1edf4ef28d221a9055825af752aa441821f57ed2c461411e1f4e53ac848832c3539f57ed2cc48c048829af87ac9617e8fa7797fe48e244e9a441320b1063825af75325a705c8f4a8678eb31221a5053c84382473eafdc94c88b05e896173060a7cd39fa112a0d19097cfabf7a4348c0528343798a2fffd5220a905086dc309ea1b360af0d3c1f4e23417e1a70c2eaa91049832432208f0c187bea11120bb0535a50f87b48821416e0d30d4825c336182bdfd099505686fc1663f63413e12e18904886143057291c09b50bbdf821f3d8baac15fe10f7d457c3db05622f7f42613fb0960ae79ba5fe1155efa84f87b60af7f42fd82b9ef3a7f73dca7c2fb7bf730ba7b 0x7bfa17ec15c7f8d3f9d8a104da87f08e5be17bf784ff0e7d8955efa8af87b612c45efe87cf7e473fe7beb4309712f9f7e5286e9b517f85eeabdf51df0f6c458cbdfd17f622e3fc71fcead1427973057d89651defb7bfa4b19fd8cb217183cfbf31ba6df612ff38edefe87fb0971fe39ed0c25ed2d60ac470478be37b7fa03eb09fb197189d4ca23a5ac1588e09317d7b7bfa5fec8594b91252dedefe9774efe59bcca5cc71a52d60ac470c5edefe97fb2971f7e3f9cf7952e742779ef744f253f6c77aa2e59bda393ef0f27c15727cf795cde7a8f83013cf62f830d3cf62f9ec5d1b517ba988cdc0fabf6962b521f4e53ac666e021f3eafda58ef87ac86a647d3bcbc8f3a6cd5a6b51232f7531da95e991d64b52889046e7d5fa315a9c479fb29a9448e7d5fbd32efbfd59ab4d253d65b5288f83ecc6a511e095d559ab5122c1261efac66a24487c3db356a243824412e08abdfd3bf69ad448d04a866ae44eb553ec43bbcf6fa3cf7b8f9ee51e0aa9f0f9626f3de1f3de1dec59de2c67b8c7f4c8d5c327573faffa595f926632aaeae3ab9dc8cbf5ffdf76479a2c8bb33df3e8fa0fa6bcf87bbb37df3e841e51c92faabe1edf1f6f85c23af75322332f7d083ed5c33b5775c7d3bed2cfb0d0cfa116cfa1199d68c69133af26cb847e7d3bed2cdbb3bdb4f117f47d0886e5cfa1c39cb9f42219f4ef9f0f5a976afbe7d08fcbb5))) (branch 46 (branch 44 0x8a52539d2d3969f35389bd548abe1edf1f6d449eef6777c37fe455c69ad4498bdd4cd8d0f5708b93d352c35f50c1eb62365a7cd4e2a77a915aa455c6a513a099cfa77d19e4d4a73f6746ab4f9a9c55e2bc917215f9f4efbd35aeda22e4e4dcdb7b6b7715ff822b76f1726edd2dcfac9178b3dd959fff2ba4a82abd65c6b1178bbdabb9afab9729e0fb6a370b9dd95acad253825755969f35388bc5192a4b8d35a89260a104d87beb2aece29647d3be2743e1ee5a7cd4e25c9624b724de71a6b5123c15e0b30495efeaa1d848aff245e27c9565a9c46826412a1a8b96aa84e8636c31f832031d028deea653e9af6965be84087598fa6bda59af87ace7d083cbc9b3a645498bdd4cdf4ceeb3c9504ce7d3be8cb26cfda04ee7d3bef4d1beff523a507ad126d7da44d82875522a4b827c3df5984a87c3d91524c13a0a304b5efec6fc8e9320a10455cc58c89e6c8d45955492bdf594f87b24af7f657e47492b9bec9ee9645e46dbdbe89e7c457b9731b248ab94b1b4e4656c7832d3cf6ef83336bef166d52524c5efacd7c3d9317bfb37f24a4a496931738513e0cab599c9304baf5eb37eceaa496ddc01efaca7c3d936092bdfd95f92de75132092b9e689f06570662aabdf59af87b262f7f66fe49496931736b2827853c20e46639ceae156babcc38435c3166e9d86768f067ef3de2d0e0d166fd02dd80a2d2aa4d49e9457beb3 (branch 45 0x9f0f65149abdfd9df93927a4d5ca3b6ad7a470a233b9b3f73680557beb49f0f6515efed2fc9c93d28ae68db679e22f3f914b3d13e2d0aa4f5efad07c3d93d7bfb43f27ae6bc09f1d57beb41f0f64f5efed0fc9eb8fed46879ef72a69a5a5646af8f9d5c2ad7539bda613b1f1bd945ee9c4dbd3e3709fcfea7387086b87085b456d2d3a1a8d3ef2d5fc1ac929f5ad79747ca5e5b096a776534ac95d7bfaafe544aab5172dab4df6e6fed3df81af734dfc4ce7f236aa84e4f0a74eab91a993e69d3725ce5812e4e8b51ef7d2f6e6d55d343e83553c299262516ba6a9339ce1446bc931b72dca6c8d8e7b76e5309e14931b74d738513e1262e4931738591b24c5cc61ca8973184f0a4a2d74b9c2c9b75f739515e64f0a5c8da72b846e64f0a787131e10735d13a2e4939728512509dfd3b1d122a4c4a2b51ef9f467e8b4fb636e3351738511a2517dd2e52dd64b85165c6a76309d8915263ee972379ce1646fb9a2ff86da1f7a5709d893128ae4b84fe7fc1fc8e6d0dc1a5b5f52e0462e1a06be3046b70e2fc70eb7edfc740b7fcf59714e471d3fefb63cbaadbd91c96f68ec7072a3c1cd839c384b1a385266ea7b85266ed6e7e1dd97a7ca8e54e5747ac74d8cad3312654ccbdd4ea31e0f4ebebb0d3cfabf47699b8d53f7718f01af9f57ef4efbeef0f531a6e7aef32d19b01aaa3acdfdd9bacdd354c498d32a664db0f7d77199 0x3643e1ecc49953326b83541b57bfb8ff31a654cc9a60dd0625c6573ff98b8f4e87264eb7370eea7b5bab5175eba2a765531a654d4bdf5c8f87b32a6a4c6bdfdc9f9a531ae70a09b54d139755eface7c3d9357bfb3bf26ae6bc09aaf7d673e1ec9abdfd9df935737e44f0dfd8cb3b59c1397ce14ec8b92e4d3ce72c09739d5be13cfa8f5d04d7ba7136f72a89bcfea73856e4d3934ff0752793acb86add76e9776ba2c681d9b136af7f76fe6d4d8b93b0edc30b9bba5d536af7d77dde0fa107cf87b937f386e5efeef0ec3fc9b78ddc6d4dcb862e7f231772268bbfb372f7f77fe6e5cd7813dbdfddff9b971fdadf8134ef9471dfc29f0ce9eba2a78393632f24d9dc29a7b7bc534796f7cf797cdef7be9c32ce0bdb9ede1a726dd1361e3e0f2e7cf795e7628e7d83d25e99aa2ddd876d16eec3ae8a5d69e7bedd7e704e49cd352e4ec3c70c2d0f3e7dce1dbdfde81d87f93971cf8e49cd70c7cfe46f84f0a79f534f785134d2e61813c29723cdc7d4f39bd035c2dab6bd74e4ceb7b70eee7bccbcf8c69bdae9aa62ee7bfd4ab91efb1a7f472e853cf8def3cbe707383e111f34f65f3e31a6f79c1cc6139396636ab9c289735d12635c0eee5457992735cf7b592e5708f4d1cbe7c6f79c1cb689e7c6f79c1ce7bf66bef3279c1c9d8c9b5739c37f4e4e8eb777312634de9d1ecd706a8e0eb447665d3c634de9d1725ce564b874)) (branch 48 (branch 47 0xec613a396627b71ff0db43ef437b3aff2decc498d37ae7b8471e4e598d37ae1bb8e8bf91cdc9b875b0a7b7d545eb1f592618d87ddbde1d0fcb752afb627aec8fde30f78a7bef07f647fe10c0800e64091fbb84abe101dc1fe9b24093fad878fc5a042893e758a30fe7beb9553da7c4fa93d7beb0df0f67b4402425efec33ebf7e1f13ea20127a425c8c3d868797eff71afad206f0d79fb7786bcfe420b636f13fbc083f3b2fc29e14f9d97afb8109bdd18636beb61e885e90ccaf0be43c223b2462ab24fe105ce13d104bdf593720df4ef9f0f7221e44173821a090bdfd921d87e41c881e107c213891c2051068858242e60c9d39085d1e04327c7cf6ec4247af487f91154422215e707be912f87b10f02217bf910215fc422215e1010d021d739c38dd085e6436e643dc06a8855efa433e1ec42af7f21bf10c8855cda4304f1bb853cf71faae14e25ce7be9c6bd037b5027853c3842bd885edbdc708bbcfa8673dc7f5d3e5bc1087f74ec111ee56489e04503ff95443af7d221f0f621d7bf911f888444a21d72d22113c089c2222abdf48a7c3d8895efe457e221e750895cc354844d57be914f87b112bdfc8afc44ae6f22993ef72bf74422f27636919f811a1f88b4462e7be84668237635f7891d429fc46223573084237c3cfb9c3b7bf91df88d5ce70e10d70da4769c9a1f429f19563cff0e72358e15a3cf6efc75f79fe5 0x4b96c2747c7c3b841c8f1f3fca972851629e647ed7dc3b08610107dc084dac90c5f8d7d8636486e2d2e09c8489863d925f97f2b341276fec7c3ca8123d9094a1e24bb812a9c21bf3a85fcf62c4976b25b8771a20c3804a77b74ee7b89f097396f970def2c0970b768adda2a24c6499a38933df548aa24112889544b225d7be922f87b12489444ba2417bf922255fc49a25534224172123ec93d4929ed25c70c1f31f3a4f9d279131b6ead4935ed26c7cf72a0b5541b6884e6c77dd3909d125dc09e4fbe971ff29f7dcaff0d3b2fc09f4ebf13bc24bb81409e3f4624ba9287d5913dc27f9c13c89f5efa515ca37d3be7c3dc892e13bc27f85173824913a89f450af7f2803b0ff227384f70a0e13fc27113c8a044fae1d3b02774e4280c39360a1d051092e141dc0a34fbe143dc4a4fae9aa27d144bdf4a07c3d8a1451228d13ebdfca0fc4fae7194f02813cf6eea89f5efa503e1ec4faf7f283f13eb93c0a04f9df2768f9eddd5913fce09f5efa505ca27d0e9e7c3dc8a1e704faf7f2803b0ff227f84fae6fba7853df9d86db27c949401c6e9e6511557be946f87b144bdfca3fc50a28971f626fc69efcef076dedf09f7f93b1e14f7c73fb9738945a721476f7814827f851c0a28aa28d1470f7d281f0f627d7bf941f8a278404fae117bdb1827475ff3de26e6506fc4fae7094283b7bf947f8a25cdf29d1ef9efa13be10a3e1) (branch 49 0x4fbee7ddf9c2dbd0a473dcb9ef1370c5b697ff2929427952fb732760a6f029f815097f005377894f5453a2997be94ef87b14a8a65efe537e29572da27cf7929b70da6aaf7d29df0f629514cbdfca6fc52ae3e4df64f6fe26d29b4e4f029d3afc3b853770ea14d39756dd370d370d37ce9ae42a0d95cf6efdf50a79e5b9c283c50a7eb613c3a9cbe1070e15cf7d50e1a06bfe309c997195c6e8e544f0a72dcd7812e7084eb86fe9f7d2fb0347275ff8def8fbea9146295ee9abb9d173946dc0ee5cb613a3e314ab9cf7d5013dd33e3a3f7c2957052f3f91c1dbbcd36c39fd3fcfb8d263c4ffc6dd027d3be723c78f63d6d1cbf9717dd6f9e1dc2520cf061c05f9b5d1ec95251e7bb1473a45471d321e3b8b4bb2b8d105fc9cbb0958c2d2e9c96fc79f30f767044e41e128a685efec033bf97ff033a685beb9181c9d1b174f8f1a638953ed2a869e2fbc0ab4ebf13b485067ee0269f3fa667eaaf7d745c9e7d35e7c3dc8aae42e13bce0aa50933af7f740761fe50b8cfc8499d70bfd809e9c8e8e44f7e5db12fbc8abd229678ff92b3d5154bdf4ab139f83e1ecce89cfc055a2a97bfba3f2ff802ad33ae738509497d7363c79f26307db9be8e3c52edb092fbcbb9ee3f46e70b8b158ca4bef3dc7f5e80e1660971cf7d38d7a073dc7f5d3c7a72333934ff2e2fbadb3c3bb86ef3a5b56ba1354969612caf7d2adf0f64b44e602c2 0x2a97bfb33f2ca4b5c2673e49e4ccc786dfe5d6d24be71ffcc5981393b17d9db1148ebf0eea2cdd7dd89c8262f7f66fe4c5cb689c9a7bb7bfb37f262e3e47f137d1392291db4d3bb0f76d93c7761708f1b591a4bef2ed7fcbadfd325455d7471a30d01ce1415abcd93cf7c917232e9cbe5ce7984dbf424e187895dca891289e1b7dcd7812e6fe9e5dafc5344f1fa323bd96228fbc6ab7029d239ecc5bb8461d8d54e91c2835d7965b25ce7d3cf7d50e5db6923be72fb73cc27976bf70c3cff18e7bea811f9fc8d53367278f3ec037468e4e49d12fa6e7c5ae63e3f43dd8d63f30fe1e5b3cc3da623b8a314338dd929697e74db7e14faede7dd1cf713fc9102860ac96128ae46cc9d12fbe9b5c29d7b775b93cf6f7f760761fe450c9678d7c2868b29ad70dddc7a7236b44e897dd2ec7bf4f9b0ff473ed7dd9652ffe06b5efedafc918050fe0784b2b8f936b6827444aa5674f9f39c251f2279d7ce4b9cf7d09de4a8497dd3e7ddf0b8bd459eae525f5c7d4fb9b6af1352dfd39096d8e89d12fa6e4e9884ac765ffc0ddf83dfc96fc9182be12ab9ce1ae427e31931a36a384e89f52b3af71f7384a35f5ee3faf7d38735ca5c11cdb29d12cbcf7ca6e7bf172e71d034f86c771a79ef1373d977ff37f4e897d373b7bc7ea658b12e14142bcd92e4e8b961a3f8750a79f18fbcebc5ee7fe37d1cfb5f716d5239f1b23876bedf4634f)))))) (branch 75 (branch 62 (branch 56 (branch 53 (branch 51 0x3ee7dd6fce8725bfe7e9fb6343f4727278ddc6ec930a744be9b926343b0957e5fee32931f39cf713e19ce391c91cdc9fde87589798d31a626e4989853724c785354870e60c4d3a265ef78392614dc931aa2ae28773e739c31949b972b949317292580e75ca82638bd02744cbc6178d2e095ee544b95c2744cbdb130a6e75f3873ec74a9d1729df5aa5ce50e3d4d1c7b1a38dd3a26b787384eead9f1a7444a2e7bc69d1e7ce13b8e8f1e9a1db1d126354cf1c3b5f398b3c0b752e46e50e72b84e89d1262e13bb1d2a5c2fb4f4e8997b63850614bed52a41b631c53df39ce1ae478830b19e5f5cb613a25f4dcd5724beb91aa5f4d54e4a12e63dca12e61471de46af0b9430a098e3d3a3b132f1853a26e6a9d61cb613ca8373c347725c2a510fb8c24c2931f34b9ca15f3122bba744e294173dead2695cafa7604f24c29d12fa4c50a1ce70d722b471841330a4c5c2dc17df774621a5e7ce7284d8917514892d726c354a4522e79a26c49c37f5347bb39e65344d893985924b5c9731a03a24bab9cfb876bef3b1943bcee35cbf5f53bbf50ec6020bb5f71d238753570eaefc765f5f5b0fb5e7249906e8652614e897d3724c4bcf666813105182f761d392ca4dc979b1cfe339c652fef329373db9eee97f83329725f7d329373639c7c98b48272594985f7ee3ee6db43fcc2b84e4b2930a6e5c2ff1479f736d871ea687f8453457 (branch 52 0xc68e3dee0ff087db9c7a725949852625e7b3f438d4e7c98c0c55b688aaca4e8d8e7234b2437f2652614bcb9ee1392ca4c29d170a3cfb9a349949d1edc3a38f4e4b2930a744befbf377396c2724e897d263c34771f614b292fa77a738c25949b9262e1278a30f936c1f6e131afa725949852fa6e5c14bd3921bf93293724c5cf30965261498b84def729652614dcb9c6e9652614dcb92ca4c29b971f27be0e8f7d2ca4c29d13724c5c23f71840e6526e49897971f613523cc2321949852625e5cb651944c4bcb86169ba3399498570bcbff9a1a593b1f2de95876f71a70e11f1839f5fe754303b131419ab625d833556de81c6e6576c6def302ff79872d1f63b1b7bddfb6fc9d8f986470d7def02be7ffa971d53960133b27cea9b1c9d8f9d4ab7386c726dec9b78bfd8ea9b1e5d925dab7b8ba03cec66c3ab6f6c6b8475dbd85193b1c28c9c9c28af6076220d36250743443a36696a2c3fa1b21ec15169a30fe86c8b31168d21c3fa1b238c250e9fd04fad914653c108b2e6b43b15ee932c7822f3851be1a92df4d7b4a93e840875d8fa6bda5daf8faee7d083cbcdb3a6c24cb4c44d8be1a9dbe9ddd783460d9cfa77d148db3f791bf9f4efbd3d2fbfd4e6f5e86dc1f7a9b60e7d54cb0c44d707187c3d763461f1f548cb0c459506f83a41ad7c2503f6126c839c34572df932c51be1a90df459ed28afa1a99d4b7d167b4a93 0xe3ebb1f435f2f35ce99521a2be1a94bd357aec6243479f462ee48a82a4fdda6be7d18bbd3bbbbfd4daf5dc54c1f781520dbd54cb4ca83643e1ea5b121f1f514cb4c2835c1be194be1281fb460db0c45cd2872658a28b54cb4c45f0f52df1f54988b297c2503f68ae5339aaf87a8af8fa96c45f0940fd94b9bfe4cb1dd28b69f6f7a4b9d852d2d5ebb0a8be1281fb4535ae5b5e326173eeadff3de3b4fb7bf932c30965363adaf6cb1ab1f932c30972dbfbdb3afe4cb0c2594b95a1ab2e79c396ccf52df0940fd94b96fcf52df0940fd94b9fcf3b672e85534ff8584d7953ce1e90f2e77c7c52f829339f787862e96ae4f2eeb9994b452a2f84a07ed14a89957225f82978f9c0ff1d6acb479c68af84a07e1784a8b96fcbfc2baa5c37a2df0940ff86f45b45737ce786d8635cf3815bf0f0f0c5b6de7dc22e4e9ffc2dedf0f9c6edf0b9a2518e1469e5dbf6d3fe88978ff2eda74a946aec39bc3ce155f1f5d9776be807f9f2f5dd265e36738654d6be3281f85e336ae73d1b2b9a3b3c355f0f5db7773e841f3e3ebc24dbce1b17c2503f0bc26f5cebb679755731f97394e5c8ee363c1e0db77e81bb7c2e632cb9e18bd793e1281f9c5727af27c2503f0bc2715cb7e7af27c2503f38ae7f3c2d972dbb2f7dd9734ef2865796de9d1e70d3aae70b8af1e6538e8ee307b95d2e6d6c69d1e5d55ce576894632e7862d19c5ef7fbe17)) (branch 54 0x2df9c747edcdfd2577bb672e3ebbdaa6c65ceacf2c9f07a73ed2f5616d89f4f6fce29cd3a2755c9f07978f9c3c3cecd7a2fe1785cb7e72697a7fce6b98ce7f728e747c7fb9e673fb9b7e5c9f1d884b95e565f0a3d7467af47c6503f39ae3dffcf46a174f387a7a4f3875eaf8ca07e178ce8b8f6c2e7da5bfb2e6c59ddbf3de339ee8e747bdbdc2e2e430be112e75bb973c2ce70612576bfaae51cf3868d570aecf8786b354bdea392c27d5cd128c65c7a99713092bae51cb92e65d7c855ae5ef2a5caf8b71a25189612e6513fe6fd1b1fe12e7e0c24ae971ecaf93851dcb4e1cd3285faf28173abe9c9e70612e7baa79c184b93e1612e3efc286c6f7c47a6173ed2b7ff9c9612577bafa72584b850fae7be26c633fe7ba3fe7479c0b8f7c28eced5ca05cef7c49a7fab309fb22724bd90ae971ecb9dc32b6fc97bfc2bae5b397395f2e3fd5bd7f9d8b09ef851dcb9a65ce7fab5b4e9ffc2a7b23f3fa5c32b6fce8b9cb65e5cf3ad6df973fe145b4f7a75f4d8f612e3fe4fe76cb20c2b05b2caa39c8ced1d0dcd8ec6838be4f3730611e16552da614cabe1ebd9f1f5f05b4eabe1281f93530a654eeb9876f94f3ef79dceedbd2e7be9c9afbf730dd479c75c76f4e8e4f3870e7270cdd7ce5b29e7dce2e708d71e7dafabee1f8470d550da3d5674747f72bae787759cf84a07e4d5ce11d71d576f4e8f3e72b8f3ee1ddd1ce8e8e (branch 55 0x8b9efa747479f39cfb8773ee11d7d6c344a382cb3b559d59b9b7f9b8832b9b63c3179ef08a1fd6a97b7e767e5b4c29953aae70a3d747fe7a37ad0ba3730870b3c3c1c4ca7fae67c2503f0bc2614cab9bfa74763eb62843d4230d579f5b1a7abf43e79d5638b6ff5ccf84a07e1784cab9bfa76f77b7bfd5676385b3dd3db7b9cc95087e557faacb9a2518eb2ece50ff8af43e70c926b5fd5e7badb887c86e9734e4f0ee1acb9eb287f1c26ae493570cbdcef943d4538690e618f2e70ea3b38e626e226ae4b91ec4d5cc3acd0dd3973d649ab91f04d5cb3c652e4b94f59935e52943f29cb39739f70ec355b2f9e1dafb08d97e7f3a39287f96c49a929ef5f137270a3bcbc61ebca16d54e012bb0ec652e4b9ef836a5c252fb49e74ff9d1d8929ec95cff5626b03894f0d67affff9ec5be137d39fc929ef851deaa1bd874b9ffbe6a41297f3b40761750f43ffb63ef61f2763655687dbdb1b7b636f59ec77d991e1b1c3acf0e2cc6c70eb3b7b6250e9354125a2cad96d1e528247783aca6d7d38d11e040553ca7083faf87af17c7d7d1c17c2503f3cae73ca9f0d57c3d78be3ebe8e0be1281f9e57286b52fae838ff38a154e8e8f38396eb7a250c1eb39391e3a1f5b1e040339f1e7bafa382f84a07e7f4f2b9a3c28a1073cd06aec3a723af83c5154d4be1ebadf1f5f46a5f0940fce09e57386571edb29d1738f4d57c3d75be3eb 0xc4d4be1281f9c1736ca5c9a9d6e49a9e1b9776f870def2edcebae7248fba08ff950ee7b13ebc36268738e47891fc0e1657ee61d3c7288fb6b9f39ca5c7a5c973ce771e9c9e7ce6b95729739ee91c3127c6e73ee1d86abc3ad8ff393b1c943fcb2cd4f7c28ef2e5c3574e49bb2393e60e3ed2d1e5a1ec687e4dbd933b2eb213eb3a3b0faf1f3836ebc573a404b8f84a07e1785b69fd71fe69bfa7bc252e7f3e3b1e87f48efab92475ccb9725cafb8ca100e68ec7cfecc9091de0c92cb1091bfe7dd596216381063dce8b887f873d2f86c7e594e08fef1224414e4e8ec72f8e579bbcb27ecb5043250784a4544551530f87a41be3e9082097c2503f106b9cf2a6abe1e906f8fa420825f0940fc41ae3eb45c7589c925d77fb9b310ef095b311116cc44c7b9ecb304525065cd57648311694123b3eae64e1760427d9214462507f9f366fbb6f73ee11d988d48ef7eb3a3ce047f21cc3a79f11fd4738f4b92e11f0f708623ee872dfe3d2e6bc523e1a1f7e4fbaf410e518e1db24414248f3afade3573fa847fcbc7c61c3b09ecc474ec9125f43a092f00f2d2454ec449c7322c3c3e1e6462c49451236a88b4462f87a463e3e91c25a0452231116be1281f88d5c24f65c89b8e645851d57c3d231f1f48d2d508a445af84a07e23171f7d6ff9ede69f91331ce155f0f5b6f8fa4589a82d2f84a07e22972d9c8998aaf87adb7c7d22c4))) (branch 59 (branch 57 0xd41697c2503f114b8ff067db5fce8f3afbdb2a6bb70edf972745cd3e354ec36c93f3ce70357a5448baa2297c3d22df1f48c2d22297c2503f116b854edf95249d278e70d7bf587c6afe6dc6a6bdb2d3845e8bbb04678f991a044a43fad557c3d62dc8e7d083e7c7d23e446721ea682379c118f38eb89117c2503f0bc223970d5d18baf7eb0fce376e73cad246c8898cbaaf87a473e3e91e2357c2503f11cb8f34fc8898aaf87a473e3e91e2357c2503f11cb8fb9893e9127c4d2476ab3908fc9d1c924fe59490e7673d89fc47223d7347249f01ddc7a7211f9090e92623d7c2503f11c8925cd727d89b653a287bf1cf3b352e1270cf6f85ca6ba79915bfa493f7cee9c5e693ad8f0ec355d511f3a222e2493f48a3fc2f0b8ff34e3d090e926f84a07e1784492e6d94b9bfa7be7dafad8925b322c21f73d7b86d73ce89461fe6df6369ce19da39287f911ff224fe5aa87758e9d54b5087f4823fd23bcb9d550f6d59d8ee31943dcdefe50f502f7efbe8a13c6d923ee6eecc514127d679a7e493b39fe156ce493f467d58b851de9e59426ce9a6dbe8f4f2f9434e5a701de1396628e3b8dbd56c791d7250f6d11ffa738f4e8bb925fc847d9ce6b911f783ec424fadef88feb687064e9ec493e96c6de24fe4fff6424fcedeefb3274dfe6cfe212726c92a6e5161849250e780b17ac93e0442223fae686b1011d77888ff984be1281f (branch 58 0xb09372e088ecb927c08879f750df0940fd84b8fbe9e71f927c0884446ceea1be1281fb0972d9c93e3a86f84a07ec25c7f833edafe49f02236773ec6db71b0f9f36b8c48e357a439d8e88884447da3c517ad07c2503f6224f5c111cf38fcec44469447515f0940fd88b9fcec44469446369cf9fed13eb114f31222143fad75a0f84a07e17849eb823bb9e57ac8884447c03a18f84a07e16b8f38fc8884446a79d0c7c2503f0b5c7dcdeb2221d3111d9742a9110f3ed80cd1f3b45c743b7a6ed0c9c3bcc6fb7b23bf0ef5111250ed1f3a953d9393936f6176493e326dec2ed9681314b82ba4d446a8aea873b943fe3274492888fca8709479ec4b9874a1fceb4492d0e23fa4e11ffce395287a8a392223deb6bf1b94f4e8925111b688fe939ae4496baf1e943f9d39c652e57c47fe84a367dca1fc732492f0e72b94a1e9626892523eca729e9d1d123fb4e63d3a2e11ffe111eb51b1a39ebdc3603875f22236735210feb5411fe8ec724f11e75223c91ffe1255936f64ec69bb471d81d891fcec9b7b0bb276385da3b1a6ce39447f3b2763c72b6554bc9712524952de0385dcdb7619d86734e08e89449ed5732e6f69c11d128b847f73165f969c11d70a1f1823cd7f3b169c11d7095d473c6869c11d735fcb9cbf4e5a704744a3ceb738fcb8509f521c21fb92d38128b98d5d549b6e27fa44744a3ceb732e44a2e72f927fde04a 0x2e5b3971b7ddf75d53b1129e911d27ae16bbce54b9975d53a2e094d633d76570aca127b4929154b7409ec796c0dbd85def709c9b79a9ff13ffe10f06fabf24cf12fe4649a630bb8e55fb7bf6a6c6c2ee39ba18851842a63505d17e89341b49f5abe27a8c68cbf066d2cedca561af136cb2b6336dfc8dd2d76cf3d9cc789bdb59c5be44decacef6dbde6561be8e5c5aef32a654cac38105cac9a3f5b0ddd96bfb14d19397a796bfb1c713ce277ca8cbd0e84885f16cf48cf1757f0786cfc1f395f9f204997b35ed224f1388cf7d5337be77c88265ecd7b489265ec8caf66993c4eccdf2202443c9338993965c4ce9721ed7bd2dd2fc17e17b7f8752e0233e0933f76f85c7d46b6ba9867c0f863c0cfcbe1e2f9e6785f572f3b8b6f20719f0538067c1088edf54eb24719e3cc9f57c7d573576eaf5fa23cbd05e82e73fc3b7b7f19f0424ccfc5cc821ea8716a0b511b667e2f7544413609b14f19f02faa72faa72ff7aa0cecbfc2b1919f0382367a4b15e0af021fa9e33e07d4bb1e33e07d22cc78ad067c05685eebc233ff11ae67e71f52e5f54e8d833f08795fef4ff0e84b99facdf09725c5cf930257b1e33e01254fa97499fabe33e07d4b9fe1d09333f51be1b24cbe15f0dc9af533ff98d2be9675f493797d19931ec79f5beb93a26a5fe79649b33a2617b5efd13267c023697b7f87427ccfc26797379358cf8043c2fac17)) (branch 60 0x4a033e011b18f19f01e217d5397fbd727c919f02fa41426257211c67e139da6676bf2e790f86be7d2e013f627e44c4ae7893af857c37289fe79e25193126409c5ed7b84e9338997799f03ea9d54ce96a1cfb6ccf809b026b22ff7a8ce143d44a233a24a1f0f667c8fabe5199d12f02857ba89326519f013284043fc3b49026782bc3eab9d6c1328cf809945e8125cff0ed2df33a25a04d2f87a4b99f23eaf9799f00969d24b93133a4c812b02360bcbdaf7d6f9328cf8099426604042f6ff0ee440919f01a624cfc568135cb9f6b99f00a2c85ee7f877a7519d3c413617c3799f07a93133a4c810f027e0b506957bfb38cf80df025b22f7549899d26408e813905782b43df5ae674bf027a04043e1eb609899d26417204c409282f41360acbdae2e38ee6cdd3919cfb130fd3f5ded7c4d8cadb26a4d87b5ef4b75f54e8df7c34d1dbe1723817c3c5d1d7d37cf3b8b6f7568f0edf4ca2cbe7c9024fa6b8fa671abaeae3e8887d53b791da11e5cc86fc143a3c046f5449d3cbe97f2fa650be93a4b8789e92d4f3e98263cfa29d63c4dae7855e14261c7d3045f4bfa13224a57d2747d53a1345c97173e4de3c23b03e9824d7cfa608faa7423e8df0d9275f0af86e4ffae34afa34474a010117afa3435c8113f2fad6592804e2f6bdfa274f1817b7d5fa14427b973793f84942fa21974a43c463c6785f4d797d2cee4e825f464e13 (branch 61 0x92b91f2203b4ff7c35f3e8fe828ec51c89c95cf1205f0af86e52bebb9e2530805ed7b840defa6bd54df0e4780a4ef52d2be15ca25288e87c3dbe9de5189a8148bdd447936b9c8d30fabf697509887d394e9324dae7211b023b9f57ed247099813ebe1e934fa77978999d24d13526c09583c408d5ed7bebe49b5ce45644f41a617b7d5fb935c8b59244bc09fe5cfb6c52e43c73eafde9d467814aaf86ff526a4d8125028e0df06957bfba0bf026722f7549a936043c080813105a87beb6cbd02860ad0f87b26a4d82e409c811d078833c1697b5c5c71ff8e2ce09c1aff472b6f9f53dc362f4b74ac9697b5efadf2b605edf4efa38173ee82f73e9df7a752f86ff52b26957bfba8b545cc8bdd52d26787beb74bf0f87b2b25a4bd06982e2f6b8b8e62d729a2dbf7b5154b4bdf5baf87b2d25c5ed7171ca73a6abdf5b6f87b2d2f6b8b8e6fba68fbadb653a5bbd9717b5c5c70adcfea639d3dbdae2e38fb2a7bdfb16e7b6e94e8f0d8ba762d71cf5c3723e7bc065ae7f537dd3dcb9be53a2564b4971b1a561b91f6be9484b98dd2565cdb9d5dd1bba2564b4b8bef65fd4c5ae11b7837fe0e0ebef0d1cae8e30c9e2ea8b54be99d34af7d743e1ecbc97d34a675ed7171c5fea14dd1bf55efae07c3d97d7b5c5c730705b3e1b66eef7414e8d1f74baae47de174b95bc0270f7f8572ed0f9e584565fe1dd205f0bec4d244767844022 0x1d7b5c5c70addc651f38c74103a4887d35cf24745aa2357be91cf87b100887446af6b8b8e3fda1f7e6374f0d8beded7171ce79cfe63029fe39be53a2ff38efbc7723e7bc0785d2e4b9ed04276d4564dee18be37be7b174e2f8d71c37f7194e4959eded7171c7fb46fba7baf1a5c7df9be526f7c7634a973790212bff84d4ac9bd603630a78ca57f109af6e2fafb56443a11cbf984d5c5f5f05f564f774afe61357043f63295fc426a565cdb75728442fe21352b26f5cf374935602e2fa8f2ff50ca47ce824d7fa5787cfec92db3f3fe15ef326134df8defb03ddfc362f7e71f628c4baf753f97d569f57ed24cbe9ca749a5f55a3ef3eafda49b7c3d275f4ef2f1393a49d124afa8309744d2f6bdf49b125804c42f6fabf426573e4f892c026b9f57ef4502f86ff55f50613eaf7f2804960139917baa2495f50612e899813d0f7d2684c43e1ec492bea0c25d3ec09a813f02657b5c5c719b5cd3b2ffe56fe0849af6bed6ed7d24a7b5c5c731ba7b7b5c5c733cef64c04af6bed6b762d71c7d432d264268deea269f4d7b4936fa1021d275f4d7b493ef87a503e841e5e27e749402797b5efa4f89a85edf4efa136b9f2884f73e9df7a2917c37fa8a357bf94827f02f7544e40a187be93a26a1f0f626604f40a38138bdae2e39be89ed71733d736c36e64afa944ae624d69d926f32753ee4bfb5449fb4a0b00273bc9449131dcb2)))) (branch 68 (branch 65 (branch 63 0xc4ff5513c8a15efa513e1ec4d227113c8a15ed7171c84de8277c93fa9bd7d572acafa720e2fa720f7d2889985f0f7227384f70a1e704e2279142bdae2e39493a8937e2f1da514bcf7f831aa2857be944f87bcf40142bdae2e390a2f0293cffb2951228faa29ba53d454d3b2229b9cdf09f0e74f8c543df3ee745389b7a14fe37050f3fa95945a7c2bdda54cbcf40d25509f8f250244c7729762a1152bdae2e39099d15eeabdf4a926617c3dc8a8e70542f6b8b8e5b569d31dfda7bf004cf3f91b4a909f0e9af75499871d9172dc09d3a3739155025cdf09d15ed7f305438ec8be90a53b22b9ce88558a85c151cfea6dc09152afec3ec485568ecfc369592e8dec542b9b4a9d3429ce9f3c265142d45689f82661f74f0cb3ef67979e58a1e159ce47f68f928372be9d4fdd0beab8e6256842bbcfe7489fe142d748a48733a279e10a3870fbcbedeaf32455a2961c8fe717f2395139d2271b196e538139d2e42744ca285150f722a25c1514f6b8b8e50e95ec4ca285150ae4af626515089ceae12bd8994543c289150bfe0fe25928272144f7a79ed06fea7f1ecf78833dc62929372a2c14b12814c8f77582b16297b9626529b269e5f602f7995e9a7b32c12faa2637e658a69eccb281c348c748a4b3d9fbecab7df37294beded25a0af8d2580a55f0f6fa779a4b51428ab452a2bd7b5efa560a1a14902ce17b7d5fa14a297973e (branch 64 0x580abe7d5fbd168be1bfd451a295166af7f2d052d0b4c0bdd51428a5457c3df4b014a8a487c3d8a1451a2951648ab816702bd7b5c5c739945a929027c355efa52be1ec522f6b8b8e7b94e7a02e399ecf5b0cf40b7bdc27c39d2b8e7ace74f6f6b8b8e2ff0e5f48fadea1b16be611dcffe605284e65325f544c69d2560a55ed7be960fa6bd0b35cf968fa6bde8b65f0dfea2d55efe5b0abc0bdd51670f7d2b05943e1ec52a2be05ac0ab5ed7171ce144e9299ed7be958fa107d0b05cf966fa107de8b45f0dfea2cd5efe5a0a5c0bdd51650f7d29857c3e1ec55c0b3814abdae2e39eec95c72b2991399589d25867a03fc33b1568af5ed7171cdf64d8dbe5ce7992bec495cdf44afe40a56c6acb95d90acce914ab939d38d2bea5122955cc4b0d3996695ee8969516d86c05bb01816f2edcbe5a6af8ea8b345b2f7d2e1f0f62c95f4b7859a2d916ebdae2e399d13496997b1670bed8aaf7d2ddf0f62cd5f4e5b0dc030e16cbdae2e38ff14a4b444e74af755efa5bbe1ec5b2f6b8b8e42df32e13ee9f65ca245bf545d774977646a8b9e737c268c5d3dd389b7b3872ab8630b6e7f52b2ef4f81799e85e05eda5f726772a33dfe9b274fa5f8b88c0c096bfd93869b6e589b8d3d317bd22ffba4e0bf7b1768bc45ea2f917e89b5ed7171cce13e04e732f25d57be97af87b1368bb45e2f6b8b8e25473b17f233a20de25e269ec0bd97 0xa6bed8aaf7d2f9f0f62ed1788bd5ed7171c7f8a0afe7f2312f11256aa2d7da5ecbecac8bc5ed7171ce1813dbdae2e3828fadc09a3eded7171c7f6b7e04e19763722dad709a196bdd52661c76457c6e4b90a4d3e52a25eb98604f292f78ec8afbc1c5f538e45f409739e81bcbf09f0f869e9a26088efc8ace3b23dafa8e5bb83be94053b234e80cdfc9739d12e67b23e1ceac371ac771ae7a46144e7b83b8810bfb18604afa7298ec8b872ae1912e15b9fd4917aafec411f0f2a6270bc57f30acae7b6be9f0e7a16479f8617a72ecf030cb5fec95e36d97a8bf8fbcd71cf5c2ae181bf036ecc4ae3edcc2adfc2eb9fc8df09b1976309730c09db25c717d4e38644b92bec485f53fb69da61273a5f4a130cbdb25cacc3bb56d92e6d3134d3f9d3c36ef2e9317159174959a063153ab0bf873dd3c32f0d646270bae18bce6709f0302853ce42e92b355cc689e662dfd23ec62439998a8863d0a69ec785d25657db0e5364f0dbb7313202193e1ce9133885d34242e21ce144b99d90b9e540b7a17495916f4e2fb7abcc966a2e61cf7b592301717f239272269e176d8cb725ca7033c89717f437971a7c3e15fc015e8ba4ac8c37bc9e1cbed816b072818b0b8b99c27c2bf942e9edc7d9d8d11e7cf2dc9174b9cec374615778f2ff545fe191de2e917589cb748ef1e26767442d97f285d2566c49c7f8a62d764e196e3fda861f6309f)) (branch 66 0x8af6c49c7fc36d0fbd2b842ebc3e15fc815e8ba461ab8e67448ba5cdbd22e9730c0e5aae7643045d2e3eb782dbbdd8236245d2e3fe0bedef799280ae3ece5fc87f2257db02cd176b355fcc822bf802bd1748c3573c53a7211cf6bff58ffae7b8c09f8d92c34f12d0364bc5ffad1c7c59f58eca5a73ee30e30e26306748c5ece918bd8f5931858c5a597c7ad32b933a6a32c46af85cf511a8b3462abdfccc5eea88d4652f7d32c5da3157c3d88d45da2cd18a8cb8194bdae2e3908ed92d3c0bcc3756c37565fc2f0d8ee063273a72f2f3a72f3a72f49962cd18abdaf7d3304ff842ce9f4d7a19ab90ce1973e8cfb9a1c8d1cbe8efcbe8d10be1bc684fa346467f763295c5c19caf7f33c4778432b22f7564657383361efa6713308cc87c3dc8b3e18bc32b86870cde7059a315197033a066af6b8b8e09fe7ff2b31b4e3f64cb1650f6bdf292fed692cf89992dfed1865f0d37b1948b2465af6b8b8e1ae33a12a9fe29c06eca47676f6b8b8e6fb2167c37fc0fc713132d13b72d7beded7171ce1813dbdae2e396e04d9f6f6b8b8e6f84e8d8c25c9736e04e8afec4af6bfa8b9ecccd392f7b3ce9e396ff68db25cf55c73384f819bdbdae2e396d13dbdae2e395d10ced067e2686aefec67233d7b5c5c7062f3f91be13a39d36309738d139d2e4b92bec49c7e8538fcae6f33f4e4e3f6295fc018a8cb7bc95c5cce122feac52bf9 (branch 67 0x5cf2d71cae8395674479d8a57f2865ab8e3fc52b84e4ed90c55c5f6f4afe46da26df5f6c0ca57f326dc09c702741802cfb6786d8d02d3e74e3dc36ef899763b2f9f7ba73a46570c5573498d3e065e4b37264aff60b1db2661ea3457d4bb43efc3e0686434708f2e1a1d96bec2ca68e74e4fbee7db3d9e74d3b21ecd2de3f7d9e81ecd3dc4d4e23ba8c58454588d2ef269f13fdca91a7d5465233d1a08d34692f7d32df0f632d19e8d0469a349194bdae2e390cbd93329343f9d27cc1f6b3ef2f03461a632faad3d927b8cafca765f3a7df6435787096cdc29ce9f24bfc9795f660cbe13fd564687096e706822597be9ac4cc2f87b9197c7be12dc3579c1969ed12c8d55ed7171ce7c32b84547b84f873a571ce329cf40eded7171cdf74e7a067be4eede971910be6c1274d2fcd4917b445451ee04550a88aaf7d7e3e1ec4522b284550ac83daf6b8b8e7382fb1b8dd1f99de2a30557be916f87b15902297b5c5c73cead08b15182abdf4977c3d8965ed7171cde4bc69efcef076dede5684e88a8c16309725cdb74e8afa431339257fc97f305442e2ffe52d809e54f23313c0d6ab7235d2ff52e26c06181546b2f7d35df0f635d1acbdae2e38bf89b4d7d3e16476cf3a7df09fc54e5afad40a1c4e67091995efb9caab9c6897395112747d945b2e9d82f7de7c4ff39c613efa9cb704770a38e544e8e749369c9737f4f86c4b0f 0x5f544f1d18bc81acf74d5df28aff68c213e1f7c359717f8a0aa8a4a464ed2ad2359736ef929230a1c1adcfe47a30e7919bf25ef3361560d93c9d11230bed4d9afe178767b35ef67e1199de04953d9393846c19bb33692fb9389b6149b93b2f9f6fcedf78cceb266f3ed9bdf2ef3b2630fadf267337f8e46eea3b7b87666f4eb06fa33dc6349c16f72e5f600c981a70bdfe317f8e4656ef9770c2cf3b6f6185c33ba708d946fbd8d8448a3651988de46fa3817b5c5c72125b26cf85fe3cbeabd87bec6c2386ead86eacbdd26fec7c45c3ed65fc2e5ffbef2e4466f0e07061b4f81b7de670a72ded7be1dc29e14f0c0e30c4e2b2f97c6f5fc4e5d97cbb970db445f703713cbbb1b1dc0e34f2eec6c752727e472ecff259bd924afcaa8d84702f7d3649985f0f7236b86df0e2e1c7c3639c1b48db471238d1b0bdae2e39ccd9dc61399b695f6b557be9b8f87b1b48db5ed7171c9ccdb4e5d57be9b84cc2f87b91b5c36f9c1b48db5ed7171cdf295f752fa4318d52e2fbf848f31217cc317b0e9c51764e3cff3cc7b3bf8fe66dbeab117bea2be1ec6d2c45ed7171ce68a1c21355efa6dbe1ec6d2f6b8b8e313a5f271e2653fbd338f64e77f2ee28ba721b6f627f26c9b9a0e11411b3d98cecdb3d98dbe1875994297f8253ac7033cb4df4a137eb1a631286d40e0a1871547022811c14f7d314502f87b1b48c7a1408da818f03117b))) (branch 71 (branch 69 0x5c5c739c2143998a9f36557be9b64cc2f87b9189c36b9c1888da5ed7171c133de6478a8f97df549b77c9dd3e470e1c1155fefcf7d3849985f0f7236b8707383691c0bdae2e39bcdb74bfc1b3a69dff06f3c6971f22fb1bcdd0e1d1cce34edc518783b1c48c787b5c5c72191a3dbdae2e38fb137e3438f3a57fa553bfc27f3d5b69c810e6d1cce74dbe39bada47375b4f9dc04554399dc2e285b45084f873a785ebf9830e071be73ff17b1e70b7f6707df4bff8ffe625584f8674732e52faa23f8144e71971b4cc4f62e11cc8cb5ed7171c95f7876f6b8b8e6144d25ce1715dbdae2e390b9eded7171c7c92fe26f33113b3ce95fc8b1ab6d39f4f2fce9b3d9af74295eea3a099871cba122666730d357c6e1d233a063571b25c5f6a47ab9c4c709ce9d3a3704770b68f309d1c72d7bc72d7db0e43a74d7c2bde397424beac0e09fe18ddc8ea448d96cdcde6d69c91b1de1a7a7b9a26c88ec4399e9d793c3a68d7db039e1717338489ba5fcaedc4e8e762fe46741ca9fe29c6c83ee6109e5c399edc5fe2838f85344afe55890ea5c1cdcfe44dbf663a55fcca0f3d3cbdf560e5d993897d51214e26f8632bf803995c9d1cbc763a8f977f8d538603fd91f7c3ed2c09c09f0e39c399e740a98e309f0d396bf943997f840bd8137c3679fc4d5139392f7c7b3edbf9c97fea462a309d9e88c54613e25564e7a03de1ebea89c29f25f7 (branch 70 0xd31b912b827f86e40c2c9498fd9bcfba064c0c2c8b8e432b64dd19f4bd9e6062a309f2fafc29d98dce13fdd8dc462e63caf6b8b8e73ee30918af6f6b8b8e48c57b7b5c5c737ca462bdd754b99d36f0c9e5f30c2ee2fad3b7d7f0b21a1a0e413b1b318af927b8b4e1b714fb123b1c68c5fc04eaf6b8b8e73848c57b7b5c5c733c8a7615f2565a83edcdf479e17ddbcdc09d98c56c62d8c2ae52315b6973c9c9a721cef75d1a0e82940dce18a8c247340e7aec73239d18bf80c2fc07340e7a7b5c5c705d73e4df08d3d1184afe658c2cee1814fa588ffe6fe9184f8ec53624b99d02d69fe293e3c72ec5223a971cdb448cc454b230b34cd02abecd7b5f78688c5687f9fd37b13fdb7bcf89feaf3b6f2e74b69d9d9e8f87df68e8306987869e1a31934f8c0e66acd462a309136d660faa2ba0998462f50ee32717f987bfe74f1bc4770c2ef34d0e2650c2de4e0bae16103039c857ec9622eeac97943fd99bb97b3518489b72495897d98e7365ee30966a26d5f6b395ca57dd4e0c56984ecc62b9d2e7b94ecdc136e309f7266b9d2bed6717d42057761d3b3d1e5d4d027a061226dcef1330e7385729136b9c7097f5b180c8884fecc54d335136b8be4e50e3d4d0bfc338954e962227513381caf1a13c36d133f839e7569168b9ef6da5ca1091ba8bd73bc4cc3fc7854f7126b4d02abe492b854f335136d7f545d439ce15ca44dae1 0xde259ae7816f38bfad5c056d2f931d2a45d7e0e53beb54658baff1cf374ecc59a38d17581c9d170ddcbfcc3de309d85fe0d8bbf4d07c7d1161c35a99a8c24ef435a1ce6f805f7c4279c15dd84215543f950286061226d1ad0e42897fbf39ce428784cf72269d2795c5f622fb1abba3eb662991ad81c85168b9ef568538d85c5ffc92ba2a9a8ae2650a581970e7ca69c97bf3de11370bfe827d66a31518489b45abddbd2bec0163034e06340c085c5ce7d227d136b9227dce9b1ce489f4612e2f985af42c44fa30916ac2cb3bfdf8b59738969a7c227d5ffc13e8c544da2d5b695f499099deffbec58f0b1571ce70972462567816f382a3bcca44fa26dcf475c73ddc2ae244fa26db1ce3e45fd6aca901735ce50ac13eb8317b1ca85909f462ae73d2a16a27d717c8fb9b1a8b91cf2a3744facd5c5f6e63a542e860a28de7b55ee13e113eafe209f5c151cfb9b6c3cf6342ff0cf374a0238df7eb8fef7bc6940571fed53e7a725ed7ff04facd4613eff85230b971c187cbfadee027297c98f4f844fabff827d18af66e8739c25cc213b64bf88315edc161123157c9b60fb72be916b997ff04facd462a30916aae39cdde1c652b8e6dba5c1add84276c97f1062a3095c71f610b3ef3084e89f461226d16ab82dbbdc843c71ba11027d184b9cf1a14827d66a30971f22fb1bddd22f1392b8fef2ffe3ff90a914895d1548ad57f03)) (branch 73 (branch 72 0x566c4e4bd89b81850bec25ff411c89f59a8c546122d55c95ffe11c8c546122d514bd0a5c9145899a8b5657ff047231516aae79e9c97b185917dacbff823913e8c546122d55c16fcf93d94608152bf9c2397db9ca1392f6beea5fc411cc11145cfb72be9c97b5f6b2ffe08e59a8c545ab2bf882d5c213be4bf88fee0a487c9be0fb4bdf48b5a5ffc11c89f462a30916aae0d9ef309c97b5fc413e8c245ab2bf9c2d517dcfee3e47fe16e28768072643e0d468935b3c59da689470a5ab228b9c144be1e9564cc6f8fb22e11448aa5f0ae2e394ddbe5347dd6cdd3a4a3ec8b84512f857171c7ded8dd3dbe15c5c71fead3d9170b9eca3d3974d8b8e3ef6df29ed7d67b7f4935262289ec524632926ae6dbab917297d4197f997166ff59e0cea2e6ddacf64d4b8be15c5c71fdcc653dbe15c5c727b22e173d77c648be5636bfc138b3bce5e5fa6eeabd9717c2b8b8e6ab2e6747aef9716effe72c9893522e2ce8ed7baf843d2faef2fabc631fe48b8b3a3bf911245af7197043f62447d496975871fc943f6e3e45c59d1df1e9717fa8536ea4bcbabed6d497dd499ddfd3efbbc252e6a221bd74992995ebc78f14ff0a7dbcbed6dfd3cbbbc252e7994b8d58ac77ff250fdb4c8b8b1ee311b51a8cd602e9365ab5aaf1e910ef6f857171c7f856f94f75d52e3ededfd2c376f76c3d99e652e6a208804b9221e5327f9283639cc7a4a08 0x875caf851d7994941262e2ff0ed41d11cafcc1c1e95b2e57f73456c19b399ce0bee4d2dbf0f2eed7f961352d2f857171cd989285e59536fcf6f857171c99d3ceded7171c9d35c5fe159a5ab4e48be20ce8e79d5339f0ac76c4fc89abe15c5c729cb88bc19daa6dbe158ec9a9697c2b8b8e15237b3bc917134678295d6b4d895a64d8c652bea89dbe15c5c72dbb2c5c46fba48b9b2e7c3a7cbaa457195d972befc5f544623d9170be17195d95175595fdcf1e7673869f85abb629ff55c739f495ffcedf0ae2e389b0d5e7da5bfa69f22fe507a9ff5b747725cd989785e579b7e755e7fdbe15c7fab2e39aaef9ce6ce57acafbf88be25b676f857171cc72e7b7c2b8b8e3eb90fe96ff95f51222e25cdb7ccae1ce7d77e54e8f3cee1bf077ab657dfde7f4df0faeab6d3feaafba33fcad5ee67c6bea68d568738d5588d7ebe90e3829e39f4e7615ffc622e5329cec725c5fe3cbefc9f0b55734b6fb962355ce7d2c45c973add962355c6afe1ca52e779fcf8c9adba1b98b7ce5cae73cf4326ae17bb2b7ff95fdcb1de3b1cd558895122e2e7d257ff1aab11725c5fe5c54eaf84e5779ddc379196f79f7e2ff3e5f7e3ed2d3fe4617e0d54b4917173e96aae16bbbceae1bad3fd5bedb9e1d9d85c48b45ceceaee9d95971f483a99ff245c5cfa5cf5fe57dfde16aac448b8b9f4b11717d6325cfe57d5908b4be9643fa59b815363a4a) (branch 74 0x8db67bf7383a2eb5dcf38398f92aab65caebc279c08b85ccfff95f7f2ff226525f5f6f573fe57fa81297fb73ea51a89627d5f9d284307f2cd08ace45ae2cb4cf034f232c2b8950f857c3d0b7d35e5b50c5cfb2df4d7bd3457c6998fd3d323e4f105057c29986a6892a1f0ac7791964a80a839a505f0ae2e38f3e82e7065b6ddb0ec94be15c5c7319cf6f857171cdff245feb0be5cd532e727d571cc2bae415cfbab7fc917f2c2f973ed19c90a494917fac2bdb25f4862bf1634bfdb97f903eccb30a879f5c672b8e6ff922e6e1b7585f2e5992a1e7557dedbfe48b8b86dd617cb9ec2d52e5994202abfafc5a52ff32b217a73919747e0d1f7dce395e8bea619be62f2d6495d51024a4e6be158ec9494139a784402f857171c1351874ed65e9cec13ff953a3b91a3c1e88f7ce4e5e78bef9ce574adf0a737f4e492922ff53e17095cfea2f3a79fcf832f07cb6a205f0ac764a4f08805f0ae2e38bfc7a8da35a54a7c334627a33b6ab85cac25dce4f3db77394e79ee24e69ff3e1cf15a2917fa8cb71a3cfba8b559ce291ce1c97354dbb3916b832f8751f873c54cf9f70ee1bc234fb07971c4ced9cf872e9f5c702229f9f0ae38f32ff0a5c73f95f6d616ae4b95fed9caff669f54cc2b9679d1eb97fedaa571fe0dc346f5cbd5afdbeef5cbc3fd73a1f483b868cfd3663361e583ff7f0278599e291732e57e2ae36ce657336eab 0xd6723d0e75d9cdc35b7c2b8b8e7399aeb7fc7664917153ad2546fcaf535c6fe94cf208b89720db99dc5687d4eb6dd3673979e2e9e5f0df19ebde4c5c792e7596bf7393465a72d7c25a6bf16f802b88b85c6444e5969730e5f634e3c2a6b094adfb3899cbce94995fed4e7a7677393e12d245c2e14231ee529702b991dd68f3be72786c19170b9c35797386e6f245c2e779fcf3d0cb89170b8bfc7ab9c97170d7825ce5a666f4f86c94971c972bdd4a5cc784cd7dbb65f322d702fff267e596bea61c3933f85f095bf02d7e17d8e2d25648b897133b67397965a48b8a9f9f0afef11717bf9f0f382fa598bf90bcbce040f94cd9d8c0b4917157392d245c5a48f9e705f0b2122e2f493256fd17f1933610c5fc0292d245c4b8bfa9cfe57f408b89f7a0577398b2811dcfe963390a48b8b9df2beea0a4af89f622fbfb5595fc64cd8596b8c8e7f4b3f94cf097f8509bc4b95ce44de2f7394cd4217f962e3ea51679d1de5f284b07c62b2e2f7dcb07f42b2e4b9c346ef2d7bce8f5ed335745fdae1a377eabec0e7d2297f02d299e4381918cace73b133d871e5f5da970add8759cf3d8bcf15cae5672e743657f1a8cf1045c2e7399d217f4b1eb395fc6cb5f49a2c738bcfae7f2bfcaad95949971f7e2fbf1f694d188082b2bfc32cbd645ac26505256571e7d64ad882935ab8fe76795bfe4d788d6bea54fae96ab3922d702e3f9d9))))) (branch 88 (branch 81 (branch 78 (branch 76 0xd5fce4852565723b32572bf1730ff93f9def2a3e571f528d42059abac17c50bd674533c6f04ee6478e649b39c0477678acdeed9a8925f0ae2e391397d4c132aa23df0ac7645c22397c2b8b8e61d3cf58a88f7c2b1d88e5f0ae2e39c7b691fa57c355608b85c5fcae449ba5cdfd2998447245fe972130e08ee7f524492bfb1393a62395cf447ce9e9e524f8e2f645c22497c2b8b8e71e1411b7a5c652f3ebfce4e9917fae7f3e1721276dae739a747c7e48b997fb62fe97fc653cf7542bff4fa9178935dce9b2bf8d3d3cf12aac1170b9cfa73b33b1cc652be982676392cad529ce3c99eb2fbf394a74d6fd9ce174b96dc99f186577709bf0d9b2b54ce70e1073993ba5c5f4aa38f4e8f85c5f578653eb3a6be170d983c5db2bffccafcbc09fb3d360ff4265ec8b844f2b617c2b8b8e32b994bcfa27e74d829fa1c36e0ff5595fc6656c25c08813dcfe971e9656a04e6d94f884cafff26532a982899571e657351dc3155f9d10f014e90bce5391fefde122c73af29103863993eb3f754501f910ebe158ecfc88744f227d7c2b8b8e3ecce195222eb9d795ffcc885d4460df87c2b1d9f910e88b5f0ae2e38fcff38df54f0dcdc8bfd70dc1bba689f07fd383cbcfd1c1fe1ce0fb80fd82a221f0ac7645c27e5958443af857171cce5967ba5e678656588a8cb12d0bcaf39cbf9c922ff5b654d6bea4587ce4b94d72e7fa5f9fce4b (branch 77 0xe1657e567aaf0ac8b89733a3bcb915d5c346ef2f8f4b2b6d7bf71a31b65e7a7c2b8e329b647f8db29b3d548b869b96ff85446cff9d5595e711712e4b92e4afad03edc2266f7ffcf8595ac92e79e97257f5b2c5642f32bea4cbcd3ffcd991712e71e9736ca6cc8b866d9caff1aceaee595b699585c656f0e3f1499585ce395db46195bf0e7514b5591c90bed838c057649ca17ff93284052e6a314612bf3ac386aac1429cd08bd67c11327248b06dfeb4ab267f9b7bb61a6dff9aabe15c5c732e7248be276f857171c7df4b4cd98e087df4f3fca66122ff4b9b658d6998657faa4e4ae3eccf5889e1a704dbf48656b05d9b7c265617c2b8b8e2de3598c788ad1e5b5e7e725f09ca0dbf684cfcbb7c2b8b8e70caf591a146df8073afb4cf09f0ae2e39972342bb7c2b8b8e3fc21e65fb7d5eb299e51b7e91ceb22ff471ecb94cd6db86f312d36638a3ce57a794f3adcb3ebcfd66ab2bf836a203f2aa200d322e1723d2ab2b54c36a203e91474388b85c36b663961339795e73f936bcf431a90e1cf97f8f32bd0f58ff5f530101e069a67c01c65645e4cf5eb874b2b54a36a994e2ff30e3dca4beb3dc72a5c9656c25e78f7ace8880db4e47438bcf9caf59d172100e7ac221cc78ef1ab3e24db917ff93299546da393fe747ad9befa7997dec6b8d3f59f5845afe4266036e03932bfa0cac8c1ff257f1933c2f3d26df117f1995ff 0x1c97f7a57f3a4dbe81c9d42304dabf3a4c86225a582fd175595ffe36a44fcbd57d4c088d9cafe31b52279d4645c59fc91712fe83efa5a7c65286573efa79d564dab8cad84f38f6ab2bf8ce111b64c8879af8dd1a8922d55f8a89591329c9cd9a5dcb2be70ca440222daab045c2e4b2b50065220172ce595f5c10088b79d6e2fa8e267b9a67985e579eb4e9aa79d6e5bb55222de75b822daeaeb56595f5c652201116b9972e72fb39116b87d8eb5f8e54880445ae1fe97f9f75b71decafae329100b2b58272ce3cc402cad6e1c5f4b9b4c50c70caee440222d22e1724402e698a685e579c75a972bd6bb9100b9972e6a31852abf3ac082f25c4d89ed6224c7341295d65244445ac8a7d852baca488ffeea95d65222d17f88d7133a88a575d3a210b453bac0757c27614a6362c37759a163d9a16342dd4beead2df5f0a161d0ec42f8d6cd0be10859f65da85bd90b1e8a17a885af650e42c3a1ea85bdbcc10b50ad9af8eaafad5210b8579b32e25c87b5ed0afad842fbd2ff7ae4dd25f4829085cfbe0afc85f7a5fef4ff0e8fad3f17e3e15f0ddfcff3cf1200f6bdaf71f946f86a9d13a4390973ef7aaf85728bf9f0f6fabe519f57b42bebf8e9074842b7f8769268f30f850b0ddf485a599a65e4bd0778132bdaf68571be6be35d9e7908f4ec2e41fd5f0a161f53626c82bc096835abda15d53a27483dc1f60bd0f684210b8e3)) (branch 79 0xb65b1391ba85e857fa8dfa7f5285932bb17f2b53a97fb968ee76a5f72637f2cee0f5b8b6fcea17d3da65c4d8bdaf68571f05ce423d3e97c28587d4b89b13cabda15d52e26b4ef0f684210b8e217f183742752ff72dcec0e70cf334ded7b42bfbb5f4d7bd3e17c28587d4eeaf685754d69b21ed0842171c42f037d13ce0842e6dcc94225f33df383e92c2e38f75bb34ea50af94b076cb42d6910b1f2921789b6484210b8e336314e44a15cedcb42171cdf81285add211cf236be027270cb5eeaa108439cdf48c30279497bc7645087393f204b9be139285746856775085ce7470a250adc5fd8c30279efd37a15a10e2169201df9fd493da844e4ea50bd45fcc42173dbe34e5e4f0e7fb973e7d4b30cb42db1bb7d69f5364215ae3934ffae876e1afd34a10b8e217906be7f237c27279f21798842e737e230c0942f5971c42d240db812fbaa669fdb4a1798feb2e39cdfc0faab6109da4069d4a1780bf8c6b4eed74eecb42f822fb71087212f949ac95fd43bab8e2fe4722711285b617f499aa1798e67812bec0421c42fab2fe8210b9bfa752ff7235a774fea10b9855daff0ce515fe38846ed987f9e1ff90bc85fc87f2259a89b5089d4bfdc9fc635a842e39cd3b3ef2c68a78b9dc21bb9f546c3b841f546f16ece8766c938bde8281f6170e7d47b2e87cf1eb250a16c05ef7539ec5e7b17b8a2819e915e918947b0fe7bb170d (branch 80 0xea2e7b9770de3e7cdbe56339f6f7a290503ea281146af685754d689f4512f684210b8e08da2bf3ff9c5d813948eaca04eea799420ff58f513eaf68575446a2817b421085c738513a84708d8e650613f1eabda15d511abeb1427de753da10842e39ec8e44e5bde1bb0eed0171c942171c97d47171c7f8f6fa257f239f08d5085c5f50c94225f33dcae38f7591da71fd9e8e7fb8a04efbd7bd35ef957c72f869b865a169582f8d085c710bc0dd44e250e5ec5042fb62abda10842e38ff14c4a144e8d9af6842e3885e46f28c2745085ce744291c94228427450bce5ed7f51727667ba42f485173fa11f997b695c42f864b9e8a3db2f7eb8bed811b5ce0faab4f0ab3c642171cdfd396bec05fc011a8a25085cdd09cb5fca710b58add44afe50a25c7f8a21790bf912bed8140a110a195fc07f1846ab8e73e7de5c219d0f2faa37086ee7d51b811c19d144a3852e829857c71db1e5fb253e42a17da9ce35fe82a5f6171ee1d43f8f70eb3e1dcf60052f2f6857e31431be85f614f128bf0a50b53ac0a6855f0a5eaa29d1508a15ed0842171c8516c94d9685b0b75485685e1712a367ef3c3b8765bf84296053c7a8a5452c2f685756453f1f70b829df3470ab3c67b421085c70b9cffe7b7f69d9bde4aff4ca1f8789f8f3efb7971c42f00b71ba83dc3fc52842745fd69d99e69cdd0db470ab3c6c21ce1b7a37285285a5c9a9e785a 0x95fe21e35fc6421c8fac9f385a2bfa8b8e2e502834ea50bc07f190885364899a42f29fd47250bc47399359f790a78c0a8dc20faa367470867457dc20faa367479fe10c9d4fa2a6797e8ecf77befcc93d42fb510b6a59f9815fb876ea69d90e5dc9f7a7c955d0b7215fb4d0b6a1eba9f2e772e5f6c211430a454f210b8e42ab7156ad9a1785b3c9d495f1216eee14eea7973fd9bc959f852faac0aaee14e9d5154bda10842e39ccabc85b8187085fe2ffe6288133b6942171ce144a10b8e21645f6a2fe26fa24af8908da56e9d9e4aff4c155dba9b3a76ef97210bdd0938843885e01963cc27752bde39684383a28afdc9cc89dd4b885e46fe99a342b158a10b9ba13da15b9e689717f2257fc90ad08705673f912655088e69c9155c85e02fe0210b9aa2ba7416085be10bec9b7ec69fa942f431e5f61217f5a2fb0b6fef8d0f914e8a87c4b166f3dee9679187a169322fbcbcfa16e42bf1ea28670a8c922bf85872e2e3913b6befecded0ad0bc242d36ad92c05556a7257fa70a2a42ddda97d47b87658a8781569f3e57e5f6867bca79efc08f1d853d77af0a5f5583d747d8aae71085c73995790b707981ee8afcff1cdf29150a10b9b72a66bf5c151dc5f9a6b2cb68d659ec9f25a229bb52fa41c2c685950b3842171ce109d1f346ebf9f210b8e3e442d8db610b2160eebf9f39c250b3ce871739ecbf0dc7f75fb7858285fe))) (branch 84 (branch 82 0x2ffe3ff9bfa6c52bff962942f01085c42f02169a3e3b14ae39e613a38e5a1794b8e217c50afcbed81471b6897da42c199c9d4a178c2ab854285e03f8cb8e73e7de5b7abfc397f963ef23d7707d86ee7d51ba5242af257da885b531f145cbfec2891508ad6bfa1c7bc4e554217f982fb1108723f17f105122b5e14d515719dfbb65d71ce7c85b831842b352bfa42b55c717d420dd1c5dfa7522b5dd7a10e70848ad50872b94b8bfade6e91328cf8421c9132b8bfcc29d5a44fae2ff4415ac8ad508a49ad3a858a16a64bf842c2971cccb1095fd015aae3984859442cf9ec5afef0ad571ce7b170b515aa17c31c15aaffe722d8257f0986a1780e4b99d12c35ca6c9717f11085cf96f285fa1711448a8456a28d421739f216e085c1715c731848a8571c5f508e529150b9c6a972b84a17905c45422b5710b5085f5087f8e4b828fb8f4a17f82b5146a10e3e45fd642f5b6c10be18bfc3245122b5421c144f9e942ff0b88a85085c70ffd4ca4b8ae38bea3cbfac85eb48a05710bfc5ffc7ff24d6b0d16aa111110bf47fd8ae9711448a85085c7343b1ffecff8f3fbdc39fe0cbff9c39e753e6197c3bcc32e87ea72d7dfcff1ecbe3c778cdf1fcd14dc23579e1da97f83702036a72f323bbcbee65ff85ffee050ed4f1ecfe65c7dccbff1e68ae1a97d49b2f8f5028fdfc39fe0dc39fe0d5d3ca1c3bde36fe9cff296dc3bc9728e1c (branch 83 0xff06df017142d6853a7a5718bcb76c0395d42e76ce8e72a36cd7fae73870d16ab155f4a01f0a10842e39efa57d7797d7617d76171c5f4b6b6f4e7c2b297d7617d761c88d96beb74e2e2fa8321484c51f73a2bfc91caeb95fea4b8e2e7beee57d25e717d5732f876eaf47445060d50559cd795b342d4b97fae7383fd217dc94fe763e9432e388538363cbec75f5325c710be2dbe72beb11ab672d7d4c9fe494fff85332814e51edec78afcbfc289bfd2ff0edfd673a2bebb085f0c4210be753b7d0bd24236f21795670450be388438bea0d659ddce8e4aff5ca30979c02568e270ab1cfa57d282cec3a404ab8e63295f46985c717d50a72dc5cec42d2fb5973bddf285f22095c42f8f5739095c5cb2d6fe72ec758e0949aa11cfa587e604ae6329725c26f2fbf1f697aff212a11cfa5cdd576bfad9eeb5da760c67fca11cfa5c83e8439fafe73f9dfcaff22095087dbc1b5b0ce2e285cef8b63d6777bfb793a6be1dda26eb33daf42dc8842e3826239f4a16a602dbccaaf850842171c18f085beb6b774af85a3f9210e21794bf95cae9723d50b097142171ca1d39793a6842e1d39fd011d3ea85e36fe9421737485bc6dba508a1d2b6aa5cbd71f5b0f5ddf2d1d89c743d1dbc842e38ff4c42942f8f217cc377d0e968fd139e8685b038cbf9cbd3423d63770b5c42d47b9cc59c3ea20bfa59c7757d7af8bee777ea74f4f75ed1c 0x48438b709a9f595f64e4e9b939397972e671d15fe2d39d9672e7891fc797d8d227257df93a26b842f8639f267c737a17fcb7e56396f11fc6b1c745085c5b9e78fce8adb3b9c0aea10f87d657d92be12ba8421795285e32db08e8a10b9285a892ff0a5ce7d285e40b6fe1c7db95cbc739f217a59d8e3ca16af4faed1d3b8f78fd6745c42f4b9cc59c58e9e71e1be52216fc7da5e397c3bacd33a2843cca1085b323d56a91410575085ca24dec13a2917567d6777e8ade364eeb39c1085c710b7d2fbeb7634a10b8e6d2974afaef2fa444be911347f2421ce574b9229142171c95b76210b93a2f8cd91e61a968c216ee973759ebc2bb3e70147933dafb3e7db79f793eab0842e39d76ce7d92c3c0bf89ce1c343b342fb373c568e2421c3cc72290a57f42cda385cdda06aab7d01085cf94b3bbd0bfe26fe5966c5085ce7d2b8e1b3b8f4eef362e79abcf2ca17cc97df8fb4b6ca5f08a350897db9ab650bfe7f116a26d210b8658149dc7a5fd0421c26d216ec7d90e71ed17de84df5287ade070e7d521f0f9ee1deeb26f6c39850be9db3a0a25fe5033206640a1b42171c942171cda51695f44ee5f466a5f4aa97d105aab9cae972450a8439aa28a74149cca5764a16fa42d111a45258a3bf542c2b8e216a046ce42f8e3fdfb7f4ca16be88473ee11ebb674149cca5765afe90a4b1476d1a717d6fb94a5c5c942f190bcc1429b14)) (branch 86 (branch 85 0x21ce1da39bb7bcec4fabab3aa98702178d43a76fb8b61d57f95f65a178d2e216b78bf9485e565f1ed1e1ddec388b6acface8aff24421c9732e87ec370f2c9961ce1d9fec3e964b70b9b113ebbab7d67450bed4ff244210be14bfc290bce7356c7f216e242fa94a179ce68280d70fbd38145b757876c4cbcfd4217adf76c39f5a85b0f0ece3ba3b1dd5ec7c7c4a40c3b38bce1d3c3bd450f137e49b0510a850b9d2ba269f5ee7257f109bf909afcaa6c78d6e5f6d15f908723604d780e73e942d4c17f484d79de342171c42fb31ca38f4937676ec5725cf395226bc6723cc4d6a90e4ae74a59aabfa485bb04d7d22ab885a812e2f3d9d706efe9512d1d884df089bbb108716fe170527217c7bd153ab650bfe7f116a13548442b50bc85b0211e7a50bc67f416f0908737c84d54a178ce6a650bc65a9c7da4d5cc8538fead97f404d7fd2e217c890bc2d5a7dc1a15bcdd4e513657c3c7a9af3f7942fbf67fc7b53c389b4fbd1fd2ca5a71ed4f98f9ec797ff97f906c16c2b542e7425134f42b545c48adc192beee5fc4142f8972b72d2beda7050f42e856ff837a17f485dc50e171026bd072cc58c2f2d1fca952c2c216ff39e2f0d89a1cbefa85721794e2e6a8b1fe7444d7c910bfe1428a1fcbd79f4a1790285cec7050fdd027bcf48a1450f9ce2dd285bea16485e30a1450fd2108710a57979fd0bc6a05cfdf584f137f61471 0x978e289ae7bd11674b7ec4dffba15b0520aa50b964f489a450a2dd942ff9fc4134b9c3b3fd4e8e8ea747dec0e87dfbd271da216bb3353b055a172c935142ead932fe02695c932fe885aa6217c2b1fd8730ab5649aafaba16a361b67b564b74285e1da26cad89b942e11c8a1650bc6d8899565a2d18b4816bec2f3149749a8a150b7420c38b9b0242d942e74aa89844d22c1d0d6e1cbff19fe5afad279ba9d2796c0edcdcbfded7d5790a5fd21675a8dce1d96beabc853fedecbe3cf7b0ed61a85ce9d11348a8425d0886b87c255a09a1714d5a13501b1abe1d97391dfe2f542fbc3e642df434a0f914674e08f310bccdef5d9f5b4047c329c27cde3dcfdd6287f4023ef411f0cb1db2478461a1fe372fd926422f4d0be7c85ba3457fa6216a61a285a9878e776239409ade37df885f7e9d142f833960a9da285a55df8989374d19b913089883743da15845e92b0dc9ba1f0a16108c3a66e44c22620dd02ad7b5ed0ac22fd132be142c3ea6e4dd02615ed0ac2042171c42576d77e9c84cd3f8c692b3e31cf7181311462611310f6856117a4b17c28584230e989844c40b05ed7b42b08bf44caf850b0fa89857b42b081085c710bf85ff8a49909c942b42b7bd1ae8081085c71fc4a1297bd17dbce3f9d8962134fe4845bdf0ed1a3ddd9ee28fb102042171c131cff0edf29a7c22d08cee97023623f9dbcb4095ffc5fcc160a10b) (branch 87 0x922c1724582e047d436dd2bed47da4844caff0285abd8984582b8e33a28a7c2df66bdefe5f562b05c608d58bc211fd2f857bf0aff4c08f317c76d3eefcf47af9f606bd8baf97c610210b8e10ab730f4e8afe05b4af7e05daf8d7d802ea3d57b42b081085c72b2ec257bd15f6b210b8e6f94a1011a9c6f2f0250be09e35ed7dadcf908e7242d23ef25e842fb53e15ef5ff382faea040842e3942885fbe67be7071ef6981a6bfd4afe3210e6e84db72fea2e385785ca1d1b0bdf8dfc6423718212bdbfa8843885f0ae544bec271ce7cbea0420637104ef3dc21c216f57dee8e10179da4bd9c942bf7fba21050ed746c9841187457da830790af382f3ba3ba3afe8eda7275ec5a16c03445ae981c34842cfe7cdddc378fb95285f64347040842e3832ab774f8e8d0af468d7d816f040842e38bf91ee136d285850af46da571c5fcc7f9c33b9ffca4c309d142bd1ce16d285a4c9af6ec2042171cdc622250af418a85b50624040842e39ae89e54afb51ec2042171c5fe2830f9fe40f7b4c4d3eff38a168a7de342b5fc6081cccc509b6e42b5fd408171c5d42fa772a374218da2bfa8b8e1962da250ac20710b5005f500e544e8a15b92e04790b9bfa6c5211f0cf1bf8c856102119c269c242b729cc9ddc856e09289dd09f1b885b190bc8187cfe46eba853c20be93373e5fd2e10b7b9f2ff74e10b7bd39a7250af1e7d8011f22179 0x1b249f2878c22dfd0b703475211b53c2bdf868f1873e08d8085b010afcfa17cb0ddc688179825085c7054d66e9d392857e342d8411f22d74d1a16ac410210b8e2164db0908f827875d2e216a098ca50adc10f02f39ffcda4469f1f8c23e9811e02f610210e21780708908f2908739512e21791bde3a6c53b342b081085cce1231210ad087174951b689dd4db73811e0087e7f236d13a21021011e23fa943a767a934721780842e6e84db72179485b005641c39fc4eb2e766bd845e9a16b79bb050b4e5823f442fd17fd8ca84084391e3b33452f7a743d0be0c11ff217fcbf886542042171ccdd3a423fe5fc432ab8e624400c5842f8a2ff3c42f52b84afe91955c7043f6ee9d9af685ff19508108724caa10e1a397f2023fc42ff17ff39427c611685b017f0820724207250b733885e2210b9f74ce4a15d8223a17b54621f823da42fd17fd05e2654204217211085ff0bc4ca840e6ee9b1e11f145ffe178995421c9178b936d3922f132ae087e257047f885fe3ff9b61285b017d8030908108dd44afb5861323099942da8bee608f01fc0d58889c942b34419617fd1ff66722f132a842e42a9fc4672842e399f4eba57db0bffcfe2339178a10e565684afe43fa4ce5087023e08ff0cf7095fc87f485e2e0ace7f864bfbce4bfa4ce5c34753d265a7f08cab9ae113dfd032ae0bc423f87fe1cd056afb38bb077ace15dc2f3af5)))) (branch 94 (branch 91 (branch 89 0xe71a3dc17f8770edd1c68dbd41bdefdd1dd1aeedcf81df02576dbf876346bfce1be1e3ce139c35ff8796378d7d57a87aff0c102ae3887c99da050dd0bf8c85e3651d130a16f6a5dfff9c95fc85fe08842e4b92e4a114905e657329322c15d4c9c4b1f346842e3899d8987f56ceec67f8c3fc293313fc1171fd6cfa5f59a7d621c161cff4071339325fe4cfe8651d166a12ba6e91612d88caef168a122064614b6299f4ccaa2a195645b2ba86affc7ac88d85fdcd143c1e1d4db6738210b8e2ffe6de95f5de5f48897d222081c42f2b95d2e4a169110408439d20a7457c7a211ff2ff5c9702070ed19bdf4e884790be9412e395ca5cddd36d8103885f1c3b72fa864b8b9fce8afee217fde3e71b6ce7008108cdefa7442071757f8a6ee95fe5d6d88438bf26c1db840f3ed25f696cc850bb962e9ac7bff3a2846ee9732c5daba9b26a9f23df2b0c5eababff8c785f7c21b427962f94357f01c7c3962fd5deceb59f4846e271713bfad5b965750d5ffc5f7c651f180afaaf5bff489d15f7f2ff22997343605642fa823fa9e3f7d421c3b95db728234821939ad4a7e49a290fc0caeb178a12ba2621790ac1f7b69ceec242f710bfea342d2e2d56c7210b8cfed9ce8a17cc2db17de0842e2eafe97bf942d72b9c1717f59e69f943fe90b7f2112cfd511087c3de9db4217d997fb36bd190b97d40b676d085e7045e6f7d3285e46bb3 (branch 90 0x5571757f8e14336ee9b6cd56db3c6843895076e0cfeb6ca508d58374e7450bdc5ffe67d2e6ce7450be60cfa5cf7f22f3d45c4295e5e423c69cfa50be5ccfa93af04784fb2328d995425759e857e5e82fb9a1e11a99047fc85ff047d72a846ac484210e096808df485be97353dcf8d0bc808d4d3841c08f99046ae885f1c5c5feb829250a7b10b83d34756cafff047d719f46aa423fb6842fa56bd190bb450b49e052c67d2bf9011a504cfa355210e7294b3f1386ae79d5a7da6ad6573129425759e853d0bb652ba84a17fc6a5290806bc3885bd97ded196ba849a94a457c39af2a574d4a52843885cbfc190b6647ba1285e325284381128536cb97caea1285b30d4840e047c890be1484217c1bafed5b2ba84afff3f8894e8a17d6ada3dc1742ba9e67539b3d5b238617f2129d19d593e104babf8cfe9252b8ff1e3b73eee70225fc25cdcf72ce2bcafb6b5fe8f87c3ab57e2dc7bd81e59ba3aff2b70d0a12ba990cf4ea85368e97dd32ba6a529420cbc112f3b7e574d4a1011f0a7db485b9bfaea95d7f48d4a526aecf2a574d4ca5265efe3d975fd23528433b82275e549a94a50bb5a7fdd208fe34738f87c3ff8787671aebe1da3a3e37dc4bedaf0f8f1b823735794fb03c6fe470ed1ce39c774b38e8f87c38dde343ea7bc687d948610ea126e80c4a09f54c7406f0e2ee0e5a4eadd5bb749e5b1a65f6b7344bc3bf90f368 0x778ac85f086533a8ed4d585ffe6656afab597f4d122036f25ed0b7d06ea14f890bc20df0ac11db257f690b55ea04bd8acf79d8371216ea7d8da09911d011f92342f890bda08f6837dad9af7577497d817887ed41708b0dbe5cbfa4bfa48464a17ca17da946bef842fbd6bc4b77963e47afbd023ef485f7a5fef48d2262443ce988d44c28ca35098811b0f6bda158458681a040842e3810a12baee04469c8473dbec4a1d8fb989321b67a0a55f3216d6131c292846c6988d4522292846c3daf68561161a06810210b8e047f085fc3ff1891c10a5c97b08bd929b4452f6a57d4b90adeedfd179081085c7374a160856f7a321a040842e39ecb174e8e7b18b8e6fc694237968e9cf630344239e32fa59cfe26f2d4a423488908dd74b81a565b842ef12f3bfc2834d1177c1161be66986eca42d95acbcc1a210b8e08de7f876f2f4a71fd9a10b99dd36dce06eea0df2023c89422744237e2e6f2f82437fc42ff17ff17f305b2842e70948b65cf7742fdc0df1218085e30b65cdd295fef02d972bba45b2e0bfe08fb7217d4257da8fb490895ffc7b11a868b8e3de923a16fa0c108dad9285fc6a57d5290bef1a95ec6076586fa01b6be15ec37f6c2942f963ee4f7c85b52dd8bd7bfd35af8c2042171c121485fc06ff1ac91d2bd86f88bec00d02042171c7d95b8c1215f085ea50ba4375525ec37fcf708582f61bba97dacb8e430d0)) (branch 92 0x85c737ca508de6204af6bed60d108e66292faa27094868e0c4e5f48fa984317953c361d7b0df082042171c0df01ef698da68d0b0d1a161cb42b0d0207374218fa28561a2e381bb5a4340df00fd1ca89d142b7037c808f21737f47f86ff9a90dfb006eca0810886406f89a9735c27dfa10e5b60be842d8c85e40c5e7f2034f45fccec992f850b0f7a61bb590b6b210e6832c60c09b86942fb50376b72f08d36ab71c6476a57b08b0dfeac72fb5246576a73d010842bc2908f96217cb17f963ee41271cb97da8846fbf9721630d1085c7048d047f01bfc6be9d142de8857a61bf340d02042171c7d94c2808b11bcffe628613a246842b0df01085c7023c0d6a68942b0df29085c717f8a3ede5f6a5b4486f94842e3885f147dbceb4bb7d121be2045a11bac9d17037dcd764530df31cdac7d34611b6b97afab1211e108f0034081087037c042f030a2423d20d020421c08d4010b5005f5009081cdfd21bfe6cc37e38f6bd86d846ad81bf60a3a3d486ef442b0d0204217338486f881a210e3fca9092e46da02348439e5ea75e9bba11ba1be2688469012fa404be96f04688001ba27c61706ee8a342b0d0205c735d82fe1fe54bb8e6486e8af0856e06f8c11b18376b6bcc9d142b5c0df0023c05fc8849046a001a210e11b9fc89a3e5fa21021118e1bfe72fa342d80bf80842e6a89c9dbe11ba03751ab707250b55e13d0fbeb44 (branch 93 0x4940a6842fb206ed6c84999217da885b5023e95a95e4236a047d2bc211aa506fe811fb6972d7042d58b52bcebd203750208d801ba852f68561a2e38cdacd3b4d127c43f216c208f910478827a02042171cb6109f0df3823e48bfd902042171c185485bf047c6d240214ebfc7b86c5846ead74840e2fa825728602ff4a5ed71c394047a0b9bde613c362c37cc0810811fc85a82572942b71f53e08cdbba76f86ffc11e25b4e9a16ac410210b8e3ecace53921bf2242171c4269c690dd4e9085c70232337b7c24376c5b4e7bfe018408457289c1bf6442b705f73ff9bc90d3b37b5ef257fa678422c2365068842e06f8085e0614091808d4010b5005f5007f8a4847d5908a1d3285b6a8c376021780102e6e8424b0b90bca081c7f8c1cb8236006ff822a047f3f88e041d22e7668574685a5c026dd486ea9546bed408b5f7c09b423f40db5ff6136840843870ae7dae13a9136b81bbf04ec5af1095fe4826d08171cae42fe09d085b8037fc254508465e152fba8c88419b3f4afe209b4205c72d848479cbfc904da102e381bb802336e72e908ff97f104da842e381bb82b80c6842f8a06e437c13b8a91afa70a71bc37086d89b50870c9cd3842ff17ff394276611be036d7f08207257f4108725c5fc442173ea9363d0b51a917708406fa41bfa047e885fa2ffa0be434081085ce7dae121bf6817ca10e57266c3eb4085ff216e0 0x8dc07580dcd9a76908ff90bfe17c84084388486ee08cf42f205f284381bfe6e6ae9b1e1bfe217fcbffc2f90d0205c71f656729c942f910be43473ddcd28a71a50b53a0d1c5f48b85f2ba29e0377056a605c808d4003721c6046f3fc7245f2e2ff3c3c47b84a17902f90d1c6973fc72baa5c66f21789afa57ff85f21a210e3eca917cb854e08ff0457047f885fe2ffe3ff9285b017d80c242042356439a310fcfe8216f812701bfa217e8bfe8ffb08d43442172437fe5ffe7f1046a842e399a7690dff10bfe5ffe11aa10b88486ed4f70235047c103723fc3250890df117f21085cddd2bffcfe208d434421c7d815a98091842f823fc310be4dee12bf90fe908d4347023e08d2e7f865754bfbc23571fe5885a9f4bfa41a38cde69f047f085fc3ff0e684e7ff97d9c11b38c107fa2ed6553bc377570eb7e8f76351f0edd8dae3418fe423fe5ffe7ff8340817037641ea97f5823c25fc27f09c0dfd03f88fccae5b90fb40388787c085e30478d8887b228291750b7b7f21be421790842e67d2e44b735f4b8cae9422657f217372588c08b3160cd9640b350b5be7f12cc5a3bfa5080d2b6afb3174a12eff27dfc9085cdcddd27dd84e214ebe93eec270b9d2844afe43fc283f1068b8e3fa01fc1f2ff0eb3178a121f32842e3921be8659f7f45cb2dd17a8428487c9527f08f93217c3837663e48de7d98bf80fe84b5a9c0f4345c))) (branch 97 (branch 95 0x71b55a442cab8b64379095d750e044c6ab21a88dfc3661ba972f868c4de30dff97fae09685c733e13d1b652be8d30103811aa248408438bff9bfa508083f90d57f7023fe42ff8fb8508cfa43508f21c42437ed105023d042f20fb85cd7d21a9f70a10e3fc590210f823c65f696cc48432b03fa88486cfb11f662bd0de7567f911bea2fabd6ee972cc613be3284598c350923c20486ca14af3488fb2283110de42575d1190930bef80ddecb2f86c8d0c54379095d2fff5f4bb33f21bc84aebab285e467e4e85a90bf0b2c818e86f6ee90ddc4e3fd89279fc82bd59678be43782142575d2a4077e4c1c1d0ff59a1e10847fc1b86aa107dfc10870364e72bcc846d60dc211a89210e06ef6f5942d4c0fb89c0d9429dddeb211e41f7f2421c33c86f8d28438bf217c70ad085bea3543542ff97ff83e908b2d713684284aeba1eb07f2ea16ab21086a26f0047fc7c808fae2360709dda990d437093bc8081c5a437666c453407eda276417328521073e38406ea1939f6ab210846941092a5c70594040bfc70235bc5f7d0ada5cd50bff21086ffc85ff07e13efe1cfa437c80fc2e06fdc377486f8c85e407e13efe4e2fc25e10bee0c1e42df5b139407eda5feb8c191632852f3fa178c1be30b8ab2e011486f04284ae872c142b06ac1fdcaea1210a17fcbffc1bf5c2b3b394257f20375342b33a99084acae07ececb25415beb41b22 (branch 96 0x650a573421047d697437f808dd4fe13876ab2cb69a1bc10a12bae97203d4642bf2c02ca0baea121a9390d108702373216e67d84c18fd1a27f4682ff5b952ba1a9390d02390be0cfb5b47873ef45f5040895ff808d9c1bb388d1b3d727d521f7506eee7de8bea0811a823fa4bece08d9c50a5bf45e6c8bb090de0850974bb0544390a605d10fd17de811a8206ece5b9fd008df0de8648e5142c50d01d44683bc0a283343ec95f64847a21a2dc19011e1b1a1b54fe1086a13f457ad5f0df1c47d294d5bddcf7b65af4adf8592f8823c20d342a357692442f890bda6afb4c9ed4196aed26adf6d5fbc06fde17fbd585fcbec06aec40df86357e18912d3964c86810210b8e04284bbc4674d695df6264547b7dadb2c713115fafa59c46a64c06810210b8e047f0ffc5694118f92f7b2d1d114b050e6aff8856d5d98842e39ae51a2856d5dd41a040842e38ff147f137b54a46ac210b8d5f2037c89422573db6026bf7f8564d7e1ba510f61a2e38d5fa43279fe1d3a2842e392d5d690205c7020de9412d5ff10bfc6adb5766068842e66dd296af8885e306884386986afda37378a5ab6d5fad068e7bba5aba4701a385ce42f435ca43470bbc85f6e5fea12844affe3d868b8e1023d3067444ac357ecda96aef842b6aff56397da8d5fd17b0d1085c71bf485fc357f8b7a57b0d02042171c7d95ad8045087dbc85ea50ba57b6aff98 0xc25abb017b42171c42f01abe06fe90dff1abfe210b921be2357ce5c71abe006f8121bb510890dff17b5cd534676fb5751ab62fa8b3efad11910bed4c96aef842fe17da8d5fd023f60d171c193411fc357f8b7a78d211611e206810210b8e3ecadb096afd9022c34739c97022c81cffe6fe96aff9a96afc71abb01085c6af801be021781284486ff8d5ff0205c7020fe3774f773d868d5fd023f442fd036c3442171abfc6ee8de6aff811ff217fc1a210e3eca4243770357704708478485ff06d868b8e5bd1cb92f61b61a38fb28c1cd5b42ff17ff250b6006da111c392c6a7b42b08b6ec357f442fd17fd1ff60d171cd08efff046ce3140a0a6954f0e7de811f2e5ff80dd9cd5d9cfff381d0d0e101c4de5bb403a443e008f1ab0ffe3232ea16f696af90842e392bf90b9ba2df87df0fe278ca8efe94217037e51b6e9422573c464ae842e874eaad5f843eeedfd2842e6dba571c083dfc847d61fe141a381dc1d2ff267f43c6c94210e9ff775b196aee242dc81a210e217c997f87357663577344a7d98bf80d786a81a2e38ff978a89016af04284ba1d08b802ebc43ca0b57821425d48845fcbfd50b4842d550bfe0dc21a6ce4370a10d55ab2bcb577b6eed50ccb5542f203471790df190be38d59d575f484285e406e10d1c42e7f8b047c710bee1b3d7d21b85c42d30c6af8df53f1582e2d5e0850975651534406ed2d916f1)) (branch 99 (branch 98 0x5e322eac86efa7f502195d0df87043180ba848421bbe9aa068b8e6c7c5825d5abc10bab290a173fa885f260df8511f035650a579da33e31d75090ddf0d5108942437e412d5dcc85bd3c590605abc10a12eb26133f00aad03ac687c21185ab842a19d0170eeaf85d1c863a030336906fe411f92242f8823da0df6832720a866d208fc9abe621620bed4bf982a21abe6357daf0bd845b56d1242e430081085c71b089c4b2bbe4334863a054337c2f9832512833f4081085c708505387fe3dc22534d44437fc0c171cb65054310c02042171c7f8a4840e04113d7ff03071b97aac54d10dfe0236b64866f82f47845bc3daf6d5b0dfe837f46a8b8e16290bf80cfe3059d3b2ba116dca6a810210b8e08487d956ae92243ede90cff20a86ff819fe040e041dc61d0f0ddac85f0aa1e85a81046e808d469abfa047e8d510870f74d5fe35b3b4e0d14af650a6a8b8e71846886f88d5b6a8b8e067c51ab76f46a7ab5757408ff9aa2e38bef426f21790b9ab64310cfd10bf45ff46a8840a9acdaba4310cff10bfe6a88439c24ce87be3089e18b54421c0dda9adb1a50bfe5ffe421f60066d4b7a364315ffe6a8e3ec0e5044a2bf217f0e30a1b3c49e135ccfe5bb40385c3e024426c7bfa218c9496bb3b8545b90fbe2420702096aabf80cb80d1c6d46a87a8a534d0ce084412e85c7721086ad5ff823fe6a8e3577b6be2843161ab8571a 0xa6cdb108981fd4107803243250a57981819f2e0df97040e041d15a28c4243530aba9aead95d0850bfe5ffe6a99f33a10b7538d53534530a6aeead90850bc86a8e3545fe10b494a3624d84df38f34d55ab25a95cd593e283aba848621835442353465858ebab2d51fce08537c0dfe19a91357522d8caea12d51087f3823e1819be32ca9089e42dfa27600d942971aaeaf8fe9cb550c429d4487f3047509980df3037da6afb4c790a0306a810210b8e3590d5095d76948d2d5431d4bfc21abfc0ab80ddacd5fb305018040842e388701bfc217f0bff0ffc354e8a486214867e8d5fd1aa06810382ba855406ff0d5fe1971c7a4310cff1aa040e216f45f7a728486219b01abb01aa3811e006f80d5f0173e992d54296afe81bfa0501804084357f82045bd2148501038bef47d94d5b96aa14060103887cffe06841e111c6de35707f2dda01d8f0f817f190bc60df19021991a4410d0ae49435425749983488b2d6521aa12bae933f22ad06babe29eb21ab550c539d81a5f623f989db49bd4d5fc8e901b89abed067b49d29c060d503442171c0c5aa86a10a12baee291a4356aa9ca77e81835442171c0cfe1abfc047f085fc2ffc3ff1be112daaa729db01aa210d5fa4067d213be91d4c96aa18a7219fa270d5034421c31d217f01bfc357f84efe3cf4b554e034421c08de885bd17de89dfe7284a7292a70e2178011e006f81fc86) (branch 100 0xa18a72d5fd1380c0344217023f80dfe1abfc067f09dfc79e90d5abfe068843811bd10b7a2fbd1f65060cbe7ff25396aec04e1088341ab554e437f40c1aa210b88fc253889c28792b89dcd0e5bb403b1e1f02fe32178c11e3357c60cf1b7ffab296aa10a12ba9df4c0cfa6357e99e86196a773550d421425752f07c6e242e8421ab554e0300d020421711fa25ae842d5434421c4e96fcb5643642252ff2798381ab554e020423d2624a18b550d421425d607e1abe35aac86ad5429431380a1aa068b8e3250c5aa84284aebbfc416aa14a189c0501a2e217f01bfc357f86ec21ff1214a189c051128350a50c4e1aa040b8e0400f13f845f0b5e2b707726f2ddf04d503b0143e0c5aa84284aeba1032a5165ab21b2853b43fc160d50c4e0280810f733577306ee608dcc85b9b543cc950f82d0c5aa84284ba10eaf8677284842922189c0501835408108710d4e58ab550d451a84aef241d284a488627014060103887fc277f0d5fe037f808fe10bf85ff842171a9cc8e09e32f17f91383f91fb40530217f190bc668c06f8cd5f193bc643f193e17757c43f95d4242c4910c4e0280c1aa06810210b8b2c75396bad5435085095d77683e95d42524431380a0306a8102108b087fa11a1abfa06fe811fa217e8ffa2bcdbe22f20f16f895cd2e40e4ae07827b4022d0f810bc008f0037c06af809109701d1abe0dab643c0b10c4e0280 (0xc1aa068842e24a86b3d0c5aa86a10a12eb8a73138d9c21791b88fccee65f26f03ceeaff45ed7b08b0db617fec6866c0ac835c1461500e21f30f8ddcc1e4ce0ae4ee49e0be578 <<< 3536))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2757545123b1b2b05baf1b28221cadac5aabaeaa2a1e4e5029a7a8a6130a0ca4a30b4ba20908a00f9f0314059d46079c9b049e9aa199985c9758964f1f95564c9493a592524d1d9025218f8e918da98c532c208a5d892659552b248687858884835e8b828117, 0x5020486850301078306828481, 0xb0c0a8b098a040708898805068786008503848382028101, 0xe0d0f000c8d8e8c0b8b8a0a890988088707860685058404018303028281, 0x605020103850484078386820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 65 (branch 32 (branch 16 (branch 8 (branch 4 (branch 2 (branch 1 0xf4fa206a836a1276ee85f686ca1d8bd86910c6ec78a2677d73ed15e22fe8cf68d69eb387cf7ed1da23fd794836761c7efed236774969ffcf9c7fd79cf0f3ef67749b22e892894e7d782573ffd7cff871e1c312dcfafce75cebce1c7f4bcf7f3debea9865bb3aff3ef9e782671fffe3f3826ac4df139a7da7627acf13feb6467bfae2832a18a2e946ce77bfaa92ce98a56535679b3fdfe8a0b39b3dd5e413b152b33d8299938d14f9d70544e756466c54e555a2ac23bdab19dad2cd577d13ccf444fe7efa73f7d15bfe8aeb20bd673af20f59f5f14c09d8d958cabe62c3302ad2cedb3b2cccff209a00b4451f2094092c8cd70e563843eb1c5932338fccf3ebc7e7ce90d96467c80d05f7d45ef8446274d9f2ca486cd2cc43b1f9f2cf777109f2cf777cf30a9cad25b38425919c38fdc1a59f98a7c38fce3fff12b129049666745ad8b6e2df1f9f5f1718fcfafd573ff175ef98acf8bb19ec6cd7738c5678bcf7cfb5e8d77907ead9e97dc5fd0061cf181f79f71c9159e2d87e46a462745c8a362d62ec5bbce3c56fce2bd8002fdcd7bf3171fd7faf2393eabd66e05fbfc7880f9f388133f582819bab13990380966467b8baf7f50580c2daac07c3cf285ef01836903d8843290351625682710a0aa9667aa879149c157417c0c81a37d9d8bc198c3f5d4c0ead6c0fc287ec35dbd84217bc8fc5087c4442250ba11b5eb81c3bc9 0xecafb1b3b5e6097941d779b22d28e9a040d81dec6cec7989e1eef3dfc86420bbbc568f70a4f7ef15c3dc3b3dd19d9e3676117317f67365245250d304c57b1ff5f3e7ba0ed07285940cd8b6c051988ed3285ef3c15afa8b79e7c1741e41273c18efe52d3cd0be3f2939e0a25a52b360b8ab82d9978ed30ca544ab31de626529deff1545c4fbc0c4af77f7f05bbf83207086ac548cdd609cc01f1f6348ea4c779168652304ac5ba5f9313f181d8ad0da3a3c8dc77efef95e35d446329286981e93ef2c93dd111dfbfba6ad3529994c4e012c938d011efdfb01ee9a8f3c14404e0020d0887153b1e99681c8f688652bbf695f54bb371daf7b0942421abc0566ebd538031e628992ecc6321ef981423601a628d27ddc61f7444e20ec8409c0c3e52b15cd92d98dbe04a1250867c4831a85e11719438cc7bb25a1948f122c9406c77a4aa4218dd9b25a3c5736c0f4259ee39148e64b67231a396e86d9f2d9021083847406bda358b494865a3e860e847c44708c33b19478043371da5d23149c67a12f0c8437766c96818d194884c22a2592e0c84b732d3f4f07c2034337d564b40c686d8ed1cd5037080796b8e7bb4c0ec26a00a1b5a45339082865abe8b0b846432d0d3d9b4402c21e00619486762912cac0fc3310c58a4303c22605a1908e42202a12da2a0908584cc31a19b86a862bf433270350cbc31e3e8766a19f80384247e) (branch 3 0xccc20613108886e8698633cb1219181481580686f86c868862c74859dd0da21e223044e78f0e3e70f38622bce75cebce1c7f45c46779afaa35abb3affef9e7823b1fffe08fb121c48e9892f7e24fd6c69ca52744ab23defea9689768d59e6c8f7fa262ce6c9757965bb14be09963c689aceb826e73ab1a6c4e653ba2799be89fc3efdf4503250c69893cfdf3f7d143fe8a2b2cc759cebcb3559d9c3e2671b4c654731499b295a59f96e9fa9629996d0ca68965a9969634d70c4ae54f8fcf9d3efe73cd989019634d2a31f9f3dc1a7cf7cf367662a41a5999634b2f3f4d7905a9ef38694cd71dfdfdd90988cc20b3a29ac5578abc7cf38fcfaf15679e2b7df3099f15c19d8f1e1af15fef9f6b00def35b382c71f1654b3c39e3f3ee1f2133c5509486c85ce8ac056c5345705779c78aaf9c561dace2d2a1bde696b9c5b7f5febc87cfaac190815eff1e2b7f3e715c32f5826190ab12395cc5d5990cee2b7dfd57717815aac5ee1e791bef1780342fd8af9a20362c44d2ff100676a6a3b20b3827a80780500c3bb3b15e19187ead98095ad80b8477b0d7dfb5f0df79138a5a7c181a246f420ebd54f221c85ecac71b3f5e6027919aef3642a50934ba01810ec6cfc798a011ef3dfc8040c7778a111e059efde288478427ba0bb3c6cfc20662cace6d120b239301c27b1ff5f3e7b8cd8cc8dc8bcd8aac021b63b470df79e6bea13e 0x79f0286720879e05f7f2899e682b1f943cf021132889b02825c154d91da35a2a225b7bcfb4736777f8620627de01223bbfbf813dfc0d656072b14b3215824705ee3ec390948cef2150d1182262ad15c8c9f858845683d091e43a3bf7f7cabe02b448e4c1043f7962bdc7a3bf7f7475a3a51b28c9c17ed718c5a3dfbf68cee8e8f3c5bb5ce08c666079c534d501f1ed16d15dfb44faac1908ed7fd840d40e578bb642bd522c5d1e72bd048068f7f552e362e86898a716eee16fba1e715b84405be51115cd8bb3183c21a059f1502b0818caa4323dd8ba1a23c44b160063bd2890b011d9b17478ad11844bdc7a2964c5d9c85e8e4467cb2903308f80c7b4aa2e03e3ead0281388a362f33f19503270c84769141c525192845434433fd9b17405e8ca259c84044b17802113cc84fd26070090c9f558ba05200a3b4307435bca1239ee2108e806862b486646062190afa319e84143210c5ecd9881d81c801864a2922d30250db019148a66a07e02a1a23966e19d844e8ab2d03708d808864e1ae1a5fa258f01b0d90d51f4437c32f0cac0d47edd02f08c843c33f0c5863bcb1a01602619980786521908688c50d3673a43d223fab1dfa23e89fda1e58d0c78c33a73a43d223fab1dfa23e89fda1e58d0c78d387c43cefdd11a73a44d22bfab4bf457d17fb53cb1d68869862f63886dd119d226915fd5a5fa2be8bfda9e58eb4434c6)) (branch 6 (branch 5 0x39ce911489fead0fd13f457ed2f2c78688c31119d226915fd5a5fa2be8bfda9e5a21a630fbf79633a226cd7e8afa2ff6a7963641a1698637799ce91348afead2fd15f45fed4f2d10d31e62258ce88ab39d22e919fd5adfa33e8dfdb1e58dee34ad50d71ba1f3d11566c45e1d119382373dbf477adb7bbec8eebd7747f490e9238db9f125949fbf894ef49564bb3f12dde92f9f2cb4f96c5b56e5957b4b44be531da66934dd4c9c32fd9c4a3313f4db33d565a3b4e73cf76c5b566da4e3315f4eb310cdf66d8b72ca4335148d65a292ac9c7f56e592866619c8651fa4fe94fdb565e19b864de5b964619586c864a3746cec8ee91f8fc496527efe253bd2573f12dde92f9f2cb4f96d5957b4b44be531da66934c9c32fd9c4a3313f4db33d565a3b4e73cf76e59b6938cc57d3acc4337d9b6aca4335148e65a292ac9c7f564a19986721947e93fa53f6e597866e1937964619586d864a3c474f5d91f9b7348fa497f5645fa4be93fd92796e86463f9f7fe7ab6befb6be65b5e71474f48fe925d24f04a66c8ac9b492a4aff5651fa57e96fdb9649655e59359186523acee8fdf824b0f7a49fd299b72c8b48fa497f564e1917e92fa53f64a193796e864630cf5e91f9d24a927fd5927e93fa53f6e593796461928acf5ebcf5dbd70c47ee92c1278a53da573ebb7cffbfcee96c7e7cf497dfb73964b995ee5925956931132caf7349 0xae26fd7f4e313f0ab2caf335dcb2ab32fd35136caf337df4e713bfcb23cc9732dcce7322b24b2cb36f32caf3312cd4b2ab2f0ccc76929dbba5f9c130d9d565965dfa5fe99fd987965d65a37f9c7e7fdb12f9d2622679a4d7137ebfa7189f02acb35dcb32fd35136cdf7d39c4eff2ce7336f32cc4b352cbc3330ddde262774ce6cc349aa4dff5661669fa67e9bfd9a796661988a4ccf9ca6b9665df3ccf32cc35ffe99e5988a4ccf5ebbe5925917d794d72c9c32f0ccb135d26f0cb22f33d677b24f38e77f38e7ab24efe593acfccf5645efcb2fabacf39f79e7bcf5eac93d799649e5938f5f5dbfced6d5955915986b3b77f32c8bcb31de676b6acabefcb2b5de24db5655645e595d15ef9cb2ab22f2cad323aab128dab2ab22b30f2cae8e925bfcf12dbfcd8989d133d774e69ebb27589da27bbf966d671ed3f141950f6a2a5180767148033f52817559f8ed4dcf3dd98415a533374035f53b3740300bd9b36b3882452899f8a5001c7f566d67102806867dfa83ea3fd9859b402016009e59c59e801867e1afb44cc4e749fc78fc506543efe28bbd28f3f149de94b9f2093e59e40ded4914b95376a7a5400c02f671440d3f5483f54123b5573cf7096954cf6806d1f55b3da01a027b3679028088a518245294063fab3c80403c054023f50fd45fb3c82c04c00bcb3f0070050011e2827a50eca2c547980204d286947fd4050) (branch 7 0x27ea3fa93f03790140200a3f9f7fa867ae367daf8a29eacfbcf8a099d1478fa5262a5db981208d29a94ffd40904419fa8fea7fc0d06790441600a3aceea3dd499d29694dfd415fa9bea7fc0903419e41201631ce9ce9474a4fea06fd49f52fe08f2050071b673a51d293fa81bf527d4bf823c81401c528e7ae2a4e40d9e6739e7aef9026bffd49c81c75df14914b8a9bc53d2a3454f7f3e77f9efbfbf9cc21a55455847734ace7d7f56b13f0bb575415087ffeb217dc85bfc8677fcd642fb90b7f90ceff967fbcd41d0b7ffebffffc86f06bcc84705486f0421301ad2aa76e2abea08e55811a390a41282d8abdbccf59de08efe7cce8a5057bf20883567de79ef3d7af5e679ebbff9dbb59f421096b3b425e7ace9087909ef33a59f7df9ef3a59f421e679af7cfbced67d087908a02ef78a3dacfa10f358a5dacfa1084bcf5dfdf1534eca7f7e9520ddbaabad9c158c84660c85b491a56ff509431fab7eaefc2109435e4190b59080c8d33d247a53f7a54fd599d2b695dfd42e035fab3eaefd904190880d790c80b8b33d7a48e74a7a54ff5087ea9fab3f6410b79068088acf5e7aedeacac60919b3d25b6e74a7a54ff5087ea9fab3f6550b79068088df3d25ba53e74a9a567f50b7eacfab7f65506431e42202e34ce7496a53ff5067ea7faa7f087965601a225a7afbf33829fae8a9b3d6cf8ac9f6adcabb6efcfa5786774b0 0xced162131d70e1098c78aa99c8cc3d10425a5952cffa87a12893f59fd69f8722089bc8621e84a2302500bda2aa7a56d8afdb98634b2a59ff50c439127eb3fad3f13790c439118128b33d2b730c695f4b2fea22fd65f59fe24f21887408c4f4adc39c8677218d2be2c833b9a59f169ebfad589f42ac89f7224fd6716829df5af16dfc8af0a3cc86708c89c8621d0251667a56e618d2be965fd431117eb2facff12790c43a04631d99ce95b4affea1cfd5ff597e22f21901d1862b73a57d2cbfa88bf597d67f893c87408c4d7fe6ccf4afe965d2cf31169694b5fea28fd6bf5b7e1c8922af22289c0a436f7588ec55f1653bf759e8b4652331244da4ad2d3fa89226fd69f5afe28f224b290271be40233018a4ad287fa803f50fd45f80bcb290011fcfbcf38a5676e0a1cc01a50d28bfa80bf517d67f893c80400c6f9eb9d286945fd405fa8beb3fc49e40200634ce74a1a517f5017ea2facff1279008018fe74e18a1ce9454b3fea24fd67f5a7e26f2030251145d7d7ef38acf3c3bebd679912e1262d365afbe7bfdf0fb8921dc24fb59d7f653b914449eb8acece1068f7df67b53ce616ecb562733b1a6ce29eda211e2c66a13028b3a883f4f7d6df85ea15790bd428882cec05f689e9da16e2b1b382db310696217ba96e13abfa84ea15459fadbeb7fc2f242cf21792108158b3163b2d82dce96fe73a5c05fb14b909f03fa8))) (branch 12 (branch 10 (branch 9 0x4f802c8c3f5bfd73f85fe00c3c85fe00bc0b479b38eb216edc7cf99e6cc85be2df1f8b8cc591769734bafea1342c8cbf5d7d77f8d3c85e4859174620661bbb0c85be2df3a5c52e7fa84e4059187eb9faebf19790bfc01645e0622b3bf9eb3cf8b78b8da16ecb96277aec5d35f660f198cb4a80bcc52ec2747f509d0308ca34fd55f5d7e17e00cbc85f803083c04c52a242dcaabce573b7909461eb216e7cce9b3cce721e8a3c8a6436cf33c556dea0ed7fea12fd51c83c52a27d7be74f5dec8acba0a85a0cfaf4ed6f8ca419c8e59880e81686f74484faf6ed65d067b496df5f2cc6a645c73d597415ebcb3192ce249976cf9e659e966325de764fb2eb2e833cb3192647b3b38ecf9b33b7af3da4a79f79dbcb23c0ad8929f5ed9e76f8aa9ea0a85bd798b0e67bc82bc84f05b8aaa765ab2eb2e85bdc2fb966283b56d90b59a8e677c85a0cf21dbb39675e74f9cfccb2e82a0cfaf966285b56f906796feb32cbbcb31ab39e7bced65d0542dc7cb315b5976ccb2ef2cc6a0f80b739e590594790e89e659479c33c48f3ef8e79ebdf3c3b74e73fcb5acba0a85a0c83b567201fb4cb5a0c83b49567e39651b32d6833d79f796b7996b419e79b312ad6b2efbf3e2665ad65df7e7181556ce7de5ad65de42f998ef3132d6b2ef32d6c4db5acba0ad276ce1e597d4ce3e65ad65d0542df7e42f56f90542debce989d6b42de7bc5035a 0xcba0a85a0cf217e057be7de5ad65d0b419e597d417a81b500f5996b419e41b20ddd865ade7de5ad65d0b419e597f002fc0ac51b5acba0a85a0c83bcb2f900bc86f90541de7ccb5a0ef3d263cd96d8cc49d91d8765869b3bf4eeb3c7a70b1aae5ccdabab3efbf4f8bbdfa7dfdaf22f77e1af367fe97dbecffe46ddfdf3c3a2f065b17f003ce3c4079c700b9af7e7e0701067a467abea0a82eff1e3f01bce20f804581302b3e70fae05a0355819879e06a2bbc0e437621e3f1608571119aa3a47a7012a13e0a415cec16e7017f8c638335ad835851dd86b687f6363ba11bde5031439f1d83c33c8dd098af58ee88329cec8f8ee8c7e6107944d7784365012999a014f763f308bcf7f233489eef08c7a7bf78489e9ee94ecc66b1a86127309467ace147c8f4a2e7e2080ef29daefdfdfbfbd687907088980833d8d3b360f604dd93a37bcf0a2bea53e79f0a9019052cf0afb8ce43caa679a2ac7e54b3c2654caa26c2a4eb80f42c53773cc2753f7bfca12713ef05151ddfdfc29efe16a2eb10c44560138176385eaaef0ad18f7eeadeee8e55bd806fe968ee33a93db159d5564d078cd2663ca563bf7f7c8b0cd782e8c956cc0d52f79ffbf7f7475a3a5552ac9c06b84dd95e342c701bba3b21caaa70301d532e23433484880aa5eec9bd4c5111d84c3242f7745477476cfe030ef631b7ce69884ccfc2d410ad8f7832aa9c484654) (branch 11 0x1c79544573c632a3e140f80833482849c640c6692f1eea58f041471de85066939082ecfc18195490a97ba22282731bd9c8cd2227c8ca3aa021190977b0119a53c2c23e129b881aa18c8c2bf476389f8a1d19a54e847c25fb31bd19104944a8a153c9b9f89abf4273aa37a1191daf0654ac262394b472335dc651d53d08e84540db4bc44c26ebe149484dc0df66328ea9a842c24e12514be40c29a111140490854a8f8e5230a9d151951b0ae84142721130817e043f0ab84247c010f08b857bfa1a1590b184bc0dc0fbc8ca3d09d84cc20e10103b0818b5753baf345f45fe0019e3c38f9c3ce1803e73ae75e70e3f81403ef35f50440f675ffdf3cf005c7fff803580fc08d3027df815eb1d9c85ce81888ef7f50d81c3f90cf34477fa07d9cd13d5e51bd88760203d1a08e75c04a73a8ecd827914d05525d05b0fbf7d05d1303b302b3f7cfdf418ff419b28feb39d7948eccece1f0431a023235306f345e8d296942cfc720ea37622f64a3742364766b8606647b1f9f3a7dfce79a3e53123b343f8fcf9ee9d9f3df3cd2930813b29091d9474fc47ca7344f79c343a828efefee87980785393a0ed843e1163e79c7e7d7891f9e127be6a09f09547d8f1e1af09bdf3ec9d49de6b67028c7c29a2ac39e3f3eea69504f085532a49514e8469c6c1d84aa1ef38f122e7127ecaa15d549de68b3385bfd7faf2a69f52743c2b3bfc7897 0x79f3897a3b4601e87d160464c218d9951f7093dfd4ca19a873961a61e79597786698d0aeec4d47e149160051b626e94d1355a4a727015a38e1cc3a52f6761328e30fc9261dd6b61e615a761afbf66ab2ef2aa8a2bf9ea762565945d6cf51e953f2f3b2518d2da3cc3bf2b0d1de6ca86577346298853f634b47982ea8ef3dfca5e15fdde0c2a39393dfbc1954729e7bae7b3c69685c4c29b398fca7256730f941d8ffaf9f3dd616b09594aba6c21c0fd091d82acbbcf35f5603cf3e302b0f517d3c60bbf920279a6071f95f4f0fc8095fcd8c0a81c085071d820fec80084ef3ec1507ddfec1ae227de1caffbbfbf8c077f1844642cf6621a87d980460698fb61577b083ef2a181f8c00211103c41cfd8253c569865dc7952c77efef9268783f2b398c3afbbc8dbdd6b1dfbfb90b642c909241ce06c828c6ad8f7efd81f72163cf0b9053801a4216ae2228185347b021f8efd807a93a1ebb36ecfd630b3d9e1921ebd4206f679c9a26e13b1efea398c6f60fcc1e56f77513eebe9c4b93f0a27cafe2b98de531a7a17b0ad7c1f5642e2b240a38f71bd83f1e000dc2623bd0caf213fd98decf091510403dd6b14523794e54594e5513e5170b0821a146f61841529abe4899855441a1be4b4645d150878ec2175141689820607e12dd98dec516532009385bc48df25e080e43cfc293509b8457546f62ae1331daf14b082795dc73dd)) (branch 14 (branch 13 0x4f042c27606da5e22215f087d9f034ac2e610f037d9a3e1690b384c42262821010a9842528ea805230b6850c0fc729284a410194aa36165042427e1150828403f001e852420e9035f5fa1a11d08c858c7e8585741070be84b40dc0f3c8ec27214109084f422e10f03f18af22f82233a54d2fffa8f3f5ffc03f1f790881e8c15317ecbc67401403fd500fc07e05fa05e47e1011becb55788b801b80b2f1b8169cd00d01d027f5402837e03f04fd06f28150508081bec7179b80e7405407fd504fc0fe09fa0de500a0610518e73a01a02fea817e05f03fd04f280840c6e0386ce9c3860167407409fd506fc13e0bfa11e505083869aef115b81b53a0259aa09f81fc17f423cb564106a0a1abbcc036a7404b39d02d037f542bf06f83fe86796af7106a1210b10133a0580dcd03f023d7fb13102a09943f72867e0ec38817c23815fca2790ef3285944721210d0c6ad10f3682e1dc1b707c3e67108b427a0ab42fdf1a19453e066437dfc0eef41e8cecfc10ef4239f2909f28450aa194528f7b10823912ec4e8510948d848f67039253f1549f55211d8b73cf742a956859255f17494257b34228550ca29474252281921141e8d8fea8450ca321270968473f05f86fe9184ac231e50ca2945c23e10b0848dc1671f80d907f7f02fbd0667e06f7a0ecf946cf9463d86c0ec87f6214228a84776702d1f3f12487551b1d89f3cf74934 0x268fd1f1447c24bb345c24628311b141c8a8fea86848424e11afc1fe17fa3a12508a7942c2321170868f834fbdbe6dd6db134567de50af80d3683fb0bc3b8621bb007427668becd16a19a0da0efea8b51afc3be1ffa29473ca2d4328c846c407e82f7e728aee514d05c0d19fbf507703fd7fb13e0542128eee51afc3987e05f0fe08ff290e473cca3251fc8a846c40bb7877ee1b9cf341d03c67efd421c11f5fec4f815094a43b947bf1061f817c47827fca4b920f328ce474a47918a3611f1886cdbc3b87668d683e843faa3df887c47f483ca3547423e2077b0f9c88508e44b1a43b9948f245fe6de148b5c759c3ca37ab04522f3d894dbdc4ede02884e45c79cea92526fc33e27fa49e526a2e2066e27873a1482a33f7ea16e0bfaff627c0a86252ddca55f8b30fc0be2fc19fe531c967994a4a5f9270958dfe71f9fd0bde0a415dc5b3a17a18fea9552efc5be31fa5de52d0958a169f38f22fe7c18e52ca5ddf3e71f39179e7e313bf1a55f0679c79a63a0ca55e52bd594abcd652cce736f7ee2f8d27c9552ed0d4dbb685522f6379a17bd8e5b48f26bb949c2694db0737da3b8522efe67ccdb48bdd1d1ca4f55b9e73ef29651f1cf7942a978e721f36d18f043947b8e79f884efc285522a65aa6a39e677d7ce78eb3cdb4cf799de8579e7bc14de85522f35ef9f79dc5d0aa454ca958e52ca475237bdd9aaac0ede85522) (branch 15 0xa65e6b28c51ccca31ce518cfae7aefc285522a6547bbe7aa154cb36d1fdde7aef42a997de06ef42bfc0fde85532d8213b8975dc5bbf9c7a0bda31d7ae9d2898dc2b11b4bbe535c97ef29152aa5d44bd8f41fc90764344495a4ff6708d413f2450f553d1d92f3cf748a97548d09282be4aa0848f669754714429e8a1f5147f54aa975430a484f3f1ff917e9553f091850bca5d44a9d850427a18dda05412c45bde0f79f07f24154ff63f083243efe1177a23cfc24ef44b9f2a49f29e546f63f09324bd93513a86149d9c2252cfca14dd551c7653cf3dd50d14a9747ca94b0a8ecd450a78a2351c5122863faa5550429a1530a37e43f22fd2aa921510a1794fc27a1450a08f8fcdbe104a7fa67deb29e741f9dc82d21ebe53ea81ec8a11e493b25a26ce13a927e5155147653cf3dd50d14a92be54a4854766a78a25514511a9a3faa7d52c2a6144fc83e47fa8e1510a279502a1852427e37cf64136f721b48b7d540fc87e47fa89e5411f219e11e6a2eaccca81f90cdb4fbc2395177794fbccd6653ea81f08e6d24ebb92a8fb126d3bf427dea4ecd4aa99a28a29feaa354aaa1f94fcabf54bca9152aa654f0a8884b6f1b1b56fce79a2684e33f7ea28e14faff627c0a8aa551dca9df9430fc0be53c2bfe555ca8799636414d2a9e636494b0a78b73893624fa1468539d15515ff552aa7554fc9be51fa9de54caa154c29631269d 0x3b93e7451453fd550fca7e55faa5e54ca9e15114513a77e4a795430a7d95678f99c95cfbf32a77d967ea5ee556c2cc96cc2ec4bfcd553192a861cf8634650cd8df85d9a69dfbfcf9ae4d61b66a968de1c2c7867ffa8cb873ebfd89f854752aee59f2e3b9572b3562fcbd87f0be65c39fe571cb179954f2de573ca956d0ae885f6997af4f5d38f137deb1e56b9389e5535455c395547b2baef53c2d2173ca9ee645695b2b7e5572d956d2dd553f5b4f5dca913dbd44abd5bb5deb88e799d35f3bebe6176f9dea277f2aeef32a279e7bca89583cd7be7de79512b356ead23959c29fbdd98aa4cc28dea2564adde68c277a955bb38fcca95ce77a959f5269dcc513da544ad55522aca8915eef36d44aa9f79b6a27f8676d44aa9c0ae7434b36d2d16f7174bc594d44e46ebc35eeb352cd1b7ce16bd9a69a1ba39feab352cade170fce3e73facd5ac2e1e52cad14d42de11fd60dc34b4d7af5f2b47b36871939ecea8ef3878b99f9ed56f1d9f73cf75a2bd68f9735f3f5cc2f7b35e451d2de28e1771fd568aea17d0b77e71f3bfd68ae217b0ba795ac2e616f1d9acda6dbfc38b79d56aaddf9b7ce3f5bbcad63e6d3c38cd6fd59995abf369b7bd68f0e335bf767136d68f335995a2b57b359dce5471e7c24cf3ad570a8df927ce7f5c3ca8e212674730e867efd477c3cf5fec4f8151ecaefb95d3f3b61f817cf387dfcaf7976f32b)))) (branch 24 (branch 20 (branch 18 (branch 17 0x995e72e217516e7ca3f5679d1cd1d7f55cbf3af9dfeba795c42e63e733c3acd73d59995c3f399e7cad1e1d66b9e9deb479b73a74f3de77ad1e6b3be77ccda75ebb3d74d9f2b4570f877369e6fdcf7ae7b9f5bc2978cd555a1ffbe2c025e2c1863760c0a3fb34bf66bc57aafd201a3d5ed5304bd7faaed5eabf4817ec17d83fd7aaf9209e576af55fa402bc8206343c9c4f713e4e45bb477aa66335eb47f4c07f55e2bd538afdfb01f607f201e578af54e2be85fc41db6998ce79a3d87c33f7ea3fe301ebfd89f02a60657fdcaf9f9fb0fc0bec07182fe481e5fbccaf6480e5e42fa313db0fa71da7e99ace980a607fa900fd81fb05f902f2be57f0404619c699d19d1fd301fd57efd80fb03f900f2be85fc7f36d3355b35b0fe7760179d89eabe056335fabc68c2981fea403f607ec17ebf481795fabc598857c101186778ae8ce8c2980feabf7ec07d81fc807966215f0bf8c53336f0e4c2b9abda602981fea403f607ec17e40bcabd5fc1011bff9d3a66da8233a21a30feaaf7e61f603f5fbca8215f16654319d10d117f550bf22f987eaf79504286210fa915bf7c0c3dece68fef7cb018b0335deafee6480e201fe7aefb6bbec2403eecc763ac60b7efdfce99e5310a0eac19e48079ed819b5839c7bf3dfd574dac275c7fe76b0bd716197f1e3009684bc6147f6786abb820d2155fbf18fb0dfaeb510690af241241abf52 0xf0baed0627c602df55d39dac375ce987a623faaef510a90efd86fb11faeb2443bcafd21a08588c05b5d339d30d18719fbf5311c627d7fb13e054c54aee488ee5779c21dfb10c3f02fb13c62ff95d4915cbaf708879921a489e2160878b336b0cba6d61c85ace986a623faaefc021921dfb11f627f5d7e010c910f242c10f11865d36b0f9d73ce9888c48ce2fd4c5718bf5fec4fa153192437115dc90c912fd8761fa17d8ae317fc915c44bcc911245f10f043479b38e6de76672c3db5d36b11d7af9c589f38314bc8deb68cc8748968dc87aa62c877faaee88748a7ec5fd8cfc8748b7921921d2255b4115085ec32ba6d37b6b18ce8ca987feab64867ec3fd88fc87795b2b1821a2574da658f26eb68ce8de30e338bf52eb8c47aff627d0a98a958f10fdcac5197eba61fa17d88e317fc915c43bccac78869227962ada0663088579acefdfce195d36ac7af8ba5c466208cb46546ffd4415b3f37f9cfebac92e1e441195630b68eb39d2c6975fd465faebe65fac5e442066145de2c62eadae9b4cbae746f9d1cac74530eb17faaef42c55b2433f37f9e7ebaf0162aede562ae216d1d673a32a37feab67e6ff39fd70f2b185b404768a995d2b58ce8ca8dbfaade16afcdbe6ffad9e5630b582163e65361b66b5eacd9958b4653ebf39e4dbcf86fcad55b30dade9636a5ec7336e73d3cd99e7acf36674f9c7cb1b95119c906f30) (branch 19 0xa574e4df958bf38e562d563d5acf30e56fdfcf2b77d4e26de6ba6dd878c6ec6b1570ca4abae9c79cdbd2b1671f958aa8efe6ddb58b427369cef553bd54f547aaa574900f67cbaeb2ba9f6c27ac80e5ef728984d40842f520dd1849b586ea8f4806d61faa163944ea219c587947aaa7944e4935abccdac423d55367944e4935a886ecece3b3e6c61e560910a16b9ef3ce1954bcfbcf3eb9211b6858b6437580d3ebeaaa5591ca6b52b23c2a9553ca6b250b799ef3698aa9e5359254f619b6b9794d6a9e7de6df3e67d7bd1eaa9201eca95f1ca26935421aa1d23db785431cca76513b34cda3c8f4807910dc85ece79cfbcdb5daaf8e7bca3d552ba56d1ca26935529e5987b58e69f8f39f2898107e1532c651eaa95d2402926a8784b42f639534733bede1c692e810c651e900a49af36c8385147360bcef6328f574fb1beea28e51fa934a67b0ca3d514728fddef28f79947bca3f35860d31947aaa7df7a8b4728ff03b1b96328f554ae9e51f925d77964abde7ab1947bca6bbba4eab87cc49a9551460293bd1eaa92015a4728fd4aad440685777bca3d553ca3f25e0dcf56328f574fbaa639dfa6574f287895f3de58ca3d5d2403cd7be7de58ca3d552ba480524ac63947ea2035283b4cae920158c73661023d201e7dd9faac5031947aaa574900a49e51f90556437ce995d29279f328f524f2878b32bc6b28453cb30883308 0x508c224229e441c72847cca116619ce2c508a79661f5cb1947aaa574900a4944a89e95529262658cae94928970cb1947aba4805128af638b66328f512e72c67dd195de58caa95d2926524cb19f79632aa574ff0358ca3d552ba524ccb19d0426e1ff3811efc2a2ecedefdc8eb6f3d89b0f5bbebee9e84f3dfdf0ddf93da55eb4f7634f2a57c2b52e8c987bf865de8d55fd9f86ea57bd1e67caee7ca7952ab67b3787993decfa8fd3d4b185e7670c97b3f6157dd55dc76c3f3cf752a4334c3af6bec4af6086ecd3ca955a4109146abb8a3c58c7f54f2af85f41110bb7e61f32fd7904342c5e53ca955542da1690af8b49a6e2bdf841e3030c4ca1af66fea79d9ef67de1ffab0b187cd633f627de98ac58bf35cf1914f8c5e58cf75b4786fde98d22fb3f18eeebc8a3dcf95e4f9552df046bd9eaee21e658e2123b61698f5552da08dece1b9093f6415fa08eeaaee3b3022639e7bb2304442bda30212bec49090afecd5484c10d046411f14c2aee28f16d1cd55491704741110bb7e6eb48f9aafa3f5ec11b0af85a3cac608a85e41090b68bbbf1e16f8f38d918078ded51722e41f463f125930f7f0cbbd1ae7e1bf7a3ccf95dcf96f85b3da421be4f3b3da3e58c2efb3864bc9f9faf7aab68ed85e79ee4234c2af2bec3af2084ecc261690be8a552da28d5631fd55f0bd821a168fcc3e65faee084858bcb230df0130af8f12139)) (branch 22 (branch 21 0xd24a955fd425faabe61fabde5918098c739d24a955fd425faabe61fabde5918098ef35fa4beaafc25e59186fedbe7cce7490a497f5645fa4beaafc25e5be1918ed2120fa2ee0926aeab22fd55f30fd5ef2c8a1300714929f39557212ce1f3cce73ccb22f892aff5fffe5916925375bded559f212cf33de798aae7f907d0deb22d591e96f79ac5437ac8bccf3765131490dff496015898432ecd7d4dfb3cecf7c3ef53f8c2e6af9fb0fef4c4e2c579ae78c897c62b2c5fbad23c35ef4c6115d9f8c6f75dc51e67caee7ca5a1bd231ec5d6d10df278be8ecfe98d5a42efb386abe9fb1c89d0467556d1d851111cf3dd270de90d0896920beaf852fa1bfb34d4109045c11b1428b68a1b5a473522a08c844c269f852c63e36bd8fd915790bb86f84d3cabe08984b424e1131da427aedafd25f0afd12f2c8c28e36f9dfbeb3d79db3cd65bde6799dd2137249111d04f9bbce3645f02b229efe0bf7a1bcfc24ef4619f2af9f2c8aa37b24445430c99766b46e96858f6705d693f3c5b7555f1d9ea21e79ee88578d1ead2be7cb485e766c8a9a85dc50dabe28c12d1cd5270b685ec2bdf8a222be2e887f442b185e4259e591510a2614709a849c62929b826d0ad853a17db9a21a1ba24feaa37e49f30fd2cabde510a2549a9a851c6d9b42bada296ede742f437fd534fc6fe49fa8de512a4d4b426a3adbf5cf5eb76ee77055bdbe0a4d 0xc2f6ede2377126c6096ecd2ca69a17a1bfea9a7e37f32fd62f2af52d09a8647b1dd9ebd73a17a1bfea9a7e37f30fd5ef29684d44a261131fcfbdb9e6efafe2f3776f949b5e799949bca4f46daf83737526f293d559bbd667d73776b22a4d4b296edb293671a4dfe185bbac8a9366edbdb70a5bdbb71329dcd6e37d8f16dd71eedc0fa77ee7fb577d9ad15dabd57cd1ad30bfd4847ec2fd87fd7890cf2bb578af55f2b482122e359c0f3bf47b6f73ec3b9ff6c2eec3fbf7a627ec566bb57aaf9a3ea62ffa9130453f62bec5fe444114f2bb578af92195ec1131de77efb75f9e7cf7f5e3caee303c9f67bb1f2f3ae3dd989ce98aa62ffa914fd8bfb19f910916f2bd57891304547ae6dddeb776dc7bb57dd47f376efbf3767af5e6eedf562670dbc3857cdd9ebd57cf5db86ead3ae35da437747fd76edc3e30f3ed8ae317eac65dc18dbbffbeec76cc7dd227b0629bfbae646f6645246246a44b4c5d321fd48d48f7ec87d91fc8b48c4907923522522a08f8bb3831493ec642474c2eec5eec6113dbb1b9912914d3154c5ff5229fb17f63bf211231235e48b489822a14916e7aefce896985fea423f617ec57e44bca92084858f624b1850bc97afdf2c56644b4c55317fd48a7ec5fd8cfc8b7922608a8b98a9e98bebbb19ed8ddd8e22b97d1d7322da62e98cfea45bf633ec87e47bc91a915045c6cc5cdb9b58c5a45bce98ea643) (branch 23 0xfa91efd90fb23f920f245ab4823608f8227a77ad21690b48c58a9db6f0633763b322d235a632990fea47bf643ec8fe483c91a917047c5cc64e7d73b79d31d4c87f523dfb21f647f241e48d823e36cdbcfa63ade74c85323fd4907ec8fd92fc917923523e090822fb0caf217917798c660c757ddbfb7fbddf5e2c84e646f5df5f3247f11ec6476e1c2a4e23dafff643923e2e643d7d73ebb7b64a678c9cf8ca578cacd4924937ec9fd94fc937925124a2dce74c9d329fd4937eca7d95fc947924a0938038df39d3274ca7f524dfb29f657f251e492824e3cce74c9d329fd4937eca7d95fc947924a09389e6486ef1938ca6ecadbcc946996a65ffa92892cfd95fb2ff92cf24ac1291b67ae647c674cad32dfd4957ecb7d97fc9679252095823e29909f39e595f3e32dc92892aef9f3779b73cef9f38b2bcdb9e739e76cf33965a48f7c65ea47d7ffe3affb6bfff5fb31992ddc92cceecbc928f9cc8f49769959b998dfb3338497ebbd4864917d59aee487719bf5efc7deef19ce4974985490494134936daccce59bf5922faf926924a0063c514f5245ebc92519e39e7bcf5ebc80f5ca29cb37848649177f24d24942d63cc90cefe6799263b1369cb339ed219dfc930a9354666eef219b7bf99ce77f7f337337bc917b91b1c934925aaecf3df3b646c67de49648d8e6ecf3de64864958c7cf59da433b79c33ce58e9d993ba44bc 0x65b924952412adcc9c912f3e679db3c925d86679b993dfeacb63f3bb2ff66e77673cdcceede49ce58a43248a4a3526638cd12d3cc933d36b2fbc864917925921b4129de32f37335bf958a433cf24ca436aee99aeb3ccf35ef9cf59ef3b8d10c92292891f1ca6521b5123aa7922fbdd9aa9e7acf36e79a4dc1ab98cdfb48be58a43248a4a3c90d9025629909b996da4af2ed225235924a6e63a64896671cdd5db3e54359ced5da44b324947ae7722ecf3662b358a43248a4a24d24d7639ba48b776cf5245ebe67a92290cf79dd9258a4324a324a3ee2b53fc5b6ec9ed58a4324a38562dccb6df7b73d70f5db7335b7a67b0b7f61ebebe7d7bfaf5dbbedd73b787d7d70b7f63b786bcf19fdbd7aefb1a09b5a1bbe4634639f5cf9bbccf9ef73448fadf8f1efd3bb476f4f3b349734b8f4a7a11f53a69a6b65277af3287b1696eedf36eefb69fd5a8b7e353c6a8a7ef5f928128528d2a5eda82a2235250765aa286bb6ae9ac2868a9ece35a5071553f6b8a1a2afaa5051511db5e533c69f9ee51a5225731af29babf69ca0a2868aa82bbb328128528d2b629ab2828a88a6a4a04ac8fea50250a51a55c14d0543f69fed4fe50250a54c15d0543c94094694894f055414d16b433b34aaa8d38fc2bcb4e5257bf8d477a6a4a4acfc6abbd3579f2554f92912a5edaa8d5e5acedada6b8a782afb38d41593f6bcadea9551db61cf3dca4))) (branch 28 (branch 26 (branch 25 0x4af69b02b2bed8959057f6652254415d14d495514d594f1fd4a44a682b60b082a9fb4bf69ff2ae0af8299e555054c15105245d48d779afc4be57faa9e5231774eff38fbf9dac4ad34253895e5a5e554948e99dbcf99e679fe7948b548f5615e348bcc129e6e6967469f7efdbbf76a3ae9d3e463dc49463299f1a9cb55efe35653477a6b33f1adef4d767c95b3e4a64a748382b1ed848d694dd96bbb6be9b02aa0adece35653715d3f6c4afea94d456476d973cf742c162d0314d45757db229a8ae842f6653253a55c16114d414d456453585325547f52992a60af82c60ab7ed57dabfca64ad842c154f2532544107053c1531b59baef35fa73e0dfa15e59b8d3e2727a06c584db9a1520da06a69ffa94cfda7fb51f94ef241a85829a139486880d883e7cd650cff2866a85eac06433cc07d8774eec263cb4f5dbcca738a6e4e2533fccb36ef49533694cd609cf286edb5f33a7ab36ede7ba7eab0776b3694cf30819b79eba34f36b5095a9bbc16f253d63f1a9cb55efe357de9accfc6b7bd35d9f256cf8d714e94f4563db5b1afcb61db634d9155057f671ab2c27ed8963d52ba3b6cf8da71b5ee5931b32cfa9b48db169d52cecb39cca74a7a2ae0b08a6b0ae8a6bcaa8fea53a53d153058c16b0573f6abed5fe53a53d15f0594154f2544159055c15318b5137353b354547133173579d3594d6ff52b1fb5bf6bff2b9e4a949 0x982a92ae0ac8d9ab92662d6b099a2660998ce9ada6bffa95cfdaffb61f95ef24cc156933a8ac82ba3d73b4998ea4cc493304cc78d64dcd6ecd7959c4cc5ad862d8ecd95dccac4b069b1a6cffa95c964fdb3fb69f966f257257a58a58416517651f922763af527633a67a9affea573f6bfed87e57bca3fc22760ae8b739d33d4d7ff52b9fb5ff6c3f2bde49d82ba0a7ec7253d14f1fcfbdd9e4998fb3d1afb77361b4afeda55bcf331b1e6e6ca71f3de792c3bc6c63676ee956f255ea8da5be6b3b7acced9dbeadac6dae933053a55a4eb255a4ef632adfe499829d2ad2660998d1b79b9b8dfdfcecdcddb65bf76dd79f25ba5c3db771bccb7bdb7d4dfe71c02f67ee0d4bb8edc2e79ee5c260b4e117b5f70cbd8307b32dd30229be2ee29bc2fe3fa96e97d0614176fdbcfb7ff979060c17cf25c25ca5d417b05dc6edccf8dd772e63cf6ddc6f32def6df537f9c700bd9fb8352ee3b70b9e7b982d3845ee8fb865ec183d998114df17714de17f1fd4be830a0bb7ede7dbffcbc83060be792e592ea0bd82ee2e6ea37693ae9bce9bdb693aef4df7dbfce9c0a707fa97d0603f6ffee0fe5ec180f293a2ed2f149d17f05f44a4e2ddd49c24e3c6f26e6f7afb6fbae7efedbfbbd732f1a7029c1fea5e2603f707ee17e60bc97a97c97f06045d944d75ebbfae74dfd381fd4bf7ee07dc1fcc07944d17d05fc6f9e9bfb7d73ce9c0a70) (branch 27 0x7fa980fdc1fb85f982f25f25fc1811b637f6fadbce9c0a707fa980fdc1fb85f982f25fc1811d6dff35bb3ce5c0e7b70673ebbb85b3879d4c17ee17dc4fcc3793060bbef3b67ae74e15389fd4c37ee27dc5fcc4793060c38bb39d3854e27f530dfb89f717f311e4c1830e0bf89acffc70bee26660f73261bf70a7cf9ebd4c079e67ac980f3ef3cc980f26068f3de77980f2606a9acfae6ec97ec976980982c976983d33de6e976fbb315fc706edd2edb9c4f7dbb76f7dbe6e717a71bcdbdfdfbed2e3bd661bb3736f7efdb6fdfafaf6f5f1c49c5c7d36f17236ada36e26f6fdb939e8e57ad6dd8b97a494d9ef9e8e66fde6476663a65265b4e498d54e698cff531931d329331fb91f737f319325331e4c656c994996991063c5c6f38b8e8fd5d391bb9253775c5caccc64c869c7a727fa990fdc9fb97f98e992994f28fc918d064422a3f9ebef6ebb6710bb7a38fefa3916f3ce9c9a72bfa98c992fdc7fb95f992f28a4c74c8831a2ece2178b8e8aa31ab3a0ba71ffa98cfdc7fb91f98ef28a831a2ecafa31f5c42c8c826b45bce8fe98dfea8a48c7e17f637f231e49ac82fa11516e05f5ce8fe98dfea463f637ee3fe633cafa08c85b7627f339636b9e74e3d391fd4c77ee47dc9fcc87923131a0c78db2bc8b79dbce8f69c7fea633f71fee47e63bcf55e418d19d68f67db8fa77f5cb91c98c98edd9ebd79cf6cf5ebcc71fdf 0x2e463e6739c7efcdd9e77cf3bf1ce2e4f2bc7ee554c86bc992e2e4fbe7d6dddf6e567db9738b993cf1cdd39dbc5cedb998f1266778e46faf1cdcea66a63bf723ee77e65a66bc99699898f16e55359d155391fd4c77ee47dccfccb7954c18f0cdf32d1b66673ce92f49cfeacdbf4e7cabf54bcb2d0cdc5d897d39d2728abfaaa5f957dc8fcc77966e153061f789c8559722efac172597337734a4f7b3a73a9cffea65a673f733ee7fe63a673c99b065c6ce64f5d1cecf499319d39f4e87f533533dfb9df743f33de4ce83362ec73b4e74e7d3a1fd4cf7ee87dd1fcd07933a0cf8ddcf9cf332633a7429d1fea683f747ee97e68bc99f06846d9e9d033eb3a7429d1fea683f747ee97e68bc99f0684155c65f19314d5ce5caf38f2e679f1d0e4c94cb4cf6ecf3a67cf33ccc72bce78f999cb99c996c733174273e6db37d974792a9f1d2a9555fffbebf94fd8ffafdd3e67933d3459c5d09c5d2966f8aa4d269d39c5d4f7d9d5efbbac6a775329edd7b79987dedd8e9d9c669f5b3638cae35bb935135566e0d64d76dcf5ebcb2b1de7af5e625b998ea69329df8d6d1d77f32664b371b664ca7934fbcce7b1b994fad791cad966f521ab35e47793455e573de7d7d4d08ebcdb9e726f36faf1cde4cc7acddbbce39e76cf38c26b6556fe9cddff7467794dda3a5a3a84bc6dd998bbcf730d329349aef35a38eb1993cc9abd6bad3ce8e)) (branch 30 (branch 29 0xb9949a4f26b286e138ef2653ccf32653cdd9d01f1f9c7c75f79adc61a653bf94326568b701f1e330d329e6799e5511de4c34ca77f26568f265ea9e4d5e34bbc299af3a4c379e639861bef5e7ba1ea79af7cfacf6113cf1d6da61a652692554726aa656a9e579deeca5759e6dcf37674f349587bb563a8c34ca4d279eb3c99914d5cedc7bd7cad9909999db8fca82a77e35f2b64263d4866e37dfefbf49391b56ddfedc7266261a65269268369fcced30d349f7930d99dba4d0eef3757dd261a693333eecc5186ff133b48b8930d349999f9ff5dfe6426676e39d955bfcf4cedddba6db2fa31f9dbbf4efc65b779efb77efe71efdbbb97b6de9d36fdc99ab7b39bbee9875deeeff7c666516dc5b56f9e639a64383ad36bb177b8c68e7be9e7fb9d9ee3190e3b5dee76fb8c6436f5da6cf6ced14304fd68d114b176cf3bbb9b7cd928e3af7b64fd1b3d26df71ddb7a3bdbfcf1dfee6ba6ca6da6e34ee9b546cd7de036a8d9a373b3369365375a778d7aa784d77fa9ae9b49b29b69bf0703f783ef0fe6ba6d26ca6e41c0f26ba6da6f26ec1bf173b1363b7a7ce9dfbf4e9d9ddd1def26d26e3dbbff7823c3978bb78e9e4cf2f2c9b5c714fde6a9c11dbc3cf3dcda4e069e138abef39c50707666e272c53c66d51bf14f01b49c91fd4da4dc4e3839a0df7eeefde0fcda4e183820df7936937a0e2837236acebb349d9dbebb3bb977 0xfcf8f06ddbbea6d26e26fbf777ef07e6d26fbc9bc9b90bfab33d73a6029dbfea6d3f76feeefe6e3cafe0da845c5064f9db9603cf8edf2bf4da76cf3960279fbb73b516f8eed74e66e722fab28b79acafd9cfd73d5169b49b5dfca2da602767776f6efe7ede059f6d37bb937137937d262accf3de76664da8e49872cccf1dbe4da74cf3f76e76efdfd76acd5fb537a39e64cba5ff779e76acd5fa8b8e7dd9caac4eed59abf792cea76d9261acc0c9dbbd66afd369b0d26d6039eebfaf2bf57f5db331cccbb7dbbb4efe71e03727ef0d4cb8ede2e79eebf57f470b4f11b9a3ef19b9070f6670453ba65c53986fc7f4f02fd5fd1bd0714196fdccfbbffafd5fd1b5070c1bcf24c41b9065c78c04ed2a23db33bc9c8d9a9bb9d3994edff5369fbb7f777f371e4984a84cb836a08a8df24e474c5db272b3a6a69ccfea65bf733eedfe6d3c914951065c6d2fab6cad289c8eb5f9afd8bfc8a795a47f35db3c9391d9acdac59afdb352564675f1addb9efa914950958fda9fb5bf914958f25446d927f25d7ae74c5d353fd4a87ed4fdadfcac7922a0a88ba66d2ffbca0e17f1f62e6df1a9cca8ebb3ced9e66b32453f62e6dedf3d76ad1e799b9a99deb479f79e76cf25477948c762536f6ad1e569a93f5359f5208d4ed2be09c85fab448a66ef95a245746b57eff24e42fdeb1b027209c827209c8b1bf9b5ccd9ce2de3b6e2dddf7edd) (branch 31 0xbf5fbf73352dda777eefe74f0d3c5fd4cb4cd4de8385fb9df77ff32d3720de792dd3693820cd8d1b89edccf732e3bd39df76f3a7769dffea6d41bcfddbfbbff99b06f3c996f73720da8d9cc8e718956bb76bbbd4c4ace9dfa787fa9c0fde1fbc5f9c2f26d26e26f41c11764c48f6ed9b54624674edd3bbfd4dc7eeefddffcde7936a0dc8f5c76cc48eb26241891dbbb36bbfb3c25e465bdcf4d4de4e07ef0fde2fcde4e17938236c97f5d74e74efd3c3fd4e07ef0fde2fce17937a0e08bb1df2ff4674e053c3fd4e07ef0fde2fce1792fe0e08fb8136f8f0e67075d9e76cf335992fdfb8136f6f5e79d36bc33cdd9e9e2e4e14e0eef359f5cf79eb6cdc4bf6dced3712ffa7f9ebd7acddbb1c04f9dfdf6787adbd3bcb7eef6eefaee6e3af7f597ef5ddc0dde2efefd6df6f1cf8f25dcfa796ee7bbcd9f8f3e9cf3ad4e44e54e67ef37de7fce34e44e67938d396367927ae64feacf3a7969e6fea72bf79bef3fe733c9c9072c5d65ab7cf9f339d25e9e5fea723f797ef37e72bcb2d07246d9ca5d96ace92f4f2ff5391fbcbf79bf395e596839236c9911e73343467497a727fa990fdc9fbcbf9c8f2cb4191174dea38fbe979f3d78e4e66474f5eb7799b7b79df3d79d33ccdbf3599ebe5967e979e6eece4f7f3d77f9389e799b9df9ebbbc8713c9c6db9de713cfbcf33c9031ef2713ced9d2713a79bb182d2713cfbcf33cfbc9 0xc4f26f776efcf5af2713ca4aa77d9acfa89cecf21a31e6c748978dfb4e3e938f8e259667f9b998b26b45bf2712cb74f7fff8ebcf7eb3e7ccd998f22f8e9e5bbc79badaf3f7d3bd67deb38d6d82668ccad9cdefee92ef57a3adbefb77eef4e926745bb7b717aa66ee8f5efcfef659ededbb73dc6c4753aba77766c7acd98ea75767673c1da4f41b719f7eba3d7bfadb93abb2f7d78f8666ca7734f7d3e3fd4ed4d84f07ef8fdf2fceb4ed4d84f1793b13653bd3ba0f08b5da9068d1ecdb77bd3dbf7bb3676293d4f7ff53b60ee7ef77deffceb4ec83b9e45a0eb59d83b637cf69ef7b96f73d9dc59a7b7ef7674f7d3e1fd4ed83bdfbddf7c3f164eb4ec83bde59d4ee83b62b3779b96f3bf77b33a7b69eefea76bf7bbef7fe75a773c9d9076c699dbb3d9b3db9d3dd4f7ff53b9fbdff7c3f3ad3b13bde4ed83ba29ec9f7edededee16ee4ec4ed66ef7e674cdde739e7d7776ff20da2e9d6d4ebed33779ac5b83652e9d6f2251a29e6d7b19d8bb9dc9ee9ed36799ded93d83dd848d826a30638948ee762ceb4f7fdf0cc968a7c69f2fea76277c1e2fdf0fbe5f9d69d891a9dd078bc9d6b3ab3507841df16649a8f7ef49efb1d992d14f653dbfd48d83b1fb1df7b7f6760ec7966a0eb8236304f4f5ce98ea7b3fa9d6fdecfbdbf9d8f246c1d71eb926b4335a09ad1731d9d8f6491d177a63f325a29eda7bffa9dcfdeffbe1f91c9))))) (branch 48 (branch 40 (branch 36 (branch 34 (branch 33 0xdef2cd41d90774619ce98fa7b7fa9d8fdedfbdff9dcf24741d91eb926b433544d57ae6df5eb6eedac7ddef3849ad16ebf7b7ef7fe773cb350764759ce9374f6ff53b1fbdbf7bff3b9e59a83b22b3c9d7d86cfad270938acf359b53776ef5e59a7acddbbcedbbb67aede67bf59e499d1776f49bbb66deddbef83db36bdfbbe0775773b9367753e3f7cb3a7ce9f4fea78c1e6fdf2fbe9f9dc836e3c20f3793ca0f18dd4f25a41351a3dfde9f1fbe5992d14cbd3e7fd4f183c9fbe5f7cff3c20f27925a0f18d33efde997fbe39d3e54f9ff53c20f27ef8fdf3fc9683c9e4f183c23465e6de74f8d3e5fd4f17ef97df3fcf2793c20f182d2a6bff3db6b39e79d7ef8fdf2fcf1793c23ace74f8d3e5fd4f17ef97df3fcf2793c20f18db2a482223ae74c4d3e3fd4f07ef8fdf2fcf1792220f0825b8ce89d189affbebffd97cc88ee649666df7acffcfd89e6798cbf6e7face582d122139e0e58c1899f6f8ffedf2bbedf3cf3cbe95f6fafaf9ccf369f4a7dbfa9eafdf6fbeff9e09e89ecf279279c1eb1be6d7c6efba5a2c7cceeee9efcd3514fa53ebfd4f47efafdf6fcf04f24ee4f5793ce0f48d33efd73a7be9f1fea783f7c7ef9fe793c9dd078469951c669ad1437449fd546fc93ef7fe773ca6a14716673a1ba24feaa37e49f7bff3b9e5350a384b6af7b33ec5d2d19d0bd0dff54d3f1bf927ea3794b426a36c17dfd73a1ba24 0xfeaa37e49f7bff3b9e5350a38df06fdfae74494f7ff53b9fbdff7c7f3c1e54707746e491efcf3eb9d3e34f9ff53c9fbe7f7d3f3cde4f083ca36cf4f89e159d3e34f9ff53c9fbe7f7d3f3cde4f083ca36ca4e3ad7ef8fdf3fcf2793c223e27041c107047abc33673f7eb376ecce7397cf9383bdedfbd7fe7aefa7867d76eee9f7f5dbe6dce9d3c85475efb67bd9b3cceff5f33ef86cfaaae777d0c88b3279f619381b73bf69c0edeb3bf7ce1efef3d6495307279b6cbd7bfbfbdddf9d9d39ddea4ce4ba7877edb366dd9b7becd9f7b3b7bef26755bda72c71f4eb6fbdbdbc7d7adbf70d8f6aef5f8fb49aa9d2dcfbdb28a14508fa27eb0233622bffbe9d1a3b78bb239051c1d5162f74d707aecf5b79faf35bd0e7666bc1eca893613a9a7e0f6aa7e4f67f3db454f64d84f87efc9ed5f7e8f67f3a751eca893e5e4d5c81ec9b09d49ef07c45a47373b3bffb1ebbb8c2e0d9accea69f8a7e7fa9b09d49f0fdebfbf3fc9f0f26c21d07bc1d517484ab3185355ccd7f029d9a7affa9d4fdebfbf1f9eef26c41d51f7666b6679ddeb93553a5366b335f214fc53f3fd4f87efcfdfafee9f2f26af807bc1f11593675738e79d326ab73f1b7335f214fcd3f5fd4f74f97efc7dfafcf979357c03e20f783abb7b756f9355ccd7f029eba7e3fa9eefdf8fbf3f9f0f27541ef126ab97ae4d79e4d7f029f818c40a9f9e3f5ebfd8988153f72) (branch 35 0x7cf727c3f7e587102fbf5c7f3f93ef8f97993ab8fae3de0f889ddebcf993ab8ea63f0753edebff93a9c5ebdf77fc377485c5d93310bd19d39b4fcff53e1fbf3f7ebf3e5e43a0cc83e236c5785e733a7369f9fea7c3f7e7efd7e7cbc99907c4599ce9cda7e7fa9f0fdf9fbf5f9f2f26641f11a432a6bff3fc85e8366ab3cc9b3ab90f8b95926abbab7fea40474b03ab84ab335f2018a5e28629cdfea663f737eed7e1e9b2f26af8018a5e0cc8d15b26aa74bbac3618eb99afe007b4b0a737fa998fdcdfbb5f9d3924ba6cbc9abf801f06646f9355ccd7f02961431fd52efc63ee6fe663c87c25e2b3d79b326aa74b99afe052c2863faa5df8c7dcdfce9c9198f26afe007c25e033b4ce74ada587f50f7eb0f8c7e97790c80f88adcac286063e854e6f1daf5fec4fa153d726cf72663f73587e85f76b8fcff27c71b2f321fc75725e0cc89e67eb09202b7f3ccd99ebcd76e1dfa6b3efea3126aa4046d0f43fa64d5745849aa9d2e2c0ddba031b28b0a3fc0c24076ce6d92038948ccd7d040202ad629454ed7f5201331365fbb5f7aff3a724753c9abe010099880c1b31628a4d56e736ddd2523335f20662b58a76a9ebfea753f7afefcfe7c3c9989b307546162d11b126ab721bdb1c46c658e935e58bdc9afe0315a73463f8a9dae3d7ebfd89fc54fcc9d5dc9b2fdda61fe2fbd7c7ebf93e78ea79962f11bc7c73153320d98c10 0xd3731c4a6cce9cda76bfa9b2fddafbd7f9d4f246a6641b318c94c875b76446a2cae63b1fb929ab2e6cf34ed0c7f153d7c7e7d7fb13f8a9fa93e3b93a9fbd6c3fc5f7e78fdff27d71f0f3246f199c7cf11a9b3075462c74736e76b3a7ae9f9fea7c3f7e7efd7e7cbc9b29d507c4129a99a8c5364a458f5ce2fcddd9fa3e3894accf856b14fcd3f7fd4fa7efdfdfcfcfb793e53e20fa8c1f90eab715f9d3f54fdff53e9fbf7f7f3f3ede4f983ea3d7247411d0474619ba4a68cd6b146d4c7ff5239fb1ff7ebf3e5e56b047463253567d6dff26aa4a557acf33cd9ad86d26aa74bbb1ecd762caa4a0aa83423713eb99afa08e49469aba7eb9a9f2fdfa23abefd91cfe74e488e5249f4f26af804724a2ca415507cc60273731f6cd08eb9d3574fd7353e5fbf44757dfb239fc8e4fa792396520aa83e6316ae6ee74fd53f7fd4fa7efdfdfcfcfb793e60fa8343474fd5dc3373f76cd0d1d733e9a7ee9fcfea7dbf7f3efefe7e3cb2907d41f716e77f5ce92b4fdff53e9fbf7f7f3f3ede59483ea033bf9df8e6ee7495a56ff50c7eadfbf7f9f4f2ca40641a159d7a4ae776dddc55b26ab73f76f7a56b33573d91635f61f49afba9fc3eb453fa7d3f9f5b2a7d27e3f7f4fad1f7f8fa7f3e93f5e4fa4fb83f2377f24d549d8ccd7c816114cf5363fd4b07ed8fdd8fcd7792760b08d23740313ed455ff4d7ebccc07b993551b74514dcbc)) (branch 38 (branch 37 0xb69f83423ae6a88a29a67b9aa1e09d7e10375f6786dfc6d275e46d54421e2ccdc116fae74534cf735275fb3c87afb62877f43a583ca1d54413b0231666e595beb9d04514ff5543f29fb3df93af222a1e15116e53fab3a08a29feaa87e53f67bf275e50f0a884fd4d7fe64f480d83d2310892f9c080f18c94d734faa8688299efea4ebf67bed8fe583caa14fc13b1be4be73ce8828a7faaa1f94fd9efc9d794fc2a234209ce8a699efea4ebf67bed8fe583caa209d8b2c7a5af6900a49761fe6bd679d325f3260c67488a50ff5007ea1f94fea87963c00459930633a445287fa803f50fca7f543cb1e0020eb8b3261467488a50ff5007ea1f94fea87963c004619ce9114a1fea00fd43f29fd50f2c780083075678673a445287fa803f50fca7f543cb1e00236444e74a1a29feaa87e53f67bf275e4021511bd0349f89dd4339d015107f54fbf20f94fea87940c27e34ce7405441fd53efc83e53faa1e50309f80fe93ca0f283ca201675a2093553a5b8a70e1bb967b787f61e55093ada533bb3c67c7af66c77faf92752c1df274bcb2b0ccc1d2dd927f759b3ccf32ae85474e39e66cc9aafbfaf9bb26abce9db26abc99319c9aadc96c3cb2add9e6679c39cfbefb312c74bba6bfb75d3f87f7fef87dd3e86727daffcef665f94b331cb32aa2329ae6da5f997ab377ae39b777af50be65ebdf9d3159d6d8951ab33877e1af6b39 0x27d3553d5d862e943052c29a11f44fd1ab5893945166df8523506dc0e461e76ca5faa52407c25d532a87ebb49425ebebd0184bbf9eba92e8e3c93f903d7525d5423516e4f554d0a2a058ce9774bdfebb7f1c7ebdf91ffb544f27ae706a0722eaa6bf8bb3d5ae8bd927dc08eee744f453fd4a4c8289543f23f94fea87953428a3781d452648f9af9513fc93ea89a81f56544f36649f7305d19d29289ffa94990533f27f94fea8790385340e76955d52926ee57bc8e39cf3fc93e81b503eac81bcf9df76cce9426ad3770ddb38dbe8161b62e47493e9eaeca437625751993f9003694d4bdfea5264071faf7e0bfa11e49ff00f5c801a0b0391b493ac31484fb993ff814a6a5eff5293f0071faf7e0bfa11e41607222989f72bda0518c40a89f853ebfd8988151549492a8ee4a4f80299f93b0e205f29e167f2abe543cc8e72a79090a68faf67af0173427567ae991c74c93e9aae64ff8140b44ffd4a4f014cfc9fe53faa1e49ffc042429a3cd649f79f33cc0527d35520e324e4ff8145231f85455c2cf5fec4fc2a2f9292557dc949e02a5f9530fe17cb38c27f241f2ade649f95372bb89ffc05442a630c93e9aaed5d56744f453fd4a4f0150fca7e55faa5e49ffc05342a2109d652940b142b24fa6aa7abb7627e4f5ce4f5dbcccf3e657509474c93e9aa9eae456cc9eb345399aba928d0a9ebba8a83f57f5293407ea542a97e) (branch 39 0x53f2afcf5c92a5e49ff00f5c9252151160a8cd5d8ba27dce8a68abfa949f80a97e55f2cfd56f2a8854c42927d3d5d8ab3c965178c7f151df184f5fec4fe2a6524a4954f107dc949e02a55d3f2a61fe2f9df184fe483e5d3cc9eb2abe24f8f5fc25742a63cd9c6cd4515493e9eaedb367927ff03cceddbcc9aaedc294e54b60ac93e9aa9eaf8541f18c8e8db776dd0fac4b3cf85e4a432d0694664fe4152aad573458a9aa3b54bfd4a4d01f4a9574fcefec27ea94837927fc03d724a955caae1751b649f4d56d2ccd56d1651dff529320ba7e77f613f20de49ffc055c2ea37ce7459477fd574fcefec27e41bcaae1751e673a2ca3bfeaba7e77f613f20de5570ba8df0b32774c20c7c0a98fe329ebfd89f02a67a493ee48e7ec7b0fc0beca71a2fe4a1e24de6575c4ef10704744d7fe703b927d3d5f1840f8da694664ff814c7d329fd4a4c8106926fd94fb3df93af27af8441a47412717649f73a61298ffea527e011cfd8ffb29f926f241c11d18da28f98927d3d5d913771e58420e32c213ff814c78c7f15329c67bd7fb13f8a9a292925a389dee4a4f01a124dfb28c3fc5f67b8d1ff251713af327acb47107c50f1ebf84d091d049c6117a8893d5f171b6ef934b56584a63c63f8a994e33debfd89fc54d1493bdc926fd9461fe2fb3dc68ff928b89d7993d645f883e2878f5fc21748e824e1948f12a6945649f4d577efe49 0xffc05cd4f3770c93e9aa9eae8b8653bc3a0a865a3327f206aea17572d2ae984e6a5268174837ec224abec780d7e7ae488e7927fc03d7242eae50a820e36c93e9aadbb55798534aba5c7f5293202efd71f613f20de49ffc00a8178df24fb9d2ae971fd4a4fc0177eb8fb09f906f21502f0abaac9eaf2aca3d7c03d5c55727ab95c55968ce8b28b79aab1f96a4b57d8401d5f9ebe1106f27af842eaae1591d76e3a5c785924fa7aa7aea27f3d993f9c283742da866634d3081fa129a3f49680ad14c7949b03f42534149b8837eb049680ad1f5580e8e7f3d7c03d72414f27af807ae495901f1a2ae49f4f548a8cc9ff0296145bfd4a4c8246158fc4be5bfab1e4f5f083e12317649f73a585097f5293f0122fc4be5bfab1e43e1231b673a585097f548bf12f96feac790f848c7d6138096691eace190f6ca0a9750a88fac249f78079a0badcf3366b21ed8b093d5c00c6e0ce865a33a4bd2f39a9bd036fd7892d5f1201d5f9ebe1245e4f5f0904b2d03717673a4bd2f3fa8dbf5e7c0ff413cb2d0371b673a4bd2f3fa8dbf5e7c0ff413cb2d0371fce1c327abb25eee74bca03e6a827e0692fc0f8900fe07e7afc0122f27afc019646e1050d11386bcb331489927d3553d5d92fa6efaf3caf34fa81ddf04add9dfc9eb926591b522dd927df12fa51fab2bc3aa0ea8e59646d3e234cf29b893aab6c9aae897e59664f54f5c91ead8))) (branch 44 (branch 42 (branch 41 0x979d3ebc7ccf33b67931a32bc93d94bbc9ed904be43acb6bcef9e76129d04f9493f1393553d5e76dd9686a4042a61051c03118cfaedea82e93553d5dbcd2cada9bb93d7c0116ec9aae40d5693fb9a1f07319eb92e504a6db686d53681e7ca0956c5b9114f5f036c9abb9a1d3cdd206aecf36679bb3a4f5f0b49eacedc2d0f2d1d4b293e955ad0f27d42af45d806d0b351ced89b6879df3cc9eace6da88f2451b6b26cc91b11647aba736d556e69771e7b596557cd0a4988e27d3553a53d5127b4be6b8847d13f4255ebd376aa48bb990b04fe8e6b62f3321e30e756cc80df79dba7646cd7af387358413f3a2f3347eaab2116eb5f39d9bb6246bebf3b71dbaa8a2ee69d8a9eb292af60febbb876e92726cf7db86aa4866e36fafab5e42de3b7ce3ab3d1dc9f9dfebb753566c465452086a4fc5bab2dd77bf526725876fbf7d3dc9f9db874eff5faedf5ebbf9ac98f53a71d9992b64df992b6650dc77d59dbe27267bb37c1932534a5655732534ace48e9ef33253494d0b383b20321570cb2867e9c91851e93e9aa9d29ea892cb354f414706dc32da395ec1191cc9532bd8926248c8c38e27c6127d3d51254b5c9ebb04b65d91851e9aa892cb2c68e4632025a36b2b512c30f39c8c3cb2bd62d646147a6aacb3c8c781a6461e7489d57de461e463f03ba16abb7ce19184d559658d5c8c78029d65315ed69230f231f81230f39c 0x8c3c8c7e009f4d995bacb33e2d24611258d5c8c781a6461e463f02cc8c3cd76e7de46147a24b1ab918f004b609f6991851e8dac6d5c8c7e05948579b38ecc8c2c83c8c7e0616eaf248548c224f310e30893ce991851e9d2892cb3c47fb5a32da2acb6858c7274e86e6c47c8c28f49f449f758c73764611279f791851eac6b991851e93e9aa893cf3862d49b56cae580d657950446127d355e7982447abe7c1391851e93e893efce304ab73cd736a8ef230a3d27d58d7292ef2a7ab73cc458c24facb2b1d5cd646147be6cfbd9ef9b7c4ac62cca85573b5772b1835746dc3e49570c924acddab1d06ae73de4915635dd92ac324daca2b18c7245ab1d12b1a355b127230a3d27d3d5f695dfded9871c8c6409fd47ae86518a51849f4d54e94c38e49fdc74ecc299a826309aa9d2f3cc16391ec6246147a4fa6aa7abc8c7804fe4adc93ef3230f3e593ab73cdd91879f791851e93ef231e025fbba36adcf37679bb230f35c3e4c38926950276261c1d3a0e970c8c24fa6aa249c51c8c6409fd46aea12d1b646127d3553d5127935721bc5a3bc8c26aa7abcdb9355e71c8c26aa74bc9abbb6c8c26abceff36f7c8c274a7abc9ebe267230f33ef23093e9aaf231e013f92bb230f3b6461e71c9049a69a29eba2ec92e8627aecf326a27abe646147a4fa74a7ab565b47231903a751ebab7c8c274a7abefc8c78074e434b39409ddeee) (branch 43 0x9b3ee5b4699184e94f5449e463c03d721230f365550d51595aa947311d5dd9fa88b1879db230f35b727ab7575abbe7b77edcfbc8c28f49f4d54f5449659688e463204fea3d75096adb2309aab63cef91879c786461355e6b230f36e79d11b2309ea892d11c8c7807ae42461e6ca72acc8c28f449641e463c012c85b9e6ea12aec8c26abc8c7e06d3de3083c7b8155d91879db230f28f77c8c3c93ed646147a4fa6aa74a7aa24b2cf24fe40d5c81d3903d721be224613a565958c21a39f312830a3d1b5635cb673746988d3b51350d0c97688f9184f55964c3843473e27646127d64130eb9ef2309875cb39c090908b324a2ca2868f7b31223089271421a39bb2309c51cf7895184e2ae52518627572a1a2b2de96c97c910a1d659944497b25e4b2d32de96cb2cb2312de96c97cb2c977125b25f24426e46396f48867c8854ce72de96c97c910a1d989065965b46989265965b4325ccb57aa4e5851851e93e9aa9d29ea8928659b658547a7aa24a19d12f2309aa9d2a1966dbb6649f4d559b6dddeb64d6aac93e9aa9d2db9c79c9aac500c2d6e723093e9aaddf7966debef24facdb6d0cff274b52da2cfbb3693ed996151e9d29eaa1966dc32794e196151eb36cca3dc66054b0b2c2a3d3a5c2cc54b0a8f4e97de58547acdbdd655fe1df547b87cf7c35f73a5355c32c28c28f49f4f544966dc7540ce396151e93eca4e76cb0a 0x8f49f77f957d4b0b2c2a3d27d3d5c62b5118c293e9eae72c28c28f67dd1d52c2ff8f4d49f4e9714ccb0a30a3d27d355127ceddb23093e9aac9aaf996149f4d56bbe58527d3553d51274b2dc249e71de5851851e9aa9d29eaa19db2309aaa19df26ab3a6585184e94f56ca2e99f8f74654cb0b2c2ff2c2a3d27d3553a53d543312e8f50cdbeacce4a2818547a4fa8664c498a36151e93e9aaa19f7b776edddb8658527df7993556b83a5f1516ab7a9cb9232ab1b3392dbfd7aefffa9915b70b31d871e3e93219413465533347a463ea19a8e6832a999d5773dbd76f5b782abc569911b2c71ddebd488a65e2cf7f727237938e36663b9cf1b2c8c876d9271b169df965e1997b86562b6f7dfbeceeb7b3a49c6cd77d74fbddc579e4c88ee72c6c05014895997c076620361997cf7ebdc420e07b8651c71b2677f3771933086ac7dc5e06e9998f3dd09464463cc9e8ee2d5deed9cf4f7af90b7deee9dfd6e9e6d9c7f8ad3315ff9dbfceddfd59776e3ee3792662bcdbbba71f5273c0d3e74f53a2b4f9eb77cf7ea818ee230ccb8fcf5f3dfacb3283a72baa6185c1336e7a4d68a8ebe7b83b4acfab42fb30769514aefea1901afd5bf577e1701af2cca0f0191d66c4d68a8f3dc1da567d5a17d983b4a8a577f50c80d7eadfabbf0b80d796650780c8eb3ba6bbd2a3eacce95b4aefea1701afd59f577e0f01af2cca190171349a9ebe)) (branch 46 (branch 45 0x72a8e41dd33d7af3de79cecf79e679b33a7cb32d7ffa6b96662cf49ab33e7b54456655bdaba9639c5906cfd6d50b8ed6fcf3dc59a5b86d7d701b02dd98ac52b82e2958231fd44205e02dfab3eb1fc3205a041e41e03602e34cf9ed51159956f6aea58e71641b3f5b567b5bf3cf716696e1b5f5c06c0b7662b14ae0b8a5608c7f51081780b7eacfac7f0c816810790780d80b8f15139d2b295bfd431fab7eaefc35e42e03222b33a568c62054aee2c7d7fb13102ac887721afd5cc38817d63c597f223c20f2c1a4320363bcd7eadfabbf0d790c807ef36eccf5e951de95bf57674b1a597f50d8117eaefacbf0c81179074420363af79afd51f56fe18f20f1d7ad99d3a2a3bd2b7eaece9634b2fea1b022fd5df597e19022f20e88406c779afd51f56fe18f20f1baa3dffb335ef3d6bdab67a5768b1b39d679fac987c2fadb8b7fe43785b835157960d223167cdbeb6aba73a590c7e152db8b7f5fec4fc2ac8b7722afd6cc3f85f5bf171fc8bf0b3cb069118158ebbedce74b2a5b7f5157eb6fadff1679118158eb39d2ca96dfd455fadbeb7fc59e4460563ace74b2a5b7f5157eb6fadff16791181589f5cff218ccf5dfa7a56e9df671595b9f7e96db7a5becb8dfb2f37f605d6ce62ca05a02a05fea847e0bf07fd0cf22a8b236a061091d66c5b61b16fbf3cc59a5bd2f3fa8dbf5e7c0bf40bc8aa2d0371d676ecb6df9d2de97 0x9fd46dfaf3e05fa05e4551681b8d339d2da96ffd459fadfebcfc6de45605a2b3cfae76e1c16db77d2de7ace579c8db3cb069b33d7af33cf5db3df9166bffd6fc8b459ebb598ec20d16a9fbcf5afd6ff5e7e36f22d1a673a5bd2f3fa8dbf5e7c0bf40bc8b40dc75ef3bebf5bfd79f8dbc8b4699ce96f4bcfea36fd79f02fd02f22d0371d673a5b8c62054bce017aff6262055940f7236fd0ac38817d79c02fe503c36f2c1a45a1890cc45bc33d73ce90b4b7fea2cfd6ff5e7e36f2c48168eb652d1be73a42d2dffa8b3f5bfd79f8dbcb1205a3af5c33a7df3a42d2dffa8b3f5bfd79f8dbcb1205a2ca6ab7ce7485a5bff5167eb7faf3f1b796240b46e85d16fd70ce9ce979405fd502fc0be0bfa11e46e103187f9ae99e7aeddf6fd73d7af5eb33d7afae74e99d36667adbd1799d9b3bece1f7cfbcedb3a6cdbdbe015b9ebb7dfa05dbbfd83ec11bf3e8250dd80675cd08a2da0ca0de6a84518fc35115f0e443fa2146bca114328851708c8eb367df705d3803efcd0cd03d04f35443f094257c3108fe84516f28450d0888c4174cfbe740f413fd510fc27e19fa2de50d0888df3b73a07a09fea887e13f0cfd16f28684447f3ef3d03e7cb0694332867d83ffca19eb3b73dc1f4e0139a21a09a0cfea8b7e19f0dfd18f28651108b8d33b76edce81e827faa21f84fc33f45bca1a111165151883edd33b04fb0b43775447740f9e1) (branch 47 0xebb7960d286670fba194335ff4fc1f943461ebb447bae20f3bf6e7413419fd516fc33e1bfa31e51108b8dbbf1099c38676efc430063a88c63b73d7a516dcc05a51506ff5463f0df877e8d79018464759b39d28a837faa31f86fc3bf46bc80c23234ce74a2a0dfea8c7e1bf0efd1af20308c8df39d28a837faa31f86fc3bf46bc80c2323acd7ea2f86fe8c79018c33d6bcf5b7b673a51506ff5463f0df877e8d7901846461008ebbf4e75f7ed436a8a7a0ddbd0708ee40bb07f5d046ce766a8d6077c551cfe8c51ca51e7340e411ca363acef40ba06d9c79e766b03be1e8c7f4628e7940fa88c51b1bf4cd679f86b0f85f0ee07ff28ee46bcb0694644d9ceb3cfc3587c2fa1381dfca37985e5834a3226b3cf5aa07ba42781b36502e741d41ffd51cfc3fe2bfa51e503e423611d18e77e741d41ffd51cfc3fe2bfa51e51b08e8d33b73a0ea0ffea8e7e1ff15fd28f28d8474599db9d07507ff5473f0ff8afe947946c23a319995bf4f81da6760fce85685ffaa59f8bfc63f4bbca394a425a2b3cfae7fdbbd1bdb77a37b4e1df670e1b73d07205d83f3a15a17fea967e2ff18fd1aa5de503e02394a425a3aca05d03b3a0fa15fea947e2bf17fd2cf281ff446a8e84a430f75db8edca0540fe167484a0efea8d7e1df0ffd1cf281fde45f84c308d8eb281503f42ce90941dfd51afc3be1ffa39e50389822fec4c308d8f21f186de 0xdebbfadbb32817642674b0a0cfea8b7e19f0efd1af281ffc6143e11718621102ecb0ce83283bfaa35f877c3ff473ca071b60f51708d8eb658630ca05ca12b9d2c2833faa2df867c3bf46bca070f91850f845c75c339d212961fd43dfac3e19fa2de58603e10313d74e602faa126ce1661dfa7ae1d945bd9844540a00ca05c338faed40bfcfe22e3b73bd98401dfd677b30803be67affd77a05ef2cc222a05eb6e77e9eb676f5c3d74f7eb6ece1e9616866fcfdfc88f67871f9efef67b8dd73281775e59dbb6cc0edc3f0e9d2cc2c2f82b80bef661df9f7df9e9d366ce1b4634d6ce1c38f419b3b70ec35bede9b46f7e3dc736e9d3671e1c7b74e1c70779b7bf7e961687bfdbbf51f186e20d33690efebd11678fc23c92b2ff70f09bbd13a93b3f0a3bd14b2f84d5caa27ca8150aa77b2885392aecae8b14b0a9e65fe69099553f2d55f55511d9773cf7502ad68b955a3e5eaa856f66a154d0ac8a27544514a96197d744ca15490ab85742a165f4fc8bf502a9856c285e5450a78534295c4866d22b48f3a25a2665f5d13a9565f4fc9bf50aa254af2a48533bf0ff866d22ce88e89597d744ca4597d3f25fd42a91e5450a56b36f9b76fc229df691e04b6f352344d44ecbeba28532cbe9f93fea2548a99e54b0a7541d89090918e73a23a2565f5d1329165f4fc97f523ca8a14ae1acf5b7cdb9e5834dbb7d91ce24b44ca4597d3)))) (branch 56 (branch 52 (branch 50 (branch 49 0xf25fd48f2a5543de1281c4f2c1a6b36e542a89e5410a48c72a179506433f32a279526433ef36eda85b7cdbebbedefc3d77e9f1493810e73cd110c7a5447c2565f023432fae89a549ccb8a2597d3f23e12ff2a0e527281513cb06950c295c739d108c7f1511708d97c134ccbeba25951732e28565f4fc8b847fca8b942f2c1a5410a467960d3d90cf4456e88e543ccb8a1597d3f22e12ff2a4e50bcb069513e1102c4f2c1a6b206a81e5834a863cca81e5834a87219f79037960d3a293ccf4a6ce88688997d7446a1597d3f22fc1550bca82144c53673cd108c7e1511708d97c0ad4cbeba25951732e28565f4fc8b847fca8b942f2c1a5410a471ce7443444cbeba2350acbe9f917ea179504289df3cb069af99c3ccf2c1a71f99e5834e843de7af5b48a88d42b2fa7e45fa85e54481f4f5eb6f3a2218f81511f09597c0ad4cbeba26952732e28965f4fc8f84bfca93944f2c1a5430a57c221989e5834e3ef34ba65f4fc8ff513c8cb59e77e1efa6540f2c1a54318e7960d35f3206f38a92ecdaba65ebaf7b0853fd9d11511b2fae89540a8965f4fc8ff19540a89e5430a4597eb63b13daeb3adbce97dee33dcb069194759df6465a21fc77bdc66997d3efffd75ccf2a0677d91d465bba66d5d74beef443f22ce88e89597d744ca18522cbe9f917e328eaa0850bca8a14ad67af36ede9acf386ecf4bab7a73a5f510b2fae8894 0xb2fa7e43f8caa0791d850acbf5b1e8faea7dafb31ded33cd67de465df67adbbb59df6f99e5834db9d3efd6de1b7753fabc5d5d9b57ccbd6ebfb4845e3ae8b8c398f2a045da22a2365f5d128f2a2597d3f5ffe3a8ba3cf2a05430a4597eb5703f0cbe4b4cdabedd7f98ea3cd2fa97ecbeba001e597d3f5ffe3cf23b03eef9ce97d4bf65f5d000f2cbe9fafff1e791d81f697d387a5ff23ce73cc8ebed7dff5ab2fa791d697d3d77e9b57fd7d800f7723c8fb3d7960d36679ce77dabfe479c723afb5fd597d3fdba8ed0ecfc039cf91e67a8bf61f71d47d03ed171767a5f5abfcc79a00a2165f5d110eaa0597d3f5f7e3af23c8fc2859b57d86d5fe1ce47787bb91d479a5f0c7c0a97fc0065f02f432fae88647f99707965f4fd7fc00fe47f879e58348ec2819eb6afb15fe201ef9e75ce47fb91f688463d2a22e11b2f811a197d744b2a2e65c50acbe9f91708ff9517285e58348ea3ea82148d2fa71da01c8fb3cb069ce71f3fc8ebee3bd56a865fdec5167dc639ce97c31e1500708597c22e65f5d114a8399707d65f4fc03843fca8387de58348ec285eb770efb680ac2c78bb36eddbe5834cf2c1a67960d3efa71f5ceddded1176775f0cee9e802da423101a111d6def402cbe9fafbf1d7991f520b2fd6da6197c94f48ad34be969e65c69597d3f457003f91fe697960d23ac8cb8e91522f2cb82f0cbe9fafb801fc8ff0eb) (branch 51 0xcb069697e8a9de32d9e2fb7e63bd3bebccf3232d6665a519ed3767c8cf8de73a4552f997d74016fc8eacbe9fafbf1d79b6d303ed99eb9455bf398cb9d2f863d2a5cf00197c0814cbeba0191791fe65c17f506165f4fd71c5cff231c2ef2c1a5a51d8403f454f5196d5c662fd59196df991967ab4bd6c8445d9e5834f88a0a8eb6d071591972a9e58348433cb0699e5834dca9acfbdbea068cac7796a86989b7d40db7cb069c73d465e5ab2de73eb6fccf50358ef2d396b33cf7cedf79b6068cb6f9b33c8cb6f7e9eb874cb1de5834b4c57cc8cbcdb9e7bcf2c1a6b206b1de5834cf2c1a6cf79e6b8640d19796a8ef3cce9c33cf9acf5ea32b1de5a627960d38fadbd359ebce39e71d9acf5e71cf386b3cb069f32c77960d2d396ef232f2c1a6e4575dfa53ee9b766ddbd386db2fe969b3bf1db65fc6dfa7d7a6db2fccbeceba7cdb65f669f39f5dfd6dea8b47a9f7455e19b571d2e597f23a5f77176803e023fd9044f69a1065f5d08a0211eb2fa7e022efe2e8fc201e45d1847541a906ecf5f3dae13d845d95cf6bea0065f08ba008ecfc113d845dd8873cf747b4203b5f111d847f657c8384f69a0440432fae8047e121083597d3f00fc6211f03ef22f03aa0165fbbcd2e197d3f5cfe30f22ed6799e5834f59b5716ae6d5f5a01dc5da01f8264413da684597d7440838482cbe9f827e80841bc8ba308ea3ea3d4fbf5c4f17 0x3231de6b3599dfbfaef1777efe971be6d5c8c479ed7c9ec26cc807603408cbe136410404fc453d84d9d9073cf7186da7da204068f90a0213fd90148427b4d08a3e197d742083850424165f4fc13f1f84fc20de461b63b08051eeeb9c33d7bd2fbe019014f69a0465f5d080fc20d65f4fc03f1d81f794028f7ebe9f60198ff4fbd6475c3eb9eacbf893d6e8bf4a76b45c639d97d68075e807a04b79104029ed3422cbeba20482cbe9f88fe3ea41e4751f500a0d47a9f42badcdcbeb803bd00fc132209ed3422cbeba2041c24165f4fc13f40420de4751f51ea7dbb395f27b4d0032fae8047d65f4fc03f1f791d500d2fa6dfbf36e7af5e6df7f5cf5de3aff87bcefdf6f6ddc73d2f93df999004f69a0165f5d0220165f4fc07f1d7aa01e47d41b59ebceddb8eb3d79c74be9f7f5f2c1a7bfae7b8ebdedf5bbbafb1009eb9014f69a0465f5d0820d65f4fc13f41bca0147acbf99eb9ebb76e3acf54f7e6736e799e5834e19e5834d6734f67a8074ca7b316d3d92c0136a0fbd4413c7b11db8f7ef47f72cbe693d9a41a8f520da0929efceb84197c86446ef29ef1920dddfe597c96fbb29efccea9eddcf79e711194f7e66dbbb799e5834f994f7e16dc90729ef093e8bf243b7ce023d10729053ef5f33ce7a66d11bbb6521dcb069c76e76f39ddd329efe0ebb7af33cb0699e5834e9f329ec4b39d33cb069c7a653df12b8477e7d)) (branch 54 (branch 53 0x794837653d94e7cce446eeff5faf960d29077ce4479483d76e99e77e9d39cf5bbcf0479483d77e39e7ccf2cbe9b73cf99e7aefcd97d3dfaefb777411f904b2f9865f257500f08500b2fe0732a0e4074f32cbff56fe6ac842022b2cbf94cbfad724500cb21c809ebbe73646277a0375a91fe597fceba806a9fd480edf59e6aca477fe6eee92fe597fdaba2ef3cccf33d6ef38fadbacb2ff28bb3d7ae2959bbf20f7af3e10ff377d9166a1ebb3cd67dd97f4994ef12b2cbfe1201f645fefebca85df8ffbb87fbbb7fc787e452cbfed56ecf38cd8aec8ff965ff0b84b9a93abd590eacb2ff26eaca7791c865fc2a4af5965fe09745ddd7bc8be5071643bccefe7a5eb21dd6dff54942023aefae680ddb89ff375947ae1ab3908089afd3ba12cef917500a41dfd6def90a5916540ca89ebfc85280520cd52b09067d73fb5c4f5b7d6dee8ceb6eefaf4ddd376ded65f216a4b6e9bb76ee7a70e3eb6eed74dd647b51627db0871cda47d7a26b6cbf91d93fbb2fb37e4a13da68a597d7454a8597d3f29fd4aaa1e544a955336d4eaa5b48e6e26b89d4b171477a29f9564ad3da68b197d745aa9855acbe9f957ea654eaa2152f2a554cdd53aaa558dd96aff8ef44df27c9427b4d14b2fae8a94d0a8597d3f27fd4b0a6796ad2a7552f59b49aeda4f76d28bb694ddc9527b4d15b2fae8b154b2fa7e57fa9d542aa7952aa6552aad6acd28 0xbb423a269b7efcdb9e76cf5ebce9f5cf7f7efbdabc452bdff96ad3a135bdfd6db576929e3ae99b49eeda51754d0a78ef453f2ac95a7b4d1632fae8b5530ab597d3f2afd510a979532a765ab4aa9563bcbaab65cd684f8e6df4519294f69a2a65f5d15aa565f4fcabf53aa979542aa7d73eed5a77f5b7bd9d8eb6fd73fb2fe275b7b77a72ac4f799b4a2eda53d712ab7d6da7b31d15dbf7c965bba9ed345acbeba2e54aac597d3f2dfd50ab1e54eaa5b6aa556ab55075b9506cf7c4a197fcc65f2def9294f69a2a65f5d15aa565f4fcabf54bcb56794eb569542aa5abd6bb3b72529ed3454cbeba2b54acbe9f957ea979542aa7687452be7dede4a79543694cf3767af5e53df9ca8e9f7cf9d321cfb57ffc873bfdede9f15f767a29d0a997fb762563d195faa55529ed3458cbeba2d542ab597d3f2cfd56f2a8552aa91e558b2fccbfad3cb069b97f59c94f2a8679bbfc8f3ee3dd5656197fc2d255c79a4b4fbe57fcb0691e6ded9e739f7e7adbfe5957de79ab1a3dfadbd10fe6714b5be97f6f2529ed3454cbeba2b54acbe9f957ea9796551e550aa965fccdfd6def62c79acf4864f7e627bf331f2c5653dfd1cb069b73cc4372c1a76cf5e58bd8edcf2c1a6ed6794f67ac435653d98b69ec97aa5baecbfd3e595ef5faa593c7a94f2cb9cb2f9a4f668796555436e6e4b6d657b3e73bbbeecede6eceddbd7af33cb0699e5834) (branch 55 0xf994f7c4b3d12dd7bb3b1cb2acf2c1a74e736f6f3c4b72cab3a597d3ce9f33b7965f4ddeb6dabad4b5653df9db7b5ffa94f2cb9ca7bc61e550cf6bfcf91e6ee9ef5b97f594f7e1754f6ec94b57adca7bc2543e653d8b375e679f359e7cd653df99d76efe6ecf5ebcf5baa0eaf99d8a74f76763960d2a87ae9cd97d33ebd0a6b29ef431e255cf554b767af5e7bcf38fccefe77f5ef3efcf5b7f2ab32cbe6197c927b24d592e6db15e15b15f2cbf81ccaab9abad2b965ff3b1b2af0b195597f4a557c9ef5b4b2ff9d76597fc24f7ed3579c1c8f3565fd6d257469965ff6997fce6afcef2cebcf33d7c5fcb57d2b6d7bcb2ff4adbd1666abe1eeef2cbfe127bf099d6acef6d9ebe46a34cb2fe832fef357bd8f6cf54f66b78a4357ea317acdb965fffb9e6ea0a3de79ef29ef89733a4b18d33ccf3d2d6b2cbfc119d7967729b6597c5599d79b7a7bd6597c5593df26675e76cf3b6b3ca7be25e6cca7be24d5f12e79e6eca7b1be6ac4d839ebcb2ff91a4b2896ac59b9675e79d32d5f3a9de858df6653d8b373a4b3a4f7bd56e8df623e597c4b197c4e9abde62c72c58acb2fe532feb6cbbd2d5e43159f7dbbf7efd367af71ae6254b2fef4b2ff0465fe25674cb2f8c94e9965f1beb32cbfc1197f8931562ee6aeb79b7c4f5d39b1777aa16ccdbd2cbd33ab1554ad5d6e595552a7bd6d25ac4ca8154ba76ddb7bd53d2cebf484a81 0x67554b3548c6399675fc0a26df5d3ff7bb776e9514357a1a7adddfbed4b7549c5dbacbf6dd3bf4b2f906aca69eb777efdfd7d547b6cb2f92d5766aacc214e099f3295cc7b55f54ae4997d9d6ee9cafd3da680d97d740c82597d3f03fc29413ca57c24ae4a47942b6aae52bf04b97fb52bf12b80f6e4193da684997d742891597d3f12fc7941291794afe1257c242a936eca57e4c95ff8cafd3da680d97d740c82597d3f03fd04f295f187942ad5f88d59c6afe0b37652bfe5b52bffdb2ff7e40d3da681997d742485597d3f06fd0af295f692b9e1e504a4565dd32cbd657e9ed3406cbeba06412cbe9f81fe82791e50ad9e97f295f433d39034f69a0665f5d0921565f4fc1bf42bca57e0482522a573415d66597ab7772abadbbbcb0690a674fb853ed57f8f77214e9cedefcd2bd657f0d4a5725d6cca57e09ed576afee85465569ed3406cbeba06412cbe9f81fe82794afe10f214a156a7499b56ed9974d5e05b42458abf3295f43adabfbb9034f69a0565f5d0321165f4fc17f423c8f28250add94afc5bae57e9ed3406cbeba05412cbe9f81fe82791e508e9d3bf3d255475b7295ca2574a6eb05ff796acc356492b92eb776034f7679f5a050ea412cbe9f837e8250af295cb211663adcb57f9357ff32f96c81a7b4d02b2fae81908b2fa7e0bfa11e504a154afac031a672a24f69a0365f5d02a0965f4fc0ff413c80a8466))) (branch 60 (branch 58 (branch 57 0x945295fead39e40fd7e02dbe504a11bb3ced9e739e76cf33cedcf901680ff427480d32fa7fe02fc1b34277282674f90150adca2ef2d5f8495fdaf00d3dfcdfe740a1d96412cbe9fabff0e794af8482508d2be52b8c97af3c81fafc05b3ca09423b72073cfc16730e7c06b3a7342f077559eaaca099ce4394229ef5bbd652bf66e6ccf365691df6e99ca7d3da695ecbeba030e597d3f57fe1cf2cf28267c4fd67fe7ad9aff957b3ddcc8729ecf609facdbdbe6df8afdfe7a03c82a572dcfa8373dd97390e508a15b55f3eb55522a399e5834dd9dbcdd9ebccf2c1a74cdb6ac85be7af79e43bbbced6afcee7bcdbd23d1d79d33cd9ce6df9f3c57f21cef9eacbe9e7ccf3efa679d33d597d3cf99e597d3774a57ae57d676f60bec1807909dca1142ba65ab29cf79018e6ccf33905e79422cbbdeb3cd80d59f3e05f28a6ecf5e7cb53d6de017fcb2f9865f249ec925725cb3cf0499e51f0cbf81ccb57e124799eeb7295fda41d73759a81ecd4dd965ffabab3cf2cbb2cbe275ccf3a6597fe065ffa93dfd4d590e7bca7be2495f8972cf23d1cb31da647a3965fdeab444f2dd0cf44d8894af90cf35968e67a5a167b7257ae44ff2cbfe127bf692be700a1cf21cb2fe67321ddde53d8df25713601439018e597f875593894235965d4f7ad648a86a6c47ff295fceefcf333cdd9e677f7acb53dff94afd2b7f5ffbca57166e479e6b3 0x3efbec4a7f2cbfa0cbfbc95f7a52bfad2cbfc9baddf29ef7aad90d4e90484afea7aa370ce9b36597a4f53550f2cf28a52bd765aa8050e5a14f7ad64a886a6cccb2f9e6acf330b72d4e936a3cfbf7ef54574b2fef0f3f44f594f7bccc36db6bbe194f7bcd5ef33cdd96aff60e53df8564ac896af9327bd8fd9f8df823e7af5b257c6925a3deddd96a25a8ea95f42ecb51776c9c3b64b7dacb9a26fadbbbebbacbeeb662c6db695f4aed96ca65f216fa971175b292b94bbbd2baacf5eecc761d54074a2281a2ea81c545de5ab3034a57243592ce948cbe9fa97f646811e52b96036d524b57c1069ca953da695ecbeba59072cbe9fabff0e7904445bb234e54a9ed34af65f5d2c83965f4fd5ff873c82222a57f112b9c4aff00d7f45d96aff21a52bf26ca953da695ecbeba59072cbe9fabff6476073ca57c60444565f9975ab39a65ab156ca953da695ecbeba59072cbe9fabff6476073c82222f5db59e67960d3a672a54f69a57b2fae9641cb2fa7eaffc39e4111153d9cb3d40fab3cd99df95227b4d29597d74af04597d3f52fe08f206872d4ed9ca913da694acbeba57822cbe9fa97f047903439df395227b4d29597d74af04597d3f52fe08f206873866b3ff149f52e607dcc8d36730446bb4f796afcca5232fa7ea5ffa823c81b765ab12cca913da694acbeba57822cbe9fa97fea08f206872cbf5679c367bcb57dda948c) (branch 59 0xbe9fa97f04790370e12d212a83681ac975c32d5f04cf2a44f69a52b2fae94e08b2fa7ea5fc11e40d0652aeea49ca953da694ecbeba57832cbe9fa9ff067904439d33952a7b4d29d97d74af06597d3f53fe0cf2088729efa4593ba997fc84ae9b6a3a65fea9840e12be0257e252d5946ad299a8a41ac961c7efa46bfcbbfe359cacfec868f7f701eb2d5d846b2c3596ff9f69101eb2d5d87fe646b2cc874e3b7770a5670a5652bf8495c8738a47d72359665e93d495a0340fa646bf292be57ecb448d7d592bfe4dd095c90d75bf5c8d7f8257f680d03efd9684ae7aec81a95f0aec8d7c500d4afe56125a12ab57e26191af212b9e0352bed255eacbfe4593c21abbd6d5a52b9e66ab5479eaa051959d598625d2b9667d1aa6acf3564995ad53224802c7479016911de5ab2cd48d64b1f2dda65abf79a9e5834e996a79eb3cb069f2cfb2d48d7e772c1a5bb4e196afde1afc2e5bb4a57b6cf5e73ef235e76dd3cb0696ed3a70cf3235f66e5834f7b32d5e10d7ff3231cb769db2d5fccc8c7386799e5834f796a46bfab1f2c1a6ecf2c1a59186bad505b508500b1567963b48694f6599f5b966165f35a653dfbccbf88cbe7a73b329efde65fc465f3d32dca5e9a6b544336a4154a8a40d0fad51cc92c2a91622d8b20b2cb15e9096a177e50c355ee95c97ba5721ddba74fafcf76e96d71fbcdd168d6daddd65fc03d6b099b3ddbb 0x9aab584cf32cfadcb6adbdac26658bfaecfb3852be963d6dcb6b38eeebd7e52addc7e75b04b3eeb099d61333875e3dd0d871fbe7af4d996e7df6ddd3ac2671d94abac2659f9b3775eb099c7bf6e9d3b74fbeb6e996d76e7a53d3b77f9bb879f3efbfcb568d61332c5c9f9d69694f4b74b312c79c7b77eb9cebdf3dfad3d3aa182653d2d52cc4eb0996a902960965d6dd4c10dd0cfc0d42561aa1978f446f491892bd273770f9ffbf7d3770eff2fbb0bfceaebfc131ed7c4bb7be97f875d7fecef75fd0f3bffcf6e52fb77e1bb5b938fb304f3fee653feff50ed7c773c5162a3ae79f149da9407b4d9c7eb7fdcf14fbf4e3e7daa013ace17fdced53a6cf97c5eb2aa07ed366ce1c7fed7fdcf6afe7b8176cb27c4bb1e1a84f67ed67670f7cadc4bb0e3f7f704eb387bd45bb1b3dde7308e7ff264a7759b24b250f782dec5c3e9f6ba8bfb3c017c0e6ce77f5c02c82405b82c679f14ef510b3a608be3c19e681e7c53b412b39a039f0c83948762222dcff0ec052737d2e3e2359177d3ec607ab48bd77d17e8088039be1de69cfdf421ff423b2f8be3e2b9c2449d67aeef84a90e7f8742acd15a348f58f48b4fcae16325cc95a43622b64f290a484b8f8a7642f0aa69f12ec6f84593cbe1af63f2fa74a8a5cf284a4bf7c15fe1d3a5f4f97145345a8aec6f897794073e11622a7ca039f12e7f8764b992a64aa592e64ad152e617c)) (branch 62 (branch 61 0x2667c469212919f97ab3bcaaea5f12e9c2ff0ea2c964b992b97c46b4307d3c31f664f86b4f8bf7866b0e7c5f39c6f877dc34f7cf86bd9b59b375652b19e1951be17c37ec68fe7c31cf75acbe37dc365b4aca5fe79a19abd7bc4c12358092ba1f4e4de6ccac3b863efea710e5f1e0b0eb0f3cae3bc395152bf9fe1d89dab2245baafa5c7c46a8f1f4c3d59f6761a2c23031f9f4cd5f14eb0ff0be2f8f8ae617d71805a77951afa6bd922fbbf54e85c4abe61ad9f3df3f3e73b18158428e57d2e51228a169d8c7a1f12ef2f8459e5410b6eef17eb1e71f12eef08563c404f75e73fc3a11d97d2b89717330c56bd8ff7c3447d3e5f0b81476a395c4abe6c327d3cf86ca3ce3e2fdc60bbf95acf346d8fcbe37dc60d6b2ff3cb0d962bdf8648f85ce8c441610fa787583098f0f6c2afb42c79fe1d1862079633f608808ad302be8f2b38efdfde1a66424b8b9987e41779127bae3cc7d3ddf0b8080b202484958ce0c1b24b250ab87d3dc838f3cb254c953fcf30b24b250ae82097becb16f0b9d1e17afa3d4e1091e720ac953254aa8596c7f877a95e312d8e7d83596c5cc7ba062808848c4e992592856c2c97d357c5f31b24b250ac85842e57bc96af61fe1de170942821f15ca21596c5673fc3bc3164964a1450b55f4d1189651f17ce592a64a9453e592592845428e17d0b05ef2168385bc7608b28a234041030ad84573fc3b20 0x29685dd48970f42d79073f59aa61550a2e7f8776bf64964a1670818e56bb39eec92c942d2080820a079a5f8cc2da107a3eba4bc2f210703dd90264964a1490bf842428204a1ee9269385d410b08087d354842e2084856428a0661925efe9317848c23e15d1f8b42be1630ab84540f4324b97a4e59b8dd66230f782dec5c3e9f6ba8bfb3c017c012339dfd701320b02f41019e7c382f511b3a66c12cf341f3e1c168296734073e0840e523d8890b73e2fd80bce6fa5c7c342c8c3e9f6423da34f7efa2fd01100737c11f9a73f7d08ffd092cbe1de3e1ca7296d19ebb387c2548f3e2fd0ab347e8d23d63d22d3f2b85823a123b11fb27948e848cb8f8705910c2a9d0f86b58df02e04f2f820fb1f97d3a5472e7945685077c2df17e9d2fa7cb8a39a2d47f637c35af280e7c0b808f9f280e7c35a7c5fb25d2e488e411f2e61c6f868491949cfcbd59de557a25f0d6a70be2fd0b0474617d3a2c9f4f0c3ddf04433e1df7862afe7c3bce71be08fee197be7d99f2b0e7c3bcb3a9a61c7c35a36c2f822cb1a439f041e7baca5f023f70cd6b2b097c773431115ef15924f46028ae87d393686f6655fdc30f7f5389c0e6c3ac3cf2b8ef0e547a0479f17ec4ed59122dd57d2e3e1a151e3e987ab1ecec3257c61f984c3eabe1c1587f85f0ef1f0e536fbf6c00042e39f17efa851f12b8d8bdd1ea7db7ccacf803b2680718c7b4798a4f2) (branch 63 0xb6d1de1bd9717d34c0a8e167d8c7a1f0d6bcbe05c0f2a285af778bf5a738f86b5de11ad39673dd79cf8bf424b2fa5712e2e661aacbb1fef821b1f4f97c0fe84059012b89119b0cdf4f3e30440671f0efb8c1f7f240cf34c163f2f811fb8c21032f8ee58c12c97bf0cd210b9d1888ad21f4e075b71eded855f685973e2fd18620b9653f60d6715a61d7d1e5631dfbfbe4cb6ef921261f9092b998c4107de449eeb8f31f4f77c0fe843590d2424aca706103a1570fa7b90d1e79daf8ee61098574106bdf6aa5bc2e7478af21e3d4b1151e7216cf42aa17b0f8bf7aa7f1896c73e56b685cc7ba0e2810848c4bc2215b0b05f4d5f0ef3183c2b21690ae5ef2a857c3e2fde2a44a1450f87294460100fcf8bf78a106851c102be9a5389651f0ef39fdf047d034f904847c101043c002f7950a121571da940e294880820a0220039f17eca9d2f0bb8912e1e82078127ea954c33d007cf8bf769f02858c20e395f473dc0616704342aa19e693e330b5804d1f512821790090cf766cec29217f08a85140443dd2792d0ba821601a1f4d5230b8821201e00e00619d5efe9e17849c24203a3f16811859404c00433d0ceae609e97bd13fb7cf7679a50fd4401d9b3cbdd27df4d40619e5efe9ffc0219e5cb32f6ff08ef49ffa8737ba513e9a80400af7f50fecf4002e779abdfd3ffb3cb8f7da7e6cd5efea1fc01737ce6f74a17d35005efe (branch 64 0xa1fc01727d72f6ffbccf313ef88d392e3f9d8a8676516f4fc77cdef751ebb149af3cc05035ee944fa6a0480af7f517e02b8cef3ffe6197b7f8466f74a27d35015efea2fc0571fe38f7eb9eef7adff7a289f11a725c7f3bc51cfbbff066f7a291ff13052ebcc117ba52be9a81a08bdfd4baff0375822e0073ffe639cf6bde6f74a47d35035efea4fc0d71fe38f6fe776a49db9d8a5de04eca7d2f79d9abdfd500cfe088320eb805d86297753813b737ba543e9a83af7f547e0c83ae453e6f74a8e2a5f006fcfa6b211ce03af7f547153fc84703ae639025ef37ba543e9a83af7f547e0eb8fff93b73dba7d7150f6cea0081206e0a997b025c9fc01c5552f6cea06b92cea04f6af9675004099971171baca7559ddb37592ebd6f76e8070975cb8b38f9f3eff5d59e2ffce0022ebdf6082da3c05f50b17af390c12d02f4f8bf7a88637208f7f741ce224248b2fa6af87798c4916522bde449f17ef051f0e5285d23cf8bf78302cbe9a207c3bce53f3e4491645d4baf791817a45476174409384bf3e2fd914916e454fc845e91f09fe7c5fbb10403cf3dc5948423da014568f8822a101d98922ea2e12d0a087ba598b29387d351652309f847c092f7f59a123f1645d41c25e101024b91677ade6f5c323aaed9d806c047bf01605de195fef107d3fb988880649f4e025c14f5e75c7c17f5f631083cdfaf9424be1af421424fc8e125 0xe4b5855e15d7be754bca465c825e7f7c0ff55effbe9ef57c01bd3e00979552979424e057c2cf0b52d19d0baa731fbe1af3e9e1725a7bd5539854e7382eac97c0839816caafbb2c16500a4df74be52b98bbe0a72fa7e5e2ca0154be557deb48c38aa5ee15ab956f765d797f7fd52f860a9ca7eaf9c98431c6fa6fb82fa1f0efa1924d720a2ad4b777ffdeaad9c45f859eef82219f0ef9f4d785deef823f31caafb37d357d757d2e2597bc8bc2ce5f041f5e66e3e1df7869c357c116cf823328da1bab7b9594b896e7c3bef0bb86683d9ece159947c110d9be0e1ccdf04433e1df20d7d3473c3af77c11f9c3b5bcae27cc8b70bf203907cb2ecd58be9abebaa8e168fefa7f563fab1705917500a4615abde44a120b7203907ddd06b8acd9d9770cd07b3d746b0e05b901c83e5cf73dd06e6ac5c5142ce123cf877d92386883e941f2b67e730e85f975cb4958c2d39f0efbb32e1da0f62b3664f2b55a66106ab1af0f507b1691c3e5dcf7916e40720f959cbaeaac9fff5a22ca0154c24e162d0a42a16e40720f959cbcebccb6ab747cce1d8b7203907cbdeaac6d632ad849f6722fcb095b4ae65c1755f0b585c43dd2e385c83d8b387c3be50428a1f4d645b901c9f955cade5752ade70594029784b42d216502ebdfd70c9694842b1f8248b72039152ace51caa645f85940284855424612702eb9b2de755c5fd416fddc2f7d85f8))))))) (branch 97 (branch 81 (branch 73 (branch 69 (branch 67 (branch 66 0x23ea259147c35e973e2fef4318903e9abe083cc69f5ef240f877de10be08cca234ff3e1df7848845f4d153e08fce15aa67c8ba84546bde491231d89515282147cf877d92194272466162ab9533d95a5e39e7ba114b42a9a1748d7c6123096ecd270a2855c3dd092115043e9aa114fc2a612f0915efe24908fc5d4228a851c25a122b98e5ef55c66f740afa6a845efe0bfbe3102ea1172b2f88e398737c6c9fe3d597bd6e4b98e5c7f8f3de0b89bc16f0bd847ce7deb77ba41a12f8a247b37ba17422fa6a84514a4e12cbdfc2ff4229052308a5cbf3e5ef20bd85d08be083e8248a9f8a3e083eec5f9e7ba59a174568f8c22a12dd9a4e1ee82d230fa6a9084bc2297bf85fe8484b422972ccdfbc17bd05fc4737ba127d3542290848af7f05fd150845c7bc82cedf37fcfee4ddf3fb9eb9bee5fbbeb9d77dfd64233af5c0b7c2ac9d6e5e23775e225378a5c2faef18bb6106b9ef7f34b2f7442975f4d52ea7d502f7f20fd26a5d4fae61db775df829a8c6a41de887e479bdd1225d4fafa6a9753ea8a146bdfc8ff4ba9f5410a25c917e7f230cde317ef21cdee88df4d540a897bf91fe97540a8972ecea31a90e6f7446fa6aa25efe47fa5d502a25c7f69ef23137fbdffff726f21fd40b9b67f7210fee6d9d7875fee423fdcf79d77dcd6f7eb9d7defcb97f0a42a8467d77d2efbeb730e7ae6cb897e7f535a0fbd737efd97f592e 0xa419beff88e6d9b337d20e737f5bfe1392905cbf753fd67c209d492e2ab22ddef795ddb0b1eefec5b7702ebf7ffcd46aa5562f7448fa6aaa556a8d7bf927ea9554aad56aa35cdb8dff72baf5e3addaa479fc8ce76df72125dc3af5fee6d9c3af5fee28aaecb9ef3b6fb97eecedc08fdefeb4bc6b9d683e72fddd7b6ce4aa6eb25dfdfbcaeea7df387e592aae55f7f85cbf0af5edd4b3f730c2ddbfb9af02e9bb77c304247eaf5cbf3fb93fb97e7f731fbcb8848c73eb4fbdd2117eefee5f80bfb9efe66fb92e6bf0c218ff7d3edffdcbb3af5fee7bcebbfebbee4b9670cdfd6e5f971efd73fdf4fbfbfad0cb1feff88e4337c2ac9d7771f7972fddd6abebbb6cd164ebbf37eea454faa97defdfbee6dcf0e3c7ae5c869af5eb725cbf0d53eb8a9e86d71bd94fa97873ccdfbe9154517dcdb9dfef9a5f9f20a95fc8bfebdba8c20fbd73aefbf8c2ea454faa9556de0929f556ce19d6fe927d54ae5f94fbde11eb7f79cff1fba45c73adfd217556b93ef3a9c3fbc2eade1c94fb9c38d6fe90ba9f5cbf2ff80e48baab556b979cdc75af5d97c50101db76ebaa03b6ebdbb71f7c3775dc03594bbaf4189d4ef0dd9c9e5e7baf7ebdb8f6eb5d76c7da9fe15f767ffbcf9ef9e787ff7c6f793f7c5fbc601f0e529815f73e2fde304bc5f4d306f8779c9053e574af15ea40af7960bb60e9845e685fc103cf8bf658095e71053f61483e) (branch 68 0x7c5fbb61978d4838e7bae95e2bd485698620b47d8720a085ecd74af520208487ba3b5e2bf87d355e2be820e08685d2f7f3bfd78af520608585d2e08f3e7313b9bcf75edd4faff7dcff6e6be5ee8fd7abe9aaf55f2f7f3ffd78af55f2e5f49d619d778a6bcdee8f5f4d526af17bf9efe93578b9767514d4f737ba3e7d355eaf7f3efd26af15eae565c7bc8a4efdb7fffdc87b87bebfdc87d870fee7bcebbee3dfae75f7d72e6bbf768fe7d7aefa4df7d6e61cfdf5a4f9fd4d77f6fae75eb7f5926af995f32f8558be739d7adff09c95f2e6bbfb6fedf1809bd81d9824b46a2f852ddef87517bb8307aeffb613fc185d7f61b32052092117ba61df4d48052c90cbdfd81fc8152c904908900b93a8bceac0eac1672407103ce100902bdd303c609f047f3e9aca5b881e712c900bdfd8164b4ff2407100b8bae7f231cebd581cdee9827d352057bfb05f900902b976737ba605f4d4805efec0fe402e3fb5597b71f1b67bcb033870df737ce1d7aff72305fb9183c3870fee6f9fdc9fdcf79c37dcdb3af5b9aefdd9bd854b76b9f62febd7af5cebbfb5cd587db776e1bf9f6c44ebc189cfd78314f738b17bf1632ee752297bfb17f910912916914b93af5626eedcc885ee989e314f820f9f4d6489e70885efec4b25a7f92238885c5ff3f9134c4cb9eac54e1c3bc8866fdd8c5e1db8e319877e3221cb133ae76e1da43b86f90b13df 0x690713ff772309af5eb921dd7afdff72fc61b5e0c6ebfc8c5cc737fb6357d17ff23172fcfee5d9fdc64bbdfccdf73bcb9afc3f8c6a7f56d21ddbfb9b648770fee4f79d77dcf79d786fb92e4b9871c63b5bdedbee5f972fc63f5eb73ccb8f7eb9c3ac877bbfad243b8fbbfe239190c3dff7c2ac9735646eeda64a75edbfebd78649057e90e910fab23af1eb72fceb221d6e4b9ef3af5b844762c9ced5fa93871f21e737ff449c3fe77ae5271e67d7b48752d1eb7248487127dde75bfe36b7275b8f90cc887b178c2fbaff57bafdd77dc203a75bf91ab03ebbfb6ff9f5ceb7f1974afd21d2212458ca3fa8ba4915cc73adfd221d24572ecafd21d9f75152fdef3ad74afd2219c39c237f497e90eb97e5ff01c92459245735657665afe1bb7eedfdafe36ddf7f6bf8d8eeefc38f065e3317b33e6e66b8cdeace5ddb77dc99ebd9ada4df5cce8f408e89ffbecbfd7a73cf9f24e768cf08f79f7cfecff7261275a6649cd03da23415262c989cc9b49c4792757ba670797d352652711e49f826d7bfb35f9388f24ea4c4132b9199bd9a9bd9cdba76e9bd9ed33e3404daf796852fe176d171a3f5d3491a526fb371f0d7a34c50cfda78d4137c51cbe1af76d4f1aacb575a6b0a3cc7255cf1ac2aa7b6ae4a9ea936944fff936946950d34623e1137a0a1d1f6a635455f54a2b576a26f414305176724df14f2e13694d0f745fc6889fd8f)) (branch 71 (branch 70 0x877c52c3e9ac933c4df13bc524953250f384ca4da4ea51c1510ae5efe5ec969fe49be27f8aae57713694105142b97372f9bd9a2663cbde59eeda0a685f0d7a3444fcfda37c35eeda4e79ee51b4d213fa3ed293f051f665143dd34050c3e9a932d92820a4827d7bfb35f93b051c132b9af4c66b5ebd59eef4d07da1cdee9a22757d352752820a15efed0fe4ea4fc140b9967a7cebff4fee28e3de75f9d6e42472f91d4a3e7bf5cebd2f850d32e6bbba68926feb275f7d3adc277b3d2b5e7c4335fa9b4bff66b27551ab18ce193fc21c951aa35cd58fbb66c682343766e68b7ded1be735f7a690a1afb4a50d6650af74d33e9a942944949052af7f68ff28528e0a25cd9a29bda328a2f68ca28ef4d27da5cdee9a67d35289d652414abdfda3fca38289737c68fbd349f69737ba699f4d4a482957bfb4bf9470522e53493af5b9af5f78d2dfb9a6d5a7a94a94cbdfda6fca55c7beda68d3ded468d4f8d558d5eddf529d2a17bfb51f95494eb9be351af37ba6a5f4d4a85efed4fe542e6b9cb533e49febbf6aee6b34fffcefff4dffeced7235baf5ddf3fb9b35d37f4e9d3fb91afd3e7cfee7ae77bface5fd3775ebbbbfd5b09b9b1be587695c73f8c52a5431b1d32fea39be6ebfa8e2ca35f79d7b4a86fc950ce73252b764a55cbccf7699711febd775f31a77a0235dc03b716ca6ff6d9edbbefb756d2eb25dbb6bb36d76ee784b 0x2ebdb7b297e2cfa76e95c768724e46da677ffb7163724a76bdfbc868cfb61ef96bd7fd77f32cd5c2432f74725b25c2fa6a5b24e25c2b85efe73f96c96e970ae1727039baff1e9b3776dec3ae3af67591d567bdeda69deff4e9edb6a6dc47c2fb711baaa2f5672b8e2739c5c24e2f7419c67486a2ce9f0ef8864b35f4d6486e2cf8b992739c2192cd2de116bdfc3192d3fc90dc59f16bc8be2192cd2da116b84b76f9bc32c61f5aae2f2cc3de99dfb699ada1ee8ddf4d516aad2ce16cbdfcdff45a432ab49c85b2e6997f59fd6ef419f2ccdee8ddf4d5570b65efe59febd68b855ae4f61945823fc5f378c3d51f59cb8f7421c675f074f3e9ac90d24e738b6847af7f1064b4ff28be47f2ae11eb9597c5c1cb39be330ff087d9874cea19a8866f7458fa6a8b556bdfc33f47a8b5c7fc4acebd6e59cf5ebacebb37dcd39e9cefd9cefebb38750cbb7f4f7f7d0426f2cbaab8ef46ff61f37ba67556eb7d3555bac8682717bfb0ffaadb2b68219705fbb5c4edd4b2aab5efe59faad72fc2c6473d9bdd1bbe9aad97bf9bfeb65ca379d765cf5c95ba16ccd1bc61f6cfb8bf396739735f7d7b633affd9ac5d5b2e6bdb7eeedb2f9cc0de6fbfe75cd73fc1b6eada5d7c548adecf66da7d5b7bf9e659af74da3e9a96a96c966bdfdb4fcb54b64b35cdb37b69ab6d7f37ba6ddf4d4b34b54b65efedbfe59a5aa5b2e3ecacb8fe23de5b49) (branch 72 0x9d9b6d3a7bdfbfa36fae4b5efefe97236daf5dddffb97c85a2d7b661a496cc7fdff70aea9d3df46be766e2ff7bff96eb823c4147bcdfbee5d971efd73a76dfefb5fd6df2ff88e23fa5cbf67695dd42137f49551ebbfebefacb37deffaefb9873973df5edce5cdb37cb36fb933af6966d9f5b859f3f912401eb9ed81be4074eb215b24a73f8c59a8f630367bd494e7f51cbf3b307630c41510b44074966e99d785fd447ae08f11f19cdf9d76494e7f49cbe4e44eb947ae5fd183c3bdffa0948d7b6b9f7d7ab0cc96abbbdf319d4b6e4bf85af6e9bbb7c6426f6af7fb6bf7bfe673ab6f7592e7fc0c2f8a667b4aeebdb8c7acb6eb9b764b866096d1382eb5e1f6dd5ffb7658ce1c1bcd37f5fb6f74e0df6bbb7fde732a92d92ed2f57ba6adf4d4b74b94aa5efed596cfe5ba5b25d25da5ea552e46aee6df1e1c36592e7f8f6cdc617c76b7e1bdba2dbaf6eeeef2dbafb23aaf6f2ebff06725d7385d2f74ddf1be7c3be7d3592f79c2e97bfb76c969fe4b9e2ef8bae2e52ed2e970b1edf37b757377ef77dec6f35aa6332e556c3dd173e9aab57bf977e5daaf856ae6bf974aa747bf359f7956afb31bfee69aabe121ca989f88cfee42e54c241d0466f30c5ba7c5f306f2ffb92317b7daf32e52ed24a1ee9937d3557a5ea492f7f64ff57a5da9682f52497123cfb322f37f5923a1cbf3fb97d095767f7192e5e46bdb782d52dcf9c 0xc45e6fa1e35d6f08c987af37ba3d7d355e2f7f3dfd0eabd5e2e6d9bfacb7ecdee821f4d50ebdfc23f43ae3ec7f12b37f37b725c7f8f3de4226eb25d86fb97d555667f7342b9bf7ff704797b16677fee25f955def37592ec37dcbb2e5ff79bfef5d6fe77a95d9253ac30c7ea7bef775eb9d7866ffbebd6e5e7ded92f5ddaa1facfaf064f190b1adf31ef5ed869bf385f11cd7bdff033ba47ba374f72e4f3a3783304f412db08fd962e92fd2e3ff4737f2cfdfbbb37d8effaf4d521032bdfd745cbf97297693c8cae45d67e33f8c8f6f6f36e7b6f6fecedfeee3bec8eaccbb4be5ee9c0e382f86bcfa69c2948497dc6073890a2f92fd7bfb80c969fe4bbe2ff8bb4bf5c23fb47026f706eddd647b970c888ccc048fc8184bdd382fa6a90c8180bdfdc1fd7d0602e3ecc9fceb2f5da446872fc6f8bb591f0bf725c9923da6f2c921ce7ae6f9110be4bb48a8ce70c91e91fab323f2047ea7ba3f7d355f2f7f3ffd7cb9a9fdd55c63048ca964b974dd72fc2cfdcbb3ac8ff035fee7ae48ff735ed922634fee7ae5f0a19cd660f7ab13247ba5ffb0119bba648f73735dfba5f73e7298a923dd2f7290972fad22ccb9247ae7ae75ef9c3a6489608e392259c39e99c38c89648948b8cb153ab17777dcc66dbf8f4ed22b8964b148f485648ae25a4b19ff6f6c8eb1e82f224b19922b8b192165c8bfbf24b258b7b17dc9b8bec8eaeffcfe))) (branch 77 (branch 75 (branch 74 0x58ea229737ceac5dd64b88f648aef18b4fc5fbbf914b9af1cfee799fdcc18b232b4fba7f44ebc58d9be4b247b7ff708aef7c328b8735dd971171e66e92ca7f47ee119d8e53f90730cb9a7df0e34fc7ba7ebdf4ceb593ebd6e2cfbccac9d6e4b884675a7e35e80b3aeeb25c42be565a2fedf866321e2eb25df90bb116b98862c2a7bfee4202c5ee43eafdcf337cb176ebfdc45f639735ce1da43c6bc3374964b17e18844a88fc96c81639045ae6bba5ec4cfee6d92c5bc17f422e4962fee4962fee4b98fde5cdfa4b14a88f3efbe4b171cdfb24b258a47bd82a3e2fd9fcb1c8211724966f05b3fa11734c92ca3e3f708f7dfc8147992adbee779735f99bc17592c96291e90aa123f25b2042e41cd416eaae340c925921547c7ee27e248f51f0e11ef79d6af6fb9ef37f927d5b2967d77fd6e6d9d6f787d6e582046c77c337f5b88feef2e6f97b73ccb924fae61927d5b3e76b9be5c820e6364a31cea404fab652ca7e2f174b439b8bcb92e2d9f32b65c7bf5cdf92c523d215ee54c3f8d247b7d071be75bfa8e22a27bfefea392e5ff0134d9252acaf63df1ebbbbf6e1d38e82e75fafd77eeddd3b7b92c96291e90a912fb90bdb6ca5fb1ebb243f6dc7ebbfb75dfe5c227b7cebf5eb21548c4b9a65fde7f59fd673bcbfc19c97ffa71f6639be4b242badc7fe6cdfe613ad234e69cf0bfc231bfc21ff71230fef79cf0bfdab3c7d 0xc9674cea2586523c44abf897153cfb3190956735fe8824bfd4e420bfac964b148965cef3ac9657fa1c4ff3ff34aff539eb92e12415fc6b995fd3858b8e7592c91e9670e6d9d64b247ae3fe14b9247ae3eccdff70b3892592ce3ccdfba4b258a42abc8bf75c2cfa6f962912cb9664964895550e24fbbcdf2592c5bee69970b164964b15c7d9dd928225ef3ec539be4b258a47a938710fda04491e912b8ff849182c5b04a4964895cdb24b2e4e19259708f60a12ceb7ce420bfebd7ebd4ab6eff5aa42c648f9f52a9be42c11f0f961152e92c96291e90a912a29856fe225d2c523d215452e4bf849748f489514b9a66f90bb0452592152254530b045215453de6f88a4b28a76cdfac88b0c24452594530c6fb2392453866fbf8422a5d23d225735f75154493fb8975cd3222c2311739be22a5d986622ff2977dc5a8b171cdf7f092e92c90aa29735e72fef39242e88b7be81c911e90aa29d32fe738b08f75bd4bfb8e6d8044b28a648f7bcdf2fe0454ba4b258a47a44bae76cdf2592c52259b2ada16ad337cbf81148f48964454baaf8c3222aca3397f08454ba4b247a42ae6ab7ba93d5a60a3f9c47a42ae6358d11eaae24452594528a5cbcbae307d49f841c123041414b04a42e63404f258f77249b329f575d67fd7e66ebeed6ba4946e20dfb18d9c3b75eb5876d9d72fe85863d997bbfcf3c33ef67534c2f8f173a9befc70e) (branch 76 0x2ebff16d73d7ecebbc3b4fea403a80dc7aafa02e7fc0f3877efd3b70ddd0c3cedf0fb7d97fa83fe67d80e76a0fb3a60f5a2bb5edb3e737ca6ac2b251d24d9d46230fae5fe30ff0a713b5d2780118a5347af150cdf7f8c3fc2992e64a5c4e574b90254d4151eb8a37f8c3fc29c4dd7438068554bfc2935499af552750759290090294dcbfa1d4214dcbff675095ffb3a872e07d7493116f50ef9b94785f4f6a821310cf554e554f86bd2e7d57ef4afc564faeaf820f3188afa72b27c3bef069f046650d88f3e1df783afae879f047e709d3b3e4094e2fa723a111daa68793309ce7c3be8341131885372767b270e8e79ee150a6695611a3eaf0880aecc26135043c3e9a54a661f5d2a8091184ec074042fa4843f0241e139015012b9b670be9ed46426395eaa8caa5f02cf4b9f557bd2af157bebabe0d7cc61cbe9cabdf031778b27c1cd14341dcf818bbc1b7d743af83a7383c9c9f29a5f4e46c1e3b5450e88c26b9f031745903cc274ef2727b1e0a8e79ee1309d69540f5f5583c04f661109985343e9a5408c3eba5487427202a01d7d2421f81426a02602173151ceaa8cdf4d2a5f5d2a8217d2421f83a12b986755466fa6952fae95410be9210fc1d095caceb730e7af5f8a89d553b2aaee612be9a553eba5584afa4843f08429736e302e7feaaceb731e7af5ceb0775b9afc51ef9c551983afa6950fae9520ebe9210fc21 0x736ce6fa6950fae9520ebe9210fc2172b2e6ffe7df1d77ff37409af99025cf147be75d8a8b95366f556610be9a55beba5783a14be9210fc1d084250e5c8a8b9539cb8fa6955c55be08fe7d74af90ae70257d2421fb21a4210e5cdb3aaa6f5566fa6956fae95e14be9210fc2109439725c9b9537aab3fc21726ed9b37e7daa7d6e7ae75ddbe1284338f340d5fc7bf6edaeb9aefdb8aa62ab3971f5d2af8af7c01bf3eda5948773814beb210fd90d622b9af7c55cdeafbb9c877381cbe9a57f164f823f9f5d01488f381cbe9210fd90d2815c8affdc8b2731ef9cdf4d013eba1a40afa4843f4cae4e6fa680b834f8037e7d7437299e7102be9210fd90d29a5cdb39be9a027d7434815f49087e995c9736efaef9737e73aeedf72fab22ccebfdc00ef79bee673eee7bcef99736cb92e7605be751abf76ee778de23b43c99538be9210fd34a75720d6bd65a46c3743b2e3e9210fd90d29a538b9b65ff1dfe154377df49087e9a5cc73436fa4843f4d2e3e9c33a8dd0ea697d2421fa7172ccd0dbe9210fd34b99ceb73cebbf3b6f1bf5edbee7ae75bfc9334d2e6b59c5fbbbeff9d6b8895c466fae86df6d0ea697d6421fa7171eebaff9af8373af37d743bc1e7c00ff3eda2794ef389c5f59087ec86b532e3d8173fe95675e79b97d69005f0897323bbe67f40bff9ee05f98e603d3775df7271ceb025cc3b6ea77b5cdf73de6efbb9)) (branch 79 (branch 78 0x375fe48e6b4046f83d76fddfdcc33fb9e66efee42772fdddbe5171777f7973de75a02009f3eb725cc6968dfe65ca0cdf3740940a9c5cdb204a05731cb986758129c5cf5ca057102c17d6bf840a9c5cf33775812e6dc6f696e7f4938eb5fc5f97139d3775afe102b9dd23005d789673ac094e2e7bca7172ce72e3fe9742e97401d0630cea5b7ef34f371af8c476c5ab159ac969f9a109a735a2fa698d562fae98e562b382317d2421fab15a245246ae6f973b2d9d4d109593564bf8a98b7d2421facd5a2452e4e4d26ef99726eddbbfb9b67cfee4cdd562b3592702def37ef34a357d2421facd5a2e799cdf4d1a3eba3559afa4843f5a2e4f6699cb932b37269866ecb9de509a9c99c337c8b8562b36566ce80bde752dbf7ee34c381aebcefebcb177d92cb5318ac5f49087eb3568914916b97fcebab25af5ebf3fc2dbf76f91394cdf4d1a70d5f041f3eba62e569ce2cd7d2421fb21a48a5ca349d7b7cfadc64b108f5cdddb8d66cacd9bb2c973cf78699e4d5f4d78c5df7c1afcfae98c9bd8d22b9c5a2fa4843f6434916b946b3af7b9eb9cf35a39d1af79df7efb92e619ce5cf3de5cefeb9bb8d68cad19c33935d33fddc3afec5e3ee4577f2e325cc938b173aff73ccddbf85c8c65d708aed7375cdf37dcf5cbfc930f796469cbfbf4c494dfdb7b17dff22973ccfee4b918bfff737e9649c73fb9e67f7231dfb9ad6da34e3 0x9bbfb9a7ccfee639719270e9d3ef3dfcfadcd32e7ae67fbf771ff346fa6592c96dd684568faefe1dee3ce39d7eee4cb25f85e76eb95a2e4b25f84847d77f0b9ad0117f4e7bf1f9f7db86ef8c8e7bf39733ee4872d3b4efc72e4b9ab23777cb9be5cee878b821fe81a3252e247c29c33b75bfe96825eb9d7b6fdd422b456cca115b3be67bcad19d68459271ceb5a2b6592fbc4f7f5ca5d422b670cc185b33eb9be44ec5a2b6667d7de6568e6a28c08fa64c9748452cdecaced27a36eacbeded9864b4fd9c25b4664b2fa69a07d74d312c93704fafa4843f25925d295735cdded9764b4fd98cdf4d338fae9a025e09b5f49087e4b24fae7d979e590d33ef597c740965c7f9c7d979d7af96434cfbd675eb259736efd7aeef99b37b2faf6decc5cce5cd068d3325def992c93e94abe9a65df5d3544ba4b2fa4843f25d26d27d2952a5735dffeba6ffadf0871c972c929dbe75dccae6fa69977d74cc12cbe9210fc944975cbfa739bae699d595bd97cdf4d330fae99c25125925d7d2421f92892c936b99ceb73395f50b55f734cebd7fb9ef2426972fdd9bec97c4192d2e69befe1656f296cc694b64bfdffed7c979db7ff721fdfbf76ff7be42e527f737ca5bf0bf73df4cb92e4e994b7c736ebfdcbbe67f727de75ed2134b9b6484f3884d2e4b9242790426971f4fae75edd37dfe4cc97da34cdf7faa392e5fdbaf5d9a65676edd) (branch 80 0x7e459167deceb72fe7be5c16edd979d3adcbf3adccdfed9a6758b296ad6e5def2e3fe95fda4b779cfd73ef7dfc464a92d42c928c5bbfa496d04a2e6f9d6fe8399ceb7f71ccd27496cc128b9b6febd7a5f3da75dfbfa7a14261f1959d7aee65f3971f4d331c671f047f3eba68249be70975f49087ec86925927d71fe69599737cb94cbcebdbad651efeb73267198d6e6f9737ce9714d5e74c2773d73ac944967a6555ca59bcbf793315973793b17b2f3afddccb35296f235dfdea384b7bcae925a75dfdeb5826652d57f49051af5ef23aac24e8bca04846fcedecd992d3f60f37d34c7beba65c8282397d2421fad5259735cf66cc969fb079be9a63df5d32e41411cbe9210fd6a92cb933adcd337efdd736dd64bd6ea50b7f69451b4a38d77fbf46c52242337efdd72f8843e9ed63d30653242296698f9bf7efb97f3d33ad2de53977ce99735dfbfbfd73adfd04b6688e77ceb72fed253b763fa65ca74846b2e6bbf3d3345429672ce799bfaeefee6f9bee699725c9ce33dfb9b74ca5b08a3cfee4cb9aefdddbeb9fff8d05ff3bfa684af48452cfae758824db39aae3d7296fc29dbac41fe52dfd13eb94b7919aae1cd562ad87f537e9bac97f26fdba7a2c2c5676144de9ec59c9d6e96d1bb45996f4fa69a37d74d2142944be9210fca35c5176f9d77345ab47a737d34d23eba694a14a35f49087e512522e3ffd565c79c33acb 0x68ccb7a7d34d13eba68ca15f49087e512e6d9cdf4d344fae9a32857d2421f944b8ff067fda94b79dad2da5cd6ff36d38b453af37d34d1beba690a25f49087e51ae5675a5bd6730e696d3ad07011d8eb2e638d1ebd773499cb8fa69a5e34cf823f9f5d34f251f14bce146948be9210fd90d2532e24fa34896f9f25b4b9ad071ab4b8b4d24dc66fa69a77d74d414cbe9210fca75c79c339be9a69df5d350532fa4843f29d71ff99071eb97c741c7f9c7ae75ccb9af6e9df75f1767d9bec94944268c5a5ef3ab4f7efdd516614592ce9a82997d2421f94eb9aeffadcc3b77b3bd2a2f9d66fa69a7e350f820f9f5d353253f38532fa4843f6434950b9841ab5dfa53ca5bfb2fb92a2fcecfd60cf6a79d7734f85f0d09f1b4517cf145f4864b214d44b8fa4843f643494eb8ff34d339be9a6a38d4be00df9f5d35525473853afa4843f6434952b99cb94d44a5b150f5cb9eb929d513a45e192e8b8eef33ae9a8c72c9663ba5bfa19de64b24a2c96f7c46b5fafd77dc964be792c97d23d72e6f9bec97e15d64a1cd32ff30725f17671ffe8849d32e6921a27dfd6f386592f9d5d517e739b65c7d37e5459ad6e672e6b9517ad671f7734cb25f1ccf6ebcdcba48d3fe263f5cbe234e7af5dfee87af5f37eeebbf8847ae6fdf7f112d453b2fe925b414eb9be75bfa0e7bcebfe70ca5b30e28bbd73adfd2064a77bb8a27493902f253cfae)))) (branch 89 (branch 85 (branch 83 (branch 82 0x2e1cd587bf764a75c7f8f28bf0992fc2db877a1f25bdf4efb3bf4ddb3dfd7b51b17d7b0fe25f57c5c61b7bdfe6eedcebef9df5e4747a47a31004a89675bd47e2e6753e5c42adb990213b323d7d34c83eba6497a91ebe9210fd57f9848ae2afb7cae2337d347cfae9905eafa4843f23d71ffe9e71ceb5c466fa68f9f5d320bd5f49087e47ae6d95c466fa68e5f5d1f2e17d2421faf571fe0cffb559d7ad92f39c97192d3adfe6da7ccea72a2f9e2ad55fd6b37d347cfae9905c2bd5f49087eabfd823d7157cf38e54584559be9a397d747cb85f49087ebd5caceb7135cff68fe6b66b2e79873a9f14d0a2f9e2adcdf4d321c649f041f3eba67657bc48f38bd48f5f49087ec869271701bb5a0e35f9955a3119be9a48beba53b20be9210fc1971e71ce6fa6922fae94ec82fa4843f065c7fe6517d6145e94d7f7145e27aa4675baabd8fe23254a2af33adfd07157da7ccaafc464b3cabe9f38f5ca8b108955facc966156b9aa9efeeb9b3e1f7bbfd4aeedbb2e1092ff1e5164929178aaea2ea6356fbeb98bb66fade2eefb2fe228b6743242a9b840a844a4409ec0b394b662fa895e386f90f12e6f94b7ceafa89bffb896ce699d6e6994b7ceafec0b7ff422e5d64b39eb9d786544fee5d99c737ffbffb9a67f73cfae494545f7c64bfb1fe4d3a65fea8e397fced5e3a02e7296f8e2895e3b5cf3296c2c4512bc579fe1fb986545 0x5fb98e7f73d724a33841222966febbbb7b1cf5cbf88bc52d4a2a55d4a5aa578a8ab0cbfa096cd39765574e2f3bd72fe92f14b7b1865fde71cf5caf151521199c244425bd6049f5e9c3296fda55fe34dea54fc502e7feb5ed25356bbbe6cedda424bfc7b6ef57ea57e8e85489538ad1512816f0294b2ab75d9c7ac621cc79ca5955badcdf2965c97165d9ceb41c39d2e514a2d5b2a24a7502d05ceb517e2325b178a614a29474ceb64b209452deb7afbcb2594964b20bc66578f418a940e122a8943ac829b514de9141c212b6e9c2426475522b6190a04a06a21a94541f5e8a5b412045e16d97beceddaffa9f12cf6cd9dad9f0ec472cfba6face9c6ff0eaf7f7d3d76f639b5b2dfd06cff8def8976948f67efcf5c8969dfa5ffb2ad9e97fb8eedd2ffd9b737ddc2a96c26677f461b74e266f8be6de1abe2fd937dbc38dba9d3371a2736f5ebd59b9c4edf14c4dab2beaba9d871fe3cb4bea9b9d8731adafab3729b95bdabf9153ba7114ae54543db65e238d96ff0ec0ce737d2e3e2359357d30df4b67c6b0be9d0e1b3172721dae7b35ce51f0ef34e7efa1f7fa30d65f17c7c57395ce85956587d77ece1f18845522a937cff0ecb12b9d118a45722ac8cd1a5f18a8c82de7f95cf26f6119b231a8ae455f29ba4dcb8f8a7659245522ab09134f897637c22c95cf72f86bd8fcbe9d242cb8d9f7a7f877adb3e15a573a1b310696) (branch 84 0xcc32472315e5c2166995247b167573a1f12ef2bae7c22c2467cae742eb9f12e7f8765a55ce894572e7915648cb985f0999f11a4dcb61f6a094e8d4ae789c94dcb60d9f7a7f87467573d85f4e8d53e96cd3c6b3c6c31f95ce73dfcae738f86819be2fddb64b9d855f3e2f96756d2fe1c7c6d69b7c2f86fd8db35be18e36606642c65f1bee3645b495f2ff3cd1b05ca54af6d97e354b9d042d365bfc3b16dc94892afaafa5c7c46a9b87d31b92af9b34d8d63662e58375f6f266af8a771bdf6df58dfe16cc26eedc05ce82a79fe1d1c15cf79219fc88d054cfad73a230e59f181d96d173a31ade9b314e6cc539b3ef52d9891385e4d384b9d042c167d8d6f0f897797c22cf2b9d0bd86cbef0e0b4e71f12e6cc53a1f169c59cb67de9fe1d1865cf597d254cb8d87db566f6183de4c0a7c4bbbbe116777c4b9fe1d1c35cf163d8df4d8d93e96cd3c713bae739e5b30b3b9a715b30363797c6fb8e31892ff3cb1c54528a82c57b6cb8d9187ddb88b9c8366b7c5dbb71d7297ab66b7f9d7e5cc775ce40be86cd7fb614dd2e741791e4ab86cc539b3ef596b1154b9d08aa6cc20a31a5b08dea2b915662f792263f66f38fa7bbe17017365cc9872d860c52e52721f4b669e33ab9d0ff3cc1be5ca53c112bdb65c62973c544e366d2bd7d39a294541190434391875cf139ddcaf5b34b618b1a8a572a2a0a4830a1f4d5f17cc68a572a2a 0x9482d208c5ef2c6ae741770ff0ef19566e17b0f8ae51f2e7418104673fc3bc67514ae545410b0622fa698666f28f8be7e47c17b942179f17cf186452b9515048c18305e4138bdb65d320b9d0ba831361290d96ff0ec9dad20b78966f96f0627361f4e22a915444417bb08fe7f87766a8a572a2a0ab82f56cd3cae7476708a572a2a0b382e608685a2d97f355b4171042ec6cbcd14ae545410f05fc1130bd866e1ee938b282da0c45750fa6ab9537054c163046411f0b4866d7b6c1b071de9393785f838f8bf7b339c9aa2a37374528a87b6cbc4e9f14ec0ee737d2e3e17764f9f4c61f0be9d1886cc37c723139be083ccfdf462bfd18db2f86b8f8671caeb667afc641f14e8c9366921e5b0fe32ab9d848e88ceae742e65c7c328cb4b8491d0f86098df029d4e3f2fa749192e36613a3e29d3e5c23269a8c6f8609e5f029d1493e5f0c11f14ecb5328aed6524b9871be1772e65b0fb55e3584a6897c3046cc2747c53a32b85f4e8d83e96cd3e364d9a5f0d731e1af1b4f7cfb6d4b1e7c35cb3ab6fc6e29b9c2f81fe31be078c6cc1e905a4be1ff71b52e24b197c6b346c8af5edb2fc6c08cd0d96f8bf62dc94f1357d2e3e1a15374fa637859f3669b1b46cc3d6c3f6f6637d57c382b1bfc2f8778f8729efdb8057f3e2fdf704a4892bf617ba3d71be2db8c0ecb6f8c87d0d986bcd98704d9859d2d9864ce17d34e111905b76)) (branch 87 (branch 86 0x321e1f0d6bcbe05c0f244c365f78c416fce3e1ad3661af4628b7e2da5b30b39f17e8c6d97d257cb8d846e0b4ec7fbe086c7d3e5f03fa183660c95f2d858dabe96cd3c70fbf96cc0e85cd388d980122f2f811fb8e29872f8ee58e2168bdb65f6da97da1b2df17e8e3185cd87dc32da1b30219538e5f4792ce1b30d79b30b3a36999692e3611bf313bcad9ee57f98fa7bbe07f431acc692d25b0c1c52521f4b669e32af8ee60e41530622f6d971aa2ae732c738f849d993905ec3919d253bb962b6696c3165514eb2a20b15f4d5f0ef31a2945414f05bc128bde5952f21f17ef1a85b41130f87294c518104a73e2fde3528a756b137b08c830d7d3438b6ca3e1de728aa2ae5373e0e229454149060c17d0542f6d974c6911061414f0d96f8bf65895ec17312b6e21e0c3e6c3e6e48c18fb08ce7c5fbb3e453ad690b2e2ce0c75b34f3dd14a2a0b6831a09c85ead97f3321a0bb84dec6cbcd14a2a08f82fe0a9822616d0f7416ba82e20c582221f4d573057c16904a41190b28452f6d8360e3e6340b9bc737ea66f78d64bde4d5f0efbc377c1199474b4e7c3bef0ed64be9a3e7c11f9caf67c3e4dab25fe10ba5edb2e8ed6d0d96f877d0ddb0fb0ebae7c3beed886cd3cf7592ff0821d6cbfb10bdd0d979a6d592b9821a1ee8716d0fa6ab485d410f09b5edb06c1cc4725edff7b37ba337d35592f6d8360e6197c46337ba337d35 0x592f6d8360e565f18471b07f8d78672ffbd81ab65e6b45ee8d5f4d568bdb60d8389be7f531ce6f7438fa6a9b5edb06c1c7fca97c611b071fe35d8e4dfc4d6ab45edb06c1cf3bf5acb9fd4972b37dedff7964a6d737e6d985212e639beb25ccfcca6d71b3fd9b3d46c1fcec47219de6bbdeec3745766b45ee8d5f4d56cad17b6c1b071b3ea1861abfc2337ba377d355b2f6d8360e6e6f7dda3a9beffbce60779ef971b07f3bc3e9bef7ab0ed9eb3ddec410dda31387321921d2217ba61df4d4865edb06c1c4df68c3c622f62732217ba625f4d4885edb06c1c7fb43ffe639bf9bdd312fa6a442f6d8360e6b7f302e9fe3932ffbcd838fe776ac9bef79af57fc4c589bf521a0885edb06c1c5ef699bfad7ae6f74c4be9a90d902217b6c1b071fed1595eae79971fff2b2bd5fe70e4b94c3cdfdfafd6f69b57a85ae699bfadedb071b31f68c4b9de6feb7088e4db8e6feb5eae67e653685ae59971b311e6cfa8360f7b8e4dec4f9dad9f206cbe98adb85b35e0c6bdb65c6431be9cc885c8c9776cd2d862cab6610d3e9abe1de636cc418945ef2cabe2fde33af87294d2929cf8bf78d43e9a6a5f0ef392a27c6a4885b310622529d7b6cba6a09c86cb7c5fa33ad87daa22288cd053f3e2fddb58462d9a79ee44244a48c156b65fd8d2a36365e6442d988311f05241530f74c49390fa6a44a4a414f0464110bdb60d838255aacdb33) (branch 88 0x9e6313b3159bdd31afa6a44a462f6d8360e639cdee98a7d352257b6c1b073af78c575db57b6c1b071f10cd98d9bd90f3964b5657ae0cebdb65c697373ed43660688a6a716a9f4d5f041e632a57bcb54f877de358f823329b02a79f0efbc6c9f4d368f823f392ce7c6d08f4944b15edb2e9b22ae1b2df0efa358d87db52734163cf877ddb3a5443669e7b91e92894f04e2d97f674b3d0d97991e949057c1690f74c81570fa6a4a254c16304e411ebdb60d8394c84ebcefb9d73ce5cfe6feb23dabe788feeb5cdfd8cdfe418b213d7a656c6776e0d2e6522f74d2be9a928938948bdb60d839195d59dd5a5eed97f6a235225f84a4ace5c7ba59b37a5f4d649ce2938a8912e709c4a44a78125edb06c1cc167366f25cdee99d7d355224e2f6d8360e64967aedeee4677ae1f76c1cd6d9e6139db675e1d6d839ef2d839b6fcb67aca45b0730f5f1a59dbd351aec6a76bdecd558d6119d9952956bdd31afa6a53a542462f6d8360e4636fa1f5672e3dd350cde97d35929f9c29d7b6c1b0736e3c35c7523f9fc8ce6fedeae6d9c3af5b60e7bced6c1cebb676e3f5b67ad8b519bdbe10a360e46a76d929df7fdcebb72d44ed6cbda52387bdf2a61c8d55f43ea6cbd6523adb0731c6c36948ed6c1ceb2d83854f367ef799bee4b8d9e47bcb65e16c1cc32d9f566c1cdb7f0ebbfd69b29bed9e311e94894ee655c39b73c7ef873973af7c 0xca7ec737ca47bb9d64a45c7c866ffe9e65b3d223deed838a4e7c814ebf91224b8d87f3d48f4a44b16b166d9ea162b858f79923d291f772fcb8f907f236dfc3aecb67c83aebc3aef25b1a5e9a8e9acbfaf46d2756d7aeddb87aedbdb76cd4d9fa9b76ecdc367cd19bed9b96cf9a6cdd169d7b78f2d9fa1d70f7dbd37affc9befdfd65b7632d92f17bcb7cf8bf78dfbe1ca53805ef3e2fde3825b2fa69c27c3bce4c19f1c22d12d92ed2f13017b6cba704b4d05de82f28be86cb7c5fa37ed87dc33039f17eedc46cd3cf72d92ed30d6cbfb8860ec6cbccb44b64bc4bf830a1ee9b72fa1f4d4b44bb4bc4bd83020c382d97b6c1b0735e0dacf76cbfb6ed979bdd378fa6a5b4176bdb60d839db6f39d5edb06c1c992d9edb79e9bccea5daf6d8360e799eb9bdd378fa6a5daf6d8360e367c39b308fbd73d64b44b6537cf9cddbc921a356f9feb18def2dfbe1af78e03e0810a705f0d7bc709f4d386f820f3930a7c70ef982bdb65d3845fc365be1df4701b0fb8860f3e1df76e2b669e7b97a988b65fdbe30b4365e77cc0830e1ee9c12fe1f4d4be83060bd83017b6c1b072fce37bcb7cf820fbc6fdf006914e03e083ef1c17d34e13e00df393067c708c05edb2e9c12fa1b2df047f46fdb0fb866073e08feedc46cd3cf730d6cbfb8860e86cbccbf830a1ee9c02fa1f4d4bd83020c382fd7b6c1b073bcd5edb06c1cf1be9bfb75ec))) (branch 93 (branch 91 (branch 90 0xdfe65f2f74dfbe9a97cbdb60d8391bfcb81573f9be5fbee5f73fe0537f37f5e6e799dae4b9325ea5f35ffcbdb98b7d37f6d5b0c1bfdfd380f89660e0e65f2602f74dfbe9a97e97cbdb60d839d6776ff5700be82febbb65fdc1ccbe77bdd37efa6a5fbacc082f97b6c1b071fe298677ecdfebcdee9c07d352f92fd7b6c1b07237f87b7035dfead83959bf85b3d62fd730cb85f73fa8d860e06dd7e3833ab85d6f70fa7136715b3e81838dafab65fdc7cfdb90d9f62ddc9bf8b95ef998a992bdd38cfa6a60a61261a62264a62af6d8360e759d79bdd384fa6a60af6d8360e02c4b6791d629b770b5efc3af37ba70df4d4c14c25edb06c1c7f8a17bcfe462e14f5c1c3ccc25ee9c37d353097b6c1b072fce6f74e1be9a984bdb60d8385a76d9c39bdd36afa6a5a2f6d8360e3fb559c2e46d70e3d77fab60e470f5d67afae7d78db3d6a7133c2f825b9fd46c1c9d7d767170f5def661bef57b3079cc756c0bf8bfd7b70275f5dbb5fe4985ef170badf32230710bbea982986bdb60d839e77dfa70b39305abdb8ffb9bea6073f914e14edf39e17273725c9d7d4c4ac3c982d7f7b732e14f5d5c5be6275f2fdc2d9f64ee63c39d38b3e4bf7cb60e639d5c63169b073ac71b5eb2fdc7adb0730cb66238d8398e391aefdf6c1cbf2d839d6393af5b60e367ef799bee77971b3c8f79bfe5b072fcb67d59b070b6e9730f5971b3d0bdb7eb 0xacc4e8e2fab95afacfafabe289bfae3c2f8508d9e318097e982fae38464f18d2e360e7f37cbd4c04bf4c16a61c4dfdae189de66f97a980fbb8f90abffa46f8c04bf5c7f235709ffc895a6cf5baed6cf8975bfb5fc2eb25b2fe158cb4dedbbdf9ebee9b8bdc46cd5e76edf571db3f6b772afac6ba32bfb396cdf5fd1cccfc734b64c34c94ca5edb2e9ce6cb7c5fa39e64f361f740b6a3379f17eedd16cd3cf730d3193416cbfb8864d199a1b2f32d932532933e1ee9b732533a1f4d4c94ca4cd830e0b65edb06c1c8dbdee26dc7b7cdee3ed29e36e9c6f796a23957b9ae3e1af78e771cf7c0ff8f820429d08e89992e3e1af78e6f1d2f6e9be07d0cdf068366f81f41f0d79f4d3a85dfe13e083ce3786949a73e3a7261f18dc68f66fa6afaea673f73df4b60d83861a632662f6d974e2167e119b0d96f877d1cd3396c3ee7473cc6e2ef8c3930f9f0efbb6f38e965d46cc107cd981d09b34f269cf6ea49a3d53496c1b02ed6cbfb789bf08d2d8d97974a4c6e3424ce970c64cf83361ee9ce66f49990fa6b263719326971a7c66f3863253c18705dc19abdb60d83859f3e73c6a2716f36e9c6d9f85a388f7a7171efedccbb4c34c65ee9bc7d3530d3192ed7b6c1b0702a3a82d3fc52f53455ebcdee9bc7d352ed7b6c1b072b37dcc78e7aebd39bdd378fa6a5daf6d8360e5f8de66f74e23e9a986bdb60d839b6737ba711f4d4c3) (branch 92 0x5edb06c1ca7127ab67ad9b938dcce5c6c3f9bf8cc36b2e4b861f3fa9adf156edc79dbb394cdf62e6edd1ce7fb46fbf53253313357b6c1b073acece56bd1cd7c212cdee9ce7d353253313357b6c1b0736ce6f74e53e9a992bdb60d839e63953b39b8f37ba7399bd2fa6b266719bce19899abdb60d83853f3f913e73cb9ae4998d7fbef6e539b37def4edc6d9e318cfadc73ace96cf50c6759a3cd839e4c4aeb2d9ea18cb60e3fc53cce9319cdc6cfdeef3a5c6cf2276e371b0fb9d37f1dfc7b7694e98c998d639f7ba087d57f599fdb7494eb9d67498cfbb8ff14333bccf3a4a77ddc7c855ffd3bc737694e98cb861f3e41fc8e9a8d7e74df7ff2c5c49bdc77b6ccd6debb3a1d49a86cf8e4eccdb67ea367fc5fe9d17fc2d66375926bb671e74d8e95ee9983dbba983aa5e46667a4d26a2f74cd9a2be9a9a098c9a2934bdb60d83919bbdc7dbdf6efe9d0dfa4c6ed9c7bfa70747b749b2feeaa6fc2ce5c7ba7599bd2fa6b267f18dc6871a3c6af3867a6326826a41aabdb60d839ac9ae28a3b68e7af5abdb60d839a6737ba71df4d4c65edb06c1c973d73d67af5c2513bb473d38fd3a063519f1ddb2fee8e66326353dd38efa6a67b84d083197b6c1b0735b67e3698e3eae86ae8ebcccf5ee9d07d3534133d7b6c1b072cc7435e6f74e8be9a9a0bdb60d8394e8ceb72ce74e94eb6cfeceb9b9a73f7b39cb8d8475759a2d7f7b7 0xab86cce60d64edbfb7675bdecdfd9d7d6f88b5fcdee9d87d3535535935d7b6c1b071b3c4cbad3b4a2edbd75ff65ceb3adb0734ceb6c1cf78ebedefaf5b60e699d7d70f56c1c4df1691ef2d8392e7af0ebacfadcead9ee696cf18d55cc39fbb67da275b67c50d55c3579fc86c306d76b67ef55b2fdfab67fb78eb4deec3db65d9c6d99a2561371d3b3efd3b45945756cf3db7bb6d9a9b3f537ed6cc6933d3b5fe3defeddcda59768eea6facfaf7f4ef3ff21b5deddfded9e94e0f06b29f963069c365e864f8a463f7f6ea367d1b4785fe11ebc5e2bef25e419515ccd74da4dd4df4e15ee9bd7d353653713753793852f17b6c1b07237b8bb1d5ff59ffc9f14cbddadacdf3fc79b315edef8459bbb7effeeeebe96cd8d9f4edbbf6d9c5e0c3b77e75f7cdb30888d7ee9e2dbbcd9ebde3ebbdecdce79eb3bbbb65b2f6d9b1e4c6f77f6e2f2b662ed9c9b3c71f386ca71af74ed337a5f4d64d7e3878e2e3738e3e3938d9e70d74e14e24dc4e34e44d95edb06c1cd5dad33b3bb99b8bdd3bafa6a6e2f6d8360e4e72e3dd3bacde97d3593739c3717b6c1b0725c2f397113d5c6cdc61f6f9c6ff3ce8e6bab7b8f1bfcf30f5d363bb99b8bdd3c4fa6ab84dc4e15edb06c1cd4e6fce8eee66e2f74f13e9a9b89c2bdb60d838b8efe7ddf66966e9fdefe75f5e6fcb92e1511a1ccead499bbbad8e76de9dd7f825fd654519b199b8bdd3c)) (branch 95 (branch 94 0x4fa6a54266a6e25455f3857b6c1b0735c6a73971ee9ce66f4be9ac99bce19abdb60d83847f5921ea31183218f3923f9c23d7ba6419bd2fa6b247f3847af6d8360e4641c7d8d9f8d6639dd737ba775f4d4dc5edb06c1c8eeebcdee9e266f4be9ac9c3ce1c2bdb60d838ff891e27339ebadcea64517d1adb316c8e4ebacb9adb3fd1b338f9cc5e39bef7d4ad87fcebdae6cd59ecf236638583cb995a9c8bdd35cfa6a56af6d8360e5f943eacdee9ae7d352b57b6c1b071dd9ae2ee37ce6f74de3e9a976bdb60d83856f4ef9d5ae2b6b37ba6b9f4d4ad5edb06c1c8d766f74de337a5f4d64bbe70bb5edb06c1c7d9fcd74d5fc4acdfd77f0b996f26fdef2f5393b0f5dae2763a98b5a65b071b3f52fc90b9272ccb9a0f4f5bf7db07137c5f4599ebd7ab60e4b60e167c9def79eb85b072ff5dbadb317e83debeb3eb9eb7e7abe1424d5b3cef5cb678d961abd746ff0be1fe6fc2f6d839337cd9ebfcedd66cf6192f9735bd90ad7fc2f6e57d7a5b3f42fed6cf4afef52469792ef9b0ed869bef6d97acae8dbd66fb606abb35ed9f2c66f8cb8257460de14fc6f43de2dfebeb2e1c11838c4af3ff4557105725f262af6d8360e46ffa730d7a29a1ff5b2ec4e1be5a6a355d9dfbef265f337d83c37de7ce665a6aee3817ba7959bd2fa6b26f71c1c727386f2702722f6d8360e6bd33d7af4efe6f74f0be9a9bc9c0bdb60d8393d737ba 0x77d9bd2fa6b26f7386f2f6d8360e53bf2d98430e79973d73d7a9bc97dd3b74f5c2e366e357b4cdf7bd5df2ea3aedda6ab8b76f783c399bc9ab902e97ba6ed71907d355c640e04ba5edb06c1cd726ab9bdd376cde97d3592eb9c2e97b6c1b07276becf2ffb95b2617566fdf355db8dedcf32606e72c6ee7570ccbe3553575185599849ab90f26153dd386fa6ab8d1b59be3097b6c1b070c0e7d95872d9fd985c971b0d77fabe729c19f59aae7a7cdfcf6e173a9890ff149355d3671fadcce4dd4ae5c9730ce97235fb387ce9b3cce1e7a980d7fe4c25edccb8337f69ab17f6d9f7fdb3c4c3afdcc34d548570eb6cfa6367cc3beae1f5be6171a70e470ef92bab6d9bfcf5ebee61a6ab7f0b66355e6ff5f5ff2d839ab99a64c35b073ccb60e4e1930d215ead839de7ab60e7ae4c37ae39ebd5b071b310830bb7cdfbdd4f590af534fa5b0735f996c1cd2d9eb6331e24854a286c1c6cd85147be9c2d9f0cd1c89bfd75b9e63a9adc973f92edd6ff3431fb4cdfbfb7f6cf530ebefaef997cd839afcc986b60e11b13b6c986b60e6db2d9eb792be9b364b9666fdf2d19bee463af968eb70c4e6cf987734e1b3e0d8b613eadaeb30d3552d21b07356d5b3fe27acb60e185d1bcea61b2d838d9f8d1c8971b339ef37f69569c4fadb072fca1f51c4b67c99b0737cb963992e6196cc7d9b070cbe6cc5026fadf24d9f266c1cc3255ad9f2) (branch 96 0x66c1c6cfda6cf130fae1c75d7d6fb67fb367cc0afe8d86ae669f5eddbde7aedf5f52feaf700b386cd4d9fa9eb8ea398ec967db74e3ee6cf6d7c533d66946bc39e7eb6cfc032f9b32c4aa61a6aa42a603eb8e61a70b19a32ebe4bfe7f1a3a7a44b9fdc71c6c1cface6fbd98106ac36650b34954c34d54854cb6a65418b12d99e255355215bfccb857f6f935521558b57b72fc96692a9aa90ad5c7d9e64b34d57ddc7fe68e31669aaf2e4ac5524699bef6606c6cce16690a9a4f2fe33858f5997f79b3c42cd215ab859f3ffe7bcbfc19b3cc2cd21571f18697ffa6cf20b34857971f6784a6653ff355fe61de6fbdb678859a4aae1abca4e7fe6ad9c6ff08c7de4b35ff72ccdf7b6cce16692ad4ba870c4e7d9d9297b524aae3ff37bcf2d9e216692ab9357149cffcc61be66fbdb6670b34954c34d56ae5f943eaf772b2e4ef9e5b3c430d355ab8ff8462c3ecabfee7792cd255355215713bd020b34855c7d8f9cc07bd7d5ffcb5e6f9c929d5bba537c60bef56cf71b3304af36785892f7eba4d5eefa7aefebaf5cf5d7ea65676967d5ebaefdff3eea4ed7ef8f1e7b6ff7ded9e8367a1f25efaf5dfdb67abff93e735dfdad9e2167ccbf109daa619b87d169c229d38e73971f4d05b37adf5d507a514be96c1b0730d670b8d861f02e70615b34e7242738422fa698566f5bebaa0f4908be96c1b071ffdb1ce6fa698566f5bebaa0f 0x4908be96c1b071fead385b072ff5ed859bda8eb541e929d7d2d8360e3ffb4b928a4845b071fe15a05f99bd85cc845f4d30afaea422fa5b06c1c7f731ce6fa69857d752117d2d8360e4b9e6b385cc6ff04d18597f8c74d4777d39be9a6c99bd6faea83d253a58afa5b06c1c9729a8d33d6f908b98b6537dcf1bb9be8a5c2c7bbcdf70baebe9d8eb2e5fdfa74f92bf24d98ef792bf53662f18b656d64ba3f1597f856f73ae7a65c6c1fd06cfa861b6b45d6cfd6b6b66dae596c1cd3efebdf7d3b0b7c85a00bd5d4548ed79d17c43d3fc29ff79b3f5a77b60e3fc298d1e05d66fbfc2b4b98db0d247c3fa169985ae9092c6aefa672876358fb9be9a43b37adf5d507a477ca632fa5b06c1c7f855647d73ccb8ffbd591f7372ccb8fe85a8721929e4b19454d67d538cdd962b98e7d538cdd8fae792beaccb8d9f0e6c1a6ad4e26d6ce00d1e2b37ceabe75b3dcbc2db3f93238d9f2c452fa5972a3aa6d7d2d8360e752221b241e76cdea8d795f03afa5972a3abe96c1b073f941e6a6cf4a8cdc9d60efbffaeae367c2ba54639d57c3b595f3e965ca8eafa5b06c1cc317d90b7d2cb95452fa5b06c1c098a554b81137aa718ed63098c73672aa7d2cb9541e9095f4b60d839b7795b159737ceb6cc511b0701fb7ced701fbb556f9ead9ee367f262bea8eafa5b06c1cea44c364a6676cd5f4b60d83959d6e4f5ab9e75ac635ef9caf9f4))))) (branch 113 (branch 105 (branch 101 (branch 99 (branch 98 0xb2e54757d2d8360e6d9caf9f4b2e54757d2d8360e7f283cd2760361b3e5c17dd2bbccdfcaf9f4b2e54757d2d8360e639caf9f4b2e54757d2d8360e3e390fe952fa75e3733973f91d507a8779f0a49353e6b3adc7fd2df3adc0ded69d8dd7d9cb67b97c25c02db3ed528ae70b589095b071b3ff25b3ff30fbb9885e7216b9ae5b073de42d711f59109c3ddc0bc87bcb97fae7d65b3e480eb98aa25cf32d9f52701fb6ffceea8acebdb7c2d09475735ced0b5c972477a7584ae367fe3fe9639d6e41a47ae61aca29735cb959bfb475735f99dae3fb932e40bbfaf6d973ad675b8ffd12e5a3659ad9ceade00325d2874c97f1af1de389b87d391c7c35ef0c9f040851abe1af786efae8e1f041e72b79f379c2de16cbe96cd346eb186cd2f877ccbe254d87cc96dcf877dd9c366b66f5f674b75b34b37a727179f2f61690b187d2cb954dc2da172add7d2d8360e3cf8393af5e4c9f4b2e5562be96c1b0731cebc993e965caac57d2d8360e4b9d994ebdcd6ab45f4b60d839bfca6f9ffaa5ca359d77d62b9bf36cc218f257ea6cfb7367c81ff334a6e1e7ce39aa0f4be96c1b0725cd2b1879eeffed2e763959bee79d2b484dd57c95f4d9f32d0731c97f1d19746b93758afa5972ab456cbe96c1b070948dffceb41f857e5cc994dfeee435dfbdb0721bef6c1cf796c1cdf592fe3ab67c9962b90e1b3e78e2c79fd46c2fe16cf8f6f6 0xc9c7d675e4c9f4b2e5562be96c1b071b3e3d21158aa675a0fc8eb85b0711f5bf39d6e7bcb98e7ae171335d608042e67210b8d98115bb54e99f597f18f01a00eaa657d2d8360e337dd671d5f4b60d838ffb9866afa5b06c1c79df3afad5f4b60d8397e6afa5b06c1c7ff8fe5079a7fe09c2e4e1ebbea83d2fa5cd3d7cefa1acff4cf3ffb3fc1aff9dffbf57cefdfe7abe1075f7eebfe93261e4033d06b373e65299507b933cf8837435e6753a5cd64e9f4b2e5572be96c1b0735855562adcc20b15f21514a699cf3cdc9c3e7373a9890f89d672e699c3e415f357d3541e97d2e3ca67b4536725fc5fc3afbeb70d68d73d7ab37e4360e60ab966f0811b0731cf566fd86c1c0ae2068ab8ded9f8dfcebc65dd6ff792fe3cb60e5f96cc7d9b0737b67e96fd7859be6c9c5573bc216c1cf39ceb085c5a463f796c1cc69be0aece7ab99cf56cf9226573a55ef96c1cf32e632ee2fefef0d64159c3ebefa7ab6789eb9defa5cf5cef66f381082b35f5e9eba5c6c1cd0ebf92fe37ad32010ad141eaeb5dfe7cbe2f0f6ff062ba169ddd0f5d6afff8ffa4f3e6536ad1f7abe94cf38fe94b9de536d507a5f4b8fe974113af7a6d725cbfd5b3f9b7e100e6cfe6d7adb331d74e105adbbdb3ef9d74f7b468955d006c50cdf3022f3edaff1edf960a57bce2f57d2cb9541e92057d2d8360e78c14dfcb0b2e3e965caa0f4908be96c1b0734951) (branch 100 0x19cdf7134bcf996cf92636c1c8c2b8d9e9565cd69d8b187ce76e9e988bf8c87e735cf5ead8398e5b0737ceb6c1cd72d8389acd6966fd66cffcf79d3e5cbf2e6d66fe309aece311b71626fedf3fb9ab152d838d98551a6320d838d98bc269f195ce74eb734cb60e367c7a5c0ed1aefeb4ec58af9d329acc6b2bf43fd208667d7cb8e26b934bcf9acb67e5a6b114d7bdcd729d87094ed32e3fd584744e6e6fd69d87c4a2c597f37db33c9ac96d0e507abad74a6bff1fe0d195bed9e45fdae0776f973ccb678c9afdadbd5cbf3b5cdf2d9e738fff8ffa4f3de401aa0f4be97163a1fd2b4c8c35b39d2c6136e239d67565b7ded43f20e356a72d614e950be965ca92a956be96c1b071ff32fcef35eb2cb3e965ca92abe96c1b071fbd72f8e838ff38a65a535e55f4d7e820f4b97f34d7c01b0f5ceddbac9576ca6724e69ded98cc4eacb12b1965a76b8fa5972a83d24aafa5b06c1ce996de635364ff283f4afef33e379a10d92d93d6b283f135b99e16cc48a5cae2d45675a6b30d9e26fc3dd37ce75cf7cb86155fcf7e99d69ac451c47c676675a6b1146cf41b07134ed5346729af2b7e9730b2fe015f0d8742159d7afbb93adcb33adb0736cb8d83fee147bbbd675b67e039665b3f31b0733971b06cf5b79a30d93d13cb956c9c1a4aca6b14adeff0a734cb92e6de9a9aceb71b3e35d65b0734cb81558aae76f3dd3392c253b541 0xe97d2e75fe75a3d41eadf2e59971fead859bf3bbce1abe973f8217c85d899fa420eab1ac734cb94d74b9bcd484d7ac4aca9a533eb6194cfe7146d507a5f4b9b4a8aa2794cfed38fe958cb6fc5a4f5eb28a34b65e3d38d9ba6cd3a347b75dfd7d6d6a4d55b39d1f80b4014dbd287cce9bd58fc838d4030e5af0b47d7d2cb952b97d2d8360e6f9be83f132ac7d2cb950b5f4b60d838fff4cbcff3ad07e92c7e11a4cd87ffa79a564a0fc4df9b99e3f5e73adcdb2e485b541e97d2e3fe6798ac9c803e965caa0f48fafa5b06c1c65fc6d26e47c025079edf2e46bf56ca6f6d0a687d259c1631969df4b2e5507a4a65f4b60d8397fcceb37e35e5a737e1f4b2e54a65f4b60d839be4df8cb4efa5972a532fa5b06c1c7f843ccb2fed38fcb1f2abe66fa6bca58e298e15ddbe6fa6b1b671979d270c59971b058f89969e6f9ab099cc6bbf65b3e01eed9a7d72e799be99f3135ef2c7d26c1c4d6c6c966f31e77ca6714a58fd23aac7d26c1c6cf9869f76cc67b46be5cfe563fe457726bf09b274f99bed8392d838d932e632d216392fb5f33cb667963929b2f88d20eabd7ce97f833ce3deff064d6ec7e749911e66fb67918d35e839be3657db3d0bfd535f90e32f29ad8019e9be6ad392d9e32c7d6725ca6d3d7bece9bed98a959c3fe7fa6b47b94dc99cb7aefe6d9e33662a56b6a42ad9ceaca02508401ed5359f5a6b30d9e215192)) (branch 103 (branch 102 0xb2f88d3929ac451cc73b53588a39b535ff9e5b02a1aceb41f909ac451cf257c56cae2135cfff4547ac9afc26c1e705569aa672db5b066e7ceb6cc49bd7b75a67c69d7d6fbfe15a08602d9c3a82a4325339534eb2a3f9133fc89af10b47d7dca8973aceb2d173ccb92e26b180d3329ac529c6cc4719bf73198f0d92d936af8af5b39d63403ab443929d08415e90f29af9c2652a1d79be9ed519b8ff993dfceb078725cbfd75eddf35d6d9fccd9989d7e5b2f7e94ed150faf9b55024bab94450a4ae58ce8a9a55e14cf20fdf6cfd2c7be7bcb36e3efadb3d16cfa07958f63efad07c99ccdb4ecb673cb2f23b3b70b37924d649b3e7c83d9d7fc3bfcca0dcf3efadb34951254667bfe9accf36d632544edd6fa5b066fb1d9aa0f93399c3ddb04d70ee5932b678fad3b0d9a4a8c926a33c7adf4b6692a372c69d9b2d9efa65c3b75df41fbfad490d9a7dfce16cfbe36610f5fb6d97eb0accb3799df9e1c7dfccf9efb7d61599b3adf48efed367a683d567cd534fa2aee57c595eb37bb2d9e96ff387fded9f0edfd70e73e12ff67af7527367deb3c92e16cfbd7f87a3357c025eff66009f0ccd5fde5fe1dac13d4b7ac13c8effeb04c23ccdf72ca44a7430592b287b6cb04becd44a84a812dfe1df39874b2e595826176027c2bd62542551865c7658712a12a04fbd367dea5b31227010a69c86ec6f89702629c09f7a6cfbd3fc3a35 0xb2e595d97d20838d87daf29bbcae69f12e04c53813ef4ff0e874b2e595e37d36360fa5b348269e69b66cc0d8de5f1bee3765acbfcf2c89225057af6d960974d82ca9654afd809f7a6cfbd46db0820e361f6f15fb0afe04fbd367de9fe1d1be2ebbce0ddbe96cd3c701fe79838224894174bdb65c6ec4b84af1abd7d3989225042c3918612e12b2ffbbabd6cd2d862e02c95942e61f4d5f17cc6b2565057417ebd825d1d2ca9654b8804b7f877872b2565053c17b0fa4134fe60650134be2f9e449592b2812829a0bb85c2f6d96097f3912a12a3036025bfc3bb69d64aca0b583016cd209a7b892b2565025043415f042c14cb65825e58612564aca04a16905d42e61710f608020d838ee8b39b4cefef04c37ebfe736cbb4d5ff93cbfe07f8d64ad17b04ba3904b7c5fbc3a7d209a7904c0e81e564b6620cb4572bdb65825fce812df17eed876cd209a7bb6620c432d960979ac96cc41968ae21730f608020d8380998dcce71bd825d1abe1af7872fa4134f2098003af2b85edb2c12fe72096f877dd9d366904d3dd72b65825e6b485c43d82008360e0278146b3982008399c826250e4ad1041b0724106c3c35904bf77c8367b5b9c82634809af03a59767efeed9f7e5c766b8572bd82008360e0278189d4825e1dd87cc865ec10041b072b209784131ba735e7209785b2dcd7be5b073de412f0b9187dfeb04bc5a7cdec135b) (branch 104 0x9fc825e16cf30a64109c2e027b11a7c2d9e8020e10dcfea76c3cdbc36f0bdffbc131a404fd8c2b2e5c479cf3ead9f8408360e433bf81cbe1a20279187cb662b99bd82008360e02790b4e7f229a89f2d979827f30200839af7cf9c6083809848196be5cc3209fa4e7db09de09e602594e820d846d9c2c6236409e814eb60e14fcfea56413fc0ae41097fc4f5cdfb79827980836131a8c2084e104f40102bf9fd0cb5f36db2ed90cfdb06cfe0c609f642bfbfc6f92725b2c8677e36c1c6cf226fdbc3e5cf5cdb21904f3269b09de09fb409e02d12192b9f5827ee380839bf36cf864b96dfea457702790d9e43f919cdf04fd85ca09e639d6413fb972b96e413e0cb95c04f41fd0874b44864af4106c1c8d8365ad12192b9041b0b0d66f6ec13d004fa55bee0976b78ffc9d37d7eff72f79ff0376fb1b67c88bb71bfeb5beb8db3e405df792e904c418bb4bd5edb2c12fedf025be2fddb80d9a4134f72e904c418bb4bf5b2c12f32e92ed2f61ec10041b070b6a12e7ce68dbceeddf8df77f25d25eaf6d96097f6f9f0d7bb701b348269ee5fad96097997497b0f608020d8397e7cbdb65825fdbb7c107ddb7cd9a4134f72f56cb04bccba87b040106c1cedbb904c58b7dbeaff0c041b0729be9ded9798200839aefcb997025cfe412cbd4106c0bde7fc0ac97e820ffa92083614df4dfee0838d988647001312873f9bed9e417497a 0x820d83e78bde04c431fe4125fa084974820d878ddc825dadf3e288d978b81ef9e8e0dfded9af32fd3017b040106c1c04f02dce2e036597f0d9fb19bd82008360e3fc53170274b65e6f608020d83809e4470412f2e16304d6e4982820e76e14dfb60978f4825e8e25fde098560d9fb19db041b072dc7174825e6f608020d838d9e45b8e35fd2097a74df6cfd8cdec10041b071fe285d73f914e3cfadb2f304010735827c92391e73041ccb932e7dca9be0966320836137edb86373fa959321041ff13d737ed827a8083611c7bf6cc9e7f429c99c76df14404f00c17330e010041cb73a41317e04f28c1410701318ab71c4bf8cc174b8ff1404f21b3c88e502798e7dcb904b6cf00ba4c14c84106c34d75827c337d413e3c6477992e9041cdf20838f9004fde04f21fc8acb67ec17e992821d65b3fb8bf71bee7f33d737edb67805d260a08361209f945d3260a657779bed9e417482136e6fbe41fc4c1bb8e05ee13df9dfab95e7f7c5837733af96cfcacfaf5f3a39b7c12ffff7738bb85a68f37f4742f8262740989d796cf917bffcf732d3313356cb04bccc14c94cb4cf5ec10041b072385bb94afa7f8f1931e181929930f6d960971cc043b7378e702606886cc0d10d9a4134f793378106c0cc5b2c12f3957f3865c3d82008360e2d39f39d984efcf7730bd86cbcf78219b67e1020d83809e02b22d98b4ff14fe6d827a8083))) (branch 109 (branch 107 (branch 106 0x612d839590426f88e49b0c96c6fb7f5eb36e7f9efbff7238dafaf9f7f2d83937c4725f73677dfe7782780d9e02bd041b08e76bead9e52bd6c1cb5d08e8b6794d838ff1404f2275993c09fb008472b774a5b0904f015eab16c3c74e6fbdd9c2099adfaf4cd9ddd4bfaeff4eabfc201356fc1d6ffdbaf7bb1d5b3d2f7b6fb9b3d2c5da2ee3dec6f04bbdf077baad3b3b7eff77effb977d99a69a89b29babd82008360e4752d756fefeb7f7b661ca026cb37c13c2bdda11d4f8946726a71b3ce1a89b2bd82008360e6aea827f005c02671b3398ab277ebb5dab3872ef3fd4b33653757b040106c1cbf39bd82008360e026c6cfd46cf12b3d6de15a6a732ed4ffd77e16cb7013c064625b073de70b809e4524a758263d97f7fac12f3dee5b8ef6304bc6e59971b3c8b337c12f37013e2825c63c7ae6f9b3cfe44825b9fcfbf3bfdf0896a645042391ac1303134b6794e02791a65b3ca041cbf1da6cf973858c323cfe476929bef7d4d887b04cd5ed9165009fa9d5fe1009ab7911136b12ffc98ec8262a1cbe27c09847983677c13ecda4d687bff4e76baeff647dc0861ceff57ff204169cffd05dc1a5b33beff78b5bcd1d9bed9e9020d8393d3c16f97b04f0afdaf08278409fdd37fad5b0bde2b7d5fecd7bc623a9f128f5ce66fa70af608020d839abc009fc164c4812e7f8e538b39b99cb9f7967a98882062769abe29009b8d2e 0xd1c59f1e6f1e77f9e5ef417906ff15d472c1cd473d15d199ca9cb0f608020d8397e37be3cd6ed95d59bd82008360e3ec04fc6cbcf1e82edb76caed0e5f8de1c295db885f09b073d7267d7ae3a1e413e185741ccc827cb8a786cc7e01338d99c7ce53513ebf5827cebc9970d979f504fce040107013c0b661d3fc52389a5cce7ab9ebeb1cc04fde71f17ab33a7ce3041c04f8a097367ec181197064885cc336c13f09cfb133d413c004b29d041b02522d9a14ff14cb2b2e69904f28a75b072f9b3409fb053414fcfe44827ec180821ead3cdbcedbe289d73904f00106c23837d7146ff79d37db2c13ca9c3209e50204473f899398c4dfff07467aefd7d3b5bdb3160c3ddb309b0d259170783fbfd7c9bd0696cc5dfd6098f61a1ddc12db3e606ff49b3cc8cb8e4746ffe6937bb5e5b2f0f55a6efe4d796cfdebe23a9b0735827f0638ec1a4b60e36621009e468f14ffafaf4f3df645b67375b21a1b072fc9cba191486a6c1cf32c8ad838096d9eb479b5dbb2e7f25926fa43687f9a1cbd830f37b665356ad3ab28b2829a9590d839d16ceb645d3bdb073797711a704c419b073d73bfed9cdfea6c26fa09e65f8de1b2b60e5b5cc6f904f59c99be23926c1b3393d1d4e10b7cfb82790b95c9f5cb228278147536ef82625dbdf0d08b1c902650ba4d2591570c827e01a5208380839ac13f82c9bb025cff1cef36dc9731cdbeee36) (branch 108 0x62112e4e7eb041c5c7699b6099c6455c36df144ee0838fb1b3d604f5b304f86367c32364c8a0839eb93593793135020ff1e2c7bbc821666fdb04ce174ae1041c2bbb0cbfbce36623cd9eb027ad866f99290cb91af7013e60099c6cce3e723641682780e7dc5904ca36651689749a4b22ae5041b08e502678ba591572b60e2e7b4c8267191572820e3ec04f5a3ae09e22d172413c0042591410904ce36671689749a4820d8398641338d99c5a25d2c8ab95b070c8e04f5bcc82671b338b44d24106c1ce9c98ecb22b60e3bbcbb8acb9a637809e21a4b86b449a4bec04fc604ce3e72b209f805b2169628213209fa85b258b209fa816962bf81eaac9bef6b8834a0132824ad12e93496455c2083611b204cf092692c8ab8410313b4cc9c4974b22ae1041f6367a11b79bef65d2b86410904ce09269208361866fbd82670495a2692c8ab85b0eb2692c8b26573ec6cf4332bea5ff723612693de5714099c124ba4d2570821d39737cba4107f9a4e98ed7e09e22e17f723bd7c85f08492da230d7c47245d2b84107d8d9987cc27b997eb930248273ba2cb0cb67b9bacf71feed9a4134e6d9f2c1253cbe9040106c1ced672d9f64041b072723f2d9ff853d1915e43b4b91a8ded839326a50929e4125998c1359cb67ff076973ccb60e4f7ce5c996cffe665ed35a65b3dcd7959c820d9fc99b6620408360e024ef9cc106c1c04f8b56 0x71b9209f22041b0725b3ffb1e6d8367c283734d9f0e9041cf5cef6cd209f6c0434c5702624da6410d07f396cf735ef04c42bfee09a43b4b85646b9ea09facd8398e5b0714113bfcfbb9209f6ccc9da6cfd6904f4b3b73af7b809f1ef32e7ae413126d086b3bfd7adfe90cca9e410735cf50bf3010731cb92e27b9b3ff1ff4bcd67dc134b9ae4134b96f36cf5bae64268c759de09a5cd72e5ac2e73ad3cb84bc367a5d72cc4eb71b3e85e65cab679cfe756413e440838ffd1a33deb96cf70133ccca9e41048477216adfe09f892d9fd80932ccbde413c611599413ce98b2043d7dcaf896cf3ae115a209ced83fe677efdf9be9040106c1c23235c827d2b37d208020d8386e4027fd4ef6c1c86bac3bf232c307697d2e7f3bc854105a73fa840cf904f1a1aebd38dcfe568820f8ef79b739be9040106c1c7fa6024827c7813e616ff90434d7cc827ed63041c04f986b9734cb9e6410701311ed661c3e220d9e979f5cf504c4481099c9ad8c14827b9d71eb04fe4efadc65f8879f32d9a5c973d73af1cebb1869ead83847ce3b1889ead838cbf026219631ba5b3f1bf92265b3ff277e3f704c511c8c56f7d3674d759894ff4804f902d190e1c72c35fe597c96ac83fd234ef23f88941004f85113de4bbadefff8ffa4f3dff9d69e410227ab6df1d27fab6b39213dcfe95ac85674912b855c6b32e9f1107fa67fe4d687c93f9d6e4)) (branch 111 (branch 110 0x131126cf853fcdb06b2e6b4bf5d65df1b095c652f6df76f37703df7d9d209f66ccb64bb4bf5f482008360e027fd367fd5b941420a337d208020d8399cb6611136626ce7bcb900c13088a36e1c38e7f2b8d9d559465516c82009eb6997105cfea760737dfb3cefeb7fa469b6f88b020d838b28d720989866fa410041b07013ecc57f692f2013fea8ce6db6690ec9020e0279596de5cfb79209a564820d8699592e2cb9fd4ac96c820ff8936c3bf10106c32672b8d1d77eff3270c076970c58973d73a413ed931b7b61d16f5bfd22ff5d7a674827d9bce9f5ac9edbdcc13f59f4820cbfd30afe2ee81073ed8482679b33ccbe492192df66c978820d818f05b769904f181072413ff1ff4a413f59219e2f1043d72b8865e921482564820d8181057f599ee6cd3ff8367f63fe4243ae982f8073d19acaf30ed2b25650fa410041b072737d208020d8399cb6619f36631ce7bcb9209a5cecce7c6dc13033578de17765b5e72d8366191020d8380988120b813e38ff7eac820e7ae410cb6f3d3785ddf5dfdffd609a43b4b8d98df7bcf9724130c22776f2cae773e1a117765b20839eb9412b24b6410ee6ec3662a0f3701abd75977b3059e804f1bf904f70106c2b2084b61deb3af3041cb33adc65d04c6f1b3ca04f2bbfae5219af20806c0278d9575d2f565df337cbad41da5cb321da5c65df5cb2f9af366597ff2b8ccc566f3459c 0x2ce1b0726eb2eccf50ec85d33177ff337fab67ed020d8027c69b3e3409e94821fc3457ad839ac94804f3b595f10c2e9a337d715bdf4827cc10486ad85c0669209cea792adf07f39ea55e60abc96f92afd60ed2e4392afccbfbd97f80360e6b92afc42afce487f8360e027d981310c96c1c92af1142aff0b2cac6c0abc530abfa47b87697013102f5c957812e0abc2886c9cc8ad16f39ebbc3b4b84bc4929c09f1ef195fe5b33ccbe48abc959f7c20836119865fc02afc0bf85cb32d9e332ff85bdb072b3865b3c6d2e24104fc6965f3d8c10b72cbf9c08360e28607f7024e3fe6c820d8599ded83959b2086f04f9c29b35facf4400bec8c3e9c3e64133c90a2ae93cb6170fb228273acca55b949769a94165a4abcc209c282c45b0a0bf8bf7105d08af9ab1afa9578a620948641cd273c364fae75e04eac865f392d9ff50b5ffc9c941209e576dbd66fbf026790495792cc10cc10735c826260824107105f74647acc957fb5bdc65fb0cb809ff54ddce609e82092afe90083809881323d255e1943809f1c7fbf024b64bcd413c6f56f3bca0b602678aba4150216e50590904f1991410d267c3ff7364bcc8279082d0c8a084c8278cc8ad9ff19495cde91082732e902956a09665fe4133cd99e2ad4129ec90769904f19cb3209e33678c55ae32ef93620abce027ee027fd5b92ad0ed3328250549eab7726813997485504ca097) (branch 112 0x13e158ee579aeb2e90eb662e809e45d34165d595209f5c3341282f62e9c2827118a09d3fc8278cd9e33ffe59904f39cba432cbaa6709651282a6c1b2613dec14db04d25e561f2827cfbfac130ba013ed040ae4608abf20ab53c827cc2e619728273aa04894ab4b6610822099e412c8ac8d5c7462209cead12ad251645b8d42d749d4ab47d2ed645503e8acdc026f216cb9f2fa5b34b60e61f215e679c7eff61ec85629565f77e15f7a6cfbd542b14abd8854c026a0af6add9c736c13fd396cfc4f3f90f2a09c0a940a821edb2c2ae313ddb34b618b14a05410fa42b4e3502a082257b04b0abf18a7d209a42b4f950243a43d2820895edb2c12c2afb2154ad9a4134f721d21e8888502d9609614020d83808b63b10cde556ede0c43db65855c627bb6696c31629f48569c644af6096157e314fa41348569f2a94895edb2c12c2afb628875b348269eea948882256cb04b0a0106c1c04cc3666302a9bd887bbd89b7dc874885b2c12c28041b071fc4fe6fdf041b090425ef5bfef360e3f9d8b112f77c1270bfe205008360e2a79fe1d597fde041ceb2f88d360e057e2361eb9d6ffbc0838fe753132f609e605008397e5ec13e2408360e7997b6c1c9725c0afa8672f609ee050e4b92e020d87d8a90ace3679843a14020d84b67c49b07088ec2fe23ffe4bfe9050087ab1b2099c7b54a43a0836044f61b72f6ff3621d904f1152 0xbff638f7832b19ef2d9885056215d36775b2eddd6cfad6dd9b76cf965df7bf75b35f72c92d96cb04b0a0106c1c262ad666766ccb28f2f6d96096157db66d9a4134f72c96cb04b0a0106c1cf1b39da14020d8392e4d972cc6deff76cbb7adb31d4bbddb2c12c28041b073ede46f82bc4d6083612087ab81209e23ee7bd6d83e70bbe7f8838f796f26cf50ab04f1bfbe14396e6f855827a97c106c1c5c47ae6cf5041c043f873775820d84b92084705b2edd9d6fe3050d8396ecdf6cc204d77dfc0b3e6e70acbf95adb3c4b3adb3158c5c49be5cc5b04fbc025dbbbb413eb5b37409f2c27a2edb04d76541d6e4b9e0a0106c1c26aadcd9db87af76cb04b0a0106c1c2863bcedda08360e36798ff382539f39833720976efedbb6f585008360e5acfcead114317b4450c05008360e5d9ead9fa8f7af585008360e367c509ee7f907ae5f73deb971ef2cfcdf04b04f1a428725b072dc68812c13d4041b0703a36c57827a98428041b070131006cc403de413d26c1c9702bc80a3d737c13fa813d404238b7edcb808566d855b678c4f208392d9ea360e5b90ab6cf509e4106c1c04fc604f209ee7f21b0f5cdfb76efb6780fe3050087597f51c6c76cdf99041b3c472d67efb67dd01276f5d72d85fbad9f606cc513aed7f0b59831e38537db2f1bfe07f65f244a45b04bb37ecd904fd4eb742bd20abb7ebf5e104fc06cbf7b215f2c5)))) (branch 121 (branch 117 (branch 115 (branch 114 0x717317f0dadd5d2e79b313ab7cfb85008360e1a75d642ac13f0028041b07013665ba9bae0262098e4130931b070131b430f9f39971a6cfb8261717bdfc2d9609e33809e02fa36875026200d9880026219ef3670b60e027900852be6f827db2e826299eb6cc4902bc004b6cf182873aced0af282871b104fa7676e412db3d46c1c2e7813f182bc03179fc8904b71b0fe6cbff65bbf742ac2ac28042dcdf0ab7013f189780ee7f22dd7698bcd86df7eb642bf0013f2b2af9ff0de7e6dc027ea057d92dfed9898750aca0265bce1fef8262596ee8262b9dfffd41409f88143937fecc02784099ebbf82784159e04f13cfed9614020d839d37537768567813c4ba098b105008360e62e314304e5367cf013d4bf77ccd904f48106c1c317adcedda09e26d041b0725b070b9e6cf202b38099c6cce7bc677d609e12829b072dcdf04f4028041b0725c04f326ef97013c4f5c827f3138850d838147ae6d825857e0027e502780080b44857cd013ca9041c7010a5bcdbf582610b2fb502651b32c60a1c85008392d9e2020d839260a14381dc159c04ce3e72413f01b3c20a01071b0fb3b3c857f8485651b32861a60a14020d84689b33c60a14020d839d65b33c60ad839e642bd06cf21b070b5a7f8e4982b9260ae0b76190ace050e5d8db0578861a60a14398e5c93050ace3e72b2d9f804d21402124d2143f81eacdcd97f41b3fe013 0x28f9625130d3050a0106c2374099e7f10c1428041b072dcbf8861a60a083815b3b71a5fd230d727de5fd230d30570c4a3179b3ed84e7619bed96099c7f08c142872d7164c34c166ecbfa060ae189cfb1b3d0fe6ee36cffc30d8e282671fc2251305041c6ccc3e61cb595bed9f88093e38dadb3ee9af6b67ce013d67cf5d6cf9e75d71c871b3fbb6ddd7d7c727bdee5dce6367fa5904c4f9ff036b67e47b824edc7e76d97f8f6ae6eae8367fa027fa36791b6cbfc79b3ecd1d232b56ae9b67fa027fa3679009e413d17eee609fdcd9fdcd9fc9b33fe75827debaf7d5d464b99bed526a086cf1813c6dd38a9413fdb02197f85050d8398157f37c2bc86cf82050087596cf9438a0e7fab3fa1bbaa43ad8b3738b11214020e337d8bad38428041b0719be66e5fe798bafeb9beff1866f53fc10106c0d5e31343fd019b97f936e9c221045b150490f2858dc848941154c9ab285a7d9b831189ad2a097f41aeb02add882756c5925b331e65b3dcbe15a5b3eb967685008360e36673396cc2226cc761c04f2bde5b30aa1b07010904c2226cc761b31d86c1c6cc41b2c4cb67b97c131300acf367d73f1fd4143841c74c24b60e7996c1cb72d9f2e6cc2826cfb2020d83809f1c20f9b310cf796cffc6cc761b072dcb6604e60a0106c1c04f3828f5cdb6cc76013ed8084cb808567ab64db6cfae6dd64420839d675b66141360e362d9f1) (branch 116 0x49d6e111cffa4d87ae5b3dc6cfae0500810116e5b30a081071b39b3fb1c5fc74c01310d8ef2c9f32e4d97127360a6ec096cb62d99c4347ae5b3ff9b3132018706e1927ea2de5eac92d9e2367c7a410dd785fac92d9e022328fa77072ed6c7322abacf96c1cf5cfee0204266bfdc2570b24b678130e5cdb59d6e5b973deb2e4821bb08602d8b24b6673cfae5b31327f924bfce9c6cf0127deb17a6cf39c6cff8bfd5b275827c5b5b662b4ff36b7776d964a5b2db31045ff027f959dbee09f166cc413592994dd7061a08b626a4364a6f446033d6d9aeed904fae590a1b073ec2e39ea09ee0567b5624131b8bf65929223828043aceb0af23585008779d60823e5b25e76ceb0afd66cf8505166428c7b6badec13ecd76badec13baedaeb7b2b67acebbb65cef8e6eb92e2ff88fcd3fe912b5b88182822d8aa54de4b239e642bdcba159eb37c2872dc857cc2f850e117057c8248fea0af85057fd027fd7ae42bf5acb679d24fe8f189fe7a857b8159e6ccf2a72564106c2bb413ecd7413b582616319b1d675b6790a9f39b073de5c96cfd60405f9e7f59d7869eb9dad9ee857b8099e54d0bd050d848ba1448bd111d8e553a592f61b3fb1ff22dc857cc02804f782a4125e6413c654fe86ec507208b62a9536e55fb6411b7651eafa8287013fd9b3fda41147ae4a3d0a1c04cf41c046f8fe4813d047a0838152093b64110a1c04f8 0x302784086403f9044290acf366791e851ac13ef1b7bdfda1dd84b5adb208a3d0a31c823d7f90442bc86cf235e3973f87e148578cd9e823d0a072137cfff92152291fc82215fad16a08852099e041b0dc7059045b166e152afd0e764e52de5b10acf0ba8f428041c22782a5e7396c45d0a1c0af853fed02009fed596c45d7089eacb622ea3d707202a6ed642bf305d0a0107089e79ce45d0a1c04013a97beb96c41104cf3f888f428d7b7bed966fb0c82209e33fa014398e5c7f7992cf6331211f9a54ac9679b3fa9c227a5fd270895e5a21b0b77f644e3d78db3e14d9f76bad984f5b6cb67027ed6ec0138822a082112211f59b7600f90c8ba8f42804137d28f5c79ac8ba14020a9ff87fdaf3fcbfa42ea6f9e6ebfd43bfd85947a1423ff091fd28f410bb28f410b77f6624a48f3d5f3c093b75f3cecc5df322376309a5b142c2a559a288e23edeb5d6d9882027e75db7d592dcd9f76b772f5b318a6cedb6fd6f6664740d775826922e888868828e1b33ce8273669dd1262c8248bc8e4eb34a1b3482794edebd6cf64126deb34746f31e5b3fbb5997045d1154d9209e66f32a48a922e6e8e67c139b34dabdde67c824eb34e31f7ad7599f1bcd296c964a4a2abad19f6cd3ac9e804d2399ff444c5ede69a5b25e77625f3d8df136f38b1615850d831ad9e905ffd7ac2f777dafe1610afc0fc2f11a0bc403dffb590da15e13f85)) (branch 119 (branch 118 0x832deb0af876f0bf925d2239fd06cff80aff80bf09b33817947b6cb0ab0bbd19925602adb25e5ff10133ddf37c40bce7965bfc3efff9c2ff80ffbc179ced9bc215ff5ebeb6f491f0fb82bd2efa5b2649aa25682fef1e6a17e67d90c32143fa1eb739b79be238484e1f2d98b14f9de1589a3eed246436491f417bba6434bde10bfc27d3a48a8c3e6bebc2e5bc2f8be6ac5856481324d9a813da0af6bae104ff80aff8d3e412f0f79c375fd00aff8e9917bffae97bdefaffe41023fae643a824856a0bf6bb85eacb2d19bd3842b1340a2a4d7027cc9b3e6417fa4156177d7b85d827f46617e402485fcfbbe7d337a42b34d9fcc179c0afd4ee4ac027e075d2179a0bfe80bf582b3817e4024827fa5ccb6159c62cef57fd60afa178cf026b7d215a5f50278415e14acf89d8d19e0ab27394f18db35be904d215a49d87f302f561f0a1390096d9f4ade15f7c6cb04bc6bd8de0989905ec04f482bfea73d76f7857df012c2ad67c086f22a013fe02bfe02affe748561666f22a013fe2bce9bf6dfe19b0ee123e08a87b7d4d9e10578417e17a9f11f0454367e005ea0afea6cfea7fc6731be90ad2bda6cfc47f302f505eaf3245711fc4af3e78954286c1c22b411fa2ebfdcb49313ebc2d96fb9fd26cffa0affa0b3be17b0affa256aedbbfa412ede904b7f482bfeb0f67c17f2c04ba85fb017a9b3e1c17ff5dfd617fc4178d27f874 0xbfa0456ebb6ede904cf4f9d2143fa5ff217f0804f8605fc32fdbd609f84d9f32ae1eaf61764af60ccfae410701334d9e202661b330f98702f252b3e4e7058d838fa9b3c204f082fc28ceeb7ff26cc4081310204f2090859f29602c731cacf88ae257939c14020e2cd2292554e2f6096157e1372b3d89cd04c680afbd027de9fe1cb3538930be904d215a74f959a45247a4aa9c54abdb65825855858152092d92f3bb3de56692aa957b6cb04b0ab0b02b38099c7ce2717fc47fc44e7130e03befac2f3c6d405e26575fef1d6edbdfe33eb3495412dedf7367a414367cb02be5817f2c27794a85fe27b6808ad4ffac147b68c8fd4d9f4652f60d277382368262c44f70578009e013bca549f8c3992f1f82785b4131620bf00106cf96057cb0a2828a0a3538931c1605008360e35725b935ccbf325daa2c721f40278c15e36293d13038ba09fed2d98983fc28286c1c90a01071fd0b45c734691c7bff20841b71fc4d07471ac820e361ebd238bb208027d982fd07376634a261fe142b1d6ddf7bf16da471045dac8261580279009f040a010725c9733904c0a7014397e5c8158c28041b073d7217f5864b52974820d83fac89e7fa0325cc94bfc3b40a1c41164a64134850d839fce3e428042d8e6a44f3fc802cd028710a41164a4566a15f2604f8705feb360a8896cf11b3c090bff870550a0106c1cd12638852e8acb275eb0bf9) (branch 120 0x33fef38fe832b58a534261c42f8116c5d65e09b8ef2d9ee6b2576027f80569c39be48106c1cea39b339702b144971b33959041cf5c856111056224084c82159efd5f5eb12804cf367d730820e759f76cc2826c1c0442fed132e4e104f21c6c3d72d9ee05e79b3eb80816113765b3e5cd985040839de5b3034c38e2023a4c0e525b43fa80885cf6b3d23885f3ad4d649c872dcb9a471acb9a471045350252172092d9382cf4011c42f8116c5d2961191eb96cffe0bf19b313267a25c46c05ffb353eb89f65d04f19f4859d744c0e2e12f1a068e217c08b628acd68163885f022d8ba9c8af51cd52e361ea1d217a5b330d9ff0d9fe8ffec14020179eeba0b8e2ef797fa939a0d8e2173a5b16a5b3c47301dbd9cda098826fbaf39be200d9e76fd2fcffe8d988202620809fe5ac9086cc27a6af002feec4bc05fc0097ad1911c42f829045b1745619dc90068f13d9c827b9ee09844409f5cf759e970a98d63998bb24aea04c0d3409882020d83817e311b16e75826141020d838d9cb6804c43013fe8100b90496c9cc2fc60433904c4c8134b817f16973cff216827b8c9e4967a410acb6208b99ef0ac2c6d61785186747590b593f3967a5c04413e29ef216b8d59a90b41073f90b593f3810af5def8903fc0a593ff670125e50f9afe5c2ceb45b0e214822d8bac9a0192ca87bc85bd49a80bd387a915b02c7090e904fb0121e439 0x74736327fb4486c50c824c85b2d839d7bc85a17a42b1726c1c29a25b3e39de5b3fe95952178897611590acf121a490c9630ac2b0041cd7215e438574485790e007027fd4921e7020e1752092f3504f182fc6ec8bd7216856788ac8021fef0afa53ffb565b10aff89042e8e684bd054bcfac2bc69d060710be0a4116c59d4010ed1f4f6543208852099e6ccf0aa47ec0a3ac822d9e40abee0986256e41104f2090f2193fcede399415fad05cafa41277c8221485ceb0afbc05fce8110bce057fd3290179cf54ae7208852d99e23f21d64116cf21b00afa15d904457f41b3e84172d920805ffc4852d833bc17fd4ffa1a278710be0a4116c5d44c326a1d0ec9457b62088267890455041ca08f5cb620885216b6679fc41542c0a25b16af509064119046ec822fe93815f0a90ee0bfea0afea6cfea712fd208dd9045fd2737fae4116c242e42a5b25e5be1b0f5ceb7ff46cc410131040bfce64fd4049241041b06ad809f0a6cf8505fa4e7d21a050e217c14822eb5248200cb62fe21208aa0879f7eaf8940269cf7ddd6fe877b6f8ac6b677ade91c42975a9241159bf841315ec3ddfd404f930af8d24822ab9a4710a5d6a675dfaddd14238822d4920edaef6cc5481382fe144878d37f5b67ff0aae691c42f9d544120b54cbfa42a820e5fd6d9fccd93d6d872152092f34afd0a4710be0a5d6a65b1241041fc296c41124196c593))) (branch 125 (branch 123 (branch 122 0x52e857f43fe2685a3885f052d8bac94326a8565143adede93eaffe9ac2ff99ab76b0bc49b5827f33f3ffa027e74ebc2ff1ec12b17be5beb5b6696fcf3679409e33273df79212d9e8827a7df5be9dbd5ff2c13d304f45d0b49b42c041b071ab852195a7f09b3f4813f482ff49391e81160ece244d176defcdffdfce7d4d9e105f84d06a6844405649b35027b415ed347b5c85fa52ff3c50f5a6ef6a7a959f5dbe083617db3f5167d0a167cb3b6816d2b3950cb401605008360e05208bba114f868ff88ffac16746ef7dc13ef9504c5616d4b386802c0a0106c1c0acc3e63c3486faeebe2e8d9897025bdb479814020d839761feb04b7b68f893401605008360e3fc51fc4a6264130889a00b02871a3c80bf225a071b08c5b4634814020e059db1d3e5fe14166bead19c0ab0bf31a00b0106c1c68fa42cf9fe1d4692d005814020e3479017e4027919cb815e87d909d61605008360d1e405f90b3e7f52428043d72d18d2347ea020d83478847f3fa14693e7afac2b38f614020e74c84bdb60e2ea1a3ed169dced7b6c1cef196708fe04f52ecf50a1c5d7027db9b3ea19cf9eaf61438d18805f97b041c68f32ecb808361f3b968ce02671a310a6cf31a00a0106c25a0725a07167c15f6e04fa83ffe4b47ea027ea050087ab212d99c7b6802c041b0eb2d0058083fc1242c5d7057cd1ffb1c7bf1989be157ef6ef82662d825dd6cf 0xa556fce968f41b34b6585e59a00a0106c1c2aa81330d198db37db2c2fc46802c0a0106c1c7fcab99b5f43fef027a9fc820d19c04bc737c2af79230f72e36585f8414020d83809e034780d0566fef7b6802c0a1cb72d0058d839749587f95347eb05fa8d1e005f8137f1b40e3612d19cbb8efb478814020e059d9fceb6cfd49be5c4367ea5b04b68ca025b4016020d8385f505661a331b675f504b6802c0a0106c1c7fcace5a3ec8d0058e6b9f5c857d902c0a1a3cc6cc7e097e7ce532539820d005814020e3478017e00278121439fcb4672f857fa05814020d85b8cb3478816020e3fca81168f002fc02479fc89bf8c28042324179c68ce347e0020d8533919dc617e9636cfd4d2d9ff015940bb6ccb0500838d19896cf11b07233d8b3f217fe809fa4d9e2020d839b6341a75e90a1c7fca277a33c15f6404fb202671b3399ce3b6d16d9e1050e347812d9e8020e4b808361f68e65a34b40d1940aca02651a2da00a0106c1a3316b4932d19c0acf02679a00a1c7fca045a3f8271fbb40e5d9e4133cd16d0020d838ff95dc95804f8a3fc725a2dc28f89be0ace02671f395968fc004fc068b0a010968fe668b0426413f99fc0f565a6fbd855b45b47e1346501328d9947cb34016020d84671a33c099e6ccf3f88d0020d839af6c858d84b47f8137cd1badc82679b33cd0058083fe07b92346353fc325b3c86802cdb2d19c7f1) (branch 124 0x2c72ecb47d91fe48163817b3de5a3c404f39fd271a3ec8099c28b82b30f987356498b009f9cd99c04ce732179e6ccf137c17fd4d9fd5ebc6d99850f3fa0d9eb3f84e346512bc99e4873576a8650c3e80af1bc45d95b2e827fb565a3f62fb47d91fe1414396e5c822e6d90a1c487672d1f64bee3463812e3612d1e40500838fe85b26a1ffe1fc4b24435968028702fe519cb40e361648a5dfe428041a3e50ffec16582246a14bad53dda3e10ffdd596802c0a010733fe42c0a0106c02fe50ffed590a0107fa24820d8762dfc85fc11a3c868d209f04041b068f9b4b92e4820d5cd52ff3cec6a5a00b1b07f935844b34296a9adbdb2e027c99b3e1cd1facd8347fb5868ba42975aa52b2a19fc2be4c09f0e7fde68fcc7d960b11e852ea665673eb0af873fef38fe8335560d12eb4705208bad5005a3d5172d0b4678133cd9f5c0b2dc82790164f9968f1813c60b04730e03558a75f2d1c14822ea4200b25deb2d08567813eb89cd0e347fb5b904c2826c1c5bc5d9684130a0939a9b070139fe2c15f1c04c431b0eb590af21c9725a25b265c09aa51d8aa27168e0a411758a8322d1eb96c4110a4133cd99e0bfae34785ae5b3c87fd20476c852178504e05eef7904f702f0ce9c68c20e04f182f3015fd4e05fe974b2b16e4faeb15f5c827901789a347c79c0bffa7f50299b24f4b9649d429822d8e39b69cf502b14a6c962c825 0x83208360e41d6c42ffe9b071a24125b27396c58b92c76413f31b3c662c850e4b92d8820e347fb027c2832042ac56944b4705208bab3866f24d19468fd2b1384aad1c14ba9586a409689d78fadf68fe6efeb62cbfa0ffe8fe9317296a2f6df7e04f65a3d9aeb6cf5b36cc581fd3d6d1a5a3c404cf36668134be7ec9232d1c0d2cdcdeb1dfa4133eff5279c6177e5b3f09f9a3d904f29b3fbb3fecbcb67a2f621deffdd7f6def59230fa5fd16cbba09cfedd92465e77d966e5e5a3fe9fd9bbef4b10bf2b5be968d2d9eb367e6bfa627017e5367e4bfe6fe21e1bdb67a77ac77e97fa93ce7d5f4bf3fb3bad348267dfea4f227e188786093aac49187d209a59bd817e236795ac9187d2d1a5a3fc813ca77af3fa73843c37f459be6cfee7b7d2fed85f8809fdc179af458e19bd68f6d9615687bf0590f617f780afbc367de10fe605f9815e6059dd2bd9b47de39e0b3fc3b51d43fe932d0d9a813da68f692bd6a5d0ffa4f6d9617687bfc2bf0013d243fc3396cfc00bf86347c32f1643fe0026c0afd443fea7444fe629210fe6056a68f692bca1965a53922721605008360e10e958924bb625e7b5a3fe23feb6a3a87ff8474027eb09f5a1ed9687bbe8ea4e509c05814020d8384042ba1f31de2d35df0b90bc4c90f9c68ce025a1c041b0736c0f04b4381605008360e3fc502afe3b2d18d21c70870106c10fe43479017e448212d1)) (branch 127 (branch 126 0x8d2361f22943e71a338159c04ce020d85f84ad8392e48579ce027dba50ffa8087a97c85e701338d99c7b0b1b0b7217e23678c163fc11a3ea0a1e0afa43ff638f7de1a67e6f856610ff66eaff080acc21fe10d1fac87ca34651b2c2c041b070668133087cc6eba96cb0b028041b0709687fcad8dd1d0ffbdfca1f152042fcb887ce025fc3e5a33887ce21ff00106c21c3479ce21fc068f002fc0968fd404242f38d19c6c32773f3f68c46b560577009f6468fd65f75f0bcc21fe1009fa84077ed9898057c29a32817940ab438143868534662e3c9dcfd7d0870106c1cd30fda311043808360e21fe292086d9d615614360e367fa2ef813c8f5ca1f39e75b47e0020d19c0bce38087cf2303cb2d487ca346502b2809940bb041b0286ba62242edb072fa9219c8d313ad1888360e05ff05c4b189ded19c04cf360e3fe521ff836c85db60e3fe57bade949c099c943fe0027e0021ea4b37dedb2c2ac2ed0f6bb85d421ff090f940bca056501328d99443816050d8346510f94eb3750f9c0acf026790e050e6990ab0a1a3fc12d1767785e70133cd99e0b1ff025b2c2c68fd490b37cd90ace21c71b3f936ca1c71eda3621ed77c15986ccc3e61c43835ca2e2af953cc5ed50ccb43e851c24e3b4be0bb1356abbfcb4287f21a3c80425c9710e5ab45b43ffc21fe1580a271764106c1c90ac2226c30a85015d65a7f04f9321ff312518 0x25d5c8daea4abd615f267fde710e3351da6f0512cd43f052412e8d467216b42875a33c179e0ad2871a071a3fdaeafa0a78f5c82120838b08f5c85ad085678133c870938eb2d085790871cd32d0a6aa413c8713f1d46604f43fa8476843ca1290f2092d9382d11ca1f82975271174d1f2e0bf9736182ed74a190d49959a72aefe4110a42d6842b3c099e0bd2d075672013fe82b396ff90a413c80af82027a5ea9dce4110a5a104cf3667adc852d9e4360d9f7a04f3a411689594b47f321ff98379ff43eaec17840287e44214bac546950421cb72d8a1c681b071fd40a59af1a5b0bb802910a1f9d62a4243fa815f2643fc2b790f035e73172cb8d017209301c1143a87010c02548a1f88355e940bacb4334b388fe4192a43be893c7287441bd2e21fa491868f30135084dc9d23212b0d96096bd810bea21e405fca02fe7cce4b2d22021c0a0106c1c52a16822d8bb825e50e8837a7443fe1a3d604dc212ce508650400a0106c1c40405e601330d9987cc7ae275a338099c10fc0439d6000278c871c7f824b4788e21cc80c88378796f0d1f081099477050d194438d0050e1854ccc05e61a3302198d3220b4671a00a0106c1c04ff46cff4f7910ce340d83815e005f80d1e0051eb968ce21f38d1f80d002087ce346702f392e02149a9107d609881027c29c10ca05e510e3400838d19843e636ce96cb7f8d340d838d9fe8ff952) (branch 128 0x9f64910ce05d820e2039f38d87a87ca1d105a328159404ca080d0050081734d19410ca5b91042b3c099e68028041c7fc0e8487e1ff519780bfd410cc4b4670400a34ca1d1042b38d0020e367f26f943a0836661c1c867f957cb1e17e64f98bdaa199687d0d9e30278c17e30947aa531b38b3c85aeb412d1f0a0b34a461ffb1c656314b20110e46216822d882e8c52ecca8a42d045b1741725498f5cb620885a20826784068fe610fe6db2d885a20367d990ff4e9105b3fabd72168833209e4344824e29a47221c8d42d6c5d64e1974529a1f44a7996850e882c9375b3f11fcc53d3464886868f690fed087b4c902021c68028041b0710eb421685208b62ee29896850e882c902021c0a0106c1c43e61a330159804cc36661f31589d6850e8822021c681c68fa421fe90c97d21b068329f96844164910ca080d0058e0f5026602f30d19864b316644110ce05808360e057fa027fa367fa3259cf7968443f00406c1c04f002bc00bf0010a504a1d1059250f94648438d0058143815980bcc346610f9864b316650e882d0050e057fa027fa367fa3fe57ae50e8832cf73e7244143fe0340e361f534b4220b24b46504068028040c9a00843e61091ba865a1105925a33820050e027fa3fe5699685925a0041c0aff404ff47fca00e67f9f38163772f38a8e41723f890e4cf317b54332f0fa1b3c604f182bc668f190fe357cb38b4 (branch 129 0x214822d8b25f4c43fd31a3e98d835c788c67964b9a10b429045b140e8a47c4c3620885216a1d6481010e0581438d7d13a088522021c0a1c64a5212d1217215281c93cc8228744071b0f13e0aa1d6842d0a411758d920b7d10fde42d6850e882c9ac982021c6802c041b0700543ad085208b62ed62810e882c9ac98d0058083809980bcc346605a193cc4b26b26391428744164d64c6802c041b073d545216b4220b26b26080870106c0b1a68ca21f28219464b29a642d1059310e02015fc8d9fc8ff8121682001cf98663931c5a727b85781b99ae62f521bb4cb3eb27c875a10a4116c5df5c82214a1d64c1010e347f3087f3325fcd2c988719c91196890b9049943ac981439da6c0164f84d43ad085208bbda74051950eb4214b62eb15f4506721485ad0b1864c648101a00b02871935924416842d2f1045b18a10b58c32632434014020e7aa8a4296858c32632408016020aaa0bca346510f9410ca3259496300838e02094e41f323c44f25f86b995e6bed518010d9e30278ca680bf19a3c664bc664fc6ca48016842d0a410698ca2805649105a10b4815b1646190a047d123590442967c630c98c902021c0b028041c66165d649095a10b429045b176411630c98c90200500838d83070c70ef10bc9be67780b996e6ee62f35f4410f8045931920404380807c38d8fa21bf96c411640630c98c902021c68028041b0632c9a (0x36a1d44a1685208bb48c96c411630c98c902021c0a01063650432887ca2a202f2815947ca31f81f973cbfe6fe0ce0de67b99ae60ed505ae1f40578017e007421fc043431bc0f4447ae58a32033e31864c6481010e3401605008360cfac659244143ad085a14b62eb121b7917cb4e22f959ccdf223999e6739a79839df4eb62645b2c12c2ec733e87b246098825213b0ad8638c3c07c11c85e6539ab843992e64f99fe64398fc <<< 2768)))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x14021094930e13920f059015918f0908030a8d8c0d0c118a8b898e880407060b86858412831687828117, 0x201048603850084830607058281, 0xa0c0b8b098a060708898805048786000385848382028101, 0x0, 0x201038604850584078382060081⟩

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
