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

namespace W402.MemoProof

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
  retain : Nat → Bool
  decode : α → Nat → Nat → Option (Action α witness × Nat)
  embeds : α → α → witness → Bool

def Program.seal (p : Program α witness) (start : Nat) (x : α) (s : State α) : State α :=
  if p.retain start then {s with cache := Cache.put p.depth start x s.cache} else s

private theorem seal_safe (p : Program α witness) (real : α → Prop) (start : Nat) (x : α)
    (s : State α) (closed : ¬ real x) (safe : Cache.Safe real s.cache) :
    Cache.Safe real (p.seal start x s).cache := by
  cases keep : p.retain start with
  | false => simpa only [Program.seal,keep,Bool.false_eq_true,if_false] using safe
  | true => simpa only [Program.seal,keep,if_true] using Cache.put_safe real p.depth start x s.cache closed safe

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
      (forest (p.visit fuel) children ⟨s.position+1,after,s.cache⟩).map (p.seal s.position x)
    | some (.reuse source image,after) =>
      match Cache.get p.depth source s.cache with
      | none => none
      | some old => if p.embeds old x image then some (p.seal s.position x ⟨s.position+1,after,s.cache⟩) else none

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
        change (forest (p.visit n) ys advanced).map (p.seal s.position x) = some t at ok
        cases out : forest (p.visit n) ys advanced with
        | none => rw [out] at ok; cases ok
        | some done =>
          have cert := forest_sound real (p.visit n) ih ys advanced done safe out
          have closed : ¬ real x := by
            intro live
            obtain ⟨y,member,existsY⟩ := children_cover x s.position s.offset ys after h live
            exact cert.2 y member existsY
          rw [out] at ok
          have eq : p.seal s.position x done = t := Option.some.inj ok
          exact ⟨eq ▸ seal_safe p real s.position x done closed cert.1,closed⟩
      | reuse source image =>
        cases old : Cache.get p.depth source s.cache with
        | none => simp [Program.visit,h,old] at ok
        | some previous =>
          cases valid : p.embeds previous x image with
          | false => simp [Program.visit,h,old,valid] at ok
          | true =>
            have closed : ¬ real x := fun live => Cache.get_safe real p.depth source s.cache previous safe old
              (copy_sound previous x image valid live)
            have eq : p.seal s.position x advanced = t := Option.some.inj (by
              simpa only [Program.visit,h,old,valid,if_true] using ok)
            exact ⟨eq ▸ seal_safe p real s.position x advanced closed safe,closed⟩

end W402.MemoProof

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

namespace W402.LongestPath.Adaptive
open SimpleGraph

inductive Instruction where
  | pivot (vertex : Nat) (fronts : Nat → List (List Nat))
  | reference (earlier : Nat) (image : Diagram → Diagram → Nat → Nat)

abbrev Read := Diagram → Nat → Nat → Option (Instruction × Nat)

def decode (order : Nat) (read : Read) (d : Diagram) (position offset : Nat) :
    Option (MemoProof.Action Diagram (Diagram → Diagram → Nat → Nat) × Nat) :=
  match read d position offset with
  | none => none
  | some (.reference earlier image, after) => some (.reuse earlier image, after)
  | some (.pivot u fronts, after) =>
    if inside : u < d.size then
      if d.marked u = false ∧ (d.knownRow ⟨u, inside⟩).card < 3 then
        some (.split (d.expansion order ⟨u, inside⟩ fronts), after)
      else none
    else none

def program (order depth : Nat) (retain : Nat → Bool) (read : Read) : MemoProof.Program Diagram (Diagram → Diagram → Nat → Nat) where
  depth := depth
  retain := retain
  decode := decode order read
  embeds := fun previous current image => previous.checkEmbedding current (image previous current)

theorem split_shape (order : Nat) (read : Read) (d : Diagram) (position offset after : Nat)
    (children : List Diagram) (found : decode order read d position offset = some (.split children, after)) :
    ∃ u : Fin d.size, ∃ fronts : Nat → List (List Nat),
      d.marked u.val = false ∧ (d.knownRow u).card < 3 ∧ children = d.expansion order u fronts := by
  cases data : read d position offset with
  | none => simp [decode, data] at found
  | some payload =>
    obtain ⟨instruction, next⟩ := payload
    cases instruction with
    | reference earlier image => simp [decode, data] at found
    | pivot label fronts =>
      by_cases inside : label < d.size
      · let u : Fin d.size := ⟨label, inside⟩
        by_cases good : d.marked label = false ∧ (d.knownRow u).card < 3
        · have pair : ((MemoProof.Action.split (d.expansion order u fronts) : MemoProof.Action Diagram (Diagram → Diagram → Nat → Nat)), next) =
              (MemoProof.Action.split children, after) := Option.some.inj (by
              simpa only [decode, data, dif_pos inside, if_pos good] using found)
          have same : d.expansion order u fronts = children := by cases pair; rfl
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
    {a b : V} (rules : Restrictions G a b) (order depth : Nat) (retain : Nat → Bool) (read : Read)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (fuel : Nat) (root : Diagram) (out : MemoProof.State Diagram)
    (checked : (program order depth retain read).visit fuel root ⟨0, 0, .empty⟩ = some out) :
    ¬ Nonempty (root.Real G.Adj G.degree) := by
  let prog := program order depth retain read
  let real := fun d : Diagram => Nonempty (d.Real G.Adj G.degree)
  have covers (d : Diagram) (pos off : Nat) (xs : List Diagram) (next : Nat)
      (found : prog.decode d pos off = some (.split xs, next)) (live : real d) : ∃ x ∈ xs, real x := by
    obtain ⟨u, fronts, unmarked, short, rfl⟩ := split_shape order read d pos off next xs found
    obtain ⟨placed⟩ := live
    exact Diagram.expansion_covers G placed order u fronts maximal (rules.floor _) short rules.cap
      unmarked a b rules.exceptions rules.separated rules.near rules.independent rules.free
  have transports (old current : Diagram) (image : Diagram → Diagram → Nat → Nat)
      (hit : prog.embeds old current image = true) (live : real current) : real old := by
    obtain ⟨placed⟩ := live
    exact Diagram.real_of_embedding (image old current) hit placed
  exact (prog.visit_sound real covers transports fuel root ⟨0, 0, .empty⟩ out
    (by trivial) checked).2

theorem contradiction_of_complete_wire {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (depth fuel : Nat) (retain : Nat → Nat → Bool)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ 21 →
      ∃ out, (program order depth (retain order) (read order)).visit fuel (pathDiagram order)
        ⟨0, 0, .empty⟩ = some out) : False := by
  apply contradiction_of_checked_roots G a (rules.floor _) rules.cap
  intro order lower upper maximal
  obtain ⟨out, ok⟩ := checked order lower upper
  exact not_real_of_visit G rules order depth (retain order) (read order) maximal
    fuel (pathDiagram order) out ok

end W402.LongestPath.Adaptive

namespace W402.LongestPath.Adaptive
open SimpleGraph

theorem bounded_two_defects_of_wire (depth fuel : Nat) (retain : Nat → Nat → Bool)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ 21 →
      ∃ out, (program order depth (retain order) (read order)).visit fuel (pathDiagram order)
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
  exact contradiction_of_complete_wire K rules depth fuel retain read checked

end W402.LongestPath.Adaptive

namespace W402.LongestPath.Adaptive

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

structure Packet where
  page : Nat → Nat
  opTree : Nat
  oldTree : Nat
  mapTree : Nat
  pathTree : Nat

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

def Packet.step (p : Packet) (position offset : Nat) : Step × Nat :=
  let (op, j) := p.symbol p.opTree 32 offset 0
  if op = 23 then
    let (rel, k) := p.natural p.oldTree j
    let old := if rel%2 = 0 then rel/2 else position-1-rel/2
    let (image, after) := p.natural p.mapTree k
    (.copy old image, after)
  else if 75 ≤ op then (.pivot (op-75) [0], j)
  else if 50 ≤ op then
    let (count, k) := p.natural p.pathTree j
    let (routes, after) := p.codes count k
    (.pivot (op-50) routes, after)
  else if 26 ≤ op then
    let (route, after) := p.natural p.pathTree j
    (.pivot (op-26) [route], after)
  else (.pivot (op-2) [], j)

end W402.LongestPath.Adaptive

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

namespace W402.LongestPath.Adaptive

def fromDiagram (d : Diagram) : SmallGraph :=
  let xs := List.range d.size
  let rows := xs.map fun u => xs.foldl (fun acc j => if d.edge u j then acc ||| 2^j else acc) 0
  let marks := xs.foldl (fun acc j => if d.marked j then acc ||| 2^j else acc) 0
  ⟨rows, marks⟩

def Packet.read (p : Packet) (order : Nat) : Read := fun d position offset =>
  match p.step position offset with
  | (.copy earlier code, after) =>
    some (.reference earlier (fun previous current =>
      if code = 0 then id else if code = 1 then (fun i => if i < order then order-1-i else i)
      else digit 5 (imageWord (fromDiagram previous) (fromDiagram current) order code)), after)
  | (.pivot u routes, after) =>
    let g := fromDiagram d
    let base := List.range order
    let paths := routes.map fun r => if u < order then selectPath g u 128 r base else absolutePath g 128 r base
    some (.pivot u (fun v => if u < order ∧ v ≠ u then [] else paths.flatMap (front v)), after)

def Packet.visit (p : Packet) (order : Nat) :=
  (program order 16 (fun _ => true) (p.read order)).visit 128 (pathDiagram order) ⟨0, 0, .empty⟩

theorem Packet.exists_of_visit (p : Packet) (order : Nat) (checked : (p.visit order).isSome = true) :
    ∃ out, (program order 16 (fun _ => true) (p.read order)).visit 128 (pathDiagram order)
      ⟨0,0,.empty⟩ = some out := by
  change ∃ out, p.visit order = some out
  cases run : p.visit order with
  | none => simp [run] at checked
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Adaptive

namespace W402.LongestPath.Adaptive.P03

private def page (_i : Nat) : Nat :=
  0xc0

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 3).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P03

namespace W402.LongestPath.Adaptive.P04

private def page (_i : Nat) : Nat :=
  0x40

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x4e4b, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 4).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P04

namespace W402.LongestPath.Adaptive.P05

private def page (_i : Nat) : Nat :=
  0xd0

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x4b4c, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P05

namespace W402.LongestPath.Adaptive.P06

private def page (_i : Nat) : Nat :=
  0x008f03c367f93837e5efad

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x4f4e8450834c824b8117, 0x1028103, 0x2008101, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P06

namespace W402.LongestPath.Adaptive.P07

private def page (_i : Nat) : Nat :=
  0x808c9b8656f94d1c2d0f3a30fccafd39e95307fe4def92

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x1d1c4e86855084514c4b83828117, 0x10204828103, 0x2000181, 0x101⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P07

namespace W402.LongestPath.Adaptive.P08

private def page (_i : Nat) : Nat :=
  0xee34f2a4861540305bb57631bb73a672970ad5eeb9176a2d1cd39ac1f8b217fad39f1ff8b9dd

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x4d204f894b8852871d1c854e84514c8386828117, 0x401020582038381, 0x402830003820181, 0x101⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P08

namespace W402.LongestPath.Adaptive.P09

private def page (_i : Nat) : Nat :=
  0x424ae9221164c6ab17429ba0f5d390579882d6395e63e3e7e51dbfd817bcf7775f93

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x50524d1e4f868785844c534b83828117, 0x405030282018381, 0x30181, 0x101⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P09

namespace W402.LongestPath.Adaptive.P10

private def page (_i : Nat) : Nat :=
  0x1ad448989979815f818599be83ab8d4b8b9151681663dffa8e0e1b74f24505589ed75b578431de895e018a357652707de54a50252628ed45815edd972efed2195ceedf185dfa2a1bbd19bc527337ca7ea72e7bd5a7e4ecb5b9c60e95537cec2c7ca3103b3f40fcbcdd

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x51508d4f548c1f1e218a89534b888b874e4d201d85844c8386828117, 0x3020484830682018105, 0x4050384830282008101, 0x3020181⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P10

namespace W402.LongestPath.Adaptive.P11

private def page (_i : Nat) : Nat :=
  0xe66becc641dba7ad2948b120149ebfcf7f5ad30445fda7fe75fc6640e28bf8d7e45f02cf7fb253d429fffab9028e89719bd63d6b7ba734637126b35f6212c62623b73737fc37166d8db27f0b3e88fab77fea9fc43fcf23c29eeb8868db99c8bec8342dba93d0dbf8792168b94aa5248d2210b34331f71b9b66f99f420c522f528bc650e3dad6ff12b1d450f550308befd27c118f4c93f81ee33ff94415669800fb93b1a391cf2027e92783d81f6952b7570c7f1d617b135682a9b493a46eaf7828f8093b4b1dfeb63de7

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x524c1d4b9291231f4f8f508e514e8d8c4d228b8a908921201c531e8685548784558388828117, 0x40302078584068305018281, 0x20405038384820181, 0x2030181⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P11

namespace W402.LongestPath.Adaptive.P12

private def page (i : Nat) : Nat :=
  (if i < 1 then 0x6c139f3138415b8c4747cdb8b97e05b88e97fc6e66a79f77a6cc640632a13d3a63463f3f62f1c6e7c78019cb9c8f5ee23900cb74299f9fd8e4f3fb9dba59523f3fd4afae3730391facaccfafa992c5e6e84e19b9f8fcd828598412936592659eccda52cae89bdb8fdeaa647003fa24d9fffc8cb1e748f5e7db5b8bcc6c1055b9c52b9c027d1fcbf9f4cefa2735fd9c3fc39f8897e5fc889c9f800d92a6378735f14b7ea5c1ebcf4fb824d39f697b7b7e146b11fd9e1fca5a2a6bebe2e6f3abf7ddbddeda0d21867e7e383f84e7f3c59fdf7eb304453f3ff7966ef87c439c1ffefcf0e7cfdf90e6f3db6f9660c3b8fb7c431079b6fff921a93fdfc4cf7f59a2d57d7e98ae5e96f3399ffe2618e08a387eb398e265399ff3a56fa4031de895610907e97dd23f57bb681bfc1d8a0ee02706b24c0e3ca83abd07368633c7b25002832c2784f0007f8fe4271790bd7b2bf79a6e6709550a86d817c6b1bb20083417b6c620809715ce6cc408ff1b6078af4dbe8bfe06f72eb6a3c0468c90be09e63ad6abff2ee99be840ef2244f0c5e42b47edb20c1b343bb293fba5f783aaa161143fad261d1015fc886e6043c797df1906a88c06169992d91d93308c0a292e38aaa858704a9c5b15014e88998e580251a28f1280add22a72aba84b908a18112b4654c4d002129d550ac04272ab558aba04a98811b1c2528254c48888b8965cb4b76d else 0xd4eeaa5ed8fb9afd1eb68bcba497cf87fb36b835bba057fe6ecfce9db739c1e77c)

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x512295204c944b4f4d2192919390241f8e55528d54231b8b1e8a1d898c888f874e1c85505384568386821781, 0x504860607850203088301828481, 0x706048605858403000283828101, 0x20482030181⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P12

namespace W402.LongestPath.Adaptive.P13

private def page (i : Nat) : Nat :=
  (if i < 1 then 0x4176b21148ca7cafe16523d03289990d1945aee3b97c1d23a8cf5d5f5b599bd349a31cf4b8481a6558a014d239b16ccba598a346fda4759fc8f7dc5834c5996039b1c769159e66620e76dce9e24c9c6df21c5853ce9a1c42b9e623d58970c338211ba4125cb5d960a4e5111d3af99803277e0719222671bc5c4f9de989d3074e90363251eb0681f14ccc895dee51d27512bcb4e869a6cd38446d10d54494bd7d8d2c3e9686f73542cd861a811351f6968d2cbed7f0b291b080d948306990ff48a93346434cba796709668feecb8cd93f8df2fed3158763ae8c9b9468327728f464ee8cdb461b235a357a0e5afcc929e35f1ae35fbbff3ee13d06a64f3b4c4eedfff4f45fe526fc3bf28f958ef9dfaf342efb977fc9ef92fb29c944ccaf7e0e8cf763eb3e6e2fca39c211e65fc8cb21837938f50be967512e75982ee4739888d7ae12b949c43f8af6ced17d18f2f39c308f0fb32799ae507c18d227c708fb3bac6e04c67aefb079ce5a3f0c77c812ad3efd8edaba4f623e97e5dc36bf6790adcf500b2042d76d38d288ff7b0c1bf1a76ab4e475dbdd86396854f2eec46b9640f66d1880619b4b939f3f1449c4f6287bef2c7e7b6f091c49c4f6287bef403c75d34cb96d7825c7dd63d4883f45f3dc1979f38aee4e4ebc46d92d39ae263fc83f5e2389d81e65ef9dc56fef2dd1cd246395ec51f6de59fcf63e8bf5562b39e98ca2 else 0x28106d4387a3ecd15c7144615b0d2bfd93a995fca32a5119e541d6481ae287d88a1baa12f5e3ffa86f775f3cfc2864156e8776f009dfc84763c1ae47ca327923750877ac5073cc4e87a342e9621555ec8f227f1c31a08a798e1f859ec2e64048a653f28fe246e51fd5f2a51a5a32d52364990a5136b43a022a06287e14819342e1629514e3887f542ca4b20c018f023f9024d347a651f4a8cca2388eca84fe51b966ab3f3c54b2595a0c45fba3522dd3e2e8a460500481812230b753f8dfcc7fa9e2867c02f9c335b4cef847c5e647001a4ed99431438b72d5e808a0d40e225f14a5bc0a1fc12aabba078b7babda1ef976d0f55228f5e40dc3af0eba86e7c1721ef95158de4c79967ca278a1221ef1bf83a071d8f0a3d03b55f16eb63b6e8235db11a09daa3f4aa78f83e047817599649195ba7c2ee68d0d9d29ca8f2241aafe280f90f72d86647fd4357f7feecc8e50a2eb1f45eb8f8a819f1aa90681714f187a7565a44b991da451d144779e238b8a3134af3f48944f32748f5c934973ac3d5909c52d921dd475ea3b8810519ec361fd8ffeeb36db5faba173c37e0471381145c47a0779237122772ded7c140955f956453e6f7c7aa647383981ede9c4fc763de29ce888ac2ae9e9b43ed03ca236b24efceb20403c0ccfd7c8e23769785a23902c36d0891b0781d9)

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x1f5522979653564d1b1c20939492959151258f248e4f548d4e1e4c8b8c8a9089231d8752504b21858684835788828117, 0x5040887090686850203078382018481, 0x203070605850484830086828101, 0x70605850484038382028101⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P13

namespace W402.LongestPath.Adaptive.P14

private def page (i : Nat) : Nat :=
  (if i < 2 then (if i < 1 then 0xbcfdda3713fb85c9b776f014a67662b816a6241e1e739be1ea13b7475d7b616274ed7d33fa66b46f1e53111e1bafe868b7091aed3b97c7e82cf5988c32d3cb7bda73c44d42d182a6b7799c2a784f242f4eb8e5b527f28c5b5e06227190e44b18af3d3547784c20c23cfb42ac0bb99d285996774f7866e5dd13b131c1e377ba273ca81775ba27b292783c33a26344f29e4873277fa80ef5216ebca2e91dd9a98ef33aa175f2e834668f374ecc20f672d47a4e6ae38ac778f66e8c200621bac263b4f1ca5da05eb94693afc62b4c764ae2b550af447a153be6daeb6408779ceb34794e264f704aeed08142565c273cdeb46b216a4670e799b519e1d4782d44308993c3d90de3615c966df1710f4b8103b65d9c1282a780684bc86de21333a607c61337e67007ce789a30c7d55354f29cec24170cbe1c1793a9129b67ae71a9097372383a4d72dc091e2557c8f768a20e0f8e529a9c4e75bd2571d2a55de4640e9e5cdc514a93d3a9ae67d37a979c7469b24a1677c2d436cfe3ce0d73b48b87f6b20b33379ac636bfb9ce1eaed1e479ec440a9aecfce69a898373c39d3ca722785deb98b12071873bb163e637d7f2969a5cc368f21d40c7538d4b8d26ccd164837bd7bb9443133a6e92ffbd839de36d839dc3ecd5b97126c34cb867137678726147290d261b9dea7a0b763ed62eb9cea6e8aac183a39426a7535d6f7de6a6da7bbd else 0x74e4a30a22313d11c9efb9d984e463729aedf920e60eab12917c8a1d21b3246d313f81c9d7bffdf7cbe23d37bcd91e66ed89290fc21394dd04e5d7fb93783e1663988961e697c4f3337e713c3fa2d763edfe2c3786f993ffb94b0fd68368bf764fc44faab081b1de9f98e2e924cf13c1a540fa934c94a39f84a18bca63bebc4dc4fe4959f1f31b3f7982f4c192fd0d12882028c79e5bee9bedd95212f2e459f11381431f70f4ff496813847e14423e7ef9f6f1c4e579c29da03cff27bf89640843aaa2423978e8dd70f4ff4924170c8dfeff9fdfa01e1175013d16675abb382f1c2f1c4fee12c9c45d9cd02ca1be4730d1e8313c74dfa3a57afcc00142fc443689133dc943732776a87c04938dde7be8f2d1128eeac9040347a3c33693eb60e97bb192b029911291227d3df60ea3835dc1688afff55846581eecf2b2613d36c4557918422c2fac88f571072f0b8685c48b743ce4108f65658db7068f2d96a4dfd763047dd9954e9810968eb075e213e3a5a7124c603d32758809cfe6085ac56d7b2cbb90562031183c6f8d4bcc966d4f7dbbddf675edb66dae6cdb1c5613a47dec1c868bed80dfd8f9ccbeb2dd73d8da649b93619ff098899142a6a95d778ece12522df34c6fa7f1d665dfa7b7d59eb971b67899bab22ec35cd6842b2ff3cc34e1cacbbe4f9536d7b7a1aa5e6b2fe631e73411e370f571987cb812070acc897d) else (if i < 3 then 0x4510fa89de8d1979fe06e9c17a8f983d62cc8653aacb32953aaa2c1e95115853718f3b796e3519c15a32d58da97c62ea9bcb360d025b0a410620938f689269932e39c2e797caa3b1f8f893f5e23b2a6586e5c1d8b16e48c54740ea23e49f8f225d8f8a1ed857b66d8edd8915368846a5253502f946ee45f53e7e0c8f1be14985e14e14d7f85d242a36f1cc76fb507ff2a707037fea41047fb65eab882c78dca00795c853b115cb7a8c1454584fc57714b1e50a547ec447564f6d6f8b32f220d826f6d41cf1bd9e668c916d356ff0c12fdecac930871393bc75cb0fb26f6d1fd78f8ac1474fb4be2d21fdeb369e27d2443eb02524a3aa8d34e4098cc87cc07b3606481e6263a56cf9920d263c8aed0d328840b081adffe579bd06fb2446876b315f66d51a51e7f3837282053858eba9c3696e343f54c3304cf7204f903e5ea14676fd20c069546ed3b49f08fd042c0dfe93e737680a9adc254f908694ce879da1891e7dcfaf4ed0fe2e40cb658be6feb0187922c9dd19e9033fd909c019cffbfe9ffc46a5d90bcdc863194680ccf0f73e2eccaf0e62cb6959e0d407f98e1f04ecf13b29a3df89d103baf5d193e76d1030321499ef919c1ec343f73ddae008129d06011b438dc94732b1933a7aefa1cb47d6b571b7a5582fefc474503a7f7623d6c33a75c8eb3098aa17f333cc0a26044b97907a1444a8873024dcecbfc7ee64a0 else (if i < 4 then 0x1f0518c919792a5653f8937d15668b87a9c64c15a9d4700a47efc54179c8249a3c7a33c2544ca6881d3b9cda04d5267ed988700a7e0a4e069f60108810de1bc20ba2ca91773d0521c523f0a349c55f6a8d359cca4d4853c8b178672a3e9c22761a315429194b4e8453f0527031f41e8ca8b4941a4e917ad570aa0a8a1e89e5c8bb9eb210f1918f3196229c82926aa39561042e0c07c52352244f2305a4521046a047a1c1c079e0a25230158ea2ee55d128820da74817a348177904fe0fe57ff641a828e89f967fda89ca41f8ee282213d2e30aa8f8889fb69ddefad1cb503982a7272d6479f46114a4d848117850f83eb894ba9634ee536d9fea54ba0fa024effae223bdc7fa2a9154d147afcaf9b0ee63c3a9e061c32916bea5c817d383e26336d6a0a05cf0cd875309e2a3f7d6700a7be7865301f2a59a263e9cca902fedc22d46bef4bc8d3e9c4a939ed68f4c14528f209c82e9ade1d46adac87cd0469018435284532b655b691e69ef41eb08a7de70ea256ce47b7ce0f15ebdf66a3c72b70da75ab846104e6118cafdd1702a97dc6938956a3582702ae830cc0e5d9ea9a9aa3c9a7c7ebd59bcb8631da7c5478af49936d45ddaea2c0d759586bfc7e0b891232cb6931bc468a9c296db788768f0e1143c43ab57686ca91b0468d1c212e87187a222f3f4ec9567fd7da8d17d83fa108833787046b8d976670da7566b464a38 else 0xa0238412791ef1)))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x4d1c994e26561b974c969895255422579392949120238f1d1e51218d8e8c908b524b8924535088871f4f8555868483588a828117, 0x402088887090a0786850503830682018481, 0x607058604858402030083828101, 0x60705858404028382038101⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P14

namespace W402.LongestPath.Adaptive.P15

private def page (i : Nat) : Nat :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0xd2e3872d3dfd6bfbffb5058dc0de9ebcef789c2bbb9046de399f92737c9d3129d91af82209526712ed1c26d9de8e22923650063268df26d1d904f2498c6463982d8946b04462e06fd3af8152a64c16da094ccbccbfad0db292e8f75976fcbad85ab1ed8d14c3ec3618daf9c972bbd23765680742d07ea938534e85a04d160c35f0a4cc488dbf4d7aa945d880ec4b7b9b90aa2be4f7b6ea0091e81b2c6fc1f173116b3c9d6f87945b9a8e70ca64659696b2b32d53f37b6957c29c9adfdbc69ba6f824f825011349685a2eb9409d9d69ef472bd005eaec4ce2f3161e3fb5f0f47d1fb6b8edfdbeabfbdd4fdbd9099884091a3f6c29d3674c8f85e9c3969cdddf77b5afa0ce3b9d21efbc328e4f02b3f5c379380d3451eb301f0e868637ccd66d4927cb8c89202477d25fe8ba2624fa6ab8268c14cb84e693433ae964297569a505430d3c69bc75d2cbb8616f7e6ffcabd9be40ac93e8d32c6fc9894e7a7cc15b176b7cef97138519cf0bf38bcc3a4dc74cbae1259dacd4a58d0ffd0b6b4b026e9f001b952c80937869097853f37ba913e6b4f9a1f50b6b4bd33f6f38e1c150adf07868301466af5043a633cca4fceb090f49f8fea164dc7f683bf03f94900f4e7c52c64f2d3e7ddfa72d38e1d9fb7dcf9bbadffd8b179cdc63e149363b0153373f6df5294edf9c1e7febc396b7dddf77f5a3f57b6afeddaf861a4dcbd6b9aab8b8 else 0x35669248c21dcb84392486f40ce816ea27909fb3444bfd701619089f25524ea5f2ce929f32e59d25face4461060a2d4d3f7c96687468feae05423a4b34a59fce12296f8cf898186c89d0f6ab6171403f9e250c76ec334c0df22cb1c7a674b341273b75f0dc906df8db66142094bf5908c78b4e6dfa8434343fc2b10320d1792c8ea531fa2924a0e93c016e07a45708c2e6dbb606a2a5ff794b8effde04705762c77cea4aeca83f6313c25c807b91f454691150b635fce94f14b301c31fa301c3ffea64d348249ee66fb32c40d696f4b7356fd6bc79fa7d96644542f99b7d9b0845374b6d1c1302ac590c44a47f52db6cc4644584af6f6b96d4e4efe7c84e8d8830fb7e310f11e3108926c7fc6ddad229ba2d89f77bcd4aa92ad1f4eab6c100a642b885488f5b04c0eff12abd1fdb3000a47efa9f0ae18491de00b542f08599a8ff1111f601f46f85fc1ee35003643e39b41db6e8f8c1f19f1ba96d5e0b5134741bf310d590f71df5ac08f264db46ddf097930d13f1b591b525d469f863b390f8d766916f074b646d49ff9431fcfd7e39fd12de8bfcc7faa47f1b7b910dfe68fffba67952fefdc487acfc96f0259b5cd1c9922dbf25e4c39637bf27fb6ab71fed36f2a49c4582931c3f6c79cb5bdff77bd4fd7efadf2ae153a293e5721a5ebfc7a3d3fe7dcb63b63c7ccddc90a7ec7fde82931d3fb4beeff7a8fbf6fb96d37676) else (if i < 3 then 0xde64a74f5190a90ea06500ece35d7f04ebdaae75db5ed9b56d5b37bb6507ecec944dda7b874a168a7d264338cde72d387eda7ac8fbf6afb6d98d374beadfcbdba117b71ddad25541afeb51684be59991c650621a5ae94df9317495cb29fd97f2d9843174e61837c095f45ed3647a9fb7358bf980f9841213b157d8c7893c36dc958f79398ed90d65f1e52865de46913c481e73cd6510849980efd3b184ec17f694769bed5fa3a828c0d22f50b8f284b43b9a6014e0fb5df2d8683821134d45b2a71ef1d9dfa242c1f664693c16d509b54d48da1d4bf227df6f92c746c3099968d6c89e2d62b8cf7e4d93adfba7dc17b6b2f5402edd3afffaec86e63fcba956d8d394da3ce1787268fe33651a9db6b4c5cd7fb4d367ca94b9dfda428bc786e63fc7343a6e718b5bdefc473b7d8ee398fbda9a8a1512f96a02d601b9265c8a7d1679f8c7388b7ccc4552b7209d9028859672811cdade1a9b9be34aa46dff85ffb8a300ffb6e30c9438d2f19bcc76a4c92486348110dbc614c37c222f27df3b7e84659dc5be6dfe4e65f1193a23cad2e4b2bf7dc4d2f68ebc9c1c43fe5613e2c83354b2d4e63847aa26c46950e4ef6d33fcdbfe1bff8d7706544dc08214dfbb9a901e25b0d8769114cbc9f68ebcd5b11d5b2649249b6c836ef8c71bbfd3a50d3ad9913252c39f6c5bfc4e588e684bac124a926d0d7f34198d7e3e8a8440998066a9 else (if i < 4 then 0x64cd737b661e1af6aa05f5b2f00587f7dab87f820f167cfece099f5a7312dccbe3fce112bf4e5ed8e2939fbef7f9d2169cf0ec69db3f37fd6a710e5fd3a74fc3f407147837df3b133339acfc91de23be2c0db333b4f7cff7d8c4180a6b019c9e643a3461768c0c89477f527cbc425661beebb434efd10ab490ad97bfeba49b17b79c896169a5cf56e97dbee0a4276c52ca1e0b5fcc64a1ec3e5f7cd48f2d62fa0ccc9eb654e2f77d3f2a7c7de6962142a351e1dbfd6a9a2f86c843083de705276bd2581689227d10c921bdf88b4e7e12580209207bcf9734e12c9bede22f3feac796323d36668f5b20cb637edff76339c47072d8338c4623f1bddaee578bbfb4091b79d420f12978df7eb5fcb1c5fd42dabaffc5673afdc5d167ded4b49ce71c27cc18178b1356a010286e4a8452b130181a6c40d8042446a9589930c230cf300b61509037a562b3b8280153128b47c424c11a21a14a4d1970354a3dc2748840bc53e9b1714f75d9377c880081a70aeb53f5592b0fd83749a9e5e8209e4e0ed82f72bf9375a94227a901fb387dda7e84c5550a6a7d01fbae4ff0359d80b82fb2bff25961fd9566eccc4f097c9d64a1ffea5ef1fd6b6b15ee5dac94b682fa7862dbc152a6185b3ca4a8277da0c46dab14e1ef6a05fed2fbed4c5ab8ad4253def7a74b316c487c01d6a70178321e4b761660ae0268b78f805872980dd103d0f4d5 else 0x403c1d3df97986cf758bb1cc82d5b9db1c1b2caf0402627f87b5f89cbbeae4cb1fdc8dfbea5fff3d27dd8f35e2bfd775b2330f96b34508f72ee659382056c3feb8da6fbde47b397e5ce58dbf1c89b924ade9976f76e835ef06a2195575afed3a3d62cf4b5b2ed4833009f0edb48e8c789d17b7bc612cea818613bedd37ad5322fa6d1e3288318285c52bcd2d6810ef8781a9d8419c2e954288330baa75e2adc72306260a6d29f606c3a67f4fc3d6c11f803a639ee0a32f0eabbc2412020507d8171885908003ccf087e189d822648f647422ddefcb66795be2a596f2506a04609a827c9152b6215a4af77e3cd705f87ce4e548290900f9689497206d97a41600a6f3938447c697cef638d718d174a1514c0b0cd7b0209e45953d13248365abd3e1307bff3df75afdf15223229dccc3ce9450e745f8fbe2249ae7755889642a2da5352fb5b49262248ea942679e75d87fc7ff39ce35404a8f93bcc7f67e743a49d6cf5b6530c7e32a77df9efbef39e9fe93ee352f62c8dfdf3827553ec21b5b0cceb13e0512831b3cc2559a7fdfbb102f6dc1c94e4f7f3fefeb759cc3ea6f98ddbc0966f23827f7b061f97b8ff116ba69c2399abfd477ec49067f6ff02f6e4939b32ff4cccdff719ae7c184340fa38566dab44a498473dec3e119dcde853e5ff5a3fd1fe7307ddb81c73921cf4b2d387dcf095f687b9c3f9aeac76192ce4b4ed2))) else (if i < 7 then (if i < 6 then 0x5f2d5ec89e87fe9e99ac9347fe2095d3b51ce6fb9e2a3c98af530d0060cfe5ce72322c278ff7dc9e0e3d57556779ad9f90e4f04acd8b54873f9afbf61a3b53e8730d2fdfcf3cfc2ef217ae77f18c76974a98f0e611b3cbe030cdcb394cf8be535d3ca02e5a7bad058970ce43e822fde58bfc7b909c94dff712415daee000cf96747bcdc3e382e37a3d4c6971adcff357a33c4e65aec1954e70b57c30bbe85b3df12d9ed35b84370f768ba05b0b9de679785b705b9cf0ed3dad2d58486dc5314cd251648bc757d8f21abb543c742d702d9f2fb53de410ad4a56ebb19d56d5492d39fdfaf1c0b4ca1fc7df5ce673c97764b454be958816ed9d46410b40ab40b133e77ad68b679178f4c7c3cd82f948c70d99a5064ee37968595e2f655efee44da2ede381646164f97c618bdb1e0bdfeef3a97b38ca58c1c99b3f6d459f9f473e98b6e9e36161416189bfb8652768f69e2f6576f1973551a326a95ff52aedabf864273cfe84796068f058aec1ab782bd5a67665382c7c6a8a4357fa89335772aeb8281cac163049530c0e10700a4a9be224af44082b50020b8f0aa398643d8e4a1273d5e912b70eab98619863588152a38029ee55be1e76b70ab843d21f462305b5d9b71e57db7946c5fa917975a2fed8bf0bb5ab4cfd51d29e873dd68a8436c70e0b85c2a798db81c85d1c3e5ed6f034cff098e1ae5893f1054ea7f3e63abd400e else 0xb572079ae2c14c9954a6a8fe78182a00a690f8d27929d42584731e760a7158ca5ff3c124fabe37196605bc919c94adcdb396944a4a2aa6a0d674a4ce534d0a9f6d9ab303523a9fd7bc178f227f2f1d45bfe16e140f17056854e4c30a6acd0793728b45f1c0509c5b2874be359d8982cdc8a0e86944a9291fcc6efa78e827a0a190a1c45f78b2a34e4f6a3ccc13e4c141ede818141cc73019c7c570924822c34117f87be04478b40e688db3b75960491d961ae58abfe01255d22295892f6e52ca6a1b3509251962df4326d600bd3b82a024147b5e74e72b3ad390e72a311d8c0c66494061dfa325f2a1b575c84ab00431c3428afbde2a9119adf1121c2ef5c426735faeb43acb89f7ff3ec5c05f68afc33cffcbdd8824098283249c9301995023416b708b04fbeebf2ecc407c5ec3bc972f385df99e7cff3ce74df13137e5e3618e60d7ac4a4b4533f73d36226d5a3112c5634f66c41b9511e0c88877630473b325f5be883cc08a8d139933012d82e9efe4631c603d698a287f7180b5de69e444c490187f8180f57cd3091efb33e26be263eea9111f0f3e04ed8d1d023ac44ef3dd38c09a5f48407d2beab3aff6e9f744892ace7ff593c72aa4f7e6218488258112fb561d84481c046a830824112c1d06d1f261320033dc04114e8208298220dd2f07828739882805225df070bce6a1800001b19f820b2088fff55e74baf9b2da) else (if i < 8 then 0x65c006635716acca9540fc5931a8f657007357162ec79549fc98603c146019c3d3eeca2292f8c75716a9246e5716e02b0b707d6b25bec5dc882fecc75d598412ff8eb710e32b8b60e26f0b114ffce4d816f9ca22aca8af1d9e0dd1beb7d846b65859406c81af2c0440600ba62db6255616d05aebca6285b5d2e86a7d7165013317522ba4a8c5f7bdc6c22809c657163c282d9f92962484b460dac64c142b0b082d9582d60a68ad76208d7cd6175716307bde8a6546a287b8b220bd3cc02c9f2b8bbfb48d6d123ca42c952b8bd508a8590a81c82a953b12dffb81c712a30c7871acd70590f8f1c713238bf58a808c513131a4bb5d59b41c168f950516567430b74783571a1ef7314cebe9ca22c5af78ac2c90af82263c58db7eea247a937a55af70578650bb52c7ea3816ae2c04d62fd4d5b6e653ae2c60fa7193b592184bda2afcc51115030c338c7d6f5a2593b811571659a0674593b3aa840fa3f96fa3f83c578df842d9ca537fcc7d647836571636f1aaf1074e57ad94ab98bb6366dc1745e28855ef6015ddf75a5550896327ab1c044fa80a8905ef8d0e0b70a46acd08c4bdebbed7a9e24bfc2dc11726c6e915259f3abc22362a47a9503e15f2e76f1557b81cd5ab51a9dc0acf575e4bad681d2a94a15aa950798d41054e5011802a9bb16fd5a7d2f1293f73a155bcef49c683558139358eaa0017a7c8839b623d152b36 else (if i < 9 then 0x63d25aa46e6545a960956a96505716f8a9b87d2c58598095c0a942332043600484e14756161825500c2844af2cf8047b2c7a10f0a8d50327be60014c02930a7d0a574984af2c98be746591822452b2100eb1b2002381438556009cc098ea90505716ec71d595454789e8897c65915fc4a8cfb36700ef189e39f1f30a5616a823dad7ae2cb2261ed814ac044fc2b511349dbe746591225391130f6504c0140c014942242a2ea5fa22b8e3aab6081ebbb220098b20c9473c44291494327f44140126a52d29cd89c88fb9752878375fca948d2222fca58dfa2f391e955f02535f280f121e9ffa610570081e6c0860013694d28b225a146f888f8714f54413a2fd51a2f0209e1c447adbd7fa503c2028dc81c209014dd397da2052168a070a051dc0420928aa1b503d28aa71550b8ac7ca02a3517001cd406909845e59e4c7ce15349d00fe61a512e06f7765c192ff62090478b80728b207b2b2c0fd823cb8c30077f0e06e7eb1eff97037e2f984bf70ec2b9174ff76ae284891315276df88f11744bae7c96d0339ef955f04515f2ccf071e947a68c43f2978ac2cf00ca8d36be36e4ef1817565a1129cce1f2b0bfd566c125f599c53d3beeaf7caf454a6223e9e4862625c8e77f144d25d3cdf0b7775b3c33d35bbc0c9ae40a8152ce18bc3e16fbfbdab1293c49142ca9545f853094900859591783c1189ec5b69427755f988b8a9 else 0xc05bf346792e7a24f0cae161aba74cfcc702))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x1f529b5856259a9955201c515027969597949893241e1b549023918f4e4d218d8e8c928b574b53892688871d4f4c8522868483598a828117, 0x302890601880a088786040584070b0983828581, 0x48702070806850584038386828101, 0x103070806850584830402828681⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P15

namespace W402.LongestPath.Adaptive.P16

private def page (i : Nat) : Nat :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0x93b98424c826666c87d8c484cd90888f26674662512e72af4b6dbe506f1e5e7e84957695032de8c767d062c9c2675098ef10b80af91de256980385fcf920b43d3501e81c28844d0d30009415c27c87e64061b8cd1ce80e0a740e94863b23c8b8d23950a81f56a2b0a2df692adc9a185458b7700ed4f20e51a0e8ab772000c382f8d0f64a8f5dc063e1bf33ae34f35856a85db5332e0d58a1af3c16ea58624953fbd5de0562186b6c2a6c021ee1bdce23ec0145aff4ce6e5af282f4e8f1878e8f5e2dd2aff40579aef44239969d5a2a52cab9d20bf563d70e2516091ae39aea955e87092a56d12bdddc193d3eccba434c15e62fa91d3d1efe05e9d01b49bcf3152fd23f0ab0317a3cb62c8e668f057917f46f3a7a3cfce52f480f2595fd2ad1e30172bcf868715ce9855cd4e9577a41722c3bb5804829439b2bddecb1900f4880ed50529213296528b9cc5466d4e57f94952e3fb03bfceb3ac51254cbed6f46acac7c9f9095e6af58ade9774e6676522887b6bfd565fda184b21fed5bf8ad2ecc139260396a871262094a4a194b48926cca109b393663223e4a8049cc648612ef1d27c4b9c428f53f63b1315dd05392643d56cb8e25cbaaac23b22412bfc884045899b5641644e6582bb3c8f0909912f151224c62c06628f1de310652ecf2472abfff579bb158cb712ef4847af1724c437d95d512ce5aba50f40befb1707be7ce else (if i < 2 then 0x577ca11f4b2e09d9cfd22cbee2e75d7cb48feff3e3dd7f9defb2fa347fc3607fc63ce6d70be50d2ff7c650f6a3bdff38bc304f484c7292603bb558a494a94d197373cc1fed3abff0021f13342139c9b00cdba9a50152ca5422129129e7142381e0cb3f4dd7fd9a4c57e6fdc23d21adfdf24e71a35b4eff04b891ae498e65a7d69c9152ce7c654a796dbf3687b2b11fe6c0bb1f919844588aed509a33299152a636e59c6257e651fcbf3f69ffe63a9e9128cbb23ccb503b949c64989432223149b2f946acf54577ffb72f923f3e0b1d65ffef4beedf0cfa75ff7cfffce9f5fdc31b87a878150e54f357417ca32ff38579f7c492a539e07a21dcd8b03404b4a2d01a5fd1bf00c410cb0af397f9ebb55cdfcdb7a16c29f2f542f89c8a252009d9a2bbf6e222cb98367fbdfe13ec01eb4e4986bd9117ac72cb29e58cf543c91f3e5ce9f1c355dc3cfcd6f098b73146c3dffcf5468f2f28df7437f050a7bbe245fae8f174418e25203b3429e5bc0e2fe42312643b968ca424261126a50c2594b9d257715a7497dffc75f3e6e16f1e5ed75116a56abeaebfcd92b536df2767e62bf95356917e67d8cc88417d4176283f3eb45daa6bff545249653f5a292cd5e60b7942122c47ed50422c414929630949924d196233c7664cc44709309999cc50e2bde384389719a5fe672c36a6eb784e822c44e5a89d4b90e5598492619667124b8631 else 0xd4f677ce81d84fbc0a3cac7739809dcc86aec44c1d0f4984050cfb9d6cdf637db29955db3ac6c7f1e18d473e242456b9ccb131f65f63d0c25206db119dfd3dc5b25ccc5e8d49285078dfdd210a844ea7b00e00761040630cc03ea71006c432dd8664b20851904309cc969a8408f9210421ea304da2d88e80313a6287225324948551b75cf7734989a6862dd22d47feb54c16622d0cc1428cbf8f75017b9f8a31eaa3f3a6d8c3572a866e1f6f8384c27c374662d32b3ebe5ee8d7da28fa3d73312d11b1f3580cbf964be5072c2751eef5c27b77693f1c433f8ec54ca1bc338829b5eba7b265944f28735d6432857c4232b25393ef47f95562318f6719138ab98e594ca196fc09ebaef4e7fba11aa720efeb75deb8b3ae4d700a7942309394ec504015b3518c947282b21bac66069d7f8a9bbacef7688533e9506a53908b2b0c8c0189b01d4a4e42789052c612d29af9f1513e3a0f0894d5cf24ea21a8a9fb50e3cc82d1caf06e2c8732e4a176bf98e8403f202149c94e2d1629e58cc17c8cc1bc4f9beb788245588ced5002922048a8ef47893b877a91df97b873919dbb7891818d7ce759c5f4b919b8de7fbc20bfada2556b32b92ad6a20bf1489568d1efb7be77c629ffef7777878455d80f6587bac286f078217f58153b9abde2fd17fab5368afe59e0d82cbee2b1a46e1cea1f857edffc782d6ffe4a5ff8c30bef9b5ef1fe)) else (if i < 5 then (if i < 4 then 0x5fade4a28709ce53d3e4b5adcfded5a9d2dfbab4d5dec6b65de91139fd7d3ad8e11fedfffb74b0f1a37587ba9aa1ad7afdd568f87f67cc9a99b2cc60e1727b1b3b97d5c568c67f6adb186ffdeb50ab73a5bfaefca2cfddd036d557fe621ce3ff552b9558f6a3d0fa21e55f8f98d5793db54df5629b83f1ffa2154b2e09d98f42eb87947f9d1dcb0c76c21bda7e1d6415577a2e96e9f6632f6f69a61b6ff991eeb34a8f49dc506aef9bae84a96dcbaf656cb9e2f5f86385a7ede5e94d6dbfb6fc681fb3e915e1add91381f82149d35f51cd69adc11499149dd8073055d1d09ab32336a135a7f10a871052efc089d019426b4e810f8de1ac393b0486f0af386b4e9d6b43a260a21511b55e1e5a737668cda9fca1843567c7404c2d7ef45f11d69c3a8c93d00244212f98a8faf21dbce6142f1c08bbcdbf2278cd290e01fbefe808fd5784d69c4a98b5606746642ad07f455873eaba2fd80ead398570e72062f85f115a73aae2436bcec641c4fe2b426b4ea18e258b405873764144d68087d902f25f11d69cbabf19606393621bc0863ab9e65454ff6f45baf5fd113bf24ae304544c6c5e18e660aa22d79ccaad8d88ee52bb70877e4aaddeb19f92ea1df929e443db518fed01731085bf119de5d591dfb99dee90dc840845fd0776ba6beddff19c58a036dcb5debf233a95500b989dced1b4a6ae77980301989aea9d7320dfcac3 else 0x013625023aec18e6384ffe8827ec97950cb6f575fcf9412b8a62193f8143415775d647cc8a47bc1d61bdf5a83e90581e28ffb4815894811006fa2ce33d6263fa736682c0c64c806b408de9cf18ebd016c752c7f0bb1501146b007dadd277ec7b9f65ffe56b63c7efb3e37116cbf85036e821ceefaa0eee88dfb962d9d1561c1f172e5af4ad3ecf4a0ffb29f9096d8bf0ce153f53dba08c1185bb984efe1645ca8298aafadb773e60294c1d7f59a5b25fcdfc687cb8e80f9d71689b0f565cf1a96c99daa3c12df7bc4a0f65d38f06a7f71ad3fb5e67cba94fbdeec792cb7e34f3a61f0d0e568cb125f457d873ac842b46a8c44ffa5e1584ba96f657e354f2889cfe3e3d150e68eb702a87bf753a65094e25df7141a916c00fefa3fd7f9f9e99005402e1e8a632c60b04fcb90db637f66fb5a958a14d250fe038076e6c7622b02945ea0175fd8caaf53b136a6640810a20a29a4a3e4e3ff0e734d8786c7a689bea2bff4ebdc0ba8e259658f6ab3d763d7c0d76f26b7c797a392799ff1aa7c1c697c775711aece41b04fb68f0c32f9e4da7c1ca38233d16b7c9e9b5f9abd1ff58bcdce9b51c475888aaeb6f84d5e698e048fe96bd1afd85173fc667c6fcd7f206e1b5bf083d3e9454b6f0e2c7787b17fd83f03a8f484852b2530b8994a2c58558a67f1aa4e134d8985fcdb1875841409250ec0af6c7a4aa69845b9dd6b74e7f584d) else (if i < 6 then 0x7c3e7f5f1879b984d9ab3c6595a22648d9fb42126451c67b9747ec19eb6cee3ef0eedb53f63e5e45f81dc666f60ecdd31cc3fef91fcb0b25c7d24c4aef2f9610cbb1197b5f884def2f22210931f18588ec50f813c98f02ef3f8bc3187e15877c3bfd1ffa2eee4b475888ca563dec6b26ac36fffedeb247eb8eb089152bc88f7dbce5e95bfb7f7f6f28dea39cde570a4fef2bd518b3e03f16f28fb57c69fc58b9a752d79dd7d9571bf254fb44329d3870691cfee88f859f174b9885a9c040662e90de5f42122c4285aa9c60c6de9764d908a6f71761312a1e109f25c5a2019909cb056628f1de31f07d0f4466976c0105beef51226cc6a2f717900480ce6afbb5fbe6e67d34ea7db3b3fbb8d534ea7d22f517799903af3acc0b488cca550140fe25d3aff04b8abe8ce458960ab052afd06b767f092af0cabba6e80bb23c1575255d62169281a45c21d77c210db8f2adf92a0d25de3b46ec7b21120389b45eb48ad8f72829366351f42524c78ab168acb67fef9bdd1f8dd8f72ef3f5be6895ac68c43e51f485aa4c654e54887defd87efca6eef3ff84657ffef7e3bf123ee67d0e61eefbe37df09fb5ef908721e67d1ef7679fffd4c7079fc817f1962b32dfb519fec19f79d4fbfc3b34cfdf17ec8c9560c6b02e60a7933b61c78e615f611b83894ff8853d54ac58bcb00d602e837d88880d7b2c98114245e896a2c85ca21f14d3 else 0xbc5824a6a2e9be503014cc5edc3725ba4ff40fe080a01f79b94808257b5f2a09c12c303fbb6f72de27f227d89c069496707c07d42cf91d703fcd12e501f7c3e646b2070cdc88fb809911f6f2e5752417ed4bfa00ceb43285c948078356fdef976b250459e72460f675fd8a853d0bcb00a6870658515628903ae471328768b52fe7d0b7df96acc2114b1059b1329929e4e7dbef090c2f3fd8b80a79218437fbba7efe20df0fc0bc104c436db3aff9b7156f5a1fc39a511a12fa2ad5c827032a349859b3ec075bd6b8be9ebfafe4655f8142aec4fe9d547f717c2f7838b178557faf68f205d1f77789e1f91a03161602a8f9213e46c83e7edfc2c0fa637204df5e7b818ff9f59d47bf5f9ebdb606304fa60118036a9e1710f97affdafd57f918c396df8fe1f244fad70ecb381b98c0e17dc8db2b8ebe5754bc6a84ca5631ccafefabaf8d50ef17e6a5ef39c533185b4ac0fedfb717331bd18bc826ca660614d447fd477b2df3e87d417d5e0bff440b8679b57dbc57eb8a9ff78a5a105ed1bc1fef757ebea7035e2809c93029bdbf846424c3268ccd581010bc9779dfbfc1310cef7cfffcff01c17ff3fbc6a5ef397bfea61c5fb1629889bc6fe7d7328ffabe55f8b9f844b0ef73b80abf8471087cdf7c3fde6358439c7d797c7e61c8932285290cf3dee73fac7f5e0cf387dd0b735e6852cade174a42e667f74dcefb5213e31fc3))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x4c9fb79f2fd4e5e3210c0218e4fd4524276916a472d48cbd2fc6281fa1a6f71712d1f08282b662d2f06a824289f750571214a3de2751048188a007acf2a3de3761cb07a2fe1212103a96a8cf477dfefcbed6c3c7830b841648f48524c382549a95afb2acd9fda5598e95ac52ac29fa022c5489c469409bb30c2aa99c05944a988a77e11501c5887daf4482014a524fa87754b367f223f611470045a80435950380445f98a55894d179f69c6120dddd0f1053b61dfdc02898a5bbf8019a414cd86b50531f791e76e2cf3af3017b958f56e483b61eeaaddf15d53df43317de1913c18661f9c21e1086c9ce8018b24ac72a15a018b03068614188c1046d402c5c21706d7a28f5c7cb54fdfffcf1ac4f539d2af09b8ae75a6a38a9abf3118037c1fcca7a3a7f847dbcc089cec89be0ac89fe4ffebc3f5ea200fde9a0153151fa41c59be07089092e1d2b59a253c2985059429c06dcecc3c8555a5c55f2e62863515524aa2af2ca8b43525105e6354343f3e209ae28618c595610ae01830ccb40fcfcedc598738b41e0ba07602d53dfcdf35afee4ed1563ec5f111d305f4561f69d71846129ca0000aee4c6c0303c010b6718f6d1f0bef2a3287c55729e99df195ccab0fee133ff995f694792b9005cc9790f69984fc3fb1a03db270c0307311eb11e3e5bff5c49cf4ad9fa7bc3249f63f6838999f0b3834a9e05777e5e1d2d18c09d else 0xc7548e55e846215628dcc8bfb9be9f9a8d6294e87af62d7d0fabc53ede8a37951a15eaa54ca3e44b3c8c462bb0a9d0c85cd0d1196939686e335a8dcdc2b38519adf82c282d0ae67d2df3cce6c27fb18fd75c62149aec7518f9cfadf8429d177b014618eb58f122a6110dafbd28decd7b739d5bd3979a8b86e90be5f2d016812d02edbea93d4e619887b2086411e77da1cd988709cfdf6319b319ecfef605fe7c0f0219614e2a2a032ea8a872e731c714451d2cfc06f350148128f2fe62894982c5d98cc8ac80fdbf10da250757134d7f517f23db03fbdfbf10f0bf195c2e258a0564ff1dc474faffe66fdf98477ddf2a7c7962c5cad364009a0b7fde2abc1aefefd05e9e1875d05ce73c0844088864ef4b6d7e76dfe4bc4fec2e1f82bdf021108cffbe30221eaa4b6fe87287c0da1cea5029640e1d020bf2891c32186b1d3c8043f886bcbf5c5242786d43093663ef73e8ba86a6f7978a984711beb0c3a82be70cbdcb72cc10f8d0ee5fd531642e8d61284fa55b3dec132c5fa8b7c50b65ce96d3856af3efafb68f075a68032ae4ac51b150a57ecbd00a15dea72113e9316318b14ea750412e7df30bcf8fe72d4f6faffd538b13e2bddaabaa14966afbbe9043124ab30e7fad1ca100ab2b5f7daf1810a1c71cb8ddf158b0c32284ec1599b7afebe7b53b9e7e1c2fca75e141cb0bef2b390f7210e220d9fb62c9650e7fcb0b1b) else (if i < 10 then 0x7d65f2c783bf847e89f3be505c056b923e069d8ea1d9a1b1e8a212280230df7397e23c70ac4ba0d4a557e952b313d076e4ad8561ddb8d48fd8eb90ee5b8afc80dc0d0caa9b99cb964a4bceabf535ac6809d092662f48394b80d52cf523763a9a4b96223e208c258d5d588f58c3d233a860e915b0545a66f0e3ed4ab11f3870a52c0bb2badf71b312f467d887c1cbb5c46e260ca8d19702018f818033672a9dbe180878fd532b544aca34faa220e0cfb1290df6f5356ff98aeb2ca54afefa202969b8a258b8d4a354f9fafa83a21464f57db4efb3588536ac36e7fe0028d94f3f16ce4834dca965fbf3a2f314aa8a84a8d64527d1751e6741c0f3cb8eb03fd8f1f123a04941578e26a133229342022ca8e60f3314fbf2c025614b42ecc3b4856520b82b29c57859b5320a60563d609dd8b33007602d335a92ba3fed4decb136b1bf6e0ec4f4fa8efa917818833017fe538ec4b3d75ac8cb5ec65e5b13f72201981794c16898c9f8af79eb4ca4a8576ae644a4a817ee6113efc460de1b117d9a8fd89bbebdf85a9b16f387710596f7288f0d0f5fd1bcde90f52a0117e6fd720292bd13fed1959d578fde17f5df5f51f6aeaa8f441a62df2ef661c7827aae05d823e3d623d147fdbe96cff78ac0837884f088f3be8064648ae28e62f86342a1188eba28eb287833581ea0233c47bd32d4d35fd4ad7fb4ee040c945d377ffb3e8fbe else 0x61638e0a1b757b5091070507852db83ba8909f98b09de6a0517250747190c13c1861431b048a0d2a84b0210ddaaa35fac13632832aeb7bcff798c5430db6d420fba200ba3c913e865f5ba60bfbc0267ffb8a10c1162a041b7cdf514510ddc27cb18f179c0f54180fb50341021b7220fa792dd385771e10b081d05518e66100db2b15681f5361a70bf5f99e56d889e0e17e8abdeca778fa8bf1541ad03ecbc29efcedfb0cf5a9bbf4a97880e8c23c0f80f8840488aee55005100fdb1304a0eeb2a7570010fcca31bf72cc0b7c097ff0e03ca17e4c7f31ae9cf2044f053ff6bcfe4ffef68dc3c743ef04f281f121fa922cc844e5bc8772b55344121227582c153de88a7a28373decc49f6551a7937ec042c781d58eefe9f23b8373ca557141c0001a066ad63f8c77ecb5c9a9585325639546b09ce3544c28ac2bac090183f9dee114a381ff4bd3d03ce04ec7049fa8ea54857922208472aac79f7775d367d14d98d0d03ce02ec7049788eaac00748a8e552b4c30df339b6236f0e40fb35742c63566384a4b5e95ae7935cf8b4b554d358bcc052a6aaa7cc6b665be300ebccd549a5495523f41ebf98bd2c4c797cf54799efe672cccfd415dc67986e50b54cc24d2aef7c565f6e50c5929d362bd8b07584d6318b8f33aa890c97c28040f38a2f12854f7fdd1f6bf77c698985a6d39f5179258cac71f14a67672184c2696e1d0b5ac)) else (if i < 13 then (if i < 12 then 0xe6366ca6d928e5a231a29a2a454212dd862de7a21f9adbb0255df4e8366c6917786ec316eb01151a81da9ee5b4a7320a1276626ec31676d1224e238d6ec39679d1a591d22f9ad46344ba0d5b26607faae2614ae77b5b8547f05018e177bcf31d508251ad631403bf08b8a3dced8cf6a251eda4565ef4d96dd8f695897d4f64b1dbb0f1e0f6c23ecf5e18e7757716c14f6591bdf09fef5135d86dd85aba0d1b0f96e39d56f47b1dc740060f8fa3dc54346a1c78f887bd9317efa03b1c0e62cc2a84cbb7611b2ca168b6f8a620f3d8862db438c6b18e63f8124ff9366caf06aa6ec3f6fc0c5eae88d8f78cf1446b6c4e620382fbff857cf4f144cb237ab5fdabd92528795d44fbc25f6ec3569288786cc386870849936018c8bbf0e17be6ef5decffdfefdb13871f843ff47f5f8fe1366c217c88c7366ca887f032419612ac26ba0d9b7ecffb3da73ec3ab649e313286d739f40c027fcfcfe0b3049fe5e4dbb0ed4b77c64eb0aec8f7a8a1548b8f21c39e32df7386922e3edbb0255e6daf6fc396ba0d5be52baadeb761f3ee17125905ba0d1b285ea852c498325fd6c537ec366c25250b498c65bc7b8572cb15e29d4256e9366ca554a11a6c58a790f5a0dbb08122852a9fcdf73ea12c801f60a036a1d76dd8da0f89bb4b88f36ec356df79cd11faea0c5bc5d87c4f114a08f88f7ebeb1842e6cc92a1b180942c91f96837d4355 else 0x5a0e7cfadfdc868d395a89b9ed89be62d30b5632ec366cfd7d38ea19b52aadbe4ca800002cb7610b56d641b76103252a2d973ccb6d8be53ea572ceb91464e633b76133614aef77e2af7822f6e170d23b197da31ea5fc2bbedc0d6c09401c6c45bc71d2e8cb01e2e7a47805294029bf58c0fee0f0e6e7998d8730fdc8a97caf2ab661039d04ba0ddb4973ca366cde771b36b82ecb29dbb0614d02dd860d549a74821cc2eb716a7df429d8860d62d2b80ddb084c1a698a91e1245738e50c2d29b82c2938c0e9f99e57a3dbb0197f3c4449c01bc2eb6eea7e896e4a86a2a424b10d1b9024bccdc8481a018a11db24b73695a1d086179cd960d5caf455f821ef366c1dec366cb3652315eea7ad699f14a6246efcf1d022816ab013eb7ee9694a2652b90d1b0f23129466c4254648830f69b28cc6bce8785909c3d2907eef44ec7bc94021899693384948272671c299823cfa2273d18cf63533b577de5cd7cb3c96cb54e23cd112904e3ce284321831ee4ca69097afa41f9568048f6dd8601f8d3a060bc16aefd25dc6ecb9bb18e6dc230c324a1beca124a6e6c3176ec3162a8f421f82c7366c088f8030698695886ec3a6df720353aa429c0a1811d7917e8c571f0caf07215a7b808bb0d782f8e97a8eec85571db83f389423c32b394aac01218a7243f26dd8425fc4008ad2d0b8b36845604599dbb09974a3108bce4a84a8448a50) else (if i < 14 then 0xc17802000403813984129e42b7616bf8c26dd842bd53e87e84c645887f9200b661c3ed84f8816e01fbc1180095287612b761abec1c3b909a16a45427d26dd8f20b31fba3ea41cc939f6701bdf8e967612b5fb90d5ba9732a118b908107ea01edc111f0ac509553fd872fdc862d0439856e45f2c003e304e3015981e5010e002c51f010154e9d9dc13b203c9aeed0fca682050d7da1dbb0e598f87b9687741bb6fcc2ccfea6f5b0e7e58a073efd256c9814609de45627b9d15158a0301d4c803b4551b897afdc862db2c343e74001a1362714a0a8c3f085dbb0851c47748787c5813b01c841bf448e239a13a2c251b133dbb0a14d687f431b9af4366c05d084c059ce4cd4dc868db99d8939bee1416fca366ca8996037aeb684abb6e12a66aa641bb6ead0c663b9cd634d8986beee2fca224e5dc934fa42d5f365525b23bf78657f1f787ee2a18ebf3eb10d1b7e04b066043592e3110d4e470c5e53531e7750d392d39416266c0e1bdbb001462069462e22b9a3a9ecfedeb0cb121ab66103d004f733a79b51b887bec53ede6379884a1f35131ccd703733599f825cbed2c9e0b10d1b5666a432dca54c772853d807862a99500aa2aec317f296421883c7366c1010d818aca6df72fe33451623da9f3e770e690c4c2bf291dbb091962552c188bbe24c628824a664653e731b3693b064e2170f7de2afb81bd8b8231f1e66894f88 else 0x601b36744fb8803030c0212001580b4a956dd8403d615f8042e0597a1bb63ea49e079ec3bc09f1fcc5e3805ef6f4c3b0))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x1f50249d4d289b219c9a274c981d1e4f259697959994225259924b5854908f518e261c1b538c8d8b918a938956572055234e868587845a8388828117, 0xc028a0501890706870b8886030409840a0883828581, 0x588020809078685068404830387828101, 0x103090b0887078606858405830482028881⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P16

namespace W402.LongestPath.Adaptive.P17

private def page (i : Nat) : Nat :=
  (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xe45018597c059e088a07501cf3872726b2524ef2d9d93d3cbc42cf4e38583c3bb3e20efd64b985a9c3315ad8393bb017f1cd0df6cbeb83e1d8ece97a0c97d957db2ffd64fd9b9b9a43d42954216aec765a3b7d21eb34fe73e0c1b4136a44f8144f2b864344f8533c54df26b441a01608fd144f75004b75b8622857e14ff1b08e51d54ff184be5b51d5ce0dc62afc146f333099d48bc5518f34add854bc3d315dd8a6f053fce363941faaf88c3a728d514fa896287cb498461923d49b0d0d793437166bf13dca8f8fd1491fe00616180291e9fa69c5283f5c330b4d6a3034ce7960916dbe37bd70c34fe823556042131a4c2d339cf3c002dbdf50515eb865f85dcf66e162458ce68b87ef858ac5843fb2177bdc7474d2c573e13e861fa0227f808be12716c30f5833cb4c683034ce796a9bef4d871fa689894d626516a616589cf3c002b3f9dea9d1e5c2159802d6d437bacdc22f6b060be3ba30f9c2dc59cc67f6648f74984117eb977a26f3583f43c5d78af9908d4c66a59dec8381c556cce19c67169bf8ca3b9bc7d6ceae1d5819877eb0cce258ac1dd88bf886c6eb9b714cf6661f2cb1f64bff9b598dd5f0ec7e6bb3fbf5da2a5d974f6e6432abb62ac3c062abb838e799c5a6ba3adb3cb6766fedc0ea0cfd6099c5b1583bb017f10d8dd737e398eccd3e5863f64bff9b598dd5f0ec7e6bb32fb65fafadd275f971db7bef else 0xb20e46965e018747577a71ec16a68b07969a8d7b0726b3e8374397b594f2e48b39fdcd4e37d6ea9331d3eadde990f164cf908dad7e1d7130b4aa87283e864a15724748459ed6a70a7ce86ae6408d10da389e540d1c88f94aeb8696210f60a90e573459e331348d700ff2b08e516d423f25c8e3d60ae4097dfbc453d1c7c6eec14085fd02dbc7db0c29105bc463fc0c553b146a918a9fea183f7b548c9f5187eca91131c463ac37a19f3cf15a2190d632113fa189059df00a9f33621d7b07730464e3f78a0fa0e31bd3df317d32f7821e3f3423c3d432e39ca7b6e334ee821ed7a7fa5b15a616188fa9ad0b7a5ce3b71a1af2cc16f4686e0c57696c341f9d3e80c5e8a0f503e88f4e3f34a46ba74feba83769fc0013904696180c8d731eda2ee3876860521359985a6e38e78145b6f9def4866c7cd7c83ea16f5289494d62616089490de73cb0c03664eb6d6c7cd7c8beeb9165860f1cbe172a06537e620ff64847278d9d7e6699090d86c6394f6df3bde9f8611a98d824566661689cf3c4129399cdf74e8da6cb3876fa46f1ffc40b4fbae0f7b7f5d9da19ad7f32f14343a76feca3955a624867371075fab4ba2e9f14ebb72abe02f3898d4c66a59dec8381c556cce19c67169bf8ca3b9bc7d6ceae1d5819877eb0cce25bac1dd88bf886c6eb9bf14df6661f2cb1f64bff9b599dd5f0ec7e6bb3fbf5da2a5d976f7a6a922bf8) else (if i < 3 then 0x18bf9191e1e5f33936fbb48686e7e53cdf3972629105863353dcdd5cf1c44626b0b05bd8acc80a2d0c8d739e18289fd06cbe378dc930da83dddddcb1d5ec1b6d1bc236506078f9ee72e4a795c3a0d1778346f7cdc41b84e4c4c426b2420b538b0de73cb0d06cbe776091d1f56528a9d3fa4d128a1b8a64bb42d3080b5798126a32fa6ed2ba34fb66626788c8c40456644516a6161bce796289d93cb28dc1365d5f26f2dff4d82457c6093a5127f5606291157138f68b4717cf4c6a259dfd6c1a29750dbfd791bc8c357ce88035b3007422c389b2b323656ae4f4274b8d9c6ef6c9d22377e78a4f64b3dc2c5ccdda6af61cff8b0fe550a3020b0c4389b21a7e5a1fa1f029bd5931fbe769da18092cd327305cc8983de5137d63f19427c36f13cf773ffe2783e773fc50c6f821191a9e3cc7e713fbdec167d0f329183f918105864de88bf4e4398ecff79a5864187eb4bbe7f8a11a3f345343be489fc8c412c3f0a3ddb5fa66317e0649d9472b340cc70fd7c0f07c8e9f3b7260783ec70fd9d004566265566c6160b9e1a9e1d80c4f6de3de74f8c9227bf7ae1d1af392917d4af1e38f826af5c9cc2c33b1c1d038e7a96dbe776ab4d5f24d3646b6d5273334e437c6dc59cce3db870d0d9f6023bf618d2c32181ae73cb5cdf7a6df9219154a2d0b57232a6429359959687283a171ce030bcce67bd36579f24d0facd44aaf889372 else 0x68c5d0ae10a616b94baff68bdcc29e362f63bac098108e979e46ed083db60c48e2027d92ada0f63d7e8fe4e5f85dcb416f139f4162b68a9eca75a49f8c9460cce8a189a753f4d41a12310ac944d1531939b2704f829cdd06bacf68869244b48b1ea281490c3624181aafef339af7194d4c473056f4542f10b2f5f9c26c65490cf792dee4772c6947f2b2085fc29da427f3316f3819194fc770e49d93c60365dd8299a4326d09457a5a23231a97dc840b170c0cc489b64dc4390759a31342dae00c92562d667a0d49cb2920bdebb543f88e1fbdd53193b42f87b3474f26de8e480e4c6830b0c084f410e73cb0d039da4f2f87c6d19bccacd4ca2dad553031a9c919e26ff6be5ea3fc94bf3c83529b6974af5aa644514ec72c252b46ef8ef995f8fd719da99e921812d5dd877289214e617f082392f8fd697d96c2fa21894f72d7f1d611586289e142c60e75b97ca2971b0354242f3f69948995bb6f13efc60f9003c3c5f7b8cadd4d4a1eb26f173e8ba1231d3f25315763b37848e2023d9b7d92db8642c3456af6894c2cb1cc10cab4d9f83c9b3dc766df2b3e1312439c7a864cd7b76b97a7c70f4d3ce57a0e236398f99ed17aeea4183f2553c3eec1d2f1c4e879b8a6863c7e2a430606c81a99cc60689cf38dc15eedee35e3fa304d4c6642139bd8c2d038e7a1edf29a717db1f4c95d1e3e7333e36af31c3fa1c6be5ff856e8)) else (if i < 6 then (if i < 5 then 0xebe5b86ff5c0040653e3aff6f4d12e6771df3d6ead0d9f281835099f281f4b4550f80eb23a460e25175f27ca3b640c1bca2c429129e8447923c3270a860c6515e113e509cd29ce89822145483085f1d23951de6bf844c1f089f2c662e160d089f236c5d0b7844f942759734be144410d5b34b5144e94b74a6bd089824127cae383426af84441ad2b854f94c7cc58c227ca6b56299c28a84d251d2f8513e55d87acebb4a24929059d288f21a31474a2bc91385ba23a6e1d2f8513e58de6166e87acfe64701395f089f2a4864f148ca4c227cac3357ca2e0d5f089f284627027ca079d281874a2bca9184a2239b1082a9c287835bae1270b9470a2bcc9e033e293c7a991a18f064709299c284f753c462cc5abe1447942b13f21727307f1d5345a275db2dda3373d529268d4c5b4130ec625983bc2f1529e28cf23930c49157ab3580806851ec30ef18982f4eb983912c8117ddd484c13e97889ce2ea2a34cefd7fdc40881e508b68c70bcf4881da5c77068e9a9a428224b4fe52c5a30548bd0ba84bad2c3faa386953e9d48b1607c62a8c0bc05834a4f2a6aa848c74b8fef1e1479385014345e7a8b22176922315e7a4ac30d48b84a843a5e0ae325aee3a5103f428e288c97de2a6a89e831f0e8ada89867f4b68e41476f1d15b9280f89f1d25b1d75bcc43539a4e3a5378a6f40f1e95b12f9535a9f9e81a1f137325b32def4cc else 0x4a88cce5cf3c316c464c43f18982e7fd7e66b9c245a2d8fc38068a5fb46049b1b858bfa9c8df28be56114bbf6de859dca7cfcfc381be22a906fabf5da466b9cae7f54d4343ab7fac70d3b0bae5a71618c2871e97f1ef3a1bc856aa62356f13adbe6553939a86b4d5f75aa701d9fa6aa89ac5bccdc884a6a170e89b3e92c61f1ac6e6b7aa3b74d2d03036bfd9cca426b2220b43e35c2831092c333bd0f292bd13a34bab655c7e7d6ea2b4f857d58f8baf5013b3fa5d34bf42c59cf9ad1e9b8b4f6a78c42bfe5d347f2cd9670bcb01c8dfc55089983fb67aca14962ef55b0baa4d0ab3486517f20af7356a9b7f6788327f681c3b34a81038fe6e66203beb271b10f3c71cb57ebcb9d8b598c5ec56993d9e56b84f56414aeba9a317f997a0a1219d4cfcc24d2d357c8f6bfe4b534b0ddfe39abf0e0de9503e2355fcddd412433a6354b60cf3c71b9f5e820a370d1ffd7c7ae162fda69a4be39b6a528c526c1de973448837151f8315abaf57916164f5c2e7ba5bd90cd5eae9bbf8a69a347e62eb585ca44f4d126f2a7e36c5ea5b44641842c40b9fa142d8cc06f1748c6fe9d3cb6f1343e3efe5775fb8b7be1924e8e5bf891f1a5efeaf8961689cf3fd75649961689cf37df95f858b6fe9864e7d3faddf665dbe3513435ed7e55b3d3199c1d4f8a33d455ef3ba7cf7bbf896e2fbd4ebe5dfd0a9efa797dfe6e5e5b86f4d2c6e60c8) else (if i < 7 then 0xa22b4772f1c89f39966ee48db2e306be4e65e34d7f987a45d410ad4848459ebbe70458821ac5e9bec9d0b0068a437e2feae130040b06b4d0315fe050d2848864e902db418872dd42b91ce45f57b89882c41d78df2b1e39a6560864b102951210a052011480bc1157d6f18d923e12bee13719d53c4ef2182a1ea9e11b7e492686afb0f58860cb11e1aa18f1a647265e88c0f74dae6a912044d9f8ed8e4903c34751085a4c5fccd62da835e7a4440e0dc3af20d9192334acfd7cd3df47aaf8a625696858fe02ad5950b3d3462f1b8586e1aa5ef1e7c002c3e0498d7e8a4a1122c5bfbb60416dc47dea9838115956834a61029b755e963863b0de88fb625d81163aa6155c2a5d8c080c3976f11f55b8a9210fff2bc9c72b416b578121c7eefcafe9f94d4b52a42750aefa05daaba07ea90a2cb2c0605d1f25aa123e8beb5336459dfa972e2ad09eeb43687e7a91d2f8f4195f41a686fcfca63f400596188641ca478bcd4fd781210f9bdf7d9166961986c6b940d613daf13f55b8810586bc8cdf88cb191bf7cd7c3e28320c8d73710b07ed3799586491212f1f2d36bf7b8d59a378a92d108acdcd0ff2daaa6475f4f775ca78a3ef6bb474c9eae62282c625f78b377a7ef9dc74937091ee16f48580fed00604479fad9dbd02e40aa1fee5df088d1b3a271d2ae82b5ffed2ed54bdfcce7c659f007942a877f9ba35287eeab2335aa0 else 0xe3d21eed0febbcd03807cdbe8d9dc10fed3c6e7bb43bdf2acff6872c2fb5d0702e6b5f6099ede6ecdbb2f6d16427f093cccb4cd2493b69e7cd42ce4be7a5f35cc40d2e6b5f6c522be0041cde83c9cddbf576fd6ece3ef0ecc32d6b1fefe90d663fa713203706efe59dbc8f77f1fefb75ddf6bfec7c5e629195593c37dceb0b2c353bd6beedf5459619fde1e580a3fd4fe7975f1f4f33d43f5ae16763b130403d99cf7dbc0c9eb7ecd7f772f168cc16368fe5a7f5b98fb79c6716ce5bf5eb7be8f0044f81a9de271a476062e1587e62796fd3fd16e437b320afdbf70e93c7ebeebee5986febbcd43890f5a5f3065c90873ec1faa4f2220baea81345f11c8a7b7d99c526bf12cf8eb52fb7b6d717593127f7d00f165a3c93b523cb3a2f62ca79339877f399ec81ed7bb1c8da6fc0a1bdbecceaac86dfd9b763edab81ed7bb1bd9c7d35b07db4d79758f99a7d7bd3bed256ab9cf7a8f6d17e1afa527de1b79d175970459d2c8a07515cfc65169bfc4a3cbbebcbad2dfe222be6e41efac1428b67b2766459e7454c396f06f36e3e933d72df8b45d67e130e2dfe32abb11afedab7bbbe1ab9efc5f6ab7d35721f2dfe122b7feddb5d5f69ab55ce7be43e1a80fa69e82bfec26fee1d8b85e183850a2688c203b41821305c60aa82d1a25c01ad7451098a0021ca47c8578fd103ab106c56b0779465a0c5fd462ff35c042f3b0be4efe4))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xa8654c9c73abd97a6c86f13ab77fbe0e57a7edeb96cfc41a6d157542631dc0127ace3ea21aeb182c9cbaf5cb4aa95bd479bed02af162ace85546129817f246c85cde6aa68dfd783b8423216f79a34f1e5e71d02b07153bda35713465682bf2a145406467bbb2616424b229cb731ec926f32186d4763f49a6d424a5266d3738ff547d0f42780e5960f7f3750c1cec1418826c8b127a763e2f353987134a32a5260db61953920935693b6d76cd11da3be8f32d22dae9573b8466881713c1f8c6da2702042f9cafbe0ed78d97eefaeacb58ad9c0f4d9324dbfe0e65f0c1249b7c9df794daf7f8bd3ebf4db2d7271f9a3cfe54521ecfd9fe50e67122eb473b19cda7bad79ac7030cf82d4a605e6a9171ce69df0e2dda9def9497596a5eeccd3c17450be7b42f34fbf91bedf5e5cb4f1605b91ced82ef27a3fd9f975862719e0b795f8c92efc89fafeacb2f96a9eae472c0cb0147bbb37d77b9dafe9464dbad924cab49db0d2e7fef1c5e13f90bb9009727dbdf59af93ceb70953b213497602f3befc3d7178045e800d2e4fb6cf83241d9fa5f3bd4a994802f31e40f2a43dda1faa7914b4f36c8ff6377bbe170c5e6aa9c5b9d7175860ed58fbb6d7975866f43f2639190e47fbd7abceaf4dda7ed9a4eb976d7f8448cc6468265da7d5a4ed06134976f82c7fefd6d3474b9997c1fab0f3bdf232e3542792c0184c54c9feef3fd5c9ce else 0xedf78e0108d60bac54184c90a555178b73638d4f3db8e2c4cec1e2c18e8165480c25e362e6fdd3c70bad13a37e2bc00f51bc93a1fe777ddfb307ef6d5fa2bcebbedd400bf20497ea99ea10ed9b1d6307d314762219936c8b9927e2556857ed537dbc4fcb567ff5e9e3c55670c1ea6905f8a5c3cbcd049717aa4ea978fabd837722c54b94e64dd5a9d74f93a64a9b78b363920a8fa45bcc224a844a9c965b34b9ddc77b5f028709fcdb448897a72e10ed1b9d75a30a3b4f5daea8c255fb4e9f3b2defd1cab0c855cedfee67f2781d5fff3a8fbfc1158ead775780cf8cae9ccce33627f85f0fb2943cfe3e5a7882dfddec98a0c28ef48b39fd104a1be762dbd0c3c9f3777f7f9ef43d67f0fc7d976f04dc6e68df679130dae775ccd1566ad260db79e79febb97dee8eb9c2abedfb6d3ae545c64b023b9dedbbd79826d281cc43d8f2cf731b56384f9c22f05f9dc0edbbf3e7c7b2f7bd77ae86da797e990703fbf8cee079a5ef09ca0898d73eb46f6d1f4d1f02b7cf4b3fdfb09f7494a17df3ce6fac1130b4d33ce3bef3efcbbc3796f7348f0eff2ed9cabcf31bcb7b9dda9ff7bcb7cfebe1d7f9bbe4fd655efba55c79df3eef4fe5197c7e9a9718873b34d997da1e887d9b26fb68ab7f9917190738b2f60596d96ecebe2d6b5f6af494db2fcd1e1564c6c2526490395e4993850799f7c384802821737e809421736c516bd9ecd9) else (if i < 11 then 0x3dd7c7a3cbf76a555eceea9bad5324717e1192f695a3cf848d07f6e07d48d5f76c21f70519fb6a3084da3eed1f3bfcbd76e01dc8da878d0a9384768d0decc0eb4b23228ffdbe5d51dba7c562e7560fb401833970ce3e2c527b61c771206b5f18b5631afede3881251fbba0eea81e8cdcc0eb8b3f9946d21102d9f593442281d740d6bed0934aed284f675f340b6a38d3e0600c10c068e0f5059d506397d4f689c6d90573392a300359fbd26b47f47c900cbc3eec16864f2885a962df1d1f1203f1179bbc1350251499c68ebbbe802ace40eedb3ab52d03b7f80ba632ab1483f7281557bd603c4d945b90392ae3056604402d482ef643d4d3c473a5c6820c2a950058f02631fec83d5ffcf6798df8f72902a3b92eaae0dd0c81694505f5e5970b7edfc87df5e5f06ae83b1fc66511052fb07d6fc6f1133cb07d86164f80f5b30dad9cc0ebc3c0a9ef8e0f0b2d99e045ee7b329baf385882b7ab47ee230a25883b9badb6522481f80badc4aa8ec35f56c3d7ecdb9bf6d5e49e0f83e1af7d2351edaeaf8e91fb5e2ff01dad7958ad3f5fbccb2880bd33fb6a72c7dfab7d59541d23f70df74577b82fbae1efeef9625afca51f5ed7b7e3fb76d747bf7abe1c270e940b07dab0edb6ff9f4e6d6f6d6f6d0f1fb51da2256840bc9e01abb66eaec34806e0f7377f4d7f617338aeb19ae8ea05c2b1f9282b17381a3ecab205e2a38486cd else 0x8bd08bc45f6a024e7ed14add22a5c886c0de426b16155a60c38bdc47d42be24ab522a5b406f11758b9a953c3e7ab14b5d07dafb70fddf7fa7c75a2365d80f9cfbde732051ad8a3b05b4c010d99432d0fb94f1c323045b4b35f99a9b66164f178abda6e5170f6805b47572ec3689e0f37589ea37dd3f6f19e7e4baf780c1c4c519835320ff3bd8d216b28fea7a1a192573eadb0f3fc7ccb3ffabc5218be2b61d0b250c97b4bf3ccfbd3e6629c0a38ccf7f88530a1185c2dcc2dec85b76838e9c37c05782104848cf2c84e6075ea02fd1be682519ef99df2f02da8f3169e475dd1a9c6650be6df2fb629f36504c558410ba06fb8d7583adb36dc9ddace7b1ea854f6d5e73de6804a77d1ad9e97966d2f17ba6885288a375db1c2d377c1b50a953a9dca54bc4d0b55706f9faeb93e4ef5e5a6e6bd1696ea0bac5aae471f0f06f689e8646331cffb6379356d7f277d3c140a201464ed0b6c03129cf6d1b9f66b73455c298430dfab13522c31568c78d4f66918b2b572c2afc9682d634f3fe2a14c78e9f2de589e715ffbfb32468f9ac212365431a34ae0853f83008f0ebf5793f0cedf65b6929e91104b89a13ee33e9ebf1fc5a837cab558d839e32f8912f37821148986fea1697d0dd676f3fba32731afbbefab9a5e23426086f1973889cff2b2a430b06f5fcd6ea85bc4be5c15c21fe5bdb1ef8f97c5b5fdf751ae8faa99ccdbe4)) else (if i < 14 then (if i < 13 then 0x4381bb00f0f47717e9c9862f36def3ded4d4e162735af02918bfdf3c88c5c67b03ddab566c5ef9271ea58f4bc51667b3f8ed8e21ca7c69c5196395ec824fbcf237b9f5b43158812536afced3a1659e7890c4762e53e6259e84b2c2d31b6c5cde89577029ddcff7ca4ef1efd77c6f3a651967ec1140ae3e6ce49c9371ed61632ee684e5444e39fd53ae8e138c933b38e2d47ecdbf9cf47662e36a37115a68d8909bde260f63d8de4b0c5bf966e7bbd7e67bab29e8383f33f439b32576b7fcb256ade6aeed587526588fef9a2d8ddeb51d01eb4932b53c3c268c063b145688d1627a1e6cb0618008ca30f102eb696c1f920b36fafa4be1e5977850c1b6d5f3f14397ecb165f0725fe681f4ec00e1de12dc52b8b674d2c0667e9be77ba0e261021bc85260184c6494cb015b1c1fb414c79562a7ab7d5fcdcf830036436b2abd5efd0fb6d7b6c7ad6929c54fbeb7efce0351c274b5e6f8fdcbf9249eb37dc82ef7f172755034e9213d5c4ce2194cc7a7f3ec7b054a72b60f4d1ea00784a487761e960770a4f866fb849eef4daa449178001e109182be6b4e7d911e3bbffdd774b23b85ae53e892dde0f2f77295e3473ce8a3f6718f3259b1f96de273e039db876c78c1a3c9590ecef2bd861b473c3c0e0047f8469cf6d1b15bf69923db3ea5a56ac443e000698468e4f50586b6fd6e1b5cca288e9d5e1923757343f975f878681be0 else 0xf8d9f288d21dffc5366e3e5b2651f6175b385192fb09c8b1678b2ada579a9eb360ca094ca1e8d93ad90451d504e44633ed18f79d6d5c261aaa3b1b522e41b8e8c8ce76be4728104a1093c4c374b671d2d9c031a2b75b4a443c1273b691217ab1b460739a97202a6104ed6f5004bc0519b7cfc36e363004ed433a0fb5d9ceafe63c0d04ed937abe57a8eebe73aad9b00f0c973ef064962bcdc6c36836d003e3e681f64d2fbd033c523b50153b707e3567091d689f4613e201321bc28168be9af9d59cf719cda73a0f3f68b87cd0d3cac35f364003c041e36e50fba66366030f76d94830c8640ca42b06c261b349059d1fccbe3bd5a9657bdf1db9efc9e29df34071fbc48e3f1eb8b23d9a19798cc56a9fd49254b6d228c0c353368002404058cc8309b4efea5527519651b6a25f6ddf7208285b2812e0a1271b1c01d84b6461330fd677df0f5593cdbe6b7de7ad62b2052508c44eb464c377572ea23da0fdb2777076402951257b3070b4ede2008cd6e9583dec36b2e518ed271a99325a7614d93062b4a7dbc5d0c9ad36ac3aae2ea06dc1f102d7ce19a2e4ac80f01ac8566ba1520a205b2684f274a7bb70bed2c7c6b9ad5b658f0d5ca5f06e8bc18309c27c0f08482dcef39e44b5ddd6639863d31cd11539b6dd60ff2eb60fb629f33d1720b538dfb51ddc35b63f4bdb5b722440660ef0a48f870fe09c0740ae03789ebf97a2) else (if i < 15 then 0x3d6cc378b9bb3b175397f034721f9e90eddd8cbf71564234517fedc0b66ca2ceac8a5e856ce32fa2a8cf928b4de48e84fcd28af61dc8cb448f0f783ac397d3866339df3bd4f3b58d269ea78523bc415daa46e06146902e19e1cd35fa7868115099c0ad086ffa295678784ce85ce5791011a098c08108e010d3db2d15266c08184ca30c61149846a0f29c87606dd84bd094515e1a61cac3c594a59cea5271510abbb954924b5d458a5090529581105e8e92ae2da557acb6a42f76768596aa3ef33b5a640963c9d2bef8ff7cd007e1f884874f6d41e5092f3e79f1894dea49e5e13cf8b59ed2833c18aef160be96d2937942934a64cb3a4637fa7838d406ec0060825d4cdf64694b4ad141c94f1b0f5732b212af98037579dadcd5dd698bddbd320e5af7a791fb1e2edee9249d8ca47d5ac75ffbd6e4414c5bfb46e79d70e4c18cb248d05523cef6892d5fc9342839241ea2b441348042c26418ecc1e8cb44ba2a1167fb4ec31722d216aa0c42fd8807206d880c908f120b9b11d71888d3d1a69ffb9b711721eee0d1b907493852aa419ceed691bbc040041888d051fb75ef110f722449e1054995688ba25a4c484421095bc7f4a1cd0417445365b691442042d031616833a5051944896784a553a16c1110c441680b22cad74d0cdaa288725c82b63cc29c890105da4e04da78ef25a00d1c2f02d972669728878b7ee73fc06e4c else (if i < 16 then 0x88d645e48edebd7751e51075cc67f21a4cc6c00b97f4f362f070853570c52d3c684b6a2d852d4b6da33f6b9edec694d3c094b40c152de36881f597ddca3fe6e40db9653ed3d0605a059eb18450efc6fa8a2b58b85633fec6850231d43bfebabe8c5374ae6286f19745bd5fc95502f92553ed23c7b34a6f20f8cada781819702a234560948a46a4f2e144251cc7c00b6a1405e52959a6062d4e79624f99b26e6280fa628e91461fef242911e50a52de72a9514a074389761b0f89326244a343992e43317a68110a9d94a0fc46ee7bb6caab4f702f04b527272fe0d487b8c2932773fc2df7f1c6c9c973c5c91bc90baa4d4e7028a4e24a4d9ed6f29594001e1ab7c15b18890906f366f43586baf292e23e33575bd2959638c361c91b0d5fe85908dd003ce86dc3b28027c1643098b8ba6dfa2da524745248e26e050808a05491384543f26fefa221e4fe444580090480ae1f445d63dbd0652a963843070d052b8c3f70ae4208513f5f501520012006b98341ee1e0077a5c2731e9eb62101c04600709e02380320a6a8e76b0419d7d136aa42907181207044dbe6cb0319f7bda06d9a85c4ee32903bfc64e2d9f660143ab08dab09c483cd36d0a078e4dc937fdf6340353d13ce5208e8af9a54b631b52730358042891a7782a9f59d8cab4ef89b43edcbb83861fd65e16413669e576b42dc51baababd8868993a56382ddbd1213d4 else 0x78f63c50bd60bc53f458d1934eef317824d8a29e2dfe431481b8239168120506a20b6ce2e96d6def8f9cf7a9778bd7262f3a3dc4e08160fbcddbc2179ede164ac0168a0b3226a12549a440800d6c0116130c118a049dc08da87f78de3b8fd3db0016e02f410f21471009b823d20ac4d3db5ee43e044ec8d52572eb03f9e96df9a556fb00f514e5f5a17719bc236c7f771bc087f295a7b795ba8752594a97f0e085d021a855b82d14ce2bbdd5f085a7b785a08710568a9cf050950085f0203895a80989a0d2d3bd8b5802f3f436a68207a60a8487210401f9f8658b8df9ccd3db4c20c1db47c471e75d5f6a157dfc8d9fde9673dc6f6609919fde965fde691faf5e177ab1e96961fb44db9010f0b81a075722e84be028690e586136842470a0d1474a4a1b4965a0e7cb7dbce7a240cf7591de6440203c832b6770d580b882484f66f9cad3db2282789cde060284618c84112e18e10050b881f4ae872f3cbd2de40d8405f138bd0dfa08f5025a24350b77f6e85c3520a2474abde2fcc52256)))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x110c59a40804a243a3a14ba0299f9e559d1c231e9c9b9a585b9953565797504e9520511b4f93949296919890541d4c258e8d262421228b8a8c89284d8727521f8685845a88838f828117, 0xc028a0301890507870a888606048409080b83828581, 0x488020809078606858405830387828101, 0x1030a000989880b8708860706858405830402828a81⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P17

namespace W402.LongestPath.Adaptive.P18

private def page (i : Nat) : Nat :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x1beeed032447b990ffa8f2f5233531a9c94d42f1d46283314e6de239434b17122379fdb8b6c68a4c44855450f170522aa630c6f1e426a026cecca4626668e94262242379bb06b35abe4170d20623e38c1267306a9c958c32ddcfbd2283b9299b745bfef37830985bcd0616ccade487e906cb4d46ae5fcd4a86c3b118b97e009b0e0f0d633c1f20c3e118e5daf251e60f50f3090d4f2d3418e370f29978ce54cd4a3eba03139b90e2a96514c6389dd0a466e23903933e98df7d8548c4aed16df95ef95f27cf545e155261f2a8b64078f5aa9204dd8fdafc0f90e7c3f23f77b5ea1932c7f43f419ec9ed553cdc708779aa32eacf5d9d42f72335358ed9e144fd0c369d78386eb43f379d6da70da6edfb919c9ba40a2651b6781bcf27acf248a82dde86036d38d38603135011249984da264faa995733a3b2483a491b27a530356ae69348226c21e75124a4609aa8a73c6fb575626a862924fd181226268cd0a91abf3ac32aa45b6d9e79961e5396537a3aecab93ced6b6659c98b79cdaab60a8acbdca3e7b3b16752cf22a91c1ace0847d94b1c9a93a5256f5f078a22a8c74069706f783f3c94d0069abc9836ac6d58ca80ad29bb471420a53a2663c1d1572de522105d3423de579abad9352336c4dfa8d090343a76afceaac4c48b7da3cf32cbd3096537a3aecab93ced6b6655c98b79c02407b150c95b557d9676f5f3bf6bdef else (if i < 2 then 0x2381369c66c381369c4f6e02482c993ca826e56a465412c92669e38414be44cd78f248c87912092f9816ea2fcf5b6d9d949a6108493f858481a15f357e75865548b7da3cf32c3da62ca7f474d857279dad6dcb38316f39b557c150597b957df6f66d8f4c46a59170c2c389a9188231ce2736711548268ea9995533a04248da381985a950339c90f330346eb70fa63c6fb571226a86e987f9d0a91abf3a43bad5d69967e996533afbeb78543ca0673ce01c15ddfdbc3c273579d18d07f48c2a9815ddff3da9ff3d3e0fcc0a6605b3a21b81e8f66c694a40c36d4a40e44559153c9e475c79232f1fe23daa9561f1bcde0a0ff11eb16de7719436c4b37c0463f1003282480dd75e3c1cc37b045ae8c5515a06cff2716de916f0e294b9519e45f5170df1f08096ef762b853352a3e479f1f600963f62e54aa27cc0cd95a453e3f648e658efbb1edde1b88ba786c3e15bbaf3ec2dafba1ee5e6f0f4a28b63945673593e82fcd9b01c2515c9334024739ce76de17aeb11f81c8bbbade7b89a363dd97a06728cd2622dcbc7b5215b622cd3e2cdd3605ee07deb1355539d509c65f956bdb2a23698d570271625c78f96956325513ee00e876325d90bf5233682c5713891cf00e3e1a9c583319e895d48cbc7359fc0f07c70e3d445a6bbd1d2bc90966f59a9863bad861be57330ab414eabe503e556923f98998b910b1915ef03648e8172 else 0x4e6c120a639c4e3e999978ce14cf30cdbf0de2db1e51711543f2482ee1814920512492e0b48a21710453a9284128457062422aad26158a52c5639353939aa148cdf4cdde8e7e6f35666f5f3751ebbaca6657bb2ef09abdac7f5deb9855063323d1ecb3d1ea1badbe6f5fa80d6ce2ebb1edfb51bdddb76f038bd6cfcd3794070644ab6fcb905b7e2bdf96dd7a8eec28919702364adda8e7fac71bd9bf396258f146c91f2d205712e50356c0cd95a43f923993cf60394eb2a56c968f207fb6b01ce53340243fc7cf314acbc7d5a28467b242db824b37e588e55b7dfefc513b9fd0e4868786310e273013cf995a1a17910bfbf6116cf5964f62786a81c1188736d9eced9b4d2bb2a715d9911d25decf0db2bad3faaf6e25b918b97d80ccf103eccf31dedbe769dd3eaafc016dc01d4f64786818e3d4269e337db4e6939980e2a1618c539b78ced4d299825191fcb836714b4c6c328a8713500185310e273313cf994e8a91cce4d6f20d223bb2a3c4fbb9ba95a452e1fd0b59dd5c8c7c80fc1c47e5c6fb9fe3858cf7f310e5a39a4f68786aa1c1188793cfc473a60cbb928fee7c42c3534b0dc6389cc04c3c677a3bb62ddfebf3e77f97bcaa2d105ebdaa22796cf3bf41dec13e7f5eb8ab55ef648ee97faf5ee5c62a1d1ee6a1caa8c25d957a540dcae54e8d63f652d4efd870d2e1984e670bda8f726c722a95c4d8a26d3c9ea80a)) else (if i < 5 then (if i < 4 then 0x52493ee18149ab189247705245902c82dba7b9fa78b26aa614cfa8999a9998b84a852271ab5966f68bdb68bfdbd5b4551deb8776550bbcaa5ac64b8df29b4da2df2598b96eb9ae5dd7ebdaba5655c16cf9e96807a3a6f9bf1bc4a4a6f9c1a8a1e10c46c519896671c6d920a23db62f8ca844b41bda94efb3fc6d90d56c90955dd90d32bab9f6d1cc2f93f7516dea66e75ecc1ce7a714a2729455b83dbb1bfd7852a96d4bf3a39d53d686768358c077f9c9fb6e07da8022a21bcc9c6400db6042e3da07ccfc01623ae9704a32af2fb58fe426931ac7da4733c78fc47c12c343c3eb46bbac5bd0a57d941bb271948bfb19f6d03f8e910dd1fe28462634bc7d1eed061171af1bedb26e56fb56511bcc8c6c3cf90486634a32af5bedb28d77a17ec4f247ed74786818e3f928e61398c8f0d47018f5ba712eeb6ff62d73fc0c91c90d556abc9ee4476a6a1c6b9f2b733e81e1a9a586c1ccf5baf6919c9ba0caab10c2f389a9a8ca2b9c5361852952542a9c4f667233a91a9e9949c5cc547951361930733dc997756d5dfbd4243fde5091d3ed90cdae915d3fff60bc707892974b991fdba189a8a8e2f1445448a514ce284c85c2e904263393cf194f8a67f83bcd70e6ed5bcc2b8767ae37fa85c30d62ddec63fbf9fff3b78bccf1cc697e839a4f68786a99c1188793cfc473a678e634b3fb9d98e287b793916a864532de1603131b1e else 0x4edee49b78ce3cfb97e6d1bfb7185019955361155779ec8fc793503185434389c281090d4e2d776fb2f3fbb6f76adb6a86dfedcd13e277bbd5bce817e7775939bf0fd3fc960de27fff6a99daf9e50c62463ab47f4d7752f1cc4011510673c7d33acfd7f5cb5870c9fb1cdd7f3d13b9f6d11c0e4fde5c7097c9fba83667e3d4c27b2472ede3dcb5d7201e4739dd8ff670b8417cfec9fb6ea30ce60e8d6b1f30e71398c4704a726fa3c1dd4e69709775ed233930edf31c53da554fb3f68bdd718cd2f2514c4c6432c3d16eb9bd5dd596dfb2d6f25be5e840ebd988a171ed3366a6b643c2e149ad6b1fb553e397dae724736ae1f0cbbaf6b97273fc4ccc27327cdd3aedbb12c05daeeb75ed23351d1e1ac6783e35115393502985ec1915523c9cdce0d4e06a06a736f99c29d5699ca45ebe76521fddb189a8900aaaace2f1e426a3706862831be7539b7cce34a9eb8cbfcb7b5f3ba9af5dd726f57155b901c2df8e9de357319d78f8bad12eebda4735358eb5ef94399c7438aed7b58f726e328a7a45a94aaab0e2f150a5420aaf130a37cea736f99c944c62522a86e2b48faa2d5f46a6d3aa6af9bd5a5eaf2dbf7b0d4606aca34239be7e549f3ffdf9700e4c6a228aa7961a8c7138819978ce74d234a7db37fb2d9697c39536379c9d8ada6664a4a21b578bfcb54de17328e693199e5a6430c6a94d3c676a10dff6888aaa0c1246) else (if i < 6 then 0xacaece827c798f2f4fabfb2787bdd96c75743c22b26d551e56c701a28aaf92d363d3b51df6d80efce338ed2fffdddb6153fb380e2432b12fcddd3b90e3c8776f153630e2c89eb8978ea7966706c3184fb7f5b49e5e49179e1cf60a26468feae97d743c9cc45455308cb175d1cd04ea21bd8b96d1b322babc6ad87bed2dc7f19f427785726f58c3e1f81ae8e8efc418c2d2e1a1618cf7f0b949bd72573df77807263399e1a9e583314e6d52a01cfdf3db1e9a848a296be259de1c8f27a14201c3bf3308a3b799f097aadd4ee2676be085bf1c60b2bb7d91ea2f0a99ab1861ef1e4feb3c5fd72ff37ab9a7401e12791e2ef73887930eb76a355eef32cf957bb7f939b6f70cb14a7bbc3a7bcf666a13caf87187379750c3ef51fb9ddae3f8efec3d7544acc81ec755d87b6a3247263478d460daa11127fb786818e3f9d4a94dd19e3ab5f54cdfa33533a1894d40519f8f8793189c0ffeb96d9d38bedb2bc997c777493dbe47b0a39daaed108ab69c189817c7c37171af733a816171fce3f82ec34d718f6d5e45bed7999a78ce640e8d5f5689ef9d7267954ba79a372a87e315bbdd5eb91b55c33daab109293cd347b9caaab07a37c3f170620a4714ce0d4e072ff85dc06ff239f1b8df9f08978203e1a84f0edfedf76adbaab6adfe5d706f308185bb70af930cec81fbcc817bbe0623d7e110b8a7926038e7139a70021c0f0d631c else 0xec1d8832cf41ecd5223fc7e24861e2c9614f4771085ae67189bd55d8e758dc254c3c39ec69f9722cc7d5f2d37b84e993c35e416e93c3f05b87309b1cf65ee3187bfe3c89b157b3b6511cbfd926873d8241ef380effc961afb839be6c93c31ed7c0f0747098f5817899c3df6f912ee2ecacfccd6f00f9d737ccfc2d6bf8fb9d88568be8b688724562cff173fceaa6b79ede8d86635a24f6b8eec53d8e699158121f6f8e5f414a148622aaffc61e0fd18d699118f5f342eada7a6f7b405957cf7ae22c0d184fe2d7c877d5878596d38bd04bf33f39acf4b064ff4d1d3dea87a314603439ec53b7d38dd6741b44b4fff73727f02ccf73863d61e679c7dc5f32eca9237376394e0573d530eca9c91d9845c771b889ee3379d8d3b9c53d741ceb3174e1d661cfe67cc2e9bd70061dc7ecb4bbe74deabcb997f7cfe979c31e811cbfcb863d3501390e470d7b3aabb8788e632bece9b573e198614f58f5d2398e51a2ddba7ad63897270c7b7427263214d4a3b8398ec1805891fb7993fa79939a327a943447c5c21ed9d8bf668ab753ef5e67fe2a93fcb2d8f1eab952fc72d8d1eab0c736ff6386e1abba7bb7ac81090cf80569b1e3a9bd1386618c67b8db179860f73939ecdd1a1871b14f1c5fc753cb9b85618ca71eead39bebc293c31eefcce8b9757aa12f1ce80bb7d6f170f0446157280c638ca70eb3c4babcb0ee9f1c36c193c3))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xf0d030c693cdb6bafdbf0c4c6422c3530b0cc6389cc9ce23bfaf0d5b1bbbded1a99cede9a648a5da5edbadd4225420944d5223b14eb02ac3ee8db2bd5b8efc40ead5458445a26bbb44582a5452239156863930ad488c6c2ce29d3901adb2c6920422d12a2b35238795737f4562523f30e0dd5bef9503cab9bf4f7eedd78e20726e273ff6de04ba7653b9ef45844d6a374786cb5c177b585eb8c075543cecb941b44c329819cc8a662eca8d66462225b9df9ce4241b447ba9b547b172146947bdc56872d82f669c29c9fd06f181efb64e3bb45b5eb67a315719d6ec0bed68668398d8565d3c1c202c70d0d8d359b9de1e4c1f34f6ec7eae0f1afbea99aba0603c2ff4e58973796eb07cd0d8239687078d3d3561b93e68ece98011e0b81e184c1f34f60490a334885616cc068d3d5a19dbca8d76e3d8fa5c1f34f61ca541b441638fee2cbd88721981713d8d98bdc94bc53d4a96a37c603468ec51e6ef4aecbc8a8abd5bc0a05b9012621c87d3e9022b88054e0e7b078a0b8871ac27d3e9f5c3f4c9618f6bda8d46ec74e5588f1ea64f0e7bbcc3ad70e146ba70ee306e93c3f2c961d82687e58d70791b5d9e392c9f1cf6967912bb70c6de8edcba8d43657e839d337b96ba98c5deb13c8db1b78a2cce19c6719c4bcf9fd34b86e993c35e59bd6218c797ad7ace0286d9e4b03768996729f67658fe76ec14b819586e10a9d9ca3c else 0xea3d6ada03f6c870aa3652bc129576dbdfed80ddc1f2a6d8dfc919eb546ea5f8a7fdade69d3260e7b829f6776c08959be3b4dbfe9623131a9e5a6a30166cf485139819a7cf37676aa9536d7f76bdc5dc289ec6f3fe2bcff1bd9069fc95dc50ad232e5eaebefe92efb7781e7c7d5f6bb66fbdf8eb59d3cc96e0345ed55b255eaf902dde04a7f1cadd94fa82d378956e9575adbf9fcfe279e296f75c7b5eef2f8359bcdab60ab9aaabb7febe7646fa3996bf61d63ac9e9166ebd4a21d3f807daf8efbe6bdba3aebf0cb671ba855ad6cd7badca2a83c0594e8de3dfefae902db3d65f21d3f8f3f0f72fa4674bfe7bf3efb3e35947583c0c2cb0826ebff7fc2dafe1fd653e79f9c62d43e4cda337ab2b79ab02de6bd3d0389ba95f5995fc4d2337b5cd39309c74386617bc4cfdca5ef2378ddc99e61c884786130ec7eca5c857562b8869fc95e4cf49564e35f2dabee4cf49565e55f2dad686a433db846bfdcdc372fc6bd6707868981ec4fa858c2731a9e1a1613a5223afd56ed3d96eb3b779a2f597f94426323c351cd2911a79ad763b8f7cadbb9069fcf5be14328d2f45bef6529b4205149cc6b74b91bffebedbfc5d3b9e7c786818e3b97d052ff9bb361e194f3e3c348cf15c8a7c05b542a6f17f414ce3cfd77f359ec8f0d030c6a94d3c67ba7e763c91e1a1618c539b78ced4aad5a72ba4d5f5371d1e1ac678fe42e61398c8) else (if i < 10 then 0xd7a5c6f1f7fbee8bdb6df7708db2ce6dc9f161d7effbee75b7d3cef12bc4787868188ba3ad6ebeed8ddbd24987e3e6fbd65f27be3b3b1f9e5a3a180b848abaf9fd70710726333c348c4542395d6a332864d34d8110e84bffb742c6c343c35820a4d2cd3723d3c992696ebee4f7b5dd3cbac48486a716198c0542165d6a332434d14d71d4f7d2ef5bcc4c68783a89490c8e078b69a00b675ad57e3f645364afe4b09172551f03ae750ce8d4ed97ca7adbfa57d14ef0ebd62ceab6fea59a5e55ab9bfd5a9f0a8b60a86bad69fd6b7b1d30cd6a59af5ba6bda39d5625c5d259554fe34fa77bcd132d9a17a6a04a6ef97daff5e66e82d378b56e4c55ea5791c52d60fbbd854ce3cfbf687f76353b6d1be578656dd5bf7d6de75f9fe93a4c4e6b69b5da0f52721ac7ef3535eb3b257f95f9a77ba7dd92a77c95854ce3f8b2f69f5bdafe299beeebb4ad8d4b7bdc39c7e2b9433c9207ec744bd85ee5f0749601f3e238b6b4fdbd364be2e18df3c89b0789d59523b67f5a5fa7c4692d69b54edb8ab8b4e3b9f1c870380ed8d9af6c20b1c7c343c3582044c3cdb47fdf6b3c81e1b8519625ddb213aedf20f63cd2f677afb3b75aad56cbde5ace102a77b2dcf2a765c169dcb7f6d94b366b9976dfefe601f92b0b99c631456ecf2d6dff946dd6aced96bed39eb26ae254959cc6a99b773bd9946917338d07d877b2e4341ebe55b66fcb3a else 0x84629ee0340eee672fbdb2c8fa74c484f2c4d4581cd3cf5ebdc4d213797987d527d3fd74a7341e55f7a84f8e6a81e57836523d8fbfd7cf3333207a66bc8fddee63e7d171c870dfd7e71fede3e2649fb8d8f75ed901bcd0f8fa6d6fdc969a1f7e71b65e7de9893ebed0f7330c656ccdea95bf452e5d3ebe05ccbc3e5d80e1201f653cd363a78667bbf22dbed438aeff4185a4065f1c40f4265de5fe5e2bc4efb94442ce950e0fd88584f7144baefa9b910ae4b81cdc2bf7f6de2b1f198ce3b718d9d9fb337b83953d8e5f89e1708caeebadd16dbdb73d9c782cd4e26ce42d126959ad275a7c4fefd390427a14102c43a011ef07b6e703bb57315ffcaf7b22b915f3b7707f153355c3eb789adc5e26f755ccf7b64a4e3133f597ee44dbeb697faba974ce726a626a6621d3789508b95788ec3a5e3a40ae783336c74fb7bd911bb83b2e3cb135375f03e6f07eb1d66dc6766707006bff1d3f2c8d53cc5f0f271d6ec6bea598cd5d4fbfac7e7a1a44d99a3b358ed7df5faceeb4ef4c8f9dfe9ded1d0f0f0d6381907637ffab42d66bc66edb55585b2b3fec4a87e3803deddb3723e3e1a1612c2448b89bafc4787868180b8472bb594774e2db9e4e3c3c34bc45a9fdbe3bbda9b271a05e1ea37abe9ce6fe3e77fff669766e76ffaf9ad94efba9d5cc06d1f60cdb18959de6fe2e5931dbfe55cc4c3d46bdd7727f4cedc4109cfa3bd7)) else (if i < 13 then (if i < 12 then 0x40e5906c92789bb1186995759b9e23a5e248822d6d9ca8c215aa999854126d0b7940cd3092670bab9936eaab98a66daf2a3046f3a454926d862924f51c890926f4aac6bfc398b11851840e8cd13a73390c3a3046ea39d2617f87316331d87944db96e308261e18230580f6c694821521a1e708ccf61a83ff990af926c696fea81896ab1ad3c130fbb8bac9a361a0aa6464b3660d4eabf3601e1523d4757b8ca12b9d72acdf341198b00a25d9b60c168eb5e5dfb0782426a072483609bdcdce915669b7291e291547126c69e34415ae50cdc4a4926c5bc8036a8691405b58cdb4515fc5b46e7b55918ce649a92cdb0c53482a1e894926f4aac67f3166e748b2d1918cd699af18742423158f74d8bf18b373b02389b62d27124c3c929102407b734a41ea90503c02b3fd32f8dfa990778e2de58a424581f2bb890bc32c2cc659fa53a1f06c18a82a19d9ac598313005a8d17f34846f384ba6ea30c5de9e2b1fe6fdf292d8e827d5978717db1e2f2161ba9298e2a372ab228468e8aee52181b29efa2661e55cd511fb094cb469190dd13096d97781a5712762929ee7de504a3dc5e9a66e1594e59da9b45cef533c1b39b28b91a428c5f22b9ee2d72c4b85e65c175185bf793dd784bb1fc1537674562ddebccb7ffb892624b33aeee0d2eb6b1528a34f857d57125053dcda4baf79a8fe0340ef4d76a2c2e692f659ba59951f7f188 else 0x52331623a1a6e7482735e99c6983f9a5b889f633ae9e1dd1672315b1164d5b346dd0a045d3adbdec126124e6461e4dbdc64710e99659e81270dc2706c7b307dde0a3b73c9a22eada7d1cee6a267487d06f875635417fd3adb8ec9645dc8beddb0cbe55229dc679ace7fc3027463c89992822ddee0ddde65a761ffdf189d030060d633e0289d030760e23b5b90030266818e9239a482d3218cb62c433f11478555dcce89b550f2883c0e81e19e82399482d3718cb62a49398d0cce630a62c463ef9a4788648a33b683fce44626249acad792249a4edb19edbc3b218119541526c91b6501bd166c2aa1d5b63b6e66c3f9bc348b08187717dc2a72c461a09b045d8887649e3a479f269bb092397cc15335ba9c75521f35dbec777f8de6e7e465452611c54b3cd7c980f4f8df7d5b8edb6551e569e27aa4f3bc098e907bcfe3d243ee5c4a05b34fd064d7ff65c479f0827a1920a63cf914e64526ac6624ccf119bdca48d86676a61db2f14d317b8aa1a44c7df7e0ee20d32f18475c9f8ca365604a58a8284bab6913fb69f0c825ea1aa80ed9dfc399a2044a866e8b912a82956d4b0791e1fd52783c0ec2ea35ae41dfb395a25446ad82e5dcdc85eace00ada838352e45126dedd4497b17e6d136bcfef6813a9050663d0306697311e4b71ef7d0712a9250663598cf9993d3896e28e8f2c1198b00a25d9b600168eb585dfb0e7484c) else (if i < 14 then 0x23c2315b5d17c69c1833354be0e505bcf1bdba7d153a9bdc2771a722eee020702071c7772bb2378a0c221fbfdd6a9d74b9f55832cf0efb0ac6f41baf2752cb732d8c41c398ec91975decf1ba12e144262fb430e6c4986e9b56b7da2e7a1e72a1efbb1117914f4cb54e23f5586faec39c182135ff3b521b6e9c238745d34fed768bb1337e27faa93fb363c47d4e34fa4468722aee86db4cf34c12b7723452df4e8bfe9b48cda3b7da37a30e45a5d5ed1c41aced8558f5117df7d8349bc7fe271e6f42bd17e7b8897eb789f5a3b6b21097080d635fc1984fe72642c318348cf9682642c3981363b6dac5f048f42398c4abd0717f9fc4252ec713a1610c1ac60c24eebb155d22b5d0602c8b914e3ef3338c702627469ae8f74da4d3388ff5c4392c8b1118a2757e7e86011b069f9c18f9a456d99f5376a29f0827320185b1e7482733d36a837e5fd3c65b6c14ad6e13fd21b6cd3e19164d3f9e36ce4fc66fd36206ce389bb66897c8204136f2f8443fb248a3a86674cba37542fc13ff446e646e8fdc425cd049ae2031fbdfd186b866035b9f47f4dd4651cde812ec11fe4b19ee413c4024146b3ad18fe4f2689b10185dbb4f2808a1edd0aa7ed37671fe44bfd5f43b18b59a51441a5de22a8c7ff6c0d9f3a3575d022b17e907880456b472e7b8897ec486df104dc4832dda9de3269abfe57f349f47a493535985430a7b8e782213 else 0x462534618413cf1c188c4913468a67f89f897c528331882c4638f9cce630a62c463c299e617db9bf553a33b02f85250b11ec9b2a19952f0b15ec1b7b199539cb19ec1bcb591861df50c4c65658758eeaf417de78d79f72048d14671665b752a350745b7dfb70584d3c17c917784b8f3a4a50eec5380e076af9791d0d33388a40af5eeb280fc4f04aa0f7b6e5ce6bddf34864d9025cf9e072cc65bce3c72719cd8ab3bda62d9a7e7b71b6fb0fbb1fee4ee5e0978ae812a9e509bebc56aefe66abbe47545adc2b9d2b2e5fefd17b83b01b28eedf6b832cc2722c4bed59ecef894fab5956b3d066a1ed4d73137f972bc0aab85ee5fd2e430ebd8a8efc67abb6f4b0dab4455c4de36c9778623d7e7c06069043347984880bd5b5daad6faf7a8cc70dc25ee44532dcfa6826d2ef5f4d5695f53c3fcaffb01beef7379a2647c483ed86faa91ba6797cafd1e3c6cf1df73850be812e814de78d53978ebeef36f0887c30f25a6dfa6b98687d24d9ea445bf5853ed162fee0ab81faf6a91c5f0944d3fb26389e575e5f8d5755f650cfe3a72db5cee26c57dd16d56dd12e3eda2677ede2ecb669228caf4d74c47a2cd8c755efe87d9309d74334b11e2dead1dd7ef69347265f4b7a7405fd79340f7d7bc74359887b83c0e89a7e3413a92f8c34ba5f46b37e6c3503c848ea2ab91ed97f04e439854eb349c44d18e212af346112711fdb4d85)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0xe490a3298728855aeac45f3d8cc5ebdbb694ef65bbdb731d1d89a7a65f9e8d788f57954dbcc7abcc7ee23d3e25dee3dd29dfc7f6bd87c9f359f244de24eaf1ec3c926e1b8ff1bddb6b719ce1dfe973c49896c3ad697b899f89a36dbe27a3ce4dd8cbe837e38e638a68c25888cbe686c9e5acb8f6a2ab77f8fe273b35effd09f4974a341afd195274ef33f389b15a7f7b0957427b7fb783f70aae6f221d0cb8278b91cfb4baaea3f5f1433615f57206fb66f1a58bab7394a9eb68d41e9a2c7deb99eeb9bef54cf75c776acf7474243ee8a6a225f8ac6ef9c6ed09be4900c78744deb6e555977afc36d616e84a8f4f73a5c7f809243dc60f936c19aef1187febdde2687abee976f12cae4ddb7de21724f2d07dac857e381d4b8c3f57b6c866b47023ac6f1b7f7e66339aba114f5ce6b6aeff84ce7bc5d116cb8c4b8c8f68629bb86cbebc1758f511fdb9a55b349d9a359d863712c42d11190d88f197ad5633eaef9d88c1d343d7455c71c27539566f5dab0bf494517fefa9d5883548fce89e6644a75186454212a9d6ab6cc645b43b51a0931e3ffd4cd05f6502bf3be1c6b53a2c2332b7fea9d50673263e9f9da3a98c024d1fdf5e29c3cd8464fc36beca04be7c4b4446d7d137e38ea33ba28931b4d56181b69a8e8e9f6e9d4cfc6762fcad52d71647cf29dab51cad94ca6b26ec5aac7f6a97c0e92ef79725f0b8dc7727f2090d else 0xd8f2069fb8b8ee9fd2841a2c2afd51a05cdabafc775fca417c22df0ad75b7ff97110512448b7f5675b9f2adc166e449960ebefb53ead335a1b472cf8e7ff5eada3e3209e400cb4fe3eeb2f270ecf418c87b9bfdfb6ca2296eb27597d91d567fe3e559a422c6ae851e15c6ebaecc0bea9aef79c6a94bb4b0ef398ee9eeb2875fef49adfd905ebdbfa57afeef64c38b64164baa363e2680c5dd4606c4ae389bb7d4f0846fb167caf5b069112c616dd32353c778f3f09bfd247a00bae23c665a1af813efa56efbf1a2cfaee9483c0d1e4cf3e0e02d333c9bb2b5c4a9f1bdb6511388a2cf7dda9756e1cb00d8923f0abd57d741c4406817f6702b3ff6ce258aee720b0ddf1b7adb8084c5fee7ab9efae34b55ba1e51209fbc6542be5969bb2ff9f6820fabfebe35847a9a1478d7249847d67e64928d5c9e510f6dd76ab041da308db59e940c2be759408078391030d63bec225c2c120e424c298af34f5c7c510f63dc84ee339106577f1b68a75ac53122f82b0ed727308db2a4d2dbc58c2be8721bcba67c10ade6abb5bd507eba3d50bb4b86510e8ae836d57d73f4d26ec9b779da30d10f59cd6d191a0c88ba2e1c6e373366dd1b45d8258335e572a2352b2b7d7eeab97c076d73cbed7f7aaa0098cd870bdefd66a24ac6e0d1cbbae975be8f829110e86042711c65cbfc225c2c148e03831e6fa95a6448b12e0c205fb86dc73bdbe) else (if i < 18 then 0x3308f08920c7ebda10212843a84d4c8fe5f1d8468f278366269d87c3259026a25782bc933f479d41204c043946c8f1bab64088c67935438f95404da91acbe351458ff2980b3d979b8092a8c8e8329642bf63d34424222024fadd36a10f8ea5d0e5f128a3077044ebd14c0d44dc5172a704150a72408ed7b693613808a488de21af470b453ce478559d0c021da2468c77b0043044900372bcca0424448810c962845364cce630a62c46919196c7e3da0f02022204883c473eb189ab38326331626a7a8e84ca20a1243544f2a1cb143644efa1789248c8e342eaa10c125630ade6411e7a600c43141e0aa86988bc439e231f7a55e3df61cc580c3a3046ebcce530e8c018a9e74887fd1ac6dcc4606b7b27541cc2c4a362a470fa0d518eed5be683006e08b721f1484c48059168126ccbb5cdce1156533c722a8d24d8426d99b614a4218c8666f3bc629fa178f248c80b9166288984154d1b15626bc3f6900c3d9241d86328a4424926998a2986c42331d9249ad0a91affc5989d838e64b4ce7cc5a02319a978a4c3fec5989d83ad6d3fbd8530a1abbd48464a8554aa9859483cb22aaab64905b0503843b3139d5668cde98a5985d06dda381850a142f4149a85a8294427488244ffb57da7ba388af751a28f122caa54aebbd1735d306eab8f2f982bafea66b8fa783094b0beb0f57076a9ec469492a1121fa5fc28342ec6dd37af else 0x9a1f3d606e9a45c07dc4a6f6113286e5036802e723cb477279b4665b32087c8fd05ddc761fc972d9a3c69908588f70b6fb288906f3df6490b6b444caa34b0cbbe3f1672a1eadd76f155d45238b337115c68f4f0c8edfdf670fa44da38f5e02ab23e5aaf911bb6410201d6174041ac67c2409748e2e312c97fa4c9923147dcbea01651047c6f848259eb509248e8038720e239d7cf2996900633a8791e2ecf9114d206f04bc912c463a8149cc6c0e63ca62a474d48a4e12dbe8fb78ffa39117f1bf9f404661a3d73681ae11b846ce6184362d1f59bb04a646901a798ec0e426a7822a80cc588c889a9e233711952a0b7155ed9066db28f0306dfafb852c672438c6bb93a7fdf8b416b897d1f46b19a1cf0e9732b26bd0b35d3c6af2a68767bb9e9d8ab4251145c8234918a3ef87ab18a14b3c7ba83a49f4d15b1e2d1375914ed65dcd040646e8d2ed1a54fa0955d7654e2cdec440e9482789be559c51866b17a14bb08767bdd0873e01729172bf8f5802de22748b40c398e8da7d02d622a4bfe85b560f02ce22348b6431d2094c6a6673185316233029260a058b42b3e8a25474621fe7430c82a2796c3b24b194f99d4cdca95524503faa7fa922bbd4418840a908a422cf114f68522aaa662cc6f41cb909a9d4105d8aa850d810518ac209d704e22e854ef29ca3e8488da2f5d7bf2b12d9de281d8ad6e86f6d2050f439aa62ab)) else (if i < 21 then (if i < 20 then 0x991d5dc5f589b804a24a6f0724d054c28db8e3bb9530a412ba048a4a202a7162c493ce0c2db42ffabe05739284e5eb4a78b64cf2b11d5458336597404a0928254e8cc04cbc91b66c9f44d37f676f44677ff6bdfe3e018a5203d5487de3ae46f3f43931947046b0adfdb1274792891594f661da4fa0f4f63add3f097df7366eac1876435ce8f1df2d3de3fd15f1a4f2689b106827ad6327bde5472a0173d29aca498f6602e1a475e0a4474990e32659b1cf74415dbfdbe181126545138026b1e999f4809978004d0099b47d2433978030e9a9422f19d478211955190139be26f5a36ff51f0df1118025e195248b919a940aaaac221a4c03d54635533f9bc3d033e7a62c4646112dd4a79e2dbfa2fab7d5d4a1ede37bfd950839922cafd1278048c221c973c413503915573316637a8ed4045554a582df5b2f27989f3ab9bfc36329f4e44872dc1b69ed7ba9d3bdba71e4dc686dabdc1a0df8f31323a14fb72e3a145d5f22d9b3256a5b228df7da33d29e91a65213493c3c236d1e8621913c7bae52de6fcb3809913e0b2279f66c89b467a41b79216dc9ee8644058434875d22af026fe4f17db490caa3a99bca144023fd385275138f8990dac8a65c0b3ac915b791e320a10da15b6c996d33bec9bb7eb7f59639b46da268949e55e28c124a09a455844062c54097f8ab309e181c50fa1f3d7b84e5f647eb47af94e11e04e8476c else 0x8082ace92f6687a6c20c4dbed7be29156efd6df0af303fd3fa6bb65d27767926df5fd3610881c748f4c599f25fefde4c81accc5625d4e9f1c2d08f625108dc1331ac8a80ab703af1a004eb2dc7ffc5dfae2d1345d4a19a0ecb947c7b22f6564177e2f15e53d27de66442ac57545f4a2682f2e8dee3a90b0ee57443266afc3dba44c02d8395ee271e97cfa3840b7ddfb9b6e85ba8df1394b451f5463dbff1f8345be02dca2ffe5c483b7e24e551ad85be778098fe919277a36d7104344c197ae2304c54d07b8315c68b14f73850bd41c0c1045883e9d1259060ca119787fac419985060faf7da1cabd11096c07bbb04f44b962c0cb590cdd2af71f5a52706932f55fdd638cfad4cbeaa423edd6f3d537a29b997ab4baaf4ba0a1fdf78c9deaabcfe2701ee523b374ba4ff3bbbeb5263c5a4ea129ac18ba64b7f1969cbcb546a2e59229d99724973d87dc1efa1b62c1197ce345c4aae7a3864a3a92b9002daeab377139dbe67b525abea859b2d359886c887b1c8b5a4e7f4968bb7d561a324338f894a4b9dc33aad209246087c96eae45902b8c8e67d5603a415f2744ab3daaa7394a55f9b1ec93d96befae6a605c79728f71a79d36d5a1c929dbb3ed888bbd8c0d68bf195c2f150bfbc92c56febf4c0281718faff1d69cee04a7e6f25c8dc4afd40fa2c411e8de6118df3f4a536fde3c04a04bc4ae82abafd70eca47e64ffac4a) else (if i < 22 then 0x8c9f2c471ba5eaba89a4a7c47d1a7f264dc0fab4dc5f99304da03f4d1c04964f503ec962c493c6cd6762bf6431d2d03ad067abd44310c5bdfcd1704f69846929675015f446b37422afdfd69da1d6d37b277ed444a7a7f7ee4e4492bcdb9b404fbf45919b8250d2ea518e41c0f2f40b9940f75325a30cc2daa43dfe33850f6aecf01469d8178427c5d1a0ad0025e2afd9de2e01588d6c0fd9a2947742f74d772775d121d19dc69fdb77f4761a539a46914bc5b86b133a2fa1a4c312222076ea0c859d7ec112e83abdbb92c4ab4c94a9ea94f4a79f299150634fa790c2be8488e944b423a5d3284a3ab523a4131d7d29a3827e6e2600746a473fa757394724a2757e329cd39b6e4e6bf4d36de5176a30a7b0c2b474d3092c27c8410466c84f4b14d5c8786416a64d8f1b4606631e27c8616450a8cf6b4ab39fa847c623c530ad164d23430cd332e6703a8f18c3b48d4d53c2293dda7e1a8f28c3b497fb68dac540d34802fda6df1a19ff7517034d239f0c02f2a657f93d08d3464693f1e9572303e626ce415436ef764ad36c06016ed33b997310ff5693752c8168d35b660719a6ad9187d8d84e42fd8eb4676ca224f926eb9b78547dafd7b168d7e4fbeb0f58746b5afb5ea375fd35ed7b8dea9ada09e1a9ca5bccf4173cd8959a505efb36bdfebace12f7d5f7da74d5f2c45d9afa00c5b46903db99a409e52f78bced406a867e else 0xe5bebb8226d01405e9e5fee130edd951942f1945a1f6bb2d01a128c4bfbb4aeae70587f347cb89121e98169c4d942cbf3bd14451453351525d7798fe16d612c5adebafe9cd81d949944fd51fa6c72a574420e9230aa1d9fb7b8ff7eab7fed2037def29d5f582c87fcb7ac4650d51d2793faf7d54ef89f440d1f7fdc984927ee381a2ef9d9ed2f4bb270ecae77dfe3aafc45bedeefea95dcba40972e550a80cf7b7d72b016f28d4eb43df37016c28e9429e3ba301f378e813053986b67a5ca39fd2a985e78f98c1b4980d43f97bf9775c2f39ac12defa3b2695ef3e5a28fee8a0684b4cb05018c7d7f7fa3baa4b85d2d8ebf27e85e3b25228e31a1cdd6b8d7c471e9a46b9f56c3aefd65035cc222c5f9535a687756eef3d25a8108e788ff7fd637a80a37ae87b77f7eb83d29c1e11691b8f687296e8b3310705456e603b3d6cd2146bb72e1114dc4f959c44372f4cd9329fe72db8d1a21ca1ebd81d66688430904c7f8f5bbb1d66682203c9944dedc03c9b766ae72052fed2443a2128edf1bf130711180f943f5b911331feb7193c02307659c30dc7bd40511735120b14f4d933b46f741c5bcfa62d93a6e88d9832c67787520694c016010b2823817ef74b70105028d10394bc092a03eff71d98180103287bbf32b705d10094b11ae152fdee6c20838dda45774118a369d09f38c7a41c39c5b69a00fbe9574e294752b10f8769))) else (if i < 27 then (if i < 25 then (if i < 24 then 0x8050a872451e354ab89fd0d9771b3b21e2918b9bd03a9b90653521f4d12b6510448da2ce25f4488ee72354ad6a722721436412dabe55f508171222881a051e217484643152cb0c89f6243fde7d142182a85110110244c873a4962e45263b3fab64d42890185ac13112350a0442ffec7c10448d827d10f441e2115079954a4249aad83c4871d428f1e491381216a2765021468d12221984a583b062e720c551a3884760224802a19f85c041bc1079833a079d803688bf62d720f16067d463ffee67d428ad36ed4dad421964358c0ba34609915a3d6a1483e28441e8d7fb4e379da2318a12477517555ad42614208ca346098f187623dfccd7b45bd7d560b9cdd4f4d72937ef6b1addc95bbf02746baa791cdda71c17d6372a468de23d41d3238509055e54d9a374b88e1a25b59df632e5fac226984eb3dc9af2da34e2a851d051d69aa7da8851a344a2fba612647aa4948dc27cd413174ece1f1d354aba3b6da63acbd47c8d7f67d428effadfba7d33d75ee3a74c468d52a1d7536420aabcf2e2ed1a2f73781c7eefe3d85fc7e3209ef82091db9f757daaa00976df2f722c17e93a695b38e60ac627ca446d7f381c23aec4e1392c09189b189f18432fd7cfd8fa70cb37faa94a2a13aab528212e5f9c3f5a5c94f4775a9eeaef7858b42f0dbbfe9a168fcfc8a2b8abc7e65853e92b8aef8ff2c81fa6c77194d51103d896c05494 else 0xad9851a3300e82a851de329513038f91e8478df2d9b7aabfaab147e1db9b0d7ea5478d12fb7a559125a2388b8aaf479ac0942896251ed7b9a1ef158f494495d72f9624b28b2311d56d54623d8644c9b61456b42b408f1fa1b6743c22f4bd13448d021b11c56c14bef1a346d993113d6044c4a781f4c722c28a289c8ac8b01491d56faf7a8c478db2386a944b444410350a3e444846ba0ed1239a206a14bab80bd1a3fc8f1ae56f42544e42145984c82e41d4286810594c0f6dc5904509a230d10965f538025145c9d76ad34f349bf76c3f14987e280c1b4c9b793efad0b64f3ed43ce95aede71eba3a1d7b08fdd41c7ae8611e0a571efab7970078e893f7ffd1ea8d206a146087701de2c448d3216a94efd7f43f41d428580e09d49e283994e8af9e1987d856013402ade0d037c1ab1f86473bdd50be8d3c6a142421b30df9fe4a10350a79d428860836b4ee35a46768a953ce5a2ff4811a2a771a22881ae591bc6410448df2c81eae334490db0c75a619da26f55b550fa246218e8c476d82a851d018026308348cf4114d10350a0a43200c7162a4e3e3fa8fe66fd48d8c206a14e4858017f21ce910a2ba502af8dd95b8bf1b8ce018156b0ba5dd6cdf569616429ffea6b2102906d2be49319024d257c876a4d9718534875d623c6a145c85928c1ae541150a24e4a17d7b891aa53c5a22e596420451a3ac478d62ee28846e9f) else (if i < 26 then 0x350a224747821c3d85589473e5d93ef54e0916455cfe6885a36cbe3ac55ff50fe6aba36ff4547de5f2d5bd8bc32d717623f1a8515a3158517bdd3b52ea251e897cf5e91ee4d44694a58d2a3130d1d9c8349cca4682918da08cede5481463d428e81aa5957abc7782a8516035528f1ae531352210352212d4e8ed25881a054b23640cc092464fa4139a3aa2d137520ffd3470afdefa8d3d6a14c774464606389cd1bad842cc66b439462d11a5079811955ae311a2f7de09a24601cae8ed2d33aaf942773c6a9407c88880c7c85cc7a8328ed1db4b10350a2e466fb07b8e1ac5b38911c1de8e7b18fd1ec9fb94222c7f64e9d5430aa563fb463bda6d11c088ed3b258164d428a7485fa489f24540c217bdf7944ae95abb1171e44df0a277efa2a73b0e25a346197d5bcdce92b9084ae522c6c84567063165d428b2085cf4b7a7e01691db16a5144d076c11016bd17b462d3a44d32282a851002d120a3d8bde6e284204600bdc67c922abdf742c7a672cfa94ee8f162c8ad6ab537c2472bd2202caa851bc13c015bd1935cab3891a854a254dbf335894c1a45711d11eff7b72962a226a94304321502a62f637a34601272a5272f893fd5f5312679922608a9e40a5081ea34679b709a246c1a3882aad88fa90ed8f86280ae2abb780585f30ed0d8a3013145d22f0298791fa4441e2135d6a4d538627328d40ca81199d08b1399169 else 0x1ae562da09e877992c7eecd59242cba56996f465d428e83f5c490458499db577675225d569bdd3a2ff8fb66d182581bcfb4cc708a246412709deddb84d9267dcdd5b52981c81eb8e8f92a45875d738bf1824296a21f4cba851d04fb1dc1148ee0c43eea237a54e84242dfa51469b59326a1482a851b047026ff74824881ae5919d206a14c491be8cba616e24f491fd472bb62ee33c6a1402a7dd6264a4c77679d4280451a3c08b84cf6e9c6767d816097ddb29431041d4287c965df32c2645628f1ae5cbee89d4e74442891ae5dffdd127881a0543a43afa08a6f321a18744c06987f4a812448d021b12eebab79de2904210350a5e4857468d92663f1652cc4575488cabe87f6803641d92d16a08a246298fb38ff27810448d020b92f691ed478dd2174122881a050e243c75706220c119354a48d5b4dab3e87bce478d92174022881a05fe23fc748af18f14478d12510915861445f383a346d1dfeb81c58f3a831f69af6a2df691defa08dd1c350a2a2ea5138f1a25d785d27fdbf774961200cb75518c30b63d0a8fc4bd917a846a36eab9a8f3a23c5e931e05f3d5c311cbece1cd4b05db619a6b05316a143063466978d4502d6f0ecc7e47dcabf7541dd850b7e3b13da8bd34324c8f84e5a8513e2f91f1584c75f4dea9d0a2129e3f1ae92872af7e67d428547845dc3ead2c1e9a3647146551daf5766139aa1eeb3139b21c)) else (if i < 29 then (if i < 28 then 0x0ebf0c588c1ae51563cdc1311a7b2dbd6288478dc2e67faaa5c0c1186a891722e3d7396a14ceb1fe12350a404bad13247996d2e371fcf6efe1abcb862119354a7a1822da6788aa6149927d7f9a8651cff6dd3290db14091c350a98545f80617f88a52a25c3ca99be22e31b2a26fac40dc3c243b1cfa718304cdc2f4c1c5f493c6a141b399546c05dbe21d99552707425765827881a056ea5bd57586af8628aef468df26570700cce39eaa891a18fd63e92576970d428fabbbbbd6769956cd4287b9a30bdab12fae22c61e2a64a8cc9bd2745955031aa6f9433a6926f15c5a53d20959008db337bf568cfbe1f7edf69fb1378d428418951a312d329258e1a25fe36526f6f10d59406316a14cf51a3d05352065332ab76bcc19c9ca6ad502f8e540c156cfca851f8484aa1b72db890d29cc460e53e4aaf5712a32ef1478de2a751ca636da98158e511f3478d924afc51a3f84994825cdbce51a35c2daffe9425252dfda346118f1a25c7b53d48599902518ac5a851825cdbf1a851b25c5fc551a3106f468d022e9ff4b82711a827fd3f6a14e2cda8513c9381e13afa693f6a94dcf8a34689706d43dafed45f9315331e354a8c6b3b1ee9c1193729c7b53d4b0e9b441e354aa66b6cebb27606c54f9ae437010334e9ef99e40e022639e8912d93503e951b2a8f1a653363d2e6a851467fd4287ec2a47103b02309c0cc265934228e else 0x264ed4282de6152b7be1a1d8d8abbb03e6cefd727a9e26345aefe97db7918e53ccb9b43dc668b9c4aa6389499a12478d121ef1ad912a7b942514b2f1a346e14b34f129c7da2917a3c7266a14f7d08392f90dc7fc8463b1283866fd5b7a1e9bcaa851d0ed1b95f3ea47468d92264beec8a851defb6072a6f1000767cacb63374a14738d1196a3462997667accce4c7d26cfee9b4c63e0c64c8b09728b8599caa34679ef94b7f9c31f358a9f96c96f33168cc79e9655994065225719fb7251264c24197bcadc383499fc51a3805b3251a6c6814b3281538ccd293156cec8f4a9f70a42a6a7720ab3f9c31f358a5f8fc9cf2fd6b6b8e8171b7ab1ce51a380478d02aec6d4a8b8cc179b6a36cea03882a851d062f233625deb1c728990385e8cf5922be2be0c547ff3eacffaa34661acc3c4180f4710350a324cd58a292aa627881a4571d4289e4998d2a3322e76c839725b6bcf144cea51a35084849e1998d4a346a100f11b30857e43b177d7076d0a05c9b044b550e9311ee3ee4bb12df655d4c4c60317c597025becf4e0acbd341e592df665722a3172e7a51a29adb139bcc6d535b8591b81d2df4e0451a380bb848e58cbacbffc477d75142328965110bb8821465d421c350a788c802e2122b68fc66d8a39c4145b2ed9b0d21fd51262bfb8e29278d42836c4a346b10662cdd5e6a851a8742b32b48a6d3f71baa5f0500cb7b4) else (if i < 30 then 0x31b6f108643c2861bc27e07a02c57337f1dcb171ee94bb9f9d238ba47d3cc20a259c846f47938b31941a31b6b12956a3e59a24acf144e9b750c254db1122daee87945f883cc18560bbc7158d27ccd7df6a478854bbb7b887c4514231149eb05e7bc5b23dd12eb1d0eebd137fe4c5d9787d5f78f5e59da8c62904ec4e7b95dd5e0db7a75d8965d7cf2583781275bdcec45f6247dd70e65c8fed7e44114ab83882a851f075da2b2e8ac3d97075265c45c637dc6fbdc17c041f4a986061e308a246c1d3096e1d688ba26933ee16b884d67968c5a346b1b1d86a2d36d69523949d0beb523dd3d2f3ea3eecbb9e5647f1caf4304f41e50fbf9a939f9dacd1bf5042af204f59e50fbf96939f9bacb1bf2c1bbdf627a246c11c45327fd3ba198f7163b2301b1d1ea7f1e81c7124edc8e938c3388d479e8d7e955c95ac46b66d6c2baf3dc19ae3ac7740c14a4710350a503a20bf3d936ecff83146d21569a44b93c0297168d147bf295cef0bb76f22881a25308c2e30dc473ce5c9a34c10354a5ad1ef6b7d7deb268a6e0a01846eefa0db3b7dea51a31489a0734713137d9fe2f311350a92d14a9569f311c87c7ff7dcdfe57b6c63da341e4b0641d428af2201c6f7a7cefd293ef451ed479f818c206a14049b2020a33ef0358919350ae3b84a276d8e5d3687bed77ce4d19af2ea630451a300d684f858d81e058a9a4132fc8c1ac54fa9 else 0x405ba41d5bc3ac365dcdfe3500ae59758d16d6b0672d124a0f8d024042462558a374c8a2dc4596d31385e90dcff400a1e8a346a131f69d46cba425560bae26ff1a55d74a618d7cd626a110888302d9191e6178e972ca21e641def0eafbae8f1aa539d27aabcdbcd6c0356058639f3546285d330a51a3e4231f354ade16943cce5904b8bcdf17d72250050574308a9343ee83c54b26076bd37382f2b3ef7a4a50a83128fca851f88ea0f021cef8ca607c055d33ac1492b6e944cef491fbe7c8fdcdc8f140218f1aa54618199bb3b586d7f85fe3e81a2cac2180da25944e19052f5008c01b67eddcefb5db9e3ab78704db3b81b28f1a0525504004033987f302b92516ce2516367beff09af5a31f354a5f06943ead591f36d7d7f7085473d07bb82e505bb8682edc0bec2de7231f354a9e0294bca5591e0a2c0f99cb6b7b048c661881619803da437141d8f47e39bd0e989ecfecd3beebe9cc28b0193f6a14befa131f058c0a7eedb662ca3dd08f9c038c5cfb893c6a941a6935b6666be8af59736d7ed6a2a1749a282099111099019443d14b4cb4121b7adf8f7ed4287dd8a7befb2eb68f206a14e83c5c5638cb0a77f3c241726f361ff9a851f2944f79e95d901f41d42830e4b0f280587a87a587f2f402b977ef3b458a82854209c1a8562e9984fea85118ab3d)))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x120d0804a5a44ba32aa2a15aa0569f1e50549e9d9c5b5c9b275321995128971c98962025945995939a924e29901b524f8e248f8d2226574d8b8a8c89581d4c1f552386858784888391828117, 0x90a07028a0b8b890805870c888603040d06848382018581, 0x30400058988090a088607850684028387828101, 0x102090b0887078606850584830403828881⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P18

namespace W402.LongestPath.Adaptive.P19

private def page (i : Nat) : Nat :=
  (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xac68654b87a6aa170edf2ee54059c813c9199460a26cf9b6fc5b6ea7bda3839561d24de02da4a359b7808e06deaad5d16ca5509c49b26572c23ab7121d1d61923837c9549c738328d704daf23977470a23a514dd6445d8526f781d4137d944ddf009e4b0db0a364a6539c0a1e49d77a62c8ab85d7ca2b9d3f55053c91b3e5b69b6d89b9daae9e76f8ec1471bbbf3ce742fdb138cfff78adbecc14ab8699fbf51367bb64d1b6e24ec7fbcd178d17f2adaee40db60ca1ab1a969f022271a8345765da4864d9b2d3855d2798cf05a290be5ffb5703b29466253c838ec3fd585fe96a954206a8bd99227fab76cd9f675ddd2a2b0d420db7891c3cf8adcfe64b15dd770ffe1ffe3f1706e01addcf15376d5e6c7fb076bec1fdcda206165421f417994624bb635d86ad2c14a30c9a6c856425a656b21adb0f5a4d1caa02813626ba25b97741ed5d18d31d5ba299469926c77478a22a510dd64a59b0a83d70174434d8fc1535bee10a92c5fa2e49d77a6282a30179f66ee743dd0940b1fad2e63a76afaf91b62f02dd99d77a67bd91e47fedffb658f49fbfcad20bbb68d24ec7f0f69bae8ff1d681b4c1b129b3e8417b9860c16d971519b2d3855d2798af05a290be5ffb5709a109d8802a4f785fe96f197eda406515ccc963cd1bf65cbb62fd076dddaa2b0c5b2ed4c7891c3cf8adcfe64b1ffc753fe74dd7f329b96e15b9eef4b5ffa else 0x0f7d74ebc6187abf3b3027d6283384124b7c062b809cc979512b50f9bbb19a554f7c0fc7f6c2fa9d892581b26a06b47535ab9e39337baa1e7a22b056a1bdea09744e2926ad4267a1fd169f4039251d9aaadee8c604f629a5a41566e84526fc236d8936ad7136a27fb0f215433ab57ca96a4cc94a57baaede1bacbb5e3c918cef9ec0baf70956bee2288f7468aa1a53be522886aede1bac78e5ebee6a2916d6ebdb8b4c24c71abcb3dfe207adbba7e58e422d3bc530a718e6141bc13043ef5d99a926f446f7041aab59cdaa07aeeddd9840633bb289c05a093dd1df6513932b516b74e71423fbd9f69ec97a90fd27c631254b0beb2e2bb65fcada4e98a14f33b209f9000aa1140a970be40451a7e46a54adee440d29a7ab66d5c30c3ddd9329e9d054f51268c7142d1d9aaaa676f5de3b817d4c3ab5985435b41bdd9820a799f5608d0d03800d0bedb5aa9ef5ee09fc072b5e21a453cb97aaa694ac6c5dbd37a698ee7af16ace1a268a9395af34d22125500ea96a4ad1caa0abf7862b5d7747d39b1adeef0e70a6302f368addd3ec3765d36ab5fe676c7fe48662b2bf56c2df759352de3639e9701b7f652b6b2a6a03caa298289f9a56f85f36e46a87a4550bafa25982c994738a56b67468aa9ad375b4afb116fe17cd124c26bb6652ca49ab237d8dfd5bcf2bc66ab81a06dcda2a5999e81f534e3a3455bd5ba02c8ac9b48395) else (if i < 3 then 0xc52acfec0065518c62a061a07264c765ff28f6ecbe329c3136c6d033ee16441512aeed2a2c1c696ae5de658182513d58405666428f9165811bab19dcdaaab7223892768b812380a33da868089c56e629a83c339527c0b927fcd39fd1045448fb4a2b55cbeb9f68f6ca3d91ed9eb898f4e0554e5a6186de52579edd13e439e10894418efe5aa1cf0352d1b8957b227948c1d20a7d2a38d6db2d68e59ec03ae9c996053d56b28a97ae6f4fbf3b5667a92fe3c452c5438528aa57016581754fe7150b73445453b97b0685a1a7ea29615a0eca3d53d2aa7ae8d39cb73c04da70cf6caf35809e4836a490b4aa1e7a02e39872d2b11e55b3ead30ca75e8748863fdb3e251d9aaa5ea23858d90a974eadea1d554dedba5a8aa3394f9af398c73d4176e72a271d524c94eaa8eac55bbd43907f0517647bade1b62fc8f6646a6b0db7bd7b32e5488e49a716ed7154f552b468a2e39e481e2ec7459d931fe038929fbf51b5f2fa410e63d2a959f2a6aad7321c3279b092152d9d9a556eaa7aa1b7f0cd3d8175f496530045904e57aa4db5abd1ef0e704e33ebf5ca2dcdf13638156e9eddd37f32251d9aaa5ea2974d4987a6aa574b609c53b0746a39a9eadd6ef1896ca6a44353d54ba63c58f90a209d5aba5435a5605d4de952b57b5ff6f89227b0d14aa004d229852b5df952d59872ba925fceee4d25397cd90bc1f892a7e5980eb80d43 else (if i < 4 then 0x7ce390b46ae1d53274724ec14a960e4d55af560bff638622bb6452ca49ab231563a5f5bc6084e1ea11e16fb97ce39872d2a1a9eaddd2d939252b5a3a34554de9c2e15bc7043982f228c5966c4bbda57574b0124cb209ba657334e396cbd1a0db253a1aad0c8a3221b628cebd3447e75102e752c65c94735328d324d9ee8e14457a21bac94a377137bc0ea01b6a326ef86bcb1de295e5f68d9277de99a228dd76f169e64ed703cdd56ef86805d9ec574d3f7f430c3ed6d89d77a67bd91e47fedf2f6cb3c7a47dfee6d8ecda682361ffc38da68bfedf81b6c155356257d2e0450e34068becb8a8cd16bc2ae93f4678ad9485f2ff5ab89d1523b12b641cf6bfea427fcbd42a50b5c56cc913fd5bb66cfbba9ea74561ab41b6f122879f15b9fdc962bbaee1fec3ffc7e3e1dcd2f47c2551bac9b3c5dc744e79146ac26d29370db669b64d8315413126de24dcae0ea31b626e0c059a105bb6edee4c41946953aa5094edc6146af05aa7193ca5e50ab9672375a2f3ee1444f1e6e2934ca8b933c9e093156fec544d3f7ff3086f77de99ee657b12f97fb7a7a47dfedab5120e21ff355bf43f89ee40db60b1f1221b2c32b570f44736f48e9572e8a147b2786dc74a30d056b2d0436f871ec94ad631d99fc2e94f02f8e658e52846f1d47fca273073c3536de686219f6ccfc946b667a02c92992b5ffeebfb4f60cf699cf60e4388090c94 else 0x254bc7a448bab31fedb25fd29732fd871ed1a35b5f9a035ab05602e9d4ba7d4f8de8f2774cc8e7d9e26c3acc46940f56ba0248a7962e550d295957efbd033567fdd63d41ee66275a2194463aa5144aa23452d560c52b82222885aea6eb525b375ef765dd6a9c5865bd70e9f0ede9042a77fc9eb6130bfd12ecdc0d62e8a3cf01dabcfa8798831ed1a9e2044aece98c5600392ce745ad39e75c4c23dd99780f3817f1128ce8cc57088590f372815c20ea945c8daa55e49aa67493cc0165556ca42796a901da3c920e00b66e5cba66bd7b02f3c038a670e9d05435a59c72ba7aef9d493f9d88cd3639a54ba7962e554d29a7645dbdf7ae177f3a8175c29353ba424887a6aa29652b5c57efcde96e3510db0bebc6362cb2e3d36939c4d0478e837809862a43ac6488a14774d51be92a4e34109f4ea07515ab9e19337baade8e6c22b0563bf4447fa76c48ba92fd27c6c14a9633b913b5aa58f5768899534eda17476c2fac2bde0e3db20979235dc5c0a533e3a50c3153d32ab427508e96d3a24ec9d5a85a79192da7459d92ab51b5f23235add0bb27fc7b2d18d0fe8315af10d2a9c54b55530a56b6aede1bd35d2f5ef54cfa52268a9395af28d221055008a96a4ac90aa0abf766ebee687a43c28bbdec97f4d3ddd32cb5e6811bbf059b56fb5f377fd946f9bb6c42cabb46e3edd534d5b311f2a96985ff6143a76d5b26cb82dcb6))) else (if i < 8 then (if i < 6 then 0x7cb21c568a44e72ffe4ebcdd184f334d0f570a65191d5312c5518cd110a394309a53bce2e8568c348a2e85e8a62b85ee8e4409520ad00d0d0f33256f3be56dbf4ff3fbf77754ef27fce610066a2316a81cb18e8d36621d3b4e61f7098cd546ace39b27db69dbcd8d75e7d301953b761f5104b18e1d03d831848d61e68621efd8683b062a0f20e2fe7444f7ae5ce521f6ae1cb8f65276159ca9b5a1a70c15a5cb11f2491e54cff1540b1c093db5a72803ce3de11f3be54e889e39753a51de22e588e85428773a411e7a45a00c72547727e8d3aedc13fd8964267492a54e27b0e19c50a97cab1c728845b6320d4e7fe0da794010dd6176f0b521ce1182e8d01be9aa37d6295cf63d4954b75b380ad509e0bced09b369d5835144acb3e5a2b128ad10e7a128c7447d3412a553d3cc8f3daf78f23a947bc2df59a968184a6b5e8522eaf5249456eb41a13ac1869e088cfe9416826c6a9526a0a8b52a1dbdfe21b31dbd4a2927add037b5adf9717f3aaa13e44019e4e84fadd41ab8279253a7a6f6a674ea9014fa842abbfbf704d6d95bbaace6c997cecdf64256eaf6e08e1d0fb13db1d4b951bfe3f874a23a9d4f6eb7b4117d59573d4fa756a257ae9540166eddd81e18a7a615d0da2492b59269c7a4534b49552f9e20d736ed9bda4de95ac95e5beb60b6774fa61cc9d1725ad429b91a552baf9639052b583a3455bdd0bb27b039 else (if i < 7 then 0x656ea5a83a467328c45c8a1015cc8d2980eef1ba4ce3103b2d3aae2d3eb2c723ff5bfcd33530bc6963e8f91ebd31fabfb78c347f8fdf4fad86fabff963db8fdd03dd36d43fd0ff63633cef06f50ff49fc0b61fa7d9bb7fe6d9323a24aaa318e86c8cbd3bd34ea073bffdb36d02582bd11c93565723d0df13fe2edad29f5a53aa4809f66fecb5465591c57de9528a2926ad4067fb727e6c9b400f56b602484b3d373b5bf52ac91a283b2c021dd56d0bffb633d3bda7f3091444499446eecb1172855c22ea945c8daa557a4d73ba285674b0811b4731d039cd40772cead1cefd7ccffef70c56b27448316948cafb9ec8d644f998a2a54353d5d4aede7b27c493952e9d52b292a5392953bb4de9cbf83d2dc70473d03881fe016d98d8c653d2a1a9ea2533ce6487482bd0597aa27f4a3a3455bde4ee9c920e4d552f911cac7885904e2d5eaa9a52b0b275f5de98ee7af19681ce84385f7c4fe7c610fb2f9ca3c485a48575bb6d423e5909946374482194605435a67025d1d510ba3974e37577a40052caeb8684d71a9f2c879522d1f98bbf136fa7e36548b02b639d0388c43af79bdad971b22f5d485a58b7f713f2d44a6aa57de5d4b4629d69fc072b5e11a4534b97aaa69453b2aede7bd78bc73ad3c513da41ec64f4376a231962c7a395415126cce8906228c3a86a4ef1caa2047335856e10dd7c25d1dd91024829af1b125e6b else 0x6067215deac6b831fe667c9edeff9ece038db1ce40ebc08d3b158575061a83ac64efc696e9dd18684c3403ebaa87de3d511c686c8c5b7e4f006bd5b771e0c6099c730a56b0744cca909d296d7c3afe7b22395a4e8b3a2557a36ae5e532feda4743494987a6aa9710cf2958c1d231a97bcba75b7e4fff855b6774e8ce8c2edc30fa0b370edd597abadb592b99c6b59239b3bf1b26350ddd39fd89f2ee7626b671ade4b4b35685b071621b2777e3947468aa7ac9e2296985eeec1ed47ba27f4cd1d2a1a96a6a57efbd93dac6a3154249a4438a210d21ad0469b0e09fad74dd6b4b9375abd3bd0709dcefc4e73d511cad0c0a221d520a6906291548730a57ba6eb5a5c9bad4e9defd877e09169abf27b0a1509950223b64b4d22a3d251d9aaa5e4a3c24ad0150fd847f4a3a3455bd74ee9c920e4d5543bbc63841ce571851c7c4189d531451c22418c58f23f55c2dd268c58b3a1443f7f33548f103e87aaebaee5d2f9e3af50bcde56f59c296dfd36c283990b1c624c3c801ed3d7bb727d0de3d059c938402ee42d2fae61713fe9c96d5672979da9b833958f14a219d5abc5435a56085ebeabd39ddf5e2539ce237d3f11e2455484860e9dd81d9fd51dea88cfe2806d6719d624a9e4a43209eac004a211d52be424855630a56b6d275f5debb5e7c8acf5ab68c4fd3e395456126d9e898824caad11413699412867a46a395406914)) else (if i < 9 then 0xd54bea6c3c251d9aaa5e52db395d09841f413a26fc78297eb6d49198dad5f7de29bc2762e315434194443aa6104a214da00852ca8bfad298a275292c1dd3a548f7ee6aa7a7fc7b823c022a01aaaa8afc5d35d4897271ad9439a49474e8c7fffef7847cdcc731a28095b39db5067d723e746e9c920e4d552f8df1947468aa7ad33c611eca9c924e4dc33cef09ff044a226a98384a303a5894a3240a23dda65010a93bb9408c295eb7e2d2d1ba15d6bd53590e4bf2fe87863b5dd3197e4fcbc38cc01f2b1b45a94df08995c5778c0fb4f7ecdd1efe8cc8a29522a706939474a09d29d0648b4fc8532b0accc18a970e29424904a96a4ac14a5672f5dec825f7a0f518265bffb7a9a7e3191460c24ca209353a590126c6649938a31126c74419a51c51c350c668b4222888d2e8528528453a8272e8525f14a19bd25dd1ce4273e77cd6719192f73fd11f7759541b872fece3c59d5e1d21c27c2992f7b45b761cb5869c4d718a538cfeeedd313777afca1173f3143381536cf96c02630d0719973c40f329b60c31fdd419e37a599ce584b83f0b35ff1e6a5ee85614e73e4f5c1912a09f7d33963886db9864fbda9f8e4f460b6a0cbd7767f7a7b0ce4063aaded4cede8dd31ffff4fef774839c8ed24a366b85de3d51ac952cae9568ce29271d92be39d54f7f4ff8bb7cd34a14d74a988bc8b93015524a5aa1c7774fa0272b5be1d2fd else (if i < 10 then 0x3a3455bda4b6f2947468aa7a4995cd2959d2c8950e4d55af5eb73a5d6f5b91c8e6942c3d6ba54353d5ebca4d6b352ba2385cf9ca20ea58e998a2952dcd2958ca0b4fe16da44df9ea294cd12a821d1b951a956cce35d24a99b58645654551faca4355779c4e89aa345435c711f2b94652d2a1a9eac5cad2e95e3658e1ca5780c8381d9aaaa676f5de7bc65580aeb8d343aae2e8d860a52b5fd29e381d9aaa8614fbb97aef3df023ac1e104788f395417a3b1c952888a2e1703a268a5006a90e207524a676f5bd160a9777c2ddad128eaa451be1b2aa4ecf03e1683b859c3f5d4f8323c176c07cabe0e8c05af520384a5f2d70fa7385c011f229e9d054f5d2aa9d920e4d552f9d3c251d9aaa5e5ad74e56baf21540d2d0950e4d5553bb7aefddd51e97a6ad4ed7c3561479b412288462482f5ae9d4f2a5aa2945eb6a4e972a5d4b58dd1de9713d5f455375a75bbb8a662b90fcddaacb5631251d9aaa5e1ad998ae1aa54353d57b8d2aba38638a960e4d5553bb7aef9d10c7142d1d9aaaa676f5de7b14d1f404caa23c4a30169fd2c90aa0100aa228d2000aa11852178829c5eb3a9fe6cb3f7fd6e63381bb53b81413fd71cb4b654b9d4e6d29e2b34511278bfefe3d511e2818fed213d5a99594ac4271ad8439a760054ba73aa30b7bff85bdffefe9bc039e9050feac77eb66d9592b9971ad6473482169fccea7bf27caa7a44353 else 0x1069c18a0e4d55afc37afd9c5e15a277ab50ec68e9dd737a4f885eaca243ca898ae454f58a8db7d4394b08b148155aeeb42dcd45b065adb46a6ba5553a953a465b6ba0ede9e4206ba57ae5788954828874a838ae008920012254a8537235aa565e69bd9cb40a44da9d42da0301b965ad8c4eebda0124520222d29ae2bc02648004084da1cec90f8973243f238eaa95d7ef939376df49cb5248cb2a67074b5a7c276d4ad1a959349caa5eeb91d33beff492148a3c59e1d20beff486149d9a45c2a9aac5a35cf7c6b8c5c759d49d65a3d06c58f02e935aa9954a59f728a69c7468aa7adf5ced76043953d2a1a9eaa5324e4987a6aa97c0e6142c9d1a85ae54f5be97ad84383a5e7e84d6476804c42aabf5af3e894e770d2634cab56e734ff6fa121a67ad177a421747ace3db003bc7510c721c97aa71218df12a71b9b2130a385a4e8b3a2557a36ae5654a3a3455bd5431adc549ec0ec504dcb80e4d55f76c934bd525d76c426099920e4d552f216e4192920e4d552f454e912810cf09032c9b2e1d9aaae674a9a8244c89b6084ef3e3bd938ea667501659c9ca0ae9acc144c72b644a9db3d4a547b63d6989569be6c70e2bcc811f5a5a5bead203b51da65c1565d0516809eb3b4fe74f27a995318504c2e9d054f546cbe048358e495a05a74353d5abe7c091cdd1ca56baa221703aa464694ecabbcdf357e156a7e7ed2b22794a)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x691e81dda35fa8fa04e28c1ea7a9d4661e35c6a58edb4b5f687a0e597f9c858258808925be6817c8cae32c11c4ea5e48e125114bf0f6141f9d533cc5f1f6174ff4b3141a474520545a422d2f34681eef8e7df298a4f8f2935f2e6e8c952d2e4b69e33703dd3d8ad7e308d0e9ba3ce7c2b9a7febbcbc9d6cdc658e7e0259dcc036e1cab1ca84da13b4c4bbdb38412ba3715121a122050456b343224244e855459696088344c45ab1e17a247a990c519365a5221c6d21c15ad7a8b0ad99cac689c5cb426245aa1a235007a8a7fce9be4f288903c3e85c8d64a6a6b6b255579323a693788b43745ab15c8e9c9207a6a0a89723d1744cf4cd15652a7d61d67a120169842c42a5ab932d89ed9ce74682c84b1ce76e86645552e8d4ad16a61207a500a896c4a29e92d295aa107bad58058450a511cad7051551c6580503e8a4e48a7406d4587be2cdba7f8672a89a3f43b4a4621c86fd66aa5aba56b7dccf6d2d3bdf2b84eb04232eb02e48b040864d1a1a9ea0d26178dab0b891609c962a193074b9a5527cd159106b1e8d054f5ea35757aa588dec14260970b7ef2ec0e6da7089b93b44d445abfa24353d5ab3789e8d52b84385d7af18a5e23126da68bb688446b5774489533a71533a77d2a9d5ae44adeb872ad70c5ea43f246babc3d24af5ba1e554255a2395d0aa1c55c4998e561ae9a147b4261ea1b3b5d2ba72b0a41d74d2be else 0x6e4f894b6b56a4bde4697dd03cd57b4bf48e15bd943c7dd03c823cefb70bec24dfe85145e4d140f2b4d2396bfd9bed28716916795af560153d893c7dd03c021b0db58b1695444b55a22de4691b342f1f344f6dd0bcbccf2e0f29c90355f204f2f241f3e8bfb44d455a3f9ed607cd53bd9e44af52d1bbc7d307cda3c8a49e4dab3e681e5dac35cf25d107cd23cc7a838a5e399eb64e121b344f2d92c4e2532c6f3c1b348fb6f5b4f1804e89d36179c6b85e9ca2378d4700c35fa467bc0039e351abb433455a329e74d03cd2b708d82211e30568188f5aa57129d27cf1a483e6912e574ebea63aad17544717af9a3a69b2785aaba44e6f49d16bc5d307cda3d879460ab5ea95e24907cda38bb546fbc40b19348ff2d7fa9789171d348f2ed6aa0f9a479863d27bc4d39a6463fcd996896221e2d9a079b43c3a681ee59f733c3d403c7dd03c0218c996c39f5aa5d9e14907cda3564a9cfec703794a3a271b344f8df134e309371e6973dd1ac3b341f36896265f68754e3ddd977c394b000719da6611b93b149256e78d7b9a7c49bd0d9a47b073a2ac17570af542adf0274dbea479b141f348f4d74a932f36681e81bd9e136ad507cda3567dd03c8a4d71e1c19c53bc74b8946648dc97fb922f6785b3eb675d67ea2bd9848e5393e9cdab78f38cf14a378f02a67f17615d20ad946c5eb28d20dfcbe4b661727b971ce9974e62ad94) else (if i < 14 then 0x977db6f2954009a4434a97664ba92c4dedea7befcb7ceb58becf5600455004e990e2a5e1524a4b430ad6d5f7a676cfdabb796e6f6dbfe348fa387a772a3ca54a1e375fd8b14e96ca56316f6a1ec553ec6965c42216c5a33b51e3eab4d0f4622fd456ebf20e6e5d9edb00ac7caadc74d3ddfa222b6771a6cabffe33a51880b513a55c6465148f93e2b6ae3c9d635dd600aced4ef654790ef442a458d7b62e2b558e3c97ea453b3d0a8a9b5bdbba6c3097a29c1bc5bab64b562e35a6ebf2521dc55fb84a5cccaddcbaaccb4bb5296b4bf58e23fa6553ddf417ce76deed645f9ee4c15b5ed8ba72ebb25263ea7241f117deef3fd55ff8a83c151cf5b85cf73f045646f1832fb2b293273bfdad2b4fe122f5ff6965a9710694ebfea92deb6287146bc73f71b1db12acac906553dd21c5dac495a5b2ee177671b25ff8d3ca28fe7fc8962797ca3a79b2511cc5d3ff85adcba67a3af0dcf15abefee39dd8656d57b22edbba3c3771e3177676aa934f2bbb39f24918f052a4473d27bf597b2a6b53da98b955114ea2b1842fafa079954818474863ae339598079481b19bb7f74019580b01b11416048e6df26cc416977db1f5b2b84f3281caf69ded3b430f54c61a639d81ca586d2b2b8f40e5241366a8937aed0a69452656ba622de5d1e017dbf36f011257024494a74306cdd368844948dc4a483e792183e6d1d9d174f2b4d2396b5d else (if i < 15 then 0xcd7a78253ad5907233a56a9db3cd4769169fcdc39cbd1c95e7aff83ea73cc9c99b51bad8b398f567abc5a9585415af787e4f23e26cad34cee7aec77787a4b5f0cf7b188ad26be5c45a094f292406a5550bdf3b507bcc8aef73e213505ab5f0f1f69fadfde1b9c8d2471db19c920e4d556f5efb54b28a7865efd007dfdd5f393e2ba3ef708471d8cde8e8ad57ae159f4b59ad71525cf64eae2a8fecdecd839dac951387a4956ec2630ad636ded1ea488f517d9bed389c473b79798aef634a569eeb68b56b87f6a89e773a0e57a5c3f3fa5a699a8d2922c5c9df6ba569360e92e2e4e7e7587b7c776a5ab72c6c95a5f431054b87a6aa17be75ccf731054b87a6aaa9dde5f66e9e8b2dc8695aa97aade4b4aca6e4df6b25a76535257f9e57c5b6db504a393ebef36ecfee3975f76e37cfc2dd6ea28fcff58253d2a1a9eac5e75236251d9aaaa6761dc6e7b28f56b8f215403aa49c3425e5d5c2b570f876859de7fb64852b5c3aa460694cca94ae169eb577f31c2f609a564afc3e2401d3b42eb7e7f9fbf3fad095a79492c834bd5d6e8f4fe75b9de5dd9a2e1f53b47468aa9adad57bef14f97beda6cb63ed638a960e4d5553bb7a6f687737457e3e7fe7a5f1f9bc20a769656a5af1f97f4cd1d2a1a96a6a57efbd131eac70a52b5d3a34554dedeabd777c7c6a957de4fd77c7dfbd5bc99953b6746ad952d5d4aede1bd27deb3c3e else 0x32d3744aae46d52a1bc3ed2ea325609a4ec9d5a85a8584b1769731e9d0540562a4ddb5cc7eb30e7194b6fb73f7fd951d471fbd7b5e4e87b3f6ee89be93abcad1bbe7c15add73e290b466eddd13de34e5dce175c14a97568765d732fa63bb9648a7b4bd164ef6d7073afbcfb1f65aacb159f7e552ce5d5697930e4d559c4d75a15d37fbc5a65937051cac68e9d0544562415d6a3728e6d3dd7bb74db3fd4ede0c2bed04cd74a6470fcfda9fb34ccab953e9a2952e9d5ab2544524d2a594d375dec9cee570e7ddecc74750a367ed79b74337a6e6ddb2c834adbc134ebe582b478e9680693a2557a36a151026cf5dead0346bcffaf01022edb629e09423f20f96cc344d5f7326a33a69b74de729629a563a59669aa6d27f7810a51be3ca6ed26e9b020e31227f8728268dea4c56bc7dd56dbbe97cb244a6e9985c891a9c85c9ff039d8c4987a62a246c93bb74b67b3b74e360e9d4725215883972a95de1d28fc6b49cad74e990f29541aa22fd712105ebc6688fbb37597747d39b121ed551deb69bf0fe4a24fb5af96cfdf65a6794a9e6991747a59d93c8df6b35095275a88aa3d2d6fa4d517d7be228f273e98dcee786363e37da839da8ce7fad17d2533bfd707caff51b9dc296c3f15cc92e91d66d6caa5a0cc7f75af3cc54de0ac773dbd44aad6c7d91695af33c382a7b373bf8eefefe531399a6ddbf5a9de79f29e59d8ec834))) else (if i < 19 then (if i < 17 then 0xc66e385c39278df38a92bc6d8ec5b0723e2f86edc5307cc94963b78bd3b2d0f3bc47db64053eee0f123147cb7137b2cf97cb02d28d97233ce616e9b1c34cd5724b76715627fa246977137dfcb58724271d9aaa402c2149edbaddc42f63e2c99c746a39a90ac4ee91ebbcdd4d7c3ff1dd3438261d9aaa90b072e452194f56b8746ad15215886923a9dd90d83572c5191b77b7d3741738c9d221452b5baa224246827587f6cee3db9db7bb89873bef3e58d9d2a1a98ac46691d46e500c16b902b122eeeea67d19072b5d3a345541268aa476c3629fc81589d1701161e929dd430bcd74219d8f957d310e56b87468aa22b14524b51b144344ae40ac834bed6eba904ea37d4ea406b6b39b92777748b0b2a5435395111c92da0d8ab521572026c0ddddbbdd743c5af10a201d9aaa485d4848c9ba812c0bb922725721dddd6e37ed706a5c15346f3fe7161a156fc5889bebacaa722e7dc612ffcdba3fef329ec865a6690db372dd759ad56acdf21a566e0ab8137922975e6b741542b6f79f66fb9dee6cdd9fbbefef3f5822d3b4f6b2eba64beffed5ea3cffac5027ef74e67fb9221df73c38a4f7d1ee39b180699af5d4aee7918f7bc29ba99c3bfa2e58798da3879a2fb7bfcce8ac3f5b154e353d8bddb2ffce831d660c1567d38cca39d6d8de8fb50f96c834addf42f7b4e7cbede116ee6cdd53e41c2c96413aeecedd57959f335a else (if i < 18 then 0xca9ed2e262dda775432a8374c24192486f8a934ed3c90a21677282a8f9aabcb44a485241a4c25bcd45f9d9e3019d5a54500fdff6f39928da291a8e02542adeb7afcd02e9f353dca69bee3698d5a99c4d1f9aff9fcf84ab6d9fff20bd290717c3f057cecaf0d0bc727671d3b5ebbf58e5acad8233ddc5e15aba11ab347653266d8c4b37563a1be36ead1b688c586d7a06871a78578c95b38b0fcd6bddce5e6993b22eeef278f12ad1c6a65385aa76b5fef8e6f331d203f1ccee219e59681cee3e299d0aeee06ed3c9faf873663c6f697ccd43d18a67fd251bdcb8fba03b2c20d5ce61d62f1a1fbcbc73ffb705a5dfb27b41e6d99577a6c1fd39894cd354e5dc8f677d061d8d1d1d9649b1935162b70db1a38c0cbb6d851d85be27d86dcf697000f394ce5aa98c73a35431e9d054c5997672abc6b72e4ed35dbcc594935687a13f371dcffada98ee2d8d63d2a1a90ac47e930b529ce292c5d3bb7c5ae9342fdfc4d14a970e4d5524f69aa41458977e8362aac91588fd74f7624b1f5096e259655f2a3eb89b520092523a45293a66fc9c544e3a3455811865625dfacd56a468b40f56b67468aa82c21093d46eb0b0c2e40a09d3e8ee54f160654b87a62a12cb4b52bb4131bbe40ac416babb824cd4804a144dcf4987a62aa2b444270e75f534545f86225edbbfbd7d78d2d84d779e56a20f5e32dc7437d565ba5b392ff95c39c393 else 0xb1123b13cd454e94452eacff3a9f68ee681296bc3b64db79981d160aeb7ca3e0a1b3db52ce288ff29eb5abe743b7d85839e7cbdf7d59eefe52d7ca79e5f36156ce46ebeb8ffe9ef3cdf6d32d7d2a8ea3e254e054dcb838e1ed535ad4e5507c8a3ae4a8ab2e5678fb1487caf3cafb3752f7465d0f25db51a549faf3f6290745292b6a05a14a9464f1ed53545cb4152e5bb75784b8505c7c5ae925152e5416dfc8054cd34a3e0f4e2bb6970e9b4bc7dbcabeb252a80a2ecf7cf6dbd4e247d3f43ebc87fc365ddaa29593990f1d97363e1aa5f0e11deebaa71a44a76cad54c65a29339f41a7b5da400720e7a916d0d1723a47caed2dffeb46b456bbe7aad973342b324d6b3578cea5dda9e6ce31266cf577ad46b2565a7b9a1daab8566ce21cb6708ea68764a58e16e974e07aa5c387cdf18ea77c1535c651080855a524b26f9f1a1f68cd1cf72e163f652ec4c044abd8ef62951e319767a34a11be56457b4a472bcd7ebec7c14f4b6e97484e9f4a90f92b325b324e053d0df663e574d61e7a982815effd7f904aa6774546ee0a8b1a15659691bac2a24445899b64a8e0fd360d2a1a2c227045db24a7551a9f92b6a768961b9ed25aad4ec1abcd299aee982d5a969bd20be4f47bd9ac3da1ed016dbc3ed0fbf5c814df98e2dd9e15bda5acc834ad5ccaa3b171d45d9f563a45d7372cdf1917930e4d5520d6aa5c6c4b0a9b92e2e5)) else (if i < 20 then 0x591bd5a82846a59557c62dbec3dc8fe4110cb71561626f14a0a2fed44df2e0af61a3f41495a7eed291ae585b6a27732a72ca5ed5f42fc7ed19e926956347301c577c872a531499baaf1c991c3b8211e3a1ba14c5a5eed29153fa4dfbcb717b46c8475b11f23f9383778748a47392a482a4eea81c9aba278d15a42c2085cfefe05d16a52358f00f43ff1583d73d036e77da10c1a05814b5a2fcf71f93c34943e19f2251d488b2ec02e5739462849788d99227faa7321485a12c5b0ee050148a9a50b6436ff7a6dba806453128d7f1ba5c2322182e8b4237bcc8e111468a1139d56f76e948a1e84ff267fb6150250dce61dbf2ab2953b2f11a98e36f19bbee195b4ade286fa388f11b262e0edbb01ccc71dcd692ca36024fda02e3d812c170c296d989ec58a61cd132260741a1eca42db293d8b17d11876d4c0ecbddd7a58221c4a6b83198a84c095b1a278c639bb62dbf3bac889b0b371a4c05ba88a1eb08860306ffe9d3f47bfa4cff95e39743d82d2ac72550eebaa56533e831fb9362e47c84c1c28e1cc402c171297204c311b23b93cd6d2eec369e830623d6e694bc51f176cf324e194618c26aa523c46418fcb85b00295bc50e2b1bdf79c5f2f477fa9fbe6255ecbfaba9f04216acf22ab68def682aaffe966be70cde099b7dd52de71b8cf2061bec6ac84631927bc6fb6f39df3923b6ed7cb11d362217b9b02ecb79a9bb else (if i < 21 then 0x9c56c28441a59bbbd94ab2e5df523d79e5f03aefa6336d69373c3087fbba9c2daa9c565dd9b6c00e2ffd913c3087cb8aa3ac5b5cb91bdcc15fddc496bbfb8c70e5d9723a29e4ec554d7fc7716339924d18c70ecce1b4e23a29e4ee721c491c3b3047682786dcdd67e4147cd37ec7716339826eda4a90ff411ebc2b44228f539d7177d8383475cf19c58775f02e8b3e2358f0770efd270c5ec772c0edae1a0273f83c36efbfffae71386728fcd3b20314c7d14a51de21664b9ee8dfe7b17fcb96436f6e879ad8bfcf6365db49b77b536df8655dcfeb728c08cce1b22a6fc38b1cdecd1163445eb99bdd6764500cb8ed354765d256ff977594ed56a664e37592e718fb26c7f67c38b444e5188c03cfb172b4ecdf72a56c9522d3e1b04dad928dc81336a272d072a5889607e3202894af41b4ed291cb607e3b0fc568c88d82a1295ab6bd0b2b26ddab6fcee4ed5a8a2c1d5d7d588aea372e099be4effd3ef8ce3350e61b795715cba6e695964fef89e4245221dc07191fc9883a81c7657b2b9cd85dd22960623d6e64ce37bd8148f3984d5d28cf829fc402bfa4d842bcd44dae238599e50a918ab142bcde26478d2a4543ad21545f126e016dbc98c0aaecaadba3d23cf647592a2ae7484982c5bd22d072aab2aaaeaeeb4b24c2a1455aa2852a59531595114a8a23ed50d57a02d8b93f449a60aa6c2ebe49bceb6e5def008860b74 else 0x781c57b5e92bcb1167626e449489b8f1eebc52cd9575615d47885a39c3f439fd4ddf7df1465086518d30d76d119f934e4df71d72d861e7351e3c0e07a8fa72c8502baf2022781cce2bd71077bc7bc41b04db1c4fe07997e5c82342b5398ed713cc1d188edb1cc7dd09a2bd32a54b7f101cfeebfb19076c1ce9c3e13ca1c1e17cfa70f8afedb07110d7166f02c1f13f1c36b7c3c64170fa35fd4d9f774e0e2d899c024ca449b125d9c26caa3e235a199463c24d802dc3766339d228d65c9f9142b926dadc1d561251d250d528558872868ae6a61465f05ae381395c9652582e11250fcce148f1baf8bbcf08560c2591dd0d5207fb4e20d7ad200e71cf38ec6e8bc6b7fcf1f1b7e5962f971f7fb9fce9cdfcfc7e6e7f06a1d1a22d1ae1d028134a422d64b3f6ed33c576c210a71cc9d9b9c8528da86e28780bf96742fec1207488e08017e78a51c56c74f2cf70cc101acba15531f48c11862962a86b23fc1f0c223455d0386e87311dcbe5a7b37f863b3622a560a54b5352598e1bcb011f198ec4e5f26f3f136442e962a2c3c0ff4cc913f874e689d0549de348ed2e101c17348e3b3e9d9c48691b41cad1587e95e508295cb7398e2bcb711f19ae84bf5c7effb79f093691ad2093640be0247712a332d069fc2db29315a53e235c39946b526d299d4ca8a073379623ca6473b2a0aecfc8a3085bbc2dee1363eeeeb0624cf427d5))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xf7e7d3f23f1c1847e49442699460624c9451f51931652b8932cc8de5b83e235e41747734bde9ca213ccc90baf12d797cd87605c8e3f8d470db7d5477de36faf73bdf9f180e9f4f78902dc313046539fe7ef92db71c3fbdc93ce721d006ca1f272bc189f13c4e142642c2ca89e2c4cd73b6bcd2799cf0270a137ae443f626f23427ef7b1ca0c70932414d8e853d24c86cc2a2c65a1c644ef416fea9da4eccaf9857ca54815319cf7a2373ba9e414c6f3dbb249f04860912975467273497b6d9dd7c42bd3a9cb9d1e097815733919ae6daf0e97d39fd4f977d3927b0e57a50493e097ca06f6aaf139aeb8dae5c6f746d3da1249fde4184a6ca40705c02e34468aaa07184769733915d1d6ede88d4c2a5ea1c476a7781e0b8a071dcf1f12d277a238dabd94ea41440091441aab21ca925eb5e67722786db388adb97f37ef9d3bb3f9f96092d85e6da7c429d084dd5398ed4ee02c17141e3b85ba98a484e84a6ea1c474a9e73ba6904c7758ee34ec172a2371152122591aa2c474ee9ca570225d06d8ee3ca72a494d3dd6185dbf87206ee8cfe5acb81d61fcfa7ed6c914468aace71dc03834826524aa1041363546539720a5710e5d16d8e2382ae2c47baee8e942fa5ba6e4878adf1b0712845226c1c177fe7e408c9eeacef973fbd093391ac44136e73a634136ca3ea99722acb11407914654be0104e2b89426cd937dee638720d else 0x1c17348e3bd14c84a62acb1152b0ee671c979323b57b7cb9c7f8047902c55f9177b96c7a33049c159a08cd85e6d5bc5a2eeb7f3fa14e84a6ea1c474a715639dd0582e382c6710f15a7a563819f0829b38a9255aab21c314557c58bc255b7398e2bcb91ad9c92750fb28a89d255fbe54f6f6a58e5f7d331915318b9925344d5134b5496235e1914423944382ce7e5be9c20dee638c0e3d0579683e0ddda58f2a3aca4b7d9982fef2711531425981ca371a43e23581194425914473796235cd767242b5c119444778795eac2ba0bebcea6fa72e389ff71c8f0dffc5b675a2e7f7abb527fff7eb865ff4f88caa73dc116718bf97ceedf276f7887b6496269ef13cdc4d2ce3b9c3ce9b122b8c7fb097f82fa374b7992f996c472b6f0cdf396e84da0d971f353bbf359f849775ada0edd9673caeb6923499d5b895bd53a9f6d277331a7eba4d46de713c0d5e1a48d50f3d3fe59f84942ea8b1ccb7792819a6f72e4db513d64d8eebf4de7832881f1b6b77a774a3e2f0912d1b54930ba767465699ac8edbf4da813caea70e746a4e44854698a8882c67149042b59c9d2863896b37219bb3de4f1fefcdbf43f86ecb63f33ba368161c24ec22ecd46c927458608cda36bdbf3097512a1a932101c97c038119a2a681cd782e8886cea7fd09b88298262288792485596235bd9bacbb9c6d02b04ab8425bf8ced42b076e356f9258ff2b66d) else (if i < 25 then 0xaae7b52827c785e5d0a6b755c49108563a27e82a84f47a5299512eabbbdcefdb33b4f8888c82e71129872b2175bd70fd8efbf3593fd4b867735f743ec9e121c3f9cf21c3f9f4a6f39ffbf7b92530ee687c9c284c9094872220df4f985d895ae1d09b205d8d56df62ee487cbcdf79ba3e1dbc4184a60a1ac7259a89d47252e5e40829a7ab297cc9b18d8ef426d8ff903c2328159cf3cf13c095f950c0844a53c5a3bc0961fd3321efd43b22a4682b2a5ba9ca72e49440f14a57bcee671c9793235ac9bae75dc5149af9d39b5257f9cfd3acf376e7d39b1c194468aaa071dc62988e05fb0689941c892a53a7a204c311ad7411cee4b478530d0e6083435f5fe1b8778295a73789d0549de30829a6bb40705cd038eee94d6189944228857248559623a67c85d0fd8c235b979323a6bb3dc5ede19fb38e96defbfbfdfdd725924fc70e4911d90aa2240a237772845c218788aae7a4a82c47b00857e2fd8c03360e7d3939eed6035e7e7897f4b63ce6dbfd248215434994453126ca680ea9cf08560085501ac598eb48e0168ccc9db38085f3dfce5f0c2afae3aa90b39f7b061ce25b7cc0b70effedbcc3726cfef4762c02231bb1ce33fbf9f420fdf9c41324cc126642f8b94f317f33327f9cccc59cae13ba941362c29257b9e71e9fca9fdefdfbf9749e788c4f9427119a2ac170a476530d8eeb2b1c77528d89d0549de348ed2e10 else (if i < 26 then 0xf209339167cce5cd7679d0481ebf924fcb2886b0f06f9465514c085bae9a3a127aed0a091291e6fe38bb7cc24c58a91c233912077e22c65c1e6497a7ad90b6e90011d14c9168d24a3ee14f586b883466e5e6242c3384d42e02329130245936bf0eb93c4924cf57c9a7d96026ff0b4b512244b259649b8530dd1711ad55c927fc89c24e8ba80693bc3b24daa8924f90519872ebc026f2dc10ca9fa0c8c04f242eb90e0b2fc52fa22ecf51c9a763c2aa50d61367f174745b1784ba94b84a50e1ffff0bebb4dd109e306ef3aa40553f5cc5d25549c855a70440f5e7539957c3d1f53c19ae7f9f06ff83a07c38464e11394d4ae2c04fe48d7079109d6686cbfbe0f2183a0a86a3ed6865ad2309ca3bca245e11ea3788d4345d9debfd34eb9687089766782e5bcf79f9947676fcec9b6139ece96df10e097c1014f63b9cfb96d8f54b9b4b305733ce56ad539dab8a9adbdfb7bddfcf7b8ca12c145e724443e6a8b58a39f6552b02e3699cf82aa230c188758e402196f667024b848723935309087a53bf8b985bb5c51c9ea7abe83afc33a7e306a1e67d13cd448438bde48057be53f12b82fc0fe2ea3d727a6f79f9bce1da1022a5bcf1a95cb878a97272c49427a98275a33d2a7c9af318555e1ed79f4fb3d14252db11294e912be0cebd6f8af713ea7c1920df30db0ffc444879065cb05439392e2c8736cf8acba76347a688941c89 else 0x93e07d643b590c176f84ebc537ef9f590cc76fef1c84b23ed11c073087ebf62adef67977bdf8eedfa7ca7097b36f949f50a237a1335c6f8ec35e7c0fb55defe77d9b60eae3a97405fce484095e0e10fa1e16d4d552b5fd9c3005a8380d405dce1137fc00c2debb5caba5d60f96c374e1989af7003f97aea38f4f337ad7277b033f09a5c846f9d11b4f84a6c0cffa9f09a5c8444a025add53348feb705ce2099146f754cbfaf982d6b987c7275d98600e14f706d0e41e32efa7eb7433a15a8a4ca42452e19ee27440e3b834ca8ffe3e1ebd8994524a49dde15cae057ed6dfa279df76ffb6393b6e7e12cacf84ee73abfe7144222691aef6d46630f939d727899014f0c640705c8e4da4a44037e73842bbd779e2896465501e29b68d268e98b2954377603822e8d2c491aebb23e54ba9ae1b125e6b3cb470284522b4705cfc5d220e3b3f13c9caa03c525023cb1153b672e836c711415796235d7747ca97565d3724bcd678d838b42211368e8bbf7372d8b99577ac1637d5bd17b8c51ded3d0a9b2f838b3bd57c54795f401777c4fb12bdb8d390b71feac98a4a4217fb2e13497e961474495694b45e3e83d251ff78979ae0a8a88e5a52983f24c5095d3ee446fce1aa3f792e9aca924f60ade19138f01331e5b5aabc732e4f1ec9f358faf3e97f5a135acd879d8b5442f72784896b53fd5573d11a967c02ebfc8d624490f8cbed))) else (if i < 30 then (if i < 28 then 0xdf497d738950dc9367369499e51d13c54d22254534e71c476a7781e0b8a071dcf19da7929f484921ccd1c491daed158e2b11c71df8173fe54dd972a950dc97e7042d9463b54f8ef1ce87b2655894adbca9099523c54d6e1884487b7dcafa1953dc898642e4329ae4938f92ab0f8716c891c8a7fc254eb0b9be48775c3ecd921226a8378ec5f3e998b0397b6fd93b9f203df50d9d6d6ef315afbfd5cb1ebd2d2e9f4ae4942c69407d0a318e9323a4ab4d5a92cfad737f8741a4a4a0e268e248edf60ac79588e38eef3c95fc44b2d2a520e26439620a56b02888e47ec6713939ee8b1ff8177f1212ca9b021d4a868b8ae2b6e798545b2c87dae072d3917c271ce1b60912d220b8ea8b22c3094a81a363229fd1e0f932ce4799aecded70fbb63f9fd4c0db1dfdcb8171f4d3751a4ca8bd9ff794e1ca558dc815beebfb34985072df283ffafbf5d19b709df15fb6d3f1e2b79377f8b77785cec33f9f76f5bf9faedf09ede7fa13fdbcdb2958455066e268bc9fecdf4fd7094a93dba7f3744c042b5f01a44055b21c2165eb36c771653972bafbef7fbf78e7fd7edae1d4a00aabe28e34c937f23d2a0681f3bf9fcabcc42952e5ff96a8063f0ca98b8fc5ebf7ad0f0184c5c7c7efbc8ec6d36c0750145fd6771ff8003ff1005ae2b3795e1e423b48467c436d9b5bd4d36f73f6067e6e958ca63c7c9de0c889acef3ee1c90343f669bf else (if i < 29 then 0x84818feff61bc2700c7ffc1be3b2df88f51bb17ee35385f0f1fd76dff61bb1f87e53894e86d106d96ff70ba33c15c831be93fbed76ec37b08ef11dfbed37bedfc0baa1639fda3aefa9dc4f43e47ef0f387ddb0ecdbefdc60fc9eb6fd284214171cffdc4d719df724eda758c96be8d9efb2fbf679a4b8dbf891c7bfedb686fda409fbed53fa5416856c14aca26c15d5c4e5bc73f739d3a73da40651a78a7256141d1754c49d59c44e5ce678f984538e08bde4c95bc437c3f14e05a2bc8d4a57142a17d92eeb889b50580e62bde1bdf8a99d06c291721d2a50511c5d4abbf825ee6c189cf32063a60a4ee21136ca4ee529289aa5e414196d2837452570d462470128a29f329c6197e6044e912952ea84d2ec8641fc69a90fd52bde7f24af7e54a5f23d34987ad6b31d1249a98f0c8913a1e99aff8814cdba76db27200e87e508b382e7e5a83e6ac53b9e66102129be3ad038ee276b51bcfd32889014559d441c3740238a78253fddec10298964e2a740ea40e3b8c493ee8e234252f474a0715c2a164f974160102129623a5fe1b89c99084991d249c47151ba1fde4e19826c7e78b0cf2062b2866f262d748a8c0e348e4bd3f9845be1d68d0f91534ed2d44da47e4eb1d07172dcc5ef873d6956889737353de1e7c2a0b889a7989aa2d9cfc45fac4ce5532f95f2527950dc2e7973449f5ae7d2a0b81ffb5d73a4a41445ce254271 else 0x5bce19620b987351943c308721b302460d1b1e8aba864c0a98cfa0a0c9f1d8dfef4317322560199d600fbeea7286dca0228480b90a45c9231824f5008b32d783baf2d45509079874c450742773ca7e4e99f2a57f39fcd7b767a47f1c90027eaa846f3b1dd0ffe3dc8e60b846159722a842da31e36014ef2b072a87cded0846f5a40867a2aa1205fc5506dff63aa09f8e73540eed3614efd29145b15044cf888eba31c6ed19a95177f7e51614b5bf1cfe57064adf9e110185606072f85ff98fd68673dc3794b08fbeff2ad9a93814558b8777d7380c45251c850a304430a8f4a91e14e1cc2700cad5f804b4d9f775403f1de79a1c5aa73d0e40f1ae92ef9f74a4984c4ff28700ee5fcfb879e8c79ee549fcdc0b19ecdf856eff2770b23e7827c8058f3b1fc23f8c68e94226fad733823b08868f3cffaa03fae938af6247c3997a8b756c9efae8b013956327d6f86731633a1c96a9efff612782e123c13f2a98b8382cbbdea163a4e7c8fbab0e3d68ae85d9fd49fefd74e02d63108bfb93fcb98fdcfe5059db5fb53a9520973ab44d548fec4231b23fb80b1d5e61f6f557754e75bc9f8e73d781f59744443048a2fa4bfd72dfa9df792cffd4f78091fae5bea3e3fd3fcef12a19fd4947068780d01f82fe7a462cc7ebc07e3ace6f21cbf9dbbb372d64367fd3718e07f6c0fe1fe7aeddb87572c794963b68df76fb8d4f373ed53f)) else (if i < 31 then 0x26b0190c9ac1c8fa7c6eeb57a48a930c9668ee3c87c24d06c7d2e69cae136654e3371a18040483e5de5ca7d93be5308cca663a92cb9d5fedc61c0c73982cc90583190606f5ca99ad4f5110a3ac998ea472e7644ab97396c6825d4742b9f366a7c82b1879f9056df9443ffdc3a62394dcf9e57c0d1874fd7e99049282d1f501037abf799624e0138c227f07819c600306eb9f4da118c35f1613cc6e9b02e619047dcd51bdd8be519dc9ec150e7bb107ee9bce13e808c633fe279d4dc022182a82110c4748da94b9f6ed8fbe69199e25eebc4690b87d97a278d862040682412098740451a009f3847f52ab32c1258773119c75c351af2af4630d4f8889d63ece6fcf08efe452211857ee5cbe4a5fe908ede47952a2b2af12c211ce75823cf150ae5eb90d8e7792b28155a6535970d41a1faa815d173a49530e82a3aae40c2c9b93fac99a4a02876460400696ca4901779de4647d12a61c0047bcb35614a01caa19899f15b4ea19f6b331e4862d827878faf40acc7e36c4ca2d0ec5c558ce2647ca95bd681829b095c7a3fc654ef609cc9e7efb87fcb04d60f6e5cee7875324bc2ca304665fcefa691824303c6c1c0a4660848de312c510817172d8d37c234260d106819d9f82e3d371b13f60780a8bd803e69214250fcc61c8ec805d434607cc672448d9b7c91ae648f9588e0c2a7b91e5671cf6c4fe43c7c5c48051bb93f5c157 else (if i < 32 then 0xc675c4fbff886d13140653aaaf04573488569b550c32fc04dc85b1beea2ddb091583d03a8766640481ef7b187d23c481fafa8fe9b1bfad6ff44d60ec13e86feba31e4ee80c784cb627dc89ae73228e7dbb65778a305cbdd9b9fe2e869b770e8844615698f32dde279e54bf115015865461b7f52d2ef6c4434854d8822214814f61f014061ac725fe3d344c61b81446129814064961f7a84d3bb1773cd3fe104814064461b21c5790150a73de9e4f3c3c5970923ce34e3322084e8223d7a71919043f192991009a30d7ef49ec480261c23832812e61ac9f32086009c39530598e9472ba5852b21c7711fd0e51cc49183e705dde3ac2a5d7c35ac2a3fce1888465b03b4790b0bc1bf47ea7aadb27748449284718f5a73b4509e77d0e648451701d359ab9082341f323459875d6f54d0e157fa01161953d07fcfce943188197384c4e1e348459589d453845dfc06f73ea9600c62ff25309ae9ff924dec4c8e0c1da51ce41204098df5cca04f883ed17f9595ff564311cb811900fd6cee283d1fc4489da83fd611bef9f29eda4a5f3609749e71e65e4c1f0a9321cb395cd1881ee6033e20e46f3133a03f1bb3e5375307cdeb72e183c073b9073b02a94037e6e9d2202c7c1601cec72bb0f3a70f5cf6ddd4c603798edaa9103fe7d8a4c603618648381c6716920d76029e6f609fc84b1cf08830069b0eee067ea3f69e933d89e37e7 else 0x2ed99c3fdc13b13826e764b263eb5706dcaa335929e7a3e5a4cd721e7ed325a307a0c2a728568ef760e2aef7255e8f7ee8273ff420c042ac45ed43e59bc0093168e893773e242042ac197be6c920c0418caf7b2293ecfb451ba5a7908d921eea8f8b2ae70f07412c4fc9f9e56e7cd3c6e70ae3a9d571d0e83837b5cfe1376dc712d4aea2d8b8e980a63f8cc4e32f7e2ab08715936c09b80f43fb3089382ef1ca3701f361281f061ac70dc893419fba873df7fda1ed619646b225703d0cd6c338392ea68739bcf88390102f3dd5a492c7f9c3250f0b42727e335286637c92e1702bc73e7e75b80f9e0ebf77c6be632d911da4163b0cb0c3a8bd0e637d9241a52987a608a00ea3cad474402b1d268d8223b515ef42c07398480d1ceb5358aa97650e23689620258d548c6e8a1c46754c8a00e3302c0e0b6477e17af78ada789b9f2983f25197aee7f1226609e40dc3b37ebccd4f6487fb22de865118db7c1a4c17b676360c66c3f448117cba6e96c0d730780d038d23a56bfe62eff73e1d13981a06a961a071a476dde79380d2307d380cf7db3deb6ba9fcf147fe90f383b384b82bfff187474830dc7e482edcfe7e1912b7df045c86e5ded23a9ea14f10b24fca524d07349261b1361220c30cf4318c04388639cea94f0217c36c64312c2e56318c786812c35ca022f0300c0ec3f4b6b9bb1fe1b1b95dedb1ac60d89670973b05)))) else (if i < 39 then (if i < 36 then (if i < 34 then 0x81fa06c3fcd6e118dea613282c966ba883604f80c5885f85d5f88a11d02b96205d85b82b865ba5bab673ba0e598520e287ab2275db5b02b83a1cb2553355088c15c3a8c26da18a26fb2a46421f2f712a52d74d8e8938f2edd42a95518e44ef29aa58fe96ce033ff0830d3181a362dc71ada858b542e5f6960486090263c40f9d62d0531e84532c9f5047f2834ec927104cc0a518dc942d919c6e45e0a4d832bee4307f51ee49a458fe96fe6b0701fc07063e88c0d1ae140214c540a5604a91e508d69d28f6a410c51a8ae12d033fb307fa79927b2a284688fb86140200c500a4e047f119f12264fbc412e86ec8721443764f2c243c6746a29f9feb0cbf556a27763bdfa715654b783e08901303898211453a3228c1c49a085b82edaed286a25236b198820cbe905928858c9a5884c14342715cb9c65943951a149596894947b0424da6b19fc50c145dc808949e614730480250ae4afe8974242bcea419ed2fc7ed194126c76825ec2358624a445002dd518c3b553a25261df03022204a0ce20961b01d9b77721df9deb693eec82f64d84921b324d633ecb6f594e3aeb563734ef2ddee7cb25ffa11e228e7a1068742362a5174c432d927b0472ccd4476a2a352c3c59c0b3249c86be5f07bbf95c3effd9d81be63bff7ddb4cc88d5605fb5f5912852cf50da4371296a89735cc4b2999ce72d5b5ee44ce898db27e50dd5a9a840 else (if i < 35 then 0x3c669bc04b19f9afd3395360243b814d8737016363d4118dd8d81f011e09001b0300dec3965b355c3ea1bfe41381a7d51a5b89d6d845bf10883586f88542f04ba213bd09a81a83fac26fe84b3e41fe1b35f637be54135f620a5fcc4fa0d318ba97cbd2b697f4c643729c93c0a4319f248de10947725b9c19897eb0cef0db677c3b5eb67ec5cbc3ac8fe0c574f3a33c096b7ac6ace92e6ee276b11c55b4daa598776fe93a5e970523e286e811cd8ba6ba10d450174366664c42a68bff37634be7ffe18c87009731702ed85c643908de430a1625a35cf4aa2373bf25628f8bdf6e12483286c405888bcf88295f77a1b9337cf6ee6af9fd5ff5d79ff71fc9b705863b4dca8f6e4919f9b44318e64f6078ffb4b61418e647fd4e674b8361fe06c3fcf0369d48177544e330a6639c93c085315c2d01d41285318a71eea416b5500701a7855bfec501fcea0d32d009227eeea816b46c09e06a3d0b01fd62d05988e40583007d31d02c14cc4f448ff6b210602f66f932fdd70e2247e5c53208f80f0c7ce41381e1b110e058a44da97c1207c681b1ea5ba23c81e7627858e0b038c7710f4c277a13282e868205048b2cc79dd9033dfd135dc738df12d87fb8e7e9b35708cc16c3bc0279c567842b5e776ded0a3e5c6defa49f6e794dc5be97db5b4e74bf75c6398881ca3c8bb97ed9ff2db53d5d160b19e637fe6d1718a837295a317f83 else 0x8cc03f1662fb667f8cf014cd1fdbe7fc0f049307f763126a3fb6cfd3f524f46314859ed2f57cd0481e119207fc2c791fa33028618204cd9f0760a03e068a3c9bdb1c1af4b17d2a7c0bdf1241c7c7fc9e1303151fa3653248208f00d0ef313ee6a91f8f0089a6632ccbc7db7eb33d46f81d45f37854e78914b9e371fdb18e272175bc7daabdfec57822c723b606023d467ce3b97fe23c46d7094e86794c2276794c2266798cce13903c06693c44e3c972ecfd4e4af76d76e75be2b17ddae1fe70c478d9e4fa5d9ee2339001e8176f7b3035e8bc665058e7c1ed6a064eb5781086d9eb787f0eb4dfd78c88ab2029a0bd3dbf8eb87625c3ba32b7513c547792f3c252ff81dfdb9efb4d00eb58962d272abd2a6d1c3f123d94e0a40c0a99cb271af1a8491592d231fe211dab8c8740d1b16f44c788476f1213f83986d73b849e80ceb13c059507aafe6e8ed136013abc6a4051998ad3e0f00a99cb31226f75aaad1c23c831a5e1999f40c93194e159a243841c43185ee539d5fb5c856a8fe3189500c63160e1e57482ac2a392c462e1f1f2345e151c066d929d7ef14f750bd8ad29e459684471b3b3816cb4119936aece97d21213c648ec9fe8df58c384a33f6b314bef1e5e0e143433778887f8bfe109ac1437fa19d63eec816b241761bfc54a2538ecbb76319b9b1ed4a23780586dbf5fc47dbe76f83f6757ccbc0ab19f977bf0a)) else (if i < 37 then 0xb9fe4a8e04ab7d0fbfa3ef5f74bfc3aaf623aaf6a16367f8bdeff77e7ff4ad4e15aa7e8259e4fa2963417aa4f8cd3deb53792a895cbf42ab53448d1e351abdaa83ef4ebd29e98823d7ef1d58479645448a1e250cceca91811c1948f46e1247962d1c1995801c0fead0738f04d9861e11921412536a00b2d0abbfb51936a1579f773823dbe6a057196bd0235d18c8c880a047d7090c2323016064c13eeb078eeb77b79325551da9526609cc220b34d4eb4c47a015e19ec7d070504506f5bcad9e8982668a6c9f8af13c825a781ec0f3aa75281aec13775ec5accc3a6a68849d47a01219eb4d449d87c9a6f368fec474044807883eb61520aebb1e4de5fab4e33cd753aa780f36de04fc9051183ff5e64d32de3cd28571870cb77912b13a64749d401c32c4e65108368f46ba4f6cc87c62cd239086ec9c4254ee599f121f7f2486ebb753a908012e64951c0150fbd4f5bc08338f06aa42469ba69031cf7d804246ed0919b53ec58bb8e481621e4b48c8280cfe5484acddbe032d3f4942c8cce628308fa0c844b51d64343f7090012fcfe6786834c8f6a9da57069747beb2b6bc0cb1e5114841a6c9d2f2585f92910e416a6379f52955849081e511e840d6cebaf22619571e09602003561e7db2ca3b645579042490412a8fe637d0531e010664f8172de53dccfa5a7fb8a2bcac71fdd484f2b003dbff31f4d17f8cd778f200a47f else (if i < 38 then 0x9e96761b44bcb2a83a4804c3192210a20c617b232320e6a12c9f2063c77410b85086ab3d4026fbd521a2a93df79764517bf904bb8f41591fd31e81046548da836062c88ef60c5981b298122880f043b1a0bda1d87f323c8cf01218f5ecc1683f19cdc829267b4836bf7d3b9f9ef3de93e5bdec11604f06963d94252aa9eca9849e2c5ad9268fe228d8e00b99c85e21034f166a320d5ea5ab44258e3d95b49349479a49a0008a32f620132edafc45cfc9f60dee89399936a485bd989293ed4b134adc5a1fdc534fe23e50c09ecdedc4de47fd7ad9e1b8161f9b0c5f4febde756df47ada6493f99f4c613ebd26c3873625d664f9dc4a3ff2498e14256e14b0b144ae171d39e2f62960a37e1475a42854c50fb7ad1726ae1fd87a7d946a8f82938e952693b1a5c864dde62dd7500d5cb0b87e6c2c8a6a36ea50b964bd5c71fda1366a70ba097001e3faa705ebedb2bf6422f12991f855a4b8fecb06d2d523feb42db879b334a24bc673273fdf9efb1d4439366a4151678a3a570e552f4b5cbf622c1935a0f2882da6c396fea7409e7af4692bd95fb64a07673b0f7fa05925ab66a947a5e687f254fe70907a01e4fa436ad45bf5830d0c0f3cf471e950efdc6f272f6442c9086ee1b3cffa39ead3a3119f1e512d2719cd4fc04eaf3e9ebd69209864920c4e8f3eb524439b1ea9e5c1eb250fb49364ee595fa9e1a136943f1c985e3a else 0xf3fb855d0fba6df77ffc0f58a19cf85022e4db2700b42cd71309c58f3d9e650474966584584f797cd9e18c9496c41c1ff53921c12ce39fcbb23f37bebf5365daca32a788a0808784a56e16ef401b5946d35d1651cd6359352f3ec29fa062a75a161f0958f159ac036d6219b4293eba27e0b00c4e7cd018964163e22312962189af62b6cb73f60a96ed15f1a944c4474726c477732af01402fbca50a798333ae5fce07b76c3b74fd0f091603cfba2bdf0a15d195af8dcf90fd3f57fb87e4366257c04451e64217c00e14396b252b732423d407804b09501830f51ca3428454bf7140f42e05959b22da466656056e6309e8f4801b232a7c5875344accc0d61653e23ee8a8a7e9545ff30eb435759b45c65daf39deef74e54ab6c9f046295217e2fd1dd5ac73b6e6a1961b8ae05952a2330aa0ce37b2b852acb278a13e05406ee3d223a814b65b8deb34a278509f63f1cb97518d71c9511f8847cb54465040e95e1780f004a4884ca687a9ff01e813f65f8dd83ef1ec538d6b339ef7c4878ca2e74a7ec42b77b69d69e3b2cae04a76c3f96b929b3e790cfed9b96786a6dcfb3ffe68fe69d1010dd23d0f1b9f7879d68e9ba7610b85286cb3d402729dfd39432829c24d0a48cf02790a40c897b104e420ba948d9be4f43ca683ab5328c808f32f8ede136e96947d948f6bddcf8857094a5d9ef625e251a65aeb48fca6294fdef13dc))) else (if i < 42 then (if i < 40 then 0x7dd150fbb4bdb23c743c65f6a542ed43b3ec83f6bc58a3ecabb44024d9f719eaee3f4f78fb19ea12e743eca340ccbb87c66e43ffd478176a817d2901f67dce5f74c7d767ccf6faf0938685fef8e342d7e2efbbb8bec76dfb8d873ddea019646b7df2c77f7c3f7a6a18aad828d549ecf08130e303ebcbfa6cf1856edbc99157fe07d9551f154d70f3caff7ef4048aeafbc34626076694d926a63e9b0a17423bd8274c9f33d3b1d200332a65883a1c3fff657e3e7df19f2d75cbf9a4d3e7d3dc6220b905da4d1fa5ccbd887e1968fa3659dbc2f33c230e9afbb26a680bebab1e071e056f7ee7cbfc4efaa2a2b614f94250e9f6a2903e68dfcb5841e0f9712f8bbdf9692ff3d3e80b9cda52d893bf1d899cfd03312d842783e863dad4f63d95c949235aa4212f0b9bda6ac48d7ab78a1dfb0b5e260d7859dad4f672aac88f8c9bda4ebb5d963ae506ed3268b3cbbec92e23e2f9f8b68d396a5de6003d889d8f00fe7d9a4eb038e54f003f8b57f35c46f7512706cd65d0e6b3b9cda1592e8366cdf78d72593e1590cb2462d07ca40b5b63e683e23228f349c41097d1f5bfc265040697e17f0b5c565129d6efeb5b9661fcf696a5496ded34bab2eca0b82c46d1e696459be5cb92da66873344441b5606062f5b80a69d2dcb92dae64a6d93f6d3911d848141f2c4c91726b5bd4d0d938f9ad5b294a97d379ce7ca80e143afd57673e4 else (if i < 41 then 0x35a3c1ff5acda8d58c950c1daf97117794fa65a0dc13211e9fc0f15eb7afa4dbf11ebfbf60e30f7fad667e9c7e4eb68bfdc0f1f4f9b21a8419583bf21a339edf102bc3c07ab7979d0cd623cc0808e311c1b01e3947d94118182dd2c5e3744cebf30bf6c0ffcf06d9713a008bc76d8e3c0fbc6a9ea0670761600c68b0234f6a7ed311e2815fa6f689478dccaf467c67df2d2bd799b86d3dc70accf3272390d10c597e90c4835b270d124f5a959f0d97383049f93d6811ef41507e22635f8fac23b0e407423cd7e54687f67da8b4d5a9d487a75240331bd65567e5e159fdcc823970e833838e1fa0ba261c836b0d611fc93383a35ef707dfa4b5f8495b6726a215bf6c415dd6926da19df841ebe9fe4afce0769e72a499e757c2c22b30b0cd0c1b7e78311d3edd7f167e157ac22b301034e1971d6137bb1b1f20a32506bf58568457cd88f0ece81f52101e811f3cf76d745dda0e5e74a89483270d074f5a7f9fb45d6636b28d89f2fb360ce12708b7f703a19306df27cd95d9dd71f695e0219519003ac251ca0ce57d3291f7edbb6e884f66f8eedb1f50771fbedb4d433bdc39691078d22899d9a00a4bb205bcfccb1f72ee0323338c737c4c2db94f283fe8b8cf313c1fee18ce13709f6389e733a1c6db07973af098e199a3e3d298390272ccc0beec2173f990efcf87c6dae7d69790a1f6b969a7f4abadaa44ef2b8b151e4f9e else 0x825acde0fa87f33c03632e86c051e204b59a554789d14f7d11fefde8cbce23a8d50c9c7fa8ce8b8905861bd0796ed26c3ef220fff292f3086a3503e31f8af3c24c1251830e0cf705f595c2d5d59b17d2b7eadbcd0b19ee0ae1e61518ee90b59aad449b57a1d9bc02c31d1dfdce90add54c4fee4f2567b52f2d354f9adb9f0db3ee243264ee09ed8f256295ef58e23de9211550861df9d278159e5ae9ab4499a752d69f74d0e7cb02af1cfd1098fa03639e8586147d19b4a73f6865480ea5649897d2d25f74ecd34e50ab19fcf2a085100e91760cb2bcbc41e6f3b733a2f7bb8f7efcf63bfacffbc4939e42968414b2b5bc42aed58cde5e761521d759deadd5cc0921295470eb07b1c2f26cad66354845ab0a5c51c150cef86b35f3f3f8f3bbca733348ee149c5acda049e5cd282aaf9ac51fa93bc467ad660fd66a964685b03a5435873fdedd53a979390241f0c894f9f5dccd270e041ac1df4a3d79d504fea87aa87994b9f9c35fab99dfbe9f1f4d5eaa149ceacb2350ef67c816906a2d79ac34f3f49eff526ffef0d76ae6c7eee75792e70290142938b59aedacd5ec24feeecf232ff1e39e117e4769df7ed2b59a49ebf673f35d6e149cc2379ede3b825acd50edc7cb511d70f74ae71d6ffb6b356389d98f25f10e0479a66c208fa444149cc0077e3e3f927537cdd76f3b2a66a32e941bba563368f2783372ee18e991886b)) else (if i < 43 then 0xf27ca44d583296fc7704b59ac11618def5e2d0014b515d8ecb5b95f2669c5c2b4ec299a4455dc7b93783eeda6fa217ae771d6ebd24957e8e76e9ebf173144e476965187ef06902e39bd673f55caa4d0bed59af1a2530ea09038b31fef07b04e687ace7d4b9dc9bb6d2051669fce17708cc0f58cf8973911d6dcf97c19b2390ab8712ae1ead62a2d5eac575b4a8e670078c40913447837146819cb9bb85683aa69dea0576b420d523fc191a306676b4d3d133f26e41472f476097ab76a9479eb6804d476e47fb3f3548bd1a119e7d17af9cc3e2a2f73cc4b2182802867a40e5f6b59aed0deaed9572d28e8051f4964d940bf9e0892060c4df0fb0bfaae44f93030fb09030b9d7ffa0121afc0f376ec23fa01960334a4a0875934150ab19ccf4faf1f4dc47c8f581e9f5950023d0a5873f6ecf8fab090458cae877647a5c26d76af6ba439cead8b2d57178dee1a447fca5247f6e1c81243dac71d4d438a2480f67dc294b00c63f328e06470be3a20d0023a8d50c00c06a06be4a1449cde827c87f559ccdd866ff0733a26c12371904b59ae1fd0f287a50e2023c3df715717de77f945f31825acd00c4f98c4c16fef7f0d421ec478fa48c7e67eac986db87d0f59fc41fc6b3be0d02097ad5f177a0472cff1148fe5ba9842382e18829510847803faf3afe3a38a1715527e4519f474c8346a6557088cf831912b1da3f0a783a160c else (if i < 44 then 0x08216356e879ef8adb7340a8d50c0c081cd41eb19212834a090149295821fa7f04c85faff2f7bd07d26021e92a21fd77832c4011c23b6b35dba9331841c8f68790c52a34db773f7df35d1fab1270a56f3218b59a213218dabb3d53656fbd4ba97d521a55a8fde8d76ad67718acaf53892d4750ab190483c1bbdb031f6a35631931ea0bf670b4ed8916a9d0763ef2b59ae5d505cb5b54a2cd11d46a06b860305452d9a17928534acbe32d504997a212f25cc7b95ef164b1d3d3538897be9e9d42712a2ce97694c5828d994c5b3fde94e95acd126c76ac291431fe5acd82b1240949b4d9154cc1fcb59ab1a4148c25773552bbaa82846d47b528d7e68e185ea4719c27ce0e9b1dc4d54ae16a25cc6e25babd6a39c1a809e48fd008f36bdb73d72ad266bf175d195a82f58c5013740029d3111661c936fbf329411225ac46c66ddf2d8f23431cdfe29c85791866805108d0757f2d0a1794ab084804f3e65acde0626d1d8125c0100cb02a4f5d9c3a3ade37d651a278200806b00ea76a0f43d9ebea82d451c10fec0f54d90c989161643619710f4650ab19e4810141f96bea7862eae8b82f52f5ad03a3c48b11f84f40d4ed0d757b8aca27726005d24feaa764a852eae978874e076e600b0641ad66c006069a6eda4c479909bc74b0537f2ddd1f9de269a523e4fb11fc6051ee086a35833130fceb214d51356ed94981e18ec6d1d1 else 0xc005e310c7518e9356cea273299d93475ce3e25ef93c55331c4a90b038e7a53c4908128f4e8f6fd1f3e4d31b1346635ffaa56a46ad66b8e4c3dc025c04ff1c7215f007eb866768905acd90b6c015413d875705f7b1b59ad1b19bdb37c73fcea5730b890b5d9c2a9fa312862161f84460ce0154e17bf06dd1b59a315fab599e8eb04c2e794f4b1e2512f4c9ab9ebc6aa35633c80803d2824604d41c1c159a07cda6b7224c5fab1955fa7a26c20892488491a4b390f4879064cc91146cc8e2c31e02610e7c0abb6351f1d520faee1a673e2e51b98dce112e6e90cfd508f343cde0208cd86b660f96db3b43f640963d04613810863104650aa4036252fa4252dae123faf9c8d76a96c71f2caf862fef0ac9f3e4823c0460f820852093c39482e440905e13a297c2c7bbf4096a35437a3088f0c15fc122872205c2d11b527a879c1ebea2a7c1c73c1e3e7ef06b35e3db0ec617af50f95ca0c157347cfe5acdfca883f9a92b143ee762548c0d1f808e1ab9428d391875ad6635126dfb0e759c4be75a11c7cbe74c85f96566fd70d6fc592b846c0361c89859ab19b59ac102f97b5608d985226413))))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x501b26ad120f0aab0c0ba908aaa8070304a6a50ea7a4a34ba25b57a14ca04d519f9eac9d27561d9b9c9a5855291e98974f2b95231f539493969299911c4e8f248e5c2025282a218b8c8a8d899088525486225985845a835d87828117, 0xc0a07028a0d8b8904090305878688850806830b82018481, 0x3000a0b09890888078704868a850506028384828101, 0x130e0d0c8d8c0b8b0a8a890908880787068685058404018303028281⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P19

namespace W402.LongestPath.Adaptive.P20

private def page (i : Nat) : Nat :=
  (if i < 53 then (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 0x3d5e8f97245dd0ae655725d58962bc52dda78657edf52cc5eac2f81a7765d2dffcdd4dd9a5eff4c1527b71db3d555ef7292747fa7af858a91379edc5728794e2a5ee3aeaa53b7dd5746a011f9b767e07e842f8f4710ad695efea94a640f7f672794ff4f4097c9d7c69cbdd52d5ee0ef5af5d7ce91ccffb665d93d4885d99970e52225ff4f21eab4bd74b9482e27dbde89d165254fa76aaa197ff7a9ebedfd33b289435d8335456e7c4422f9aa5786a74d3bae86fab1755ae379e4a1e153c6a8a9a14b4f7aaff69873d525928282c1639d1bd57afb53ac7f5bade1b777e5b501cf428f97029f11cbb24daebf492c63f4f674f523ae8d26f95f87bbd131e65cf4e9ddfb23a91f72c765d482b9dd7f868c95251a8d0a5a83876da2f254ab1fe524b69d34b5f657ca8b27d85b137baaff159fa7ab4d151c553231e5a1da7657d1c251d7436f068a58bcf92fa5ea2486ab9d39e576a0bbdcaaa0e3c0a57afbd223996d5312576ea983ad5a5c4cb92e84a6bcf311d3b559d888652522ae3d16f69f7788e1df0f476b572b5b49f7758249f95762730f5dbe2e611f67195412c6bb3bc3bf0dc469d9222db126ff09c3a28692732d658c9672d2e3414e58d55f9b8e4a3e9174b8a705379bb90a1d226fdbe5efb65f44a9ad234b3612a5322847daa7acd7b8d2b5384fd3b5d16a6c2549877732217e6655fa6b07d582897d42da9d15ffdd5 else (if i < 2 then 0x3dd40bee8b11e9e112a24bd82581a84e14e2a5827c2a7849213d4a89ba18bec83ffd8ddedd805df04e9f2b950c71db39a5e83ed5e43c5fa21fab1422f2ea8458ee46115ee0aea7fae9aba45373fc18ede777b817c0a74f53a82ec12f4d81ee05412eef719e3e7d97d297b6dc2585f8f5af297de914cffb303f356117f9970e52205ff4f29eaa4be7efa2d493f7797f7a978579a2f7117deabf9ea7cff1d33b289435d8335456e7c428bf6896e2a9d14deba2bfe97d51e57ae3a9e451c1a3a6a849417baffa9f76d723958582c2629113dd7bf59ac4e73880aff7ac9ddf1614f73c4a3e5ba2fa1cbb246aeef492c63f4f3d3e49a9c2977eabc4dfeb1df0287b06eefc96d585bc673129b6f31a1f2c590a0a25ba56f75f6f9eae53a214eb6f4ad3bc74d555192bdb57187f8dcf52a128a9ae0bdab96dd9b72d7baf9495429ee34f299d657614d091da5e9a24b5dc2b65855e6555d33a0a57c7a4c44e3bb5254e47a22b753dc774ec5475221a4a45a98247bfa51ded39d6efd5bc5adacfbb2a92cf4abbd36f8b9b47d8c7555acc7343ea280d62896c4b3cc3739a7622638d957cd6d2424351de58958f4b3efa6249e5ed4486a2b6dffa34afd7cee89594d932618e95202f5e17becbe7ebef2bf06e94d2bc3c5d205f9a5faff763f972fc8abd1fc757e0d7e0fd38654bb817b1cbedabd155d4ebded7a8bb615e505f99aee77af97d else 0x59e1bfbfffdf97ebfdec29fe3a5a38ed29a04b7b17fc96a93e5a5ece0c94182f4d8e78bc19057a0ee49cc77fbfcbc21f2bd912e25d27c55d71c063ffbdabcbf8f7ae4676deebdb8e167e9cd632c09dbb63a23e3dcab74d2bd0569f563d7574e9c8c2ec51a2774451ba91fbff67aeffded5d412984614a61bb9ff7f421965d47fef6a19a504ce19c529536ee4feff1185294e79eabff7843252dd68946f1b5918c00b03dd4781ee534b88c344267423f7ffef89f86d095c93142941de0d285522bcff7f46698a9604afff50e9b9d2e3a43a50a07ccaa907a4bf579f24b73f05a2e55daf529fb9f4325ece4470965225d20bd0dd84a225cb8bf7feff410a94082fd48bf5fa4f961e2f3d53e23cd589628552dea7a650c7eb098578fa7bf56172db8d3e25a2e50e14a7ae57a9cf2850d297777d96d2c0d6ea5eb0b3502e8cd32c69b9bc9ce97846417ab6753772fffffe157e9bba37b9235b13ba91fbff77c2ea8c2ea034a2bbff2b5c015df57544fb8832ba91fbfff732b9a61105e946eeffdfb36532e32085294d71ba91fbff67aeffded56cb64c16bbe86594a430ddc8fdff7b7c363e9b2d13ad1145e946eeff9fb9fe7b57c94c33ca52986ee4feff99ebbf77b54c14c74a8e17ad4bdde5f2c5fb858ddc28657959ba20be14bf48911fc797df9726f263f8e2fcc2457e9a9225d8cbd6e5f58586f4eaf85554e44679097d4121)) else (if i < 4 then 0x84334a53a2dcc8fdff134a5292faef3d736a5c981487274a3bf54896333cd13ba230ddc8fdff130a19c9a8ffded56a8f2c6732f349ca53ac04cbcd5caafcff138a130953ffbd2714919a31125db6d1e50cd899f084789452255cd225c1bb998b97ff7f9222255222255692a5ff48e914949e514619a90eb4943b3126e553bc0cd85945fb78f832d037dabba5e3342f878f4063325e976002db37b231553d6bef524bb427b07d2dbacb12adb7429ee12c81f38d6c4ba15d6ae9e6dc94a5fc762a0bf575095e6209ef30b926de8ce2e4408e89ff7e46d481b69185d33eed231b679cd2284e30e76e4ca0edcbc8c656b17337267a277423f7ffef04da267423f7ffef0926308e284a3772ffffccf5dfbb9a164e089c23ba994bd3ff3fa120f5c8c207178e6cfca95c05daa6514c58e34446743317d1ffbf5b95a796684d52a2e47837a05049f0feff11852959fa0f959e2b3d4eaa0305caa79c7a40fa7bf54972fb53205adef52af56942dc399224e529596e4081122cffff84921429fdf71e25d5c9fd1e247d82856fe12a716ae346b2743e4697ca97f1276919a5e5e54c8bf511680c3425d09614e40be94b2d816d6af1ddc8c614d351878f684f60fb1239537f77a9beb3829f8b925aa215d8be96ee238a2f91f1ada457b51d502c81f3a55a9f5b8adc78090bb12237166229e2515f478dbe659c5ac23b58dc15de50091627c5 else (if i < 5 then 0x9de80d8c218fd6886ee682f193ff7f0f36c210e523ba99b3e2c9ffbf5b180c21eed24898ac3372234aedcb38f99122156df4098ec6535b843260e87d8c27f2b46b21e5e56cf5132239c9d412d8bebc44f02df72c81f3554327d439218558913b0bb1a9b5c0099213de1925e966aefa22ffff5e5ece696e84c09409ddc8fdfffb720e2646888c277423f7ffef16162110ce284d3773d921ffffcc25d497ed6c79395346842816664a1851946ee4feff99ebbf7755ed9210c1514a944c49951b50a4046b24ffff84c2d47f927a35eaaa304092cd969773da1e21c4aea84952a0c44aacdccca9c591ff7f44590a5398faef3d203591246c241d1a925ece561721e4d3291f76f3cb9909ddc8fdff3b99a609ddc8fdfffbd73699791407294f91723397a7ff7f4251ea3fa35e85ba9a66245fcec15808513e51f225c14b53b6382fbc09b939fefb1d93a3c29fa540b96ee49ad8459f957c436fbfeceaf57ed3e52cac8030a330a5e946eeff1f5044fdf7ae2e67b5f947964f52a0e4ca0d285232e5ff9f509cfacf52a7927a426acaa7bc6725cbd6cd2d67cbfa213921eea45f94c2255e6e42a1122d96f2fbff4794a64089941e28dd2a9c66913b880698675a5f1ad822797cd685d2fa963305fbdc2239bd5e22f82ef707371fd9369ae2247c8fca1eed09ef88a27423f7ffcf5cffbdabf1446d3ca32c85e946eeff9fb9fe7b57e309 else 0xa2e8e53d51978e524edeeb1d16e689de535da7fe4b7a56d6e9f5ee89b2067b86caea9818cd523c15ba69c1d35fe52a5cbf8fc6a749114fe22ccf6d6a7bde5351d0deabb31e1dd3a7ac504f2c1639d13dd53caf5e29e539eec098329edfd612251f2a8e9d482f69fcf392a6df2af1f77aca9e7e7b4f16d36b7c94b2e88dde8691dc797dd63035b123fab2c7c4a40903aaa00dad5fc64e6f088ca95d86747a43527284aa65e8f486a81defdd3407a20eda10e5516b8531d67c73bb55402c2ec6726f6cd086b08f148aa87dabfd9726c5a8833644793776370d9f2182ad24e65a478c25cf58d88d0dda1056d4ae8019deb4748608be44edb5c4191bb421c4cee9aa0d37eaa00dd1fe0a076da8c6db5c35dd461db4215a515b8930166d7343d5e4a5e9150763b936366843c8933e4151b00d99ee7b824a7b6ab521330f5c210f8c218fdaaee9aa8336447b02dbaee9d227282bb251076d885660fba6bda5d8a8833644f1ed09aa7b56b26c2b4dc6066d087127a2d2090dda30f54c585037834ce29a4e213eea9b508a0c05d7d0a00dfdce168b90619b3521d0b6babb4a9910d8bef109e60d0b93e0376442e04c0ab1426cbc054c08ef244529d82eb9015509a4ba61feff3d3e2d96a4713184f5923977a2774637a060f52f6d84f9fff7609e2458124394bae726a31b9075fea80ae6ff1f900549ba9a2359c21623b16e1842fe92ad))) else (if i < 9 then (if i < 7 then 0x81ee1a04b9bcc779faf45d4a5fda729714e2d7bfa6f4a5533cefc3fcd4845de45f3a48817cd1cb7baa2e9dbf8b5e4fdee7fde95d16524ff43ea24ffdc39ea7cff1d33b289435d8335456e7c428bf6896e2afd15dd6457fd3fba2caf5c65fc9bb82774d792605edbdea7fda5d8f57960b0a8b454e74efd56b129fe300bedeb3767ebf4171cfa3e4b325aacfb14baae64e2f69fcf3d5e393b42a7ce9b74afcbdde018fb267e0ce6f595dc87b16b3623baff1c192ada054a26b75fff5e6e97a254ab1fea634cd4b575d95b1b27d85f1d7f86c158ab2eabaa09ddb967ddbb2f74a592be439fe95d2bd995d0574acb69726492df75a59a157599f691d85ab635262a7bdda12a723d1b5ba9e633a76aa3a110dada25cc1a3dfd28ef61cebf76a5e2dede75d15c967a5dde9b7c5cd23ece32ad398970ca9a3348825b22df10ccf69da898c3556f2d9342d3414e58d55f9b8e4a32f9654de4e64286afbad4ff37aed8c5e49992dd3ee4c49f0e27429bb0cbe14bf9ba4182f4217bb4bec4bf2fbd9bbb0be9fbacbedfb598a95442f4f97cf17ded7abd87743bc50be9ee6a5f4f56809f74275797daa13e50bb5fa3ec585427d3d4a21baf05d469ffe464a8fd4c5edf45493dbe2321f2925d7f82872cb1d52bc64eda8c7d7f515d0518b4fa5dfa95eea4e9fa5405d045f9a9abb97f7204f1feda52d774894ddf5afe904cf7b0aeed4685d3a else (if i < 8 then 0x137273fcf70bfedc4fd2752276c16725dfd0db011f28c3ae32a29bb928fdff339750ef4e8e9185092bd085028d9d723623dd7eded5b0ee9a95e0d68dde6a46ba3d1308cd52a64479595e9677034a9508efff1f519aa2a5ff54e9c1d2f3142caa0305caa79c7a40fa7bf54972fb53205adef52af569a6fb6e22384cb192e7c57af9de4d285872bc60efff1fa43cc54b9217e8f51f2b3d5a7aa04479aa0345caa7a0f48882255ff4f7ea2911a9102d77735daf529f519cd261776e1a6bf6bd9c97ee95027606ac1be83b0d748d963d1ba6e351724abc09b939fefbd99951909e69dd8ddcffbf17e137a97bb33bcaea9c2ea034a6bbbf08574857b11d611f51463772ffff5ea633752ae38d43dea96ce188827423f7ffefd9b261ba3848614a539c6ee4feff99ebbf77359b2d1ba6c4ee7a1925294c3772ffff1e9f8dcf66cb463961755eb6704451ba91fbff67aeffde55ba3448618a539c6ee4feff99ebbff7cca965c384385672bc685dea2e972fde2f6ce44629cbcbd205f1a5f8458afc38befcbe34914f19be38bf70919fa66409f6b275797da1217dedf85d54e44679097d41219da25e705f8c480f97105dc22e094475a2102f15e45fc14b0ae9514ad4c5f045fee96ff4ee06ec8277fa5cb96488dbce2945f7af26e7f912fd78a510915f27c472378af002773dd54fbf96746a8e1fa3fdfca6b817c0a74f53a82ec12f7d else 0xa6c44e1fd938c0302337e394467182397763026d5f4636b68a9dbb31d13ba11bb9ff7f4f3081714451ba91fbff67aeffded52c8a0974a729591c9458e14dc8cdf1df2ff8733f49d789d8059f957c436f077c1e2876d5aa6018d1cd5c98feff0965d4dd28b27064e34fe56a1ac50926ac0eee129c603623dd34ac9b6a46ba3d1308153a1bd60d75dda49d85ce4442030ae87ea4fb6e02f70923403849714a955cb9998bd3ff3fa020f5df7b4649527f0f48cf74c779e7a5db30513c6e97b60bdb79268246295292bc28ef06942a11deff3fa234454bffa9d283a5e7295854070a944f39f580f4f7ea93e4f6a740b4bceb55ead37713e2ce9144295012bc20ef06942809deff3fa128654bffbd274ab0a84eeef780f2a44f93de39d16af27716ae9a7527b7c461779638bb9c976e1477688d673a0f30cc4b28d4f8c9510a30c05d61466e1add615e961f59be9b041a93ba3b02db37b2b1b57516ef2b13ed096c5f02ddd7927d65a2f5524b57a6c88d97b0107b3b357414e92b7b26bc8d6e3503d6cd9cc3441268fb12283c77e3b9bb5ac512bd23cae846eeffdf61f64cb43ac147157b25c261724cbc1925c981dc88ff7ef63233ba0125f463767a9825f54cd867948e2ccc1bd9d82af6ff3e7763267423f7ff8f5c8f2c4c609ca66471506285372137c77fbfe0cffd245d2762177c56f20dbd1df0f932ec6a99694a1607255678)) else (if i < 11 then (if i < 10 then 0xde84dc1cfffdec69e5ddcc284841ba91fbff77983d5313e24efde529516e44594addfd54bfe837fa0423dd6e80893a53269eca7e86efa6a6f7691279daad3e960d53f39629c47e762136bdc3f9c8846ee4feff3d4ad4e613ba91fbff47ae47098c130847743317a4ff7fe632d797ed32519cd08ddcffbfa7862cdd64a6498a945cb901854aaefcff330a539af2d47f923a35ea6a384836487a392fddd4d32d63915313f2e99467423772ffff4ed6a609ddc8fdff7b9acc3c8ad3942c0e4aacf026e4e6f8ef17fcb99fa4eb44ec82cf4abea1b703beb214bbca24c5e92694a634a5e9ff1f5046fdf7aea6d3d484789482e5469429a1122dd9f2ff8f5296c214a6ee4622b70a8bdc459394ba9726e5a9b35d082d03cd5397456e989a5e81ee539e40df30c36c8c038cdc916d1bdd344c4d05abd9e866ce80751bdd44d0846ee4feff9d4077949c126f426e8eff7e7606743fc0c84d4dd847ea1275813ac6e9d274613a326892eefe181dd13e4869ca949bb934fdff03caa8ffde23527fd71bbe9b907764244a790a966cb901c54ab2fcff038a53ffbd27294c69529d9cacb575ebf69d97708a6788c4676ddf6d989a4e5d040118e62514e0eed50a3372abd9e8669842f918e79d97eeecddbc0ee4b82ce5ff7e768a78d4e0437164ddd182e204335042255ddc938be2b4f06694290ee4a2f0dfcf2c7505abd9e84e7ba070da4716 else 0xc578699efede044f1f26b7dde853225aee40d595ae575949d1074aae04786947c5a95321d4e95b0bdf4ea8709f2585eb76fad66a2cc402db4ea3e5f2d75663849dec1aed9dba39a7680db4a56696863d27a8eb72acf19da04ddb9e0da7383e4c6de54ddb48378e2e03348f35bd9be9edd93cc0796a728c227227ec52c28494097993a1147937d9a94042d935a147d1c26e6eb7808835c158928c25dd583129c29ea85d711232db4e7937cd80218adfb49114aff54facdfc6f24811d66c34942243f774d56c1bb58a14d1fea6c131547b6daec5c6a8b1366a0b29a2d5426d6e0c9ae59cf69538b1441b2b2045c8575dcc6d3a3775f70a8ba1301beb1e45e15e985a8529d8ac3237e7a84edd3f4a9950490c95d850e828fadd34456da031c0c6f8328619b9156c74334cb46e498252f366841c5c38b2f1c18d4776fdf777e774693a69c77335ffce4fd70d965f3718b1bff36afe9dc9a0397c09ddc8fdff3b51dcbda412ba91fbff77a23948510ad3cd5c5541feff3d1e08338d8fdc4d585d2693d08ddcff3f723da42f4c346774038a1295fffeff99b3c648d727fe25d8f222d484b45313bdd14a5b60a1344c8e893723b7efe7406edd8fff7e76b722c2886ee6ace8f7ffefd60e214b9d7413d1cd9c55fcfeff01592fa4a774095b2b849a9067533730863c5aa3e49478137273fcf7b333233507e946eeffdf03cf44f9283925) else (if i < 12 then 0xffef83de9668fd8a25baeb88a27423f7ffcf5cffbd674e35ad1bdce46c1b51966ee4feff0125a9ffde23a7a656b0ebaf89e228654a9617e7dd806225c4fbff6714a77089f1fa8f959e2c3d50b24575a044f9d4534f2856f4f7ea93e4f6a740b4bceb55ea234ac30cb44d71e4555f1360375f6bcb625bcabe53561e96f0be74b69df2762c0cb057611bf7e6662e73bf982eb625ecb3142ba15e88ee26942e695e8ceeff9fa44c09f172bd6c2fddeb3f5a7abef45049f212bd4c4f75a254a19ef7292914f37a40fa7bf56172db8d3e25a2e50e94295daf529fa44c49953435772feffab4e5fd6bda7b351d2d97d38c7c3b2dd3eb58213bef62634b784e29fb4b75a1c58d29c45adc5888a5ac202ce19d25d2d9bea4526cdb5d956229efc6a66ee4be9eb08f936be28d924be2ffbf77f25dbff668feb63777cf846ee4feff9db68d13ba91fbff771ad724254a8e77030a9504efff1f519892a5ff50e9b9d2e3a43a50a07ccaa907a4bf579f24b73f05a2e55daf529fa65b274f05b08bd16a344531c05e472953d2bc6cef06142b31deff3fa338c54b9ed77facf46ce98192e1a90e94299f8ad203d2dfab0f93db6ef429112d77a044e97a95fa8cd2d4dcbdbcebd396f7af69efd5749476872957a2bd28dd8d285f22bd345daceeff9fa44c09f2d2bd105d9aaeff78e9195e0f966c2f44a73aa468a1ac477def535628e951dbeb19 else 0xda8d6e99687fa90fc26aaf2eb541a83de2fe885360bb4c7033c182ed82a5e68e6a20541b81f0ae11b65cfe9a7e036d976bd406da3a05ec1a68abdcf46c1b29745a764acdcecbcbc8c6915d85586ac23ba11bb9ff7f576ecf446d4419ddc8fdffbb67c2eaa2df255bc36e0a33d13ba11bb9ff7f2725df35a11bb9ff7f27831b9bca284841ba91fbff77a0ad53823b4837a1887e3e1f6af5e02e53da4ee97d98d24bd829352fa4d4cb58e4ce42ecef914d7f8f6cbc5c533b652c1f30755312ba91fbff77c7afbf33816d423772ffff4ee03aa11bb9ff7fe4fa12268a73762e781145e946eeff9fb9fe7b578375be7dd7446d4451ba91fbff67aeffded532d13aa228ddc8fdff33d77fef2a2176922fa11bb9ff7f27d39d07554451ba91fbff67aeffded532619dd10d284e71faff672e48bd2758e422476d53f712fe808549af6e7b805da33dd0f646768e12ada97b14dc4e096fa072d0b61145e946eeff9fb9fe7b5753fb9628bd9f681f51986ee4feff09052949fdf7ae2a7719dc4e09eb20054aaadccca5cbff3fa334e5295252a5ffde13ca48754961b75dc28085d13eea39b568ffd6c93da8d3b4a76314bf7dcbdc32a78801ba32f75bac7bc1ae4deedeb32be575ca4db6c29b68eb9088ee5ab06b32e544772dd835997ba2bb8ed309764d364778493ac740572228d325a228ddc8fdff33d77fef2a996b163be9257423f7)))) else (if i < 19 then (if i < 16 then (if i < 14 then 0x4d3772ffffccf5df7be454e33a51e42d214e52a2e47837a05049f0feff11852959fa0f959e2b3d4eaa0305caaf9c7a40fa7bf54972fb57205adef52af5693a9e2c915e823aa663b2f35ac85b6c4b592f2f9d5c512ec4525d1c13de5962db8de96c5f3ab9c5cadb6e4c79c73a8b8258257423f7ffcf5c0fb86d9ab072dcf8fd943d0d9382364ba992e6dd888225c74bf302bdff7f90e2942e295e90d77faaf464e979521d28523e05a527942cfa7bf55172fb53215a4e2975bd4a7d4019a5d3fc162aecd871965e470ad91fe7a55b2f25eee48a7221f6b58e096f88d3ac045ab7a2bdd118ad0886b8d799bb3fc1943da58605eb28454a9297e6dd805225c2fbff4794a668e93f557ab0f43c658bea4081f229a71e90fe5e7d92dcfe14889677bd4a7dfab5c675821fa7dd514a9408ef261429295e92f7ff8f284af112e1f5df7ba2a84eeef784222556f4ca16612f15ee5a5661eb5c3b76ca85588a83a4368583ca0aea2d5039c24e76ed989af1c076d0f5671e7bf858a7e0f60cd004f57cac717d3841e57dd8a9716db5a03c075d435d3f1f0eba36ae0f833bb508660a0981b661bbc0914093c8111eaa668aa494b04c76eaffa59024fd3966e294bc64a6b7e99a68b6aac8edd6edb3a24899b027ec816ed4be446bcb885c8b8858a40461615d26ac95e843edbbf6f9782d4cf23521765f2e2ff54288d688a12ef5f8a81442c2 else (if i < 15 then 0x3d51fd594e0b6f46a9e2406e0afffd4c53a7dcb32ecc40dfca8dda749a4fef94f83db07d5958f8ad011b676a3349691acaeb440e89fff7c8c6cb35b563267423f7ffef714311d8267423f7ffefc83651ec962ea11bb9ff7f27cb754714a51bb9ff7fe6faef5dad661ab2754451ba91fbff67aeffde55a2754451ba91fbff67aeffde553a26b40cd7564451ba91fbff67aeffde55cb5345586774030a9454f9ff672e4abd0775a7b85558e457cda681b6484e0dd8b8c81dd32b645bc1aec9a0906d05bb3e2cd83556b960d78721dba656b06be6866c2b5839d0fd61e666eec3826d05fb666ec8b6c953a556b06b99114c74d742ddc6d5edb6c13aa07ba03009ea7dbbdd362002dcb69fb78dccb72513ba91fbff77325d277423f7ffefcc4d66cb5667bd80ee876c0bd936d19e09ddc8fdff3b396e9bd08ddcffbf1bd7e42c1c51946ee4feff99ebbf7795024191ad13ba91fbfff76349b4e6ba89284a3772ffffccf5df7b4001a9d471036ee6a6881b52dd7592e2a4e654b9998bd3ff3fa020f5dfbb9a33527fd7470ee8deb826828394a654b9994bd3ff3fa08cfaef3d48eaef11e981ee81c23017d6fd9610cf298929c9f36275192524137512bba74be846eeffdf69d51d51946ee4feff99ebbf7755ad32455947743317a4ff7f8fcff6779de56dc1fd96b0a68e4414a51bb9ff7fe6faef3d732a6546c01d3242c7b6196529 else 0xa4ba6d4451ba91fbff67aeffded500ed89e21145e946eeff9fb9fe7b4f48f5beccebceb5ea30219f0f120f92eb85833054924182415c148a802b1584374c6e89bfee5bc515ad8d2c76fd7f2fb6699f02120242de4f69292bc6e9b609ddc8fdffbb673a16ce622aa11bb9ff7f072a3f4c58b3142ae172138a9560f9b1f22b2a3fa330054abf9c7e987aa5d483a456a25f81ba1efe6e3a1f272c5881ce4c177a5d6c4bd2335dfb9ef16d2dec2db6a5ec2f254f7da1dc9c7b5e517e3bb53ccf5e09efb8651986073ad3b37396483adb97ae6dbbab522ce51d41ae846ee4feff9d92a7a6b232ba91fb7aaf6578c29ee2d4823649718a951b509c62e5ff1f5046fdf71e24f5f720e9d5ae1b2b7fe51928bf30d438d4783cbd4e53ac447859de8d28c4cbf172bc1fe27d4a783fa35489975e71f9d1d2292c3d4c89122aaa73f2ca7431ce5608bb5c77821f176229c446b877b9eef83587cbf0f07753935170a337d03de5ba72448db1f58c56631ba8dcd882fbb5c6b5e7d7821ba8dcd9348f7b46abeb266adc04dcc75a810dd0d6b8462bb83d87296e97b6fbcc6ca1eee918c53dbb4771ac2d8374e17f0cf3739ced264bb247f149db31afd5fe88dcb75352679dbf8425ec89da141173adef9725aceee95243e798d05eca7bd4f44b6bc7ae29eb38ad79d94ad55db694f1cb12dca4d556b0b753c6a3769f9b3b9c7d4bbf032553e2c5)) else (if i < 17 then 0xa5dfde8314a52a905103ac72a294a9a2a975a0e8d734a8eaee3454868ea74a4155de7f4dd2b52f257ebf66712dc40ab1c6750daafa9af08e284a3772ffffccf5dfbb4a633ca230ddc8fdff13eab12a49fdf7aebe16ae41556a996edd29ef88a27423f7ffcf5cffbda7a5306a9a1643808314a758b9990b94ff7f423d5645a9ffded5a0ad715d509593fbbaec3d3cedce53bae478815ea277230af3d2bc9fe445799f321e75bc9fa5600997002fc1eb5597cacb8f966ce9d4150a4b8f529c2225e744754ac2b7b3ed94a7f8f342791218e73bad1f7722ea362ba459c9fdb560df7757060cd30e8be7147fedf39ebda638d236d2a370b3d0fec19e81ca11d433d03782a2bdf302548ef64c71883fff60c8736da9c014359a85d6c635b8c38529eeca9fd7073fd8d83af0e715dc9e8f055d8af44a825b66a06fac30cc4c4866a2b61bd1d87620a2766a7ba56b1e8576cc75423772ffff0ed8b567b236a11bb9ff7f276a13ba91fbff77c0ae3d1360ca8641eb846ee4feff7d1927b449cad24dd24f6dcfe07ef0f37797e1d1da2bbd7f1cb2b06b3bc8c2825d0b76cddcb982f6097e5cb06bc8c2908581ca210bcb0c595866e6c66d0bb0867c9c26f76de66d03a267db18de360c7e5b32a11bb9ff7f27739dd08ddcffbf0b753337591bd0fdccfd38d13e864c4451ba91fbff67aeffde55527bd71145e946eeff9fb9fe7b57c1cddc else (if i < 18 then 0x8fb405da36ae976fef8fbdbc84b6d1a9db1f27b8bb60a309ebfdddf41bb7ad60d740db908dcb8ce42168ee4f40138086c436a11bb9ff7f27b5b74de846eeffdfa9768662674875e188a27423f7ffcf5cffbdaba40a4714a51bb9ff7fe6faef5d256ba314299972030a941fa75f31fd8892d4afd14fa857735dbd9b281f51946ee4feff99ebbf77f56e52dd7c4451ba91fbff67aeffded5bb49359e5196c27423f7ffcf5cffbdab779318cf284b69ba91fbff67aeffded534df4d0447295382e506942a3f533e15e56794a534f56ae927a953a39e39b52739fcdd8434e624c224e484714a30492f714cb41e5774096f426e8eff7ef6d892441332a228ddc8fdff33d77fef2a73df4dd7c6a314a73cdd80c2f4a3f429a49fb97e7b57efa68b47294e79ba0185e947e953483f73fdf6aede4d80e3142d549770b911515982e59753e51baea4fc24514f71ea87afa55f0e52375c85ba4ac909e577d3e9a59b65ef902ec5edda4b2dad2873a78e565f7b1fcca621bc3be59d572c489df656b3feaee9de09ddc8fdff93afea15cc8a32df5fadac2e8d86b04fadcb5d5325ab88a27423f7ffcf5cffbdab5fd36a1a51986ee4feff09655a9551ffbdab19c0fa9a2e5f05ac228ad28ddcff3f73fdf7ae7e4dcba6590a944cc9941b50a0fc387d8ae907145555bfbdabe95639b9afefa6e4b39428e1922e37a068f9c1f2292b3fa144aa02 else 0x4abaa881a06e40a1122cffff8832a55ac8ea3f4f9d6aea11a92ee9f99035cfa7560d01954ef9a0eeafad01549a60161dcf6d579a7f53f537f43b987e53e53721e16551f269aee89b60735904e8a56a3be51d25a7c49b909be3bf9f9d09ddc8fdff3b95c61df622cad28ddcff3fa060c058fdf7ae062bca22e40bf00b53de1145e946eeff9fb9fe7b57a984330ad3cd5c9afeff0105e3c4eabff7cc050bc952531bcc238b104f52a064cb0d285132e5ff1f519612256d10abffde034a43c852d3fc7c3082ac6a242bcd61550579ee79694eebc7a2d7a54f25e8d7242db4b21a4fe846eeffdfd3e95334e613ba91fbff771adb846ee4feffbda64f15db746b14f79a5e2318e23c3129bf3095ed4b155f3ab9ac72a5d874fa14e59da6607150dc15de84dc1cfffd827fee27e93a11bbe06725dfd0db057f4756571951946ee4feff99ebbf77950aa6d750023be54594a51bb9ff7f4069feabfe7b576bfa549a2016217ea9e202fcb694774459ba91fbff079466beeabf77f5eb34352c02cc88a27423f7ffcf5cffbdab943cb59b05eb208569d9347333c7ff7fe6faef5d2d7d2ac85b23666877a24479799ee5cbdc24c54b8897e459b8cc0ff052bc3891efb8b8e0314889922be112d0554f9674aeba4b724f8e0a295126974c6a539bd6cf43db2d071ac7e7872b6b5532d4105768b8f2c824f7d7d423533960510fb4edbd67707b))) else (if i < 22 then (if i < 20 then 0x8f34f543e241fd90b4513f73fdf6ae061e662ab9bf0ea9324597cf529e0245d863ea06248c31f52d12d4b784513f73fdf6ae4a5eed2f4588e75f0beb1a6bbf7356185e8a912234e996c433ca92b0b8d48ddcff3f73fdf7ae869c51234b11e0444916b5af54be04eb4add20a969a5a2251856ea6763a5726fbe1b39298c284fbd6aba59ea555257ada25430a254fa9b6c39b9bf4ef349d171423772fffffe9656633a2992d08ddcffbfd3e84ee846eeffdfabccd55bba34a11bb9ff7f7f4bcbc6610a944c8915610da91b903085d4b7449b6f01a17ee6faed5d0dde0ab52d47ede4feda72b57b14254d53ae4478499e1a3cea26942e6aeca84f11369f1241fd20054aa8644b759dd56f9e3ad5d4234ad3d25223b58ac52a0ba9745a56925a9e17543a2dab34d00d6b0475cd0b09aa6c1da3d28cb4e8fcf3a95d6cfe6bb55f141d277423f7ffefb49ae6b349e846eeffdf69d54d1d11639ad08ddcffbfa7962e0f71423772ffffcee6afa9da3851c225c013c911e5a4b82c8e4be029a278137273fcf7cb3cf793749d885d6656f20dbd5de68eacae5a1e7871a8afd3c2dc50a4dd5690779cd08ddcffbf7f4dcba689122f019e485c2847c56d715c020f0bc59b909be3bf5fe6b99fa53c5d37724cec32b3926fe8ed3277647555241fd4d7c27850a4ab1a9706294d79125683ba91fbff079451ffbdabc250505fab99a028f92845 else (if i < 21 then 0xe272f165155990f71ac1b08609adc5b81b5ecadf84dc1cfffdecd41217a3442adb976a2dc02fac144b79d3b1298113ba91fbfff7357415218e14a64029c22c586704ed65e2583772ffff4e91705dd6aab56c2cda1d2b5611ca825659d35837498192032628aa4c7dfda8a09206a72059fae43eece480c6d1f862e50c4e3cf582a27455542f56750687aa1375ddf44a33cd53835559ee5c99fca0cab454550ce0ebc6c9bf33d54a559160b204aec3c0302bac53f5b5daa68aa87d79bfaea1face549354392dbdf34a1dd72d5b8c2aa2fc2d2f63674c58571a9573ac1b766722f8aaf1a9d28eeaa94d700785933cc556e1e52c740bd6c909d742b760df26ac5a9a2a61bfb6cc54f43bfb8d1363220a29157523f7ffefc14451a41a8f489827ea46eeffdfd52e5164b0c275ebf09d3376f4f216114ee846eeffdf73dd90b5594a53b041d48d28499518ea475435a33e7bf9eb343b14519ad08ddcffbf7f4daa9b267423f7ffef5f936a3e26a98c92248c0b7523f7ffefc9fdb5da148ac47c4651527342ddc8fdff33d75ddf452d2214519c2c750184265eb1b87b21745d43351f911a0eea46eeffdfad181489f188d45a503772ffff6e99a088e030850a1582ba11054a00503f4d59437da7c48032ea4b7de7d44ef9afb365aa01458803d408034e31a11bb9ff7fa7cb75277423f7ffef53db746d3e3e244b798a94c03b4ddd8002 else 0x6261ca9ae688d3837bc521bc618d93486b5822b96939a6c043c30abc352dde84dc1cfffdecc2a053c2b6b0847969917ec282345044aac212094bcb39059e1456e05569f166e496d83890db61c37f3fbb1b6e4ad8109630232dd2938d8b13ba91fbff77ba759084d16009bbd1ba99b3d89aff7fb73e536a2a586a2d5a943464af380c93b0132db7d4ac448b372137c77f3fbb9a86161d1c5148165a3772ffff1eec418bb2267423f7ffef7470443773698670feff3d6d2d15dc2b0ea18d929afc4aad3eeb2664a934d4d2aab283f3ffcfc8da4aa57bc5e96a58a94c344f136c51a5acef95259e95ee1587cea7f6ad3fee9cdacbba2f65eda90dee1587f046b1f3b08649a4e62cb71478cb59bc09b939fefbd985f1ae84fd6631a11bb9ff7fa7ace94a38904f5296d460b36e40d6c1aa9281f3ffef2fffd50a5d59a459694e71e878a5e27422ce5dcb5c51d67b55aed83d5f912bc23b4f47177449de0d2fa320ddcc058380f3ffef5f2bc2ac602e710869989c136f46c102e03850b0ff2ffefb9950b08e383dc1a9d507c388c34bb576ca1bad19dd80320a66fef5ff0f7610a7ebaf6454b0813884f815b57a835a79be9c561468949c126f426e8eff7e76267423f7ffefd7cd8a9252785dd026294f6930ab1b509ad26cbffeff41aa365169d570ba750ec759f11cd32f7d3589aa3c5669cc70e83555f3856297f71a52af51dc06)) else (if i < 24 then (if i < 23 then 0x4ea7fc19ea6445c96651b55b14cc17ed15a7eec8e277d88c67cf6ea7d84d33e80d6ecfb4521ccf2f9e60e39a6acef2ec39c5b6521ccf2906f75747fd329c0533b4b1a658de3c961726d636b75b787ce32aaedc58de3cd03841a7469845cb5e65056659845b44935711d8b2f265aa7155359755dd6d11b56ffc615a70593752a8a6f132eeb6e5b64568adb5adb274dd25fc76adb2ccb688e2376e5869c3ea6ea739ab08eba6f0326e1a6f1a6f0a53b0cb3531a87061dd3460558ff473dbe25559475996d216fd16369425cc688b397f410a495615783d598107b47523f7ffefc1525521d1648574b3459732a11bb9ff7fa7b34de846eeffdf837d6451d64112f6a812a69125ac63eb46eeffdfd50c556a11596a145b847c7c61d7d1f8d7c6636df95a61085b14688e48b21f0dbe25f960015b21016cbd3698bf161d34a11bb9ff7f8fa7b38d28a31bb9ff7f5fec1c8c1c8bb2ce48183896b071ad1bb9ff7f57c3c652dbd622c4d3a476ad15cc48152c1a2b18b5d68da84a40552a58bf32405527589fdd4ad64ac351a50d63a5196bd16b9084c9a884f5620903d6ba91fbff77b7d550546ab3586ab65a94985688d3d562b5286faaf2257423f7ffef74704637a088d24ce2fcfffb7307f78a4368b3a466a0528bc452a3d4ba09a589426eaa8a38ffff842cfd54ba579c9e492f3db005f8b0db567ccae2c3b2feb4d2bde2d029ef else 0x346bade01d5904d832c2b2a2b5ae358465396b594d706caf38e91d59f45a49a088dcd00e808a217cf7524055335869be5ac13bb208f10a438bc2b5ac10bf14f7bdf69b3458adb459aee01d5904f886dc914559ef05dfa4a57205efc822b456a89645ca752d4f2d2b94cbf68a93de9145c715a6965a4417c30687467925a915e02e2a992b9f70e85297e5aa29c051f78a13bc238bb0bfc2bde284dc91c51b724716ef73af3814b79afed7b5f8b8d4eebfd4bde204efc822acb75fe4abeb4dab92e34a6bff0ade914568abee9585fe7553d9f57d85bdb2c6bf6caf38e91d5974be12e34a751c3537388c51964b4ae3e2aa7cb76894935a8e4309c0a1715f4d71c5384e6a29fe2fba7c82e3a0d579a7dc791443fbf63622ae903bb2e8b65c405cb7f2e152f78a13bc238bb027e49d1bb55d971bf81d59bcc1bde284dc9145595fea338e65faa5ee152778471661bdc686dc9145e7466dc85f632dcc2f75af38c13bb2087135a1759318c7f68ad3535b3568d95e71d23bb2e8f84d73c81d599454ad37cd21776451f24ee95e454df08e2cc2fe5e40cd95b60ade9145c22a347e43eec8a2ecddd3edc13bb20879b7a236b437cd974a737bc509de914588574fab9b6663ab90a6525ad55e71d23bb2e8f555b4baa0b3ee85d15c41ab8b39abeec8a283f2ee15e7b56f9d52b794ee15872f4e706a69ece501e48a3c9c1bd7acc07c552d) else (if i < 25 then 0xb9fe7b57e1e1b99c238ad28ddcff3f73fdf71e39f5507e8e284a3772ffffccf5df7b4209a9f0f0d9d9a48e760e1d012e8b78c535bd8babddd5174af06517d7c7558ae35ab4ce8e511ca96b80b25e7c547e349faddb386161c2c22f46ebea6f655b362e159ebabe582a9c8dd6ae7dedac644525ab4a71921427d45d0160d275d97f37ce73d7d115ad1d526575686d375adb1d12f28eaeae75addd14d3a175114e4496dd47e3d74e43d683d39adeb9dcfab8eb54b96bedbcb1d9cdd7004e1ebb7a1507ad6f7624b70285b06bb6d43dd55dab1587eaaeaea5ba2b5aa3bc8bab15e7d0ca78d9df33bded4eb15438b45e563916c5253b8f5d5ff754409c6c176f3ee170a4c6968d4b85d31bc5ae8de1d6c75dedbc69d8b102bf954faf50cba19eb13057d83d2cdf3cc585a7bc318037ce7092ec62c5682b495d218653af389d23691d66d9f27288620a2f45096659445ca484b898e767cbcb21d5bcbabc1cb235d85eb6bc1ca2781ae650205fb4bc1cc6d92b06734881a528b52c8a858bbaf8a2e5e510da378d0ca5ee15277847166f5a2256f08e2cdeb72d54c81d5994fc4d715a152acda12b784716a1b5f4b0ac4238377b71bab584b2e8b0ac812ecb0f8eed1527bd238bde5b7571e83d72433b7c0c43fc6e70af3821776451d6b7aa41a57961a97bc509de9145c8df342cacb4712d4b0c4ef08e2c3aeb0771e15af6e1ba4b71df else 0xbb335f7b6227d7e42f77e6df4ce846eeffdf39704419ddc8fdfffb5b669394a538dd8032fa097df6f86c7c365be6e728a5294f37a124c5e947f499a41e9f2d473ceb8cb6feb2e149ad4f0a17e3f49cd08ddcffbfd3d40b53795b2eff39a11bb9ff7fa7a9170edf96cb5353639d1951463772ffff0e4f99238ad28ddcff3f73fdf7aef2734451ba91fbff67aeffde55524b9a24c12f77137273fcf7b353cd09ddc8fdff3b396efc7ecafe73423772ffff4e8e1bbf9fb2a74efb9653c74712259ba564e7e5f397301b6b6c9bf957fb66bbf9b151fc6de1b9da774451ba91fbff67aeffde5578782e8d6794a534ddc8fdff33d77fef6ab66c393c977394e2142837a034fd2c7d2ae967aedfded56c99a5fc1ca53c45ca0d284f3f4d9f5afa01a5a9dfde83a4bab9acb3e5dec3c36767933afdbc83a92d0b3fcfe29eeff3f47e6b3ce4c209ddc8fdff3b050ee87eb7f0f47e39bbd2b7355e154ee846eeffdf29b01eb2f9fb1d4cef3fc79cd08ddcffbf53e02409bedc4dc8cdf1dfcf4e3d64f3f77bcea6f7d4bc9f6e1f51946ee4feff99ebbf77756b9c92ff7c3fdd1eeb1c51946ee4feff99ebbf7735664a9e7a5697e57e7e9f24c12f77137273fcf7b333a11bb9ff7fe7d78cc2743317a6ff7f4011f5dfbbfabbdeb230b31985e9662e4dffff8032eabff784d4dff587325e3967944d5e988dfdf7b393693ea32c85e946eeff9f))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then 0xd97b683c9bbd87c6b31d03c92acf9ab2777636599ca593cdc317db0b2ea66eddf69cd08ddcffbff3a5ba9d339a7fc0643e2a656ee4feff7df670c9fceb64a84ce324f9cf19751e2ce17e95cc8ddcffbf9b844a3aaf91a132cde8a751f213227323f7ffefcf36c933408692a796d9684b6d70616aa333a4395279cda8fa3192cc17c7dcc8fdfffbe1cb1b243ba131fc9cd14f7e04a631e646eeffdf0f3fab23c8b41852abd87d5d907672233b4d31377309fdfffbe16564a45812c3cf410af645821131377309fdfffbe1b42a92a6c390daa98bf2e885e18145f1374fcdbe13ba91fbfff762290c3cb5c6f5549cd6e3846ee4feff9dad86f0f9846ee4feff9dd9846ee4feffdd2dd3111523606ee4feffbdba2069fca43268e0a957ce0e82b09564b540b2697544e4cb9db3f937c337e771072573f73baef05f36e3d3e89fc87297bf7a7f69d484112d5b7fcba0c98ddc3fbc56fed29409c0fc9ca4b4ef97464c6e423f1acfe6c395f5ab76095a31934d6ad549c27269423772ffff4e634bed6606747fb66c8912ca9cd08ddcffbf73e0846ee4feff9dd988827423f7ffefd9323f4794d18ddcffbf2f7626b5c432e71acb31ed7ee3f08f5e3848614a5331367223f7ffcf5cffbdabe5ea8b30ad9cdd168992dbbab7cc66922eccc6fedf613b67df32f970569b4fe846eeffdf5bbc79782e8d47743397d0ffbfbf759bcb394a2c else (if i < 28 then 0xbdf0efb075ff0e7b966d8bdab9a5a214a650b991fb5f24b3544049ea814f2cd57b400945a43e9ea91435b8b3899d96f0bae9f55fc29edff14dcb5edadc95f9fdb46f5adb95f9f5d2d86a7955d9392df3675547210b77fe7d3f553bbe9d31cafa1a25c197bb09b939fefb858034529d6ee86ee43ea4d4549dbdd44bdce9f7ed48633e38a21bb9ff8580fa519d13e72954045fee26e4e6f8ef17027a470509ed2817620f044a47dd01a1a36e17b923abab0cd2cd5c44ff0b44dba8c875d8bab3a9cf5ecb8b357494bd6b5fcb7b94b55354a8ecd16fa7fbb173a7bc339525abcc72372037c7cfd232bdbfecdd711b334aa22f77137273fcf78b30548aea7471a0c82c77334a9303b925fefbc5234b5442a044b939f634bd66d38ceea61d2f6de8287bd74efbde4deb5e5ad95156d7be6960478911b6b25249afd23afa7dd9a929ef2c64c9ea8c17d18ddc672935b8e9fd65ef4e671ad18ddcff424058a84e17c7a94b6257bd20ddcc45f4bf40b4848a5c4fd36b8f52de418ad28ddcff82403ba8ccf560201c54ef2a5d6a7514b27092b27423f7bfe8a5a0020a520f8a4a50bd674e5dfb281d074aa8e479a9de4d285982bc38ef7f91225019e5295f72bc1e7b0ba860e9e1d223255f54270a956acba7a254587a40fa7bf55972db893e1562eec5376eaeeb55ea034a285da62e67338bdd8e2cb4d43c3cf554dff4d0a1f1c3e6e1b3 else 0xf5ff0251c3aa13bb25c476dc0d11cf9ecbd48cf6e19dbe33a93fec36adce52984496bb01b9397e3d8577767cd833350ddb1deee06cd9ade6ed9482f43466cf3cf4fe973b9399bbdf3307167cb9cbcf620724a21bb9ff342d8050335beb2d6af7abca525afebb01517ffdd3683c731faedc1f5a1721b6ea4bc977facddb8fc6ccdebffb62e72cb103c3e552ba788b1a2b1cc5c63a87294f8922b2dc4dc8cdf1df2ffe0e55bdbc5bd4d8e5b267654a4a1c762ec720e5a9c2449cebe6b42f9d1cc861eb46f0cefc99122c32cbdd8c62c5811c15fefbc5a32f559402055c2a27724dec1140572a03202bd5edca3bb2bafa7cb73c6d39f3142a822f77137273fcf70b0201a982041f950bb10703e9a86c817254b70b7e4756578bee9b3b334a61ba990bd3ff22518a2aa020f5a0a844d57be45404ef4c4d6cc7ddf1f3ecb8676abb638ef7c699d2dc5967929d97cfdf36d3c981dcd8347f96a8597667be768317f6e5ce9ef977443772ff0b03b9a73a074e52946ee622fa5f201a4f45aebf76f6cc6c23b7a89d762a4a71ba99cbe87fd1934e652e483ded423631a7fafdaf3beb1c5b14b5e5c4d63b5ef64c7dd9bda7dfd8d458e778acb0cb57cd53b3805bd4ce3515a428ddc8fd2f109da632d74322d254ef2ab125853dbfe3ce3d35e51da428ddc8fd2ff81e5399eb611163aaf7c8a9d4741c5b9996360d92f78f2b535e701bfb69)) else (if i < 30 then 0x7423f7bfe0bbc3ca5c0f8be8b0ba48348952b3195dc2714a94a03ba2af3b5442e5662e4cff0bbe30ac8022ea61511756177c7c28f5777de422a76c856e1e56ce55d79e8bf06a617acececea6a1514a539ef27423f7bfe0e3c1ca5c0f8b72b0ba48848552570b87bb2a2c74d3e87cdfa050ed9d7b8ac933e5dda9de37729f33ffce94bdebc00a539e2225526ee6c2f4bfec4d600514510f8a1eb0baecb9a0d4dff59eb3e97596f294288992283772ff8bb4bfca5c8f3dfc5517e90215917acdafa8b3b3b319cd520aa87ac541df623984a50214258f7dd966081b07c3e6dff0a6b910c6df34159236c1a4d537ccb23d30376d84a43130c4dc1b627b7fd90c1836f4865ebff72aed9be64fd2c01b7acd3ab7b4bdbfd70261e9baa1e4d9e2c94d7b27695e0c31e8865eb12f1fd73b766e374bdbeb4d7b628805373185aee818db25ddc4d36d28eb3536f16a1b4a7c8d5d06dbd0f15b74dfdc9997f525ae1875fcf21adb897d3683f7b722764f6b7e972de1f313bf767e8b257cbc57c3af622527bdada8af5049754a882536fcded84a8241236c4e225b31da2bd9572d304ce36bf83d23bcf3a5faf8b557a6af7a24555cc36cb54f7af5f92a4452dd13b4b4a62d6945ec7f79e30f63934d8f74b7d3ee08fd6efb16b5cc99d1f27aa9d64e7963f7158ee4657679cfd476c7ec9956474966b99b909be3bf5f36c25875b7199fd1cd1c else (if i < 31 then 0xff22756765ae073eedac2e7af9a98cd4ab3a2bdb7befedce663abe8d75d069eb2965ebd6766793c28e38cbad57ac6cbf56b66e6d77f6506a3ba56cb3762785b3834ce23187217c5121192651cfd096cbd0ce7ad69e93ba29d2acdc12bbb349c5f3cc1abcce2ca2de66168d30b59b3d3beba9b3641699650c328bd2ce0a7c9955adccd8955798c5257c97ed3f6359df5f16f5b758e88319fc69a6887db115af3235787359cc3abe013a63d9cccbf465769802bcb22c66294f2c8b4bd7a5f373c606892b2bd9561697b05372d1cfc95d7ebb485259d477d29e5bcaf498b2f8bdb195dbc1ecd2594aa4a22c62cf8a7d78284c638d4569278bd443671a3b7436165b6d2aa51693d50693c5ec772c5955d7e136a6fccaf5d7b0afbae6b7fb62f3f2ee9e752ef3a74bdb1e93c84a5298d27423f7bf48a49095b91e141d647581c824a53ee76ca697b0f76c4fbfd36a5fb4cde6df69b6a7df51ca53a2dcc8fd2f7ae9580145a90745e5585d202248652e736a349acd3476b83d875cf852dc6c5fa6df41cad28ddcff8240c95899ebc140c6585d08a81ca596b6a5721da53405ca8ddcffb2878b1550927a50448bd505a269945a75cdf68a75922b56d4adb5ae69b7e37d710a9554499668b9998b94ff45eac44a284d79ea810f13ab8bde2d2a23ea28a9fdfed79d75c62eb7b9a2b2a3d94237d359b442acd2b691ded673360d4d5298c2 else 0x6c71e97ee9fc9ce14192d94a16b3c565dc85912e12cb16f5ace5571a6b6c857730bb24b41209648bd8b37f1c7b689cc61a8b92c5964b155ba47629cdd099c61a0bafd6b2525bd86a53d862fc876d9c5fb9be8cbd90d5d7b08db33e8a86dfeefbfb490d0df53193b3143e16af15d18ddcff02d1ba567fced420f933d42fe379228fc674edcb69c5ede6981c618fc6f45bdf713bd928919d4e8ec911967e635f46bc9b1e36c3bf99f96ab95ead24ddcc611e34f3bf4064ab955042dd729aa455e9ac48c50cb1f5891213304376de2c2fc5ede4981c61e1e97780e3286d23ba91fb5f082852ab47088bf14a192ad7cc44992065e946ee7f8188502b733d240ad4eae20f54a5b2f56901de24a3932443bbddea8bd20d284acc1499ff450f4e2b21ea3e74b63cdba6a852fb63dafc18eae3d1c6b4625567297cf46d7992c214a71bb9ff45a22badccf5a0884aab0b44732a953a1be44c2fe334d31dad6ebae9cec0510a14c1db6232e546ee7fc1e7a395b91e16ed687591484b55ca771dd1d71d911ab9cc79af752d74f371e5dc5d3b5917c4781f6ecfc5f8fdbbd36dcfed8649529af27423f7bf4884a195b91e145568758188461590cae45ad742378dce41cad28ddcff22518156e67a4090805617040a51a93d55305e5baa7594d254759da71bb9ff059f7c56e67a58f49ed5452207955a751d39b7d6baa6dd518a53a044ca8ddc))) else (if i < 35 then (if i < 33 then 0x592f7323f7bff81be4eaa56dabae9bd132b4dbc1be24ddcc519ecd2fbbadb688726bbba93a8ae6c61597394be38e477423f7bf105019578f19f52e19cac343d1eb886ee4fe1788b2b83a488c0c486d28ea97f96069286a218f5637859067e26c64a82065e946ee7f91c8882b733d281ae2ea029118966af9e055a1f8bc72a6a25091ca13efd898847889b0df5dddeff2de994eeadcbe98886ee4fe178848b87ab21c148dce2a1fa42cddc8fd2f10617065ae8744155c5dfcd160a9749ced812b4859ba91fb5f2042e0ca5c0f890ab8baf823c15229cf8601bc0b944e16287a1dd304ea4d023552042a4859ba91fb5f10687e2b733d18087eab0b013d60a9943780a25a07294b3772ff8b44e35b99eb4111f8561788fe57aae2cd378327dfd0ee886ee4fe17bde9adae66c0a89d376de60df551eabba190b79a90071de3259fa4bf064c9d756d3660bb0316aeedcea62698b4dbad341aae43272b8735ad6cedb67be83ead6cbf6e30c4addf263efb12ba4d24f030992f3b24d1c4ed0116baf69cceba3dc0cc4e9bd44d456e6598640316aed3010bd7d96cc0d97693547e815bc466bc8bf3a8dbb333f6f7aeb18927b3b92d63725b9476bcc42fe3e1b98cdf6502c458de62b70f66f017b822f685573cbe15e3bd3a8e7748d7f34d6d51f6eeacb98ca73ca62d5ebaafe62aded9caa6a22dc67bedb01a52da17f078b668773ce5e1 else (if i < 34 then 0x2e5069130cdb038a68d85dc11850d1f274f5a8bba8ac3b5add254577515577265f7aef5911ddc8fd2fe0107257e7301ed18ddcff4240bf5d9d03b3c13741127cda59223da76ee4fe178866bb3a32f3065979c3a7cab95ae1a2c09b74df893ebd9faa23ff9433ffce94b7f3ec8ae846ee7f0120ccae4eafefa7eaac3b2661d2c9354b6d34255cee26e4e6f8ef97bcc1ae5eccb649c3256cb40dd3d46b43d5a328132c8a8d2b4b79d0699759d43889f0424082850920e992ff77e8a1acfd9a49f35e333bcc52c65d1efb1e9a345f6c2b6160924dc28dbbb5ddd96a8d4dc42e8a049862435175a921365c434b79a5bca72e7a5d0669a92b995217ff325f313efeef29a12e765e4afe2278e7627f07feb2b2e8fdf57c345d976fa68b8ebb39b2fcf795dcb9c49425924ad749295dfcd84eab61a7e42f257e7b59f176b2e8fda5ecdd940bfe24baa8f6325f9b1aba6262e8a2e397d726832e7a7d998d6411ed69eced65b58d2cb57cae367c2efea867af746fb7050f228b11ddc8fd2f18a173753afe5675bcf3c45f465ecfbf5533d3c73a0a7bae9aafe00b97b6157cf4585122e9dad2badcfcd11561e977946e406ceacda7691c4befd2354aebc2ca369baab143f8c693ae4bdb565d87dbb3b8b56edc687ebd3dbbed55a666ac44595bc662e7a5b4b74c59136111b64cbfe38314a420ddc8fd2ffc22b97ab8eda6e3cc80992025c9 else 0xd5fbaa71e58aed880ec1d88e1d23a8680c3787daa231901cf3c37dcfcd59ae8cbdcf19d84eddf59c22a85704c586362a1ac385907c688b2d1a03ed313f5cf4bba6abb6738632755e67188dafbdd1bd3296b8e9ca1bfaf8b1562437ba3e7facb8a14363042bf368bff646e34661899baebca143e30886ac5cd93e2caccca314f3c3ed457c607e38557df88df2de8bc69014f3c3ad6aa8c4880f3d4ab1111fcb31ca981f6ed330c3cd2128cc406f746063cbde2b41d40fcb513f50eb385ede2b031bf5c3313c99d95f4d2d6b51d8280a9d890c8939136a548ab552f085a6581f25432880861a4765e20b4df16a51928f4224545d4339a5289a5540e1a02f257e2fdf9c171d635fbd4da54c4c6c5e54fdd479de9d0cdfe523f3a2f3d8bccffeae253a15a51588c6df7dcbbb36f0d7d6a68aa9ca8bceab9e3cede7e2b438df21733b25be9d8ebfbdac65d47197f01881e88ea1327f5be23a4a7cdf805f4c365e745c75c7bc34a6f31da9f8d689a17e6aba8e92185393d2d514fb6af25131fad51169f5ce87a3e25b57a33236fa13f76a1a7d35c1a8184f7dbeaf9d9ffb4f99af2613d5490e5ecc3aa43efb4054ad87e0c5a77df66da8482dbe59dff6d957a1e2e3dda42d8907a13a09bf8bd8899dbbda0a9336254defd20e546def5d54fd29b7a3f608b5b3a24ab64230074dc1a0280c86fa6b280f2cca7d2b2777d0940ea3469fa2)) else (if i < 37 then (if i < 36 then 0x1cdc51b8baaa8bf9a38e09654c1c5fc4708cf991f5e7d43945fb750a78449644574ae81cd331d5fd9caa4ec95d1d0da5a65cc88b2a71a984197d7e233e5cf0f43d8357cfd5af1fbf1f92cfa27e74d26f8b9b0f97c75517748c7cb0b6e307b1c030ba337f0cda498af8705628d0977622638d957c36fe8386b2bdb12e7accd2f2c847ae27792af6458523c80b1bc91a297f3ea82e94d205ffa0a0a0fd630cb7fa9c02c770bedfbd9a57e36a5d8de2bf1f4e496fb9f7173c464aefef870ba5813f5c63787f7b4699027d54df51c2730bde87fd608ef1349ed4dea1cd9de3074d0c962792412f33c4c9108a1cf181f9e1aa8e6221d40a714c15ef22867b3ac7981f1409a1468853d7a553db23d28131ca447cc8db191d55768e09ea79873b633c8ec2c6b861206e81f0228653cc0f6a8af32aea0781b63d4a7b97d7d25dd6a3df685547098f0a1e82aba15389f870cb4bf36a7ab513983a82bf885c8dab75359253c033f6f5e3f743e2e5f73eacdc5b0ef0778cabfb5ddc4f8df673d98f69de61b652cf1398529ef7910f2677fc201618864ac9233edcf0a28ec9d8c8180ecbe5122fa37e382791abf11f44b830306e28ea876b7a57eb6a5a4e2794ad0467308c5dba717a1ff99078bc7044f425f4c1e7f3213e303f1c635485952d4a1d63a0bc9b3a74605b8e60cb1114f323cc738c81f22eebaab6d88e3150dc7b658bda55dfca else 0x5eae8ce1a0885c45711a5a19c325bdab75352d27e0200c63bde7f187c4e369468619f80433349c08539c17ac8be80bf98b1e0911f3a3f9c2fd3247e2c37ce1c853b8a4e8d276717ec122a16092cd049be93d23d44bf40b134902d38523c64bd585ef9242b24da2cc2499511d529e171a9279f2abe5a5892483e98112b14be68b02892e935c464fdd32942d73afd877d376717d8165f2cae8111f6eca6576b925bf8ae2485fb69f2b60180a92692272c4875b4af22ecd1762426d329426d333fef441ba9413553832256197e997451247268d4cba12518a0c95c8dcdf8f3573d27b46005f585f0299003269c4876b8af5a3f6184a8fe9af1f397db12669c447b81f25c750718c2a1c69cae30b13c91a133526fafbd17b46f82e3424634cc4986875c5fbd03fbdcb4222ab2f5a44d5fcc8fa0b2d893a5942609c1b6268ba485c7d2fcf4f2f1c51ca0289ff7cdc14c78bbe67c493c457d6ab965749a9a2c4c5f00afb514cf67dcd2449bbe891a884575de95ea3fa9248d2fa189278973c565cbad3b2e6769607637530fa14beeff9704cb93bbd4bd24f7f24f2258ea49d164a1a1ff908f324a5145fa2485a385225fbf9a04217fcc3b1d37e29a414a7e193b47ba2bfc01f6fd64bdf9e91658d1175862febc4a913223e303fbc5ec4f08af94169cfb11b5e40c8a7be8e40c3bac018d96013774d88f87043e7950a9eab3b7ac5fc20) else (if i < 38 then 0x79ac80575da1d46d454e74efd56b169fe304be84a07a95a5bb2b6b68d7f5f1bbeffee19402777a096038a6a1adde65a1a4f1dd1f519ea415e10b0d49fb8c50c9be7f54a10b040cc74efbad4629feec1beb2f788c37eaa56fec47568861441de0abd61b027fb8c6f01a0e0cafae312aec3976c2cb01f9d5d6116954771e8c6c95dd10f8c3059dd72a780eeee8d53506e1d68ec2d5495da69f81e7efde67bfabe3706038768d11ebe7d439e5f8f5ca0b9125d1b5fa9e633aae909f53d525b9a8a3a15594ab78156bc3583ebf813fdc177dbddaae5e8ef11d43f259e1189df4dbe2e6b3e571d5758fdd1fac2d1a83388d303a337692027f382b15e44bbb90b1c64a3e8bf23494ed8d75ce639696777fa47a92af385fd467a478896bcad71fd5962ae90200a37242fbe36038ed0f86f3fdeed5bc5a57a3f86b0ca7a4b7dcfb2b6c0bf3297d8de14269d818e9c1f0fe6e7e94cf83114fd48f780ec660853dc7bf42bb34b0c38b0135657922d9f12a8a862247fd188c413cfdeed1bcabe3aa8b27301c0fc6c0d3ef8ae68d9df60a7a449aa81ff2aeacce31511deff06a301e47a3cdd013184e076354519c572b631069d1aba0c70be8aee6d1ef34a3abb820b8ca9e4ad48f34afa657eb6a24bfb818db19e33586c4cbef7d58b9b7fc8361d0dcbd1a4586448a77980d18f13cfe6072bc18443a84a152f2a81f51b7646c7230dc94cb25 else 0x91909be3bf9f81617435d047227311fd0f1aa3eb8bb0053d8bebacc94749ddf28888fef047e8a339467c11a68447391d55f88a83b07f7c1091fb1f3446ef7c54c77b4b17ff0cc73d22a08c7e425ff6a3c77e644706053dcb092b723c3e88c8fdef1c23a020f50586d14163a88231e0dfd2a53fc3411d11105adff9e7c8effccb7e0494a6de1ca3cb7ea82303f121dc1707738c72c06f093172383e88c8fdcfc0303a1d4c7c98014fd9139fce3d11b9ff9d6364aea7318cee1c432d7cd0e58980f2f4d3f4653f02ca526f8ed1653f0a1f09a98b9dc317c75b424a8429cc8bd4c5f2a5faa58c8482f9717c697ef1227160becf8853b4e47b19bbfcbe0c91a89328a37aec47a097e1171c9270d27d468497a64bdce58224978417a53aa42c2f2224cce457c78b0ec93ae9690ad6e5f145ffa515a5ff377f775376f1bbaa14a507fe7052aeaf8b26f91514a7f9e2fc5c36610a485e89c8813f9c528a7741be849244a27aae9f3e42975fa2fa8c44c9d6e5f8258ea41095ae442ef4ef778c355ed2633f8277097d551e2a0dfce196b2fc4287eacb31e2f9e24ad2c01f897e6143a93e234b417ce121314345bf63f4d88fd85d4e48f5858a5657bc8ffad3bb2c2452fa524454cf18097f7924d12c1002e39c1043d345e28a7b317e7a9f11a50090f8f78f9be278d1c77e04fec557d3ab90575d0966653f185e99631c4b7d5fe346d2ce)))) else (if i < 46 then (if i < 42 then (if i < 40 then 0x257b893ba7fdf873fdd45c505ff6235492bc805d485fae5fbe1fe19812bc605d389f837e0efbb137c708d181c7b8deee76d98f6c2f842fb02fc22fca8f08f5d277aef639dee7881f55e794a0bb90ae517756f82bed2d57bbab9d1447fad86325902fcefb3fcdebcec9653eea837403ba917c6dc073db6dcbafc677f5e0311c960bf15556dcf55ce373958fbf9a92e0113c86a312a4a3061f91bc5373777a973cc7778ef0b107a1c6eaafb623f454653f72bcb85dec8ec8d8fddb1ce3ef242f65d70782d19b6304eb5457c5759d2b3ba62b519cee1fc3f0fef6e618e031881886e50f0fc3722286b13674dedf34780c2785b898aeebc27ec630b81886b169f01884bb1a5783308c4b55f6235488e6187d2018bd3986ea9618fd6018dedffe190336467a30bcbfd14a4af7feeb49ccd5b85a65e47efaebe76a5cad27e747bcf30def3cbcf3cec32778c89d8fbdf3e8edbc4b6ab0df9288285e32bd5c5dbaee7f9f11a54c09f2127471ba685d8ffd4897245df719b192e885e80275aa13250bf5bd5f59a1b8d7230ad0a5e8f4f7ea813f9c1215bd5f2139e711f8c38992854a5ed753c6537d469622bc202fcd4b53a0fb1de3dad2633fd2c01f0ea9125e5f8e112969e08f8a8bea33c2145dec7cb1f3045fec3cc1a3ce3bef3c199e3cdc93d10e89eb1dede5447be7d12cdb408e9f4144ee7f0686d18b70b0a40b5677c1581f8d31 else (if i < 41 then 0xe4c4d7960c4ea4350ded129c10134472880960d08f0c4ea8313f12c1921f3c119c68daa60dbf0427a4c46ee76429b16caddc472238e1689f9ad60ae82ad8c7044fd043e93601038cf4eed414340902e5048974ca9349a8e9042713dac5e1209fdf34770d7ca7fd7e1969d51201e5294fffcb7e24945196ba9321292ff2e8b275a0047fde7930687a452dc0610d70982f87bb42c4d36d62da2b26e418f1d88437a1d60aaee6f16a64d394cade793a0711b9ffd51846e6fa6984d11918861a4fe09a88dcffce3132d7171846078d1139359e282d0e47f89c672d9a08284b59fadf3946e67a1ac3e8ce3154987b4e0447ba566d9408285342e57fd98f8092d49b6374d98f80328a921a056c0bf4cde0f1ce1b8ec6a66358031cf26aade06a4e9000788213da444059cad2ffce3132d7d31846778ea12a383c519e482850d43c52fe778e1150907a1ac3e8ce31006e1b24f5773d2517b9b7f0447022a140499448f95ff62373bd394697fdc85c446abcd786ef769ee0d8643a25d2be90c5047b95c573a2b7db46deb493bd89cc85e97fe71899eb690ca33bc7889c1af59c2826120a96202fdbfb5ff6234879ca97402fd5ebcd3162a5cb7e244a8897e6a90e94299f8ad213caf0f4f7eac163b8d1a744048fe14089d2f5aaec479032254dcddd0f86d13f63a46163f4048691868da1727e4481c600c746135a224cf15eec2edccf21 else 0x368988c214a744f9ba7de72945ebb0dba276d86d8376e925ec39c2965f3f3c87c726da92e93d01038c242de1f4ee54d397778e1ca31c4d6fa709eeb8475e6249a8689d267c8273946f4ae0db3988c8fdcfc0303a816b2272ff83c6885c8f12c5c5e10c1f9151a8b89093c22fec61f59d6304897021f6058601c2306e078d1139753917c2d8243297a4ff653f124aa803c5a275ba5b858b3cc19f92e915e6cbe1b228b9dbc4b45754d03aea39e1ade6048172c2290912914d615e26b4b38cfd8513f92622f7bf1ac3c85c3f8d303a03c350095c1391fbdf3946e6fa02c3e8a031d432514a75120427321729ffcb7e2414a63cf5e6185df623a224454955d13aeab55367a9fa9a8ca6e37738da86c828c20bf5227451ba38ddff3e234aa912e4257b09ba305d8ffdc8974caffb8c60c9f372bd6c2f41a75648c146dd2591a252118f625e4f28ced3dfab07fe7048d5f13e25725608fce1405d5f79517d469a5225c04b2bb1d497931cc9d36597a4fada8d12dca90325388a050e303c82b1d16ec96e55cbb1bd7f4a66d6f9b740e3b76f0d4fc8ebc8790d3446a9d7867b5e1ce970db8f209196fbd252083661dd19a89d0e3441062748a47d9a06495323d884d8ad1d412af411642991f6d6e623821394d7195b6cf7caa0e979afacae727c95ffab9c081a9b7e27fe114109eaf7914013ad0980a7b13fc3139c4c580912094ee68a)) else (if i < 44 then (if i < 43 then 0x1191fa0e8067658f9df6847c5a7fdcf9e18763668471b79d945e41313cc1096fa06b9cbe7382116a08f5e3ce13dcc5096d227359fadf3946e67a1ac3e8ce3132a706dcb9e77471981319650ac06325577ea67cd98f8092d49b6374d90f9827294aeaeffa84763b8f4f70349986892c8578495ea4e7462e78ae78ce79fc6a88585ff6234aa9423851a2b037c7008f71bbec47b0647884abe28047d5b248757e6193a9ae87d66b238cf6867bbd6c3ec113fcb27978b7e4169bfcbc86b77d5ec3db7a8dfdf3d824328a967489f192bc9fe17d9f9150aae4783df6a3fb8c2c054bb6e48b2ad7777e18615d15c628151f0fad9360b209ee405e05ee403207186032bc432aee214e76236caf525b34bc5becac1332a3eaed145ac33d2f8e0af139f147a419bfb412522613f604f5fb2c0f62d591e28ff2d7ac70dfce40ed74103d4d8d94d184d8b11d41262748586567953e8b80382d13c1d3f8c2447ab575d5e6abf45f1545be4693e937cc092af8119b04ccc9dcd7ec774ec03ccdf0794ed412304f037c9e97d18495206bf744853d32572477bb2be20dfa11ad092238a1a621bf3299101330b7c2ce027e9e979d12c109982fe7d4d5799ea065f4536c1295fa77ee0a889ad64ae9aad4e7799977ee1e575f934cb7550b6b987f7e1024129c4098482911dc53ea798213dec5e1161f9151965cc825f10b635b7dd0181de69ea38530 else 0xc85c6f8ed1653f224a484d2872ce78f06ec9749c607fc67b826393bf27bcdd76f0e63b8def9141642e4aff3bc7c85c5f60181d34862a73ba38a437a46dd87c4f70ba37919003f1cb74a3f509821124c285d86f1e06d4c3b89d201841229c88ea6ee7d14ebef9042711b9ff9d6364aea7318cee1c2373ea6ee7094e891391fb5ff623a22ca5294fbd394697fdc8284c6a5a3fee42de27b89b735487c6be8c1b320d3b6d426429c38bf2523d37725f9cf15cf4f8d5ceb3beec479ca225c7cbf60887e4aa38e139ebb137c7008f71bbec4796e2443824b744f5a9335ef4f10477c2734c5f27f86553f827f79eea20e87d823b2a64ba37361194ee9f83e4ce47fbd46adbf2a4f9a4f9c807e1689f7a4f22a2082fc68bf37e86f77d46448912e285793df6a3fb8c28852956b225c8534b3f1ecf50438e8ab6156d0bb0bc172e6f990b7ce2cebd774a55539396c6f1657ded9c163b7f50e71be004774887921d1292c363bf4533f9e5dfe7a621336d5571918db0d7d969bc36dcd93f800136dc6bcf13164189247f9e04c00d8f47135a22c99ff71abfdb399afa26240c7f3ed74d7c821e4aa6dbb00638cc89c8fd0f1aa3c3dc7378024c0414d14fd078afd8687a4f642e731fe06fb1c944fb95bb277b1391fb9f201899eb370fa31304432555980848cdb3f4bf738cccf53486d19d63a881e1442d11509ad2f4bfec47e67a738c2efb) else (if i < 45 then 0xc6e89c1f0965142535b5e9bc0b77e25b5fa7ed31965f4ea6e369fd71e740d7387de76957e53f45005d7fdc7930368612530e2a0727a21f776e79b03186d076762ac7d1fb65407cc3716ca2d9154381c29c082850824131ffcb7e6414a5b45d9228fd3346da2de99c1f11a9cf3f9e36fd68791a0f836df9e5641a76350c9151b4b890c3c2af26b9f5653fc29428a942b8916b7251d83f63c0c6b89df3437550d2cf27b863ca9217f54bbe4e704b82711aede348f9d8721211254a809756c0fc74f93e234a81122f7123195e772ea9e7d386454e0bb1025b7ec9935813a787f5b873ba721a174a73848dfd702aa9ecdbb4725261a4a28f8a3471465b5f5fdfc4f2cb51ebd87132f504da6e8745d2a4b8e74f3f8736e50d2f0ee77504c575de47e3492746a0face896aeae2d184966007b62127d0ec2aedd5d0454b3f1e7ffd88ff9a8c0e19f49e7ec39a0027085c13e504279287b9711f5804c984f8d740e1507de7d4272100be4c0d27b42e89226a109c58ce13d4fbddce29f28644d37c53b829dcb4559769821aeee69cb5d6d7094ea6dbc3d1c9de3788c8fdef1c23a08cfa02c3e8a03154d3c29d779ea82522f7bfec474069ea9f313ae747e61252e3dd5c7024383c36f9652439217d476a8b7013ef5cf604dd16e6bbe7de2738e19dd077ded1943711b9ff191846a7c089c87dcf4dbcf3afd184bde34e1101013c51fe97fd else 0x80309e238d7bed397ab7c33d9dd7bcab7c9e27a8e1c712681264792a6885e0824da94a1fef769a3e49836ed0f4fb1d979d9b78e729ee58781a689cc8c5efdc94efbc6a1e9ad25acb0d415913387dd71f774d81131f775d25beca1d8526b4f3a52571141959c39c08c86b7587fa9ff3236d99a485363d234b1d95664cd2389bb473141a9b4ca726de39e807114cb2a1ac0e0b25ae72f0ee793a5862437827f49d1324bcbe421a0a9cf03c9da8abc81a34a17d8348284d69724c2584fa9ff32349696c4d96bad79e23ac7efa239d36d6a4b9a2d0643aee0c0991a43c51598c1339a6ca8ae157c3e5fa9c1f9d5f77bb4e70bda5d4589528924853a6244b849848a0fec49dd70cb7f5097e6d9a3fbdc088131a23e2829ab433533d9f46a6fa58b13d235f28c7878aafa44885d25c732832191d2612321c27537571b8a983ea3b6f7cb82615f1b5e5843cd19779eae852db72a8be737a4e90e529411482234d556c18e1b6989d234d81ad8a7b347fd72be8451f670cc9d796d36f82c035f1b65a2095364324774a4e434508f42d214f58be4c4944f29d93e5a94a158213406114476b3592abf45bcbbfb63c6d99a1dbd15c1161374ed6f6b09ba6763548c844efe1b84144ee7fd018dd2999a82522f73fe74740d960bad751b7c0f5757546b05106369910bf8370a1d45afeb6ba7d96f3863b5811994b94ff653f22ca53b54f12a57f))) else (if i < 49 then (if i < 47 then 0xd2acb7c834ecaa481e987ca42286d52b28529130955a5301a5aa45552587751d6fa5ac490743e687d6ebcbc66f355ca586238d7bed1454101bea7753af2fd7b87943199bf7da70cf090b35c5107aa1982051f13164302158a29439677b943a96152158a23c413537142c89ea8ca98e9b4a312558829cf03c752bba7d9a3e2a7847bc6593602a5884787888ac614e4494064dd2da516938aab40f2c3236bd12e95ad1ea9ea80448ee5568ba35ba5b5e414ea4fc954b82296011e20ef651c423481c85bfd933484e68897caad4b477262d429586bf72b00f1b4dc715284130c885ab91378e608220774ca48f2141b1a8de5e512498b1a248a85734f3768a42135a424d144560d4ab7c1059c39c70b3a9629c0e55beb0d4344b545af20ac1d8eeefd0745a39a2082a8d5d13b1a646d2a65368c24a184a82940216c484d786279fa8571641631b4ac7abde9453223c47d3b82722fed034aece7a45181eff87a68ba3d871943a0e72826a7d53024da5b1a34278bd86c704135c61bbeca1092b4124774b448a07b35b39e7a109f1f541909cda4e414ab46910ca4ab475319418e684e786869da85703b9a698b4ae1539b87753d0344c84464b4d700b8058468c05b5b2fa9f35c4441a69e4056be8e5244138e113774eb82b94b84b407d15d8d0eafc552d4c3580aa9c5257cd8aece22e4e26a30f8df6e9f36fd1ec9e7b9e62f4f6daf0 else (if i < 48 then 0xc3aeece4c83c9eec766567fb0b4d5532d4292a792aecc0ae082693118c4d46b05bc28aed363663f310774b298f6c3936d5d869a9dc92dd92b161959ac7266353cd93dd4b0394534d81c32b70ef950c796cf26bbfbd5b6ceca372c8bb1d15e4dd62bb602e1707ae54529ab0295190b0a39645357f0d07466538bd0d2bf3d864f43b2a178608692a2b24542eba34d8531631cc8459a6cf505a622d8479ab6782196505dbe422e4b377228358c360ded89937195430492e42dcf134445a3993b6824a6b5aa5d164a52572d1fb847d797f83700b41095bc91206c845e28d0315924956487b5c747122cd02150c242b581d1765ef00b1880b9909969115cc8d8b90272a61260d01a586c6a53623874ce78622d2025069d7a93485acb42f2e32bd56b3cccb80f68d14cf3569116baccc25df0493e222c409aa70f5369c5263e2a2c8208ec2d73e9937ded4dbc18a4c6809f7dd7c9f469b4afb57a59963a5ed7091e9b8ca5711bdcd5e256c868b34c3391117bc2ad8355630162e32614f5caa440d1a4bad844b0d3e0e9984b16de12a611e5c446d6a5d05f10d879545a484e9d725b9d698345eacb4082e321d7f19850fd83b8e6258515af840a9e3d0a6194e8ab34b116b9d4dda295630fe2d3261cd7ca036cd20be4febc40a26bf4526c43708632fc5c64d7dcb67900866be45f8a0db137dedaf49fbde02199438411cc65e5be4b26b else 0x2a3ccb46e7449604ef88ce471e616018518a13e1446e893d1dc20088306e770d860a73786ca6535bfe795ca17f6adf96d3081e568226d81a4637e66180d11bfca74904dcf3d616e1f069850cccb962d8c2396f22a2452ffca38738c758f4c2bbe1836f8924890440e7438638c70812e144ecc9c682793c3c892465294e1f2144f623a22425a95b4e4e17e1f09e33787cbc59d6c39cca355ce09f5241cb6c737e22a08fff47108cceb744401ff7cf3946cfac1ce62cab9548539ee574716af875dafdb5449ad1c5a8e163154b7bb5c65259a8eea5a7e177fbb471e7df36c34d4fe2d5121165f4b1fc9c6344aea7b1a977fbb4698f48c3bf89843e749f1ac3c85c3f8d303a03c350392911d147eb738e1150907a1ac3e8ce31324719346a34030dd344967225c6fbc87c34318294a778c9f3a87aa60f0423553a4d8c40c9f0a8764675a048f915941e90fe763d4630dce8572224c7088603254ad7ab343182946f92aee6eeafc3e8bdc0484303a39f3a8c343430548918d110337c4ba4295a92bc04dd47d6c97e24295102bc4c2fd60b2dd39b63c44a97fd4894182fcdcb2aa33a50a4fc0a4a0f487faf1e3c861bfd4a44f0180e94295dafca7e442953a8482654d2d5dcfd6018fd33461a36464f601869d8182ae74714e6f0f163d25eb12bcb024f455736d5da2739a88d3a39eaca4e8e5cd4a13ceee4ab2b3b39a27187bac793)) else (if i < 51 then (if i < 50 then 0x39965ed33db508fe09bead354ff0b27202cdb79570e570c793fd50f09f4e2debc395be34c18ee0bdad9e60f3eb591f049f9ce0b444b1fef79697e2db4ab8637cfd4df1bdd5bf2b2e45e67fdb26ac0feaa8f1de013e9053265b1dc17b9bdec11ccd1fedfc13e7a5f1fef5aa19e2a76142a6d7fe36fdde7a0999ffadca70b7845a69bc278998f91984e9c5127812cb5a09cca9f6443154027332bd3aa603b91ef360993411a02f7604bf5c5fb780ce5a7d562549eb1efcb1e8cb5f26822d12669d416711e595a0722f6b2a02e5b54c90609428d6f89edd11eb80b09c6a064de8dbde088965fe28352b1c9e6f7c47a86898334aa85f2db95be322306770963bc1c2a322e9e17270b73b9ad1ce893bdf768665d96f95e180c8fb079190e061d4f950625c83d1614e3dcce9a046e7fff34104f4b1c3b806a313ad47f0b2722508d878127c9bf89c3cf1e3d18c129f131391fb4fc97c4b88044ee7175db3393ccce3e1492494519092f4f56c69fea53d87275bcdb26af80f82d3762b0bfd26fad1986f091860fcddd1be448b709663c3a09d9c502d47d36d824eee82097134a6e4f3bfe5e0849a86399a6e97a1bc29cbee5d762dc106e72702fad8250c0ca3f32d9190e001d2f990250c0ca39308e8639580c6e84538cb12136c0da31be8b76d708b8904474ef031a15ace4e2449242e3a1f8ec43946900817625f6018200ce376d018 else 0xa5c0a94942fda2e2c7951d5d5b244146d1e1a2b0dd660d63a76765386b189bccded859b7d86eb1dd1e9ac5261f768f0d2c1175a883d1c83112e68b5ecafb4fd0b083a2ba23787f637cfc0495cec00063b1f3dfb3c2db041fdfae1febc3f95d7fe33b6c347f3a65a88c37ba234881a3bc27485062c32eed80a96a41ae87b8dc11fcba7d5e77abebacd987ad668422a3f9b3017b6d78b62a6cb8e704b384b11a1445beacf3659d122428719658bcc947e219e4a39e609afa40650d1323193e12249e053e0bf0311b359ce0112690c217df028a6fee9c88677147a2cded1e4f00453d91156e3899692abf71f80db175e7ead735af23c37ce8daf6de30db2385421354fdd5587913b3d5ccdd76dad9606caafe6e77b7e9379190b2593b1fe58d2f30fadb549d325c72f3d569b49e57850bdf7083b07a6c34fd2622ca48244d3b1fcc0d688cfe94c1e1191c603aa8dee8fca3f5084e4414a52865e9b3f953d7fb6c22bcf3221cbb0cf3b7ada6ea6cb5dfa0a1f53ae09e1bee39e1391a4def09341acd6837dcf35809cfd1745b75ac034e04f461d830308c6e38d74a7c349aaaa3145953150ef870af5e7b1e6bc089987b4e6909af9b3009c3614e46d3ed58c73ceac2c4f74aa6f704dd7673e7de73cadb3091a448c9945cf9406a643f020a94de1ca3cb7e4494519254060f18e6e443b1b1d16832a3590aa3c935573672a883982983) else (if i < 52 then 0x3c5e4da4590e47fcdc7a5d753455922adbf060aad06b4fbe874abe89a6b826e8f85ba22686865da684862041c78965028de7344c14eb67608ea6be53f74c8ab9b203eeb9dbeecdf2fc94862ac85cd9871d4c26f4a4c8190a429564ae6cd5042905559ab9b2671f67ae6983cd35adc073ce954dfc4e4d679189352efd4124f4419f728e91b99ec630ba730c95ca3991d0c7798a2646e6fa40303a4d8c1469a921d2a2c0a9ed54aab9b29f777965bc8c8d26a331515340126572cd557e2c7ce93cad3645a0d9039e6caeb2daf3ef907395054e3d3209e8ca7e1e1b4d50e25e09122c13bbf7c7b0f7d29b4c1d1bcf4f50e04ebf371f4490822452199e8fcb94730c823d9ef29303f3786c34f581e8ca26d92df950eca172b4ca20204fe2cad022d37d8f60b92378afb05756d34a91b1c9fcd11a5e1536dc73229e4438d29d139455d684e7643aeecc1324e8b8c809cf5d026194711a26be3278b00c8604616862e1fac4ce0d5583606a7a60c8ec4497f7c230c0e82e174ecd91504950da44421f2729e71899eb0b0ca383c650e93881a6b41d57c28988b2f43191728e91b9bec0303a688ccca9084ea6615774284f0014c1d1444441fae047c97e64d41dc87306c74693c9d457ef28f4d69680391a4d05ed7c10e91fd40a2512faf046d1c4c85c1f0846a789a1c253392712fa8046c97e64ae37c7e8b21f0105262b20153e2d59ae else 0x23b8ec07e9e1339cd6f081123dc3a72983193c9378ae6ca7690fc51627a974e533be177c8d2b7e4f93e28a113736eb52e14a35cbbdf4d050a5f7b70af5534d635d0d51ad16cda87da1d4ec5664b41366fa733e52bd42a70cd7c2bdce5dda2ada5c59ea9789d66bcf3bfd26286d2221c1dbd1f3d1b66260189d8e6f3e089164f4fc68e99d320ce043537555d8f0683d2fa6fdf73619fa4db5d171ba52c29d61740a45910c41cde6899f6656684a7b64c89a8828a30f9f15688cc87532998e3bee175d2f329a4828493fb173362fabbd316434994cd5e961678c3233866610097d74ac9c6364ae2f308c0e1a438deee3d3974124f4e1b0a28991b9de0b8c2e11432d47f531ad9c13dd981fd6ef9a6e8e107112a938cfc7bdca39469a621df33c116eb4f9b4556e897d816180308cdb4163a8ae07ada2cee6c03c1e9bf381665ada2b35b6fc2a3eacdf35cc7b220c86cab7534b11117d34ab9c630494a5bec0303a688cc8a951653904e69f47c06053c5d3049a04df0edb954abbaf399adf65103e88883e505504c10828cf5c3dd561745f60a851e6e2b444441f992a9a18010598abf702a34bc450611e5d2e3e4d199d7ffb0c22a30f4295738c8482449972f50586d14163a85198a7938b65974b88207dc4a9643f228a529ce2c9d53f6374ce8fcc05a44673c9b5e6f0f0304f241736d302a73a49a45461e6cace3557f6c08643)))))) else (if i < 79 then (if i < 66 then (if i < 59 then (if i < 56 then (if i < 54 then 0x2b6228945c195ec3010bf73a0ff15694992903cc3945a0e99870869c42a3e994304938f5930c0a3d165d635156c2f0905650e4c783c662cf52efcf6d36e595a0c409cf2bc6a2e3b58ea4819235a1cc34e5121ff3568142d32911bf5a90e818128b4f168bcaf8db658a505699327418010aed79a958344c2476ee78c7cf50b530264dbf4193db3cb1d85553b78f5224d4408a8a5565132b015cd90e764b0e15b283dd92c964a752f368b7895511317ac364b737f286c9976e87c6459b47637b9ed30c43052dbb1726fdd6c2504f3388803ef8b04063f4cf37c2041361f8f86510017dc46149c4e88187c1bc5d30d42be76e8110098924b3e7830c0b3446773d26ac3705868166a867edc351a85a5c140530d8fc44401f5058bec0e845d13dc1e6e3d58793274442097d0c6181c6e8f1b5974eded0091a9b7a158fdd8a68791e36b62df61c256d12da2f7e9741f82002fa38c1f205464fea17a72502faf0c09288d1512a266fc4249e5f7c9c327c0611d0470416688ceef94cb724915f2cbb59426414a40f022cce8f8080ad921ec0af35773b256da624805fd40b9cea24944e4395ab92be4a2457f655d30c07e7234d66efdee6c9c0a1c6d2b8c55696d260a7c96866b328ef9989342323a75794ac0994585157931799f381a6e3841b29caa5dd1589dd03451dab9a3d075d5942d81ac9151da6415e4e475f9bd22c4bbaab72ba else (if i < 55 then 0x6775aca8ce6fc487435ed22e68a7af57dbd5af1fbf1f920fd265513f3aaba103a655d0f96d71f3ba4f9f4fbaf7785c74cfc7698f918fea7aacedf8412c308ceea2c7ea7992223e4842e713efa57b6995c8f90847a897e2457ae5389d6b3aaa89aa4261c9a694282b3d59f3c9a6888e1af524cd279b02baeff7e9c7636a4429f594cc279bbade2fc367c33f9eceb67cf924910fba8ce49d9827c69bd9f229a7cb64943683e55336561f2553531056524925ef409623ace4bd2f3b39794bdb2d39e6ec9cede4c89fcbd2266245ee149ed45f4d611da3465254408ada26140ca1661fd5250a5ae866dcc12435beeff655c61d1ce02c727130be59e44be9a3e2d500e37fc0face2d39e1ee1dec36b0726c34e57654054375a328a114a5afcab456b6fef88512024db596092af30e9810c1bedf9b964a1925c1a65a7b77d60dc169896189a4f7a21f2f274622242c136b1eec8fbc0da994193fd7b2ab9878bb23d9afc3675159f1d6d2a3349645f07162cd5b5a2327bda8e25e87e9cb097e4d9c64a24a791d1467d4351181ef4315ef3ad8fccaf834548d67944504be0b55acebf0f1b30915b18c89cc04a1ca739dcb32a1b635beb621d276a08a711d27ec845dcb2e708aefa837149592a2845551ddca56c6b1c9c8ec53ca384bb1d10ec6263bd82d19d97a0a3bb031daa5d864b764aa84000b4f51e029a9f9e4a2c8d8e8435d2f1e else 0x53b804e84276997df121912429238124bd67e479317d8921f1225d3812bc2c5de22e0a2483245624814425e9c1cf15bd60900a8a7c9514fcc4295a97c497f5973a12249239a2af8ac82d7cff7db274b9bb00113de2c34db9b4aeda211ff57d1ce24bee733684f17fd50c1139e28324f63e215ee08eca22150ba1ae4857a9bc8f70244aae2eb82f502423244e245d85aa0f727f3f2e0ed27b46d22e902f17248df8704f017e940fa92208c543faeb47145f18481af191e447d190ea80503244158e2865ee1240a2bf1f97ffeb3d236017fd177558e87bb27daea24be3abe6df2742f9f2fe54d48f8afddd58105741a8d2681fe1085220481e48fce7e316becd3e3d231e987d28e35158dcaec4c5f00afb518cf57dcdf44b3be239e84728f641c3621021f6a9969fc87dafb00fea23ec93c557193fc7e9bb6af875e1d7d7276157fd3ebf91d7c76971bb8f880f92e8fa507057d93ebd4a707d84235312fbb29f0f4a74c13f1c3b9e092aebe3f4a245627d52fc46faf4b7f075f5e91959d61851c7f988f8c0fca8309f5767f988f94179af927c8eddf03e94fa106863171823eb121f111fbe27d487329e237c447d3e7d303f08f7776ceb3be11ad34d9f8cbe2aef12fa1c5fc4a8eace31e64725774e5d9458be54be4e158fa8d44e62c323e963a8ef89f4417d217d501f489f6aec9ca6efc277aa5b725dc7d85deace508acae53c)) else (if i < 57 then 0x912a5df62350e245258c9efe5c57282d5f2e5afa9350b0e86f6b90d11f3d780c37fa08fa43f0188491cf9f8aa9cb453b7f643f22ca28bd58b853cfcbe8c384783b08b0fcc1ca1f9f91a66089f53275797c417f997f917f3df623c60be1cbf7eb3e235be2bd685d885fcc5fca9f6af826fe5cc94bf3fb86efe14f96927461bbbcbe68bf643ffd8d8b0cfe64e9e2757ae00f07e532ba0f7f3f6eedf2f8780d3f91037f18be7b3ff112accbef933925fcbae183f7e333d294a10be2cbee8bee4b5773f73b468ffd48d4a5edd2c01f8e29894fe614ebebcb31827669e08f343e9953a44ff51919e5eaa2df317aec47942e8a643fac41c87e02f9f4ae8944d04e858d7169f87afdf88c88e2df3f6e5c74eb27f6231eb47eaa2e95946051f683e19539c64f3b2e44aa9f34292841a77e448e1695fa818d48fda4eb1c87eaba06d0a79f089ddfe0f4e3a810f8c3f061faa9944e6ff82afdf88c3c65af3faad0250a72f473e3bd5e14a4e827c5fa3b1419fad9fcc89e07234ad48fc1185e3918a32a9ee30f3c3f449af688fab113cdf9a9ac103082f3331883a07015ce29ed39f60486e3c1184e7b6585e04e04e6a732faf2031879f971aa3a110dad9cae2df41bf5438fab7575678cd71892cf56c6e8f4dbe2e67fa3233f8f3f0515f921910e6174941e7f10f5230d7b3b7e68469282548ec86f7dfaf0c820d3733a08acf8818a1fe1c8 else (if i < 58 then 0x92144d0e1ce77bb1f0b70f192f7e699a55ea0406ff7c76f6f3f0a667090ccd72ea4902837c91c0888aead4be085d9eb0289f75fcac2c32ec101865756dc2027e96141906088c123b26428d891cd30346b79f7d77c0f29f1d3042ad881c9b0346b7f23f3860444ff321c3d88051e2146229e65170478d3eaa86bc8d0123bc092ac5c65b664779ff0c82c6b5d3bd6b1f04a080e10918688c9ea6f8c894b8933a0246c0e28be962e7cd31e28b30957414dfa936614f90a08307bcf3911bf7def94053de8f0fdaebd87138e7045080e10418688cbe58385dfc336a1f043c80a10398738c84a214a5bec0303a688cc8a9c5fc6b8c343a624adc251d810460400026fb11504449eae991f119a3233ed4b62794a32d377c1c26ac041ddc476edaa368cabb38660b9f2d4ce0fc0fccff38c7c85c5f60181d34864a97a61ef71f02da7f90fd47f623a22c054aa0f4e6185df623a08882a416e3648897d13919ff397c98102f0bfec313f01f22ad7b16d7a1e956679b48b33aba98605224fba78f5c582996b242318f5a3a34e54db0d3bd97c3056fc03b1fb9b09e40e79fc5a68b85a3297b62b1ef4e934120f20f20ff30308c4e67bc1c2e790410ffe0f08f738cc8f53465ed51ba3781bd3fd0fba3c63032d74f238ccec030543a53026f7fe0f6c739464041ea690ca33bc7c89c8ada7d941213f8fa03af3fb21f41ca53bcc478395e6f8e else 0x1b0b936d54b9c83b581a9ed02e0ee7f880efb4df91a6554b003a189e8339c7c8887021f60586212cb3e9a03154cd371c0c4d02bfc1e01b4cf623a32075913bd897f229bb34d079d9f6241b0c9e5e97c36921e2e936314573cf7b95149f6678c29b7073914dd5ae3a10d1fe797812880c06c860ce3102023af70586d14163644e8dc1bff3b28db71a09514ae02f18fc8239c7c852a6640ae146eec93db1a7310c61444d778e911cbd052392a3b660545f9f5ab0973a8f2601b260180b26fb1151a0444aa4f4e6185df623a220a92eb4943ba64b7917026c1b75f6144cf669cea663240563e53b0a46661bda5c6708054350b04ef426c0130c3bc1643f324a53b64479bd3946a674d98f38e58b4a18b504aba87cb948255840fadb1a64124c0f1ec38d3e4282113c0661e4112c4f5d2eda0826fb91519a9abb1f0ca37fc648c3c6e8090c230d1b43e5fc8812dac30f0205c116dbb234102cf6090423ec9d33817e60e007c6c0303a5d4cc01e18ea8139c73089e6817596e281c53e786084f5ad1d98e794ac1e02e9c0800ecc6744295452bc682f4447f8c28165e97aec47b2749f112a595eb447f8ae8125e854c3470decda5275ef1b3e686009113e6760fa1b172d03d3037fb8a44a7a1fc5c008fc61f88481a54ab5bc6ef87c81f98c28a50be1d30516e2a5a9b9fb1da3c77ea4813fdcc8f5bd02ebcb31d2c01fae4f1598ea33))) else (if i < 62 then (if i < 60 then 0x308c0e1544320c34469a084ec063183a86c97e6414a65c4997de1c2351baec479854c208625815e5cb450dc302d2dfa7a084617ad8181f05c3081ba3134501c3383f024aa778f423cd04f81d8e8c41b317b658a85b90685e18e2c90b23002f0cefc25c83d1d34c3d017461698627ecdd029da1f5ec4cc05b18d099b227902d0cd8c29c6364aea7318cee1c438527a49e1358160665613e234b9912e3657b49ba405db0aec77e244b86aefb8c48c9f7f274aae1bb155675a1b4f70ddfacb08862bd744f7fe3a256617ae00fa7f4812acc318fc01f868f5458a2a479d4f5bae1fb14e6339294e06578815efa3b468ffd889674a2a46106458e8eb726e3b353a431523870769ae6178f7ea4d9699a7dfa1316929f30a7e43251eee616d6ed1194884572a7187706f1ce8e9ffa0dda39dd32c8cc0e473a28ae238227ebaa0bf27860c208abc392a94b04b9b4841158c2e274397d59203d5109a3a104a084e14918f5074574442574ecd4f728cc47f13f126926302596d8aaf7a599485e4c471841229d2fd1237385494698b34264f309e7443311ca97d6b4bc734a697e9e1013af2f4418da4f4d9fdc79340997e4d26e392f67774296f0b457236fa2756a057615f1733ecd094ab781202ccd0b004674d9c267a339329af9074b1502dbcbe1be105417a239e88345365d8811d9b8b272ec3dd8e3b9074313de048172229a26b02522 else (if i < 61 then 0x239d6bdc58e3c26a868fec4c10cd01464c6dae019a46360d8a7170dbc7a745ac4736ae88a736dc44e9141e9ef0063a270894773e2562444e48c4221b3b4746c4444e204c44459e2641a239d22116d95898824a958b6c882da184b6c8c52e6102dfce41808518568831308c1e25b0755784c0083188106360189d4038010e62d820061a237399ebcb7694924211c5c5e144dfe2834003313010738e915092a2d4171846078da1b624402cbd849da698682eb63f8ccd2bbc8cc0fd30d80f738e91504619f50586d14163a8cb393c6126703e0ce6c3643f82942891922bb9122c3d4bdd25d13da5d371b9b36c9bc2676f7ad8124ef07a9a6cfa774672d7997a0b2f7486a7d7e570568c702587d96d62daab5194f0261c488d6cda550722daa77d9a49607518548739c7c85c5f60181d34861afb4487a599285d7c10e01c86cd61ce3132320c7061e6c87258927a1ac3e8ce31d4961e87454ef6350e734a3413401c86c361b21f19c52951e022c16189d29b6374d98f8892a4c6bebc614de5cb760903b6052cac460d5fdcb034d331da86c578ac7c6ac3529c6612695fd24cb6226c98556c95a598d730a237b68671a4ac6164ce6135ccb758b23781a861801ae61c23a184fae103e89c4e33d14a806818d99e00d030fc0c738e11519662a5a7318c44e9ce31c2a4aa07cd0caba07cd720986101e9ef0a845886e94118c607ca3082 else 0x343bb934431ce210f7bc6cac0b3d46bb9116cb86389d9d9b06e3cefac76e9bc55a0699f1b02c96ea97679212269864311e832c46013e8a8fc49db4c4588cc5512cb118cac061b1340442e61ea6c162e920dc7609c390627bf74cbe3f0860b4846cae2a07c2449a2ba1db449a2a219a09ac15bb545f1a2949d327c5ce8ac1c313d69d81dae920049bf64ee009b1cb7cb60f620993c58b0f42b096f2b3148931a76244b3eb5839ee485bc20a241520e1e10d155b3da1628ebb82a39dc5e6046547482ce74431ca207ad5468cc5148327cc682906966209bb54bed89296508a194eee15d9559dafea22d52c0906520c1e9e7e27db28461039035382c4125b0110a744f2620ec588dc3eb2764fa48ac4f091b9c244508ca0a808dade01db2154144172b2992082133922024d8321966a936678424cec164e96122da913b3c6ce1a218e9d2628d14c04fb487fe74431a156555755109927283c61265c926b206e292bbc84a73d11fd673515683574d500a982ce6979b7f0343fa5dbf825266db5bb829798b497f0508c34a7766a3fe548b3c4481009ef7caec408b01293368130508909b14b2ce15d1caefbf9ade097014f62c46c1bf806c215ac276049ec47f8e9a56d5c670f92d81206ce6e8ef064a1333cbd4721b144ddb14162093a26393c9bf5114bf4b81ccee80822e1947f1e22b2f17224478c40b8d91bb12c32230eee4c04)) else (if i < 64 then (if i < 63 then 0x8c90e19986bcb1283f174a73da7b5e766c7cb770c7693e34b670b65b20680263025b1eeb3616c8d7d2b6b1b744ed62d7c60853b531228df5499b4c58171f04988d5958674cd958c212cdd423412b816163cbb9b16063094ba113c20c5e63d83546ee55d155902f98adb1847d4ca6df8035c6c709fa9823a91a234122cd4471881a1362d38c26bc8bc3d11d814c63c034061a23a080fa5b1da38956028dc6c0688c816174a29680a131141a038dd1e10933013f637af0199376ed63194f7376cf20d37bc8195b16672cf6c119633337636802db0481664c884513de04c48c21cc1803c3e859025b025ac690658c81617402e104a68c41ca18688c1efb9e8c2ddb4431317ee0bf70b2370123632832c6c0303a290b5f7c50420c9a031f87c08e31e81893fdc828a330f5a6f0255cfb58c6d3ce5e8c89dcf0b5181b7d6497c93ea6d777b8de86c08831881893fd08946449f4d2bd0c1de1941c17073d773dd73df6e618099edaf8aacb7e640be1884795304a3076014f185deacb4505c6f28401631030962cdd25519fd07d0ad22f5614945f0c3808bf98e5575f8d08f962848d41591166d874a288bd18e7479402255d4e7339cde5729a13dc587861ddc5ac2e6c7561f86c12b02e86ea623e234a798a971c2fcc4bf57aec47b0e478dd67a429cd530d1f71b16ff8848bc52957623c3d11fb11e1a9748aabb78edfa6a5c93a76a0 else 0x804f09597636bc302364d92b1121cbf91e3479b06afe7c902fa7be38dcd311c96b48c9b74d5c4997da646970548bd7828ca884ce7b78025c7b26c842de55da2bec85b289c68fbe0e6487050b4fbf09125439569ad144f244376e6f452c53ef0971c27da69ef75eb069d97b34919c208a13aaccbda7ea0861262c9354f5933fb64c2dc494f769ce7667074fb787a11f23607e0ce5c7643f020a52ff8cd1393f12528130c4551f496e159ee4494e48dfa48f21fa588e53c79e8fa9bd6691c98648f9189aae4d10c4c784d82a378526bcdd76f0e63b8d6f02b8c7707b8c201899eba90ea3fb0243ad4c53b49a27b07a0caac79c630414c2545f60181d34865a61a6de4c1727a9f318cc09681e43e631d98f8c3297a29aa8b854967a738c2efba18630458102a2025368a74e69188df058b8ba08baddc977063ad3bd09e81d43de310686d181ce943801b963698627ec23dce5b0e73981b463403b26fb91a66889f0e23cc221b92aae8b4b1e7b730c3596ac2efb11a66c215c92c342d5a1a39c96939c8e0907f9f9342738da5a96e164efd37cd9b41c3e2db253d521115e67b00cc827cd3fcd260199638839e633821429b912e24579795e8ffde83e234971ca96042fcc535d5292bb5ad4f34ea48612157584aac7bd073a7b1fef3d64d33467677bee3d39cd65910e8e95dd9ce50193e1e1d198cfdf183aec7bb28d8dbd7c63e40b) else (if i < 65 then 0x294f84133926f654872113d856f70506e0871a589eeee49bfa0c5276599277375804fe92c12f991ac348529808277249eca71186e0196d750686a1b27c9a0973026bc9a0964cf62349b943a578b942d1a122bcfe1923523ae70785254eb1a22613454d89156a0e95c6fa1e8a911638d674f09166aa11e590b2b3d13099ecec6cf141675fdbaa9e41a6e396bf99ec98041954c296e337e89a08c424034c32e71899eb0b0ca383c650097098132049869164b21f0165d43f6374ce8f24a96f7efccd8e3f1f8ec98e69d87130680ec932dee5fc0ef01692115471437490cc2683649437018164084846108c248589702297c49eea30644ad6eabec050cb69268177647047e61c23a08cfa02c3e8a0315496ca91a59910f79cc03732782393fdc853b2844bbe647a844b72539c1597c5358ffd33861aa856e7fc08f1b23d552d878bec5e1af267cb9f3ae975cb13dc39af5b9ee00e4bc2ce72cbcb960f9b45f6e2e5cbc61007c2133cc10d878b5491c17e94d3dce1e37486e12dd719ff72619dc85846dabd1e3b057c98c8ac2e6c75e18049c661d827890cf2019f4d028cc8b088cc6744295ab225c94bf462bd0c5dcf9430af3be142d86de72c845bde2d6f1b24df273a64e922d965428a4366b9db34c69d11d6391bee366a79db33e36eb4debad166b279cb7b46b6e75997f4deceb7e765670af1999166630326939dc2bb28f0d9 else 0x017cdacaa8d1269b04aa955d9a4cb8989ae174524faf4a26678c2bc302b332668c493f9fe0a3cf58d9e19e017426c75786ccc5dca0b32f41e6426ee896ab4ce6b73d3bde32c8543d1c6eecdc53f253858f643e63aaca96293c219e522c344fe473c6f0045865f48cd90710a68abfe551c7c6653411a92c7e17ec5159c2cecd71f423cd96c77e5c4e438f112a0bf7b26f591c8eed88104fb0c6f49431ce58eef62d9e9d32a2576167390126c8e28b0f6ab44173b134656c5e0e66443746a68cc25311668029c397b20c5d4b5dcaa2349cdcaba2b386b3a2ec740aefdc08997e13d9aa9e10c95d16d7bd2262df9032812e63e70848d902433fcad2245ada51b68c655f8eb2658c26e473a872a05944349d66429ce04a2aca08b23825944273a4e910b14f44595398408bdf12e8325673df520d9f86b2049d8b30946567d37c39ddb68a2d06a12ccdd944efe1e00d0207ca60a08c816174120850060065a0313a05a7443001fc64b84f061aa3e7449f8c04e293013e19e747400965d4533b134c3438463fd28c263c217ec79b77329f01b3dfc27c4a52ff998f9554a48e51277bf034c313a0095151d0283713c92401379f5a074aad937b9b6634a16d75fe847f53d3eb4d96661adf2383c06d32d8266360181d4d02b0c9f09a0c34467a5101f54a1d556ca7194d97278934d90d82c67983ffa669267cd0bd096426036632826024)))) else (if i < 72 then (if i < 69 then (if i < 67 then 0x085082b6dd13217fb49a27d27cb5a2fd685c892a572bf22fc20c5dfcf0fc97a1d471905ffacb0862470418988a127cd98cc00a6266f1cb8471a2580fa1ac3027f2a9f5e6cb865cac4dfab4506a393a9b865df30a5ff73282a5ed65694e1352c99e105b2484c8a6ec8934a76da3b209a9758d226c425e465909968897a54990b4151521ee397152ef32abe58b6c2510ebafb14254977b7f6896ca4e65937055428972e82b42a7b886e2eb3234e55d5be326b65e3ccdbfcf3cd16584c40d75ab28b5b7ae7064a95f2bf45779351529eafa4f55fe29377a4a0e20ca293ca468b4f7f0e86c363b0897b9ed5c5d46d6f36e3b8bac0060a49f3fd43244a173ba5bf6cc6e59f6a124da4dc3caf555110d519b80da32ca5a2b6197713c171f94850acd085b26d8848d4f1b69e8f73bc66250e029370bb1c7aa9605d368d084f70da7b822d0b40c4ccb383fa8a63ca539346954a82465a953a220a51d34694d28777669e383466bcf20d37922b5c184509455882d6283f5a0b2096fd7ad721ebd5f06ac370a9b22670223cb20b28c816174602c28c29cc0c632682ce3fc08521a092a4a3dd5e4699c89c3c37a3e8d03951d3e3e68b23085656fd371c7cca0152c73cd739b66826aedc114509437817c65c057e60b8cae2680220179658857061aa3a7ed3784b8e704d295015d19e74790d0e49b3075a787e592b213fc796b94b1d29b00ca else (if i < 68 then 0x3027b2fe7a5a902a6d59eb4da659b3642d783abe5a9a51e75ab067a6d2cca561113869e6d85109fefd958e4a5b5ca5e56abd8134eb19643a4fdb07329a053b5cd1b80719a068f67db4491ae08a2e7f780ecd50ec3cb46986331e11ec536b9841b39e3ab5e0097bd5ce138daa90b0a8347e899f19a136b61229528bca7976ba544c33ae796684b2442d2a9d13c3f453c108b5a88c9d7d8a00e94f8b32a70057b0321367768330f66a61dceab418bc2cb72780cdece8bc56c2a4b56951f22e598b700b9ca9af8604614e009959aa382abd7fef28bd66a26066a9bd74c8d5c05ccaa9342aadb75d66cda4b4e0e93851c190efdfcc8a85547628ea488b0e85a0b132232c389415a445c2d8345b3c5a242c7862e168d17374320327b3049028930ca632ae0ae99219ddf6ca8154e1a4ba42559da90a5f759968ad3532cb368177be6590f989e031e9c9a2a8bc540a94a158517ceb6346c484a1d53d8126512da2724eb2e95692de988de4c68c4819a1933ba87320991380af8c1989e4a12e58f266824a170ac90f25c02ef511ece98a19cc89aca128511a062a4d57459da15ce7431f4ac784a7c42c4367dc67de113327b022d0242a3eac209060a5b2e9f2c45b1d16d5faa6445a1c1695c6d70c33ca410b566630cc08b7c01958a58a09a943b4dd11ca0a73225e58ead7eb8da421aadc9cf33af2a174dc65817c8459ebcd6122416d else 0x642e733deb5c144efde39ae7e48cf03539a3a888acae4da4151d25cef77af55415aff21efd867e3ece3ae5cd3308e038636999de133291c6e9647d106871061667aa0ea3d3c53c834089339038230846e6649a8cd3d3f4daa394b74b09583843853382604494269906e3f49b872113f8572708464484035165948eb391f6a2ae11e82fb47bd9e3c18db5e3c67338d42c2a8e4156df8c71632edc545ae2d630f8668d0f3221ef3e1ba8370b1953b9a62a7a55e5b7554975bd9137a3bc187aaf32e07d23dc7b8e61dbcde44d8023c50cb36ec63c3115b8aadac1aa7cbadea09bb1f4dcac6790e9f5653827a6d1740d336e665371b3c60799207f196a2c5dc87c9b915ac182fd0dd78905dc669161c2978ab0aa62daaa40bade649bb114dbecb24bf50c329dc76ab39430b15551155d6fa7cd1810260d5856011c329d06a134188a2c45a9aaa8842e609bcd88cc669960d295caa82afeabb06c05a06b4db2994891cd62958a37d332c8b43a9862b320100ab5a1685354a316dff136d80c6420b059da3e93792cba3d497ccd6e106e3f2961e12b610f5b34ce89b79c54480a5b74f1a473c9de0167116be6e4ca65de5e52c100b60879e7fa440601b1666f27a9b736d5b0af66d226c04e2e45d0b5095835a3c4614e20aad9b54cd22a52695baa34db551ab9d6db5233b46242af2f03da37dea2540ce523fa1b936a984f3369136082)) else (if i < 70 then 0xea9f526d62ce53faad325ce26be9310299cf80f90c34467f5360e83981c867faa72ded1d7c1ae66c8e7f86f88caacbcee808186088342fa753a3d1e7f7eca7be672c3bee11aae5697896d1c8e5d0bdc3962abb96c0da33a83d038dd147dfd9334a1ca4343525ad75e161d96341cbe1df39d94320eb19b09ea9318c8412eab0220c0c43359ccb9400d3332c3d738e91905a82aa238980c6509df3c4a786cdca615acd86d7f30c3ccfd22480f30c37cf7a9bd3240198677879e61ca3f32d65b3a7a59467c9f1ca2650f20c24cf643f220ad2e5813ceb96c3a767da78067336571b04fdcce219cbfaca858f8b78963e2f6ac4737846149b9ee02d104a9e92245e09676be78c80d03161ec49ff8f9f629e1576d4de05d38b9aa0e44fd25e77fba4ebd16f984150ad9df2367c102877067267bec0e8271d1d1d574d1347a3de6e38f2e9459d9e54c41d5b4772d26cd38fff6b89a311943c4181bbe5f49b25626730c3f041f5a41cd7d3dfcf28b71b8e147b511314b87b4fbf63ec459d632f6a965c9d1d479cbda85b9a7aa9ce083aded16c55c8799c2df4f117fcd97024db8bfab113118c3d752087bfa3d91290c31f71ef637406ff169d5119c46b7084e8aca3d9ba8f535da9a857e67f5cde7a3413544de0ce19ec9c81c6c85c57ad2f97f9f8e0a3c5c6b8e330de7a42f0aee3741208730630670c0ca353e2e72090e50c58ce9c63 else (if i < 71 then 0x02ecd0b00e8d8161744e4ca01c1ac8a139c7c85c876ddb60ea5306016d68c88626fb91a438c54a40eea066643fc2a4ca9e2f918b98a1451490f5810f973c051943d3c3c6f8108676f88819d8189d28f285c6f911392f748c9c0e964aca564c8a5999d59cfb249671877b8516232feaca0fdc47a4a45e2a34fe596146b6a48c489e2834c00b85c6ff99007c0e7460ceae5c292fd46302e6ec5a174e7ccfda60a28fc652cdca51161d42a3f0e7ccbe4268fc048f1f20342258fea3e756fb9cb6fad76646e001ef0e1abf9ea0e796f81cfe49116210ac6cdad5ec9c8eba9e93c6746c369c9ff5a175e16aeeeee9886046849e5bc873de92ae2d88a46560f1a755c64f4ed040af09dacf00c98931f2c2dddc2970c6abd33acc2382469040db7d682ce46d96a1e756eb1cebe92cda67951063e38d7d46038dbfec9088d0ddd0396725383131b4cddac5f3732728f2340542a823553e768244b0c747cf09b54df1b1a78960f70f9e3f1d40833c03680409365352022defdee41836d3f39408231ea2fb675f2db85b0b7f84a1cbbcdfe6837f164ff6f2e79aa1faa756b59e3946fa79c0037f46ab77f00b77ced154bef529d603eb67e46b43fa99353447f1413fe3dfca51fe4140f919929f31308cce654c60f819849f81c6e8ac1d063307f07a9f51af66ce5b3581da67ac0fcc3e636018fd73d57c2b8cf5594babcfa2ea954d9038da else 0x8d696052d29c5043b049a12830059f724c9292a41926de325f9919d222409aade3124835d2f5750df2c53e1e69e5658d2f4a66cfbae6b90cc84863f2ae677ce1e574712e334bd7f6fc8834979b0942449a3559a7584443bf33d22bdfc9ded29a5a8a75c8fc9b92de9a398108698090061a632b9cb94e814cbd9a61208d9c7638525f01200d2dae4e7166707e60478466046d2b4b0fa370841868d61f2eebdddbc3eab2de289cf001f36854ed5fd6a3390bef6880cf99d193f6b4a371da5f09823a5a835d928ec64fc0399ae1832983407234783e2d6b3302c3d19e96e199ed5c1902bbd1dc01791ae1851b0e7aa74c71868f1a5eae5654ccaa264884e9383365446c86eb42d06da2ce5b96e20ccf9f2624ee9c23276e3b27b30b4ce111426d73305351c2334d993051c8238c4640301a02a339c78828a2883afc1ad0186a83e1f9390d6c2eda72b82d043cddbee95456c8f49b303cb5864e4e785f9ccb24bc4770124753b5782f36d36d1a4efb1781a868808a26fb11a530a5294f81d2b1d4c87e649425d525659517e7cc0714ad1c73efe1a364a6b39a67138d2a427dfd5428cdcb12547b820fd62ddcd2a4c3bf79866a9a11e765093e58b77034473afc9b0046344eaca719b15ef664441e4434dc7b88468da0be36440cd1a4bd60b73d3a14154a79647e820f5693a3c3bf6d86fb22eb8209e043d393a99ae083ddc4e8f06f))) else (if i < 75 then (if i < 73 then 0xaabee26f1a99e09b1623922186ccaf66e400ddb4ca7d45a66af50fcb8f5810ab82f06fe58c1c389b96071217c67a21d4930c804d8b0ac9094339a172bd62f6f0b2a6a58d9084be2855c64f53d37e06c1acb496d7348d9ff5c492a611c6d64446d3cac488a631eb5819d0b45064cd9c08c9d54e565f9458ce347682595989e2bcd839b386ddfd23e8fef1338866172836332b713f9c11c52050687124ed5245cf43d298a6ef46e1ce2ca6ed3e0354d7a399f7454c2b77a3708244e255bf352b86fdf4194c23963d3f62500c415eee68ce567e605fdae5e94b2b7cea0d676f15617156cc4bb382b00c2f5e9ab0f0869f95c3190febd2ca226937c4d0a55135e0954b1b191656aad82ab1295c1adfdc82b2339329e1c4cae1b2e4916be6ee93ec0ccbc84eb26969fc7c19b4343c4bb380ecb48190b64a9286bd25d26e432c59dadae4a3debab1f3167771d1b03498336dc5d809164138abd562e7ad81408c526ac3c3290318adb462b3d2ce2259693087e7f7d6871d9058a5c1f3a9a561a74dff95cbcc76930d42a55912762cb5b3e29fb137cdfda5955deccb94d696d8189ef92ca595d50a1b6093d2aa8615b39f2251392628755782cc06f82859f8335339c12a7944ee8eb342de9e3402f0d6eb24ee86cef9b913808fbc0e6f2e9ce0553801f8baeb0c164ee69b7727c5b5108222779c014200de739db6d7074f66d713b65725 else (if i < 74 then 0xe61c2323c9bb402549180d9e8e6115680cb59a8b19300778e62e0fa6f0446937b870b7113c37174ef5ee7c781050a586546a343132ca28a30e5395448cf86fa96b5e5e736a7f8b4af8c92070490d96d4643f9214a52ce5a94352c5f91151945487b4e6c1de2aaf79eeefc07b9029739a3a6a329e7287dba396c32e6ae05123c9401db5c05dce1f55dc5062296070d4184f691382afb7a1e3cae19c92c6808c9a48b60d31316a54fdabf93f4414fab43dbf34f529834a6d1c6a43608a1aa4a8517fc834a5ca4818f09d6e219ddbef4b67e1d5341b6046d4185f8dff21e2a2206a69ea29c8a6f7f15023e0d174bc2ab2a146d07302e0303f7d824d169eddf5358da791722d410727d84c54698afca70f6acc1e528e13a6cfad21c1e6c1e8821a2526d8cc667a4e80047807102a9538a7d36d5b4d9a3d5ef2c3ed4e4575e794f857d63fedf6f8a7a1b5dde18f62d6cc89d69280e7e76e6177d2647e7dcaa0761a826ec74ecb7102e1d3003ecd394640223ddde9c578399da61ed5d3b2254d6633e86971e272b82904913ccd4de74ee5c413dda2e837412737063c8d003c983b004ea972d1ee34baed3801db69a89de61c23a00eda14680c15eb9c8609a84e43ea34e71809898471a7e334051a43a52451990f741a09744e03e734d98f8c82d49da838bb3998b339e6f0c4025168eae3296cc61d91efa2aefc80e1342af7c8a18e0c else 0xfcb76a6e5d151cae2ce5478890cef2181a2d3d35e60d8f9cbea1944a0224af3c698831aa1a1893e646da72522af53d4bac39f5ca7c40b8b22d71afc4bc70ee87ac62d931cfad28cf9a971e163116aca25ebd3df8320a1f04dfaaf1ad9a2f303a85e8c532c1b76a7cab26114358abaaaf79e00111aacf8b7a259ce05b35be55038dd1d54055b5574302fafe20f36d32f45b5962a72b826fd5f8560d3486e49347092b215df8bda34a4f84045378ea4f06dfaa91b9fa6fd5681605aa562c6dbe5573f3c7e310f1a9f85386cf08f856962819ae7c06c1b76a7cab061aa30f73c7436699e05b35be55e3fc880898fe4b5277fb0d4c9576a37ff1c64326c3532f3365fe286c4241a982aa728703ab96922e6a7455a3a809c5a402a6552dd45a6487fdc207aca5aa6a89e4a26a52cccc4fa2a884ba324e00479d283e9e93268ad08930512e5da2d8d5ec7840d5382d79cf154f96d226e8386aaa59a678b2fc4f7d7aa946f95caaf1f358aa85adabcc2ca51a093a0f926acacf0e05cfff3d1ad59e9711fd38aa9120415854b30ef1203b43a9e6cf8ee20a58c4caa53cf9e1519da5b453c8475a0a0b4560a01a3c9d9776ac1ae27b979c5074bcdc8dc229a22c963b9a014fcd0ac3b3e0aab36a3e28d70f327ffa135c2941e661c9d74d6da5d27663c243e697d9a76a6ab6474d2d195de58c749595707e5e3335aaa5ab2c3301646a38a6)) else (if i < 77 then (if i < 76 then 0x4bdad0542bbf55a3ccd4dc51a58f4a61286586f24351dbaa4c60b9c3bf558ba01635c132f14caf61d7ba12d41a1ffe5bb5d57fab963fad3431ccad210152999eb7c7f796d6b02be1b9d34ad3c56fd588eec7a3fa09ac6196107e37aab7ade6ad46f57a342a76d07fab46b93e6224bcfb49aaa132dee349871829ee98bd9c60990896766f43cd5b87eaf53854ec6a0d2676c49a17fb3aaab625d69c2aed3ebf55fbfcb76a39d24a3f3b5d3dfeb76ac49a2f7bba99529ad71b50314b0423695af24f05befe14099032f420154b6d0bbab68da6ad3ed579f4297699a9dd47613294198a7a55f9b76a99d8a2ce5096d7c747881a69a91942107fab46d58e1f1f2275a788600f0c55a70c9fe1ac5381d98a276910cb67247fab66bde7e1678b3d4f14990669c99f107fabc62c554132ff5b35bd9a0449b327c0dfaa51f5a70808c58ba2c655715cb9c3bf55cbec1675005f327442e46fd50832a277c05c53c4dfaa0d0327745ed8d18af85b35beb5bfab3495fcad1ad5daaeaa2695cfaaf85b35eaa94f2799e1194c193e23ab47f3cfd651c384724c512b2be06fd5ae5f42abf39de598a09e2081a65e992ffc6fd508122e753268ea1d2ffc6fd544924b91a0320efddfaa89dcf1cc7fab465006abb74d62facc5234aca7fc528fff56ed024b1181c7af4a070b6432ff5b35ea9361a520ffad9aab4264d76be8bc2543c2cf3ebf55fb else 0xee997e917b96b0c80d9fe31e6a7a550e826fd55a62c0fcf0810e42700f996dbe5583df1e9813bd83e9ed21f8560d777b60b747f6234b89a2ca45717be4e2b76a01e99f82daf63c05bf55d3c3c6f84411da1ea2f8ad1ae7479a39c31cdcba0f6a02dcd6b587e05b3568ed41d61e9f91a7082fc8530ddfd41ec3ff562da25889f0f47151d39eb8f8ad9a1e4a7b1c171abea33d86ffad9acf8852aca49d3ea8f36d71e14ef98b674672a3751fd4d4c6dfaa95af993dd44fa9bf2673d94366361d04dfaae1640f4cf60847ae2479e15ec62e62a7aae4b147e5b76a518af3b27419bb889dbef059ec29fc6fd522bd049d1e117b5c53bcce751d5562d8a3f25b35e18852a497ac0bd6a5cf22823db7f009ece919295e1af14152bf9e782fddeb2ae5eb118e84a2bf1fbd6744f9560d2e7eaba6774e24d2bc304fd5fc8852e5b76ac21151fce7e316feb76a3d233e4dc487efbf55f33d6c3d0ee9f3ad1aa8f518c46fd544eefb6fd57c0f5a4f57c9598fca6fd58423c4cbf0b2111edfaac1588ff57faba63efe5bb56cc317ac07f23cfdea41c7be5e3d86debf5d3dcb74f5a091e1eae1e9564ff6b25a3d8547ab27dbf164f5a00b1fac9ec2ff562d6df35b359b58f53c5bd593fd2c554fd65812fbaba92e14fea3b809e5cb50d10d3be299454d06b5b182e004037e6f75aaccff568d6aff83fd92b73755e67fab46914105be36dad786) else (if i < 78 then 0xbe55c32a1fa8f291fd08529454a2a8940f51fc562d217deb03e6c99dd63221fe0ee746a8a63904dfaaa1920f28f9f88c5009f1623cd5f039f231fc6fd5028a157da8e86186132b6f74f878e12e772eea858bddf961c74857a433d0bdd879b17372fbfc562d243b3e59c7796819f2c370918186fcb76ad968c6937e00dc30e987dd007703c4298a7586e704dfaa418b4f9c1f71e83ea8092a3ed4f1a8dbc7e228fe56ad98131f67bdcf0766dd50e2f3f86fd5427ef86fd5ba82f9560d437caae5556357d53edd0735fde65b35e8f049fe568df570f810b0e113f25b350267e2580c9faaf2297fabd6920b1f2279f1b76a04dfaa514ab7fcad1ab94c02227c5e7eab3678207c96eeb456dfab221ff1b76ac134f850d36d02ccfa0173826fd598e3d8039fd47e4ada0c02db21d1011f826fd59811f021104673be55c3ff9e63fe7b3c2713dec5e1daaed8fd1e826fd540bf27a55f61b4fe2909be55938bd6f744ebf4697ddd2d9def59c2971f9eeb3e0c2797e93ddfaa817bcff1b76acbb4f7509309eb3de1c2e570ca0b89a2f71078dee31c39ef79d3ef9c40b8f95b35c23942de43044773be55c3f09e4a8b5c14bc271afb7ef790096f82403981db3d918d9de3b76a222710467302af7be0ba47958bdfaa2d6132a18d9cc3748ff72bdd43e09be05b3580ee59b619fb3af710c54144117cab86cb3db0dc23ed61947b441e1149 else 0x9e8bb6fb2428dd8639c0c659c1511bdc04f5c1649339d004e8e223a30fb9233c2c58711f826fd560c6f3b97e870f3dfdb76ae49e914defdfe19c08c1b76a98ed03d93eb21fc659c1513e53080a9338285489a2d33e44f15bb54409147d90d2241c65c30d078ecf8e0bcbec03f830fb28b748967dcad924f8560d907df0d8c76724295ad24575725e85b0e733ec93e08f53e4b76ae89d0212ef935f1f9fdfaab929809d1b9e35dcf1430d775c64a0bfc67ce5b76ae4eccb631bcf151d34a3680638e987dd0027fd100e34035c67784ef0ad5aec8e3882bf552341d5274ed7f25b35167fab56eca9cfe283a88067fcad1a91dbf821f5218cbf552b13dc7cab86a03e15958aeb82bf550bf9ad5a997e137cab869b3ec659c1c9fa0173cae95a7eabc6b76adf4b5b4ff0f052faf0ad5a6a97991cae8a32913e1408c926dfaa2d7fab16fbdfaa21dbe883264071d18704d19c6fd510d1074d78176be843f0ad1a14fac4feb76a593451bcf820f8560d017d00d0073486daf25bb5c8c9feb76a8e89dcc1eef9107cab067a3eb1ffad5a5624cf670937852fe34bcef9dfaaa50dff5bb5f74eeecfe8ecc7f4aa1c04dfaaf1f0810e629b0f0fff5b35be55c3359faa8ae7c5dfaa11bd211f04dfaa3d7e90e05b3528f321c1b76a40dd61173e7c9489f604dfaac1970f7af938c750f320197f0449850ab2e50315fc564d1f781e5013c109))))) else (if i < 92 then (if i < 85 then (if i < 82 then (if i < 80 then 0x54b6f9560dfc7e82bd3fcafbf1e1981b2a9a403e267a3f9e137cab06783f846ba2ebd2fa91e07a97a5b0f108fcce53de39e5b76a0eb7793ec12dea57361cf2831aa76d3fd41c41fdb76a646a6af165db46d47e844dfb017cd27e5c3fb2df26c1b76a7cabe6a0b8e0f1da7d4e684e9fcb6c661af6f3bcce6fd56622603f8791b3b87b86f362e2afd617ddc743e3fdb6c840bbc5fa11f9ad9ae364ae7ea89f62df9e3d553f3da5fa415335dfaa81d44ff0b76ac144fd38ab2393e8f4132f2c0e673d02977e649fa51ff5b76a2cfe568d20ca13b2cfd14f27b8f9560d897eaae219be433f51d2ef62827e88e426923ba98662864340cfcf3296fd6fd5929b90cf02b160737e08c4f921046af8dfaaa1cd8fe5bb4db3c9edba9cfe5b357236dd86981fcba6217a0f7fabb6f25bb58bcb0fc1b76ac8f2430427f8560d547e529b84f8fdadda9b939f08a56262f2e339c1b76a40f283233f9c1f99a2a613dc3db57e24f8f3b40fcb933bc171caf1633534d4e46c61347eb2959b04dfaac1c58f6ba2100a153f2dbf55b3dcfd92a76eb412899fb4bb67660af1f33c2db71cb269721beedc19c86757b2f0b3f25bb588ce21ff8cbbb3d197534f4d06f8f36826fd00b85734031ccda41f00379cb1d3199e13c3f2fb90580e63f57da8674226e2fb1047b0f73ed434946fd508be555bfe560d2dcc934940bc0ff1b76af189ff568d5a38a7 else (if i < 81 then 0x4480d1f90a9721d001ecb223152dc3c37fab767818c0a0cdcc0218f3b76a37084800bb56dfa546de1e80d17167fa083e3e0aff5bb5c277008c48fb2269f8246db32926008cb012547122d83ba1c80bff5b35826fd5d2d2092126f856cd426c1893fb1fcff9560deb7f2ac2570d918a9b5480cce5d7ac95ffe1e75b3584ff19fe568d204b096b9110cd048960d57f2a4222fcad1a41fefe56ad4a21c4e135ffa94c08173b27f856ad0a2120bf555bec9ce97c02137cab86964192bf5523cc04dfaa5173c2dfaa69bedb3fd4748ad93f1703e19a0219fdb76a44154c6835cdfcb76a04d54a48a0f44f4ce254a8842ecffcad1a4159096cfe61a37f043801cb3fcf7db93f6a3a9e9e54e17fab46f0ad5a9af953fe568d9a10c774f8c773826fd52eeb7e7386889ae016f6b32c98e16fd54820efcfc86fd532ffad1aecfea884f576867ead945f3546ae0386fdad9a2b601eafa4f667e5b76a6476d20fbb01eeea4e675cfe5b35c35fddd6199e137cab461cc1aefe584ac4891d31aa3fd464b2aa7c2a83a89d1ba6e5b76ace03b578487f08be553356f46719a30979826fd512361ecd603a7ff8560d387f82ddfc49d8f7b76a094bbfdff1fe56edede54fe8ceede7feb8f0cbcef9568d4033054e78fedc393b429b248f3f3708be5583c61fcf9f1be5d10438c1b76a88f8131135a290106250bb14e5c95ed15ee9b8bb7f7cabf695 else 0x853ca2604430b493bca060bcbbf3ad1acb6fd5a861629d6fd5883245ff5b35826fd59a82dfaa5162826fd5dea62eee29360bc56fd5e879fea21156a06a4de960be0ce9a2afff568d8c66cf12feb76a0430823dde4530668d5104731b12c19445047b9b9ee7100c0dc10e8f2158fb7fab8666d66fc47fabe686dd65f86fd55c16c76e47096af88b4cf07f3af9d0fc6fd5cab4baf8bf55e3bc190f1e18c1b76a9affad5a73f0304fe9c008be55238ac1e6a733bf552b7dc0fcf5dfaa61be6f60d9ca9559d5d5daa1d1cb6d78f9f5bf552360e2b76aecdef3ad1ac1b76aaaff568d6b2526ffad1a9a3dda94633c010323fc6fd5f8568df0fe6fd5ca24daff5bb5f6ff568d9a623cd36db7f8ad1ac1b76aedffad5afb7fab06ffdfaad17b826fd5800a0ca7c0643f82e2b76a11a945e1307ffdb76ad96546b3ee7099c0d296c276265ffe5719dfaa05868492a1461408de840fc351def0f267fa6ddc1b0ef2b4123e0c277c187e0f75bc4cf9410d2bcab7bf55a31904f9d9716ac381bf556b7fab463380e37399da70c207b5e1ee083fe35294ff9c3f94e365c807e0bf552b531f5a86bce165c853bbc3f0f7b76a840fc34186e39f81034df0ad1a8680c586893613ec26142976acf500237680516947a513aab3e13bdedfaabdd100e35b35ab9b21331860ccdfaa41feb76a04dfaaa50d3794d445a008be554309b00b8349db6dde)) else (if i < 83 then 0x0d77c202ff72c090e2263c294e18e084d165a04d585adea5999bf2c17895f153993052bef098d3d894343357e6258c40531fefb8233bf70fdf5725ec67106c561625cc33e3657d1944db19532c49183de75b35c37faba6f88884916fd51024ecade9444225c47c84d1188f30ec086ba37d71f15bb5cdff568dfac8076884bdb53e98a3a449d07c3c65b84ac2b76a50116659cf58e218f6488c556b24c046845dc67fe2f03a84c59aa0f9f35b354b4e8b24bf55733c9e6096cd64fcb76ae8980996cb641269f2e67fab463d05a6e5ce0801fe60d6d5eab9d369eabb19df973b66e56fd5123f32cbcc1cf2b107231a4c3dce83a5cbfc120f293cd8d0f9e8edac68e8dd99b71d0cf2b483b1941decf441f0ad1aaa83b98d1e1a1fa965c5bbf5d91f7cab76b9ea9b213414c7c1e8daa926e2e65b350407a3dfc47c83e9a939ade4704d7cab06dc6069729986127cab06d86054935ce41a8c049ddcf85b3563a8c1089806530b58c9c56fd5e8b64fa1c1b24787e05b357406036730d018ea315b92f93083d1f384f121f8560d92c1668a0cf6da99b989ba37ff5bb53479f0e36eeae3dde108836523854d991a8319f80b168cf449fe5b357ee440fe56ed13b00b46829e232e18ffc4558056d7ba33f3b76a5db9097a0eb2606d898f5faf327e7eabe6848e2041890934be3b9641e839a48259d6b3ecce5863cbfc59be552386b51d67 else (if i < 84 then 0xa5c3261fb6373a0c4dbdd5c091d81436dfaa25891268b03f1b4ea4ef18d714f6a165820416874dfe5b3534f5d43b13d61476371ced78d998df30e36fd5be1fdf3082c4f2866dfeb76afcaa255f3743bc4d4389bd0dab9a92a9a6aa19e1886c0adb393ea30d273036ac9a522def18d830625fc3c8b76a04450efedfaa11d42c56429953fe56adece668f6807b0ea661fb6f6918e937e0c7e3190d73cc137c44c308be55830a0a1aa6cf28219200f10cf3696718d9cdd1544d8066d81b13093a39a13200bf55b38adfaad904bf55c3037eab46b709be5503c930127cab06906101a57e4ee8e754fe5b3534f5294c613b4ab2f6863b5f1ca51f8607c3630e5db6487606da71a264dc74308c222404088625071d77c94b188a6fd5d02f8cd2231419331cc0f285d1ea9741d00bab8e47f9a0b455c6cf6fd534af5d1855c538aff284b5bcbbe9b83b1ec1b76af49c6fd5e02dac025e592d8b00d31676373fdfaaa15a58e8f530aa81ba099e58b0b2c9dfaa51e4394711481666916015e7b4672c2c3b140ef3e16fd5aa4286ec999de05b35e80a6bfdd0196e7b9e7ded7c353530cf2eb89eb909e2b42a2c0658d4908fad6af0034dbe5583a8b09b1418127cab864e611413093a39014b616af12b89f8ad9a44fc560dfebf55a3db04dfaaa151188d6e9fdfaaf994288ce05b35180a8339739389ad13f4ddd453e6c41d99486147f956 else 0x81e9346c24284aecd0870fe7c314e372da1f5b4ce3986ebd0f25f64aeca70c9fdfaaf9b44a8c402ab1d2bb7e6fd68f982931fa444a8c6e0145207b7ec19c1f9d77d6db3de547b0f9d8f12b76498c9eebd5845f5af00316496cf22e1834bf6abe55238c2512a3cf6fd50c4d2cbc387f636f628c72aac69de5f35bb578a5b2443201264c8626aa8ef2b76a51c3f3f69ca2137d84cb6fd5a8ecc66137f1699c6ff85b359cdfaa91abe11455778a9d508a8d3b9c18b1eca6b023ffad1af0b76a8e9d8f3cb5e365e5d819d4346338b5e39f011f1431e1f8bc52c7497eab462133cad4e5d1d5e6b35a181131c91b224610d831490e5afdd8a61d6268205b2a83a0401b6236c4484d10932146ea96c89b400b3161954d7210532146e77142ac7a6c8a951023468851a984526c8603d807315aad87bc0d62ee0adfaab50536042c88dd34c9089364467acb62bfbb024dd67d7eabc6b76a826f8118a196de23b9e98098f2b76a2a3bdfaa91287d868404b14142659e205174a334c7d0f16066d15efc30826fd5e03e2c1ed91c51fe562df3a90fa3e744b0364202e3c31cc8e5b76a2ea98957d5c8889a1633fcad1a995d4f7511ea8971879b1e16e314f6e439316e8bde701a568e980d433c1e7bb9b1c31db3e18a87d2547f18e6bd92e602d4c3853e6cc3cb6df8ce085b832690bd0ea3eab50e93897518ad2690a10e33fcb76a86673a0c))) else (if i < 88 then (if i < 86 then 0x1617bf55d31bbe8d2dc3d75bccf0bf55f31919654aa4a487a289ada1a8b6d8e6471af61eb6602fb618cd485290a21161dc39e2a7113f25d36dfa5bb534d16204dfaae1b318f6b554ea2ca6f25bb5887275b13a7de1bb2c56f8dfaae9558ad75269b298ca6fd584234b61ba342fcc4bd2a50bdfb956e14b2cd633427419bab44ae15a2a0d16138e782f5fe225db8b267bd1f2b1a2bc62686309c2ab2b8626e0932bf633e20d25886ec6673eb562e8cc8756ecf4dfaaa16b2a2b067a64c5d2c27eb5b22f117f684fb95ad9c61e9ead96efd56a2507c2da1d8f0e617a78ae5aa8f5ecf7b1a662c752b5dc289a466bc9d4e3d3513174f45e51b17832cb5f1d3265296628fb47313ecaef28e30547e451682aefa80c42ed325430c30e17532cf4286cd887e365b77feaa51483fd6fd5ca865353cc4f3956122906fbdfaabd8c5f6eb6032b4f9abafcf47fab56fedcfe56cd703475f8a84c86926728e3c61dcea1585452d87cab46f453594d08c5d66cc81a6153fcad1a5b7eabd64cf4c526158ddf5167a824a5b089ed132385422872c6dd134b590a9b6a2468c39b8110ea8b34c342652e851d4dadddff564d24b446242954be52d88f0daf9cd8e92327b6c64cc8b76ac7ce98346442aba905426535d410ca6513c3a63ec9ee441b27dda303bb4753a3d1d49f0d27d2a098e100764c8cf13a6afe514a4c9c194a05e58089052b85dd else (if i < 87 then 0x73646d2cb5847df1b76a04dfaae1d91856b8dc86fc562d8af629d958349e76531d7c08be5543b031747039a4d9f33596e43e5eb8bb20cf1f5eae31a470609b6f6a21d51a5bec9a9cdae8d7e10ef7f1b76a30abb46acc81567eab86863c02ae6cb43614005ce1fe3ef5408d919976df0338da7b750b70803befdc81be26f8dfaa794e102283486e788bc608241a5b0ed8ff568de006a131e288eff9ad1a0de55bb5603204dfaa2d7fabe65a829b409d31e26fd5a8bfd26de520607ef840071194e05b35981983f0d6fa7fab06f3af7b7eab064f4dc883445cc6640e2d639eb3fc562df6bf558b1fbc2a638477e77bdd429431ca9be05b35301963f9ad1a3af6bf5523ac04dfaa81c81840b78822216344f15b357de6427eab86fe560ddee7b76aa90dfe560d4dbba9bd6b04dfaa41c6181cb77a7eabe675b1eb90e1f5e8fcf6a9b5dfaa1d23dc3afdb76af02abf552bfc6fd5dcfeb6e0655fdf96b1b2ffad9adfa9ff562d9bd15a4223f8562dd50bd2150705ffad1a0907632a63e5b76a74edd433db22a8e391a08847be554380310a78c7dfaabdbf5523bc9163a4ab2d826e867db1c027b5f594f2467c38e2117cab86f66248da1a191477b63b8a36bc38442f688bfc941023070133d03083021d0e826fd5505d0c315b68451787e84117937ccfc5c884b4fdad5a9b7231826fd5705c0c235b86afb898e17fab16903e2e0a2e else 0xa12ee6a8fc58d0fdfdc68fa593f974a5fe5bb56cf6e170cd8b6d1352f63163d8c75c4b70f3ad1aa68f05933ee6a88e3a9b862ec730942e281f8349179aa85d1c4e79c140ba08d72637513ba872587eab4640f798eccb3d16d54798f9560db4c700d165f8648f65272cfd2ed67a8c209213403d668ca08b0161168cf41801d163f0e732fc6fd582f1739dde3e577c3cdd7e87db7f91ef229aa3ca639478f0491e23d21a7ef0d6b908ed6bf118c1b76a403c06722ed967782c9ad69207ce2592e0b1788108f018999ea9a52c826fd590778c95f6cbef73d1e4f2e88e3def93dcb190e28e85d4cce539c45178c0ff560d7e25632e6a34b04d8e64c15cf120cfcef0933c5eae90e138f5b88e91a9770bf0dd7fabe6b95b802b7fabe6394dfc560de009eadcc5e18eae98d23192928e11f10437c3fd45304741c7ec263325601fcf31614a9881730c945c3dd91c238ef8c383e44a58facdb76ac516b90812b14fe5189a481ef8dfaa05be92630400b9649fc831a236380cc1b76acbdfaaa1096e2447bd8b632cbf5523f8560d705ccbdfaac9be8863ae25cc04d2b888bf55337c0ac7e24181108ec5fc3ddd568ec887a3b2f86fd508be5543bf316471213e567eab96e4446b826fd5406f0c505c915b29de183af2de8d11b909be5583ba311871ed763d139d1b4b2dcce89ec68da109e93b5cf1eb7c1c7fab46f0ad5a6ad1b1efda18)) else (if i < 90 then (if i < 89 then 0xc847468204f9560df2c806ffad5af1b76a64fea73cad238b475326868e8cf85bb50835682766c7394a23f8562d4ccce1bf553b14f6bf558b37cae1bf869930c7c31be6af516cf86bbbf807ef70bb35dce1be87ba8de2701b8ef86fd5608fe2e66fd5ae0361dc0a33c585955c6928bf554313ed688bf08a054350582439086b22534438a82842a7aeee883032ca410264f0f0e19e88fc13e528fe568db03f7c0cde7c17014a64d16394a3f85b35c24aa01119f54e2839663880bf556bf9ad5a5ad333c1b76a104446a131c341be55431fb28c9078938431ec587fab160f12a24bbd3a64645a1d1cc19abb687eabb6921b32925a24b41209cb6fd588dc284386e0ae6a9084fc562da4306484f63bdeba90bde57639bf735808eaff51ba849c5a12542d2181276456fdb36009f0b76a8b87da752ced2630da45b13fea94001b4246be55031032707655e5ef0225eb6fd5d6769039bbec7273516737c88e4dbd1a64647ebe55030cb2612fc8089a5a9091c06117091076097fab165209b267815df104f9fb5bb5b70f646f7b5dc5dfaa39e011d04046013f12b04006b92e6bf7019b4026f9dfaa65d36eb744f0ad5a25fb94bf5523accb0e907dfe5bb5c52b4016f50731c1b76ad6e91bfe560dd856173d137cab86fc63a8eab23cdff0b76ac0ea8f018bea22bcf96387a6e5e2b76a94dc6593c0fa311c755d908ffdaddadaf9b1b5 else 0x28436dba473eb0a06cf4713f024119e01d28730b217c9a3298bf55e35b35989bbfff64fc5ef95bb596dfaaf1ad1af293e5fc568db599679f0ccd6c47fcf8560df0c98c552d17b5278b025b4ff64c3d99d0cdf4afe6e3b8bf554bf9737fabe6169e2c434d3958fea35609f9b5e85dc90a229b2f65dbc90d07a8f7f1cb31f8dfaa2583a00952f2dfaa01fe5b3534ff5bd8ff562d3f4db9e7b76aef6fd5a8ed979fa66cb5db1116dfaa1132597cd13375f4ac0b7fab96a1a6ac1c44f0b76a54f2cb50531e2855fc7a7eab56a564ef6fd584bf55cb51537e9eca6e86b654fcad5a989a3241bba1990ccdff354e4d79f85bb57035d92abf5553198e7bee297776fc5b350289c9588bf96fd568f7e2bf5563f9ad1a016f2f343da32f19b2bd60ceda98c703bb4bf6fcad1a9a9f6fd5081efeb76a0ecae3b5252380ecc55ada4d5056826fd584e2b76ac57cbdd0f41caf6d0470bd08befe5b3560b45e688bf8ad1a9a9d005432b07a49444ec948d0c98d25252340ea2511bf559388dfaac1ffb76a74fbfdad1ac1b76af0490673d652c35754877efe562dcd58d4b7bf55a39acefdad5a2c9a7294ae84469742a34fa851c1a39e170c25592a9a724fa851c2a3ae37fcaddab090642169cac941f9409b9e931e11fa705688e20fe70f7a660ebe551b7c58c6337c343e8c6e5afdd87d21f8560d05c9a27c6c6119fe562d1f4d996fd5c8a7) else (if i < 91 then 0xe581ddc73be5dfaa590d0f8ffedae5b76acddfaac52c6ebe55130e9ba6e01038c3590ff2c1b76a6fa04f3988bf553bfcb76ab49ae86398aff85bb50cfba1d5d90425c3387540d7fcad1aec51eb7adbcad069896f3880bf555bc95a59f1b76ab4ba135eb432402b33bc676592b70287400a9c37f67792b232999295257fabc6cba5f58958994f207008042b0b0677c47e95653e5f653c895719e1bf5573baca08e02a7b3bbbb7eb97fcad1a956b22dc5b6f60f706fd329fabb2cdff568d3cbf55e3495519117b3f2080d366756dc60f18a9b2954695157fab46693b8574d41b717fabe6b6a92cbd4c998a5251ec2aab4986ab7d8445462872028eca28d7477911a108fdabf85b357a4e25574f64a80ced0895195d9b9ea032d47efc29a33e1ff5445e2ffb0bf85b355aadaffe9b756075caa838d5ebbf55e35bb5c78b53b6fb9abf348ff98b00f8e64bfe2ab6a62c9e9d9a6fd57c2a53e653f0577ebc088429039832d9c7fba5be9eee17302e65c070bf34dfedd7a1ec7ab531399409717fabe626a52cf84cb964085bfd726747aa83609e92327a26b1d12f92e1fe560dd89032be555b46daf07bbe55a31e48e6f12843339b6fd5a80402fcaddab31a6568a6ad068c324adb6d708e9b924a3a045294c5b356356b69375a129dc77fabc6f25b3542355b17e350467a367d755fc82e94a1365bf0bf557313ca8cae69ffad1aed41 else 0x6a386086b138ef40bf2d0ed10b6086f9dfaa513b3974b6e4c38a53fa2013e276b4d52f6b8b8a43f0ad1ae297a1290e5e557055c19e521cd8635f06fb6fd56846a4504941ca533a4d14c885580a5f86fe560d3d6d8889c7868e8c9441a6e174a4bf554b935e96e61287e05b35382f834a1c30aab0a852e9248e4ac9cb547eab261ca95e96476d8996202fd04be77a211e45c5f7dfaaf9deee32dfbb88b3f35bb58fe56d896bdfab5dd6f35bb5e8ca6fd52a2f761919afcb94bf5553fe56cd7295d654c20ee2503be0dd90dfaa895b25fc6fd5b29d85a99cf5c371f6b9cc7eabd6cb6a6af97002a442930c9b309759572a3befac5828eca35ce6fcad1ad95861502a618fcb6c18be26954f8ccb5a065958922acaec57d395d080bf55cbce8a427c94d05150527eab1663068d66c9f80d2f6e67deafb1f2a46dabad4e2aaf5419c3d194d7519b8fa27f940e0911c396b62cf64cd90532f14e9d1f13ef62787874cce28e3966b4e1c5111f32942b4db0705c1c0feff25b3599118f461bbed6980d87fff0f031a3db3ae188fb6bd7b3ec8dfdbd71112ad7a7af128e633ad82c7bb322ca91f9dfaaf1bbcb57ecfb712427f21abf55a372764a2418f67b4322ca91f9dfaa51ad9fa690652ec3f0f8e0c063d99b0f91f9ad1adf261936d5c1717e078b656dc5afad86acfc568d5f5a0aee2814427d93b413f7b76a6e0acb72cd94bf4637)))) else (if i < 99 then (if i < 95 then (if i < 93 then 0xc5209a91f4d02cac8fb504169a7d4f5813d4c38a57c440337cc9312978157bc02bea37df15fde65bb56257728ae5ae88d877cf0c4d244fde9c60b22bc4aec8d2eb8ae05b35b0ae64df3a3334c14d60480e4a57868f9c59392e1267168d8bc09945e9b67204db5c117cab066c66a09123cc72d5f35bb5c3c2939c9082c46fd59c8840e38a021ffd6fd5640e6466385cb1fc562df6bf5523bc21cc8cf226f8560dbdcc48f0ad1acb6fd56cc25bc5feb76a84fd1bddea337eaba6fae45674d065afcc32fac46d3208be55432a3314c8c1d92ae4b76ac3ca563ebf55a3d76d61ab365066142537826fd5c0c90cf8717a7eabb6a67fd78b6d57ba64e6fdccb83c4a660966935aa9fc56adf0bf5513bda75532a755d925c9c56fd5a87b2f9199e97fab46dd66c88ccc52781c34d33608be5543cf2a85af38dedfaa1178cc54c6ca6fd5987a74cc700f3a8e6b2228a1a35b09ca7bbdff568de226a8ec113363c661242b826e4f50d1a3c0f9560d5bcc28e61d7fabf6fe56eded8ad99bc58af0e65bb59f5ee3a08927662ca61aa718c3caa68515e15aba996fd550c42cfb31e58df8704847f0ad1a7898615fe5b54939cc4cc257a58fd9ab444f328e03a121af327c3c26ac685711746ea43093880ae350dec38116bf5533ce21c20ce12ac6ce746f7430a3f14df0ad1a636734dd9ee05b354830835b1c40ab88367c083e06661437c1b7 else (if i < 94 then 0x6aea9af33655f3ad1af69b057fab16527eb3e8e56fb658047d3340cd415f1e6571b8b323b0de0caa5881cf680e8bbf550b363427582916dfaa2d47e3cdd064ae59fac42269670eb14e2c8239da6ed60ba4894566ccf25b35cb47e0085b137cab06973980c4827dcfcda235356239b80f68112b00e8640e5cfc564d207eab261091cc410f2bc422b89baea997f38488630e6a877a8b25de66960f02b9cd808735ec0e8b30f3ad1a669be1610ee2b07a826db6d31b1675341a7b6b58b7ef60ceb334acde7fab56331ecf0c2bfb8d0c8b7e13e897c3c0ff562df075360b7cf97208683683bd1c606129a397430407a36c166c0a8b406433b4cbc11356b07539f0606c26fbdfaa5dee92b99c28dd268e116191ad9f056111683237f89a0945d87286e96011bddd94e180198b47d78ce05b35c43533068345d4aefc560d662cfe5b35826fd580d6ccd80956e49935235a07039643f0ad1ac09a05fbc0eac9ab5941b9a109f13bdcf50b3d5a39e176663208be55835433b8ca0104d6e63d60a57d6a6ab613533334bd6e43c06a239543150523f8560d43cd2080d5535033cbdf1b3ecd567eab66795cbacd8ccb7fab767938cd2e8f524e8255aa69069a6640676a17852bbf5533d6ad7d952c514eeabf55a376528ead6d4428e77296ca572bbf55ebd0b6dcc2c99e0a4dc0a3194b1dcd58e25ea5bb5c94d1ccf2239bd4637a551c8e7a else 0x55f4b3f9ad9a8209d0e4a0de48b3621a77163b6db97cb2127cab061d3ac1bedfe4bf5523b469f8f3d365169186fda8096bcfa9711501676750a1733d3ff6b76a2a2966ad99d0b9965fcf6fd5928dd059f9ad5ad4f40d66515fc42f2e0276164d3d5f67d9ecb8a0430c87635ef0e9bcd565851441c7855de38340031d63afce1c4c70f3ad1a0ee8044b7516125a56d4255367a4a11075c67afe73b8f808fc6fd5025fa7b3c0973f27b30fc1c1329d05c3cae25b35583a43559649f1737e0f7e0efce9bf5523f7fe5bb59a914dbfdfe1ea08d11c1d3a9b3da32cca8a4167f89e33c07fe7d4b6f49345783baabbb0e7107cab063c679eef268bc674253a6704dfaa21ce99e4c1649129b3c920f8560d69ce503c47f69d394ba77658f01c6023596fd36e34de39a01f4473c4e58cb20ebe2c670e0bae9c6176ceb18aacc5c2096fbe554bd63a27515a04dfaa75ffb76aa6ff568db20efeb76a0446e7a4b54da173160b87fcb76a84762aa1fde4e38c0a2404dfaa41c7192ce7ccfe5bb5c9a39c83cc1e8bd0127cab861867689c93d0b0c53992a73847241667ce8a89d23395f545f0ad1ac8b17c1a71e6f35b35c3178e1552df1cc1f78d85747df25b356ad9b7e10cd6345bdd9cb56b2cd3373707def4e2e6ac043787f95b356ad36b9bb3d283b395dfaa15d41b99a565acd95370164e383955a17d4612ecc03e0267e460ebf882b1)) else (if i < 97 then (if i < 96 then 0x0c07f0b76ab49b6fd560fdacf85bb561945a84f4331e3eae47adc15ba9436113d8afb4a8c54cf919dfaa01f91965d4007fab06acf8d91ba1163d137cab86df67544f331cc0dfaa01dbd322dfaa01f719eeb452d3b063fdaddadaecb33539ad907eeb09f65972b8ec264aaba1fa0c0675282726e4b76a21993ee33bdedfaabd893e7bf3a7e3cadf1b3f1d37740485c8d06410c07c862b2d4b9001fe568d5e0f937ce68c8ea05a1f1f4e0a0125adaa8e2986f88cb04f239ecf7fab46586e0c1f1fce9f898b9dab472bf065d3c92d8135a61cad9c6d85fc568d126330e2b76a0466b43c9fdc331ad3b013b727c0a2655d3192a7f68c4c994d06c1b76a00a603112dab8901fe560dd8d7b3370fad6369f79b861601ac67d41053ccea1963a2d00a69ea1981a86768a563ed30c09c9e0153a543cf680a5ab940c5544a27a6a367c08c9e457fe4f7c94a20e8591a0b537bff5984b5e77cab069d67b0a403fcac6b84597fabb656f36c2d92ceda7c9632f92cc43c8b3d43c7e7f2ec587ebe5543cab3e16fd50812207996fcad1a09f4d111fe56ad27efac9ef4e86413e4ef6fd5de309e65ed99cb4280e29965417c92ce8a7dd1592f4e30bd8e341df725fe7aaee4acc54378160f06d6988ab308be5583c0338b800c7fab068c8b0eed46cba213d36e16c1b76aa8a2a3a6ff26ffad1a32293a8496e05b3534d1b1e4dff0b76af40c243a else 0x2a5be5b76ac47aecb8a6207f313e086c43033caa94e1656ed16b22a4a754316a68c960ecb0f622b758828646145bb163788d5bf40c6568cf8652c090a10123b1f3fcad5ab1c22d7e7cd8413034fafdfe568d002f3460d8e1e8b3b04380c24e53f05b354a3b7e8c67826fd5a2917afdb76ac0dab6de5e99a84ffc560df3a56d65a799a08a996d517510a885eedce1fe56cded139af3daca062a9ba609a5117cab86abada41d4197496372047fab763278e3a4a62dc463844679e875be353d6beb861d421b365e2731a82cdfaaadf1a3cac980b648f0ad1af8a0f16aba6379d07283ca223e2ca47347971c04dfaa0166cb123ac347f1b76ac41a34ba2442a47014bdbe890c1a2112378a76f3ad1abca0a95da3f887635816b4a4a0b25f51b1052a68f43b2ba8ec70803f2768794165991a54369b4db8f956adf85b351242d0e84204bd2648d033dfaac1065ab11a68c5e8b5f8798a81361cb941651f134bac436c055a8d50a1d04e68e51ebf5c011f776bcd273b5b13d7228443f85b35617b7598bf55a392b64adad6e25b35d8d501b61670007fab064cae0e0f8db5d16d78d4e88ebe35dc2665ad5ba6805614e857e8b3a1145607e5b76ac08126dad1e6ffac4dab8e8b7e2e7b0472b59483a0cffed9e583a8e41a9041b51e3e5cd3e029d521b0aa95b446398abf5523ec29affcd9e163f0c69fa586c01a3208783f43a716b5d5) else (if i < 98 then 0xc89586264b5974112be422461ceda70c60c1d1a88d2eb4a67bfdb76a2e8990a835d83ee9467347977bb8d1a2a7c7bf5523d45c54a887418ac9462316c745bb73cf8d8b40bd08526c8d8b9ea789a8008f8100338d06ac8cab58c01d7ed57cab465d74f9fc56edfbe9db79fcb76ac0b713eb3804dfaa518b8d50346fc7f0e4ed50b5671e3e28aed8329e43dd0e30c668d445d7d5752eb9bf1c35d8271971bd751102e0768a559dec0be2ca7c405ca476504754d2a9d7bbb613122e60d5762abd66251bae62d276a8baab61e2a1aa9f3bdcdfaab9b545734bb613b7268bb46854f303fe560d9859b4d92be1a24f63d18271e7f1c2a2f9b76a04bca29118075782ef10c88aa6269d2a466b877abb8f4d456b3c092ec2524e65bea768d4f3c4c04540299ae233b513112170b1446a87c0dfaa51e377781ae02210142d4d37859f68aae1ebdf02966947f630ed1c4a7dafbaf0a86d528bf77387fb5b35b798686e8d76dcfb56345059aa6b551c6e8bec8390e97c8b763bf2ad7ca0b26921d128fc1765f2b95847348afe0987f0b76ac232a239ecad68a0b2df0da38ff0b76ac224a2b9e8adcca0b2ca41953f9e98b77a7eabd6f264319e261cc2dfaa093388e68ab72283ca3e757fabc6124034967eb7d0ac24f615e387161c5416f9d018efe8a0b204edf6fd6fd596bda1f8ade2871c6e752b34a8ecf7239d6e0d3387b61c55e74b10 else 0xc1010fe0ba6c5259093e57699435c1b76a489576d2c84af44ea5bd85acdc5c5055e8ecd20799b0b6a32dff0ec1b76ac89486fa3bb8ea8a1205428bdfaa7d4dad2a9b65943ec823e32b1d4f471aa2b434f23b04dfaa81501ac0ef40a82bc00b158ae9f0f25587d7d335d2bd2ae4b76ac6fafe5bb5dec3e9ea3d795557095ea5d2bb8ada4571c6ae720627cd7eab1613692aa1abd058e912767cc70659f856ba963672d82dac5b9566fc57538e58d4aa17655d4d3868426989984612ed9d9cab5c0b038aae9260ef087fab662331dc221d278259d161a826144709b46135535a4fa37792c37130280d740dbecf3b3b031d25c53d8aeda8eb9755c20e361c696c94779c3d571499ecca6fd5d614182a578552e31d94dfaa29c7e053bc33f8dfaaed0c9cd4b96c46e987acb323c1a044ce8512e09df6b76acdfcee0cfeb76a3bc37034cb20bc0d69eeee0eb2b9ded69f4cd75c32bf55a3b2754c17289f69faf92232685a9046d3d91d0208d270ccd596fd562ae65a8940daca6fd528b05ad88af23a6a8c248fb8c3fdad9a9b7e3437ab3b0e972bcc4c96e25711c261d3d39db658aee66fd55c8fe90e9a6fd56c628f46fdab5052e572bdbf4b4053466989f0adda31bdcb7c407748cd6375b7f93cb98abf55cb7cdcd1989df676af87c905fcad1a30eb682bc9dc59893a5af1b76aec5657302b8aeb28cbe7fe56cd6d399adbc91d97))) else (if i < 102 then (if i < 100 then 0x87318160c544e615d2e834934100741abebc80794e03a68fe7ed028b76b75160f1ad1a2ea7c1ca4ba52aaf35ca696bf078d61ab010e56533ec4ef3031d0fc1b76a28c7f32680f566e445104e6330c169c182bc82edaff8560d7ed342c25f3ddefd8afaad7e45bfdfe1d82ef4a4f1f0ad9acc09c4786144cd78664f7d45689b0c826fd590360dc57870e2356c188fef09e34971ba6de35eb5f5e2a12a8a117cab060e2f365c3c6bd5ab95dfaab5614deb497a455ef9ad5a7a54689fc1f811ade3535ebd4dd57cabd6f35bb5b7042fe268da4a065e0c46e015cc7745f0ad1ab2ddd5b0ff2ef2ad1a78a6bdd9aedef4bbe87730d955309b6904dfaa61665acf6fd542625d11e2b7d4d567fc568d0eba4c651accc8dec9da64107cab869169f8c383f02e9fdfaad16d1be6aa8d631a6514e008be5503c6345c77a9fc566d0d72b5f25b3563dd1a57a91731ada7c51535ed25ae12f00c4d7d75a8117cab06e3aee2787fab46084c63eabf55c3bd7f692e0a01de2eca3a59be344785806d574704b7a2db1388ed72bdb595e0535b51dcb577b6cae13302e9d280da45ec5cdab0b01565e65b35884b4368d7495b2bd1d35abd794b7bc35a11deb8c143f0ad1a68f04cbfa81509be5583b43434111f0e7aa587b422f8560d8a5dc5511421767d251b3ebe12f67cab46fc4a63b1beae62372bbe5583aeb4bc1da3bc8763f141f0ad1a64a5 else (if i < 101 then 0x1259d97ff1d804dfaa21ea0b0b593e3d7d95b49e87f61aa9d1fe5b3542de791ec44bfadafe6fd5386c3ccf72f844f44591bee1c8f48bcf56c9e72b6c59a91ec5f9dce19647cdad3a8f93c74afa8bffc4dcb10e23396a847304f345afb3738f8ddae321e7617cb8346a044ebe649fc957b1326a86179c875eab66bc6dacc7fba246cce3abf85b35021b5fc5b4a8613e6a2caab69b27682ce06fd57872c64a899ab110454d2e82f862361abe0c1fc317b0256ab3578c55cc340f557fb5066b213a77b8095173f3cce376b132ffe229b96a1581b5609d3bdc72a8b955e671b2586121f1ea20f8560df15e58c5aa9cb4e06fd54e066932c53aa9140bf1dfaa511e0a350226d450ee35130935993cb118addddfdade30bd3c0922f1c941f940ab9ea31e816a2fc347ebc1e5e1f768cb43f0ad1a5d9b6fd5a0408d7ee38cc20bc4526d056f38867de5c90f89e75b35a27f1a5dbbf274bdf8560df8d3e8777c48fc70f48c28bf70f3ad5af1b76a24f8560dead38a916191a7f369c3112312ff95d84f9e1ab1226867dbb82d392e9c8f5f85964d4200074a525828597ab5bf55c3bc983c3bc37052c80d153627b8dd5052c9031c68826fd580e8c58ef5b76a6bc5d3d67eb0da28edf33ef27c5ef0b494417d1132c13bada73daf9074a7f1fdaddadbedb4d08bc1724f2683809c974f715ea50f32dd127cab06352f9fd2bc80a14e134690 else 0xff2cb8a8a421c46d46e04ee004f8aac13e0b985eb5b78d86f06934f44cd97381ae1adcb3d6dfaaadc5555b9368528a686835dfaa155babe6b4ecfc568de05b3584670113d6b3fbbeb3f4741b7adb598b17d0107cab86ebacf7679d354c030e214ef0ad1aa0b32839df7fab96607adda69c454dd721c0540dc6596ba77ad688b31c5fa99e9a48f5083ea36a871a1e51359606e01cca0e4e3d0434f5bc79336ffb5f7cdb660833323d694d46b6b1117cab06986a60d483d42c4acef712f564d3709b32d376528da2107004dfaac1336b4dfccb2dfc4bf436b352ffad5aca88bf177cd6f3f4c4cb9059aad3d376fd85a6ea164a2330cbbcbf5523d6f41048d3c3c507c1b76a38a886313d38651ecf94a1b404dfaa219479f3fda2a0506e0c61df8e7c63cbd416c1b76aa0a706283d6b940c05e24992417fabd61324830ee6c8d0f974643d5bdae4e4768be05b358c53c38f1e0c32c9423d15beacac9e74f4f00c78675559c7a8b212f6751cd4cec9a2a676cc294bed458f4a730c39a538c699e39733153df65bb54e56533bd1a396f8a5921a8356436318fd6a1bb1af16c1ac04322ce564a5a4a1273802ffd0d41e93869a95c5c70eb65a6a6c117a9c4b56ea5ffc4eb0d46852c962e4b57dc9c44a8d50a50692ac9ed0be563aa5b6f25b35beddf25bb59644a9b1c49155f93586f7f545799ed496c371520bd151bb6f3884d5e771)) else (if i < 104 then (if i < 103 then 0xd1f1ec5d5bba565b4b9c50c6a18e8e1130de03943810d75a0bd75a3b40a5144a522a40b1635bab1ded6fd5dabaacb571c409568ae05b35605903ed1ee0379024b4f7acc5d2449ca4c26963d62a7c5007836f82216bd1693ad2dfaaa521594b3b8813d514c1b76a18b286cf3de0d58278033e428d9ce16a39e387736c1f4e96e150815ac741ad3647d4ae1bb5572da6bf5a6d558b28c9c51a5b3b9c2a8d6b4df11553baccbe724fc9cde10dee410e905883a7164b22d6587eab466cc997a925f97e9bbf83855db0bb3dc881492dcaee82234e5c217c516a4458c3a216621b0bb6b11aacd96fd56ad06abe55a334e2b014a80579805a149b1c644917d9871de93d6b5e57f86fd580a745c04eab987eb5cc67b587560f7fab96c917a5469b1661137cb5b49d67a069017fab066cbdda4a477b8abf55a3d514f3dcdfaa054c8edb289c84be6807cf1e023a7b308f130ee6f535747fabc612763596f29a91f09aca2fdb7254c74beacbc69216dfaa05be24ad4cd4c9dc79cd53911681212d60247b800569ad5408a758c81ef6687147e2b2b96dec715f4d4e5f547509a511b883d34268c1dfaa91f4a2453cec21d0b0873d2378176e0e47c2b2a5f545bf8f005718b3d508ee43bb60e2e2b85cc91c17aacda34a0b5443b465567350a8ae0379c820e0a005fcad1ae19b69e8762598266480b11af0b76ac014abd1eb958ee01028ac86 else 0xa3d610e4a46441520ade4aa9400e31740d112424deadc1f740f80e0774f046998c9ddfaaed94736da74a3e046caea13ecedbeb16e19b8f43e7dbfe5f5b34aa2d75abad3d4e5b221fbe5583ca35a4c781320af66f2d742b25fa9792312aa5f138fcc1c0e304e3e313cce31a81f55749dde04b7f04f99bf9dbf9adda4e15d7768ae34340e21aa2e3e0fbf1a4b845e7dbb65f9be1569b729cb6846bd4ca802360700dc571f0b705e9b7468a4a09faa5248a4a496f8bbdf4965fe975a24aaf6e0bf9d630b71592f1e3a9f8f104b74578b7a3fdad5a1bbcb536263e6d695b6d8f28826fd5a06e0d645b5044add9be60b52f18d85630d238749c8ef4b76a69dfd6d276f8a475c649bbda4aeb43117cab066c6bb88c83a82ddca130fa52127dcee850ce98b62cc838098ca396b4454da154da7cc731f25b356cb5cba79686520bda522b8c43fd57ab05c6a158e3a8b9f27187fb5b35375e6b6e7b71a8d254aa97ae4cf9b8bf5573abb5e6461787224db97712a84bb7125a5853c4dae21063b546fcad5a8d781dda1910b7a072c65c0ed78f6bd0e6afa8212cce3b9cf708e8ef810f0ad884f0556c31f426b64cc6ce6fd508c4ef0134217ccf846ea34fda12b6d0680de97bd082c231594b8ab336b09512314929608b9f6fd582f56b050b8a13ac7b0f817cad90f0b542f2400dbe0e1441bef35bb59deeac1190de8377adb70a14e1a340) else (if i < 105 then 0x56adcd035b9b5e9f366e396d965c6de9a4ed8a10a0eb03dc14a41a8c134411e05db0086cb43cfdad5a5a03b638cd495b969356c8151426ed9aa415110205d810d6077e5c204dc1a7c133410f01d9a969f551e3bfc6fed56a557dd8c1667f8d4daa0fdb1b175b658ac260dc0bc9f354d3e47e8d26a53e34b1caa1c98c8b261402a33e2869604b4042562a95c3b75912bfc652a81c96b6b828b0860a3be8f47187fb5b3537ed6b6e367ddca6b8dcf2528e82c478aabfeb3b77c138c9c695a99cdb1c77dfc78d63f3c6d470d287e05b3590f4411017280904484a004d4a8272887e068e04fc6ff0e9336ccb7fd169da68b8daf0e4b4dd5ee35b35d4c9413c034102f897923b93d20a177f3ad2dfaaa5ad5e4b3be89346c295a6940a3b21f8560d6472e0c1856f067004de4f8d9b51cbe052eb9243d55f9d46d1871d6c97d7d8e6f9b055c9617be062ab49c5e9f480bc06763ee8222b2170adc42487cea1c6818da5723e2c1dc96129808bd267589a220404af21480ee4ed6f411e371fda7fab4657856fd5a0770dd67c8023071929141167f05bce68e43883e6e3fcad1a7f2580cdfdad9a5bdb35b7643e6e2b72dccab71c0ec9dae94f2f7cebf40e52a7374386bf551b26766d982f9f61db5b593bfddfc4fc51c4acb788ddf22196758df85bb51aa13bb4637dcea371252a17d0e5fee6383f3f8e239bffa5c6b76a58ba86e22dac else 0x70d973b7cf5510d7c738f5c6c9372e4ce55cba9cdc1c178bcd9b5583f3722be0e28527ec5f09c58a352a552ab5af396afb7dd4dfaad1407f350da73c87fa5c01718c8c1b6fdc97caad7439b139aebe8f07ab46dcb818b15de87d2ea5391741d7a5a24a1f7311936bfdf1ad1a06b141680ef8b920a2026f832606bb04830f4647abbf3a942feb2fd14db077ae603373823df7091687ad4680877643e7329fdb7f4e96b8fac6c9a9dc5797d39ae3d6fbb8476c1eabda3ad6c2b0adf5f659fb98b396cd15dc664d93e4eea0850db67d30cd85fc14261b90309024c87dc1a4b0057fab46b7d391fe562d8d095b1a6a9f34853969c45c996ed22c9854bfc41ddfaa61081b3efb20600e76b9109ec25e0306067a04a10f41a796834dfdad1aff57abbf55eba8326270841800436c958bd8bb9ca8cc21d6828df85bb570413be1e7f0883b62dc97ca3176b9b3392ec38fdbc5c6b76a00c1d6fe)))))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x2757545123b1b2b05baf1b28221cadac5aabaeaa2a1e4e5029a7a8a6130a0ca4a30b4ba20908a00f9f0314059d46079c9b049e9aa199985c9758964f1f95564c9493a592524d1d9025218f8e918da98c532c208a5d892659552b248687858884835e8b828117, 0x806020f078c8d8b8a0e0c0b0403888789860d0a0509848382018581, 0x7068a00030489880a0b860908850584028387828101, 0xe0d0f000c8d8e8c0b8b8a0a890988088707860685058404018303028281⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P20

namespace W402.LongestPath.Adaptive.P21

private def page (i : Nat) : Nat :=
  (if i < 67 then (if i < 33 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x27f2cf132942b7b7e2e06c62a94854875395f85839e5e1774e71a5e9c273be5e39ff5e6eafc7c12ce57354ca51aba8a9b2f3bcfef85d3a522367393acae2324beae04229ce4fe0762a9427e9b8ef6a3ef71a1df787711d75fccebf4247be9b2e7e5e2d754a7dcac9b1dca982e3c9d39b2ece0febc51ceb2949d52aecb1fb9a87e31f29bbadf0e304b3aae487030a9b9fc7912becf68b9b967e92234de96265534b75899f25bad4f1cfc339cc5aa6b07ecfdfc2916566699383e99f8b793e8effcbaac9d5a78bebd74fbe2b7fb430e671ccbf58c806169a2285ea4469712a15ea6bcf7f9b8b33ac5c67f5373afe6ded79cfad4a31ff2517bf0e4f79e53dfff5f57cccebf998b3344d7214a0a34051fbf47fccc730a99ea3626e1fc3eeb6b8bdf22d31531e97f3fe228ea74ad95fc3f17cfc3e29f54b75e1599a9904efff2338eae478da162a169ae7e37a4e3eb66d614c518233aceab658bd50bc70560c57e1c26f5d1cf589f244530497c95c828b9f2abc9ea94f5c33fb3eb1f4a7f799de6726167aa768a12957f6af4767d6dd16cd8435d3bd057ea3c48f8bebbb9459fabfae9c6d5d48b3f5fbc7a533b37e57b7a59eb3dcd39c85f9f8ff18ce79cfaff97dea75e777fe18e69a35f3f59c301cc39fd7ff0cd773d2f9bad93d8733d71ff3fca76f76bf8fe1a795ebe97de761f671f69fdfb3de8ce3c751f8f1f2feb6d9d6f4f4 else 0x56b59db372a170617570552dfc96c3519e680ae032990372310fb399f2c435b3cf134b7f7a9ff79996c545157adfc37c3d3ab36e0ba799b0663a0207c78f8beb939459fabfaf9cad5958bf7f5834b3d54a3ddf93e62cfc7f0ce7bcff9a9fa75eb9f3c730d7ac9927cc611ec3718649dfd4b329b064e672e962ec62f135e7ab2df5f070c5967c5c645df25dadbe92dc8faa4bbc2bd6d792fb797509f8aaf3f5961f48012508979bcbb7abda5743a755be8bdb5749c7634b9e5de0be363a0dc1c5dc35e82bc1694889c665d045e9ebabab577e587125555f2ddda754e9d65794d37065e5e2eac2f275d2ce03ea78045d3e5d29edf954df7c352dfa265539d75af7a948afd8c5df7d5a189baf932ed7375f4d4b7e59712591ae9d4e63f0ed89b8c65ccebcebb26318beceba1f888ba7a33f7b24e5e5d2ee7aec6a89a73cedc4eb9b8fdfb4687ad983e932ecca89af69c96f2bee4ef70cbbd2c227969a967dea5d8ecda5e5a3b1f874e5d4b5dcf5537cd3923526c707e6ebbc2b293165691f956f7fa290da1462576097f769215ffeb490efb6aba70e8ea7082eec6edf1370f5fb4ed1b2cfbdebc3d15b71bcdaef60aac3f984b2effb3ee32e2e2d30d50a450a6549add27edfa3ebf6d2c2bf5d4869a22291ae94f7fb1e4fc787d2a9a6e7be15e9c942389d32edf8a7451dba3d8661ead5c594a8abcdf13bbfdfdf28dc3381eeef9f) else (if i < 3 then 0x1b8411f862fcfd205c28dd9eaf9c5cc85d583f9eeaf0eae9e35709a2c1654fa40bafe32b0f24bfada03bddd3eb7281f069a5a240f67977393017938fcf56445dfebef84a40b246e4f8b07c61fb62aad23e27dffe40612655fa5f5cbf8faf0be097f94afeaba70a8ea7042ee96edff34bfdbe53b2ec43efe2fcc5f10ad107531dce07947ddff7097771563e9862851a85aaa44669bfefc1757b923ffee9422a13058979bfeff1747c289d6a7aee5b919e2c84d329d38e7f5ad4a1db6318a65c5d4c85bacc7dfcceeff7370af74ca0fbfbf3ecf9e789d4a0db93f7c1d9c45291a80ea72af1b172cac3ef9ce24ad385e77cbd72feb9dc1eab0f66a99ea3508e5a454d959de7f5c7efd2911239cbd1511597595207174a717e02b753a1bc48c77d57f3b9c7e8b8bf8b8bbde377fe113af2b977f1f38aba53ea534e8ee54e111c4f9e4a77717e582fe6584f49aa546168ddd7381cff46d9f70abf4d30ab4a7e389fd8fc3a8e5c61b75fdcb29494b18b958d2d69f8e267897275fcf3700eb3d629acdff3a7706499596adac194af8b793e8effcb4ab2ab8f17d7af9f59f9a7a5dc631ec7fc73856c5aa12951a84d5416a74ca1bcf67c9c61e531cc2affb4f6bce70ac7f1ebf05457de733eaee763ce639ea5292c9814a0dbeff7383a85b9934285ff14c859998ea2380a13a983cb79e7a9483bcfc74a293a6a15ea53cefc9ee6f93813 else 0xaae98593615dd71973cb1379b5f714269d7fcf1f4fb47878fffff4f4ab86976d9d7cb64229b0e4179e4e302595f0f2ffcf275f0125b2e80f264d278da4989256f2e384d2a724693a2165e77c0f97becfa73ccc8f1349ba67eec14a249eeaf1ac3b9f75e7f7998f759b77b86229b5e4e0b2703c9d684a2b49b8ff7fb01229a42497f8a23f9a34a068288595d4125ff2e3c4d2a728693c7925b5ec9cefe9d287f5a90ff3ebc412d549f7cc3d5ab1144cf1c4533d9e75e7f3ebe8ceef331f4eacebb7aedbfbe3d57f3bc3a46196a5f31dac70c5ebd9ccf1f0feffe9e957cd2cfd5672e4e389160fefff9f9e7ed54cfe4d5c3ec94a83381edeff5f59ba3a38ee7b389e68f1f0feffe9e957cd84e389160fefff9f9e7ed5cc389f6c858b87f7ff4f4fbf6abe19bf5af2c956ba7878fffff4f4ab66fabec9c3743cd1e2e1fdffd3d3af9a69c2f1448b87f7ff4f4fbf6a661947535e89cbc5d125d705e1cbef974b84872bb584e372eac2ee92f9450df9f974217791fc4286fc90bad0bbb07e21447e20e5530a2e30176997b92f3c8856ec2e615f5a109e5922ec22f6a505d1045cb25d1ebf90219a503271c1b9f47c0140f2c30a2b49fa42817c0a95947db941345a11b988ba807c3b8fa5e3c1b950ba3d9fc2f6555288be49b9b87c7f9f8af4765de8dd4b4218962ff85faed8be6a08c92f2baae4d0c5fcd3f0bb3d0917052427dd3d)) else (if i < 6 then (if i < 5 then 0xff9e3f9f7005120fefff1f4eb2f4aba6174e8e6d9d7cb65229b224e0783ad99455f2cbff3f58891451424b6ed19f4c1a4f9a493925aee4e749a54a955f49aa4ed17076cef770e9fbfccac3fc3891a47be61eac44e2a91ecfbaf359777e9ff938d649bf34245cb19459920b8f279cc24a6e092effff60255244092b71457f34693c6928659494929f2795a8503e2589f2a4e9a4d3cef99e2d7d9e4f75985f4ff7cc3d9e60f13bfd1b125ba76f9d26cbdf9cbff52ae0e3692f9786ecaa7e9756f551ad6147e13b6e013baade31ef5ac13b9e86ebaa7617ace8e34ea53bbea7cc9de5f3d9e45fc4712ad591df369542382ad451d68e72f96c7e5bafcfb5e394b523d72969a7ebdc39f7cca95b10c7776bd0e9e433d5ebf84ded3a9d31bf19f34ad6ddd4c9299623ac339cc01252c7733d157214a8e3adebd4f0f8ff4a719193f30e8f679e1a4fb67878ffff70f2d1af1a5ebec9bf9b8b5734652b97c8d3793d7efe5f167fb2f8f35005be21f9f55c3935d3fe7cccdff1448b87f7ff0f271d7dfd0ee6b7cd3d97624a66c9a488f26021cf5650492da9e5791e292f96170b3fff8feb81c29fad70e2eff33251456e487e3d57fe2051d3154bfc69bd49ccf6adf37c7cf3f7e76d3def63f826acdb3ad7756a3ed9e2e945ebff9f9e7ed5aceb84f309174f2f5effff7082a55f359f60e5af3b0cdf37f564a52b907838f1cad7ff3f3dfd else 0xc3cb3ad9404aa78c12ae647aa090a7f37afcfcbf2cfe64f1e7a18a7c43f2ebb9f297458d873f0e33ac339f6ca58b87f7ff4f4fbf6a7859271bac78255222f1f0feffe9242b59fa55c3c936ab937ebd2e5b89144bf114527838c1944dffff74b29549fa55d3c956b872cc90380ea783613d988e7e58faf3e8f9b6f39e3cabb3b40e93ef75329e68f1f0feffe9e957cda483152e1e4eb6b2f5ff4f4fbf6ad675def9648ba797adff7f7afa55b3adb384b381e8b6ce756a3ed9e2e945ebff9f9e7ed5aceb6493152f9e4ebcf295afff7f38f1e857cd5f775d271dad7c655232f170222993feffe1844bbf6a38d1ca494f6056bf5f4fdfdb8cf75be769225799ba3487cfa6f20ad40543f86ceedfada3341da7309d05f0d9dcf3ae9cbc6a74c1ea1dcd9defad7747937fbdf00ad0d1d439658b4da564a16c8ef276b6cd7feb9c5cd775ee9c7ba6482e1cbe27e468f2fcae38eea64e6e331d6ae2e2e115c365cae1f4d8a6e695dc12817bac6496f70b794e79a6f0ffafff6794cca2fcc374fcbf4cfcc9c4df252affef8b3f5ffc7551ff0fa668d25de486e4d773e5cf8b9aadcceff7cedf3cbfd3cac7e4ad87c7ff57ea8bb7ce99c9191e8f756a3cd1e2e1fdffd3d3af9a69c7132d1edeff3f3dfdaa99661cac70f170b295adff7f7afa55f37d530f56bc2289a71748ffff74a2152efdaae1c493ed588f6992e796283a79a53ac53a) else (if i < 7 then 0x9e557b0631ab1d82b85e05246ac8209d713a961f88d7db7be5efac5e906dd7938e272017c82f6f209e5550ee96c8a6eb2976474521943842a582e20aba759a773d353cfef3d1bf52a1e83627a79dc6ec78a5ec2a1584999ca5c9739582500f271d6e673e5b1f08355991144dc132109e5e300be4ff9f4fbc02a91afff457e09fb629209a4e4e5192bf9388adff0d899df6ffd9e439757e538315af7c8514fff1f0feffe9e493d6fbe957cd7c30f18ff06b0a252b5f9194496ada1f0fefff9f4eb628d34fbf6a7ae1643ee6ade38f2c27cf635bcdf7a3c62c1fac400ac9f6e3e98534fbfdffe38956b0c04f7f30bf4f9ba17e9a79cdc1443f9b6cb002498df3e3e9a9657effff78a2659d7dfa2db24fd11c3f0d27c36c6c1d7e36e937f8252b5fb164fd7d3c3d8beffbffc713ac7025e953f231fbec98a5d39bfc86c4a6d2becc9dbdf741fb6036d6e3c9177f21f7754f557a8aae9ab487f777dedb8cd6cb22a7ae379c63eeeb75c6132d1edeff3f3dfdaa9930cd1f4fb47878fffff4f4ab66d2f1448b87f7ff4f4fbf6ad679c7132d1edeff3f3dfdaae165d866ccb9e78f275a3cbcff7f7afa553389e45c22bcf3095722f1f0feffe1444bbf6a38e1e4ec80e8fb2663ea6f1094ac7405120f275ce9faffa7a75f35bdaceb3a59fe95f1448b87f7ff4f4fbf6a261c4fb47878fffff4f4ab66b2713ee18a170fefff1f4e3efa55 else 0x335938e6f938feef53afaf15be55f8f9ae9c318f639e6c38d170deef74f19fbdf5cf72856feef7f4cdd3f79e6de9d24822988e6ffa66691bb67385e4a8232caff3b7b44fdd49449ea7917d693b20de69a649da7f88a7757d693c485a689226034acb0fa53b89a8c1369360f4211e4c0609769904830f05771271cf437612117efca2b41384a79520ea4e22b26f09b14010ab30b1bc43dce240acc0c4d20ed94e22ee79d76079094f8b4082d925c10e40c19c43c19d44dcf9b2b724b8938834d7d3d29234fd84b75596f0bd259658f389a51bb29d44e4d3b16a431c66b5424facd790ed2422ba93883c586a28642711f917e92925dc120da93b89b8675629f124e67beb32a4ee2422cff76991a1e04e22b29c5fcb9fbb93885cdd49c43dd72fe1cf7612914d8f2719a495b6ab723fdb4944fa55bbb48594927654ec475924d46942b9856827113f336dc379d739e33de78439658090333008a700102a27e1cc69f4481ace3a087135a510d9b4a3904d0184786ca123565e6201856cee9cd9a20771b59b10d9c7733c4deee36d653b2a1dc4ebadb5cf124bac9410f9ccd33c441f339afec7abae2f4d18e14d1ec0d01b2f42db72ffa866107fb6c86ed1225643288d216433ae5c91e7c5ad9e843b39b95e8d22164da293b739ed7ab2554af23edce69e73e7ba4d966763363f486a98207e6d7c6adaa060d9209bbb1a24288d2072))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xa315573271e974217749fc7e4a5dbc5d08bf9f4d977697ccefc72b9c027051b938bbac7d79fdb42a77e1fa786049b84bd7a7d925d62e809f4694445c6a2e3c5f1abf747ef979924a8cbe4f9992ae4fe315900ba7cbc797bf2f8fdf4e357e3c8b8e47e2a2e872f8edc154a57dfabeaa94fb94d7b375a1778cca972baf2f3faca452b53a8aeed3f0bbbdc2b81c76c7107c3f09974b47a17d7b2245e462ee22f545ece3a90ef5f5f14be8cb9a5bf640ba04bb587d7c7e5b497754d4a77b821d1f56f6917754d2971373e9f8a8a28f8f564a5d82be386b468e4fa48bce1753a8701f8a8baefbd4a504bbcc67e28bdfc6c77fcdb227dded4f12f7085cfdfe2031ee8ee2f8e27005e183a90f4ffbb4f378bb78e730150b750a55498dd27edf3fff7e21150a4589a7fe5ddeef7b4a1d9f4d47dd3ba532e9bb74013a2bdeedc1741f7e5b4974fbc3daf78c3afea5c21886a95317539d8edff9fdfe44e19e09747fff3a91f3c7897036b19424aac3a94a7cac9cfaf069bd6ee7d456da2e3ce7eb95f38fe57698a53cf15b75a4622e3ea7badff7fb4ed9c23f503ec57196cf511107b3efd2911ab8488a2949975f2f3bc589fbaed672dc9fc351868edf79f2f1eb520a946c1ccb9dfa85271f5722971f162b8faba72655a7bc95e3d70c1cff40a9266e6f157e98605695f187399bc9157693c5eda38c958d2af183c43f0fe7306b79623dcc else 0xbe4fb88bb3f2c1172bd72857a56794f6fb1e5cb727f9e39f2ebc32519098f7fb1e4fc787d2a9a6e7fe5ba4270be174cab4e39fd675e8f618862f57175fa12e731fbff3fbfd8dc23d13e8fefe3c7bfe79e235e8f6e47d7036b157a4abc3af4a7cacfcf2f03bbfb896e9c273be5e39ff5c6e8fd507b357cf5d2877adf24c959de7f5c7efd2f112b9374777555c66791d5c28c5f909dc7e85f2221df7fd99cf3d46c7fd5d5cec1dbff38fd091cfbd8b9f57d49d5e9f72722cf78ae078f255ba8bf3c37a31c7fa4bd29a2a0cadfb1a87e3df28fb5ee1b7096655c90fe7139b5fc7912bfcd22f2f65292b63172b1b5bd2f0c5cf52e5eaf8e7e11c66df4e61fd9e3f8523cbcc56d30eae7c5dccf371fc5f56925d7dbcb87efdccca3f2de51ef338e69f2b64d30a5d89526daab278654ae5b5e7e30c2b8f6156f9a7b5e73d57388e5f87afbaf29ef3713d1f731ef32c5d61c1ac00dd7ebfc7d129cc9d152afcaf40ee2dd35514576162757039ef7c1569e7f9582b4557ad527dca99dfd33c1f67c2fa6ce7d272a970e17570572dfc690e5779a22b80cb640ec8c53ccce6cb13d7cc3e4f2cfde97dde67a6595c54a1f73dccd7a3339b6ce13413d64c47e0e0f871717d92324bfff79573da2cacdf3f2c9a39ad957abe27cd59f8ff18ce79ff353f4fbd72e78f61ae59334f98c33c86e30c93bed9e6525209c9c5d0c5d5c5df45f58bf1c7) else (if i < 11 then 0x672b97d2299de289a77a3cebcee7d7d19ddf673e9c68c5fb566f63f2f07dc32d691a4994ae647a9062893c9dd7e3e75fd0f77eb2f8f350057d43f2ebb9726a66b0c215af672dc7c3fbffa7a75f35b3f4dbc7917f1c974fb4d2328e87f7ff4f4759ba7ab89b3bad248a275a3cbcff7f7afa5533619866e13b9e68f1f0feffe9e957cd8cf3c956b87878fffff4f4abe69bf1cb259f70e58b87f7ff0f275afa55d3c9f41d55d04d9e6612b1773cd1e2e1fdffd3d3af9a6309221c4fb47878fffff4f4abe6ec80318ea6bc12978ba34bae0bc297df2f97080f576a09c7e5d485dd25f38b1af2f3e942ee22f9850cf914a9a3e85d58bf10223f90f2290517988bb4cbdc171e44d7d85dc2beb4203cb344d845ec4b0ba254c051d92e8f5fc8104d2899b8e05c7abe0020f9618595247da140fe854acabedc201aad885c445d40be9dc7d2f1e05c28dd9e4f61fb2e2944dfa45c5cbebf7f457abb2ef4ee25210ccb17fc2fafb17dd710925f5654c9a18bf9a7e1777b122e0a484eba7b360823f0c5f8fb14c251946ecf574e2ee42eac1f7f75f8dad3c7d74a100d2e7b225d781d7f7920f96d05dde99e5e970b844f2b1705b2cfbbcb14ccc5e4e3b3155197bf2f5e4b40b246e4f8b07c61fbe2abd23e27dffe402135e9d2ffe2fa7d7c5d00bfcc5ff25f3d5570fc25704977fb4efd52bfef91651f7a17e72f8e57883ef8ea703ea0ecfb else 0xffce1277f1f054ba6ae4ac6e67c97d37f7bc2b4fa376c1d2be9b3be7d6d877937f0ed7726a9c79bdc9797651ea172ad7514e1f7cf373c6e1714e75bb969987e1ac9e8f3b0faf0b2bdc33676b891c0faddbad4bd79227bf294807b737f34956208e3fcf3374edfe657c79a7001d55f1b52d359ef2cafb25beef9699b944e569a250df274e75e2e3e498f394a5f8e6e7cc3ce679a7170ee7f91cf3d478b2c5c3fbff87138f7ed57c937fceeef3317fa72b991ea458224fe7f5f8f917f8de4f167f1eaac03724bf9e2ba09b0551337c339e74f1f0fefff9044b331f4cf7d81ddcde2d775e55a2be4b1ca6c64a6dc12d7f3caf43fe7a71d6cc3df3c956ba7878fffff4f4ab86976fb8659caf6c8aa7172997de26f2745e8f9f7f81effd64f1e7a10a7c43f2ebb9023a27109533df37dc325dc9f420c512793aafc7cfbfc0f77eb2f8f35005be21f9f55c01dd0a881a0f7f1ce65b67b2e2154aa9c4d30ba5ff7f38e9d2af1a4f3ef975f2c338f8716e78df924f17f7d4ba2169b5e5ed9e3f5a999456b20b0f279662caff3f9f78c5535ed11f4b9a4d1a4819253f4e26fd2a9286b373be874bdfe7571ee6c74924dd33f77c78aac7b3ee7cd69ddf673ee61dae5cca2d51b8385c288e87134e71e5ff9fac508a29e125081785d39f4d9a503495e24a6e492fe925bee4c749a54f4dd27442cbcef99e2e7d589ffa30bf4e2e51a8e89eb9)) else (if i < 14 then (if i < 13 then 0xeb747dcb7c0594c4f22a85d373853c9dd7e3e75fe4de4f5736a514feb0dea5170a55e486e4d7730538aed183444da4ccac3c7fdff42e527e42e539732e291f9399e1f077cadf5392c8f7cce471de333c9e6f9a9a4fb6c2c5c3fbffa7a75f35df34e360c52b5f81c4c3fbffa713ac64e957cd341dc76cf3954d6aa7c98b944b69a409793aafc7cfbfc0f77eb2f8f35005be21f9f55c01ddb888ca996f0b31895b262b5fa1144bb9c4c3fbffa713af44d2af9a4e3ef97d6efaa6e3d7bbf5967c20e51452c9ad50b83f1e39b5a9e54f16497dbcccf9d3e1e1fdffc3d1bbbd5beebca395494925adf0705229a2fcfff34957346514fda1a4b9a4f1ca8f13489ff2d27076cef764e9a738ccba67eee184c3ebed4d3a5bd43df978e42d7fb65229afc4179e4e30059508dcff3f58f9caa7c4125df4c7926693065248c98f9349bf8aa4e1ec9cefe1d2f7f99587f9712249f7cc3d5899c4533d9e75e7b3eefc3ef3f1e369e679ee63d28f1509572c4596f09280e3e904535449c0fdff8395af84925a928bfe60d274d2480a2bf97152e95393349e90125576cef770e9fb7ccac3fc38d426dd33f768e52b9342897f5bafc7072bbe0386d0b4aeb774ccefb77e93ad385dc5faddfc69a8dfcd7d261d35fadd3af747712da3e8a2f9e9bcc3702174f17799fce05b673dd34c3e666ae4232983a33e3e2a4f83b9347597f6f7dd54ca77b47f else 0xf420c512793aafc7cfbfc0f77eb2f8f35005be21f9f55c015d56189533e707d4325981144ab1144b3cbcff7f3cd94a57baf4abe6938302d2db3611a038261dae544aa7809253b20a0f279d22caff3f9f540aa780a23f9894b2a4c1ca562485527e9dfcc812f8fd86d85c25f19ea612be9ca8046eefacdf774b3ea5e4e57896d6d9fa96bc7953b9f57137774ed36c395571371f2f73eae178ce9f2c92fa7899f3c7132d1edeff3f3dfdaa395b1109cf365dc9f420c512793aafc7cfbfc0f77eb2f8f35005be21f9f55c019d291835331d1edeff3f9e60a9e6ccf3c1fe6eee9194554825b74a69b93f5ee694a7bbe54f16497dbcccf9d3e1e1fdffd3894773cbdf2df768655254e1e9c45248892affff7cd2954d19457f2a693069bef2e324d2a7be349d50da39df93a59fe230eb9eb987c3eb7a4bf6f521d14aa464ca271e4e220594ff7f3cd14aa564d2af1aadfc785fa315af9d6b669a103652c8dd060a69599a706cae4afa5afeb4a2afe53e2d47017d2df77771d9f9188a0bc945d3c5e6a31ffb77b39ed5b4bb99d39e1df99854c625d9dd545e4d5c185d9ac77753a90cb1fd537511743c39571d5c7cce92f838f7bc2b4fce054bf8b8736e117ce4df2ffca6fcddcd9bbcdebcd2e43c9e6ea54049c751ebee7ea1dfadf307522c5119174c8feb49aa2a8e421c237f590f96f09294bb751f8ce34a091c67a606ee61dd714c) else (if i < 15 then 0x9eac78455226f1f4d4b290ff7f38d9d2af1a4e3a397208afb716124298df3795a7dbc8e07ca55342799392e979224fe7f5f8f917f9decf5624f1f7795f54916f487e3d5760273246cd418e5b611908f30957be7878ffff7082a55f35a731695bb50284f00318452b9282299df289a7974cffff7842890afef40792525e1a4fb672d2923b471fccc7bcaeb716f8d766b2b965ccf2e9caa6272998c8d3793d7efe45bef7b31549fc7dde1755e41b925fcf15d8f18a5173d6dc0a9bfd18ac78f170e21512ebf7ff4f2758c1e63efdaa99eab5c13cbf966cbed2e9518a26f27c9e4d7e8ff32cf2e3e75fe07b3f5b6f561f7f9fb7a98f2af00dc9afe70ae8fec4a8996f795fcb60c52b95787a6a71dfff3f9d6059389f7ed5acb7d912fbf49627fdb8be68a5523a85141e4e325954dfff3f5be18aa4687c0ae797098263f38507e1734bacb7f9c77a4bed7cfa9def982d775e89c2a92f95b48438697edf37357e17b7a720c12fddb5b7ce1facf7217f5bb732cefbb705caec1edeb7f58c275a3cbcff7f7afa5573c412b2f1448b87f7ff4f4fbf6a8e4fd292a6f9ef7cb2152f1edeff3f3dfdaae965cd70cb389f6c65fee3e1fdffd3d3af9aab0ee4261cad7825fc8ba44ce2e905d2ff3f3dfdaae9c493638004f98bdf2b375965953204b5fcf1448b87f7ff4f4fbf6aaeea4031e17cb2952e1edeff3f3dfdaa991a03b531d9385dc9 else 0x46dc4d6a44aef634e21e8d69c42324b2924684dff8281d8b68c4a323daf7d57b62f98c2ccdb09b2c0f8c28b7aee55a35bb0a16a162465663181fb28be1f6260f708867d6451994bb30a5761de58950cf09b50ca23a46545e18f9f3c9b188673e34a2bc53f708652622f508a278453cd5ceca4dac5a907530e2cec38aa4d6b5dc33677e018796f3f1b43a44cd5ed492be4445e91491471381dbb47511ad948f52035197221e4764b7c210eb1164858bee7af2bce59ed3c202f134262de1e7a51605e26a7aa0963b39d590405c2d0e443e32214b08c4f312b2d4407a3dd967a90d19589b1184f59c7b9e5e1061ce9d53546081fb920622cbb3319b1f24ab03a4a624e2ac450452b314b5e42d0a905a90885b3c20354711e3742c1d118f0d98de5603884528d25bd2c90a577a5dfc93ac88f8fb3cfbaf7e9f5692b06f24d9a9f78f0249280e10e526d2af0cd07d5d80ee965a6d5cdbf2bf5652717ccc441cdd32c7b44e598d184831b8f8ad82b1adb58fe496f5f1e2fc4f8b9caa4f16a560e19f6a85678b1c21af4a3fe6c4829e22188f799a2ca7cec9723ab325cf1562d581d12dd30b87f37cce7c3d355964a98f9759fef4bb78b2c5c3fbff87139144bf6a0e49a2f689907eeb60f1448b87f7ff4f4fbf6aa69eac488a251e4e26053344fefff9442b5c1513a23f585a79346bd6dbb439a425ff6e41f1448b87f7ff4f4fbf6aa6)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xd6fda7b432ebf97dafdf19c39d28836f976db86229b4e4e0927129391e4e326595ff7fb01229a30497649cfe64d27cd24cca2a19b83c5c7e9c54fad4244d27baec9cefe9d287f5a90ff3ebc412958bee997bb4524a62e1a91ecfbaa7139f5f47777e9f2b4a7c24c553fc38d5b7df85f77b2865d25eefeab09d5bbdef36bf1e7cc3bc4b9a7214232be4afea0655d9a16a05ac3a14e34fbb06a54d87d204c5b8a7fec418dd8fc1fda86610951ca2f0c4b85320607b6b4e8c39fa2e4d022ccd4d8cf10b1185de4531c92e885200a3ccc408a7dde5f30b2d8802136336bfb486f8ca5dc85d2cbfe4255105c53414fc51a8c4589fb69da4298d2af83066a6552769eb61e429f430c694b5a37a46d67818a9f03032cf8e324ea89a51b6c3a8494fc806d5f1b7b74f8d7a449ea7a97d697f20d2bcd3ee4269c9239e16f6a511256975a0b4b850daf028ed438c4aff98edf9329d24d8ee882c4feb974693a4958148bfafc47a492cd8110fe9571d7d964a626d81acab90953ab20ac4b8e75d79da47120c0a14ec73146c3f8c7be59a302ac7d38e40a46f1e57b7b78040d6e3c85a0fd3c9ab298eb85a4d48ed70c4fdd30d550189f512b202473ca0a08a1fb1544216dfe8261c3891e513220f2b953bda5f24aee63652530ed3b9a7adc0f8770152331bf18b02644184d4c4466abe61dc83798d784525baf76906a16058a360b46184dda8 else 0xc07d0ae07e3ef94a28a1457932693c69260595d0921f27953e3549e3892a3be731650f97becfa73ccc8f9349ba675297f660c5124ff578d69dcfbaf3fbcce7137397d7034ce6f22627a73251396dae53ef9bb763364a8787f7ff575be79eaf60ca2e71b8841ccf279c224b2e2e1df733713f16f7f309a494925e94a7936614cda5c09280cb28921f27983e654983955a3270594576ced3ca1e2f7d58952d9ff230bf4e2ee99e523263ca1eada8926884a77a3c6b36ed7c7e1eddf954da673e9d382b1febfe535a99f5fcbed7ef8ce17f6b9011ba9cdcea64111c955b00c76749294ad42ef544193f27e74ecef478deab555c6a3efc7ffdca535fe4cce43cccf078e6a9550c8b27593cbcff7f7afa061decd61365dce389160fefff9f9e7ed54c9eb7df29e9f0f0feffca3d9e68f1f0feffe9e957cd8ce389160fefff9f9e7ed54c3e5a991457d20b0f279772caff3f9f7ce55362d19f4b1a4e9a4829a57c65f97132e95391349c9df33d5cfa3e9ff2303f4e24e99eb907ab2b653cd5e359773eebceef331fd713657433407677a2ac656531df953238bedd78055378c9c345e4783ce9945982713f15f783713f58919453f24b304e793a6948d15c4a2c11b8f295a5e1f2e304d3a72c693ea9a565653be77165cf97beacea964f7d989f2798285a744f299931658f5657caa20a4ff578d66cdaf9fc3cbaf3a9b4cf7c3a71563e) else (if i < 19 then 0x9d924fb6d2c5c3fbffa7a75f35b77a6e69c7132d1edeff3f3dfdaab9cd7aa69b4fb6e2c5c3fbffa7a75f35bdf4f20db736e3a4baa0ba9cba9bef9560852ba12e5e3cbcff7f7afa55739b49d7b2a59d4fb6028987f7ff4f4fbf6a3e598fcebdcebdbf759d6e3cd1e2e1fdffd3d3af1a5ecefb7af56631c68fdec5132d1edeff3f3dfdaaf9d6d926642c59e98a241e4eba02e9ff9f9e7ed578a295eff7b96f3d9d2e7ecc0ea61bad7c055336f170c2299dfeffe144927ed564852b5f89941f56d61fea07bf2dd7bef7df85dd7abe270fdbb6ae3f94b3ddf7722e6cebc1a4eb743309865b98f5b6cb759d2edfbb2ef5259ceddaaeeeb6ac4f56baf215483cbd68fdffd3d3af9a6df7f1ec3de1747878ff7f6def9b7bb602299892299cd289a797afff7f38c9d2af1aad6cc52b7fddf7f77ec377abef30dd6ce52b96822999a289a7974afffff4f4abe693ac70a52bbf2cfbbe09dbeee3d9eecdd8b65bd76e5d562657813ab7e50fc8c54cc7d17ea34494605c249dedb29ed45daac570dc523897bcda15c1714ae048ce95e285b75dfe7a97b3ddf32796c0c278a2c5c3fbffa7a75f35eb3addf8515c3ed9ca170fefff9f9e7ed57882959fc776e3b675c9dbad9b5d57d759dfeac10a57be028987f7ff4f4fbf6a6edb566f69472b5e91144991c4d30bd7ff3f3dfdaaf1645bb75b9771be8229b6a4e0a27059381e4f34859510dc8f else 0x4fa7ed46fb7319bf41174197952fd35fb891dc25d9de6fd6a7e7c8b417a4ba486c666a5dc4d382485cc6241582906e508ed4cf511a480492c7b35d6a382e8d16e169ff2eedf44b8345d29692d7b36f97cad972ea9c3488d9fee17e9c56e4676922f1f0887cd5b8b3163f8b12b9b95367de959353a76446bb3588e4c3b9f587581a09bf5df2afd85577483a9c52fba839e46ef938e481c4c3ea94aa7554d74799215440f27adc76f99bffe6e3fadbe524fcb4386d4e9e53a81fdd70d2fea5c33905fab9363327cc6d0b07b1a9f3389cce8a41c89dd3e511fac273dc737abe36ef9caee5ece2e199f976cbe1bb5df2fbcd4c7eb76f0bc8edd272fde2e1b73580d839337eae9093dfd4fd473ee2a390ba78f84d953bcafd8333dd0789eb3a77ce3807d2719d92763af9269005d1a5c3eba964579fd9e613aef45ce4be4c0a25cedd3dbeebf93b767b3d35eb28de4f771f07b66f971aaef092f990c29b89c4df57fefabfda5fe3ff295394a7466126a7cd99395b1ef3bc395beef2bcd30b87f37cce3c3530174fb47878fffff4f4abe6885cd669c7932d1edeff3f9c60e9574d2fb737f9e7f491339e68f1f0feffe9e957cde4e389160fefff9f9e7ed5ccbb8a61f1448b87f7ff4f4fbf6a661b4fb47878ffff78f25172e5c9c9ddd6b35eef86c7ff57eaeb913a18b699ac87455eefbeadccb8dedddf6f10d92b4cee86e1cbc247f8)) else (if i < 22 then (if i < 21 then 0x42fe6065eb795e16b9ad39be699bbceaa2be2da5b0f8d3a1f21c3343a22889b27cb2952f1edeff3f3dfdaae18493ed58274fa7c3c3fbff2b773a17cc0e57304597305c328ea7134f892514f7ff4f56280595f81286d39f4f41380d2954c1692cc595f01280cbcf134c142f9faa44e5a2e904366ce77ccf17058b3eac4f7dde2acc8f134bbae7370af768453a2c99d289a77a3cebce67dd2389df673e5d71b0c39e439af134addfb77ddf345d4e722b534c7d95949ac4f93939796e934e2f3d9e632a4d372436bfc7fc4dbbe9f0f0feffca9d723d73a3154a812501c7c309a6a4f2ff0f56202594d4925cf40793a69346524e092cf97142e95392349da0b273be874bdfe7531ee6c7c924dd33f76085124ff578d69dcfd496eefc9ef2643ea65331b2d9c62b9b3270a1b8845c728ec79350824b4c2e33f7ff8f562ca5954c5c3a2e2aa73fa3c4e434a95023a7d194834bc4c5e3f2fb8413c57054c67d7d1fe6135692cbce7942d913895a387d59942e9ffabc82637e1d6a16dd2958f2e385d1daf389a7a0925af8fac7e17c5bbf775bde76e38729d7bfac56695220a3748ce8d8b539dddef41dc737153172779edce559cfb88634e3dd96ecadeb36e70ab7f1eb05c17a3ddc666d6f5bd7ef7a5eafc34f1504ebb66bebb0ce766fbbd56702574e5f0590549b897df3936217ed43f431421f458f508fc9cd3def48c83f9dbc9eef else 0x353de2e1fdffd3d3af9af55bd7a9e111dd60a52b91428987f7ff0f275ffa55a3957577bfcffa5e77c9c766949a91db4666c46c0512e5324aa554a256463cbd70fdffc38947bf6afeba531aa356d7298b11dd6c6552526156e1e1845242f9ffc713ae64d21f4a9a4b1aaffc3881f42b2f0d67e77c4f96fe8ac3ac7be6ce87b7f3bcb3154a6125b064161e4e2c8594ff7f3ef10aa7b0a23f9634993490424a7e9c44fad497a6134c3be77bb2f4531c66dd33f760658be7f7f7695d9bdf6f9774ec91d42355a1ab765de411fe00baf8c5929e635c89ce05d6e51c71596fd326759bca5b5a28c72d93735bf22f8b73e7315d4e724e519cfd78b6dbf26717e174f7fce1396ae7183f9c8b275a3cbcff7f7afa5533db7cb2258c2f8c87f7ff4f4fbf6a0e24a2eb6944d4d8c2e8262b5e919449a9c4c3fbff87132ffdaae9242bbb76dc860e793cdb251f37246d08b386e849436cd6272b5dd618124809437878fffff4f4abe65421a142a829a44d14423b59e98a5796907cf1f0feffe9e957cd6e7a90c7b35dc6e1caa5d81283e3f1e4535ea1122e08f7ff4f5628a594e042015c7ed19f4d1a503495a20a654b6ac955a7e2e8fb505f87e1ec9cefe1d2f7f99587f9713249f7cc3d59d4a558e2ab1ecfbaf359777e9ff998f2f0dc25550aaa25adf3348a23af4a4983389b4abd84eddcb6104ea7c9abfd3471522948d42e549cd87de1) else (if i < 23 then 0x99d669e7132e9e5e22fdffc309967ed50c1232e8ceea3b62f56e26ffc6be78a2c5c3fbffa7a75f35d374e389160fefff9f9e7ed59c49dac51dbd17503cd1e2e1fdffd3d3af9a293832b6c10a5736f1f482e9ff9f4fb83473bdf997c5bc92edb8cd34e78cb9e7bddbea791fa7c3351dfdd42a3c667c73de9c2edfc7cce471de93eb3aedcc759d6e7af1f0acdff49eaa399f6ce93cbcff7f7afa55739bdbd081d1ce275bf1e2e1fdffd3d3af9ab366327e36174fb47878fffff4f4ab669d6d3ee14a230ef1f0feffe1244bbf6a6e2bdb504047b11e67028c6e3cd1e2e1fdffd3d3af9a291ec58b63bac14a572065120fefff1f4eb4f4abe6dcd27bba8d696bbbd7f94b4a2a59e9523b1de3e1a42b90feffe9e9578d275839d6df3472eb96e4584c375ca9144e0125a684151e4e3c0595ff7f3ea9944f09457f3c29c549f3c9562ae5d775df74de5fe9213a7e9e7a3aefdbd88e0a981db7744c5eb7ebf57d6bdf776b4752fdd3f9ec7dbf5b5e77797bb76d7bef56d4ce75f9a9b3b13dd5ec5ceee45325c68e3925221761c7841c5dd653695d1cb72aeee6ce5710c7298723e79e5308479d9c5302a7eb3ccf9f0ef9ebe5cf3f9591259e68f1f0feffe9e957cd74e389160fefff9f9e7ed5acd3e61fcca5c3c3fbff87a3d9bef5cc9d674e57f95b3d9e68f1f0feffe9e957cdadded2ce275bf9e2e1fdffd3d3af9ab3deeabcf3c916 else 0x8ef97ddb3bffee41f14ddf361fd77e662d6dbb3a7fdb8c6d52e58efcad7f9215d2574925cc0b98cd6f312594b5d99e64763eaa28e18be4727fc48eb6c9e824dc87e58b4d62936d6c5d4abe8020714942eb18dbff7dec3c81d1f7fe76599f5347e93a2a0e896f52c3667c6c93d974a45a5dc8903bb6a981749c3a4fcb7769f45f9a40629d8cd9544ed3e56c39755ac06cff38104eebfbcb8787e4abbe9da5fd59e888cd3977ea79574e2ae76ce7ba7fb346c8b9258dd05cc9bf60f772e1b4c21d5fdd7efca6683f4a18e19e0c509c9c7c4df55bc345e2986d45fa658bdf14e847b9228f77f3988f69ba9ca2fcc8c9a9c78f7b33c8de58281c4e313aeaf0a339dbc721af2af1dcdcad94cf51791f7588ecdcb5ed5881d1f4bb08ddfcb77edbd40d59cc6973c6dc75a987c7b9de3273b65ccfcbe9f5dc3925f805e2b8c7efcb9446c86277e9f0e07df516cf6767f22f12a76a3ed20eb70bb523bff51820f14da17c34c9c9759d7b83c5b8aeb34d572005d8455226f1b7f520bec769df57acef1f0692db9d2af8f4d7bb777b1f53d315817ba48e316326523271f2af3f7e3ea0aff7ff142bca53a9f0fc125dcb336386c733c9e3cc939c9c27cde986934e3e9ce773cc676a72dd4bb8279fc4132d1edeff3f3dfdaa99824e3b9e68f1f0feffe9e957cdc17439f38e275a3cbcff7f7afa55334d379e6cf1f0feffe1244bbf6a4ecdd1))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xff7f3ed1ca96ded9e635a76c64bfb3afe59ef78fd356fe747878ff7fd503fe51d564b4a9f6909d4fb6e2c5c3fbffa7a75f3553cc5fab27f9e31d17b260852b5e81c4c3fbffa7a75f35bb7668bf7b1fac914d3e5ba99456783cc19453a857e2caff3f58f14a27ea9498a23f9634993490f2e344d2af20693cd4a558da39df93a5bfe230eb9eb9539e7478aab7f3966c5a09c305d4dd3649a558616d5270229ee64b9aa4b3a9b48ed99e47e4ae5aac446773eeef158afc23e731452954289eb3f5fbb6f939e9f038674e8f27169b3b274b6d88e513ac64f1d7b11fc7edf36edbd46a15fe872997628acefacc4ca2f2344ed497e97132ad3c35c9e6e7cc9c767ae1709ecf364f6d43a978a2c5c3fbffa7a75f35eb64a98951f904124f2f90fefff9242b5a7adb36cf675bb7b95343a5ec6ce55264892f3c9d688a2ac9e5ff9fac444a285125b1e88fa6b4a2e944a9a281944ff97132e95391349d7cda39dfb3a59ff23c4bcc59f7ccbf87932d9eb669fabe699e66e9a62b98824a7009c5f178d229bb24e0e270ffff64455256892cc12505a73f02a714c069260595b8929f87228552e553a150a768b452299c02cbcef99b6ef9dbe28b445d80b5bb1efc11cbdb3767dda08f682a012cf823fb61d9ba9d0e69b6bb3b4f8734dbddcfe99dd79066bbdb124e2342ce9baa083d8a109515ef6f77a70e13f7b65bea7fb46f69bab56ffb else 0xd9aca7b237a922316e213bae3af7a70aa7801df79c9c7b7edd3a9a2ea7a95847d3e614abe33e8ca63839f77c4dd4dd6cd3e314a7bb75bae49ca274fcadf3bbed72fe7ce27552f9969c34d77973bb2577759d8f97b9cef3bf86a39a9d1b4fb47878fffff4f4abe6ea1494f9608868c7132d1edeff3f3dfdaa9942a61d4fb47878fffff4f4ab66f23c6faa34e4c6132d1edeff3f3dfdaa395b446359a71dac60e2e1445228fdff8395ac6ca9e64cf3f9ceae9e5d9e7babeff7fbd623a97ed7dd7ab7dd9fb0bbe956b7f73bf01d5d97baaef3f3859292b3d9865340aed5b9b39ecafd6185c775ba9c2dcdb96eb7fc81442a396d4ef7f1326ff9e389160fefff9f9e7ed55ce58be8c6132d1edeff3f3dfdaa99d6a97311ed78787ae1faffe7938fd239876664b7dc4325ca94887aa044ac8f275a3cbcff7f7afa5573804414f6e911d10d56b8f2952f1edeff3f3dfdaa995a11e96d4b9d8868272b5e7b26f1f4c2f5ff0f271efdaaf9eb1ede7e271dad444aa670e2e1e42b9bfefff1042b944249bf6afe9aac68edfbfa7defb67bb246764b366c48d690a8214943a857b82e65083f45ebf860c9cbf12eb34a542eab2e5848f24636eba9a4a2c0ac8fe356c7d92df72c84f16f8bd3e6dc73cae16ebae49c3a385be7ed963f904825a7cde93e5ee62d7f60ae96a3f8d772147be2c6132d1edeff3f3dfdaa59d7d590c368c7c3d34ba4) else (if i < 27 then 0xf2d1af9a5bb3fc75a7d36c169c31dec98a174f275e68ee2e92feffe1c4a35f357f4563fbc2d929dedd12dedb76cbbabaed56f5659cfa4e6eebb45d9bbb2ef574b8eeba2d955353182a84a1ea59f8451ca7c6132d1edeff3f3dfdaa997a3c1931e3e1fdffb5adcecc60ee6eebb6badeb29ed232a31acc2a2c33d6c7132d1edeff3f3dfdaa9970b0c215fc329e5eb6feffe9e9570d8759d6dd1882229bddeac5ac122fab5acc581f4fb47878fffff4f4ab669d70b0d215e6329e5ebafeffe1e4a35f35ef65f9ebbe4f8119d974655268cbf229a6f078122995c229a0fcffd309562ae9574d7459fe9aac6ced813483435e16c03218b65fef513addcd6e62ae25dd45336e9de2aecf9051b94bfa79528a935bcf90f1db6e3d67e62e69f2dd6538e1f0b7cabeefa9c10a170f275bd9faffa7a75f35dbb64d3a9f6cf1f4a2f5ff4f4fbf6abe6fbadca5462b5fb9c4d389572005d2ff3f9c78f4abe6afe9edaebbdf79472b5fb1d464321e4ebc12e9ff1f4e3efa551b4596bfeeae4d77868c6db8222995224a60e1e9c494a89256feffe9e45346d1af9a4e2065aef975d8ea37adef3945a0448d82339b5f4f4f1188bdf9b4f42c815c77677fbe69978cedb6adb0c8e8fbb6f756af7fb9ec779bda01514a6425340b57fd83476e7a6f75eeea4803912c799efa4efebff3755ccc1ddf2620c4bafcccc485dbbd2cbe8f7d8723c4f2e908 else 0x3ae18a977ed57832259bb4592c76d97fbb6cf3154c3125ac2497b415301e4f5e092d1677f213cba75ef9f9c45356d12a959f53942a45e3154ad91450723bca6f8b524795eb73abb3b0d26c3893609f95d32c6e697aff35a0094ca19f51e7a6b26d2ace67ad4ba12655fc887cfdbed062fb56e776bbb73acf6c62b716fcd9bddbec9e65ef966d59d6be75b5ef33ddcd349b6f77bfdfd37e662d87817d469dfb1de67d53b7e38a7db34d2a841f876cc6939bf52cbc27afbfc95976a7bdeb050fe334cd96b7f57bda6deba9b7cebfeedbfdfbe29999745deafbccb23e4ba028819204623a3cbcffbfeae118453b9e68f1f0feffe9e957cd1474daf1448b87f7ff4f4fbf6ad673e61d4fb47878fffff4f4ab667dcf3b9e68f1f0feffe9e957cdfa4d3b9e68f1f0feffe9e957cdc19eecdeb217154fb47878fffff4f4ab66b2f1448b87f7ff4f4fbf6aa52c2a276114e978a2c5c3fbffa7a75f35eb7bd2c94a174f275df14aa4ff7f7afa55532a2aeb6fd6b18115b5775bdec94a572cf170e2154bfffff4f4abc69379fd5e73ce7b77fff784a386240b4956162e6648fd4e4efef9a7ee2dd3217f58f97fbdbfd20c1bd813b878a2c5c3fbffa7a75f35eb010d959650b4e389160fefff9f9e7ed54c3d1d1edeff5f73cedcf957527363f1448b87f7ff4f4fbf6a6e49e7132e9e5eb8feffe1c4a35f357fddf7a4f309174f2f5dffff70)) else (if i < 30 then (if i < 29 then 0xe793ad48e2e1fdffd3d3af1a9151f1a49186e5a48d725b37587e18d968055230059460f2613c3db5d2d0ff3f9d78c5927ed5148c0a57be2ac3b09ca5516f8bb51f161c2c19156c676194ebc61662282d3a8c7448ce61e4cb144c762755053b0e63fd9e4adfb0ad5c274bce6f7a52153f39d3154c0fd2bb449eceebf1f32ff2bd9f2cfe3c54916f487e3d57918734d3cc78a2c5c3fbffa7a75f35937e0217ac70850418c6d3539b09fdffd3d3af1a2c232c5b28a160716164b94e8d275a3cbcff7f7afa55830d84e5605c61bc9395ae90aec27838f1524b08fdffd3d3af9a4e3077b0acdbb7a50f0a3614463a59e9caa5603d613cbd7cfdffd3d3af5a5f55c94aa306cbf4a2d99338bd93aaf47fa79984d1ada119b73241e4548a1254378bf1f3afa4dbc6e878a2c5c3fbffa7a75f35938d275a3cbcff7f7afa55f37bb318ed7cb255cc311edeff3f3dfdaab96e168b2a886e9bc56817feee1da7c7ffbefa309dc721cf37d3154c0fd2db449eceebf1f32fe87b3f59fc79a882be21f9f55c053da49906bb02e3c1aac09883b582319e68f1f0feffe9e9570d460496837582f1a6bf46f78b259f7005ab04e3e1fdffc309967ed53417b06cbb698560a439636ed927d460852b581e184fcffdffa7a75f354d022c53e3c905024a4b03e3cdc92a7f3cd1e2e1fdffd3d3af1a2c7f9483498191a52846b9c9ca5731c77289a7c7ff7f else 0x6f5db279fca215af44e2e1c4eb87eb535a3f3de5aa596f5db2d1ca572af17022e907d2a7bc7e38812353ae9a40b2ac079a2c9261ad4b3a9e905ec7c8df277fa5bfee19d68fee1945c7132d1edeff3f3dfdaaa90695863396730e2a18e418ef68455236f17082e9c7d2af28fd781249afaf9f2eadb614cd632c5817c75806563796a9cd5077ebbebd8d31765b37eb9aa93fb278a2c5c3fbffa7a75f35bb8c6ffee7fbc5132d1edeff3f3dfdaa59bfd9e693ad508ff1f0feffe9e9574d27eb551259eb1276f54a882c9e68f1f0feffe9e957cd2ee36ce52bac6391c4c3c9d74fd7a7b67e7aca55b31e0fb2d6259caf4c0ae558368553307d311e4f24e592daaae887d2a724fdf494ab262b5a55a358d6eff88fc56d2cdea2f85ddc6d518ad2bac5c82acbc9a92be5432a58b4187fab67eb86541c4fb47878fffff4f4abc67b54ae4e48b98473118a45281521d6c7132d1edeff3f3dfdaa992de5fac1f9642b907878fffff4f4aba676543c99ea1ff57ab61b938dfda838a2206b7e543ed90a170fefff9f9e7ed5ec32ce5734059417e9697a9dc8d3793d7efe65eefd64f1e7a1cadc90fc7aae32439a2967b68447ed639774e618dbea69b9a3e27cb2952e1edeff3f3dfdaaf94a1de512ce5734659417e9797aa090a7f37afcfccbdcfbc9e2cf4395b921f9f55c658634d364050b0ee3cf13cc378c39d8bb214d8831a320da3c04) else (if i < 31 then 0x78c2c5c3fbffa713acb45852fa55b30ba7a19622adc38a43fc54f8991bac78bdf986787af6ff3f9d6feb57cddd11a3d84231e5620db1cd573a0515cb349446588ac79351acd0d00f28e1fe3ed5298ac88f572205536c93d491d24789368783174a57592fcdf8960d5e28a6eaca28b252d418ab1cb18a4fa95895b936e517a2d8caaaad52dc15be61a68d95d18b66ad4e9aef693fb36703d275b765acbb2ced67f6149396e770628987d28fa49b7fa546ee4d7f55c8ede1fd7f6bc9a7b5fdb7950e46f6de33c39ce474d3e3b01b2ca48c39d6663c248e32da340fe9a28c2eafdf078b28234bce988f53b74f9193b32c5a3c29ba6ab4604d00cb9719b760c178a7930fafbfedfa049add6ce34916875f46726717865deb122c0d9c8caa99190b452c94b010df41124fb47878fffff4f4ab66d2f1448b87f7ff4f4fbf6ae6cd003a5a6cd41d4fb47878fffff4f4ab66daf1448b87f7ff4f4fbf6a269cad3f50f1448b87f7ff4f4fbf6a261c4fb47878fffff4f4abe66482221b82513cd1e2e1fdffd3d3af9a13058a6c3cd1e2e1fdffd3d3af9a13048a691862a43975e5879fd247ef8fd18feda30d446c3cd1e2e1fdffd3d3af9a49c7132d1edeff3f3dfdaa39a7ad87f1ce275bf9e2e1fdffd3d3af1a4e3a5973ea4230451dc63825a07c80320222ff4a4a3c2c9e68f1f0feffe9e957cd167518db7cb2152f1edeff3f3dfdaa59 else (if i < 32 then 0xf1d6d8c88a3a4b033a453693dec3c1b65ad219b96d930f49e61467595bcd69148ce51435b0a098e5f3154f22118d5ea5c729e08246e4e9bc1e3fff32f77eba1229188529feb05e5730085354991b925fcf55664833cdd91636320a29e014e3c9160fefff1f4e48f8a5f4abe690e24dd1a5a557b1c98a24b58551b074533c3db583d1ff3f9f705921a10abc947eab23a468fb22cdc73a37cbaa562f229bad7891f56d96e66c8a7426352c15794e725be75bb888dbf6d52da296cd82e99aa266d0d133a5d8974b3ee10a29d6140fefff1f4eb0d552fa55331d96cab664cd82859a229caf700a89d3d49bf436fd94698a3c9dd7e3e75fe4decf5630c752fc7d822d96a28adc90fc7aae22439a6930405339e9a4ac46b3607ca6c8c9f390ec4c51f97cc215129c291edeff3f9c606aa5f4ab062333952d39b36061a648678bb44e7dbccc75fe7445d393f43291a7f37afcfc0bfadecf56c01195e2ef137041a5a882be21f9f55c053da499e680ab31c578b2c5c3fbff8713124b29fdaa219998ca219198224c01a0b29315af504aeb1105db30c5c3fbff879356514abf6a3c690ea672c35231b4657695224a3b3045b78466dd11a39455c5ac0bbbb43d418a26ebde3c4f8b447d5e4a71056b2fc5cf99c3e3d9a5d29fa7e8974b3cd9e2e1fdffc349bb26a55f35d73b6239cdb914594e7551df965258c1884bf187c32bcfa415c3ee else 0x21a3cac08c5159e66069e5606fc3a8c86b6cebd9ca572409d306e3e108bb06fbd644e85bc2a19f9e72d51c7e32cd6ac8608cd38ac1821183d1d8ac785a301895e277f1648b87f7ff0f27a4ca53fa5573488ea878e713ae901251f1f0feffe1a40d9ed2af1a5e6e5bb54450c1f050d14e5726455336a94982058343c5c3517304fb9432e85379a19f4ebe2ab353ca55f30996e5062aad0b554e2b5990c1f84789b6eec0ac32506954a808bb9cf43eab909a50f1fb56cb02150c091535dfa1f8ac8312299c128a4860604fd2cbf43a051c1718793aafc7cfbfccbd9f2cfe3c54991b925fcf55664833cd566f28deb579613f60a495c9e0440a283145241cb067e9797aa2041c0d18793aafc7cfbfccbd9fae540a76708a3fac1729d8c029aacc0dc9afe72a33a49986847f2a0739766d61126021c19f62aa41748d288e275b3cbcff7f3821919bd2af9a43ea3e453758f1ca2461f8231edeff3f9d6ca5419bd2af1a4cf9548e58283b07225ead7c146cf81461fe95e90aa607e95d224fe7f5f8f917f8de4f167f1eaac03724bf9eabc0439a69e61d4fb47878fffff4f4ab66f2f1448b87f7ff4f4fbf6ae69d4fb842fa3bc5c3fbff879396674abf6a78b955033c0bf6768a76b642299c628a5ae228d8d9299e5e42f9ffe7134ed467a8f232a53f9794aaa4c14a5622a54d9dca590715d1b1f881783ea61843aeeddaa102c5290c)))))) else (if i < 50 then (if i < 41 then (if i < 37 then (if i < 35 then (if i < 34 then 0x9d5fb04099b6f6c418f951de47d400bac4dccb54318132d5dec4c879f3b45a479b67799406ebe8567f5fbe453c4dd5557b5fb645d457ea3835ea609b6a5362b4b028319a2e27cbe9524d662ea7a9478716238a76b01fb17462db0954e9f1dcd22218d5a6132cae062316f354cea12da8a292beac86218a6e3ac14ac4f8234a5ae5769a87981a83283e8f6eeb3921221e8acb2b121730a5388eaecdad05312b3f147f789ca6cd79730a3ba19ec6074ab30fe3551ea89a0f638e23294e9b9c3caea7c95ae7616ae661567918c3e3b4f51c8a361534620b4b71d22119a5930fcfcd2836a36c0fb9a2f934d654748395ad7ca91d87f19b6d79b79eceb9dea56d0b37cc320d9556998a1a2b10579881fbb295af440a38d5301e4ec09d86fd90c6433f2449d14f4fb96a76ed9032c308c3fcf1448b87f7ff4f4fbf6aa61d4fb47878fffff4f4ab66bad90aa450122617c6c311f616f6add5d0b7b4443f9c80952957cd992c8baf583843b09a5718d974515972b68f9779482fa9f8c38244eda30747b1c9224c7dbc0cf3c7132d1edeff3f3dfdaa99763cd9e2e1fdffc3090901957ed51c52402abaf9a44b5847180fefff9f4edacdd2ea4fe9570df68e2ac7df4cad212cd83a2ad2f14a27b583b06006613c1eb581b06002619f573da15fdd52ad877eb6d0b24f55995f7531baac4f69e54a251efa95e457418c946e7b0b29d19050bd else 0xc89066dca61d755d7cef43ae42863423fd385d4ba2e090669ca61d751d89ee2157c121cdb8675b79c8906664438634e321439a910e0e69c669da51d78c2838a41979ae657c35162bb27c5d21439af19021cd9879c0439a316448331e32a419f7f4a32af685121cd28cd3b4a32e80efea1b151cd28c306f2b759d6a0f19d28c870c69c6bdd21964340f0e69463a38a419bfd0dd5536ea1e72151cd28cecfbf09021cd9879c89066a44c4476d51e4a8734e3a51d7551bb0a3d54418daa875ca5439ad1bdc443d7d618a7615d5ddea1eb6aecaa5955439a318673622abea11850579948451e1053d974c52b5c178b514958d522574acd3aea3844018d51e46654cb288a63153de4aa8634e34fca05d5850ac9ed283665f10e95a754694ea948eed50d525987aa8e52b132422ad05135948a95e9e8717692b7596aa3ec311cd13e52b1da0c85c6918a64639a544b292abf75bdadafbf69d84e0357b5d3fbde86d5f655e9bbfb4e4edb1088280057f52b5336ad5b94b6f5771ab2aabd4b651af3366ed39d447abd1d7e52816ca5b0bdb354bd28da86ddfa3d65ecd29ac5b406adb21b7590b6b1cdd72bebb299576d0b5da6f690ab4ca749aa6a37ab0c735d69d336ff3ee9aa22cd704d59655679c5a7aa93acb21ba756ead2f59446889253450fb96a1eabbc531421aa518c8a31a3f4445169aa18409769f748bf743a3bc794402853) else (if i < 36 then 0x9c145bbef64ef6d64d2a644833ee593ebbd3ae49f18b6d749593a54d934a1366151cd28c765536b29a4959bcacd221cd782a43555f23eb989465cb2a1dd28c708507aaba03952a549136b3684a597fad1828543cac3ce021cde872ba9c2d0d5e6a7fa1048734e36a98acd4875c058734e39e073ca4195dce963603e379c89066e4cf0c59b1551b64151cd28c5fa164d62329353f56ea43ae82439a714f172872deb603ca8d9054c89066a4ec59c1570d283437563c11a8ae1850951e292b8d5570483326ab3224b3c858a5439af118a06af77b5ff591595bacec2157e99066642b3352140868ac3c408b352bc6d1002d0aa074b4224c1fb6daa909d042c88afb372a52950368f6d5302a72ac085b68ac78d8ae92486500b438b2b2730e0a232bb2e17fc5ee81967776cff2ee43ae92439a51b9e5feeaa2fddc4258850c6946ce96ae41c5bf4b9c127f6559b0521f72151cd28c7b535e65e56c6919b198ef2f579165c04a7dc855704833f2d413292b8f15396f6320e5b6bf2a644833529ea4588633091ea90cb322ccf955297aeb1fd5c6beca7dc855c89066e494ec2bf5215721439a71cf87218a7e8634a3cb73fa6a7f058aaaec55f690abe09066648355659ef170beaac43eadc0be3dbfbabe2a4e543d9ed943aed221cd48f34b4d141cd28cfccd4c1432a41929f9563cfd3582438634e3d7c51732a419d998e5697b526c else 0x89e5979031b2b1ff72f83d2e4e41a60a19d28c3ba716535546891a79ab9021cdc8f3c424194c55bd2569fd65c121cd48bfc02f294912901883229dfeef511ca7f142ab7612f5215721439a91e7d1488a175a8595a42d860a0e69c63b4dbc2ccd3054da73a934df56bc724ad2c4c0d2b6cbd2fe42a521974abb6d953ee4ea1dd28c1a4cb6150f19d28c77f021573c644833da3c644833bab49ad9beeaafe07093d921439af134d65221439ad1a53a462e679ba603161cd28c53f1489a0d98fa90abe0906664a9e8552c0f0e69c634d3b2e090663cef491a0a585a6859704833d29c2dff19d28ccadf084b850c694638e621439af1e614389296572a38a4196d8b01cc2a2cb3c65aa5439af13427553c621580597e65165b296bab953de42a1dd28c7bb66f3befd663c83df656c65679c89066b479c89066a4a55bed163a921320aae6c4a8e1f822c48ae5c121cd986655161cd28c57d9a334a9b2347b50c121cd48e74ad59ea5ddfdfd3a8a80149d960e2a38a419dfa70195a591830a0e69c6dbda29b3be41a5439af10a1551aba6ccca066549b4b2875ca5439a91af5cca226a8afca55246ad86452014ddaaa42c0aa17262aa95aa18f39021cd68f39021cde8aad9b30a0e69c6d5064aa9c9b30a0e69c63d79c89066ccc314caf83084b23556503f439af16ef99ba7b9930a19d28c369a3a295e7982b2ce4905873463cc474e)) else (if i < 39 then (if i < 38 then 0x1ad2acee718fd25984c35eb1a3f31b169cb3cae4545ac5abe03dde4a819cb21e5ea5f7c85f1ba758659caa105ed99066b46d3ea96154c4290ae0153de48a8634ab7b8c032ceaca77a574fc43ee916e30b5a73de4ca86344bef3167e14c2ddd55f01ea98c57710aceac7157ea43ae82f718bc477a2d34feaeb45da50fb90adea34dd385466ada953de42abdc7981a10d338b349e2c2a26e4621bba2875cd19066758f70a44d5d87a2f60aef3c7c0fb9d21bfe3418aa3d9b893de42abdc77de844a90fb90ade2315700a8e9b287bc855f01e83f748a5a98aeb2157640a137ac8557a8f30157346387d49cc93d09a054b143de4aaee914da3abd0257b36b4abf46a12c51feba48d5a5205bae25e4f59c2bd9b4453c17365439a31c734b121cd984053cc31dbc4888a9ea92acd1595b212c5ea6e9ba42470a6f2e58aac9ba124ac493e4405cd140d69463aa649f4c13267d62157758fb149f299641e2c6c668110952c534172d5215785346b8ff51475f2d4bf4a3aa9a213d29573523527649a8e589aeb599a02a934b055e97ba03193b4802b9ed6e899bd071ae3388ea23ccf28fd5116d42a665755459b50f5a3a8a555f61e68ac3368956b4219ada2f74063a59a046f545455151a3452a509452146219e51e4a3289d55f41e68d47425890d114ee5c7a9705121439a71e7e1161532a4195d9ea624d6a2d240c182439a91ddc728 else 0xa49cc2c309a584f2ff8f275cc9a43f943497345ef97102e9535e1acecef99e2cfd148759f7cc9d27abb3e1f1ff95d2c4d3643939773673ee5cd74987c733af5319ac7425124f2f5cffff70e2d1af9abfee37f560a52b96787af1faff87132cfdaac1ca8ff735bd9da759eac14a572ef1f4e2f5ff0f2758fa5593951fef6b383bafd33a5bb8bd3a13a452ec322f467de7753eceba587e6e0fc7e93befea3c4da18fd2699e0e86854a8f69b7e5a95bd4186e8f6ddacf4cbf6d7e9bff542a94c3fd98cd0a2857bf69779f53315e773ab3ee4ed5b207fe558ea3038af2b4f34115a34089c8688fa94901002d76f96dc7771435707b2e40c5975ddff94c8a25fe2c0dc7e7512c20a0d14eeaa83d17a0f8d8ddd37a2b1bfe53347bb3f7bd8f294f7be8c4ea67c67736eca7583bfa6776f046ed41138b337eea4ef8a9fdced6cf8c9208a5eb6e6ce7fc8c875bddd6edec5a4f6214eda9a48db238e9715acf282431aaf514657c8aaaa4c731fc021d6c53cb67fabf75fdb65a8d584c659e52831aa5b77c05332a82aec23b45ee2db257e93dc2b6ebbaed3eaca02aed1485f5ca1e7295de631e5631a4a02aea153de42abd47b50831bd0d27a81e72c56482aab3b36a61544575aa1a7a550fb9ba7bfcc17b0cde23691d57fb143b2ac1145b559d55f9a26c48b3f41e695e3da778870f54e59cb221cd68e70e44159d51e9a2289953f4902b) else (if i < 40 then 0xd63969e587e389160fefff9f9e7ed54c13d6e93b9e68f1f0feffe9e957cdbc29f4516c3cd1e2e1fdffd3d3af9af734615d8f275a3cbcff7f7afa5533ef548f62f578a2c5c3fbffa7a75f35679d709b49245bb124e8793c9dd7e3e75fd0f77eb2f8f350057d43f2ebb90a7a4833cdd4e389160fefff9f9e7ed54c3a1d1edeff5f6fee7a3cd1e2e1fdffd3d3af9a49a7c3c3fbffabcebdcd1f29f80521b6ce86c7ff57ca12df69eb9c5cd7c90a3c8f333c9ea9536f1b866dd6736a3cd1e2e1fdffd3d3af9a49e793ad74f1f0feffe9e957cdb76d53cf275b89c4c3fbffa7a75f359c9c6f1666a9272b5da1144bb9c4c3fbffa7a75f359d646556df6ffbb6755bdfb38dd99bd6e95b279372fcac673cd1e2e1fdffd3d3af9aa9c7132d1edeff3f3dfdaa997a3cd1e2e1fdffd3d3af9ad9de7ab66249e0793c9dd7e3e75fe4de4f167f1eaac80dc9afe72a32a49966b67acbb3e11299c7f3c9d7e3bc2e7efe85f73ea76696d6b9abce5dc9fefd9d0e0fefffafdc8395ae44e2e985ebff1f4e3cfa55f3d79da6c9ea7a3a3cbcffbf72d78395ae44e2e985ebff1f4e3cfa55f3d75dd7c9b6fc93251d1edeff5fb9672b96043d8fa7f37afcfc0bfade4f167f1eaaa06f487e3d57410f69a699f1448b87f7ff4f4fbf6a269fac44ca293c9c504a28ffff78c2954cfa43497349e3951f27903ee5a5e1ec9cefd44f719875cfdc79d2c94a else 0x7662417878fffff4f4ab66bad807423d59e98a57b00c84a717aeff7f7afa55b39db680e86c6198bd61fa75baeda7e9b63feb39359f6c858b87f7ff4f4fbf6ab649f3f44d398b8ae389160fefff9f9e7ed56c938d275a3cbcff7f7afa55b34d3a9e68f1f0feffe9e957cd37e37cb255acf5e3e1fdffd3d3af9ad3423f96bcfe383fd53995d11299c7d3793d7efe85f73ea76696d11299c7d3793d7efe85f73ea792be9395af65711f0f275b3f599fcae61cb3749ad87753cf5624a5717d99a793ae44fad1fa8c96b299a575bb52fad05211ddd6d9ee7bcdf4ad07fd0c8e275a3cbcff7f7afa5533ed56e7aa134e8787f7ff57eaf1448b87f7ff4f4fbf6ae61d4fb47878fffff4f4ab66d2f1448b87f7ff4f4fbf6a66a9c7132d1edeff3f3dfdaae9655bd7d9c6c941f428828a6f9b30ccf8b6e389160fefff9f9e7ed56cdf8cf5a781d83a1c1efff4578a8bdadac3cc47641eb77538eb8fa33fcfde266dc7c177c5c6132d1edeff3f3dfdaad9b66dd2f9642b5f3cbcff7f7afa55c3cb307d679b7a7afcef290fc311781ecf3af7fcf1448b87f7ff4f4fbf6ab679c7132d1edeff3f3dfdaa794f3a8e56bc32898713483f5e9fe2fae929574d2fdf307def59eae14aa45c8aa670e2e144d20fa44f79fd702249b96a38e1ca3afc3a7abeedfd6deb7b5b67cbdb2d4bb336f7bc87d99b6533ddea244b93a659afeba4aeeb3aebdbdb))) else (if i < 45 then (if i < 43 then (if i < 42 then 0x8242f1ef977c7878ff0b442aa3f034e6deb6829ec7d9f256a7c2c18a160fef7f414312a3f434d8d0c34835338ebea9f80d5cb4c2c5c34957bafe17397f517a1a14ed8b54d3cb2ddcdee4db96b7d464658ba717adff45a271517a1a70085ca49a5bc21fbea3152e1e4eb6b2f5bfc8398bd2d3906859a49adb967122a5526289c0f1749229aa64e0fe17095714ac404a28a925b868ccc58a8249d3492329a8e495fc38a1f42b499a4e54d939dfc3a5eff32b0f37ee52f438a1a47be69eac4c4a259eea719b2851a43b9f5f47773ee70045998fb3aedf2d69b79066f56d7f8da5a3efbbe58c61da8ee198a569fb8eef966e6f1bb6593a866156e91666599acef79eeff4886e98cfc8054744d3f04dd6b6d93b0d0939b591ecec7ee76338bf3010bfcf77abc36cabefb40eeb36abd3375bbd4a472a24507520e21e72e4d6bf4edec9fcd2f64337f53b935f551fbad9c681017dfe3023b61e138e31c2047e194622024a78e8b6619dbea31d8259d627eecbb4cec022f1448b87f7ff4f4fbf6a26ac072b5cf19a8f38111edeff3f3dfdaa59f3bc7344088712ab072b5ce9e27685080fefff9f9e7ed56c771c1e423858e14ad74f72080fefff9f9e7ed56c3f2b43c8b6faaddb2d1c3a323e58e192b9c02fd359213cbcff7f7afa55b3c829213b2521d483152e616e1f4c43080fefff9f9e7ed52cd20d82cc06611bdbfa9b74c10a57ba else 0x2b10715bb8d5f7345b81e771f2f6a6baadcedee1e29eca493f5edef3776254fba0c192952d9e5eb8fe973964b0f434282a0653cd74abd38539956e5bae53c3152f9e4ebcf295afff051d2a5838f16858440aa69abfee7a4bda4d5636b137c3c5c9ffdf873b46308ad2fe757da5bed89bf1444b641e7f9fbde656f3ce0e8c6adf1c58b6d2c5c3495720fd2f921a5838f968cc9981a9e6d7feb1bb4e7981b574635e613af22af03cce389a44e6f12ae048eff0cda9f1f0f0fe1734f403a6dc6381e771262f149faf5012781e4fe7f5f8f91734b402162ca480bd0e35d8500998ad211230ae020f69a6b9d5753e8dcb8787f7bf404401169eb6bace9d1688799c7c2ce8799c1c26af02cfe3bc83152d1edeff8286e847e969b0a1f8916a669caf5012781e4fe7f5f8f91788c247c1c2f7e875a8c186b647b686b4475c45863453cecc64658ba717adff454e79949e0645c723d5ac93a7459ec72d91e39ed322893c8f5ba190cf96cc3c4e6da2288e2a338f33a7a1f878c9cce3e9bc1e3fffe291e7281e708e1e87daeadc65e671e62b94449ec7d3793d7efe05011d8e8285c2d1eb50c301058ea801018eb8ca0c69a6997122c592cc3c9e4f2c3dcea3c4cfbfb0631b050b6aa3d7a10619321bd5182a1b71550e69a69c19264fdf3a7cb7b7def236cde3da967b4ec3c4d344219fd376e16910c7385da9855796aa84634b15781e67) else (if i < 44 then 0x2a16ad65291f4ec59e6799c9478d30242a666028548cab724833cdcb48bfccb759279bad74b53cbcff452246b174f85683a24331d5cc135bfc78baf433fc5289a4b2017ee4e47af3f5f2cdd96aeebbf9e325328fa7f37afcfc0b445d62e976d812cbb6a3c6d5d7c77889cce3e9bc1e3fff02d192583c48127b1c2aad534d48ac72a3daf72316ae7c9187f7bfc8dd88a573b7c1d238c1a156275acd77d3dddd36eb31bd57cee31499c729328fb76d4b37b0a5609a6b547bc3ae9eaf501299c7d3793d7efe05a200b160e13fec75a821d17e1846a41fc65538a49966c631351583041f966e327d91f6d4173f8f99053d8f333cdec6d4448aa57c0a2832f3783aafc7cfbfb67b0e0b169ac35e871a642839acc610721857e590669a2cfe3ecc9af33e8e5b9df90a2581e7f1745e8f9f7f9168352c58480d7b1d6ac0a1d2b07a43a4615c051ed24c83952cfe3acfc30cb770cb68852b5e3cbcff051d635838c1d2b008314c35bcdcea74e947f2652baeece127723ac3c533ffd4289428dafe70c716a67b6a13e3f0787b3373b202cfe33ac34987bfde5e6fe95ba7c6c303042d85a9fef794163973785c87a9c18a160fef7f91a8262c3d0d3a2413a69a79072b5a3cbcff45ce242c3d0d8a46c254d34b2fdf2d69b58cb09a8c6a9f4558b8e2154b3c9c404aa5ff4562080b275e1ae810c254d3c9279f0cd37a6a46ed4ded83b57479 else 0xa234321574f4a1fc75d709dff90aa5a4d246151e4e262594ff05dd14593cd94a260d8b9cc84249051d76285ff97112e9575f1a4f9b483be7fb4d941cfa158737110e99eef9260a0eed7cd0f2d6ef3b5fb77edfa452f9c723e78f5722a5522aa5522af1f4c2f5bfa07b200b271e0d8b16c854d05986f2d774f6b66d5bea02cfe3e4d4787878ff0b1b921f53eecf7d2c5d919452783899944fffcb1cf9583cd9ca250d8abec72249652e2d94aefc38f9fa549786b373be63445ca14f7188112d8fe99e3122aad0ceeb74f31549b9144cc1c4d3c95728fd48fa22d58e85938fc65cec988ac413ca8ff7359d5d2f763aa6b784698a25d4215775abdf7ae6e9eb72ace569fd921c7b91632d5d4fdfc416c7daf866696585632d4cb72ddbd23908d1b7eecacce36c7e0877365227338fb31d7de495f33815e68cb94e6563ce98eb54bad56381e77146d0f1cae4abac105da7f29c304dce3d4e1faf8c904a1c21ac9c3b2b328f53641eaf0ebe8a1aa10a3c8f73e76cf9c58290d7449cc83c5ed13bd2b04edfed5b07c2c9f236ed02499b455aee6dde3959b65a785ab64b334574f2ad9e79b6838fa7fd7f3a639179bc4dab44f496e9947cc72b6057c17f1523a2b77baa2b328f53641e677a22f3784ef3fea8b51cd5eac110c50b3c8fd3adff2a560f249d09c7fc916f7742fea88f97db62c29fce1f49b9144e32f3783aafc7cfbf78a4)) else (if i < 47 then (if i < 46 then 0xd8cf7529c78cff76f9f78081524ebd9fbab35cd1b773e7a26462c6dfa285bb9b99009579eb68d9eef568593b97598599310a336aa05d964029bf6d623023e73b76af431e8cc0ac1276bc0276aeda7f599b7f193fedb6b7bee3545f966f9d93e76c555a2fe3e439e35b0f8f73eeeacc347d73d2b61e1ecfbcf39199c7ebeb6f3793e76b4f23bae9703ddfaec2198d48c702cfe3a4f9a5eb1991a7059ec729f03c4eaedb7a4c2f23d26ee636db58641e7f1cda6e4b3a73f27a7ae9711de6fd263d7c979eb08611cfb6480923f202cfe3e4b66b9ff42f62ccb973347c917e92bd88eead5656c6df6e38c4da45dccd695c652e4ae722b6d90a57bcdcc2456e5365fc7dee3bb6f7c016d53f9e0dab4d8bdab668116905d62cca5491799cb0c0f338395b7e92af48a7c6b6adb3fed84959b0b2c5c3fb5fd08194a5a7615147998a44a8a2ac33be5dbddda3b5b37e9799c7ebf7d498ebd4d8b6b94e8d56ba78387ab6fe173979b2f434247a275391d313e593f0443a63d76eef9b3bfc03e9d659bfb75cd7d9f27d4b0d56b67878ff8b44c764e969c02162321534f424ca74c395af488a249e5eb8fe97b95ab270e2d1a028964c658e4794bfeeaecbf6117ce94aa4488aa44cca249e5ebefe1749932c3d8db94b32154944144e6e755d6f6dc634a521e2d33857e7b041329df570b2a87b3e5edef3472b5d3cbd70fd2fe8dac8c28947c3 else 0x3cbd58fa5fa4fbb370f2a5816efe4c45ce2fcc6df3bed5dbeec25abd8df5d66dc9b3945dd86db7fab0ecb3cffa560faf6877abdf0af702dab33e59e1e2e945eb7f41377c969e8645c0672a122d8565bd654cd388a8b574226a77bc1249d04980984ab1c4d30bd7ff820ef52c9c78342c223d5341f71296bfeee985e3b66e4b5a6fd669f49b4f5afd6e699dda13fe3d9586a127f7bedf594f735da7cdd9f27d4ba51fc4b94527e1ca5728a5120f275ce9fa5fd0959da5a76191d8998a44ed60d96dddd66ddd967ab6e22512cd263cbd70fd2f12319d85138f061c423a5391681a2c7fdd7b124de8065226c5921b4bb1c4d38957be02e97f411773164e3c1a16b59ca9a0c305cb5f77373cd7659bae406a2329945289a71748ff8b5471969ec69cc4998ad40996efabe16cbf1753386b75bd65cc76a8b4fa417269755b3d86e9ecba2e6db769ef6676ebd22e5defb6faddeaadcea480faac67bc5d244529a3ed32f92526e1d7c370cccd31952e2809ef56bf93ec22f80507e14dfa2b93f7451c94c27a4071f96fb4b72febad47ed8b9a28fdadfe049dce6ff28fe7d25b9b40f85d4120eec0619a51576194669143c53f56748a7b34a3be94d3f5f13217c9d08c7fa7c65cc59caebac467c60fc7df763fecfef84e87ebf7df57279f486766e45f256563667b2aa7fb7879eff2f35cf7df65aceb742b4ec98cdaea3177757292f3b4) else (if i < 48 then 0xd2041d4f0374314ab2a1d83e08d1f390075b0dc557cc8e57caaee56a052235983135d1506da1a1c8fe56e77beefacd6ff231e7ce759d6e7a3a8fe364106354ba9e38f585cab41e8fcc3c9ecb6fa76df2fad81057e7ba4e97dfb67e12bc1895e7549e93ebb48e5c8c7c38c2c0c53833d95046e316d345d216a3babad36e7a3cef8c271e62cb621c3ca178fd6ea3442c466d1f65a8d55d955e42719b3ccd511d4a289ae171ceed969916781e673a3c38dfaed359e13ec5c80b3c8f53e0799c5cd76d9b2eb7e9de6ee6f9f16c976db092952e373f313778501ceea0783df0c4eaeb5f87a76dbd5eed4dac6d6b13a3b2c0d2c438d515781e671bbf0fd7690b3c8f93b315781eaf494a8ce9f0f8a426b19398c4742a1f615777abdfc76a41452b5df1ca170fef7f918815547a1a14a582528188462cb77a1b93a75b7d1f8652cab9a726f1b73adf3373da6d7a32f378de53f9429e468bf4072a67a5f475edad2d7e97333c9ea9aec0f33899ad817a6aa0c2954891944999c4c3fb5fe4c04085132e0d8ab840a940741e164e3a399da218e7a840d13a5d9e6ef7777afcefa94ba479def365a1b41cc6759d2e671b1ecfed9e9ae55676b0b2c5c3fb5fd09009a8f434d8d008281532e41a966dbaccfa40d98a97c2e9810209181e8887f7bfcc49804a4f83a207502a106986e53d9b02a8931240c5fb6be063fb00be7865522ab5c1944d else (if i < 49 then 0x3c9c70c5eb7f4107312a3d0d8b1a46a9488449966d57e10c40b63b700320b6e1ca17d5fa1361fc094f2f90fe17e95e547a1ae8e845a9c8fd9165dad5af76516aeb89be6f434fc8c3d4d08812179592d56ab57051ac5dafdff7edeaf4dacd28ad5a147dd3f68316e5baa50b4d6fefdbd5e96426a34825b4edbafba7f596b11cf5838d9071cc4d2923f1051ac96ac21f66846fe1bb5bd7a653f0e533216b801acd4c852cfe2e671fdb972f4abe4bee175b84a21445b764ebd162bf4ceb4c20a9dcbe73111aea779d7e0a37286ae004459105777fa24853d9ed8922cd2adc9da881b3134590e84491a23c7b5ebbced2f77ddb7b5a895f3163116d331313652c4c1435811fcfdf0712afc8d36989ba7459a2c8de7125a520818fd1f9a7d19cd6718f91bd7368eaa6c7a58a4873be8c0ce1b44e54c4ce9f4697d4238aebc5d63f4ea7290277c5637439e70a37295238df31b2bcc2e98e71aacd69f3b72284e260c7589d8828ea4eb73c8d0761751aa268afe120bcb241068e421455e7e4a4ab7e1a4dae709463dc39f7893fe5720e70fda1d8b28fe35b294b941b53b79be0984e3b06294a04d27ba864eea148478f15afd37e0788560588487063228987e2feb81e2febb6c96987e2aeb6c9d988c8ebe43cedfde3516a11a1b41cca25e550a4eb7d1acdac3894563957cd7dc844442e358d89f41b8a2e4abca1686647638f4365b7a1 else 0x93220a3313894aeda5d297e97132cdf2d5a4cccf99ed70d2e12c5f9f73bdb2130b51a3952e615d211edeff025116a978d810409a3f4de065bc4b50219162c1b8bbc98a2b3ccd70f1d7cb9fff80088814250a5fa6af54279e6d4e4e9b3373da9c6e38e9f096afcf99b6c9234465b0b2c5c3fb5fdc55904a4f032209522aec3acb32e9ac98315308052b5b3cbcff05220252e9694814404ac51d635966eb1f05705d603a7181b17d125fb4d8ea413cbd6cfd2f72f0a3f2a13e13d5737e7665b6abab9183d48ac0da88c0b8c3d460994cdda0356e105b3d03a1d1f9a6e960658b87f7bfa0a1e651e969b021e5512a64a8aa2ceb0c470ca29bac70a58b87f7bf48b43b2a3d0d8a7047a940345496dd564f060b22cf4609541b8c018c924bad6d29b7d4683603b068a52b5f2281827878ff0b3ace51e9695894394a452292b29c9edbee070e12445657630451eda340a9c63e4450bedb4c87c3df297f4f69ed69c623328fbbad66b7a5e246917d2ce7c6064a56b8042e0dc4c3fb5f242a1b959e064562a354206a27cb744eb605a2ce062b5b3cbcff654e6a547a1a143d8d5281489b2c534ba348b3218dca56bcf2056c08e44c08c4c3fb5fe67c46a5a741d1ce2815888cc9f26d031c0dc8d6490644978d0972f4f6381ac97194ac70114b01f1f0fe17894a46a5a701874446a9a0a156b2dc530788e2384074c3952f611720912c40))))) else (if i < 58 then (if i < 54 then (if i < 52 then (if i < 51 then 0xabd16b6c62b1b88c24c0d2c4801d9822d93532b180b0c6326b3c4bcb05dd05f6a3bac4e83e7c51665d8cbe5820949518157846cd9762599a70fd4aeba2d8a6a2d794c462844a419a3be35d9de2c44b91a56f1141ea1681d45d2a1977297ef6de93ca97c97f9cd63d8bb87ffd36b96411ff4e9d8851f79b9c2e2739df51b215f1b3148558ea576399f59c51afa5a8f939260295221c6a299eacefedd115bbfa389da808dcbd9c717f898efc1867a9aad0f16ad0554b1f324b914b2367225596e2771fa408eddbe583d6ed5e876a65bb62882296a976714938137f4a41022cc5e3f9917e95084fe6771d3bae707522851338e3ced3a4c36cea37b3e9ad544c6ea54873724f87568a6b66a5f835eb749bc44ad1a59bdf17a4552ea704c05cc212b17da5ee7d44aa0d230f16552af5a3cad3f18ad371352591dab5995a52a936a452fc70abb38d86f15ca71b1ee7792acba93b15532a3dce3339591e6dc79daf1186914e271dfe7aefd9ed779bea3e0a11edaa24518a93e7a8aea1944e9a93de73f21cd50594d27987c739cfb7cc2c27cdf53c7c74cb9da3a41466737f9e38779db7693f612d6981e771729d2eb7e9cacce3e44908456924f56cf34956b8388449edbc9eb3f186b2cedf7ccbdb2d1506d663160ef9d3ca5f599d7f2acf60658b87f7bf6ca4492a3d0d8f2e49a96024629649db7b24566339594e738821eace4cc22c else 0xed812a8b52941658a45283e1787878ff0b1b923aa53c173bc69d8539f5219d4a56b8787afaff4286804ea5a781867a4ea980216450f9d2698ed1cd87a7a7ff2f10c19cd2931ec7b8d30f0914acccfe4404227fbdfcf9a7120e56b67878ff0b0aa238959e060c8a38a50282384165dec1ca160fef7f414305a7d2d3604302a754c85023a84c9bad6b2c58d9e2e1fd2f10d59b4a4f432279532aeefa40e59b2ca7be93d3d9373950c1ca160fef7f81c8db547a1a126d9b527167062a9316781e27a7da7ab2c2c5d3bbb247ff0b1a3236959e061b1a36a542869c406556073246faad638c6dd7d4d33515ad7411b31df1f42ee2d1ff0251aca9f434247235a5e22e0754a6b8d4d1b2e344a78431ba350d27318d8ede444723858e82952d1edeff8286364da5a7c186304da990a111507924d9846eb0b2c5c3fb5f245a34959e064588a654209a00959f892603472ec636586c7e239e1ec538fa5fe4f24c6956a34cd4e8466992491bb518f798621b51e461d48419a54a2a63aad5f0134c769db5c646b7bb0636a266ceed646a7a9bb6658a6a39d65566356aed26a6d6a2499972ebdd56a7b1642a64ab315babd176512a463719d04807a818e12946b7dd27fd343a41acb1ba4ef8cec4a9df4cf78ce21ac5181ed658916acf12f1f174284637721f48836220b99e11dea9f3556d6a12904ecfa8ffd820205598e27376baef7b3eab) else (if i < 53 then 0x45da4d10551acba5e15c5a05c2b6208a4a811c959c509c23ea668cba2c0b90ab9a820ccb6098c0f3385d91793cb62931d4b64cc65d641e2727cc0317461330196d9188e278d4c200ee2e242c978cecae9cc7690e2e444e9816740427328fd336b2b210f7cc75dacf274c20b2858ba4158289938cb050048bc83c8ed254a8a64a3252c81f2fe8799c3aaf89918cb4c83c5ed321194c866414b94d3c56f309a50192b1fd9171574af5a37240147c19253b2aefa2d55452488d8e0cd81c19f5124a33fdd81cc2489d84a816308ae28c4227152ed46a6af703561066921959fd23238b376a6c4900a8f4b57e3067fc60e93860fa60c530428447c2225bab078b696ab049f26099b8857b08d115d60e1687a30b2c1d2cd3a8fe43b81c9c4be46039098458df3e7f909a37585a3f9db8c1584e1fc410a3fac6aec14caa0791af96d0424583515ea128e8536ced20d6c73c2d194c2464b0b66330b8ad180c76db982f8bad1b44fee1b741c63ea46fcf3f9b34882d1a043f0932f6fd7cfb7d9518f6a96fc6a0bfeb340ca2f731ace60b2295144a26ffb1b5fe312a5c2658304cb09c02af9ce529ea13b5162649b092244f519aa8b125c7112a58d9e2e1fd2f2808f1547a1a30a8f0940a0882089549072b5b3cbcff050de59d4a4f830dd99d52214301a1326fb637b060658b87f7bf4894762a3d0d8acc4ea940140f2ae781131e23acab else 0x0d476da234d1d52e99088f470aefd699e2c45f3d7e3d58fad3fb4c7fc7c80c2bf44eb94253a9ec231ed9d18358008c4c18e1f144891f178f8cf12e659646f5785d39c77b9066eb513d1e97cbccfa9de03c0cce721ff16061e1c8ce45e7eee09cce78ae64fe1d5cfcb67487d957cb7e1fc3af937798dde73749e118d3c37ea8ec7cff32ec1fc32c4bbfadecebc1b3f4fe3260f675ed794cdffccba88f59fa7d769eb3c6fcbb87fdf7f965c0375c75e1dbce76fe379f1cee7e335c84c7728c1bd3c38e071eaec70346077fc32ebdef9f875dbed4e9e3942aae6559124b9a28e04882be4c3b8bd5c528551ab48b9988222d4b78aa3a6de5a340cba86551e14e5553c8a2ea3bef9a59df764c6d3ab48c2fade4a37245c55d54cd53b930c5a9eaaab08cbff73c875dfeb6d34c45d1d98ece116de1abf7b44dd3f61d0735555dbb2c9a2612d1547500c4d8389da96adab5f7817764e93aef63f88e6b98494c55e730551d3e8482b99a8fdd7c87f175edc68c2f817675ac8c3a0ce64e6888a50ae396aa7eb224960cbb8021e4314b555326658fd7ed6cc052d594dea948b756bb01a58e762997fb3899a855b7f3f5f49aa9dbd356c3f66aa9617bca3894ef56a74ea1281d55eda85984821051e06154b1a82caaaaa93e5194bea3a6122a5f446d8ae5b5554d6d945148a29e253a129823aa618da860ca10453613d821aa6186a8609210)) else (if i < 56 then (if i < 55 then 0x73e174f141d283f0088f9775f13b7df548a60befc7233ca2ecb270a42b852e3c5f5890ac20f1af87f68ca4bba07c21413282c46938cde5b74fc35ddfee1317e817d7233c2e6c97a48f9a40280924f331f9ea330a5fed125fb70b472085dfa5000901027f3ca800840240381f56f69e917397fc2ff81f5cb1528552590a56292ec60eeb716cd3eda1fbf8770aab4c44daa4ccfdbe87e7f8c89c6a2aeea7417a9e88f0785c15caed700cf388474a89ab9e4bcfc70b4726b11f8faac3c13df85839e5e1770eecf1d60acf7b065bd15cf5719529c14a898bc1c37a8cc6f8f18b39561947a4495c600c96088ff7cb5e617a2fc71dd383782ac7fd455cbe1d7f1183c7f488b88bdf57aa9d1255a70a52426133cfe79d6759f952a552e1baffba769df688aee31fc3b167c0af1ebf1e308beaa1e487c389cdcf17463cd4d18358000c7dde8e41b918e1f12c519d8e7f1ece6136de83f57bfe5c21cb1cf1482e30a5ea62e14829f4c783e2446971700fca6bff18e399ba183806ac9c924479b92cbbf3bce7e03162feebf13a3cb0876b8c3def19b4a30763f1bd8a8f8af08089e9412ae0f8a7e9533287a6728e1e34316022192b11f85ec047eadf51fe2e233c303d9ec2f1542817319ec1f1981ef1dba4142e041f188326c2e3bf5fa88ee3098a15ba33061fc3c6e0bc8811637a5095e08cea41a0d942d5c27915dc154b9cdd6b76fc68 else 0x1a389e7c55ede2ec25f9693d8a236fd757912e53984ff7813d5e28a14bf6bdbd1ce33b06cc0ac750f2c3e1c4e6f70bbb3d543406711a61e8e3768cc9c5c01ecf52b5e9f8d7e11c6661d6eff97b852c73b74770812b5417fb8c9842bf7b549d2a2d0e641815a4fd07603c52176b0106ac3c866bf63bc6dbe27bde7340c088f9778cd7e1c1631001c69ec77ad042800157e808813d60bac660f50bff32fd2ae6d2524e34460c13c95649b3464830037bb8c6780ac757a1841bc63338de3546fc3669850bc19f1f064d608fff7ea93a8e272a56e804c0e06310c0e00c378cd835464509cec23188345baa5a38af82bb62a94611fe3487ab38559be88a974c608f570a0fb375ae38f1e518df3158fad3fb4cff01466658a1f79dae52d9777b64d118c469849109037b3c51e2b7c54300e35dca2c2d1ce375e5cc9266eb85633c2e9a99f53b4112617096fb6e0f16f6198142ee04227c89708595485c325dae5dc0be88203f912ecf2e595f38902f1ce98aa6fc9291cbaf8bcf97f94f7b466449ad0bcd17f54f8523a4e4e1527391f832fc65108920921f565609c717eaef57a7a4e64bfea7f1cac6e5d2a5de650e891cb2f30bd5f1345c0e5dd690a8213bc2e345cac325f4fbd5d7db744976effc23e5ef62fb6584c7cb4a29e9b99c7e1a8c6f4fc125f9cbc2914921b904bbd47d5942a284f095873a42282384ff7aac297fda3392) else (if i < 57 then 0x70f46036c10c98c17a12e1fdaf0618e9e96984a10c80917913e1fdef1c4359ee120f22bcffd50043b913e985eb7fe718e1c4a36980a1ce31f2d7bde00133c812e9c5eb7f598f7082a5cd3154d62359f9f1be86b3f3365d1c84897065953c5c225d9e5db6be6c203f892ec72e545f2a90ef33d2954ce1251e975b979c2fec9fc67ae495b4babc7c19ffd4672494285c5a2e0d5f76bf0882f2c34a2ac1f8e2fcfdaa94c47c99ff345ca9b840bab8bbb081769e9fe341b804ba908176608f17290b17ceef575fcfd285d83df18fe17791fd32b0c7cbca28c1b98c7e1a66b707e052fc659f9148e1b8f0bac47d0102f195c70f303eff8eb166fc69ac476a2e982e2d201ed8e36545d8e9728c58bae47e3cb047945df619d98aa08bce970b50fc1d43633da2ee72f265011487e13497df3e0c9749f789ebf38beb813db2e982f4e50294f99c7cf50185af7649b0db7d46bae2ef929ec0ef1e36e713ca1eeb917597ea04ae5ea948a93205c3b47f183b738c63a16ecfddc73f5558714abbc4b74abcedbcdff7fc1c9f9a534dc7fd3448cf13813d1e57b572bb1ddb70b7474a892b40179f8ff71999c4be7b541d0e64187cacbcf2f03b078ff1d60acf633dd8eae62a91ab4c0956cafe61f0cc316e00e3c78fe658711c915671e787c112d8e309dc5e81f2648ebb6b0ce2b51cf7477101777cb861f0ae3132eee2f7156ba7552804cbbd else 0xb753da4cd13d1efe190336c66ff3a439abf01cae72a948a928c14418be1186ee0a80f177f53f8ccf93a83a559434efca535ffeb44e848d5169e2f5e5b9d7f358733d87f763a8c57d31f11700e3fdfa92e7f4606dd6b514452f5f12c18aa7d892924bcca5e67e3eeefb8c64455250c92f61398df5c8a7a09cfa8c5c8a2c59b8745c4c2e3f4e32fdea92e6135d82713be729b81dd8e36d85164ae17e85f5188e19d8e3797249f7bc42f9927d46b6a24b7c89c0f1558f7fc7d0588fd8c2037bbc8e2ec7e0813db2cf485656c92bf1770c8df548294925a620ed7712713db00755a9f294792a523d5f4dda7d46b6609eb37fcff398755fd62377aefbbeb0c465dd9a776a521124b5e9286a47ad7cdc63e9ac938f44468e1af96006e31cbb4f22890e66108ec585d0a5d785e22b0ed6d376b6f93388f0fe57038cf4f434c25006c0c8dc1ec1588e3191ceebf1f3af0618c1225e877a1a610047185c19002393482f5cff3bc7484f170043416364db42b89bf02338229d6ca5eb07ebcb7a289b9b63d03655cbcd669b3b72483c1e1e4478ff3bc7484f170043416364986167c63fe3511c914e1d48bffeb21ee1444b9b63a8ac477ab98647065d1c3966ecc9230741c2d18330a386193beb251e0f0f22bcff9d63a4a76980a1ce3172c1036610fe196fe688f0fe97f508275cda1c43653dd20957ce355bdfc591f7b080ba6dc6c84190))) else (if i < 62 then (if i < 60 then (if i < 59 then 0x8ff13aa9a47b46c9b21ed18a293985a77afc0f30b439463cf1e0315e47cf0083078f91653dd2893f00433f63c4baff046163e47a7ee7f480ddb77e6bda4426a5e182e9f2f0a5eecbdd17beef71a5e002e99ec897b6efc17dafeee30fc797af4fed29f4653d8229aec4e652ecc2f445eccbd947bcaf9492960bafcbd0f7b4bef7f5519b63c4e252f381c788c45d501f57598f205c445daa5d9c3e2202174e9767f7923ee6472916776d5d5afa44793bdfdbf91ed0c75f319cfd3e4e6fdcbd98efc57ccfe6a30694acba187c51f9f2f22597ff938bbe4a4fda3d90ef817cafe4e39e2d9e552e8c8f6b8c5d28beb65254f305ec2e878fefe0311ea730ba4ad32bb8b7f0f157999ec0c707f03183c7789b6271d17644525d1ec9deedfcd1f2e4dd9377efde51eb2f76c7f74bd3113977fb2b77afdc3d75c72ceb115712ebe2ed12ee22ee8828ba1f44f79b63fcb49258a70387a1cd31e273f9657acaee29bbd7ec9eb3235f79f2c5ff0063cfb53946781d780c22c0c80f8391890063cde4f6d7ace33c788c1789b8b6f8e3443d030c2ec0e03c780ce205010cce2ceb114a44730c1d380c6d8e91df16e33fc0d8736d8e011e830830f63cae36e9feefcf96bc4222a3103c4605e88857013062e6f4fe9ac3f117c3fdfddd5f29e1a2ac475621824bfd8bc4a797845c4cee37c7e07c3e2eeb5ac0ed6370a9b868dcfe28117e308c7cf1 else 0xc86566edda7d898783d4ac63ebea770fdb745fe2b5b927e8528a8ef8750dd3267e5dc32e89d7662e8e47efd4d5b8aef565c436114f2a255334a5d3ffb21ee944522669730c95f54856222552feef0bbbf6bbe9c1baeffe497fac5b93679fa7735f22ab901019f5cb9c515eb2b48991f132997270ccc1be2feb9fef572fc7eb8560596798a8f7d52c6f3d95aa74f04bf0dd6bd67b7bd4c45b734f7c12bf866bdac427f16913e1fd97c4ffeffe324b3c9c8308275bd9fa5f0d30d2d3320943d50023d7355d229c70a5eb7fe718e1c4a36980a1ce31f2fbbe848be3f93a12e944522665d2ffce318215ad70854bd3002358c152e718f9eb5ed77c6bd7868970522997fe97f588275df1d2e618d952598f68e57767cdba6fedbe8c6bf7256a5ec5605d339898e3ad59efbec4cb7ae2f32e89cfbfbccd2cf120d24bd7ffce31d2c927599a0618ea1c237fdddf972c114e26e5d3ffce31e2c9562e691a6044923ac748577e9c7cfdaa4bc3d939df4100e3571c820086ee193406cf9748279292299afe97f5c8275a999449da1c239054d6233fded77c7657f7ccdbef4b5839201e046382447df0a0423cb43d324c3c7a508970b255ecf1bf738cf4340d30d43946ae0f1e8c896085536209c505e392713f0ff7653d9215482125b9c4e1b439463645e154d62393c24a7ac98f934b9faaa4f92496f0b2731e55764aeb4d2285f5646106) else (if i < 61 then 0xa1f2d6f554f7ad09d67bcd7a6f0fe2adb9273e0c93f8f50e93f8ffb56f6689074125c2c956b6fe57038cf4b44cc25035c0c8754d97482f5cff3bc708271f4d030c758e91ebb7264cc9222f114e2485d2ffb21ee9844b9b63244b653dd2cbf6bdbfb55dbf8cdff19043443cd914596271f1b8ff7d46b21229a8a497589cc67ac453244e7d462c0596105c222e3f4e34fd0a93262bbb64e072703bcf97a6971dd8e369fd2aebddc20cecf13ab154c5a27bf619d98a285125aef0548f7fc7d0588f88c2037bbc8e2ec7e0813db2cf88f71fce79e7b9fff9f1e0da7e5db51ddbf55dbf992e5c93aed37154b776e13db6edda7ec420ad6dfbfd82423dd8ba765f22802e3f47c1222442065fa21afb2a5444396ae6747d24d24bfb444046cd3d89985c75892847cd3810c83efe04c8a8b953431f5f22de2e3e9f72d48449311c75f3f10dc245da45e64bfd173b8438de9af50f21a9edfab738aa61978e27f8e5fdcd36f106d9a5757fef4b9ec8dc67497caccbd7ea088ae1e34b90a8eb9a04eb3886b34dbcefbbaf285d45efaadbcf7df9d654d6765fccd5ee4b708fdd9a5731488c8c1f93397e1ab57b3feb251e045fa27e09b30489b7feadb9277e5dd325fe9b36ebde4fbe2648bce4f7c4e74b7cf7cdb3dbd3385d3de3007e04f731f1f9129fc4e74ba4f7d3f6f1ae4bb826be4d98f8b55df325e0ff7aefc30ff355cab9effb1fe5 else 0xe5a8191331b9e021cbc1885cd65d66be807f894388a3663dffda6f7d5d1c35dfd847bc755af3b7b796bf3df70adae5741035899a64d4dc9f024204e423511f8c2fcde0b3ebc9c7ff633dca88feb733329f0e22f45f1ae967337ea98ea86bee0912b5f5e96abe441dd7f595a5abbc5db5f8858b705dffda35d5766b825731fe0e9318197b6c113b32c79e06ec6a98f5120f823c51d77c09bec46b237bd48c6182048917aeb927de9a3b890fa7513adac4b7d31c9d6d0527e46b823bf192dfbf7231e2d3253e5f229cffa6e9db5fc6447abf866bbec4dfd7351572aceb9ac4fe197b67ef8cbb7be10ae26cd866cd1c4af10d33b661ba2f8375c330eb092a8be37d3b229dc7e1170629f69d63048b781dea026080000657d018e164dbad6b12e9442b5e81f4bfac473c9addf88eb9e901d767b8e69e5fd876ed9ab0df9a755dd7ef59bf987be9be3551d7b48917e69ef8243e6fe2c3304ce293f8750df3265e18669678707b10c71e54e720c2fb5f0d30d2d3d30843190023d325d28bd6ffce31d2d305c050d018b9ae1917c7d376443a8fc32f2c3fec3bc788562a11cff32451d300031030b83ac7c8271fe2711e87b9ae5993882794822999f2e97f598f7432299ab43986ca7ac413ad48cabf86fffead61b786f78f07d7614aec97bcfdda6f4da4141222a3ae99d3e92a06a389c1145d98a3ae596fbff5723c58ea7d86897a5f)) else (if i < 64 then (if i < 63 then 0xcdf2f4cb5d3988f0fe778e915e7a5abb2ff7ba26ea9a4aa417aeff090e239c78f4663094e030f2d79d37915ebcfe778e114fb0ea68691a60a8738cfc750fdee0a54d841349b9f4bfac473cd1ca572069730c95f5c856a6b23ef5d1bd7ec77bbb74c9b26e4d84533691287830c71f144a99a5be19acaf0f3d5e2f88ce2f15a2a6f71529f54ba5dd9a208962d035ebbd3d1e874afe5e8244cdd7dc272e447cfad73c33114ebe02e97fe718f1042b5a9a0618f9a8738cfc75afeb9a744d84934a09e57f598f60a52b99d874d2e61891a4b21ee9ca8f93af5f7569383be73b6c8c5f71081b43f7cce9c1072f6f225ba9251b97927b9fc7cbd3b81772fc6a80645fd62394424a122e13978b0bc6118f2b9c12708fe11ec4bd88a336c7482de031ae80e32aeb9156427044527901c7fcb8024bc58ba500f60c4bdf24fe0a958a1661fa601a4a0125affc1f4f5945df16f77c787abc4d926ae63b6c8c6aeb69e2afb4081b83c84f12b59eefc2ec92cce9912c9ef44bdbb4fdf225114f388594ac1258fef719c14aa4909254b28ac67ae493fa8c50caa680125432e551eb28ab4915260d5644d97fdef3af138c7e5d3ccf99aeedfdb38204cb1e98fbb0ecf77df6aeedd6dce55fc2317cbb3171d8ef6d1387fdbaaf0bbf764d84d1318a8e44c8e04b54565f3580280733cc187c15ff57352235f7dc7f144eb2678abec87f7489b45c7e3e else 0xa596fa66d0aef79a60668987ca9e3695c1aa463fd6136c4d25c2fb5f0d30d2d3d3084319002303130fc59708ef7fe718e1696d737f4261443a91c486d2ffb21ec18a569d2e6d8e51274b653df2d73d3cf725bddfe9d7ad61b67e33fb663ad3c4cbd6d4bace2c51d7d49141a497adff9d6384938fa601863ac7c8754d1abe51f068f6c82c91eb4125f209a7d7799bf8656a36fb048711ad44229e275dd49bc1801a0cae0487413053ce62ca2f13d798ee24d289575dffef1c239c78340d30d43946feba3307739026e289a4508aa558fa5fd6239e64852b5fda1c43653dc224ca5f77f84d9aa8665fdeaf1421b21556124b6c799f97ca6be5c9c2af3667f6653d22299d424a52211e572ebd4f8f146a738c68ca27f018d4258a1357598f588a27e24d7a9b98ad3531e517662fa63b511e37fdeeacf50eea7d58afedb28478b8308974024a40092bfffb8c60255336a5148df508a584a23e2359a91453f25bffbe4eef9e039cdc77fda810f67fb5b382d08f2e44db7c5daf2ac4becf0bceae6bdf6fc0ccadedbd6bef2f63dbad2314bae976b875fdf314ba5fa2d239bad5cd919954c4f18dc3d935f73acc2162395cdec47290667a49c711c76309d18ff7baacbfddba76e997608e9bf5c4e7799ac4a769faa54d7cdead6b1236fb5ffadffc9f76bffb041dcfcc9a08ef7fe718e9e9026028688c5cf326d24bd6ffb21ef9e4a3b7) else (if i < 65 then 0x2988ea97f9c6831623e2c9a4e486522997fe97f548275b89a4cd3154d623d3a160252bd76fda43fb17fef5885fd2f144318cc4e76706c31e855866c2947e19f18d64714fe5fb8a2e8cbf26c2094858bcfe97f5484f9b63a8ac478ac29295131656b37b77efbebcdf3b42242b9b22caf33c4cef13bf9a37a82feb112ce275a8cd31c0637095f54817f1b6986386fb5a71a3de17e976dfd7f5c2b7bb076c433cde2e281686639744b0a2299f124a54492b3fa77c9f914e36c5148df5509f11ad7c65535ac9dcbf6e0dd3fbfaa56138d825f2df3d5cc3ac5c41d1287b86a0dcc755c7efe3b2f3a9071c329e1e28b7e627e3dedf2f79dba5ed5a98ece8e53acdedb85d6b0c545def59ed3a95a09a71c3f44b04e45833f1ee2594e31982d89a2f732e422f9d8c88c32d075c934ea5e3eba278148fb5f912cbf1d640bab30c2e2174c4f1c6406c4aaee6e3bd3beb31096271bc9a23ea592ae6ec9a24de4ae55eda04b35def09669878ebdf7d7571f55effd6670ca15fea33c5665f828fdb1123833773d8fb6bd3ac9778107489f7e53ea2a1b74746a4f3dffdb549ef34a90b84f8fb6f534f68bf2c6a1ef412ff76eb9a04fdfe97c59a7edf9da66d322bc77010d41b4438f18ad7ffce31d20956b0340d30d439467eeb9736114e2025d2ffb21ee9442b5bda1c43653db295f35b4f3b3f8faa875bdb040f1765bc84dfc1daee6bd74426 else (if i < 66 then 0x6ecd967a732eda5fab2164ad8cf8927843f9de0c426f13d306420c19128551bddbff6d1ff496317a5fac30beea0fa9ea41d5c4e865d974fcdaeeedd6ccb901a34c61488961d2196638316630918679d7ac27ac2b8404d91c8abd44443f5e7ad0694b08f51d8fd4b96f4d64614108699731e566d0c17210d6bf4157134431584f7c3a0160b4eb672908eb895f071b416abac4e74bb87445ea984378164729716b22bcff653dd2d3cf18cae9611920690548b6069034018430739047c98aa6f08e5ed6130f64c4aa9afc471224beb081525938be44853ab2b37135f30d22bd788dfe97f508276de5d3cf18cae9914e9af417ac9cc8514e6bfe6ad77d493fe38fc827a4bcce13855fcd45d497f508572e510c1ff13e6f5285f0513f63c0c6e0cae911ad74654b98d41bbbdf665f3bdbafe5f9c57c26114f22855342f9f9f47d462245dc295dffc6b6fbe697d70c820f278cbdfcbe6b4214f850c23e9a9360cfa0abb9cfcd21e3ae1f3d60bedc75df8e3a715f0cd7b3cfe0d4addfbf445def5fc235ebdaddd7c7ec930fb1f5c851ebfee5fe25e8122ffc4e43b9dc3fafa70e46fc9b6c4cc01e9019f1df9734f1c952ec612ff1c26f3194cbac1c100f82c4c123bfd4e1b84184f7bf738cf47401301434467eb3ae7e6913e1842b5cffcb7aa4a79f3194d323d7e757eb98a8f6327ec7b3a4af5de77bf49c42119f2e5517f6129f2f51 else 0x138c94d9558ed4f535ef67fd11fcadedb73eb61f92185bc72f7e8cb59f33b2af86bf6a19a9644015aaa83206db6dda75dffafa9a1ad3b07dbb75bc8f30c252c3602ccdbf0489e5f83b9361462c47cd3b12646f5a0188c4917fd19e8689a4fd27697522beac570e22d83e88bc850f2248f02682379c348224ad1d947634aa19878a544c90e04dd87c9a37280d674498b0684624c813f21ebc09ee0f8ba85fc27b46c258a21e4678d4b489fab7be7a462a5c502531e22ff7c45b8d2135f734d484880828ad3461141df1c3017abb4182d180918edfe7d644da0b92c602f6e3495b41d224933404519a0958fd92af09eec49b2f11f9dc84e2f7697f09f1839f048b00234da4f7d9372d018c443c69e6a1cfbe394ff6b4b424ed3b94d63f625fc66ad921de7b3e3da263d321fa26b88f0912ff0d3944e233230e9108efbf6fbe21dac42773f5b935114f9a6c280d7af48321ca2d3f8d3594a63c7209d7d109b361d604e34789f8b59d96197ac913df3a09dbdd224324fe4e8a742c26f2b950bffffc46b9b9088bbffd568c21feeafc1edd28b7265dc787ac66321082449db61722ff60c688babea20bd5a4f7940ad93e286431bca709c244da0719e3a789f85506599adbc8259f1c1041b726320322bc7f5fc47fd78c91b4add1cbb866f53fb6a7291e3098f8e489cfb826d2f9ee1bf631fe7578a122ef62945bf326a2655d843eff))))))) else (if i < 100 then (if i < 83 then (if i < 75 then (if i < 71 then (if i < 69 then (if i < 68 then 0xa8b0272ff7bc8618c4ef4d488c36f11ca40ecbf6093802394847ef8b0d289d213519532fab18100990c15c1361fb8202aa4ac42aa332e1781907008caa04b5bf7ccaf8d53045916938656994a25e663548510ce6288a34a1d652f61ca454c4f69a483f92b650455256018a128e9770823eb53e542fd3f35df7616a75a2c86072a2a82fedc87c610f4b5313f5720fcb17f4c42213c5a07cd946329e043cacf2127581272f69221e5fa2910485824f261c24a88b8f9a4e289d10053ba2e0c9868381f8328c6439894c28a8a31887e59c2c43a2d8119650869397f5d649c8ea1c81537fdb757d5dfff21db5f51ac6b48b10116c358c308967a661b4896b1309161a4636ed6f149c1319c43589bc0d84483ff4848827ad1f9436374a8b0c7bf99e7b458884acd47e83107636125618c66064238234f106f31a05e30b7bb93ff531229ac99a1b128c2e8c2cc10b0d497b1abd7c9e21c27d6398a4a1256946a334b230f7251fc990e515c63c865e46be41a40583485064106fbba037a8b09a3611bf501a2d282d29ac665c998c08ca6c8cac2336961024fe22d61316d71869c6f322aaabb1b499b09a3bc1cb04a91a46d64a58fd92b092c6581d8d6596da0b8b6fbcb33282f119bb2690d7235c93ae26c2f638db3ce0cc838ce099bd8c82475cf080334d506f6635331e996610f5da3e72e183bd8c6f103e8304c1833bc11ccc013248 else 0x49d278b2cace794ad929acf745ca438cc3789d48d23da0649a18f9f0558f3f0d860e1c068f7118afa33583c1631c46a689914efc2b18da6b18b1ee3f4168c3c8f5e68ed3ed123160da44ba9229ab84e1e2701f8f4ed62358f90a28992506a7cd317249653d2229a70497fc38a1f42b491a4f58d9398f297b85f520b1f2103cc6eb6492ee0925cb7a042ba2f0558fff018636c7e0c163bc8e9e01060f1e23cb7aa4137f00867ec68875ff09c2c6c8f587eee0764e0fd8e5fd8675944e85b3462476947e33723b4abf1956a4ec8ed293c3ea4aa478b25889ee28bd9eb2648d8a64cde0412ae7550648e914226b84c1a3e1c1fac0bca24a460b0a299d92638d40abf428193c1a1e2fe3fa608c46c199162a523ad5c51a61f06878b01e8e99691125a527d954bd8eccb376fd58905af393389bff9391f2606fdee66917b6e9fb86f990f1da475105e7d66905b34ae1beaf276c99e132be6b2eef01d7ecce7f3cf63b9b1cac693f4f5ddb306bdf6e6ec5725556a3c3255f7ff63995c5dc918d27687f74603c9de5b28c8a850f2c10a27082f2fd05dbd9705f22ca5f923f6a50cc0a18c570ba2b3d444585c5c4d507bac843c841da42766e4d5474a06a3b54c18955916555bb28e1608ec4a5a18b221c99b30ecbd4c645315bc9b51c4afb161501d04b9a5a85d208b10c5472dd805d55622f6dd6414a2adc50e502563189556d6555b2) else (if i < 70 then 0x44b4f2c4a3663df1daf5afcdb7e6899a9908e7431351030c254ba4f3218938c7084f6bc2110f229c8f43440d30943191cec71fe21ce355834773d02682152c91ca577dc821ce3108aa1d98b1ba26914fb03ec810598ff482a5f19b5df7ad79ef0409da0479734fec998997fb278010bf269bac502ff1ba35f34df0d6db2648a4f38182a801467a7a1a6128036064da44b204ae71d58706a20618c1225e877a1a610047185c1900239348e72301718e919e2e008682c6c8bc6382c427912c91d0567dd47fce318245bc0e350d30000183ab738c7888c761765ff2ae8964095cd3aa0fed8f01308245bc0ef534c2008e30b8320006c1ccd8be95b5daf61dbfd41a9263262b935eb7663d51bfe7cbb22e89707e7e5d1224f2c956b63e383fe718e9691a60a8738cfcd6b48968459248feaa3e163fe718c1225e879a06188080c1d53906c1ec924856bcf295af0fba4fd6239c6869730c95f50827bfaccbd6bc79a2982be4354d1597ffd678cf7f1354229d0fa68fe030d2d39bc15082c3c8b489743e7e3ee718e9691a60a8738cf072cc9baf899a02a5665de798a8a936e3e912db443ce9fae0f89c63a4a76980a1ce31d2cbae5d93afeb0c13359588275a1f029f1a60a4a7651286aa0146ae0913f144eb63de39c7484fd300439d63e49a3191ad5c4a2a49b80f714713239f78e55362d181c3c825a58911493125b7e4c709a54f else 0x41e27d6fee9a939533eb89bba612d15286deeaa30e447018e122dee7a5a60a06b060bc5c7d0d2367ee29e39180e8325f4c576cbbac2f741820a29eb76b2a912c917a5b7d28819c63048b781dea026080000657d018798d04ec755f7ebeae75b24fb4e65f2258d18a57be3e5240b21ef152b6f3e4cdf59b6b1876dfb7e64e339398488925f2a397304958c822ee045dc2391e9260de49a4f3519fa801467a7a1a6128036064f2443ae97c9c27ce31f47db9c35468924a19c52589cfd326beebba24c8bbcc24e2c927581fc289730c952930c9149fa8e64ef026a2954ab1944c1fb089ac473cd1ca246d8e11482aeb91ac8ceb48932f7264493cf9ecbccbbf6f4d98a6aa929086d25506c1cc12c9361df744b14b9713095233bfef03093468278aa17c594c6a970fd1117c3398d46f824e39de97ac476c136d0948ed9227da6aaeede18b5c52f36de12382257cac27de54aeedfeab09138c89377ef7e6fed1262c8eb3ecdd1afae7f25682fc9dd5504c90a8e7d3b0bf742535f704f7db4d7b88b7dd9720f15df2c4274c7cf77579a727a98989874b62ef724fbcacdf976bc344dbe8573326f1d62e61e2a4cb6fe7ff1aa8fbe49d0916dce217bd502f91734d55192ff07bf72092257051ac3ebc1106c00816f13ad474080320c2e0ea7a18b926affcb57e3c88743e8a1106c0484fd3210c753d8c1ca431c668ace6dfdb7d938ed4)) else (if i < 73 then (if i < 72 then 0x4f7c91ee11dec4e71addd8bbbfeefb92f8afcdabc3fef757fb46e8b66e8459385e9ad0694594702aa297ee4b483a3111f7c4af6bd2c44b458ba84e3166a266269295ae747d28899c63a4934f3e9a0618ea1c23bf3569c265a65f229e687dc8889c63a4a76980a1ce31b25bf37e38c712241e62d4bfb4feb726a2954999944999f4212192f508275eda1c43653de289275a79ff8e43b4ebbe76fdb2e4ddbabe6d225c754ddd13e0bc5ef1bae6ef7810c94af7a0ee097250af383f914fba3eae433431c28947070e436962e4afea1e43bbcb9a48562245d2c77048d6239d64854b9b63a8ac473eb9ea7c91c30bed766da74dcce64b6920146b2898a0743886a21c828fdcebc910baf0bb8b30ec653dd373249c9c4bdf17fe8ff53b7bee2994984bbaab1953492134b8af66c21d77f24e13b934b38ff9b85cbb887dee6bd7aca755466d13a6b0f38f201df270b32bda09de046fb7264830bee917eb1ed69e09e63bf32e6ceff9f8cef41bb1504dc06f7ddbc827923e88c4dba4636df322c98348625f334e19c40dbff516a05b5bf86a5b0d1c445af963f7fd643d419aa8e777ee691aa68e410463e293a789ef32a6ab93504d7c129f3cf11953ab20fa26fe2741e29327d2fbfb6bbf247dbf04451be20e4f3c584fbcbc0997f5f3225c12f0eb92277ecd989a033d3910c1ff7a7bfc6bd8fda43361261373297659bf13dc79829930 else 0x37b37c67cecc396ac62f258bc4092c28a174dabe67b20073e97b39620b5613b10acbc56e41ac674db320fecc5c6d53245610eb631496195a827235eba950103503169b50facdbffc9ff5b6fbd604497cbe225a0491b689cf4c820469e2e54d7cb77ec9672a0e949d503adf9aa052fba30485d2ef97e9ec97a87967931b1728396ad6dfef5b13a4799730d604aa49e79778df974a0581a8e9515442e9bb72a427b79770df97d4f1282ca1f4fdadf312ca8e4f28fb0d55289d19dfc8b509f77d49133549e493ae8fd491738c70e2d134c050e718f90b4461a39d35914fba3e2e473431c28947070e436962e4afea9e46bbcd97421ca52794ce523ea1eeba4ee2887e29f504cd2b44a1eeb746f3a22a81249e8429d4fdd6c5ba1366625ff30d58a89ba0462ed4fd52cd493643e9e9945e6ad613a4792a0544d0bc09de44cd4cd4efd337aaed9a4af02648dd7810d18a24914a41fb901939c70816f13ad434c000040caece310866b7aec9e738944ebf6f4d03075dd7af4d24e1daf8128a709489e7a89989e4a87913d1a56a4b9483b1258e8e424b285ed170bc7bd667fe65b25f95417077899aaa4aac9cab49df3c3251f3256a9af7533982777e899add5720d7f6717c6ddb54b6aeed9720b1f27849d71c9f88e2f1d276cd7a89072173b0a262af221224049daa0859aa88362153a9c8aeb927f1c9bbc4afed871b48489320417a) else (if i < 74 then 0x6fedbebc9e8a04ed6f5d4f387ab03e1e191421c825726de787330d234dec31cb8c06c49a60266a371610df8807419b408904e47a5c6318e19451bf677642d10469927ec37c06c1eb4122e3419ac85d982b525dd8cb9b607dc9b985f1e3d8c248bcf5f5b5a3c7ad869fa88985bda1afa605d1dee615c6586ba68c9daf2a2c2da168ea3c0916eb09d6a73afb10956026922570f2a27dfc85a90146b088d7a19e4618c011065706c0c8a4371e443e22798bf6b116e61c83a0a6a184951c6ff271bbc9b687680cd8adb927ab3ea3049b90786f120e51df9a3a680513c912a957b40fa530e718c1225e87ba00182080c1153446f638ca84efdbdd364cd4bf3591ce074c98ac47b034ab09266d8189fbbe35f7b81209a36661ef1bbc1eee4ddb3541d6acef7810e91eac4f5a18cd20d2f93808738e919ea601863ac7c8845f0691ce473e184d8cf474e0309426460ea5635c4729ac2614ee2a047256213ee58fc8964855a27d888339c78856bc88e7795bd434c000040caece310866b7ae1913d4f8f98b4212560b9c4c28c3043397504d25d2f9d005738e919ea601863ac7c835639ae35113ce304235328b105d06c18348e743148ce030d2d39bc15082c3c8b489743e2ac16862a4a70387a13431a84cb31c4fb39a70ca20a83e83c8275c1f7f60ce31c20996a601863ac7c874edd6bcdf3142c4f3c10626eb114e3eda1c43653da8 else 0xbd1ef73de24d30cfa3174eb3f8d280436f1bf58879a7123eea07a1964694425876c6e2044abf6643c3c1de6e0ac75ed6cdded87b5bc0b7b9a11b7b137d9b9a6808e2c1963446d0b55d95c79e67efb726a871a48d5f8c5938c242e718621df37cd9083079b161d70879fa4d234472d4e429be10652e361c9732e21c35eb87d18588af54f6166a39b710cd20d2f99018738e919e2e008682c6c88c5f0691ce07c1184d8cf4b4d7305422464ea87b1b45c8d7a11aab1fe647644ba431d23ee0c59c63442b5fc4f33c2eea026080000657d018f92d11f9b89b50febe9a3c416595bfe6f108c0889a4aa4f3b12c467018e969aa60a8af61648b4823c478e5f1ce10229f96c8900f5d31e718e1244b17004341636497cb42deb0908f3308d5e4698e47ed4c4d8c2081cc4cacaea92e83e041a4f3a129467018e969aa60a8af61e4748ca24da4f3c1284613233ded350c958891f330aa669c327c0691cec79e98738cf47401301434468ebf28de0f0321f239a902f9581393f508275bfa1943393dd2cb2f4ccc6d3b40922eaa26ff52fd1ff50aa2e8c1c2239656507aeac4debcd76cbbfcdd6d375c62ef70c44aec4db36d76fdcebaf4cdde068f5b0d971bb6459a0f13e91004f12042e9e8be35c17a638c0e0dd28531144de181883d852ec04e396ad6bf3710d1362822cc5f734f2447cd9b487bb98a4ea41cccca5170a2e1785fd6c7))) else (if i < 79 then (if i < 77 then (if i < 76 then 0xb2a307b100189930c283a42cd36295ae4c138ea85c3c05e5ee98dc3385da4475a84a3a9529b6298e4e598278d85447a7282597538f98eae8ba6ed36130adb6b99d813db8fdeb11d3b67e93448969e4e8c8f6cda0edfb2bd3304d6f067dd359e7fbfc3ad1981e774f0ba6258795609abddb3abddf15e111d3ecebedd918e1f04bb359daf9af0cdb666f61eca5bd6ce9a98cdca86511a58450351fa5725456acc96ab4363298b629904b31d94b8542453acae8a3cc102a5744c18b524396c7323da404843cc90049db20e35a0619f77a66c060c76e499b20ab4953b2a4c592e6eed2ecbf6b816ca44f514da546a154112a5344998ca87cb0c899e94432c96ae6f70e2248b4140ac69ba8dfae93b74d30e69888baab63b66e634eda20c1f852bc8eb213517c238a252c03a0f46afab3a4bfdb8678b05590d936cbbbb515ec286657ffac91227b49526be2521c1861ba1e2d16666b60f10005935138ea4974d2e8c77a820019849b7181bd697ecac1fa67f91114644297708b024b0ec2d48de8a4c58f941218a9c1848a115146606984df70b07eb7ddfa25f3000a66303610eb89cf98f814868830f17342fb723afb728a108d452660e409fb24b02f2405d1c37d8031d394d667f32f41ac3c4893e27153d9d8cfe5873204623d4f7cd2c47fffcb987489ff461e225cb3fe2d69cc25d2fbaffd7a1cfb883451937e2b1f11ff7d5b0e else 0xbe3d37f73d1e315d9e1696cbd7b7f37ac424795adad6b73f4a54a9f134e1c8a47c7ef1fcd88f07d5e1e01e3cd921c1d394a3457fa7f16f47dfce0b9dde693d83658d11bf977b3e1f111e981efb458c1dd383d2857fa15c17dfc7d969049ac505c6601fcb478487cf7d9d4681f2428ea86eeb344c0fe2711cf798aa4e4bb8ab3a3efe22068fe91173173faf58bb8ae253ea1321e98c4ea3cf119d86ea864e437542a751d92eae12befcb61ec1b122f8ead152a962dd4faee35fbf23c2e38552e5bb1d276a390d66f71cd543c90feb3a91d3d8b808e4b4770b231eeae8412c0086be57188c8b111e24499c4671ba4adbf12a399c261c3925d58efe78509f282d0eee41459a393470da630c9a0b382d068e012b8fe1b7667f3d5ed7e5eb76608f1c1ae32dd7f1fb375bc7c73c2f74e7a6f50c9a3506fc581d111e3ef76d1abc4da30a1dd5e9953a3e4e1fd7a6a1f99ca3074d0c9848464bcaddcb746fdcb1b27419e181e9f13aae8a743c85ca458c87713ca647a5e8e2178a520747f02426a35bd348e86a4dab7c8e363859d3ea111e3ef76a1a41e14277c6e063d818fcc11c2f62c4981e542698a275d4accba81e049ac05101c7c3eadeaae3250b76edf2388e9f3a85c61e74950a964ff73c1dab88cb088fc70a85e9a84bc7c3ec5b670a948ae0f8abc7af074b7f7a9fe9ef186bb8e4670b095d97661aed100376b832d368463c) else (if i < 78 then 0x466d3006ab58f80f62d4d2260e2f460c13c940a91fc631a37a0cc6e02b4c9e86c10fc688b54a85e089eab113ada24654a2d0ab87c1c7f4348c783046f505e7ca1844da2a952aac3ed729fca044adb2f474481235a27af075be34f1ce18af3158fad3fbfc011899c46fe4871acd6618308f3d325e0c221dc2c884513d62987b438d66242b58773c997b600ffea59e0e025fa8c10b35e188573865e08272517641fae2ffe503d19e115a92ecc2f385fe53e1882991b8f85c36be1c7fe1420281440bc9240da176d592912fdddf57c907b540cac845d385dfc5098900122664affe3f5ee866500bcb25d1a50849fe97216447783c4a17c965f4a37a108a07f92841ed71ba30bb07fd31045f7cbf8cf0208903b5987249bab87e95f8a72a59a0261cb114924bb20bdd971224d95f4610fed7e379d6082e7bdffff558a3fdb46764e712ea628144f90b05c2233cde56925d45fce9ab47365d483f1ee1916757f17e5938f2154317982f01486abffc7ff1af87f68cc85c32bee07f61fd62ffc5f83e0d2ef23e2dd36e7f981ee947229c2e415fd4bfa47f59d323c72e7e5f1c7af72e3faab47c9a70642bf02e911ffcf1a81c3f5ee8844feb19f97649fc60f49e56b152690a96292ec60eebf146f6fdec3bfeb512e3ef157f84eb6955268388f5340af8abe83ecaf7cb3e777a1aaa333d2d848e8fce556c9f02f4b4af719ea745e6d2cc else 0xd0bbdc7ddfd0bda796af605c065da25d0cbf147e3b8f8bcc538bc7a5e61edf97bcaf0edfb7037bbc4857c545e9fbc84eedf55c4edd5bfb186c97ad2f037b183ae8d4224a502e4d9f1abae5d47c462885e232ea82f225ec0bd8c7579e68515c1fff8eb126f569ac473e2e3f774d7d75a43e1ed8e36525d4e9728ce85c863e1ed823a72efb8c74e5e452ef12f405e88bbf6368ac47645dc85d1d9c2f86666aac873253cbaadb5f2412e1b9e4bb8c12e34dd4e51c3b1abac5d47c46b032ece0770f1e1711a616eb115b070330b50a94aa52304afb87b133c73886e8f6307cfceb44cca546a449ca448bdc52838dda52cbcaf10939d53084965a1aeea32cb55789c01e862e2cb5eae27643e7959acf0824f6dda3ea7020c3e0252154959a72d14352a9f13b8f8b9c528bf560b1945a95715529c148d93f0c9e39c60d60fcf8611cf1931a91c670e787c112d8032dc249adeaf42c8eb0114d6aae31881771dc579d4b6a41757cb861f0ae31b2eae2c7154fa7952682320a498d68d1476ac291476ab051476ad5a78bf3c37ab9b0befaba466168ee037b3c4ffb7e39c6770c98158ea1e487d92381d4d8d64300a9bd53d8eda1a23188d3084399828b813d0cdd3c6ad5caf1860e1e359f914ff4b54795a9cae200865171950e3247edf830e2fec38095d7ec6b8ca7b5e73d57387e8d81154da3c60f45d1a86d7ad0e7870113d5632752)) else (if i < 81 then (if i < 80 then 0x816a35e718e1a4099c2e008682c6c8691557bfa41fc411205a0d43abc97a849358f48d47065570d967bcdc9183c0cc6a30837c7850a183398e9a80ca6a4859cd39467aba00180a1a23bf8c7f46cd83c0c66ad058cd39467a9a0618ea1c23bcfc927e08478061352cac26eb919e36c750598f74e2095686e9c7798b83d9be6ab5cf78c92307e8552378679880192fb538de9b40b96a2057cd39467a9a0618ea1c23173c08a75cb66a04ae5583b56ab21ee1044b9b63a8ac473cf9ed3ab638ee9731728058b565c3aaf124ac1a91660af94ca415dccb98605254ab5abe09ea12a50bcc80192f95e072bc58ea9b2720aa1a4255738e119ec62f778707814bd5863d68320848aa8648d5d400233d3d8d3094013032e3e578b11020540d83aa39c7484fd300439d63a49741233dd5609841dee1013ad588610f2a0137d5d0a69a1a60a4a7651286aa01466ef4204c204c3580a9e61c233d4d030c758e916106cc604c604a3548a926eb914fbef229b368738c5c52598f480a2a8125b164c24848b52ad3978b7e548ba7e0915376de7a2847b51d3cc6fb7cd0a846f01884518c6aa1a472918b6ab21ed92a78a4522cf1558fff018636c748170f1ee375f40c3078f01859d623bdb838eafb25dd0e020eaaa141359f91ae684a2ff1b8a0ba547ca9fc34d623b0c4d365e14be3a73e23a244e1e272597749fb32f945f2cb868e3eb50b96 else 0x63a42b94622996888715af17e945a2a601863026903ac7209829fbd2447a75fc50874859dbeb9a043c5943276bb21ee9442b5ada1c43653dc2cbb0cdea3ae388476e8eacfa93041c4a7dd52f3fc19c75e2cd3595401c6b80634dd62358819451524b0c4e9b634493ca7aa45252492e01b84c187db1566dfa7211176bc18a2ba925b7ecbcf550156b3165078ff1b02a553e9c5823780cc26889b54852b9088935598f6425948cc2533dfe0718da1c83078ff13a7a06183c788c2ceb914efc0118fa1923d6a2432dac7d22932842618dd303d6ebccbfb40f3d0870b0860dd69c63a8ad73d70948b08608d6d400233d3d8d3094013032630206aca18035e718e1c4a36980a1ce31b24dfe2d7fb59a7a2b8d40fd6aa05fcd67042b91524a7049c469ac4738a9cfc8a5b012812374e5ab85e1b2a1135fedeaf40dddf76ac1ca2cf92503b7f3b8087bb5d8b2037bbcac4a164a970fe8d508ec61e89a57cb243574caabf98c6845154267bc5a5ae1ab1eff8ea1b11e3cb0c7ebe8720c1ed823fb8c7c081ded6af1770c8df570885e578bd1ba1aeb21d6d5761281943d63c43474a3abf90cd8025d0db6759538578bb8cdd56cfee56d0394aba5dce46a904e7235822c615d9c65ecc867c28a74f5cbb8e275ef43d42f7782fc2e6f350277abc18cfa254d50ba503947a1bae2a8afef974a90e878582c47fd190479428de4a8350f0255ab) else (if i < 82 then 0xc1c8359f11ad4c8a29d9250597854bc769ac4730a9cfc8a4b4925dd27099b86ce8645cbb3a7d43f7e25a3cc92504b7f3b828c5b51dd8e3697d90b846600f4317e25a3051a454aa54bca8a1db70cd67842b9d324a5c092d3cd5e3df3134d623a6f0c01eafa3cb3178608fec3392954df1cb54bfef3d33747b87f594ec5b5bc7fb24d91b17df9afd1a431be7de9a6ddb2ba9b766a5b7f6da3a6cdb7a4dba7e759d7d6bb8d6238eba35b6865fbb38d241f025f669d62e4de723ff7a21a85d9601b746ad6ea9965df5f2e9fcb86d8da0ec1d8ba32ab9743c7147c0b5b53d0de453b6da1af99d91d341a4cd3aeac49ee6ea5ec6cfe1f2ae13ccf03ece36114a97ab5f2a4d57f93b6289adbd54fdade1d726e0d71acbf5b54698405e6bf0c3ddb5c67d31bad608122f7998da5a7b9408a8b5469d80596b76daccd98c097cb556532c576bbaadd62cb8d14b221df7ee701572764f50add9ccb64efc3d95c5da2420d4da420c18c3c831b39ed6ea639bb64ea0a6359b7b0230add5354c9bd0ed97b938dea5d358e1d826b0d11a345a738e910ff13ad434c010060b52e71804b325327a4900a1351cb426eb914ebcf2a5cd3154d6239c70f2e376acbde961b3b56e93d76102edac519e98adb3c6d72660ce1af704c459abe19af6c33ab6cd5a4d009bb53dac93d86d9d9900336b5866cd394638f1681a60a8738cfcb28409f4b2065ed69c else 0xa0fb1a725f738e919ea601863ac7c8357502adaf81f535598f60a52b9882299892499b63a8ac4738e9cafbf8bd652ef3b57dfe9caef235bd86432ef2355b7ff59a7c6dc3307c6d399e248230516d31f37b0d7ea904f05ed3df7a874900ee35bcbde61c239c7c340d30d43946aeed9bf0c283c0d76bf07acd39463cd1aad3a56980a1ce31ee60e50f7508eab59de28557dfd4091cbd06a3d7643dc2899636c750598ff4e2c9f0a5877ec3b0794ded9731016318fc57ea8b52852448d8e4895cbfd490f1b2f695e7e5273493c0c36b7078cd39467a9a0618ea1c23bc6cd7f64b9e80bf6be8774d0d30943b817bd760ef9a738c7cd2954d5145d3002393d43946bcf229ab1f4277ada2f45d0f95bb16ceced32114eeda0e0818eff3c1ed1a010143fd50b66bf952d743d6ae39c7c887a77afc37c2d005c0e04100434b230c1e043032688c982f8160d700ec9aac473ef14aa7b4a2cd315249653d0229a2bc99308a75adb2f4e52257d7d289283b6f3d94eada0e1ee37d3e485d23780cc228d4b54052b9c8d335598f60bd3cd5e31f80a19f3178d8189a00183c6c8ccce911b73cea8824bcdff1de91784a2ed4590f12f9b986707dae11d8730d7aae3100467a9a0e61a8eb61649d3c0137d7d0e69a738cf434ebdca3451208730d60aea9018666ee04b25c03966bce31c2c947d300439d6364f5434fae7dd7434daeed846b0247ae)))) else (if i < 91 then (if i < 87 then (if i < 85 then (if i < 84 then 0xcd67242b92324a5c892c1aeb914d71457d4628a594a4925ab2a1eb89adda4491f20d5d4e6cf1449498b2f3b86826b61dd8e36151a57cb4c4f62a11d8c3d0a5c4a686ee24369f91ac74655230f1997edf2e98fdea94f8a9f776c922b67adbe6ad88d8dee485f63adf325eb2c251191c75e1b05f5de1fe61b37566fcb0518aa2e98cba3808ebd8596b1f7786a683d8a7917d69bcdf4bfe9542d82f83ea345c95acabacbecaf57bf90968c34644e87b92584fa51c45ea28a48f58346c4331e058bf473df47aea753ddfc2d5fa9bec1736823a4cf04921046c6163b95ad8f81288858d7fb92fc60a1bc19d78c9c3440a1b0151d8ea9a3a014ed8f812c084ed7d6bc60422617b7490b01126c0085b1d5b1a57d7d4090cc246a1664ca00f36be62389e3a116fb7cf1c1d6c703570efe3bdb5ce4cc018c6574a1287a982d36b1224320938f336b5381eb2d3fb6510ee80a1548f59df9b2730041b846093f508271f7db61f9c50f7eaf1a6073cf1b06dbde6aebf297558814d63e24d1c8c61e89efa428e71ebb0add7249001db72e002069c95d9046c713deb756a4d0208b0e96f1dc32460aa7310d87f0dfaafa901467a7a1a612803606498f62bfd08b4bf06f6d7d400233d3d8d30940130325f02e1af01fc35e718e9e9026028688cf032ac332e8e17ea161e049e5f83f36bce31c28996a601863ac7c8357cd737f562beaf31398121 else 0x567334f98507015dd92c975b862b1b752afee309c8caf6f65d5d91dc3257d968ea04515f711c3153d9629bee192f9580318cf72bd5239133cfe278ba8ec0a36c7094cd3946b2c2453ccfcba22e0086301131058d91639be409e8c9863cd9d400233d3d8d30940130326d026eb2a14d36e718e9042b59ba00180a1a232bc4a06b9b3a012ed9b0259bac473ec14a96be77cd83b6e3d71e66dbdc593deae578970812d42a52fcf283473682998849646633b2e954022eb2a1453635c0484f4f230c65008c4c9b80886c08914d0d30d2d3d30843190023f32560211b2a64738e919e2e008682c6c874ad338e89974a40403604c8a60618e9e96984a10c80916bbe0b0faa06d1036a8a407c6c808f4dd6239d70c54b9b63a8ac473cc10a57b6df981e79d02275c716d3764cfe1dcf3e21301d1ba46393f508a4740a2f71b9d01cf1b41e286fe17272cfe5a8cd31b28ada5798ca7a8494545c488ec8a740dc033966c2a836b6eb16611da22f17c5c6962fbcc606d7d8028bbe2ceee9f0d643a6b1891e2a8d0d0410696c99efe0315e57c5f5467904c78fccd80289e03108a3cad8028b30da44e5a2c8d8643d224a6c892e04166383626ccd317e44d181c3d0e618f94d7aa83c56c8579d70f10fc010291ed1cf18b031d20f23130a464e3f8c3de76163105716350130fe0f83f3b031889799d323a6edfc25f6cbdbb1fd9200546c788a) else (if i < 86 then 0x7655b4d9f74a52b45951b4bd76ae35a5a3e97b3db160f149dc8a688bd96442b4b58c973c4f3db4e9fb99746853987068b361d4d0561c4fe0080ae0160e86b69a35d742db3ec344750bb113dae86725b4e9443db586eb0912c8a08dfb5080de1f188109da7458af491358a0adae779b7b0203b4d5a409f8cf565327d85febf69b399b7918fc6c04dc6743fb6cb21ee9442b5dda1c43653df2cbe851db2fbbb7edd726fc663d5bf243048c617ca522d544f36c0433bbcf3491f59b8467aba999256a2a81dbd9603b1bc161a4a73783a10487916bb204546743ea6cce31c20996a601863ac70827d7754d9a24cdd96a0297b3c17236598f78a205a74b9b63a8ac079515acfc8922c4d9f6f0289eaef38e2758d7a9b39e2081bad940379b1a60a4a7a71186320046264d206d36a0cde61c43759d7b4242bd556a025db3816b36598f7c85522c055336112feb417a909ea45789da1c434d5d4c653d086661b0a34f1411cdb6c3f46b3f2cfad66f7bb75f1298990d32b3f98c7c1229938249633dc2a53e239d544aa61c94107cbf13e46569da2f8b7d916a91a1bf3d4dccb692c46c361fee61b61492a6dbbaed96305bcb7819eb8c97e66bbd38d2f1981d91f6ead2443e9bfbced07410fbb48c8fe6e41fc32d3c88bdc5e968ea04b5f0d1f6e3d4af254ff652ab5c2a4657fd3bdb8edff8e547b36c446cb318b26c04cd1da661d9889c else 0xe365fc8e37e8da767aaead26a8356f1d726d75a844944948276a9d99e0c820a05b1b726b53038c7c88d7a19e4618223d95290360e49a04546b436a6dce31d2d305c050d01859274b92676d370812c8ac0d98b5111c463ec4eb506f064326973225388c7888c7618e61527562ecbb072310581b006b53038c7c88d7a1964918026751a66a804130b326f0561bdc6a93f508d64b518a57be12499b63a8ac473e391f2aab7e071ebacdea6889484d3a0f600409be5caff94106554e46dfd8f33f48047e6a834f6dce31c2c947d300439d63849769be358197dae0529bac473ac10a246d8ea1b21ee16596d6e18f471cd7aa7f3c62de0f0241a3a88dd09960508fe7081258a80d0ab5111c463ec4eb506f064326503225380c829904f469433e6dce31d2d334c050e718e1659b744d609d36a8d326eb9149e11450424a56892b7138e26d3d4a0fd3e3f44679a63c83a336c750a32353598f742517e2693d5b98791d336db1fd923c6296b5a9dd306dec4d5d389e269918b7febe4fb7ad3f5024a259daf25ef36dc3316bdf36ca99d27695d2b61ce3fefbfb22c60deb3a698378bc1c32fb3df5d0192c438f4920923640d2e63382154a3125a88495fca2b11eea33b2954cf9945802705913962450241c6f5c5ff0a049ae8eb6fd3e2ef5a07d7aa32d4d5fa692d7f6d53095a1d176ef5fa599a1dff5ec4b06a31f247bbf8778d8749e)) else (if i < 89 then (if i < 88 then 0x81a3375306c0c8c02812d6049c6e43d36db21ef1642badfed3cf1869f29f727ac4934690442bc3d31e719a3f62db7a4447ab7bc64bfad1236831b711b04edb7c16972d5d673d419e6888406ea312e0b80d1bb7111c463ec4eb50530543a65833f5358cac9300c36d58b8cd394638f1e8026028688caceb3ae99ac0be6dd0b74dd6235b99944bc4fbbcaf3789fa19438dd14c393df24163454229f3c2f1c22fd0ec7509c76b5ba088758abc3033cb4801294a08d14940da3644dbe633f209572805efd39af1824370a210827a1df78c68210f3881abda503a432fcbece2746db32f3d04b7b6bdd4ed508e562783b5ad65bcdcb16adbb3b9e0a0e30c76bfca486db3df94426da3eb95a0f680bf529a5e3d6a2293083fd2afb6f9fb3ebf972470681bb5077cffc780695d33b13edb588f4ccf36e5500c9dafce7aeaf504766cb6d5b6fe1230b30dd6b97f945e2018012fdb4860cb365dd7c9665cf47cc50848d9f6be3a69822ca1b663c677a522db080cd9469ad20de9814d45d83afc78fafb3213f05bbfd4e1505af96f1020b10d23b6a901463ec4eb504f230c81cb2d5306c0c82450611b286c738e919e2e008682c6c8146ade7c5e040a6c03816d6a80919e9e4618ca00189977c2137b3808d8d786fada9c63a4a70b80a1a031b235008a2f81f4da805e9bac477afa1943393dd2cb27c3e2aebb363b5bdab5bd2823bda3e93d else 0x88cb386ddc78cac6edd56b9df5f0b068dc5c82c68d80336e14d78c5b5a3d88300164dc28ee18373548502f43dd306e0f8b00306efcee1737c204598237815adc288e16372b1cb19045f125e08a5b7da58d54d420fbe5fecd1437822449143702a0b8312d33a4f3c53a0299b851674f95b8d50424710b274d0a94a618aaeb19139c226ef965cfb843dc9ef088a8a926d04be26575047a5fb2042f3bdca889319ed91c6eac4de00d372b2dc4da8c812a0268b8a58985c8d704c4707b20f7d67b0d2fdbc2eddbef4bfa45da78d499fcf809123579a2d65fd20727841b4cefd30bba7a7023b0835b7241c41a3f66741433abc18d2620831bf99a400b6e7c1cfdeafbeadf97f7cba5d089e0460004375d67ac07ab08b19e80056e3a770211b8e969635f5a4288300924e0469e40016e69ff20d23581ffdbf8ebf597b776f8b7c1af759b58efa0bdaef397b52d72d14b2274c9ebbd7abd679cf86d27177e5b0d57325ff59954d7a07d0d0fc3beedef59fb0d6562bfcc04b547baf8576a159dc3e42ccd6d1234618244c5efaaa88499a88f59da724bb8f048b94827603bbf3c9dd3c2927aea3bf4b7c6e56d0409f826c9dba8371e011801c6dbb0789bac473ccfe4ccae6410fd8ca19c1e54169f1694c493298ed593a4f1248fd4d5640934f51179c2c530623bd84bf2bed4e73562f565f0376c12f8ba0d5eb7a901463ec4eb504f230c) else (if i < 90 then 0x180433633a1fa0da1a590e55bf5cd07e5d619e12d93014ddecb77e87ced059fbadebfd27d3d02d59866ef7feda398ef7f5d3b4e7dfb7d6f5a190d96c7dadb3aef55ba7f7b71ba2f53d16469fdb5b076b93cfed597c6eba4f3dd8bb32a373f1655dc477e45a67e8f5f03b6e106932899aff189f5b42a4b524699aa1b467b0b4fb31ee2f436f84d0890c42df1c436fc6a261cab971de24a8c4deb21ec597d0b4be505aad282d162c2d7beced36b79ef192af5a4534e341229444b051b060cb63c35273e3dcd30c42d82618a956b0fdc6d306236282689a24589aeed81b666e3de325fb32dc66c7b8c7058f98559af1bc9e528848f3030b663a368c30b786c7cb3de3a134832a14f137087e2d236e9763c5ea72f31924f620861123c120c78eb9e546f0e0fe673cc53142d7749134c3b16164b9810cb24f7b8c200e1e85bb5e91b4bdb1b7acdc2ec5af67bca4a337968223c1df20426e6e63a419c47e4d2194863646fe06a16895089a4008ed06ccfa1ae34b903c34ab5c8bc8850fe2fd2e8e207f2d41c47a07592460c0567263c29030806938557948650eaa3c449506d82534b606925bc24181fa5ac6cb4f00233782788e5735469338de29bcaee104a513eb299d8fda422864100520a2f8476c03b9bd52420ac8ad3e67b80e77a8fed4c37e0aa03da6ed3731c6c604eb5762c7cd5ac72d0b632f950ba6d7db3a77dbaea76b3e else 0x49649da59b6b297e0293bb417237e718e928c43ee718e9e5faa54d6582d652e16e493cd30904ee06c0dd643df2c996e2e993f508e7e2f076cb33d9edf63ea3dbcd396ade7cc51bda6bdb2dd6672d159418a4ed867068bb1164294484279c595c50cf9808a9e6827a2aa58bf572d4a40bfb599b1c0459223b03382acc20c8132c870bd5e041c06737f4ec467018f1184b4526a8529a2a1832518b525fc3c8279d1264d23bc53d18eae78623f3676d726431448364b798a00d1e2f95cff2600c1e043076bbc952c56e30c3e0413186689e423a0c75e8862316a0dab46d9793efbdebf7340181dd180b506d2e40b52cf1eb761cf900d5c22977af5b72a05e378274d689dbe0418dc861862321a0dab8d795eb6621203cbc13d74dad00e169fa7e09eab177efd3225eee2f8ba810ee254fbc8c894ad3ab935682047a7503af6ece31e2899648cfa4740130844d8952d018b939c6ae373c480f3c6202a6f2040984ea0650ddd400233d3d8d3094013032e3e72040a91b2675738e919ea601863ac7082fbfe46983070142dd2a48552e24c83308f0e9863ddd080e231c991e49a9fe72d75f026fbac164791050d30d69bae10c463a22d7474a4b2f0c910b10a5aa829119f30c025bba414b3782c348472637527a331832c9875282c38887781c665f434cbac1e4611ce946c0549800906ef8d18de030d291698a94de0c86b2eb504a70))) else (if i < 95 then (if i < 93 then (if i < 92 then 0x1b447a93f5c856bc9229aa28de11598f782594e0cd2297fac94513bd85b347bad2aff5d0436f3b788cf7f950e8cdd27523e03108a383de1249e52282de643d9215bc7cd5e31f80a19f3178d8189a00183c6c8ccce911bc711d0210695ded66b4e422ee78e6bcc5e0ac255833889aaa13ac5dbf24c8e7206cf235f1c672f64b255813c31a8e0a13962e246ac62ae3275bde8862ccaee693381224de7a3e9b3561219ce5ebd66cbed7aea937fff6fb102a97c91b7982311176377191bc51cffa4b709f96f1113bcc4c1d96460c8bf8b827c0c71b6ba22de1638e893dfc531c6ffce98d37026dbcbd113a064135e2f5687366bcc16b3cf73e13e38df90e1f52bf59889ab7ca206a2a1f08d094623c2eabcc14a5c54f3013714d558e720f023fbcc1873735c00847e180300046664c808637ccf0e61c231cc500021a23bfe4f597eb30ee84b77a1b264388db8e297e0220bce1833735c00847f1fe310046a64da0823750f0e61c231c05f9071a23f3ae6380d43ca13a899a4ac07f37f4efe61c4369531da0b574bf5bc0cf7402f3bb417e37598ff0349ea97db767ecbbe9bcf7177084cdfbf142007cb751f7bd5bcd9ba0263874db04a877c3f46ece31d211e9bc9442f4038d9159c6c18aa948f19b43d0086a044123d0bb1b787753038c70148c9f1a6064c204647743ec6ece31c251047ece3132859ab16e70a5bb115aff3dd5a9 else 0xd021ee6f2a4314d7fc24c1fa76e75a8c8a8eed6d1150f5ad994fa2332640eadb4084931026f0e95bb19944d75967528ca8f71a7e931a62a6df2d3383600b0c810b45a53086a13c9a251e264d307b7a04b74c27320f93c839931a0fafa12383092ae546561318f30d62be39c708472103028d9129d4e475428ff7415b436575f8894c60631fcd88f318fdf58f172186cedf37af1fffe65f8207cf78bd9ff5e6759a80310c918850e9adc32460c60c371d54fc3d8380876fe8f04d0d30942f810bdf60e19b730cd56bde298340836f60f04d0d3094f0cb2050e01b087c738ea131f5378910e0ef0dfbbdc97aa4a7afe183e32c84ea49ef2c86de7b238e7562268a65a24ea97c04ac3326b8276ae69baafa0858f706ebc5d44fd58ca9058410d7dc1b81e5dea0dc9b738c70149a89738c5c538f81fdf676435c6f6ff00bddde96e375223eceb6371215268a93ed4dcf31887a1358ed8d7b02a7bddd2430dadb7d93d85f6682af30d75335ff1d795004207bc3636fb21ef1c4a3f04a643dd2cbba9e4d10635ae3007ba34641bc52585185e68997ba13e4193bcd482b34410269bd01ad379cc110b9be53ca98a719d1853e1911d7d51bce71f566fd81f88628abb77c1314a5b7a612b419ef14fe2690d41b907a738e119ede357782047a7a034f6f6a80118e822161008c5c332610d31b607a738e118e0220718e91eb9a7cca2030d2) else (if i < 94 then 0xc01886485daab46ddc714f192ae36710c87a00c39bb0f912baedd253424c0630e409decf17c27e8ba100e625c1e327a08456ddba5165c562abe524c03800f3f2b3951ea111d53791598592c6f22048bf57889c88581377bde83e924d2700182a9f32a88ce4612404c1eb69695cc9a3c218d56d0e0969b25910d56f5df5914610e2cc7f2340fe1b69a2a69979ea1ee975dabf11c0fe8d745554fd1b81e9df58139fb7dfd8667ee348c36d816c822fc1d3dcffc4fb1b332810ed568d10b8fd8d3581d9df6ade045c7f634c40f5375d674dbc5efceab4cdcc26375413546596bf112420f95b3c7190bf914f19142a42bccca910a30910fe86c1df9c63e423d2652a8554c83906c1fc922750f71be87e93f5489630c4548aa190ac47b088e761be211ef61bcbd14b96b243dc112bb376a7f59fcbfaedb6a96307d37a9bd46f754dd3d36f8f0c816f9a967ed35f824430e2efaea92b070163182251a5d236dd8f3b41e5205eb783310cddbfedd2e6fa914f192ae367a84e2d85f6074bce46048f8f47af07cfdfaa5b32a9ac52ac942f6d943b2d227e9a40c46f04add3f54a4be7d630be37cee4663d31ed71b37e98bf6f3abdd7c35c433972bfdf548962823c8175df78eb441eddc495fba633133af3a3f4b6be9840b66fdcc7a9f988b6715733f3049a7d6be376376360c8be3dae04ae6f95867dbb0900fbc6ef7e7de34b60d7373e else 0x1c6474c1bd7dcaa057d5fc28258e7c0601d9c0203630ce31c251048e4063e461c1ab5ede044a0303d2c0c87ac4a3a01b717a84134f86ebc0aefa7869f23a15f451300815220aa1c81daf3130712a6bf5faad6d9a24c2c05018a2988e6dfa0b0c1dfeb2ba3ebe59e5205cc240a854c3d9048c618854b84ad3280e25078430b305c4a2b88bd8310b04c5b2ec26a80469824ac1ad2ab9fdef5a157bf909b6c050983b32f110ccf220c812bcadad556d1857f3eb04b587b0a9556af91cacb6fdeddc664c29210469022d81a1ee702a81216aaa6e13244813068fdbd4dd80a8b04f17815182fac7490426526537b387c0c0213004338184c09c841018b244480481a9a93b5aa9ab97817ec010b409e003a6264bd424f6baa6ea50074c1ac082f18a6082be8dfd27ccb900cda6f41302dc8049b60d9845679fd46473da1162d1bd2735e93bbf943818c13bebc4a3b91dbe870503a68d3ba9a9b1129474b8808133510f535645d57d7a058ccdb90226f46477fcc9ee57d9af2afe8f2b050c855076eb044001834fc038c70896b059550a3791730cc2660e6a36bb48c0dc34a106f3d10ea4dab6590f42c004dc67925f02e02c55a5a499bcc630136ac78348f760fd070139c0200e303431c25104896862642a32ece67b3208900106638091f5c8275c0a1991ac477ae9e43a6faa3edebba61e53cf48d242ee784d80c95159ab1c15fe47)) else (if i < 97 then (if i < 96 then 0x4c7f5fcd4c413b2a2da1ea4014a9e8090c263363adc878f59ac43a93daaea774f682a9790a710479c1d86c9389d270cac0ba6044321031f3fa7cc61b10a56a8cd51c88f1c4a2e30f15b367555329a80fda82e17fa20fd9c4a28b0fd98c8945c71e22e1e8c1aa017dc39405d3561eaaa7ee54cc474d83286d513247ee78bf82890459abea7805436c5730f9ad67d34a1ea0db57d0a19f3fccaa3a57c1bc347bd72b41825916426c5430242831b397c014be0b3714d31b1851526d487f93590ae6e54d246b0dc5c51e05f3928f3019cdc768a32182c71dbb0c8207cdeb4a51b272f460a9e68200c3130c27bf1a0a12efb09860a173130c0136c190409a605ef274a123138c487fa1e7d1c902e1274843bb2dc1ece98cc3120c012bc1285340f49243404c5d3dc29b6f1b173d5c93602eb4100125c128f3ff40220b1d53475ef204eb631d9060f601e72318f6addbba91ec97bdccc3d43fd00886209b3932ba25013082db21855ede8f17e2d46d7fc682422f793556fd7d10cee2477c19050f021882c18560080e231cc5f9c8d73072caca781360100c16044313231dc5f6482246b4ca729dabb29afc4b803f30d80f8c738c74843db052288f4063e478d2fbf688c7ab973509dec0fe57f127878c26763b22101e188007c639463a22d1af52bc8e406364923f19048c618894be4aa94824681335737d9c897c0fc35e454d193e23 else 0x00f77e21c2c3e78408e37359ae501d962b4c8ff86929a65c11922e8730f4b91bc2f89c932b6ae12885cb4f8b94c15105576f7045aeee22225729e591c28ff020c9c715b50ba5cbae928e2b954208231cc9144c7464492574e48f08c655fdf7622caeea76598aab1ae1c1bf5e3eb81157fb5b1888ab74b7d2e1ef7303848173f6b9ffc1bcceaeb39f6786f51be1e607737f98bf95b50f860d8e972e7d0446cab396b8d3b8f0c1b884eb9aa3662d9cabb7779efc1ec3f97e2b03a356aedea6e6c1b42f44a43c989f4b1e0cccef41ae7830490dab9109bbb7b6e18081368e77302c95836a4bd0581083b31dcc71d4714eb348ad0431b8d7c18439acce38d6c1c409c426e85eb108a883d9e10b09f4489db2f1ab01c3e7601a1eb50d1204c2ec2969f9b059d1dfdf12902020994e7230f59e731a1df91bfefa65e840ae70306aa022350c30d80ec6652a0c385edf60a219d6a603f472aedee3a792f02137371884486e30f51e5f0360dc79c72aa10dc63ab997008295a65ea1da1dd582504709b504724784c45a5e3facf9a3eac2e81bd5510d86afd90635189a9e06532b6fbbd65f8244b06a7ee7c920f23eed91eb36d6af2d3be9b82811756a158ae5283a840a4aa81c10e5288af6c81d4f653069126b7d3a19ccc7990c268262f133dcd1a313190c61ea7844241dec70440409f2c4338caba91354e1b7d7b741dc3014d14caec9) else (if i < 98 then 0x81a5c240ec15c25ec97a842b97b25cc4f54a2e1a2a4c387beb21ac57ad877e0ab383c7208ca85e7db948ea955c945318598f78780f0835bde24f87965e7dc6e06163285164f48ad323e6dd16f48ac04961e0f30a3daf7c4620e5535021742085892bd9d0d5bc32741c854987d06914668f8b605ec5451785d9813d0c1dcbab6fe8545e19ba88c2f88c64a512a16b284c36f1a187445ef1b808e455ac070fec61e8385ea9a1d378e533f28957fc43063f335a95f00993f91738627875bf2de9741060270c065e41e095700494ec928d8bb08bbe4bb70bb7cbbdcb2addbb52c99b30f98ac1e5e572eaf2ee22ed12edc2eef642c7eeaad04d13260d978f8bb24bb2db111e2491bbba0c8e0277d4b7fb2a7dbb52c99830c2114961b818ba5cbbe8bae4ba503bfed7a3d04dbb5aabe5173a68573d23b924e6e2ead2ea78840749c8ae72e82854479d3a5569d89570642b1c9750175017ff7a68cf48c345d325d3c5e8240c5cc44998f8dcfe2cc5d5bd564722239754175497353d22737146dd137554499130c211ac74ba703af8e3c10b9d20617a06cc3f4e4478f8dc1e617c4ed2d5ebba36eec38e3004185dc1f4b938c2f81ca2ab4be22894a34e4e551a74a5921a6184235fe9b9f01cfbf1a03a1cdc83273bf44518e5858ece55a1db224ccf605963c481b8f7704478f89c9a2b5497e60ad38332857f913e96084320cc55600c36 else (if i < 99 then 0xefabcf8c56254ed0f6d6e432414b8609da4b167c86c12468c9b808bb607c3ddd198604e80c8345d02857285d47417c4c8e6485a01169f28ee00441634b58ed0ea73ed0a813c7f240abce5d4b77a0bdccc5514ccb30c5e2407bb7a83c5a82073765987c1338038d78a90cb4fa4a956ad255e92e1818682e7d817653794c0bb43445d7b29ee0e1f665b11bc310a8314c7c533ba7e9620c43421df17f9c9913022d8e09c530bf7ab9b62712c3b4ccc9f152810d68c96a40830919d060121686410b68c75840cbedcbfa91419080164e398980465d8e870a0102c350a524d3008d614b08a2bf30a000adea24174980762c02b49b9f50890134c204734864001a0102d0629e774da0ff15f85fd1b4ff2acb45e185e1a9c5f178aed8fc2b02d98501fc2bbcbf028d915f1d756178b858faabd118f04b02cb8581f82b91920ba3e7ccc7e35ea6835bca7e35edb05fdd7fd3036ee196fb72bc4c04965f25932d0ccc66c7af0898187e55691d4b2d0c1ceb7e5ff1133587765fc118468ee5a2db57f53709782a8a7dc53d81cac2f0ae09b908b23070ac337dc55c13de2ef415cced3e5f51090c16069aaf90f90a344678f98663dde42bc6c1205f11b02b0c1a5f81f195ac47b2b2955f16a0732bcc7e9f1fc0c11111e0ab69f7f7ea7656569874ec0d9dde2bf2f82a0cec5e91c0566120f78ada2251e9dc5e3113507b85b457991aacec15 else 0xcb4f3013e80d2df39cb8dcd06a02b6a1a136b42c176d1ea69e5a1cafe4161e04260f03d5d0901a1a688cdc92e3615e9a9675a2a1d12fdb62858721307818688686ccd04063645967191acd9640de6100195a9b5baa3b4c56c418dafdd29c0e31343a367485a1b52f77027fa1511d123587f6428bb35c84171a8bd9854680eb30980b0d72a181c6c8b1eeea3034e3850781a8c3002d349c85e61c23b7c47498f0649dd26162b6c1bc42234074186c8506add0643de209568e753d87b95f3aef6343677398518fb6a7a5d0c803e630380a2d03471085464162c4e3d00185f62601074a0e039ed0aaafea9662218779f9894a47131a0f9dc66108c084b6bf544c1c062aa17165e024b4745143c6ab8484c30024b44a92eb218fd0f80966826f4d6022344884965d0fe11be6a61298370c14423b78e8ed2deb0a42e34e20dd3000080dffa039c78856763db40f9aeb2171c384b3af40e81eb41508791b6607018c0f75481e34a843d986018dc1f325306d18a8838674d0643db29549592e22074d2e5a364c38fbd32170d09e0e1d1b66878df189a26dd0882261c3707a84130ebff337e9773ce48f222b4580d63058060dcaa0f98c408a2a79251b3a62d00cddaa61f20929840e18b4a0b2c745bda0c545a486d9813d0c5d2e68dfd0dd8266e83c0de333f2154b844e16b468e29fa488b3344cacb72c23ce96c43d1a26be43c6e3ec)))))) else (if i < 117 then (if i < 108 then (if i < 104 then (if i < 102 then (if i < 101 then 0x82118c46a8238637e12f5a4bfda23d9fab592c5fb48507016fc418eb460c5b02d988a118ced83562f49a98460cd445ab0a2e183462829d8b76f3f7e657fb06bd24408c187ecfeb35897feffc6ca9eb37335e11a3560c7a8961d1a8044e1143942206bca22ddb15ade55f7850175f9b78d582cd8a4620133180154da44bc464b48a766743278998747d77beb9bfe33520041011834fd1e0299aac4728110f13b35c74299a5ce487986c810f319814ed7db83f1d7a14ede9901d628a0ed521a6e810a3687c47a268248a0e45238adc10c3e9114f3a7c7a100f4a097493c01862a0271af244f319991452724a54c9864e4e3443978598444aa570daf9df4b5c1462784f77269aa73313eda55fbe62fe32fcddfffbc425da4bf3ba9e4dea410cafdfb11e9faf6f3e65bc8487231d2f5b2248b4eade153b41cccbfde5925cc7bc3b936e44233a10031ad122eb92ee826520a67d597f1ce888a95e87130462a8a344b4aa94dcba961410432d8e621ea2c1d4215a3a086888c69b80856869cc8efc9305e22244d3fbe01c44ab9586fc6190205a854a65e8aa5e17acfd303d1188c64f1c03108dc5cc0f53ac3fb48507415b3817bf6c8d1d7d6804e443ab60ce187c68c0ee3d349a2d01f5d0901e5a3e2e572517ac3cb4518f36a626c7e3d4be84f061901dda32ecd0da97f52303d2a1451275395e27a27d09d8c3e038b4ca925c541cda else 0xc8d40aa86d79be048a14032ed2b0451aa747bac295d301a23cd4271f2a03f43e85a3d4fbf1e079d22fe8434322add443e9c78521d2282d9d9f602632f5e1f15e420945d8986648ab096028062fa4c185344e8f6c0553667da58755227a691e7afb024131aabfc4698334611aa4b5afb00bd25c3d78ab93007e62f0409a32fbc4bc74dbf378f3f5efd2ed6ac67b4b30409aced0df0ca37f3474cc3cda4cff9e916b47d3dcfc682ffc11c18f06eac1535dfb686c3c335a8640ecb6ca472b78e82b898f16be52afdbf7682d237da5f494f1722f8e1770e14d088cdb4d0c5f02cfa319b34d0ce962cba311c66213438a43c7a3d504f168952bd62e08dedf7ccf4fc4badcd1581c6f9697f5c1ff9e2a68e1604723b2ac6b1ded255b2c32310459229675a3a3c56c893b1b3aced1eaeff7de618e56538b518e46c0dc13b04b0ce3b25ab0c5d10843179718f8d63f3361b12370ab53878d256625b1c45c79a311f84a0cec4643dd68a031325f02578981db68681b8dd3239c78b2ca23c36c5bdf8cdf8e12f3e6355adc4631718d5613084a0cb046c3d568b21ec9ca24e2791e24e64a0f8b29f40a5b1aed652fa4d196a397c4dcaf7ebf2d099824063da38167349f11af4c0a2819253faefdfbf76d7e99880eefdf0888dd471189953524061ded5e594262f477ffe1dbd218ade0a1bff57bb3a4ebdbcd6134984d192f79bc2326be24e4) else (if i < 103 then 0x2a53e42a4bd6584b535bfe4463dc980eb5b4b7a5061b2dcd52fe584f229f629ca5ed792a0781a9f38d6f31d85b8c5ae4e82509668da5f1ce40a825f0b698901cdf6383a505e752f7e92fffcd7a02608b217477a53100df4d406b31376d5d7e357502528b492842f5c2a13c919a3a742fe1b7b5f1a81e4399b8ac7dfc04dbd664c6b31890a64a2390b39835bc8f3c019ac5507c2136b9af42777c09b42c2675a1f671da0bed7b75bdfea48be19456e83e1643a06331692c08e398624aab09582cc66219bd304d2c260b083f9a244887a91dc362f8d7ca40fe4b82781bfa1e263eaf8cfb578cacb3286d7f97eedd4469757c2120e9fe78fdfd7015f35500c84df4ae981d8e75ec8ab9f5fad609ff9779385e2eb027cd583d6984692c9e34b743d88a7969fee93a8a20f412d08ac13969c1cc4963d6473ddadcb21edca4c59496b44963713c868b43a8a56ad22881ef2590ab98aae08c3d93469a605e7850d45f1b4431b42a06c4a455b8183a61d2820593a6f31322f192d612262a67c79c9ea4a54dc5bcd5d0c2c59246e095b498a7c9fa7a10309d9246bd9ed099099a0b0faa146983659246e092345892865225697a36747a8a49fac77bdc2369f5f5d477bcc529e60d91b47ef7a698588130ae9034c65292400717481acf7a4af1633d8130c508030ca1f98052717c892a07d4b621396692d848bb41204a3140230d67a481c6 else 0x13f26590a211e564a88cb9f17841a4c8116a36a10e50c6c4f78b3792d6a4fa1055aca33759d36ac64b18958c01ab69194da8d1d15baa69c4a9690ceb172e50c0e325931d32e6063a4dcbe897612452a0d02124fd041d284da3343f4a17a112132a7104ecd134a28e3160342d925f649104260102453e94bfd15aa169e14ba2f8a58c97f5c141b91cc591acb4671a2995a34e432bdd994682ceb48ae42a89a4020d8504671af51d6f6ca691b466da8db7b084c18578eb4a869199469aa026dbddc3414088315620429d400f6340655ada5292d61b7acb61cc1b9469e4993599f6d8400464187395ba0b0e49fb4fd262436f2d8c7923328d300114c6e0c7b4ca26a1ea13eb34f436c298371dd3081cd3ae2f84a8312d188d69242cced03018d3c8ccc5b41b04564cbb0cdd1585bca19846fa053a020b8cb17cce4a422cec04d88769440163c0615a757395105245241574720986d6fc17b356611a3f112cc2340a16e13bdeea17f3c6605ac62d98469088a94b3b485ec2cc044c6396be184887be180264107ec22102f9a55dff2eed3579b32fad7dc922be34ee6f0be201f6d2acd02fd92eef1feb0994977631203c38e5c51c5c786999d97769cc8c177383c07669fba8477b79bbcbff7bab2ead25fdb01d81e7d2ea330916bad8c5107bcb9820d1727f78bc5a51341036a6dcd26a02b6a511a02ded6d150949b63456b7aebafe)) else (if i < 106 then (if i < 105 then 0xef00b5c48d5c64ec8d617abebd1effa791c8f84f8bb20bc2472cff34ee2976a489feb49bb61bc391e24ffb2db5f0edc1c20deba765d005d701433fedd97363584fd70c02e1a7491cf86954e44046dc1825c88bdc6f63889a595796db98f0b346043bb99ab9255813cc51f1693735ae28ccb2ceacb431b925580fe59ec69a888b6a4fdb537995f1d36563dec111241813383dedd8c9a7b326107a9a95cb9acb953ceafa9b4a53bacbd3584f9087b8c8d388bb669b95299e4696e01a4395af966faef034127bfe66b6074380ac318c09803586a5bbd374d671e88d00292e4cd6c19db67f43d776da5d3f936a0c330db3d34853bab1d34803ecb49bfb3aed2c326acccd7a0259a711e17e1ae35611cae07a1a039ec6e418e0721a4302368d41d36912c7741a8998ca7046a71160690c864ecbbc79fa398d404963c0739aa01b694c9e29a431c0398db97ec6d118d27b2401dc4563488279270187c69027004e240ce0121ac30cf7bc303c719c1648b144f92624817ec6dc24002e228ca7701d3588fc54cf18661280670c0e4e9b3977c67027a0ce18049c0680d3643df2c9e7e2c81993e5227dd3e4a270c6ecf7fdac9b318469773c78d3823e725faaa88fbe9876b44933e606d04d8bfb477982d4c8c15e46e02ced9130f4d1cbe7c8f8376cdbb44f9a1b0f549b6631825eea80362dd65f659c5485a0aa78f4b66c1a15fd71bf7e else 0x1864a55679c94557a9f113ccc6a25223f0949a9ad3985c54f39896ea53526a4107d1cfe268ae2835022b8f81506a084a0d3446ce743ea9b18e55188190c7002735468f962e79d46fce1f2ff7e5789208d2cc4c5243496a9416258550b6897e9d80f809021b639488325223c13dc1e9f61d2311e93b869980bd63d0901a1852038d91533899104e86ad4fed8ef189203502ea8e41406a00484dd62359c94a56a6397dd468f6dedff7bb969f90a70210778454e4c21c0f838b768ca243478d2d72a823b408ff4f1e891e140ea84e5a1911ac169ada2ac75b76a104d52c0f758f561f2a6046ad4dd8d5fc7bca50193fe3a6be10fe6d32b85fd4e08b9a85e9716ebae451ab257ffc2c4120568c962f11e78a5ac983ca446aa5594d8f9bc4a81b456d1fdffcc9d03116ad193f49828ea1d9437789da43fd08f03946271b07d48c409d6374b235e39af50489b808cd31e4294eb3e7f811f53e131e6a75ac3fa3438d6c26e1869aa26b434d673daf0cca31891e494e6a4847861a0131d4c813a409d61997851a812bd46297aa5023af34a050e36f338e0935885b428d2525d44e1e045e1c0323d450841a688ccc9687f7800f6ad6879f88e99ac46a50e32952b3e5785c8041adfadcfc048c61889422964b3a11ab4960c131377d02412d5ba8081438061ca8610335e718d9e43050639d79d008ec370612a8210235598f7cdf3779d61d) else (if i < 107 then 0x1cb900844c102e2f977195aa117adc5466e80de4c865e85d8d6c51b500876a026f9051db387e0caa466581aa391c1a641cee4f359841067daab9440619fd25ff85239423376d8e4c27a9c0c4258129c88417bc0ce4c8d5c92e21cbbbc925aca7de1202d06d91912500ee8acc72007bc953644910476e26e6a45ad61130a9c6bb1521acdf8d19a966ac0532df8e4835aa2a216ab2047a54cb3575c70764881ad5a8d0800c62547b06a31a3fb116d5aa1ed9768a27118e108e5ce748750d908951b24344b580125c6271ac27b0a1da9589e288c6409b03b1370ba309d548f0dc83bbfac710212d9039470aaad57fbff5406706806aac27c09f1a15d0e3e1f0537bae083afbd408703f06f3a94946da8f41f66398c309789b43eba9f1dc09a843e6a991e09e4076c88f018d8e1fc34c60f831d04e0dd9a93100462601dec7603a3548a7e61c239d7044721ecb814e3e4b23f7057f25e326d6c7e40c2a1dd9c9be52420d02e963b09b5a1e2e8d8e9afda86424bd20d66336356a1460ac1f4bb0a95165fcd49a1a09a8a6462c3535d20f958087c0f8188ca6564d62d95b2df3537b4580113e06d8666afc042e53a302ee95ba93334530991ab5074b91a9e59d1aa59ee6694e31359a74adbf258fba0de0584bde1c5f6a34eb09065444804437161d10f9fbd62b3a1033a41e83b4d446421b6b393240965a225197e35522ac49a421f4 else 0x8258ee6a7c765ba6e6e8d238beb46404d8666480c9aec61f4047557c9430129d84ea053dd5d5f22a72734f8e91c9cd11235d8d44e86a693257197cc53c5723c9b069303238231a231a97ab05e58855aec6347dc71690ab51f68e1a458035ae76cd3beef5c41057d394e1535b647c225c0dd0e3e10457232aa34a840fe2045ddf6a04f6562bb947e40ddc25c35b2d537da25b8d20fc0441c4ed922042f6f1b273d08ec0d96ac79a5da62b5b8d3581b0d532be56cb6a7248dab003b6b5dac74bdd8d55ad76d2ae23a133e8d34d64f8f6050a7808ae59efd34b64822da289349fe42dd59d3a2b44af2302f6f2893ae2cbf4e96046d7e9e0b44dd78684900dd371cf941042ed27ee782aab256ae4e221323974940e427d24c04656230f5b7ac468f4b2b274dfcdf1ace33056bb61b11a4b25900f999b2cea210386d558fed8a783d5d010cefa3e1902eb9081c06ac826406ce1af5a0ccc014492f455a3e8118226e60d19c25402d890b945020011ab860c59027e83f17fc1f01382193218570ddeb36af49f1a7c02ac1832fc3cc465abf6303103090170d464b7cedc5661b2659f68215314817f5d86be3fd60bba63d588908ac9f62587fd9dbaeb8f5924ea6fd14d7f24300a191eba5cd5680e5735029e90c909164196fc0d43fe5813b8844cc00127f77b0cf82301122a1933de8fb75aeed786fbe9cc3c35fb5194883bdea66a91))) else (if i < 112 then (if i < 110 then (if i < 109 then 0x65943d2ed2652d2e0a954c38ed86eed6ccd0d5b266e83825e333e209263e2e82358b8b5c598bf5e00d1dab99a15365cd6784130f45a7669b1e311625e3744851323b610ed40ce60c254333e0b67d69a7f94926ad9235027b9281246b90345309923595ee2413ac9442e9925cf64297c85aa183934c4ad95532345389903595d624231cc98ac151ad84950c1c5fe8f8cc0a9d1e6b3d835709cf4c253bd6842358c925b8c4852eceac678496cc12634a327091946476aa8466a69293648423aa241538a7505e9f1fa948327ca72dd65ac66cebcccacca2622d18acbda64eca4c7dee46323ef764f6d1c19aba2533f6ef63fe5891190f1340914c5c742299580f9e298d48e6e54d4f59a21c1db5eaa88b8f3a4aa826103b021b72294347497d145042d925ee7828ac8542e4523e97d673698a1f3011d6560a618d54b2a366120a2fa10841ee781aaca54ee466dc056bc5dc5d3195a4584a42c2eaaa3908d6eaa207d6eaf7fc9adcc7c314c83d4407acb57cd9927a64901e19eaec63024570621dd5104aa6c82590ddaf46f66710db8e0c31f9d5f869aaeaa3aa92c7be5a64456e33a8efede9637d33a68ffafb9ad583422c728b81afb6eb8e2343352522bd83922a726383cb5e8d38e6f391e2f9a29450e5a027bd9adb52a78eaaf9d2683e1227e5b296bc11b63e19aff652f16a6fd948d6423c350d22dea81162a69121d6bb1a59 else 0xabd39e4ccd0ebb9e4c6d1caccbb3c1f1d60351f3645eb625803c19809f1147cdb63d094f86c06e8d04c13b194cb756bbfc706e8d00736b3acbfa7424045a2703e2d6de65c2adc93ae1b3972d81deb3f713cb6dcdd0e59ee92cb37210098f07e91db09c4c7df040c730d5d6588fd3d688c6c980b4b57ad8e8193f01c3c9a0b335749e11459bad11458293d9dd75f73799baed896f32fb4b9660499040dc6480d81a10cf6cf204d42683c0d610782617fdb52617994d269cfde9d05e6b4f87c426b31345796744d15d6b4491d764383df8c0664b39128640d564c0d61ad8ce0c9d5a6b862e6a32c9cad7de53d364dc77ef5e1cd2646cdbe58a26e3b62a094dc6d50d1dd699a1f3990c4fd8067133284437cca935c6e4381ec71e6ce1c7092d9301516be9b8ec5c71bc01b5c67af4b4869e3395c19f311cf0838500c764146e633244c66400d31a60ce28843b563199b796337e444c0628ad11244860e4ec59486b308339e53cce081224f02f99620ff204f4258388d6140ea23583075f020bad61e1ec58426bc541450e0203adc18c9af53097cc48fe6604c625e3e8419d803d6b30838af078aa10b8960cdc5983bbd9c880435267ed2d0ec6c84160593230a3861984376b04b164b0cddafbf20f07015ec9609a354c9bc945d1acc945b89209279dbd7d8be325dce62a99b662d608ac4a06c2ac41d8ccd001b366e84e25934f3a) else (if i < 111 then 0xa13230cbfda1eb782dd0115426d06dbc46c93a3b11b505bb788d2056f19aa1e3a70cfceee52288d7f62cf33bdec5b7ed125e23f04e9993c8e035c6836ee035c265befc5d23404e19ecbb867d5021e5bbe6533e28ea54ed18816dca40de35c883daf3d6d35553e6f1dc167e93eede137271e6a0d8bd4fca940929dc35b8bebe55a91b94326e50aebe12b66b2cfbb2c9a65d6be3f7a983fd2123feb859cabce4c3ed6ae1b0f551a74a99984ba58cfbc29432ac759b59ae6b3b074a99b72586715206b3ae912fed932a29432c0775a0ba065450c411ac91326fdbbeac8721658ae3215cb14dd748d2748d00206570e99a2570cbfa2823eb2a41b125804799657794210146d7aa5b88c951c6d029826aa928748d60fb127fae2df373cda63ed75ed6430f54b13c500409705146d99c6bdc073a2cca04ba37d7085451066cae810d14bc2ccd35da59440830510663ae2d13734dd685b9c69640116548600b148961b966e8ae5c7b999583607df04007eb231ecfd2c2c55086c00b6560e41a8c40d535c263a514cae874099050063bae610754f006355b021a94418c6b880155b7aefdb63da5b846f81d4fda753c8e2d508640026500e29a6d734f786c040228030cd780018a28b2708d28ea9fccaec336cb9602068dc0fc64a0e01a14403d2db6cfed637b1a70ad7523f3dbc5fdb766bb5c7f6bb6dbaa94df5acfe1b7d686bdb49771 else 0xcbb04cb21851e4095058c61afb804958863a0107cba004369488b2b63e600a9621102c830fd8f021aaaafaae14646dc0326b1ba298538628ce0ffeca1090800d12a284e15726a407d8f88e3706d8de18443d5047204114f5f391007b653000db30f5ca90c0ff6bf80f554dba8be6631bafcc9afe6bd6a26388f05fab6fa9987f8d2000ff1a8db9bfb671eea198b1daa0fe5ab0f4d74c427f2d24f450cfcc5f6b598ff15004902b03f050c94453f76bac1fa6fd1ac1bb3c56fd1a4102b99501f46b800e95ccf9b5972d81d8ca503189b0e3d7eab97f5badcc9bf06b6fc2a18aa156e69d42a0b43224205a19e4be660fbb7dcdb6d93e2f029895c1eb6bca5c5f63c9bbef32d4d73eeeb132942e6a29fa62028a9541e86b080d25eb3e5f738775be06ac3394ed5227e0571954be86ca50d46eaf329f1f06f91a30c850c21c5ffb2eb0c5d78429bef65f12300c3512e16b143bf2fffeeafe5e73db4bc7f7dafb619eedeeb5b5bb507aa6e3aacc6f674e2ed44a70af851fb417fecc26a5bd16525a2856dfdb58aaccb3385bdbe278b7e40e44d2d66b84acd30af5b245d56ba80a65e8a842f53415ca7ddb9bc1f243a63244ac437a8dc5f1720956148aa4a1d7dec01140a9ccb293cac83a9fd7d86694d3798da590ca10c00965ec26944d9d804c2862189531742faf057b0935e92a2a537fea565e736f2ee5b5978a92d78a91bc4640)) else (if i < 114 then (if i < 113 then 0xf1696ad4fb0ce732e4db6a2e43599cdbcc65629fdc309d4599e4b0b4284f2900dd37e855cd50a350bb0ceb892d12a0bbab9aa146a17619f671996136b1e50574533cd0700979548dee4d82c565d012dbc0c38aa5e1f1b23efe78a0a9f2522190701980c406905130e3170a818cd890318ab1b56918bf65d202ba9383e5f1241115576f19ea50880d0aa3060ede32c51046bdfc308174cb206094c183304ffcb085067413cb878d18b8650206aa9fdcaac7d25bbdeb3e070f5bcddb33515b06a769cbe0a40e5b76dfc020c5ca612bc66c999dc661db49d932b5a58934676c1988076b1713b6cc4ed9b0ed046c99ba8678b0361fdbcc9e61db97546b193b64803a65d8d89d602de3be3bafd7ae8dd3a96508d6fac7895ac6050e66b7b0759ca765ec7ae7362d53f3c260611be9d2326f4bb4a34dd232045061cbf7474d25c2f1460a1bf38afc946899d8e54f4668991b4f8ba0a0bfe4a04b6af9a33e11b6041e45a5f8138eb745d87a4ece322fe1177337d76699d7450d204472bf3422cac13d891c22cac1fdba1345800e366af5a3fe90e1604ba0ca3260830d6ca228d16f3880a1c14638590665b0a14c5436bfbc217148d8b1f6055b4f4696490e96f5c1812c51140c4254c1862a51150b12928e65a8ef787b1255157e241813401285e6f75952c8b02251740904897a031245f8211c41c97d24a8b78f0f0fca0314010dcb14 else 0x986c35b03052cfbe64d3197f024198411629f6e5ac64635d8b6807337566657ecacd0633d9f9dc6830e3b6245bae40f7dae6570f3a17cc305c916c7b9bd52948b6177383ee0433289960863afa58db6d391eaeee033335c3d5c85603dbc08cfef684811902990566283edaea1fc40593c00ce1f1e0c443d3356086f5fc5b026628950fd801665204bac1211b09ea9e604bd4549b2083cd5f86a2f89203babf1b8f180a64233eeb099c5f86a74e39e69685855f2644a05b39d6cd12138cfb3254bf8b12e8067c6c8438ebcb0cabbe0c65efa204ba3f25ef5aba18226e92d174cc9701b8e5cbb0be5389793bbe8c30e3cb840974b3d4cc6d044b827c9e40f7b0dccb040ca447ca37e226dacbbcd9cb10488e4d2882bd0cdb581306c4b18178d4cba95ee659ea65580fd3cba88ce77044cd8503bd0c4b9f9721d07919a188f332357502afb1550057db2f37799956a4c8cbe85494c64690088dede640636b77879769590fce51c83463230078195cc686cb517486fa2ec39640de65da1dde657ebabb0cf7878eee322fd2c329c64600ee32388c6de6dc2e2314b55d06e3d82ec39600da65c81320bb0cf5d8278600de28cb27f45f8eeb32c0e846653ab9d8de675897612674559721307599762775997617751989082d36c22c36024c97a98a962ec3bd31b0d8887667741989a8e832cc6f4297210074195cc586ab5136fb723b97) else (if i < 115 then 0x650672b3018b9b6de6e24a157b9b8d2cb9953238b6d9f86b78199fd24af1673c5f9a411990957a0376c99232432cac54a6032bc54f30ae8b0165a61856a94d67351bbf7e1649cdc61850a55a627505d7341b6dea20819f2df6bbdb3d37345b0da152699e0ed8496680fd945ac9a754319ed9f83370661376331bc1d9cc46a0a654b299d968fb04339b4f30a508b4cc164cd1255b994d4d5ef46e3a94d908cc64360225a5de021d89379fdb741fb391a782ccf0c4311b818d52d46ad266736c5bac6236da994a390af973bbc78c9bc36c194dee94863f620ab39164b81dcc06eca0144805b3a1a054c61194625b326e3ac74c33048432aafd183f5a285847e09372b85647706306f4a4a85447a57ec0e0657b064fca22b2c68ccd7a9e2203fb29e3753a94cbc612336648704fc01833c82abf62c498a9a987fd8c2cba96ad7ed5b2b934372d9badc0c50c9e6563d50a3f60b49801c64cead932299d9faf1c6e23b255ccb02c099362bd4fbeb2f9e44bcae07a4959832260bab251f8a3c4e946e096d49b71b5a4d8128825f5b2c05c49b9cf584991cf6a3ea828afcfad11336ea4b2653bb9a988532ac32d39ec391c41c265bc13ac5b530fc6a9778f5a6dfd29cab6f2a8d5a5b942d93e1eb5da31004991451f29831bc30c4b7ba46ada2903581766a883539893ade68e37d9f046aa2ed646aaa60e34d98046ea75a8b78f7dbb9d else (if i < 116 then 0x7972d34c6671297354614cdcd23493cfe4ce6952abee710a939a981d6d946772b73c6969e6c5d1164a6e062e0517d3e43ea6461b5b94662880a378c96752e3c4a4999826772598d42d302fda782ad2ccab1cc6b4684bb920cde42ea983290c08302ada229adc29e568e641d16603988d66b28b2a2e9756a84f2925d156bb7ade1298477d6b3f14cd18bb13cdb82dcf916806ad28d15b17a51bda069d8766ea970a380ad051c38e32faa87324ec085b8566229ddc314b5e9bf3da6e36421b70e87c5a58b3df161bb4bde17d7471415b30ba8f4fee1329eec384a9b7b78f7f4f79b8208f67e9de803fe5e0e75d464fbb0804688380a9b7db8f4a328867591f5fa103fe6cc02fd546f5b5b17efc365573d4ada3523e6af28b2ce2c63e5bac93dba5f4d91e746658db276ace8ccb73cb993138e5ccc4756cbf2d863353c6cd900c8ad911cac187ec089b7433036c1ba11011b7962f2b490ccc1a0119046302c7a5928318f16c380dcf46f8111cedddaeb15b2aede21b0e60b7b3ad643b5bb1ceccb05e5fec6c809d8dc06ba960641ff3cb789d8ec0e96c382df5c6f59d545a8aeaeebad052cda00cf1b6efdea6be4d379819ea6374c45bd3b7e9fa3243e549723644cee6320c0eb21401c7526f435fb2b9cc30a70c9f104b3d9d2340381b084bb581bb369c0f5860a9626799a1da54ca512a1f1583840871fbca8c9bdd6c094c6e6c else 0x6d9eea29b3b620ba1b96b53d846f27aa3cf5104dd6f67393a7eeb6cef4a9f194b2c5daaea9304d9758db1d0556f14e5458dbcfb16de6e7084fdd2697b6994207585b966ae361ab28ec389255e8f44e153abcda7a4632afcdc4edabcc83146cee149dac27ee28cced9430b6da6cc4456ba7623d021d5a6dbcc89d9d62197a9c6a07bb3b7dd5f6e6555b3193b0b7ae53cc48c26a1a09731309a3f590ac6a8ba77d25aa536f1b6134e56cc62dea14ade71de428c2de946a2b2611966b3aaacd7a08db759518c2840d9d5249214ce35036a3713fb53d8fa2e7d4a6e33905d3ccd63fd8eeac1fcca239b526539bee3e58e0521bff3e8fbb3868fdfb3cf49e484e25870b7387091d476d3cdd93c6a99e306a83756716a79c51d466ed6b464da236358953f5af07dc1270bdf270608ee619223183c1c141eb68c760d4a560e49ac9c8d1e8d874f9a66e9eb28e5b333c1c06de1e3d72cb89fae480ba29c2ff982b98f23db70a4665a2bc18cc5833f4ae8cdb143a220bddeaf53e559b82f7374d3098113260feefe19f332fe8917760c2b48d8ce00876aa99917e4d45122d8c102ca55d5329856a2638d600c1de3c3523cc0faca75a533d6d6a26391e28eec4e181dd08e76aaa1e160e61aaa6ecf6ef035d1b98a36303fb21899a8285c3ded1cac0ea7d1a035316a8199828c23415f39c1e3170dcec60bbd30cfd929ebaf47389b46533a9))))) else (if i < 125 then (if i < 121 then (if i < 119 then (if i < 118 then 0x0039639d7d7b58a26219d6e0b71f494b2c09f752b9b82bb18b73447571749c01232a65729c418772104587b6c5e40bfec7dfadabf73c5c4d672416e2d3801189d57b3821f79addc818195176ef788bb3ed2d0e1570c40cdd1b2a43d7669ba1a3e28ccfa04649c297ed8fbfd7b1c6c499b531dbd6c65041454ca530542a7dd9a69211678423952859177d97942f485f943f9e2e7455a80add946d3d23bbe4d445f84378f85c936d3ed784aaaaa50a7517efc779958e50a954649b7044d345dc25e6cbec47c0c736f8a07a93ee6dbba7f23dd68f3101ffb00a54e6997e71f88ac5d826e8606c1374179cd1193585d1870953b14d5804676c1070e00cdcc3dece3dcb8f6aea61443bda0c38d3d661db3002ceb86dd84620c336d6c3afd63d44dd6137438755e3ee372392836d75fb1edc74d8c125d85670d161fc2b070a50d13c8101d846b7ad8bb6ee928386ffb4fb0d93c937ac7ef769370ce1b23763e58635c30dd342d75edbc5d586edb04feaa794c3a7f3dae896da91d746bfad4bfd9c4fdfa79203de311ae693f6299f8037a31ce8f0a97733707d2c3e5ae7e1569eaeea7504663783e5534939e07827f72cddab75e4adc5304b31ec38463add0cc555e87c4ff58c98201936816ec626dc53d65f58489d9b09a9cba0ab17a617262cf694b0cbcdd8b0114e979d83ed8347fbd25c7b12ad2d91ee3e8b404fd1fc173ace533d else 0xdb84a2cace601c6567e832188dc1e96d2fe7d819606e63cf183bc37a24768628f6791b4c82ac39b13196306f23e0d719a1a8af337bea04206f835fceae33c01a6f8b15a83a2986be5351781b09c1db149d602a89283015eb09f0dd467d0beb0cc15177978a60becc119dc05567e0769b3a32ecd35aaa9cd26ebb1090fa995367b8876fb7743a77b82175c6edebb677329668848e6920cc2407013328ee63ac9e76da8cb571c1114c2a5588119a404d67c0741b9852591247f41431c6602e9d19d6d219b6de3250e90c4b0a630807741bc501a552abe02c9c1bb673dbb09d54694568008c453c5e240b156921731b6452f1989fc04467b0924a2d4ab98dd7c81d33b92d99088df0b03cee755cc8e37931070a3a038edb2e6a67595ccb898bb19e403f6740711b2852c524f8126848d56968e136668204090cdc8681540317705b3180dbb2a27fdba8c3316cdfb6b821343f1c6fabd7f230068f1a8446df44325b319a63b70debb6b138c285d0f568e60c8171dba8a142e8e120886ddbf8f72c21749584b4c94120da3644a322815acea01995c123d3c972863c21db361cd141e89818312a62c2b6d5080d523fe4d07b3e7bc0af9ee76f9f2232044039835bdb708b0a7e62cfd365170a533645d3c5c1a2ba384bcea0d5b6607562b26ed5365b58aa6d3f1ea30c475238eef1122cd4b660a1a8de2659e7699b9d41513bfc248ee4) else (if i < 120 then 0xca0888a6da5711fc6e50af5286b053dc089e943e0a3c223d6e5de1891b32a16fd39591f113c0c4cde0c0c8e866fd1119c745c6fdc241e2c6d2236e84300010b298cfe0a8c8a8c772b5a3088aac268b0c55dd996816885b3234cf50d1879bda7ba206f23dd3c3ad9810193f4f90e178c8085917879ba683c38d196db811ab21cbc0a43c232c0d379e62c870869b4f66b81dba32dc720ada5bf20c8124cf000c37a1e80bb79a6d844b2336424600c833b8c26dd059e1e674a80a378b1ea1db569cd4f9868d50034ef62fb7849b44a484dbfe19126ecc7c95c94aad8bb7287dee7043f18cdb0f6e6e3faa9e015960139a5afa024e802c491fcf019005bbfb7ca20ecf0422a97592c16dd0c5e036e8303cb3333ee81bd98467023d3270b8f7a02bc1cd7e616218826728b04f988167e893cac7acc78426541edc8b83424c681d98f618207003842a9eb1537d677aa2ef4cdb7c675a9a1e633dde3b43d0c24b748dc8271cc2ce3b23ccffb6673c16b8847663084d58786784e1dff680c7a296d029f808ca2ca175e08e1d3c88b5df96660beb29958fa7d8b1aa2e86604e31a3e9963b436c750ce0923bc3fad6282664bb0987b0e1ce08d3beed898e8529a161b7deceb0447d1b4b9c63689652ef8a41df96a18426a8944f42136c89607e544be0438e8738169984de47221c1ba67bdb7254e48e5a49f4381186209a0e6976863b01d7 else 0xa4b9caa6b0b2370a0dce7215a11c3849e64617a7c7dc8853636eec38a86fd932d29cd83304e22a3c95a55dbbe1004eec999596ca56125cb512606ec5893dc37a25a0975bdbb26bebf980dde5b6925d6ec5893d43b53011f5e8280b2438883bdc893de3d6969b5bdbaa4753166f109d326c82297b034762cf60bab255ec69a50c61b9d94cec19602865224fec99945eddc171e54657e4b45691d833c5893d737056b9514f1b010127f6cccc49ad2a06951b73fd5b45591528e3d3d2aa3789b26648b9791c4459cf1dadaa4f6a28c37444ab0c4e2837de3efde44681875a3228733947b7f60aba51f2fe8af5bb6237b96d3a9bdcd82a4633b9ed8f0dbae2c49ed9742fb95147cbaa6b3f49e339e0c49e018692db4a28ab8a99e4c6fc2b0811b572d4b67327f68c9b476e6e1eab5e39591e41348965acaa2719c02c5651f3bf5587201711b9b127885521137b86ca334c6e61d5fd71905b9a7d02cc60d5cc3593b17e27964c46ec1f374d19c0f871a30ccb08e4e386acd7d1277bdcde2f44317a550cba28a218bc2ad604d671cb8ad655c56aad0ee0581db07355d45dd1ad9291822cf399d833dc1f8ed8330cd92802c09ed175d8aa24ee930c274f32ee3a015ccf10d35d921118336ed463d9f5e85c72fb2e1e904b14537431478c1bdfa123904876bd263aec532159da127d254132ee594da11595f5b9c34dd3336eb1b8b9c5aa)) else (if i < 123 then (if i < 122 then 0x68dfa58f07957d99716709226794ac9c49ea66137b462d9255fc43350444c2aacc84137bc60672fc97478e56187e28264b1f2e4425233395f8745399d833c24103612644a2879b1024f60ce874038f599e104bc7cc46496fbaf99c9b6e3774bb66d4bb4d67bad94cec99a820f79e838458986ec6893d03ccd3813cb1676a6ad3f184211e704d94a874db191f3445e956533a0cb31acd31a1a9c2acde19fa4b193a4ad951f88e1afa287424f3083bd8893dc306c4ea1d982536448f8c9a7658511fdfb16e24d3137b86cbf43f996874cbf4c49ea1700046b737fa4f6662cf906a4b8003d80aab275f16ce10adced112896e2d91b0a25c5dab677a62cfd04cec99fa25a0a15bb0b54f39d8769534d3fe5a6f19e178db65546188265602fb009ed833f54b62ce9fc14597bd03dd543db1676eb5a9e38f124a8401e846cd856857df9a564e821cc6ee57252d44132b117d33d97e2416f4519c7b6ecbb1c3b04e3d37f85dcbf9a8d58f3249864318f92aca2a44b7cfe6ea568f764f8edabd3349d5b9557ae87b1ed0b9b5857c6d93df70ac4cec19c6d4518e1f9590b8c3cd383737e355afb12c3721fa13ca10cb0c9ed83306d79bdbd58f90d833d0cd6dcdef9b39dcdc96712128fd950dbadadc063db1677646cd7a127ba62198211936137bc626d6556e736524b16732dd696eacbf09e5c874a1b9d1cd749eb9f1093ac26662cfd8 else 0x8e2148ec19b0ee06d656f818b1c99da94cec99424fec99641b239aaf9a3cb1675cb9e873b7b6ad73b7b7dd7f9c66ab97bc0de2666cdc64ab970ab2ce38f040e36ea83a03c0883a893d83c3ddf074067d5171bc137b86f500dc0d80ad56f2db6d2579117f46cae9ed86737aaddec11158179100ba8824f60ce076035c2b8c8b8e137bc6d0858bded6767bfb16f193d83330db8da07bec5a44006c37470fbe812e5a4460ab15ccd079e69427f60cce4dedf62011886aa5d35dc6b4db8344702748ec198387cdb6e66c45c9b18d20b1670c1ed409e4ec869c56c5f176d3aa5ee7a9c9f12a0d1b1591d83360d96d2550d1b4fb14b11e27bbe1a41597e35d2ab66e56cc524462cfe063377cb482b959cd9f4ca315c15cac62b762dd66c5104504227643442b609b61504445783c5f4ace4f4490d83330d80dce66c8131d633613b981566f7622bdc6b199c183e70e613302f7bae19ed5b4531391c49e21602662315cb362632202edac406b862f914494ae1b7538161e04893d0371dd20ce0aa966a01229dc94c8e021e8b875abe91224f60cac758335ab6349a2e2103969dd303db167763ddc9a7c3bda96591124f60c8e75c3312b389a2147942dcad3ea8275d39ffbd56d4f193a08cd58c6c8e049a7238d56b7345a5604893d0358dd00cb0a77661011459574a220c143144d2f13dfa595893df392d83308d5ed751f24521ea1e0) else (if i < 124 then 0x4b80056c1f332614b0906479331904605d61040c582b6fc05a5dbd8180916d1b0718893d8352de50ea0a18602a5d80ad85f2b616ea6a8d020c1360854e028cfc24f60c307923488092b7e4c49e613003300290ae84137be6e704c0da98f99dd8336f87bccd9c216f3367e88a2f92c92010e88aae69da04893d033cde86137b46253bde76f201c59804893d339cd8336c131f1158e30d6baed8893da3520ca83534573d137b865e99d833b1b215503195c49e41176f21458fdea0476f23a0082cde80e52a7e591c4f94601aa082158f587ae2cde24180893750801af63b624b62cfc0883718b94203a89d885cbd6fb6237e023eae186c87b76003a082b98e08dcf0861b57f03f43ea0833bc65ea3b1ea6ebf7c49e39163a028b2bcc9fcd9c8a2bd6b326c07e86cbd1cc598e984d064162cf6083376cb882f8191a473e5df0a6d7b4db0e476d12ae2892d508127b060dbca1fa0c80239514785bf31bc94508bcb52b137b26fdb3bd5c99d83335771c9f11e0df0dfcad86bd8dded87d5b1b91c49e2170368a5f06bb3d0b26365a567bc612d8c8e21150e71224f60c5ccf9035624b20bc1550cf3035ea19f74b45d32818d32898f56e04893d83e9dd30dd4a98e659cfc49e21d8331259dbdd73cbad5ec6c98c777bd319817837fe65c1bbc18c943bd7641024f60c7477836e2b049e816534ecefcc6762cfbcb4db4c466db0bb5138 else 0x4371c8bd11b45bb57a6e98f0ab3c222cc583c49e416128c08471ff78a0c9dc8b39d4f6468204398e248cc49e416b6f03c7da9b5c041256ec236ce0e442f1ef24f60c487be3c803a1bd21f4159567545c5928127b069abd41f315c242f1670293bd61f215b442a1208c8a330a2e206cb70a6e388625be4a23c2c22914cfa8387c3008f606c157fcc791448425b16708b8833157dc4f280275af800e464d22c20e47cf88ebd7260701b4de80f6aad8361849ec1982e1ce1a8c78676e1a8cf9790868bda24d90604b20ea95c163e686c1de9682c1a83c25f5361cd143589e58d1ab1a6144ea17287a3aa55ef268df8e326bb16084703027f64c72bc40a49dd83371bdcdc49eb1691fd42338e0c49e01860f8afc8da5b77762cfa0a4d25b633d5313ed683379f514dddb486f337709462807b28fde864d82717f918322200e6ae231738c60740970831a8e374330dab8060541b0e2c49ee1c183725945bdba7dc840416f6806053c30e0c49e0116d01b5bb439b00729a7383092d833100645bb2648ec19ccf38633b0e1004eec1960efbc011b0323893d8375de300b0a5e60ec5827f6cc9a396f6b5a6022658125c302fbb8715729e3657d70d0c4cd1b896cde22ae098c262630a29a3754bbea09092c2469de423202a3bee3ad99b7b766578fe59e2884aceb01e3c363e18a79cbceed268320b167f0cb1b66c07c920103c6cb1ba7))) else (if i < 129 then (if i < 127 then (if i < 126 then 0xdea71c3b233928baaf7ea7e944ecd5e39a4d448cd239aad705dab1832d15b4c72116e48f5529436c0d434ccd642cd4ce1d6e9fbeb97d82f624c42280b094b0603a731883c3f48d2706310295be1d3cb167489000246854d3479cd8332731fac6c66a485f7162cf30b74cec9996087d63093f8c20b1677c4a124533b1674890d833d8f3ed0de7282ecf37eae63b7862cf98ba3bd096d5272d639a893dc36170a045fd6389e07f2c87a581b61c3ebd8822202e3b6cd3b1882a26e61beb298f6f3812feb1ba4a23a2089bb2406b031145ccca378448398cf08c38443d93f28d7b340c51845064210aa726d068e394e49bca284eec19d6c272c35e8e41147062cf000bf26da520d056faf1ad38b167581f5f310a170adfb9c3edc637b71bd09e6a58a83f562996d0080227f60c4fa2612448144b018daa93d833876ec4b7871b018de1f1407c2348ec19ab33118a387cc374906174b3641a4162cf084515beb1e5e9308ca82093977bf00dd8036833271846ddd54a001341e70e3703dfdc0c407b79612140584ae737a22dc0148e4311ebef8d585c1879223854b1fbded8a237d4cb137b06987c6fc0ccc266ae2c8cf555026072eadce1a6de9b9bfaabd715962884a58337931c04cc4038f157f59624aa94e008d6fd2a5a087be3a4a630988170d6bd519cf5ab6f51a258b118dd700c837e153384e529288cc49e61e9270ce1893d else 0x127b06afbfe13534d88d424b48d0adfe469b20b16760fa1b4c422247fadb1bc6d8db4848d3a98d32296dd45b736f47140993de3282c49e81e56fb00c0d5da3e24569519c57e420421f4fec99f67d585afcadab8be9492154b38c91b1934d479a0c134a53b1312348ec19f0fd06bed030342ab964146a13f5795bced2c52cbad08ecd838215da71e82bbd8356720bed62fb2d2476d07b70de620717332a6462cff08333072923fb2d24b2d0be4ae2206129a35226f64c70a8e40d6a1f96b367316759bfd9c49e69ba6754ba06d5080fce7bce582c3fad1d16a38e3585768c62d4b16550cf137ba6e79242eb398851d6318817560c4a8928b494893d131c2f617ab7825138edfc366c601472a48c8407cec49e79908e6458921eadfb5c570e632dbfe9142af672a062292301486d9cd833c3de455d808e2792df5246f4bf9a0de4370a12d579192a0f52b7f11b7dd73c3eea3df4fc32541ef4fdfe3cb167823da8ae8f8e9bd833c6a245f59d30090fe5c49e614eec9985084face4511b4b16a57b37387c8213338e8ae2d8db38a8e68f4d194fde37d76662cf908c9e478abf3ad8c3e2e1fefda394f0f07962cf0c07fb33cec49e31e6ed5b3229b10f91893dc39f3a51517170a83c08a26adfe8fb0d2b71768f482ca61f8b1c292dfbe64eec1960c9be0deb117b391eb13ae111eb893d9399137ba65661346229f9faf6f1daed1a) else (if i < 128 then 0x22915044d1b9e492ac4494726ca43e6e54b48f27f64cca78590f4ec084b409989036447cc304cc8b44dddcde641024f68c4f5aa468c7f420321904893d034c11306ffe6337dd989c481124f64ca2bb1f235d19ca44d6bd04893de3d31029ea941528127b06758051a987d4da1c60d6e6445b331f5b8b0f51ec8ef3630d30c49b0ca9b7ee319c0126a4edb19a7f230fb1be1818609ea69d893d4390d833e012cda72dd16adab0020c17ae3a4490d83388020ca243898e788c344162cf400930500e0537ddb6dc31aa64150121d1101c520948b4b503526bb26306d7235aa627f6cc7f592be100a6e070436dffa3dee76109756ce664009358cdd48e8e74ec3393d8336f9f636ff2a38813c0acb439c660eda382618e051b0d11c82ac74862cfa00330217586de38436f8f63fcc92e00f3761922f8420230aa4e32c40f333272b6c9c8216108127b060780c18168701ee533b16778b70986da000043cd448620b167c0ff1b8847a94cec9935b7b1b5bc104b6c630577176ab30fade0a1d3dc5ca84d3eb497cfdc6d1037a3e4d2437ba4a4dcd6d8c003ada388137b66d8ea28b624f60c4e4715c73bb167deb67f7b1b1dc57a5cffb6d255883847fd1b816c3a34122448ec19be24f60c927f7b43feed0d39b4b79db137a3103f893d33ed6cc688dfdf58cc7054b198b1623c21127b06b9bf212794e1d7a6ddca187f48b4a12d3c08 else 0x42d9c1510686c82403e3f3c49e21b1678a137b262b7a1c8d2d7062cf00530cccccf993cd5ce268c50e03c35caf6c30300337385ab1c0c064bac0d1f8dbb7bed17cda0b4cf29d8e76329f804a01b30b0c30bbd1564a275b89a7d44a73a3158b0b0c7fa61a8e022f0cc5718a9a3b4bcf0793d83318f7520ae3b4c99890130e6162a3bd70518e3ed89dd8332c710586256e11751c9891b44595756196a3c2b84c7d7a261c43148b0a0ca99a30c743c364a4092c8b8a298d8615f592510f3a66502c023614186043a3cd9c2dd9cc2594627dde1b43602730444e60589f115539772e4fa864044cc9102bf209663460f7a4808992add42a5a09946ca57952ccc1c51d512e8c5bc9688f54949a0fde1bbc197c8a089841711ca3d5d32694090ecae42c3e1f5c13ca9c4429a23889c07c4b94e1a04acea2f4c124f68c44b4301a09127b060681e171e4e9830d4e50d43332ef5af8890812043e608ab19115bb13199c1a19ff7044b43099fae03d1267e92e4c8d9c7df53b4ddee7d9db3ff5640ff3af30033211d18e7662cfb4818bf6642ee4bc44571499cd20a025a23d33b167085489dea84563790393145712224325296f4fec19860c4492024eec1960c68079732475d38d2b584e35640016cddbfd8a469ac0ae68d01101c3050c305cd1de6e442ef5b519d19a0919893d0358d170470a2ea27562cfacad02666d55b43539526b29)) else (if i < 131 then (if i < 130 then 0x4f306b7ca4adbd97a5c493a4943f623d893df38e677104e204137239a6de6412ce5c9b6068327626f60c4162cf80bbcce1e1f3c49ea169b7898fdaaacb08780906d265e81ead91985aeb480883c3128ca0bb124c7d4a180915528221f88661ea6db8eccd790426c100b82ca4dfb237e5d15b6f19eb61445ab0dcb2600ca6820d914690d833a02d7b0b48b8df99d8333be9088620b167702318dc9006d5b2b7d43242678f906e9b47da48cbdaee4b85cb14a5021b8115d2e05986d4d11a67194e487b1d123a73a4e02ecbc2a1db9b9238c28cce1131ecb18c030f029723621582a18ec95148d4c81b8460de08cb58df8e7662cfb42908a64dba5462c408127b0605824101693046d68a11aac3d33082f61f186673653d01236f305f24d8de88703ad2893d93561f98b4de52b9142348ec19c00706f0a3e16d04588492446d81dc6ca98a932d556c15d1554a45a23f961279605226f64cf0902495b92989229677608e49950536302a7922af1a27a29635624caf5635a2164769e06554c351b02eba8e1d948461289f5394ebd95b1a85e583711c181c8d56321aad441c18b6241c1837c552d5ec199bb543667129fa6e83e31951dcee68cb91d432cad90dc7b319a5e5835d127b86c41eddb0d7d1968320b167f051069511cd137b862d4c46892da376a1729d3bdc4247cbe5d9fb1805e6837fca78abd09431a289a18c7a2d4593 else 0x5be0b733b16776a21acc4e54a51124f60ca006038c536f11209e204064dbeabe365fb3b688536d4783a1042743a0e11470cd50005a2300a5b4f6a524004a69d68c19b06624f64cc9917d25970b5672ac660454cd500b06fb84a7fa842759309e4acda8ed6827f64cdbca60da564a6bf3346b4b052348ec19940c0625a581140ce50998be60e3493050b06093668cd3914eec99b48cc1a4659496066e2a6dd12ccd128c20b16720311848948642334082213a01cee7ec3971c608e6eccf2cc1a6d4facca830b0e31899d833ae9acba7569ca80982a9d59991a7578b33a38ecd28534270ec6027f60cdbaf29aa5decdd26e9b9d82d5e30349599157b170c9972af49cad19a62bdcdc49ec1493521ca9981d13cb167609ae0b46acae0893d439ba6d0842629337c26c0b605b35267b292a8a995b005539cd833ac5735dad2dce14eec193768c1b8619aa2a6c5a27371c55a9a3bb167dc9205e316698a92167b8949505d5c20cc103723b2d0383465703266048c59700413349566b1a4bab83ede62c4f84c1193150c7162cfd4c8adab1ff1f7a2c69e18a87784da3b36ccffde4c9ac0887662cf80543070110918ef99893d43c0533090307beb248dd07925846e038c3430494356f2a660c636ab64a52d5301155b19d9393d641058140c1649837f193044c10043248dd025256cd78c92b5fb324a431400050340d2305f06a0648d) else (if i < 132 then 0xc0e51b742d1fdb56be2c87da36cfdadc4fb5911086800861a07e0a956710f9520af9520207a5d419464d473ab167d22e089376615a9ae2595a6558e41182c49e010461807d0a8367700cc333080e9f5ac3a7c60c524b0c53e33b537b3ec59d5e6df9949aad69ee70fb1f8cdb7f696ec6a7dce2cedcf8c2f2723c893d432017b4925dd84af483a173a8191186a5f8d258c23dc5d2d819d51762e90221b05e1ad4c2b00a2a09bd349a331f0c9f2502e3a541f514c2c2200a4202e2cc2bcc59e92967dca539d31e8c3bb167a8d50a61dc893de3463d1837ead2dc364fb9199dbdfd2f938e6f166548ec9993033a3bb9a5b093a3ff86137b66d8f160861d97364ce72c958e57624261c46ace88019746cc7730c4893d53239fae7e0bdf930e3dbeb14711ea71a47a11a8bdeac2fcbece40efd43b5ec3bd4a266327d6c1ecc45a1a81d4c1a0e38cd0497f846ee38cb4c9d849743004424b8318e86de28cd0217f84ee0b44e820ce78a7fc6bc3080b661875d70a94830165693838031568ade02c25dd2fa528504a0267fc24f60c817eb39010c2065d1288ef7807c7b78808f4160584b1de64ec4cec999df606b3d35e6904f24a03bb19a1cb01113a7b30b26d9d5f9b3c585bb9591bcea9b6b7d208b495069a53f836833a1826bf3574b09422bf945040299583511136986029a782819516cc6b3004893d030f50481da041e76cc6fd else (if i < 133 then 0x86e94827f64c1a4061d2004e4b3b469526072ac9a2349324225f341d817bc2e0de34f8a2429d186c43e84840ffa1dda1e3d4de4d536b270c955e2d9d30d43d61f2c54eec194a1a155b2b2a362c506ca521368624afe4b64306dd8409d66d5a305254c19e4025964c4cfb23169010530245ac1355a0511193260c7162cf0495fa017c2f017964c98b1d7bbea19e48aa077bda13290c8c09431018260c7e1dd7d69135c1d0da8fd89a0ca8b54254d49464a04b1808a2c25e08e208723fc8ba945240a5446b1aeb09bc1206afa6410414ae11b87e3875c1e450319dd83369a684493faab436546918a0d2ca4269cc48dae847e0d33498a14204287885508c80f343a5536300a5f6854acdd234667a6a1676b0137b86edd1343601506c0d62d4499289dbdde1764818b743d3dcf4cfdc0ac4a892e4157ea1b89dc09f6900fc56ea0f234b7a84614908154bed671487888a74b00fc3dd479a3a119a684234959f013e0c3121c07d2bb587adc466da4a6a8461bd3bdc893de3564618b732d3dcb0cfdcc6c31ed99782dbf58dbac793bc2cd1631d7b31a9dee0690fae305fb133ed78a7608a3070d1062a868c99893d33d3936968220c9ac3e0f411ba8610a19340457a2d0e594308ad1587ade19e51b4ad48ec19001106c061080801e84be9e74bc91f94d2eb594a02a8584f90d833a0210cf84fe1f40c345f4a335f4af2a0945ec348 else 0xf000eed5bac7f03d50e41d27cf4bf4c0450f68ec49857a1ca83dcfc2fc0ccf8096c0492698b1859c54f4ce7206a6f630969931b5aa546a8b855127f64c353c53d3d378aebc52f7f4dd83445e6ef2b6456f68ec4d857a4fa91e65613e8467aae1991b37b1672ebcd3ae9f54973aa8ab5eecb2115d9dc9e5f65dde8ec49e815b61e0761a6a52011c14d6c5c022c264023504631fa61d740e00c77afa605c5f369360de62b1190b46922ad8d66935d2a97ebebc6af7b6be879bbc5bd1831c7b66a15e4aaab77dda4ff0cc3ad6984e5b9b481591b1b564b13505d1dad087a2c2a0e834108ba14004b604430878be603e85094eec196a3ad2720a9396735a1a40aad08da5d98a053349b341d25e3e127b06308501cc691805055731bc876095a00581c9075fd44e0aa34eec197e7a7562cf10955c0c3e0a834f3180877094c00371a651984a2e860fe11eae7b3edf43425eb8e8a58ebdce500f1fd57b3eed1915e6ab7786c49e21a05018289c86e5106412242010f8821114))))))))

def packet : W402.LongestPath.Adaptive.Packet :=
  ⟨page, 0x14021094930e13920f059015918f0908030a8d8c0d0c118a8b898e880407060b86858412831687828117, 0x90208078d8c0e0c8b8a040d050b88878986030f060a848382018581, 0x706008a03048988090b860a08850584028387828101, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 21).isSome = true := by
  decide +kernel

end W402.LongestPath.Adaptive.P21

namespace W402.LongestPath.Adaptive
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
  apply bounded_two_defects_of_wire 16 128 (fun _ _ => true) (fun order => (archive order).read order)
  intro order lower upper
  exact Packet.exists_of_visit (archive order) order (checked_archive order lower upper)

end W402.LongestPath.Adaptive

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := W402.LongestPath.Adaptive.bounded_two_defects
