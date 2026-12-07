import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Init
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

namespace W402.LongestPath
open SimpleGraph

inductive Instruction where
  | pivot (vertex : Nat) (fronts : Nat → List (List Nat))
  | reference (earlier : Nat) (image : Nat → Nat)

abbrev Read := Nat → Nat → Option (Instruction × Nat)

def decode (order : Nat) (read : Read) (d : Diagram) (position offset : Nat) :
    Option (MemoProof.Action Diagram (Nat → Nat) × Nat) :=
  match read position offset with
  | none => none
  | some (.reference earlier image, after) => some (.reuse earlier image, after)
  | some (.pivot u fronts, after) =>
    if inside : u < d.size then
      if d.marked u = false ∧ (d.knownRow ⟨u, inside⟩).card < 3 then
        some (.split (d.expansion order ⟨u, inside⟩ fronts), after)
      else none
    else none

def program (order depth : Nat) (retain : Nat → Bool) (read : Read) : MemoProof.Program Diagram (Nat → Nat) where
  depth := depth
  retain := retain
  decode := decode order read
  embeds := fun previous current image => previous.checkEmbedding current image

theorem split_shape (order : Nat) (read : Read) (d : Diagram) (position offset after : Nat)
    (children : List Diagram) (found : decode order read d position offset = some (.split children, after)) :
    ∃ u : Fin d.size, ∃ fronts : Nat → List (List Nat),
      d.marked u.val = false ∧ (d.knownRow u).card < 3 ∧ children = d.expansion order u fronts := by
  cases data : read position offset with
  | none => simp [decode, data] at found
  | some payload =>
    obtain ⟨instruction, next⟩ := payload
    cases instruction with
    | reference earlier image => simp [decode, data] at found
    | pivot label fronts =>
      by_cases inside : label < d.size
      · let u : Fin d.size := ⟨label, inside⟩
        by_cases good : d.marked label = false ∧ (d.knownRow u).card < 3
        · have pair : ((MemoProof.Action.split (d.expansion order u fronts) : MemoProof.Action Diagram (Nat → Nat)), next) =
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
  have transports (old current : Diagram) (image : Nat → Nat)
      (hit : prog.embeds old current image = true) (live : real current) : real old := by
    obtain ⟨placed⟩ := live
    exact Diagram.real_of_embedding image hit placed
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

end W402.LongestPath

namespace W402.LongestPath.Ground

structure Input where
  instruction : Nat → Nat
  bank : Nat → Nat
  multiple : Nat → List Nat
  retain : Nat → Bool

def digit (width word index : Nat) : Nat :=
  (word >>> (width * index)) % (2 ^ width)

def endpointFronts (order endpoint : Nat) (word : Nat) : List (List Nat) :=
  if order = 0 then [] else
    let point := digit 5 word
    if point 0 = endpoint then
      [(List.range (order - 1)).map fun j => point (order - 1 - j)]
    else if point (order - 1) = endpoint then
      [(List.range (order - 1)).map point]
    else []

def read (order : Nat) (input : Input) : Read := fun position _ =>
  let token := input.instruction position
  let tag := token % 32
  let argument := token / 32
  if tag = 0 then
    let image := input.bank (argument % 16384)
    some (.reference (position - argument / 16384) (digit 5 image), 0)
  else
    let pivot := tag - 1
    let ids := if argument = 0 then [] else if argument = 16383 then input.multiple position
      else [argument - 1]
    some (.pivot pivot (fun endpoint =>
      if pivot < order ∧ endpoint ≠ pivot then [] else
        ids.flatMap (fun i => endpointFronts order endpoint (input.bank i))), 0)

def run (order : Nat) (input : Input) : Option (W402.MemoProof.State Diagram) :=
  (program order 16 input.retain (read order input)).visit 128 (pathDiagram order) ⟨0, 0, .empty⟩

theorem exists_of_complete (order : Nat) (input : Input) (ok : (run order input).isSome = true) :
    ∃ out, (program order 16 input.retain (read order input)).visit 128 (pathDiagram order)
      ⟨0, 0, .empty⟩ = some out := by
  change ∃ out, run order input = some out
  cases done : run order input with
  | none => simp only [done, Option.isSome_none, Bool.false_eq_true] at ok
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Ground

namespace W402.LongestPath.Stream

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

def armorWord (page : String) (index : Nat) : Nat :=
  let bytes := page.toUTF8
  let pick := fun j : Nat =>
    let c := (bytes[5 * index + j]?.getD 0).toNat
    c - 33 - (if 34 < c then 1 else 0) - (if 92 < c then 1 else 0)
  (((pick 0 * 85 + pick 1) * 85 + pick 2) * 85 + pick 3) * 85 + pick 4

structure Packet where
  page : Nat → String
  bankStart : Nat
  directory : Nat
  opcodeTree : Nat
  sourceTree : Nat
  imageTree : Nat
  pathTree : Nat

def Packet.byte (p : Packet) (offset : Nat) : Nat :=
  let w := offset / 4
  digit 8 (armorWord (p.page (w / 256)) (w % 256)) (3 - offset % 4)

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

def Packet.field (p : Packet) : Nat → Nat → Nat × Nat
  | 0, offset => (0, offset)
  | fuel+1, offset =>
    let b := p.byte offset
    if b < 128 then (b, offset+1) else
      let (rest, next) := p.field fuel (offset+1)
      (b%128 + 128*rest, next)

def Packet.skipRows (p : Packet) : Nat → Nat → Nat
  | 0, offset => offset
  | count+1, offset =>
    let (header, next) := p.field 16 offset
    p.skipRows count (next + (if header%2 = 1 then 2 else 0))

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n-k)) else 0

private def unrank : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, pool, rank =>
    let f := factorial k
    let i := rank/f
    (pool[i]?.getD 0) :: unrank k (pool.eraseIdx i) (rank%f)

private def intervalStart (n : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => intervalStart n h + (if h = 0 then 0 else choose (n-1) (h-1) * factorial h * 2^h)

private def starts (n : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, later => 0 :: later
  | j+1, rank, later =>
    let last := (List.range (n-1)).foldl (fun best x => if choose x (j+1) ≤ rank then x else best) 0
    starts n j (rank - choose last (j+1)) ((last+1) :: later)

private def intervals (n rank : Nat) : List Nat :=
  let k := (List.range n).foldl (fun best j => if intervalStart n (j+1) ≤ rank then j+1 else best) 1
  let relative := rank - intervalStart n k
  let signs := relative % 2^k
  let middle := relative / 2^k
  let boundaries := starts n (k-1) (middle / factorial k) []
  let sequence := unrank k (List.range k) (middle % factorial k)
  (List.range k).flatMap fun j =>
    let block := sequence[j]?.getD 0
    let a := boundaries[block]?.getD 0
    let b := boundaries[block+1]?.getD n
    let forward := (List.range (b-a)).map (fun i => a+i)
    if signs.testBit j then forward.reverse else forward

def Packet.row (p : Packet) (order id : Nat) : Nat :=
  let slot := p.directory + 2*(id/16)
  let start := p.bankStart + 256*p.byte slot + p.byte (slot+1)
  let offset := p.skipRows (id%16) start
  let (header, next) := p.field 16 offset
  let extra := header%2 = 1
  let size := if extra then p.byte next else order
  let arity := if extra then p.byte (next+1) else order
  let rank := header/2
  let vector := if rank%2 = 1 then unrank size (List.range size) (rank/2) else intervals size (rank/2)
  (vector.take arity).foldr (fun a acc => a + 32*acc) 0

def Packet.pathIds (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, offset => ([], offset)
  | count+1, offset =>
    let (id, next) := p.natural p.pathTree offset
    let (ids, last) := p.pathIds count next
    (id :: ids, last)

inductive Step where
  | pivot (vertex : Nat) (paths : List Nat)
  | copy (earlier image : Nat)
deriving DecidableEq

def Packet.step (p : Packet) (position offset : Nat) : Step × Nat :=
  let (op, next) := p.symbol p.opcodeTree 32 offset 0
  if op = 23 then
    let (relative, arg) := p.natural p.sourceTree next
    let old := if relative%2 = 0 then relative/2 else position-1-relative/2
    let (image, last) := p.natural p.imageTree arg
    (.copy old image, last)
  else
    let u := if 50 ≤ op then op-50 else if 26 ≤ op then op-26 else op-2
    let (count, arg) := if 50 ≤ op then p.natural p.pathTree next else (if 26 ≤ op then 1 else 0, next)
    let (paths, last) := p.pathIds count arg
    (.pivot u paths, last)

end W402.LongestPath.Stream

namespace W402.LongestPath.Stream

def Packet.read (p : Packet) (order : Nat) : Read := fun position offset =>
  match p.step position offset with
  | (.copy earlier id, after) =>
    some (.reference earlier (Ground.digit 5 (p.row order id)), after)
  | (.pivot u ids, after) =>
    some (.pivot u (fun endpoint => if u < order ∧ endpoint ≠ u then [] else
      ids.flatMap fun id => Ground.endpointFronts order endpoint (p.row order id)), after)

def Packet.visit (p : Packet) (order : Nat) :=
  (program order 16 (fun _ => true) (p.read order)).visit 128 (pathDiagram order) ⟨0,0,.empty⟩

theorem Packet.exists_of_visit (p : Packet) (order : Nat) (checked : (p.visit order).isSome = true) :
    ∃ out, (program order 16 (fun _ => true) (p.read order)).visit 128 (pathDiagram order)
      ⟨0,0,.empty⟩ = some out := by
  change ∃ out, p.visit order = some out
  cases run : p.visit order with
  | none => simp [run] at checked
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Stream

namespace W402.LongestPath.Stream.P03

private def page (_ : Nat) : String :=
  "p-OYo!!!!!"

def packet : Packet := ⟨page, 1, 3, 0x1a1b, 0x0, 0x0, 0x1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 3).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P03

namespace W402.LongestPath.Stream.P04

private def page (_ : Nat) : String :=
  ",:3CB"

def packet : Packet := ⟨page, 1, 2, 0x1d1a, 0x0, 0x0, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 4).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P04

namespace W402.LongestPath.Stream.P05

private def page (_ : Nat) : String :=
  "pX4b6'.*^2"

def packet : Packet := ⟨page, 2, 5, 0x1a1b, 0x0, 0x0, 0x1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 5).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P05

namespace W402.LongestPath.Stream.P06

private def page (_ : Nat) : String :=
  "QAsC(V;4-KQ>PRQl2mY,#@eH`p.ikd!!!!!"

def packet : Packet := ⟨page, 14, 24, 0x1e1d841f831b821a8117, 0x1028103, 0x30282008101, 0x2018100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P06

namespace W402.LongestPath.Stream.P07

private def page (_ : Nat) : String :=
  "MshSrrk]fGqZqgss=*fwFlw4h%h`u@3q.<uL[W!8p-P#`0E)A7b^!Q_P<$3/Iw0.[i`BqHp/.@:!!!n;"

def packet : Packet := ⟨page, 33, 59, 0x1f1c1d8584201b1a83828117, 0x10204828103, 0x1830482038102, 0x10282038100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P07

namespace W402.LongestPath.Stream.P08

private def page (_ : Nat) : String :=
  "b]D*f^:Bwhs?4?ml*YP-G#mS;Z79oGF2m1ZmCW==3gei[@@aGn>mTC-SN`*?'Y1S&#@^AjX#ICHf+Eb!J-ZeUO#?]nt!UH3T-r-7K0,#EdTLig[mbLO!!!!;"

def packet : Packet := ⟨page, 51, 92, 0x1d1c861a2185201e831b84828117, 0x401020582038381, 0x204030001828381, 0x102830482038100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P08

namespace W402.LongestPath.Stream.P09

private def page (_ : Nat) : String :=
  "rV:@NUDcVD29usb`NUQ:XZ>Z(gNYgqe1<-jZRh>UIc&5Z:p:-8I%cO87tf.^M_AR@'.c_9&Ge'2],vdg%DECr&+0j0%c`BV!Eqkw)rGTQ!!!q<"

def packet : Packet := ⟨page, 49, 83, 0x1a1f861b211c1e84228385828117, 0x405030282018381, 0x203830004018281, 0x104028382038100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P09

namespace W402.LongestPath.Stream.P10

private def page (_ : Nat) : String :=
  "ji3LGjI*I,lJ(9t(7e9/8U^BENPhGO4UA&+P5R:v=Oi5#[,mD1iE=,eNs8XV$r]m.,1J+GfC9,HoNr^/lt#kJTST]9m@/u7_r8Q+.H#c/;`^t>(gpqhE/l8!QJZ+&X?le%ThtXV_Y02=g9hf.o?P3ulnTwaZP?[+5.l@7!Y9E>gp'9(98W_('2gZ^#w(Bt!MP,?r`=ToF:Jos*?#COnO*1dLF:HX!h6'%f(=dY*p[YY$n#TN%H8/g&.T)9g1WV=6a'o?2Z=)u&+68K_GuI.!L8(D2BEJ3):AQb'IEg3(b`6q>UBG&"

def packet : Packet := ⟨page, 142, 233, 0x1c211e898823221f1a8687851d201b8384828117, 0x3020484830682018105, 0x1028405030400828381, 0x40501830282038481⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P10

namespace W402.LongestPath.Stream.P11

private def page (_ : Nat) : String :=
  "h==,[gdW77iW8#=jNs[2TEMr-T-Ze3`KCulTn&quout6$sE^uajK-[$;CaE/LA4R^^LdJ`lg$b^hl8H*040dI=<I=CnM?(/`QG/6BV&bYh.YhOlghmLXXEqh!bKp(EOA6(>!*Qn2O#i6@`+mQ)?V%iCCa9meM8wTltUW7Yw$Q8=QWuMCHHhA,Jf>KA4CK90IW;wpGiioDWkGT,.BJ(h,]LCN[<Z.t'crDhU82XmQemCi)p@!*7QmOJ>Qf9O#Q3D`J_wveKlS9VWB]pDd6mIaEaQjqUufw+ECd%twNZXoWb&nk[M//DWTO;lk)eYYXS+.bdZ)aKfY8w7T6*&,RfkZr'H6&1Fu(?5Ea6'Y:!a%&6c#F)h:GZ!P/romj-ww!Qga^_F/A#QSc6[!QT_K#J.j0md2t&jf+K^5OQ$hQTDN!!M44^mlaf&osTNc!or`$lqj@]$HDdsen9K_P?$E[!SO+tZ7V`(hZ&Lh4j.wA+VG=YQni10#5T`KfLIgo$HfAbTC3$DQ^Kp_M`_fTZTo(CmRT%uQWpiJdW_5wp3D>J!$-Ep!,[)j"

def packet : Packet := ⟨page, 273, 438, 0x201b8a211c1a2223888789861f1e1d84248385828117, 0x40302078584068305018281, 0x50685008401040282038381, 0x60104850084030205828381⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P11

namespace W402.LongestPath.Stream.P12

private def page (block : Nat) : String :=
  (if block < 1 then
   "Jo9a]3]pOj92$LN%-V[r&uX_4oHg8GaKn$6LBJbQWZRf<p-p3,$iV>HNA1NC5Kte7rQ'af'toXZk[qU9#aA`/p2v,$'.5,71h3`8<jF^Zk5qfs<f_o54NHu^Z[,twZngD5^5-kf-^&bS5$AC*3A<NbKw_ZE3aWrg#9Z/:NwvJd6Ip;h/dM5`OoBuJ(W&$R?jL'5WFWJ=o%%-.jr.>UFoara?!8:4qGS8Wu%5<WUvHpNW@vhqH><YP2wVFO%PT,;hmpMw&].Bb3PHm;n!PuvT1ponAnXa(TBVNwD=EN&*6Sm%=LwE8*I;/gZV,%9>a^bl?l_`fH;/hblh%#4djV$jc[E.U[[F3nQ*UR$dC^ZD(4drm3BrENTTsL9=04'BiS-*9C=AP@'%-krNX_LE`S3i_4.cN,5ZI(XodI6'acmI74Xn3I0P-dRkn1%]WI6a78+w/R)dZi;s9`e4@BbH:mM,XA!gF'jJ0YO;ftM+;q`%kF'7)>0kM7JdA42jBjQ^^Ccu.c[eh3[e`HntFqE%TYjk1TAl/B2c^^2g2ZLr9V6=)VK=vJJ#`F<;II'A`1]<U&[N^r$(Aiq*>59N)()j0])j:0PSu&d(*/[_T^bu3,eW?6:iamjE&9e7#E3rOUvq9>CcDF*eqs9ac`%wdI=r'9t>@h/9.QiZhSNYoY+RI+U=8AiMOjkZm]A-G.D-epG:L!KBD<?&EEdK:AFRigVV;Fw%&cd7?s'tl=lo6J$RTL.:cQvh$eEI8#h.4c)f=;7MfmK=J$+tlR7mu)>$`4Jjv:F:/O@BIh_b@mV_TQ*f<&K/TM/Y%ET$&`vM/r](hdjNs9+;P/`JrIDIduf);_E<$l3ANE$3U,_##t-jO@69O=taL372VOfnnM7wd&pm:oOo@:@rHNFEJ9guj!!MYM@9/=>0.`'*jwTe=Y9vHh!Mu3(!HsOC<#Rw[7b=%!#:'AMr`PaBqK=!>RmD880[_%(eY5Kg!llWl$6B?;!SsHKk=8f=t#h33O'U7@QSd':b1rr_!D4St[q-4WdYAPFnkIb:[lvI9!mc=l]+q7LU=95Nf?g8@bOC7L(^&l>]#BWRrT/e>mB-c'N]J,p[3tW9R3whvPUD;'!SU.rb/914_c+(9$4=%t_^!SJk=]NdNwiRvt/#l!Pq`*d$/vp[1?J`Q*k/',s]BS<&HYMg)Bq34'FqpmMp,YrO=9b#b<1QWi_mGE$GN,frrrUcmngALnpPT1t!_N5K/fgsgC&l8n3q%tra3nj&$?-4&E4g-)Zhv[k=,WkW$fsQ"
   else "ZjkPUTIZv0#HHE2noUP.$Q>EjqU:D+Z7qu5$0'AgY?A71%bnTl(!2i4X')AjZWYLgQWqi3npo(&P<I]erakw_c=MPC_F7Gv!!!!9!'GVV!/,`O!9ANX!Ag,N!IpHD")

def packet : Packet := ⟨page, 724, 1100, 0x1a238b248a1d201e89881f1c862287851b21258384821781, 0x504860607850203088301828481, 0x706860504028584000382018381, 0x302860585000701048382068481⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P12

namespace W402.LongestPath.Stream.P13

private def page (block : Nat) : String :=
  (if block < 1 then
   "ckXbTg?&XnXSOd26f4)PmN-nuegKH]V05(GRX/J79^[kXOD.0'JE==EtQ/So-o4g-T/^X@Y*34['`Ja9%B]&Y/_n3Fu&;jRZ(S^sF'U@^iATS!J5KDiA:+UgAL,5do=[hC5.Cl:u%vId,0Iig.hu_XX,bnl^,a3A^-AD;USO)=Km?boo)7mjr9sw,?hw3:9;Y.a=h%_.?&;$S!&sq#=FfR_X:rnCK4L;SAcZ?@Gb+(;i587AJ7g)o6/M$dE:FaUi@I/X,8@^s`7Z4Ysp$7D6gWF!MU/@[lhp&LI3A3^ihrqQn%p,O3uD:mN30'<!LsuuPd^J-a(`qYp=$Fv-DqW_V`Pin<JErD#bY!+4m;aK_ic+IRTah0pJ]FQF;Mn8$W5^9:ASBlrtobnl0f9$,)Mt>%a;fkZ#>IWS5)quLoFc5I)/>C@LJsnNucZ#_[$pM^RoGOslKlfn`[iUslZqFej&7pZPL-<*mD)BfaB*HSXj::-&E_-26!rZq!Y/b&3R#!O(qD<V+d(rUGYK*H8V?V(mqPBXrT4jsSUCemUlqWmvHW`u&kBeA)Q`iW8NQD7u$S]pb9c0!,P0rVEGQJ;ic=Y)R[TuEWVPhHHGBf$f0>aD-@:N<5twklEOd>Au>`4QS,Bh)nl8vl%o'&c1^*/;)9d'i6;rsq=s8K+.W><YFQ:A.]VvDpYV;V-USMB^aWdmrVqBW5ga'tF-Je;r_@Qq2)TcdH`0c8(.:jt<<c:m-Q(B?=DNbBNYRHY1lH]t)jA7k8o^K_PtEGksEFPe.36WBfWYX*d@]0)GrVALdilBw/!1j#NU<Q+@2fK)2rt=^M=O>kmw#8BD6VNGA.Ni:]'j4UU#6Yh,Ciws-@fBLPSu23;&qoT^]O@hY;q!1ea^6Ta*GuAq2A!57u25(*2Y&:6s^6=lEOdZS1,E!P[Q=52iBiv.6qnMZRwRGrvVmbQ1AhiBGUs&n!+YJQOd(v#])4T8>7kOjOP*[Mh;%BJKGssB_O&;;%p&EJ0OivWFI=kfgN:klAuRY3B%dOlP?fUNYUA;p<R84LNd>[>%K+lJb;=GpohYiEHvXfd];85ef+_,VbdX`UD&_s70$Lq5>FiJIX(!_`Y:56$?EmlQ,vXL9?#J]`?Z%F8?:'9dP.`B/,!s`XW,]gn]TcM.6.BAUGlRS4!JQ.iI`X^`h<LAHNHg>*C&&>tf#fiK`h2$$^>K>SYgf=P8`r6X<V:,).JwTJB!WBG7v;([o,#b<Y5X[mZUc,Pnj9GK$?Ar(`a9+'SIwH_6nbh;4XN0"
   else (if block < 2 then
    "qQ@4>UIh%CUaR0k0bO#:(eL6^;U(MO6?e`QWm.W'+#]R4E]sP#/NZW/'[8@^IYYW/g)q=$LPRE#ZZ5KcW)]r#U?J79OAg.l2eeumFW?)/I6[q9s8SKnmqPN:scT,^PslOP.L'j=Wpag%]M2pZf93T5/8'g`bQoo]1&H#XK(;c126AdqNC6S[L,r?LqNQY`3ARQF$+b:QQH,aH7)`rgPXU8Pb%khTX>.uAtcZ,,-p8aTQF<VaW$[eH)LNo)Uiw]6B;L];S7TsvstRdsP9R<4V#I>BD49w5(;V;3-r1%Jm-KOQ5QgCW=/7^pHg.fQFei^7GUk->F%pKmMVpS>G-.;Q+;14[pTcT=Oob,4Y!GK5Hfp8O`gv,4HS?d7#W%b6(D^`?DD(bIqGf#.d!5CVXNoTa'@JgtSs07LZ&&*pajmhN'IEv(!SMlS#w)w;Y:!9mT-oHW!pob>;a9RgnkGc#T.#*t!M.:C;W&?A!lF)2!R];G!q>S;56`9;$>,Yl[lsUgQWgVkg4W0.Y:,3KZbq4p^-tp>#25$-]+6@Jg2_sgQZ%t<md0G<$3CP@-j,`)*i&HLRm'?`#);c.QevZ*m8+fli_I,;X!;bgmgoQE'uu@+!M.M4<BfopZjsj,eh?,uS1*%92$/ALQkO'%XiOoYnF`OUpRabNK!A<IgE/B3mem0sZRN_,!SsjR5i`PXk1ZrXQS##N!jAFC!M3YPlN'?@VrAI2gAb7mT;]23TE4X[VnmwAUVw9F((N1Ke4OS-$52/NZfd)Kku,!rKek8A&`a:(PKBFL](wH)T=UFC](M)L2Vr*deaV[5YKHu*m7esFTG%iBhVb0Pkub<wqEvKAqEw?d&f`a8o$<JJcs)U'm6j)aZk@&qZnkrZ!U<t>k1#N26i^qk!NK_hZe^*5nPM0^F2B'A/CrWmPAghM$5QSUQo4U[r_:$9UM?#Gr_C)PqHoLrk!w_c'd*p8T1#cDW!gatTeZ.*hGQ5J$JmaHn44`C$LZmNh[PF_s$rKt#Pq3i:WigV`quJ6O')20$3%u$o&ltqfJA8c'bk(ZlM-Bps[=lT#.@bX&FKuG)TEEC2%H%4Y?hpwRq`K9$*Fmw9w+!_=Ood-(^G0V,8(hOpeQ^i$Mm45&$FA9lRIb+/Ai':mf;Unj[XR`mS,D&a$#HhXY&WH$1^npO>6DU%H?F,!X9Yh!NoS?dXlILhHNk5&@NIv(BudM2XVF]2]J=Mg.=;8$Mmr8&DApX2#[R]'ke7[X7HT?(qZ$,eP$PtT>M38;A)Cw7`UY:.B]:c"
    else "lMdvo1(GM9476Lv4kGYD!rkmA9,:L`0]/69!!!h92_VNVHnY@8dnJmI1FHZcP:*[ij[>'d0.9hRJ1.'Da?lR:"))

def packet : Packet := ⟨page, 1365, 2075, 0x1f258c231b1c8b8a241a8820228789861e1d8421832685828117, 0x5040887090686850203078382018481, 0x4050608878603078584000201828381, 0x3088701078606028584050400828381⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P13

namespace W402.LongestPath.Stream.P14

private def page (block : Nat) : String :=
  (if block < 2 then
   (if block < 1 then
    "at;2]]>&m6r:=,T<#f#onu/+_TpoKv#'(0INmZnAVONj!YT$d51/<0i4WGhURwi<2h@K4MF^vWd79j`<]AcbXh&oK%?_tR:mMK/c`U6V^[iM1E5&#&:ZJT$j#*^R.o>AFqj2KCSaQO&^N+8S%Fqa<vNp:piIc4IZIIEhE.fmo#;?'_]fhMwbdd,-Ik*JNP<Q+83i$$u)i*4L1i!7_,o204v]n6ZkV])P!7gk(YU/OkC](fTar>T//ms:+2?>Aq7tpP+X5j$<6n$$m2s0?SEET3^1Hl!akG3rEre$3L^2t094lQgh[GIiR];UW5'o!/`H^U?gSh@K2<Rq`%oNFd@&R/^Hp^<C&`Y./i^j:0K4^G&P)j#9KPOpnp2Wnp9CQMb[;Z+`'Glj_VCH$*E-U7B[o@/8S>S!/trpD@SCd(JC-Wf7vIM]4O4?D.q&<[]P=[DdJf!E>CnnhPQdW-SF,c`5_lJJA%*RqU/lr4n@R+5-Eh3;E^ARO'U*tVr0Lq%i%oJL41K$,.eB#qQtQKs<^nilJ`J%1jg.c%=gq$/_/:r_o?4?G9]1UM]r:k*Sw..j&r:rIP8Z$$C3C#,MFa$RGs;0P:ILUcWk_'MQ>:KMVaDauiU.-lIqIDan5hqZj$4N=Ue3U<GJN_pviIA-Lq%gH_^eHGcCELDo%&n))OJk:qXj/G]'v8rc-o<Q7=AM5A'jg)ejp_iAn^#T^?O.%V`ap5w*nLXPJ,.dS]078Bi(Ua#MV;2'/;WL=+@q]8sD<t#Qpmg@-?3&%7Iis;+Sm[:hnR1$RWFN_+4C3=R68_MpGWoKg<Ug;S,eL?P_R1Gjc0p_Lu=h(i@#tl&9,[F*D3oeBw/_KQ+XfD5ZFH2q6Ddv!b4cpC:We0Z0?.m^GM?=>44N]jY=9hPq@e%S)lK:]CkMUc)]p3@:]qJ)hndWL$=/pKV[f=spC7Amd.K`!fE;g:H78V6;dM$w`RcQfK=O!qVUC6D3J%owpr6>;S=8MITi9v8Fqk#h1$A]k6=r61G)S>2N0urBGqZZ-]7sYbW+f`?jo_(CJD<-?Ii%aqlbf-]:CVUPI3onhP/2HJ/J0^Jei2Pka'e+dv9aSf1Z>!1Z8)nCiKR#_tiW)6HT,:E]bF<OcL`Wa165H3^7e,q,>cI^;tNIEkgYp/3/9r=Z.W,vI,_W.n^sd7+YU<pB+FHD>q]9'n4mDq-Y:@@)0B4]==Mr_LD?^DcmQJSZYu[p.r87w4O=?OO`]/.Q;U'Go0NPHSVAfoe8C!ur.a/Fh.(am`&VRDW^_b3a"
    else "$[ad-=]'JqdMSWVq(YiWf@ZtCZQfeFH$tl0H51YA'$BT;H$FL`--E$?5iirTfC&Y44^r0Gf2_'1^8%QHC)TUUW](<X*s`6,hVI:i+19lDeHGf>0q+T,n)G&i$'I^;2Y975ot94-+h1B&YH&WHP6'=VA*c2JiS@7%%.f$DLRh7lPW-G-I5=inpjvb1U<.Nu6i[].'H7K@fDv!QpPMTGe#8/$Mp?C0AV&Y@kUu*&e#1>bm/0^SPW,mAJ!?1MG(,LZ4W-VXGJp-hc)e,K7H.dke7M7WqBZik:8*;ve3q5'qD<R46&pv/m`L.Lu8'87*f)7OoT$o!$hc]Z7t4aTGA?,E7#=>ML?teHL_Os55:*2QChgeFM!`=gS>j,F,2-/2f@FW*P=ggN!_!1k6J$J1NPvrbY=tug/a8jNO32_Wrn$dC2k/@f1j:W6NF.E@[;#<U<<K=Q-bD'%R+mmv''vpwgb(Dk2=N>.8mqpEiL15vN)S=Nq3s##qDI)GREZJm*)$<13HF3$t]6!kDEh];4Ws(,qvG=djrfAh:Gt<.D&l%UmQ]@IA4$SioBbS*Xg'tXFSELK;/Rv;7B,u&YDXV1Vfw#g.a2FEnZ<IR6j;?OL//Z&,1>j'-Wa^NNQ;KJR4fm<fUfs4%I;$7CeL:=ecS`P?qR:w[0%`llu,''jL6/M3DF4%WaMhn_:.mW?H5P]-QMiZ>!sSW2@=q/D),p]#vO_GF>Ooe>VJ+o,2KMslG6>2&$d6o9pd-r/Ekf9UQ]6^NR-:$N]n!b4bm>EFG)VeBZnJ?0*<`iiW,FT_r/moo*U6GBZn^7[V4<$:&bM:U-oie`%N'%jw[+>mKh-9@@VP-KKi%W[*,_XDrsmN68<Yd?Ew5AKo6>DI!aSLf+5MbEOiV=Mtls[r4Wb5d^f*Js>4AtApRh^:G:3CoBBK>W[9wXJ94Qg07J$Uk^P?jaJ90:D6(V:bnsZHE<VXBd'`[<3Y(6abqI/%DKsqVHstS`FgJ69iTD<2ZMo0/@)%^)!ZBk^Sd5?+s>c4_:=GIZP9UU36__$#`[6?=4?&I8fD.)=q](,q^i/6&^Jm$u]r#'$GQI2G-;jhPS'RvN1:nG4sBY.uM)3VM]GAnVE*5ZdAAC(DbNOn;3m+X&8Ct:Bh7eZS+DFl^A[,51kXk6X^$:4b/bM_$%rs^%=T8sZ`#UN(YA0aWB)C>D]H8h!P]Qn7)nq,qcH][Cr8H.<`**<dVwQ>2*qJmv(:-CGch!W]l^<*18#j)G5$vge_dQ#K,tIAI['AG1R2Ztu;#5v4")
   else (if block < 3 then
    "qk7nRN,45T(s1uINcs.K]X[MBqTI*7#XqJ/(*)G>6[TwfPQg*g>SqM*=k']O9F(Ta6!/e9bgF8kj2u>(aBr:dRekNMGE7+A*4>n^6vdU/JUjN'aq'D1S%uG;B.Q^9aBQ5Z^r<Xnn2,':ZSpu9o*n%gTrLd0cU6.X;L.&g`m_V2QM6CffK$`XP:C%B;+FAFb$881Kw9s`j;#;eo-21C'/l8F`Vwg46Sod=;uVer*=r'e(^$4a6a%.o6#w$gq';/P;>.2u7Q+6V7#mlDEM<OcUkMZua_Q&dp/66HHL?6($Lpvq4XV/!k&&HJCo6+QWIa5G0'71)2wpC!D7ukpY@Us9Ieb%_>)_'t:PAC85r3_nmYNIV'Dob0kL'*/t7R)T&vSlI%[_jtd,(TB?WWM(FMqYvHj,a(YE.a2Ilql25)1mP4-w?e7bg?EjGBt>WF!8'FEA)AMPp#',$q$&,BZ)6RC`@4I>1]*$`WT11w%nT6a2gRXQcd*q-]/<2-g+,`;-9^<jf)tTj:XH!@/Ja_A!VsXq!B%6b$]'Q,59A%6Fe0tEn^iUS(-[lB`!eOE;?;&i;EAt((Ha9([L:q>i+)N&0Zbu*of;%PS#&P;o(c?+VlwiOZAKOFWYB:8ekS70XpXgvbuhq7Giv+esh4)_bK%*/5!,`er,%WqSfhVq5][gU<8`Tfn%(jpg4F[_Erlm]4G&t<sm/FWNej>9t;4-6bm/rgwv<,^&OJ,6.uv<9SKb:P&io#s;aXK<,WGd!:JTP*&$Zn:pD#L,!4c*0B.^d#<iu7D(4cOV]GaI.gjGB*kXU-:LbbaB-&[)m,(`W]Wkq:M_:$#vi(5!j;Eq.cBfu;tNo#qkY?H2U@r%+/lWG3g498l:)KoJcqeb`k(qv(A*2XIO?*k<&+Xg)a/ZPYR3X5KOc:6#]=(Z,XHmQN?2%bp?@hUJh`?,D8%pv3l7)eeS)ld6%0@e;+9Km@eIU+)lX-e1tiO5g?Ng8=O;<ucPiYRpE9F=L.Rbb#D<;q!s75BDkH>7nkG=mP:'14'>bf'!X49;!JVPBswR.ei's+T^/heCT.'>hUF3EsjAdYa!Kq*7^.8CcelR4INwr5eem7%k^/8!wdR?@mtX<4dO:DjmX#,d(ra(t!_HK(k[ujamr`CF=!TAjF4O.!+cq_N]!h[VRMrSBS39'h#p8_IFesaOM%dSVf6mIt0*j9+S72hi7r`d;Ssw[6%T/?>O$JIE.^J[Y0(>;]%0[_$Q9%nfRW@7Q;3k+w7rrCHkZb_UTt82sta@6U,`twnQ"
    else (if block < 4 then
     "1A8RChJ+(<(&ISZMsMg1rwB``f0#7[9aA5S>Lr'g#-un*a#^TwKA-M,b>f`<';j/jb<D,n[ki5Pf0>I:*?luB5f^Om``9Bn!rHQp!MVa-](DB@hbphXb5wn5s%l_9^04AK^3*.<raDS]qH7A@X:#0jn5Voj&DAuS&FSX7])]4AkXeKjcL['VE=NWt)p=906+0:CqLj,Cep4V*nuT&KO')%(qGC7*9s>N.!mdR9^@ve-qTwZsM?O'a,Moql1ZFoa2Bp5Ht1o.krvHXTf#`F[]/Y`p]^=hno`XB3Qg%oqe`ZhoowgC9SJlZ$LU.*vegrZMP6<dbhmpP<LbTS$%-ndQ!NH/U,8v=!!KqOv!VwNP!PT#&qWWFepAAL[p=3:`f/(h7r(h=:V'jLs)A_pR#M+i`@i,f`Zh8#.swRG)f&2@U.f^lj!T#)N_U2mO`v8f(KBY#IW@ar:!mg1>!O<)<)QsFmpFH9,r(L8CXtamU_bG5d%dXS7!mdBO-m/^C!n32l!PT`6rn,N@b5W%2qVa_XPK!.7V(KcWZgj!Wgg^'JXXV3v$Ms.+],V%4g=KbJgBai2k!8(XLdUp(S-Tcms]2:i$2UOY#9sL-5TZ035la4`!PT;0lRN].MvochO4pOHpA@/6KDC*Ob4:UsWAK/U[ke!RXt]cXKeda;ROH-$%L08C!gh>B!X8mE!jeqQ!o&7v!oqY4MmI)p``6Trf/T/'qcLr7Lb_omgDl]!_YJZ<gHUn4!X:83#5[_MgAH9TcAm&&'uUZf#5]-]`wR3m)R>;d_H/TBf/pSXVC9h]#,]@St5bRdk>6:=t7$<mt>PSW&#Sc,!mfv6b:8l$P7.K!QS=Bt%MIRB#8WCG!tX((rt=RdL+`^Q73W^XX!4,S$MMr'_K&Z.(F&H0q_2$.X!JpVO7EMRs@t,1!oJdNt#nSSO<ZD)[PI4jR4+#7TEGY1X!9)R$if,5'-?Tv^AqFSt#fLhmh4dDKJS/aO=>a-W[YUUh*lc&Www-0N$v&5a$,BP!mgD9g?BR8]*+>CjPG^vjQMBEtlErJYL3LBn&qKTVriI6jAhW?#Hk!@qK3Y=o(OBeY?71X$*r&uMmn<uqp=JeQSl</Lb^MR&Gm;M!T%jP#3%Dp?Db&Ct+&2Y#Niw>_GG(6X8ac(NW'!H(%O)v-EdPfep):V$6JIip9&NXQ[#Gng73Fw(!V2(K0..1O#4LWb5[F7NA.=?J(jJh#3tm*YPg(W/KUNFLampS/E4K!_T@fWq8J)3lqj5G#Tft]hXdd1d1:uP'Cm],"
     else "o@]l-rCK#:T.'&6_VqTgOPq5wpfH7T$*LJo!SV7CMt:Q?j<gUg)rL)j!Uc4k!SSQPRpSi/N%!%/LUf#^pJ4rA'u0/?!p>#3!s8?G?k=>#`mk=0(=KWT_Xt.#*Y(!Q2]o3[6<aSiqLB;t%(]1$%judjlr%AW)oo)0;5uGt/@p'jdq#gw_JNSo%,N#X39$uvrvjWFruw*?_W?n-g.dkn%F3pkY@lN''*>#U!rk]f;Xu]GETWNFZeB=1;8O%CTIo7r%,Mp)2YMY]dUv]dcIlVEYPAk_Qp'Kp&aPGn:!Drf43ikI2>4:5qa'P'4ksbaX1pN$aQ85TNQD:r0^E/E=<_9.4X*pY!!!e82C;EUGq^%5`_=o++X^d4E@6cwc9wNI4=G5'Wwmq]*%=Q8Hnv'Lh*w@`5UqV*Q7BU'p.)!?9Ikw9SL`W6nk8#e")))

def packet : Packet := ⟨page, 2851, 4371, 0x1f258d2321248c8b20221c1a1b8889878a861e261d84832785828117, 0x402088887090a0786850503830682018481, 0x40988020706878608038584000582018381, 0x10903888702008607068584040582088381⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P14

namespace W402.LongestPath.Stream.P15

private def page (block : Nat) : String :=
  (if block < 5 then
   (if block < 2 then
    (if block < 1 then
     "k-D`/C!-%Hee<:9@/F:ZssedrW>0_u/pAaLWhsKFI[f!aZd-Y!qZ:R!I%g_c4J7,a][RP:i1eUgC6@uP&7]j'>TVID`W0i<[@c+dWhsP:iO<sLL:lt7WYrCws0;#<2SV[-G$]OU>aYk4(s0.rGgZ>e^DS+IMQ.abg[-8'u(#]bhtFi&u'IY2`Y`6&c59AoG5HC2<t+Ovl%HKm]!wAs4rn*dT[*)_q`.ptI*=,EngeM?1sXV`Ql4W%$O*7G+P!sstOItuHj=pU6Ip&kGJJ44K*gi5(D4p7<g-^5loU:1Df0lOO:@rX.S/Dwg,J1c2wTO9WldCL,/V?qpTU8dZwJ16fO(g')UTH-(>'pNE+*8+-1kW<,(BAR.1kRKS_XYbB9#^>5!hlYWWT(u6pohRT]+>CTQNv/s`_:2/meWWh::RW7D!s9)^HUED]^H65^Xb<<a8r@qrdh-Su5@,YRE>^oBH.s)PM9dRHT(J1Xc-Nb`ePTPQ!$ZSLVKT#lIA`e)2ekjYhI)5icZ6r8$u0+5@PK3m:KrNiK?WTGM[>@][Sfqb,S]Pgn`F6CaYO;_G5k*vq#c5VFIH)`NH^7sR]*=i't[`$,,[C61[=gC;'1JnXKU8^0Gf;^eCIV^;VqY8C#<?dn]j9ivLYTWRm1qt]WcbeI_M))M-KqLZJBogd;?4Zi3+Yf)_IoCch`iK%A/iNTs,SGnkAD?A<.&7^V;EZp@/!@mIMtX3qu=62,#'79G41?L[Zq[LH@8@fbP:'P?kdTS>5bq2Pim3Ln3hY)&4bNRg#D=#R;*<2:dZV=Tc+Q#Dvu!@unFPi3;as.U*/>trL3Q'a[b;kAmN(rp<SlsL,SGn.9[49XY9np_E/o#81Q&-Y8Wl6e1qaPcc8pt]-ogK;g'-Mb7?QbI?c@TshGpJ)s+EFh9*q:9MjcwLvH4i,`[K-)GoC@-;Ve'iEmH!-]_3Z8@`p7,$EKD4)o6MS-O=oPGZtFOnr)F0C,(o/JjE_h6K,BROoLB8&W!gjcbfUm)QAI^rsqH$rd+A,q$uv9uu+g_(_CsQJq9WhkPQ!$ZT<H-[8C=4YWPmK-KRd9h$.]B'm;tP@?7keaTVmDp/0s%3_r.[)OV=XP>iA=&IrS[/Ib@8&Sv3a2]!l<ed+gO(Ii.Mh`*v(OR*Wg!<K`i`jj3KO,tBPs<1I$7%N<KprYJru@ZV@mrPl'LjjnQGhl3$Y8*?-mhZSn`MU3q$tAC0%c$,Asea[K+X[iQRa%GdQV*0<G4QU[SJQ]L)2T#p_m6K4>@dW,i&nS9E"
     else "`W'^dUlET'u,(w*f2_7.^[Qt5!;gvo0(Ylne(edW.UA.h3tRBhp+?N?1s::;U>nb5(A)*J!@b-gC/hnsE_t0#ekvC)j3N,K?Su7'o[kmHm;tVc(3Jp-a-UlCS>]S++1JC4V*^CP+f@Z^S+ZcAV+Go,aXWLMH_9(nPSD/-s!bvM?JhV3X>9:V,k83I&hKsCL_n+<<bnT]LaT[>Jq7l;GC7l`CDYt=I5(:YjBR&uHAN,&Whm6``d!;i2Cb#3Wos'1*Ec)pM[.0PCZWIA6jVZ>'PWC6b2?R^N+WtJBR/$J45>A2)IB+EthOhfC9R:du-'WP4:%j1l$Q3kO%`U1NTSk7@&Yn'ZY'Y$QO(t5a0Mf/Q%E@[9:*Ys1tJ_e%nKU97+rX:+.%wr[nP/P1sPhp4Vtup@IifW;a]r:*&KSO*m4F0YI)VI;RCsG9QLH>g68foL3IJ^?CD_X>n[U(lU4=/ZLZ=[-dTV5oQCwbUE99?C@sJ]XN66`dULS6^CbI5c8O#iHiBu&#VZGZLd8Og<)WP.bGDt4a@l-Ou-c2GJ*+jdT7]mB?adaSm!7*;ebU]02^o.VUcpZ2S5F2&PunNUVM-lcoL.tC7;fj72ua<7cP%CgQ6edkX)=ic=)B6`JXd=1SCfL-WW6f&djZ;p?bv[Sh>Bc=Qt[U9H&TnCQV5gY-JBfpQD9HH,9Ou['m?(lXV!#XUWM*^(5#DRMLZt>csK'U!Lln`Op;Coo<q8`.]r.nn1a?6Vkk?*GZq-5&`e0uZ$/hORDe,jUN:Qo5'RqGd%O+V'!pb.rh.:8[KqT$PX.I]d/WL3[nTaG2UB>_gt9q^A4>(kTOm:tbj,gV<U63'>r-4u3:S#S:YHi^e@2^.sV04->sjEOYZ[t1.6;n)YX^$ATUDer-[dOQC^:T.'!pn#m:VM+Ku:G*(=Mu5_JmJkI&310OGu#U7ARs^nQA%V.Fv3fYev1GJ?qDO0r6FU2>r2IH8F-qa?QVX0Zjl-_O`+#?E?um4p+>6C5uI#IT_iSnD3HqK!bFcsG>Af9*n]N]ZpjB&C&YI9F3evu#OHEu#T<Wlkl;Y>^k#i1Eu)So1@buAo;m!QE+Zpu6q1U`[N.[=oWR0U-Ij;K+,var8fsI2!RMu?CHkeg2MMl(E4;e9^_#/tnL2bGQKUD;p'shn!:sD6TNm&9g^B-_t8gVaF>u49>cL3t<3@JOL6DD]4-h4?cgsX%tWeL=&'+>!!-MiQ^5>VHGR(-XNNj*`Z5RBR8@/w]4.-=?o*fFl4C[$;;.UF$FjMhgNUPU")
    else (if block < 3 then
     "gI8J_BJ.fB;;1AGs@_r)rHo0`s]I8t;.[EVo@K9=-odYV;f/8VI0HTT:hsP!q@MQ.F3Iie&F$<54:jGj]1%5Fc)o)sHg*k*h4K#9EX*TD7W*S%^c`oo)4oO7o'3iHlhI$k0UjOGL6N7g6QnE@DY1JBhM'1*GZi$@6Q-1Ajcw]F]$BXX)Aj%p:N1h#2GkFvHJI<09pC'g8Y?GltE8hZUadE.$ive&=:Lt7f)+.NUuUjhS6v+XVk^HCg6.2+K0rrMKsFZ(:<2$v]>6!2!.vp*UZD&h2][+R%Da&%KwSI(t>U4/eVAj@-4aJ((O56;rkfDf[+OU=aB_-(EsnTYD(BMGH,hW,j#6^GBIWU8cUQLuF[.lV;3@XTZabgSIJ34]n]nS^W)iJ;CG6Kfhj36AC/NAT%((a&]QON7u4d3FCr?dWrTAiWCr?dWu/sX)V'o7s=wkhNsTO--6]RF99g.PeA4;q0S+T=G^%[pTVMZlJog#7Mqcs.uIWo&L3NEZI7so4U<HEsT(G1j7J2qU#Jg<LsO=1,8+CC*Zn/'S>IUcRnig`hm&C*g0VKv(Y9FY7Y(+,#H-bG/5)+q.&,J$<5C!IF]<iFoB)c4BpHgq&g:XKullWY@dS>ZNr2b/((4R=J9a*F3S7Ofc5T6%M7c'5I<&_(-'_NHO(gHBImG^Daq*$+,b^wmM+NCvIiRXK2nrib'$3EV(gtscPiAgf6f5')S;b8i-/m_3JZN<1O1p#Ec>9jgT#j3XJiFq[qbXmvj+[0t8u[w/PEa_#6XW*$.TP.AXPOW:Lee(%A1ApRcq5+6wwKTOD:tfKo1:B((X+/h?$jKg?rNdrawcR%J^F(sRkgs?5FhU>2aJZU?%roq:aUhHvC'J8`L6%mtUtt+Y8=JPG=7MDX=H]PAP]'-/8[2=09[,gdv9gv6ARjSe?W)4t(NvwW[a)U=_%G^SM%K+gH2.!Si]j0*E^?9@,r<u!o8Xo=8+s;mqW!-ake@5X41,WPg_E$X/cC&,OTTQFZhA_FiIO6faKq$gq%]ofv4F/k#rt*5G]!r[GQ&Hk`rWq$*;c8)^P]w`DBCLo)OI,=bUl$1.&!uYG][g1t$tl7=Rc./SF<ZAK*]M^csaBGfkVL8[P.f-IChTOOI2pBQM#mXGnwsd9@MWq-haOI%iP0*n&n7B[m.?GB+1C^TeE5R1,-WBi8,)OmoGIu)P/?hu#?sAaj5J74FT<C!*G_=VZdS2#.d0n8sdO9hB%qWR+s;='V/SZ;DX]h7V#6*BHcF6F017v02mIW]F95GW"
     else (if block < 4 then
      "r?&P#CfM5@H3&C7iQK(5_96Z*f.`X'#YPb+P%$0eIwSId=q(TtLrtkeQCg*8/Sh+jP/COQpZ@%W.RaCJjjR9wao1cYE(AlH`&(H;mdiKTH?;7$+T+d,Zu,sm5n#$P`P?(3f12u<6L9h!MgM4!FvW727CURV8[r+$bhd9RH8k<mN@oo16Nh*8P7K<^mI>HJosf@k/1NM*g;<Q#I]a.s`$:No`+jgm,0JD:PpC0-)wgTf]8Bwn5q*9[WaKk2kb8=%S%I[;u&#=+,<lTcN?/hDk-5XIP9);>*g5-?+d'8I2cv[&+i(nn$ZsOLKSh@uGL/@7Og)XJl3,*t,`5CI)JcJ@9'J8O4ev(L#J'nF]$5pnFA'cw/uq;L4hjEA'qiK/Ie8)l`d5Y:s&*B>DX(pAigu=ns&E<:fPZCYb>Fc8-++&JlfBq-@32hAVQV%i8BP8IkQmAC9@bS/<^5pd8M[0DYr6.(7;f8^4Sw)[&4vH:*hWCejeGQAJHTY/V$m<uCj$cN/!WI@g6O=@@9kRZN,(-I;XHXZ[V0bpa/Kk0l,9%!:<u(&4%#RT`nhNV)OJ8<o,i]+)7HckjsX1,5&JCnUW=auluh3OE;e%M$Gp6CYj:EK+]cSZO1!fnH4fgdKbfUWDNd7Ucdj>ntf;(#Q)%+#3WZvqWaLK.cR*B)et7>0QkB&)8pIBIHF.hdfVS19rY(-lU@r/e&5De]W0h:)+!<6Gq=vo9N!/0`D0(Z8XU4X@tbA=;%<P)'K(16%[*+RRoQM_1@9j=%DD;n1oh*gWGcDs(?n;MXahXA-JeHtFhXTld$54LfjW,1ka/K0:4;hh6:IIG^/It1X>PA+qdW*ehW>-*j8-Y92[11CA]^:+Z43S4!>P?Xq)Qh:Qi7>mg3nD[<pa#8*XK?ZYT6??#P)ww`8.k.4tFZ^(cCgf6fKDD8>etYYgK]NPeF9(XUgY&WTc&VoOoHli+AIQGEODDd(*R>)5k^nTB9:9a%MHgr1]BK>l7,parj;-4UR,,4-g$2:.B5uJ7(&`^O()wq%[gT9do;f:lK=CulQ'uQTWSNil.+.AKaA'$&NXLkd@A]XZ&(wb?/QTR9OenO5Wa9&8en8'q6p'eO:CG(a<ktnA!SJMp#)<=>p6Ilr;QbFZMWX/*O%EL/KCoUBM7^fn)G7IRKw6kA7j(%H`j@GX?7$0`TP-ZgI:ZeWt*EEkA1]'@:Q.LecAXB[/nE%0WMhrcNEE<pH5wpWVM!cs]Ao<U39])5G?SnP'C-CEs,$BfBmJ.kVirM]Zo8[D=qgW"
      else "C/oTm[kG9;=Pa9e>uHQ*/ipi>ek&UC]h17TLm[*-s]bYHQKuYsR%iR7r#&1e>`if'$:o8DnWa(/DPkj?H[<8W4WG3nW3D=BB5orAQ+(3/,*n#2>C>#XoGTVJF&T`E5o_QK[SuOQ]rYJ=[fF^aCWPC#(w$FtSSNma0fUlECma.aJtLKKfBw9cJlO)2Xg]eaF&Y7q4WM0bBOU;a!.#8edHEm/Ihb1<'uM<.r^XbR0nWM&f#C9dfZT,sS)Kw6?uMN*XP@iAD/4h)jriBCA@6Z>Rt3oejO<6BAbA1&eBUB6au%((k;7joj*Tf]@DtneC2sECH4S6!r')YM<O'g3Ivj+Y$orQ-q],d?4Tc6;NDPCXEM:;@.B]YDu2gPgS^E50sw@`E$AAWKA!G0os2HKXgCq:7-ifQ+>7K?X.PRab`2!Ut[EAtHhDnbmbU`.VjT9RRK2IsNshH)i'071HrkE5Cn>(n(:NI)=E[V/l/u*-N$f.L$.8jH?bap?hcS0@v)e6XkHr)m]*dcrvOA]CIRNkCb)0$?d$Y!&e]JP2aIPX^Hs3lWSt^-i[/&`7uJ+#&Kn88@L.4U3iJ4*uw$=@O;qgt_('Fl7Z&G_W0Im.d2o=mhH?qvk+_Z@#j#S5/?`1bIX7.:&YM2RJ(cfDw1lgtEF6FMd;SbgN<Fjje7rS3Br!dXl!;-M9YX!Cl>`AbgMI^uH.1tC>h8]?9LphqsBX;7OMev15qFZ6TGlOUJ*:2dkHf<(,V+6VW%rqT7/gb'FltsX?MqV=Yg.D+wU-.`8rU2>E.J;7M[aZ]p2-2gHtUMfUCKCEWWqi32ies-TN^D.oX)q!D?g]0paq#Cr2)to6=`:WM8f,n%%oTEqe^QsCjRQ4Y@%%dpl<5F[5EitupR?BAC#M*jidLFlLl=`TZcJo,50FD?`4ea-]S&h^lD[Z8$SkRrB<.l'V-k#3%i3IB%r>Y2.7h6wq^K.ZeWa8s`?+R1[m:pOr46h!kQ-VuKaku7LOB=w(6&3ti><:$pT6&gRq/=k#PJRk3./%9uPbEYOOZHf8M6sMW&d)G,rqoT(W[.CXa!u_Ra<WC1n-:0U//L8d]5$R#2_k-Zas_![fP[IiS,5UBesp:39,:KPV`Y9291Xdg$[0=_</>M[rkNF!]-u5Rbr*u2<5p8L&im7l1-hV8+AWUoM93_J5FM<fT;t)6.:oec'HcN5%E/28-I!Khg2%n_Q,0d@i*&MeU@iEVG=2Ie4^7eY4c06BN].Xjn*B+d%@erntDS`jTQq'HJBqo@/Nv:4gP<8$")))
   else (if block < 7 then
    (if block < 6 then
     "-t6Z@SLJq;BY_**Uk:S?3[s$6km6^v_fa00=Y5AOp#!=WL:!D5ML,&`Ws'4Lgpj1K#Wj1LXYMqfBP=<$;u&@j5+NG>_>a_S*O%&eH$_IPW,3pM=vv(fPGA$>bo;Hn9ive#.]9`Hp&PphI<Z=B@OflV8VJ-dGol>P1*'>2N<[R8<E2BT[K#0=PC#UWL;2^%4i)Z_/Mo2urVIu!(@%raM6a!MI^5'or>ugv=RhwuRJlmmHjr@)ofD@Np`e,_h9T5G<+9eoZ&*/r>521#QPr0t4@Mh8e<I`1i_bvj03Vp[aS02q%q-Y#FS%8w;HaY`E*C7Z9TaJ-C+8w<8>a^QU*P4>8*-VLg_8PbtJX3U^&#HKHBsU&XrOU/_8W[t<h`0UQjt6$.>:@jWGRB2L.dps[FXk&a_bU.Wd4r)+QsYO5,mULfm(OPi.+![+C0^,K@nFLZkdG,ZC^n!Uq%]VUPWrB(fr)eUvFS;_e6=&hn#)8?Dcoc>S]FHqC4_];36C`QOX-wqqbjmg>pMup@T/$'qCjeu+B^dKSu&[RkmBJW+T]8W)aZ?28vZTHm->,@pBGTe_&snY>YJT0IrC''/:ws.<rGdo[DpcL23U?%WDZUBUSWR0aR-2mw+G;DD>$N52]m3[G6[o2i8ek0@^_TUHDRAi5,KMg<GM8*AK)0Yd]/HLuF+*NiPrp$_1#vJnSLUAmJsNljhckFX$q$B1HkUu/D^JLrBsU]v#l6Eu/Lr,a?KOdc79b$LN%X`-Sa<IQU^1)1>-!c:4gm!Db:[tf`/g)1AW1Aoa4J!3Qu:$i='H:[a;q7I]v9%kpLK@lA+A!1@>M(/)gj%T-e)S1Ils;CIAJeSgcD%*<`SV.rg`9CNKO!)fNaJ>vc0LJJ[OS(?nc^o$#5;O%w%*q%Q(h(M!s!5DMc$'[9miSdYN^3Tmm_<Gna_?[9q,@$)6:%^%b+2:tmBVF[D/;)HWg?8/tI6`Uv[hv`v>GEaK$,A+G^1!D1War#F@Dc?<`hcec(WGBB5^@5gmF]fc,A)Ou1B_fDjFw/os_KD3<CYhab-GRIe:Sf8`cMX;!4!'K!q/h#qp>ZehAZ!8mLccQK894XJ$5Usdgs:A#tr#P)]aAJb=5h<5k.&`)=.<+L%+KNc<V_c^<1j]4tor:IkqV]a/AI%%%0r!^0-5,)`FLrMQ6q(F%^PwUaBGGG!t(P)(4?T#VZALLrrZIE0L/,X0VhcdndTOK:YqgRDihUFY2h^T`<V1QUe-T7oj?tPFe4V)QOXZ(PL`Q`aRq<A!F8A#a&9#"
     else "+ZKw4@f;sO!o@snd*]F_bwrDCBE6WnYdakQc=XP@E>m;,/!H^G(rUl18.@FS_<]Jg<%qKHQUB9K&iawv78cpV>`HBt$g$$qjW+R8^2*DAPU`iK%lrBD*,!5B36O'eUm0R!qt1LV-BWko%!8pq&ihB*Abp:0s1#!_%T*;mt)`o[53<c$qE.IT1hR%!7I_&wq^Q8tk%U;Aq8?uu#fTRk+7lFGjwS!iMC0W#>_g&M@u-)692hH:o?p^Q>`N2V:]k3U:F``bA)owlgZsuLI8YDHs@phe7AbOsQ]I'E<>??g-795(BsJ#v:$*4D#esSkk-cl,Rp6G8(%];(a69Xa9TbIHmfAFc1p@Q0(/O6!H_MH(+hIVg_]nRQ#:t3;!i!L2!BMaZNwfod$Gmi3P:%qK!rhsc6d&q/#eONc!Wh#E#Q>E#etd^K&h@@Y!NCW0!TB!i@gQVfM(7#/T.mpl^.WG'Q_']q;p[aKmc*V@@0@4L!P0,=i_FSfjwXU_g6*=MZZd=$mcsrf7/BLcc9sNn`_F5-g=iF-'G`)])_5@J&d-?5mTUP=o-'%#h;F'?_GP1#)$]SRZibe`2p7cqDv*pH2=_i%!lL7<^gcN_!P0l4Vmh9LqFYV$$/RPvO?2=b#LXI:emEecZTlCk!V-/GA-N+dUbc4e[p`qYT.--hmR_PYUF49Tg3F,EcC&;6],6@L@+O0gPP?-RgeY;^]L4q(X=)BL;:_I]VwWcErXko-L+T5*%+bv1ZfQ#;P;VRs&&OAorgLVu&Cvi,T<^Bla'2t<p5t3G%Ecc;PHciDOwIN*p/E1;QU@-3UG^8omiLlCN@rRtg5hZd$6ISTk!d^]T2)cr#ks;L)&b!4o2L.f$2/mU,PGv_W'#m*RrD:Yra(Dg(9T:`8wSR#B%FrMk4k,WlJm%`hTEe!i3dR+GkbwCf+j]kcQ6w`f,-*t](9)?QaqiI'`]B,!NoA1f*D^@])7GGgf9SXYqmL1$JL=oQc/,-Qed^InK3UNi;SOri$Q?gpHbYUp$7HuOYtXUruCsLsQG<$hc6%p[O7T[[O:96rdW:@%3@bnN&0[6ZjL+_hYJi`]#0ithd1u3*o&H<#IbH?#oj:ek348RX1.nYf.I3dk4(=iT0iKO(uR:nes1>6k/sKuIh3D=dc?A4g4L9=*8Ug1m+wPYNBl`elUPC-tthS4ttglw*S.QuT@kV:_FS)EQX&2J$GI`l$-F:1a]kj<i`4V2Q]ifqX.[+Qf(cZ9TJYGKmiLY=^-uV0PUNKG$Q_87g.3*GP:3hDTefL-")
    else (if block < 8 then
     "$M&V^i*13#$P&X`h`0o>g/0lG&f:BmPEOvinq5Qb_K&q%[kUD+P:<as*5XJM#1<wu)Q#=,fN'0(Kf&E%)rKU$[m3b0%'C9!9+m7h)U8b/)piP7Qm$]9K.!;uZT4w/%/sR::ts)Z4OwQP1s`>wdp&1.g6EQ2s[Naq't`9X6j'9t7M7NA!iIX`tqP@K'%ZHw!P1<(.-A.e5R,La#/],.S(?hWS#ctlS'.]I!PUb,!lL[AA.%8j>msD(A(nBS#MQU9A&^Y1Wu%rEn/E,,iwsWlm)GR(bk6#&hWYbAZgqO)Zc(o/!M0IITD$)Rf,d[AlR**%MovVfVsk3uUV$)S])N-YlGHkA_apV<cQ7?ef%uU+miuS3i%s#qrn$7=i(R-^[h<?^/c]2N!gB^@,lhsVB`pU6!No7J#IbC5C>Q'6@.q**>o34F!M1HpVr.(egEdw^b5Z2mmb?OBf+82HZeVo0]K1f-T]Uqf[EKERP:2Y_hW'7Gp=/#a_bPaIlqWqqd=3nctc>PPPDGoDt)e3M34d[XmkT[BT@Uu6MvjN>cJC^>f,cV`mdkCoS#6K#.f_b/!g@Eo-2OA,!W!:$pGdI<TFRlQMp!wdTGQ?^pCg[mX24b3VoUD1f-Lb^U``T8PT>RF^@*:/mk^bChWKs;l5mF8^fg1+Iah$f!oo]J#4i9t4/S/a3s7R[!s=O-p>?/8^C>SJmh=9sgCP1ZQl1%Hgg.F$U+5C9tXBDpY*@HY[48^uL+:_eTelm6^6`QIF;BJ3!oov2$-%g;!kXEw!NIV+(Y[u,ZgicTk:t^_YT;he]&Rpj].o9B&DGisf,^J<TAI[E^9Kuoi120QS36!7p1d/bT=#(:md'!ckm-C]Vn0kn_&8)n]?9Q9VoN88g`7?7WkXr(aBM6j[47!K)wYT>=p./0#L`&T#9(tvC!D-#QX]cctX1D7%2RUC!LeRm!PTEs!M1a8!M0Ss*ooF0@/e[T!ooiD#9M]jo#6ZQO>4Q0a$`)m_F@tdNg9LD&uIcCY:-WYY:0&5[r2sXttj!;^Lr8@fVj)alDJKoPJnS0c/OM=Q-pb@m+&+VV*EWYswP&k''d!a#S)qd#Hm0<f.[QmUZs4)fi=i]dnl_v%b'SeYQ(IPX2il*lT#e>X6>'glKL!]f&LEZpE`EOb1@6ars8RQR&C).prrmMPVrlak50fkj!WhXiq&2UZm$5*ipt#Qo#6e7j]IJ[o0dTaqb>!KY:-XKTI>CGPHTw#]/YB!q`')N]*+[kDYg@R#27,U6JCjro-Kn/L9i$9fAMLG"
     else (if block < 9 then
      "KWPCfR.YG:[QKsLQd&q]KdU@'(^r0!Zb1S+Y8@?*Rw`wm#n/R6diblApFeZJZfml]qcU`7$.fK3ZbUSSZdN:YX:cTkW'.BU]hmL^]hksW#1iQ35la[0!jdWeU`XL:dP$?,ZSC[weOOUkg.-.w%Dna^mf)bdoi[Nv(uw3K#g;prVt5/9CqnX*ZpZGCr_Joa*O_lsgA#FBUTuhVU-7<P$Pquu44a(LZke/pY2gWkMD<bXnu_9=Xu%gPk=8gk)Xc64#S*%OVn7#btMn4rk;8$A)ul)^5IR%V^@R/ioi%Nv$PnhRlV165TeZH;(#oIHidg+:$Gv7!PN3Sg*rG6?#-N]UYOsFNbv.EOlwaBCkC.8_%1^w1p:3$NX8N/A*mcpQX0DjYMDN&V&H:-:_^!PjsBeImSLjFO):#N^meX08t.GmMibHgpcQ.f0@EOjsb:+ku_^_iqK5n_D'_DR4#3tc^49l0j#K#CG#-R14;6nAi_V&ogYQ3vDVt>,/a^UKr!p9Y/f1@R)Z7=ZP$-KM,_T.CWOuO-QTee5:o:[&/&c`[@#25O#!opOo#545c#KjnW!lLtUTEa+bQm$JOW7Y,7q$;`Xq)kLdcN&dIXvMtm'[#O?#.k4fQW_jD%0F'ob:,7,VuLAl27heno%?!_f,]A]f)5e4]+%*dVnbPvVsO$sQi6LsTE^t&ZmBIr,3HTi!k3d+lR==@t/i86X13n<^4'@X%Mp(*PHcVV^-RL:pg/iv#JwB)ijZkIKIck<[kguB$J,(3#26(Ah`1+u?J_6#ZdF'4VaN3Ds@7aiPUWvk()k9]#.CEpQjm%s]#_F[Kh)nd'u3QrO+EiN*SRh%#g<3(UZ2[2gIGZaUZ2I0j%k(KM`h2.'@+W,!h3DDnpQbw%M&N:gFAS:h-DJ1)ov=c#j6:6MDXh6ZX)54$GpKj?,BJ;;od>e`E+@N(`TsfgJ;g[_aXHHD$&$=hVF.=>iWspYt$b]&@R9[3!C2L!Rd.Y_SW$k)<U'KT17UD_I#<H#KlFNpCA`1gBNVJgI<'!SLK[2]:hC>n#.Ow'_G];#-wPY_`H8nO/8)ESi$>_WfebsnkbQ'_S`><g.4L6N#s38OXoXVTDJa4Si?9Y(#%*[#/ZKO#Kj_h#iFc4!V0gNlHG3-r8j_BTIpZJYqm3O#eQ;l[E8R8b!vruiC#v0a@&bwfhIjNi($Y8g-fsFjwqa3$fC+8!Lb%Fml$pbt/-+PN>)Eik/<%@1ChaJUT+b56biX/>jt$^UXBM_WAgqu)8`(hd[rD5*m=tJT>rPW"
      else ";?A<G*4@?=E<6gbYr=&t!kY(FO73c'bZ#0eoLBXL*kXWjp<pI[*Ni6qtXKUGP?P&(QXmpS*3MRJUcCBH%cew@O0l*)](`PGW'%<?')lD?9@AMLYGVW^&B9D]qQ;w5+pVQf!J2]XRmT+eRkXSSk*C-:T3IEgX=(ABdWdr+%gV@:!j@a.QlUDbW%HZQ$J(4ut47M`gIbV^&E6:;`)8IiW[P+?&wCnddY(n&__$flO*0P#)7&3hTD&t5Pr&mm$O22TPG]HKR5D99eo&,(PN<>Ns@bt@k2)98@K%1rOv9K8&(WjXbjto;XvW$Ut<uMh$2vU>PV'+pX77%Wfb3ILm8cf)no/Df&enV[_]8A`h,f$?_b]@r'vlqU#e2jKlH#N2t?4]vid-PmUb`+[T5j5%c?h9kcEqSIULiu+$PG0;2:=8);$&fiKgY%D)w6,l#0u6?#/5Z%#0-F-O1Z@]h&`DwPt=W1g:/H>*Nl)K[r;HH*QmF,#fK*##g9-CKh=GRm72!0T7*Y[p:5l5!$Q^o!+($E!2Y'.!;(Yt!D7c#!LJ3k!VUs6!c-T]!l<]^!uTkZ#'U0M#3,i8#@@V,#Lain#YcJd#g6dJ#sMq3$*+9u$6BFV$Ap)*$LA$D$VLcX$bBw/$nQ'a%#YG,%-.b/%5fK4%@wqb%Kn.u%U'6o%^h&q%h*5$%pt+!"))))

def packet : Packet := ⟨page, 6439, 9630, 0x2125261a1b8d1d8c8e8b24221e2789888a8720231c1f8584288386828117, 0x302890601880a088786040584070b0983828581, 0x3070a06888987050885098684040282018381, 0x10a890405880987080786850203830682008481⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P15

namespace W402.LongestPath.Stream.P16

private def page (block : Nat) : String :=
  (if block < 7 then
   (if block < 3 then
    (if block < 1 then
     "S+:4fo567qNqh?+AE'mI$C1VK0@BiGeFlZNtdH8/sig+W@$9jVu.<1*PC=!.*ZI0J/Su[pX=2bdt'>-w'6`<^O!0K*bYs*qh5;u'C[*c7B:Dll>&61*KJ#A34%mEt2.rG@7EqBCr]?Y=p+d:gjqt7DRH>9<m;L?.6#C/ib2uk/gbV*fnbF*iZU:qH<O$noP9aJ3&$Go&rjZc8AQw$6ngqdakC[#+dU)=@H-iR?KhZ'U*(U49W4MIu^dAR_46h340,_a)+K3=DOn9F1@m3dfUS?kC<?RW;dR8Pp6MTjone1/rK,@u6G`i#ud.Ek[kc20m_ne!0==ZkB^Y4!>`of%$1Y8fG&>6[^49ii!a1%*7k)pG`9a$,fV<'dll:+'`R2&1/EEi*+V8NN`64/9sXt2v7J6-NuHPna#5bSZ!!2G-)l:,IG/O`[QQ`YtKGZ^,*s)hH^qCLq>mPf!&I8teUK6!CInU;O3#8pV=5u35#MO?u!:#P^Dqs,;/'O'fN1E!a_`II,J@I3$3m>X&<%H5QUl+'ZuZ!fJm_wcjY0,_r[dj(!WC_Ip#mN3?'XmVR'jdC!iH*g`ED^dD7^!cgL_@/cD`LA!HeA$<G/wk<T.kj,d,>2YG+sX9VG_3M$Ni=<Ha6NdID/CkHeemJSI8IZ8`hd[8t:DlbjL&6_(s3Hi,?<(@e!M%>0rIq[mAlkkNYVPrL+W$2GPVYPJo:k36l%84aQ#Q^]hqc`6Q[vY_(j_sKC]E[+9,T&']4@Aq>DU:@t5YfqbM^3sr-&je,^Gq*r_GR#dF_U@1AK=m/j9AFW%Q`5r]c'#/Mo_tfJY9Yr,hMU!^eM0>$OvC>>aHD(R;CgK9g(U)Vb42W^Jlm+*6(O;jUaAYWeR*3Ro-)um/p-5WF`Pw/.t<wY2bg[o#97;#O8HT.<mcW>K$qk]2MQoML<YH.af`I/EK'cZ74T:K_B@@NhW_%m].!T]4)/)@S?u6ZG+cI-<rM=,v%-@wRl`(pC[(Gh5[a9aHTD9i+J,nHqNPu!;G>^h+HU6rV3O)+hB`I/D<hJW#Knsdfs5/%QmtGf:6>.^'5nA3mj,7S?;;_:vU;`*>MS$Bwp3G&!lelc-E(FshV>l.c66_u,SIJn,'@?#$M/+?VK%YKHX50tNJHGA7!^ZTNBm1RV[i5G=2<9H]//I#!DoU=*G/T@[ZW4Vn1&lF&V#mS1CeVU$[rIJ_6`HwE?&h2h/eGG!A7,knVq<me=.s!2%4t/eiDXJ*oC>Yk(LYqQM?2Q*vA7)$VLa&;6%Md108PWKj"
     else (if block < 2 then
      "I]V3i@]]9Y1eZFPitDL!s)Igk$TE]w<I91nZR:AT;uG!Pm+,*uYpv[`&<gJSCRO?]Hnw6R;)@F2^ChKW`!Gw%qti4@ZV8*YsWubb.&AKJS-4X!$a&TGcu-^wnWK/waaMeP8%Ze;$<!0T8kuo(N02@`J5^e'3.:B!#-8RQg5#Hlh4rb6f^<!gnfp[5=*KZ9*qnI3!jvRbS,Dnq/f(7R^05F^Qpp/.SolXXk^7C2/NG4wWj&#X^SEM6XD<9Z&JFjrjUD+^ocQUNbr+aLX#--(?LL-e_a0Hh8[LT<+'V]2U(,onXd5.u/(Ms9IP9eXF>jL1E`bJOc'IY92R#$lX8K5DbbKd-Otl]$FdA4<D:QqdHMVQ<Gmp%fOfJQ#VVpu0>iXIXBfmm,**YrkK]PT_G11A3kC<b<rUFPHO_]Vh'M`'A=CMUVJF3lHtNoVq&J@%<[-Anr#Oi,uKS+t]6XJV>#A3Drb#3Tuae9h+oY=3i?.&9!@<D()PI/;'h4rc[Q1?bpT?6vX/fTQHqear,b(FP<p^jD>M)Rv`Vj_jv#>r[_3Of''0C<__UQN+C9!%BX.=OIQ)SLE]d+#:v9a11M:'Lu$3OoD2TP$oJQ:`9&s@mjmq=HVGG0#7`;#mgsR31d?L',m$A0WLv9k<ma>(B[iK(Nbj/GjO,L)]nH$^?K:Y9N(%/UOMe@i#X>>a:Q)XRX=uSpE65[R05DX3W<U0)`>EBKL?_S^dpC9wnDe>i%O@[P<>Wop7Z9<a`re!Ve;<:?&,dW?lIu7'jlw?PTQMq['$lD2Rf@ZOaE0LHMi9=3/-j*>0bU@cW]m[,Rt[En+t,ss(&11Mo0grIJ[EY_?3>@;cWhhk)3c(]r3OTBEA->0k?P[?ENtT&G<i25w!J<N.jc#%!2LA+MZ5!j=eRHI]6Ar&]JtQ7mga%2=6aH^]s89j:N<Tl6Co*ag:&>5I?2D->02L8vdwrXAV'4p3sZc:OX.Ar6-bEU,_Y+Y*5%lNb&VbDdB(ZLhe3A^.,^A^1U>8UX_RegVd:*M(OoJ'Z-SRNWYqU65'LLGs$6WvwfeT9$vmglaF.Eg=Jv6TYgshn,VfXmVQ6cD!*AXLT5?T8NpR;iX?K/h!%c:M.sNnAe/)SH7FfVEwlHX+:-nSq&ZUTS5^3G_^^1MUf`&[3n]n[B;6v!][0`0uonFlN,QUg6`(XGkLw8+3s/s6'jg`*fh1f4j][e]H1Ce__f>5?60;P]@#dR`9!4^6-]7_)Kb-Kr9K&tQ0AV_M`QZca4v#gX@7Jn=1vnLSd4pg"
      else "j`DXrDho[#n<2%J,98'ts9ABTZC<CA[EIj4fMZgG(dHpPJRBWtWM@g:@smN(S_)o.:U[7dh;A8v,COgS<mGY'MP&6Q9Vk_#DNaN`;8P_[+Wq%oe&JsVMJoh4r-eWv:-31L5(:WT8sZNnBZ=OrqW!)E5Dw^C$m(rlgO`gKj-'.l=pX+b?=a&b<2/Ibq8fD/aLfD#rHGb?']%bl;0t-OdXg;,QFgfAk`-Yn,@?i=HuZ-lIIV_P+7`X3D8<##ZU2mP6&.%<Cm+^Ls:1!goq9uA,``l=SaN'VTvL5tThh_5X)iXlWfN%Z!Ew1)3`R2cT^$.wpw>LH.V`u8Goe8Ql/ZlZrbI(&s-NR&.5h;c=bL%d6H(h<<vNRPmN@o)mHY4`t<Q2sG'ma0[.5&mDX@MM'40(<lO&:H-QpKA%9HRtZ/QOdbjv^*n4oZNb@pUPe3l=u=Mno#cLQ;=D]WUsD?rC&`SYHnMa5.U6<f/SS`,JCLM,5?4S*,W=OU$3cLQ;M$A8:*g]9/gef(@7lsVmYYH]%e=5Jp?'#GF@iYXw5D=4VQ'`rfQnF2-A>$F#>-0<osZ5[oV]:a<FYTjUkQpP>iY5kA6A5+bKgd*]QcLQ<&(,t%3LLcJHcuB/1`U$J^s:Fd)bG*Z6=dbtj-#$Ot+EVAlZQ'B5t:$t&7R8'ia6Z]`&.tde7i*`'$YZVNHeYO.gXYHXs:Fd)g6_.Cr$Drg:lr`%=OWJSPWSjJ9S,K/#CE(Ignwt$]00durCsnF_tnf_eJNV,0-Ap!NfHAT7v>*M;Us3YN#$$*WpL;[gdf3lq=5c&,hSq3PUbY6A`6[_]IDkoe[B`>-0!7WIi[@57M,>7/rfBeMs;+vOH9't0Z=GC]!f-6baP$]id3fn2W^#ep&^'A(H%`hlmc0,7qFo3+OwNMHR/f;]>25bBFrL1C8C%Rjibv`.o)I`R%VukHRTs%nLf9.tXjW#sZ_nikl+^90#]4-d*EnnUqAR1kL$LGmB(u@#$PhZm.KQG@M(_:r8^q!^04rS>^IfD1qw=-@53*+D*II+=pF@Igl'u][lel/k+KTP_H!Rm2:MhAk+u'K>wFFvj/`L/h3wMk-AfdC@iwE*@<-FBc,G^YL9T4@&:hu4nd#]g`u.Z)]K&F2?9;-+&8=Db7Y$0/`f=sm>p;b60N-2mIKk.h0WO_(FO0RiDK(Ur.n4B@U6oL(=JTukQ!#Um#>r`ID4p>:iv4lo.,#@_d/PNG?@_1c%=MYsgHcsb?4gfl1A,#5)>f:1$%>914%QiV]sbef^wm8t"))
    else (if block < 5 then
     (if block < 4 then
      "NE2>Bav6lk,jn>b=QIu-+8md[CR7r.G2a3q^DD@+,mH%0=Q[u4NX*OqJ/8`vOEI+`&h(AUj=UX?gA)/Ef]<U1ro'eZi*gFp*+7^`HP?/vhG;530Gs,=t6*Ys?5kY,r%To^#8toL5vgGKfv<>_J]!(aCB0'7<42f]&^QIr.sq._@^L5nL/u=w5g`C&`n'7dSk-K:k7EB.B'E;#*%Ob^h31kOcE-T/[r$%R',h<jX*WSl!)vWtS<A8hHVAwJL`.,!D<AC2s<_Ank1d#%EG?#N(h`B&+'LkD3DmA_3-7$lp5odpUbqB-)#:S6=%O6d/Q-`UdER;%.'[;Z?))C&H2fe>4tV*6IJ,ktom#:$nKhEG@)V7C4s1;']`1d_E4;L5ZGNCY@3YLlqnv?[2`:g%sm(D[s.J8Sn^M1IPp6t077flTtnBt`:C8q?tUf<Vd/Vrg`!16#PJ,&Y@AQ*3-vrVfh@*RjJ/GJDclg<a&>G@X;PdI.bnnOwO2H/G3>e4?P%>k&mLBqZ>w)IfD;EsKTMvWDPWpa>Q7_C:n`Uel$C9(OZEVJHE.qO3ZGNCb@Yj<3q6B_c=lJOW>8>HL7=4ww=lRUB-!MCW$&BU=*gC#:`l`b8'G*oli<,#t>?(ETIu3(PcuLi?4#SWZT0E&4pI8X_U6$?-D(H*vQi-=lE)pTwn4F:!q[f0hrivdU'bJ/:pI9*lTDiQ&7>w&4d7gs^A<B,gd4bX't(`AuP`ZZaMJ>TXMbch/c,ID-a5O?A!G]G9#01J`q[Ym&OOC&is=BQ]79:)2/oA4T7Hch]2?wW!0B,FPbB(Q_@^7?;08X04rr2tEJ)6bfOiu4)NaUrC8Bb'eh;e*wt;v_nJ_Ql%'c/?bb4l('b0NY'!X(denQ9O?9/TRInQHY&r2DD8mc3<cj3L%X?N/icFdpGqOr>[W[3)Y]0<':oII<nf9gN6Udi_A6.+X$!3=wLL*vod_+h9%s`MM9#XjFucf=`[=82L<K,rwa/Z>1=)W9<BneDTpVU;e%]D4R5#BY6EJ'@QKMftHhudZfBNt<C[Q0Lq.=_se4nqQS(I&L',Q(KXM[+&ij#!d^K=8imHKd+i=['>E(dW12<9d(SdW)eVG7M$0Rp:`3p:in=3GNs(Wd!^-Y/%wq1'+r;)ANRdHYsl&0[!%^HHe8%o<!lE%pS_G6#[*duPHOea/rT+FD2N&)e*$;A)0r._)+<qktSq@wb!2%NK[f&h2c>JRNMQe4+qb9O6h)Q2l')/r#t'>-w'6`<^K7_DX'r=^P*E'#K4+9'l"
      else "+]8pLhwveQrkv`0WN8Xqin<DtCO6?;Uc4?A96ut.l<0E9im-ZZXKqlnK2Sdw=bte-Jnao-H9>jujeZ%P@O0i+/gIjo:uZd(?'C]0`F<77lfGb9+w9Rut.r:KRv'%lqrdEa&rA#?Jlg`vTTIJ:@gPL9nUPr6=KpH/aJOW0Y%D7LgrgIf=ZH)Pev_^eV,!n]RB'Z!D+eU_5nZ&r's(ibOU0?`nZ64.R4ji;.o$buYX*c8nVO+.H0SYKF]CVwOZoY;cQk0T'PPX(e[BNXXl2*'Y9:P.s.n4s+Hou!P/5gYkpog#C$VUdlF61ao_Zi5l-c'iYZL77(m8>X%^T9?VFNto+r;(@XEjV'QRcA@XIET)i33.O,@:KH'a?G4;>l?cJODJsPjjCZ(SRH8irD*])9#c=Ug'_=:Eadd@1v7fN1UA$=k9m((EG1Jo9D5nR7I46LeFAN??4fPR_Rc^mQ,Oq'hlFet0;2.7+C5v^t3Xg`W,DUR7MaZ@:l@so:uJ[H.af(nXSr(h!j-SZ=qglqmV5P305f9&qJYUN82,J@a6oCDaI</@4$P'L$70Vj7CIZ3%j^U<>9g(Fn2m2<Nt6@eqn3dDoDL,[MVKC!=hkKH@NC$dAosRJo&Y&o_FJ&RJk1SY`CNdiARpa3vuHe[hkH.u5b&la+E=fBNO?iQu:/6d[i@GeoAd^ELGS-RGwsWtapD7H*MSH_USt_DB$67^!mKQg7e9,;oK'pV6CJegvXD_eqMaFqM#2KBf3L&8!MNiJG%A@`I^fM`XZl<k'^AjoLhcb/sg+jF.a;flGME--8RpIF/ChwrGmg!)I3g,qFZ'$qRgr`DiuLO*&m'JYTO+6eo>K]dAn,mq6PuN(r`%0N>1C7FI:!11pM)?!70Mi8Hd2%^5uLjGt0oof7]*Z@8!Z5*t-tu&fnfPPu`cSS%HlZ%4DW&=X3<e_cCwqtR9`vSbXr+[Tf!e*A/b#I2F8SQoX2wQ^(_NUEG^hs.,?7Yc2]wWgUVwl9,,iILG0L+mAhtgUsrK$>B#)kq(eeJk'a]G*Q>FHtjAVgW`mi:;dL,gSZkVeURAAAn9RIYY:a(S[:P>n=ltP[CTHwg4,XO0%0D[.va[pf&`W:8nolv@$.E4f.Cjr[lXXk8?tZ4fqMimR.wmBn)]Gh_Yko%WM-=US==dsU6a=s%bs@:r.o!b@$0&vO0@Y)R:>knl!'`-le=osHKc<cMH;YgV5'$pnIA>e^*IB'^KvX^erGG,+qamBFc<eAIY0q<THnTmB%5`FO[S9$%66_q+qc(e")
     else (if block < 6 then
      "FbnL:J<8+kCEU=vQQ^5L[k+w#[X/7?Fs5p-btR'rHCSvMO&hR8IM6KhFvfsB_Cw7'E=#Dh[H[f#-w2q%baSNOsYu'S>*UbAg8AI<Jp-`)tb,#eEX=DY?1&6'[=iJTg&WucX&uV;)u:q2^=._O.XU[%_B!5bh;eKVas0qdLX-i7]d;ZoHtl;66WeD7DUZ)Y^t;4I(Pc>DsSGW<'B&nYcA<r/CEX^G'eq,Bin,&!(jn!IZUA+/'0WI^bd`=D3>t@fl=,n=Al.62:nP?Q](NHpY2f)`[gd?)dQSXUCQ%,&tC:+*/9kN&[jAdWJsrL6<*Lk+*6#9'>2eB#IXA*Vf?P,!9%=`I(3C?NE)NAiquWlsV10/4mA_f,?TF^g`Rgh`i9MCngs*M^1NtD36Bg/NZ;kc2N:f,aj<2;ak%THMphL!q2I2N$!SE_n``sa/=Se,K)S5pwaMKc,d-NLbu0?rH/reQ`Sp$_9,PkPlRGJ?V)77D'i(-^=W2Kwcemhfeqb3%EGm0nnb`K,mdW?tFHg4^gA?i7Vd_`gSZmSQ%o`E6-kmIHJI)V*Pm`9+IP.GJ/b-Ct^e_'wn:IS3Ok+M>`LS4fve0<a&<Sr<W&jJ&#r020c,2dNt5P,/WoX@UTNS-&8+e2nY^/3?+QUqb3#=3h??HG?C=D]3w(V.UC56*vL6>Y`$!^?0Xhcv#v/Vb@k%e/`Ol$E$[WA.^1No,%XkU$XMV:`O7E=?Ncin=/SNZb6i^!3GK)q^`@F=>b8?l)a9c,VXa^bT3#Fw]5'FwZR#c/4do7>-TrUS9]!ef2r!XtO_!12e;KIVtVGcGm2/1C(3[UpG)_1+Y/%'6[eChera!5F.wDdM:t-5knTQ<,O@<SOQ@U8'0P(K_LPVt;H!SnJWW?IwD[CTQPT28lmLM4&ip:+q]Z`7.8J;_rgSEX9tUL#i8ZAs'K<H_tM_StUOLLpZgdff>U,fEM;0+,l=e0rM=nu`i/7+rZOVm[X(8af=oj9=<?9,)BHjLL3A&A4,#$:RG$W%J+a5h6@I6,_uiwLGQP-;Am]bEB28.E,`5$2C*;gINKeT@.lwa`mP]=Yr&IC!=>?WYe=Virsu'p,EM352]pK8:,dqEnOJ*2(+PfpU<tb*;5;>N2`J%m6Fbi9'ju`6gV6rv`@(T`lHk:+Q5%D]EKvc3rGuUvtP*ZY(,k+;2nW%wEtYg.EmM_C4%V`WurW5(tTKW+-%VaH>iiCaOpUU4X@B4(D%m(mY5sd`T/;[Zw&kfcSkNstZ'0RNpmP_<h@Hn8e'aD>("
      else "Y%0Jn`T2a@,;m2J,6/jR_pdOK2.e:JXvho?awqXu7go1)js,QvaK#Jk'0Cd<9/3&/K@jl;W82Du_^^HR`r5P;57W5Kc;:G(8w,n%N6aQE6ajCE&>TX*'[hs?Vk>VWKvYtSQ`B5^4??P[W_^X$%/h8L+ZE)b$Q@GK/[0hZ?-&jK#EbQiIkk*Y=UoCORn#E*I+_&-`d.:4%rcvNacQY,0=40ceiIU.XR2)@&tkC+-336RJ4-I]$28L;h?pshrLme7)$FjC#0tq<?4u_KF/S!!,=P'SKs&1]%MkXbEC374AGwqfaNj)i.jJ(CV[Ij6on)2?S_h'kt(=e_g/sf%<5(V>f1.$&9tWJ+@wm&:eGY3oh=Go^?''(d'ZlGD1:eWifn0U[/_Q@Y3:?YpIl,:$6C:k!9%6&O0te<%cjP/Um5LiZ^9H='V-QkJc'-N9V_1dm_cC4&-Tr1-ktP&:rq;^4PD,(qqSQ%h+ht7M5knjJtFLc!3q6w$gl+h.ef<t2;pU[7jL3'b5->@AKk+hKI^j2&+]c2).rAba7M,2pl<bR#Q`;]u-N;ulULCurN_AiT92O6d76is:gI-'Nbk-ShLD#'3V_uATqSUP/fCW9ND.ZN+g:DCP%^9@];i#1>aP<nl74sC0KHw^UY-Qhm7=^0<aY#sNT*4KsN#s*mjCO:vl=?8hSj.fi,XAmQCd;um-V;pS&4h8KF`KBUrtTVD2fJ59!Z>Q;9m@VWheawTl&S+PtPF7#U-S_#lI0*N)&;Zw1bn/f-Q3<os%I`L#jQ<_%7:IgCbDEQjFMk_9ThkBY:5E5r$Ds7!FN0b%pZL;d[-:X,e&!O??1E!9TwS&4X4:=%6g4f81V6R-CH.Pfs<#QVS6=q-idW%,FfeH%7jQX5564g$aMC9jq(nG4aAaOh5&1//I@LW9(eJ^T^qI21A;-0,^c@k6C:%uR!riGakLAMEtp$D8'%5EK(=bC):(i/_d&8sM8Dm.egU1XD7[&40+!&](orBR:vDV5iC'Moe[s;4mYrP2eB6[Z!]*#!Hs+?5IYL6NIZbv>;Ifg?Cguk>U$1]aZ7P:An@kw>>gL*L%j]Y-*0;J;oCAw*Hs7+AKf*bqI'9Q(&H%iR%d7[rAB&+.NBLdv.'j2_[h47?>Y%63():W:>hr9AFucS5T5e0kCY`F]-.)Y!(@l1LhlU5IKh*L4FvV'&N'<RSPS(kui@Q#E%9BhXPOH`<.V?lT^o*:jWPM6^iM+h;po1(+K/o*L9sFI82[UcShUErMC*1hqepp7$#Us>d+q`Q1")))
   else (if block < 10 then
    (if block < 8 then
     ":ERqu`]3CB%=a1Wd8IOY&.Tm<]8k%sK]=:Rl=1RgG6NRinWviZPHNRU2mwS;G%R1_OY1ZS#&6.K'?CDp97![,k/lmVnU$IN:hX-YmU-l:6lrZWh;d[>66[e7HirN'bNW92:Kd3?9&g7sI%i./'HHZ3,%'nkmB%GUYGsLk$N7^u'4lRYu)HE4N'OAo?5%n$ar=VGU'3(d0R6NU>$4Op7l7MjA=+PkaC=Voehv.>Y4&5E&,DYD.;7O_h`p0gZV8T?3JMoK1vT5$nm(D=d))1<D+N.Kp_SHQG7um[E6RP:.M0R7$ZN*?#:_;?o`Deh=F+/J+_gB(oY;l*E8?N0.C+51F.qFQ_*n`/GSm+3XR-p]DGku'DO!462PUkE54%[5>hrEsEV@3(0jl@*TF%K&dj'?77GO%r,u2NC^Jh@E(`=`ck[aa5==(JTCgYlj-5J9I8U@WA#E_2g:H'E-;>Ys<q+*<N%cOU!68Um:'!>wl^dw'&rkZg!p=vPdZP:(ot#Gj&<r(#WMnewu-Q@*'eA7Bb#JD<:A$8*]/1O:=N0Ar>!2YaVEZ+s!U&hoZ!jdpQ3Rpvb!cN@3K:jOYMHg5kK;#<i:7]<boEv`!7E's(rCtR#Go#k*;*cf&rc6QU6Av4fH=`cVKqPu!a*oh.Y4KB/ic[l'h;H8-4'Ventqh59Z)Z[c$_qkW(H_ehk]BSG<1-X$lkt@),Fk@vAPXfYpf9Jkk33*UnY#=u-,vo=@A.+5KgTsPKiZ<*>/tG-=wSSfXqs8j(oW#1V,;]_G9FRF6Vembk47uKbOY,@q$s@UBRe6c`(VgKaa%O3R*^7uRTqEH=$[%=E1(-(ehuN[&PboUF]8AjCwS=ET84P?$C@(IKCBCUXYkTmLiE%BXYEHm.nh-Zk>MUX6X4&S@+Mr%[)W%u>edu-LNYg`79`%ihPnK47:6LY`T].2=n9gaG>$906E&ouM?$8p3W=tnlf@.[96GnaElChf;q#vG3V**XQVYud;G-5[;u4;VBSnrsJl''i7p@bDR7^^@qJRLLYdQQ':0>*wTpVm;gn1DC7M^RliH6hQ_M*RW]Nu;J=*F(Z?8JplM?4URY_MF0hQV9g0$7mhk.E/_Cqm3(d2/Dv;bc>W*DIHlq,QHc3C.o;'VcA-t(iphBf/Z4Eojj=+#2[O,lO[$-Cl(;c]p-XS-@8S.:&-BjDYL>pT1>B-hiUSrFBjcah*1iIlN^NBArS_f'jfD6GoAPtb_vitvQ+$f37tl.-L)]GYGP2,<4Uvg2<C02o_D.m03-1cHEd`"
     else (if block < 9 then
      "ADO2X8Q0r$Ms=vFJOqd[B[1awSYwf0)C0]wpM!T+ll;);`rAKshu/pis3?k;->I)qb,=>atg$KPhQV(u'YMqe&D;!7`)>oo8X!Ku51i[t,PGras?LdO<ib>+;p!7GiYLHkVL+^7:+5h$ZcN<%dr.+c,(R$;-R(l/Zbm'bB6rSq5lX*L'r&N?Y$-hY=ggp'ehX-a&?sT6F-<Q*qVYLFYTV(lX'E(uNbCKiAR+P:[Nqv+R)N54:EQiIL73pm$6?I)mZmr!LMQ!V5(%'4]W6(KeKel[46nHJk0T0?#P/vWi$(>X>%NAaL9!N8VJ&n[/^O<n,>?t`M?NNm5jVUJ@aV,2<LK5llu9TtQ#>&-+lW=TZ0*J'Dnr_@6v&>=D9^GQr>[7U>glQ7cPmA+oLjq]X'`>W[=Z?OPYAvb8-Db3(#QtN&D0Q4'rZuu+:p[61g9K]*ak^XDo(J)Uf!HW,uhQ+dZ$gf8f+GKiFbNN$f#?;bww1-.Fq%V-hg(rM?9rOQ/ocoKD'IcQ)V/`Wgf]N`kb:btJh8>H7hcc4i=jU&t$F<oI?XtfJ<AUZ4ej[@pGjm=jj@++^[$]M?K]P61[:#&T*6vM?Q5L6),KOo>uCcK#Jf[-^jj6*eD.$$Y#8<-ohLwn;3_7F&WTwPV@,bg0k=$4P&:%p<T+F6>twiQ`en*1t@-$.wWu)3n_-2EubBRXM#NZpmo1!Po?s&2jNF:Inj0;Qt#0l'p>hd-j/FA*d=kNPG0-?[JXa4$p8O0:$SPUV@E0+B1473^D*%>RQ2iF4@iDISio'(PZ_p)IX&sHXr4EA/9=]_);lB9W;`l;1cI_7^4F_*XGn!BVjpR+M?Kh/ADO6D9,hu3]BpnXhqot_i)9f_7F/B_3U28u#HErp79pRbPRPI!Q#KKZM0*AFTF+4N;$,/04A-K,U+R+>]i4pd'#Nr)$ojqCLUch_kr)L]O[!bjfj^-M)?+LbfVJ:,^',cb3D2M_5PN6*Ch+*4M?GM0]n-2S<lL9oE:E8$je0c+]ao$!QH>UW`0]Kb:Vs&i'.INIq*S^`PrE6]Tdgo+$-b4t<q(Ug$RY'FsH(#:]Onn1,VI/T!D$.UaAvqs[5PfuW'm(SQDePI7Kk'[AmpW2P/I&n1S`2]JJGIK;oY4ThupWk6&p05eRms0.8wJWbTuiu$Yd(l^`)E7K.'_L955Nc/:4!(8Pk@NY(tLOQ.BmALK1,b]b(Q,bBT[]Yc-6d!0eTTrnM=IP.)Rp$5SJ],d)SvK0A3;ZbI54EpZiTQoO:l(-[nF:T?&Z"
      else "ktsX5>p_cNrW+cP)v(#!OsnmOhu<HN#I,Bo'V3*HgLM>8LFVHUEmGqc993wh3qr:$GW&FW-t;.C@P6'E34G-m29cg%]n-2RtZ]`HTu=W.EQw(&dhnLNI`Vs29FF7&E?c1!@P7<X>'HINYP$ZWenD^UpZ%U$M)@q'I3=ukPW_mNVrtn)De<+pm)K/;]f[.:p?X@)JqPsBN!;k'-L##h-fGG29,)2Ps+*<06SJ3ergGC`_^c8X#(__*'luC6=)Msjfl8>MZr>/]=mV#l$rk!;BE<e-f#J]ii]CGBWJGAZWG8m8j51p7Sio+3_hI#0O4]*5[YM?0X1t]:%`4jw?8K%k7T`Vl'O83)i[cc)QqN7I4MNme)'IuQF2QeE]o-q<,s@VX3C.[_lB#a781%n^b(A8_GlL+SElK;[J)v(S-cvId2(ICTeEWN%8p/2Xb)oTTQC2/d(BtotKc=Ig%1,t>X[T6]&E?TbE-F.RJ;Y9]'];$Q,!P[#4kUm4+SL[&4.VDNb^PP2SO<fDKEdE-dBcQR5E.$ZmP=d,Ln5lX,O76YHe1R0lo'B9W5RW+l5^KG+=%B(#C`Lc4Sk[6E:,Bn?84.XMbg6Sl:@a7UNB(H'N72NDe;DOnC:O%fc402<_i<>]Nu(3AWps^AtaC+?IU(,QJHVB^&l<V6L7h2Dr=nmBGF[6ah&,)]:G+LQKU4vibV6Q!:F]@hP:J-6npd<p.E^t3wtGu!FS+U]A[>c4,%R!<:clR=E&<aF#]-G+'(<q1(*d4hQV+Y#;!4T@J0aX!s7611Nr]0ZR:]bNwsY/P:,^Lr`[!]Rt6KPT.%(:Y:&6]ewL%feuRQ`RunLeK.*++6mKr8Qn^[&^/KR>nkRi6!X4#b'*Jt_#U0JPKemYJi_H,kNww3^do2n`[wXZnhP+#H#3tSiT8(jSqRCgJY:.UJf+Ef*)8:]TPEtT5#54ZKMc&X]ess]'%2rhtD#Sm0+M&Dm#23oadq(q?!StFqC:6(7AGWX2]&A_Ehc?gPRsZn&(!vtq2riel*wO@dS29gl#d8'A4<?/eDX*NU^0bRvnw(1wYF4oa*YuJ8gGUlF[pUHq$22u0RoiU:b28/PTJ4=P(@%SZg>oZ.NNNNVUe3GU*V(';lW-<7,kHE78JX`%OXIqtt$YY5_LY_g!nY>-f&;U`lUkIC,m0%nQo.AbO.EqXf.2Z?s^^uUb8[$w#5T+pGiu1w3SN)j#d9pXtZd(4]+PD2X'l.Df,9vph,fa-cqV$dlCiiZf*RJCNt5bdePR>Ic;[BY%-kZO"))
    else (if block < 12 then
     (if block < 11 then
      "f&<%*K-v?>W$wDUb=5WV'^PpYhOeBp%Jj$>UH8$U])P>_Zd3r1,MG'7KI?-;oLCqrMLt&nQX%%>_H0IS#3HH0@K&R`bXQ0d#3u;2b5[^L9`Qf,MvSD_qP6uYQWB?%_P;6:`aQ((_N7dS$iiIu]0[i&raUIA]/dFFQ:6<iqY-&*^gbgo)rLgRo$sVP*3tu.(sdUqGNL_[TJ<BLh`:+dn5ipH,pTfw9,`==bkhFJoe,QhN_)JGZAF,0nO6Hd*T#@;LVU6/b7!e9gA#A(])@rJW[eg#k=Ab2[U@W0P`HqV,PITdb0,dgtv=jR$Ds_:!gC;<!lqkZpBGBmg@f+tgD*4#_[Hu6],@0FQ0DWw_9.Y<MDWk&%,-IB!T!/C!QJc2!K''&#5XpPRrB=](^(JG$EAq)#.B..!p?P4gG!v!]k+_J)uqI1b4iL5Kh,/Fs[5Xn&gO$piET@Z_[<$=iF>0N%feA+t5g%of#A-[]#hOQ]0HSeLU>Hh__#NLqaG&>g;[1Q__;8/qe;]`p0'cg%`=I47IkFVRRFZ8t%:X(P<w@8#ew>3TJQBQ+7ASsin<Eu;Z^c><<?L7QRA/Jt+#rA%'Hw%X0R=1lQQlucK_@lku4O;N@FLUcT7*7X=b'jg>oH]fkeU`(;gV=#U9<k$/0knnn-62^3W(&reG;qe40upohalc-k%(Zf$=a^[mtBh$G,gX7G>ZE#TDr`k)WX4q_7?*s]2lNkXRYP(?2U/#m=0(#TiJV]$[>%YV>.wh+'KUgeaNtTIJ7W*VwpCnu.K'YNZ;VhIKX6+Q=ej.M@ewg2nfUekk#A#,WFc;Q>78`rUrCo)Xg5MC7'*$DpU*27c1*tZ*7c(!-O@A?pf.5l6TT66>XP!t2AcYRiK$LbRla,0j[w>iW-HO[mLa,kt;)#MK_fTo&7-mr5Xs^>u9V^,<!+]0O8?P9Bu/c5);+g-p.johK13XC`>'iigm+N%32uk1cWsZ2oJcXU1CJt:tAL)rqp@s!#uarvv8k!W#;=!Tm*a!QHET!KL>m@A_9rh,w<oTIGRB[q]`S_*fmg`-v.DL5t4p]hmLaN).8/MSpQ&R+I$E_W3-)_V?'iLZ#Rob<ZA&].p=aTo((j_F/ZqcqV;qm%HwifLL4KrQ9leogk>Og=QX!g?N(,&ZWRRN&?:OY(H0TRkf(BN%2dSTIIi1]he:8N%'H&]hlB?q*wm@a5VjBnM'3:S^V)peQI$/nku_1MSpQ>QHB@SeHkwZZO:*vZN>*NQ)l36ncJ$jnim8ff.ZBW[1W^.d0M#T"
      else "[m`t[MC6eRQo$JdmAF*l!md<u!p>4L6Lsi:B-QX]BB&gt#N!2ES0uveiMKJ=l._snmN+Ia]+L!)gsY>tiW4fZeaeP#gC=VKLU?S8_TYq8b7n2#a!^T%!TkuuLbV!,oL3pXs@$J'^#4XJ`6<wKUapjj[J(tJNpC)EeAf')alih$sqq0LePLDA^ea=babSB7oAYMQ[blO$sw.[)tvbR4gIHD.ohs#vKX`'=`rL]7q[PkM_UN]h_[Rv=!Wl4w$23[Cf-*?:b3V@PPPW$JQjvomPLA/>o'I=SgH:CWo[JW$i!*ZXbS<P4g>#Udg<**]&d1sSZbg-u_UMWGL_;Nd^G/6-!Tm^TM_QbNbMo8FY,MWfX[J7NS$<XlV`Q^cb=3(ln#KT2jwsk!ZRF>Xm&j@ENkK?<VQL+8tMc8Da5Oh[n)gFi[+r6*ha5=s!WkAm$*pSrLF:nq[k_cPK.XI]o$sK3g]muatZXm<_+#;vZ^;F5+qtUA$-oE%q`fT=[qn`*&E:L4!opDJ#QkK5B`KV1f%GE0pFw'6f.ie7Zd(EPpGk,LZlV7PgC0*[0)G:t!QIod!PSV?+SsY)A0QaYp01[DpW]Gvc/<_;lPMG8_ZG)fp>:nwQM:V(bPh@cpghnO%c@:4ie)e#(D`YX$0&lo#9paTCZ:jo#JwXZ@dH]fDW7TWMb.-X]0voE^e^33Q!]]2M_tJ4Z^<QAgeuYnf&reN]k,^*M`20aWl8BFr!l39kSpA5jBOwCM`2nD&?=,.!KI!3!k4RgCC911!me;66c`l[gG'2s_[[17g?=e8W7D%7aj^KKa%1dXb=4L[,H?h`4nLD@5,tG&#-+mk6i[-BZk;tOiu`eZgCXfOgFlYJQhCP&q_FolgB/36S#IP[ZQ^Q%`<PY6L-E]_,I[VOda+Z8dg*G2ZjJ9(gCTk[m.mL$WQ,/CM>.4jU#mKp`wqDUN=0G$Oq2'RngalDl55GBM:)S/gglY4jwsRB,T<:(#TCcvC^am4CX0ea`_U]Ps[@-]r'Wip'a+ZI#j`qQb<)8qsni<'[a8NfQc?]0ZaXJkt7M[>_ZmgTqTBT1t7v+=o)AnQqU'BDLT^Pjt8D+:t2D[m!Pu62Ab6P.#k/+p#j_E<$K?t.V'k3rO!80J*ObEbhOK.or_i*ss[P.S)w2jo]0?IH&d/f%g@GN'!T%g8$PKb(o.Z6Jp[b2IaYfquLWpow]j6l@'&sCFf0PrX80ToTLH`tC)sgL=g@qZ>Khuwr`_b%V`CDq:Qj-#!f(ljYlLTi+mp30$''@u3o,:1?")
     else (if block < 13 then
      "t6IF8h_EL(t(8KP_`S!@e_05WQF$luXZWj<)A]Y^#k.I4`tIpDdokW!#4BF=!tSwP!o&mbg=Qclk5:OsRls.H-bq^dcO2Plmd-:is!&<QcKfKniwUOua$#EZP!_uS.CSoJ_HIOs&[E#bp-iuwmUmwL#9NBB#9Lu5#O8<MgD,=uK=&-Bp@_W-ircesqTMsh!PSf'$-KRdPUFE@'`[K@lTvdRYQC@LlJbrcYThP1YNda,p,7dAeINr`df7rFb8e!/hH=9@o1;h$nl!*2cOQGAT@3lTdd?58n)T;-jTC@kV`b^3PQ1hAf?B#^SL;(u$a:g=!T#b[#57p9>MAC)h_FDWti=k$^_5h/^?:?9ME/&c)t[80#NF6$YCX'w)rn+P]M)&JUFd??!o&*DK7r1h$lc>SiDuB#[kq0op@a=_g?)&f_^`Y2b1Rvu]':Hu_Ybp(TB+%X].pklPHc?=Pi$'[dDUw<Uq(%$oiAT5UFQ2V']`lA_``SZg@,=.]#hc2L.00n`lnIJs^QA=Kf8iGtX2CY'vJY2!nVeChL62]&d.Tt!p<w>lHjSnk2D2('WRjW!KJ.2-d5]w#5650o+n_m<9i![LaX2`o(JJiNAK5A+8XDRg?TR7Zi>3pWQl]3L<^v(SNb9t*!n&hL9Lq^auotEb%+Y:+lElkgF/l8[`j=NcJOP#_(H,QdcolO!M2VW$/W;v$5.f:&C(b8Kg@)tmR8_L):#BVO''df%N>:2YJA!0YQ5F-kZ`&D+Muu'#TDAao*V((FTV),Mf_IlMt#eJ_N^0rO+7(,o/sD;fO@.'*NJNndi]RIdTq9v)n8jm]#_27[.bkgq.E9D$FYw`t5u$sYUY/lp?)uEgE2TQlr1:,#9sFfX;[$M].PGi_Ye(tQf86rQg-0r&*g`N#ND0KTeSr?OOF68jU39jb/BXah;kC/rViV1K/iZYs$qYELW9G[V5o2'q)4(9`<iIJl3WAXjQiY`g$=KPQTb.UpIRB=W%H6`pIR@NrtFr#R4[@+)^IBkicL,_#db[Uno_='V_gXblChLoTv$kCTaiAJ_T-lj)WIuYrvOom]%*1cWm+v?Y0I-pf/UU8n&C6*i*A?t)q49^@K+u=rnOt.cH;ZhlrC-:%IT]c#TDMUU_Xnjf#qiGLW0SXebA40T_%_os!TOl2w.cpQfVuNd.sI.V==Tc^wMWif0N&P!KquR#Ptr`#-Ql_@Hw:,#/8eI58K0f#ja#v#J-<D@B,@mAJV?O$+gHb#KDm&A)<q@#O9=p#MRfp#O8;L$LZ7scNcv["
      else "mgpd!l:>p;N@<;q^.'-([3uUfVId;._*i;AX&Z6<O/At6pF_!;rmft7^AM'mb:-ZTb:GwA]/?CvfvFsfX;CLdb6OH(aAaVH&?<B,ZhS[hUCneIq;3=PPN*;3c;f#5s[?:G)vBG#g;XZa_ZHI=fO'3d+<iKiMu_Vb_#!H(__m&Sg?8f'lOSstp0^Vh'^Rl2YQtlVZg)lsZEXPdE7WW:X7w[c3$'tfkXq,A)_>%w$20T/$._t/6EZ1=!SPhcN'P%a-/(QQe6FRHiqnT@it;-WU-8.O(!29e#-./^X5:qNX3;1/lsu2,d`RrJO/)WDYQ^]9ZbLv*MFH$6gE<#eDthZcDXPYAg:p@o$f!W*rr;lo^KOJ)k7OHB/aK)#NA1!Y$mYt!nq#T1Z7,MCX,dvnZRGVe[Z8#s%d6b@#MMNht=k3k%F0ijnr9<;'*>d%!p>l:$/4Q3hYaP!kw-gEj$vN8]*`t*_W29jgE7$h]0W6n)X<JRb86D[V:Pe__T%OPRPVaSX5FH?;UY8+_^G]Pb#_UF,Gnmcg/:rI+kT@?mh>-0,jZk7cN9KJaAv;1`dFG?cU:dh%_sQ#b9W<jD=4J'#1EE7qNY?s(&B?/`)-jm&[o1N!i'W;!l)h#_`.A2NU$^oVPtcGSvMuf&ZV']j#jk'j7%riP9U;UU+>%9LF`0lLc$_nLF`$2o_wsooNDQI)r'n<t&@)[X=;7/,jVK<:!JMvmX$gUm_.+4K4NX[%(;pv`f$>qhaQtpcOYdY8b<8I#3tIFV'k@*Qo,9g*<OMTcK.LPLa-t._WmsGht#sdbQNdlrau*-N%;R_*NFpcYTu(QLv&Ce4kpZ`X6:EMh=ZT$U=gY9O?gp!*:C$D#NDXNX-q(?+mZ]ns&1qYa!k9IG0YepZa=-R;#_#I`gV,ZdXbw>*U9<.#imv%#kw>a$I5A8_M_-l*YO2[t0`>NhZ+>OYLOddPu8!+,qHuR!!!n;3[Rs]HnYF:a$XRv'.5en@ke<j_bJ7u&1BFjBIKE)geR1]5r-=vPUXF&q*r7@9f(?A^INl867[RA`(5[E7P'3Ka[rEP6oNtH]i3V52(ja'XY/^o,rjI]O!]:,r`0T]DD7fDgJ*ep758qEXYJ^o&2H@.Hos/lo1v@OAM^s>j%v'.8MlNNUcq4UtYV`q?p<q+bYjHK.5l6kL*dnP"))))

def packet : Packet := ⟨page, 9831, 14083, 0x2826201c8e218f8d231e8b24221d8a898c88271a1b86851f8425298387828117, 0xc028a0501890706870b8886030409840a0883828581, 0x7050189060a0287888609080384040083828581, 0x7020605898809088786010a0304848300828581⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P16

namespace W402.LongestPath.Stream.P17

private def page (block : Nat) : String :=
  (if block < 8 then
   (if block < 4 then
    (if block < 2 then
     (if block < 1 then
      "a)^W8[3[J2MIR0@3Wh$r]em')Ah;Dd`=5u$Cj-!DX[9`@H$n:)]s,0_1v)Li/0mvU]-w;nlP(3t(k;qcDgQG6Q.KS_UJgp%$P17V/;D%T/<vt%bOeVg:-]Y#g[$j?2.;_&nX6(HDt_Xm?&RtcjPT8lB8Ou_s1Z4fI<W.8S85TSSgG=O@Z+vM]&n(3gJHr1_/84&?J')@06<Lt9lB9oo6`[vHt1)KbEg>^?9&.<Vq]_rCG@cca?90maOmUa<P<-H07c&g-f@b_nh2qSgotvQ?Mq>iFHX[v(4]UV2#voDBpGMpu&dbV]b*H*tPi??@6Yttsr62RteJHXO2T7V1g.?b-lpH(-neE0@vW`w?%8:Wu$h(:GqV;vtf;&-GRUEn=4u,_M(12U^O9UU@sYD6:0(K![(iI/jwj'4g#pOuinh]RH;.WH[oO/p$&j^sBeS56?2U?TcDWKr!/L(wYg7@LB[`8)Q3Vrs`e&b5=Of8RPFj94.$FZReL&*rhFgU]W@2P,2ISl(POWmWmL1GGg3RLK$]i0DGjNMX0Q4'a!ND9IX`n2S5HJ1kSph4JC7%Xa'BY>gn]&.9gt<tBe(cP,Ekl3VXJYGotBmL4?%scARm9kY-@l[Hl?qGjQ0P?5@t,=b:cn/HTi]#3prB1R9)Opv4o8vWVE!8.Y%GGdYg:2GHu-teh;F>uXdk,.)*SsZ=:;6V&<GAt(RPuC<Ksn<4u1r>Ip*B-Fk#ZngTd=$mDU=:eqZG=&uUQoY.3fJ#9<<G6o>qta-$aMRXct=T6%d4,p0Gj'J%ca$gVnI7vr;K=NSAVHV*e>14@dki(LF7dP9O#./FUAVjr90Y77;'NJmt4hkoqWtA=&eQ^/-JOltLt0vV<%fw6B!d6Jl#[BX2n(k<$jKilToGsW0p5gOhlKTu[j6?G;v>i6H05BMpP(;(^o1,F9krJRq#94(DG9$AQV,qJQ,;`%Im$c=*d1;<'MDK$RXMKHC:3*2&)I%jY:I<W.8S85TSSgG=O@Z+vM]&n(3gJHr1_/84&?J')@06<Lt9lB9oo6`[vHt1)KbEg>^?9&.<Vq]_rCG@cca?90maOmUa<P<-H07c&g-f@b_nh2qSgotvQ?Mq>iFHX[v(4]UV2#voDBpGMpKvH,/=nK8t%O0+6>,^WA=6FM?Y779vV>70;7*[AXX&S[7IJH/N]Gf0)bN%3L[hW[ZX&jRo?%b+ClaIQ_lo*CQ+$INj*dv.JW,Xp6>DulV%sUg_^$l>=CmAac3E]%B_H`Nd*LahL5.F`sOq_NQgsEW7"
      else "!7k_VP.eqh#nSl*Yc&^L7f,GC/sih,H:PewfmH<Kpwls5G70Q$Z+2F]qbklc#?E)34q87pQ8iv3?%.@T)os:_lrj8@R.Zcf$/fM8;7aalFaA9_`nJMBIJIp=Q@N*kXM9=vA-q?f`*;FJ5.Rh5>sd(q$#DQ)U$(%Aa1B'05T'0o`K;oh&mj#fHq0`:1@dN>]1R^<Z@MQ4?IY1</vYViq&;g_2.;[,f*Uhepk0$@VYI#OZM=:w#MUTbXq&KXprK$40!tal3(_YojS0d(9[cc'nnw7G'c=4>aEfjHFoIEgo?B;i9,P'BPnVJud!`8b_YtI7eA(E64d,n5ZogLGPjb<@n/*J8n,A^OAiR4-sV`=;$bXt]LZ(RbPjm6VdXMoogZ,sDk*2nQQXQgvdXMooh8HSbCNro0aLVZ#$gsth-!G*8'$YnTP'+8J(EtvQ2=T5&'t'+7[ocN.%>5:k'[0kMa6rrXA9?2LX*b?B;nXqSpib$FGTgE7L9f'ANS6D86<:<'CO87*B':_`5-])8=mQQI)5:,p=hTN)Tj'uHB9n?/HL7oBOYctaR2'Clnp10@CP1,A9(JD96&K/%h@=-&E,sZc/*r3TR>VoK/9p<nW2vf#-JpV`)@oo2mrtLTfv!aK0<`KM@wij;%fb)GY;0TItdhHX&JkX2Qs<?rA>^iooT;7pCNF1s&2MrXp*gke:i_.4aaC(/B'#IJ*dmP3;Hj=/R@PV[X@(,4qtTQ'*'_a8U0R7Pd@BRvM3TTL)oR[>2^X31UqXXXe(7>Z*$/j'dn$,3Dq2rm9uI<hFaA>6iotAgf%kAf*5Ahenq#VFSD#lam+n+M_KhTcEWe@1&NL>8ZCmuO;QO/:<QhWe:-btKM2t_v<M7h5><,mC!oEF'ZWT+lg3f>F*tqhtCp0Nl5I:oAowGel.78Kq$^D,r#h)b$iW`fia.6I]s7IG3r=kCR?&/p.H`0hLqAEL_MMLNkk8nP?OYdPM_uO0CguRVPS!^F9TBvl0rLqU;<>jCK!,7dbmF4Tc/KGAYM]RbbIjArLAJr']oa3al$5WbUF*tZE6#?jQrX%HoK!&T20*M(g@2[BeR[anq;E1MfMdDF8r+rY[?%sUaShG[U'>93]',[e#m3(/(-OoD$M1aJh8%Vsb%ktjeaCISq>u=i)&L.7,N38.n.b727jD6KD,uuw*I?d])5aMliX0@Y3-@C47pbfw-ebb#`gOSeh(C2[r7'^9cif_MY8P/M$<CX0_m[O>&M1r;4P'5*p047>+PDj#(0u;AYpr9eAR(!Vj")
     else (if block < 3 then
      "YXG.Y!SN'i0lT)01fHmOsA#-+`K;$l$@'R1H:lF3M+Vul?Mq9Wg>,j-).q*]1gsO2POwk_Zrpj:)X3Ut.%TwUsDV_2AVEvghV9,sMTI99V[`%LqN88WHEYN_nmTo&;2S:*W)-Y(Q0CV('atrs?'7k1DK.qs!P9'MO(0$2IC7`Nq:e0q;jE,h/)m52q4%]Z?%sVUFDdkB(Z1+?3.@I>H:I&Sa=k0'ch.3$W,Xp6>E2#mkimqIcm%.g%+?e]B/)<mYmKtC2HV_8=.UrUG(14w,fUKfTP4uB=<E8w^'W[e(-?v3ZqGaDj_+CtfkfLv5I:ewA`lN/tWEF=bJG$f`Sv4O.fqVC5nWumLOXJMs6hgH5a#6G;<uA*d9MwKTTs_ZScUivKD#a@b6a>clTEsgjlWakZ_5Z7oT;7pCNF1c&#auM`tM_3pk0^cfpnGEpGU$%10'(gId,u+_P)DS(u$>KNcT:tqt)>dNl,u[bYg4K+jA]7bT:O0Udt6.b#hF8(@^jF1;Kv5$6Jl/i[.1isN`Dr'Y.D2%rh^h*/&(aHi!4H#@-r+'Yjf`*tq/Th!iW-#g2KL`#f;&]wEJTL30P=2s_sDjn-$pQbUtj/ew)UXFO]AOG+qaSc$XRYnjS*[#MQa2pPswJoRu9:/uZ3D^b@4>.Q`BOKe1tAMO7[_RP$'LQe!=jEZ<UnVm>P*mM./'iODe6JhRLLkZCILR%^3BQl2HjEfWubF(YU:JqkX37F2['X3,9PkQrD/B&=u4L?O/,)MLh.qQ6`Gi7,AGccsH2!PO9b7K7s*;a#&Q8jZ#?1mfY]1<s:n0!ZF#<LVmq$-VMN[Qw)Yo9iVXXkV2.GAGl#w*([H62;kWve=b'7!/u.@8MKnM?uQ/pGlSh5cPA,>JVj+73w.^A$SeVb&5,ZquJLOGu;scm%.bSqLTf4;`IPCYj5A^0.+G2G!ew;E-),][SP8]B*KkmU5c1HmVXg'_bA:;nhW0l6^H+e^Y$8@P6Tgp+2Q)R8Aj=ndq.aYb$;thwO,Kq-lptpdoA&k]ZRQfR]Nh,'aIUkL,KaYa;GCPQ1He)`>MVb+L$_Q`X4F6-=d>,D0jvQN-iVLStqV-RqOV]Dj+:NLCU:qhl&VK=[3d,M/$F`)Mv:/cW6+PI2pvkpdi?+Dtl=j?L]:/^p`R*%reE2+(RU7eO?o&jPd_]Bsk9HhHFUV@O)49&jj4=?Pt+@aPpS_=M80UH>8R[a=:AO6Aa`a41KpcIc$RYV3+=rK&*?lB5)1]E0`;HpfBo8><5NgO@MF2e[nK"
      else "<Yt;AgZIFh_PP>P@GJ9OY+CZYGhT(KMuKSriYXt-KkaN?N,a&-Y9'%@CU?^M'?gG/c(,ikXjpcue#Shnm`aKIlE3_IAopcP]`ENCpMmc-6cTVUBm,veHcGB'X)V>LNvkQ@B^>8-,kEm_8?hCEnac3'$lZh%YTB)2Ba+*MUth*i4gXPiR;-mtcT2P*8r?G3ml*Q%l!nj3Pka'F)+@Wg?+[RnLUHC>_1kKCl,T]mcUj=(ESHnWLUX%vcY,PMTR]H7@::0lDX&W_-r@cO_cDr1M1[i%HD_Ie4#md9+R>4%-E=&+Ah@.]:jApM6.c+2d:dcec'w!8pmXGOO<'LgJt^KV/g(1PE;^$TQ.Rj6>aUKXV3WB(_%]<F..5V-@h>1o5rr/@5>I`(!h7d*S6+Iwgsvl*.oMWp$t6)?Q=HalaNR+5/&cBs8-Z2[:ogA[*i0c?80Ed)E]JkpPv+j:6-3iOp>lm;'j<;oo4b1apqE4]Gg0es8-VaY*/fS?[Ckg=E`UwK;(A>/?5B9+-s.ATcnV4T<M=>fp>lmKkuKe0YW>S1:!dHdV3Vn(/dCAhKMfTKND7pl.eI?Pu3(X0>v%#@25er<HZrG6g7.U4YW>S1:78#cUaNBE%]kd*psI%lk3ovO:Ar@B<*i(r(D%uKHZrG6pW'ZeNG,A5(D$b_Tp0HMN92Vb7RtSGV5$O&N<`m^:To7'Ve(/CUf]Wj;($C6+1#b8Q]mi28q3tZ(YL5XV3VeDo;b6C8juVbpPW?Lq;FQv36CUD]><C1ScIY'#jM&lr#]=cYZ;76IdF6$IM*A'pT_QJj.[JQhC$:i%?fl[gdbiY@c#bZm+OD+loaD2Wg-j*=>9%i9,kwVYWn^H?I*os4JZ?fguN6>U:oI`rQY=bj.[JQhC$:5@MmNKW.ET8ME[?%.Y610.GDw8*!7K4[ck.S]AqJU.9S+#7_?(8$G3J8C:<.mQiaT9WhP=c0Vi(liE>'@Sd*gpPS*Z,%jbu><,U6Ra%6^/;fVN)XpT*A;`ZZq'U@G*QjO@g?3,w2-bs!O(u<h,_$f0qMBq1SDSTT2@8Tw=nBGC15_`5$Q)7U%!ml(>?e^[od2?@Ua%Hh->LQh0QdW@!nu=b$bls@UW,_&I]FQX9]I9RAYc,*cninUrYc,+9]PF9>T8T#_'T_fo,PkFKrcW2e<0,SYKZ#ib4WkBAfplesr1Uk,ec%U@L3D_2ImSilgZ]pe=s7o-?.vAX,l/u6JmpG83<p1]?HB79hq(/<t7!qMqYbZ!%tU5O4=?l>9uV$Domjec"))
    else (if block < 6 then
     (if block < 5 then
      "!]T&NZ_7:2e@1]v[f+Y9(QoO1eOogjPYfb7dm!@lUaQB,YYUHu_nHQDG/B)c=m6)&6S>EbCD#0ZPnpcl?ikQQ;M$.b+9@NM?4GUbPb,v+TG40<YjDf^G5SowiZ-e/m3,ZNDSKNbiBK(o?rw2ln6BUs@c/RTrbASjrb?uEXDkIjppEP$%l^2+j0@LEScU8o6^cpD*Z9H>eR!]uKV)WWSDB_4e@T:M2a2iateQ-3=/,-Ag);n9s=+KZE)HorU16HU?<Pr1[3)^pWeL85r8^]-q5:^djgst6YgidbN%&V3eQ<_RcQceMq[63tCp0'P1?SDM:&.SDXGd]?6.7YMd<PVL==#W+FbW'S_86u0JE+B'2>2Uo0Oo'2jQ%v%TCGnDYLbdS?9;r<XUSKjiQdnqh#(i#RJ>1/IRkZPRf1[n?FM-m_nL$BY9,9bqc:*8sZK[;@>t=9Ml,D=<#3$bF1Z$$7E_Des#A*qnSoO$M$2#,q/MfA>3fhr143A1`VTNs0A^Z8q;3urbpZrYu)1(YR^vElbP$/i6a0[Pecbd$M1R>bHfr+n_Yh2=jQ%NFk5km%dI6RKH/5RMg$RY1=qaemhrA1o<Bvo[gZWAX`1]a@,U5glr6'F2,EXWGgA_#GAunYI?6]RFc-k.,pGc3f6hcfutik-U$88ww]AqJU6aK8qg-9Dc^d6E:c>k>OYZ:s]dg<q@Hqh8'7A+PZYa;GDRpq-pm1&-&pd@^_DK5ig+FLk:P3o?>JJO?.WI1);!*P3g=sDe.h&.;FtjplpI&#5Zd2>+=lpk'_4ULg/6/R2'^emP;Y'e,oWet:;K6dh&&*Dc.V0a(+1=I'p,DHQRs<dscmrD!NbFa#X2D&+taD$7+0;,a(`3OH#lt;H*1FnYegb7DmIX-=JCCu?.7`bdW_)o6$G`YOO:F8PCNT.q]]-u-#*AHgvnWk*j5vJQ+tqdZp5aEW9alM<KY.l0X.RM4w;[o_#Pd2FGQ/(*7k2u+u>HAqAYa%Tag3n&Z@nS>WL#Y:/5a`R7Bc&kj.a=f93Oj[b5NEba6gQ8;s:7/@JBuMHJm`e/@Xs,G*7Z#(`RAiUWM_'A;43jppj>;UQ@wJ@:mXJu$[90u&F>PFgC)rC*a>7@2DVu&[II`e/cXwqo#/Gkk0E8[>:O]t'c]CgY&Zo,SfrikZw]=EpU.UOSfbHre?X097#&-OfSWSSor:&u2WDu,LF0rq:0&K:2^JHEne!Z/#.NUWrAmfRSgU1=t76^^.^OKY#jRI4$<hHTGS/#BjaSa+q:t5r.n>SO"
      else "MigPmWQ8-L$_Z[4qso<U_aUg%h!GiKS^1wCgc7(!!Vvw/'S.s.NH&dYAJc$P$1O,b(mjKGYOrv<OS2a=`kw8*$m8qW<J4vIWT+'WDd?+bNob0jSN13'#nwvubI3OrGFc5?SDO[qP%gD4pg)HiV'kO)CV(Uh)!o_@f;fEv8eOA_77$I$!;^gV8eeuTInL/_p5o``7T&Dc`&YajMZs^_INAc4'!'oL0^W`E(*6i#C#]uMIp9,/L(?cRC[alk8,]i?qH_I2mui,I9leR=ITYJU:&j*7?;/LKcPwM0N#q(,&HmKwZqLk,X*[1o-I[aW85MrPQmLY8G;:8j+rp^CRt<&]`TA*Ie!O=4pUY=l<g,Cj6'Sdt/9P.Bg?3B?NjY;7R`j];cDUeJ^&a&aZn#G7!X*w[e]I8@L;fj3)YR=i6)f3N(KI-l<5j$JNZ`2.lvE-gdNO)oU9;rXgJHr1^&`<!F'KLS[Be)JAg^mH2-%PjRmuS0/j9Rq;r$R?AFcl,Q.TY`UJj0f$P1;AA@,s7[>/^9ldp2_ds)vasZ^lsqrI?]Y^g;_gw6Eq4igreOl:vqCuoNEi&E4aY-5=q/A[A+XAr1!U1#w.Y[;n8qA`dHqskd2[])Vp=P$2N3pjF?EpMk24*L=ge9,<'$B59NkC4ZBJnNfN.^k%L2R)e'FNfcSMChtd?:aPh>#h&b*Q!F2!qA<1>)c3+!0Z0cZn%Yh6L,&hlq#8KkW`_nMVI1u42TX5q2kot-,o:,,$M5PM(1^Y],s8^BmM/2-gXt59hdDd=w[?LA]0>d&?#!X$7KoCrl?f'#4Gw(0Oa#?qR'*YU=Tqs>nTk8^!u+HIec'j`f@RDhTAb'OR0r1`*^lh@@/7&q=c`iQHP<.Q5L#+q92h6G?X2RFn[FVBl[WB3f>m&(&F9>;72fG11<rsS,0E/S('The93C_+w,.e.(,PvnXPsoD#<gthq67?Z<ljAWfp&*Nr-iID#d8`^'A_R52;`K]A'])59tahM1m_&Tocb#oJ15nEZOdBM4X7];%8m)NU(ToLN;wB]t:-&3E:MlbObmcrq[>=]fEk>Ml&RU+Wb+;U@N&T;JOO)5k0)GR]Wp+P8R,Z<^HaNd:'SH@rcw<3f>m99TVq?a1e#DgGkXwF7#7Wl$t9aeZj5hlwrV#ou4e<5G-s7HGr:[TCp,$g@>X:sX[d^[f6/Ar[6Kqc*V+gs#WopN>:Xhc/?JO,.$.,FWT<8h5YRtD1V9+mw-jgXVK!6MQdteJrmSh.Ui64twL.%>2u,v@lq5^DC2Y%")
     else (if block < 7 then
      "F<9dP$FMD*!C1AQFEunSP3rew1->Z/d9!rlGv^W'dMR5_;:$&3'8ZOH,c,o]$@pBZN)a'=OJc2`d.4C9!qa=p/;@Y6al94,lpSJJDiF_[03TPBGgvjdU!wUt[%F=#cc)ZCI'ZI>P)dcZ>T_Qd]@4&5I0eY<hILEp$mdB_J,Ub^#U8Z>T,>S]dQ06CYc-WQjJI,0Z]>NY_p8BLZ=C,'e2vuZOJvP510r$rqlIUY4J<!ZI+t;[rHe9?c*rAR/!PaC1Y.2ZmN%9kbj_a6aTSm<p%L5P'E`fKJw>&1cGJkaJ<EpNkmfKhMj:c5f,_?KJQshF^*GRVHIi%HUH[=VZ3?5nsw!&&/$!A7ZeH3JpS7'1.]R61A=RI@nW<Jr9V:pHRN&qd?jFJ9PU[uFlf[VZj7?PBOK;:7e0cP!tLLPv*LC3i6;cLo`XVRPp,,l%Iq<rSq!dlZMZ2dhjB/)pqlS@sQ+%s$M6D)RZaY>r[r!q:f$>dl'Ro^-009EqZl52h_VjrEMSq;Q<F/$rI%vJDCdq9BH]0@]piD#]6Nl=`@Flb:,X%%T30(7-r$@uWDfmchi:E`N-Vr_j001Hi1uwl+o3$C.rL`ohEl^lp]?DERqDH%>Yo:tcrB*FQHOJ;aE9(r!D[<9+E1Wq%gAX_+b:q,&h%6RqMCn0Mor#?!pEP5IUToC>5Pf4NJLC<c0pwg-673)#T+Y-;V5`BX8ZvHSY4G(<9+PHcYl(:=9-4$Emtu(@%Qk=tW+DbA6'#M`)aIN(!VFn%q++JdYC=tEfF=Vi[*K9%oO0eo119'wEk_s=q>+%@qC.Ce5P'fDW#sw)lrShC3n,VYlujDeI6VTVP23fuqC&sa?K!$b_aU:$Rtri/R`-d9HIFoi=S3a0jM(V$m;<oil+q.6nGEu0l7.+nJ-?ogXb^kg>MmIq*_*t?Y``wD)]lt^atj<2HJ.PE!WUM!+t5v*;IXlP#T`O0&i'Tw>D4n/)J#qc+NoVa%0ZG/OJ<&5,%.YpdXPjnOs]Jeq9bPC%I6AJNB+u*IKU`rI<;QOm,]GVpNHbc&e->S'A)AXZ,0W8Ir*7j@?qCUs)G&_t>oq+0!(En@)wW_)Btq(Bd2A<q9j;>j*GdH[)%Yjc#mZpf!EsnaAYSeoK/1u+t/9l,&PB#q)[f_ApYpiIg=Mwl_M'739&s]&p.hcWnwRH]QlG1')R[Qg5_I4Gv'U,6L;a2XMg-&PC=EdhYh^)h^Uc>+&gwjl79Y9P(<-a+0bwlU7rTS4e/S^DuXH>%^l2:)M%FK%1)eS*2Qk_"
      else "j[(w>>#e<lD;S_FZ]@Xw5o/o(5/il@J-a%,)'<,B#o7iG[j4utjblr#(gqf;)SpmGO=-=he8G4na9WIpbHa_$J@/VdrKuJvB+dcsc.k+dLTb.Zt8#B_t0WR79L]!:t#Fdpf]GVN!pbd'K4=-.Sko)oMw)YLql%weVL&Z9bL4SW!fRj7c4Y&_kkn@N[Uv+ji35nY=o$,It09k4R/euveoQF#.,98tD2Lbsn>i,`6LDLbaAWL+$)!%(cALHBSl#VpJSbrw,qM;,jdu$/U*1_Y6mEt(N=/-kOt);3NE6cmB5v-;6:?+LRQqUf/@Q&3O.#V0t:%<ccK.2ASqrPe8X3LI/lL;+0<5Ie;rkqjAgF)0!DI:P44mX:p7&S+I24gj!HrKi0>Hw_0oE@%HdfX:!sku6YIQmP(Tp=2mDVgSY/)A1ehK;Q$#[SAefo0KOOB<ucZ6P&9edUl>%@sKWlh!,e$IaY=BAKK=BAKBqugj*q,d&:;*sn?;a#6)!.(RY`*omgn.KTUP/(3ITmokjUYp!rPT64ojc:G$mMjb>h>qB:gsi-6(j,T+QXdr%_W=.*As>TYhhN)UVemX7=&i9nI3Al7NZ7H3f8EJ<sHFMk[igt4)c57%CoH(a9k-wV<Bw7X&$SN^YAna5rW<s79k!j65-pg?6)5c:_7HXTi3cqNbaW'9iDQ_+'w^U@dsDa1%]`h-;Tgr-3@bPGrnCtvP)njrt=:WQ<'DUVU1l_3q#7SrAmX3p8_Sqi19FqYa-4C.bp'(9V=4S*b*I'_a'Es5pPT#&CnC^u;$O6_Quj;o!nk'=6m&L37r>`+9.QsX8Uk'3+=N8D!5PYW53IPB?aQf6lD5AUhN^)et?b-0UrFkenSJB&&-t!''#5r]a6:Km,_(*Kl<T],KWd3Nm+JW77p)L&k/^_QRn/'s&+d$8bU]q$*2iNc62tMZ48RYR@IREZg1+twq*jI*6W0gnd'E(^=-I3CDqWqLF4eePW,=bUJ*,@kPX]5]5Ep8fLGY/MS1X7oRnE2Jd3(0&R?M3^Z`EQLBW&mshlhNDR81Un1LB+QR<Z]H7hpW.Hf?SwPYs8vE$(AOoIdK&l@T^Kq*n4Qa71[Q9<1O$lr..,h>qG#A0l0=dY3NNe0lS$MXo3So(T$3LAjj0L]7FZt*ok-:uU7%84J`g2XL+!`SKBGmBOH0?jP3]pFK8Q[LqR'hnwE<?@R5K17@k.UaYKHe(Rc1iK+,#P$f*&!ZqS^3JI)Lm3iJ*le?n)@r+aw)q/j&VZ6q]iI`THA<UUwP1_H^")))
   else (if block < 12 then
    (if block < 10 then
     (if block < 9 then
      "/1U:XlT2[imbwMgSm_%GtJpm.AZAoFq)+RJN*:RITG(f1jo`scHdZk$S2Dv+)ZPwfKuK6#*=kZTR%R.'6&Ehc$tSU.0vEK9*V-t?R0l6im12_A>fhw?cwr6C^_URh(l()Zq=6SnmG5;+%(^cpsL&aDDQ>O^c-pHcQs5*4e`Fn4Yg)E:A]]HdrUvLm$?5#$&YnNX,$nU2LQBetb/7$K'H`r3'?<QTnoJQbaB3GdI/B@k5TXBdZcnGmC;&<M3KRkVZ^7EWD=`+-G%Wbw7gIS=t=``S?^jW#:vWn)LfW/Gd<IK9`%PBZ]*9AmGkN(%bD!u3<V)n;)3bZUlw/,qe1Q?TJe',`iUB%+p>Wf:t.AoPEa+B<eUYKOXTf$dkQUNk+Al*@70/0)r+`_/e4V4iO8&$-hsm]SUa[nQ]UFo8E;a!XqBFku#?1/j_rs:.Tbb5^)HP!cm-fQNXJYNP+_B&%mP._JiPRr@@R**i4OfbD`sHNX<mM_=YjCUZ(,H%AIgKt7L<ncbDwu3idWlNbCn0`ju+UOfjjEf3!v(55[a-H@#iNN13m60CY/F^h+eMgqCQoZH/1u_H%wQII5QD:'O?-7b`jNb2:6ihZ_Rpwtsb6fAC2v>jMSLA0R@=^HjPapPqBI#:IXh&]pPdM`XccUB:,an+B1w_N5=ZnoUlcULB^2;ZIV?b*7(Frrrc6ZF4S/_meKD&nTTgpP%2rV2/d>NGf2/ZJW0@h]oQS*Me.(4K&J^rR6#13]CwoKBJZ.<eD``omDaHCh,s:[f-3JkddPVZuTb]#+t?J>Y)X&-*_Z41L)SPK4^Zv+8QY@1n4%Xvn:1?284FD.#GR4GrfB(+-VboP4cw+5FjsV@SYhGSreN^14&7>B+3qRc=+.h-mOH#fU6<2[0=Qv-(5[WT10H/R's9IQR@1#%:p%fThHm83a9H>3eY!@j8<?Br9dNUj#>oN//qE%t9JYb;:P-t<@eZJPj44/>`Z9g/^j>e6?e`4?XPW'+)@<b4-LfRR`8Yb?'/e&I!4#g2qldsECJY&#h&oYIKCDE@lZwU5L2N@IO[k;dJ&B5Wb)5c'pbGqu'#8]`s,f_h_@>27)[mMa8hX,Cj6%B@V>s0e,/c,RMMdDk>>/F:lf!5KA?C:M?-M2;0Ft:d]'-e;WQ-@'8!).<@4Ug^Um]n=XF%_N8HNodS/Rniu+9>uM4^YM1%@WT#D`I%CUS7'7ovVZbH03QRb5!%20_+jIUsFG/&[S2GSt_]`T;66,;:j0pSoaYc&jESo#]afIm&`8VV/r8&"
      else "#G[X8Hf'YZ1[wn'!v0qc%fY[hAI'!0&['L.c-B8OaJTuk:sq'ThX*Ud4PEwhorEY/[R>2,&pw::ItYLRQ@#AmC].B2Rhkcu078biC1N'aopd$1CteV;m)D0*I'l_D6G;<GM+gW-Ak)c4Ek*#@acBLEH%tupi-CuA1EAZR;Y(.k'=jrhr@*d&(_ZRh[[t#<+j:L2AnB.fYX;0YG6&6.eO79(?MXl]i3w4HH-FF:lE[KYO,(*?6H@?uol],3Ow!j&Tgc$P.*=$&CdPtI@<q)UOCIT?DgH);+aPTI]2T[4dNfaCL71alCfXLS?(CYU,Sc'VX+UkkmumjdW2E00+bO!c$0vAH-BBhn0X24(j`UGr#jJtC:qj*I?WJN.RKZP2l4)r-BP8eAW$,)RP%(J9!$L*0+Pr>k?.v.j``!vf#4Y<g+wD;:`$[vN3dY:CN#&LUXq(C,]'rV:f.Pd>=MtDWgFf9#`#Tt<61kv*J,?(WUKggHRBG[(h_G&NW8_$.>*2J6i1aOZ?,M2qrV`w-C8^sJc#$?ZFi:i:ha0LZE^*;Moj1Hd4jsE?h`huPdHa+AYZP`D3eX^b>$RKU6j<B)YQJ`IDW=#$5(ktuLw,C0YCBS^:9#W(#[fKS3Pf5/F/hsa/sEMFrf-kn(QPV.q8T:Ja.9/!+fYsKP%%Tv4=A,2ib]/4%A>J-($@jW?(6G(QOO[X+p:jo=j:&gTk164(d43(Ko+LS1l:#?3skciZ2Z]:KbI-b>@PijB:*#p#F;gG8I>ciRIC7Q)J(o[o;o?Q7ZtNM8*aPKr-<n*i6:<1)6^^-6dKp9HgBTuf6L/380#$.e86m1X;A`^/;/TPNEU[mF+eof8aYO$/`@f@m4Uc`U*3F0ltS`VWUWng_NrtlGs=JL%D8R2khN>nUPQ$v!wZkq%n%Pbnp:Oi0QjB,+eZ2H^uPWw6iV;krs5t@Ha?0H,U-QaqLJIL+'cf+Uu_B7/,T;):GaZOc;%.)8rJSk/^Mn5oPC0Xow/csXfq9m<qi!I(qh7.FF+,e7Ag^Edq#,&Cl9))j!dkPoL+$6S^qKfgS_+`meXh*m8rhZgGu]gY8uXg]365cZOIXu7Ouh?11YBVOYdBYHo%tU<Z-fF-89cR.+($)E2`=>:P=Og-j`DO;GN(<on&=DMtM`pfVHsB1oR?Hg^GeoZ-Gm+H@].S*etbkKN).@i#hkJN4fN;HMl!Zg[='cP/19R3.T.0[JXUpf7d83(;$]$C1B*Ukou6mf;V`88>f];]ITnTlhu=DXs<F$FpV&FDi[SG")
     else (if block < 11 then
      "i7o8YP$a&T+2OJOtp[i=_MCZwRXk)(2LwqZ@94gS(&Z]$eo)vb6d_+ch(]Cp'cO]A6rpVgMpi:aB$7Y<_f-we]Z--X!eJVA%ZvVJFhCQ&-YJtQfX5&Z4CAsf#A1C?-BVS=9R0-&^0at5e<)`2PLFYO.+I$I/'G+7V0khRa^PNAN%)^krc1[=F4ifaDWWW4@:u.V^kTPwNXfA.j'K%),TMc>a-$mV;R53@&Ys2-4d81i[@&h+N2Sq[*&i`/%f)^.!M6@V,tFJusav$thXLo#e-e<LRr%(]BCi9P,PMS37ubd3e&3c)eetns+eTHr^g2w&9@ofQPk*EdAt(^f0Cv&9I1sgcF4jc]comwa>e#$m/59hQd3NhurLXY%Yc_6A$9s>Wh#ceYD$-P(F:?Xo.P3BkQ.V3a^Ah9CQn*P;6;+`&jVkq(DaP;3RkpG^E+u7*rQ)UCTTNYR-%TKJUjmSH@7s2w6m34r+`U=Go3%#v@@Xctb@t$9&D%G(E3FOeQr2(ANqg/8N@jMVagb^Ca$3a7A]:IhTq`K!)o_n^^@;v1t803cdw4:@9kb?p&)9.m(KwVi^o2b>RTT_.CZp&Vc.=o&0horw*PI_w/B:Eg]_k4b[sj%]fP$/H#?_4U#uGH6A:P?j[6v?:fLEk#(-3U&%fYO4mp?+m.#@+bDnc-`^lY^u8BCBPkq^qJ!_#mL*3nS+WBkagk)#:?lZVk7@UieksA[qki3ev%;CD#MS=^pMNg+(-UL_#POk49j=#4&`SM$XBIOsQnhmC,oYPdV.KiT^^A!eLvhtXPif>>l0&s(<LcB2FviHw;uKN+@-4YtU?pB3PTcjjMvshn1YeBp1tbv=t@=Q4]#Nt?_!F#eG/rS[6r(6egk=o^V-!e_pJ]sYa>p1a8tWiZ>L5.!vw;t+.MeoR<:iGAC:FTj=>KEl#Ri,;UJ*$*J$rHvi1$/CO#DdJ2NB61:m]#2]XOP.NKt%PdQ4=$U[3lMj(r]:S;SJd9-a$v6.6opqTVUMAZ*FeB91p:9E!EcP58`g[cPas#Te[mg.<QuMY!Yq`8b(>sIXgHkwerU&.=R6QX(pbNQf.mi3R?$:HC_FtjVQN.-!=_?'(n@?8Vbn/7REYGKD&<248;vIj0[BbQE-ER,g]9sQ]`$aUiOAFt#3eB$;DujO]g*4s*mJ6*Hm]Y$@P;/*6Lndqio7G^rR,1a@?%4IEcRJO2l$,S5<SGrl%k$4WO0E_C@1quW!>)[D*g.V:u$J`jW/F*bBqs9JID2T`>u/p$EEU<'%7tUI*)U;"
      else "fHW`WU4LcQIjYD=@PA+(Yi(:D]UV'aUrGDI5!f;*-s,p%E<%DqA.Ts6X[soiIoq4q]d/DE0(J>jjW4]O_jfMYb8Fa/d*$@<Z7q92S7Y_rQp^'#l?#]JQpTLB/SeXn9v`aMX%Q2`Pe/Dw0*Zwn/cL*skpMltfNN.S(!4>IEa5]^C:/:UNd(V]n-NU$ormd!]6D<o!DE'+M:@nW#M*'vt@AM/gD>jM>P/'Np3*tB_OamQ3lMnNiPPfa^Tgm]ssNALkGqNQfV[fc2-g!_-Mu<2-Bg=8.!IwqUo971rQ-r0q?(sIg,F/?@4X/CDXEL^G[7[h=Pf:$gC^b`TA]'Tb-X7wssu!Ypk]eKK[@1u+oP1kC[7Y3X3'R^I@0T/c&@S.W0?Kp>8kt[Ti5d,!#_QRAiS%5a^=/]EdcW98,,!NU2Jm9JJJ/^6tq+F&.2p^;bsJ%-L-N=6d^MNiRVKikXb4iVjMqLB/Bt<8D+@X1_phK4$Y&%$bqORE_l`mE&n<lWn&Hu@%c06,'%oZ(D%7M;Kf/>X+RmaD26FQ?D)cbtAEi0?/<LKl6**k1_J3MoHP(g=q1JGJpGPf1u`af3q6W2,eGHE^vKPw<h?J`!c($eD;X?('1XpMW^1MT.lkuDlJEf9=[Sk[&cjdbo3v'!c+`NN#?.CMV.m[0kI[c$8%`mB+rZ#gn2.5a72?9#p+QfQL/ef]_W<!l,43f3>k:kejPed=Yfi_hT/iO8'&Li'jPUbZ9`@:.-#Fk5UjH15`d+6]I-3T^_GY[s^<BUZ<,+,905#)h`b_Uo=)Vw,S-)Sm0we'hnD4+LXWqd73un3&L,S^>_VO5[jQ_5O67UrP^$848!rl$,),dp%0=9k'`fV)O6O]TWIC`Su9GV.HTM;0;mdk]BIE$RNp-OYsp-esD!s761ekL51P:,'<ZR:8W;nHKU!ZG4%NwiGup9V#M!VLkw):AQ=!t.6U!e6*r!Mu5kY:&6^QaL5a!t0$_^=f7,PUHA^Y:8h,i_H,kp;Me##3#Z`ZSM;5nkRh+[m_j&#1ffrVw3RE>fUl#!`+_,ri:OpQ_#wj[oWMKRnHP&Zmh;&XXC?Grg^JwZjh^`UGVbTg;AZV(ZKK:Ft7FX&L%pXqH5sNZTelvZ]S=I^:#K9%Eems[t-?&Q_jwhhH<v[[pT/>S$+%7YWr,3QZ2.lg8mFYl<lc2hVX3sDqhWi1p:<T8.H%#C=]8<^=J$kP:aUC$Owdw*?L@smX&)>](;^*,1:'4!X7q-*!L.IVa'e#hG@>IQ_ZQDZ`-/KO.3e9"))
    else (if block < 14 then
     (if block < 13 then
      "pH,!nJGLu9fOH(n*QkU+deMSCg7T;tPO0OHHMTuf2^=O33Vn7n8@Cu/.(Y6g`_Burrjnq+$N?GMW$2]v^/6J`#1@;'<b(;D[sIq<hHY1cW#?g`7ivvMf2,aQRkZ`G#huH<B'r`^MC445ZX'hT(^O7tZlOG+O6dp'^X.`<`7gw0o[]fLg?=<X,1c0j#Ki^YX%<#Q^7HL9(YZ=4$J(M3ZiM?r]'lsJ^K4vULFr<UPr/[+*6QW&]*lLAo#HN[U^:VHk#E.^(VUtm3P(fOiae,knr`Q7_P7QWNwrtXQnf'2!T$%mUZ)L6tXpbpgB*>ct=BL^mh50.t>$eg#h23umm?lPJ]qGBZW!6b#i!/>Ig_G6X@SkTZ_pmYVr20r/aMF9Z^3$rc@]v(!MR5,(5A'W,et_*T3R>FdaR<j=i6R9/+R-A1(m8M6HYQaQiZRuTDTm2K)/E_=jv_qVpq6l9<t=*Q]s/gkX[_vLbTST^I0N.LbhjdP:YB9PUMeV%M#5>!rK6+Bw)[q$4d)@!k5q8#RZhN$.cO1#0O;0](`/(pYLXJdqXD?i_Xms(;f;1#oH70$/1FV#MS#[A@eLigGpd*ZlNmh)U>34VrMLkNU-^-/)#]9QapL']$t@0TG5?uPMHWFRHc(gVsRsgqdo,S[P!B7&DFNQT=jB(lRau3k2vq.k8f0`!PVw*]#U2(E8&T,Zi,Bwhe8C)^.BJb^.C=q,22-Pq]t),dm0MMo#ZW,7+RC5#p^chW$fhv,.aRW@D_o^])/+;]k4e=pISN6N@iNjUssf]]%;hhlHG35lHlK1]OE<s,g8l,TG8!U6NRcV7M8]VltMjG)7I:I]-k)2S3G`ZPBv`9f-mm4]P9;et+KnD!P/T-f&3bWYW94@QVY9N!NCQkKId9(O=08M_bdl_`CFqv$MrOw]).^!S26EH,S&jvdjl<lcWNvESht*V)V2m+X/?-SN&..C%+6pQL-bI#nvO9^(W(flit1gqC`!([#9$MI>2$5Mp6[k=PNw`C)V-Xc,m4T1gBOC8gL1j%+nq#Si(=H_)8cj;U[pMBK-vdE)rI$l*88(q[r458-jwfjA/]oq(WswAT2Ck1,9ls#haHf:d7Y&pQhk,mQZgc1f1?kYgevqu&C/ZbO/E$[qH=>8)ZEhG_eetchHkc7`rZTqdS;*X(:s53#gcgb#fH2+$F4_FAGY_NVm(9?KK>(;,6hKJ?.*U65nC+&6*e7]T>KuMT?/;-iB)no=S?M2N$nu<X17_Vg/9*9!lpRr!lK[]>6:&'CC6nG@cUOl"
      else "#R^<8gf^02R4>TKRDT'A]Lm2*_F.Clt(Kec_q*q_YPJ;4X2&2mT?RKNb:CGv`rp2-_w?`-])t*>b4C!&!NmuB$-K75UbMD5%Fw'2U&!gSp>!i`Qj[EDp@Ym2L_%6)ZO_IFj4[;eVrS.,QiV0?]%)VB`79[]qZD]$t<@eGr=+[*lsc4^+8WGr#h.is$2WB^O=-;@PhgaMNY0^3gHBr+!T##@$2PDX65FA8i++_SPUNqT!j@/b!it++>104]CBCpkCVq(e#Jwn_C;QSR#g;lFTI8C_rCRtG$Grd+!PUZ`Ab6MIRO?JRW@6:Ih*aE]^eTE1oP]GvW4a5kUY`7hW#FPJlK<@To$Tpl_W*1w!U`meN[L)*&GCkt#5Yel!lq_.#jc@%RO=qTeObIblICW0R6B(FZnu/,oV3;V_nb@.Q7UP`b=<G/+SrD+$4<U=Q7&L@eOapRMR3E#sT(+6gG'N*Qb#HP+Sr,Q$6$:sN[N>`s@F3>tiu6E_X*2@KfTcYX=UU5%G'M.#251s]&t;>iqwGE'&)EM@+u2u_,<:(%LV;+#L^:oVC.onXXpwtO=Zef+lA'aRC3=Y]/hlgTA_1gb4UOEm*W&Ct2qZ]k1qcDk3l@i])ckio.)!W]%Lv]]0%00Qf/nY'C(,##6q+g6+[!2UbMEH)tZ)H#Hk=^_V5edgAs)Mq`s4]qUZpab1eWlq`BI?!KoFmTA]J8!WI$[V'kd,k2i*RTBVIlZk7-_k?;TH^I/OYelIToj[XmAQ7CP'lr9@R%,1O>!N&bP!PTZsN[M3okhcE.f@Hh_L_Ra!pDf,G]-g(F!PU0YnQ_2JZf,QBklPiJ]*C90!R:h4!PT.&Qn]EBMnNN,RK<X9kT8ggPSRTEN'F^3%kI*$TBtmXiwv<GpFQmY*5]<b#U9'9Ah42[O=-RXSt>j4'#rXXk<2#mp1#tdk:^Bck8cl#!Tl.Z!qXs'VC/VV`'lv?O9lu3MtWtm`70[U^`%LBlSjNLo#jG6!TI^kSm!fc`#PA3jW^VG^W8!bQf11+*P1XWq]Fw.e6Fln&JF*S$.f6#YI)u9b<'4ot9[h@b7fRKt4QWlb2@J-irEm>POf$wqa@J:_YYuHTB`Rs^>s2<!X;%tV_IaC,3m]j$5W+:S0t,r,O4eU$0rKHNwjH;PrB*/KIb.IM(A6BjQ;3FaN6tHp<XE5ZfvJq[&=)`XX!,af^]*Ngg?G^QRJC$QRL6%kL50Se2oT+S#7Cg_csAI']:]Z$0J2L!m`w#t#U(l*Yw8:geE<^Pr.t-*Wi/EW$hC3")
     else (if block < 15 then
      "`#PA/Plaq$TFBb7t1[@.!X:iqs^H;YsZDvvqpCAHZhX1V*X;PJ#nU7Gqb=lleOG*)qTC'Tq^w>B'$B8slP0jelSj=*!Ua,Qa^sijh+MbulUu6sW@vKelUthPg.?kXhbqDpl.(N+YQL(AVsA@1O0]sIf@#J,LH2b_a%(EPZ731#)t6)P#55FEI/<+$#25!,8D9M$T@)cgisLEa'+3c.#Nlq1$23pb$4;]-#PR0fQ7'>JjOJws_]80Xime6uj9LU+Pn@Q8odp?WUqC9bpY6/6Za9@w!PU^A$/3fhO=.:F]?d4qt?bd,cUh-PoLL-9oLO81khcENN4&smpHUOm]$+!3]+gX7!P2ZXR4!C,'&'PqO=-;7]i00Gr:m#0i$+)*]dsAT^^9=wN78'kdI]!-g?^+,g@A9n!PW&gaBMg/Ussg'g>=@:N#*GiKgRB,K.)w,*4i#%])dR*g>Nr2T@FP$X#[Q;W%4DI*Q#^^irY7fTE-&>h)hMB`6T!PirYdR!ToJYO=/9=N[jPns$ps!hbf?l^s1uBmQlIYYDB!Uk!.!cl:G-dOY*sHi_]Q_jwqTJ,n)5n$Hf5/$/52MPT:rKj$AHP,OW$*dg0X6ZSr`Eo-1,RmPp!S].8u]m7r*Ba@.PnT=G!(i&Q[Xk@$5r/D?6N$,Z,p$1am.!j?$[T3Ij,)o,$#Zb_i-XPX?+ojk_i,Qc:G#M/VB#Pr(:h`U%gmJVki6dRl]YTXP%q,1(?s+FgvqLj^=o+%bdmm?5N7.sngMFH>#Rl1f^Rl1su+53r<#g;97#p_%Y#Hks7#L9-l#p^K2#P-tt$4_J*U`X11UE0Qdemkf:(smG=dk6Y8iuEo1O,piG,4b,GisrR+ZaLYnPPmL.;@<=aZlOr%;@8FZid8&+.FJhUa&$?^swY8VM_[O)W[YUDa@8VM^T(GBLWTY6Oo/e_tLkeNVvnYAp@*qARFMHMcNK*=mb@#.iDa+jtXM&5hs0<I]h.F+pK8*Q)<.]B$.A8f$-J)tO0'H([lkQ<$htf2!Q$E+!PUTH#.gCKVm-=DQbjfDTAo6PcIkt&^D%tOf%anU^=3oVUT3p>lqlp$Ou#W,QRU;e]LEe#)pCp/d[i>8)urS>$Ju%!#S+K%#O_Tg#5U./lV&V&)6v'7pg8igWwt:cW[XJ&QRh0&jh^lRt,mOOV((WmWwwDVY:5_B*4Ekd_T>($KH^98Qa(g;QK]P6boGrSThbY@f[urnu3Mb6La!Pd)7m81mh4sM^w6a9V)!_G%0#V?#5Ww-g?,AaQRA0*kY?]d"
      else (if block < 16 then
       "M_]*7MD+p6PUNJLt9YDOPMHa-QFI!TTgLdts,An](;fNek19kvmg$oYinh^]Zj%gt],6muWOa>sn03]2d4('Xgw0ppPQD'6[m3Uw&I,jL!jgqF$-Lb_b6S=2t2h?VPHZLma8r.+]2UAOWwvw4mRCdLo0uU5*w-i6cT23go$t)(u-J4/2V.!cdc$)2t8Iug!XI`,YWT0$-5,?,^F:>dt;Aw7dkIJ%!LeLIU*n>A+i#Eb]0E*SdHQS;LW56)YR[)2!WGJo$,4.c$1Lhw/(TDDig>tD,3kkM#M,`NYT8dYer,d%('`?QX<S.r&bh+9S2[CnpeGXM)6UrMX2*IFb<(ZCSM6mf*$Y!Y#QgW-$.<iLPu@?TZh8b]2q1>YPCh0m$J)eTg@,m-!Rac4!m:nIVCg$Y/Cq[sZgjlBOwd%v&JA:S<45Z[Yt,9,(WPK$YCErr)R?w3#kRO<lJ@aAl;8_u*Y+s+f(4XI9)bj4ns5MO,3#IhmlwJlp0DNTc:JVBKX(Wec5wo]_Z6HT^hSB9qS+0devsAU&D@ZBk?16X-f8r;2qUrOk<+e9K#Yoif%#M0W%4OT+Srn%gA[i(nO4c?!h6Ie#6+Q9$iE%:Z^r:9$Hj#(RO=@6Qo6ahMpv;:^ep%CW$7,9!M1ph#h.o0Qn]Es$ktF!Qi[wBVp&2G!XFNP2s_]9!T#;IR4$3rdlR]F(V9T2ULKJ&*4i/!Qe?j%__14^WC<&efrM'T$EBn)$*t7hTGS9OlGAF%n&_B#NBPN:ZRW3uZRW2p/Fo;a2nVa%#QdBf.f;nqir/fE2v8c/T>a#U6-A:Y_Y!d-MsPE.k>dN4((,edPM3g,O<YUv2_0qkfi,P,.hG9A]/Q7':>2X*lMdkfDvKl?D]@0k@($wXL,@^P&`d`0Z`Eu;]+n$YO'L?W^eTE`%`iT-#TiAMhT(V^QSI!#%eL(R$.cP-Vq?CJ_v5@R`?qLatZbC*&J!Zt$3K0IQmn9p^bY+eVo<8ok1>R#h#*/[sMq83pIIU%'_!-%#4cRtQRA%K,JKEB$-Kh_$6o:fhaHwIcV6:P,L2vAii9dfk9R$Uf4QCc)]W-*PS!HI2n/Q@Zc.@]tj(EUR6AfB*:D^CUYa+0hNCb],kqB#!k6b4r_JdT.DleQPIhl/@_[N+o2$H7!Q$[hde)Y%/&&,<f']:@!F@Gi!U6_`!WD_?.1W.+`mF[sk?j@A+O7Ptt3(N!``I]RfhKuX%j3PPW#mPqOXI*_i'o;v(^H/62;7@&$/QHVkpYhrgJM[$')p&E#mbQ3qb=`3"
       else "Ou6HwlKknjK<5CCo?aAale:T-bJpI[+UYMDO3]ZcS2ngTZV'RfU_oO_NA&Ya!X5</tXpVh!U=Nrk4m9/19U.3X;J8uk+-p$o,Nu*::<h/tw.^SeuabOPF.aB!TC%T[4Tp>$HgFL#0N>&W$fOfU+;2<*WA4H6,#SsNB6R7ZRN9J[4.XQZniO<dRPHu*t./3#m__3$N?X.$GrQi_atq)M+-Y3-/tCLG7'q8lKl=0mFR95sRD+p5-i=WMvOY$i;]UgV;i[&Vb-40*6um1#K!2Ed`i-O5/q!u?,itjZm1,3@E+'ok/2r_LbS_q!SRO%gH:OS5f_!TN&B,U'$?vf#fIhh#hS1M$N<a]]2:aG&_KLl!r$5XpBY^tO/EpTu7UtpcHoQ.T@!lj9<u^kinjM;^B5M<Mme$%DT8J>o#vj+MC5dXg<>f1@ft^bQFwO>Zc-OR`+3;Tpelp`o)uoM4XL.]*@<au@4$IUV_BA7m6e#o1+-*TIk_h?eO55O0eq*VIOLqDi_K3n:+:^I_+&(t'f2I'CbuT&a%(11)CojDR4HmF'J*6?Qo6jG)D,#IQo?vK)D52NSiAoY*A:iZVD$ke-opBqX>&mv+Ye!WNA8:0qG+?^CGMYFhcT_,:cwoh```0O0/QprNAS.,mSTJ@;)NleZShW'$8u!0FvH$WePhia.mUZsM)V`(m8TVF9/r;N")))))

def packet : Packet := ⟨page, 11981, 16753, 0x1d1b27952a941f24922508049043110c8f8e1a8d288c1c8b228a91899388212386291e202684858387828117, 0xc028a0301890507870a888606048409080b83828581, 0x5090089080688870a0785038684040282018381, 0x807010389880a05860987850604028382008481⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P17

namespace W402.LongestPath.Stream.P18

private def page (block : Nat) : String :=
  (if block < 15 then
   (if block < 7 then
    (if block < 3 then
     (if block < 1 then
      "^dB;4gc!K?e)jY2c?%u0FY^-Gru[_sOtdR9/LR&8Ln6]Ci1379JQdC5NK<;Fn366,@9*@b*KB'l,:TZgq5d-52r0Wg9$g.vC)&)Fp8*RuFM@!etB>?RD!*S=/]>S,i2^isOtHafK`St'j14;GaOQ.Fn@K'cn7O&k-vQE6E'Be6759uUS6W<8lU1&rLsFM*(lKZ6#g>D`6'YZvfpbNLdmc]lBm#&^XK*CMEbvvhT2qweNLPV+c.E?Y.'&6q7#0_W(OijaOoSgLbI4kV2/sI);?PW^f9290dZ+.>M>5XK(DjikB6e9nm?2--ffajh<`p?t5GfrDL@`:dk7q.eO0rsBC]-D/;[11#b]>D>,fDDSSYChb4Esa(<a5jO:e=o!jrdAT4aUiVh7/st/66R`#I*KnM:(TtU`>%v]&)vNQI:m)B@&P`Y@,%]>v7A_j.4=d7W4Sr6sN;*UZUFpE*G1CON,Nn8e$n.*5<Q/Xn?c$e,VUS?AhN+AAB[I(7dF40-ddg:-YSeN?0tq4NVor_`WJ10;][$LNV%6o8+!Ztp:B.J@9$1eX+LXLp)7%H[G.accZGqk9$c<#fBsf61-Pjc`o^w$PWAl@jWoePko67Hnn^O^,4sf(TdM7Rk:cO^'EtEm1;?rY!qVG=dnK1tguNWnPUba`6@[?Ut2XOJ[rS*S,1Cq92*MfL:#-9u!r13Tvf=8qOq$T;S[8[^+6sA7R3C&SPhkBGCTZAImsB7Dve3:D@]ZKL:b02VAn9ofQOcw4qeDOK$d.',&bt4+4DNhRk2'wCtp_9&=?pX/qCisQ29$uYGlg&l$7t<q5IX5Sj3oVa/vv0r(n:W;i3T.eF35WBl_ReB0<rRAE`]ue(qISY#-en#*K(Y6VKbK)rmOj4L(Mw2I3I/==9w[Tk=gK;7B5[Qh'6onAEj@N/'0[YE<;SUCcR#^#GCX)6wF0ghS@IJ30brErkb`b^hQl;n3_OY=qQ^0]-$Wi[[+(u6Y8D$68vu`^_rp#1tEZSu[#4tSKJ##l6Z=qkq4/JUI%^4XE!S;l+5p(w'I'lUd'Pkg,[?GCgNo$R49e71dU^8dNcf^8[e0,$Aij(C:jHu.mss5Y<-uIKdPa&kFiA_`s3=bX*5Dmt04f<hp@Ku'VCncs0[cI-7hJu3mq8$Xd^q0!`/2i]`#R73O:?>$4M>)!bR;u48#>LTg2T^ejkfo_NXC$,haj]+.#:]S5O9@j8o4A5`gAQBhF&u0jE2fo(Zau0kicQBiL=nA4%f:vZuJ^'!44@$Tg^s;a=eRYCcM"
      else (if block < 2 then
       "aY*euS`q7$]6s%sGC=]B3AImkG^,Our1GRl6HX&,jSg_[R[*bjQ4Gp#1(Eti6E+NR]gj_Ht:]2P)?hmbu1r+qu1ol`JXjWlKweddEP7;^Dw-aakZ8cP[IlOHb'A<IA<YIGZ:4^sZ7IT@jo_fW%hRAs_K.gO_tXkFdKGnYI)ISK67ul^3K`6]B3kqF5*D8Zspur9n/`P&'?KiuHaJO.R=[gerP_X`MBT&&aZ*U04+vDp]0gg+id4hXGA2`a`+2?Vc**-t`*LDDC_v4Z1:'5V$Z0aQGcV/&GUCW3iN$ls3]gmI&Esvj%,YE_pOSrFR_)pM(S:]!>V00+5k+v8nBKAT_@/'N*$<Vku4lefPhCohBO9DXeh`?Q$=rtu^Z<<%ADnpl(VUlbXssEv5&X<P.R?O$-;.0BE/2v1!ouwl6@o@JL-/O?m1%(`IKdPa$^9qp1WcB?lQrYp>g`oc24*1e6PA*e7k<RPf*S:O0,9I[HB-Hq6WooF0ae/&:4;2Nbh'C1:i(0^6F.JQbX.%6WMCtc!(8Dt3P^wG:'kt.5_-ri3iJ9GL-?V[O/m3$sK$M53!&:Z(jZf'E*?puc,%roa!+Ou>(cIaZd_(s?w*%`J81<@Vq?-pONA-(PsC828+3kn>##HG=&SrJCWauN,<U%AUa[:>i(WRZ*b>'VON,N;b0SdOVX/1=]*2R9M)`U9;:`4Jk5kYm`NwJCk9$c;GB=83qEape.i=QaVMlHb%1_0)g?Mv-(R!H>J%gf78:K3.#9_^1&GU,aK/N=Vr.PdStpo_P!tdLY^+=uDcW1u$3Z&%ZK2(pooE'ZYt^,OVTT>nL_L#=!Zmi#Xmd^RT3o*rPPPW;JE=@barEqp:u#G^n!?L&G6*^#i/K%;Sh*7ugCPcv!q1p@1OhYTJQVam,`^t]O'@jpcu9U<0[k]i6`^h3lu#Gn:o0Ze`@k(jX9JXCsem#p3hF?coZ=rG[[^1a,TT<_jK;pLD]jUcO-IP)gh)rjbW]auAQHE#nUK6?qIBmSc(-NV.3E?cD#?.EQX6k#f1mu4^J3C%Y=k6R*9`_GPEdrd0aM:IB%4.dAAK!o9f:=%lt@m/ae,N0-5RFfQ3%&)_J4;.Ae)Z9au8V<@1(Q;qrW;0:9]nQ>,8/b:*<GbbY%DW(rlgk!FZ(9Hu5Jff!VJYikR=9kpEv3r.mI@cC`I)v8<.VEqVS/WOE0+O80NvX?Krg4huV<odRv0fX@$G?@GT=V&70:2qVS4q3Z2qG>BRJ#!`IS4tQ0;S9eMkwO^,qX^2S3F.5<14"
       else "oHv$NO!_PJ?&AgZSv)G%EwV)XF0#?a!m/pKM_,wE(b[JeDph;.>&UoD%rXmYI]It>u,>mmH6GQ61K=Cg(rMI.rf6$YJS%prcvQJpT-X2#>Vb)G?m7/jIYJEu#!$-!rakL!h(La_U##'=^KTs%W8!Ck@Q$'?7]vTpt[Fik38Cr%]DgLJ$3giNGH3u3b:CQFZX1:UiLNO!iLNO!c(5&U&.AfQK`dhf>=;gvRAK`DT);-DGrH]fg/9A1F/T%@nI*IK[Gr^o+7j_v,D:ge&Z+_a>FQlZe.O-bdt/N(BR&ni@+oVHX`CITn[,Ec#D5q5Vc)iBO*nAr'm4J''2064^!$bAN%vnsLicv9$YB/83Ae$&<JRV+Ch(?%6*^#i/AJ+dL<T>W9`_#^3JU*ciXe$v$:QA1B3_*QW%'jG'gJM<*c?'?JVK18erv86X[5ntZmi#Xmdn[dEf3m*,fp=biX`LJoR*O<sX_R)bps&JK)v$(u1t%Y'sAv-FoM;E^##9wt%@B)DCW+ugFvCuu1OGk#QX-m$?%X#K%dZ!5AbN&)OlS0diRbin,Mw/1AE9ompM!E%tK`Sbdm#8<)P'T5]E2/A&Xs@1NrOM%eXb;u1t%2Z;)iMQa6K<nIkG^+Fkh#k/nF,W=r:VIWSb,qp5(+C47[&3a^>G#e?&e+7%7wSADfoXrRPNSW%;+IKNK*9800p)qL1e>/%!C:P]OOpfpi^X*wfMF/[G6i3dO+Gd95:gBgB'lqUrH#k(h>mt08292qDE+W/OrD,>vU%dY='u&1_95:)COu4!P_W_0[CL*^Cme,N,m#TjRo'-JsbqVS4q3Z5)87'6Iu-Xw,[1lUEREeY!A/b&>FiXUhsTh(j]Z^*C'maIsBCep<;5Qo2[=bYkD4goQ0s>c5=Kp/!]Ww@B`RsAhp.KpdoM;eCuto6O*,*VE-hIM;ni,K$sH;b@4[w'thO>>Se807@Yu9><&>@)hEWd,B+(/2P-6NllKY_^]85+h585Nh6@jeNq>_t([6:I-7DLI3RK?>&$352:f[bhV[.g4l9+gcPL$m?;&ARJ]5ij[rAYg5oB=PG-c?V]^)o67$M6*,846MkbS.>*Z0`YV#SdE&SUag4jMI^)3+5osL9d'35W3V-EGnK:^/=k$YFk2(;o3pIn.^ji_]'t:?+R2_.-@eDsEmZ29]^FguEC[m$&KYXBZN$bp[/=/p&/MO'.SV8egHtq,O?k$^r*cu(SJ4SBTMm=P)6UL<g;mRjG.>m52s]ka@]e)#amm?=d+K/KH$Z04F.PMvkb"))
     else (if block < 5 then
      (if block < 4 then
       ">f0Mmqc*TRLE)_tSt^nfk@pp(30fAbaI*Vsb)Xah&Wm2T=,dS#W.VI/>h89ZZ&fW&LOXu@NO`)h5NjtTCpej0lT5p58M:9LW2j>v`)U@!!_5Ei6*^#i/qVePW!0<ID2e>8Zd-s-%%TRT.9e,&siV$`(NZs_X=r)%G'9G(.bX%Ke&;>@3:Y>'taZLMA7pS(hLO;M/*d@lAK!o9f8d!0Ef3m*,hVHriYKR*ZcAF9N:ji26R:S?PK<dV?D3Th(R2.<<K%XOh)PgT!/B!NQR7*?;_;D]Mo+1V:W+`kEFrBY'u(F[%880Mf?=^p._5J(qOi#T=k6oWjO;.:E28V=A]6tPpYGl0=@gH09SA#4OG>deaB/SjD!0^DqVD.S4'RE'ss@/_IWrSjK*9Z@I,,^NYMAb<GFtSctha:8)(#!w!P/:3A;U;oWiE1^$+Eh8rKB1.]Clc9OJhXG,aP9+au#a6CXZ$/FQ4P$M6(h.2DaQlC':S(6eGqUZc]X?%X%Db5Y.d@cr7DU4s7wU4nD1pY)^W1n[5k],hW#V^WDVKg;PH8kH??+%HrR=lsg!j@GU0]8ZZfD?_d^@ss@,c4H300StR5[$/u8bi:UKXLaZ.IUE`,qCP.-%WbGq=m3)'^OGA'2r7kCKr8pRoK&acA!gM*c4%`T#%gkKrtUwO;L@R#LYUG1csFmBa#5ee_+tl#^qd._r)3_14I8K>FAVrh2dW5Q.6Avc=.Kp23b[Q+4=[&Al#mng?9]p`bfhH,WK*9ZG!Mp*GW@a?XF,vOj]AtTjS$.@e*U+[so6G[lCPlGJ4gib6V'Z-Mu-^K8T0`GStm^/3Yidt0ZB=rXY??Aaft5Afjsh.C0^TL]99&v7,8lB11$7po7[5sBM7*6eE?a;Fs[!LgEwYqE^2J1KStco=!Tb,sY[TMtVa.iwD>Y=RM;t7$<.tnrGI-=lP=Xha%R>eG7jG6aF9(AZaBg!kNAqw@jlfW,kWD^-sC]Twp)TBmBFUH3hS>dgUSdOO1)!G5JKUVHJ3339(QaQlSNSZ3fP;'32TfsfUgR$,Ik#Zu^6g.Z(e=mjJ&pu_sAq^As_O<K6*^#i0+-3/F9K)i4a#lAoL$&r8?2QwZjb_Np^,p;KuCq8Es=Pru1u&Ha#LMNF*k1eEUL=+4.`3rrCB_<+/!Bf3TQo/HBDRq+vIF>_R7&vL'ok[8#Xp`+_bpLf=BY>@^#j@k5P/Q3o)@KqTPmT86:R,iZ>Tr%Hhb#^b:PZeR-WIL^>D;GqRG2VO]CfDe?ee_w..kjK;hnFkpC."
       else "f.`k.Q+uqAIV5arTiP!d>Fq>DN,vb_pe&P::`AKT1M-H_N]Y#XghK3S?Vf/n_[*ugSdCnN'GI9W@*/3ik(El@HvfP[c18NF(ZgIK4Lr#OSsUT67htLG.7,i]J0>cX%+_l*SwU3uts`*oMX=kqfHuPjsu7P)@GU0]8ZZfL[>>*mX/,G`bg&c_Y@[bwLWsEO_qg8r'/g6C/GO*&D2B/pK*?wXRS@t!5,%Mda*C!Y,DG!O<hA#V*!3tljVmdGfPvR@^?GEfh:fS;_b^QtGB=:T%3t'!Sv!.tHnw-IrGh.P?_T-a5*d,AWjR+Ts[v(!B/t>w?d`sG.2N7#,Vg)E)Q/cM1DqcH$]X=wt*?^HHW_VbJsYPYO!1kS7>Kp5rH^HKN7@-Q;n2m&-!YUqrdT.@1QJSan]H&p6&ANMq/b%8$:COUtRgB[>/oD)^c[)PErkbg&-:)<hM&eVFh=7Y2TBIifW^/P1d,.E$td38C<G<<^,rNm1p4X4<;.#r8P@325Xr(uc/i.vSnv_=GHrt5O6XWiE>4JiEeD$f?`Ts)s]R6ZQ+;5?0J6'gYpmgUL0.=42O/CLI]@v*A-oE+Ju9w49]p3K`ZS.as^#22MJpvjgV+I8Ju;iescrGMIk,^p7sA,ci6aY:k8k_k.4(@jq,>`2gVk]gdBE<5@9RHwD3U2lJrrHtgZ7wD-n&^.C40E/hR*AwCXP4O/.j5W_$>/ran<`5YpmgULcM^_V4S^<C'<kXrB,uLqJjHM]nh^>^Fuounq@PWm#ZMP[uM7,4`uo!8d$^th?]/O0&M;o1f%E5Q-$7Mjgn)Vn]H&pA?(m`:^^C_@Ki;GRqP*cu5w4TfQ0o<5jl=3s]UXfakqOw..p1Q_-'*r.%SLiK)u:&',:+*iYPKv[eOXchDhv,+8@3,AV1SJ7ulDnGuN7h.Q8[j3ZU.I^$;sB7>Nl13vg)X+:0D>FbaZAb2Ol]j!'0+'u*C9%:@i8no10;`!AH_/+slIUj`gkk?J.MhfZ@ft!;Y93k:Xr;%wR(-.Ic3H+$vp3ZUN)^&PFXbl%wnanUX-LagFWf/RjT/hS@-VT<<s:vgseoaVr]%q4kOQN>o*@M'7>npW1pOacTr:1_[,/D]HH_I^H,@,@7Z(,So;cPN-rhe&6XGP49*Fb7@]9_2-G8o?]KroFk/a7KdB4nL<-:aJZlcd)-+Vl(s(NEm%diOtuvj9L#'qna2G*qRurYg*?72lTw@XvJ!TqUm@AYLC3'Ddt>UluMReTmcOghE`vQ[siZnORct%,5?$rFC[+?")
      else (if block < 6 then
       "tmu`nt@iC8iJ2b$Jlbi)u9K5$u4dechUCSr$d[8KE&p&8nud]m3wi?BQ7h-=EnQfINEln#83-X0Nor^Te7F2_q>(6)EGqPmPju*v/7Tl(3Z.u/<TUIuW[97sE?'kqr*L>Yame'Dm^(h`2_&ZTGe)+0^$B%sFtP(*l[AE^^-UsYQb[&*hR(q!&TRioakol.JiH7:MG#jllJabh9]njmnhJ_3tK*]X((.Ww`^kWur+J[OrjRIGV?j7WRjEEbhNXAI3[O:)UDuEirAs(UKLcwJS6N=9T^<NU/_rNXYcG/LoJD?ZhWPgfkOAFac8`M<hP-?6g@h5[9]msD@1*hpnq@O!cY%(?B`5t&.KnY$HDjn+AkB._P<Jq9S&)(eZEVqiIti:w0#;o(]Lw.tO9[`*9U!vL6N2!UAFa=l[Ic'Saku3,ViaCD=[Ja`iOuGnj:p2ukFIav>:$NeWTieJ9]n^l&bFd!]sl0%AbTH'-tRlATNEgGE=uNjJOnq5MG#k%Vp(PwfW^?<>+FgRBb.,0A^RZ;`,B29rji'vCJV0M-kv0%^>]rsrOFmUWl=>VKL!v=(,:,l&)(3h[)T$@jU2k7u196r^-WDlT9T/=EI>p4Pe,0P2agSpQ47cq9G@>E_EFLSDb!JsoL$H[p1D7(UWq:@%kc`';O*?Ytn1Q[$4'Cv)5@NfIOcU0dm<mPO=NK]tN':MO=N4OBAE:Qc97d`Dbl&%nb0X-dGR>L^alp6htRu8jRa2h4mw+b9b/$wWi4Fn@,=CHH6)n'jRa>-@AU4@VtD!R]#n2qG6#_ANs:CF!A^%w>N=FBTBm4$osCJ:+UJv5bX@4@,DiY[i_,NKI&D,SrD$9Uo*&T#A@*4_:(bZF$olmdiq;,%f%FX41(i'<&N>BwRRWQKUgkBw$h?alA6$R.Z4XV<+Trk<%+ON'EN[;WaIr*t2MMhS>$XWUp5Q7@-'b;W_?S!rPmgd*O,X4,M0hlEOr._U!1FKoRLJDoQwm2#-:%r0>XVet<^uU3&(R'n%02r4mlGOl@l%k<-2o%/,g`]GWD=?eVFd3Xl^8]]qFfWEZJ[vqsE^@*4=N!#NL&G_mtN17*P^)'%(;O7q6>V/C&/B)5BW`F`Jel22O-$`!D$QhBBA@BErkbg&-:)<q1_[.Pf##$4)M2FO4-#P*!a`-qvI>6jSEb28ZZfC:+ue%FJ]<NC[G6()Uo>2WZ/^sfQOcw21A>4mb;6ZdB]Fk]/_#M^%Zl:8e7S`c<OCPjm_LU*8R5Pe:/ncLIM1.3Y`^UtM8L7Erkbg"
       else "&-:+dm9q:wtQ)p9u#nftK*j%m]dhLfb,?qZjcZn'J3k0OeKJ&(Su+3Hu1qC07W%%(u./tZM%Do/9-g=`&4SPW3*C0,(.UQ#]uvMn/nOG8f#J9Of=[B<9+f-Sf2+s(8ZZfCV2-M+1rsuG#MrC_f+:6_b^UlV:vlKpdos8LaKHA'fSUa<mj7W6c^rnA<@RrVSu/2Is'4JVNFn]Hpt5cdr8CJmfdB/#P1MqA^##,cP[VA<G&nq[$kHO/E;tf1t>O,!?Zkfdm>#8v-:6I*$0X>wjlE^];PjYs80N=uWMeJAtTTwmcTsvTI7&-P-h<`!Eh;rZIwl4+H^Mfj632)i*>$$1.7&:K1[2f@6R=R(`=%eaEr?v#WaPdCC]:9*jwAW0o+.%NR(nO#68Nq<cVR]9o8'$V`mHUu2aBG:fE+@M[JCw5]gB@`SDA]LUm<p@iO/;N#t]H[D%c'XK%%Rd*hOt7ZH6-UK,k]F.i<edY^5(_tdON<)UY/=$=)7F_m0/[E<Ygi5bgpf,tdlT[WVE%DTZ%7m45&w]/_!E7qU*r_t0.K?G=ki@7dtjM?ME4]WYCZ=,BU%EfLeI*KgRqq4gdRiOsdb:^]?7gFusj*6=j0OCfCUWoI:^P(jMgr8CDb;2G,3W,5c?`=XIAf?Mobau#;t0$'DMF8bM'mtN22*P^)(02+`cp-F3Gsvo3Eo$d3XlH1BtODRSMj^t%*XoSnB+tkvSu1pv4#A&%im.?9EtsQ)4plGHX@*1igJAZhcV+8#G*co-7cn`?18a^mrI1h@'#*P+?#+F>+lNQpNo#/_WQ^dP;U%.0+QXm>Kqtkm8PQBL:/3vdl@?Ya>ReAd%)R_T`8b[(2&T(b%^e3Jh4j)(gimgdSE>(LK9GRB7`?FW[>wTDvhbBCIMfrZli^rklVOc3Tr.;a*rB`]Y^'rYs9@$oA_uG_@XU2,c]WtUo]WtUmXU2,mW+feR`=YtAEkPABon2/b-*(TJfW^,KH]eW>q2Rk9meQi>mtN;iE=I[Lk)Jr;N>5#8QBbFA(>Oq2sgc9Qj@S?%f/WU?r=0;fU;0d;'-ZaR4=$_m,Fe2gte-Qsk@cu*0eQX0-$?$jii6:DM;NFt=#SiciCfehI;WqL9KvhXO[=a:T_G2V^0_A'k.![.&p%nV6n^SEeELAtu2]1;)%SYNU$dfLs&?e=8&P5-aNYegtpg2#u*7-%0=Xo6QefK9`^V]=WoB,v`-[)P8XiU`dFFA,SLo$aSULJ/.Nqm_]h9AsMk*RX]f[@Fgs_v)u6,hvfg=a=IW^5-")))
    else (if block < 11 then
     (if block < 9 then
      (if block < 8 then
       ")^ZXh^$dHEmbIS??CR&`i4YfM_]FSdu6q[11v7;+T5?HlmL^,s+@F3:VZq$MiZ/!(+<=*JG?GrWa!BAS+ml]=#!$d#W/;!)4fcGssb@YLCkN7(:u23G8qkM=m+7ON/.rJuD7_=)=B'!6f_J]k-lhdD<L4a;8sY[oCkajg[Es1Yo=3?OHbM:Bj[AT`<Svv/HMJ%vG5jT_bR0Bee&D>8<gvUr&=O$`9:kGBb6=6wSDBVmS/@0#q4hv)jewV$V2KGJWSg=]W!0<ID2e>:.7j]GGXKi)Z_?q>JB>F>Qr_o`[C)YN>&^BCTLiL]q?@uciM$I+)YQ1!>'#T:Y^FqwZ>]0!2O-'a!PS)u#USX$f:U1mfXD8=D2e>NAwI*'u49t`#_gG6Ed8G0(<G7A_M88u@!Bk.GI%`bePWHBu/pF=iOn@(B'Bbvu#s5OXg]E*q-_EQP#q`t/<T^eE,Cq?m)^tuSV2)Q9]n*E@YB%9g?cC4]n7i!LEW$?j13F`H>Z`]q2RiDYFp;tYP@Hcl-:`[iD1*9H<jtiB&H$q?-c7G@jc[wc1G=p.@Ej2,61H>ds@n*'ce[IX13,^J2iGBfliw7)>Z1lt7m&rM2C8Vj(6:Gq?6Uh'Lij]4D_QTiRL6v9D6WqpGJaUsDC(FI<:UtSuFw7Te==SoDVg3Vvc2Qnqd+F?9]3jiM<XNZB1ukqpnMqf:ZIWfXDIXiXr?)o+?YqjZA#*`B8T[P-TQ'm+L,T.Ko7j,2?$X6FuNX?A88MgdX:G#`?Sd8ASY,oDaZR+`ub=nadZ#MNsE9Y9l<mk&!a:*8PAY/.;Ffd-WLq`>!!lHm<(v^q?-(E^;e0@k!M3--)MHXc)(M)RQ2OcwC@A'OGv.U%!i^(4DjUDS8)`7/D'XJe1:h@Z>H&FH_=Tj(%(HlL!2c^vo'TEH8(scgZnt=e(2D>:XkwCo+#;ff,(</HvJ':F45fnbSEW]LlnJZXn-gp#`6-lr3J]VeZEsfo4s[IO85rX:h(OPYd8k),8mhV%+@aT0_DlrU;Z-oSPGZL<A9J&n,DkfW^HcI4glR(=e&r%1R5,mt06EOr*&5ot*TFF*@l4^,$F(9L]mhg_F,FIdvSn9Jb?tZ'iljjMbiM`';?-Vvwb1!.0dBL7MqpT-uh2NWcQ9D,mLj8S>.GjMk#pIUZt8$LU&7pLCBs,8&/:)3`Pr@1H)U_Enh+)7!sccwr+Tnfjr4sB(*.-eH(MXKV@Brl+_l0^(Rt1F0TJEgMf)I6N^'tsfI3s`$=^p%I*=]5c:RtsjFO^&5_q"
       else "3$GZZJI&=<9bV)j;];TR7[Mp3rAm0a%0^HIj:785e<3(EnM'qH^gW?`@ic>:(q,)+-ePp3'S@/@fic!$@'rDX+@YTmV,Rou>30_5r8C=n_,6HI<5&`9Q/F29,lOw:g[^1H_t0,1c*W.&9W#KY/Y)Qf@BFdv+7=E.hirVHV'P@<!G%:OE>AAH=`^&eAVN:HVfQ1$QadYsZv@Ua@id@W(w<1ib3WNg9g;A$1IJka7XZPv]LfFkgvtBWb2HEC5,,J?Vg'bh%:-GVRoY&JtV*,5_+_d;i4YXRha:$jp#u@olqd'83.pOcH;tLwHMJD2G2P!g-:>tPoW[+JNKO@:.9#[L(sO]SH=AK5s[]-_fhJ$UZ6dPHav[jrW(w*nXvaGq<mA]?V^Uc!W-&`Nf&('FV`7$gk1BDWe5]N;Q)_3%&5')vs(D;'`vd+(Q,]wKR)'7(A%5VGTYq+]%pR6J`r*V+J@=ZsFNng$5+QC.*06j#N2;@Lb)81`E)U,KQ=>_Bp[+fD+*;WH_Ng9=.L;&C;UHX)8S@OVc[,Z@83[FEch62US;mZ1&v.<2%D[#3D6V^Y>hHH$dq%iV]0Ti`1i$6mWJtKRCJ,h>_(A$'@j]w$L6JH//a<#0gV;9Z+Nh`%QEw>Ra/95@-wW%XlP&3?0a.o_Y/o)v?Fbn+MLX,87'E??9Eke?]A+YYZ^]VShrP8OXn?b^A$SYHtF1VQaHXhP9'!NVW*5A+A9[u=RWuaKG,iRU-FP/&=SF=W:&.+tlMQAWcYdAI$-Js;FW+./L4?H7GrUJDXM<W[,Nw/DO!i+8>5om6RQv!@QJH`t!MC1'CVBMTifI4.M>5XJ9%i;-E_6pe7-as`*qYICV3ED?80G3![v)7a-,97$nBA?2HFZw$1gisv;+18HpgG#D9D^I^;rY(%Wl_ASN/wruSVVM7*dgQA$2$p/1o3$r6gnc)Q7Ub67=0/a,hdD5.r)#$0MNL-0W<)Nm#<J^aq^Y`?%K&/FF?TJ(YqGBZp#,>)6!9j@CNw?_6(3fP`L%=E7mwr-@:]O`siZH;^ku_0.b2dIESf&/gL9UN3d2Ab0<>e)0mvOmeBP?83;-EPNKn6$j5duh!BDE3(VtOB3Si@fPvND'jl6R'h>jh8NDqC)Vr/aqPn#=Z`0f:$VOZ=O@qhWlC4Y][sq+V,&GdC`^Rk)>aqm:avv]5FQs$':FZq%,&L/kjvGk;X(?p@,&Ne`p-<$5aSA$:K_c^i(qgI>`Y!7]T1Shd9I9J:qSV`!u/2$Ae4:ccLhM>WVF4>jJdR2Z")
      else (if block < 10 then
       "99?qp:2J=e^K'FucgG])/]9D/U_t3T9`_)`;r@`M$nher493swRGQSQ%X%RN?a8vF5pS6(b)I1'-%i@dsE%N8Hp7Eks<^:iGsn:`Umi@;D:)Yo:juNvJ.F@cC',2wEd9B-:NnBPK-._q%^o[OcBgk#.k1,?/?^.O#Dhgui,kT'2p995f2)cvZS%BoS!DNqgWXvPA<ulHNSmK8e?/$M[/e:&C%j(fDN>`?Y$VCm/$guh9&1fH9e@$W-b!MXDG!VGaNj0$>Y4utPu[NUQ#a7Y`Z3D!U.B[>pp>e$NK.`_ewf[;W!0@A<e=he9SN!_*kX6/Va$aRbqBLrK'P2L:t+wVc[k6Z2hNEP_fI@_AqFN?9i!:9Ht0C#8<@N;fXDIX'_Cqbmd?8QfQOYKs<IjaSKr]LDS]>63pP'V6&MYgS%t:J>0;;e=IPmZ3!LUA.#%RY3X'G&EbL>B?;sGHZgU]:+Lp-`[3ZH?'Rr^P0sv1bir:Zl/BR.GmfVU.[h'b&u3N2[K#3k/;/sXDifwlM1F8VZIDA%d*ln1p7s$$#r:vvLPBXi$k+(X!FYGQ+^IOW1&5'p22'q4KH[fW%Q&?a0h]v906Q$+-Oh1Y[N6a0c9!@B=SP]P%7WOK&CXLR2&.^M>/Flj^MT%EP2fYq%rN_*$dsFa7Hq&KFktkie;',B5/6n]salYqW1=nm^PAN(Eu,K/V@[`nJ.NueptlB3IPdP-Aku[N6QE1aNS6kdo@(DnAmv+t:bn&iVaPgUbm6Y+tAT[_``nT+?2KCwq6tS.aq+JS1bn$iZQd-i8.fVeXg+.AQu!Al5rfFSA[AE#6*P)f2<`];!A5f**lY<T$&u!?fAN0gg.uUAbS8#N,i=)P/u6I:D'6LU^8+^Z1Q]@3*b2rnnp,dPdc5-II'Lq>25dMjebqc4LX%tYsbqcZ)$.N^KGY^G.iv]i>Y.m;_W(S;.ttC)EXA;$#igQ?=W<kGe6>*[AZ*7j+fo]U-Vgjp>AEb5vb313T@9]v];J18s.ej?sNp7/1k*T1TTT4XY8;*-&-e`*pT9%GU>ZZFc(kCgYCWw;TGBs>o2hbf%7VNe[-(((1WMRnk>v%I#GI%^At.a;sT?SJcqhK#,G#/*873rsbJ9LKgi;(LeI<:UtKj'=)sD'EoGI%^ACk5qY8;*2SCPI^?Q?^8X=`KY2ju`wN04,NlBQ><tWwAsArorRn3EvmctvOU7I-erP/nMMb6bOevI'6MB/]P$&tNv1!dwuj#.:j_=H6mHuDB*B(I*?ID*pDo,dWW#Et*6>#"
       else "XjtGGcDSf5:W1E2(!0CLOG'!_9YK,3k#dh:M*I9BGgtIw>Ej0$/[k&[Vklr4^mjU^TTGQ1lr64_i0aTO:P+1T*1Y`3la(+GVu8;V@Ca1i),u.,a[XH1U?nf+B=>^d83;-EPa`?t<[sTW21R+-fR:SW?rq=V-`%03bRupqDAnrYd$[qU`^Rk%/wq_WsSO'+;122dUr;J@n<u,6p,mrL!aN=H>4Z(UqNK^empfXbd$gnX'F.R201GJXk?AlupJs4/fnPgRb4FX7WX!7cW3dGq9Up5tnRDVfb;*9lc?r-I.(ep4XvwAOBeLPtSW39F$N+HJSRg(^L'@A$5PCHo:1^&n.+ONGl%ibCK-3lR&/vCs)6Uq:+m;o<BEekH-qMFIQfKHi7qn]Ib_^'C`cokGgNKZcC>VVCP1*SR@;GPO9!052fAUJ#CN*JP<WHjMq?:)dNJZ>51-chBQn:71%-).EDgK0)<d3>RU6YC*>3>EDN$X@BsPbV_GZt(hc5C*Ot1Uq1ZSB$No^[oRJ*.=sE4K($/Aa<lYR,YR`d5lT;1XB;GsXYS?PGTZ;^3I6q[9;36M1`@F)QbFaZnsu5_i'R1MN%w,(b22^C0Cbc5E;k6Qkt<[=;acu2+/VXdaXl1IOnfXIX,b,(dU-S!D>L;]pX1:h_*YRqLpfL.b5A&S<3Eb5?qq%kGQ/P6aPgn8f0dVGsRoOXG?kHn%[B=rL*Q_8-!1<`l@$<_MO<tTwdFFmk7;aMF671`f-h()!RLAmRwi`^FnZnqlb,0:)]w,Q=SDu7a:kCpJR3ndb$%K&`7o)#htAlq+0s01YK]9o]$Dblq9Fp5-@`qGY+1q/P^NIN=+-+Tdw;u#Jv@C0!otiVbnIp>/)hr)NX8EI0VU1<sQ5rw&3'R@,'@$LTMw)=^P'p@qAjOL45I0]p18/>tgV$N9-+t*6Wsc*lipF2@Y#EWnPD^?G?-j8ts&tn%S?Jwih<oOOmke?hVKOTuM4s(CL2ks=PEk$e@RRoFEv`uc#;*GEA[7>A+f2R#^4Rs'EUte-Ab]N[)B9%bIW`Xp_G?=/@m(SM03GdG8oT@rlLDUKF0dkX7Lho?n;C#HhVdhh-834Q$oH',0m+7c_kav/0BC(.uMi95fZ*lZNRXtIekAY+a#CWNZgJ;vUSX`3E3D<R&!-/d-ZRvlDk:e0r=NDSjhRAlrMVq9CkO&#MS,h1^5Apv$.#B)Thd]YDX+@`4a8]iif0H]s`hINj$.so@.fC&X<<lkOqAcjU.hUe[KS)_N-mDlMS>q;[%Op$Vp"))
     else (if block < 13 then
      (if block < 12 then
       "6Q*dPT&rtLb^8maan;d8O06M=Lmd+BIQV+>t]HMf`s^vmA65rI7qSA,kFQj&LO1pNQ5#T85?._j!9N,`(5LTf3MiP_a<SEe%iGKgq%3;sm%uRaf@RaQMmUYF91U#Gttu(A>^V;DH]*V]!Q!sf[,>P'ADeF@<I5#b)neQ)]k<4O+gg@V)^l#)STv=rc>4sRm^rD+*&E,8gF!/A@FFkj#S(*=[9r.o(/&n[hgB?s*wjK07[eo+4`9SY`s^vm7lU@ApD6DtnC#!'QL*pOAX3hq<VuQ&(^WHlC!=P(1XIjk24#0bjtjTj:Q)<18[AB]mW]Qblfg_=FvBt_7[m6!eGV?bEw'@tJ#7v2C]OH%_bfUNi^wGr'v*5nhbTHRWRG99:Wd0dgdjt6L/L_tU^$blpUOt9K)=<6gO5T=N1@jG:Ep!AKjAqWcZnFNt:.N#'28GK$_O6X-R*MMeo&3bi95`f8GbV;Bt*P1t^w'KCUNR$E6rS(?Nw+t4MP[**wO,p^?Kh//r<6`^_45-brCi?gMmlMYSXpR>i`p`hfX:JSgFQ3bBc=+<o.pmi^i*;?wk41fNGfn&/8e-^ZH)F_*Ph.2HIh;d=!mgL)EErCXDg-mol)*cdt1J5nQdS9XFb:dsW#P)N8PcR@4rv.O?m^ssX8@)M$9FpV(9.k]I]Frs>Vs_5e]P3F9CV`_3#i>f-9wgFk`OUK35Xg8%Y9AQQ.gBCf3L_'mfKkd,UWZYQG961qk[fHb[Ct[``Up[0b%l:E<8&;-ct#pa1U6^lH<o3hmpH&e*:;^28k$jw.^q5+`Y4%CW`P7!S^cd,Gg9F0OTm)(@/4%>*rK*e,ftw?9lNw8O]'_O24jq?l3i$i&Ee3;!!^D2=9DL^%nl-;L#UgsNZ;>mDJj's!i3?i!j0PEgc:@90@58U1BEqbve59IphOOIk;t4!_c>>wW)!eqs-ShO4_H;'2u^/Uh+a[X]t6N(rjV9tn4fNut12pYV'FIc#X[U0e+5,YOvcs7AkYal9(sWgK3Va0I[b+g)Oa$INLBuHN^fLoIB`]r!#GKpj*;NHH.-<g==-o5MGY3:-Q%wjfs)fI&EF8,'6HpSdYpA7+AboTTqYR'].D*GSnEvBuobRbPZdG5msu$Bn]8DFOTFa`A:$NQfoc-.i=)YFL83k5S/D>XUYSa.D8]`E_IZ7]pZh3v],TgiK)5i=2?&_pr?Ab)(W(!p0UR3L[ULpsGge%7j,[%20Wok#uY!>kpI,g7jC^[eUqmd?-?K`QNn8,:(RNDR/S+@k=(AfbDw"
       else "Sf28d3@F3X[HK(YD4Xwjb3fw:q4He8m'QVjNp)5*i?:4'DUK`de<E.EM@@K3e9LqNkIbHuDT2.AFBe-eu9St@3=kB7d$ZM%e$p^vSFK%50aec7WB7=,*F!wgm06%I6otT*EY]3M[flJIK[VB^'^7)oJw5#h(s7%>P@k^R**5;5%Jk^1u/i5e7Z00ZntR7rpsDnXbgdDrt@.h^E#_CP9:oo?aS:=+:*_;K$UL<C$Q*S[sFZ42,`5ptJ4gEmqXQRIF,fOUqJh[jYRJec[dE_/AQt@0Tgh-jkNi1F[tqOt+jkpq:O-c-%2/PYCq*eeGaTM'dpRo]gGsEVAp-XE0emTr?$10_dBR;6d2;B=-=!(W[`doBH=#Goi0El<DZOs,fNEq^T9F%sYaCt=+u5tpYb!&464f;B[k-$F)I(dLEK*^qU_[_Om^cuhG)9_Ycq<:LDFg*I.]d)6,a>mis?VCRG6;;2iPT&P3+^3=nUj%$6EV265mDS_u+uR'.LI?kgtS;%>]2LNqts4_&ErgX^nj9Lha*`LpiXvR6jjsj6IY3:J&C8%:_ksUslI%eCL9@@JpR3<it/]3u8_dqIn<>07U+K9TCbtPU:TKe:;4kHN8W#@o'FDc41;h6B>fUb(qCndWjP;QkM5t2G>Xu>u4E)w38GYb4RCYW4ZU+jPKQY*KmVuJ.;A69,kWuQ^dGMfu3H.uI.H.U2*0?jX3OZOmZsZX+:2aQh.X1X=MC+j3Y9k''@S[>)0qSG->SmA%ONZ_=e#egY'9[J;rWe3f8Rhc<TCfS('C'EC*Foa'h2,(]>2P)Hj&o3&PY<`jD4_0(7.N^.g5=%VFL>er[fWm(7hY>rd>VG3OrUY&uh)lJ_1(3d#>j4X?9Hhof[D3f*ePfagX`AQ^k7=:G.r7&,>DQ%<;bwgG=ZvnalA!f996C*G2'6fl!N-F#/FA$jEWHBBeObXvq^W8<]+NAJ>9gAb2VZVhp2%(k=Z;*j9K`>itp7ZjX)5Yw,Op8*.[bk`9UZh!!0dE_6pe7-as`*qYICV3ED?80G3![v)7a+tTt+7?nA0Ji0*VrT%HhnBE7<<#3+;7AWBE,4fvuGJ4WUX[K#eGsi<V0$jN7Ig3%A=7JnV./8bE8T$jO=>;-r:diA/NSm6WbLgW-[J#!I=>hF]!XbC7^CZLXl?;>#t$TRI=SG;E;*ZVW'ImFe,sqW/4>,&8,d2/SaMFZIX0!X(sjDr+u-B/O'?=g8MmPe<V,%+GoP4N'n?bI;,X=VCP;d.ecpp+=XM@%3PX5BM#>H<j")
      else (if block < 14 then
       "F[?3qM^E!#iNQn+$Rw??I_YLRK*EI/6ET%X-dQbbcn8?pb&a,dlcX;Y4Xe9[e=58isl8<&V(NPTG!'GHTI+H+(+pleG!M+h(;^vg,3P(tK<NRlAK6oAoX=o(&<Q1Mu3R;S!w,)=kZ]3v,iJSDp_5Rm!/ln3hW_8m-[$VE&Bwat)`h&)V$-$feC_.Aj!,EvYuGeu]@4u*6#=7h&.MK8$8*O=?tvWTYYM%v9jl4V3`2BR/((*COEe4Z[nW')88]_b6YI%,^u`lD(jYSg4mvXcAPi!Af2ElosUebDC58fnu#mkAJH&ZFK*tce;>j<2TG-D'fV8v;GS;F7:G.^,NDSjgWP0s@:diO<Kj6im3_-=Nt^-5bk,uVi!@`M<BvTqKXh)u3E[HWjmQh/:T`L-V'eX]Rf(>#42'$k9D'Y%w97NNGC8!6.K'WS9@OYglAuKU86Xmtq>n>JK-!Z)4?ZdkWc,J*P'W6JkePs0g7A1[uG3_K165QgT'-_hl3?_MVMa(#j;_v8.7O=Ko1pd=)Ho%vW*5lT.bA%rJMIY[qM.H2teTD`0U)0cIkf($1/+?ND'P7;5#E,e`sH9HLm`hlOBI+Z0O.B>NC<YkX*4i+B9>@27MQfF-L?cP%QT6m#o/>rS/QYf53`2BR/ZwKS84F&>*R-GJfhX%=D.]dQ#BY9bTw<NAi,-O[=-8$EG:I@*`Y:;!nOoO.kW[&62m#_D,d0Y0OOlZu5e]l$O):)$(o+Ah:GY%tXh?rL_SZt;D_0/?eZg^4Q>75/<u(_0n)Z2<K5D5S3+L;G/7[T]UGLiFssb;2(Hrc')bPoe=PM6bSu9`i+:]]Qr_(IPX_Ej)9.1&S#J(n)C?[d#-IDj_8fr8a1iu%<*WvG`+PiSNmb??/Jk*SMYTDmMrp'jrd>*`;?Du@-5C77K)mi5_&<oF6IhkTfO>_YYu4*C,2]#f%mwB(^Y:(&rtVa?h=s`2Utf4*CnD+G&j[4kKYi<2i_bgkFSu@*9$hRV*m3&/JJBjosoL!^Qi=]9*6<Zb*s?e*'F;S:Su7GWLsc=WB$/PX.u%TvdIs4b%j?C]l0;J9i$`e'4(*2GLa-Vkbk3WUEF,59ciNscd0XcYdu0l,^JY/XHd+&@/NhDuML9TX*aAX@C.i^C=dn-u&5q?TmJc]M#kn;[1td7MgJpgH@Mn,PHu.ch&sgnOeq1eC$&<o=kIk.FQMoEqFCTHNd2fw<QCU2_t^peEb7%tR%LaQH8IK@:v0H@QJEOqviK*a+2CTvVl'M=5;K/.,Lj*Ofu^pe_K"
       else "H]l.SjVYs&E=hs3c:(X#?E!d%@n`&q+%c*6@mQ2Y!9mT]4$cbj?eW]@;?$X'*t-uIO_tI8>Pm@eEg#)7#u9BD#<1Z!NHH@?^I,T0%@HiPc;#cY<'*B2<Cu<YNSm;JgO(X4;Ev`ZMCOa?-R9CY^(.U1'm?,hG%o*XgjRoZHtjEj&`Mv:,@j%7/Q5Y;VFBd;Mh(:V:dmtaV::GR:]v)_&6<JM>hS+SWPFt(Vquqg!%VmB,,YdEjw%mIrF3rNPDCogQwIV74=G!:MtfNJ*%7HZA0w0G%I!wltM6)S!?tnqt[^nU,5>h:$$_,8O,=Bd,F(8CL?lv]tlO&f$C=/]NG'UE;MQ.`+taAT5f(e8NX?=K9_oYI4JlPS$Y@4MM^cecr/=u?%,?q3'n1(rlM/?r=+s,-_SkH+aWwcu5H%I+.?mb[@AUts.k5PUlln`Z;cc)L/#hJ'(jHoW/4G0@Te-]W7!]I-.vE3BL8?`ooQm!*XXq;7!@`q$YuW`X=-P*BcQQ<c[:tTJB0;gU8nF<uQ_qQN2h]/F$vfIOpfD_-A9RaQgl6*jX;ka>FYZ@,,OucT1U<v(FYa=1u8)Xc&BH+X'LqJtSY,D:/_$O:X2Z?]$-vL5,e^lvs:VMOEP!%_FLH3>/ZpB&7.To1PmIIiR!#a<%2Jib/&T:Mkwoe9$EnO57=5@.p-.%E3Z_7'O>d^OO)BVr,U!-&HbqP#')8t%'0*L;':6BXPH4_P#rO6&Kc4tJlat3W*IX/ip3>U5rfAcMYhD91&@W=K'^NXwh)mp)2dq[w?'=cC1(#<0s7kVlCPbi'8-ACL*Dg5C5`;rZAZp?eqXl<bY)qo%a8w*7,=&UMc]ojUXGs?@:1ODafvkYCTYvoi?%%5G2QpUDML(mw%%51_I@0<;^UG$Hl@nU[RI`&vXkk>=>'9K#['mH<L_ur6=3VU@s9eD)7Bp>t,^7n+VqB>l%?GKn.?e9kWYdJPeW:K<[=Y=F`-O3d4cD;Sb!9d&5w_QK9,cC,Qoi:KnGp%7OE%HM?3$4OIL:/W5'ZKIOF`q5Z;9)E)>NbY^',H<QEP<m+BdeB:AFUAO`FFF)_UTqZFA<U@q[c:>&[iJa]*>hJ:?6&+9)IMPNq$Y'Iql7-'24Yk)#'1D='5o&#K<T#V*XdE>p)'8s1Tn6Yd0^6Hgo#CpMs%t&eaFS!qs/<J]tj5-gqUoo3>YWBOh_7XsmJ!0E@E3;W2wadgtiAL>$;u-8%2WH$(2-_5,@)4C:GlX+,]?<Z7vF/4*Xn;')?'eNR_3rkEo3U*o$"))))
   else (if block < 23 then
    (if block < 19 then
     (if block < 17 then
      (if block < 16 then
       "1GOR&11X(n^4H*uL.L)UMp7vAr]PeB&8plgDkF^Mi^ds!OwhI#<O^TRj&6WwMAkV7MCiDIMg&H($CV?5[)cJnch2SAiK!B><(.:?RJY`IbmW=5&g'_frkAD-W](`<Fn0g@sigw(<9<YPA=hl77:U0,YG]A@g=&I7MJCF<9/fnaddRE?8*_ht5(:Vt<C8if.(E1_f.IO`t0iD;EK523^6b7H]S8IC3S0I6-X_V_-l(n?-fKI6!XSs.3(o5=i*_5EBsrFGSSp/hB4Bm/NCQ6MpGX0UpGnH%431JhDEp[nkbYiNc!)$bT6DmK=vdWoS]$';47auK8Q4oq=ALA(iZsm:SVgXc(6KP%:]O+`O`Odd3S1=?:nA)Bknsvc23G7kn^WdmgjqE%pK9D,PUDoi-e&7idk(g_;o9?6'2i3t1Hr1c8VaE=MpC:Ou&U4j-dXS`I83<bkXendUsCgP!/htM2+Fqe$HL(6hSTP0NKeh?mpQsMgdlm?$0R;-,D^oal9Dqw$U6Sf2XKw'SSLq#OJqnWsKY`oQt%HO)p*g5b4rOr^(`ST40=?UED/aZ;)o?WR;+p/Bh0h;kaDLiMs^je'_M9tT22U5D[tvu?YRH#^u*k;--q_RHu8qpApD199_SH9Al_8V1QjRRRu%sTMnIP+TRbL&PO/WGnW;Pifta#,*33SX4K20D5uPqCW;HT]i?>A)ged/DqEXo-'iQ,9ULJa&6@KTn!0hk.`IsC55K3/=l*wgA></M3dtTbuMgc?%HwK<jMov<=G=NkN>'t6cu,LR2Xkp-i+`ATV-#=KQsL;.u0<[&FhN[RK'.vV*rnk_eV)]3k(9AF*bDZ.nR-Q]%Y$ViBZwB.0@*j*;u4@;if6+MPS-`u1ZZAm,_Z6_I,H2p;V+e`fiHGH7UIC$GevN%8HY1FA1]bBG5@L6BamPbLs$!iMB.=A`4?6CC`[NFs,f#a`5Lq*6N9@:AB69i&GBG+.(^eV&WmA.3_TSpJMjV*%'+b@1%0!$3@*X7L?.MuF^+O&%8ha];ke[l!@QFe&Q^mifLQRF.achR2Qc]DPpP'j)/-v:frEosO9jjBVs]G99[eKp)CXA]R(CPcskNP[sO0D<Ek>Ks]q?od)Y:)*S?23=m7<Q,Th[:r&Dn4PM=&.IU5'=l6g^iqV++U2GL?VFF#[eSTZRU/qX_8DJ_c(=t>DRIHepWU!CU3Nl8:qD71t=qi)nI@N&>/wc(u9/K4emGS*Oep??i!%9@<Mj-%ssbZ)0d-++ju?m)0bN2IhEw;,R;V8QWsZ&"
       else "B7J5+.lr%0Z`CVi$&'/Nh;W5o+(en<5vY&Qq:!uO@![w/Gw6iR8K<U/Y*:q4rs>hSP-Ku3I'cZ3IR0:eTliiUaQ0)]iq:L5f#Fdlt+<t?p,h7>OKKWrD]`;kW%'-(-9j<kq:#?BAYDN5bkeL?A!<>[O^7Wo9%MFt3EGMi1D6<gj1/F#[?t+aQWLGwAwHLXpVOaQ8_teq_(mFw]nH:^#'Dli^_EYdc9^9^1Xs*acNb9-pWb*`R;=]>&wdgrB8K9u+6Y^Nrs@:_Q3v'UM?`eUMlG-8'%@bWDVG_K`$$_bkPEZ2u(cVZE@;g%801305md^dm?I:T.ZUU`l!m0A7Ij<bh(dP:_#@v<on<92V/^8!rojM4in7,++wV@`eABbh80VNDtU0UX*HoE7].0DT=R+Y!C1f#T;r>EFCa_io+]7=5PapTY<L@lhXUB,R%&.BZ;/%7k^>)_#UYU<TcP(qaadu6%Bfnu/kep]eNg^T]t+W!8C1dcHl!/'T*G@]L!;h7nTjb0H5u!&pKsj'I]SSJw@ntaNgiQH;MnY(fKe6e1AYs<;Iw#QYr!.&Gq^E/(p-t0&+F'Oj-!<FH<JC1l407=!ON%!gi=O2G)>j-qt+L17&Ejo66;0t%ZlEDKj^[D)$ncLe->FemI!S7YgLdFIdDCP:$gdC#:dW_EtvmfI6ISIH$njr'ts/Aj/%)?N78^:uC1cFJHeBDWQZ(Bh2Gl06XZLN/cQ931Vesef(MDJ5CvaZ:D/UjC1L9,.3dHGAksdH6bv;b%VWw./Q@t`ve;8GW@kQr2UbD!imD2uX<,>i6/.oI]3qlu3t8*<s+%n=H'XQ7IhE3Fc89+jiH<(6&PRuvFSG![W+]I$-O^D,3ND^#bF@f6p`1v2p[8_WvO*<A0R-MklOW98w+^@BoG_!A2@Vh95b*2NhpNp8Zh,>IG?3in7>X[)wK*`538m4;-Dj1!(VMQP:9-;Nd8lGSUQ/n]dM?:;tmq+Dvi6/Y3t:.G>%`cNqQ&vrV(4'F9n%kOkX)']'0?*819^$JMrnGE>ieHHTG+>9X^L-RN6!(S@(S(#1HwB?Z-OI:1qIaiSV]f06.kF2%i68v@U*]>e(Q_Qrq;]j,:iFpbWNZ!=C7SUM*OLlnQEX)T5kJ0P(5l0%6hG==XhaAdjXV-eNE[L;%@)AN(w]3K/1VXM-&@D7:G%6Ai=Dj)aQH;PT?Krwmi&pnNE[Epn-=:u()An<ME9sjV3])l=AlpCs!mdP-vbp`RjOw`:<aI?st)3ah,SYwc/>_J+s*%jI@L.Z")
      else (if block < 18 then
       "4kLY3qO5%gFB9Q]V2BW>Qct.6B=AkPVK^mL#Id&[8<6YiH?`nKW(t*X:[73+WIl,8@j'Z5L[)DBqfK>>5jIlG.4Z=JfUJZ,=8EfP89:YMe/pB`.mhYHD.OggcTdItp,AY#.RCq4GnXKk-UBwpL,F9<mD3mG+#T,w%r`>L/8j96olR^5ew[js!SQt$c6f/o%9keu&d:!%$kZw6Qi:ojg9D)*h2JdE$c3CR#caPn22C71qF]YtVKW(vX[[7]qI7DtX0:6^0@eLPQoUBgt1Cmbr31VK>kieA)9PIa$a5(2!h_TS78EY5ZdN/,PCa:B[_Zj&>KIKj7:6CCK?6uD'=PVo$5ZG-tovUnBb4sWFIb[V^LP:_5T_B;8Yoc1T5,@Q'4R;[59rq?:kInU[84ljaLf<ub%&3PD[#`*&86O2W'H=,=vJ_P!`HF+bX7F.@Ch2]qW68d'?e,o8(rFr<6hERV'Ps#A^@8)7Ew!L3'eC[Yr$b*cEf!uMRCO/(w`Zm=-Z>X0,9U@lH>;FYII]e'X3ag>4/!9P9`i>?%kK?_/a9AEVi(XE/X>I$%Ef%heppg)[&`&)pn*#O2E/UMiD*kc;tB47S.htful4(8eUYnteZ,UP!6F,7PFw9Ma6U/jv2B@MirHqCH?3)8`?Q!P+I9:7m>^^;_HI+o=1ZBBc!cS<^5^,pl/`t',Z_K$Uq4YB=Io@g4K]Eowi(t!XOw@nYe*U`/F8P8]5Q;`/GG>54CF'Q'ePN$baKG[;]uK6#b0F=b-ipR9^Sc99d&HV]j^;==$YUt^A0'(k=jo5w-hOXlLn(N:v::'_nkHXjJP`SXi&.&UlF],AnK-cZs5@cBlZ=7/c6n)nql_F(rk6*Ngu_YXOchrNu$ZV$6sh9,7LBHwc_tRr8</>8&O2pVP![b5N2TMVnw#fK[2mar)S1e*o/UMYDNLC&%v,LV=s[8:M0Un3:606O>%fV^e47Q`L+v#DG4kn5`GeKM2ZT>%eYKaPB/ops<hV%9kB>D:XMapsNtn(rN&!pmnA4Ro@pK7M4g>/,DNAB?5RB4me,L,p.q16aNP%Q[!L3lWYcks+wL!_ChKgphlAj'R5%%/i0<&Qa>VmQd7sJ)`L^':^@,<e)!ZddUNaq%9kB>oH^(`#ApEC]2pwiL@v.8VRwVIDns-@,5a_kEOS?J(42k#/(=NV<ktDl<QUEBtvmv(<JKWr04uq:$h_KMr%m&U$V4DZB?_C7Aw=-eQka]%>YlD+kVX[92Z<:_s_n%7<6J^8]1Cdi4FR,pG99<##;Q9<"
       else "3'I>$Dw^WBG&)4dV7Xbb4(^J!#B_=,l'h[*l>EM'J'OehJ'SR*K*MCK))kj_?pg3jWA3_%)Av/H7bDdg9$gQ[/_<sRl^:Ht/Zum9VKW)NQ-pNV<?G7_/LWk0Rkr?@(V8M@K-gQggc=@/_cV1[=)vt?<9m42>]drc%6ppkV6aQdXHs/t]aEawn7.oi.amqqeN;^sR;Z!N?V^*kFJ[,i+*SIf$gPccD.P6D'SO2RQ!23n2qJI;P`QQC^A0BBtgjXq-[uE4Xkj8,q#P%fP@uPMd77A+sDN>iNc/W-'1WiY/m&g>mQ@e='<ur;2iC5><0Nu2Nh;,N`Fp]40fIZmVJwf90+PN[qO^?wV@7l/81-IMgl+D![(9wh0<+O;bP6Y^I3rML)pjr<7]$neR,k^7oH^!]a?o.A>KAJFN)%mh>AS>7YGSRA7urPmIg!bAA(UlR!@FSi?evgU;K6iA<TmKq?nP;`>G])W@T(pm0IROAWqaF(6'^QXtgv)j3&Vw#sZnGpIs%0j9C77J2(&<OX:3SOD1th#M,IEI?6v@H!h_TS_7KiP,vPv,0QH42*2Ym!q&H<^B#CQScWjE!h$A59O9[R`!7FIS4D_eOOWaMH;O2HT^e4LPXB<^w,wEcZVBU/a'eFW@rePB^`pYc/1)7#.g0.'=,=aZlJlkhhB99pXX/?d('+(%.9?CHnODL2f;>SR`JD3'N+@.2'mj1<s)vKwHg@2SL*dSno]4hTF]B;A16#4uc:AX7vXIU[.IX%BGP]e+>9EUO<]j#hV_D32glmXTrnNeg94NgqKge3):t_8Uf6'Kh1(t1:iOjs?N@,aVuu)s=0)IH*^'?aWUl=%!hl@UK<]l/)JnR3n[FmuW;tlvf$>]cf8Soj3Sdf+P2r?T>^H[;K:X9#m[5kw47Pg`GsRWw3BZ329KgNofh-#S34g8k$Ro8a:ts0l^]_khV&Gig2jY)ntm_6X:XcbmA]pJ^A,S[A?>l#.m)Qh^3AM5EJsMwQ7MNwZN4@1r@`!TN#uB2WMw_LQk[b-S?SW+9?<P&INtGZ?jVG6:R[n7H,bUhrA2AEVAZZ_<I7Ba11pK.sO>eEH2!]8iO<1;:P._C0]]<3]O5/(ss7<6kKWWQFIHUe]aF>2#jvr%FAf2*-1lRk;/W.41h=s29OZmZcHga+VGVs2;%FEN^=08q.tDp/_V]7:n?R8^gA;>qU3j/q$DcC]o+p1JZGiN%#Qc<q(Ts(Q^cX6plDD3'IN@.5i)C'fpa1V(*#O-TS+SR*';E*Ngt?fK9L>P:Yah"))
     else (if block < 21 then
      (if block < 20 then
       "GqWGk]*p&FS!t35m$_^nc47voAT0M#S'$Hq<6h%M,kjh5s)^NvH7F[:<6h%]ce7;_o@bX#I4m,NJiP]+(_*wi7OX79$nhf$rj>,9cw(eiD//-f'iv8IQ9oHwqI]>`c/A)QcYV0fKJ!Fm2*L$ou3@k?iT+=_R%/Oh1+,Q;#<HU+D>:Ok9C@_p]-=)&<3^:LcZmZ>JSwO7kiR#@fF>9'ASivYg4KtaBI/o0,AgGJUBA.aP(mjbKI[uRde/)&m%/i7^%T`5s4OQE6&ZjW9RUrv7d.X#?R6OBODPX$3&+AGBM*l/@f;Pd=R.6Y=mHM:+23-wC.sRq_9NQ=]'pPu'n,!JV(+5#J+S5eP;mFDE8#)$t]H>bHIMIvQ-TH[IXMqIK1@5YK-dI/8^dge[YR]66&i%`VdLn%Q:C?A$gcHh=qU+/B`98bQ62b44,*odUP9!#Uj1s6V,#O$jbEPJ<53-RQ;XK,s5i<vs6#&VF)RBmW<O?Q?[a8VkhePu:Us`Z%-2.&Ci.9>&//XXi$VZeSL9+^Nwu_0,<nb!Y'QF,f%'I7$7e4=_3Z,8et%d7)s=MPkqIbfq4!UIgLt)T(Q_e9mfero2^/!Et^!WBrFo<!Q3_@<k2`R:*?Y5ZX!Hwa,5?Q51j/rkMc`dn?kcLj?OXTp<=ZE[F[H=&OYE#;q4fvjJe)fmVs$kFODUZ;<5k^[6<lfpV_3p&?--Qf8i7;nF[HITTIUro6s8g^8^d%75Te:n$6QV69SrRa8^(_%P%QE`AT4k.muu<P%t.t%/2M%VI:*^&4YSaeM<AuL^iMvYYlmK#gmO5[OJwJ`Yi01=:IR2H=v69R8^`ckODJLV3-)LiV@,FMJl5*SX9Rq9Rq`4D8P9D>/,El=Jt'&:K-)B!t:-KT9r:=ehr'*G-TIoUi0u^&3ZM4PXKlJg%T0?8EE@[7V<XZcs81,rNoFa$@--EoW-t($1VeuGD-?O5fYKou6Ck=8<6jJk/g65icj0`dfK;NtRhYVtsbtQgbo@QPp67/2h?U.+epu<FJatekn!'^6<%'cl0OGgT>&=_Y4bhjqU/[<GD[d`pQDp`WD-jZbb]9T%N7PeudOJMrlo5^TIi%nG]-wIB`ej?7&?JP>#Z=$rM(.UGqjW*6ODX/DNKWl(8LO?4:sN2$ABbmAJ@Q>RXslacV[XpC27#f<AD!kPd?*v(/dc[=p^kn&1h!oOCF5h**;3Bq4.fwiMWG``np-(5ALRX']9&bt^EmYi+ZI==h=HALiD'/84.fwiMR*5w`U0Xj'#LqCfdRWP"
       else "oCIL:;j(#P1;_p>9+<c8gh^Z>Q^O2'`f,ZnK;a%+#A(ki:5(`+mw:Z!((7<+7`OQaC]W6?'60[1[rrBj3'_`oX38LYn=Hc^6(-)@6(/hQJ.B@-q<'_FARGi?!3FCo(>]W-8d3HfGbGTrE#<_!QvSnGXIo#*b3RE7cle?'D?;'ORcIjQb,,`1$8>hQ#-I'?N6Y@$>wbrwF3F<KOuPar):!Qjs;A$pJXdv[BgjO:;vA'vb6%<`V'k-/X6^!U2,wQTLIn0G<9iqg1hnVFGNBg[>[`Vcl$COvRs@p[<6kK$*Nh#)1kS8Y1lFif1[YtD,ADrCSVPclVK^TGA#38Cd,c*.Iv)ch/TG(jk$gP-'h<Kt<RR4h1@5Tu>r6j$'F9;93K^&-]J^AJX89jk'thE8VK^u4_bb>lq^lg-YD&KIP(FvMOuQ7bB+9^0<u1/&LCKFdUj@f1B8`VW:8b&$'699++-9_B.+?.*OP`hY49DB!nuwVoQ[Xa82:=duUJ+[;r:hl!E_!HwStH7/F1Q+#-Kt4^*p)PoODMlTLvwc_2uCe&OBE1=;GlQ[5OY$I,5F(P!h_]:LKCX>-dpm.I%d7%L8pKK4BGcIM]rFqb9p1ZODL9Gcnftn!^P,tN,57A)wlDwkH^Hw+$:c>%2nOc&?sHhJ/XGL<6h=2jNiF7T[Im&/BD'p*OQ9;4)]blhl@oAUg6ieaj52i4()d$&baT&^T0j:i6G`Vc:9D_:ZqZvt++Pd]-BuM:i'8<Ft@#f1H#q[T)RA2loRdnu4,ZEX0[N=gMDEpX7cGrbdUoPEiR!X['c^hZRCgQ$^400WS1SJj^<V^OM_/S!b!TU.WV-[NtA/$)X>sAJ0wh'6csnb3&Vro2(4)09i)?9E!0d]/f(^3ZEbL&lT,.Qg4KU^okT0*i1reotsVY?TH-:Pq-q5KCZMIM1ovK#7i*>U.k=,v)vo:YpU6@[kh.E^eal>$7//),K/QZ%81QWS!-pw*'-pK0FfXc&'1awVK(%o#Wuv<.9>*fZ-dp4=(8IWTsr_!&JZ]k<ng3j9T.d;i8Z%^wM`Di7:/nEXBde?l6TStV7b#1g+V?_JZZU'XiI<+0iI_#P1%/*qI>[poE*R`u3Z@$9%r'EGlTQ)^``PUVmN^EkFH]VDjU;cs*iU%pUY,R.#rQ06*Nj3Ws?(&)DrivUOG`jSWa*-ojR(+M5H3jaNgK?[jttXfdCg61_Q[sg@tQ:6JdB%mJkW_rZ(fDgo_TTeS'*Rh@#%Z/.s-h$bshV<^(Pkvs+s-QrU$/I*0+08")
      else (if block < 22 then
       "KT6.(]+c?-6_uSNWj&>4#@?'L1NHk3+v/Ts^.-&Jt3+KVJYk5AK[_mYNJ:]lelGrd/,DN<)EPZ_NHlO)$*8Y$e8!S*hUi++Z$$t.g1nHiKH$aRZ0u-f9MGuG9aJ),;A'$jFOe%(olaMJ(gPqB26l6;79&bBoc0IcV005#XW5$6TgO%96)Ru1J15QU'-m5]#2<m;`1oOj-Fth>iCSg+'8;fO;^T_H&dg(4%^#>:*U$)L>wCeZ1r)'2A3bR'Am!-SW)j4b/U_d5`E'28kQ0bc)/Gw%1pSw_trFXC*]TX$[e*t/F![J6L%Q<9&k^wXo:%?XVQf5].=LA^>7:e_pOv(A<E7Xe(uJ%lQ`-QQMFu-*q!!.P%9kB=s%X^+0#2l`ddK&HORvb2skW,)EH>_!0A]j,%9kB=r<q$X^mGM)9W3rm:GS=hqK23N9c*k0!'Hh#&+9MED!sbq>q$KNC#v&BSd>US]66i9Q^O!<6BGk9&T[X^.AA>:B`-*Ht#]K-V@9*wG#$PVDvLisO7]a?U2`S02[pkAf[/]wDbnv[IV(UH%lc^=1G4$@iw`tZ`pHYYRGAQ1RL!npie#A+;]BK44NL7V!In7J6l$!OIi5<9ZbiXjQ&;5AQ:j.,S3Jf*HW9)`u):/,G,i%(!sW'8KBEf)#KBWleinXKK%<J?rI#O;_3Td-TZZ$V#<E7[VGGXF_30WhLpFZOD_?>Ch!_Y5QU4/>S+/8F8Umtf(%[rC>j5OvEn.0cn+rlqcXY`IM34IaFu?YUT4n#.8rDl/*h^1(qI%j%>L],^P8JoEK]M(OQ#wjwim2hPUbw!X;hSO)?hD(!bFXJSYRMH#7$EMED-k1PW'H/=e$hXtgrXOfKDco-q0=b;9FR/P3DmFw@5Hu,1cC0SGN'H^L1)3)4/RV7Sr$<?Lg%H/D_(Y30Rg>'0L6HOTIu2UODP5&6WSB,DbT4D$CJtZ-59?`Dmmip8`0`&VFY;_!*_IT7;K!M*U(p*Y$8[u`Z-[dgY2-`]$9Tv#:t2q#.=US!P*Yr!lE_g!I>^7ekNk'1U7(n!XF/O#/1D3^gcX6rai/7T.#4E^/V@e!p]v>'gOE'T/Fw$!Mu3DG.s+uSL;'&r_q/Tg1i2XY:0%o!U5#W!VLo(!p_o#(&l0cK.+B$swX8c!WD<YdR=n_!JvCc$1>`bMaA)o!MQ/G,X.<q!Mu8[MC4fD!TGJTMp#QF%H[_8Yq]1.6gq^=(=E<(FiWDZhWT^3*T@.ZK.!Vb%'hduk=Tme!Ptmr!LbUKPBsUUhP;/Xc<NX%"
       else "Mp#cYEWQ=i+<#`1:;w=oXXB4&Mt19HKeW8B!R;qBqSS%#ZgM5L)f+oXp=Qpg4L1c>Rq;%DqQ*h3im6_wM'q5)]'lBFf4Q8&$Q=0eF1+O9Yu3NQ!T!QA[tuWq!Wf?9N$o7d].CFSA`MllQWUVjqTFV_2ooQErf#?()!t]!ew^_w,I5BI`rl[<J]FJqI^i<VrbhWN_I#_jS*Uqe4;s7_1ZBi)(vcY2(`1iwl:!_O#T>D9EqBSbgCq3J(uPK8qOgkM,-k^!7IlZAR4]3o#p`GQMsl2_>4R+#GTI=^(:F`O-bowfpB$(j64RZ,3q)<+f*JKs^h%>#ROZDuRO<:WR5j.]&H6P2fk,2^'_DolgHV0BraMP',ePpfMuRJ9]NfU;+p5'T[5[n;$KCrXcJ+5VDZV6iC>LdoW_H^Dt&e(b%)0G2RpZ'k'Y`.8TH!b+V+/^>'X$eZYEdJv2^ArRnu^+oTB-+,[kTP;*w.!EPLLh#SG*'`QRC;;b=#?]#.BqPpA?2o`mEGaN#J3@gH_Xwr(IQ7$FV,VsA2C6%C2?[t:UVL[s@`&`tSKFZq*!k,-KEfqWAUOrfYo7f+bA$)rGmQ9X`&kd]pG6f'&sB`_CuGikC(1Mw^awP:mM3&K^1]p/O,l2'1_Df0#uc/$=u%S-0icJh)<80dj1rP<Z_#^3iqreqKV$O+Gg9t$lqSqW=-%/Zub&cMsd6Z73#k1&BR-YKe0Non$j:ZiYH?*uB2,`(Do_!WDhgI3LQv7.M5t*!p5'K>gfJ*#bSco#d^b`'c=LmX6hK!K#MbB?kSmPWQ]H1:F/gp>E?^M*]Z,Si#p3'=PcZN!Uqw`n6<rp?WUQpF.$=cBSk5lUY0[#k.q:hb'pnf*n`3K.lmYc>,Gf(E29M$2X'Tf'&:!crn06%^75@#-Qa>Muu!Cf+bRK-/wB>gG'm5f-n/mYt-OCeP$D[gBX%5r83H>o?3(wqA3v+t/;MEQk:4R!T$f=Zb6cig>Jd=LXm`[sPJmJ_HB=A,i>U;Owg.=KC^3eId<(2.(4[Zo-Xf'_a=?P37dDGMm$bDL,/C>t&&S?-Q6LN.O%=;8KoZl;W9wY;ntY:f*&/&dSMNmROGDj!SU+vf%?![NFS?s#kTqh&$FiI`wQc.:wO9,f(>?PZ8nbk'Z,i'#PvP2O6.8KrbZ=eMCkM]&G#?FMo4dvYF,6@O-%a',I2`H'e?N2<9i:rX#Pr:]14`BPHc.wN[NcQZU!0%$,Xi?QT*,Op=4pK_c*M#s@u].*9seC&,u8Z#MR$hnvuk+pI[mO")))
    else (if block < 27 then
     (if block < 25 then
      (if block < 24 then
       "&,%!jt>Tig)WqBWb/U?>`F<hng=*Bhh/QTL1ZlZ/`w[1AMFd7w*!p#9mXppEO/8)k!Pw+t'%V*g/as$k]#`=WVF8Mg%As`X_Kh-l%FTC48w7rJO*%U&cDkm5O%mvmmVs^*!VPnf2Psl`K'#g'5pN]mW'SAf,hJt6MC4*-r172+^o`Et_bJeXL5Wkqq*]AfLFL%/oL:F?O.1u$swXjLOOXBgTfQ-1Si.,d3S+0t]+C%/O<%R@puhk>_U+%OMt,Kl`79Ugr8j_Zs;$GwYg-hOe,,&XRfNw<pG=Ycf%d=]dRnZC$JMK0!Q&65pDGRd_[hPBQlwRmKHo2b_T*l]]#_ITL[G<ir83C#_Uth9OKca;]&9As[aAa_Vo<6XZ+L=PQcE]FPp0W$V)$E+M(?svku>#am7UT/%GJZ>!T$7>!QH<X!U:Xp&`>8gpG!)]KEK=MKA#P>!K&hP!VwhT$0J$DK6m&D&H5o=NmD/-8D<?'b1a2Vg/U!WmRC@7)>^ni`uFgGlt*](*;]&Kg@Ur_fJ>&8O9vT%sv;.>b[+Qgb/U#_T(<*eR7#L=s%#Sr*9*SbQjGSkgFT2(k[c?D+L8eT__a$sX@pq<]$-fiYO)H9lGJF]b[FLrkYG?1nkvjWTIYQqO!J`w,51!2&)w=Cb6!'6`8?Mt#9rVbd]RD9$g[]t$Qcjs_UYPwO4FKFqX^ZhTHXTJl:Z[eQWs]1%Gk5Go4Mqn%NaAgpABZ6AwPFnh-#:bZ[1-<+SrX&_PMBAPA'J:'!7Tresi1/`s)tAb[P.N//GZrp=Wb7K58k2._nj+isXu]k>;uj,8Sw7`ukSgMQR'ORl3@h!V0;9!PR,w?QP-T#O]>3@BRQXI/^ir#3t`d%aY8Nb7^fHo*U>W^f]+:&``i3b4`4:XP<tKnm6,Pf%dkhK/i6e*r%Y$#7dCA#eUNso'-iGb2/`n[7.>:2>VlnrmvJDt58Yib8`Je].FsegEWJ.hI'?F0-9q]Mq<@nj]8I1'`4$DSkE:(f/TY%hr-o#Rn3Gl$j6E#b3ubfSjbTdf#Xo]Ca_p!t)Q><t8O!FhGd?`Q]alGpDgTfDqEUmFTRk^qH>1+_`Iq@P.Uo)Vp&VEt4niJddmn3IfJsb$MO$M]%EF>o&>PPpb(aZXZt&14KcL]#HmSO#NDPw$L6_J$Ms^!$JLfXMq<-u`*vaB&-f!Jb;PH!pf6*t%Bg%Va!j_=[Lsa98b?(8X8p)EO;]cR_Vq<Vs&Cs,(!-CHpjJt>$L77RlJN-3o.dm?`*uU>5PB])o-q>ARR=Tg"
       else "3qriat'!ofmT)'i$I7n't87k/f.7gthOB'!ZVAto#ja<iTHlBnLbTjBqM-sY1`RMT]/[9Sf3DGwMo7+fQ],.:Mv'f:].^Z)]j@r)$R.ld#4AvRcP;f@O4=Zuctg#&1;aaAt1]jvR6]--lQAhXf'K69cte<@)WqPN$ECF9YKogomodn1$Q`@_S48&X4VI0Dmdgr@;7^K<K.!0!K3.^S$23F>`oO&E]+#P;T;DYg/[e44c$LT;p3^S^)qUJk1&dleK4E!J1BP6BdWYk9PAZL-(XgpkK6=jk-16s%#oBv.d6EQ;'&oNuqT2Fhq^PWwKdS]s^>tQu!m>t9^-v23LFIbK^G'+Tf-D4oLZA)Dt73.VKGhQ_*;Zi_#Pu_UD_):=UbQ)TUAZ#3eLvgKT?%0:PhvH[]+BrHM=(E`YKP3D^G&-1!mfVP!O<A?-Pl><-aZ.`C$O4*#-.X)7KWAaEu5^+^/^#nU1avwT4m<Qr<8X^]>T'gmiwH6Zm,<up=_^Rh_b1l!PV>8ShVUrU1`!Ts3$/Fr<%iHdcTiETfN`J$MH!ph'%NbX4`+Tdk_,``&e+ohUO17h[KwC/f5AOk[5RKU_]7Xh:LlNg'T!]hTKAJ!RbeVB%mN6b9o!`b:c'vU[u[Fqa,lZLXXL&s!%5i(#mU/#k/ieV'jrq_640O^IL`_^QLIJWi/`/[O`!<TeeB!)A^Kt$5W3^j@+?r^INRQQA5%i[>`KMXIc+ASi,R,PJI;DWUh9:WNQKrb57$Yg&1B/o#$ETe-.2V_]c%W*TG>YWweDK]1R4]Ubjbi+WBeU$6#*NPUEjrXl3[5a[(7NMkX.pPJI;DjMQs%OtLGYPfeSJ[3#S>irJA6n-OjqU(7VPgt;5)d6<>GKj>fOS1=$WdnnQ>$Q9dYi,(We/d(#P_^^<E^>KoidjU26f.AGQ*?to7DsS4L#NG.$DXuHsUbOBrU]v+rh(OYSe++hB]0M=Db9`nuh;G8UOT6ZtO7segmfZ%VhT%,'mfV3]+Vs]nA.J@]N@45VsjmLt^&P:b]e8EYq'GR!t6BbNo>o@LkPv__b3t9.L^aNuiv:C@!V/$WmqKwThllP(Z^!>6pX4fVg,C24N$?+l]0MP-oaq8XWQ##@M5_egX5pb&]'v5bVsIq9U%2G3Z/YvG[JY:oM>%/?Qf`j<rT4UI_[e(8_[qq?!QHQ&V_K:ggUhc@UblnRKfS=wnOQs-p./?=$Khvs!rI**#7e%(B%HBIrt(qKt160%f+_t<hUP@IPT@Irf(:vaf)/A'rwJmPg?X_'")
      else (if block < 26 then
       "ioVZ0mc).=g>=#;g?gHd'Df:ZrvEpqdj0*X!QJR`$/X?.pGl$D!SO8FiA'D_eD6%'sT/oik/.`fp=)7eZnD`)_]J8>g$839ljW$pl5Q_7O;%ah]#v`bgGsTwcO#*YO2o^!gC]`kg@R@%].?q>']:9&lMEX$](ZJa!TJ5PW$h6WU]7*qYpJ*2N<^Rjm/2[cr<]?gQHcCAlI/cnpEY7JX4%tof%m71t7vn>h;O63Yq42'e+aNYYpU2(TEh.w!N#aTW@,Kec:D62gIGOdiC=dTY42T-#R8B!&en!,$0LUJ$I61U_`m[W!K$l^N@275sNZI?Yj;N4hXN2YhT0#<!KpYYN[O>:Y:79ORl0*:Wwdj=')%k7AEJkW#M/T[qL:YBSh^::Q71,ZO!6=tr=Xn=#PQmtl:!:E%O1fm!opAe^G.Lv9a!QCg@Rup_U1t4gE/Rr!PS_e./LV,CEg`sOwRU>`79UJnK]fDMdm-Lf*nY-eL?@#cH>@:Ue'ulZ&,_Oj[<7T%feI53Ypb@#8Y&C$0(tj#9pj$F5ler#JwcUBv8kPPUF-`[[Fg3&vLm'WwaGGekc4qcq_sVcq`BnR5'spjcw?mTIY^LtHSZ3_<ZikT(j4Sg=_H+gGC+4!PW,aLeJJtLV83n]-t8gZl3GKVwEOVO?in7p.%F&TImQMquYunKd[0FhXPnNp;AE?]0N1/p@kK!S4;Sj`(=[,dF*duo]YUBY3-),YpTcrQn%o4*Ob83$NA??$*q)]$+ftek=%htf1KVl''>GQ$.e[>f(>61kKAhjXMu>+M8gV1j5V'8k2R*4Zc>-IgD?*Wls6v?KIuQZLc5l3'#Kp#T?fGtRI_h.YZAFgTI[7q*[8DaX=*refKd(3cnXJ?TGP#,_VpIqTD/'#!N(']U->h,Oj81%Yg*Xsf#02g*wQ=C#,`@,#d<h_r_9c_i'nn6PUi:B[N>P;[jNhK`wWe]:rFL&F1Rkrf2I6^r$[;/YpTcrLas3$*X[a5$4=3kRO>?Pqr6_5dDhw>Yd(q6l-cB_T/lE0T.-./g?MPqcAsjM_+%FfikrG!OuE3]cgKp,N:R2oc.+g2PJaR2!U;e@#6qRu#6InGo(<'1Ue:O5,etj&`C1NBisOraV#(8rasovUfK(S@ZfHY*_qOEL[`CvZcKReXcLFjot:CDKMp)VPt6#N6__9u0t;]HE'=vsmtZkH,tM5pF_H6v8ek`Nb56h&W',IS8#ddY>#HFQb#Ib<t#M/S>#P*pE$Pr`:&,N9L#NCK_#J,e<B):KH#Pv!*#PvRb"
       else "@fSUt@fw+<C!huk#inE/H.p7)HggvNgF>5EKHZ:0g>$ql!SVX2PUHDX^.DnsXuoMPdnmF5]LQ+tm7.cC)SW(CQh(mJdb'kIgC/Af_Wd@*t2=7[]*(R`g=hN,_`5siLSq9U!SwhAQhbT%t1+LQgG:lNf-)O&k2RE@p?sT^!WH(.#p_uFF9:hbF3b;BqWp0^gBKZ5^=/b]f%m6kj;3iha`dTZN@l)>_WZb._YG]=__,oP!X<NM$R4QpW@,L+-/wv2Wwej*eNgbven/H)nOIlKSMJS:Kf%^SPUkQ*)u'QO#R6[?&,)GpK@us8O<P`eN?oo5qB:eBS_E0Fk0%2vt74N!K@`[QW(lY6&GD5et6U0Xb%Xl*4<kM]p2c?qf(ZM>VcPPf&>oilt6U'jo5Hwm'_kL8o-+`'K7Ajg!Uapr$0'^,t:iwtf(DF(Zi5%6k44Cvq-Q`9+rkXg#TChj#m;X!$R1db$6m4RV'lWJlUWbOfvSpRt@&9fnkuQYo!5Q]Z71U`YUPCn^e_d0TI[+_oC[jQq[87PT=cFIQ+eJDRijLehXko/pB6-.qU$AGa$1U+h]7BuX<#:8!X8Q1$EgU_gD#mbY=.Uq]i*KjN[`o@mi(p#f&2A,qU17^Z9IX.N%KlUO=/Qh)v?p<Z7!/X]1Q(B-GBW%!VuisPd4mhn-+a=bmt$2k@?Ha,pV@c$*soiO6Rf_]C`#f]3IW?rmqUuo1a6<)C!iI#T=aJeJX9ledLc9;A-c/!md.>_KZNE'`95b#,_?9f%dtg[Q_qw*?u5FZU=Y6f%m`=W&2mi4t&H4f%7^X7/Ej@QbdpHhW!l$a!k%)U?s'YQ8ZOh'GB-68h;?f8aGLqt:Eh9f'vp&cMO<]hcfM;t0/:Tf+BCl_Z,&Ef.Xc=t[1B.i`N!J27j%k#L;2E#O_C$#e.V?haZo?h8P8OSjbb')%sD-DBbp&D:3.`tw_''3$S4h$22+&$0L8UgG>Oaok<8$ZZLmM,of0dZhAi0r[B`_lKc(kUs<Q>LAHg]Ql.(kiqW;(BcovodSt56/&IQ(b8ZVUq%&:QX;(k^O2IoK]*Vb'Vr]Gr!R>YDK?r+a_`sIoX9w%&pCTUKYSf&[Xgrw)oZN,eN'2_:T.KL'T.I(N)Zp$&$M('u$L4<WL^=f=LWGu+!Oap7[olAkh+%X2oV+K_5j/)?cH*ikfi6Hnh_h>9gGrOXk+br^')Je,!s>Ml#8Znj`_NIdZ7*C0i_OBGSLN4cT.,T<UFESE*!IoSMC7pZPV(8*qW3IOoZ8-2_Ss(/bZd+<"))
     else (if block < 29 then
      (if block < 28 then
       "XJ]4iQfMZIUum1qn/eFLe8]X0%k&[2#9#Dpt=`:w)A;$tqa_L,2VO$Sb7mop]-TAp_a&i#meY_,TBDH0rwC7oMo6&FN#K#VMmEFjqT0a=`os33]&91*M7t5o`?Qiimb69(!PT;6_XAK+pDRA(!N$lRW@-42ROvJ!YVM0kfLHCNe42Na,51.YK?:S#!P/TFb1@WqLU+;8!NnwiW@+@n^bFm![7,o_ROkEoUF`6>T.JX7S1O1Od7H?K1?Os_ZfQYbNP,Pqn5W'&')(HRT=URHb7_#EdGK`c]N0I9P^bXga]Em'Sh`Zw`m'1^k8Pm._`%::fN<_'fLB#g(&l^R8d%;g$Pr>.%1:2l$20f<#O8NXTDFO$it,r+!N&t8#6L_UkX5SpqF1XoW-?d:,iCCWgFopEne:4pa6&2<nPrTrr_L%i*$2jvH.Kv(S(NZR`sn.9f*IrQ]2jL/V_]l.(ET/C_^^dVt3]t8!Wn[2VC1=KWwwiR]Hj6#nQd=1N]/'im-TPQMQwKlPi-*hKt`*`bh;6UrRLD+kw8_w[FcTOPnRpXV?nYChaHq+lLw_)V@bw-k[$^a(r-#Jf%`;,o%BU]](i,c]OG$[X!(A*)VX08#jaSa#nwX7#Th&'$.e-dYEHEC^Jf.gM(QCa,ns)mdn]+k]14md5PEK<f&X#qtmfSq],YMHdc#JS!KKYZ$J+*-_[1#At7)Zf!p=KYZbi4[L=meI_uu,)dd39'!M01($/YCq$*s>Za#_)(VCSc5!R`O9hYqe<K>f;)UcIJj-jVn;#3P`Q`siXYj]SBf-gPXO&C.OEcQ.SqX6UPp[Cvepj'PNclquw@`CM!`(=Lc:#L]JrS&?/OO5:$empsA%*;5[lo'gdB`w.1oj7oJZ_Yg7ZMV*Y9d_0U@*VQL0LY(aKX8rEBo'V6njN&]mLV89=!lJmEk6rkap=a*wgDCXet7[T9lZ>##2&d<'%kM$N_LccWQX5dnUKdCu[OCp)]-8H]].hY0TY1USlh-(XgB*>.iR:QZf)Zl$.a0FT#eT[g`qTS(oPQsMO'e`-$MN1Pg;hP*[1asLs5K0]i(e-w&CU17#ok4'_]ksio&@-rUXKY9,9C(R2Y-N4LYE='i*B@9W%7B''B[O*$gYw1t1fb4L-*4!(]YI?LY3jbbrG!+AJ3BTg7p+7cUUj@*q3>jisGX9N4pJ/s#s<uZbo!2LVFMfn76Z+hZp_T^O(*w(q[>Qo(.ecF9:#eewnmI+tK5PW$i6[1EPF1rqd&XW^8Z3+WhA=t/Hr'M-8dkZ82@>"
       else ",9hCWE9a^G]'2?9_Z(KKS*7tLS#e=`toDshh]:q9T>@BWL_03p!MU<p]&=tsj$4!5b<$w1b4CtWZ8hXCOu2@t*pb$sDu:$>#kTAtKHHkCp>I=YLVLSYZb@J%YNZm1^s`PH]_nH,X3ZLt*:k*8$L6G>LYo(IZebtkYQ5eh/Z'<VnRnEJs;QgkZ;_Dd+O7YUL]V,4d//Z[tWEIS`vwT1_WPmi!NnM)#NDZAj'4UdMCd_MMCdFL$ik0Oo):8wh[D3smglB$]*+LjVoaJDLV%h$La-[*XMu@MqW<Ttggn?cSL_B0WPAQU][VoGK[L#%i(H@Q*$4`&#MRTqp>I_e],]0.lUZG^U+*><44a+j_Tsl@!SSQJf%lQ-X<mFMf(<#*^Eu;0!KKe)]$3`&lJjY*!P1_Unpp)YpeAD_efElMj<B=kYTEpjO<gs@gA--Uk-[e9^.(,M]hbT^il5fQKV4.t^.&_`Znhi]ZRMk>X='7^e42[5dnmv:fhe4&h+'JEfLLM'h<0N=kTMG5UWlUwp_N)!m-3ZXcq3G&dhi5dREZ#>V[:_&b0M*jL`A7e!U`QTW@*6@hFrA,M`*6#N%D?k19UZc!KoQ:!SS?.!QmNA$n,?)#9MCm#Q!-Vf%kamo/@sQb6P#ql:mQ8%LUJj!R;gjekN5t^I8n>cV@2S&[rBlN#j5[QeH*W6b#J5$/Y=j#O8$%#P-q8$.g.gB&`ns$R4??WwbGJSBi6+VuqY/o-gI@n*,`<s=/uq@(PL]$6$ldP:*agj7oA3r),P&,I47-ZmiBJNA1.=%K>TZf'PEVqXTw$X#U$or_UuU'vIp4#--vQZmU!Ai5:Ld^/Z'#n)^;$eHUmUZ/d)jq9l))ggmqbnwroZ*=iv-#JQY>#86(S#oH:X#jc;C`w-tbLTUbXY1WwG_GsJ+548G+b#r;h%G'eX!qTgDcPUBVk;^HaYTO,>g07R>Si-EUdROW!)A8>=$5/@&$22QF$I]]U$.?m%#pmUOjvokXo3#r]]hnK[Rlig'pIoRu-MFTDlPKgfYU+gVVwi/(!KM(($EE:VV'kXI/]Yt#o3lfLMCd!L+lj(M$KCLE$MrS4PM.,OG5@_7%Jn(D%dW6`%chI'&DHCws@#>UX#&8oW]V61W]T]M^.op*Lb+2DtBWP7&JiGg#,]b&#6(te#j`e8f*Aw]N)RP>)?vKa`utp-(V^m;irvk:mbw>QOZ:!`(!/V`#iJ93t4j/ZcRhF%ZaGD%KL=t3YK44.t4E,bf+ASUt6qn,^Dd['emt;>(ESr&#IZ)W")
      else (if block < 30 then
       "0$^GKhF)r1+p7T8VC0V/i8p^>XZmO@L+KRBecl27p.0<=O(RW%N/HjI%BcZ_!N$HaYQMn$YHSsi62%aarwWuHlrC[Cf+beQR)stoV:PicU;I)<U-JSw^.1''d75q4*6w(vt/QjFcMBW(!VsjWkYc9`%f`_WEOO_rYJ?S`ru?!%t4f_8roE??SFw*9aUtAUjq-hAdh(g_P.`'sYOMEJK=*aeeSprJ1U<p;_NAur!VSMU$6&+vKGcQITAKfQO?SXF(#&4dt;s7+=Me2w6OsBDo$kLNE<98eDQ9Nvdbt?$;Bg<G.2&K,$nK`tO?_9'-2)U1I,92>p2k#v2>Ve(QRD,Rdh)&fkwR6+)=Ftlk51.8jnf>59X][&cvjd!cRmH*OXJsR!Tl)E_P'jI%N=+[qSJf]3VJ(hhY`gZhXG7^_ab+,tnm[;r7e0sYPA=Kc1!NfhYW@t]Q,%6$Qf[mgHJQrrnQk=YK-be:&bg>b/0:]anu4)c4#gK@*Z;AY@uSU'E[tw!p@t5$6Fsb$/1P4b;=D%]#AkP_^L2eg=nr8f+;N)!Qog<]'vPgg.s0@%_,1$!WmV^k/1*aa#?mVZaH4mLdFW([kh84$hPPsb/T_0mHpnNrS*9KbYTo3&J@oer?wZ6ZqW4`^.M7Do12!DPT1J/,/Vl.#O^o9#HmE<YKIbibK,XBgsGA6PuAWv-//?*^E4Ta__i_mlZ$(]o1aAdNp:&rl#BkM1UdGe%^6wEKAekH;?BVPSO_2'Za+N';Av?(YTTJnZhg-gZqUf70W(=OcIbqv!Oe/`#HFOoX1pJT4g4EUpBZMc5k$<dg6Zfk-2O^)f+c<T0%-da%eqSpKEitpktnUf!Oaj9_a5-*K,U=Up9IP6(*8]nt+J%'K?4rl1[_a+b57bD]4,>k1@CH5t(^Ke'CP#s#1BP<ip?EKsCcYDSLb?G'H2dkX:m)KW]r/vSL^r*dVCFI(958;b52u9ipiHDiouq=de]C=hXb!#!TjMJ+nq,sTK]&()r)Plil^JFSMfKt(=L)Qa#Bd!iGiT8&f:c]#-O:NpB?:XeSuc]45rqHcs+.fjwidVPIUaD:=a)25i;8nX-hDit+fiX)uNfepA9pFQqC</%N<2Ak;9QOh(+W%Qr!bqmoX+>!WB^Ne4XAl(a&s?k6oB6qc.;:PI)A7X>.6U&+5?^RmgQO,IWV1hJ5ju(@L^^cHE#]qg+o>YNvv-Mpm4Vi*8RT*?Oa>mbwZMi)a&eK5??hO9mTwK1OAvLGR/1mYQ'ama1&lNaE0a1?*h:p;k2X"
       else "LbVEV!WH)Sg5&cS([Bd##ip'v#l#F[$JoOlts7L.a_q$^U+Q:dYNw2Wd)V$PrpT0:4kJh8ZaO9TSL:r)ha$o1PWI$6qPe&dV(K(jUc/PI,L4,2YLag[MH@bMf1o?CelRt,,qItm$-qXFqY#Z4ILbLQg;]mM4XL.]*@<au>qbrNVC'A9nO&Sw4XX]lM'pAWfL1GO/LXXQN@;1gj@+e^0.BeQM(,rhp-uc87OjO8U+4GCswpBN9.P?E^.<M02(WAsSi/2E#;%Pc>V1tna%C[?,VDcJLG$!nku@9(5re+6S1ia;tY)v!M`N74%5CX<P;13?'/ENIRPNDS(d,/QRlsl_*Aho]RPaf_+#R=eS2K=j-8pEvWAan&-pYb%W^0$((H>#OO#Y3FtZ&##@6'T<e5i7o4?@UNXvcm8,WgL&Ud[3s)*CV]P<?vU#X(F@Fw2gnk?=GM9h3onYt-s4)F%4lOw@/]#XCbILHskLtZp+BG<sH(lt?Ue?:'aFb?pcs010#;Pta8Xm9m:Y9LO;%]kYhW,u1_*Jkm]5i*rjJ4[t*ZQr!ugph_0#<weow")))))

def packet : Packet := ⟨page, 22311, 30845, 0x1f2328952b942a271d1c92919390120d08048e8d1a8c298b1e8a8921202688871b242225858486838f828117, 0x90a07028a0b8b890805870c888603040d06848382018581, 0xb0a8a04000689880508070986858784020382018381, 0xb04078a00890605870a888601038409020883828581⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P18

namespace W402.LongestPath.Stream.P19

private def page (block : Nat) : String :=
  (if block < 22 then
   (if block < 11 then
    (if block < 5 then
     (if block < 2 then
      (if block < 1 then
       "t$`SkG*!57q,+?Z-/^MYIqi#ViL9RV$[7YZD;g>X^$Z?9ejRn*V&Rd`41aYkicogpm2t>@$%5gpP#.VNGLC2Zqa07-R.aE-$X++qn+meMC_sN4bVlF>$d30q+_EU.nZiMIgE(tNqVnfi#+E,S+_A5uYWW0^<e+M#X['!SX1FsftprlE'EnAFn8J-viANG;L(J1Sf0*)fE:ENlZC>Wc<%FfW8!g(?D8.Zh8L4bLD:Gth+:r8:D3.hwL[u-:gpL(!sJ3Dt]uNK#Vj[5&2B%2HqZ5Ik0Cp8'e--8DN54`90e=(r+gM-ZcfNPFo>-9P>]!,80Z?L[6,5?D6<#3b8E%:o:K'*>X.,>g^=/.&0TN(:8YIL);mmC-,_Kv(:4tCi1nE#]o6D$?]uGp=Hpc$DDfOZ.SVfC:C^].kN=<^K2HGPJ*a5[s'>m&WCw>MXRp>L;EA+rga6^l9;r$V[X<#GA5lg%Q-31_&mpc5Bl5&@1^;9PP=+coi+bbvd8Rkq=/j:$;d093D]CB8aE=i,=G9g7e/#.2FO]EBXL7IH'^s9@>Z/8Oa_<:#1c0@F5](#v`ULq1l)DF36]fgKG;?aT92(lWY/,+jq>prbU1=Nrdje#Jh:AB?].m5Wj;lD[23SI]uX55JeSZVd-:dPm3V0IMwj9%2G*VA;@n8J-viA<PNm@=qNlPo^+d1Rw'd5PJl_![D`]B>hm9qhc^f.C0m<RN2I/-1WYi9j?I1P89QdvVin'>L.%*V.q6(Zf>drRm9boG8,pgpue$BwQu@n%i,+I?52fEB681:e%`nEtpP?TIWIuQ<DskiBW=XbLUmY3A.+aC0`E)oP_:d<PUMD6<#3r8E%:o?MeH,'t1VXdE@s6q&'dKVj@vpq;'%5*Xa[j;ew!'l3h>qe;%ZmhpAinqh>HPP[MCU:jk'h6U/i&)'mY[2.3f;k:Gq`mTesW<lk:7CeGnb*ng#vDoH1C5629%]Wvb3E>p8j8DnoA;jh.P^:nB+3^0mqJ*Fv^3XTmEAme8i#i^w(>ZY?K<1tjF,/K'X&T&DL2DYH+;2Ae5-6O!CtIVT9U_/Y7=8o.P^Q0.SOQSX4:K_i?A81fSm*([iD>jnQ2jT$'iiwmu2a&:<bN5+FV,mS(d'_wWOP?NQ*jMG-O)>o:5EiKA*P_mGAJr9eQou][gm?!X`/)=FTBU32W)ia=9C@OsF:T6qs:eZsC$]L#d15b5QdFJq?WBRqml,pwVH=mY2$<E[?,v'uRG<dH:<cCad93D`^K-r`;^;PF0C3+/$TvO*EA#_."
       else "j``0U8Wm'Doc8Yt5Mj_Lo$tFWoUA#?B_W!C[O!P82=c?IiFtX),Vj^*Y>+7O'B9u2=9BIROQcq.k^`Gk:Dh!qbjH?!pjotpM?uk*A6(QKa)rB5@78;V0m7g#0QY6hO6Jr:)9!&?gKh)^FM)*ieq3+-k>#&r`9DYvrJ=KCi?n3%PQGDNo+(A6dY':CM?b8L'2j(E%>YSd!g5)W%LuFsOJ>Pk70dw8(Ms44_96?!)0/E8cQ[=L=:8F_>Vv1JmjtVtJBw&vMH@<*/jbd:[aWT.sP8q6kWKRq>%bnP^R_U-c_+=;+9V2v`0qc+hOuNjI7H/ALd<Y[;&)DK<;6+9HH,vOHCugpWeR1L/+ZX=%fm@&Z2beJ)Jsci5Q#`$T!,2)[LV^qHD6HFYT-=N1.&4@07p3llB=lk:l_d5^C@VqCI*Peb-Va)R&^?XePq,EfAJWAlNIm%FGn@-013pN-F10KfqU8IK$6/CBjuj`Q?M%Hb^6'-(E/?'3LQRQOQWvoZBHYSI;P3L^Nso=s.h[H'v#r-VXut,fwjYRO6Jr:'wWIgAH>$S-6ga6+pePj1q9Um+s7q+@`=`4av?*a`5hr8Und^VP0s^NJ(V^>rXH4&s%<9WF<!DriT>Z[;mf=ui.Ajo&3'k4ibY9KdXo$MB45F83a?<X/%.ZQ1?;P0ja2]2-TMfwJ2!_CF@O;s;e)`+5nt<Qu'(HY?(Tg%LX3ZVVcutLpiWiXEELGK)Wv31!AWim(,eLC.j0ABrRi77`GaV906:HVNHpN_-.Zh^FM)*i^fa$H6U&73>BQscAFAJ]bcQOY$wg`@&Zpo#AJlv!*/m[3a6N6[#v+5<7hH3&pk5hJRvSGl=<p/1+1*gwBh;o4Qtr6B/^W0F^&MLF5Ebem`ZA]c=$>Z0EjHP8HD6%EEBg3[Cdu.V6q?--4L=8L'iJg4OVWQt*:DjjbcRE_8^S>E)r]WhJ9W@pM.bqA0C3-3SSY!^.<Pb+7..sw^o%npt_nV%!8F6)aA*=.;U@jBI9,RF2kY6lFM)*iFV>wJia3(18=N0/12L=8^X,K+)QW]&JUmmo%jF(G-:!Ak$D;wf$;$37*3#t((+;HT(<ppp/F_0-O(-%!`'wZIpl_)TPaTdjd]sAYVjVl$kKW<!.k$!,lEiKs1]Nb_XV?pr*e8kc4sPJPoJ5K)5&U(RqrTVm4Kk`l-PkG&@[T#CKlV/ik`d6A%m>PDOQcr)p]38d#4Y!dk5csRG$,dg<`%IB7.)5hQ!^D[M&J1Y.9Y?U9`r0%IW%ac/K5wb_e$i&")
      else (if block < 3 then
       "t8qj0VKWB/bDqBHt`i_J^%WKCj_]+/oM/$d.*Xo1%GYD.2X6ZJqP?1?gqu_EKwUJ]VS:iQ%sQ!1265t3ECk%^D].rkF:T_sq'?LaL8tN(@=hjjC6b(%9GORBq'jc<.T^r;4d(/+BR!;Pf?JXgK$RW_Ss>TaJD09A;rC23t@VB>VEu?*WJ]iW:,9jwk(V95qcDW]RqHsD[^1J[NFAY!XC:KrU.Y1MU4mR,ja(==_#udvu5!_fQU=ZV$XQsP@,IJO9wSDrikQ166Jms30v>_BI9F&EpmjJ1j1G;H<1^>ETLI/=e<ZiQ)W:%ZT#(<ep4Swr_wH'kH6'cs6HZ)IQb:nKN,S<]I]G=*lbw;0jRKUHlZ&84=3L,7U>`b^<iSRaeC&.ZZ41YOjn1E*4aH0@VT;a_'&#;A@fmBZF*kJc)$1Vs`U):6<R:BFgMJti#n(lK)</L^7[2j`R$<dil*'K?<e+M#YZibV#bvGQ<0=-gh9-_<gv`'w3IH6hB1H0v`#(7!;0O)E+Fq;5?$Y/VY]mlmQ@YLFR.)8,5bkRQ1AZ?sdCMBhn;/ci2P0TWn%h%IC,K^k<,S+.W;,9FFQ3:>6FkH.s@dL$C=ahaV[hZA<$Ao!HM<9HV!m2Ib8]kv(klAv]-6QQi2H]ZiHwNR,gW^(BIV+hMi.D-1tFfocM<KRpO]t:2)!tcEEI)=<apngWa^g*&Dk<G877LHQE9$ObD0EF(^vAl:CDSdXF>t#,o!.&2j6#iq!&Gu5LMJNiLP!Q3WvT_>%QbPpsZi`X9aV&$XIYLiTe^Id4Q=gDW!Q(YFq6C_2W:+i'sbmFI&^HnZfT:GSBpI(.O0`pt5L=(s`KpVBFXwE>qigGN1)+AZ!9gQo=<8fsaDiFLpu<h5pv7YZibV!Nq-gG;ewI$QW*3X9@.uD.4<3BT-i26,U06fsO/Sh!N3`XE7<4^hGvP:4Q4%(X9@@?+,dg.GZkk0!OB5IL_.$>^*Ij1eTvS_u#pD3,s*^7CHB8Ri9j)WMap5kCw=ge$mZ*tbdm8et=u?2IjsUZNg<T>]!,80Z?Lcbjpac'(Lg1f<KFK)AH+lnB'N1dE@g2q&'^IVj@wMQoE*i<BEJhb-`pb)s3M>KR%8VSu2lW3T>oe/DS0D##D+6`YgDc8ot4G+EG[u_2D`nG#j[Q-CQCQBQTVFQ0)t@?3*!9<*[SODh:)[`0/EdR(evvt67Q33XSe+O4cDWK]f:L[>8sL:&7&6cR#jmAB&LFdZ5ZkYo>2bQ/;`B&PI66:q44Q0+Ss>ia7(?a`2P@"
       else (if block < 4 then
        "#;X4k3W#v5HqVDadWUfGBBu18WmS;%BZBT&[uJ7_99%&SZ4:[G69*#Cf'M5mDbt9WAtR1sXG`_rWERbQGNF$&?ud?Ahm4niL6AEE<W%-Ra7@nk*jCpXF01:aM%Aq=DKtR&],CE6b@IA/>aj_uBA@^6?bMU$;`5$:f]R4&*3(,U*`M!F-*hnWYKdmH;pj/^:5eR,8Rg3fhCg^Bd93D`^K<HP,7eN?>eD6jBDOPA,eG]4Lb+50qg%,iaBC-SV#QGBXL@2MS-(@_L3u:.aA(&A;D_k4OSIM:3/CE<,ML,bqMm-sRSr08gC!&+/%o0_n#YMR:>;cDqg.n[mjgd/4c_Fkkc.NjYjf$TdaPM([dH]QdZ7&9#SKj%Q95U'18AoXTBstkOLjaPs]<W2C;/J><[.ulOH!]hM!r#n@p_*wFv_3j%ZlVOa5n/sL!f;W:J7[n`6&,)/&#sEb>kfZS$fhVOaW<hf.oPG_Z_C23s:Kp(w^*OAmP0,B>X(k^L$3&Yt>bb<hT,61]Nb_,eFPin.C]..:<rng87]]0Vmo00m7g#/lj1EW*L:)2DM>L;vwlq/GYe)LaVt1??p`p&sXr$-F10Jm-2(e^C@VqCI*RblZE>M-P0i6IA#j?icw4u.=BY?ID9tSar.[=2FStWb7D=+l$?'V3_5LK,$2@31c>`P*j^dS6f?Ul7Q,w+WjNg*tU7q3d'b*n`M]Qn]64r@2Umh0eYq+B107om!w@kM]6YTQKONt>aWTi2GXB??U_p:uWNXXp2ANhIG#,ajsqmQvWllTkf#V7mi*J5MA<Tc2&mB$f8v-']Nv'Xt.D6C@o%FcqN0EAsZ,)C^(Jhv+;g&X-Z^n6@BgD^o#>QR+a'@drq!GsShto+iIA,elm&=)=o)%UfFM/nUD/!!-AmdK(7[?;._)qI)n>sIrLbgjDF?doN;f2dS,*$ScXlgEOLK*3uAA6ipD33`riepa@],>6QYnceU@g8$A8,d^5*nDg[WuNU+C;*A4L$tmppN[LC5bqFL47P&ECI*R?N[vQ*&:k=Wd^kbl7*vXRk=@*2.adJem(TiY?tNN=aT#7NAtTj8(jwu&GhTgIH8&/fO^^il'sc%:(/:v@,fj&7d^1?C_[d8':aiXW;&uY];'IffM;mkgAtS/12dQ;-;)>3?Xe7g*FR&O1Zi%)#]6[Wdjm5m0`+ck+s*K$_DHXKD;;&p#Hcv9%/t^kMq46gU*sih20h0K/WnN]PX)[FRA4CH!]6lNEABp'UgO(mJ5=0GL*j`!fLL<mX_]=Is3=LkS"
        else "=4=/(;FR$5WciO`S,tACQh8t)XS@AuUL7'aOQ[$)7)%GO=:_MPl0MJMJqFIXnE8Ga&,RY0U[j:^'qGgCMc[8.AtQ9`Dq)beTY=bU<!K0&:4JoVPO_Rma+l:lg%U`f=?7TRSUZXf8@,Y?dlfe7<2_5tk8XevU&]R%oS'l(8iMW.;A(-4^2^O0%t7eNa/p56Xi=7RLRgJl^ZX:s_/jFSX(H_l-wb#9I-!<)%8EVpgU*[e^(j7Qq;/p^qZU>N:/.9;f&Zk]fY(mwI!SDh_$kX`o,8_6;N`f1RY5GEi7r)vh(`1lVgV.%Un!L%2]Y#@nt22h.d`DrT.EUb[iZLQL8Sb5+;.JQlJQSbA.-iK7R`c.XfM=PBK>7,sK5?qQP&M`]I>o0ZBJ!]HaeTIJ=k%j:4wGa<Zo$H.i.@am<JfiJqI,8:E)u@nm*XaRb&RuGnr=7dh(M!H%B]H;]]uknCheKXfje`u+C%M!<bQiW>TjGe'^n43ekw[s8AB=)IKj9i&04QW3$bkon&@-odov>.0:Nb?Mbh+pHDK@HJribf28kU#&BOa(DA$.Psf%-^SJtj^K/qOcW_sw8kL'@;3WiAPa-#gdT^.V#B=:o3[mWM0+2d7XXp7+^$3094c_-dPgqiZosa-56;LqW-1SM(B&UM#J3KdJdEDMFlhKP]9D)j(4JP1bb0%#l82/MS0m!O6)>Pr%g!n='*2tBpUro=Z^0D$>8Dp-!YYETg`O5`Z$IFB;;gaX>rH^Z;-Db-eapM)gP#Nwms`w!_+,f4oS]uHCiiwmu1#,KBF(Z?Ss-iHF4,;_)2F2uG/&pYp3]Ee+^4pfOad2HPNATET*!RP4Io-6<5'DtvmIvVa$Rs^9TK4KDC:::fj2_L8r*aY>^,9BCJ1??g0([#9H9@._HPGrr(Ts%T1/PXCUIAmeo%FsJ05ci;lB;iq2@<;c2@9=h^C@Vq1OA=M[;HreOc'Gwd1$460JMfOC9SN^'hCW+*w[`GZ'TkaU:N3A^3[/5psR-^4:fpqB(:e`JbY?#[$WjJP_u^Pthn3MS+84B:ibmf)sh[I;JQc^PkDPaac*wkWuRlVlEiKs1]Nb_XWUIb0vt;@c.dXq&'0Q8<&-I*BYM]w&EcOC(MhvRqW,nkV1fT/2#?&$@-@Ld:7pa&]6KpVkM!cPPAiJEn'/#a<*DH'07p3llCB&4[QgML^2LoD.jUouici[b@-@)edUoW7@s<6icdrKcH7cv!)O>@BasLv`>Odjq`#arD6CFHe(kf^HX4dq6piWk(:maTmEP0M5")))
     else (if block < 8 then
      (if block < 6 then
       "XvM1H#B:=.79=pFfj+qO%r`bdTJkEeGOsp9^wlE>Xs`Y[E;Om`28Qvg<i5NnlCrX#2T%V[!7*9]&)0QZY6XsDsdbWmjYCTe#OEeD/@:dl*?r8$/_BC0bq3&Zr!,D)QbEkdk><*ii,<R^F5`d4=U*EsOQS@@X99EPavU`bZ-eeZ=N$7;`$,OW&d-MjOfLV`Q_alGLGXvMC;UOuI0AtgV&S8RgL5DY+HD)MTZpE2f0MD?YVs[*?I8FrrZ%_rk<6p9V_/WhEYVSK7WAt*7,qMtkNR.PUCk'a/26aG13NNB5v//oo`;prei<$'9A7pEX?k:sCM;b&]+PvvV78NPl+f(llNw<[A)aT`0m!X9&X5%Wf4>_p.<ial;cX;bO0]Cw'jMmr#v5(o;dk'+E@g5<A?NE9pr>@#&d_=!CsffU1>Rv$I$]F!hnH(Rl#=eCg]':wn'F^eO6@-CiFa@],^Z.d=bB5YV*J;#tEJ0kHJtV#p,4,o/7#)O<,`df7aw5+eQ+redLd@!#HN,N'gAM)TG<6^qaXp5HJ2n(Na1E#4T`n]47SGj3/@LLiiwmu10eOnF(ht*s-iHN5D%c=dMK'[c3QR6W-!9V'!Y4S5Zp&07ROua>!Y@ZB,bKL_9cRiA=G0HeZO/'cO$V;77AYuNIv8#cc;w]aZ!feNk)q?pUF/6oidXvoT$IJdESu%dFcJ,RZM!l;`7Y`[($Q5J/w^wbjE2Uh;WAwl!8g^s=u^A$CcXfa$m#ePWIJt&E_v<c*Zb^6%.5^:]N874?SB10C3,mEA(99WLf-Ad<$Bv*jN'h/BAaa<wn-XAtPvONK8jlO4cDWK]f#&D8;kbi`Kr8:mm>e_iAc5rpn->UBL*;XPE*1n1XiN>IiE/(rFY$i,Hi:g^d>UO1$Iq$WcJH6r2&OL,NufW$NoY)U6U:SUQ'bQX;`N0o,>N^K;=KQ2jOXGPf`E<k9F%cUSNVLGH`8'fJ:O1cSTZ;TPBRo)%UfFM/o!iiwmu2a&:9puN`8G,tnP$JE+Hd^fa^f9$gcFM)*ieq3+-taqoUmKkD'd^gI$jBN=l;5/6aP'Z_^QmFp8EAL9pi![Kj<thaSM6ME7AtVi3f)6mIgWv;Ff^)kb/u`cDYCY$A=%,aeM%BHJOOWkBe%),q:I0U#N[vPd88,pTbb^9=6jo!N.vp]CX[2&gak_]bGMHXh>ImbN0NVu'(dMk'tOkqiJ'OYg(rs[7L$+@M.Tt0!adQYEX7F:@sQb&RU<JH0_VttcNO4EHE;LaO98KCB=1UTuU>Pd*CUMuI"
       else (if block < 7 then
        "V98#Q;VPkD9wTaYG81jsi95h!U3fUSg-!1bHFE4cIfBGbGQ_^lg[--,<m'CvNg5O/D9ZLc*tAO$U>Ltv/?^J4%RPwpU(_KHd^g>LKh1Rc`10oaA>!DTI'B@dI2N>FF*(mb5'o8W*ju7HM2?3w=4Xwq`I[eZMNF_AAtQ<q'9](dtACm>eJskkK!FodXe#k9JG&@4=k?Z8XntnmG9:Ml7cj1NdHsvV;5oG*$96)lmPK)HXq@Bsn-=/E_9`h!jNZCAog$?Usp61X0&G#AN$WJ,jNk8YnA6)]d.Jq:JDv%v9b],u3k>u@jIs@?3m0wXsp110jYA+B-9GQ1qEnrDik$hns<3'=JXtMk,t^R'FT:4,nJ8IO$q(0^gRT'rla^p<^Ad^+mSWMdE1!+iBt>,,>%;K(Xm+l#*=Y9u=Tn9Pi:6rh<p7A)5J>q1NC),Y_>j(:XZNt'<6V'u6qS,K2-5p/CU`CC$$I0rA1V-d##Yli1FH_D#'Ro(aaBv0ps1b:6kIkoJ*F*Ps227>Ge+u.8)H=eFnI-]0lvvm00=g9SwG[mLGgeMld0`T#o>&GJcu1N?G%ZN#H`iof#6r=nd8w>$vw[Ud950i7T[)f8.1J?R(%4#r9m=s1>RC$[UFCh/nKFT.Jh3^8uN.(R)DIURB3FgM$#+mW&+&.j.5lGVI89I=No#?R];n`06%M,8<2O7Y-Y<-_Q;scKSXg8'IJMsZ#[^f'Lo+Tg7!1sa)er=M@6GnJ&YG2Ya<#i+cs>t*N]28eJL+$dV>/MHJO`T>eD7bia.P5?8hm9R>EWs3]%-[=o3*GjVD^0i=>GUY*2tL?EV:AG2q<iGt-8j>G0k2qJ)bt/?^L$?M;U4*Dr6)oU_uu4beWh@=i*(-<jaU#1WBdo[[2AiU-1qo)%Stq'O`i_AD?vlBs87EEHRg_TgJs#;0UOUT+Ic^1>V8)n!GB.j2I(_<-rB`=<hr8uE.^gD[%ZA<K%,2DN&U>J<$N'Z8aA)Xw$ng_gSq*/m[7#*rn*8=@B0bb^9=6jo!NrOvmD9U)])Z*V8AN&'eX1],ER0$lKIaoPYI_1-:pXrO?mk&u6C7MM'?nd?_3jR+_igU`$e3],iM%t2HNpW2Pof:_HOFs?$sF0$om)L]g5rBK).Xsa<AFt+>_`/I8bsIHm=4YU*:i?i^m<3T^*n,Ss7oM!4BG[W`&:b)oFf>)KFIhN;sseEun`X=TuQj8+_RrVqf'.9/g!]''*K.E&k(ar)D.7rb(S#9&Os+?aWsu;m'lEiN2gE,X'dWUfGD&A[W"
        else "d6S2&ldq9A?b3P$R>EWs3].-&BGT(B'71YTlEiKs1]Nb`*T)@r;[C06cR#jmAB&LF<q*N^(lK&VKV*gB`3S+-bp*:uW(/?'Hl3rL*>4XBYMWg5q'Ob>O5C]w<PbXP*38Rr*jQH$2dlgS'31=FsR)$3hRe.2g]5msInC@FFnI-]0m*dMd<$Bv*jQY?2_bOu1#vAdh;e&&FM)*ieq3+-r$qYA+,dN_2a&9OIMt]-O^^il*A$-d6I>o>KJbitc*HwMVVp9ck/B9ZECHpaL8`-F`j&Z@':*AEDRK5='?tV(PEqf3DREJw8R=o.DAB4WZ%i-/aLCEK7`V)j?bT9[8C+M`dgc@>:5gbDLRAEo*jXpU*CeumRsO4QA8X@#sM>gJ$8ss@EoC(Qu1DcFPkDYasbG6.iiwmu2a&;?r6PJ>h@2u])*]?n@9h>h)$DH$Gc*N[bR8(n8C+h@1rnWpL9df/s3;=!Lb7(P):CIXbb^9=6jo!N-A0NUj>wWaE^X`,<)6n@&Rj&5+dm*kmV=P:g7*2SAtViEpC?dVgkD&w,KX#fg905[gf+dRl3Ik7b2bR9-a&O.b<I^u)jPOc4,btCCH2V/YFLS.Agms>tbHu3SfpwtiRg;j2=c?L$3nVsOG_wnt*i%9]fieHY++JEl#03ZUQd,vC^$lQU@b30PkDPaac*wkWs8W_lEiKs1]Nb_XW-0:0,*B5P'm500-B6u&Ss>jkM!cOK]f[OfC9mGAc_aW0J*CM5I<3ABh;o4k3_?96LclsL/g::*/m[7#*t52VK/7uOQ[7^Z!;d8MU<:Wk(=UbNmK0B?aBJm=L-j0s8hr4g/:B$IHe.2l93tlma@4`D/j4qGgrSo_=%'j56/b_%>okgL6b/IVOE4h=aJ8g1c<5''WIpDtok`w,qCZ>?+?:;S5:K>piWk(>eD7biaX[TB+NK,[4$m'cF;X#4@3VvdWUfG/XSj'cTq=h4@3VvdWUfG/Y74E><-=;./K'A8&8Ztbb^9=6jp4]V2FK3J(SC$_[M/V7qe6wS+8Bta)(^N1],G$dY':CM?b=60MVM#:G:CuRQ*knSb?]N*Xm#)F@ado@ev#MJdhOFW[%;sj*],jI5'ik^:I?G(*N-H^@:nnM9wsY1R/d'Pf$(44L;ssR_NiB@s9j;N('>%?'X2:7;(WUs'Fv6dV_CaD*aeAN;<8,9:._61rnWpKnNd%gh:_+d]scvk1@E`>iU4_9*G6e47P&ECI*QF(/7<WeBZ,G^4k!^765Zv#daS*f@mWcpUSjMP--YE57XSf"))
      else (if block < 9 then
       "<<mf@0C3-98[lXg#Y27lp@jN:0?s%2p1q]DonFCQewN,j1rns.VjVl#9q6O_0OVcrYQo3fC/veHkrYI<.f[nhd^kbl7-];@)wfpST3V_hf/'5t*Z5<PC[MLqelC%?PM9a)OQa-8Xo9]-q0sT!oj-g%^V'olM2??7AM[H)3]D.)pL=[-kuMRUc=dRQQM5%Jd^g,vr;M31YU)$d=H3W9m)AFsUrYVeYI;ZE(]`;FN1@7ci2JCSKR/]D'=YORKu7G^(:V;<O6Mh2-'i(nKR>@@%21iHoCZ0fYWN)F_M[%nmOXPlRRsIs*3=`Q(pYjr`>1Z(iGPaN8^R5*0%,iXbU+@A$mWhv>w9$TK`[=2Wk=ar!bZcPOQMh]OiaJ#]rD>DVOEJt'%CV.F5Ned.$q4n?bONYclRp3[PVT)S?4Tg8#Nkai=n$wg&10H'L:gt>-XNOnA6,h!mjpe9Zd@fR>EWs3[ibv2,)`un35a!;?U`+H46Fug4A!0kocX(53f#VEQl*hFM)*ieq3%F*EXj4H@)-ELajhH#eHL7[ru@@$;:j/PkDPaac*wd,EBl2D$+C=R5qi2S^o`q%jRYL=Rq>tY_eV&aeGJR@DVnrO2N]$-C6#8IHeYNo`8wGFp/9BDL[Fb?#wh.m*>j'T_,YaF6gT:?31ISHbXk)h@'L&BkCfTi--[R2X@M`W%Ej[$mL!f9tYoo?wmo5pa6m>ZF7%P`k]h$hQ^-M=nc5R,C'C^KsT$(U[hI]fW_5F2j8D[sR7&g3+>Ed8eYodbq(fC8S>Y_mh_HS_EF$WkF_wLAtTVO`q-61$b/:#70Kl2fDXc/,:PA/(ck@NSc^h-iGTeIi$-j7c#d)>+8>^oKw%(6?8KkYliEp(8w8W1q-F7[&3hRb6Eu@0<kaQ0'bw#SX$AF1*Lg!F#KJ'cX=?4Vo:>CW]fA-RWcWZ<mm7>_e-7u!t4p0YeBt/frHZd0VQ7r<Gp:cbpg'rE[u1u2<W1&Fj?VY!Ni>k3@T2_-$@BL9k<D)5B)2jZ2Z69*SMd8$C[YuS6b12o(*;`pmlGAYYRd3wfItvYi?Ep^?1bL!06F2.p4ACkj+u]DC.(uE>j$:ffwuff'6[?%6I&PBRMH5dqW7FVPpU`Kk$[MP#4c-PFUvcR*E3<h>$aw7'dtm-5PYkIS,un20$F6cewOECQ7t'IQg,#>&D0Q&e'k!POQQ^C)E(oQT69H1Ua!9-?'-s>l/(?wn!7VrLKaqt%+nlH!`gk<c&b$Li?d<<bV]frmf)(n&/hK'0fD8IAXPW:G3Iv."
       else (if block < 10 then
        "J:/RuSMdFiF/eD@c#d)jTGflU8Ms=v(*>EOAtV]R;mS!vb5YP]1:_P,W:/lZ$U(GFXF=L6T?)(T^RDwAIwIggs*,I1>QfZ#F)GGZS__e!EbNm`e>@Oi1a+V/chN^@f)_UD?iu0Cgo;Ig5PBJ`)v&LQ][VE>E=!L@Ctr!DSM92Q*jN!HmoQR2-]*iA*4*LE2boOjB:l1P+B3QBCWP^*I;K50&w^A.3kb#gfe_R]72OR2,T/pjHagif2))2;:mM.bFwUdNIWUuSsGMr^&wv/>smVIBUaR0pVXfUt0tD0t+wCg,I'_b(fE>uvkrhY&1v:LFB05?e+d]al(t_9K6lDuIbq.Bvg&3!BGCr/5;gS33+F-gB?s4D5n)JX7pUae<<X9-*k=Q<wE_#Iu>'*4!TP>O55vff&d&G$.ib[.XOU42#n$h5mXg9=]28W1UYOtG_Gc?]H):Z)+CeWMs$G[1_brvoX'0&P(1a8T9b182Ga<ihZ/MkkSGlQF-rn^oP1v<WCreRqOFwUcFPpC((V):)')RX[M9v]J'3JZc#^]Ni*gutaKiUDVqm)E]c#I:?b#KfBhJ5OQJTWDT9L#8Jf5SA8uPMD][RJsI9V4=5urs&s;f!U/hPf1>-1v:@)3$9kN&d]_'EC6p/*4*KpKLDn#/[ao/`1M(O`n;:mff,^`5PBJ`9n;m7K=qk^MSKT5ibC-CFlKvg)OCjem;uKk_<U>$$Fvu,k'k'q5vg<*d2q7V-'H1B#bpQn/$i6n:u_?]j;A(/qDogJHvVW/9ekP&74WQ+LKA^cp1Tm$SWQmE=b/DmgDMgTK,F)YY_Ki?DWqJbGPoCj?'V/TRcw,(_P*K8krn=IKq//]Y3wpB!=FMTGP^o3mf-RAo;F1&_Zr%?DXeIwC_D5,Re9+?2Y#eVbhEKS%FaV0dLS/`DYTBgj#,l8<bm82.en<[@C6Ne<@Fn3oU&$A1*)lZYU?$9XALJ3pqr3if`&Ks)sq*%4r>SE&nArcEf>rBI6__uh#IC7ks/B#PahiHff:*'8w-7s_&@[ZHwkgppUq;bW1G$A7f7MEapH8.#&kK[=V1Pwjb?3v#4M`6q)BuOsIi`PZ*J/m@%+Cbh=8j^pHfY<9p+jrYr;;8mgk#ND<$Y.^F$`0Jm(9(L'vh+sil41eF$Y]?%Kk?ZB80+gV+Rhnf#4l=PVCql@3]b+/KtL&CR>?`%i9Zm>fd^V?gw2?HY(8717_@i`Eb3Go6Tjm^1KqRr9nbh8EYT#XlB<r]R=dlA0HQa=.`/WN.4<I4]+HOF:=Q"
        else "I/SX)C[^QaDUA0KI(GjT9p+jkW&Ol1`+9hir!VOsC_AjCml^?L^&N,-0[;QTYc5X-e0oO-egXEaGgDJ,8]MBGLua%m;9ISaVR5Rq/@@O/m>v226%qZ%c0g=JNU>bQX5obvfF9o7_]&lg<Q#/%537_8W^.w?u(3vsDUDMkUoRB/'d^rqldq9Xne@/HPQGCSNaNYZM$?LAKfC;-M`3*WIh+4@J7UG?sSt5I?bT9[8C+h>BKT_l2DLm<3[uHD(-UPWD%t`GH4Tu5C@XO&7d.]gFM/o!iiwmu0W@oU)?iSkae@FgL#jI#@[mRdRh&+,1$'F/lVV+3E$L^P?bMU$?,;KX*3=`Q0uu5[l6l_7RJrP;>MhEacM+tFBjumwF+AYf;Y_2#iI=M7gBw6^$,]FKqT89X#o1rB?B]S5G?'*k.BRX^cR#oBXPV-,RvSGlg*b@4q_,etM&!;(r^*6U&sXr$-F10LWX16JAB&LH;S(!#jZ;v*UZ5`A1BmX>7cj4uP4COgTMSQOSC%7JYZ%sgtlM?dp5-5D3!JoVIk*s'aaKZYn#L,[]7lXMsL)^7CZIpcZhpG'aTAF,a0SC3)0u*jMW*hktIwO+aqDFYJR$e9lD,FK*3.s13[u0?lv8MYU(R:0EQ*ldlCB&4[QgML^1Yt2u(ccQcR#jmAB&LF<wXwu+U%j)Y>q%0L)7>/u,Urdet_/mHR=Io.0Y5neuIKLog@0Eh8JbWBV62pIdRtC`$,Xb+f%[dOQdHc_D@@KeDJ=X^7mtWd^fmO?4eA$X+_E;;4fWQl#03ZUQd-B.<U!d,++#t+bc9A2=c?L$3n`rBH?Rw&o1q8`d=ph*jW(C7%J^6KuQ-o]<4O(-TH>s;Fe,^18SeQ-rFvHrK3u#ieC[si8XQf4NL$>SnCY4!P[_I<adf'G*9.mAmX=v;GPO:$<h!>QAleBYAY;ui`bma>?<Q&5CQrBM2?1pCBHa+AtT?tK*;9=_bknf3#36V!IfhLJh[ePF_jB$mDEe@Ihf7tIlA?+0.pU8)Hp^#:wm=P?2;:I5;-?Hog9q#@dk4jEA4]>JBh/HBYM]w&EcO@CX4#@U4qD23w<:/',(VKaiOOr]`:AOF*84cTCLi;=coqiU`hJv@>SsOAt/DV+^:*fMZZ,KAtU37>>ATaJLfC%YW^Ko2AwC-`'09oDABuW2F3%nt/te%5bp.fUX_&;062&vJ!!wmp%TK^$(V5iQpE,f=:AOfL#oCslZ>v+p`Eqh_8R+%N!&ag<`%Hp995+A1:7pGj8-=,;8YaK2+)UY"))))
    else (if block < 16 then
     (if block < 13 then
      (if block < 12 then
       "4leTG*t*@SY^B'5^#MAIeIW`G4=qgOBkCrd13K5f#1i!g'@g]o]7a];%?+$#id5/Da^=Hq:rl_K0?n*n]7a_r%@U#1id5/Dav5;`:rl_uk&)h]^)0SXWvTkZp4)Xj`C>6s#j)PY&1oRp/Pf9eF4C=$kk40R.Ir@E`V<wUH@cDLHX=@g<`q%nM'<LbX&eH6,8$)Y^hFFM3.)P//gpHTjKW_vW+kGc0TwCnR<7Q#PbCd:-.a*=DRJ`:*3'j]]SiS@@%teC;$)O[lM;ZnNe4nA9YS`M$-0PY*?@v/;wB4qm<629.JRL`&1MRDB1Hmi4r/6@'>/;?8A9]..5Sgj:!X+Cma9LK`*ZvaeCotu]-)+4;?jNY7UYD6)mgYaq=L+Z35Qj;put70;pgIm?XW/52E'>]GM;>%2F2uBR7-AO0'?wH'D/+$a'kMgEAKY-L1'Lq8m$m%_j5!(0Rqrt7dMtVTjt,N_Zf#k,ks5UQ<1YR1c>`P*jVpOC[dIR*4*R'#PNroXv0dNbq->CWYBes,j1q.UkSn]g4c,-^&v+3n9^0bcCph>a,1LomX/=Qj._6BS[wErQ&ILY,Pk>Sfj]ocXLv-ZQ;OADfG]mfl)p.lj[[eDY<1A(C17usa3V)p3rO1.@1q,3lCYtAcM+pU(Vcqv6jo.J/iDJv1993KT+)/F$,'lSJXA#MG^P3o1]Nb_lwUhm?vJ^Tf=_INFt4^.^-I)ODU6dLLvUp>k,]A%+_EU.`6eGJj.0CqseLweERS^I03L$l0utmRZ8/jiQibp[DQ5@8jc_JBKlWb]dW*[Q3^5cT7N0Q$)v7=f5<p/hEBU1iVS[`Oh?58::_)Itk5p,YD#3Jv3VV.SD[+m**=YK3_.1tTt08s>2Evrw^1buONo^Cv*n:mQD<eiV3!K'#MFe.':[I>6b$?o0EAKY-VFPJrZDjd`3VUj2Y<q^Y:+[c>T-FbE6=d;A70wdFlhZMd0cg>$nT6p,mwK6.L>tp]g4B2@]GDI[?pw9hUpk_),!:sW,oZwRo#bm`eOiBGS-Mu=n+&6@qRIbG`;F`Lr?Csl(m$)2*0I4%C#D,W$]Xqa8,r*iaBDgla6Cu$$&<ilF(FrP_HeMiQHDkI&g^eYn.s14.'6g=&_sCl':%N8jAG7vn,w2vHBs:FY<UWj132,l@DDX_T`UG.5Fu_iaC'Pw/f::43]hDMh<)'EGIN&FOZea/adeIdkH65#mlQ(?M4R36XAL^kBkCrd1#ssT2B3?5VU]BfpAJP-09jtTX#wv.XkNl4YS4tS(vht)"
       else "Mi.E=qwmTd7FX6&dBEC;)WaWLjY2$/&Ufb$PXg:b-.mtO97phTdWUfG!,QKW8WV50@MvmdJ:eKA!CkGV*eD_/:f/?#Ame8i#i^uR,n0c`'h91-mVvi#.Ua3eLvKN:Ua<*UF.;FfPW!a>D3#9q2Evrw^2TX'CBP9?kAG<<LvKN:UQ4g)8ufD`<o$QUkN5mc-)2iagD$d/BjumwF+Z3,ed)U,=jYnMhh5n_lAIMIcM+la2ou=@6jo/!>?LbbovCSN[wPJ,s.B/<aLC4gI:M_#jpllgZ^>u_2EvpO>r1Ef0>;C.]uYnW%7J>0c0;,O^mZ^pVjsD%BgqttEA<2NSBXArcI>X01rnWpKp&$o/*QbBI:E`#/9g-QrNH(*j._67rJVct.P.:T.Te83=9oT+4_R?1t5Vm,]6=w1S?h%Lia7'HIH[LwHP(r:p'luv,VFQn=KFMD/?i6Y0S:JgXi32HfRQ/'s0)dOLX;,MZeRuXaSs$JcE(VC&VsJbh8hGI5sPqPX(1>ZE>H$2%_th)`%$#RVWwbYeP80H]lr.ZZNRp`Yd4+SXhk7+$MCUgHPlNN]gIF@ZLMl2ot*5kpO6@MjLJCWXufPnoBO/VfHhXAC)bOtV(OEvaZ:^LZLMm^loF*Bh*NN+KsfML&7G&$X-[7pRC]gtac*wlS<Wif8(6J+TUul(LvUK[@(:5]:fToKAme8i#i^uRg'*<PQH;qL8%rtENe44(9YS`Z&Een#L/m'4/3CNWE=gsoN*.%)K]f(`9_sNjAl&UbpPeRj/9@DRM&0(,T,rJcY'*`<I$KG&BFl!@PYA&U-C%Ud`9YiS_fA6Deq3.X)7'//-O^)+0^X+r1)r2Il2Po0#[Y+bcIN);1rnWpKp&#7fg@H?g[Kn$`mG;TIGJgwZNn]HP#p.n1gp]JdCdCC/@Dw0WRq^<o4Lph*A$-gbDa]?D!iV,3^-];q*R$Msp`@YaDtEinm+Y]kPUO:R5(sB011Ov)MiRMA]`WKEjH=kD[M8I!ZjeEh;NWB1d)uu9v>.bmQ(VloueAMCnCb2pEV8XQTVMbWT*[=TqCESV7W>CB4'Wli9;5/+;9.@f8nL[eB[n8,^MLE^/j(1n2_u8Tk*;;?Kam5G0PRr??TZvq8X/`^l),iIjEV/'q%>d`:<v&?Q44TZD59ffS,9eU*Q#c@!i[LBsc@5]^4IjY3TO6j]d%4+f#HgtFf`_mI5fRMXs:/sTEq_h7ARK4'A^93o(h;M]Qe+_a1'/I1K#IkX'*oWd@efXLa9i6K18-gh4Jdh*Q?r")
      else (if block < 14 then
       "4b@igE9C5jjNa4j$Im9tK)og7:S!72q[OiL_C__/,Th)<nY=OVP8jLFr>l%maJj-uR]A`2i5S(UM-hg&'HOl*X&Gt%I(K5o!=VGW,8$:N0si0.Lw7C8]2!cDVOHI[dXNu]k[vK3M?L1vISsU7^=_=K#^>KK9Na=`R`#hOBhw^8Bi&2e3]6i(NJmMw1T?,G$&F^JZ@<tkN/M]AUveEuGo:=,<7!99P.)r#.>^cW3]&-]eIwDI2&ks(3X$,oZ4R^h3DsD8k`PhGa6CtjN(q&+N*u.N^n`EA8_EL%E*d>1>N!,v5B'uep$j,cR0!A21&EoBrr>PD2?X%v;33b/iq#/KS,tEG:0jp>%A?YNItUr%a:#K#/vPQsk(^;c6tQ6^pd5MO<uF;G%BjcEGZrh%.56b4lbbQYHJ5C4=<Mc1h2R:?/-5FjsXHAL>D'^T$ak.&XQs[l!aXI,=CfE(RXUU0_lwS&.)!6FjjfD9(Ki^[f_@.pUp:>FCd]a3]Y%0.)N`%TWejtZ83hWUm$%<h1%sHZfTT9M8hUWwB7LW3>sVnU)EvlA@TlV8tI-9dA8Ig;HQLjUi:'1V@%q2T_F4aV/R-Lv;SLqqpNMFU>J]OQ%K'>M=m1f)hO>^uT_XgXdJw5+;SLqVGN:le4VFNHrKiuK`n@o%o=-1'.fi/o_%VcK=-)N4Ia?-H1v:8Rf/du[BkD84:,9k!@C]EoXS$`ZGh4jc#6vo3a#eb6g#fP>AfjOZ#imRNF_Xwir!VZRdK0!^)MK[RD[;(?5J3nL>s]+XD<4S1lD&5oOIEl5lw4NNSN_Xs$,]C^/&a9IDH%=g_7oKk0g[hB6sTAC/tNk,=l?4UV6h2Y`,@X<(!tq![ou54=$l:dZ%RU_'pvNeDon%jCOu<fL8Cd*9vl5_@jNV[[V4tj7LD4rWqGEPi)iL@tQ8qof)&nYXQQ:-Ni5:@I3(%]7WG@((^7BKpQAdAIM$IpX;/_%JPaH(IhE7E(s:?Lkl[+,iB&lZC4o-@Z_q+JojTt,2X?uB>,,w^YqB#3`E<bEp'<M!NgclaG`5ITZi40PIg133^P4`^)M7LSfA:[PBW5o%Z9>qv`>UNgpVJbJ^*ST+)eiVcjSUaqeQW!%frCV*&(OtRZ[K!Ynb%Ev008Fd@%O8T57s))1i>rKIv(Ltoi>Qj<v!tlH[02+TUkCugauH928UcLSD@3#O/0FNIg0J^oABSlrLk;=QQbv8HhlfI_Pj(&2Y=_6K+.dmm@g-RP*5/C3mEj?pYl0-$S.3(oY14&ac^*M/'uv'"
       else (if block < 15 then
        "1@u33?S]KJEk^Z2pQt=F:CQ-gT2GS)nkvJtg<(UEi]Ovg:[o'-$h6kr_ovm`2(po=J/>/!JgaHa(+BbXDPPj^**,7v&o)+%OIhJhRu[jt4v,:$+n!0#eNie7n*FgJ#ZhdVp2dt66c*hX^JbXq3^Z/ZU)YP=bF-TS?r*-J9/JMgACdUIWfjt>Dp%?&=VoMDa,3eW1>-!*NJX_a-N4Ah%/wiVH#Xf7VtolF!a:J0fP7@'fp$NAfOe*$j0#EGB1MPGV1D3,RK#d<?2`fbh^]_UIRlq&1][9EiOcbb-Qen<5+aR^$%G?*A!<*jkdS5)cT-1d=:tSt`-TXg5+a.1P(oFFJldkm[<AK)N6wHOfVd;Xluc*gU:NPO#^14_#OoiN;i!r;)Kp]dU[*$HgX*!5>(WdO=5BV%YbiCsH,j@d2PtQLYE)g9A:CJ?B!=j#nc4iHV04(HAwFB=Nc5T/KPG(8V/)*L_/G,WLAjhJ`K=USBU#7_Oc[7K3PSaDhRDErmu.*e#+E'W1-nHj+F4gX8POYZ_fP&-.l;brG/-_(1d)d#7$Y'-7.<dHA.;j:(+MCGb9qc-n/]@rD>O&nOl#]5XE.S+na9,BOl&1::9__BVsSo*2G)PFitDc.F;v+57DBOTS9w@ZroJvw%D&Y<=5QbS,@m2`&8SllXboZC9$cd_2VTk:gmwoSP/Xg;TnDU>R:'5[9DIA@-iHq9Wv_dU).8t=et29L]a^qVZLw%8Yr:?Kl*M9E_SFdZO*I]9>S:o:/Z3!->vut=2vw^hHJQ]NiVn]i<]@BZ[/cVZa55^vE%;F[MS0YPi+LRIH;:Q^q-2RkY_2Aj<RQ*A=24pAr:b/WXjZj]:ZwB;;k<P)hlvm-.m[,5=*Rh==k5,8Rv69YEKI=k5<<D0c*&Y.K>oB7S3$]-2j>h[3.)d<9:')+=]_J:B'W'vZm%M9Ob2s6WdH]bF!5mTcrRM2IZ13<P#lY^m]1jH4m.XEXW4Ajc08cMT2GS)nqc77g<(UEi]Ovg:%7k*IN]c8h=@7Oc=j8KD53p-nm_NGs;Jit-XRI21A^VFM+#(k@d^ju@_rmM/?R0vKk31RpoYj.,rv*]<oZ@!ng'7&#>r9`o1Urj?ttq.?<]V&N$#ltIR#?pZ*p_Q0$5ldVTjW]-`UQf-)a7c2n<A'$X=<N0Xw0VE%qw*<`A6khivBhiUKs?l5pIw&@Inmg:.7r*DEV1c!erQtp`(b:o^5U,#FU!=CHJ@YFq6@HoUVqA#*NB2=8hQ!8=[E&HYYTZ(g6=pcn>-h1I;q"
        else "?CnR:R4p!CO,3'^Z/Y<wi9cK);Ga]r=BitEl8CHtYnwsQ>PPK@c8kBKh5gMo7aIllbvk]7)5_u;#@QpW&.B)/^r#%7Juec(pV]`aee4n'j)NB$aHE3KbIe`_A6.w?[I>oaaJauuBfoe&S#lHMUYXU7eLo;,_9g4E=b,a8,oJb)QB9Y[+?:I$/#Q:d]<Viig#p(n]9X22,:wSScT%8V1wU0Z5daw0l>95Xh,V!Ka-@QfbZV*1V`-64kNc5b3,s*a%<EEgRSe`K#kKD-i.u2tP=^o>fd_1Oe2:[PFn_3C^fGJJ0@kmCD^/D)p3i^c*h2sog,0eFXGRVJQeGUc:%tR@XN^.4_>mjwU'':p0o#7.IFQ*psP36e&`s/[(;[%GXYM6&aHvmuG'ebhtg];'U6,n0;2I@qJFpeMps;i(NGYUXq_0ug>4!5tddid=lCVosQuU'1GL13e9e]JXPSNm]8TM]WgSA-hOWl[M6j97OA_M#$Ve9O<hfa+dDoNm3J#Yn$-n+5%HnPTR[W''/3oPO$7vHA]&8m1TS0e5r1T1j=8&dq8,_/Rw[7*j1BF7ra22k=P!*M=skT.)Os%b&*9aZuq1W@#5aa=G07aXB#J*Hvwk0tW]OwKT1PWqs_7TR)[!1fWr4uOeTJ$)0kCw^6NWQC8m2Evrv-_'=]lB%0gO6T%/-*/l_[8EvRgbJ#'O$Ovlpj24m8[:YlPeMGmY#Zh9O<N]O+V,qd8ddb]^uYK(eRh#W+@.7@:J=k`t'b>tsbtiA[O>S'(3Lmd4),5NSmR,)PU#7v*J68(0@jJ_mQp-$CF*F6J]_e@eRo#3QIR8@Hr^.v/n%ZDla55N_$5rLHrdpb[VDD?5`fiPr6w3fRLA=$8MahSJhtD]'(AobKw+0%HDKwW1h#kg7f)<6CU3*2%FF]KD</s@i+RIueY`n5DSi*U-P+;=bjR`HQFC[<?7+-mfkH<P`YgB`2Evsm$1A)i#&e8U&@d[E&:gfsi9[7_s.W?Z5dUt``>9%UMUpGe,M]N+XDmL[.Y9?F-r*e_<f'S)bBO8#'dH,tGYMFK*O0a`n<ZnA4%>YVMYWB(4?3QOo;cW0dS%g36);r7VDh?np'^Bq@Gcu+5f:JDLVWBmlrcb`71nTR/i%tRmGbZB=hE7IstGhK2@U).l<Em)D5?VDmM$6)hwUPNlvf3Z,I[1SL*8deq15DiXs,cF-=7Ln/m#,piAJJn*k7$/HcAK@VI)U$W`'j)]:INo1u9v7T<^FT/s1RW7G>RW!b1?lfl+e7#&Hw&Qi.)8")))
     else (if block < 19 then
      (if block < 17 then
       "&Cv-ILgl[h;8=dvc:j>X?W)?SqUs^,=dX(f6B<%@s0/,/$pQ1Y=48$+p)nml/2n)1?we0e@]^aa[=`:Pn-_OfA@[iESZZ]F,7j$h2Evh`%n)iXDo(><HsGS#1($KsbcQNILHNsfcc?ZECa'MPM;h2kZ@lpMo==w_g%^LNr/=Q&F<GU#.S,,!!e&Q4WQe8_d]sH1N%0?VeS*L@M$ISihclw*24,jiovKmY**F/dK2#^OPC#qrZIh7G7vHA`SQKK3&11/L3NJH,?5:TH305K1;+G3%:<_dou(dhbTT,lcTOD1_nsH^rP_cRAVG(K*Ken@&!AT9XQQ>0);GD>35HM'i]YJLc[7*j1BF7ra22k=NKDGa3Si/#&J&Of@*>h@i**F/dK2#-@pEo'5bcQNI*`n:(`g-9>@ST%uAr`XjOcoO8j1X:o[eYsEA%m**-ugO^sM971ovQvSm_Qw/*Zns0s:d,:R3Z4l%2I$35)(NCtVR4Ym%[m9eSGu_a9u6Ii3H-M[b?Q&lA%f[5L%&4>;(/eDlr>jM4[VNsflF+(@4Yb.`fNMl^)bpQtFQ^=CC_PC:f/L]SW+ZX/]noY3&D?A5C=k.E#7_VXQjVrY6T[kd^2n#7=(&TnWR;R,2NwOi18a7ed-6d3dHO^iP)OUshcoB?_RY,h!44d6I`n6mD0V).d#:nNXTjUDgKZIH<nP+fEA',@_65%T4#O7^[okW;5o=qZ/r.bFs7rle<P1K$i;mkO($fFC9(eK7$^4NKZOEYg'];]an]GO*9a?<#FWj?>Otd7.J;[W_oo;.6kdH=q=0%**F/a.m(L<6qM$1c[(UIKW/P+To!;LL2k*U^$]`I]aERPu6i;X0VvL>/oM^UstQH_?PttO?XFg?hn@L)RRkmRhsUo)1Tqqn,d:d'K6*W@ek&H(`1Q/2L%2WJ22k=P!*C,mkR.vHO6Joq&/bqt00>a'FQG/Q2,`,+d6m*X:mH`gS&BTNLoSgMr+.]o[V5v)@RkaqhlO9*fvXO>[iURPd_k2EINu57#ewig1_Z^ua&CE>AM4o:#MiHudQY.vG4Gd<af,rw8$AgjTo[@t%4GYD1PgF;+0nHR(`lLLaT1H-c8og.,@h=+%MnZ@nF<c<Cs<_7o-?3Fp(!rXb+*5KDtM&TZsVv61sJ[#C,PwPFtqR<L5]5?d`;vH=UXE4$Y`asai[/+iS?fjr*t[uECs@%g@o033Q1b/p(&QL2<8=w[5S'w?K6jT[kCkhg(-l_Blm?8D+-/wdjJMip((`XJ*DCD5KV]1$dK_T"
       else (if block < 18 then
        "ad:<l*F9sJ5G1Nh4[AaV;P[u9tkXHCLZgJMF()w6)fp8.W>kabe`?0^+8wF@.^]kk'>%o7_`uBRsS_Ef:CftYf[>99SAe36m)i-u7Z<EIN?wa&;HhXFT(Os[Zf7JBC;?+@IS*3)-G9oD4/4g&ac]Ck+-8&T/C#Jn&3it.k74&tA#Lf@!28KLD[a^532CjQ[VvTJ.BLgd)-gn0[AK*1lFHr39WUw1$VW51I'F)EMH_@Q&,YC.:Zk9TWJCj/.#9QBK>lI$&6,-%%I#5gdrbVtnGK?=2=lS?(Tkvu4C?9w39g^#O2?f/)3NO_=SFdkO?YNkLkqv[/c<TF,;9*2dLk)eh1^8n>i]nkn-^iSNL<fh;'8fY:[DN7%.vO7fer*-Tr)4BD/!Hg^*wK8(s:u[)3fQoQ`3%q8N'ZnP@gR8EQ?hM]P(-ZT&kMbkVn3$;/9S@M6aP[ac#ooT'hs#q_0K;8C+&0Ame85tU=grcG.'^QFCUpcfD;0!BP9oqL.`[b056Dp@Up1Z2!1R9lEQoTq=FZ>jp,%4%OjDL,45gBf&:-,jr!bq942[p(4T9FPZ+Q,7t(?q9m@7kCvoi%&TJhaB772kR3?%>ol82^;4fHTqTX&6NpK.I.=K:K+p_AFw$Z`TE.-beU1n;p[`_os2dE$p[a<lkTV4H,_Y=k;cwmtqB<TFH9K#U6KE7Pq<C?cU?$HH2RcEP8]gwh!-C@G.>JC&L/&/:8>net`r!nLW>g2Wj?-]TeHdhH_?B7aoR9512pNf;4@@vPfVB@&KnX2]2j>hFTE&RvMij+U8PNZ!'Lnn6ZT+cfJIQ3Y>:v7Dds?Q@ZQ!-:_$RBMTr*&P%4okeeJISqQ9neWNW5cQ-)sj%gBfI9O6@QHUT+IA.fPmp[./K<q_0K;86;dO**F/dK1n%nE2)dw,pYk?IC2YQ;/?Vd:Zk7WYWtu-%Dw$k'5lc5.4Jp)`4A7_`DHQJlA3jaAB!qH5?<KM?N`GQJgQ*65Bdfa3IV`E[e@SBu5i)ulY*@)@1XOd0>c*Sc@I-NckMZ)^p`csCH-A8SQKK3%KBTE=oq<M6TFOc5pIw1rkk=V#QNv9&k&lXBf'-0nAKPYr'>fSMW;j)MUVwaG;noqeZ13s`4eQbR6b!g1I*>2Ipwd#G'Fq4Bjud1X!Ws>O'aL71rnWV8cJ<(e`qGTMW#;vqst;oPfmv/C;kkrB1=6G6510gt%@!*JVU*Hp#7;(+c0Bp#T:v$2w[s'2K`7?sP=:;_2aK)j?>IS[./M4fCkh0&hR#w3Moq-ZGnvc"
        else "PUmH;IPX8*m!J6sT3rKp)8/]KmiZ:=Ts->IT'XU,0d.2TY'8G=MrQH^`!)W2NEIfV.boKa';ir<>FDTi``6YMX:l.gY'8G=-;7i,m1n%hO)P/OcOsP'7I_JicSu;0`.nNVBgmFaBRZ$uu8@w%g+!Cv[mnN)L5o/^mX1Wh4f4OG[f>(0%VQS#-8Rb(.03Gp,t7Kvt;EFH00kLjc.;>v70TB?1kXI08;>Z</DA+SS?h$Q4+bLrONL0K99Wdi)69&[RN/0tqS*JX[pH/4L#jpipfe[MY#bOHY;uL5UmD(Y`ndw[3NSraG9UoHf#9F`Hj]ZqZH'[,+&s3(H1_>b'n-&5MT4WeY;uelrkmOksC.EJ-:;6u,d70/<A;.(FO.?<81SH+^3hH.=l7Xi*!`%V[J(QL+m@O1J>K<wiIZAUsSPl>%Lm++XJ5.5i+DaDgNhDC!S7U$f5MtIM>'6XNCG1DY=p1uRIswXS0.M@Y4V#rmeabkR@RXv5mPMpA/<c+FuoMEq&F2;Ut&GP*Y@VAdW_EGTYg];)$mW(61n]F(+rZNUdb7pi5Q,h8JHoRF/(OuD(RIWL2Pt?T/msNM8Y@(S`@Y&8W,Sp]i+H/$c,Jvoir[BZ2!0ecZouP+'VH!haBUXfelS0=ZYjYLUnv5.$kgU!jpCBg(Yt.*a;/)eM-hR^rk!V$qg`mX(MfG,S/ng(A1MU'P28?)1Dr)8f<2(5X@M82Rc!'VaFfV_hf@$;M:'j7[O3dqR:E?fHJ*/<pL:?`h<;/+SHI)fLu*k5XaNF9(pRX=HG7>o#]]:m+5LGu.em`9/[vC,/a4Ps^)]4I*45$`hCs^-bm#tJe&1JVdKfc3#[Bii=r[ABnG;k`JWrK-:c1c%2$5o[H:N)2,B;m6Wc*D#=`cp3g4R4O3L*EqTLLB<l)=SL:]iAp(Y=MZXGj1dr?Dv!cq*F1gfb.0O`mspP*c8s=:.-pqNIOHF07RLrEgU'Xtb<iHI(D+]g_q1YBM_d$(k+O+9jnm(@3E)1DsS8er_9SoKLqQ:KQ(,B/gV4vjH0.mhfGZ5CIR$,&pmcO4r<m<jj17D>@R6R*spmtB2bQQm(I%T3JI-CMu!?Ulc9Nd73(%4_Ab,qNOO:2K4)=u7m2@:f$+TM?nn>`[S)D0rFuOg4P*CCUY9:`h8TLW<8Hc0D+Z/E2E</VJka8J`3o]'^Lk^f./B/cm[eXo^UFAe7-TSiWm#IW8!lUq4n<5oqG)@B;&8pSp_6Z7^1>mOuLgJmBR96r@&tNOusXj?>jKb@IA/:=-1J"))
      else (if block < 20 then
       "D]^Xjr/NDiJ6swU:KVX;H,!5IS+j$G+6Yl7U^DeT(BMeeBl2]n2s4'33'%[GQe2Rd2$;c!`6Qt6lk#c2q&)QQ9D)jYUM]Jp6t@K--*:nwju%,=*h1S%qhAaBR:^0'77?Z.PnU]c2-jK^'sIHGThFS.j@1.:!cwT0c+uA)n$_cZS!WpP(+,DFPT/ldndYdAf@mV&e&_W#6Qgc:fi)?jJa8NPY5t/'mlRv;h9!.X,6chG8H$*+&c<ff9fScXSU3uFu+C1%HR'iTPWpZ!Fv=6nV03MvNj^n6dS+cLf+DkC:r,>U@LCl750?^64eHdYn:[NvVEMKmWE]n.m!O2]MVqDl:fqfX-:e41AJD9*9eka4F7KYVm5K7itWQ`s!2IfZCkm:Z<g#`R(,cRieW1Hdd[VeKsJRLGsYa&MpEoC^@MsBtHI*ZUdek+NddDh8'UsnoWL_a/g-R<$'a=DdjS+?#b#b9KC15kX3GihZ882,iNMtj:UuVaEk%Z*aLLo5qGLJEvP'&JH'%IML_KSA0fr8B]>k@4BJ/MjP4n6_a1](m(jYDG44IdrDV'F5#J:GMJh^_tI6Jo+N:4MEuONd,r(Aig+`nfmeJQ@+jiXhF8aUlF>bY.R!&sE<:g&Ro7HS:0/@H'ldrH-*;5uw$MeW<:!p!!v=J-L:BA2;hiZ7_X-r4M[8W]ZPQqcrOghA-[<2NM0A`m^*$H6Zd^iJe;96KN:v7ZF<Fb?7p1&v;'Aq_Xu7tifInZjEB>f/IIXq`*Aci.HRJN?Ib._X/dUSpnhZpIr2OP(^Dv$VepdP#Z1+ck:FLM,:JvX'Ndai@D`W^rtuXJ^)Zer#tOWn1PW)6,JHOcL;pof@/F3Rr;bK0.*=TIPmA?'-LEjfcRS6kQ]SXr%)na>FP42.dgQ*9wu+MfYQXS2rEk'g+KqslqmQ][^L,@as2iRYo<gQ[HH/lu+0Hb_@/p]i[v3[0$D$Ynj?j%>5M)5K,Xk4)cf<rgT6'@@dC'4jYDG4LKO][Ha%E&>g<;6fI-D$6sB5RoIcW(R6^)(.jmAFeWTU0aEJOA7ARG@BESYw3Fj^Ya66XQ%MG,Gi@d.aZ:LAee9EQ&eOah6>:TUA)eX4tA&U%Yof)dAUrw[<1NEX%_I2:dkBn7P&^(Sh^3JK<0;3.&AvgZ;f*@ab+'<o`#7/SjKL[VAtss:8ek7kbcG.'^QFA,VSU5wA&9;IWk[SB#7#D-wp(lNjjgb8RsKoh/-2Q$'bCj_q!A*?-:D(?k;rSn1:3jnv84TFOO(kv^6_&:'4!okl"
       else (if block < 21 then
        "LrEt[csYQC.ik?TZCmNRji]RaIjB7QU&[OT#gNL=kdd:`^*6#fF=]2^3#arNHoU)Kj=86O/?>'o+Rh3$IihJ8TOUP;j>v-^(+hYQ)XZAa_v$Pvf(DH_*eHbaB>>[h)qC85;HOhDh>(%ui7/,C7QQSV;p.JjQQb,m)*.XX_E?B#6Mv/FL:QSg&U(:#.Pm5bqK'^:MGq-7Dp+bcl9YSWPTXwC.S/(hPl#wo-nr8.qceFEiIU55T<?</]6<F97wt[#:K9cJ:adt*sv3G9i>4Koff-:!$gj<:IreNII6O>nalnfB/7^o;^Sd[tsr=;f`*[IfJ^7bQE^e)3AZ=QG@A78<MFjhv)1E:p@-Du_1CTN9:j!jcqK'YoMIe'?5[D@L=E$GZC!l#l;swu'F]*i'B!j@2`_j=?!1b#S's#OoN>=%9XCQ@WlA3Y08ml/3K/%bc!AAimLd+(?1M&>I+L>=a'*=m)'XvN)dUo4QsP41b2.0n*LSd>d:q@(-/0wH+7_k7-5XN>)((%TJ%<r=S8Sr?_1b5Ww-nqC+cGF3-/064MUo875gQYP:!A,mNPd0Lb)RhSV@R@rK'j;?TK%+*dg9DMmpcXqm+G:chSlm98f7JElj6r5(et*,0`Kki@K2#-mkinVwt$n3q@M:oiQJMH.$Ukn`9wmpwpnjc]dKANgf]%JL8d'=G6*+I@F<iEJ-OJ)WQGBoLnp^nWsMBk#!Qh0u[I8'4D7<7:Pfgl.%@D7MeX&-G<j-fXTLjss]/S-OXou*aX<#j9L+v]^Uq#6H5&aj^VR;+q`)/`E$8*:O?0VC@_112ut`<fN1JIFI+I.`MMgawcp@0,sEc#`eP+5Q7*4pZa/IK(1-qn`PgTIgA5FFB)D]0Fh3[RMvb*Kq@GG6U!p?`_M&JlQT5P.=@*<_TUN7EW<5t&L$DmqoOl8$H:XsZl)(PT*sY>pdLNJ!etJ:@5+Y3RH$RF84t>-M)mD%Ov@5akJ(=mboiJcUa4E,hrqj7w&MG(`v0aP=g+g,WItH47Qh?NFpBjefQ(iXts[i;W]7in$71ipg;pXHVw#e'1k^#n_R!UanGjU`9@OGqD2u4t_c!BJ&v2_@lTUIMPaCjtg=uGNI`8T4Tus/m!I*_u#Ls]>4uT`=.vwjr+^)7/Hw1UXGib`'-MkZ+^o1hi6HR5#+=RWg%+0>:F>E_BLgq@US`EW4F#c1)59YFD.S/)&2j1#W2!K.r-fV6XsrVI4p=7u/,WP(E]<$]@hP&h*EqBK>95%g4;)we%!;Gj>ijih6bg(MYvZs"
        else "eJSwW7(<+L@fPIva5W^ot?B$Ob8q$L?No<s0F4gZ(L455kkkBch1FX4=Pt9TgK)RJ[4[]+nO=G']^=C.t%n]L=S`iAgkvYP+>GwHtnFWlCa3AB@-6b.Kl>IpoKYI/3?v*%3WW=:fKa'#47PRO^&hW#P8):qbg#5kP8,=2XwQ;vP@<$leluOD(H(^&k]b#bS06^>bvq)E!VMEeKe8M>8=n^V(hiA?p)(gV0T+[=PS_fEG1TY;i6#9Sp?YK)krokGH7u&)u%ZDURXeY*dKsooGtj$':WX:g7@#@!IWNlm;^H7B[:L#b0G)T1md+/e/#+4+#B0Oi5[)0/AG]V#3/#ot;_j6CS`G0B]^=C.t%nc6>`c'UWQ521B+/1c$IQe->,g;U#r0@D1NZZh;t=be<3bEqK<U+uSGu*MtW%>G>1PY:G-L_o_7Aqe>,*3dE/Y,a=!9H/J&kPgg.qF-,B?d4Y`Ji21>1>]gE`'^8T[CC8[<rw0=s!9Gcjm<;vor-%5Mf['%?=[<mK'5p887't*ehH=?/'ZQMXN((#:ft<DTVgaYbN8O$7/aGXsQLQsGK=DC]>3H2sb'r]H1/^@-Iv7HOMO/166$Hmrrf^u(:7&8SllJ5Bf:i9f)mTr+fo&!aUQ&O`$-/IVL$r]PMJ@nnw$VAw@SLkn-X)d-wOBjL_G.c:K/O>-d:Z3/sw^&gv#c'4,ol7#.UI2LcdM^#tjRlW/qX5hDoV@5.GbXiL#eaE1?<d*#dKBi'XojJmHYQ2oHkUJ=.dvt'7U?&ZPgs3!LU6g'A<A3DH`kYmois^*ZODF6c#YMA(r,UU5O+%WYH5-,G!Zvd+A>^XlV<3GeffQdYBl2$;MT%1:<+hcN4E-1qVE=wd@,]mf?+ZRZ<=MDv',T[[qtIwQD=a<hq-Do$sM*vmU7^heTvL-DJ7cj8Pa^G5>#42nFoOt&+e[!u,q[hAYPp:W4*QVQ(&ZO@Zog&MmI3pOJ,>pjM_;TR`=mr`,;jN[/*nau1jbw,YZJrSPb3$bQt5-T0/AZ]-or+lfKCgaSoPr:DV3Pu#<p$$$>@`*K[;BaE@<Fw61hTk`vFN;QU2XP_k`wjc-nQPRoLUaR2h7U=%DGj<<+!ST=!'=@U,i'i6gil0wIsbf@C`%g4:r%0><@#c,es'sDRXe_mb3;FZaonAvwEA.?LZ`i'<[flt/pvf1?Qi'1ZH5MoCXK%8UXh?W8:_%Q+9SE-*DlJ!F#bVd*3YJrABYQb]-c-7VvK-0Q^@7&j<nc?VT3-HISD?iUj05qLK(B+52B")))))
   else (if block < 33 then
    (if block < 27 then
     (if block < 24 then
      (if block < 23 then
       "68hK^Z,/dmtI0Ee@&:U$,`^OaShr_H^euq)/He2XWr?DPjTE3c-*+%?BfhA4(+tk7Mhl!ubOek1Sm5iP9<X%bHn('GCGW.mq<W(%iKc9t<?#BuPM>ujaU0?(#?5LVfM_hk0VI&$]D3v_@EIh&Ar9X9gF'54'AV+N:ATBcC>g`QD[E?>m9/D-,c@jt3TO:H:5)OU$,0hc@[:q3)H4%UFsMNRBc]HH?6^-,t;Urs6jiYc8MUkd*fiu2b=]n!M+2AMi6X$Aa6:/'V!D+tm*8eC-h7Nt`^X@Y@5cD+?nfe1doPan8-8u+EbB73CB^DC`I7aG+igXs#B%qqu*9>NVDhbV3agQCRq3h77_k7(3G?7f'Nwdu6NSATAF@m70%ieHZpR%!'%I5'h#eebKP#)(tIM^nA-jW#+)7Ojr$.HZ1_bUM%np8E>@6BL[i6OdR^UE14k3T@0eYIHp0k?C#<#w0)Z_2;8(X5?a.9YHM&qk:L@/EE6k^[e#1=QhkC(k^jK`#[$2wQco5Za0er8lIN2*VVLN.9=;soE9$4l@!s@WU$DbiK-;MO]w:OYQ)-_03B'P2O[!DJFh5dU%_t:<GTs]0-O'HD_0jfMM$pBm?7s]FN3)5.LN7pZR'2t;/JQFkC:+)igq,pn%vK)_U@MiYY(^/WaO2'cI!f)8Ojfi3d!s]^5F1U3H.2'cKl$B1?o7@EJ&+<2U^50Cro#sgu[Zb>H]n9N`K$I[BpUV!/8A4DR=WfTBa-Yt=FOwc_BA<KS9b<J(]h)-9Qa0+$/>ArdXjoN>`J3&w1NL<]c2--!5LXnYliTcqR((Q2I%*$/E'NTlC-tQ&shX->P8*;>kDi6)v&E^L`^rs)R2`)a?D(j^HJE),vDiJ]/RJW34]cSa*B(j;BqbZcQ=P&RQB88m7%8'%4iV!O!*9FHW`9Q-ej_hs$)*4.oLH]WIaP-]Xh_>t.+0N^RTgb&9N-:-;O&..Zi2_8ro!K33r^%pqZe;.H=%HR?hwS*_kWsf5hcm$1A:KKF+Mspu1,6I+>qF<@(p'iBa;:qF47-=Ktq[`c7U0+ThJ%V>_YFm&pOM0sbaOS2PBn&rZu8t);u4BFnFr@l6QC3?,*AeTW?0,]B]30pK)b`3Va1amP1S!@(iQaASf8AAc,&Xl6N/]&LNWWZVar5v7HDSa2i<D-r0CI>:'O^N]U#Uhd6W+<h=Y.qRPi&M11?KGE37>QA'dRe.(/X$Y,'9($tjKmpj,fUA??5!5AI2RO&n_h4k=1!Y'RvQ?<:RFMoX<c;3w5Ja&S#k"
       else "s+IfW#sZX_Rv3+)DL5#g)/8vk,V-[ktnjw@D#BvtG.rPV.I[jg8%-]#6POJgStHrS_EK);a9+S#J9C[UffLTX]pIcHe$(E8rTfs^dM_vwWr?cE`=.w,if(7A3/==gRttw6L*T4=VF`5>>EE;oos1tIF+6Lchv]NCpiS:O)k/#,@Q-KBH8^1otM>Il]X:9v)*q=hh1-^CrQ`h3m`D='7PPA:A)uJeHVON0nr7^/TgQZPHpF6]GHp!QZo)f$=/,@[7rM56b$/hka.[P7@9imNPA]:J)+%a><JaI^7'.ZoIBm1]QJ#)!mIlAZAFe5pXG?-Bo#:mn$$&':'ocPLU##W@k2ci)/``3G:Ws]*X#DMoA]`WwX:P#BMM/*dGqqSfGOP^jN;Wa'hEhq%[i>A+hDv7VK*c,FIkK/t[jbveGXL@>4s;_-(gRi,'H:KoZ`Le&H':iT?Qi]`+u,d:D^gL$o10:C5Ha)tggU>;N?O/lO>ae$iND`#LZwW`@r#o-!9sZ7O0UsvAJldq2qefh4?&D0i,6HI(EF1`1f0h(rZ%UPU]V8g<OIKKJpK5,=wX,g(o=u%J/kDt#G$5(rA[0H4:]h/l0Vhl/0m?.+U%KaP&NW65i36OE,)<9>Grt(>#:e2FX-1L;LHQajk+Z7(*sr<VoY2_U(7]o7->1`BWYsYss>]TMf_'Th%_WQM6%l3N7[wqse</vLp;Sl$OT7@')')kb[5_@C>.Nb;]_24o6daY)^527g(pC,UPd?E;j-NiRj.O'`;t+2L9hO#k&l$Z=NwH>/#f>]D+mv,b)ug<^])TWP>uV0_jS]m6NRbZ^p6v4Sm76$V2X9b8F/=Rqjuk#r8B//gf=[ti9KD@#uZr/%k=u(m4Te@GqU+i(sdIMhi2NBtqXS@bGnk;YhF=F4S!'n=7A7qH#?=VS$d_)tQ3,4<kPW2/Y'naG,Ztbe85$MTI0S,@((e,%d8fw/mDjf3i,)]YcUqH3W(^=e%e_rB+2`sI(?L)[H9R.H3(W]#2qs,_=<SWJCB?SMhho/-qIDIZl/V@o9R7Q$DsU96d+GG4?8]J($EAWR1vdKGKaG'L=,*G/U:CGD0]/B8@lSK.k(j*'6XJ1/U4Tr25`LpX=tjQbl8NK3'o+n&l+^W?LkdnT/1(LoteWc-X'v>/!@t5?Zsd58PDIX:TK?0h,`.rIS@RjZce2vBJ*^/<AQoQUiX@g,M+r19Hk5e'HjT>YjcBK#_1I`o9@vI!EtM<h%X(BqRWIFO*Di/IcVi5]HL#-FvfsYFIrJ8/0[^'")
      else (if block < 25 then
       "),:1?/2M.=oM7rj%Ec[iIK2G<D^SQ>t=NwM^jS[L]EcO%jU:1cqJ4J,=$.oUN)*aJM^LP<$3;!]`T)LsnGR8D6-AQM1jAPq5iLSlpP%D8hkZ(1.!SFfgFUGeVtoRl/=)/Cr=P+v#[f2qE'Nb=)1EFP%;s)iA^#'1E.sY+K>a,)LLe4uL?P=aiL;EX$RsoENO0o1r?()ou4REu$Y8S66-AQM1kW-<X(*2-bDfb&>mV_%]du?r:(:*FT9`g:$YWs=@X(=j_'OllbKWZ[9w@QrDmbI(6Nk6)n<#w.eZd&2'.%OE'nm&W]nAT`3T(P(bKY)</f?Ym0(u-``,Iq_Y8;hY!E-PJUQ3s<N]DZGr@RB$EpXeC]w`EN.w.>+#W#k5J(#2h?H3VG_]]<%I]?`wl*,2B0w6q'hS7@coJI('eZqohm7-gaP*6lf+nj_)'j46Ftpo*;!EfZosiw=5+X=je#IrC&'s-t6dE.W&@;&a^[$&@N@J%qjIP%qBI^J8*T]=A8IWhlW^9.O2jsVb.,&!fIZZgnjMorRHaWQg-^@CG-LphvDkn15V66V8pg>M[_G`q<D:K!Du:jDY2-#kv!jh6o,`e)6/>:&(&&.C3oilmP<r%Q:b79`rK1oc%rBc>B]skno83&Cr_SM:sZ8$sKOI`1/r7I0f6.)a7`J^BB:<JwO(dEwgAtqQ>NjhDYL3/uK8tqYMAnqs7(?'_=?f%DF95W*)DOhMBw)@c%M):U3uF?'`pkEBnMbtu7;S)A8,HXhMMK+Fr%;C/3fa*TnJCR+=mtiKnOq&N]ZDfO)0^jFpr5<8'$cC<omhmw`kD0$m]oSV22q:8g`.W/*/j)G'Pe9H;aUEwLbBbrYtIbHw8`MZ(!Aw'GAKN'4NcXb'KFbP?P^GoHW'?S!a^_3?]YvFU$BWVG8OYC,9!a;WKZsCwvdDW$1Rq>;0i+jBAOu!,YUOu?0L-M+??umve:=*5%I)pOL^*!Op4&:on2A*v<jC-Y?FcKYN1&KFp8jjsHkuXDBo][;I5[]J.+tFBGod7RBlmw2s*C<*<HeR%2<K#ovAtDHM@p+9oOW:'GE<ALrN'8Sw>PLqd*HFR:i-O&r)vp@E_uZKrIdE)T>PXwnsB#sJ?K<dJa.G_6;*NKwT6[EL[H:i8H78WrOEs+=rP=RJXcDD2a2!UKZp9<Z0b9Ae)AZHXY+B!epESt0`T.AJ$8YZ)`A>2;8v;WN@lO-`!_m0<b%*qok6XdL3Ce^kHg`waY8&%Gl<I1tIebT052Ce!oMLC#I!^)@0.FN0"
       else (if block < 26 then
        "*0fLo3?=J2.Z8q0q/8,U):[aQ&G60h3il_>inCg7jKHG>&E<>+jN<-X6=2smn%<ao`AcZPf?lP-qo0u[a5/h],bIOmu6)*w_=n(f@0YgE*tXI,?ee0wfEs=<*w^u8IPiCUIU%7*YOc^hB'nkT&gGr;?NE=>=8R=)^:kn0s`jLRWg72c`k4T)<0hja%gCO.cNmlP^&^sv$`$?9kG$fK!]hYX1wm6g7Eeu>Wb_]nLOS;]#09.Pcv/S2(F<dh*J,+CM(UOWiPnPp.'w7?a!r9MO#p,:6^YPG#BNa2$!(<8XX`IP:$kv*3vv3n_iCd)'P2Y&EcjC#2!rsr4]hjJB2WjYClgvSEB>Mfk^Z)UK_thr51uN`]/Ip,(GjT,S:.Ag;5%RCc'kr44v$blU2g(pj`<_,mJunYBrb[dVOW7];+-nf?lWOkIZEn@:k0f)Lva^M0dCD+`E@+j/sp9>Dk0j@Z!].-kojvL=(/R!eu(!m4'.<H][4Zb2'i`YmM0oM^)Kd?kE3$RnwIv3pWH%Vq&SK07kGiAN)MOs?PE7B[;_-qYpOA%bga:B%Rak-so:21d='E=RScDGa&'gR;$P(`0O`X`OVaXCKA-<tAV<':d]:dPsYMoCH`o5F4iJ>v>T</#&ktiK;W1'^_I13e`UP@UDb*ndWv7+us1&e/SRVgfJaFKJ93:TW:N=H?jk($)4'1t)t0'c)q5.inFv>g6RK^(UE:Mq^oLQm.FQIunr[j<v0;Chn$IfnRi/3P$Thu7w]3Bgec9`WX-V4QX3N*d?pJ3QWLdlZkt=p+YIu@).,8:>vCiPRPM$i(iq=4ZKu*:`lcsNu8*$jMPhT<4^#s7!Vfu5'rBW3*uJr>4@t/f!qT'wDu0ui).Ei/GI''-PR;Ev6Jt;71A5]'jO!uE:?I^5:M/ob9h>UVq:l_1.'l_V'i5LKq6@rskoF5%bi@*W:EMoPE5D(`jT4fo'@EPFc_fRLY:f!:?LTXIap@=^CgTo-M!LI>B>X8N!nk[JSo7*0FsK0g8dq(g3aKeF+>B1'-^CTIf!I&A.[e]^_C.-<dG!B,!RcA2:=!ltoQ&F%DfTmCA&D.%f3IrOleidLRJrI=J7&$%W!&$&V1L@W7@mI808u,(B8?S3;#0<;pR88h#rX.$Xm1ogvnpOIapf)['$,m,'#eI(_410^e]2*j6p^*;5-DbG44DflIG-'p'(B4-j:q67,8FU/oG$GkU]I,g>Q;wLFE'O2gGe]iQWMcp^>_M)*o4F1Z-bE&tjmK7IMPU<H6l*A97HH):t"
        else "=u5%O'sgKwk2'$fk3.E][7ap4eHKNFX7]O!YNt$#T_>LUJMKN1Yr`;R!sY;>2+w,CFsmGgKXXY_/&-%koP$V?%S3OT2iDwQe[%`)&^9J_eGs]q6kvN'N>Yw;Xq3BWY^!D?8tIS)bwI1!5E:6T#+3Kw'NSc)Mp%j$+gGRYP@?o),T7SVP%VuBO0[big4iFnZ=nd^J-v-m?M:`c0S,JccV2i1121O.cT&d-^qLsqM1mM'F578:.-L?N7#H!E-G.vj,f+A*-7W0pOl1WNRYe1)FWFDZjs+pb4qK[aC`KcHX6374Tb?JRnwGF@WlH/q*Bin#t-j@<91v84h_79p!f*%j%NWn#)JO*-CElu!Omd;[c(a#LMZt+'/ZtlwsLU%X+O^<(`Cgsp0t',@n9gn@(pThXp9@^AFeriC`sqdBiZE<Us1]=i7NdhH.[1HAfp3?X^&FeP8@Vl>?UUDD<4H=S?W-Z>8Rlg6;<TDYfRu&;i`0;TF+or?,kiW3,8:7kGP4[-%/@N41m8Huk?`:-8OYvV,R3%%tTt@T.A2ZW.fsA&!VhW(a>rs$j$.&*IrS&$UPd*`$Po?EA<rB+_l!*wo%6&qA/eZ0,9R7b2?vU1-w?Q4fl:tqDAq,Y:8,@P1lP1k2WN:SrN?'d,p'rG]wVKQSu>E+#vhVL$#vb0e$XS<<h+[lqnS_G;QH7DO]].Bs#JaJj4/eJ?5oLX@*@47#6Vc@^^Zo]i6iZ8bvfK#>Z+O7j7VHR07llWnw@K&k,s.#IchDRo%TTs$$)O&I?NO7#^M,hhHwUd(.@VIDbfg!5m-Nf<?_2S+tmY6'_h39V%Jj@3@>=vb(aE)cF_0Uem!vek=s2GSb>h(M(#:A3=@u<S:WL5kLHW2a96Ida9BHTjt2I:>oQ#EM?h<>??M!lWm2Z*&JbhH[g@D+`hN#cH+80PjpL[1nG-w_H+8NZjs[D'.-J`k0UD0cY`rRI+g,$NtqS@EoMFJtJ1J]NPTn4)VY18>9;!(aI76&@g(87!m#=93O)n-VUcvv3$/c*XZ,nZ>%:9HVMV2hQ]B6AGM;R[NYuL=>d7>+`-%tJNO2Ug-Eb0B6/Zi(ZeZ/<j7hjrJq_s;om0oMH_s3oZH`8^r.kM3r7$4G=!02LcK>.ep(u<oSDQfX[]$pq'MoQLe+wSAv6%.aQ0@j;:]ubXlIX*F!V5;](c;%a4[B%5hif=.v<pbiL`tf`:bq96v$fU8T9h=9%))aC2)5-Ob->M/@1^-KQ^/p]F'Ye+>N$[9R=^hYL;WSNpfkTL7[Bqa7")))
     else (if block < 30 then
      (if block < 28 then
       "]/qw$b6Z]/N(j#cjjA<C-%9EnN84>XL//7vu0>VBY-74](GEWo^=2?KMp<>0a4DC5A2ATG$$`pIrZs<t!t#<wW0]-4I0DTu]B=/B/E>'g`E/oe7o?5[?[Miq?Ibsat*g<_?[otG7X`BIDla!gnIQSLqE]nU;(=duAA%I^=($7pD%uhpgXhM]nI5?ru6%!<b'?s^Gw]NJC>o-M`E:eDN1o*mI]]RaQoC^q6R`^@0@!Q%d*))_rZv7sBiO_`k:kO@?FPOGng[n.krmJ#1?7^1/V6CtpVa:wL%(Ts4fdAkR4M>s',>oUd,hQ#XbA&dgf_WZDB#:J].po9h'$h(l!4I<[F.Hh6Jo)]X>R2_lhbTF]7r_>lb.ROG@NY@F>Xn^dh]^+C/MLkM?vXP$_GonZoT,9*JUsn=`<p+<^Xb]5M3:uR)%Z&iFj=mePjFE0kA#t?X)7bQS;hr'VZF3=muR;6]9.E5]HAFk;Lri`);^3%LHvg3cD%r/eZn*ZZ`2I8w&[HBW1ZnkGqP08J^#-oJmiGa@,.@CKCHK@Pd**tTpY+JPX[cb3@JEJ?G'Y$;ROjl.0J9l/&3()FGT1=*Z>a84)ldS#d'V>`bO]b6OH7%tLhXaUOF%3ceYK(^%'5:ir)3ow#v0&wWpens^<D,)5nWV8$O7.sa[87jE8-D,0O_EQTJcHS((q1rZmwtb)v,5wY;s0AbE;d;nfb6(w>XaB`,!-<=+il3m)P$jM*#C1oq2H[I$k=%[dUUm1n'UDl0c,W61AdEuQM0l'=s_nG>j2O)hS,@BwPdsYV,JW]#WHo0Yar5>Vp/kt[au6W8k9<)RU'JB2f7o];GJ=]2ss#[oRp;:#v8^`qbHQN#-k3)Z^h8L2DO5+tk!VX]EZTtM(E0d`s$-E&c<It^`e2qK(JOqqXP)$!@?qlQ8X/*BpSh%c2`D3mA>b;/@g!QbQ)F_'c-Y[d#ROgY;F3Cd/8vXF;MJ_S`B_6'?AvX[$gIg@Q'K!!H+3:.;ev2@4&0J!!S=%H$JkpGV!W:w.G%fj2?a1J/,Or@S>u>AT,rAPphQ%(c3QLujoMU6P(*D2l#Guw8]EEjP]`eW=k^5tu'Jelj/k*FbjtHwQ>!;`kp(B1A3c9HllBvHMIN]-1D]ocBt,5hQ_-ehN*9#feb(f(TEo(>'69gaXaV1?HioO-8`X;q/#[G,=sC0WP:3(<Xu02Wt^J`52[H;glYpDWN$OQ%upY%X^EflmoI_=u!L'hUDIh^b67F'Z8MT7%d0m)36/'o#=;Bg^r`Em$cp3Str"
       else (if block < 29 then
        "Q[Mm^%ZY3mJFG#XB_X'E8anJbKd8<nJ[(@7BOFniEXv<B::K?IRe')9Iq[*U,pceDee>Nvl#M7(F;;a%q0=b]`e.gF(1-Sk%lCck0gsJ&WDNUF9BV[6p3;h+<._;!,ULt?FY2LdBtI4Q?ako$#8P@)J%MmZiV6n9RNV*8^*[eWpY*U?4vb_4XWH-Ma][Fl74!pVg*(o7h@'7h[71T_$Rt`cS(UK&[U<ifn^g!XJJ^cn7!MdOD%sG;EW'ule];SvI[2:[IvCt5[17E0'%RE8r($KN_?ap,`/rVuq)oMvclAS^s]k^TlTi??_gL=QmL5<-aZTE3M%s^XB=hM0'Qq_oK0>hh7Nk>F8L35BY,X;sd-CEFMS*$M'W(4Q&7.`>eSP`)C1]?BGAF$N/<YiEa%_l>)W>%j%H3qZr@KiR@Z`a7>?XF2`G;a=4LX33@YV3]LN/aojPe7*m(54S$=n)4E21(E(1bu'Wqm)3*$Kl?s0.#mTo.%9I$=HAP2>U66$h9X_vX*j4R=Wma1uVIn22lv#3K-de_tHlfmb:lWLbZsSFleq_#nf,od]T_rO;Nati$d;Na_[hES:?/65V>-`AJ2<Q`LrVekJbYNprrv*MT`^tB-uq-&$`<-%dIr03dn60]-qi`9(FWjl*AVE1!FnQ<<M,U8:KUk9D_/&Ud3OQ(C'f>p:_F`<mnt()DN4)#,<nW7;0d'U8tOsbd:<>e1M,'Rc::fcoe)O#qp%.==MhrPt9IhBVBNjNcQEm>gOurjY+'ARiq?>FaJ;RB12/F;BoBH#`#qpMO<Bfh#WC=tYlc]C=_FL(N]n?*@l7PR@>D7`*oX6l5$QfgFRTl)<sfI$t*_n%a#[3JjG/?XTO3c%T$I+we4<hrW_s+s9ceq<`qf4k7Rw=;Ld84m!RM$bAtU&[RDKHa@oqZpIAIll4[`/pUQ&]&9Kd9dmswmk-^oOJGmP3=%nXh4=ui98/[PSQI(k6Ge,`2%b^1eFVNitfsKlH00I5t6g9Yb<@vXs12t.pL-V8t8(]L$ARAE(hoV?oDv;d310I8D%41b;<Qt+8el8aPFBiF9HS+eMV7V=hS:GaGR#EpGAbD^FvSg*isTL_'<d!3oV0;vA(_N$1YLob6&9tX?=[O0Bl*ioDC`)m^X#aritI76li>wYeJltLFV;sSs]_u:k@^G$^XR5TL>>Wbn$)olHk4>v'aUI0s48Pbdg4d?$C;fs+>K;?C!#_bDWkJ6`A6c;EK)$T[C19lk;6n*O8Gs_`Xe@Z^5P-=m)*tdJaM/lYQ!GB"
        else "8OaWEH)Y4g?@#$cLI=E22w;N&jCr6>1uQ?oGw>;qHGf_AU);U!ahK_Q=+@9#.0T4rEjmhhgKn3oq5/M]hr_?CJdw=q&hBGC[eE)c*#LhK*Yn_se!&53D>O't<DiDN).JdpU>[0ig[[5T3njVstf+a.diQY^+aU[=!puSA<&kIt^[d-':!<nm9%juFhr_?C,)lZ`5Pe!#BU&jD.Av8Ok<P#cc<gtc^U<Fbe*!1KE4/$p^GXW0_87>-o'W<IR,EbQ3qMv#^^RIpiw3mJEL.7V^_5uGBsC'5k;=]@O8Gqwi9C0#$'KRfIV!RTSC(^*4VD/gR-(tPYWL-b&Z;)Wh#B7#94_F$BP>)f7>WniaFJ#Pgb&17JA&GSdhu?WTo(lC'oE(Z,h7A;ouT1I-sT-#T<qi'e@jQnGAnpiJo-H4R_he:TIutW,aZ2jLrqDpD^,EGoL(>1fc`a029oSN9u&4]T-/L*&*/UDcDp:>)dd0b-nKSb#lXwQ64I&C5qKqJrS,?otu$v2/:g;n_=_57]TSd'A2Qg5V+]QMiMZs=Nm03_#_uV-p]]TLTr`'C94cRs,T0L!M^,7@40'2D..oqRh'tK?SUO&C_EkWNq5DDLe)Tt1=lv5Fu3Bg;i`veUt]WG?o#nIsZ(Sd<RHV/*Ao66oZ^ph^i5X+sBk2*ZVBn'_gZu3RQ23a<3%:hLY',O.sr(bKu--I^AP/Ph8L/80Y';9-B<NIvRY<r!`A:Sh2o&#VY';=AU/m5.G7Jcd5R@CH0Di`53c68FmP7cM6NF9k&`#r5?TW5G->12T:A(S7c[+s[tC?bm4`hB$jM?[%LK!qd-7tpH+%ng(u!2#Jldv84h1Ek-qGb@=>5@Nk/tLd;f2Yg&l_ECpoNea4SA86JPuBBmDQ^K,US:0`tuPN=p>5Jw>hZGINZwDFu4CmoMr!/kqGam@L8tRJ7N,*.tTn)+PY&ag;T>jTkC15NUEd+CLkQYan(5Hdad2:b8$FtwH1Ftl!!%1'<D.jvkCI:1LbDLg,RGVYPD04qLL/829?@E/Mo3p^@CS_MORt5AQflOtI<6R)sAr(&Gb-sTk-L2PUg,bv%6YdS/!3^R-gvP/%@?olm:&^.GA=??:5fA=]UpK<U*PH^R+wvrWJ>*>9=MK%T=^YT-ZH:McIegv38W:jCE8T:-u]=(sBgT7Wr$8[FdM<N=DkIc,.B1&K;_KPDla:L/&A]<HWCb_7gpMk>0]p*C!$,8QniVg-$gv;-;n4DI8VV.NYd@[V(I@?`pQ:'6b)O9N!LQ__32QD"))
      else (if block < 31 then
       "!pjE,n=Mb&_,I[&OQAnO_w$TN<&;q:EvD<N,NaZ8+*#i*n]QJY<#]U6&^YIjsmsaQ)=FWNjGi0[.WqF#+R@:$h*JgpV%D2-1lD$/?TcClcHGva>c`,ASe!;>g3dJhY:QBM&d)w_fOX8SGMl!*tpf%1TQ5AOD*ARN6lBdg.=N+]!1DT^2a4cOY1*CUY]B^_IJIVH(3;cX%q102SZPXT8Ac:j67Zf>4Wt6D:4[M9P)t#3>&27HH0aiAD3I=vV2o'o)gktRa*T6YQEjqYQv8@LAfB(3KUOnbU#EuoDd5-:()?`=>Odc&E0NldZ/].Lc,aq25hLh@iE7uG/BV;dbJXv!gZu3M<oqABMNWcT@LnQQ/uONlfeY900nU!e@7Yco2D%W10r-IC*[p9hPY#u`K]f?('%J$cU#HfIh)>`'J^!bPF_]c0V<sCd[0&g^K'GvtN9@IKh(RB3@*og;p:%KEn>lco'2g?9C!#Vk&u+GJp?-P;hpTIY5>OcW==LY'''I:s$?wURZ+;Z/#VsEOGd!S;L)38h$lXGb3Ng9bXRvhKh2.Rb0/hX3mM&rDiA0`WCfP,JN-j``qFo0wC4dY48LVfhkuSn%`,d;3+c;n(W8?@h+pfe`@+d[>iIV/KgvItIld.cmOq[w;^+4rnkE<Xf)cZr!mjSFWBTZ-OQC+fL5isiO->`c=.n)0_F7t!a[m&'9$B-$-kD:upH'2ITF3N#um+#uKa^33]thYa$(65h&A89kW#HuP1Y,dcKM(ijiC!$l(%>O$IgvIrtlGkk][&jB0]H8/0c^@9LLu5fJD>fL*Hl5lm]-&h?+OVgri<g*tHwLV6Wg2TO<OIC*;CvAag'@SfqVrH/Tl?i]_#2f>%^a27_Ni`:SQ*cr.tap*?RrT)-%bk=9tJMh1!2%jDV#p??b:$QHUQW]U2ZK)Ysc>AXMD5C`s+T8p@@<TS`G?F]PUa(:!u:_=OPbOYWH(0JheT+$NT_nYlel@TOj?+>?E*G?+_TfX!/.%K6r+Y&h+^fJfXmTqXgY'_GYEj.&g9<=o>j<Y78rb.lBX!smtP_4g#qA)WUBg%HAY'K4mWK@@@PlHSvH<X&o;5,aO3a9/79Lg<vZ=n^ccwr]n%$Bkr?5DL*sW/o2/q)*D[8[X>`j$EI]q*h'(u0F:ndN;R:H)h^a-_P<QWGMf1(ejrDQ)J2Lb0Dirj>@3DnR-t/uUGRN$P*0GJ8Q'X?Zs*hZA.UY%g[Ro^f=++gI)bi$q&:6ghX_QS)3EI24w?hSfi0-I2`08cZ!_l%M6d(r"
       else (if block < 32 then
        "9??1JR3F;i7Hap&D>K,=+rhuN%>4k`_NMs97E[EXB5UU8a[;Cs%L:,iF(j/HIq5v7,3t4E?2Xl_Jh3!SkT30&rQG^S92K1b)ta/=01L`F:.B@]M4IJ!Z_V*pGUd?D4+F3.A3eFB&?EZSfD)NOMXoZBU>gnimU;O^.]%vg)HMNv[%_]ka1%)/C3GE7GV6>P;ocZ3Uc?.A2bs@/YrklcL+^U_DudBo=-hDI-Z!X*!n@_/D>L^nZ=?nnJ2!XE8;(0EZ;bPOZb>ws30@;1S`NY&pOIEC!5i=!;R$Nh>B#P#XcV!$-W?&D1bO!JDk87ZS`Ma>F3rRVqd'f/][Q2):G!isNhloT%FejEpLRocFw3t=C!#_b<hr5QK&-__A65f<cnR@(kk%uEQ]Yq(-v]4@e1&(BR5cSw$_YJWFVrgubkvMO4b>!gS's^UVDKI&%OM16#:w)5P:<_iekNKri'pQ]`_U[#p-bMk1U[>I)<M!F#-o9?!kwF>jAe>[Zf#6s!Mu6^SL=3?!?%hfT-tF!!Q#FtUFNe]!Q$qHY:/$dK.*BG_F)lg!kYtWswR.e^>=Tg$kHiF(*::ERn>KT!S)W5'P>vRp89V=_F8T3^:8:S_GWNort!3^rgp?c!U5#/YU?Yrmf;Kd$._%E!t-.gMC5&LRnXE2p@3mF#7gE>i`kX>!m<-'KeZZ6!Wk*cmmvSZPr]_gi_H.Y!PuF>i_>Z@#KFJ3pE6.&Zc->[LbUQR/KU-/f$T58%i]wd3oE4irjhO&!Mu9B`C(_qQem,j#%F7I2:iCwZa4')b(;KW0(wf'rm9d58^nJUVt!Bfb<wKHQf2?W*7ewCA0,hJXtaF&mm-94>grX`f&i`0HPwc*,qJb0_XaGfOZ8T,Q_P3ZRn$O-QTl1KUK>hf(uPKiZm1FUa[A.P#KkoEQ`L;9,/+d-KeWB[X7v``!U5G;H%u*L_H7]M!U7:6Xvl!e2pa(7Ze(>_T30IvYUB4Irevg5!No/3U_wqrKI>v8Q^RnO*opXIetnn3g3=K1g<55*hF(dMVr;40K//[[nq;7Q!P+&lqK=`*daRQ,#J.s.hK'8pY@Yrc!U8N)T31V7/a+K!Zg2);0Zqjd#M/)vUZ;k>[ng[&);[_AQ7(1Oemt-rhM>/7Q_nR<!WCAI+257*t3Um3i'_`u#iH(7Zn%Z]Kjufl#eUQco!]C=!S1):Qe5_6GJYkR6Ir,KMjR;Q'DC(^&GE1spGK%T^Fl8DVT&ZX0$ZKnW:0jD7Llw:#M-7:mf@n^UVI2qMaS)Y&`>m5^3OS%"
        else ");=CHml:BG)$[B1T1l>^Q]<n&[47D[[qGRfZgWCemV4Vc/&FO,R46Z!&E;`&g5pIb&DH;OnvaP`qJwYwVv]*j)v^ng..VN:>/E3EfiG>P!M174d^v`W!FA;!&a-(70=msmg@_28[O9;q!L81O]O#a65/si$f&!3&_IYU%-,-)'$NAONpDKhQ_09c6Qn]Q5^-n*+^9VUFpef^'PrK!tmb-@AQWLEM%MHH3Zd:TM^?Ywag5RQ!&IuWvmU]NfZko!so3EfQ)q6;mo$b+mRnvKWZRlIp+P+2)](s.NsC=C-^Jd;d4hrtTPPG7mipQ)9s'vv_Qku4[0Dc[U$IVD`6,#lg+T`pU71t1NBZB:O_NP-WUUDswo4jjc!W!(DrgTQX!K$v-mbI^3YtY?($e,c;X2d$vQr4IG/`8ENd`T(?!SvTe0>9k-?Q*G=#1hktg;8T-OY#:.VnJ7g*Nojqrj.u>rm'lGW`:QSQfEV--47u#O3eqP5pq_e[QWv&O08U6#54vJRpp/^Y??ZqUP.-ZcC-&c*6-W9p@,jLh?JqwUH=kf)%Na7UO'/fdSD0]*S0H0$P&-5(A@&ZUWKGjUZO?5hSM.U2wg%WW$J>qp<BC_t'b:bVC9O!UQ2!kK.)PjS([p%mRT@T$FYc$QcEu.S/).v[+(-iUb1RGmm48']%W(_LpLtHMmwWH[bP8khLwD`$d_UPQb.=^l19whTveQ$hXZSc_G><?o2.B_&I-bn!ro1!PSQ:8dSiHB%ff^#%chiMZl=#-ZT+'d')q'ETG&$vme,nb[5bw%(#%P/](r`Rb$#P#(]X4Z`;#F?p?[bLt3Ls*QPBrgRQ_$*)VV]qTHcWfqWt0$^?hgnaw]7(+L_c&$L4rF$/58Og?'eE]&6/=!M3g3b7,<Vk1GjC+U6(mZfGW^9u!hXQRC;+Te]R73m3dMjO/qhERqL;mb)4*idv]p&%^PhQgfCdhL?w,,mWQYGQ,QlT5:mPqM6wTp4tk`[t%7qhS[!O9[:-k(*[09iC&*c,M)'9X6)r:j$YK59]S`(#0O)+^HnnG5Iw@[Qaa'w(t9vdVmUQVS0uQJ)VY'^TB>Z(Q`mu*U/]N@5Lw&0d_:)2YE5!-2Yu9bg6Q/:gC8o[fOw9!c;d#Peu['CVwNr#ZRkHogD$/v/w<f^lRo(?K-vJZ)]t:u0&#c`PS4oEK.!bK$+h%KQd;2r=42T7JcHj2rm(DINwhGPhT:c[XXDVHUHuuMPNMu`MesEiYsCT]O6ZjV>q;mUa&.,:!TBA^I)8>Z<VfZn.2k]m"))))
    else (if block < 38 then
     (if block < 35 then
      (if block < 34 then
       "b$B,lT8;-3_J0Mic?sK('*`i&kYbF6!M+[MekMZL%faEW1^BKG:&9B#Q[5J2,fCL#Qdbo@QhR&Rb(386MhVUQPG=Zn6Ls5Np@5]wo.[`(,iB2.S(0@pgV^3!aaC1&V_hdgKSPsLN&7qBX='uhiFk*P)Z$,E#hSSCN[M?`LqwKb[186Mh^]Spl5#,Op`v?pf+^Dwf/lcI]*gA4hW@5*+qPM-A'271$2VHg$249G#m:=2&[o&qZh!5<ZiYKaTuqhOUT=LP[`j4hMq2:=mS-k(fL8geLqnE$c<;BfPrBZ/!Q&rT!NJ1U&ccj,!TF$5X4MsAh_,+chW9O0WR;!abn965UXBAFNk&a,_.>dIt=;_=^/8%L]iqf1$d`VZ!o%?s#p8$H[f9rDk=RcR$G*!m!MXo/f$dVcTBv2)Qd9po`mb(!mkX'UP/'j7tk./4N!,w,^1(*_kY)/,s[dRLVCfVPUGg@pQo.D'!PU=DQg7mr]*;b%T>p`?X'+h!%MmM8CaaUkp>sjsYlW>Ig_T$NW_,rrq+#l/lk]dk_vGX]cOv/=O;%j2PA@-,N[_fD'&)M0TC1cslL>YOQa;4Vn5iVo)U;XIK0Zgh*89_E]+1CdNZlJVhZtoVlJG@s]/?($X9&qGMVo[Ve.7fq2rlK.]-IbETALbLd9AV?,nr$@#S-hu$OY,+$4=/k$5SZJ$/2RT]-_M<TB=KVT>$bWg>4OE])Z>Y!WHCw$/1`?qTXHLU^<Hi1uMOwZiZ^jZoSb-8dl83Zk@g]do=,)+TbA)tpJW7SLb3]!Tm@pddkmngE@3h]%rfrZg]8CqV=d&!N$9^PRf^.N3<KgsjZRKm-giSAf(4jRkXmHVCh:NQiD<=REYw8cR=h*`9*>kZ,w*iYXnkVa[^>pZdXd2F4vhOZl=c&B@^'Hhfve=T3Ao.erd%:^B'L@<!A.NZYH!cZhgX?k#+3v&g/JST6or9PHQ!K;[TNeii[AWUYe$uV=hZ;^DU>:X7fn1R)0QgLtn'hp53.`hb_u-+TD)b$3$7Z$-o?IX:#KgKK.'<kvAbr610He(BVTMUV8g1PrrjVf%-:%]kvPV,nNJ6%*!Z@o&$o$aAP;fMor1)KI=#6,/1ge`ulf;McW^P.j,4p%,wO)ZeLQKZsYPv*rpInf%HG9T=,1Lj^3NtpE??XMG<mv,lh2w&GFf[&Jj9)pD'hURTI$0&Dn@LmemLZk>6#N+KjQ.!p<h8Mm2hpS,,`qhj'.^9GYan`()iBhbKP;Yr4C^O+Q$^`)0ha&CvLqZdUWOZi_qf"
       else "X60jKfe_4bo)Cm>b4TMW!k2m]X0WGunPOG@&h#4kq`iaD!tShTb2mUfrnvGTio9-wK0?$V(am9)QU&(j)7IeTf&Iu9Vo<s<q$j1m]%2hmSNa:C2YM[n'?]fO&%_jK&&Pdg'[!^qZgWbwCt%p:PTLu*Z::6&s@H>-Sj3u.s@tQ[[llD][PG521YRUkQhs-X]#93V!ls<V]0WmCtAujN*v:2!T73<JQ8d231r'MoTCY;#J/7$6VtP3J<5Q%0QfkIQRmJX)%Gov_Qg:4Eo?<#Ri)!DPZeKZGLL?X%et'nK,fC^Bp>C[Sa))^s'`[;7U_7:JK-w?@&@PC9YrFQ7)Z&GtgCV$OR4%Xb2q-n($R16VZbq2%YU?C.9!M5nf-:heMaT5alV%o*$d8T5Zj2'&k%Z%DeoT&7$.e=%lLL]#S@JlF0`2.qQiE^SqM$/t-*BPjO$VQnPQ)b35/JKYLc>XQ%A&gu2_4;Niams7*=gLJ#J+brA.H!8Zn@dTEm(0Q+PuR+gGl1voLipBKeacpls%]Yi_[RvlrA;6,6!W#Zl<g/L,?QL1&AnLZd3Qnt<IjrOr]GCUL=$/%K=t<im.!6PWA7B&?_XIQn1sS^C?qCWBTD9)TM(5$G*H<t5c'IlY(_aW%Xu],0Hp^Zj2Gcaa'ipq+as41WH%KVbn9:6O)%[MrJqk;7a9*T?NE^o#e0)@'8sn_N&bdPLiMUN^O,M4SlF$Zk[?H3VqHUVr;b/Q1lIDeR:>4,fCrP&%]vQlRK68df/b>qJeh+_,N#:.0`j8np7O#!KqKcr_Io;qKZ)Q!U70Xl!YX8^J$'tgFA2`dUG?CO.)%O*3Mh1?6V,[9D3w!qL9s-s&'H8,igWp&)tpjhYt?e[QqA[Lc#!u-+_HvhZBn6O15AP:qRv6T=!PQdes41UK=DbN@i5ip?fcn[TJKr5IrEN`aG%KYr+d>M`aZ,2&;sMp>MIdiGBac#5[9)!isbuW@+)_`rP:4eb[6:gB/`Y]+Yr<S0?2D#Qgc>F4wSG#JRqh#1j]=Nwi0fSZ+w8nbvLdm/8Eliu!S:+54hb#o$D$Otg>eRFa7tRFMGwdJPKOZg/!e!M3fRf.VSq!N'%6!Lds[f$o@<lJ4dvMud=5cO4'T'F'O*lXFG8n/$i2eH(Jiq#/[Y][!aj[K1LCPhEr=fBMOObk(+]V?X%QcNXrv/&oX!r_7qZQRp)__'5j#a=.f[Vor?D!Nn%giC87*kQ0e`^]&h9cSTQV!M1acYqlejfB@w1^.g>h0c/a=[4^jIe3tOPu#NhZ")
      else (if block < 36 then
       "KA?UVbr=bVf.MgHkm:.(bs1Err5A#P['@8,_UTjh!Lf*`b[Q-JaT%sdRHVeIcSTFf?FK[tLOv>SbshaHkjiSeY3cw;cN^'./+2t;Q7(&9jOT'lp_oD$PI&^a!LcGoZnkA]hf=BYV`Olje4UZh(%wV:a[R`mhbT&[V/krkR4Hg.XtsG]i(!sLR4FgWbe;)dbXYh5bXYgMTp7G=_QH14^pfQu[]MqTX!<>RT#LgnKv(c`g>dMwVsYjPQb=Z&^;aCB'Z0!E$MMmb]0ngRe*2U5P4JB=_`)/E*majfVb6j[T[Ns?X3LrB[3NOBf#qPEUYPJsf,d_,MqJ&UQew2Mt-gc%jO/edS+I$?V;(,cK?a6c!T%>v$-qspfL/mBtL]KLo(P6'Qn/0w,PqdIUF3_XS&PKRRHOoWhU%45Oh5Pl[*I5V^;Yd>#57T8h*uP.RJn<jPj_RPf#oWhUU5uCg@dBEU]rucmfDD!Zg-Djg+Kr^Q6Ft7]#'g:f%dLML:RKGY=!Ef&C0VFW$f8@qFD?U7IKOC%JJ/v(<5L=$c@,$o]uYOPR@kBcQ.c#q<k#vNotpuShh36PUW^O[wGhwbe8ORY:>r#a3KE`p#-0!]*S[+T?X_5YT17'!TkJUW[HT7dmO.Zb60QsTD&+:T<5^R!M0tX]#-/XlO?PdTB,Jpk8@=Yrt<BEMnpZeT?ZSHk1qd*#0M^/#NCpZXt`=4R3<X=aU]Mms=@82mgn0k?M9NPBda#[B?I+)$-'%-r_9JS_V)&;guI]3M?^!mVooDG!Nn&>iC6P&Z+tc]^d+/8UXA,3!oo)sU+,mDe`m7]f@D/)^AB25X0i88gCnWGUVtZ(hXvm2f+b!WNsYc(f$?+:!qT`=N*l)kp-_(RfL:3wl?kc/P[*:jcJkS5fCZVwl.'YFk7:8?2&:se2p:?VGpi_bD!b!TD;O:QE6cU6#Tj.;QRC0%sks3^e-`,:Pn=*=k1*`pX7YG;g<4n'PGuP8%b*Z.!kVaA9_8r<]hWsQj7oFwknJdpVq+?]f(13HlT#?!!NHc`k=-c>Xfv?Ih$^=bgYek)[mCcV^.2o9UP84On'QmrX7-9-oBV6Ro-4=FV][^Rk8>%#UXGR'`tu%o')I.f#L;>M`C(l]sQPAVVST&wTFIXH!RchIa[S_LVTAv&p@*pgr7e+;kvou=+Nh#'$20Sl!SVWj%(=wfr'U`-U_I5)cJ!2oRKAR'gCGs[!QJFkRO=@<kP9kQt1?^Rg<N=OgC>mZ!T%KWUF3_XbMo7tO7^u8_W>==#5Z.,$6#g2"
       else (if block < 37 then
        "QRC;EPrDXW^w$Moe)W+<W!c:Uf..NvZiKvoA%'XiN%2qknfe26WQk$Kha[^`RLTQ3Xfm<b[M>8bUa@?1Qfk[[QSe4ZV`mqAM;A@9O6tr@Qi#bD#J.SeZ_B7rjW0/`ZcwBkO5HNagH/F&g;[1[UV4C_#Mwp1XXVW$R5Bb9`t%:%_RsUdX=C1$T$.6.X6pL2cMr26pDXo1f)&uH]-aTAUYvt4Tt!b]suPSEU(wf6jUeDmN6MCN]^Y39a]!R8W,LJ;^A+%XgvnwelL-f'])%JFQ,B_VTE`5KS,MUu!MXJ#rm)dnRd_T/f(2(C!SU3dU+*Imi:)QB/&KBX$,3nYr_9o=Y:R?DmRLF3ZRiXd%chFf#85cXGiU6B#m_u@!PW2,Hc,wpL,npilaN+vL#W4@jXH!7R4dG8a[R/mOO4*Js==sA^ADO%o,(dnf%(&do.XA-mUC=YgeW$fQI#Z7Wnh5db7-#at5U.9MuoI:YU#MfiwdR6#0,h.$QA0wXtb!NQ3%18botkI^?[j@f,GwwgFc8KPI<LfW%F+f8%Ll>,ig%1[OC4[XXL!Zd7Z?*S:(7TXO.*tn4lR]`'m]+%GIm`!N#vq!PT12QRA$f]lpeZMNdk,Oqj>ih$Y4[]&t@;+9%nE](pNN!N$#JRO=WvqF;9fnkHJdQB%?s*=@]ncqj/Oa?/=h_-BvXjm`H&l8=eF2rnRWZcd,hPRf0CeSS<Pel&m=i`*:3i`_mMm7(Np`ke1qKf**<n?.=fti!TUWpSEHpJN$5O#?.,l:#-^h*k2=h*kuf%N>3[;;1Nl#o#i%GoTvEYqZ']S.$PYgGN+0hUu.n]$m)hk5fmI]'`/3!M1AFib<Y;^$]2Gha649!TINV!q2L8!pb7j#R7bIj?wRej7oCMK0[B,r_R-ltGm-]_Q=w2XY'=tKAw!ZQfCXut58La!L><6_*ga2n5<u9aUEwFTcR`'[&;&#W$(t.Gn^QOcqi$^V!Opisnr>8`[UD`X:P_!hadn;RntLpf0jVon4[v3bsh`fWu+JKb:Q3EMrK6CV==d[p)!])gFFp<o&jq5q_Da.!WFd3_e@]BbOC87q_v!IUWiROrt9FR#9JWsj@2l)YQFwiU<^)XitC6c!K'AiVCCH_t<n9F%L1/K/HXPw2qSWA!Ld*F].05p^Ak(>_bJ(+!Nn#mlGl4/ZjQILX9Q^wp<,8Zf-s5;#3uKv!i*p+roX3u[RU&v.c_ZO!j>gD!oqs]ShV2;T#LgM[RSWJPrDL0sT@W9P%=(!Y/(/CO%%F/Ra5C,Zn)Y,"
        else "f01AFmXnOE',pN5$J'kE$MNup%//>Y'#OFr#qQD:Gl11)`Dq?wbOC6tO,Dapq%gZbL98stT>(+Wt0.(!!X:=mr*0vIZPtf(mHZ[gZg0(!+U7YW#n1&>#1hU)#9*I*GpG31W^75ckXK:)K[_&8])G!mha67G!P2?,ROHiKi_cfbPUYDISLMewO!]GTo1;NvM8KA-Ts+A5f+U!)mciU9f.JvCU]r>Z].0GUl55>[O9>f#b0v0a_^O^[M6nBDL<gvKq0uDSi(%W6qaRU2TFRJKt:Ed1!M1)^t+oJ*kXJR*_p.;4cM3F&ZfQ*4WX6<mg>6H#]0L3bS#Mru(`/r`NMsw4PP$+/OhlZ+O3R&Fk:%>2iwQ&2j$!S`T>QJZir$<,(!UGqitA^G]%0q#!pbPd$3$LB$.emU&,+#pkX@Y3kYbEmY:?'EY:B25KTDMk(#%F3#MQNg#MOi[B@aCsBA2FfDVCEjbtn,<4M&a$#fG[)I`+RRJD/vN$/3mYR4#5ssOa0UlO><#m[c`P*86og#J/[Z#MQh6#TD/&#TEX,GhbUsGmjvR$/3;##g<7<#n-MA$+ecG#iJDX]L4cvs%+BPr_hhlT#Lgvi=Lk/U-J;=Kf'PIa@ShwTewqwV_q..RH=Plbll;tp;rmf#5Zgm#m95@GjGUaGdmsmUYcb@^=cgR#5Y+B#ip7CGfU4LZ`vwV,ML;k$6HfUG7Nq;qF#1HS([oocR=baT=lL:iT2ZKj!c`_+4A'Ug0]97c0_7tr<!`1T>HsO!U::@W[G%,tO.,Vo%p>:T'aR2UYn?<tR30CTI'(.+6''+g0Y<>'>h<DYq]?Jp(k@)_<6aBa#'$HN!?ONoOL,@KCg9bM#7f.n6IpsOu4p$TJFmva@_$mS1EuV)[<tY#m;0j&-f*6G6[-[#nTJa#o$%pOtg?.dEw]eP/nlKY6sv;]*<aET>q_`]+vkV]-^h^!P3;/P:*b]`CW(aiRjnFh&@9j]%Kpm#9Jf9YR]<'f$@_h],i=?TAG;YqZR=R!PUK<$2WZ+^I0C'-6ALe])HC(]*9@+!P2/BUF2G='>gkA'CsWo&e!q,$fi=)R4!6Gel-hRSE9l:u/pe[o$bGLiw^l,`R$9rQ`qv:*lJ3vR4%XKb4(.Cm0#3%]$>acTFUaQQl@o+TE`&Pf&_VU#9q2WiC7gt+Ss`A$/3)pQn^]jVCh0er7Hf1iSKNwV&H9c],W]u*s;^&Yq[3U`UJUpVF&g#k3Rj:Nt+Q9]%gKi*lpZks#h[G!SSV0'^-(M'AgA1lUF%.jX5m(")))
     else (if block < 41 then
      (if block < 39 then
       "ld>@6TX>?nu0Z*^Ze!:`k/SG&k3lpw!SRcp%L1`?$F^/5UVIs<S]PhTo6O^Jb?/2g&D$/5f+&liimQ/tj$*i:_ZG<OZfr<-ieYBX$.d@GpFSYtip*rsZbDhLZ>-VJPsZ(^8HP#9pDo,?iqW5FgwL$2mow`M!lN9UPG7R0V`lXl&D$13&`bmRha3%NTEd(cmTMb2cTE37X;)>uKX1qZhrEkl7(T0bQg9.if'fR+d+4(mX=(*W!R=GX$.em1%)V[)Zg3&5mgfQZNZZ4p]-4l.Y2Kw.gNlG[)VWq1#pWkSr76hfa3S>ThT:6)QfFJ(s[mY@MDapIMD`dS'>ga$ima+viq1#q!TnvoR4![Q5.4fopZ77;akZ-1aT7?PWBT+JN@jsnQe#QYoB6oGii/;H)!Ni3#eVfbN[LA%`q&5Xa4#v_huCLSgG:JBU^e]QW$J5tk0>ik#Pt8+$Nh7H$Mq'!ZbquSOiLs%h0NA33t%cUKI>Fp&^3JV'(YJ5#oFYi!T#I4'&&k=])gXdTO-Eo'E3uVo)$.=cWcsFdc,)lddi]3a!E:rrlu,.K@qeW@cR29mn'f.hW(/Yg!R4vg<LDoZict+argo^U]Y2>SMfXRcUDj+N@UO^(=q,iZj1ao^GC`,::frhidmWI)o)8+Qg.v@oPZ%36f_:-iihS54VHR]miaawk@#MDmk!OSNNaNHS[J_uSGE@;j]nnm'?6l3dbpWlim)meT>rjVlQi=IX9]tga@wDr)8aih$0o8_'%ZuVmkFaF7+U-dZjVJdQU^d8Zo/HSZRjc*t(9qO'`:0?im@f)qe`Qr1%)4I!q4/r'CLgA^F2o9iuJDPlsRK1*TH?SijHFm4htn%h[hbdf'AO!f@#P6]3$A;)!Q2QEst5OEr3reS4;<Xel%acel&T$(^)f+XXD(0OvC[6lN3t'W<<GLL)C0gs()Ykpedw,_FcQX+kwY;]L5&_(^o:%a'MW+g?43kI`o5Ok=RVG%Gou*ekW;OWX^1Ybw3E^W[v6*fKG(WWNQ^lU?KEHhXdfprABG/Pn?S/^>s15!Lc57nkG'JfKG(hPe:9C^EnU+#0sMZ(ark>h^o;Mr?[AgMA?KJV6$+@hUA!'tn$$.UXFSaksac@mh>YPM9-21Tu1HYlm`XLbJKX$a9Rg^X(oTMoj<Z>[mUJjt>n4u8bb!A(@Kav(=%GRcS-X8cNmN$i7!v<Y[I+@(w6M7%*#ADZaaw[f'^sWeHr.`P@TKk60@(`'E[.m$k+0g$dYWt8_>u.X56;0eN8m(]d)nARNMoC"
       else (if block < 40 then
        "]c-@;eN8m(bZ8/s.KZJAiu/<+fuspaPvd[dis#qjt^1lminWY)'_jLdro(+j!MWb[(Y4t[S&<p5p><<IXXE>i#SvCjNb`GMUF>?rapI4BMnjh0k3]#6qst$ILuW.=R-4cYW:UB!bN4ipM&$C$W9Xk,f4QP[&H[Xoi'^mRi'qlFWn_wc`wZeSp&-)mVnR/JO>tp#ROc&Ga%.s)R4G)[)[=0s$23T!$*q6n_^KQRb3rLQYJvV[Vs8ZPn.UPNYKnF#P5UFpO0>N=lP2rNlQ.O)!L>R1g2(3#$J+Q$Zbp-OhTmKrN#wq:pBSpdk):nq9>_'RK@.(b]/*1?S0FVTQfDvlMs4n>X7ZSB[d.A)b5I*AoeckHV)uLngJ0&/`[$@]emG(Cpe?9<(;f<]W#;ZkQhuh3WQYPri:Qg-kj[iepuK$2lQ$OD7E4Zgtt`3m`@w'ofAikBeEjE?l<?E2$Gs?&QlDKtk$':9[PFNN]>g^%kk*HN_Y$'$#J0,'YT'/rf..t2f/n[6Vqu5tPN0i;#0NG^%B@1j]1#mBgJ0d+VV;0ho,%`lg;='Yq_Ela!lLL9gl6ivlVft]LE$E<WpWr/QWiK/i'r!9+R[o[$j]B_R4$g@[P>w6Qd_$@ma_QGKa)&eQN76gdhg45],PVGf*b:nf.2=2f+2Gq#/ZT?#7BcC<6EDO#.jUV#/^g^#p^t;t<+#.Vu>_(U[bcS#O:<ZohM0.T;Dc-^0E[YLF`H;Vk*G)*6OT1&)-TcohNS>OqFVtV!)rgZfd);jX-44en^Z=NZSANOjo!BbQ0?RQkKQFf,JDe]*9#2j![$DdUFZ,V)H^>lUs+b1B**f&_'io&#v]el9w.ftU>7jqD=8EZ:b?h-gWLd$e/(M%j4oDqZKZt!p?<H&/MBTqWUYG!kY'O#6Ks@Za4]qMaJaB^-s?ubXX+XgJ02.'Gdff%*FV;%b'illSij$h`0r+mon).UFYk'o1=)0s%@eg.c`lo!lr<hX4]E5U]5)7hEGN0S%Xi1#25sVn3o@`1W!j4k+mF[j[M7B(>@Ep$HgM5X'EU3qFP81PgEi/N!de?lTqaC`;5`@d5k)Bf'>6_].PAorohB.X9[$5pECpZ#0v*]Zc@:4ZUD%>)rKO1YO;BEZcd8sgBh$B#.C#((Uj*+'$@tMlPCj)hZ&Y!ME/WuawqZDZnlr5awn+U(:si;#MS6-PSKD:!Le5W]+LFUa&Z2HektrOX=tAe/&Ks_$PrD-%0GYmWwdw&_C14iX(7bwXYmWvPPG=&Le@.L*tSo$$Nh7I"
        else "#iHg4#g?O1Q`mP:hYj`!hT0EjVn5cOQcs5Ob5HfRf/@(#Msbn&!j?;*'eEMRtXCDa)V3i8ZkIYes<WSV]14b0+lHQbpDL$GZ7#S(a[]@:)rt--#L;QiPJ7tNiXC^k^C5wGK@C=pYG^VvgEi3H!me<!geMZa5JEUp]-X#BaZu^#k?CfUVoUU/!P3@a$Grdvdf[oLf$c<$VtKn6b0O+n!nVQ>&0hN/&$EBLt8^h:#Mv4&(@pR@f)Ar;Qm2)Fk4s9Ff$7bgt3%5qdiu>f!V/4)TF8EK!Vv]XimE_e!s<o,]0JbEqa./f!Od#hQRDGRs@G&Cfiw*5RIhUOsQYj1YnUpuVXr,I]&kk!!lp1=%a7a5%g1emL+1WvO0&NCq<tGeLEmhPQa6.P#28v+%a6nM%d5NA]'r$1qa-?f!l),QXtih+X>.*a48QSb%_+8]gEq(gQa8@o]'+.vqa-$o!l),H_bR`^tuQ4n2;3lw'aomQ&[';@X87^-Mw0wIYKI'VrEi.Vq+,K:O7iQhO3/0bXw;Fwfhgo+)U=vf#QEL9S(.'ng>oeHFOq(VVtmDQXs@`UgGY+jhbgW5.)OOZ$fEt0]+Q:Kg?>j&MeEL@qGK>M[5+iDnuI#*Yi^Ep]'#3^qD44sZ<5>pPUX9.,Kh#Z&/sD'gI57o]'P03K0,nq2X9J8$J+Q@MqeSJZd4?>WFD[<2w0(DS-$Ahml@p'^E&W/_,X?u(Xfv]'-eDu%O0H0%eLr[%I2Br&,Ls*%Drb-_`dg.df8j^TKAha)%*HOmdYGHT=-m8TL#6g*pch@]'v,gh-=*gR4RQom_F?K-+7:j/)&HagC>RtN!I]Uf6^O&5ITsomh(?&]*u6VLbS`#!W@q)'$>uA$/1u=W$N&OK/h[:)Xa@S#L:l'k#t4=-i>cbZf]!9ia[Yb'bCdE#2ZKK#ga2rdc:%:Q9EbT$/V=-gDHH<)A8aNZbs-@k(>2+,ij!E!W!XkVqv(CLXZOUrEq5PYUo!!UaP0'!N'tm]-C)0lRIk&R*m2L3?n<4VqmEphd=;dVvRr0^$:N)N('E),K?EQia@R=X*3RAkQI#hb$5hU*4kpwb7psAn4PKcNP?rPnaL&7Qj8)SbjP+MO!vhpu6+s'Udw#c+k-BPdbPnEX#Qpj4j3wZO1_m9PH#VQlL0REEOMN:MoqFbLaw#^MFEW4,-Eh1YIc%rcJ+;@mg&Ji^PXnre4_=*+TiR7]+p4<!Ob=aWwej7)ru52'=Pi3Zj2pRR5Bn@qFu[M0Xg./`C1s*6FJd)6l6qJ!P3?L"))
      else (if block < 42 then
       "QXv,_!P/Z*]%*0dtTp!grtY%,^0D80*;Y7RgC1KbMVoqE]R:Bj^.^,ZW[vt(,79VA#HlaH#U7r$$-qQk$/3>D'=t-<mf<R#^L8F=-R,H]`lnIkie4O82[7?C`o-$i``A>%,2/raW#<d5[rbw92S+jTT@AseQm]B3T2s?B0wZ7]YEQ3<,ogE+W!iH%/dO:2Rw9F]Zi[$=F9[7Jmbf=[N$mjo,JJ[]ide+LT?K!sQ7&@C-k&psqYv;9sc8U8t.Ss/!P3KUX/em?EUm$DTJk=<M(#oKolYen&)+j/&[nO9T6@TeM(=uBjwt-QU_[FsmPvLXVm[NlLSrZ]!r((Fg-o<3TW843ifMBplUOtCO!5arf#rklLWA<Y#.j;iQiE*:]i<po$lE4oPQkP`[P#A;lUM^8&,vMrhSZ[[c;Ifj)v@jXZce:]_GLd'bXDuqk^J%v'F(HP#2Z_,!m?0u4Q>j1!l%s%!lsJr$,6?:[3s?tMa$V(8+*g&!jAjv'!Y;;Zn$'uY<]q$ttgmDYr<>uYr;4)8?/C(cqh0us@62#]1?r:rC:`*r'v1h*4k3df#s*tha[%/m0]ciUL:=Btt`)$$e/'5Vw+e/^/o%aYUQBl'H6Jj$Prta',KUi`mcv4hbA&/`nqGtZU_DSn4>(NohsRe]%Wi.L,@QD&`?=>$NAOIg>JOUoJrchalpJCUUV;S`EGQvQ7^3:PrA*N-GmTT]-BW0X7mp(m916:5gT6aiwC4^q.DS-Oub-`q+F#5r(AJr&_&-YdhDGMUJ%^4M(]/,[IbLUi;ASdo,E[LiAdhtOu+9_./ssb'Cu*Ub0j$*QiRR;ma1'Bg21^^)Q%8[]/>]5lh'Y]]_7K4YJ?th!n3a`f%5YJl=bn_1('%QZT?H9k6AT=swnrot0*HUTJl=OndOYg8?U-.PRASiUL(2?40lZn%cfp[_aD,mMrpuvt(:?N4L2#!b84n[k/2r_=2%Vi_L+B!0u.$crpSUmt2!LjPIjUt4r<^7ZXM)'-5,v?Zlbu@La$KSO%mS.W=g6gp1c2glr(q*+VrCVdek9ilhB[Gh-_u9,.b.WQc#Bg-*k?>%_P!FRu$tU,g5ePPLpqW;Bjh(%cchFKeZ5UT=Y-;_ia/2ipv28KeVv3!To_1THGv.`f.R?.+UN!Mfg9!(XCj8ZbrFLj`6mp$K@*w^@S``L_=RAYZ8LV.L%[4QtZg34PK?e]&^-.Xv>f$bXO1vpeP`-pePkk(Z(pP_U-$.Fp&+$g>oO)ltb+@Y:PL:'+2N;Zepm%]j#``W[l=1"
       else (if block < 43 then
        "*t0>4q`D==QfF2@MD`W[)?/)IN!Uu4gBb4bia6rlU+N1vU+P$BT.RFqZRa^4W[lb#X!1:%W[lUsbQ<OIMP_gvT442EP:X*=P:YAk+m`6LMrp6`l<=l2)q5JE&/qVLh*jpGO8/nto`4Jdjm),aWb=?648u<0&blVo'waR>X5+WlRkZvsO9vN[NY;O%KC8mPK0#BRZid^<[qY0kfM3%#0w8deT5s;'PLhdeMd^-M'(0gEFoTm!Gg!=sDn$^VhSu;na@'1'!Od$oU^ih^<vS+mUaC;dY$S4E+qMH!FW(>lDv'Ls!TANIOXKfJ!P/YfVwOR-[P5fYe4V*a/,%FNO3SKg[QEvoeObarY?&1!%LS+QQY<mlX9U-hcijaSd:.M!_ZEX'Vn.W:_Y9/3r`G+[*4!Khin1gfX8:@#^;VujTGAFegh(N/4Kc/of(+QvShV0cpB]N`9<NC$olA-C,-p6`Qn28ck8A,M#R51h?H0jGT<9CNn5UXG58%26GHQZQS#dY(M'r)!lK5HhSmMI3`)Kb]buDd>1>7I8YQXGUO4d2_YqYr<6E]9[S*L*dfSD8-1>X`(58$*h=3g>`^Cd[8MDW^H&d0C,^=fbVUG8jb`nrMH;Tc>3dc;*]`El!!Yr+K'l:)Z<YUd[6^IgB(s&*vV)&CAw%+aMDj[:PW52Lpe_^4<plMeE=[&bGf_!0lLTE?D&h*bPp.kC00lP?=3d:3KigbIsHeS7tW!Mwb@k$;DjPr0BfZo:KScH1h<j?w-['Dg@(VtCNCQkBjO]/5*!b/wNEVq4'XQjv5)O;9#Ht0)bY9C?E&RTG<a2$/3NoNsct!WC]JY<&p:-+]C7_K@$V6OJpicO5K1cU8YO!W#E:!!!!=!(D7j!/m4J!7vU>!@jK9!I&s'!Qgbw!Z6?l!d*5s!mg[u!v69q#*K)3#3m=4#<j9+#F#A>#R1Gv#^BnG#hacS#r#qW$$daS$-3>C$5k(T$C;!O$Oe;:$]AYw$i+HT$tt=.%(?Q2%3#XQ%=SYo%I!6G%TNnt%_ZW0%ig@>%s)NL&(1nk&2=W&&;Uf3&Gdm,&VhlI&gV?n&v6'-'/U8F'<j&G'L37j'[.1-'k;6J($dMm(3:/#(A/A+(O$S.(]f`.(kw.B)$hw[)2g9X)@nWj)O;2s)^BQ&)l%W(*$dDA*30uP*A]Uc*Q&h$*^G$Y*it]9*vm8*+,LvY+7C4&+BTYI+N5B++[eB,+ha<Z+tS1D,,$+8,822(,Fgo7,T.c6,bgi/,nlim-%wPb-3#2T-?UQF-N,2Y"
        else "-ZLE6-gH?p-rlr;.'+aV.1ei&.=3DT.Ha').S`@@.^+TZ.j9[>.vv+$/,C]P/8$E+/B^LH/MAS`/W2*u/cU]U/oQW!0!3@v0,dB;06g%K0A7vo0Ln_?"))))))

def packet : Packet := ⟨page, 32098, 43700, 0x120f0a9c0c0b9a089b9907030497960e9895941a2a931b9291212722908f20268d288e8c231f2b8a89298b881e1c1d8624258584832c87828117, 0xc0a07028a0d8b8904090305878688850806830b82018481, 0x80a048a050089880b06860387850709028382018481, 0xb0908018a8905048706860288850703830a82008481⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P19

namespace W402.LongestPath.Stream.P20

private def page (block : Nat) : String :=
  (if block < 48 then
   (if block < 24 then
    (if block < 12 then
     (if block < 6 then
      (if block < 3 then
       (if block < 1 then
        "mi$/LqBTb=++r2,+U%T]pa/(+$`F-JTr?TOrX'KgFs0?-Tv$!0khCUFf+C$mjqEVD5b`*]nhf3]]BV$P$K[.1'9)==q9*6gooEE_od0SN/OfL_<8l?*(oD`i^LQjHe]S$Vj;)_%tC:!:=-9%Xarkc'[S^U>hKXqREW;dQ>@C:c;:dJ_F))!#HC^^cl$cr)jSAhoX%>Su1Q/0k=Nnsp&u+.`#(:noRbe(g_Cj!`HP4bvXJ2t+Z6aSSmVXABJ5mX:@4UC^KwebCS>kL]Q+=gT2k4Akr&40k@Wj/rUHQ$X6Qm`S3>E2[GUln2br[1#@5p??UD!ttN,F0b]HV4*&i+)2Q6`!k?>'3i_t)]P@203!C,G]a7U,]#Wd5dq1LL]MES9Z$u6X<+?Q0veHaa+,kj2D1&rqOWpqK1g#0D*+AGAHDN=YS(r$=@@J-[48#>:aj73R=3S$tO?6vNleQmt7D7nKU.UJ@KYI#hI<D^jG^Z'TE6^+AEhCkJj,pXwrgWv2nji1-!p`U.V/1=Iq,WFTw1LD`HZ;%jK3d)m#/rT$AX*o>Z4Q3FBupO#X,*&$E>X()@M(BM@J)fYuUPucTm@UM^YKmv5<odd.'IVI]qDpS=)Tg$9F;@rJ(,9T#bCw7%SSXlATlKV1&Wd@wfHC8^($6&01:U-ur;7ebGZS-2WivV4>+uDc,D%sFOIPj.ID&tB_sQW+wju%@O@=6_pYj'p/s`7>YT?dAuCvr[%Af@an$7uL&hhlQ_Y:HvcIV,)&J$&sP-n.%)e?lF6q(bP;;CV/=JWK,LokAZwhV(SpWvH&$7731U@Pu!Ci(&8lQNId$,8rU<YFsm`P.f=TQKfdmSXgn-jb!r)0P^Sv70NulM!Vm__3;Ye4?cr`T=rfwWR1]W@/5p4AcY]1T`o&oNY+hPX<2fZsYD&LQqMmWq3GnnT4@#1_X!:gT7;/?d6cS!WiWh'd*:DJ`Uu[f9e$8/$R*%Inh0ejY#I7:=LqZM7F`kD@8GEiDP#/$;&j/b'.nf$>)jh:9IDV<Y's=Bd+EahXMiV*=$oe36,wHwc&kv_<<ew>rLYYAk/4rJhS;@NGuYbq+A921F1fXcpgR[[/Y0qiX5(D!_anq$q$HUpsi'#<stAchg)6jj>'Q*WHU5r&s`)m'!m]B14sD]E&U:U>t/3e**8u!j7]Gf^i)d/fjn,IXtg(&`/fhHZF`^[qU)fA(o`r,0X8P):MU(A,Bnd'ZZ^Y^Aj7UP+Z_eSMTSOtEk5%?2ag0H1jK3MVga`&IQnwcO1c(Zcq;RPw"
        else (if block < 2 then
         "q/#)Y*32E]tM.+>1:qd-ju1^P(<HNU6A,O^2Q3]EiS4_2!LtBZTNZ1f;&g.u7YOYw6,k`rc@UQ.7/;q3et8c;KB0[B,pMRkOTu,p6J@fM$7N2BmS[Gdou'CqF;8XI+=@9L,FYDs9#XZtcFd-jb(cBEnajG2pRM>Q7i*s%UTEdEU[sr^D^jI9RwpFkkfTPBsM0<%+dZ]qq`p6qk<UU!92?c*qw4a[rN^XO]$eJu;fMRAaM/o+qZClRkq1QcquDa8u+3ac3hP''+HoB6KE^p#Zc=s.toNtLMWi`H_A3/T49DIW-bf7ltQ@,9de+3lfmAa7++[t%R*;6Hi0)Sb#mreuPv(#r!5_cdP-4r7j8tD9YZZ<mjeckjT@g`u@-(0#hDV1_4V;DtQ'f#9Kv;w$d6pN7tNPl^EpR2d4c`?]nMOF$8^<56?E&-Yt3,L(;3hkvn)d0^p`oL-KP/'OJRQU#WHCA$?DFpQmcnHRHtS2_,CbYKUBHM/2chfn>SZ0aq=!/40ZlXG#QoTL!&C(>eG+YGl<ku:jdjHW5PanbjDD'fZsNrV;]7t%M[2F]Q3Crfn,XG*57[`<on>p01AZC%%^)d.#K9Fb0#vL0V2lT#oupv:rEv@g<+TedO%#*+:BKAP=JcQCgSV,3]t@[UkC$Bsg:nt9K)L@@PA#Un@?>n[<d,MCf:5V?3PopZK2Sk+U<o+jaY&R:Pws-C:m:ntJwm0T*1!1Fl&<cD6oic&_H:DNV(gRcpKv0ko#e9_Z02XDM_W0-=l7,)BQ3kT=7pBDXXYaT'$!,0/GZChNNiIcg_OGQ)<qJj0%6t+Zl!`O<cg%)?^$Ebm$Dh)BQo;iD?PD9`B.buP^(JV(ln?S)IQc^I#wWBn7M2QEt,WNR[u9%6jYaTNqUm(Q6YHT+]ra`L<avdL;&v.iNMuq86/_N/R#f6#e(Dd+DB=,+6q8/iN<t;/9Fk7K,>%[(Q@bS@`%t(JTPYPDA0J_-MhXs9KO/GV?OW:aq4Mue&!&$+DB=,+6q8/iN<t;/Eju?S-rm4rR23VVHnud]=D<@Po5AuV/b8aS!?A!DA0J_-MhTKN)b4[;l*D@K>m)O0^7m80=i5J2Ppu4%BHPjiL_g;7D8_sPFWt]WPw+v/Nh3BE0sf/h&+HZX8(mk3CDNQb@%Hd;Zw$*JI4XN,u%Jmnh;_t_*%-Otg'eUg;7aJ$>`tB5@`ujbowa&gs)R2p4hH&9E@nm1G(iCYIRf8nDL2G/(#dAn:T.j@8GvuNV'#nr/oZXS_CPHp.<q$0v6r>IHWi3"
         else "+ZZ@Co88n@iNP.>jIKvn0$[7AG:-`3f53^*fgWu!+TSSa-,jUSK(bGgT-^KM@b=n7&ucG#]$e;,=lHH2U<m07[As?wHdUjk#,@?RY's.g$@3&lSqbG3,t7`wZ2.qc_6>v80leTMKGua@[s>)oQg]$0MF9oc):[E0F_njw>A#ZYjG7EC@%6_o_%B$[J,/w<6Jh3A*j!n)PI!A(Lta/#Mp$ZuMmO1[iN<t;-t'?iX8)H%D*eG8kah(D$?jiO#DbTh$cWYKE0sf/2!6?+t`Qme@%g(<g2GtndZ*$T]`fISQkZ=!t0P.gQoE[tHOn^#u9=4&q#W4dcT6Gql&q_RsQZb!V$*Gb4U(:Vr8PUr,72IKIAV?na;2'EjGO(]A.TO2Uc.,t_2QhJ@7Gu-%HqwW)1dZ-=HfC7D(N@S8YD#8-@&!UaOZ^O_3c+OHDUJmt0l3J_ncCw!#^Dq)T52vg/;s5/N1'T/h]V;7Jlj+)?XQ'hH1kRClh*>X6-Sc`rkCl++)WJ9Z9K8h?k-n]I+vL-q[?RmF=%_R-BZ0P1*!Qr[0d%po)SX_f.fCjGnj,tU)i,^m0lQQ::`l7_0I(]K31mqS11egtQ9SkNdAn9:PL>$L*TfMsbGuX5lkuh:;I!>'6Was$UIrQEG0=mP1erJ;?bmD:K>kX&Y$gg/som`0ZkB+cWW$SftD#Ie=$c_YSn:1@O]L)_A6w/buDZlQPM53/6^dZ,T[*.0,$G>*HD4&&udt5]eT+I`-o,-Gd=jm`?^CH`Hs]OO@Let#(CcQtR/5+<trE:m:nt6b3m$ln)IZL<gu%Q'fV+2;SRi%CDUX;d:2W+O5Z!H3%hL?aQVj!V<=ZCUwe%/>`q=&Q;eOQS=-G]dGYwSIe3ba@p<wps/JW0dKk0M%koKQX^n=I1$li/,KIP'<d0j]cbeJ5]hwkt2j'v1.1r?a;2'C7.Nw(E87vtV7Pd.Ri[A8q#v'.>*HDW+jp@B+b@FD]=D<@Po5?ojkv(hX'E<dtU-fROIp7Si5Ne:%kQ@jWPWWPd(/-XsX^VTQn=gE=#UFFES.=[(-nH%bh1S..GHR]s-*o[XIjqt@R@B0Utd=Q/W2OL]O'KRi(@[^WQF&7>E$>mdJkM4P9b/RSgMpH<7NK>nhESs?.7[&IEpSL[b*LAX.Nhs@71]Ud2p(LN=;HcKB]<TGlpZ7Z(@`shk@r97:X!&Gt:c>HG@Yun'9A3d56e7-^'';)vG7g4:iZl0S;XJ,_s(oLerfk-b.;(]cP_WTvd`D0tFoKXq[kHU:_2l^hLG6"))
       else (if block < 4 then
        "_+tUHs!w95aE00iB<GdA=Yvi=n4X&T4V>V.?/^YZXdwJKR4BeHU'kP;R`0K5A>iZF;N!XjLta.u'=*[W,WO?]E7@D.WF&M#`GX5@HCPhLIJTo4le2=6eMXB!6)tg^1tmPV]=3W8'm$'5Y2%dhP'8=aSeS$+eSd2$Z6PWpn6%PsluA);iL_g;:HL0&OAq[aA@m.s/b(Vf?u[^.>*HDW+jpp^8%fdX7c*h*^sGv-UwA,$*<_#LT:^gmd?3Ju?+$8ZkNefU+(M_C)O,ZREWjae>>q?6Sh'_.^sQ.MZHW1Itu[$6CT2c)iZTXRI$CQr#L4$h.l[8e,ZA!/iBJgR>w*gG5]es4F*bY;fWcN=kV+[hYJI_$m3'62(!q-Q]lvNW-V7?!..'jU(&QKGLM.we]dGEf<E^XXR-Q/4<HwX=bYj[9iYe(wL<avdKhv]4DA0J_-MhY^:RIp%!Xq8fnZmp/hkBT%OD.m4:eoRF=`E/$%+@^R8&db,RFDC^WEf32XpSd;UhmlLm+G#_'bBPSFi1Kbll!w];$#8p;r1J!r0Rb4l0>29g`Q5d78'^AiKeBAqd+AeoTpmTI%&7RY>NL&7Jlj.Z#-Gc:?@i==&WDci?oS<(Y7wlBbat'=tH/p_ZLI*_7b@qKh7dpq[6]rcXg8pPqaUi;rmFLa&RtF'K293iNK1ohnL<FY>88ML:]b4X4-sp9/m6KEf21wZLa?9)d_5=Z^<i8#Id:B6sm^O?/^YZPhO$iCGftkNHm5bl]t30Rcf[73oUN+7JlS+b4lfDDR]o3;0lgo9p@j*J#<npH5kMGT%hGR]1/]7N0*GffO-IW2Yq?n8]NGTeo%?BLta[;?bWbLRUo/o-9,pO]7kFwE7@D.Uj?lo`f+p%_7b=`X+7hN]$>7_dm3]5<6N$_1aY&Nk)a3R]I8m41SF=u$TXcb4Zr$:jlANY`8lPMX<6Rq*O7Onq,*=c3%eT)=`=;W_7b=`,awQ!`2'.=r&'j!!L]p26%0:Mjl:k3<8(/^84F-MQEuLFgS)`lN'Gn;A'/MTJV^uYa@w!v]dGD6^#)eB8%hQ_F&o8U7Jlj.W$5ICC<jPvu.W%=&0^8es3V/tu#Y$oFowkL*m^IeJnvfd4C_Xl%Qb[.Z2ogJ=Hv+o@V0rr2qCIGJmk_5-nqCXg2Gv8i1mqWK$`66qd<,ZdblSvs4.R/u.[Dr^;Cmqq#^4W@,0Is_'#R&`5?mj@+(:c<HwE@><)`!>;LQBh:rmO`H@FK7AVYIA;K+DAIIZC`jQcjBf%8Pof;RJdu8bA"
        else (if block < 5 then
         ")(]*K0Z3`-K]@8(F*(sB7?sp[LO0,[=]l-HH@JisbeIn^[`n[T)`^WP.LlO4$2.c6CfYu89Rle!Krk-Hsqp]BUZQBBJa);!3=LEi2a<Rv!P>1)(D6MQDNW1(4t-N%[mvZ8h&7@RZ=EXL:XrW[SV!NT6jbSeGVa0DZQ&La#*KNu.gJ>CmGeZt#*G+h4(CPUp2ISr%ciYd)/l1Q8wqNMs6KsQ)a,'QX20&<@w7*X9%BB]*cU$13$=*OJg.WDCK;>CQ?VBdB3QHmh#hSsS[&[l9S@3Jq4WU61I87feRp6kP0TH0]!aJS#%S@51$n^[hZI3M#v;'`[u'I8[A]eV+JRQVi(g3].T_S^!jwX/.Ncc-)hn^>E*2_w#*(B#4?TAbRq=MXj@OX22>]OhMQ..%a$n>=JILNpq^aN(-SrFnUK>6t1_mOoJ2dO&lssM>Y6*?-X.3Ld`&7J1@KaDNX/'P2QO;nAW@jUE1`FGXWEta+[r/SBaJ%KSsd3Du3iUcHoS^Kn3wB5sjnTZ6B2+Z?UV*3,%eX<m_^[PUq<%Yu9e.!siVvnnnW.1`rYZi1;1)06D8+Y;C*dAcE*dCih33f_sC:1b@=]Y3on1^J5@h@>&H_kK4%8v5toTI$`TYf2I#m`$;S3$6a8R2iAv2n]:e[CQOmav!(BOBgflK;*;K$j:JD3aO[Eo094&*4Z>F!L:foB-/Gg;aI<%-I=5gQP$-#aD/Gh2ST8khFbGhUa=d)L&Wqn4Nk_/BWksbreKo5E-^HFC*s)]>6^p_bI2Im?a>]2`PZ$Cu4K14.we]2mfLj^O:)!lET_[$?^H_4Fn6m@;7%9-]]0IvwX9LC@@BD3!YJH4.V,9@5.h/3r<o=<KGIrrcUBFNYm^V&KcZFImg>qmrO%X>u_Ene,(5D4vJY?$h?CsHrTB2_ubiQ[Z,%g$b+6/ekvlKl,Un^rF2Z0u=RL06(&AH$]prd,fWfbJ7ViiBJ/aNTBNq?l,jDl#&*WX5u(Y`)(#&BIRS@>v`(&<dNp:/!WMHDDULH<<LvpV'Fc>)m#XsId5w<c099sSu0t2o]og;HDQmtm>b'Q+8N#4fRLKvKTDV`CWph@g$a%#8-PMNrOMlwjE<fi@1X@@jY>A9PGeP;MVm.A!OXsH:AnOdX*ab_9:2RvY*dkO@4@rE@ilqZ`sIVc=IrUI1S,_s<1]0[ON*.C`6a?nn3e]k!sm5Pu([1qFXYt&HU6!Hh8^hAFCjlb+HHeQQ6`!k=`I[dshnF9&&?I`oA_+*,Fj:+Qa0-ln9Y'#3Mhv."
         else "Jod=!rU7W1;S?cCsL;;!j.s(:ZL?&>:IS2DPr^kvh9CU)`SS]:!1-l-Ps7>kgBS2J-ZltA]$hd)sV8@e#Atm+2M>1[QGEL=+P3-?6-LD1QuYCu*1Fof&n)w)W5f<usRA8?sV6EvB+5Fw>/*!pEk^ONQp*n<ooEU83hl91.-4Wrqj>E)DmWBfg0ku0%27[a>=R%^9KD#w)YB16,B*J?tT/#CEgPMb:r@=X<q/g0n/qQCLF#H*E*dFi<dni^_Uk6#3!LMuof>tfUKteBsJFn=?(.`nlc`!DEX_kAe:<R[toU]]GT7d;toV@d3v_vgHlm;ImI@DT]_,[idn*I.#TX%-0eBXGf=3>?rCLs)swYUUZ-W[5LS6vSYG-P&-VF4;`XF!wZg8V64<iieIJ_YIBP7$:qVqru?[*/38w-Nuo0j^rf_TAS,8rU;0;-<4P-wZHmta5rn,]DE4jm,w,8rUD&'fMoaocB/o6(nXpa*%3T&<5st^cQSLg!t-&r[cr>wR6=PJ`>fp<(uK;m#?J;T*=8rS,'o4DO$ZN_p0eR-&K7;AQe!KKQP_I>_]MQQ&bC!T?5B)L#GP9@5.`:.JBi_Juud>/8vlX>u_C!`Uk>7*k74:Ys,S&$F.-@[>0Vn3ZtnLcW?_/k&0-Gg12C?`gbF;c*SeJ=tmU]D['Q.(tA]RF7#(LsGoYTccm(0Zn+GedFR>+.Uc[0c*-qova'/:4fO1?vS8KOKn(Zd:ebK!mZCN4owF$oT`?v__%eO,p9)/FwN:+%Xi0H(&QbSZ#-Gi%DkTVQr&f[F@Y^M$?jiO$<Jh:]dCgiNHqeR@Uf@1X0rrvV%pN%(Q@bS@`%t(JTPYPDA0J_-MhXs9KO/GZ3@pR7erTC8WjV'o'MAh]=3`00S?i>lFe_'XN78N<B0tm.7@#rNELGb%Xj3S^L8L-/P<bSd33ceD+hMC`%g3$TC-tMUmbw(h.BfCNNXwp4P!^G&[o>.8/&SEWD]t6^qXBoTIl>(n;Mr(;9*Gk]cwdS@#okG%C7Tf'AVoT]a`5g;Kn`C<Oi6,5u!R4EfVJ'_EshoJ-N4SO[+g!X46wUABr*NNWluY__q2S<uD2kO/:4!I`m&rYCW1C9*U'G,u7K_cZh72X5p)nN&W<^%5GbA852v<s`8Va6wm!)CFQ8=C3-H+5URUrM%*(U]40,EE88.2HlDIsZ,^!Jow%fnI1]n#l^0?2TRL;p1a<G>u%?X4EwN[#J^[Cv5o$b(fRjoI?10YdJ_4BwcsM,skgg6B&KF6BQMXlRR3kv>=IRu,")))
      else (if block < 9 then
       (if block < 7 then
        "KTFR%o7k9%]dH,%l>850&qJV__XmfAf5*W)fg+AgMNrO08Kn^_JXh_&[sBVSjC%n+q>LcPtW?>FeNwcH4fiHumED=gKfvNS=#PnK.+,L0<O9qp(N3c#Xu9aU+YBX[5S'Y-=aDGfX(N*?(UlvPT0:s'R!8ZZg1j42Y?+$<RS[bQHkuM@A-QWha#B/MTNZd1c_Th@$V50^PuS0NL*:HmY*'f1La70uM,#ocl^9ECTkE#B%B5H,Z2oh75]h_]JIRegE89eW1B`w`)lVF=WNvCJmE+vaJ8;eVHOvbf#8=%_!V<*QMQfQo]f-FPa'I4/-ik4Z#OJ<dq@Ut(O/%!j5rh##n&c2c_3stb@,0KKIBYGT.-3U?h;LdUr4n-6eUUZ*DY8BP#O1_TM*vajqBvd#58j^IjT5rk94=O?X-!o8U4laYJIUI//!3j#P9cTPkgR2vX9[s&*OC&>MM49dpP*cNGiQN%t8$O/nnGn,JIVH=a=eFA';Sg2S!=qWM*vm-]=NW$J,3gZ6]P:jsr7_fUP/#mm,csP-8bTAYVXW(3Bb,Weqw8FqG_rDtk?CL#RBQru%<*1&#bQN=29c=9c*7]YK66];&j$-NCe/4UmbktZpFW,8)&4oDWaeb^s(HkP>T._U_Kf=9FU,!3BgU=Wvrq8G,=ahNvK1E!VjgB)7TenXp(dDQQ&IZ=b$>!1-/7+,F,Q;&&cLN&(Uea!kt4Lg.h%:h5nI^@,0KWRR_A86`KA3)%*K1QFfSN;T@qrr#ejlj7nnjiP[Po72GI%F5o(4VWmI7nC!4mVAES4-^2De&^]Z'$pHHf?/^Y[4G.^j8(8v==:Hb(@Ug]XM$a&)LW>&OaYu0N81(8kn2@?6qe+BIWC2H2qJ^rrJ7OBEiYl>8Tdc2Y+gp+Xmt^Nrl`8idodo#%&F%@(sRJX+^^Hm72^=enV$`(j-8v4JZ2ogg3b't^.&V[P+X&?'a+JW.qcQR*2lu-^>V#J)-'Y.=.+*+>sgk`@DbN0`qd^Fw.qB7m:jV99rlI6uVewt+GVN9JFv]%YE7@D.W*aD!sr?P0Y98PO]dH'K<+rUJ'C!o+3=_vg7w`Ymf4Mr+F[T7^gVA*>OZnMoj=C>;IUur6XehLsq@hM'9-X!Uh3<I0(S0e>eVDj;Zr!w9=Hf;VX$BTmC<kWRfZj'Y?pl5f6sH/!u0Qm%N]t8,=W-/jHakA3]f-FPstm9qg/(q:LApGv)T`@kF/#C+ajL5lIj;UwVW6OOu%eo8)l-V0og#6/5A(dPI3)i#pwo#[(oc_$#AFD,"
        else (if block < 8 then
         "t?CpFedEt;I9ZbN[_hi$C[ZnQOFB6sY0JCPK5ku^]](ViCGftnNIDUWd+9.MORZ1JA/n`X,5YDjHevZ7D<KDP?uUG<!2(gCE-#*;eW[.LSeS)6h@s6P)aI*HNmoZ`n2Bu$:PqrDZH<ZwcDZrU$_@C[`!sUEZH8JpL$;K/3(ULq.l?<m)?XQ'hL%?Hn8djG<IwA+7E90_]cwdS;q4GLH87?SarSYtP*XV1`JS/-6ED#//gY`+6f+`=D/&.[>q)KS<HRo2`JX>gfP0Co`[oO`1PAeK^twkb&pQC#9,C*GVn(pCp@p!TQ9]ebt@SSs`@TNXVr#pi8dXI&N2S&1QV4C>iJn.`291tX'cD[p<Oi6.0h9!2F+nEq=Yvi=n4Q=p.+,L0<d_+v:cV*7e<`&5r0RbuR=0Z'*VDIYsVMd8%iK:mj+kT`=r(Z]j/:Y?4PL2Z1JoR/Cm?HVRi]N7D0HN?;rmL%DR]o2<Y`TZ/Nh3BE0sf/%=Vn>3s-uwDdX^QXAwmuGT%Ed=TuWAWFsX17-ip3Xu5S);g<<Ng/_dr'NRV`?/^YZZ&:ueIBQo*QFfGIsOTn-9t/6nn6%QXE0sf/%>Cw)&jt+AsMd0sAUrC^]459O<,.du9gC>uO'QvS$:d]*]dCgiNB4V:<&<A]7Jlj.Z#-Gc:+fa%#q<.LW*l9__)Eu5'cb&*A)bQv(MEE0sM9:A:i7;WUpXr][0nQ4BOl3w/A]t>1GdP=>8[#bX_1-I@bG0$h7)1Ddp:5g'R@Zw<hjU:%pvw$Jg?5k?/^Y[cSr7w<@_PV)f4^*n#7VuES.=[+97*>)cW%i0ocl<iYek]^sS3piL_g;90L%7Mul07%[=9ODbN0`qd^w5/62]gFp&Hc:B#QvM1Co2%mXkss==O_:KnmhYBh8*_6>vOXt'5M/%D(sj?L'pMN@$jZ2ohCNTB6!NCqEN/YId#_$s/[Jf3#cJgrf<qd_$61gXIogekRXUEF.7:]M[^;wCac1Zp@I6G9:vNbRrM=!`ML?h>%piN@fiqW5[vNEX%DCTX2KD)=S7_6>uuqd9kLS<b)pUpDwCkeqbrJ(>>p>*HD.=G:h286/_8<B0biYsa>HE87vtV5m)]r@2^H(cp*]]`fISLg*.?:7w#FapB`Uq^H<#t'o$bXI:q3>0Rl0F't'U)?XQ'jw-RKn.KhpTrHO'*Tb6i%n<`<AV$c`AEbVOtf'j-g(F@+tUXX5;P]W<srYsZJe'XRsMG1YLFhBo1fYW0V$6:sUWK'qDGW+BTG5(Var</bsMg-!'figL"
         else "*afh%MCV%V;se`]g5c/o)HBWT<@ED'-kot-ZHfL]8&,Nhi644G.k]&@<BPh;b:'u<3&ueW:GQn[D.@w7a,;S/E4P77o>DCmdq7bRtD1)EpeOi[QQhjw%;tOZ4WpafKB`Z+/DKH&#JrPI9'NP1$VsKpEO_'fT.C;]7l.M!8-=R^#XkJ0H#vS@n5B]^AMwGnTEIc;Qahgr8.n;WX?J');36./eWfpnQK;#Xa=e,+>#fJm?rU=u_lA3e<],=TrTle6MVYIiWXod3J^wh(F5Ypw<p_mq/$'WnD*D@iqh^B9tUHFM_@l'U=$HK+gvtDoV<lF#<=!Tmts=W!:Kw+toq6hY&gTN3Xb79#sQOON;P_<wqk'P`qaQUFSu2cYVPK_K+4N;gK(b6!c,s5@rvF_Qj/Sdo67PA2B=!vVfh>J`;CaO?:m:ntI*S<k-^Y6-IZQrt<A;VcpQ>TaqrpPM<G?mtV)%d902T']H]NPi114tV7/96E6r$7O,lu<5VmtlS]d#Q>:hKnZ%iS#&g7PK)](XIp=6e;oY,qs)GjYXBD?^BSqn4No[lID*71h@Q6H]jq.fvPMmXE$Ru3OWAV@d*&<?<>Wq.B2O)863tXp(dDQQ&IZ=awZ#)R([RP?mkU1H?kc]>`'_G]4&o]=3aH]pH$3mAwa(@,0KXRR_M<6`KAD#*#)19qAW)^F]TfWJ,ZOjrn[FY2p87m-)dC@WM#aA2U;5&jFb3p]5<K,,cP`29dpO#/wVF9[^.L9/go!TAiLj;l!p![<,E9$%2hkKQlo3n44NIB%nn7Z2oh=0!.`5ULQc)YW.QX-sq,b7E90_]cwdS;q5(?O&-VHiNMuq82+/?qlw/@`Z!L*=epfPE889-XDOq(37#Jeqm>tg?@o5f<g+^Q`L0a6Y,2)RDYrXQX8T*L6sNLUidn(W>Wg^XJIrR6ZH)_mraRgC5ci`+I4gcf`Af-XaQ&6NOw`q'mI%:!-6muFnQ&6Z/-BP_^)$L%?R(FYYulZNKOh`k5a#A]qV^)>sJOPIB$-2`&jFb3p]5:)_%ODeJM)aBcX#u6W@$hF]@?<OtEFdwQX[q.VsB?rqB*k;<D<9iWEIV<lGFYs=OJ(e#1*P':tm4Vf3rt%@$J<G9QSr&.+,L0?q<G6l>]M4;Kn5!3M;:MYR=*KhAEL5qq7ahIZ_&]Tv`/Fn)9nau(b[+B:oKhtGK=jc0nfe3uX5<qrTqN<!]G/+/$raV>>QaV%'OrAqu*ORu+lDg*U$XJ`PXp,qclgoWk)a[%tK<6Y#80koM*6qkhIr"))
       else (if block < 10 then
        "Q)(A3N%dbU(B&tvNDv^7r.n7E%F]`[,=>:04e0/iku9p4WbSd5DA0J_Ms+n9n4$PCF4Dl-Qjb71JgChPDCHMeFHJ5=l?D@2):Y=p,qu:%]dCgiNIe?Z@:O*B%Hu`4c1Ld*Z_V>U;kf:#iNP*bX33MP..,U`_mt9dEC+wYX+7hN]F0#U/;04gqv.:gm`,gsg2GtndZ*$T]`fISQkZ<v^eN=dqvN&23Zvl?PwrOMjn]6rAF3,d*s>RSa]M@BOUvtdb>.RDOUuD^c1&NucqBNHAJ(@6M_?ul@Y5O%G1Ec=/iINYu5$_?=Zpjf_)#6-NT^<WJgEDgYQsfaEZ,Pkncd.N=Z'QDt+&;U6N_uY;.A&jdvbOWk1*w/O,>07&^]Z'#_6Vp._#491gI^?i1IXpg5RJ#+3u7cr$@NH]iM#C/*Y[([F-(6g`Q5#9/e-pZ2oh75]j+KN)b5CF56%pn@+Sg$F*b4/b(Vf?u[^.>*HDW+jpp^8%kuAU*0-p;?tmjA:@c9X+pmrr%F5?HP,.bl5E>Z@UAqZIZte#F01cf]gY_55cnmfqB=qjsZr+=tCf1>-GGg#iNL^Cl%8rK2s=EaMR7U4=Yvi=n5/:-_6>uuqd><S-e[MM@qXL8LiP?FE7@D.Uj?-.tNglAR!kmoZ,Yq(Y2%dhP'9NkV/`RP4.`]8/b(Vf?u[^.>*HDW+jpp^8%kuCPO7!)Y9ocVY<uYYg0[F8H3%grn8$K.9S<f2T.0e@r*]EeU_AF#]dH'K<+rUmA+mkV_6>uuqd9l#r)&[4LO(P0]dCgiNB3oGp$?r@Rk'g9O&gC3%3bAU7KL9[^sSW#abSR3rUY!+.O;rV)j'%RKkrI>fpEu;U?Qu^ZA9)68NVYSZ!&UUIkte8O>#n!!qbL=*tAXS?2?.1]dCgiNFp.CVJsF)M+w0j96s1I]dCgiNB4jlCcURr]dH'K<+rUJNTo3=i^WhghZhXbmfVMg,n,7k0S?i>lFe^=<(m9UdXEUv3+p1F_6>uuqd9kp=&*2-h=NPYOX'4c*O7Ol=%@w)I4l&2r:C1?s#@eY3+r7R^HJ@)gk].g_qW5@L9XrjnK]a2Hdb5tgJOc5-_.)<fH=&a]8%u0hd`8%kK5`1HdWU#jPA)9fRPCLhaVL>ZMIZeJ!pNi[=3AI<,C?jQ=qD%+W'A%(d!o;jvpfQ%eid+X1e:4nRN7s'p+-`$MC.qDL-O+-7)WwHd[2ogw4-U956e;'iKvKJ@]*tY^u.4<sDXHn]&4/UTcw/j&b;T-.('[hk1`#>0dUT[6T[G"
        else (if block < 11 then
         "_h*(0ZO]%iX@<,'75k[U$vf3nf=dYNJ@s]09<Y!#+#d9Apc+ikLeW;`1C2Qd=Zs'CbsB!A`XS-_9-tI@bsC<YsM]::O_5-vql2cEtM&eoR1!fA_nrThj'n;TR/-+H^l,(:^&QjHAIF9gIP,iervkbwSVvl;)iv)Uo!ZA>hvZ9I445vAE_Zk;AAZtVV)0o'r%E<.C?8Qs,)uBV6RCGB62!b;ng4.tf0S(H7tIG-(mK3>Fe974OFB6sY0K.)%e53P<%j#*]d%]^([u'6(A`?#W')V[?XphL55uBt)F27Ph'(:s+[lKEl)hJt67N*GBQPi'$=w5kQ@C:wP=Vf#4J#lZU`#h#B7Ur8=OJ(H#1*O,:tm4/TMMam7=a!=]Hbb*Xm+bS)Semt>uZPH<J#YG03_.0sZOi>U%jKgNlW%?Ra)2KIW5>n@h(7osdA,FH9f@B[j7DD<aRlQ6-Sc#E7J]ssdaCPJcm(ku7XR#O'00-75dSg4k1aX<w[Lkqh&1b>-Pqci;-P$4X_8IkV2Yb3S.um`KYdM+sMm%Ci>_UY`ooC6@)eSLd^0'#nY`$QHpZ5Q(Y132=:_#%Fhm#;lF,*<&(PmmB!9KZ2oh?$5mSMZ!V#;N#NSR[sAL$])M/CVt3lgZJ0V[GXDA_K+ijk;RL:m$<Jh:]dCgiNB4*0)k+pKeb/hLF[_&mp%VcqadoVRf0.h].)Yr@MYd+d,)!Tar<6pDD-#/gr<JN*[,QZ^)hWYjXPc1YdHY*?fS86$tOc@+tg'-Ejw&?$tD?ftIf'K/Vm&Yp]@?<OtEFdwQVB+nb>u>b*ukeS?0@L?4jUHqi;EkIf]:Ek.+,L0@5-cD0$XvVHlAdnl]k-?]W1ZaB6OREDE6B_&:Q[GY0K&9DA0J_-MhY^:7.g$c1r5*P<fWepjWwS5f39bL<avdL;&v.iNMuq85IC:/43O.6Qq3O(q/L&pc4N&E4ZL2E876[SIe3bl7c9`BS9uB=K/6S^s@C:Z2oh75]iiCN)Um)Ujt/@iN<t;.tSY(JgNYb,=MmTQ]O*.ap?W1WM:A04'UofaBnTv+q*-:lnXSLG_97;-[V)90)n1X>@<0;X%@KZ(&QbSXO-:Qn7U<,?eB%Xr@*l#(=^@s:L-dv=b,,GB<mG*_&/AdD@e+9g-kieE8*C1G%3rm18NbAT?ftXr@t+(+`/CmrgwJKp$G,E!7?BH+DB=,+6q8/iN<t;/9Fk7;#PYcu*0J(]9u61_6>uuqd9krrABGl&n5$4a;2'C7.Nw(E87vtV7Pd.Rf:TIbl&!0"
         else "Z2oh75]h_c5j^a,DA0J_-MhQfMM5v_ZBa(QLuuqF0)TZ=jokD]%p[Cq]=D<@Po5?ol7eub%Xj3S^L8L!01X(E*ZYEBk9C-n5k2S:>A;?5_(@1Z$g:V=u2!H?b,04ae[+8hNqO]5D:GQvMEg'lA<D6c*qYf`AMQ,tae<cL7/cp:`?q!f%p[DXM^UE-NL'/**$LFjin>:8q$*CvJw951rF`6c6L-V4oT5l'HK=0rrGDv,jhAN!Rjn!&U($om5pi^q^YbXDAJB%-;gE?E:46w>Qv]kc&qHha,+4OE5Ss>8Y<uYYg0[F8H3%grn8$K.9RPGd=cl&[hS83nISem_0S;[f:46w>^L8L1l]?GXG4uW^L<avdL;&v.iNMuq85IC:0lBJWCs,Dm[F-(6g`QTX]=D<@Po5Bl=)W((6ok>I]dH'K<+rQti^99t>2Un9Y2%dhP'972P+$?<it$sf?/^Y[cSr6tAK*RhL$e^$jXa%ViNALAN8TY-EgCUYQ'SVIpC_q]64fPk=>NG3gd0[?#L*1vq2creYk'v<snhKFM9*%1^pWQH7KKUBiC+lA2qd79<2XH`6IDWEW<Z%VQT3ne)kb[(ZP_VBE22)+*'6NB=m]2,obnC_j5wk6t+hCrDU,8wkT.`uM-wHdIT!fH^+GR8XoiV^IeXU:5moo@&nvV^87TFa^<#gW`.9:$-8bmMj+^CY^91r^s9]W(=>NH0HIeS2sN]WCqo>F$<#Z*^*7Zw:l68&Ot6<F_k]89WFVOkk=t3`0eX/bpk6<`vT7G]['B*X%idO:OhT:hQu'J:Z(:AC.`r+?%XlXWw:w^5v3f@=r@M2&NnsLCW^wv!ft+&lg'F@naIeFv]69raQXrQ0Tu'JB37eR2IV-@5v&m#RpY8su83v)P=7PYaH^b&b@_Z261]6J`vpGtA'jK(6(5SJMBeFWeJJj.kIIfVo2Pe.F;1bV!wG,(1JAZk.Z=Ye5oX#v'qB_0_op;c`PN0)n]5*<dtDXBBqE^2<<VAR:K7D#)@XI%J@*21n[jRE?$_aBWcPC<#wh^Me',5WW^YK66mcXQ@8g2Gtn*oq]4Z2ogE*LOF?qd,M/e<`&AIg<NnAJ4]<NC#9?r8M)*qkC[jg6<,0WZ^@#_t5o`@,0KKIBXF<PB&iMgXMlG^e:B#5ovc9ZD$dn(%p>@'G^Lg(qjDl.(obG55UX>jWZfdq%MEqR%av[mJ'S8)ZG-(Ih`!Xh3eS*p!XNfl64&s@NZk#PH#fv`8Ym5!rSW<J;*o<>BF<wBcf'F?4DVuXkWns"))))
     else (if block < 18 then
      (if block < 15 then
       (if block < 13 then
        "Pc+[uZAOaQA,)Rh#Nn[pF_Td;8*u%u0Rmrm]'gI!a4M<9.bFA9/RMEUu7oO@@K#)aqc>k=]`fISLftJw,-@IeAH@oC?/^Y[cSr6tHm`:/[PdCDJ[W$(1T(7+&#QG7INfCsjoHh%iNwwV8d0]&tt-us^;8R4.,-I#)aCYYh*[][8BMe4@:us,!jed@k%$fV7nqqH72A8crDRqjXlVL0H`LBTA5w0FD<KDP?u[^.>*HDW+jpp^8%i-hZl7YvawCA1L<avdL;&v.iNMuq85IC:1.;0QLpwvbUAo7UUmbl'AUrC^]F0#UW`bv&swENYY<uYYg0[F8H3%grn8$K.9QGlD`;2^/Ge2u1Yj(BlHmaAM05H@1/ZYs4iL_g;7D0fFF3[uQE8/JY(JfI$5r#i%?60P1!sHd%tXHTMbJp^/0l:FuAQ8>gq!0*CVXVYPk*e3*l`]@@118*E=X:b9%LHR)0;Jhbp3pg6H2RJms;84('_>N$l8$:gjIpZ>?kh+1?53q)I[Cml7KAULNIIk&pcL!et#?t4_6>uuqd9krrc1GV'7%dZ7cp6!Y_6c2E87vtV5m7C#`v79H3%grn7qS$p7.lD&!@=b?/^Y[cSr6tFWN1S%rh[<hSOD'`)#-GF(X/Q3]#!#?3g<A;n?jOIht6ireJ=9F5+p6u3!pd:<./[u*)28LIKs5t!j_G'#c.@]HV^jJm-USi`BcDY&mmdpd?Z_8cC]^%iT=G%%+-/5sjM2*;iFf]S82dJK@REEfT3>4m!saU&q*tYjP_aoEuRi`;2YV^8_YNM@&7!HK!m,@,DCF-FJQInJlrS03wk$KVn$u+RAs/bW+c1^Srwu^Su]l_d?K$m!(8CkJRQ'M]X-$`*;TReglKCpDJSY-tcLlTb`XJcjqE7>?JfRZ3eHtb&<;2dL/n+n55#hK1Bmw`mnO)]wRJ/-JZ8]HrfITWYm70n8ZQ-UJ^&u_'e`^Lu/3go`Lp#8QE%iXk0-(bilS7EuYN1;rmFLUdW*;^13M9iNOdjG%3ro/X`lw1;t`uAci8i)hLudA.TO2U_SR%]dH'K<,dn(:8JG];ta-WpPLfW==s3AIqiv%L<avdKm2f)u(.,nDA0J_-MhY4X17@6oO1OUGVN9JFv]%YE7@D.W*aD!`QAqkr+wc5.R8%Xash_)c6RsOJA@2H'1^#)b$)hY`=YK*Qw*on=CUaw##H:o5-%XVYwP0@j?/@HY.X'f2:Ft>=JjK@PeW5VW%tHDA.T[W/Lqjh9B19%:4-)bE)I`8[vLvJ0tFoKV@-%A"
        else (if block < 14 then
         "Re)lmoQ1.N:k^f55fCG@*VCn@Xj.li.+(`1E-+1-6iVSI<^[*Y7.?M]J:dbjo/PH4X+7edS%Pq1E0sf//F]KuZTG/(Z*rXt0.4!h5fCG@):Y=j8:YW:,WO?]E7@D.WF&M#jeEfIsbV4Qn6%PsluA);iL_g;9qiYwYIfP2pKA1k_*6%LVK=,IDKtqer]L;4dTJ%A>4L4_Z2oh75]h_`rnQw&JgL9FZTKd@W?Oq>7N6KQWUri(_wC]s8r<0ht[ul7?2E'Iro7eTcE+/6ni[rLN:uctga2l&P,'Jg2<X[cL1pWjg@qG25AVq,?!GQk;gjUeMpLpXY!q;caVf08rnBXQ$%HDbV.2qT/=VIC?'rNgqB[9qH:5q3GVawL$<Jh77:Br[iK^P`n8)al4Ew&(pQV3eP)EFTM:q%US%Pkv+PS=aXK6tt(a-,nXDa1_jBB?65v@G[a;2'C7.Nw(E87vtV7Pd.R5QD$u!>wb?,n>B[F&f_i5_-:((YpL5b7N)Q5gN,Rp2]KlLM!Vu!BFGa*]m_r;wDol,[Ah>L%Rq1tmN=c'$?@gZU&?.B]u41gIOu+PN^gf_'o'8(K,8d+98>NaO!'HI:'sY<uYYg0[F8H3%grn8'J)^Q_4Mko_[,+o2`1%Xi0H(&QbSZ#-Gh%D:fDRU^Y6L>MWUL<avdL;&v.iNMuq85IC:0o?jS$CC,3$?jiO$<Jh:]dCgiNHqeR?f'We+RQJg*m3m^LN-A++D2t>7=`d8H2?R^QSS[Z-t'#g=3A1T?ELNe+DB=,+6q8/iN<t;/9Fk7J0)6aBRW!JY0K&9DA0J_-MhW_X17v)$U<9$Br2IvX+7hN]F0#U/=vY#%BHPjiL_g;7D4cmepma7dnN@3E;E9a#A&?ir]On$O'D.b,-mTrBAkJB$CB?j_)lJ]e%Y.&AC8o7`$aVZ<ms:El6XOd)jw--g)40RY66^r?0$!Xoqu50p[1:2quQUNs?Dom@qe0:I?Ij>(rO7S0@UoU`Gi^E`S7SA3>%&cY?5l)Iw'I/Qb_tr?e`Z^bo.6kbVIRh@hm4M`f,lKr9$.kZ'lw/-$h=)!BTP]^;mN.#H>P*FPP;D0YN@6!;@Yi0YNX>'Ck)WIBT!4%1S4;Lfbg8hX]/E2XY$bXW%$5hkBUWD@e;=?/^Y]&WNb/WRe8)X=oT?ir<2CEr/1q5fCG@):Y>o.+,L0?bWbTFj[3<5wiBgXQufMr0RcE?/U>#@o^-dY2%dhP'9QlV/_vVUwZ3=`-gWZeh<*C,Jn'Q6(.FvL<avdL#r5l6VFK?"
         else "iL_g;:7.d!pugiaBJY$XJo-v`hkBUWD@e;=?/^Y[cSr8G/P<8n=K,Frrb@.2q<8TO>YvX0Ubg+?<GJr2F+oK6=HfBY;pGFb_2ONb4F'k6c.^>Ks:ODj`&j=`hQ4XwJ#pE(,)>=:1NcrJ6D*h!*^`,/(Cgqi*tY-v6ePEPeDq#@]cwdS;q43T.taf)]dCgiNB4VLKsCVlTF`noiNMuq82+=!7+!@47;*P!@E!>[J7Nanb;.p.FIiummJ(Ap=FS2roqWI23ID3/O^&9,jqMlj[5RWd!ORI&]=3Z01JB4)R7JK)@,0Ie26WZg8),P2d+'*VPZCq[FI.AKB@pQpNlX&JX+7ecb9E;P(&QbSXN^i)NJWpk@UrpHhkBUWD@e;=?/^Y[cSr8G/P<Mq0hpf2ReS7!V;Ap&A.TO2UXu#Nc:9pqiN<t;/<k+W@Hil9'gvfVE87vtV5m.K'AVoT]a`5g;Kn`C<OhsZhNll,+>ZO;lFsaKifa-goqW_f94rjHb-Fg/J]2b%V(DVq3w.n8iW23^DjQC:41YIAbQVV*8mK/wF)V1GFJ:oN:QZlQd0EDSr/1s?*KdB,TiDH:0<9Y1:MN4O_6>r[BPBa0NMn#d?pl+t9mZKTesoF+)DIj03oUN+7JlRvMm'.#E87vtV8i&G._5BT96%a?-@9wPF*;gL)DIk33oUN(cS@s<&<35iJ<7n-#pb.K3'i[QpJkfKEL'u#gn@S?Sq$_P#VdXrOAjO:gJ/:Bk!Og3Q[%ufH]hXI):[E0F_njw@b]2oc]M)&9R]CZ;&OvVaQjILoCKi?A,Jju$I3F$n)fRG:$t[c6pgBUPZ(g.)Zc)v?A@VD.bGlM<J^[[0MbQGFn+''RR3j:`P3@&0h3:eqc>k=]`fISLgN>22<6#p`*_QliNP*bX2en!ce]oS.G!<*%BHPjiL_g;7Cr1tu2Q^t;rmL%DR]o2<[2(n/*0L8M!0R@)X5E7hoL@CfQIaM4e?_^-S(P(jPi#c^7MP8m8Gb'FX#h2)WJnXZt@wEd@$g8<BTeg[#;sX9UGWSW6Lj^&:QJ>+D3g`C:bYmF%f0o=#Q_I6cKO=(/h'VZb!-JVUpY&:cV*85<KVQ)$_M%Fk-^llTU`>WZ>3@?W7dW@ST)H.&*DgpA9G`A.T[W/Mqqm]1S3I0[.qJSsg&_[ANUa,hdoN/94XnQsctHb(_Gsg2Gv8i?oS<(ZF+A++BK3d3_G)_6>uuqd9kqs+dYFY2%dhP'97/NH9n]b(_Gsg2Gv8i?oS<(ZfdJ%<[lrkHdo&(Q?$9"))
       else (if block < 16 then
        "etl9'S8^vCP5fQD..'jU(4Y>1^QR(7'=K>w*h<KI0Y!D&UB+?I0Y#N^?&2BU+jqLSA3Io^`<Rl!^Pp<ws,W$EN3`Lsu)-;pLta/5N0*Gfh.BfF^@%ud/R#`7Wf$vW=#W_Z<]#h^[Y<W5YG>1PK%DM]s.,#Vn+A(mBRW!K[e]qhRF=Vk0<p8r8D.k1)s+7`V9D)`(Fs:RW6<BuG<3nrbQVT;9pKbb/b(VnTn@_K]<&VhB7X#T0YrME8D&J;(h?5`VciaW0Ma4w%1@Q+>4DBpY2%dhP'972'!ff+?/^Y[cSr6tA'G$]WwSs5pS0#J3k:E8^A?gPLu.g+t4F8H'IJpdE8*b8hjGQDK.F6U2g5MD,_s1!<^Kque4cnB=&WDci?oS<L&6P30s6HsU['eUga>tE9$XAH>AgW;q%n9v.+]l5U@EB&T5gH7]uuawehOYl,uw/(_Cc3BAUrC^]F0#V%.OX(=-%DLH7K>h[$J4S=D67lE7@D.X+FGt--8e,S?I4TpLFiFX+7hN]F0#U/=k4a1nYO/>*HDW+jp@ArWsh@BE#E!(O@6o<5>rl+PT7Jhj##lX3Q?O9ZX'Yl6qW;h4g2Z>*HDW+jp@BU/eO%ro;Fib6)l)&OfD<s2h,fn*HO&iNMuq88@`b8%i.+PBTF8Umbw(h.BfF=4/@;:PaaOD_=[v#^f&DF5Zm'XNNNgAtZub@RUhHs$'4SESH?>m#iJ`_aSqidi2bNs>@[Vl@iSpg/f*/Qw!=O<>ks(59HZNYF2ak<6N5[c7'oVs6P)o@7g1c@Tw6m1hPr`V;CM-go=S]DS2Fj9NkP*['f0$8O/97i5I=3hYPr]XP$s7!v^w7EBhX49ThnR:d/0@AJpYMXhqhj%5lubd4'U'4kbE12w^*ZW[,^](D02$4'B)213lA46dQgT>:G2<(8#(am>ucjjb(?]l5aDR`YYnuJ.-C`!T&@>,*QAb#AZbgHggIMUQ6fQYE,c`>rtTB/bl2LM:[jChjBHM!qZClE+ng.E7@D.YEqfAgk>YSJX.lU1hYL/FD9(CI3RbUZ)SNv>*HDW+jp@BU0ho(pO!h:5?nb+e`f<wnAw(A4qM5;L'V$%E+h$qBRJHE]1e,ZJ.e*reh_7I5.M=Xq>tWD)vdnCTiw#c[jb]nK_/1,mHD.gjeUgo=M<%>`4aO&Zu&X`=#:g,.#H#29[3NdtAgbUnlDwuG3$`r&O<!7V3>B9%$9m:gdbbC:h++SY#]lqkjXG3mKIR'(Ccm<;haJeUmbw(h.BfBW2j6Pj/:Y?4PL2Z"
        else (if block < 17 then
         "1N7)Y@E!l0=j,hPA(*a@Y'31UeeA)mig(?$tk3X3$7K]CE87Z?!]:FeIBYQqt<GD'f'<IetZia+-8[CXFW(A[UK[j.mT$+Q)?XQ'hK!:8P?Qmu$b.h)Kqcl(p$VoI..fi)8-RbHUmbw(fuwto4N*v-/R#>=^V>Od#nd+FIQA,ePd2,Y+Q3[4)!=4!K-1OWG!to[Mp?AwkjcV!eJn$SWb:wW(/_dCtO`K@'R$nZiN,JF'K_t$l:NXdhJT<R<HwWYPjv3p;FR9cX+7hN]F0#U/;CL3S:gg[LJufYYhwm_(A`FtRD1?+4OFIA1F5BFgn3&3HIAmV0*EoCM0`Di>tOED7]81j`T1=Z'+%h@]@R7_Ie490S:q`p/[,+#,jd3,(+/^V%1jc2mV(4:Zw.@ooD)KtZUdTl?L3rZmZH'ZqkPkcR`VhZ6*A$7`$EtATvUqf]cUob,ww7jN)dKjUjt/@iN<t;.tV+<;)(BQXZWdnE0sf/CO^ch:CY^p0Jc'+7KKUBiCUY25]qhJXLQwC;:_qr`wF'gjts.XNe30B,C)JsUmbw(fr!S_2YqIdgg6hpq23O9f;eL3@,0KKIBXFPJ3>g<NE6;2BCQ7n(^m)87KKUBiC2o6UQ;Z^sE7X0]'UP'9IOu7R62,NXs/Wdjtt6#Jj[X+:@FK9eof><;meB_=POCT7A,T,ScXhF,B@Q!Fn)rq@?8O3sEXoq,F;bY=#;/D<<@W_7fNQ)O'U=u$9R^@g-!Y3b!VnlgO4M!_S+p4,U652Rm&VV0(rvhn!i?!ga>t>'QvmT,`]t$.bG/?02%-hm-:0/W6=6;%m>hF04_2s0S?i>FA)hW8Z)/HCohdJ%BHPjiL_g;7D&-GY$L]7%X^`W$9#%g1B>YfD>vB_SL[,fnDE[+Z2oh75]l-gA5Zbi3,D5d,ZXU5L&<^iO'2o&(=QhN9[F@2Y;sav!7Z9KA'^'o%!6MsV;%t)R9E]4Vj-`uZ0Nda:;uYi0U&AghLk@BH3%grn87,U%#KP4VK%[tRp49$p++j>ga>tE9$X1v'ofdga`muYga>tE9$X,Tg,CrS@ehin?2bpp?7/Idfce'B/=H3dW<v.r0c=,@#iF]9@T4>I2!6'n`1YpOivm8j[H;&!c>X9t>W4r!*+M>;iNP*bX4**_.(?&fX_coi..-9@)/[aO0S?i>lFe]v_S<Wl7Jlj.Z#-Gc:,D@[#ib=q.BXD:Wn4g3E8/JY(up.v[@l27>Z-glZOLBba02'Gct2ZtB0=VX0?Km=Hd2pdsH&CMY:GObXG:g)"
         else "DpTd<mQFH>>j'dMjbZV/gqV<Y+fr'j>mH5M;L7YW>Ea:e&Fl*sehtrrhqoq<;[r4@8=HmpHfe2oNu!CD^N]=iJpvPkJ&c->g6hhe7e[V$#'[26UYP:WB`);[3!0/*,kk)-/g7_H?E-^W!gGGZHW%_TG<,R;$%UA4qbo`]>qD_n]rn)PqdKUu8c#u6tjK'Mj?LnJaf_GW<9;l6%i8Kl$C&@;R3<bw[nRcij2Frh(g;7gI2biUXM`Y(NIBIf_+ro$jri]Di^:5q`6o1M]rXieEN]6W56t7(@udUa]sck)[;N(gG%Hff&Q;opJ*1:ph/Hhk8j7shNk^B2JGc1Ro2*>ZI2c^tXad]Z@sZE<=;Uicc55,Hr'_mT[:/'LdYgk>G&.cW/no[IYWHP1DvM<!rn7nX(t<DT%9#BIntV.f;LhfX=gBF_MwR+wf^M2%Z?P=V=W:b!Xw7>iL$oE=Ut>nwZMUS'Osi#&tkR5pFZ*AqpMK<pg.'u:@#hp;56t,5)9A'L`:6;aHL'CsqeP2;EvTQg-KHgu>0d;Xp7%g&++:@t$-M9UGU]Or#-qlgX4%BX^)C-_cS>tF_p)XA6,YD&R2^sZ#u7tU[:/(rbSLE7b=ED_'_L)wtB'HRsT0wjqq:E*`+BP0&8V`N`,EcciB9rIgo-?K&aD()B:Zv4@HP(wk8)i?+Y,/)%S=B4b)(vw<7S)ZJ;r`/tSS0`dR%nqbu$josUtVJ7-kLB47N+XT&w`f])vU'KF*u!at&So?K?'00l(L)gXcYX#,vVtOkLj(b9KgEk4HI)44R`ul&efeJ`fr8Qni?BK#`ESj.*rK9fenY.3wF]OaUdUqTXHMX,pRsDQ(YtMwR,!K*+1Hl,D4:sI6g,Dm:RQ$-<@cj^NulPn%dkIOr8unZJ?-Is,s=$7;StN/P=vEMq[R!r4+vi_0u2PqqXGVm.Ag#<cJ*Y^;$;[RRQ9k_,-M?dR+i;G,Gm/49YtUb_1t^&wV!b59g)3q.:*u58O.Osi#)36QqHovn*1`rSS4jo@SJ,(b7RmD'Fl^SZ=Y%VZ5W`<MfXIsSQa))B6](U6j:-PJ='!#X9`kO6L`$rUB@,M5*i44R`M.Ev&o9@fj5V;%`#d7[:_ebXA5+Vv`u-j.h1nP@<8)r<^E_BtTF5ag@+hJX(YOYTN2^D*q['$gU=>>hM.O]tbv)Qdj&Ne&P^dTF_t8jvB0Nv&ni,DlD^`=SZJGhc59?w6]GhJX(YO]tbn'(=Fii`>VFX)URV46*HS8-^LZ=[]Rh,(vWH56uOVF&#`U")))
      else (if block < 21 then
       (if block < 19 then
        "rYf*L1=`J@+VvP`8C#&6HKrc!6-0;Ej^!jT!gu+IOG.F+1/]Mln/7;a%T>rcZS`k(2(S&+p3Ze&@Rb+d&:la:=u,gU#os$&u5?oD_XdusCI5]j6=NJj,[MVTMw<Fh9?Z7q`;wsrlcj#c-V!DX'_L*Xa^(^sQ+(TwGe4VrT3d1Tu7o16J>_U/)MPDcB@jbGLL4er@Dw1irbtw/,,8qjh!UC6U'278rYk_KU/<whZju6%F9ddJJFr79M`RC'`M?b)hm;$=)FSo*la*7?C[kXaeNRtv&YSD&+Jdu$OCDlG^pNI1]F-_DZwvlMNsg6orsIg$M3iEBt@;m3)ZVdIhZX/m0_hi(o3GPN1ofPKJ+9g_[f'S,Nad0LrYpoa$Nl3^s_=5!eZk#2u1=^qP_b-`=o`c2R5B2O83NT-pV$0AqA>DwNG%9!u4am.#lAv]16j)ZNsbBgTtv&QCF)N=^bn=U/H@XFZ==`'sfS2:d=5fJe[K14cL_:UU);!-/`m+IL9lP<OIv6!niYtK?LZ8<o)]6`js((t@KlBpq!@!2o.jrJ35+!XJc&d?(rKqMjrOD_*5r<2gj;u#p!o;f)5HonsFuXiImYirp7FhVJp5e[6R/(tKAO*n6<0TS;w:gA,_/QFoi]-]aDPw8O/dt`g2GtndZ*$T]`fISQkZ=#]tX&K7N>0B=Yvi=n5/:-_6>uuqd><S-gbNU&Qu]oISem_0S;[f:46w>^L8L5/V00W?g^LNUcQdEY*?-_j?'qG7dH12p+LJDf?)G?J_C_4bItlU=Yvi=n4R5F#MXG.D32@CIB[4v*J3j_I++a)Y!mW`[F-(6g`Q1o;`Mp)]cb:>dm3]l/R#r,CcURr]dH'K<+rRb$]<H;?A@VD.bGSpQc'm)]>w)g0AZZehIGD)k[8wkr0RcE?/U@SRFKv[F_nk@d*&eviOD4[0^8!^m;?>U6J<LTZ_V>U;kf:#iNP*bX33MP.1qqW?CMelLnuY@53[8'0^7uHi^w`kUcQdEY*'f1La7.6f[Uu@@;)@$oD)Vmg64#1h>ggh]OiRtihppA]D@*8q&0w&?/^Y[cSr6tJ0@;']mGStIK+HH+'s7Ds0+`$!JW=:/Nh3BE0sf/%>@!FC=CLc'_7:0IC3t356L#%+e$E@)%<vD=a)YRKg^fDZ525SSvPH=i/wm'p+NXrJ@ImHL<bRKX%]>O:4/A>i8!48q1AWZ97$>6<J93(3sJI;*8u7g>@<3Dd)I)JYY-!s0GCG7KGuQ+XRpK>`'>ib*;.(4t*'tmr0RcE?/U@S"
        else (if block < 20 then
         "RFKv[F_nkK=5>?7^e'J`)[u[mr0RcE?/U@SRFKv[F_nk@d*&aLXK;da,*9,Z>,?!>2Q`3<gT'`sJH`3,ObJbfVD*Zv`;0PMND)l6p$OdPDGiH;Z/FJWiTl<<nobfSiNMuq82+BXeXvI5E;FYYr)]u;E87vtV5m8NDMM&p]qna?&X,PZNlFV!:?/Qb7E=dI$?jiO$<Jh:]dCgiNHqeR@KXiiR!kmoZ,Yq(Y2%dhP'9NkV/cAI1_A/Aga>tE9$X1v'o1A-O#F(&YLS*_s#qM%p1)X:H3%grn7qS)oX.$<iXU!ZRd^<Bga>tE9$X,Tj7?m1^-MhZtgSfGUw'-5*@#Lb+VB@L])L9*t2*<(-Z3.;+PSnU:cV*7kjjUvRca$I(Q@bS@`%t(JTPYP%Zi@bVHO5TW]Ba?9oMd_&R3-&?/^Y[cSr7WV/cWFA9PAUiN<t;.tSsI'hr;pp)SMatJ2fEA2NvKKn3;:bZK4lP2(1>>*HD?3b't^..vvT468AZE0(kjiNMuq82+<7iEkD[]fb?FbdZKLG':>#GcePDch*#p&g/l+oG03G/+0lStp]OEZUkr`(SN>Hg2GtndZ*$T]`fIS8bD&M/W#ag1<!0C8=B@Rqpnf.jh2cUJK+-M7E=9H3&+L']`fISO*XBsH<0QWEVvMtoD)Vmg6@I=RUKqwUmbw(h.BfBW>PS>X+7hN]F0#U/>;tB!b;=88X.h4X2YpItQ76Wl7f>+):[E0F_njw@24bWQ6D1iP?(#ri-+DnoL#tg6@V54DWSB`@qO/Ng1j3Z'VE.?B?H/=^WIM$.<m+?Wv(/Z?bWb0L)GJsc]A[fX/Gr4oCH*G]pI[9;1-dvC]esqtW%hWX5Af`EM[Y:EkAs(@#j.aDWSD,Ki:NQV#W>i]/'b6h!M$=p+XG0*C=C;L.jw+!Ymr*?/^Y[cSr3J)SeWc.FwMLgJ-Hs]`fISLgANF%BHPjiL_g;7D1A:'1^(#Lta[;?bWbLRiaJ9;,UZSjEUm)kQJ(R9f`:R]dH'K<+rUKm!Mh5_IZ)=e8%0NBj[RFAG?4-Wv(/S0S?i>L^YoO1dK^pJ;U.#oH-MsQRZNol5`H9_6>s`^YqP*Sg&dFc]h&koKD&W'@%HRK=%X-IX;HUE87vtV26-6-Q'tHRca$=*B!Nl6FCRRDA0J_-MhE-@>_!v/,9.DW,Cu^HD/%jOJjq/j$&af64S4p5rZ2ld`mk_$t^CLDA0J_-MhED@>_i7/,8S4hHQUYQoR`mZ2oh75]fDnm#?nAOB$350+948ga`-,24FVN"
         else "(A^V?]dCgiN4Q(dRlZ3Z@O11XJ`k@0@,0KKIBXFN_+e:6)-#N5R`,,Cf-S/0sl]R6eiJTl8a<.oTr2)5o`=7-EgS`HkluG'*VB8`;IdJYC0u>@6K$[.Lvcu`,`BZ@@cI+F[:-!rU5aU3HG+TA>DBg8`T[],#:+sliw'%IAdh]VNU`TbomS<dFH9hAsR5;uc[kcV(mJR',KRN&(P-^r+Dw]fNtQN;?0@P+4jUTuX!dujHkCPs/JQ^r.mTib]a2YH%_s[uUhml1NZ$EV<:E_PnXN-KTURre;2J=8UW/Q[6r0Qu.p/O$]`fISRL;]Te$Qcf5ZADt;9/%U$?g7:M8o[RL>!QmDR]o3;0nfa<p.aOV'Cb*q_eqR.serF]^?_;g6@ItYpw':gF0Cwi8I1TUl^E>i?oS<,c<I5(cuqEX;g]?)hU:/0eQ,m?bWbN0'nO)UJdh3lQIj4a[bmmVObdmYY'4]R($k_;Uop,@sJ=KX<n/G$B%J$9);nBfC.<ojS4qL54(fi^ja]ZPj^ZJ6,Q#NE-E_Q7t?MkiU8G1#Mcv=Csoi]dC0uQser)!(O2Y6nSL@[e*>F9Fpt13aud4<%gJ&0nZV=]VPA39Z_GP_g7LJZu*wuojh=Wip?MS+Fv?onJetsXd*!'?tTF2b,'U6StJ57&f*Sfbg9smHou7$:hS<aX4>*Cu&DYwIiu9ji)+;X'DFrStg3=iHmRVX#.w(<]gL)IJ-+*;Sj/:Y?4PL2Z0oH.Nl^I_]G)&oCsN+cBF_nk'`5$!tji#F*OT`hR'%L/6jN/gtM;Zu,1Zs^2Gi_=b)JO!i%;`.4Gf71>m1veX^TfZ+K-A=oO6cp57X+`3J<<Spj,%Vm(d=2Dj;WE'5S>s?04IgDYCj(8RB^gtM95cZpG9nTP0V]gETMKVkgNSso&X!Z]AP,vn]KWE3Op*L^8-.-n4ZLrMP#&XrQ'wIRmTZ1eYakC-:Sq0GUl=gD(e)-'QGmwE8/JY'vn5c=3!;$3]X'[E$+XCEt5D#kJ<3i^(NbHj1pT,or<cwnuIDBeGX4d+tiT3[%pa-HK9gL15c.%A.T*0'Da_=<_`^KE0sf//F]b)nL^l5@&3O^Ii>84h*?M$#!&/Zd.7!n2n-nWAP^4CE87vtV7Pd2(jtciVkl1YU.9k<dP:o[:CZ2APP!>CLf6XN@':bW?oe7C+$q4&,3m@BPq6n&U1sNN4,/vU!D)gwaubdZb^4dttBqOsOccIe7[(:-3b't`Lj=)Uft<,+^LAH#VjGtBss#=2l=D1Q3WWumG%3t@"))
       else (if block < 22 then
        "=1<SDQV]$gPQ>XU9$X.vp)gL26D3S1p$*g,D]^Wnh2In?#MHK%,'?skrL_`*apXs`ObPjhVD*Zv&g'H6jj&:rr[L651^:B3!Td[?lFD)OOpl$_OfW=k@1gX[T<,+e6wC+NKl?,r=*TK+E,nnFg6J@f7HrLZF<U>rXu6lmp4(.BkjNUC=.4mi#?+U$9IMB-7[)DTE2g=TTvd?Y9teoAAJDV44&qc[g3#g3[F,vep&gU+C9Wv+J9]XrLH/PHXi>!c-$G0bf,b_/?A;FG$+m0en8R<;ZkS=nCg3@v?8;5RZ,)WbX8KRMaZv+@3-?e2ebD%Uha`OwpS3op@gbXm0,I)jr)XPtI2V-b='vv:[F&f_i5_-90`fL35C1/Eh5-hvHAUipicP8`)]((4O5=:oNkO3qhDud6M#O/veC5iqZwN7')Uvv4*2EM>VYmN_ea+aS9Vme2+pE8Llce24oshdj?C#jD&qJk!c^+ALsh'@S_n1O!VjG0q$RiXGBaVJO<,*k7gmA]#g7LJZRj$qN+q!Y)N]5Q%tpGDEnc86[6D^3C]UZvp3[FeYH&2Qur`]pORvu2p_:(mFH5HN/%jj4HtXb>%]MS/?IBg+S:HL+dROJU1Wlf)(XZ#Yi6GW&Ck/vg!5B-LstPf/q]n^03U1Ta$Q?H:wM?.S_k_4V*O+OSQ%O)R7=^U:aYL)#]3QF:'dC1RifdpRic8!<.3;_PZH5H.v@O22@YIDC8r/n^*qr)5wtGN^%u+V[=3Ioh]P,gi^rBGb1d`igbgO32eqXajdJI1'*!O=p6^i-7[L!`g'gtXIO^lBfrs>JZiJCE<j*A!`F-`BfU89Y!`Z`LE&ttr=C]Aj=r$U,??r/33'hZT!L(_XV'-h)crHgJv&#)GQBQkJs#K*:h5^$J=J+Wc=K*>-%>>IE>P,,>YBp9'EJ58e=L2!eNrtE$8w'q'?1^t9Lfn0.j*7!S%RX6I<p1b3tkmBA`KA#WN5g;/=<#*VmMiE[/RLIQ.]&8NTRmNL=O)!tt#k/>PXmsuSJklH_Rp<^G;J:F3Vo/L8lVR1f%5A&`'9NQL754-kCkl=c@Y;=dcPr/U1IJes@C,9V`Vk6NX$5ObapH9-PCERn>E0_+pK^<=v#u7a/>j+ZB3p1Kq%nls7]2bZpOe`7aJ9Dd.4>;ob4GD?@0m*aTjtGvP&SX(WO_Ih7eAVSD9Ln6/9!jNA@JUZo/O/<Pi?Y/8j5p:8Zgal_JHunlM0:NbX&8Y2;kf5Vi*Gp;cSr2&W&I=EWk%eo4l;wZDVZKbXnev1"
        else (if block < 23 then
         "o%'<I/MR;AD(`C0#C[>*E87<nZ&P^vLffB$/V_;[Yo=$&53933cSrN'PsgBUR7!M>b+Jl!Gm*qc#Crm5iIw=tq*BF!ehc8PB?+HS;hqaG;kf5WpJ<s^lFe_/XU(g5QW6gF<#%&)*Yg.kPHCI`5MP(c7Rc2ZtZH)F1[(I-[(2D@*lCa5nEn?H>1d[vlKYV`Ut:0ZUGmVf&DYwYZ/;.w=#w9b,-15`1NtRF@V#vhDQ]2jr/@VeQo*s33%ZkP+SOQYZ#-Gh%DF<7_hQ]O_Kl`sP3H5P*f&h-pYb3C#O)Sro3Gkj53XKMJHu_e1>TX@1b4tvQ)rkE<3j8+c^[+-7WrQl2fkO>;9--O9m/tjN/hh/W-:l;W]F>AkH8YgZ;aKIK'B=&d]LVlrZLa$dMp<oFb=h,'Da>^6V,2c*h=#)qd*gTV997XZNoM*`='msQ,_)>M8o[Rba&2g]F0#UZw2d<'luWZGo%ZEX,pNG,8Af,@htBHJ7hSV&E=Fo[g8@vlvb$i-ue&,&8*D2!^BHg]dH'K<)/=p/U!Ub9:OPWn4Z6E'GV)Lk[?ll`4Ofk4.H.jhD;6^N23,dHE?TW3oR>UlKYW`Ut:w.[5t'KE0sf/2hW;j8:M86(Dmlon4Z-,+]rKb9sp)_&8W3Lj,&k]@=8QMdI97p[*1Gq_XO5R/En+FfwsiaEN]q+UY&v(0>=MS/WoeUiT_vgkkR/f55i69tCYw_A.R^:TZ?1Ft<:XV]o1fpOPM&:NRi(fZBY%vH4$+;_oii7BNJTnEJ2^iJeqYrVr,TQd/[B]chl+-<ieA9)19tIR-TC7oJ1SjJwGA*A1NtDL;ZM9R<tP7+JEOe5L+!LoauLuZ)/lqqm&l!7#T<:<a$KeJDdGuim)tloH?O1Uj34`mNX[GWgdi^toHPG@i^;VXei'*`X(O.2YA9#V[TsqlBiX-0CC:b2,OQIlC-fUrISRs;C*7mK%3(V7#YvBa/Jid>g9aMMN67LHcACmfQ$Eks<*%*]g<X:kn9_;K(3f$Ar^Xq_m^9l,VY!Q,k+6'UdBSuC^0VGa:[dWFGV;WD66N-C:@Ud[%Vm$d9`IO94`nsNsaDRElV5F-0NU8rAvpVU#!S[@UI]t;tu/CKooNBM[=krr&B7'jBLu,rUtOv*-KH>UY3#]U_SIEn6PUKcSr2.W$cNL9h&mC7RMHnIZwNgT9%2#/MrKw)55FY+6n#O7[(:C+jq6Z6F;rt9h'TkF:%LJKwkK?B?m5);i+qh;kf5`(d/W+lFe^eX=3iDMic*jngDoiorrt]"
         else "8[M*of'K#;S$>=<E89&Ag6P>^(fR_gh[4HvZe)kc3'w<)ocwdmmI2vJ7$N$D+OqFjsvw$:^17Qkl1+C-IKJ2_^NE#r9<?&R&S7'@0OH:i8seXJAQ'[G]dH'K<)8C4i@D!oQW9M$+Sh9TH`b&CWL&b?t0MAQat'R7kOV/G-w0?NL%rB4L;&Rjm^]e]-MhZH:HKi]JlBA)JYYlMY#hf(S-=;47V/;p*$V:LtkhCm66'V(i_*Lp0voqr77co2*h<v(Wt'dr6`K<cZI*PWbJY2FFLZ*AD&a6IhfbZ9=$3.(g0[E2LM:Vd^L8L3/S:m/66Ke;.nHYU01Rc4/MU.'E89&Ag67VpZY_[<23Z]=++1gXP8(bd:w@_<g8#iF8NR2qdRUw$K(h$it=#eU&YQ'P3.OgijW^2'LMA#:?:VI1:]K5ZG%3t<=OG_R@TSdKprDmw>?`Og.rrmPU=@.FgcbVkg_H&q75%0S_wQ#Uj[*KVf7(WFiM%2pt2tL21:P=;4-2>$rlL@R,K+nF%3mI%ehLg7%dukM#i64liN<t;/#vlrAm/=N>RJ_H>9p$LCQP*8]-5bvhYA:df8%-]JJZZd>VR+W*OIdp]-*^fotW(a*%S8A4H`:UY#A[6=md/YXT0CZevR.nhB]1JXeIcva;.CS5%w/3FNt2(0H9sLOC_`GKSHOG@KYt=ohWj7nDGYLli_>,G9,Kq[HjHo-8BT?#s-$oFpRWnklK]__BNb=`S+ngF4PAN1b9bl[e/RshC+q9gW=,$inUU0V:$*Hng?9qJCa50]]>;?7RtDueKI/]7$C?)n8!2c&0S;rWk7aZ/uv]Z=md?i6>'O_r@wAUiR0<O@`RXQ6-5`#1_LN37RtEmY^NEw@ZUuf9qk]Ua2mLj[+!?@IvkKod_pTJM4jE3M.nn/L&r`MLIZw?o3HR9i!hsCu-[<M2_oOI1u)D,E5OpU&3/ISr<@K^,/<awrl'NL@&1-Yu2`D8ZEvk:J(M/fJZlf[&cfJOk.6n<M?=Q%JMce-PNe#jdwtgSe%W8^ojDFJ6`!#WL;_r+FDb<p$QpKws7S!lD?mr+^Ti2>%morn[vhp1OH''uDf1nTAt2F1N_%0(rjUF`K8';rsPg0eN<pwgm=,Ga%]F*2_CZ/>c9/!3_[Q7-nOH#8o9/%:7[(:C+jpIs0X1`ZQkJ0C'%h;:lKY]#,hJEX^'P1XE0sf/07&2@t9Ss^DCtOE$Jw<nJM([wAQ/EM]dH'K<,jXI==>`c-o%nWN@NTXHjBTr#fK+NnOH,;oIi-G+1i_D")))))
    else (if block < 36 then
     (if block < 30 then
      (if block < 27 then
       (if block < 25 then
        "='Gp9)CQ1'E7@D.W3D@ck.N*h[)`ON&42X;a-O9u1e)%+iNP*bX36C60o@0;Z0E#qXSW1j7qOg9Po5@L1p$$Fn;o&bTTBsn>*HFNb6?I)(0@e'D^F%PJKer:X.B(n/tb=mXj'QX_qr9IQ,_>?M8o[Rk^EIk]F0#UZw2c&cKbdJj!w$tHh1.rl>R?aUt!aCRhn_ZNA)<(%(D0#UYa;`iNMuq82ew_TfINT%(PX0`Y(;mbb,mODR]o2M!K@)tfImq1s]';U8<(/5aYu84VDOF7uC<cGp2^JWV&J,4N*v/0+p51['ibir^w3tFOhV5FYbKfi?oS;Rbp2S--?RY!wa9(BP@^eM&GS<Pum2Vh.BfD#^:AO?f-$^cF`?shG)o.a_=BwlXpT(@UL+c/N-a+BXhpKO8IEW`kd'Ij2dk[dPeS#U`_]GETo#4S-;9lK3/!2UCM+6#SBTko3GwHJ0PQN@%j&#Aw`7/i3CrZpeSC?LvDsc?716UgoH/3`4,4T$YLnk5Wro:V4wpTRhw1?MT)>X6,fCgfLTvG')Q8h3C&U[tMT6+Jne1%,0@1O=&9:I$_8%&-MhRw#f'w<?7B7trl_MkETr]/GARN^LhP6:A($@mE`eo)YL->h&apg`[;<P9+-W0Lev/l/adp`Nk5:e(0t%HK9'+K9Jp<sK9SVi13ZHY_*OT)IL$wc@ptdJAOfombX:&l[=%6t*FS6@`OYN]6Fr7L=>^O0JlHV06q*2!C3Xol*?t-FH:dp67h!Bdk[Gwj.)Pt:)+4HdA8NR2_Ufj)5:4k/HpWGMM17C^hg?61K0S^CH)w%sWXUuheH[*pg6jMhKaXonj3D^DoP]w&!e'J0Ro3FigAr0Y-S6SXt3=Y69]ZAnNn)hp=L-lvKh#YHwNaPW9S0X[!tL-'!_SIJ;Vd9+'K-&#8TsoJGAhlGw'/kL./7.58gp+bd^V=T*]7^h<;hq'E(SIdbh<_q?ZWukF%$pn`i&[W__+>$FYL)#]3QF:'dC1aZIl+[V?s)Bj+Q(ch?!SgO<:%SPX&R;<]dH'K<,*q$q6AdLHB_#joV*oifLE06Orj2Bg.DFSk/I8j#kAd-OsMFKoaJ]V?X9*H+j`-XM?.Re5]k,ok&!&$muwOH#]iWe1X7W_Uuk_^P'9;vK$L'<@.$CN]`fISMhM'Ak2/Q[T`j*!R[RTfZn/,;>cibcg;&g_o[u9VX!p,_@/cU8Ks4?s1NULZ@3..NVZoTW6g6*%5.R[QJFJ0Xpv:frUP?Y1UZNA)J.42Q7$<ha=f)ESo9/wh"
        else (if block < 26 then
         "7LlL3M5^n@T?]JIooog#dV]wE`Kcj'Sk==aHNw;t,R>wOX,Zuw%BEad&R5ftqiAbj$W%f6='bHl%e+1lV(EF!,j@@h%e1w,V2Z0&;hLP05t#W/=6+eXdA)[,1RC;:#6I^faF*sBOFcF>Z[-U%X&C3Qu5)@<&1_9J.gQ*7VwlCr#'P+kNQ6o?J_K(tH8hhh6j&l*E!CfcbnbBn'9GG;<A`50<:Kc`2$7t>pGS45p&P?!ksfv`,1/3sH[7PCZHjmbV2@A5/q&]GfMOF!/c+H8Xir'tb<UnMpv0f0*Y79Y;hR[=HQ)bl1uTHoROeN@4Vm0b)jIkunnGXq7%_a227s'GgT8)tju0G<q:w6LmD'0%5NHnl!jeYC;h=i`*Y>87,_+RMUYC#QTB(/:3+laOUQ,E#7S?&mNNG32rcWtFNQstR=#/pi$^:mPf'0<F<lPb>oZrOtM>fPwFWKdHbkf@&4@7tBt3d'8aI`p)48_0NZqJP.%OLfm@g2W*[-]?4Yq?cLDPWq.&X+3%U=plbr!Eb*rp3?Sp19qtu1#Zt,RIh-sZS3bu29WYZe.TkEw1[XZg(%4Ri@i5MeG'!tn-rqFWsElM&u</JimhD-<8a7JbgmJJhASaACCLAq_S%VaiDb2mOsS9CE(q%ZP*d6Cagp-joCv;%JBG6tZdd1Wp_XjtO'6>sL+)hAE3ATsvAf4iEvHYej?I[,4YC0u1htgFmeNl6R?Y43[J/?#.)4Z5-q&[tQYEdOR9Vnc7nXAj*e3Ksl54k+WM^(oHEB)FQof^h1HvDG9Ql/e+*QlOSSAcUwRF&j3[>nEWj$BjgZiWb.D>UhQ0aQO_]3t2_@5a6dJbs`ZUa'c-h)aJuM6TewIc>c*W#1go#M1FR8f!O-PkwsX]vRoanjV5or8wl,gmH<h6uX$:4EgjsX%7mP8t_!%$skbt`ZdOQcn+WM:!a$SBNUqAUGEtI:RDK')ar<?c7Au6:H5a.weO1`*fR:mcNVn/F2)k90siKF*=117ToBCb:VSbGnI#_-.dP6F&J<=7#C;]vb<SSm:T.o#`]!t^G5Y1thCs()WI4s?<_*[LN9a@`jttgo/_pd@sXPIC)51EFk;>g4]O'g)r#rnw2rm_qH4J2ZDe0ltDtkUOh4^4so.wM!WlfUNKX9).B,>J3)p<Dl?P*6FC8AEXmqKJ,^9RWLd^(=BkAP+lcUSRN0O[sshhnssGfoJku*bO5*$%`FG.L5pa9ecLRfm90T,:rR)K_>pTU2XU>[(qZT?s*<0B[j'4_.6n<&HN@_MA"
         else "bCDUZ[;U3OmTeeI`uXkNa]$c7gk^(KOc6Fs3sD*8?:j!$1wJ:uVS,iW:E<w='CVa)<5bBK>auOfkQZJPiu^A>CPwaPrkvjU&4H5>HV_4uC84KN#QvPGBvPRXGeZWdpm]P<%Ve>Vr]8^[c[>mLE;g4w6KFB[P2*DK:<.H<N;%Xvq`GXj:SJand*bU;tb0:kZuD*?.WsF*1o-3H.eI5)6YtPNHoGWC_?'eQq#K)=r#jQFWp5LJ2h>kR^qlRg>o=0-$:76l<a'*ggpO^[ErB]_'(JDSMgRYk5%Z9_t7<0L-*8gpY%Qr%UYXa74XMeu0bhYX7TP4[Fra+rd+V%p&VJnsf1@%:n%,f&E.OFW)a#4G0M><Spe44vpF4Md7/P^Sjf9mG3$[&heas%k;`buQ'-uFXe%7/;Kv=*=KI8fDemI:5![^kPF@lQKT5QHe-cfs=.jA>3XljibL>Fc8s)*;EL>^KLUb1Kv&BWm'(5&Ff<7uSe$@Y6@h@fgF';tn`M?Ttio7($_H`k+boE&m9JD</^`p#2J?*b6io_`HqZ9SW/'#I$=!/dVw94a()rBeut6<*p/9J/08<GT:s6.Ukw&4w4V$_T&7=C0?jF=L.h@A6^sT&VdK%>jEG9&hBJ]-8bO'b5enqEZ`9`U*M#9X>i1@8HCIZN;#KUF^hsq(=cd*07K]keoTPlc^V5LDoAPPuH9&'-Xk4Mr!=..Q[n^jmkv#u0lq,5j=eVfF)H2<-2#cq%d:as.YMmk$5kFPc36$?N>2qPo[=R#jc'bk$5kFQPoXoIiM$_YnB]%j*EZb_DR!W1M2rwj.jnK6IR(Z5erNQRuXpe43fUusQY17nW/Q-$4w^-98OVuF>Fg3_BOk&<ORH3_=!bf,eVEmb)Yd*s!^Wd93Y2@a_3a:Oaf[wil-^`@gDOX4cZWfKhKK22%O4er<]js[dw&1'2fDuK0nXIluTa5MWPC`qpv2SYEHRvM/'6a-,/BHQ(q-38n!,$MnnVB6?@6_%JiNd5U>M)l`no*'(UPb@eM0d[#@_mdcX,#Q8fWRq2neYnVvrFJa7m>`H;oKQqM3:D^IW#J4W@0jJL:(m&B;+NKXpMsQ-Si*/=ChsX)F+Nej;m=*%pY?;?62[-PJXB_e6NU;+d8#1^,v1$Z:C$ehA.Bdk!VYH(vcpAWV^jlS*Mq4:Pb-XGCqPvkAwFI6r1O(bW,HKJu:;aT*tX;Fot%%]<ENfeI,5^''^;dwLI3I^wE%:TaeLu;M;NYAIgf:T(>D4ZA@]*<#38nAuYbJ8?D@$<</"))
       else (if block < 28 then
        "Do!v$6FU=%'0SDFlF^q6A?bj8dSE>4F5G,N48+3(Xrb+.M6wjW(D,BKrp2`$([7Wf5YInwY0CG;CEe_%Ic/!GV^N>>(sXE%nu=W)t^3o6<WToGc#E3;1q+&V6uvGlj3LAR&(Uj)q5);KdGEO@NLcC-GqG@E1BWX!nw2rm_qH4J2ZDe0ltDtkUOR;1ngSUv)J`B5iF%oehS(,%R=e]lIuCB0chb(]q4V+n$J^&5,.6::A81joiXY78$v>YsJl,:f,U>h^SpkB&J<)G:Huj%A1Y&qTGaCe`heZaK7i:KT%+/V.qG;_op-MGbpnPD*+5j(.`:Rn%c96hZKF?:GQ6Y'j$*ZM74cn1.T&pN,t2++]TZ8s.UE/p)ZhAw>l-wd^!::7]0.,*s;e.F^tlN-8cqi`uT/[Up:^pwGWoUP&U8;(hso*;PW)'3-YT-RV?pbv*su!%N[D)EDJ@d(/Z@fFXQ8OiwsrKDZfisVj;jvv0SHumYC)$XjP489sY5<JFD8cfu&,/V/m4;I?hm82wZhdCTV8$,G;;!`$%^!&lPGDAb2fZiD<;t_a(bkvclm4YJ5Sf`#rH`CK%[G57<ZBE^,_(0lG&D?KpIlk8H>.JSrY4E`sgGr1lc`sJgkUIP&%Z(=n)aqRNe+fGmja'fPTn[`!6p)'IiIDdZa5h>/)m0(#8c3/4Q4XPqrw5*_EefrlLH)Mu3m.</#8Of^u&X>HXU,w'!G_$4(3d!%5n?1ettVBK^+R%h9Ui_'/4Rg)Ju-bHm(bPn9Y-%3Ac&9f0c'`sC.muOc>DwYmb]Vo_`HqZ9SW/'#I$;!/dVw94a(DJlv6_PgD-i9Ka$csTGFt2ntmH,k@3!8-rR/b#;?nI27mNEZ3f`/@@Zc+sWBodD>KZJm#.+shEG+k0'pYoF=J2q<jUl;l/@m0&3+S;Jw2O).-VX=w:0FpS,te^-H)TWKi.rP7*ISWi'P,q;-CpievKDsOp[_UEDQh_TcjSn0#cOWPqDBt$Usw6P#<VI%tqOGKGwf>:9Jdmbm!E6P#D&Tka;Yn:<@1ngD6T[RWG%u5_5oKTETs9H&w&93Y2S7u'Mgfa+lU#f_/gtDGOL7!a>=b>*/[7onS/oaCNq9lXYho_h-9q3.$:I,mD'Q1ug=g9]ke+5?Wt2n,i&'ma>]mDDqIO@KXM*!1*gH`W1=#d*psR=qXH?p7@bqA?J[Ol6p`ToHt_X13Rf'@OQOks+qTh1e]C7BY]KoWZ^m?sVi/c9Suoo#It+V/)*L9h.W]c@'1/YYV$WsYC?Kt6s:+"
        else (if block < 29 then
         "=-c3.@a%`fm+h+hq..op2IQC/<K;W(gM89DDOpoXo'8>U59VM&B>'3Q<Nu*i^-@=ol5>]@0k<(YQT;2rUTI4r@:8Ti<*:<a95='SdC6(jhfPM[&%tWX'7qtVb$?2(#Quem5J$vg_G80_Zn%4uL<<sT/+@kJTQL?#&<^7-Aa4R8Ii](H]6`J-i1guT-5cU?D<1L%1#/-s]SgRNU<q+0>;;[mF_j=b1[Aw/aBng1DLtMU6nZBKAKpd@Qn[X5R7I?7*gu+B<r?@$dQA*&+7]#H-uZp<4K_CEE7@?ZZPcaY8=TUE&Nq[=iN!eUSam`PiNP*a.woMgq6FP3kQkLYte.sLWAA>Fq:&(T+.9n+5J$t&UVJ'+#tjKC3f;S^^I/T2$+)a,u4H-o_o+f*,6&0O6]iU;$a64siNMue7_RPSmQvRJMW$MZ#O2'R3=.u$%q[UaE,92J<sw(IUb,ht++`vSWC>)w!K_@HF^UsBMZ*BK$/50*eDCJF.jCW5ZRJC9GB`)K]^?LQ0^E%RLC2LCkXn.Ldni8*XXO`>i6,Q/=%,BqUK6-DR!8ZZg1[`8mp'9QC7@L)/L&P[UK6-<Z!ui[fSXp;h#E!J&UB>hJGk+LIcC&^ffHw>99iN,cGALer.^V^]@(o^t3Z<ujsaplL;8NJp9m8Q6MWQpS$n(TVQ7]u,ZX2S9`^f&PHBMr'hNnqn'Sw;dBPTlqV]1uq^P:N,FtL#>RAbsEYl!Bp]5;$1!b]'(2V0ve?$X>S7<:W/B@tr=ONCg.iJ7<(<.P<NS'$JVaU6Nkj%&H[Lcl9BFl8Y,P=GZd1%]S=$o6OnaJuh4obpX-H<1lPRg5,<N6o)]d#gE>$]#g%f/b[(d4'5b>PoR^RL#7WXE>w`YLLq$K^c_InPe_^,7]$)N.jL1$.[j@l<['gU<;StB)j[Q%<2_'HCC4U[(;m>)FB[f:0d-a8Jnm]r?P1+DQ?a&9t;J=P[9*#;GT'%$UC(c^Xij!umXs7*q7m7W767(CiHI(Iq.t;;?:dGXj6PLM!.*._+[b(Vi/Hn12>tUWK4r%5_,j_0rQfJu-wXeL#DhI1[:Cq=+]vBc*=Q9<TaDL=jq;?$hMIGd->3UK5m:QYinau':jYR!8PRbC2=nieOPtI3[#IsPr]=Y9g23ql5:VgWh)>*Yk[30eBW]VAsAR1X3cwj()@LC^A@M-G%7_cs(dRl(*.1=[V_<P`YugJqXT5p[!vL5CA(BUX?mV(ow0tB<DLB9=@)%UaYpP3QCZ1]dH-/`.Rd)P_H=cfQSeWMOG>+"
         else "R^GGn=e)-A-aTrFn;w:(LDLnXbmM!,sO;&R/K[>s$^Wen<tJ`OoBet(;vCoZnKSCl8!,BG$Y<d%evjgX4n)2h'p>@rIs4MZsG0!`&]XAH/M8ba=$85On`dIri3#4Zr0+)osiat?dF<7EXK3rcnM=orb>Vh$c6?In>?bnPa%QV$7qbV,,CShi5`wGTfXlq=n(15[+.sN.u3OWAV@d)n[K`PedbU8vP7Y.:DG'lXacL2pBIbj.HdV^-#,@CY*=)Yc8:)D%KR`EUg0mRM7$O&G/JQ_;#tjFgoA32&LpYYVNZo9#4Pebi5f2wGc^Xij&Vqk*iN21.S'i5s%BTG@gs3OQF[Fkj[CDo`@]nA5J4?[nZ=wjd+9?-CduMh/09crD#6,m:d]LT3%qK9F#tjFfVj)3h*B=lrr&XM=NiX(#5[QakJ_C_4bItm_^Hl:,Qn[X5PS6;VagnkIP/End%M0:?RjE99_6S&CcF_7<&804)M?.R=2r_HWY9=mrInIpu/L]17ot/R]u)1DO3WVF+tMbRH'C-5C493HWE$:N$Eu_M`Y-nYrYT-5R-9iM!c^Xij$rML(ADGqaM0Uq6/ukI1tOfV6_85`S3Z[CJorpQH!K]:1,O'(*W5)Q]1lMVtJtFLO&vpXW^9W?e*/6VmPNh2;)juPk%q[lVPe&4WQWV&%,nqS23%Zk@*h=#)b>>w#2:s.no]P7!jvuoicp:bSjh&u$u+6@0jQ$hNR3mVaL3cgam.QpZ>:2l7O_[-]6Bfd,6NpCQu-[Xbu+haQa2V#Vsw5qo#+ljI_%HnBli6%uSpwbk)n2RuE88ue;Hb9,P87Mk0lI#J7('Bj`]RMKLZ8S4,PT6bZPLqn'*%I$6Ae6a,q-uVqZl(u`[#+$+3btrXZdYXA33tS7b-L`K'M`L,TwCHUIuQO15ctMNWK'/,U&L2,7)8Yt^?KX+^3c2ZjBN2&Ei+]kFMgoMD:b<k#[M[4!G1w75aG`%O#M%K'qF-iIkaka!NGoi(Dc;lJuXk1lcoFu99tWIkhtmu85Pk'*%HjB2/)23[HC],8i(-0KTOK^.8!TS>mFC)_K/fV*`(7;3kHp-OGR&AC)>JSvkI0R1nP&l9AtA%pI9hZ`H,&H)`VGs=017$m0QsE?Y901in<uk$rID_1[lUYjX5K>#2tGf,B,<c/t^6-Wa]o<O`^wNMaWn[wQ?$+j0YHo;8ddp^>rN]Z<bZ&TvJ)iZkQ53W)5TjbQ.,oAgf7e=FLstj;@?HM2!,sPER`o-/7KT9:`_,3d'@0_UfAtEuC?")))
      else (if block < 33 then
       (if block < 31 then
        "i*m9,Jv,RSUqa4_V-Kt^E9uZTQ%@s-T09g+so:/W6DH7<sWT2?$;dd'4;o%;R`+(l]?S<v[K^dw,p&23nC5N'$n`n..G.Gv5RL&2=b'C&MQWbA)QFF+;g%:d)VB-rU&NAqC;`jf=@>ddfj(8Y)juQK-H:mf8!U:+Y1l@BM?.Rgl*j'=-D6:2kADmO<8<I)IMKX$alp3I69vftR?[Foc9MdZ2#p0.G5jkKPvp3:Q,YNZ(@!RW$aOTri0:le(v>'R;:l0ru)<kWIRjJL%qK9F#tjFgcNj[ifO7KU/L`-HdY&!=E0sA5tok%=]_hEqpPH[1p-E7F#]fXd%NYND#bu^/u5vT_&e)aZ837%+EoY)]p*+mpRC#-u5&:3LsBXifevA+Kr^m+Lp2$NV+=tsP$-%X<,s.CcD/Zv(X,2m[tZJhitLF?^c^`R6,cf`u6or,-$Wd#6MUi$]%<Fm9Usc?=M2qX-JL)(&YKg-d1^`IJ8PqTVf'8A3iN<s0+/4-6PVa@PagPsdG@[:X&>:7rhENdU17,V(3[$oLfD[MNb>6d=s/[V(1617.lu6c;NY2;$*forlTX8S)oYPEV$Pv:wm_:'IK(p,2f)hBVW.knku0E%3?Og$ntFFw)fw@(0)qVt*qE[4[EatL]fGB9Qi:&X1?A=XE0QAr5/Jj7rJ>*#!&C;B:&e:SbMT,:L`5Up.u1X=:)hVZL63TGnB-iW3soDAQE2SG#7tvHfK,&HFeb(K#7k]2:hcpp3u65W$FTL^6e=L;iUEViwG0vBKt]sw;=q=_3_vW.Wdo.I7-J!7SF!nMC-X=J6V&q!YPLI;i`hF^sUb$#GR00s-t<[h^LAj0G@*.>/u9>Z80d*>h+<CS2YqWfXnB&3:riP!%!G6[lnc3&#YqWB?+>)Nw)!V_*tnBq3q:TFJ78BY[f.oHnnYOo#S)%FAoH&ZX5Bkh,M`7+-<+.3DUJ^rwemQn-sw<&)dD!-VVo2uKP6YJE8l$mJ$df7@5B]nP4k!php&W8AZR%SwM^SOsVWA[YWuwZ8!vJQp2bc)+@:g>+u6+gSEg)jFKM>Q]AwhTYOZeb,FX?6&u'e!%iUjqofO+FM99goF[3`8's5S2Ato4UCu/BM<K^,nGDXoF1*dC)Ad6gAWm>@>nZR*>ftqc>_[8j0A)rHdvaqZ`nD)E;OX0+jZE7GC9Z:au[RW>e#d[%<d2:rS[T;CHul,&Ad,+$)#R'kAAp_gTv9N/T.dAu-?,*7TTCi<63i8iYv!WtEh39fI8.iJb^<`O&[_Nr@h8>mOt"
        else (if block < 32 then
         "cs#OM=h3.4)(ZiQM:p_)kug=Z(N,[AXrODkADF8+1D+FsG(`B(%X5>t*r)%rZ-/Nj3P'u<JnWEu'!`Hn;qI^^u0O0rpRu=eB=GG4k;:jP*N2Wk!/vbhWLVDwR'hfZ9q!XJ)!emMIkZsbLEGG5r/h+/-uZp<4K_CEE6j/1A_Q$4*>SkJ<$L_5o#IA3'/P0oHRZ60''#iw]7u>Z#UdW-.Jp7#k#/^!V+)_,fd,%sB^_[(_F5Jr+J&c0@cgEd,?*tC%r:fVM8o[Pagnk[SWBFM?_;)iD6<nmP);B=!K]:1,O'(*W5UlQ.m(2J#'T^Zc^Xij&Vqk*iN<s0`'dbfk$N(w4v9ESV*^#r]cR$E2OQ:WG=I@!EF64'&sV;Vk$_?%2`6KV!WiXHSMgR=Qn[XqE0sA:i]h;c&!K'?-0^5.:c;8['FTG%@1>pi,mkYq6d%_pe=KP]lcfB_Na-4ai2YQ-:wFM20.cX;]cMpERAsIj2d6KTP(EiYf!flk]8$<7)Sds$hv24R39Y)]6cOEKq1O?[/wMMw[mpKM(3@=fZ)W9>6CbSZ4:+;F<&>Dj`gClHPU)]Y99ee'e)YUWU<S58TeZ0>l'&=]OBT(:^DC._qWW=?/f*?eE@B,/%[DS.E@Cjv%qo1#l,-=sSt)4%)`5QlfK[6rTl;:#NTidMQWE[.#tb.='bP(p'K1S)]Hf]cm9WF#LQ7=E4r:*Kg-5'Lm6j0[$,:FLljQc!q='2Er`U;B4Rn/[H,;Tnb#(B(&eO:iIl?df&m:NOn/97o%6!CoGlR@0#8@vE`lkhr#wS%^h8avk':H?LnR/l,i6GXN0[C1pT3,4cc^`R6,cf`u71iEg2qh']NM0grF>6*^$Wd#7I/Wav&p4[?W>r]#gNka3&,=@u3Pkm3(L4ctO#0vN^Q>0CZ'3miGlR7ZG2;S#$a(nMB8I-t6]iU>MohNkMmIV`]cwb>U*r9tJ]ppA[@%m//L`-HdY&!=E0sA.i&q:sNpQ0IX+c+>:db]Dpn/L=$]^Fb'55e:!Ys!<VOROQKf/q(>3:g*U<>p.#GBwu'Ip]#(!rMjMIHo8cF_7<&804)M?.R<3aw.n%,J`A%BNd`gsDOKU,9MA*foZS3M`q#oKUk4!lih`M=,kTVQ8$4Z$!R(@b@3P'Xo32MR^<cg0[DEE88nMoAe:<(X6tcHTL-`?F*'C]5cI=]`f7X^/r0b)k@a6-9HT6ZkfV;G35q+%MncGGmX>TK).8.OlM+aZ/Q-`o8YpkeR!=]s@NIR^:n%%,s*#lFD<en[j,j6"
         else "m<NGQr//Zq)lST6&8*i>!Ys!BDRYN8KVTKV1Q/Y&i`IChHs'p+6q?D^)k@a6-9<>2>3<kbK<?u_LXu36[j394=lgDZj7^Rqk,;g^Js@Z'3m+en]85D1kj2454IK%2H-GO`C_ltC=pp.SV(*Da?L7jW3VK)FXW5_,<)(4k_`Slu`w)-?mK7%eZW7es62>RrXfXhGM=p?h!lV])K@@2+M-CXl%s&2OF#O>>FpwkUD+vQ5fJYl3tissVUqEp,7Bi6tm;JH;Lhl=9<vZ]E4$wHR?G$=?bZIh&Zq't:BVtUM@4d][)hSVr7np96U/VB@4%-X?tshR7EwCBPdr7Q(,Th8RZn<aliC5&%@Zj&/aMC7c@`Xm&Aq6o5drKO(X<;rm<EAvI;0r#P,$X>VSQZJo6CGY?Lt2Bp,<;7:Lmj3p.FpZXcpk(q%V!@wh*wq>i8o/<@Ar@ggLtK>5?A-up2h0TK<IU%3V`lF:FgXS!7RYFbD'9@rC3Irk/Vw[)RKe=r9_n>3W^n>g68o9BV-iN'>E;b-(*'?n(+/SMR^A5p4[qh;m<(8Y]`_-<%pLq$Wd#7lIqQK#dt`dC]O4C&:svLf,^[iqDas>MavC,j%ZB)2vj)qRB+'r'BwVf.,iv2&8%Y31'@g*'L%.1]d?3ChfJcA)!f#c;CYq3>&m,cH(Yn0LQ1(QV+2Q*'e)+(<oV8Tc<ErfiPPA>Jf80Ta($]:,Y@`cQSNB'eAw'^>v+9FqnA5`LW)A?S.g-(M&v/1mACCeKdBl9t71M`OD?Hj3h9s@WqJ:fcYD^1,X-KT!vANk,]5bg;E#/l&DYvh3aw0M+NP_2&tNDFG=#G+j6kUk_cJ88L[EjMag_hCk>NFt'1l6QD,5+S_=(&@%B!jK#!B/b]dH'H=wZ;1Da%?Cg.7m0]F.<oL]?OMjV[[$!a?0wa*_7^Qp$e%AAo^nW0qHag]<Jgd?&C?1tW;$.juw4fqSig)VE*6L1CWc4&1Kv]Cee6n]73lkRj[NX-LMGoE'o;]EZ'26?NH;W+fuMEpC9ke)t9e7-gw+B'2sB>/vS:JY(A?,d>6Dm[?A:UK_%oh$IsA6A;Qsbu#u0(Ra*jbu$Q29e&A-mZ^go?*5<UBo@)U)!f'+4U/,97I^6lGF,WF[*B$RL%$/M5EI:CVv2@VU1+oMWV6uanWXdw#/m46,b(R`Fr$&.')sJkm+YTN#C'%_!DQoI1?.M+J<kFIPC#&nRem!?<atnlX&C3Lu79JQ-7RplrC(NpYwK'Ik5KshF+bi)onWF<gI0CTb%O(!"))
       else (if block < 34 then
        "28?$-X(OjPAqBE<Y*6%1k5q<.cBb@aD@=?4]aUlo%'sA&)1;!PVoSnE3c&U/]Lk?28=3o@f!]Z4tErF`4Iqb%/^O)OYe%V67',.3;m[9OFc.ZaL[,Khi=g8hlgh>,GWd<4lmZiLL+EPBU[6*@UJ[UC0*^=tZrah/1)-GC#uV3oM,.RHp8,b;-RbXf,/bp$qKNCFJR>mvD7!EVe7,HjGXFcWQ]Q!$K]@s9S<4MG]dGdDYg6BEemtr22HSj52,5=;rCHtnsv:X%CMB<v8tk8^^2wrj(v5D42$VP%L3?U3*S(qp?'I<XV!@l6?UF.^eO`p^rdm=.3X4:8L68%_s<D!MhHB*/G.b<iK>hG!L7'SLnCQ8vo`CufDcFcKhRjGS`h4?<8<JP'E7[.I3w/[:R$:jI&^E*INiKtTof]TbInQ9^[OrVQ?B_5WQ.9^@^3c</J)Rv>ZkSm*6qevT`>4!u7/9.5liw_6,q2WKC5U9Lqm)2hW`H;Gk&WQbs9acIiXi;:oLU>2^cY[+Z1iNBP2-@SUjrOW4IYZOY![tFfE#:so@2qu9-gPO6t#3<$RS(DBV?aw9%SdpB>/E.(^j6+e'jV7XKldI6ihPo4w*)o&Kei*?lwm7a;9X)<A=HWYqqYa=t=vsH0?:7p:6GmK&!PV/EuHH]s,2_HE_&4_I/W!tp4Dr4/!7v3IM%Lc,Uk1CWN9O^.vBo#bN7<!GH0aTU0TclfiD?a=8C)Uws@TkW(RtW1`EfLA2c<'*pS2@5V/ZT:&93Q,':A6(>iTT](wr^_]PM6J*[[Y1p/tX7pumISq>(5nAg24[BH,E!6q1/GW%_UwBAhn][eLN!$!;#H^HE`VH4<c.u2Y26UXL[=2J^*-UOItQB!$e)ae-s9^.PLBf@LIBT<jN92Y&'(0f_/'W$&V7G8<Kt8TLX%pki/Q)c$;djWeZIB:%i%hc>i*9[CtOs#.6M%QB6Y4l)MGM5mLCuN]kB/*Am(+Xr9wLM*=wb=frPk8gB>JPhNMaV^'IJ74G6(;r!E0-i6%U4T`$:&nk7.>@MFHqZ&UB(hn&hJ&Z/?Vj?4_P(ias%niFHmdn(46:<<1sUKFXV9#bsOeOuIo?!]-'DL1bpF1hEO:oip-g6,FY94K,a?iuU=/G>EuHS^jNq^G(H;fM)b2Shfa;!l`dkM:.io>`w]2<o.Iu5=[hSX><wg>/DG22&@Cd%O$L/I5W9=#[7W+G&M`_4wY,&LL$gtJ)3QXk>Ft(HNu,vf-58((iZS7VO?C-i=',>N>#lCrfJD+(wo#p"
        else (if block < 35 then
         "k?0oi&Cs0jL:=8/lM;0<AFBTM]hWeuM;&N#,uKFF;hs23%;k^4KcVt:^(6EW]LVTQ1u9FWDk+=<7s-).aE**5laqR&ZO,,:Gn>4ilEsbSRtG<9R,l(7b>L!uNAiI)]ci-d(w*%<(=!vJ+*NIOh+M<lOtRu[&CsA5N4_V<*bhuU1%Qj&7s@RtL1,c*]_mSMp%_a(-]ZNRmB[IpDQ]hkMo%s@Mk&_K'QUITKC#tcRQwO+0%t4uaclGAic)&SaCghm<%Ggud/)]r[@X=dKO4FfRP.TBCITUvaSh.=&CsA;N4`%H/g&Cc;3$IKa0SYTZAg$)<RnEnic-gP!m=FBB!oE&rC%iQTTgrUscHNB=v3Bba<$C:'hFnmEB(eQ-%Q6jb7+'J/vs20[h+Oikh]h!MHI,HW63^U>6&(r1=Qtj'N['e)^^6lhH3Cvd::DlnaJ?Z43J*0M>f1&T&4P525Yt#aG-p-(/?Jn.=W4PBlSZ7'/Su7dTN:w0=DwO04(c,:_4HTS;N_gK^h<mFXJt<>r6%SNCDTZD-r_toRT%!#kwsP.BXE7^/h]=C/?'qTk9jI92oJ^;j3TXMn=0h;n)SQhM5JI(7n.)WIIBSC=!1`8NXtNb!nL2A6-Rc<r_J#Fu:`?d;810)iKdNEL>Rrt-[^_58W16_vBRINwmB654`UW=uk*G;RC8R$Efr&+9+/['l[(g]g%g7lrR2S^:0],^?^h+CS1%%^F<I,ieDK.4T,TqcG7/Y>tsM9u1jC&''7mAIo.73mJNa(@KVaA^6/,j]S:U1[Kg#JLb=&IB4ZkI[7/+q!k<fo]g<al_J6kdol]e,ONOq87T!m$Sq^<>m36]&7^gQ!e/OXK3Z$stM]:hmq8-`fc$7qh4h9$L9ta/)-7%5b)VXlZo8(4bLNfKpi4VAAVF3T9/.HUDNFqY<;LMXJB&<#u-lIwq9hEW`nLVFjGX2VaOBVO:&hO=,V9i.(%jII9sh%_;:KRB!aY;`vnOY@S4%CuB9<B+N#;H*`mI&g>I<?P0J68KY9A&m;Oi*Orsl]WGYCB:LKZRgo'HNT<CSs9VDG&K'sQ5Dv.p%aWb?#m7*ukOcI5C#spVP=.XhKHmYR`S;$%P/sqp8Y-Gn6<R1&@!h)Lk9)UVY'/Lt'qLbHmU]Bi>r2L3jMb'>=*:7_F6l#d*l2givYO._Wp*S6bhG-Swu:m6YJX)0_5JC^AlJ-Y`G!ON7R+=FWgu;YrSW>]??w@8<X86k7+dDY@w/#Oj)Npn-v!PdUOBY4eplEP7pDocRfn)Y00Q"
         else "l#=]1^u@i?X<&99odNO_2b?M:1q)rd1]r`=6Uot@f`Hn*?OiWLB4@,YM8o[PaZ`):UgUXD%m5E*='bNfYpWeA7Qn=en5.-j1@Zm^2JQ_`kE(4(4V+pm;sNILV&^pC?PLs^*MDiwX>(u;LiVm9*X>UmLjs,P90fIUGD`!6kEngK?VpYwa[Ok/eDD%Z&Q/NpJn#UUouY/uX!m@S/t$0%at7<8A>T*X;b.7,,lVN?5P4gK=j]99j]?@w`ZtGR1*-6hI)EjJ>*uwU]e7F+pAOJltC807j6k)5,uaw$7&lp<E-*rq9NP(%bw/`81)k`d-0%i*.Bm?+A4Md<;5ObK-hPbv@o8-q&DhMF'i!>JEBFrV/fO7;F4Yk/buwE?PK+Gd0?LWlHj^;O)2#GRLiZ,_B]]Dr!Kb:DIAXlaQWgZcao[`UQA%-]+vL96i1*`XNX=PF7>,<QCT[/q%wv(*l.n*(7ek1VHUjIDX(O$7SPM4cUbw-nR+hd9`RRhC5+$W<ajIuiHs(bZ#??_m$V+nXKIebX(v!38`RN9l.+]-vVZ.#PEIJ9@EK1C0A-$ALbuZV-A39Mg6&gkikP'_?R#>gvA^IV99SvnOV_VO`A`rg?X!ltb/t$0%Cm1.M%4JbmdLUEK[j%96se^::h&/)i-O]g^6Ae:_Yf:#FYp)4+,*pVr.5?8VlqWRZAFsD4%Y`2ToZKOMWBj=%q0j_Z&HdI@D6)m^1U,kZauT<aK@.2l%S9W2kHG,>rn4m#5P3r8]o'Ge)OTvpT-Dp:6@3Qn2mT93:O5!Wbb,3,`$>0uGDX3EE*wWjkFTQbE2VS&=pBR3qw$c+(vp[VQX)-u[tVDRaW.LC,UZF`LRW9P%OFNE2WLk_qF2T?7E.%#H$o*u.w'ET4SL)M8%t'*>7LeJiU%q$S%;Z$X6BP$AZVJC$+9+Z[=u%U39^7JkVG`Yqw$bdjSU@'*e4]S&DY-Z5cv:oV^B!u<v_bEM?5DE_A'<XH:S!t,1nXrG%n;ActC_%56hWhcwcSRIS1e]7'M55fYPk@^P1(ABh`$Y!Y#+^cS63^VQfr>UJM$VeNvD1KK[5aH]4BqFthZ<^w;No_6kYqh%%0YNd$BCodK#(V0u?t^7^n8rIiN:Qq_P3TI+EXn`dYM/S<s,KG51G9KvrI`VUqEf.7QjkAu!idJq3gkm#Ob&VK=M8jnMN($^eXsg53>H4b$GR,d22H*2?$pDuVlhGjNOtB8MdoMr'7-h;V!S^:(!VR%rSP7aTVUT6c[m.oWfF`!fr_c]hmhjt%a:H*SE"))))
     else (if block < 42 then
      (if block < 39 then
       (if block < 37 then
        "^hVs0]3brDiiW;^]RW3.E2QVFoYN6cb>6YmAu7iXY!r?.dJSZPLnQ!)!GH1I!DAiBVu!kmbUJqcIB:ahP?oVEVp;:-&dvbRppX-sC5OpGc)YQ.]iW;uO'gvwIe$Y^>bE-V9BK7&Snb6SWcsq].3w]Sg^m.!+*RZ&+1kU_>$KL<8NL^10cT7&X3$nERQm[)NCVH8_0nP%/I[9r=(S[]*'VHM+aMv$;ceV#7&oc?]]$)7BLue%@?W.=:?f30ndb^K%lCeM!mST_&Ar<nH@]M_a[T0w2#r7AN]ldlTQN1Zi=./bm7t,baDMWDkRWX!a[jX0)h1mqm)F4-,96.Wd/aPYm)Ei&/-4EeXeKZUC/<C=>9YdWi9,!:%+aCe6]s2^M=$$lXeN41MGMj4+^84%s5S^hY&B@G7^f[E4I%ApZ/?14TA>cLSM`/Y$PR*0H]bTkN9t$w09ODNEsl9YHq(ZDMKIYva^MH95Bj&)iQ/BR)tM#E_Ko?;5(e'idra$#'X6<Ru%0UTR,t@%9HtQRf4_qPl1qH9%d#fYI^$.$(7>O8H,*f[dp6kG.-[8`)ZggiE2[YFrLuE9Frka_Oq-SVtO@]QCa7GCA:dR'!KL=.]]lNPpg3c^fiH'tX*lDolcDn!)t#nc:THk`&<UefH^$A36D'cAtUG.&Gh=Ail[767ro5g/5HlA<YVm.]m3Nm5tS[k)k.tm@[-J]Pfud98TnAVl5'ji-25o9`p6(8r+Pr*eH8jgB3mDoj.lu3vF7BV]M1cskXCLRP5Hl[#$i?J9FESBUa]^4@-l2;=,'Ucv;akn#LC+8Q$LawW5I'V5k%ph<^1eK8m>?96Rocis!lhvA0#1-eEdk@*G4)hFfk,6<M30q0j$qc[r8f7I`cZ40JA<Oj*QO4$i]4j05#=NpI78#ktQ^[<O_.ViM3mrPm)f<^Xt[%4gv^JL5k]SwmW/f$mmY>FUTHOL1>C]BX'uU>5%S!d+u>MX2VSV5+;W9a.@PqSbFU!hku*Hwo';+QT=PwUMKTa3@Y>XT11rLodS?WMTA@Q/fo:wY79Wi-j0ml7gEo%3Pb^ti)EYvLkq8L2ieDEd0:?V:]c)eliX,U38I<%_I5ero3Z$Y;Pb:T@e(3Im%9N[?LTrrtB)n8>t2d]U<3IXrE0l70V3&ge_8q,b!7[_#7)h(@/L`-HdY%sQKRmu=Z(1Qr%daZo=!G8pS#Hc+klQP9?u(uK,-Slkkeg1.2ebZRi[,e_NX:HbT^?g`_?)Y/3QR395PIpQM?._jFIEZi-8p:^rh?ou"
        else (if block < 38 then
         "7v4`T(6IYpi[3D@3&HO%2dPP5<8A!2[@%m//L`-HdY%sSS:OT7'X6>vY$jT.gXBt>(sMM3o#`cu1]s*^)h[_c]1aap*Sr.1[6!V!]e,=f%rKY_g.0gEM=m]mp<WG?!&ID8@fC2;siF?!B)/.VUjoGS#[H+esilYscZ<$`M)G@a2oU[K[[F9v%Aq5hDrV9oE#vR;ZwrNLu1f#RG3Na%&CN?$%LfOGi]FF-E8:@&M?Maj3QR/;H2]O]6Vmg@5d:VQ5#=NpI5VgdiD;B<7TA>qd>)mg+Q(ABf/^P8WMu'??XSm;(L_*n7mlT,O>LvmFT5J]Sw=h0U?+/^9s]@W/W7eWH^)8)$+=<J8eP&rLiY.*RlV<i&(5UT*n6<v/9[hN$!^v#l4X>U%OC!FpE2n_4Hrle?X95PY/VruPo5lW)ArKpT<dJ,MAwY5EpOUum1$LN^9VY/aleWo<geq]mE(;]+&tqw^[Y/gcuMVF33or.]Y<@B^F<YRAnn$L]eVXMo7,a*<4`JIiL]pk9=4/M]$5Kopn-h4L;&9wTqW:61lP-8&sJgh!K]:1,Nv'(Yh,qkt)dSp&OBgWGQZJUG::(N>$peJYvA[OY/(YXijnpwTHkF=82SgudifT.<O2_aDMccFG!Y;U,KUisVJ6!qLn%PuI,p/si4V<mVGJ1[YlCFh+*$91Yd#&BbpR8l]/TKU8QklkWm=rNV!5<DFI>@OQTO?8f.%1-eoQYpC5Rh+K?6H5qhX!h)_q=!i_LVuK@5!::dVok2bOH,i%u54slXRrS!aedW1e!=-eKaDX8`>0buw'=*Fu(:N>G)eQi>;jXbSJe`>2XXGX8`^G#r.bW#ibXgKk9ds*+o]4IASFdv*heM#w*!^N!>,C=leZS*A%C)juHCeV'wdQUj8U(k%'n934ODEl7`rcm)aq,jbr8PSe@U*N8(-f#shJ'8KRF=p)a1JGkl-PKkWG_B9*$g&<(2r.[sw)juHH&ojCNA:$(bg5)uK(_@Ofog1$k;b+rUSJ=Id'8KS9=p(Tg7wvn<>%hcI-Ol#sLn//1k2,eMFP]Q(7a(+;ch_wD7RD*tNcOsr,ko0=Gg7`tAI>@s3%D0s$Wb;(/t%;DW6`tBUbZL8MH`7:&[Zoi?oXnZ+B/!iYjcr2AFs?*4:/=Mh05]nC8CdZUaNu`MR^A5p4[qh;mEpPE+Bf_CWd0ZkS?k'<*DSo>2NP3443l8b>`B!c,oaL+HV-.H4'IWLCfveb@++H/L`-HdY%sdFFe9-Uu7Q(Z`Pm+IRjJL%qK9F#t2YF"
         else "E+j_gbD<YGO,[=:.H>/M*e:*X+ei*?3Jiv>I-Ik3j'QsO??g1&NXXq'@tuN&egOEc*9i3<iC29o'8KVg=p)b<bGIhm6Igkk9::qq2D4AUdE1u;O1/KqX!ln[kT==Y<mp/%r#;t&:p]a+*v==;ogHR[EC9c9q(:08m:H@T4D)b,(_5]vi4QN_aMvG85Vi;H)hg$1]/KPWPJ4'rfL7TpF3]iGp[n59L;/2bC4Jtv;Qv&b?M+hsieU)VG3R*'=%UPMo(h;PDDb8&m:K`aYm4fm18jO?1,&=_k>1#n.e=(PU<X6njpX*W6UOhfVvCis[GF`GeI@!jJYG:*=vma-EA[plUJKJNl7l=uXvS[=HVSpAXgQZn^b4DaC8p(3AX)rKC<=>St%/29k,LuFB-JRcBPoqdZFZLZn!g;0?Pa:*are?Xj`7(9EpD_$Sa^.koOZtqF40AuG=1oMP?sCi]``YK;cRp^HA3jpP;IvXF09SvOv1gXlP^G1`eF4m&rGm]P(sv?2n;1U]3dreoRQ]JYwHqgOdkF'rh:Ec&^W8eP)g<VDR8GrY2-Pj*w3@6Gs:793%kt#TwvWad6-I[R$bjDTMEGJ<8=XXel3<@5-IYwQk._2&up.V^vE]#P,JC;(pBX[Vb*%(:0eU<euNq[('?L!o]w99$cNfwNCAb:;^t7H@a3IU'N[#+nD_k5&k*KRNX:L4%j[/<KBTOe=p&>&8!uf0H6bX!C`S5q+IMUJid5]16=,(8RPi%mEV0h+auS;%%wv)cW!)LJP@2PtD(,i]*._s,(-55jOCea]7RD*0a!8SIY>,im!L,BW%wu9gKa0Z2XZC.'spt&.$'#,(%lq^5S0Qw@)hjM_i4ZT`cAqH5iXmXvUGbga1pUJL;b+5R:&pi8&7u016h,gf'W9JvA:Ap.D(-070-_J!LtNgTM%gHr^q`NrM3#3CHkohD^RiYL,.&A13+t7]Jwc,Q&nI[p4hV,(e7'^+!ve6ZN84$Blg;R/M3CO[<M]-han4,ho8IE*5QI#qkWO+-r8BEgX76koNGuuMBLZaC-+[brX92_:6@LJ50JgZdTA&2Mb^?&Rg%u3bc707F>.eG1bDgN@0QnaCWh;1BZCM>Q0gT%-jr?L3>qvA-VWaDvtqJ&r^&!^Ed?^jH2&G4]2u`ARc,uJVfWpq2tlYLr1kkj,r=pKroM6w<oeY?Di#WP[Y<4X/M>C>wY[#rj%OGsb09N@vFp)AeQk5f^/unm9TA?(-gEtfK0+jh*T^tEse@o)EC9%%,*0i-d7a6E1^;BdY"))
       else (if block < 40 then
        "5(Z%J2;eA%%re!pOvpB<7,n=jm2bcCNkc$J>tlV$<4`Sc0/g%W3QTK<8cvT%E9.X94I+ZlB#,s6Iu$+^4.@:*j6JZ#iX-h0?F4S9'3pnmXW2`Bi6A_2[gT(Yqmrbw=K8,t/9e=iX7Z26E!^-(MEjO9V:D#9TU25DK`Z3@-OE<h7H/VVgsnp&rNwt2b)X_O;p(3u]g65(>mqt_1Wv#HB$d:N3wHt2bUK8eT_[b;%<HG8/onLDL=Ih:<*3R`pI@Y0_8i-^;eg?5Qq%<C?$(9T(s[&;#Z@r_Eugu]_b(8bVBeNCZN7SJmnnMGW((c<8,`I^Qr+#MsH*6J)%!Zn,WH/V^hishF@^:hl*9U=3f+N>fLhe11[F3h<<B.d2^^r):FuVu)CJk+',l#]4?gKgL>DSio7,Z&<4eQYd$#>7*ndXFX^a,5iw[(/jYMgjn:(A+G=($rik4Q2mY]b7P6Zju6E;O`#4lZuh-g*0Ir=0W7Zjb7k('8Yq6j4MX(]tN]m/>+B*:@(rm0Dbgs0I5^f@_j#RD8#FBmXp9.iSn-7].kav`F*A#iv-mD)>akYl_ROH`F0<<WsOhH?p0FX6bfto?G4]DG4E2@A>5or803^;q)E0cl8`$4FeY`?kHe37K+eRs3#0&h/fXEH?#.kg.@GrwaLBIYN5wq8ILwq&Fs`5uB/]MN?]pb(+,@FvfW-sb^AC>onioRG$Rok>dTiaCp4#^IDH]Ie%r^=N[Hr*NAcBKi=Y17qU-m6ZwiG,$L8ZD)%cc5nNIld1c@Y9n1nQ)*/D_KutAEDM'sfpP)akpQEB<ides4-,9&TIa;O:Klb-TLgQk+opt9#VbQH0!umVE[Ew>=_mCPvIWI^O^cwJ!_(qcnn36bU@Gj#t)Q]/Hna2Z6Li:^Hdqs2aal*o3:I;]V*mv+_RZ7TkCp&2M&4LGmS=;d5L=%no!7K+ueD.Z9>-kf(-Z'*GD1R,8&grKDsZk`o&7HOI9)&UQ.fkj&#7iJT+jGRDmqbOboEtT5t/K#h6w/PQUSekHPZL<;emFtQ#@D_)kc)&99(-+vRfD8V_SX[>aG4T:GZkmRHMsk5p+MhR9l9m1*%g$:kwiP[5<`7lLBr,)pYst`!DvZ7^kd5TsNnYDp^c50Z_C6elf[3]6&4GPr>TLg$M69OL3i+@em!2X$+LNQ*uJ?6n>*t`#-<uKo4oCq$q&gt,17Z1acupU![Y#'s^9.Ll%6h=.o-tYiBk3'5Ob)q;`?c;JH8Dj6/o0p)[1hQZa!3Tr'(_2.hN4VJ:`-@9*lVr"
        else (if block < 41 then
         "kmV[R$mZ^%)%V4_I33Aj,)@=/:+tsM81k%7k_%-;:SnBOqqG!P6Q0vWHppgq(?/n>hp/CJ2kt%<P0HU2+r&prI]r^ZlDq**VSw6MHT!nO)0U.Tei6w2JM2@LrQgq=SEkIp@hqI7p[;l/(r9ouc=Y]eahq6aVnO5m7XCl*u3wONZ4R?rPmfb%/4S0)8iOZ8$T,=MCH*gE:@gYptmuoRfgLJn'F@<J&k/H7=`A8K8<qvfJ7G</J]MB]J#MS+PkP'wB0qbPRac-(niZ=YWG:Dc8RE0$0^`2e4mFhjO_eM_>%;%7Z4S7AYH^6Hc*IAfk_?F!OeEC(HYP>l.kZtuKJT)GR`YOYg+l9CB5+ctgu/HL7lXflM`:S.F5U7667'6QPsBFutE>R`'Lsb-7;K+E!T?9o)Lv(YcI,05dKd'[g4TmZjN^@2+rkTiKKc:`'g%%l6dN-%'9I=m(7n#+pn-p.,VjEjn(=lHGHt(Z9.j]`$rhMA7hmRM33`cZGlN.Uc)hlP%3DI]bGMC25jJ)wKLOug??upku1l=C:Tt;fb=ega7;Lr/6:7as4%BUk+fwpB6]dC1pii>p!(a`DOqbre7TQHL@,Icm<ZZr_dJcIk'*UsUD?A$A@q#9Bm>no_(8H:Kf+a[8S1k^<t/,`^da@2Wc>7&e6YVnhe7Sg'q9/h[(A-^>fD_WpQ*oo!$!h9@t:!LWrdFAq!3L0&?qpEc&k,7DdKHAL!<iTRpW7@7XMFAN,0,q/-UlO^XKMLg&NZ%ilk,%Ht?dJEPr!1:4,hkg48'3cXY&t%f]m$8:JM$2c<$WCT2Bj;LFtukr]Ug*TQcCTmqGlQ')IZ6U<e/br5p`Zow,#hmO^5_FQH:7g:W)jPkvj@T?<]fTHf-)@l<Y@]q*g`8lIhp$d2wg6A2<YgRXS$15cH^2R%f#JqR5I9+n#?s_tYRmu-s@9lXYho_m=Y/3mMQIC)2PELFc)rv)u'.3k]EK3Ajv953^Z8o(7qN1PH(V(7#9]_ZCa+.rke3J<Uh2pSN;7dap5BHDn+m^G%QFU_R34V8JZ.YTu#66_W-IL<c*6D:t^dPuiZ%mU+-rS8ZUWukXYclIAvL2%#FXSoJFW5r3-5$O2NXW^+:[m?1DHSj?rkI2A*RBHN_o)@:i@?Gi>V^M>dhhv`7q*v%rM`M<n&9W4PdB,!I=%0ka+uh-Y2TgIY6LIAlLU1@e]O@Rs?vq5NC2[PeSOUJu/lPlw%7Q3[pKcl@d(E4Z<:dGfk_$W5ZHS9$7_Y9+oF^pBc('@:e9Kq=mUvN<"
         else "3NavE<?jCeYIX=HLMgt`fdV8J0OTfXV^_?Ehd_Bm/^m+`/a9)hL@#Tc$]WWO_3BdL;]?tL@Rket+),m?HbJ4:S*A%C)ju@Z,;suH]j9TPLn>pQ&sJgh!K]:1,NtWT-R%/%`+D/+[E&;2l@C-$c@dM[&T.<H(a6FP9'(%e7E.%*l:Ze17B/q0(cu#f)#^:I+:L?$=QL/ZteFlDp^!9!Ti78If2Tl_-[p#i/gq/#e>7%Q+cp*@?3k(E8MG3!s`8VO0,,]>4lN&Pb1;47='t1/F@l:[<@%]rYU+pP>9+?55MW0XQd8L70H$9)VIUuKY2rjEjfji),eo+rQn[X5;a::E>HWWJ;^wEgi+'wd`nko>9cwGAc^Xij&VqjqtcK,bPLVY/3XASQ&Jmn8TC$e<&KNFP1CXv=#d5Jk&mYaFccO0Lm;w`h>oalq.%m+Z6LgNI6rTkd,;suj#<;d^LhWmKkbMwm:1E@%4%BUtFAnNd,dw6S1]rai9gE?_%OQ;:#3nUVRHeA:oOrN'b5^vc>:S`$.o<le1:>+84sR!q8%spMNC)d(t4k;q@iT^VkcaT;Pqj;-Z8kI<N5+754aGn_SJ^.',/ci>roR74N[G[L4i5YFD62AXb@<*h0.QOP.mO(dDWE/;=(UB[K?!Up`+bW;257<Fke(GLXKF6GjP$Jf$MU?m!U&:<FC)l#.S`Zh+ig-B%ApwVLECbj;3lU%_gEkS!ilKElkfuSb^,q!PD2581MXj^Q9l71Y<EL[:H(jwp/I*3.[BfOk5v,qA$IFUOhkodNU`m:#DGG[MmSO/@Qq/D;R0W#5O!_/KMjG]k>c<H53[9ud>5[..4XOFH?iUm@jZ6fN+@)BJH9hOkfOl-LW0!AQ*uGNVQqQRQR7CPZr)1&$]iagUNb(_ZM>Q>bKr5]p_bI2Ha=5RS@9;V9hX.0)YA@H_YN%Eh#h/EOM(jS/;.RXQrE[P'eHX20aS5jqj6gQQT,])&1rK)U(O?bn=p@i5f3Pv`v0nZ_sN%#%(e7'lKXk#-8Rtgb+fR!S)>F%Cn;Sd9R#4,,NvsY.4o+M5_sq_4U?c$H)eS)kgO.i``.<L17iH6+crJKLp9Na&s7;K(NLvZ%Oqoe,0DG%/(D4]F,#5v(+Kf6&RM5$,K`ESVOmfZM@h'Dn9Us@nrwoN74JZq2%?X@ho7G7fY=t`P$oK_eXJSL?7L6u3J&)F.%dZ4Ma:Tc#J]tFQQ&IZ1N8p'NDM[T.+HS*@OF#G=._su3d;jaHvX8hmvR?t'8Kv<Q7DC0@QJn<%mu>`")))
      else (if block < 45 then
       (if block < 43 then
        "Udk*T(waE'<H`dtLW]QC9NAUN,n51MSIsiBa,vB2ES6?IPMIjmH?*sh<]@VqPr5=/pn-h4KPk,jLbNdm1Y,]%L$i:Qe>=-cEp23wXM5S/L+B[O'?hj]9p=3u$-48YD)P1VIWs/J:M?-(AMPg)kcCOaYp^ef9Dj)8@q[td`,%i.lvRA+#tb9F<jvQp>?D$sPXfR](%Fc/_Nn&#jfqr*B^TtOSoi[wt'A+WXMV2!-@.^aU_a3hJP[k'e6D!p)8IGIK,7F)LMrh-#D-jZj^AhpH$gS0(h62sojJwP,AL[J01!TWjkPfYS(;QGNsKVg6jWBI&82?)/3]]G$=^B8#>qL`P0XsEe$3Un<E&F=`-aq7=FtPDk>e!(+Us)A3U[Ld=K&c@YdZC_+?T$YG:R#6f.!-mrBmr5`'7Oc3t&Fo.#5Q(N]/W?kl,-XA8CoHR)<pw6eRVGrc([!=o`#coi]-]bqbdn*QdPjLGj/qT3vpusn.+fa?($s@sL`VCkS+T&rieH^@9AvjZ0vvG+E?6:2<5=c#%URNY-`B`;]P,,tCja@[CEk0L#BcQdw)9;^a-e/.WL))'V*JTd%b_8;teaU@_]^`m;%+s;B1:%>Pt?T:t6.&fJY#YrqB[%L%cP+St106Phw^$DHL2,Rw1#GAKqw%PKsa9f%[CN^7GF6V&>Rp$'T=aE&9a%ojQl,HhIa,`t/VAaob6#AP&IglT9O*Al9#N/<A.8Y!89hGdJ)en_vRT)uL_*+]('ow'l60D!utJI'R))5U+sMM*QRFH8HCjDVt,E.f&nI&e,<I&e1qH4[RCrNRrZ2C#e1ERB,<H4[OsgHG=Yne7`m<&jJ?lGT^_oeSDZ0X]/a)KkM4&RuFC*a`Ij!U#]`#F_fITW:9lYCY<!_]r;Uh$#6)OM(o<ggMKXB=dJD6I9.o_0?d$XV@M-cI8[U>j@>%r85Z)<]WA7o&%8P`,k3[+aN(ZMhpjZ3%]5sg.(nV+p[NmfTm>eMdR(>N2s7`^b3=#NgY5V`<vSM!vAR@7&v$u:K*ECh9GNgoXRK),`PWVFR-RImCrY(Z97ck8>10O0sPk9bgTH)UK4V`cdBZ?RuO(2r)u*jL9VPhpTmaHKo;e$2fpmP`K%a47j.O2eU]ewc/8sfmI&g>F,,@bm!C4$=6U$eDG'lW#BDO%BbBT#WBPtnhf93Ec^YDu8O.k#7H((Li6K>PM-t!akZBr>-Y/VgZhSoYN_59X25o1]6bd3vBXH$HU<m06M2(B^<+k`M2Op+lbEj,5#X(aJ;d,T*j6HwE"
        else (if block < 44 then
         ">E.`56UuFY^S==D,`cd^7cr)hst7eO0tH6o'<X%Fg.Vn)7Fe=F*XM%lXw!o)F,-k%_.-!s0*:j-3=YT[cTPqbACe+t@.swj)XS8$j-kA'1^W,cp:F%BE6Iujf._A<ih,c7IC+:_tw8WW^e4WBIe>r^Hw.Zg9C@O-9s>hV/$?eoJoHL>T1C[n)+$>ikXtW6@927[dX,-Scq*P%+t`t_MR^<cg/Q0Yd=N[sbU@.g8OhSeSlL.7%7TK:jn^!3WC%<$o#`cu1]s*^)i)qLanGsXoG@A>qCXv.'4':D18HRNB;`KZGA`<T)vC*l_ma`trJ>p!JDRvKdp3VZrJM'Xe]:)?-/s_FWLLXDJ/vWR'$X7L1A&;Gdgso:JJ6$Mbw#!s^1a,HtiK2BQ2mMkQngcUF>2^?LJEZ=,Nw&Z.7H6Uow/0dC1?`8IRjJL%qK0u-8v47%Q2oXJeNtFLdGMNO!Z;6ru8j8+(XCejSp7bT+A1YKoe>7Hs'p+6s$.b'<X%G!uue&7B0$NqN%Ffu*,$)%;.AqgnO^X7.NjS#t9@81cAvdiiNp9%pP`jAN,_t0&;OoX-Bq71Y2w-Mhf!!sHo(?ar()-bZk$kZl)1YAO/CnQ,^V9FKMg0TW!Mc,'DaArJAZvb[Zm;:5C-.64!6c-Rw'?1dU)JJft;^>%1u%b]s[WTg69qb[*!=&AKbd*uw+)%s8*fjEkLrsKR5A*vBnVm11+I`i.Ej6[b?DIvQW5Of9X,r6E.)P+Tb1&h#+L2Fu^I05UD,on9D_b-[1ItPRD4eiYWnEEH=%GDrV,mXLOGP/g>CFMerH;Cu0vN%>WBGW-JQW;UjcFMefD<onrc=Yu!7gUpbZ'lSfEtw$+VfKCf#!/FlqQ0KoGOUR0tFM(tME0mp/N+,/iu.dVu:i=estD7O[M;HH#bcIbb11&1c?^7[&aB(sm%);3$CbW&?>dQ&/`6T?uE.V_P^vTqCm4=^W7QBp(l$G/[)ol?iV<NCu5+>dGWtF`&bS&+v*Go/;Whdb0e=r5ENY0:*]k,)pC9MJKDKp>f`!XPpG58a)5E2I*9FwwJ,`_6_7a7,((1o<k*AT[O=TmC<GH)n1nuo;_KpSL]l%TSVXK`T5'hdPJ^vc#nCW]>Sg&35dj(1<h8Z&[;fHcOW7tB'ho4C=*88UpH.oTTvt,R`k2/!K&8=SX`LD/)qAZ]2LId*=wZ8`i^h-AKc%L%it`-4p=A[@'kEOR+`G3CFH,G,OcCcE;4m?><bgJBT'E;S;9&wjlD?Ic=9_+hs:/;Gt):?48I"
         else "FMc;.@;7$Pqb8C,UE(8X4UFuP!_rnCTk&idUVNMB1O5?8WW&jD.q#RU;m:aq-SWM+bw;f8K$]@hn]/ZnL-%F.7;ED`Vhw1B;n37%bkhp5gee?KdO=&&sPvqM;Av#'VgnqN=rLh7^-Q^Jl$R(6A`Fa(;Tb[?+WEeT?1(eoDRLk>kk;47.$jmWl(EE>IdNC5(%vWd.HX>Lr$CJZ)a`B11$pZlguO]YS!T<.`lwUoAF;lk)rQX[8l_(.Akg$eF`Et#r_7dh!C,&8B;gY<'tq[Y;Yr'907R2I*fn/^Ac1T[toAgEFf-PNCv.9!MBL*$C^3*ZNd+kWe>@S,Mi/#65BlAk2Zo8=h6pCgG>@6-mZWH3fCd`oRGsSbc[gc!kqI!WSj((!M*tXhXf*VCmba-bF2O?RAeCJ5QLcv&AI>AMF>3iW3%`.,dStnm@5h@TQU]k`gLwqS%BXmE'NI-v__4f;oa?opN0/8Z^E(+>;EB'L^gP]*G>I52WHK:_FU`i*4V8Hu2=W20bnkwOcJpLBgT@I*C90)XsYZOdtIY>po,,`^K)7j3]1#G/@o:)_Q(TI00%g^<?qBi=$@*Iei%HD&*DX&qP!S*!*Bg#k)juW0Yc:B^&6(MgV8E_a^i-VFR=i=h#t9r+1q4pK^$i7$jv>A4i-9%+dJ=P&KBu1=tTsf+)QMRCTrZEX.LG9/RK@B$#Nm^,O(X0WGB.3N(ROVL^r*1[ANBW6u(PO@i)cYCO0D<?ANP:/pDttaoQieKjQ#2oDj43]UK4Y9N3^<w]e<cj6]g/SQ9T&hFR8mcf8Tt,bcM3N'JR73m_=.XOX#ia;af6T'FdeY3]''Ibe,h.e76/q2Rej3gh0!feM35w%?8Cb-'kih%IAIIgN4^Q>,#w7l$P&I09/rm7Q.D]kTfUN>PEhBO@N]!b(`(9o3K;NN6WP0!/vYvA%qDi/HZofFFD1u&Xb_U<f>>%D+Mwc3CD0<X!^/sX%bTt[vgleP9EEW1tvbK8O6bcfBrH0[*uWGJ#;YCNQ8H(1u9XYH]:l^6d/qEYX)Cr161uv-1&NE@j*6O5><O7+3HIgDF#ak)Lc*GdUU<$0-rUt3Tfqc_C_^:boqRIL-^,rL#1sfbR9vPEgRlNGwKQ[BhQi97ievFG.t&A`$@XcTF_)*oZ+lQ[ZfqCl/?f33J-Si6N[ZkD^!UC_Tn'EMEgDk'jlG&hH7Fg;5ne2rQ)l*1?<LD3vK?gFwmqH'SELXm9d*GZfs7`%wi1W)R)<O+ORtXI2QVorM=U81(QnU4`1v8R45<W"))
       else (if block < 46 then
        "JJZc/j3caQ(icl&NCt7Rg9[/C^NC)Esq<=njfn=aHV#!E;*Q=elKXKF$H+1a'bP(v'?VM9L+t]<S.%ff+U>LbRT)>9Z#W)6LNK/o=YC70?NQki4gcLJTQQ-&l0WP4IJpd>)Vh>I0S`_S^Fe6R+4O$E8@&K3TC7augL$,o;d5JNV6ON/%r:fZQ0KST75ZC>gu1G$f9*anLIZ#uf1;AK6t&)c>%2X0AC7p)4ruZ(pEQ-NQ[]@B/o@%$HJr#(A;Ru7+V'3c+L4*:U?!C;[OMGcYr#,Ep;=Zu3g]uDNh75(4Ku29T[3siV`wkdA3EH?+aMv$;gNCpMgeW].[6f*&3#DN[1#X>2f^d6^8=j!]IHTP&h$JWdW#tg5J$t&UWb91'.uvrnB;S'7G-YbKur9wo#`cu1]s*^)i.Moc2+:qc+B$I?`+Th%hguW4Ku<mfC6T*5u=1mFTu4TbL.6ua2Ya`YPlM)J/4`@T:=4!f4a'Asf10iasoM@Hm!_QbW6F28/Lo*QLn;PB<#DQX!mOfKJk*A[3%vQdY/_s!CeiX#@>^5T^>!qW'o'-WCLP?VP,+).`;FrBX$t<0f.<&J`TAclX<LEJ!MgiokI;+d`/o6NEuTAnYk9`:X!75[hCBg?<?UBHdq>s3d!TAj;l+wB*0R8FgP'i6[RV#+,s>ofJXElP@,()d6q3nBI52H&9dt'd']M;Uqas_gGR1:F0P?F]FuYCc>SabX_2>OEq_%il5KJ:Lk_??&>&tJ;8hn5j??4J_S+ll8cDJbEf8YZA!UunJ.`1_Mtl<C2FfZ8`Q$8o3iBs%<SQA$LMjkq'SGi$]A#E0)T$kbl612G&W8[U:8C')(R]l0j99u`'oMj)HmeYBb,V5Vl.Mk#[w,jp.*6YPTgM0Yl_gjIP.>IG@NP@)c4XXd9)7Ks`><1fbUd9ogvFo_s_YB6I((7'd(S(Q&tCAu,'A:5=Q,UhJ>$w.=%$H%1g+[h-N!JlN#4seMhvC>7&vG;:TiQ$&g07v7`a/'9YXsT4LOq!4<^+bofnMRPZFpVc6RbNNsv(m'KPaH;<>;9VT[ct80]$?fvDhK6>^J8aDKJNcbuJoO0GHhEFjG:Gma,H]u%(O@[HuhVISHf)2CGXGFS,E^kUabY1B7K3h8CcfEjlOT%uL]]lp>?.M_#Io@r'tsW'Pl16h>o^9k9]r/qM<MdTD!)9sg(3%e>sR=J>(:tU_ZqZbE>?T,2dHa7BLHcUO40#TwMs$>fXQ&9V>BH0D5;b+rRb(?I`cS2CGHo_>F:?supHs(3*"
        else (if block < 47 then
         ".s6-/'oD.fQ7>HiA;YpQ-SC+3,8rFpdcC>mkCSAR!%FaS)=N_tSa.RS!H%tj!0sp:SR9;R);N%Xc:Fk>U6m$.c;5cc6D;&k-c!mGUK5m.Mm&fGQ#'./76Ahj8dkQLr.[sw)juPk%pSTEB>0JTh#efHmASawR^AtIZaVrcE2W0#P)tav2<fq7hwid?jp2o/N>HH3rQ0-GBBE#n_Km)HM9`*_I1t_bBOUHfoEr2;Kg5?u^;!6!4QX5nTgX_g/^`Lps_b9fa^O=*VXI>_$WccM'<jK1K_3VN.t='q_?,`u%pS`>BA8O&Ho$<GQ19sXhchBrE'FWu;mE?<2hAa=,s.$jkchheW2XuRc=^)Y(HI$[>3-nVe4t@t!D;)(-)faT;i8=q1]s65g5iYL-#S>q.>F6v-W'Upk'S)tlM=v3`.SQ`+v$<h**)+o2DgJJio*oj/.d&r#:M!dHR<0ah:8QuLiWCNUK4[iN4EiELN[S`$:jkdBEX#GHNWTW71fNRMI2F6:9ur_T'[[S$5_e&RR[sh@bKi)cA<rk.sM;lsdP-7^9];KlM5,sBFnDoX?0ZcA6@]1q0/gg7?Y2>o^]WQqM1+*54Y'4.4)?sMCu-*d`5AvS8SA-j.mpDMLqOl#DbNf!/vZ-`oSB4/Mas8UkG@fBHaR=k/[Iv=v5p='!%<bLr3S3UGsvIKBUH6.<[_1,.-j'7Iff:+U>WO:WE`4OI-heP#i<w;?E/Oss_6V1WFPZ)H`b:U$mq_'*<o<4`$)kLc^.2cD=;:Gr`:F#Vt%)2L'n@2ua:8!iwKRp+j(c,ic>P@Wdee<V$<E7^R!@l?aqUP6-MBVS-XK`dVt.+gewH[C+j$V`)Qg`k_-h27DC8Lg)vpB^SV9!f`OcHeSiCE2OrRHY[jg5>VqwAc6qK>&,&%]=[X$_Kk?b:=]j]M=5T'`/dD+ou!E7HS'Dl-M_Xp:ZphEjbR]RWP-@<s&%3rJvKl5I2F&C>/A'qiRck,gI'ABA&oKdi:J2<l<Dbj:n#w%MbkV4Cb+55*FEFDoM87mJvf/8phJ$Z-*A=/n/aAAd%cBbA2gdHs#Y=r29JN`lwv4lPV%%$iqCu2]v_]/MfFNF-*DiU5RKsf$cc?'e_Ko58!5BbV/1MJaj<+@8%`jPl6_9k,8U^g7B^<%GwH0O@Xp6#hGdItlAq%*3SgQ4P[B^JtvQXW'0dWD_Kjl.^WM[L;S3+#kssg5*G(cM&(4l3OphMr>g#[DbmVITdV'!FS+OJlR%dAEQc&`sK'X?9!Uo*](^R[e/OSL."
         else "VLV@pW/gtl(OA$h!M/=j[TrSYrNqjmY@BK8Ro(2;A4AlkR.b5.Psn:(^cj6ejo>,!LrDYmZ:G^d!)^SB%T20(@S/-u(sj4L#]k9YHSFq&Awc!FScvSj<0#2pmJdogHc<I2t*WHmFvfUpsuPtfF=_IV>FpP:Kt?!)PZqChUUiYQ8CjltaUOkF>Q5'FPbDf;'7'kM>W4G2cC+dJ_DJUes$D/,b*3.`)kpK!=rP]M)lD`3IAqJ_?4(3pHrm).7-tK*[KJpg@s0IBPew=SrvFJ=T[4@#*Ak<_ooLtv=#f-A'PO6F2e_%D`XJp=cr_k/aJ_V,W0_4PI>%1Im;ph.5#YK4>(V_vpjWbRK!N3Jako8>[4IHjd6pc-qwQH&A5s<B=&R9$G#O-L'&OU:_Yn]w<6LU/7F?D!*CvcGe4Q?,[!g.6m/BNfj4GlB_EGOJNNQfb54a?LEn-Za-1f8Qq!;+odDBThYng<VLjdsrkOrt0TC%;VZ5K2H5R^bpdKHfDclbS/OOD,7-@f#*t_oD]!hCKLY3wJ26Q>A0R;DuVGjK.?]g1-LC@9fVRVMl9h7Rg1*ogVE?9)aRYknlFWUhMQP8VC%LeFO4m^?t?VRKROV$%Z`d1pV,o]LQejL/PE3,0k&Jp3jgr:-g6h?oTlnS&1hht&$)92I-U6r>r,O2(r#cRl&;7SJAW3<C0?68]3+3W_?/_O9F1CRq2G7;)W.KhU,XgLI)(lo:]j:bib1Uiuo-ja_m>H_&SFHACCmla>D)*f'3WavVjPgHAh5eRj(?P*R:,kl8_pBdbRHskVQS'6k:FkM`8]QsY>*4:%@V:Vb[PNbVSjPq;YFu%t]RP?A2ht/gJf?7<T$K;oRO?0#3C[J0rhl<a7-n!R%?Pr3.@-V.Yroo>GM]LLK7[K>f#+C-W*dZHj'3RERw8g.N`@Z%DSZukbV$RI&r$lu]JX=eC<%EiSDcVR5JLgl-[,N[wo>s2o.2DX/b`=s[D&Q'6qt0k]9G_dCEfLVbOQeQwN6lKt>(OA+;85TGU1ei8aZ5TnP(U.LL6MZ%[F:YqX4L+()Us!QJXr(T:LT[&b.w4r`mF8RgYs[mHWrt4$n0D+4ou./C1#Q!s-VK!,+cLvad]m>l0#U=)&=WoQcXV`AO]`AO(Unwf_W6@OQXRdtTLbo!9?rUuNY0B4!uv,vBl4n%#Wo&#.m`mRl[qX:cnm5Bp?aBZe6V/^eIEBQO:%J:ob`ZkgsqK=rgJ_0-*)%ZaNFe^='k<*&+=a$(ni=U1Qdew;>:.K@#RjG24D)2"))))))
   else (if block < 72 then
    (if block < 60 then
     (if block < 54 then
      (if block < 51 then
       (if block < 49 then
        "HW(oY.^=M=?!-,/-fuc>=$2Rn.w`0*2:b3]7BF=l+=N#*cC29^jQ8)v7ONoSC#3kOYYQC*@*j]5MaTst1KuGQM@!UHBfE;DI<WAR4g_jvf^t-LKgeUXdRV9`p?,[bQD/(D/<M7@Fa^q8]0mt[_C$NrDa4d`QLQU]9dcmwUK4djY%CNCh[b?ei'F@#^.Nn6Hro).tf]p>C*Uj@#hPhtJ[d(%Q*_qJ.l<DjhguC<ZJR)w;<X8/pn&jj81:pTkiIFj2&v,b>Ad_Q8524`tIUm:beBJKKYS#IY^ZU)pY;Zg39+=u0e2`2SO+%CdCN$YK4[k*?w=MpUc8L.@;tl$MIu+&,Wa*7=^:(Z']Sp%%D_Nh#b^9,GI>teiRL7@Ar-Wi/;L(Tf^ntg_Uts2kDct$D_/puE31#Pgm..^Q-?YRKQnjJLEP8SNX`0G!mfV$Ln0Oh6$i'[-eE'vVXpo#V7(nVh.S*J?6t4w(-3o4dvE%g^J`;#;9t)TP^u6f2HsSTG40@o.-`^%b&'<N@p#c5J-smoEE:>C=8Op'<HL<3MmR-3i[v?rr!@pD6dw'70n=;MA8tRjneGD`fN1DAQ66Qr90/TT0#UF00Wi!$aPY:pkgQ[oh?'7jcclWW2`9Bie&/$Qa/MO7`m&;p8^F]pPQ6:-'3R4ppfjRIM>f+FO9>g`/avKuP`2[7./LM,KTaTQ`[Q[w2#=B$1NGtQc]*DT^uHb]/_PM`,uS<G,Pce.#R1XiY:R1D,<-,;Gm!wQKR9t;'t>h60AWi<hGdIT_+$[(bI=vRRX!'M#in66ZaR.PMt2BS]hktufKoZ-Q7mY!tn-C%ll`mEK;I6LcdM?1-B0hQ>'W%sGZ:,+Kqc>Z(F2].E2OXfT#A4[^fQL[s$^DgKREl7._'&G[Lc09;I;0(I_6;Th3/@8_viM2NJdUm;n9kXlOO26a,bFw-4kI46frU_>/pjqPWn/c3nNa/EItVWiC(:T3q1Wib3@PRMtTCte2QA440Gp<f2lpLr.M5%bq.,K_vFqMZOT5)P9E%OW=qR75*,[)qK_pbBIXHWMihBD1DV-&D(QT5/BB!vA;qs34+;nRJa5EL*o$wh^lTbR6kY3GdY%tR960$A(M+L8j(Ol<Ls*8>koKO+f^1KufOLAXGTM+VJTE00a%W;M3pH6(&..:DT`Ke*plgRwI8GS*?KGPG&[7@KES(4--[L8uC.uqoC/$IDeV`li2eGGFowrgGlu.8H%UWVad:TLX2'GJT=!G,[!Bi+7=&9,pG=^KFh>fuk5,V,F^NaEb"
        else (if block < 50 then
         "+<#q?Q]!//gUJS$L;&:!4T:dGl>A?@6[b/dt<cPw2Y[r.4.a/`&Ue'=rLF!ro4%70M!CSeMdgPl4^2JRf>=vH.I6,f4=;_sn@98Odk!MI?))[T@owd=lQ&FX@K0/FL%XC<AuPSf7Ms#%SsFoFWsm,t$H&>B/Al@Oiw#=?#>^]Y6qM,n^2-,D(ZUP#k/Xiq.q[1,GmuM#m*LwhKgZpVUU(.1Tc@>NW[7+)5$4ewH[:'@4B8aE,6c6wV%frw&n_0nYMV<6/BNa7kX$,!q0Ku0l^Ncq8r;DG]o!QF.aY;0'?gYc#ECGFosD_M4J:'^IeKH#et;3dH:KeR96U?J`$XUwu+7##+2@7WPG%1XQGB1=R8eG5p/iOj_gI,miW*7GomO`GT1/ba=N2n/3Tcl!+O`Iho,d0]Qm+^C#;JLgf1cOB!7-;CqCMsS'T`cF/GK&5q0jSg><`l]-UCf3Fc8EFTk7CQqa?A=D4$wp,;=5f$b)f$Tm*RH<BK(`Y3eogdls$6r3%KoriIw:>npal1Il9Kg+kM$U]-QEI-1kDfs?7e5T?-(J&?cfIm(2o9Qd:D`IB(ZcF^'T==Z[4;>MIt0H.6^WA_o+50(+CjU1uKYBqCJ,W9(rY;oc.Le^ARTdKkg&V'o0#6//B]ENrBpufN3=.irL`N+!>IUV;@6]g=6(1XGOFRS9(H-<K7jYn'EdF,28m(&;J1<p35IRe2*`2WDv`5SAhs>68<gI<0-'WP*Y3rDbo%VMCt&!d)0s*pKbUA<goTcDrs9ogU3cI4RIJ>[tGPPYBeU/kv8Psdu6NM&I5VR]lt[6a6TdZB*t*s)*=^F+<v!G?00_k?$Keb:qHqpmD6M*lt4TLETL%V3fk.@ci;%M;&2?bgF=i^PUt65h_<Bfa8mlR[iU68!^QB2S)EH[5maJSw@fMgtvW&TAPWc?=HjO:6l0s/Ks-Eh[2@qpb:wVBohPcp7.NP%(&_Ffk-*evEjN+cH?Q:S7Z=gsMX@JDY8'04-O^@ROl&ln%XLlg)L-&hQJ[5K1LaaOFVZtm3K7kE9w<-$H4D3KJspj'-6L&/?Fwji-!A`!O^dCFKF(>qg#?7^Xm^92XvfWa9;q',$!mBuddFFESCG@5X<Dhc9kw=#&IG6[LipqTB7&q(LtXcr(Cc;g2tpQTQ91L1-cePtOQ.I)6eXKC,hjJ'nG8j3omGi+2Z0OejCwSgNC!Ekjoi+WY7%6[:t])w9qAhuq=5Ql52>jYdME1hg?Npuar&#t]hb1IcnlP2bcH#!Fv!'b#`CTlMqi"
         else "`$3;gbC'@]0cn7%Ysk.jq0MU`HCb5na3bl.;#-UiPZkCocs5ZA#wlr3q0JbdRDi'(!GP9fm'>wsL.)KXdXHe$+<bf03>DgKV)mv*#wnv'e5)&VAncI>3N>&j-_[bN9>52?^4?`f3n[-e(K!uRfU]4!Bj49[=&gEBu6c[d]O,*ImU$8XGp(cJ*BG>7f&Y``BL9.%KXLR>_[rtpR*olr6h!<Ua%YM=;i,W%*A<_^T/F1I;w;]/Tlbh113IjeQr!G+r9HE^)M4R)+f490U!<f;S?B1')g'a4KLOF!1sG!.H).L-nlnof8+u0%(*D6JQ9.uV2Km)l>./bVYRbJn-YJ.Y[;vg'(LoQLrl'[C+32oh1c9EL,[*3N>5WBG6]g?LQ>*S/?q2=@b<)<6rXu[+4KR1/gNLHs>/Hwcps^,:4C;Bga!(m[K+*nv(oY&C`s@BbMnSP5]u]:MZ$.P&@tUswn<1vFfoR<)>u=t6--2Mf;LetQmn'l,C-FIr$[_:#&]$*#StYE``&<KAP[ai*c/qZU4C;Bga!+_VK&%k9SSZ)q@<ZsTeR]Z=;TF*bq#YMk78`sh(5=!1-6SG2[b3h=^7]`OB#>lX;ujPU`W)nllW`Y/[;e'QaqRSs=!k]TMohNsN+aW'(bt(JPKWu(X8SOH7FK!6mu_u=BceD>X-:]:h%&Uukh=ZnnYjmYod&^HR=;3w+'areA@.k:<:4`7NDn3d]msAH,'Yd?VUk`%SSS*ul?Ia5$aZTk,V0`A$tI&H<cs=K5jWMH:HK[HP`[+X&Gwvs%CUKT7iUM>kWu$*+&=VueES7'8>3ba4TuuAg<KUX4+mD(leQSvDs!g$_%VY,8Yt6CQaqu=(fGGq@#fH*NA-7vU)-<*kV>L/+3L/^f*r>-1&P&XIuQw.KG/&,PK>>sjZ?JY4VqU3Vu])(:^SSg3[*PQO:.iv7BN:<t^;2=7Fapn8pIBG8*m8^6[fY0?OB*G]')^68W>g%53of]j:=X!5Ka;o)!:<WP#j1[r:'pn&m1U<m,hF#;[t&KTbQh]6XeO=suT;a+KTjQiI^b3I4hR+W=*]OHk&m&GbE!)fKvtfXD[)-=QDlEfLW@#9s2rPiC'HiX'_`v/9]p1'24Ls%Lnh6_fObkVB0TW4nP:QEqw,k[6#s*<X%;,3p`l+P?LEh-ISD6acqUW0&v(_2ouZkB]U2r2X[:MOr`XSt)9o*)_J>rPe`0Be$/gB4J$C+HJ+g!9,Bt<pQ#>^u5>;9)h^0!0OWSZ(YXWrS2CwsB9vrk!8GHMgJT[u"))
       else (if block < 52 then
        ";Q2H73nE8_.dWsgL]w=NV[]oIQ-pOFZNC);H^nZk?n,!:^beIp&LB7MT,dsU(MMC9Spf>`<]A5*H4)H?o^)C*/@m!Rd&Di],s]h:so4)ZlZW0peGoo]2pOTN6OPdU_9g@%Lj^4ljH^okn0or:IkY&GPL^JU,>nbI=)Q7Nq0wSn/j.hNW(b23%NXaA*I,p+oDlJD,M:Gb<_W0%I3[)MsGFLfFtRjLg2qUJCuci1hh'U>2f(m^pP+<=+KUnPst?TRlg[)ZTWQfi@<pASTGbPv:$tL-f`*r-=hWcrq$=ABW>3cA;JnD]ntrftjamUM8!;;iJnu[OVkU1=6`+i$br7Gr67q=E5PW?Oe,B?oEfk&N9w+V4-J/D#CmOX'6T)Fg6)eM'<be4V1dnpwsi&(KF_uGS[J'r8>kMUB9:Si6J/FrtW9C4rYXl%cWCWtl0n9Qc=:>XCLjV>$`I?@AnS/Z>ckjAD@wIH2OAw%UZa(8:@>l.f+$:-gU4a'_Ee?QR1<[-+s_Y3=5I%gBV`vN?ogR@-7%HPVA90Ggdv'ha=cG'&)hV[Uo';+XmWV5[3i&5[U<3q_2Hc4BZUJ_KX==,G]*SYpSgNF6F3m(%<)*w[A]Z/)=,!26[eKkts;$gT1il<4X;2O%H6:;DTlc.8<MA9p>9_&$lB7SaO$I>ZU)d4o?5,JS,Wk=R?1+A;1tCLnZM]S;-)kU&<v45M*>JI)K?Te/V^A#1Pv`VJYjIcAeR]p6u(!nN!K)>cjXHFD@-Su+WS%#'Tlbi0opZ@-@-fQ=7E6=7#@fl<r`m/(kuVWdHb>W&';OGeE;+a;/gO78LIH[!XesH**fn^@/mO^I+2YZ';W=jM@sbr.Mt*#,%7+BWEtrs@/ZF+4JJpZ<Z;?3EF6Xu$4%Dt09fOf<hNIUV6CvR<X#aMO=5HBCfT&&seC;s?p!.U^D(csf'8L;w(3FZ(7*S!A%Bhp+Wo8A53!&PsO%2N2aVHK3TQ_ce8nZT5Y7dW):sdNv$WbYR9[.Bm[c36uq+2e@[g7gD-JtD=:ht]Uu+(%FY0X%H]tu-.H=.*43#G7@NKYHtF*&;LUb6C0Xh.:;:5CcO:E>EW]%2C9+w'B#_i3#XLbIb6;Ppo_-W)t4Y[KXs?!1TvWgRMeJuCQ7agQsCC7H+6;4hlwaDA$UFk_X3R#>QV/`c!(&fiIaOCdJC*Mps.?'V$&pF7(S<pN,bu,pe+Wa9ShQ<S3ntI#V@ffOIChf]PY_F0]Nhsqg^Z5nw-@[058UZ'_;is7TsEIbfAZAToHPB0&9"
        else (if block < 53 then
         "QXeRG63Ts02[#m8l`+K@4FP`k#_w5`E*nk]N/bVSZZ0'i-fwhD)!X2U/C&&vAc<[^dvtB:%?MWFUQU55suL7p9]U,0FD`!gc_usL3&e+1Bu]_WZG?LonNM)P*n+r?56a9P--J,A%X1IbNJ^.jM8<*7OA5KW'%6(qp`!or=`C8V3r$;KsVIR)O)UNIdJPSo8QsoFWakhpTYTKSnM$Cl:2(u]&8`UPW3:D9NZTp)GBDc><;M?c$-C#CLgD:B0Q!80#_%(d#']QkQA!Ys&Cs)k>R'[:])6(ob>&$(rBGC[PQcU62+NG9=1;-pb)M]l8%/[jVr3f(cBEh&i;;W$r9on#Wk!Mn>5q3+2,lW;=6j](,w(]e1YXC&XEn4?7thRL>gX<U4U-kHfCi.T&v8RIFMeM@gcH#oT*jUFYfpulMqZUflO#QJ8:G,v5<qB8'P=qBAMPj`Fd_,tZ4l4k.Fb[Kh%stIPQ87oVv+oQ_*9BTf@jHwSZseXXl,Yr)!t2(`p*3AYpCks`GQ5AG>RE90#BO6NWl_J!l84l:nEjChGdIT,#nrIZMg3?^Rsw?/q!$%@/B7cJR]thV-,lbhjt)9f+CoU;p600V21+aBE)3<l`Rm`TA)X(<NCh1ObUbP.tq.3RB1Rcnd:Yas&!?,%I-:8/eR'b@/ou(4.EP5M4<:tML^PnAYvCcL3el_&#;oBgI3s'ELiBt47mKd1(:-WBSc;!L3g_=DX_AXDlX;c>Lu#!0fh=N:AdIZH5S^,BUQiHfsZ?<H'*X/fUSPB?m*(S+-*6TXXV5Hou/n=#WV/48*QOoN6TK/rYd#Sh0Un.@ZZM^_WaF]ppePeY8TJ,>rrL;>9'Zqn=nf[@nwX0ZVbp8d?k9!/TP.fg;0_YZ+L?mmrj<9@vfpg='0EnUW/LX7&;ZCj:=X!,k^U4$Bca-I#hMlHD<?C&oc8c==TG,qb*/P7&w?t:kj++lY4F4%10S2=!G->J6Q7o<$GCt&'a!)tbg=-Q`R/^siU0Ws!;,o#`mO:ql#a/Fn#e-H!X/e(pj>q):<kq`BiHBbeKoH/1w9^Oru-.6aR@=%:YF00RW`a^(VupouYB,dD6MNaB27*&Cs(k,GFJ1Y2<52=],2l]:Nosjc5eTK(^IT6.$sq@05]*;hV`![8t]ln*OX._WPcF7p;,sLtY%*=t+Mr(wnlIiZYDO!Ye05PWTcX4aiap7Ft1w`0C&hB2_DEA]7A2s;H3t#5Yn&bWvCUTM5TS@g#4<6V$So9mtFf*l<-T_>mQ_O)+Cd0()/Ij>f*-"
         else "Y^s9/1t_B8[au+Dq%3pe,.]e3s0H=Y=G(IW^+=:^tCK#whGh'^5M+*_A:F&i=le0m[4lWKZOR+.YqK:26f(SRY8@5$<P/=cNeJNh<[&9ot<eG]$VuAjVom'[)d7r`Xq)s!4sk<q.FEYr+fe>$=#wmwD327Cs;F,?#@HAZclq0t!j.8hJUh$:K5$p&#]I0R#:l4QDIMp-4b<ojtVQ+3jp$*=Z3sDcQ3uNm]f/D-RMC8[el_89J8e@m'-mOE@jcR_Qn2U<mREi,sn+bjoP#v^]swbg=tMPGQVg7ahE@uS?QE&'GmtBWp1^?!nX)_C/C^'dHH-:@LHrwkXXaP6TV;G*,^Rwp%XYu;7!$'Ka-jQ-VADNn-)m16=v-B8J^qpP#<68TsQM=Dj2RN?G24-.YppHNP;[-jjZSTNIQX7$$Khth],aZZS0e*IL3ud]7$>D/Hvv^:lSDa_^8e`$K6Wtj:pRSFe,SA>*Rkm(V*ConEmMjktu82@[[>3.d(6)'AWR:O`U,@c(d'5mQ7s_eg0oowP?p__Ik7c@Ap,i,$nasUVnSmm87ub9ju-_U*H$C[I<EAS*tLgCURLb#fYZ8t`S<]FH&VdSQ1wFKWR62/D;FWH6mlC,MI97>l.G!_`.>ZU%@fUolf<jS%BU_'=(%Et2a/spZ:'@$IdPtU;WmiW(RhqSdiIbi0DZ--6lph5J<k6)Xq!ooK^d4Zju.3#*Sd3q_EkHEqVi_:$TgDGpIu%@q0IOBRD[`#E!^-(K[V>C+_bKN$eK[uK729I]0T<7Xq)AVYq#VUb@7_1)34n&Z>KjBqI6Yg/<C0UD;FjL/huPX(nCo!,.]FqQT5D()Yh78m,NJann+$+(jpt@F(+H!5rDmHK,$^(jt/QmK>$=ORLw`T$.47.<nV*^,wi`!C3->Tjj4]NR>nFqUVW]LS>)[mFD$*mKoE4!2F@7'h/@X3eX*JIH]q:.]!Ki(l)e)(pdmBIK#72?mO3YbYJ&ijB)A>O5`,onkL&&+o/H?#FtN-%:D3>ru3kc66(lpeFtN-%niII1#5fbZMW-FD`LV?+=stf0nQR)oq`KGJZCYf=,<r/?Xq(Il[_mghP(4'g]:OXur5q+>u-4gX7?G!]g[)w5?8[tN=t`<Ts+Q]lR3mVe=tG,9Q_Bs2!0^LKH-r)R&Gvvghh]+CD_?h_.UD_o=t[[1`;/4&9lXYho_f+dX[KnT9lYUccFvc-2Z;ql,CSi@=O'&DZV<Wwas74nUA8s7j/<ghfUWKrP$rAWe@hvAa;NnWeMh^[b)Udw")))
      else (if block < 57 then
       (if block < 55 then
        "L#-.N.FEY$r,6T0<oAOk1XeStYt!W=f[IDmtK/[AC=n^)TX4[8oL7E1!Ba7f5HV5P5f3)1`5f*IGI%c#D%b?:u6i*r#jr5(A$pq.;[?G+Et`sPKBL$-0+/TdRD)+UtqM+RRE^W)Y7%EIlhJA+^+:169hX.2Yq=Ds5/[WsU%kQk:kj;'o6=TpWjCn.N&W0:K%BYEo/P4vC8t%fX_[(FQ!-q^=QG0/h1[p&@el4G!=o`ihDQi^J(v,lI/qE#G6((Sq.#1#XdU%@&tKKsgLA:2EvZ8.@)U.421V^@MVVaV_:@80Le_+']QwCA&XpJ0`DuW_Y.W%:^1@I^i(p/U/*_1;Xq%.vKe6JTM(]NpUS5m!m6=:2'@XN39P4%:k;gX2Gl#hQR7Z2s3._:CMm*W[i?vUq4jTiNEV4E.gTj.adCY4H.u%!8:P/0H>#Y?/FQ@B9gTm0/-Nf?^ne=.k^0q^LaspXGY,/KE?Wm4I%NUn#!l?m>Dw^=9n4@QdHW7m]c2P1C^)=cQ_6nrurR5aVgTmLOq:VM=q'MmbTWPnL(ST58lMjAOteh5b5oOg@FP_E<IWcTM=tb0PjWi>tnbJSilUZ$3H#_ciq<+U1n2;6krXcNual=2Q;;)'d`;/UQ`5gs'/*58pQ]E`Aj>^wUsAenDLe`4NsPQ%ju0QJk&Aj?v<CHm,DT)SKXq&)QmCZ8D#6mDVH-r$w5r.M^0!k`-0$=NkW&p&9U+,!Jc9_AE`5iYPX%9igFrI'nSN_GpL36F(?R2MJNGZCGt5<[EnnRL8_/J)ZZ1nbrLiXwlhwDG)tjcg3i:(wtXq#RHrRqp+aXSpgYqE=b=@`mN0&S8G@1G/Ntjalw'?T5#>,/,,)$W8t(43eMtRtCt$W2?&ob),GO.ow?Y+q:;ad%W(`R]!R5ENB+r*cr+&VM;pl+Ku7.V)H:?R7.ClYaLm54'46X*2>H$W/#0;Y3AV>ui;w%Lm$Ju4r_s.O)OQ#*engkODk6oflb0^+Z;:hlF<N`US)O=tIhw?_Lmw1,a5F>5:Woe0bLMs!B&<gTkgi^cPrZj>D1tG6Ia>6OW0-@0JV2mFk6g@H;_43Xc==@M.aBh/W[4s$85lNvLNM9/f`btK0KXC=nf#5A,lX&lDM@P.7=jEmU[Yf('ROSOhJmq)manZQso70rmpvZat?XX=uwRK%BbAo/P#=-Segld,a)#Q@$?OE:NHY*wvLZm>U/`l9-YSK%Bbdo/P!R'(C!G^bOX/7hoQT19[`f7Gwcf7e@(?te8vtdQ:W,Ujorc(43e$"
        else (if block < 56 then
         "6`nZ??Ogq_WpO$%gTmLZm>U4b-OeOq?Ot1G)'b`UDpNwgach?[`5f#=tc6HLdR7R?Q]DqsM!P^*#hiJUtBM`,UBFu-s203%#T8wrs<b;sD;FFkeV*CVf&hf7>=B$^Mlf%d=QN&FK,JFcbJbO#phM,'s?uBnsAn1ntqPRD/*(LOYpm(N/&8;2/0Gjv%di$kFtN-q-j7j:I&ULT$MSTWf^8atV[iJq7XMnmD;G2B3._?fkK:djD&S9`f'QMpmoq3O^W%@RqS0/t$KcG,Y,,IiaA:RCD;G7?^q8qHdU^8K;vsA6`1uDp^N]VU=T@YZ<0:2Iu5PG1co&D`/P&(MQ@$@%lsX[:?2JRQqJ1Rv)*GhU@5Cu8;KW!'Ud^K0Wpb-;?R>[]gTlPAn-1-p%5ru_u94F.MO[*:EmVH$:IsB:CkFoi-Nm[c]cN'bAB4aq][u$Fq>`*,dQG8NZJu]etU6+i&D<&0^-:ib1`psXipOjl&X=T'`T[u3HqK)+ZN5RAI'(P[D;FD4hC!*e!=HLjs2qtmpS=?KdYKws*?5ow9bsh_t6@nUr.oBg7S8VRMZ30_c;jShLiXM4Q[kM%K,ifJTHQ#C,)flZ*9*!gk;nU*o%JM5P9o0Nd,ui9ZMP>!(MLdl=t[W&Ta=B';ja7tKt5'Md[3,P`&3w#,pl!=]Vfr-UiWYju9<3#X.=v8h%7/Rjuo&.*$;s!qvfibu,GM[Xq%/)^>oCa+Z<He&W$2]`_1Brtiu1&lq$Zj#@YM=65O=h4L-KVc*2l(lvePse`v2rG7Jb<*CY/?blhFglw2'm3._)]s.Z-Dt7MH;7p1.9irtH+8H>oBe`N!//C<:33MD0s-P_v-[-wB1ka^>KQ=:JS`:!rI.c@L4t/V0#G'a.NGS4s3@@8/TG8J%Jop2:tK*7I@q-ackp^?5r:#aZ5i@9?oid=+Lm`2P$dQM[;MHB;W,80$aG@kVPEvsFP0Gh%Bq'b2p^]wgTLkF!8LD>>UI(#adt7O<*B3@D(q[vJ8!);^_S2QaQrS*dtj^K]H(e1Z%5<2pJ0ifXJ%BLQC+U=)!KSmBBiHovC8Z[MfrwEdUm#=Ml5p'Z#cc&8?E[IMaS&F.I!tZ?q<_(elcR/gA.FEQ&mK0jK1K'[j$W<Lr;4td;jv:g!m0&mXTrlXeY+m@1S7j0@Q&sKRV]o?H8C66^<KO^]Qld$=$,HVMs2w(8'GV)8OH?u$B7l(h<5AJ[R%t..JWiG5K%['A>Bgp5LeekC/k=jHBVN&T,dbnR?R)290?'Nk<9Z)>[vdgR"
         else "^fV:oKPgqI[KGkR$_@oG&f^H9,03@-jePsQ7H+EoVSf#Cm%=N8Y,)+p&:F91pdREAJ]<4S>giL[!s>8rfZ(NwZ-r,G(/;h$Jlb0-,[4LkYaH^?qS=eICCnEq:)4MuBe,6QnKP'gS>WCs)2CG1Lr_E?bwn<aB&nQNSQCIaMPFqdZRec<Ca[Y)rXVpG2IH>50D<reNauQS/0gp:%U<T#WfLCddvmu!26!EX7+53cD;ERi>,Ip4aeh:>/pBv^[X]1&0E9mvpT_4&L&^0P?R.C'T''d*ZVA:'$W5S_pML(aJDZjhp/_bX?.8<ijaUK)e3%tl)1iY<^Y['lcM`#O[t.a:S_[45TpCmSUOUatC3XFJ!vFJhk!+PF[ng/rtW1*hsR>JV7kS2j=t/=YG78a't7JM@ZQGewFPgs!t7LVJ!=o1Hf$mZ%8+R$;-$*-8(v7!]4DXN6?Xb85=DeTSD;ERbdo><3&u@,p$B9!cdn-ff%KW!K+W3O(D;EgXeq[<8AHl3SYbo9:t5G+*Yon%.oe_hQm)AFYbN$1J5U:7i,qM9gYp8+)@lL-c@SwEq$JSg#=c>#VlWSha*$hFa-@<J4,5;6<n4Ff/EjmZ/aV1,D(+0n,J'jk2hwF!'6I5o_j3/s#;5I?R$b^pD=QG1/=D<:a@4M<v*u:&h=QD&(4!-.+j8P+SdqAsUqV9.]*W'f%cTu_[Rg`!p!m$'e_cQ.A8Qr2L,9X''m*lk_Xn:=1snt#akoMQ&rr@JhlGqp#jp:G7;Bqd<m+6S.7XKLsR-C&pXq%/Sf`_<g`a[ia_K/0[?QGqiMNG=GWR62IA8hddC1Af)M(fitkRY!*R7CJS:M9[2UC>4tt7o?7gTlAUBb/H0X)s>[%Wab.96qp!T6XH&0O;G%l:`G/<eVPb4`CDu6h)g@B^Xh<A>iawLt;CBsrF][a6eC[_C6b==QOjmB:Q$&%N1`<q;_p:G6W3Ajp:;`5'u#LG6W4F.74'T)9<M1PmRt9Trg12*RkpbPHPNFZFiC+0'$cY'jQ7/s6HKeXq+l0K*NbUJ:L9Hu!o,hs*POI!eBL:2h'eBu51pGsX>ijtRif,3Cd/``5j!pI4FJRXq%/4Yor/6I*]I4p^q/e;C>jv,,lQ#FipvXU+)5)'?hGj2eEDc2do6d!jX1BoD+:#IL@BM.g51m'i:Y6e*U]uC$$21[b^&v!6gghXq)U8KY3<v5!K'CPK>FK*.`^_!][!,i3fI(@mT[(`5fuJE['%>3]skL`5gGLkoid)u4!m5LC9o<j,nM>W@+?G"))
       else (if block < 58 then
        "3._&%7S4-4;07t.Vj1Z^7&G8_,qmU#.U?KMC%u%VPZA@iXq%/S8F7Nnjt^k#8C7'Tb#h]cs$Q<wP,&RA0N3@Cr/Pw*h?PmkO-XaX.$I_`6YVW=N.dM5/#?g*i^h4OHInGeN%Mg,`CYb_ZAQCR!UJ39t$ZB4E.%Y%:kj6q&bu01#%K7Km-c5?$W1[!peIulK++nM``*J^0(im,SQFFH+LqrtIS8ZZu6rLZSaODKZ<N&+>NsXEkbFFoQpOHNMd%3U-Scb#D_Zj.$:gXC=t.C8qoF2<mL8#8nl9w>JY*a'1Tdn.jBO@O]KB9/EKNJJMj=_<gP/FpW`<S63._:H?B[],jqZ^qjoN2@u'7>1mZmLtK.0m;MP+3CWB@PS^+^A?K)4KPlWH8/tjiJ^En1SdgFfTL7REuUDW?[V1q&B:Xq)IYK(Ei8Y,(TS^(W#RJ=F!L.9:3EtE#hBjv:5#jsGosm.uH6l[8Sj]EwK#eR^0BF.J&FEo.VNJd4cVFQOh7^+uJph0r_`PWZOD^(VwX:<C[J`liV;?Q?]0`5g8(*%0QE7*tjNsHGdK6vvEZYw?08h779ip5=o>kK#I>Ef)^hEstuARG1tWh@;e-D^GhW5n%bbP]HIQgTl2/'CCWF,h*rc$Jojp!uE(^R4bVSR*mRg!0?d6)cBE_1Me>I=QSj$pi]@Xe;?9W3._firHf9Hs:p+JML,FL>Kj$P?7i_MU]fw8tVYHIoM+J8S.ftO)'+:)3._ff=QG0F?QK;4pObvQJ9YPoa]Cr3?O5<<=t0XA%Jud5#^Y$kbAv/-6RC[.&dbp?Y+pXD?#_BT/rVb^p5b9mU!7FS-4HrL7(aOl`+5=fKboHmWc?1!`*8'0Jer*FLBqb`>VV^#K@2e:msRs`t3^[QXB/RX@mbLP*dGHSFAw#4!jfBR,_lt;?Nv1$&B`5D^+`[R-&01JM/5%W.UnK4-C!3b->hLq2^^Rm/J:M03RBG6Fp-+X1_rLqX_UAeA+#'.hK6mGEmU^A'AR59!NJ9t@mc8-K6dhkPd6Wg*;F:0f&fBi?<a&#qjB_p&:FM=ZTJ8=$,2*wD+,tFYqG[Yj%+sSa7/t/O6<aGY+m@?[hG7BYhA=GT@Rn<Xq%DN'U%S-3)0/Sa8lGfGBF*O$tQtR&X)_OLuX@1p7m;D;Q.)hdVqVZ3Os/ULOj8I_pa4^/mR!!6'G'&0UZ]3G^0Vl7BHRLL=j<XH+kI8+P*w^+Yd$Gs$vEM#pV!Ba<Tt$U0P[epG:$vA/UbSI7/.ENJ@-_]`mo5BYjh't5.SP"
        else (if block < 59 then
         "t+gL8t'N5N2u%0^(af>kn`]qf?XL9/Y2aRNt$pJAD>=7KsuL*;`PUd$<24)T;vjm^UZE2,>,2QRJ(%IL!L:-'j:D=OB<5bpIXAj33%Lo).+$mFltE+6DCa387c*g#YY3(vM:uR_']$$%_X')<b0d!U)?oat.bh+1X2(l^9RMhw5*fRXO1A%gG6Z>:VUh`bCbHi23._j]&:FFKr5LU1cd5q]'g%$Id#AHT+BjAA$tQtQ%o^@E?.8i+]:NueYGii+FiZ/h/35wv`]PJO*&R<LA59:ds8%T<.&t:7k?i6$Pj(5d-X$3O&XY:v.1AJard#Diq'l=hV!K@T^]^$$U[B;@-WhJQCppWjgqe3!RscB6RpZ%;L_:f*KO!TT#r:Sk,6k!0oT.cZj;Vd]/3.qfHtaHs`%'o$J+mNIaWEcg02SFe0uqKSgTj.U/%rt<YqEB[e.7H-Ch1-Z=G$Z9=tRen=tRf8=tO.+`E7kL%=X#0G<QA;A+D)KD;ERi)am5-Li^Y:sN/(KMYhHBEMBhga[]2Qp778%%0f=EEOGW*H49*8Jn`lSSNQ6YT%Q!NgR%k.+!'AA'p-'[=QG0dCd(fGi%qrg`e.$<opSw:iSH[;$8O/m]u(ulnOF9LZf.gvOe<Ja]nh;D`OuQOkG's4/j7K>Yt-)(^!&3!S_[7u035!2)>N;ic<PgG&hi3XpNPQ;S_N.B`5g]omBAa<;O&fo>b^nNE4H_@np7q68_Vpn$^;']k'Ds&+,i#^6YkAJ?SWIW,:FZib_w>*fhBLbsGv$g;t5#AHsJA4i'a8WA#_skO!$Aa5$DCl)hmR#Q]'61-]4L/SQ@QVGoQIVdIW(DG+o9@r%f'r8eV+kLo4PlV!@.YEtiv@qG%%ftChCk)-IBMS_[44%q2/c^(W/f#=,F@f3L/df:=]N#)pU_?P1tMr@52G#NrJ<LJc1>alnf]$DBX_*<$W-eO=!D7Fw[TEs.Qi@'ap_([4=IJRZXTf>MYPj:fKlad67;M7w6t=q,!q2n#)65sAMb]_>nMG(.Mc2=$c6A]cGuTrg12#[:OM%qSa$afJquI#b)G1^GIJccZaSJ-D_0B#Q4VHF8%=Z6Zk6c^@/c1^d8`q_`X/m6I(-n_^Hg?#_)$K*Zgclb9/9&Jd6SYq+bQEr4e]:)S=KVBI90qD;/mgkW,FHR/@2e;7@'La@Ci%Aq<o`8%fu6$ZaUL?,[`(ua4%t6VwY%0VkWi:)&/J'>o?5qIwIrVs'NW3&N@KeR`2Vt1(VW6kHH:,JZc6f%G]#u&)PZl5Pg"
         else "%r,*t!mHjiYe0qD!<D6papn*6K_Cu'%W-Nl,8$FqfU=9o[l?T5*HqWOW1j_cMI$Kwr*YcMec(OErBul45ps<cu#,=`XbU2>('.*U@jki-FMnH[3OO.@ofb!Cu%0#kM>EiGEt.5$5L)a82^U-k>*#XeD;F]EP?Wi67E.hr2ET4$eueU%'EG9bf$NMIR%1E0N6qI#S!rSgBYT9Re@bS.c$C9<m6nB!>c2o;,Ne4$$p/$JU]fv^:f0ud*ecZ!1bh0MLU@5#I-3r)!nFo@=t.S@n2L/c:buNG+9rJY7#Sch[Rw-B20(<4b#lMe`mLY0Yp6^2'9Xu7s?q&'A*P-g'IG0u!MZF@W)k8w%rodm3FWF$L_TP]?Tt0]!]&Y!;dwQtPL8PR.,e#51ctS9=[Wjsb'8U0CF78Rt5[BYIiRX5Ww;2gROJ7i-hcN`!EHo@NW+bEfDP52s78BJ/*'ZS_q2,VHJ;[6,$h>u4.U=2Ig>3fRghG$jG9PwH#`(/Bu?;VO`u(rI,_)w-4?[)?kH_eqt@ql%+*p)#!&-3iW'F_fJ0vCjH3,?.DpCw(_I9/]^DfCK'Z3btUP(ss-GX3&7&mUgTlAj%AOSsWbhRjH^SWC3._iLgP3$8g*<=&QKNe9F@TL?ODtiC#(++=>mp?-JhmRaU/DI=J(Eg);Nv0JU+YidtaH5X8)we^D;Egt&<AAScOQI/-W`RH0,@LQ%(XFr^[4a+./c]<g,a.</K[e+;Ld65Bg41`t;XphQRgL)9lIr?'v+fU>[e=15?B=W<^I48D;FM3>N7C@R2$,Rf?fcV4d)n>@$U+=NvkT:e8k^w8`;*insG%O'j`MeL'^^>l/Ae'HIkj@UX.f]G2hHjIk3`h_`MJf*wtB-S&UuNcc^8$&6:g3s+lh&#.f0tL=B)$__4A@OPwNFidelh6&9@:77!ThR]'ZitAT:XcG)k[TOCkeUN4EN.8;$rBi_,m,6HpEmL7n`n5hhP[qf!EpU!+ZW@1MRpu<;_Lplrkhslf_jo.W40mGA!r-W_1>+mW;WL,e?<#($Nnk<&PQddsA2W<L>jpGwl:pNFqV4ucm^+fqg?Q(`]'/oN?(Ih#pd,GUSNKCXP4W'@3IQBL9jKQ.`eS5#&1*+9ss+m!Ni:);(_87DwE.%Y%*-X%clCjH@h0Z59@,GDTi:);()q1q9cTmrpU6bu?hg<mHD;Fc7A],G+d?pM(:)S=2G6tnAqRSR7?!<#V_@Jo3PDf<<1*hnL+awsGJ=c(B58i:cO.IhOeOQ3EdqO&kcqgE%eKe3;"))))
     else (if block < 66 then
      (if block < 63 then
       (if block < 61 then
        "/ki@B7LI&RAji$RAIsFTQj)i&QPH8#3R_ta(&l2d#P$uWp!r<:Fk$gq^S-4sKjD9o$kYb%?kkmnAd&E`_m[2QACPZopC5nah3&)fX(l]r)]jf@J_^%1WDOnKgik/SdFpuSEwAPa[pmH=mep=[WXAadMI2c*U+c29PploSFfZk_12Deb`gZ_L%77ar0(J(%ilne,_r1DWP*7&e,ctIt_`kTa)rJdMh+^NMj%gLsBIZ.`>J3*$5/meL9GK7WSbZte*+qS05SI3M4w2R:]HrCK<eVUdbLvcuXS],n^7SEq.FEY%NbV4/s`+nk3._:D)6ZJr^+2Ji)k>k^n0.aajXbrC<>D&+(CW5>'g[JEe&b2:ZwNSXgQF'*nu!PQhVKNvQaV_Be.aQ7o9l7L)B6v_3Xv%<=QS3+a12;-!]cuv['>N,?:dJJ4Bm&*<^rpT*73UkOQALn3TeT>gqNXo!RMQN*wmV=[Q%c5Q@$?O$gB9X4Sg9%ct4:`%77XA^:r7IH2]Q;'.l,egRr=;_%+2]st`(SG5JY^AgR!e`5g]>Ms44NU?R$S0[Ba4)ZIAa6a-_>F5R>6Ul<^*Xq+Ps=QD*@p/JJ,9[M[FHanTkl/oCvdTO]NGCDE*tq>[6Bj^4m&:FN?,?j-19H-Kh^(W#+[u>e#m)g2pY,&J)mo`^o!jS&R0^^H(rhv:-)K0BOn'BcC2R+[j?O5o@F/O-?Y,%KX4dNeAjZHY9[n#a!l4GAuU^@PFAddtYO0>Sn7DSA[#^`t,AF]'6^'Im-m?R.*n(voGXq(]3?QVSsM#0DggTm/:PJa<P#OFjWY+m@UTR73$tB1[sXq)t/O1o>@sB#EDeupKgj1=54t%qPBXmaXX`18[9Aq`;/,%MG-d>1b=a^oEH[`1F%aXivOD;FHrgVLcvi:(ohW8^!`2E=f'Lnnri`f[k[XS%:=7XD,C7kN6b0vVV4ltj[f,_thj7_R=aY,*k/Y+m>2@pU8GEo$T/7*tj?BQ4-qL-Q=+mA(!D`K$Xu)uuUYO?=>?rSS=ISYj*;rh</>bSw2,%lC=dhnI8hiK!&'c6baateY>8o6q%CrZ6A3ag__!KT1-r[&mE>jwStm]I$RejBM9F?45vV?R7Ej33vZ7H68U0sDXJ;LcaImsnKhC5*J(@LrGUum!O(r1',ArH4=cR?eG.5]wcp.G2@TCkn9^@^Ll&PGJ;_,gTj.Pa:hhe+;Br3LRiQ=c^v3gH@FD7Np9HV:'Xq.[eU7*7DQ&T#i6O,f-V^ROOC!4]GFKwjDdQREmUo,tX;I*"
        else (if block < 62 then
         "_L]/,lfn%0MH**Vbjof3rB*61N_91>q9gUlb,!6!(43e$AG#ON3iVp8*UN<rcEs]&Yuct'f%j+0/ktqVIf<L=EwA[vGkCNSJ[ofHLh+*qp'8dQ_E3!KQdI`Hc+fAdF/HT3;[]UOmB&Lu<J!q[@2Zo#Of+IBNm.o+c]rLhS_[43Xq(QVbQW-:q?:K5&2[`'=QP_^=QG0)F$5<kTi#Tb.U`<j%>h8()??pi#k$7JMH**W=:Gvu::FZ.RF-G@MdSGD<XOA81/7=T>a!rNNktd74&m%g,jr.U+;[_<`I@Unp>&Cb<]#kC#npRu5H6K?-,/V=HptH?!IIOA4#*+rcbS.toB=h``,Vs_M#=<Q@=;w!^D3iv%c!K*_YIP+FNeQ)S27BPGkCrH5MlPA^UgrYJO).upE=e^lTk58=NC6Ic,bshOZdKtbcDJj^[5Ogt&@h=j#,gCe*v[a)b<[n#rS0QXM$c.+SII$:dvKBK&q`m!Yu;:D;ERfQf&irJ/Rl`!nqiqhkR@=%2_+YKcuo*%r2Q$a[h7@4>2bY:kj+*c-;?Qh8m^,Gi*`o@'u`Q:S/dq)ZpZ&B(2i(R]GEXP9FWPUkF=HU@`J.^d=iH?n9p;Xq+0Kt](e@%>jM=)vlRDI=<gP5Y/sG,`YBl!EJif_h#T$*Y#%g&+-Zu0t20`f%j+1jbYAM=7^!sFrS<n'?nMXNL6Y(gDRka1`$MuU!3-X#7*-[Cb)@&oV><f?r`o`<)g)g*%`3,WdGVFM<O4DX8G/tm%'r%S_[8=5b!,AZ&.h`B]2ssr$d!5nnLs2@I00^HE:mBnW#/whAG-9p[vu.U$o':)VJD8@+'Lvi>;-vZF3<fOaGq.(d:bZl;=jDtH2`OGTLFXs72Pc=++kXgUT@*rN9tU0wm+XlJ45D0'*N?@!DV;=tMdLGI(?v)'(mfsOs_YK6wd7=QSYo6XF+&tu_OT^+jn%-^li9Vrh8AWC,XcYprLj:o59=-4vAI#e.-#K=?rN7Dp:aYq'D#h>/(7#8Ji!?R/j$EK4T]>)$&+6s<9;^+jh!76:]WFZTfFDA*aW1,7Nk%lktm=iI+j%S!w5D?rfuGqmaA0^0:5@&B7`5(fjItSc`GP7&D+F2%v8gTjCB'E)??fRcuZi,lDugE]IcZ2+YCi:)8WR4gZw5!@a@6cKBR7_RNRZV%gOu8,'E*YmrW^SaZ]@#Cnq/UaB82*P*'=QO^k&4m4I2*X`rI`I[rrM-8E6bqd)$#+GvD;FXNiuwS9k'6^Pf,^XDG_o#Hdv+L3g>+O;>EaPd"
         else "<B5;s'Zbh#Q@$?k3S06K*&_4fEmVJib&iHfD;FTCY,'W>>O<^@okAO07HNDO&:FH03S0=8*&sUPHLq^-JSTEC_8Y,wDDSAAp^nna8JN@XZe'$5B8Ak#nK<At`mu;`fD#g.MhRZ5en7*G$ac+I4s0(Z#8$voUtjBl`')GbKEAC>)WqH1K#gtW&H%t-=tFl$7@WK.D;F]Pr9]J.B+[IaMDUrf4p$mn)tE#nf3t_5`DG(1E1,[R=Trup*S'R#@^`34B&1^ojao@!bLZh7aqg9bYqGi'5tfd/t!*c,$BVbrWOe.udZA9o'Db*Pm-Y!qG!JDN54](>lW=r0q%85To5>#B;v:M@OF7*(r/)7'?Ow:a/MaC%jpvu-gTjXJ[VbNHY,$s/GGF-t*o!T&Q@$?O)Zg^?;7^r!<u=/$OMLCjrpCG$gTj0XV#v*_F$jFo(OTqE`h0[uftZn149*$ZBu,SEPsga4jmJh/7e+s'%4*jFeIS*%>Y>E+e[E9e7WuA.PP1l)b,We`pqq8AC5f'NY_HC9fq:BLK(2)*B07uhs,YqjD8O]FX_WODnq]AMkIs,Q>YW0=EmUo,u.AEsA,C3YMv.G&liB>h&fWWv/@_m1B,tBp%B1Xc1;:GU:V-Zq9TiF/i:(nBdpS@d1&S)Qe&*ZWKg[uH%i/4CSO2D)h@;T&jo7MiqJLsO'0CvURwUTSr.C%t]Z>>2&<OCB*QBP[je@&2T<lR,dw(Zn_0&1DWO3Opm>n_ZQ&<;pI;2-lOJ-q)3.__SY+g9>%bVvCjr$*YXl7**<eVU2C7KQMo=ci5Qq@g&3pl^C=u'5N=tFkZo+v-6tf@;k,lOS!SPi)j!GCEOWD9RJt>rpq2OngX=qOY43($-$^+1sru.@g;<22A(Jc+=mNrrZGdl=j;)':>1=QSYY7XFZ>3&<wj^+24li%&e.U*'&&`,@nd3._=S+'#BAkC6F26?dftV;#6*>adH5jaWU8g6kX!e0[`nW4(ldD;Fg7D;Dw),>ksA'8fHsgTlAgP/w4F;<%I&5sJAf@]<?sU5OF(K;QcJNuZO2^%eG*E]>-?k@(m`;v0OB%C!BQf:m'nVv(E:MFB5clg^StZgo$95^q2eIJner*+P]BjS>LW65`0<S_[6]8g`Q0G.4dWU!A<@Y_HG3o&:HV^(p@n8<C>3:o,$&*+fSnq@Z0%En1SdlOwQL`#=oNKH/,lIHw+];m&G+,f=c1eV_0#Z92'K$Ws+L^,67patF/?Y_HF(otko7d'!dr6i0TtT&V!j$$P>Hc/K!fbu#?*"))
       else (if block < 64 then
        "qO'$@@^JY,)[O=uF9r0tEF6c&+cUsW84l<H/cLC<g!sCPE1UkL/*=EmEl,;FPi:uR[#ie9ALc@IgTjWXo2,/r<=.5R&uaI^jf)-E#*0TaE.%MF,hp07Jb+1<J[-t&&fX+aVq2;d4sCr)T[EG&>;aKseIR'^>^<;;=QMuH26`+`ID,8+Q2YoPBSEqtiM&ItYKOpk`O@h2[d%,p@`7mm:WtG;_SD][@ds$&QhkSH=QH`-N,NN>Jm8K*i;thXH4B%'`S3h`@f4m2QkE9a=QGr)u.Mnw=<(8lU4#Utu2Wj>K:8P5D;FTBtLXi?rRcX#crG>4=qrkvIS_?l]RZgf;nYWcde#qw?c6_jHA)pt^+]e,LrmIpR0?kj%(eKu`%#Y3*(3kpse9^AWXPpl,$G_^M'0J.dg7mW<gfia`J:BpNXmJ#,GJ=g&:FF;Qv(aE<E.$N4$w.G``wSba2'YaXjtVr=tQs#D;FEDXqle`+#LeIEhAB`/l$;bD;FEGh6Oh58UJ94BS/1pjpYZP@8u<TZGJ0Fr#9]>*.B/5k(>kA>Ht[-/KoC`D;FEDYIu<G/=]s^`k2aH8hr0Zhkfd_[Fus(V=5866+U5]=tFKoYQor(o;!Er'uKgQ2;H%tNb;>no;u.+?njT5E)u%cici-O+AT:+hP:8'Y,'XJaH5sX&];.,=tFL.joK4kJ1*o>J1fU@gpGqs<9HvK'%.^Pqp=hvs4pH`/ql@MM-F?^*qocV5A'R2rrG@'Wi4iuh;V8DJo._cD<9![e$ldg(Wb!?qNUmICdQpb,]W)T%9416]m/hdJvXRV,-X.3>Jq9e$@C'/5`EB(=tXJ;Pvv)7k;oGc$jbb?g[J$FehmZ8JvW[K-VAkTlAY@=tki/Irfir='*TEwoD,ZPY,-g?APk`9SjNZVkA<E/pHbQC-a(5i[g#0;rg^hEGd(a>*t(O8a$/;Vir^&)i9jk6jvV,(Y2;UD7[U$Ts4qkQk'?YbJ'VXB77&OYtpo?FP4IDZA#*`*=TY;_`3Eif(K^B*lVM5dt*d(-7>kfq6=#&AO3`5,)BYNjo&Vh?=*YBO2n.8K`Y6Kvi6?5>1/;ai?^.b>mND_mT$iahAa*M;mQUh$!R-7_l/I'Au-=7Pu8<BAO7Qs7j]ePhDH);dBcr3]=MrIfD;FdcCN0<`qPbAa3v8+P.#j)H*bc7&`m?]V`m=f_[L(gH=2ti>^e>Z)]:OE5O5E4j&q6H-J0p$JjIPS91Ikrh)SHw=!J`K&>;ka]JLWb5`)ewWk2v?l#YRjdW<=*kjnW8'"
        else (if block < 65 then
         ")++D8=suIa^eKC*F6=N]`mmwn'VWm8gTlUXgTiCM2A+,t<Un>X/d0K!'&tX7?QZCWo:.SPemGHd=W.J'?O6c?'V&#]_>)RH=tQt#8om5;5c1FGI4;i3d=sULYwu//P'aZ-q=ji$o)B[Gb2?3S0=t];b3L*Mb89g#8jYwQ12lPAEvGR2R9,.I']S6q-I&2pnbR.Bnc?)]dE`3GaORY,(Uh`*,?jZ8Jpb&JK`SY5-rkceq=ji$o)VN$bA:+5^=V.YbBG!4-j7j-8jng*Dsl#:Awsgi!W#jG3L@_FC7U+nb_6ueZ<LQF!Ywl[1QEH/h:HLG&Q308$;@M#%I'O,&*Cj:CI4rI=N3jvkctL2=QG11mStZ#h7:'f^(W3?(9&w^ZGpe7qFsWX.>JM.ep+`eO!mIXbVlTTkuIWBBg`PP#*puU])mLW,(kw.,t-B?0joI(2/n$[A*2uT=Vfg_BhT%![144/r/XCAD;ERh99+so@V5OR_(lnVAPY1>nd8tWFS8%%>ClrWZhH!FOEpw1*3]Hd?]dYeq33PG>&`j@0Gr-&@1-^!K(.$;tXIIM+MP:1=t2SENAX+r@%[g8/:Sp=ev6(tYT-/!MJ!2)Yos!F_L!,m%*%LMNH8i+7&LnuGD8S)Xq+CPt8$>A(I5,EKqSHJ(Rp'cgTj.L6n(N0RQcb%#ZI:=2*[J`)ce<3A&kw%)d+@+gTi%dRNA/XF&K&e<_<g8#(++%=jr&/G<7TY)aOOq*sP@Bcb-)(+=jk');AC>#.;9T.PIi27DY.jL(%WIm-Ql,e!6R'k83do(ubFk=QQ#!]X5B1Q<9t'Yp5$3%q%o#J3IB7S:i`fn1(uV]kgii^+,2U,$TC;*TtI3UJZ7kWR63)r9bULL04)hYp5,?&B;s`0+KrF=QMg7^,=u/&TZ*wmGig7j^^C/U_woF96`gC?O6u9qI%CWLBG+MS_[Eh^S9$k*B>q8S_[43?jFI`I1a/+*sMe@K`<#D2I;r).v]L]g`CU&&$'.;L,<.t2Ugu+ZcW_f/;&:&4YZ5G@(?>Mm51@VrSt(;^Bk1pT6Rvd#G9+rKLF@]Y1K11jaJ#+#Lsg[Mr%rqOaBIY##6^>B8rX'=_raonf2V9%S'du-KMC:POg;F-fUnV'gAl8KLW.k`O9p#H]]`28UIKY',pF@26UW([BF2T'@_9JWo[6<]rWd9f/up(?O'/^.p1O'9FD+q:'nUtVvfYw=som!8#Hwdf*(E,(4aP/L_l,TM#Fu-.J#AqCt[cIPa7,5Dd5&kDd9_gDc6EXGMY$u"
         else "oAoffpW&1_pS#WE]Z^VjX!bTpduOjZJ1uBWZS0UTK;,S5$NBZv7`KZ8:FYFnD5[%/#6.*E$TH5jSBt]+EmULPWV!u+/OHQl+X$/8JK(,>dE`>9G(tVb.lr/HSbu>cD;ERdR3m?r+gg9b>f1*BHLlb96tEo2<eVTb.qal!=suQI+>FF^1SWHb^=Cs-Lgo!P'w2#.5V!d$SfcF@J,MBr4TDUkMJ14GFJuKh7PS$i0^vl.q4?;%NBv.@dG,j:`+U6NpW,w!A<tc=h%1&]5I=`De'l0C%?`$nDpj'>eAuol_e#),0/r)YSCq;1lot6Pe)188D;G2Z6ksk0Z*E6CcSPd*BWPfk36]G(](8w^+6UO$d8/o7tUfD/.Hq*n&I*XZZZ[*U9FMugiH4ORh7p'>>Fh$(AHoRa-VfVZ*8QX]_ib/EG?17+!v9I-2$]b*Ur$vA>>egP@f#CiPv^'KYq'IKY+e@:cj`QY036@47UX0%bW^@6T#@:)9/l)VS_[45+gq9,#t_w6B[GZPsm;#v(30a1EWCVkAXX.AC6Ao?N?,e*m^Ht,1s72V3._=TR2+2l*tJdwu2ata8MW2,=?/=oLhaAfjnvvG5p1kBO'fiN3rg6'DswQ8b5$<4e2vvZgTlB@[]V$tjf(1K>-GjbniW5#%OdP5M?C(dk(?3#hIqYc`p(U-/_7Xf%.!,,4&-L-2<RVt<Wp**;HnBQ7cNFw7a*ow&KY5TXq+$$^.=qaECYeW)FE6h!w=eHcl'AbtCM-wSEXIi5>aaYjtt,Tf;8Uo'`Ct&nFT3DH'#N`hw/eOO`ALkf'%EuapVYKkPve+=dl^#KP#;7@t/l'h@,l5%.mBsb](*RUl3k;L$d3!N!%3$?.8>NL;L3'Ogufp7BZc^I#T4R/-$=9%:Hf>*Rkskr@7haf('ue+oTm=/C<9CJ0hq7&:FJFE.%[w=QG0>/$'j)GhZr?Y+p@5>EeGc[8=Zf4TCUW?b1')0@iT=m`^;HFS$vP/@9W(MbBHwUlC*`9Dvw1#cqm#UCX^Na]rID<K/jN=QG/u#^4vQPQ:kCA)qfj-j7j-:_pq9t>I3:3f^.!KpjfBVSqA*V#)+2'D>RF@UbT3p'2Y@J%t?ou%Tud<5$Ig+S7(pYX4m7^ocH5DKAm/DN.QsEtjNIl/Dk)TH[J3d-J2pN6qI,/iweOGOYbbdr.T.cueIEcuknCculAKcua;hK`>/?[b'g[o$[k^SA?Qs:Y=%[>m-)W&Z4XlEndwE,o37f4ma#,eprGf#_NZ5mU]iC>bp,QTO]-h")))
      else (if block < 69 then
       (if block < 67 then
        ";HKWs=]f0c=2)T:2IQ?9jS,7S%lkkm&w)D'&@u@T:^#)D&Xkqu.FEWSWtbs^.>03X9et*/Hg[A`Uk!WQMh2C1b+Z^Z2%GSO)cpZ]/;wi?*Mk3*8teqw$.45DJgb)pV3&1cZQLMf0h:`h4uIuwij]?KSSbXC+06c9I7lbv8'u?'Hg[YhV.Y#a^fa`>kt;2JN69]@Ul3kHK`J'@@JbwO1E[]QXaIPl(YNvwZX>>k.+[qM#0>hGD;FYF!Z4OY.FEQ&>kHfBu/Xe8lqrt3,d>22Q63E1tY<J;i3vdO>n]oe&nw'PmcQb';ap0<!YhMc(Iqq3[gF<2O;E]i?.8hTsp=d,a_:gO(=>5<#(++^TLDD&*RkpVTm*3A/C<9CTpG;P=QHYgM;i^HdD`Kv2ZN;RTom?W;H']EXGpf<0Z7`S]:O;1$hi+D-HaT$eBBSZ?mmaJV5Od<n=0ip[f<7Ft>ir#@u>+F[UU.]8+gB3?Gf4G)@w)A(Qi!$NHFP'#0Tp_eWAC`4woLi:aC$5eWpr<%:j!ITwgeVM.&Q,Lg4baH[Mp(koEGd:5vI.E.%Ufb7o/nN!:Gc=t+Ml6QOQw&CsEXW)CU+gt(h9@Bb49#vC=2X/S8U:4P,r:kj'/9X7%F?R#sHo&<lj>]3tFQc;f.8pq?rW6*V<mA4Bi<5n*USpvkMFE:M0,[t6L/h0f=7)^`dS.Ib^<%pc08PtwQZ)4F?DId>AFL-t$gTko]KhTR2SJ`Q1F&ZP06kT>EWdd9bt3k$1!>N*J$]5B#77N!msJN8Zjme`24Sgp7qiS<iaib61o(N0Lebj^4`JU4G?'ojbsadj5Esge>SWGp5^NOY]Xq%XWIXv?htP,X<Wm`Ugch>6d_A(/W;nC2aNSN7AsgYdli&df%En/v`Um[12Gm<%$Ddov2R+XBQP(n7(C%d3U(HfN^iKw#+[j:1UjePw'7*tjObpOAgGhFh&oiw11[3`R?M:J)at^t+-s7pX3IIXL^T0TP-Dk.M`8r<t;8q[?ji2u2]p-B6:&DV'7kg2fmUCw79$3=>n,^w]Rf;s.GnS&-RglKcI?e1uObkGV5ML65Y*c:>OnivTpbGqfPTo.^GNf#9OgDrap[++e&M'Y+7E6rB?tcUi6Tt89'?c^%i?QV`K<0:B>Gbq,5J5_<l0a9@<)DcGF#Cl;Cq7&)ls89fM85kM8Ng@TpYawWH/r)edYV3[5?e;W7cwRe8%KEaVAUi$9f=3%LU^]uY&1J0+_XNXLNIb@t:6$8Y=QI*PV_l#c3Eht]0W@>rUc&RI"
        else (if block < 68 then
         "iN55L+?b?5M,dA)QU&,WTl_7df+QNkk?C9T-$E?)_-BHYX)VUtu%eY-'s[I<7#TE,)S<i,^86F1_N3I(aS4fIFJkFdU[FsjAp9%-@u^``Db4cq$.45.*uQa&)`lrZgTj.LJ7(Hs,^=:*+;dC]oZ7B<V!nw/2bo&)jc5!FKHIp=Lee:!*Rk^)8&jOHGnSS$,n+Y;VsKX5q!?Nd'A=Z`Ln'Z%LIj>R+#2q1JhhDbX'1qQ)mT=TGi[8*^(W#;-^&ZPh1#oUiT'K1YV5aj=QRoE&f<&kX#@d[nD?^.S7ugF`shDJ]cNpEYprXCG$)HT]dBI!Yq&@SfhL:Fjc5uG6&G1eM:BR%Y,(p-%5tw;[O@:rA>k1!'?nMV,(l!*Up6fDq#<,6F3llX`,mSk-[=?7%=k[R5%vG/[aTBu=';faR89O$m[c1uPGe($:6''jD0brJ[+D*@m$>3hOer12%71H>t/kf5gv&m%]_>nSobttf@SC-A)toa`0JnE]j*bM@G2j'k$+,EL][=hH?q0fC7]Kp:Xq*%N%Ju]/pi,O:Nu0787hdTrQU3a',.*.0[B`;d8E'6Lf0];/=tJngj:S:BBF]8;DJC'ggTm(l7WgTOJb`_2BA6Z:fd^LR;[[]06(]ep3c[B[>u@`tY,.h>1ac-FR@c+qWcC8Y>uHZTY,.fi,7ar&Ol9nYVG<P,T,%.#jg9,eEu+73,+:,+3^)gW0d@W$.s7!$E'g,nZ)gbScIS-r)Bni0OIA!O?p(l86mJ:fQ]fV.1s=Kq%vp!ws?j)vO=@R+N![v2=t[-1E!q^9-t^WD[su;mk$933l'>]7sLtg'NqCXZ6XaoIacQw.0f>H>s?igYIO>SO<t,28#J0W<S^-Ap,5):7YW[me.dFQ5-Vk-6WniMd$aQRlLh++3f;&GV5-dlFi,8/na0Q]Wf;RV#=tLL*gp`7^Q1Z>1^`6OBG?S4.&:FLqqLRA'HcOnNVtUOlKaOcb?X.YBqHHv<D:KBj6hTtA@&#1NI=>,F3^)i-0i+1A'7'o8I=CSN7BX5T0iDRY1uT:ho&]sDcw/f=*RUVvac[Aa5+<@(/j'lq=l!jU360qdo_JI6E`?j[m/[j6I=J:+7C5,DOI<TG3._jm$C.:Uae>K6=SHf+d?n:h^918GH7)Pn*.#')27v3F!EuOZj#^;0l(&c8(ba/nF,=ZlgVnj>RJ4!:c>u9;0r`Ww=QQI1Wrpd-a[KhFi=oK6+-LN/<`i(,27%&Ypt8dBA=@@iC_-qp>N7CB41,IN7H,s`00].h,wE2)"
         else "^K!C&50'G9m^AV(,#[Wwc%S+5bqhtR90tQNsBWs&aLSdW2l-->=QODS:K=<`,39@wC`SkbYpwuVI%seRpBAr;+SHgPqL.(gMoJlnl4UVfS.WNp+G-VMd/nPc9%S,o?P/dH+Sd'dXq*e@ZnZUNIg)SN,^LLP*pH%!Bk`a^*M$6)2m)w*=tZHX'bq7e)w6^8m[6Q<jYgR0*RkwTP=`18(h6QS?hT2R6oh_]`3Qq^jb)n)!JcRqir2aZ%p_Y;,$oP^_ONtY=tXOj^pD^t^]#aMH.o#XXv'p#Wf!-hk+bturaZC'm=k8b1vsl`%wfj?#wq:j%wrMP%RG!kbw+bDZ'us0$Lt+.u.G6e;H+2R]_>q@I0;F1HeLnuF69.g/qlA&Tl]+hUn^pdHv25okRu`lY)=/IH>0h#+qkv7h!f+Us0Hffq'BlQm3DtQ+#64K*[r^L2Eq8WE(=.ZbWXDVgeoSZ7'r*U,OIfi939RK1ct28#wC9qKX,hX&!Ba2'W]?ge6?p1i.1M6b(ZRJ.sNCvlT]R[BHl-Bcp_D,QQ8PXM.v7W=Q$OApX$NNGFeeokJ*d0@s2<BowH4*?s8PCKRH39CdO;2D;G//fWuNf>)Cb,)@(lGj@=-W!0g@NR%H0k?t[I*gTlU[Z9Kqou4=L/p!p1mUqW(=,eh&2-eJOP#YT:uOt1&/LJ4cK%:Sh.0M[<wChYs#,7Xpp!_JkST1L*ikL]UN`^jZ$?O7fH*8)WGBoKJa`Tu'g9[M[8OtM[bMHl*LB_'=ki#mWvXXeC2oFN[Q><du+GUHWc/.@ff3._:G5Xc+->##FwS8Bo?'b?Y<=`dKWUiDM(-:KmnqbfM'B+r,8:kj+mETYK&J;.ZRW2*7V^)>tJcGCl#t!<%[u-=h-KC.o%h5(U;jc4V)1Kf%h8hvYjgI9I9S_[44%JjFdc,I_p^(Vpf^RvwiY`SIA:7ndK]B=p.iG32<'pw?!=QI+0u,8[r<>-w[<=vVofejqLrk,;V]X(;v+@^1[g>^>.BL9=m7Gwh@a.<P@lmG6Z=-6/h2(u#500O52<,8U@r(-T=`Par]Rm<Xcj^eW;4rp`]?Oh!`n8tpJoZ=ZdeO/YpYuO@R1N;@@TZfT7:'k9`*Z(!AEwBXu,;[Stt?i*gSV[LOEmUq-8YVK9O^Vb>1[YqhPJ/p1qRC#(5@q%(O2.oA.s7Q/moN`E$(h(>]+##FTOT/$D;FFnn=,2;fO'M7KEB]pfGt3DgTj.V2N.kD_.]b:f7'5qTiSUVpO1H7S_[6fjvNwYj8RN6EmUgn"))
       else (if block < 70 then
        "U0f`>,$vJW&/RES+3(sX`cl10ml<GJnWsk,PT+no&4AQw#Duq?2lR**9$w%Xjv8L18(C-hi2raP.FEVtUlGgMC9aQEh8u]5jc4`*ZQNokh<UNR5^=]dT3:DE5DLh%b[+FDb9n1`.D]Sc?OgpCNW!j:0+`NW+_%f8kv=+R9A*>2OwDX$]QXE)I@.k0Y73*Q.&>eJZNpd*T,0A@n!O4/2Adj:2KT9KSMN6DL);_#:lg:ZWLj3MY+m><G<;^CsPhQ5O_)sLN)Bm8G3tp-D!'*Pl_+>I>JP:mgTj;98wU/OTfQWej!v%Ni3mIpI%n('#>T?)D!kp2db)7,$U:vcpf*saGVS$OW,5l-.FEQ&l/r!$@s0GKFEd?YMgu&j.cfA%:QO8qA,C3laA9U(oa'8i].p?A@sB%)!96V[(sCPm>l9BJcOE@tg[Dt9Y(3Z+=hc;aV(]lX7GjL>K[+kE@vsX=)`<@H'CO91!Llo0fQtItWks^6q3XM]6/tLd,CWNNPHN!kV/rB6i)h%#F5#_8fsvU$9LgjA4Y>j7lTg^GthVOKaCVLT9TSg19Ilk<ocMHKY+m?.=QSjNY+pG*:b2cnX9NFIc[b8)'!XRYHWqD,Xq%K%;So_#rdb#D&:F?J%oHK2I!cI>Q53M3?--3OIC=QII@.l$(NWY*Z+,Tw?OgtH])@&bKbYa!Y=FlV=0!K*_kD#:-rG5J7P9;?ToJZK]_wspadQZB9vbGP`#T.vj1ZCUL[$>=<#:1=`[-LU=XU6?1Q&=iK[fPBk,q_kVFvi6BB.vu=t+MU.,Q2Q06hN#SY)0t?*,SwfUr<RW6us@0q&rQHLD9DS[cs!g(/CHg4]''Q4Auv0S]4$%WiL.CIDnQ33mUN<)].wM,*CIW<Ad?@Q%*iNCqIskbPL-*RkmRbg39KD!Z?J7#=f2g773Fl)(V>jnKKn5?--lC%S[kYFBM8mR)g3%BS'B@M.]r4t)eDD-F<;3AjgW&?MXh#*$</[.XP]lrG*GVRZfmB&DRGFpNVumw)QFSY+G_?*v/)fV,w1_k@AkZWLQ!Ilo`baU=59S[_MqfP@`2KCCjiC;`v.&:FL:sGFC6I0*63^,l.jZ&-f`N2&L)=`PqW8&28N/kunaPO8>!/lA^NsQd_3JH1mKNH%kgVSPWLI)//usal)7SD#O+0r>()mB&LqIGic.Yq:+55/2Nk*.1=9XEn_0=_RO%7(ao*6Yu9.!`*SdsQdvmdtn@40QC)jCgQCnmwlspS%fSd2@Uo4K8Rmmn1*g'=aduRc<-!/dT1/2"
        else (if block < 71 then
         ">5th=pGV?^bXg8[I)rLARgNA2#*SV***R+NbaCY>t/8`6:T.A,S19q;kT!b=lqlmBr'WdJG$7rrUPea:^:O1>RZZs3QCF.]#2nYVlmiI!#/mP(+H'c`g).7dAk6KAV]k0?Q@$?O0afA;QB9+SqtNU-[G;6OOe>TZ.;hgwY,*8V-d.9$]%b=]4(B[(<r`w9qJ5XPSpJ8?Sp3^lh1qt`iw1ZBRi`P^&'$$LJ2$$2lr#cE:X(-c**Ya&Xq%.tBFlEuPsb5Y.qH7)&iI1wWOb`5h![cI(Y.k-3V?/#Kr*O3@4+)MYctYQloW.MhST/HIkrJrK4+_:BGZ0,o>ivhD;ERh!>DMm*QnaO:[inSm36]u&!od3T>alpD/T#8:kE,/^(W#ni[N_;nh5h7n++*P#+,Ua[4?l]i[ADbe`1FfV)jrE/YDPKmts(.[4d:@$$H*B;b@;LQT<Sn/#i&wBJ3w^(A1Z:U!PBN=6L?nfiWsPlZ0X6p^$Hq<'[T6fwun`C1aqhqJF.H'4),R4$7Yg+H9XHYp5%i'C[LKhF;[S#A*.@>n4jLIHUiYTg?gJf'+lmBL9*/Y'trWXq&*8'fG1&:dJGsY-%i8?Nr+,^>1SS^c23+p'HjH*L<.(!1)(R#CmGGY6PF@W))2&/;[R.W)t8=^6p,%XuW2S$lb%QI<g6&N@%-IIke19$_NeK1PTplkU`X9^7@%)$fdS=LPo8&QmTHnX#`1$S;aP0gIaqj=@6rR]-v!3bvllC__d2LM3C<J<gAdS<X'4IZ/[<I_-1'#C%2Q%*_CR9XC9!#PEo4'IPW-iZm!DpI^KLXtVT=jO3b=hcBZ^E2:'iBEY;a+['O,*nvr6l?[OR3bMvBV5TUw>=':2YS;wf<eYaRv]#`q6P_XS5rvi4R$6RdDu,Q05!TY]K]%H#`gH?OXc-W%=,/^DYmL`vP(p_ioM:BDvgTl#_D]3)gkBgY85g4/[i$6i7_=Rdmb_.juB!7w7D;FQCS(G6.-U=h_*>9Iigc!4*Y+cv$2b)V$@,$8&gcS25/<@0pfi)*,s*,-_EsOmw'fQiX2LXeA)8i8[g&opHu#O9TFwuvA$tsSY`=*iKVrF_T3E^!1K6!@Q^X/p.SC$/N3evVXi:)@fZ^U(M$7E8Z]3*KG($VQVHAM?:O5?DaM<pGLO4v!#K_tJd>P,g!m/],FEsI's<a0F,I=._jEv?kCT5eh!gi*G8i4^J#o6I@a^(D9Khu?J:WKV80C&GL@e*hoY',+kcJj_;mV&F!?Y<8mn.M94wm3P<!6kbXg"
         else "!n5&]BWP8t,);HbM[:NSY,kq3ghe,AjCI/:-Nb*QPOGO]7Cr#P7^ogBDFvI$Y,&w,(7j&nYH8,t&X#8M&SFblO#3'+98f'+.IJXP5ekNfMw4gJi)SVuS_[43:$KW='__evdIEY=?R.*q(gP:h<14LS^WX[5;a+$:h+hSA?YXR]-Nm.`B$%d5T8OTI+)uHD0Ug>9HJEAWp$nntOd':s)H1kpoot.kTa,tX=tO?+_ftTL4r(8%pU+8!bRNV7/02>Lik6X.oUUS;oW:6_f%-=_?V88.0W2Q]FDmDHS-lrJP+t<*O@vhr6hFN1&FA?2.A;R<#GLZ`:kj6w>R#?)N6eTA(n_AFQUMN,ma32`O`2X$'q'tk[n8FfaeKS_X&GgMEb9<Pm!=M>?@0H#?@^;p>kJg2?,4HuE%c>h$Lc%G05,Ri:f8N9^j%>ZXn0Z_nrLmiBW_@unF!F3Xv>;cZq<6Q'[Ybp$0k_-$%@oDKY0+O%B]%%UGc+#^6ru_ct5N^RWFO7-@<MDKF8rMZ[Yh#*/f$E&(rr_7T/D=$$ZjDO3//L27@puCA3nvFc*CeO5DiT%+*nMQXn*5D@i*cG^d2BXV5Rs5h]E<OCea]6kZEq?A<N:gNIU]+Kw&vE425C8,I5M9iF2D?B9?broDTV?K_>.Y,0*wkm,HiL&mrHrq1oFa!H:I.Ga*L_#XCgTVCoU?O`F@.5>bgBKAngmV(/vdrF4T]h0e;<KVotW[F(u@GAYR#=<IN#?/NI$a)NOO5O3$]jSvSs'GLKYu@?rO^@v6FFDIlY,1<ds4aB5fc^UrWLG.rnRKwCmLcj&l7*:?Kd.p>b##pJ(e?5EsChG@$Eb1jO2t=)Q@d'UYp8!vB0L>SB0NfSc?%0C,OPNh&+QLN$:Qn4j1<&&J8`TY7CA<3iLOdmiLMbXiJG1Q*qVsM+/qB!q[NI0p4J^'Ur.%QYsgTe1c4c^Kh2$VnRu3BDTf5r`8)EgDnVANt7s05>%UthR*:V#qq9/3[0%K.,(I!Vtl.DB_m3[%IIiB3nTUf2>n3mlmRB6nn]+Bnq)e(uZrq(AtC-iRTm<=,5J6dM5NP.&Y^V,Y=t$afP_p@)c_%r^XfAc^;N`&:?IR)8Xq*e!CL3$BN4g'O'KVJiPk[JBSb+i).FEQ1?7a.YLab/<?Qi],6rl6W%7mt&2]0vb!4VD,4r0^JZ(/W>B^<q++1W%i#=^qR,%1g5,DDePT?X?E<sE.%q:.-GJ/M;lq(2KLea?wX&[L_4UR5>[0g$8LigA^,-DrbI:8v1(B2#A+")))))
    else (if block < 84 then
     (if block < 78 then
      (if block < 75 then
       (if block < 73 then
        "%8C<gW)$NP-[ZHLnHIt2>EH?3#(F6kk5*jJ2W$>?$bsHgN'b(YXq%OvHE5>=&j$OZ5?)@uaYJ<G@4Zi*K*N$#O<Z/FUVc$Q.7Oo6;oWacsGG>_sAp@+.Eka,+-Sp;].%0q:X`4FWA1hj?Bf[HM4VmX#XG7!>Cpf+'$SMg@ZOWX^+G-w6,OAmZ'f^_4q^nW4Een&`Dqa2Y3+ijS#V-eAQl>2X6N$R-A#i`2S3?]U3M4!ZN:90?Wl_-$]Zuc(ppFDaX-uIJ9Y*ctnX&.'$wXP8U(Is`[2#E]-wOw,oCZ'OCTYGLYisNgg3f$PK4t&AWb-W%6ZKZ/etc'Z&+qAm&m8*BwiDDr;<D!'UHAw'PaKs8_A$kKl.cXV,=ni;8%rm.)[pREFNO[I@f_>5SppA`[/6i!C#+H[%,Ved?*oA@'XOrr7`ni5?np/m1W*aJWRA1q4grJOd)LSFrl8rd.7>L!%A%U'(W&=`Z6if,&CK$L3q^(hL##7$uP$wqM:$uZAPQcRT.BB!a;t8Dc$!C`8F6c`L$@C0Al%T?lJe9TF;Otec>/PZcEwUYq#X,IGic.Yq:+RQG</l9LqlNOLZZR-g:fCiM>vO(?'h6.Aj(1K1T>Q!_.6>'ZFw-OOi9'AM2^i+Hg7Rsru6dfqUX*XRE&7]%GG:iLwah7[6,@1+2+!pZ:P4l%X7_bgR@0O?G^62eJmb9,lO/s,%F+2U(JMGDLW9((vRP-C!ne'NBNFdo:fNBDZVtqp4'r!X;!dJqLBYna'g.G&R_0oo(,H-7A`1rpm)u;WOsmZt.Y+XiEGY*de4*!G$?T_W`[!VI.F76/,WSqa^>oWb!un=4$e5VLC<5ZuR8]@iO1u5?0L^F$$w6$GpMjESN+#G*n%]G'cr%j`5kCfkWc[=mfDpBZ:$,@J0eZZRO6SekO'-p-j<HZRGg+ZR>5qP:/,U^gb(bjAb[D!hS46T-s!Z!ST)QK.322!Wf3-!Jv72!Mu4'cT?n(!HpE2PM#vj!gMPIb=#nvhFs=XNwvWs'=Pu7qZ2GC!iphGra)tE!O[Dw(m%s@kZ&Xd!QBI$YU>rqt!2o-!X4'f!iq?VdR=nNPL^e=iC!hGT@b2/!p^dbP;B_4S-B#U)X=/7RtFdu],m^M(^K_QS'V2u$m[rSPJI:=ShW1C!SV`$cS_H#A[]^ohPOS>!PU[EnkX2MhNUFgq]c-S-JHBkqX90-,n!i1^iv/m!LaEli'`kH!X4$u%GJjTg.mq(!MQOt$b07WJ#3@V=oWdnhbCI.ewTf;!R=s6_F?sN"
        else (if block < 74 then
         "PDITP1rmBVL1ZZVg0,a20(*>Za&$3A!WI2)hT:M@)w3>tT.74w!Oc%;`q(@C8G6$ppMX>$_G5AS])[SCb<vKk].&K;d<#jH!MU$Oc;/vbg3%]=$bL^4Y'H+mhXH92e3kbY+T``U_bK%_S09;p49!(if*/XXTK(.ct$a<k+RY[QgH1:MGP4p4Xt`$C5p,)jMg!k2!STHOqQUKF#3%3(+lhK6ShU%h_IG_q](CaGY:%hvdW9Q-*v;IZS#HGjmJMgQS128Y#-K3@t?vmJ`_qcC[wGj#!WELZO'f,to/V^N`_Chcic?63R4!)gS#dYa4R10UQX-uoN#2T;qEvWV!Jv]%g0g2^()k)'o)FGN(aLRM^3(:co#$3!*'U=a!O[Fmu!e>n/,%Fuf(mfXomiFh!MU-RirS82Xu^L&rb%`eT@*csgeE0_$GO]EpG%ER1YTv(_KL3K%c?G*qSIw0dR4gV`pY%>P!r,1(t^F%PPH1=jbo5P1]RSXf0P7VD;)TS](Nuq3Z_NEfnhQ<:)]<7N@35UrbC)7!PUo2o*C)2hbA%Kq[]F9f0kcL(w8l^PR<wBf'U8UZ=:W^8[f(WPNW&?0bo^&a%A?rt#[Id!QESCeU0A>[q?X9g6Q0p!Ld9US0^aFG2dt[FS^flWweQQ($aV1ZbN!G-5*I6b7r_[8KKoFA_[]5`ei%vPO0*fW4aVQi)a@X*VQ^&$Pr>j`tpg/M)u.H*<sjcPLV&Z`IJ]?//GJ#'XkdN^?jY<L,.-_&@/8pf.(LnhSBfJ'uwsW3VN2Gf-SfLgk<2J51[=vKBNBU!VrsKt(B^#^5YDhRt'VY+Kl*/q`P5!O=q1:&h$0sb9sXNs&qEl]#!pS0a$ZAqP@>5(#$vA_XsSp1]Oll9uH-5iqVVsn9TA]$/1`]g@2PR`FMj9!VUDaX(RZ3dXPC>]#pdMMC7od].q[9U,;N1*!n2/m9jML2QG8;]-2pT.J>>2iC%[Z(=M!lX.]D`i(n@H!Rcu9f%nR^W`omQ1wW'A!SP1$MGMUO#Sse;!nYM+!R<6Lb:fjjhc$J0%_O><b0-'YKI>-cr'k,r'>@2GlMQLEX_BU'4p4`a_I.rT#56rv](*PiA`M`h^4?To4PjU08/e=;`oA2>FLJ/`T:(4npEda?buAN#Q8+34&d.)bZaZI^lwKC;qN`_vO7aP4h18`%5SecH>f5*m]hNl;f$TM]W]TtS!STSwZm1%VXBF&c19.-]LUKVu3S(v[]!sql]*6'?G4)(Wp1@:qMn<NF8J60wN$nvd!T#ugo(IgQ"
         else ":%DT?CXUBY`tq40`)AiO/-aRkcL'7kHJZY4S/Edi]mc'q6L'RZ!T!2(#9Nl=[p^t#*;8#8!Qn*Mf#b32L^[`KLcbf#%O1ja#25]E].r*rTK_<6*Vw'0]/@F1M*^Yd+UZ'(';k2ggCV)2qe=tuqNFd%p0^oS5H<LNeqA,Wt/#i1+Qb765IODf[TD9/!R;wGhH3Kf$c!#,s!'&U:wQ.[]&hAaE9bj!gH`=8^j9hr+PN<#_JFY.a^Nu90`Wu>nwK2@]+)5ba[C-B!X9*nrj?v(danNH')#Mo;BkC@lql'i%bp7RWaZY'4SgZhW_5!n-2NKhb87!4K.#%46E7OwZh'1EsEdaT48PCZg=3sRiC#6m_`.kEM's(:L[$o^<pR@1MC8=LYKw=/_0o>?8`V()cJXp;517G`PMZDKj&(@^f+!1;<vSo-t5*kg28['[f.k.ddJ^>krBs4aZ`eeI=nF.Cd^vTSX?P#Di(mdtcN2Xiq-tTNt>?#M8h)bU$MMM2Mv!D6Wk<<9b7BlMlP?%/oOSdU9&B@p%(=2I`v2b#VQqgI]q9D42o%=HPQb:cnUbcc!T#=T!R:_[!WnWM$0rJn#e4-W!WnAXRorDq%e*.9]'5WhMRNdoU?)UH_cPd/i'ip>b/9FGojOYH'+1/1$EjM0$2XK_g@_v)Mb=SP)!wiuMvt[ks_>8J)Z&Scg@`:[c%8B.-Mn_7b29(ZL1Jg[3vY.@&vOYUp?%+X7/l7aqKQ#@#M,,8]#CM?LuN@<nVq]^4PJ+Vg;r!_39p%0P?k8`d[1V7d^d#I!SQQl[WqSUX7wk`<OV?sPM]+gSqQ_g*kVcZk+sh%1UbQ%isl*S]74*/N$Ag1Znj6F!MW2;Mo^JaN%NEW%cgN>Mu??nb5[n8on7_v'`^_C_TK^i]4=K[2Ytkgg>p^JSQNiM62L!]g;r+b2R5-u_16h+*3Ssjb9WL=fmUN87k;Xs[O9TL$QAbtd[kUk&E6V/<;pG)?QOA2Xt`aa!TD'-_F,Pj!U7^[Q=@gC%a6@@b3PMIb#(Hw6Q5J`f+l,h)rr3*])EsBioV1nj7JIpY?.[G)Y/CZX=X#;,T>]rYQ;F'ZeSt:801YLZnWN5-/w9gq^i2d_/qjW&`b_%_`<>(ZeKsKNt6-V>Gc_EhF(@Z!Od3]](_sJ7M`qT`dQ@5'`[)<QVl-w8gHYSK2nUS4;+PSq_9,+hbC>^!QBRG1?Ll/W[GH1f#O&^3;1sqMbR.A*ST7U]*8W.]/f/l52&viWF2tt!WCrf>1VC[YLst0d!#,Y#3PAD"))
       else (if block < 76 then
        "`w&0']0;LOu%WDojB*/<8G8AQ(C#pC(A>@,^AOF3c<(O?crIafOw?IwUHo>$5,R,P'duC_rrK7Of);8-^h:$Yi(n@jTfbwj3#8$u&Dmiaf'ar5X;p+v$*KN=)rL+g#d=^i$KhX6#j>(2#f%K2PMn8uX/dg6ZE!Q8P#7>153iPN#StpW!i*<#PIhldM!Cg>tQgwZW6#7WjeHr+>8nP1&`bQQgH9bW_U'Ukg<+Eng=g*WPP!ZaMsWYHZkfVWLt6/FsBL)!Q1>(Vh+q%g4W;Y_',o(s&wiHn`r,1MY'7]e&,*=m`w&^F0C#s-pD.a/f/^.dMa^Fn*s<)&$Ke1.b3,1rj^Ygl(F$dZ#fK$p[kQl9M(@*N+UXXI#m<!D_V1qA_>B2:mHU.Wn/ehKpk6.d-,/CKZ7#;^Zo9g?ec4b7PgXKIUeL+3+SO,aq^/;rlQeiFg>+kXq_!PrgC;8wKOk`YO>XEols69k:8Z<#t&O[v+/Z>)t7-=6nkHL-4mRhfMK8Y$7BWbSenWkE3ufC6#j`qGqYD,u_XKiNZX_B[*89.Zb4ENVc.oT4Yjd/R^/%=v*U]rd[rX''p1Xv!$F9=h_KS;t7glLFV01/#-0!U')61>__[bflQow*m(vf?jkX7_K!L`J?>pqqVrs0t(U3YP2!STmA_Le&?&el,U$0oNFTH+(?r_9J[=TnZ0]#D&)?fU9LhV=1'u6G+w_pnwwK)WuKf-QcvKJh-u,k'YAmejNvcMk?:rE;4,2?'@!%k$<f_U?5h^4K'h$0pp-f*S:JZq<.$)otMb#Hma=]$8*aj?w-n,3!B[&GkODf%ItDiIb!22>W5Gg??516guC-t.pR]LGvnE*oo);lNp02O-nS6_^U8p](t43Ac(6=Z#A8LN#)bCf6pX9ha-qg!nYfWN#)t=(%Sl*Z][*at4.5,FWSV-j#u3/c;cT-b1s>(k_lfg_WIY`t'E@S5LSc+j#j:/`(cNL$j9>-#io$&pA,^kpHg8Zh`:5)sA2h5&wi0R'u/a[gB([GlI8#cf&<Ewa'2^>)w3vLf,:?P_IZ`bX!DjVd8N&_2]ta`']]bd](tT[dU3f$Mp-lBb^-eg4P#Hs])h?;W]3ZB*=fm$`e.t:4<k6*YK?T*q^ia-Ym>:)_#BV)W%R`c(u,w-L_HQOqc;Jgb9OpZM*S`b:Z<l`E#)X=MF+9^1q2i[$JM4BZaF3WYU>7mS2Qp-!TkE<mmrNES&GZmh0_6g%L.Y?b8:^ZTHOZnTfvQ9&`bQwf'08FmVm<R1=kZT]/ejgcw@QY"
        else (if block < 77 then
         "4P&.ta$>^WfLpA_$[Scfl;:^w&c8^UP&RBB2AU,gdnP(/!X9jtf$^;5W[Eb(K3@iWT@FJNj^w:J(W+?]],g/Aqb<:YX&[6U(XD#ZgHUrB4R/Xl','wlnuoFm-Mjg$'AAZN&(90:YR0oaYR,iGcKrq,j$XVOYTv<iiC#90!Ss30Z#$gF5ic76]-5($ZXDw>X*kjFYQQ-*JCa=)_U?D]redg:2WC6D_`p<6i6$u]sRpkVZbdVrpAwY@f+1_GPH:mQf+m5jfRbQrT'ZafjUa3cpHk>egAFW!gDk&!!KK2TD;(UHb0W62](MTAmH0;Or[srGV:b+Wb4&EmpAwY?K:;;JVC_NsL+Mv(]i(fkSMoj`rvdOLf(HoCL,&>Uk=&Ote't,Xc2*0(Q22eIhD0i'Z4&;Ckvs5__*j^c8Ik)Vqe(.kX86E3`[-Ac_(qc>OS^7JgDm0]U=^PhSaKqmZ,34gMp2YMpG*aLb9./PpF7HML`REVLU>SggHoNmMv/5cq_Ofk^DNl]niX5Arpf.fb;_U.g;Jv6nHFZ5SOL3&L+Dq3^f'*0r'm7SrBuewROdoCr'jvI^IUs>_cudF^IUZFZo8s&UY>i.fk^6OZo77=[OgAFZ8VKqra+)aLd`R,4O2Af]/COW#TDnl'&&P_W@G.I8,CXn]#>6=g<FWq__^W`epk3a*?(q7eYm3MLbiw*`_k6T*Zh&%ZawE5o0A&^l9)f8aBaLnk>>NftZ!a6(pEof$Pqio!KMD5!p<h4pC;T;_U<Yip?WND!KKo^m7'BQtun_FkoT!ihc]a9ktck1qF(wdpepUN`D$NYLbh_&i)WPeK?tY<h.p`HlJv.-g>/C,_-B9[]j%wD)#EDbs!MX%V!+_%UtBS-onU&3/@*A_c@o^Y!K&CUgCd(*g?TX;lT@]t_]T&2f#W`iSfiP.[RAWi,p2Rn)#D#?'<8_j$2UMlZfW][pFS>rg;S9tp>-YS_]tTbg?jD2_THBLgD$HPjn&,Bbl#g4k6*Hwg@V4_fZB)XrS<ecZEG&FgwP[3lMMkp_]akThZ?==`o.,`TOmXISMowuX#AKKO#vwlMD`q(52+0f'a+eWU+5gU]j&!1qsN[hT)'3O5LtT6:*QVrp<fV$[4T'@'XHtc])fOfh.(HJkXJE^!W!'#!pcw<$ML5fp5MA'^IiYDMCn2_^IUfG(TJ;rtP3rKPV7_0f^VFXLI'<=^.NCJRP!1#Rl9S]`vn8$_^Uv$b1M!,b4#s'_[<<9dqvU/5PCF6]#/J]LVJJrAb7NVMv0)1rn^#a"
         else "_&N$8Rs[n'ROuoo5id*TruLH)S1j7M'C)E6g=Vw[Ua%sAmf2U&RV^49'H5O5#.bjGgf_S3c;RTJo2d6p$n+>:cPW.lLG74H_MNC[dhD@PLcOg10=(.4Zb(D;qr[RDu4E9,Rbiv66aSQpt-qZQp6Q5P&@.0ts!_(DjOT6,k<tH([m^D[-5KA@Snh!00=L_KZ^!1K`ul?%n/X1>Mu[hpL.;+0,eN>%t/Z8&N$m^K&]ben!i'IEf%n@;Otd)(!RbH]PP7mhVneNj]FhL^m3GKfro))Xmm)sqise?AhXOc0X5_-NcGfD4oq#v,eQYd$=Vf>,`vUwl^Qi5s/$c!3`udb'o*CbwhiW#+&+8RSU`Y*pZ9+<.)$]:W%)11dt:6UFolRR@RPTdnRlq07')nX&*$4/9*4B5^@h9t9%0l]J&wf'Bf&avwV+n'&.f]KqPHQD5olQ`7/,$B]'Xl!pPOhL8XXEW16PeHd'=v>&f)h]EUkL28=r7re)u)1(cLpf,^QiNNb$9(2''B'lf,>Xqp@Oa,t]HBQmRs,[)o,W/pA5$bpDrIrVG6v6PIW-U[TA!3N^3'D59b=FY#qf(5Ha6jMo^p7JAu;4nb8q*cO-D$UZ;RJM!CpAcu??m5kmC=^H()HiL(Fr=q3m4_T3DX]$=(/MmZ7.!pd[:!oq+uN$G`bhT]1Ab;_9uYCb^vaA7)@l:tq?XZ!^(&w@>T!TI%.f%H.ZbR0?0U:LE6g_Ar,e(9iYW>Q5Se+AQ-WYm?Ci(-FL''?VWmhcDbM)ErqfM3HL]hY5HN&B8wMCOG9qFO,Nj]T[3jA&F@j%N`to(odKi(ta+Z7,MP%HaL7q]rpjZkndBS)!2F[Qa45hG7;(k8pD5e9(rj!WjI^_[8ZpPJl6:!kWjVlHBl#f(Gp/ZUl$CV(L3Xcs4*'`a!nG2X6bi&)+)A&.5-0&)wQ1'bh9J$,Z*M$0JKiZbr7?]vvA3Mu@5mJfo+?(w^Pk'ADKf'HXDLf-ws0Y$0dHhcn1+3j]GM$d;lt&,Pl)&,Nn%&)+Vb&Gi:Q&)*3M&GkJUM(-s^5T6[8%d5'0t:KpHgANuu].F;9#Pv<i'@vM^QbiZ2Za6.P?n:hqcR>+)?hcL&qF+PO5T7=(qaD0cD>M[f__aTk#R];k$0';vg?4v]q;%=)]@jL1[qn_l)A_dK&$CbNr_7?s+kR_g&hG>#t5Yt2er+JoPP#O@L2H_It0th-cV79&(w8%iL_lT5c?'eWMnL;UYJj<NTsAU.Y@?<1)nYGso%(`$PwF+l+WC/mrnn:9")))
      else (if block < 81 then
       (if block < 79 then
        "Nb_`AS!T8X!QI70Mv/g'Zf5BeL1/1?!Wkb,h[k#Vh_AZohXE5eru&a'mhek5MKXu+/L%`pt;s[7nJeY*jQ)cE^OUlJ_UXCP+R];pt;COl!pA)s%ffR1qYvPL[-fFhT4+]KdRQ16[lw0neO=bo+qO2`g?Mv&]$[nku87C,Y<h,/o25n1jtd(KNaG0(fh]vho1O4asb13ImR:8roMIWJ(^'LG#--,7>6_HI]099Sp<#Y]b8<Y7]-Xi)^!]X;W?Dj3j^l*i[l6+T[l7*wN@j[-UCwc2[`V8b]0_a/]/d[nP6`BOq-mq2[5R[B&g0sn'<`9+&`d,It<&^Hg%dvSq[v<b`sJNqg=C-!cT^CX_FYq'!PWIS#im=mrr<A#+okY[b6ta4tYIO<()DmAXt`aR(EU(JZeKO*@,gGI'`^./]$]@!iZF20_)ILc.f`c#ZgW+uP=1fe_bcmVbXY6LoLDK7M_tp>)mhX7'B7Xm(AeK>Qk);.Zg*.gWacm*hG6GeTg;K=Xvk#dk>H$'o28/]kvh<89+%Ar(XhL/(^N8hf+pFlhK*]*,g96Q$2UAjZd4*hr*ithXv>(bff/)uV#hmBp%+65P1U?jn2Y(=O4rmFb3_JB_Z18?]*Zddm;#G=)]SsSb58ae_A86Mg-CbpaSCt^[H]4dP3NMXsb+*_[5P8b4W;dX%eNp7'FMu1'B5s/'&)qM']:K?ZcAOFd/pQ<oS5<H8)jFm(Y5t9X#fdLb>CP0p1f;S+g`DT_T3#TUYwh'eV8We5RQ9o(@''o&vtMvX0<5fk41]s_a#Hfi(&2?qUaL92<'sd_Z%sWSReEZnOG0>nOG<JRPDcm*X]+t(`Z7GqZR;o^5wbvX2H-hbPn?1gZ=<YHE,V)^H/U%UF3ROd^=<Wdini&gI+2Y9GW:6X4T/7O@7nD;u:[gKI>:bQRgHiqGKo+Kg^!T$flVSb/dwA_[=>.XuKYL$ijUCb9sOSc6J+MZFqf-ak5k-]vviiMXLm=,20M=],g&FR5+W`%kJ`DYBGm9r(0>$']_JT$0rKf(Tt&J$6ncWf'T99d:=DbM(=8m)YTw[]&CN;SP-q3,SJn,YPH[(`t]j;XkeQdo(od;Z=L?C9djRmf0QX$L/OQc+O^+MlLlGIYT]QXZi$-3RpRvE4Sn?/KH@AS!r(7]'+2Yf'&qu+'d-?nKC2PNi`*.[!U_cC')&)?X3;Hm64U(VLYO^Eq25Qg,LXl3L`/W/T4F<BcH)W]rJ+O:%f9cYrK%1KqZ2r%=Q27hEu831!kVw#PAdP1pEG?,"
        else (if block < 80 then
         "=pr@rWbUkR_Q[0:^<iV;VI>R!])RMVVJEv[8a&pdh^.TP[qP7C0CI>0f/%_2k968EfjB]T'&)Zb'#(,'mgtdkh];X0XA-M8j[`CORPM8.5JFmuq`u+H/c]q5S'1U_]$<f1]+)9Ua2OOZe9`L21=DAv&.4Wj&#u_s`w=CJ_Xd*CX)da48FE37t8a8pPu]Fi!Qo-DYU'i5SjZ)c%(^6:A*WK(X8FTTg515IdgY>g`_Estdj4%1W@*ra!KqB8reS4T%K`K:qb$1inOn:=g?Y&2d+4/IoR&Bs4sVC,]+rg]n(F!j`ICSKit`b'b(sq>[l5j=]1QM=,21XV^F46m^E@_fh^.^?m>G8h.N]%Wc=w[.,3D8Gk[I,Ja%8;7`_q>^qU14aNo4k4s72FvW=K3eoO9id6/KmO(Y]J(LZU8C]Q+=f1@!#J%bsX-L_GghT'n*Dc[9#`8#jY&^H@(<#1B5X`w=%EYP:-2i.k%m`)g[',8vP3YJjs]GNNYR2'T[dZg2$,9&;Z6!pe4:K5ovd8cS-1b8e1Lf?';8p1,oT52rkD#jc>Lru2>rn_<SaL2cLQcP@feYIPi0NclgS4n&1*)>7/UtueXmN]0VS!KK+@YLlT!of)>8ZYZ`m8_c=pcH[Hm]-j?YgI+>d:rBwWq,T5O2:A45qTbiY'DA0U!i+:?jwTs/kl_(;ScSI&f.@k%f0)I+!P10NSLi#Si?LiLZd1u7a[B^Q#1gIS`(1'9*q2e/cO&LC^<q6DK<`L2k8Q_Q!gBJc#,^;D$+@<rKDCWf_YT(pRa5IZe,gHPp&'ZP[H)N]YkAGDt1-,9+p78.$0'f+#PtVSY:$^^$k*_?!Vw<m=;I,BiC&*-rvA)caj#c>_WZL,`w#C>L_;(oQdR//([@:`#2ZNTFQScEG,lP[;$-S-IHoNG`C=!_c*Up7nqWmOgIFPNbtu?5m(I,RW6>;,_sZgNkr=nNb/e*>lPrE+a#-P8#eWIPY-f;uq$B7Fis!(u#I:)IT!G*;u$?^H`9)mAZ4>&4lHN]&?0[$P]1,A5nJ`4uL%sD:gC7MV?0[_@nwi8AQ1P1+L'4T@ivCh^#g<=Du.u-Gq;ZUE!To;nh;F$NfiHV:kIm#dMVA7WRjri>XRC05qBT]Nb0UCRde1Tga#.C_!T!Q!IJV.X^gLjXq9ueA`6f.ght35YTEsR9+nRo[eka*5a;ZG`TBMIWN@3N4kSlj*gH6t=!KLJBk$MQ;T6]B'j&(*/_$m1;n&q:@qZ@#RAZEK'X=;)lOQZg:R3%Bab2mO(#0MP:"
         else "eYmpdLZ8RFq9+88!Ram?f0s8amRCq!PSbHF^&3^'^Zb-UoeYh0XUMmt_a0()_`G1mLV2.mb2=m=rvbMcqZ@)OBH#[sh]2?ocdL+blMPFf#3MYSp<!Q?dkwV5!WEI(#R_CLF;jTYDR/THF;iLYFP=(gL*rYe]i(Z'ceB+/lKKfUqZf+RMC8'2mRJ!n*op-BHK)'L$Kg)9L+'`3hX?2gh%L=t_]!J`!R>+U''Ae7X!2QlNnO+Fa#/CE#ddcwcUMWXWU_/vi'C&tpG-qQ]+(L`ZH3=qQEQj3](SR_!PUd@k%.uwfHH'_dG>_-lMNcs!WF`sW@-L;`$:)LNYSeZqVj[[b8;;h`r=#(#k/H(e49oYRKEZwSI<_vTEt;lVC/bu3vY$P&el&Tj@4EWlj2e(L%Wmhq]CZ^#26spTUlaUf-,t5QNsn4]#K8kGM7^IfXM5vem<$.^;GilQk'9>q`g4l#9*3vk=0bQtYR=#M:VkhgGr.M](R=t#TB&]'&(l!_F?PlfE$flg!Il6q^^G8](Zg8#28_ae4)Tl5jS(#(vjj]`_j)^f+!>&YebpYZ=;2j6JhR8p?*%Va!=0l]vd>@]LG28UFFFq`OUQDf=F8v^ei+DSw]Uaoa4mi_wJ-Tt7Ftu!X;OsN_V+$bmXZ/R^dr[eHele](M&KOnvB3Z5_)&Zb-2=4K?^U;>S>V$gZnm!MTq;190?OdRPnu[pL*+Mqrk_NZc@)!Laq`e417rp,)w1_]u%WLbU:kX]w7'V$/4-Z/7nMki/fmb7JXPivB/%!M1?I[#;b#tPT](TBOSvN@2[a^f$i=W[v+!SC[g3j=Ot%`o#epS0tQIh(J8-[ffD:(pmT2TS`ITrX:13mmM&;NwgcYaRq,%mmN_S!MV&aQn^jdbY_hUq>?,^^Z8&IO2wR1R4#rVu2^[TMvC2Ab1Ja#Gk;$je4(mqg@OU@i&Nw^j#0K?TeQ6)g^jVDu0nDrh@l_k]wri7gZVctqV#N=`wc$Yg@_A5feX,M`Xek9ci*!4e0MaQq9^1KNv@q_qa9>eiq7Yc#NEH-!is;&6K7FT5H<aDW@-3(LVp-)mb5%;rEbW@i;%dsPL5bH*jbiNgIEj=[r1ZRtPAG]cJ(^'b:k:aa#+Hb!T!P$I^DEDR6-*1UR'_?g]$;rj?6K$`uhfLUbM^$N#7F)iq9q_UbO]>f^]&wkkW<`it_,fS(-dE!V1=`SL<qhMS^CwjTwQvlRY*O#/8CXcUVirPOAYIR2'Wae^<W>M%hTnW<WLqtiHudnJFOWUU7CSpGw6O"))
       else (if block < 82 then
        "iq9h$!R<:sTX4bjoJic<`766nb9/jW#e2AajNjS#rqO-.!V1>;UbPZo^?()neN[$nk:B2s#p;:45MiF+^I:Ses[@EpX!0Q3cTN.h!Vw<utXM1RX!1!We(1oSp)8eN[i=<Gq[.<%LUbFK`sQvd!mei5Yq[3=Z./nFbTa:Cpw9Tna#,HH#p:m4$/58KPI0<M!WEHO$0Js&$Q>5iTI8OG[`j.^^GUQ$](U06!PUd6lX_7Tj4/o$^bCPgb92,mqUIZS!WFaJW@-Kqf'%kOg)NK;j!,,a#9&C!$+gR%SL;elg_h+,u/CV_oaw8/]%8^t!N#e,RC*)BL_<Od+<JH+q:;7JNN(j.pEE5mgH7<*#PvX]fWY[4`P`CYMAiH8(w]N^(V^=lt=3Xdcq3Gsh9ClLqs3R`i96*Ef]27mi$C)7p@9El`vp^i]+rw(eeIrHn&d[2Zh+_Y#iHsEcU]@jW<<>9Q4jPEq^]Ywb31&;Vns$!#9*4!e4+a2n0<c;rU,p5]%'.+dhRf7U*n>Kb3!Q/`ZhYUeaN4Dd.<UPXoaUtR*mdOtuJ9otX2P'nO@Z?q+kGlV(&Ym7CL#W%G&wUpED3ct81`,rmAI(f$.+RrqX@`g?_?'#Ial8(#lJ?(Dc99<kot:#f%+lpI>uL^fPcTtkI7b`w[(Vj@WRfZZZ3__[Dn<T]!#^Y1Ld^gD,eLht35Y_XLRe__-ks!QH?<$/U]9L`vWm#,`%IpY1GNn&g?;KA).LVC10wX6661_VwvM^>USf#ok6JWkMmiTw(#&o.3LVR4#ZEpCE'id)[i,P>BQ7ec+_7PhTTtP2->Ysrit5gFu+1!ToNF#TCMF$*)G=k=,d1o((u4MWlWejV_SJ_XSGD#.h;gV__vAZL2#`M`a(eKEUBjcH7*bMu;dYgA6-SO3#PDt95U9)'7WT=8&We[l-%APUiwUd(WYEccVW`qr.@CWv`oYZ0pejlKpL0O=0-+s2>j4o+40h#NGFv&d/giktm>TN[VQFYnCQuW!]]Ut<E_^PLU*hq`t8]ld4gob9`wWpCD9's$.:YgF?r!lTA2+O9<WZ](e>-!LcK)Icq,.bX;d$fa?o]dQgBOhWf;'pA/F_O6c%Eg=[vPiwoe$pAuabpDPqNioR,elP+<uX9^_NPidP[Z+54ueIDSVd,d2;TEr!C!N#dlZnXgX],[STgXT3]g>%>'#-+F1kGhu4q@&80XmSK[!TnBTs$r3wZ8'`iZ8(.bgeYws]i'h!,3&4&TI7,l_^tuLlhq$DUE/AKq^CBHBY(AHZnW[3"
        else (if block < 83 then
         "i:;d2^da1fLWIp_FM?&>Kf&j=S(@^_U=BUQg`*ZKp>?bf#Su2])$5t/((,pg&emcGk=01+bYa)P`XnsHZ6e7>LU!^6Gf3>bdnddugbVh!QeO/6]+)mkRg3t(mN7f$VE45QbtmPjQ8.V0_ck!+UG9,krn6;brm>Q=ru/qT#d;V3oDF^1Y9L5)PK&iPcQ-r8#l#1v!o%HO!onQ1#p;qRI+I#p)urAEW@ZQR%ApZ6!p@h!!QId;!T$tOSL;4Y&))q11^!g#G9X$%s'^&Wg>I_ln^H:X_ZF02^>W[M#m9PrswdbPe*VuFN7lOr`rd%._<1I.Kc+:etTY/H_]5+Y!QGKH#dcVi#p:Y+EN7Iaekb@nS?Qp<Q3Z'g!QH?f&a3MkTI]P2N$AGiOhDoYQcgsX#3)Qu(&EYF_ZG/Ct2W?_^@+DKrwX;(R_WI*[IAPEov)m:[N';/kgc4-_`Fol_ToEYpuXM6e22t7QOEsphC!)v^>qk&mj)J=#J.ft=8KDh#dc&CI_6jj[kR-Vr[FVJh8uVEQ.c:PgGLtV!PW.]okTr7PS907h_r3GOXJN:fd`Epf#8,C!t1IcW[H0RsWR9gj=4<m^F'd8#U5N@g.,`QsXm1aimZZ<rqO+MPM$N3q']Met3%s.KI#ns!X<!.4tIuQ$Jt5+[kf^**VT@Y$j7'i#q.'n$JrTYW@.2R^IhAaaQoSmKb]1nh%r9nlSJu/lO4<blPUwDQf;#'ir-73_Z2k^hVCi4!j>m'[kSw&]LjL:e.RSCSGro0Mo7OvgCboUcQXL@!Q![Xi'`RQpIeN/,Sp:u%CVmYQ728']wihMM!1d/NbVB.k?'b%YfqYWXTK'Ln)J*?X3<X;kU2SBWq:2pa9!gi]%1cP#TE1Y&weK='uV^fekbfE:^@kG()kdj(][#Tdkg(jp?!'opF^Y9f*+S&KG+8:cS8]_`u1&lpD/;=gH@[]f,Yr!cIuJ@PSW%0`m<bNMt:vtTZU%&rZ-gmbt'X[L-*bvgE&hegAV>1!T!W>^eVDI_*qYe_*reCWmuM*e7/ZFmKOajqWqY8EN7q-o;5s8kLM'=PO[6)O=-.v]^4buW_YGVTV`m5cp<j?ipr&=#.h<8ZROuv[1NN:j4n&`QciMV#IbWLekklU^K(edg<>iN`VYO1S)4J,i*Cp+fCktQT,n)gf*s;1+j<hFIdB7m$Gu6%W[F>eSw'-jV:q`t_XTXP!SRHFiF55PMo&GVt6952f#j<uQgvVlQcr88(TOXL[kV+utO[IXt5iU#h_r_6OtfX&oAUlL"
         else "f&_@g!t1Id[kTQJR)b4Fc8(40T]h#(VQ3WAtUYS:UvVW[Z.o7nrpcE_o,]u9lO8:(K?N9%!U`^QVC/V^Nm`>7RLZ,GQiZNi!M4NPN'e$Z]#q`Ld8_eYtXqd$Rc.gJoum[5q;2uIf&a<[rKU*YW[RAfZ7(8QlU:v`f7J.mN%0f?&gR4T(AbLrpF6_Jf)8.9#p8b#t=DLD_*rfIlU;[u[5*EGUFCm$e4+l6Qj$pvU_IFuLd_:Cr'm+jOn)o`pH!=PPOp;-i;8oId.sL'T_'3EO/jsrmkb0`^$(^H`A8o%^B&GM#n/-Xi(%4/b5[9uTcu[&f%mn;aV^j2jCCv=nkcw*Xu?1$jn]!gkld&^L]S+m#/]hY_b[M(slM_Z[LBj'_XRvB#3*feZ%fA=el1(%b=n&<SMK_]f2e14p-s2ZqNmd=a[_e/,jnbCK<2U?t3[s(t6-AX__?:(t;glU(V8EBm9s:pVQ1thTd47ab2J5]Rco;vYcrkXT?7?ft31`XYMU$7`Se2>NFLvRZp,*.<tIXA)u&TkXXAgOKf&8g`_b1Q^eh]f^eg8UOHo>AfLK)6L[lQKu/V(jiw#R.gHB91gC4Q`f,uAlg?qIfgE:X>#57B`ki1^!XgUTPQcqs)@k7pL[Ds=,Q1>+;d5M6e]'U]M!P3;Ss?q+Ff1B+jN5G]qs2ZA@_b8,.lO5v:pEQ0Es?VUJkqiOQV>(2q_qrZDg;O<WgAl-S#7@q@ViD`umpElnOV@s7pul[bb7+HOOR@JtNOK)UmF$nGjjNIIU[O_*]#A+<gD_O__XIsqLT%-!!M4LNoLE&O*?Oo!'=t(8#lk0&&,+b-&,NR1$3mXH#f'0oi_FSv`]s]%S_RdedL?2goEYGOWBBtcWjV%0rtb9kN$m]rq_k`egBUMWo%/8/1A[-p$)X#l%CWOJK.-[0W%IroZ./o)]g0b)dakJc+tQ(IZnYf:des3_l/c!bt4OG0t9R01!Qo61_ZtA-!QIHFm9tGEPRS]bPsI@)ljEmjd/Z^7__?([!X:H!m9qUTnm?@&pJs#VtNUo_TwTcpPJnCm#h/>@M_m+0jn.g8kLm8uqt'W^]a<H>b8<8)b5t2p#-*n/Vi:r[5nlbD')'B`nO?*asUq?D[:#sR5gV8(d7,FDeIID(]Kiq3kkD1*PSrgQUbM8_X083LhKFIFQ7qbtN%DXVM`*B#Pq6GQrnn!5S`=;LXnVK-f)SEc!T$srk=/IoYSW^[gELf.Qjb8<Be0P,a5s&^_%;O1NX`L2h]'Gj]00$Q]+'(S!T!lm"))))
     else (if block < 90 then
      (if block < 87 then
       (if block < 85 then
        "$/1wiTL]r2]AKKKXj.o*]-/9F,ihEHaw^7Ah?J`?V7Qssu.+aQNOPZ8gAjYW#Pt&5$6#ot`C*kv`$:(YT;]mTL^[9+LYDV^g<D.$!SSD5W@,4)'E[F(nO>*i9<N0CdqdJ!Mp,SSnK<eRNQ^<pj#hT.k0,46k2[gKk:A+DlRW2#q_!Gfg;f,R!PSUMZnW6Q[_I6oXq#$ho#j36QkV0v!S/]l[kT^*MCmKsMCm3nlUkHtZ8V4hp*,<=q(61:iujaO#-*@+$6!Nv$,XQbTI86pk1ue'_suenZmov^Ae4[U$F^BPO!9lKXuB;^u0nCRQDq<Gg>c5t+L8$gPeLQ9nf*r>in:Mc!O=`QisCdJ#q+vMT=!_=t/=kJqTEm=!T%'As_44,-+;9Ug=_=U#HH4dQ7@RqfZEj^ju10'T?EsmX3b&PqstAm]'41nTBOGr#m_c((UBUZ(TsH<K.GU'S>vi4scqI'YH]98r<=3X!TG:uO=Q.@V)oVr,lhZD$Dt'n$Dt'%`_FB_W'AfI2m<Dr$ECKJ'<7$0'<7<ILFRvjtv+-wN$AGqgA$6XgHA$nqTMj_#TB2onwiiIj&$]nrZwB+dJnf:gDt]igC6Ha#5[1*rMarvrZwBKN96slg<u5IGm$G:')JQTdRJN&Xk@4Pej=eO]$3o:].HX)#MP(&W%-<A_H0n#Ldb,<pJP/6p()ucS_f;QY%w]8Kg-6eeH_pYcPJIu]*Sl@#9)fEqks)3Zp.LKSa0c5Yt,P$a;Tm`mL(:(qWi1Q#9(2a'+1H+'H51Bekc4AWqh3Ai[hO5pP)+P9(K_`(%U6-($;35rvOB!t;DV!mRqQQ/aMc3f/20aK/DAjXfm0v^?1=,K/2rNf%?o'O`tU_`)[VOUH,vn&,(aKt4.DQV5FoSg&eA)TN9FW2umsqPR,T(f'R21o&D7YqV!3sN!_kwcN5<MpH&l9!L@`K$0oX*f$0a5W5Aa%P<I:6+tO5k#U7[$dRH7,QNeQkKs,&'T[bInfZ?)0k3PY/b0YY+_[q8J_Wnlvu!?W;+tP@X$1d%W^0H66mG<TO[0jEVb4E<Pjl5pof7o:2[48j@afrF]Vj:8WUFXk&e4P:tRl=QcUXK7Kdcq%eXv=f^&([[>L^=C[D%cL'$2WLJg?cJnX$Nj)n'e$&L'%43Lb95h_TaC)!QH*MYUAfFUFjRm^G;OTTL[A]8E.b2f&3t=gk;JB^IUr[pJOSaMCn>uY7i$_ec>$>jU+Ow((-55[>FPJa&4q;_WZk)P8c&6u,2GQan4olU@Jmtb[jZ+"
        else (if block < 86 then
         "-/.)j'a+P=Qf8u^#5YLPj@3-i:b26Fb<*h]gPAwkZOwANqiK0TY:G.&LI_RI*#>1T)$9@=(#n4@(sF9&&gT/:`sF87f]H/&kwZHe*!rYe$OYT:&vtY!T9!g6X=*Z$jB+k'jB-9MOn3)RNVkFZ]2(H$ip>dJ`s.$!!V0d=(]Z$Lq]:=9]-@N<A`Q/R#m<hUW#29;#5]2Z')KKc')Lj)U+4[HO:;<crRn%9mG!!Ct>0,EhF/#eK/oofMaJHO(B0Z:(?XwGlO0Pm:>Ylu`uOj/eU/O)c;@awZp5l.ePgJM+6)KQmdv0$ZfZMeN&e^`Seurwc/uG:e4b#[r_T9),7^O6^et$f]jBW;b#VMw7jJ-M&gQ]pZnkMaL_426_?67]L<I(_rt!7^q,p_,TAYYoQiZr%is#![nmU=mQo?v$Tf#L>kXH/BP:`b<T?eQ*`a$mgWe!C7V0BT:*<N68f/9J[Y87??p+iK)u7i1Zl0!(rtLJNl7,lC`t1.PZp?FL+b4n@QQj6iEmaT7)!P0cNt7*j[f$ZrHYIka2#86SggFR.$_Z?B=Vp0/_Ms`N+t4PR[t4wZ>gHaB6S`OiUq1a%8`[6SK]^k%hT4drrerZCFt1&OUs]+28t.Rhg>i8])ru:*UBY(5%#L8u!#O]/V#m_71$JLt<n4%D@U+=Ie(w8o+o%n]Ot0'rHnvP-?,HhGP$6n+l$24E-$.coEf.AK@cGs'/cGa89!MXaP$GP0YY:%-c,51F_gA+3KEO,70KA+'sdmC:eq_kVqt5B8+L^SbvV:?1wN[,Aad-QtZMA+/fq_$.ILUtZPb<8;8#3*Nr_X>R,XY[1go'MUCekl;/rBtr9(&$A6)Zp!ct,5+l*kXS^#lHcAo0-^A!Q#`&S0Rfet;W6WTbi>Gk[oiY-F2Z+LZUfgL,l4$(F$(+%C365`uc[khfGm3(*_N=#nQudcRUR6T<cFYcRV$GT<cnkf*Re^dpCPH*PvS4P!<Bv9=CNmf&n8#t7V%&rs>+@cM!QX]PqmU._o#0cOUT]cM_7e$-r?SW@WlGg=(wn_^s?v!V0<8W@YQfZjUBmmj,^qcJL2IcQ.87$4aRNi_oR1_,YoqSIv(vYSS3(e+^6,ScfI*rpv@J#j:BWnkdE*<3DK1)ZoDGN#K:?$Pp$2(:L2lcHfZJt5(:UcJJk$t6cJ/S#Ii`Y<C[D&[&ei*$4HDPHRnWimeuJMn+,nL^o`HZjrAvt487@TB3F9Mv)v1$LYSA*U^<sPV'vp=:Wl))mA32*!IdSU%/7!THP/Scpnrd"
         else "`0`:d=3de%+:b@n*2_:/*=h<]*=gP(h[5*Es8on1KRDSo!Vvlgf%PZ;KEUs!#p<,Pp>O,BmYF<.,nKtG$MMgN%O/nQ%kIlT%^8;8'BVbg8^K]0t<HG[t3j]?S9XuO2%lUo_SLfA!L8[Ug.!g,tvlp<+TD:!hVBU?hV+=)f]VS4rVZs[f&=E1Tkb&25/P,hMu7(cf&;F&gAjrcZiC!Ff%UR$rnrG?PQ&gMCa`tM$n(Ac%k(*<%eK'9ir@6JN$/s[OP-sn]#p9YVrg;>!MUe/b3YIuMn3;c[H%K+h>jCfcK0l>X#SpPW%6*IW%4Ntb5f&j_HLAwTf4M'TIo+c+LZp%YTBPrLVV=pLWQhM!OcemqJ6JTQS.qQ((QuV%eJc`$0nfw$d]@L%_t?.O<[j?f9fobV@QSeVK'8V%/w9t!WFTa!p>`4#5Y=s`_X*cdot80MVJ<neP]vlcqaLuqW<O$]K1lhegE]C]I&`Pp;gJVmmNFr!s<C@!h4El!ls9-rnEj!^G/jv!p>G,#3)FD__`!I_#9)7ZfJ+2m8dNs[kwvq`4T6.[l%7`fLJBcS1<%NVvn+/LuTb#N#'V-!rLGSb=+wD^J[)B^/>EP_+%`$awoDI)uMvFg<+Wwp<$u-_YTi/M[_3^nq3=L)tW_W&-D[tN@MnSnlpqtZS^W3LcY/1miU]1M:K3lq[vB`L^jcA!sdl,[OBY<tl*]6[ep/,g<rhG!n3W#RVgFjkKAZkRGSPwc-VT^[AXJLZ.$^GpF8m*].r!Qcu@K@46jk%&_$w'[OLlqOYuYDY1WqEle1mZg)iX#j!+Me#TAde''B/S'&)Y`g>.nS2two<p1wakk<taVt<t*6oj5vD])f=3QoH=meODQMe4)ag_+5aBXfE,2edFk[e(6BCb1ITtg>$rc!q4VMM(4>0U?s$Pj8lL6YpkV:`W;<ffk&[%m7B1+u/19%o[bQ4gFQ@bUY:e%]+LX'oC]&hV:Vu)g?_d[LZl$B#5YnNmn[d!h(OV.RbgQ>LYIkf#28B:_V7Ga!X:6+rrLb-g=h,wgB)0WpAv5rgB)Wimi0NT!Swv!$/4Q9b1JT>LYKBN#-+9VlUF0nZO6mCYigSqOQ$K[O3bUUb7IA4mec7s#-sqT&_%L%gI4^$S2'[_n4o7Do`tVeeJ:I/]%/aP#--PH',mrK&%`3.c:)$QcPFB]ab?Zgb#'U@iB2rE`Rh?GYf(G)[bCh(it[Mj#TB?Y'&(*4rwWi@b=ck[&0?iJ%iewJ#3r(6rt'c,f+gRjrt2Hlb7BiDLW]L/"))
       else (if block < 88 then
        "cK_c5d6K#8lRdSK#Ptp]h[2O)ir8%uVdU+-')IRL!p@OMs$A7s__^-[f.bo(fQ2Ibb56t3tl_OAqa>GXg<:#ok1jDa_W%$8`T)k,^#Y'2MELhHoL;j`o0vH+p'vlaVE+SNf*$p8d3Mqag>Y?YZeiPXN2['eiA-='Vlu!'_,ld5j^!ZYn6L<cq+5.p+NEw0&.7ba(E1,.f+FUhnIqc__'l/lYR1O3nMHJ:Za`M+b:AtWed(^.Rhgo5Vu)eOYQ+b0ofL[ILXcDr#U8hE%2OknpG+;[O0$@*!o&?+(@I'bcU`'i)[`5L%1a:tTF7AGTGv$-g>oX<^`MZGL#sKZtoDpooB]h&b2t/:?37hFb=+:;(>?(1#Q!HirtrTYZmq:Nj=Z[dc1R=0sB/UH(Dd2f$K@^3$R2]^YqY4>c7Xr(u5>DT_V.0?_`E:C#9M+mYr4irawo[G*w10s$NfFBZbi)*an=p9dS3<Hu+3pHXXk>hW;6V]RnF:.9)@,ii_IS)jNcl_T@=CsgAPO>b8#Zp]-a-plGO.tX/i-J!ir+Jawh<?^ej*`Qom>VQ8c?&j2Qrj`*.a&LGf/e[PbHKM;fX9Z9Yf$5N]M'O9ZF.Uwp6!Q9t+%/KV=](_dSw#H$3-p@VfRPTIM(b;cftO:)13Sl/A#Uc/,%^ei[g)T(oo#Pu7e#Pwvnn4,?w)rr%l#jcnh#m;7=hF:s$O8/m$XJkT$imPjE!m?[qrrgKr!qV@.#PtY7F4U7XnvjLH-MG4#$K@w[KH0,4L]-6;#.CN!nkZVw,4`*'$M&vf$Ps^spI8m%iv3^jP4I6YKBqS`!s>8]'>hL:N%4dKYs1=dt!q7ah!->skpZ.QqAun<qAWDnt3M,h[k0'Mb4oZrPRn[5#7BaD'%2wm'+WL=ek`Z25nE'!t0IJIb6u.fcGPt!MA;k<LW^QOf+lI2ZUatss[u#RV_rQ%UHADL[haEdU=/3X_]+Tjj#1>Z#9'TAj[NZic7XqYXO%OOPJwi:Pn7NLc=;:-2YuAi$+elJSL;Y,cJ4.qaNKO2P-c^.fGKP#o,Vd-qZ0_Xg@q3@!j?GjnkO_as!9)X`YNLNPQZ[Z!o$q=$3o?^$-(e5T-rwv.hlnPl:*XV=l:3.`t]`YPXVPAL@ld<YXkavrttr2i9$<MXk@X8t8MLCLa4#dgGb??gFZ^u!p@N-awgICjA&!+jA'vvTW]I&LZg0kn(JB4]#A!?]+#3[#275BN%*9]nlsVgXZ!]uOYXSoOYVn<2#?l!%`BC8Znb/D[+>C'V;;V(L&`Vd"
        else (if block < 89 then
         "bX%5lg!ha-X:w)rp_sXOd34[Yo0&1U`:6@Udd;wR!sc@k&0f2''B4ZmP:GA*rA=/8Vm^lOt2h-_f.%6v`rQmUf5b<X39Hp@mmOJ4O<ZC_RfI3WTNT(M2?'h'%JJCuQm*1mQkT&f#1gS^_V-t9qTKf/#P+FwW%-<#m8?6als#k!a^)9qK>[ppff/MPnCp8Kf0C7(#NCO.'a*_L'&s*9',owrW%,I(XZ!]@58r]L')&Z_K.=[eLGfaHOYtAR52*UW'^PJh'dPNf'&)^tgI?Innlrp9nlrW45pQ48',m^/e4*TXNra_^e6njJ2AT$OcXT8)1ZkQ`MsKLJcIAShpg'+Dt!qZ9X:,_6T!cBXsB/1E[OS5k+RYGt$6IACYItH^YN6J`ljE?RL2k<Ldork-1D9Hw%g3oQt4KKnSe?!wbZl=M[4UJ:X#@pw8#APVi=2/u#TCg>o'W.(NjRbct3ZH(!r'PHkXGm/Rm0FR#fooqTEw6vWR9g^f$U7vp#`NdoGNepkwwrVcs1hboMTt^V_wfldpTP;.N6-,g<j@SLKkE6K/1tN2:gjUO1Midt8t!wa)l1)^/>j>P;:AqnPXYQtgVe;Ts6<ng<_;K#9rCeZnhuIt!'E%_cLZreP9PGmoS/H`U]c0d:*Q[]1F$!1;_M*diJf0_edO`q]Pw4LZSgKb@:_#!SRnXf&b/GQ08`Zh$K4,h_D@]lRe8H](9nN@&dNdVsoI'S/;V`WD1UQO#PS#ZSne)mI9:Nju[8'gBcZVb(+p'3j[psKGnVUO`s%W9*3[/mm?fVbvHK^hFKrTaA4h_cVp+6r[jruKgIHt4:_Gp&_&9_LZ5$gq[EotS&q1?Zg6t)O4v:us):8@*u$wF&whm2(E/1o',L1&_Y(_MljjZd^<2[uVY1DZdh]1ohYRaKrqdCdLXw+=u#r,%,g5nCPMn/bN3E_:iDET0_X512ZU(]5WVQ`)hb_P^nPVB7iZX,qNveO?iniAuMwoGw],`n1#7@ODo0vlJma-wCqV<U^k<PWnYpkVkjBYJW`rQ@bTi(90_VrDYo)aqihYTFvhO4ni('9(Rb-io[!S/L)O;cs%qUIIjX/nvM?.S:)MnMl.O;'#:c=KG9-5sNP'<8^[S#c4*in!9cMFG1m.gRRaMmNq5mkDB,Zfe>QPuqv?[lZtb/a,kiktftn]j0(/!Kp:-LTCe[Rla:Y8Kv#ZO2(f,aaA&w2%ot8',HaaqUsR5QS-)QT>1X7Yd%n$n/-</S/DhMSd9*EqI!`v^f%7QX$?C$.3>V`$huGE"
         else "*6vvdmm54XX01:D$-pLC`CXpwX$=QR$PJqocSDg[W&aYUqGq&49tXS=t5Pb^r#i)=bEZM2!X<V=t5,O[W)qWit/!5Z#m=E)$j6=L%g4!'gE2dgN'v1P.-fs4cNK>nmM1P<jZ*%(_tIH@pXinn])n$4b1r$t_Ve>5!KLJ6ZnXrKh%5C*jp114Yo*^bisLOhb5=NdlI6$R#27^%&`=]+Si%2Fec=m`qrcn_]+GtQ#3u>8hXZTAg(gF$l;`8eXXi'5m_d9>W%57rYs/@&XQ0KRsB86,+g<v6$4e*V$*)`c#PRB6#7AY_#iI?-#LaB8j$!hOq`+JN^'QLNX3eq.+S*:o$JMw#'*>&_'$?OWdRHgI+i#P/$kvUV$4>unPqcYgr_eFKX!:LrX!:pqR0Ed8]+5vNYI5M2Wm>V+tjem'K=LV@L`wK]L_NAA#--c!jwgZULGe$>k2M5,kkXi2lISG`[p'BrW@-e=`C<kI%1:l?$-)8Q%h!2oolG5(1_740K$NqBLTUl!/`Z-c#Ss$i$g]!dZ6w<8it;BBY/qnrLWq%oSB1w!QS6l4e57t&_WdmFYh3`,e.Y(,g<<O4#ip#<pB#e&rvdbLb1M.$lJ,eq!MV3;__IP*]-C#3_`X:7pAwA8gDj&_!nV*1'-dkAVq=Gj#3,Tp'&)h:'&&75_[?V*b:kbnpGu%k_Zm[;u6ur#MEg%ka]Q'lgGXhsjPX8#ioRLH#PtlgnkZdfdOq>cVA.hMVt_GX#26R*'*=Trcr$auc8:F,Pk6CHrvt8db:k(cL`J8P!r']T$kvRai_?foa%:Q1lV:%+aA7*(Z/GciOm-d7j>N9q`9qUc_U2QB#25PeqT;J$q`)Nn#Nl_N(>>*qqT^t/f#>(eWW:(Qrp[cWcJ!AWh_!3$XT.^EcNA7XcRgLM#L7m=)U@X?gIZ[MY:'8d%FX5qf'SURTcIe;LG#u/j$e[3WmuMcS(wF&Mp56E]#HincO_f6!R>O;$3pJNKIb_=$.:_<U*9X_OLhv8gH$/2_S_$E^Ewd%g?^jb#57[;TuUQDU:@[kLY03iYq[p%e)6+iQ2STSgC-vv#daqlq*[grfh_OjgcOUslS+1$^e2Df_[%1Jt8qXr#26QR')(5PQn`[7kXfLcKb7fFXhoVOTD<K3Q/Qir`@`.2mOO-CQf-<?Tbr:V_X$WbaY8RKA/;s=$JNvJ#J/Vc`w$(F!tVlAZR;:SqX^GNkj6[AKDP5[ShVJYcVJ]*k7jaXhs^4BLW#`h!hX!2j$dCUSw8F`W4CV8j#fN!#K$Nd")))
      else (if block < 93 then
       (if block < 91 then
        "mBB0/qGJ2oi;MrMkm5Beiq;>.!k6&De4'V_M<fHaX3^'FgDl5#X1b;[@&icteOCkeN[8;wOLjbmLZFk&#.E,ucTGb$@B/MH^7f,FRMd;Uc1n3lTVjM&`U[-h_[U2<PRwUDirY!agB'%st7<Gn#p^,NN%;_Dt4.@Y`<L&8pC^nW_[&KE#-+TcS;G2mt;iIlh?8hMQhY3otrnZK!S1i(gI=cvMDKqta!)rNoummuV5br)N<eKWqW!T^N<@3Sb1._#pHk>tVtMnu!sduJ%_tclq`&YQ!p?RG_bOn=``n+kqGKc0sUqEZo^Cfc_TELBD>N6>'>!55&a0rc&d/L7`C;;>^b!Yj_]+?Ua#l&iAaC(.b8k:C].QcCVwotY#.k'dkXI:kPja)8W4WZJn+J*gqX7nb#6L%N',nRiU6=%HR-!MPa3I*3qUL,&#6(&=gI;KtKK?@iK0$u$`E>4G8+u_a!t/bI$22u5cQ,dB!o)6XXXTXlktR6JpF6q>rm>m:g=fhP_]GDsL]U/8LWutt(vD[*#kUEW#lFfl$0n5Xf1(%_L'f$g_pQIR_WX8HhVB5]!tVkQ[O7UVZJ#?Lj?8awQ56MVj#iLb#kRw%q++)iMaTAKN@ihdN%OP3c:g+0fL_@ao%g%aXVos-lLlYH]+r0:e,,E%fcm[-LV(J;#3u%Is%#`_bZ>[1jA@@iq_%'(cm5tCgC.5g#3v's&`a0S&gQj(')(p/%dWK^(w]h,)8cCC`(32<O6HjXl3jB1eVIffc52>dh9).hneq[gqVwQb,/2qA#olil#O7$9%'&bD[O71`'XnTtk51LcY;EdZZ721;V(%)B(!TKT]&!UmQmZ4^!VSrtQAb8;XL`vVZjUQvtYGua(:L:%%2PSq%/R?b#5X6Ib5GE#gEE/Wgc4p?f)i2*`V,O_TueEZdn,!M#db'-o120<a&[VsTIl^K[l3.GqXTAIo`kapS)O]Ss<3AiVb7wDhG5#ltuTK=kQw$-N6[A9^AiL'lI6b;QaNIwc1wb$qd7__(?1QmYMn#SX408sQIFA<b:!7o_U(h<hY<i:^s`M#^?(rrQmQPLlB31Cgev3pkYdu>$6GJj'GdR<MmwN%flN7-_FZVia^qkNOSK+wh)(%MO2R`Edj&JQO0Z[N!VT!q$1=94cqhaSP2Z^=O!m0hTf3r?)RcPmf(#;KRQgt.($`7>#g=!c#O89Zt9ThScW(:7)[cqH#MQ#ie4+#5gH!TJt2VX.Zh/XsSN-EG('</Rrvwg(Q4tJmj'5a%btupGc:9cIg.+TQ"
        else (if block < 92 then
         "MO;q1Y:8ukk=QJ`nl=1lo1W;-gIF-Ff9$rYqF<^wq*vU(O=S-d*<r3kdlDjF#4f_rkFcv.,1a(8Lb^MN,3!U>';iA1$Gv#mk=.bSa]QWdq+#.+OXm+FMDO'2oG351XU3K1q_Ofi^C]W;S#6ugo>6p%tfvRlNAUS.X!CwC-2)sD[O[<Is]a47UGKjpXv!SgPp9`dbOqwmq!_&8L><:NqAa]tlPsXbX8!LaSG*GpW6tESpB!Ld^=Zm^X9/=n#3sg2'+0t+e4)0$o2:!9+U5FFN[u%ta&Z2Oa&YKa9+'B#(A>fhO=R.6V%Nq^fS^pCd5-W6jGQ$]9CB/Cf*.&GM:)]JM:Mu&UebXm,7:$j$)Ydsda*KnlHVKP]')Jr#9(7WYa#%sVC[PW$g]<W^=!Qh!T#LP$6H[`PqbgYLs08PfdvHEZNhb:tPjZ'Zj&+V#j>R7ZRb,bhFBaAt4.A][]s+=pG+g$K?Kv)#6'JW(][&4Xu.H!&c`v8p>ntrlTpUWVm[^M!gfs:&?=tQmnR[ab:pq4_:kwgs4CN5lT>q,!qWtQYJL2urs?ZogE1c*gC6TG!sa-YZ=DE$N&&'<N&%eWQE12jf.WAWZM,+8N;!(hlGfqlXr/K)f,/=w!t0,`m6u/da]P49aA4i#j]A+RZp4#l2#=me%dZ1B%gW$(%(bu:^I;!0WM^n8gvJXvg==$FRUbl>Tg:'K$d81M'B6<$YKWi+g@$jbp<TcjrVCq#Qc_n.f(LQE#.icBkXJEca<ZSId4_`oqWLd7](J&MW#E>5#5YD!nkZd`dl6Hor7)WOipsMpgAN]n_V-[2]+&S+#NF)''];Sjg<2lS_^V;:lN&*rg;Pv<_^hv+g;fk4qV;YK](KV&_U;vaPHCgHg>=LLQnC)G#5YD4T9Ak([m(u6[m'DZLGm[pL,QELYPSF<^%Wb7gA/wR[VkTv`E-2^Ma]TmMEB>F9,c,((?U]G(>dpMZerY*Sd9JjrYi93]SeN,mpF_QKK?qiK0$+;!X4ZN]?H4pR'Ge-lLTwvdDPTdNWf;qgEfV=#5];t#5]#T$.?_Ub7D=U`DoY)W[l<u+7?2p#R^Q>'$eqXYPg:UrY_QrlluYWdEINOSl];F^Jd^udbq8:lN&X+t<SX(h`+lRr+pN&oXduk*9sO]'I*.r$EBvv'H3*,X6:SG]Ag+0RRPaGqt^??pcO]`b4p60gBK:vpA6Ut!T$-i'C,+.f($G.`r#7L[^'YcV,OV4lk&<GjtdP3QJW5di]$IMitI*lf%%kI^XlF']/Ui2#3u#Q"
         else "Zi?-]i]$IU3?!/`YJgEVYN6]URM67caaC%E1YP(aq)bi8klUL<ctq'b*!%Vs%+=23#5Z4Q%eKod'<9POYOEFdYnhjmidJo9c;.TS`DTw-*Vrd2enhQK_`0>piV/8bnR=fMtY$+hk=JBak=JgkZp6k]lKtIe`Q)0?]))p;#1B$Me4*$<Q1P0qVHq.cfB.o+V]q$4OTZ3gNw##aP2HmLRVIq`_^ciEiF5gZ'<8^7YLkaO^;Y-Pa$>-u#O[;VnkeDFK0&5@$eP2OlJ=,[YR.6kg@W'ks8l5FgHB?>LX;MMX8/2DddUd(isl#)t9V4$QK/cUiW#=?)&g&:mlTt0S0a(Ce/+BZO'oX=4gX]T&_J#u&`<TOPdc&G^tJ<mW2h=5m3]+P[i',4p3I$Y%f>o?%kLOTPJ5%&hYao<NFVVh3ttI<'HWa7k4'`WO;bTFL]rfea&P9B+6sZ;YL,/ZRAqj2e&@S^^4.mnM)O`H*ZDpi&`<TJ&hE8I(vh3pf#j!(qQ3&`9-TJ['(1tp'Aie,)uqUeb/`GX_07Vvd8N&R;?lGe$*M6/O7M$acOe7sS7M9'641sv'DAJ>LU'))TB4ERlMJ,LKl%5%ZSJd5iDL9?.3didYM&,)ipRrutV2CTMIO6m2]M>:'*e4Q'*>4WQi(7oQZhHi46mg(]+JT2o&6V&bB&4tb:K13PV;[;%18$v#0*]M$4deG$-(^b%hs4>(&!tpnq+NoQRLM@sa-Vf&,M)%&hFIa`(2bq<;s?#!s=vj$0%]r#p:#0$PqfN%,UCl#Nm#pM(!%]YS.-Chs.5dlLBCdB_3l:&'Dv`geMO>WsN5BU9Ot6XJkv/ioQ/##Km8te4(mwdL`4DjQ9M%X1dIP@H-CifLB!Tku-#WRP2&0qd*gDp[b,lml&,0L^m$:#3+c8lUG<mN:wM7h3<>Ac:]Ug^I`_n^I]n@a@StncrbuKh]`-3Q1,3bM:jHwnT$qBt#.h]f2R=TM^j3La?l@7gDl`2_TKU8[qH$2[QN(#'D@2Bq[^IMW*^-Jo0e;$OXpYd_FA+<Mg@ncdRA#$X'O*9'DD:?'-?TZmns!_RPi&a%MD+n_G_W_s$hlZs$_4<s@$I^kXA3TsQYHF]w2MAmDc*RZm&v1TY1mmhNU%!*Wj?'lJ?@DpECC7g<s:IQg=R7La#gdYP%=b]*Y+([Bq,YrVicET^6:Yhv8S/gdhtSmmbY/ru8p*j!%-nkwl0efi#JRfhve6g.>SOr7n$IrZn]oYn:k0d41?Ci[L)Bpf?0f%hLfg#3reXcS6U%"))
       else (if block < 95 then
        (if block < 94 then
         "iuRk.j(NlbR53.n([AOplJZ@5]'E#OcPh<Pf(GK'gAQg4Y0R:fR_*)#h:.CmSgS+'TJb+O,j4P.$0ojI$3$,8$5WC)%K=Z&V'i*$tXb/cL,Jc5No4C;ZiCUWa#(H7n+j'.accFs&[%Nbf&<+0phAZ$+kvZLh`qI;eK0XOj_W;)*U:%'f*/'jS%^?Fk6.'Ao*C2Y_BY(b]F9YF^KXEmM(>]5)V4RRKH,Y(imNP/dc6#/ZhB!%`bs;,dSj$ZllYE&^)3-$T]_+jPlY[/j;X59M%A5mg?_'QQfhXaqWJ^v#3+cD&%]S]([ds=k/aenNmDY+`+W.n:]LOV$ihcAg-fMk,8-rKLb;CGQfn?YgCAJorpL/+g`Ph_d3O_dt!qt_lgNrJ]JuiHZQ'1St$No1+UX/0$/26(l:+(+ZlB,eg@1piVato3*$VbQg<V>2_a@ufb2n$mt3dN7!t/euS)L2!S/S0;!WmkZ(b@TclO5vFKBpWT#1E,*'@,<I_Y=a8YS[E!eVktP+n,q0'HW^9t1BECgg7@665$M1f(Hr,bP.-:n.Sh[Qe=kp!nV99&,NsI%g4>obXD]ORPi>Q4Sm[&Zf[],r)w6]^.pR$]Cr#[kOLUk_b8)/isO#cT=k3e#L_NC'+4R+LFT+Xi8b?knI1`(L(u3[r]0P^0D:Y2)Y1n4f)X$eTiEcYhdEOV0`4((lL2h*XB)Rf'H5!;btcVGMvt@veN/VGs#H!3mujq=9HnHeltM]W,QeO8YRw<aU`,3`Y;)wU0]2S.f,`seeU+wXX?mM'.2&kUYMl0kdjMTO])h/tmQ?a!oHTUGswQU_,MMU/`or<hf%nNbe64H8u.l'NS>[.H`I0Iet#&/@qZkHNtW@mXYVFMS8%vtk&_m8DT@'s+qX`C,ZZr-ro)>PE_DeD$heJZ5o$k&Hi`bvs7i3im&fbD5QjHbN!l)a>%idgtPHY)(Q1YXOPB*c`OZCr?8,hr&dgq6@_WtanZ^1's%H>,uK=i_$cucMl!Wm(P!t.CHfa.&bJa<`<^<;8!Wac!p5m,TYM$4FCO_mpi8(w7r):&5'k95rrt[CB6]i_rKU'r,%Nwh%OYd@mJiV/F[W2U<mXXEp>1%rJXrrb=!KhaS%t1hDSQsrGF!P0f0]+Tk9R4#g5&hDmZp?[O>`C(kh^;]_$_K&Z(0<TvM%_)lwgeP@QkY>^Z1Cj%4(':9bS+?)2mdN)H?N/S_t+hC&nljP*&Gk('b6XB1Wj#wYZHEr2WA=,_,0n-j#L`Ns]*`$qqTi_(#3N>W'#oAI"
         else "O_G4&4Ta8)(u/(0f)Lm0c>n(0P:u-a`vrG2b>W+iO!KGsU<Na;eQ@+K8#l?,YBd5Be3v*s'&(hp#nwB[gI=2MXos4Jip2pUb8`2`h_'3#gH&R/Zi@<(csM$Ll:uW=tPk:CgbJ8)u.l^DZDJ<:N;pS,rpgTugfoT_'HZ[)f(lg@d9]v-fhfcl4Kf&>&c:W'#9(A[#3tH!o(NkYb:m^S]/<@HX5krwra3$v*omP,$F]RO#3v$<$Q@]biwe!KdmKJKivqJDf,hjjp%O?P[.iQn^Dh/3gGs6nQj2o(hT@wY!m>6M&)-:HO=?FmOYX<92<pf4&,Pi6'dv9%(BV^vQd6HtgC+Y]iuaKw^DK'!QcBqm^CWNqs!q+'h26cp(Y6VvX6,_&cH;EeNAgT;+p[Qet/6@sk?W)=*R<)%LSct_UE9Wmr*)cEa%nS]Vvn+de,#;q]EXM(SAv6hWvVljmObZiTc.hpn+fTrQk)i=h_X;]#.j`>(B3MFoLD&ds&M;;s^.@i9@EUv_b[qF$ku1j&-fR)W%,Ij6OqHA(:M9@&dwhl(r/Vl((/7G(XfN.(Ug]W(&Eo='u,F^fNUft+s7:5d`rt81Ep=,nr^SS([h&c'sF(hFQQg0?.+sI%bq):YQ;6s_N/hh_UY<>dTw631uK<QN#sSqHM3ACZf,<pd)f</PBd;ak(dtI8d!j@S)`tZYREMEV]0N_gc=qvYBp.D,LZ2L&#wK9YMp1?lQ-3#rm0]v]L3X$!X<YTZld*4U1Lw^:aeM,dm<pDRk[!e9&erZ(@pU5t6_kMZ=1w&+n,r+a#(,/dn0&$i'_;H1!PK+ma*ksV@=@Wnr^lNqGh]:a]-2f4nr]jcO-M`ctq@A4pW*,f)LJBMI!<24od^,%eM>+]-2CXb3+33b7p,`!UbMsl`nD$h$&V`UhU#,K?%3e`#)#'cIuoN]0^9[PJ%POo++@Ma$?6M]MhPw*SSRc',q5?fLB/CZM+IlW!KTgRF:1Nb1C]#PMoLKguGggb;@@gE426>q[^-Ei>%L'l]Khw/'b;DL^/!@e5pf=hbTp<hF:Lq[&b<0^`UJ?]+-k`lNAsd#26v`'$C/'`C<:?`uIKdT<Q*cb4J-j_^GK%MVJIT^#:k+_]Sp.h/tTXQom2*RliY1RmAl'`Cr/W``q68*4lh[`_W[]PNDv/OQI*#fk^A^_+@f'c;.0+8Hw%Pdn$.YU[XC,lJ@-[L`:TYkZh!!,3%ZZivqGEZl4Pjh!Zj6dc&Qvf*w;^ZnXBAU`<lWj_Lfig.u#-*;ZaY%(aYc")
        else (if block < 96 then
         "'&(I5Xu%sqK[BrIMuuUOk9)nf@(N9Z',L.AhWgat#.kKMe4*/kS+HhjVX4p1R&:Y#6QWp3$c!CQ$fFcF$bMYGjV<daO#v!1)%*KYf%I4?<nJEQq`P('oCk0]L^Yb8!ir,S$0of%&A$K4qbEg`pfiFPbq/$crRZ&J_[sDKrbJTMmo$Zs_FY'_getM7[5O8gU`<kHRdG1fWmh#N^@4S_X3aNjTv%2sgYItWSP-qHUG7G/_?v'bs8,LJ^DNv2W*dr4i)jF:a%fq:.hkcw&*DFd&vuG+PKge]p?4pA!lM49Mu^L$nr):]8*^7.&ZUX<`C;lEbY_6n8)i*cgDajQQmLYg#4g>Sk=,e#kYX4HkYX4cqGKchK0&)'[5P,fZp3UhT<SP7_;:`mp4lB@8.(ji(_d2g(TRJQXu.0rPhK[Uj$X'Z8#Gdrt'a#X(b@HA#4@vo#6)b2#i!d(b9+LQ=Q56/Zl6$`]S?Yt<TZkkRQA7m'a,gB'@vACLTWcEQX[&*5PAXDGKuqriqbZhQ7'de6K3LoiUW8:g%1K#a:FT:W?iue_.PqR6K]+.)BP:wX6TgJb=!4`!KqgGdf'-2pi<Tj1@j=8K@3Wj]SAYp<:WYm:U3e,<S@Se5eEcZ=UtqL$fG(TjwUr@5.7@AS/RGSS-nM,PH>T,_F-uA_bmfS_FRDWbu:!HMDlCKbYi$Z,eso'].-lPb6JqPX5H!tkLPmm_Uu*)]^k:m`vn1Z#kSf8''fc'f,'n^L@v%]hH`l;*W#QI#ljj6a[B9vTcnqtrbgB2.d-k2$j7UM$mY0fL``,Hp)p9NltiJkkUrX!c@%F;4t'aQcNqVLR;:SmP@KPoN#E9'R9%P84s3pGg3v=8YTXs7NmM>-^^KIaR'wkrP!5HgKJj-)!O?_jmj@]5MC7Ws!X:^6pE53Fr_;/^q_o#[MDj]'q]cW^C?hdD$JMKE$GI>Xl3*BX^<V]KoR2/<4q(RodmDhBrm)[-r,WU,j%`UfnlM>/YN.G*Pn@vPKm#8@O?'usO#c/MV)b5%8_cc&lGbo:YOS#IYH^<$alMd/kaokim]sWg+QB@Q_]f-N[<)9L!X;YQq[&[_F6a,U#j`4hcC/UJ!W#34rw*8=F;k=3q[&oC[R%l[6)t-V_WJhHg44aVYT5nWd6pkl!P2Tdt7ZQn9-tWk*wt-&?n_IWW@$!Er_3C:7kj.+RO>n'mR3Aw4!+JjO=7[ok=(Qn2_s)gPqt3tkthjr4!=v!SLVQ4o1,>274WI8V_prGr_akG;(QvKV`$RZ'.mU/GV,RF"
         else "cr8dL.lXXUK.b;biCfwj1cWT%W%Zwe)`bsEMD2]%o1ci@8ilNLXYJEg!YrViAMTK1bYNKL.5OnaJMXMliD?05=>Z:)gfkI+;Dk=pc;K,Z3Av!CYVuH(*B-l[KK$/!k>]&B:dO%l[mEV;*'$o_O#c-Dt>j2*G<2Zhi)cn/3^i1FVE<[&+?W[mN'+nCraQg)E^q*bgggI+3'M+HUH[9w#tU(4>tF?=b$9&a,=#*sNBl0In6Mba<'dkAhHmmOCI5I%#=D?]RR>u*/ktoVb$h#&84AY7l=.='H:GlK(f8%1X%2`V77a82gLZ^P=@p>do4G<1GuPYG#>7gjQV5f+)GFO;UfL&Q3`bq!a(hD76s&P<dVG3T@8E]!lYN_0F&9,Cp2.SOKMgWj$;t^'Sm4KM/mQqt]PsN4:/nE^h/T>%CgRZDl>jX0@9/o(idCi)>??onfmW>g93?kS`-$YD/n2epW*.ob'k=(8NEXV:%U2Y:L0M&qpjt(YC0[HBk'<k>BO.TJk'F$CD-kDWqh5bgEF5i[mtM;UCLF)RnqRPVBORZLn:%JXE+6(er-vF!I:Ke%sb[q&CLk#PiIRO?;Iuj(ac#*d2fHsEUi87t&8+UQIV63/t(FK4JS;^7qi;X*HuhE:!`qDEO(w'`)Jap)Y]WsR5AZ'rb``Q1=)F@Ifov.D=Dk4Ces,S:7sO'(b)D9-7sX0+d>b;<<,o%Fgm@tU<dX7Hc&[a46vwTw[WCla0Q_vTTQJc4%t:3eHZdvL$[,-kLN_C[t*$GOG'C';m$+P)A9b]rhNbNb=*^ON^Qstt-@/bEMhE'gpn8'<?@/)mfU.kZ;1*rIb*es@07@#WP'u0!r0l;WF+1KMpn]WLFFUHJo:2nACOj%4e!)4R07e]kVLe6R$%c'mEIt_;cqEEB")))))))

def packet : Packet := ⟨page, 74450, 98209, 0x26252821a09f130a0c9d9c0b1a9b0908990f9803140596460795940497939a922b9127901d8f1b208e8d9e8c241c8a2c22231f1e888789868b852a29832d84828117, 0x806020f078c8d8b8a0e0c0b0403888789860d0a0509848382018581, 0xa088b04090b00898a880605860387850c07028301828481, 0xb0c05040a8a8b8909088702888607010306848382008581⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P20

namespace W402.LongestPath.Stream.P21

private def page (block : Nat) : String :=
  (if block < 41 then
   (if block < 20 then
    (if block < 10 then
     (if block < 5 then
      (if block < 2 then
       (if block < 1 then
        "q`rah]h6lh)hB5_O9DpwUE!8@AIX)(n_p9TP3$lWWw7./h0'2Ghv/%O.UwGrtI^<sa]5Yt2LimjP7;v:@En3?t;eb@P9m:/>l:,R4V1iap)**o^<w+JCc`pp2S7J?:0<k'FI*j]CZa+F8pjKJ2i>^$4`%!>^5Vkr#L0rA'Ml/CWMAa.06O#ch,]1'U#IQ9Nj5WLS64_Q=NGd3J8qLvt&9,1a[Wn;_HE5S9Tv@0e4[kMkuU_bs*Se&TpN7+0]Z=7kuF5?6PTbF-&U.K%bvbPSTU^$5F0gp<R:4*<<R@Sd'^4K0)Co>F7%a$XI7UH&#.,s;U6bW^eHIgD!v;;mI@X4hAUtrR0v2N8Q8?qA]1o=I1qHk4_Aff?e_b?Ss(e]n;S>)?$Mpj<DUvu@#?LblwEtM>uL=k.iVIFga]I(1W[_TO_sbIUAoRW.GG$GR;E=R5q4%ag3Dc^+a37gPf+/,1!/OGS;>>Yf]%Zi9X%^W@bs9W+.kG,UHL/E-wr=]'WZ*U9=5bRb*[QBcPE_YCf?=][.7&LO9l+7'e#Q/<-7P_lRk$sXST6G_Tr-U0vQS#VY'f]+2PJU5.$;hU/_UCmr.tp_6U%/(WWLH+I^W@0Al1PT<jX5^jY00mAJROYbLb1G72v^l4pB0lnn=%nhVBaO)DJlTdSKT/l$E*^:3i^Ge!>C++27H^g+Bt5ID^4+tdA;<dsB.8v2D*c$:2h<&(O[Z<5[HB*!_s4HCOt:PWKtXVQW*'i1E]fj;2n;fd0'p?R+>_WUngASMBW!v3K^?&o=U8PJU>Ck$NK$vQ,wKEcUtAf[%)suW9B'OLC<6_Dt8nu:^3Eko'vo(wN)H5q*K1Bj6_!e!doHA7tO,e7-:FK@W`]mR.k]*RHt)Pr`S#L>Iq;7U'uV/:.g0dZK2b3'm<jLSC>#`Y3ENDV!MNL*H;NYG`5n?seoY3V*grXI71m0Krr_iW?CCg]sEAc?FR>).wZGSK+g?>N8Z(ap3h*<'hUWB,3]N=-NEC.1(r`+g2@&mA+%3EaX!,n1:MR`rP.OoJ9F^r3F%,?5i[TBU:#*R$TMP^,EBXnrfP<k%8oEjBrSTOB>)PWc2mYCB#e9RM6s=P2lMIA5AGkH#(u%I(-GP^vlWco6Jj=266CRcd7%o76Vi9mm@2q>lF8_RG8Bs;^T]HLVMcY-f)CT0($NlW&Adj3>p'suLe9RfpN!Z&c27R1s)#>6C5mP*rw@(:,rT-?W'A/q3jnYm`rvF(r1mOV!.U4#G8t8CgFe-t#CIbkYJ,YlbwUWsT:V"
        else "^(FIn]m95!;_oM-q&o!t4iJd%:lIwU)PcED(D.I8jD#nF8tShgF2`2CZ6)4K[:*shj4QmdLR.[1Un'<pG*`#Q'>7nJ$?<F7C&O>W(6JC6msMDCB(@tfq04!!*$ga1gGHE'rSM4(u,RwmIhsB4Wa`drIjF*]aBVNo6Hce?-/Q/BF-[vSGOp6N;*:aOmm-U#JIY[<:9d7grSed_:-$DR39q!qC%=CWc:F;%S<b1Wf7,9DQn<Ho*X:Uq%^=;N=5VaPaJltRg*.T:J8]K:f8T1t5SG?leM]B.<^LMD<,oee^I9Ew=#'(^A9<j&-KT_b!3c0/Wd:/oTC't^J.90GXVU2.buW#Cr:_n2dWB4hT;)&DVq&*1Qru+g'vLC]gl@piAwkB5<VS^0eg&LAdJs3F1W[_TO_sbIZEh[<]+;oLBXckne]O+t3&?rqMRVWvLPn_p@P^m*Dj9NU)MpBE<Ug#vGst+ZX7M2jFn8IK>d;L.>3*i7Hk@YfZJb)NUk=8/,bo>;AZLKK)Oe&+cnAu]HC2aP?d?;un5krQAfg<ZpkAA)HO7Bkj9SfuGDI7eHDAN'UW6[HKLo/O&8qGDW4w>(eBn0l:<B@3P7d,S/]MneT>v#sZ.TBbM*(,!Pnp8Ie@OW4Pb?T-pGI!K5uc:MnL!ki(5=fbpp#FL$'8949#T%P`VcRvg)eB!jpN9DrH$Lg$gL%^l#5^q5j<W$RCD58bZN>=U+TSD,r8S'1gI?$#A(s'%CLX5dYab36]gds,4AD8Yrg&`JcXbs;aK_kY:%1/[g;9I:YlL*s`<V.e6et&qM&:E!L7ep?`*lRISuohp&WewgL,BPP[AB+(EVM^&!q^M1`mFZ!+$N;.YRcmK+?HJ1G2L#^'o5w9s;DKAK#tQ>-q]YNUHnH/F3'RmkuDL]_AIlO*^rE0(HRDp)Adr&3Hbmp;?P]@BdAuoY^?B8T#SU;RF*+TLck8k)mdR=lSldMw0_CpdV(.H:a5lm?@YvEOnrCLG?kYbZbS`-@3NjPSB=5B;VA(F13/.jjHJ9s2Wjskrr*-N`[]RA__I8Y)E=`IA3suk=`qWUXD4B$q,Q4It#!QbU_4W%;>JbA,f#$UB.2Qsl_8wW3X28j_Q'nV.&f3F*t;Q$4-GU/?rhRstB)mdOV4w=_&w+cU*RXqA*MY$ErDSKs`,u*%PcMq3XE6gX(_QX/OV#r+6,T-JDV+p;L'D,)8%C_+4*/5EMM14#GAw;23mg.p:Ud,K5e&.$a@Bl2Qp-n:eB9M.rYnPm#Z!mC.PTs%hj$s4/kI")
       else (if block < 3 then
        "ar8Pi]e=B$D)SoG$c_;6`Hr/d$ZW=sL<5m@0q0X'N6?J@2LG:vUF#@ekoQbgp>!ukq`vILjA]b(MS&,[QD=*K>7_##u2CT8W7.iaYM2NSJ,=^<WwRZ345O0Hau7e]Xt6)Wu8a2fClr,K:^#UbWwRZ345-r^_LR!0+EWq&u8a2fb$>q)eb<&CHt'JuIDv7,$kc;Nd6A9nWd9iHsLgg7oi/uB]5C6!07HwhGM(,JRvMA7_MS=mh*:bKbFo48T`Ht#eLfU>Y3PS`aN$5LW'fgT9a2.vghA5iqeJ;*0vEs;eIC5cIJM'P/-UH)fk;jNkgr_nbq0?rf7NeQ2`l/6Q%HJC,>_e#A7cgJ-aFH::bwJ_OZZkP[l!M;R=;[$I,.qPU82wgq>F7jXrs;-A8QC&fSiO#O6Og&J3(35st`%k)8g[%.O!%uS-Un&Q[(MJ.E%G!4i1RZV=1sq!F],bWwRS<6wRP:!Z2A1tMd^]qW1>5JTS?raR)AI<weiU++RIk@i$3MQ8$#l@;>AgAnksX23u/h=JVP<u9*P!b$M#Z!pVJ)Y7PX<)lC@1a,3ZKtAB'A;_M,HMTTr1AK,m@_%5>AnA9k:'H2w8Y@Ogd@%!.[aKd0oqAEeKJnHFq4q>dnSNN&)ZvMqo91cEH@_nB]=)tv_42OVrJiR=3-R/Il;huCf71'hX)9N[K0Xp,W,KM<4Q1D6#AV4?`E?Bj!<,GO)6RCSQbN2]0jqrLJfmu.lr&_eFG]P81d(v2)tfJ!tfR&u&0Zv<0I!@e6cjE(t=WgpDN@!TFO^/>rZ-A_KaZ:SlNjQ85c-:0*h)&6k&SS6K5FWiq00gWFeFO>3Y.:OrYGO=kjlE_]Gqh?wI@;v)n.P2Xl,qO5;2s-am@V0@#1Q/1!..bV7gBIU3MO#9i=-uRUw&0:]gw0d<:(9>QAt4n+S)TB+Sb<Z,&71SD9Z<dl2I:<omO^!TVfKsrj2^'hA65K!U1qKPK1m@l6<Lq?Q[QB[?&pfGi4,#g&[Z5+b;a>GT.O-=/,7eE!2R=H,Eh[E(v![-k>!DCr-TRlDH*9VGAW@fXlsRCH`<C-elS+%CZRs;_M#EL&vua_2tKN-EG7OSrNDa^@)GMChc:W2]kXU6(M0kgRuN$02Cs!^m,e8'Y]k7ea@c:JuiFn)>?n&XA&O)<dXIlP!?tl87?JQD%Ac%XB5mY0`fh_-pNPq+GW35dPR#Lo6?NvO_8E4>[-HENgb1^E3sA+qX$,Dd#c?cspd>T0UH5nK#I]%bC)%4TK5_-lJ1U15)SmP%FG&X"
        else (if block < 4 then
         ".$#b+u9>(.fR!DBI#,Z*WZhNWq`vILh$W'=k?e+*ZegsBD<4QDu9Dot?%.'WfmvM2XX3vgO^*gFZ-?DnkI)3>TTq>gZR(Ywqv7]h?(L0!s<3*HR+SED-G.T`PtO#u9Zk4uu4v>F)Yt0pP8L$O+*+;$27;vT$mFo2Q^M1bu95>.<l$//UY.'K7^.#XY>NKp]RRUlYMNd:aq:.U6_lRH.X?50=QMZd4><scF58+,2Zj08Z/F_X?R0LH^!9v[L$lu_)=)@qVT'=@_ip9WHI2Eam*U,7mi`[DZ5MI&p.*ST<:*Cio`H_u[h*8`6dlU'IqZ.*QX:>^n]KBpIi1hTnICT!5fhK&kEl7_b21Y(qV.#1&N@Z%Cgp<m0N$8nh7/$BJ[GU%;_M,Z)X_pi4a)!Q0@@)!gpWts<weh1MTTr-AK,d)m@F%piFOf6eG2w!n1=ewYeX290[a/?I/R4!tC4uWqu-AT4)Ge$02_/^Y8[(Mu6#A-W3)?Yh>lr?fc#tdIf;D0VXE^/*FN:wqpFuI5[NGi1wW6p:5_,pY8WUKi/pSHsK;k%$81:[?(SF[CdeQAj1Q'/=e,&T=JV74[CN:htrZrp:2ZB_[!is&YMr%bq`vILjA]bUh&)rF4n=[34.aI_/.6P&lH+@Y&lRw_t*nQes#5mal=vT./=.YPD#9&EH$$A5XkujCT6:2[LR38FbK=#)BCg4@nA9kI-F$3+0'Hq!q`vILjA]b(MS%%`0>is8@CpPgIDv7(Vd44vO]-!=>M-&4*FP9.`B9u7B7.ijOZQSl?#R]5u+/%I.+BfaZCXJHRTMuthk<DXXX3vgO^*gFZPiR42Ngk:Xkup%u9S>7)8%#D_`&G`WnC`sp<_)P5Lj?GZME$%u+/%MR7(.(WAviqWnC`sp<_)P5LbjooVNdHZ-=Kf)6p[0eNo?-Q;>oN9uTjZl>(%bC9e(r1S_U`5p!%*1>8a3PQDMsDDNk9CB'@UQ,Q=^RQ.OfcqEB<kQLp3,,K%(bOQU6YpYag3M[[B3JWh(<v8b5;V3kdWsLg$Vp2C`r[?4cfR&1d<OQ#dZ1#%C9qp=OU<XM*JKLqB67CAg-m@Id`MjHWPkRlYQa.n/JUaZ$p!+5$5Jk_BOk2+LcjlY8=Wj15Xbt(Fu9S>7,62J.BZd6m>M-&:D,va>/K$F)WufhcmtQJ;oi/vR0Q?jTd9)kCjloNh3Mm]$b/o>(b)BW(/(0>&4bRa+/qeOO=Wj4*X`pG_.g',pKScC+OZ!vsWNg#u>_^GOqh<W+F:W!Dn5@lm5JUFr"
         else "RrGX;BN4$M&Oc*aStjKn@i/@:c-:0/oml@Q(w35J=1?+$7BQbV(oh-N.,iMK(md/8*srZ?&ZLl#$F/$WoCS-N1*gn.jSn-Pg>B72fM;iUK;S>3'GF6&&/wO)cG[:B$oS==[54(J3P)r7Y-'*AQa)_(3M0khZ(3pqE9ZRaV`#u-].%5@N*66XO!%5Y;?oSp5D2<i`am>YM,-H.Vn/KKcM5TNC!l<f+>^^ZK._OoeS0/@,;%MwFX<h.S00$1D%(h!9nVvn!tI1*@7KLJ@+ais,+)C&5AQB>^v2';D4*Elhc8gE@:j(G!7:o^*Q*vdXOo]?<qCiH:9:b('c18baH4@g!!)u`$>=HC%l#S#4V]l3_@WA1SK<W$9h%P-fut'`XW]E@fPM@gT.Oh)9<UF%rG83l=@UCwe:4h%N+#C+9kn/GN+#LX-lf9IX:6`hQJ/%H@25AR9aS#cZ5r/4kce3o2ZdCjW&#)+'uT(-5H_4/UtE?>N+#D!TZ[fBkf)TTdX)A-kMNYDN+#=LW9X2]($`l/%#]f0Lb)nbf_:Od'MW:>_kS;PQJ/&0?a!fqRYtQlX9UC_#c@Rv-lf#(RQ1H!K_0Ut_QvwICG$atcAguc'rCFF=-fH5_dh[`Mo-5<ifJ`1&vbgQgJ[9fMl_cO2No;b9aS$>Z!@Mv:c]V+(M(+1'IB8VCrqMl#1b%b%LoOcH+iqUm@a8^<`1fb>(O+QCmJ4]OiN#_lCL4#C?+u0J7JJukFXahEgKwS?KHJ%8-oN]S-eE(0'%IJCTD2PgH<Dk6(b0):a0euTk%vFG--p<6q?mW>M-3tJ<th1%LUJ&avaCU1NF^w^%o$/N+S,B&*e1Ala.+_CfQI_YwrKKZb.,)as>eJ1@%$bAw]X?)L1ORpr1-RM)gdA8te`SHNHsHo)Hmq-hoOS9DXZ)^kP,5A-b_-s0aRLs+:wLAk1GJ`B[TCpBG](^kRt2To?sL^SJ^aINQmr[Q#lomBJuhP-*?.[21=VML?ch>JU@/.Q>Xnn:6+o.EoCp8$s7Bjk>7E?];+:Y?&Y0//Qh&58.Hu^i<,G1b/`eEWc<`)J0jW0tF?Rg&O]afrcF[XD:>mtU3su':uF@.rW4kP%EOOfYXeD'vC+1!R2KhoHhgk]/r02r`Sih!&p8^rw/Prid.vuOt=3igL*Tm5+P6er1!7ol6YinpNPXchIQG)!<krSdBhoQsj8:G1;cT8N9^t+dZaO`qH)-v40`EBJ3(Y3OiRhk:OST0:mbw>59*^n[e@J3U71rfRnYV*NgMGvY!k.!")))
      else (if block < 7 then
       (if block < 6 then
        "GRktMRL!1oJ1bkasZ7'A=UFG=,'Zt(C(JCuV/&Sl[lHejdfwcXpd:l0<_YN+YMR+LI]#H9XW9ngg[F8Ygit&!Z7s`G/N]4u7!0:9)S1@l;UG8@r6u^s+=,kO?4Nbsk`Y77Nad<TO?N%@P(<HXh?n4*W]kUe+$8TCsXXq2C*E&n%2VrC+a(N./KW?b5@`w*Hcs55/&6J3!8dw=3/;[MXW,aloN)tg_S>dMZ3rE1JaAECT.O]JW`eSj!$8J(_Vwsq/wu!TG0J0grZeVa]wXWN9Hjr*=TXB$g$/(%iUp>5CU?=:?Q2Ksjpi$ml/QVKK_Tk%W/+a:[]G0=buf7L1W3oa?h/[0lc+MhD_=rs2'rcMSTT?)/qdZFZbG8<[Q[&k@Vucr/4sv3'XS?)1UNS'.?D@Ihru2ZAJMn;Ufcvo2IvG!;]*?7)2v)K)D^wQS)457>f)I=.!E]^^9p5Zg4fJ^7Ycrf..ER:<enbSmG.dj4E[W)gAJ*(B+:EZ=<HCmk:Ge]:9Z1@d+P6MtuG>+T_kQ2afow]iSq9*)*7#HS/I`An_8T2R/9'>8RCA4rS_twl_S>$Y??r0h:EOCHf>0)VpVg_?/WfW-Lv0k5l%swR(sMJFIwe0[;6P39,GYH1o4$Pp:25w0CmD[<F>4u(_w+s&XMw%Gb=<:Pe02sV,N?0BSd#:<:F%I@bs9W+.F/)5v_tf9wlY@VD.dL8[TOLb*[Q9$j2?XCf?=][.7&LO9l9j'e#Q/6w.kNlRk$sXTLp5_Tr/c0vQS#-M753Zcb075.$8gU/_UCmpGi`_6U%/(WWLH+I^W@/a4uNT<E@1^jY00mAJROYbL`[G5KkMsRSkN^U1iqINQmrVDq24mD,JYd0aI$oO$Qr@#/VU$Nt/^iSwgc(@LfwlFM?bS]TTX*F]_WJRnoE&^Y^E@!MuC1[VYkMkVr,H+r/ifq646-V?Y)mHCR+GK,Fcn0?N/`OmZ:([`^9PnR7g5+BBt_D5IN#Z(SOK=dYF6%!#dH7uU7rZUO`T:b$G4(O/G)Q#6k47S@T)O4nIaZu6q@`fd)j:o[(#Del$(Pf')t/[7b1?JrZZDw7!YvUan_f=cg#FuU&jg?os@ZjqgR8EGHO*=a$-hNcXtf?gUF?J*Ms)]du`t;TDHd,`T;ir++bM]Wp%M@*=o]a_TNgM48b]VI1OSP^'H%HA9'6)Npq`Oo[gRvJC,W+SOT>KlvX:t$h@$ZA?svT'=`('3=7+aO[D:4M3-w-(vT^,D8gHj6'^h?%LWRl^N,VjBDDa`f%p2ST("
        else "%H8O/&gMLm@)kJ<p+e-!NlW2*NCQNujgY6Y6(.VDV$1rG_RDFGs;lu9V!wT^cHrWVi+$1Y,)]1A;w@ZP7!9V_;R!0]A3V1ho)SfoTEbquStE43qLud(6:>SLDosXF;4A,PgOVql+KBUq1P?<q1_WMIYbp1Uf1HZ1oVnST8sr1fRO]PiL<:2P,V#sEa.E3YY/<flowZW1U:<8=l@3m'5,BFQkCL*@@/cHZ;4QF5_/I?e$kRFb:EAUZp;;oicl?.O6kr8:@Fn?l)t2>:_;-sQgHqQp8k&D4>,kllcN#&Hg)#FvHYkP9+br&3Q<uIXT#Rdp+WAK&XmW2w42r7?$kdZsN]wlA<3lCk@b1p(trZs$);MJE_Pmqp;L/<nk?e%(I!`9LWBO#XJ^+K<spd?#Zm$/o?b:_Kie^Ew<;QYHHYkbdXFMmM]kAq$c51@eD<4QDu9DotFp8)4]Eg&3m&^sJnifEjnB)NAQn;'WtfJ!tfR&t[-T7BH^weU9-8_on3t?-o3ZE#%=i>Z*m(f(_+DdHF[eC*Z;GKw;;9iic??c3&GBv-TH.M7h'$h@B/=PdJe@=BD4lv3irY70wb,7T2_fVRC]l^Du(!5<3.U]I!`TaF4LJ#4K9omWm4o*uQR.K%&,R5<]7KPR1%?:hl_g7S1@Mq7rp(;6aH@OvW@7='#e[H;d&P4]wP/Tkp+=-e[e8QkNJJu#'F?`2[LT+'n[`l[s@fX49Wj&r$eari>:^nPu&N@TGUJY5=Sb3,RU(dYJCf).K=C^>M5J6n`G-8[Q'Y119ptGNesI[^3u9Q^'qTv5l9h$)FBS,QLajf;3X[XhQ=S6%9*sT&PO^&+uIMMJsn50tvR84t1d0NpPie,,IQp6<aXqrT.&J;$98k$&v_o(<Jqbp&L:sc2<82&w'DEZP_0_3vL/_b586RCSQbS=?i,(2WMgq@#t7b=,Tli[p.>Pd7GGBvmveL3]oL>a_[LAU+wA51Q)tT^b&0Gr@e*6t03l_>Uq99jf2pk4sJ`%FH[c0E%j-%;Yo(/Yn!p*eh`hwXb'S_m.#T6:2[LR2l<lbO_,6(d'#_g>[p5P!!Orpbn?S-o7OGLS#>;phK+((3i2HNc'4#cY,e=5;Ev6ULl+_Z7/`H/KPtPkK$I)0%jtjW:,qY,!jlZ+X0DYU=^.:c/mmoN2WNHSNiXmGb<&'(X5'^eM*>1-b+^p:o<sZ$I6!<1J'ncj<vkD4&q:9!B0MgU8<,jg@(X84'L&ivj_O;?Kd.BOFf9MQr@k@MSO68utDw<i8.M50mU8")
       else (if block < 8 then
        ")!<TwXe3GDJ$W1;lO>D&n]1g=<#+NLLN/&4__q7i&[4thb>`pmHOfP<:i8a/g1v8OsTbt8:r;&9p($oaZ.eR2#1L:h%:XXi]!8i4Q?KwgCj+6.fW[(GO6Og&J3(35st`%lRC]<(0ZpmcqX)[+*)R&e3#]?!g=iG=)G`s7;mHo(Y>,'GK=4dkCp2k4FQQ5$%T8d>[Hlfp=]22u^b_CZMt]c;q>F9>gr.ljN*?ZK5/6O#:lvvQ+b<PoW9Ksa4TECZPb/uvCqYEc-C0bZmt+V`0/<<-Q%$2Cp6^v$LbE(m,ru)n1H'?f)Y3vgh<3N#Y9LHjk]#8sDnLg9r$4lr(S*AjBhP^F>[RIQTYbpXe2hXs1wSYLWminLVpCD*VJq38G=)/-u..84=%;.?/pa@sqV=csIf;bdiW#T'u8a2enH)WVk]SM*9+.aY+12_g.td5fLh]a8+aVj9n8rd:3c42o/.Yb>Vn'7;G]-qa'_E5qAc_v7YCBVWb1e+QjaVO1FMc'nZL88?X[GZH<vovMs>uVh9F<,[=#g;=;gbs'N8':-o@ns3SC%4;W.vbNu9Dot90BrDq$7=.dt=oLn1=ew_Ib?iYhP`jWPRd1%aIuO.?2&^P`B$eVQC6GQ:36,1d/jZX*)PYopORKd19!tXgil(?XHi2@_nB]=&)T17Hd_]W*GVitV5&mJR`!G4>>ir%<.vt0?.,[Z%;5k?&=UZ$_NZ)T9_iI^EoT(n[Ye_1+17!0?K?h,f&q,=A!]:LZaP_eo>UA)^wZOf&dh.Xe@Qo!FI`Vn$X&^q7UvH3i>jrri:h<rbem`^H0]q4Eoth5lI6;XS%gi4EPU-c%EUOX`lLAR;?'J`.'DCNC$=o=9I5XT8KV]PmL%,3i2YjnTl=w*Fsw3fp=t/0iu-9o7eh-^TMD:+58wnZH/wp]Jh`qDp*k=?!fgm]tO2D_pAb(I)+q4d?us^jCPP?=JV-^9w73Apri^)#>.<E'_GL[Q1vktR'vl$.-#I]b@!2u>df_@R<3rXmAoBa=ormpqT[Da*//,C1RY4D%k3;#Si!)'6,jn;<%B2hR4_OB%EvLb[#]Rej?Gb>HreQltT^aXZPg1-NOUORs06IZ+7[:F0McZ?=0#O+PXE`)hL1#XTDL0:pri^Q-EU;Dg7q/7=S6%9*sT&PO^&+uIMMJsn50tvR84t1d0NpTeOv1uTF@oFqhtL6'_MU&R3ZjY'R3'^6=8d[X:/E2EX8[WDuw/(3h^M2XQ&)^J<K5C5FD,m/4<.,jnR:c#L8jc`)TO4Wp?U'"
        else (if block < 9 then
         "41mb'8Li#B.X.-&9LuKD>>ULO5^;?,N@LikQvDXKu!X]wPEr4rBY*<A#hH!eYC^k'bvTT-g]H,$Uv9B;XmW4,?vXiI.kc)^41n.J?$<TYbLdKp$PV*U/QStqXqrT.&J;$98k$&v_o(<Jqbp&L:-+JTBSct<Dobs.OPoB:n1=ew_Ib@3YhP`k%'TuinTX&JXX3vgO^*gFZP`1Te/-tv;!4+<t`$%W*!Z[&8pUh]5^w,NKJd=3:YLs$p=pwVAcap:l;8aTgVG+hu91Zou._7UghSvQ]i`jqQw]]-UF#@ekrih#'%,V[:fRV.+*,p4Tw<WeaEpr-q#.&t7Z?K_q`vILjA]b(MS%2kJHuW=UOcs!l#$9[F[]XcK#;Mp^n#'FZBQvPD3`kcfX$T-hw7R6F3#mSdAXl!J^0_$Eeo$vqpfRA&vmwF9(S*s$VXF>/Jl;8-cI=NWwRZ[MD$a&aEmG0TMn=rf`Si@W#4C8AU0dCdwc1%M9gU0<weil(97#=-vjRIZea2-d+g_X;[l5=nifEjnBsrE6*sj/gMf_hIMMJss&Z8it1dEe8l<XCV)cSEga*P(HvmKG*>rn*JFgeq9a!g@J`&ec':+Ya07Hus[WvcX4O1qBFkZgI-XEo*`5ZZ09MpOQjSk`bIAt$7.54=h3S/D4R>ENmQ<`2mWW^qV,$'+aqmoEqjqcWCNQ_9RVm5)nk4e.FTmqDZcV`t&J(k.QL%o;.R)p>L';fd>i/[6=dwc/=.QRPZk?e3WFGKO[KY'/SP?aR'1r+IVmIEw;nb*W3sEcY2i5'g!u%&Rvmq?RA.<%m'Ug0>2J:o?B_U!v4jiTw?96lH6'FJgOGKGPkJ]9F&6RBh.4*=+*:YLrvd9,,O2LG:vUF#@ekoQbgeu+:gCd#nrnTZ,p-Mktkf1Zg2kb<5l6RBh[4)Zm9'_Dsi.'Y9MSC%4L;_M1CFH9mDDbS4<'P+#S7QY57qMUWK$9A/:k?e()I!B%X8KVQ&--MF5NPsPr6(d'#_g4Oc#0trGZ28Qu2U*fqn?m#FS/6dX$W9Gjd`Qj%,XRB^aS.O:ZZ?o)Xipw=t9S7s[K;U:WW<s<f?OX(,AK_$cPBa.m%,V;WJTZEVqf0L]`d&,?JlkYiSqFkfP,()$9^#=!=8BKcXl7.Q)8qQK)Z)Tb(pO86L>6dYUJIu.1]$H(J'^@gR`L([-$@EWQOJ%b*5[S+^RGv)9W$*av%wi>^9hegq<>%<MknKVa1)O[ecOuQsUXu@tU++oX0ZeqjSbtIHUu=?094w0QA<1nf@!7"
         else "cAlj2'1X$N.<:E+7m2bXKLXru;@BEsR[4)baf6gGfVR@w!n<fFrGZRnh6v8J;g/[4LkagU!s@w;<Mvg+`0F=H@$#6nN5g1D<nX^n3+,C.ISV-i>!(H:+!J5Ne[8XAX[pZbT_#s%;i2#Ll9ow.t(dm]UU<(Q(0Ha7`eU]b7h%oMN_Ke^@hZYA<O-c>&(VAegJcr<h5Ami_3YE3o6kKVF>NwgJ&0nG1%%GjOEdaTF?Bo&SU5D]?Gf%0!mIL%npa83U/WN*>3+('+g$?&4,mnTbh**wR-q'K68ud56C/UhoS2ga^<c?Ek?@EHVLDeT)`Kr_Qp.)mZ9hcf&K$c#::>t1UH2EFDt[vd^kcB%lE5LOAFNL.^U^[8o3cArBSYYfJ):qBmKE,tpU$99'lJ(RULAOm!e[NRMg0`AI6k[-MwIt03%*^tVQJrrMUP1/qwJ][I[c?Wm6&JPnG?sG1TK&.oQ,V>8o>IdKvdedFmCZ<MaXODR-nvA;dB]oXD-p36>eD*GrBH>r;R]aCd4'#-ih!QUeD@a_4JsVOfHB'lEDl76-C<>l>WR(+F=b/V&U-0P!O^YH8`?.PUZIYi6?(V+jskQd3_L,,1nS/XjV(YQ^.vRbb3=sVib5^)lPR+5`ABb['DiRJ$M5(9a%hu)lo%o9oH.GZ@9bB^LBUq*JO]a9fUeIt4CWM7d.'+grqvDS*IgO#grg9ffHP<O)jF`!g>+RX%Xu0_c/#oO,4OBlqITAJ2aldm/CAL#!b$1N<bJrP:@I%,2Q!pmsT&pHJZUr^JPw/&=XdP<!YKV`glCK,Qhnp7>cQe@*6+W3q5e9EZsvriDDD[o4`2,(oL+T`Ni-n)qOXFR%BOK8Yd+i+DdFPX;&#5Xm:n`(XNs6H<K&m0Sjmc4hMwB6.UqN4X9R@RW2*VVonh*Y&]MOF;UN.V:2ru]/LvOg=rM>47GoLlK*nML=.J$s-[>L75PVK-s]-1F.@e>DYVCC)$)Aw$$SD2a^sA9JKO2c[kV3MP.R62Xs0G'WDa?N5I1+kDgnREIF5q`7Se:ZNd7']M$RY?'`LVJDE//elDUL3q&c*DV7l0UBU?RM5)Wwo8)$!&h%]`9sJ.7^O5=SsZFO[]'bQ@HLZ)$L,lRpJ1/GoS@cj>A/T)Si6C3<nJEpv>iiLO9E<()TpKnRqU_-9>Hj9h/1/YZ`F,MQgQL]15C%m1(Rk6T<boaMTN:Hn`CB_:3J/#?_Xm<opS$vhJG%8tDY?n1Wd!)5h^:&R25$l]40df^21wSYipphT:^5G#!T3q*e"))))
     else (if block < 15 then
      (if block < 12 then
       (if block < 11 then
        "#qU3id(YsP+<Z1dQlS21,R5;p>qw8=9[[*ulOVelnA9kI-F$3+0'n3&q`vILjA]b(MS&Ucu91ZoG_jK!_`h]9q`vILjA]b(MS&UP8.5G8+=sDJUF#@eknQjwZh2XBgGQgJ?h5k^e;/=;ZMkhnll`hA=Tjwo^_OYhmNov^`S']KLk3&e`aDicKicC[ckiAs$/D[7M-7TOsv'CNCFT9#,#L>B=U^a,:OiQ$Hq@5^hVe-iqkIh][9bSm)7kwA%eM/[-H!8iY@*=Yd!($P=K5:@ei8dp5Ri7U[9h@5fc]4W0Zqa%qZYAC*(Z('cjV]cA-+(`I88(_.VF$In[-oUV_Kh?oPWk:^>*,LOhb9bDrJu.KIu:WPJ[VfCGE9`1Y7&6G13NDspd>9>wLhtrAF`vGl7i7.=6*-Ea?T:B:8)]^W_weCB_:3J/#?_Xm;vR>BffX;G;GcSqlZKMRo3a/=,KE<aA0q/]I[29O.K2=ian&>slrr$t^C>c$_E-_W=hc.r`sOear23,`_2563a*0OT9&ipKnNSicLX9CGBGe1Y7&52A(-MDp=-Xq`vILh+I]o'm0VT9K^vEClU7FYi]%9J^+K<spd>T0VYvGN]L=kgqhOrC(YY3@$A,.[0hK)VX%6`Tw<WeaEq96i<F53<'K,NnTX&JXX3vgO^*gFYsj5O06LA2_5Xdjt5@mUbEv3Tk)DO<O=]sq^^cWPa^tnLGYP:'C2YSoLbt&n*F+V;V241l6;uGs%DoNQ_&uOwE7_Tf[e%/Y(8LSX8UX3g/;h59=JVP<u9$_NVkB5rBA11gAd:1aY2Ebu=rvgBp+flg>-M43CXB9cc?s4>u(I&Y8jaau%W[mS0Lj=9@[VZaZR,&ukSO1LIUYcPBwmSu6RC<lI;KTPZFne*BSEPJo_Q;3T1^p'_BH74Gl&6fRu6;P2w25X1W6akm;_:Z4D6foE7XTYmI4CCu+P.Si,]wM+H'Yu9=ijfkDdJuJ[f9`UF#1)(9/?NN7dT7ZI2q0GN[YfbSDbeYpQ$>q!E:SXmW?/u9>(-mo&MS9AA!,/dNiG+B+j$S_m3ku9S>7)8%#CooMZ'[]!S?JIO7lXt6)Wu8a2fClr,J;;h@?m?;?4Y0srDY8[(Mu6#A,KTU%4Y5ie1GJEG(3/+9^u9NNK1-Fif1gQ#[=be$6n?vK@L0$Faql_pj&K(/jW-aw:WwRZ345tHLau7[YnTfp,q`vILjA]b(MS&7ZeX:30q`vILjA]bUh&)rE<mlXp>hrRk62cib@IAcitrLJ!BTk71pimsr"
        else "^]F?:PVM9Qu3V$dr%5dYiolu<-r-a?u9S>7)6m<Yhr_,pgHqQp8k&D4=n6[poD`^Gn1=ew_Ib?.&mJ4aY8[(Mu6#A-W3)?_9)4V_jW?fqY8XX]N@!TFO^/>rZB*RoMfY&!sLgg7oi/s%aqieN7p4KQs='6(qZ(GTFpTa$S/BsTe??Rv%9U9iS.C,shDnFJ`RpH3-%bv>N>X&R=uZfLsf>D]GU)-#YPWYlnw]>$J!bKs9h!VCrFR@qYUJIqdJ3(7hfc]]GMPYr&#VP%taC$]Y1,LMU]$@ceGX#%)KOegF!+YOEq:R+Pg?5acST?Ai_O#$7GftXmA,H-3tXeSYw]4ac:t!XJTB$bpo0nfd/F'G)QfqnG%Yr3I,!8l?m_7/<u7L[^qZDh1b[>S6!9,I7-4_]aL/NLU;e3J&]S.0eq?>ZsMC(%4PJgq1V&kBn_8Q8Etqapn4SJm,fn:rX[?jT4lAli,K)tWRM8-0WsSBTn!wna&bMt%oK(7!!?#K,at]!dewvBkPnt`ed4s.eiv]bU;X:9W*-IAvF;JJ62a8]9q9j[PiH'rYgF:dte<aF)TvN>Q!^?(O;9.T-F0S3;btnVDiI8dF6RjOHG8R*l(o-+@Xhp=@,qk;r@$6SJSjA>S7%hMNq_`^IssFD/X[wMOsK1Gi:<&*a*ESSD](qB#;]dGPcl`1H9GLG3ioJd'I852K2&]o38H-_X6=&6a]8$OpJ6u9$6.##biI+7TZ2r$j=@k!gI1b5OE9!@IF;tO#)U?A00#HAu^%C5`O8'_-^Cg>?ip'a21dMhQbwYi0j*WosmauXM-:VOHSU7D;qw`^]j8'`,p).BVF@<j1XY>GflUl;Z[oVuK8T=jgrJ2RSGX%3ILCdY,,(#Q)Lq>ZRmPsbTm<v;uR'BH@MYCJLRD6X0BF.A4*1,[,8'M9>2v1r:N#,BcXRD=$L*W;?0kq>59RnJg$@ls(rH4w8Md:YQLIUg*G.?>4]jMG1iAY,=lb^p3NPgU>q._O4p(;17dTi$beR:,W/&v(?G%8tHY?n1Wd!)5h^:&R25#<$;?>i2>muj(#21?6j]i>DRQH`J+!6H9k.+*'aKvtGw(FB!1EVTVm$kiIC#dV.H>M?7pILJbulc]<U8j3U4;'O'I3D)2v?s1@V5Z?qF:vC@HmO=Jj<I5Hf:V4`]GPQ]4jiWt_bd?qS#u'9PFFwU-JKBu0o`**!Tkr+6G]CZ-&]0/Gf[4:VO<$pVZk8HH[nb1=LNe-2D[frtG2+#n91d1L^Jo?nJJer+:KlgQRO0HI")
       else (if block < 13 then
        "/(AH$dtp%8OvfA2T1:@O@flbU`3@Qp=2n;rK-f%Q#eJQs$XdIsBAEv^%b;Um[$P+q)Hhj$0.$Mb4.BR!;:kQ%%:3%gn1=ew_Ib@tYhP`iQZ&$J8$'gk2!a=k1DbHN?>E!0^NjqcG(F[:U`knB>?15_%GcKc)oNY4P>J(eCeD.<;8OK/j!Lf/Psus@,L3,gPk9'WYY1vT=a.sL5@V`tP/$d+Gg;cupbo;lcsG((%T#7,o[NFsb,D'hqC=%iUBN[`bO^WX,&80RGb(kNNg6NDXPQS.qN@Po:pOB'qYGwL<0m=UUX)3!QnMe'KhI*#0@bu@k=Q3!L0=d=@D,f)Z9NO1'5-S5_0=tpXX3vgO^@^d>htS!@!,E:CM8S.]#VE0aB+9&,_Y]c3/+9^u9NNK'Bk5:KSiMA8mVnH>7jchW!JZ@>O'SAgm$@OM+nJu[e!G>Go]5d[Ff@VXmW4L42r7?$k^ilS<!muR8U*K1Ya90'[:!>MncE7D<4QDu9DotA>1#uE/4+^dij17WwRZ345-r^]n@k4eIP6kMUD&'fvE#rP8N'7HbB5l>$jX^S/Jn.Q`,lmcf%mi*A;>4E;H&M_m-.(TUg1eG0:&]'`PEn/*lP@68%iAo`nI`==SX;k0aCPVs<+Si@WQ1`I?`uZdTd$nT/>[fbLk)TG'$<nJqUb`7+-k-;,M*$,j$,4i/;pV:R0a=U&tau9HpUCleSIF4j,#0@FY9N^cm45SN0TMSn[b>df_@R<3rXmAZSZq7r8b:R;sWD%A7mXA00O:T1EMTmqDXLvCs]+%`0@F3fY%DEQJW'X8[J_!XD&iBUYr=WghhFClLU![oLCBShP':2mN0^9AJ`bP1^(Pm.w&Bvu0g3FL^h_)cf)sp't4(km+<9_;[0HYkD$Vg>wsZef3O%s?S0J`='OIDv7,$k^!&]@hBe>2ojU[`T*IgHqQp8k1@R>GGO)jR?&)n1=ew_Ib?.&mIt'd/<YWoVt[sdqCP[rPoNO]mM>B;;!uuIDv7,$kc;Nd4m]vtC4uWrPoP$AIE(`Mg>='q)=wY9Ht**^q9t9lR^_mOfJ;W+3BO;hE55YbEiktiB,]w?q^R8GsURT?$VQ)O2f2>T_fSoVZ@aM-bj(>5'KI(r>lLZq(Y1#Jh&ikVlBjri?3NXjiLj=h:85-c)?DKYiV/deDVstOgk!c-gbB9rL`7fW)Jr[XaOko.`5CU<Q.R_.g',pX%,9jaEmS4<^k2GT2R5sFG&%04@a6dF^w2r4FS`#=G<[(u9K+(GH$7fOius*gWdr-"
        else (if block < 14 then
         "Qbqu6Gofw<AtAp2]nMKg0M:?+u2CT62>@@0YC9QHbvuBG_HmeI@b1p(trZs#04M+!`c>40nQ,GMQ&^_gh>+WFW4JLHu8a2f&OuMWN]wmuGfhNagHqQp8k&D4=r&LD:^,9dsLgg7oi/sDDNPI_i,ZR+D?AS5ZME$%u+/%r?@I<]D9^c)nUA;7ffF[LdlAJXQNV=@dhBUpTEK>8BksRet?gVPn%4+P=q+5.d^'t6E:%JYkv12qI,g9V^=I2Xti5mp+*3c0?0Jo_-E/9>D<4QDu9Dot?%.'S!s]aJlI^GlTDO)]WwRZ345-r^_<E!ttC4uWrPoP$AIEG5VXL#>>I=3([crRt]mj&^>ArJ3u&'8EO^3mIZB*SVfFQ(I3/+3FT6:2[LR2l<lbcFU=Wj%7u7i7Rfal7&SFNI27U'6LXX3vgO^*gFZB*@qRf'VtnA9kI-F$3+/ltGL't1aKLjW='J/O.;4c(?hTD3_*c[Sl3Q=>)rbd2VL-qQ[?>.Rb,1F7Ar#7=viu!KJ,VgA+!B$V%v9S4P<66,HjX:OgP@0)NI'cwh'f;rOa,HJ2C.=buM@q00mh2XQrh-2b)j=qG<.SA,2Ll4Q&1K@[%5'Kse*AbLkgR4B4pp3V_(ofVb%eBiR[)PF@cZC/?KV=E#XWAUCH=M8op;&qcm&36JOum6ZH<6XBFw&-f9Z+@WK(I?wVK3S@Olf^KeI)e@sqY]Y/`uK@W9UC[&P1UO,-=^WaSPRn090R4lJ6M%+k#r_s+e;8CqgZRHEJIS<vMEVkp98w3?687-3nKp9k^omUHa;1oMd-PscEJqsh_brF4b67)GYH75J,/ufU,S[34kOmH1Z.N5$rV1XTIZr-HB(69hdXFlGK;8?Qoh9k=,q1dR[+PgF,%(:h[.c24R8]6c>SvV$/0<XR/P9&9G,aM/,m?/RWDG3UOiS3H,;k-XNhIf9%U$@G'vup#Ut1h&Cib]Q@@f'oW*_#i>*eh$2e?b2'1'Zu/,q9iO/_AP'G)82d^b'#USjoA/8BLUuGvSmQZMCN,HDfN!q,?QU<`SD5pit:F]W]A.n/o!SR:3qR%65S]/_lwavFh(1%GfKrMM?JP9?&Q`2nEupG(N:s-($eQ_>e:bcWkAW]NCd!c!HHf[MDukv3G2_&tPJ3g^]UI$@tYR88:.mrAsA:rcG,)`,,3RSr_4$7WjclJpVS)0[TG!JbT7E2_](ml4+AP>#l^pkO2tmbB^?$YnS9k*H5^e.Qfv5D+9T#!f/4Odvu9S'v+!Dn]L_ma_4:$YZ#fL8i"
         else "),w[!>h8`-`8'q;NgXaNp,0_pFv[QWV^*!:st`&;Y[FpS0df^21wSXg<G/5UX)4'M4h<GcKV`,H9w/]qX>Y4;u9P_C/^!hn7//b#)1OO[Ge2$/<QDCqrHW?Ss=%GN:2b9Yqb,s`'H2w/%V2]`.ITvonTX&JXX3vgO^*gFY^(QT;L-OFmG>N:fg:4UmO:nB_XFt0%(^Dc)!<AiWM=*H20f1]'dqB(WW@=gEF+X:VQiH#)5=Q7]SwI+5/A!/t.E]`4;PV06<sEK]XCDm6w`e(0ql2vc^n49^_r[YUY@6kKkX5en_T:GeC<#3(wXkVR$i`KaR%3:o^!dCN)<.'?M**da<XqMS5DAgo`!CPtAGL=s:JG4<YC]IRJ9)6sGSQEO3/B=:VvCA!tg(hQlG]XetL#ILbE('Md&/0d(+0,':u4NYc4wWi;pwVgfh2'jo?P/@)/vHgHqQp8jR!0);`WY?:T'7MAQ3+g))Zc21F^?q`vILjA]bfh&)rF[7&Sk0ZcZm_#e&-IF]B<$kY=bR+hUNo%=)D@Z<lMhjTvme+Q*9W/j>,u9>.0fQwNZf?'k4_(E5^WnC`sp<_)P5Lf]l*)ek:+]r.^0S7)[6;w$)-4fAN-vP,Cq&ivFC+W<[:<a,uVSrY-T7KMC,b+K$dCAoV+.)^eKPQcZ=;wa+Htkmr+i_o+Fk$V9()7iSCleda84A2=TuO^2n5ECk99:!<M:[W-Deu]MH#0e]_>/1WsZUZqD=H:1D<4?/W&V!CHuE?YB2tUV-El;f.*>Rp0)0Z0l!Ebit8.8X#/X1gqv[@ZFA-&/d9,,G'KM``E=WY9S/G?TIDv7,$kdZslhV/;>+.kWGqA&hQYn!idwc0rK-f0,Nd>S3qp^jC`KQX4Ys=.)Je^1f2el>9Q`Ps/u9@pnVk?p=V,VFsnW-kYTw<WeaEpr-q#2WMPVhX<n1=ew_Ib?.&mJSgS=YYh3Pr%W6bc+4n`[EWdHTUk?0FAf5aKk;?a.Y0Ng;8-]&UpenbS*:8uoPNr@MIoGsRoGor!CngLgM,p*)l_oXkw&_1$4$2Sd0JYKL?ku4eRHMeAo=#hu7/Gf>lN4S3CT;L/<nk?e%(I!TM+>ZA2UHt'JuIDv7,$kc;Nd5a64R]-W15^w,QLR2`8lc1Ca$AH_KWa_C0`KAh/tT^b#>G#3ve#,K,g;*^r2A[%^Z3o(1Eb]%FQ3Abc_NG]edJ7nd^,/p)4R[D0H?:SIff=P9N,:aT;,<sV18DnB/.BwL>L(_9:e^-IU(&Jcc(`>T=1%.Bc).VZ")))
      else (if block < 17 then
       (if block < 16 then
        "'j?;$jUEGtB1^!Wd8L]TJK-l^[B4=MFBBr(ghd'UrB#'gYwaFuu!O5l5J0OjW?Ahr?Ndl4k0`oUhsDE[hd1&w6`)9$]unNdIN*4(Epa1i#+!#5h[B=,mPu,Cc;eF_W6.kQ6b1`^IBrPJ(Q_$$!^+C]J<.Huan2j%/1?Or=Wg-nU2SR5u!rWkMcg.A8ihDA-2==bR8c^t2*^e0:u4r!R;3ki*S&RYG-CstPXgtnk?eDNlNGQ+`:NCZq>qLUiYXa1gVFQ_T6:2XKJ*BqKg!r_^TMMIR/4G5;&wp7n1=ewYVv-d0[a/?9]fBeY8[(Mu568s,R5<G>Lpu,`BCE.ajGV6@0IwnoViPmoDuNJo*c:gXaYl3H;H@ehqm@dYvtO<AIhAd)0/C.H?>Bkg9:rLZRme-PR([o,F:KJ?.dUPR=d00gVF]^>:io[u6c8haAkYk75Y]GS(e]+]Z>eSYCgp=Bf)0esnh,K_]q$KVZv<Lu9A%amq>:Z1FVPZLo7B!=Wj%7u7i7Rfal7,Amj_:Bb?CH1oV`M3GSc*.9#&dRwMZ8@b1p(tlH3C47Vh!#k[C-p=r=U5^w,QLR2`8lcPK'A-buIRkXVikf0fqnK'HR^Vw]wb5!H^_IbCSBePtuXMD%?gHqQp8k&D4>'Z-(O&GXwaBF<A%@8Q:W81c`&]Z^WoWS.tYirPZFM65?*YZ-JdCEYu('EDanc*MWDj2Tkm-^.!+:*KKVml6:.;83hfR#pFBS>pek7+^*WoC/cs/A*RXkQe?+:*KKZ)TsaNk0,IfY2EuS_m-uG-Cst^/K;o0jC3k9U';Y;L/<nk?e%(I!<6VR>ZR;dk`mbtT^aXZHovqg)#FvHYkP9+bq`GRD>),6VT`-Y8[(Mu6#A-W3)?H'h<R+22niNnk6-F4>a1(o^ho];0;cZBl5LV];Gm*:n==sr<32W_>oBhZD>/,kk:cj<wegJ7Md:fkbOW>N`pJgj=fY>ISu=/4o+?FA_IX^gHqQ?PN!rF$?!m?bLdcGJ;hQQqhtL6'_MU&R1Bwm0>CY=BJNS>sLgg7oi/s%aqj?7Xt6)Wu8a2fClr,=15X_(co:G<S_m3ku9S>7)8%#D]-8v9J^+K<spd?#Zm$Ll`:`k:IDv7,$kc;Nd5j>N>hWFb;_M1CFH9mDIWU3@@?A6O<weiU++RIk@J<6&,n.7#rPoNO^;HrvUMr'v!c5f^R>q*RnaNdO)Ya]/GqIOu;LsaejnYR#Ct<go4BXadD$-)sEuQP7%V',apYZ#Nb+l#<iHfeh;?KZ>S!8vA"
        else "*?6.`?1Rs^`PI/<`338XGP/[])M.:=RK%1M>olQIj5NL$/u=9bqnJ1^]t.?-]PjmCIjIsTpI)'3VVq%)kPJDnAtc%0hg[g.**KLEKGsJnn)vpt;1F`PA-aj[JC;n%[bB16Qv,d#IK2.8j!Ql].I^rr_O$[@5]jE^=0>OjCjr$OJUN?-d8]!7k0'6')%%E^O!5)XFbnMJ:Omm7sS`>ptnaRVe+=Cj8W1`%XmW4L?Z4IGu-Ua2?feZM^RA@6Y2;^Kcg=7R<@H!+QJY_kIDv7,$kc;Nd6Xu6e0Tou'et9tTjk/bK5U+/J^+K<tRg%r#4Zt![!ir*J?nApC0HQZUO?wt!qrimsI.?.u9S>7)cXE+bK=!1/-?iB.CAWKG;1X+MO:IhqhtL6'_MU&R-Y1Y0C/kk0jghId&@cH=S6%9*sT&PO^&+uIMMJsn50tvSoLDJLq<vps<cNhW9NEBtwSNgrP=SYAc31Df14?])3_$;=Wj%7u7i7S+6rY6DDfL#1mU)_3/+9^u9NNK0N($gcfUF`gHqQp8k&D4>0.`R.Cva+pW_=G91p^h<ks5*S=[uecgu6j.4F+(/^wIVfvq7;0qHM1D*v:WQwnd1R!`Hiu9Lb#fR$+kjCi@O>M--%aN03Hn)f.S[HH>@&]D'lIDv7%7;>DkL8p6w@,cIG[FKNk^.9112W%O`IDv7,$kc;Nd4G-o-8C<@'t*Hw-;AO5q`vILf%__SfR$-FjD`@_=q@OuBwmSu6RCSQbNK@UdiTE'd.%(iPQ]SClEgbsIg4d?P'1sZ8)P!;:JuJO4Cp7WH/[Z&R<5vrAE9!ksTlMq-wiH=r/R%e8$Y/B?#1NE-W_bM3fF+eESSBZPv(Rd-BT)BVK$M2a]Mb+d%7Bd%?,&WfUK+C4jRI:CidQX+,BEW%4K[]VaZP5[8w4.@$AaCRLr)ZMO*eV2+^TUJ^+K<spd>V0U#sjHUn62gOn[RVDbg.jTV^LAj&q?lEhsYoPYWufNGDEnifEjnB)NAQn;'WtfJ!tfR&Y<._lIW8UuN9sSg-u4iU)j@b1p(trZs$RG>%q_Nu*-h3iQF2XeiRc5eS^_%18n97k2YZL88?X[GZH<vovMs>uVh9F=P?2m`ap!p1fZgb0;->7_##u2CT8LtsG@Y]jP1,KN#ZX<X4f.:$e7%;!-.._2fUSA;3LqhtL6'_C7:DDfK`sX;N2Bpq)W<weiU++RIk@b[SEJ@:A+j%DSdaIbncES.&q2Ht8wnA9kI-F$3+0'd&uj/Of=)rnQoMY#An4C;ZS)s3do")
       else (if block < 18 then
        "9k2p*^jRYfA`^3UX6piZ3uX#nWh@DIQ-e'i<vR1+J5/W6=K[hDLURMskvr1jT2RY(+30bvDEZP]1#%fen@0Qw<s2d`7HD%%h?qrB'm1)W*34LKi;W#NXt6)Wu8a2fClr,?MfvDFZc9Q8Q('j.f_2'Y<weiU+,SKT%KOEaoA4f<ZME$%u+/%MR7(++pkq)R@)/vHgHqQp8k&D4=nm9a2M5WZEU5F@KS+1Z*8F91[,A6YBX2Ut007*fciYqQ5^NfOrm<V8.`52sLodMCfh`Y9N7dR')8#?+l9dEcm%7)Ja<&m&OLoO@IDv7,$kc;Nd5KR'ppr[qcj(`hqXS@Q4?j)vOvK3!ggqXTBD+=-BXf3K3.f#L$$5.8sYC3g,AllK+%`<=hAEO)[=aCPXq[C?gs?S?LSK*vLR03?q$8HEc.iEZGjNDhq`vILjA]bfh&)rFDimi1Dv5!,WwRZ345-r^]O7U9R3Y0TC<mp-S$jtQYDEc6)(p3B;3<5M4*u'FnA9kI-F)[eY@Oj5as$!_gVG+hu91Zo](:-8.?M;m<weiU++RIk@'5(C3tBGAO/76G'$DL_d4G&>b&W@0$V`:D@b1p(trZs#04M*WUN]^;Xt6)Wu8a2fClr,;a'65LNA$FPG'k(aUF#@ekoQbgp=r=U5^w,QLR2`8la?&nN5?q.`KAh/tT^b#>G#7&3/+9^u9NNK0N($hGX3-F(<.5'm5;I<WnC`sp<_)P5Lj?GZME$%u+/%MR7((v4]->Ro#M9Im[I1=dwB74!csA/oa_G>^LbO@N`>tJhv1(JZ=A(fh9&P2@MbXbV[5.-.S0Vg.T$As8u&YSNRO2dF]iaY4Lq9fe;_C2Maoi5?q@*I^Zfe>F!sXZahPtsPG`^o+ia!1TBS0?r.qPYP,6phJ%W.jjC)J+WvB@uBRT_>9P$hR=vbLC>/XTj<Bn,/eYmrC0^B1J*`2YHdn8G7nJLY[^Y@S9WBpL#bACMS/s<''s,hOuXv!GQ5wJsu+M!%tbn[U)B0jB2gX[oG1+i5TIvKaNQ;HjI7M_=+m1ZU8<FDCOE58:<<DQrKcHMW<ma5Ibaj;jwqKAr%VFL)I<TmBLCrv4Y].<Bmo?-OnQi$]j?9_LTOqjp<>7lfs;_MCdPk14(:)LtUH<KbqH))VS<f*VB6Td0KY8X4o5;<IWUF#@ekq8mwrM0u@oA!(^F61AF,<3Mk]Zi!?Fnd+'!o<33bM4d*/6hFQb<hl`8k(Zu=c<Di5U@fP:>*[om'`'ei(#qe1.]-ZZ(Ja4:db3-TdeXH"
        else (if block < 19 then
         "god[&BGP&kS(F)pQL*ib$7J;mWg1/!^i!w+dmZ1C+R-ktJ]%T*KEw)Z_Ib<C]fcus<OtdZAbnCM!#?I%866q$=6eivY8X6?5:nR#tT^b$>G#/N*N*MiVd6ZihBs^[gK,t*9)$;+,nIS$jZ$fjl5$)qPZWUR(3(.BteRHv89D5KB9*d&,BD(U+bVA>Fk^k0D.3a8u9Dot<bI`qN]wn[V8(YBTma`2k#Jsa8^q9hQ;D6K^Q2Fh/a5o:7]K%U>Ll&7ki*Sp0[9'bp,7*8&]#k1S1%+W.B><;HcsoNZ7a$!!dTbPr0K:MU0CwQ0Rs!mUF#@ekiSl!?[eEXFh2Y0J&H6/BGwiv^eRLgC]M`uiNT5qD2icm;4fS+3K6V[9?c[7C'A;MHeBtN)UOsJ3bUWbd,tCS]8FgmZM9dhp1'tkRQ,`3u4[Jj.avbWfd[3WD0S^@=T5B$T%)vQpI.u;mvDNl&Pa<SaEq!/q!mSw!a-ZXE!&/_0newFlH+@Y([(kDX*wQ)aN=]fR/6f%@3h;:7//d+UX)]1/ZNKr9rPpC`G]?.Kc1340.9<3Wg]lDTC9H8E8;bO:2RF$+g_vwNLBjGGW_tV*Q8TYMuADb&8S^[?aYt`Hmr?)l5*,<B`s$ijqaLboOdE./;C0KN#O)DsHU%i#?hGDFA:79t2Q;w+*l3RMwNV%S(dif8?mrTNL^K:HRu3b_JLwTWLm:0(FB%k+*lW_Nk0,IjJbj^qhtL6'_MU&R3+5:sLgg7oi/s%aqjaBWK.G(?mSp:_ne_bkn[bFZ6``.U_oHRG=jFd>MvZ;s2N_+KLu9Uk[O5Zhi=X%pw(WnR!`AHKb(c)gHqQp8jQZW/6LNA02^;^rI['dsHWEV#-](Xp<_+&5LhHi_Vn'[;L2:h!BGi0i@bjceeWo=oTdttd.%(iPQ]SDT/$_KLpPHA&Y9We?w1?Njtl&M+A%^uf8Ib[pg1$P4-3'rcr!W;HWXkOIV^-26'HN%*s3RlBtuR(eY3jTh3Pmo0?stap,7*8&]#kK^?<7?csA7R@vt;Ifw,jiewmv!(LdL-V8k^:6fKh,`E/(Xkl9+<jL&u-Ujn&^d1fGUXS4-U)dw:SQ.l10;sDkd&F!=?(S[rb<Pu4F1<Sn`M$dn+L/-_-KkN`0-Es7^pVc@4:rW6#.G&_#f9:=9UT]AM]mB*itA.]O!R?%=HYkK^0bQf.nN%1nk&4F.Qm)b'kfa!A-F%>K/uLs,=?]EjpRF.>pB1r#RpaT$)dwhhS7N0mD;S->qKh1>qIJqVnn-%ok?e8["
         else "D0SM)YCTeXh]n7aM(6@9W2Z3#l^`urm$F:)FEWd>qfM9pYaD?F*R3ZW$MNwJ>`4KBWs+u:bT/7Q;(/'!QP44P7g4Qr^@;6fn-*X:6bRLb*`lW)46R+SZa172WeHI%fPJ<pRrYk[Jk-5:Os:g_sH]7`$'ajs&_CA)aEqDpg@6n;Z4<je!oPi3;a8l_.kc)^45@(`_t$Q[;L/<nk?e%(I!h^PHb&mXPv:KIprblRcq5T8Msc[Ok+>JE?=,86^lac9HvpXY&8&o]A`_EsXMCvi/i&2$b<M>sR3N/raZY`faEm&'?cipOCc(F1o];+S5^w,QLR2`8lc1^PJ^+K<spd?#Zm$RR1U8g<H/UW;WnCNB,Z4D22QQOAG,gMo1^'%1(&d^fY+sg6q+YJ^A2_C;Qncg32k-*YH2-jcm?-=r]c#UdOov8w]U`Mm8980,SPcL_q.jmQVj:!s'!j>FB<o1C;,:Vu6d`)OY)^4RCa;@&kv!X++dN8)TQ?<E?`9>hT6Nke8A<!UW%#o/1b+`V+vCBjTW?mVG)sOp)^l`#C^8rfq5v,_(jggV<'07rb>B5I'A.nNYj%XOV(vahMRs3L]%4uwMo>t$@.w&qfI2#ed,R#CG.>3UMssvjA(e_bVCH.3RLP=&=!k-JiDrQs6=*m:'X!'@5LVWd23B:sg!=c82j(=uGDK1J3TooTFS`seNgw-VDSpG,'U?(2`SSC^Y:sJbgU6Fk<SuJ%AX-2$KNE2W&VtB1%F1%!9l>['1i3Nd.n+Vb4mIg+RYeTX4i_)Co63CTMqQ0gV4`)iALPMg!0,4OHwf'^Ul4At=EI'r$j*U9W;<WC4$@/0.ZB(3kV6h2R#<jB1]2hB_FelIi30ADA@mInSNB`oGOW.)o+fT@bP>=CSmE#]J,qUT$@+%7hkFb/V7t9Q+L3rk`L]su83Nvp562+Dc<dA3kT+'=Vg11kijn22d+Pk%D:4,OsW,Vqg`fZMqZoki#,[2>)?=gO@0K9Y]TWqArZNJA^/p>dT-4!:h4Ai@QfRb'CqT:+8jjp7h1t8-S-Ol5*gCBaE`>_0'`raL9hFs:!!GNtNOk76+H+0/XrXFX;0^'gD0f;9&A$M4<<8XD(eJ=W)@ImB2Jug`PT$Rp)G]In>j,NMemSaF<!Uo:?b8-`aH20m>SB1.n$Cwg3gpa2ARo5PSeTZnj7C>r!kA>`OuqNULH)C;FwNXe54B<j+3/ck?B,U=3?:ST$VPM5Qq?0]+gd+S/8^)t?^:*f'HFP0,urm1O8'9Cd]wtikVi8lVbdtE")))))
    else (if block < 30 then
     (if block < 25 then
      (if block < 22 then
       (if block < 21 then
        "I<p`S1(GiFfO/K5SS/DO2)=b/h>:(L#kd7fq=j@+/!:Dj'Yn$o8h!3_!E6GG('vi)HZm.S=/@=H^CR1$bd?sS2JuhR1s)F;O8'c,n7WRrZnulE<qo4-#Hm<jOo`?+dqvsY*6KDddqvsI*6KDe?B)Jl,V#t9fZTw3Oo`?+dqvrh:6F#5fQGF]0!1E<0nJaY8)DKdjI7UJlVj#-DnIfS;R)MYCd(a<D_(pl/v!cRVHSX;.>p1VfM^u=Q_LD@,V#t9fc'u8N9alKW0vEY$?2Vv4aL5eY3_GLUXj`cSS/=eMT^)Y^K-D4DBO#QdH.pJ'j'HSrELdMR-p9Pr/'3ISS/=eMT^**^P[KvNI+0-LO<O^<FRRZFDA((5O_$jVbdsQDRuD$5RLP+XEZ,IpjXi'0!1E)!MH#6<>CoX*12V>4F_GKpt!0[VbdtEI=$S@R3G.SN1,!A3=?V`F^i7Q/iU4ACNwVUnMM_-LH)i,;S7A7_Y03uVAEVeGantWbA+ctDqkYrekL^<-#SDTMQl++4)8?@Qq,1FdnEd7<DWtK^@)@_el@8Mg[gvI)g'.(QR>Br!Ne_T=dl.v$FHo!$T+muRl2YW,V#t9f_@ZYcTNuqtT#2T5U'hRojMg;&@aV&>Z<M%6s=lU/4>#>#u>9)(A5Y.FQmUmTJ@8*ddIp_75%4j!jaVUm:?K!$Jt$&#Lm-@YG>FNOtbfd=R9aapR@(9o?Bvtin1Zo?m+C8Q^TorVHSX@5kW2B.$v'nBB]cl9:_cr5'ZRiOT@J9llCNb%`IM*LbhY:ZOh*cNl`t'(cim16lka/&hfH:Cc@#t[L4Eo%9sKb*-p$cCd([:H_<1$V)XIOZN)f(6s>YV/6^jD4F8<@<9lnnL`S1QcwT7jPGiBKK@lD!lhsDs#4d84LH(L>#]Q7PbA#L9o3<_CQd$UQjqi6'fM_#Y`_oWj?^,8V2Eww3^OStI$VP-IlY;tW*6LA6C=hAe2JuhRC]&^)d]STR$w#,*761ME:%ikY,A&K9D8/^a&lJJ!G#*/6-<d'f^JW=?9ULHq!M3-8'R!T[dqvrn3rS&*iIkKcPGi<M!'D3urWrpXpOmUG2h>C2Om611j6.`p:(k?-8WO-T$J#;]Q-+GT47bX(2:46ESS/DK/jK,>j_,B*8PM'cK6i(?M0KO4^o3%eSS/DP8WO-^=P&j'=RK^(9B!2&oAO?rLH)i,:!tNWR+;GXs-89DKknYR2cAv.+UGKekOi?.%kw@;fA+C/:)F%S!G5K<94s<;-<d'fR5P;f*6KDeE!%mL"
        else "75'u4<[U5;Idsdg,n6!(2aI1D%`O;8>^/p=fM_&45Z.h]$m:G)fO/@LfrIsRcO&GU0t^4k9o:#P2Jwa[23^m2k43H..NH]7d#o,mPGnXCSS/D?l@6UFCc@>BDoT,6PGiPXmwRRB<XJjW@dfQ'gN'`,-tk&YEkQc'5A4#%c%I'LU^aJs6s%4Y%!9YNHl;-)'1@+8VbdtEI;`2JUo6m5kgX+XQdVfCbX/-.-c>*op1n`A94q%2X]6=T:HvWmb(BW0BtsVGpj*5+W,d&.mBesX$waue45Pd'hj-XG)m1RH7F1emQ*MNJo$:A):HAiK?0v=Af0kAWSS/=M^:?G=BtsVBF2P.t/bvdF7Yn`Sf0i3o5o?v<0nE1?[dwjw%8]CgX7h4n=F2ZL_F#.r=,o@GXoS/I?[4s[gPH-Z:!(]eP55=&7CvWd!^3^:/0pc#mD>8fc)nP>5o@VT!2m_m^Pvt-CIIhHhH?v=K7E3i)nlmQ;3+-[+B'Fs-po)tUC^`(MK.3_KpD-/g_=+'cU+h&P:I3JWJofV+e#@?9MEBHZZ+v?di(t@6+jD,TLhvI8_(k!<&L[SZr@%+GehsD!kCq;-r^DfnHYDC/;msj9/)fL!DVDuhqCP2#:MBNGDbkK1s)K*>%.K`V.MA+%#Z@dFFtWJ:3RJiYJoIFD9v;h28%W]RV3H8UKh=F:'t/Y.'$&ENA'F;1<O#qd[0(oa)2XB(,/.dl@</sSUX;ZhJ7H#?ahlYiqDU=%SrJN#Lm-JV4(F(5d@bZoOwd2gJ4Gr,3bE,,p!8pp@7SUG^7Lp%oYDPCd%-.MVi_Q!oU6iLwJccB8K;wD-)eXR-p=<i1eZ0GQY=O#Lm-JZ2br7bgDV^b_^r8A%Th]R0$cwk3TN6O4^lBZZ,?G)4%[!P(pCP4_2s!n1W/bd&Ef4JkUvEpeHR%=L*9.dqvL9PT;:A!+&t$%qLQaiN#jUfBv,c=:$*6;-X/7IO`Na!F6(]=s6Nj_Nq'1:F=AXUpbNbOn>@s(&W1&<dnC+.?=uM?ahldB-tAi=7iBr#2k[8fO(7tl9hBCHE`Ji%*EpOdqvL6`0[vjX4L$0d&i:B3$D?rFiqWp%:c#>IO`L>iql(H<nUiHaVVILX(O3,Z!`wtFBoJ.-'?l*%!b8t@E8MRPZLnY#!6:0PT;:W!+'?/$W.TWiUK0*-N5<j,;n!uoh4kMBO+KS/g<H^D(0[0m!iwCMv)&iJa,H92[dr5E2gLZM-gil*ph&,d'YE`)sHKHh=#ZJJR_&aoprIPiq&Mt^WXI$]sCUg")
       else (if block < 23 then
        "nK,M8m<.0mj;H83-<j9B;$Ub7gHMQ:o^h)GbKM8,1&>gBI1knMVNDTCK04ALCCf'HTKMrl4?jZOIU0:#6Nw`2_mRr%It)4>Y1ku>jLsaCK.DhpEkQcZGP0tZWD>D;HMrFtcB=9DoE/#7Osps/E?B@-!!>^1:_U`<2,$tKKF0Gc&I[dgl-hqr2LIN<rdKJd?,DXA[U=<;1kQ5LH,90GK@<9.tQPY_<L?#cjl^R62^YEK5j,sB0`@mQj64>d)(c=YdtTaq29!iq>+b]w4.&+&q9rtC]k]]'`8wM6h5)'B(43+eid$)3h;BG:@]/P3Qw][a$=9AVndP+'kbtpBN]L=ID%1E9hB8b'#_`$<!S=)osY@n$41n/>Ab$lWtS`YAsF-8.6RC>;+i,CvDUB4ed,4iM5?1;Y?leZmH=&[qg':Y7u8-+^4lP&fe[QVr9+PSJrXft&E)fl+93TA!R1,]%m<peW`TKs$k'Unwu!W+ZUM%GT<oml*N`pAlH<K'g+*[S(q;<DV:@o5[&6Hg5I*JJLeE8+fmsXVV&YD<>cslAo':+YEo=W42d/h:=`KAh/tT^b#>G#0t2JveOmIEw;nb*!t)0uvAHQW&-$?!otVrAvJJFNUjp<^Nk>Y3,,TUXd=3/+-qm8foqF%>Ie9>%knA;+=au9NNK+FVkp:h3;RS_m-uG-Cst^/K;o-ZNFGZemUFu6#A+Xs[9d.%NERm@<$XTHW1Ut<:jfb&S5#O_b3)>)fknDu>d-?eRvlcVSS:+a.wFrVvgIs#5mal3g&&bP2-5Du@'HnA9kI-F$3+0+`bJq`vILjA]b(MS&Oi=Wj%7u7i7Rfal6lYTf,)[@=oQCv_pi5p[:iEoqX<BnaNd=FKHNK-f0,N0s&bW%iS3[FM7?)3qa6/_b586RCSQb009G'%,w5]g[u&5^w,QLR3,B]?4<u2LG:vUF#@ekoQbgn?vOpM*Z'1XMe5*FUD-bZ/7SEg&S-eZR(Ywi#,)cVCNp=Z.&-8@kTuranF@uXt6)Wu8a2fClr,PH<nb+oi/p'I<*m=Tw<WeaEpr-q#Mw9SS7,<5cqs@?w;*P[Dgjt`Y(u!4a)6].(i.b-$&n=L`2YwtC4uWrPoP$AIEq?VY`4dI))segHqQp8k&D4>5`QL5o'i<qhtL6'_MU&R/Wms)rB5SZME$%u+/%MR7(-BTSGB#>7_##u2CT8:,OQlq!GsRE>/#gGm:O7h=!GoW46v>SCm+)asqc1>h&HPli3*'quYmpjbWwM+H(3dLkO0W9O=@H$[qGXJ4a,s"
        else (if block < 24 then
         "42NRX?%TGnbQo7w5p$7glnqeNWnCPOLog4-V`0sN'pT7v?%%bKjK1h%<weiU++RIk@Mt!bJ^+K<spd?#Zm$RUG1,qo<9W<P`'P.fn?=+caa3AutC4uWrPoP7]D)g@mt/;5gVG+hu91Zo](:-6)$LGw*##.Si$S7r+H6mll3g#XdXX)o^6g$Tpb&3ChS_kAO9KJ&J^+K<spd?#Zm$L;bcPQUItM^G)^D$9nHjO0?Ao'!@b1p(trZs#04M-9Bpq)W<weiU++RIk@C]7SWnC`sp<_)P5Ll&!ZME$%u+/%MR7(-XZR,&ukSO1KY/=K&dwc0rK-f0,Nd>S3a5SC>;;K^1p&45;GABf*U2X&m?%8>ECh$(DJ4N$C$?!wc?^]0+YhMb*s^$HOc$VI(gm$Zl$81BY0Q?jT/gjAlmNHojmNv'5-FG&8R.2u`U7q2?U9whlO_b3'>#9:mJX7CS0;O;KD<4QDu9DotJ`R/[>GGM4J,=^<WwRZ345-r^_fEG5tC4uWrPoP$AIE[-[X7lKUF#@ekoQbgpQOrTU`TgJ:u]ltIDv7,$kchZDDfKGeXV5V:f>O)X8*5Ca]D+G#h`77@b1p(tlZ?E4(dZd_OYV?R%mv)gFOG+g)#FvHYk$lD1,'6>LprVC`:KPLHw@aik%IKJ^+K<spd=[*eIRQjUMho)&jk)<G55;^[6Um;_M1CF/sq$r`v4,),a!,PlNaU?JSk1E41LQ5)dQeqhtL6'_-OWR/#9#02^SLp?D+RJ^+K<spd=^/qOt`kn.W#>Im_C'<_G/YPWemWwRZ34)3g*_OY>7LofBe=Wj%7u7i7Rfal6LZSs3oS>4&wYLt%m:#4:O3WgnM!Xl[:ABpWZDc1hg(.>T-1j;FS)d4QZ^hYbSlPXgMj&0.@q/-%LZQ$GHNF@XG``sdA-Hfp3e2M<H_$2Y4nK#$Yj>M+S%p1D=s<9gH-_0gTPIB$*hu_J,pD(es%Do(k1^o@,Yp2FGfp<80j)%X'c&K?/E>-f.pa^2@[R)`T:KO(IJJsXfGqBh#SS0s#.,kl%FVvUP&l/Akg8])m(NF6`Xm;u'9[6ejiu;*-DDWM&_6&r+s>JTEeiSDlXblP`-d,9!*JpUG@<YQT-cu%TTFbeMV:R'(LV0c`750g[>Av*sK,l%hXe%:0$?!o,2`0gEQwu0&*0[rc8A%Z39jBvPqu-AT4)Ge$0Kn-DaIXK*?RkP+V?oY%>u=-N?@K2;:7mCi;%qiR_fhwvhgkAN`QX!C97oAu++eVR?DkPc3s(6v2HsaAcgw,."
         else "-[#G0O^*gc1,,8TdAamd?BpS%Hc*e.u7i7Qq$r[NUi:YTFUD,oAv_AZR$P-n%buVhawNe'TJH=%.!Y-$*>D`FOtXE.IK]LJn];oaBqc=90neo2/GDX0:idlLgF]F2hNE?=QY467Mf#=N85#7G:@)T4Vd6Zg+!,HX!an&^8igQi8j0?ls#5mal3g%lbVb268=`h%Uw92HG4.r8;^lgZ$?!otW<jEMfwFhVpi`En!&.7:lBPawl>#$KlBKG?e[/%W4;^Ss.Y!I?OaN[05KJ?wV*qI:]?R@Ue<RRSd-wwD4]l`EX.'D@j.jb-9eN!tU_oHB(V3a7@9GI1t)4he9+FdKp<_)P>?,u@P_DK]QF.qopq=amT`,iUTiBpbUEf`i6%P!lGm,&#Cc`33@oJec#KlP/M(!_E:+'1]mNv'5-FG&4N^lT-7Mt:V4;^SAlZ/f@u2CT4NnGvloowAf^GN)+euq(,/aMg0!:R56><RZlZ4`ZH*7/)W.CGv`><o&tfLE2cF0nRQ?;mFO):$&9C15ACSgE/MHpfWikq_shR!]hg]&ZqVO%oOack3.[r+T5p8H;D^oa?4h%;9Gs4R0/%(F?8v`.a=UfR#pFF5WU^iO:G>0vI5ED8%aJWn>)G.k]Frmq=q1[=JOd0R&BXej%##-?%&Mkq)l1g]KO8jH.2l]W?43F55cL;9cGP>@c^(IWr6h)Lv83lX?q9=E5Q>ffi.[LK:&u/SIDRLR0QIq$9Kw8@N?ESb:/i,uXpoJ)`wp=E5[Lg(vVe(F?_kNd>hpjJbc@cJ8GA(3l?TLR2`9a1&IvOul2o>vBN-WB.>^Hg1HcW8j6&O[C^1G18Xa[@&iLHltAUDr/tvhNDp0N!6VdK!q=UG0M4P+o4RHPTM)X^qjou(kb(`:g8SM>DW]<jA]bfh,qsT0_.;!&l;.u[<TN=dqs-/O'7<ZM7T.`;t@3u%#:m`t<;mpVkHIp</C@CY*[3;G(5;HbLJ4j7LN9eFYp!<9Ns!PMHfXsam(]#s#5mal3fuG]0#FJN&_*bE_U_TpieM<JQ7wS-*UrgBPV&uBPcY6:KMwQ2uJ2cY-L968?M6wMKZphnOs$%.kFoiL<=NK<Hir!J:jV%X8OT6KuP3l:<U*Pc-u<_--[KOIfc&CE<G$-J,3Y5gZoGk<>VL:iVZj>*lD=8-F]B_aVuruD6rCVDg.n<4oua@1fP=lZrHW6JR`!G4;^ND^HI'nD..:+('2%AXc_7_t<;mpVkHIppVJ&Cm-.GCRb.E+.S9+hD/PV6rig*^pdCBK")))
      else (if block < 27 then
       (if block < 26 then
        "5P%g>4Bmb2<U1KLtrZsP_!7)b.Y!s'`JZ8[dqs-/O*W0pNNS``Q;9WL/Y.:;Xbk&2<+Y8)g0_er-+SaXgi.2Pn33jeln/cTPK`p]s30hW!_oThtBT%3P!<67%n_0I=.%QHX<eAYpb4Xum9o'g5HraK_7ZZU#qgR.@p24O;5fW_RMoTE&E7u%O:VC4&S)BF5P8))4]1rriGC`;[meE^SuVIbBed7.#ja.]K`>fLg$ZCfqNtsq;+T&fPGm8Y?=2M!cKuq/!69tEP!;KD8:TG.A1mkp,X)=CW_@:2.DAQS<o)rX!/;3:+=cac5Hs2]GL+mITBt`CFwF2PFUD3bqR>Ec(`B0@^4qbl+`uBesC7)Ffd@Aa:K(d/(%Wwd*f*,=[]GwZ]?o[cF`Q5uWl>V3OVbr8n]Hvf?ac6OZX$7&_gT!(g$rwwZJo?%TjIu''ps'$b4K%]qU;5h'BB_vO]?..)8.Uw?6=B<_`7(!jb;,nq&S9f9(pDZjZHJC0[&&sni7GGBUcp<fa;n1YG(%W?TW'rpnZ^qu4rBj:Ib;7/:eB,DTg=2-JrLu80w__kTu.DFUD3!iNPG,Y*&Nw0BANScgR[8(%*,ktlXP4O]8>lRCc%P?#$fYu$E-Gd+>>Oqv(t=p)/(W3]?pJa'NR$fknWF&Pj0pQGMHki.qmWRJ?ZZqT[Da*//,*np?1./lBukS1@g#5J0EmK,B=+9WB(/Lk+$Z0VD8%q)V#Ej2%k%)YlV$2lD$#>X:u5h*f#VbS=>st;eQ7U(AmjMULc(&+blqT8tRIfA1`JE0X`'EHDp&N2&.QQ??*w2h,,d7fftY0MGYn]$q'9h2VL()=bnL`Ra7In'twS5;[@`REGRIKJd=39A5MrlhUEBcu@[QcdXZT:.wZbspd?%?0??6rXJ3UFq.d.?HNt25/H^Wh5.l1p8L?.I>(A;lP<WcHp`5]PlW%+^o!M)4r-2-<o(W0jng)kHP&>q;OnETru.2'Uo^^WQ??+!6ZsDLO^.S%?;EXb9%*$p[*R0&l$.E^ckCOH;.>F6Q[cn!YXh?5r>+9a`*L2*X^($$]RFq++,b&bg7G40_OY:1BaSh=]gEQ]%kZ'(1&!tc@0-/ucvOZK'VRJN-6>&*5/P<8u*4)oEHF=PphpIYr=P?+NY0`Ip;]6jS!%IH_g@R;2TjKIUw;u4=_956T%^!riZUD*QF.qe+`uh)8YFsa9_Rtsmp1]LrN[Z6GN#9)q47;YT&')bl3g#Xomb#=quV(Sn*'*rG/AK`?O8c*l#GPpe@WH%s/:5I"
        else "`;2R=69gu@goK/.m@q&GA4s:Qe)(QenwZwnA*j*R<MrC$TZ/*a*31%^A:38KDEApciFj!Ud)+1)XPq[9R,t:te,WFe/[44!j;/HMFi.v7`$/t,t^HQ(]o,>'e;R//itIJ22G5wj;;gHOu*nYQ1*)_i^qP`XBk=WRX_[7coDWIAIkFvan%NJhZn4>,+(Z>6*i_*;(nv=E>,@2Ve,e&))#9EBVHS>:f:*HF&SW*?9fq498WSWOkXL7@k=!YYn$)c-.O+-U9G$+^N6Yq4i5U`6nT$b=0eSGP(AomlkZDZ67l@bdT'-YN67S=bPjYte$s-fsX>fDtOZm9pLVA:T.D9R_/8HM;QJIA?[i&VT`G+)UE[+fbZ+XlG_0,ZwfdW;Bnc+I+qmk7VcURB-UwQeF^$wkH%9KI.hw%:9j`hHBn(v<6ICtQLK,T;'9F+VVUmQa=90BfC[Lp*<W<:uX00K_ZTA#aJ&XP'`-nf+2)X_pi4a(j&W3Nn9?#n<TH>$w3<bj3FL3%dNVa@8Me7_$9UEb`Qmq<&q/=t9,sOhtTh&m3tA.s<rnrU>Q[c-grZ*r/[aEoh5.uIG`Lr08SSe5W%W8wdBm1rLEWn_AFI_wj!T=[o#LaD,7E[+c8SQ^c1D_k8PiUB!FZ,E+K_*Hh*hA*n,2lD$#>o@>ph*f#Vb4G$TkX21vN02*wg4tn+i>0O3X,j5#YL^Q*WM0H[n=4Wwu54!Q8k*Q:1AmK9@6;5Voc6?tX;d*2sbb-mIGJdE@']OOQ3!-**i^qHiibPNrS@'0JV?gKBDD=M.)kvdtAD>c42ELS@*`bNB[noF!^LJc[Ek3k6TE6;UG*Z5jI5CWfYYILICgKo6Qt<XKb,gr!ol)71-E!#$MV<jSs8?dJ5-CDWn=L,(F?_kNg0v,[G<FO<R&.Kc,b9/GS.)bli)phV4m4DN0r=1P&^Cf^r9Eb81:/?rpG=l=ntfN([962QSF0okaDfd`gcv!O]3g?RCFiE?3c4$VcS0,KO44NnD%^Mm;[];0*(9<:%ZT`USTl)OCEqGJ'[RuHphpaH,@gOeF8#:R1t]XUq@$psS:7J3ZDtkO?M$rVoeVr#`uYoaEq96pT>w()90(I>n7:)>)+mfHwMSea3S%2:^ZV=RQduHiX-GXe<%L[i4)=ubpBDr>'g3p9YlPrb8l*&b9:9GquVH59%Bu-avtojj$(wp%M9BrZ.,)t?0?D+]Xoe'3hFhoRWGrTZ#j+;T:Zm2A^8O0Wf8$V%eBif5HsUDj8;hp0pis-.`q=>kg5v7_!WuA")
       else (if block < 28 then
        "0[@YFi]4p&(JTu_0@tKD>nTVkl4oBF_#5YQft4^Ok6F0pBCND%0eh7<@_i90^+L7M=:LNb_Hqa:jl8+Mm?t6JNYmW`Er+d'lBGs6fle1`C=JM;b$JLPm?,c`Gm9`Gc3w)UnceKU?QhW!LvV>23YH$^A2Yk]Fp>m<c)@`=&:_0^&l<M:0X)Kqj^TOoc%E#>EK%v1%w#]PCWF)N?g3?&iOHG'Za^+4,+2FF-wUM5hH[VEgeG3JFivTj?Bh9);eu7A>$k?5,wV-FY25mXE?+:L'Afd]MQbLNF(#2)XjLPB].Q^AfllfK7grPuIgXY8-)Zf(WEqq'oG:0:K?.2.e_14oAZcXem;U`/O,s`%^Br#A4BdJIY:6:[m?b4aOUiZk^4^#w[t&9mVbN$J^r&#?8-H4%+K,n(G)tp!FL:9MI#;G!4uaZ%#/^L$Ovis*SN7$(gUKjDn++!Zt:PMv<%oP7B7%qj'RGWlj,^B>&gbAUao/I*K#%HDp/$Vq:'Y,6cK*iV=)htu0'BuXJj4Ze!](@8:K-PfN8<6.>O>T?Q-I#'jiJ(B]I(.f2:^Z2VNikBe1D0B^%KX#IZsq.80mtq(NsOjNAJ&ET?ZX`PvMk^Qr@Yo<nsjSN;3)'?HA!Pnm,(.skpaSLP7/:61hMF'CJi2$*vn+K8M!U<tGIe]GYfA>u5eA68,Bk8Z7F7Mo5g!BSONF3BDS109#_t?)>0giIpn.>Bd9<[#adDot)q/W`kg?/(uTrT+7Uu1srJJ=aZXgJK=([DE;$$2vBXR&9j+MVJ-M/cB61Np#Q.aGWgb3_l8M=,5pt!f%h:H)W*f-6an/TU?OX&sJ^u+?3cZD!-a-Y,:n_OiGTOtmueSe5^DZwUEc#iaAA1t!nh2F0pY6:h+h05+-Y&5[FkTU]>(JFN6S>NQ+?rZ-E[^$iriQ1C_HMbPkOJ[O`9t&dH$)erMGKh`?&d6*2=rZcgw,9U,j8<-E[pkk/3=_dO6qD]U^Z63d:_;)vV>/:Cgr<:i*,/9?$m?++Z#'_0mbbiZE&[;>_!4APA^D8bpP,p<^X+2Q5T%.)q(eCRE%q(R-.7iOJ?f^GN(=G'.S@IjiFu+&v#@`0/4Bbk36DX<BsZ8OT0'Mc4suH33a!t4EK>W']U7qfWw>K,pW:#Ud-1d@[_6]L(`m*PC@voCtr7BTHO^BTTW=QhjUlPUiBcg]L,U&>LZo%*cd#j48nP-F'E%);&6p#u^LH>_KQPP!rIDQqcY)spd?%?0?O!`4#%ShkrNH,Q`PG7,SeS#wosNbXTf)"
        else (if block < 29 then
         "KKHY]cFCWWBnkNV5_,$sKvHZt`p;SBMTTprXO_F_Is?+p#ki5fGim7J[G>E31ovKO9[0Pe!ZdVI-F%.8)6,*UBp'3Mt@d[]>542%SY26BXC`:u45=$-FjY1,[*3V/lj+XXaY=tKG$1;^;3RSN:!?+j%7wAC6V[M0@EFG5dtfN?[;4Uj%QsQ+Ka:M[K9c@.P:@&$Hs*8HK,pW:%M,et:4OuC)+i+NTHO&q&]N)J[U8kHS:l%p;+ECN=6$UJ=)O:2%8*GiBgJ!=GW*K4ObgBQ=]<1_r=oO?N2%i!cgw,::d]R?-F%.8)Ig^tGa.&R9F<bv2%JQa=5@evq8'iE*qdt$IMpOm(Di&MQ1_K3qf#8;c].XamL2e->'%6Jn_]BS]%JsiO-=KqoWvAMm1-9B*htR.P-'B^drQ(f^(J)UM%s($K=T<-5o>w'mv3lk5Jh=,(7_2e'Uri]r@aF88j2k-_f!s/bp_wECIOP9:a5==<PF56<lMETe:+bEh1!L;&J3a6(XER-QrOpPh0l9%Ov47l=wlEhJ_U_1=?/:31^X+4m_KA-MoBQ[!#g*f^R5gIV]R*>:<8_/^+<JUFE#Gq(Xjj[.U%__m5NA(iUwA#M*jVC@@];'On!0CaqI9Pt6aB7Qv%q4k0U7q$8//lMr(Qf?W#,N'0gs+L=GV*X[>J:9l9T]TLs*>_DBOEiV!%6LNqlFqY-1_/wq=VR?m+>Ogr9HTAp35V.)+1X.!<^YGvSf;eMnp#A]Wus-K.;kO35?aRi181tmmZE5eXfOv7Y!TAXb[j+tU.j[#1wThS^.F?FkZl9NZ3<MA:IbAi2uW<7#:EPs_(J/6+/(6wGY2W'NM9s`W[AT/+X<h(WDNne8AkBAl[1;DJ+KK8b(B';M;h@qeJ2)goYmgv'X@c+b&LYmg+pZY2/Y=:7w(.N/U/>qf`(2s//OD0V9b8R%)>'s;'U*8tIT<>%X4u7LTu'$BY;XZJmD:P2pjp21uF2cD%Tgr2HGDM#h19RItgD]g[MQA]G<6_-?n(;<qFBLRCL`6[Xb#P(Rg,CtZsoQa.5Sp<]sG7#YqnP[?Ic^q<h^pReB0nojRNQbAjS>swLb:R#.@.*j8_^SUgkAG'NJl,5?MRMw4+#8:4,>eIaY@6!*a:c9H#bO'g[++i<I4s.%'6^U$-?wEc21+gjOL6?-CR!NcrK'_:a*!ZO^KL!9F*TiA'v0^AeWI!V3A40(55AGKpcMMf;F;H$kcOR#n1LlE7hh[@W6%cD%K]IBI3+)kp9*OVT38I8oq=n4_;(h"
         else "F6ad?bZ/.nOpZgY4wMl8ZHG+t3#b?7'sCPwM-P@K'ag7/GMAloh29jHM:[eF`N,Q,*t/B+RfW@4SY26X1iHMvQ9eZ1NjT8!h%we@pif;u#$C`PE4JcpWWX`$HYkPo>>nh!d6[+M;6ZSJEl;GksHWZR;L#)a.k^F_)=_h4OIA+pQnvlw<j6UY<Qu]Hu+/%Md@.FDQo%,D<k%X6<Qv4Wu+/%Md@.E)<wIX%VRHV'E/[hT6biugO-g8Q/Fk,wsLdYCR[Rb,EhWNn@W6DhD%K]_#UTFb-F&9XRE]9C;28fUOnB_/4hw[)aEngR1QYSIM<;08W&vu.$JFiL'X]84e<Zk9mv_Hu5^E:AUEf`i?;l7m$5VJ3=%4`V;A)^=9vH&9tT^b$0S[8>=%Ea8;D:h[9vJ0vtT^b$0SZunk9N,&(24a=lH$V%Prg]tU-_lg04&gW4Os(`$8Z)04v]QHe8GJ_9gfEK,s+F4A@9*6AA/H<U[1-Q60T!o6KN.0V<hKFA#Vma93RbC6M59E-0wrVAL'Z7W@1oibpSa+b>:Z:+'X@m`g?VuZXUvX,SN0tJ17`J@6+$B(+0n&):!@$XR9L!1I^i`M3Wn4O`G%1KE]JdIOu#lf!o8u>H.vA1RJTAk9elc6-erfIP!-oo['9T$BKaWMfUIUN4-S8@r$@tArwUhM:b@M&i]jtl>n!!%.-TFt&L'rm^l)E!R59>3jl9&B5O]G1O07+bv/!tOFW&PgM+Vv42v%hCQK1!hZTWL,0XawRc5Ga4P7L-4^pQs9OA_t@0agG,Q(o#g.A0$gIYXGPq59s6X7^[Ov,:ILipVDPOB!gFUD0aPvlF/<kb.9JkrY*:#*h@ePW(e)(/O-9_.YEC`mO#%>R,hg$o?pLr<*qW_K9f,CGm*7pTa#P!<4B21i@'1(AsCX,3EZUO:J)!:?kE&!1X@.RZ`$**CtX1fjav5Hr`klBRJ)c#0vO-@9ccDGnw3*8YFB`u]7l?a#b-Md/Uw/L^e6&Uq_.#?TKk7oRfh'C7W.7_@/EB6Oe+Li_Y8QpDpT9Fe.>'laNG8c>L(iA4[CZif$(VqC+^mWZf*F_%keM9aAF>FlrG$S7F(*YVBR9f;P>_l'4Jkw.&r&9!*(Ziq0d]q4MsnhX0f&9=,M^U5%OR6=HM_=wFtMDfDv&P&lLK3Z`0HaU,,4HQP+&IK]b7c6/..(j+Q<WX3wWIA;H(NL@f*/F(ei(`S6lw8)[O($t7B+1s&*GONE=B=DDXc^?.*XTPLsr*eV+U5Fbh5j8`G?m.VK-jI,"))))
     else (if block < 35 then
      (if block < 32 then
       (if block < 31 then
        "f1?`k*gJciXNi:IJD/J@5oNhFDke@FeBG*[j8*vB4Up+SBWG_PgQj?F%`Ppg3-TR&X40Lr-p6753;I!EoDqpcjLSM>P<m4vF'D)N*UvBcs-jP8Tg1JW6j'LEZ1]WXVHRmkBWv[$07j=j[&S(PbjJ1ZOcdYoP)HK+PBt-6cTM%5RYU)Top:pCa:5.U]P'h,S.[jErEpfo0_-<qickequ4C=QIpNJSKN9)MSK7[6c+sO%eU>>N0C@8^d6'e>qAkJ^`kJWCW5K1#J((0;0BkSt4H)HH[Dt4J>g(I-SQYCV54?w^P3$9,0Bq'(8Q624216U>dtO]2_;DCn[U5'b%P:9m>k!)Stt%H@dE7iiIK-*.N=@Dh(9iM:<XpfPpTqE29/rR/cQL%b*`7ti<D,A>aHh=GA%Knpc05;MtABT60X]l/^8_%Z/2g)p21qb<N6<[00hMZYht1)97u-8^Kt#8&D,`i=PnH&Ta)'p,Dqi)3m7;W$a''gJVlpDe1V]CON_:pH>6b[/:f^9E]W)V0KMhijU-_:_>3jMfp*<7Wtn]6C!DQf?'RmkY!eb4tm;1Cn9s+5!OXMn=:S0=.#hW4t+w9Palfc^@J/gr*)[4.0'lPU0r[L4^_/DM=9mEh0!Jj;t2(O^%Z;2;GNd7r+8KH1+?XUO(=,VGdPkCfsBXY'd5q3wTgY2F6PnO@.BMtCXrrk^ul1v/<PnH)0,R8`-hVOc06;%^Ohoq5U2&$/FOZohvGK)sPDU/.6*JhPaJ)FKEI2U95;rTCC)GO9rWgW+9sE!2+^fMRE-p&d4N8^T>^F.8'-p&7FmZ+Ws`IhQ4a;2I.kV0K54KqRfZW<#*>m(:R<aF)ae>lh+g9tM7b/Jq/`DNuZB*Q+B4m0PU'owtapcm/*G5$.LW'Y<<q+hV+cqlaF!no$YLScUi=6e2?B1Ms5k3IE.^XkIgq[/GkfHuZQ5+:05LIG]Lc^X^V$up^q!:!oo#:1^RH=-#2.Z7aDt9AWYOYw:95>j)s!/Z2SRnZ)?Zql%.;?M;G.0#/R/+!B%J%g@82.it6P>'/8sGJTJ@uV`FsWsHTY3m2pm.L%V>q4ZRFV&Nlc82;4<%<WvJ&`=vW-4*EFOrYi<%E^wJ/7vp(_McG'VBPtTWvQLrPLF8(gv+9jjHOB6g-Z`IE$qMc<o8t4ReoY;[YIf]HaE/3G:KX!UfX!Qd=_8c=-P:MMATf9:HQ]#=Mrn'wQoGeKLIEWu31$eVIqmDELb/?gd*/;BvwRu$N1b/j9&9sO'CY.c#N#qTOiuo#WA5"
        else "34)$gG3%W3$FHb!oXMu^fO%;OHI(gK^ajE6L#TPcs&s*t:OmC)ji^J(@R:c>Ygq3k9;k8H3IirfeIH4<^_opbMVSG4;-i[$:kM31!T50`[4;tmtdZUubtYhUCwq&nt#W%w^thg1+'rbsTRCIsH>^;?PA5']@qmJC5STW!ED#'(KJA-B`)DFprF<gC,mV53mto4M.Q8IYYO_)4!e_mv2oWe*X#Z''BnAj,NYdP$QYnG?L[O#5?9pd?hju,XHN^%_Qi$(,WMAa.00!PfP3UvfC4S)[W+NJXcbq,9.Jgs.^9p5Z/+o1K,i*/s[^?@hRIE`VBFP*jMfgWT)=b4cj_Ew.Llr3E4:^5lsF@IL2b_sVdDsfC8P%OX4'2X@QVa(#V`;CEe./89gkk,wPpbC<TF36+bE>t3pAqfn.:SZ(!n@w0JLRDoGcXo2)b3*JX#N?>8KHwYrWlLJ#QLrrpwtst)L*BYl5[fk`BN05TQj-ULgjX<kr*/Ik+7cJ-5fA?I:)IGA;iN=g:M6a*,w*Dt]rn^s!I!tVl1?&$XR2f3DB]P'(80n3JJgY:SG8acbKN_Ui6jYj++']WAhW]^dd`TFD<C(-g`N3AfS*,s*kVO;A<5IUl;GF(aW+.oQ0h!GSWo>Oq2Sr(N!0f;es?fFRlNA1)%I:1A]5L&Q#w9O^7@+O/+<f-6b5!/:A6-T<E=WZ.=%ip@#Eh`Ew`]dJMcN1@5S+)[OC$$lPP#rh'871#A/AOKL^Uc*:^77`K@9FveWe!=(t4:3v'K,70wOP,%qOiWi%!:8Xq@A9t;1H?],p:N@U,)4XAPWFfc>(#gHOG]o`%>oS/WBJ,hPe&Vc(.aveRJkeTV!Se0Y'ONKh;[5Qwp$QP1&0I,jo(M_-%CsA+mYnt#1A.+#K**H1?E>(Ci]cCe<jdeIN@(qCU.nian<Tvm?^o5FO.vILqR2^b??wi<o&ILXP3r[T?sAJ8s->NP</UijHa!03rJoNAD8onBru!57I2?tP/g+R@c8%Oq7c&I-+(0qm!Z7uEN-Tr2mBKM!qhmpsZ'I%@*f(Dui@'3UI@^<Kc8vda7!078)Z!o0a+*dE)Tlm]EgM!vW!'L,k=LVKJW'N&K]!l(oRE'B585T<=w1:cAghdVNd8&Jp*m'%ktYV.]+'bv$V;@TH(85&5lJ6VT22tt?'j:Ll)d3?4#F'Q8=i6YUCr=d4C/NY5'/qpR]n'uGlw;v6eNWL<!QZ5q>@58t/33.sVuECI1:;,iNnnRXuEtRJMqk!3Z596D]Wm$Q)thJfaJn_")
       else (if block < 33 then
        "NMZ=XMTQIf%gA>Q51S`bUjRS641A$:^/K;btR6kToi(us;@A_ju6#<PI(-ir3#b'dtT]mBY<Au4K>CcHc:2Bl2(UPPg.2h=`$XN6qu8qdF317>qJ7XUT5LSYHY3![6kpn]%gA>Qpk,roTvq=d_IEJ^X#GLd[%R(W,Nhh>reN7'lSvULF^DcPRF)J9qW(!R2rkJ((bWP:$j9*Aigg1?Z9OodneAuNSY2*ntrZM!RFX[9?3KEr[[>Tmi))<F;qFV`J=;2L&[kkk'WTwX(`a%uLh'IIUEbacV`tm5n]p?YD*qT5LTm:+c0E%ct+w%B+G<64(]vRjK,pV-+5>84oBJ%&YopY_@F0*mMEG+J)Un)8$MD#'=^SljcN9fUCaaCa#0W7,,#J?8V9MacPG!aRRH8`Jgo)kU1>r>g,a<IoP%+274U`_X#0Q=3.R]U18ON)MkIJpQ^=L4a9(a)0!'6u((XRin%_V!MX3kp(X)$eS67`WRX$%Ekhi)2biA>J4+!pqZUYov/UM&ZR36up-T`MhG5Gw6L4,=Y<JEW'FCP`ZB%a-p'YnjeeLt+366/7YBrY;_Lb,A'KFSMA/pK5l:@*KZ,csD=N(]t@p`N[Zq=110b87dgb^,ac(dYedR]Ud^*k/[chdO8t`MFc>TY<uhqsZhFHP3`k0?7,vc5bcbuh>D$:kd0IuluOFE1=,'XST!SY6Z(.c0[3pQ73+cT)4X;NQ`m)%&OPw>B]1L.MG*b#6l;8R$K*A?-s7foNt6gs)fv*]FN_hh]EB2,F$*Z.dF&sP$735i&SOJ.8w8s,RPM=5d.2qr8EKvk+U-e11US36;.T;Q2E)GKrIU,tQX3Ol&w$70Dn^QbQA-8!h_CJ]]^?Ddnu,A:i,mW7WN.9DNN-<L#M*3r@:`Du.6Yj!F@'2`5Y-Hu__7+4EsiJ3iCn!o0[GmM6sFNZ;c$)sc)t[g9!T@@T<2`Nhir:c(/E&t(L>D:TSRe#gHO9?7mU0`'4^hA+R#O*ctPt7%LW>#2$6CF/OR[nj:OCTWO$CL+TBQSnW[P'HFP!.L%dT+jULu*Q*%Za@=iY8:s[]@P,9F=#HGrZc374_X)g]`A?kUl)I:'n+'$VR)]U[fVRfsl]Gk[=P-PK;=]68_<<@Qc'!/v+#@U1_=*J^/t5,!BqtlX5In3>bYQh=OD.IIjdZ^,o+RFen1B56`p'Oefs;[qQ6v%U7?/2kYSVk.L,&^k,`b?E7`o$AY43`Na.X*h5'D[Y4c5):1b1mLIf=uJ344Yi/V]/-nCd.ph_)'`d"
        else (if block < 34 then
         "X%veOUS7&kJ?LWT+O+BV0q2mt#0[^]sAtP_sZC=&F1''s<$?jfE$q%A&[lOGY'hn1k>FQ`sn0d,5SL`i_6[-NS140Pjn[X^4aqWHcITZLtr)/57L<Ov;nFF.JMH8.;dG^blU6rJDXFIh/G_(T)7h)gQ][[0.!K4d+Oki_LpV+eLt$hU8iHSO_OTG.(D1@`jiJ.,+)FUNb*^h(3Pp_b%<-,L<dg=sliehA<@7$4(bHsrjsWcv)c7l/hlbf9!Zw&bO$fZb*uD4t<DWYclYYl_,GRPe[2slNin!4'+KV@Jt+_&U9G0%ujo_%BZ4e$>sq!$bVm3$nQ>gQ#6l.RFu4lAa95bs*,GXlv$H2/'Zk;a&T*77[bP+67J>8vQO4:QKJ4cB52o^BN$=^-Ftj#*WA1]']BB9(0s'BOt:/=&8GY!JWG=UnOc&<_/Rji2Conkvg@:^9#C#+g*Vsqw9A&:w-66Wd.@[tr8C!_-@[t$YRCd_#f>'P<hUE`C0=/hk8ag[[qDUjoZOW(I@LTlKb/wAG8>AhAk9X_-[-T6(Lp`mk&]u2S8`F^/7Ca#pE<wc#`^4]v;j*4g0J1u_S87iZ&%Z26#HkeSNI(g9Ut_Y_bLGefcJ0+[<^92Y,l9J6A,0p*a3>D7(t$J:2IX0Nfe$;:ekMPQ5dMA$,o:fSvYN5R8cB+5DBNXf3'I0Hipt6Ztn7^j?%GHn/m?+<K.G],WQ!/_GL<eQ$ZgM0!-$Vj+Q)thJfT30:TPh]Z;7;ph2/#tob#2U84F:lv31E#/#/'uDDXGX'h4cUoACS@fmdaToUb:)Lc6<!p&uS>*B)A]2L8leMo=6hmlEr)UrZ>lR6&568&qO71jal/sP3?e)sWc(>c5lC,jO1supcmh1U.(.)5pq-wO;j<O&tU`31?%:6U.+PEHmcM2.iw3G&LANnh4cV639Ab5p:r[uqeKR'3w;mXo7EdNd3vq&R'iRc$'BCGa>wefS&kwMXOHciU>5kGUFE$,spEuKoA6qP>@`O(VZw&1kJE%f?*ACaN$_c&inN$6Ik(Iic:C6+hvZ38#H,cMnpvR*&h_jC-V#69?L*3NGq]%C<u%]oVh3rps#aMW%t#OR008rOMNomls#dpjm,_][u-YHi(m:+;%7k`Vce^k8SZs>_5qm9C';BpL8W9D37tY/Nbj8dM>>BQA`_Ef1mRIu^o=-YSkj5&ViN:?8']q<iP+Gu5gKt]lGJN12e3.p4h`6`)3W02kek*1Pe?bht7ub>Cp7]Z,KU9>OQS(<lZ:(a6Z$',I/%R=`"
         else "';+_&):qGB+D1#6%[oswsV-Qno)IVtk_HIA+H`6/1&S-,Vt/XRfpGc!F?#eRV<>@52wl!EQ$L0lSX3n*YkYCIPV$$]WwMdt++Ai8_2ot#,G6$^%(>^EncG;u`>fi0jd-D5fe,$v<wb]#9K$knrR:#1OK-o_F_<ACP02e)6Ql>M91<u+?bKB*Wn;D2nYWU0F/S[gMsN#,`_-C1orE.DAJc@[]wWM-C#fM9n]A<IGjGZXoptlojQHh00l@e4nT]1g>CwX/:NIk@bhoDHh35Q:rgoq;^+^Z%:E1ZenZE.mIe((nh*M7<@hbQ3f8:(6mZm(LVucC1UE`t@B<&e+75YWmDHl_vkYS*WptL#qh+1Q:g5DgS$Hm?+P^cWZ;.]`V+@_`<P@&?:Sf7+NLh'IIUEbHZV`v&JEmUni9?nL56m4%_;fM.VRBA[J1ZEn,&=aJBpcf0Ds$1Cte_AhT_SK>99+dUPrH$/EjncRW39=Tto=8-jU(!Psh*c<pHL1!ulHKI[KJCDK':OLr@$KDF%70<amac+s6mUghJb4GMtui2:#6V^CdFYPhqrC2!aJbJ93UC2?/8F=73U(0>!6gKT&$J)!jU$jN[2E8EO`=eM`B`>nYtA:(#8abPsK2*$e5F39pd6j@Ae`,r.1,nUr%teKdFqR2K3]4%VTStFs#b`tpe&]^@:ToQpB_4&o=KOfstZKOpfe_=BhB9_#1lm/Gu%wQN:D]w59Ar_LDwkmSfHV.^5,@O)(+cb;7q-NYwaXYD@dF'P,]EVGXUj5AnBfv!XQYNHkf4B-G;GlWX;L[nR@,EJ&Jt7&'teJ@X%Ac!*ag^-Jue8ef]@nHcwO%eu-=!tba#2^,<lC_S1!ZS[;ZqJ<fl?5aDH8#@=F3KPBS9@/Nt;.5<rJp?YOo69iF,atr?l]4Q,$s(`Z,E#`I=0uI<#5/<:NXX1rKL-%*c)4it37iEkdj[_TWc%j>:1fIBGt&?aMr)KW;`'',vp]l1(aJ*F]h(UY7J3E8TNlQS+l(]th<MeChfnIUMX7r4?+fe72/%isfVsk#fb.-$/Wl@EC/&k#J<Hc)%QObg0=i(;+-$URM$q+G%KI_1],VQt;b#04Yr>!m4fXk(l71,BAdXH!k8%:<hH.QcPkd9f9#lRN)Xa!]vc0W,J8tbB]=NaiNt4&7:,Ylff6**LY#F`T^`Dm5WLtd<L^p1ps>?^4Xd_#83/M4J-8<HYXh-PqqbS.9(86['S&OrO97^*,20S2S9)g_fbb8!UgW(&ht-,n0,+/R!Q7_F6%72f0f")))
      else (if block < 38 then
       (if block < 36 then
        "&R=/0UcQCBjIj)C5;nh,MNJBKrrp+1TYbpXYpVI%Aw0;p;-iUn(O8URhV3pL$@YOru!W+ZX(T:+naO.=IbwMLV[kLAfU.Dr-[Gb>$]]ku6nBsetiv7eb6Gm&`2qjC`'52&<jwDmC#BJYCc=uJQsVYa?PQ:WQrls713P[Pr&=qY+E90ON+a(a[([op+vt@b-a!5+BAe(]l.PDdmmM3;B[!X(7]_<V,J3U%#/k'_u&BI;$XQ+KW<REG`wgsTpk,roRCT?c4UR(Jr$)W%'*NN<cQU>R5;[@UUEb`Qmn`4fX<Vn-@[tiM13c9!jANgmT_i[te+uK56+9Z@[;!&Gomt3E7DO5a;_Cl8sUS9,#I2%=UE]VD@k*b(3;j5]6B?T9D&;fl5T^s[^F3FfJ]>kQi^U+uHb=:$,BAcTY&Vo=PB)UvI$U0iI6us2_oI58kQh/E8'eSqj02RdRC0g'/IaCAnZvvAft]!/(4jqd@h(D_iLV)tfE#5=T08=:MhJ:aN805H'ZUBA?BG4*,_11I^NuY3U(qGLu(-&o(V;,YUv[CwW&Q6PQru*<<Rw:[tb1T-'6Xr]Kd(9'V/]-oqp7ZFojmqIp(e9;TG3eYM/3%<.G)hP(61v2I@e7l7]bt7/su!.)J`OQfS@$$7or@K?/C/G9mNMM7/0>>tM)oktZB%U;hP,c%YuKW%HaB%$FaX=lp=HHW$#HSGq8v.Bag=j<dRA]:$u%SNMZ:(%#>P$-a@P=6>f&pFrp4[cQU>R5;[@UUEt2wKg!n,H?*g*-6vMWF:=SAbspX*-,>Gl;FYuP+HI`k[Z$aXb8d_r4#VJiqbYFQo*^<H(;Psh%qGG>PjRO,J5$YWu569<6m4&9<fEqITUVr7R_LUWC*>C6]VI<kn011$rI4%Ioa>owR<cb[RX(r34n5=NsH=)a6oLs&aN!u4i>+wvK,pV-`+p6_-LTd0SY2*ntrZM437aT4J[3kO%(fF@d)M<41Sia%[nIb*RF+pv,1P6P]>XH$.1)?UkG$Ch^5Ss+C6.]^Flgi&7DN,OfT@U;u/k2W':+4v:E.&FJ1u]u/i^9!;_B!ppIU>A4J-@N+6(.B23Xp[jiW%6Q`bR:e$rYKP2dfh11877La6[0svU`eho6!:mt.<iteFaYP)`oL4PeQJl7jR?u'n6OrUV2GHVHFmoEN=dhu,6/RhrfTh)Ih1_l,k__E[YkM2)&.o@i,QI`.2sJ&(Fc/t>n#m-::61c,!CeM7#8Y.0bX#wI`'^g)Vr2>$,f>r<=)jascvm88gX?utg7"
        else (if block < 37 then
         "?#ttPgTuU2BFeEoH%a9pm.eDg6foXij<[X134(scr[]GnG$5O.<fIGgnb-NsRc7$!16dMV.sAh/M;a0DjGoW<^@J?=^Oqg=/%vLOo.N7@p`WVs.o>^r2u>c.^Y21BYtf(.('ZbYW?D*=&<tt:c_aTZW>Ls1*uD4j20joKP^c-@6%!dG'6^J^,[*P&#7K2qLq.9G$v4NLdO%<RZ,mi'9??dtMt_9G4JK/LeqnLF`;6gPWQ3LN>AhAU&IFOFU1etmPBRSZ,a70dHHCH4jY;-NY>QQ.R(/N4>c^7e(]vRjK,ag=9.a/86nI1M?o*E1/YS)!&VWp#1=VQWBk^%HV*8;W-)>qgA?ZWLbH&!E9g*]87g`A(Z$^/u/2We7MBEW585X)6P^dvD,Z$gvPl:-$+]$gGKf4u<Bdt-/ENS,666$fp@]K_mX*Kg>ItJI-sGatPt+sCrN5'i9Y8QZ?`5gF;-,piRLw,=36B?TM[VSG^(]vRjK,pV-+6>m.o^U`lB*Rn<CT5P?7QdW7,,#O,mC:Y`fV/MF[RMFBRu@a`t.K[I)Rp-lUt2@tP2Hm;isW[]4Jc3/7hc/]r&OYAe$C%Ih3<<?qv%Z3)5,svoOOiRTGdR^1;4-WDVhV'j$!Q3$@N0VCat-$7h@0cMgY74r[?k])gvZKN:iItEpCj)r!UEMgLg%BsM#@i-VXliPFe@K6&>I^T,d/[huiDjqf2:Y[GXt_7]bq['QZf5(Wu+)#6cO&Q4I5CWu6KfP9*Rrn4_kiP@ONQCgS(d@f3O7F]SW5#]Bh,;7]_cWPqBSO]/S(VM&P5I:j$F#/@4MZ2Yi_mU?2m]F<=&+JO6W-R;<Nb,1-snSvdRI5t`wW'jrmG#k8K/4L)g%S?gFPq`w%bsiDwg<BdNLGeZp<PO)lC8s:&2#<-i^;+w0o]C6-H(4U]>A$P4h5at%.Y)pJY<q%OqnN+9A1^:)+6LOK<YHW6/XScYoXC_WmPh+S<mXG:qMaY2b>>r5PG04X9I3jsq+noQ2EnXVabDJH/3+'!ZU(pOm&h08E25O`[An^&;lU9hswwWA$gmv&/TvQttp[lw//g)nF,1B:f6IZ$dG`1a,#tHog>f>XJs[D>8J#*6+J&?P-4Nu?Ke!_1<3a+*K0FEN2&nXXogQ::n^vX>.ed0^Hi%dv]RlBk3:'u`E,QT]3wK!w5nIskOe]LkUa'JAh:644d$prEee<qGO,>#n-Pi@YrQ)6R$B<f8<<)_?gJ0,E?v<0g-LQU,;9@d=$!eg&MX>&6.GZE['I)auMirR4"
         else "tQ,7t^cJ!vt0^UjH1e88).5qoSH[((2,UvG.V%@0lMmwFoCwb_V,s<pRw(X_IcV`sP#!]?bTX9u,tFGM9#ciahe>$1')_rqhp.%rtMv8ohEYZ2k[)EF+v]Les#S'sF/8Y-fr/a%pUlTKMMmXcs]tj-7d`(tP=3P-EE0@]I'gnb$L@d03sft%')4.<XA.[8s!sg.JKCLr*(@sWJ90e!LE#gCXtYw@6otP5!@gIEpBvX<04%%7T]'&IsuwMKPcvjO$3hcn*o?=F;q@Xq6Zt&P7en9.oW6+,&IJF2rn&f;%^eO4KHT1i6BA)SMU))g9E0WXaJ(98LRf]k$5a]ZpKT(brfBc&;kAwYAKfp2JP]eSDM_5mOjnvsk`!R?*f<bKAKfp2I5Qaf7o%4#OX.7ZN;IU2k%;vtH*R;l%P,ILUKu/a2D!<+))33.2=`d$rqons67!JFL,/.M8N&guGj=),fk,^PsWRHME<-8NlBe2/&#KX-=<ohpB8o.'*$S7m]Q:%QDli7W?QMB]B9c@wg<fP'd#ZjXVa9K0:RMI#oLn:(#KREIaBMKL5t5j*Y'8qF8lGCpD=ZQd')=LKA7A&7UVe8TkNoQ;I)6+pZ'Xk`:o3a+-Mf9P]?cp>71v_;(.s')r=6,$>PHDuApBX`lpe4IZ!u=36t/)X^[7&+lw&525cA.u@99U'!XL?@p.L5K>Q0X=[9']+!V/YVFMP-.Z!Ia%M''9%],1ltFYU*Ql.Y:fMdN)!Oc^I=ABHYGd]GiaM/TtI@[RU!lDn>T[ooD?)Bkn^Tl`82HS5hgA0E0WV?f-YQ<FW1P0Y0DhP$G?@4/_hPFthN)tI_m*bT-pdX#8APO4$A0cfwJnpV*S^V`AP!(Ge.lSc[hLGAl<36B3Hl/&p9VPO=N1]RuIE/toD&6Rq7$hC_RI5d+&af:tQE1`X7`;O`IXR/Mk!gf(Hgo<*jL,P>e1P=4B*P>.AdX+CEn5mIv;gm4C1[pe01P=8+#l%%G,[bGrSd-P-5s#uEpA9n6Kk%*JHrEuKQKDTG()W?1!!8EtPi^4N%'V'w-mO]:Zu%;]:jKO8!%=umfg^jL-t.o?=4[8N6(kXDV&K*pKv,/Io^neo[C@j-i8YNUM]4^-<a]j]Gf1;Rt@A,[:Np?1dg7GpW4Ls^NDG7EO3Pm5X%QU&hEnYt1-Kdt*17C=!Xp)[]Or>5L(p^V%ssOn<_.ZL2UE!+0VemF7%Hk0%Taor>F^.l1(O90'gH19%'FCIH;v?Ka3:g00@Qv@Q6nG.Qr+Z79lRZ+W=iiJ"))
       else (if block < 39 then
        "%lR!S;d$T$Crc`XBi?b2K.bwL0dMO5g/U3j<0tSIMLtv3Cw3;1(Z(?_.>GIe1&ENZ0!wj-'GIE_mf6hK5!CwY92u1L81lw:P3[hBS%gJXMKCX>b?BtK.pmpu<[:Rcjh,_;Ddndk`=CL-FM=`;L0%S5l#Z%Z*an,^?<;<o1LMHe(@d4Qltr!N)5U]<aG5(/=tnf?!Q=e_aglOZONbrOTYqXvbWv(p^/4!ZDWESa-(ulprZ84$O+&U2DOH*hLWSr#P[vQXJ6^v15QT.J+7)A6ejwK8PfcfPb,weQB7XQE3H6f'9mMGgWJlFvas$.X8?#,=Nn3e9--8RU4'<M2AirCW^CEj5-0M7I-usrGO`q<1,]^[GQ.[-ZdTeGjA%t:C2lbA;Htgj)[sCsVB$Mrugm!,h]@BSqh<1N;7tlM?L,_?eUp;,q//6g8Mi]I+9ks4Q>@!'uNcUa1k?+L!GeA/6dIO!8EAT_MZ!gw#u8_XP^ge<!Xg>^Jl8%E+4g<;b':M!@5_VI0Ul`4>c]/6DfT7h)KaK$c-!eTE5#72$4TANS;H'C,JJu;/F?`B?'Qj,-SX7(*k2e[[B=s*T6SQ59ZbWTSjuNJPM*oT&_2fn2P@]I1mtY#Gm`M'UMCom9AOv$ADgiwCHq*PYJ'R=7bre;Ao=K<+MY[TnQRFn%-cwXM+OWBv1<3hFBMZJZ5#BN`li;2j`7F?n-;1p]/A[!T;-iV,(O8HZFj=NB$=p9D^>b2&H17.=0gHIWt,=KZmZm9U/=j:]CT567aK?;KLh'IIRd_7[7noK!:j516Gp1>Vho7LQ7DO5a:C3+,fMRoSDgMR45Pjn14T/F66RSj`J-9B#Lco[(Wn;CFJhEHqtNF(^(]vRj@WHu@,GRRRtf3Zqt5'd-@;*3!u$7E#GfN2K7]_<VCfYOCJG9'/7NW$.0=F'%Rqq<k%ah*LGU`3./>OnKXt?!C,t6vW],?08qJ7_<(ZeY.?:Si9l;@p*hC<=',#lmCmK(op[XlW*Qf7`<99Ei#`F+&&]@^KZdgb>hF+Y'N7b<(2P^?SJqke)N>Xk2+ccNkv'4UKNJ<kJ):idl$ZbWUYZPw+ec'uP5s#S'qm!q2_g(u8H%&KLiJ*v3N)JW2wn4GD:<G'a1=wR*191?5]jc4eYP^$_gq;wpMr?4:3rXW5Tc64Mo+;DsQc-iGdFs0uuc9<AJ6B45mou3'1@);B^LZ:rQM/E+W$LSwFgWs?4rN-@#-XT+?J'AwoLp:Ru$<Qa=r:-1ntt6$Ft,.5,MPZi;HlJ-Rg'8-8"
        else (if block < 40 then
         "Q)1$GJ@L;1:i@q86<R2:DPGm:@+?A:3'EU19LYqQ.:_+2p,1S;B*B.P&v8#F(]vRj9C%)M,G+7i@essUPjT>YMq.ns&r3BwOU`0D8-vB25FbCpUNCw9?k`>w)TU2vN_FFAeMRE6!%DiBll#01.0/4?An9`q#Ga;r`6[`ctREo9RPDt$<HUw6_Yp!T68.n[:?4T$`@tS$i,mjHrCVTcQ/H0Ur'LM6+u`g]YQ3H*$N0K0s?aR'XR-f9i.>@op'8[cLDH?FoKw@B9-D:D=>cJ0=8J7[+mk^rdwUpt@*]kJ#9:[VY7;>FG<!E%L0*eaIaN+*g=oRb`02dYCK`.C6n+/Yg;Lrl:=C=)4e0S.2D'jSqW'(qN-g6taK>U!@1?mPTo#e13r&l#d0o$!-TER&SU?!e-[8@jtB%_BLX-?J'*JkdD6NH&?c$76JoU=<UCeW&,SqRtBaqbEnbV%_Wm6&Xb?]8+8+t<DH<%]c-mKftPF@(R:UB[pWn;BqnNkp2s<-OU&k)U^f!r%O6l6!)aIt<FrRf>.-v,0#;@L&DGt6#cr!*Sj[RO1;859MNnh:_2[rNT3p,1`2h_3<%U:pB^!@pjV3sK6^(^$1rnOp9w9s4o];..L!n?+n$VY1E[N=egL)#D5rdH$',$ZuO'3sL_!7tS#UmU87t9fBHq^#Neb'4ew(P8grbd'`m6p&>$kL[mQ%F/=?Cnt+**QhvJtU>ZQ`P*Jpl5UikZ4PEq6JRvsur`b_&@;N7[sqf&Wa(!wI'EAWR66m-;tOH^Z91@rhrec3hrY(/L8@&%B.ecQqgIp6!sJ<0RtC.^qO$oUnV<L^ieN]?XVb^pNp&1]cfOJI[:uqA$<mPr'jjM21.9U#>l@akMTq)ROScMY2f#5HOY5J2SnAm&:Ij?WZs=t-Qq0n)GeZFh0NEY4.5sI74k<NV6f:X/2kRRsN+tg7_.626d]Jl.^o>!=e0V#]#6,*5'h.4w^H:,Q#gd:7H<IdWbZ4AD[<NA:&%@vgYswE1=DSj;0+<*->@Hf&sj>urC(/:w)5rZ2f7Pq+39fV70&;afmfo^[<N8!%FZ3-ft$6Rk?.f!Dn<dNuN$=Jw?+'o`dLT`(`')Z&@*#<K*EmUnI$=8k=+J&BF$LT#abIo+VU(@Y2)/_Kq9Hs)H0)_gErKZA!$UrNPn[^O9r#L<Hf204$la2G/+]mu$:gSfP85=j_msXn`-hkR>[r>T/tGrd]m!M4sh_OPuDOb3E(]vRj<'NVMMefu#q[YiqQ@]U;f'*n#sH+jcN)0H97Lpm("
         else "'(XPQAjg6c,vYSA?L?vehBnjK:Mi)OrJkoL2G#)q4:1ZE;4k4tn1[kXpIBlmhR0<6]Ks>&`@d]1OS6`Fl8g5SMcV8@fMVwoPI<:R]aFq/QO2k;Z0oT<4<qS%Pl]+-+.)Js8;'$J/i)gqEvUSfW<h>*U-FgLR^w%/LDAR$DqPmurwD]GKU'/Y,,BFfiq38<3(85sJSOC^:lIfq/^kjU658B!E1vvNVXkT^HEl&kpCQSP,2GbT?;(bj:659VQ!>6l_<,uU)Od,(aAEn*k:?,nPq'Mi^fO>iYpW*/MF4-]DU[:CbspX*-,>:b5`hQ!Bn'-QQkKRs>u0)Q9[<ub$MsAC<90(Zp(ngwV^CF9SMaZ_dc&>QK$s06;p;CT*8H@mgt(GV0m0&(6CS?8P1?$M,/-ij22&IYUjJ435AWN-]'aH)^+hsY2&Pr/;Ks$)7wcE#Z/MX/O/$?3(At!]7VeDX[v^JVcQU>R5;[@UQ_I7efMWG)>mZdGEtdk2:ecP!P^/]%sXT8,,#!eURgwe^Z#'2JEd;c7N['dgan&>F1.+-ZstrGMf4I^GW?'d0r?mp81RbnYUflb=n+Ovo>v6ntHn/+/gI1GL7ilQ;6@oV7gpRk'#kM'(;Aj@Xo.1cRfZ/m!9,v?1,1H/3%08m!bN2^BtHNF0ln?wek<'h3sg7V2U'3`s73LK`jS!7Ls8hO9Bt3'aV.W-pIIh_iCmVKj%9DbEZo#Og:uq&#`QGH['rjK4mP1tPan'SHL&Q2_4goL:`cuJciK4v[&30ga]Sf_<ZKv==)3$H^`1.tMG?sSEP02e)0/J]4b#,)6*rO:Q:UB[pW2dA1W2KVF^4_[lN,,A+Giv/LWkR;1WH*)lf'+E2<Tcla4`FZA8h!jKg<A@WUCBbf4Lnlo7oCXlgIl#4,0p=ufk$<YsAsF/NIEM(m>@]p=%hQ),-4V]+/;r^$#j?`O,toDDU[:CbspX*-,>G(5Gwj@?#HLCN?moQT:<,C`RcQ/>P'=re9de*<NJhs*!P=jcQU>RICDk+dQ`U-c(56=jc4eYP^6uBt:5>&P?,'$R1TT=-L0m3[XSQ!]][&w':C6hA;lli9=94ae$;?V@t)Kl75(*a9?W!VteFahju+F9]u&Um26F>bJ<kJ):idl$ZbWRe<wOI)4:sj$a./>0r;'P>LKIkpkBMbEU3j.N38ko+7#!$ueZ6>k$h:F`Ujr!2LtvA&E_Fk[&kkaR:UBa_GAB&uUS,JE03.KeNqcs]P@ZGJ7rBM8sTF1:A4mIP>v!%6:PVrjnwhY="))))))
   else (if block < 61 then
    (if block < 51 then
     (if block < 46 then
      (if block < 43 then
       (if block < 42 then
        "b^>T<jV*N6/7bLA)+Oh/k<O))QmGaC_S5/)5iC`O6u9XTlo5Vq%%.LdqI1mB.:aaM+]NQVtO5LZf7b#4BH?ANibo6BoD=7As_F1f-5D=s'*P*R$P<r?,2l9qJ[_BQr@.;664+:7d)>0aJ;33<,8%(.UUMvnZ;oMnpd'8+1(Ygfr?r#@o^5ghEJ0K'duiH2oWEXP81`w<5Ui!pBvpa+!HgC.h`q]b)6buGQ9vfu^jV?]LDwvCmu?X4(2!-QZ0CCaEW0k4&&Ge=IgI.#>n7D-]W4g8Zs%+R]b/U,Kimo!jqkJRIf2pQV,,OC]B&,o3Un@$8#X,IK,_QOch;9rrR-o5it/(i_fSho:gF2$85a0PpeaFQs$g^U8g'sGIj(-CWPlT_b;l4n6m.VTnwBKoar=f%sAsF/NIIWsm>@_&<4&8HOW#[vX?*V46M-@RG#AWgXOO=tdha7jr+RQsX:/;5ch6p`i.X^I7Ia/A8h!jJd#c4]bI<-(PA6/m5HJshbw(KDr?i/e:i*&ENa5rNKd;nB``-N9^dU:+,7;wIq+.@u5gvLRHqR)%mac,.,T$eAW/j.?1+jBGbe:TO+tOn5AqS'Hh?rC#8f;YJlEVaf5^3F/'eRo(l1@V8EmUni9?W9;teFaO<498D1.Q7uq#J7rV%aOBOgFAdQRhnQlvkHCa[U_n)OcrAC]d%n^C65f8XUge(@mUUAwMr)k?Gs?pY5ed3Neimos9752CnO>$J2*47;C3K2HI:7-;@i<mU[@Pr_Eo`IR2Vr@#OBBV,):[%[%woBp)!kTD((`Ss88&V/2It';X#l(&)qlP'6R-MC50v>^_f/eQs1AjCVqA^#VwZp,eP'YOZwd9+MX[+q%E(oopPB*H<m7YPfb6Pga`LVtIf>t_c!Ftf*LiE'PM`Bn`hlBoq*YVaY>[67!OjCsl(3K;/(d%?B>*<o@:I!BXv1-25.NW>qQKpd?M?&+^apO<4FUK])w<.l/b&.3RI-J`!-1k>tMA,2,Lc$;:n*pVX,gc6ZVD3a]F-@/L0or./^7KYukt0==oenioaO)E$A7@/&`3B,YN6.`ZrmNO^3Ep]>h(e+VU_Ja't*+*H7GWL^C5/1wdasS^GN+K.=h]u<U@2))CU80$J9.?''+b*FL5*csQGf4G%QP[QCr_Q,M.'g-`>No_n4@/;qut-X_&i,oi'D.Ru[7JDlIf!*7A=a9H(M^0iPf5huU9CJ<H<a9St:dCmC=8N_]2K9kp]dreZHC1GuCm6W+3/SAZhn#4N!.MN5kwnJQkwo%b"
        else "c:EY,K=290B)k8u<h'3vCU[R-7q.ZsVHQb/CToSar/T=vFXIo0:HpfQS`I^X2'C#Riq0:`S]G$,VF@6S2'HwIdj**s_sv)4^%Ls*RO(%?3KJVD]k8LE8AJ]<Nf@60Yj49b%$H:^]*%4V^F8WU4hOv!>lsf&RJBNcdjO+kes0./+7o9w1g;A*nZT@te33ISHGe;RYZ>/8n+lt@G?GMkUnRjU*;@iVMHPOc2T_NlA]SZj/O!8`3BhA:cd*OoLfn,:='1:t*K,+1)8Bc='sdmZjF6!_,vfRY26t']mso,D8U)=:B8X3.UZ-TbjPk75.oJ>BF)5JRK7Yp5r1o!YhrpUg4kR65DnHn`2StSY+Cm>W<V#Cwm'nB>U?sr<Gu4s':]<':CR]_s+!CNP$vYU'TA[v6j;AQ3)carD0Y</$?_V%g@]S66I6@qZ],5;v)-vq$YH:l)e`DB/DKkXX:n?D#eOiuASPE%mV8&V-[UO6^%#$/trwtR-]kJb!pTJ!n>F0%C2eh2YlV=`UP3,MD0Z*#I?'BL]F>r`!;9t>dRDF1SE>]ig!np>f!SdYC]]XjimFw'2A@iben_JGNP6uZuj1bwRg.eF5Yp[EL`iG1IF$.6mkNRe5aG8$1t+!!l<E6dFgRe&V+Fw9ZgdKP+Qjg<E0OBsr-a%VJ3MJ&'7CV:_(InAQM8Fe)bijl.Ir9pdCa2'J3!)idT^+v7-oli.B&vp%Z$Lk$0NV09gcQs08i*152BGEYhYm^5E*t9l*L]`d*L^>j8^)Dq&q:A,b=BFZaPgF!@.GrReDQ?0pcZ!eH7l^GnF,F6bv2A+(3HwdVRE/B?iqoLUokewMr3#40A`&&eNt9vSJo2DM!djaTV3%Pr+XwZ$+6C#dM*.)Z_VD;fq#FK8mr(c59K]63#4jok5i7o^7m/:TeP;iSKB134gl5bX04qesVri3Hr_2fmJ:(q^SP._@*TO!slYvL`=D)(2)bU?I*VV:6mPs_MVmegrwm#AD%D=nWn)6W`P/c=oYn(9KC^$Bgj_R=6]'LuP6en3A*C<o58$:vs_Q3m'%_dYc:nTbY:!')@P-SV+QRm+9DROTT;4H<a.k4EPU:UWntuI2-?YXS9+0,f87'%[XT%Lj@>3sHtj6U!6pvdC%/0KH,sm8Mi2un@k,BV1pVL5lqpqD;+Hv?2mkQBI8G9Ru`_)61=D@jJ]gZMIG?;`A=%Mq4kO5-n.YwXAt@+WhbDuWiJj:i7cWA8P%_Y+INCCw<6f:S8Un.Dh6aI!&*Tv0,rU[n$7iBrwm5j5^")
       else (if block < 44 then
        "M^>]Z9kn$$Kg8;8n-cG1>]8VT#d?m;.G+G,=IPG-<b1Q#k$)l&tVALc$W-CD#@T<=+C9gIR3Y*/qeXrt#q:t;F`U-W6g5SkM;/'IVbvk2mbbcCNevbgEFp,Sj3p$3K1j!>&aE-If.8>?lD^X>]B[8psvo,ps'$a?YZXg/&@aLc,A*Z<$$r(no)QC*TH<W7QBlHXl+c0VgOT5u+LnU5(O8D2W?q^XqSj^^VV:,ndDQ9D!T=KbD*=H?@[H(_XJLOH@LQ$nY2I16R>sHq3&Bt.-$F7I*qomIB5>_J9Z_-]27E=qHm;C#n!UahDlo`dabJRFPX((!2rXGB<@%wD&7e0EXZ[<N9G`Nfk5bZ5Dqi)3lwu(c%8.sONS,8]*r^dT/WhX5eOMHL(akw&?<p;W'[K%mJNfwV42@0/'e`i!1=g-rg8CJ3><H;+:c>aLCYO;I*KtU>t-BheeZI'g%,!t>!t[S[F8BsHkHjF't*nre<E6dAqw!jG5<vuTYA@CT3RUJL0feGl7CV:_(InA1M95g[bjXnaIr9pdC^AqwpN1MIg'X;3slJh@/*_jJ?nB*PLpP)U;SJ.A+BS`r5@DBY6&GtLPJs+iW;>di;M%ABXw#(8;C]B:nADo0:;FUUMpL!X.E_$g8k#G7G'Iv,M'/*GUw/[XD0=^HaE2jk1U6G(g?.?JZ'UbP9oCs0M9@q0mD-:=9*qkbXgu$ot-Dt]JPp#kOjOGZD..FU&Wh+MKSd)57X3*-F86I.0J`!Kl=?_,R';Kvi+n?_F32YRK5J##E^L*?pBRF[,O3-.[#JV@%=/0%!H[!c$@t8efQXa=.P$*VGtCYL!%+;a)>H_aXRW6qig'Wppi]D[.V[n`+Q0Ai<agf3du!gO/d4>1fGMrD?onYNmS+sKBsZC.qR$$0^w9([gEdY*,.4,J^`8>7l^ELc8@g2?l7C6qJ9!-etPS#B!Z2k$DCpYsh+$t*<=<,K`pMI<COO>[,m2BYNC-+[KIlXeK`bmYXqY=R<*P?/K0J[qsVkKD@te8TCR[<:4V/OSRk%$7IL)lR-)Yh`JJW4Z_TnDNMk[N0l4)Wv@wD0e/dFYJUs/r)+=rbDA-T6lD5!g3sobb?eshR)SBqhadPT)f.J!&v9aK<loX/A,kE&.WfwG#vDL2)4`k_-$0.01tt3XhnXQFYCi3[::_bj,5Z-#vH$/ojTl3C+P:E@sB5D6%#Hq*PYJ'R=7brp2;L<&$jnF;kD'wn-F)>XVKX54?$OGQru$!6t<*G*RA?k,31PE_6@YW44,?2G`J"
        else (if block < 45 then
         "J6:9094mk[9j;=!*jcEN3rvsG<co1tU+9S-6+9L<W!W(MP3aS*0^A/[Lh'IIREqHjWBD?.+86XDmZm9U/<H?YXdwjM#SFv[WcjF)Ho2[tD8`mh_fSho:i*&EXg6Kr'_`2e+87ckOW#[vX?*c=1&FORp_afPni8[bOv^am1@1T0<VpVV=DHoGjdsEsSQ$-NHg/B>W:h:M<$Uv9?+s?_bc8Tt#8vT'Qp/X7MM>n%c(bZg++]W*JeCWFnc24o7]_<VA5*];D;1W5h6`2Zd<=hCG&660UjS]AW6kV#Y.MbqHb9WI]e&(?_I6VM45B#6pa&].J?C<aHGW.kBSN;Q+AQl#:i*&EXuc+Q1wrfl2of>a7]_<Vn;!;-g%X^(5FG#'Cb*I<*uD4t<DRB(@*qHrsNDK3+>G_Tm*mc!YPXbLpN8Sqpa&Lk=0L8J`6Fe+k`HH'*ouA?5kAt/`L3/LPjRO,k)])gNI]EYD>RS7m*w^)NG]JJOdMQ8>KT`05sGXBsZI-JnA:]3!&uOJfV0tcE.PX6D?O+k,UDM!P%9?+!:6bafOBZblF=4dNnJm1+pBACb8<vkb8=!k^rNXwhtMTUgwkwWquQ=9!Spk,OFoKr1dK^&(M%_lgeSfQZE[Ji4wFoMFOu:H$Ahtt8IAe?#pKGg)F;1s7cdv*@6:JZ_PQiq9h!Xu3RpN>Q'5_2SLdkVgb_7AV[vw)=Lon^hmg(uhFVNW$/3.L>g%5^Y`;e_g$dF.b!t&B/CERCR$Jvf=_;?/T9Z5_/'ON(.-Yd%Kvv_b'j/Tq+OTlRo54O@]_OqYo&.sX3rgGa-kW7F@p9Y9e:F30`5gF;-+qI&i<-.Zh6p(o<Vw<j>@-@_2ssF=2UuolPhUuG.;g%:0T;CP7uV2]N;GrH-5ZG_QqX.#j@[/aZ:(a6VKPfe>^r7rb/1o@33w(J*!vi9THv)#Xmpsco&wbqA_35J0a76i:'mO.]C+V<sKF+G)X!F9#X'QCXHX@O49]=$<-($+:42-L#^9bu-[=3R5(;N'n?*o1qrkmwRi3;d&Wa0l4kp@VYI&$.C4g[L*1h!97DN)NfT@U:gmXj]5RHT9r>=,EJRH-RH+ioOG#jlt9/w;Eg5@9XM$q@A+iUF%/7t&+NI^4EDH0sB(%Lk*f'*lMk`HH3?JCn[6<UGS,%/=q>i7t[DHu5E>AVdF30?2BK&5(O4<r&@C4S5YI$%S;l8*CW]r&Jjn9Hr&MtoNq(L>D:RfXP2X?*d6ocf&Os1GgAsl:LcVaY*lD*qT3mpMQ$;>dF8tOY6F"
         else "Wd=^);N+vD7j[oaY(0qmtRVg]>!.$CDlhM:gpQ''3kaWX]1cowYCA)3c8[nRe#aiZhwRFvog8a_-O^/F'+oF.GT1]k+Fs#h,-pou`klLtT;>E=D3tL,37FY[s)Fhr]C?/hsk-D&g&t04FWO$3qrVU;JX?7nM;@jSr:n6kC8CqoCF6gPRW(2>r=HmmdUHH`F:)M`Gb8SssNsn`+_`2*4O3m9E.70OP:$#+h0XNF,FMGA/ceM7+VFjlYibh+U/`2h?-(hQOH^ba)N,,2<=4-i!TZ_1P2n-FgBJbJD]hqr]q'UjYb3mi4rR[eSg>-BGi`VU9;bZ48N#7lSdo(1UqEPfEk(-@9M!]Bh*$n^ghG0*S;io9gN=)`D7jl+_Tlji`0U5Wl+5LO':M!@5_VITUXW+iX)u:t;c#LOZX>FVaQuVe*U:Osh,=MpgjvD-qsWvdiL]WeeK1#HFlZEi^AbfGguX[t$1WlhkNA@&(u6?JW_5mT%8Wmp:915Z<J.cY1Jhc;Cf0mS*<>/s,1I:e^NQ9oFf1L4sAs@IG-;V>d8=-U^HmX)<W+Uc?h-P`?%LgK3#b'Z^]D0Sm:'fO-DLq6n;!;Hg%]N?5i(4GXHB-qXmF&B^I$EX-K>3KZCXWQ3/kWQ]j1G>Hn0C$LwXVKf.[*O>.r!;'9ePZ+A*RD^sDL9[+(oQU1Uu$]GIEUo&S],DM)1TqXs7D>H)6WN8@*6l+b5?86T'T/G<*RG7PDIhGINA^HQE51._t_1:nr*k/JbXpbo;iX#=hjZU6D*OIXB]o;1H4u$w!UIZ`-X^a5u)H;6EwOBGmg&A%c0_]Nn5Q7E[K=9>Ag>%d1/<W.8X@2.dNQVVDa@+>1Ita*v;DsN18UjS]AW7;BQ_LP=[f0W<9)&$R8Sa$@nlG=B&p:hrhW>M^f%;l-1i8&WHai];+rikpl9hRvo:2a,+:5!TFI:83REn``@Tfb%_@E&e+Y<09'7DN2UY%Hl3/<SQ,Z@w<0B[S7VDR[?d2lrac/<S^qZBgMR&g]U7`$A$_`CWDJSa=RPt$mXr$<s.A&0>^DQ@vIZC#i`'buo@2l_ZJDiLwa^B^Jo:d4<E(*uD4nQdq)^9ou7M>Ah:nYFN>ec8W>3jc4eYP^:'&o>!IF1JKG'FOf)qEnMJakO?[I(]mF*-[=8X5)#U?c$1Xl;cUEfGdY4;3rgGpVh-j75)$mdp!Q.Z<dr;@D^q.Vo<aVDVN6IQsAsF/NI`&YD_=,7TZEvblt!F7:p6UnSci[TIL+Rb[Xds!(>=f9C$&wwe%K,T")))
      else (if block < 48 then
       (if block < 47 then
        "]kI]i@Ld<ICIO4n#bFV''BQD2_mv!DttMQYgcC,rhLY316+Mi<]LqY^,j8Q3`:^nH7CV:L55DKI.ZhXkSE>4mrebLCKt%RM9KQTIP4IqqjCN]t!6Zo_C#/1`btrnlbuav=Z`MOfduPB,A1ZeiSf0qw*!_cD4<d#1,P,t[9A^T1^*-d34<abF4:1m)nJ^tpr<3q8`Fss<LB.cMiBU5oDd0j?p[_F6^pkuiHo]*rpFMP$1B4NunX5I`r#.30f%^Os[,u'>hQ&Uv6+-f189@ckgi.AS'.3GBCwi4[tHWn)d,4);F3p&H0BHXU/Rl(5HRAVdZAHV2o2+rsse_p.X$fv'qd5]><-$VPM[%AIDvP7EA/gweB`8((-ZZc[_RSW)o1j#?jVoY@)Sq;-hT`1N`%;&pDdErFL(cC>U,aQFD*:k$X#=i'4$up(,Dji:='R',pu(!Q,D+fY(05=J<a:EbTo(f;L8(K0QBO+dI5@&gV95OKVp`]Ef:Nri/'NpKR-vHl<G(Pu(YhJZhWig+Jd>'Ms^'nbr>bv#q/N/=,/P#/%hv6u<#9Q=mIS%38D>o'X%Ru]f3lo=o=I/?nF<A6KvXL.B9g0:(N9)t['4aF0_Y3N%Z:KTKIleKK`IC9XG5;929'.dN%5@JdQlJG%9cAb?uQu7q/?sG^!p;8Eb1HhieE5@[BM2Hh]k3r@M.q_*^@s`+?t,mCs%'=Dt]ZeMcn4!+qt$8Y*Mtpl+bWdQ$]+mD-r<TTQv79UM/(4^Z=@?^N!v`U_nU;?:-*.GQN/+c<kk_:Rpn$c+!ld7/Q5[sflbDKt`V*f'+/o^=Fo,]RZ3SrrhwT#$ah$*OOHvDsc^J`5gF;-+r;SiF8le<YuQC4pJ'dqJ7_<(Yi@3hcCg;m!q2_g(u8[,t?(PT;9r4J1u_S85lY<]SKK+WdO<D3F#)M9+2>wP!!tl<D-:c$Hqf.[2U+k+S3%%o8(1O.[/b;>^@Q-Vh-mv_5BH4sP<9pT]Ujn%?G(&$u,3BBE7G8G.$%eEmUni9?XW<H11!js(PdUEn,`'86ZkXHnwZ3[C8fm+;9w<P+0mV3HF`',!.^T_N`skl1J.N?;P(Kik7Eqpdn1%/eIbMP_KY`7Z1hit.w^U0$a.,&*2kHSm)CY4P9SP4OC1BDr;tvoW#djc<sl0N#_#Mu#EDkH2mf=TK^%2/_*M(9,woW-BgN2=(SAXW^GK!4P:^]+arEEd.-=s3Kks@oeNkY/Xr'iob]tZeR)Y[D[`vEE'f.J[?AC^](q;=SSi:[Dt>t6m1::V"
        else "LB0,;,`bUcL3f`[>]rm61.Ih*k/SeuBNS/aVTTGn^=1L5'uHrW.flH]dcn(tFVu)@iP@X[A3kSO+P_Y4jca(1`1rLGS)B,ig5RE]LSuiC>]<X6<]I*D.m=vS:5m`%Sf7%cY%WKpSq@nM=&3Z<+PCJ#sGnpA/Bu.[]Wj-Z_#&O#gqc&?#T2D4?u(/Ak:iLPF=,p>a,R@6VP=KbG[;tUTm-_cR@MQ[c7NA'&eP69@$lpY`5gEKQEM!`GZ<Av4<Z'6*uD4t<DRHMT]6gGqgfj(D33H^2Na-ssJgXQLB0O@S^XR[NGYC:32qQD5-,Ecr>pEkoBU2!`F^/7Cnvrv4i!(Ki@mNSP*5a4]QLia2k;iZZ`_TQejZXH30O@LK&=&8nJnFPt@h4ffsD*ihI9Jl;kiQr[n+nRK%(`?qeNYt9i)_(L_>dQnVUr,E5vb(dil(TC&j3.VZI/XH9BRVpDd1/C&u41mS[RGV%2qO:@2Tu,[=B2i+4mA'rw6_)+`[K`8&*]#i*lSoAqEh3Nuu8jg)99cC@w$B2tF+91`T5Q[f>g7>sMD5os$^2O)EqJD14XU$_<V:6+32CK%w]`NUcI3ZNcXtl`h1'P<uU>BD0S``<Wd;S&8tDp^Su2if']9QmT=/8D7a<WG[(Cf3V#5Vw@!5/*S;tM#.n0<3aQS2#$[a9!dR4uP-v6cvBV$PU8WAvtd$`$eX.+S)1I?Bi(&tHG^#fLG3_IR-Y;VNEG!8HmP+WJNPrA<MYp&m`J].wZvR7;FcP*%Ne'2cbl&7<^-)+qZ4mQ$^=S9P0P#<K@kSTQJo_^H`O>Bb7#*%?Keq0[7g$U3&S`&kcdtK==QpX$iA3RJJB=;s&NP^b,<@0EP1voBRf>*%2+$ARDv]Yb<;$FqHU9Bb7#*%?DXKLVm[2]5[YQ_wUHffm<&JmZm##F@``ws;glC+htpU[.DPi.Sd)6,qLtr@P,G7!UP!Qg<1F/J_W;v2EUdhN%b^scov3a(]hF$n!@v[T#hT0NIc.FE.QgF[T7Y_:WUJaD*qT3mpMT2&dga/r)*8Jb:QVt1[Qo-$H+?`WHeEC3&I;*qTRlVMN`Y/IncQg]AU-aQI:e:/Bu.[]`AcBgO!C.8h%]n-[AQ*$H5Qb]DMK4n-Ti&X(=*@9,aK'T$o=tWgYtI2OnL.')T*7C(lHX&#`%aO5c>?2l?[%4Q3K4H)`6d3T7(Iril2t9hRvo;KtXZI7(FYFWJFQ*@&Z77DO5a:6Fj]ZIu:&SjO[bkPo8j7DO5a:6Gp%ZVdeA8-EZaB(!Pq")
       else (if block < 49 then
        "SY2*jDcg^UY-kZhn(DDo:idl$J4Q!1OTAq5+]ZDrYYK89gB$6X,/8RV5AV@.5_?d6llH+GEbq>_M@&%!=e;Ym2#nMJB18X5ssH]1+nXN]?]nh+nbR`i]k[R$m9sHALWDXUZ^hgwJKp$bDvS#w5cO`,Y73h_/9A/v3p-n+U49n!@#pj]WiK`Ci*^6VIj7J:SsjoH1TsR@n9j?^=X!#GnfpW]L[I,>iKUjU@d7N`mi3f[[6]QhoUsv&i<2*GVRe=s^uLmWoS-FpSspo?R>[;)TNe!=<8`_q!=cvsPl]cD;lFCsiC:Kc+9cboae3lokaRAKiN#4:VwVX,,VH+1(s>R3JW+$7(`!,SKQPiRbSI^0VD6#RS8^0`AH+jAjd<GONK>Fb`5ZWlRW(v'Cd^$6;?;4-tI,URglhLNfI%hiW8.jVidIlr[9`6kN(BDE;f#TD0^(REl-R=wEFwKD6LI)@GlgwL>WHY6`lCu/e3;*,2oc7H=hWw&IK<opQk=pWd1bW0+M#HPqb),T/C!-KW7nidW811Cj*XPB$q%>$`7wZA(^$1rmM)gth;CCYFW!V$Wj;L=YACl]Rgm<]T[te;t/v4($`sp=<CW2C-dE?o+'IHJ(N9^dpS^4pEmUn;BDZNB:T;H%]fg8kb_4Zn7ln1.E=/-$ZUG,Zq(b`[%)49jQ0>,YI&(sQJp8,F`d+B0EI!D!sO'kI89)C4&vlB@'#AX64BCWd>_QHSVh(F5tK@cT*vrWsiP5X+afA)8h,V>Ms3dg!]gs_8E9.Z,`%G6<;gSMw,#r))D]K5=TUY=*IL'gXEq'rY*50QDr''^-il[j',8$EI>!.MA!cM-k,VNFO)`FfONk];Ki`@,B>H1]w>P,Ls$UT328+[(DVOs;gZK-P0F>q_5FWhKNL.sd:F-'qH<;3a&c6_Et?foHEiR.5a:TT0n_)b(3aA[/I:E]/hQ?Vj!l87StOe9Of2of,0iQ*odaf=$Mc;S-_4<p6^>J2tV&S!e#e5<j=%WLS@_wUNNF:9t9O,.W`&F$Fqf!a*Teo-_]P.eN7@*]D@99_UmH4nvW%$VtCH0glpM,/.I,<:MiECvc%Yk/9#=:eDV0l8e7TLYE-*k>mBiggpM72*XHL?$K&7*a<RUIA5q^_=TB>V5T['0P:Qe_-qFP6;ER''M8Bm(W'$+/$JAO'HYeIAgF_]k#8UEEF3^'J6?wl$$*BbeJ3Z2`B6C2g3e.gqg0v]k7oXOR1G-DQY1NWnpew4pt9b%_w2<O&FU+c'ooP+KQ+vLDR5+:eJh."
        else (if block < 50 then
         "CFG>$m880Q^C[3!*;-A)!oWqfUv)8=lG=&c!!'^6!%R3Ym>`65Gfvn(k!#9`;5Ytr8R#.UF@YBuPdZ&THlN'!)*/b5aWD5r#wJWX#'#cg!%MF(7ev*A=6:?k$]ootc_^,A-]?w9<&R?Rl=!>FjC<To7u?3EXZDO/1uARc3fE#C<&hnXHkqd31ukBt(X_oWe8(VdQdBYia>?@7AuWe'fV$!akg=*u>]!85D/QP*kD/`-N]u>P8@D*WFnbWGkLUJIV6.#o,FOK=KmL>7l6Au$Vn8aFc$N!N?37__$!%hPB[5QXe95I/<<NIF(LP2GR_C2wLL_hfd$hcQ&onN8l;72A[PvKDP*`4*9FW$!@::MtA0*K5/;B=F7m_XaA,oo0+rpRfHG74*^:PT.iwFISIn3H)ZZjQG/!g0_T;*-e$FpX23bCl9P)DthNXAi3$]`T/st4[>tsff7J-9mSd!%+:K/UcOV$WZqf#<+BIE0WPiii)Wa5K2Hf^:C7&lgcwP93@q9fD9q%[Z/mf%_NmN5+@VZRt/tVHCDv5]>HFG6gvAG7$,C$@k)>8XM'-nV4]GopVAY@#]A<hu<ji0%4c*eZ:2lok7EWtV0KN[_W`c:_Wk8@$TICL[lM1J<fhN.nKT=/1`P>&1co4<!!b3.]X7f5tM5S1S3KJ+IGT+Vh0R)85nrc]p%wp%DE@BPn%[t&GTbYRwO6T(L>IscI:2H*k7W=:7AR/fdCht0bTUGfZK%i:fs0V4i!(Xff?M`Ov^nq*nF@PJrM8qW(M>7'j/`kj8AwSkea8c)Fc#h;#2EL+:>^W1@a5gsAsF/NIf'>EQ^>v]lFoVJ1u_S85o%n]q>vE',[T#pK;47&X[J!'V??]8'FNQQcVV8-m>BVgb5-@Z!+Bw.Xf22''sr@cc9]A&r<EDpbtb[jUZ([731kGTg*7I=rQRE_IB@QYm,w,AsrPJ1Mep#-C@c!JHC=UfMV70?[rc3rMdpmgI$BQO-ICKd'(taM1D6e&$toRP54!jrW(EK=;/$mD5LE@8RNNLam_*Ss5^aC,WJ+oL'*=lR<.->MF9K!:IJDwHFlhuJG+Frhf$`90Z(JWr>>`Ja'3AqbYf([apAC`FEFEWJ53L1(]k84Q-61AP^:mEoGj*n(>s.s(Uags(0FP,#[][9+^A3)6AAwualpB!^fma*#/]lEJQ_JZ44XEa$b)EmPG*0v06>mnS%99+?1l9gj7u$O_PtvlI*Us3]oOBfj8GWV0ag1(PjwmJg*%E>J4Q!G!Td,$,5F?Dow@+O:1m=I"
         else "])hm[.wYOlmkvTiinq4hEFoZc?i@v6nRdQk:*':vI[t*#;:i8>,ktP=%fnpN?Jv^jo%tN=-DBuB8jS8iokC%SFV=n@p%OE.'F-T.PW0Y8#H]m-8ge-=Qg@)K9?XtJH50<LoDG9MS.H5>D?K@KJDpFXln05i&tb6-__o'r2^6jFe>t9$9?XtjH54^tq[v=8l+1q)elmbt.tTp$_7G36n>tN+7k?HcAAC)2B9eu]mk-$ak2oe6Z!7Xa`'Je%N&oGPodTM8u3@aJ4O4:q2b2*vG)Yr4ef((m@<(kKP:Z?u-+sbDiW[O(O7(lAG5&rb?KqXC'*<Fo3^r^=Yu=ODt]gj_BT4w.6d8aE'//r*VWvCHdv#)6g<)n03r@2XO<^+r!,>Z?&+L_dIX2S&FwdNfjEWp<p]w_e_R$d%+no=/rfd^jAuJg0tQwkB9%qNgm@51s5p5j[`NpX#C<l[YN1nk89*llN*r,4s+fpwXT).'+jamJXpvwcu6@Z?VUFG.Jk`hON1k8U8hO=i4An6?:W6+PZkO$L8$MrN%07Z9G.I!hqB14KWDCuO3<<v_OseVch*rWv#aDgP_fA8K7Ggj9/A2A5j)friS@:^WcUnJ`WG@=gn=UX0V/m2[AI4ccJ):vPY#!,@]YhIc`u$w!UI[*:hU<<dZkp!bs*?_H3jA)U*]iVH@jGEs@=9>@;>.D#T:7u#pmq6[rTmYALjGJctb08fK$C+;AJQZ6ilH$h<9?Y!`H5dJKa?WX'Wjn,uX>Jf^^He>Tep-9(gDP9fV'4td>aCph#9M,onKTIuY/m^:ec6=b,uC)i<Q!IC:8#vQnW!;mqJFU[,[iIkLEWXou#n4c-.ZKqpICeT0cOK6CqH?:A2LnnfZA=qTtZ0h85omR^%@L-71.>A`[NQCm'a!jt7,u[3t31CFW#BJT_DWgo:?Z/V(w*LGQd][aP,Ml3p%VYP&w@DkpkLTre$]X^Ti:_Kp+=`-D*)A8jS8jFj1pgFVF214Yf-aTJ7>9U<[w6Z_#[TIi8CBElfS)F/1VF$KP0#$?o8bJV]H6rAn8m'&u@l'A3YQLBke-X?*jWEWmAQpi*X5bg@$7-JdJm5FJ7+.tTs-5,&v-b%Z)`X*EM^5,']Ap!$9?MM&W9FU6(4NN&fK<:m/U,$+$-=%Et),0bGb>q7^W-*[d8m6R;&3tEq8LXe7ZsE&/jVQNGodmFmXpFFR#]XJ0e)5mgpX'+;#qFK*_'j/cfT^BUSsRb&:VurL>-HS<#H`/QX.@H>A&n.BI?E%n'F,UY0AI)Do"))))
     else (if block < 56 then
      (if block < 53 then
       (if block < 52 then
        ".tXbs'm,&b,b=9s'Df)7t'+s@nt&>ODID]D2$R;$rF-'7kMNS8VkI2UN+<uc`9e3>CQaepfjqM5D?IW/2+?ZiV*?o#tq,s$$`H75^HQ=8JW7]v!RYXeAD*l#YqvoO`<rHuEYH5EsaeGkSC+l6$KPs0=`-Qn[L)K(E%bVCG@aSZsklYC+XTG-l+hN>t/GO.XdtfNoSK]11aPo1T,$<iqr`wXK$sGpankfPWbK%5h2t]qjj^hA68p[w7[T./>4>KWW)-0v.g4/wKr9ItNhZZ,C31wki)`n6G]GmNiiVt=tHWf^>2U+YGU_Vq,UDFs6TV2u-[7c/#1'InkX(MBp+/T]2-gp>cH1YVHXi2hg;s*m:IC0>U>5/bceY1b_42EP#DWgWR;qXL,6@L*7KlLh$ITVwUiP.+b#LB=:8I+nsn?gL@`Otq7EY8RRS*Et0e7Rup<_a',_1F-_Rm5oKl8@7c:fTRt1+2qi^H9MX(>7@.M&koE+$FKX$t--W[+S9kwAlY,3%/>[[6k_tpZWXXcp8).m,?XjBB@1g&vfrs_L+V;c;t<Ss%r)J#'@9ftGfTY$e:(`Z!Qpto@ATrD.YM:j5Ggt`T%gq-(N!Cehh]h*9HMT$5=(-XQA1O+rnt5=qj<U#I,-Pd>@')cKuX@k[WFN(#lLoRYi1TE?G5qQ#QgAWJ6]DSI:ZX0W98.?`%[q*Mcv$ttmpAb6+@^W1i_$u_N*?Gq00%5jlh&ml(Y,76+]9'2B[Q_n9>q4sP7!/(#vN<Fttb/*f`D9m2E9?MW5#3_og]@W`e`c?`E,abd/*=%vV3<]mX<i>3eQHMElEc^//^=I/mRl-L(&%!HH&>Iwf80n8e8#Z'O-+O$flqOUFO.b='4;U+q7>rA%pp+[6=E+tit1(>kWJ2Qjgpslr#SS:dC3hvNlqSwC=damqdj/1uN8NmOBmLr0.4BW?#UujPH$4bZ1HMY.kk<uK?6f->Ldpq/6v+JCe#W`4DP3s[cs8qMm6vc)eFAL)3*Rd$pgaeJ1'J0qf1(7lp:ZCPpNhX[.E`D.71+4N(s7QHs_9++]P'qsFR>;9*8*S^eFXc5s<iG!rbfAb>`W^P>viuogQ23RJ,4T/<[[DKr5MRqn^W+3g?&hp<e=b(.-_*)#=`@t$ZV7'+cjA+`m_8wobN>SW@CKon5:Xm1&TwZ!Q/;IG17'&&vlUAWQE@B;nqh/%$?VN&l=CoH9]mPJt+5%4Vr)M<`?8+ZL`=]W.<R+rPjidbPQE*b7R(PaN(7815MvIZQlm1=qADJLDlh_"
        else "'*FPS<-CO90%V$F(Qi6J2.R9#l!3).=4)_w<Fpg('fl;$*(!p2=Mb&8Y#XE+m]8ePikVMIa4*sN,q_t.EsE%o<jHKgD(8wq7V/;i%o=?@qGU=^SV/^LZSv0]cn9=r3mvKA5IX4fVkRX2l8gp@p4i?'I9na:N&n=t)HJcC5B<@-.+fCw>/olRsi2D0O/[l!)*/fL8;+egowfGfh0%<%72I/!/h*`OOvtC!:UB:&jObQDTPhRnp3[(ZFUnh7.*3Y+Li.=&o.IiNq4%DQI)Cd8;K=%ZaIAk+l[Q+tc[?QVKduLlrwDk7D=F_0Gkw9b4wIj9E=V8S.4w4J'8`fY2;!Q.OUi3rO]/N2M#uLR4;TdLnub1rH!Z/!nB3Rh12)88ZP/qJln05eUj$donk:d@O0jLc[5BXZOtNw<dg:B1thPf<397u3Iq$wR#H#rIa?]+Ln:(n+*<0Ct3f)b*FUiSEhq.Q[A[.6;U@[>:Wk[GbH*jAe3f)b6FUSS9cFk2g:5QRv$R?9eES8EOtc]ghcPqd=_ZRH8riCS3I&LrNA0P-OOQ]vJ_*P-f(?c0^^E=>ceJ0gZ1W+ALL$40Gc*R!>2k3Q_s5h9LLhm_j//eEU*Vh#SjIlUfP,oOV]5p!B$67#GabN*_8eLeA1f#i5a-7i,)0=GG'%L;+ffoXJ2Oh)86><*,9&2b,R)f5:EqoVD1XC[;*8pCd,O#B4KKcEYehjhk'9@maAO!wv=(8)@a/=rqmR`DYG2*V9IPj8uC$q@s,U8Ew&kP?Yi4<%L/We(Z+X7O.l=+Dp4PtpF3-Ull!NF.DsYN11!vR*S_&jJSCii)))V9TaGF&?RD2,b2LE!vuC4Fw%_l=aSY`c.s1PSG@90Rr.1VAiACFk(bsvkJ$39aCv.r4N5!VKN1UpF42^B0,F,T^*4a<u%58w+2PL.E@q+Qj4UZuBo6A+,G$L.t[<ZrQ3C29H3qIVbLS+$P5g1V+.e+=S;e1XQXJ-$LDATXvm[!-Ja4_U4kmTd_<%d)KYMsV_UHD2-OEi`H+Pd8g5m*QagtO&W5#1CSg3q&$(0a'/aT1V.Pp%VZti)hwI,>=Jq<QEpM0i(p5Hq>3S@_-rX!EGS0OEJ`b`9R&<4>$kTKfiL@u2b1XY;c7hWa_4'@Db!@_P%w<tKW0Z6(<;CjhD8^>mi^eZn=t^6>UKQW#JOF/V:eQa0M=N6KI4u')H+EL_*gqf[DPP?$oN1a[Ol>lZw(Y0%aV6r1Rk@C?.S.,?h$%`[4c3XNatg,c'.o%+P4f2ZgqK1Ru>ai")
       else (if block < 54 then
        "a[vFCN@Y&j3W/W3&.,Bv9WQB1/FjKK#sO!,8Mrpo%ihXpV<wR^Bgpee1Yigr+tNVS^$[$:?1UM[GjtfV+up+:b,VZbViRHPRW6B2A?!t]G6Q3,^W(LfGQl0V5U2iqGUtCTHqZwM$S63)kS63X6wmk/ZDD=I3LtF?8v]Bg=I2R_iU&eh7%tV3ktQ]V4Tk-XbL69#LwqI4+Fg&>D>VA!@Z/Xf:>C&wFW!4`(EQIKW&.RO2WCeO>n.ju(^7#heN'+;RP5SUaW+h_ck7T#M@;cV'FOc#>#2i8-9#RXFn&US0?']DLSTYPM'*dj4n1<tRu>qk:8Oc8kDoa`C3u#FKY,KM#t8F(+gv;;b(t=?L+^r90#JU><2t:lJi-X,g^a6fmD?23B?Te.g02[QUl8nQ<l4$cQW`&bPHCo3#XZC>NFK`^)wtid[k/pc?%YK,9E8Zho,Qs'FC(#6+@i*hChJYVL<T^k4_!6@!:lp<<d8wvMKbj:m#;<6?w5K#;$,h>G@Wcp&`%;8-J_l@A5**8-lYJTQvodj9_,;HNmQ.sGUTJ<P!OdA'U)A'>).i4XRb1DM4NhKNQA`+07o+7?,uLbRLCfIFejM(_1IpiXW(?-KX%$Y]2m]b7bw,ri?^G`C(J3DV/JW'1VUYloJ4@QJ0;J,Te.CeXm5@%?k,<#]Gp&=FW%r(Y&Ym.2;ud1]tu@INVwQ_`#sk?G[K[,q>l0(#cv+=j@J'/L5Xr%5*j+9T&8FHoXL42FP4Tj]hnm03nlbd@4_P+[-a]h.,F=H%o'2E22=@XqsT*^a:X6_>.Ym--2Z`?GL[Zn)F;1rZ:4t-_TL[Q:tLd?VXPn`0?u,n(MXD;=!X*B@n7HhRt/i7I&8je(QN-IY&Yt#2<*+V.$nCiKZ!/H/7eO5*LFHuILv,d1Wp-#@Am<Cq,<dB8MQq1_G^kNZXcTf8?'N$#<wpS#(<I'tFeF-0qQ?:t$'jG&HB`v(cvuf^/,^8F5GBWnMn$sZtSN3FV+7wHXN7q])=tNc7#q-SHgDk[CckRA:313>2`KI@]l:6n*YN+R9$E9dBPN6C9(G'31a)`2]l#OEK,_-8US[8.wX3-4mfKs0%m;=c?;bq)&R4K*u.%HIH4vAq2ka&ilNW>seBCbLs:F:^Wi6sZ7-/U$![EQLr@[XkmFD5`lQ&k@[%,08gN3`*$sS(seB@'X@-?ZW2(C.$ISD9S%^`r,o&9NEFUd,5OELv0^nK$j.]E5(!Lw%NT]ckFU?V4G5$_bC9_l_4KHYtq*'Y_DBuAXF;Dc1&.bph"
        else (if block < 55 then
         "@h)*K$<FdC5`]?7dGUjQ2L32!aA<e]iI9t]p`][C6A+I?[kI,MUF_&idUEMP!w`.Ttdi(iO:^ct##._T#XZEZ_I1`V5GDhIM45s<1Zk_3X(LP.X7e,dnD:<t-`<@2J;b.7UJa.wUJm4p0Go3s*+Hc/3(.K*3LHWtTmDkh%sQnNFruV-AZU/l>r.1v7^v`fTnD)mb]DU.`e14M*T$BJEV1oh]itb@d@Zg`ep/'ud,$cHm)JDd&2*Cb$?)rGRNStuYSeQK$(W1(:KX%1A0FHWcankcb,ORi[ppsTiH9KSiuE*F!-+FWm)kVK$Me#%[kHO[USq!G_SV7q'?SM-m3ZH/TUMP./B3U@&.[c2M4Hn/O%tk`h-7%2QC/1.r/P+HKICM4>o$->UV^7vN5PMXtnwY.e?TQqOw@pp8OwL(IHo_q&/LFNN6;YdPSg7?%iJl5M8TL^0^sB5?a/i'hpR;-CK3[b/NhC/#%/.T;U[?%A+Knw3H4PvV76uGjV$is7(iYPfEt5j*=ZBK6d=%i`Sd/?7-bo7afOTR*fp/43oXuS&,'ssH'a6Od7EX@!PAp=E6T@-&]VkkTBU(OstbQ?agcp3+`H3m3oXv,&,(@SH'a6OkXc(]a7VHuOV7wK[nhkg^o1b*Ubq*$jWP$Nsc*#[*rRGRit#MBBZCb]LNCNRInpa@pZ&!/9KLP64KSqaXXv[l8GJW<H:%71Ufm+p.N:&[UgMLL+-3#&2c^2SB-g3:l>LsX^sU`E(@<hhYwZbFCQ;4JTK1<gKQ@JtbthNnVVe/7Jl8;HK$uBHRwen8,+n=6dX5wfR&H'33od*2f'll77wjU%q1#v<(,V9W5=BcdWEI_`EgO<1UmKLXV?u3bh[cie_3>`)UnQ>2e.070P)aign7BYd$Gpu7ZWHZ4:cik[oV(bu%JkS^7Q)(2so9*;qf2`1TwYeW2)JcM?`bsKM1;JtjV(LZ7U!rI&FGk^<=S?6mi8`8*KPKQOd?F7jV(ec7XF2j:wk:@c!G!CJ_(1$Si/'(DA*K;P5Ct8+eePnMAtVM'-c-8b=KuMf-W[nZ`)Zng$59[]2Zpd4aj`%_m.qF4v2hM&c26g.`XQX6l-BOON;(0MRo*k-wr:SD#cWrCS72u[VUabU$JEo+gEON2f5ZvV&F!(]V5ta/cXH([Z5jZUgRE`f*MmCU%WwJ7lT;%6B9As_k>4-#]Qkq:;23Wf`=dALOkd:LMBsK9!3K`SO[<e_Q+&kHkwKKMJRU(MQD+i5_G.;7Uju:<,cdU:*W+i,?a4F=GSwV"
         else "MIXES`>+XL5WQE,4nw0+C_`G]l%]f,+U!NPla9cslnS^VI8,(=CURQ*1.(_iU(%F*o)E5a5wt'@ndc:]e[dvnq2SfbbkqFwt&mNUA-)[hW=prQ5n^tVe]5X-</oX<teYh9R!1<SANW8w.Ro6l835jvLf>g]i+b6$Tv+aS^H=_>WM/l[KH$O?an>6(k=W5Oi_n/pK_=Rpst;+`E<w3oE<w3q&,/SvH8VDBQC/=2nZC1_p3!Le&AFNKqW60@[t?9v;Vw;<FUA>uG6elQeM8r-FvL^HC7L1@poXqwpKXpa1d[1'V:gMPD;o`?YcGC#1i.X@YWLTT5&5EW-+j-DWhEBK03tqib>i($@NV*bgA(iN`X5UGqB?:J'_b*BEk'-jr]bRfTD$9$6i]fbUs`ip'[60,O)2APT3!=ehn@b('^<Ye'^S0F6!sf1e_`6.l?;6AM2p?pE]_.8bh)N&/FHQWb?GY1po5D/1QKAnq)Vc.C)vWA7A*,]CMJ(`trU(jLY:hh[sl<(7W!wmMphirawueKMJ>j33[+JQh,G2*V5C'.:?sB.*=9*;Z%uvoJ)(#N`O2$q5ZqRj,wXeUW7h>ALg_3[G7E]3';#C,BMu(*[vh%WY?w-(FWf&YO<=j8SJl[@ku[ejFuwQ<h&Wp#mM/L4OZGG[E7E:s4KiiXrXTXc*nr?be>1n2IVfTQWJFZsqcGK56.8T``nI=m6<X8WKWgAL+osu6nTX8vsYEH94=,&$o3WndbE(NtKYks%gZBX;eL#<[[wh_$P1U:O2+d:%161[;pkbdQCB$SNM_/NAqr;vY(AYu_l;%Q%`3OID)N?T./BPj-Y&02,QWH(A5ec;Jdp%V*3U&^dI2!nmAX(35+amTHe3tR2Je_Vsmv;frVAmo@l5&E4Im8XeMlHZHqTlsAN!k2gec??=6&B)oi=]8F5_>n05_XC,JWgpN5(aF=QQTp>ecn/3SRqFB3vU.*i.ATD_bYoYiTa&/l54<`edlYgS&Jh[?!Wi;68Un#E]$IA#koSVgtYV=N63)&/>Z=,Khch9(1_bZR)P#Wpr9OX%=pquCc`L.178i_l8S+rc0nN''cO9]UNKel-Q*1?GM5v<M@l[EMIf;]PP*0J%9g@!4Wk-BOY.9H$S5I/'#5Y;V)9/e!:t`kkDi:O-D<vko4;TYVhTYeq&RvVTtB[t-=O9n&Vv[.HfLj0hIuc_9AoQQ+2jbVbval1s#-a]+m:1D^Hq^0<c5@dpZD`X_bMfj:-0A:<=wS[*6Q62[j;^h!d?e28+&td;MA/e")))
      else (if block < 58 then
       (if block < 57 then
        "5gL)%sH+bBI4W^k-ec/G9N(7T_9rZR9%LAY<>%`F2J;k.'-$4FQlKAfc%6!:;HIR7il<W&eguQ]#vGGaN+3_72#lc+kATcu*?o$)GPGRVt7h!V)CnYaOch&rNCTW8hD_CT(B7v/fQSCQ6=)*_/epa.ra-n_9[G,/7^Xg''2>hE.JD*Y1jl#UsUFspSJfO#QG1bM.Uf_v$GE,g)t>hrq2S</aeH42SP3H_;L([iU%DU7G9CLVt%Qa8h'gLgI?HZv@1sRf!!(bC!Ki/1c8k&m,=[$*GaP8utL@D4W&u8k@iSfYcHHS7M'c?b`[6hSjt1K&#3iqJ:bI3h#d<wG3Mj5ER5J61bMND[/?]_.aA%@<>S3$'B+l5k/EY;,;]@W7`=eorb+/nFrED4h,,0:#6NQUm$]^+`NaqHR9*>5T>l*m@=7p`+5=F4nE2jl2DC0@4$^33#mQTPS(*,e#tqwqD6PnY:5[Ar,._$cA4=$gZdDG=<Nev-v`'[M[*IW)`!L2@+tl/+vsM.kqe5k,?B*$n^P]5pEFW@)/@k_Y7>PIOWcc-t[03<(^Ae&W'4i`K!#7],ZFJ^2@6n(`hcqI.jdc36`i11(oH9!6,RH=U;DDIT(/eNp.,5lLYGi8fL22;q+&6#@:Cn1BjYZ&Xi))b<ecv%FvoY)8^LDQ:%5O6uX!@j42=iQvk_4wVO?%Z'S6R&N9dBB5!@K9^q+][GoHh*gS_Bn1=W<XL[bU8WR$Sl^^q!p`&u+DT[YcZvT&,>k0jwi+W^D20eQ6BFkAlWls^an`W@`Eij$qHvE$UfJP)_du;VlLQ<$`c42lGcVY2>?U=:HZEOCpIPlbWQDrPaA27#'(qT%Rq0o%Dq!Nt-XGe0ikogPWM9./!(FvAF2+RZ9VlARsmG($s@skVEPf-j$bR^:Nhf:<-IJeSVXbJ.dP0PMW0V%K_rKA^:t#N&W'2Jp;iOF1wN#wmkOb!2SOqhFC`%ASlt.6it;%ht%,omFuwKmdY6lMUD=J6(LWKS)jE]S3Cgsn+t!d*.ni-BFeWhLYuHZw:X8*.qwIa3KQ_jhT:V)NiGO@JLDm.[,l<7U<#FQc'>,&vf8nF!SD)5lBiH[u:_1v(ep7T9<l&lE4_tCY^_fF:^_Ugj2ZLvvFEt3=4!%d!pa%-AEJRt`diTp82-poJJ#6%:!$$G-N`?SL(]qO4O.1Cq8w0q]R-MW?-4bp886XHRmUlle&[>/5!#lupsE,MSh,]%ZcEr]F_RRi`!%B:n2v;v5D79_l8a#oF&6jYac_I?e5!rF<"
        else "7(:aO7r;[ID5^D2`P0p<USOSoD(bo*'8.KUJVck5`XJegp1#?*7?vAv,55J%2ve>IOvn]A;_dY%6IJfYUb&P28L?;!YwIJS9dTXk7)f1eF!/LOs@5'FfeV[h:ZI)@:,Yn!6NU24f-Op02K$E.a`8&4%8a:GP/^N2p4F$a$^-g`QD==aT17(9eq,S2-72/.9(3g*F!M+o?hMpHtq'j)@lT]KoVKA!J+>>;V=$aB!*<'S!EcQ$>.'k=efu7`3r<<&[JGH#49du7mNRaWRv'IPPdBS:twoA4FW%k[pghdqB5]OoPO+;i.Gq+talKlh!6<.A)uh=Fl.^8t+p.c6Eahg9^X'/]o6evc/VmSwn&8)-WSa]FFV`w=N`DH>WkH8a>:BoC=XM8%69-IqYMT;6^X((r*LmY?].T>!D#V[EVjTNT:[&fF0>R#V]]ZK>].fs=0j>wPV!+Q?C3)K#!-U[[4<f4FB:%bCE2GX+qAXkgaP4'0@SZ]t39Ph**M/vG[Z^76o7%;-IeTH'3#Lf&f^f$UN>C=3<1()CUnLsTU.m_kWn,Q1a>3h)U[613ZbXkSIZNmO[33K4lh:KA:Qn66_$wg$etghSWq=EmnOe25Y.:Z-gr_;Yd^dJW_%0[MOQA2!PG8w%6vEXO<6b>h=jH*fN',Sm)w5YnD'/tNh+dli<dw!4aT[B,^'.ENEs_]T-0ZB/AA!Q5'l%jIFNtVEC?PXjQfSGg2`'g'svi%`nNwZWjTDHJ*k0R4&Z6Y6QD=3IjVEjD;cH1`oEnSUD_[2w;d_]1cQQEV_32LM4$1L7)?'dM6nn_glw>u6dwhjU#N&vl@9otDj#c[2L=@?$+Mb(Tbj;k=G(VMCrlBu4s9M%1]Vc<m'SE?*Fw^OIb<$=Z;l[%*5uOom5vYP07B,O08^OfU1msIZIWj#41!LgfK!%]>FV@,=!2Rn-;%P>sB!A.FeXT`pi3V<OmFAgpV!^CfgkM3M#75V)r[&A]4%84:doet66MuW0h$e>#GbIev!Wm?02!dmDsMi`>l%35lOg0?-pYAhgc%Vc^Eka@%O.q)+FT,FlD/./kAWA[q^V]Mb0X=`a5GOkalH8.;CL^;7LZ`BPq=hE%!iNE%,cj]BNc]s/'eN_Eno6AsB!J?$806d9qi)#B/Y#vwW.@mdg>n730.=M_+$oD4g6*0+$fd[t;RRkdh]Q!a<_WUQ809hJNOCgh'.=o6.hk]!p&[S'fB[pM)2j%RQ+T_[i6nQT6]<@Q4<1.[a[k41a^V.<$h'$JF4(..OV:9I]4<^a")
       else (if block < 59 then
        "_ruP]Osv_?Ot(pIK&/]#-;7.EAt>EZkX>1kqN*Yn_T/]6L%f;c0&%ZCMYI_*,ChmvHhGhSV4uY,+!7vQkRRRUP(w(u*0D/TkG`1hg>cFPL_ZE!c1f>lgk:tn7.u<#W(Kc8?&?hDS,&F-E,_0:D0f`.dUIX1Y,O'?g@%4B7AD&PV%6Nao.6kiD1<Os&50*o#7NIo0p=E(1c#-EsWReI#0B<k^j?,`KVjNAsUUsGa`4F@+!$h$n7lekYbV!j1ja]h3#b:KrRj]GK9S=S23_O;!:*H,F#U_$S=LdKgCPO%+ueqpZ8T3+8*uY+9Y/bQ^X<^m5;E>UUe.DvVwlOn;.MOoV2Q]t3*Z]qsT>o8d&ddNghaYa>X'EotM'j?*S]L+D3WjJfR/j(q2Evd5!VRY-3PZ2Zgs]'1BtTeClqlpL2jMoln[v4`eFGiTM90qitK93s3tAkhnl:.d`MMndWBpUr,eAGlVa)lbk$25JtkX.YOB1^QkHF)B,l1Ko1tlAs83SBFV@R/!;7lV<v*-$:XCu8O`**Q6T(;1CoT]PnJ@&@2(Pl'B-U,1oX`qR7>tn]hSa8]!BljuQsqdJ*hdm`bLW0I9emIV.i])1!UC,M1[bLt8iM)[N+*;9[:::kX^$r`l'CF#bk.n$KDF#aOG!K(r]5qjD7*WKQ?VEAMHaWT08_-`3Vu$jEphDA/@a?ZQ9qVhq4/uN&Ieam!R<9LHsXQ9(L0D'l7WaaDXEVr+V>$Q(.BeZ_+YK=l:*8;In&GwS1?Nm0i`_`;84+T$JdsC&NAVj@fYuH6PEE9S1J<>U@L!#*AT>N6clTi;kI.jD)-bBP5>`C!<XYR2kCKi@o!STc:R&,B5pl&L3lDITAt_m(Q'>.lEoR3=9&Jr'sTC`MP$=;rC'Z>cH()*_GaNEM$a5i!oe?Wk#*Km.0=uTt/0M2-YUTW,%fpD4<1C2IXJ1.CE@!eilGUG>n8`@_[:_cTe,+Jr<t4*IX@+B6mV4-Nb`j=)2_!:+5BOemjEOWo%blRPr9_hN2fbl0.JVl&$.5U.dt),qK1G=p8qKicD]P`k(R@!21,*][6G+NS#-1(rH+[v6-Kp5E_J#-Po!g9J2M[:$8,Xh>8d0Y%'Egf#Rk)Sc.h.gUe)_V-j8PV4=!&2M-mAiISAnClk?nVXvr.<[&6BXOcP&0fam=CfB&#Vo(.&=B8?u=s4%Pr*:rPk*&eQR*NkI9=/R$dhQs1ai%Vp0iuDa+C7<lv+CMw)a;/bS@_U>C.1vd%>i)5E%UmAhQ(m'8,02@=UjM<k"
        else (if block < 60 then
         "CCsGm&hu=T1;Uht(7@MW`fhJgH-<7?22-0X)k&YHS.[]V4>2`M]K/lGaX2=L?;U`vhtB6cH:7-QoM.u:$aF`2c/T$S';8JB-2TJ!_HXI[%;r4m):RwF]<X-MRPnQ0=)qhkF(e+%>h]4ndar8L5%&.:#h(^[omPJi^CvM*O,Z)t%=rSTr<aSnW_++D$(-=c^UeG=f+TN$<`3N#Oo:N(aA73pW8E`a?opc)fLjYwQ]p:a2SlN/MHc4G7%cNCewCoie^fL>!(CaP[9oZ0Dww>oW>E?<8ibIQ_)lj3TBGpiZ5Vkq*Jq/)V75Ytap9>gCWJD[(^34#SqdPsH0@3'[L4c&q1>-;85o%Pp%aB`9J/>EN,T9+p3bc^!`4V<*C1XY=03Vd&PFsmcR(L<SaBhtoS<rPLAErVpd!vv&gZo^KB/]+H:Y>'DBTR8X-s7vi4vq/8mk%PTB@Ps8`)W1'&ODsFZ.V^>HM;B#d<r_C-&[ufeP'wlOIZg@qe^W#r0CY64*j0`L/S&K>?%r1HCfQ&vr2/Xa%+UH6uMQnkf4K4gqTG9/kqf#-W85-i9;&,loB8COk8t$)Au%eX8VI_=5PN+8dhI8jZ0/9eXsv7.d3r^JG)/O`1%R9kVpPkRgK7GEw9'55BK$Pu>gAKfhc8KYJ`<,-?htY:C,jr^Qjme/eXw?P:Knn`9w<r%&n:K?8Ip1M!CWX-IklAueuC2>k`IJAa=&=X^W]@4t(vF&5+]V&Y85B=XIPBsnJnB=aZ)Q,2I7X^#^M-3'KRpMdPo.NV^C-32)G]W).+#=2K9$1ekJl,5.[(H]E2^2ogs/LiXQDCK?s!95'ts`HS7.OJdc-UG'OCns.j/9D6gfl5?kglqo!9OV($m#5u^]@A529dc[JJDB'r7S=0j2Khqn[S%;qB?8tp)=qTlN9ag6YKwZ@Y;,Nb]@^PEge;/H(IV(pdbs%*>a^0eE@po9Cr-/qDH)2N/,Z;m%3)0hT0KFE$&mas[P,lA?F=QT9*-m#auVsf+KP5^GaTin:'MTif1>54H.cqgR0fqG#_+?2DHuvkAR^FdTftZ964^7SFU3F&A.hP`4gE<l#_hP)DIK(/DVkt8#,]MN>SF4bFX'26[S+XPhvXo_m#E.ABvo>aCI+!K50d5G[o>O]kHS6$^HQ5O*VTZ8]B$:c`8:^8Gr;W=c3/8n4;f0^1Rop?%-1RbilD2L]B>AEb+b'*]>HQpbD?['K.M(#DK6akO5`qVAoj2jbw^?.!QjmZ#j7O#O:AArU#jAC;`?jvL;SOQnEDu%"
         else "dcF8F'W]I5#,]wEd,k/265dLL$7C(qnpH#L2[B*_gf)+vl!LI4?C-ks'oas%Ccd2C`$+ip:n*ow?.dOXX/Rv16i9WVh!]U'=I8/74Jps`hK#/k'9#Y_&CYiWC7cVHchvs+ZA.2W?&I=<Sd/&AHTd/(?hlC6u!Hv]&dBRZQBvV4J(B%`tnimnA<at;tJEm3BmkVMYf_O.TUaHcdc`KNt,Ef52%]@=4LqHJh%jD9DNL5GL8N++:ja)bOXW&'#,^[[GJBH;e[8Hm]l2Cmr4ZD6Ds[HJVjcs*k5[93G!m0PcX5dHIIT@dFw_P3TI#rlh(1b0_ReVv_,6>B(5HcIOXWr>#/<:-,*SA55PuV9]w(ntq(7HW4ik.T#(sAb5h0=p2B8(>JPgV[KdF;*RHWDdDP^c>C#/aji?B<Q*o7UP#*LO;^KF0].l$uC%@JUXl5YpH#,AL#Zl9WDsA)ub##5@qYt*5/!qt$W'b8t*DvC5ZQS3@n;dA5V4#ASj6c,mf?[14ZJd/h)KBr8')H`W=62wmWOrq8PKG3)O]mbWu64`J[/;?/B_nf.t5(]c-;scq<7Q_eo>Uc4>nO]J@8J)38_[_%lF54<dfFv5hl6I5mFWAEaLJu@:2knrBm$!mSPWZbVi-8-&Omp!6o<nf+8:;Q`3kn%m)(krr*XtpI*,ESh$I0^H&fG;uqr=*5WO-HcRm(YJsqgB[i@<W<D5]kdcwLpE?IN^:+/1O&l%_<+MFD?09sk](fAumQDM'SU<@>jHfpD#5^pniu$YH$Id!TDr`?!R_PgZ?PV7IC'h3Pv3:d_a59seSdPhn%4/7-,j,*V/=K;<,Bl=pkRM0PI/^C8fU+oDIXt8w1L'#;,NKH^F@d$w0UNi`'l6.ua&$P?S^2U,iY>Q&AD,9XO7^4F%-Gi0A-h+9lAKI18;STT*U4MDA(.a_@EiBFQ6kYE_d!Yfg3;lH./lR:CYc1GA',Tru,RHLc#@r[9+j7.Xt/FMR(p*cc+B_+7m3@ZqoZ7KC&S94Kvh8`AQ+wA3Le>OV%pIL,n_D8TKK9LQ4!]tE&0lE`=-0C-kglEo7l(vOH;fMk1p`]jV^Sn&G/FBlXO!T#JR1N_.QewD9DXd:BtjbYrKLVY?3ssZG$&`86r8Y7_tDtN(m6/wG4;gVf(&b]/-_ff<e]c7>4QOa;7_[2D3=^ka-on)!..@Bj1u>,N+dB%<q#h8GEp044hJ1b#g2/XRXmHa3%JCYb_mt=JKadn+?H,ckE0B5R2:$4%`9v0=P4[AcZV,@UM%_.(t)WOj")))))
    else (if block < 71 then
     (if block < 66 then
      (if block < 63 then
       (if block < 62 then
        "`!p[)rVC:dFJh`kM#wV7oeXeX6D7b4`oEMn`'=M;jw7-Sf?bNw!dGa.l6r<Wki;CSIu%8`JCT[>:tNT6d@nCAJ01&T#'S/Q@Sm3=s9b/^hiAhM?6@Z>G(j-IT6ATF@VFoV/FDIF/huln^oT<P>T!ovqcE1)ofcL4h-r=o`!+SsP(Z9_E5;@Dq=WgFm$S?[a`gA?d'gN*KdmUl8T]ciO2>Iqdcp1K]K9sHQ95='R+H@'dN*oTpvGFS`Ir*HdF&<1tEl)2_?=nbf0BFwZNEEnQoTR<2;]nY7eU-3h#]V;X.Twv@fP8+thOu[tjlV9c7^]*l8;it&4%6e$:I&4q7Rb!]KrYC.Vm7hiBfl#2<&)'s5Jjegw5*TZR'W4d5R(h@l?cr[-cq3`aC(g5m(c8#to+;%qf,SlE5s;_[V.ZIBH0J!AKs#Jkp:?,fO:X<&:*W0.`=T/1,et<N_dV!W^Ae&j-]?jM17>Mo@_t>$/W<6I'/IOs<VQO4L)=piLHnpXm&TbbRtsX!B^)VPe-_EeBpclK]FZ-8)$054Bhd,+;A)Tb2@7,,A2b9:,GApd@+W-mGOc9):=88uLY%#WSnF%Fl`j!*Z<Xk*CLs#jqt%1vu,^q@'`9,k#5?Xf^gPN4[i#>$/pE*];t<1/[[g(NYW@3FA)(FWA5q9;PW<?*(nAc0HR_(em-:9<D0/I^2iO*RFW!#4;SQ=4Ep<3S#]%b?E8n[_gsQ8AoB&@e?l:P*co2.g2HJV1StcJoI@oV`=hU[noeSRYYP$><?AKXh<_VlWP0I1G/A&3BI_cd>O)5RCDovBZo[KhO9;QXLu#n6A(6Up^9::G+tkBEEL`/:Ai>oREZXiDVOLSp%rQD$sa.m<[c1v-J+RC*D,!GTgKPtE/'h'?vj]-Q.w<S9pH6_P5sF-N4e/@nsL0cGZaX;:&^.@/A01t5i>$k^;YvjGp_JPn=o^_E*&ir]^;I[q3beF9VCk,qX^d5-^jo^Cf65G2o<B>2o]?8!c@3P2t:Y]VC-Fhfe:kr_ibRXO55BRQ]S??Li0EXIDP^V9IS=!s!O]?-i2X?WTQ!F1re_H?`9ZrBfV:wDg-QjLYiUM#_.?7`F7V(k*icB+$q?&b4oj![aZv4fouf[0ee,Ssm-TLDg_MU^H0Y>$[71mXm'%f6V7wrTsOH=Ldvw&Y6J,gt.)D6'vU61#<h$!0Ca(6QP'qpdgfVg-i3Y6Wk_*n*+]`4Sr_iRe_,ECgaSL4G#X#(dfpATBh6^ht0B4AfVW$J!X#uu0u^acRW<EfNakBn"
        else "U[P(;8041o,h+?pSw_?kVJlTeGd<(whYWBGOS8UmGk494.e9E&jBihvr1a&t&)fcGpgnW,,*Fa#M01TnWq7eh1K,5^H<BSt5iCnQ?-5w,j%=7?&)l(7dg)`_2AIj[hPbt:NO2wu*1]m+&S&)e,1B%otl)!,&YaK!!Nbl<)RbwS:)d6$ph_q[Ht,LjYqQn8ZBuN9:ZC@T2AsZ3dLml1I4PQ]g:etp?P_jd6IIY6.<REk9']wTo?bFZ:mGSCZhm[A)=8bBS=rd/IV3@gj`M744`DLt^NFp'5/qAVpfj$uE:V`=3cFbDBcvAH`-WQwQt^fAAA-/oI(eb>.;vd!G@JPlp2OQY(F.:)#N=<4dOcsYRg#?U[2+2i-o;lQ-i6U`Uq!CSd_L?J7lZYI,[YGNM^1mWBdm-3YTEN2)#gRc)TCMccAmOE.>>vm-UlFi9*#;HX(4,-P2HIlQ<!J[s,uZN$pr*vAA/Lh-5g+HMSF_;2kXZF][@):S>Tep+dHUgOWubHZcpwD<6I.,#8.FD4gd&]B+EmwA&!kJ#RU@jNBohW#pgA4Dns3P2Cm^onNUC=u*^W-0Xu5.Rq$,uo-.t6ht^4F1KGjt2D&QGnQj.]l(p.`dgccLt^MGpJ>]!HA7=3P:N?lGo![Nnn5h4hhgdqn=@n68gP^RcQD+%_Dp1=W&dA'&h!LT4:kS1fHi&owA[i@NNG]woD>JJrQVPvj=joFHV75%XX;07t&=$1MY=7;TkVE3M,dsArM,PJF'S_(e;>t4O9/qN[7>5&+=%*tV6#.e,Vk()4,/Gq_>Mg7<Q28q>XAepQGR--%6EJ/a^pm61O?TK*,54[.BFN'1cml:qLSSap(n5;^iQ7=omO?I3[Vj'P&g6rp54vf*o;1a!m%o=9C%4m`?GS4ED?!CZ_1Cf.*n_i)b'n<hP7iJ6T;B&5*3wKHhnG`';ehe(2)XA-YPvc5)l0G/Cdpp.q#T(fg$I/4W#B`a^GK,C%<[H<ZX(D4O,<Sb,UWg02F?F'.*U>m#?n#$)$)F?UdP1gNg4JPOnFve9!Y!2$!W,sLYQ>+.>diXt/),a%.rt*(n?Q.e&'Cf@v;_Vil=Xo2rOHQ*Iq&0oB%:SP-gdn<OgRbdc<'bBn/3hNqiP6hr/EAV5@I(h-idC4B%ZNcmBYdE6+:Gc1qUv:0`EB@K2k5JkD3bf8Th6XEDj1S4v*BTeNba6.;8lNu_@v)=G;RGr<!r[W?:X>:?=sIv.eci4+3EY$?k9L>mgo&gfFLu-(j_LjC5,O75bLGqWn8Pl(LC")
       else (if block < 64 then
        "tqO^TV[/R8lJ)82$&.E'h^/eZOsA0CiJ4XO7K9n@=oBd2d2n?Y$ZTft'pZ5`956F5#uHYd#N&'wgJ:WaCWi9Be`Z!JK-t;LoA6E`G027q*vEjK*5+90qJs#3G-u6@%kjVTDwgo/PtABrS>0qq:b[>!b*KOIE67C)1*HWkBInhB<VEqJ=*W09mMU_6].nWt^H'cmHQS=+!4(djIZ7cSTWgtL*5C)([cPPP5+0Pv0*qJq?JX5&r6UF<-B3dY]XoSn@='V?P3a^E8jNiT41J=W$Lqic7rP=aBtph.7JK%N$aNX/H%on1djRj61]0Mj^+_4eSAM-ZCro/QC4_&k8%j[veAS!!Q@Wr#ZZ0X_'m/svjkgAqVc>VO0pw(0l8Sr6X]`rF5)p(OLi`@$<#9sw6BiJw!f<qucMdjoN*Gpq@=@Vt+AwdjoNn[Htw[0ZWB#20><kl(-!Q5k[mp)coi?PN^%n8)aV^rYTJ-1v795v=m<Lw>AL'3691nGgLUYq+pk>Rq8M>6U:;w?m#>G)Af/!5-M@'$7Ec`?)2uG?n#'fo5f6_QZCW@BMn7Le(pdvT_=ob3TWq6,.'rHtAG]cwWdiF^OMJ1_D,P)ot_wewUE'!,D%lhU2n;^YOSB;M`i,>4PG?qWb<^%7qa*DSQ'=nOW1N/`-)`FtPb25JRH6t8u2pmX;3*%p4.D@+s7=lrHlJsgX8jek<VS-n[eOM^;a*fdg-n&,7XBOV2^NO2mCt!$B`o/EEu$2`+;dvjf13eF$T]>67Cnd^L:Dv$9k/<W`B6$Em@>Lg!,7u#f!]e-#AWvEHcuQu30IMInMgZW!hZI(HE/&0WtPYNZO=2]7MU7hR9H@N;@w1)F,B'k-SjL@lX2-K+$qU3(@w4'5&6(`g3,$vGZ2m:08c#3_]50=7-<k5&,V-,k:J:vsHqS;/2T=Yrtc8_*L%[&`7WJ1+SqF,sIGI6`?)nqlE9I6Lf+7'&8I&wUNe1f_pkhvVFu%Y_86p0&3ZB19F^7$&#r06nSdW;j;I*5#N7QqWmk@5'C#8rUkodh*`w5OF%&kGkKX'.URl[s:>1<Zo`k39V<k+2hSq)M<*5MGAAD7fhA99A2c'm7r!u(llM($kEg9Z+?ist$)'vH&m0stXm>rSlBnk/q&m;A4j:tY4wTD$A%,0WOrLEbiESVF%V@wf`C@C79<6:LD?QSoR,(J$$L2_6+-K&H%$5UA>=nlf;*N%U$TQS--T1j7OU877?0S+E0+4T7i?N-)!]EV[h?M>LGYg)1J(:Gfr53A!Go,I^-*"
        else (if block < 65 then
         "7m,i;7uF]M8d*r=hnfmV*K;,Fu0M7`u+T[g*[`0ADCH@9E.JHrWh#?VH8m[^SG,fn$bs@<JHh</C&OMR)?@E*XTX7Y8]Ysk1WYY-MR0==#2dikD`h'm#3BvA,i3>0Arp%.]N[&IRn]4UZrU%N<b(v[)36(XCt&WL]tli%Z9`W'a,wR65sOK#>pf$(u7[q1_Uk$#_No+7,7KI-!u8qU'e`Uj-D+@J`=ucfiCUgZD#&_0&_k6hT!PdB5e$>W_c841U^1<e9C;fDm>)Zkt)8]v#'63r!O+hcB,;/HIh3=KWNu>mVtC/`A[Je(>gvvV]7rfQlRJ8N^Pt^`?GF*`+ra5@TOK^$aj%rFkmW/s*9#K%9P0abe0:%lWsO'0M6n*HGa[@r/!-)gT`w^pDXQ'^VNK1+O`,>E<_nQlZjIBb3TI5w1^g@G)kF&rC)gXfM@sNqqlQRJM*_jP1C'SgMOUicESTA@@kaJDCX**Ta#SfGGCCVPZZ-*XMK=@mJDen(aG0$8hI5,L7bYZPD?FXb5a';bl5g#O$NHVNA#)$PVKA6oABeOCVZ(o],1mXQ4TH=uTCaA!pM^@n7uB?TUmg+0);iC1ab19$OOp$C3UA;wEji$3U<Gq?!qTS5u$Crfqp^!r&dlAIf':.PhaOT'BwZB;;@$8<W+[eC824(?M''fY#EwY53ImrlUgqllBD5eva$>v&<nE>w$XDA1&9c'1WkUrhJ4Dw?/OT0Ugm.SU#=!a!#*YD@gJ4S;89Cfm#EuPC&-vZ<L^ukEg45N=VKO*Xkj/7-i(5Lq#)G757_%rFC,nIu-!/6>k/*;D%cX]l/QVVv'iJNeWq1K]N'DoNF9[>lGjAHLaN@7v3VMBm%uILR4?vcn*!6jdD$sc&g()HF;EH:uQoi<UQmQ#q,=^&eV18I0eI%:),;UcZ9BjjM*]%uji4K9ZSoOl(Kg%P4ZY0b:4:$VRqnv%dq*rI/]8`XRC&lB>)=$MT%wO&Ne;_pqX]q#i<cWbVc1^Ni1&<s.%t?1J]u%L_dkKsh2+X+)mF*oa7V$h.l=JQ4#r6N?]d+sKX^G^]c%M9g#>&eGENWrWLuZ5,8WgG9>!'/s1')(MpVF-7.&]*1%#1?(3WX.UOY1h_/LXSf^E3B#e%u#*?RdW$]f0,mZj_`idSl>Bmi5u%7lFkaaqmcYg]MB82c1AA]gi2>QqG[4E0J'mN84Mt$$r0eE@h/[reiMC%Qs9bDRI2@S'XSs]jOoEsX&Oc)E@rDbM&kgg-uS/+7u0HSYLHa9EK>v5=@J,SMs;^"
         else "iRN^!)lr3D6j/0wC22P*lweW35*TV'P^km09?(qlS)ug2/oYovA$aaM-Gh#L/#+SB#Y2@@(T^=>$g@LVG#R`q)n!/?aq@h0Kjp8`:g'=FQs$_R]pMl)D@,s3'/si:$V)2)5P(fD8aNrFb0J9*pVDvc$7^te$iked.VWfe$^S%:#>(i=63Fs/#9=6jFN`'e,dE_/](4'$0U#h4+#j?j^_l@OP7EV:$n^7*:>m>Z&n;;7me!8N4=++]KSGT?A%k47_H'CAaT'aA)HBdk[OR9uO>oIuo!i`,l<bZKhs!PVM4=>5]fuLYDgQJ6$M#.5pLL$gAVJ^)hZ`@;]i4mCO`'O;5/,FN$sXZ+hiBDNhk/^$h0XeiTYNesc._:X$td9<O9!^j$tp@^^&3_QLQQs_Q:=>TLFv*bKMXn=21GF_t=ZYlX(=VGa'Jg'8u`QO0Ds*P37GUh?&adXid`=3'XW^X`=g%qa[VP2iFSj%NE`fBgh!9-:05vR*5gt9M27`+<%XL#YrJbBMnch#%1sv3fD9M#^<Pm-J`DEi';=@;(!3JU#Dq68Ev#%GHY46[a5$In`a*WG&EWCVTb`,gP.):/^i@=g=uQ0Nr]uKmAbF'/ds+MV'*l*Q'B_OJUc-I=+LPn54oc8F6oe=[)fD?ua'3wPj%kf--P?EdHU_qkkJ:&h/l/>V$Z`7dAAg.@RMDL`SYk_o&8'^eOCn9;1NBh!7&XFVMLP]$HA7fp!'/*S9NM$c(+RHM]M'PZhF+h2,_OotibN,ekfc=$sHF&'bSZ@k[>TX(m%tAnc;ouO9op-J%#tma3woJD&KD,CVwKVS0sgP*;1XFOrvSBS;8It_2XV&jPHs)P0g^CVhtL*,JkG,J2Xa84eS$:YWfR*U&(2-pkM&NXabQ/A]PqCkAW;rr+4rLN=Peopbq5b53^%u@hcgLL$Qp0:L^B@s:T#lZ)k[*:3X>?q*=R^%^;K=bmC1bYNuBCWc<!2K1Nh:>NO,Dp.7-9O$!LKX#F$K&.kX.Nl)MVTBfT[P@w7l?MFI=5d2_&5AF/<QnbK33#F835mueY7ih)Y,ZwfmY<$`f$seH99,=s#j>GtJJ,HQ3V'50Sf$f#GP`ILT..BT>#>>D95Y`4#_@9X+:::51V-C9PV8XaKW-PSiB1J-w'!_kKtOntLu]k)1sB>%v=U#'g>H9Weu)/p6&=Ou<22Z=2$8bbE<M4lNcR0#2KR6Y>tA';m9[2-C)Xqm!C=_,eu1_llh]M.Nch'RG^Z6qiiV@I!`bF0`r&mn<dIP=0bn&`5>")))
      else (if block < 68 then
       (if block < 67 then
        "RRG=Zhub'aS.c)Jtv`?aPaG5822ooDZ]JW_hQ33a+XO`Q0XaO)#m6@^TJ3HbD'%K?_wWB;#F55Y#CDA=B%dk/O0EI!#G*/>/N[J0ORDU5U$@<+hI[[6,sT/]JmgK^E'%Vm%[_'rWM'sZ?lsbe[&6pfZMJHaiJ#-^0@YV+r>w)@<uhSf[Z9.bN`wQ4#d2e2E:wAk$!,e,1rFP:V$8racpc(93`jDrYW&8=&77KMfEU>U7(+Q,99*.qLeuLaCH3f01r>$f#]int^QS-YD0$$,b0ngZAhn=CR#KDjASsC/b;]=a#^/a3Yw<=E)am<+;U3F5FaR1Rcam4fQeTUqY)?u=r+]@i*-)1n9LO]IKKj0pY*/wX?=t^m-Uscak6>Vb!_kGV(,5v:*>2-H^UWYlR[7TcqF!X]T!V$r@FjcdH*c_K7F?_US9Wbr5e);l6k'UCQu+[<&j0/[7;Q-VJ7ijNAr1b*c1]erm#37[$!I%>a-I&,*.C;f>$<28IQ0nk^f9v[TpO$%doRkb&#B3^^Zl,8r+]l_3[7_[jlOj,t./;3M3YuoN?ljZ0W^Ud?9u'0Dj9*8MmXjVVO;E%`BJwfj*W)Gpkqs2G+dpHC=cI!>`jR:K,R(G$i5.@@9+VGO!MS6$o?_;'a,VYeYMw@6k8e*s%Nn?73`L)RI'*hX7Z.Q.+PrO,Flq)Nha;g$eo#j'<76L6@9(ecp+8PmHWTSntok/oQNkG.DCmL/Yaoqt>I?h/hJ1f,Y^Dt?P)Tg^Vnd+!0/%J6F7'YEK.57/_s'Z*1BT/te,hIsP.^DJo2[AJZaEw*1YAN&)FEE>qH!]=S81K$6aTZm^9*rXMj'<pYf^aIG<<>NTacDj&DgcJ.Y1WK<j46=Z`3n7=eb!U$Ck#qNlXb49ilU5e/Pr8[GdT9vjkrmYcN1J!eO/GubsYGA1MDdSU?:!%StQLGkh`S!crF9(q(op.KCS8of?df%Er[Lisfb4K,O;1Zn2B]p94&AhshR^n=)>e$>=JL`oO.Kdmh%:;#k*6mA.sAIRi.K!+,756?G^7Ur:;M@Z6N5oGZ,j%ugAGQMEon,H,@Um7?l7A,Btc*8GheYN/kEAjY;L!q9'4&LTiAo-['2ObDH2HV[#b&FbGJ5Vd[rj]'RR`AWj>,q)9IQ2(PBQqES!D!I4Rp/JE))208b1U!?97_*XL&e$,?CpC,3(c/X(Z6m5:cM>qNCkfWoG<U5nsd;@ATLJ_7sl;3+h-+k!V8w&X()a,[UHd)a;w!s2ZB:`>aKn5>rLn`.^D!HL$[&A"
        else "t=s74Gcj0<WY#B#7e1$/O#2]+hsZ+AOrZD[SJ!_lYONH$:Gr59kQC)_hVO`jnVg-v77sla#aQ+N?1`ee5GQ][n['uH78#OV#B5`!<Y3PUESe5aAY/G[C-j^FOSrh-W&X]4>wu!vc/f(T'TBPb'WwlGI)NvMN6e+WYT7q)j9el26CGZX=e!!4Vg_.e:%hKwSm_OHN=4FuT^$*J5e05I6<FQ4c<hgT'PG$ganI23_,L'IV(AL-j'<_p(eOQsIG/D=i&j].2UP&&_-w*XN=MflWg676TN$JO5CA[YH$'&B(b0(B(c$TCH%+oS(AC]a%80N0#Z,hMXlMU7ieD/(dJ<,;6I%Ws5e05SB!SML/sU1D[YN@%ns^aZ+htc5S*+fSGLKE]mnbs]DmBP3(:I:PeB-6w?C0n7>Uw!_X-D7.I8c<,DT;DiSFZAQt[`6;,jNN-,WvMkcOp>:%an])DQ1+7&WO&2-4Y&;)M*t?G>V]QX-DJIX#X-w@;,kTEq3_/@nem1Jqr@i4&g`?8K-u3odQfmU$DX'1G*6lH5&7/#m$4/^Qg-vSkqO.)bmb!.1l1^dNCZ;G1%1`?JlA(FMv--_3gHlAsTqkAXao&(=$Qc*Qp<KY)tbhYF.P_l43NZe$*:h_]<q`eZ8[tb:K6vbk3G1o.nY1^r!O,dm=FG+$Fuod0e>w$%^aV%ej;PN!4.Em3$'V)uDJ@E4lSlN[t1d';(men6Bb>XF09sHHcNM(@AT/da'J9*%[6$_jB*@Kk-L#X.+#fP2%::H(b>.hVd;k;d[53#oo70a)?<_)X;-X#MIlB(0/=E5.*3NU,TL9@[+oVE=DJmt_?@!l5Xv]^[*2>RK%VvsTAW;hUU5gj@5kVEr4kOk*=J5!TS.P_GBrGN=!=s70dj^7CoLN<SX&fjA%`ul(B;7g^e;_&Dt)Lpb-7%S$Z>&!12A=s_)(mginXG1K+4AYv5];0<'^)(:J5a$TOE%0bF2qXIOfT=w^dtEXC.t&:0w'*RDB3*RH=LT;CO]BlQ3&cG_ZM&=[^J]vt>CZu.i$tL*/g//.$)OwTwbpO9tV/Bk>48]dbg0O$4$?f4WUaq3Xs,T&[#71+?DL6LX7SJ!aLNMafD:NH/+gAIPc;)0'PUN.&)0P?wIQ7I$4]wH9i+vZ7e5e)LkIQ>IEAZ#8&YnIY_SJ!M!E_UpFAY/lLSerq+FU<[XP]O9=2)VlVda-=E43Ew09Q//Hge7snC=baw?r02]!MY4;U$@hupmoIEoHw1RnsfQ=!an$`T%46+4mCw2iXD+6")
       else (if block < 69 then
        "@n+Qr#u%wBoI$lfnsa#0'medD,;t]=CT4f[V)5v/nL^[t4>'l5,THmm76dko!nnD*l+?mnnkr1P!MrRdoVtfgHk7J5mA8O%S&o[=XqG.H;evJ?R7CQ'-bVt#PrOE5`n1F(m*d6#-X-st>*Uu'1JA'g!e)XjDsQdkk/J%w3nu[9:)#V[KSQkn>[FKl8jt_!43W%9kgt_1__qmbEb[^#AYNRp44EAjbB@06(P5[DHBhW!eYN/vH*@^V2ZB=;++>q[#?El@AQ+U(%-p`RRQH*2g0?GHL#/G$iU1!6R#B0WPkUu#r+J]eKqs;1o3/#-/)I9fbwhE3O']RmX'V<pL:<8WiiI>+Yo$U#)EN4!_.0EG8XE_KLo?B_%$VkcU!A5o3n0n#*>2+-?D(Eo&FQ5<2q])d]'^f&73'BnC=cI(J<s(sT0C+e;eTkAr+Vwok6VieZt'HFH0Ij6LfmG`6dj5&$.9K>0)%jhq#nI$b.[hp/:/4>8_lAW%w515%N?3XDbbqM)%gVXpjW,?bk[p$$/$IV+dWbB1QwW-_sP44MF8_ChC^j3c!!H$c'mb$J8>`&>2Zr8%3E>uO$i3,eYN=V8$.UwbJ'@/ZZO&)EcB<2%@PkhCS8C=5Aep4:B:`YW%UdoaA$RDWeW!QISAgFrp<->J,-S3;2rir7IY$:Ct](g)O4vnF,ArU9FQ85svu;%%n%RC,SD@a7]NqnVP.3-IQ?&(#Il;Kl+QQ0AZ[`R8l2CCLZe/nZ&Q#&FZNWEH`A,25lS<9]sJs=c;uj%N)(w(nmqoiN=nX89SX&EnNVaR+rDW/YE)Sn1Ahr:9EbZ>,Ih3/gfSBoc_MoWIH>Qc9!M-+9Zw*_pJ(=&kTo+3jA/te'?D6a^sQX2I]G7b-Ne+L>d%hfcpl!o=g[7rkl[Xn(]M6[!h%D9OVPFu;wL#X1Z!XSr]oJEFTY;ka4@#wTN5Wm,;r^klVE3EI]I6D-NbKW>d&gWh7&r=SsA26:I3r]!&)!pVlFN1Vv[lJ<$kF*TkttE*i;Ha,QTkoKeKM2,^B:Epc6kK$:f$38b^Rf']6k+r+_O2UJDOUp:g[>Du<U$C+ZfkO$@tItCV'rVdk<8oJA_3P+BCdF$wwHa4lpNIQ=e*P5mB$#j'@3;,<fR^?i]h!,FESo:wV*^?,]4j`$Rl8Z+H+<&!Y1qcq#c,2V3X++!S/K/I*3B1e*ZO]hl99L&drEC?Nu'/ZfmLLNe>5=On/lu-dY0/b#,Paw681,^1$SW4V-leC=FP1T^Xr5;#D*>2-J*03;:*8H,Q"
        else (if block < 70 then
         "L0fNL5&JR6i[Pp%e5t;cEK.5;Iq(FHV6;.^&0*(1AKGesmYQLtAY&Y'IQ=e8,dNm:OW%W3SJ!T)sJm5B,RNEUC=cOhsHmTA#s2Mj:GMq1dmP!7%PNHNA0tV]7;de<asYHGpL/(bL&T352`naRit)tl).fo&b'OM(Vea0[6]a(.MVmeZ'K1p;P'tT#Z^9DWJG)*u(,).6$*X*0&4='g1_.5TGdpE`]Bhd:ZmDec.P-[9.XWK1RHg*-I]W(w=dK[c!I6:j>M+YBfi+.&,mc_pA#&s:jgKRF:lh5:<-J_DM4lTf9jg3[AGm>%PL@e<:FVr?-M$l.Pr'&f'd$I$YA1?Zt]@?cldmC&ns)_v`AGPYbnJ]=b/&E?URnO-F,&.'&e.R<>Z-9sNlE=OFo56(MR)rT,a^0RL`[82NcVuK5e/#R+03/62v^+N5e+`>rXwXC-Q1:oAhlR]mjjBh6ZZX3eD0ToCv!sk6@Jk>[66,.-XUco*9Tdw1O#G]ZmGloOGYZH(bnLgUe2W[0Np>/ILY+vLUX/OPtZ[v5e)kwR9+FwgibA47I9tlL3B=IA,?%_1..2Ib:br-8bdkdBb>-Bc]SDeWN.<B8YHeq93BiU9jkfF?>,frYBPo@DJnWc1vWaJ2$Bkfb#`P?p8vam.(WY-Q;4^LS82P#U^`6(GOlH*fpwA$2bU#_o1d.D^^E[2D)>jdJin$w$0Oe=a7JK,A,gm>ZhY%FA(a]BaU]ZG>j6C>CO?wZPFo?LUnb.P)K2N@f!abd]'#`7?fVMh3g[Q>`P2*eN=!:LSU33?9p!qg<;>-[)5%t?5_%j=/?v8di-KQ7<+Lp4r+K1T,F](4BM5+$1-]?O_(Ur5^,8iXZtoAdn(/-Q<4[f!_;/UPCm`Pb7Im,CPN.U_PN0F*D)RSlJp_!P(@CK[sS4))DU.(]Uu'Z>`!.1vOwU+?M>+8(Am2uB3?Dw-G>0_wiru$rqJ$9q[(`NaVQ:_53vwdYe(VFqIQ@ElVE[fdo*l0U7(V/&L/5<+0paGRrj.kqInl8J2G^C(qd_WC%GwEVtIJrn4^uP@sfwCUhUt(L-+'6=r+^U0Ga82$hUt)+h!uerAr=Jv/2lmw[6BUj'b_^UC@U!O.5TC?1mUXRFN=*;0lgwFBkAQ&,cH!SOPXcm5e/U9pL$DCG%6C@daaaabX.#WCPIeY_KK43-+,d=,FqM?oVtfgI&`tb2*w%R4@(.0l?7`%-`&=3QN[W>RTA+D)Nbugl49FsF8(KT8`PkPZ&Q#(2!6s>I6^O@>RUis<?-wd"
         else "*!:(]@lZ]=t1^!3mMi;Rr+_!OOhgu=XMD*#jB@??/(a9?8/O!/u1.F=iajtc+#,PF6&j-^&:d#.7XR9p/PdECX7naFMk@Yq7@3;t<>kI/>VjP(M.r'D;2,`*eYN/v-:B#p'Fr[U<1,oXl4])sEmW^`JBY,[iJU`F4N,2[m(JdqJ]XRR@usq>b'tvw,$SRa29163H!5EELewY(a#/RXu/#;D$82qvu(v2Vo2Zqh1Gjcq9;'_%$@Oa7TvL,nkVopAE(?Mjpd:X;L9>)J^3a'j6CIi;Zto?r4LXDh_.%TD1H.jReYN/jcF46%PS%TV?&pF>.__6gEh1J0c&3n>:I$h6*cFIfE$_m0c8Zf[cOp>>:dgVYVjlm1(#27Ng_t8qF]%/]MpuWm+13oF=fCX.>nsOoR`KH-X@(hjZ_Euco#F6MMu0I&RRgAOdp^)X1Hcv`'a#+iEFi^?@a5_c!TJqc4>IZIMOeKCPkOl*Akh-DN1Z?L0kcGeU$BDf9RUGjB4?bAMZe/^D+%pYYwv%?F[YU]0OF;R2,:GMV1aUkcVL%fQ9X`Z.6(!9(.kr!In/3V/L8_@6)]MtY7glO%&kY>mgX6<7P&cgn?8w)V2o,lrtMv>-(R:=OKJHJIqtKVV5/Hrm0ar2'!:/4Fe@GkW'a+A,P5X*5GDj[hKwFK(D`F!W/W*i8pRX:`H%l%OD?94d<,d,+7_LiCl'RI<;;m!EAVUe8R<]29Wc&5G$TbheM3#a?$^JXC[YGW%`C*#QfjYf1jMOT[<=J$Y%F)%O3XRI29A=IfOZt?9pU4g;toLr^a/HC7v>6aa[GnK`p'#-*tBFXqpnT4Lr)-vC]H(]KP<RA[!?Mr1R_A8Rb]TbQ`0D'^H]Y!*h4C,cFK&#N=6ljL^0>L6-M4MO&hA-h'feODOOeUS>XDfn)[uMdS4CCC=cO^,&M%CF2u&:Cj)gW-@oX4WG2$+IRk4Wb<D_@Cl(7G=C1$3A=b^n&<CpZ@uIq+ORp/rTeMUi[w%dgu#I)HtDWVi24VF.s/*L?15r3XjeVMCt,Q#n(+B<ei-MwZ!u9bc6I^GHMN]sjRB)PwVH,EoS+U6KDM_lVf%c6pd^,2DeYLUX@v?#JM(DN`BJ;GJ?5]r#)cS3C8%v$@Q'L;TL2a*O&/bf:8odYcR/JU;H2+^L[76pjIYXNcmZ]V-/0UH!;FE*BfGZd/P$5f3hVo=vRG+V9P@.IV2r#*:Mc)<#+TJ<gTh37ef8,SdA>slg1Qbj>a6`W5m%X/jT2nr`[9@/7fH3Pv`)7NfX8('>"))))
     else (if block < 76 then
      (if block < 73 then
       (if block < 72 then
        "?ihVvSTuW@f[1VF7Y*VhW0Z#OR]ufhO^-obOF+AYb[pX#9>YQ$-([B4&?,oiQv6^D#3%D((N[![XAU(2+Y#oXAVK.vcGCUWRqdGNUD/O:'K[o_$B%Q@a;k,0<HDlA&[T1V67kn,&WO&0IQG)sW8iZ='%'nIZt`;bk>Xe2-]XJ_PcpRKZ&)_S,8ZPeagmFl!?spq7v9<M%LaV0dm=FGAQKL!0u*04,KCq7hUKLGLAWhr*J2*c*J08m7oRgmg2c5fRVb]ibu7L<c.r8[4T3K#N82,0+,92kdEiJ32NoWsVcM>ia7.Zd_/FR^Ln1'Y/Va^EROfrvsjwO=93-%*Ai@_Sr3.558a++2H+)Q)'^GJv;FFq)S2SV:.S(ZC9/-[KRJ4sN._auRbm$)R&=Uf73;H+Utksf`PW'Y6,uT_8h/>FBA%<UQF8^r:ArR(i$/qO4'uMhlADHja:(fTk#M-b$+a?NINJKnU'co8bQG+[[+o;S%VlQZui2Z.)0uvTf[M1bFb;<w;(:OwM-0YR<a<`.:&>#c2D=S@MP*^^=GX(PBqpbUO'n1IZ@M^H=+u>;75rZSG&c5$&-RlE`$?mrcHjJNc1V.!?]N#dY2o&jWA&oeZRjh@,]mM[u5F<[imA8jUZ@8a._k.Ni-9/)-PfJPc%!EH8AK$L^E%ab<[Vo3%O6B>vWlt&)b9M4*)`W*q#^Af''nU&?.DNhup*3*pUt;JKKWcgN/#<iJ_&mI'd-1Mwd--Ogd-U+n/`=p1>5^7h]C+O6D86J3+H]C`bc`?,/]jDN0>A+l,wq1KK^iLhgJ@5J.v;W@=84A5L$sg&r+Y&ngjED?G0IA(:u&?h36VcJYZ^W$C`9k,70^hr*>2-Ga0)sYD+pp.g_&w67PCC/BLcaqLNufbIQ=dd=P@<e4N,2N987&@9<-NH2ZAmZnQ/r1**`bV1P=[Udh^j21-GS)5aoXw7QlOBWT@p@r+Y%*h+$MS(];EP4uWVNbP-;/2INnq'6CEjUNMp3H9_c@;DCtQ1Y-mmU4,7mDafPm2^ot:-8Rd2I*J9qFedU>7/st<W&SjS-l(Ggc193r0DB=nSv8jZ8V%O22?'$_;<j=9bdA?dKs;@YO!_.u.`F>6+Nm(($#p%*(@A>WNEJ+ZVHThWO+uhJ)ueZb1V.>3g@(*`QBG%p'P,MWDA(KH5ftUllrS=UU5Bn9eYN6ZLC>uo[oZr*U60-g!Z(V0)#qb2;*b1;T/QOE&447dF?'^e@Qnh<<]W2j$R[&]*[=EdlrcX$r+Zq9==i6oD5hp4"
        else "ns,F(KN>;<e)+/S+@,mWq:ptA+coUTa/f!Va-ITYKof6<VCb<eK>o6F)7+u@PY:h`A.WqQrK]NC:&t>[=sAile5%h!d&60s-;dw?BTXMs[ZZ1R%)K4S>.lwW_q5#@jTr(`hURQuLEh:e%[)B+%:2(NR)gED.5mq#R?dAtC=c^mT.dnTV(2HE8c<A`Q`w_da<2tQFuG-Zh6`HNBflS71Q#9^:U.Qt'95npKOq8E[^dv7,D_N]Lw_RB.;H-]Ra^86CPC3%hwJA7gA?5=Z^ZOj>?ia]$sD_?6fEn2n.0K_%pgPwKK:T)'?:g+*taGp,p3lSn26Hq'0lj.'0]Mj'3`o%,E4Qf!v$Xt0'v9l0F_be::/Zn5Fg[jAXlG%&?Nbe3C,]XhPhJEddFEi^'W)L1F&U9*7o-d]Pl--AVTlK(1W4*RrT5nG]K=Li**wNLt+SBQm<(u%N(?_?o2pHZg%G+i1R_[R;+FTdoS2miF=Q@)9mmoil'visB8b_TX2Caie,VSNih)IRr(LFM)E^+A=QQ$lk=gV;]wXa)*Q!1T_/l5l$0KCsfOv6iDb*Gh%$4?6%Nceih+DD0GTT*%sN!?bh:L=19ESurM1*+HX0Sh4K8td5e05@ppetk?<ib(e**;pdUPO1C=cORi!lI%!`YXM`.^]g.ZK_g6@!s:.R[^'#ggbJ0Ja6]f#c0V,#K,as/e9?T;#dL!`Zpr`2P668s^bC6OB,w8n0gj6Ms;cSNM6Dhc&,=s?.I*+>+&Xk'RIVG%6CGiJ<`45k!t!kgjJ`KQA=,<hopK.B<aA8h&32m/./?H+vJ07Ur9c,Jbwp$31`tWXCkBWP@*=)hrjup8ZfiUqRBbR<D15+DdsSa.9mP'BwOA[i:Tg2Go(H*.^o]N;or9gginSLt0](S!WhIk:4l@MWa]?86ZDFWOFpi[2kIOr41(;maD-OJd,IqL^t/gW[';LXJ>o&CE4N'NEhDkUUXA$Ma]80sK>n!H1Jhl]V[[3b8o&>iHV3+du3Fd]+g:0U$D!:Bo*RmS?l'17F#6o;`0cqR%<D3O*t@Zn3a_$2IT<rl67Vn-^B%^0?lf[1RM0'W`65;FaJe7cZWT:.8V!eTQKZ+4@&>Z-(LFidV&Vuqq2k)7E-eAj/7!1^L#AwoG<dDA5p)n/Cp3d'?n(t*'fr[t7um<OCUl9WtPw:aJ:vFlsBXW/3!QH#>eu)UvXn8NA!h[!AX=t*P2AWC=b`gaK(;gVIj9w(<A,Q9gI*07u_dd)Xi.-=!ja7<,Qa3E;>ZW3fGGJeb=6B")
       else (if block < 74 then
        "lI;A$;uvn!!n<wY=j-GFPk_F4RS/(5m%`G+6*(bJ]/M<+5(FEj_uas5HBGvXlHrglC5@#,8K!pDoV9:7Ib!<-cJEbnT,Lk9sMRe(=,FF*4!5W=6UC<YN<P@o)h4^Vp1_?*cZJtwEVY<#LcNj`IQ>Xn=Y`I6*MW1-5sPFZ7RKe3F2jn<6)'-l,k5i#?c5ew(QYwwI.'Rw5;_>qlsO7h?cH_GI)NvB5]1BL.VN76iMD!:.@:L!R#OKAntE@)VOX1EdVK25nsb$Bs3hF@cf?9/=nbJFf/u^-'#@>8J+>&_q-$_HU$Cjf/K&CPl-h$W]R6P5Ab4H^)!K.Y`5ow6KsW]5-ZaD`L]kuJ.FU>;SZboYa*R1'f'BI^Lrb@k$YtXaEAn[w+OGag*R.%;:8(GC0cBLdEfv]Ar,?7B.?[qE?Tf@9>Qu^Q;A1wiOR?lUBEJk.[%!Y2K`n+Ng%j?mELAuvodTQ3iPtv'f369h-8JpR1WJ^DLj<'w3#)L#C=b`k9BVn:k<5EO%nF-9/U>_h<cWIB'U,32QT$%pJ4J,>0!*ji:jd(/$NfY8?fGgSFp*Z<0XAr'DinLZKYi@XHH3)gT;`w(2CtJg;(Ncm+8$'PaUuD)+)$@O%vqq9`m?B&.RO>f,p4F3gJET1#:A:^@AX2+!u^6tekNKrtX;rjP:>vRjwi2dP:1CP#-o<m[O7`%rr;)4d6rt2jwsu?NwdL3!O[Avs$O1eP:+-wdR?%0!Q#`&UF>q]!Wk^tK.-6`!VLo$mR04l!U5!<#%krk'B7.f;p/ifT-tEk!PwW7cU9r@!MP,j^it`C^@-h-Gj$:j^Gho5<lA)Zt6^q4#R1MO#9rGG)vA5?__'ubi,32R0AdIV_VKwd#GrPKB-+sCmVn!ZT/$,Y!Wkgwrt4@FPq`i;!T$o+^:-7Z!MvMIShV2.!MPcjr'X^?!Q%*Mrk==(m]p658,b+_RkXReQj7%4-a47'Y:B<spEPEI=mPJrt0`wFYq[3S!MvVL1;4OK!M3PE^4$FHmS?w9!Tg=f$cGq_gED=&A01Fti'okkQn)RUlAJZ%,M'hem_n<)^B'(m(<R6o)R@13cMN?s#PPVsUS_ZwQRMAL2:gs'^gat#Q_t5e*4k-BO<!A4j[:t.O<=T.1Bq=VSm!rW2AWdIhI'neQg]>Maw^C/!Mv`#KeVjb!S-%'KeclpZhq7!MC7p+,p6AapF3PsN@46)9,?v=i`hps_PD=X5U*EcUH!?rg<><*b=#4&!L?'#O0/N*@f0CKdn/Y2jaP_>!Vw!eZj3*."
        else (if block < 75 then
         "omGPq2AXcTpAs*kY@d`.N',J4N'-VA9G[)5kZ)cw:WAgXPG`+rbC;gw!j`8P`C+])dgPMLj?wv:Ro/M7!S24<ULB7,p2Y-ldmN4rnO,NOfkR<eO#j+;2Qit_Zidd_RR$BS(uPpDp<BP^h1&w^Maf6g:`qsaS-;F5R4,RGruX1(8dh_&swQ`gt8W2ci_@2r_UO@0LbSFu<4`w^UGVb(O3[k['`7>Cc@g>*W$FwKG-]M.[kTgpO-]$4!L>3ada[Al8n]c$!R]fQID5/US/ENjkW!ZbGK,SdURgdQ,i@1rULt$-*v=<9S,^NMpCY9giK&+j9>9`6ZaF2i?b_kVtE'HTml`SEY:&jfAKmk^maVW%A@A=LmbI)3<W3LXYU@Ybk$/Y91&=?7ktTM'ic_[7g.,QdQc$?$a$`48deMqkb#0)7YAg`iVn/fp[3t%]dh`&7VE1+V*v<TpUT)9kZ^!>V)&E6Jrw>2#L5E/-!Wm9Hh`EgnRR!B/PSMi+roXdDEX'd9(V]4Ik:Dr=f1I'Q>7R>dUUO7:R!4^S!P.5=*5Wk>hhT_p9,<)%T6$8,<3hT0D75R$QaaX9&c;/Bc<X:X!S1A$Rmel:!M4A?de2_/lA6Cj9=Ds9QiFIohil:&&]>&gdjtNfmWB,Q!Ldw6dm*cG8CBKRMc0#H!oK#eW$,0SgeG/M!M1+Ig-n`HW!E#IEr4d7UTrjq`tQ8KS%$EoUZpNMS&IY+pYLkXK5I#---#!tf-G8)k:1B?pH?I?MIvA-C)5-@`uAhVmZ`k'!NKAPpE549ZnW*9!Wg/unWnHm<Z]#:PK+Fc@,<$_ZFLi!)RdoHer>>w=hi-)Be-1w>pMEgK8KMuo./)2qg?oq2&=GMt6'M-^mMLD-5vSRo/Fr6cWYo3!W#LLQda:aMogr8`'c>S!h/NPM_Obw3j63M3$OYAdm3l=iqj:OcZBp*9Ch[fMs>JdY[ZN^gD>UEGRg^nO732l]0nfbt2lAbQn_[ZPRgI^_kGjLO.;HF9WldH&eD]].a,-/Y$_*oQj9.Yaw_4WX47pm4p4=phTL]'6LHs6K.!%a!MR#!=3?;?QlDR<II:.D>P?d'df/?0m=7XMXw/6V(s!TnS,!ibmZipMS$0kiPP<gjUUdFEf*#7NZcA<rn10qPSsB?i=l9^-S*<WFesLk!C9I;HpDsVOtvEp#hSlreO:;^vrEsqY<Z];AZe-ZJrj^o^eQ=^cYt4>r*tt(&Lf3_1:[Xp8T;JoYcP)Jbt]un7*uI[%pFt5)L+)v,!s?<BK:D)E&f;<6"
         else "`gEPKW#X8TO'8Kk!X;,BQeShG]6+k$4RW,#me$3`D!`?V?,!XBewH<?)Zi3$Qs*:Einjei)t2#fktTAq#Pw:7Qcrd:Qm[.$RlqTV!U8ANdX?6(Qf!;#OZq#*^.M7/!S0N<PKup]Nwt5[$+AZ(O4'qdMpdoY5.4^*nu8vo!Vu1Y!VMRW7Ac!NWV.%BqKvGr%cB8rQm]^4qM6$'9D]'LZbMC#p5C<EdSsLRPK,]la^rQ<%_q5gLbUQw!MXYJU[_bhg4'wG=1]>8&'F$AQeT$Mo9Cov'*dC6eqU7%s!U'weS?&4!M2H&f$pJu1_ZRt8)jseX9KE^rBtN/*k2ivp7-D@!O>%nUN,4;Y@OI?gJ^Q:kZ8@+9)<`It(%)Ah,c%5O1mSC>1RB?8Ue%MVn,PSQaqM,X)NmZf!cjjQfDJ_Y]'.(>m)SrTG5I9O1RXX]0n7b2Sw!AO<I0:P@TXj=qD%m!qXDH#6s*<#JRZnhV8S4pDwW'p;uM'Nk^iUVGE$t9?)vfpGQtTrneUlflDIm,6j^OT<A,FZgw<9hW:06WduEmgKP-#*ObicHQn[AabH;pk/N-oW&E$@Ma&le`a?qkmY-(7=8(`i%'Jd.X(o=5!Wjk[T?dn^d$/[TC=]Ig)rN?b)[>`Wk1HEBe50a3):lJS$K=Q)n<G<Ta%B3X#3(OoZhNN=o(^P/n!!H7'u1)0_KQ`9Zkv1dPKvcDlWA#-&JCtEPNNtpjvp,MY]s5Lo,0(;hOIlf)R=cuaZ;?;Q^^*/n5XJ[AJ3t.KEG0ldw:/r/G?Swk9cNHp;dI$l<XY/=8%/@mbHsp^2@4ahH*`&?,BlRE!;+fhT.Y:mkkHRij7!MCDO=@jWa/[a[AvfVwr^VVsZQ#`te^SZ4Irwm1GT:[O7TYVar@+t=):<)9/Lfd`iJcnT?:gL-`'7b$0:c5T]*`Qi%wRZhp@:k@5O@S1T^$Qa@)LT?coLX5*qCM_O=tY;X'9,IWSdmb$mYQ8lQO3>.W`PP8/pO>PW37E3S=PKR(j:#;e9mgTl5aw^*n('<&Uo&&<Hmsivoq,DLd9@ipOigRY2T9T-S(arw4Vufo+N!;qEO/l7B;6i_hX&YD'4T:Bw]*1bfK>IZ*P=Cge1:j_i#g;fG$G+;lPOB0r@CjOSUU1_UW^dI/,/USd&@Uf7TDr-ucHM^&KCprmdv$jjP>74d*4ldcl<!LL'vpgRPOJV'Ou=]d%_*E<g93ZI)TL6:PLppLQt]K9MuJi'YU?C3!NL9kPIho]J&5%HE9:K;3s^.+$-K^l(V5wK")))
      else (if block < 79 then
       (if block < 77 then
        "(V6,2Vwqq?]&ev(O(l-M[mK^dTIZ9V,J)N?QijcZhN]urO=gggZ`fpU-+_b(].XHUY<BvBN'O'/!L=(^O;e19mm.7nU[8s8dXa9o]2KT)aB'8%9b:DGO<H3i]5g'Dr)bQM3kS,o&^3d;'Xn[HPNP?IqiPv:<4:>,T@WU(N!nr]^77qL$bT(nN!Hn%f5s1P8@F@uO6KRPAFB7ThI@.<T0A(],e*>;p>Uh=P$*U_9=gnOPKt:FV'k(N4Q=hBgE)9vVHruuT88`C`h%v^<W;&EQliEjMio<!YJ.u2QfJ>uQiEQKVE1A[Qkuqhg41JWi)CmS6GA3h*O`(aX8swV[mT?t7^uWtUPu<N*k5*=p5NJtS)R,i42v@`W^%ZR*V.vupEd*I3W;GZi0>oB*V-.'X6CM@PXt%C1tW_-cF5YidhD]$b6tuaqb;0V!NK:NZWGenUTGK`pu:qbP!:PC--Dum*4![>YHEFDUV0.-l^s^YV_o:K-MjNNVm809Qd;Y6K7/vih-M8::U9#$O/fb@O9&7jqV[wGQ7.jJX;];vT@+oAM_OJ^4sVk%qWEUb!p>lqVo!%hQ3]><mw=X>,g98s$G)1LhX80p[3qr21rLodO6K-EiJA.u<kK>gO82a)YKnHjttKZi?*=#Vg:S$>27iRuO6&L7We:VdLHhbb=1ZU.QkNm)ootj)32Y*/bj+;JPqBJwfCAw7fHWE=`r2?T!U=H3(_BTW$kN3S)U;:+M'ou;!MWW*p>''+N[LKo`ps5=t(//<)QqLX#gd^F;9$0PD[,k8pDo@_#NFbJc.o&FQ3u;___.[kSL:)L>jLA6V_K.'oC%F*Tepjn>p&nKO1563SYtNK!QH0HZRcPNK<4&cS'a?)N^QtZ*?O*:k(O9#*>[n1Mn4D4l$Nsc4Q=5oQRga[P1Tt&dFM(9!QJFjL+SM!)pdn>pG.KKd9D%4(as9<f&^.rS/E4/dN_Aa!P/eB9X_WTf'<]&f(4CRf+V-Jf%Y^@S+Fp]MwpD9X6wl%$-q6m)rOh/!q4Y0nJI!iMDh:;(a(*WUbLw9,Sm)1pAI<b!P0%Kc:0[BZLbcBMwVr]ooXpvf'tO5_Zc($#jbl[[4CcK:X[H<ff8)Kkfe]gf*=S*PKc0YR4!O?d7%&CYh*9hnRGRLQ/)Q@V6fd._[_b*ShUcas!,MRf+Tqwf'?&kf/oBEf)nDgPT:[^`!@shV_'&RhSm.*smb@rZjRv'-._j!qT=PQiU@@n!P0NX#PNd]Qq$PtX3_n]U*Qdmf0(V#+h0R@Zg%s5#PQ[%"
        else (if block < 78 then
         "#lnW%(EW0JrpMef:w.bEX<Ac3[psYO*wT^XPH?%ZL.BVZtQCa7WbbpR!U<U3PKL<E!jBKu#M-?/Fl4wfV_JF!s#I6>m3a+rUTcZYMpQ!CeCgf0X42`Rt,6h8/aOf^KeV^G)BS'JYR-ji,n'DK^-k9p-/viGa_ck?'WwL/MqX]r]ntsaUZ`bhq*^@QYUlo_t!']JS1Lo_kii,Tr50s?im*J#-J#XLd6riDT>n^aZmHk7!MVd:YH7$Q!N&O($MM?ImR@rslkj<PnFrnrb]ivF3#77Tq*pL;S-gJcm4(?XMvbrFnTB8&>dv+`pBBp$jQ[$2N!&@mtlf`fruA9#Zi<^KYR]EDipsT+PP+d<T>&$(ZmF]v#PQ%)lJ.,SRE!#:isq[SOtg%h^GZfaZj$<-#g<7B(=ofrswmBwUCu$hZfWL7#iHGwM(GnhWMq-EcLR?`RCSP;ZfUVw#j_Tofhf?(cnbh`V9RK1!QG1/n4.&Pi$jk,TB>6$dgjt!Z6w<6N#s3@aU_!;!VQF`^W`G$MA#iATH:U0MoMEbVIv:p:^f*9dRl[tLe&&]bL2B-WX$-mT<>=dZfVF_$IYgWe4Chuj^bUmlh'LbjwVLhU@8B/^A+=Doqnu:_dp!PckcpEdhM&Igwh2^Q.Q8cRgNb'`+Khrfak5Uimr[Z!Ld9?ZhWW.U[6)XPQsDGZvV82*;U`jg0>6B*OcW3g5]n?);^v##g`mmU^V28V<(i8PG]Tho2HawA]u%f$*tLL')nS8$-'Ed)92Bf)7IbaZewGYo/*IoNAH[1-I19J)Zo$CPQtoq:CaA7o%?+`hMl6N+0NEK#L:'h#j</B$Ng?/J$NiVR7!4'oht9`o&Q=@V*1LSS360$.B`!F'E3[b(vCj2*>7XKZj5YIiw?:3$+>iF_T?2R$P%mAdhD7Mk0p6CWW<@<lX1HO,8/F0o)QM95Rs?5pHOD(r?%5H#KGOOYEMsj$Q:*1:DwErDVBO`P:-#A!Qn<]pFDSwTftFs+QADZpC$5SfPluW@H,!KTG??Nq[iY&iIFe5A-0oZdi(YgPqc5DQSI.HaA-Sq)?0L,#I;<5mdC.!f(Y'AX@%h3e41+[)UbGs$DrXMpL#lh#9&1kX/^]>N@/pkXGe!m!kX?8V@QSkWdRu)5K`k6)oL]h]+%<lhSmwFS*qn(Rn3ke`<bOlY_a=icVcWn4Q=5es@F'K%(bCd#.jbk'![Ew]+%9mQa;2LlZEAu>gP(;'&pYVX=B=F&Jjp3Qj^;4V>h<IUXM<<Ud$[>o(rqpd0hvV]'UO*"
         else "S,mO$Va_e(sBQ2><o='6ro4H'fMtZDc;GCH(:KT!PH,D>ruV*ES3kI1^epW4*lI$;&$Fe<d7!r%5HaUi]0/nB$1<s;#1h!MdmNYH;p]A]_X*J8lsohS/[k%rT>q+NPJ8!:knCfUO->u6j@V;D[4Rq>-+^nfm]V;*!U=ZQru3+dZqifAnOZawQGN_VsX,>OlKoc2$Gt=R*3SU[TDo7<TB;`*YTV3P!l*8;cq`B-lGf[$t7nS@VLP9A3kvl9TAIIJYT0bu#M.JKW%,%S[E]ptf05FFMti1v`s)*NcIS4uXC7X]oj)ZU5K;)!'#)],T<?X4Zc2X/$cl)?TD#'N_T>$?$*Mn&S./KOsUpS7_[-P&$,6:jlJwsApf>J,)[cl&lI;jNaEiR97Dbe=da.Kc_Otci)W$cf$LSD3L,d-sX=8uD)U=T;#Hl7&X4j_nm`eRnKRWS-#Q=cCRKb);qfR!EoMQ:7(W-*#_Z[H;t^D/Q+4dB`MnCm'T@+]`nEk*3k1>jXOA;JF*p:&-E6eWHTAi'>[QU_QMpeWpU[/s5_k+MW.)u(=Z`.#Ymm-)HVb^i7)]0Y[PKw2;K$oGJSjs2;0u*WXmcEPOU*p<6/'`sO9EGA4Lb`dT)t4o5a!c5r?H*j$nuf3>U^*(k@Ih,v&,t6httjjn!TnC_`s_5TZhKq2`e`v8BGT>TT3Ik;nmU1A:^fXY]'uU!P^4#<&`e(G]$R!2e7b8^qba0'tXN<pcME9Ii=:d]KK88O+1C]U#I9UaMmE8`,LYN-$FZ&Y$*q[+PHMleK=M#kOu<Em[Og*#!N$KB'uX2P&^1_h'vmYRVqskOQd_2orBHO0YR_7YVp7:QUb2Qq__,MB#KE)('!X<>UV,2DQfFk@r`+otYJhOjQ0ffO3?#=e^E+QV]%p-o#Kmd='!Zap'+Taa!TF0'$,4/$#J0RX#Kkdd'=tkA'=vtI%cgrje3u8&W%u1`k#=?KN^34@4N?7d(?34$qb`T:8Ik[f!n3-$+UZ5o#P(1:ZSf-QQRfn`N^*.3Rm])&PUj!>,MJo6h*s9>pf`petv;wtlW-<EU)X?^m+RlJmYG/_%G$LI#im*/$F])Ff)oS,TEa=t^FjtTTB@08Ztfr#cVfVu[OJI)k!7LO,M)K^TD^TIf3;+=+1C0$TA:.En5Vc_(:N$gPJvW<f/n$vS%bP2PI;V8Ks3WYYQN<6dd6r=a(A>TLG6t4s7V1of4>v@a]Nf+bug4O2X]E<iC+WE5f==;PQE**pL-r.,hsLC$Gv7(`u8W_Fj)<jTD%f3"))
       else (if block < 80 then
        "`s/swf$e+PT@UlBO<<LBO5d0[TFRAM]'X)#Zeb[)!j>gk&&S>6'>kVX%f@'rMCP:J1%O_@dgv/)o(odGWcL-(7L%/P(r/hNTH8cPX69T?Mhr,MnPr;tnDpIE]8&+`k<!QI^C$BiRN`/UT?cPGPHREtPJ.eVZiG-TS.?CK*rhg6]9[lZ$hw44mhG,$ia-`_+:eKuX7FIiPPvhR_-.;Q+P);`#L;]V$19](]DwrdT>23;O@H%m:9NJHYOIP3!Npmn(q`Z,%c?0O'Xn;0dn[7MVvf[S6F):P#285!Y:GSH*4F0=#QF#9sKPZ9b82MtO0D*bt6Bn:Z#PTIs[Om$pIPh<O>;qaL%>B%pHXwYq^M66Qrk$[44:S(%`a##[kRRh!Q#J7]*UFgb:ti$PNLO[T>tX^X<SIwVbAVn6-dkZ'>h&&].mVCS.8*;jGn5h^rumH^M$KR:BonDO0ZS_PO.Tuh^Jm@GfV+=O8AW:o#ZW0QRDPkZW6AW!U<oBQRT`[%3k%3(#ktHt,l+X49EAoqT@.,LjC#fbZoS81BQvVis$U'fSWhc%+aph`o#mkdo`vtr%ErRam]Jqr<J:%LHsB,_@VHJl84F%f'/4/eAnVwdH<XPTB,#M#0PNEK.ND^W3?HAMuRleNSVv=QhW*gk:pw(Ql?2Uk4pSWQaa$jU(SCS]]AmfpB@%<RJ.K1ZKVGHLGktv%`hN6#/6WU`C)`2c-iK4Nv-Um!N%o&'&')cpII<I[mKv-[mK^d*VPmt$JP@P$F5KaZnX5Nhc7%rO!dh'nkt_sh,eanPlYL2WV[RLMv+C6Os4JCeMNJ1t;`^uh&;d3RLBm6sTi?X],c&MUVsKhQikVbnm8,X(:rWl$cGn=)V3D)`mbO[,-JO>cMJbDdZ]7<QoXe?,fhFj$HfuM(V8DN(:sFFQh.N*gErm>UIML!qZrrsUdEt]O<#.NPtjwfQoYW'Zo7CP-GoS7QiE5S`<rakd.*E:Vn6mAOopnfMW^eMdcCUnR2vXjQVXjs/c7wva#--F]'iKDmf<9DD<h^TN[qYK)WJc*pA_rl`s;$JVhm*%bZn;Mb#`STc<+A*c<*BJ_H.=jcs2B(K0>VI_dIG?L9Cdtd[<tj+hUXP&+[iLmeHO'`efYIPrr9*]/=BrpA;8Cj)ZsBdg!sIU-wN!T_)e?hTMUM_`eTnlMe#hZJ,s0pP`,RbwD[rS%fobPSvw,mZ905_'c(da.7?js^Zl0t#w*XN'FE`gIj_+dRmh$1ZJ+6Vv3fhPPYqfs'mLH+hwr9O0YgGZkp=6"
        else (if block < 81 then
         "`:?eaPM/=5l$O5n4L14^)RfUVO91]&dkC^Et9T!X+L8Yk'Cr5EYA/oB7C't.PSdkcKKwdI-4XSNm#!)B9DZr0O91+nlO_ttN[#LRO:;TopO!j1:9OEG'=--2(BU*ZTE6:njPZV^,He9X(;@gd+2Yt(PKaJXO3q,(j,7e+%ffRNX3k*?PUEQ4TB8>Z[91g3!MVT&h^O9<VrG:kKeaV)<vR6WX85_#FkA(B#Hm1`#I=:pU]s:uO/G%eVJE.WP<OsN8FijrMoY<BO/GoWi):)U&whth^;`]`]%`&l],PJXPJ:PJZ3rMlbqT'*rA^nZih+!b'Cp*+a]m9l(Xg.i#HmgHUag+^Voh#'Zn$FAPO&J7NYK`kPH/0/l?,++W^-b6MEwXLc;GO`=4[?k#iIq*hXkLY#KAFM/Cq%]dmX1Ba7#C-ojk<)-*j`(Voh`@dc`?daS06(hWhoWnpd%]g.t#ke+AK[_!3lmT5+<-!To?LS)kH/S(wq(S(sjeS&C7OZn$bwO'h^d(EToIZj3,DO8ghNL_c*LPT(!@]&8^`oc(*Za#/$u#MStr'ZSl3'[kcg(!21n'(2!5)n6?Nq*v$lN&nL6?*^N?MuHsh$*tK@*Q!3:+:eTok18UkP2mpYRt2tD%.aY4X<QwrO4t+adk)>:VH&U)c;G7CWBT]='!1KUsV3v]Zl!+ihhRF1YLu*7Qp9codju0VZpX<k9!pAWRkb7&M)u:&qXpTdW$e]<8[daePQP+wi_>Mp!Rcr8S*EvSq*[Y^%(>2Eo/28[/,n1ocM(0&X7_vsZbtVVBDwji`pWY<Rtamb*9O/3TF!%9_F.OQ$j8()UM0S-!PV)<&Ao<LUUU?md=!$,LGp(t!W#Qu].2H>raU&5N@Vhp,P(J=O;7!6^=bD&Vp6lM^H#BrX9r#=lBP(t^gtO`gK[U)8I!t=UX;OGZSS8i<W9rn+h/BY#e0<R)wYqN^-mCna%AeNSLp[(,0ml&$G,lFQc#ftc#P[MdeN$If05::^4]),qF3WieOUG*<r]O!Z8wsu*PukwX$DXHfg=o(K=`j2MgbeU8$^eJX3->ik)3B.(&G_3Zfe.Atw`2oPJ.1EDo>RomSXY)4L1L]*!pVEUa_8lsZ'0=Za>>0R6-AK5PBBvR4,0;/IFVZ5o[fSSl8F'ewf@b!NGp$iuninfmC6L)Y3N.YKDAYN#bRsd3=mlVn@)Jt76s8rJ+Oe!SQWEKQ#ML!SweGf++b>qZE+aLKhlOOv&(71;8T_rg/_Rd8t&;!N&`wTF4s:W@-'a!L@KF"
         else "Mw3SvViU<?!L=1DPMK*i_,ko!Y@F5W]/l[vcA=E]&GioV_TR_uk[Sbe)!t_tnr@snq+2I6dRYt=hF`qM(rQ*`(WN(BlTGH_#fJ+f*6RGXMv>ZPKw(!O]bg2FS+.*<m?SW`Z9Hel&%9i3$*slfZjJcQ!Pu0LMAFfuS)gGjp@3hh#fH+@mV3>B,fAs[&A!,/*58TX(WK4]iI)<`8AboPQmQ,pTBSfPo^CG[t(/.U*Y+8rj#Vq]i=`*4nA:m:QZS>J?apTBMmn)po9_P1!NJ%W)?-*XMw06nU3P&L!S/I$TCv!(iC#Pb!W#-2PQ`*@U0wc1Msf@N9b5`DhbBTcS$<%6hF&ZM-H;QaUWvF3Va)?;5T[<<'BZ'@s#4Wdrm6fip>rsZUEKgWd1;1VZlF/]Yg7BopFMoNN,I/P')n^#mW2O>&]?!3%_OirUY,-$QiFT3ZYYHA8^&3a(;d6T)n]XJO:oNZQjtT^O3StZG.,2CN$VBPQkkpJ9G5=l&@0Ob*>5GKUWbclP:)J?!Ko!Cg?uDj_-/lO/Gc#df+GZ9S]m>r6*?,QQj^S,ZK;j)^5?33cVcY'mTq@Q<kL>.O/d4r>-?!#MlA).!p<nBgEsPven9qucOGW3d6qwN!KnZ8MuL2[ekN5Y!rISXp;Vld!!!!>!(VCo!0DRZ!9/BQ!AAjC!IpM<!S)U?!^#2L!gVRV!os*N##GDM#,;:S#5]NX#?Cul#Ikq$#S@5.#]F7,#gHpE#q^_U$$mg[$.^=k$8;^p$ASm*$Lf<M$W77h$bh9/$n#_U%!8Ml%,VC+%6c,C%AkKg%KQrv%U9C'%`jDH%kMKl%wIF_&/5RW&=Ewh&LS&u&XX'`&flka&vmK='/qJA';5vm'Fl_:'P.mM'[77!'hE=Z's`j9(+Kv2(6gKW(@s4d(Jcb*(W$nl(eAbg(ql%M)($,7)5.j!)@REW)LWF1)W)A[)etSc)sDMQ*)7B4*5EHq*A]UK*L[oq*WI'A*d;qw*pf4f+&X)7+0dhN+<)>++Gi,Q+Qtki+[wN++i&Nb+src&,(_pN,3U-k")))))))

def packet : Packet := ⟨page, 75268, 83464, 0x14021094930e13920f059015918f0908030a8d8c0d0c118a8b898e880407060b86858412831687828117, 0x90208078d8c0e0c8b8a040d050b88878986030f060a848382018581, 0xa0b058a008903018887060885020907830484828681, 0x0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 21).isSome = true := by
  decide +kernel

end W402.LongestPath.Stream.P21

namespace W402.LongestPath
open SimpleGraph

private def archive : Nat → Stream.Packet
  | 3 => Stream.P03.packet
  | 4 => Stream.P04.packet
  | 5 => Stream.P05.packet
  | 6 => Stream.P06.packet
  | 7 => Stream.P07.packet
  | 8 => Stream.P08.packet
  | 9 => Stream.P09.packet
  | 10 => Stream.P10.packet
  | 11 => Stream.P11.packet
  | 12 => Stream.P12.packet
  | 13 => Stream.P13.packet
  | 14 => Stream.P14.packet
  | 15 => Stream.P15.packet
  | 16 => Stream.P16.packet
  | 17 => Stream.P17.packet
  | 18 => Stream.P18.packet
  | 19 => Stream.P19.packet
  | 20 => Stream.P20.packet
  | 21 => Stream.P21.packet
  | _ => Stream.P03.packet

private theorem checked_archive (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 21) :
    ((archive order).visit order).isSome = true := by
  interval_cases order
  · exact Stream.P03.checked
  · exact Stream.P04.checked
  · exact Stream.P05.checked
  · exact Stream.P06.checked
  · exact Stream.P07.checked
  · exact Stream.P08.checked
  · exact Stream.P09.checked
  · exact Stream.P10.checked
  · exact Stream.P11.checked
  · exact Stream.P12.checked
  · exact Stream.P13.checked
  · exact Stream.P14.checked
  · exact Stream.P15.checked
  · exact Stream.P16.checked
  · exact Stream.P17.checked
  · exact Stream.P18.checked
  · exact Stream.P19.checked
  · exact Stream.P20.checked
  · exact Stream.P21.checked

theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_of_wire 16 128 (fun _ _ => true) (fun order => (archive order).read order)
  intro order lower upper
  exact Stream.Packet.exists_of_visit (archive order) order (checked_archive order lower upper)

end W402.LongestPath

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := W402.LongestPath.bounded_two_defects
