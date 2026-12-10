import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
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

/- A spanning-path obstruction using a one-sided certified direct-edge chord-run endpoint sweep. -/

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

/-- An executable adjacency test with precisely the same domain as `neighbors`. -/
def Diagram.boundedEdge (d : Diagram) (u v : Nat) : Bool :=
  decide (u < d.size ∧ v < d.size) && d.edge u v

theorem Diagram.boundedEdge_mem (d : Diagram) (u v : Nat) (h : d.boundedEdge u v = true) :
    v ∈ d.neighbors u := by
  apply Diagram.mem_neighbors.mpr
  have both := Bool.and_eq_true_iff.mp h
  exact ⟨(of_decide_eq_true both.1).1,(of_decide_eq_true both.1).2,both.2⟩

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

/- A one-sided certified endpoint search.  The interval/chord generator is
only a heuristic: every removed endpoint must pass an explicit route check. -/
namespace W402.EndpointMasks

private def routeCheck (edge : Nat → Nat → Bool) : Nat → List Nat → Nat → Bool
  | u, [], v => u == v
  | u, w :: ws, v => edge u w && routeCheck edge w ws v

private theorem routeCheck_sound (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool)
    (valid : ∀ a b, edge a b = true → b ∈ neighbors a) (u : Nat) (tail : List Nat)
    (v : Nat) (ok : routeCheck edge u tail v = true) : Route neighbors u tail v := by
  induction tail generalizing u with
  | nil =>
    have same : u = v := by simpa [routeCheck] using ok
    subst v
    exact .stop u
  | cons w ws ih =>
    have both : edge u w = true ∧ routeCheck edge w ws v = true := by
      simpa only [routeCheck, Bool.and_eq_true_iff] using ok
    exact .step (valid u w both.1) (ih w both.2)

private def freshCheck : Nat → List Nat → Bool
  | _, [] => true
  | used, w :: ws => decide (used.testBit w = false) && freshCheck (used ||| 2^w) ws

private theorem freshCheck_sound (used : Nat) (tail : List Nat) (ok : freshCheck used tail = true) :
    tail.Nodup ∧ ∀ v ∈ tail, used.testBit v = false := by
  induction tail generalizing used with
  | nil => simp
  | cons w ws ih =>
    have pair : used.testBit w = false ∧ freshCheck (used ||| 2^w) ws = true := by
      simpa only [freshCheck, Bool.and_eq_true_iff, decide_eq_true_eq] using ok
    have rest := ih _ pair.2
    refine ⟨List.nodup_cons.mpr ⟨?_, rest.1⟩, ?_⟩
    · intro member
      exact ((clear_union _ _ _).mp (rest.2 w member)).2 rfl
    · intro v member
      rcases List.mem_cons.mp member with rfl | later
      · exact pair.1
      · exact ((clear_union _ _ _).mp (rest.2 v later)).1

private def witnessOK (edge : Nat → Nat → Bool) (u v : Nat) (tail : List Nat) : Bool :=
  decide (tail.length = 3 ∨ tail.length = 7 ∨ tail.length = 15) &&
    (freshCheck (2^u) tail && routeCheck edge u tail v)

private theorem witnessOK_hit (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool)
    (valid : ∀ a b, edge a b = true → b ∈ neighbors a) (u v : Nat) (tail : List Nat)
    (ok : witnessOK edge u v tail = true) :
    (forbiddenEndpoints neighbors u).testBit v = true := by
  have info : (tail.length = 3 ∨ tail.length = 7 ∨ tail.length = 15) ∧
      freshCheck (2^u) tail = true ∧ routeCheck edge u tail v = true := by
    simpa only [witnessOK, Bool.and_eq_true_iff, decide_eq_true_eq] using ok
  have fresh := freshCheck_sound _ _ info.2.1
  have route := routeCheck_sound neighbors edge valid _ _ _ info.2.2
  simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
  rcases info.1 with three | seven | fifteen
  · exact Or.inl (Or.inl ((endpoints_iff _ _ _ _ _).mpr ⟨tail, three, fresh.1, fresh.2, route⟩))
  · exact Or.inl (Or.inr ((endpoints_iff _ _ _ _ _).mpr ⟨tail, seven, fresh.1, fresh.2, route⟩))
  · exact Or.inr ((endpoints_iff _ _ _ _ _).mpr ⟨tail, fifteen, fresh.1, fresh.2, route⟩)

private def clearChecked (edge : Nat → Nat → Bool) (start active : Nat)
    (witness : Nat × List Nat) : Nat :=
  if active.testBit witness.1 && witnessOK edge start witness.1 witness.2 then
    active ^^^ 2^witness.1 else active

private theorem clearChecked_hit (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool)
    (valid : ∀ a b, edge a b = true → b ∈ neighbors a) (start active target : Nat)
    (witness : Nat × List Nat) (present : active.testBit target = true)
    (gone : (clearChecked edge start active witness).testBit target = false) :
    (forbiddenEndpoints neighbors start).testBit target = true := by
  by_cases accepted : (active.testBit witness.1 && witnessOK edge start witness.1 witness.2) = true
  · have same : target = witness.1 := by
      by_contra different
      have removed : (active ^^^ 2^witness.1).testBit target = false := by
        simpa [clearChecked, accepted] using gone
      have absent : (2^witness.1 : Nat).testBit target = false := by
        rw [Nat.testBit_two_pow]
        simp [Ne.symm different]
      rw [Nat.testBit_xor, present, absent] at removed
      contradiction
    rw [same]
    exact witnessOK_hit neighbors edge valid _ _ _ (Bool.and_eq_true_iff.mp accepted).2
  · simp [clearChecked, accepted, present] at gone

private theorem clearFold_hit (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool)
    (valid : ∀ a b, edge a b = true → b ∈ neighbors a) (start active target : Nat)
    (ws : List (Nat × List Nat)) (present : active.testBit target = true)
    (gone : (ws.foldl (clearChecked edge start) active).testBit target = false) :
    (forbiddenEndpoints neighbors start).testBit target = true := by
  obtain ⟨w, _, before, yes, no⟩ := changed_by_fold _ _ _ _ present gone
  exact clearChecked_hit neighbors edge valid start before target w yes no

/-- Every search generator is allowed to miss paths. It cannot remove an endpoint
without a checked witness. This separates the mathematical trust boundary from
all arithmetic interval pruning and from the choice of chord traversal order. -/
private def witnessSweep {S : Type} (edge : Nat → Nat → Bool) (start : Nat)
    (emit : S → Nat → List (Nat × List Nat)) (next : S → List S)
    (stop : S → Nat → Bool) : Nat → S → Nat → Nat
  | 0, state, active => (emit state active).foldl (clearChecked edge start) active
  | fuel+1, state, active =>
    let mid := (emit state active).foldl (clearChecked edge start) active
    if stop state mid then mid else
      (next state).foldl (fun a s => if a = 0 then a else
        witnessSweep edge start emit next stop fuel s a) mid

private theorem witnessSweep_hit {S : Type} (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool)
    (valid : ∀ a b, edge a b = true → b ∈ neighbors a) (start : Nat)
    (emit : S → Nat → List (Nat × List Nat)) (next : S → List S) (stop : S → Nat → Bool)
    (fuel : Nat) (state : S) (active target : Nat) (present : active.testBit target = true)
    (gone : (witnessSweep edge start emit next stop fuel state active).testBit target = false) :
    (forbiddenEndpoints neighbors start).testBit target = true := by
  induction fuel generalizing state active with
  | zero =>
    exact clearFold_hit neighbors edge valid start active target (emit state active) present gone
  | succ fuel ih =>
    let mid := (emit state active).foldl (clearChecked edge start) active
    cases first : mid.testBit target with
    | false => exact clearFold_hit neighbors edge valid start active target (emit state active) present first
    | true =>
      change (if stop state mid then mid else (next state).foldl
        (fun a s => if a = 0 then a else witnessSweep edge start emit next stop fuel s a)
        mid).testBit target = false at gone
      cases finished : stop state mid with
      | true => simp [finished, first] at gone
      | false =>
        simp [finished] at gone
        obtain ⟨child, _, before, yes, no⟩ := changed_by_fold _ _ _ _ first gone
        by_cases empty : before = 0
        · simp [empty] at yes
        · exact ih child before yes (by simpa only [if_neg empty] using no)

private structure JumpState where
  vertex : Nat
  used : Nat
  steps : Nat
  tail : List Nat

private def jumpDistance (a b : Nat) : Nat := (a-b)+(b-a)

private def jumpRun (a b : Nat) : List Nat :=
  if a ≤ b then (List.range (b-a)).map (fun i => a+i+1)
  else (List.range (a-b)).map (fun i => a-(i+1))

private def jumpRunMask (a b : Nat) : Nat :=
  (2^(max a b+1)-2^(min a b)) ^^^ 2^a

private def jumpIndices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, bits =>
    if bits = 0 then [] else
      let top := bits.log2
      jumpIndices fuel (bits % 2^top) ++ [top]

private def jumpLookup : List Nat → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: rest, i+1 => jumpLookup rest i

private def jumpChordRows (neighbors : Nat → List Nat) (size : Nat) : List Nat :=
  (List.range size).map fun a => unionMasks ((neighbors a).map fun b =>
    if b < size ∧ 1 < jumpDistance a b then 2^b else 0)

private def jumpSources (rows : List Nat) (size : Nat) : Nat :=
  unionMasks ((List.range size).map fun a => if jumpLookup rows a = 0 then 0 else 2^a)

/-- The maximal unused consecutive run, restricted by the remaining edge budget.
The path checker above, not this calculation, justifies endpoint exclusions. -/
private def jumpAvailable (size : Nat) (state : JumpState) (budget : Nat) : Nat :=
  let v := state.vertex
  let left := state.used &&& (2^v-1)
  let right := state.used - (state.used &&& (2^(v+1)-1))
  let lo := max (if left = 0 then 0 else left.log2+1) (v-budget)
  let hi := min (if right = 0 then size-1 else (right &&& (2^size-right)).log2-1)
    (min (size-1) (v+budget))
  2^(hi+1)-2^lo

private def jumpEmit (size : Nat) (state : JumpState) (active : Nat) : List (Nat × List Nat) :=
  if active = 0 then [] else
    let avail := jumpAvailable size state (15-state.steps)
    [3,7,15].flatMap fun len =>
      if state.steps ≤ len then
        let r := len-state.steps
        let targets := if r = 0 then [state.vertex] else
          (if r ≤ state.vertex then [state.vertex-r] else []) ++ [state.vertex+r]
        targets.filterMap fun t =>
          if avail.testBit t && active.testBit t then some (t,state.tail ++ jumpRun state.vertex t)
          else none
      else []

private def jumpNext (size : Nat) (rows : List Nat) (sources : Nat) (state : JumpState) : List JumpState :=
  if state.steps < 15 then
    let avail := jumpAvailable size state (14-state.steps)
    (jumpIndices size (sources &&& avail)).flatMap fun a =>
      let occupied := state.used ||| jumpRunMask state.vertex a
      let row := jumpLookup rows a
      (jumpIndices size (row ^^^ (row &&& occupied))).map fun b =>
        ⟨b, occupied ||| 2^b, state.steps+jumpDistance state.vertex a+1,
          state.tail ++ jumpRun state.vertex a ++ [b]⟩
  else []

private def jumpStop (state : JumpState) (active : Nat) : Bool :=
  (active &&& state.used == active) || (state.steps == 15)

/-- Certified endpoint removal by consecutive runs and nonconsecutive chords.
On other diagrams it remains sound even when it finds fewer witnesses. -/
def jumpSweepAll (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool) (size start active : Nat) : Nat :=
  let rows := jumpChordRows neighbors size
  witnessSweep edge start (jumpEmit size) (jumpNext size rows (jumpSources rows size))
    jumpStop 15 ⟨start,2^start,0,[]⟩ active

theorem jumpSweepAll_hit (neighbors : Nat → List Nat) (edge : Nat → Nat → Bool)
    (valid : ∀ a b, edge a b = true → b ∈ neighbors a) (size start active target : Nat)
    (present : active.testBit target = true)
    (gone : (jumpSweepAll neighbors edge size start active).testBit target = false) :
    (endpoints neighbors 3 start (2^start)).testBit target = true ∨
    (endpoints neighbors 7 start (2^start)).testBit target = true ∨
    (endpoints neighbors 15 start (2^start)).testBit target = true := by
  unfold jumpSweepAll at gone
  have hit : (forbiddenEndpoints neighbors start).testBit target = true :=
    witnessSweep_hit neighbors edge valid start _ _ _ 15 _ active target present gone
  simpa only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff, or_assoc] using hit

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
  W402.EndpointMasks.jumpSweepAll d.neighbors d.boundedEdge d.size u (d.namedMask (d.precheck order u flag))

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
      have gone := W402.EndpointMasks.jumpSweepAll_hit d.neighbors d.boundedEdge d.boundedEdge_mem d.size u.val _ i.val named bit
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
  W402.EndpointMasks.jumpSweepAll d.cachedNeighbors d.boundedEdge d.size u.val (d.namedMask (d.precheck order u flag))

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
  b.diagram.cachedSurvivors order u flag

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := rfl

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

/- Local graph refutations with explicit boards and sharing of proved cases. -/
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

/- Upper bounds for actual degrees on the named part of a longest path.
    A forced degree-two vertex can restrict the admissible degrees of its neighbors. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Capacity
open SimpleGraph

def blocked (d : Diagram) (forced : Finset (Fin d.size)) (v : Fin d.size) : Bool :=
  decide ((v ∈ forced ∧ 2 ≤ (d.knownRow v).card) ∨
    (3 ≤ (d.knownRow v).card ∧ ∃ w : Fin d.size, d.edge v.val w.val = true ∧
      (w ∈ forced ∨ 4 ≤ (d.knownRow w).card)))

def capacityCandidate (d : Diagram) (forced : Finset (Fin d.size)) (u : Fin d.size) (j : Nat) : Bool :=
  if h : j < d.size then
    decide (u ≠ (⟨j, h⟩ : Fin d.size) ∧ blocked d forced ⟨j, h⟩ = false ∧
      d.edge u.val j = false ∧ d.edge j u.val = false)
  else false

def capacitySurvivors (d : Diagram) (forced : Finset (Fin d.size)) (u : Fin d.size) : Nat :=
  W402.EndpointMasks.jumpSweepAll d.cachedNeighbors d.boundedEdge d.size u.val (d.namedMask (capacityCandidate d forced u))

def upperRow (d : Diagram) (forced : Finset (Fin d.size)) (u : Fin d.size) : Finset (Fin d.size) :=
  let keep := capacitySurvivors d forced u
  Finset.univ.filter fun v => d.edge u.val v.val = true ∨ d.edge v.val u.val = true ∨
    keep.testBit v.val = true

def promote (d : Diagram) (active forced : Finset (Fin d.size)) : Finset (Fin d.size) :=
  forced ∪ active.filter (fun u => (upperRow d forced u).card ≤ 2)

def inferred (d : Diagram) (active : Finset (Fin d.size)) : Nat → Finset (Fin d.size)
  | 0 => d.markSet
  | k+1 => promote d active (inferred d active k)

def Dead (d : Diagram) (active forced : Finset (Fin d.size)) : Prop :=
  (∃ u ∈ active, (upperRow d forced u).card < 2) ∨ 2 < forced.card ∨
  (∃ u ∈ forced, ∃ v ∈ forced, d.edge u.val v.val = true) ∨
  (∃ u ∈ forced, ∃ v : Fin d.size, d.edge u.val v.val = true ∧ 4 ≤ (d.knownRow v).card)

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (rules : Restrictions G a b)

include rules

theorem actual_in_upper (forced : Finset (Fin d.size))
    (two : ∀ i ∈ forced, G.degree (real.name i) = 2) (u v : Fin d.size)
    (edge : G.Adj (real.name u) (real.name v)) : v ∈ upperRow d forced u := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases forward : d.edge u.val v.val = true
  · exact Or.inl forward
  · by_cases reverse : d.edge v.val u.val = true
    · exact Or.inr (Or.inl reverse)
    · have backward : d.edge v.val u.val = false := by
        cases state : d.edge v.val u.val <;> simp_all
      have longer := Diagram.degree_after_edge G real v u backward edge.symm
      have safe : blocked d forced v = false := by
        cases test : blocked d forced v with
        | false => rfl
        | true =>
          unfold blocked at test
          have check := of_decide_eq_true test
          exfalso
          rcases check with ⟨mem, lower⟩ | ⟨lower, w, known, mem | high⟩
          · have exactDegree := two v mem
            omega
          · have upper := rules.near _ _ (two w mem) (real.holds v w known).symm
            omega
          · have hv : 4 ≤ G.degree (real.name v) := by omega
            have hw := high.trans (Diagram.known_degree_le G real w)
            exact False.elim (rules.independent _ _ hv hw (real.holds v w known))
      have adj : G.Adj (d.label real (real.name u) u.val) (d.label real (real.name u) v.val) := by
        simpa only [Diagram.label, dif_pos u.isLt, dif_pos v.isLt] using edge
      have distinct : u ≠ v := fun same => edge.ne (congrArg real.name same)
      have missing : d.edge u.val v.val = false := by
        cases state : d.edge u.val v.val <;> simp_all
      have eligible : capacityCandidate d forced u v.val = true := by
        simp only [capacityCandidate, dif_pos v.isLt, decide_eq_true_eq]
        exact ⟨distinct, safe, missing, backward⟩
      have named := Diagram.namedMask_bit d (capacityCandidate d forced u) v eligible
      refine Or.inr (Or.inr ?_)
      cases bit : (capacitySurvivors d forced u).testBit v.val with
      | true => rfl
      | false =>
        unfold capacitySurvivors at bit
        rw [d.cachedNeighbors_eq] at bit
        have gone := W402.EndpointMasks.jumpSweepAll_hit d.neighbors d.boundedEdge d.boundedEdge_mem d.size u.val _ v.val named bit
        have hit : (W402.EndpointMasks.forbiddenEndpoints d.neighbors u.val).testBit v.val = true := by
          simp only [W402.EndpointMasks.forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
          rcases gone with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        have absent := Diagram.real_target_survives_cycles G real (real.name u) u.isLt rules.free adj
        rw [hit] at absent
        contradiction

theorem degree_le_upper (forced : Finset (Fin d.size))
    (two : ∀ i ∈ forced, G.degree (real.name i) = 2) (u : Fin d.size)
    (covers : ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w) :
    G.degree (real.name u) ≤ (upperRow d forced u).card := by
  have subset : G.neighborFinset (real.name u) ⊆ (upperRow d forced u).map real.name := by
    intro w mem
    have edge := (G.mem_neighborFinset _ _).mp mem
    obtain ⟨j, rfl⟩ := covers w edge
    exact Finset.mem_map.mpr ⟨j,actual_in_upper real rules forced two u j edge,rfl⟩
  have bound := Finset.card_le_card subset
  simpa only [card_neighborFinset_eq_degree, Finset.card_map] using bound

theorem inferred_two (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (k : Nat) : ∀ i ∈ inferred d active k, G.degree (real.name i) = 2 := by
  induction k with
  | zero =>
    intro i mem
    exact real.two i (Finset.mem_filter.mp mem).2
  | succ k ih =>
    intro i mem
    rcases Finset.mem_union.mp mem with old | added
    · exact ih i old
    · obtain ⟨eligible, cap⟩ := Finset.mem_filter.mp added
      have upper := degree_le_upper real rules _ ih i (covers i eligible)
      exact Nat.le_antisymm (upper.trans cap) (rules.floor _)

omit rules

def insertBound (d : Diagram) (active forced : Finset (Fin d.size)) (u : Fin d.size) :
    Finset (Fin d.size) :=
  if u ∈ active ∧ (upperRow d forced u).card ≤ 2 then insert u forced else forced

def namedBounds (d : Diagram) (active : Finset (Fin d.size)) (vertices : List (Fin d.size)) :
    Finset (Fin d.size) := vertices.foldl (insertBound d active) d.markSet

include rules

theorem inserted_two (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (vertices : List (Fin d.size)) (forced : Finset (Fin d.size))
    (known : ∀ i ∈ forced, G.degree (real.name i) = 2) :
    ∀ i ∈ vertices.foldl (insertBound d active) forced, G.degree (real.name i) = 2 := by
  induction vertices generalizing forced with
  | nil => exact known
  | cons u rest ih =>
    apply ih
    intro i mem
    by_cases yes : u ∈ active ∧ (upperRow d forced u).card ≤ 2
    · rw [insertBound, if_pos yes] at mem
      rcases Finset.mem_insert.mp mem with same | before
      · subst i
        have bound := degree_le_upper real rules forced known u (covers u yes.1)
        exact Nat.le_antisymm (bound.trans yes.2) (rules.floor _)
      · exact known i before
    · rw [insertBound, if_neg yes] at mem
      exact known i mem

theorem named_two (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (vertices : List (Fin d.size)) : ∀ i ∈ namedBounds d active vertices, G.degree (real.name i) = 2 :=
  inserted_two real rules active covers vertices d.markSet (fun i mem => real.two i (Finset.mem_filter.mp mem).2)

theorem dead_of_real_impossible (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (f : Finset (Fin d.size)) (two : ∀ i ∈ f, G.degree (real.name i) = 2)
    (dead : Dead d active f) : False := by
  rcases dead with ⟨u,mem,cap⟩ | many | ⟨u,hu,v,hv,edge⟩ | ⟨u,hu,v,edge,high⟩
  · have upper := degree_le_upper real rules f two u (covers u mem)
    exact (Nat.not_lt_of_ge (rules.floor _)) (upper.trans_lt cap)
  · have bound := at_most_two_marks real.name f a b (fun i hi => rules.exceptions _ (two i hi))
    exact (Nat.not_lt_of_ge bound) many
  · exact rules.separated _ _ (two u hu) (two v hv) (real.holds u v edge)
  · have upper := rules.near _ _ (two u hu) (real.holds u v edge)
    have lower := high.trans (Diagram.known_degree_le G real v)
    omega

theorem contradiction_of_dead (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (k : Nat) (dead : Dead d active (inferred d active k)) : False :=
  dead_of_real_impossible real rules active covers _ (inferred_two real rules active covers k) dead
end

theorem spanning_excluded (order : Nat) (board : PackedBoard) (spans : 21 ≤ board.size)
    (k : Nat) (dead : Dead board.diagram Finset.univ (inferred board.diagram Finset.univ k)) :
    Excluded order board := by
  intro V _ G _ a b rules _ live
  obtain ⟨real⟩ := live
  have size : Fintype.card V ≤ board.size := rules.cap.trans spans
  have full : (Finset.univ : Finset (Fin board.diagram.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    calc
      (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      _ ≤ board.diagram.size := size
      _ = ((Finset.univ : Finset (Fin board.diagram.size)).map real.name).card := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine contradiction_of_dead real rules Finset.univ ?_ k dead
  intro _ _ w _
  have mem : w ∈ (Finset.univ : Finset (Fin board.diagram.size)).map real.name := by
    rw [full]
    exact Finset.mem_univ w
  obtain ⟨j,_,same⟩ := Finset.mem_map.mp mem
  exact ⟨j,same⟩

theorem spanning_named_excluded (order : Nat) (board : PackedBoard) (spans : 21 ≤ board.size)
    (vertices : List (Fin board.size))
    (dead : Dead board.diagram Finset.univ (namedBounds board.diagram Finset.univ vertices)) :
    Excluded order board := by
  intro V _ G _ a b rules _ live
  obtain ⟨real⟩ := live
  have size : Fintype.card V ≤ board.size := rules.cap.trans spans
  have full : (Finset.univ : Finset (Fin board.diagram.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    calc
      (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      _ ≤ board.diagram.size := size
      _ = ((Finset.univ : Finset (Fin board.diagram.size)).map real.name).card := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have covers : ∀ u ∈ (Finset.univ : Finset (Fin board.diagram.size)), ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by
    intro _ _ w _
    have mem : w ∈ (Finset.univ : Finset (Fin board.diagram.size)).map real.name := by
      rw [full]
      exact Finset.mem_univ w
    obtain ⟨j,_,same⟩ := Finset.mem_map.mp mem
    exact ⟨j,same⟩
  exact dead_of_real_impossible real rules Finset.univ covers _ (named_two real rules _ covers vertices) dead

end W402.LongestPath.Fixed.LocalCertificate.Capacity

/- Minimum degrees forced by the two exceptions, and completion of a tight row. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Capacity
open SimpleGraph

def ordinary (d : Diagram) (u : Fin d.size) : Bool :=
  decide ((2 ≤ d.markSet.card ∧ u ∉ d.markSet) ∨
    ∃ v : Fin d.size, d.edge u.val v.val = true ∧
      (v ∈ d.markSet ∨ 4 ≤ (d.knownRow v).card))

def minimum (d : Diagram) (u : Fin d.size) : Nat := if ordinary d u then 3 else 2

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (rules : Restrictions G a b)

theorem marks_two : ∀ i ∈ d.markSet, G.degree (real.name i) = 2 :=
  fun i mem => real.two i (Finset.mem_filter.mp mem).2

include rules

theorem minimum_le (u : Fin d.size) : minimum d u ≤ G.degree (real.name u) := by
  have floor := rules.floor (real.name u)
  unfold minimum
  split
  next test =>
    by_contra! lower
    have two : G.degree (real.name u) = 2 := by omega
    unfold ordinary at test
    rcases of_decide_eq_true test with ⟨many,missing⟩ | ⟨v,edge,marked | high⟩
    · have bound := at_most_two_marks real.name (insert u d.markSet) a b (by
        intro j member
        rcases Finset.mem_insert.mp member with same | old
        · subst j
          exact rules.exceptions _ two
        · exact rules.exceptions _ (marks_two real j old))
      rw [Finset.card_insert_of_notMem missing] at bound
      omega
    · exact rules.separated _ _ two (marks_two real v marked) (real.holds u v edge)
    · have upper := rules.near _ _ two (real.holds u v edge)
      have actual := high.trans (Diagram.known_degree_le G real v)
      omega
  next _ => exact floor

theorem spanning_covers (span : d.size = 21) (u : Fin d.size) :
    ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by
  intro w _
  have size : Fintype.card V ≤ d.size := by
    rw [span]
    exact rules.cap
  have full : (Finset.univ : Finset (Fin d.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using size
  have member : w ∈ (Finset.univ : Finset (Fin d.size)).map real.name := by
    rw [full]
    exact Finset.mem_univ w
  obtain ⟨j,_,same⟩ := Finset.mem_map.mp member
  exact ⟨j,same⟩

theorem mandatory_edge (u v : Fin d.size)
    (covers : ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (tight : (upperRow d d.markSet u).card ≤ minimum d u)
    (possible : v ∈ upperRow d d.markSet u) : G.Adj (real.name u) (real.name v) := by
  have subset : G.neighborFinset (real.name u) ⊆ (upperRow d d.markSet u).map real.name := by
    intro x member
    have edge := (G.mem_neighborFinset _ _).mp member
    obtain ⟨j,rfl⟩ := covers x edge
    exact Finset.mem_map.mpr ⟨j,actual_in_upper real rules _ (marks_two real) u j edge,rfl⟩
  have same : G.neighborFinset (real.name u) = (upperRow d d.markSet u).map real.name := by
    apply Finset.eq_of_subset_of_card_le subset
    simpa only [Finset.card_map, card_neighborFinset_eq_degree] using tight.trans (minimum_le real rules u)
  apply (G.mem_neighborFinset _ _).mp
  rw [same]
  exact Finset.mem_map.mpr ⟨v,possible,rfl⟩
end

theorem edge_step (order : Nat) (board : PackedBoard) (span : board.size = 21) (u v : Fin board.size)
    (tight : (upperRow board.diagram board.diagram.markSet u).card ≤ minimum board.diagram u)
    (possible : v ∈ upperRow board.diagram board.diagram.markSet u)
    (next : Excluded order (board.addOld u v)) : Excluded order board := by
  intro V _ G _ a b rules maximal placed
  obtain ⟨real⟩ := placed
  have edge := mandatory_edge real rules u v (spanning_covers real rules span u) tight possible
  obtain ⟨extended⟩ := Diagram.real_addOld real u v edge (fun h => h.symm)
  exact next G rules maximal (board.real_old span.le u v extended)

theorem mark_step (order : Nat) (board : PackedBoard) (span : board.size = 21) (u : Fin board.size)
    (upper : (upperRow board.diagram board.diagram.markSet u).card ≤ 2)
    (next : Excluded order (board.confirmTwo u)) : Excluded order board := by
  intro V _ G _ a b rules maximal placed
  obtain ⟨real⟩ := placed
  have bound := degree_le_upper real rules _ (marks_two real) u (spanning_covers real rules span u)
  have two := Nat.le_antisymm (bound.trans upper) (rules.floor _)
  obtain ⟨marked⟩ := Diagram.real_confirmTwo real u two
  exact next G rules maximal (board.real_confirm u marked)

theorem short_row (order : Nat) (board : PackedBoard) (span : board.size = 21) (u : Fin board.size)
    (short : (upperRow board.diagram board.diagram.markSet u).card < minimum board.diagram u) :
    Excluded order board := by
  intro V _ G _ a b rules _ placed
  obtain ⟨real⟩ := placed
  have upper := degree_le_upper real rules _ (marks_two real) u (spanning_covers real rules span u)
  exact (Nat.not_lt_of_ge (minimum_le real rules u)) (upper.trans_lt short)

end W402.LongestPath.Fixed.LocalCertificate.Capacity

namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire
open W402.LongestPath.Fixed.LocalCertificate.Capacity

inductive Command where
  | branch (u : Nat)
  | mark (u : Nat)
  | edge (u v : Nat)
  | short (u : Nat)
  | three
  | adjacent (u v : Nat)
  | high (u v : Nat)

structure Checked (n : Nat) (b : PackedBoard) where
  children : List PackedBoard
  close : AllExcluded n children → Excluded n b

private def finish {n : Nat} {b : PackedBoard} (closed : Excluded n b) : Checked n b :=
  ⟨[],fun _ => closed⟩

private def single {n : Nat} {b child : PackedBoard} (step : Excluded n child → Excluded n b) :
    Checked n b := ⟨[child],fun impossible => step impossible.1⟩

/-- The capacity test uses the same certified witness sweep as the coverage theorem. -/
private def packedUpperRow (b : PackedBoard) (u : Fin b.diagram.size) : Finset (Fin b.diagram.size) :=
  upperRow b.diagram b.diagram.markSet u

private theorem packedUpperRow_eq (b : PackedBoard) (u : Fin b.diagram.size) :
    packedUpperRow b u = upperRow b.diagram b.diagram.markSet u := rfl

def certify (n : Nat) (b : PackedBoard) : Command → Option (Checked n b)
  | .branch u => if h : u < b.size then
      let v : Fin b.size := ⟨u,h⟩
      if ok : b.diagram.marked u = false ∧ (b.diagram.knownRow v).card < 3 then
        let children := b.fastChildren n v (fronts n u [])
        some ⟨children,fun all => split n b v [] ok children rfl all⟩
      else none
    else none
  | .mark u => if span : b.size = 21 then
      if h : u < b.size then
        let v : Fin b.diagram.size := ⟨u,h⟩
        if enough : (packedUpperRow b v).card ≤ 2 then
          some (single (mark_step n b span v (Eq.mp (congrArg (fun row : Finset (Fin b.diagram.size) => row.card ≤ 2) (packedUpperRow_eq b v)) enough)))
        else none
      else none
    else none
  | .edge u v => if span : b.size = 21 then
      if uv : u < b.size ∧ v < b.size then
        let a : Fin b.diagram.size := ⟨u,uv.1⟩
        let c : Fin b.diagram.size := ⟨v,uv.2⟩
        if ok : (packedUpperRow b a).card ≤ minimum b.diagram a ∧ c ∈ packedUpperRow b a then
          some (single (edge_step n b span a c
            (Eq.mp (congrArg (fun row : Finset (Fin b.diagram.size) => row.card ≤ minimum b.diagram a) (packedUpperRow_eq b a)) ok.1)
            (Eq.mp (congrArg (fun row : Finset (Fin b.diagram.size) => c ∈ row) (packedUpperRow_eq b a)) ok.2)))
        else none
      else none
    else none
  | .short u => if span : b.size = 21 then
      if h : u < b.size then
        let a : Fin b.diagram.size := ⟨u,h⟩
        if low : (packedUpperRow b a).card < minimum b.diagram a then
          some (finish (short_row n b span a (Eq.mp (congrArg (fun row : Finset (Fin b.diagram.size) => row.card < minimum b.diagram a) (packedUpperRow_eq b a)) low)))
        else none
      else none
    else none
  | .three => if span : b.size = 21 then
      if many : 2 < b.diagram.markSet.card then
        some (finish (spanning_named_excluded n b span.ge [] (Or.inr (Or.inl many))))
      else none
    else none
  | .adjacent u v => if span : b.size = 21 then
      if inside : u < b.size ∧ v < b.size then
        let a : Fin b.diagram.size := ⟨u,inside.1⟩
        let c : Fin b.diagram.size := ⟨v,inside.2⟩
        if bad : a ∈ b.diagram.markSet ∧ c ∈ b.diagram.markSet ∧ b.diagram.edge u v = true then
          some (finish (spanning_named_excluded n b span.ge []
            (Or.inr (Or.inr (Or.inl ⟨a,bad.1,c,bad.2.1,bad.2.2⟩)))))
        else none
      else none
    else none
  | .high u v => if span : b.size = 21 then
      if inside : u < b.size ∧ v < b.size then
        let a : Fin b.diagram.size := ⟨u,inside.1⟩
        let c : Fin b.diagram.size := ⟨v,inside.2⟩
        if bad : a ∈ b.diagram.markSet ∧ b.diagram.edge u v = true ∧ 4 ≤ (b.diagram.knownRow c).card then
          some (finish (spanning_named_excluded n b span.ge []
            (Or.inr (Or.inr (Or.inr ⟨a,bad.1,c,bad.2.1,bad.2.2⟩)))))
        else none
      else none
    else none

inductive Event where
  | step (cmd : Command)
  | reference (slot word : Nat)

def translate (n : Nat) (b : PackedBoard) (payload : Event × Nat) :
    Option (SlotMemo.Action PackedBoard Nat × Nat) :=
  match payload.1 with
  | .reference slot word => some (.reuse slot word,payload.2)
  | .step cmd => (certify n b cmd).map (fun c => (.split c.children,payload.2))

def machine (n depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Nat → Event × Nat) :
    SlotMemo.Program PackedBoard Nat where
  depth := depth
  destination := storeAt
  decode := fun b _ off => translate n b (read off)
  embeds := fun prior b word => prior.included b || prior.positiveEmbedding b (coordinate word)

private theorem all_of_members {n : Nat} (xs : List PackedBoard) (h : ∀ x ∈ xs, Excluded n x) :
    AllExcluded n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp),ih (fun y mem => h y (List.mem_cons_of_mem _ mem))⟩

theorem completed (n depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Nat → Event × Nat)
    (fuel : Nat) (b : PackedBoard) (out : SlotMemo.State PackedBoard)
    (success : (machine n depth storeAt read).visit fuel b ⟨0,0,.empty⟩ = some out) : Excluded n b := by
  classical
  let p := machine n depth storeAt read
  let live := fun d : PackedBoard => ¬ Excluded n d
  have cover (d : PackedBoard) (pos off : Nat) (children : List PackedBoard) (next : Nat)
      (eq : p.decode d pos off = some (.split children,next)) (present : live d) :
      ∃ x ∈ children, live x := by
    change translate n d (read off) = some (.split children,next) at eq
    generalize data : read off = payload at eq
    obtain ⟨action,after⟩ := payload
    cases action with
    | reference slot word => simp [translate] at eq
    | step cmd =>
      cases h : certify n d cmd with
      | none => simp [translate,h] at eq
      | some checked =>
        have found : some ((SlotMemo.Action.split checked.children : SlotMemo.Action PackedBoard Nat),after) =
            some (.split children,next) := by simpa only [translate,h,Option.map_some] using eq
        have same : checked.children = children := by cases found; rfl
        by_contra impossible
        apply present
        apply checked.close
        apply all_of_members
        intro x hx
        by_cases closed : Excluded n x
        · exact closed
        · exact False.elim (impossible ⟨x,same ▸ hx,show live x from closed⟩)
  have transport (prior current : PackedBoard) (word : Nat) (valid : p.embeds prior current word = true)
      (present : live current) : live prior :=
    fun impossible => present (copy n prior current word valid impossible)
  have safe : SlotMemo.Cache.Safe live (SlotMemo.Cache.empty : SlotMemo.Cache PackedBoard) := by trivial
  have noLive : ¬ live b :=
    (SlotMemo.Program.visit_sound p live cover transport fuel b
      (⟨0,0,.empty⟩ : SlotMemo.State PackedBoard) out safe success).2
  intro V _ G _ a b rules maximal realization
  apply noLive
  intro excluded
  exact excluded (V := V) G rules maximal realization

end W402.LongestPath.Fixed.LocalCertificate.ForcedWire

/- A bitstream decoder for independently recorded spanning graph operations. -/
namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire

structure Tape where
  page : Nat → Nat
  word : Nat → Nat
  slotWidth : Nat
  wordWidth : Nat

def Tape.field (p : Tape) (offset width : Nat) : Nat :=
  let j := offset/2048
  let bit := offset%2048
  let low := p.page j >>> bit
  if bit+width ≤ 2048 then low % (2^width)
  else (low ||| (p.page (j+1) <<< (2048-bit))) % (2^width)

def Tape.storeAt (p : Tape) (_position offset : Nat) : Option Nat :=
  if p.field offset 1 = 0 then none else some (p.field (offset+1) p.slotWidth)

def Tape.read (p : Tape) (offset : Nat) : Event × Nat :=
  let tag := offset+1+(if p.field offset 1 = 0 then 0 else p.slotWidth)
  let head := p.field tag 2
  let x := tag+2
  if head = 0 then
    let slot := p.field x p.slotWidth
    let j := x+p.slotWidth
    if p.field j 1 = 0 then (.reference slot (p.word (p.field (j+1) 1)),j+2)
    else if p.field (j+1) 1 = 0 then (.reference slot (p.word (2+p.field (j+2) 4)),j+6)
    else (.reference slot (p.word (p.field (j+2) p.wordWidth)),j+2+p.wordWidth)
  else if head = 1 then (.step (.mark (p.field x 5)),x+5)
  else if head = 2 then
    let u := p.field (x+1) 5
    (if p.field x 1 = 0 then .step (.short u) else .step (.branch u), x+6)
  else if p.field x 1 = 0 then (.step (.edge (p.field (x+1) 5) (p.field (x+6) 5)),x+11)
  else if p.field (x+1) 1 = 0 then (.step .three,x+2)
  else
    let u := p.field (x+3) 5
    let v := p.field (x+8) 5
    (if p.field (x+2) 1 = 0 then .step (.adjacent u v) else .step (.high u v),x+13)

def Tape.run (p : Tape) (n fuel : Nat) (root : PackedBoard) : Option (SlotMemo.State PackedBoard) :=
  (machine n p.slotWidth p.storeAt p.read).visit fuel root ⟨0,0,.empty⟩

theorem Tape.excludes (p : Tape) (n fuel : Nat) (root : PackedBoard)
    (checked : (p.run n fuel root).isSome = true) : Excluded n root := by
  cases h : p.run n fuel root with
  | none => rw [h] at checked; cases checked
  | some out => exact completed n p.slotWidth p.storeAt p.read fuel root out h

private def threeMarks : PackedBoard := ⟨21,0,7⟩
private def sample : Tape := ⟨fun _ => 14,fun _ => 0,1,1⟩

theorem three_marks_check : Excluded 21 threeMarks :=
  sample.excludes 21 1 threeMarks (by decide +kernel)

end W402.LongestPath.Fixed.LocalCertificate.ForcedWire

namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ForcedWire

private def t5 (i : Nat) : Nat := (if i < 3 then (if i < 1 then 0xa26438d8b498e3a0eee2c1791303c98b8662c990e364b321c6c926438d91d28424231b0ac451fb8805e26990e3641321c6c7f34620d21c14c391a198cf5b1da710e11d08c651a0d06834521d2ce1b0d06872b470d9388c3ba2306c6ea88054480d0693432528367e198d28f6311a2a2e068c45e42e2186aa8901a168d12e61a0d068d42558a0563f0bc68b830d0691c1a148d09ccb6101790906615c5250678d8946842341f1a0e8d06c6944b0cab08c682a341a398d3530d23826c44ad94e678d84568f1b394c1a8c1754181f0f5e8d9b31233672290cd49218f81a747c599260b4a039d12913b4041d81284056a24ec06c49b5804d81f4c261e8708c18220c else (if i < 2 then 0x7418c871b3264025e3219070bc3394f4190e368ec531de52006438d9a8c7343c298fa6438d926084241b10034f240dc7b6a1bb504c80e400a46120ee60e1788329d80a38d8563f990e3677321c6ceb88806a29ccae6438d9481b72b10c73321c6cdeb44459b58885344a06ae561b8e26438d88548723100bc1f2099281f98786625990e3669321c6cced444598e290630a9b1c282b1af13109c79321c6c6438d8c871b42621493c321c6c6438d9a90631cfc282b18d38c66438d9861251090884580d2985a6438d8c871b190e36321c6d170115890862fc2560c871b190e36321c6cfc5d321c6cb66438d95cc871b2a990e36537a2513d4862a46a5886630178 else 0x80aa6620a66380a3e10218060bf0301131f015f3e018f2d01671516db010fc80804dc38097ca404dc784703c6fe1c068e4607be1a2180ae83807f9d80739c80b5970b6f8106e4d12889b3a7e01ce561d070dc0f2f58182299902298f086432024e7e055e282380e88704a21ac2b7270c3b1e0fc2f1c19901c18f07e42c019e3206d66e019e3c21866843b58748564807d61c1f85b34076759903618988e049d7c6c105ccc112c1c3709d10300df3a00e32f01e3170acb040cc640c0bbc1c4f0c871b03bd12d644f0038c582b2c0c3301c6867b43405ae642187e6438d8ccc871b098ca83f0d46de6807fe3e178e0e19816c8c80779800978d0b718285e190e36)) else (if i < 5 then (if i < 4 then 0x2a24128a43530bd085a65b010bc661aa91e966a351c96522d2c8c29522d2cf8b13a124d6254a290c42f41f4a0eaa0c1094c5611b51c861b513800562f0ad88e4b0bb122894960ab92080d47319f826c49a584508f6b512c1eac198a351eb65604b91af6524062581704a2291d46058e03cd1f165a5300d6886b394c028c0d3e21d307817a81803580806d89806b8280ab90015f9a8099908057858b6b8009e1a08016e0401d62c02b67a02364a022e4c01a62223815b10011b0f01172200d30c11c093ad8482a78501598e81998308e038206014e0e010632021e34021670018e58013e2421822f3c06db18022f1e13c0418b80859b006394004784301c8860 else 0x28baa42152352caf7100bc61723d2cb64c71f07771c0bc8b00cec503319d294532ba510d6555225cca69405211810560b8fdc2c2f16588c45e26ad1af6894211c1c4b13d88d5b351f165a398d4c4b5a23b121f0b4456e24b90cc67ad8fd38a308f8463aaa3c15210a9189e1eaa3e1522094622f148c9323cf168f53492c948b1a210dc45723d2c8294522f1691006621aa3e1c924b4f10588d5b1ec516f6849988f5b270fd187eb4629a4864d18c55070a44638108602a91eb66a4105fe301991c3b542c2a0c150d0a8d8a60da51486a3d90926b398ca8d842311790c3754182a28151a0f45233128b8b1bd30e508b832a0c151505271514c4a4d0c631c33543) else (if i < 6 then 0xa38c05626e256313f18a00c5001d148e444843323814c71c4283514e6655a49aca40db9908640a91eb67d5a222cf6c4429a2b0357320dc7f3a214c2a743918105e02904cac0fcc283315ce8e481053025e8c833bb51116738a418c166c7050ac79c4e42720e104109c89e38c270188c45399ce7909c85a4f21380a4739e312126099a320cd48318e7e08158e29c7384b04266212f109784a311a8f8b2f21e14c3d84ac4250212d0c45a5a98b70978623f12886b426e14852946a39229037b130cc5a392d1b81158a0862fc26414924b2526e662492cfc6f8d02d1ea69635a51706694a22992c88332330dc6d72391ea65a2719528f5331a91c9100a620bd17d else 0x508039cc8370b4bd62c162e4608a6422190782138c81578b88e13a2120e886b0adcb80f8c3c3f06c706740706421f90f00678681b59f01f3898860fa10ed6132159381f58487e1ecd0b5636440d862c2387275f1d04173b0dc3b4478037ce0038cbc078c70331a8e9b1d10d6067908863d12d64504038cb4330f50923b19ed0a01a59a0861bb507f6280106421983657f19057f210ec1319887e148dbc100ffc943302590d00ef1e012f1b0bc622dace831d10c664e804bc342f06e52a07432da1814c3172362c66e42019a81f78c87e35c117164f820a906c280d3ca837155a876d4072039382918185e26ca4c028e3a1590ac48b58c66923b351a8773260bc)))
private def t6 (i : Nat) : Nat := (if i < 11 then (if i < 9 then (if i < 8 then 0x844b019d00698b403000d40c1204090113c923e2d148a0382042187472992b6054224ec0674a63300dd34f4e4a484e5242240412002791481d9080684014a5317803a80003580806d8e806b8200ab93015f9e00999400578309e1a04016e1001d63c02b654023656022e5801a61823815b0a011b0201170b00d30711c053ad8182a78281598f81998008e00821a014e1201061e021e2802167e018e66013e2a21822f4106db100ae70e13c0418680859e806398004f888860d910c70154ce414cc90147c044300c17e2602263602be6a031e6c02ce341f904009b84812f90019b8908e098dfc240d1ca40f7c2043045d1600ff1800e740016b370dc9a2511367 else 0x1918361b1a0d1d36191a0b8d0546826884044183306822340f3206d30f9a86003583006d85024241210278686805b870075858341c472283714190434029c40020c300212010810c8a021e21836345c183417e1a05090284014183f0e8c1b10b9075d0e0e838741837068b3b0e8d16761b1a0c8d05c682a88484420220e11060cc1f1a098d0687c111a0d0d81e6479d836988c1374d4935292503ba4949290815e87c09d4101206090200af0113c421d2d148a048206218842299276074a290c0aa808a63101b98968ea0108449d9eb65319b8ea29a827a7252729216a04090113c4224ed148a028202218843a580e98bc24081202090013c42252476921814e) else (if i < 10 then 0x69e9c969486a9832747ad8e8c85894205116834a64304628f9b452290c142c531d44b474ea27a625a3a1a32306d0c177310d40e1cc4b4a434f330aba8a6a4a09e9896948e8ca83632306d2432306c64a0d86864a63705f50c048582424191e369e1a1a0d0a06840341c191e368e3a6a286cc8f1b450c8216010903486452506820a1205080fc1a17323cec342ab48198684dd2504e4c4746434e92623a327311d190d3968e8695822740fa607a90e8a4523ceca479d948f3b1d0e8a4521d0e94c5e0d06991e367272498c35a85803583006d84824204f0d0c06868075850341c472283314170430021a010616010810c32306c326460d83417e180508028307e else 0x20687834381a1623914258a118222010f00870043402162191404384308c68b83108a1c050d028587e0d07c683a341b5a346c2f4c17460dc123512006b110487824384f0d1306880343c1a1a0d0b11c8a13c509411200880043c021c010d10c8a021e2184ac45c188c50f0287014343f108c331c6c428438d87c69028360e8d1087c1b1a4d0c2f4c4e0eba4988ea68c43e0f044e9040db0b00d70913c442c3212298ea23a1a73d351d0d192836664102688858a619283662820a10110b0c8489418192991c323c6d247421996a50814c73d351d3a8a69e9c9a8e869e8ea27a72523a1a1a34ec34642c0d298cc6a1d39c9a96948e9a933b0f1d4534c858a23a8a)) else (if i < 13 then (if i < 12 then 0x189c6842343a506c741fa62f0ada8c3b0d3a6a09d3504e435070321c6cdc321c6d3509874d0d1d10661a820a2611100c87832192991c7491d0d191a36a273d350d39a869c83464253a346d0c27244c01ac44122021310908405327868989a51ece93472291486190e366283c3908e869c74646438d9b84ee9a8a9243248e9b41118a201f84ae3a321a7451d0d190e364610ba286a9846e5a3a1a8a3e6d148a43050e14c72d1d0d0eb908c868686430d0c861a190c343218694c5e1d1eb61ad4381220090f13c8a3a4d148a0e8220010f0087086191c363ad884c871b0f8d0683b44a63307dd3504f4e4d4c4346470da38c49ad86b511006b100487024344f0d1 else 0x68190e36761b8a360c931b413a8a2a09e9c9694928e8e8a431b0ee986ef474d869d4434642a9868de88e421aa61ca11a3652333a214c35a8d024644f248f8b452286a08c886190e36331a19298bc357210d191e9668d908d1b21246668d8c8d1b0d0e874a606af0c688350305a1c6c9c7410d1916961a5a39692869ca4349498d9185f0a8246c12340919048c0245c4f12871b250e36374a1c6c6a343ad8cce931b211276a0d8c4c941b250e88333d0b5d85f4c661db928692884271e2b0a5d4534ea29a721aa253085c84349478d8f8746218c8749198e8c1b1918361a531583ee4a1a6a25191e364a523c6c8c245012260910048789e1d1e363a3c6c52346a) else (if i < 14 then 0x15e1a279241a08b22e150e0646253118484006b8380ab8c00578689e0d0ef6114a4b1917128e8c4542a1c310807470d91864a29a990c1b8a3e6d1404780d0d16860a2e1d34347b4c7512d2925190d1d16367e396868e914b0d1d16368617ea2e00d63e090700af1d13c3478034c74472287b142f0480023c0107009f1710c8a027c5c43104686831f8a3c1f8343d1a40a0d81ea8e832531883dc74346438d94a070a49998e364e39e86948b4b0d1928364a32506c8c8746a3e0920048f00578e89e1a4201a63a23914438a1f8240011f008f004f8b8865124c641322c6c7e6438d8f551d0f4a6370bdd452504b49474e41398a052512cbc291e1236091d13c8 else 0xc6e39e9a869d067350d3a68686907333090f01330e13c522d2d043f28a884382a12298a460da89d34f4c4a50788741916366e1915361a1f74d252518369a1a3e6c6460d850d088b85424531190681a1e0c2868445c323a251510870542453238ea27a7514d3d312d292119291e8dc1e3a89a9694941b314d251a0ea29a5a52a60d13369468621e1494c7e39e949cf4a484343433d9b8ea2721a7a39c92869cf4e4d484346468d998f473931210d3988e869e661a19ecbc11947439e96869cf434649a510c8a4a62731150e9a6a625a3275135312d290d1928364e39c9a989492869d44c4b494fc73d3102bc341916369e3a8a49e98969286950e14c7250d1210)))
private def t4 (i : Nat) : Nat := if i < 7 then t5 i else t6 i
private def t8 (i : Nat) : Nat := (if i < 18 then (if i < 16 then 0x68f233d9d1c46793a388cee747919d488e2446f22368d1e46695639e268138fe347119a548f2333c252088441a488d3491192922345c218a70970221c6cca4438d8887bf220fc5d8c0510b5e442584461623c8d1782bb9106e319117488b63491196488ae94711a2a0cc5f22299108844a6288d1e464f5e2a910889644495a3c8c8e9c4d8484231ad290532124765a494c749318788aa44a4f208a4a620a110914661fa526e62621d30b9036d3040e52425a1f0a5d3504e4c4a48474949a18d83ee827252321d74503d1a944b330786ae9a5a1a06b8e80998709e0a1a11170c8e89454421c150914c13861d163672522d2c350e01a19ec88b86474421c150914 else (if i < 17 then 0x79f81179a89e020cb4027e018e56218924432905533605332410c4505fa280899800afa080c798814880a421f914009b9c012f9608e2c8dfce00d1ca043145d3200ff4200e73c016b2e0e910748437128a2325144607f99074fc3a421b8ca94511a4301274411c8b44e02514465b4a288d1e80679680679f80679088643c91c76be881f8f69451194c89688082e6e0896421b8de89c006f9e807194844882242198945119c5e91981a598016b9088630a514465b4a288c2632d0c2f210fc671b79c01ff9285e39086625b28601de6619210bc224391194884633a0b273211c859500210ef62244429906747918891f0a63e9d1036791a0653e129105644911f4 else 0xf021188bc863caa4e15350a9d87a29198945c59e698f6845c195270a9b02939b0a6252686738e3aaa5a1533094521a98e2846f32d9105e331dd48f4b351a8e4b2916964635a916967c59a50926b33a51486637a30a517d527084a62b195a8e432ea89c842b178dac472596589144a4b15dc91486a398cfc55624d2ca6847b5a89651562dc51a8f5b2b12dc8d7b2922412c4d8251148ea323c712668f8b2d2988ab44359ca64346279f216984cd48c01ac88036cdc035c94055d000afce404cc981242278692005b9400759e80ad9f008d9d008b9508e1a880d3f01172711c49409a202a79a01599188e238248014e58010686021e66021676018e5e012110c11)) else (if i < 20 then (if i < 19 then 0x58caa168f534b2b528b8355a521cc96861992a06e57b91c8f532d1394e947a9a9548e49045320de942949f5231a91a9657b9885e51b91e969d263a003bb9e85e49a06766a1995294a29a652886b4ba912e6954a23908c8c2b1647ee5817936c4622f23d68d7b48c108e5025922c46ad9a8f8b2d1cc6a646ad225892005a43b722dc86633d6d029c938500232dd53f0aa1055104f1fd5400aa184a31178a4649a2678b47a9a4964a458d2106e43b91e96834a29178b4904332155400e4925a7906c46ad9fe28b7b424cc47ad939028c815a314d243268ce6a94052231c8c4311d48f5b352082ff390cc8e3eaa5815270a97054f05317528a4351ec849359cc654 else 0xc83656069e961b92ed47d6a24901d20148c902f23e54701473e0acc76245ace73491d9a8d43b9a385e051ce42b23f14c18b00c58462c20e8a47222841992c8a659e2561a8a7353ad24d65206dd4c4330d48f5b5fad1116bd62214d2601aba986e609d10a6573a1c8c8c2f11c8269807e65619932747244a29896f4641ae5a888b5ac520c64d363930565de2b41398b092885684f2ce1590c46229cd6b3c85682d2790ac8525acf18909325cd19066a418c73f250acb34e5ac29a215410a80854025188d47c59791f8a63fc298214910a70622d2d4c9d8540311f894435a1580a46b4a351c92501bd9a0662d1c9696008acd4432861530a49259293733124967e) else (if i < 21 then 0xc8a404dca8097d040cdccc471546fe54068e9407be52218a6e9b807f9c8073b080b5ac06e4d12889b3ac601cea61b8de5eb370b174404534210c8c0109ce80abce0471a512a074435856e9e07c6601f8ba3835b0383420fc8fc033cb80dad7c0f9cd0431850876b2a90ad200faca83f1fe68deb1b4306c33711c7b3af9f020bae06e3ea27e01beb201c6a003c67a198d474d8e886b033d08431e896b22c401c69c198fe8491d8cf68d40d2d54431e5a83fb350083420cc5d2bf9d02bfa1076098d483f1ac6de4a07fe8c19896c9700779f80979e05e3116d67418e886332b6025e5c178bb2a583a196d1c8a639b91b167572100d580fbce83f2b608b8b48c115 else 0x8394909ca4849a94073e6a4c090313c4224ed148a268206218843a581e98bc3a3d2cb5018d49401ac9c124c279247c5a29144b04a0024a21914941946089e29287e2112764d1098d03a25d312d980b727030742a9908922049089e24c52076474222a110f55e26298bc07d48401ac88036cf8035c94055d1c0afd7404cd2402bc9c4f0d2300b72900eb3f015b4b011b4c01174d00d32d11c0ad95808d91808b9600699408e239d6c90153c980acd000ccc844710c12e00a72a008330010f35010b6000c754009f3610c117b1036d9885739789e020cb8042d78031d44027cc8431748867a0aa6b40a668a0a3e442188a0bf3401133c015f56018f5701673b0f)))
private def t9 (i : Nat) : Nat := (if i < 26 then (if i < 24 then (if i < 23 then 0x60148e9a827a5a1a3a406d1c22406c74c27480d969d45352504f4e4a4443543b2fb948e8696dc901b3318dd44443431198868f231f027504006b2d00db320498824c0125e27869a034dc03accc47228d3140904d4026e01066801310097804104322809b086358d17065b05f9a814c40a60052f0296814103f088c1b378d0691a08e358d0c46691a33a920366544c42260112f089684410331b4e862331b91a4661223c6c445d1a3c8c7c5f3a2da91a4609a623186e26081ca49484aba95024a41250015e042780a843a596629145504a44315d4893b29a5148651540853199010d49c1250015e04279247c5a29144f049c43128a4328aa040e89f4c4f6e5c6c else 0xd834dc47228fb147904fc029cf8020cf00270013710c8a027e218fec45c19ec17e7a05380fc9a3e8d0ae66774f83a701d330dc1a190cfa343119ec686233c8d0c46773a406c6233aa2721138089b844cc331fc88e72442406c3426388d1b488d43e37bd19e989c837451139c8886942337230074a11868d30009a874cc226208834a64b0e83486113a08e9d3504e4751801a2cec62337088751a822110881773510c14d42266193104470da991c6175139352d1d2d1f8e6a3a1a348c74ea29a927a726a625a52221aa1d9a48943b431ace941b11388869d04b47435198521d28368e2924761a677311d0d4620e8f230d2928363a6522506cdc6774d412d1d0d4) else (if i < 25 then 0x64f0d421347d1a38e9a8a8590c47e29914fe0a2004fc027a2692108fc47a2990c8774d45438d1b26858644c91d36828315003f22dd44f444e9a9282623a221a620d0c466e3fba4a08e86988349519f5f902e928a7b7514d413d110d53228f9b476168ec14f0531c7434f24419d9088442110694c5a771a113a8a6a4a09c968886a876753a406c623331dc68ca3113924d6223a406c44d499d88988d23231cdd4444b43119ab53b049d024e0126e27869e034e41a700d3311c8a3cc51dc13a009c804e0026e013310c22346cea34736a398c623406ce2341a0d188bc3119bc8901b35188bc67a637a31c6301a9e00359e806d9d024e4127027869f005b9980759 else 0x8d051802880143009b08649c5014310c8d1a2e0d162a187e4791224890e346da627236411aa28035a30250c12842786a3805ba2034d8472291f148b051c029d140284013610c8a4a0d1f048d150c3f0e922345b9225d420e9b06e1121ce8e234291042e6c088e4b231b698ac971a388d14e47b588a400441a388d2c7311d113a88e8886868e23431d0474f2e9a82723a1a8f02d1e363119b8ea29a73d351d0d0d0c466647a2687464ec1d28874a63eb9e9a988e86868e234d02ee800890c1500227c193b044223c6c34a64720494104a0006b9e824fc1120769e211a36228322346c7502c9e873d2d113fb9a8690836b13298f7a9f8035a0825004862451200a)) else (if i < 28 then (if i < 27 then 0x476d53c129c093c13c42288c33b452293e0a70862506769d223c8d0894c5e3cb9488895204a882ab9e0253c129c278b45a52ad28c1be800893e4498da76989c220d0c468e3948888901b27168a472588a65286232326f552006b4d04a882540129c094c13c354c1a9e0d4e11c8a53c529415200a800538029821914053843294686834d8aa2055002a7015343f0e94634311a848931b4f8d0c469d924d9d0c4699a63328cd4c0ea587453553188e1b113a6a09e9a889d34f4d444e9a827a621a6a47265d4444ea28222224706844e623a952224ecdc973a406c44ea22274d413d3511352387480d88b546006b4504a189e459a900d4406a1834d847246292314 else 0x8822531fd99371d8731211d0d312446563a09e8e988343119486845188d55401acfc12a8095304a909e4528f6749a2914ab055402a6013e9a219049c5aac687833f8aa805530fc0739f81a188d53145a0d0684ca755441122f6a5a6271d4444e5a4a5319cc4443444a0d938b453188a8495304a9025404f06834a71a529126367a2aa206844531a86988c9446aa8095004a9825484f0d5506a98069a888e452ae29520a80055002a6013e9a21924422c6c1b35000df420cca122310d52945a0d0994eaa889a3d268942652d31b94ee9a821a93c39e9c96948e8443a350d1c253c5120369e49c0e8745e4fba69e88a75d24a494854c9f1a113a6a2a094929086a) else (if i < 29 then 0xd1d4534f4d4c4b4a434d44e3a89c9a989492869cd4c4b494fc1a188ca4e5a4a1a52306c623031cc4111636654c2a8206844a62318c95704ab006ba68099a300579c09e1d1a46af1a154d5aca9895444296154103422350d534c86389d18468a95402a61d451504f4c4b4354c054c3a898969492908886a98e8a7a355002a6088445544250894c96451f36751451d1846a99e3a8a0a092988202a62791c154c3a8a69e88955114cab222c6cf4e621a7514d3d312d2925210d3a89e9896929086928b1b13088b1b2552a1244658da194ee4a227211d6a9a0953049f89e1aa40d3f00d35111c8a52c526c15300a9004fc027d344308871b392d4e34a51a188cfeaa else 0xb1b1139c9a949294829c0454c32a2314b10a0854c05327618e827274d3d391149e068623371cf4d434e83111e366a725111d06907333215ce4b4451e8220dacac773a346c4474a119c9d04d51d85a314cec74131294a2068623371de0862329358d20b6228d4128402668227811b3b034311a1595110a0854c01d2989c9a0accec05dcc4111836860a70115310a0854c0531763804422512784444d82eeac021684013e5c21829c0454c32a2314b10a0854c02d2991c09253402bce04f148453729e054e4530e8e232c6cd4e9a726a7a39c9a92888e8f2329111c36041a701a32a6214b0aa0842114d4c660d14466a523d0d08a67a3a11ac9c8d7353125110d4)))
private def t7 (i : Nat) : Nat := if i < 22 then t8 i else t9 i
private def t3 (i : Nat) : Nat := if i < 15 then t4 i else t7 i
private def t12 (i : Nat) : Nat := (if i < 33 then (if i < 31 then 0x9fa613047557006b5800db5900d75604a78252c4f0d5b00b75d00eb5a11c8a5bc52bc15c00a75f00835b010f5700a588645015e10cb92a2e0d620bf5c01135802a78152c3f0a97ee4bb75743a9e1b834815aeca97234895adc68b335a9524d6b34564229e114b0ccbd2a151a88a786659952c4c8e1b44ad5e443b1ab594f0ca585e4960a936442a1b27c8943b4191188a231725e988cc97511151013808a88952c6282213014c798e1d184672751113a8a296948e888dc62356c44e5a22739000d1a46561a08013808a8884c053013812a58a64080d04009c0754c22a2254b18a0884c053258e7a221a492c448458d889d4445441534327821390a820a643108 else (if i < 32 then 0xbfd282916666e6a7600d684095804ab825584f0d5900b70d06ac035581a08238344c5acc6898b3b82b2014e76015800ab8864d015810cb33a2e0d0a2ac0155c0aac2cfe841f86461d9dc68b330dbab01d560e868b3d9d86e1d1666b13257b11e76ad8a049d21836abb0414c2e3a68c94855040823ccd1c7512d193a89e9a8c9d44e4a454547ad8c8c8402a5321822e322a719154b5c44151b822e3a325a3ccc74b47998b8e625254586832291e663e17355a006b0804ac0255c12ac2786ad835641ab00d5611c2a262d6e544c5ad415a00ac8056002ae014f10c9a02b02196a545c184455802ab81558586c200a9e1f854b32a58952bce8f2b56aa2c34451a56 else 0x8f231539a989d04d4c45544a21b24a06a50450832760c854a64b1cd4c4e82622a74131190d398968c8a9891c9574d49153a69c8a83661a1d44f4e46454e2a225e476095604a5025084f0a865b111036ad22206d2a4485921108834a633214c9123150d9910e62a32408c544a5025081276090d048209e491e6622206cf334a9110368532406c6477220d8d02698bc77d50812b201b69401ae76090d048209e1aae0d5800eb56068688e0d1316af1a262d0a0ac80560020d5c043d08430a8e23386d6634495ac4a901b0d0695e5488dab46844b0d0dc954528220819854951a0d21588eec8205e4d0a8c41e0d8d224609a61f2b5d44a474719a18e7a5a52323a4)) else (if i < 35 then (if i < 34 then 0x56c1274279247c588871b5b991d64924be58e8a63aaf2be5a0e5a3a22a239d01a248c5cd57001ad6c12bc095d13c8a3a4d148a5c82b8015d10c8a4a0d7304b715780aba055c02ad87e192f65b0543e5dbd1d26b92a3a4c54a39ade98ccbd7291939e9c9a948e8c868692d036172be570549a98d8e826a322a1a222ccd2c220ceca4445998aac5ce46434a1995966e6a3a257012b6095a04ac8256012ae2783479d8e8f1b5c8d2dc68e499dad489671422406d624480dabe985cafd57001ad5c12b6095a04ac825604f0d5d06ac88e452ee29720ae086110e36b982578ab6055a02ac0155c3f2580443e5bb51e76b53238ad6654b18a57d31796a6432130aa14c else 0x9e1d31cc943b62b2be255e034795888f2b206d8674695b06990cb9358002be1d451504f4c45444349118f94c7a2cec64e8a3222c11a248c642af8751413d1d1911531c746434495989cf44544619a197e2735c0e322a22220cec46ccb99783a89e98948e8c9cc46531b1104b00257c4f248f8b291e66c1325fd3099aaf825844f248f8b452297e0b00057c4328864c33260d32697f4c6e5fba6a4a09e9c8e8c869e83496172e628f9b450c90c15701126363a74d413d29191153095c0646ada78ea2922a1a248c6572e922a74d1d110d58d32edd345416f580ea2827a3a322a1a564b8068e2b1b08901b155c911e665e06cd5c1922567a32408c556ee2a222) else (if i < 36 then 0x6273d39311d1151068bca2510687a3170894334305b6b00894335dc32c4694331d4ba1d4474646459d9b8d44959d063a7514d413d291d190d3a89e8e8c869fd66a1b834a199d066635cb801aebc096213c457c32bc1c74458b4c32411e66157022be195e12ad02a151e46c3a647314e8c47ada5962e9a623a2a7513139a988e8a868d2b31111a5662323f1c74645451186766e3a68e9e8349999b8ea27a522a3215ec08358064657c39298cc751311d153d1d4534e4e927a623a322295783a8a6a49e9c9a988e8a88a98724438d9794b0e07391d44bd483522c62e39e8e9d44f4e4b4746434f43a40cccc8958e0622dec4c39258c12c401aeb802aeae096104b else 0xe5726abad41d6d0eb486e4d1c8eb506e6ac124d69c0049d9c4738d16e0e4df6a4dc019ece219c2e4935b7609ae44b6b0dcd945b022d2116708b28663526b13cd96a6bcd20e6d53248acbcdb99c111a854311a19a324d5db2010ba581a34ac6cd33a488d9a34891888c136405ccf32398cba3190a8643530e832b1d1a562665d313a1ee3a1a1a30cd3cbd74d413a8a6a29c9a989694889692b0560f1d453524a4447a82111676360f068c3b491f3692446ca43a214c3c36172fdd4514746434a480da8888e436171cf4e4c4b45435453112866738e511cee721d8ea2523a322a222cecdc741194c40d6200ae0757c22bc195a0f45998e8f2363d32584458da066)))
private def t13 (i : Nat) : Nat := (if i < 41 then (if i < 39 then (if i < 38 then 0x14dc3f1e92736db9235d6d1677460dc3a20cdb674321b64e88336b9d1066d53a20ccc68b28b39988453c226e199ba74419b2d56e702294734f9d0c903b1d118df4c2e37ba698a050c47cda38ea26273d2d19151d1a868605a1145e0a0d864321d1185c4240ecd551b3705cd53c01adb012d4096513c35b41ad60d6a11c8a6dc527c16d00b5805a802ca014f10c8a02d4219b6c45c1b6456a02b28153c3f0a88336b950c86d52a190d965410ba78364fd309817ab78035b5806db6025b412d2096513c35c002dda803adb81ace0d6511c8a70c537c16f00a77200837000b48059c02ca21914041b7805944337c886d60b2eca219ae0bf7102b48159c0aca1f934 else 0x3810c8a020dac4335cc8c1b4f82fdb4044d3c6e5ce00a701f914939b7dc9baeb706e192036dd1a3a6db68b501a6b8d26a00cf4c10cd91a49adaa34935b2d1651a2738089c0660d068d466658d27c8901b4cb12357951738064679a660ccc131c6988ce574d1d3a6908e9d3504f4b4746516874d211d4105370c85855b9c03a191546a6470937049683240ed3c73d1d190d37ba8a69c9896908e98dce4d48464b74c5b72d211d190d3968e8c86a8265a281e980c903b3305dcc484a2f0b06cd5ac01ad3c036cc412ca093713c35b002dd1803ada81a6e23914d98a6b82d8014eda0106d60165009b88645016e009b8866c965db8165cdc4327c17ed8056502a78) else (if i < 40 then 0x373d30f9ab9825ec036dd812ea097413c35e002dde403addc47229e314e705ec029de8020de002e62186428dbde69eae4f375e43ae81b854219bcc8851b110a36f132146ddf04935bb517408b9866311ed6eb9cc110a86ce922406dcf4c467b888d7c606d7c3a29a8c9cd4c435378751191ade116d0ca78111af82270d3259c6445159a9cf4d455ba448ad9a9d44c454435a39beb2b5f0e72322ad95a44ac65af2782a406c45aa54799888e2b111c562a246c4488d86844111af82a0d29996ccdbbc3af873919154cb8c8aa34c902b38af27f54c006b4f00db6500d74613c35ac02ddb803ada8354ce01a7023914d78a4c82d6014ede0106d8021e9819567001 else 0x745393519190c8ec2e19229d4514e4646429d9b8ea2826a629d8452036a235d83ae611751446a328c44a64b0a9033513a09a988e623274d41311d19110ec68e769922f6a22230ec64273730f488d8a8886c664ea208f9b491f168a45017610c7a112236ed1a0d298dce774d3d73ba68c8a9d4535251504f4544434348918c8c832b1f08901b156ae600d6ec097504ba09e491f168a4539c17700b9886452506ef82768ae61f8342a41cdd6e42a45edd234e7a6333ac42e840a92233938a88b57604bc806dba0a212e62786bc005bbb8075ba88e453c629da0bc8053bc0041bb086111236f39a78b93bdd770dc2a406dde341a768d3ac6926b74b32a26e61a8e6)) else (if i < 43 then (if i < 42 then 0x9a29150106000304218f49a8391088cd01a005306859382c10a919b809517a074c6e82ba6a49e9cbf5d2504f45444347a3b179147cda08b41c1a382be89a2d5308945b1d7dba8a6a09e9c6455abe8035be024bc4f248f8b45229f60be886452506fb827cbf1e85431197c694c5e7cc5e0a901b112d28862a2a408c6c74d41392d211d0d282cbc2d20362e2feafa00d702098004bf825f812f8278343ad9d268a453ec18200bf805f402f8218343adc1488383818b00057f02be87e3d23370122146c345e7fcfc2488c3245edfb24515bec88643516df34c667fba6a28e8ca483463989864743a130cbccc9493789d10666a350f84cef62738f0b9eae8a726a32 else 0x3289d9681a40cccc8404d19820d4a61b01aefc28903b4f1d24d4c4b47434e9a423a2266082129842e7a5a423a1a89f88032206c4c261c130c01aefc098504c209e1943cea1acc101a0d42c88c33849d2990d0b3614030227e1445e39896a984c2026084f0a86234585ba6a2968e321a8a1d02ef02218cd0916043a8a6a09e8e8cc1e7e0442a398cbd05a60d1e663a1a288c7602e7a62327513d2d151d21a062737e105891811223632320cac7c177a446c54348118d82fa85826004f0d81068508e4540e282e0c00042c430c853b808d207617bdb8a82a0ad305599fb3f8721150d1246364cac284160e881b1d103632206c643253099ac00260c1302279144c) else (if i < 44 then 0x441a3a8c2c1865f0110a361a53218422db840ea25a3a1a322ec32ac88e334d4fa1d448474340db82049709e02de040b0a11820cbf81a45ecba44a6370c8e834d3a8a6a09e908e8c86a02e5c1b9347514d4139351d191532fe298b7343a32fe08851b3d298cca1445a1d4474e62423a1a1a3cec34460832fe298dc815aa875135312d211d3a89a96908e9884c06dc1026184f0888c1065fc0d088f1b86d30b9344608531d34350231b1168623c6c4c5b1a3e8c99b0d13360bbc302243058508c1065fc110a3622146d823410bb0046411246a6473e5c743612e9a6a623a3221739313a8a68c9d34b454647e83ba888a6834053c181a19298dc74d351d19110ad6 else 0xa8fc923371d728dd1829945860bc382235078223690347198fa32f4cfdc1c3810bb38368b8d24664238cc5d1532889d0c86421d0e85c2689d315a62f4651a6c25d44745ab7b13d82d5c205e3918762a6a16adfc151676368493193ebe1d3524448442448c6c3e839926765a1e6c743a1b1a8c49ec2f0e86431d1066624d6d66f1a04c4240cc5c1e86b10e86ca25a3ccd44447d1988741e4740c68f2b19030a117f144625330e388bf8751454139110d5328944061422fe28834a63727c14480da8a883476030a117f06472530986be006143b04117f034851968f33470a82176108c1a448d4c968285dc400b06197c0ea27a6a625a3a1aa61d0c46a232490d45)))
private def t11 (i : Nat) : Nat := if i < 37 then t12 i else t13 i
private def t15 (i : Nat) : Nat := (if i < 48 then (if i < 46 then 0xd822640c8343235ed4c8e1cb98908e5cd47464ea24a3a321a86d8e04a350d0c6d751450d4640c8d1b4b0e88330d3a098908e8c86a3206460da38cae321a6597d99073125194bdd401d10666e328a5d140a5d200a5d240a5d1c0a5d100a5d0c0a5cd8530cb58a04c80263413122786c7805bc7036341b12239151f8a8a8320014f1e018d00c500624430e883390cd47dca3aec687624370e88338da124671542190e8833310c89d13a6170e7590006b8e04c78263013122786c8805bc68362c1b140d8911c8a91c548419100a79000c60062c0314018910c8a031221a46441c1c7458e02c5816283f28d01378b01378a11d211a15ce36ec6876303b161d890dc9 else (if i < 47 then 0x3156320f488d8a8886c87823e6c344c9a291405100286013610c3a19ec44a0da2608f41a43951b698dadc8fc47c3074d190d38c8a8888911b191508663e517d6c190a763214ec6428d88851b1508660cbc302a41ccb654a633197543006b4400db3213c351c02dd1403acd8353cb41a5a239148f8a438290014e8e010686194e5a012d10c3a346c62348b117068905fa207e110b368f1a15cd16ea28d6996874b437269346e45910a36891a188d0e7480d8c466d3a146ccba1f2d089686653ccb41924465ba6272dcd1c009b074c81d1066a2a63a8a086851c0ea2827a726a624a423a32a61d08664274d413925211d191d10666e46c1f4e5a26941b19183614 else 0x46c544436411f362a264d148a031c018d10c423d1ea3e451d228dd31ba362237a0e7a723226341314278e480d86a363515595bd0a25c50728a888de8530ac54a9023899b098e04c686a13122786c7005bc508e190a371d22146e3714728ab729cf121c8f6b89d3119ac50035c882638131a2786c8005bc7836244722a4315150648029e400314018910c1a188e4b05237e45485ca3eec687628371c9246e8e9508671b32488e2a4513a62749432f0c31270c1cf4d4745434648e110a36a29243a8e1d451504f4e4d4c45444354c35243a8e1132019786034a650cb23dd4464e823291719114902886c74d39489923926648bda8a2c88c3b194489ccc84ceca83)) else (if i < 50 then (if i < 49 then 0x21aa63906d69aa5039c98909ce485441b58d87453998ca6683630dad1d29364c39e98908e86a98ea282751413d3125211d191511531d04f4c484e7a6232146cf534a3da6834625323a4f4987a446c54348118d84488d8c8c90230cac7c731151518462a308c54611908f41a7c387a0d2986d27d65413262786cb036501b26239152d8a95832c019500ca0860d0cf63a0e6e5af49295951237297a1519a4f4c6e93b8a8886c85c8f6b8e9f1d352484743474a499a83c2e8dc90e568919a88449d9084c1e1b48dd1504e4d4238a615187632a251c0e8833111b1c1d8d04428da8844a64b0c8f2b51351ce4d474ea29a7a6a423a226a47474c917b51111876327a4 else 0x620430c892b99991257112a191185e69f1714c2617eb3e00d73a099e04ce026684f0da006c5836201b3223915418a9f833e018b00c40864525073f829d8b3a059c0fc9a9e910a373ba6c5308851b1d11a6e341a3f032f18028e9615a72547a5360782238b055373e8b9d0c82138805d112a11ae6b35332a191256a65317a8ae423a322222205d7c2112763a1b1a84c1e4b4b6930e726a3284b6fe10205d7c6b2c381302098107ca49a5b074463509a563c9e97ba29c9a8c8a8688114d0373d311d398868688a360c7228f6b515281d930ea28a827a726a62221a171d4514f4e4d54c36503b261287a3110a36111b004e392036a64b49dd4504ea2726a624a3a3) else (if i < 51 then 0x7e454edca737ab170ecd06e285e681d1a4735a62b4edd24f4e4646422250b83d1174d4939191539c928694233d39e9c888d4b431d4504f49454348918aa580e4a322a22446c8333720911b1558ba6a4a09e8a9ac8911b15131000d66a1646b0278348118692238891208d6b1f350fc221c6ce4077b10a627359f006b9e0b235804cd026204f0da006ce836701b320d8811c8aa0c54fc19f00ce8066443088c539fc14f563e6a1f834629ceca94539c83bd880d2257355299a9446988d33c5f8a074d4119153a6908ca170548e191256927513d1539a909cd45484495a185ee423a4a170c913b156b340999048b8b098389e1b380d88068b88e454e62a6a0cc80 else 0x92afc509a50724ad31385488d889e911b21134209a013c36841b3e0d4a06cf08e15104658dd0ca8b1ba08d4fca8b4b4a851d281110a7b4c3e6b4400d73e09a013c368c1b420d9e11c8aa3c55141a210c8a4a0e8b053f167c3f2692476a1910a373f1a3d1da82347998a92339ed315a7e16f9718fb9606cd0742c05be5c3a4a29e9a8a86ce69a6b347451d9aba6a28e888a90c74d453d3935211d1511530c851b5138e86a6961608911b1538c8a868e8643490a3622146cf47a11298dc1774d210d265622266813322784470d888e1b9a911c37331a392988444a218fa67ace8035cf09e1b3e016f382f5f320d9a11c8a9fc54ec19f00a79d10c8a4a0e7f053d)))
private def t16 (i : Nat) : Nat := (if i < 56 then (if i < 54 then (if i < 53 then 0x5a2edbb870d3b640b63410b0f660442e4181ce88013e60531985ee92722d34f8b072408c3c9ea0ba29e9a92908e8c889a8441e4f2fc3672e1d34f4d4946444dc35f0747b5a0664a739252520762625088944a1b0f83c2522446c54e9a927a424a4dec7c2a25cce4720d18469e2b50ca944344d19d8ea27a6a1a188cd40890a2214c443bd8694c96250ca6727514d3a8a6a49e948e8ca98e72524a32751493d350d45cc4835146626351886329a184a7428da68e851b4d1110e6a444f1fa46ea27a751413d393a09c908e8c8a868a88734b48c32f220a911b3d38c8a8888911b191522362198fa7af488d8ea5759e006b4a13c923e2d148a9e833c21834311cf6 else 0xb043b7e140c74013e10530b85031d0e42322a7211d2f0bca88532d39e969d04f4b474654c72d19153968e8aa171a9d0262c041e604f248f8b45228ea0c5804e8430e86538b991d409f302988c72d2519151914563e17ba6928e9c94853b33a05cd66c01ac5c2a1c6013162786d18a24722a8f1537068c0336018b10c8a4a0e8f042f166c3f32562e0a063a10a6e84695c5e984c1fd69401ae901346099b04a08083cc09e1b4c0d8b06a081e9d108e4d0d174d9a1a2e960d28066c028221934345814110d4b1a188c683a48b46059b02c581504058c703f2200443a5a4837b110a3672595a8f0442271042df3601ded20d3e4017a6f04cd1a4cad14a41832f161) else (if i < 55 then 0x353c1295626a4053a01631c0fc071ae01a0d1d409f302989c01d61001ace812a6091d01079813c362c0f4e884722a2f1509061002a6011d10c8a4a0e130475589a9014e80a3a02c6381f80e35c04498da9e68a833a8d1a463b039d10027cc0a6231d5c94745eea282725a4a3a7413d39252139e9c9694928e8c8f4b470c8b4e82523a327291d291e66523ccca47998c875b0d1e663a01ce88013e6053119a9d024741230020f302786a98345c472294f14750474430c8c1b392c76c3f1410b81e17d98d4c21207631027cc0a6170c725e1e1d3504a4ea29a72721e0d1c74d41396908c8e8833271c8465a9d00358e85438c09e491f168a451d413a10c8a4a0ce else 0x29df83406fbe022146d4b4c565ceb0800d6b80aaeaa091004a90083cc09e1b100d5306a901e9d108e1d0d17113a1a2e120c20864d250709825c8a20055201631c0fc1a48ed4e0df7c00df10036f930bc212230ed4a073a2004f9814c4e8491068348e413a8a6a4a2a08c8a88869c543444515868a8e232c6c9c74d413d19150d516c197880348918a9ac88f1b2d39688888f1b2d3968681c6b81c8e5a2a221aa606ce9c1827088c1b156a7400d66a090005478da786a902a3c6d1c74d4552951e368a7504e80d21854691869d5d0434d628000b18e02a506cfca319a872359500409f3029816f3513af000acd54c01ad48127427854691a2914a7054c43068d2)) else (if i < 58 then (if i < 57 then 0x4704428da988c0d3400013e605337c88f1b2500d38c00111e3642ddd5b801ac704f108d2345229ba0b7086111836dd821cdcadb8058c703f0a46de009f30298727cd62c01ae2012662786c9834cc4726868b93910a36345c5c18b00998864d0d1604cc4345c8851b1a0e237a31c029980b18e07e5e9e60212eb6660e8d231719c09f30298bc8f74945413d2d1511150ef61e55ba6a2a09e81bef806853b0d0c4622146c4428d8694c5e3968e898804c202abaa89e491ab61a14ecd5b88ad424680df7c034a62b1d3504f46454354e0df7c0342198686230d0c4622146c34a652af355c006b5305575504a909e0d20563118a86234d0d16b90570430a86235cc1 else 0xf8b45229da0bb086452506ed8258bf298ac7a03bdd8110a3656110a364e4e5d603d224628d92b58804c209e491f168a4544418410c22146e120ef76034027c90a6231d35049434a49704d7c64230ce840e4a1a22306c8cf92a208cc1b15104660d8a8823306c341a013e48530f9ac58035be026204f248f8b4522a2e0c588645250717827c8b10057c0fc3a45ee2274f9027c90a62f49c3674033262c036740298644a203a38719110d1310097c048309e0d0c461a188e2234311be4684428d836989c263830d62c01ae2012f82785478d8c462a188d34345c5c18b10c1a188e2f05117e0d08851b7cd312888f1b152c94311888f1b152c342a58680ef7c0407) else (if i < 59 then 0x2669a0e76d030c6ce0a86c31545c01ce60013e1c531b82ae82523a194d4c027cc061f8a0220f298849a3b0a16342180341a17099441ad868544e142c6842e0993c7e14ea18093d13c9a1a2c3209e83a0d2390c14301118a68274529254741d3514a4848422470f8f6073a214c1974d251d39288fc563a894908a86932b29190aa67e24ce0039c908c9ce4b475248cd938642a9a89d44b49474450608cb9e8751392d212d20a62e01ce88464c3039e9286897b49149245253098324d18266c4f108c3ba3950ca652154dc0e744009f302990c198225ed462e16f910e827a8e83d224628d90c450851b849f289f350f7c0e3a1aed3a306d626cd5d801ad604f248 else 0x8027c38a61733ce1c0d362a0c932b2d396928c8a8c8b2b2314932b212116963e331cc4b4e623a322a2a196c850502a196c5432d8c853b190a7634d8a832013e1c53138e9a82625a523a322a828190e568e398948c8a85548b2b1d411f16923e2d148a021e010a01a73710c3214ec3e5415027c38a62305508c3b454a0c2817351f006b0f00af1713c34801923914418a1f823e10864864525063f820fbf0d362a316e1e2ee67a151714c266a40091f048c00578b8083c389e1a9a0d1800d31711c3460034c184726d026300666b82388208f804f40230013e74034e6e219043d1868f3b06cc80037e30140c7c330fc8933305bd982f1edbd73010a70e1a86c83)))
private def t14 (i : Nat) : Nat := if i < 52 then t15 i else t16 i
private def t10 (i : Nat) : Nat := if i < 45 then t11 i else t14 i
private def t2 (i : Nat) : Nat := if i < 30 then t3 i else t10 i
private def t20 (i : Nat) : Nat := (if i < 63 then (if i < 61 then 0x622a93b9f84e6a1c00d614015e2e020f0e27868780698b88e4507e283a08780438027ce8069cdc43229283306c3f0460d85450a0aa3980fc622e0c3b1415545c01ce60013e1c531180850285a88a63a89e869cf4348448d8c864545c01ce60013e1c532182ae623a828251876419959a870035850083c3885441e009f0e2993c34444d28f6749a38e9a8a2374d450e821c034e6e288e934e2d0c2b74d45492183b2474da08542c70e1f83eb6331007398004f8714c1573d312919310e8b33231d44c4a49484e521a52310c9527b1106cd43c01ac381214015e2e020f0e279247c5a29141f043c069cdc432292830fc107450a0163870fc285a884a2d0d82aa8b else (if i < 62 then 0x1a7370c44ada18e9a8a22146d0c2b22146d0446163870fc9a98887a11b989680d517004f8714c0d9a989398085e3988ab51f048a8244402bc5c4f248f8b452287e08a80444069cdc430a881b188c560e78503422146c46a8b8027c38a62b00dd04b4a474a43a1f7291d2920363a1a4cec6cd44401ac3c1220090e00af1701078713c34541a1c239142b8a118222010e009f3a01a73710c22146c46b43c187c510028781438058e1c3f01cf0a082f28036620198425491187c8851b110a3619d9d0660eaa2e00e730009f0e2989c2304383a08c80e730298e624a322a1a2cad433430746945b25298cc45a72d19113968c9cb4644434f4322a2e009f0e2982ae else 0x5413d1d190d6a3e0915048780578b89e1a4001a62e23874345904e868b1f822a218343118ac1ff2808851b0faa2e298bc1f545c39e968e94161e168a431d1d1eb63a348c34521888442201ce60013e1c530d9a988035900247c122a015e2e020f0e27869e80698b88e210d167b421a2cc609880454069cdc4306862331c110451f028a8551cc00b1c387e03fe503d1cc63f62350c56a8b8039cc0027c38a62b1486631d3a8a6a09e96948e8c8a86a8c60b7aa824541222090700af1713c622a188cc44428d988ac8851b3111839e143108851b3107aa2e2981f26f070acd45401ac441202015e2e0a901b188d3c347c0d0c468e3a6a28fc8851b4515822a0101)) else (if i < 65 then (if i < 64 then 0x8b88e4d0d161f9a1a2c2a082886110a360b22146c0aa8b8a6291d14a0110088044f18763298a8623194d008804402218c3b194c4428d81bf2806df3808851b2a2e2989c052a10cd44e5232325850a378081d78101d79601d79581d794859d8b81d7940a6253a894928c9ca46494321a4ccc5cd43c120a015e2e279247c5a29141f04145e0d20069cdc43068623058ffd242a2e009f0e2988c03d43c01ac145aac5c02bc5c4f0d1116af1700d31711c9a034c184708c5661e0666b82383e08a8bcd9b806388804f9d00d39b886158acc3c0ccd7047018e22013e74218568428fa38864a8c17797050163870fcbcfc38b538b8545c013e1c5319816e825a7514d4 else 0x72d291504cc1402bccc4f05111082854cc53219088520d8d34a8b81a3d0a86c5a72d251141acf839e969cb444487024284f01a62e0683a288819bc384a45ec2a0739814c2e1214015e2e278e821a1574d412d29192a2e00e7302990501a0d1f84428d8d36150bb85006387004f8e8860a220e8943cd951700739814c8e07b968c8a8683dd34b4a464541331800af4113c84602a82298fc1f4a1be87512d21193a89e9886a6834920d2989c545c39e96948a869686c7512d29468cd03a89e969490869685c2444121e090700af1713c22390c466451185468fc1f7a491481ea8b8039cc0027c38a64308c4e6280e8a533f071a85024141204015e2e2786878069) else (if i < 66 then 0x90700d70501574702bf9d01335b00af720642ad968f46e322a215b0ab90a60d22462b9a5470647a191398ce84a28ccf42a21cce44651188aa343278e6a5a524a3a1a1a408d2c751491d2126a6362b0e1d2484d45398d8a4723c6cdc2e40e1cd4b4746444b47159383ee6252561c351cd4b4a47434a298d810b7e00c75710c521122864a111636424b1d8627ef07128b872d19398948e9685478da490c4e0e991c5652561c398948e9486c3a2ccca464627251d19290b884229817e14031f0e02cec81b96a81f8dc0f64284a2e31a210cc0561c5302cd070088881411178e625a545c53013e6a0686a343050f0283822146d4c545c531d4534b47464e5a322a else 0x827a722a72270449080157a213c08bad0222c6c22283844284b441564004f4014c465107469a4230ed34e9a826274d413129191918a64e3a08c9d3504b494646462991904006d850083a009e0f4cc022141564004f4014c6e1d148cc4a1132506cc4e6a42735313928ea0813441995934a0d9a9c8475047a18d8463a69a908e8c8c839b0a0e31980ab20027a00a627045d34d4b494e9a5a7a386036036c28041d004f07a660050708850c6602ac8009e802985c06d85006b8b89e6bac202214191710c38027a00a61518a65b5978c4b453068d2b4f16d65e2efeb227817707010b8c00c769009f4b10c141c2214191712d10c660430e1564004f4014c8e04923)))
private def t21 (i : Nat) : Nat := (if i < 71 then (if i < 69 then (if i < 68 then 0x9a7a5a3a2274d413d1d1106d6363926f6564b4402af440236fe259d10c105588530236fe1cf4c4a50c1a50cd050e8320e6d0c385590013d00531d834a19a09d34641338701074013c645c633021870ab20027a00a6370edd4504f4d4e62322a3779dae856055e8804ce1c4f0236fe25a218cc0861c013d005308491000d71701338701074013c08dbf832191d842c8b8861c2ac8009e802989cc660191a462a3248ac4454691949cf4e42bf9801175a04444402ac62989c08bad04a28acd4648918a9564004f4014c86398968ad2922b3d42a2681175a10c385590013d00531b8e9a2a2a4d4d24566615b9e9c9888a6832f3f2e09c73931114d1ce4b4a454e9a else 0xa74d41291d3a08e8c8a9e56121d8e9a7a5274d413d29191d10662e3a69681b614020e80278287044282ac8009e802989c74d413d2519512686895b02dc4422141917004f4014c462118764a06d85006b8b8099c38083a009e02dc440a0e110a0c8b8c660430e1564004f4014c6e3a8a69e94928e8c888447e370a862339431cf4a494746534a0d9e9e669c1b8ea27a6a4a32222a10cd0c8018a87413d2515394929e8e83231d3504e4a45444e9a4a2a6e39e9c8a82af44020e8027894645c4b44009e802987c06b8b80abd10083a009e1d191712d10861c2ac8009e80298cc645c31068bc7a741312d19310ab676511d34f4c464e827a723a7413d39113d178e) else (if i < 70 then 0x4468209660630e298948158d04008c066884b3000e6802988c04603a14111710b200278f0a61a0801180e850445c3344259818c38859001cd00013c78532585617707034511989cb4a44544664c4b3e319210bd85558531f834a199ea88542399af65e4b3e168f0f051444e39031dd40a0e319210bd8555853013e76050710bd8555853050718c7885d02a082982838664c4b3e319210bd85558532182db180ea272523a322a8178d874d3529153a698968c8a9c8329c735193ffc3046ec403948a889d34c45493591822e726a52228db84072d29213506b6133e035c5c055e880afe6004ce1c4f050708850645c4b44319810c385590013d0053218e9a82522 else 0x10b20039a000278f0a6371a5ebe1d0a0f4664139c988c84633a14259818c38859001cd00013c7853178cd10741312d111e2cc423996a88641d19ab67e222e1d1504d43ae2b390bc445c3a09a8a8e63513988c8e883311110f46c61c42c8009e3c298bc462c4117868207428222e318710b20039a000278f0a62b25980cd103a10ccac2a10cca4e725a528e0d08a66a341042c8009e3c298ec6688510746717b085633442883a3151ab6a2822d151836a2a21a082164004f1e14c563322288ac3410023011170cd108590013c78531398c381a40cc54ea2322a8e02301ce4a4e726a625a524a2a221a2a3f010f00734014c0f9660511cf4b454e336009c1a40ac)) else (if i < 73 then (if i < 72 then 0x963623420c878b960dc5bd8a05e4b0c0e8441b996d64e369c6810be7c0f068f2b2d0d842fa10cc37560eba8a29a908e88869d45147464346423d8b87371407ab83078f950a770e03c5e036e801cdc501eae0c1e3e5429dc380f08d78ea2825a5242494c6cc93d081a1a2c7428da091c321cdc502f0f57060f1f2e0784c1d660eb3441d761c1d44f4e544221decac73d35291915150a84c760230259818c388590013c785308717a18bd026228c08c0c61c42c8009e3c2983e5458d88811810b20a607823011170cd109660630e2164004f1e14c8e3a896949086862351511c46781d847707034a2d9291170cd10039a000278f0a623068b408c0445c33442598 else 0x6a19e76353a16a10a5e89425a60d192636262b0d40be3c038f2ccb824383a2829834235988684632f1d140e8a6a07b8e81a37198e726a5a2a1a73121311ab670d909cc484c46ad9c365a230b84443181ee2c0a8f6b2f0d80731a0343a1b2991432332280f7160346c59789c457c3a8a2a0988e8c8a868e8842e3b1c94634139e9c9a909e924b171a8548b5b5c6bc1f8bc217d082a3c6cf6b3316f62801ee240f172e1b8bc07b8889a2d152687c3616e51e0403dc6c3711120e8a6a1a11accc745010bc58619c443308dd140544518c87678b970dc217d08662f095d04f4e4842418f8e824a9618211387c7251d1d24e65e03dc6c371d140d41cd9a914b188d28) else (if i < 74 then 0x1590d032506c95147cda2914860a3a1d453504f4d48474354c3a4ccc3476ea2928a827a4a3a324298ddd0494e4a32d478123a091b13c923e2d148a1e823a218744198ece88331b992983cd47801ac741236279247c5a29143d04784310893b1ec10ec51d0fc421da90e9637a60d1240091f048f02474123627894821806638d90871b20a10e363f1a1d10663d3a20cd41b1d990e36377253098bc414a40ec84345ae827a6a624a423a327454125211d4241c8944c1aa23928e9cc49484946e0d3a6a29a9d251504f4e47452846a4240ec9c260d1d1e6642721191d1e66423a3ccc9c1a254a351cc61a623ccc34943240ec3c2468122c091213c34681a28238c4 else 0x2933323092b0494824a04f0e88331d1066573a20cca6644224eca2f43253078641a7ad969a95803594824a04f0d2c069408e390d16599a1a2cae0958861d0c864ad95e08a629487e3d14d0893b28b91294c1e125a092c0495824a41250279247c5806638da291404b043006638d96d08e53256c0331c6cb2344224ed41b2ba11276533a20cd41b28b90c871b53098cc0d73d392921251066a26a3a6a49e9c9d3524f4e4a494944a3f1187e4c1e51288e726a4a260d3a690869ca48434e9a827a423a3d823e2d247c5a29140478432292831ec11f94c3a509a504e123e091e13c923e2c8449d8fd0893b1eb91094c560d394908e362605bc683908e868ed42f32)))
private def t19 (i : Nat) : Nat := if i < 67 then t20 i else t21 i
private def t23 (i : Nat) : Nat := (if i < 78 then (if i < 76 then 0x2bc184f0d2c068c88e4d0f1659a22bc312894522511866a8303a530784958246402bc181d278843a594c60198e364a290cf5b298c0331c6cae344a290c0331c6c66a8303579001a190e36a6131b80ae43c19e9d3504f48474353831903b38803b38404c5272925213a6a08694934941a48f8b452290ca60f1c7435a95824184f248f8b45228ae0830861d1c96429835294c1a24ac120c2780331c6c94521806638d928a4300cc71b2ba514860198e360d320d0694c262f0366400683b7060bc72d29211d193a09c928e94dd351504f4a48474646481d978a23c880192836529a256cea29a8a82523a1a4ad85280e827a524a1aa619069eb6517514d49413d2d1 else (if i < 77 then 0x888e1b45213240229447413d2b1d1504f4a4846434ba3513a0411060c90094683a09e9c9694908e8c95d483c7413d2d29211d0d28a64e53258b3447a1a13983032411f16923e2d148a02042191494181608fc8245eca830a61d2c4c521a1a3949290934604199047c5a48f8b45290691d8e8b3b060a830a6398c6232d2d1cc6560d3a8a6a4a2a09e9694928e9d4535251504f4b4a4851583e1b1d04f4b4a4846484999989295dd45251504948474e5a3a72d251d14664ad4ac01ac6402bc184f248f8b45228ae095886452506578219bf1506094a6330cc79030751410d190694c675149453d251d190d518c74999869d4535251504f4b4a4948475a95824640 else 0x3c00a0086489117068f15000a7e053e0fc22419120488fe4480d9f46874263dd31185c7d02fa000e219d1846a2827524b03a4a09e969492908e9c8474453ca639ba8a6a09e9694908c8ea29a827a5a527514d4945413d312d25290c84361f1bdd453504f4b47444ea29a827a5a422249d8d8d6e9a927a625242677514d493d2d293a6a49e969492a088c2634ba4a29c9a94929d2514e4d4a494848433d8f8d47453d1d32340e8ac5f66309258191a08442290f8b74c5d74d492d2925191926963e1fb919469ad9f8f8735253a4a29c9a988b4563f128163391f87c26318f1ddd44e4a49434ea26a421a7413d392d293a89e9c9a9492869187ca2110e8e433706)) else (if i < 80 then (if i < 79 then 0x88c71b17158ea27a6a5242221a74d352925488c5c52511c9ea642392c6230d093c90093c8c093c88093c846a9c4c5308a3c049f825004f1290431c6c22345293c00a0004fc431fd0902447f4a0d2846a6171784ee82523a221a7512d110d035cf8064c444f193e14c460d068c41a3711844faea2827a625a5238d888e8e5a2219d8e8f6347919988c73d351139c86888e1b430e8837888694901b1d11231d45351504e4d4c4a47434e6a625a523a263a8a6a49e9a9896948e869c4673d353d1e8cc7a3d179347ad993e129e8a2112990c223e911edce47434f23129000d68e0940049f89e1a7c0d4106a0034f447228fb49e0052002820140009f804f8432469 else 0x2e29093c98093c0c1f0a3622248c123803262227869109a3e8d1c74d4522d278011c0342a590a68623d2782490c1a152d04fc4298e698bc1dbb781db8001dbb708f00edc701716806756781c4434e5a221a4a0d26a6225a488c5c4621c260d220090875149413d39291d110d2d299147cd9c9148a29080bb9087514d45411145293c10c760a422984491d8690d68e3a1a221d0d0c4646084cf0093c941323c04908248c1244279247c58e36111a2949e0048c0242218868472992b638d84464722450c344224ec223229d10c69423530b8cc0706f9f074d45413d1511290883c7623288ea29a92827a6a524a423aa118b8e4a423a224a39c90869c84451e0420) else (if i < 81 then 0x96889d44f4b474ea25a4a3bda18a4bca4949a3010cc0373d29153112888689480d889494230d12440921048e00c98889e388869292230d22b888690d5030947a2d2c7234a6251492231114922311148adb03044a617119018347051298ea282540c53188e9a3a22146c7444d868a8183a532387248e00c98889e3a6a4888cc674d455278013e4208851b256d0c395a2a0629849100c98889e1a38088c1b471d35147349e004701118368622ba696908e88868e6982133c024f2704c8f0123809220949e491f168a52780123074911811c10c395a23a514861118e3645522b6c0c1d0e6985c6e1cba08a889e83402d918ec1a0d0b8443b37c03b37611e01d9ac0 else 0x323c8c7434ea28a726a622a1a735190d112636563cec8c4702f9f002fb200e4bba8a6a09e9694928e88868e8343bd9988c51f9e022311183c51f9e08f0111886927514d49453d2d2925211d1adcf0131d3514b474e9a928a7a62524a4235b9e026291084c22352c446218894431f0785c0373d350d39c988e8886a692a3511143128863511c6c447498d98889d44f4e4d494844434ea2221a7514d3238311314c863a89a948e88869d04a47444340d70101931113c647053118ea29a92521a74d49393529211d131d44f47434a2339c8e869a467393121111336940c0d298bc7514d113113034225301ae0202ae00278c8e0940c622606844539a990c2e00ba8)))
private def t24 (i : Nat) : Nat := (if i < 86 then (if i < 84 then (if i < 83 then 0x211d15350e36626231188e7a2a1a1a6c342a15244609f908a623178ea27a4273d31213a8968e8696901b51351185c73d352d3a8a69d34f4e4d4c4b454e927a726a2a22a6231cc4a434495969d34543467b3d0e9253171cc4a4740299349849f0249c124c0fc6420fc678278347d1a278d1489a13f210440c5908a6232189ea63210ea2827a523a3222751291d1529148a42a348c33b43178442250ecf02f0e86924a871b11351a8bc741352d2919191cd4a47434a479d9785c72919110ced4491d9cd444a46918aa23049f824f8124e09260492824904f0d3f069288e151a467f2a348cfa444f1a268d20464b3224d31788c4b5319d07351d0d111a8ac3a1a45 else 0x8a8b1b19113a88e889d4464544434ea2726a5a221a7998f8ea2726a5a221a79d8d41009386494511e76a62323dd451504e4d4a4645445447312d290d19148d23470f90244a198e869d34e4d4b4a474544434ea2725a522a7d74d39312919154181683c863f911036528f81110366e15396869d34e4a4e9a821a22206ccc2a7d7392d150d3a6a09c96868445a2d1691c6a3e3a6a29a98968e8c9d3504c474e5a5289c151e768e13064e911b11151636221a111636860b6c9c11fc30432687409f9e0a62d18a6a289c1116362a2c6c29382a04fcf0062cf0532388c837493d291915111d078d4e625a52321a751312d153a8988e88a93c0e2a1a1a0d1f88c75131) else (if i < 85 then 0x3c00aa00544432a62928354814c84150c467e55b90883ca75ad90822146c445e518d0c462a188d3f4c66272ad4be721ce47434e9a928a827a725a3a322a221a2a408c7434e32221a29d9d04e44428d88851b110a3622146c3422531788c8d7211d113908e8c461e067d3c067d30067d18067ce02f109c64b0e3a221a71d112327432696288e8a826a7205ad2c422126e4d14774b084311878849b1a190c4428d88851b110a361a2d6cf0110c861c79e0220f068623531789c9902fc380e4dc901d4534d484ea29a92822a260f1d453514d4c4b4a484ea29a927a72625a52422a151186c26488e3cf0191e462a421518869244ac4c1e1f255c744434647118e86 else 0x1233f108842a488ccc7513d3a89e8c98886b17108ea29a623a2a33d8a867b130a92234313962a5f210e7a421b1968a91231d0d3a8a6a4a09ea6467808851b110a3622146c4428d88851b111694c66232a5d3514f4b48474645444352733a6a0968c889d453434e4155053238e5a3a3240d88aa59819f6d019f6c019f6b019f6a11c00cfb2866215399bcf03a6a2a09c968e8690662e191636422a5a19bcf0478068f3b190c5c6651a10892731f228f9b451c855114c2a1d068672392184546e5a2a321a76e96095304a880c9a58253c2edd2c4f0a8643151066a72a20cd46e4b079e0321cad3ee4c91a60a61324c04aa0255412a60884a88253c4f228e934529)) else (if i < 88 then (if i < 87 then 0x74d3d392d2115078455b2a7d2a3513a8908c88915b3521511d3504d4b4ea29a8272625a2a6a18a8c333a0c4c4e4b01cf4d4c4b444e7a6a625a3a322228d888d5b2308881b313a8a69896908c8a8886a550b45319b8341a0d11844440b5908cde782082ab065442b8d2c050c8404fcf0530b8e9a6a5a3a2a3219456421a86431324b03431183363d99e02202b02782ac0220e6cae34b014321013f3c018b3c14c4e47045d3504f4e4d4c4b4644434e726a5a3a321a1d1cf4d4c44434b473d35312d190d112188caf71d19206c452603244ac3405b331d4504f4c4b474643434721a89cf4c484841ada185cad6a016cc5258222c6c5549e02a2c6c4434891a6869 else 0x812883349388f0e8743a170788596f4b038f3c0ea29a92825a4a423a721194780b854cb9a101e13214e8748158788598f4b19874d064395a88a8d47c5908784ca211cc404711550ea282725e3a09a8e8c88a886840455432982991c3d321cac34ba3514101c74445421991868406530512986840454c3270033ee0033ee229884a2b21074321899258342002b0115501433c084311a989c9610ad0ed6622a188d4485447513d2313813f3c018b3c14c7513d352d60dc784100c84428d908341119d94c156039a988a8684427e780316782990c16dac022206c947447f0810c79b9081a28ad3444ea282724232221a7b5a68e7a42321cad41b4d4d138cc0a1908) else (if i < 89 then 0xf1958943a684a20cc4c8c812a40ae69a2785431183268a527801520a835110ca51a11ec34a11a94a8c1b050d3404fd2c062d2c531b8ac3552d9b873d210d3a6a4a2a09e988e8a88869d4535251504f534f520cc427514d4945413d1d110a3679d9986432711dd35251504f4e494846454453a34b09eb8a09eb8909c22721151d02564e188c3c0cba6802fa581259904e1ac9a1d3504f474449bd919147cda1a114760a461d453504f4e484746444354c32410c448e948684d8d341d02563118786a944a3908a8e9635248c12340a8bb74d189f4d13c22146c4428d91c8851b1a8d0e98bb3c013f4d03493983169a298cc5632817c8c017c68017e600722471e7 else 0x23350d36ba8a09e9a8c8680be780c8c1b253a89e9c9a92908e86806632306c8474435a185c559343908aa93c0e9a2274d150d22467e25128549119b8e6a62324a110066463a89ea6901b17108c4d4b312446862b21d4b64206806349428d17b51392908e8c8a88869d351544863328f673125211915110d3704968a04968804965404968621a024b360dc4a73d35311d199c841aa2012b14c7251d20cd46340a59095c951049582b9a689e491f168a5278012b0a835110ca37a1d1066570a1a6809fa58a6370b8ae6a9004ac25299147cda6947b4552ba6a2a93c01772b1448ac4721829587514d413d113a68a8886a98341218c85486112bb98908c889c96c)))
private def t22 (i : Nat) : Nat := if i < 82 then t23 i else t24 i
private def t18 (i : Nat) : Nat := if i < 75 then t19 i else t22 i
private def t27 (i : Nat) : Nat := (if i < 93 then (if i < 91 then 0x4050cf0251288ca62b2583f442b99a80be961d04d474344428da89d4504f4e4d4c47464543413f3c14c22146c1eb4d013f3c018b3c14c8e27134680635141466ce9a8a6a1a02fa5873515113a8a68e8a9d453504e4448e2704c0be9604969213866721005f3c0ea28214a8531d0494e9a827a6a4a3a419a2a0843a58f6678012a13c14a8225603d69a028642027e782991c2e49a02ee86010902a18824532182a1873935311915110d09d305b68608fe9a1d44c45447f0910c7979e074d21464088f9b370a8f33213a8a6a893405f3c0641cd8b8d4423a5a4311300f5a58a6066c7b33c1aef2600a189e268a862681eb4d014321013f3c018b3c14c8e2b154a9 else (if i < 92 then 0x25d10062d2c530b8542199290a6244c15cd344f22819345293c10c271a141d10050d34025d10062d2c531b8bc1702fa6002f92802f89802f90002fd100e13a908816b0f12aab69a0e912b252f2d342efc3c150adef20784c1c79e05df8784a1517969a0986c2b7b982b7bb82b7bc03611141cf01524912b130788c570f01cce34530e67200e671c1b944ea2524a3a322a1a2e8c55a2f4d0341a2e8cc45d18b84c765124462a1a2398788e389c84511d44946439586a08f8b2b1b84428da29a84dd1a01433c14c8a8411a9a9073331cf4e484443405f4b0684844c807ad2c050cf0512989c02fa58125a804e199c84210e962e49a0d2a00a18746807ad2c141c8 else 0xd9d10532791c22146d058764d45622d100d9d10110a3682c3b0a9ae70c11ca64306432e881d1504e4d4e827a723a322a1a5e2b06ce8829832a57350646919e8682869a24d69a1c84644454b29269cf0269e781300ee9a141e78141f3c1386233928e8a904602fa68242c1226279247c5a2949e0042c4305e292830b814c843f09de818b4b14c560f02de8809963a00be9a099616158e524a4269186a44068987514945413d25211d1915110d025d105326934a3da289dd3515448653148a402fa581a194c34329868653110a361a53138646918a9d44f47434a493fa5802f9e08f0124a091305734d13c34801a2d20472288349e0044c4312d2871b13850d340)) else (if i < 95 then (if i < 94 then 0x1b19b8ea29aa499e9cc4b4a48454441930601931113c6207ad10531b8f47a49a0a8d232b03260c0326222781eb4400974b14c74d312d25211529ecea29a04ba5807ba58a60d0f365a07ad10025d2c03dd2c531b90c0502f85802f8d002f8e002f81002f8500e0a83dd08672d2c571d2c63dd1001cc4c03dd345301c0be6400beaa00be0600be0c00be2e0381a0f72b0a574d04428da29ca886833d392908a80be9a0ece9a0d0c03674d00f74414c56132d2c017d34132e682b1c947454e524a322aa200ac4c9101d9d3411cd1039e9a8688e60e2387674d00f74414ca24180d0c03674d05072101433c00f74414c962f03e698874d03674d05422151794c8300 else 0xc40a050b8bca612001d060145a36dd342b298889863d818a639c9a98968a82a0004800741822262993c74d3935312d0513bd2c40c1b89c71505344c503d1c162e120002805f3c05ca639c9689000540b59892c461502d6277a6876050ae6277a207e039f098163c0f02f80002f81802f83802f87802f88002fa3802f96002f8a80e0083dcec017c30017ca8017c20017d04017c10070241ee020d16681cf4e4d4c4b4a48474645444349a351511cf49464f4a21f9cf01a2cf003dc84531187e73c0c8509418622601ee422990c0102f81002fa1802fac002f93802f80002f8280e0283dd2856fd203a89e908a9d4534b40f5a2004ba58a6371d44f4c434ea27a) else (if i < 96 then 0xc935b19fc20171a8643958f3e1010893b692c201b1786439597d610159657080cc2a414d3452211e56a60b15698aa3cbd0625b68cf06b7d2c699d34675d10647c4c62cc185acc0832bc0001ccf0017c08017ce0017d2c017c380700be1400be9600be4200be1c0380e543058e9e916b3a8a2a09ea88143a1b17805f04005f0a005f06005f21005f2f01c66294c0c294c0c2b289d452514e4c414545318f8e48319d34a454621f0d805f210849bd8d8149518c8d0b39108f33211086c3e2f1d4464141481593805f13005f0e01c0a512cb4e8a827a4a0a42150d8ec32328c9462182937b391eb6561f01d68145651396829d34d49414889832442cc45e17254d0 else 0x55a90563f2ccdf6100a860b051656a78e55aa861548054305a994a7130812886658950c16a14a49b90a860b532650926b4881dc203d22ce2e10008084a62b23ce36102430bca32a182d06543059c56961022f054305995f8d2c42a182c94762f950c16a25965590e0bb0806bf2a0a9503e61818ca855bc201d21262bd988d5b490c74b44a218a4522d2d23b42e1d8e45a314d1287e25a9148b4b44ecec4b4a214ca45e68dc201b12d08b4761dd5cc2019168ac42512d0e07e20e8cc2031128a43370d6aee10148b4b42e1d873345a2112766615d5ec20192686531a140dc2f4a119d0859852c41d6235ec3357f080ac1f33f8402e27c1168744199f82e648bd8)))
private def t28 (i : Nat) : Nat := (if i < 101 then (if i < 99 then (if i < 98 then 0x810ae8726bb519814515a99770b2085a4291696bb82721011500cc97453355688532cbc203d139a2e47a9b3d48e4978532f7908104cb2a384052352c4335b0bccd15d8409900ced403334d48d4522731d2886b62b9229147e6081dc20108d702b20c7ee821799209b0810b00466e950c16bf2a182caae8557c150a860b4f2eca860b5e887c202d2782bb0812f0665f887c20150c16bb9e5e826c2023306fb6101281451596968653903c203116f65a3840820bfd4c3325b11cb955042aa20dfe10028b2b291696da59506139507e5a9c0c201c1c20498198aac8421c2c202f25910cb7554001018884705a9854b080546592025dcc8330a860b150c163878402 else 0x3ef551b572a07c32a0fcc5622bacc84b1960886353906d8c0d3d88372e411610255301475c05632a12950562ccc20375ca8376ca84f1a898b022c20051d4c158ca84a541594f8b68c5c462e431720e47b5b9080e43b591610cc9b0533671630040c5c43d299a2e493582855306dda04339628c8370c11116df29f8409b40d5da03738d4937b63f210173ebe178e24136303f3380ccdb047840c5b42739c3de10216c13cd90f7840623116f6d99e42d81693c0f78400a154db33c0478404e6dc2c8216910b5885ac2500ee101a8f8b2f25f14cbf858c01021690545a5a99421f308094435a16b0a4936a1bcc2039260037b490cc5a392d2e8115a80866b810216) else (if i < 100 then 0x26e6404bebc066e90238ca37f3203476003df2f10c5f754003fdd0039dc805ad74303ca83a541b9344a226c0ff6300e7680c0f2a0e9506e50852c20492084eaa055ea42393289909cc4dc26114c15bb281f1a287e45886c20468019e9206d6e007ce9821926843b59948566407d6681f8d3c8404540037db0038dac078d642f7ca82254198ca806ef9501779509e086c20033d844328790808b98071a805ef95044a8332844ce1025a02d76e10cb736f8401fda48041b0866498d4c20098d9c3f2d40ee10195a00ef5f012f5b05672a0c9505e150cf674180ee10196e012f5a05672a0c9505e5ab11106c73a19cc4636304636e11ce972362d566e70807c36e0 else 0xc60b1c3c2012ad482b1f9666fb0800405544149d44530c164a4d0d4f1cab550c2a90128a43182d4ca5389840944332c548f4b35166e10148b4b230c16a14a49b922860b532650926b4881dc203d22ce2e10008084a62b23ce36102430bca362392c60b41df4c20451292c3059c56961022f0d47318c16657e34b112860b251d8be847b58c16a25965590e0bb080abf2507cbf151938a60b0bc080695005b9780759a00adae008db6808bb20069a188e056d4c046ce0045d04034cb04715690800950053990041a48087ad0085b88063b4804fa8886521001068a0216de018ecc013e8e218aa0530800bf4c01135b015f62018f6a0167581b9f2a029507e45e0)) else (if i < 103 then (if i < 102 then 0x61c1b9aae4099965e101e89ccf723d4d9aa4724b829973c8408264951c20291a96219ad85e658aec204c60676a0199a2a46a291398a94435b0dc9148a5ebf3040ee100846a6159063f7410bcc704d84085782337443e10155d0aaf89e182d7621f080aaf04a1bdc202f148c935fcf0c165a3d4d24b182c40b0812e87a372f5c8f4b182d7221f080b49e0aec204b81997621f080e49258c169e5c826c20232f568c53490c2a32514c4b207840622decb470810417fa98664b62394eaa0855441bfc202d18a69a1948b4b210d367e5a9c0c201c1c20498198aac8421c2c202f25910cb7554001018884705a9854b080846592025dcc8330080aa8092530c168a49 else 0xf610dc650458409474051d4c2acc802b1666100c93c6a262c08b080147250ab31d0ac3bc5b462e2317218b90723dadc840721dac8af8664d8299b38b10c5c451188fccf7249ac142a9836ece219cb14641b860888b6f94fc204da06aece1b9c6a49bdb179080b9f5d0bc71209b101f99c0666d823c2062da138961ef0810b609e6c87bc2031188b7b6ccf216c0b49e07bc20050aa6d99e023c202736e16310b4085ac42d6128077080d47c59792e8a65dc2c400810b40622d2d4ca10f98404a21ad0af05249b50de6101c93001bda48662d1c9697808ad404335e16700404a5308d4897f5e0cc62492d683110fcbd8382d1ea6524b34d88b830e902c204d02d1) else (if i < 104 then 0x374811c231bf8a81a3b001ef9788610ba2001feaa01cee402d6bc154e281b9344a226c0ff1100e7670aa7100dc210a5840880109c300abd484706511511289b84be2982b76403e3450fc3510d84085c033c680dadc00f9d30431050876b1590ac800facd03f0bf908088a806fb60071b580f1ac85558b866322a0e8f6b4f043610019ebe21857c8404494038d402aac54330ac4ce1021c034b0e10c1d36f8401fda48041af8661a8d4c20098d983f0e40ee10191a00ef5d012f5b0aaf1c0bc3a19ece8301dc2032dc025eb4155e341786ac444188ce8673118d882c9c44472adc8d8b0c9b9c20100da40fbd5459ac303f29d88aeb3212c4182218c7641b62034 else 0x48bda98cc1fc07840739352501dc2051fc20010248f8b45290800870864525061d0298407e604c20054c20531594a7081060020491f168a5210010e0087886210c161d02984014400a1c1f8f4210a3cec3e153080643a587698bc1dc05840624dac9544731251d19251b808b080846a4240ec9c0201a1c0d0c11c8a0ed210010e00860861902761d320d0c3264a3982a610298ac190201a18016e2001d62e02b6640236da022ec601a68623815b1d011b3801174100d32c11c19a4200218014e22010640021e380216e2018ed0013ea221948400418d0085b78063b2804fa38860c814c2002fc30044c38057d4c063da8059d601aac3c3f210013715025f5c03)))
private def t26 (i : Nat) : Nat := if i < 97 then t27 i else t28 i
private def t30 (i : Nat) : Nat := (if i < 109 then (if i < 107 then (if i < 106 then 0xc710a4c4cca077080c9906470323417824305994c931331951e2630597ca860b2c822c204a4a158d21441121d891c160a1712e1a0641958a82c397a251e560e1ad30f9076cf31004032512d146469da28ad90e014a24115852e880443c321c250c01530814c239639e988ca54e100081247c58e923319013610150f14c7319c165a7211d192d1cc65641e008068a034441a20238143c58a690810c4a25148609988d50f074925885e8833531b843817081c8409b5840020491f168a5210010f10c8a4a0c3e053080fc0a9840321d2d4c5e4f2c2041c008068800a1a1e2381434588690800880043c43028643256c4205308028807e3d0873de101083e153080e else 0x516263269e420229201be681125088e044680919946e3212937190938c84a3ca8250e6e70807c31c0647e4595049c411610253802479995922e322a1271719150934b8c8a84994a8f131931b8c8a849c645424b25470995598be08f0809c833225ba8a6a4a09c9a989694928a957e5405873445898d6986a040346802dcc403ad04056cb01a4a0d1c11c12262c6b48400468029d14020d0c043cc802382194840051c02382186a0530800bf34011338015f2f0292814683f23101374111c8b1225ccc6ea2807f988747037028b1345852c20486024e68024e4a238d264589a1d28b1341f210114108928447022341991e2474d849c84044703320c4ce1023210) else (if i < 108 then 0x3c2c5478997804034bc1a640d310696034a81a38238144c597e908009a004c80262012f009508652100131009508634814c200a62052f029607e0519428c6145f120cacf0b2c951e2678595448f0b1cd30d8040347002dd1c03acd0056ce0046cbc1a4a0d1a10e074c84a2248189508944342991c3520046cb014dc5c470e690800a18053a90041a600524042cc4024a011a00408703aa0251124890444a21a14c865210015100a08bc5840117a88117a089e1cc321c0a610017e860549015f45028e0322c4cfc91c04dcd0091866a18e52b25d30191626658647baa001fe8e01ce641d250e8d03237128b131950852c20498084e860c8b134721d28b13194ca else 0x6849ce454545899f941b0811500a091416360100d3106a1834e01a680d3211c8a31d2100131009c004d0430a8b1331814c200a820532029887e0921c4932b1c2d06243059c4a8f1334852826650a31d3198c6948a817048080e8a1272909051cf4a4642424963a884a2c61022c09432010028e96012052990c5f2a314c24e8a127291939a949ca494e7232121d2cfc592a09532c204381ce4d464f0b2a8500805470982922b384c54709a08247858a8e13050494c5e2a852056122a3c4c9454a25848116101a8f1327008014719a29484004b00254011c10c32382cb214550a1cd30482932b3c4cac3905d840be78407513d312d09051690c5a1840751413935)) else (if i < 111 then (if i < 110 then 0x3d39312d09362ce7a6a625a0a151c265651028f330b01340297844c43254251c0d9b08024785a992c74d4919152c991d261643dc203a5e21f61022c0242a4c4ccc020043cb04a621d4524e4d4c4b49454254c8bc3a8928494161205048a0b32890a8a0b1b00806474bc4a62312a05478996824505a990c694a04cc551900a170580403209048149645014c203a898968c8a8484870b2b128ea2620a48ccec322c4ce4e726a127239c92848081142a384c1132f014c4c449298bc735312d051cd4c4b46454a098c165639a98968c849416650200518260a48cc64523331310547098a835b29298fc5f4a04cc142e090101d2425440a19298e92725212323939c9 else 0x16120201a900d4706a288e4524690800a40051c430a8d131c2d22146a090391e640a0b22e98bc8f5198409040100d4500b75300eb5006a40351c472291748400514029d60020d44043d24028e21948400554028e219160530800bf5201134c02a4015143f1e927358b929dd530ea40751c3a8a1b8f4723a8e1b94e14b0812888e52850c26a30a184d43c84045402290114708a286655850c26a113384092443264286130d4c203f24c0ee1017854789a4645014819968640e1d1e1616479921cc81c8ba6232fc286960a2430b8142a291b8bc32190386489441038643244a148b4b070285c4b162c8100134014123f229c513102430598828246c5978c950741) else (if i < 112 then 0x44051c568652102490ca302984015443f0c870b1551852980402a064d14a42002a221914121c2d466499584814a637295d251504f424e8252322a1907008024385a4a881499719093a48ca98e9252127291939c968c84828c131948b9c968a84828b333f24f9080e32129c78400a050c265e50dc2048e0c930b150100d4806a8835401a980d4911c8a48d210015200a60052043028613528928c48243859594254385a64a8f13498924698cca172919093948c8483814121c2d4514f08122873935291909290c26863948c84828e5232125239c9a948c848a8d133f22c0ee101c7424040351c1a8a239148fa420028e014510c121c2d1e14309a2c294c56291e else 0x74541352d291d1915093c2c14a2382d44785ae414902ad8754822a019470d9308014a64b1d4524f4c42464789a48391130801492401004870b4aa01c97c3500e4a64cb71d5b0f488b8407390948a1ce4a46404092020d3032a40c924a6330a86470b4b60c8f13512c2c04012382cead865484aa0028fa315048640e5321926543858c8296a053080ea26a623212735311d093a89a988e8c8484870b59af148ea2120a191d8e726a5232739150506e6b166051e56120a25cc25560408a3988c8292a9073119050294ca70200504870b4d4c2412091592a9032090294c7e5bba8a29896948c8aa416a30200529930b0812800201aa2028e2b471d351547484005)))
private def t31 (i : Nat) : Nat := (if i < 117 then (if i < 115 then (if i < 114 then 0x41b30058802c20160074519a19484005a41d14668667814c2002fd9c0ac20a87133f1c935aa543899cb45d680245199b9aee4232d17211967b908cb34a87131965f21011610ccd3a2210598ae724a42322a40cc2cc3a2384d834cc10201ac0016ec20d6506b183480472298348400580029d9802c6012000b10865210016310cc102984015940ac6052002b007e150686cd0a15cd86eb28758437229925412182d2084665b12466909a416c71205182682161e400b883300320b31660074324cac1cc13234ad82c41661d310559c6e6a5a527514d49454139352d291d152d1466100d82c75145413d312d1d192d10661639c9896948a848a8a4161b2ec397a04 else 0x62c0ef2c07c59160100a871345090c16826a252119064ad915b83ad81af61004814a098a94c966fba8a6a29a9082892b390c2c12152d14540998482886b396d810108713090491c3a090c164a0519162a19298fcdda239892808054305908841209299aedcd904584012490cd5a6e3a32505b44080148158c922b1500a61005670fc3a0529be1005824cfa2152999e9cd574d45412515482c2430590b2c2910708094984010028eb080a092990cc58a518c8586140a0100d6106b28358847229874840059802ca0162094058443128e1366891416cb0a62d3dd840930e987ccd0201ac0016ed001d6ca0d6113009ac4d226114c8e3a6a2b0690800b38053b500) else (if i < 116 then 0x201aec016eea0d3406ba035cc47229db484005dc029dd80268017310c1277853b429d6dc52484cd212f340146a5ba449cf4c3e4e200806ba005bbb035d41ae627413c09d44e62991c74d4574d210017400a77700ba805cc1d2426865210017510c12e902984015d00ae40c872b504cfc7450977ba09cbb5b9e3445d78403a23059d67498990ba67213902e504dcee4a323a20ccace5a60100d7206bb835d81ae623914e5a42002e4017700ba805cc4310861372814c200af0057402b907e090d06f12a4ccc74905a5e09cef8a76893aca8f1374890c94c9c80506961673ce4248542a1b1481ce53a20cd41372d3179da546058eb84a8b3b21686c20150c160a1 else 0x31b289313010048ea400a35258f412092990cab9201913824040a21525824053080ea22a12123b131e902410d4789919225490992a7412535502c020451d453524d4745414a674950ed69099f92207708148308014a438404224ec6c0201ae60d7506ba08e4539e90800b9805d402e821914941b9c0a61005730fc7a09259d654789ba5e9398321cac1ce73a20cdcf4c5673d2ac203a09c9a928c8a921325070c920b093a8a6a4828140a25ac730c2a342c250e00201aea0d7409435cc47229d7484005d402e80280b9886050c26eb0a74d2bdcc150c26e7a6231ce4d4ea29a0e34ba8a4948140200902814a643028a4a59840c9b84072925351c160a3c4c8c0)) else (if i < 119 then (if i < 118 then 0xf035f01a3a0d7911c121a2de3484005e002f6017910c9a4a0de20530802bf815f80a3a05780fc12182c243a2b3fc28a137d850c26422b3f4a87137c893dd4814989bd698de77118c71d10b82e1dcf2028f5b0b3ce770642bd8a88533d039e734423b3bce82cf1a63341dd4494846454ea27a5242320e5e4d7c490218f5acf080e4a423a2ab918b80e051a8f486191a1606faf05d78403a154c8cb5160100155014751453529252115093a28c84a292133f1d9eb42410040055420ec20090294c463a8928aa7508a77708a776014ef0a76d3058e46c59ebac15502a4041d8400a090a94131d2992c72184d4516b081240020051d480ea2927a6a5212a6510a921 else 0x908e160200904824a63f3f7908178f080ea27a4a422a12350d0c9b78409b98403a290c6c0201afe0d7e06be08e453fe90800bf886452506ff0298407e052626fd127cc11c16321cacd1353179f33cf0801444184a4ca8e4b094f4c204540080143098a920b184c24705829313038d241526260a184c24a6233dc4860b25010228ea28a4aa6078cbc2104a7ae101793db080ea25a524a422a73929252107008024120903c65e129313211e56423cad413530f93b00201af20d7b11c128a79d210017910c128a4a0de60530802bc87e09190e5612f774d3d094f00e922b0b3cdd352504f4e5413290e90893b1b0ed49e1021708449d8b9e34cf30201af00d7f06b) else (if i < 120 then 0x2c140298401610059e0c0af61f816b5b0f509560c050a854167bd31194180201af60d64134a3d9d268e3a6a2bde90800c2005e8027dec511d269c5a19484092434240a610057a02b207e3a4928a848e8a13457a990c872b0b3255830e9a8a7aa6648100d7a06c2835901b08238243c5bd690800bd004fbd8864504814423f42c486436a1c200525f09cf56f9c186a3b88c9fb200cbbd04664cd268a404d8404684ab060a897b45038744199282ca63728dd2504e5b270801442182cd5b2b40e4934b2119062a491da022d0502005028a730b288e9a7a4a3a3212585bfdd44a4645470b3a09c84981612531ce4241432284cec9f84be0a8713270a8d43097eb9c else 0x908a838040422e2c5460982ce621093e8a6630624832b053ee987c0201ac6022eec239443a304d34e9212c785d82ae2288c135331c0812a8885d850a2987450981fefa02d6c6028dc120d0d0bb055c450a2992a88c60c42ec1571142832310cb416191a56920742e98fc69771a8875141291d090522c6462928828aa3417a82f4288148158a8a4a64b0080ac18a63a88c8e16020091816121c2cac18a6433d53661027a0e5a423a322a120e0101e8ea28a7a5a4212751453d2d050e269684950e265af70a384cb4e423a0200920562a5210017b10c2a7b814c205a8e0c059e0c3f2d3f06158314c5638a848c870b19165612785ade55610008124785848a333c)))
private def t29 (i : Nat) : Nat := if i < 113 then t30 i else t31 i
private def t25 (i : Nat) : Nat := if i < 105 then t26 i else t29 i
private def t17 (i : Nat) : Nat := if i < 90 then t18 i else t25 i
private def t1 (i : Nat) : Nat := if i < 60 then t2 i else t17 i
private def t36 (i : Nat) : Nat := (if i < 124 then (if i < 122 then 0x830e8a726a4a124bf9884a284c8c63739251d15182c0400ada88069b888e255cc84aa2318310bb055c4051a2665a6331ce4d4642470b398928e8c8a8482e662090101d3524941455c453008094609928c13044d5409318310bb055c4251826a62f1d44d4b49899a9d44d4741473935090924163639a968aa891ef5b05c0e0100d3201177600d37111c0afb706a32c2ec1571054a62b028149899c9c9424c60400a364c14195831ea41c8949b5a5510141958294c46150c16c5243a8988a848a0b3146404926b231c8e4a120a098c8c72925214620483433301c6681c948454e48c40528865e31ba8a29c9a989cd4c49484251e7580ac637393125211539c9896 else (if i < 123 then 0x801458999860308009f2a10b708014689968c533f11804004f9500a530a930b0942ec200514265e42fc20010149e10298e7a6a524a523d2c8c02051013e5419510144c98294c3e46800813468982826b05266612482d288763a68195112c18c5d842e21a86442170a8b134b248b0b5321922e625a427291939c989692908e8a838b472053c104a042d7825118cc651601028804040f8400a530e914e6a3212c60c53103e10108a134aa2318310bb0a2344d4c96014c2039a98908c9cd4842414689978e625a7353109090cc656010156a14c731253a89a94909a91903a4c4cac0a46fd6427196694931b008124689a498be085cc2ad4268d13531d8643859ab1 else 0x9638cb0631760143c98e8640e490287930b299164930801485c4532583014999949cf4e4a42414139938bf8bb0899950853840523ccc8c559f8010092e5e258318bb085c409268ec5fa6371d340849399aa136101cf4e494645470b1514267242284cdc9141504d64e010288e9a0c5d809299240020151a26041bf8654462ec2171054689a98cc42482c2410f48109f080fc8518400204b06298ea2128618400a504c6c020043d204b062171014a62f3176014731291942ac2045e00800c75010b880a531b8040a23a68317610b880a2c4d254c5f719092ab9c9a92a1669817860308117802051018ea01d341241518c8b0b531190b88751352d250929ed0af0)) else (if i < 126 then (if i < 125 then 0x596e0400520029025710aa08a6151ca6122a182d0404075442306257110af85504060c20531f8849a9a088ee981d04f4e4b4a494550446416d40251e86c127513d0a6811830cbb095c442be1541054589a98dc460c3a2989d14d4c424e43380ec0a4d0c240a40754423061d4514e4c48464254ca174531211901001480ea8895c442be0306100494c5e32ec0e8c4309398908483433105008029a0460c42be1541018308024a62b0c8b8b152d281612990a3d2c240a4014d03aa225710aa082a2c4d4c460100148029a0460c42be03061029804005203aa211830cbb0857c060c205324c148029a075442306197612b88857c2a820306100d4f060d4ea20594c else 0x519180318801e1084acdc2504765a3295b9189e3a300318781e0f84ace439c948ca7ce8c29464400c61c0783a12b3a084989948ca9764400c618078335571701c2323784074d3d31191416a2920050f06b37a0504669e472d6ad6102ba6101cb4a49474ccab32398c8496547a98c9d4535251504f4b49484747442999825708107856b9282e072c597015674c14ca56a29cd2404032095c201729942e5a3a0e4d1d45341c8f4a21acc55d7080e48b5995391625708144585a8933346403814322b128f33329f0b9338af0c51c0504ae100b94c72d294513923852428c9c7604352760cc462cb48c94320d786bdcb069ad6867ae00613cc85d4d14095c201712c) else (if i < 127 then 0x4923305052266120200500564a0a00ac9454585928a94c2b0201a460d22068b834544701114840048c022a2188e241a591c488a242f4a15852987c6617ba09e9a9882948463470e8a935b190505008014945005298e47998a8a428e522a0a051e565e0100d1506910345c1a28238088a42002460122008b80454430ac28e2b2395114a85e142b0a314cf2b14d30c808068b8348c1a440d15068a08e0222908009a8048c02440117008a08617a91c666b322399114285e146299e662b2a14d30f82c29031a081e378aacec0100c944b450d167c20018c540f0b3e1000962000c62807859f08004b10004b0f004b0e004b0c00631103c960c84acd42504767a329 else 0x29a9252322a0aa63b1ce4d4a4742414544ab988663a8a48c8a9cb494e7252322a3225ac7c1252344c14e8a120a70905151c161270905051a263e3f18ca944f4ea27a625a4a3a32509829d4474642414b7b431366102170e9a928a827a3a12a059cb494542568f4701c620101d45352464c432531c9464542414e4a322a120a7251909091e165602ec20396948a8486c0201916560a322cac146462052988a040920222908009180488430a88e1412150c260a22d30f8dc47122c2d4494ea27a5a32120a739253ccc7c72925192c2c24ea28232120a71d1905191e560a5e1522965a120a25058a464e120a0202d1d4534542414947514d4941392925150905530)))
private def t37 (i : Nat) : Nat := (if i < 132 then (if i < 130 then (if i < 129 then 0xc96467cdc091816863a8100d3905375e11c2a1c4cb4e6543899680a6101f8743a531cc280400a1a4c088a420027221814245828240a090481c73a63711907448198a8e678e8c8c8e6a622a120a4c4cac3a0319b814e83a720a94c2a182c24eb4412182cdc7375135310544ec04035181a820d3a069c88e022290800a30050402722191a74099a3448133419d1d4c8e13091a1673a62b1180631400635f03cbf24984072d15052fc2e092e5e1b8e120a751253a892849d44f4d4c4a42414e2b1f0ca31134a49a8848a8e13050916162a2a4c2c2454785849d44b4a424040648c4a2e2986c0203a621923128b82a530f90c6b7351909191a26a20a0203531170ea else 0x454ea29a927a725a2a0a75115053a896828f88c91c39c96948e981612709050101d35247464ca080d79b8a60101d471447a06bcdc531ca42568400201d1c56751c32820281af3714c464315688e725a322a0a739352d1d1509452894c963a89a909c5414ec4221158063370ea2725a522a120a12182ccc46396908a9d452514e4d4c4b4542414e725a2a72d29150905018cdc230f8e726a2a8d7391d151d08d646093968e849ca424e3a2a72d1d1509018cdc46e0080243058a9140a090c16a6231f91eea2928a82625a3a32709829d44f4a42416b313d28949e8a47a151e165899b90c715090509181682527311d15093ab72d0811b8a21d0e809d00a050294) else (if i < 131 then 0x4a050286c16010288e8a4232127799b812382d2c02984062050c8ec12a239c98848a8249059189475105092416a20a304c7c020450c86ab510642a530490408014120502824385835ebe1081ab5f14c7e6a851a264202014dcdc644cdc0929854385849c542494880250080543098a8613050c262a184c542a090e8244a53198ea29a8a6a423a2a0a0a44ec6c424c2c64e6a32aff8404a250a9033070a90330b1040c6be00c62200c640079c2acd7a2502c245469d8ca881331d5129ae6e0a920b2f0c80c66e1d41014a61903468a12482d440950750453012a02a3875041d0c8c0b532588c5f2498407512d1505125cbc151626520a24b9506e3a89e8e9d447 else 0xf2cd3986e624a3a0a0a077d642305825b5f00676104d76507c1274925210905019d84019d98135d7c135d881f028e622a26bb083e09618522764212cd031af8031b301e3a4a29c9a928a828a870b3525433cdc251c563e053a89e9c9a9892908c8e16e30203a6a49c9a9892908c8a829d24d47414e924a322a0aa6430c870b25154fac200100c870b15190e162a725151502814a63300c6c0079cee4212124c2c8446f080843858282c36010048e0b451524161202002e004b6be29825aa0b8015a8096d7c1afcdc060c20091c94c963a8a49e988290330b0926101d44f4d4145412482c8c74d052504930b1f26a0643858480806475a8150c2612192990ce1)) else (if i < 134 then (if i < 133 then 0x298403558e87e1d074546f00a8833502d4c5e0e8b3c40c6d609d61c00c6ec07a02848198e81de6e0a84431f1496102cceb60399e040a251258147514525210a9696093a8a2a09e908e8a82a882b387598052992c031af8031888031b781e66ba89c9a8483268a7351d1905451ce4d4645414e723212d17e511c8e4725211d0905052656663f33c0c6be00c6dc079a744123c2cc4959674519849d1424ea29a923a1273d21190939284829d44f4948464542414309a180635f00631100636b03cc56e66822c2038c8a849cf484240631100636903c6a7211d19090539e9a908e8c829c847464240636803c1248ac64541242211a8e4319245616018c44018d9c else 0x744198b9f214a6373ec17c0ea2928a827a3a32120a0d7b58a63a082be448f0b190100a8f0b09151e16127090506adac532780e4a324298081240445210017c10c1206bdac06adac150c2612182df34c6e2f3f4546220356f01ca494753e3080943958e88c3607008144a2052992cb0184072597cb0075c201d265632195807f080040923e2c088a42002ec21864395bb435e1c298bced0e78b92908e8c8a829cf4945415bf398020191e560a72105392908a828a8140a5337578ea2827a5a524a320a8dc3948c8a8292814995978768c721190503ae1028e61010893b1b02932b190cac03f8400a133c202514863e4d60081247c5811148400474021c218143b) else (if i < 135 then 0x20a9ac0101c8ebe288aca2150ef612020023804b6be03061029808e012daf80c184012092992c5e7fba89a84829d44d48474542499b4b04920b39191dace72120a2a384c6414603080e726a0a0203d0293333d06acdc5311804074939352d25210905096dac5328930b3a694908e8c92f603f840751393525190905524c70231d4484241407f1104cf080d46a23008012f370140d79b812530f80407514d49352925211d19150506bcdc5103566e29804012482ce40a096dac06bcdc4f0337ebe1b81ab3714c5e430e414f8146a203f8407211915352ca40636b0ea292824a320a32410538c8a82a57e100080e9a920a2a214c15b8b3701af6b01ab6b067f080 else 0x1f80738001ab6b06a77c0141fa60fb31d35046454152bb0811b84a396948a810e102800549859988c72921195126161038409ad8404224ec6c020150e162a1c2c543858546e40294c5e021c20194c200526563e5000080543858a870b150e160a00ac0738002a372014a6330585e0637800636b00631704eb0f00638303ca173d392d2939e9c929d14f4e474b45a191588c1274d3d393a6a2a09e9d351504a494847464553416371ce4a49484746454961df2502c2378400efaa816170cb81913266a751412515392908e9ca494740fb080743b7bf83a2b0d8d1f371af36b02570800403470530b82c0e558102892c7453d393521150905492ca40636b0e4a3)))
private def t35 (i : Nat) : Nat := if i < 128 then t36 i else t37 i
private def t39 (i : Nat) : Nat := (if i < 139 then (if i < 137 then 0x24322aa000e6d60481ab5f14c7e3711c0c62e00c6fc00c68200c64609d62000c6a2078c39c76b046f080e9a8a7a5a4a3a2a0efa80163a8a6a4a29e9c9896928a8c8a2b0b0e8b86660a81df5202c612e1980cedb5812b8400318883a4a8c5c7514d49453d392925211d19151520e66672ba6a29e96928e8581c67020018e00052466663951280064a059988ca000100306100294c66158dac1afcdc060c20670e0009281632a64b2f4356d60080ea29a8a82a60a8dac570dac081c200100c872b190e56321cad4c5e021c20190e567a992b666071d4535251504f4a49484746454153e80201a1e0a6ebc238088a420022e010f054385a183f484092430bc0a61 else (if i < 138 then 0x4600c63800c6d600c65400c66a00c690078aa0407514d4929211d191505531e938875119310c8fc5e0101d4524e927a860001cd7c530588e0632300636b00634700633100633403c630ef928cef92874d4531211d19095c20018c44190c8946617038ad73001df7201c751494141877d300b12c417848280f6200966be09670815944a23a89e989694928291169639e969482a5000402b3c006215228ac122c2d14ea2120a2b3c002b1b5812daf85540060c2053258dc218a064c254414259bd8560910d11d45251424947312d2919150905092416620a194cfc46018d401910c6120203118814389a58c4620526265e39684829413153123d6be0488631f008 else 0x78b204b2703c1a0d22664627876c9c0713d0876b519912f6913a466d1e64c158405e389d20661e52991636a2510c8f1b4f1aed7e101e864193840460d1676698e5aec94290686431d18867e2f8d268347a0d348e100f83272503270800a32506c3a2c990787443994879f080bc3a306c34421c6c3272506c1a191e361a20cc349a58f80a32502caba61340c191edd33b032b6b032b55032b33032b25032b0c032b5b01c396cf8887494139292119077d04077cb00b0640c63800c62000c6bc00c6fe00c6d600c65e09d61800c670078432a80a253188573353a8a49e98969492a126be1d3107df37014a62300c6621d310c98095401f7cdc511616a6430e40c6)) else (if i < 141 then (if i < 140 then 0x39387e839c0c201c1c204a2340e4e198ac08421c2c20653c9c2f4168110d0955780102286130c2dcb1452490c6130c2d7d72512c2a58402a59280202abc24824185a2714c8a490c6130c2c70f0804ab720acda1aa8da3aa87e819bec200101571052771024025aa8954533f5293430c2d1c551c513dd48d43184c30b253976664e1f9f6713081388cf9aa8cfbaa8667fa91e966a2cdc2029169646184c30b5ea51c914a60c2d460404a47a12294c9103b8407a2c9c5c200101094c56389c6c2002ec942f38c1764a01761015beaa15270aaa83e8a812d544a40096a200965800964e07804b480746199640965807804b47114590259601e012ce0225814e6101 else 0x6f6a206f64e19894731af8e1032a68e179490115af01159388693c31a14924b150c943124963df9387e92d1e168f539096bc9c4b218e0f45244e29a3e40b0814702bb9386e91deec942d1c93d1b4a3d4e32a4e49450e29a1fc8404a89951c20291a96219c205e8b8aec20026c940ced781e4c9c334741364a0136102189109384698887c202b0e158913c30986171110f84056201bdc941bdc202f148c9389cf0c26185968f53492c613102c2050e0aee4e1b830b88b91e96309843e101693c15d84004d928660c2e1e09b25009b0808d135a314d24344e29830b85903c20103c9404a15710ac1089c534168411d0d0942ae20dfe10168c530c2d34329169661) else (if i < 142 then 0x287660372851138a68281008072007defc1886aa05550fc6a31ccac1089c533f41164a0116102595014786129385685b122d70b0459280458400a3c28949c2b4ac2518ca8c65c632e1a825372101c81e3720cca58012d544aa299ca128c65c5ecc946d4d5430ac9c30ad543f46ca764a1481b78d01b72710d2f0942d1ca6821e2e5e53f08008f251a7f270dd2ba54534cc11e4a011e10319718835518aa84e9687bc20432c27a5a1ef080c46229ce5b3c0f79285a4f4ac11e4a011e1013a5ec46ad8616119a496a2044e29a226ef080949b99ed64a3a6d498693c508e9484a00810c70622d2c30b44e2997a1f30801f32510c90524787cc941bcc203901364a0 else 0x40a4e05550fc04992809bb9012fc3819ba408e48824c943abc01ff0401cf2e02d7241816aa1d270eaa86e0505360499287614039e34302d543a4e1d550dcbd0a584091c049e140abdf434dd54049d544728c25094435856f1207c6581f8b221b081c928067a38067cb01f3a880679388647f24a390808af006fb90071c980f1c085edaa8449c22aa199ca14b0812f0093c28157bd88e086c20033e28432f790808cb0071af05edaa8449c22aa1997a2670814181a5c7816b93886849b7c200fed1c020e283323c6a61004c718185e4e1fa0e077080cc18077ca0097c205d5aa8649c32aa178c45b59d0603b840077c40097c185d5aa8649c32aa17a0e1280499)))
private def t40 (i : Nat) : Nat := (if i < 147 then (if i < 145 then (if i < 144 then 0xdd11047928047840c614274644870b090e16121c2c08f25008f0809d0b121c2e1212802042fc0294d050f98400f9928121c2c24385a81022b2c10d0785f4090e162a1928121c2cfd03121c2dfe24385bec4870b7b890e16e5e420252aca8e10148d4b10cd202f38c5761001364a0f268e199fa09b25009b0810aa8468685028140a026c94026c20232ac48c0b518928169112502d1e24a059c448f0b2c82ec9402ec205c5c9c2a4e0f97a67b270a44419c8447080cc1627d3079c604b08004009404a290800960053a40041a38087c18085cc8063c7004fb88049c43290800832c00cb0063c5804f9c0862c814c2002fd44044e10057df8063e44059dfc310d5 else 0x11ce504992875f403fe2c039e2405ae046b6c9c3a4e1b9340499287638039df43d1d270dcfb0a5840920049e38049d78472ac25094435856eaa1876bc1f91e21b081c928067a401b5c38067af08648f24a390808c1006fc50071c180f1a38d15938449c334159820cc301779389e090e1705e420231801c7041ea1a89386682899c204f605af0c21a1224385a446a61004c6f61f9ee077080cc68077c20097a40cc5938649c2f04870b3a0c077080cc3065780519270bd1b094090e16a2c5345c080243859a8c734bc2994608b25008b0812c580a3a88568e890e1717121c2e2a1286a29cdf653b250a40dbbe88689890e170f5a222e1653f08008f2503577d0) else (if i < 146 then 0xd5c203a8a6a4a09e9c9a94908e84a8168f0a051886715652dc940100250128a4200270012c10c4238851641f6100e8e13531657922b530801288859287513d35291d09382ce723a75139352d29090526263e010192c129385a984007d8401253218ea29a827a6a5a523a12a05964289e747858480801280945210012700a40051c02702194840051c4313c0a6100547029c014b00a4e1f824605a442823b47851c41f610028b27468993e988c4f33d84002004a02514840049c029dc8020d20043dec042e20031df8027cb0432908008347010b8500c77100af08627814c2002fd54044e10057d44063dfc059ce06e6c9c0a4e1f809325013782025f7201375e else 0xc2032fe2fe64a17864ff0a404dfb44999bec1164a01161015a060fb250a4999879ee0fb250345199882ce5a61f4341f61002510c7250ea27a7059e80409554050494c5e62901cf4a424585a8a1964a008012807d8400a092988c02032bc255518a4007d84042382c74709a990c91751413d3125212c2d2af080149598400a504c8c9540100250128a42002bc013ea221814389af74e61015550f44224ec413531b97b7f7080149bb8409bd84033d8400e0100250128a42002aa21914941aac0a6101f824a62f27be1028930b51c9000801280945210015110c8a4a0d460530802af015540aa21f8a4985af4294135583ec201d10a6185a8d0893b104d4c6655a)) else (if i < 149 then (if i < 148 then 0x3a89e9c9694928c84a816fd02004a0c8713051c3612442c641a404c1498d8c94c66818d14808012875f4319c9453028b1b197db9486bdc29ca345e7dbebc203a686a720fb30801470da38e5a521ae502004a0251484005fc02fc017d00bd805c843148e1b7f893f469f614f71a3c2c34785b9448f1b530d928b080349999b8e4a321a324c6c6accaa79280e554c680100250128a42002e4014efc010706021efe017b10ca420030a219ca0530800bf81011382015f7d17fb2502b907e024c9404de14473f41264a1d8400ff7e0ebd875c837148b1384852c20506024f02024ee423a061458dc1f9251c840460c22f616ae4a11720cd0b1283851e2705127f81d else 0x5004b0802d19a1c19454c8d0b89ce207964a0da2264320f2c94068c940b45ce8a41a44ec1d0fa62347428e130d858d029613090a394c1478d948d4b0524a6161b1f76101f7e101d4504f4a494643424145199993d80a4c6e070415ec3302257d034a6470250040c5ec5321e610028a330d05183632a103a89e9c9a969484983602005183676104b02317d0c7725024a6433ddd4524e4c4a43424a46898d8e6a521a523b12d64a048c0b1925ac9439a989298933383af00801280a63020280fb250ea29a8a726a5a524a3212a682a926667e84b8c8680801415fc3a8a69e9c96948ca99fe64385bfdce4a46434e7252321272d190522667e505c204fa02913309) else (if i < 150 then 0x63c031c018c00c38865210018c10d1f02984016300b0e048fc120c2e3a24185c644830b87890616c03a40a61f2a7e102860ec58961c531d4525146528f25129725034523745dd446434e3a321a324c6cad0f0e0100250128a4200316014f26010722021f1e018d00c60061c43290800838e10d1702984005fc90089c8016340b1605870fc7a49ce4e093250ec9876303b161b8f40499286e93852c2052223a4a128728e886c20724a019f1c019f1a019f18019f0e21a47c928e4202322118d08c60462c230e198d474d9a8e837210118b0cd23133840a3c43485a8e638e8d4c203f47c0ee10198d0cc585e5160290130906163678401e8d9906d652306c68f2 else 0x8c8680801280945210013d10c8a4a0cf605308029e87e291ec694c5e27fc2051c148f3b090c2c9ff25014a199e83a40cc3c02004a025148400654032c019200c880640031e21914941cac0a610059602ca87e0906172d12948904a4e08b250140a2b4ac28233928d48c4a42751fa63346428233298c84a22a6102870ea252321a12394d0c32484c361e0400940504660a08cc141198e94c52a6d8406a3c2c3c02004a025148400630030e218141199ca719520902370f3a3d4ce4a41848f0b5317a3a040a420051716860b181987144a63a8869cf4c434c4868cba6a2a09c8486160a01002506478982360a104c640a190294c6687851c263202004a02514840)))
private def t38 (i : Nat) : Nat := if i < 143 then t39 i else t40 i
private def t34 (i : Nat) : Nat := if i < 136 then t35 i else t38 i
private def t43 (i : Nat) : Nat := (if i < 154 then (if i < 152 then 0x40516363275135291d190d5160c8b1b0b1484333b12f64a04897b25024122f06c9428040094050292c780a0529a463c321c2cb404009431258f0c4a60f484080142198282534b1e04814a0982941b531fa2e040522cec433090c2c2c780a3a8a6a09e9896948e86a9824185a8808014a601004830b310294c868fcc0c205180683bb080345858826660100250128a4200320018f10c120c2c8539085be500902365e8f8d028833052276a63747dd04e46434242738c114a419780403a10cc2430b0b1e011610028ac74d3d392d291d0d5300801287412d1d090c2e3ec5f25014a205288ea2927a523aa60100250e72321a125a29298f6e821a9c58407291938e else (if i < 153 then 0xa79300839900cb8065443290800839800ca8868f814c2002fe680b2e059502c787e3928f727049928766c3b281d930dc120c2c6439b852c20532024f1e23a6a1287298886c20724a21a67c928e420232e119508c98463c3304811b968927106d2f12302ccba0f320243e95a12266749ca4c903b938aae180d068cc051840168fd313a6674f080c47d187874f0806478987874999868e9e4a31e6ba2b561003976fe3080040463c331829a2e24185a89fce1002926b3a0ccca400100294c0a2e0c2c58463c3318258e024a64700801280204b2629014d17963b16198f12c60637928367840121c2c3c3a1b3c200f259441a382d26434d21a4005183616471c9 else 0x32531ba627418596a08e102930ea27a727514d413d3921190d0941059302412532381287513d2d04875b4349dc8464e423a1a1202004a0e86431d0c864209298bc3a3d6c2430b514c940100250128a4200326019500ca0864525072702984016540b2805930fc120917a56845a290e52149899091332149e98cd29a8f840a380100250128a420032a019800c78087ca0064c091666865210018f14b888695814c200b1e02272a059302460d9f83458990cc468341a724a390808cc0464c231e198863ee423a321a13317211d190995b8c8684ca40ee10178e9a927a6a625a42321a32446c2d2774d45413d3931211d191d1e66168fd347c0801280945210018f)) else (if i < 156 then (if i < 155 then 0x5a002cd816683f04923b046e82753d9740513a7e24899cee9b09412502c6870803d393240ee6e84521b4d468e33642c94028c200b298bc7bad384012350cc40e0f49e01610201e1029301413da0e7316e391ed6809840664d53204811b4d3510ca6082cc8466033280c864620d1a26a64702500407513d39312d21195312364a1d34f4e4d491b250f466450c200902e61e0500801286233300fae4a1094c1e010188ccc03eb9285a190686635321a66040a420090316860b302980407a98ba8a49e98a9931f0814a002004a025148400660032a0c90c0a08ec6662152ba2534ac28140a20cc3c02004a0251484006640330019510c326a5c20234ce4a62352b else 0x89a882891b3b131e7a286034463948c8e17390a05108e4b0f00801468982891b0d1094c7e3dd22c940100250128a420033a019c00cd886210616119cec0a6101f824420c2c6d39320d2827373241298ad3750f92839dc28420d0916161add0a287c940500801280a3c6c340a288e6c288db80d4dc69bb4c3e85badc1d4504e4a474643434a63a8a492869c64340400941912361a0d298dcdd9ddb70a680700801280945210019f00a79d00ce0066c0334068d4343290814b88869f814c20291f8e8a4232133b0499286e294e469213199bd341cd49484743d3572925211d191d1e66169ad34d40801280945210019a00cf8067403382194840067c434d40a610) else (if i < 157 then 0xd190f2c94068c942112773f4a1d0e88449d94fe4a14fe1027106c16a3a9cc202112765e8dd34fc0801280945210019f00c680698034a01a400d08864525073f02984016340b5005a502d18167c3f2080ef97012f8d0345e8d8d0ad61011a9e1448dcf44875b15ac20231941164a032f3c028e6429301456a88d30d64a0e8ed4da8c2f0c200f52ce86932528608d49a80050487450a24ec849bd908741e59280d192816a3a112774182076c940f50ce911b9d8aae180aae6466dc942d1280a32500a30802d3fa63307ec5e4a069373091906ae7928362b02511670811e80203a7a1d4524f4e4a4954c1a194c2404074f4318c942114824621a990c0a194d24345 else 0x200f524c834ba38d1a164adbfe988cff17fbf87513d393a8a09e868486930b470526100526e21193fb080140a0100250344ad868940a4c6c94afb8405e2122173f420f06895b530f91e8c879287392d0d4a4c3c53e1d446434e5a1a1a414c8c0e0f8100250128a420034601a900d400698033e01a400c680205462a91540a9853e2a41468a643290814b8886a3814c200b5005a30040aa0546298fc72925210d1d6ea6e928a825a423a321a128227545cb4a494643424a0d8fa9aea21a025840a7c2112761e0b4fea30e5a423a321ea4d1a31fe4a1d45352514f4e4b4a49474e9a928a827a74d454129211d256e86ea29a8a827a725a4a423a32745412d29251)))
private def t44 (i : Nat) : Nat := (if i < 162 then (if i < 160 then (if i < 159 then 0xc51c1c84746434241478d9392638714301a1c4c8d0f0a284ce499b2501492fc881e266c940100c891b290482412531fa1e24a0da0a6fe101d35049df080e524a421a1202004a02514840068c43229283a3814c203f13bf4602a8f4c3e511ca494140258400a350c2c02004a02514840068c43229283a3814c200b4805a30fc52a485086652a3e08c20076c940f0e94c5ea38eec200eec94190e161a324c4d0430b190e161a0a4c1c200500801280a104ca42198694cfb4e0eec940a4c203a89694808012872d29396949cb4a54ca39fba884e4fa068b0b250100250128a420034c048ca37f00d20068c02fe21914941d340a61005a40fc149d18149bf80a2f0c else 0x41c02004a02514840061c032c018d144749a716865210297110d0f0298401658059c3c0b0e1f8e52432d9c4091c36368daa1e1d2504c494847424843c19f9a630819077c050f8d03d0fa6878100250128a4200322018700bb804fbf8866a3c2053215a4616fa702418586890b2f43c6885399073b961388d3b9283677aa1e025024a60d0c81db7701c05192805184016531ba32128a1c012c202102d7080f82cd1f928321c4cb4621a590c020521004898b4305a4008b080140200b22298ac83c1912b6160d1826a2a601002500530802408d8ec8c682833f5258b64a1d4524ea2521a12046d44241859d4696511d45254d4d7514539191912361609123672a1) else (if i < 161 then 0x420031826868b43057701488d949d45342454d8da334cef74d290d093a89480810bb85694531f804074d492d0d093a8a6a49e9290950f14c49d84049dc801e010028b130902c6122deca8784a53219de6430802498586825024185a89486637fc30c8e1028c004009404a290800c68120c2c433027dfc4304830b8d991e345a5c3c2a1e068d0b8dd3138149a9988080142098c8a8780a092990c0a4b0c2033136e101d4514f4c4a434a45a58683804009404a290800c680690027dfc43168c538d814c200b2c02ce1e058d0fc52a4c102372d543c190c8340ed9280e8d8d0826a62320f19bb25004075145413d31291d190d3a8a2a09e98908ca994383a4ccc3 else 0xd035079059280e25010025095b831887884f4050d2707a62f4942910f25148075139352d2909302c34135938ea2521a4af9288f9c1866257c943a8a4a29c9894928c8c941b2d39c86838040094051e2612246c1412984848b051a261253118841a6205118351f7250e62524276038e14129c9439c9086a3f7241784a7250e726a4a1a5858080128a205283696304904824a61f28d120f250d448d9794479986a88e62521a6a2303804009451229241e0b18834221859887884f43a6a2868a9b0b1d45352514e4d4c4a494646af9902ca68d81001ff3c04870b0d12166e6d6c940d1592c60c43c427a1c81472985a64a238e44a190582ab0f06416531fa4a040a)) else (if i < 164 then (if i < 163 then 0x2318190f10cc80e1928a6020e44031e5c43053208c60643c4a7a21990ac700e1928155878155c900518401653238ca0400940100081b67081408465340c7561029b0141e434f653214d8a632cb1d920cc60943c627a159902d32514d8b619287514d493d2d213a8a6a49e989694838ea29a9274d492d29242c140a112cbc7514d493c2c3cb2501a32506af8e02d377514d3d393525211d0d324c6448da89cd4b464646499181d37a6a3d2437464a2c664a048c1b051c36a296cb15894725094725034589958040094311c943a89894908e84a991c32514b03204ecac75131252196850288630b0080128926346219b0a4a63b06164a109313350c2c9439a90a8 else 0xc962b3dc73e10116e1000808c605638532a600404630321e21990ac70a6371cf4d4e833d4c200bfcc83dbc203d1d063e21209e8e8333253d0f570813d874d31291d190d090504b66299d88bb080e827a5a521a45dc586e7bbd6c205200080145c1a1990ac700e19281a104d4c4e3d7c20090236a27513d35312d311ab64e431ec61027b10780a094cb4b3704830b5122fc2022fe60333ddece1000813446302b1c03864a064e1029814629a09ed61028e0040822318158e01c32503270814c4e4f60081047cd858108c605638070c94091636a623191708028e9b5139690995ee610028a13331eee101d34240401a4a0c2cf04630321e2987ca8c01014869b09) else (if i < 165 then 0xc591d5928189e1a1242506c7424ea29a127a3948e86849cb4743424040649c090694c46431e548713510d0100250128a4200278012714c08865210297110c790298407e1d13ebc6102988c4f751413d312d291c4c34741a1c4cb4657080343899988c23667840189e1a12189e1a12189e1a12189e1a1246012c9c1338d476101476e2038e30888f051c0b7e4a1d4504847464241c2df8403438401e271d4534d48474642414135a3976de325169b250748b58491333f178b4751413935210d2d14e666090481c1a8251c0c89c96051a36a20a050787c1a450cd5078420d1b8bcb1b928a64217c94217c94411d98ae8a1823019612c98a616fc203d0286870803 else 0xad8d9e8a8f494552c680f00801281a384c1c002984014f0577c943f0ad64a048f24ff25024a05a987c6615d50c5044a00970c099525170101281d5928189e1a121a504ce4b4040c4b0016c444908e990c02d88802d96002d9e0025a402611966c203a896929086848ef63218407a26dc200100250e1a1270d092a4800b64e1e89f4c4637253ea800b64e0096100096bc0989e59b080344a1c6d143330488e59ea819a61006278684a6ae4a0776100526100526a2118cc9e192002d888025840025aa82624837dc43a6a2a09e86848e80933b118313c342404b4704c7211d110d519c94012c20012ce01315949b25059b0809438d848cae10009610009658098b)))
private def t42 (i : Nat) : Nat := if i < 158 then t43 i else t44 i
private def t46 (i : Nat) : Nat := (if i < 170 then (if i < 168 then (if i < 167 then 0x2515064a6070080e9e064884a2a04864605a990c3e51ba6a28c828a333d253a6a4a29e9c9a949286849c9434145e190101d3524e4d4a44ff2514c1859284a306cd520774004012246c34589a52202427f928a63f0f8f2ea29a92827a625a524a120a8680100294c3e190c203a09e9896928c82bd251449898786b0a80a4cccc434ea2827190d31048f0b1b3d220e320a531808012832306c24d4192827f9281a530f8dc458540100c94c3e42a00801282b59280a530f8ea2821a120a729251d0d09051900801280945210011a14c0886050c8d5294c5e3a8a09e96948c84829cb4a42415e928122c2c943c2b32b92870d0538c86849d351504e4a4342414147 else 0x68e0080a41a53178e726a1a127998e8294432503c12b4941d0286530b1cd4a4642413b1d1d3504e4d4a43523b52fdc80100250128a42002bc015510c12386d7a34ab1a13ee6c531788c8f3219cc50230e9cf4d4c47424e3a32120ab42019cd54230a5c7464241568403398a046548c20091d44f4b474644c30810a012050a766e5585002629b4200100250128a42002e2015e00aa80450430e801371824d50024c943aaa1b97a74009aac28013148509f7362988c1e14d4dc500f1dc4012c2044a00971c09a12ea2120a74d2925052c4c3c0203a8a6a48c84a9922e7a7212430c9cf4a494643414e4a1a128fa2052f07561007564a0080c9100a5323c0643201) else (if i < 169 then 0x362991c4677810025004073d211d190d090521012686531d710caf00a24ed45240405a24ed452c16992873d35211d1910d65651051946a672b9a8e849ce4d4b474343a48ccfc1272d1d190939c8e849ea65ab4944a81d4514a41523b291676123a39a8482856b0d480e70091f88ce39785a100c853b2326944f4747a520203a8a6a49894868482a98f4b4229a8a6f686050283c5a12bd7312d29558101e94c3238a0b4204b2e54231c74641491d918b404062214cb4ea29a5a3a1a1252530080a4a63106461018804009404a290810c0a052987cb4203948e8caa76100c94530f254004009404a290800aa8861d08a6ab5a13ee6c492988c6e5eb9a8e8c84a98 else 0xe7242120a0a44ccfc66012e100c2c9439a8c9ce4d4b464149999f8854201a302c2430b250e6232120a6a184910b391918161a020091088432531f89d1d123c6c7414ea2827a120a1219287514109331680ae100097081cf4e4b484642414e5a42120a42442c74cd0d02004a02514840061853022181c0029840145001021414c7e869d0c86122971d095313a2e04b14004b08004b9904d276a210d0cfc943a6a4a29c9a968e8c8c8f532307868f250140a5dec941908a63e0cfc940f0581470d84ba49861000814840a60443254714c6e3a896948e8c87861014895b332d08039f080e521a29da720f837704830806498580261e1ebe040ae4115e0a469d89f7)) else (if i < 172 then (if i < 171 then 0x9e9c9492908e8c82a8261e01fc942500fe4a0f88404009404a290800960a60443048c0b29192ca7ccb005166981469d909481287391d0909121686051e963a4f984002004a028013350c646a182850f810743a382d4c1e2f1640968e078e58009610225004b3d04d2d1238404e5aa80205210298110c662c531b805708039f08084885849d3474154800203a8a6a09e988c868483864a0494d232418400a004c3c3d7c0816401915bf0803864a0494c8e272acd46102dcef6038740407a5306364a1c84241435b3300ae1000970828400400200522c6a63b1c16be1016bf4603812b84024605a0a989d2175121053a8a6a29e96908e8c848286364a16830b250 else 0x4cbcdf3e274ac93e10028b3343049ec4850b251d0100e8433210a8e0daf26298ac1cf8404a01fcf44706948e8943a190aa68e2139a94928e8c829d3514e4d4841439f080ea29a4a3a0a7514d413d39352925211d05212383c0204108664215b8290daf261494c5e47b51e1672120eb9280a0d1090c56094781fc9439c9a848280fe4a099edc0f8f73ef2501287514d3d2925211d190539e94928e8c828c930b431b93f36f065f08012875135210539e9c9a8c829cf4a4641474435a183c09441ee8c3908c8294433f02921335012e1001002502d325012b84014a6271e88f78401400986d6460d261612020210e874169928095c200a53218bcdd823a8a6a4a0) else (if i < 173 then 0x9298cc0203a8a49c74347c725094160504ae4c3a8a484a98fc2b095cb00943a89290848284890b2919ed0c287cb082005010e100ca61010895b1f008012832242c744198296cba1014a63305804009404a290800878a604430380053080fc1f25d87825d8a8051840db9be01615b94908e87e98a44212ece00100250241858c864a63312897610028013090c824685a1808708064f08064f7d08c12021ce0194c202112b63e0100250128a420021e2181c002984014540a1e1f83e740a15943e0419127600987d094c660f07c0965800971600962a078e48009610225004b0f04cfb73d290d05091e16362185853c941b5d503a8a096807f25084267c280a3a else 0x12b840ea29a920aa6430096fa0250c472521190ec65e010025708298040121c2c55f7d02d325012b84124a6431b88a04b0f004b5e004b2203c727004b081128025c60265e9f1c940d02f616492b1e4c42a1c8ea29a72120a1c59e808b291a960a4c4c844a1f2590cf97513d090100abf2c03864a2980407514d413d39312d29250d0953116e1e1eff081d04e49484349898e998e7a5a427c3c2024184042004c3c861ebe043d288abf2c03864a2094c8e24aeee58021c94012e58256e0c330c969d44e4b4a46414087250e725a320a12502ccc46021c94129e103a69c9492868482968b42539285a1f1991875400872511ff8400400942eee58567e1004ae4c)))
private def t47 (i : Nat) : Nat := (if i < 178 then (if i < 176 then (if i < 175 then 0x9a9295f4568dec3a49e9a94908e9e90630729868f250c7f250143c1a89d453525047464f0b0f0592a7d2a3510101d4534f4d49474654c2418400203a8a09e9a928e8ca6917b07257d0ac983f5c20a60f08c0962a0096440096dc0097200096e40096a2078e22009610225004ba304c450599280a050782494f54094f250040095c20a25311812b84134a49a8829d44e4d4c4a4948424140409578052983c0200508d692957804ae101dae4c5d0df407298fc2b0258a8025c70025b880259e0894012e48131e6b361004891b0728b6ff26028b3349190e1662025aa009419158f262188c562781ec2004a11ef080abefa0c7610284063b7f09c8639e989492808 else 0xb27065e642586c73935313a8989a8b4563f0e865ea8065e6425827f250e9a3a22124339281c592856331c81964a054eba038a6f3c0240a1b1592c980a152d4c037840153cb0153be80659280658400e2f1f83878402a77d00cb2502a77b01cd51928964c0a9c885080250d47a9865f2623c10c4e2f2540128220c2c6404b7d004b9604c9e4d0b166a197be8025be81a142cdc7e3d068fa3330e8a44c587838b3c038b25086784085b540ac36012c88012ce0012c2044a0096f609832f9311e00a0dacb4a583310b64a05d64a028dc5e0d18263d19a94499d97838b250a6f3c1498564319518ca04b11004b24004b47004b55004b77004b08004b3204c499c9e) else (if i < 177 then 0x4023c2063180e5eaa315509c220c2e2e1ef080c4220c2d3c047a380479280478404e8c91061692580b6a425214d03377840377a384a3a6d3f88e8384a0080238120c2c05b521290a67787cc2007cc9407cd1c2d1c969c8433fc470a49258a864a0a868e369eaa0f7eaa1f9cb2e8a26eb5ad5416bd544b2f7e8e2091cbb20584004da38d3daa82bbaa86e71826d1c026c94026c200d0d4842a411a3a05b55005b52170b080f46a471a81db4701c8251ed827080cc0a088c144b98f81534701db5203ca5921c6da43250a47e51bd17ce4a2510dc1a2d19946341a2b0683422386d7072509c0518401655d3294ba7a0cd1c6103a0989287167805e64a054e440483 else 0xed5415ed483aa41d550dc049a380499287660039e3015ed483aa41b9fe14b081ca38093cc0699aa8093aa88e77f28e39251c84045dc037e48038dfc09bd5409bd4822a411550cc0a5840e51c049e604739471c84006fc58071bb8137a904548333bc4ce1000ee8e0696ba1926a405aea421976077470077080cc08077c185d3a9065482f1e8e8301dc2003be042e9d4832a417a061285a52e00b6aa25514d2f020100db8160d540aaa1f8d463980b6aa25514cdd04592804584096601d5d544aaa15a62e48b5cbc1164a01161015a62c4a2c5345cdd6100dd64a0dd68e2900d2b8e11d250942d14e71929d92829da380dbc70647a900dba908690823d1c023c9)) else (if i < 180 then (if i < 179 then 0x51c744434140a204cfc7110d0d14161119795742f47004009408e068a0b088c3411186841305044604da38a633374250238a601002502381554531cc4b4455752f47004009408e028e1b088c14209828223090616a61f2a8e8e008012811c08e00a610017ee20226dc055d17df2502aa87e024d1c024c943ae40e3e4a1b84130d1416209b9429610394711c209b8f9471c928e42022e2115d0b4f2508aa8660d1416209b8c2871b104dba077470077080cae865542f0684135dac20132ec29e4a1c8b4809899574c466e816c20010025023811c014c2002fddc044d74057db8063dc4160d54160d480aa405550fc049a3804992875fc03fe5c039e4005adc815 else 0xc4aaa0fb68e0494c7e183c20183c94183d1c4fe02804011c01036d68e258ebf865c84adc0fb68e04943b532195624685869d44c4a44424d0b489c942d14163a020110284495c811029e4a0894c7e7fbb5c204e41c74442430b09061662efa2090616963888486164738409c805082662473a38751413129110d0904a04702b90049a38671a383a53239ca14a23f23568e0284131f02804011c0508260499286253219ca9bf0813704dfa3802004a0470e3a121858e3e4a02824185a99c604009408e2283420982822309221622292446a6373951b61026e0149a9aed1b68e1ce474443424238157433cc942901368e2991c020728e0284132f2ef947014a66e8) else (if i < 181 then 0x62f45d08f13110c2d44f47004009408e0682230d08263a516c08f25034111829e8e298cd1909408e1d8114c11c0b162988cb0808cb4714587ef8406a088d1c3a45ac462e12811c531c442430b38e888682233740dc74442404009408e06841330ec14209828223351cc63a5311a07527081370a95c7802004a047023802984005fc58160c0b021f8093470093250ec60760c1c7d1c3b021b824185c64282238bf28e39251c840462c2306169e8e11810cca0c090284130906163e8b8d0826120907985f0804d070a7a3842442d5ef4701a34702d03a62746425023815fc3ae4116e014f2514cab02004a04702aa845c832dc2988f30808f3470e9a22020336d1 else 0x9d443422304a0470ecc04630210c94312992c783840120c2d441411c0b38198b080b2514c86177c20177d1c177d1c401c20050682233329e0241859a825023816782330198c080b25014f4714c8e8b81019be8e29a7291725091747114b08014589cdc9913747024a1d89804011c1d044652199980c6b470342099694c869ebb4c20530068413519989061696388848616831840a603a09e989088868223474c588f41419d98cbdd44f44404011c050446049928925321a629c708146099b8400a404e4a4c4e39283a282c464204009408e22834209a4808f4701412531ba6204011c0b182980400a104cf633ca38a68fce6d1c01002502380a104c08f25084a)))
private def t45 (i : Nat) : Nat := if i < 174 then t46 i else t47 i
private def t41 (i : Nat) : Nat := if i < 166 then t42 i else t45 i
private def t33 (i : Nat) : Nat := if i < 151 then t34 i else t41 i
private def t51 (i : Nat) : Nat := (if i < 185 then (if i < 183 then 0x60a0518260a0d0e94d257ea384a1d2514f4c494844434254c7514139e928e88868682234713ae1013af2409934739134347004009408e2282380a3f01164a0284130d0694c6e39d3ec20518008012811c08e00a610017f380081518a63f01268e01264a1da11345c59b8093470093251146ea1ba69c9f4739e51c724a39081a238e08c7066a3d40e3856cc2065fe381f4769a7204009408e04700530802d2816840b3805980fc049a3804992876903b461da10dc22390298d7250cc222352c69013305e30088e0c1f526281404da38122351d0884121f50c69243482e724470d81461005a634d3156a6ba4c203a5c20050282384630210c9405298dca2c3a890 else (if i < 184 then 0x997470040e4940d02881b0d298fd550a288d053872507479194808012811c08e00a61005aa02d407e1d555481422a8c1298bd511df9281dfa3894da38a05a380ea7810025023811c014c200aa405a70947e640c205c7d480b295cb494347428d929c84469f4ca502004a047023802984016b00b5405a802d387e5061eaae14209a8c02456ac851e77073a03be0c2f5557164a171610088ecc379281a091daa7140a0904268e2c9e1007aa2245a1f53d28847058f99af47044051840165319a5e128168c3a721afe8e1c94254c11c169d1c3a09c9a929086a99033470e9a6a0aa484a047089c82d39282d3a383a111294c8ea5850896a20aa181002892305103 else 0xca5c66cd1c398909cc4b4449bb0813704ddc804e4bbd1c0741c08012811c08e00a61005a902c187e091e96525ff8401a488c2d530940d26a6a6068d1c25224741162fed1c054c202924461e83d3008012811c490f1640dcb80d9c18d49840a3008e3406100684133f158238ca58401a282c2233f08808b080197a90b45609061669fa380a2f17fe10098242c9952e8e03474005a76bfb4701530801db9d03c421c6c413531b9768df0814b81a088d048df47084485a0d56882233a0d1c020728e29892f0815500a24ce5c4dc23368e1e822327125e4a1d44f4e49484248459dd649804052350dca381a0d04834485a990d2f8eba38222c6cec02004a29899725)) else (if i < 187 then (if i < 186 then 0x7024605c7c692230d298a4220b29a3efd3776d84097408e08ce8e0294c233a38751453d312d292521090c2c24185a99de12811c119d1c0914160a352cf4225325823815dc1fed1c5311d61028f106f5d01d34701412520c8c74d25419e4404a04702c78049a383fda381a5323976e9a625222a21e8cfcef4a1c780e99289b8469d1c5106c64e3a69e989692909cc48424e7a5a49f84049fcd82624dd1c01004702386e3a381a3f01264a0288630d1326225321a3e1d30801d32501d3470e87250477770ea28a827a1a104e0f2c123c2c441d34704bf080a490584808012811c0d08260b5bf825fc1825fd4825fc80bf7bf8a0c068e7c0b41de8a63a9b1486988 else 0x263b36195d02cf47044a62329b004011c3a8a49e94a98ea26a3a86b9281a088cbc7311d242c204dc12175813890f4701c02008e0080238965c0b3d1c531d9b0cae8965c434c059e8e33573a10893b2a5d1c0b0994c869da08d1c4aba0294c0202336068ccc6a03106cde98627250145119a82881b090500801280afd18315cd8315c88bf3d180a9b8d48e98ad230a0512c64a1cc4b424a0b010025018f720440a508d2ae80a490694c467297ed1c39a9292ce8e0380400943a8a68884b5364a048d1b471d45352514e4d4a494744434a43a346c2cc65c3a6a284a9a420400204aba28f14ca406d8c942112161a2f10c72e18075602881b0910365690caba319) else (if i < 188 then 0xc5328823815fc3350218100f34714c8608fc2008fd1c08fd1c3e4c200d04464a0a0100250238665c431801e64a01e68e298cc7cba38a7801002502ce84574634c218c00f32500f34714c560100250238665c634c218c00f32500f34714c711090c2c238079a38a6010218c00f34714c461a3846184002008e059d08ae8079a38a62329d00400940b3a115d18d30079a38a69f84a04702ce84574332e31a610c60079928079a38a6473fc080cd74712d40a67f873c20073c94073d1c39a848616481a3848192812342c453f802008e1d9b10d30167a380a344d4c4e39a98928884861602008e195d14c483928483a387e181d1c181c94181c20010047024d3784 else 0xa11d9c4292230d2181002502380a08ec343a1d079e4a298ac4612816c2048e00b6dc0b9b71c08840bdc200bdc94172c2008e059b12d30741095308ef3c1d04f4e4b4a4944434e4b080a44adaad194472b840820f04702cd8465c4b4c216e017f4715939b14c6e3a29c9a9890de1028886f550fc439928439840a2c0502502cd87574232e318c10b700bfa381a104d4c5604a04708cb885b805fd1c53208fa3510b3625a60ea24aa69ea1dc9421dc2008e059b0eae89698090a36a62327f0238166c3aba119710b700bfa38a68184a04702cd87574232e25a618c6085b805fd1c145e5c145e6c028c200b2992d1777d84015fc335001e68e2982bf8860403cd1)))
private def t52 (i : Nat) : Nat := (if i < 193 then (if i < 191 then (if i < 190 then 0x32510c75131291d0d0538684829d44d4a474e1b131c5cf4b4a44434143c3470e1a120a5a0528768633039e10039e4a2210743a0d1a460e0100470e90864684d04830b532188cd175149352d291d090539224e8e048c0b131f8ea25a523a120a8d792890db407e051c36a27514d39312d290d090548ec4460586a42eda00800539e0341a050283cf2514c7e2310ce8ea28a7a62423a1a120a11c119d1c3a084a992c02008e2981d32512db1a12eb25012875145413d2d1d110d090f3c9453008012811c117d1c53188323470341118f96a3802004a047034d459281a3d24161e7928a6231b86b440a404cac3a12058c74454ff1216a3814e03a421b074e298e1a else 0x10d0905530c4e4a00ae8e1d453514e4c4b4443424149632508c4e7e97ed1c111a81c1a12302c34ea25a7312d015d1c4da00801469d98668e04834b21a38a6273d5fa1a41bc4434243250241859c9084830b39213d1d44b48434149f7470241859990c7412d211d110927dd1c5126b666396908e8884829c84742431b470cc02bc3042211ce4142430efd1c21280efc008012811c0d0446121d0894c66273740b610247005b8c05d4d11b92870d094b0e9d04c4a474342414fa35112d109868e1d1a128900bfa38a6371d2504d474443424ca3515a8e05ee4a028446e0d394de808e05210e8d00bfa381e7928a64b118861cf08004011c117d1c5321830308030) else (if i < 192 then 0x84825023815c4024d1c53239c7447a49ba381a342c2234338c3a68e04924b2153006890b314b9dc401002502381a088c845bf8400e091e814009a98dd4f721090101c84246934714c751391d0d050926367e010025023812242d8cf0806bb9e14c221df9281dfa3802004a0470141218288130d10874122a3e6c5319a6205b6d005b08005b9805cab5677a24c201d0c861208d8981cb081348e3eac2039a9690848236268c891c204dc088841423f080e825aa180d04468e3700ae10047e101094307d1a3811c0b0c26943b210e561003851b6d14c8e2751c080040278531d86185b47072b08072b7f01c42492502ec201f29a1a040619a387514d49392d1d1 else 0x525211d0d0905019ddc019e3831475d45352504f4948474241516377d31b8040e51c530688132505010025023811c014c203f29804009408e0470053081b937102b88029cf07e019dc40d38e98cce302dce02e54c05ee1005ee4a0b96100b96aa1b8e6a129c4393ddc04a04702d08769c1cbe980d0db42a3e6c5325823815c40d0e9803cd1c53047e10047e8e288c47259194707cfd5009408e05710140a1f06874c0a36da01e64a01e68e2991ce302008e0fdee22980c9b6d0143219b9c6ed0874921050676a625048b7f0801c261aee381aed74410058454d1da20d258ea21a0a909d080a204cfd4309408e1c44154c78d840120c2d0c4758409c43a6a09e9)) else (if i < 195 then (if i < 194 then 0x703db77034a63f19a3a05b77005b6e005b08123802dcb82e9784a05710e9c808fa382a24ec546119286a98e6e72120a245a389a39e9c9a9892908886a38ea24a3a0a245a380a310d1c1a02d84002dd282e3a4a29c9a9892908e8a8684828946a23a016db4171ce4d4c444eaea28a6a624a22120a424b0688130505102666016db4016e48171f9c628f470349899b87428f47028f2501cf470241859e80802380a052990c6e0d1c26a20a105e120a147a384e99d06e016db4016c20016ce4171cc0ce10068f0b21090100470eb88033bb8c0184042251f3be987498d90264a0ae37514925211d0d090501004714c820e98400e9a389c44bcd1c01002502387494 else 0x3218dd4b411a38565c5300815bb0814d373139286218adb42b16cc5d4525143407b250e624a42020352e982b2e07b6ee1d4514c49484743414ea29a8a1a12a61ad2e0080340a1d159703db7709428bcb8a6372edfa7205b77005b1a005b08123802dae82e9c84a058e075777072fa6017f470ea28262524205184035bae81653475d047434f8f3d0207470e4a3a74d3d251d0506768e2f010e8e25a68e13ce101ce4144c7251d3a08e968e824a221b25124d2d1c663dc63d1c51c0691836d0e43ad9f84c7392d290905ec0872507498d9e264a0b1d28dbb81edbb8a601002514c2fda384b3a38224c6c1c02004a339eda1683db7714cdd020014e78090e851b7) else (if i < 196 then 0x1202dcb88ed9d002db6802dc802e23fd1c477c941d178d51e347024a219a80b72e00b74c00b6da24705cf52615ee7009be5c632e298e44a13047e8e1c8744399d349444140539e026f9c18cb855dc03cc9403cd1c5323805b5d005b97005b77005b7a005b6d123802dc782e5dbf3f45ee4a059c017f4714ca208e059c026f97017f4714c03d84003d9284cf8404cfc184645228238137cb83abbb80bfa38d2fcb8a63725a0e04011c5302850603d84003d92803da380e78400e7a38120c2ca4f54e086fa3802008e0686ee159702cf470f4a64350c39e8e1d4534f4a4753683a114d4932729c090f970f451183804011c3d10947b0d0ddc2b2e059e8e0280135 else 0xa12822184d4d17045b400459280458405cbc18960c2b47fd831e9a8823130ee4a27864891a88a48a5898513680513470a933502c6b2a2f8c942f8da04730e6101284460da39fe541a331aeed0188ac02004a0694c0519281683d30faca0c5902db4002dbf002dc1802dc7002dbb802d90802d84002dc582e21816df8016cf4016ddc016e8c016c2048e00b6fe0b8f65837e0ebf0965c05fd1c01bd1c533440b74a00b6ee00b70c00b6d000b610247005b9d05d0d6aba3896702aee183eee299ca04044e80526e61266632e0a845331093ad31d41664a025026f9714c1212482cc4a405b98005b6d005b9105c6a45118e405b97005b7e123802db902e0d141692)))
private def t50 (i : Nat) : Nat := if i < 189 then t51 i else t52 i
private def t54 (i : Nat) : Nat := (if i < 200 then (if i < 198 then 0x250238751093a8a69c888fc873b4075115152046522a3c8c15b4345d686100281288abb400a291c4686531c2046a008012811c0d0328610148a4389817610298bd0759f84002004a167e100280bb0814c2a198c454eb08004009408e06804422404c0bb08024a62b1ad46e4a146e8e008012811c0d004844809848077680077470077080c9a85e090a166b12022da0022c94022c202b0284416530da47e928f51c01002502381a0024d1c024c943b0601ff1635ae6a1d350dc049a38049928763c3741f9681ca38e4947210118e0bd7830bd735089a8460c3339681ca38e420334740eed000ee8e00ee10198e077f830cc185e01dda001dc201dfe0c330617a3 else (if i < 199 then 0x4814b9992816270980400940d01b0e1002934b1102ec945353dd44d4ea26a623c2e971c11c3a29aa476dc1ce46444341199f9ba08b080040745840a8c3a3c200d145696a3b9a8ad1c08012811c0d0028613152be64a0384405d92822534f5380404a531d449464149999998204009408e06803450582950b60064c1a6134eea0ec0008012811c0d001268e01264a1d9d0ecc06e02ec940504871b142d8cb2506d3b321902562602ec940d24173153db4053d92866534c55aa20bb08004072d84094d4212d1c53168e831151c0250238660c4a6a01761010968e2992d1f11c0d01bee10298fb7080e7a5aa2c051e462a09408e06812c1868b928687b40a647474 else 0x258128491840aa8248d1c457d1c010025023876a8164c9401dda053098040094164c9453008023876a8164c9401dda0112990c11c091c468a1a0473da03a894808012860da38a63b13164a13168e028f13a99b2496d014874b119a81002514c0200d0088c1b47007747024a63f5540ee10008144122c2d2c96f840874523c940924162e090c16223b02004a04703400a448c4412348c0bb4714c561d882c20550258e1027fe4a14911b3728063a008012811c0d00483452191294c26533e6801002502381a051408844a442701768e0693136b0c9464ed1c1b45448133150980bb470449859537140594c5eab8d0a164a7393531250d0528962e398929b9e100)) else (if i < 202 then (if i < 201 then 0x4a1c901b1524ac204401256d022f68e2520040094162c94728e2984c7a45fd1c7a4a028a330f00803402c5928e51c162da0111d265248aca4a6432944711d3470546119d90eb470633250633470633a906c92b9004c9a380206cbd1c724a088148998c854a63f10683e102ab0549859ca968568e008012811c0d0363e8e0176d02983ca13a9002004a047034012466c441a09158240b7c50a4467eda0270287133c8d2492130176d02ca6d00287135bed1c270c86407da382661eea00d0880a32502ca633105c542454619878af32501469585814851828f1b193d470af32502c26aa8101d7e4a0290235139e88849cf4442381a020fc2020fc94091c460a53 else 0x8e02e68e02e6d00a94c960d000806496252d1c0101d453524d4c45444354c869a38751352902b626010025189b91017347044a63b061e4a061e8e061ed011f64a2920d43202004a0470640b9a3832192984c1248cce4e726a322a128ada381879284b9a384b9cd05e01002502381a01902e68e02e6d01894c1e9281002502381a0724a228cc0b9a380b9b40d9da388a1715268e0893338a8b2980401a06a7d1c1d8e444722824acba382e112dd68e0583489199817347017368034ad79288e110a26d00a268e1537440594a54711a98fcd5d91a38523d2c3c7391904a2200648613209610252104f921053470149158982381a072d00176d00a814a118694c8e) else (if i < 203 then 0x8c9cded00080238448033560276102984c02004a0470340448004ec2004ed1c535142502381a0224019ab12d4009d84009da385239285238404e5325aa2eff080ea23222126058470340947409dc94532183a30803a3680c90073d0905008034013bb40a62b2920e322a7514d29192c2cea282725a524a326058080128648009dc945307804009408e0680c90013b928a69a84a047034064804b5604ee4a04eed016995b6813ca6470ec25004011c0d0044e4a044e8e29849b08049b47049b6813500200d0252014c02004a04702272514c02008e0680eb509480089c94089d1c669d48191c56265321a4a23802001004714c413a380b9b40a63bada808e104e else 0x8401d18408d43a68c868c91c526f02004a06801bf0814c526b105a38f4d41f2a4cee8e0cee4a0cef22039532a08dc051a83c107a380a418c6d61295928535928aeda387a17059687aa0bcf470ba325020f47020f2501d551a3c4d4452b250245a58d8ba325020f47020f2501d5f0aada91696363120b632f51c391292335cdc20588d1c27041e4a0bab22d5d6a398c3490594563629ac940525460a346c20f2505c42b840639a3829592836050a8a0b3354fd47052b2502c26b181005f61005f64a008023844804b5002761002768e298cd587339287413d312d15110d5123887b25087b080140a351c26260100680890009d84009da3822531590e8719093a0)))
private def t55 (i : Nat) : Nat := (if i < 208 then (if i < 206 then (if i < 205 then 0x81298124c2c65103251e9282a3c2c3c02008e1d53014309837e4a0884438da990c11c0101c8c496450d012968e1c4414240959d88fb251298911a38261939c988c828a8e0b0f29e43ea600803403b1d901206fc9405cda0090a16359928a63f29cfee4a00801283fb9280df928349a38a608e028993470fc3210592802004a04703401225037e4a0176d00486b32514c66082c947aa83d251ecc03e53ab2d46ee94037e102d3616aa0f63c1f1bd0fe101e9e6c2d91169b8f51c7b1c0f8dafcf3616c18b4d47a4a3d471ec583e35a86c205aa8088f1b2f0aaa5436102d5412a002004a0470340525317a472a07514d3d3911494cbd07b5507a4a3d8307d670df else 0x99d74232c007f2504e7b31e928f51c7b560fa2eea29a928a7a72622a0a3e79281a05cc6c4e6c6d1c4b40f9e4a00ce4a02874b1b1d44f4e4c49474645444a4b0816932501c731257a4a0782c0df928020061c9421fc944b12a60020b2500400a05258cc105928f5507a4a3da707ce7741193e8d443498584a54fa546a2dda2082c947aa83da507c8d8e43fce008e228e7262321a0a4b7a307e257a4a3d6e07c710458404fd948105928f5507b460f8a6e49c59a84947d541ab31f0148919a93f65004164a3d251ecf03e1fa73040cee6008094a63a8989282bd6007cf49453be740f2d5996b400802fb250347098c9cd6ea04703400df928359928a64b025049b) else (if i < 207 then 0x1ead0f4947a8e3d6a07cd5b9fad009da38a629021c20021d1c021da0279d1c0903464a260bec200bec94398d503a8a09c868482979160751250d1e16220940d00eff16172eb402768e15a6d006823353258cd197413d2d2915110d09062c087081458739150d3a8a09c948c8a84828a8b0b0f1f97481ca4344478da38cc59773928a24b22861e8e061ed012ded00ec764010e8e010ed00a93132d0100680b40b9b400a2b4da053198fc41327960f5687a4a3d471e9003e8eeade540e8c203f1e304ea1d3504f4d464541404012052983c524d0d4100fe1000fe4a00fe8e1cd464441414429878d470d9791d0702004a0680940dfa387352d2515032c94071ea else 0x8e013b08013b47006f4700c32514c964304c41784828156d01fae7c00812c70c62c030c94532193500a21cd0c1a7eda382a4c2c240ab0800ab68135002008e06812c70c62c09dda0030c9453218d66c7df5487aea3d5a04e7351e928f51c7b240fa3e12811c04ed1c01bda0030d1c532b5d149414fc35600b3681441d18408803f4c200504b68e0d3a8a69a96928c888282844985a383c751352d0d0525183636396948aa520ea26a320b9968c1b471f882238113a38305a381a2c4c6c52059a38059b4002008e318e0227470ea29a92625a2212061a38a620889d1c09183652020631c01868e29860b25060b4700401a0645d48631c1480c34714c363f297d2)) else (if i < 210 then (if i < 209 then 0x1ec58f51c7b520f8260cb2512380378401739281c3b78135ba8135960135ab0065a380e170782787fad114985a126261944a06932b09931b564a1b2ea8068e23152f3d1c083c9407058dfe900f4247aac3d8c1ead02739b8f4947b500f95ab4531848c9b669340e197a8e10ae10068e63083d1c1b164584c22344c5414e725a2a0a6a482cf434e730802452482ccc1a2a048c2039884a8f02381a0331c258b14c8e1d9b107d3e1e900f4b07b0609ce6c3d471e8e83e83aaed1c44a1d4524f4d4946434095990e4a2eee4a168146ad8d9d62c2604a1cbe120156103d6a004009d840a64d400802fb250ea272622a221a33d84940b1547c1d44644424f40e0d025 else 0x698403233238e92725232221a8a3f3add44f4c46444346428d9b94d3470beb0816840b494028da00dddd4230146580146d001464a0146100b765832c64a046e5804a6d004a64a04a6102360c46a498caceb243840243b401a47168f33190986100c8dc22094cb0094c942b37c684428d8646100f8db6840b4942305a174d15066c8d8cb0032d1c09aec00701964a06c6120b8c07851eaa0f4947b540f8ea292826a4a220a82411b8bc7514d49453d2d29251d1909057a8e3daf07c262c832c9448e06c6580b9eab0f4d87b5c0f9563471e9281359b0135ab0135d600e13dc940525463a7391d1905348dea38161928162c81bc200e1d1c032c9409aea8073d09) else (if i < 211 then 0x460f1d4514f4d562b2c16a381099607a5fad1c053cb03707814f2c014f6802132c0b03250b03471488860d024824a691bd067e581b833f2c033f6816a381e1748e75023874d45054c20152d0808c1e4502a61007a324f36804f30805456531d24d4a454153470c4279b40279a38560f0d96d00d968e0d964a2c968e2bd6d0039d781f080e9a927a726a6252222a188d0c7493d1d054c2009ecb0112d0808c1e75b42cb00dddd45a4a06eede1198db080253680ea29a927a72625a1a1a208cac7490d4d08851b524c2530804498d9591ceb6af960741311d2f9cb00dddd40dde14192d2508c6e2e0da02e0c203908e88851b1104a6d0158dd0b2dd960243840c else 0x5bb0810a0a444ea298cc29796010b9602978402979283a5a7803bb4003b8405e0100da6100da64a0da6d003ce5808be4a109eea109f222593e1e72c01e76801e72501e708009b08074b75074b910ac3692b9088848616533a385c9ba83e103da02115368e02eda0589da0299d1c2e4dd41f04714282211028fca60f5da00f5d1c3a4a088b60e280684135c0c9402ed1c563cd0331a558b0b2c0b0b0807474f00776800774700770800bb250bccafa78a545ad01193e747921428a60f5da00f5d1c0f5c2009061725577b405778401a2f4ace8f0a1585c29bffa38b51c084cb009eda00b2cb05f8cb0668cb0230798df470ea27a6a19fb40165960d9b928d2db4)))
private def t53 (i : Nat) : Nat := if i < 204 then t54 i else t55 i
private def t49 (i : Nat) : Nat := if i < 197 then t50 i else t53 i
private def t58 (i : Nat) : Nat := (if i < 215 then (if i < 213 then 0xd380bbe480bbe144f19a56077680077470077080cc90645032ea1985004011c0d029210a09d450a298bc02005832ce9c2850eb78c1abf47029f47029f25029f0801ca60d6cb00d6d1c0d6c940d6c200100250160a4850a29972f2c00402e38402e39282e3a38683928b1da3802008e2992c564ec28013658028d1b432ebe4a05968e029aff2c19574718e72c13c8e638c2009212622165a387492115110d08266ffba80f3840422b238c40958883ce5803ce4a0a5e581ac65820809b4717632c0dc9f562e1da02e1c20026d1c0504830b37ec50079da0026c202b1b81603a1b403a19283a18400f384004d9280a052ece100b8bd3910bd37500400940d019140 else (if i < 214 then 0x716840b6282325d786e4e36804e34704e30804e38a01d259504da28412f892c01002502381a005824e08d184648218e78300e7830dda030dc9408e18965808941319245f141f8ac40dce8465452419ce8e18aed0298014909a62f401b8ad25a5410fc942dce443b4f468043f080b73750ed3b21f96046545240f2e580f2ed00f2e4a068043f25043f081c840e51c222811850cd31920510260a4cacec56a3a29c2920db30819ff0808c90191840191a38191b400b072d039471c928e420232a111408c28661f496d0816928b51c5ad002c1cb40e51c724a390808ca846482228119108ba8461433119cb40e51c7210114e08c9046141b8c201b8d1c1b8da00bb else 0x187014da58b4205a4a2d471160b6282307579b79774201bb080440098c869c7e4c00af082d0816b40b6282313408012811c0d019840040235960a6340c940b9c94531ff6ae02510772c03034703036810c02bc2002b8d8b51c5ad02d8a08c370b0410c205081d444434242381a03a8a696a991c02004a0681ca38a6015c6c5a8e2d8a08d099df84002b8d886c08dc205080b9e1008853b4b008012811c0d01694d095a5a102d4716c5046334240ae10049123190d50fc6c330c2054cc34230f8360407619601e1a386a5a102d8a08c961100263a1adba3d8403200ad4425526479d8a84a93f140997e1bb08004011c0d02980400940d003761006be4a2983c34)) else (if i < 217 then (if i < 216 then 0x513d350d0543148536da2d0816928b51c4582d8a08c9788da40b4945a8e22c16c504648b2cc340101d04e48464341416003b8402d9a380618a0a614cb2d9201d72c1b0b2e0e7a329878c8501bb0b4205a4a2d471160b628230cd58ba07f25007f47007f2c007f14029b5416a38b628231d4504f46454e5242220a73d195b242d081160b628231b85207f2c16a3832f840a4baf832fc501e14b31d600101482480d8b94473fb602a08cd2c0940906166a020512991232c16a3802004a03764a1c94c1e0100470340dd928165a3892142c2408d88d6a643149441a08cd2c9a214d043c325074429808012811c0d22f61a026da05d1d1c579c500715fe4a298dc50 else 0xe9a827a5a523a322a0a0a510b068e01004700c32c14c0a413fde502d0471cc283a9b6857da38061960a647198ea25a320a317960020728e03768e298fc11c0c4cb03f010e4a010e8e010e58047062f470e72320a12d9c74644455b48ae0801039850e40dda382a2bed1c531f8cced9898789cfbc014dc20b4205a4a2d4716b408b05b14119d373b0d1a4f2c029b0d19972c18eb920ac32518ef8c01cdc7a382c3a382c39282c3840820210a76709928ccd8407e5a100a8d3b2b0d1c1b059b2ac1b02007ec945b242d2508c03f96072921090558ba29e9a8e8aad0816c5046548f03f65804703400e38400e39280dd92857f92813f960a64b2fc250ea27a6a3a7) else (if i < 218 then 0x140f814691989cc454c458d9f83f1c7f88fa90b43c5aec2d2516a38b5a04582d8a08ced7a022d0407b08007b6804b72504b78a05c12482d445cf680e825a5318470b7775027b68006f2c14c96373ac50e58050e8e21807b08007b47007ba1004011c1d4dd05306068e20f0345899e9e965808867b07008023862096c75374009b7402cb6814c86370d534f9346a28e5cd831792875145351d19090548cc9439a968e8c8298261e01002514c520a114d4407b47007b1a10e37404b76d04b78a05c222c2cc53a002005816eeea18809b2c02438580de58298dc7e0f98ec3c5ada2d0816928b51c5ad02d8a08cf1d87be0751413d3929162cff3740087080087470 else 0x9408e2574006f470e076d07f32c029f47029f25029f0801ca64b0250e7b1e00ab0800ab2500ab6800ab2c0e3a2a1a71d150d110a36920d1a8a76004011b92811bb4011b960868511d06d01485c0a3c4d4434691a8997401bb92006f2514c1a00581978027b08027b2500732c009768006f4700c32514c96430dc08023865e04ae808be8e00de8e01864a2986b08f52168d0b5b40a6c6c5a102d2516a38b5a04582d8a08c3d11b84011b9608fc04a00ded02985cf2c023805992805996071909398948a82b14f2204f64a00ded001868e298fc963fbc0cb03fbcfc121da00c0cb001bd1c38ecb0080da00701665804892b1f01668e01665801665812a6f012a7)))
private def t59 (i : Nat) : Nat := (if i < 223 then (if i < 221 then (if i < 220 then 0xa05aec256d006f2514c65d0025d1c01bc94531c06100470cba0037928a65b242d0816b408b05b141186b0caf091840091a38091b40b46839e9c9a948c8a888680de4a34264a0382c32482c54241239216ba0793ab8b4204582d8a08c02022f01d44e4c474254c1cbba01cb96091c58fc943a6a08d96ba0b6485a8e2d8a08ca52e4d1146a2b6485a102d6816c504601011780cba0a60e6de00e6d1c0e6c203a8a6a09c9a948c8f530b0246f02d7416c90b4205ad02d8a08c2643c0287cb0804c6a1ad8400a0cac74f4047a3812046cec6608e11780cba013d840037928a65a1e2d7416c90b4205a8e2d681160b6282307e39f20401ad9605b39285b3a380ddc90 else 0x2bba802b9b002bc101b0015cd846c298d31b03939281604a047024715a3614cd819a007d8402682cea0883a356dcb04f06bed806bed006be8e06be4a2c8ed032f66c038da3603419603419283418402a150146100980a36c0bceba6274c41936daf0d04572c045747045725045708196b420c4f37149002004a047016045b0425800de1005d68e05e68e3156100684330906166e0bcd1c0bac945ae80e8dcb5b4301d1c0b9c942e3df0032c9407171ef81994c7f560d9518a60aa2d0ba383e58408203a8a29a96948c88981675139312d293c2cd8f9207f32c01c14f8401e0b0ded7c168d8b4fc5aea2d6d029b2616840b4945ad022c16c50462687fc2007fd) else (if i < 222 then 0x22da3822db60a6474542502387514d153a688a0fed80a8fc489928489a38a14091c4649d8b8f7b4714287513d354d206626858918163b0b323cad0d0b457840a1022bdb004a0470bf36c0d676c14c9608e06814c2fb840a1017dcb017ddb004a04703400b0052991d0922246c2470b84a70c205081386d8008012811c05806c1a572c009b680bf36c0349058c853b531ba1216002008e0680cf76c14d050a4e4c20111e262a185bac08012811c0d0333ed8011e1001368e2dfe4a30ae100b814a636b34249be1009bed0008012811c0d002c036026f9b026fba892054c200f3ac2c158708079f080cc6da62348c0ae1000ae8e00aed0008012811c0d002c0360 else 0x8e0680146099e99f6d82981280200d81d4534e4b4746454254c30b96030bb607c596030bb608bb8407512d211501002501601b0530980401a005806c04412532183604f1b604f1a3802004a04703403c19600479281a4a8c242a531780bb47031b6c014971a38503840503ba82e75d16c2001002502381a005806c07832c008f25024a61b0636d806368e28aef2008012811c0d006c07832c008f25008f2502176c08c824c4c64b79a38160d1e46051b401653199e608f080040441840441b40a283a884861609408e02c03600478406c5928a64b46447034022da3822db60a6176c20176d1c176da050a0080360a601006c14c09408e0680360403928c4bb60)) else (if i < 225 then (if i < 224 then 0xa0c8b4a63f04864a04868e1ce4854c08a38400200d0108f4a69b9b008012811c0b1c9439e88a9a620400940b1c94530486d800802381a00b1c94023cb00b1da057ec94150e4e4a178449ada9a570d3109408e17eed81066d810665829a1e2381a03a8a09e96908e8c84a983a70814381d39601d3b6002ba3882f84002008e02c07ff6c14d132604a04703400b0311a263ffb60a6470080340a6186d1c186cb0186db001004703400b00d802947b5321a1e2470813c87452d21150d05028547e4ccc2001002502381a005806c008f47104a61b048ed8048ed013970e008012811c05806c008f470bf76c0544918e4e4a2def12059441af9280e531ba521600200 else 0x45840751cc8445c3876224c2008e02c0360081928081a38a61319fed82980e221a0e01002502381b0040c20040c94040d1c040db0534c42502380b00d802061002064a02068e0206d80206d80146d80146d00146100594c9687bc2c20090616a2a208e011ed802f6d82982381a0023db005ed1c05edb0532181cb0801cb4701cb6814c0a740928863a2f18402f1a382f1c486e409c2001002502381b0023db005ed1c0d2985c0200d81d453504e4c4b48474354c467b6002ba384678400200d006c017b47017b68017b6c0c4a6134ec396d802502381a00d8011ed802f68e02f6d002f6d806c008f6c14ca64744c2502382a1e6d44e9a42841b600200d0058e4) else (if i < 226 then 0xac2004a02c0360a6373ad3561000ce6c2360e9a823a2a1319b93612811c53189e2e1008851b4318874e10074e5802502381a00582991c22204c74342470802476c0dc0339b002b84002bb4002bc204e8285811ae1011aed80470340a64700ae1000af04138746a590a6ce1013de1013deea0981f708004011c0d002f6d82981287211d3908a849d4424ea272423a22123a43048e8e00ae1000ae6c138cc6d335b40335840335c880e84d242a6149893411adb00101bde10100e4a16de1029115cb250bc9621ac9421acb053008d64a08d6582993cd8ba38d63928351a38b0b8180e038100506100506d02890103470147539600a1504863605806c01032514c4 else 0x89f0c2ddc39389a4a8d4407b25007b6c1447513d312d1d05110e16860f0250f9b47091f68091f0812380a088c5c7513d2d211d190d09058c2436c0040c1dcc00fba38163b4004bb60a6431b84b31704db82005708005747005768136002bca04e17ec4ccc0101d36241ce48455440b0040d1c530981600fb928081a38081b60037b60a64b09664e2e09b66c00ae1000ae8e00aed026c00577909c673cd9580fb8400200a0c200a0da04b00ce9a00ceea00ae1000aed000af18139d6e9f080ef76c01cb0801cb4701cb6811c033c20033a680339b002b84002bb4002bc504e4d872db004a20e6d804864a04868e1d44846444250c0339b002bb4002bc284e84a6)))
private def t57 (i : Nat) : Nat := if i < 219 then t58 i else t59 i
private def t61 (i : Nat) : Nat := (if i < 231 then (if i < 229 then (if i < 228 then 0x5b784002bc2092350e90130f1781c0cdb6002b8b002b89026dba802b84002bb409b0015e1c270943eed80506d81e467c09b69a00ae1000ae8e00aed026c00578909c7dc17b38c198b0477a38477b600a028d352a7d2a351010068005784010325017b4709c5e5c3e10030c94531f80ab2500ab4700ab6c004009407dcb0030c945341408012811c322e01568e00af081cf454bc061928a679b908a828080ea29a724a2aa6015da0425c2007dcb039e9a8280af0800ae1000af36138d63c6d0fb9600200a0da0072cb0091e360a0a3c6c442836c01f72c010325010347009768006f4700c32514c96407cd4015c5c015e10015c20015d1c015da04d800af2a13 else 0xe4a0f4e580ed62401968e0196100ef606038620574704371804374d0057080acf0803634708c3e4d8b0c2041010811b3d015c200514863e0b0c45e64a04fe10086e30238b9b08183f2507a72c04ef1802f3080b9b2502e72500cb6c00cb0801c6119608618bb0b82c30816c76c0057080849a58f80570800570309c52184091c1704fe4a05d6100196100ef60603827f0802449d86568e3b24d027f0802eb250843a5a38fc27b928407a38161b608202d10c61a4d6c057080acf0803634708c3e0b26c0ae2400ae2e26c00570309c1b1840065a3827b928407a383c3b60065b600e0bcc203516f64a482d0c161b60161a388200b0d84c31705c20ac584035184) else (if i < 230 then 0x1203ed3403ec941328e0b03734718432d01db4d01c5bac18402238406e0bd31395606708006770006755006753004009408e0680160033ba8033858033c10033a8899c107db0107da02a7d342c1d44107c200f28cab69a0ab6d00ab68e0d269a0599fb6f6c1afb2c1a0b2513c2a08cc0fb4d00fb2c00fb2500fb0801a34d04d0599c0dcdb00dcd1c0dcc945d2c2c076d340705c88f6b466d9f341a19ecf413582c0cef681b2b2c1a3b4d04472504476804472c00a34d0cc051a68051b400519280518401675d31580c41b2d960b03a3861196052184006584013f84027b9288480bac2010dc605042393c1e01bc200e1d1c1e1db0032db0032c201dec0c0705c else 0x449cf0809cf1f06c3f4ed8404ed92802004a04703400b0022c94530f99228f4d028f4709d364004009408e02c008b2507a36c07a34d041f6c0a9f4d0b0768041f0803c2ada68b77b4016250cf6a659b70116100080887080887681288447b604478400a404c4c0940580116100b6e4a0b6e8e0b6e582992ca711c0b7d345320368e00802df6814c3a088d44e7a221209408e05be8e05bed005bed805be9a2991ca309435bdb0530284135117bcb017bdb017bd343d1b368e2d82eda04cbc2001002502381a005804d008f4714c3f360100250238134023d1c2fbdb02fbd341106160a5305db831f08031f59031f1f004009408e068016018f85818f96818fa88)) else (if i < 233 then (if i < 232 then 0x36800a32500a30802ca64b2a44702e34702e34d14c245a38a143a89c90a07e100080128045960a61b11a69a11a6100b8c61703b2c0e423273121211e561e82c0de6804a047008b2c02e34702e36802e36c02e34d0843a59536a675c743c470040459960459b6011c113db01d1ab69a2992c877a3890c491c940100250340045b400a530d8ea272423a1291ba687223008012811c09a2486860e90f4c2e43a60db048fe400100680268045b40227960227b603a1508869d40dcdb00dcd1c5d3d0c070c892b75d31f90e12841bb6041b960a608e0b46d82985f32c05f36c05f34d0ea2621238582502383d1a682d1a682d1b60a6473841368e051e9a1d3504c454 else 0xd88019da049a00ceb21582edc5bc57958134010030e10030ed0258e37400067080067290067530ac51759a007514139466c07f440067080067280067510ac0945dbda05302502388651ec0670800672d0ac5bd29a684d78404d78f8261f89a1084134d019c20019c94019c2c2b05db9124d36004d36104d30804d35501c53a104b4277135891009a008018708018725018768143804da6844fb600a227c94250f8ea28a44db600b0053c945311361002c011f25011f47011f2c034a617112ea828930b010068026808fa3808fb4008fa682a530781874d01876c01281a005804d011f25011f47011f68011f2c011f4d011f4d079b43079b8700a34d00a32c00a) else (if i < 234 then 0x1000801281b009a00de4a2984c1343aac74019d00019ca4019c20019da0019d1849a00ceea158771c890c38408e0061d34061db002cda002cdb03a89a8e849ce4c411f25011f4700736c006f6800c34714c7e4b1c51fe8e04814b131a9e26d009168e1cd434342b5a38fc71033968033b48033b880339c0033a18564084a105e58105ed8298ae6632d0067080067681268033b80561f81ec9401ed1c01ed346ddd0401ed3418fd9418fc20499c7c18fd900f197e980080c444bac06221078eaf5c026808fa3808fb4004bb60037960a64b19768a0080238a62124164a4c1b600200d804d008b68044f2c044f6c004f4d00976c006f2c14c7e198c2c019c20019 else 0x7513939c9084d0bb32005b34705b36c14c1d96075c20075c94075d1c075cb0075c6401002502381a004017664003ae1c012e400ede8e0d2ed80346400583a09720006f4d14c561981fc2001fc9401fd1c01fcb001fc3801002502381a009a020007f28007f2f0740a7900dbda780a7a380a7928109b38d55b782e2f825c801dbd1c1a5db0611cbc068c800b14412e4000de9a298bc0615830d34383c6c387c80019ce0019cb4198ca0019c20019d98019ce4019dcc49a00cea81586e238134429a012e8e2990e1234701232c047b6e047b29047b40047b8207c1cba681cbb401cb8400c3960033948033840934019e142b20cb8c4989a88287365a00ced00736)))
private def t62 (i : Nat) : Nat := (if i < 239 then (if i < 237 then (if i < 236 then 0x2008a32c0e823a45184002008e06803600e3a380e3b4004b900a61303f64003f6d81d8f4404703401b0040038e8e038ed0038ed8012e4000de9a2992c71094127c20450008023804d9602c7900a63a89490924e10124e4a00801281b0587c2003ec94232986c24fa6824fb6002008e06c02682c79602c7900020557d1c5add1c4b012e402990c5f11c0102885d72c05d76c05d74d02381b01eedb020ad3420adb05325834030fb6030f96030fb4002004a06c0c532014c76261c94261d1c01002502381a00d80f76d8012e402988c257900257b60257960257bd0927c680200d006c02683ddb601a04502980972006976c184b8802c5104b900a63f1444d0040 else 0x41700e62a009e40012e9a00ded8298cc062e830db0385cdc01fc5451ac3801fc2001fc9401fcb001fd7c44000fe701783a0ab4700ab6c0ea27a6aa2424000e6582992c0fd9287513522ad3422ac94090a163607ec8007edb0040038e8e212000732c006f4700c32514c96430ae1162a00fe1000fe4a00fe8e00fe5800fe9600fe5e1786716f15007f25007f47007f2c007f48110003f9405e14e46d0801004802b390d0581ae6d8298e436003f84003f96003f8a003f8705e4b07462e5c062e58062e8e062e4a062e10062e320384f1489b4516296140084c628cfc01003f64a1d14d474ecb25004011c0d8038ed0012e4000de9a2988c1a0040038ed82981fb) else (if i < 238 then 0xe2a060e9a060ed8060e58060ed000803400b00d804d00a83e9a680398a802790004ba68a64317c4706232c06236806234700400940400f6e4000ded8298ec1898a831b92831ba3831bb4002004a04701603db900027900a62706262a0626d806265806268e24b6c600801601b00400f6e4000e62a009e4000ded8298fc5d1b004a0c262a0c269a0c26d80080360134040009e40012e9a00ded8298a30c103840103928103a38103b40103b60103a6802004a0470340134040015004f2000974d006f6c14c5e29821c20021c94021d1c021da0021cb0021db0021d3401002502381a00d804d010005410ec8010ed3410edb0630dfc614db05d5cd010ec2010ec9 else 0x6801601340400150aa6803996004bb40037a38061928a628c311e31646010e4a010e8e010ed0010e58010ed821500872e0cc27ce9a5009417fdb017fd3417fc54021c94021d1c021da0021db0021ca03321828b4d028b6c028b68028b47028b25028b08028b2901c0d84c4662741470a5c4fa25010300b0123c2045e23405e70805e74705e768004011c0d800e62a00ded82988c471840471a380200d002008036c007315004f20006f6c14c3e34923d04123d34123d48415e7c08e0680360080200db001cc54013c8001bdb053238be1280200d80fa69a009e40298307081170a205104696128c20128c94128d1c128da0010068036002790004ba68a627060)) else (if i < 241 then (if i < 240 then 0x6f2c14c2e98402e99282e9b4011c09a02e007320006f2c14c4608ec5408ec8008ed3408edb03b7e0404a047026808005c152e00732000976c006f2c14c963381002502380b00d802e0a970039900027a68a62f81002e0a970a60a1cb80a1cd40a1db00a1cb00a1d1c01004701601b005c152e007320004f4d14c178601ec2001ec9401ed1c01eda001edb001ed3401ec2c01002502380b00d804d01000b82a5c00e640009e9a012ed800de58298dc061f830cb03c7c44021c20021d1c021da0021cb0021db0021d34021cbc3308c2500400802a9a00de8e2980ab0810872300ab6800ab2c00ab6c00ab7900ab1500401a009a020009768006f4714c5384c0100 else 0x807c5307262a07264007269a0726d80726581dde92047016008002a02e00f8039b60037b40a64b15c0802381a00d8015017007c013cb05314c1664a01668e0166ba0166580166d801664001662a01665c00803400b00d802000a80b803e00e6d8009e5800ded0298fc061381ec2801ec2001ec9401eda001edb001ed3401ecac01eccc370bc0f61000f68e00f6d000f6d800f69a00f63e22e007b2f0dc170200d002e0aa68a602ad1c02acb002adb002acd802aca40906c65a11d8a811d90011db6013404002e0aa6804bb40037a38a64b00f61000f64a00f68e00f6d000f6d800f69a22e007b0b0dc0d860ac0c22d10b89e053825e118082808ec2045e04700) else (if i < 242 then 0x1232c01230f01234d01231d01232e01231f012811c0d006c026808002a02e00f8008025d1c01bc94532380c0906192802032dcec08e04d010005405c012e8e0fd6762980700882844621910b087851e28611108a8404025004011c0d002000a80b803e00de8e2980ab0800ab2500ab4700ab6800ab2c00ab6c00ab2700ab1500ab2800ab06004011c0d002c026808002a02e00f804c025da001bd1c532180c05061a3870d8608d9898059928059b90059960059b600599000598a80599587e0cb07c0408e0166d00166580166d80166521f84e2032e02031502036c02032c02033a02034702032502032901c0384c42824013b09a84fc23c118811c010008023 else 0x40020210988b842a22010c083441223210e081c00005ceb6070ef60f4f620f0e9c0ed60601969a086e7e01965801968e01964a2c160a0380c061840804418217107086c42422612b08844202000d1b05019b08019b25019b68019b2c019b6c019b4d019b20019b15019b1f019b13012811c0d002c0360134040015017007c0260020020a64b018022331f02334302334d02335702332c02336802330802330601c0380441621112208f84f828311e889040803fe1003fed003fe5803fe3403fe9a03fe4003fe3e0470340134040015017007c025d1c01bc94532181a123080123470123680)))
private def t60 (i : Nat) : Nat := if i < 235 then t61 i else t62 i
private def t56 (i : Nat) : Nat := if i < 227 then t57 i else t60 i
private def t48 (i : Nat) : Nat := if i < 212 then t49 i else t56 i
private def t32 (i : Nat) : Nat := if i < 182 then t33 i else t48 i
private def t0 (i : Nat) : Nat := if i < 121 then t1 i else t32 i
private def w4 (i : Nat) : Nat := (if i < 3 then (if i < 1 then 0x846549bdcd62d4941cc520c410254b635cf84653a20e629062082939460f7358b5240110c8531d0008864298e84a96c6b9f49ca3052d8d73e1194e8941cc520c410212a5b1ae7c2329d0e629062081ae7c2329d18b52507314831040b635cf84653a2928398a4188203a12a5b1ae7c2329d0c520c41031ae7c2329d16a4a0e629062082329d20f7358b525073148310413a4a307b9ac5a928398a4188207c2329d1cd62d4941cc520c41042329d1ee6b16a4a0e629062082939460f7358b52507314831040008864298e84a96c6b9f08ca74 else (if i < 2 then 0xa4e5183dcd60022190a63a12a5d2728c1ee00443214c74254b6340110c8531d09552728c1ee6b16531d0952d8d73e1194e841882010c8531d0952d8d73e1194e8103e119526e6b16a4a0e629062082939460f7358b00443214c7425549ca307b9ac5a928398a400443a4e5183dcd62d4941cc520c400d2728c1ee6b16a4a0e600443216939460f7358b50022190a63a12008864298e84a96c6ba939460f214c74254b635cf84653a0c41052728c1ee6b16a4a0e628022192939460f7358b5250008864298e008864298e84a9749ca307b9ac else 0x635d49ca307ad4941cc520c4100022190a6a4e5183dcd62d4941dae7c2939458b5250731483104149ca3000443214c74254b635cf3a12a5b1ae7c232a4cc520c410527288022190a63a12a5b1ae7c1ae7d2728c18b5250731483104000d2728c1ee6b16a4a0e6290623a12a5b1ae7d2728c0c520c4100022190a63d2728c1ee6b16a4a064298e84a96c6b9f08ca741040008864298e84a96ca4e5183dcd00443214c7452728c1ee6b16a48022190a63a1349ca307b9ac5aa939460f7340110c8531d0952d8c6b9f49ca305a928398a418820)) else (if i < 4 then 0x52d949ca307b9a941cc520c41000221d2728c1ee6b16a4a0e629064298e84a96c6b9f08ca740881183dcd62d4941cc0088642ca74425549ca307b9ac59cc520c41031ae7c2939456a4a0e6290620812a5b2939460f7350731483104084a9749ca307b9ac398a4188204a9749ca307b9ac41cc520c41031ae7c232a4d6a4a0e6290620816c6b9f08ca935250731483104074254b635cf85272898a41882083dcd64653a2d4941cc520c41002939460f7358b52507314831050952d8d73e9394607314831040110c8531d0952d8d73e1194e80 else (if i < 5 then 0x190a63a12a5b1ae7c2329d0400ca307b9ac5a92800443214c79d2307b9b29d18b5250731483104084a96c6b9f08ca93398a4188203a12aa4e5183dcd62cc520c41018e84a96c6b9f08ca7418820292307b9ac94e8b5250731483104149c80110c8531d0952d8d73e119460f7358b00443214c742553a254b635cf852728a0e6290620810952d8d73e149ca27314831040b635d49ca307a928398a4188205b1ae7d2728c14941cc520c410254b635cfa4e51820e6290620808531d0952d8d73e1195263104128c1ee6b16a00443214c742674 else 0x9460f7358b5250730022190b3a460f7358b50022190a63a1329d1f49ca307358b52507314831040f7358b5250008864298f08ca74552728c1ee6b16941cc520c410212a5b2939460f734e629062080e84a96c6ba939460f3148310404298e84a96c6ba939460f1882052d8d752728c1e941cc520c410296c6b9f0a4e514a0e6290620814b635cf846549a507314831040008a939460f7358b525073148300443252728c1ee6b16a4a0e628022190a63a12a5d272635cf844e84d2728c1ee6b16a3148310404298e84a96c6b9f08ca7418801)))
private def w5 (i : Nat) : Nat := (if i < 9 then (if i < 7 then 0x8864298f49ca307b9ac5a92800443214c7452728c1ee6b16a4820f7358b526329d107314831040ba4e5183dcd62928398a418820298e84a96c6b9f08ca7420022194c74254b635cf84653a082020c8531d0952d8d73e939460310403a4e5183dcd62d4941cc520820a4e5183dcd62d4008864298e94526008864298e84a96c6b9f08c9349ca307b9ac5a907314831040008864298e84a96c6b9f08ca934254b635d49ca3079cc520c4100c8531d0952d8d73e1194e801069352507314831040b635cf846528c1ee6b16a4a0e62900110e74 else (if i < 8 then 0xa4e3200443214c74254b635cf8526b52507314831040c6b9f08c822190a63a1349ca307b9ac5a80008864298f49ca284a96c6b9f000443214c7a212a5b1ae7c2329a12a5b1ae7c2329d0e6290620050900443214c7a4e5183dcd62d474254ba4e5183dcd618a418820298e84a96c6b9f08ca741900110a939460f7358b5250731483082939460f7356c00443214c7425549ca307b8a41882031d0952d8da4e5129062080c74254b635cf852724a0e6290620814b635cf8465183dcd60022190a63a12a5ce9183dcd62d4941cc50044324a74 else 0xa4e4520c41018e84a96c6b9f08d26d62d4941cc520c41039f08ca9341cc520c410254b635cf846549825183dcd62d4941cc520c419ca307d1cd62d4941cc520c41041ee6b16a4a2329d0e6290620820f7358b5250008864298f194e88a4e5183dcd62d49398a41882000443214d43a12a5b1ae7c23298022190a63a12a5d2728b1ae7c0f49ca307b9ac5a9283148310404a4e5183dcd62d4941cc5188200212a5b1ae7c2329d0e6290620d2728c1ee6b0e6290620810952e939460f731a008864298e84a9749ca2083dcd62d4941cc520c41)) else (if i < 11 then (if i < 10 then 0xa0022190a63a12a5b1ae7c2329ca307b9ac5a92008864298e89d2307b9ac5a92800443214c794e8ca4e5183dcd5a928398a418820635cf84653a2d4941cc0088642a54b635cf84653a0107314831040110c8531d09552728ad8d73e084aa939460b635cf398a4188204254b652726b9f089cc520c410212a5b1ae7c2329d0e62900110c80088749ca307b9ac5a928398a2190a63a1200d2728c1ee6b16aa4e5183dcd62d4941cc008865252728c1ee6b16008864298e8526939460f72507314831040a5b1b49ca2941cc520c410296c6b9f0 else 0x4a96c6b9f08ca9341cc520c4100022190a63d2728c1ee6a12a5b10952e939422c6b9e731483104084a96c6b9f49ca11398a4188203a12a5d272635cf844c520c41018e84a96c6b9f08ca7408864280c74254b635cf84653a00a41882531d0952d8d73e1194e81010620254b635cf84653a20e6290620d2728c1ee6b16a41cc520c41026939460f7358b0804322928394d49ca307b9a418820298ec5a928a4e5183dca4a0e6290620816c6d2728c1ee0358b525073148310693945ac5a928398a41882073e149a507314831040a5b1ae7c232) else (if i < 12 then 0xa4e474254b8c1ee6b0c520c410526731483104084a96c6b9f08ca9329062080c74254b635cf84653a0022190a63a12a5b1ae7c2329ca307b9ac5d14941cc520c4104a7400443214c74254b635cf846307b9ac5a928398a4188329d01183dcd62c0110c8531d0954a748c1ee6b14b00443214c742653a4293945ee6b16a4a0e6290620820f7358b8ca745250731483104107b9ac5a928398a0088648ca7483dcd62d4941cc0088642c653a41ee6b16a48022190a63a2329d20f7358b50022190a63a13194e81052728c1ee6b16a4a0e629062 else 0x41cc5252728c1ee6b16a4802219e939460f7350952d8629062080e84a96ca4e4d73e1131483104074254b635cfa4e50898a41882031d0952d8d73e1194e8008864294c74254b635cf84653a00831044321401a4e5183dcd62d4941cd49ca307b9ac5a90900443214c7a4e5183dcd6296008864298e84d2728c1ee6a507314831040a5b2939460f7340c5a928398a4188349ca3062d4941cc520c41035cfa4e5181cc520c410212a5b1ae7d2728c0831040531d0952d8d73e939458b52507314831040d73e149ca28398a4188204a96c6b9f0)))
private def w3 (i : Nat) : Nat := if i < 6 then w4 i else w5 i
private def w7 (i : Nat) : Nat := (if i < 16 then (if i < 14 then 0x652728b5cf82d4941cc520c41031ae7c16a4a2329d0e6290620814b635cf84653a0443214c74240a4a0e629062a4e5183dcd62c014aa939460f7356c41cc520c410254ba4e51635cf820e6290620812a5b1ae7c2329d107314831002952d8d73e1194e8008864298e84a0e629062a4e5183dcd62d400a40110c8531d149ca307b9ac5a9149ca307b92a5b1a7314831040008864298e84aa939460b635cf426939460f7296c69cc520c410212aa4e515b1ae7c0e6290620810952d949ca2d73e0731483104084a96c6b9f08ca743980110c85 else (if i < 15 then 0xa4e5183dcd29062080c74254b652728c1ee69062080a63a12a5b2939460f7342010c8531d09531749ca307b98d08043214c74256aa4e5183dc100864298ec6ad484d27289062080a63a12a5b1ae7c2939358b50022190a63a12e7c2349c8e6290620810952d8d73e11a4e4418820298e84a96c6b9f08d272004438c1ee6b16a4a0e62929390022192307b9ac5a928398b49bdcd62d4941cc520c41042329460f7358b52507314839d02010443214149ca307b9ac5a92839a0f7358b5250731483106329d00f839ac8ca745a928398a418820 else 0x425549ca307b9ab61cc520c410212a5c2329d1ee6b0e629062080f49ca307b9ac4254b3148310407452728c1ee6a54b618a4188203a1349ca3052d8d73cc520c4101d0952e939460c6b9e629062080e84a9749ca2c6b9f031483104074254ba4e508b1ae798a4188203a12a5b293945ae7c0c520c4101d0952d8d73e1194e8418820314e848022190a6a4e5183dcd62d4531d0952d8d73e149ca2418820290620d2728c1ee6b16a480c7410749ca307b9ac5a928398a008a939460f7358b5250731062080b49ca307b9a8398a4188204a96c)) else (if i < 18 then (if i < 17 then 0x63507314831040952e939460f7316a4a0e6a4e5183dcd004432156c6b9f08ca7400443214c74254b5250d639f08ca74398a4188205a928398a41b1ae7c2329d022029749ca30635cf4a0e6290620814ba4e4c6b9f08a507314831040a4a18b6b9f08ca74398a41882052507314949ca307b9ac580221a6939460f7296c6a0e6290620812a5d2728c1ee635073148310408a4e5183dcd4a96c398a41882000443214d49c8e84a96c6b9f088022190a63d2728c1ee4254b63509a4e5183dcd6296731483104084d2728c14b635cf398a418820 else 0xa4e4100864298e84a96c6b9f18527200443214d183dcd62d4941e934254b64a307b9a7314831041498402190a63a12a5b1ae7c2519ca307b9ac5a928398a400443a4e5183dcd62d4008864298e84d25183dc520c41018e84a96c6ce9183dcd62d529d128398a4188208c1ee6b16a48022190a63a253a460f7358b4a80110c8531d129d022190a63a120a4e5183dcd62d508bdcd64a745a928398a4188207b9ac58022190a63a12a84653a358e7c2329d16a4a0e62906208001a4e5183dcd10c8531d0952d8c6ba93945f05a928398a418820) else (if i < 19 then 0xa4e5183dc520c41018ed62d49452728c1ee214c74254b6340110e939460f70022191ac5a928398b49ca307b80110c8531d096b16aa4e5182d4941cc520c41031ae7d2728c0e84bdcd62d4629062082939460418820299ee6b16a4a0f49ca2c5aa0f7340110c8531d09a4e515a928398a418820635cf8527289cc520c410212a5b1ae7c293944620808531d0952d907b9b49ca2310404298e84a96c6b9f0a4e4c5a928398a4188206b9f08d27252507314831040b635cf84693920e6290620812a5b1ae7c2349c88531d0952d8d73e1100443 else 0x20c41a4e5183dcd62d49400a6390620d2728c1ee6b16a480a63a064298e84a96c6b9f08ca6208283214c742401152728c1ee6b16a18820a4e5183dcd62d4941cc42d2728c1ee6b16a4a0e628c41012939460f7358b524e629062081149ca307b9ac5a80941cc520c41a4e5183dcd62d2a00443214c7452728c1ee6b16941cc520c4102a939460f7358b00443214ca4a0f49ca307b9ac02d4941cc520c41a4e5183dcd60022190a65a9283d2728c1ee6b00110c8531d095aa939460f735095316731483104149ca307b907314831040952d8d)))
private def w8 (i : Nat) : Nat := (if i < 23 then (if i < 21 then 0x443214c7452728c1ee4a96c68022190a63a2939452a5b1ae7c00110c8531d0952d8d73e149ca284a96c6ba93945f0398a41882041e939460f7358b5240110c8531e939460f7358b5250008864298ed73e114254b64a743148310407426939460f7358a598a4188203a12a5b1aea4e517c0c520c4101d0952d8d73e1194e8600443214e84a96c6b9f08ca74088642980731483a4e5183dcd62d494002231d0952d8d73e1194e82080a4194c74254b652728c1ee69062080a63a12a5b1ae7c2329d08310024298e84a9749ca307b9ac18820 else (if i < 22 then 0x73dac5c2329d14941cc520c41035cf84653a316a4a0e600443215ac5a92873e1194e87314831040d62d4941cc520c400b9f08ca93635cf84653a04405a928398a32316a4d2728c1ee69062080a63a16c6b9f08ca7452507314800886a5b1ae7c2329d128398a40044352d8d73e1194e8941cc50044322928398a41d2728c1ee6b1600892a5ce928c1ee6b107314831040952d8d752728be08398a4188204a96c6b9f49ca1141cc520c4100022190a6a4e5181d0952d8d73c0110c8531e939460f731a84a96008864298f49ca304254b635cf else 0x9ca307b9ac5a928398a008864a4e5183dcd62d4900443214c74525183dcd6296008864298e84ce928c1ee6ad8008864298e84aa749460f7212a5b1b3a1cc520c4104653a25073148383dcd62d41102307b9ac59483104063a12a94e9183dca4a0e6290620816c6ca74088749ca307b9ac5a928398a400443252728c1ee6b16a4a0e62820f8ca747358b5250731483104107b9ac398a4188204254b8ca7483dcd60022190a63a12a5c653a41ee69cc520c410212a5b2329d020635cf84653a2d4941cc520c4f84653a39ac5a9283980110c85)) else (if i < 25 then (if i < 24 then 0xa4e5108864298e84a96c681cf85272884063a12a5b1ae788642c2939358b4a80110c8531d0e7c2349c9ac58022190a63a12a73e11a4e4d6296008864298e84b9f08d272635cf8c16a4a0e629062082939316a4c60f7340110c8531d149c92839a307b8a41882052d8da4e4941cc0088642a96c6b9f08d27241cc520c410292b635cf846937b9ac00443214c74254b846549b58b5265183dc008864298e8a4d07314831065183dcd62d490526520c41018e84a96c9460f7367441cc520c410254b635cf846539460f7358b525073148008a83 else 0xa4e5183dc0089ac5a928398a41d2728c1ee00443214c74358b526939460c5a9ee68022190a63a1349ca3062d497b9a740022190a6a4e51820e6290620812a5b1ae7d2728c0a41882031d097b9ac5aa939460520c41018e84a96c6b9f49ca2f8316a4a0e629062081aea4e517c16a4a0e6290620818d752728b58b50022190a63a12e7c2939458b50022190a63a12d73e149ca2b52507314831040d639f0a4e5141cc0088642a54b635cf8527289d0952d8d73e000886429a93944a41882031e0f7358b525149ca2310404298f07b9ac5a928) else (if i < 26 then 0x10c800d2728c1ee6b16a4a0e62d2728c1ee6b16a4a0e62140110e939460f7358b52408398a4188349ca307b9ac5a8831040941cc5a4e5183dcd62d40088644a0e62d2728c1ee6b1605250731483106939460f7358b0044322928398b49ca307b9ac52507314831040ba4e5183dcd600225a928398a41d2728c1ee69d095316629062082939460f734831058b52507314149ca307b9a0088642998b52507a4e5183dcd00443214c762d49452728c1ee4254b6b0e629062082939460f71062080a63a1ac5a9349ca307b8831040531d0952d8d else 0x3a12a5b1ae7c2329d0c52002219d0952d8d73e1194e8310406290e84a96c6b9f08ca74080c520c4731483106939460f7358b0212a31d0952d8d73e1194e8321401114c74254b635d49ca3078404188a63a12a5b1ae7c2329d0221900052d8d73e1194e8941cc520c41214c7425549ca307b9ac58c41010a63a12a5b2939460f734620808531d0952d80088749ca307b9a4298e84a960088749ca307b9ac192939460f7358b525073082028c8531d0952d8d73e149ca201040531d0952d8d73e1194e8418822190a63a12a006939460f7358b)))
private def w6 (i : Nat) : Nat := if i < 20 then w7 i else w8 i
private def w2 (i : Nat) : Nat := if i < 13 then w3 i else w6 i
private def w11 (i : Nat) : Nat := (if i < 30 then (if i < 28 then 0x443214d49ca113a12a5b1ae78022190a6a4e4c5a9283b5cf8440110c85350e84aa728c1ee6b16008864298f49ca284a9707b9ac00443214c7a4e484a96c6b9f088022190a63a2939254b635cf8440110c8531d09a4e518296c6b9e008864298e84aa8b635cf8465300443214c74254b84653a3dcd6212a5b1aea3e1194ce6290620810952d8d73e1194e873140110c8848022190a63d26a5b1ae7c23241cd49ca307b9ac5a924280221a0e629062a4e5183dcd62d49004e8a4e5183dcd62d2a31483104074254ba4e4d639f0898a418820 else (if i < 29 then 0x5256c6b9f08ca7441cc520c41029283d2728c1ee6b166290620814941cc520d6c6b9f08ca930880a4a0e6290620816c6b9f08ca744a96c6b9f08ca7441cc0088642a507a4e5183dcd62d403148310528398a41d2728c1ee6b16a00448a4e5183dcc6a54b398a41882000443235cf84653a316a4a0e628022190a6a4e5183dcd61d0952c0110c85352728c1ee6ad87425400886429a939460f734e84a96c00443214d49ca303a12f7358b50022190a6a4e513a12a83dcd62c0110c853527289d0952e0f735800886429a93944e84a96c6b9f0 else 0x5b1ae7c2329d14940022190a63ad8d73e1194e8052507314831056c5250d73e1194e87314831040b531ae7c2329d128398a4188205a928398a41d2728c1ee6b00112d4941cc520c41635cf84653a016a4a0e6290620818d73e119526b5250008864298f08ca74635cf52e939460f731a941cc520c410296c6b9f49ca114a0e6290620814b635cf84653a250730022190aa5b1ae7c2329d12008864298e852d8d73e1194e88398a0088644a96c6b9f08ca743a120088642994b635cf84653a18e848022190aa598a4188204a0f49ca307b9ac)) else (if i < 32 then (if i < 31 then 0x7b9ac5a92884653a1cc520c4103dcd60022190a63a12a5c2329d1ee68022190a63a12a5b21194e8e6b16a4a0e6290620065183e937358b525073140110c929d1f08b58b525073148373e1195261101ac5a928398a41882e7c2329d00d62c0110c8531d09539f08ca74006939460f73582190a63a12a5b1ae7c2329d022190a63a12a5818ba4e5183dcd41cc520c410254c5a9286b9f08ca74398a41882062d4941cc520dae7c232a4c220316a4a0e62906d73e1194e811018b5250731483105ae7c2329d00c5a80110c8531d096b9f08ca74 else 0x8c1ee4a0e6290620814b63653a460f71483104063a12a5b1b29d022190a63b5cf84653a316a4a0108ca7441cc520c417b9ac5a92083dd49ca2d62d4941cc520c41041ee6b16a4a0e6290620d2728820f7358b525073148310411952707b9ac5a928398a4188018ca9383dcd62d4941cc5202329d0221c1ee6b16a49483104063a2329d20f7358b51062080a63a13194e907b9a008864298e84a96c8ca740816c6b9f08ca7452507314831040952d8d73e1194e88398a418820298e84a96c6b9f08ca621928f7358b542329d128398a418820) else (if i < 33 then 0x9460f7358731483104084a973a4a307b9ac18820214c74254b9d25183dca4a0e6290620816c6ce928c1ee4a0e6290620814b636749460f70022190a63a12a5b1b3a4a305a928398a418820635cf9d25181cc520c410212a5b1ae7ce928c0a41882031d0952d8d73e749460310404298e84a96c6b9f3a4653a2d8d73e0a4a0e629062082329d14941cc520e0f7358b0881184a747b9ac5a928398a4188208c1ee6b16a4a0e62906294e800c60f7358b51483104063a1329d2307b9ac5a80110c8531d129d13183dcd00443214c74254b64a74 else 0xa4ce6290620ca307b9ac5a9280526731483104084ca307b9ac5aa9329062080c79460f7358b5251499483104063a1328c1ee6b16aa4ca41882031d099460a5b1ae7d128398a41882052d8d73e1194e8008864298e84aa728c1ee6b173a2d8d73e1192928398a4188209d0831040531d0952d8d73e1194e8008864298e84aa5183dcd62e728c1ee6b16a4a00110c8531e929d0e84a96c6b9f0898a4188209460f7358b54e874240110c8534a307b9ac5a92740022190a69d25183dcd62d484ce8731483104128c1ee6b16a29062080c742674)))
private def w12 (i : Nat) : Nat := (if i < 37 then (if i < 35 then 0xa4e4418820298f183dcd4254b6527220c41014c74460f7254b6369391062080a63a12a5b2307b9b49bdcd62c0110c8531d0954232a4dac5a54008864298e873e119526b525079460f735800886429a935a928398b28c1ee6b064004549ad4941cc59460f7358008864a4d4944a307b9ac58022190a63d26a4a0e69460f7358b004432169352507314928c1ee6b160088749a5073165183dcd62d4008864a4d28398b28c1ee6b14b004432526941cc59460f20c410296c6ba934a0e6290620816a635cf846549a0e629062081495b1ae7c232 else (if i < 36 then 0xa4e51214c74254b635cf1882085272890620810952d8d73ca63c293944831040531e0f7358b525149ca1141cc0088642a54b635cfa4e5088022190a63a12a5b1ae7d2726b16a4a0e600443215cf846939358b524a41882031d0e7c2349c98b5251183dcd00443214c7a4e4c5a9283980110c856b9f08d27262d4929062080c7435cf846939316a00443214c7425ae7c2349c94941cd183dcd62c0110c85a4e4941cc58c1ee6b16a004432527241cc0088642a92b635cf8469391d0952d8d73e3031483104149c8a41882031e307b9ac5a928 else 0xa4e516b16a4a0f07b8a600443252728b58b52507341ee2140110e93945ac5a9283980110c8573e149ca2c5aa0f73528398a418820a4e5162d4941cc0088642b5cf852728b16a4a00110c8531dae7c2939456a4a0f07b9ac00443214d49ca2b5250008864298ec6b9f0a4e514a0e683dcd62d40088642d2728a5073140110c8a5b1ae7c293945283980110c8552d8d73e149ca28398a4188205256c6b9f0a4e512906283dcd62d4941cc00d27289483141ee6b16a080c742693944a41882031e084a96c6b9f49ca2520c41018e883dcd62d49)) else (if i < 39 then (if i < 38 then 0xa4e518212a5bdcd61cc520c41052728c1073140110c8952d8d73e93946074254b7b9ac31483104149ca30398a47b9ac188204254ba4e5181cc520c417b9ac5a928052728c0e6280221910952d8d73e939460520c4f7358b52507300349ca3029062080c77b9ac5a928a4e5181062080a63bdcd62d49452728c0831040531d0953dcd62e939460310404298e84a96f735949ca3000443214cf7358b52507a4e5180022190a63bdcd62d49452728be0731483104084a96c6ba93945f020c41014c74254b635d49ca2d62d507b928398a418820 else 0xa4e5183dc83980110c854a96c6d2728c1ee290626b16a080c7426939460f71062080a63b58b525149ca307b8620808531d0952d8da4e5183dc110dac02d4941cc5252728c1ee08864298e84a80b636939460f704406356a4a0e628c949ca307b82010c8531d0952daca4e5183dc008864298ed62d49452728c18b525073140110c8d73e939460c5a9283980110c856b9f49ca3062d4940022190a63b5cfa4e5182d497b9ac41cc520c41052728c16a4bdcd61d000886429a939460b525ee6b00110c8531d149ca3052507314831040b635cf) else (if i < 40 then 0xa4e5183dcd41cc5004432254b652728c1ee69cc520c410212a62e939460f734a41882c5a928398149ca307b9a4298e84a96c00443a4e5183dcd0886c5814941cc5252728c1ee684405b14941cc5192939460f7340110d8b52507314949ca307b98d4a0e6290620814ba4e5183dcc69062080a65a9283d2728c1ee5250d62c0110c8531e939460f729283b58b2980110c949ca307b94941cc520c416b160a4e5183dca49d0d62c0110c85352728c1ee4a0e6290620b58b502939460f7250730022190aa5b1b49ca307b907314831040a4ad8d else 0xd2728c1ee6b16a4a0e6008642d2728c1ee6b16a4a0e601483106939460f7358b524e800443214d49ca307b9ac5a92310404298e8a4e5183dcd62d41008644a0e5352728c1ee6b16a004434a0e6292939460f735874256a31483104149ca307b9ac20c41014cb52507a4e5183dcd61062080a63a12a5d2728c1ee6b022190a63a00952e939460f7358100864298e84ad549ca307b9ab60402190a63a149a4e5183dcd5b00110c8531d0a4d2728c1ee6a5073316a29062082939460f7352831d8b50022190b49ca307b9a8398a41882062d49)))
private def w10 (i : Nat) : Nat := if i < 34 then w11 i else w12 i
private def w14 (i : Nat) : Nat := (if i < 44 then (if i < 42 then 0x2140110e939460f7358b525073010952ce6290620d2728c1ee6b083298e84a96c6b9f08ca930880418a939460f73581014c74254b20c41052728c1ee6b16a4a0e6290620810952d8d73e1194ca63d06429a939460f7358b5250710403214c7452728c1ee6b16a48041190a63a1349ca307b9ac5a80208c8531d09552728c1ee6b16010464298e84a9749ca307b9ac00823214c74254b635cf84653a002219001152728c1ee6b16a4a0e628864298e84aa939460f7358b08043214c7400349ca307b9ac5a922082939460f7358b5250731483 else (if i < 43 then 0x29a939460f7358b5250708083114c7a4e5183dcd62d4941062080a63a2939460f7358b524831040531d09a4e5183dcd62d4101062298e84aa939460f7358b08083114c74254ba4e5183dcd60404188a63a12a5b2939460f7342020c4531d0952d8d752728c1e418820298e84a96008864a4e5183dcd61483a4e5183dcd62d4941cc2080a41d2728c1ee6b16a4a0e60044520e939460f7358b52500088c7290620d2728c1ee6b16031d09510a63d2728c1ee6b16a4a0620808531d0952e749460f7358310404298e84a96c6b9f49ca3018801 else 0x41cc520c41a4e5183dcd6012a5a0e6290620d2728c1ee6812a5b0f49ca307b98d4254b3148310407635cf84653a2d4940022190a63a14900443214d49ca307b9ac59d09a4dac5a9cf8464629062080e84a96c6ba8f8465331483104074254b635cf84653a18a4188013a12a5b1ae7c2329d0c50044321d0952d8d73e1194e83214c0088e84a96c6b9f08ca74188262900731483106939460f734084a96c398a418820a4e5183dcd62d48498e84a9749ca307b9ac190a1100c74254b635cf84653a1062080a0635cf84653a2d4941cc520c41)) else (if i < 46 then (if i < 45 then 0x443214cb635cf84653a292838022190a63d2728c1ee6b16a4240110c8531d8d73e1194e8b5250008864298e8a254b635cf8465300443214c7435cf84653a316a4a1ae7c2329d18b524e62906208109a4e4a5b1ae7c22731483104084aa749460f7358b398a4188204254f84653a39ac59cc520c410212a5d2726b1cf844e6290620810952e93931ae7c60731483104084a96f84653a39ac398a41882041cd49ca307b9ac5a92520c41020e6a4e5183dcd62d490044321507314949ca307b9ac580221a548398a4a4e51188204a96c6b9f0 else 0x52507a4e5183dcd62c06290620a928398a41ad8d73e1194e811014941cc520c41039f08ca745b1aa48022190a63a1ac5d2728c1ee50022190a63a1349ca307b9ac5a54b635cfa42329a0e6290620812a5b1ae7c22008864298e8a4e4941cd49ca307b9ac5a8a4188204a0e6a4e5183dcd62d40290620a50731483a4e5183dcd62d401040110d8d73e1194e8b52507314800886952d8d73e1194e88398a400443231ae7c2329d16a4a0e628022190a6a4e51829283ad8d73c0110c85352723a12a5c60f73580088642998d73e1194e8b52507) else (if i < 47 then 0x62d4941cc520dae7c2329d0201316a4a0e629062081ae7d2728c18b52507314831002d73e119526c00443214c74254b6b9f08ca745d2728c1ee6b0620808531d0952d8d73e1194e8a4a0e6280221916c6b9f08ca745250730022190ab635cf84653a1cc520c41525005a92d639f08ca7441cc520c4102d4941cc520c41052728c1ee6b14b635cf84653a250008864298ea5b1ae7c2329d0c520c410250752d8d73e1194e804a0e6290620a96c69483104063a1349ca307b94b618a4188204a0f49ca307b9aa5b043214c742401a4e5183dcd else 0x6b16a4a0f49ca307b8a6004432358b5250730022a4e5180c8573dac5a80110c8531d0973e1194e8d62d2a00443214c7439f08ca746b14b00443214c7425cf84653a00349ca307b9ac58864298e84a801a4e5183dc2190a63a12a5b1a00d27210c8531d0952d8d73e11635cf84653a2d4941cc5200221b1ae7c2329d16a4a0e6280221918d73e1194e8b5250008864298ec6b9f08ca743a12a598a418820635cf84653a1cc520c415a928031ae7c2329d0205a928398a41898b6b9f08ca7452507314831040c5a92839a939460f7348500443)))
private def w15 (i : Nat) : Nat := (if i < 51 then (if i < 49 then 0x7c2329d18b52507314837342203dcd646129d16a4a0e629062081ee6b1749ca3041cc520c410254f7358ba4e5181483104063a12a7b9ac5c2329d14941cc520c4103dcd62d498c253a20e629062081ee6b16a4a0f184a74314831040f7358b525073148384653a00227b9ac5a928398a4188349ca3003dcd61cc520c410212a5c2329d1cf84653a212a5b1a7314831040e7c2329d0c74254b634a4188206b9f08ca7462d4941cc5200221b5cf84653a316a4a0e628022191ae7c2329d00110c8531d8b5250d62e939460f72928398a418820 else (if i < 50 then 0x83dcd62d4941cc525272880221c1ee6b16a4a0e629062082939460f7358b5250418820298f194e907b9ac5a92800443214d194e8783dcd62d4920c41014c744653a41ee6b16a29062080c7426329d20f735873140110c884a97194e907b9ac20c41014c74254b8ca7483dcd41cc5004432254b64653a41ee69062080a63a12a5b2329d20f720e6290620812a5b1b194e905a928398a418820635cf8ca74082939460f7358b50864298e84c107314831040952d8d73e329d20418820298e84a96c6b9f194e8f84653a39ac5a928398a008864 else 0x8864298e84aa939460f7016c68443214c7425508ca747b80b63422190a63a12a5b1ae7c2939022110c8531d09031ae7c2329d14b088149ca307b9ac5a928398a41c2329d1ee6b16a08043214c74a21194e8f7358b08043214c7429308ca747b9a418820298ec5a92884653a2507314837b9ac5a822041eea4e51290620b58b525073020f736329d18b5250731483104107b9ac5c653a29283980110c8583dcd62d498ca7441cc0088642c1ee6b16a4a0f49ca26290620820f7358b52507a4e5100443214d07b9ac5a928398b194e8320022)) else (if i < 53 then (if i < 52 then 0x8c1ee6b16a0069390864298e84c60f73528398a41882052d929d2307b9a8398a4188205256c94e9183dcd41cc0088642a54b64a748c1ee68864298e84a96c94e810460f731b29d16a4a0e629062082307b907314831040952d8d94e9183dc83980110c854a96c6ca748a50730022190aa5b1ae7c253a450730022190a952d8d73e129d22520c41018e84a96c6b9f094e8110c8d73e1194e8c5a928398a0088644a96c6b9f08ca7441cc500443214c7a4e5183dcd62c084a822190a63a2939460f735804a96110c8531d0c6b9f08ca745a920 else 0x8ca743a12a20c41018ae6b1707c653a18e84a96c6b9f029062082307b9ac94e8b525073140110c9183dcd64a745a9283980110c858c1ee6b1749c94941cc520c410460f7358b52653a20e629062082307b9ac5a92894e87314831041183dcd62d4941cc594e83200228c1ee6b16a4a0e62ca74188202460f7358b525073148310413a4a307b9ac5a92800443214d29d0f183dcd62d493a253a0022190c58c1ee6b16a49d000886429a53a460f7358b52401a4e42190a63a2307b9ac5a92008864298f29d11183dcd62d404a0e6290620ca74) else (if i < 54 then 0x9460f7358b29062080c742553a4a307b9ac58c41010a63a12a9d25183dcd62c43214c742553a04128c1ee6818b5250731483106749460f72507314831040b531b3a4a307b90952d8d9d0e6004432165183dc8398a4188205256c6ce928c1ee314831040952d8d9d0e89460f70864298e84a96c6ce8104a3052507314831040b635cf9d25180022190a63a12a5b1ae7ce9194e907b9ac5a82010c8531d288ca7483dcd62c2010c8531d0a4c653a316a4a0e62c1ee69062082329d12a5b1ae7c107314831041194e874254b635cf818a418820 else 0x94e8a4a0e62907183dcd62c2204a7431d0952d8d73e112906208253a0022190a63c60f7358b525128c1ee6b17499cc520c410250a9460f7358b54e8008864298e84ca307b9ac5a9283d2600886429a5183dcd62d4941cc520e74088128c1ee6b16a4a0e629073a00229460f7358b525073148310413a4a307b9ac5a92818820214c79d25183dcd62d4940274398a4188328c1ee6b16a48c41010a63a2749460f7358b52413a20e6290620ca307b9ac5a54008864298e89d25183dcd62ce6290620810954e928c1ee6b16520c4102553a18e8)))
private def w13 (i : Nat) : Nat := if i < 48 then w14 i else w15 i
private def w9 (i : Nat) : Nat := if i < 41 then w10 i else w13 i
private def w1 (i : Nat) : Nat := if i < 27 then w2 i else w9 i
private def w19 (i : Nat) : Nat := (if i < 58 then (if i < 56 then 0xa1d0900443214d07b9ac5aa728d0e848022190a662d539460f7368731483104084a96c6b9f08ca73a254b635cf84648398a4188209d128398a41882052d8d73e1194e874254b635cf84646290620827431d0952d8d73e119148310413a1062080a63a12a9460f7358b9ca307b9ac5d14941cc5200221ce5183dcd62d49a20e629062082728c1ee6b16a4d10731480088739460f7358b5250731483106809ca307b9ac59cc520c410212aa4a747358b52507314837c22110253a38a41882031d0952d8d8c1f29d16a4a0e62907183dcd60440 else (if i < 57 then 0xa4c22190a63a25183dcd62d404d26110c8531d128820f7358b5269308864298e84aa5183dcd6017498402190a63ca307b9ac5a909a4c2010c8531d128c1ee6b1695526100864298e84ca307b9ac52e9308043214c74254b64a307b9b498402190a63a12a5b25183daea4c0110c8531d0954a307b9ac5d1ee6b16a4a0e629062082728c28b5250731483104139460f735945a928398a418820635cf84653a2928398a4188209ca307b9ac5d128398a4188339460f7358b50288398a4188339460f7358b5241441cc520c410254b635cf84653 else 0xa4d07314831065183dcd6012a5d268398a4188204a96c6b9f09469341cc520c400a54b64a307b5d499d0952cc520c4104a307b9aca4ce62ca307b9ac5a9280044325267314831065183dcd62c084aa93398a4188204264a5b1ae7c23499cc520c410212a9460f7358ba4ce6290620810952d8d73e128d26629062081074a96c6b9f08ca93291ae7c23262d4941cc008874994831065183dcd62d49018e8a4ca4188328c1ee6b16031d095526520c41018ed73e119316a4a29318820214c74265183dcd62d5498c41010a63a12a9460f5b1ae)) else (if i < 60 then (if i < 59 then 0xa4d6a4a00110c8531d8d73e119526a5b1ae7c2514a0e6290620829352d8d73e1190443214c7424149a928398a4188328c1ee6b160a4d4941cc520c419460f7016c6d26a4a0e6290620825183dcd62e934a0f28c1ee6b16a00443214d49a5073165183c83105cd62d40a4d28398a4188328c1ee6b16a0526941cc520c410296c9460f736934a0e6004432154b64a307b9b49a50730022190aa5b1ae7c232a4d2800443214c79460f7358a5d26940022190a63ad4c6b9f08ca934254b634e600443215cf846549a0e69460f7358b5240110c85 else 0xa4e32398a4188204254b635cf8527191483104063a12a5b1ae7c2938c1ee6b16a00443214c7426549bdcd62d4941cc59460310404a4dee6b16a4a0e6290620ca300526f7358b525000886429a5181e937b9ac5a92800443214c7846549b58b5265183dc8398a418820a4dac5a928398a4188328c1ee0526d62d4941cc0088642b9f08ca936b16a49483104063a1cf846549b58b51483104063a12e7c232a4d6a4ca307b9ac41cc520c410526b5265183dcd60022190a63a2935a928398a4188328c1ee6b0149ad4941cc520c41635cf84640) else (if i < 61 then 0xa4e4100864298f183dcd62d484d27208043214c74460f7358b4aa9390402190a63a12a5c60f735949c82010c8531d0952e307b98da4e4100864298e84a96c8c1ee6d27208043214c74254b6460f6ba9390022190a63c60f7358b525149c80110c8531d098c1ee6b16aa4e4008864298e84a96c8c1ee6d2719358b5250730022190ae7c2938c9ac5a80110c8531d0973e149c64a4a0e6290620816c6b9f0a4e324a96c6b9f041cc520c410527192507314831040a5b1ae7c2938c9283980110c8552d8d73e149c648398a4188204a96c6b9f0 else 0xa4e441883183dcd014c74254b6527220c410292b635cf814c74469391062080a68c1ee6b16a4a0f49c883104053460f734e84a96ca4e44188202998d73e115a9283d27220c41014c83c60f7358b5269391062080a63c60f7358b525149c8831040531e307b90952d8da4e4418820298f14254b635cf8527220c41014c74460f7358b5269391062080a63a2307a54b635d49c8831040531d0952e307b9aca4e4110c8531e307b9ac5a920452720812a5b1ae7c043214c74469390402192307b9ac5a928394d49c82010c9183dcd62d4531d28)))
private def w20 (i : Nat) : Nat := (if i < 65 then (if i < 63 then 0xa4e473140110c884a97183dcd65272398a0088644254b635cf84693918a41882041d2a5b1ae7c2349c8c5004432460f7358b524e8a4e4628022191074a96c6b9f08d272298e84c60f7358b5002219293914c7425441c60f7358b088149c8a41883183dcd62d4941cc0a4e4520c418c1ee6b16031d0955272290620814b635cf818e84c69391483104063a13183dcd62d549c8a41882031d0952e307b9aca4e4520c41018e84a96c8c1ee6d272214c7425ae7c0620814b64693910a63a12a5b062082307b9b49c883106307b9ac5a920298e8 else (if i < 64 then 0xa4e484a96c6b9f181cc520c410527241cc520c418c1ee6b16a48293920e6290620c60f7340952d949c907314831040952d9183dcda4e48398a4188204a96c6b9f18527241cc520c400a54b8c1ee63693920e6280221912a5c60f735949c9073140110c8952d8d73e11a4e483980110c858c1ee6b169552723a12a5b1ae7c2200886429a9391d0952d8d73cc520c41046149c8e84a96c6b9e62906208211a4e4731483106307b9ac5a92805272398a41883183dcd0212a5b29391cc520c410212a5c60f735949c8e6290620810952d8d73e30 else 0xa4e4a4a0f183dcd62c0110c8535272525073149183dcd62c0110e9392928398a41883183dcd62c149c94941cc0088642ad8d73e11a4e4952d8d73e3041cc520c41052724a0e68c1ee6b16a2906208293925073460f7358b50022190b49c928398b183dcd62d4418820a4e4941cc520c410460f7358b552724a0e6290620816a635cf8469392507314831002a5c60f731b49c928398a00886452e307b9aca4e4941cc5004432296c8c1ee6d2724a0e6280221914b635cf846939250730022190aa5c60f735949c90952e307b9ac398a418820)) else (if i < 67 then (if i < 66 then 0xa4e508a0e629062081495b1ae7d272844831040531d0953dcd62e93941ee6b16a48022190a63a2349ca0f7358b50022190a63a131a4e4d62d498c1ee41cc520c41052726b16a4a0e68c1ee29062082939358b5250730022192307b8b49c9ac5a8a41882031d0973e11a4e4d62d400887183dc941cc52527262d4941cd183dcd29062082939316a4a0e6290620c60f734149c98b525000887183dcd398a4a4e4c5a92800443214d183dcd3d27262d4940022190a63b5cf846939316a20c41014c7425ae7c2349c98b50128398a41882d73e11 else 0xa4e5118820214d07b9ac5a9283d27288c41010a683dcd61d0952e939446208085340e84a96c6b9f49ca2310404298f07b9ac4254ba4e5118820214c783dcd4254b6527288c41010a63c1ee4254b63693944620808531dae7c18b525149ca2310404298e84aa0f7358ba4e5118820214c7425505b1ae7d27288c41010a63a12a5c1ee6b29394401141ee6b16a4a0e6290749ca2008864298f07b9ac5a928a4e5100443214c7441ee6b16a4d27288022190a63a12a5c1ee6b2939440110c8531d0952d907b9b49ca114a0e6290620814b635cf) else (if i < 68 then 0xa4e51398a418820425507b9ac5d27289cc5200221a12a5c1ee6b293944e62900110d0952d8d73e149ca273140110c884a96c6b9f0a4e51314831040b635cf3a12a85272898a41882041dae7a54b64293944c520c41020e952d8d73e149ca2531d107b80110c8d62d49a4e51298e84a96c69062081cf85272894c7425441c1ee6b16110293944a418a0f73581018e84a9749ca24188204254b635c531e0fa4e51190a683dcd61d09508205d27288c41014863c1ee6b16a4a29394462080a431d0952d8d73e149ca23104042ad8d73e0a4a0e6 else 0xa4e514a0e62c1ee6b16a20c41052728a50731483635cf82d4110293945283980110e0f7358b514949ca284a96c83dcd398a418820a4e5141cd07b9ac5a92520c41052728a0e62c1ee6b16a4906208293945073160f7358b5240110c949ca28398a483dcd62d4900443a4e5141cc520c41041ee6b16a4d2728a0e6290620812a5c1ee6b29394507314800886952e0f735949ca28398a4004434a96c6b9f0a4e5141cc500443241ee6b16a4d2728a0e62140110d2a5b1ae7c293944e84a8c5200221ad8d73e149ca27314907b9ac188204254b)))
private def w18 (i : Nat) : Nat := if i < 62 then w19 i else w20 i
private def w22 (i : Nat) : Nat := (if i < 72 then (if i < 70 then 0xa4e5162d494002283dcd398a41d2728b16a4a00110e0f734e6292939458b500221c1ee6a507314949ca2b525073160f7358418820a4e515a928398a41882083dcd652728ad4941cc5200221b1ae7c2939456a4a0e6280221918d73e149ca2b5250310404298ec6b9f0a4e515a9280044383dcd61cc5252728ad49400221b1ae790a63c2939456a4a00110c85331ae7c0f49ca2b524831040531d0c6b9f0a4e515a92310404298e8635cf852728a50783dcd62d453002219293945283c1ee6b16a00443214d49ca2941cd07b9ac5a88500443 else (if i < 71 then 0xa4e517c062080857358b518e84d2728bdcd62d49440e62906208293945ee6b16a4a0f031483104149ca2f7358b525073148310410a4e517b9ac5a92008864298e8852728b58b541ee424a41882031e93945ac5aa0f71483104063a1349ca2d62d4941cd07b8a418820a4e516b16a4a0e62c1ee18820252728b16a83dcd29062080c7426939458b52507341ee69483104149ca2c5a928398b07b9a418820a4e5162d4941cc583dcd00443252728b16a4a0e6290620820f736939458b525073140d73e04188349ca2c5a9283980d73e0520c41 else 0xa4e51810620bdcd014c74254b652728c0831040533dcd61d0952e939460418820299e74254b635d49ca3020c41014c77b9a84a96ca4e5180c4a5b1ae7a507304042d2728c0620808533dcd62d4941e939460310404299ee6b167425549ca30004437b9ac5a928398a4a4e51800221bdcd610a63a12a5d2728c00110c8f7358b5250731693945f062d4941cc0088642b5d49ca2f8316a4a00110c8531daea4e517c16a4a00110c8531d8d752728be08398a4188207358b52693945f041cc5004432254b635d49ca2f8106e6b162080a63a12a)) else (if i < 74 then (if i < 73 then 0xa4e5182928398a41882f7358b052728c14940022190a67b9ac59e939460a494831040b635cf31d149ca3041cc523dcd62d4900443a4e51820e6290620bdcd62d49052728c10731483105ee6812a5b293946083980110c854a96c6b9f49ca30398af7358b5250008864a4e5181cc520c417b9ac58109552728c0a41882f7358b52507302939460520c417b9ac5a92031d149ca30290620bdcd62c063a12aa4e51810627b9ac080a63a12a5d2728c08312d8d73d4941cc500693946041882f7358b52500298f49ca3020c417b9ac5a920298e8 else 0xa4e5183dc1008646b16a4a0e62d2728c1ee080432358b5250729a939460f70402190a63b58b521349ca307b82010c8531d286b14ba4e5183dc100864298e86b169552728c1ee08043214c74254b636939460f70023214c74254b634549ca3062d497b9a8398a418820a4e518316a4a0e67b9a4280221d2728c18b5250731483105ee682939460c5a92800443214cf734f49ca305a928398af7358320022a4e5182d4941cc520c417b9ac052728c16a4a00110c8531d8d73e939460a4a0ef7358b00443214d49ca305250733dcd62c0110c85) else (if i < 75 then 0xa4e5183dc3214c74254b1040c6d2728c1ee190a6388206b16a4a2939460f70c416b16a4a0e6290149ca307b862080a431dac5a928a4e5183dc310405218e84a96c6d2728c1ee18820214c76b16a4a2939460f7082020ca63a12a5b1b49ca307b8221b58b5250731404a4e5183dc110c8d62d4941cc02d2728c1ee080c74254b608642b6939460f7040531dac5a924189149ca307b820298e84a96c69062a4e5183dc1014c7408644a96c6d2728c1ee080a6388644254b636939460f704021b58b52507314949ca307b82010dac5a92839885 else 0xa4e5183dc531dac5a92820c41052728c1ee298e84b58b51062082939460f714c7425441b58b088149ca307b8a63a12a20c4102d8da4e5183dc520c4d62d4941cc00d2728c1ee290620b58b52507302939460f71483105ac580c7425549ca307b8a41882052d873212da4e5183dc520c410212a31d8b6d2728c1ee29062080c74358b526939460f710a63b58b52503104149ca307b88531d0952d831040da4e5183dc41882d62d4941cc5052728c1ee20c416b16a480a63a2939460f710620810952ca63b1b49ca307b8831040531da84a96c)))
private def w23 (i : Nat) : Nat := (if i < 79 then (if i < 77 then 0xa4e5183dc952dac41cc520c41052728c1ee4a9073148363561102939460f725076b16a2980110c949ca307b9283b58b50022190a6a4e5183dc941dac52c0110c85352728c1ee4a0e62b58b51062082939460f72507314831040d62d549ca307b928398a4188016b16aa4e5183dc941cc5004432296c6d2728c1ee41cc56b16a49062082939460f720e6290620b58b524149ca307b907314831040d62d49a4e5183dc8398a4188204a96d652728c1ee41cc5200221a54b636939460f720e628022191ac5a9349ca307b9073140110c8952d8d else (if i < 78 then 0xa4e5183dcc69062080a63a12a5d2728c1ee634625a9283840521a939460f731a310405218e84a9749ca307b98d188202156a4a0e6a4e5183dcc68c41010a63a12a5d2728c1ee634410106531d0952e939460f731a110c8531d09501749ca307b98d0880b5250731483a4e5183dcc68402190a65a927452728c1ee6340110c855a92839a939460f7316a4a0e628022191b49ca307b94b63509398a418820a4e5183dca5b1a100864298e9452728c1ee5256c6a0e629062082939460f729283980110c8d62cb49ca307b94941cc0088642ad8d else 0xa4e5183dcd08864298e84814b652728c1ee6840531d0952d8418a939460f7342010d8b52507314949ca307b9a10086c5a92839885a4e5183dcd08043214c83b169552728c1ee68402190a63b16a4a2939460f7342010c8531d8b521349ca307b9a100864298e84a96ca4e5183dcd00443214c74316a4d2728c1ee635283980110c8552e939460f731a84a96731483104149ca307b98d41cc520c410292ba4e5183dcc6a0e62900110d2a5d2728c1ee635073140110c8952e939460f731a520c41018e84a9749ca307b98d20c41014c74256a)) else (if i < 81 then (if i < 80 then 0xa4e5183dcd20c410212a594c7652728c1ee69062080a662d4941e939460f7348310405320ec5a9349ca307b9a3214c74254b60022a4e5183dcd190a63a12a58820652728c1ee68c8531d09508205b2939460f734620b16a4a0e6290149ca307b9a31040c5a928398a4a4e5183dcd18820290c74254b652728c1ee68c41010a662d4941e939460f7346208085330e84a9749ca307b9a310404298ec5a928a4e5183dcd18820214c74254b652728c1ee6882020ca63a12a5b2939460f734221b16a4a0e6280949ca307b9a110c8c5a92839805 else 0xa4e5183dcd41cc520c4162d49052728c1ee6a0e6290620058b526939460f73507314800886952d949ca307b9a8398a00898b52483a4e5183dcd41cc0088642a54b652728c1ee69cc52316a4a00110e939460f734e6290620b16a4a0149ca307b9a7314831040c5a928a4e5183dcd398a4188204254b652728c1ee69cc5200221a12a5b2939460f734e6280221910952d949ca307b9a531d0c5a92418820a4e5183dcd298e84906c5a822052728c1ee694831316a4a0e6006939460f734a41882c5a8063a1349ca307b9a4188204254b61cc5) else (if i < 82 then 0xa4e5183dcd5b0410106531d09552728c1ee6ad8110c8531d0902a939460f7356c0880a4a0e6290749ca307b9ab60022190aa4a0e6a4e5183dcd5a92861cc520c41052728c1ee6ad4941cc520c41032939460f7356a4a0e628022191949ca307b9a952d87418a418820a4e5183dcd4a14b61cc520c41052728c1ee6a50762d400886429a939460f73528398a41882c5a8149ca307b9a941cc5004432296ca4e5183dcd4a0e6004432154b652728c1ee6a0e95316100864316939460f735073316a49483104149ca307b9a8398a462d4900443 else 0xa4e5183dcd610620ad49014c7452728c1ee6b0620ad4941cc5202939460f7358310405218e84a9749ca307b9ac18820214cb52507a4e5183dcd60c41010a63ad49452728c1ee6b0620808531d0952e939460f7358208083298e84a9749ca307b9ac0886b5250731404a4e5183dcd604435a80941cc5252728c1ee6b022190a031d0952e939460f7358008c8531d0952c549ca307b9ac00443214c75a928a4e5183dcd5b0e652500088642d2728c1ee6ad8418820298e84aa939460f7356c188202154941cd49ca307b9ab60c41010a63a12a)))
private def w21 (i : Nat) : Nat := if i < 76 then w22 i else w23 i
private def w17 (i : Nat) : Nat := if i < 69 then w18 i else w21 i
private def w26 (i : Nat) : Nat := (if i < 86 then (if i < 84 then 0xa4e5183dcd62ca41882031d0a4d2728c1ee6b16520c41018e84aa939460f7358b18820214ca4a0f49ca307b9ac58402190a63a149a4e5183dcd62c0112928398a41d2728c1ee6b14b31483104083a6939460f7358a58402190a63a5149ca307b9ac52507598a418820a4e5183dcd62928398a4004435d2728c1ee6b10732d492140110e939460f73588398ab5240110c949ca307b9ac41cc520c410254ba4e5183dcd61cc520c415a928052728c1ee6b0e62900110d0952e939460f7358629062081074a9749ca307b9ac20c415a928398a0 else (if i < 85 then 0xa4e5183dcd62d4920c41014c7452728c1ee6b16a4802241cc520e939460f7358b5240110c88398b49ca307b9ac5a9200886429907a4e5183dcd62d4849483104063d2728c1ee6b16a290620a507302939460f7358b51483104063a1349ca307b9ac5a88531d0900443a4e5183dcd62d4418820298e84d2728c1ee6b16a080434a0e6216939460f7358b50402190a63a5149ca307b9ac5a5410086429907a4e5183dcd62d283994520c41052728c1ee6b1673154940022192939460f7358b398a41882a4a0149ca307b9ac594831054941cc0 else 0x10c800d2728c1ee6b16531d0950864006939460f714c74254b63443200349ca30794c74254b635c219001a4e51814c74254b635cf10c800d26531d0952d8d73e119008531d0952d8e7c2329d0620b404298e84a96c6b9f08ca6110e82082939460f7358b52503214c71040c6b9f08ad4941cc520e93906939460f7358b00864298e84aa939460f7358b5250731404188349ca307b9ac5a92820c41398a0a4e5183dcd62d4941062080a63d2728c1ee6b16a4a00111cc520e939460f7358b524a41882031d149ca307b9ac5a9241882041cc5)) else (if i < 88 then (if i < 87 then 0x190a63a12a5b1ae7c2939442200c8531d0952d8d70022a4e5183c64298e84a801152728c1ee6b163214c008a939460f7358b52507188204254b635cf81cc525272880a63a2939460f7358b524831040531d09a4e5183dcd62d4418820298e84a96c6b9f08ca6110c94014c74254b635cf08864a4e5180864a4e5183dcd62d4941cc508043231ae7c2329d16a4a0e628402190b3a04063a12a5b25183dcd10c856b9f08ca7431d0952d8100864298e84d2728c1ee6b16a08043214c74256a006939460f73582190a63a12a62c01a4e5183dcd else 0x214c74254b006939460f73583110a63a12a00443a4e5183dcd62c8500443a4e5183dcd618e84a9604254c6b9f08ca7459cc520c4120e939460f7358b104063a12a29062a4e5183dcd62d49004a63a083152728c1ee6b001298e84a964188349ca307b9ac5a9283980520c417c2329d1cd62d49400a6390620810952d8d73e11914c7a4c80088749ca307b9ac5a8a63a123a4e5183dcd10404298e84a96c1918d73e1194e8b525073082028c8531d09a4e5183dcd62c4102864298e84a96ca4e5183dcd00823214c74254b652728c1ee1040d) else (if i < 89 then 0x290620812a5b1ae7c232998e8a14831040952d8d73e11918e8a4ca008864a4e5183dcd62d4941cc500443242329d1ee6b16a4a0e6280221918d73e1194e8b52507312939460f714c74254b6346208085352728c1ee6b16a4a0e310404298f49ca307b9ac5a92310408214c783dcd600221d2728ad49410a63be1194e8e6b16a4a0620808531d09a4e5183dcd62d4008864298e84aa749460f7358b18820214c74254ba4e5183dcd60c40090a63a12a5b1ae7c2329d00110c8531d0952d8d73e1194c6208284298e84a96c006939460f73462 else 0x298ef84653a39ac5a92820c41014c76b9f08ca7462d4941062080a63a1ae7c2329d18b524831040531d0c6b9f08ca745a92418820298e84d2728c1ee6b16a20c41014c7426939460a5b1ae78404188a63a12aa4e5183dcd62c041882531d0952e939460f7358418820298e84a9749ca307b9ac01062094c74254b635cf84483104149c8a63a12a58864006939460f7358531d0008864a4e5183dcd62d49292939460f7358b525073002219483152728c1ee6b16a480263a0a418a939460f7358b500263a12520c41a4e5183dcd62d4031d09)))
private def w27 (i : Nat) : Nat := (if i < 93 then (if i < 91 then 0x31d0952d8d73e02190a00d272898e84a96c6b84321401a4e5183c0c6b9f08ad4941cc520e9390446290674254b635cf84653a0022314831002e7c293944e84a96d618a41880173e11952674254b6b0c520c400b9f08ca743a12a5b5862900110dd49ca3079d096b16a314800886e7c2329d0e84b58b518a008864a4e5183dcd62d4941cc500443239f08ca743a1ac5a9205b1ae7c2329d14941cc520c41298f49ca307b9ac5a92801062094c7a4e5183dc84a96c68404188a63d2728c1e41882e6b16a4a00531e93946084a96c6b9e101062 else (if i < 92 then 0x39a939460f714831040a5b1a849cc5252728c1ee6b16a4a00110ce6290749ca307b9ac5a9281040731483a4e5183dcd62d4008909398a41d2728c1ee6b1600890951cc520d8d73e1194e8b52500088c7426939460f7358b500a4188263a12aa4e5183dcd62c642844031d0952d949ca307b9a321422018e84a96c6ba939460f190a1100c74254b635cf8465498c85088063a12a5b1ae7c2329d0642844031d0952d8d73e1194e8208085198e84a96c6b9f08ca74080a4188c74254b635cf844a418820a4e463a12a5b1ae7c224280221d272 else 0x41cc520c41035cf84653a254b620e6290620812aa4e5183dcd62d0008864298f49ca307b9ac5a9275b1ae7c2329d14940022190a63a2939460f7358b518a41882049d097c2329d1cd6296629062080e84a9749ca307b9ac20ca6088074254ba4e5183dcd60c41314803a12a5d2728c1ee6b0203148311d0952d949ca307b9a4194c1100e84a96c6b9f08ca74310a0088674254b635cf84653a1065304403a12a5b1ae7c2200886429a9391d0952d8d73e03214c008a93944e810c85300349ca307b9ac5a927352728c1ee694831040952d88)) else (if i < 95 then (if i < 94 then 0x4254b635cfa423299cc520c410212a5b1ae7c2329d083104e62810952d8d73e1100443214c7a4e484a96c68c8531e939460f704404254b60022190a63d2728c1ee6a0f49ca307b9ac5a9253002219107a4e5183dcd6196a48022190a83d2728c1ee314831040952d8d41e93918a4188204a96c6b9f08a0e6a4e5183dcd080432152a62d07352728c1ee68022190a952d88398a952d8d73e1194e832002241cc520c549ca307b9ac5a921020e629062a4e5183dcd62c014a90731483152728c1ee6b0014a968398a41882952d8d73e1194e80 else 0x443214c7a4e4d62d49439f088022190a63d18b5250d73e1194c0110c8531d149ca307b92a5b58008864298e8a4e508a54b635cf00443214c744653a41ee6b16950022190a63a1ae7c2329d18b4a80110c8531d09a4e5183dcd6296008864298e84be1194e8e6b14b00443214c7425549ca307b9ab60022190a63a12a84653a3dcd5b00110c8531d0953e1194e8e6ad8008864298e84a9749ca30635cf00443214c74254b8ca7483dcd60022190a63a12a5b1aea3e1194d0c6b9f08ca745a92731483104084aa1194e8f7356c398a418820) else (if i < 96 then 0x44383dcd62d4941cc58ca74200221be1194e8e6b16a4a0e62900110dae7c2329d18b52507314800886b635cf84653a2928398a400443252728c1ee298ed62d4940022192939460f714c74254b6340110c949ca30298e84bdcd62d4008864a4e51298e84a96c6b9f00044323e1194e8e6b16a4a0e628022190a6a4e323a12a5b1ae7c00110c853526f7358b52507846400886429a93525075b1ae7c23200443214d194e907b9ac5a92838022190a63d2728c1ee6a12a62c0110c8531e9394509541ee6b16008864298f49ca284a96c83dcd else 0x4a0e629062082939460f7358b52507314831040e7c2329d14b63528398a41882052d8d751f08ca6941cc520c410296c6b9f49ca304a0e6290620814b635cf8527288022a4e5183dcd60c8531d0952c01152728c1ee68c8531d0952d8008a939460f7316a4a0e62906d004549ca23214c74254b635cf822749460f7358b524e62906208001135cf84653a316a4a0e629060089949ca307b9ab52507314830044c6b9f08ca745a928398a4180225b1ae7c2329d14941cc520c0110e939460f7358b52124298e0088749ca307b9ac5a88531d09)))
private def w25 (i : Nat) : Nat := if i < 90 then w26 i else w27 i
private def w29 (i : Nat) : Nat := (if i < 100 then (if i < 98 then 0x4a96c6b9f08ca743a00110c853254b635cf84653a0443214c74012a5b1ae7c23210408398a41d26952d8d73e02190a63a001a4e514a96c69483104063a2939460f7254b634831040531d149ca307b92a41cc520c400d2728c1ee6ad8941e939460f7358b518a4188204a0f49ca307b9ac5a8a60044322507a4e5183dcd62d40088642992839a939460f7358b50022190a941cd49ca307b9a0088642a96c4a0e62a96c6b9f08ca74190011250731483a4e5183dcd62d4208128398a41d2728c1ee6b0011296941cc520c549ca307b9a102d4c else (if i < 99 then 0x52507314949ca307b9ac58c4102928398a41d2728c1ee6b1601054941cc520dac5d2728c1ee0880a4a0e62906b635cf84653a00225250731483106939460f7358b02928398a418820a4e5183dcd62d4941cc520c41042329d16c6b9ea4a0e6290620818d73e1194e8b52507314831040b635cf846549a92800443214c783e329d16c6b94008864298f49ca307b9ac5a5099d25183dcd62d48398a4188204b5cf84653a316a41cc520c410254b635cfa4e51820e6290620052a5b1ae7c29394507314831002952d8d73e1194e88398a008864 else 0x58b525073148d73e1194e8312a749460f7358b4a0e6290620814b635cf84653a2507314831002a5b1ae7c2329d10920c41398a052d8d73e1194e82190a63a1200a96c6b9f08ca7408128398a41894b635cf8464629062081283d26a5b1ae7c0c520c4102507a4e5152d8d73e0531d0900443252728a96c6b9f010c8531d09006939454b29062080c7426939460f7358a58864298e8480349ca307b9ac52c0110c8531d09a4e5183dcd629349ca307b9ac59d00088642994941cd49ca307b9ac594831040a4a0e6a4e5183dcd004432156c)) else (if i < 102 then (if i < 101 then 0x5a9349ca307b9ac41cc520c4102d49a4e5183dcd61d00088642996a4a2939460f7358310404298eb52507a4e5183dcd618a4188205a928398a4a4e5183dcd60c4102d4941cc520d949ca307b9a11016a4a0e62906c6b9f08ca930880b5250731483635cf84653a00415a928398a41b1ae7c2329d00112d4941cc520c41a4e5183dcd6016a4a0e6290620821194e8c6b9eb52507314800886d73e1194e8c5a928398a00d2728c1ee6b04322d4941cc5006939460f734432316a4a0e628022a4e5183dc41b1a00b1ae7c2329d16a4a0e629062 else 0x5b1ae7c2329d043214c00a9283ad8d73e1194e8208c8531d095016c6b9f08ca7408864298e84a80b635cf84653a044052507314645b1ae7c2329d020525073148312d8d73e1194e8008864298e85256c6b9f08ca6a48022190a63d10b635cf8465341cc520c41025545b1ae7c23241cc520c4102553a2d8d73e1191cc520c41a4d494016c6b9f08c8c520c4102507a4d4b635cf829288ca74398a4188205b1ae7c14941e329d0c520c4102d8d71483104063a12aa4e5183d6c52507314836b9f08ca740880b552728c1ee6b0c520c41020e9) else (if i < 103 then 0x62d4941cc5200226b9f08ca741b16a4a0e6280349ca307b9a21918b5250731401a4e5183dc2191ac5a92839801a4e5183dcd10c8562d4941cc00d2728c1ee10c856b16a4a0e600443a4e51291ae7c18b52500088749ca273148d73e0c5a92008864a4e51298e86b9f062d4008864298e86b9f08ca744b00110c8531d0952e939460f735749ca307b9ac00443214c74254b9d25183dcd62928398a4188205b1ae7c232a4c20525073148312d8d73e1194e8a4a0e62140110d6c6b9f08ca74190a63a12a0044b635cf84653a0c400a88531d28 else 0x62e939460f734e629062081285316aa4e5183dcd398a4188204258b525076b9f08ca74314831040c5a9283b5cf84653a18a00886462d4941cd49ca307b9a2080832b16a4a0e62b5cf84653a0c800898b52507314949ca307b9a31040c5a928398a4a4e5183dcd1880162d4941cc520e939460f734410316a4a0e6290749ca307b9a00898b52507314836b9f08ca740044c5a928398a4188349ca307b9a062d4941cc520c41035d49ca307b16a4a0e629062081ae7c232a4d8b52507314806b9f08ca741882c5a928398a4035cf84653a0443)))
private def w30 (i : Nat) : Nat := (if i < 107 then (if i < 105 then 0x69062080a63a12a5b2939460f73443214c74254b639f08ca7408001a08642ce5183dcd62d4941cc00d043214c74254b636728c1ee635cf846549840b5250731483131ae7c2329d16a4a0e62140110d8d73e1194e8b50402190a63a50c6b9f08ca74594831054941cc0635cf84653a2c2010c8531d0a4b1ae7c2329d14941cc5200221ad8d73e1194e88398a41896a4802c6b9f08ca7441cc520c415a920635cf84653a18a00886452ce84b1ae7c232214c74254b00443a4d8d73e0b525078ca74314831040c6b8a41882031d0952e939460f else (if i < 106 then 0x6b16a4b9f08ca7441cc520c410358b5250e7c2329d0e600443215ac5a9283d2728c1ee20c41014cd62d4941e939460f70c41014866b16a4a0f07ba93944a6004432358b52507315cf84653a0c80089ac5a928398a41b9f08ca740044d62d4941cc5004549ca307b8646b16a4a0e6039f08ca74088642b58b5240110c949ca30298e873dac5a80110c8531d0e7c2329d12d6016a4a0e6290620b9f08ca746b00110c8531d09539f08ca74580349ca307b9ac10c855a92839801a4e5183dcd10c853316a4a0e00d2728c043214c74254b635cf else 0x6b9f08ca7441cc520c4162d49035cf84653a1d0952d8629062081ae7c2329d0e6290620818b5250d73e1194e8731483104084a98b6b9f08ca742316a4a0e628c41035cf84653a1062094c74254b601ae7c2329d02c5a928398021948d73e1194e8008864298e84a96c6b9f0398a4188204254b652728b5cf81483104063a12a5b293945ac5d2728c1ee4a8831040531d0d62e939460f71483104063a12a6b1749ca307b8831040531d095358b552728c1ee29062080c7425ac5aa939460f70c41010a63a12d62d49a4e5183dc418820298e8)) else (if i < 109 then (if i < 108 then 0x73e11918a4188204a0f49b58b539f08c88531d0952c0110e936b1cd62d4941cc57c2329d0640044e6b16a4a0e62be1194e83104047358b52507314839d1f08c820139ac5a928398a41c60fa4e41101cd62d4941cc520e307d2720804e6b16a4a0e62906f84653a04407358b52507314837c2329d001135cf84653a316a4a0e62140110dae7c2329d18b5250008864298ed73e1194e8c58402190a63a1496b9f08ca745a928398a400443635cf84653a2928398a41b161101ae7c2329d128398a41882c5a80d73e1194e8940022190a63b16a else 0x7b9ac5a9283c2329d02010c862bdcd62d494002219293914c7845ee6b16a48022192939460531d0f734e84a96c84653a18a4188207b9a731483104084a96c84653a3dcd10c8531d0952d908ca74081cf84653a316a4a0e62900110dae7c2329d18b5250008864298ed73e1194e8b5250008864298ed639f08ca7452507314831358b005cf84653a250731483105ac5a80e7c2329d128398a4188206b16a73e1194e88398a4188206b16a4b9f08ca7441cc520c410254b6b1cf84653a18e848022190ad62d4e7c2329d0620814b6348531d09) else (if i < 110 then 0x7c2329d0831040e6b16a4a0e62be1194e8418820635c531d0952df08ca74190a63a12a5b1ae0044f84653a044362d4941cc5035c47c232214c74254b00443a4dcd63e1141cc0088642a54b635d49c9f089062080a63ca747358b5250f735949ca3029062080c74254b7b9ac84653a2d4941cc520c4103dcd62e939460418820298e84a9ee6b16a84653a2507314800886f7358b5263094e88398a0088647b9ac5a92884653a1cc0088642bdcd62d4941e3094e862900110dee6b16a4a0f08ca74314831040f7358b5250784653a18a008864 else 0xfa4e5181062080a63a12a5b1ae7c2329d1cd62d4941cc5200221be1194e8e6b16a4a0e62140110df08ca747358b50402190a63a50f84653a39ac58022190a63a12a7c2329d16a4a0e629062735800be1194e8a4a0e62906e6b162081f08ca744a0e629062081cd62d4f84653a1d0952d8d718a418820)))
private def w28 (i : Nat) : Nat := if i < 104 then w29 i else w30 i
private def w24 (i : Nat) : Nat := if i < 97 then w25 i else w28 i
private def w16 (i : Nat) : Nat := if i < 83 then w17 i else w24 i
private def w0 (i : Nat) : Nat := if i < 55 then w1 i else w16 i

private def word (i : Nat) := (w0 (i/16) >>> (105*(i%16))) % (2^105)
private def packet : Tape := ⟨t0,word,8,11⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (packet.run 21 128 (PackedBoard.pack (pathDiagram 21))).isSome = true := by
  decide +kernel

theorem root_excluded : Excluded 21 (PackedBoard.pack (pathDiagram 21)) :=
  packet.excludes 21 128 _ checked

end W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21

open SimpleGraph W402.LongestPath W402.LongestPath.Fixed

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2.H3 := by
  intro X _ K _ a b bound _ _ _ floor exceptional separated near independent xs simple chain maximal size
  classical
  by_contra absent
  let rules : Restrictions K a b := {
    cap := bound
    floor := floor
    exceptions := exceptional
    separated := separated
    near := near
    independent := independent
    free := fun e lower cycle => absent ⟨e,lower,cycle⟩
  }
  have longest : Longest K.Adj xs := ⟨simple,chain,maximal⟩
  obtain ⟨placed⟩ := real_pathDiagram (fun v => K.degree v) (fun h => h.symm) longest
  have named : Nonempty ((PackedBoard.pack (pathDiagram 21)).diagram.Real K.Adj (fun v => K.degree v)) := by
    rw [← size]
    exact PackedBoard.real_pack (simple.length_le_card.trans bound) placed
  exact LocalCertificate.ForcedWire.Spanning21.root_excluded K rules
    (fun ys nod edges => (maximal ys nod edges).trans size.le) named
