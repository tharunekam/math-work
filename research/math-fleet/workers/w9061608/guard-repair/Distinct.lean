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

/-! Finite graph certificates for the bounded two-defect dyadic cycle theorem. -/

namespace W402.PathChecks

def scan : Nat → List Nat → Bool
  | _, [] => true
  | seen, x :: xs => !(seen.testBit x) && scan (seen ||| 2^x) xs

private theorem unused_insert (seen x i : Nat) :
    (seen ||| 2^x).testBit i = false ↔ seen.testBit i = false ∧ x ≠ i := by
  by_cases h : x = i
  · subst i
    simp [Nat.testBit_or]
  · have opposite : i ≠ x := Ne.symm h
    simp_all [Nat.testBit_or]

theorem scan_iff (seen : Nat) (xs : List Nat) :
    scan seen xs = true ↔ xs.Nodup ∧ ∀ i ∈ xs, seen.testBit i = false := by
  induction xs generalizing seen with
  | nil => simp [scan]
  | cons x xs ih =>
    constructor
    · intro ok
      have parts := Bool.and_eq_true_iff.mp ok
      obtain ⟨distinct, outside⟩ := (ih _).mp parts.2
      have head : seen.testBit x = false := by
        cases h : seen.testBit x with
        | false => rfl
        | true => simp [h] at parts
      refine ⟨List.nodup_cons.mpr ⟨?_, distinct⟩, ?_⟩
      · intro repeated
        exact ((unused_insert seen x x).mp (outside x repeated)).2 rfl
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hm
        · exact head
        · exact ((unused_insert seen x i).mp (outside i hm)).1
    · rintro ⟨distinct, outside⟩
      obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, (ih _).mpr ⟨tail, ?_⟩⟩
      · have head := outside x (by simp)
        simp [head]
      · intro i member
        refine (unused_insert seen x i).mpr ⟨outside i (List.mem_cons_of_mem _ member), ?_⟩
        rintro rfl
        exact absent member

theorem scan_empty_mask (xs : List Nat) : scan 0 xs = true ↔ xs.Nodup := by
  simp [scan_iff]

end W402.PathChecks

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
  decide (path.length = order ∧ W402.PathChecks.scan 0 path = true) &&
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
  refine ⟨List.Nodup.map_on injective ((W402.PathChecks.scan_empty_mask path).mp sizeAndSimple.2), (List.isChain_map _).mpr ?_, ?_⟩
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

/-- Test the side of the longest path before asking for an endpoint witness. -/
private def Diagram.guardedPre (d : Diagram) (order : Nat) (u : Fin d.size)
    (flag : Nat → Bool) : Nat → Bool :=
  let atPivot := flag u.val
  fun j =>
    if h : j < d.size then
      let v : Fin d.size := ⟨j, h⟩
      decide (u ≠ v ∧ d.edge u.val j = false ∧ d.quotaRejects u v = false ∧
        (j < order ∨ atPivot = false) ∧ (u.val < order ∨ flag j = false))
    else false

private theorem Diagram.guardedPre_eq (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) :
    d.guardedPre order u flag = d.precheck order u flag := by
  funext j
  by_cases h : j < d.size
  · simp only [Diagram.guardedPre, Diagram.precheck, Diagram.geometricOld, dif_pos h]
    cases hp : flag u.val <;> cases hv : flag j <;> simp_all
  · simp [Diagram.guardedPre, Diagram.precheck, h]

/-- Reuse the exposed-pivot decision in the old-vertex and fresh-vertex branches. -/
private def storedPivot (u : Nat) (flag : Nat → Bool) : Nat → Bool :=
  let value := flag u
  fun j => if j = u then value else flag j

private theorem storedPivot_eq (u : Nat) (flag : Nat → Bool) : storedPivot u flag = flag := by
  funext j
  by_cases h : j = u <;> simp [storedPivot, h]

def PackedBoard.bitSurvivors (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) : Nat :=
  W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u
    (b.diagram.namedMask (b.diagram.guardedPre order u flag))

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by

  let F (test : Nat → Bool) := W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u (b.diagram.namedMask test)
  have rows (v t : Nat) : (b.rowBits v).testBit t = true ↔ t ∈ b.diagram.cachedNeighbors v := by
    rw [b.diagram.cachedNeighbors_eq]
    exact b.rowBits_mem v t
  exact (congrArg F (b.diagram.guardedPre_eq order u flag)).trans
    (W402.EndpointMasks.sweepRowsAll_eq _ _ rows _ _ _)

end W402.LongestPath

namespace W402.LongestPath

def PackedBoard.fastChoices (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List BoardEdit :=
  let d := b.diagram
  let flag := storedPivot u.val fun j => d.exposed order j (fronts j)
  let keep := b.bitSurvivors order u flag
  BoardEdit.choices b.size (d.markTest u) (decide (b.size < 21 ∧ flag u.val = false))
    (fun j => keep.testBit j)

def PackedBoard.fastChildren (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List PackedBoard :=
  (b.fastChoices order u fronts).map (BoardEdit.packed b u.val)

theorem PackedBoard.fastChildren_eq (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : b.fastChildren order u fronts = b.children order u fronts := by

  let flag : Nat → Bool := fun j => b.diagram.exposed order j (fronts j)
  let out (f : Nat → Bool) (m : Bool) (keep : Nat) :=
    (BoardEdit.choices b.size m (decide (b.size < 21 ∧ f u.val = false))
      (fun j => keep.testBit j)).map (BoardEdit.packed b u.val)
  exact (congrArg (fun f => out f (b.diagram.markTest u) (b.bitSurvivors order u f)) (storedPivot_eq u.val flag)).trans
    (congrArg (out flag (b.diagram.markTest u)) (b.bitSurvivors_eq order u flag))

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
      let flags := (if 1 ≤ d then 1 else 0) + (if 2 ≤ d then 64 else 0) +
        (if 3 ≤ d then 4096 else 0) + (if 4 ≤ d then 262144 else 0) +
        (if g.marks.testBit v then 16777216 else 0)
      acc + flags
    else acc) 0

def fits (lower upper : Nat) : Bool :=
  decide (((upper + 0x20820820 - lower) &&& 0x20820820) = 0x20820820)

structure Domain where
  vertex : Nat
  degree : Nat
  mask : Nat
  width : Nat

structure Column where
  vertex : Nat
  degree : Nat
  marked : Bool
  signature : Nat
  bit : Nat

def SmallGraph.domains (s t : SmallGraph) (order : Nat) : List Domain :=
  let sd := s.degrees
  let td := t.degrees
  let xs := List.range s.rows.length
  let ys := List.range t.rows.length
  let ss := xs.map (s.signature sd)
  let ts := ys.map (t.signature td)
  let cols : List Column := ys.map fun j =>
    ⟨j, td[j]?.getD 0, t.marks.testBit j, ts[j]?.getD 0, 2^j⟩
  xs.map fun i =>
    let degree := sd[i]?.getD 0
    let marked := s.marks.testBit i
    let sig := ss[i]?.getD 0
    let mask := cols.foldl (fun acc col =>
      if decide ((i < order ↔ col.vertex < order) ∧ degree ≤ col.degree) &&
          (!marked || col.marked) && fits sig col.signature
      then acc ||| col.bit else acc) 0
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

private def rotationCutsAt (g : SmallGraph) (order : Nat) (image : Nat → Nat) : List (Nat × Nat) :=
  let cuts := List.range order
  let first := g.row (image 0)
  let last := g.row (image (order-1))
  let backCuts := cuts.reverse.filter fun k => decide (0 < k ∧ k+1 < order) && last.testBit (image (k-1))
  let frontCuts := cuts.filter fun k => decide (2 ≤ k) && first.testBit (image k)
  let cyclic := if first.testBit (image (order-1)) then cuts.drop 1 else []
  backCuts.map (fun k => (k,1)) ++ frontCuts.map (fun k => (k,2)) ++
    backCuts.map (fun k => (k,6)) ++ frontCuts.map (fun k => (k,5)) ++
    cyclic.map (fun k => (k,3)) ++ cyclic.map (fun k => (k,4))

private def rotationMap (order : Nat) (description : Nat × Nat) : Nat → Nat :=
  let (cut, form) := description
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

def rotationImage (g : SmallGraph) (order rank : Nat) (twice : Bool) : Nat → Nat :=
  let cuts := rotationCutsAt g order id
  if twice then
    let first := rotationMap order (cuts[rank % cuts.length]?.getD (0,0))
    let next := rotationCutsAt g order first
    let second := rotationMap order (next[rank / cuts.length]?.getD (0,0))
    fun i => first (second i)
  else rotationMap order (cuts[rank]?.getD (0,0))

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
      else if code % 2 = 0 then rotationImage (fromBoard current) order ((code-2)/2) false
      else if code % 4 = 3 then rotationImage (fromBoard current) order ((code-3)/4) true
      else digit 5 (imageWord (fromBoard previous) (fromBoard current) order ((code+3)/4))), after)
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
  (0x982f1f50dfaf5fadad21b13fde50df18d0658a32aaf19136bc230000 <<< 3872)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1d1c4e86855084514c4b83828117, 0x1008102, 0x20103008281, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0xde8bc9fc27f45d55dbf4cbf8a433726990f090d5983533f5c4bd1479dcf5a4028c060b588041ee50 <<< 3776)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d204f894b8852871d1c854e84514c8386828117, 0x20181, 0x4028400830582030181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0x98369f7bfa5f7c4bf75bc5f895796fd5a0432898577e752f2a7fb2ca5b24ceb8c40092 <<< 3816)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x50524d1e4f868785844c534b83828117, 0x1008102, 0x403830200820181, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xd6eab9bf61007b35841457c426cd61e8d272904f65deedff245374b65178ec7d5e25cc576996bd1609f65f6a4be1ec0b61beffddff2c0e1e7f83c23550b84a98010cac4416c8b028150b9c8bde96c2f4c360a17c2505f6ba787e3c0b2efce48bfeefcc1c4cb0480afaa46f3610383b190d052ae4 <<< 3168)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x51508d4f548c1f1e218a89534b888b874e4d201d85844c8386828117, 0x104830002038281, 0x4058403018300028281, 0x3020181, 0x104038382028100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0xe781eed1bfe1ed2e69629fc25f1afbbb4953a94b4e096c2a6ed770c7aff871afbbb49d23fdc8e28a555e50cfc9cd1916397d88270ce173bd27e15ea7a997f23378ba6b6ef822c930299bacc66080ff93fb6c418c5149ad8cd665c1ff7fddcd8bef79c58767182ac52a59812a466a637e9823466ebe97dbafe232486f76d8275e7dc1bc2bd414400224ddbc8489f333a485c2b7dd2f311a688710bbfda6304d1132de6b6436f83fda6db49369da6d2a6569a558648cc9148e7d0f67983562a74652a0 <<< 2544)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x524c1d4b9291231f4f8f508e514e8d8c4d228b8a908921201c531e8685548784558388828117, 0x30182000281, 0x4050200038483820181, 0x2030181, 0x30102820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0x6eda1f6926e65b17ca2c168f8a9cf51361ae2c168f8a9cf51d3234d5abb930b101a6acf28186d347c54a38d7168b87d54f3a8e9b1abb91ab4d5b1019a3f8a3026c45ba73185c79553f73fa9e552ab1e54c2a58b0ccbf0f5204e46c0c28e5501fe5c93db8434b001ba91e2ca2c04f9c8c6af1f5cb8c9ecf2f7688e238e836f0e6c85dd42385af02d5f6688bbe8746166b35c57d0e8c36b66211e8681063d7a3beb959acd715f64b6b66251ec69f92c06f282143b2d095c36818285de8e586fd10e0b2ac27367f57fdba3d419826e67a8e8c319061fa101cb983b7d086ca39cf6fa2819b73f5e705cccd982c67a96fe86ee86306d4da9bb5456ab3d5b5f53de00f0ec38af118ac4c2cfc78a55248d954bdc8725e1b0e567e3c52fb9d58553df65744b5537fdc725e9a61f674d9921ded1cb0e82536767ef0261bcc6f717def87843bdda896e87eff20ab1b3b3f7c3de088f83f78223b2dd396057b75e170744dac35a5188faff6695363eb5d7d4fe0903867e62e9637904d122b5fad801325f1b23e295192c2f07885a195585e0be0f147ab5f61a785b4de516805b1856beee428b05cabfbb90b99405888c2b57aac5e85c7741b3ae709fbf211484f97166384fca42f77bdd08f1a2c0af0c8c3d842c31ecf2da467e613b8f908f1a584f9ab028fcc27e42234a179af9b55db61de5d15edd385c2161b306c2833c1b88478fb09ad (0x3375d8f796addfb3f4e2c37c341db06c4bbae8a0 <<< 3936))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x512295204c944b4f4d2192919390241f8e55528d54231b8b1e8a1d898c888f874e1c85505384568386821781, 0x301028300048281, 0x80688090787048605858403000283828101, 0x20482030181, 0x401028382030081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0xa34259e89cf32aa5595f6d43e57cb6fea5dadb5f753dcb647d13f4bb136f94f2bbfa876aed6dd2f72fd11f4aa9c7fc83f549d5e39965bba5af89e677bb15f37c943ea27f88b21ef72a732be0b952bce8c6f59eaddb3b6b732f75a63e9849b7cc799dfd30ed9db5b997bafe863e85cbf509d18bad99c3801835b7dcc265ab3c4f7bda26b0ae0deddddbaf9350b3fc46caf7ffc49870edd7a1192a658e7d75b576efe99cb9619bafa727d6b5b54efecfda715bb7a549c7d39f4efad309273b5dfee0d653f64a93897e9dd5f4e709cbf92a4e3dd7f4ff12719395af8939f4f8a49152b4ebf64915bce0c657c922b705a39e517dba7deb62c7df184e7f57f26c66c8b65523f139bfe5ff66e9a6ab7dffcc59d1aae3fe477b7e272adffa7a2dffed572ea9a57f67098fbe19f7f7fbb6ff8a97fc53900daa7cbc9ce5239129c8f65970ea632cbc548a9c53c14e2bd3ff799aaffb5fb47de8f74277d50ff111c4a17c718e9b9a411d8e420782d1aada693580bf9b18fa6917db7b9a41c1b258696b1b0bf8218fac517d85bb141a828917019b59a9c874fab297c040faf55fcb9bb839c4e7c70017d52731e9520e13eb0719e1273d57af378f126033069c45384e71f069ea3806566c1c7019a0ac91c0071c3341d114c711a5976cb06b2a75c0e864535862db153f031962b19783556cf1f60e6c833c4266997c4fccb3f784fdab12e223 (0x54d7d1c3d36bb34f8e586ff035f0318503699e8955edd7ebd5c4c4ad7e4b61f4d7b98e2b6b85d2e3017f0231f5d2c11750a001b8127a25c5ad70b8b0bf8918fae11750a0039df9313d731702817b173d557cc0cb2e315a7389eaa01c8670c78c9c9bd55c457415efcf22b816dde41c64ba834ae25c581c3c48146cd9ea2eae03b7d872b81c3cf340ee0d351eebd5c26592b8888d26556180c3405c3ea83d9681ba550ceda0aed540b0fa19c2e6abd977f2e3800a8f25b84c6ae82b9da02f10997f6afe75eae4a2acbd81973d5ec0ca28a09a73d162f7cc4c73f46b77757556a28007c542faaaed4035d241b325af01adda8a1ee4e60d3fc4b5e03527e1536b5e035144b5e0351dc1a1c889e56975d2d607e65aad798d6b52d9035f3aa935dad606931ca1434156cb861dbbdab800d5530eeba5c0d407c4025c2d780d46d96125a8003513194cacf70560d70b06f56a1ee659f7ea965f435f06ad0dfb2d570b91c0d401c5aaa431d6ab81a80507e318d222266553980c1ae0eb031cc5342dbca96a9a1c0d450e16a87f64952d570351c718718dc611e444caa6301838c2867e6521a1c8e06a2872b85484b81d8ce3b87a22068e65f8aaed6efa8de860245c331cc350c4 <<< 488))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f5522979653564d1b1c20939492959151258f248e4f548d4e1e4c8b8c8a9089231d8752504b21858684835788828117, 0x402030182008381, 0x7090687048685058403020083828101, 0x70605850484038382028101, 0x1050284038382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 0xbdbce7ba9d9de658f5be99e9aa7aaad1aa374acf1474a5a2b69af26e6358f9ec16fa67a6a9ea8aab46a8dd28ab3c54b456d3bc273866678dcb1abd9661cf60dbbc72d6c1df7fe5b2774053f488bfddf5df715d21ce13a9acb8eb4f1e803bf27530ebc9d65be5a439bf99c76449ef0ef159ce3aebaf15bf94b93de1bce2bda4ebcdfcee4ea2c90f3e4ea6bc21d79bf9b71a7499bcce1772f6521e376c7386ea9dad1e57e6dd4c522b009a81ccd049baccbbeb6c1e96e83a7ab2681d04a58acde2c1629b68cad31589b7d03d054f562d02a074b278b0b46369d83c92ad158948b9689d04ea7162e709d65c75e642e6c1935672218dc45cbe2cd68abfcf93508b70b8f384eaf1cf03b6e1ce370a4f8e0c9ce2cbf61b90756c993c595a621bb760592ad3bc7c6dadcd9ba61f1c37219e2ddc4827091695f1a9e24eab24cf9de04e88e257b4ef8f13a2ae4b4b4d2238fa78b5d10e7c9d22ebce3de1243afb5e63d8abe912bea16be6ffdc9c35f1abf27535e57d40bbcad1c6d4c7c6fecad224b3baef73c71e35e36d9ebaeb1c86f71bc53c77c7b98e9d48b4d09a13af9c77f72597ea57c6e3277b2f3964d0593d39ea75a71f1935c93dd62ada713ed37f1b45b493d39e27da1d68cad36f24e64ecf3849d69e0bca09eacb25a388c4b24d8b3e49e9b119ae649eb471f36fa751a2cdba4a09eacb265674a98f972cefda3511836c752b 0xe363e35fc58e6fda33bea677dc4b5d8c94f7517bb8cfb5e19db9c7891a2b55e18cee94a3adb6fa56bee333bedbf778fdc673819ac65787d29fb5e1c7185b9c79c58e15d2faf5841a3b567efdcb4f355fd59cf9969e6abfae5ce1cdd3595d67378db9e3bccfb576fa7efdcdd778d5dbe9cf99b5213283a9cf75db4d59941934f0cfc8e09e673b666db61e54eedcaf95c853e7b1b2d6dc5c3807cf63eeaed4361e76db95c8f6dbbb5dbedddbbbe907b6016e7124ba6bbcf170ca3c6461c7db774a89d42f5629e19c61ecc9a23f558418ac7d53565b7d93e246c2cdf9127acac9edadca3539c75cacd946a731e9178c4600de06fda59f41258937e535891e41b17a3b450564c8bd74e574b4f497d6d9e4cc9b936c0cb0bc87d8958a0b4e573205b013a979c2cd670742d0a69f6c6fa2c43d5cda3a46e8516972525a5c0d2d1ca0fc2925c9859eba52825b1be8a10f56768e51ba087ea93b45da3341729c9f1e178f0bcf176da73c58bb2d16818eaf813fc2fffc1c6962b24102fe1fec70ee23d46e8534869973ee506fe4fff9f2907784f9f2e289f1fb7e5f8fcd2ebf6120db099fffd8e11494e507e95cf33cc67f6893eecefdcb728f72e7c003fc49dc9b2292a41e67e28dfcfd2b942e19ff64f726be71e69fef3e1bfb1cd064e27f9e7afb40f3e4cf569143ffc9907019ae907a96c5dfba015542b737780ffe67fbf8b7967fdd) (branch 3 0x45e96d20fa5a46be50e4889ad81917c89efe5fd7f34837b3483c323a00f75cc3e81677c3714f7c6cdfdffbbe375f9e1669cdba666ce610d04f9e276ba520647336e6a419f8c78d9de7bfaf54819873a93e78df25da337d53fecef1ac4eac5d5d7a313605d833b06960641794ab0fc1e45f62d27ae0f2fb5ed3ea47e2d17b4f6bf0123cdb4911be9e510f548d48e04911b5c5c0074f2131e50249ab637d3ca21ea92236b8b801cee5e5e4fb1bbb0150c0efe95fb039801ccefc8f30da48af45980377de79c374fbeff45c0318bcc5e45eeb7f27ffefdf3e2e03b93fa0a4a95e88f03cc65afc17352d0e6e7a15fa5febf43cfbebd2398bd5d7d49fe528f07997793a89378933e4ffe15c07ec25f48bd14a5c00df7257ec0a4a907982b89cc4bd356a6f3570f454fb5e800b0a47e389e7a88bf0337ce2bd43021ff70afc0cdffd7605c032f122e783d13857dafc01c064b963d2bf00701ca0f3128f5eeb325cc4380e5079f179192bc80f5e91cc7fafb74fbb6df7305682f598c5c3ce1908e6af4d43a0bf411f75feb091c020a8b491b72014449c6bb25aa92a1178bd16601b154f024cafe74cd2c2a79192bf85d5a1d0697f5b9fe1b2d0067f41e2a5bc867fafd4b4b9cbcbc73a5f3fa6bc5ef2a799ca139fcb9f7dafd4fac7550493abf85c5a3a7926db72bee14932bc2bf6196bd0d28b010af0b8b03ac1a60d82f0b667f94365 (0xee9bf85fcf281d65ce6da48a4900d96162e0036953716dfafb5f65f0005c99f27bc7bc57005f78b3a7966a97b5f818e22b180fa273e24e7c92f60fd84817287c97c05f809225925f00b00927892e79e354743d97d02e91924f6fe8fd8c394bf0d08b725a5f317e61795756349225f84eb0b0a7c85bbeff42ea68bc975347d8fa024d60212e17383b1797bf9f8869bab51e5efa8ec3ecb7cae00b5777209b8f57e87fbef7d12e00be72fceb8fe4b4eb17d6680ef76f2f24beb2fd65c7de2bba98f434e017c05c7916269202f731ea2f80bf01a0b806811efffd45bc0bc05c17c87c97697cf4915d6f9a117de049d5d215ed1a1f5e40bad1779d8c61ad021bef2a5296aebeb45f2e2c1a378987b44e7ed975a1b69b381c03ad1a709a700ec9c340b00a7a41e91fa3e47fac3e80405c0d20eedb7c84ad63ebe9806f33c198884b5a2d02c90b45a003b25e57c80b6f27d64b5a2e038681601a25a1e5624b5c0d0034e70e7162e30f497d5f47fd60d8040d203398bb79aa6574b4a0e1a058b8fd68a428765495d2d68163cd2fc61c66decfdcfb7f47fd60c8040f607705e57c32a850e068162e109c96ae84087a45ec7d24f53d1f0defb1b5f65eda6d26c251827060b7b5f65e7f9dee3caf33c0 <<< 424)))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1c994e26561b974c969895255422579392949120238f1d1e51218d8e8c908b524b8924535088871f4f8555868483588a828117, 0x5010284048303008281, 0x80906880787000504868502840383828101, 0x60705858404028382038101, 0x5018402830382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0xb8dc2156b467aeca4689744cd44e6afca3bfebf7b51ea97fdabdaaed5fdee47a14faa5e45ea57daf6f74ffd1e3f5dd13e847a59224f894b1ef2705f17fbda6f53eabc7b51da9f7dde2fbd087d4fea9f6f7d087ebc5ffa3ef4f12c2693ff09db49ff78c9a4ff7e1332f179de6939c32974e61a92bd94d0a4c1a4f1e4ad513983c504e1be7fa29d3655acac5fb29fa4b9c27a552f7f496f809b65e2a49e1059951b404fdde0266dd68bfd925b65d656a754be1baa671d1569e95e7bd9c2f9e32b214a725bfbefc5cd6975be0be9496989a91d45691674b73eeb2ec67796f7f4c4d66fa4f5de5a67c5a1a9305b2b65d6536a754ea863e2dd24345d192326f529243d45fd99ef3324a6336529d52cb775d9c37c3498387e70eba8b934868bf830f18f065faece0f62e2ce6b699ef30cf4f6d73d48af9b6af6dfb71f7ba453beb5478f5c237da353bf51a954de893d3669a7f7b6beb6d5edbf6e3df74be89df5b7ae3da4f44efd4de897d3c6a939ecf51b05d2152f6fb4e7b3d485ccb969d267a245f44f62a26d3be364fbdfd7ce709af64f2f7f5f313dbb3d9a5b2ce56a669c31d1b69b37e835b31f9e9f2d69173f532817bd44c9189362b37defe9562a613b7db2fb980d9c08b697d276ff2d4c639cd27c86a4c16749b3b819acd33c8fb6c0ed6d8669bafd35bcb3de8fb3da4c1b7a5698df6da56b6975fab14bda3d48faba5f2db 0xfebdf253e9b616a6699a521afe9dbfc864a9cd2936e39b524e7cc12ba5276fdb0399a3f0da649f3b38f6e3759ed291767a9819e9e000d6e3e2cf5f8e78f9b207798d30ba0a6b073c7c426e17799ec1bda08dd313bfaeec5ef6c24d7eb0d62bb03d3c826fdfbbf741a3dfd0fe88f6c77eb0d62ac6f4ffd9a7986f335f879b64247977effb4f53c7bfb7c34f2f2e6743e243afec34fe0df83f4223dfd13e8af6c558cb25fac7591e8c0d640a4f81a360fd8bdb7b1bac193dfd632c57c0d09b7f2ed4b53a95c9da978884dbf96d462ac5ef349f0369dc4effec8ee16cc5ed36ffa4fdb4ff98bdf09bfa797f7f7fc3315ff49b75a8a35b7e62d8bde5258517f868e7ac26dd6a28e95c6d4e5fee43758dbb6a79827f4eb1dfbcc353f960bb09ec4f460e7cedb481591df0a643f590b25d84e9626bce27d18517bfa56bf85441130bd3fb1d4a670bf02b44d93aa3b130fd3fa4d3fb4c0ef4b2ac8390c5efeacd12f542e23fd24ef4b775bd3a582b07cbdfdf1524dbba94e9b74edfe712d292c062a6066fefb9c2580ecad0ad7dfeac9a9165ad6efb7e12c6496d6db49ffa4b1db5ad012fe2d9452d6e951426475adfe5098f606275fd3e779d6b79d6eff49b75a8fb53b7f9d3e5248364e9d6ffe193fa7f864fe94a7fa7f86b29d9a26d3bc67a7692582ae72bff58ed2575187ce3b495dc208eefa727bffa6cc2297d2ddf4f5eeba4c8) (branch 3 0xb625fad3a582fd97de8fb4fbd346092c078318fd40d309fb3b31a752f1c30b5bfca13033665bfc36d47bc9fd364c9d436775117ada512c15d7b9be877a7cba583937b6e9756145f5df4cd2513f669d28960bdaefa6ba5a513f674da5df4975dfa512ebf517a3be99a45c8962fa21f4fb4da2f44a1f4fb496e8dd5a87d10fa4787bde506507a460e2895cbaa57c63fa9a33347f86b7664947b144d67ba5fe51c567db6a7f86a6334c76a750da01ba38b7691ff0dd436d4da90193a8aadcc08ba036f31df6cce58ccd6dd8dee9f693eb7df1be893e90bba68dff8effdbbf848676df7f3142e34fa2358f3b5367da8a7cc71a7d5fe81cb139798efb69b3cd5fe8d61cc875a2533e3275bfceddf71b0a661f63df7caa39798bc898716dd8d46a98635baa63b730fb1e98e35b363dbbfe0bf58ffe17fedda62b1cee4f96fb69392ac2cd21d28d29d19ace3e62822ff8798a08a9ba799f449df314115495c6b47bce2ab1e2b72c7d1a741df494c5028dd2d38f2abfd25b4f16c2dd655fbce56a669963e8d3a0efa628146e969cd32b7fd31cad3c70cf3b534d3ecc456acf2e5a7fa8dbb9fb7fcf5dd57303d766b6682fbcd3fef5d99a6b71ee7ef0e71eee7e51ca6613874a8e73b7e374e7e6f699971973369e34d95c4e7e5977f73f497b93f94729984e1d2a389edf8e889fcded324b24e74d95d889fcf76b6f69a2ff6722fd753281 0xd3f7e4d139f9372debce3e5714edbe734a5c94d6ee71e3cde71f9aef0d8f953f5a2bdcb8a77ce3e2b5adde7efa6669afbe935e5698aacae9d26343af34bff4d39796bd263f34df4ae6453498dc9b92da6da4a3d7afa4556ca8eeda4edbc5e93b79bdff53c44f167773b3dd5befc03707bcc3dad7eac57be3dd3c30cccfb4a166543befb4ced558ed03b56ee77adbb6ebb9afb76f5adedbaed85afdbbe2fbdcbca2479022faa00fa7a2e5fd4e9794488ab2ad2023eef6979448f209b4f199e1e75749046b2b597f2fe51f7cd34956de1699a4edf4bfde5a2ff7b62d936e355d4773d543ae2c95454779f6b6ec6f7aa4cc1513753f79574495ff7eabba7fe957449f5e7673b4cd35feda2b3f35fee598bef2ae892bf0a7dba03dcbca2457071beedba7ecf1fb979448ae0b53bfbcc5fa0a5e51271bcacea81ae7d7f2f2891ec13f6d154f979449c3bee6e5c5b4f454515bca248b1eaaef4b9a823ab8be622aed4644f2d0fe2a922553ab55eae498aa9ea65225ae3522c0c9397f97fe04f85c27c564618358db8f3c0e5d3a9de70fae3164d385576f9bf4e36985fdc69fb93ed5fddfbc8a16c499e548a4806f53ffc03b02bb87e6815a52724dafcc0cc0cfe0ff7efea45240c67b0ebe2f442fc31bb558be837d8048a49189f821ec2a45240c0f463fa2f46fd00914927b48a48177a31bd17a0e6d74a693953686f53ffc03b023f3)) (branch 6 (branch 5 0x40cd2b7d17e7d7c3f3f07fbf7f53e98cf6e17cde875f84fdaab7d06fb7c9a662fe087ba6d303d18de8b51bf5f269bda6d2ef44fe8b506ee127af1bebb2f82d2156f0347f69ebc6eae6140362d9e00494ef75be949d3327a7082d70a7693f0a76df695ccaec8aa2d7af491b4eaf57f0a5601bafcfa707fa7e9fa01d7e1cc34581da773fec3b15eeb962ac646fd7fed80b155c823fe80fe349dcc34797de13fcb546fb61f0716c10f7963700f46fd60921f72c0e62f1fcc058a9e83a6093878fe0d50762f730d1eec546fd0ded8cb150781a13cf1e13b6e1f4e1e6223fc4f63f6adf9f5177db80a6032381cf096249a05da09cc4d32220681613841e09d3c7fc5f633d45f764e9243fc54195dc2c922efd65fe68e78417a7751606370ace9623de679858f2b196437464e0377fab8798e8ebebf783ff10ff4f6cc59ab3d02de1278374d5e18f0b70b31f4922e7832a2df0917899e62237f8aca6620d7dd0b4ffdd539f7fee7dbf76366af1f1e7065b91df5c9274f5bccde042108f125d5596f3271cfff8effd814eb819e96445c4ab2d647a35340d74a6d04d563ac9d6be06821278c53670c41d0a84d0ae6a440cce90ab17d0037afb9f7fef434e1e1eb565acc7bb3bd19be8921e1c922a5a596b31e78f7697a0d8199d9e9c2b5662c6f4052d23d16ac6f4048f45a807b6f4a6d2c458de82bea9d38055ab2d62680c6e66224de9 0x27ac7524527a2fd18614ba62e997a1605ab3162a0a9b6017887164fa922cf52005c3a11b0e9f7fd3b0e163c54db4944c2c6d71f5de53aea83a48316a9d45ac5c2f51443db166729f267813162b56bcd7b7ecb42d1adf26fdd8010b18f6d0896abd075f2d0b46ba76f842c63db274b507afa5a168d7b6beeb52e1def3afa56b7e5fb3ae93165ce5a7a16c054fb880fa5f0bc75dfbabc7fb8757114cb4e6e8cef265a27970833d99d758edff8c7f7aa73effd78ff57ef1dde117cf33ab779e140987bfdc48b3149e8cb79b56ec64f5b302d0c975e7c381fac8834f963504302d1af307576a6843ae2bbcb2e0e1c0d3e59700043d819933da09c46b154fe891e6e1a592b42007ba6522d8d080cef7030b63256476b8a9684157889ebbee76a4531b22b31a17a64d7961f637ef19ea2f42d6029dab82cebb8d935c57396378f161d731beb06754bf06478327c17f81b062b189964e5999c5731f27e4df72eb0ee16578bb9307db1e8fbd275443c1c67d4a55004de8fac1cb8f85a4fe3f3fa9d5ea781f6fd6efb7aa7a7c037db05e887baf537a1e8dbe1f000d9869c1b8fccfe7e954dafd4ca6d3edfadf546fb7021ee9bd13a36f87c005ba8dd277c86f9ca5ebe7c03cb4f09a9f1bc74c8b63e002d9e52387d767d5ac99a42be1f559edf6801f5130bc3eabad9025cf9cb98646df001bfc1679087de957413d8fcfb7611168db3bb1) (branch 7 0xd1b7c3e00ba2d7cfa4903efaea938717f8df42fb7dc6df0f8079d3d45be2087c037c25f56b4bedbe2e929c098dbedbeb93135894e5969f73e197d43d2d2e7c3e01afb7a4db80cdd3efa627093349e53fbcc451b7547c039e126c9afb5d1f007dbbf09c3cf2f3a70f0b3e241be13866abeb84bebf0aca7c0323befcfae43e99516bedfb9d06750b997d591813e53fb5d79725755abcfa5a5cd4e00213e5c399cb3dcbcfb09be54f7c01a3c249c3cbaf4e5a602b2813d71fc2b681e959968afac0d169ec4e7c42cfac14feef87c035f35798ba7df52d140fa4de92fac0fafcfafd03613641b7db6a6995a7df4fae0fac02c0c4594be01baebd30ab897e5164bff3ccd595c294052e3ce6375494f80415b04cddf9d3ddf0f8df697c005512a7dce4552e1f82ba80b35e37f5d3a160e9f559edf5aebd0bea16aec0638142c3f25f0aa67f156ed88bee3a6b97b2fabd9f5b1f7e3ea6e902df0adf3457dc13fd0e82cbdaee5f0019b9c602e00e7c3850b5f95d9fa19060c35f0a7ace1763ae80f72fad9ae8fbf18facf3eccbeb8779bff981c75d981e02f8775e07fdf29cb9eac132909cc5fed95409859568ac2b517dc14de8bd8ddf2b5ac03157dc14fe8b1394cc5f579f1b369515b14af371b1bcf13f5bb07a40d77dc32f32b72bf36eaeb72bf228d2ab5bc16e15645745ccdacc5f598b560f306e7a3d075cdcbee1922bd17e5819 (branch 8 0x59f370a78e3d8030e3c78012e3ee580819f0062e57e75580b0201b2c2c7c0037404e11baa5fa3eab2584bf4ae2b01f56b3e005c99a4e11baabbd3cc4b1f002efd7f4977815945dd81af8531175d5ce9b70a88ad4fe7cf2ff2ab4fd0bd9760f3b5d8ba06034a25fc24a52708dfe97607c039e12b242ec03658f800dc97602c01676f66b97607d602c0497607d602c7c0177091f172067f4bd97601605c9640c5d80b35f1744c5fd1723e901587e7cfac45dd8bb93eb80b878221545b0bace4f23eb20b43eac657cf3b8a55e97c1bae3bcafa00ae5db1f7e01f05e50699de1c58ae4be0c785d7b16717eb10a77b717392d2ed82d85fa3ef4020eb9c8b602bb1f42e1579f0ac8b3dffab2215b05d251797d74e36025f055a9da9c31bc0425c2bb0cec5c3cfd9c1ebedf9d6ed5eb0bfad04faa2fb1eae20354ba8122cafab581d522c9aa2f0c0cafcacc963e005af9e9ee9c006207de22f874d63b0b3799512fd163e005db9f5bb71692bdaac0c91762f60158de004922ec5dd88d9632b8551aec0c1d5591a22e1aa4581f6cb00cf8b613a6ff7db2c05e3d25f5506d292b22ae0f484e17db2f64580bb017b2c7c3562dba7097b2f65807d58c46d81c2492ec059720670bed97b2ec0fac058f862c56e9c25edf580b1f05fb33f848672aea96ac81f405c1faca51ebf3b5ebe51c5db4fcf59abe4c597ab9c96976c7d6c7de98d9103e (0x7f59cbece803c0cb1324018fe12cf4b5f2abd12409a6fd6025af946a682e1ac6eadaf764646655e40aec040afd06df6c8dabdddf6ec5e06f003c6212212ef45d64762e0c559bb2f6212ee002fd31cabb8005c15fa30387a57eeafd1f6d5d807a3e05815fa3ecb1f4aec0cae56103e00f7993cb79e719d5254d0080b80883c4deed32153adaa9a643a2b57fdda64b42f7944429bbd4d169690ab480b1f12424005792f2fb3bfcab4815d2515a90be4b485587783e004370af564855acb59702b0800425a1a2fd2ad48a40045b85bafa4649148107fb4a448002a8300823721482b0b0058c2e60f20e79d5253a0101105ffaa850966d54da14ac07f6cb9c84b48480b242424004992f2fb202db851de4b484a120ac202c02c485f21d17e92d284810018ba7d6e16e2c7c30f9a1cbb91f3cea929d0081f40be026d8f9b855ee5f25afc482b080b1f062ad2d7c865f25a90202c77999cc4e6473de79d2f97e2b0b1f1120491f850ac202c7c3905c6a8dbed97b236c6c1b84b874739171fc9f92715cff9de0 <<< 1000)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f529b5856259a9955201c515027969597949893241e1b549023918f4e4d218d8e8c928b574b53892688871d4f4c8522868483598a828117, 0x2018405830403008281, 0x80906888707040005868502840383828101, 0x103070806850584830402828681, 0x2010384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 7 (branch 3 (branch 1 0xcef3a83b21e092e34bbc4c5fa7450a874b5533c2a8b556caab3d61a2dc797c5f584fa4c715b92ed712fc584d89ddff7ec8ac9e3eb59a0ae2d37df1a366d0ff526a7d11f4545126c08f46da6a4228664a1ed39764111244219250dea49cab4a4d8e888e206770b63221f10244e9285e9c5354f128c54cd57fd5591592ce7835b15bbef8cc66b48f525c450ce8a5c49a90d69a72a64b39310d881992792a943c432212ee1621110344e5342f54edf85437c376e190efea165eaa5bfb90e4a616159c344dfd5ad617b9d2a70aefcd65876ffb72ec2a43aa6d7fa8877b03f974a5587efe5d633544339092c95495ca1d2129dc84989e2885c6a766f4a95ce4b25525729094ee4c4c94a0beaafd5d45caa0be95ab8d644ae895f97201e2d7a25f6e5263d505ff2ff0f2f474effab417be4b02e3ecd8d6c497cbd18d7300cef545e55f3de52477a1d505ff8797a3b93dce164bbd94f97a33de6f4ad5e9252d856ebe97abd69ab0c58c74129ca0770bdaaf0ac7a64ae7933934950a8ddd144cb0beaae7c9905faabf545ade8f9743f97a3d505f32d3bdcf59f4d15e93b90bcb2d7df08f82a63ab58c2da2179276e74448a5756c171f1898971373a2435971f234db6ffac85c7c1df4b95ee6be505c3811137d6fa2c889be4a75854c50b39f11244dfd4ae1a243dac2c2a852626f0e96152626f615de1c2c2bbf3843596524c4b8616153 (branch 2 0x19abdca49ee61550550bbf985a177e70b0e96dd877fa0bb0aa1487e28be0a7cef585f8af6b2ebef2973458c866b24b4be8a5335c4526bc87723c4e426443992d2285524bc84a6521292e21cee42526c432271ebd38a9aae2598ad9aeffaaf32b261cf156c5a6fbe346cda19fa4d4ca23e8a7c49ad2ad35674c96736224885325725d297111c435dc8886442a272a42fc57b5589615a94bedca4b4c7f576bd56a5dcc7cbf287b25a17eb0219cb89bfaa2b23b99559e710efced765377fd75f9d64263aabd7c1779dfe1e2fde774c3f9dfb42ef45a35e2dd5f5573a453326b27129a9ea35329ddcd5244f1842f834e9af9e4de4e254eee8d4d1326817a7cbd1f545e55d6fa7ac3c86f5c69df9a0bf2f46faff3bfc34a36b4ae79c7875df87cee2e95c3f8faab87e1fe650bbfae33cb2cf2ef2da9e55ca554ef6ab953fbbd7d3cfe768f71cb93e2e37b5de8b756ac56a8fa17815ef4fbe529775addf9ddfaf27dafaff38a54b0e2577a95f96b434575f94a97784005f5e52a59f7be5d42fce3dbf282cf6ca552b5c585f003ff7dbd3f9ffbe02ffbafea19bf83dccbe84fff658e97174617e545f77ffbbd17db59c7d3b8171ae4641a41e571ae45cceee05c2b8971ae589c41ebcc17fed034ff43fff9cbc862459889899677432132152b994b674bbb91732e788e889f7bc87387f6365873b5fddaf9a543127905908952d9ceeee4 0x899364d7a63b804ff572dd1dc53bcdfb5da57bc2fefa1888adf596bd1b6817fe53316c48b3753112ce95722e7642242655f6743ba55c8a988e7896b6278d82f83abf8fba01d6f721639bc888c84cee7642242a5742e97752af5c8b9e2721617c3c447fa27b9fb773b18a7b97c3be42e17d7f38f38cff4641c9dce9f6b2f7e46ebfc76ee3e3f3f4878c8f77f444bbe7e1357c6cd7876eef5e2bc9fb0bf2affef2af4efdf0be1fc8c2fd55fcef912d7c49fcdfbfa5e5de89c38eeec7cabe366c6520f2ef528ed6bfb0bffbcabdd1fab767724c2f895ee2f4ec777a3f70b763bd2bbdfdfff9e0cf7dc8ebbfa5be9762f178c2f4bb178a8ad6f15e3d942f8ffdf76379ececf792fbe188ec0ca5e195dc9ad94b937b8cbefe52f4721c9ddc4f147f7e8fc254311f6bf9ddecbe57d3c4bebcc734fd3fdcb1230ddcd12790792204ae55feeefb5fcb9a27d823f57f5a6d61e61961cd8ddf0cb68e013d6b0fbd67bd258a3ed5a329dd6e4368fd1f47f39f11cac83483ca862045ccee1172c48e083d5e4942cf74ceba126b6ac759efc6fd433537a3e64f27f20d2a188865395dd329bd2e89cb20addc0be1de3bceaffafdf285027bf7e7fa18af7b43dccb5641695e83f5b112d78beebe239bb2011fbf2af77732b5f0042d2bd07e96b9632eee67e8776a51ee977c8542d4bc7f4b9e27dd2f7beeea17d7de58ba574f65a5e4235fcbb627)) (branch 5 (branch 4 0x3d8ce88ef893efea51dad7f5785f5f8fcabd3ba7b5efce16f76ef8fdd71a5e311071cdf3d1afee7621567a89fa3bf1c5f3111571bea24ba90fe63977545ba288ed5defdebcbba21184c32954495deeeaed1c167ab55121eb3d449f0a5dd144c9d85b857a5aef4e5ca986169542e8ed6c4dd7c4d70b4aa177bdfbe16b554da96f2e76bdfee6eacf512e97577fee31d8e8aa7d7cc78ef0bcf1e3e58ee9aa2aeb8f7edd576e8222a55bc7adfb674af6f41626fae1e42ceb7dc42c4dfeed68d7ba1626fad358442c4df5eb44bc626e822432b78c4dffbd6a977876b4ebcedbff6b5ef6f189ff59ea277a99e3137f31d6f2de56bfd785a550be98c7740f985baa26fad25baa26fada96ebb6f0dda97bda577931b0e9ea254b3b8e23f222a89ba4b7aeea8aefffd68ab20ea254ae2f5ba989f7ac3a7aa585a75352a26e1e229888dd5a05874f4a89b8789e555874f4a89bc30b0eee8faf5eb0e9ea95d91375312156561d3d7644dffd837ab0e9eef53c3027d58777e6faad43cc2de0bb2243d61d3d44cd53d626e1e212ff2b0eee1e2737ad66b6a178bcf5874f54bb8788a62790aa83aa57644df5917e8ab5561d73c4dc3c4ab12a733dba2ae489570d0e9eba552a07b2f1bc1245be9a3663f47d934dafee8dbeaf2f7179b8ff1f487c5bcbb1c9a6ad7e5dba46195e8d77efb5a46f1a3b74d1567ef4c7f2ef8ef4e6cbbe4d7dc7f77a 0x72e48f4d55c5b46eadbee95be0da7b81c668dd5cff3485dfd7451dba7542a91f7fc16d77138f5a6e9de9c79ec4eae7f9a42efeba28edd42a9177fc17d5ff2bf4869b89bde7ea5fcaf5fe90ab9b9b46ebfe9def2c6dd53ff05f57ad9734d71dbdbc9df0dc1cd4ace9666de7ff0e8afba79ed3b3a799b7169fb1dc1e9c3efffd3f793b83d5f7f57223d55ddddc76f6b6d25eeaaa6e2d2be9eedd2cc58f3c55ba565ccaed2b70ff575beba75b70c74d6afc7fb17eabc1a9554f67a1df8a31dc0fb4f001a6005a7fe9835e9de641255ab8ddd7ae15c4f2fb5f0c1ffa201df6f0131f8de16ebd70be5e845fc05af860ef902d7ff2d7c06c7e3785fe8e2e5bdcc90fae76b5edff5d6b570b8f265afa7cee5e363ffa2dee76beae4db8d8f685c594b7074f56cf17cfc3f82deafa0c1df99dc1d3c6eb8f37c77074f1d7fe42e737d5e5f1d7e329ee001a82f083e1f9c3dbaf5c2b89d7ae08799bff2bf4029baf7ab63cb60eee123c7c532d9de03ca42ce8666febad0f6bd61f5290a1e66e76bd73c4db9959de10b77fec5fa3bb84cf18e5b3bc07941de953efffc9ebe1fe01d0f337e656778eaeb7f272d9de03eaf757dfd5c88f32b3bc4baf58777ea9f8caaa0ea1487b2c3d0ee2a22dc0b783033b45bb019abfb73d31fbd7d67d672ee775f5635f75b4e0c0ced3b9ef555e7de4b77060671969773df16ab8b707e30dcf71613dacf1c0) (branch 6 0x17c06e1ecd7176ee243f71eb59e3e7bf6ff6aad6788b177f99ed6788812c99bb859fc04ae60ef86209bb8d3b55bb0444cd9e7ecbf1a052e663c6be66ee44bec69bc6b577f1bf187a86e99f2cb096e29767efe374deb72fbee59fbefd8f7e9baad7ecbf05eb76fe4dddeb8db4e6f59e03ab1acbf09bc6e5e48277563635de24973f65a5f8c65ccf9b2d2fc7aef5c771de31b83c6b5765f89fcb2c3591767f8f5faedcbd6abfb84f8dcbe39e2bd764ee946876a42fc38fc44a25deab2d2fc077b2852a550a7a89ac033d992055242111bda6aad25293dcea4812d53ed57cf8af43dff3694d78bb36bf7f866ebdf394af2ef28be62b4af96c27fcdb3b6d846c73692d43879877ed73ff06d236efdce10f3692d7ca0ef96cc7fcdbde41dff368a5df2d9841cd8c26b9a4a4f86bc4cda668d89984d9b5026dd1734cd1d3799bb6c46eaaba4949f0a56bc4eb177378968a79a656c4f13755593b57cd3317fb03b0b8d735fb83a604949f943393a72527e382ee0ac52527c2688aa235e6dc949f89663799b62527c2288ae23962265af2664a4fc94949f0a622e8889630aad67fccd3ecd7899b4cd1beb6e36a04dd34cd1db799bc6c46eaeba505952d789de2f26fd3515734cadd0445759315dcd33103bef8dc0cc09f657fa414fb2ba383a29f653110446bcd89ff934c6f339f64511744724440b5e4c4ffd29f65511c11102c7ec42e 0x3fd2db868e9705c4e995136d44c43b566db3731debad13de571fc74be6d71ff2cc2e3ff2281d5ba56d2968695b4a593730839b7edfbab5dfabcb61b636c9d85a2674d136ded3722e6dfb73b5a96db616add028954e8eafdbc8bdfa17fffd3b01f987977610b1879c1df43727b2a26dc1421f6527274556b9172ad79bc702de67702e455ad793c95c0b9556b15e4607fcfe1b61111cd9f361ef624db43dfc22db0d79aed8a6c63799edc1ce7e74f30e05ce9ab5e4b89f32dba38de7426ac46b82fdfe7e7e08c2263fe315d0b5e625bccee75d0b5e422573ac722217dec3f9c38b1f89d70ffcfdf630e1697e4ac4385fcfcb15b7b91f30a98f7c7e8af3b4c8789ec3570f34c23a253cfe1ab6bb190bd7f3dbf7c861c4de8f29da225e6d4ec54dfb19e77fea6dfffcfe377cf7c308e8e0effbe8fe4f392229fd718509dd6bb5772d790c95d8b9175ac29e6f9c85d7df1fbe4f299916fb8c9f95746baf986db398c3825b7e3a176c7da0bf7d2c64435f6c7feb1f583919dd7109f3ea44fabedfbfff609391c1cc3939b53b9c2fefbb5bb6d66efd7f3871722ef6dc8bbf9b51a2197dbe61f7dcd653fb1cb87b5ff544c50f84747efe5d848c63f76f7ded7fdf5f95e0b1e75babd3aa24ac60161aed4776b17f7f4b1dfafe71f90beda47b7e122ad1feb8383a93f851b091c7ca1f8575810badd4b79f0e2f4eefd15cf114f36f39dfea))) (branch 10 (branch 8 0x6221f23a3c5b79cf5ef72ace988ef88c495dfbfcfafd794a42f56629dd11eb109f36e9ea2885eae1c7d74ec3c3bcebf752dba2231820d1b9836edb5ebf75290bd57244612f3466f9cc2cd5ea93ea3c2deab466cf67175fb95622ca52175ae74a6c85d6b9d2bb5ebf722ca575ae75a37fd657a529094e087d93c305cc9359be766c4f8815204cb40c51267a68d02d54a0ab46819a64cac0dd4b85d169b7962333bc19fcc56f330adee621e5e952e45bca52573ac47f6f2c46087fd15bccddb7b985797a54b794a4ae4589bbbc10c1b47ab1fcef06cc4b6f2c47caa67797e8f3e64ab9a46595cfa3b96f3febb3f0fa9e09e70e13f6e0b1a85f7c3a7ce1d21f63995e0825c547b484513f39e3fe73f0ffae09e67a43e7358e6549a5d428fe5bf7c3a36c2413ccf870c163732bc104ba852e1c23c67a97dde38854c048854b8a98b7dbe67f376c79ddfadd5e936f5933745e738e2fbb5f1a6f04301575a4c421c2a4a2557833c6c6976f8b630554432c9f18d8b6221d6f1c53c7c63963cd8916b78f873fa6d99a010f0504421c2c4a646dc18878b83370663066c3d3b4db8310f17ec134c61bc357ffb70623066c473b7062186d829b7653eb95fce0cd877f4f40bc54db5930f5ec1553dbc3c7ae61abffdbc3c30dbcaa413467a2f4f1016293222a5daa06ab78ae75cfe209aa28811752ef4a73a9782bab732e6883897bfaef4ce1 (branch 9 0xe9ded23d6e1f91ef49b715d859f1078083ab0e6de0e61d0101dcfabb6a3df31b7823bbbea6f1b5d182a5d4aaf0d71de63915115877699fb32757eb55ceae55719276ede6998901f9df1ba977a3bc883aa87d0778aea55446bcd81aba937e2298de67357526f876c477c43d6b8c18c33d2ed7ed879fe33fac7cfd627db4767a7d9ae3bcc5b4cfc7159fc3c00c9106998971f9df1bd91de45d550778aef88d79bb3df3476cc6f339e9f675447b4454b5c60c61b1dab00bf3fb3bf3f41783b0de5b6e1a754ba96b8c18c72ecafdf0de58ef17cb8fd3cbbb58fc5aebf763295f68f61654f9776e0b98f18ab9b59b9aeb7523d6e6dc35aa4672ec28bf7edd47258694fe76f303da7bf1d6a43b7d5e5b1e177e786fcd9c8c058f2c7aa9f544a96d20e18abb5958f518f5523186db39b7edced63dd33b51edad63d809b616b3d548cd075e632389ff76350fc11ee99f1c3bf46630f61be179e322be16bcca0f501bccef9478c7c2f35ae30630afd607987f328529047baa8694673b533047a217755d632385fbff8c1823f23bc56bccd3799df2b5c60c63935af360f58c5629bed87bfde3abc356c7f85e6c13e1316f967cbf0d5b5d8c4e5fb3ad7fffaba6203ddffb1f5d10790839bfbff05fbded103fec17b6feee8fc5b78c3d7ecabb4bffbfec12b9a20bf99df8bfd7f20016b8c18c60efce85c1eb11eea98ef2b1e802ab1eea9f8b 0xb79be790bf76bc0773734de6ddb2ab72ee33aa5ae30631870b33e4ed718318bcb0bf5618f53bd5adcbbd79bef9bdf11de29be7cab767a1fb63ac2fc1aadd96fc6e1ddd961eeb986d89bf1b0bcdcd632440d7ef9aed98a9f2ac7b6361b363ab1eeb95e306750bcd1ea960ab18c2db0f53bac2bc1ea97956c36c4cab9b53afdccf8ec47aaddfaf37fe1e795232d52ffe6d46cf777eed7d7b2c1db6dbeb5bdebbac5b78dac32dec60c62be806e6440f223d42e9106387172da3fc388f50a77620016b8c18c3ef9be65d7efeb1f521ee486392dd60afd36c4d77ee67c1eb3579daeceeffd62da50dade765b8c985bec18790f7cd7759cbca9d43776f43efbe72f31434035fff1b754a9d7e2fbb5fdcc84d576731806e72f382dde17d623dd56b2beb11ef4bcebfc0e7cfa707a7cc4630407f35da81ed7cc4621b5a8fed607f3f85e69be981ea3535e9103dbf9cdebfdccf9ee67c6b8f00fb552e467b7ff3b3caaab92ac3fd1ebf2a88e488d718318bf733e35dffe955878076afb5c88c3b92f765a6f86f1c179ee3e586bd23f314df657963fdb2eb76ea01ee1b1fabf618dbeae76b3d2bcb6d0ddfacf4636f5b55de5b1e330d8a54218daedccac78c2bcebf6db030ce587e1752cb8ac3da7bfd785deb23dd570bd9e0d9eeb26d5c3ea5d79f3e9b6126883dcb346b393d19c173b51f29fd205a6c7aec3c667c7b0d7ae2a10c82f3f0)) (branch 12 (branch 11 0x3aba2b1fd8f7f43c6150860f612bf5d6c732d363c666f5a15e60be3c0eaf2ac7f63c615e63db4be7f58f5d878c19c01bed1f3274453e3a5e58edc908ac468e8ac54e6e214ade460c61ab2d75ee6f92b243399dd8c6dcb659635366af36d5d8cc5d4f7dc4ff62dd1ddfbad1d5c57961f56f3875ebe626f058657960dd8987b1d6737eee4c4379d31478c37c2971cbd60dbeac3633769f3e5b1b8d5d9aa765baca5b53094b77c1e2a5939cf5f2d8f18e2f19b5d8f198d8f3ad8d7a42edc5e0af5af3e6ce25abc06b911f327c452f4c0a7b716415b8332bcb1a5c1e0751d5b72d6ad3704c61aa9ed5b8332bcb1a5dde1bb83a7ca3e652c470a727b578d712ad7678b1bee5641b95e414e40d5c4bb1199d57f35b6807df882dad81c42e86c068838990ecdb8aec3c244098083ea56eeab82b8ddcbbbc0ee12f15c0b83c35c201018c33881bf76bfff6c7b8489c23bf1c5b78c1018c04f9e42f9c72df9c72df842441dc20318099ecbaf484062ab7385e90858ee333dddfbb5fb5fb13dc244e38b6f1b18ee3185be9c1cdf3585e9ed7e44f70910631870b4bf0631df0bd3975f3fa42030267b8e1612230db137385de909a8d7efc23cf0c89f5fbb5ee0b6434e5dafe1c7d51317a0f76d9b08eeb0c615737cbefd721d613003c02a42032900980080c630704ddf04d4609f07f398584c00f0010b09801e0079ea4fdd2fc6b84c03815 0xa8c59c677c5ae0427338b68b63d76b70dad8efd63ca04aa3b5683d76098c4afc7aa909cce7bb96c263078cf5c13612c1d613183c63b7559809b6f0488eaaca12458f21f00ad594ac4da5b098c1e30cf01220e25ace96c78c1ef5aebeb777d19f013b509ccaa52bf2f2427328d5ae75a69bf6d877cb9a54b9f81de7f3ed9881f67c269091467cad2126c267db319e2da20e23aaab6a96a501018c0446c6db5fb7dff842017fc38cf76c67e3bf61eeae6dd57bf0fcbb79dbe96d8a020318098e1e3bf7c17ee12f00e97b1376f7bbcb825d86d46e4705fffef06095962aec2de6d86a2274a65f073f9e5c7120bdb87761cdeb887d71978c78bdac318c8b8595b6304d8187ba68614c25f5078787bd077c58999bed5d6e12b0012e50c397d71ebefe12e50c0f53ac7b033cb9be7f0bed0996e1097638bf85f6b1f70bede1607b132ee6d87a4fefdc770972b00130055ca020eff5d7584c0157280830e8b3e39be26e37bb2e4be07e0278d2b5496d1b3b51a93d44d746ef3469a93696ca4ac604c6392c38905cde06e97b23ac2abe8f9ee8d75d93d8d7470f8422352c423c1ffb452b9088d489fe33ac31da3606caa235c774778a56102690904385bca3f3da1344f62b2113be14772b48491e91534408454710a888f74cd107115552d5181018c148446b3e3bd68decfdd51117a0990475f6cd1c45dc8bd2ef48f001018c158e098e) (branch 13 0x6c772cc28546ae51e58acb04bb1c655fa351e8b8cc770d6b46a3d0c7cda8d9428747962b2c132c55c208b9b61a9b3a27bf84d848ad2328be723d918208f0056011810607f027c47f3e8bd710c75fa4604186dc971184bac16c8fe778584db187b0354c3d23afe169555e91e018479e936b46a3c01580098046040604f857c47f3ef5a35181061b7243d4645cdf2d1e002600219c6768d47802b0013003c0040615f3aeb46a3c004c00f0010195fa34771968f003c0040625e6f85f3c79c5c671bdd962af0de02782bc72b7e2b9c8b2a2dc5c8baed8dcaafb64efe37321164ce17a6d86a68715ae851f0446b26c4785b39b0894a34263078ceb97587120babc28fcde0228ebdfec7b0904d292c6154750951d7f4deae4698a3c8308f7d4bed8b94aa3e29088d6554441e0efd8d1252111ac893bc6757e7ed1a7b3628f74cd11054f1183182908b3ab1d68d3d82d903e21f53f00783182b1cd8ec99856cee4f4fc01e7d95a3586d899b3dde165658fc01e0c3f65645cdbee96cf51e00f11831d3e827c3fe5667ac59ea3c05a34ac01e230638f95f2ce2fbb2c41e1bc15e32fcfa55909138c5159b7dcd9eb469e95bce1926359844a51a781019678c1f50951d6d1a7810b1a1129460cceb68b6528d3d383c46143099291acc2df5a34f4e0f185b61e39b1dde15da34e0f2ce2ca4f4f1181b9e9ce0e49c5f764e9bc3781f827c77f (0x8aa91acd9c5844a4f0a33aaa7b0894a50e0f118501060c51a111acfeb3584528707850c1b6478e098e1e39b1c1f9cfcece4fc2e0ddd9097e1bc0fc04f08fc05f19d4d2d8d08921c1e230a02031127a8d29088d66c6844e0f0a020879ebca79c3c4728e41c2eb1a48788c080cb0a12250f118501018 <<< 3160)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1f50249d4d289b219c9a274c981d1e4f259697959994225259924b5854908f518e261c1b538c8d8b918a938956572055234e868587845a8388828117, 0x50085040206018303828481, 0xa0b098a070806898887030086058584020483828101, 0x103090b0887078606858405830482028881, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 8 (branch 4 (branch 2 (branch 1 0xef7dea0b50e293f2f54ba26abb54fd7f6a1b7aced54dfdaab3e20d7580dea7d568aef59b5add40bacef4e1d78b84eaf81b5ebe31be33b5e1fae300e837696fc82e4da806db54ddb39ddb7209907c80bc4dc4fc85906c8dcc5b320191bf236e4b92a7e5ea9b44f576aa3afed4d9daaabfb5767c42aeb05bd57abd165eb76b9be81f59debc4af180bd5f056bd8c637c83b6227ae3212843b481907c9b5215b6ac6d9ceedd905c847204f13f15f21e42190262db901c80646ec962687e695afc6a8cfeb8fdb5ea98bf5c5d1330e98fdb79b5fb6bbcd17ccd175e316dc95cbf16dc9426dfa93b59053415ca45cbd203b55b57cee0213c57c59cb721b16e4041c8164a54c3f85569dabdace770de2ce2de44620a1640f25701fc38d94fe1c6e80ff31aa03f871f55745cf8ba559d1d3bc7e1704facc309aa2f7e40e9b18c6b8b88593aa9dfc2ae5dcb45e4ba2d9db888af17f1872123b111151b236f50ad3d6e1dcbc5e9db0db1e771920f18f19724588c8f90864af0fe58c6b609fd58e8cb290224122dd01fa67463f8fb1cb1efc58eef363c6111f258c37c072651a7123d1032514f80f31eb19f8d587f2c63f8ffd936a023b3edec1bab09eb669a63f1aa4b82c8dccddf6d40477717211ea29f6d6ac63d70fb6a031af0eb4b203ad3eda80c40c80f5587db5018d74f54da809262dd933a6fe29e9eb30bf4f6ba54edecb51855852 0xaf51873adb9bd77af6eed185ecb6cc7eb39bbd7b46ee235e3525d5f377a1ad7b68c6f9576d9ba847d71bb7508d0af696e4a64db26ea0d6daf6e49ece5ba9bb724b216c833c5edd4e336e796e47c85721262dc8b908e41b274efcbd53e8baaed57f5fdb0b3b5657f6cecf892aeb22decbd9e8d2f6bb6c3509f59debca578dcaf57c4ad7b88c6f9776e0a66e392942fda47c85b26d812b6d98db39dc5c857218c849e2ee2fe49e42f90662dd908e41f20b92c4e9f9a0afc6adbfae34cf975ead727e95fa8c1b9d18446475bbacb7e95fa233f8cd4f5ff15dc5eaedec3bf80ac45c9ecbf1a19efd2d363c72b5d1b6928edbedc73b934a25de38e39e4c3126944b642f929690fe2d74edbedc73b9778e38e7930c4a25b217c9ed69ec74b73a3a63f2dc59f712b92cd4dc5efc93e8984b3d5a6fd8de35ef8ecb6dceaeacc37309978e78ef92c994d312c994c6425d4374f7363a8d7be3b30dbbd3b79b7bcee6938f1ef1f72653ac4ca6f21cc943a87f1792bddce3c7bc7dc9d626d39929809a03f8e99bd475bc4fd3daf47b138fbda7a3fe901fd744e8c6c80fd3d1f7d33f8d96966dde6c7a459e78fe27b254ff7f1d78f4002ebb52063c9f501893eea013c1578f4062ee9a71dd09e04e05e509446287926c3f8fa45ef353f4e3bf83a71bf1e901f8d6137f1d98134f3d42c49744b643f9111a29fc64dd312d93c2937a49bd718fcd) (branch 3 0x54b64b30eb19fc71aa7b3f8e3d69fc67989fc95467f1c7e65896c9377c924d3ca1bb95c881910fa8a7c93bc7db127a49b5631eb87c924d8fb726c6bc3ad2c80f9249a79893c9553e4d3cc49e4bb0fc4df574f744926a1b1fc68c3d9a1b12d6d5a7ea77b1796619f6678bf9274ee01eae9ac6baa03ac08dd3cff740dcff481fcb0b24bd281da4f28ced5edfc77464f3c7e7e8814e083ea03c9f5014762693ea028c8590f64e8af7e47fe5cbd3b01b11cee7947782382794862793f911f249d4d2cc2a91abc2cda9a0b6936fe9daedbfe773cf1ff00727d88b90f64ad706fe4fcd827c4f364fb7e3f15de698df8ba22e49a9fabb72169176fcafeaed279d80d88e7747782382794862793f911f24d4fd5d542a15bf1a5fa7ec011901de69a1daf7b847b313fd844e9d8ad8b8ee94f05a3d38311de51d4b627d4752149c89592c110fe2273f3e290e424ee7f1159f9f1496b150fe3c22e294a3f59a4919fc71b046fd42f5c33a5761c5294b64a7e9162f98a53361fc7561fc45e71b70ee99d8714a535ac5efcf1d1c79c7c843d2445f493629ea83253f8e272dd233f147eb29f9f8e7c8f7c4e323d87f1c72110fe3cfce42273bf8ff77e7c66efe1c9f2d29dfa53f2bd4a72222e2714ac8a090b53a7d298d737a53f14aeae9ef7091a8964a62a0a8a95932c3f1bc5ff1259c9d9d5daceaf0b3b9b0a6ca4f82b5e7716e6b229f58ef 0x742fd0f22af7409d1724a190326cc36ee90ca748053b5701d27c35c7229e4c75f7f0d7ac0c8b1dba8a8aa9bc52874e04567934a9a86c545554d28aa9a064e8a77ff23b4c827d7a76190e9b2e86f3ba1aacf0bf0d7286acb134a1a8b915b249431ea6b7b9b3a5eba66efa327514a70af0b2469b0af6ca8d9ea8a48977f5774f53286413ebd26943761b65f9dcd2acf0bf0d7286acb134a1a8b915b265413d4d6fdd8d1377d1a261cad6a7f27672eefcbe26944f452d43bdfb026aecd95b82f43e44f487eb4ec36cbf3ba1ad9a959e25e17e5598a1a88a27a43f48b91b3258953c2a8b706ea95c38a96445720c73bc9cf9cbce562a8d74f2b617d8f3f3f2f8ab32176fe38f495bf16ceb2d4254fe26b39b9babc66b739ce61f371de7f22df5602336f29cdd6de1ee1fe5798acab89f56d5dc948087eb3919b7b8f75be5bf5bf0ff110395f62b6aeb5c80bd92438654f3d89fe62bcd67e1f5967c74a6a2b59165934fe38d268ee7d6defccc31ca61cf36b6c66c3f8fa7cbdd7babd328cfab31924cfc6b3fbf6763cfb110367cfc6c441da221658457d6805a05911013f67528822e2d0094b654fd9d9f445c64c3e6bd6ad4a5a3269fc7a63d262cf6b15feb30fa8b712e9993bf171517280fe3bbe3377eef4dc92cd765f262bcef2fa53f28dc8775e72242e298a6aa289c1db2a7e3261eb35c57baba7adefe207a0bd2f3197961fb)) (branch 6 (branch 5 0xbd798c9a78d5e63fefe29f68f70ef93529e843aae44aad64b7444069adaa20ac64e6f33cd2885f2c6bebf7d63b91723402d02c52b227aa2b403277c9b9220fa510fee4f23403c444e222f22e46825a118b402d07932a20fa9a9f26e5fb95f5d6df26c4bdbab6df26a53582d3592b113d9b93c816ae220f110f91720ba9a098a5644152a44d0192b5c9f36aaa9ec557223da99cefa2bd3e394c9cb5ebf33c4f93529cbe4c7727932b7c9b19364cf42f576236ea093e796c660d19fbcc2233f7d46f298c5b3222a8ed01a1f3cb633088cfdd2b67316cc88ee420ca9e3521596324d6a7d218cd87d095c64fe98ebcb4fa4b19233f1981efa53dfc72f931efe3dfb512b654fd11719300fd7d298e8b3e4d4a535c8579ba7d947226d6f208191632452b226e4497a77d354fb5e07940629b935d34ff31936fd3f1a21bf1a3be4d4a7927923d6df26a53cc6a9d6f0296c7aedf4e6354adf4b63f4a63577c9a94a6a4f1724f213c514ac89b929a78a26a53cc68dbc613529e6344f77e3f26a531aa9f3cb6282cfc627f222e4f9e63feb87cf2d8a0b13f932d3d29e634ca9e00f31fa431f7e4d4a5350d9e0b750df7d3963a55eba49e403d48a5ba89f463941287aea3fe9820dbe4dec8fd0fd15aa7f1ac857227bc6df6d49a94a6a8aee8d914f2340e4e9df4a57ec8285ea283924a09ea8569f6d6af8d3621ebad3edaa5310ba8b1df5f 0x4d4064efb6a9aa4372b8d5f16dc806409ca873d556f52dac5b727ab6d63453edad5f16dc95e1eb5b54e62db92aa7db54d622775b17f415a8efb6a4dde3d6867d496f5adaa531f62daa531ae9d7acc3af7db526a5316dc89593dc36a9ac7dd36a94c5b7255407d7db58b6e4ae9577db54a5358b6e44ac9953edaa6b1a76fb6b12feacb7db58b6e4afbeda935294f62db913f250a93edaa7abd922db924b7db54a53d5ec91ca3bedaa7abd923d6c3fa336216f60daa1648b6e4b58b2e293bbfb9c167275cbf52ef99ee4d312e997adbf738397af98976e9626dbf74e5e5f377f2fa7f7eb3a1bff2fafa9fbf1a6df8dce3f77f2bad7ceaef987b4bee73b93ac4ca69eb6fcaeb5ebe62659b6fcbd7377f5d3fbf59d0de9b7e373a157ff93bfbf1f7017282c4d27766bfefc77c7dc9d626a495bbffc9f789d7f19bff97d1241aeaef73b17ddfe5f7bee4eb19bbf97d3f4dbf1c5f69fb2cc0b32cfc2fb3b2282b3d5724dbf1aadf659fa46e963aecd96a66a9bf1b92fd3f2ecc0b1767e17ce6c8a0a5faae4bf5f8d56f9767e91ebb1ff54cd537e3a6eb556feb8dcf45e803f3fa3f8b1e6892f405f8ec1e3fe608ca75d03450d456eff975b1d12c5b1d7fcc96e087be2d8a1b4dff992dc10f7c5b1436e8bf99744b16c6892ff94bd1eb3d652c77ae8ad12fd94eb1b38f7ab9ab7d963c098ff9aca84eececbbfe5d42772fb3f9a84effc) (branch 7 0xddd0bae0c2beca84c50b6512d6ff426285b2aec7fcd658ddff2ec517accb1ff36377fe35f0f6aa9f8dd6c7d6dfccc07b46a8af619b1bbfad87b5515f8dd3f556ff8dac1b5cee35fe50d887944d5d28ad28cec66c790f7b208aa7243cf07f29cc5154652f627b677f3710d145699d0eed5b7f3710d1457c363a4391f4efd270a2c794666efa335688bd5d80b6bad4efd5da068b1e515b36fd5d19bbe035695d82b6aa77fe3955e3e818f8442515fcbbb58b1e6cbfea57a2134efaf9fcb01aa8077fa435548d7e25b9fe753a7f74b3d26dbf48434afc68eff31aadfd71ba58a65821d8dbbc7a7cdc55958c0019fdfdf3e16b6fb8b1e42f423c439ff21e0bea6e7721d8c6f1aa6f90f05f5175b9dfe43c6f4dfe43c178de6e6e9a11bff21e0bea2eeedbd4798b517f90f05e378bbbd3bb7767d1df2f19574d0446eb75b12b51d7efd1df2ef7fa3d6c5ad5f036bad8c8f8b53134bbaaaeeff32bc5685d2afe62122233277f6ac879e2de44621243a6b7ee9b19cba46fe2ae55bcc42446e8aa7ff8abdad21e78bf91988488d2ac5f77f996e1f3111d56e9fe65f8b21ba55e93b22451907ba77f3afe62332457e39fa7f1d34c5e8bff9b1211ad6b24a74677fedbe26699b7c4fc256edbb3571ab98934b2616ded689e288bfb6f89f48d325a05ba34d7ff9db96f5cc4b2dbe5b7a4cafff0b7e6259b9b8aa3ff8b931eb98985b6242a5c 0xbaefae92d2dfabc0dd237cb78ce15b76169636c28a263f222db3227d748dad4bc6da5ffb6adbe27f437d5ca46c8964c39ff6d70b789648710f1ad53c5117f95bc4b34c967ac4baff4efcfed5bc4b2db1d52457f0b789672928f62d6ade2ce29ead6a9ab282f724dfedbe08f8d5517d97efc48f905e8ab7c8f8c2dc8ec232cbf12cc997f0b7bf12cb6c219b66cdb0be93bf877e241a3bf1eb95d237db7c11f0db0a2891f246640f11ebe2f86d6e8aebff6df047c36c77448f96d68ba67ae92d23fa6dc9d550bdfedbe355d11593bf7671a3a892cf5bb9773f6d5b7c11f17d9ee9df23e2fc48c7551df6d63ce7fdb523e2ea77f87f17cdf8e72fa3bfbc6d6e1a75011124fa92891f053c45b7cdb3ca12dc93596d4855435845407bd439bfc37bde9e852d3d66a20345afb3ee71755d5b3695a3f9dde512c9af7d1a3ecd5b3c606dc13e7d9ab97f3b78f2887c6ebacc2f7d1c876bd66de15a18e7d9ed83afbf3bc6eb7be25b231be2e43aed707fb8cc3a0bda44c85f21ec8f7dac2bb1fcee4f21bc84b206bdf8b00d9cb76431905c81ae764fbf86f7bd4d0b1a7adda2e7d9f738ceaeada34ad9fceef2896557be8d9f66ae1e3036e4af3ecd5e3f9dbe79443f3b5d66d7be8f04b5eb76f8bd0df3ecf70257c19ee3b5bdf93d918df2590f3b6627ee341284bb48b90c6442c8f7dad2fb1fcee5721dc84f208bdf8b43d9c8190de425))) (branch 12 (branch 10 (branch 9 0x9045ca94a7eb827843650b826f3a5eb2b5a40e435ceab2df9a72de26ed7cb93477de0e9b2859adfca16fef4edf72c5c9fcb8066820178a8a6829f04e01cf0f6ab6f86cf9cb71e236ad9a7f2e0115d2e0bcf0f6b36f86b8f11b4cb13e0249dc4c84bbd680b8f0f695a7e7369ffd9c4704e5e1ff4954baf7db97f3b954c2f7e392ef2552e985cfce6d939ffeddd5e6bfb7deffbc40fbc7ef27bcbef0b1b9009d3813c2ee855d3f71efb07019e58fe761fc415e31c89545e70aa6143c884bdf80dbbcf3f2bc638f550b8aa613b9109732a7f0364ed4d2f7dbe7f3b954eaf7e3ee4aa7572cc3fdb9cabbf3bdb1eddcb9db0fe06d8afaddefc6dc955ceb87fb63db2e5cecd93ad3df7ef7ffec0d2ac4ae4c14929d69ca12e57df9dc3f9e5ccb2d2f90ef3c674fc3b524a60eecdb49d5bf4ea0f49c856938f58c776ecbfaf49d97f673a4ed5ffe703abeb09fb058e1e1c81bb777f4a228abdf615fcee84a22f7e05e509445c27cff2c07bfdb1edce76c0edaac3fdb1ed9392407dcc149299655bedf9d973f1d3260e785b727cbc1d822f051c42e78cefb9829da9253b529c26efcec9e75dff6e4f97822e497f2935c3bcf19d81f6edd27574ca95776eca94ff6eaf2ee07fb73bd84c704e5e09cb90573df923b2fd657b98f7e4a49ebdb17c9c71ca425573db7fb098c9fdf82ec2a3979bb24765f97ebecf237f827c5ee92bdf829bbcf 0x3f37c93c6d495ca7bf39e76151376ddefc79ca4a6d730528dbde6098079735d7dd69f985464f49ed72539732c3fd85649b72e532a78ae5c9b0fc9fafb526efe7ebefe3dfb534fb9d7e4eca983f0725776eca920bd361e327509c86fd6f7d37cf6cd477d0aae21647bdf8e0c53790b22156f1da7b6285d3f43d910b276b683fb10d27514ca94e33760e93a9a654a29ca629eb9e36773e8a51b6e7942535ea3bcfeed05947387b9e19c956c1ddba4ea6927534ca93fbb7530c63249d951ce39f934f284a6bba2e42f93dc1e5094d7b63ba464cb7a2715c4cea3be4d3ceee3e6426aef93509730524b25c8acb0964ab3fc9cb680d6ea24a566fd774eb247aeb8d589d73bea04a5901d71a29d62ad1747583933f2eebf6e91fabc3afcffb4867a2fa4ef5f3b8ad239e8beb2ea3b3ececbad0cdde3327010ad9948a85e9f366564902a0db32e0d07d66544decb1a5fed679349e924bf9db37f7b244d24bf94539515ccbff57697f3b66fef6d092fe514e49ae69fe7e0e72abfdcfdbfb95e52ff6dccbfee4acf7fcedfc3ebe1f39f73fdb4ebee596fe7b996d9576d3f87a5cd0979372cb7dcc8a7dff9ef10939a7b618246b2dfcf737ed8658e99fd877e7f4a579fdbc14258893bf6c3f6dcc12312e7c9e589bbf2fe5ccbf9fa9b57a9f3e4b2fcff9eefede0a75bff0509338a285ade7cff9764879889e43757fddfda5e76770525f2a) (branch 11 0xcb94f4ddfdfb757c0bdde7f6f3ebcff9ee76ec1d27535b6956d45f3fb60f8cfdfb61bdbc12379797bf7f9c079ebcf98eff77f9c9c653ed6ecae7830824eb661e84b7643cf64eddcfff801cf0d0baff2e4b37e3afff0673772e65749b4d7c115dcf3e7bc619e965fe5cebff3de35f2e4d7ee07bfe7543c61152d279cb6ddd4f7eda878509439da2a8eeb9d1dfb6a12872fa84a362bf829878297efb8f13349d1b7974e209b650986634968191b9eca5bea0a7789e335f4ed8e69a32fa82e29769fa829de306697e1c49ec115a7e9de12fc38f5abfe9de1c786578ab69ca7787335310b21250901eca5bd5db4ea2cb833ca1688ddb37bb9465fb77dc55e78b3b7ffd657167b0456ff59497871ebf73333308b91514a525019cb8edbacf8d71b9e9d1c56b91300b813f02c6053c1deaef0768acc2f0e8a51f8d8808b61d1ec4045b371e1b1912be6bc7879b86f92bfcc2ffdfc1830f5e619d76ab988a09887651876ea3f0fb75bedd6fb753d3fffdbbb761db6233988c6946fd27b4bf9ddfdeefe5c495efa13c6f5b8af79f5d8bc40d762f1033ecc4b6b49d8f180f7b8da6b78c0ed00df6da8c4e3d7ea95735d1efa94b9f6624f5bf9d9549a3ca22a957bdc5535bf9d9d7944572af3ec4eeb495497bb17d9349a2ad18bbecfa4f307293452e7d97d8f317adc5beb545eec5f6556a8c5df67d83954e7d97d8f3179b3c2192dc8dfd 0x6f7dfbf82af65fad8ba5d2fb112b2d297d796fa5f2e7637bdd478c64be604b57162fcfd2f973b7495811f024d1728c5f4fd2796eab9ce24adf91717bec44527c2e7879624ab8bf9c7ba4a98a9645551d7bb03d6efdd3154c8aaa3af76079b518ee8ebdd82a9cb9a17747f8f7949ee96a3af76046f583d894550b362f0346cb1dd55475eec0b8ae76a1f74952d4c51d7bb060fab1d95aa1774a552ca5cf28a71dd1d7bb0768bdd1d7bb0609b40f55775cf8f755ebc5ee98ad2f760ddbfe2d28ebdd811b9e51ba67c7ba5b57eeb8bdd2b9e19c97cc0e10e45eb5421787f18b14275d9dfa83645bb956d586df97a5c78757dc9bbe8ad5a3c3aa80df7ff6eba5971e3dacb7dca03ffb111376916ed115abf77f34cb2e581be3425d1acc453d56bf789b9cc684fafdfe8aa2bfae9a486ca3249b38e63425d46a8d5e68ef907bfce3c424f9310e84b1c1fe9446ff9dfb1b30f4b8896fe1b8c19a85e18a93ae5fbfedbc424e596fb9765ed181c51af6996b40a4f17f0d1ddd57cbf9714f062d109639d21903f172c6d7fb5890b68c5fcb79b905fcb03038f5db1f176e9d5cb2ff73c690775cf2fe5c784b5796b4ab3d6c96bee6b4cb3d797d1ab1d3fb7dd63cb88d0c6a7a9ab15bbf417f6260e2259888eaeaf6ecba5f3f46f1dd9693ebee7eafdd73cb9f73b753ddd6f9210f5afbadf24621b5885425d0dbd66ffcd62584fc5da39e35)) (branch 14 (branch 13 0x89630394f7f35ca398364bfa589660a76a3947216e6026bd7093a36fb05bcd469d625509639d45c841b98b69ff79d11bee4b42f0c558abc25bf2efcfe73b4569fcb725a1787ec43212c73a3644743483eb09b7f4fdc7f2f3072c5e370fea8b11988d3a549d51b76eab6f068c93511457749f24fcbf972d0c97818f236052c04e8a74ef446715fcc5122d6c59075f7927ed2dd7de4969b1641ca9d75a9aa7e1eec5c5bf0e0b77d979d63c8be6fae2c5c5be95354fc2de47b8a0a3038eea53f2d8c82e49c731e3161fd6eefedda56d7b8a0a30382fca69fb76639af7c7a5ee2828c0e0b3eace6fcb9d6232b4b8996b30fdb9d71826efe6e35b453f6c51c163396f9e33b0776a5d853d7614f76a74ebc6fedfe771f4c5e18d36ef1fc28c0e0bf14f9fe514fdb9bf18a3039db0f8a3039361fb73a2959cdfb3e767e3a707382cfba61f1726a7572ce3c44d661fb73ae0b19de77bf8e6db5b451cee39fb7df93f18b32b78fb76bedcc5ef8b76073f98f57ef79c7f18b1852e89f1c51018888976cbde97ec28c0e2673fc9bbf9ac43b059f0a0b3e56b74c172cf113602f97edda9761e771fd6d60705b8b16531205b743df565c163f93323039e5c590262b6aea28e5a7859b567c047b75df474a881675df8fae02c36bb220ebbd7b156884b2ff2ee443ed0361f9bfb3a85345e77561ddfcee6fe5b1b181c9bbe28c41050b5336e99cb 0xff1d6bfdb1659dd1416b4ffc5960a0b115311090b918c8b1833944c45e76f1bbff18bb27f74d2e85705884b077c5d82c524ad1acc0e0b042c2e46051aee2e8dff2dc1625e52c19c92dae8ef730dfeb7090c6c4b3a68e0b918c9d21bee3029f6ff5b848602769d6258a57bee7dc60dd2645dc2bfd3e22cb14fc4beff39f16582c6b0a38f5e55ff0ba2df6e973fd89e76ebbf3935c45e75311db987fd91bbb1198df858311bd76edd5493de7ce6159179d32a4b6ee75e2a33a6271d455b9e58ba94794e2fd3e5a4474311e8a31e9ad88f8163b28c33d4aaaf5b768917ca8d2da4e04cc17774fb6d03818a5b680c0bf28fdb682c0c5132393a7a46b163b2daf6057c0a58059077a265fed142c891e41f8b04e1b8c58fe621cd9ef0e2efd988437de5893c99549aa3828c0e0ab0e42b7ed1b57f426ac4042a76afabde2fe4ce4cf48e0a30382cb989754353f6d4bd63e609e6a973038f18d6134fdbc68f1ace2673c435dc67ce5e758c93bdfb2e767a3ccb370f0c5c82cc91e40c0e15f5d1b6fdb479023828c0e56753e8f103238e75a79f9910233f79c882bfd9ad01d36228c0e239a2207ed441165d3ad01d9e2ec1640e0bf3a77ed8b2014607188ce9a9f162061462359e26e58e7f9553f6a208b369d680ecf6073a61fb628c0e7ede3922dc14da20fed442165c8f1494ea1d9a0791e40c481c47f9704df4790312060712ac2ea) (branch 15 0x5fe7f8c1d05ae18b2c62608f18cc46319b4d8dd41617c2cc10f91e642cc81e46eb5524f863c0be25a626ad2ba52584d7aee772845b58414f5b7fa3ab1b2741c28f2c63638c64604db6695f0c32d7162bd5b795faf2c26ecd960547254abe8ab099c8dde087e96d008ab09a48781f05a9d2b031e45f23d13e9deb0d58fed748f2216442c811e4139e24645ab2464479024480cf775f231905c86ea66a8e0a30388e8ab0bb4badfb5e4e0e919122606f91bd1bf48e0a30388f2e165cf2eb1e2787b454ea46447aa4f244d9ce96f156d81c986dbf6de31aba78eb69136479b386f9e21ad3feedb1727771b193bac641722448120718f82fc48f923cdfa48453fd24028c0e3c24ba10649b20d923e4d4fa3c58c2c40c29e091e6028e554f99f53f1727e2e2448181c489f0a78a9e4fff1bf94711e08cbf9af7478774ee37bb1747ba45c5d8913048c88f2e47aa4644794244c14b922408f204811c60739fa44811e402c811c1447f9719df47900b2047051cfa44811c712241d0def8b2047051c78495d6f8b20147056a86f8b20711f32c724f3fc481b794389f37f03d6a633e1fc0be11fc58a3eb465d3f6e8a953edad3140b57fad351575bf8e7a7886b451ed05521ee74db562682cd3bb83321f9b6ac4d3bb2c84a059a399a6fc03f9fc0aa4566ff8b10923c1490a6b41522a2d58ad4abfbc484cb3e9aba48e7f28f2c71b7e303 (branch 16 0x8910ea40b0a7bd6147521c64260c73cc1236315489a245d8d8915d6a5547a8b51b0238c0e717fb115475214811c1439dad6915745aa419eb1e1bfc31e12147a87e1ea90f7ab2ffc7673d1f22ad91e403d74003c299f23190fd4e54705181c47455da006f8ece023e41eb9af301f2244c103903d0f201460711e5cf2eac0a7821d336489b0f20724b7ba1d1e319c78899e31a60e9f1d489b23cd87900a0f1472073c435bf811dd23c10b51c3c48c3c81224038e31f05f83fcc856f8ed188f2071e12520d6336785d0b1cc3fcb29f1d388f204890382cf879f7ba1e40912047900e0a384791394f9b7ad4c7fc3f847f15b2f7bd415d1727400a99678773c635e0919475d235e47c8f937bd92023f23a2ae9cc815b3527c1ffcfe11d1ea3d45ab15b3fe908e91471c1e1d42c3a9b5bd59947e47455d41c8078ef54f77e908e86e3790079122448f9122401d430712060710d47585deacb7d211d0d0e401838c0e1eb312e7974d4f74908e86860e656fa423ae3c44dcfbd1d0d48900e2405fd0bf03f9ee07435c470a727728f1ae6deb5311f0fe18f057c4dfdcc8cac2ef4a97b3c3bb8d7b9b1c43e47585d2390edbe1838e07516ac551def5969fa423a00183890384d4845585da9a6fa423a001838e1bb244b8597312e7970a16e59e54e6ce6fe6deb64fc3f863c0be123c03e057d2b0a3a44000c1c4811c6073bdf3f156c00030 (0x712047050aa1a414745585d678972172bf0dc1714e6ceef76d8b8b747ba45d2a8bb44ba09431c8bcadcddc3f01c479b380 <<< 3704))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x110c59a40804a243a3a14ba0299f9e559d1c231e9c9b9a585b9953565797504e9520511b4f93949296919890541d4c258e8d262421228b8a8c89284d8727521f8685845a88838f828117, 0x20685010084830504038281, 0x90a060807898887030005868504028483828101, 0x1030a000989880b8708860706858405830402828a81, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 15 (branch 7 (branch 3 (branch 1 0xefbefac23636993f6fb197d9ac67abcd1ac69a85aa06babcd9a080a5b72efbe8e1bb2edadf5b1c3a67abf65def470a5c72e7d2e8cf67cdc9836aee8e70dd109b4d5fc747447a58985a5fcbda297375ca16c9babe8316d5deceeb8fbb31eb246174775ce7986eda8c6cdb9d7eb0deeb83b769bb2a30d465a936c7f29b43eb9ccec15192a3baa3f70cef65866755cc5d3518aa3b6a3d797951df51d151d751f54932c7ec66270573065255e52c754b1dbec67f68b1a6af356b1aea16c81b6af376a5bf2efba23870cbb6b8d6c72e99eafd9617a3952e7973a25d1a6cf9ba316d5dd1d61baa136babf8ecea8f4bd59185add32f6aa5d5db285ba6eee88326d5ded2ed8fbc32eb34617660b9cf30deaefa8cacdc1dbeb0e2ed83bf69bbaa31d467a936e74ca6d4e8b9ccef562a8cd5182a3a5c34bf961a1d97317abaea325477d47ef2faa30d4755476d47454c9991fdfb6cc1b676d8cfd1a37693fbfdc797cba1b19c67f549c3b1a71e5d0d4d28feed487aeed67f7f51ec61ef0dcba97bb959ed0f5e9c79ca33ef9de7fe6c9f3ef9e76d1fde87aba1e5d1b563ef5743cd567debcd6cdbf267dbd1ada6ca25215f77f307e9be66d736cc677cba175b86cc36e2f9763cba1755475d4de8fc99d59d54e6d336bc677cba9c35e1b317cbade5d151d552a80ff3933c7e5dada658c79743280fcf869c35e2ea797454b203fada653163cb (branch 2 0xa19559d5ed3af29937960de985aff26c56f30590d9d5bcc18bade7fed92ede9753bcc194af73fddad32c655678d530678936c678c9b8c1b64e081bf7e4e1ab71306b72b7ca8ca8c64e62e9b133746184dd585c6777ac2b23875c3b62ef58565796158963a8c951eed6e11ee5adcf2a3193a0ba6c6cdd66ed8cecae1db0ef8b12ccf2c4b1ac95196a5547f5f9ab1ffca2e58e6501fb7de1b7940c79ca03f7a546517298b9ce60ff32ab7940f7397574e50d5cc1cfe58de1aba7786aaac9d37e5d275179bb259377774ca5d59771647965599af1f9749d45d94cf876c3be2c8b33cb2d48233f293871e5db2b1b91fd517b1d65563cb23bc07e589558f35cb47f1e64eb1653bc357306da2b95ea9db7e4ef9dcb1ba9e298dfde82fb36b3ef2eea8ceb1ed78fcb9dccb18f3059f772c6e3cfddce3cfe0a3eee58dc79ca88233ec8cb1cd9367baf3063f2e7732c63cbbaa3edcb1eceee58ddddd2c71c599e5dd537a3eee71e727747ddaf4caae7780fcb12ab9ae23fcd901ef0ed799635519e19b76f7e5d04f0f5772c6b2bcbbea32ed78fcb9dccb1cbbea4147ddcf2efa9551063280764a0c7e5cf59639746d947deac6f2cad58fbd5dcb1bcbbea4b17a8824a6de1a0929a4cdb3ede8828de8ae60ae60ae60753dffd54f7ffbd15cc1535c67d04f1bd17a9a9b539f3a7776a45539c13c67d04f154f1d5bbfb3d1be970cbba3a59f3 0x7777ed5dd1e61cdeaafe5a63d2d0c2f3ef54bdc2f937d638356d5dee8d71c3f366ede69942ffcf30db99bfb5fac006b8376d366a8db526eed329bd31dcc6777d46ca8df51a5c3861d316aa8dd518de5dd51a2a335477d4eddfb7d8dfee163a55e77d63cd42f503dd5e7cd4bee5df638e1fb2edaff5b0074cf57ecb7bd0052072e6397474b3e608036aee80e1b4426f357f023447a40985e59a5eef4836b942f930ac7002dabbdd1ae3e180f41230846eb9cf30db6a01b37e6bad87f6b836ed36ca8035016a4df19bd4ddd8ee733805404a8dd5199c3a3be58706ab98b4d402a8db51def2eea8df51a2a35d463a9937c7f6c16c70e8e9d1df1e5deb336383bfaa52f63be3cb33bcb941d53bc7ddceef2158ea3ba30f9685ddb96bdd1dcf4e3ce577ddeef0bcff9fd91df77bcedc7b83b9667966dab5f773cfbcf3fadeb7e4f7b6e3b7d39be4df719da96c70fb87ec5a96d796ba8d9537a3f27b5768ca737c9bee33b52d8e1f70fd8b52daf2d751b2a54f71f9621f3ef9be328bc79ffbeef8de5471e7f9407e53173bd5945ff7c3532ab7ab9feef712c76a3b5103f6fc9ff5b012b32028c69b7b3053078cedc8138078098b72de81bcb7a03500aa34ed6ff1e032048aa60a41cf4c09984985c6704701701b105790140ea0254ae8fd3984985c6704701701b1057903a80953780db01fe6ac7edeba79f096fbe31e7fda03f8f394)) (branch 5 (branch 4 0x7ede531732ab7abffae9deaca1b9fee16258ed476a2ba7b515d3606dfb61f676089c1dc09c0ac419097907422a36ec01e3c45bf6122e522e34c2198a98bc6708429c0bc0cc42de42109a815536d1fe7c573fa85efcb815de965a50c02a720b52b768fcba58c79f038f3fca88233f2c7364b67f9831f9702b9538f36467e5673951fe9955cef015c07e58955cc12d1fe658df15c332effb51be3ddbeda82a14de7e44b1da8e7e031088b75406a927fdbf574413034efdb5fd6f48b21b7edfbb7d58fefdb71f6a6c86d517d9fbefd5d1bf5746c05fb0368a8ce60c83d662475af5f8beb90cf675e82ebdb5d83765aebd705dd63bb0ff6705ef7e411dbecefd39910b806c26482d0d790bf01be270b4351170481601700d860982a1686b882a1686a24f20a85a1a885411a9d836fc43836ff9d30e64704a9cc9cca63386a23504dc12c14c43510a826f2255046a45dbe32a2c99aaa32bb7c334a2bbfbd998e4e644f14e64a64f19c3512703b04f110449e446a06d4aa1bf9d39cf1ce52edfe7ffff3fda3a3f612dd71437222b14baf39e1d3289ab7ed92ce70cc9a77f8732982b4c49996997e6712452a0b382a230c1711711144913a82cf2228ad414a9b71fcc914b97ca9e4450997f9febd98d7b3b28edc5272950dc947f2269aafb5ebb5ea52457e54f5e730096c8b45eaa9ccb8a4266051e453c4e288aa2ee0c09405218322 0x48a38892288aa30f2248a22d505ea644d1fb457a97ea6333260c45d18791445dcca95cfda318f22ed547f2309ebe45d12dcac8a33f8f3913dfb0c6f33d7235c5f759bd530e234f22e8ca34c58fcf83183788d3c8bd4db47f9b28fea302ef4db237c5f759cce494c79174691b6c3919cc1b68a8eefda3d67753f24071edd7de22286ed8f8fef23a8fb163fdb10ecc63c81cbb467f78b963912dcb1e12d130da5d4748ff0ddd681c500f2248f311347f1e733e8fda40e3ca0112dca8fda272417d7ce494e44940b11301fe7380fda41f28244b6c80ca9ce60de88a5006ea6d27bf7a9f39241f609450ddb038f3db1fce91c6aa796296f67c719639aa4294fe78e738bde761cdab1fbd4cbf9ce8fdaf3bd194376abb55943675650dbfcb9a7d6d86ed88aa8a616db9db1143678cf167454678a9c4c19e182554c1fcdc5355313986efff3a6a983b63a3d7f27ed9c15476ad7aed213aa17af5ed21baf243eebce60922383541cdf0f23b1aabc7244eab57a0b56bb22a02f01a9175b66aec8ce1752d8c891bfb59923b2337194a15342a16cd0c8b84d1889788d44f89d10a2df45223519b84621944216e28651085a8b796d50ca210b50b511353b0cdf890c1a9cd0f344e33a21c22708ac50aa25e50d5111522c37fadbaff317578de8aa8ca66db455767879eabc3b25132efec6ddfb7009ce9a6ec66869a1f19dbd433843e1138b7) (branch 6 0xa887976285a886a99e187d7f9fd4db1fd7e403d35ca5306beee4fcbb5f5f2eadf37f201aad5a02052903f976ad37e817a6ff54c0100f5303343710f3a15f4321b70870275f10240bd219e21dbd0240bd37fa00a885a99018fda4375f544e3ca154439a18a77ed2271e510d58f44da457546491bd17bafca2546316bd158f3da76ff201b96ab46c7ea47a6d243aa476df52493b6fbc93f2f13a9aca554d39a52695e25a74a3e954aee12c9244dc52289a95794729144d49d44a54dca23f524d3b6f9253d54a4b525ea9cd2b34b733a55c259270c25d26e29352cf292526f6a126a52a256a449326a7a527c257096c52af294a952551fb496ebea97d792638b540bd4b6ebf29552ec567f1e772e573f692dd724bfe52aa59cd2c49cf4bda4c4bf94bbb5308fda4cf5d54f298529b5599c67ed25794a314d9f4371ae6a4aefe499d6b926b7a6f24e6d5aec9df6f2eed8e530a654db163f2e9631e5b25fb4fb9d3d6d7eb1e7ed9ad8e547ed3ef5c935c5ea7631c6aa5bef24a72d8a65177380fda7de5b1de60cb1b7bf7a9f7de18f37143722ef6c7f7a72c72ecd75cb3c7ed798a8f6c6bf5ca536ac7ef5326de1b52f53cbb1ce8fdaf3159eda86e35cf8ebd4a025231faf5f9f8be8bbbcc19622940ce78aa9dcc26bfed8109450c2b2db4cbabfeffe286cbbc8e74c25bed2c903db6a34c6a7edd90fd0f5101bd92bc72a54776dd5e 0x4d7b69c4554d88b9de5445384f25209b8612a86532e2da8e2947969a8805b51c514a76a45df6969b4d49a2e695c67795128e12b84d62997969a88aa894a99e01fd7da5d794c1afcfda62d35254ebef0bbc2c14c0237da5a917b6eaa4aedbabc9afd939c0aa22bd34dca6d3502ed4c1cd3dccef2a3cb49d709e4dc309c4cb8a514dbcb4d445294515e9aed01544ed4a81c7d06a01ec84e868f284a880a88347a5bca77d0ac8ffe479ce4ce4b7acf5f42bced3f1f696481e8ba9fe5a6a201cf5f697969a915cecf405b569a25036c7d18c903d1d51191ec84e91a880db6859fd0d845a0dc506a29e5195100a0d42285a95a111f463b50a9d57a13d6d432755f3e117846628b794654423b660d53c2154554cd0a4d4f430b38f22d52291d4f8b38f22d536d1f47a806f477290a880a99d9f4bbca5ea4519f4bbcedefb4b240f4c54a917aaee500a29cf1f69798a875fafb4b26cfd7afcfdd7aeb7b9b3e02b4a2ac481fb7bb5304736d4158e6fde2a76f6ad0e54406f43a1f537fc5d351008e3cb4d415a8805b51c7b10dfccefe88b0bf53a29c23308fc514a39e4714528ba9be3ed285fa9da6a60660ee238f2175016a4577fa0c69a98f216d70df78b4d4c79754abef80ad28ab132f158c14ced3530d78198ba6a3c42de5a6a0ad47554835f015a51576f4f865c35e2e9a8ea7969a82b51e54b255bd9461c7981addf1d5b194903))) (branch 11 (branch 9 (branch 8 0x8f2d952c9dbe30a69c794d54db8f8520cf4f32d7e2d4501cb02eadb3114f1d2c52b1c77c056945515a4d34806e4e0351a6a34d205b587dc07c5d351d36819e5a6a0ad415c134e09b2a6efb1f015a51567c07c0bc5d35029e5a6a0ad406a95ddf015a51567c07c0bc5d35029e5a6a0ad406a95872ddf1b7174d4e76b547c2143a86500f287a886a92d7f9cf5f127906d0d9581e3e22a31763a84a6f5fa85a6f5fbc8ac413063ca32a3b2a04214ef47c45462ec7b6258c794654ae13e22a317638f28ca95ce9f1171e609353e22e3cc0251f11518bb1d42d37af69b98f28ca8eca814e7678b11518e3ca32a6f3a78c11518e3ca32a6f26a7c5116794ad4ce4753e288b3ce709f1479b077829cefefffb62286de9ae8de9dbd493f80ad28aaeb772bfb5219500639d2db51d71861d511b52bf8a9e5a6a0ad475d4147b77dd68a483fd02fac77a21f2eba9ab11600fd41af7ec79dc247e2a417d63cbadaf1f05f58f207bbe9d1eb7abf8f3fc79f82d4cb1176f445d5d115dfdfe1d72dfce70ded35ff30437f3bf9ae7664f5177f775f084ce5e20beb98710379646b758f80b97e3cef15f0161e3cb0d4831f0173bf1e5936b9abe132e7dcb9f84d4ac26f80ad2ff101a9cc01abe02b4aeb71e6cb9ffaf80ad2e3cfec956f681f79cba0c3ef5ece02b4b8f3fca5abe8179cb105df4121ac50dcd90ce8f5d9a4edfe6c9dbe3ef39741d 0xf015a51572fc7969a960aaf80ad28aa1b531e5a6a6434ab7c65e6cbbe3e8d3dace7b437f3950e587729dbe32a71e72ef80ad28aaeb406962035006972d35056a3aea6f8f72015a5c79af4c7e81655ba47c0569455c7969a905df015a51571e5a6a3e9412ddf413cf692bbfce58f88a8c5d88337a9bdcd382e44ea20ea0454de8f88b1434b1cfc45e7f5d8cfe8276cb2ba3e22a318a1a58e6084f88a8c79754a09d3e22f3649a9f1179b28f88a8c5d8833c89d441d4f671179feed6cf88a8c79ae74f88a8c7903db298a1b39a3b61935baa6717abb2f9776c0bd2def82f8a1bfbc9299e338bf6d015a5155d689379d7450d9539539dfbc9291519cd1bca2e73457306730654cba286e7edfe81e2c116ba80f5182a66e2ed54d9222f7ef65b6e829bdf65f95dbce4c92db7edbf2beff7783941395efaef1760bf5531515feef872b27267f55cab454414b24ab956824e6105898a8ae982e6e62a3552d7eac73225db6e8a8b2445d9fd417e5396f7b24af7b748121151aa962f4d7e99fd5776dbd9162f5bd3db9ead508d99cb0b25afefb9c9d4f3b1e276270f787cc5896b796459d6ab92fffedb9d5db3b1d67c3c61ef16a796259167b928bfcf873c3ae2c8f2c572ff5eae9398ae9fd5d57539bacde319d9dc3c61ef16a7964b8cf7367faf4e6eb378c676770f187bc5a9e59308cf84abffafcfbaf2e3cfffcb8f36b06bf27829) (branch 10 0x73e1ef0f98b5bcb3ad57253c6dbbfcc9e3c1afdb7b9f0f987fc5b9e5a96bb9b6eff3b7bf7fadeff294bb7e5c79825429dacbed7df25297cb8f32fdf5fe5c79ee7fb5fc801e7684dabaf51aa8e8161e208f2de81a08cbfee5b613676f6cf4ed0bb575ea3551d03620af2068220aca2fec4f40d882bc82b5cd7fc79b279bfd773b606cd92b4fbb75f6f79ae49cff32fdbaf81bcd724e7f9955fe5c79b5b35f900297b0263cb7a06ca78800382a5bc8d37f9904f66bfa83b2f42ec118f20c83b007705fade469bfccb566bfa8433609e421a44dafdcadcea159b9bd4439772dd702597fdcadcee2b825c6e8c3e5bae04bb3fbfe77dff99767d28bfeff0f9ff2e3cdfebb76ca2bb82ff715f1e425cb98e5274acb56bf72b73d3cb7dc97fd9d0377fe41ae7f971e65afb73d3ccaeb5ce1bfcd973aa536bb5fdfebb95b9087905b92ffb95b9087905b9fbfd76e421e5c79fd55043cb8f211b27815f6e421e5c7905b94eb9ebfcb73675afefdb9e416e4bfedcf20b719f72abfcb8f3f72b73cb8f31bc3b5eaddb007fb04d55d4c0d9869877bee6280d065ef9c07c40d067905b812e4137fb776ce3cef2a10ecbbfda5371e7b40cb3be6a0dbfdb3fe40f72d36cb2bbfda5379b23bb40edeff6eed9057905dab4ec97681ed9aa7bd53acbb7ed9a9fb7e1f2e3ce577ec81e5c79ed9966ccedefb6bcb8f3569d9fa59ed9dfa5ddbaceb3b66 0x9ffb74bb9f7e6ff58f2e3ce5bfca079defdfbb665d600d957b3fb5dfb971e72e9ff2ee6ccef2a10e7904d6fb36b6b6b6b6fb3d43777fdba41cf3da41bf5ef54ba0a973b771e419096befdff6ccc3bdf3815884bc833da481b35fd81fb40e3c83329e379e3b65eedabbbc49bf5abdb9d43d3ff6e05750ac0adea3e13bc84a0bb5f7fb74bb1e5ef3acb986596be0af4f681e653c43de78b2e7d2ed97bb6acde3633d3ff6e9773ffdae5f8f2e3ce5afcb3ccbbb677dd3ff396bfccb3bf59d4ebefe3cb8f3287edad5d2eb57b729cdcbaffcf6ebf05419e5eedabbfc6cffb62ff9f70e5c79df7f7cf20afeaaaab019e5c7906debafbf7f2ee65a834cbe815afba7a7fcb8f3573b3d4b56ad1e3b665dd7d72eae698275eccfaffae976aeb6f60c592a7d75bbfb3bad9be3b7d5ff5db77aa59adbcd603c19db157fd76eedf57f6f55d04c75d704c7d6cbea376015daec6e87fbe0ad0aaba62c057be703025c4050942de4250a62efdf0548a67f3316f7dcc6052f7ce05e202853c84a16bdddbafdfcabe779a655b7ca5337e601ef9c02c405e5bd9456fffa4033f99827bee628057be700b101796f425dc00b87fbe0a629ef9c0bc4050a79097602eefe2baf8ad62d9f71e4250a5dbbdbbf314f7ce05e214f212c515fc79ed9dbdd7ddfdfb3f45b1e65dbceb2c6bc3eeededc50bee17fbfbe331e42d7bc599f3508c8aed5633d2bdf54)) (branch 13 (branch 12 0xc7aacce2affb767159577fbcd3b354c602f6e8a1b39ab55fb676ce6abfff70ecee7b8ebfeef3fbfde69cbf3eaa63cbea838c7b4bd1ebbbfbfb44258b647110790f441ec437e2ba29d6645ef9c12c445e4418aafcc8bdf3825888bc883299bf6c8f6cf681c7910597241fb5c2b2eec807894557ff9817be704310f790077da4fd769e925ebb80d717fbfd6431e43dde6b792a597a7fab997c771069f16c8f699b90f441ebfe714cfd16e5eebdf1ddd94478ae2fecbe35f9de6b7f267cd34ef6ee9fe3ceca27c33f1e65e551457d9fba772e3ce7353a259731fad5dfed9ebecd1a269774dfeab338a67dbdf9c55fb3e199fe7574e5d1eb38abfde16ff38ade489eedffe2fce2af7bdc33df91b48aae576b0b253fb2e283bc6a6ec1de2f51b08721d49da87bd9bb7d978d6b20cbc6b1e43d8aafe3cb2f419972ccbd3e8bbf8f2f5afbecbc39978763cc154a66ff5201dd2265ee05da0790f43bc87649dbacbc383b7a40bc32b28a83ffd5bb1e5dab2b5ed0bebb4f484f4cb5206e174fe1de2df965eed5177f9afab9ac3250839fecb8a65f01de360de43b2418b9deddfd63790c43b9557df65e04cbc0b965cb4fd7f65e9d72cfe197c32f57ba47bc4f9fd7dfe42fd4635d6b720a80ad2f7364ff67e9e3a10ef0e8f179eb329cba3c8779697de9d1e3a3fdee653971e43bcb73f67e9e3a1bc0b4ab8b9bb594e5c79016befb3f4f03 0xbc72cf9683a5294d3b657077d9fa78e8f1cb2b9ebecfd3ce778aff3654e8dd99fecfd3c7421de398bbecfd3ce5eeba1b3e0ccff7421de39b3e1ba7c072d9e3e1de1d1e3971e5d1e43bcc6c4490841978b96364762ea585025d6bef51b2b045f442e2fe21741f50efad17ffd6d467d1aeb6ca3e6db6d7a85c5d5a6e7b93aa3a9eb410137d83aceb3b2992a7fa82c608bb23e0ba6cf3e6ce3d96f9b26d91608baa36c19f3cc36c8727196e0499c20dd9ea00d4032bc1f4101489373e4c1076432edadb4c12d844f99ce23644133a489b9d091e0132621a6e7428e94f9995388e16148f480d4134ce9040d2843cca34c846003a6e54f55f74e8347da85744e30926eb8ecb9389c3986d9503ea08b36d06fd87d0683b369845412a8e9a86736a61b8d370f99d82a085413a8d951d299e1a9d77016e62eaa8055006a3b2a3a5268d5bfadaccfa3656db47cdb71af50b91b9ef4eb8ea7dd37f83aceb3b2992a055058c31608e01fece3d8d24dd1cb8dcf0dd36c39f3cc36e8727196e0c99c21d83f402680a5788682029226e7c9824c10cbb6b8d30cb6133e67388d9124ce9266e74287804ca8969b9d0b02dc3e6618e2385c163d205505533a4187ca10d320d921380169b953ed7dd5a0b1f6b16d0f8c25006e305c9c3e1cc36ea823504d9b882fec3f82c18369885414a8eaa86736b69b8d970f99d86a09540fa8dd51d499e1add97) (branch 14 0x22e62eba80d500aa30547524b1ae3f1b65d2967a0db39fce6786dc5d6bb1240d8efde6df74a59e0c7bb74e67871c5d8b024db1dfcfb5c9b75fd73ddb89bddf264db1f7527a0db60ae850791ef45d1c6eec58123ab4f5dac7177dd69eeddb3890f736a9ca3f1f3e752ec75413b13de8a191d9a7aed95df75ac0f490f736dad91fe63ba9762c291876cd7b8c77624f93286f90f5dadbd7e37da303feab570205fa7103874ec302660f0180b69b62dc99cc39f33b620b501933c3ee2dc81546c49efb43ff5079f661be81f4023789d3a2ee840ce923e489093efca6bd03e5692d39f22512797158c25b862a33b6f6d358531dc36331e1a188c3f8bece26e388a22acca7961adef818ef8fbe5ef9c4bf60cf9b19d9c5e62f112809ed24fedda0ba1fa46e41516a86732fc301fe0e303d3e666bedda0ba1fa35117d23720a8a5418a82c99e083a7ce3f1188ac43f442a09d40f499908fed220ee251a621cca60ad310445339913e6711452a08267823889d41049951fa267763121c619d8477e8e6485d5abd053e3388a67829888a26934a3f4cce648f99c4533c12c44524147e733c12c44527e3f92a0a795bb8176e2d025ba622c4e268aa67826e9f38fc4b4492544f7e02983f62fba4596ee05dd3bfd24d5ad276fe921dd133abba6a5dd768474f0ebd8fc1dd27957cf4189fba7025d819dd31063c8476ed3c28411249716c0bb 0xa745d0741da745da7441b5945546c2ffa0c47b3eaf3dfcb4329ba52fe2fb49a9e66e98ba3299ccd0ba7cce2e8d23299e0d0c388ba308ca469d3f3231bfc35a1b4dd39ddd176232934a0465651fd29ba73baad2ac491407f4c5d5624bb57b1fcfb3c1e55ff9ecaac4bb1a622c6756a983bfa6a35bfa1c4ff3c5dda77f56b49db4908289e76eebb18905f4f0eca8fe94e9d65448a03e43cc8cfcc7e19e544bb19d516369edfa31f3f13c259d7486d1dffd9c32e54e917145ba77391b92794f93ff20ce9e1d7633aa2c698b31e7f4a7e7850ca3a92e4068903b4ecf19e0f782d3b7f3dcdb34146d9e3fa745c7b9b5883db710a13d0ba21936f57458d915da75a1fb4ed5d3a1543267844628550ca1d27a1f44427669e7fb3575343a6734471127187ccff446910e99e110e9f38fd0fa8749ba237f444a6999cd14884f99d10a2533c22b14428949762bbbd1374903399e1158a2527a28f55897493e112d255e2a60131e8bd118939e8bd17b399e1198a2d2668c47e733c23714624de74f46ce67847628d49748595b68f476b936a3f7a434a6e9ce2fbda26f8f93ffd915d473dc8ffd0918fd6836da490b50ceed69a890d0e9dfa177a21862e13733fa24d01bf4869ea75c91249a4b50bb8a1ea2451849fa3a194e7e0f2d9cff55fa084efe7be90c6eded57e9d121b1e9f678de1b52491dffce3099e0cba7ce3f07d18d07461220f)))) (branch 23 (branch 19 (branch 17 (branch 16 0x77efd141bd040fd4bb5a76de9ccf067143d407461257af9c220d3caa733c08c50f501d27d06ce67810e9f38fd0f107d43d407487b871ad662bbbf1ee9207121e835d22a77493e0d2d255f6f57df8c3a0d41d20694e6780f8a1ea59c0c904376878fdd224c4d35e20974861374893674e929c8191f96118f843aa93d7a3de8b64574dcbb1a63143d426747f4ebb1890d6ba42ca3c1af77e8a0dfe915d23fa3750f0af2db3fdbdd23fa793134a07a42bbf41b5e3f6459e4c469d1791342db6f678bbaef10d36aee88c6dea88cedeabbb3c5873a47693ff8d019f5141a8e7e8e8f1042d8ee892d28257e7a9c81df8fea3a291d27a028a39d29d5d952705a20930ebfd125b575ea3140a4476efdfa3d37684aa69d892ec1ad960f4d84b09f8e2552befc7cc9a61dda1da977622490474d6f8ed4bb8fccb1fcf821107fdfd24ce8fd7719dea2f710d63c18cef77ebbb575da863550f0ad280f94167898ff3c989f25dd9e34eaf11769da88e3c7923b325fe63d1abe88b28351c8f397a0f73a6f7692cda4b3572cd5d3f279341a8e47920f6d7dff8cd4bb886b5ec7d208cd4d35f19a84473677fa9a1651c8cc897622d03cb2d304bf771f9738ecf17bbfa745da75eecf15cd1953e20e01a5165068f2229233599bdd75f376defa24adff1effdcd1ebafab3da0a28f271147af9f4165d44f458f4a8552505bace1042485902caae3d16 0xdbf576e1914503eab22ecb167209a235ebd05d7be37c0c3ab1cf53223b1a0dd3e2fdd4b7cafb53b16ff4012bed6c2807a76cafb6bad76fabed8d2e8dd56ffb9c97d70e6f58014d853e66e47dcc0b7dc614f94118b4dc00499ffe1cdcb0f54cf99803ee605a6e37a7ca08c586e0024ee72fdd5c7c4966ff757767125dd4ffd7175dc4cebcb4c3a6c5dd1673e8f176bd555bfe3933ff932badb953fc7a3d3abb48587abb498c9a51dd8f1ee99bdea8f5e964525be5f8932d7e3a0bc933b8f9bddf8fd3a429ee95a5c1f2f933cc1daba901febbac8a6587abae9b89dc07c8624cb5fe926684f4ff1f4ce90a4eee945d3365afa0bc922e3e69e94674f763fc9075946aea7defface43485d5d76c22597a0ac5d22eba4f40f227784fface435765ff390d2c8a4b721238ccb4eb3a9e9d121b74db48cffa31fad85cbf3b2e936c9a51f8e4ba6661d353ec04dc7fd7aede93d2446fd3533f9ff1d069107a6a45d96e7fc725974d090ff4585d279241bf93f7769daf1720b74efcfa7478bbbc93b7fc738c61520c3fc738c41bf8e718c2fce31854836ff38c61520921fce310693e906deae07a516920fc91a128f44a67daaeea95cfba73eb7ebcfba73eb7e9b334416547af559479eb1b90ecaf86165daec2f0ff19ceba3d7af574cf0da7ca08c47526fd7428c4b699dfef7492b897bbfd7570c3f187eeb61333fe8e9692aaff449fef7) (branch 18 0xe30ec333ffeebf1762f75d2b3978b6e765d2163134a29c78f74cdfd2cbdc4de753dcd9d7a633f9c25eed3ade1e5d39e10ebb90e78f175eeef1efc738c16461d9f2e7183093e30fc61dfb65d6f77e7184a7f38c27f672d7ce309b356be7184185d6fc91a5a8f5e7dbddb37bf2c8c6390b287d6ebe4494f5461e59a3cc3cabebebcfb9850d7d2a8450482ba216bfaf34b9f282314b24ba2bfaf34b9f282314b24a7f8f4417c75ecbaf757123a1377ef82f8c49a4557dfafbf1f3aeeec497b5fbbaf77c0647ba557af9ef4c425dda745da7679f9c63afc02f8247a3d74f3ea3046d1e7af7cdf048669ffaf57a51d7bb043dd9a2e82bd5d1fae0fd5add0aedb582f40b3eea9705e8b5fa1d0574d5ba23c5d5dba27c02f8eb8f5c55b82e128c1702f2a8111efa2514a09d35f9a28f94118a2525d15f9a28f94118a25251ebbf45ba6b3da3251e8a1376eefa151aa09a2d529bddfa3d4120ad1eb8f1faf7ffd182d27a2bffd9a7756ebd6a6fbda3974d442ba3557722ff757af757d38910bb6ff8f776243e2eacc6cffece24cf7fc487b851e9947eed757f1207ed9071d03ebbbe8cbab4578c4803b1c43d5d15ddfa2bc74e2431b3fe8af1890f52bb917fa3646a17c5bf482e82f9390ba1748405c41268dfc7dee42f8bb16e78410f766afbf06c17104f82e210aec837875e98c61e8f7674536e78667dbdd5f57fd76fd706ecf05c82 0x4fd51ebcfbbb39ce1e19dde68eace7df4b4afa387975546150aba5d1aea972f82ad4b578bab2356dbfc158e43e0c72ffb52d5e09f21e9947aeaf82b06c891d3df3a9fda96af04466dd154fed4b57861f0431cbfed4b57821ea55f72115d951208c28a5d4fb6fdd6a1546b7c903a9247542aec686d8e819084ba88b25f45e5018f1fac179157cc3d02f3319eea7d1bd02ebcfa3410cd0765006a085a095a083a1df517691be8ff4850919424a13a24dff99a51ff97e612e93da5296d3145ffbe9e75a65ffb9ece873c37e23e36e90521e0cdfce948a5e09791b97babd130987f736a6ab626cf99ce23653499d29b373a270f009a7535a6e744f1f334f9c471409e8f4a4949784ea66fe7349a62098926e0fe66e7a71f9e9e4b6a5a69fd494614ba66e3ff3c4d434bd44b2fe7e974cecefc7e5349a93f090a89ca89da867348a6ee1f334a2614c784d5449544b5448266fc7e10b248efdb99bf9d293373e4c25dfdcda98ad8993e67388d94c2674a64dce89a3c0269b4c69b9d1387ccd3a711c4f2723d13a9b4cdfce69c4cc1fccdcf4d3f3d3e9dd4dc614f25ee3ff3cc34b544eafe784ba720fe74d255135513d50ce6934cdc3e674c544dd44b5449266fc7e10e3ab49c7cce99c619cd2e7cce718964cdf8fc26497af999c63f096477cf68b9f843dccaa4c57ce33e44b69e4d9477df843d123dccb6ebe6671897494f7928ee9)) (branch 21 (branch 20 0x1034be9e4cfc38cc92f1e9833d252cf41ba525bbfbf08ffbcf589977a6b494b3ddb8f70e7e1374d973d25cca71952723e671d2cea4e824b27bd17d39a44b6d7af99c738c7e10f7ce3d76caefa61e97e12e8e3c5993d1ee6c719b5d63e671f4e4b29b489bdaf5f337e10f7ce4b27aecfc33b697fd099d77f84bdd94915dfa775f4f6bbfc23fe2d24fa7494bba409ae1a797f3c27d3107f3a69853a99cd407cce9853aa7aa27d337e3f08d9eaee7ff2a7d8fea827fdf58995dfce52c928eda998fb6243da16cf1fb29d13ca962ec59d0dfcf09fa69d4ce6a03e674ea9ea89f4cdf8fc219e49edfa37fa61f84f4fddd7627337e3f09651fbfbaa7e13f451df33e3ca89761fe2258cf152837e8ca9d31d344cf1b29ce5d75689ea1d35075ddd3761f84ceaeed99d317693ba7875ec7e8ca9d5a3cabe4bb0ff11e9ebf7fdc78f0a4fa49283698aaecfaeecf8f1ebd4d53c5dd9f41d773fc46c517e851bfc94eff349697cf08a549ccd4b77c6a638c7fd3abea7bfd3b4e31516d8a8d28ed5aba42caa6a354a99cd48a54f99d44a9152aa754699bf1f84bbac51c7e4a4d3a8d337e3f09b75f7fdb1a27f7ff912da7e6ea48fdf52bfee3da2995aa74a6673541f33a9152aa74cdf8fc26947f352ecd4d14cce6a83e67522a554e99bf1f84db67c9551f8e66438c33c94bbf468bfc86aae5c7b4acfc24a8fce66fc7e10f726b28fe755d53 0xf097b1fa3a76983cabf7fbf9e8313f1fe7b2ab133c598d2abb1529b7f5aa35dfe43e7835ca9c7b4acffb4a52ed30a7dffd51a4963f7766a887e11b64ff874a8f7ebbb78bbb0fc21ee4ca4d3c3b2a3f2e7e13480fcb8cdff7aa7e1145b9c07dff7aa7e10f3233bd8febbfe1d0cf2afbfee747a0c4f9ecaadf25d83daaa7fdaa67fdcea58cf12d67d2c69529f6852a3aa6d546febdea6fce32ce51ee921b43fe14a572a748b516ca6d7fd3626f5533534c69014e5a52e9e1cfcf525f9e14a554e92e5463d62407a7fcaa5da6145ba633ed312ecfb3e7fd767fdefa5dbfa7ea67d9f3fe891e25a633e3c09ff74ad319f698cfb5a077c68a38976da25d9aa76544bf5e8d14754e8aafd0ab7f924b4a8566b56a436ba379c959ba95beecea572f7ed77f9092bd27a8da4a598eeb0f753aafce0921bdfc153552ab55c99cd567cceab55aabd55266fc7e13d5742b35f2e7fd910afabb5f7e55ed0af4752dff562b58792c767d4feabd22ad339ab121e4f99feadd576abf557a456aae55eaad337e3f08a1d3f2a566fd1feaa6bf3d3a234ca5436fa3dc9b47a2a9efcfc25d66547eddf84d203e4ce03effbd53f09a559625831daafdfd7aa174e50dc7fc2892c7dff267e133a3effbd33f09551eb0cbbeff933f08abd3c39f95fef8cfa5ddff9e34a7a972b31ed552c37b963fa164fe7afb7dfe4b459e317fd1e9527a8db29fdb2233c3) (branch 22 0xfef8dd3f596a9f7eb1d596bf09eb2bfd7dfb359fd9e90296eb4fd3a52b2d97698df13acd337e3f09772c75172db8fca99767c4af5f971254e705bf7e8465f59a2e4b294e8b5172337e3f09761ffcaeef4647ba46e1f848276f59bf097489f5d2ae0527ff2cc7f553b29fdd2abb0fc23fe0dfd01ed55f4fc0b48a7d3c289603fa60c5ff4e9fe49ff5ab450477ffea8a1688ef83b3d6796149fe4a85aaa64ff21ae8f924360fd7baeca850edd9bd46bef2897d20719a773bf57eff111f4ed7fbfe2cb4d583d3f59ead35611b16d17403fef9cfc22cd5a2b0a866fe7f5aab3d87a96bb7c5d5aa6e3ff30adbe8fd5a6bfcf2a6a3f9fe9e94ddf6243eaed20a4b50576969b28e33ba97fde59ff75e4fcbbf82fdcb5c7ac4ffabda625cffba565f2ed3197fdff6ba8f79a7fdca91faff9577ffa625cb3d7e126b7ffae160dee7f8054ab056ae5f752ffbcb577ef4fae568ac2375eb8d59fe7fd0627ad1fe0160ad5a28ea4fc25ddf582459ea9f6beffdf8ff00a954b51f84bb1f7f807e10d6ab07a6ca5c22c183beaef4ff00aea8fc22974d655c8fc7e7791ffa23be96123804b2a1552a3d5b3f38054a8f56c93ea951ead9dfbf4477d2c2b1c02a547ab649763ea95ff1ecb0a3f5f38050a47f5b562beb287fd7650b5f7ce012cad927d6cbfe3d5613be9fd65b2a972efadbd1c028554ab649e7952ad9f4f5149fc50a8f56cbff89f9 0x3ff848d20718352d0debfdf9ff2a66959d7faeffa1caddbfd6eea8f5bf6befcffa1cffab57fa75980df4cdea0bb6f9c85f77cb0ffb8858940da769c1b27fdc3009d3b5f7eafd00ebd7fafa76fdaf961ff2a390bfd387a4cd69bbd6bd58d7ddff69d7faf5d1ac1efdaeff08637fbf3fee21afafbf558f937eb337e93f4ff20f7505b1b3243c1f1687249d9cbbefc2597599a8feffc87ad595df7e10f7aad3a59dbdf1e487ad4fc3dc4ab3fe9fcf72e3734e21e6d96befc21ee6d29a689ed735681ff372dfefc24a69a27b5cc072c827b54ba50a91b8ffbcf596daa652bfe955aa6994d346d6d0b4da51e884faa75f29fd1ee246a3fe951ee246b1b9685322540442a33fc0d21a8fc7dead3aa597faedfd6cfd3fd081d77f71ff51be80d20e4b2d7dfdc7e133b94ff8f9fd1e97f71ff6a19ff6eb88ffb4157ed9e1fc5be39befa7fd32ffbc7132d7c92abbbf7e12c8bf00ffb3373f081f2d32011d24daee02dfeae008a3a74b31dff18b6427fc77f0a3769fdcbb0ff203ca33c92eef8f246b90f69a8fcbf4c787f1608e7ff3c05b121f3271553fdd826517f7e10f6e38d8d32918dd451b6f9f7f70790f49ddef7efee47f93bcfbf7f735c7af13a1db3a3a3ff20e85a40a857fa50da8edf126ead9fd038e86ca9419f2f49c35ba694127cbf1f8431a477f484d38996ff756fc26999a0ff1dfe434c937aead06e9b0fcd38f45b643))) (branch 27 (branch 25 (branch 24 0x64634f2dfdf84d5db282918ce6c3f34e8e6e6e3917751d93d7ad883eeff5656dfa3bfed016de46619f844f4b7efef83dd289be5ff6929fc65fdc91fe9091df840093fee75ddfc73902367ad332ed3b3eb73c023a3e537dd9fd17f97a3769fe321dd1a8cf2464dbffc723bfc59ff7f8c218efff3c0dfe309a6ff2c90f5baabb470d9f292a6cd39507b8569331dbbade3eff4e541ec835a4cc77655f23176e6adf3e7bb2cc364b92aa9fee02140244bb6dbeb4cd93d34caea28bf363d7e8cb96d238c6c48c9afe3dcfddefe8b2668e323ff7ef9c6113be894fbdfb65238c8e82ad971105adbad8e9d9f5bcb1a742fdcc7bf69d64cd6bc77f983987b8476ebfe191eff5f7ebf3947f94417a3a62ff1dbf36d08dfaff5c73f43cabd78f7fcdeffbfead5a02a94aed7a3753fd1d78fabb498e50a4f3b4501ceb4b3ba80e3cfc26fdfa2c9e9f84afaf77fba7ba53fe144d332ebba9497fbbddd5df257ca797d0098f77fa74b3d127defe8d138c64f0ed7fbf7e8d138c27d018eaf9938f3fa84406fa53e91500d3ef7f44e3193c57df38c64f047f50811fa313a718d59fbfead1e31a75febd773fe875fe9c775eacbfed513fb8df27f9cb40160bfd281d44132095ddffc8fc25ba2fc3f8bf8e9c7a2dfbabd30fc26915ddfdd5bf096eb2f07403111a0f4e311097f7e7f3d73c60dceebf99ce69d7faf64d280a4637fab3cda22a75fe94 0x2aa0f2ed40d937553fd1df8016ff1757a4c64fc726ca9fc1f06201d323d16fb7f827e316152005bfc698bab3d3e407c269154fe00b7f8f93e4313a80c47785ff164e8e00566f403c233d7c03c3fee554ff1c038937a80e6cfe3f8e01e32e1d95a3cb65fe9426a07ad8bb58df74e0795f8149fe52acf3aedfc69ff46b4ed7cb35dcdfc7a0cd92fac946d03472ff5ad695248531bd69d067bd7f3dfac971cb3f7b46acd774115fd700e35a3e6bf6d9347ad566de108ebd7769d7ed718de51f40f97fe5a683650415008a080820e0fbc77d7ceafde228148a9c1cff916aa21bff30ea1791455d490bdd387ebfb9dff63f098ec99a2a7e4394504e87cf94579e5158ce909427c0f266fe68a9e0fa2a66e42847fe515e6184a13e106bf9a2a74c2509f01f507aa19a28450fc21760affd143f239c65a9e00ffb9159fcf620994a5d30f4cd142287e1115f37c7f2a7b625199753334508a1f8445678cea21bf6e8a9a2b856ad6ad10725951f457227e10cef63f4515d5245726451751f2228dbdfb3d159e7fc283d4504fdbd1457127fc99f844570e0fd3c39f97bbf6a78507a8a3effb8f2287fc189710c7ac48ae55a63b722bb854a83da8adfb4c1ed4522bbdb743bfa0fa2ae5bf6e09922a71ce307b773fee92bbbf82a68ac60f2668a1143f08aaf413a7e578fc7a6668a1143f09a51fa6668a1143f09b68f9991f867577f5536e8) (branch 26 0xa9a2b8511159eed47df843dc9b2a3efc222b87228fd107f8eff56a78022b9322a6ff853f095fefc8ae9d4a87fc283ea22b971cf42e1e42af8337e8ac24146901576ca2a75fe94a2bb4e5aa09143f09e7fd09a75fdfbf1072a6668a1143f0839a7e7a32f53f4504bdde8dfa2b3c8a3d1e8ae254a4ff425d153d5e8ac96a4c6b933296d45642dd1580f4d25b52fb0e1a2b9f22a7f4be93d2fa2636aebf41fe4560357265d29868a99ed575107a48a1f84bb915d3e4570e457c7ff32c7d1580e97e134a3e8ac019a287e111559ff499ff0633bddfd5c8ac022b3c8a115961697c88a3c422b00ff00ef524a287e13bc5ff451534948e00251c5dea49451e8477a925145dc8ae937c71455aafbf452558e01dea282698f8e2ef51455af8e2ff8f0e3677d25e8251c524fdffc246e071835eb2efbf087a54ffbc15ae9c8ae8d22bab4721051a722ba95a1bd6b24d74575f915dc48e43f0512f457569159067d7bbd5982545697661fd33c3125c01143f09b7beffa188a09f4508a8b14bffd8e73fe1e5522b18fee76b114104e4fc45467dffe7819115dca8f960c94e37e9f9b1c7efee228277affb9d1115c292b43abc0e28ad2f4154fe8ae6c8ab9ab915d766df24504aeefa2ae2287e1115da164554fa28222848c69a2ac228a7dbfe8af2ff2043de5915145773a45775ed9d5dbf477fdc88f00e8fdf45736455c0948f75271a7def 0xd15d7a455c45641fd424b3bf6ca2bb5a5db1db1bf6c845084a75381e95eb4fe92c379045632df6488aa8fea7686fa287e12f77d158c457124504451f7f8cbb00ff8f78ebddf450fc277bf4948e31ef84508e912d639e308ae8d3de4c8ace1c822ae3fe54cfbd4e8f349ffd0924c622fa51158c49cd23327d158c3e5143f097bbe8ac62282228fbfc62287e13bdf9c60f28a1fd424797db9e188ae188aef75a722bb4b478c22ba948ace18cfd68b4af58f7bdee20f187f6115619f81778ff5a317afd1475a39ff5bd7aa3124a2b4a1289bde154fe399067f027e3e8aee2c8a1fc5147c4fc228bbbecfe04fc22bbcd3dc453f8e6419fc3f8f53a0ea2b4ac489bde73fa2938c45bf7f509188d38e425f6b07db98dbd51b05d567bdafb9457568f18cbaa8d4570c9ccdff680ad2379d38ed9152f9d9fabc1b47a8e16515ac0b6a2684ac4c6e2efa07ca2bc83d013804412b0efae76dfbfd04d10f93fa8d752814ffdd041158245602d6afb5454d15cfbafbfd3fe837c3e2111861284f87f3454dac450fc22297ee6277e8d82bdada84fa86fe68a9b588a1f8445639fe3ac151e42d5143f08783645e3f6799bf0813a7b8d3586708af47fe8d5e7b475d69ca88ac9674bfeeac8a1f84437aec87df6b1143f09524a3e8a9911422a7063d2747ad143f09fa3fee4a7fefca12c8ac722a37efe28ac82575af00fc22c7d76efd14545af00)) (branch 29 (branch 28 0xd62287e11ff0edb8fa2ba4cd611ff163ddb8274fcb31fa28a8f59b88a1f84ec9647df848a8fb588a1f847fdc992ba7b9f7e8daa2ae0a49af00d611aca4afe8bf9d09656491590fa575ae68ac035844b7a977dae68ac03588a1f84484bed622849e9f9fa36ad77115906b9a282228f48fe8bf9a2a697922b0070012b584ec2a62f7f8c8ea6959cd7886be0c8ac93fc9477f8c45631ff0e517afcb08ae9f749c235e111590450d79245649d7ac9b1b604787fe115e2c75f6c487a8aa86e1e0d6c80b2fd648bba417ea16fb6ea8e5fa1151fd4a7fa3d78b5f97f708fea7d1411147d158c7f708fee5fa1bc3f6dd22bfb8312018c00bdb12925fafea0249d6f85eb6dc43fb96df926a297e87d47f103fc82a16c80a28a5faee40fc784452d6a2b196caa41452fd77206c6122faa2b6cd395cd676d59c8aea54b3d2ffae4ff8c22b8c233d465c2683ff28af207410507f00bf1df4cfa0e143fa36fdba5d6c5906b114314e27fadd1f9153a3bf553151454d8ba548aa8d753d234515826b8bfc022b00c580eff4ffa0c8aee2db524d3823dc4a849f59f3c9c672718ff20c590e52326bc82287e13aa4a1eca2a34d158862c023a492f86a3fa88aa8d751aea3154336b9b14e1df9c031611afba722a215262eef4ff9f24b6ea0e02fd0de9afbfb31611afb424c5da123847f846bc27e1f7fdbf999c222b0892d450fcbe2f5cf97fe58bc 0xf28ac81c822a7cecbf99f28ac81c673ae7cbff27190f5a3d1550cd153629da9c0243d3feb3056b5e01fccd47f511553c5ecadea315433454dae691d3906b114469238c7f8c45631af182b266f435e98b2c86d6b1143f08cba0ba80d7baebd8d9905e0f845786bf19367d9412545543736504a2aa1e0cd654edf6504a2929b8ebd75c4f71a63f4705dcd9ee8d6c2ee8ac93d8bfca22b290dec5fe511594d748620f987b2dd13e515947f71f84f8bc85ff2287e118a28a8bf8d8fffc33337fab078031632f6cf0862b8cd1d748620f9450fc23175a9ebb1dd04b16a297ebfb8d66c2c8258b5ad452fd2b2d474f876feef3553fa296b5af188ac631451517f1450c553ed6a2b19f6bc622845549bb6c30825ad452fd2badef7efd452c4a2b18d772ee4163914fd158c7f508d7705776504a292a2a3defdfac4bfa9d682f0ebf0ffc6ca0975ad771af24d7176f8317e6c6e412c5ad6a297eba56540e846d491a07cbff28af2d7e58bc81c01e00d02f7d09d3f463407456098aa31603a8818a866313f836bf386d158c7f8c38c078834519e1ac450fc235a8a4b587dfa04315462c855e7a54ffbc122807f4d62287e11af1c71d5088f40d118cb3165860245afbf087b931e0c8a36a0e3e319662cb0c0418ef1c0fa7b8d3f060a447c61a3dd62a8fea0c6018b00c4107fd22be0c7cf4051ae97e132c7c1bd7c8318062c03f088acf0c) (branch 30 0x679147a1e8da99a2a6c5518b20318062c00c0c43f08c4076806b3ebdd8d981bc1f0d7e2a78fd2804a8aa8c476c8fc8f5b8f06451d00a096b4acf19c62a1a8fc0bc6740e0e8c6b5a8a4acf51d5fba3c21918d6b5149402a3abc3650627beb5c3fb1206d2fac551aea3174980fa4c6a3fa96a70035506300d9ad9103188450fc232236a512c0ebbe06df7d39003a80716cf40780450fc2044911238edb8f0206b62c596267af81a43dc9a7f81a078018c03160114104bd22be01fcf7d0340f004ef08fb12c5806bc00188a107e863e45df6258b0006228af1f6251401f706fb12c53746a1744f5ddaf7636664f07c21fc00f8dbf0c014225ed96c91eb74da7dbd891840d0311413e068184038a2a2fe30ba83a088f2895d0f7d7deefc61035d4ba8030607e118d62514bf4b63a6f8c206ba9750063f080b262c722b1cff1c71de040d752060c0d611ac0cd6ad6fd6dd75ebdd8d998fc1f0ffc22bc31786ef1dcd800bab59962514bf5a6835bdf5d29fdad624616c1d401830310d6100d185896b514bf4b93befb1230b60ea00c1808078e18c735e39158e7f8e38e6b3bcf5f6b4616c1d40c0c42287ff115f18be0c7c6cf9f185b0222871a8dd10d45e87e8ae836bdd8d8b3783e1ff845786bf031e00fc3ec652ccd2b668c2c4b5a8a5faeca08a7beb3cff452c62397500623bc3108a08ee40d175ad452fd2bf1ceb0e8ee8e6b2e (0xb3eba35c6bf7beb1fbe18c750148c0c43588a0823a05a1ba29aedd64d75ebdd2f7dc7337f3454dae6c5348c0260ef823e0330703cd40eb46b068b6ba740f5b358f5f6b8d <<< 3552))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d0804a5a44ba32aa2a15aa0569f1e50549e9d9c5b5c9b275321995128971c98962025945995939a924e29901b524f8e248f8d2226574d8b8a8c89581d4c1f552386858784888391828117, 0x30102858404830600058281, 0xa0b098a088988078706038600058584040283828101, 0x102090b0887078606850584830403828881, 0x20103850484830682050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 22 (branch 11 (branch 5 (branch 2 (branch 1 0xfa5fa4c3ed8f3b24db65e0cd933e8d1b591a7ff756ad3fe51afc7ffecd8595fd9b7937158dff83872978714cedb9bd58d051c9333d5cf6d81774dbb2ecbbfe89e5d4b6b1bca7e63b76e5fe3977fa14f6a7950ca66783bdaff78f96164f32b5f153c6ab19e1566d3bc7957ec9e0b03d64ed64f65e1f13fd6cfa49deb037edb03bbf7fe957cd3fa7e3ff617026f569a3b52f17f9fb56decd095aeed7ff95f5d9b32fbbc25779eec80c3e2b58bbdf9fd20ad67b556a2fbe1d9274b3aead5a7bbd276bc37dded4b497859ef3de5b0a58e4ecc7320e5acf84054b89f72f5ac6be2a7517aa2fb7704ef54e89d84feef5da8af514aa5dbd23493abb4a8dc4bb9ab1e2f50a895516aa29d4486995ad2c6a99d36e2e5caa6545ba8b3513ea34eacd456a8dd455a89d518a9eb284e4cd6120db6e0ffb1ac1ff78fced57669f8f72da02db3c68e1f1f1fffc3ffb875ebdb349657f66ae4d656367e0dbca5e1bb6e6fd58de51c1273d5c75dcb6ecbb2effa279732dac4eca6669d272eff428e7ff61e6fd6d24bcc75ede0ed6bfddfe58593c4ad7c5471aabe78555b4ecce23c2b764ee581e725eb27a2f0f699eb67c24bf581b36d81ddf59c7fe8fcad9a7f4cc7fec2da49dab4decbda918bfcfdab2a73d9a5ac776fffcadaecef97dd013bbcf764154b9e2b38bbaf9fd5533dacaa75081f0e8d61635d5d7479eef497af0d974150d2b6167bc 0xf7971296b92f34eebba20ec3cb1af0f2a57132e5e418d7c546a2f54586eda97ea9c92f099ddecab9517ea2b54bb635854d5dcd3ee285cd5af17b2a6d44ea8415146a2934dcd615f54ce95716ee5526a2d5459a89951a75656ea2ad448a8a7512ea26d4c99d13e61634503965db69e1e0d57d35d36552dd5b5214952aa6cd13271a2cd02db4df4d54d754a7548526a7f6944e5b255b6dc0d385aaacd3d77fb16bafa4f575495296bb2b235606b96d3c1b2d36e2dd5f4cebd29a6ba6daa63aa5a9aa554cb327065b6f06bb5aea94edae46b6de0d15d5b7cd138b422cd01a521b1b2bf8edc3ab6a4544b523bfc26baffb23463434a43d756aea9152c67d3eb66c68d9b4bce14e6dd018ef14d6edd4de9bdde96a63770bb8d6f4b53aa2834df4e354c536a283aa5a9f513aa6344e16cace6daaf1bb7537f7a5a98ddb2ee15bd314ea89ed37d385536a27baa6297513aa7fc09f7bdb3daabafba161d80030b658d60f6cce9c9b42716eba37a6b4df4e154d53dd53aa7b813df76ebb7d6f4e69be9c2a9eea9b513aa6d8137d37537d539d536a4c6ef5bf4fae019c3d7156755e9ca834df1c943a9cf4e95953e527594fe50e51ca7aa0a754f2de13b519d3eb806709edd38e597eec565dd70b54f541c713ff650f6c8e19b8ef76cfda8c5c939ee8d75951e51537bfd13ec26bae0a276a3b71d0271ddedb703dab3ab3ab1d027de94c53) (branch 3 0x99cb77bd720ce1831b1a738634e70c69dab48ee4d3a7d73dd741f874b7f73bc5435951393897aeb7d7ae1634aa777a92a6a83775bbb56f5254d50555a71a76aaabaa92a6aa5450a8d75908e3eb9ef874ca89f1bbad3b77a93777bbc56f5254d55a8aed39d3b5552a2abaa9aad514aa7fa2546a57551d28d4ff09c9ccbd740ce15d549537dc09c7746fa73a74aa9baa954cb027e1cedfd74a167a15755254dcf409f6af742aeb8289f61ed53ee66799ed59d5d7680ceab3408e7363a267bbaf5c2f76387be33ed59d58bb5dfcb40aeb2a7cabca6aab3f19b2954672c6b1d139c18ef618e37575ba3ec3d861db8146a64eda7cbb97c70617af12f83cf27a4b5d9e5f995eaeacb4f74f955655d5956dd55d5856aa58ee13e65f1f5e65f7dde963177b586b7ac2b4d3dd3e55615b7558566a2d54e59937d3cd3d5565d562a4ecf289f87ab7b6f77d3e53ed5655c755a56ea638136b7d3d53dd569d566a59bd137d3d53dd569d566a4cff7ad3ebdecf955e0f8af533a5573ed99d39bc4063a55fb4f1556a8b6eab4adaaeaaf5909f5e32abebd85f4f94fb556a8b8eaaead2b7539592aadf4f14f7556a8b4eaaf52555bbc47ba7cd3ed655b2b9cad516dd655f96aa72a27d78caaabfabe9e29eeaad5169d55ea65472cc9f7bddb86baeda6478f76417ddb86bafbb20b835fe509557c3ddf4f94fb556a8b4ae3aadd44ceca11b7de557 (branch 4 0x37b4aae717c4ad75eb6d3ed3f555aa2ebaad2b6ae54c689be9ee9f2ab6eab553ddb3f83de4f88958783ee74fafcaceaaab54d5715d71c09f5dc3d7d557556571b3227d77056d575f7667b876c08eeb0e6f29f61ed55d5619f79559c329f6a9f5e430d0b7dcb4d53a99c2cabcba69f5f3590b34048555596c7d4e397d659eacc74fbbebaada915166a2e2b3d6427d7cc90f6fb62754f5f42baadab8f2a23e7bc90aabec2baffa39432c094ea9ca13eb7ecf921f5f43385754e522a2e29bdb513eb7e485654ef55d522a2cd49ff4ff846ff7921555659aea915166a6084a43db33290fb56cf56e0ceac7702cd918f6139cacc0597ad18340b377b96d4d32a2b4a42aaa9b19fd8638d8e325e7d69d9f6347fd971da8e5a061d031a31a2cd016b5cb58b340c14cb4cb2ac39f60664ffdf5ff97c99ee665458d940cfb6a36a73eda9f2e41877336d4f0ba5ccc14f9794ffd4f1a317a472d6399efe084cffa70d3fafb31fb17fd6204aca8f61dbec3d410b32b6c0c1958a16d90ef16547b0f61cb2b144dea286d47fa386d23447c920b024ec928bc25ec98581376d81dd38831ffa49f349fff89358514ad2876dfe7ed4bdeca1dd47ff13ebb2465f75230ef3dd94fc4a7174af3fa5429cf6af264f84a28d449eea64782cd784dbaa90e09f065de7a2416662b2f719f1a67c3f925cd75f12ea8bcddfc8f059ea9148705985eeef204b6 0xa18d435a974128d5d249ee6b790a6150d2a12542869089b548a5772a46955432a8bd5091d496a17d429a8415086a747fd36d062170f8f8fffe1ffdc3af5ed910b2bfb22f2462b11ff048e52f093b710feb128a259267aa66ba6edd9765dff44f29c5b5853927cd27ce5dfe82ccffec3c43fb6913662876f051b5fea5f2c2c94e56be2598d4cb3c260da518a663d92916054c4dac954bc2b13fed95c89bf6047db607758ffd2639a5927c7fec290453ab495da478bfcfda94bd910831dd2bff18ebb2965f75a29ef3dd96cbee789a62ea1e7f4aa5f9ed2ea874f84f20c19ebaa869eea84daf08f75b2bd18e0cfbcf794c2920e26cc5234e3acf8552db84f72f3ac6be25950e2a1a374826ad49a4d827eef37a87350c6a5d1c8305feae9c5570aee6a41e2f28a85350eaa16542d692483065aa4125b86d72a4950d6a19d427a840ea4350c2a11d42ea84d50a2a6482110b144d6d17878235e46d22523d499d4912548ea6c88e88b6d1afa47a48a93ba92a4d531df2e5dfd1822390385221103d74ac526293f575274a120eca512081e0936b692afa4ba4ca95ba942529554cae9237824dad75287149be5b772859b265b76d9d1288de0975d4a9f308964092bd933c7525a85692f7f944c20495edaea4b52269035d66c4ed3ea7ee9fd1425fb97b4bc4bdba8d2918777973753baa56f2e4c6a19b4a54a952f4c2a19ba9726550c6))) (branch 8 (branch 6 0xa6344e597d13e67b578dd42947bcb9ba95d4eb79726150c9a51a53a97d432752e4c6a1854ffb4060daf7fa784fbdea805752f6285d4629529e952b267c64eb261c635228dd4a29d2a6956b269c66eb263c65532c09f54a855d4c59c61965e399d37031aba63795209da8f54c3b2a78d7ae17bb11c5f6a6499b14f1540edf55558d55d64cf8d38cd3471c4ffd955d320bbbfd1153d876d75c144ed476fb54fb998e67b563575d027a7e303171aba637b5745547aac18c32ab1865a860cbc6091af618c392be9e8b1f1ec964b0ed8dd70bdd881ab779bb75abadd6f374e13a696696ea74ea6e9cd438a85bd62c0459e8b5fc6eb74b9df75dbaf56f394eea1eb4b54b953aa876ea7950e6a1a54b289e8b5fa2dccefbae5d76b79ca749e34b54b753a753ba873531c0f3813ef7b66bd371baad58003a6479da00e58b562da7a2e46c6ab34048d5d74eda5e46e52fe802b27fc7ceb275c77c79c749da7b522df45c460cbc6291aeebb277dd17a34e37246abac9df1ef1da7acf4fb293c71aa7a2e23d82febfd5e768048d7b0c606fd832fd8594ec81a7d58f8f72d022ef45ef6d7f87a6e17b656c004e3ab750197de6edc08fb17033e6b79ba7a9f27e809a5ea03a9ba7c9fa02753e40350f6a1b7728458f57b5b5ff6ce600a077dc0ae075bcf50134bd40753e404ea7c806a1ed4f3449dd4d4ef47753cc271eff2e946b17bdfb7aeb (branch 7 0x3d3026bae0da039b2faee8f4a3d87f5fd39014be8072fdcbb40869dd322a027500a036c84faabbd020be80e812a03753440280aa455b5b81403a04d02d6409c0375900f00aa65472cc9f7bdd983aebb6f64d75e9a6eda6fba6daf284f802be80e812a01406ea02a9b664d75ca899d80ad015d402e381eec6eb70d98135d796f44d759e9f3ed5d72fa51b65a46bc8169eb44f403f8f2fa7cd8089edc61e3da00d76f595985eecdcea0257ea00d3eeb00427dff7bb0198d4f615013ac52e8074deda809d679513e81e016abac03aeb3fe8e50cb0390204f5a3a02ff797dd81a9bec2ba81102a5ddb592be9f35d657daeb3b50b7ebfd18289f61b3e04f5a17daeabf53da257daeabf50e7bfc227fbcbe9f3d968fea54e5d57ea7b44e3cbee30aeabf508faca2222fb5d405a3e70427ad0bef6f5a2667dfb370a7ae37b574c6f61d2848d630db7c17bba5045adb703fd381ff4e5b6459416a6cafa016c84f4f5f402ce48689ff44fbc6cfb022eeb4728658126cf284f4f2d7a5110cb5f344f4f5f7a5045cbeff84fbc6cafbec221c9b2017ad0017cc24b55f7d86db531b76597b6e072ddec61e6ae5bbdd28e89dfde675cb40c7b6c6c7bcc30ee661c6c30c7b0431ec7aca122a7acdb1ee5a010775418dcdebddb53cdf8f5946dac60a7d57d869c56b63d651b6363d651cb40b28db40c2be1cdfc0027f417ad1dfeffbf9d3e837dbb 0xcd3b03ef329cc203c40edc20098a0902600fdde0440cdc28098b85811a81317811045405341204c505811a81103207a80a7502209a808a9d0174e60e9e38ddbe02204f70af01770cf3d034159a0ec3c08d780fd75f107370f057aa1005601ddde0641b52e1608d5c241972b781905d407d4043413419504d4075405ba81903d405540454e3d8c32a36d1bfd195d8c0975c6e9cd1ab1e3707a08efb84dc2ab792a07a809682282aa06a8097525411500f53fe34e68d58aea4ae5bed35d666bacf94609fd07edeb85a81952d4cf1ecf6a6fde7ac4c92b9eb196ec2d6b8f4f6f84680fdc23c04dc2bcf40b04668330f01b5e0375d7c418dc3411ea8381180677782ea5c240dab8382ae56f04d406d403340f415503d4065404ba92d404540354f28c13b03eedeb85a8193dd6785ffb1863b9d3efc92b8c27346a065de375ea07ef256e11709ade4a81aa021a07a09a9ed4043a92a07a806a9923226fa5ea07a819d4f6a67bb937d2f503d40cea7b53fd13ecb3d02ba92f65671cc9be91a97aa7aea4b538a35b130ed01fd7a813c741ce04ae48da7d07f8844be9a6de07604d05019a81903a097503208a9c613df707b8456f03b4114135043a81aa01ea79a275da89f41fdf0228240cd40c821d40c81ea4fbffb80fe8479fde7b47813ba048674e61540c68e3b81b05874ab1a2e180968351b941da0fac83b81aeb207e047027817)) (branch 9 0xc074108250654f211a7d09e79adbbfe16ddd68e8ba1208ecb03415952bd4b3d9b9eb2d4109e2097a4276ec5ffe6bb2fb7309a05755e4f1042a5ac6c936d575f71bfec12927daaeb3fe90377f847ff577f4849e75753c73a26bae084edd9ff6fef3d027b673ddec71b3d031a3ad1324a81d9fe8d77b35d4e3fb760a7fe81ff50053c57e363fff40ffa86ddd21ef63fb763fcc13ff855435b4173fa19f1f7f9b232ef7ffd18ef47bf3e86863b4de1c0d7a077f8dbffc8f1f723e36e0ce906f621e1c74cb88035ef06a0e6e1e0bc037171105a0d6a0bc0371782d06a0f420d0802f00dc50882d06b505a0d420ea0b41a83aa03ea740cd3f01f976421ac11f8d3e3712a13efb8a5c56b783908212a814684e856a0e4235028ea104275025538c0e3d7994e34ebc7ac86347fa32d1bcd1feece0c7ab2132b3a58d7179d39bd3f1a71a7c6eb341fdeb2dc46e255bd65075408b41f425538a8117559421501d5338287af329b3f5b369cfee2138bd3f3bebaaca69e8bf58253ef7ba04fbbbd9f7ba01cea6671d63281b6ac7ad3ea87cbb0cb2eff2e6c2fd97faf1baad2cf7dd68bf19f5c3cbdf8d4bf19fde5e97fa38a80e6964bf19f50797bf1a97a5fe8d2a039d4bd2ff47350e2a64aa13c56635e70d2cd2d54e5d4e2a66b373a6fa5aa0fa839d4e6a7f5a09fd0f3ca95d41cf194df41f4235083a83aa74d5a6ba9a76523cd1e54b03 (branch 10 0xc27d11fcd85804a5fb0ffddf7130862e28106a10c5e1042284da12086285020d42084dd42084aa046a6344fa23c17dfbc024908ebbee2610c5c5020d4218bc20845ff009b42410c50a041a84109ba841095408d4e2236d4825df713b8a56f09b42942b50a3a84aa04ea7f1344fa29c17d9ee857509bc6c9be852856a147509d4c777278ed89c7610aaeb9ed39052baf1db133dbbbcd13fc5539ee86a14425dfeccf326baf1d326bae7b774fa2659ee871dc2ff461dc2e9667ba1d2cebb85fc574fa2df217dd3f218def542aea1542c85de309be85e862a17750b5430d7bafe397146e2f062867435590cf061d642dc17a99513e8bff818e9f88cda533d90ca859d42c85d0c39e04f1dc0e3b7d575c109f7f2ee38d8e81c689f7bd87b575c0ce89c740c777a72ec777b2ab2863a067ac2cf71dc0eba067ac63a07917d3e8c7fdf419f3f1cc69fc71b8e375974c2cf60fdd42e8610cbd06427d1adf1f46c2ba8650d2a1c9face135d78d11c2ba853bfc238fa35fa0dfeb4e77d434ea19434e63489aebc6c8375d711c44fbdec2bae764d7538e0cf4fbffbe9ff1ff4e2b377b3da9bdaa0d63a067ac2cf67bbde8e863a81c333f1e9feebe1862c85992533467d9fd20b550f2a7bc794ba0b979d43dff3a859fef16d23c8171c654f58c32ec69f3a0053832e1d6305367e5d8d38299c69e675e71cb3dcde71debd6ff4634e34e34d9 0xe5be8f2976599f457aeebce11ffee8fdc1953dc2f882bd053b886fe94ffef32995deb067e79dcc350b3da2bbc30dc797700cc5c7d75063aaef80678bd750621843cd0f8530bb8066288028aea0c6a145750621843eea145750621da81ea9c7a7d0d4dbffeb700d4ea3341ef006ae0371eade03d0610eb4094335062b7a0c3a802a00ea67037f5e5f027e162dc03533da075374c7d7294d7532d4ff87bbbd9f7ba07c71ef8d9ac4fc403516db358ff020d7252d3ea9fc39d3af458e5f53ff799197197aefba81be2e026ee808dfc5e6e8018026fc01ea02324ddb7a9926e997a00ba9926e997a2fa800a9fd4027d58e4b52a6eea6ee6b05216a816d5f403405500ba802a71c69be80680aa01750054c773a49744baaeb9ed9c13f46fc4baf2b013e80ffdff02c4b535002017394d75e3706bd17f7f916689744b5390084fa05fcd3d013807bbee1a03c5c5006ea03f1780d09b42801c00f143201406d40280d0c3a80501a0ca813a96513e81700faefb825c37429783181a13ea1400bf1a805f884dd402fc407501953304b6a40dbe852866a187509d4e3b3a937d0a50cd430ea13a9e689f453f419f9efc6a13430e764d75e39935d7314b2cdd777ac19fe46d0134c7bcf4fa29ff8f6f70bf8fef70ba59d69d4268750f39c26baf1a13fd4d759eae089f65fe18340f22889f7fdfe9596fa4f7c3849c3d07b852a1c6788ffe94c)))) (branch 16 (branch 13 (branch 12 0xaed40ef707e02d4b5cff3fe40df3a7cf5e1e40ac200f75108750f2bad43a8795d40a881d4e2a0750f2ba87ea74e902ebbeefd706ade05681a87ea1e755da805a98c27beefd706ade05681a87ea1e755da805a93c6e938a97d3f503540aea635976a598d37d3f503540aeabb524e138a8a3ab1cb49c3d1fbaafa38cf176ebbdde7152e0cab8b8faab5bd550f343f44155543eea7151755540b503d5394a4e1e8edce33c5fbaaf77dc1ae3f5bc3cd0fd10543eea7151555d40b503d536dd68ed7d3f503540aeabb5393f3a6fa06a1fa879d40b536d5a6fa06a1fa879d40b53c8304851cff50a54f6527152bae0ba4e2a2ef6d099387a7f9e02bb0369387a0ff32a87190f7a38a5de7150e295d4ee41a21bc3ec20107510879d6a1e43de840ea71503c87bd1c408caa07ea62a61270d83e413a9df720b90d6f09e840d10d115442ea71503c87ea082a59749c3d0839c64c6a77dd4ae435bc40d10d115442ea71503e98d41054b14af74f4d958be882886a20750fd404ebc85048510ea13a9a852a076a7b2909d409eabae729aea63c1bd04f413a9b2904801c22a9eb7cd0e1966d8f61a786f8414421b43ad436875103a802a0510ea1fa98d12006d0a87bafa1ca1ea875d401502886ea59892007a0af0066fa1ca1ea875d401502886ea59aa4df42b43950dba852a72db526fa15a1ca86dd429539512007a0af00d40066d815f07 0x287828d428875d40150288050dd4cec804006fa15a1ca86dd4015029531d520a801be87287aa1d7500540dd48395d6667a7f9e9f3df51e905270a7b847f6da07b2eb2db696902e7385106121d8917cc8d36b6a0da9dbb51ecbacb3ceaa8d40fba82aa1c544fa81e440f40ed270e23ff3a7062da83ea02fd5e1e6842882a1f750f366c0300fa9c6006f5ca53707a10a1fa879d41f514f58ba04df42143f50f3a83ea4d9090520bf5782aa506508541eebc770017514fb1926fac6a9be9ba9d2aa6ea9b526edd1d28334215907f02dd653794ea60948290254e38d3204fc04a99431a38f1c3c7aca38dd20aa95d73c68dcb082aa575e58d2b0ada0aa95d6cd595fd35e92f5c7a53db19ef7df4d94e9551a8a6ead29752c6709be9b29d2aa6ea97531ca9be9b29d2aa6ea975279424e1cdb1f7d3a53c555dd52d53a8d759a54d758cf5d6672f6756336905270a7bc5b237bd782aa53a53c5546a2bba82aa1c544b54ea726c2905270a7b7d3a53c5546a2bba82aa1c5453a9b5c93ea4149c29eddaa3a53c69f2b2a395be51a8aeeb20ac9c652781550e2a29d4d9aaeb4f4b2bae5dca099ea368293853dbba478a7cd0656417cb6eb20ac9c654f81550e2a2bd4cb7aa6bae50e574fbb40d75db1937d74d5a37575db569aeb9760c5ce94bee4e9a4149c29ef878da57d3e5065546a2ba0b75055438a89f516ea6cf0520a4e14f70f5f) (branch 14 0x4f9419505ba82aa1c544fa8b75327cbad35d76ba42ed750bd4e98d35d5ae0e396ad2156ba856a64cfa4149c29e9c520552bc1550154a8313e1d420a372aa3501eea0aa871513ea1c408150205d4c43024149c37d0850b542aea0aa871501f52c913fa4bd726c7e0dcbb12024149c29edf42142d50aba82aa1c544fa80fa9cae905270a7a05a97d03508541eea0aa871513ea016a266b96f74fb2f7663ebaf4daba6badae77e509072004c5cdb7f1a7dd965f4183a55b681551a9a83aa002a18d44c40ae344839003d1b43d060aea0ea898815b1b6248390035d41d5396a895e94facb15bd2bf6d67bb06572da2aca241c801316aa353507540054e58920e40098b5d41d500151775cb549aebb6da935d76a241c80131736bfc69e8e40a3aaea0ea800a8635129cdad920e6ba83aa638853e93358b6b241c801aea0ea800a966a920e400d750754005467a4e14f670f746629db40e5ac71dc036d12eb3d631d9bad9c939784fd7bc0de2df5d2091538d1ef748677e3b4a59b8b66b18ee2e5fcafcbf1a496a35ddd9e4fd05270a7a1d6c74fd29e37f6f8f1a78d39e8f8d3dbe219d1c7a905653f21dca9f6a0aa871513ea076a29bd3a41488740df404f559d445a9e3050f40a6c7109027aaeb8c94bd48750ed40ebca12ce809eabaa875923af5825204a9c71809f809526336b3c5c749c3eb9a67af59fd7b3c2b3d7ea7ae999e5 (branch 15 0xaf5552755254dce0bdeb694733f6bac743f6bac9c36424fd5fa95d7fd131dcfd58a8bf527fbc0575958802bf2c7a5776849fbed2bf53d78ccf5755755bb948cfd29eb0426cf5fa9ef4fb4e7ab4afd4b3a4fd053d59b283c77080f538b8c6a9fd465d541e502ef5c6535d6331fa0a6bacff872eca8c1093f41481ea7f949fbcba4fd05270ece2fe38d9535d4155141ce127ed75c6e93f414d75ff293f414d75c6e8e27e829aeb270ecee527e8293843ad7505540ed4e374875aea1da995cdfa93f4149c35d641590554da09dea341fa0a4e1aeb20ac82aa7f860848293878e3117ae329e90053b749fa0a4e14f6a7f513ea6a0aa871533849fa9ed75c6e93f6baa87a9ca527e8293853da9fd4d41550e2a7f6fd27e8293853d0ea7f4aa7f50fe96a0aa871513ea076a58e2127e829386ba82aa7194875aeb9e74d75053ca457e95b4ce83af266093f4149c29ed4fea6a0aa871538ca7ddcbaeb9e74d75053b5d27e8293853da9fd4d41550e2a37aedc6fc1d20a4e14f664e3333d619c272a72d02414ecd158cb40cf58c758cb40f619efb67bed96811df2a7de25a58df66e2d946d784ea60a0e321dcd90cb03df4eec7032c03cb99eb98e90db1a1713f4149c29eb4c6fc7694db654f6d9bf09fa3dc84b218ce6f0ec9e6d3e13d6d7617e7e3b89ba5bab375977b6d97609bff5f25d6e84b5d69b375b0dffe9e3471a36a795d66a 0x5caf0b3fff8d196d3f86fda9c6ec37eed9a965b89b6c521dd69b3642b2d825b771b826edb148763759b6a7fdd709b8ea596d3fff5225d72dd6ff4ed4f2bb2d917c1fc68cb6043ffbae4be945e5a3e1bfad3ff7ef0dfc6825f58ea566eb72dd6c37acbca9e5fb53b7821c37f4eeb4d9bf490f5a563d6da979bacdd6e5b732cb86fe3475a4b5c752e5b25db6eb04dcb1551b375b6db9b8d01376c5eb4a5eb2d4acdd6db758269f3cb53da9dddb6006b37595b5cb75b7426f1a32d91709eb6d801826ffd7f96a69dac9b2c8bebbbd3ba772d4f96c00dba5bac1e5ba4bf4778e9d26b851559e3459459465b4f634f1a3cea640d9a965759761be7755bf04ff30a8a90fdb2a2f664e7cee69f5b2b3de90ddbeee5ade90a8b4e4978a754b6a96aa3aa4296a75c51b9efcd8d2eb6d9cd5f7ddbeee5adea2d3925e29d52daa5aa8ea90a5a9d7146e7b973f0d3e7adb677a43769bb7d6f4e69be9caa96a8baa45c4eb93caaddf7bfc777ff798fad32ad67e1b3e1bfbeee5775adea8d3ad3bd559d52d4e546e2a5ce19efbb65dbeb7a734df4e5551754b8227413fb679f86faea9ccd7543cf9f9f8ea97dfe7cfe529dcd9de96ddb2edf5bd39a6fa72aa8baa5dc4eb9eeb1e6e9ddd7dfe529efbb65dbeb7a734df4e5551754bb89d73cdd3aeef9b3adbe7a7e1b3d6fb976faa1e52d4e796e87d7cff7f9f1b3d6fb975d50f29cfbf8ca6baa1))) (branch 19 (branch 17 0xe7c37f3e77397aeb59e0ef6b7a8b1ca9e559aab2b0eaa8ab2a373df9f2e5b0d76dd78786d783bdadf1e69e959aab2b2eaa2aa2acac5cf72e7e1cb0f5ea2d3953ad551d546e59a5cfc6fa72a75aaa3aa8dcc1bd73f1fa33bbbbc367ceeeefbdd673ef67dbbe7be3f0e5cb291edb8cb5ceebe653ad9b4e4d75f7fcca75b369c9aebed535d50f3b4b9f3b9dfd79b977ab34ef4f5559755855ae7bf38f5b77e1be9e69eaab2eaacac5cf65366ad86cb6ef5d559ddf877f758e7f3f95c01d63b34d35d7dfe57053d63b34d35d7eaf3cf94e70bd64e7ad1ee8769fbb6baa75c59575f7e51539c2f5939eb462fdd67abaa75c59575e0f53b9fa6baaeb8ce6bae5760f9ddf7b29e5aae577b97290d75b34b9f8d75e5bd661a9ddc3cb2e1efa396cf8e5bfbbbf14eef72bc3d4a2a737d3f53fd579d576e65c4faf6594b9f29ce6fdfdde3e1b5aea9d7175f7e51539e0fd6b5d53ae2ebc335d719cd75f6529ce6fdf86d755d777e3eddcfcf1a6baed7266bbb6f3e51539586c7efed98d9ee2ea9d7162e2ebefca2a72b0d8fdf1b354eb8b171759dd4e561e0fded9aa1e562e2eb3ff3d61fefced50f2baffdfdddf8ac77afd2a516baa1e7ebb35a9aeb3b773e51539aebefca2a735d577b2ab9f28a9cd75f7e51539aebff99d6d0f746e7e3b4373f3d1bd973f94a51539aebb65466454e6bafbfca4ceb6ca9454e6bafbbf5b5f35d7ed9971 (branch 18 0xfd7de19dcfdb3fef3475a3c575bbf5202ef77af3741ba1b1eee90bf708963cd2055795db8beea41709dc9fb4e2ff47e9b857405e58f348355e481d57dc7743b7dedae9bbfb1e6902abeeabccc7fe90fe81f2b00daacaff2fbaa1e57df281a7776eeb5f641f1ae5675a352057bbfc94b58253b776cceee5b8cbaafbc3ffa6b3aa1e72ba6baa1e67cb9e9dbbb3f4cf5a32b39b7d3543caebfe4a7ac129dbbb66549e1fae7d73acd549d66ee6c79a74d3f5657794dd50f2a4e539aeb8df33c1ce7be6baa1e72eef9d671dd0edef9f759e96a93e1cff73b9d3cf707ee4ffd73bcf5d014d5e58f34e955e54dd5755f58ee790f89e7fbacf0fb1e9cc4c3db6561cde577eece9dbbbeee977e63dddfd7563cd3f5575d54ee2f38253bb674ed2fdcee74bbf29ac79a74aa9baaeac773c93c7bd6763ac5afbac73ff73d21f574fdccf07eb5f5fed29d312d7b7140fd2cb5ed5eeaeabaafac773c9bc70cfafdbdd66baaeb8ce7deaeb83e7def6396ab95df467def759c3d3cbe7def63ec71ecb7f7dee7fbdb6529759dfb9cbaefcc79a7faaf3aaeb377e63cd3fe902b2bfcbcea8795d66efcc79a7fd205657f979d50f2bacf3f96abef73d89759702f594a7deb752783f7bb97cfb5389015d50f2bafbac7efb71d639e51e36b92b5387b07cf76bfd7e9b7b2b5254db1fffb674b32ff772f9b43d54ee2f2c773cabc70cfbca4f5ed67db354 0x3ce339f7b552707cfbca6e5ffe6a7714d9ff9ea6ff7f77b2e9dd7b2fb5d50f2bcffdfdf7b9fef5ba9f7eece9ffdeec842e5caebecb9488f58253bab9726ceb5b5b3a7af75e5cb95d50f3ca402d73fdeb3bff286bd973cb3c4f5e5d638ae2a4a53f6fc7eae3c1f7b6773feeeef7405e59f374163ddd09792058f3483520755e57d2178f4eeeefbddd019f374163ddd088163cd20d481d57d2158ef28053bb9ed81accafbee8d3d102174eee82beb3e6e80c7bba12fac79a40aafba90242e38bee563f3d10217441cbfa20d77415f7a6c222cf9ba031eee84beb1e6902abeea4090b8a04bed9ddee82cf9ba131eee8642b1e690aa42ea40913ef79ee083e33b90bb21f9eec89f1f3dee877452158f348552248d217524573ba74f642ee86cf9ba231eee8a46b1e6912a4291ba91248f1ca9ba131e690ea44ea42e0e9ddf8cfefc6772176f9eba1b1e6912a4291ba91333e338a14bf0873b91376e8a46b1e6912a46ea48b125bc7e8ceef6ccccfd0893d6ce37655b3e33876ae240f0cb32b9474cc3a6481cba59f1fee5c6676e90d7de92cba78b93b771d272af870e2f6e1c5e7e795871659bcc5ec516939e570f0eee28f49e1cf2b9f9579e56ef4e24f9bbd3b872af07eac5edd9ddc749e1fb480536927c65767c45df174a5d9f898f349752a75297a25695d9f1177c774b67cdd318f774d2b58f349952b752a4b1e354f74b67c)) (branch 20 0xdd318f774d2b58f349952b752a4b1f74695d9f12e97d37598f349952b752a5762453d2bb3e22ef85dee134f1ee559f2bb3e274db17ba533e6e96c7bba6744dbac59a2a58f349752a75294adc6611f5d35a087af095665caef8ba5b1e6932a56ea54e3a5aaead3b7d73e12fa773a67b0c3d5d4a92b4a3ba74f1badf8eab74b63cd2654add4a95d955c72a6bae7a526eb074f3edd9837494b32999f32cca667cb3e70f4b2748cfd73e1bbf79e5567543ca6bfbc1d39ef2b3e7decbbf6c413f79ef2f09cf8fae70f33e70f748fbdc7706c6e97f5cf8d75624b63a5a4ea79fe3f5c6a9e9dbbc2cf8e89749f7b878e859cf187bd9cf18143212fbe133fa6ad761093eba763b44aedaf3771bacd26d577b76d7ce87c6ecf2b1c567e2abd3b5b28c740ddb5dc9dc71b3d2b1dd2e38da96faddc74ab28dd9b5e1e3774e5da19e5595ffaed2774ee376795e743c3959e57f861c5c1ec7cfe9f8974bb08fe8dfce87d3b3ca9eb660edde9dd3b758873328bed44e1455c7b32493c2bf5f6df87da18cf4835122791d75296063cd29e95173c2e3595ce33e5c4c9d50f2bb085c59f26293f5a97f85d7dcae5f24f2689e4d5df58f34a152f755c575b260cf5d35a01fa5da9c9f65cd7543cd9a5adebb3e77c93c289fc7ea87487d7c7680f7684f759b37bf55d8413d22f51ee9d24f23b849e475752795567493c82279055d57610c79c1d24fe3 (branch 21 0xf7c24f3c9719493cd54c79ce524f35531e58f24f16fd50ef9279eebd87baceabb08c1d3ec09e74a59c98f24f3ef33e26d4dfc77e7f674d752dd764e9278533e16d5d8413f7ee49e7ba2f57610c32bb1a2bf5f6a09ea72a490250f86fef95d851878e0e061e7530a49ef470d2bb269764d575e354984fdd5d49e786278b13cf7d2bb238c3c2ec8eaea879b3a576472ec8eaeacc5b977bb949fd3cba5764718785d91d5d575ce535d71ca9aebb54bb238c3b87be4c3c6a6120b8f49878aeac74edfca3df261e3530915b7f6827c13aa9e3dcadbe5764d2ec9aaea4ec70aea879e530dfa6278ee9ad06fd313536de9fa27a8a3ebed88755854d55517ed91a5314a56d4e63397a8261e3eedaa091a9296ad3f6c55f2a392bc95d051a1f499f73446afd6bb1b77cb7e7dfe8fee0beba367959c3e5c7cb9af3cad7acbfddc9d32677f752f9e7958ec5ba1f2edd6ed3c67de68f2f28cf2953b3d0f068df2f9a41c342c7670f3db3ce53ef2885852488fb993a27cf4a5fd4f592e52cb1394b9b133d8958ddd65e553197592e52e524eeda5f3dbb692a77cf2effde39b7ee4aa8c68da834ec1d83bcd183be557256dd6becaea7de2b1da58e5dfd655e6a38ef8edd8acabcad2b02dd90bc351cf7fec6ab2afa7d6be9dfe9e6cabcf7c765c561ec6ad975475a4acfc2d9a269e1f7697ac5f27f3000d38d37dea1850f5cdd65183a38bceefa 0xd80d92e602dcdca1dd80cf79ee720429bdfcb8f3a32c20ac7f3e41b1ffa9ff6620fc03ab3696ea05b960408bde75356c26c93c31e407d33f4f7f4d3f4ffc0500b9ee750bd202ac07f583a041a71a6c15ddd57976dd0336e2dd16e8ffd65a260e50f5b2713808cdc34d3b973ce96b6e79c8adb72ae95747fd96147671e74b59740e34ce5cb7a5bd0179ee47cb77f202cb800cc0fb5dbde73953f9db9e72df03360cc80b27b9b620fe75ec220cc3c33425e3b5210ceb711e5db73c3342610cbc32dd294af00f5f7d84001eb908903b4fe780a7297815047a07f3dc82c11e07e7a8964af495e8d357dc5c118db92bd257a036b2ecb92bd257affa279072d825814c84f342800c05bb2e4af495ebfe14010973ce96bff7fe4af495e9ee41809776f0137f3a19f10b63434f0ce036125f704c31de065435e295e12a905bc5638eaf213bd294af807d3902033de25b73ff06336938e97f37bc22d41d50b57df74e4ac257a00e9ee765b06e9e405c092b095e815a2de7b9d82d6ee05ee3f9bbe3c2355bcf6a5295e01950275014befbbe25612bd06b1e02c17ab8625612bd04747585be7b9e56c809a955d00340acd3b25612bd06b00be7b9e0040d7034ea08d6be294a57834a816a807a8006eaa9584af47fa057ea004ac257a02e815834eef4a52bc026a285400d455a8fbbb880ee056e1d5c7f37a5295e005502950b6a02ea1fd450))))) (branch 33 (branch 27 (branch 24 (branch 23 0x5f74e27d70217034d5294af07b501f5025516ea1a54505cdee3a52be7c359be9f769dac7c27f3138f2a77e3a673759460e8ab62c22dadd92e6ee6e37eecb0f722ebf9e545efe5c8bc7753bf15cfcd459b4b755fd002f79cc9d6c06c0227863c80fa7ff4ebf4cf8037b9d41349bd63ffd83a001cd401f775ae5db7405dbb2d9682dfd968927151c0066eb3cb9e73036dcf38a72dba4e7396140671e730365d01ce73974bdc8106f970eb34133b73ce3a48e326f9cbbfecb472d8e7879cc0cf72055abf9b616fe7b061c63953a0df1da905e6e1801c6b97ffd5b4040bcbc32dd3b40a5f7d9bcebf720b20469fcf00ce52f01c00fc9dcf720783393b3d43759bf073abee2000c6dd96c79f7fd89a876e3bd65d977fd8f3effa2795c2d80580dc82f341875807f65d3ff0a2d8079e73597feffde763cf9ee41100f76f0027f3a12f107e3426f0ce028015f700823de048d35e3507f8ac55d5e427798fe3fd3914825de294ffe08e6d00026e3f9bde116a08a87ebefb801068fb4f73b2081b4f202ebe51a01e8ff9ee764903dc085c7f37047846a03cf699e8e2a02ea142fbee92a5a09e3c2a013575957d033441828e7b9e5e092ab4817475a33cd3591e827838e7b9e104eee04dd401ad7c4cb473501f50c6a1037414fd16e8cff5382a68f7467820eef58d00aa1a543ea89551f776b3cb80eb8af71fcdea7a37a80da87f50e2a27 0xd44a5f74d6b770157026d5334ab513aa006a145420a894b9b3584e6dbedfff7e6e5fc5339e786ef7dddbdfcde98a72fba6ffcd8d1caa636e9cb9c9b5d3f1ef7dddbdfcde9cbee9bea9cb9e73a7e2e7994e7ff1799b9cc6e9ab993784e6e1edff372e53f9e786e0e8fbbdf74eaa6d53d53551712b9e7f6d9c1d3f9b96f219e66ebdf74e95535c798dbfba04a529ce1c24e5e6a2b57dd5c4ee79fdb2ba5314f73c5e17dd5c798dbcb684e6e1f945294e54db3173d9c979d4b38a7db4a3ae7e94a735723b55ccb1a5294e6ae3cfed6de27f5e7e7f39def89fcdcbf8fe6e5f2ee483b7fbdafe885bf1a56fbb5fcf1490e29c0a1cb6efd83a96fbb5615b4b57df74ef0a575328c16f3dcf2925247c639a4432e7b9e1535d7c56d336ea8b185bc18faa5558c2de0c7067ddeb0ada4751f7744204a2e3f9bd615b48132a869508d7dd2255615b4812da867508d726d5f7dde620fd3689f4d7f4e5c7b9d927993b3ce3fd9e405d4a2991e5c7b9d9534abfd633ce3e7bcf3ce1415e79e71f3cf0c7f3759d2d7fe784696cdf2719ecb1269ddefe6f7f7796bd53bbf9ad5c335f7dd522cf8b9e173997760c1baf45f39ef1ef70a3067cf722496a779a4e8b475c7b93de7b9e16f401e40761ec2058f61da0300e740400cf8c9ff5e78d6a7a9d375b8ba02efa6c03e9cfd3277fa80601807af3fd9fe4ef075ddf265939cb86350b6a3eee9da5) (branch 25 0x237f0f0c28b8fe6f8924193ec80b263ce2c543da800a85abee9e543cd64e3279958e33a87551617337909de829fcdfbeb9dda40befba77852ba9bdc8a8639a597b9e16b5d7c4e5bad18faa5b31c1cf779c547ddd48cee3f9bc8132a87550c57dd2954812da87350c57324144bcc2d7bee93aa5ab93240ec83a7e53b8a97eba07253d6953fd19acdc0cd6a5f1db84c7bbccd395f775b7f3796a6299a729d2fba54a96a6299ae6fa2792762df5defbba93f9bcb5cf8c57dd2754b5739272253a977beeea4fe6f315f74a55315ceb09f9daf361452b573254d3f2b5fbdeb69fcdfbcd725f6f15d471db864eb8efaebd79da7abee97aa729d2769eae76e7571d237d116b92f6f8fc7bdf775f7f379f2fba5fa9ea7cb841cf23b65e44e6bf2ef3e5f74bf53e5ce38137bee97ea7cb8f2ca7e693f36dd1bebcb746fa5fe6c250f5bf40f8b93f349f9cbb0539e5f69f3fd7f4f2fde009f0027752a005cceaf17a983a4cf9e47755c09f9dea1e79b0943d401bdc9730e04cfcd27e6fa64edeab9a79a8df5902669f3cd2bf9a4a1ebfe16f024403e6a0cd3e5cdac808e405204cd7320609e3e01e204cd737d9240b986880ffc20204f1f334f9bdce344f2d8485cc344f1f2d4f599e3fcb036c092d6677a727e3cbb977e6fdfc797102669dbc17a7e57fc55f5fbf3dfa15fe8dbbcf75a3ef6c2d6ea78f1f50ed9f33daf32df8dd64f3dd78 (branch 26 0x9f20a6e1941a0beef04ab6beee1cfe6f3e414832a0357dd06d4f904a0a56d05d4062e2bf3fcc9f34fcaffef6ed82b79a3c8597e6adc776b061760cc4365f99619570615f579b3b3cbbc168317dd0654f904a0a41882d737d073eb65a44a552bdf74bf53e5ce38137bee97ea7cb93d57c27e7dbb6e8f361287a9f9a4fced720576b9870276dd19cff6eed3e7fafe9dbfe7fa19c437a87621d2e6b9e5bc32a0b418835726f7dd062879ac82f816b8b7cf23a6ae750c09dbff77a879cb7476dd197276dd1725c9be7e693f2df6ef1c1482df219a76ffdedcf2fbad1dbf37df3681953bf2de744dd64e4cfe4b3fed9fceab87dcf23b0427e7b77594cf50ed3cd2e6a76ecfd6d3e6e1e0aa8a1e7cd39e59f76d960ee8173f92cfd6dfcee3d9d0e6fa207dbe7c7ce796e4dbf352b69f2e7f100823fbe3e41496d3e76cb733a27efb65b933b749cb7ccfdff79fada0b41af65a8bff2247bafe27ecdb87ec53f7fb0976f134fe6e584fad8afe77fe797d88b7fca78ee5f5a6c17eafdd70ba8c242bdde114248550b2fbb890597f3784d0921542c8457dd09051a84d0a216422b904bf44f90a7ce3676f1549aebe55926977cb8fbb8be865e18fe6f83412e0a71af0639c092144d50b2fba1550f35935e0a71aa145cc55b4fe8afccefd6f174fe6fd807d05347753bc288590a69f77027f37817d05902e802bee80aa07f407d00573f2160 0x13a045a153cd77beeebafe6f0a205d1e2fba5da9e2e755d09fdffeb372ceea736173612852006a77d366e5df327750f1e4b81007e3883738d778157ddd65fcde054e17dd2cd4e17335944f7beee0cfe6f02afba06a815731d520377beee2afe6f0a2fba15a851727c8aa20bfc71f73c8ce837f3fbfef7d3f9a9f1f32d1edc7318453e597573a8e69e69735388efe6a33bf9a507bef3f927331f09b39c840e78219f922fdabebcfed67923d651b51828b2ede489fcec7845de7b7fe1eb64bc099ed5b27e30e050fbcfec29eafc15a8735bc8b6dff99542c05659e773162306dc02aebc4288d13228456bee8884ed44488d13a2842a885727f45b6fcc887976f2349b6be55d26977beee49a277863f9be44dce08d7dd122879ac857845c6dc23e0aa224d911ae1cf63d3f2aeaf5bf48ff493eff64fbca1226eb09f9ad4ede34f6f78997ddcac4ebf9bcd913a2a5f74af511a2744c9b2e5929deae9ef7ddc91fcde6c88d7dd2bd4d97277aba796c13bdefbb92689de18fe6f936e137386c88d7dd2ba879ac9b71b2e4bd6da165d38716f7dd2bd4d971e78699df4f9eedf3d62be9f249fe49c1beb79427f384fa11e81b53bc4688f4fbb923f9bc4c89d13e84da11afba24a83fd03f4235c20ef220139ff5c2737ca1224c82ab982521efd8213e7fcf036a03d9f327f9b0704ef1f4bc7addf7849d34517879132fba1fa89d0f2e674))) (branch 30 (branch 28 0x4defba1fa87971eb4bc86ea3fa7c93efdf1f9137731396fd5a44dd09e5cdf403bd09bb384fefcc1c0ffa99730d13c43fc83bb8e04dbcfd87fef3ff3d3be9f3cf2fb3ff3cf2fb87953e7a41dc0de0f3f50f9f91ffde241bf672881c3c207814096a3dab57ddfbfb91373de14541056a87935a86d504ab907ce5df4dabeef7dd132879ac89784ab820ec7a7e498e5b57ddefba29a89535a8285cfc87eece7ad941e7b69eb09fdf1a6fdf7013f6529e34b806d18eace9f952fd9ca2073054f88833798a20a8045f740b5314d6a1b54022e19f3d69f9a4fc396f71fe65093b41af0beea6b51cce89dfbcd571eb3c869cff87aa969103c3cd2db56e69287adf400bd72b22a006a3964273fdb2dc57e04ea5cc34489113bc702441524e5b5939cbee55fd18bdd4a7f7f7dbbeff739440839b15fbcf9c17d1cd6ebd8cb7ee73cb6b252e3da7201039de069ed7de77d9fc7b3da53e41526965e1fd5404b80eeb3a7f7d40f02ea5404b8f5ba81848a53677ca2bb9320ba80276e90dfa3944086ea54e6a082a39f8061c6423d65254d4750dd471fe60e9fbfec40f5e9103340f3f3fd83b4ae9ea72881073cc15b8e12876d9d64bfffff957c88320ec827a4e51020e5cc42b4fcd5d3978d2a1d7905473f2194a5cff293d5cd830021eb0d190884fcd5d3d482a380bec344ff84fcd5d7021d3861676d459d95125ad92fe9dc82a59d3f3574f (branch 29 0x5103cdc5aadd4732410047a89cb751c813cdeaeadd473fc27e6ae9eae1074edd32ae9ca18a8e7e438c8db52205cce13f33943151c8f8e441575c93572ec309c68b3651bfe161863465d3f3574f539440b99c27e672b92e107a04f5909f9aba2041cb98613fee93f438f9d5a4e9ffd3f283fb574f51020e4834e7e438c9529590883f3574408397011af3749d20c65613b41adea1e829523cfcd27e03b420d2ba7a9ca204c5033f6d4a1e375295fd6e6b4e57fd14eb737a9a53e9735b9c5315cf5b9b55ddee856f3dafe7bbc787dba03c80894b99a577901e16b5d7c4e5bad2e7ea5b5cc1cf779b5c7f377d29823fbba52fdc3ab8b8bf9492aaf70e6e14ae67f3dafe7bbc787dba03c80894b99a577901e16b5d7c4e5bad2e7aa5b5cc1cf779b5c7f377d29823fbba52fdc3ab8b8bf9492aaf70e6e14ae78789f3d77dba02e2fe524aafae6d39bbebf9492ab8b933f57dcf3f2b1e3956fcae2e4abbfeab79fbd5ccfe6ae4fe771ecf36dbc7ef67ddf7ce8b681f5cfe2505a57e4b5d4faa529b272b9be8f1fbfd1fcd1a6e94fe524ab7e4a573294dad5ccee9ea95a7f7cd437e77dc03d4b986e99f8f8b71a297ea9515ed6adf973c62d5d6dfda4956fd9d2e6529ab99adffae7f1702a76b9e3be8fcd1b294d5c9fc86fb27ebdf4674f8fd1eab9a6f491bf386e9c3c76fd572b36b6bcbdbf3f9333d65e93624b7d619cfeed693a6 0xd6f491bf397cb986733f90037af1facedb6a9df3fbebdb687bf17b5fcf5e79f89cdf44d5cfcd1beebfcf527effbdf8bd7bbae4fdca5edebcf3afa7f2e7d4026ae3eca79ea67fdf3bf17af3875cf527b729f7cb93dfdb3f7104805f77eb2e729cb9d7e57d99a4ab79fc86fb39bbf6bef376da1b7e7b2dc8824073737e7c67f20beefd65bf3db9d3c7473aefcbe5bf32befd7c6c6fccafae5bffe20f5c65e72a7f7ff811a94985441334a5dcb67aa9bc013b67f427ec2b30cbc5fa1bffbf876ef042fe6e12feee2209410bf9492a09418841731e9f3d3f7017a73af4feffd93fbe3a3b99ca5c4c7b7be7f6e7fae7f7573bfaf4fefff57b67e7fe1e7a4f6407003ef99edfcaf1e9edcbff2cebce6fa3ebfbfd1fcd1bef0266ae60e9fbf5ef8a64d9c99cf9ef815fbedab983a7af4fedfce5ff47bc077283667e7fbb623dbc3dbcc2baf082a5a6fccfcdcc7a533d39c394a429f93241392e6ddc32930a8e7204d267801a02418f604dc0a7ca4a74ef9485611f95fe2f87e08afbdfcdc55fddc5843e8f9082145fca495082155cfcca9f3df1ef7f375f7f77113e5fca495082e3ccddfbcf5b9f95f10422d6e227cbf9492adf93e420b94bf3f34cf075e2dfebe35f3773767a1b7e608fcf7d96fbece6e731e9f9f1b133d3986533674fcd33c7d79d8e7197f94fcdc94cf1c3f5a4c2a7e6208426783e772f845fae6adf971e66699dc2)) (branch 31 0xa6a9d3be56e07f136d58f3c6f8ca65c94c8d1abc95bee5d00292ef94fe57f90ef7f37017f7708002fe524a81d73f32a7cf7c7bdfcdc05fddc2000bf9492a075c9dd3877cb3981753e67b9642ca4b3dfb80434a4a74ca678c41bee0832525fa3299e374369d359beb14fe675f1ccfece93af8e6e16102955006ef6b2f02f2128400fc7e0c2ee32fe524aa6420292082e8617007d6f2128400fc5c65fca4954c840524906171fc60f901f87cedf203f17197f2925430b99ce6e32fe524a86171e60a79eca7c6caa6e32fe524a86170e7a67c66eb4fe524ab7e4e570fba7f32bc6407e2ed0fe524ab6b8f9dbe407e2ed0fe524ab6b8f3e57868ef93a8400de106dc7f3c3c60e7dd2bace901b9ad2ea72b9c64f3c3755a29993976e55f583a42880e6f63a9bdbbe4ea10035c7999ace9ab9d6532037841fe1339f3f43b49f7a4cf075e007e1b66407e2ce93ebc03f0dbc64753e33cbaf3c7527b72d0394ea8be80d4a6379d422d67f2bdf0df5b8fe6ae6e4031542a19a025b539eed12750a3942be1c397867e67b0873b553c6e710325283101adb1a02a9cbbab0902a480d555b7e934473fb756aa3500dddbfe1dbcc7e1e76f05eb9fb7ee41cbda998bccaca9adf3d633bbcff8f0907c55f8d6fe1db0773da826ee1fe7f0b533135be7aae7ed05e19b92ac86fef8efedfd8f7c2963d6437f63db9537f725a77c71e29f5e579186fd (branch 32 0xddfd9436c679e58a7d6fef8d946fedbf777f7c7e273ebe3bfaca37f5946fecbde6d6f8ff863cf04dfdbbf1f8bc13fa5553e3bb3f1dfdbbb7ed83ba53eb1ee575b4a954ee7befd5a81ee078f3df6d79aaa61af37f3df7ee07503ef3abe7f2d0d0e2a2fb6b7e01f9c31f3efbc7b7ee5fb4bcc0dbf53fcd8f3bf69dfb97ed2d6dee40d012d1d40f73df3efbc8e54fcd4ec0ae1d03d53b85af3da06cb9b741054e016553f3571ab9cff2064d4e4120365f3eff91526a716ac06cbc8e68e7d0c837a553b2e79cb7c0dcb571ee4f6be7dfa1b9cb9e71d240dcb571ee4f6bc7bda79b88297b4cf01cd0e9078e7207dfb0791cd431e1840bf96bce8843f97867020954e20e0e778aa252fff03566bcf7aa240f61d54b9cdefe5a1c544810dafb6b7dc72112a71075abf9e7befd83c96de4966d047920ce4490047920e715304187b921c5539ca1d848a9c20ef10cd054c14e1ab9865220e036ad0d688483c7fe79d2d3c30817f37e89483c7fe7845ac907083bbd517f37bfbb90aa2fe5c20432befb8d42620ed5e4273943efd83c96b723fdf9020c90738a987b9d9139b9e7534f202e530a883849da89f2e2a6033cf73b12f3943efd83c86b734f5f9020e295fcdd575ffcf08d1589f2699e755ed544315048bedaddc6553053823c35b7b9e65253cd12a9c2ae0c67c405703eb5e757cfbfda1aa8245f6d6ee0653823c35b7b9e65253c 0xd122ae0167c429703eb5e7578b594f6037dcd98bda40befcd2f3b06016ad81f69cafb6b77156b6f73cca4e79a24299f16bcea6febf3da843536b674f6bedaddef725a2af73c5af3ae6b12fb5adf89bbc3f9f9ee5f6b5b784091ecb0d6f2ff3478f9ada86765a545f6478937449c40d889fb5adcf888b402e37d59fdafb20c4fe52f3e71ce88d20ef0892a9c0ec88f269d7aa268b4342a20da81ca868b5ba588b4a9c0fc9a75ed051415306986b7df2a9c41c21c8a7269ce2a24086ea0a2a1a2fbba4e80ca7c1a78786032e1a2fe6fe7be405f0e7469f04ba05fa54f841ca890206a819a8689bd4285f6d0d0e31c93df6caa5e1fc73b5293c392c69deb547f77daf28f272bf96868736ba67ffbcfd4d0e7949d3bf703dc5ed7f33959d68dfb62f5a39b7d1c79fab04a76eed6a75ed26e943624ffae5e6066871e5b6529687266c58f3bfbd83cc0dd7a5a1c9cbfbfaf4bcc0c6ee4b5f9ea4ba45afa33f349f9cbe65a9a7b6b79ea4bad4f55cf526679d0d4974a3243ebebb394bd3cc24f51a9eaa70f26ea527e73a1292e9be537d77d9d3d7926e3438f3094a4dc7a93d7a79e73b494e52179db9496b94ff7d526de7e7ed92d0d0e6ea9786b26d9cfe5e41b438fe67eef10f173ee41a6a6128af7bf9686873294fdff2053fb6e68733badd4bf60ba5e0d6f37b434386dd6f3f9029fcd4c2cd06dd6d5fbe7e2d4f8dd7bf2879f89c)))) (branch 38 (branch 35 (branch 34 0xfce96a6c668712f451cf527e2d4ea1b754bc3593bce7fdf250b534739f9d2d4eeb9a1c28e7a93eb62beb9fcc5fbb439965cefe6871e771cf6307cbcf0ce6f89fe7ebc1953f98bf1c109b6b159e6efc86fd14a154a4d026d4942e35527f2053f9a985bc6b250aa5268fce9725a9d9f5254aa7a6828bd865247e6b2d441a27ed10835bfbd81b2d1ceb8a4b5cea4d453f1eb5170caac21575e1d1af29be7b803f960bd4d3f5fcb43438f9faba4b43994e5a1c9800ab08eeedd79a1c9555e796e153d3e7ebca72e4f0743fd3e7bdec4ccf0a9bc1d3c67e7dbe79a9d015efe5a1a1c4d9f1b1ef713b676d1ef68687265a1acfbfe1da6f7f2d0d0e26cc4cd4c75e33ee2e36fb6ded0d0e14fa9f19fbe36f9e684d981a7ba54ee007931feb9ed49e7f27fd9006ec07f779313d7a4ff9cf764c785e7e2738007b47d76ff45cfbbcc15bf46faedfeefd38ffd7ed0f3906b7e8cfdf7e152d3e526352f1073b72ef6afae5a1cfc9a97e80fb6b4a5fb0657d606d4bcc94e6dd8c7ffef8be5e4c24f70079b76bcf6d7b79b925fbde69e5a1a1c4de6b3e32d796a6d268727eb53e68725a88344c9fad431e189be27ee41af619f29a52b439bfb756b5f7fbb12fbeec4be7e7c91fedd31d60fe77b525d496d357d73ef6fee1c3cf026872227ca97bd798afe5a1a1cc7a7ed4b7f7b8bf9d798afe5a1a1cb3baa969f8aa409a1a92586e9c1d3f3b77 0x9929a24c79e4f39f9dbe3f5529f16872ce52bdd7a6f3b5f33f9dbe36956537c70de20f2d0d0e1df5004b53eb18aa9ea5cb3a5c6aa1dbf5ca6f86870b7f5acca6ad431e1877e1a1c3be3b5f3f5cb50c686ac4bc31cb4eb8f7da73c98dfcf9c1fbafe7e033eef2630f3efe38f3ede467386a92d73a73514df5d0bc656211f95e179cd17bf9686872dd4bc359dfb9ed665e79698b473abdfcb43439bf2bc66f7f2d0d0e5ba9787ec154fe57f1f1996a18f0c4df077e1cb169db66fc58ceea6c6936878e1ae077c76cdf1dde5fce1ea4b5ce915428525537d6a290678fb90696a10d0e3cf2d39a1ec735a1c95a8a2d421a1cdf952b53573438fd2b508892b5e3c66fdf5dee6010f7ca6fc017c5a8824f4efe7e4df89b08e595959d6b3bfdf5d976564f381a92d73a4350d9295259fba6e018839e742525ae3740c9a250c735a41ccbad312777efbfb1efa2f263efbf9e4c7df7f3c9857d0094d4ed5a4188096873ede08283f928a00fa073415281de3e924fea54558aff3ddddf9586fdf6daf7bc32bb776077f2d796fcfc87bfb6fdfc8abfb6fdf6e0e71b1a1c36cf0bedadc57ef786778510a7c72865ab98468ad0d9ba6ff1fcdef08b5374dfc0697db7bbac37b7b9d86dfcb7e7438dc33b40c81bc0697db5b6f701c1dc0ed86f9b3c07866e35e5bf3e218a80e5adb7bef0a214f06d50dea01aa3edb1b1a1c7782bcdb586ea7cf6) (branch 36 0xf6b7bc1f3c80e7f3fa07a5e7c69f1072d6dbdf79bad4300cbedb1b1a1c6fe63096b7953cfe8b01ee67e432ef16b6defbcdd7db6363438dc7b0512f69f7f9071f7fd634dbfcdade58bf9cf3a56c72da1c23d6544dbb6343983027e6d9f991d613f36b6d8d1f9463812e61c099b7dbdb91cd4967954d0e630da1f90fc87944d36ff36b7d2979d433722bb7e6f0c7dd7ac9b9ed9e04e4076b6dca696c6871b91c6fcf23b0426df6eeb26cfca25c6cebd3cf375b1a25b9879a1c6a474b64b5b971e4511ad0e7458dbe1887e7925f9cf3177b43cc5df9cdcf25ed0f3076ddff1bf39e5f35eed0acdbffecbfaf353a9a799eb9c65e406fee8349cbbddcbdfb1535e5dd3fa677bb573da6e51778610cafb6c6c6871bf86dcff2c1909b7e7bc80e94ffa7a43dccef7db6363439be89e835833aef7db6363439e469136fd6b7dbcc2ce4fccd3e3638d98289f9bda7dfe4032b536f38fbffd397e5cd0e371ee944fe0d60cfa6c6871e626ca896c6871b91d82136edc8e7955f944b9d0683286fabf20f397da0ddbcb638f086e4541cef3780353d70656c687279ef201a8f3c8a0dae74edf0fc58cf3177e73cc5cdc23da3f39e60e6e7f6df0c14fe73cc75d86a0e7cdf6dc48db5b875e216fca8ffde7faff5afff7e6d5ddc82cfc39dcd85de1c43ebedb1b1a1c83bb8837f373910b7f7351d4857ab7180fe841aef971f6d8d8d0e0539fe79 (branch 37 0x20d36ef53ff3732135b6e4538dc7811ae9406b4f313367509d06edf77ce2b71e36b8d908775b924d492727cd1f9dd39b3ea453848fb712b76f6f3f96fe790183fa1225e7c6911708f9cf16b6d0e423e7bc80f1df4b720b2f6c6873f093373df37239bf8d7cca13f36f72d8d0e6fa27a52dcc94d8d0e3759a9e99a90d8289f9b64fccd3e72ec3ed8d0e4b7186a3cf229a1cde4a1d3b053b52f30708fa127526ff37db7b96e25dff37db7b7846d836ff3f49ed1ff3ea51b75e20dc42dda826df97bcea584bebf236f660d985b51dca448ed85fe86e09fe8b7fca1b823da6e00216cfed12a275f6d6f9a86e656df4f689513afb6b6dce89833e88fd067d7725ebc14a425f4dcf0cf6be66949e1847501151b1a1cac446a00144328856c68812215b1a1cfce6e7beca10a9a8008571a9d073721a158510cad8e6c59a5a800510cad0e7a5a12215a1cc6423b50b9a803438215af92d40030b6419f99a7c7d897d0874f0036428865122d0e6f55dcfb75cd7fd4b0de23eeafa86e5565bacf082dd3c439d3ad8d6d806fa0769e21eac7db039c3fd25ef0cb39e6106e7da78802f5cf127a78873c33eb07dbb73fd33cc77eb29b2df3bc3db3f6ccd4b612c80b7ef6512c19fcb6363439e7a5ab8d451a8a39d7a5a9fdb75b233353095bb8de5235db59fbb7106cff5cb71073cf565b887769e196a5b5bb72324a7cb8de71f96a7fa71b98a 0xa72e96a6124b8935526df86df86b3f76a19cddcdcd8d01dd7e74b92e6194bf96a19f906c96d9f6e9a997a6a796af4f9fbb510686e616ff39fbb510e0d92d4b6485a25a9fe9b92d2d1f45ab0f61b915faa6145be76d2bfd7387dbb9e2d0e373097e74b63438dce859ba92d8d0e4b7e5b9dd73438dce828c73f5b7625c63cfd72ddc6871b9979b9d5b4cb73ab6b5acfdda8678f3736347e74b50c73294b8dcdbd67353c57e6d03bf6ed6aa4bf96a18d8c71fe7ebacb50c685bd4b50c96a211f1bb8c78fb9a69e4c3438a943b297e8006d7587ea193ef09fd73da1c6ea3553a634b7325363439d7a5ab8d8d186e996fcb7241e64a68737c6c8f715913ebaf370cebc28d75eebc53299e0453e5c036bf3a5b9d2d373497b63438dcd940beb3847f9ba983a5891cd8dc8a71b2b3f76a18c78b76c68106a5b244fa78619780a2d0e59cb9a7f26fa32efd7d0e3f5589fb07036da1c96873af4b63461ba65bf2dc9468ee0f3f50c6ee5b1afadb91019d82f653e5c6e74046fcdd47a93596a18d4facd8d0d54c3296c9032d0f9fd87d7587bc13f9bb0d92c46abfa941a587eb9f7829ea5bf3fab02065cfd0761eb6fb1fdfdf7f7df7f3c987cfdc1dafb96eb7f74aff7ec77f3f7dcd34f263f53842b7ce9b262d7eaaf3ef350c31f1e2639814d8d665bf2d442066fb3c7eb6c73f3a5a8638dcd94dcdbdf50f9fb98f871acf21576fee7b77))) (branch 41 (branch 39 0xc628fcf10c035fad6dcbefd1b11adf3a9098b58d2dad430c5d8730b34c459aa9075b4c583cb9102d4c7c3453efe9011adf30992629b290efee7dbf3f95dcf8d2d36779dc12d5c6fc65ffb14ac264b53ae66e437ea20216137f00b7f62a5be3241c98c9afd8ad610da5bf1accb4bc6184c96cfd8616f9d4b56d3143afdb61a507f2df95ca014a063854c7d275b6f93f29cd6ed5e08d41027affcd4a26e5175ef7ad5b823dab5e3cf046ee7b89dbcdcdcc2dba51e707ebaee5728dfdda9ef9b97d6961a8260efbb535b7307e936c96e7b4b5364dbc16f87db5b6f651bf0285a96fc6bcb7e7c4b5364dbc16f809ad6dbd940d8d0e36b4e69da7e55f6fdbf9b8db5da6c9b69f6d6dbd946fc0a35e5bf3e26c9b6826b5b6f650363438dc39a876cae1053e6deffdcdedf7f7281b1a1c790cf0cc86427e6d6de7866c6870db9e61a9838fb36430b8fbec3d086d113753ffb53a9afb8879adf9c5dfd9d2d4cadc772f7ec91b5eca06c687023eba09696b7f644d4be10e8a06c6873f9104b43933ca1091adf9a4a06c6871f7d7a12da944fd8d9d21099b1c288f7e77fecf8f7d785e9b4505bc17a9dad79fbb510913f73ed73184b732b3532b352fbcf79e0ed22df4d8d8d0e37f3a74b52f8a06c6871a91de613f171a92cf3370779fe6c50138692da4d8d0e742944b63439c689f9b53d3363438d4c4c28e798fa6d6774b7ad777a52d8 (branch 40 0xd0e4fdda883708e7dab51e68fa94ce12afec5a9a8962a3cfe4d1bad6f0fc8a79a0a201e3879a1a97c17a8d0e08bd7bd36a5100281b1a1c55d7584b53d3140d8dce81b294b8dcec68f79fe75e9c3ff3dd6c686e3c10d4b92d93f76e2183f9e513b92281a1c2829da79bdb9d194b73d137006a007a8a16c6896e00d401b1a1cf5e74b7006a007ab639045b801eae7f84b7006a00e043ba74b5003d450b927ab8b1cd48628f8dfc6be4b50013ad91e66d4b79ea375025a6871a803c003a9ead0e7d88b70c33f45116e3ffeedbba47af61bf7f379b5b5f61f14ce4defb6d2df0d786fc6cddeda704d6ea4cbdc71ee3c86f552936e6d9b6ae185a5373909f97b8b7e5c4de7b96c5036b6b4a6e42597b8a3ebb375b13102d25b51aa9f5c8767986a5b7c5a1c6aa75e96ae36343724b0dd32ddc68acfcda96cdc31a86737737363402b5ea7696a19c6cfc839fe53c6c73a74fdff20e3731b16f3536f4a6429b25a96cd431a37423e1a6dc42cc9f679277b6be235a5aa8b3a4c4cf55b6f4245a4a2a02fd7bf6e2565b88385153ee10d3dcf9aac62daa1eadad26d51aca9fe8aed431bb89be1c39a16d6850b6b4a6aa7e29d3eb9285a862dfce7c942d8d7804e5bc944c245151ba814a16df1556d694d54da7496978619a72cbc31c28cb79ce52d266b73057aec3f7ff95e7704e72dc98ff95e6395db77497c6dd616d6909d44d4d9537d7 0x91fbf1ff8ff9372616e59265adfdb771f6fbeff1b5e92e3fc7fa4b0e93f16e7624df74575fcf3f6fcb72f0a25e7fd0ccf3ef795a88736dbcf15a2eb0cfedf0cf3ff7bac33f6fc9cdf6f051006e01f6b410a0df90ce093c7da2842837e41b826f0497ce6ffd24588fd96a2f6e0a6fcdfaeeb7bf9fefcc3e6a910281a1c54df10bd0315068eb2e01cde44dae32c44b37be1c7b87e7c38f37bcb09bce229e550686f797fcca3786a97a8d5428a8a876c1504f6efc5b911f76c68939efb0a6e20d8d1c32a834146678f77b551ba8a87e8c7619e1973f24f106e69208e9ea3551ba85150a2a3eca37d7a4e78a070a25f7fa3b4a2769c513abe6e7ae7823dadded39d3c11b823c00a264e6f3bb3f154b8d8d0f00288079f0c69e752d3dbc2de55200dc02dd3ea2a546f6d546ea02b5fbd7da385a866186baf0ab69506c68e0e07396aa145454a8fb6b651b54dbc43b3bc9cf27f140d8e2a40beef0c6e18510c6e7ba09f3c11b821441150281b1a1c5de3ae3be63933bed949bc3f86fc1478c9b7f070265d6ea4aa61ee38f73a3f0937ee1265ee4940f21a5531fd6ff0932daec944d5cf71c7b899c9997986a4a07097f4bcf2c55aeb81872b186fe28cccaa05df8afd786de08c4caa736b4ba9f502daef9547b7af947904fc73de26add652a8944e93a5a1aa983a5ab809f92a894431a866e93785dfcfe1b5533e7e7f21f1738499992)) (branch 42 0x89d49140a996f2d67670f1f951dde17cbc886c6871527ea61e09e4caa736b4b7522e2a3ba17d14459536d441a3849954e285b5a5d3aa895e127f46b28553cb6380fa1c16c99285b5a5d4c527c5354b6942dc3153ca678fce26b4a936f117af7bbe5b8605fe382dd3531b355039ea5b4a12886347043265538a16d694a52553fcab425d6928551e0d473954e6ae145c54b855e9af251e553cb1467ef9b5ff63bfb7f2b43b7f7b17930dc9828930f71279c540a06873b35474fbbf96fc94794ac2a61bc1678544a06c718e58900573c23cf10dcf10513c47d26bb59f0ec49bf9477daf6953cf17f2c7be6493d537e7393cf04bdd673d46ea1454fb7f24a8dc09a802af7ea5bef726bc00a264e2880352fb75e00513276e5a788144389230511024887581673cc2c5595ecaae4a06c6870a16d76c76d31ff74a0dd7884af68a06c6870a21cf0efe96113579fdbedf6d0e71947f249cb8cfb281b1a1c79899e43600a296e72213eca02490ca9219c283c8584f5ab8e8449167d940e124d1c55cf30d4924f4cd8e3644b288b3eca071f7f5109f02587f8c9bf3f724a811efdbed5225861d6787db9d2f3cfe44834381ef4dfc24f99f4f81208e890281b1a1c79e4b88912f69e7ba6e533ec93e6509fdbed527a2f8bedb1a1c6e3c491ec1d2491696e184814124922890281c248b2a459c283bbfcf8926c1eaaf75f6a74bc493a32fdb (branch 43 0xedbb84900240a071bf851f093e67d3e3fb281a1c79e4bac25526c66e606fc903f9fe60e9548b75f24803612459522cdc59c6c829e24c926c1eb708248014401a801205038a7e09f96b8cb98efb6555f0fe0a3c7f76f6a58badd492886120e121d2211d3cfdcf21ad412cb771c282d3d829285d55cf792547a983a49218e36121691ca92855732510c281c240ae196a0f4938a16d7556a277eb4ecbc927142daead544ef11bdb4a2196a134938a16d749aa272b14091fa4dfdb27aa53b9e5e00510254a84900e7bc00e6a03b4a9515200950058e58ca507be0a06c6870249fa045de4f3a491dcf6f1054a8b5e928281b1a1c3ed1e69e1de611ec914a8b1245928241cce51fc9243120d8d0e3cc4cd84877c4724529fad52a37512a004900241507003e9bf895f3148d24892401506c68700fa79e4b34b25ed3cf74fb4af8d958fe0b49200a9004a0906c047a24f9c533483506e9286c72c844d245adb638953134535480120e2a061c03e31e4de63bed9563c3f835f05be3cff66e5a4e17550e8f2255a79fb9b14619ddcbb3d93295c508017536a565b4a1245294a09024a9c78b34ceb749fc2c7e7f005f09594acb796b2d94cdd9b979594a56951550ed325a550fd95f851f006f049923caa3f49e7c65510a29cf3bd3c013aa1be952009d959ca7014f0a83634384aaa2dad2eecf5a5514e70fb735f3cf54d09d00241b1a1c5 (0xdd2a439b87350e78753f4aa29c92401520048363437f123e2a7c24f89df2ce95453971b9f99a9f9b0c253924802a401b0a22ca916248b7d0d32a89229caa40138241a093e257ccfa551245395480120d0d4f8cf2fa49154802ef3fc2fe0af0338cf93398efbacf87f0d786fc2a784ff1e195754ee2e5516d6952fde2909daa8b6b4baa5e234942a8a529cac09c250a8140d8d0e7d26def928491481604e128240a071694a491285b5a5dfa3250922902c09c120d8dfc54f849f12be247c71b11e5fe01706b8eb957947923be8cba50ac09c250481409194ac9265532de5c6dfa4c959696d481604e128241506c68485614d4915443eb6b4cb4a40b027094120d8a1c43cb9cb7c45ccf31c91d2d2b027094120a834465751130581384a090540a06843c7d2fddf6deca36a9b53bead80860d30418604395f92f8db92792b93b92393398e0 <<< 1504)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x501b26ad120f0aab0c0ba908aaa8070304a6a50ea7a4a34ba25b57a14ca04d519f9eac9d27561d9b9c9a5855291e98974f2b95231f539493969299911c4e8f248e5c2025282a218b8c8a8d899088525486225985845a835d87828117, 0x203010484858305068281, 0xb0c0a8b098a078988088706030086058502048483828101, 0x130e0d0c8d8c0b8b0a8a890908880787068685058404018303028281, 0x20103850484830582060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 50 (branch 25 (branch 12 (branch 6 (branch 3 (branch 1 0xd5feaf80d00750126d05d48317207858047da130a0565fb0b2f385c83082b7ce153854e1650dd3dff628a43a571d7bcebd569fb1406faca1c18d90d81fa74d348815f47046feebebf789699db2a02790777ca9dc22996228fd3a22be458b88bf83156c779a2874190f85646bccac758e48dd23689b48e60eb711d2db9148f14f69750caf91f66d40658418310aaf143f628f3b8b6f44d4e0445ef6caca379925ef9fdb2d5caeaedf43895b8f205b6a396f48d295f989ea8744563ed4934f63d12b1e47f55e893661f562d7a96c8da7b1944cc7ab963cbd91f6bc2810195ae55f44d6456be60ef2ea64cbb302b13acfc69950caa4d627d1e3f5cb4f1eae8655d9554aaa256ca878a8d6a5d2b71c2bf6e55053f8e55fa5519546856eabeb8d2d3adfd54a7b1e6856ea2d3ab4ab65519ef8a856ad933d41d68ee367b52cd5dae5bd5f302d3ee5105a5bebeff1532aefd2b093ea91a246f5e45ff8acd32f4b4c5f4d7dc783ec996f2205075a9ad7aef55cc8b77d5b62d31e615abeafbde89c90cb146607d5b15820d0dd3ffd6bef7436aedaab66ad7af8a8dd66b5c9546874b8a7ab6a975d6dd7c571a0d15142b4136c6d6b25417b235ab1728be87be85122deadaf1fc19be87556259a1588adcdf50d7df21d688a06ba6d2a77cbe8d9d110dd228836605aa1208b30edef9b16d212ccb57fd41528c7b20ef2ed20acd98d37d51a9d (branch 2 0x17e5e1b1af46ae985d995103e228fa056b59bb6de1998d6820cbb542edba7a4464dba8eb59a9608a236f2e0dfdc81c93ed2bd9a7ac3afc21b74636ede0dfc1f6f412c298db6f62daff50ab322236a23122043d0947b30fd7c2d83661d0236a84d92e2244460445e2742102cd1b05dba149b313262d32f4eb34fc76ad92a2366220c463440a8812fc183acd5b215be0e8b3126636dfd12235e237a223440888b37864467c468444388a445e22b1330509ca0d641e04521257d1c0aeebebe05e9faefedb4500cc15bbe54cb10d7d10ef21e5c443c11ab63bcd143a090442b227e6563ac720ee914a4572f6e22c5b7220bd818834d1da2556ac19abc46bd8a3cee2dbc6f41cef6cac8ef91e244df3fb65abceaf7f42b8f04db68f96f40d1050ff25faa039a53f6a42a7b1e8878f207aaf44908aa657a894f63288b38f57851196ad72afa23b06b5f72ea64c4b23d62422d56aa157e938f303d5729afbdcb6efb2db50705583eb12a8d815b283e3aff1c2bf6e562972abd574a630e94d374df5c6965d7a989b4bebff7ab5c799756556ca6301f141ad3b22fa82d8d9ed3f3376b96f50c8f69f72830cadf5f7f8a59577e95142f5489907faf221fc54a997a534cf4d0dc7822c8b6f212505999ad0aef4dcc1b77d544ca63c936afabef7a2721a2c475811568d604a6ee9ffeb5f7ba1a7769d5a556857c47aea55aacaa30ca5c37d5a 0x74bab352be2aa9ad11e0bb40c68ed6a45415f07dab1028b019be83506dead3f1fd424976f7d071a358b2d5df555f7c195a21ac999a6caa77cbe8d911031d21a15647b5416956f7cd1b6918635abfe8da7d82b797694063cc65bea1f4e8872f5635e1f5d361c408889efa0967d9ad6de2193ad07d896a901a94f488c2b750d99647a27ef2e57f7218257f4b16ccbd61d7e8a976616ede57f275bd0e24cc6a37a65aff560c469c46c444b7a3481661faf88a45987449daa891106225446244e8904d99d60fb74291a622cc47997abe197e3b4388d2881511851102204bf065eccdb05dbe101d310a6351fc362342235e227c44988bb7ad118111362064408888311589883227283d5e847427fec21f84fc2bf096f595e20444a7326af41fa11ff6bbf08f84fe10deb445e2560e89ca116767e3b213e3efe15f0bfc29bd74210988aee36408ca1367642aaf42fa19ff616fc33e1bf86378421285440b898e64e509b3efe15f0bfc29bc2109894eb902728577f0bf867e16de128544f744aaace0155ffef5a204ab6d709efe15f0bfc29bc26257640a5559c01abfdfc2fe19f85b7ad11542a27106d3983cbcbcba42cb3a71c2e5859ec17bd5ad0c81a43567d7be5fa6b218fa0d81d507fa10e8885d03b79740c0fafc490376f06dbd09df7faaca13d135a81febe28b503e885b5565062744036dd0e0b99ff6b214a04443881afc33)) (branch 4 0xe1dfac874442881ade1486440f88171300b44e6192f1cbd30b7d06c0ea83fd087447974120fafc4f6f06dbd0a5f7faa1bd140ff5f150fa21ed54289d100db74390667fd85a811112206bf0cf877e1d110e206b786440f881712b0c8136efc44f7f0df877e1ade1912642dc43026d0d4fbd028877bd0300fbc01808591b77ca30cdaa1a87bd11e897fd8621a87a82fc37e1df86b787a811032267813486a328755e887447fec310d501f86fc3bf0d6f0f88191290d81368726af443a23ff680fc47e25fa0b787c44089be89a3ee0860236474c2e27ad74fadba0574dbbe51e9fa12940def3dc032eb134e3f86d1dbbebde7b2357beffc72eaf7dffdca06a0ea16de80a0a84fc520aa16fc5ae2ffca06a36a028adf285a8954250e24e6272f2e8fd0a539615bee94089ec55386d1d7f8d3dcff7d797dffff7fdffca1ea26a1a88df289a88ef1509b69c72c2d4050db1858ee45630b0cbc772282d6f05b7e62f026c68080a1b7e39137e34485b7edc0ac61136d28da16a037a044cf226fdb813ee894050dc7646f4089b7026da4314066dd0269d031d024319cc365e5d3465d320b505447c88e9b224b44b451388b95785bf0b0a7d505e8cfc69236aa33d1be8e7fda0a93112df8d7c73f41522225b7a3295112622bbc6104b4fd0bc19a86bd0df4739741d4aafc7b6f245bd0fdf7faa73d1f4af5f404aa276d54d89d1b48b74653 (branch 5 0x267fda5c44f8890fc67e39fa4c44e8896de8d112a22444ac5d1368ca796addfc6be37fa4294de93126519ac5c271a348cdba055e5a7f11ab2386e0f86c8f690a4bf1af8dfe90a537a4c4cf02559d57a33d1affb497e35f1bfd29bd22224c4c46604e0349efe37f1cfd2dbd2a25ba04f7f1bf8e7e96de951378da271ddcec6ad8ec8cdfb7409c77739c29c68d34a60df11cb23ee9f74e1b236e81d1d4b60f7c7ee81f4194bd4fd4b539be53353626f1d09b1978528ca5bddc7b965b0353760f5b4a336ec8df9e04d9e1c96df5d13668cdfb7027dd136d28ca5b8ec8dfb47204e14a43338e8128ca6388fe9b5037ba37e819507c10bc7ee8ab9ec06543e2889f28a9577965b0f6ab0961ac47a8cc1a751d82ffda7ac1584b0d622c67e81f47fd82b19bd82b09622c5889f138a004f8214e7b019a1cba3b5165d1a244aac2588f517a8dff6c251ecc57e8df47fd82b19bd82b09624462c4f285327343968912af517a8dff6c251ecc57e31f43fd84dec4888f137d13e1cf2d1227748aa27c0638a1a43ad5584f43fa8bff68eb09623f43fa2fec46f4743a230a2601f027c462af50fa8bff6c47e8bf46fd8ade8eb0a2312271da89f1d5e8c750ffed84fd0fe8bfb11bd1e230a26f84fba3dca8fbf0c189e34d1dbb23e7707f7977e144df5a1e9e48a8b7939cd1a5b02cc4db283e3e545b81a51587127ca3c057794b3a70d5ba90c5 0x7b62ac0588b1dfa47d27f4e88c5588b21bd8ab0163c44ede28a13c91909ce6912d8bb6a34b537cd3e69aac57a92c7a75298effdb1d64bf4afa5fec758ab29bd8eb222326279b2539cd1a5d5ea47527fed8ab21fa4fd2bf64b7b1563c4644494e7346974efdebd5ea4449bfa9574ba1df4c5311dcb17595b7b1564bf4a896c5d65efd32e9bfcb33596df2c5d645595562ac788c989e6894e734697ca8ce9abd4862d3a92c57fed8ab21fa4fd2bf62ac96f62ac788c8898d1e73276ebfdfd1be91fb1dbd8b129d322377f48fa4fec86f63c49cf2fceec3e69d3f290129ce6932f4a527db4a5a5cc4c895594f473a3bff6c8592b294c7e3bf4bfd3a2329bd90b254b8899102f71841c4e731d97976765253bb0aaf529329d4b4c7fed31653f4bfa67e9d113165b7a62c85931195130a2539abd1dea4ffdb21fa4fd2bf64b7a644644494e711d44a239a4cbcbb3da952fb642c97e95f4bfc3a2329bd90b2626181288f7f49fa57ec96f6444e391288e797dfd27e95fb25bd911269c089288e6952f2fbfa5fd33f0e88cb6f64aca89bc3c279509cdb4d8c2cf722b1853129394e897e781367de5df85137cdfb7026da666795129ce79796c4dd3e520e7d87e94e584f8a5d1e14fa4c5a231a27e9f118f1196dec288ca585bc6129cf7f07fa3fe9f118cdeb44f344074e7bfa3fd33f4f88cb6f6344ae8f30c7037d13dd764dfe6129cb))) (branch 9 (branch 7 0x9c11e5b0abdb0a2319fa3fd33f4f88c788cb6f63440fda6894e584f7f47fa67e9f118f1196dec689be89ef3cc9beb84474e584f8a677f4dfa77e9f118f119adec288cb599137a404b09f1d8c2b185339e04b09c2960c4be70a7c77edc09602ca6dd025851253963bbd074aaa029cb090e7b4388c3897140db24da55ab0aa87bc438255539b72d4dec2e25f88a2255501f74dfb702b1a44aaa021712f43ddb813ee8955bd2776d1e618e07985781e732431f7485c4f7a6486217127cc255501613da44c46897a0446144b68ac3112aa80de811206aadfee8955406f0bdc612aa9cdf6d137e144a737ca7bb68ae12aa80a72c26f6144c2894e6f0ddf344aab090e6fdb44a13ee12aa80b090e7bbd02230a25b479a255439bc32db6890a5114c6642994471c090a51195540539612c07601a7502f00cd67ebe7b951876fa37d1643429f10eac3f411c6c827efb78a682bee505fd7dfe23255dfa46a91d2f281fc506997a4249dc7902de444a2224d77a460af58e0752f1e0af55f57c15ebde89c930b1b102ac0afc4595b215b5f7ba1955f7c15eb6f225b1927d60ae9f8a0d1fb4df5e1569d2ae9feacaa5d419b5f14e603450628b336b4d2a0a593ed5a01453676fa4ff50af0caf1fd4a8154f7d2ccac5567efafbe67568a7e9a453be5f46ce748ca35aa170aa7be665b4a6d7fd4f0aa236f2ed2a08933d53e9d15e5f74044ae9 (branch 8 0x85281119efa1143b346dbc534d42a15466d3d2875482a8c7b332889bcbb92414866b3eb1342b53f5a35f480cb98cd7b68d2ff50a59511a9113dea005519febe9615467d13f6a852d388ce88cc89d4c42b21dba26c398c79978678ec2960c44688d188ca8884fc343acd0b7c3d326335fc294988d28889113e2073786c460444888811197103226e0bd39436c8740fa444afa3827dd7d7c14d3f5dfdb68a02b90f77ca99622efa233e468b88ef88156c779a287441409d650bccac758e606e944a523075b8a596dc889961360d3476c7a86d62755e29fec51e7716dea1a28f7b65654bca9931f7cfed96af3abdfd2463c856daa85bd5745661c6687ea0a3a5a9b52bd3d8f458c793ff57a24a055a35eacd3d8ca2d4e3d5e145b0dad72afa2e35ab5f72ea64d9b332b1759550dab06bf5ec79abfab94d7dee5b77d96daad90ec9958bf46d5ad956f1d7f8e15fb72b1604aaf55d2c16c529a6ec2f5c692057ac16952faffdead7532055bf5b2c16abe2ad5b0f32bf44bc6cf6c4c42dae5bd8b99969f7289adfdf5f7f8b00abbf4b1983fa94224cfde477f8b1e997a64347f11771e40b32ade444a2590748b5dec2cd6b77d64b4698f33ad5f57def44e49e58a93102a46ac11696e9ffeb5f7ba091724548f522d7c54eec7ad952a8d1a9717f52452ecb24d7c594d268a9a25a0a91b6b639506664cb563a519a8dbe85d816f52478f 0xea41685bdf451235633895bea18fbe46ad1176f4cd36fd3be5f46dd888ce91743b332d50a33edef88d6d29adbb57fd506a590f79769556e4c203ea994e8ef2f0cc35e995d36c444088d47d08912c4bf5bc7734ed151b36a954934f4b2d7b75608366651a9bcb8323724d20c8d2dab1035b15fad342cd7ddbc1919a76f4a2ce98496f68daff56b44244426c4683d4f4fb36237d019b66c519db558f1181119f11b313a8285621d933d744d973195319932f0cf040f1db0e211e221c46bc44f8884fc343ac42b227af87a4cc60cc24bfa44422c426446a4467440e6f0d88d588d2888d1102230220644c434207601fb288d50e7a27d14ffb437e29f15fd11bc394050a221c4a43dd046af44fa29ff686fc53e2bfa237a144438986d979eac4c20a72c6ca2b6767e3b22fe3efe33f1afd25bd11465222066e3282b876517b3b23357a35d1dffb4c7e3bf40fd3dbd194852622644c6e9c3b28bd919efe35f1dfd31bd19498980bdb2a7bcc38ef1953d4e741aca3bdfd03e83fb01bd314f89ee1074314270408bfde85113d42dae51003142700d8bdfd07e85fb05bd0a2062c089037a8310be89748fe58fac36f9606b0627142d38226cfb2a451d7a0694bde9940dc9b6033d80a6bdc9d2f3cbdfb358e9b9eec3a6c759afa4f8a1528fa52ea9b4379745468d62ab4abe95afbfd58eb356abd5668fafabb468d5daac35a913aa4cfb7)) (branch 10 0x541a733fed8eb3569446b4467bf50fa9fec75a111ab11a4dec359ab3a2346233e2608889dc91f7274cd3f49f142a51f4a5d53e5d151a35faaede67dbd2b5f7fab55eab347d7d5da346aed566ad489d5267dbaa0d399ff6d288d688cf7ea1f53fda111ab11a4dec759ab3a2346233e250c09cfb7646756fa376dc29fb724586af79fb72748cd3d9cb3b1d0286e815a804e0a36465a1bd52eda0b45fa97d4ff682d26f68c48a557aa71502b19d55bab50efd4c4755e5abb7b51faa8333ead758fe5afad56f969d5adad288d48914f2eaf5522a85633aad757a1dfa988eac4b5b6f6abf560667d5eeb3fcb635acdf2d4ab5f5a711ab1315481382ad91eda8fd57eadfb55bda91271ddcfbffeab6356c7646f9c36474da8fb5509cfa9562cd5c3d2c34227ed55aeded6628e556eabc58facdd6bf96aeb675aab61be5adad78986257d8d52cfdae88ad9f66ae1dfd63eb3fb61bdacb5e26f5744d8d5abddcf1ddcf0d026fdba04ccb59cf3376c06756ec6deae139f65b3d6a3ddf630b0cbc77228b196d46fae89cb67b7eec09bf6e04fba272d9eb51c7646fdb812d3671d026777e5ccb3d6b3bb1a772a233857b80610a68e57e3a850cbce1843caae9cd5f056f1a372ccbcf2ecf1967bb0e2b45ba9ddb355e167bf935696b6fa5b6c3ead85b4f56feb8dadaad65b2f577abdff6d85b711bafd73ebdfb616d446eb7b596cadc88db88 (branch 11 0xc1de2ae116b72dfd3f4b9176a5ef4bfd6072e8c16f57ec2dbcdcb7a61df7fa909eb0dbdebec46f5085b55b49062757db96eae90267fdb7e210e2371faefd81fb76210a237dbdb4b6e237a2372250a273e69c469d9a7138ada2705cdb9765e7bce3b97a67ab71eaefd7eab6d6ebd607583ff6de88407ebff60fedc88406f6dadd5bf11bd130c066c4f7813b93bee5c91fdecd5b6d0c89cf42cf69376ea1bb61b3d0a8604e7dbb233aa77275869dcb92335d6614e14b5b6b5e09c17d38d1a58157969fc5836470d916f6f6df480fd7fec1fdbe901bdbd122fb06155eb023042b19d615d8743bf5311d62490b6f20bf610333ec3bb17f9226909be481521eb7e210626ec09c68b3abd607583ff6407ec1fb0bf20b7b7e210226381383013dfd83f617e416f2044dec144e3bb9d8d5b1d919bf6e8138eee738538d1a64067730519c3087161591f56ec4c3647dd38681ed869dcc48d9d5855d629058c6fb1eec8fb26483a47d20a466f920690f489a404869162460e0c44e34109ddb238d0dd482f73fdd85f61f2cb2469076f9ddf6585bb2f3de7196ea4267730e36756e62a3385757bdc02865e70c20d6da55f4ea31b0edcc7fb759f164362271594e1979efb75b9936d6b91236a915232d87ac9eb2bfedb0925fb2becbfc8a91d25379196c248884988d4df308b3b98df0ef5eb1fec8aa457ac9eb2bfec8f1092fd91f657e4688 0x496f22a48884789ee892244fef225a859244b112c44b49122112c4489ee13a9dcc64610fef22b18dd63c647d937657f249d2437c91b48f137604f7f63fd91f91dbc8d128513bb1b76c06799bb1b3ab0aa753874eec6dbb23ba8c18e1c71b38670dfa04f9a7de815b234ea3270ee4ca2cbd4f9d032e86175976599a9f2cd4b07696725a9bca586adca44cdec9492d2624d7ecbfb3bf2424949693126b792d2544e2c909d4656965e96655eb3bacfffb2524e7ecffb43f24a4a49693dbc9b109d1232aaf597198158ce85dd9d43bf5311d67c9376f0a7e160ccfb3aed0fe49fa4d6f925d49da4a8815131a3ce64e9f7f0bfb2ff25378544a76b27bf85fd97f929bc2a24f9a74fc8584ea32f9330b1cb2457733a5e797a59e4398438957ad026d3ad126bff64b49a939283f667d9ff92926a4e6f26a4f884b894b2e64eecb21c4efec4fb33f25b790e262c444e5666d674bec96935fb3becffc96939bc9b130c09e38134599d92dfb33ecefc9ade4b89e76a268fbfb33ecefc9ade4b893248aefa6c61773f6658c29cbbe7538765c92374f94896fb64e9d4ee667c388ef8b39a7b46dbddd91853e95197109913f0a884d5a6de4b49a91f78a604ea7354d9ae077f667d9bf931bda6b6d25c48a9b973cd74f59919bf675d9ffc93b49adf24bd2644f344e6ccc4bb77f66fd9df935bc96e751322466759b19df67dda1fc93f49cdf24)))) (branch 18 (branch 15 (branch 13 0xcd26c4ae8f30c703769b3e613a923b83365d34f647884c7ecdfb3bf0a884d6f264467ed36491defea1f66fe151098decf892477aa119bf675d9ffc85549da15109adf2cfd2644a685bd5746fa2753dd20e13a923b828242ade99bd91e2131fb37ecefc2a233d26b793226744e0a17d21ed9efd43ecdfc98decf88dddae1143733791d9c19d03c7dfd9ff687e15109ede4c49a93a26744f7f66fd9df935bc99103b7887a27bfb37ecefc9ade4c884bb50b273dfe6af3dfd88c1bb7e58376e9f9eff357199e3db25aab6f7fdff07af6478ee0f8ec8e1b8392a25f3a9a1491d9599dd8d855ba8ce18e5f1c6c218e81b68a74dde0fa582b516b247490f6ca897b7ed625386ad4e17bc2960ad45acf7bb4dcf4dbdad13ca584b056a2477dd39e5b7625ed4895b0112c15a8b59bda91232dacdfee8960ad46f6fec601056ec4ae12c15a891dbe2f305bf8d12476f656edcc90a76d13ee12c15a8b5923a487bbda912586b6921bdcceef9816c15a8b5923ab3ba896755b95c21e767b7d33b81fd3ac79d0088e3ba46dd3796da919c52d38767db53e9b429deab1ac7856d00b4e7d874d95b9d45db58540d7452c4c41da585bdd1af64ec518eadad8bf2f2b1e8e9edb8161910b1d5ad64fa7b76e14447de150cedf85aefa7a86153d4f11374db8911243e99a48a46754cff4d0eb44914276f2e8d227d7ed3286ede26dbd35090df7fa911 (branch 14 0x242537ad46e5089427fafb55b9422509f429ed56e2444a513ad026dbace28ccffb6e24449094221522135fb3bed1fdb8911274429c42837921264427c426c4ddd347a576a64fbed2cdaffacee5da59febd6872fbc9f5d3273e99f1a15347d34bad32650a1bcba334a35fb50a5bb789f6f4d5beff52a3d6a947d7dac51a1536a936214e2759c4fb75a04c99ff64888528855884f7ec9fb37f28442a442637b72213a2136212226bec218d14e8d5d18dd8410adaee9d3f427176a64fa66f59dcba33c995fb436f372de9a37dfea507ad1267afb48994286d527c4eb35b96eae93a67fd93621462371faefd9df92221422135bd0a213223722578d3dfc4febbfb71bd0a263b6d3dfc4febbfb71bd0a24fb13b9bdbbf9a3dafebdf277bffffe50b509be50b509f62613e977f6e37a55b7ae94d8d2abddb6c695337edce996e3bd7426c5084d8c2c7716b18538ee2d284dfee534f2138ec5df3dccb71d627a72aed3dbf23364a72f2e8f4b36a677bed2cfaffad0e5da5a3ebd6972fbca35d36e2484a0fa68c6954d3f4d4eb549d4296f2e8cf29d7ed62a6ede28dbd35efbfd4acf5aedca14fd7db0dca14e856daadc49093e2156275a051b75a44e99ff6dc4909362152215e2145fb3becffdb894a215a2139bc9910a1109f109b13dae84dacdb174b3a2fe4c49ade45b5b855f610c363b7ca7bb73a6fdf09b17b71efdca6dd8b6e37 0xe7760ba13ad8dd996c69b536819c34c8afa66c6754cff4d0eb479746913ebf69ede26dbd352fbfd48a94deb509febed527d0a7b559894a275a04db759c5199ff6454a110a9109afd8df677e4e8853884d6f6624c884f8845898a6a275b1bebd82b59a9aa4c7aceeb3ffec8a939fb3fed0fc9ede4d884e896ece4ee6706eda6aa4d7aceeb3ffec9cfd9ff687e4f6f26c42744d6ceba258d7eb67a26dde83efed0fb47f283793e233371b35e64d5eb43ad1ffb283f68fda5f945bc9f10a1109b12685135e818f3312739d93af60998ebdd13db3e64ebd82d7ba272cc9d7b05af744276dba26f85764eea998d7b3def726d6cfb05ef58b7f7595e80b5b36816eb2dfb7f1a3168e9f6d24d2d3d42f296dad3fee8b69cfa8b53dd186c060d5976eec252daa534a8f5add6bffd945292534a8959fb4fed4fca294dbca8956214a26b6904d2d3dba195a9baaabd6af5adff6524a6955fb4fed4fca6de54885289ee89fefa5a689b5a9eda6af5abd6b7fd955fb5bed7fcacde548855896b56d0726b5037c269edd0a3ef53ae89a3cf646fb5af40f746bd8028ed6d8d3386c07db3836a5eed36d6da394b94b0a7adcecb296dfb73eddfcb09652e3796e26b6c84e5d5eb73addffb2e3f6efdbdf975bcb710b911bd6dd993dfd7fedcfcb6dede8850dc6117eaf5b9d6effd971fb77edefcbade5b885c89adb889cbabd6ef5bdff65d7edefb)) (branch 16 0x7ff2f37972217625add44ebdf6f8ad12af5bdd6fffd979fb7fee0fcbede5d885e885bd2b44c5b889c1bd2fb2ebf6f7dbff979bcbb135b7a04f7f6ffdc1f97dbcbd12d6fc09cf7f5f8eefee0fb87f303797e217769c02a449a5bdb53af2f1d91effa7647bfb82c6167b916397a9a617cea69ec32f4cbefb7069a7b6ca3872b8b738c3d392da0b313f30a636f313ba134b6b5ae2a077f71fdc9f98dbcb298531444ab6164f7f6d7dc5f985bcb312bdf2527bfb6bee2fcc2de5989be89ce14eec35d93795f6b846d66e2ddfdc7f727e636f30a62896d139f6eabbfb8bee3fcc4de6189bdc413a9b1855ec8e3b2337cdf3dcea69ecba7a4c2dbb3d3baab740d7b014f5ba06da35e5dba06f7169d6e3f9797628d7bc20504ae97db12eec4b0a677390272f6e053c4fd282576f64da2515dbfdd13977b2775c264ae97dbc976ae892bb7c4abcc7b8c275f941be330bedfb682fb5b40272b935c2c50504aede5789ae89bf6d1bb03dc27dc272cae97deef2bc4ce89d7a6df4e64df31cb4f13b4bc9492dbdcce569c9452c35687c959282574c2dad2a04956b38516b593ba187ebc6d7a0e1f9fd7a86bd073e5a16bc6a7b0fdf2a14e1faf1ac7e7d429a10cfb7429eb1f87d8f9cdaff5e83b703c5b13a8d9c7b5ec9d8a396816b73912236bd6da4bbeac6172cec5bdb5e75b855cb5ee1537d86fa2dcaf52c25b4bcf5bff7317b6a975eb9 (branch 17 0xfae8ffb2c25b4cb10cefdcdf747e584b697a219dbcba99a219626e6ce9e2def853af1adbf4fd37e39aa73fa7475d3cba3a8cf5fbaf6f196de9d97dfea6b7aec33fafbb4cf435ed52ea6a89d74196dd731a667fd9a221b22195fb9bee9fccd10d710d0de5d4bd10cf10cb135c1b3ebdca705a4ff7b65d7dc618515d18e8dee8aeeb60a7ae30deb4138f5b7d86f42e58a5dde329bebba6f9e3fdccb65d6b5a6cb7b1ec7b0d42d6ffce9d32ea5e7d39a39ea747a74f5d45ea72e8eb3457eecdbc66b7a76df7fa975363d769a3d7ddc68a1b36a9ae275d266b75ce6a99ff65d4bc9a621b62199fb9feeafcba97933c4364434b799621a2219a25b041f5ee504bfbf8ee395b78274b7eddc07b2f3f6ffdcdf995bcbd1093e9a36dea4538b2aedbcb62c93b37edce9c776d968bbd48271e2eb61950b962927632af9beb94dbb165d6f9ee671e9c7a8525d5a2f1e9d3f4a51bd537fd39bae7e5d1d065afdd3b78bb6f4eabeff534bd75197f7dd665a1a76a9a2275cc5db75bc6799ff666886a885d7edefb9ff2f4434c43337b4621962176262a4136f95626b6f46aa5d7adfeb9bfeccafdcdf73fe666f2ea5e8865896ec7495626e6f8157d552f3d6ff5cdff6657ee6fb9ff333797a21962156d5b7c26d737dd0b779675efed9f1efee7fba3f32a676f3344d7296d60aaf5cdd73ffd999fb9fee8fccede65886689bb569efee6fb9ff3 0x337996234771934624cc7315623452f255b1562717384dae8fbb617374861a07bd03d4cef5d1f7555343d75f5d9ff669886b7eeafbb3f33c435b79a1354434c4c289d6e88def4033dbd7ae9fbaaa99dceaebafaecffb34c435bf757dd9f9a221adbccee751aa21a626b745d523a49d1373a99b9d604ef554d29a9ebabaebffb353f75fdd9f9adbcd310d5109d12b752263aec7f7f767ddbf9b1bcd7135d924df557aceebb3fecd6fdd9f76fe6c6f26c435c4c367275e377f677dd9f9adbc9b12ddc7233bbfbb3eedfcd8de6b893ee89daecb216ec87f79ad34ed765b993bacefeecfbb7f36379ae26bd327bfbb3eedfcd8de6b89336bb2f991b779fb6ee0126b6dddbb7ef504ce1a07bd00d2dbbb7578dbb42d7ba261466ec2d7b056d2b5add90dd66fd82b760b0fdd66eb30ff7a072d82b7643759af60ada6dd90c3f5ec172d635ec161faf60add90a164ebd82b7642b76e9c5ddb94b8bbec06a79516e81a5e16756fe52c356e34eed07af1ecde9c1fbc7ef2fcda9bd38b79c226b7704b6a155ebc3af1ffb383f78fde5f9c5bcdf10e111a569b54c271e9abd7875e3ff6707ef1fbcbf38b79be21c226ba26af5e1d78ffd9c1fbc7ef2fce2de6f887089aec930feabd7875e3ff6707ef1fbcbf38b79be21c226edcb23c3bfbc7ef2fce2de70886ddc5dc89daf191dfde5f79fe726f38c4b7024a96efed5fbcbf38b795224e2d))) (branch 21 (branch 19 0x5da9d7978bcac8f7ffde7254d38edf343a74ce4c6aed792678ec06bbf0d859bbcf6bd207b7af938efa9b363cb6d1baadfa0670bbd885e7af73a31f1f7cddf5fc9d34f3a744f0df273d21793b69c93aa7789bd87a6d79fb3c3ce5a6c4e8f77d895bab4cee7984d99b1b72ef47b418be3d35d38f599cb7179ed749b13a37daf609c78e8de73dae13666c6f24fadb44fb84d8a4d89d1eefdd449b1be71656db236bdccc7759986263cd264d89098a76eb1c68f7b3dc68c5e9a7dea16e667e714e2b49cfb742ba35e35ba0156158fdd033608cdb5d19f71f2c6f2d03742dbf3ed78d6dfba16e372d036e356a68cfadc62c6b53d7bd037d1ba145e531eba8f8dcf9fe1f0e5e0fae5b89bb72ef78457f5630b8befe14eedcbb0c2b738bb69af8f3b54f09e53d3d6f1e29d7e1e1fcf14ecf09e93dbf7e1e29f7e9e1fcee9e13ca7c6f3c27a4bb10f7135b7b4f8be38ea1c750c37e50337de5a115705ea777afcfbf6a9e9ebfbaffffb3e443f3f7efdfff9dd3dc43f379e93ec43e44b60d8f5ed6427c1f1975f7a7dfe7a6f3bad3f5e653dfd53ef8fceeded388d0b6f5129b1a557bb6db74dfb73a665a0e7b3d39e81e1c39b76dea2135f67cd87bbaa72c56c6b4f497ebcca6ff729b762db0dbbe33dfb6e9cfa666dd8bafa5a0ce7a05706a5bca8e9dca9fc3ebd5969d3eb8d3a5569bd6634e9d7c34dfda74eda6b6e21ddfae34e9f7c3 (branch 20 0x4dfda6b6221ddbda692e236e256a81387f2d03bfacfd73f6db7b622172d86c74e7ddfd67eb9fb6dbdb112ddd389bead94ff7cc5939c439dbdae26dc5effff5ec59da5578ac0b7f2dbd6db7c9cf00cdf2dbd39d8e766db27388d34e7639c4f282138277265b76f32fbeaacd7a9dd5cffb6dbf5cfb33f25b7b36236e2714e44fb5c436ed57ab9d667fd92dfb33ecdfc98dedb884b896ae5d52333759ba157acdeb3bfec9afd9df6efe5c6f264426c4d7bda9357acdeb3bfec9afd9df6efe5c6f264426c435c4f744f166fdd67f7931b6c9dd66ed0bbfb37ecefc9ade4c89af32337bfb3beddfcb8de4d89336b3afc186dde18daddb3d24d6dde66dfb934f1f993296b3adc6eb33961b219cb0d90e5a061b2186c86bd82e3f853ee82e3bacd7b05af60b0d9066ee1b21c7fdf4d7dae8f04ecbddfe5bbf0bf7433edb4fecd6f66a5c6d4e09e397dfdbbf737e656f2e44d74153d6109cfb5ec077f6efdcdf995bcb912da27bfb77ee6fccade5c896d939f6bd80efeddfb9bf32b797226bcc267a66ecd69db6d3b68966eedc68cd66eed4e44e7226319b9c30d637e819cb7426376be8e6928961a5f37bedd0af981b6e3617e17d7cc0de34cb35dd0d78dae85bd157d5bae798617f9fe30e29c99f7472d00cbbedcc8a146fd033ea0f8472d033ec1f6ff742de898dba471a6becfbcfdb7f1a73e66ee94e938bb99bf7ec16b7e7dd491e 0xcdaf44cde2c8fae9df9c7989cb0bcbebf1a79676dcedf8447daa5d887b48e9e5ebf49943dd3afe2627b7f2650f74ec989ed23a794fafdfc4ca1ee9f7f9313dbf9313da7e6f2627b4f29f221f626ee9f07d7becafdd6fee7cd6144d78d6e8357afdebfffecfab12c7e7efff901f9f53fb79e53e443f44c212716a976275f5d7effd9f1fbf7efefcfade79887c89be53debba72beaab0a261b5f57afdebfbfecf2b12c7d7e8bf7d7e796f3e446244e38d357a8bd7d7fd9e5fbebefdfcf8dec4887989bd14275fb0a26bc6b185630b5e2cebfbf8ca6fdb74ccebff7cc288c478a2e938bb9f5d85eb5a1fa33cedafd4d1992630b4c312a97623093e3d6f75cb7f6c249f6323f729e69f7e9e5fcf29f1bcf2b092ec43244f2de29dce5fadfbcc9a618957afeebfefec9f63f3f7f9929f200c8fe644fede644f89f621fa252e5b2d3afeaf5fbd7f7fd9f5fbfbefffcfcde7c887d886189e5fae9d6fee5ab55ebffa407fd9f527d8fefc80f903f8806f3f443fc4a7569d7f57affe901ff67f7e407c81fc40379fa21fe218626b7fdcbada7dc24e898627f7e72930c4ec9f6fb43ef5fce8de4f89bee9d7bfacd59f369813b09be53def849c5f7dafcc313bcda05261897db76e94de4fdf72cee9be9e9dcd0fcb089feaaf5ea4fa61dd2009ee5fe4fa61fd93d27fa3fbf2009f4c3be4093dcbfc9e93fd0806f27a4ff474887f8983d4277)) (branch 23 (branch 22 0x101eaf481e9057f6205f9047fa7c833fbf9fd104de7f44044103138dd3b880f57a40f482bfb102fc823fd3e419fdfcfe8826f3fa202208189c480b5d3bbf75957a40f482ffb102fc82f907f8826f1011040c498409462196dd20a107f212e42ff2213441b7c9eb00c7f22074f563bd84144928c43d58a31294809dcf8fe1e44127a41d5102f4823bd3a421ddfcef4ecee882441bf20cef4f908777f3ba20dbcee8818820a260f844ee20be74d5e907d213fec41bf213e42fe211bc40a20a208389c71277105eaf483e909ff620df909f217f108de2051051041c4e3aa4eefabd20ba41ffd8827e41fc84fc41b78818820a279dd52777d5e905d20ffec413f20fe427e20dbc40c410513cd13b882f57a41881a7484102fe2069d881441bf21040d3e428817f1028846f1028828820e25b6420aaf483e909ff620df909f217f108de20a20838986a9083abd213a42ffd8847e42fc86fc42b788388212260425d5210a4d884df5dfc86f90ff8866f10b12dded49efe437c87fc4337885896e249362136dfde4d89c8864672e3b21b740d7b056edc6f21f4eeff7d629a3b12ef74278ff77a6dad84df37d81efefb7e5ebc6dba05ba47bedd0cfbdf6dd03d11125759aeb227eea499108d66d7a66d6cb1c8313c78e81cbbbb61e585f5d36d36d24788cdf5222348da41deb35b330443db66208848c90526319a22348dbf228e930442 0x467f66c411091920a225bd9b104424649913774b3520d93a255eb37a44ffd8887e44fc8afe444b7b362132208889ae0def5e6517eaf59bd227fec443f227e457e225bc991044449c19a125775fd5e913d22bfedb31044bf22be45fe229bc4444113137ca6ddf805c6a9bf8c24aea744abd227a457fdb6620897e457c8bfc453788888226213370907fac2a9abd10eb37fec98fd9bf227f110de1f1099126a10eb35599d226e4550efd4c4748b9113b78887e448333e455c8cfe445e8896f90fd115a4c8822226f10294e89619b4ae5ac93366fc6a9bf6e54e1bf29321ee2201851afa75f71a35dd3b59b153a277f227e457e225bc4444b71a113dfc8af917f88a6f11313ce34a744efe457c8bfc453788989c75662fa99d7f4294e89afa4aee63e90fd2626eb662092ac42bd7ca37ce9aa5788c57acdebbffedb3113962a6e7eeff915f87ac5444b7a724c886e89c44024aeda3e9aa57889cf51bacdffb6cc4263f66fddffa726e6f62c42644c32a6af47fa8dff6c57e8df66fe4c6f4e88c589be5386fc02f98495dabd1fea37fdb662315fa37d9bf931bd3a2316207ef1d2a7bf887c7ff4e6f0f89043a3f11becdbbbff9376931be53b58b137ca7bb6a9be8424aeb35ce9f3292bacd59b137f4b3566c4675b88fe92bacd75a37dda0f9a74d9b5b53d3e7d8513cfb176ab39ea1b169d66b15ffb6cc462a4c7ecdfbbff62ace4) (branch 24 0xdcdecd88c5585109913ca194b35d68dd9b5abd4feb37fed8a931fb37eeffcdcdecd88c559d1099129b97f52cd7584766d6a46ea7ab33acdbbbe877ea623a454afa6edbd7498fd9a0ccfbbee45ff222b4dcdf2cdaafac5d113acd88bace884c894845969d7fdfd1be9ffb39bd8b131ef304bf50719ae946d7ecdaf2ea93facd56675df722a877ea623a0b22276f373f778333e455c8bfe44568896f966d58baced5359b118a93221ba2620b6aa236b4ff9d9dfd9bf77fe6e6f2644c59a1e6e9b69efeeff915f8896f3744a718447addab477f7f227e457e225bc44443f44a7569efe44fc8afc44b7888898f4b35d7fe762eda7cff9227495d66b948a3cc4266d0a35c3760699cb09a59ac4b72ea647599a5e65cb126610a2552bc4393d651329d6e931bfb6cc41129313925c7eb45df5f6e9d267ecd884c4b8decd882252624988d9894ad14b35e4cadaff753b68e4dddb682144abd79f5ed7f6757ef62ec2fbe8e933f66c43cb7b3621252e2728875898b2acb4dbfdfdbbf79fe726f2e44a5bae9b5e7c8513bfbdbefafcf2de7589bb1a7bfbdbefafcf2de75881fb38ead36ff7f10fbdbf3ab787c4c7a59aeb10fba9cbb327c466d59b0aaf5a01f4ebd83dbbe83fc761e9d58f60fd3cefdf474981ed9fecd881eb3704796f66c40f59b8227c43ac4c040259aa6c4abd6875edff6757ef6fbebf3cb7b36213e21d62719227a61 0x5a59ad9e7bf6b1af582b5b88a84b35f286557ad0ebdafeceafdec5d85f7d1d267ecd88796f66c46124f887589e6e966bada1f752cdad5ebdbafabfb3cbf7d177bfbede3a4cfd9b10badecd884f4eb10f3112ede76ba76ea7dfc73ed0fc9ede971376e5d3dfc73ed0fc9ede971259aa6c4c470258ee56859ebff34ed6f273df52fb27a5d63789fbf7b1d2613dfcef109e9d5bd8f109e97626144b1defed0fb7bf2eb7b1e213e2716844963bdfdbdf7b7e756f63c42ec4f3aa047a111bc6c647a6ced364f1a258ed109616f610fd0fe93fb21bd8f10216144f3892c77584fdd4f7f43fa4fec86f63c40858510f96f3aa4ebfefe13f43fd84de11129dd5275ff7f09fa1fec26f08894d12c77584fcbee21fd24e93021fcef10216437b1e2042c289684b2442c4efe87f49fd90dec28986224fa27db3df0eb76e1580d3258ef7f43fa4fec86f63c46144e3aa4b1defe87f49fd90dec788c2889da21626f43d2cd75fd8a59b5b14dbf625b92616bc2646d896ec2cf2f0d5b1a79538683b924276d3d9fe633625f85139eec37a3d916dac58271cec72f2eff344b35cbbd936205991acd673df5435ebf7cdfb68966bafd9b5b3967575e04d9a9119ace7bfc9c6edf00659ace5886889dbcb99b545674dad1184ea8165b49c566a21df11621c43c44a2318e808fb87eea7d0c05c4224420c4fd0a23122088888aa3b79c623362087888a))))) (branch 37 (branch 31 (branch 28 (branch 26 0xee0cd27159a963d77f18f8ffe9cde7189b608f135c0a9ea84a70d2388c04b35efe3ff43fd84de9d1309257ade3653634ac37e016baa6fdb953294c963d7706fe3f743fe585a9cdfe6947de38b5d09512b180c28d7de607178dcc385c68d7d4c35f79bb1a1b9eb5f4b6966a21df436488998fe47d5a176da8821e2253f18fa1fe8511296137b3622728f12d8167d532830cd7bf8dfc7ff4e6f4a8906fa3f10fe89749fe591ac36f94ed6144a12966b9f3362335e3096d221df43fdb6a27d0fe89fa1444e586dec2895d1be53dd754df07db4fa43b69c29ea236a2309887f49ba57f285564ea1446437cb0f58512984b6938b5a1fefe89f49fd0a2321bd84b0e2276f99357d255b7c259ae7ddcb35beb94b35bdbf6655b8f4b6938acd6b1ffe6fefe87f44fd0a2312230dbce311396144f3067fad7283fdfd0fe89fb0dbd8512219c566bd44893f4aba5ff2cad64b7c9c6ac3d38c46444ae1e7b1a37c25b4db4f75ca6fddb2f6d39ee3faefb69f3d2da4e2b3510ee0889a7c991043d7b6d4410f1186fd13e93fa14462441111190de7188cd88c3896c25b48877bfa27d27f4288c86f61c4c2e9efe89f49fd90dec3895ca4e2f7f44fa4fec86f38c461c4c2e888717a9312be9774ffe59daca6f938d591a7188c9892da69492938acd443bdfd2be97f88888ca6f38c466c464c4d774f7f4afa5feca6f64c4c6e09f527159a8877a (branch 27 0x1512be9774ffe444559da2222329be4e3566d4274e3119b1193129831bd40a38acd443bd47895f4bba7ff2ced6537c9c6acdab1b4e3119b119312b86f84b69edbbeb5ca70d8bbe6947d2da4e2b3510eedec3f04a0b703d2598a276da8821e2329fa5fd3ff4288222232567379c62336208788ca896c25b4ee4a7f7f4bfa7fe851192b39bd95130ba7bf89fd2bf64b7a14461fadf2938bd92bd632938acd443bb7bbf89fd13f61b79c623362087888512b13d27159a8874e30bb889f4a624c11133f62441111192de7188cd8821e21c704c389c51024e2b35efe95f4bfd94de7188cd88c989ae52cd734ab17dfd2fe9ffb39bd92b2a25b9d3e3efe95f4bfd94dec98942e938b6de7188717cc93fd322cc2b50949c5b6f9b758f1db7f8e8f5ec2f8fca0049c566a21defe87f49fd90de7188cd8821e230a26b94b35efe87f49fd90dec2896e74f7f43fa4fec86f61449a6e938acd443bdfd0fe93fb21bce3119b1043c4614409b49c566bbc2b49c566a21ddbcc6af621e25e7db1cad5e5d894e1a6f1d378e9b8e5e1a6eb8488776f767c987c897f1a24e288770cbbdaf638b6c24e2edee3978e9a5c897b359c3fc77eda24f09ed2328acdb81221e249c566a21d966d425c740f3bcb1baae3571df1e0e76b7589c37963cef2c53ac6d867028d90b6bfdd0c69cf96858d39f67c51f5af1b0a78df9f2d133edd0df405ee2149dbd9f 0x67c17bf0c9556d2574e2b3510ea8f644885b88478971329d8e16e5f63a6da70a71be5b5542da69d77db7b6aa85b2aacd443aa37b36208789afa555b4887546c7674de21e2711309556d2a39d37db0db45777984aaf77a16fb94aadfc742ae1304d5443aa37fb84aaa8de85be652ab9d37d75532955ce9bf889e9556d2cd6da7b6d54a112f66c4c4582555b495db1d7f986da375d2ab63afad0c2555b495d2844bf5ca555b4df12556f45ddb46ebbcc27dc2555b49c5bce31185b05954e2f77ed863479ee59de7aba0a184f374949b69284438c4f6871a4a494224f2c696827188c2d3f44930a5088717cf4aab692ba21df687cd912f2bc410f12d84aa95d38acd443bddf5a504aab692ba716f2bc4dd296d37c4b55be555b4dfee12aada4aedec9da6e93126d4d9119b13963498d9212cd71e9556d27159ade7188cd896c2554e2a8df5ca556fc212aa7159aa8dfba537f18572d7852c478c25559a887546f45b488876c37512a35f4aab692bacd443b7b362087898425559adfba537b2adee5af0b8c10b6554aeb3510edfe612aada443aa37eb94aab69bd9169633b61ba8f7d25f7df4aab692ba71443aa3d98225e578821e25b095538aa38d37f994aaa8df2aa21dbe555b4a8dfb612dc4ccb0163a96c916a6aacb71332cc89c6896e269895d92dc7cea92dc584cb019602c752dc6896e2c76660982b692ba7159a88742d8)) (branch 29 0x2dc778031de53c072e29e77cb0f7b0a9626fa2754d7526d442d691cbced5ee3e76b5b76346fa70d4b8ecb63a9159f3bc5db32afaf7af9cedb345f49b08d76c352c69dddbe99f683f668bfa87855b143779a35d15eea96dd5eea814d7baa7bd4b675ec2302c65b6cefd743516959976f3bb363bced6ddcb53af71f3d5b7d35d385e9aedbf1d1f7726b862eba117d6eeb6eb42dd5e8ec2efedddae8dddae845fc15bae8af4739b8eeffb345b04d8e762ad96b26d935da14fb6ed746cf0d4b1bebd4f0d4b8ecb6cd836d74637e1b0986c271dbad9f9d1f968f8de9b6af522b5b67ae8b6e5ad8fd78bb345f413fb77578bbe9af14261145d00e0b4413533b215b217e02de1aa12853d0ae85ffd853f0bf8f7e9ade13302a667f3402bd5097a15d0bffb0a7e17f1efd35bc266054ccf2e7c3e01557a17d1effb4d7e3df41fd80de12854c4d99e74c9ee7fbfe1563b385f33b309730a95e39a017fd7a3df41aa14f42fa85ff6c098c17e83f42fd366305bc2a6302659ce01765bd7a3df41abd42ea1ffdb0308c27e83f43fd3708c26f60e118184ac7bcf7f41fa17ec16f604c883dc42fa1dd17f9626b09bc0f2c199efe7fbd376b9ea7cca738d5e8f750bfed82fd0be87fb09bd366306667ac7bba7fbf3ff329e3add5e8f750bfed82fd0be87fb09bd36630667bba7fbe753efa7679f7f7f9d90f583ddc42fa1dd17f9626b09bc0f2c (branch 30 0x19984a7bfa17d0ff6137b066671cffdf4e177f7f9d90f5c253dfd0be87fb09bd83330d578eb613b9e5fbe9f042b7bfbd82e129efe85f43fd84dec19986e43c75bf7d3e7efcfb8d9e7f0d96d4e1779fd285a99d9eca1f87c117da3ee5d9a45658db5584f51fa937f6c2590fd0d8f4fa4b1dfd8eb21bd8eb1a630a667f34d9950eceaf51fa917f6c77e90c2a7d2584fec2590dec258d318f333cb9f0f2eca876757a8fd48ffb63bf48fa4fec86f612c698c799c74b9f0f86af50fa8fff6c67e8ff48fd8edec298c699bf6ae7c36efe28d8fceed9bf6afe8739db63ac76709bfcfcdf3dccd366cd8483b4f1d2da887ee53fdfc771c9efe8ff48fd8edec6999ffb94ff7f1dc727bfa3fd23f63b7b1a66754f711fe91749fe591ac76f03cb1a6532d4cd5ea3f523fed8efd23e93fb21bd8d318f333f9abd47ea47fdb1dfa47d27f6437b1a631e66729f047efe91f49fd90dec658f3273d6353a9f37081b61bd4d3dfd1fe91fb1dbd8d333ff37082f586f534f7f47fa47ec76f634ccfa78e2e1a4fa47d4cf8246cd832b349acf18e5d94af1f6c7625fd3192fec7592b2dbd90b25654ccd23ce549b3b3f1d94af1f712fe98c97f64acb6f642c959532ce6d49fdfd2be97fb29bd90b2666139efe93f4afd92dec8993bd27ce69572fe56b27719edbe73dd96590e7973b7ad49fdfd2be97fb216537b26671d2e7c3e526f16f7f4afa5fec 0xa6f64ccf3b566fb4da95ecf3db0efffa5d8ece17b259d9cdbec7d652c1dcf2b4a44b05ca9557a97d4cffb65bf4cfa6fecc6f60cc64aca98cb998255e8ff0f1dfbb4c7912d9cb196a67315b17dfd2fe99fb2dbd11654ccfe728ad9f7f4bfa67ecb6f4459532ce7bf8afd2ff6537a24cc273dfc57e97fb29bd126672960b9456cffbd119ceed4db8d3dfc57e97fb29bd12653724db542ba99d9832982b19c06be7678e8ff496f60cc634c4973f9c20c158ce035ff496f60cc634c4960d305633fcde079634cf1cecd8ce297bfbd94a4ef1f41b4ef12f3b3cf72f9941756cecd8ccccd7631b731295e86a7c20ac158cf7f4bfa67ecb6f60cc654cd39b7bbfa5fd33f65b7b2b09673dfd2fe99fb2dbd9584f3f2c67bfa5fd33f65b7b2a663ec5f5e91b8eb53e160bdfd2fe99fb2dbd95337ecd4f9dfc51607870de8f62ed3da9960ac67046fdfd2fe99fb1565b7b06631a632a667f2c158ce08dfbfa5fd33f62acb6f60cc634c654c41dc6ad4cb0563387f7f12fa37ec56f60cc634c41999fcb0563387f7f12fa37ec56f60cc634c41995f27da9867a36a70dc1b536e8d9cb53e652c158cf7f12fa07e9edec198c69883329ca824c158cf7f40fa37ec56f60cc634c4f999ff9920da9ca960ac67bf897d03f4f6f60cc634c41999edd537cf7f12fa07e9ede8333312db7adea7170405edc5f0f9d93a6ce364ecf67beca759e5aca26))) (branch 34 (branch 32 0xecf8e87becd9f1d0f7d9b3f0f9d87e3a1d0fa77d53d4f87cea5a11957612ece765332f51372f4d96b31f49f142a51f4a7d55686add81159a55fabb5376f33ede962fbfd5aef561994697afad3328d2a35f6ab316b4cea9b3edd506ae116f7d56662d498d998cf56f3f50fd98b42635e633dbd96b3a634a6355c5334d14df75d5663d4fea82defaa2cc59eade7e9bfb31bd9d31a0e1b2147ab69ba6af537a9eb7bea83395bcfd3ff6737b32633ddf29a3eeb4dd3a53faa0ce56f3f51fd9cb41bd9eb2f71937ad8dd3d4f5bcfd43f67b7b39a73a7bdf65fed3f4ee500d4d2a2cfda0decf599b5c91edbe53a9ee6fdfd2cb598b39b14632965b7edbab94b2d6637b3266dbbdca598b39bd9932ceb18d3a533a9b2cbd5865ab79fa7dd43f965eb3f596b39bc0f2cc71ba7a98b79fa6dd3ff9676b31bc0f2cb671db8ef7d97fb4cd3974a6b3f9666b31bc0f35c92adbe53de7b1fbb3b7f4a3acb7bae528edfb6ef72947596df6463d6767b86ed87531295bcfd37f4a598decb60dd5ea62bd81d4dba7addb0b7bea84b3b56198ade7e9b74ffe59dacc6f03cb2e633dc673d4c5bcfd37f6637b2dc2f9c748eefdfd3de32f59beca66ab3a9a5343f6637a3ecf5356f3f4fba87f2cfd673781e598d7e9d69eefc7b559fefdff3de1b2147aad9ff3974f23acb6c741fbebf9cb476fdb3f7f3968eb2dbf1efe7dc26ffebe9ddbc25a463633 (branch 33 0xb299ba1a89a8b3388b7aacb598a2bd4dea7adefaa08ab395bcfc5bf456f65acc98cf56dd486f89f70effddb61dff86f5a7c3ac76e85f34e571ff7c1ad3b4b4e56c78f4ea07550d7a1dd165bdf531155bcfc5bf456f0d98cb77ca753ef3b8f7f3ee14cb63357a1dd165bdf531155bcfc5bf456f0d98cb56dd4a0789d4f9d57cdd86b1e3cf58d4ec77f4fbeee6fd4e7d97c7bd076c67976a08b126662d59ddbff7eadd5240dd28bd4c40588ade7e23fb11406f45596adba943f1673988ecc52d7f4590d5bcfd17f43588de80a2b84e7a22b79f8a7e86de80ef11f39f67b97d8af0b76df39eecb3a9407e233a7605372821ece76dfe7e6f9ee6673d6775a80e3bde39c7776a73ee3d9f23ef1ed8cea08e6297822aa1bd16ea2adefa9880b115bcfc47f43501bd16632d9cf737dd8b57a22af607452e2cb76c2defa8b28bab086ade7e29716fe51750dbc0f2813188cf2ed223cbbbf229eaf4595ec0e835d156ed85bdf532503589ab080aaade7e0d711fe50f50350d55bc0f28b3196fc1a73de08dc236c394103608dfb673bb7389555bbeb1e0fb63299a41a567d97944363a948c274516f3f16b8cff291a8ade079550f50dcf58d8d1e1ac6a51bc537045b633679ec5f7bfefb39c747eef9dfd3df994dfaa06d8ca3ca0d7009fbacf1d1d221fd7fd487b786cc0856dd4a678b39d4090d6910ff87b78421b3204ff3781e709ce62 0x1bfbc3d982198a5cbffbe87ce7d9c69f4343f77cd0a16783ba3bbb0e9d410cfb014f8f67bc29e85bf945d456f03c87a86ead9dbd87facce7be9de1fb633a9cbcfb3e0dde3db1947ecae882de7e29fea50dbc3df1cedee882de7e29716fe51750dbc0f21eead9cfb38eeed4e7de6ece5e641d6d8ef94f75d537d7cc3b672d48678dfd21aedeec36640dd8e1fe3be6ff87ec656ea632a523a1aaaf68f32ce59486aabdd7f2ab9ef08cfbf965328eaaf7472b753195291db1defe595d941a86beb2b75303555ef8fc86b9ed7e33f3f21aaaf7b195ba98caecaeec75f37f1ea395ba997ce7b9beec5bf8f4b29b1d7e22052ca6c75f5ca594de1fbb1c7a56ea632bb291dbebedb2ceedd763debc7e6fd8d7d2caeca47435bc3667994b2ba54ab7fbedb2dd759d7d2ca435bf6cabef7f5f4b290d6ff7db196576506aab786ccb396521aaadfe3955be59486aab7ec7cca595d2a55bf40836965364528e7645b645f646752b46a8751562f9ea22defa8ac356f3f44fd86de8aa3290a62c475f4ec8b662fbd7a33f1da9118be7a8ab7bea5a64c622b79f8efe913131bd1546586b295b7d8b14e62f7f99cfd19bf7d53def94e7c8afbcef754a2b7e7a34ee168580bd577470daba8658be7a3ab7bea2262b79f8efe98de8aa3290b0da1d3b3d9ecf3e9c36af0c5cfb5eab9e561f3b85a15a2f2916c8d6f5e8cfc76a4462f9ea2adefa9699)) (branch 35 0x3188ade7e3bfa44c4c6f45519ddbe88eec161aca701697473b22f50cb17cf4756f7d444c56f3f1dfd31bd1948586d0e9d9e7d6ef48dbb4ab4ab22fa73b86616ce88eecd8b8eca89b1cd16b3bb7fefda92d21d4b0d62f9ea62defa9a98b0d65ab79fa67ec3596de90a62c4594b3143dddd3af5ad7751195ba2cb62b5eab50eb17cf5116f7d4548586ade7e89fb0dbd214c588ebca9b7696a1962f9e8eadefa8898ade7e3bfa637a42c377f4e5fbb374a6fc3721cfb74760674e764768a25145a92d86b1162f9ea22defa8a98b0d5bcfd13f61b7a62ca588efe9f7669eff9d9dba2fbab4f7f4fbb3df603b2f4a24eca2e79f525b17cf5316f7d4d65ab79fa67ecb6f622ca598addad6ed2e9ff3979eb3deef9be7637eeefe75eabee1aff5e57f34e36e8ebd556dfa2d94b95ba98b7862f8d8d8ecf43b1d39e87a995bc58eb1d3868787ec6b9ec656f0c5f19c121b1defe56f0c5f1133bf595bc7774de5eccd46d65ee1972b75316f1b1cf3f3d2ebd2e56f1672b7862f8bf4e6f9cecb1cca6fc7ace56ea6317c6c6fd8cb17c670486ff595ba9963919bf0cb95ba99b1ce56d56737e12b3db295ba98b789b3d4fae7b3d9dda9c31a56f12b75316f112e767bb90d5bc6e4ca4e7dae7ae76c32f2ed867d4686a32c46442fd43aeca6e09f49ddd676e5316b43ecf776bbadcad7f6e5635ebb96dc1429367bbb5dd6e5316768512bbe2a (branch 36 0x7a73b2abbbbdf7b56db35a354aed458be7ab0b7bead35d5bcfd63f6bb7b516aad65b2ee55d3ad5ab5aee6adb5eab52bb17cf5616f7d5a6bab79fac7ed76f6abaf556b2d975d536ebc1fd6ea9598be7aaeb7beac3595bcfd5ff6b37b556bb9e8d3b95a16bd6b95952bb5562f9eac2defab4d756f3f58fdaeded55acb650fc935367bdff7f1c5cfb747df07ed9b47c6795c7e772942d7ad7b55cd1b352d52ab45ddbe88ebdf2958be7aacb7beabb555bcfd5bf6ab7b450ff2d45ace13347addad19fd715297a73c954367a9a9598be7aaeb7beac3595bcfd5ff6b37b516aad77976fd1f0d2cc965a578aafac87f5303fc3171d655b9767a1f55f52d556f3f58fc3fba9aab5dbdacb4b777487f5303fc2d8aa9598be7aaeb7beac3595bcfd5ff6b37b556ba1fdd5af2a43fa98c8b75256f3f56fdaadec86dd28dd6de93a7c361591cac6aeee94df3677cf7321fd4c643e9276321fe2cab695762f52b977561aab595bcfd5bf0fe169aaded756d5bc6ff90ff1df18cdfb0adbfa6c2ba3958d6d9ee65aad997bc7aef56d38abd1ec51cac6b6ee95b39bf6dd38e8f32d578ab4bf590ff1a9cf3faaeb79fac7ed76f6b2b76b61a5af6f590fea677fdfbbbf90fea671db0d7ec5e2fa6fd795fcf1db0f8478e56ea62de18be3c363ac74e7a187eea656ea62de2c758e9e3a1ec78ffb9ec656f0c5f19c190d8eb1d35fcdb67acade3b696f 0x1cb95ba98b78f0e79f9e97ef4b95bc78f774ade2fdb2990fdd7de395bc317c5e1fb37cade3c55e6f0fdf7295bc5ed6df1e3d5f78e58be3c37ec658be338321be6c7351bf8e5cf87c737f1978f6ca56ea62de27c61fbeff639ecf6ed1e78dde39d8cade2624cee57db3c236767af0b08e9ebc2c2366d256f1b962936cece7087bbacf4f3ed7a1610f773496a2bb1689bf43c8b775dd9f8c3e1718616ebfb72b4af7bd0f776eeb72b4eb872d93a1e973969ccbf9b2bfbbb5e1611ddd846cedbacf53846bfd3692d9742d1c5054368827ac87f5303fc343c74516f3f607edf6f43770a690fea607f8a980c5f3d60adefac2202b79fb07f2037b7d20baea90ff153018be7ac15bdf5844056f3f60fe406f6fa4143fa0c1f960fe9f6be90fea607f86878a980c5f3d60adefac2202b79fb07f2037b7d20ab3c7a6a60317cf582b7beb0880ade7ec1fc80dedf482f9ab3d1a43fa99d602de7ec1fc80dedf5a19243d9cf7bcbbfd0f7e296289be50d686f8da7e03dcf2bcfc87f533975428c5f3d545bdf580d356f3f54fda6de86b7d0f78cc97eb76b4dbf41f13c8a4bf590ff0d0f1d545bcfd73f6db7b4dd7d21fe1a1e338f5516f3f5cfdb6ded378f71d2c9365a55154d56772e6d7707f8dbd9581fa47a6fb7b6d077774b43bbb5ae556dda5eb016f3f60fe406f68621b6b7d6877571e9dcb9b73007ac15bcfd85f905bdb6b7d203e)))) (branch 43 (branch 40 (branch 38 0x3deb9a72ec516289d729cbbed94df3dcb170cdb58be6bedbd9f6fafce8dc775add2cfb7475eab6ed2ebd278ef843b0b9aacecb02dcac375a0ff1e982c5ea57e918a2037b7dde33a6c515e8fe772eb65b6e9994858be6dda5c37c15f3aae7d868ec5f1aaeff9f5f319bfc6d8f1aadbfc7a7a32b79facfed86f48658be76f6fba6becfa88cff2b75316f0c5f197ddf63a7dd11658be2fd7d2b78be6fe3d2b75316f17e72f754ade2f6c6fb94dfefa58be32fbbf8ca6ff329ee5a1bb1fe56ea62de18be1b6fb59fe6c96c6f1e95ba98b78bfdf4b17c36dcf7822ff329be7b959f7ffcb6df2b32ff95ba98b78cbd7d2b78af83d8b8d0c12de1a19a05485a188d9606e60ed7771dc25a19ac32b6e2f9d2687dfb1f3771ca62e135f79d2675fdb650fa1ed35b7669da481669adb5afe98b3b43099ab0547519693a45e5a18a6cad0ecee8c2de7e8574efe59bac16f03c87e218be51d6ced9eab3fdfafa7a056f3f18fd1dbc056ddf29cf7f99ca7fcc7559fefa7e8c4078682c2f19e553f2d0eda6876d740ade7e31fa3b787e218be405a0e004e7a30b79fa17ec16f4778e1cf4616f3f42fd82de8eb162799884f4b743b76b420fd2dc5353e059a11169500b4314d959fe83f10daf5a06043ac64356a20accf5a01145115569a8cfc175595ba981e905475b3e3bcf627632b75303d477be3f21ef76fd7320b0183dee9f95ba981ef6ae (branch 39 0xd9cadd4c0f482f79fcf75f905f1c87a4151da3b1c1fb6fc87bdb176bfa390f482a3ad9f1da3cc686dbf21eb67c77aaf1e95ba98416fc6528edfe72a5b3e5b3e38f51cdb65f6ff1e9eefc653dded9f0c5d20baaf9e95ba981e905476f20f9b6521ea3b7cec7cf4add4c476f9f3d4feab2b7531b3e3d6fd8e3d2b7532fe329bf40305a1cb115d485453fd680542594b216da03a00a5d53eaccab6aadfab6a0332027c0d5f08d90c81d903fc38f3f34d6c5f09be5e3c7ada1f9a6b973f34d4b95f7b96c762f2b789a1fa7542842d7e9d69dbcfccb596fe5e66c691347a157998ca87542f6f3f32d5327e5a0bdf79a37f3f1454f3f32d3ccb8cda399f996a9a3ce561b0fb72b96c860848e3a1d0ef35d3b8961a371d1bdd7ee8f395821a31d0e8771adf9cdabd1b9515d6fcc6d43bcd74ee258e57bd1bdd7c7467eb179ea729fabdb755d28b5efd173f32d7b4743f2d05b1b743e5431b5f9682a28f6c363428afa8514f25ed3db17eaf7b49d8e572e646a5ebf32d724943f2d05b68646bf2d05428c7b1ed8e143077635e571d57df5795bf55db45b95efb8d0fcb196c6dd552f7cd0fcb1931acfccb5428e5d851cbb62f98616f9a1f9632a50916e561aabf2c64fccb4f8c0eaf8218721de1efe28fc52c9fcfb4ed14f8ee9761533f2735395d9433a2af25cd181aba61eaefb375f9a6a831371c0c37088c57e7beabca4d4d7e69aca 0xabc65cbda7afcb1f58e226d162b1b5e6796314d57f2e3f3197263b1fcfb646697ac24caf55d9829f69da2a076875ea87503a33e230872ef7958327efbf2b2b8c9f18fd816388beb951abaeae3ab928bf823a9813b57a7579d2cb226bcc8ccaa42fd850d2bb4aac6aefe9224621468c3bc89e889571f9a6aa66f9e25fa7e65aa79f945690ed0ebdefd89478fbf9c3c935731e6ffa23eef6013cc9cb7f3a6e126bd6713369e0ef41de9f996b1e69ebf28ac4cae3c1de83bd34f5f9969e6726794876875c99573cd8fca653f319112ad4ac6878e9f7e5ca9fcfe4db936a44ab1ab95a2fe6ed2f7cfcb593e334b4ca3af88be9a5f1976a7bee5de9aa52d7c471a3574d6d5c7579d5ef76bf5b1e79f114f10f5f9636f74152af8cbb54af52955f1995a61c8778282f7a2d16a7af2d8227d9fcf26ce8dab3928ed8696f76506e68dd7e7beb2def32b0dfd61c18b9ba5ba49f450d7994b8489b69636f6fe5c7e632dae263f98e329ed5e3e51b79695c5b7b534c7276fcd3565cbe64f8c7ec0d5cdcdabcbfbf4e72e6bccdee8c4cb474876875cb918c7ea874721574cfb535a9e697ac7a3ab1e2cfaaf449b370c95eb689342aed3cd2b3f32d63cfca2b63c1de83bd122c58daf0a2995b5c7e65aafa324ada55ad7c62d7991941da1d7b37f25cab85dafdaed4a16771e347a7e65aaf9f9456af9f9969e64550ed0eb95368dfcd96abf9bf)) (branch 41 0x4b94b347c65dd3ea1d40e9d8d264addcbd75d3d8f3e32eec3555f1965d6545efa5aa43b177d52c422b59fcf8b7a994769a374ba58497d7f3ea5ddf4e032a5dd7c67e51a7a87780e8455f054deca958d2326f8d84fae972b092f35f765fa976ae46f9af74d84d7e5cece7f35f3f2b7c64b992a68a952be2e0612fe7d4a34c69bb95f19e2e627c42faf7f4d02dd8bbfb16e117ad41bd9bf6c70230185b46c24a4bf9aa42b18ece4619937d4a4fbe27d68b4c390ef84e98d498fe7b7c4518721de09b10ad10a4bdea550ea077a29d9e6696730a6122cfd81d6487503bd19ecd4d799a59e1c877c24cc352fe7aca6151f11787780ef449ae98721de09910b310bd109cbdea6536ec5db7a5c34dbacd0ea077a69d8d5426d093af3392a111ac61b4b0b5a56356b6ebf4325d8cb4266bccf4a61c877c352656f3578bc3bc077af50e43bc1562146210a2349ea9b36c58b36ff7d388f63159b74696d50e43bc12a219a237e2122230a23dfa86459860986a5a731fcf61c877822442e4436446a44264466c4612f7f87b2a615e610e616e67ec688508854884f884988d2881cb9c03f4a47cf04348b3dfc51f8a593f989defac29e7e40374e7254d157574b9abbecdd7e593a83034f161a2af293375f964ecac4e32e5ed2d7e4f1eb1c42da2c3799e58a5355fcb8fcaed726331fcc63f8dfce0c8ed2b3914d8312afbdcd1f11cbbde5608 (branch 42 0x5f7df9593c64f8c7ec0b1c448dca8d5d757a7579d2ca79919755b7fb0a08f563577f46610a336e345c217e2155c7e593aa66f9e257e7e581a9e7e4a7296444a3c7dfce1e48ab98f353f6f4927993a6e122bd55a7b1de68af7e9e1f9606c79f929c8995c7abde68f7bf4f12fcb033cce4ce2962442655cf3653a83f2bb442a90ebf45c59f897fa5f96069f1bcc8ccf1bf9cad07f3768fbe7e4f9e7c669691435f114d3e70b6e15da7efb977a6a1475f11c68d5d357579d5ef76b75afe79f114f3f278b7ba0a757c65da856a946af8ccad24bb13d7bd16810ff796b9312cfe7936346cd9c9436c3477bb2836b4f96e22cb77ccac758e2dee96e123f13f5e652de26a5a7b7f2e3f2d05b5bec7f31c052dabc5a7ca16f2d1b8b6f70e98e2edf9702b2e3f327c63f606aece4d5ebf4e52debccdee6c4cb473a5c42dc630fea1d1c454d32ed4d5a788ffb1e8e8c78b1fabd126cdc3157ad92450a9b4f11ecfcb5963cfc96fd8f57bf67def7f3c0cc1b15f6bc288455d71f96b2afa320aba54ad7c5fd7991929712cdfc96eae172bf6b10e858dc78cdf9f96b2af9f92dfabe7e5ac9e646225c429ed1bf9b238fe6fd2d42c51f19773fae3becfe3494eb7f5a94f63cf8cbba4a757c6596a25af7d238dfb173f52c022ad9fcf8b769947519b7d39edd0d2f5f19e9d6634b9af8cfca14f5eca9e12f7b4baf5a291631531e295abeafbde89 0xc9a656eea51c66aa972b1c868dd36135f96fb59fcd7cfc9fcc50b942a66aa5d7c5ce4b98fe7d4a14c69bb31f19e2e96244332f7f48a59b173f62da231da8377322d8e044927568d849457f355b7630d9c8b84bdf528bef9895a2cc48fc4d984398fe7b7c451a459a910ab1096bdea5548b182cf334b1185308f67ec0eb2122c65b3535e66966247e244c29afe7ac96151f117fe48d24574d22c4c88588863884b5ef5325a762e5bd2a19edd662459a5629d0874246bcce4a6445b17ad2c2d60d8a7ad3afd08956345097af33d21a47e294c343798ad7ffea9162a4428446dc4613d4366d8af669fefa711ac5fb34e8c2daa91624c43244644423c460c47bf5088930bb30a6b4a63f9ed22c42885b886988d4884b88cd88c15eff42654c2b4c6fcc2cccfd8d109f112e23122122230a23057291c09b50bbdfc10f9ec5d560af8c7bf515fcf6c1588bdfe84c27f612c15cf374bf01d55efd427f3db057bfd0bf60ae7bce9fdcf729f0be33f730ba7b7bfd0bf60ae3f064f8cc50826d43f8472dfcbdfde13f034fd06aaf7ea2bf9ed84b117bfd0f9efc8e7fcf7d68612e25ebf5da94374da8bfc2f7aaf7ea3bf9ed88b197bfd17f622e3f06cf8cad1427973057e8359477bf6f7fa4b19fd8cb217183afd76c6e9b7d84bf0dddbdfe87fb0971f836f68612f74b582b11c11e2f8deefc3f3f3837ec65c626d3288e96b05623824c5f))) (branch 46 (branch 44 0x5edeff4bfd90b297224a5bdbdfe9774efe59baca5cc71a52d60ac470c5edeff4bfd94b8fd767c63df2a5ce84ef3dee89e4a7ed8ef545cb3774727de1e4f82ae4f9ef2b9bcf51f060279ec5f061a79ec5f3d8ba36a2f7a988cda3ccd2c56a4c7ec0eb199b421ebccd2c77f3d643528f88bc8f5d366ad35a89197bd4c76a53d323ac96a50894236bcc8c56a691ebf65352848d799e9977dfeacd5a6929eb2da9423fefb31a9423d095b559ab5122c424c47bf58cd448931fcf6cd5a890e2122212e21157bfd3bf69ad448d1095119ab913ad54fb10edf3dbe8f3dee3e7b94782aa7c3e589bcf787cf7877b16778b19ef18fe991ab864eae7f5ff4b2bf24d632aaeae3ab9dc8cbf5ffdf7647ad1645d99ef9f93e79f18fe7bbb37df3e228e497b55fcf6fefb7f2e11d7bd4c88ccbdfb13570ced5dd71e66967d86867e445a9fb03ad18d2266de4dab847d799a59b7677b69e22e19f9110ae5cfc8e1b72e7e44429f18fe7ad4bb57df3e22ed62954a75d2d3969eb5349bb548abf9edfdf6d449eef6777f37fe455c69ad4498bdea66c687ab845a7a6a586bea183d6c46cb4f5a9a54df522b548ab8d4a13a84cd79919e4d4a75fb3a355a7ad4d2ae95ea45a15f5e67a6b5db445f1c9b9b6f6d6ee2be388addbc5caddba5bafac9174b3bd959fff2ba4a88557acb8d622e977757735f572e53fdf6d46e1737b2b5cad529d095b565a7 (branch 45 0xad4d22e946a54ab8d35a89262142213623dfacabb38a5e1f184e98fe7b969eb5349752c54b7526eb8d35a891e215e216621257bfd543bc915fe48ba4fa956ad4d2344264425446a2e5aaa13a18db0c7e0c80c740a37bd4ca799a596fd81d663ccd2cd7f3d673e22f26d74c8a9317bd4cdf4ceeb3c954266bcc8cb26d7ed0276bccf4d1beff523a507ad126fafb489b4286d522a4b884f88f7eb309531fcf645493109d10a31096bdfec6fc8e93221422115731632279b2351655524af7eb29fcf6495eff657e47492b9bec9ee9645e46dbdbe89e7c457b9731b248ab94b1b4e4656c7832d3cf6ef83336bef166d52524c5efd66bf9ec98bdfecdfc9292925a4c5ce144f832ad66724d897ebd7acdfb3aa925b77007bf594fe7b26c424af7fb2bf25bcea264424ae79a27c195c198aaaf7eb35fcf64c5eff66fe49496931736b2827853c20e46639ceae156babcc38435c3166e9d86768f067ef3de2d0e0d166fd02dd80a2d2aa4d49e9457bf59cfe7b28a4d5eff677e4e49e935728edab5e91c288cee6cfdcda0155efd693f9eca2bdfed2fc9c93d28ae68db679e22ebf6752cf44f8b42a93d7bf5a0fe7b27af7fb43f27ae6bc09f1d57bf5a0fe7b27af7fb43f27ae3f7946879ef72a69a5a5646af8f9d5c2ad7539bda613b1f1bdca2f74e26de9f1b84fd7ee6e70e10d70e10b68ada5a74351a7be5abf8359253db5af2e8f9 0x4bcb612d4deca69592baf7faafe544aab5172dab4de26fed3df81af734dfc4cd7ecedaaa1393c29d3aae46a64f9a74dc9739604b93a2d47bdf4bddcdaaba687d06aa785324c4a2d74d5266b9c288d792636e5b94d91b1cf6edca613c292636e9ae70a27c24c5c9262e70b236498b98c39512e6309e14945ae97385936ebee72a2bcc9e14b91b4e5708dcc9e14f0e263c20e6ba2745c9272e50a24a15dfd3b1d122a4c4a2b51ef9f467e8b4f7636e3351738511a2517dd2e52dd64b85165c6a6e309d8915263ee972379ce1646fb9a2f3b6d0fd66ae13b1262515c9709faf39fb3b9b4370696d7d4b8118b8681af8c16d6e1c5fb70eb7edfc740b7fcf59714e471d3fefb63cbaadbd91c96f68ec7072a3c1cd839c384b1a385266da7b85266dd6e7e1db97a7ca8e54e5747ac74d8cad3312654ccbdea7518e9e9d7d761a75e647699b4d55fbb8c7435ebccf4efbeef0f531a6e7aef32d0cd4357a8eb37ef66eb9bab54c498d32a664db11efd77199364c7f3d98932a664d710d510dabdfee3fcc699533269886e88625c656bfcc5c7a74393275b9b876d3dadd5a8baf5d153b2a98d32a6a5efd723f9ecca9a931af7fb93f34a635ce14137d5344e5d57bf59cfe7b26af7fb3bf26ae6bc09aaf7eb39fcf64d5eff677e4d5cdf913c37f632ced6704e5f3853b22e4b934f39cb025ce756f84f3ea3d74135ee9c4dbdcaa26ebf737)) (branch 48 (branch 47 0x3856e4d3934ff0752793acb86add76e9776ba2c681d9b136af7fbb7f36a6c5c9d876e185cddd2ea9b57bf5df7783e31fcf726fd70dcbdfeef0ef3fc9b74dda6d4dcb862d7ecec5dc89a2efecdcbdfeeffcdcb9af027b7bfddff9b971fbcb7e04d3be51c77f0a7c33a7ae8a9e0e4d8cbc9366f0a69edef14d1e5bdf9ef2f9bdef7d38659c17bb9ede1a726dd1361e3e0f2e7cf7caf3b1473ec1e92f4cd512ddd876d16eec3ae8a5d69e7bedd7e704e49cd352e4ec3c70c2d0f3e7dce1dbdfef40ef3fc9cb4e7a724e6b863d7ecedf09e14f3ea69ef0a269a5cc3027852e479b8fccedcde81ae16d5b5eba72675bdb876f3de65e7c634ded74d5316f3dfea55c8f7d8d3fa397429e7c6f79e5f3839c1f088f9a7b2f9f18d37bce0e6309c9cb31b55ce144b9ae8931ae076f2a2bcc939ae7bdac972b847a68e5f3e37bce0e5b44f3e37bce0e73dfb35f7993ce0e4ec64dab9ce1bfa727475bbb98931a6f4e8f66b886a89c1d688eccba78c69bd3a2e4b9cac970e9b8c27472cc4f6e3cedb43f598decebfcb7b98931a6f5cf708e3c9cb31a6f5c3769d17ecee6e4dc3ad853dbeaa2f58fac930db61f76f78743f2dd4abed89eb723f78c3de29ef7c1fd91ff84302003990247ede12af8406f07fa6c9024fdb61e3f16810a249f36c5187f3df5caa9ed3e27d49ebdfac37f3d9ed1009097bfd867d7efc3e27d44024f484b9187b0d0 0xf2fdfee35f5a40de1af3f6ef0d79fc8416c6de27ef8107e765f853c29f3b2f5f702137ba30c6d7d6c3d10bd2199533e43c223b2442ab24fd105ae13d104bdfac9b906f8c7f3dc887a882d704344242f7fb243bcfc839103a20f4426923440a20d10b1090b983274e421747810c9f1f3dbb1096f5e90ff222a884442bce0f7e912fe7b10f10442f7f910215fc422215e1010d1043ae73871ba10bcc86dcc87b80d510abdfa433f9ec42af7f90df886442ae6d218278ddc29e7b8fd570a769739efa71af40ded409e14f0e10af621776f71c22eebf30b73dc7f5d3e5bc1087f74ec111ee56489e04503e5aa8875efd221fcf621d7bfc88fc44222510eb9691089e044e1116aaf7e914fe7b112bdfe457e221e750895cc354844d57bf48a7f3d8895eff22bf112b9bc8a64fbdcafdd108bc9d8da467e04687e22d118b9efa119a08dd8d7de24750a7f11888d5cc2108df0f3ee70edeff23bf11ab9ce1c21ae1b48ed39343e853e32ac4f3fc39c8d6387ad1e7b77e3afbcff2a5cb613a3e3e1dc20e478f9fe54b9428b14f323f6bee1d84308083de0426d64862fdb5f618d921b134b827212261b7b24bf2fe566824edfd8f879502477212943c496f025538437e750bf9ec5892dd64b70ed3458c3f84a6fb74ee7b89f097396f970def2c0970b768adda2a24c6499a271267bf3475512089444aa25912ebdfa48bf9ec49225112e8) (branch 49 0x905eff2444abf89344aa684482e4247d927a9253da4b8e183e63e749f3a4f22636dd5a926bda4d8f9ee5416bd506da2139b1df74e4274496f02793efa5c7c14fbee57f869d97e04fa75f89dd125bc0a04f1fa3125b4943eac89ed13fae09e44faf7e945728df18fe7b9125a27744fe8a2d7049227513e8a15eff2803bcff227344f68a0d13fa27113c8a044fae1d3702774e4280c31b60a1d051092d141bc0a34fbe143bc4a4fae9aa27d144bdfa503f9ec50a28914689f5eff283f13eb9c653c0a04f3dbbaa27d7bf4a07f3d89f5eff283f13eb93c0a04f9df2768f9eddd5913fae09f5efd282e513e31fcf722875c13ebdfe500779fe44fe89f5cdf74f0a7bf3b0db64f1a928038dd3cca22aaf7e946fe7b144bdfe51fe285144b8fd06df8d3df9de0edbdbe13eff2763c29ef8e7f72e7128b4e428edef02904fe8a3b0a2b551468a3b3dfa503f9ec4faf7f941f8a278404fae1177db1827475ff3de26e6506fc4fae7094283b7bfca3fc512e6f94e8f7cf7d09df0851f0a7df73eefce16de85239ee5cf789b862db4bfca4a509e54bf4db2760a6f029f815097cf0a6df129ea8a74532f7e94efe7b14a8a65eff29bf14ab96d13e7bc94db86d3557bf4a77f3d8a54532f7f94df8a55c78dbec9edfb1b694da727814e9d7e1da29b78750a69cbab6e9b869b869be74d721506cf5cf6efdf50a79e5b9c283c7a14fb6c278753 0x97c20e1c3d73df5438681aff8c27265c6569badca89e14e5b9af025ce109d70dfd3efa5fbfb47275ff8defc7df9a3a8c52bdd35773a2e728db81dcb96c2747c6295739efaa027b667c747ef852ae0a5d7ecee0edde69b61cfe9fe7dc6931c47c76dd027d3be723c78f63d6d1cbf9717dd6f9e1da252219ec61fc5fadae8f64a928ebdec51ce9151a748c78de2d2ecad34442fc6e5d84ac616974e4b7e279f30ef67044e443c2514d0bdfec033bf97e219d342df5c8c0e4e8d8ba7c78d31c4a9f695434f17de055a75f89d8885633ef0134f9fd333ed57bf5d17279f18fe7b9155a85a2775c154a12675eff740779fe50b4cfa8499d70bfb809e9c8e8e44f7e5db12fbc8abd2296bc7fc959ea8aa5efd2ac4e4c7f3d99d1391055a2a97bfdd1f97e20ab4ceb9ce142525f5cd8f1e78d8c1fa6dbe8e3c52ddb092fbcbb9ee3f46e70b8b1eb19497de7b8febd01c2cd8976e7be9c6bd039ee3fae9e3d39199c9a7f9717dd6d9e1dbc3779d2dab5d09aa4b4b09657bf4ab7f3d92d13910b08aa5eff667e59496b84cd78d3c9998f0dbfcbada497ae3fcc5981393b17e8d6c4523afc3b68b375f7627221317bfd9bf93172da27269eedeff66fe4c5c78cfd8dbe89c9148eda69dd87bb6c9e3bb0b847b6d64692fbcbb5ff2eb7f4c9512aeba38d18680e70a0adebcd93cf7c917232e9cbe5ce7984dbf424e187495bca891289e1b7dc)))))) (branch 75 (branch 62 (branch 56 (branch 53 (branch 51 0xd7812e6fe9e5dafc53449e3f46477b2c44a3ef1aadc0a748e7b316ee118763553a470a0d7ebcb2d92e73e9e7bea872edb491df397db9e613cbb5fb861d7e0bb9efaa047d7eced53367278f3f7f1bada39392744be9b9f16b98f4fd11ef6358fcc33bcb6798774c476946250ce3746a5a5f9d36df853ebb79fa9dcf713fc911050c42b2584a2b91b32744befa6d70a75eddd6e4f3dbdfeec0ef3fc8a1a9674d7a286216535ae1bb78f4e46d689d12fba5d8f7f4f9b0ff473ed7dd9652fc435af7fb6bf244414310f096571e36d6d04e88954ace9f3e7384a3e44f3af9c9739efa13bc95092fba7cfbbe1717bd1676b9497d71f99eb9b6af1352dfd39096d8e89d12fa6e4e9084adbb2fc437447bfc96fc9112be12ab9ce1ae427ed8c98d6da8e13a27d4acebdc7dce128d7d7b8febdf4e1cd729704736ca744b2f3df29b9efc5cb9c740d3e1b1dc69e7bc4dcf65dfe6fe9d12fa6e76f78fd4cb12c4b85050f5e6c972745cb0d1fc3a853cf8c7be75e2f6be3b7d1cfb5f716d5239f1b2dc3b5f6fa31a79f73eeb7e74392dff3f4fdb1a1fa39393c6ee37649853a25f4dc931a1d84abf2fef19498f5ce7b89f0ce71c8e48e6e4fef43ac4bcc698d313724c4c29b9263c29aa4388e60c4d3a265df78392614dc931aa2ae250ee7ce7386329372e5729262e524b01cfd72a098e2f409d132e985e34b825779512e5709d132eec4c29 (branch 52 0xb9d7ce1cf71d2a745ca77d6a9739438f53471ec68e374e89ade1ce13b6b67c69d1128b9ef1a7479f384ed3a3c7a6876c74498d533c4e1daf9cc59e05bf52e46e50e72b84e89d1262e13b71d2a5c2fb4f4e8997763850614bed52a4436c4c714f7ae7386b91e2c61633cbeb96c2744be9b9aae497d72354be9aa239284b98f7284b9851c7791abc2e50c282638f4e8ec4cba614e89b9aa7588e5b09e541b9e1a3b92e153d10f78c24c2931f34b9ca15f312d5dd3a2714a0b9ef56934ae57d3b02792614e897d262856739c35c8ad6e3082661498b85bb17df774621a5e7ce7284d8917514892d726c354a4522e79a26c49c37ed347bb39e65344d893985924b5c9731a03ad25d5ce7dc3b5f79d8ca1de771ae5fafa9ddfa87630105bafb8e91c3a9ab87577e3b2fafad87daf3924cb1bacca4c29d12fa6e498979eccd104c4428c42f6e1d392ca4dc979b1cfd94e7194bc46526e7b73ddd2f1194b92f11949b9b1ce3c6c5a41392ca4c2fbf71fa95b687e17ab84e4b2930a6e5c2fe9475fa95b61c7a9a1f80ea68ae18d1c7bdc1f80e7e9b71e9c965261498979ecfd11c6a6bc6c6062f5b688aaca4e8d8e7234b2437e32930a5e5cf709c9652614e8b851d7ea54693293a3db87471e9c9652614e897df7e6ed72d84e49d12fa4c7868ee3f40a59497d3bc4738c25949b9262e1274a3678db60fd362635f4e4b2930a5f4dcb829 0x7672437e3293724c5cf30965261498b84ddf729652614dcb9c6e9652614dcb92ca4c29b971e37be0eb7be9652614e89b9262e11f78c2073293724c4bcb8fd026a5bcc2321949852625e5cb651944c4bcb86169ba3399498570bcbfcd0d2c9d8f96f4ac3b7b8d38708fb60e7d7f9d50c0ec4c56337ad8976c66f55b7a071b995bb1b7bcc0bfbe61cb47d8ec6def77edbf2763e6191c35f7bc0af9f214b8ea9cb0099b93e754d8e4ec7cea55b9c363936f64dbc5fdc754d8f2ec92efab7b8ba03cec66c3ab6f6c6b8475dbd85193b1c28c9c9c28af6076220d36250743443bc6cd2d45b3ccd90f60a8be9a36799b22cc45a3e90ecf33647184a1fa7989feb645194f0422cb9ad0ec57ba4cb88f045e70a37f3525bf6069527ef4ebb1fb034bb5fdf5dcfda979b6ba6c24cbe9889b17f353b7d3bbaf068d0d9afd81148db5fbc8dfafd81e9e97dfea737af436fefbd4db439ed532d9889ae61c663f9ebb1a3847f7d5232d988b2a61be61d261ad7f2503f6126c987398d15cb7e4cb88a37f3521bf6069457ef4ea5bf6069527f7d763f6a5e6bae9952cd15fcd4a5e9abd763128d1d7ec0e48a82a57eed35ebf607a77777fa9b5ebb8a9fbef02a50dbb54cbe99530d931fcf52d89847f7d4532fa614c35cc37cc652fe4a07ed1986d98c45cd287265c45145aa65f4c45fcf52dfdf54988b297f2503f68ae5339aafe7a8afefa96c4)) (branch 54 0x5fc940fd94b9bfe4cb88ee945b4fb7bd25cec29696af5d8545fc940fda29ad72daf1930b5e46ff9ef1da7dbdfc99710c2594d8eb6bdb2c6ac7e4cb88612e5b7f7b675fc99710c2594b95a1ab2e79c396ccf52dfc940fd94b96fcf52dfc940fd94b9fcf3b672e85534ff8584d7953ce1e90f2e77c7c52f829339f787862e96ae4f2eeb9994b452a2fe4a07ed14a89957225f82978f9c0ff6eb565a3ae3457f2503f0bf2545cb7e5f812ea970de8b7f2503fe1bd16d15cdf39e1b618d73ce0569de1e18b6dbcfb845c9d3ff85bdbf9f38ddbf97344a36e1469e5dbf6d3fe8897e887f976d3a54a35761cde1e70aafefaecbbb5fa28ff7aee932e9b35c32a6b5fd940fc2fd9b5739e8d95cd1d9e1aafe7aedbbb9fb61fdf5e126dd70d8bf9281f85f937ae75db3cbaab98fcb9ca72e4771b1e0f06dbbf40ddbf9731965cf0c5ebc9fc940fce2b93d793f9281f85f938ae5bf3d793f9281f9c573f9e16cb96dd97beecb9a779432bcb6f4e8f3869d57385c57b7994e3a3b8c1de574b9b5b1a74797557395da251b65cf0c5a338bdeff7f2e5bf38e8fdb9bfa4aef76ce5c7e7bad53632e7567964f83d39f697ab0a64fa7b7e714e69d13aae4f83cbc7ce1e1e766bd17f0bf2e5bf3934bd3fe735cc673fb9473a3e3fdcf339fdcdbf2e4f8ec425caf2b2f851eba33d7a3fb281f9cd71efff3d1a85d3ce1e9e93ce1d7abfb281f85fb3 (branch 55 0xa2e3dd85af137f65cd8b3bb7e7bc673dd1ce8f7b7b85c5cb30b80e973addcb9e167383092bb5fd5728e79c346ab85767c3c359aa5eee672584fab9a251b65c7a99613092bae51cb92e65d7c85eb5cbde54b95f16eda251b4b0973289ff37e8d8ff097273092ba5c7b2bcce14772d3ed4734ca17f5e502e6d7d393ce0c25cf754f38309727c2c25c7ebb14227be23fa616bc4b7ff9c9612577bafa72584b85089ef89b6c67fcf747fce8f38171ef851d9dbd7281737df127d3c4613f644e497b10574b8f65cde195b7e4bd882bae5b397395f2e3c4f5fe762c27be14772e699735e25b4e9ffc2a7b91f5e470cadbf3a2e72d97973ceb5b7e5cff8516d3de9d7d363d84b8f82791b2c830ac16cb2a8e7233b47437363b1a0e2f93cdcc184785954b698532afe7af67f7d7c16d3aafe4a07e4d4c29953bae61dbe53cfbde773bb6f4b9efa726befdcc3751e71d71dbd3a393ce1c39c9c3375f396ca79f738b9c235c79f6beafb87e11c3554368f559d1d1fdcaeb9e1dd673f9281f935738475c755dbd3a3cf9cae3cfb8777473a3a3a2e7be9d1d1e7ce73ee1dcfb8475f5b0d128feb2ced567566e6dfe6e20cae6d8f0c5e7bc2287c5952f6fcecfcb698532a755ce147ae8ffcf46f5a1746e610e16787838994ff5ccfe4a07e17e4c2995737f4e8ec7d6c5087cc1d86abcfad8d3d5fa1ebd7558e2dbfd733f9281f85f932ae6fe9 0xdbddedeff559d8e16cf74f6dee7325590fb4abfd565cd128dbacbb3943c457a1f3864935afeaf3dd6dc43d4374b9a7278770d65cf5943c41357249ab865de77ca1e238690e618f2e70ea3b38e626c226ae4b91ec4d5cc3acd0dd3973d649ab91f04d5cb3c652e4b94f59935e52943c439672e73ee1d86ab65f3c3b5f611b2fcfe747250fc6c49a929ef5f136670a3bcbc61ebca16d54e012b70ec652e4b9ef837d4b84a5e23d74ff9d1d8929ec95af109ac0e253c359ebfffe7b16fe4dfe9cfe494f7c28ef550ddc3a5cffdf352c4a5e4680ec2ea1e879ad8fbd87c9d8d955a1f6f6c6ded8dbd67b1df664786c70eb3c38b36d8e1d676f6c4a1b26ab125a2cad96d1e528247783aca6d7d38d188f0202a9e53858febf9ebc5fdf5f4705fc940fcf2b9cf2a7c355fcf5e2fefafa382fe4a07e795ca1ad4bf3cf38fc3750aa747479c1cb75bd128663d672723c743eb63c080673e3cef5f4705fc940fcfe9e57347851420e79a0d5b874e475f078a2a9a97f3d75bfbebe8d4bf9281f9c13cae70cae3db653a2e71e9aafe7aeb7f7d789a97f2503f382e6d94b9353adc9353c372eedfce1bde5db9d75ce491fa9c47f143b9ec4faf0d89a1ce391e247f1c2cafdcc3a78e511fc73e7394b8f4b92e79cee3d393cf9cd72ae52e73dd238624f8dce7dc3b0d57875b1fe727639287e32cd4f7c28ef2e5c356ce49bb10e4f9838f13479))) (branch 59 (branch 57 0x687b1a1f936f64cecbac84face8ec3ebc7ce0dbf5e2b9d2025c7f2503f0bf2db4feb8fc336fe9ef094b9fcf8ec7a1f8efab92475ccb9725cafb8ca100e68ec7cfecc9091de0c92cb109e37fcfbab2c42f8e0418f73a2e21cee7a5f0d8fcb29f823f82454415727476397c72bcdde593f65a8219283c2522a3115454d9fcf4837f7d210412fe4a07e20d739e54d57f3d20dfdf484104bf9281f8835c7e742e3ac4e492f11dfee6cc43bc256cc445ad9889b7b9ecb304525065cd57648311694123b3eae64e1760427d9214462507f9f366fbb6f73ee11d988d48ef7eb3a3ce047f8e61d3cf88ff1ce3d2e4b847f3dc2188fe1cb7f8f4b9af148fe687df93eebd043946dc3b648828548f5d7d6f1ab5e611f05e3e30e1d84f6623abb24497d0e8849780796922a76224f11cc8b0f0f879918b12598a246d511688c5fcf48c7f7d2384b58452231116bf9281f88d5c24ee5c89bc47322c28eabf9e918fefa4696bd08a445afe4a07e23171fc6ff9edeb4fc899c4738557f3d6dbfbe91626ac5a5fc940fc452e5b3913388aafe7adb7f7d22c4d58b4bf9281f88a5c7e029fa65fce8f3afbdb2a6bb70edf972745cd3e354ec36c9388e70357715122ea88a5fcf48b7f7d230b488a5fc940fc45ae15377e5492711ce1af7eb0f8d5fcdb8d4d7b65a708bd177608cf1f3234089e90f8b2aafe7ac5b91cfdb0fefa47c88cd43e66611ba (branch 58 0xe08c79c75c488bf9281f85f911cb86ad8c5d7bf587e71bb739e569236444f8cbaafe7a473fbe91e2357f2503f11cb8f5a7e444f8aafe7a473fbe91e2357f2503f11cb8fd4a24e209388d2476ab3908fc9d1c924f8ca4873b39ec4fe23911eb9a3924fed40ede3d3908fc848749311ebf9281f88e4492e6b93f41b6ca7450faece79d9a97093e67b7f2e535d3cc8f5bfa493c7b774e2f349d6c78761aaea88f9d11176924f8a3fc2fcb8fc3371e84874937f2503f0bf2249736ca5cdfd3df3ed7d6c492d9917c21ef3d7b86d73d744a36799f6369ce19da39287e08fe093e3550edb1d3aa96ac87e08fe3bcb9d550fc59d8ee31943f1efe50fc7bf7f050af1b648fe3bb3145e093e1eb4fc927c3f0256ce493e1f9b0b851de9e5942b674d36df47a797ca1a72d3ed40ef0e598a3f1dc6deab63c8eb9287e08fe1ce3d3a2ee497f1047f0e6b911fabcfd0624f8f7c47eead0e0c9d3d8927b8b636f12720f9cc849f9dbddf664e9be11f38498db24a9b94588c2492873c058bd649f88110888f1cd0d620331d77888cd3097f2503f6126e5c111b9724fc408879f750dfc940fd84b8fe1eb8fc93f10221111e3a86fe4a07ec25cb6724fc4750dfc940fd84b8fc053f4cbf927e204478e7d8db6e361f3e6d71896e357a439d8e888844478f145eb41fc940fd8893d70446bd71f9d8888f1d457f2503f622e7f3b1111e31b4e7afc67 0x4fac453cda444287c5975a0fe4a07e17e49eb823b79e57ac88844478e863f9281f85ae3d71f9110888f1d0c7f2503f0b5c7ea57ac88874c446e5d0aa4443cfb603347ced171d0ede9bb43270ef31bedec8efc3bd44454a1ba3e752a7b272726dec2ec927db26dec2ed9681314b885749a88d515d50e7728788c9d124a223c50e128f3d89730e943c468925a1c47c43847cb71ca943c4392223c5b5f8dca7a74492888f047c439ae4496baf1e943c439c652e57c47c40946cfb943c464925e1ce572943c46892523e21ca7a747448f88731e9d1708f88111e28d8de39ebdc3603875f222310d4b21e62823fd1d8e49e2de75223d48f9a125eb26dec9d8d3768e3b03b123f6d64dbd85d93b1c2ed1d8d3671ca23f6d64ec78e56caa9792e24a492a5bc070bb9b6ec33b0ce69e208e89449ed5732e6f69e208e8945c23f8c597e5a78823ae143c11eb5fcec5a78823ae12b68e78d0d3c411d735fcb9cbf4e5a78823a251e75b9c7e5c2857d487e10fc4b4f10251731abaa936dc4fc411d128f3adccb9128b9cbe49f88128b96ce5c6def7dd754ec44a6208e93d70b5be72a5ccbaea9d1704a44f5d95c2b2849ed24a4552dd027b1e5b036f6177bdc2726de6a6689f9a10f637fabf24cf697ce649a6d85dc72afdbdfb53e61771cdd0c428c04280c6801700bf00930036027f8d5f13d463465f83369676e52b0d789b6595b19b6fe)) (branch 60 0x46e96b7679ece63c4dddace2df226ee5677b6def32b0df472e2d6f99532a6561c082e7ac9a3f5b0ddd96bf7753464e5e9e5afdddc713ce277ca8cbd0e84888be0367a4678babf83c367e0f9cafcf9024cbecd7ba454f15c467bf34b6f7cef9104cbecd7ba454997d9195ee69a9e2bb337d4405443d499a4cae597133a5cf0f75efa5ba5fa17ecbdde652e0233fe933ef6fe5c7e632daea619ff3f98f033eafe78be799ecbf37179dc5b79038cffa9c033fe84476fcd35648e33ccf327c63f606aedd5ebf44797a85eb1735e66f6fe33fe84999f4b91843faa1c5ab16ad1b667d2f6d44413684db53c67fcbcc5f9a69799419d97e04b1919ff38236bd258af42bd843ed3c67fcfccb58f19ff3f28ad8f15ac67fc56b2f7af08cf8e8d733eb8fccb4bcc8d833e887aaf31e6425ccfb66fe4b957173e4c095dc78cff8497a7e65a933ed7c67fcfccb4f3212667da37f364997f2bf9b935ea67a634af8cbe926f2fc998d8f63cf8cb93a26aaf8cb24d99d130bdd7bfa264cf411be97bbcc84f99f44ceae6f26b19ff087b2fce05d280cf411b4c78cff8f165e62f3393e48cff97e50484c557211c67d139ba6676bf2e7673f9af9f95be13f713f513155cf1275fcafe6e513e33c4a32624cf02717baf784e9334997bccf807ec4aa674b5673edb33d09b613545e64670a1da25119d12531fcf667a3e228cce897882857bd44993286 (branch 61 0x7a133d080b3ccd24099e615ecfd81d6c132867a133d17ac24b5e6696f99d12d304d2fe7a4b99e8f88bccfe04b57492e4c4ce933c0958823621797baf7eb7c99433d099e84cd840517bbcce440919ff1a6d267d2b584d6ae7dae67a0a2a17b5e67a7519d3c4c26cc5fcde67f1ea4c4ce933c0878827e216a21a55eff6719e86fb096a2f7aa4c4ce933c08e88272215e215a23dfad733a5f9827a608098fe7ad826267499e0b9104c4412510bd109b10acbdd7171c77366e9c8ce79987e9faef6be26db2b6c9a936cf75efa5baf3237dfcd3476fe5c8e05fcf17475f96f6f3b8b6f7568f0edf964eb2f9f24093e31fb03575d5c7d110f33791da11e5c8c6ffd43a3c046ed449d3cbcc5f964e5e64b878af496a79f9606c79f929cb1e26fae7855e14261c7e581979909912555e63cc84d172ae2e7c9bc78477e7e581a6be7e5819e6423e8dfcd9275fcafe6e4ffae34af8ce94020297af88b90227eaf8cb25009c5eebdfd13a78fcbdde642884f6ae6f27f092b2fc90c5d290f14c78cf65e62f3393a097e4c9a13955c8f9101ba7fbf9af9f93f9851dc51d44e5573c4817f2bf9b94af8cf1298402f75ef081bdfb12a9bece4780a4df52d2bf95ca25288e98fe7b7c45189a882917bd4479369ce469b3ccd2ea13167ec0e9324da73908db08ed799a48e133304fafe7a4d3e22f1335d24d13526d84ac43c4411abdd7bf5f24da73 0x915913d634d17bbcce4d722d46912f613fab9f6d8a5a1e35e67a7519e60a557f37fa93526d8494414710df10d2af7fba0bf613345ef549a936c21e208088262216a23dfadb2f4c14330ad31fcf64d49b62e441391047443c4433c42d2f75c5c71f1dc59c13835fe8e56df3ea7b86c5e96e9592d2f75efd6f95a8bdde64702e7dd05ed799e9d4bf9bfd4ac9a55eff7516a85ca2f7aa5a4cf11efd6e97e63f9ecac9692f4434c42e2f75c5c7316b94d16dfbda8aa5a5efd6ebf9ecb49717bae2e394e74d57bf5b6fe7b2d2f75c5c737dd347dd6db29d2ddecb8bdd7171c2b6bf73639d3dbdd7171c7e894f7bf62dcf6dd29d1e1b174ec5ae39eb86e47cf780cb5afdcdbee9ee5cdf29d12b25a4b8d8d2b0dc8fb5e24b98dd2565cdb9d5dd1bba2564b4b8bf5a97ee6c5ae11b7837fe0e0ebe43472ba38c3278baa2d52fa674d2bdfae87f3d9792fa694cebdd7171c5f89ea6e8dfaaf7eb81fcf65f5eeb8b8e60e0b67c36cdddee829d1a3ee9755c8fbc2e972b7804e1ef3397687cf2c22b2fc0d74817f2fd06d2447678440221d7bae2e3856de328f9c63a081d2443ccf24745aa2357bf48e7f3d880443a2357bae2e38fc673f5db1ba786c5f6f75c5c739e73f6b303d3f06dbe53a2fc3777de3b91f3de03c2e9725cf68213b6a2b26f70c5f1bdf9ec5d38be35c70dfbc65392567b7bae2e38fc676fba7baf1a5c7ebb6f949bdf)))) (branch 68 (branch 65 (branch 63 0x1d8d2a5cde4084af9626a564deb01b1853c652bf63135edc5f9faab221d08e5fb589ab8bf3ef2fcd8deee95fb589ab821f7194afd8c4d4acb9b6eae50885fb189a95937ae79ba49ab01717e63a5f89eca47ce824d7e24bc3e7f6496d9f9ff0af7cc984d37e37bf7f7bbf86c5efce3ee328c4baf7a9fcbf3593ccd24cbf60749a5f9ac8fbaf334936fe7a4ebe22f1395d24e89257c609744d2f75efd26c49504c517bbcc84cae7c9f1254135af33d140bf9bfd57c609f57bfca0125413945ef54492be304ba266209e88f7e93426263f9ec492be304ba7d8826a209f882657bae2e38cdf5cd3b2ff2b7f0424d7bafd2aed7e5249eeb8b8e6374f6f75c5c733cef64c04af75fa556ec5ae38fcc2d69321346f7a89a799a49b7ec0e93af33493efe7a503e22f13f5d25009e5eebdfa4f89aa2f779909b5cf94427b5e67a2917f37fa8a357bfca413f45ef544e4414311efd2744d4c7f3d8998827a20a3882717bae2e39be89ed71733d736c36e64afcc9d2b98935a7649bcc9d4fb92fde5449fb4a0b002737c9449131bcb2c4fed513c8a15efd289fcf626913889e450af75c5c72137a09df24fea6f5f195657ec4717e5c79efd28899e5fcf7227344f68a1d704e2279142bdd7171ca49d449be178ed28a5e7bfc18d5142bdfa513f9ef3d0050af75c5c72145e05279ff652a2451ed45374a7a8a9a7644536b9be13e1ce9f18a87 (branch 64 0xbe7dce8a7136f429fc6e0a1d7ee6aca2d3e15ef69532f3d03495427e2792812263794bb1508a95eeb8b8e4267457bd57bf4a926797f3dc8a8d70542f75c5c72dab4e98efed3df802675fb3b695213e1d35ef5499e71d9172dc09d3a3739155025cdf09d15eebf6b0a871d917e509a9d915ce7442ac542e0a8d7ee6db8122a55fbb9fa0d0aad1d9f86d2b25d1bdc542b9b4a9d3429ce9f3c265142d45689f884cf3ee9e1967ddcf2f3cb143a2b35c8fed1f2506e57d3a9fba17c639895a10aef3f9d227f450b5d22922399d13cf0851c470fbabf4eabcc91568a588e47f38bf6772a273a44e3632dca70273a5c84e899450a2a1ee45455c15111eeb8b8e50e95ee2651428a857257b89945422736b84af71328a8785122a179cfd8d64a09c8513df4f3da0dfd4fe3d9ef1067b8c52526e54582962502991eeeb0562c52ef2c4ca5364d3cbf7f2f7ccaf4d3d996097e686c6fccb14d3d99650386918e914967b3f7e895bef2b94a5fa75a4b415f3349602957f3dbe23496a2851568a5457af75efd2b050d0525059d17bbcc8528a5d5cf9602af5e67a2d17f37fa8a3452a2cd5eff2d052d05a517bd51428a5457c47bf4b014a8a498fe7b1428a3452a2c91571059c415ebdd7171ce6516a4a409f0d57bf4a57f3d8a45eeb8b8e7b94e7a02e399ecf5b0cf40b7bdc27c39d2b8e7ace74f6f75c5c717e0697e51eadea1b16bca11d 0xaff302942732992fcd0d8d3a4ac14abdd7bf4b07990b35cf968f33d16cbf9bfd45aabdfe5b0aba2f7aa2ce23dfa560b298fe7b14a8af882d620ab5eeb8b8e70a27494cf75efd2b1e642c173e59bccf45a2fe6ff5166af7f9682968bdea8b288f7e94c2be63f9ec55c41671052af75c5c73dd92b8e565322732b13a4b0cf407e05bb1568af5eeb8b8e6fb26c6df2e73cc95fa0d2b9be895fb3852b63565caec8566748a55c9ce9c695f993a452ab98961a732cd2bde8969516d86c05bb01816f2edcbe5a6afeea8b345b2f7e970fe7b164af8c1668b645baf75c5c733a2692d32f716765fa5d55efd2ddfcf62cd5f1986e01870b65eeb8b8e3f04d496889ce95ef55efd2ddfcf62d97bae2e390b7ccb84fba7d9728916fb5175dd25dd91aa2e75cdf09a3174f74e26dece1caae18c2db5fb9ab2ef4f81799e85e05eda5f7266f2a33dfe9b274fa5f8b8b60604b5f8c6e1a6db9626eda7a62f7645fef49c17ef62ed1788bd45f22fd136bdd7171cce13e04e732f25d57bf4bd7f3d89b45da2f17bae2e38956e762fd9d9d106f12f134f605ecbd35fa5d55efd2f9fcf62ed1788bd5eeb8b8e3f04c2bf5fb3b12f11256f545afb4bd97d959178bdd7171ce1813dbdd7171c147b6e04d1f6f75c5c71fbcb7e04e19763722dad709a196bdea933ce3b22bfb725c85269f29512f5cc30279497be3b22bf579c5f99bb917d025ce7a06f)) (branch 66 0x2fc27c3e1a7a6898223a6159c7647b5f98daddc1df94fea76469d019b8c5ce744b99ec8f873ab0dc6b1dc6b9e9185139ee0ee20597eeec30257e5c9b1d9170e5eb8644b856d7ee6917aafddd047c3ca989c2f15fb58acae7b6be9f0e7a16479f8617a72dcf030cb5f8c6af1b6cbd45fc4fbcd71cf5c2ae181bf036ecc4ae3c4c2adfc2eb5fb3b7c26c65d8c25cc30276c971c5f99bb8644b92bf41a17d4feda769849ce97e541b0cbdb25cacc3bb56d92e6d3134d3f9d3c36ef2e9317159174959a063153ab0bf88e7ba7865e1ac8c4d175a3175cce13e06050a79c85d2566ab98d13ccc5bfa47d8c4b39998a8863d0a69ec785d25657e97394d93c36edcc4c80864f873a44cc2174d090b888e70a25ccec85cf2a05bcc17495916f11c5fa755e64b3517311cf7b592301717ecee49c89a785db632dc9729c0cf225c5fb7b7971a7c3e15f3c2bd174959186f793c397e970b588728831622e2e6709f0afda42e9edc7e8d634479f3cb7245d2e73b0dd6c2aef1e5e22f123bc5d22ea2396e91de3c4cdce885b2fda42e92b3624e3f04d8b5d93865b8fc690c3dc613e115ed8938f3b6d0fd66ae10baf0f857ece15e8ba461ab8e67448ba5cdbd22e9730c0e5aae7643045d2e3f3bb0b6df7608db48ba5c79cbf4ebde64a02b8fd1a5fb39fb3a57e970b345dacd57ed6822be7857a2e9186ae78a74e4239eebe4b1ff5cf71813f6 (branch 67 0xd92c34f12d0364bc5f25a38f8b3db1d94b4e7dc61c61c4c60ce918bb9d231771eb2630b1896965f1eb4cae4cd9a8cb11abf973d446a2cd18aaf7f998bdea88d4652f7e9962ed18abf9ec46a2ed1668c5465c4194bdd7171c8476c969e05e61bab61bab2fd85e1b1dc0c64e74e5e5e74e5e74e5e932c59a3157baf7e99827e60b3a3cc866ae433865d7d19f734391a397c62f8c5fcde342be8d1919fbd8ca57170672bdfe6788e9832a8bdeac8cad7066c47bf4ce267919931fcf722cf462e8cad1a1a3375c1668c5465c419d1066af75c5c704febfcacc6d38fd932c59447baf7e525fbcb4967c4cc96fc676197c34dec6522c9196bdd7171c35db3a12bd3f04dc06eca47676f75c5c737d90b3e1bfe07e389899689db96bdfb7bae2e39c3027b7bae2e396e04d9f6f75c5c737c2746c612e4b9b7027457eee95eebf732e7b3334e4bdf679d3c72df8cedb25cf55c73384f819bdbdd7171cb689edeeb8b8e574433b419f89a1abbfb19c8cf5eeb8b8e0c5d7ecedf09d1ce9b184b9c689ce9725c95fa0d38fd0a71f95cde67e9c9c7ec52be7862a32def2571733848bff56295fb4b9e5ae395d072f59d11e76295fb4865ab8e3f04d5c27276c862ae2fd3a95fb3b6d136fafd2e194afdad36e04e3813a0c0167bb3c36c68169f3a71ee1b77c4cbb1d97cfbdd39d232b462ab9a4c69f032f259b1b257e2fac76c9987a89a2be43 0x43efc3e0686434708f2e1a1b96bf60653473a727df73ed9ecf3a69d90f6696f1fbecf40f669ee26a711db462c2254588d2df269f13fbca91a7b5465233d1a08d34692f7e996fe7b1968cf468234d1a48ca5eeb8b8e432f64cca4d0fe749f307e953f58bc0d18698cbdab4f649eed95f94ecbe74fbec86af0e12d2b8539d3e497f92f55fa2c32f44fed591a1a25b5c1a08965efd35899e5fcf7232f4f7a25b46aeb832d3da2591aabdd7171ce7c32b4455bdc27c39d2b8e7194e7a076f75c5c737dd39e819ef93bb7a5c6459795824e9a5f9a922f688a8f47bb08af42a22557bf5f8fe7b1148acf422bd0acb1ed7bae2e39ce0bfce3747e6778a88955efd22dfcf62b2c2297bae2e39e7568458a88955efd25dfcf62597bae2e39bc978d3df9de0edbdbcad09d115112c612e4b9b6e9d15f942e99c92bfc5fb5854445c5fe52d809e54f23313c0d6ab7235d2fc517136030c0aa3597bf4d77f3d8d746b2f75c5c717ec6da6be9f0b237679d3ef84fcca72d7e74e1438c733848ccf5efb9caab9c6897395112747d945b2e9d82f7de7c4feb9c613efa9cb704768a3b72a27473a49be9c9737f4f86c4b0f5f9a1bc7462f220d67ba6aef9457e33b084f87df0d65c5f8261556a4a464ed2ad2359736ef929230a23835b5fb3bd1873c8cdf92f7ccd8558364f274448c45f21b35fb0bc3b3d9af7d9f84666f81254f64e4e11b066ec))) (branch 71 (branch 69 0xcda4bf51b89b6149b93b2f9f6fcedf78ccdb266f3ed9bdf9779d93187b6f93359b8ee46eea3b7b87666f4eb06fa33dc6349c16f72e5fbf864c41a7117bfe3171dc8caddf2ee1859e76dec30b86774e11b28df7b1b089146ca3311bc8df4702f75c5c72125b26cf85e22f130f7e85611c3756c37565ef49bfb1f11767e952fd85cbff7eb17223378703830da7c0dbef3385396f75efc3b853c29e181c6189c565f2f8debf6372ecbe5dcb86da22f781b89e5dd8d8de071a7977636369393f239767f92cddc92560aa8d84702f7e9b24cf2fe7b91b5a36f47168e3d1b1ae0da46da3891c68d85eeb8b8e733677184e66da57e95557bf4dc7f3d8da46daf75c5c727336d39755efd37099e5fcf7236b46deb83691b6bdd7171cdf295faa4bf285d8d52e2fd7a123ac4b2f2862ee1d38a2ec9c79f876c7b3bf8fe66dbeab117bf515fcf6369622f75c5c739a287084d57bf4db7f3d8da5eeb8b8e31365e371e267a7efa99c7b273bf977145d390db7b89f8db26e683845044d9ecc674ad9ecc6de8c3f5994297e01a9d63819e5a6f337eb1a6313d0dab0e0f430e2551c08a04707a7bf4c5140bf9ec6d231fd0a046d5863d8622f75c5c739c2143998a9f36557bf4db26797f3dc8c4d1b5ae0c446d2f75c5c704cef991e3d47cbc4a4dbbe4ee9f23870e0b557e3e9efd38499e5fcf7236b4706b83691c0bdd7171cde6dba5e2674d3 (branch 70 0xbfe0de78d2e3c65fe79ba1c3a399c69db8a30e27638918f67bae2e390c8d1edeeb8b8e3f41b7e3438f3a57e24a9dfe13f9eadb4e4087368e673a6df1cdb6d239b6da7cee022aace6770b8f42dad4213e1ce9e17afdac30e20e37ce7fe2f6de70b7f6707eb92ff1fe625584f8674732e52fcd0cf9ea2738cb89b4cc4f62e11cc8cb5eeb8b8e4afd5eedeeb8b8e6144d25ce171ebb7bae2e390b9edeeb8b8e3c697ec6de66227679d2bf6758d5b69cfa797e74d9ecd7bd0a57bd474133ce3974244c94e61a6afedc3a5b3a0637ae364b8bf49a3d5ce26384e74e9d1b823b45b5bcc27471cb5ef8e5afd2e721d3a6bf95ef8e5d092fcd7ce09fd18dbc8ea448d96cdcde6d69c91b1be1a7a7b9a26c88e98399e9d793c3a68d7e970e788b8b99c244dfa5fb4bb713adcec5fb3b3a0e5e9f826e3641f73084f2e1ccf6e2fc130e3d14d695fb4ac48752e0e6d7ece9b7ecc74abf6b5079e9e5efcd7dcbb32712fcd0d0a7137a3195f3c3995c9d1cbc763a8f977f8d538603f18cfd6e789813813e1c738733ce81536e309f0d396bf690e65f80e17b6137a3675fb1b544e4e4bdf8f67db7f392f92918a8c2767a2315184f8955939e80f7c3d7e686e14f92fbe98dc892b827f46e441851a931fb375fa9c32620c28cb8e432b64dd19ff17b9e6c315184f97d7e14ecc6e689fdec6e231621e57bae2e39cfb8c2462bdbdd7171c918af6f 0x75c5c737ca462bdd754b99d36f0c9d5e50c2de2fad3b7d7ec2c868683904ec4d98c57c93dc5a68dbb53ec489d8e3462c413abdd7171ce70918af6f75c5c733c8a7615e3565a83f4db7d1e785f6ef3702766315b18b630ab948c56da5cf27269c873bdeba341d05288373462a3091cd61cfebb1cc8e7462c418510735873fa7bae2e382eb5e36f8469e88c257ed6b1859dc303d3f2b0cff37f48c27c7629b125cce816be9f8269f1e39762911de971cdb448cc454b230a24cd02abecd7bafd5ed118ad0ff3fa6f713fbb7bcf89fdaf3b6f2e74b69d9d9e8f87df68e8306987869e1a333269f181acd59a8c5461226dacc1f545744267918bb43b8c9c5f85ef7fce9e3788ed185be69a1c4cf430bac4e0bad1616181ae42bf64b1177f2c97943fd99bb97b3518489b72495097e8b39cd97b8c259a89b57e95395ca57ea938315a613b318ae74b9ee53b3704db8c27dc99ae74afd2a717e60e15db874ecf479753409e98309136e7789988e7385729136b9c7097eeac60322d09fd98a9f8cd44dae2f1b9438f5342fc0b712a9d2c444ea2662395e342786da266239e7569168b9ef6da5ca1091ba8bd73bc4cc47e0e854ef126b4d02abe492b454eb35136d7f545d44739c2b9489b5c3bda59ae7816f38bf7557015be978d8e9522ea2394efad51962ea239e6e9d98b3471a2ea2393a2e1bb57e17bde309db2fc0562efd341f1f44)) (branch 73 (branch 72 0x5868d6f4cd461277f435a239cdf00bf5ba13ce0aedc210aaa1fca81433061226d1ad11c8512f90739c850e899de44d3a4f2b8bf4197f95dd1f5b314c8d688e428b45cf7ab429c6c2e2ff24ae8aa6a2b899e852c419711cf94d392f7f3de113765f0027d66a31518489b45abddbd2bf7f0b18834e20c68830222e2e73e913e89b5c913ee74d8e7244fa309717942d7616227d1848b561659dfefc5ad5ce25a69f089f57c009f462a26d16adb4afca631337dff7d8b1d162ae39ce12e48c4f59e05bce0a8df32913e89b73d1d71cf770abb489f44db639c78cbf75565480b9f5ce50ac13eb831771ca85909f462ae73d2a16a27d7178cfd4ac6a2e5b9e546e89f59ab8bfcc74a85d0c1451bcf6abdc27c227d5f0027d70546bf52b6c3cf6342fc0b79ba5011c6fbf5c7efaf78d280ae3f1a53e7a725eebe004facd4613eff85230b571c187abf757b809cf4bc6c7a7c227d5f0027d18af66e88e7384b984276c97c00c57b70585a462af1b6c1fa6d5f48b594be004facd462a30916aae39cdde1c652b8e6dba5c1adb84276c97c00c54612b8e3f40859ef9842744fa3091368b55c16dbee421edc6e84409f4612e73c685209f59a8c25c78cbfcf7748bc4e4ae3f7d2ff1fe42a45225745522b55f3dab362725ee26ec30acbe417c008e44facd462a30916aae4af8011c8c546122d514bb0a5c9145f19a8b5657c008e462a2d55c 0xf3d392f7185197c82f8011c89f462a30916aae0b7d78deca3040f52be00472fd36e509c97baf905f0023982228b5fa6d5f4e4bdd7c82f8011cb3518a8b5657c00b57084ef92f807ef6149678dbe0fd22f7d22d7d2f8011c89f462a30916aae0d9df309c97baf8013e8c245ab2be005aa2fb5fbd9e33fc5b4a1ba01c99e1fc6a3449ad9e2ced344a3852d59145ae0a25fcf4ab267b7f7d917c8a24552fe57171ca6edf29a3eeb66e9d251f645f22897f2b8b8e3f5ab1ba7b7f2b8b8e3f1553d917cb9eca3d3974d8b8e3f5ab7ca7b5f9ceb7f4935262289ec524cc6524d5cdb75722e7a5f98297e18b8b37facf06751736ed67b26a5c5fcae2e38fded8ca7b7f2b8b8e4f645f2e7aef8c917b4b1b5f806e2cef39797e9bbaaf65c5fcae2e39aacb99d1ebbe5c5bbff9cb2624d48b0b3a3b5ef5f087f4bc45e2631fe48b0b3a3bf911245f5ee32e087dc488fa92d2eb0edfc943e71f22c2ce8ef8f4b8bf13d4dba92f2eafd2ad497dd499ddfd3efbbc252e6a221bd749954cf5ebc78f1e9f812788bf4ab7f4f2eef094b9e652e356d58effe4a1f34c8b0b1ee311b56d466b01749b56afad578f48877b7f2b8b8e3f025be53dd754b8f137f4b0ddbddb0e67994b9a8822012e5443d532bfc941b1ce63d250443ae57c28fd7994941262e2f135074472beb07f7a56cb95fbdb456cc66ce67382fd46d2dbf0f2eed7e1589a9697f2b) (branch 74 0x8b8e6cc49785eacaadbf3dbf95c5c72674f3b7b5c5c7274d717e04b34b569c9171033adcf3aa673f958ed898226afe57171ca72e22f0676a9b6fe563b26a5a5fcae2e3854b6f677922c268d78295d6b4d89eb4c9b6c652bf34376fe57171cb6ecb1716df74916565cf874f97548ae32b72e57ebb2fcd0cc47b22f97f2e32b72a2eab2bf7b78f3b39c34fc2d5994ffaae39cfa4af96edfcae2e389b66aebc4dfd34f9170507a9ff5b747725cd9897f0bd57adbf3aaf3fedfcae3e6171cd577ce73672bd657ebd117116d9dbf95c5c731cb9edfcae2e38fcf1cf237fcafcc444584b9b6f995c39d7d77e54e8f3cee1bf077ab657ebd79fd37f3ebaadb4ffaabcccff2b57b99f1af946ab439c6aac46bf5f94367053db9f4e7615f2cc45ca6539d8e4b8bf074bc49f0b55734b6fb962355ce7d2c45c973add962355c6acee52973bcfe7c64d6dd0dcc5be72e5739e7a193570bdb95bffcafded63bc7639aab112a24585cfa4af966aac45c9717e168a9b5f09cf5de7770de465bbe9faecbc45e23c4d3fe4617603552d24585cfa5aab85adef3ab86eb4f13edb9e1d9d85c48be8b9b9d5dd3b2b2e3c4a67fc916173e973d7f95faf5e16aac448b0b9f4b11717e716973f95f9b188be97e5639e466e054d8e92a36d9efdce0e8bad773ce0e63e4af55b2e575e13ce045f2e67ffcafd7a5f20ca4bebc4ae7fcaf90252f11f993b512c 0x4fabeba5088c1f19a1159c8b5859699334f232c2b49567f2bf9e85bf602dd80b9f65bf607a68afed33dfa7a647c9e2c5057f299e6a6892a63f958ef232c9560a98734a0bf95c5c71ebe82e7065b6ddb0ec94bf95c5c7319cf6fe57171cdff245c9617cb9aa65ce4faae398575c82b5e46ff922e0b0be5cfb467242925245c9615ed92fca1757e2c7d2f21790fd16b30ab3d7d719cae39bfe48b2b86dd617cb9664ab3d755791bfe48b0b86dd617cb9ec2d52e59942c15ebfafc5a7a5e4590bd39c8cba3f068fbee71caf45e666f98bcb59256d44092939afe563b252504e69e1100bf95c5c704d5b0e9dacbd39d827fb029d1dc8d1e0f447be7272f3c5f7ce72ba56ec0737f4e492922e4a7c2e12b5fb997ae9e7f3e0cbc1f2da8817f2b1d9293c22017f2b8b8e2fc1d51b47d69529f0cd189eb676d570b9eb0977393cf6ddce539e7b8939a7fcf873c568a45c9465b8d1d7905af59ce291cece4b9aa6dd9c8b5fd97c3a8fc39e2a670f5c3b86f08d3ec1d5c71337673e1cba7d71c08f14fcf8571c7acbf024b8e7f2be430b5725caff6ce57c84faa6795cb3ce8f5cbff6d52b8fc0570d1bd72f56beefbbd72f0ff5ce87e506b868cfb366336cf560e6bf813c2ccf148b2972bf1576db3995ccdbaaf59c8f439faece6e1adbf95c5c739ccd7eb7fc7664916153ad255b7e57a9aedbfa533b388b09720db99dc56b3f3396dba6))))) (branch 88 (branch 81 (branch 78 (branch 76 0xce72f3c5d3cbe1be33d7bc98b8f52e6d96bf7393465a72d7f25a6bf16ff82b48be5c645a72cb4b9872fd0a9c7854fac252b629c4cd5eba52657e349cf4ecee727c25a48be5c285b1ee529702b591bd68f3be72786c1917cb9c35797386e6f245f2e779fcf3d0cb8917cb8bf0755ce4b8b86bfd2e72d3337a7c364a4b8e4b95eea52e63c267d7dbb65f322d7f2f8c4cf196bcce1c99317f2569c5a9d7d8e2d25648b097133767397965a48b0a9f9f0af8c22c2f7f3e1e705f95965f18bd5eb8103e533c6302d245855ce4b491616923e79c17f2c848b0bd24c95b0cbe3133c0c5ec00a4b491612e2f80e7f2be308b09facc15bce62cac23b5e463390a48b0b9df2be30292bc27e832fd7ad5657c62678cb5c646bc8cfe533c2f901370972b9c89b85ee7299e17c82e3f32759e747797ca12c1f0565c5efdcb07c159725ce1a37796bdf3a3d7b4cf8be23868ddfaaf88e7d229671694cece7032d8cace73b133bb9c7abf3d94b856dc3ace79ec5e78ae572b3973a1b2be328cf1e08be5ce733a597918f59caf8ccb5e658e717afae7f2be42d95949971faecbc4789346203c1595f816b2f5916b64cf0149595c7afac95a10526b571e46795bfe4d708d6bf3293f3d16ab3922d710b8f233abf9c90a4acae47664ae57e2e6cf82791ef2a3e571f993b508166aeb05f142f59d14cecaf04ee6478e649b39c0476e78acdded9a8925 (branch 77 0xfcae2e391397c8267aa88f7f2b1d917c88e5fcae2e39874f3d62a23dfcac762397f2b8b8e71eda47e95fcd55822f9717ed2e449ba5cdfd299e447245c92e4261c11dafdcd22495fbba7274c472b9e88f9d3d3ca49f1c5ec8be4492fe57171ce3c282db7a5c652f5f5fe7274c8b92e7f3e1721276dae739a75be3f24594bc85e47fc653cf7542be49f990bc49aee74d9588d3d3cf12aac117cb9cfa73b33b1cc652be433b1c965621ce3c99dd4bc4e529d35b14e70ba5cb6e4ce0b995bdc26fc366cac473870839cc9dd2e2fcaa771e9d1f0b8bc4653eb3a6bf970d9fbc5db2be3195e3c09fb3d360e484cbd917c89e56f2fe57171c656b297afa27e74d829face1b7f7faacaf8c65785c08b09ed791c7a595e1cdb29f10995f1899e195e182899571eb2b9a8ee18aafae8878814e90bce5391fefbe122e239d794881c36e64facfdb51407e443afe563b3f221d13c89f5fcae2e38fd16e195222f11cebcaffe6442ea2306fd9fcac767e443a22d7f2b8b8e3ebf0ddbea9e1b9b91725c3706ee9a27c1ff4e0f2f3f5b83fc39c1fa7c7efd5110fe563b22f93f2caf221d7f2b8b8e672cb3df85eb3c32b2c4578cb12de17aaf5ce5fce491725b654d6bf32161f392e535cb9fe97e7f392fe595e2cf55e1591612e674779722bbe70d1bbcbe3d2caf1efdc68db6cbcf4f8571c6536c8ff6db29b3d548be69b96cd0a8b6cff9d5595 0xe08b09725c97257e73e7f04495efff9f0b2bc2e79e97257eeacb159e17acafcc94bd69ffe6cc8b09738f4b9b6536645f336ce57e0cb3abb9657865797195d5ee3f14995e5ce395db46ccaebb1cfd452d56472597ce1c6c15b9272c42f8c4cf0203c2e6a314612bebac388d55828539a117acf82264e4917106df1a5593266deed869b734d55fcae2e399739245c476fe57171c7f0b566cc70787f0f5fe533c91724b9b658d699e657e29a72571fa2deb113c34e09b7c32b9c0bb36f6132bcbf95c5c716ecab318fe22b4796d79f9c97f272b1b7c2660bb7f2b8b8e70caf591a18836f8e75f699887f2b8b8e65c8d0c476fe57171c7f0f597ddf57aca6620dbe39d645c91c772e53311c379896ad98e2f1e72bd3ca79d6e59f5e7eb355958836a203c5510069917cb91e955958836a203c51d0e22f970dad98e5f099abd57ae7f26d79e86352ce1cf57e0e99588f58ff5f20203c69a6621c65465ea67f5eb874b2b106d533d38bf0bdc7b9497e73ae3952e4b2ba04bd78f7ace8880f0e47438bd7ce57ace8b908073d6110e63c77b6acf8936c65f1899e195e0dbe0e4ff9d1eb66fe1eb2fd6a35db4fd67d6116be3133c1b7c1c995f18ca8cc1cb4af8c4cf1e7a4dbd8cbe3195e0e4bf7d4af8c936f6f1c9d42304dabeba4c88c44b4b05fa2eab2be30da913c7aaf3088d9caf8c36a44f14645859fc91612f8c7f0b57c652f0ca)) (branch 79 0xd7f0f5d564dab8cae813d71ed5657c638446d9322cf5af8dd6d44916aafa544ac8994e4e6cd2ee59590652201116d55822f972595d90ca4402e59cb2bb2040222de75b8bf84cf1a679f0bd57af5a74d53ceb72ddaa9116f3adc116d7575ab2cac832910088b5ccb97397d9c88b5c3edbad7e3952201116b87ff4bc4eb6e3bd959065220165738139671e62016573b738bf8d3143e3865772201116917cb92201734c53785eabd71d6a5caf5aee4402e65cb9a8c614aafaeb0221792e26c4f6b112639a094aeb2922222d64787e814aeb29223ffbaa5759488b45ffc35da675114aeba7442168a77580eaf84ec294c6c586eeb342f7b342f685d525faa5a5bebf942f3a1d88580d9a16310bfecbb50b0085ef450b3085d914390bce87aa1603cc10b984b66bfbaabf3a9210b857ad99712e787baf742bf5b08531799c9ba4bf2824842e7df057d4298bcc7991f5a7e2fc7f2bf9bbf9f19e2401ed7baf78fca37f354e89d3e390973eefaafe5728bf9fcf6f88a33eaf742bf5fc74a1d2c857799a49a3ccc7f285e6efa42c6699792f783bc4132bdd7ba15e37cd7a6bb9e7508f4ec2e4c3fabf942f3ea6c4d9e0af104b4435abdd0af54e89d3c1ee21f6217a23dd0842171c76cb62723750a257fa8dfa7f5285132bb17c26a752fd81a3b9da97ea3637f2cee0f5b8b6fcea17d3da65c4d8bdd7ba15e3e0b9a847a7d2fe50bcfa97 (branch 80 0x13627957ba15ea97135a7788f7421085c710be60dd09d4bf606e7607386799a6f75ee857fbb5e67a7c2fe50bcfa9dd5ee857aa6b4d911ee84210b8e2167b7d13ce0842e6dcc94225e53df9c1f94ae5c71ef5bb34ea50afca583b65a173a3217be5242cc6d9210842e38cdb629c8942bcedcb42171cdf81285cee48473c8daf809c9c32d7bd542108739be918604f292f7c7645087393f204b9be1392857a342b9dd421739d1c28942bb8bf7761813cf7e9bd0ae843885ca3f1df5fb9a4f6a11393a942ee65fb59085cf6f8d39793c39fb039f3f32b619685d2eddbeb4fa9b22215d71c9a7fd743b70d7e9a5085c710bb38d7afd9dbe1393cf90bb59085ce6fc46181285dd4b8e21728fdb7025faa5334feda50bb59fba971ce6fe07e6aac213b480d3a942cf2fd946b4eed74eecb42e0197e9b210e425f293592bf731dd5c717ecee44e2250ba5cbf7133542ed6733c095fbf908710b8aa5fb79085cdfd3a97ec035a774fea10b9855daf139457e0d908ddb30fc3b1ff50bb397ece7ece966a26d422752fd80fd946b5085c739a767eb163453c5cde10ddcfcd15877083f34578b76743b3649c5efa0a07c670e7ec0cba1f3c7ac94285dfcbdf7539ec5e7b17b8a2819e915e918947b0fe7bb170dea2e7b9770de3e795be56339fa75e8a4140fa8a0451abdd0af54d689f4512f7421085c7046fa2bebfce2ec09ca4756502775 0x3cca107e2bbd44fabdd0af5446a2817ba10842e39c289d423846db994184fdbd57ba15ea88d5f1827de753dd0842171cf6472272def86ec3bb405c725085c725f18b8e3e337d12bf6773e11aa10b8bf30b4a112f29ef2b8e3deb23b4e3fb3d1cff71409df7af7d35efcabe397c34dc32d0b955e5fda10b8e2167b7513894397b8a0b2fd2eaaf7421085c71f826c4a144e8d9af742171c42ecede5184e8a10b9ce8852392845084e8a176d2f75fb99727667bf885dc428b5fb7a3f32f6d2b885c0b4b9e8a3db2f7eb8bf4b846c4e707e6aa9e15678c842e39bfa72d788be7846a2894217374272d7ed2710b9c4b7512bf690a25c7e0990bb397ece95fa5c2814221432be79fb2846ab8e73e7eb17086743d5f9a2b843773f3457023833a289470a5d0530af89c76c797ec94f90a85f21ce35fe82a5f19c7b8750fe3dc3acf8773d8014babdd0afe3143137d0bf40a78945f85285cce5814d0abe14bb5453a2a1142bdd0842171c8516c94d96851375485742ec2e2546cfdebc3b8765be2052d853dbd452a296cbdd0af56453e9f7cb829df3470ab3c67ba10842e385cd7f9edfda766f7c95f2143f0f13f13cfbf4e971c42cf16edba83dd9f826a109d17eea9d99e7e39ba1b68e15678d8439c36f46e50a50b95c6d4f3c2d4afc0f78d7eca421c8fac9f385a2bf732e38b940a0d3a942cf3f652110a6c9133e90bb49fb99c942e))) (branch 84 (branch 82 0xc67399359fac429ed8151b841f9a2b3a38433a2bee107e68ace8f3fc2193a9f454cf2fd1d9eef7ebb649ea22f9042c859f9815f7876ea69d90e5dc9f7a7c955d0ba8c57dd342e931eb69f2e6f2e5fa5c8450c29153a842e390aadc55ab6685d85b3c9d495e12144e14eea7973f195e4acfc297e6ae155bc29d3aa2a97ba10842e39ccabc85d3e61d90be2ff3144099db4a10b8e70a25085c710a32fd265fb1b7d125798846d2b74ecf257c80aaddd4d9d3b77cb9085ef424e210e21678cb6f309dd4af7c72d0870747a2bef273227752e217676fe99a342b8ac5085cdd09ed0aee79a25c5fb3a57c1215d0870566bf67499542239a724556a16797cf210b9aa2ba7416085110b21b7ec69fa942898f2fd0242c968be336fef8d0f914e8a87c4b166ebdf74b3c8c3d0b94c65fac5e7d0ba8c57d3d44a19c2a2348afd161ab8b8e44edafbfb37ba15d0bb090b96d2d92c0557cd4e4af90145f10a26a5fb0387658a8781569f3e57d5f119ef29e7bf023c7614f5bebc297e6ae3d6c7d8aad71085c73995790ba7de607bf457d7e0db7ca4542842e6dca99afd70546f17e69acb2da35967b27c9688a6ed4bf600b1f42cbd0b3b210b8e7084e8f9a375fcf9085c71e3217cdb08590b0775fcf9ce12859e7438b9cf65f86e3fbafdbc2c142f8bfc7f9bfa6c52bf03962942cf210b8859e85a68f8ec52b8e7984e8e39685da4b8e2170 (branch 83 0x4c57d5fe0a3b6da25f302c199c9d4a17650aad150a1679fb2971ce7cfd62dbd5fe1cbf0acfd623d6f07d86ee7e68ae9490abc95f208590c7c516af801448a8456b5fd0e3dc272aa10bf0bcbf41908723f17c00a2456bc29aa2ae2677eed975c739f2174fb1842b352be0056ab8e2fcc1c6eb7177e9d48ad775e8439c2122b5421cae52e2fdd5e6e91328cfb210e48995c5f85ea756913eb8bf10c2b5915aa114935a750b142e6625f002c3d2e39996212be0056ab8e6121656859f3d8b5f002b55c739ec5c2d456a85c0b382b55fe722d8257c030d42cf392e6744b0d729b25c5fb19085cf96f285802e22891508ad451a842e73e42e9f42e0b8ae398c24542b8e2fcc1dca522a1738d52e570942c01711508ad5c42e60e5f9839f83697051ef1e942c00ad451a8438f197eea42eeadb042e0597e05a45122b5421c144f9e942c0171150a10b8e1ff69949715c717e63a5fba90bbaa4502b885f17f8ff24d6b0d16aa111110b00f802ba5c45122a142171cd0ec7c667fc79f820e1cf905f2dc39eba9f30cbe1de619743f5396bf5e9f0997c78ef6cdf1fcd14dc2357af0ed4be438101b5397991ddeaf905f1cbe438143b53c7b3f9971f20be3bcd15c352f90cbe3d40a3f7f0e7c870e7c8574f2870ef78dbfa73fca5b70ef25ca3873e437c05c7a16be853a7a5718bab6ec0395d42d76ce8e72a36cd799ce1c345aac557e53f 0x9fca10842e39efa57e8a2f317e7ae5c717e56cb6f4e7c2b3d2f317e7ae722365afcee4e2e2fcc1485509b51f73a2be41caeb95f20b8e2e7beee57e52e9c5f9adb2f876eaf4744507ed50559cd795b34298bcce707e2397ea353f9d8fca852e38855c1b1e5fb1d798b8e217055be72bccd5b396bcc7c853ffe14cca07a728f6f63c57d5f81226e49789bface74579885c0b210851276fa1771211b790bb4ace08a1706c8438bf3055967773a392bcca30979c02568c270ab6e7d2bcccec3a58255c73194af3171c5f9a0a72dc5cec42fa5fa54b9deef942c804ae2170755ce4257172cb5bf9cbb1d6382526a8473e961f6b04ae6329725c26eaf11e27aff212a11cfa5cdd576be233dd6bb4efd8cff94239f4b907d0873f5e43c8fe57c804a843c40d81b0ce2e285aef8b63d6777be6f274d7f3bb44dd667b5e85d4642171c1316e7d2859016ddad55fca10842e3831ec85136b774afe5a382421c42ed25fb4b95d2e47aa1792e2842e3943a72f274d085c3a6bf6f08eafaa148dfd2842e6e90b7b6dba508a1d2b748397ae3f3af7aeef968e238e87a3b79085c71f89642aa1707485c2f6efa1d2d1c473d0d0bbfb8cbf9cbd3423d63770b5c42e63ae7316767e61e5e4671dd5f5ebe2fb9ddfa9d3d3dd7b461210e2da26abeb2bf64e4e9b939397972e671d15f82a9cecb3973c48fe3cbf42a44e557893a26bb21702ce7c99f1)) (branch 86 (branch 85 0xcde858c5bc58e5bc3f6558e3a2842e2daf5e3f3a2b78e702ba843f9f595fb257f25750842912858c5bc1d14217250b20be41739f4a16305b639c7e9b572f1ce7c858ccec71ea85cde4fcf6474de3de3f59d1710a47398b3b58e9e71e1be522144789e397f3bacd33a2843d650842e8b47aade245058aea10b9449bd8274522eacfaceefd15bb2b27759ce0842e388511789bb1a5085c73694ba57e8e2f317ca347048439cae9724522842e392b7471085c9d17f66cb7986a5a38842992e6eb3d785767ce028e367b5f67cfb6f3f589f9ab9085c73aed9cfb2587f97c673870d0ecd0b8cae78ad184843879b72290a57c659b47cb9bb40d556ca210b9f296777a16309be32cd8a10b9cfa571c366f1e9dde6c5cf3579e5942e189788f136ca5fc8a350897e9b6ad942c63e316f04df0842e196c29378f4be3108709be10a23c4738f68bf6c137b9a87ad88e1cf907f3e7b877bac9bbb0e6142fa76ce82897a0ccb0ccb0a1ba10b8e4a10b8e6d28b4afd1c5f28be517eccaae72ba5c9142a10e6a8a29d05273295d92859442e488a914971477f542f2b8e2173011b350a23c4dfd3285cfcc8473ee11ebb674149cca5765af8c1497147768fa71789ca52e2e4a16310bb5850a6c508738768e6edef5d89f575675530fe429143a76fb8b79d57f95fb2d0b192e21445e42148cbe3da3c3bbd87116d59f59d15f2084392e65d0fd86 0xe1e5932d1ce1d9fec3e964b7885cd889f5dd5beb3a285907c821085117888521cd5b1fc858c42c84a1487341406bb3f6c7028b6eaf0ed89975f6842f5bab9873f642de787671dd1d8eeaf63e3e252061d9c5eb874f0ef5143a4d99b0510a850b5d2ba269f5ee7257c6137c09af15363c6b6afd322bea10e46c09af0e73e942c82f8c135e3c6842e3885c651cadc7a49be3762b92e79ca9135e1c8f3135e1c95ce94b3557c62175584d78aae2173012e2f5ecebfb77f4a8968e209be09bf108716c72e0a4d42e0ebd153ab650b18f8c5bc09af08442b50b18b78423cf4a1631f18b78421cdf2135e250b18e6a650b18b7871fc356521571fd5b2f8c135e25c42e1090a26ad3efed0ade6ea7289b55fcf1ea6bcfdea8584cff8f6a787137e3f6c3ccca5a71ed4f98f9ec797cd2fd99b05b0ad50b5d0944d3d0ad517122b7a5192bf622f8c142f8972b6ad55fa64e0a1d85d0ade940deb2f8c1776a1c2e3c09af8e598b1f0bd5a382a54b0b0b2d96e78bc3626872f1215c85da4e2e6a8b1fe7444d510b18285143e3d79f4a163050b9d8e0a1e398277cf48a1450f8716d942890b242c60a1450f8421c42aaf57afe85228173f7d613a4dc40a3b65e38a26b5efa22cfd2d8826e6ba15b0520aa50b564f489a450a2dd942c63e304d2e70ecff53a3a3a9d1f7b03a1f7ef49c76885af45b53b055a16ac935142ead932d04d2b9265a2) (branch 87 0x14442f18fec39855ab24d57e6e62d5b61b67b564b7e050bc3b44d9eb626e50b4472285942c66c44cab2d168c5a7816bf17ac525d26a28542c820c0717360485b285ae95513089a4583a1adc397c767f96bf6679ba9d2796c0edcdcbfdeebf662155e60b3f5a8dce1d96bf662157fdbd97c79efb0ed61a85ae9d11348a8425d0886b80fe4ab002600b880d58026a81b4d5f0ecb9c8eff17aa14c7c2216106958f96a33a68476b2176b6f7aecfada023816a709e578f73f758a1f08113023816b1db2478479a1fe372fd926422fa685c3d214cd15f0085ccbda285ccbde39dd88e5026b78df0885849d142e029cb054ed142c07e262a6ead19b9130898f06ef0f742b845f49586e4ddf1fca17908f3a66e44c2263c1bbc0ab5eebdd0ae117f44cafe50bcfa9b93778130af742b840842e3884aedaefd39099a7f18d2567c639ee30262d4626113167ba15c22fa4b17f285e423ce989844c58582f75ee85708bfa2657f285e7d44c2bdd0ae10210b8e216397c7524c84e4a15d0aef7d1ae8081085c71fb1a84a5efa2f8c71f198962134fe4845defc3b468f7767b8a3f4182042171c131afc0d6f94d3e1174233ba5c08e833e33796812be597ed6160a10b922c1724582e04713db6e95fa4cf98422657e00a16af71308b0571c675a8a7c2df66bdf7f2fcd8560b8c11cd85e108c92fe57bf857ec008ed65fddb4fbbf3d1ebe7efe 0xd7b175f2fec2042171c217adcc3d3a2be22da57bf8176bfb5fbf85d5bd57ba15c2042171cacbb095efa2bf4a9085c737ca50808e66ede5e04a1700de35eebf4ab9f211ce485ca3d792f4217da9f0af7d7fce0bf3d3040842e3942885fbca7bf3838f7da6069aff52bf65210e6e84db72fdccb8e15ecb943a3617bf8dfb2908dc6084af77ee6421c42e04b9512fd0271ce7cbf301081b6e209de7b843842deafbdd1c202f37497b392857f7fba21050ed746c98411e7457c80c1d42be705ebba3ba3afe8eda7275ec5a177f1a2d6ba6070d210bff9f376f0de3ee54a1718c68d081085c70657addd3e3a342be8d1afdfd6f040842e38bf677b84db4a17942be8db4ae38bf6b3f0dcced7f9498613a2857d1ce16d285ca636bdbb081085c7371888942be83150ba4c312c10210b8e6ba27952bf499ee10210b8e2fc130c3d7e0f9efb4c4d3eff38a17253d78d0aebf65040e666284db7215d7ee608171c5d42e26b951ba10c6d15fb9971c32dada250ae103885c7f2fc7f72a27450aee4b811d9cb9bfa6c5211c0b78df1085708108ce134e1215dca732777215dc12569dd09f1b885d0a42ece187afd9dbaea14f082fca6573e5fb8b842dee7cbf1cdc216f7a734e4a15f1e7c20470842f2db249f2878c22ef12dc0d1d484643c2bdfc3478c39f0477f2177f215fcfa170ac6ed3444179fa5085c7054facdd3a7250afe3428811)))) (branch 94 (branch 91 (branch 89 0x135d34685cd8410210b8e2146db0908e01bc3ae9710b981b194a15dc10f6179aff36911a7c7e308c8046797b8408438859e385a423b4908739512e217676f78e9b14ecd0ae10210b99c2462590ae8438ba4ab6da277536dce0467843ebf676da27442042023b19fb9a874ecf5268d42cf210b9ba136dc85da485dfc2b2c70d7ec6eb2e766bdc22fa685ceedbb050b972a08c0216017c019508108723c76668f8bdf4e87a17014118042c02f8032a10210b8e66e9d211805f0065571cc488018b642e0997f885dcd5c257c01955c7043eeee9d9af742c019508108724caa10e1a357ece08f885f17f9ca13e308ba16017c0040e4840e4a1601c42ec642173ee99c942bd8223a177951887d08ef242c02f80178995081085c844216005e26542073774d8f08e0997c00bc4caa10e48bc5c9b69c91789957043e92b423e217c7f9b61285805f0030908108dd44af80184c8c26650b00be00233cf9ed58889c942b9a2c65b2f807c033917899542172154f80672842e399f4eba57c82f807c0339178a10e565684af807c0339421c08e019f816f7095f00f80178b82b35f81697c0392f80672e1a369e932fa7c0195735c227be00cab82f108f8ff1cd056af8c2ed8efeb385770bcdbd7ae347b82fd7ce1dba38d1b7a837bdfba3ba35ddb9f03be04addb7f0ec68d7f9c37c3c79c27386bff0f2c6f1af84a1ebf5f040ab8e21ea66e (branch 90 0x81437785fc2178ca3a26142894bbfff392be317e019085c9725c9422920bccae65264582ba995c4b1f346842e3899b8987f56ceec67e0b9e6267c7e01971fbab3e97e732798e0b0d788e266a655f84a799947459a84ae9baa2c2ad8b65778b4509103518556c7a67c0667aa2a195645b2ba86af13d6446f6a2fdeda28798f0ea6db39c1085c71789b7a57e8e2f31798103885da5cae97250a60408439d20a7457f7a2118c5e64b8103876b66f7d3a2118c5e62e395ca5cddd36d8103885c1b1db57e61697173f9d15fbd90b19e3e71b6ce7008108cdefa7442071757e09b774afc2d5b6210e2fa9b63b6881d788bccd990bc2ee58ba6b1effce8a11bba5ccb176aea6d4d55f23df2b0c5eababc463d979886d09e58be50d5e238fe72c5fabbd9d7d67d2118c71713b25ab72caea1abc45e6651f180af32dffa44e8afd7a5f2132e686c0acb2fdb0f33c7efa8438772bb6e50476432655a94fc9346610fb232bac5e284ae89888bd42bf7deda73bb090bbd90b194685db1aad8e421719fbb39d142e17adb1798842e2eafdc5efe50b9e4b9c1717eea7ad3f287d2042ebd2112cfa210fe7bd3b6842e3297e32b5e8c85abf3016ceda10b00117cdefa650b19aecd55c5d5f836284addd36d9aadb678d08712ac76d0cc96d94a11ab06e9ce8a177b2f8c67f85cd9ce8a170bccff0b9efe45e7481710aabd5ea11d9539f4a170b4cf 0xf1275d0888f1328d995425759e8578f417dcd0f08c8046310b181132a847361210843825ac11110a22e6a7b9f1a16302267083811c3104444288b8bf8149542af6217f7a68ead95f1811319fe0d5e108feda10b892d7a3216e8a14014b6cfa57c6044c67f83578421ce52967f870d5af5d5a7df4d58195cc4a5095d67a14f42ed94aea12858c3529484035fe3885d6a5fad5196ba849a94a457fc735e54ae9a94a508710b57e0290b191ee84a163129421c08aa156d972f95d4250b186a420702384242e0490842e02bafed5b2ba84af8c7c6253a285f2da3dc1742b69e677a7367ab6470d97c6253a33ab27c209757c63e31295c7e0e8edaf11c08abc45cdcf72ce2bd5799aff47c3e1d5abe96edef607966e8ebfcadc34284aea64467a75429b474bee995d35294a1065d08abd76fcae9a9420238127e9921752bfaea95d7c61a94a4d5b9e54ae9a994a4cbbfc7b2ebe30d4a10ced08aebca935294a16eb4ffba4118ed1ce3e1f0ffe1e1d9c6baf8768e8f8dfb317e99787c78dc11d4aaf29fb33c6f9ce1da39c738ee9671d1f0f871bbc687b4f78d0f7290c21d424dd10312827d531d01bc38bbfb9693ab756edd2796c6997bcb7344bc3bf90e568778ac80bf90c80ce807680d5a2f46678d5f56b2fe9a24406df25ee85d720de61278885103625823b64afde485cd754097b159ef3b06e010baa4fd0ad04c88e88118246)) (branch 92 0xb2f8042c0046003701b35ef577497efebc43eea0b845c36fcb97c22fdc48464a1709cbe028d7c2214cd7896ef2c7c8f5facc11310a62f311aa262a21eba6235130a328de04c7811be1eebdd0ae1170d034081085c702142575dc088d3908e7bbcca1d8fb989321b67a0a55f208590131a293d08db6988d4522293d08db3dd7ba15c22e1a06810210b8e046390b1cf8ec48e0852e4bdc22fb253688a5dd4afccb48577bdbfa2f5081085c7374a1608577be8c86810210b8e7b2c5d3a39ec62e39bf1a508de5a3a73d8c0d108e78cbf2b34fd8dbcb52908e510908dd74b81a565b842ef12f3bcc0d3445de845c37b5b4c37a2485d12d65e60d1085c7046ebf035bcbd29c7f66842e6774db7381bd520dece08ece94227442330b9bcbe090dcb216597cb2fdac2d94217384a45b2e7bba17ee06f6343010bb285b2e6e94afc770b65caee916cb82ff4238da42e27a57e933e610895f2cf711a868b8e3df491d0b7d06084643250b1da95e62171dda95ee30372c36206dd7f2bdc370185285c2b3f51bdf21749add8bd7bfd35afec2042171c121e90be06fcd648e95ee1b805fbf834081085c71fa25b8c1215f642ee6a17486c45ee1bf3dc2160bdc3700bf4a971c861a10b8e6f94a11bcc4095eebf4a834423998a4bf3437094868e0c4d5f947aa610c5e54f0d875ee1b80081085c70373cf7da6369a342f34685e72d0ae1a040e (branch 93 0x6e8431f450ae1a2e381bd2a90d0373c7eb72a27450aee06f67047672e6fe8ff0dcb6a4378be0dc004084432037b1b52e6b84fbf421cb6c17d642e85217670c5d7ece0d3d17f33b264bf942f3de986f4a90ba548439a0cb183104dd9a565f201b90e5e11cb695b8e323752bdc22e1b92b1cbf49a4656ea73d010842be148470ac85c2b2fc2b3f51849db972fd264237dfcb90bd868842e38247d047c0df9afa7450b10857d30de19834081085c71fa24c2b045c46ebfcc50c27448d642b86e79085c70233dad4d128570ded242171c5f8267e9d2fd26b6890ded242171c42e099fa74eb4b77d121bd8c1174237593a2e06f7b6bb22986f6b39b58fa68c23a65cbd7e6c2423c2119e0d020421c0dcf2167b0a2423b88340810870238fe42e3f97e3fa420737f486e5b661b11eebdc36e11cdac1bc5f51d1ea437108570d0204217338486f630688438fc292125cb6da023941ee797a9d7a6ee846e86f63688472804bf2804be4023201bc93dd85c1bd4ea342b868102e39aec17f67e149771cc90de4aee42bb81bf023a141bd2ad7993a28575c0dcf046797ece84904440d108708dafd9d347cbf442042231c372dcbe8d0a22f9e42173544e4edf08981bcc656e0e4a1735d09e88fd72d11251053590b201b90c849992cbe410b2011c496a57a8464023892f0844c0dc0046034b96b82173616a57aebd20371811dfc1b8c5ee85 0x70d171c66facd3b4d127c43ea1440888118013d6081085c72d8427c37b682300bf18c10210b8e0c2f485d7611f6da480429d7e0eb86c5846035d21038bf3035728602fc492f75c70e5608ede5cdef309e1b161bdac1021023f50b981ab94a15dc7e67a0895bba76f86e0023016d3a685cd8410210b8e3f44b394e486e01085c7109a71a43700842e3811199bbbe121b80b69cf7fc0308108ae51383700857705f6bfcde4869d9bdd7be4af90f0845c23001a210b81b9e42cf614091b0471fc85c7f2fc7f3f04d21180422874ca174ca8c3700859e0817374212585c85da41038fc171cb423bf8372c22ac23f5fb19c083a45cecd0af4685cadf09b7521b88a35f201175e209b423001b75f0026d0810870e1eb9f6b84ea44dae06f5d84edad7884af80136840b8e57217f627590ba7c1bf0956a108cbc2a5f0064420cd9fa57c009b4205c72d848476d2f80136840b8e06f4f82256e72e908c02f80136a10b8e06f4fab80c6b21704c1b18df6276952dafa70a71bc37c86dc4da843864d69d90be2ff394276611d6e0dbaf80081c95f0084392e2fd8c842e7d526c7a1731948bbb2101b103700118042c02f8017c86810210b9cfb5c2437002f9421cae4cdb3f39f216690ba7c11d3e3ad8365669da42300858017c84084388486f4fa33d0b002f9421c0dc06e6ae9b1e1b8042c02f8017c868102e38fd12ce5392858017c868))) (branch 97 (branch 95 0xe7bb9a56a71a50b001a38bf28b42f95d14f60de9f56a605cb0471fc1b18e3611bafc1b48be5c5fe1e2dee12858017c868e34b5f836aea9719ba85d8dafa57c00be434421c7e8948be5c2a684600456847c42f8bfc7f9285805f00c242042356439a310faf110a2093b06e010b00be01f002350d1085c90dc02f807c008d5085c7334ed21b8042c02f8011aa10b88486f49bdc08de8238060d8cfc0b4a1121b805f00842e6ee95f00f8011a8688438fdfd5a98091b21700cfc0b217cf7095f00f8011a868e04700cd2d7e05abaa5f0023571f85642f92f800d1c66eb4f423e217c7f8e684e7c62f8c08c6182c7ff45df5954ef0dc470eb7e8f76351f0edd8dae3418fe42320be41f201a040b81bd0e3d7a5fba823ad8bf5b1fad8e06e403f48facad5b50f7403887f0fe10bc0478c443d914148ba8513f90dc621631085ccfa5c896e6be97195b2844caf8c5cdc962302d662c19b2c8166a1447ec6b3168efe942034adabecc5d284bbfc9f704842e6e6ee93ef409c42aebe93ef409c2e6ca112be31e607fc0d171c7981fa1f57e06acc5e28487d65085c724369967dc42e596e8bd4214243ea54afe11110a206f459e346f3f4597cf3cc96b7a703d0d171c6d7ad221655c5b21ba84aeba871044db5590d446ccd986cc5fcd189bf61b8c5e6096f8b8e67c27adb652bcc081c08e68690810871789bfa508083f90d57ef608c62 (branch 96 0x1630fbe508cfa43508c6388486f19d0502318858c3ef9735f486a7df28438fc1520590f42318bccd9890f0cafcfe1090dafb11f662bd0dd7567f911b945e66ee972cc613be3284598c350923c440a86d50aabd6911f64506221ba84aeba232c9365e606f5a965fcd91a18a86ea12ba5fc97d2eccfc86ea12baeaca16033f27596f4853acb2063a1bbbba43720e3f18493af20af02cb3c5f21ba10a12bae9522077860fee87facd0f08423181be6aa107df884381b539d57ac8463037c8464108703627aca1640fbf1c0daa157777ac84630fbf10870cf50d9128438bea1706c56b21448d50d50b18be303fc21165ae26d085095d743d60f8ea16ab21086a26e604630f9608988df1c276ea64350df24ef81038b5437a2db114de03fc13a30b9aa15420e7c70b06f30b4e7daac8421130497c5c705958205f83608e7765e20adf4b9aa17fe4210dc6216303fc9f7e73e90dc607f970378deddd21b8c42c607f93efc717d12f642e37983a85136272f01fe17f0c1a8b1aa155ebfa1480d902e20597008a437421425743960a15fb560fee575090850b18be30366159d9ca12be303661599d4c842565703fc6592bc15bc06d440d50aab9a10823e2e86c40888f11c3b40b2cb69a1ba10a12bae972207a8c8578c02ca0baea121a9390d1087023a9485d4a7e81306dfa35a7f46b17f6dca95d0d49c86811a85c053f4ab47873f050 0xbf0501155f1c11d1a0de8d11adb3d727ec87c206f569fb617ed808ed8798bf46823a3450f4b6197ad9176121ba10a12e97621510e429817443f45fb6023b6037a34b6bf660476637acc91ca2858a1a03a011bb10efd8828bb10cdd88fd92bf6484644345b433b002306c6ec06d7421fa1821ba1827fa1857e866af86f8e23e94a6adf773df6cb5e95bf0b25e204440d342a356224597c021601ab8064eea0cb562356fdb56606cc5e6585fcbf7f357a0c1bc0b35781648ab4eac9a86810210b8e04284bbc4674d695de664547bbf4ab658e262257ebcc237a64d834081085c70231cf8ead28231f25efb2d1d114b10a1ad5cb215dab8042171cd728d142bb57001a040842e38fc133f636f6a948d5b210b8d5ece0dece9422573db6026bf799935f86f2a1cf70d171c6af11cc9d7e06a745085c725abce8c102e38106f4a096ae590b2cd5bb57001a210b99b74a5abd8c85d941a210e1a6cd5e33b7378a5ab76ae003473ddd2d5c0068e17350bb7b5ca43470bba85c6d2fc4f4a112be59ee1a2e3840b7a60ce8895b35721a96ac442bb57256397e9335700bdc3442171c6ffa42f8d5f96f4af70d02042171c7e896b601142cfd3a42ee6a174af76afcc612d5c02f742171c42cf3573dbfa4372cd5cb210b921bd8cd5eda5c71ab9e0dcf486f4990890dcb2f75cd534676fb5798cad8bf3153f5cb4464445f2192d588858e5f2)) (branch 99 (branch 98 0xd5c004600345c7064fa08f8d5f96f4f1a422e11800d02042171c7e896d84b578c608b868e7392e045c81aff37f4b572da96ac46ae01085c6ae78373c859e94224372cd5cb040b8e041fc6ee9eee7b868d5c0046010b001b70d1085c6afcddd1bcd5c0046010b001a210e3f449090de9f357a7d1c2118042c006dc345c72de8e5c97b86dc3471fa2460d6add0be2ff250b001b7422387258df1ee85708bb76cd5c0216017c03e00345c73423be30231862b0a0f4d2f53c39fab011905f1c1bd1a6af469f20e077c686880d26eadba01d23c3f808f1587ff1919750a24b5718842e392be3173745bf67eb73f6378ca8efe9421703784edb74a112b9e23257421743abaab5623c4dfd2842e6dba571c083dfc84715cf3034703b43aafc253ccf1b250843abfeeeb632d5c62163034421c4288bc46af459ab12253f4597cf35ecd50345c71f05e2a2405aba10a12e874445fc1703c43ca0b57421425d48888be3fd50b4842d550b181be434d9c86f9421aab56abd5ab13776a8665aaa163034717a86c842e0d9ab5d575f4842858c0df21a3885afc1504706c85c6f6cf5f486f9710b96166ac8fa9f8ac1716ae84284bab28a9a2c1b33645bc578c8bab21b31fc0432ba1b30218c05d424210d98d50345c7363e2c12ead5d085d594850b5fc21780df047f0d5aa1557aed19f18eba8486cc6a8844a121b325abd4a42eb378b20c0b 0x57421425d64c44cf0150340eb1a03f908f2d5f215467502e8eeaf85d1c863a03032206e0823048965f0011800dc0065720a864408c13562216002f752f8015166ac46ae03c2f708bb56e8950ba86010210b8e36113896577c86690c740a86445f2019544f41980081085c7085629d9f1dee1129a6a221b960c171cb65054310c02042171c7e09a420702089ebe583071b97d562a6886e382321921910bd6f08b788f75eed5b86e483700d5171c2c7a42f819f3059d3b2ba1176e7a6a810210b8e084b3f44ad5d244b3f4ea433e4150dcb06658207020ee30e8786e410b812a1e85cc0411302398c9ab8008c0354421c3dfa6afcd6ced383452bdca1e9aa2e39c611a21bd8cd5bb545c70338266adede8d4f56ac408c03545c717eb313750bb397356c862198042c02f806a8840a9f59b574862198042c0354421ce126759efc6113c316a884381bd26d6d8d285805f00843f7f06749ade8d90c57c035471fbfb94113d15f50be38c2f0d9d24e89ad67eadba01c2fc3f824784df1efe88632525aecee1516e59fadd21038104b555f3ccbb068e36b19aa1ea294d3433421104ba1713b9084356ae302318d51c6ac4d7c50b316cd5f2b8d5366d8f089f9fc083f01950caa1557ac0c0cc806e40207020e8ad1462121a9855d4d756cae842858c5f18d533e67590a238d53534530a6aeead90850b18d51c6a8bf85aa52b6c49be13) (branch 100 0x7c1e7c3556ad4b555cd593e283aba848621835442353465858ebab2d51fc0429be37f867321357990b632ba84b54421fc04780cf19654f089e16f09de036a85571aaeaf8fe9cb550c429d4487c008ef4266c1b103700d5c031ea14060d502042171c6b21aa12baed291a5aa863a97c83571c2aec1b906ae40280c02042171c43b06e390b1cbe39f1cd53a2921885219806ae01aa06810382bbd0aaf81bf1abf197f38f486219806a8103885d665facdca121886601ab806a8e04678373cd5cf2e7d325aa852d5c006e00280c020421abf081f2de90a428081c5faccfd126ade5aa85018040e21ebfc0d083a2234dba6ad0fd5b7403b1fc3f85fc21780df081e1998cd22086856a4a1aa12ba4cfda44596b290d5095d7499e0ab0035d5f14f590d5aa8629cec0d2f807c027446f7a6ae08e960dc03570019804eaa70183540d1085c70316aa1a84284aebb8a4690d5aaa729d800c1aa210b8e06639ab8e08c7216397c73e3b7c225b554e53b00d51086af11c19c4727711dd4c96aa18a7219804e1aa068843863f485f037e357e277cf3d2d55380d1087023acc85d665facc9df394253949538710b3c119e0dcf7f21a8629cb57009c0601a210b811f037e357e067c4ef9e7a4356ae0034421c08eb32175997eb33f4483065ebfc94e5ab804e1088341ab554e4370018354421711f44a6913450ea5693b5a1ab6e80763f87f0b (0xf842f011e1abe033c6fff5652d5421425753b8960ce259abc4b7a1865a9dad5435085095d4bfdf1b890ba1086ad55380c034081085c47d896ba10b550d108713aadfab56a1b508aa5f87ac1c0d5aaa7010211e931250c5aa86a10a12eb03c6af8d6ab21ab550a50c4e0286a81a2e38c94316aa10a12baeff105aa8528627014068b885f037e357e377e21fc90a50c4e0288941a85286270d50205c70200749fa22f45ae95b43b53756df826a81d80a1e862d542142575d08195545ab56a1b542aed0ff05835431380a02043ea5357a941bd4a08ea521752b543cc950f42d0c5aa84284ba10eaf8677284842922189c0501835408108710d4e58ab550d451a84aef241d284a4886270140601038878e4ec73571c1b8e08c7216397c7210b8d4d64684e9974bfa89a1fa8fba02981e17f085e1a3e037c357c277843f09f8c5dd5f10fe575090b124431380a0306a81a040842e2cb1d4e5aeb550d42142575dda0fa575094910c4e0280c1aa0408422d90f0c46b3570c1b8608c321619f0caeb6f48ba83a5bd256b4b50352b41d09dd008b787f085e023c06f86af848f097e03bc6af836ad90f02c431380a0306a81a210b892a1acf4316aa1a84284bae29ac4d366885d46d23eb3b597a9ba0ebbabfd17baf708b86dd853d8d466d05650d7428d1500d21eb0f4ddac1d4cd0ad4ed49d0bd5740 <<< 112))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2757545123b1b2b05baf1b28221cadac5aabaeaa2a1e4e5029a7a8a6130a0ca4a30b4ba20908a00f9f0314059d46079c9b049e9aa199985c9758964f1f95564c9493a592524d1d9025218f8e918da98c532c208a5d892659552b248687858884835e8b828117, 0x5020486850301078306828481, 0xc0d0b8c0a8b098a060789088887038600058584020483828101, 0xe0d0f000c8d8e8c0b8b8a0a890988088707860685058404018303028281, 0x605020103850484078386820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 65 (branch 32 (branch 16 (branch 8 (branch 4 (branch 2 (branch 1 0xf4fa206a836a1276ee85f686ca1d8bd86910c6ec78a2677d73ed15e22fe8cf68d69eb387cf7ed1da23fd794836761c7efed236774969ffcf9c7fd79cf0f3ef67749b22e892894e7d782573ffd7cff871e1c312dcfafce75cebce1c7f4bcf7f3debea9865bb3aff3ef9e782671fffe3f3826ac4df139a7da7627acf13feb646bdfd7141950c5174a3673bdfd549674c52b298b3cd9feff45059cd9eeaf209d8a9599ec14cc9db453e75c15139d591ad8a9caab4558477b5633beb4b35ebbe89e67ad13f9fbe9cfdf456ffa2bac82f59cebc83facfaf8a604ec6cadb2af98b0cc0bd69676eced599aff209f80bf451f209e812ac8d6b872b1c21feb1c593235c7e679f5e3f3e7486d591af901f417df517be111b4e9b3e594a86d696621d8fcf967bbb8857cb3dddf3cc2ab95a4b67085591ae1c7ee0d567eb14f871f9c7ffe25712a825599ae8b5b16dc5be3f3ebe2e31f9f5faae7fe2ebdf315af8bb19ec6cd7738c56bc5e7be7daf46bbc83f56cf4bee2fe8030e78c0fbcfb8e5456bc5b0fd46aa315d17228d8b58bb16ef38f15bf38af6000bf735efcc5c7f5febc8e57d57acdd85fbfc7880f9f388133feb050337eac4e640e0259919ee2ebdfd416030b62b01f0f3ca17bc060df481ec42194b0d5ac4ad04e21415ea599eaa1ea295c157417c0c81a37d9d8bc19b61faea60756b607e143f61aedec210bde47ed421f1110 0xb4a17f237d7ae070ef243b2bec6cefaf304bca0fd779b22d547568103683bd8d9db7989e1eef3dfc865905dde2b47b852bdfbc570f70ed7ba33b3c6ced91758bfb39b29514aa1ab04c57b1ff5f3e7ba0ee83aa16a81ad8b6c05198a769942f79e0ad7d45bcf3e0ba0e893af063bf94b579a17c7e5275e0a25aa95ad82e2ae0b665edda6194f512acc7798994a77bfc551769f781895eefefe0b77f0640ec86f58a919bf58273007c7d8d23bd263bc8b5994b60958b74bf262bf181db5686d1d4f2376efdfdf2bc6bf5118ca550d581e93ef2c93dd116efdfdd3574d553354c57009649c680a7bf7ec07ba6a9e782880ae0020d9110e2a763fa65ac396f688653d77ed2bea9766eddaf7b0942590debc0566fd7aa7006de628992ecc63c7be605646d81ab14693eee30fba22b883b21613d830f94ad2b9b259b1b7d84b224b2219f120c6f42f645db28719b7bb25f994b789164b606dbbd25521663766c97ef15cdb61ed8967b8e5291cc953918f1cb759b6be5b2c219107911d9035ed1ac5f494b32d6fa183ac8fb44708d99db651e01666edda5d236a4e33d64bd990a37766c97e18fd94884d9156964b832c96e65abf4f07d901466faac97e18fcdb6ed1cd561bd880796bb73dda6c3b9135900b236b48a672c82b32debe8b0bb232ccb51a7b368b02e443e401c8ca646772522595b0fd998b316d48607d889d82db190d9c8) (branch 3 0x4582ac96f1504c885c899c8c6c8cde46ac8c57e8664ec35665ecc7b7d0ecd6c67f601ec426cfd99c881c898c888c8dd91a72319e589664720a6415c80d91bf2366468c8c5c9d21677436887888c1139e3c38f9c3ce188af39d73af3871fd17119de6bea8d6aecebffbe79e08ec7fff823ec487123a624bdf893f5b1ab94a4e895647bdfd52d12ed18b3cd91eff44c59cd92eaf2cb76297c132c7b689aceb826e73ab1ab627329dd13ccdf44fe1f7efa28192b31ab1279fbe7efa287fd1456598eb39d7966bd67670f899c6d36ca8e62933653d6967eadd5fa9629996fcca7e965bd32d56356b862572a7c7e7ce9f7f39e6cc5406ac6ad2a31f9f3dc1abe7be79b3b58a906ab335635597afd35e417d4f79c34a66bb77f7f7642b1198416ba29ac5578abc7cf38fcfaf15679e2b7df309af8ae0cec78f0d78aff7cfb5806f79ad9c1638f8b2a59e1cf1f9f70fa84d78aa12a86d42eba2b015b14d15c15de71e2abe715876b38b4a86f79a5ae716dfd7faf21f5f558321615eff1e2b7f3e715c32feb04c321eac48e57317566433b8adf7f55dc5e0562b17b879e46fbc5e00fa17ec57cd160db5889a5fe200cefa9a8ed416b827a80780500c3bb3b15e196c3f56cc04ad6c05c23bd86befdaf86fbc89da969f0606b48dfe41faf553c887217b2b1c6cffaf3013c8cfaef3642aa84ad2e806821d8d9fb798a011ef3dfc805863bb 0xc5088f02d7bf78a211e10af7417678d9fb206b16567368a82d472b01c27b1ff5f3e7b8cdc66a37517ad8aac021b69da386fbcf35f509f3cf81433443d7817dfca26bcd0563f287af0211354456c0a097055365bb46b47a8896def3ed1cd9ddfe1881b4fbc0244777f7f027bf81acad873d6296643d6091c17b8fb0e427a467790ab345b044c55a2b9195f85885ab41e84a790eb77efef957c0568a8e560821fbcb15ee3d6efdfdd1d747551b5465705fb5ecc62d4f7efda33ba3a9e78b76bae08c66720f38a69aac1f6f68b68f5dfb44faac190b76bfec206ac39ebc5db21ebd522c5fde72bd04b035bdfd54b8d8bf9a2b14e2dddc2df743d715b846c0b7ca2295cd8b9b183e44364167c540ad9036caa432deec5fcd16f112c5d8036ef4a242d823b362fef15a23b112f71ea52c98b4e42fc72235f2ca6419c88fc818f69545d83edf5681584ed146c5e67ed9503276642dda45076a4a32564559a28cff66c5fc17fb289672c80b4b17802c89e642bf4981d812cc9f558bf852c056ed0c1db1ade5096e7b8864476406c8c5690cc8d862cc87afa319eb20acc8518bd9b31907720e6401c8c964a48b4d84acdb60cb52299ad83fb02b6346ce59bb33b644f8ab2d906f22372046464f235e4697e8963d836cd966ab7d10dfb197d8caec1ad9fb76417c88cc887c8cfe462e463bcb1b202e409c8cce407c8ca6464323464c50d3)) (branch 6 (branch 5 0x673a43d223fab1dfa23e89fda1e58d918f930ce9ce90f488feac77e88fa27f6879636463e4d387c43cefdd11a73a44d22bfab4bf457d17fb53cb1d68c8d3918bd8e21b74467489a457f5697e8afa2ff6a7963ad191a72639ce911489fead0fd13f457ed2f2c7c8d1930c4467489a457f5697e8afa2ff6a7968c8d3930fbf79633a226cd7e8afa2ff6a796364685a7231bbcce7489a457f5697e8afa2ff6a7968c8d393cc44b19d115673a45d233fab5bf467d1bfb63cb1b234ad591af26e87cf44559b117874464e08dcf6fd1deb6deefb23baf5dd1fd243a48e36e7c496527efe253bd25592ecfc4b77a4be7cb2d5f2d8b6adcb2af696897ca63b4cd269ba8c9d197ece25198afd36ccf5596b769ce79eed8b6acdb49c663d7d3acc519becdb16e594c8cd64a46b2d6a4ab27b3fab72c964667233991947e93fa53f6d597c8cde464de5b9647232b91b3232593746cec8ee91f8fc496527efe253bd2573f12dde92f9f2cb57cb6acabda5a25f298ed3349a64e8cbf67128cc57e9b667aacb5bb4e73cf76e59b6938cc7afa7598a337d9b6aca6466b2523996b525593d9fd592c8cce46732328fd27f4a7edcb2f919bc8c9bcb239195c8db9192c9e23a7aec8fcdb9a47d24bfab22fd25f49fec93cb76464727f3effcf56d7df6d7ccb6bce28e9e91fd24ba49e094cd915936925495feaca3f4afd2dfb72c92cabcb26b239194 0xc9d67747efc12587bd24fe94cdb9645a47d24bfab2791917e92fa53f64b2326f2dd9191c9867af48fce925493feac93f49fd29fb72c9bcb239192c959ebd79ebb7ae188fdd25824f14a7b4ae7d76f9ff7f9dd2d8fcf9e92fbf6e72c9732bdcb24b2ad26226595ee6935c4dfafe9c62422b2caf335dcb2ab32fd35136caf337df4e713bfcb23cc9732dcce7322b24b2cb36f32caf331566aacaacbe4667276929dbba5f9c130d9d565965dfa5fe99fd987965d65b26ff38fcffb625f3a4c44cf349ae26fd7f4e312115966bb9665fa6a26d9befa7389dfe59ce66de6598ab35565f233391bbbc4c4ee99cd98693549bfeacc2cd3f4cfd37fb34f2cce4663252667ce535cb32ef9e6799661afff4cf2cc64a4ccf5ebbe5925917d794d72c9e465f2332c4d749bc32c8bccf59dec93ce39dfce39eac93bf964f267e67ab22f7e597c9d679cfbcf3de7af5649ebccb24f2c9e4f5f5dbfced6d5955915986b3b77f32c8bcb31de676b6acabefcb2b93bc49b6acaac8bcb2b92bdf39655645e595c8c8e4ac4a36acaac8acc3cb2b93a496ff3c4b6ff36262744cf5dd39a7aec9d627689eefe59b59c7b4fc506543da8a94601d9c5200d7ea502eab3f6ed4dcf3dd98415a53337401f5f53b37401a02f66cdace20992944cfda94007b3fab36b38816406c8cfbf507d47fb30b36806405c804f2ce2cf6401c8cfe46bed133139d27f1e3) (branch 7 0xf141950fbf8a2ef4a3cfc5277a52e7c8257cb3c81bda922972a6ed4f4a801a02f671440d5faa41faa096ed55cf3dc25a5533d406fdf55b3d406a04f66cf20590232528c12d4a501d9fd59e403203e40ac808fd43f517ecf20b9027200bcb3f900f2016400c9e2827a50eca2c547980204d286947fd405027ea3fa93f03790140320164fe7dfea19eb8d9f6be28a7ab3ef3e28267451e3e9498a976e6048234a6a53ff502411067ea3fa9ff03419e41105c80593aceea3dd499d29694dfd415fa9bea7fc0903419e413202e4c73a73a51d293fa81bf527d4bf823c816403c9b673a51d293fa81bf527d4bf823c816403c94a39eb8a939036799ce79ebbe409afff52720793aef8a48a5c54de29e951a2a7bf9f3bfcf7dfdfce610d2aa2ac23b9a5673ebfab58908ed5d505421fffac85f7216ff219dff3590bee42dfe433bfe59fef350742dfffafffff21bc1af3211c1550de08427206b4aa9db8aafa8239560464e42904c816c55ede67acef0477f3e6745282bdf90441b267de79ef3d7af5e679ebbff9dbb59f421096b3b425e7ace9087909ef33a59f7df9ef3a59f421e679af7cfbced67d087908c805def147b59f421e6b14bb59f4210979ebbfbe2a69d94fefd2a41bb75575b382b190c9983216d24695bfd4250c7eadfabbf084250d790642d64320664d33d247a53f7a54fd599d2b695dfd42f206bf567d5dfb20832 0x119035e433205e4b33d7a48e74a7a54ff5087ea9fab3f6410b7906c81192b3d79ebb7ab2b6c123367a4b6dce94f4a9fea10fd53f567ecaa16f20d902326f9e92dd29f3a54d2b3fa85bf567d5bfb2a83218f211902f2699ce92d4a7fea0cfd4ff54fe10f2cae406c912d3d7df99c14fd7454d9eb67c564fb56e55db77e7d2bc33ba5806768b109c9d70e109c98f1553399330f4410969654b3fea1e84a24fd67f5a7e1c88226f21887a1288e412c80bda2aa7a56d8afdb98634b2a59ff50c439127eb3fad3f13790c43911c82592ccf4adcc31a57d2cbfa88bf597d67f893c8621d904724f4adc39c8677218d2be2c833b9a59f169ebfad58908ac89f7224fd6716829df5af16dfc8af0a3cc86708d44ea18876412c9667a56e618d2be965fd431117eb2facff12790c43b208e4c76673a56d2bffa873f57fd65f88bc86640ec9862b73a57d2cbfa88bf597d67f893c876411c935ff9b33d2bfa5974b3cc45a5a52d7fa8a3f5afd6df872248abc88a279053236f7588ec55f1653bf759e8b4652d989226d256969fd449137eb4fad7f147912594c827937c805b301b5256943fd401fa87ea2fc05e594c80193f9f79e714acedc14398034a1a517f5017ea2facff127900c803937cf5ce9434a2fea02fd45f59fe24f20190072699ce9434a2fea02fd45f59fe24f201900727f3a70c50e74a2a59ff5127eb3fad3f137901c8259))) (branch 12 (branch 10 (branch 9 0x228bafafde7159e7877d7acf3225c24c5a6cb5f7cf7fbe1f71243b849f6b3afeca77228893d7159d9c20d93df7d9ed4f3985bb2d589ccedb4d9c53db443278b19a84e41459d441fa7beb6fc2f20abc85e414441677205f689e9da16e2b1b382db310696217aa96e13b3fa84e415459fadbeb7fc2f20b3c85e410c82b92cc58ecb60b73a5bf9ce970173dd4b909d9fd42720b230fd6ff5cfe179061e42f20be416c9e6ce3ac85bb71f3e679b3216f8b7c7e2e331645da5cd2ebfa84e416465faebebbfc69e42f20b22e8c6419c8ddd8642df16f9d2e2973fd42720b230fd73f5d7e32f217905917c83192b3bf9eb3cf8b78b8da16ecb96277aec5d35f660f6cc65a5405c3a97613b3fa84e4184651a7eaafaebf0bc832f217906107c81392951216e555e72b9dbc84a30f590b73e674d9e67390f451e45326d9e678aadbd41daffd425faa3907c94a89f5ef9d3d77b22b2e82a16833ebd3b5bf26520ce40396632076416c8dee8909f5eddacba0cf692dbebe598c8c8b8e7ab2e82bd79663267124cbb67cf32cf5598c9de764fb2eb2e833cb319191ecece3b3e6ccedebcf6929e7de76f2c8f02b624a7d7b679dbe2aa7a82a16f5e62c399ef20af213c16e2aa9d96acbacba16f70bee598c81d936c85acd64e677c85a0cf21d9339675e74f9cfccb2e82a0cfaf966320b64df20cf2dfd66597796632673cf79dacba0a85b8f96 0x6326d65db32cbbcb31903ec16e73cb20b28f21d92799651e70cf123cfbe39e7af7cf0edd39cff2d6b2e82a168320ed59cc80fda65ad0641da4ab3f6e5946ccb5a0cf5e7de5ade65ad0679e6cc4ab5acbbefcf89996b5977df9c605eab673ef2d6b2ef217ccc7798996b5977996b626dad65d05693b670f2cbe4671f32d6b2e82a16fbf217937c82a16f5e74c4eb5a16f3de281ad65d0542d06790bc95ef9f796b59742d067965f205e406c803d665ad067906c8ddd865ade7de5ad65d0b419e597c81792b146d6b2e82a168320ef2cbe40bc9be4150779f32d683bcf498f365b6d9893b23b0ecb0d3677e9dd678f4e1637ab97336aeacfbefd3e2ef7e9f7f6bc8bddf86bcd9ffa5f6fb3ff91b77f7cf0e8bc196c5fc00f38f101e71c02e6bdf9f81c0419e919eafa82a0bbfc78fc06f3883e011604c0acf9c3eb81680c560661e781a8aef0390dd8878fdac10ae2233547547ab809509f0520ae760b7380bfc631c19ad6c1ac28eec35b43fb1b1da237bca06d439f1d83c33c8dfc98f5eb1dfd06539d91f1da63f3083ca27d77843650154cd68053dd8fcc22f3dfc8cfa44f778463d5efde1227abdd29d98cfac6a1b24eb09467ace147d47aa8bafc4101de53bebbf7f7efef5a1e41d911580833d8d3b5b07b026ec9d1bde78515f529f3cf85480a296bc2bee334f2a9af34558fca96bc2654d5515b0a93ae03d0b14ddcf309) (branch 11 0xd4fdeff2849da7de0a2a3bbfbf853dfc2d45fac43111eb009c0bb1c2f55778568c7bf756f77472adec037f4b53b8cf84f7856755595a0f19a2669e52b6efdfdf22c33ebc1746555b581aa5ef3ff7efee8eba3aaaaaab2b80d709bb2bc685a701bba3a9caaab8180ea99711a19a212d0154bdd937a98a22dd84c3242f77455bba3bc7f01877b18dbe734c59335f85a82cada7bc19555712119507b3caa295cf18ca8fc8a07c0419a20ac93b640c66897b7ba96de0828edde8506689cb20bb3f06065526c54bdd114a09cc6f37233e1115f2328ea80c88cc8977b0119a29ecb0b7c2537681aa1b64615f4ec713f6a1d19a2a688fa25fb31bfd910495a545654f26ebf1357d139d51bfc8cb76bc1952bb131b394b5b919f1dc651d53d911d9115906da5e226c9bf5f0a4a593741becc651d535910b912791259297c81b29ac88b50124362a547ece523654f8a8ca8dc8aec882c89cc889c8817e043f655d9096f8021f622f62bdfd0d91599163912f906f20fbc8ca3d913b9133910791019077220725aba9dd79a2fa2ff000cf1e1c7ce1e70c01f39d73af3871fc0a01f79afa82207b3affef9e7802e3fffc01ac07e0469813efc0af58ed72173a06223bdfd436070feecf34477fa07d9cd13d5e51bd88760203d6d0473ae02539d476b609e453415497416c3efdf41744d876b02b3f7cfdf418ff419b28feb39d7948e6cece1f0 0x431a02d91a98379a2ff694b550b5f8e41d46e645e6946fe46d476b5c303323d8fcf9d3efe73cd1f54c5476b43f8fcf9ee9daf9ef9e694ac204ed52151daa3abf11f29cfd3de70d0ea0addfdfdd0f580785395d076c21f08b1f3ce3f3ebc48fcf093df35057c2551f63c786bc26f7cfb2752779ad9c0a31f0a68ab0e78fcfba9aaa0af0855355255455d08d38d83b09543de71e245ce24fd9542baa93bcd16670b7faff5e54d5f52743d959dfe3c4bbcf9c4bd1dfb00f43feb0232610c6cca8fb849efea650cd4316b0d30f3cacbbc334c7e577626a3f6525ac00a36c4dd29fa6ab4aa72b80ad1c70e61d297b3b099476c3f2498775ad8798569d86befd9aacbbcaaad457f3d4eda565065d66f51e953f2f3b2518d2dfbcc3bf2b0fdde6ca86abbad18a628a7ec696b7982ea8ef3dfca5ecafeef06151c9caf7ef06551ca7af75cf678d2d65c5614d9cc7ea9caaceb0f941d8ffaf9f3dd61758556555756c21c0fd094ec1565de79afab01e79f18158517d5e305dfc9015e6981c7e57d5e1f90155fd6c60540e04283b76083f9a00213bcfb0541f77fb06b8b4fbc395ff77f7f180efe3088cb2cf3621a87cd80460698fb615779883ef2a1b0fdb00084440f1075fb04a7b569865dd3ca96ddfbfbe49a1e0fd56758c3afbbc8dbdd6b6efdfdc85b90b5212a41d7036416cc6ada7bf7ec0fb90b4f3c2e415700348645ab888a06c)) (branch 14 (branch 13 0xa6b7b021fb77ec03d49d0febb36ecfd63659e6f0c90febd4206f379c9a26ec9db7bfa8e631bcc3f583cadeeea27dd7d5c4b93fb144f95fd2b98dc1b1a7b22f722b5f07d5965c7ac9028edee37987ede000dec4c5bbd0caf2c9fecc6f37848a8d8403dd6b4a291ba72a2f1caa2be51791619086c8a37b0c20bd29bd7c91336555a0d0df25ad91745590f6ec21756a0b44d881b0fd12dd98de65141b20093b2ded237c97b101c87afc293564dd915d51bccabb266ddaf14bb104f2bbb73dd4f9085c89dc836d2f111657d90f9be0695b2e6c87a0df668fc8b4c8b3c898c889c941080b2a6c84f4a3f540291d8b6d8a1d83fb394959296203c551b91659084c89fc88ac882c8807e003d6525907e903ebebf436c476c466c58ecfd0b915d9083c8bec896c8379079e477227322832243227b222f221f20fe4c57917c116ce9534bffea3cfd7ff00fc7de42320f64c15317ecbdb3a00a01fea807e03f02fd02f23f9101937d96af5e22e006e02cbe4dc0b4e680680e813faa0141bf01f827e837940a82c880c837d8e2f3701ce80a80ffaa09f81fc13f41bca0140e44164c739d00d017f540bf02f81fe8279406440e4dc070d9d3870c02ce80e813faa0df827c17f423ca0b220f234faef115b81b53a0259aa09f81fc17f423cb56441a82c8d5de601b53a0259ce81681bfaa15f837c1ff433cb56441a84c885c90133a0580dcd03 0xf023d7fb1211413287ee50cfc1d8767c23815fca2790ef3285aa23909910d918deb443cda0b87706dc1f0f99c422d09e82ad0bf7c686514f81990df7f03bbd07a33b3f043bd08e7ca42be508a154328a51ef621047225d89d0a21288da247b381c92afc5527d5485bb16e79ee8552ad0b24bd7c5d2544af668450aa194528ec894c940c90b507a3767f5422865199127912d911cfc17e1bfa4722572231e50ca2945e447e442e44264dc1671f80d907f7f02fbd0667e06f7a0ecf946d7ca31ec3607643fb10a1145511dd9c0b47d7e2490eaa36dd89f3cf74934268ffdf1447d125d9a2f22472506236d41c8ad9fd50d91219127911afc1fe17fa3b224b2229e50b91199117910d93e0d3ef6f9b75b6c4fd59f7942be034da0fec2f0ee1886ec01d09d9a2fb345a86683683bfaa2d46bf0ef87fe8a51cf28b50ca3322372407e82f7e728aee514d05c0d1986507703fd7fb121142128eee51afc398767c3f823fca4391cf328caa3f915911b9205dbc3bf70dce79a0e81e330ca10e08faff6242284a521dca3df8830ecf88f04ff9497241e6519c8eaa47918a37223f2621b36f0ee1d9a35a0fa10fea8f7e21f11fd20f28d51d911f92077b0f9c88508e44b1a43b9948f245fe6de148b5c759c3ca37ab04522f3d894dbdc4ede02884e45e4f39d524a4df867c4ff493ca4d45e4819b89e1ce8520a8cc3285b82febfd8908a18) (branch 15 0x94b772957e2cc3b3e2fc19fe531c967994a552fc93c895c9bfce3f3fa17bc1482bb8b6742f431fd52aa5df8b7c63f4bbca5b2257250b4f9c7917f3e0c729652eef9f38f9c8bcf3f189df8d2af833ce3cd31d0652af295eaca55e6b2966739b7bf717c693e4aa97686a6ddb42a917b1bcd0bdec72da47935dca4f22694db0737da3b8522efe67ccdb48bdd1d93949e4b73ce7de52ca3f273de50aa5f27390f9b68c7821ca3dc73cfc4277e142a91532d535939e677d7ce78eb3cdb4cf799de8579e7bc14de85522f35ef9f79dc5d0aa454ca95c9ca5948e446f7bb35eab03b7a1548a9979aca31473328c7394633eb9ebbf0a1548a9951eef9ea85532cdb47f779ebbd0aa65f781bbd0aff03f7a154cb6084ee25d7716efe71e82f68c75eba74a2726e1588da5df29ae4bf7948a9552ea25ec7a0fe483b21a224ad13fd9c235057e48a1eaa7add92f3cf748a97548d09283d7c9541448f6697547928853d6a1f516cfea9552ea8722932279f8ffc8bf4aa9fc891c8a1794ba8953b9141913d918dda05412c45bde0f79f07f24154ff63f083243efe1177a23cfc24ef44b9f2a4af94f2a37b1f849925ec9a89d434527670894b5f9429baaa3b7653cf3dd50d14a97f7ca94b454766a2c8a7c9446a3b51228767f54aaa0c8a6c8a9c8a37e43f22fd2aa9322a32285e53f913d9145914193e3f36f84129fe99f7aca79d07e7720b4 0x87af94faa07b22847924ec9689b384ea4afca2aa2b7653cf3dd50d14a93d7ca949454766a7c944aa2b511a9b67f54faa5c8a9c8a27e41f23fd4791519144f2a05439149913f937cf64136f721b48b7d540fc87e47fa89e54193e433c23cd45d5999503f219b69f78472a2eef29f799acca7d503e11cda49d772551f624da77e84fbd49d9a95533451453fd546a95543f29f957ea979522a554ca9f22a32425b78d8d8b7e73cd13427198651470a7d7fb12114552a8ee54efca18767ca7857fcaab950f32c6dca6aaa798d0252e453e4b73893624fa1468539d15515ff552aa7554fc9be51fa9de54caa154e452e4c49a74ee4f9d14514ff5543f29f957ea979532a7c8a8c94513a77e4a795430a7d95678f99c95cfbf32a77d967ea5ee556c2cc96cc2ec4bfcd5536c95430e7c31a32866c6847669a77eff3e6b93586d9aa5a37870b1e198651970e7d7fb12114752aee59f2e3b9572b3562fcbd8767ccb873fcae3962f32a9e5bd573ca956d915d9217da65ebd3d74e3c4df7ac795ae4e27954e4a2ae1caab67b2baef53e45a645cf2a7b9915f4adaadf955cb655b916eaa9fada7aee5489edea255eaddaef5c64e799d35f3bebe6176f9dea277f2aeef32a279e7bca89583cd7be7de79512b356ead3272b3c8a7ef7663d5266146f512b256ef34613bd4aadd9c7e654ae73bd4acfa934ee6289ed2a256aaa91565448af779)))) (branch 24 (branch 20 (branch 18 (branch 17 0xb6a2554fbcdb513fc33b6a2554e0573a1a59b696c96f7174be4b29ac9391baf0d7bacd4b346df385af669a686e8e7faacd4b2b7c8b87e71f39fd66ad722e1e52cad14d645be447f58370d2d35ebd7cad1ecda1c64e7b3aa3bce1e2e6bf3daadedd9f73cf75a2bd68f973ebe7eb9a2f7b35e64a3a5bda8e177b3faad15d645f645bbf38f9dfeb4571917b9174f2b5c8b9c8b7c9d9acda6dbfc38b79d56aaddf9b7ce3f5bbcad727cda78719adfab332b57e6d36f7ad1e1c66b7eece26dad1e66b32b456af66b3b9ca8f279f0933ceb55c2a37e49f39fd70f2a3c90933a39874330ca3be1e7aff624228f6577dcae9f9db0ecf9e70fbf95ef2ede657355e72e322eb25b9f28fc59e7473475fd572fcebe77fae9e571917393e733c3acd73d59995c3f399e7cad1e1d66b9e9deb479b73a74f3de77ad1e6b3be77ccda75ebb3d74d9f2b4570f877369e6fdcf7ae7b9f5bc297d99aabd687fef8b0097c960c31bb06051fd9a5fb35e2bd57e900d1eaf694c12f5feabb57aafd205fb05f60ff5eabe482795dabd57e900af321039343c9c4f713e4e6cb768ef54ce4cd7ad1fd301fd578af54e2bf7ec07d81fc80795e2bd538afb22ff241db699c99cf347b0f8661947fc603d7fb12114c0caffb95f3f3f61d9f6038c17f240f2fde657b5203979917d9313db0fa71da7e99c99d3014c0ff5201fb03f60bf205e57caff2101930ce34 0xce4ce8fe980feabf7ec07d81fc80795f645fe4fe6da67256cd6c3f9dd805e7627aafd82b9335fabc68c2981fea403f607ec17ebf481795fabc598b2bf2101930cef15c99d185301fd57efd80fb03f900f2cc595f917f9314ccdbc3930ae6af6980a607fa900fd81fb05f902f2af57f9080c9bff9d3a66da83267443461fd55efcc3ec07ebf79506457e4b32a1b67443445fd542fc8be61fabde54191439210fa915bf7c0c3dece68fef7cb018b0335deafee6480e201fe7aefb6bbec2403eecc763ac60b7efdfce99e5316507560cf2403cf6c0cdac1ce3df9efeaba6d613ae3ff3b585eb8b0cbfb78c025b225f26147f6786abbc841a42abf7e31f61bf5d6420d215e48248357ea5f22ebb4189f180b7d574e76b0dd73a61e988feabbc842a43bf61bec47ebac843bcafd21b210b923016d74ce74c3461c66194c47189f5fec48453152bba911dcaef210efd8861d9f6278c5ff2baa915cbac8443cc90d5227885c843e4b336b0cba6d61c85f59d30d4c47f55de421921dfb11f627f5d64219221e485c843e48c32e9b587ceb9e74c4462466194c5718bf5fec48453192437115dc90c912fd8761d9f62b8c5ff2457112f3244548be21f210d93cd9c736f3b33961edae9b588ebd7ce2c4f9c18a5e64deb6c9990e912d1b90f4a62c877faaef210e914fd8bfb19f90e916f243243a44ab6c8456442f6195d369bdb58e4ce8ca) (branch 19 0x987feab64867ec3fd88fc87795b2b1c8436495d369963c9badad9d1bc61c66194bae311ebfd8908a62a563c43f72b1465fae98767d88e317fc915c43bccac7886a913cb156d906726110f5e6b3bf7f386574dab1ebe2e97193310465a32a37fea20ad9f9bfce7f5d645c3c88232ac722db2759ce9634bafea32fd75f32fd62f2219067228bbc58c5d5b5d369975ce8df3a3958d298758bfd5779162ad9219f9bfcf3f5d6458abb7958ab8c8b6c9d673a32a37feab67e6ff39fd70f2b1c8b6c811da2a6574ad6d9d1951b7f55bd96afcdbe6ffad9e563916b9085b7cca6c36cd6bd59b32b168ca7d7e73c9b79f0df95aab661b5bd2c6c4bdc9ccdb9cf4f36679eb3cd99d3e71f2c6e545b3920de614ae9c9bf2b17e71cac5aac7ab59e61cadfbf9e56efa9c4dbcd74dbb0f18dd8d62ae19497aeba71e736f4ac59c7e562aa3bf9b76d62d09cda73bd54ef553d51eaa95d2403d9f2ebacaeabed84f5901cbdee5139135904322f520dd1849b586ea8f4806d61faa1727289c84338b0f28f554f289c89ac9e66d6211eaa9b3ca27226b210dd9d9c767cd8c3cac122142e4e7bcf386552f3ef3cfae4846da1725b21bac069f5f5552acc9ca6b22b2de154aa9e5359216f33de6d31553ca6b22a7b0cdb5cbca6b24f3ef36f9f33ebde8f554900f654afc9ca27226b208648748f6de150e4e653b544e4d3368f23d201e4432217b39e 0x73ef36d76abf273de51eaa95d2b6c9ca27226b24a79661ed639a7f279cf944e4107e1532c651eaa95d2402926a87c896c8bdc9ca9adccefb7871a4ba0431947a402926bcdb20f228adcd82f3bd8ca3d5d3ec6fba8b2728fc89a533d8651ea8b2728fc9ef28f79947bca3f261834c651eaa9f7dea2c9ca3f276372c651eaa95d3ca3f22ebbcb25ebde7ab1947bca6bbba4fd570f989352aa2c980a4ef47aaa48056993947e4556420322bbbde51eaa9e51f93c1b9eac651eae9f754e4e77e995d3ca1ed2be7bcb1947aba48079af7cfbcb1947aaa574900a4958e4e51f9080c8a0ed32ba480563939b30811e900f3eecffaac5031947aaa574900a49e51f9155937ce995d29279f328f524f287b5995e3594229e5984419842846112114f220e39423e6508b30ce71628453cb30fae58ca3d552ba480524a2544f4aa9493132c6574a4944b8658ca3d5d240289457b1c5b31947a89739633ee8cf5de58caa95d2926524cb19f79632aa574ff0358ca3d552ba524ccb19d0426e1ff3811efc2a2ecedefdc8eb6f3d89b0f5bbebee9ed89e7bfbe1bbf27b4abd69eec69e54af856a5a64c3dfc32ef46aafecfc3752bde8f33e5775f29e54aad9ecde1e64f7b3ea3f4f516345e7670c97b5fb0abeeaaeeddb0fcf3dd4a90cd30ebdf5f6257b421bb34f2a55699084c946abbb51e2c767f54f2afc8bec844645dbf30f997ebcc84364)) (branch 22 (branch 21 0x58bca7952aaac8b6c8b4c8afc96934dc57bf083e4c0c313286bd9bfa9e767bd9f787feac2c61f358d7ec4fbd3158b17e6b9e3229f18bcb19eeb6b786fde98d22fb3f18eeebca51ee7caf2be554b7d88d7b3d5dda1e658e212ddb0b4c7aaa8b6a11bd9c37212bf6415f423baabbb766044ece79eec8d888c8af68c084f5f62484a2bfb355213621b2119908fc94c2aeed478b6d9cd554917908ec844645dbf375a5be6abed9faf7211b915f9168f2b1c845645e6421322db25ddf8f0b7dbce3646c0f04ded56b91720f931f892c987bf865de8d73f0dfbd1e67caeebe5becb67b48437c9e767b47cb1a2efb3864bcafcfd7bd55b5bb6179e7b908d30abcf5f61d794213b309b2d322fb252a96d6a3558ecfeaafc8bdc843645a3f30f997ebbc8426458bcb2391bf204e457e4f12139d24a955fd425faabe61fabde591c813931ce7492a557f5097eaaf987eaf79647204e4ef35fa4beaafc25e591c8dfdb7cf99ce921492feac8bf497d55f84bcb7e464727690907c97704935755917eaaf987eaf7964509c8076a494f9caab909670f9e6739e65917c4957faffff2c8b4929badef6aacf9096799ef3cc5573fc83e46f5916ac8f4b7bcd62a1bd645e679bb289c9490dff496015898432ecd7d4dfb3cecf7c3ef53f8c2e6afafd87f7a627162bcd73c644be315962fdd696f0d7bd31845767e31bdd774a3ccf95dd7ca5acde91 0x8f62eb6b437c9e2fadd9fd31ab4a2efb386abeafd8e44d08ceaadadd85111b39e7ba4ecde90d9112d2417debe14bea37f669ab109908bc846e4a145b5a86d69b39a915908cc889c89a7e14b1b7c6d7bb3f6455e645de46fc89a7957e4227225b224f2227276909ebb6bf497c2bf44bcb2391476dbe77efacf5e76cf3596f799e677484dc92445ba09f3779c6c8be056453dfc17ef4379f849de8c33e55f5f2c8aa37b2444521864cbb35a374b5163d9c175a57e78b6eaabedd9ea21e79ee88578d1ead3d7cf96945e766c8a9ac8bbc9436afb51825b673549e45b645ee457bf144453e2e887f442b1c8bcc8967964544289c8a3c89ac893c98a4a6e09b42b614e85f6e688686e893faa8df927cc3f4b2af7944289526a6b228f26d9b42bada296ede742f437fd534fc6fe49fa8de512a4d4b644d64eb6fd73d7addbb9dc156f6f829370bdbb788ddc49b1825bb34b29a685e86ffaa69f8dfccbf58bcabd4b644d64647b1dd9ebd73a17a1bfea9a7e37f30fd5ef296c89ac9289b22727f3ef6e79bbebf8bcdddbe526d79e66526f293c9b6be0dcdd49bca4f2566ef599f5cdddac8a9352ca5bb6ca4d9c6937f8616eeb22a4d9bb6f6dc296f6edc4ca7735b8df63c5b75c7bb703e9dfb9fed5df66b4576af55f346b4c2ff5211fb0bf61ff5e2433caed5e2bd57cad3210992e359c0f3bf47b6f73ec3b9ff6c2eec3fbf7a627ec5) (branch 23 0x66bb57aaf9a3ea62ffa913908a7ec57d8bfc88c8453caed5e2be48657b9089c9de77efb75f9e7cf7f5e3caef260793ecf763e5e75c7bb3139d3154c5ff5229fb17f633f22122de57aaf1227211593d736eef5bbb6e3ddabeea3f9bb77df9bb3d7af3776fab13386de1c2be6ecf5eabe7aedc37569d71aed21bba3febb76e1f1879f6c5718bf5632ee0c6ddffdf763b663ee913d8314dfdd73237b3229231235225a62e990fea46a47bf643ec8fe45a462483c91a912915908fc9767062927d8c84d9d30bbb17bb1844f6ec6e644a4534c55317fd48a7ec5fd8efc8448c48d7922d227211591496b73d77e744b4c2ff5211fb0bf62bf225e5499084c8b1ec49630a1702f5fbe58acc89698aa62ffa914fd8bfb19f916f244e422b25cc54f4c5f5dd8cf6c6eec7115cbec9d7322da62e98cfea45bf633ec87e47bc91a915908bc9b31736e6d6316992de74c75321fd48f7ec87d91fc907922d5a588dc847e4227a77ad322d2cb4c98b153b6de0c66ec76645a46b4c65321fd48f7ec87d91fc907923522f211f92e63273eb9dbce98ea643fa91efd90fb23f920f246e423f26d9b79f4c75bce990a647fa920fd91fb25f922f246a47e42432117d8657965e64bbcc633063abeedfdbfdeefaf164273237aefaf9923f88f6323b70e152711ed7ffb21c91f92e643d7d73ebb7b64a678c9cf8ca578cacd4924937ec9fd94fc9379251 0x24b25b9ce993a653fa926fd94fb2bf928f2496424f201db7ce74c9d329fd4937eca7d95fc947924b212793cce74c9d329fd4937eca7d95fc947924b21279279921bbc64e329bb2b6f3251a65a997fea4a24b3f657ecbfe4b3c92b9094c9b67ae647e4ce995a65bfa92afd96fb2ff92cf24a64257211f929909f39e595f3e32dc92892aef9f3779b73cef9f38b2bcdb9e739e76cf33965a48f7c65ea47e4fffc75ff6d7ffebf663325bb92599dd979251f3991e92ed32b37331bf6667092fd77a90c922fab35dc90ee337ebdf8fbdde339c92e930a932125909a49b6d66672cdfac917d7c9349259006de28a7a922f5e492c99e39e7bcf5ebc80f5ca29cb37848649177f24d249645adbcc90cefe6799263b1369cb339ed219dfc930a9324666eef219b7bf99ce77f7f337337bc917b91b93926924b25d9e7be76c8d8267de49648dc9cdd9e7bcc90c92b931f3d67690cede70cf3963a7664ee912f196e49254990956e64e48979f33ced9e492ec333cdcc9eff565b1f9dd97fb373bb39e6e6776f24e72c5219245251a933938cd12d5e6499e9b597de43248bc92c90d9094ef1979b99adfcac5219e7926521b2774cfaeb3ccf35ef9cf59ef3b8d10c92292891f9394ca436424724f245f7bb35ea79eb3cdb9e693706ae6337ed22f96290c922928f24364257253213732db495e5da44a46b24956e63a64896671cdd5db3e543))) (branch 28 (branch 26 (branch 25 0xeb39dabb48966492c9eb9dc8bb3cd98acd6290c922928934935d8e6e922dddb3d4917af99ea48a433de776496290c928c928fb8afa9fe2db764f6ac5219251c2b16e65b6fbdb9eb87aedb99adbd33d85bfb0f5f5f3ebdfd7aeddf6eb9dbc3ebeb85bfb1dbc35e78cfedebd77d8d04dad0ddf231fb1cfae7cdde67cf7b9a247fadf8f1efd3bb476f4f3b349734b8f4a7b223fd4e9a69ad949debcca1ec5a5bbb7cdbbbeda7f56a2df8d4f1aa29fbd7e4a04a14a34a97b6a0a8a46a4a0ecb5450d3b6ae9ac286854f671ad2838aaafdae286855f54a0f4545bb6bca678d3f3dca34a44ae635e53757ed3941428685550aeecca04a14a34adc94d594142a2d4d4940959b3fa94094294695790a6c8543f69fed4fe50250a54e42bb2150f250251a52253e42ab214d92d6867669555934e3f0af2d39494f7f1a8ef4d49494cfc6abbd3579f25557c948952f6d546af2d676d6d35c53d0abece3505657ed795bd52aaddb61cf3dca44af69b02b3d7db12b2857f6652254642bb25352555a9ab29f67f529129b215b90b0c8553f697ed3fe55e42bf214cf2aac854e42a3214992ea47d779afc4be57faa9e52392ee9dfe71f7f3b589eb4d094e25796979552523a676f3e6799e7f9e522d523d58578d22f304a79b9a59d1a7dfbf6efdda8eba74f9189f64964c6533e35396abdfc6aca6d9de9accfc6b7bd35d9f256d7c94c94e90762 0xb1ed848d694dd96bbb6be9b02aa856f671ab29b8aeafdb12bfaa537a2b2ddb65cf3dd0b62c5a0629a8577afb645350aea217b329929d2af2161929a829a8565a9ac2992ab67f52992a7215f90b1c855bf6abed5fe53256e442e42a9e4a64a8c841e429f2153936b37ebbcd7e9cf837e857966f269f1393d0362c26dcd0a906d03534ffd4a67ed3fda8fca77920d42e429b2273d21ad01b107cf9aca19fe50cd50bd580c867980fb0ee9dd84c7969ebb7994e714dc9c4a67f9966dde92c8cda53358273ca1bb6d7cce9eacdbb79ee9ff5583bb59b4a679840cdbcf5d1a79b5a84afa9bbc16f253fac7e35396abdfc6afbd3599f8d6f7a6bb3e4adaf8d714e94fe8ac7b6b635f96c3b6c69b22aa857f671ab2c2bf6c4b1ea95d6edb3e369c6d7b964c6ccb3ea6d236c5a754b3b9675cca74a7f455e42c325358575a9af2ab67f529d29fd15390b1c85ae42b9fb55f6aff29d29fd15f90b2c8553c95190acc855e42a7262d44dcd4ecd5151c4ce4b9abce9aca6b7fa958fdadfb5ff95cf254a4cd8aa4abc85664d9ab926725ad6133e899b1336ce9ada6bffa95cfdaffb61f95ef24cd8ab499c456642bb27ae7693393a93369266c4cdbc6b26e6b766bcace26725ad862d8ecd95dccac4b069b1a6cffa95c964fdb3fb69f966f257257a58a58642cb25d947c089dc9d7a93b6ce99ea6bffa95cfdaffb61f95ef28f9c2277215d92) (branch 27 0xdce74cf535ffd4ae7ed7fdb0fcaf79277215d90a7ec7253fa29f27f3ef7679266df67a35f6ee6c3695fdb4ab79e66363cdcd94e3e7bcf258778d8c6ceddd2ade4abc91b4b7cd676f599db3b7d5b58db5d267214e95693ac95693bd8cab7f9267214e9569336267268dbcdcdc6fefe766e6edb2dfbb6ebcf92dd2e1edbb8de65bdedbea6ff38e017b5fb8352eeddb85cf3dcb84c169c22f7d7dc32f6860f665ba6064a6f8bbb53785fecfea5ba5f6430b2176fdbcfb7ff97990c1c85f3c97097297590bdc85de4ddb99f1baee5cdbcf6ddc6f32def6df537f9c700bdafdc1a9776edc2e79ee60b4e117bfbee197b4307b33032537c5dda9bc2ff67f52fb218590bb7ede7dbffcbcc860e42f9e4b964bac85ee42ef25cdd46ed2793a6f3a6f6da4fd77a6fbedfe74e05383fd4bec8603f6ffee0fe5ee4301e527e8bb4bc527e8bfc85f64949e4b77527649e4f1bc9b9bdebedbeeb9fbfb6feef5ccbc69c0a707fa978980fdc1fb85f982f25ea5f25fe430325d944faebd77f5ce9bfa703fa97efdc0fb83f980f289f45f642ff26f9e9bfb7d73ce9c0a707fa980fdc1fb85f982f25f25fe430326d8dfdbeb6f3a7029c1fea603f707ee17e60bc97f90c0c9d6dff35bb3ce5c0e7b70673ebbb85b3879d4c17ee17dc4fcc3793072177de76cf5ce9c2a713fa986fdc4fb8bf988f260e430f25d9ce9c2a713fa986fdc4fb8bf988f26 0xe430f217f926b3ff1c2fb899983dcc986fdc29f3e7af5301e799eb2603cfbcf32603c98193cf79de603c981926b3eb9bb25fb25da60260b25da60f4cf79ba5dbeecc7afe38376e976dce27beddbb7bedf3738bd38de6defefdf6971deb30dd9b9b7bf7edb7efd7d7b7af8e24e2e3e9b78b91b56d936e26f6fdb939e8e57ad6dd8b97a494cdef9e8e66fde6476663a65265b4e498d4a734c67fa98c98e994998fdc8fb9bf98c992998f2632b64ca4cb4c8c863e4b8de7171d1f8ba7237724a6eeb8b95998c990d38f4e4ff5321fb93f72ff31d325329e51f0231b219191156fe7afbdbaed9c42ede8e3fbe8e45bcf3a7269cafea63264bf71fee57e64bca2931d323218d92ece2178b8e8af4637ace82e9c7fea633f71fee47e63bca2b218d92ecafb263eb885919626bf5bce8fe98dfea8a48c7e17f637f231e49adcbec88ac96e05f5ce8fe98dfea463f637ee3fe633cafb2119916dd89fcce58dae79d38f4e47f531dfb91f727f321e48c4c6c863e4db2bcb5bcede747b4e3ff5319fb8ff723f31de7aaf3218d933ad1ecfb71f4efeb9723931931dbb3d7af39ed9ebd798e3fbe5c8c7cce738fdf9bb3cef9e77e39c5c9e578fdcaa990d79325c5c9f7cfadbbbedcacfb72e7173279e39ba73b78b9db7331ed266778e46faf1cdcea66a63bf723ee77e65a66bc99699898f92dcaa7d674554e47f531dfb91f733f32de5539)) (branch 30 (branch 29 0xc7c8cdf32d6db3339e7497a4e7f566dfa73e55faa5e596c8cde4bb12fa73a4e5157f554bf2afb91f98ef2cde454e430fbc4e42acb9177d60b02cb99bb9a524333a73a9cffea65a673f733ee7fe63a673c99b90cbc9b3993d7473b3d264e4ce9cfa743fa99a99efdcefba1f99ef2676433725d8e769ce9cfa743fa99efdd0fba3f9a0f2676433f26ee7ce79993933a7429d1fea683f747ee97e68bc99f90d0c9b67a740cff59d3a14e8ff5341fba3f74bf345e4cfc868642ab8cbe327253573972bce3cb99e7c743932532d33dbb3ce99f3ccf331caf39e3e6672e67265b1ccc5d09cf9b6cdf65d1e4aa7c74aa5564fffdf5fca7ec7fd7ee9f33c99e9a2ce2e84e2e94b37c5526934e9ce2ea7beceaf7ddd6353ba994f6ebdbccc3ef6ec74ece334fad9b1c6571addc9a89aab3790d64d76dcf5ebcb2b6ef3d7af312dccc7534994efc6b6c9d77f3266559bc9b664ca7934fbcce7b1b994fad799395b2cde4437acd7904ef268abcc9cf79f5f5343275e6dcf39379b7d78e6f2663d66edde71cf3b679c613eb6556fe9cddff7467794dda3a5a3a84be4dbb331779ee61a6526935de6b64e3ac665799357ad75a79d1d7329349e4d650dc276ef2653ccf32653cdd9d01f1f9c7c75f79adc61a653bf94326564b701f1e330d329e6799e5516ef261a653bf932b27932f14f26af1a5de14cd79d261bcf31cc30df7af3dd0fea79a 0xf7cfacf6113cf1d6da61a6526925564e4d54cac93caf3bdd94f5d679b73cdd9d3cd2561eed58e230d329349e7acf26664a6ae76e3debe56cc84d6676e3f2a0f53bf1af95b21393d4866e37dfefbf4939936adbbfdb8e4cc4c34ca4d24d06d3f99da61a693ef261b33b749a1dde6eafba4c34d26667dd98f461bfc4ced22f249869a4cccfcffaeff321359db8e76556ff3d33b776e9b6cbe4c7e76efd3bf196dde7beddfbf9c7bf6eee5edb7a74dbf7267d5bd9cddf74c3f5deeeff7c6667a2db8b6f5be798e6990e0eb4daec5dee31fb9efa79fee767b8c6ee3b5dee76fb8c6edbd769b3db3b450e427fd68d114b92ed9e777736f9b251e4ebded93fe8d9e936fb8eedbd1dedfe78eff735d36536d371a774daa1b34fbc06d50d9a1b9d99b49b29bad3bc6bd29e135dfea6ba6d26ca6da6fe4381fbc1f787f35d36936537321c0f26ba6da6f26ee437f25cec4d8ede9f3a77efd3a76777477bc9b49b8f6effde08f0e5e2ede3a7933cbcb26d71c55fbcd5382ddbc3cf3dcda4e069e138bd7de738a8707666e272e4a78cdaa1bf6a780da4e4d9fd4da4dc4e3c8736437dfbbbf783f36938721c190df7936937b21c590dcc9b567ebb349d9dbebb3bb977fcf8f06ddbbea6d26e26fbf777ef07e6d26fbc9bc9b9917feaccf5ce980a76ffa9b4fddbfbbbf9b8f2bfc86d6445da8327cedcb01e7c76f95fa6d3b679cb013cfddb9d) (branch 31 0xa8b7c776ba73373917d5945bcd657ece7eb9ea8b4da4daefe516d3013b3bbb7b77f3f6f02cfb69bddc9b89bc9be931eaccf3de76664dac9c930e5999e3b7c9b4e99e7eedceddfbfaed59abf6a6f64e79932fd2ffbbcf3b566afd45e4e7dd9cf5589ddab357ef259fa9db64986b303276ef59abf4da6c349b580e7baffd795fabff5db331cccbb7dbbb4efe71e0372bf786a65dbb78b9e7bafd5ffa385a788dcfdf78cdca1c3d99c1929dd32ed4e61bfb3fa7817eaffd1bd90e2c865bf733eeffebf57fe8dac870e4379e498c86e6432f278c04ed2a209ed99de4e64d9a9bb9d3994edff5369fbb7f777f371e4984a84cbc86d6422adbe49cc9d3176c9cf59d3534e67f532dfb99f76ff369e48a4a8c865e4da5f7adb2b4f44e64eb5f9afd8bfc8a795a64fe6bb679272dd9acdac59afdb352564133af8d6edcf7d48a4a84ac7ed4fdadfc8a4ac792a326d927e05d7ae74c5d353fd4a87ed4fdadfcac7922b215192e99be97fde50765fe4fb1736f8d4e65475d9e76cf33599229fb1736f6f9ebb568f3ccdcd4cef5a3cfbcf3b6792a3bca46dd894dbdab4795a644ffa9acfa9046a7695f0427322fd5a2453377cad122ba35abf7f927322fdeb1b027321396272c4e64b1bf9b5ccd9ce2df276dc5bbbefdbb7ebf7ee66a5bb4eefddfce9e1a78bfa99699a9bd90e17ee77ddffccb4dcc86f3c96e9b49c190cdc9a3713db99ee6 0x5dbbd39df76f3a7769dffea6d64379fbb7f77ff33721bcf265bdcdcc86d64d9cc8e718992d76ed777a989eb3a77e9e1fea703f787ef17e70bc9b49b89bd90e0c9764c4c9eddb36bd1896ce9dba777fa9b8fdddfbbff9bcf26d6437327ae3b66264eb26258c4c9dbbb36bbfb3c25e64cb7b9e9a9bc9c0fde1fbc5f9bc9c2f27064db25ffaeba73a77e9e1fea703f787ef17e70bc9bd90e0c9763be5ffece9c0a787fa9c0fde1fbc5f9c2f25fe438327dc09b7c7873383aecf3b6799acc97efdc09b7b7af3ce9b5e19e6ecf4f17270a707779acfae7bcf5b66e25fb6e769b897fd3fcf5ebd66edd8e027cefefb3c3d6de9de5bf77b777d77371d7bfacbf7aeee06ef177f7eb6fb78e7c792ee7d3cb773dde6cfc79f4e79d6a72272a733f79bef3fe71a722733c9c69cb9367927ae64fe2cf3a7969e6fea72bf79bef3fe733c9c990e5c97596f5be7cf99ce92f4f2ff5391fbcbf79bf395e596c87264db394bb2deb3a4bd3cbfd4e47ef2fde6fce57965b21c9936c99193ce6687ece92f4e4ff5321fb93f797f391e596c86464ba6f7a38fbe979f3d78e4e66474f5eb7799b7b79df3d79d33ccdbf3599ebe5967e979e6eece4f7f3d77f9389e799b9df9ebbbc8713c9c6db9de713cfbcf33c9036f79389e76ce9389d3cdd8c169389e7de799e7de4e27937bbb77e7ad79389e525ea77d9acfa89cecf21a393cd8e912f937ed38fa))))) (branch 48 (branch 40 (branch 36 (branch 34 (branch 33 0x4e3e3896599fe6e662c9ad92df938965ba7bfffc75e7bf59f3e66ccc7917c74f2dde3cdd6d79fbe9deb3ef59c6b6d899f4667ad9cdefee92ef57a3adbefb77eef4e9267f5bb7b717aa66ee8f5efcfef659ededbb73dc6c64ea7574eeecd8f59b393a9d5d9d9cf07693d90dbc99f7eba3d7bfadb93abb2f7d78f8666ca7734f7d3e3fd4ed4d84f07ef8fdf2fceb4ed4d84f1793b13653bd3bb21e192d76a41b268f66dbbde9edfbdd9b3b6a4f53dffd4edc8773f7bbef7fe75a76643b9e45ac75acee43b726f9ed3def72dee7b3b8b34f6fdeece9efa7c3fa9db90ef7ef77df0fc593ad3b321def2cea77643b72566ef372de77eef6674f6d3ddfd4ed7ef77deffceb4ee793b321db934cedd9ecd9edce9eea7bffa9dcfdeffbe1f9d69d89def276e43bb253d93efdbdbdbdc2ddc9d89dacddefcce99bbce73cfaeeedfe41b25d3ada9d7da66ef358b706c974eb7912b68a79b5ec676d773b93dd3da6cf33bdb27b07bb091bb09ac9831c4a463b9d8b3ad3dff7c3325ad4f8d3e5fd4ec4efc878bf7c3ef97e75a76246a77643c5e4eb59d59ab1e190efc96649ac9efde93df63b325ad4f653dbfd48dc8763f63bef6fecee43b1e59ab1d7908dc9827a7ae74c753d9fd4eb7ef67dedfcec7923721d793d724d6466bf13592e63b3b1ec923ad77a63f325ad4f6d3dffd4ee7ef7fdf0fc8e4ef7966ac76643bb2619ce98fa7b7fa9 0xd8fdedfbdff9dcf247643b327ae49ac8cd7a26b27ae6df5eb6eedac7ddef3849ac96ebf7b7ef7fe773cb3563b32759ce9374f6ff53b1fbdbf7bff3b9e59ac87664acf275f61b3eb49d92704acf359b53776ef5e59a7acddbbcedbbb67aede67bf59e499fd776f49bbb66deddbef83db36bdfbbe0777aee7726ceaa7c7ef9674f9d3e9fd4f1c879bf7cbefa7e7720da8f0c879bc9e590f1c9ba9e4b4b1359347bfbd3e3f7cb325ad4cbd3e7fd4f1c8793f7cbef9fe78643c9e496c878e4d33efde997fbe39d3e54f9ff53c321e4fdf1fbe7f92d90f2793c721e193465e6de74f8d3e5fd4f17ef97df3fcf2793c321e390b4f535ff9edb59cf3cebf7c7ef97e78bc9e193ace74f8d3e5fd4f17ef97df3fcf2793c321e3936ca92c445bae74c4d3e3fd4f07ef8fdf2fcf17922321e19096e33ad3a3135ff7d7ffb2f9911dcc92ccdbef59ff9fb13ccf3197edcff59cb90b44884e7b1cb9306267dbe3ffb7caefb7cf3cf2fa57dbebebe733cda7d29f6fea7abf7dbefbfe7827a27b3c9e49e790f5c9be6d7c6efba5b258f99dddd3df9a6ad4fa53ebfd4f47efafdf6fcf04f24ee4f5793cf21e9934cfbf5ce9efa7c7fa9e0fdf1fbe7f9e4f277643c3269951db34d7ea1ba24feaa37e49f7bff3b9e535914792cce7437449fd546fc93ef7fe773ca6b228f225b27bd99f62e96b6742f437fd534fc6fe49fa8de52d9135936c17dfd) (branch 35 0x73a1ba24feaa37e49f7bff3b9e5359147937c1bf7eb9d1253dffd4ee7ef7fdf1fcf07951e43bb26e491efcf3eb9d3e34f9ff53c9fbe7f7d3f3cde4f0c87964db3d3e2787ace9f1a7cffa9e4fdf3fbe9f9e6f278643cb26d949dbad7ef8fdf3fcf2793c3247c4e0c87058e0c9eaf0cd9cfdfacddbb339ce5f3e4e0ef7b7ef5ff9ebbe9e19f5dbbba7dfd76f9b73a74f2156ebdf6cf7b36799dfebe67df0d9f555ceefa19192cc9e7d864e06dcefda703b7acefdf387bfbcf59254c1c9e6db2f93dfdfdeeefcece9ceef526605d3c3bf6d9b36ecdbdf66cfbd9dbdf79338aded397271f4eb6fbdbdbc7d7adbf70d8c7b577afc7da4d54e96e7ded945651591fe89ff58119b192bffbe9d1a3b78bb23990a3c87564b17ba6b83d767adbcfd79adfd0e7666be43d95126c27534fc1ed4a7e4f67f3da953d93613e1fbf27b53efd1ecfe74e43d95127cbc9ab90f64d84ea4f7c87c64b48e6e7677ff63d777185e4367d667534fc53f3fd4d84ea4f87ef5fdf9fe4f8793610eb1ef90eac97484f56630a6ab99af929d9a7affa9d4fdebfbf1f9eef26c643ab27dd99ad99e777ae4d54e94d9f599af929f8a7e7fa9f0fdf9fbf5fdd3e5e4d5c87be43e32564d9c5ce39e74c9aadcfc6dccd7c94fcd3f5fd4f74f97efc7dfafcf97935721f190f7c87576f6ef5be4d57335f253d74fc7f53ddfbf1f7e7f3e1e4eac87be49355cbd726bd7 0x935f253f031b29f9e3f5ebfd8908a7ee4f9ee4f87efcb0ecfbf5c7f3f93ef8f97993ab8fae3df21f192777af3e64eae3a98fc1d4fb7affe4ea717af7ddff0ddd21704bb266217933a7369f9fea7c3f7e7efd7e7cbc8758ccc87c64db15e17933a7369f9fea7c3f7e7efd7e7cbc99990f8c96673a7369f9fea7c3f7e7efd7e7cbc99990f8c9a433d4d7fe7f90bc86cfaacf326ce2e43ed72b24d57756ffd480c9d2c0eae12f599af90314bda8629cdfea663f737eed7e1e9b2f26ae40c52f90ccc9a2b64d54e977586c31d7335f207b4b0a737fa998fdcdfbb5f9d3912e9b2f26ae40fc86664df26ab99af92961431fd52efc63ee6fe663c87e44be4acf5e6cc9aa9d2e66be4a5850c7f54bbf18fb9bf9d390cc79357207e44be40ced339d2b6961fd43dfac3e31fa5de433207e48adcac2860636539bc76bd7fb12114f5c9b3dc998fdcd61d9f76b8fcff27c71b2f321fc75725f219992799fac2480c9bf9e66ccf5e6bb70efd359f7f518935520326d0f43fa64d5745849aa9d2e2c0ddba03b36516147c7b0901db39b6480e2532666be42010156b6a5153b5fd4804cc4d97eed7debfce9c8753c9ab90804cc40721b392c5149aadce6dbba4a64ccd7c8662b5b53b54f5ff53a9fbd7f7e7f3e1e4cc4d9c87564c2c5f446e49355b90ded8e236d963a4d7ab17b935f2315a73463653b5c7afd7fb12114fcc9d5dc9b2fdda61d)) (branch 38 (branch 37 0x9f7af8fd7f27cf1d4f32c5e2378f8e62a6664367260869b98e2532674e6d3b5fd4d97eed7debfcea7923533321b393192904eb6ec88fa8b2b98ec7ee4a64cb9b3cd3b431b29ebe3f3ebfd8908a7ea4f8ee4ea7ef5b0ecfbf3c7eff93eb8f87992378cce3e788d4d9c87564c58e8e6dced674f5d3f3fd4f87efcfdfafcf9793653ab21f19094c8cd64c5364a412c7ae717e6eecfd1f1c4a64ccf856b6a7e69fbfea7d3f7efefe7e7dbc9f29f190fac983f21deadc57e74fd53f7fd4fa7efdfdfcfcfb793e721f593d72476423ac4764c337494c99ad6d46d4c7ff5239fb1ff7ebf3e5e56b908ec98c948267d6dff26aa4a64af59e679b35b0da4d54e97763d9aec5954958aad86864dc4fae66be4239251a6ae9fae6a7cbf7e88ea7dfb239fce9c8472924fa79357211c928b2962ab21f3930139b98fb66864eb9d3574fd7353e5fbf44753efd91cfe4727d3c91cb2962ab21f39316ae6ee74fd53f7fd4fa7efdfdfcfcfb793e721f590d0c9d3f5770cdcfddb343275ccfa69fba7f3fa9f6fdfcfbfbf9f8f2ca58fac87de4b73bfae7495a7effa9f4fdfbfbf9f9f6f2ca643eb20677f3bf1cddce92b4adfea18fd5bf7eff3e9e594c81990d0c99d7a4ae776dddc55b26ab73f76f7a57d666aecc8b1af90fa4d7d54fe1f54a7f4fa7f3ea953e93f1fbfa7d53eff1f4fe7d27ebc9f49f790fcc9bbf926aa4edb335f21616a67a9b 0x1fea583f6c7eec7e6bbc93b90b0c9a46fd00da7da8abfe9afd79980f7326aa36e8a29b9796d3f6343275cd516a29a67b9aa1ec4ebf081ba7d9e1b7f1b49d791b551910f92ccdc116fae74534cf735275fb3c87a7db143bfa1d2c1e50eaa3213b9046d666e595beb9d04514ff5543f29fb3df93af222a1f22a325b94fe2ce8228a7faaa1f94fd9efc9d7943e454644ffa9affcc9e99036c7a64c4224be70203c7264a6b9a7d5434414cf7f5275fb3df6c7f2c1e550a7f213b937c97ce79d10514ff5543f29fb3df93af29fc8a8c9a104e74534cf7f5275fb3df6c7f2c1e551909dc9658fe96bda403d24bb0ff35eb3ce992f99307267488a50ff5007ea1f94fea87963e400c9664c1c99d222943fd401fa87e53faa1e58f900321d76b32615b3a445287fa803f50fca7f543cb1f20064c339d222943fd401fa87e53faa1e58f90032183933c339d222943fd401fa87e53faa1e58f900326c889ce943453fd550fca7ecf7e4ebc80645464de81f49fb4eea19ce80a883faa7df907ca7f543ca07227f2699ce80a883faa7df907ca7f543ca07227f207f49e590f2b1e59201675a2093553a5b8a70e1bb967b787f61e55093ada533bb3c67e4f5ecd8eff5f24ea583be4e979656cccd8e96ec93faacd9e6799575951d38e799b326abefebe6ec9aaf3a76c9aaf264db39355b92d879655bb3cccf38739f7df66258e9774d7f6eba7) (branch 39 0xf0feffdf0fba7d0ce4fb5ff9deccbf296669cb32aa326535cdb4bf32f92cddeb8e6dddebd42f997c9efce98aceb6c4bd1ab59c3bf0d7b59c93e9aa9eaec3174a1b14b653591fe89ff46afac49ca2c966df8523590dbc839930f3b652fd5293207e44baa6550fd7692b25e9f5e80ec4bbf9eb912e8e3c93f90f5c8975508d64b727aaa6b28bd02e4ce9774bdfebb7f1c7ebdf91ffb544f27ae41ac83992eaa7d7f1767ab5d17b24fb811ddce89e8a7fa9499144aa1f91fca7f543ca9b228b26f03f5149923e6be544ff24faa26a07d59513cd9927dcc172674a4a27fea5264533f27f94fea87903c8a6c839da557ea9493772bde471ce79fe49f40da81f5640de7cefbb6674a13169bb86ed9c6dfe81608db6b91d24fa7abb290ddb4aeb2664fe403694d4bdfea52641c7ebdf82fe847927f21eb900d05c839936927eb0c5213ee64fe4a5352f7fa9499071faf7e0bfa11e41720e648a627dcaf6814636513f0a7d7fb12114552525551dc949914cfc9d8767ca7859fcaaf950f3239ca9e42645364faf67af0173427567ae991c74c93e9aae64fe4a05a27fea5264533f27f94fea87927f2213229b279ac93ef3e67980a4fa6aa41db24e4fe4a2918d9455c2cf5fec484517c949555f72526454bf2a61d9f2ce309fc907cab79927eaa6e57713f91519153930c93e9aaed5d64ce89e8a7fa9499150fca7e55faa5e49fc8a6c8a 0x8c884eb294f40b6a15927d3553d5dbb13f27ae49ebb7999e7ccaeb2251d324fa6aa7ab915b327ad68a733572251a153d7551507ecfea52640fc8a8552fca7e55f9eb9152f24fe43d7225322a32582a33eaec5d13ee7453455fd4a4c8a97e55f2cfd56f2a8c8a9c90a49f4f5762acf25945e31b28ef8c27aff624229949292aa9e20fb929322a55d3f2a61d9f3be309fc907cba7993d6aabe24f8f5c8aec8a9c9e6ce366b2515493e9eaedb367927f2799dbb799355db8529ca96c15927d3553d5f0a83ed8c8eb6dbbb6e87fac4b3cf85e4a6465ac6964cc9fc8a9556ab9a2c54d28ed52ff5293207e454aba7e77f613f54a41bc93f90f5c8a955caaf22eb26d927d355b4b3355b459477fd4a4c8ba7e77f613f20de49fc8abc8bac9be73a2ca3bfeaba7e77f613f20de557917593cce7459477fd574fcefec27e41bcaaf22eb26f85993ba610636531fc653d7fb12114cf4927dc91cfd8f61d9f6538d17f250f126f32bae277883c847649affce07724fa7abe3081f6da6964cc9fc94c7d329fd4a4c841a49bf653ecf7e4ebc9eb908348ec849e4bb24fb9d3094c7ff5293211cfd8ffb29f926f241e423b26368f47ce4927d3d5d913771e58420ed96109fc94c78c6ca6538cf7aff624229a29292ad1c4ef725264684937eca30ecfb3dc68ff928b89d7993d6ad1c41f143c7ae46848ec849e4c22fea224f57c5c6dbbe4d2c9))) (branch 44 (branch 42 (branch 41 0x961298f18d94ca719ef5fec484534524ef7249bf6518767d9ee347fc945c4ebcc9eb517e20f8a1e3d720ba476424f232993c4a9a504ac93e9aaefdfc93f9173ea79bb8649f4d54f5745c329de1d055996c9993f90d5c82eae5a55d309cd4a4c82e906fd84497afb1e03b3f3d7211cf24fe43d720bab942b2107936c93e9aadbb55798534aba5c7f529320bbf5c7d84fc837927f2056417c9be49f73a55d2e3fa949905dfae3ec27e41bc856417c8abf5593d5e559e8f5c87ab8aae4f572b8ab2d933a2ca2de6aac7e5a92c5f6100767e7ae420de4f5c82eaaf22b3275db8e971e16493e9ea9eb889fd9993f90a0d50b6a190ed34c207ec4a6cfd25f82bf531e52640fc894c8526a20dfac125f82bf7d5603b39fcf5c87ac0829e4f5c87ac0959903f268ab927d3d522ad993f9296145bfd4a4c891b2b1f897cb7f563c9eb903f224725d927dce961425fd4a4c8917e25f2dfd58f21f9123936ce74b0a12fea917e25f2dfd58f21f912393eb09c04b348f5670c87b6505e9756545beb0927de01e682eb73ccd9ac87b62c24f570031bb19d665b267497a5e73537ac36fd7892c5f1201d9f9eb9122f27ae4412cb641bc97673a4bd2f3fa8dbf5e7c0ff413cb2d906f26d9ce92f4bcfea36fd79f03fd04f2cb641bc9fce1c327abb25eee74bca03e6a827e06929fef8900ecfcf5c891793d7232c8de4416468b4e1af2cce4a44c9 0x3e9aa9eaec97d377d79e579a7d40eef8256ecefe4f5c8cb236a45bb24fbe25f4a3f16578756c3ab272cb2369f16d33ca6ed27564db26aba25f965993d53d721ead8979d3ebc7ccf33b67931ad95e49eca5de4f6c897c9d65b5e77cf3b094e827ca49f89c9aa9eaf3b6ecb43520322a7220b2700c46d9f5dbd505d26aa7abb79a595b537727ae4116ec9aae40d5693fa9a1f07319eb9394129b6da1b14da079f28255b6b72229eb936c9aba9a1d3cdd207d5d9e6ccf376749eb9349eacedc2d0f2d1d4b293e955ad0f27d6455e4bb00da166b273b626da1e77cf327ab39b6a23c9146dac9b3523724591eae9cdb555b9a5dc79ed65955f3429262389f4d54e94f5449ed2f9ae2c8fc84fe412c9ebd376aa4845dcc85b13f939ad8bccc87b61cead9b06fbcedd3b2366bd79c39ac2c4fd745e668fc95642d6eb5f39d9bb6246bebf3b71dbaa8ad7734edaa7ad525ebd83faeee1dba49cad9efb70d5490066e01b7d7d5af25bc76f9c7567addc9faeff5dba9ab5b119514b10d913f92dd596ebbdfa93302c3b7dfbe9ee4fd76e1d3bfd7ebb7d7aefe6b263fa9d38eccc95b537eb256d650dc77fab3b7c4e4cf766f832b253552b555d64a6aacea4757bccc94d529b22cf21d9903322af232ca19fa7246147a4fa6aa74a7aa24b2cd53d90a3c86de465b272bdb1196e64a9aaf6d24c548cb61c713e3093e9ea892a5f5c9eb904b25) (branch 43 0xd91851e9aa892cb2c6c9c8c6412c9b595f512c30f39c8c3cb2bd62d646147a6aacb3c8c64d3230f3a44fd57de461e46327742faaedf3864613556596364e46320a7594c7af6b49187918c9230f39c8c3c8c6413e9b32b759667c5a48c224b1b27231934c8c3c8c64b3230f35db9f791851e892c6c9c8c6412c827da646147a36b1b2723192ca43d79b38ecc8c2c83c8c64c2ddebc921ea461127988718449e74c8c28f4e9449659e23fdad196c9565b22c727274e46e6c47c8c28f49f449f758e4e6ec8c224f3ef230a3d58e4e646147a4fa6aa24f3ce18b526d5b2b9603595e7a8223093e9aaf3cc1223d5f3e09c8c28f49f449f7e71827ab73cd736ab7791851e93eac727292ef2a7f56e7988b1849f596563939ac8c28f7cd9f7b3df36fb4ac60966542ab9dabbaac721ab936e1f24ab86492566ed58e435727bc922ac727764bd61926d65158e4c7245ab1c92b1c86ab624e46147a4fa7abed2bbfbdb30f27231909fc87ae46518a51849f4d54e94c3c9c93f90e9c98533ea098c26aa74bcf3058e47b1891851e93e9aa9eaf231909fc96e49f7991879f2c9fab73cdd91879f791851e93ef231912fddd1beadcf37679bb230f35c3e4c3824934a813b130f21d390e970c8c24fa6aa249c593918c84fe435720964db23093e9aa9ea893c9ab9378b5bbc8c26aa7abcdb9355e71c8c26aa74bc9ab936c8c26abceff36f7c8 0xc274a7abc9eb933918799f791849f4d57918c84fe4bb230f3b6461e71c9049a69a29eb92ec92e8627ae4f326a27abe646147a4fa74a7ab565b2723190e9c87ae4df2309d29eafbf23190e9c9a59cf409ddeee9b3ee5b5b4c8c274a7aa24f23190f5c9230f3655566ab5656aa51cc4717767fd4458c3ced91879adb93d5babac5df3dbbf6e7de46147a4fa6aa7aa24b2cb464e463213f90f5c825936c8c26aad8f3be461e71e19184d579ac8c3cdb9e7446c8c27aa24b464e46321eb92461e6ca73d5991851e892c83c8c6412c96e79ba84f576461355e46326d3ded841edee05eaec8c3ced9187947bbe461e49f6b230a3d27d3553a53d5125967927f21ab90e9c87ae4df112309d2b2cac7221b273e62506147a36ac7272d9cdd6d311a76a26a1b2325da23e4613d565930f221b273e27646127d64130f273de46130f272ce70259216b324a2ca286c9ef6624461124e2c886c9cdd9184e2c9cf7895184e2c9ca4ad8627572a1b2565bd2d92f922143acb3288a97b52f2acb565bd2d965964724b7a5b25f2cb25de492d92f922137326396f48867c887a99ce5bd2d92f922143b3120cb2cb64d3124cb2cb6464b996c9ea9396146147a4fa6aa74a7aa24a1966d96151e9ea89286744bc8c26aa74a8659b6ed9927d35566db777ad935bd5649f4d54e96dce3ce4d56280616b7391849f4d56efbcb36f5f7927d66db6867f93a)) (branch 46 (branch 45 0x5a96d6b3eecda4fb6658547a74a7aa8659b70c9e55c32c2a3d66d9947b8cc0f52c2cb0a8f4e970b31ea58547a74bef2c2a3d66deeb2f5fe1df547b87cf7c35f73a5355c32c28c28f49f4f544966dc7540d71cb0a8f49f65275db2c2a3d27ddfe55fea58596151e93e9eae315f5118c293e9eae72c28c28f67dd1dea585ff1e9a93e9d2e29996146147a4fa6aa24f9dbb646127d3559355f32c293e9aad77cb0a4fa6aa7aa24e965b8493cedde5851851e9aa9d29eaa19db2309aaa19df26ab3a6585184e94f56ca2fd33f6f7467a99616585fe58547a4fa6aa74a7aa86625d1ea19b7d5998145030a8f49f50cc98958a36151e93e9aaa19f7b776edddb8658527df7993556bb1d2f8a8b55bd4e581195eb1b3302dbfd7aefffa991eb6e1663b0e3c7d26433d04fa32bd333e8f4c98fa866239ac657a66715dcf6f5dbd6de0aaf15a645b658e3bbd7a911e997b59efee4e5b7938e3666ddce7b6cb2321db649c6c5a77e597b332f70cf58adbdf7efb3badece9271b35df5d3ef7715e79322ddce5b6c05014895997c07662c1b6665f3dfaf710b1c0f70cf471db64cefe6ee3266c86f58fb8bd86fd3336f3dd09e8c8b63cc9eb7716f5deed9cf4f7af90b7deee9dfd6e9e6d9c7f8afa663d7fe76ff3b77f565ddb8fb8dc0998f5e6dddd38fa9391ed3e74f53a3d69f3d6ef9efd5036ee236665c7e7af9efd659941d395d530c2e 0x99b73d26b45475f3dc1da567d5a17d983b4a8a577f50cd81afd5bf577e17b035e59941f6066ceb3626b45479ee0ed2b3ead0becc1da5452bbfa866c0d7eadfabbf0bd81af2cca0fb0336759dd35de951f56674ada577f50bd81afd59f577e0fb035e599433605ec9a4d4f5f3954720ee99ebd79ef3ce767bcf33cd99d3e5996bffd35cb33b2cf49ab33e7b54456655bdaba9639c5906d7eb6a85dbb5bf3cf716696e1bebeb80da0b7662bb295c176a5608c13fa886c17d816fd59f58fe19b05b6083c83ec0dd817b34cf9ed51159956f6aea58e71641b5fadab3dadf9e7b8b34b70df5f5c06d05bb3158252b82ed4ac11867f510820bc102dfab3eb1fc32082d041079078206c102e09e2a273a5652b7fa863f56fd5df86bc85ec0cd91599d2b46270295dc58faff624ea56443b90d7eae619c0fac78b2fe447841e583c866c0dd9de6bf56fd5df86bc866c07ef36eccf5e951de95bf57674b1a597f50dd822fd5df597e19b045e41d10d81bb3af79afd51f56fe18f20fb3af5b33a745477a56fd5d9d2c6965fd437608bf577d65f866c117907443606ecef35faa3eadfc31e41f66ea8f7feccd7bcf5af6ad9e95da2c6ce759e7eb2619c0fadb8b7fe43785b835157960f223b2cf9b7d6d574e74b2189c0a5b716febfd893a95916ee455fad986703eb7e2e3f917e167960f223b057675df6e73a5952dbfa8abf5b7d6ff8b3) (branch 47 0xc88ec15d9d673a5952dbfa8abf5b7d6ff8b3c88ec15d9d673a5952dbfa8abf5b7d6ff8b3c88ec15d93eb9fe43199ebbf4f4add3bece2b2b73efd2db6f4b7d971bf65e6fec0bad9cc5940b40540bfd508fc17e0ffa19e4551646d40ec426ceb362db0d8b7df9e62cd2de979fd46dfaf3e05fa05e45516d837b3acedd96dbf3a5bd2f3fa8dbf5e7c0bf40bc8aa2db06f6699ce96d4b7fea2cfd6ff5e7e36f22bb05b65679f5cedc382db6efa5bcf59caf391b67960f3667af5e679ebb67bf22cd7ffadf916d967aed663b0835ad53f79eb5fadfebcfc6de45b6699ce96f4bcfea36fd79f02fd02f22db06f675ef3bebf5bfd79f8dbc8b6cd339d2de979fd46dfaf3e05fa05e45b60deceb39d2dc62702979c02f5fec49d4aca07b91b7e85619c0faf3805fca0786de583c8b6c626c66365bc33d73ce90b4b7fea2cfd6ff5e7e36f2c4d82db3ad94b5b7ce7485a5bff5167eb7faf3f1b79626c16d9d7ae19d3ef9d21696ffd459fadfebcfc6de589b05b6594d7adf39d21696ffd459fadfebcfc6de589b05b66e85d16fd70ce9ce979405fd502fc0be0bfa11e46f6207661fe6ba679ebb77dbf5cf5ebd7accf5ebeb9d3a674d999eb6f45e6766cefb387df3ef3b6ce9b36f6f8056e7aedf7e8176eff60fb046fcfa094376019d734228b68328379aa11463f0d4453e1c887f4428d7942286510a2f62336759b3efb82e9c01f7e68 0x6681e8279aa21f84a129f0c423fa1145bca11436c446cc4174cfbe740f413fd510fc27e19fa2de50db111b37cedce81e827faa21f84fc33f45bca1b622367f3ef3d03e7cb0794332867d83ffca19eb3b73dc1f4e0139a21a09a0cfea8b7e19f0dfd18f286511b117b34ceddbb73a07a09fea887e13f0cfd16f286d888d965156c41f6e99d827d85a1bbaa23ba07cf0f5dbcb079433387dd0ca19affa7e0fca1b661ebb447bae20f3bf6e7413419fd516fc33e1bfa31e511b117b36efc42670e19dbbf10c01b7511d98edcf5e945b7301694541bfd518fc37e1dfa35e40762336759b39d28a837faa31f86fc3bf46bc80ec466cd339d28a837faa31f86fc3bf46bc80ec466cdf39d28a837faa31f86fc3bf46bc80ec466ceb35fa8be1bfa31e4076619eb5e7adbdb39d28a837faa31f86fc3bf46bc80ec466cc2016ebbf4e75f7ed436a8a7a0ddbd0708ea40bb07f5d046ce766a8d6077c551cfe8c51ca51e7340ec4728dd9d677a05d036ce3cf3b3581df0f463fa31473ca07623146ecdfa66b3cfc3586703e1dc0ffe51dc8d7960f28cd93673acf3f0d619c0fa1381dfca37985e583ca3364d679eb540f7484f0366ca05ce83a83ffaa39f87fc57f4a3ca076237623b6639df9d07507ff5473f0ff8afe947946c111d04d33b73a0ea0ffea8e7e1ff15fd28f28d8223a096676e741d41ffd51cfc3fe2bfa51e51bb11db31999)))) (branch 56 (branch 52 (branch 50 (branch 49 0xeb7e9f03b4cec1f9d0ad0bff54b3f17f8c7e977947294d896d959e7d73fedde8dedbbd1bda70efb3870db9e83902ec1f9d0ad0bff54b3f17f8c7e8d52ef281d88e529b12db3aca05d03b3a0fa15fea947e2bf17fd2cf281d88d51db129b187baedc76e502a067033a425077f546bf0ef87fe8e7940ec45ce130ec46eceb2815033819d21283bfaa35f877c3ff473ca07622e5c261d88dd9e43ed86dedebbfadbb32817642674b0a0cfea8b7e19f0efd1af281d8c287ec45ecc31088176586741941dfd51afc3be1ffa39e503b03d45ec46eceb6586d86502e5095ce961419fd516fc33e1dfa35e503b1850fd88bd9d70ce7484a587f50f7eb0f867e8b7961d81fb103b27ae9cc05f5424d9c2cc3bf4f5c3b28b7b3088a81401940b8671f5da817f9fc45c76e77b30803bfacef6610077ccf5ffaef40bde59844540bd6dcefd3d6cedeb87ae9efd6dd9c3d2c2d0cdf9fbf911ecf0e3f3dfdecf71bf5cca05dd79676edb303b70fc3a74b30b0be0ae02fbd9877e7df7e7a74d9b386d18d35b3870e3d066cedc3b0d6fb7a6d1bdf8f71cdba74d9c7871edd3871c1de6defdfa585a1eff6efd47c61b8834cda43bfaf4459e3f08f24acbce0784dde89d49d9f851de8a5979d4e5515f2a0542a9deca214e4abb2ba2c52d153ccbce04265557e5aabeaaa2dd9773cf7502ad68b955fbe5eaaa2b7b350aa6d8acd944ea8b514a9608cb 0xfba2650aa4d8abd8aed8a8597f3f22fd40aa762b76285e545b14fb14db14ae24336915a479d12d1332fee89d4ab2fe7e4dfa85512a579526c533bf0ff866d22ce88e89597f744ca4597f3f25fd42a91e545b14ad66df36edf8453bed23c096de6a4689a89d97f7450a6597f3f27fd44a91533ca97629d5076242425b1ce744744acbfba26522cbf9f92fea479516c52b86b3d6df36e7960f36edf6473892d1329165fcfc97f523ca9550f784a0769e583cd66dca85513ca836293663950bca83667e6544f2a4d99f79b76d42dbe6df5df6f7e1ebbf4f8a49c08739e68886270288f84acbcec32fee89a549ccb8a2597f3f23e12ff2a0e527281513cb07950ec52b8e73a21189c0a22e11b2f3b0cbfba25951732e28565fcfc8b847fca8b942f2c1e541b148cf2c1e7b219e88add11ca87997142b2fe7e45c25fe549ca17960f2a27c2205b4f2c1e6b206a81e583ca876799503cb07950eccfbc81bcb079d149e67a5367443444cbfba2350acbf9f917e0aa85e541b144c53673cd108c4e0511708d979d865fdd12ca8b997142b2fe7e45c23fe545ca17960f2a0d8a471ce7443444cbfba2350acbf9f917ea179506c513be7960f35f338799e583ce3f33cb079d087bcf5eb691511a8565fcfc8bf50bca8903e9ebd6de744431381447c2565e76197f744d2a4e65c512cbf9f91f097f9527289e583ca876295f08866d3cb079c) (branch 51 0x7de6974cbf9f91fea279196b3cefc3df4ca81e583ca876639e583cd7cc81bce2a4bb36ae997f9d7bd8429fece88a88d97f744aa0544b2fe7e47f8caa0544f2a1d8a4597eb63be27b5d675b79d2fbdc67b960f2328eb3bec8cb443f8ef7b8cec65fcfbfff5d733ca819df6475196ee99b575d2fbbd10fc8b3a23a2565fdd13287629165fcfc8bf19475506c50bca8b6295acf5e6ddbd359e70dd9e9756f4e74bea2165fdd1128165fcfc87f19540f23bb142b2fd6c7bc7d753ed7d98ef699e6b3ef232efb3d6dddacefb7ccf2c1e6dce9f7eb6f0dbba9fd9e2eaecdabe65fe6ebfb4845f675d1718731e5408bb445446cbfba251e544b2fe7ebffc7517479e540a87629165fad5c0ff865f6699b57dbaff31d479a5f52fd97f74003cb2fe7ebffc79e47760fbbe73a5f52fd97f74003cb2fe7ebffc79e47760fb4be9c3d2ff91e739e6475f6beffad597f3c8eb4be9ebbf4dabfebec007bb91e47d9ebcb079b33ce73bed5ff23ce391d7dafeacbf9fedd47760ed7e01ce7c8f33d45fb0fb8ea3e81f68b8bb3d2fad5fe63cd00510b2fee88875502cbf9fafbf1d791e47f62859b57d86d5fe1ce47787bb91d479a5f0c4e052ff800cbcec32fee88647f99707965fcfd7fc00fe47f879e583c8eec5033d6d5f62bfc403df3ceb9c8ff723ed108c4e0511708d979d865fdd12ca8b997142b2fe7e45c23fe545ca17960f23a8faa0d 0x8a4697d38ed00e47d9e583ce738f9fe475f71deab559979fac5167ddb1ce74be189c0a00e10b2f3b0cbfba22950732e0facbf9f807087f95070fbcb0791dd8a17addc3beda03c6163daecdbb76f960f33cb0799e583cfbe9c7d73b777b445d9dd7c33aa7a00b690b62034223adbde80597f3f5f7e3af323ea4165fadb4f865f64f48ad34be969e65c69597f3f457003f91fe697960f23ac8cb8e91522f565c17d8cbf9fafb801fc8ff0ebcb079697e8a9de32d9e2fb7e63bd3bebccf3232d6665a519ed3767c8cce579ce9154be65fdd005bf23ab2fe7ebefc75e6db4ec1f6ccf5ca2adf9cc65ce97c313814b9e0032f3b0cbfba01917a8ff32e0bec18597f3f5c7173fc8c70bbcb079694776201fa2a7a8cb6ae3317eac8cb6fcc8cb3d5a5eb6422d767960f3e2282add6da0fc56465caa7960f210cf2c1e67960f372a6b3ef6fa81a32b1de5ab634ec9b7d40db7cb079c73d465e5ab679cfadbf33d40d63bcb4ecb33cf7cedf79b6068cb6f9b33c8cb6f7e9eb874cb1de583cb4ecaf991979b73cf79e583cd640d63bcb0799e583cd9ef3cd70c81a32f2d5b3bcf33a70cf3e6b3d7a8cac77969d93cb079c7d6de9acf5e71cf38ecd67af38e79c359e583cf9963bcb07969d9de465e583cdc8aebbf4a7dd36ecdbb7a70db65f069b3bf1db65f06fd3ebd36d97e65f375d3e6db2f9b4f9cfaefeb6f545a3d4fba2af0cdab8e9)) (branch 54 (branch 53 0x72cbce774beee2ed007c047fb2089ef3420cbfba11406c47acbf9f808bbf8ba3fb100f22e8c23aa0d483767af9ed709e9c0cae7b5f50032f38100476bf044f4e07621cf3dd1ed080efaf888ed11fd95f20f627bcd0220208cbfba011fd890d883597f3f00fc63623f60fbc8bec1d500b2fdde6970cbf9fae7f1879176b3ccf2c1e7acdab8b5736afad00ee2ed00fc132209ef3422cbfba2041ec482cbf9f827e80d88379174611d47d47a9f7eb89e2e6463bcd66b33bf7f5de2eefdfd2e37cdab918b79ed7c9e9c0c807603408cbce04104057e229e9c0ec839e7b8c36d3ed10203f7c850144ff640521b13de68451f0465fdd0820f6283624165fcfc13f1fd89fd88379186d8eec4028f775ce19ebde97df00c80a7bcd0232fee8407f620d65fcfc03f1dd83ef28051efd7d3ec0331fe9f7ac8eb87d73d5979c69eb745fa53beb45c639d97d68075e807a04b79104029ef3422cbfba20482cbf9f88fe3ea41e4751f500a0d47a9f42badcdcbeb803bd00fc132209ef3422cbfba2041ec482cbf9f827e80d883791d47d47a9f6ece57c9ef3400cbfba011f597f3f00fc7de4754034be9b7efcdb9ebd79b7dfd73d778ebfe1ef3bf7dbdb771cf4be4f4c5b2009ef3402cbfba04402cbf9f80fe3af5403c8fa836b3d79dbb71d67af38e97d3efebe583cf7f5cf71d7bdbeb7775f62013d72029ef3408cbfba1041acbf9f827e83 0x794028f5979d6f5cf5dbb71d67aa7a62dcdb9e67960f3867960f359cd3d1aa01d329e9aa5b4f78c0136a0fbd4413c7b11db8f7ef47f72cbc493d1241a8f520da0929ef170832fb32237794f4e5241bbbfcb2f14df7653d354ea9ed9cf79e711194f4d536dddbccf2c1e7cca7bc6dc90729e9c24fa2fc90edf3808f441ca414fbd7ccf39e99b446eed948772c1e71db9dbce7774ca7a6a9d76f5e67960f33cb079d3e653d354e74cf2c1e71e994f78b8477e7d794837653db39f33911bbbfd7ebe583ca41df3911e520f5dba679dfa74e73d6ef3c11e520f5df8e79f33cb2fe6dcf3e679ebbf365fcf7ebbedddd047e412cbcd5197f17500f08500b2f1ee6541c80e9e6597f1bf9ab216406cacb2f35465fc5c914032c87202bd77ce6c8da77a0365a91fe597f17500d53f8901dbeb3cd594b77fe6eee92fe5979aa5d1779e66799eb779c7d6dd65979aa5d9ebd714acddf907bd79f087f9bbec8b350f5d9e6b3eecbcf1329de256597f0807d917fbfaf2a177e3feee1feeedff1e1f914b2fe2b7679c66c7aec8ff965fc7097352757ab21d5965fc75653bc8e59979c2a4af5965e6a9745ddd7bc8bec1c590ef33bf9e97ac8775b7fd5256406cebbeb9a0366e27fcdd651eb86ace5901b26bf4ee84b3be45d4029077f5b7be42964595032a27aff214a01483354ad920cfae7f6bb4f5b7d6dee8ceb6eefaf4ddd376ded65f75a) (branch 55 0x92dba6eddbb9e9c38fadbbb5d37591ed4589f6c21c73691f5e89adb2f39dd93fbb2f9b7e4a13de68a597f7454a8597f3f29fd4aaa1e544a955336d4eaa5b48e6e26b89d4b6b8a3bd14fcab2569ef3458cbfba2d54ec55acbf9f957ea654eaa362a5e54aa99baa7554ab1bb2d536eef44df27c9427bcd14b2fee8a94db150b2fe7e4ffa976299e5abca9d54bd66d26bb693ddb4a2eda53772549ef3456cbfba2c552cbf9f95fea7550aa9e54aa9954aab5aa24a2ed08e89a6dfbf36e79db3d7af3a7d73dfdfbef6a9c652bdff96af3a135bdfd6db576929fc75d33693ddb4a2ea9aca7b77a29f9564ad3de68b197f745aa9d8ab597f3f2afd51b152f2a654ecb579552ac77975ead973eb427c736fa28c94a7bcd1532fee8ad52b2fe7e55fa9d54bcaa1553eb9f76af3bfadbdecedbadbf5cfecbce375b7b77a73d589ef336945db4a7ae2556fadb4f43ba2bb7ef92cb7753de68b597f745ca9558b2fe7e5bfaa1563ca9d54b6d54aad56aa0eb72a0cdef89432f31665e15ef9294f79a2a65fdd15aa565fcfcabf54bcb54694eb579542aa5aa7aaecedc94a7bcd1532fee8ad52b2fe7e55faa5e550aa9da1d6a57cfbdbc94f2a86d299e6ecf5ebca7a634a8e9f7cf9d321cfb57ffc873bfdede9f15f767a29d0a9979c0c4ac7ad95faa55529ef3458cbfba2d542ab597f3f2cfd56f2a8552aa91e558b2fccbf89e583cdcbface 0x4a795433cddfe479f71eeab2b665fc692afc79a4b4fbe57fcb0791e6ded9e739f7e7adbfe5957de79ab1adefd6de887f338a5adf4bfb79294f79a2a65fdd15aa565fcfcabf54bcb2a8f2a8554b2f3adbfadbdec5b79acf4864f4c593d316c7cb1594f4d3b960f36e79886e583ced9ebcb17b1db9e583cddacf29e8d5886aca7a6a96d3de3d52dd765fe9f2caf7afd52c9e3d4a7965ce5978927a243cb2aaa1b73725b6b2bd9f39dddf7676f37676edebd799e583ccf2c1e7cca7bc67a25baf7677672cab3cb079d39cdbdbcf12dcb2ace965fcf3a7ccede597f377adb6aeb52d594f78dbdaffd4a7965ce53d3943caa19ed7f9f23cddd3deb72feb29ef1d53db3252d53d5ca7a70950f994f78ebccf3e6b3cf9aca7a6a9d76efe6ecf5ebcf5baa0eaf99d8a74f7677672c1e550f5d39b2fe67d7a14d653d354c789573d552dd9ebd79ef3ce3f33bf9dfd7bcfbf3d6dfcaaccb2f35465fc27bc3578e6db15e15b15f2cbc7b995573575a572cbf8c6cabc2c65565e78a557c9ef1a59798d5d965fc27bc35780e479ab2fe3495de34cb2f35465fc3578f2cebcf33d7c5fcb578db5ef2cbf8dbd1666abe1eeef2cbf84f78675ab3bdb67af91ab69965e6a8cbf86af18f6cf54f44b78a59ab6317acdb965fc73cdd415bde79ef29ef1cce92c7c699e679e96b5965e6a8cebcb3bb36cb2f354675e6de9ef5965e6a89ef0cebced9e76))) (branch 60 (branch 58 (branch 57 0xd6794f78f36653de1abc73cf37653de1abc073d7965fc692cbc4b578e59d79e74cb5789de85b6fb329ef1ce92cfc27a7eaadd6df623e5979aa32fe1aa7e98bb3962ecacb2f35465fc6cbbd2d5b18acfbeddfbf7e9b3d7b8d7313d4b2fe25979aa32fe2ce9965fc4e9965fc59965e6a8cbf862ac5d8d5d6f36fb4f5d39b1767aa16ccdbd2cbf867562aa95abadcb2aaa54f78d25af899502a974edbb6f7aa7a59d7e909502ceaa966a91b6399675fc0ad36fae9ffbddbbb74a8acd53bda7adddfbed4b7549daedd65fb6e9dfa597dcd5834f5bbbf7efebeaa3db6597816abb3556610a704cf994acd53daafaa57c32f9baddd395fa7bcd01b2fee81904b2fe7e07f85282794ac512b0291e50adaab94acd52e5fed4af8b80f6e4193de684997f742891597f3f12fc7941291794ac512b38485526dd94af84acdbb2bf4f79a0365fdd0320965fcfc0ff413ca567287942ad53066a8b354cfacdd94acd536a57c6cbfdf9034f79a0665fdd0921565fcfc1bf42bca5628958d0f282522b2ee9965fd657e9ef3406cbfba06412cbf9f81fe82791e50ad9e97f2959aa67a72069ef340ccbfba1242acbf9f837e85794ac5104a454ac482baccb2feadddcaaeb6eef2c1e4299d3ee14fb55fe3ddc853a73b7bf34af595ff86a52bb3ad994acd53daaed5fdd0ab65569ef3406cbfba06412cbf9f81fe82794ac50790a50ab53a4cdf56ed 0x997e9ab25b425ac55f994acd53adabfbb9034f79a0565fdd0321165fcfc17f423c8f28250add94acd53ae57e9ef3406cbfba05412cbf9f81fe82791e508e9d3bf3d2555badb94afc4af94dfac17fde5aa6a8d5e12be3addd80d3dd9e7d68143bd20965fcfc1bf41285794ac2908b31d6e5aa6a8d5e19785640d3de681597f740c84597f3f05fd08f28250aa567a806da672a24f79a0365fdd02a0965fcfc0ff413c80a8466945295f1a73c81fafc05b7ca094237679db3ce73ced9e679db9f202d01fe84e901d8cbf9ff80bf06cd09dca099d3e40542b728bbcb5784af8f00d3d34aff3a050e8520965fcfd5ff873ca5670904a11a57ca57c7af3c81fafc05b3ca09423b72073cfc16730e7c06b3a7342f077559ef55941339c8728453de3bd652be39b33cd95a78efb74ce53e9ef34af65fdd01872cbf9fabff0e796794133e27eb3ff3d6cd7fcabd9eee64394f46b04fd66dedf36fc57eff3d01e4152b0ae7d41b9eecb9c8728450adaaf9f5aabd22adccf2c1e6ecede6ecf5e67960f3a66db56eb7cf5ef3c877779dad531ae7bcdbd23db3af3a679b39cdbf3e78afe439df3d597f3cf99e7df4cf3a67ab2fe79f33cb2fe6ee94af5cafacedec17d8300f213b94228574cb541b9ef203b39b33cce4179e508b2ef7acf3603567cf817ca29bb3d79f2d4f5b7805ff2cbcd5197f09ef095f1cb3cf0499e51f665e3dccb54212) (branch 59 0x3ccf75b94af841fae6eb3561e894dd965fc75679e5976597f1ccf3a65979aa32fe13de1ab773de53de12be396791ed9cb31da647b672cbcfd55a2d3cb7599ed9362252bb19e6b2d1ccf55a167b6257ae44ff2cbf84f784af801439e43965e75b990eeef29ef095f00287203b3965e51aab27694235965d4f78b245786a6c47ff295f1df9e6679bb3ccefef596a7bff295f1bfaffde52be391e79accfbefb129fcb2f35465fc257c4a56192cbf8eb77ca7a7eaad966a7482592bb3d51b8674d9b2cbf84f786af03cb3ca294af5d96af002872d0a7bc592a3c353666597f0d5e1985b96a749b56f3efdfbd515d2cbf81e7e89eb29ef0cc36db7d77c329ef0d5e19e6ecb5780e53de2c959e25abc27a7bbf67edbf047cf5eb64aff1a496b7bdbbb2d44b51d52b3bd765a8bbb64e1fb25bfd65cd137d6dddf5dd65fe5b316db6da5705db2d9e997dd6fa9716bad9e92b82eef4ae2b3d7bb31d875501d288a068baa071517796a9aa0d295f035e33a5232fe7ea5fd91f408f2958501b6a925aa6a834e54a9ef34af65fdd2c83965fcfd5ff873c82222dd91a72a54f79a57b2fee9641cb2fe7eaffc39e4111152b3064ac592b33e1af1765aa6a834a57c654a9ef34af65fdd2c83965fcfd5ffb239839e52b3940888acbf32eb545b4cb54d532a54f79a57b2fee9641cb2fe7eaffd91cc1cf20888bd76d6799e583ce99ca953de695ec 0xbfba59072cbf9fabff0e79044454f45acf503eacf36677e5489ef34a565fdd2bc1165fcfd4bf823c81a1cb53b672a44f79a52b2fee95e08b2fe7ea5fc11e40d0e77ce5489ef34a565fdd2bc1165fcfd4bf823c81a1ce19acffc527d4b981f73234d9cc111aed3de5aa6a94a465fcfd4bff50479036ecb54d532a44f79a52b2fee95e08b2fe7ea5ffa823c81a1cb2fd59e70d9ef2d5354a5232fe7ea5fc11e40dc384b4f09541bc0d6ceb865aa6a99e5489ef34a565fdd29c1165fcfd4bf823c81a0ca55dd493952a7bcd29d97f74af06597f3f53fe0cf208873a672a54f79a53b2fee95e0cb2fe7ea7fc19e4110e53d92c9dde997987257cdb51fa65e5a6c20764ae44af896af8d5e533ea2906bc61c7efa46a19dff1ad959fd90fdefee03d65abb08d4206a15ff3ed2203d65abb0ffcc8d42190e9c76eee14ad70a56a95842577738a47d72350a65fc27bc257c01a07d32353124ac23f65ad2352d525610dd64ac206badfae46a6bc9599901a07dfb2d64ac22ec81a95845d91a94980d4ac23092de12ab578c323539c95f006a5610957ab2f30eb27859abbd6d5e52b1a66bd6a8f3d540a32b3ab30c4ba5614cfa35e1aa34d508657d6a991240163a3c80b488ef2d50a6a46bc63e5bbccb54ce9a9e583ce996a79eb3cb079f2cfb2d48d78e583cb779c32d533a1af1cb7794af6d9ebce7de46bc6dd3cb0796ef3a70cf3235e)) (branch 62 (branch 61 0x3960f3deccb54e10d78646dcb779db2d534a646dce19e67960f3de5a91af18f960f3767960f2c8d9afd6a82da8428058ab3cb1da434a7a14cfadcb30b2f08d329e99d32f38ccbc2273b329e99d32f38ccbc2265b94bfa69f5aa219b520aa54520687fad51cc92c2a91622d8b20b2cb15e9096a177e50c3510f74ac43dd2b10eedd5d3ebf3ddbaadae3f79ba2d6d6daddd65fd81fd6b09ad9eeddcd510d6135e659f5b96d5b7b584d658b3aecfb3852b308c7adb96d671ddd7afca55bb8fceb60ab3eeb09aeb09ace1d78f74361c7ef9ebd3665b9f7db774eb09ae3b2957584d59fad9bbaf584d71efdba74edd3efadbab2daedcf4a7abb77f9bb879f3efbfcb54e66b09acb171f9d696aa7aadd5662ac7ae3dbbf5ce75ef9efd69eaea8609aa7aad55662bac26ad5502ab055975b67d18208dd0467e0835044ac11aa08cbc13d11bd24624af49cddc3e7fefdf4ddc3bfcbeac2fb2ebc131ed7925adefe5f65d78277baf04f3bffcf6e52fb77e1bb5b938f18c13cf336ca7fdfea1daf0cf1458a8eb9e7c5276a501ed3671fade66de29f7e9c7cfb5402759c2f336ed53a6cf9792f2caa81fb4d9b3871ffb5e66ded5fcf702ed964f24b58f0d427b3f6b3b387be56e25d871fbfb82759c3dea2dd8d9eef398473cd8992aeeb364964bc3df05bd8b87f3ed7517f67802f21cd4e77f5c02c82405b82c679e4a6bd442ce9822f277d 0x9e681e7929ad04ace680e7918fb948762222dcfb30149cdfcb8f24659177f3ec607bd6917f5df45fa02d007378469cfdf421ff423b2f0c79c0e1224fd67aeef84a90e7d90ab3457ed23d71ea8b57e570b192e64ae90cc8acd3ca43d242ae3c94d642f0aa7d3c92d6379115a7979c4c7e5fce95155cf284f497ef82bec9d2fe7cb8a2ad16a2bb1bc92d794073c88ac8aaf94073c92d3ecc97325e992f52c9732574555cc2f22653c919242a91afcbd59de557ea5e496a70beca2c964b992bcbc9196860fe7863ecc9e46b27867866b0e784738de19c34f7cf86bd9b59b37565558d786546f85e118d1fcf231b7bad6af0ce1b2daab2abc3343357af7c4c123eb0125759fce4de6ccac3b863efea710e5e4efac3ac3cf2b8ef0e545e95fcfb313b565a45baafe5c79232a3c7f30f567d9d868b0b6063f3e99abc94d587f85e18f38185fdc60169de546bf9af648beefd5345c555f586b67cf7cfcf9cec60561651d57d5728914545a7631eb3c92d7979115bca82cb6eef17eb1e71e496bbc2158f1015eebce7d908ecbf95c55c5cd618ad7b1fef0c7f3e5e45be51dd4755c555f5b0c9fcf3e1b28e8f0ce305dfcad6bcd1b63f2f0ce306b5abc32c3658af7f0c91f65cfec4416167f3c3ac184c787b6157df963cfb230c40f2c6bf60880b569815f53caceddfbfbc34cc84ab8b9ac3f20bbc893dd713acfe7bbc8b7c405c80a909) (branch 63 0x558d7060d92592f8abd8fe7b9076f3cb25e192f4f0cc2c92c97857642097bf658b7b2e7f785ebeb7a9c212de720ac95192f4aab2ca8fb3d4af1896673ec1aca8b9a7ba06d404425b13a64964be2b762c97f357846364964bc2b322c322e57be4b57b67d9e17096c5059e7028856545673ecf0c592592f8a2d8b55fcd118951e11cb25e192f4a2af964964bc22b228f22fb22c17be42d0765bdbb04596ca23405881b2b688ae7d99014b5977ea44b87acb5e41d7eb354d95565173eced7ec92c97c59ec40ece56be39eec92c9785a6420321059079a5f8cd96d641fefae92f65e590741eec81324b25e149917f91099141904b23de92693d8bad842ec406c7f3548645c6421322b3228b20ce46497bfd262fb123b11fb15db3f16c8afc8b1c8abc88ac83d91925cbd272cdfcdd662367be0b7b170fe7daea2fecf005e4024539dfd701320b02f41019e791c0bd446ce99b04b3cd07cf238168296734073c820fdca47b11216e7d980bce6fe5c791a0b230fe7d908f7ed3dfbe8bf405a00e6f08d39fbe847fe84965e18f381ca5bf67aece1f09523cfb215668ffda47ae3d516afcae1608e448e647e69e523f923571e4702c886154fe791acb1bc85bf4f2f3898fcbf9d2a3ab9e515f941df0b7d93a5fcf971475a2d47f63791acbca039e42df91f5f280e791ac9f664ba5c911c88fab9871bc8d0491aa4ebf2f5677955fe9791 (branch 64 0xaca70bec85823930bf9d164fe7861eef208853c33c3157f3c239c6f0ce197be7d99f2b0e78459d4d30e3e1ad1b61784634873c820edeeb2abc33866b5aac2af0cd0c4457be2b249fec0515d67f393686f6655fdc30f7f5389c0e6c3ac3cf2b8ef0e547f8479f66276acb48b755fcb8f234151e3f987ab1ecec3257db0fcc261f55e4702b0ff0bc31e7036fbf6c0005971cfb3ea147da571997bfbd4fb6f9959f00764d00ed8c7bf798a4f2b6fdde1bd9717d5a60547459f631eb3c8d65e5e42dfbca8acb5eef17eb4e71e46b2ef08d69cb3af75e73ec84965fcae2ae2e6b0d565d8ff7863f9f2f21fcc405c80aae2a235b0cdfcf3e3044051e19c60fbf9206bcd3058fcbc338c2103578658c12c97bf86690b2e7f6222b4b3f9c0eb6e3dbdb0abefcb2e7d918620b9655fb06b3b569875f53cac6ddfbfbe4cb6ef9212b0fc84aae6b18820fbc893dd713acfe7bbc87f310d721aa4255655c1840eb2af63f9ee4353cf3b5e198426caec841af7ed54b7b2e7f78af21edea588ab79c85b3d655597b67d9ea9fc62599cf95adacb9a7ba0ed408425b12f08b2b762c17f357846307b2b322d322b97be550afb3ecf15225b145679c0a2300b03f3ecf1420d651ec2057f34a712a3c239fde100d5f209647e4203210f90017be54284b2aedda940ed4a4405882b0450039f6654e97b2eed225c3d6207812bf54aa6ccf580f9f6769f0 0x2b2c7620f672beb73dc06cb3c843645564679a4f8cd96b604fdf51282cbcb02519eecd9db29322ff222b228b204647bd2792db175b085d80db1fcd52391719084c80f900f200e46757bfd3c2fb127b121b03b67e2d904722cb204e400c8cf646757304f4bdf44fedf3dd9e6943f5100766cf2f7a4fbf9a80e46797bfd3ff806467972ccbdde50eef49ffa8737bd289fcd403200af7fa87f67b2002e779abdfe9ffd9e5c7bf69f9b357bfd43f802e6f9cdef4a17f35005eff50fe00b93eb97bbc319e627de18e4b8f0cc5433b28b7a7eddf37beea3d762935e7980a06bde944fe6a0480af7fa8bf015c6779e6ed865eef28766f7a513f9a80af7fa8bf015c794d9efeb9eef7d6f0c8a2786392e3c33c51cfbbccfb37be8a4798360a5d79822f7a52bf9a81a08bdfea5d7f81bac1170039e6ed8e73daf7cdef4a47f35035eff527e06b8f29b3dde19da9276e762977813b29f4bdf3b357bfd500cfe088320eb805d86297753813b737bd2a1fcd41d7bfd51f8320eb914f9bde951c54bc31fcd64239c075eff547153fc84703ae639025ef9bde950fe6a0ebdfea8fc1d71e6ed3b73dba7d7150f767500409037054cbdc09727f0071554bdd9d40d7259d409ed5f2cea0081332e22edbaca7559ddb37592ebd6f76e8070975cb8b38f9f3eff5d59e2ffce0022ebdfb0416a780bea162febce4304a82f47d9ea218dc823dfdd075c4))))))) (branch 98 (branch 81 (branch 73 (branch 69 (branch 67 (branch 66 0x4849165fcd5e118c4916522bdf224fb3c1479c0a1748f3ecf060597f3440f08e53f5f2248b22ea5d7be4605e88ab761744093a25f9f6645245b9155f908bd11f64ff3ecec4100f3cf716521911ed00a2bf7c4115440766248ba8bc896c8a0c8f7a598b293d8fe6a2ca47227f223f2092f7facd09b3f1645d41e44be44064125c8b3bd6f37ae191c576cec036023dfc0581778657fbc41fcfee622201027f38097053d79d71f05fd7d8c420f37ebe50957d9085095f91c24bc96b0abc2baf7cea97aa46ae412f3fbc32bdff7f3deaf087900974aaaa5ea84ae057c2cf0b52d6ce85d530efde18fe785c96af7aaa61ca9a705d595786605b2abeecb059402937dd2f06ae62ef829cbf9f978b280552f955f7ad2367154bde15ab956f765d797f7fd52f860a9f1fabeb9308638dfcdf705e8fb21924d720a2ad4b777ffdeaadae22fc2cf77904429e18fe6bc2ef778463955f66fe6afeeafe5c4b2f7c8bc2ce5e712f3371f67869c3579045a9e7028da1bab7b95955c4b73ecf0bb86683f1ece15906790442b379070db37904429e18835fcd1cf0ebdde11c3b5bd5715f322dc2fc80e41f2cbb3562fe6afeeaa3d8b47f7f3fab1fd58b82c8ba80523915abdf2250905b901c83eee835c5653b2ee19a0f37ae8d61c0b7203907cb9ee7ba0dcd58b8a2b2ce891e7d992386883e941f2b6bf398742fcbae5a556365a73ececcb87683 0xf0acf193cad5690e41aac6bc3d41f85a5387cbbaf7916e40720f959cbaeaac9fff5a22ca0154e449e458b4290a85b901c83e5672f3af32daadfdf338762dc80e41f2f7aab1bac6aada24fb3917e58556d55cd5c1755f916b917191ef4b8e1720fc2cecf0c506c516c7f35916e40727eaabaadeabaaab79c16500a5f225b22d322cb20baf7fae192f290d8ac7e0922dc80e455559ca3aaa6a2fc2ca014264556448e449e4175cd96f3aae2fea0b7eee17bf617e08fa896451f64b9f17f7a18c481fcd5e118d3ebdf240fb3c2179c0a234ff3ecf09108bf9a2a78470ad535f22ea1151af7c92246dd895152828a3e7d99219427246b0b155ca9af65697d9cf3dd08a5b22a9a1748faf8c246896ecd279145915791ef42484541b1fcd508a7f22a7225f22457bfc4921b3f17508a2b228f225b2245731cbdf55c66f7a057f35422f7f82fef0c17508b9597863987379362786565efadc9731cb8f0c7be0b89bc16f0bd847ce7deb77ba41a12f8a247b37bd0ba117f354228a527912cbdfe17fa1148291c88a5cbf3e5ef905ec2e845f64124557e28fb3b17e79ee96685d15fbe308aa25bb349e47bd05a4763f9aa43225f22297bfc2ff42644b64452e599bf782f7a0bf88e6f7a127f3542290c8915eff05fd159108b8f7c82cedf37fcfee4ddf3fb9eb9bee5fbbeb9d77de7a908cebd702de45569d6e5e23775e225378a5c2faef) (branch 68 0x18bb6106b9ef7f34b2f7a214bafe6a9753ea817bfc83f49a9753eb9876ddd77e0a6a31a9077a21f91e6f7a244ba9f5fcd52ea7d516451af7f91fe9753ea8322897245f9e73b0cde317ef21cdef446fe6aa0544bdfe47fa5d502a25cbb3a8c6a439bde88dfcd544bdfe47fa5d502a25c79f27be4626ff7bfffee4de43fa81736cfee421fdcdb3af0ebfdc847fb9ef3aefb9adefeb9d7defcb97f0a43d508cfaefa5df7d6e61cf5cd9712fcf3cdad07deb9bf7ecbcf525d48337de60ce6d9b337d20e737f5bcc09c9482e5fba9feb3e104ea497155916ef7bcaeed858f7bfb16ddc0bafdfff351aa9558bde891fcd554aad51af7f927ea9554aad56aa35cdb8df2575ebc75bb548f3ce7673b6fb9092ee1d7aff736ce1d7aff7145eaecb9ef3b6fb97eecedc08fdefeb4bc135ceb41f397eeebdb6725537592efefde57753ef9c3f2c95572afbfc2e5f857af6ea59fb98616edfdcd78174ddbbe1821327eaf5cbf3fb93fb97e7f731fbcb88482639f5a7dee90c97eefee5f80bfb9efe66fb92e6bf0c218ff7d3edffdcbb3af5fee7bcebbfebbee4b9670cdfd6e5f971efeb9fefa7dfde7aa1963fde60ce43379155a75ddc7de5cbf775aafaeedb34593aefcdfba9153eaa5f7bf7efb9b73c38f1eb9721a6bd7adc972fc354fae2a7a1b5c6f653ea5f239e66fdf48aa2c97dcdb9dfef9a5f9f72a579cebfebdba8c20fbd73aefbc 0xe50ba9153eaa555b7824a7d55b38675bcf127d54ae5f94fbde11eb79fa73fc7ee9171ceb79e217556b93ef3a9c3cfd0bab7b3929f73871ade7885d4fae5f979fe7245d55aab5cbce6e3ad7aecbc93f203b6edd754076dd7b76e3ef86eebb806b29775e8313a9de1bb393cbcf75efd7b71edd6baed8fb53fc2beecfff79f3df3cf0ffef8def93f7d9e300f3814c0afb9f678c12f17f34c1bc23920abe574af15ea40af7cb05db074c22f28bfa103cfb32c04af3882afd8520f9f676c32f1a9074e7bae95e2bd485698620bf7d8720a842f66ba57a9019084c8f7a3b5e2bfd8fe6abc57d9083c843645d2f7f9dfebc57a9039085c8ba5c11e7f989dcde7baf6ea7d7fbee7fb735f2f7a3f5eafe6abd57cbdfe7ffaf15eabe5cbe93f58675de29af37bd1ebf9aa4d5e2f7f9efe93578b9767514d4f737bd1f3f9aaf57bfcfbf49abc57ab95971ef9149dfb6ffffb90f70f7d7fb90fb0e1fdcf79d77dc7bfae75f7d72e6bbf768fe7d7aefa4df7d6e61cfdf5a4f9e79b5dfdbeb9d7ade7a926af995f32f22ab2f9ce75eb7981392be5cd77f6dfdbe30137b03b30496826a2f852ddef87517bb8307aeffb613fc185d7f61b32052092117bd30efe6a402964865eff607f2054b2412422402e4ea2f3ab03ab059c901c40f3840240af7a6078c13c31fcd652dc40f38964805eff60592f3fc901c402e2eb9e73b1cebd581cdef4c13f9)) (branch 71 (branch 70 0xa902bdfec17e40240ae5d9cdef4c0bf9a900bdfec0fe402e3cf9565eee3c31ef960670e1bee6f9c3af5fee460bf72307870e1fdcdf3fb93fb9ef386fb9b675eb735dfbb37b0a96ed73ec5fd7af5eb9d77f6b9ab0fb6eedc37f3ed889d783139faf0629ef38b17bf1632ee752297bfd8bfc8848948b48a5c9d7ab13776e6442f7a6278c53c31fcd6489e70885eff62592f3fc911c442e2ff9e73a6989973d58a9c3877910cdfbb18bc3b71c6330efc6443962675cedc3b48770df216d3df6907927feee46135ebd7243baf5fbfee5f8c36bc18dd7f918b98e6ff6c6afb25ffc8c5cbf3fb9767f7192ef7f337dcef2e6bf0fe31a9fc5b48776fee6d921dc3fb93de75df73de75e1bee4b92e61c718ed6f7db7dcbf2e5f8c7ebd6e79971efeb9c3ac877bbcf5490ee3eef3067232187bfef22ab4b9ab23776d3253af6dff5ebc32482bf4874887d591d78f5b97e75910eb725cf79d7adc223b164e76afd49e471f779cde6cc93823cc6bd7293c9e67d7b48752d93d6e490991c49f779d6f30ad6e4eb71f766443d8bc617dd7f8bdd7eebbee101d3ade73b5607d77f6dff3eb9d6f394ba57e90e910922c651e79974922b98e75bcf110e922b97657e90ecfba8bd2fdef3ad74afd2219c39c2379e25fa43ae5f979fe7249164915cd595d996bf86edfbb7f6bc236efbfb5e118eeefc38f065e3317b33e6e66b8cdeace5ddb77dc99e 0xbd9ada4df5cce8f5847f4ffdf65febd39e7cf9273b467847bcfbe7f67fb93093ad3324e507a91a0a9317262b99369388f24eaf7a670797f352652711e49fc84daf7fb35f9388f24ea4c64265723337b3537b39b74edd37b3da67c6809b5ef96852fb3b68b8d1fae9a48d2937d9b8fb234c50d7ed3c6a09be28eafb3b6a78d565abad35851c3b92aebc6b0aaaf6d5c953d526d289fff26d28d2a1a68c4761374287f7da98d5157d528aeaec44dd0a1a145d9c937c53d5c26d29b23de8bf8d113fe1e1852ec7f35926789be2778a4a95352879c26526d27528f2151915cbdfe5ec979fe49be27f8aae57713694190a2c8ae5cdcbe6f66899b797be59eeda0a685f646889fafda37d9db49cf3dca369a427ff7da527e851f6651647bd34050ec7f35265b25064293213ebdfecd7e4ee428f2132b9af4c66b5ebd59eef4d07da1cdef4d113abf9a93a94190a15eff687f27527f2140b9967a7cebff4fee28edef3afceb7212397c8ef4a3e7bfae75e979142a65cd7774d124dfd64ebefa75b84ef67a56bcf242dafd4da5e6adac9d546ac6d9c3279439c951aa35cd58fbb66c682343766e68b7ded1bc5b5f7a690a1a7da528699942bde9a67f35285289293214abdfed1fe50a51e428973668a6f68ca2b5ed19456ef4d27da5cdef4d33f9a944eb293214abdfed1fe51e4289737c68fbd349f69737bd34cfe6a52642957bfda5fca) (branch 72 0x3c8522e53493af5b9af5f78d2dfb9a6d5a7a94a94cbdfed37e52ae3dfb69a34f7b51a353e3556357b77d4a74a85eff6a3f2a929d737c6a35e6f7a6a5fcd4a85eff6a7f2a1735ce5a99f24ff5dfb577359a7ffe77ffa6fff676b91add7aeef9fdcd9ae9bfa74e9fdc8d7e9f3e7f73d73bde7a9cbfa6eebd7777fab61373637cb0ed2b8e79ca2952a18d8e9979e6737cdd79e671656d7de75ed2a1bf254339cc94add929572f33dda65c64ff5ebbaf0ed3bd01935dc03b716ca6ff6d9edbbefb756d2eb25dbb6bb36d76ee784b2ebdb7b297e2cfa76e95c768724e4036d33bffdb8b1b9253b5efde435b3ed87be5af5ff5dfccb357090cbde8e4b64b85fcd4b649c4b8570bdfe73f96c96e970ae1727039baf049b3776dec3ae3af67591c567bdeda69def2cd4f6db536e23b3edc46eaa8bc59cae389ce7170938bde8338ce90de0b3f0f0c2192cd7f35921b8b3e2e6a4e73843259a5be445af7f86325e7f921b8b3e2d7917c43259a5b6445ae12ddbe6f0cb187d6abc979661ef4cefdb4cd6d67bd1bbf9aa2d55a59e45b2f7f9bfe8b486556939916cb9a65e08f3d5de833e599bde8ddfcd557916cbdfe59febd68bc8ab5c9ec328b04767cde30f547face5c7bd08719d7863f9ac90d52739c5b6447af7f88325e7f945f23f957911eb959792de72ce6f265cf2873e6c3a6750cd44337bd163f9aa2d55af7f867e8f516b8f306 0xacebd6e59cf5ebacebb37dcd39e9cefd9cefebb38750cbb7f4f7f7d0426f2cbaabb77a37fb0f9bde99d55badfcd556eb21b2138bdfec3feab6cadb210cb82fddae276ea59555af7f967eab5cbf0b1918d66f7a377f355b2f7f9bfeb65ca379d765cf5c95bf96ccd1bc61f6cfb8bf396739735f7d7b633af356d62ead9735edbf776d97f981bcdf798d5cd73c636eada5d78215bd9ecdb4fab6f7f3ccb35ef4da3f9a96a96c966bdfeda7e5aa5b259ae6d9bdb4d5b6bf9bde9b77f352cd2d52d97bfdb7fcb34b54b65c7cd5971e719ef96d26766db4e9ef7efe8dbeb92d7bfbfa5c8db6bd7777fee5f217d16bdb30d24b43bfeffb8577a9d3df46be766e2ff7bff96eb823c415bde6fdf72ecb8f7f5ce9db7fbed79eadf2f306711fd2e5fb3b4aeea109bfa4aac9ebbfebefacb37deffaefb9873973df5edce5cdb37cb36fb933af6966d9f5b859f3ce749007ae7b606f901d3ac856c929cf39459a8f630367bd494e79e672fcecc1d8c3105e885f44074966e99d785e7991eb823c47db39bf3aec929cf3c4e5f272d3ae51eb97f460f0ef79a7129935edae7df5eac33258aeef7876752db92fb35edd3776f8c84ded5eff6d7ef78c73ab6f7592e7826179296cf695dd7b718f596dd736ec970cd896fd382eb5e1f6dd5ffb7658d70e0de69bfafdb7ba706fb5ddbfef3995496c97697abde9ab7f352dd2e52a97bfdab2d9fcb7))) (branch 77 (branch 75 (branch 74 0x4b64ba4bb4bd4aa5c8d5dcdbe3c386cb25cf04d9b8c2f2765bf0dedd16dd7b7777796dd7d91c57b7975e67d9c975ce174bde9bbe37cf0c7f3592f79c2e97bfdbb64bcff25cf177c5d7172976974b858f6f9bdbab9bbf7bbef6379ad539332e556d9ef45cfe6aad5eff2efcbb55f656ae6bf974aa727bf359f7956af9b1bccdb4d55f64872a6093f119fdc85ca9c89074119bcc316e9f660de5ff724725edf6bccb94bb492b3de9937f3557a5ea492f7fb27fabd2ed4b58bd4925c48f3e6c8bcdfd648e472fcfee5f427abb3fb8c972f2daf6de0b54b73fcc45e6fa1edaeb78464c3d79bde8f5fcd578bdfe7bfa1d57abc5cdb37f596fd9bde821fcd50ebdfe11fa1d71f33ce3566fe6f7725c7863df21137592ec37dcbeaaf5667f7342b9bf7ff704797b6b33bff712fcaaef79bac9761bee5d972ffbcdff7aeb79daf52bb24a758618fd4f7deeebd73af0cdff7d7adcbcfbdb25ebbb543f59f5e0c9e321726b7877bd7b61a6fce17d9af7bc133ba47ba374f797279d1bc19c84f5896cc47e6b17497e971e69dcdfcb3f7eeecdf63bfebd354864195eff5d172fe5ca5da4f232b91759f8cfe323dbdbcdb9edbdbfb3b7fbb8efb238b32ed2f97bd381c705e18fe69c294854bee3039c48642f92fd7bfdc064bcff25df17fc5da5fae11fda38137b8376eeb23dcb864464ccc048fc8612f7a705fcd52190c05eff707f5f58c05c 0x7cd93f9d65ebb488c8e5f8df176b23385fb92e4c91ed3796490e73d737c88c8be4bb48ab6738648f48fc5991f908fc4f7a3f7f355f2f7f9ffebe5cd4feeaaed8c12d952c972e9bae5f859fb9767591f935fee7ae48fc9af6c9136d3fb9eb9791429cd660f7ab13247ba5e6ac08cddd3247b9b9aefdd2fb9fe5315247ba5ef290ab97d696b32e491eb9eb9d7be70e992258238e489670e7a670e3225922522ed962a7562eeefb98cdb7f1e9da45712c96291e90ac915c4b54b1affb7b64758f642f3249635922b8b1a90b5722fefc92c962dec5f726f25f647177fe7f2c72114b9be7562eeb25c47b245778c5a7f25fbbf914b9af1cfee799fdcc18b233d69f74fc1275e2c6cdf25923dbffb84577be1945d9cd7765c45e4f33749653f93f708cec729fc8e619734fbe1c69f827ba7e09efa675ac9f5eb7167de6564eb725c4233ad3f935e80b3aeeb25c42be56592fedf866321f25d64bbf217222d7310c587a9effb9080b17b90f93f73ccdf2c5dbaff7117d8e5cd7387690f935e19ba4b258bf0c4225464fc96c858e445ae6bba5eda67f736c962de0bfa11724b17f724b17f725cc7ef2e6fd258a54413cfbef92c5c737ec92c96291ef60a8fc97ecfe58e4422e492cde0b67f422e69925947e4fdc23df7f2056f3255b7dcef2e6bf33782eb2592c523d215425bf25b210b91cd416eaaeda06492c90aa3f27ee27ed247a8f) (branch 76 0xc8e11ef79d6af6fb9ef37f927d5b2967d77fd6e6d9d6f7c3eb72c10236ddf0cdfd6e23fbbcb9be5eee7997249f5cc324fab67ced737cb9041cc6c95b1cea404fab652ca7ed78ba5ace6e2f2e4b8b67ccad971efeb9bf258a47a42bdca9c8f395247b7d076df3ade799c455a7bfef3cce4b97fc04d36494c9657b93df1ebbbbf6e1d38e82e75fafd77eeddd3b7b92c96291e90a912fb90bdb6ca5fb1ebb243f6dc7ebbfb75dfe5c227b7cebf5eb21548e49734cbc11e08f3d4e779782392f0471f3639be4b242badc79a566f2af4eb48e4734e785e50ec6f2873ccd9230479faf39e17974b3c7dc9674cea2586523c44abfc92e2a79f363213d59cd7f04824bfc8e420bfac964b148965cef3ac9657f91c4ff3cd2a57f91cf5c970920aff26b995fe470b171ceb25923d2cf239b67592c91eb8f30297248f5c7cd9bccd8b382492c96793ccdfba4b258a42abcc97eeb859f4df2c5225972cc92c912aab23893eef37c964b16fb9a65c2c592592c571f37764ac44bde7d8a737c964b148f5276710fda04491e912b8f30248d8b16c129259225736c92cb93864965c23d8284b3adfe420bfebd7ebd4ab6eff5aa42c6a47d7d4aa6f90b623ecf001152e92c96291e90a912a29856f004ba58a47a42a8a5c978025d23d225452e699be42e611496485489514c2c11485514f79be2292ca29db37eb222c30911496514c31bec8fc453 0x866fbc00454ba47a44ae6beea2f5124f004bae6991161188b9cdf1152ecc33117f94bbee2de8b171cdf78025d259215452e6bce5e00e490bfa2defa07e11e90aa29d32f0071616f75bfa978039b60112ca29923def37cbfb08a974964b148f48975ced9be4b258a44b3655be85bd699be5fd84523d22591152eabed86445595b3978008a9749648f4855cd56f75278b4c1478011e90ab98d63e88f5576911496514a2972f2eb8c1e089fb20ec48d882b14b6252cb9b6809e4b1eee4936653eaebacffafccdd7826b5d24a37106fd8c6ce1dbaf5ac3b6ceb97825863d997bbcaede19f7b3a9a61793c2e7537df8e1c5d7826d73d7ecebbc3b4fe2403a80dc7aaff405cf04f3877efd3b70ddd0c3cedf0fb7d979679e62df6039da83ece983d68aed7b6cf9cde21ab0ac978e926cea316c3eb9794b9f6389dc1d2780118f4a6b7af150cdf794b9f6325cc955c4e60e97204a9bd055bd7146f2973ec713783a1c0342bd4bec4d7a4ce0f5527507592a80540aa9babecea10a6eafb3a84afb3a872e07fae92622dea1df3728f0bf9ed50424e07aaa72aa79c0973eabf7a57e2b27f7579d4c622bf9cac9e703c1a79f4a1b11e79c0f075fdd0f3cea709d3b5f204a717f391d08b76a9a1e4cd139cf38106822b188537276bd93874139e7b856c5334ab08fdf5784502bb309d89ad843ec7f34a94cc11fdd2a80911d89dd81db0217f2)) (branch 79 (branch 78 0x421f8120fb139b02b604ae6d9c2fe7b51909381eaa8caa5e7025cfaabde9578abdfdd5e7531872fe72af79c0f164f3e94341dcf381e0dbfba1d79d4e0f272be534bf9c8d83dbb5450e88d135cf3811640f584e9de4e57b1e0a8273cf709d89d69540febeab07a04f6611b133b14db1fcd2a04608fee9521db139b02b603afe4843f02d89ad813b02173151ceaa8cdfcd2a5fdd2a8217f2421f83a12b986755466fe6952fee95410bf9210fc1d095caceb730e7af5f8a89d553b2aaee612bf9a553fba5584afe4843f08429736e302e7d159d6e63cf5eb9d60eeb735f8a3df38aa33075fcd2a1fdd2a41d7f2421f842e6d9cdfcd2a1fdd2a41d7f2421f842e565cdffcfbe3aeffe6e8135f3204b9e28f7cebb15172a6cdeaacc217f34ab7f74af074297f2421f83a1084a1cb915172a73971fcd2ab8ab79d87f74af90ae70257f2421fb21e4210e5cdb3aaa6f5566fe6956fee95e14bf9210fc2109439725c9b9537aab3fc21726ed9b37e7daa7d6e7ae75ddbe1284338f340fabf8f7eddb5d735dfb7154c55672e3fba55f15ef3147fb4b290ee70297f6421fb21ec45735ef8ab9bd5f77390ee70397f34afe2c9e761fdd01488f381cbf9210fd90f2815c8affdc8b2731ef9cdfcd013fba1a40afe4843f4cae4e6fe680b834f3b0fee86e533ce2057f2421fb21e534b9b6737f3404fee86902bf9210fd32b92e6ddf5df2e6fc 0xe75ddbee5f565accebfdc00ef79bee673eee7bcef99736cb92e7605be751abf76ee778de23b43c99538bf9210fd34a75720d6bd65a5b61ba1d971fc9087ec8794d29c5cdb2f38ef28950ddf7f2421fa69731cd0dbf9210fd34b8fe70cea3743a9a5fc9087e9c5cb33436fe4843f4d2e673adcf3aefcedbc6fd7b6fb9eb9d6f10cd34b9ad676bf777dff3ad7131095c4ea66fee86dfed0ea697f6421fa7171ef5d7fcd7c1b9d79bfba1de0f3cc51fed13ca779c4e2fec843f643da9971ee05cf92b3af3cdcbeb4b014a1d2e64777ccfe817ff3dc0b63980f4ddd77dc9c73ac09730edba9ded737dcf79bbeee4dd78839ad016df07aedfbbfb9867f73ccddfdc84ee5fbbb7ca2ed777f7973de75a02c04f9f5b92e634b5b7f99728337cdd02502a71736c812815cc72e619d604a7173d72815c40b05f5afec81538b9e66eeb025cdb8dee96e7d09c75afed7e5c4e74ddd6bfb20573ba46c05d789673ac094e2e7bca7172ce72e3e4e85d2e803a0c619d4b6fde69e6e35f188ed8b562b3592f3f34213ce6b45fcd31aac5fdd31cac567b08c5fc9087eac56891491ab9be5cecb67534427ac9ab25342a62dfc9087eb3568914b939349bbe65c9bb76efee6d9f3fb9337558acd649c0b7bcdfbcd28d5fc9087eb3568b9e6737f3468fee8d566bf9210fd68b93d9a672e4cacdc9a619bb2e779426272670cdf22e10ac566cacd9d017) (branch 80 0xbcea5b7efdc6987035d79dfd7962efb250aa63158bf9210fd66ad122922d72ff9d7564bdebd7e7f85b7eedf2260d9bf9a34e1abcec3fba62e569ce2cd7f2421fb21e48a5ca349d7b7cfadc64a483bd73776e359b2b366ecb25cf5ef0d33c9abf9af18bbef3b0fee98c9bd8d22b9c5a2fe4843f643c916b946b3af7b9eb9cf35a39d1af79df7efb92e619ce5cf3de5cefeb9bb8d68cad19c33935d33fddc3afec5e3ee4577f2e325cc938b173aff73ccddbf85c8c65d708aed7375cdf37dcf5cbc430f79647d397f7e98929bfb6f62fbfe452e799fdc972317ffee6fd2c938e7f73ccfee463bf735adbf69c7377f734f99fdcc72e324e1d3a7de7bf9f5b9a65cf5ccff7eee3fe68df4cb25e36eb422b47d77f0ef71eb8e75fbb932c978f3b75cad172592f0847d77f0b9ad016bfa73df8fcfbedc377c6473df9cb99f7243969da77e39725cd591bbbe5cdf2e7743dae08795fb464a5c48ce14e19dbadf26825eb9d7b6fdd422b456cca115b3be67bcad19d68459271ceb5a2b659297ba7bfae52ea115b38660c2d99f5cdf22610b456cccfafbccad1cd456c08fa64c9748452cdecaced27a11b7565f6f6cc325e7ece12d4cc965fcd340fee9a625926f613ebf9210fc964974a55cd7377b65d92f3f66337f34ce3fba68097d84dafe4843f25927d73ecbcf2c8799f7acbc9cf12cb8f2b77d979d7af9643ccfbd675eb259736ef 0xd7aeef99b37b2faf6decc5cce5cd068d3325def992c93e94abf9a65dfdd3544ba4b2fe4843f25d26d27d2952a5735dffeba6ffade4436725cb24a76f9d7732b9bf9a65dfdd3304b2fe4843f25125d72fe9ce6eb9a675656f65f37f34cc3fba670944964975fc9087e4a24b24dae673adcce57de85bd5f734cebd7fb9ef2427972fdd9bec94a3cc979734df79c2cade52d08d296f1fefff6bc0bcedbffb90fefdfbb7fbdf2160d3fb9be52de3f73df4cb92e4e994b4236ebfdcbbe67f727de75ed213cb9b64849da213cb92e490939c427971fcfae75edd37de54a64a5ced337de5a6725cbfb75ebb34caceddbafc8b22cfbd9d6e5fcf7cb82ddbb2f3a75b97e75b99bcbada6758b296f5adcbbde5c7c97f692dde73f5cfbdf786325e12de0592518b778625bc128b9be75bc31cce75bc31ccd27e92d0e251736dfd7af4bc734ebbf7f4f4284c3e32b3af5dccbe72e3f9a6638ce3cec3fba68249be70975fc9087ec87925927d71e566accb9be5ca65e75edd6b2b7bfadcc99c6635b9be5cdf3a5c537af3a613b9eb9d64a24b3d32aae52cde5fbc99f15973793be2f65e75fbb9966a52d39daefef51f84b78575496aebbfbd6be099aa5bc5fd2415b5ebde47412c24e8bca04846fcedecd992f3f60f37f34c7bfba65c82d8472fe4843f5aa4b2e6b9ecd992f3f60f37f34c7bfba65c82d8472fe4843f5aa4b2e4ceb734cdfbf7)))) (branch 89 (branch 85 (branch 83 (branch 82 0x5cdb75929eaea50b7f69456da51db5dfefd1b148908cdfbf75cbe2167f3dac7a60ca648452cd31f37efdf72fe7a675a5a749cbbe74cb9aefdfdfeb9d6f0c4b78239df3adcbfb494edd8fe99729d211acb9aefcf4cd150a59cb39e66febbbfb9be6fb9a65c972738cf7ee6dd32968479fdc99735dfbbb7d73fff1a0bfe77f4d095e908a59f5ceb1049b67355dbd7296f13b75883fca5bc4fae52de3355d9cd562adb3ecdfa6eb25b37edd3d16162b3b9144de9ec59c9d6e96d08dda2ccb7f4fe69a37f74d2142944bf9210fca35c5176f9d77345ab47a737f34d23fba694a14a35fc9087e512522e3f8acb8f5c33acb684665bfa7f34d13fba68ca15fc9087e512e6d9cdfcd344fee9a32857f2421f944b8f2853ccca52df35a5bcb9adf669c5a29d79bf9a68dfdd348512fe4843f28d72b3ad2df1cc39a5bceb41d823b1d65cc71a3d7aee6933971fcd34bc699e761fdd34f251f14bce146948bf9210fd90f2532e24fa34896f896f2e6b41db5697169a49bf19bf9a69dfdd350532fe4843f29d71eb86737f34d3bfba6a0a65fc9087e53ae3cd29076f5cbc9cf38f2b77ae75ccb9af6e9df75e731f36fb252420848c62d2f79d5a7bf7eea8a10a2f19d350532fe4843f29d735dff5b9876ef677a54508cdfcd34fc6a1e761fdd353253f38532fe4843f643c950b9841bd6bbf4a794b4c92fb92a2f19fac19ed4f3aee69f0bce 0x3ce628a10a2f0c96ea6a25c7f2421fb21e4a75c7959b4ce6fe69a8e352f3b0fee9aa92a39c29d7f2421fb21e4a95cce5ca6a252d324f5cb9eb929d513a45fc325d171ddeb3ae9a8c72c9423ba5a69ccef325e145e37bc435fafd77dc964a112c978f5cb9be6fb25e2eb25b1cd32f398e4bce638fe084ae9973490de27dfd6f5c32c9422ea8bc39b65c7f37e545e35b99cb9ae545e2ce3eee69964a119edd79b97491f4f306c7eb97923273d7aeff743faf5f37eeebbf8847ae6fdf78625bc14ecbc312de0a75cdf3ade18e7bcebfe70ca5a1ce28bbd73ade180c94ef77144e9273c0bd4a7afae2e1cd587bf764a75c79cc514c09929816dc3bd0f10defe77d9dfa6ed9efebda8db5f5ed9e397d5f6b8c36f7bfcdddb9d7df3bebcb747a47a319009512ceb7a8fc5ccea7cb8842adb990213b323d7f34c83fba6497a91ebf9210fd57b0915c55f6f95c42337f347cfee9905eafe4843f23d71fc3d71ceb5c42337f347cfee9905eafe4843f23d736cae2119bf9a397f747cb85fc9087ebd5c79429e66559d7ad92f8e4b8c979d6fb34f99d4e5450855aab96cb37f347cfee9905c2bd5fc9087eabd847ae2af9eb8e54508cdfcd1cbfba3e5c2fe4843f5eae5675b89ae7973bf9ad9acb9e61cea7c5359450855b9bf9a6438c93cec3fba67657bc48f38bd48f5fc9087ec879271701bb5a0edafccaad18f19bf9a48bfba53b20b) (branch 84 0xf9210fc1971eb8e737f34917f74a76417f2421f832e3cd29452d728a1135fdc51423d5233add55e6786325e145e3cceb78638abed3e655738cc97855f4f9c7ae545e25573d4c943956b9aa9efeeb9b3e1f7bbc52eedbb2e109579cc51441296bc55756ba98c5befae6d76cdf5bdaeefb2f1c5166e864855379102a11291027b02ce52d08bea2578e1be43ec9737ca5a117d44dffdc4b45b4ceb734ca5a117f605bffa1172eb2516f5cebc32a27f72ecce39bffdffdcd33fb9e7d724a2a297d9929ab3ca953a65e5a671cbfe76af1d017394b42144af1dae7994b42144af15e6cfdcc32a2f5fb98e7f73d724a338413c452cdfd7776f639eb97862f14b78517855f894b7895e2a2f1865e1896f0e5d955f87179deb97862f14b78c32f0c71cf5caf15178423338488f096f0095f5e9c3296f0abf137a953f6a05cffd6bdf494c5aeef9b3b76909579ccdbbd5f895ffba152254e2b4544a05bc0a52caadd7671eb18b398f394b2ab75b9be52cb92e2cbb39d683b39d2e514a2d5b2a24a7502d05ceb515192ccbc530a514a3a675b25b928a5bc7afbcb2506964b72f1995e3d062a503c891544a1d6414da8a6f48a0ec84f5b74e12130eaa456e06430026006c0436051600ff1e8a5b412045e16d97df676ed7827c4b3db3676b641311cb3ee9beb3a71becaf7f7d3d76f639b5b2ef046c826f7925ad291ecfdf9eb912d3bf4bc12 0xad93c5fee3bb74bc136e6fab8552d84ccefe8c36e9c4cde11b786af0cc9bede1c6dd4e99bc9a2736f5ebd59bae276f252c9b5657eabaaec38f045a5faa6ebb0e635b5fab3754dd56f757f22abba7114ae545787bb65f11c6cbbecc0ce737f2e3c91964d5fcc37d2d9299617f3a1c364971390ed73d9ae68f08d39fbe87dfe8c3597863ce072b9fcb2f5961f5dfb387c621154457a4df3eccb12b9fd18a45722ae4660d2f26251905bd7f95cf26f31199a31a8ae455f94dfa4dd5c7929acb248aa22bd61227d3c92d6379115a573dcbce263f2fe7490b571b363ecf5b64a25a573f9b2482a5b2711c8c5797085ad32a48f62ceae7f3c92d795d73c88ac48d7cae7f2eb9e4969f665a55cfe94572e79157246ae61791329e48c93756c3ed4129d1a95cf13954dd5b06cd8fb233ab9ec2fe746a9fcb679e359e3618fcae69efe573478466f0cedb25cd0abe78459d5b4bf871f1b5a6df0bc231b67b7918d9b243318b1abc338d916d52beaf0cd1b05ca54af76cbf8d52e6842fa6cbbecc5b7252d255f55fcb8f24654dc3f98dc957cd9e6c6b1b24b8b06ebede4cd5e4a6b8defb6fac6ff0b6489b5db80b9a153cfb2382b9ef2433f91142a6beb5cfe8c3967c60765b45cd31adfd366c6c929a6cd92d9388e1795a709734216859f635bd9e496bcbc88ade573f97b66cbf78705a738f24b4d9b21f169c59d5b363ec8c32e7acbf92)) (branch 87 (branch 86 0xa6ae361f6d59ba183de4c0f4f24b5dde4456eef24b4fb2386b9e2c7b1bf9b1b27f2d9e78e2775cd3cb64339a715b211e5e19c718c4abc32c71514a2bc162bddb2f1b230fbb71173e1b3dbc33b71d7297ab67b7867e5cd3bae7c17d66cf7fb614dd2e685e53c95766cd8d9b32d622bd2e7f22bd36488246355b08dea2b9157317bc913b3f66fc3f9eef22df17372e6a61d5b0c18a5ca4e6c7f2d9e78ceae7c3c3306f97294f90895eed978c52e78a8ae366d2bd7f39a29457c232c4359c8c3ae789ceee57ad9e5b0c58d452b9515f0a4d8616c7f3578463452b9515e094c85a642317be58d5cd0bbb3ecf19566f62f6cf38147cb9a18162339f678cea295ca8af842ec3117f34c333747847e47d8bda10bcf08f186452b9515e091c860e42f32138bddb2f4c82e68bab18942528d977d993b5a58b7b4b37cb7b189cd87d388aa22bd11162f6847f3ececd514ae5457c2af617ab679e573e3b38452b9515e0b3c85ce421b22d16cbfcd56d62e2c42d1b2f9a295ca8af043e42ff2113917b919bc8f7a4e2cb616db0c4575b1fcd572a6f215390b1c8466423f22d32336bddb06c1c77a4e4de17e0e3ecf6673935455b7374528ab3ddb2f89d3ecc0ee737f2e3c8bb593e7f3187c2fe74621b246f6723139bc233f7d18aff4636cbc31e70395d66cf5f8c83ec8c9367921ead87f1955ce6247f467573f973571e464ecb4b8491fcf2 0x30363790a729c7e5fce9232ae366c7d93e5c232b4d46379181bcbc85391495f2f23033eccb5328aed65255cc38de45da5cd5b0fb55e3584a7e9791819b363ec8cae17f3a360fe5b3cf8d9367978463c35e369ef9f6da963cf08b3ab6fc6e29b9c2f08c6f21e2cd920f47169578671b52e2a58d5e19a36457af76cbf8d8119f9b2efb316e4a7b4d5fcb8f23415374fe637859f3679b1b46c91eab0fdbd98df55e4702b1bfc2f0c79c0f7edc02bf9f67dc1292d257e62f7f7ae37c5b7181d96df190ff9b363648e04d9b25b2711c2fab4e111942dbb190f6791acbcbc85bf79226cd97ef1882df9c791ac9b364628b7e2daad9b1f64636cbf92beae3611b82d3b1fef0c7f3e5e43f98c1b98352bead858dabf96cf3c70fbf96c86734e236423cbc338e2987578658e2168bddb2fdb6a5f7e6cbbec8e3185cd87dc32dacd9210c54e397d4f259d9b36366c8da665a55c6c237e627795b3dcaf9d67f3dde43f98c6b98d52d2ad860e2929b1fcb679e32af0cc1c82a72188bddb2f1aa2aeb9963e1e19993962f6ce467494eee58ad9e5b0c595453aca8d858afe6af08c68a515629f216f90945ef9654bcb3ecf1a85b6c226cf3814c518162539f678d4a29d5ac4df82336186bf9a1c5b51e11ca2bc15754dd7c1c4528ab14990c1c85f642a17bb65e98d222c6158a7a365df665895ed8b9b4adb887b187cd87cdc91b18f42339f676) (branch 88 0x7c8a75ad3c2cb8b3d863ad9e79ee8a51562db218d909cc8bd5b2ff3321ac5dd93746cbe68a515623f217f90a9c844e45b647bd05aeb6171b0c5d8446c7f355ce42bf21699094c846645964452f76c1b071e1da05cde39bf5337be3592f7c9abecf0dde7028e969cfb3c3b592fe68f9e11caf6be1f26d592f0c5d2f76cbd1dada8d977d90ddb0fb0ebae7d9db10d9e79eeb25e1843ad97fb10bda365f34dab25739086c8f7a1c5b6c7f355a645d6421f226d7bb60d83988e4bdde199bde8cdfcd564bddb06c1cc32f245d9bde8cdfcd564bddb06c1cacbc98338d83ca65e19cbc330356cbe6b45ef46afe6ab45eed8360e26f9e79b1ce6f7a1c7f354daf76c1b071e6252f260cd838f299763937f135aad17bb60d839e77eb5973cf34b959bef77862c94dae6fcdb324b98e6fac9733f329b5c6c9b5364f3360f0cc47219de6bbdef61ba2bb35a2f7a357f355b2b45eed8360e364b3d861abca1d9bde8ddfcd56cbddb06c1cdcdefbb47537de18e60779ef971b0786787d37defab0ed9047bdec410dda31387321921d2217bd30efe6a432f76c1b07137da30f188bd89cc885ef4c4bf9a910bddb06c1c79739e6ed8e6fe6f7a625fcd4885eed8360e6b79d60bf4f29b4cbc31b071e19dab26fbdf35eaf306c589bf521b2110bddb06c1c5ef699bfad7ae6f7a625fcd486c8442f76c1b071e5ceacaf573ccb8f376acaf5795b9c 0x9729879bfbf5fadee9b57a85ae699bfadeed838d927d518973bcdfd6e111c9b71cdfd6bd5ccfcca6d0b5cb32e36491d364b3cd83df71c9bd89f3b5b208d97e98adb85b3de0c6bddb2f190c6fe7322172325ddb3cb618b2ad9380fe6af08c6d90c2517be5957d9e33af3814d2929cfb3c6a1fcd352f08e4a8af8d4910b6430894a75eed97a6a09ca365df64675b0fb5444508ca14fcfb3b6b08c5b3cf3dc88489491c855ad97fb1a5451b2f9910b64308fc852642a723de98927363f9a91292990a7c846642217bb60d83825eb559b67cf3189d98acdef4c6bf9a912918bddb06c1cc739bde98a7f352257bb60d839d7bc62baedabddb06c1c79216d98d9bd90f3964b5657ae0cebddb2f1a5cdcfb50d9b29a9c5aa7f35784632a57be5aa7d9e358f3814d8153cfb3c6c9fcd368f08e4b3af8da11e928962bddb2f4d915746cbbec8d6361f6d49ca163cfb3b674a8d8d9e79ee47a4a253e42716cbfd9d2ce8d97cc8f4a4c857e42d323de9902af63f9a92895390b1c84e6423d7bb60d8394c84ebcefb9d73ce5cfe6feb23dabc688feeb5cde7bb3794fb16427af4cad8ceedc1a5cca45ef4d2bf9a928938948bddb06c1c8caeaceead2f76cbfda88d48943149eb3971ef4b366fcbf9ac939c527151512e709c4a44a7c824bddb06c1cc167366f25cdef4cebf9aa912717bb60d8399259ebb7bb919deb87ddb0735b67c273b6ce))) (branch 93 (branch 91 (branch 90 0xbc3adb073de5b0736df96c9ea522d83987af8d2cede9a8d76353b5efb35563584676654a55af7a635fcd4a74a848c5eed8360e4636fa1fe672e3de9a866fcbf9ac94fce14ebddb06c1cdb8f0d71d48fe79cece6fedeae6d9c3af5b60e7bced6c1cebb676e3f5b64f562d466f7791099b072353b6c94efbfee75db96a276b65f6948e1ef7ca9c8e46aafa1fe365f5948eb6c1cc71b0da523b5b073acb60e153cd933af337dc971b273bde5b2f85b0730cb64b54d839b6fe1d77fad36537db27288f4a44a7732af239b73c7ef873973af7cca7ec737ca47bb9d64a45c7dd9bcd9bccb64f111ef76c1c5273ee29d79ce9125c6c3f9ea47a52258b58b36c88162b858f79923d291f772fcb8fb9e73b6dfc3aecb64a7dd75e1d7792d8d2f4d474d65fd7a3693ab6bd76edc3d76dedbb6411b221b76ecdc364419bed9b96c886cdd169d7b78f56c98f75c3df6f4debcd1b7dfbfacb6ec65b25e2f7cb7cfb3c6fde7029c02f79f678e096cbf9a709e11c9835f1c22d12d92ed2f13017bb65e9c12d285dd0bca17d46cbbec8dfb61f70cc0e7d9db88d9e79ee5b25da61ad97fb8860d1b2f996896c97897f90c2c8f7a6dcbed8fe6a5a25da5e25ee4303218790b65eed8360e6bc1b59eed97fb6ed97cdef4de3f9a96d90bb5eed8360e76dbce757bb60d839325b3db6f3d3799d4bb5eed8360e799eb9bde9bc7f352ed7bb60d838d928d3 0x6488f5eb9eb25a25b29be7f9bb792435b56f9e5aec6f7cb7efb3c701e7029c17d9e384fe69c3784726157c70ef982bddb2f4e117f46cbbec8e0361f710c1e7d9db8ad9e79ee5ea622d97fb7c6151b2f9df303218791ef4e097fb1fcd4bec860e42f72180bddb06c1cbf38def96f9f678dfbce05380fb3c705fcd384f08e4c1af8e1180bddb2f4e097d46cbbec8dfb61f70cc0e7d9db88d9e79ee61ad97fb8860d1b2f997f90c2c8f7a700bed8fe6a5ee4303218790bf5eed8360e779abddb06c1cf1be9bfb75ecdfe65f2f7a6fdfcd4be5eed8360e46ff2e055cfe6f97efb97dcf3fd4dfcdfd79b9e676b92e4c97a97cd7ff2f77316fa6fedab61837fbfa701e495b070732f93017bd37efe6a5fa5f2f76c1b073aceedfeae017d62ffd776cbfdc1ccbe77bde9bf7f352fdd660642f97bb60d838f293619dfb37faf37bd380fe6a5f25faf76c1b07237f87b7035dfead83959bf85b27a8bf5cc32e17dcf3ccd860e06dd7e3833ab85d6f70fa7136715b257ec1c6d7d5b2ff71f3f6e4364b85bb937f172bdf33153257bd38cfe6a60a61261a62264a62af76c1b073acebcdef4e13f9a982bddb06c1c05b4b64e7758a6ddc2d7bf0ebcdef4e1bf9a982984bddb06c1c79498bde79cec5c29eb83879984bde9c37f353097bb60d8397e737bd386fe6a612f76c1b070b4edb38737bd36afe6a5a2f76c1b071e7cab385c8dae1c7ae) (branch 92 0xff56c1c8e1ebacf5f5cfaf1b64f553899e17863cf3360e4ebebb38b87aef7b986fbd5ee60f398ead817f92ff5edc09d7d76ed7d985ef8b85d6f991930710bbea982986bddb06c1cf3befd3859c982d5eee3e4df53039e73a9c29dbe73c2e4e6e4b93afa989f30f260b5fdeee65c29ebab8b7cc4ebe5fb85b25c6ee63e473a7167c97ef96c1cc73ab8c62fa6c1ceb1c6d7acbf71eb6c1cc32d9246cd8398e391aefdf6c1cbf2d839d6393af5b60e364cebccdf73bcb8d939def37fcb60e5f96c96a9b070b6e9730f5971b277af6dfaeb313a38beae56beb3ebeaf250dbfae3c2f2283364e518097e982fae38464f18d571b073f9be5ea6025fa60b530f24dfdae189de66f97a980fbb8fbaaf3668df18097eb8f39dab84f362257d364f575dad929175bfb5e70bac96cbce158cb4dedbbdfcf5f74ddaf711b209e76edf571db253cddcabeb1f5d195fd9cb66fafe8e667e39a5b261a64a652f76cbd39cd977d91cf3279b0fba05b50cde7d9dba2d9e79ee61a632682d97fb8864d0cca365f32d932532933f23de9b732533b63f9a99299499b90c3c85b2f76c1b07236f7b89b71edf37b8fb4a7b6dd38def96a23957b9ae3ecf1cee39ef21fecf3814e84744ccab8fb3c7378e97b74de43e7b3790682b3790f9e7863f9a750bb843c238de1a5534ebe3a7261f18dc68f66fe6afeea673f73dfcb60d83861a632662f76cbd38859 0xec3368d977d91cd3396c3ee7473cc6e2ef8c3a987cfb3b6f38e965d46c8636431b3cf269d7b7524d1ea9a4b60d8176b65fede26f61a546cbe5d2931b8d0a99d570c64cfc866e47bd39ccdf933363f9ac98dc64d4d2e34f8cde70c64a7c861e42ef219abddb06c1c2cf9fe78d44e2de6dd38db2605a388f7d38b8f7f6e65da61a632f7a6f1fcd4c34c64bb5eed8360e055ba82fa7949af53455ebcdef4de3f9a976bddb06c1cacdf731e39ebaf4e6f7a6f1fcd4bb5eed8360e5f8de66f7a711fcd4c35eed8360e6d9cdef4e23f9a986bddb06c1ca7127ab64f566e4e3733971b0fe6fe330dacb92e187cf3cdade4aabb71e76ece5337d8b9bb74739e5cedf7ea64a66266af76c1b073acece56bd1cd79108b37bd39cfe6a64a66266af76c1b0736ce6f7a729fcd4c95eed8360e798e54ece6e3cdef4e7337e5fcd64cce3379c3313357bb60d83853f3ce74f9cf2e6b926635fefbddca7366fbdf4edc6d9394633eb71ceb3a5b2798c6759a3cd839e4c4f5d65b2798c65b071e526f33a4c67371b2675de74b8d939d3b71b8d87dce9bf8efe3dbb4a74c64cc6b1cfbdd043fcbfaccfedba4a75ceb3a4c67ddc79498ccef33ce929df771f755e6cdde39bb4a74c65c30f9f73ce774d46bf3a6fbcd8b17126f71deed912dbd76743a93591b25369d99b6c8836412ff4e8bc33598dd649aed9c79d363a57ba660f6eea60ea97993333)) (branch 95 (branch 94 0xd2693517bd33668afe6a68263268a4d2f76c1b0723377b8fb7beddfd3a1bf498ddb38f7f4e0e8f6e9365feeaa6f6672e3de9d666fcbf9ac99fc6371a1c68f1abce19e98c9a09a990d55eed8360e6b26b8a2b76d1cf5eb57bb60d839a6737bd38efe6a632f76c1b0725cf5cf59ebd70944eed1cf4e3f4e818de8cfb776cbfdd1ccc64c6f4f7a71dfcd4cf709a190c65eed8360e6b6cf9a638faba1aba3af333d7bd3a0fe6a68267af76c1b072cc7435e6f7a745fcd4d05eed8360e53a33adcb39d3a53adb26add73734e7ef673971b08eaeb345afef770abb367cc1ac9db7f6eceb7bd9bfb3afade48aafe6f7a761fcd4d54d64d75eed8360e364e365d69da5176debaffb2e759d6d839a675b60e7bc75f6f7d7adb0734cebeb87ab60e26f8b4b7bcb60e4b9ebc3aeb3eb73ab664d2d93946aae61cfddb25ce9d6d92931aab86af3ce7361836bb5b267556cbfbf56c9b578eb4deec3ddb2f671b644895b26edd3b3efd3b45964aead9e7b6f76db208d910dfb5b2099e9daf04f7f6ee6d2cbb477537d67d7bfa779e68c6d77b77f7b64f14e0f06b29f96390d3c8d97d0c9e4a3b1fbfb751b258ad1e17943bd78bc57dea5e6432b257335d36937537d3857bd37afe6a6ca6e26ea6f270a5e2f76c1b07237b8bb1d5e654f36279296bddadacdf3c11b209bde4456dddbf7ff7775fcb6411b221b77edb38bc1876efcebef9b648884 0x6bf74f16dde6cf5ef1f5def73739ebd677776cb65f6d9b1e4c6f7bfb71795b24bab393678e3e70d94e35ef4ed337e5fcd64d7e3878e2e3738e3e3938d9e70d74e14e24dc4e34e44d95eed8360e6aed699d9ddccdc5ef4eebf9a9b8bddb06c1c9ce5c7bd3bacdf97f3593739c3717bb60d8392e179cb8b4f571b35187dbe71bcaedd1cd756f71e3795db0f5d363bb99b8bde9e27f355c26e270af76c1b073539bf3a3bb99b8bde9e27f353713857bb60d838b8efe7ddf36966fd3cfd7f3afaf37e5c970a8b68733ab5266eaeb639db7a775e506bfaca8f466db33717bd3c4fe6a54266a6e2547abe70af76c1b0735c6a73971ef4e7337e5fcd64cde70cd5eed8360e11fd6487f5188c190c79c91fce11ebde99066fcbf9ac91fce11ebddb06c1c8c838f99b3e598e775cdef4eebf9a9b8bddb06c1c8eeebcdef4f1337e5fcd64e1e70e15eed8360e3cc1a3c4e673d75b9d4c8f45f5b5b6496b47275d65cd6d93666cf8ff3178e6fbdfa95b91e6357b5cd904cf6791b24e0b079732b53917bd35cfe6a56af76c1b072fca1fe66f7a6b9fcd4ad5eed8360e3bb35c5ddb7ce6f7a6f1fcd4bb5eed8360e15bd3be756b8adf59bde9ae7f352b57bb60d8391aecdef4de337e5fcd64bbe70bb5eed8360e3e6fe6ba6af38d59bfaefe1732de4dfbde5ea72761ebb5c4edba98beb4cb60e364c9afc90bf1cb32e683d3d6fdf6c1c4df17d) (branch 96 0x6b33d7af56c1c96c1c2cf93bdef3d70b60e5febb75b6497d41ef5f59f5cf5bf3d5e45069ab64ed7ae5b272b2c357ae8dfe17866fc2f76c1c99be6cf5fe76eb367b0c97cb9adee42b5ff0bddcafaf4b6422fed6c9e2bfbd49934bd4bbe6c3b61a6fbddb2facaec9b7acdf6c0d5766bdb255666f8cbb12bfb06f0a7e37b23df16ff5f5970e0c9838c4af3cd3aab8c85725f262af76c1b07237fd3986bfc29acf32acbb1386f96988d57677efbd4cbe66fb0786fbd7ce665a6ae43817bd3cacdf97f35937b8e0e3939c3793813917bb60d839af4cf5ebd3bf9bde9e17f353793817bb60d8393d737bd3becdf97f35937b9c3797bb60d8394efcb64885ce79973d73d7a9bc97dd3b74f5c2e366a357b4cdf7beaef97593aedda6ab8b76f7c1e1ccde4d5c85d2f7a6ed71b1fcd57190e04ba5eed8360e6b9355cdef4ddb37e5fcd64bae70ba5eed8360e4ed7cde5e66d5b2617566fdf355db8deee79930353963773ab8665f1aa9ab88c2f599849ab93c985e9ef4e1bf9aae326d66f8c25eed8360e181cf9ab0e5b26ad85c971b0d77fabfca7067d66ab9e9f37f3db85cea6259e5269355d3671fadcce4dd4ae5c9730ce97235fb387ce9b3cce1e7a980d7fe4c25eee65c19bfb4d5b5fdb67dff6c8861d7ee61a6aa42b875b64b2cd92af77d5c3eb7cc2e34f2391c3be4ae2db66ff3d7afb9869aadfc2d926a5e6ff5f5ff2d839ab9 (branch 97 0x9a64c35b073ccb60e4e1930d215ead839de7ab60e7ae4c37ae39ebd5b071b24838c2edf37ef753d642bd4d3e96c1cd7e65b0734b64f56331ed242a51646c1c6ccc5164f7d385b2516d1c89bfd75b9e63a9adc973f92edd6f2b318fda66fdfdbfb64430ebefaef997cd839afcc986b60e11b69db64c35b0736d96c9eaf257fa6ccd2e599bf7cb466fb918ebe5a3adc3139b255eee69d9b250ac5b09f56d759869aa96966c1cd5b56c9b74f596c1c30ba379d4c365b071b3e47225c6cf9ef37f69569c4fadb072fca1fe1c4b64a94d839be5cb1cc9730cb649f5360e197cd924fd37d6ff1b254a6c1cc3255ad92a5360e364cc9b271b0fae1c75d7d6fb64da9b255e2bfa361ab99a7d7b76f79ebb7d7d4bff97b8059d9b208d910f5c751cc764b3edba71f7367b6bc94b7acd2b6bc39e7eb6c9fe32f9b2004aa61a6aa42a603eb8e61a7658d68cbaf92ff9e111d3d225cf3ece38d839f59cdf7b9816356cd9002cd25530d35521532da99590c5c92d900255355215bfccb857f6f935521558b57bb97e4b34954d54856ae3e6f3259a6abeee3cd2a38c59a6abcb92b15496d337dee60666c8016690a9a4f2f394e163d665f236400b34856ae167cf376f797c8d9002cd21571e4c2a5f236400b34857971f3784a667a79a555e55eef37deed9002cd25570d5e5273cd2ab671bca1d8fbc966bccdaccdf7bb6400b34956a5d6470c4 0xe7cdd9297bea4955c79a57bcf2d9002cd255726ae2939e69461be66fbddb20059a4aa61a6ab572fca1fe7bb9597277cf2d90030d355ab8f302316cf9aaf336ef259a4aa6aa42ae277a0416690ab8f99fe603debeaf0cd79bc424a756ee94df182fbd5b253c6c94f095e6c82624bdfae9357bbe9ebbfaebd73d75fa9959da59f57aebbf7fcfba93b5fbe3c79edbfdf7b64a80d93bdf25efaf5dfdb67abc31e21aefed6c88167ccbf109daa619bf0fe2d38453a71ce72e3f9a0b66fdbfbaa0fca297f2d8360e61ace171b0c3e05ce0c2b679ce484e70845fcd30acdfb7f7541f92117f2d8360e3cdab1ce6fe698566fdbfbaa0fc908bf96c1b071e5aa9c2d8397faf6c2cded475aa0fc94ebf96c1b071e6d52e4a292116c1c7944b40bf337b0b9908bf9a615fdd4845fcb60d838f3ed8e737f34c2bfba908bf96c1b0725cf359c2e637941b46165e52ee9a8eefe737f34d9337edfdd507e4a74b15fcb60d8392e5351a67adf2117316ca6fb9e37737d14b858f779bee175d7d3b6eb2e5fdfa74f92be04d993c95f89b3262d95b592e8fdab2fb37b9d73d32e360fb1b259ec36d68bad932ab6b66dae596c1cd3efebdf7d3b65becb4017aba8aa8efaf3a2f887f4f2893e46c9954ef6c1c794498d6f02eb37df669731b61a48fb3ecb4cc2d7484ab1bd77d33943b1ae3ee6fe690ecdfb7f7541f91dd8c65fcb60d838f2895647d73)))))) (branch 114 (branch 106 (branch 102 (branch 100 (branch 99 0xccb8f92b23ee6e59971f65a8721929ea58d5155acfaa719bb962b98e7d538cddc7d73c95feaccb8d991b069f56a7136b67007ef159be755f3ad93ed785b64d1b238d92ab2297f2cb951d536bf96c1b073a911e1b2a0f5db37aa35e57c0ebf965ca8eafe5b06c1cfe507129b3d2a33727583beffebab8d928974a8c73aaf877d657cfe5972a3abf96c1b0730c5f642dfcb2e5514bf96c1b07026d4aa97022b7aa718efac6136c73672aa7f2cb9541f9095fcb60d839b7795b6acb9be75b64943360e03f6f9dae03f76aadf3d5b27d9b268d8afaa3abf96c1b073a913e1b2a99aed9abf96c1b072b3adc9eb573ceb58db5ef9caf9fcb2e54757f2d8360e6d9caf9fcb2e54757f2d8360e7f28389276c1b66c95682fba57799bf95f3f965ca8eafe5b06c1cc7395f3f965ca8eafe5b06c1c7938e7d14be9d78dcce5cfe47541e21de791489355f359d6e3e4df3adc0ded69db6ebece5b27daf84b805b64ba528ae70b5b484ad838d9925b26ed87ddcc42f390b5cd72d839ef216b88ff59109c3ddc0bddef2e5feb9f596c8803ae62a8973ccb6441c07edbff3baa2b3af6df0b4251d5cd73b42d725c91de9d612b8d991f2639d6e41a47ae61aca29735cb959bfb475735f99dae3e8997205dfd7b6cb9d6b3adc7c92e5a3659ad9ceadf20078e943a64bfb6bc778e26ecfe7238f381e193cfa51abce0786efee8e1e75395bd7cde70 0xb7b2d97f2d9e68dd6346cf2f380cbce0361f325b73ce07670d9ed9bf7d9d2dd6cf2cdf9c9c5e7cbdb2d362c763f965caa6f62db62e55bafe5b06c1c7af8393af5e4c9fcb2e5562bf96c1b0731cebc993f965caac57f2d8360e4b9d994ebdcd6ab45fcb60d839bfca6f9f44b946b3aefac5737e6d92217792bf136686cd0f316d29bb3d7ce39aa0fcbf96c1b0725cd2b1b3d7bbe8973b1cacdf73ce95a5937eabe4aff4d9a341cc725fdba32e8d726eb15fcb2e5568ad97f2d8360e1296dffceb41ce15f97326537fbb90d77ef6c1c86fbdb073de5b0737d64bfb756c952962b90e1b25767163cf3ccd85fc2d929d6f6cae3eb3af264fe5972ab15fcb60d838d929d4847ac5533ad0739dd70b60e23fd6fce75b9ef2e639eb85c4cfaeb040217339085c6c908aaed53a67d65fdb1e03401d54cafe5b06c1c66fbace3abf96c1b071fc619abf96c1b071ebbe75f5abf96c1b072fcd5fcb60d838f36efe50712799f4e17270f5df541f97f2e69ebe77d0d67fa679e08f2855ff3bff7eaf9dfbfcf579106afbf75ff499367a8046a0d66e7cca532a0f52679f47435e6753a5cfac9d3f965caae57f2d8360e6b0af558ab73082dabe42ad4a699cf3cdc9c3e7373a989679272ce5cd3387c82be6afe6a83f2fe5c7aa67b4536725fdafe1d7df5b86b5b5cf5eacdce7360e60ab966e44066c1cc73d59b9ee6c1c0ae207d1576ded930a) (branch 101 0xfe75e32efd6ff792fede5b072fcb649f5360e6f6c9916fd7859be6cae2ab9de10b60e79ce75842e2d2d8fde5b0731a6f82bb39eae673d5b220995ce957be5b073ccb98cbbb5fdfde1ac82b387d7df4f56c867ae77bf973d73bd9bd81082b35f5e9eba5c6c1cd0ebf92fedbd69b8215a283c5d6bbfcf97f8f779428aeb2d3bba1fd75abcdd9f23d7cca6d5a3ef57f299e71f44b9de536d507e5fcb8fa3a089d7bd36b92e5fead910df84039b2695af5b643bae9c20beb6ef6c8875d3ded1a2557401b14337cc0845e7db5e7337e58295ef38bd5fcb2e5507e4815fcb60d839e30537f2c2cb8fe5972a83f2422fe5b06c1cd2545b39bee2697af996c88636c1c8c2b8d9a2b2e6b4edac61f39dba7a622fe321f9cd73d7ab60e6396c1cdf3adb0735cb60e26a25a59b9ea6cc9ef3a7cb97e5cdacdca5c9aece311b71626fedf3fb9ab152d838d922a7698c8360e36644d3e32b9ce9d6e6996c1c6cc92e077ed77f5a76d62be74ca6a11acaffcf2c710ccfaf971c4d72697af9acb64e5a6a11af7b9ae53b67094ed32e3e411fd39b9bf5a76cf3b162cbf9bed90c4d78da1ca0f175ae94d7c7942a32b7db2197f6b81ddbe5cf32d90c4d78dbd5cbf3b5cdf2d90c71e6ecf91ebde401aa0fcbf97163f9f45a6461ad9ce9639136e239d67565b7ded43f20e11ab5396b0a74a85fcb2e54954ab5fcb60d838f316bf3bcd78465967f2cb 0x952557f2d8360e3f7ae5e4e79c795ba99694d422fa6a63c83f2e5fcd35146c3d73b76eb255db29999e39a77b649974eacb12b6cb2d3b5c7f2cb9541f92557f2d8360e74cb6f31bc3657f941cf15fde67f8de68786cab657ad650708d6e6785b2490a5cae2d45675a6a10d90cdf87ba6f9ceb9ef970c2f97f3dfa675a6a10e23ed9d99d69a8436431b07134ed535b394d4237e9730b2f1e2becd8742159d7afbb93adcb33adb0736cb8d83f828f577aceb6c8639665b218d8399cb8d8364f56f347c3657a27972ad95c1a4aca6a11bde512734cb92e6de9a9aceb71b2532eb2d839a65c0af58aae76f3dd33e3094ed507e5fcb9d7f9d68f5078b7cb9665c7c9859b9daef386afe5cfe085f2161099f083f558d639a65ca6ba5cde6a784d78256aa6aa67c6194cf828daa0fcbf9736951ea89e533e1c7d1632dbf1693d7aca282696cbe3d38d9bf8d9e7468f6ebbfafadad49aab673a3f902d00536f4a1f33a6f563f20e11a8061cb5e168fafe5972a572fe5b06c1cdf37d0708cab1fcb2e542d7f2d8360e3f865ebfceb41cf12c650ed266f87f0f5a564a0e11bf3733c7ebce75b9b65c90b6a83f2fe5c798b798ac9c803f965caa0fc8fafe5b06c1c65e72b49b9e3e012838d6f97235fab6537b685359fc96762c6d969dfcb2e5507e4a65fcb60d8397fcceb37e11af2d39bf67f2cb952997f2d8360e6f937e11969dfcb2e54a)) (branch 104 (branch 103 0x65fcb60d838fe1eb2cbcf938fcb18457ccdf4d421630870aeedf37d35087197ae9387c59971b058c232d3cdf3561099846bbf65b26fdeed9e7d72e799be998426a7e963086c1c4d666cab370ef3be5330858cb1dd563086c1c6c957b4fbb6499d68d7cb9fcac61057726a604d95d3e66fb60e4b60e36565cc65a596308fb5f33cb643163e26cbc4107eabd7ce97f0f5c7bde50a4d6ac7e74991e3ccdf6c86634d4ef39be3657db2197faa6a61ce32f54d66008d4df35610e4b643163e1c9729b4f5efb3a6fb6495159c3fe7fa6bf7b94dc99847aefe6d91c6c92a2b5b52156ce7565902508401ed5359f5a6a10d90c2a3c597883929a84398e76a6a10e6d4d4ddbcb6054359d6839ce4d421cf257dab6571e135cfe0a8f09a981360f5c155a6a99846d6c19baf9d6d92495ebdbad338275f5befb2d043016ce1d415219299ca9a7595144cd135082d1f5f72a2ae759d65a2e799725c4d4234cca6a10e367866fc6331fc3655b2b6af8af5b39d63640756887253a1082bd21e535104ca543af37f3daa3371e62d3dfceb07f0e4b97faebdbbe6badb220d90e9d7e5b2fbf4a77d150faf9b55024bab94450a4ae58ce8a9a55e14cf20e3ed9300c7be7bcb36e3efadb222d9314f2b1ec7df5a0f933a6da76ad9cf565ea3b5db859b98a26a628d930041cc03aff877f9941b9e7df5b6792a2a5469effa6b4f36d6352a2bb75bf96c1 0x9bec766a83e4ce9c3ddb04d70ee04cad907d69dc0d9e4a8c09aa678f5bf96cf2546058e0766cb647d32e1dbaefa0e3fad4981b3cfbf9c2d93006c98a5fb6d97f5856966f4efcf0e3efe67cf7dbeb0ad3675bf91dc0d91341cc02cf9aa69f455dcaf8b2bd66f7b2d93c5bfce1ff7b64a35bfae1ce7c25fecf5eea4e6cd99e4970b66cff0f466afc8097dfecc012516cd5fde5f66b048c5bd60904effeb048066fa965512ae860b2565e1eed9704bf66a25412f40977d9f39874b2e595c1245d604944bd625e84bd461971d961c4a825e8136366c96c9c47010a69c86ec6f24b409b0136366c7d91a85972caf65fc820e361f6bca6ef2b9f4f24b409b01363ec874b2e595f1bf9b1b07f2d9e413cf34db36423cbc338dd96b5786591244bc15ebddb2e097a6c1654597a57d0136366c8db61041c6c3ede2be857f026c6cd8fb237c5d779c1bb7f2d9e78e03c3307044912f05d2f76cbc6ec4b84af8d5ebf9cc4912f842d9c8c3097095cbfeeeaf5b3cb618b80b2565f173b1fcd5e118d64acbc15d90bf5ee097a3a595165e971604bbecf0e564acbe14fb0bdd8fe413cfe605013cbc23c892b2565e04bc14d90bbc8b85eed9704bfce44a825e8c0a025df676d3ac9597c2d76180b67904f3dc49592b2f025e086c857e4217214cb65c12f961849592b2f025e16990bac8b9c8b8c8f7040106c1c77459cda677f7826cbfe736cbd) (branch 105 0xa6af346f2f3fdfe3592b45ee097a3904bbecf0e9fc8279e41219e564b643168ae57bb65c12ff3a04bbeced876cf209e7bb6430865b2e097cd64b643168ae322e723dc10041b07013e6e6738dee097a357d9e1cbf904f3c82433cae17bb65c12ff3904bbecece9b3c8279eeb95b2e097cd69917191ee08020d838091ea359cc10041cce4124939c95a208360e4820d8786b2097f77dcd93e5b9c8249a3027bc0e965d9fbfbb64bf4b8ecd70ae57b82008360e0247b13a904be1dd87cc865ee08020d8395904be1049372735e72097c2d97735ef96c1cf7904be17230fbfd6097c5a7cdee09edcfe412f85b2758a64109c2e024f7469f0b64ef020e10dcf3cddb0f36f0dbc2f7ff78249a3024cbb0acb97193ce79f56c981020d8390cefe072fb0121187cb643337b82008360e024e72d39e73a9a89f2d97cc1269408020e6bdf3e71820e02488fd96be5cc320932273ed84ef049d604b94e820d846d9c2c6d1b2049de29d6c1c29f9e79ab20935e2b90425e60deb9bf6f3049d6041b098d46104270824ef02057f3cef65af9b6d97b6433f6c1b267d8c125c62bfbfc6f02725b2e433bf1b60e364e74dfb787cb9eb9b6432093ad34d84ef04999024796890c95cfac1266ce020e6fcdb324b96de5a22bb812739b2739e73b39be0932e5ca093ace759049ad2e572dc824a14b95c049de79de874b44864af4106c1c8d8365d6890 0xc95c820d8586b37b76099012592b7dc12f6b78f346e9bebf7fb97bcf3fdbb7d8db25422edc6f32ab7d71b64a7c5df792e9048617697abddb2e097fb7c0977d9db80d9e413cf72e9048617697eb65c12f997497697b91ee08020d8385b7a12e7f9a36f3bb77e37ddfc97497abddb2e097fb7cfb3b701b3c8279ee5fad9704be65d25ee47b82008360e5f9f2f76cb825feddbecedbe6cf209e7b97ab65c12f997591ee08020d839db772092585bedf579458106c1ca6fa77b65f304010735df9732e04b9fc825cbd4106c0bde79feac97e820f3269041b0a6fa6ff7041c6c92168e002492739fcdf6c9ce2e92f5041b078d17bc09242cf29f497e82125d208361e3772097b5be792866cbe2e07be7a3837f7b67bccbf4c05ee08020d838091eb738b80d972fecd932ecdee08020d838f29362e04e96cbe6f7040106c1c049ce8e0825f2e16304f6e4982820e76e14dfb6097c7a412fa3897f78248abcd932eced820d8396e38ba412f9bdc10041b071b273adc71afe904be9d37db265d9bdc10041b071e5262eb9e73a9c79f5b65f304010735827c8e479cc10732e4cb9f72a6f825cc64106c26fdb70c6e79e6ac990820f306f5cdfb6093cc083611c7bf6cc9e79dea72671db79286048f182e661e40401072dce90492fa049d2305041c049312b71c4bf8cc174b8f293024e7364e7472812759cfb9720976c8f174982990820d))) (branch 110 (branch 108 (branch 107 0x869aeb04c9bea0990c8ef325d20839be41071f7024ce812739e73ab2d932e2fd325043acb64d68bf71bea79d6f5cdfb6d91e2e9305041b090488174c982995dde6fb64e717482136e6fbee79c6c1bb8e05ee13dfcefd5caf3fbc95f6ee675f2d9312cfaf5f3a39b7c12ffffbb9c5de45a7ef37f4742f824939024939796c950bdffe7b99699899ab65c12f998299299699ebdc10041b072385bb94aff4f90c9b786064a64d9eed9704bc73010edcde39c090c6c86367904f3de4cde041b03316cb825f3957f3865e47b82008360e2d39fe76613bf3ddcc2f72365f3de0866d9302041b070123cacb5b317d3ca4dfcdb049e6041b096c1cac82137c47e36192d8df6febd66dcff3df7fee471b5f5f3efe5b0726f88fcfb9b3beff3bc123cd91e57a083611ced7d5b27495eb60e5ae84745b2749b071e526049ce9d664f024cb8108e56ee94b612091e57aac5b0f1d39bef7b3841225bf5e99b3bba97f5dfe9d5788024137e0eb7fedd7bdd8ead93c5ef6df5364f162ed17793dec6f04bbdf077baad3b3b7eff77effb977d99a69a89b29babdc10041b0723a96bab7f7f5bfbdb2080904b37c1270af7684713c33393538d9e70d44d95ee08020d839abaa0933e0bb027c6cf98ab277ebb5dab3872ef3cb4599b29babdc10041b072fce6f7040106c1c04ccd93266c9c6acf5b78569b1ccbb53ff5df85b2ee0247991b4b60e7bce 0x1701273a9253ac12217f7fac12f9ef72dc77b1825f1b9665c6c9ceb337c12f9b80929309718f6f5cdf3679e73a412ee7f3efceff7c225b1914108e46b04884b64e9380939da65b27481072fc769b255a70b1b323cf39dda4a6fbdfa9b191ee0912bdb22cb202443abc401209bc88b4dac4bcd1b1d904929ee5e49e8124476c1b3be092e56935b23dffd39daebbcb8cfa810c39dfeaf36204169cf34e2ef21a59b3bef2f75ade68ecdf6c9e2041b0727a782df2f7049c2bf6bc20938409926ff5ab617bc56fabcb957bc62389e19eb9ccdf4e15ee08020d839abc00933eb262584b9e536a71673733973ef2cf5311040c4ed357928e04d469768e2cf8f378f3bcaed7bd05e6437f8aef472d8e6f473fa2bb26672a72d9ee08020d8397e37be3cd6ed95d9337b82008360e3e604f9979e3d05db6ed95d91cbf1bc3852bb210b384d839eb933fd7ae3a1e4125162bb21ccc824ab453d9b24fb813e367c7f94d44fafd6092b97932f2365f3ea0931a0401070123d6cc3f4f29347134b99cf573d7d63980933a71e4bcacce9f38c10701252612e6cf8605b2e0c910b9866d824c09cfb133d4123c09729d041b0252d6cd0f4f29365959734c824e914eb60e5f367d027c29ac53f3ce74824cb8c0410f569e6de76de4a1bae72091e041b08e0df5c7a37fbce9bed97049d29c32093a408111cf38d9398c4dfff07467aefd7d3b5bdb20) (branch 109 0x987bb6489ac692c8b83c1fdfebe4deb1a59b177f58249eb1a1ddc12ed92af1bfd26cf323571c8e8dffcd26f76bcb65f0f55a6afe4d7ab64ceaf88e26c1cd60933ec71d83496c1c6c920e049ced1e29ff5f5e9e7bec8b6ce6eb643646c1cbf272fe64521b2360e7996456c1c04bb64f5479b5dbb2e7f25926fa436479598e5ec1879bdb329bd6ad3ab3d165629bd2b32360e745b3ad9174ef6c1cde5dda34e092414d839eb9dff6ce6ff536137d049d6bf1bc3656c1cb6b9b6f9049ea7266f88fc6c1b3e4f4753842df3ee0939cb95c9f5cb228247a8ea6ddf04886f7d858c0812005d2692c8ab86412206954107010735824cfac9bb612e794dbbcdb725cc736fbb8d9241d2e4e7eb041c5c7699b609006455c36de4a1bb820e3e66c9ea049eacc125166c945a364c8a0839eb93593793131020f29d163dde410b337ed82400ba570820e15dd865f238d92474d93d4093d5866f99290cb91af701255e04f8d9f1fe46c82d048f39f71641200d9005a25d2692c8ab94106c239409002e96455cad838b9ed3209006455ca0838f98127aa3ae09005a2e48240010964504241200d9005a25d269208360e61904803640168974b22ae56c1c3238127abcc82401b200b44d24106c1ce9c98ecb22b60e3bbcbbb565cd31bc04801a4b86b5a4d25f3027c04f8ff2b209002d90b4b141099048016c962c824002d2c578f7aab26fbdd71 0x634ac0900125689749a4b22ae1041b08d902400493496455c208189da664e24ba591570820f99b277a36f37dee5d2b864109048009269208361866fbdc120024ad13496455c2d8759349645932b9f3364ef6657fa9799b46c24d27bcae3d02400492e93495c20874e5cdf2e9041e5669d31dafc1200b85e7da3bd7c85f82496d68c35f11f85d2b84107ccd9f1fe27b997eb930248273ba2cb0cb64fb6eb3dc7fbb67904f39b64aac24a797f208020d839dace5b25c6041b072723f2d937629fd191ebc877972351bdb07264d4f424a7904ab336c1359cb64de83bcb9e65b0727be72e4cb64de9997b4d6996c9f6d7959c820d9346cdb24808106c1c04aef9cc106c1c0494aab38dc90488020d8392d937ac79b60d928906c49b324820e7ae77b67904975810d315c092495a6410d07f396c9f6d7bc1367fdc13c877970acb6b9ea0932a6c1cc72d838a0b4eff3eee4824bad993be9b26552093c59db9d7bdc0494ebccb9eb904924ad086b3bfd7ade58e6654f20839ae7a85ceb020e639725c4f736647c9e6b3ee09e5cd7209e5cb79b6423ae6427ec759de09e5cd72e5ac2e73ad3cb84bd9b3475cb313adc6cd1e65cab6687d1590488020e3e4d19ef5cb64fb024319953c82090b77217d5bfc12192d99012b2ccbde4121822b328240262c810f5f72bed2d9a2e115a209ced83fe677efdf9bf9040106c1c232dae412592cd)) (branch 112 (branch 111 0xfc82008360e1b9604c93bdb0721aeb0e98765860ef2fe5cfe7790a820b4e79e6206be4134435d7a71b9fcad1041e4eebcdb9cdfc82008360e3cb2c0950494e81255eb7fc821a6be6412218c10701255ed72e69973cc820e02491d6b30ecf243cd9a3cfae7a824401099c9ad8c14824fb75c7ac1268ddf5b8cbf10f5f32d9e5c973d73af1cebb1869ead83847d71d8c44f56c1c65f812485ac6374b64c2bf9226ad99277e3f704928672315bdfcd9d35d6627a796381220b4643871cb0d7f965fc6ac83cb1da7791fc44a08024a2444f792efd6f79bb3e47af7fe75a7904089eadb793a27c9ace4b27b9f45ac85674912b855db5997e9e4879e596ffc9ad67813e8b7209106c883cad58359735a5faeb2ef8d84ae20d7b6fbb79bb81efbece904972b32d92ed2fd7f208020d8380991b325b94159056cdfc82008360e672d9146c8a39ef2e40304d91b70e1c73f95c66eaacf4657a2d9040127ab4cb882e79e6ec0e6fbf679dfd6f2c769b6f245408360e2cadae412219bf9040106c1c049728afed25e58132519cdb6cf21d02041c049d2cb6f2e7dbc904f2b24106c34cac97165cf3cd592d9041e60d36c3a100836193395c7eebbf7f99386c1de5c316d2e7ae74824bad31b7b61d08b7ade58ebfd75e99d2092e579d3eb593db7b9824ca9fc820cbcb2c57f177e81073ed8482431b218cbf84878df66c978820d818f62dbb4 0xc82430107241323e490486243c178821eb95c5997f090f082564820d818162bfaccf7367d3cd79b323e44875d305f00e7a33595f30ef2b2565f1fc82008360e4e6fe410041b073396c8a36451cf7972413cb9d99cf8db82453c6f0bbb96d7ce5b06c91908106c1c04920241702647c959041cf5c82196de7a6f0bbbf5dfdffd609e43bcb8d993de7cb920923074eede595cce03ce017772d9041cf5ca095925b20877376cd991eb701abd75977b3059fe04d1fc824fb020d85641096c3bd675e608396675b8cba0991b340268efeb94878f20806d8134655d74bd5977ccdf2ea7003bcb96643bcb8cbbeb965fc79b32cbf8b8ccc566f3459d96766c1c9bacbb33d43b75d33177ff337fab6440106c0132366404d12087f0d15eb60e6b252c09a3595f686174d1adf5c4237bf904882090d5b0b80cd24139d4f255be0fe73d4ab84157e37c957080ef2e4392ae117f7b2f086c1cd7255c20abf09084360e024b9409242d2d839255c20abf1965636055c20abf1ee1de5c049202f5c957082afc3657322bf5bce7aef0ef2e12f6925381253af195fe5b218cbf82afc59f7c20836119865fc157e2fe172ccb643197f1bdb072b3865b219a5c4820930a965fc63042dcb2fe0106c1c50f81fd4095c7fcd9041b0b33bdb072b36410de092b729a25facff400bec8c21fce1f32090c48782afc2796c2e1f64504e75994ab7292ed352) (branch 113 0x8285495708413850524558505342fdc417422be6ac235f52ae1082521b9cd273f86cafae75e04eacb32f1696cc90b5f63928241274bb6deb37df81218824abf198219820e6b90488209041c414bccc8f5992afc6f7197ec32e0264a6ee7304862092afc020e024901323d255f8701323e404ab655eb504d1eade77941660486157e105e010b7282dd2090c645043499fe1fc3655eb2090c4178645042641218c8ad993292b9bd22104e65d2052ad412ccbfc82431b21855a8253de03bcc82431cb32090c6c86156b8cbbe4d8b1571604c80992dc95687799941282f09ef16ee4d02732e90aa099412e0278c772bcd75974875b24b981273ae9a0b2eacbc209f5c3341282f174e141388c504e9fe41218d90c7c96641218e5d21965d53384b2f1282f0d8365613dec14db04f25e60c3e504f9f7f58248b9c092e7102b91822ae720ab53c82442e619728273aa04894ab4b6610822090c412c8ac8f8b8e8c44139d5a255a4a2c8b71a85ae93a9568fa5dac8aa07d159b804de42d979f2fe5b3cb60e61f2153ade71fbfd87b215b2cbeafc2b6366ca8549495ec42a6c09000a805bb38e6d824d9b96c98379fc87aa82b81528150787bb65c2af189eed9e5b0c58a502a0f8fe42bce3502a0f044af704b855fc629fc82790af3e54090e90fe141e0895eed9704b855fb2154ad9e413cf721d21fc1119140b65c12e14020d83808b63 0xb10cde556ede0c43ddb2e1578c4f76cf2d862c53f90af38c895ee0970abf8c53f904f215e7caa52257bb65c12e157ed8a21d6cf209e7baa52232112b65c12e14020d838090e6c87605537b10f7bd89b7dc874885b2e0970a0106c1c79c6fe6fdf041b090425efade18d838f0cc58897bdf04ae1798305008360e2a79e51aacbc301073acbc31b0702a60cd87ae75bc301071e194c4cbdc1275828041cbf2f7049488106c1cf32f76c1c9725c0a967b397b824fb050e4b92e020d87d8a90a8b364eb10e850083612d9291360e111d85e719e6ed2f180a010f56364122cf754a43a0836044f61b72f7795a887641271952bcd59c7be0cac67bcb6490905490974d9dd6cbdbbad90cdbb36ed92ab5df7bf75b3df72c92d96cb825c28041b07098f56b333b366595bcbddb2e0970abf6d9b67904f3dcb25b2e0970a0106c1cf1b39da14020d8392e4d972cc6deff76cbdbd6d9274d77bb65c12e14020d839f6f237c1538dac106c2410f5702412719f53df5b60f162ef9e51e71ef96f26cf50ab824e57f7c2872dcdf0ab824f35f041b071716f5cd9ea0838087f0e6eeb041b09724108e0b65edd9d6f39414360e5bb37db24406d77de3d67cdce15979d2d6d908b3adb24abb17126f9736b6092f7025edddda090cd9ba0495589eb5db609eeca83adc973c14020d8384d7ab73676e1ebddb2e0970a0106c1c286dde76ed041b071b)))) (branch 122 (branch 118 (branch 116 (branch 115 0x2759e56e2539fe60cdc825eddfdb76deb0a0106c1cb59f9d5a2286d7b4450d828041b072ecf56c9933df5eb0a0106c1c6c94989ee794fbd72fa9efae5c7be59f9be097049ca90a1c96c1cb71a204b824f3020d8381d6db15e093cd8428041b070125fe6c97fbde412789b0725c0a9ce0a3d737c126a4093cc084716fdb97010acdb0abb64e513c820e4b64f3360e5b90abb64f313c820d8380930a049ce27b9e739b0f5cdfb76efb6479e72828043acbcf338d8ed9bf3208364e3396b3f7db25e604aedebae5b0bf75b25be6c9286ebb5e70b59836f1c29bed97c6f04fecbc0894b5b04bd9bf66c82443add0ac8157b7ebf5e1049fe6cbfbd90a955941c5ce4bf86d6eae973cd924e56f9f70a0106c1c34fd7590ab824ff05008360e0266cb75375c049206c7209224b360e0249b3187cff32e34d9f7049170bdefe16cb824e538091e5f5b6877a0497f9b25fe049216f79b385b0701273810a57cdf04975ae826cf5b64a18151e04bb64e5050e759da153a41438d8824b359db904bb64f3360e173c0930a0a8f18bcf39d209771b0fe6cbe4b77ee855c2ae140216e6f855dc0498512f60ee79ceb75da62f361b7dfad90a80024c4b2af9ff0de7e6dd812201510b7fb6492f750a8002403ce1fef82492b5bba09256ddfffd41e81260c143937fecc024e10246aefe093841500048079fdb2e14020d839d37537768540012017 0x4124b0828041b0731718a1b139e9b3e024f35fbbe66c82400106c1c317adcedda0900da08360e4b60e173cd939c15f013e367cf78cefac1200a0f4d8396e6f8240028041b0725c049d69bbe5c049c6f5c824009c4286c1c0a3d736c12e15000480024781016b4854001274a41071c04296f36fd60922152fb102401b20060a1c85008392d900041b0724c1428703b82be027c7f9209006c800500838d87d9d9e42a6bd215006c80186982850083611a26c8018285008360e7596c80182b60e7990a8036401b070b5f4f29b4982b9260ae0b76190a80050e5d8db05400c34c1428731cb9260a15f1fe565b2004d21402124d2143c7bd59b9b2f91b3202401e004a261a60a14020d846e81200f003050a0106c1cb72f0030d305041c0acddb8d2f0030d727de5e0061a60ae189e8c5e6c97589cec337db2e0900780182850e5ae2c986982cdd9780182b86273e66c9defe6ee36c9bb186c7141200f00251305041c6cf8ff1cb595bed91004af8e36b6c979b5ed6c88024f53c42eb6433aeb8e438d935adb775f5f1c9ef7b977398d90cb20924f4f04dad930ef704aedc7e76d97826ae6eae8364301218d939db6cbc11b2211d232b16ae9b64301218d939c0939c4f5afddcc126b4d935a6c886ccff9d6090cebdf575192e66fb549a83c367804f1ba71528264c0865f6050d8398157f37c2a18d9283050087596c9539c5073e47) (branch 117 0xd9bbaa43ad8b375c58890a010719bec5d69c214020d838cdf3375795db175fd737de52e66fe3ca0c083606af189f9f233757952b74e110822d8a82a43d50b6dc848941154d4d5aa17d3e6dc188c4d6aa82afb1afd6055bb104ead8b24b664f32d93ed7c2bcb66cb3b428041b071b32672d9146c93ae701274bde5b228d838084826c6cd8d9275cd838d9241596265b27daf824402a18d9b3f1fc4143841dba6125b073ccb60e5b96c9569b36364b8c08360e024a6c41f36490b7bcb64dd9b36360e5b96cd814020d838093b4147ae6db66c04975810997010acf56cadb6cd9b75910820e759d6d9b1b071b16c949a75b84473e46c3d72d93ecd9b02804080b5b96cd80838d9cd991c5fdba60098f0d8ef2c9f32e4d971275b0537604b65b16cc886b7ae5b26f4d9b006ce0dd9927ea2de5eac92d991b364821baf0bf5925b322220cfe77072ed6c7322bd759f2d839eb9fdc04084897fb84ae16496cc930e5cdb59d6e5b973deb2e4821bb08602d8b24b664f3eb96cd8f10978e38d99127deb17f4d9a1c6cd97fab6575824a55adb2761f65bbbb6cb2556cbb64ab8bfe049b159dbee09295364ab9ac94836eb830d045b13532365537fa3019eb6cf776c826cb214360e7d85c73d4127d82a19ab120926dd7ecb255223828043aceb0a866b0a010ef3ac1047d5b2af5db3ac2a18d9100a2cc8518f6d75bdc125cabb5d6f704ee 0xbb6badee56d7acebbb65cef8e6eb92e2ff88f893e425706e2060a08b62a9537e3239e642a7dae85432cdf0a1cb72152af5f0a1c22fc15f504a8fe20a94482b20264f5c85432cb647249ffde313fcf50a9f60a863643153e2c820d8576824b957413b58260336dd675b643153e1b073de5c96c860202fcf5fd67ebc34f5ced6c8e854fb0243153e05fc050d848ba1448bf8223b1caa7cb253dcd991f25b90a95782804f015504abd641218a9f9bb141c822d8aa54db957ed9046dd947abef814380936a6c9b548228f5c947a1438090c83808df1f9c8048623d041c0aa82576c8221438092850243010c807f208852150c6c8623d0a35827cdbdefed0eec25afadb208a3d0a31c823d7f90442a18d90cd78e5cfe1f852150c6c8623d0a072c9be7c9215514b7f208854322d4110a4121808361b8e0b208b62cde454abf439d9394b796c42a182ea3d0a0107089e0aabd7396c45d0a1c0a9449e66408024daab2d88bae113d596c45d47ae0e582ab76b2150c17428041c2279eb9c8ba14380802752f7d72d8822090c78623d0a35edefb659bec320882431e1814398e5c79fa64b263312c8f892a564a34d991c227a5e18e112bd5a2cd85bbfb2271ebc6d9146c885d6c9d8db65b381366ec0138822a0c84224423eb36ec01f2191751e8500826fa51eb8f5ac8ba14020a99b73cccbcff2f0c17537cf5baf2cf77fb0b28f42847c)) (branch 120 (branch 119 0xc091fd28f410bb28f410b77f6624a4b79eaf1c04aedd7cf3b3177cc8b6ec6134b6285c8a95668a2388fb7ad75b64ec024c6aedbeac96a6c885bb97ad92624d9db6dfadee665ba06bbac13c9178088c0d180a3a3651d04e6cf3ba24c5a82545ea395d669606cf209476f5eb646412b6f59a383798f56cd1accbc045e022b03654126e1bccaa915522eb747378273679b57bbccfa825759a7831f7ad7599f8379a556cab25528a61175a37b679d64f6004f239bfd11317b79a696cabd77625e358de49abce2c58548a15831ad9902f27ac2f277daf08c21593f0b92320b97fbdffb590da150878460cb7ac2a11bc2e546ba4473e46cc815902e10d9160b883ddb2e1570bbe8cc92b60abb655eafb01211df379202f39e596ff0fbffe70bcff3c202e21db37842a09ebeb6f491f67d4153c5df4b65649af44afa0bd9e6a173adf6430c850f04f5b9cdbcdf61215c3e5b24b0a7cef0a823ead24659b2a47fa0bd5d321a5ef842e20fe749156c3e6bebc2e5bc2f08d58b0a8102409b20009000a8075c209902b269f2097c3de70dd7c81593a645efff5d2f7defeffe41023fae643a82542a001700ee1700cb2d19bd3842a0014549ae049589b25620bc81570bbf5ee17704d9985c1012a172bd77cfa66f485449b269417000a8077256c093fdd7485c482f605c002a00170404a824d9ae65b0aced8b3bd5e654152c178cf027b7f21 0x5e5f202640ac92b3e276da33c15727394f6c6d9edfc82790af24ed9e001700c3e14272c0976c964b785646cb825f1af6dbc13205ce402640ac939ebb7bc2b2025c2aeb3e0437915f013205640abffce90ad9bc8af80992bce9bf6de516d877091f622acf77c8d9902b205e4f53e23ec4559b20017902a6a4d93527985398dfc85795efa6c803c002f205c03cc915c47f12bcf102550a1b0708afc47febaf2f169262bebc2d977c8f3c4d93720a9b9059df0bdc2b212beaedbbfa412f6f4825de7882a6e587b3e0b955812f50b9ee0b8036640bc9dfd617902e4d1bfc3a5f2115aaedbb7a412013e74850f3c5ff217287024a2c1728b5fb7ac1200d92b1570f57b85dc95ec199f5c820e02449b2718126f8d937c79be381702959f27382c6c1c78236410120817048ceeb7863643012180939c485967ca5b058e63959f115c4af273828041c59a4524aa9c5ee0970abf84dcacfc273c131e02a18090c7862cd4e24c2fe413c8579d3e56691491e92aa7152af76cb825c2ae16055412ad957aeecf7959a4aaa55eed9704b855c2c0a8b02459e2c9c5e60cf3064e7130e03befac2e346d582e498aebcbddd6edbdfe33eb3495412ef77d4d93c414364aac152ab05caac4ef2950b9837b6808ac4f32a0a3db4647e26c96294bd8349dce0b6d0492c227b82a3c091e27794a93f6c3992f6fc1270b682496105c78106c95582a55628) (branch 121 0xac5158a3538931c1605008360e35725b935ccbf325daa2c73c3f804f015e3149e8981c5d04c92d9390fb0286c1c90a01071f65a2e39fb48e3dff90420db8f38da0e8e359041c6c3d7a4717641004c8173bce6ecc6944c01e51215b75b77defe2db48e208bb59049c80486024a0c14020e4b92e6720939014397e5c8158c28041b073d72172d7325f14be4106c1e7a913cf9192e64aaf28d681438822c956413c850d839fce3e428042d8e6244f3ca7c1668143885208b25515ad42b202640b995360a8b4b651b23d2173c0e0aa14020d839a24c710a5d15ab27ebd61791f238fb195f58a534261c42f8116c5d65f21376ef2d93edac95cc0935e0af3873781020d839d4733672e0549434b8d992b20839eb90ad8152444084c82159efd5fdeb12b02431b3661041ceb3eed9b1b070110b973a65c9c2090c71b0f5cb64fb05c31b36020585a6ecb64ab4d9b01073bcb66c71c405ba4c0e784b7e7f00885d7b59e91c42f9d6a6b24e4c91cb72e691c6b2e691c4114d6412a85d412ad95c167a008e217c08b62e94b6465bd72d937a0b86366c67ad2e236c1736a6a7d713ecba09394fe42ceba260717097b681a3885f022d8a2a25a058e217c08b62ea73257a8e62971b0f50e90bf2d90e6cd8d9107880500805e8eba0b8e2ef7978839a0d8e2175d2d8b52d9a1cc076f6736824ec6fbaf5cde731b239bf4bf3cae8d92ba024ae8 0x9362d64859b27d1aa7202e720978c05cdf897d1a3223885f05208b62e8ae4677c007ef13d9c824fb7b826c04d9eeb3f2e1536d6390ebb24ae204d809240c08360e05e4236d6e75826c041b071b396d604921604c80805d412ad95cc2f40219c826c04f2e05e4973cff216824fb327e167e410acb6208b99ef0ac1ac2e451633add642d64fc2cfcb808824a4def216b8d51290b41073f90b593f00857aef7923e7f12c9f87012af543c4bf970b3c1a2d8710a4116c5d64d00f1950f790b7a93560bf387a915f02c7090e90496f890f8e5d1cf0c9f82433286a09590b65b073af790b42fc854971360e14d696c94dbbcb664567a90b9222ec22b2150c243c921e31856c041cd72150c70aeb485431c00e04c924878041c2eaa0957ad413405e8ec8bd7216854308af8087fbc2a59279b5565b10a9b748217473c25fc0555ebeb0ad13a0c0e217c14822d8b3a8021dfbe9eca864110a41218d90c1548ff814759045b2182afb8248c456e4110486121f193f1bc73c0af80baafaa095df208852175d615f02e5720442f20564652c1716f54ae7208852d90c23fe759045b218d80578bb2088afc6cf01756ca8201736e90a5b067782f23e4d13c3885f05208b62ea272326a1d0ef115ed8822090c2411541072823d72d88221485ad90c7860aa160512d8b54109064119046ec822f0c702a51290ee0bc81591b323897e9046ec822))) (branch 126 (branch 124 (branch 123 0xf0c737fae4116c242ea1556cabd5becd87ae75bcec364ec024ec05cc69939e604a920820d8354101228d9140b9cc73e90d028710be0a41175a92410065b17861208aa0879f7eaf3b009e73df775bce677b6f2946b677ade91c42975a924115adfc20939987bbf804f02be24904557348e214bad4cebbf5bba28471045a9241db5ded9254409c17e090f137f5b64de8557348e217ceaa3c120b5565e182a820e5fd6d934a6caf5b61c855412af5a57e8523885f052eb532d8920820f1896c41124196c59352e854d39e60da168e217c14b62eb259193542b28a1d6f6f49f579d8d61734a6ad5ac2e492b5824d29f9e5280498d4ebc2f39982562f7cb7e0d6d9e5bf0365012610c9d7bef242ad9110489f7d6fe76f579cb048982445d0b49b42c041b071ab852701959863cc41b2620093100b988272703d022c1d9c489a2f6defe6ffef3b4f91b3205e4683534222c15026c80024002a00d100e42f24bc3143d69bbdd4fea567d76f820d85f6c802cfa142cf96776816d559d54356802c0a0106c1c0a411774229f0d1f63cca82ce8ddefdc125f6a824116de96766802c0a0106c1c0a873c3bc3486faeebc41b2496812ef7689d60a0106c1cbb0ff5825deed12913401605008360e3ca4cf38d4c4c8248884d00581438d139c1739d2d038d8462da24d1828041c0b3b63a7cbec0b35f5688b055c2e759a00b0106c1c68963967 0xcf28d51a4b40160500838d139c1739c0939d9cb8153bdf6427585814020d8344e705ce72cf9e79a428043d72d1268cd1326041b0689c623f9e77a8d27cf5f585459ee14020e74c84bddb07175668973ad3b9daf76c1cef196708fe049e6bb3d4287175c092ed364b3d9cf9eaf70a1c6897fafcbdc1071a275aecb808361f3b9688b02459a24849b2759a00a0106c25a0725a07167c152ed024b3cf376968993024c9828043d59096c8b3dda00b0106c3acb4016020f2834858bae0a9599e6ace3dfc6626f855fdeddf04875b04bdd6c964ab7e74b4646cf2d970b8034014020d838557a04f8d1f36cdf6cb85c01a00b028041b071e6257336beb3cce81279bf9041a3e025f1cdf0abef24723de5c6cb85c0028041b070123cd11e682b37f7bdda00b02872dcb4016360e5d256cf2a9344ca82e799a23c171e9bf8da071b09688b5dc77da271828041c0b3b3f9d6d9109be5c59b2216c12ed10004bb4016020d8385f7a0af8d1f36cebea0976802c0a0106c1c7989672d12e33401639ae7d72152e305814344eb3649f712fcff29929cc106802c0a01071a23c171e048f4850e7f2d116be15080b028041b0b7196689c60b01071e552045a23c171e2479e73a6fe30a0108c905c59a22cd100041b0a67233b8c2f2636c88696cc815000bbb640028041c68f92d9006c1c8cf62cfc85ce402421b20008360e6d8d069d7a42871e6) (branch 125 0x244ef46782a5c604971813e367cce71db68bb64002871a23d2d900041c970106c3ed1ccb479681a20015000480345da00a0106c1a3e5ad24cb44002a0009006802871e62408b44cfa71fbb40e5d9e41200d17680106c1c798977256c092933ca6d2d1770a3e26f82be027c7f959688002401a2e140212d10068b82132090078f7ab2d37dee15768bb4441a20009006c803c01a00b0106c2338d100048036401e00d0020d839af6c858d84b44d789be68d56e41200d9006802c041e7fbdc91f4637a7945a5b200d0059b65a200f000b1cbb2d100780058e05e6f79688002401e00e344b8c090028b82be3fc7356498b314048636458122dcc85c41b2204df05c21b211ebc6d90e50f3c11b27a9e6d8e344412bc99e4873576a8650f87f015e3c45d95b2e8264acb44cbafb44b8cfb02872dcb9045cdb2143890ece5a25c6bee3449bf4b8d84b443028041c7d96c9ab3cdb9e71ac910d65a00a1c0b953b39681c6c2c914bbfc85008344a9cf36a0b2c112350a5d6aaf768c8f92b2d005814020e67fc85814020d805ca9cf36aac850083cb0d208361d8b7f217468863479049418106c1a324b92e4820d5cd55795dbb1a96802c6c1e54ab08966852d55adbdb2e02646cc8d132a6c1a325868ba42975aaa95aa86bf856404c8f91a262cf9ac1623d0a5d4cd5675f585647c8e3ec66bd58344bad1c14822eb56402fdea8b9685a21 0x8090c6cd8165b904860593e65a218090c0b0461ce0360b14ebe5a3829045d486402f1deb2d085430136273e38d192dc826c6c1c5bdaecb4209b139f1b070139e52a0a94d8124859b0eb590a86392e4b455b2b2e04e0a51d8aa27168e0a411758a8322d6f5cb6208852090c6c8605ec68d9ae5b218f3220476c85217b1c0bd5ef2090c0bd8e3448834090c0bc81591c0bd9d2cac5b93ebac57d72090c0bd8d1b1c0bd8fe0299b24f55cb24ea14c116c71cdb4e4f305494936558b504b83208360e41d6c42f6360e345412ad95ce5b162ecc7641218d90c62d428725c96c41071a26d409289066010c162b4a25a3829045d59e466fc346468d96270955a3829752b91a9025a2baf1f5bed134aefeb62d5e731e761f63160d6a2f6df7e048cb4466badb299b64c51e27ada3cb4501200d9a013cbefb248d5a381aacdd6f58efd209bde6f0f5c6177f2d930c7e688c82401b3467fd97ab6445ee21deffdd78dbdf592381fcbc45b2f74139e376491abd77d966eaf56895a1e3377de9621704d6fe5a3cb651b2735e2627180ba364e4bce6fe21037bb644ef58efd2f3787ae7d5fcbf3c6775a6904def3787a89c0c4206095d56248e07f209e59ba05d1b29ac91c0fe5a3cb450128ef5e7f4e70840de22cdf36687bbf978d85c1013405ccc3d163866f5a3ddb2e15743dfc1643dc2f6056c6cd8879d60b9d60a9d60b3ba57b368d9cf)) (branch 128 (branch 127 0x59e19a8ea1f232d66c8002401a20095eb52e87c8f76cb85dd0f7fc2a7f8120887945b96c9fe0b9459a2516bc590f180488054410f10e889e00a4b21f205401a20095e50d596aa72a2750b028041b070874ac4925db12f3dad1f63ccab51d43e44758122027d687b65d0f7be8ef49cf42760b028041b07080b2bacf0eef169aef85d42e20878b3445812e870106c1cdb03c12e8702c0a0106c1c794982aff1d968934638ec870106c10f39cd139c1739d2084b449a3361f22943c59a22c1516048b020d85f84ad8392e4854ed38092ed4a1e64c087a97c85c58122cd9167b858d85b90b9c66c9ca0b1e50668967943c152c73cd59c7bf78699f9be150e43c43abc402a1c87c8d11043c01a200d970b0106c1c19f409f10ff375d4b65c2c0a0106c1c25acf312d8dd1d6799d7f287c8085f9710ff012ff0f9688b21e2c8780020d8438689da710f1e688f05c7a5a264c08485c59a22cd864ee7e7ed12465ab02bbb02441a220beebe170e43e40488101dfb6492f054a24d1000b80055d0e050e1a1e9a3e5c793b9fafac870106c1cd30fda200870106c1c43ca4d2086d9d61570a1b071b26ccbbe049cef5ca1e2de75b440010688b05c59c043e79181e596f48780344002a0009000bb820d8143eba62242eed8397d496672da6275a200d8381733eb896313bda20009006c1c798921e67db642eed838f312f75bfa527027c943 0xc001200087a92cdf7bb65c2ae17743dd7765d590f1043c002e0015000480364010e05814360d1f10ff3acdd43c002a0009004381439a642ae14344d792d6bb3bc2e0009006c80058f3fd2d970b1a264d2166f9b21500438e364d1b6ca1c71eed1990f75df057c6cf8ff1c43835ca2e2af953cc5ed50ccb787f0a3f093f1da5f05d89ab55dfe5a143c31a218084b92e21cb568b6b3cdb90f28960289c5d9041b07242b6361854280aeb2d5fc13221e62c92b609757236ba92f5eb0ac8f91c438cd433b4de0a259a87e0a4825d1ac99c85ad0a1d688605c302bca1c681c68c9757d629edeb904241071616f5c85ad085430121887093b7596842a18871cd32d0a6bd482431c4fdba8cf813fcfe08ef087aa13d21ea0956cae0b447287e0a5d49e48ba688805c41b0c176ba50c86a4cacd39577f20885216b42150c048605f9683ab39604c81516b7fc852090c0a94181278bd53b9c82214b42090c6c865b90a5b218d83678049da9045a2ab2ab46443e40de7c9f5760bc20143f2210a5d62a34a82c872dcb62871a06c1c7f014b35e25b0bb802910a1f9d62a4259fc057843f8de43f81af0c5f0b8f017504ac070450ea1c04300952287e20d57a502eb2d919a59c47fc325810efa24f1ca1d106f4b886448d9a320240042b72748cb2572365c12ebdb085fa884102e54e0b95e99cab2d51010e05008360e2950b4116c5dc12f28) (branch 129 0x7441bd3a2191a320244042ace7a108008014020d83880b05c38121cd90e7877ae275a22c0916108021ceb000127290e38f2834b44e338873203220de1e5bd9a32085651dc14344010e3401438617a667e05fc68f821f34c882d10068028041b070126ccd9366f79108b340d838151e0b8f3447828f5cb44590f1668803400821e2cd1160b8b4b808526a441f5824901024a24e084002e00871a0041c68f887f9b674b65de532681b071b26ccf312904971a44200177041c4073fc6c3d43e50e882d1000a80024004068028040b9f4d1f043e5b91042a00090068028041c79fee8487ecf32665ec1732610f92d10010028d32874410a803400838d9346df2874106cf8e0e7867f957cb1e17e64f98bdaa1996f0fe1b3c02780bf025e3d5298d9c59e42d75a096894482cd291b3cd59c656198a59008872310b4116c417f629766545216822d8ba0be2931eb96c4110b4410486080d1904326d96c42d101b25ca43cb35220b664f5c85a20cc82431a2a095c5348e44391a85ad8bac9e465d14c0d0fa253ccb4287441649bad90078029fd3440886b344010f001080324080871a00a0106c1c43ad085a14822d8bb8a625a143a20b2408087028041b0710f0e688705438121cd90e78756275a143a20880871a071a258e43cb1cc94b1cd834194fcb4220b2488400406802c707bd027c0bf8d1f192f966441108005808360e054d9 (branch 130 0x8126ccd936664be7bcb422100101b070123c151e0b8f0214a0943a20b24a1e00c90871a00b028702be05fc68f887f8c97cb328744168028702a6cc093666c9b33cc4bd7287441967b9fe48828780340e361f534b4220b24b44004068028040c9f401f10ff109f3750cb4220b24b4400400a1c049b33cc4b4cb42c92d0020e054d98126ccf31200e67f9fe058ddcbce2a3905c8fe243933cc5ed50ccbf87f0d9e013c057868f087f15f2ce2d085208b62c94b2c879659a25966c1ae19e2319e592e6842d0a4116c503fa91f130d88221485a8759204043816050e35f44e82214880870287192aa42ad150ba855503e1eb208a1d101c6c3c4f82a875a10b429045d63780b7d10fde42d6850e882c9ac982021c6802c041b0700543ad085208b62ed62810e882c9ac98d0058083809f02fe347c16f8c9fc964d64c722850e882c9ac98d005808360e7aa8a42d6844164d64c1010e020d8163e9a3e21fe087c64be6990b44164c43808054d19b268cf3fd21682001cff198e4c7169c9ee15e06e66b98bd486ed32cfac9f21d68429045b177d720885287593040438d1904323259259310e339511ab4542ea095943ac981439da6c0164f84d43ad085208bbda74051950eb4214b62eb15f4506721485ad0b1864c648101a00b02871935924416842d2f1045b18a10b58c32632434014020e7aa8a4296858c32632408016020aaf417 (0xf1a3e21fe087c64be4b18041c70104a720f991e22792fc35ccaf35f6a8c00f0d9e013c29bc05f868f0c97864fc652400b42168520834c3328a015924416842d2056c591c8c860047d123590442967c630c98c902021c0b028041c66165d649095a10b429045b176411630c98c90200500838d83070c70ef10bc9be67780b996e6ee62f35f4410f86022c98c902021c0403ece363e886fe5b10459018c326324080871a00a0106c18cb268da8751285a14822ed2325b10458c326324080870280418d06108321e0ca8b05c182a0cf0663f03f2e797fcdfc19c1bccf7335cc1daa0b5f87f015e02fc077843f843786378f4447ae58a32033e31864c6481010e3401605008360cfac659244143ad085a14b62eb13c36f22f969c45f2b399be447333cce734f3073be9d6c4c2d9704b85dc737a1ee48d098a12944ed15b4638c3c07c11c85e6539ab843992e64f99fe64398fc <<< 1400)))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x14021094930e13920f059015918f0908030a8d8c0d0c118a8b898e880407060b86858412831687828117, 0x201048603850084830607058281, 0xc0d0b8c0a8b098a060708898887030086058504028483828101, 0x0, 0x201038604850584078382060081⟩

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
