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

/-- Accept a path whose vertices are distinct and avoid the initial occupied mask. -/
def scan : Nat → List Nat → Bool
  | _, [] => true
  | seen, x :: xs => !(seen.testBit x) && scan (seen ||| 2^x) xs

private theorem unused_insert (seen x i : Nat) :
    (seen ||| 2^x).testBit i = false ↔ seen.testBit i = false ∧ x ≠ i := by
  by_cases h : x = i
  · subst i
    simp [Nat.testBit_or]
  · have opposite : i ≠ x := Ne.symm h
    simp_all [Nat.testBit_or, Nat.testBit_two_pow]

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

/-- Tabulate a map on the finite source of an embedding. -/
private def coordinateTable (n : Nat) (f : Nat → Nat) : Nat → Nat :=
  let coords := Array.ofFn fun i : Fin n => f i.val
  fun i => if h : i < coords.size then coords[i] else f i

private theorem coordinateTable_eq (n : Nat) (f : Nat → Nat) : coordinateTable n f = f := by
  funext i
  by_cases h : i < n <;> simp [coordinateTable, h]

def PackedBoard.positiveEmbedding (s t : PackedBoard) (image : Nat → Nat) : Bool :=
  let image := coordinateTable s.size image
  let indices := List.range s.size
  uniqueImages image 0 indices && indices.all fun i =>
    decide (image i < t.size ∧ (s.diagram.marked i = true → t.diagram.marked (image i) = true)) &&
      allBits (fun j => t.diagram.edge (image i) (image j)) 22 (s.rowBits i)

theorem PackedBoard.embedding_of_positive (s t : PackedBoard) (image : Nat → Nat)
    (ok : s.positiveEmbedding t image = true) : s.diagram.checkEmbedding t.diagram image = true := by
  unfold PackedBoard.positiveEmbedding at ok
  rw [coordinateTable_eq] at ok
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

private def degreeTable {n : Nat} (f : Fin n → Nat) : Fin n → Nat :=
  let values := Array.ofFn f
  fun v => values[v.val]?.getD 0

private theorem degreeTable_eq {n : Nat} (f : Fin n → Nat) : degreeTable f = f := by
  funext i
  simp [degreeTable, Array.getElem?_ofFn, i.isLt]

private theorem flag_iff_inside (n i : Nat) (test : Nat → Bool) :
    (flags n test).testBit i = true ↔ i < n ∧ test i = true := by
  refine ⟨flags_true, ?_⟩
  rintro ⟨hi, active⟩
  apply (W402.EndpointMasks.member_unionMasks _ _).mpr
  refine ⟨2^i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩, ?_⟩
  · simp [active]
  · simp [Nat.testBit_two_pow]

private def PackedBoard.hazard (b : PackedBoard) (deg : Fin b.size → Nat) (i : Nat) : Bool :=
  if h : i < b.size then decide (b.diagram.marked i = true ∨ 4 ≤ deg ⟨i,h⟩) else false

private theorem PackedBoard.meets_hazard (b : PackedBoard) (deg : Fin b.size → Nat) (v : Fin b.size) :
    b.rowBits v &&& flags b.size (b.hazard deg) ≠ 0 ↔
      ∃ w : Fin b.size, b.diagram.edge v w = true ∧ (b.diagram.marked w = true ∨ 4 ≤ deg w) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_ne_of_ne h
    have live : (b.rowBits v &&& flags b.size (b.hazard deg)).testBit j = true := by
      cases p : (b.rowBits v &&& flags b.size (b.hazard deg)).testBit j <;> simp_all
    rw [Nat.testBit_and] at live
    obtain ⟨r, m⟩ := Bool.and_eq_true_iff.mp live
    have edge := Diagram.mem_neighbors.mp ((b.rowBits_mem v j).mp r)
    have mark := ((flag_iff_inside _ _ _).mp m).2
    exact ⟨⟨j,edge.2.1⟩, edge.2.2, by simpa [PackedBoard.hazard, edge.2.1] using mark⟩
  · rintro ⟨w, edge, mark⟩ empty
    have r := (b.rowBits_mem v w).mpr (Diagram.mem_neighbors.mpr ⟨v.isLt, w.isLt, edge⟩)
    have m := (flag_iff_inside b.size w (b.hazard deg)).mpr
      ⟨w.isLt, by simpa [PackedBoard.hazard, w.isLt] using mark⟩
    have bad := congrArg (fun a : Nat => a.testBit w) empty
    change (b.rowBits v &&& flags b.size (b.hazard deg)).testBit w = (0 : Nat).testBit w at bad
    simp [Nat.testBit_and, r, m] at bad

private def PackedBoard.quickReject (b : PackedBoard) : Fin b.size → Fin b.size → Bool :=
  let deg := degreeTable fun v : Fin b.size => (b.diagram.knownRow v).card
  let bad := flags b.size (b.hazard deg)
  fun u v => decide (b.diagram.edge v u = false ∧
    ((b.diagram.marked v = true ∧ 2 ≤ deg v) ∨ (3 ≤ deg v ∧ b.rowBits v &&& bad ≠ 0)))

private theorem PackedBoard.quickReject_eq (b : PackedBoard) : b.quickReject = b.diagram.quotaRejects := by
  funext u v
  simp only [PackedBoard.quickReject, degreeTable_eq, PackedBoard.meets_hazard, Diagram.quotaRejects]

/-- Test the side of the longest path before asking for an endpoint witness. -/
private def Diagram.guardedPre (d : Diagram) (reject : Fin d.size → Fin d.size → Bool) (order : Nat) (u : Fin d.size)
    (flag : Nat → Bool) : Nat → Bool :=
  let atPivot := flag u.val
  fun j =>
    if h : j < d.size then
      let v : Fin d.size := ⟨j, h⟩
      decide (u ≠ v ∧ d.edge u.val j = false ∧ reject u v = false ∧
        (j < order ∨ atPivot = false) ∧ (u.val < order ∨ flag j = false))
    else false

private theorem Diagram.guardedPre_eq (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) :
    d.guardedPre d.quotaRejects order u flag = d.precheck order u flag := by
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
    (b.diagram.namedMask (b.diagram.guardedPre b.quickReject order u flag))

theorem PackedBoard.bitSurvivors_eq (b : PackedBoard) (order : Nat) (u : Fin b.size) (flag : Nat → Bool) :
    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by
  unfold PackedBoard.bitSurvivors
  rw [b.quickReject_eq, b.diagram.guardedPre_eq]
  apply W402.EndpointMasks.sweepRowsAll_eq
  intro v t
  rw [b.diagram.cachedNeighbors_eq]
  exact b.rowBits_mem v t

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
  unfold PackedBoard.fastChildren PackedBoard.fastChoices
  rw [storedPivot_eq]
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

/-- Read a common literal directly or a Huffman-coded magnitude above the cutoff. -/
def Packet.field (p : Packet) (tree cutoff offset : Nat) : Nat × Nat :=
  let (tag, next) := p.symbol tree 32 offset 0
  if tag < cutoff then (tag, next) else
    let width := tag-cutoff
    (cutoff + 2^width + p.window next width - 1, next+width)

def Packet.codes (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let (x,j) := p.field p.pathTree 24 i
    let (xs,k) := p.codes n j
    (x::xs,k)

inductive Step where
  | copy (old image : Nat)
  | pivot (vertex : Nat) (routes : List Nat)
deriving DecidableEq

private def copyInstruction (op : Nat) : Bool :=
  decide ((23 ≤ op ∧ op ≤ 25) ∨ op = 47 ∨ op = 48 ∨ 96 ≤ op)

def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if copyInstruction op then none else
    let (keep,_) := p.natural p.keepTree j
    if keep = 0 then none else some (keep-1)

def Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=
  let (op,j) := p.symbol p.opTree 32 offset 0
  if copyInstruction op then
    let (slot,k) := p.field p.oldTree 96 j
    if op = 23 then (.copy slot 0, k)
    else if op = 24 then (.copy slot 1, k)
    else if 104 ≤ op then (.copy slot (3+4*(op-104)), k)
    else if 96 ≤ op then (.copy slot (2+2*(op-96)), k)
    else
      let (rank,after) := p.natural p.mapTree k
      let image := if op = 25 then 2+2*rank else if op = 47 then 3+4*rank else 5+4*rank
      (.copy slot image, after)
  else
    let (_,k) := p.natural p.keepTree j
    if 75 ≤ op then (.pivot (op-75) [0], k)
    else if 50 ≤ op then
      let (count,h) := p.field p.pathTree 24 k
      let (routes,after) := p.codes count h
      (.pivot (op-50) routes, after)
    else if 26 ≤ op then
      let (route,after) := p.field p.pathTree 24 k
      (.pivot (op-26) [route], after)
    else (.pivot (op-2) [], k)

end W402.LongestPath.Fixed

namespace W402.LongestPath.Adaptive

structure SmallGraph where
  rows : List Nat
  marks : Nat

def SmallGraph.row (g : SmallGraph) (u : Nat) : Nat := g.rows[u]?.getD 0

/-- Enumerate set-bit positions in ascending order. All boards have at most 21 vertices. -/
private def walkBits : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, mask =>
    if mask = 0 then [] else
      let rest := mask &&& (mask-1)
      (mask-rest).log2 :: walkBits fuel rest

private def walkOptions (g : SmallGraph) (order prev seen : Nat) (up : Bool) : List Nat :=
  let row := g.row prev % 2^order
  let available := row ^^^ (row &&& seen)
  let first := if up then prev+1 else prev-1
  let second := if up then prev-1 else prev+1
  let leading := (if available.testBit first then [first] else []) ++
    (if available.testBit second then [second] else [])
  let preferred := 2^first ||| 2^second
  let others := available ^^^ (available &&& preferred)
  leading ++ walkBits order others

private def walkBuild (g : SmallGraph) (order : Nat) :
    Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, word => word
  | fuel+1, step, prev, up, seen, code, word =>
    let options := walkOptions g order prev seen up
    let next := options[code % options.length]?.getD 0
    walkBuild g order fuel (step+1) next (decide (prev < next)) (seen ||| 2^next)
      (code / options.length) (word ||| (next <<< (5*step)))

/-- Read a completed path embedding using only the recipient board's unvisited neighbors. -/
def walkImage (g : SmallGraph) (order code : Nat) : Nat → Nat :=
  let rank := code/2
  let k := rank % order
  let start := if k % 2 = 0 then k/2 else order-1-k/2
  let word := walkBuild g order (order-1) 1 start true (2^start) (rank/order) start
  fun i => if i < order then
    (word >>> (5 * (if code % 2 = 0 then i else order-1-i))) % 32
    else i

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
open W402.LongestPath.Adaptive (SmallGraph walkImage rotationImage selectPath absolutePath front)

def fromBoard (d : PackedBoard) : SmallGraph :=
  let rows := (List.range d.size).map fun i => (d.edges >>> (22*i)) % 4194304
  ⟨rows, d.marks⟩

def Packet.read (p : Packet) (order : Nat) : Read := fun d position offset =>
  match p.step position offset with
  | (.copy earlier code, after) =>
    some (.reference earlier (fun _ current =>
      if code = 0 then id else if code = 1 then (fun i => if i < order then order-1-i else i)
      else if code % 2 = 0 then rotationImage (fromBoard current) order ((code-2)/2) false
      else if code % 4 = 3 then rotationImage (fromBoard current) order ((code-3)/4) true
      else walkImage (fromBoard current) order ((code-5)/4)), after)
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
  (0x6af873e185d4f7bfdc8400 <<< 4008)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x626160504f4e4c888786181785844b838281, 0x28101, 0x0, 0x0, 0x1020081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 6).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P06

namespace W402.LongestPath.Fixed.P07

private def page (_i : Nat) : Nat :=
  (0x763793a3d5628c8f66c68d17f0b4333c1b7dd67cb5cfa9f20c20 <<< 3888)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x62301d1c696160504e8d8c18176a514c8b8a4b898887868584838281, 0x4830282018103, 0x606, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 7).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P07

namespace W402.LongestPath.Fixed.P08

private def page (_i : Nat) : Nat :=
  (0xde87e1384449b59bc34e739275bc15720fad4da8d4e4cfbfa5caf719ffe32964b37a5a8a16 <<< 3800)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6f6c6a614e4d30201d1c9190514f8f8e8d178c8b4b8a8969888786604c18858483528281, 0x5030484010083028281, 0x505, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 8).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P08

namespace W402.LongestPath.Fixed.P09

private def page (_i : Nat) : Nat :=
  (0x983690fea97ff958758c5b12afacbefa83953abb674fe7bcaeddd3e41a7448f126 <<< 3832)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x4d1e4f8d6b6968628c18508b8a52894c534b60881787868584838281, 0x40301840502838281, 0x0, 0x101, 0x2010081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 9).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P09

namespace W402.LongestPath.Fixed.P10

private def page (_i : Nat) : Nat :=
  (0xa56931bf4042f5ac044afc1276b078b459306a452d8d62275e579ccf547d2e0dc95c874abae43f622a3179dbf657bff65f9b030d6fc1c34ef5616e6ee1860959bea9e7f8dcb7c723ef762eba5b3b68c0d55ef01e0ca19ce998d5bf00cfb2bb5f0344d3ad128de69d8fc7d71d00 <<< 3224)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x73721f1e98636151503021976b699662954f949368534e4d201d549291908f4b188e8d8c8b8a8988174c8760868584838281, 0xb0a09050c8f0807068e0f0d8d8c8b0103100e8a890288048786858400838281, 0x606, 0x70382080181, 0x104038382028100⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 10).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P10

namespace W402.LongestPath.Fixed.P11

private def page (_i : Nat) : Nat :=
  (0xe7805bc32747fa568663a39994fefe56fa152ff54c5ba699452a4e8b29fdfcbc97bf37b9f968b9d5cbf29fc91067b35d7ebe5f3721972c873c42ef9892d7153c6e9d841c4a0ab4f76fbbd8649f5edb417094bf3d6a58ec373b72c6806f2edcebb9bb4640ad2dd2d843afbe8beea6da8e9f66a3910e26c7ebdbf1ebbfac70a2f9fe3ebef6ce68afb02560e0e15d6616e82ca062f8b9389f802a5d5d72aac6b8279df421f5bcee2a7aa771e3602c20feb725eceef0d0f4d59494e0 <<< 2608)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x6f656353231f6c9d9c4f9b1c699a625099986a514e1e1d97964b9561944d302221209354929190178f8e8d8c524c8b608a5589888718868584838281, 0x10907060402880803878685840583008281, 0x607, 0x70d8402830882038101, 0x30102820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 11).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P11

namespace W402.LongestPath.Fixed.P12

private def page (_i : Nat) : Nat :=
  (0xe3c20372579a2c8f68984d2e07a269d8b19309a5c0f44d5f615dbd8fddeaf4aedd76bb62dcd2e07a7cb19349c5d2bd102fb4b63f3f776f5e954fec07e9d87b73aae272ed557ee7a7aed3dab2ed3bcf6bc554fd7d2a03a3f0c09f55d2b52a581520dd7313583d5ffb016d133baf4e0477407a5da6be1066e0e7c5fbdebf0f32b687ade2725322a4757c7af0d046c4c698f0d076c34825c3e8a12c10eb685e1b131a636cdedb0d229767d6a0888140bdc5f4e7d45e4dba685f75fbce287da90b5588eb6f54735020a16fbaf3028d05af20c0ea141f8d7bd9ed533de796cf6f4c368ea03f7e6b76fbd70295ec17a34bf0a7757aaa585502b090879999bf38f5b6f4b0dffffdcb885b550e2d342c7a6d3760dffffd6665fc4a8dd7163e455542dd6c3eef74bfad9f35283f38be9156d8d87bbcced6f6fa3ffa937e3368156e7964acb6c6f4787eb7f587eb4e606427083690a37c9aee9dca3ad3daaedca9b33f224294e07cabbc1bbeb332e26df3ab8077545fefe7ffb92a2c27fc0552ac2617ffa0ac755770b4e39026f62d993939df359725739d8cced635a4e4156f6e69371e0f1ae3abebcfb8efcac971faf58cc6f33cff919c201a48a7a13b7df849577c7e3f5e7fec78ef9ac45df1faf2d89318cc6664c94ed33909106d31d1a1a6780d957eff1f3ff5639f675309c590cf108d1f37b9bc1e332cc9cda63220 <<< 48)

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x2f23a764a673715451a5226ba4241f1b726e686350a3204ba24f4da121a06f6a61551e9f9e4e1c6c9d9c9b9a99695298971d969562941893929117908f308e538d4c8c608b8a89568887868584838281, 0x1615100908960f0e9517140c9493049291020b900113128f0d0a8e8d8c068b8a0703058988871186858400838281, 0x804058307820681, 0xb0a88110587860819078502840383828101, 0x401028382030081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 12).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P12

namespace W402.LongestPath.Fixed.P13

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 1 0xfdfc94b3a67bf4a8952bdab7fd57ab63dd9e16c2f8dbce206fb7f69a30d5ea9d571eeff0ae16c6cf9ed0dbe952fed03e573cdbdfa96e7669d9eff9a3135b9ceffb6ffd0ad7fcd157dfa771037feb9cec629fddc619c358dd73b8da2ff357ac759c7bb1c3386b1bae7b6368c43a87ca673b08da997f4d0fb53f3b1ba4b367cdc6b34fb07db9d1ce9adb8d0fa16ec39fdb3b17f3a708b361745cf6eb5631d139f71aa9dd8668df6d9f6d4b9bf3ecfdddcdc61e3b6e7bdb3cf2eeff38cf1fe7ee473ab1fbe76dced0e7b5de44fab7dcedb9e7b63e877268653b3db3e943ad5b7165fbe75ab8de447ab39ceb570fac6fa40e5a3fde5998f7b7fef8a71899bc68de3e6f256b5e933735728cd1f3d2b47ed666676933ed0dc6eb13c0126fec93adf639ae4edbfd7ecdff379bf45dfcfc0ab9ab5735b640563b7ab9c657b2ff9c4e4e3754c9cb2e235327ac2b56cc9bea5a727d54a873eab431b5ef0f9dfba65e4dec9ffcbcd2c70d9ff05d06e17076e438ade79c59d6f44eef1661bc6f019dbcf536ac3348b3a1689dd656602c6b20cc106b011ada534720fff8b74e7010f8f18c456f78837872eb80599b9cb04d1833ff6c7aff4439735f1def5d0ec0dad46b17cff79e863e2f1756423bc59009e6f00d72c80e08ffc84763f8c1fc988e01ffa6651217ce4cdd674e7118e996baced2553d7801bd9825982b25d749f53d0937a26949 (0xf6730956dcafc3718bed276931a6c34f9e47f0d3cf8257557777c96629de45ecdbbb7883ab5eede3ace83a27776adac1450511073e09870f56bc3f0259d2744eebac14504125f121f195600558a2cf8aeca08e80f5fd57787c4506e1f9e74c391bc725cab149da53d5546b06be6db6a130e1fb4833ecc02e0d3e2b1eb7dec9cf5cf5ef606f75198f6ef145e3a41c95bedda4af8df84e0d7ec58dd19387766b1aa39c5beb5a6cdf9a45a4f671ea4eb8040824b3f9b9562b2ce0d954baf9a57abbe5aea21fd0eb632dd6be85d86e85fc4ff9f05ac73cc66de2d21ea1b042829d2897c574206a460c186f25a0858ee06de6a3e86f208fd146abc8214de4137ba86cb7faaff76ecca9ea753aa4124b6608525fcdbeb2a7f32f94bffc52a75c9d8a1dc382ab49dc6787081e9003aef20a37c06ff3080009a6dd496f3bf97c4a0ef709d7729fac56edd69f2afcdf675571e070817355b42ed41c200adbcccb766fb4e4af99f0f179b3ac6dfcb6276d4381c216bd54f99ceda83850f25049331b36d29bf257c8f878ff99f53131c1e07085be57b69e41a5b48deb6e6fd3f65d241756b4bbfd2b011669b0da6f1b8d10 <<< 672))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x71256867ac197c756bab632faa7372a9504b1f551b6aa8a71c24a67051a5a422a369564d206ca2a1a09f4f4e1e6f9e231d619d9c539b9a999854974c969562522194939291908f308e178d8c8b8a608988875718868584838281, 0x1d159d0e0a1e1c139c0d0c1b9b161a189a11991998120f0110970396950994080b06049307029291908f8e8d8c8b178a898805878614858483008281, 0x409088382068107, 0x1d1c100f0c04931b1512920a911e0b90198f0d8e0806058d078c8b8a898887860285018483038281, 0x1050284038382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 13).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P13

namespace W402.LongestPath.Fixed.P14

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 2 (branch 1 0x6766e7f35d5ebd18ab9f59f5a3fdcd4ed1db3e71ded68a5de5d758aeb0a17e4c1cfacfad1fee2e6a768ed9f1738ee5de5d7e85a453d24f18506a323c9873383c68c3e9cfe37af4861bf48e11dd5dd7bc915485d7d4aefaaa65528fb175dfeb1752ba95a427594df28ebf47db9c537aa8ef70e3c4a2fd1d7ee58baceb3eebaf388af3175f5915aceb3991749fd7a43b4f95032be7748e95fe5afc5e733d2f7a2b4029a0d3e827786853bbab98c7d5bd0cff73270ce21f2d88ef18cb4b817352dab9f41f423fdcb4e11c33e67b95896df818a572f5b4b7beb678d6ba09ebf796d21752bbeb2814e43d4dad04eaba854fbc44a0d7cc5344be297f7f21757de92df9b1e6dd175651334d86791a21ef5a5733dcb9a837ccc270573edb2b71b56aef7eca3a21af798d446afcaa6243fbde9ca609e99f45e9e6df54c56bd6fbdf636563a96b48e0c9fdeece745531748bd677fa162b5aeb2a993142b189d5ad431fbabf62463175f58c4e87718449af560625ca4a71d2efeecb7dd8db9b45a5f7add037f7bc6a82f7eb7f7aaabd955a114ed8a083bf750cebb127750e8667664e2ac7cefb2f7bb2eac758fd6cbaf72bfacbb8ae1cf58f9dee5797a5cf38b3aadf7c852f761759a23e71332aa1b599bc29ad3163ef0a6b6ef279d63e5559ceabaf2a21deb3447ce265671a57ab1d59f5a435eb5f3bd7624ab02cd4c4eb485346bd347422 0xdddac73eb8bfaeae3b114afcdf7b522db88ac455feb8e5ae9af358f6e228f57a68e747d7dc7abf916ec42b5762078e0ec477abcfa6fcdecdb7aa2dcb49fb1341dd36a38f469f961aead699469f961aea9abfa5e9a4bdad2fbb95efd7a5137ceaa38f4bd4e0d5f3aad32966a0ab346bf9a779aad5aacd0b986c5468be9d3f95d3f35bff14479a435681167933bcd06e6adfbe1f933fae43467fe57cd2f075f3a79dd1ce9efaff223da01cad44eefd4e1ef195b5f5bc5d545cbbcd275efde1a5362b578f55cc0166eb6352d8f7bed2350b86b6f1cdcb6af7b55fb3388f71b5225c9fbea952d489727aa856f748a02bc6f1d99c7e0cd292bc5baecec91cbbc3c7f1e54d138b77c7f767649f1f34fedb686dd6f0dd86e759a03a49a50a78bf4016f89edbf7f115a3d14e50539e0f4b787b2b65fc072a7edf3e7d7e5a8dc05175dbefed1d5ea8711cf07a53c3d9511bc0712de7c7df7a8bf1183aa45652eca5c4abe6b5a55a5ef30a9f85db0a7a0292113143b3e5b33820890c5dbfe847ef80e53ca3d41b1b8758a4c4c3f0fa144c74ad596bd5365add680b0b8730aa4c5dbfb38237017b1c4e27043822ff6bd69ae8affa8370c01fb4fbab5b38170138a57d60bd8e72d184dac7d0d626fcb07858468bba5e143b524f8fbda8e60262afbba574793dba4c2225f87e9725d1f5e160711137e9e0c9f9c9da406ebb52777837e5d743cf) (branch 3 0xb5080d49db5545dd66ddd21a31e2af57b53f0ead4fc362bbc61fd8efff01af51d0bffeed5edeffbd1bd8de1889d727aab5a78a388378a5ccbe255207340b694664b0d7affc797589551db6f1bc7362fc47ea136bd7bb29a47df77a87e36ed3bbf7237556eb350da3df79388517dbef2ff2c1c37142cfe646f7399cf07af2bc3dcdd5ee9cf064c98434f26a9e5c2f91973c1ebcaf0f739e0c9930b363c7962ffe0762c25c3ed577f0818103ec4f3704e6e0861c0f5e757eef1ff8bf261768689f6cb803d62931c7133261f7517d9c0b72a2e027bc868a14d7703575e8771cc9ef4128fef4902e3c0e176a0c3013bb8bae09f694c526ff2602c2eddae6664c383eebbf96702e027b366db4a2e73ebf5f56ffd297fdc657e1bb7d049d864a589bb999823c77e64a593d4c326019da64d87a15ff10c861331a9e9321846e02706170069d6db488c23701336c99db30fde9205a4081dde3f358f4e444d08a4ce5affc8a05f9771c778de80b0bff62bdd586973972b859b56c807c4b371361be171230bc350d78227097de9dd46bc9321205bebee97ab95243bc82e0d82f02cd8103c991a385ad1e596d5b6e0bf59be435e68d84e8abe3ff2341eed7a3429761205665fe12be690efdbe5e4dfcbcd11fc3dcc1e0f26e6777766abc198ad5492b838f3ded16379706ef6dae6735f3c19f9f93083852ba5b7be2710cfc36fd317edfdbc9 (0x85fec67faf2a9be3cc956ec01c2f60d06ed3cc5e3f016170c873d4cf324e73d4cfcfc039da3af3d9bde3fef7df908721882da62343e0721cacf21e4237f7ad0069a9c87c3775a2a6d098ff17dfba37f7e8a47bff03727783cfd96ecf59aef6a3238a3669fc7fbdf8decde39309f27446ae9ef7a130daf625c985fec5cd874f8b74a97ea9956538f9e58b7ea17143206d6081e9e8328cfc976036a375c38f54f519e64cac9865028127e8d78d72bf7a44d8bef4f9cc8de2721ebc12ee48a2cca1ebb124a6ee7931a372a29ebcb2e93e42ecdcdccca664a3e54e8ed6ef00e0e2b3a605edd75994df73b959f806f04a1b8160afd8af6acafebafadccda16e085546f6b33810c361948c27cacacf584acac1beb7edcc27b34fdacf958ce772b3f0953e1e2dacfc672b0bad8b3633f203104d0d417fb15e1595d1076466d1eb24fc733b959f9224951310e55d649f959f76362e6c59b017008068620bfd8addacaeeb5dcb35762b9ae398ce567e48a9d9f24300d00990b4390de0b833ffe0e271fc56ca7d961b3a71d0e02c8641e1d0641c0740 <<< 888)))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x706e677175aead74ac736856ab2faa6b6aa952634b26a8724c25542257202362a7a6691e51a524536150a41f4f6f4da31c1ba2a1a09f9e1d9d219c9b9a9955986c974e9695949318309291908f8e8d178c8b8a6089588887868584838281, 0x1c28212026a71a1524a603220801a5a4141b0f2725a31f1e2305a21d04a1160c19a0109f0b09179e9d9c0d9b9a99119897960e951894020793120a9291908f138e8d8c8b8a8988068786858483008281, 0x9040584088306828107, 0xf0a140b1f1a11951c0e941e0493920905910d90198f1d1b8e15088d8c8b8a89880302878607018584838281, 0x5018402830382040081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 14).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P14

namespace W402.LongestPath.Fixed.P15

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 4 (branch 2 (branch 1 0x2391a06e245fed5480d2e0980e9c445a804bae6050253ee78a0540563830a2b0253be8cf092ec0b31750e9c39af47dbbd38630a492670a574be7e244d6cb813093e2af40a00a45057b08a824e2522c10541d7b0e70814bce7b0f9e2ec2c3f3f21cf61e6f3bbaf7de87f3d7d54b3d683dd1aa9b8f706160037423a770054789335873a99e4aa92b6c5560758d7cff2af451d63346bcbe85567cf4b5b3328d71f98d779695b2eeb197dfbecbbee9a8fbab5c154ff2bbc857d3580aace3f755a5c50ae095d766a51d585aab4dfa87579acf96de925d7ab0c051d569b79b9fec183b856a0f704becbefdf5e5df77dcab0ad9d50eb95f2a79b3f3aa7d6c77705ddd62ab7929df7496df6afb9f6170679afbec75db0a1afcec0b639d91fb57da874fa33789a5707d5ce06b5c7b436d8a06e0703829c9626b8fe8270ba0aba258eba2b50be0ee1a4e5c0d44db140dc0e05061692c4d84e058392c785f0b416b9ebab8edbf61fdeb5cdef5d5c7feadd6b0cf0ad3b6387a830c74d3f35927851d4af9e2c93fa28ea34f2d5d5e97dafd9757b3d706d3c9b9d5329c3135ce184a92a11d5e94f2074d9b1dc547937851f6c0939fcfc4cbe8f58de1c24f2fd373f12181eadcd79c341ee093adc3bedad06af577ba71ed794be3d5ee57cf13c93d3ee95d85c1c4ab47acd0e2e85c5d7475f7d6b07b9be8bb6943e247d4048e0f8e3d2eaf578f44 0xd9f890d0ad278fcf2c9e973a783e56b0e7e278f279cefd187dc97c3832dada975d8735d5c7f42b08044b6e4a5d74d5aedc94ba818353fa9027881bf4f409c8583ffc0632a5d6c68fdf8c5c7d98abad363af059f00e7ea139c5f9df0650441c42055e475e0b387066af07dcdcd37837d422f5f38cbdfeb0028f350fd7d758b3721a3db3706309cb0c587f842822122142acd709f8ebcc3fee1715039c219641cfb3e27dc48361475c2cc21b9e53d7c74bbeba23f1d308e794f5cb967ecc3f9c21a7e44c64fbfe7856df11299ce3cac3d6df3e79b3f5972e650b3339e5a5dbcac57135b7ecc3cfbd6ac994373f79e5a5dee57b578eeb31ca3eacb71c1f417f579c1f627eeadf024c3f656c3b8fcc2fbf8c52fe3afe9ff0267dfd361d0c77ad4b147db11c605daa3150eb318c7eafa6f6d8ac8ce3f76dd0cb878189272e7f41e92abca6d952c51f7ec92c7eedd62a193c1e96fa39f3ab7b6f9e28e1559e5beb2cf2cfc4872c4fceb06ab2c26c3d7ceb0e15edb0e08e62bf0f1ac9425879bceb858ca1c7e733f3af3284a35f79b8bc28fa50f95315eff281962a9f9f7e9b387074a01d2c673cb4bb6314fc4873879ee9c27df4732882cca20b3f19c65125357b6f04ff5d856048eada56abcfd5e3e0b1d81ad78f82d9e97cf0e9e59199e4c1616a587596a125f26dbdb15a9b2c33ab63bc26c9484c1867586762a3a50fe71df863f7) (branch 3 0xd760cfe940cb1596126519471de420be136fa8ac7de552c4d9d22adaba0c1b83c35cf95bf37c675777ad4b1e176bce911dcf9d22ad8170e9bc20e911df0bde175d5de73a455d1e08c2ed79ae48c338591cf7b5e918591cf7566dd32166165bc5902f929051b05f122955755a0b13f4415880ca25ab77cd400eda693d9f2e7bd14b93eb8e3283d5cf5e3bea30023ef452f968a651f51c771cc1ee2a6b552db8141bf80bc35e6fac55476be9f1a8ea0a5ec52b57d3e63d1d8077abe9ab3ca659a68cd3c6302756fe6386aacd1d5f4f68ad51ade7bf6296d486b4757d39a5295622a0d79bf0bf7d1479a574df09bdb2a36095cf477103be65f8c3d1deb2837ef0a3cc7aaa1506bbecdef84df1a8ef2a967f51dec568f5e37bc28e15a3bd895d1e319ed4a9744cf4d3c6c2abed63ee337cdf84558feadfaa5ed951b7954bd7c385b5f4eb50d7549b33c1aea93678fab0d8d8506d2c35d526cd4abe44882f42aa342dab127687ca0eb155a5174c20f46aa88eb1958097a5a4a882f55babd5624ed0f941d56945d3083d7aab48eabaad6033ffd6f3fec264c5ac57ebab423ae94ae3cd2ff6fa9d691f6ad39346c173c8ff6ac4313815c7cf97c07fbe1dceafcd9f3fb97df39dada25fdf3983bbaf8f97c9580c2fd601f7f7c92e22b8eb107fb13b9d5f9b3e7f72fb1e76bc005fd8f307758be58e17eb0a0f7f622ca1cc1cebcc9cb627 0x4ee94c279db78107f7c78f6f15e8f5af897297af1e31629ba57a346b18f443f3f3451ebf2e568575f12c3b7244a50960cf3fab10c5e7f3c57bee85555dfcf71ed94603fa69c3f75f5c53dc61fdcfe8bb5845b9ee3df8e6755a7bf0b1f162e16a264776fc22ee6de117063cd26bc48f4674afc3da27c580e41c1f0abb1d7d490bd9f3fab73f162ab6601e6f77e29afbc5238a74afcd396e352bc5e3734e27b2d4bbd7db2f4bd1f0ae53d3493eea396380384f91f24f9ca7a69d47a52f8e03f30729e9a49f5e5602b603dec525cdabaede30f996a070fec2cf73fc7fff3b9fd34917b34ea0005c26ba7dd4777ff176cee3a32deaed9dddb118e351f206a656d2349382e518698a5c7c72c3339461a47f7b5ff95ccf14795aacbc51eacdb05ca30d3173f0f4800ae53d3492ce9f4e338efd22b94f4d24b25c08b5b6204e53d34f4efb8f341a544fdca7a6925071e568f2e53d34e7c3d633740e78b05b602d9ab29e9a5ac486b27d2a6845757c51a3acff6d73e45eef3b93522b496bb494aee3726d64af4e5abe1a8e58658e5cf1b9e362469e858d84ed5b6e9aeb3af0c7c1da70fa63261b4c78dbfce2c3d36e9f2fabec52fce0da2064eeb4e25dd989f9600007caff180507f3bb764961b2c0b0e38e5d38972e001f53b0108c7a7dc62c33ec0004e2aefefdfe002a712e8610f293d82009c55c2a712e82b0e126cfcd672b7f5edf)) (branch 6 (branch 5 0x61d989f9600007f8c0303c3bc9227dfc161c71cbeaec170071a9d8083e3d3e5e2c3bec03edbf95fd9ff80edf610c21c2efb04fb6fe50bb7d841582d77672e33fd3d9f6abefc7fef77660fdeff4f61baff59d840080ce960c3b3c595f8b99e9737f6bc50bfcbd335cdee957c95d14e997e7ec4b49f274cd59ad9345be79dfe1384e0069bdf832fb0c37e900759829559ae3b04fc5582cd2b637ff013d3e77e0cbd62cfdca4b17b00c061c81fe02fee2c59760987fb857f61ecfd92c166b2b3e619e7f48c31a1fd9fe0ca0acfb041855c2cec086e7fd5cf17721e79ff8429824fbce2cdfff5b9a19c5059eff67ef395fd805b0136fe72f7f821d9805e79f6044cfd260b2b8fad83afca2bffb8c15dea99e1aeb207efa6441fbcc5e1beb767b8d30eebf02eff82af5ae17fa431e71bcc9b9ff872e6d34763cb20670a9aaab5e2b3dd9502367379eb9e19e1be559d74a7ef6d454f9f3c7077fc21669d29935b336f85e337ddfb19bf6e7006b9be9e9af95ca8e39aef679f77eabb190647a12fa9ab9f89ad64cf94669ca7dacae7dfea4f42aae43fed521b666e3dec49b5e75fe0336b30119fa4a07bcf5b3e15ce72b6d504c5958b19586767666dfb198419e7e795dab89a830e4c2affdd9f6baa4f0757135fd5061e3ecb3cd6b9e7aed3587161e0f01770e2c780bbb34cd73c7bdd7e871a73cf9e70abb5737f26167b84d4a9cf3ac 0x979d7795d65a4f3613f6d4dee737b726e98bb4d56761ada70bd03c641f5d97ae3c6c69f08a7e13349f4f9fbe71c7bf0b193f78c774fd83df634392ea1aa5ea39aa1c24ea2ade99aa19a7b25e357b8cb50b577f978177226999f6e70007f97c0bad302bb49b3e9722699b80fbfcbe05d7f815dd827ce44d335f9b7df3ffef318f9b3aee6fa5df373b591f7d7cb8a40b0d7dd000fed8e1f62f8bd25e7e2d0295c4f52180b9156fd73ecaeac5b9874665597fbbf6334c3c9b1fa6967e3a03fe6e96b8a0619e08f4114d60e573f35000c7faf22c13fcdff9f585c9ff84b94e0c445866ffb3e8cdaa002ff335a05c9b99f5984b9372cff0005df6bf331340d59c169df9c03a7e4b4b053fd72012d3d58ac31013ff7fcd69c9686fa09fb0f5bcf6b2e23a35a5b6bfe9cf17b05a2b2822b560966e759f6e9d7faa8fbe38e3a30fb6f1de9d99bc6dc6ff8cff1924b742ccbf64ff26b42ecbce59476d90e3bd3091ac8ad77561dc8108f8bfe67716cbf34042fa73ae8e783fb2cb22e96924afb826fdcc5591397601824ff80a4c2f59765cb96224c279dbff159ac9e9edfa32eafdbd2cee09be2f601c7f80c2f4becb972cd278edf3f3f7b3f593cdae58183e788ae73f29dc8172c20079b8d9e2d9e3579ffae6ccd737b01b13c8e1b3f9502eb7faeb687ecb96761615fa8884378093ef3dc908520fa0af3d972e59aae5f362b1ecd989fb) (branch 7 0x9e7d0fe8ffcee03d972e581cff5bb8c45cb39f3ecfe3f72e5224f393ecee6c41f7f4dd053adfcf9fdb2366adfde3b972ccdb9e796b36ae236627df8a95e7ebf641ae9e5fbae59fbce55bcdb375cb3b9379e7fefa1cf3f3c2e3d9cf9e7b9b8d8fb29b4a6b965471e76c41f494da8a066dcefdd91885bbc632727d7ecb353eba958d9bfd9fde3f55596327d73eb155775fed3f5b963cdcb3cfa5479fd79bf759fda5358ff6f65a495822aee9f69c4fa79f7eb8cb5387906e5cb336f723b998b6625d3ed85673cf4e6c88d93cc34f2adf67736aa6f6a4decc4c6ca7298bf2a972ce570e7f1ba0bf5c649a6b955faa140e8503bfbdf706a5272248982be9439c1b9739bdee59a501e63efa6aff8d112b37ee302dcc54b46dbcd6ceb73f3c54946ca58ab06e34ef7f0f737ab2fbce6a276bf7a6bd5f1ef5f67bc84fe9b334f6637713e4fbe888644bd25e14af72cc88fb611a59fb78d27a6fb4bb957e4593b0cdb4077afa97c52002b9099bbfa6f962abb28f1b0179a7f01b5efc63618e8f3d3012387baeba204aa213cd78a52a18679154882aaaf4442f496dd45dc40167e8882d7d4f2bdaf37fb6b686614f1d87a7f9c5471c7bb9247cb0187a445f4c8cbdcbbc932d172ef24940da6f1b90c7f79751409a8fc74dc7495dfadc776c99c1ea4d1726fd320a509dc939611dfd2211a9e96f5809f468ce0630b41bdb186b96659e49c5 (branch 8 0x58138765ededcb114803cfec370dd9e49f0d8b180d9e7b9615daf3cfec3705435bdb966ecf4d9e39ba536ee0eccdb49fddb1fddc6d24b13f70cff69b83e7bda7a1d9a1bb2966f8f2fe4950fcf3fb0bd3db967ef395fb4f7b2f6e59d8f4f6f6cbd03d78b4f69cbdb1e9ed397b72cf2a54b91e05cbf7b4f69895bd61a9edee6dbb9addc695d2b2c883fedb35fbb90ddccc6c8d02238d903772e557198446cd5f99ef7a2549f6a293805ca24c11486ff4b2e65baa2258dc9e8c52bed4379bbe9bde8fd7d42581c47dd690d2043612cf291f72059177ce5a3437fb46249e92fbf75d8ecdde9e5b8e674ac3da84c4b35c6371fe7fee3d5c7f248de1779def703a5b17ef4da54bb28e8e2d00317769ef62e2c40716334c58e19619272fb7b72c5aa7cf679c050045a05e7cf10e9feabda9afd4ebef6e59bb3db27b9179d24de586d3cdded9a29c1019f69e2ddf1774bdf54d334002c71bdfe7d8da62d3a772f6cdf165f8133cd3dcbdb261f9f62ad873efd6ca2d8220f3fb9ded3a53def6f6e6f2397e33cfef7bdbdb367efba7b02a3d3dbd8f02f3fb9ded3da72f6e6e7979679fded397b737735ef1153d5fba8d5a4fd2613a5d54de99a2dda4a9bd1650342deaab5157b72d63eeb48690909449fea175c9ca6000b0cbe95aec5596257896a90ea25db7da97582d517426f236adba645a5ca990f932ca6cba419d9dcee9db2940ee38 (0x764e07a7fcffa6ee4e31d00b6332eaa5ef7fc8ddb21b45e3596469067b081141833b94d902e5320cca6f98ca6cf54b65d2e59e43cffddfbdf566a526f242749a0531a557a35f19ae29ededaed9e9ed8eb4d34aaf5a8f21bcab0e9d61266b56aa265d2f6e3aa5d2cc9996e539974cba6b27b6c24ae8516aa5b319eb962a11abc57544c5709b96cba58a8b5075f3a6275bacda4f693d373649d6eba19074eba59a31565d1b754b75b2f6cbdf75fadf94f7a6a525e2426934e2ab28bde29ededae8e358439c7dd0b552e97ae854ba5993b2dca58b48d402eb552ec5bad974bdb17d5451182f9d6dd8b75d2cdce7b64f693d7b73de1e69e57dd3de9a9497890984a4862a11aa15d45b7cedd6cba5edc55a62d510ea2db75d2f7d77cd7dfbdffc87bd752f9db2f6e3488bc6f9dd8b65d2f6e13f08e6fb3b9def74c7f18f6f1f6aeefbe791f65e5f9deb1ee7eba0 <<< 1448)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x65647d767467b877b7b6197a79b568b4b37570b2636eb16b57b073af4b71ae1c5150271bad546f53acab6a2faa72a92062a8241ea761a623a54e4d26a44f4c1f52a369a2a117a09f9e9d219c9b1d9a6c22999897585625559695309418939291908f8e8d8c8b8a8959608887868584838281, 0x3435312e2db43218b322211917b22c3330b127231b0126b0af1206ae022a20141009ad2928ac2b2fabaa03a91ca8a725240e081f15a6a5a40ba3a20d0ca11d0f1104a09f9e9d9c9b9a9998079713961a16951e9493920a91908f8e8d8c8b8a8988058786858483008281, 0x4030a8605858409070608838281, 0x17120c139c209b1a9a100a14991f11980f06970b09961e1b04950e9493920d91191d90158f1c8e078d8c088b8a05890388870286850184838281, 0x2010384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 15).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P15

namespace W402.LongestPath.Fixed.P16

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 6 (branch 3 (branch 1 0xd4750836a1d691d14afe9a8a9fc3d459f352a9eaab4571935837b05abe4e423795c36c5d6c8b97417aec14c42e2d2b2a704982d9985aed33cd7dea9a709f25aeac43a87d529877b3daeb5794a6c2c513ee61cd2bd430f8bf22bea52f7ecf6929f8e5c29f2587d77bb7f73e0987d6787d1f250f8574cd3a0a1752a545ad599ea566f7bf7c45d6e79afb6296f7a7c95dabf42c43ea14a7bf57949d61a6af93eb6fea53a5527ee7d654e7e0bdefbf774dcfa27b9cf517387ee77f6f255068fa29b9f3bec8a79e84afbf731b1f3805bfe69e859ef347bcb97723bd0afba265caa385fe0baf9494392ebeca955f55bed4a55255a779bed3cefbe4fea39d152cbfca8aad4a55255a77da79f93229f6ff4a34e15baa0ff2b2a2b240d057fced1fadbe428ce9db3efb72e8beff7ce1ccaafdbe722c0e8d97456cd4ffbe515df80b06f9fcbbdff6c477c7df6e5f7fbe7304efe7a9cde9ffbe55797f95970d4da0f5abfcbcba4fdb05d8a3f69dba979805a2f0d8fcc8aaa59a5a2754bdcfd549e7fa5564641c6946f9a6f9ff65ffef9fbedf7d61cdd56cfe685c217553764b8be46d0ad9a3593db480408b3f5d515068d83a36d96cf519fae3e68e8dbdeb42332ace746de465c5cedbffdb9fef7b9e9b107f7b9c8a57a15b2a8af87c8b31b4e7fc053487a1553c9ccffcf42f2737a1667f9e859efe3e68f4fc973e1e856c52bce9827786aa (branch 2 0x8554cfff3d533dfcf79b43bde4bf6ef42aa5f4850fad4ff46f3feadd35f73c9adfe2fbea96256850869a976afd52fbee73faadf7d65b92b757eeacd2befb4d3bed3f516ecefb4fd6facd95f0aea5ab4162eb54b8b5af32c4b0def1f88bb4cf35f7aa69d61f25aeaec0ea1f0a96f1af295acb9357d6f91534ab4ae4fd47bb6dcfdefacf1eea43feadd167a3d6fa0a33a768b6155c1f45beb3b67fb1a3ec8b438debeabea331be387bbe9acfedf73df077a6ee59b3ff5efb6cd15afad77f4befd7bfdf986fe95a50bf306bb1b97e955a8aa096a9709db68ded42df676df22fd873eb69f35caa5ba5c276fb3bdf212340f87fdf237cfe56df0fdefe336e30e7bfdbffbe5feefe97d86f5b46e77cebe9b5affdd8e8a7f2ffa53f8fedf47bbda6554d3553cd370f8277eb3cdc2766576bfcf37f707abd391f56cd810bf33be2d75fe1d3de06f7e7da4d279dfeeffd16bc8f97fbbfb4efc7e40c6d3ff8f8ff8edfd3bf667800ff753bf2b9beeeb9ffb45fffb7a2f4eceff5d83eb025a4efb225a4022dfbbe89728377d121316c99c20bd10ba4f84ed168bf09c7c148ad56d259521921d3b4965a1b3aadf3abed27a46c06bcb0a5b8065490f8b42479442a10a129ab43a44a452743702a5486765a1bdc3c1c9bfc6fe2ffd27b7c1c9c1f7faf28aa42a4427c0b95e19fa591b1fbe1476d0371a60ac8cc50bbec79de8058727bca754c84 0xb25f06d8052d59f7bfa153a5084d5a0b2de09109129f23ab50f9d0597df7b83fbffed83eb74e43ef8060ffb85997dc44a44ab782442452743d219dfaa3b2fb86e179f5f608c489c1c33bc1115608faf9c82f9feedf3be55246704bbfe2668f9ee35728e451f2449219123824a0485c5f932ecc6a14d9d936b5224c3ff296ff2e1cc5f3eb948f38d291ce424bec27a5c9ec2044627db36adefe5d98d5129c0446d238f9c9872dfe5cfbbd2385edc987d85772fdcedece9413e7b7b365737278b6d32ae2915dc92db0dbd6b6c87c36f5add5748f6b056921f6713d6f38866f4772e90611fe24d7e64db734c9adcdbb344f49a18e76e75d87a91e718ff27e5295dafe7566f95af76175e59cc249fde90886de0caa43a51013b22ad674aed7fc1898eef48e4b4748ffd27b7ff85f498231d12f9d209af47e4b21dd1a465d7f61dc328f0751e57c364243243a7e52c50d9d8f484638be91e44a1e8e157974d879064d18af4486ff44bf21a22c1552fd2193f29ca6ff646750e43e8f2edd906deab4ab3477b37ff76724303449e5490d4f9b829beb4641e83e0fbdfcc06c7dbc8c03480249e4ea3ce86bfff01cf41f07c6024ca79d0c48739e31f486720ae7bf6cec3ee04fe7cdc575cff73c99a400849f9e410b91f13bd5febbd255cc6d238f9c95e1fee5ffcb873ebee91f3dfcf4a6efb39db8c3eac05db9f7a8afd782029e8da891)) (branch 4 0xdb667de4654bfd5ea7a10dfe64bf7ccfd5526c926bc97e2127988cbd34ec9cfbc55918eaee91fd33ebd1b570ada79faa91d87be7c5048ef864b667c3d0553077eff9f91e9e7a0aa66f98be7bfecdefcf25a48bcea74f46d54868ef13947ff32a307fcecda3de6473fffe61032ad322dcc279f8bb3be3657e2958690e59d87c167a7bf87ebac24e7c1664e0f7b4a7e0b3d27ef63c167a57b57ab67e2cfd3fab665dfcd2e67e0f6fba96119971f3e6feac5af46d59b4dead9ff9d379f111e72af0f4154198ce74bffcfee39e9b63fb8e7a63c7efc08ccf9cf1f37a0cd2c5ef346d57e57d49ea57a79f22561afdf1dcbda7c6caf36abf72fd873f7c4d7bcd1bf1ed319f78f3f73efaf74681ef347c79fb9fe47bcd1f1e67c3de730ebe95ef346fdebd9fbe3d5d3de68faf665c3bf6748f79a39b4e7c727a47bce7bec49eadef0f69bd78faf79a36a52af53e7ee6a4ba7bce7ee77dfcf6d7ab76b6f5ef346fd9fb9f7dfc35579bf7af67a6ba895271e88d5de7dc33f72d6505b957303fa56babbcd1a42fd4bdabebd6910bfcd2e14783b23474ecef5fede79cc5874797fc8721792af4b4d1ae92e7511fa7c1ae62e0f513afeecad7e684117c28f279af7c32e9e7235ce8f3be192d45f352a17bdd1b6ce81f5b655cd712f5e8e77ff8f77b4fc0b79dbeab7660cb782c91dd07037ecedf7ce32af563473bffc7bbda7e05bceadd982c (branch 5 0x16f0522472e9c643f67561f357ed174fa77c84aa72f7ba70cedfffececcb7829223e98cd499d1dcd9a5debb9b97a0556032f0bc7fe0f1f3ccf6f95597d970e17cbdcdfce2c5cbc17dfcf39bfb62ff4ef3f4aeeee8ee6d371003e914e1e8067ae6b016bb7bc7927caeb7d3bd039fdf4e3fa7efb0d7467ef3f82e1d44991bcae82cf6bdbc90a17b9afb0eb0184d0584b540ea3997242277fda4cea3be757eef97d7365a800170fc17ff66eacea3be7fef84250107d7379c80972dbfff07ffd9ba8bf81787fdf5ca29ef83d46e59b3dff7cd7c8c97f9f1d3767fe5fc1ff7c1fe980f6cffdea8bb24dcde1fb70ec7d630580fedf1b379ef3ce6f0ec9c83fda5ee6f0ec9f16d5353bfdbcf64f8864ab9a034058f078390f3cea3be757e95cdace732e9c601f6751fdb83fdc0176bcfe90a5379eeee47aa8aac5331ab829a57ee57aa8b39cfaec937bc9c937d3cf7551dcb87512640bb5e7b17a6f3dddcb4de7e5562e5e04beb962f2b39cf7d3cf77d38fff3c9bcf7772d3f6c5fe9de77d3cf727a57bce7f6dbecd35579aa5f76aca3795d4217356eb601660b72025c11e746d84d7fb17d893cc2e7fbfe7156fdad8059873a3f49ff3c8b5d6c02ceb3fb4f3a3fad2a1736430ce8aec1579ebb582201879cb82fceaf0e76579eb888b7326479eb90a1cc8aaf3d72009657677cd5fc11540df5d0099da4eb86f684b529988bcf4601565 0xbd7ac479d94285f3a1a4ae437d90346750ff19f44993625445c86fc834e61413b711716afcfe6e4d39e7a3a8bb67fcf75fc97766e2e0d2e41003eff9e7a27433ea3e408fbfe5f3ae4a5117b44f42f594117b44f40d46a174f72f9d5d2579e857fc67dfb2640a8476571ae7d4648e4f955f3c8def1fe7b53d215de5a49e89e910509e6d5da27a2f3b545fa82a946d4d85fddaca97677db15eddb6f8a9a7475090d4ad48ea88fead3e96f642fd73db362fa5f4a464d3c97ff8450f64f2273e2dec2f9608b17b7847fbff0b74c45f766b16efe3ef6f0888164752c5bd9dc0b2ded24223a9602c4e3132f533a71c83359b06cb13c9cb4e6ca6e152cd83a9994ece36664f0d4ce9bf639074bbb53cd5803e599b604e293269761e1665dfe40e42afab9bf055406a66a5860955a99a9c5531543533a7c87a78e537a99a95809994daa674faaf78f48a86392cea66a53a99d3efbcbad51a52a5e68cbf0ddb1c83359b06fa6e439b29d2cd83b9994f0e366678c3c5ddacf1c83b5de29fead009accdbf8b33c25882e5997039e6beaaa03c39b7783e485e1cdb57e01543c376f7de2f1ca63c2acb109995e1bb7aaf2ef4b4bc7258f0ab27c376f4fcad2e31588747b0f63547e8ecc4b927cedac463f06cfb1ac6166cf6a174e8f23f5fe0e8f6ecc3a3dfccd2f46febb6be7fd76d6c108c05f6242ba83b8dbce376d924761ed4af90cb770))) (branch 9 (branch 7 0x402aec49be0f7e7edb236f4bb559e0e9c778845a7bfc5fdb40913e82e94164fa0a921b0264f9db2f3c3b26825437c596c8c729e5566656ab65be31c9789d56c8be23378881c44a19942265d5973e8e27adb09f4b085e36394bb2284e99957054380108d55bc2db8e4ae9894dc0385b43db6322b838f2244811284c9728687c7284cccade143e392213bc236e239c5fec8cacc62895cfe224f4695e79a04e31fe72246336c3e6fb294c8b9245655663e82654a7d5983d414efd2a5c746905ae476c9ebe9f90b51dbabec00ec1eba971c67f4bddf584bc44a35222fa50e93b4b491f813e97bea83a2142b7f2936ff1c9189dbd65bf9183e9bb70ab8b927812b3e42e28c8bf958d0fc8dd9d234af7036928ee778c4fdb8fc31a420beda3c3646f5955f7e4c48dae4de1f6c9e2d3bab29db1825ec1fbf9c9ea4bbf6d905ae46566cb64bd9424f60b4063edffe27b830077d485e9caba70df2330f287493d25944651e0249ba70fd393b4d1bfafdc75df714e31d1634c18edb8ce4f618c2d722bff87db6476c825c75547b4f02ac99050e7c8ccffb6c415d22fb7f342d9595902816a1f700fbb5d3a480a841fc1ea39ed740a71fc761f10f498c956e3c88dda5bf5f6d3a857affd4f312e0418abeda79591aab1829bfae3efcfe0f18ec7624de3b749a571f7ebeda7f4b1801d8926ede1edb69f92e68f9ed3f6d93b593535ce3f8ec3 (branch 8 0xded86fd7dbf978537bedfcbc00f4ae3fbdb0dfafe5e1d890b5f8f4abf5f699d8275d4d2a4df5c8749376d6d3a4d554beb090d636aeb371ec486adb330bec486b3a81961adefd29d561738232dd9dc4450ccca0a726508e2213676599a009de1191e73822760b50ccca76726505e221367334013b2c653b73b0770467d18b3ce7708c9b9c112366af11094716fa099cbd26ddd5c1da6e2235113f83e9912bcaed9dff9851f2bf1195f8fe8dbe9cec7003d1c1221892220791113f86b32156408cbc6df4c9f003d1e4dc7cafddae1321595e3bff6fa73b1c00f4e5791caad28f38ad66692bedf975285f6ffc445de37f45afdc4af9057a83b17a9d7a11f8e5f3a17d34adfcf26fb294d20a9cee25f1b0ce4bc63b22031e74af8cf1901cfd58067acbd34714649679eb770c23b6c8688b4de2efb298d288b9c2b6b1dc5a92a77146028c2e70adac4c2c4234f8cc5e73854ee28c8cf39c2b1bb4893b122ba6ddc89dc51824aac0dadc855a30539d91579e986b18cc5e79e9a376646439074a513941a5a9facb3a4d2dabb5af09f81bb6faab178d934f50975ab6b65aef6f37cc6a333e19db879a0cc7cc1fb03ed17e15acde8c36369b9638d218b304c27994e369bc599242d32dc1859de33cf1d8b50ed5d5d56a98b598acebb8eb0e130e38ce1a5d812b32e4263cd7de364e2d24357c75638b4378fa78e530b6de336d5954ccadb6 0xf19edf13e93471d0e1c6bbe5cb8ec3fefd9ed267fed26784b707747873ec762d42d6628ea7015ae1a482ccb9798f35f5671692fab9e2d0fa4e394ee8fff9613332b478734f71f2cd9e3a1c38ddac9a300fff6d77ff602ced95bcfb1cab6778e3a1c38dbbba71f2b79e2d0ff31ee7f3aac628b3671f1a4d3edf3dc2cff9d54ecc1de184fb749bcd9ef1e728ced3647b387bbb0c58fdbd077a3fe804098dcc90a3a0c86d8dbce37e5ec6e56c6ee90c07e6e146cc6f967da48f0c27a69f9e8746ce1c6edd27624df07e7a85279e18fce4e1db647a3670f01cf2ccf996ed347f1be6960558bf8cc9f656c244d2d0d2ac728a1cce6656f90974aad2f1d0e1c6ef04275e335c90ca1be77d3fea1ef83326f9f99f4d9e1a30e3cb9366e63c5a1c728d4ccadf2c743871b734bcb9bfb2863337b67d2ed232ca96317cf2e6f87b78cf7c9593a54b8e8cb9c71cee38bdf4e0069e17b69ff2ed53372e57f8d814874402d3bb030affc7e7b06f3bec936c20b45a774ea441b5f56d2aad5afdaf31d0e1c63b4a7439bfb3ceff185d3f3e99f9dfed28099bbf871f8e34ecbcb85bd9dfa7deeeee55b3c743871a579e6d8ae3a1c38cf279c6fef9b80d8fb776bcb8f971738b4332dfe5ebd2cc391c6fbcff8d2f5e956946b8bebdf6f30c8ddba428de797978d22202e3e5d61367fcbcdc25635465e61027c43fa1e5f9881d961c6efff6f30ffbcd)) (branch 11 (branch 10 0xe7310fe58ddba409f60f71f36cb7b9e182d7972de76cb386f660b5d82c43b71f8ed2c9ee26c397ce1fc6bf67b06e9126d3c38719be346cb440fe679ee7f220ccacf4896823d2b3cf1756deb5e63a1c38c05737495c78d91b5cd1e1f4b88fdeef1b6f6e91dc7cdb39e18de6d85e17becf60dd37b49b50d415f686d531f2fd7fbc848b3d036024fe02b0911986346cd5aec2367a7211f8e1fd6568cc17a31d1a848e56320b0ff679dcf4d3fd9e773feb940bde5aef2ba27bca31d89af4c181dbf79463f1f31fb71a6b2c3cbf5aef1b9d919a191033dafcbfdc3e6d83e6d98e5ae95d9d955705a9978c9992c6ab5cee7e9fa5c7438719c7cdb31dcb561e9d856ba4d2bb2c30b801b56cf6cfb5afa2bf760be198d09c96cc38c5c24ae73134657fff6c7a1f66fdf07a330fb49905af461f66bd1764dc4b95fef1dbe1f6c937d389730f4e7ec330f761b5ef1bb979273642cfb5ec9bb9dbf5eaceb6d4a77196f79eea9e97bcb5fede27b73b5f6247b75187ad75241f7d75482c2fcdf44b11e7ad0d78edf0cdcf4b31981d1e7e7ae897c76f87cc91c6af1b7d61712e5fefd30cdce5463308a3ce25cc3470c3de52647e6fa25c3d60e9583bbd74ff7cbe97bf4afe70783ae3a32a716dfa66870e319936e87ccb78eb90f79e7787dac926dd7f7d75336fb89de1aee957144e1c580716fdf838cc38dd5ef49fd31fdca12e77fb9871badd 0x139e49a9dc79c4b33614225cf6df97a7f7bb59257fc1b0ffc9bd6bfbc74866ebbfbfb6e9bf7dafdf9df5bcb3badc217a6e25cebe5dbb12d7c6febc6d2a45bcebf8c734bde5224abccdac6d941dde1bf7cc2957d52fbe0ee29871b0cea98cc7dac8f7c75b84469522af7c1dc530e3619efc36b757c81dde05f3b7516bebabef89ef3d63f5461b55e355f5b6afb7a1ea15916db0023f60274fe36054ffe3dbce41cf60fda3fd0b60d8da732fcc557dbf9eff178c21aaceae3a22221c6b9702e3f1c5e78c3fd1af8bd99ec23110e34d8fe1f7cc9b5be64dad7f462e221c6e8b2495f0c443e9e2bbf9f0c43e2e18876e3f1db7e290ff46ccf6115f8b871bbf9082b37690f876fd4a1fe8871a579e6821c617cf864afbf618887d01fb3cfe88ddba4dfcef87a36471fafced90d07ce3f1ce6f55b0c974e9591be467c07f129473eebfc861c609cdce2d748e75b0b5d9c4436416c44438c76f412746173626bde1d6c2d710eb616be76464c7cd06396c556ff8615c1610b6aa1172ed90bf37f7ef35778c2d7395664777246d39bf898a021ed9845c21da6e2604b1af4121dae2604be27058dd185fa0ce299cb87d53200dff75020d93713025cf67a3cdc2b93712f9ee0edf39ca5fc320152422eb3a02348845d7b7fea1a6171db62e4bd93d31135d8888ea58d7c23d16d8311e3b69cf84752c205fb7999c4cfe6020e221c6b15a2d97) (branch 12 0x1df17a20d1658d93d989c51db68f0e3da271fae4409e24e7bf9cc1c4438dd164e7642be0e3f1834727b498123c08e311bb6c9b8e0e5e1e6cdf1ba627183ff624409b29271b11105fccd82ce2e370621d81d744bca39e59cc61c690b87e3dc3a370e7b81f0cc703ca37afae2fd8b98ca32fb7cba83aeb4f18838dd208765717b18838dcf0f7e7b60119b8b0fb7d03baf8c46d8ff9f6e313e7dbd78dcf6405dda45697ee3f178c2d35b189c1c474921fabad8c4e0e2237072402a9b8100b76ae9c13b9e30dffc889306d49af916fe835c1bda5d76de4dfd37a624c4c74a9fe66e70d5e1ab2633d56c1f529d7df8bfd7d925b70714aac57e04fef0dff0535758aea29c750c17bde9adbd3c762f1ea139cfa2db11af334ceedf4655aa341debe3de3b8f76e3ed1087ddf1f76abede664cc0476221c6a762bbbf76bdeed7fee3d56fbaa833a3b3f74177547bcb8f56f6221c6e3b274593b593766185bdabbbae9c6e98c46d9a6fef7bb4d8c28683def7437b6c92430fdd70e370e870c4e202aec48a66c48bdd04dc64c87fbddad442dead38ec4469ae6c4de922d740677e66b1d888dd89360cae5c63c148926f4587e8db39ed8d373906161e83a7e92dec6eed912d9ef56f569ad88ec4439b134e6f49af7b1d888dd8939e16154dceb7ab62235366f7ab7ab4d6c2d7110e69fd5ef56f56c2d7110dbfbdc5c375bd5ae2218026e0a02 (0xb02f0b02ddab279cfa789cf75b975d65bb96c9363933df9e8afb2391b248ef2fa1ac5c1672c6f7d99148575b43876c5777adea6bdea77b14ef44c097f5e5c49e66e7e3cb6493eb06745e7e7b6746d8be84674c83195366baf6d9aaec6eed9391e76bb9a00ed3b15dde9ce5f5d7b5f6aa762bbaac4f76a1788bded1531eed57d8c2e063b0e353b1768c57bda26f55bc260ad181871b8ec9dac92330db5bfa2b46049d3dec6edd276d90587e36c5a3030f87240abb1226f456f6063b0f8810cd89a2d9d18cf456f5ef569c0c7618520780ae0a36ac9cb9f4e72708d05de8d933d57a3dbe4edb9bded1e36c86962d9d8a77b03110de0631826418def60621ebb14e3b0f50d90bd3bda31740c760e35429d771edd7bda31740c6eff64e764ed64161bbbd8ba05e2e7a746063a1fa0500a8220a36a79d09f4ee748bc86cebb9e2e7b14e060f50a957b14e011740c760e2235b2f6c5771562f62011740c1c6eb6c9ddb2745939d93b590390e01782f81603f76a19e89f4ee789fb385a84c9bd762131740c760e221daa8ded3b15dcf5d88ba060e20140a70f83cc3d05b02c161eb84c0c76221bc05098040c760e22180 <<< 664)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x74656db358757077b2646873b14bb0afaeadac714c1e4fab6a63511c6f6e1baa7254211d25a9a822625269a7a62653a5205523a44e611f504d2827a3a26ca1a0599f9e9d9c56579b9a992498979695309493921891908f8e8d178c8b608a5a898887868584838281, 0x393f3dbe323b363c052a20382d16bd1b342fbc22173e35013a37bb331cbab91a2926b82bb730b6b52e24211db4b31e13b2b131282725b01807af06aead0d0c0bac11ab0a23aaa9a81f10a7150fa62ca5a404a3a212a1a09f9e9d199c9b9a089998979614959493929103908f098e0e8d8c008b8a02898887868584838281, 0x504850a0984068308828107, 0x16109d239c13099b150c21200f149a0e990604981b0b9711961e1c0a951f1a9493921d91900d8f8e8d078c05088b8a19890288878603858401838281, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 16).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P16

namespace W402.LongestPath.Fixed.P17

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 8 (branch 4 (branch 2 (branch 1 0x43d0e825438a414baa5d1343754e4f6d472b25d54cfdaa938ea05aed93a90ab4573acdad410f169284ea5bd5dc262ae17c13af39e7d136bded4ceb0416f04d3f07fcda8709bb6abc43deffafc9fb685d4dd4fdfd6f89613fe97ecf83fd664b052ea9b44f0dd5413db5325d554fdab938ea2dae853aa0af4593addae400f96c942f509eb0e6455d6f8276273cfb06d8b9299d64809e41a7f67dbb52eb376d5f813bdff0ff3e9d5ba9faafbfdbf82ac7fd7e17ecfc3226b14ff74f3c31c1d671b52531cf142b7dc9d271e56d46d774e1ed3862f1ff58a739ff5593230a7a926d39b994852e9b66d56d5f7bdb2add57d59dd86da7b0db3e17d6814d8e155a76af6b3bdedbd59d5bdd24f42fadfb6298386793070cf34c1ecf0cc1c33855342ae18159f3a7738f16ab0598756861dfbe589f8e78a13fd6254a3855a59968735ddca5bd26e757f587756ad3d26e7c4e5565702dc3997874ed86d8f7bd12c1d63d65dd4cf44fb7f045b1cfc789841d58e8cb38a0f60a9cd30609f27138639fa3e1addd3f7581fed918236ccd9741ee267fd8b60db3b3931c13c3b1cfc71388656b6cad57a0c1484d3c4ce6938a82717fad614e8dadb2b77fe7135b06d61f1c9d8dadb0f16c9c92613836b6c3fece050ec6d6d878b02ab5b655cff87d261c53c164dcf82eb814bbc9a5b70ee056adbef5d8675c17f21d184ecb6cf8d92bc3a5069c8544 0xfad78bc55e1d19c4f8276c73cfa76db2085d34ceb7410a04f8769b0fcded92085c46edafb0f8576821dec3f5fe2d13abd043d6761eec3f6fceab9ec3fcfa7f13dd14baa7d1743755e4f6d84975653f6ce4e3a8beba9cec833d1a4ed76d9009c54942f50df5bf0e8abaff04ee0e79f5edb873699d7280df1ed3f6fc5db075dbb6cfc09deffcf9df02afd5dd5fdfd5f7a887fc3f4fedfe489e0a7373cf0c83acf046689b12e8302f56dd874607a256f21934302f4f4413a78178dcdf99168308fddc3ff03213accd181a38f1a4d746da69bdb7db8ef7aaa6ebdd71d73dd00f554dfc5fbd034b1c5ae9db7db8ef7af75c75cf7403d37f17ef06b05c70373e749c782d143849cd1616e1dfbe28f40a292d1191bf452b1c9adb9d5d49bde816ff5cf5df745b7ed33d16dff81c5d66f03991d7452b1c9bdbbd3b79b7bdef69d45d7bd7dddbf433dbffd9f44b3ab1c5e24f77a8baf7afbba19eecfa2826273071c1f3a2e279060baf47a7a883d829c7dcc1d6b4f93c93060a70f937fd2692dd9ba7ef70dbbafcffba17e8e38bdec0062d4007bbb129e3f1448080145ef60c337c9677bbf42742f777a7cff193d8e3f70ee9e0c1edc0383d3cfee609e2088e3937556e242f7173fc5fc4a7d6c1c755a4ff1405aaf7f949f1c54a7f164d931c1c678632838ce4e0e3b71ff1218e0e338dbe7f8a9d1abd55ba8dbfcef9ee0cb60d5f7386d5) (branch 3 0x7f7f961f1c9d8d5ea8e1bd51e2d93924c1abd55b8ff54383556e3fd536c4fcd91607557aaa31c4eb6c33a31dc5deb56830bb717926fd64fac5fa33ee601a1a9eb94e102c812bdf7227b0db91110f92fd64ba787b4dbab2dabdbf3ef595bbafd044407ba22c4a7bbb129eba3da76253d597d6fdded5a28bfc952e9d80d88ef7b75d744744f75c7b77e27f48d8324dc31745b924831f2e248c83a76bb6ffbdeddd7fd01dd887fe7ee8977e0e6fff60dcf6e9233c271b9ba7f67fab8ffc4f061bbbc0e48ae4527f0dd36ed80d88ef7bae88e89eeb8f6efc4fe93c186c334fbb909e07f06401c883293f902c52a611a4f7226113a762b62cfbd2f45a0d7465d7775629ec4baaefc7f2c822c7113ebea7aecc48c20e22bd7d4f6388558e3c22cf4bcd492d18e0e33c8211845b30cdc2e19e96c547060161ecf4a9ec71c3b1c45fa1b30edc1f0cf4b76c42d1563bb1fa1e890d0110fbfca7ac290470719dd177dee3827e6a4c157ef545ee3d448bdb1c67cc458e3f5f440fc4438c66ef53a7470d1e4b4bbfbc149ed2e64427a8be5a41e0efa09634a78be73e09f858b03dc246124d29e90a63e5cf6279c58e24bd1392c5a92c5b92f721473fce6562fa98b6fd3e3e91dbecbef8dc23ec26fa4906f9ed987aaf22667b98efaca914cf7198d67cca647dae3f7af5fece336f4c54abeea9403742533dda75f518f4c52369d4abefd9ed4a 0x228bb9984daf4ec3201b65e8ddef46a67a5fa6bba35a03da746fa5f328e381df27a0e64a975c1fd7b946ad906e2dc91727b8a4cf1e95c9d6c452a3abb82c1fa3309b5e9b4e8db0db2fdef69d33d2fd35dd1ad01ed3a37d2f99cf1c9ef93d0cde5bfaf72b7d84896c1cdd9e73767c7b4dcfde5dcdb92ced190231694a5305dc19cfeb0e36b1a761b65fbde8cf4b97a67a97a5fba64f46a7dcfd819c6b037d2fd2912c016989836501619fec6a59863d813573cfd153d051602b21771fafae7c7a6512f438cfeff709f94a4d2c960e26bd1b4ec5e4f5dfa3987dcc777e271fc403939491cdebfe9ee9feea13da0b46c4afff4280058c473939531edc7eefede1bf4ff5103bace7afed0a28a3e85139ede03d89fecf50c47ec6d02b8f2468ff46b408cb1c6780d0c20d7f1ff724f9fd8406ebf3a7b1c7ef92efc4314bce3834c9d1fc82788fa325c7eb22203eaafd2220ba22167b3d67b796868a204192c088213dbc737df678325f55a13a3b17a769bd5ab9bac113a32c71e93fbfb281a9f8cf26c6989896f8f1f09e98ce60e39b8e9d19bbfb52f29e7c8faa1dd2fbc1486e63b54399209e8f76d31c25edefb3c13a3b0b359f8862c0b63fcf6712eb713509d2e7b19baa13a32c0da84e31fe761b51c88e1aaa5f6437c8a858893ed10293d6a883f66ee733dc0885b3f4567cfe3377fcb796867f96b0a62de2346ab3441d0221ed)) (branch 6 (branch 5 0xfeab79d444ea22f7fca8fd47a7b79f4799e3def7c9e0d567dbb9d7972743547779c896c8d552c4094f4e56bf0adfea75b95ea20f510fbfe3e72b51f3fcb6f5cad7fbc89741bb291ac0ff22fa2e827b0d4bdf1f3fb6ce8d5b7429bc83554b9f23edfeacf4354746471eb90b99169d3ae3f24141b75a4986e5729311cae56a37ba39ff4aa574b06b1b75a4988e572bc17b3fe95d6623dbc036bad01d1f95e0d71d3d8dded147bdfb5e72c6c674638274c1a34b1fecf91f47fa3f4b7eecf05684e8ededb670d29f4583554b76e62b2755ebe614db390f9efb31fe5fedb1fba376bb093ce07ba78ffdbae0c1ece8c83071d6fe09d6a3554bdfd472743554bd9e19fc00d8a72641a80f0fee1b14e34a7868d552ddaea67efea75339fe5fed8300aaaa5eceb48065552f675a32c271aaa53c3836eb4adeabf1ff13e90db8e24ec6dd695bd3fe2672c25b71e0fd8005b8e35c70feaa96edb6ab04921b6fa73f69511da7ea7b396454d12272dece6dc85e3091fb4990f35f1b0e2e36e4a1dc61fa7f3ab0eb61b5aaa5bb6a5bfd97df7e87ee8d2bb3c9edebadbb9ff7a8e393df2cae0dac3c7834f05f789c1b5a53f165b4e1df786edb62346d6edae995f43c7fd7f655b3c745df43a0a6d4ffa8576a75b06d61e3feb16c2db5a80ffac3836b769f8493a77afbceb5ee56a36b55b9c9c7bfdf23a0b6d694e18dad29e2c26c9b268dad5529 0xff5f9438b5bb4e1d5ad29ff5871c2ef86d4ffac590d1b5a5bb4ffafcb9e0dadda78241b53bbdac49a1b53feb151b5aaa5ac0ffafd82caa0dad61f427fd51d0dad2d61f427ce3c36b587d09c9d3b6d9cf7f587837a0c2d7fb9ff5958d358a423199c1c39badc7a077b97fbb4cf5eb7c9d0cce0f3d7d9ebd34e04e419a79e7c9d1cfa0edc99f1b8e7d1583a79e0d09e67188c5275afbd5df66f607db88bba19edfb4c9d0a4eb5ebecf6fa720a5d69d1d7076e4cf8de0d09e67409e39bbdbf5f741776f4f69f80f58efd77d7ddd0ce84d389de1cdf63d0c4e9f0e7cb7e0e538bfe6761231cfa77ddd0ce9d1cfa0e83427c5f691a69304d34af73fc1a3dbde1a86bc79b09e1d0d34ae59e69c04c8f4ad1507ca384f325da46bc9826bcaf73fc223dbde3d0d78b64613c3a1af2b967264789595507ca384fa66d43a1d6799e874002ae9c4fe656fc7a0213ec1e31c8129aa1e818f46a94dc35eb4b44a7b4b58e44b3041973da54683fc72259820cb9ed2a34d08dbfa253da4b7e31ce731c98c9b9bad4de07341a251a6a86792bdd9b4cd6869a3f42631c9a6aefbf835370d7aefbf878726efb8e4efcde60c01a6aee7f1bad38b71bb9fc6f0dc63934d1e6e1af1f89491318e49e6e13c55db9b438279b58c9d0e460edbd49e18030c93cdc4e9db7a986013cd1a286509e5616be9c6b1483621d2130d48569acb63363c8383642a5507) (branch 7 0x983a3fba80f52acbc45ac24a3938863d4a09f0470c83938863d4806c700717e9dfdcea3f99ac93a359432f8945a7b17f5c4a5186e818fe66a524830d3a746d90cb8b4eb2feaa771c692bc7ec30cc1ead5214b37cc7f3327f8c2ad3d5a095afb14b6c873960fbfe43878b9c9d9fb1f4a748cd387dff7b95e0c6679d6a3d9e1d0eb3cd38209c1c831af084f938ab42ceb62ba3bfa9ad20ea7f32eb39d27a87d45781de26b0efc831ae26a985781de77af587715e0de0ff15e0779dec337df99e2bc0ef3bd7b7e556e701b56ff15e0779debdbc12b90faad45de6a9bef81e6d13a75ee5ab59f3d6a35e8fa7274e2d8762ae166d36b1ae9ca9aaabdaaa231c8af15bc5925fd9ead49a223476afcc1d5bdd24f56e409e866fecc24d170e2ad25bd9ead499a08387157b5be60eafee887ab5260561231c8b70fb3d2755ba4722fc59704497f88cf53a2702f747d2fecf4446013fae913e9821d178e49de02795952e8ce78af54da2bd55ed26fe2bab8d5c9eaa8b40e575ae7d68457aabc3c1f8dcf5a2bdb4678fa6ee2bbf67a2f9af2a8c49e385bf67a2ccdc0b70e2e5c0b0cf67a03d54e073fde85681f7389dfdc4a703345c2b8be82f8a908af5633b80e74fbd6c05c54d176b5d8eda4f1b55eaae9b7d5cf871e8b40f51b5c2dcf45e40bc1ad704b4229373d160fc6f75a2b8bcff7455dd5b9e8af5cd918070b73d173fc4f75a7f5a 0xe664ae6ec2b2b5bb69aa11149b8af55d3d55787a7cf3f94e85ed522ba785bf84c8539e7a2a31070b79e7a2bd6eacf5cd9ebf7a3470e79ec0b513931268b857aae9bd57cfe5374ec05c0b89cf5f2d66809e15eaba6f5003f94ed56ff71ed0bee713eae25fa92a83b8af5d571ee23466fa3ad56fc6f75a288aeec6d57aae9cfe1af74574e79dd3cd96a36a7efd46d574e6c8fabb67afb3bcf96a3b9e56f6da1db293570a69b5d35cd9fcd65dbaef61aaa6a5494ea359b96c43a1c91c32bce9d6534ad62b4cd16f8e2dfaba1b133a49a79fbe5fa5aa2be8d3c7d5b217f6e38af1f573e7ede65f9be5366ba015f472f6b34eb36f101dc03c70d94b43fe06a6c9df785ce79ffca1ed73da99d6682de669f93f7bf715f6b3c1de7eff57f67d7b695fab3c59dfe1f81fcb6b72d3a386579d4acb295ad745de38b7eb386c4d2926de7ef97e969c57d1b78fab842fedcf0ef1f579e7edf65f9bf503d77615f478e4b34eb76f903dcd9e3870a1201f2e5039dff851cf3febdbb6cdc94ceb4404f17d3fcf81fdcafb5be1ef3f7f9df0feaa495fab7c5bdfecfecfaf496f0a98314dbf3fce6b07ce5c9d644b451ddb5b92b0829cf37e7fafb6e9c785f9fe7349e8739a9fbc120b791741cedb139bb63fdd939b5736df963f2e8641b6ab9e6ddfef5133839db65cd2df98fcba4906daddfef49ac836cabeff278b85b6c6efcb92682a9b2be2dc))) (branch 12 (branch 10 (branch 9 0x7609e7863a69d5e2bedcf9fbd3a8057eb9af774eaf501b8aa6d9b9c25d25e33f6f83f20006403202901c8175fa2ff4e9d0802eea6fa45b95f60cc310ff3f61c08e1dc0143fc49bd3a81f1aee57e83f30f63c3b80297737a7503e1dddbe78381b42f3495f6fbcfde9d432bf5f774ea1b793625d6f0d1552fc5dedb97b1c0d973b7fdcafd6ddd39b93b12fc5c4edb96da1381f0cefc4b0721f7cec188e139ddddbc545570c6dcdf389a7ff81bf1b57b2f11cc14b6ca3627f0906a35f7b64235eeb647002ee7c4d46e7c5b951babf1540e1e88262c2f61e1a21b7211d34fd48afb0be7ef77a7cafd0bddde9f6fc5657901a25f8badcbdb87bfc3b12fc5c46e8cc16f8311cce244f91554aafda51db70165a3c9705c10e0c6fcddf8d8b7c185e2385e41b4e8aaa3d43dc65a3c970428ce7cff2b7e06fc5f03e4ba8d8b33c869773c838bb144220c65aa9627b04f3c13cd1159ee8671d9f6be1dd9e3ff17239db7deeb8eeba9cdc3612c4f23d1f3658aecf9f6623c767d9f6b2de74fe8902f7b195fa2bcc3d8f36723bb2c6de0a2a9e162b9f665bb95faf3bb1dd8df062d207982353db7d7152705315c8f723d68e76df3d8962978ff5edbc1fb00aedba7b147b59789d1f5d71fe8fd4182dc9e46e7983b05e14bb9e222d4f6062addf31bb595f4cff176a3854ddbff72bcf3e0f736ff75379c7692fdcdd5cbfddfdcbd683cb20a356 0xccf20f2770546c199e2d9dd1eb06e06aafaad8b49bdbaef76923b2ba5cde71e6fcb9fce9cb0cc14ba8d8311b06678ae9760fe7c046e78dfae46aadd77bb77fa5f7838b75deed2fdbfdd9ca5a76b7e0eb51aab76eddf975de1a355776f8311d3c5b6749a727be72ceb2baa5ab0621227ea9251329d03bbba5e4fa1f50fd3e584c92613e5b0982516b59074f5ce93d2e01ec5b2795f4a43d5d22b741998b879a4a47d5d22bcead7d64b9d9432f0e44f6c758bb229b8eb70efcbb22baba963845d9175b5c2e1f22aaa2d65251959e6d3d69abf9fb6641fd92aaabf9ec9774c37cf861ba7cfdb320feda55fcf64bbaa6fa47d7056f0ff8b71962de2889465b7cf85ba4cf71559f864f72d6e2dc4b964f379343eadf3933f8db41c3d2df42409b79342df329b71f57f3a6fa4bde08ba4d0fab7dcbde7ed2aee1cf57522bd8cbc18ebe6157dcbd8cb6f822ee2ffe0b556fdf9edf3eec6be87b8fbfe4ffec7b231978309ff1c19575451c80f4bf557c9648af211b75b757e4632975555c1897ba65bc153a3b9762b4223ec65fac5f43eadcbb82a360f896e50dd45f632d70bd772f7bcbc11702e9778fadf8129fb0623ec7d6ea8cbb01e9727c7ab85a13a0b67e41f77fc36e2d3d117e3801fac3e6f3fb6e957d84f0e0fa4ef6df3ff78ec8c9ffe0808bc15eec321ba7f6dc9e15eed7db74ffc883dc55572184525e46de5f21828cb5c8) (branch 11 0x65c8372e05a93f4b51979720de7e5c86c50e0cc3c193e7b77fbd234f2f3aa883ed1ecb10c86ac5fd9612d4d0d20ba056319fe1037d2b441a41bf18e91a4174183e978adf91e08348ae8178add4f0f0ae81bbf7202a5d40ba06f9347fad57bbdb0b53415cb4082d060face6968eed995dbad1065cf6fc22ff7adc46d037e50608371b40baedd4e2df233a07f282a5b1db152e70c7898ccc51df57408d2b98e263b23984733473e43ae00e515905e1ad8b76379d8b0d6e79d8b271e1fe728baf1e1e4e1ffc5d9058c7eda70f5e4184c90d792c434d5dadb2eadd865d965d965d82abe12e9770e5bc95bc9da434791e9f3f720fefe7b7b195f4278d4f315cfc566f3f159bcfc57c7c4b6bf11a17caf31b9ad0be5cc706abb5189c538a809beb5b9feb1c63e3e24f5f9fb2a823cbf3a808af3159afcfd9dcbf3a945f8ae2775d8eb12b953b268234044a9f1c791b4f6823e31f1e7f993a9e62db5d04572a7655023153e38b4f7c05e3cff3277e2afd0ec5ccded657de3f7c239f6b2a50459ef33ea8dc8b3961e45e51c6579b1f8af22b4d8b68953d8f22f28ef63698ed208d0512a748f2351ff28b7b1fc1da257d883af1af4487d8ed1f3f1ef63a3fd8d2374576953cddbd1fe0a91ba2bb4bf155bdbdd15da619e69cd6f95a2ba44f7b16e8aed2ec8af0765e619a4fcfec779fb7a46e8aed368f28ea1f7b1d8b47ba2bb4e0e87db2 0xb0cd6f4ae09538c72fe0f6f7457692e1dee8aed383fb7ef48ef9544afc2338bde8f518aed3be503a8d745769e32cbfdf2872bd8b0f6f6895f857f36e45696fc83894aa17dd7f8b1bbeb928c2192926f0c9106452e96eff0116e9d1a9432dfbeac1b6e25d9a70b77f9b49a16eb07c2f3819716cd2ea50f6fe7c1385bc81b63bbdee2173cb943f30bf436f8eee17ee352a90c59a7c40b4478efb2ddbe3bbdea32504ed6a3608faddffc1ff887bbf25ed9da42371551f1387a5bb9fef870dbb4e4afba92a2b3edc65bf9d379342de6881a34b750c17f70b40aeab230e1dd6fe48f9ede39f62d2efc9bff02f6ccb2b58cac5e01dd18f9ec0f7b079ed2d2dd4fb6205cb83e66f27f8b7036c1bf9a3e7b77f2a8a26b72ced4f24e216fadc79da9fb423f563a46591f996eec8ba0b07c29337682c72d2ddcff7cf39b4df05dcea5ec57644695e39a8b7187b7f345b8b72ec148d0906f068fac8d0906f25b885bbdf6d9d66e392432baa696dc0d219696f051c96eb569d921d2433830bc6eb57dec8cd354a7c24d6905a65e4bb236c4addf937fd2b04cc6b48903d3f3dba55f7525497f2a14b3d5d6e5c1a452b74abefcf886bbf26ff89756db0059553f48b7f3f2ddbc8bc770c6824212ec8d9c1012d217619003acaaa9fa96fe63f2af3dbca1a3a2f998e12398a05207c8711e850e428eeaa2971b09e4278ca589e427ca6e3676a3ed7)) (branch 14 (branch 13 0x5f2ef8ae54959d385678f39df33e727da254959a6be5df7df95db1b1a5bdfa9414bf9fe2a398f1be71b2e6e2ee9afcaed8d8d2df2b20c19727b24af8f495db1b1a5bbe4aa2388a555799d696ee3e4b26c65aab7694e8e4e3afdb065b6377c17e3f7e2f8297936e0b36e0a5e7bb38d1962ab8fdf9f8ca729fc99b1a5be5671f6575b065a7d8db1a5b97b16c696e9ec65aab644711939555fb4e0addf06fdec7f9a9d7a360f6effbe93632d55bbe6f40ec7fb265d7ed8dc89c1971ff9f1be70b2f19775974a99e5634b71c87a2e2baa3f8df3854ab4667144079c0de8599ba1ccdd9cadb1a5bf07cae9d1c9434d5dbe4d9b1f05dcce4bef6f47877fdf602ebb39597936c1dc635fb4b72b1f07634d7fa1e1a65bbe4f7e3b4b705e3651ebfb426c6f29e7c2488f9872ecdcb5491024b3763276f81e5a20b373a1e862442f09452cc8879e87676e3780fd28afb997eac08c5572452f89696e9d16c7985298f7f36f7f4947aeb58cb21c236c5320e121c6c7c50792efe7e6399bd14a3f32f9c6ee38fc62bbee5cd34ddf0bb051f18f9cb399c55a5bbe63ffc6950c6e8473714addf3588e63e8957f7d69161b8a19fd5263219f72dbff3f3eff82dda78fb71433faa4c04c8aa4325319edc5bb4eef18311143ef8e438bbe4b1f5b890e3e70cd8dd4fdba3b1142392cba955f105c9766ef44ed1e65f47ad99861923bba1092080da711a 0x4c85d87f0903fa314cf32fb7ec72e6758ee627e415248a277d952ec5bd517f7c950cea521a69a86314dd6869a721b296b6fd5462a23a5ca27ce20312e3a38e1e6befa5c750d04cb8ebccbb38cb8e47d04a187a4fbe204754a86ca5cb8e431c8e8e631b10e2528ca29f00e3684ed2a86e37c5b7937f57f9fc7e9e648243f91a83a91b69b1a5bdcb398a4651b0f7b27e1e696ab0f43cfe97c1dc7436d3634b77c953ccaa11b065bb18663ecc9e4f18b4b77fbd484e0cbc6fac2dbf077e5c44c83939dfcaac7eb947d5f5c2e4e1e1ff1f3858da696ee715fb6c8cb8da6d3634b788ec17d714da6e4e03e9a2072b94a91078cf93cbc4fcd8d2ddb5a2200ca882f84aabcbcf5f191b1be567ba32e363634b779c8d3c17ce19b1e7237f9b719b2bc3832a20be12aaf2f3d5a5bfbd8cb6c696e32f1a30b76cda208ca884f84afac2155c682f2871b51a5be56a6088c6d469696ee52e7c25e33e5769f62fc6190e65a5f48ef28ef7d2d3f4d8f89796ce0cfa0f7c2de05c652aa5e35e57c4b477a65c93aac6cbd3e5c8bb48257f6684f703ee375e19954820443af12dff2d2fb54b2573aca5b454925b649fd4365f636bd2cda84da492d67b967f7d785e0074b6f2e59b4d78239b2a78e2f99f3881a81821d86ac46574fa077c078d91b4a9e7dce8c0ff746d46772f91fffe7f8a6c52fb69b1a5bdd5cb37c0e9195e2a0ff7659dcd8ec91d) (branch 15 0xf623b69b1a5bbea54f92a7f2a91e401e514abf729ae46eec19bfbd0152da5ba634832dfef51601d2ddd813eb026fcd8fcbb4891cbfe11e3fc91fe7f919cce6f95395994e45e23010e761a3b39b1a5bbf2ef6429e33b7bdb2365393c17d70cf9c33600596d36378705effd4afcdd5f9bc6734b7774a9b00a564f0e3f3db4fa301c92bbe93957195ca92b453bc6659df73e8a54d7dd97d659dc6319d1b4ce6d34b7ec633a36a36369b32b53194636a36369b1b8c67369bc677b368c6c6d36377e5d3686363637b90ff0636377d17719b91e576772bc21c5701f029532f7d7ebe2fa9146d7595ef10bbdaaf0ec3edd74773ce5176bbb6e5fc06e8b957ee5a280d2e571174a550a942b08f07d3c05ea550a9234b97810ac6f92bec708b97f714727c2f9c33eb866cd76f547298a4c2ab0795d6fabcd5d71de790e9be555a5bbba54e7b516c0f6cdd5763cb41c9cb7f0e5250a714ef12a3b5a8c54d2991c2369a5bf5786372eab99cda6ce22d751ae5ea633bd57665c1af35ca697b54f5c87593c6b553dfb5c882c6d28dd003b633fff952228899ad8d2deeae5eb0046b5501fb546e4e5bfdb96770f39e4b8cd6c696efa953f9544060055af7de1dd81466b74741d56bb7686effbe7fbd261e0d6bb9f9f4fd19ad8edcdb879f976e00d6e976c556aed91466c67335be54e5665373148d6ade8cd6efcb911b4f7cfdfe06f99b65364c (0x1ada8a336339bbe4a9db2a0ea33633a3699ad8df89f0ff1f72b2a65e22fd7d44cb4ef6dedffcf603c38ff6bfb013fe36705595d5ea27dfdbffbceca9ee36eae5ff44eb00e4af1bc42e5fdd28d51aa6293270d756d4d9adddb2a7c955aceaedfe36eae5ffbd5ec43a9231aeadb6e38dff6bb807fa8ce52d6b59ace696f46bab3792c91aeadb6c6b5ad66b4b77ba54f32a7f2a4f03aaeadb6b5acdcf435d5addff7dd87b5b6d8ce66b39de2bcaccab438adb6b76d70df1070c729f2b2a65d35faf2b9c9f11656fd9bfdfc3bdf6bfb0175a916d5172dbab37fd370d485ad66b752d53149ba43b2d235d5ad635acd6737aaaeb966f85a235d5ad635acd6efb254ee953e4a9e654fe54d9c17941c05ca5c07cacb5d4bf5e57c5dcb857025b374c9b58d6b359cda696e87f6371a9358d6b359cda6ca75b6c17572cdfc35c5f9bf11dc138b70df2921f2ca92b0ad14e40541424115013c038970cf21e3796713e52 <<< 1296)))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x76754319110c08046d7abf6759bebdbc777470bb64bab9b871734b2fb7b6b5b4b36a296bb2b172b01e50636eaf4e511bae6f284dad6855acabaa535620a94fa8541d4c25a72624216922a66127521fa51c6223a46ca3581757a2a1a09f9e9d9c9b9a9998979695949392919030188f8e5a8d8c8b608a8988875b868584838281, 0x434241c2403cc136203fc0383e37bf392c1a18be19033bbd2a1e3a32bc25312ebb1b3d2d231f13023530342f063321bab91d0a07b8b728b6050fb516b4b311091024b2b1b014afae0bad2b22150d1c08ac17ab26aaa904a8a7a6a5270ea4a312a2a1a09f299e9d9c9b9a990c989701969594939291908f8e008d8c8b8a898887868584838281, 0x5030a8685040984830608828107, 0x1300229d239c210c9b159a2006991f0a98041114971c9695940f0b0e1a1e1b0993921d91900d8f8e8d0807058c8b8a19890288038786858401838281, 0x60102850384048382050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 17).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P17

namespace W402.LongestPath.Fixed.P18

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 15 (branch 7 (branch 3 (branch 1 0xd97b2b0418c764395eaca59a267596d144d2a1b504d6b2db20a72edb7e35bab4dd7eecdebd5c3f5583fd6fe7f382ee37ecea557e678bea729fd41bf3987efa0a6983fe745a87ebd4369c1f62d0bb9e7afb06d8a75efea9eb062ceb7a2ed388b640dd012fefa1ed1dc453767aec69bfbfd4e3afb54b48b7253660fe29a01eaf55b7d5b258bb1a67c9beda66072eb6836d6d1dcdedb1f6f9b50b7ab750d959c4cdde44330bfdc9dfe0b83c172bd59cb444d2b2daa89ad436c09b565b74bb7df8d6a1a70bf76715eae5faac1feb723f392ee77eca0aafcd317d4e93d60df9d43f7e5535c1ff3b2d97f5ccf206d7907ec5a9775c8ff60db94efdf427920c5a568e5e27c96f70dd81faf7d0ee6b7cbe4a70c8fd8d38f7c79fcafb17b44b6d537641fe29a81a1eaae6b6b6f7b7d383a69c1f6d3403535735bd5b25be58f6dd56916cb68f6a17b369fdbb4c3b45dd59ff347cd393cc6bebea742267ec1f2f793d5a75f5d081a74fe6ad737cd793d82d307fbd7af2ce6bf8968737eebedfec1beafb93fb172437d5ef6e9fdd733a1ece84166e6743d8389b9bd859a31b3df77a34c5d1f994db1981af7d4a6b5366aabea741fad3669b757d4ea7ae85b2dbd7dd31b3877857a9a54d7aaafa9e5d35e9b357d4fd7b6a16cb04e3f6f67663dd1a477afae80e71aba69d35eaf2fb6a114e3e8d23996beba0387784b4f48e69f7823e906d6636 (branch 2 0xc0fd308bd6f0fd30d5faf4cb60f7d2797e985fe06f4fe6b21ddf0ef7ca61bd8db5ef77b71876f790137c6370a17130e8e52b7f6feea373057bd54e9df214eae46aabf9721e4d3ae9db57f2e43e5eb90f5b44b649cd0b832e5d1cefeea374057b88a7553b6aabe5a76d3beaf57efebd5c4b64b7283a7d3ec16663823bf4738e57ef5f728d7dbe71cbe723823997bbcc0fd1c3f7282e63d0caff50cc3d31dfdea197dea086f748c786ea0eeec53c9f3b90fc3b3e5abc9ebe4fde1b31e1ba831495d3b69df5791fbfb6e417b063f793afb91f1913769f283d5d470ebebc9f4e31d8e1d7d87c207afa375714bef50cc3b761f0340ed18dde65dc4e4f0ae21cbe139fbcf6fb62ef6ce243663ccb8ef5f42e26cbb89afa6cbebe985d365dc4d7dbfa17b06f20efd8a242ebe85663ccb8ef5f6c5e7d57d96765dc4f9dc9689abf7f6c5fee9b2fafb7bbe9b8ffa387dfa718ec70fb0f9e3f629c5e1c7f477cbbbdcfdfb631e0b9039997711f2f6df33e50d98f32e3bf6df2174d97f6df30742bbe7654c205663ce61dfb3a1174dcce27af94166e665dc4f6df23b97d0bdc77de82f71c366b7df742efdd86610cc21983cbb1fc12d8ffeec33081adef82e41f765ca06d2df4e0fcd5b04561720df05c820e41fdb8faff37aee17efce917d4ef3f9837e790ea7a83fead9febc006f25e977b0df14fbdf127ff062e8b77a7e9f0edb337e06f 0xfefa1dee53fe77d8d00efee7b97dbdedf6a77ccff8a7a0626aadbe6dc2d55e7a70d3a6b6ffb6e713db17b602def6f9031caf56f2e113a2cb77a27950de827b596f92efb7e35a269fafdd9fd7a80fd560ff5babf802e06fd91155f9d22fa814cc41bf030fdf8053cc1ff045b01facf06f39eff62eeb83cefec1be282f7c499e831745bb21a672dcd0c203bbdf43dbed9ca7ecefb1a7fefee7f6bedc2dd2d4a9f33dff8a770627aad8c5b9b6dcfdf4e99f3f6d3803ffadb3b1eb7dbf9f6c5ed56d80b776897b7b3edc3d5c3f3a7e77d7d7f2fde27049f2e67d5df5f5fbfde1a0b40eecd97f9e47da22c5c3faf0132f7d4ba32ffbafb7d26fe7e8ff4fd38bda37f3ef6b2e0cbbf7f67ef054d97f4bcfa70bd4637bbb581f5ea7c53eeaabff7c34fba7ed5ffbfbf6dddb87dd31bd840f617a9f14fbaaaffdf0d3ee9fb57fefefdb776e103db31d87f4be7d77c1d7d32fbf5fdce75f4ef9c63997bf437c13fadff8e1fa1f4fe7b63b03a07427e8c6ff4a003e3781dd57baaa04a07aaaf733da07a09abdceab3bd756dd2c7a79c2fec80bc16c1305c1aabd9e504505d557cdd05d06d5d3ebe963adcd87a6bd411417555f3741741b574fb63adcdfa7769c7ec1672b0cbd21257ebd7d30271ebedf38e54732f470fd099c32fa1bfd7a7f0563b03a0761901d8651068e507ebea21564342742b5745e9f590b119fd841d9112a0090471c)) (branch 5 (branch 4 0xb2bd9150a50bd55645e8685e866acffac8db4db43b74fd22bd3805c63ce9fa59c91a1ec63db530bb331e1debe903afa77f42f60c77ec5e143f42b31e74df2d7d8bd831f1f6fe9fe8e1f7e9d0ce31d8e1f42f081fa3bfae1f53e46077eb2ec6fedd2f425bf68ec0efa6b74588db75a88dfefb43d0a613ccdfd9c2f5b17afb7d80fc167f6ed66ffe2f5ca080fdff687bf687bd411c41a13bbcc2f0ebb89ed47ff917fe319f1697c3ffda7c436bebffd33a7a0e007fc5a67f624340fc58d7a88f79fefeb51267df5fa29f17ad567df5be3a25df4f79fefebd1374b3efaf574b3efadcbf5d2cfbebb7e5b8801a310775f7f7907511d125ea26a29aaafaedc595d12d14d5f5dbf195f6d2edc44df5dfd8a6d076fa7ebcf79a00949fdc771c5b91c817a89289eaabeb72f43b44f57f8e5fb6e36eb83d1ef2df907b7f878fd333f4fb0e67112bfc4f5ebe39a803ff7e4190714235472896f146e4cbef87514d155ee5a8b28bfaab976df7b3a2bdfc745df1d5f172ec55ecfaf8db15b7fb59ee4b331fc72f5f1cd2003f4fa62be98b5fed7c28afe71f1267793282347ffc7ff2832bf7cbff7984e58cb3970af517efdf5187bfe8bbeabdf789c0d18ef97dfbfa32e5bdfd5cb7bef1387d72defdb66d02f27a71caff2ffcc6e64c35701c3ebdf70372bc0871cc6beb81074ef305ffeb813977f113d83d7dbc9c7118899ff19af9c0e86f94 0xc75649eb80e7d920966ae8c68deac93db40edd3f62e9f2300cb89466fe703a1cdfc79afae032464b88e3de61dbb01d8e39e8b7f3e3407cfc7a7ef3c27a02ce781f5f39e044b302c3c57afb873600f60fe823bf672efb212393ceb999ff1c33ff3ebe881d5c9f5cb7e2213d3d7ddcfe9c740ebeb933977f4e3931a0bfa77f1e7ae5b94084ce3f779c71d07ebaf39714ebe5bcc3ee89ca2c4bec4e3972270683fcfac509e80b7e1e8167bc9f8412f7356c7dc4df80efd83cc7c3defdde0fd174fc20b39721ffddfa71fefddbfd010810dfeb786ff5f7c7b3346f6f405890893107ec0b13d6f7bdc584eef7038986f79f52ec82607bb8941211cfad8ff79413002ff3d1defd6fc301d58fff8e84fe85ffe98e86ffbd0f7fef301a23ed467e0438cebe53f5bd1341597c3caa0229f39fe48b5ed11008cfb1f9430446f81c6f47539da8f952f7facfa90ddf2aa463e7f91a2f3d5716e54a2a71739da463c6716cfeaf19c5b3ee57d7f6f19c5b3f6fdb73c01918886e97a90ea44eaab8bd22748ad5febe7fb6c6b45897955b1daa7e89a1bfbb076f9b76ec14ef798f9aac379531c232c7d5b7edf002de4bdd45219487d55755e3690fa44eaeab8bf5d4b7edb1b7bc90d83f4e06d67d3ee189e6e76001cc3a7e721afdd3d37e85f23bc05056381c3d219183fbf72aceae1e36655362f6630c48d1405486f21d57fa50d3c6d21d9ee9d5) (branch 6 0x9ec3d22c78de43baacf61e91265591258c5bf6f02ce3a1bfffa275f5feb8bdd0d9b1c744ebeb8b82ca263a2bfa3068df9caf4faf9ee709528ad7d022e3f6662fac28d67023ca3a43fa47b4681245da34b49f8ff62bd0a4125ea4a292be4b2acd0a567f0d259966575718cabf87afd9c632b68db1a7c534e0499768c34a7c12996c2d31c5ea4aa92deaafe1a4b77c6e92ee37571affbd659c681d71b634b7c0449f778528ae92ba4b6afe1ed8d204ae9c74b7fff4bf48d31f6d999f9ff74fafe0c9c4e27afbf17e0438e96ff1a5ffd7f07fdba5bb842978e981ffd64fd931a71d33ff04bd66b334838efec1c74afacd04890f31a1407d812b1de99a3ef4d45377a72e55013bf2a3c05facd5ec5ef04b31e1debee706c1c77dde5ff9dcb075f4e7c1f0bfa71df7fc69afb4000c7d89257ef1e7af83d8b81bce38efbebe1f4c2fbed8e5c8bef8c13627af5c002cfe95f7ecea67a6c6f671fe89d2d99dcb07d99a41672e436dfb75cb97aea6fd38ff44e25b731a583e91d2e5924f4331fffd3e9ce0381f4c2fb13946fc82097c60a1f8179f921413d662fa7690f43fd8fc4f57e247790658de6340fdbed6ce07e8043fda2a72404afdbc203b76acb4d7ca4e5afaa2d5b63dde93dde69dfbcd255e33d8eafedf8334f6d9b92fedf83bb7c44c6f35f6cd48b5257556d8f669a4ae935abd8fb6ced7634def08360de7d239874fa6b676 0xcc72e9fa3fe8f0a41088de7022eed5812b76acb4d7809cfb1ecb36039afb6787d5ea06a4f7aadb1f98f57bf8e93ddfbcd271ec75668f79edb376cd32e4499dabec7adf1801b3665c90109eb637b694da4b339e3b8fb9b1bfd19fff5f8efeedb3fa18437a9bfdf7b1f66f31a07ed2a7edb37277a9bcfdb662539521a8267a0ae6021a7426d66e70d03f6f65a70084fb464e4ca42aa50da45b33ab32efdb4e72599729b7ec284d373bb214b946c94cc73b218b9465748bd233572beda7394f69872e40ff6d7ba17bbc2867b3afb6d9123af0decebedb67b74d933932fdaf6da3693bf1364fed89c4f60d93fbdb1bcc681fb1ac08ba0deb92ef7b379fa2773d4be0de636cfffe9f4e7e9fae66c37d1e6f10881fed80905ed5bed6c5bbf7892edb956de1393f8edab7dfd6d05c97e1edb3b62725fdbf000847b9dffc8bc3e8d55de919a47eaedfb7afc1dda57eb379e1f46ab6cf43347757e1ed8fda91293fc32d9ebeb3f0fa378fb67afb997190e37d1e6f108cbeb620a4adb3d35e866b682f1ecffb6ced8ad942a9be8f378bb6574cba6bd6d05e5f6d9db15b1f173e2cae1d7d09ad26f9cf80fc53afb6e1145c6e164ad7db12bb59bd0747f7d1d4c4a893bd7f53cb1589c83f735c644e31be8f378b317df33fb83d15b74b6799fdf2955e9f741f5b41c82ab747db676c598bef99fdedc3e7d66fa3cde25741f42f5b417a1edb3b))) (branch 11 (branch 9 (branch 8 0x62b5186937d1e6f12ba0fa17ada0bd0f6d9db15a8c21f858d92f5b41f7b3533645c53c6727db455b18753f77a9b97ece8e75ee220ecdf1739d4e424a5c6e42ca5c6fa39002986beda75aa322f43ee9be2e73a8058ef5f6d3a1e01be2e73a9afb69d0c586f8ebe85eef0df1d7d084e9be2e73a9c8594b8c0e7afb69d6a8f437e245be2e76beda77d16118f8b9dafb69df7bbc37bef67db7c378ebc37bef67ddf806f7fd8877852de36c7e0589ebe943dfa5db2e4cdf479bc4fd7c57c095b60add3795bed6f41ed836d861f892f6d9db15bd3df031bf59bf6dcac8dca51bafdd0fedbd72b12f0e6c0552fdafbf046624b2946ebebf50d9e528dd7d99df5728420c7d09ebe9ebe9da9bec4df744d0f44a4fef8787c2feefe8b4c3ff42f47bc6f618bb324ce44c7f3af86137f10051a198eacef5e485d59be97ff5f7e806fa07d7db480acdf4de36becf243111e69b17a5cbd3b6984246fa3ccf5b74f420ca6fa3cdfad7d8a9c108306fa3cf5f4e2e7c5a1e07dbf0579d4d82cefa3cf5f4eff091b947b7d8549baefac4f5ec5eb282ac069171fb145c6f03edf82c6fa3cde2bffafb6ce214a6fa3cde2b75ebedb3bc6e7c6e7fd8a93781648071f40f47bf38f6722f8b8dcfbdebdbf1be8f3789face9f3d6dd33a7cfdb676c56f5f59727d1e7afb0d7224be3293642e8cdf479bc5afb6cc2a4df479bc5afb6cf3a92017858dd7f40f 0x72c7edf66f8b9cea3a32e52f667216f6c56c66c47ee9be227a1dfa6f8fa70f1cdb3d09e98b8c3d37c5ce13d0efd0b806f8b9dee6591005161be3ec5eef0df1f62e9be2e73a8e8fb62b63259df1f4fe6bc4df173bd862c37c5cef66745213d6f100173c96ddbc1e5aff8f0179011bf460a309e8fef1e6f7bc12dafa3cde27e9cb96eb09eaf95f2de37de3c13bbc41f72dde208661bcc2f90f09ebd3caa865882df56eec42df5bb8a794a2f7ffb7937f7b5214a5fe28d7d3f45599255bda3768d7c6dbf9e05414552ff0c670028dca42761ffcf82a8a2acdb6d879f09d0a5991050f3e0bde73fc7a89d864152f709de52ceedb1398e16ed489d8bdffe6db6851af8abe8d99255b2ff9bbfbdfcd13bca59adb73bb6e6db6c34f68cf266b6dfa4067377ffa0ccf981b2479ed731bae43d5e157ae9ef4f9abd5f7ebc8f683fe3f99ca738375f575574f1a7bd5fffaf57901da3826ae9cf4ebabc9e83aedf4c186e607e9c1a0cbd4eaa78d557b74f1a7bd5fffa0e4076f59f4af53aa9e3555edd3c69ef57ffeec326c36c1f3e9f4bafa91433f52291e154c6f199aba7bd3e6afbf5ed07fc7c83b527e8de3c2a9ca7b574f9a7fd5eef5ff83df6a4fded8f6fa3d98f99cafa9140b9c2f8f1fe3cbe0f99fa9141ffea9fa914e67f8f3180c87b04b9697de5dfc143eaf9bebaace7cd1fcdf32504ebedbaff7b05b9697de5dfc1b574face7) (branch 10 0xcd748e09bd7f06d5d3eba6188cf5f62e43b7d33e6441ace0488efbdaa6eafb0fb843f47fed53677b0fb843f4709fa9148f8aa630199f509afaeab387c802009cd09587d1d1c7e8c27c553e41f1971fd446beba2c8041d387e13c3e8e8e3f4758aa7c8463d44fac8ae263cdf31eee42a7ba5f438f7a0ee7a47f37cc7bbe15e0f356dc1fd0773d3d67b7efde47e8f6f8704fef87f4fd48a6df4cf70e073053f857ebebd37ec88481ba2df58f37cc7bbf7d06a8fe6f6b3beffa0d13f52283a9bddfbe8e98fdfd1fb153996560a6b8f3dbe97cc7b991f41a47f37cc7b991f41a4f6fa5ee647d48a1c10b23ea4526446f001bdcc8fa9140695f0f223f5ee8b479edbdde8348fe6f77a0d33db7c27ea450df31eef522883c38ffdbba8030025052bd9ca0ca0e98cca14ce74529b41f5673a3e834bd37848c0c051afbf7380f15260735d7d03823a3ea200d18141fb33afae7dfcefa4c0e6bec5ed01c1ed8c0c050e9f674c15ca9ef03820510723e5168f7dbae07e8c3fa914be938b83ea4500a07445476c6fefd48a415ca87f1d0051f61e0345a2dd6bcc0c3de97ecab71d7d48a5fe463e0fbf46fb0140f4402be7f59c7fdbd48a5f9531ef62a3ee701d5184a57ae3e3e3e3e57aff86e6981861f2103cef72e4c29fc287a71f5f5d17a61c7b6050a0e94da15abd3eba2078a62a9f50e07075f5d11f20fb900144e68f14b8dbe8f066f 0xe1d79819d3c854e997d39e9f5e99d30e3030f6bee4c48bf648245f5374fe81c1f47c803fdc822a73aa56005139a3c5f7eacebcc0c3de99c7dffd7d48a5f531d1e8f0147de4bcfdbea7e8e8fb4597c38f5f52283f3a02bcb0f478332f5397f9fa06db74ba3ece68f17e7acc0bdbf4b87a914fbc8df57ae93821838ba3ea452747fe1c7b63de8ea157394d7dd30efdfd3f522906ca8481d63c5c00140f7fff8f4310851680cf6dffaeed0cf7542b8b9dffc2eff16ff4df7c8fc4dbff94ef0783a53cc203c2a3b40dbff95c8e29db958290a670cf0a67ff9c80a83b3e8e3f56e0e7b4147150650b7d129b431e9d5f47a59ff5e97a0263da0971496d50b4c6650c7a094da17abe8f43d7a59f9cddaa7b639fefd108e7e55c40e6c6a0094da05abe9ebaa381f7cd70096d5024c6650a7d129b40b57d3d755e9f80021cf68250a4a6d0bd5f47a1ebd3d41734c4a768ae82e7b75f5e97a138e06350a4a6d0bd5e87af48900f5f40a3b6ffe69ede6db8ebe8f7d168efa43f37b6f8503cc2cf6f68cd7d67f26d9e6db886304a7971cdbb597f8267cb8ef036c0dbc0be7edfd10f5c1337d00c27ade22e51bb45dbc45b67cc3b7a7264aedf37d3dbfa21bffbe82677fe0f3880f79fe7ae69edc7203b944757f9ebacff002118948916a88a536896af8faff0484d44529b44b57c7d7f839b1ca2205007075f5fe6729104eb431f3e5d62981c)) (branch 13 (branch 12 0x87e6a0294da21abadeb31f79646ca940e4585a681cc061827b7d086bebadf44798f9582ecbfa7cb0bcb9880b9ca2204dbd759fe7f9ef0336dc7d9cc2cdcdeb162e18262f2e9f7e88f04ac336dc67981bf4f5f7ac5e7e6db8e72240900f36dc7d48a6f11650962dfb2248df963028ff01a211a53fbb7cb8ef027b65ff781b79b4189bb7fba7b94323bc0dbfa3f6f781f78c79bb6627f7812ff930a536641a5e27cc71c3645e79c85c2e0f26e85c197dea43dcc1b9b8eeb00dd1e7234f4219cb23afaeb0909ebee729c467224672907898f5f5cd0e3ce469ce591d7d0a11cd8ff90cc1f7e72c881c1f5d64b0730644138f9cb233c1fd14f3e438017cffb76beb8ef943e59fb2a9039164a66816e413702bcc5c195f7395cc4c7ec3a188f360cac0306a9e72170bc85c1ea37dcc1b9bd833e6018fa0df5ec1cc124438f391a739647dce59157fcf391a7d1768bcb39647f45f1577fc38fdc3f91406bf4f73a5f479f3362a69ded8bdd017045a12deaae5ea5412c17997a1687e7f97ab97a9144b05ee34ef6c5ee84b050e789a7bab97a9147d21c69ded8bc5c1f7369202c3e653ce29e1634ef6c5e2d0f5f2dea69ded8bfdfa01fb1433a1d6a9a77b62f7405c1f44c69ded8bfd9cce845f0a854dd01707d8be1c582f045e062e08b43d48a25412c1418b96c8ba2f1ef988323a8f2b90cf3f59d59141956fa5ba963eb0ee1fee756 0xcad1b67d1aae7f35c2d8a9329b61a86e33ca0a5c96cbc9ea0a729f42d168b5f3481fd42e2b7d2d5082fd8be9316c64777705b82df4b65940d27d0fdfc3d8ccab3d72183ca9ce0832e74464b0f05397120a74e8877d4bf766d5cfa3e752292aecdeb7f972b9105fc493a544e7f80bf8a38292a2bb37c596dffdb74656e5705947ec187514ccfe5dfc67d01607a539c15a896a9e258a86481dc0d457bcafa1edc2d59f1536e51ec69f7be8cea2fb11b4bb41b953503201cd255b7d5bf2c56dc1c1b9d3503e81a75b65b1eb74b547069e1aa3e8d773f9b216d54994e30d4372052f4b7ae4fb29fc2d168b5f34801285c5690b7d6819c5b191dadbafc0a437eca0e93e87efddec6655d1b90c3e7d738212b879192c8414e5c8829d3a25dff57eece2b920f9d49a4abb37adcbb95c982fe289d2a2b3960bf8b034a4a836cdf175a9fdb1e78ae570795bec186510ce1f2ef2b33c0b03ea9cf2ad496b9ecad583280f407e95efade87b6eb716554e394f634ffdf4cfe97dbf2dbf6cb72a6b07307824ab6916976ad6dcf2dce9ac1a8091d6dead46c7adf4f2d3135b341b24e678f27af7fab73a6dd5fa752909b1272db7e4e678a9f1e4ab73a71d5d47f54f6f68f7dd34f6a9f4e3c9a7ea4e9bdb59bcb8f27b70c91f84214071457e71936afea99e5c771138a4dfac793d7ad38a4207266877cf2ba9cb85d4c5181e99d4c7717d26fd3f) (branch 14 0xafda7148766c67ea1795d472299c88aa5c50ba949d37fa3a71dc4a7a341f5184ff4159016135e20373821d9e503d0699e5ef83dd72a0e92abe16a5d1b9d3eeaf758f3e1497d45fff83df6e1bf80f04222278c26fc42e57224952193d894a5f04955cb2a92b4ba4975b1065bc6203376dd8d59be58f1b5a7fc6968439ce02acaebabdf789450969922600c2606982a60f92fb1a324dce7d5ba02d03be5ccaae4ce7ba74ceb52f73a6db372a2fe302d68cbac92a3473dd3a67596249c0a5ee74db7ed0bd9b9d104a0ea6b715b14eb5bf2c55d6a7720cfb11e72424f8b0ea29a2abdfe3e372a2292abe36df7f973a23ad8abfca6fe9a3b992f5a633731118d1ee48182b2f855d557c6e745357c595a78e9afb95124955f1b9d12d5f1a42e9ab73a25abe349a12491284ac9a74c859ce5f1625aacabc573a26941d4e72dcba6027184529d613f24726c9a74f18ff69e55e22e3e3cda2a77879b664d2567c71d3cbb30b7ee26b3c4d749c9145325ce7f8b0ac90433dd8de1fe3974c85a9d3c6130582dc61371840d45d83bd4b9a2610c5f83f882b8325273339c05cd2aa36bdc073f72a34e024aae032473f73a34e1d5c070b9fa679a6b7988fc6b8365245726136ae7e9e3b9c52b174f894915c90f10eb48938f8b921d6992b2ecf7dbde26b33c56f4c97c5897bc3ca61b19406a3e0e11ef726e31f2af117711de5493b2692f5a670 0x31d3dfd3e25c68a1a449c74e290b9260c3e26ba64bde112fb1e8d1a1dffb02b1693cd50d8fe2ce7ef97104483383bc750d24a1d2674ce7f1d1c97bc225f171593fc48f1bc39f7cea644042206e36f7bde35ae37dfc6b5ba09f6e407c613635a890776b0d0850bc218a560c25f5cf12f850ff3ce0cabfd78d73a446aff5e338aa4a1f844175afdffd7065ee2ae5488f2263292a9ce2e971573a442507539c538aa7e4447c22497dca914e2d255716f9f73a456ae2df3e992e1a4a264f14ab73a456af9f49456298a64f70f84443c73f1241096517c230b1c389f9caab73a466ae569dd19a6adce91bab9d4fd16146ab73a476af61a64f32cbb74a3ba69ec8f8a4389491589f975a7eb3a4cfae789fb7323cd148a1ff666524adfb732578a8886738273fdfc86061a7e33ff92739273d1c71122478ee65a7fbada29c63869347c192dff84043d7bff946e0417dfc759387b6e51b8c221ac6b5bdfdeb924b763f55c373a32941d4e64270b20e1a6667ec68d99fc22d8192bc6ed95b9d19d6d14c8386986a7b0599c6b4adce846b68a642936655b9d084a0ea6b454c85a2990a71d663b88ae1a4d0c9e29d69c7f32471dc9ee1f288878e7fdb438d00ecce19fce5120ab73a0fada2a2ce8d33fcec1d9c91c1d4f15222993ccf192383b7971cdb2518c4d6222cd91e52c64798f9fae788164be2f5b4553bf4f8d25eb4e29093ccb2c6)))) (branch 22 (branch 18 (branch 16 0xe12f1a3664f881fb3c0d8978de096eb3edbf6781c7394f1dcf14acf11b330d9c5071ce533cf203629e0b5db6f72693f3fcc6c12610c5f42219be864dbdc473e718b9f34101be46ccbf635bdbc82cd9f97e4971da61fe3849ca0e7815bda7194940237edc4b96be58ed384110787fc24ae5a5f75728a67edf6347fb256d2f8dad325e3b8bef16c6c259a1b4b871a1dc990792b6e749b572e99f1c77076e749935becf7cc8bfc3d8ca9dfa70d3732fb2f538a431b85ccbc70d3cb4950f624c6f1c772b2542e244a13c73949d326def8d0d89b8dc88d8e5e718a247ea14707d1bd9665fb3f1bff333bca5ee3c1dc783a1f074323a493665fb3f1a67e30e33b4fc9a9c7712ecde8da7f8a9da7e97ed163fe69ecbf6c9f1fd325895c212f8beb9f4d839326b238dbdcbc7c61371a5edee1882f9111cebcdecb32fc5f1a5035b9bbfe1d3dd2fe8e985fec48dea3ff87427a0ba8fdd9a8fffd282bf23c76d8ed9e2a512dffb073f1619faacca5bb06c76ddbf06f836a3c9469a1229bee2ceba3c24d31417ffd7f5b8795fbfcccf8a083160edbcb95771b5a9d4caa9dc31b8dad6e46184ee47dc6d6d7eb23a776b63cf86e595391c8fff0ea7ad005ee424a9c93154041aae424d57d41cd98a77f98753969e97a4a80262a80839baa9355f50643314f3391c93d0eb4c5e4724f928d69932f3ff1349a9de7df59c84c9930946f9089ba608 (branch 17 0x654d0d3bfce9be994e4bcd0a3fde5b88f0fcb7133a78ef350a1926c5e91fff1c44f73f7ff5a6fa9a14abd3bd2932f1a1fde23f1bc714e5697e9d3bd016e597007ff271126a1f969226a7980921ad37d4ff69dd09ebcd0f14711f4f378ec936bea6957a44c92bf8eef2e6a13a42d177965fdd9ffa7bc47f2d27961196adff4cabc91cbbc722c20c7a7ba24ffd3de5aff9a7bc7113dcfd34a1c9fcaf1a2cbf8c221afd949154d1a1ff722ffefc64f7874f1d3434c9369c8b275f4a713ffe97569292a6756ceff54d0b334cccd9135fe4a9a1a62a54840e68dc8e390d21791d2726e37489a75f8c6af19089bba939534319721e88734319664d0c65c838cb90f4654e32e43d1a439c6599a4de8cac1b081204abd13a504223fc94df72a7fa577dfbbe95ffdf7eefa57f62a11e524d47ffcb8a3f7ff097314ce71376867b2e3f52e1cd039fe8fffa60ca3cc969355f57cea7ed247e4382ec663eef8f72d4cbc7ff06709b84dfa0ccaa68f8f3f4c13cd1d27dd9b87a9954cc5f525cbd27806ffcf677e327995d4f1d5e850c9363e38cbd4fd16e35a9fa59549ca65ee34a87bf2a9c107d0755089a5eee9e343197b2e1eb25e32e1a4dc26e1fb75bf5cd38cd2bce3349f5df538cd3d7054e334b85fa3a504b23ffdf7d4f5cbfdf464258cfd2a07ffcf454c3402a30f7d08fd0f7cfffffdf7a1a1b6a55ca5d774f08553e9525d26abeaf 0xfa99201f4a92e9355f57fd4af3428c5a7ffae7eb96a50ce53f63169d69e20438e1c68779f26d699753934bc79d1bf8de21a9e39ca69937184dc6de838c8be85a69428ffd7ef9185eca3f7ffea368278cbcfff97d9a74c974e29013053f9643fe17f957e42a7b4fca4b1befe97ca64f1b6e29d3c565458b927ca8bcf169ff430c095d8528c2a729188488fda8976ebf153522926abeaf9f4c900d48a49aafabe7d28fff6dcaf15dfcb2749a10a39ca7b796d42bd85d7479fe2c53dedb2675dd28ffd0a1fffbe68c2f3f494519f5af927cfd3ffdaf6fdad05fef0d4bcc8b3927f4c93ff75a67fb2a6864dad22b24f598be7d7ad3bf91eb4e3268c770879b0c27ad33ad179c4392812f34a3249e2deb4cfa21cfc12c9039a62dfeeb4acc5f316f5a71007322cd1c5ec8bfb2bfb3a52a53d923f8e06ce9a548d343f522fec972a9c1a7148438c2f2d9d349ece97fbd62d19fa59403a3e6aaee5764bbefa98743fff95ff0bca2fa7d391a0547ffbee6abb21d92f37d47ca8df1e7f3776a39f8db2b90ff5c1e1ad5772374bff17fe49f4cffe54dd28691559bfe6ffc5ffa4e9c77086184dd21795338cc520bcdff8bff4ce7490179bff17fc5914acdff37fe2ffd388036b93e36a8f45c2ede52da6fd3fd7b0ed24c832cf9cff5d445b50e4a06d9f836fe222f12e409660463d0ffe53c887648c713281efe7f361c87fef90417727fb9)) (branch 20 (branch 19 0x53b947b9fbdcf8770ceca8b8e8d28f29045223e00f81f92690525121434979c6ae94949846988fdf7a265310ac583aa1e82c4d2af445d1b9b82e91ef27c274002cbd0d69d26011d934bd53692aecdeb64ab95d360bf9389d2a4ecc940bf93c92a4fecdf2816deff59614b3f8dcdc1493ef35c353e77ef2e00a53940a7a7fd77f4e78b160d2e0ec521e4d07b13bfeb814bcf62ad0a0bdc68b1b6d1b6f56f8dca9220ef12549466a29ad89562d6fe7a37342852d1a46395b9b82e93053a749704764c2f54ca4abb37ad9adcae9905fc9a4e9526e66a0bf93892a4eecdf2796debf275ef2e6e0a4e77ec6e00a53540a7e7f15b781a78127487a1edfcfe370d25fbf7ab82fb16b12adbddca9260ec5255b1adb796fe65ae6850a71b842936772be3372a4ba4ab197fd73428537a5d4ee6334298bda3c4d5429c7d302614e3274cffb16c5fed1d0a719e863e9ed53b98cb27a57fdee2e4f7d7327c5b142337a5d94c5cf1ccf1e6feccb7dfa14e0dc4499494d71ccf1e6e3e9a14fc9be1be3c36d8cc09c677285ff724ee17fd8a30e7bd533fe86a7728633429c5b18ee2fa4d9afed0a64f6b128e6486b5c52119eceacee50f19ff3de533de4353b9a14e2d87fd8ee285cca4b9a299e9d8097aff196c53b6d4f74ec060068d3e5c73393ced29877bddc349fef35b82f66afe372a5024aacd5fc6dbdb9e5cd0a14e70dac993440facf97 0xe020d37d27bf33a47ed764cb37c29c491bd9c52e13c11dc97160f70d27d7bf8dca94092abf8db7b73cb9a1429b9bd3d1a3dbe2e85253f2692d5b9a14298ba7b72434293469bedbec4d74c97b303bdee050468c72e2ff51dceb14b7f0ef2ad2543c542d26fd92e853bc3cd8a8e2e4acfe38e9e5d9a31cb9571359d325ecc14f6de04ee37873ca46a0b8b829df49b7d88125ca0e4126df05a4db31d54468a8f010d5c09fcfeb69a7057527aa52c9f414d19c042daa7dbe37196678e44a887ed72ac9e6592f78eb36dca948cda92abc719b19b59bde3b7342853268946cc6a49578edcd0a14f6a9e0b6527f7ce99ff26bf2919ed52e006f0a60f28b17dca95092ab36336b37dcd0a14f1d3dd4b6ea66bee54a849559b19b59bee6850a7b713a60e9a1b9a633737a963468d3c729e3d8dc68523e9ab73428538b622e9ef0c90d0a65d9a3e371789acf6fefe26ba4d09e2b7a77b8af8864b814d1f45474a783c77922a6c6e3836a3dc5ccde673c2291d9c9b7543a14e7dc8a7069c7d2fd26fa0c97429c5b133663a7bfa63d429e2718f5ce01a50a678e6f38f048328538a42e65d9f4e00007c4d67800189ae93c56e74c978edb0486b063c77bd8ebbe1df10ccde8a96dedd9511f4cb96dc662d3c778f354306019b6f9710678e0e25c1e3a7e857d9e2f89cbc7599b71d1d02a4dbc6f0cdacdf4c8a8b1b8e494460c78f7173c738bd) (branch 21 0xf7163dbedf6094b60218f7dfb4f37dbec0adc779c5efb1c7e018f17bee2f7dd103f5f0a363ddba3dbaa6bfa3ff4a3476f6fcaa34557807f9fd6d4559d15b3d187bf4553c3392b7e4a392b8ffb74a781abcb1cef1ccd67e587c92e51b7e19e8ec7857bc29e16f0eb952ad255785bc35e1ef0ab9a14292ab4559d37ec04ddaaee9fb4f0b455f9ed62fbfcae15878d636f979cf0ba5e1772a5625a292a9cf0d9e1d3c3e785d2f0d7873c3de17734285339ea6b02b23467ca50ff1af53998c47dcfb4ce2d8e1eb3c2fd429938dfd395a14f138e9de71e090650a7886fb1dacf657c7d3047f1819ee0c0523b3c1a4a14efd3c1a4a14c1d2b0bf1e0d250a6785e3a3a10ffebdf0f6c7f8d7ac6f915963719f90e6589a2b2b874f6fe01bf0b3967072472c73bd739e45e7b7bc1a9fd39f9299bce7e467e4a852565b7d3f6dd67fd7fb87a5ebf2d3ff7894fc90f717f5aafc9dcd0a14c9a7e4725628ed66390f6fa986a63d48e5bf0fd8d1466d59e4a9b33c90f5572b92b230b9a142992d3443494621923a82852145c56742992389a4e7f87a5ea9a22b3e52eb9cf38864ba14e0b81f00ee53ff4e67a999bf1bc53103fe2d6701db00df057b8503d8fcaa115a26fb5dcee87b3c87c700cd15ae613754f1d384d619e885fe9929bfb39ec944bef4fdcb36a4233c6f7ed0ff6610f1ba4f00367e51f90fd39f939f945bc844b6724ec184a1 0x4bf26fca5bc85cdc0df959f930fc96b7d724f07094806b639934fca60ba5b09b81afe2527e2487f2dc708d6b864acfca0fdab99258003830993caa6c784e45ad8dc706d78b1ec031bfe3dc5dff3c184c70982467326c17fd8ff8b1e9f93a14a96e6570fc84bdce1e12fc83f2b7fe496000c31be915cbf28b7909234fcc6793bfe0ae52569ce1f907e551e7b58a8532637e4299f9399be1c67439c3c26c6da14c967ce28538ee20bc5b1b036bf20163cc3917ce2d8750a666dc771985e1135a1dd479a3ce75b73c85b79d7fce7af0964cfcb1f3af0964cfcb526f0964cfcb7d8d1e73adb9e42dbcebc25933f2d4c966f09c1b8bef31d6c1f3ae7b4e0dc72b8745dc0d873d871f3aff9f96a4df96c1b882f3e2d8c1b87e59e137e3cf2c72e75cf5e12fcb524f3c25f9629e469b1ae7ac99f964d193cbe268a504846709365c1bb6fed838b9efc58b6df4e0e2cf0ddbe8ef9844e47edd3f6c1c5c1b7dbe34579d787cf71d054f6fa7bb5defb4ec51224a75c6e3675ed93b14367b8dd3f687ee4f4c3fe9e37dba6fbc1c54f76f8d9e235cf71d66ef2f4c17d3f3fdc6dbe987bd01fdba7601676fec9d8a274f4fda0b3a7ed151b791a514f139a75d06617445638e65baefc74298a98a880fc674e213be93a14e32b0e30e8ed8df8d3883e8637284ffaf3c7920bc6a71245f53a14e3721c428f17f4281f305953a148e21478bfb0ed8))) (branch 26 (branch 24 (branch 23 0x5e13e3d93b7343700b8001179f8f7b16e0c1c7b250e21471f1c5bde356f1cd2a15f0ec37a2717e59c17fc6e58ee01638a791ab495b4153675366867559a3babfe98c8f81947d79a281e90460c21ce4d39e0d8bea608a14ef4e1be5609268ff4118351829d4e0a76d8bc160b55ddf7d79f1460e6537d4e91c3cd3a14c50480c172a14e56dc7142c638f785cc072ac9a2401a8f8c3a10a72251054d0f78472541125a787e294ea64c6fc69cee43b3f1b3436c535582df5bfcd30b103e14a48dc42bce4ba6f827429c770993c50b4649d4729f0c10fc5d6a79bdd982109d3dd7d30474e78b629fc762c8709b2bdc331d02e7b30db758b1c6dcbd6688e9b9d7a55d0693532afae4885d749a1429595c71f1c0e3537f91c93e853c50a419a14f1c514fd3e0acfad326871b1b875e75e05657dfe47429e5baf2be056554c9a1c6420bf0ed9323ebc65ebd507cd3e5467960ea1c1262edb272228539bdb63ec7f5e378a7ea307f5603ff3244f8e021a14e186c6024734d0a7b4e70367140f71b7d2a9d2870984aa7deb3469844168e4ac601e4f6529d4cf26d9a1a45f98be71852b3f7cd30b10c614f1e463a29c7b9053c385beb1b3ad78fb8dc389b4d934aa1fbebc7dc6e1c4da6f5e61ed859c8f23f95df4e61d01c1c838579c8047e1891fd327967dcb578a22e4599ccde4ea3a1d5e8d18f67960ec65f0a679161ccfddd9a3cc8898 0xca13fb1c669cf8c9a295fdd9e7044c650e5797c5fa99d79fdbe1c6df4a8ef8c1bf7a876e79e64e074a14e209c4ec269c7d9210edf4fdb6d33533195cb3356700d7eddcfb41fb6fa73c3cc1ef9fd2876fd97f3c1b78e05e12d71ff372f347d28796e26638fa49d47927d7c71e6e49c1d0a7ec68f320368530e978f9b8de3066e9e281e932e923e6f37963a61d86f9341b92b3cd3e30e8fc93eecd1a38c8b91c73fb1a34719a4f249221d99091614ce494a1b8c7257f7668e322e4871c645c94d85384442809e32cc141e0dba72f1b6fa61a707176f8d37a60a306dc11955f1b204700fc84c36c73ae308bcd33a68532a2caac161c6c6e0724fe2e853c40e69c93e8532a2f929bb330820f8cb39f83e3fb5c3a5394179b70d90f1b6fa62887248c5676f951ec722cdf30db683f171d9c36e55e68feccc0b5649fc4ce93434f58a6f1559c3188c6e062d5a4d0179a1dc6605abc5c93f13da6c9a7880bcd9816a9d274accdd9c9ee8b3d53bc913e180a3aa298c9d88314c6010af343861d8eae49242c0d08a62fd9ce24473cfcb4c36da5d67c1c741f78d8406bb787874998828f7a72aeb307f78dd37d10d3957101511789538f24706fda61f6f3659e820f5c60a8eeee1f68bc337d069c734144348500fa70c16387cb6f3ec63980e2f2e3db2df9d30d3c6db5bb41e7b84c9290ee67dce1dcafdc23df27bcc8bd5b2be7f7e22111) (branch 25 0x57585b07db9743a403c02eab832e425e5675811b1da9ada7aee6eb243daba7f1f494afd8d7faf48ba5f8dcdc2ebd1fbac143422412b0ef48ba599b85d6bde9174dab5bc6e6aeae852dea28ceae8218cc7a74e008c5ff402043e66bdd6b9ababa14a6dfd677c80b1fb17e5f735757429cbb85cc042395baf2f09cabcab4e780d6fe9e5ea2853732ecd1e5ea32cd757274e9abed8e2fe5e030601d6aba4e551e5e93069285397a39d6c747425e38fc6f0eb559e050d5e0cdd3210b1b8e5e3f8b0365b587dc6bdf6e2f1af65ca6bf1d344f8372a06cd36dbad0c667e3f1ff93dcb6c7857c6b7e3735757429cc2b6b3d29ac366857dcd5d5d0a78e9afb9ababa14f6e9dcd342e60c7ca52b75e5e129cbd381d3a14e2d8bfa7429cb48559a34d219f32ef8f4e9cb08dd7830142987ff6cb3d0fb836f6ad96a0c6e81b812107c2a36f61617789d06ebbae1ff12cbe272e1aba1493e509c6dbdba18648abee6aeae8533f04d4a325c8eae9978a34f2ef15651f979c5d2668a5eebe5fcb19f24c5226513fe4fb95e7b29a9ff4c9c387cbc5dd67327a4a5f84c5cb6de1928f3df2cf63c483dd78c8951e10b355d0a64d97b8cb19a6da68becf9eff6853c74f9eee6ae8539690c17fc170b9978f96e7bcbbc55e5e6f3646a74d5911cf7ce1fcb2d57429ee9734775e16b6f3af4bf07f2cb559423f965aae4d97b837e197a5871a3c2d6de75 0xfcd5d3c59bf07f357054df860dc3f08b1e16393d2fc19634d14a0e119c24d85f8e8538edb06da3f8d9601cbdba7a1778d9601e0dd1e34d7e589f2f6c9e985d1ff2f6e9f73db39bfb33d33b6f5873d93b14e8b55d0a7b634ec4475749d5ad79a920cfab9aa61ef86358200e3574e156c505ad5fbe69858869cbee24e7d1215c258028757130455d3dde000539647ee7c3fbc3f09db7f0a5e7961f06f96cb4225f74e6c06c498c1baba14e58ced67574d5ad18bd32bab5e07cd2b4f14e2485af2c91966cebe5bec8706dd3a7f3f1e587c1b7a699ccb46afeecf2d160da7dd8523a3edd7964302c0bfb75f7088653f9c759ae65e7858364846b95eba6d76007a3aba14cbc71af2ef1574d59c6125e10cae3dd978eae853dd9e160dc6459aaf3d9b14c7a14e5cbfee4da0d9169e83783933dbfcebf15cf9a292d99aed4a46bba36e8ca4e35a4d5d0a65e38d7574d59c6157429eece32fc6aec29423fcaec9764de58e78d972674e5cbfeec8b5957fdcab5cc865ff673272a64132bcdbb8ee9fff739cc757fefd8ffdcdfd18cb4edaf4b2bdd14bcd3fc05da2953cb4c55ac2acc52b572631768a572f71b39979a7f80bb561fceb213b6bd595eeb99bb8cb953b0a5011c64f47f8f0bf2ab32b07b2153051ddc3bdcbdba72dfa0f6764dab7383fd1d1bef1a6c5007f5736ff938faff8e7b33b7f4fed957a5ea838f73e5252bee10ef2b)) (branch 28 (branch 27 0xde47bfe1b2b9ca7e3fc251e56d0585bb44526211219789e7b8f83f1f75e5f9fff635c16c35ab2c443bd22e9b85d75dd5d0a5db1b898d1c42be3e3f34c9f43dc2ebaeeae8539770c17088532423eae8538a42f2ece2fdcd0a67a71dc5777218a28f34707f1437fdb7acb51ef2c1a9aba14e636d4043c75dd5d0a604933bae9abbac2b29347ff574293467cc9433a08a5b2f5ab5edac13ee7f0e7ee8539e476a06346b5f3f75dd5d0a700dfb59e5a82bba700df1244f4a6b159a35affc16ae852025b4e852274ebbaba14e0484fe18c9dcd1c78379bf49e7eebba6bb5ca9a3b82296cc32929f673f85ddf3dd774e7f6d478eeef9eebbaba14e68ee0ebbab9c6a6a68e3c1ed3eeeeeae9ab29134770baf09d01cf7cebd35dd200a409f8c10e1bb6b16d9f79dfc72f2f836e86308d7836b98e354c7797d5fdd83b0ed3eeaf3bcbe5ede7ea79106c1488a05b89d7e50975ad60b8abe5107b2c2d930be930fda036f94eafd98b11b05e68fff54bb0453607574d59c6b045208db171989571808c86dab740817ca12cb31619cd243f442ffecfec1129f9c6bb62d596187637b95e5107beed865c5388476fb8d728abd176c32ece40209f82076886fa6bb02b16cb248e8fdc1b74e4273793bfa817ee6948257dc3bbebf7814feca64a0c343946ede6ec57fa7eb5dd5dda88febf23ebad1fda09923baf35ff5aedd948a3cbc6addf38e7b 0xe7d7635c168cbb4764973f8fe3191f2293ff49f633ec653c27ebee466613fbaba14ff4907eb5ad7ecef9f5cf6e4a696b3616bb776eedadcddddda87dbe7761ae778d5af342cf9af1b078e65a4ef3bb798df8cec9db0d73bc0e6b81d83b01b0ecc3ec77dfb9d83b0b996aba1b45f4a4a412d7d4fb4f6ebf7aee0929f719f7a52521190fd11f6bb9baeed63f9dcd1b3e0e4cf439fbb859b0b5917d76f2f6d6e6ebbbb9c627b5dd5a0928cc611ae37798b519efa4c24d066b989e3577574299f29d339339a7e906616b8a8b62f77b67f5baedb582f5baf6bc5575dc0edfd6ebbb682cfd2deb100644c763d7e66c2e8fb0ddf2d18b4c9984cec3ad3266133be9d9e8a487eb5b724a67608a149e40b6e4041d5d0a56d56b5844ffe433f7dbe569d31b597e49c10755bdfa767a29357429cd6e0e6eaeeebcf576c022bbea59d79eafb76c36dc858391f1fdd6a5e6edf71bb8d6b6ab5ac2aeda9bee359c6eeaed6a76ea61d77dbb61afd7766c3b7ac6b07b93657dc3b38d761483dcf175baeedab5f766c3d6c3fc5ae2fa1475baefd03de76335bb163acd0eadcebcf57dbb61c17cbb8720d5dc8c494825697696bde77790efa2dd9427e9b9c887cbc7db5e7d7f88b437374273a343c6e35c61195882d4459d5dd5d0a5f6edb0878d1116d53f583f8c0f8207abc21d5aeeae8539ddc31b84021940a3c84299a852a1a44a9d0a716c6290) (branch 29 0xabec83679084335085434e4248990c77142a15c41b851f36dad873c3cfad6b4e6076a9b69b094023865429becf28c828e9e7879f5a14e5dc321b855943a38fb9baedaa7ebcf0f3eb50d6b429ad67833313db3990661688a8bdc0f1ffae4b6d75a81466064138c883153d5fe02ebbedab6d56d0d9a118ffe0ec84e17dbb6db6e65c5fe7878d385f6edb6302e5ee707aecad61cdeace5df6dadbbcd6bb87576cd847f3b624e7867c16e14756b5742979192d9a342758d9db5f53db1cb1d9c3afce755d0a708dc322ee18dc3b5902ce7c3350853bd4d9d4e2d854d9dce773c3cfad5d392f6a9b69a717d67739d4f7441bd79f5e7ee8eabc33b54d844c6f5e7d68eab86cdeb57876e0deb76b3a13fd9959979cc8330b905458a17a76f87661ca5a0519c24138c8814d25bdeae16751d5749b3a8ea56396b5806eac83e6bf17cf743657de69b859cf2d65a3aa1a14b88f576c362748dc2ce796b2d1d429ca6e19adc32ee182e18dc081673cb475435dd35dcf60cffe7567f73f53990661620a8a05b17517773363313cafddeaed8ee66fbd95d179bedeae1ae15968ea86b5aee967385eafb76c36f778deae1ae15968ea869c3ae190dc33bb865dc305c31b8577dd7a37db86b8565a86b5ab4d09b69baa6c29bc0dc35c29ab9949ec33fc9caceb4f14e8ce64188bee2a2816c5ec58453a3752eccf39f070bd5f6ed8ee5477b2b3aa6e (0xea23f6acb470bed5ad5d2cbb39c07dbb61b427cc9c89f3a7e13e53db3a1328c6cac4ebaaa25657a150d6b5dd5d33e333d3eb9efce3cf24fd4e66ecb437370baeeeeed7be33bf4f7fcf79377cfd149e3e7289e027f53d99c199d3e13893ea9940 <<< 3328))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x120d08046775c2c17a76c07919bf4bbe2f777dbd746d64bc5a6b71bb2a70bab9b8b768b66f56b5b473b36ab25054b1275351b0284eaf29524f72aeadac21abaaa91c20a82562a71ba62422265761a5634d4c691f55236e1ea45ba3a2a159a06c179f9e9d9c589b9a1d9998979695943093189291908f8e8d8c8b8a8960885c87868584838281, 0x2b5f5d5b4ce35c54483c2302e25a58e103613e17605e43403a591955442f1c0f0ee0154d3d3b2c05dfde33dd35dc4f29db452dda38d94ad8525047465753564ed739d6d5d4d3d20a64d1d020cf14301bce1d16cd28cc0913cb3463ca412e1e0b2507c94b31c83f100cc7c61208362a2162c5421f0d513201c4c32726c2c1c0bf1abebdbcbbba11b918b8b7b6b5b424b3b204b1b0afae37adac22abaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a99989796959493929190498f8e8d8c8b8a8988878606858400838281, 0xa0405850984068307828108, 0x23160c179f129e9d9c2110131f1a9b06119a14209915981e0b970a0f960e95941d930d04921b911c09190290078f058e8d088c8b8a8903888786850184838281, 0x20103850484830682050081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 18).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P18

namespace W402.LongestPath.Fixed.P19

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 21 (branch 10 (branch 5 (branch 2 (branch 1 0x4a2943044c7f590ec32f466bd9d2d1c792d2e505a9373a5ac4b93c366dff0136fd6ed75bcf470fbd11c6b7f8bb3030eb469724ef82e6f19e8e9c5bedf5cd20aebbc794e53b85d82df226fae71f1131138c9dfe8eef2e3c1bf35ef3566279099a7bba60a78ee5e6b66f78db2f4ed288bdef447cdb9dce1f776960596f78ce1bf394d3b2affcae3971386eca41e3405e4ae9165e6484d1ae80836b72ed96204d97cd1e2ae8b42408f89e42e8f62ce50531617d626b11db410169a0302d4986f5b481846fa3ded60172575342d15b34eafa74973ab298b11000181729e42f313e13c426ba386d3e2574e54d6e07f35eb3ead46fda802d041146901c80af3ecfd3e8de77c2fc24a8acbb802ddc0656701600997ebfeb7e35eb9333f40f0af4fac7a9f3e365077b3584238db21cdf9487322c5da4ddfaf75fb951619cb4748912e4f4b97a7306f0d3b7fc04d5f5af5d6c3d1b7ef446ee2ecc0c3adfa5c130417168e5c5bedf5cd20ae7bc794e94efaba1df5ce26e5cb8aecc0c71d4d59750bd1d9e5c7737e6bde2acc4f2739a767a65878edca0178a8abddf6cbcbaad117bd688f7b7fb9c3e6eab60596c78ce1bef280e52fc98a57fe57dcb89b7769483c6f9002f2a948b2f3204a4269e581b7b9745310277be68815a45a12080313c8d51d459cd3185903c2464474e59bb80c0baa5e437ad560611b2883b1805c8554d0b4571d3ae 0x26ad5df5a03559c577740c08f205602fd3c99cc4f9cf884dd46dd57e2572e4aeb7c3c81e4ded7e1546ce59a30451cc0b8046cfb653207967a9f33e732b2b772cdb20656701d02dafc0f85f8d7afccce40f4fac7aa784f2bf2cbd9f0c5875a283eebb0d3d3d1aa956b56c5c579c995203e77868f21ddc774161a6956a56b5c773953c0b8d3877ee8971b644cc4d5ef4c0729ae6be9ea0af380c76b97f92d565aeb99d1b1e36dcddd3d6fd31d56b56d5cbf9c571679dbfe43b3ae4f46b795e71de3d216b93d1a179c9178773463ba0992a3ad9d3ddb64e727d522bad4720d79b9e4b45dc992a03f7979faa3ace98db1bb9c36e8b98f06e9eaf898b28dcadf5581e2b97e8e14715d315fa99195bd5c572ff9648d9c57eb9ea6ee1e26ce8706de04d1b95bc3c572fd1b28e0ba65ff532e2b7ab82fcb25cce5ff2bf52e6731d1f91f85e63d162dde8c4d97e5207e70fef6d077377734c58adeae0b8b25ccfd48f3987a3751bd74ca55bd5c172e67e59ea78ce74ab72b7ae539f96196e1b7a63701840dc78c3c53299195bcb95632b9e5d16751256cceb72b193732e48dea456f07c730fc6e030830b971bf58f7f316073672e48d76c5cb7c0fc970c1c51ed6fc72e72fe1ee5799d5cc73558e70c706bcecf0f8e05bb407764371ea07e30f1878bb4063a72fca4efc861b90c22ce1bbfc22eff08bbfe3056a7d694c6e683a140e9623f) (branch 3 0x984ec60b5fc3bdc746eb2741cd77f518795a092351d68ecba6568248d2c2b8abb2e58ce5682787e8d5c760b88dcd40e97f0c4d1d55d83cad477a3c2e995a09eb12cab9abb2fc39633827857ab39c3f395e7ae6eef39720ef73d1ba0c2179cad041e73bbdcd2ae6ae8b8267ead7e7340e762374a2c344bce568261a031f81e8979d9e18e07e0c7f261f20fc61e01ca8c3c3ba02e66eba7cc3750730f7e81904c7e30f173b487bf40bccea256c41258341377f833bf0bae9fc22af8e2ec20baf72381c62db23ce6f764c577d41b3986f15f479faf5fae61ac5ed32cc34af6af8b82a5986a5bce599bbc2dd77062f5046f3587a3d72dd47b9b974cdd05abdabe2e6e96f39bbc6bc2fefc874abcabd2e1acfdb8f879c340f56361ee957c57d5c35136705faddd9cde6957a57b5c179f8d3b92074abd2bdae0bcfc68cdc7a4c6f6e1658e8f9eb387e9d81f9c3fc1e27abe75b39785f854b79c172dcb35b0ec18de19606f62957c57d5f8544d9cb305fadfdf272c52af0af6bf0a82f3f5939628f05ed5f32fab34c55537854b799d6cf85fde18de19636cc7bd2af0af6bf0a82f3f59bf9f7e431d1ed92bcf8fa85e07b768f6c95e63dbb6cfa7fb072c08f74abe2beafc2a0b89b3f5badfbe0b68ecb183dfd3b173e7ea2e996d5f55f97e151ace0b96fc9aee1d2af6af8b96f3f0b1ed6fd1eef7cc39bba3ee1f8dfb8c3c2fc2b389a35 (branch 4 0x76731bb81bef0bce0a899ddf4c6ee345571b5e63dd86e9e339779bb079f8e07e179cdc63b2c1e2e98fc18de462e56dfdfabe130877c0ae898df1761dd04a92c434ebefeed60f70fbd57cc793b9cb7ea9e351354d3b0637c6540a3f3ea46fa179cb7137de17c1d952581c2f3739f62fce7ea7ec18dbdc2ca837d1842f394faa44d559c70c6deca90d6d31eabcfd53c68dcfdc82de3b2a4b10d1af3f54f1ab3072a053339507e387ab6461e2ef50eee800e0f0ebb9e1a0796740ee437dda38ce39992a4b1042ce38bb0dd8535636970b771cdd59e39f7418b41772ee3ba0d1694fbe81dd059fce61c8137616cb37dcc9d735fd67ed2fe3ad94185e39c7f85e3f15c862f69c7dbc4e9da59fc579fb9f6eee5cf59f7d077bd9b3066e7f8bf48fa65fae7f5d40aafe0e028e06821dd5c67b3aae4278439157f07038fbaae44468a38e39ce9788c51ef48db292de95a225f099b6535e33869dc99729a69d53dcbac1cb122ebc500b48b2f32d42500d45cba9d881245f3452ab60b425313c94512859caa26a02c210c0895a5031490d4f905dd281844da2af23fe49ea605a5213d2956a90a9d4e188fe0319e627d108428ffc82ee97c4a8bc8ff9696a403c67db3dbfdb6a20e9411449013e74c3ff367a1f9885542dab032a28072b817c1fe31e2118cfc4fd6be51e67c7ffdfd3b08250ba4489727a5cbd39837844dbfe0245fa8daea3 0x9e891f7a224f174fe061d4ad2969b00a6344de2df6fae69054ede3ca6a134ea9e77d7389e95cb8ae9fc0c71d4eaca805e8a2f2e291bf35ea756627969734cc74c6c78a254ebbef52db2a8ed5a22f55d115b53f73857ddab60594778ce1ac394d3deab3c93b971246ea8483c4a0bc82d22cbcc50122726434a72eef6204a57cd16aaa05a12d816a27943a280b39554ed42fa211e089fc99d3a06054130d536ac0c223d16f4e405cb7d4e8b454cd3ab29d5952ac34de08aa06c013d3c9e6627da5f5121d1236afc4a9bcaaea9c3fa0f90f6fa23f2676d41144e003c039cfb334f8be51e79ed2cd8a93c99d3006541009815d7e63db6f1df278ce7e3ff36782fa21eabf16f41050ae446c22f4f446a6055445475cabce3109f82f089128b611a95475485c4f9c27eabbb26bed71181478ce2489a320fd2b926cd53af389e16acdfd29119e892f2f12a954b54c5c39ce1628f07df89c0bd125e579c2dc9326b8bf61ddd1ae2f1f314a817a25af381e2c14b8cc2612609cfc4e1cd49b9d2991984c2af3f1329b195e66ea72634f7fcff50ac7af8e8996b451552ab607910a29d15174c887b7c3aaa4aa8b96be6c8773910f18f6fbb877ebfe9fe41f8134505510f221452a29ae9910f36430aa2aa6bf5ac319c887b7f9b1cca8b3b52b89e0c746a0179cb52a14512a4aa795459d4ec3199d5b3dbca8d148a9aaa6555675870ee675df))) (branch 7 (branch 6 0xe317e731a9512f39bcee8bf5ddf27ff51778ff8455207c706a6025412b0730f7cb8a6ce18874a9dca8028d578bbc2f33a9dac387643bb62e5bfc7fdf6b10738550701579d9e1f1c0a3f063f92ef907e2ef00e80ffcdd137dde3fe11f8feab83561745fe2e8bfec59d7746d4230e2e8faae9ff58375bd67716d5c0e61ef90cf83c8345aa2dae9906511e2acaadae3cce41f21ea2bb1d580567fad11345b55c0f45da2f2e988791c6eab4ab8bf3c88f3f36f90f437787fd68ff5bf207a2e517574c423c8daab4ab6b8f33f23f2176717398e8fce7ffd702b577a3fefa2e54440ad3ab7ffeb90dde1dd06d48f9a2ec46abc01baafe401675bb1c66757954756d8f223f372b7fd732cebbb7b6a41506ba7547fd7a13bb1da91f2bccea8eade238dcffcbbfc6dbbc1ff5cc1c6eb94273c0b951b508c38ba2b06ceb1c3bff08098d60dd7ee80aeff5e3617fa7ffaa1f95ba01fbbef0203587906805c9c500e385d320c6f1c4bb08aaf281ae418e25d84738e3c93cdeb5fec1581af3617c7e7bc02803d00a806ba63784557940d71c4239c71e49e6e2f0fc8f3d47797918b077573bff9995e1cd8af33ff9cd79d9ca8efd60fb9ffc1c38be9de055ff03ac7ade02561ffdf5708e71243cec18d551810a540d41170f6721c49e22555e680440d41320ab3ada43d99d52788dfcfbf218e8f75ad79f19286bcfffd5e3ea8feabcfd83100a9 0x5035045c490f67e23c7c86bcefe19f0052a179c497671efcdf74bb9cd79fdc9035e67fe4c7e01d7ff9c6bda846140930787fc0cdd66b8e1d04f85ba0485d7b920a0f5dcc3dda1ce11f6b87aae1d0106391d080fdbc70b84732a5fc0fd50ab84733fbc3181ba463dd799035e66e73ec5f9fe8203079fc148ecd7c037aa385e72d26d5621c7939ae385e6735af33e39b6e175ce59e18e387c060f26b5e7ed63e1cd6bcfdaea839053c766b8e025af5d5c433f6b1f0eeb35dd0bcfdaea15de1449ad79e9153471660c1e4d6141e1998e5df5460e11f8ff8471ff9b508d7471931521ff9a71932e3d439fd97f4efdac1de4d92bcd7123b07fe66b890ef43c373863b2b8e2a71079f62fce72bfd83ff3367fe1439b05e1ff99afff2a719adc831d95e6b1c143395e24079120b07364d638e368ead7bf5f1ea3ee435d02f8fb90dff9fd388eec051fdd05d78c37516317b4c587145d6cc5d6eaef3d506ccdd7ee82ac82830f7cd4871ff7cdd5de71e82cfe357717f72d375779c61babbcfba0779c68312f8ef9e800690141e071c8e70fc60c78a2ffc03a2f4f00802644d02395a284f2b4ac48796915502b95a502e5a2f95a532d3c062ea13cad142e5a2e5a455e898be72d3d55e03fc153c01fff30851020848614205d0305a43535d43b15d03030207e798997a81fabf8944392f5bc1e2af04a05e81045024024ba62af2df68402a) (branch 8 0x12a18bf557af45b9c55e89f2fe03f2dd17f38d339cbf1ba349cb77cc4f046e804d01d4203d026814ba613f44caa50850a5f954aace13f01f44b984f046e8179c277e4f1af3335e662a303480e141cd9c55b581c67f2e1b4724e1e80ce13c3d05f901a2f21f29851118838610204d0285a42d302a198aeaa81810373cc4c2540dd03e250ee406a483f96d0275502280e02eba7d55e0915283a852fd13e252ab3f13f01f2a15181f00e8507367156b7076199cb745ded8c72709dd07823505f44d17941c3c27408a04ae984fcaa015075095f9bc039c27e89f2abd1b0e955e5075c559f9be190874aaf283ae2acfcddce18fb868179d49dfe7e7c874aa32af2e37cfc4fe235ab3165438bd407f343844277a326307370457ffead322484a85454b8aa44caace2af01f9061e80f4085d3225421425700e7e55e8917879f1c31839a484284c54b8aa01ce2af4498e524838c209a4e196f5b4fe1230ff00aa0bb9f3d470163ff8bb940c954a1a01ba87643d675bd02667589a81ad5556c89806557890a1098c24eb6e338ae66e283cfeba0ea06fcf90abffd20a3c376841ee700c6d955fe0f8b73f9c176b0b804d02f384236c03b59e57793daf068bcc785cd81f0f5c4b22f3373faaa720bf8d74ff83ab6af38db870d79d983e2e1215270d01853c321aec38682ee03c3384e449b88d21b05dfdd3c5b3fb9a073ec45fe2fc374b9a0 (branch 9 0x73ec717fc0edd3c5ba7bc24b815ec66f02cd206208e7bf7dbe8e5ce5d9203931868bb683c59f3fe1c506c5cdf448f7d41b1a923a84b83c7cfa94108103c092f503f92de41282316c08be4b7904a62d81268432a21c96f208a2316c08b8b60486738b604f5ef687f0c4d007df6f105d11377e26824a261e8294155d32f433e4b9a944d45572f79126ace19f45f25fc8da1e42f4eeff3f95d8bb8e72fd30bc731c235f983760cf4d65377653e3ca783d78bbfbbf1345950f0f0d5046824ba61af5e888a1ea24bf51113386bc67d7b08d8cf217a6ece6eed08e3883b9ebc61f0bce1ad87500f6d41d67a63a3d018f21b0a3d06a194333bbd05f1b5f28ebd2635037dc5dbeb9defcc93b6a80134555590f45ae56b85a07cb5415f2b5c26996bb6b09dea25e559e56b8550f96a82b96bb6b095e872f672d76d610bc87a8bd541fc59869942acaad2e219fa8c167b63a556943d72f67e41c5a06903fcdabce5ef9d3a543d44570ce7ebdffef1af3ac3bfbadb7779b5d0f063113df9ac8956387287a09f2334148657c8cd30cc4491544b91951486570cc8b9c33e4bf225dc31889aad49b225fd448310f413e4668290caf919a619888e448aa25c8ca8a432b86645ce19f25f913e08daf08907a09d05174c8aa28a2ab9ab3f25fa2b82786314355b87b85e722fcf274a8a28aae6acfd16ec843f9b567cd83c979e1b421145e7f36acc3 0x6d61786e0aff0f719cd554b73ce1f21af3f9f50d79e1b6b18c4f70f71f3d539cc5eabff9c3dc7ff20faa7055318b1bc5dff378c23ab81d9c0e87d223f20e95175185c88e7e3ed6c790fd3ddaca8d05c8c28ce469675849a799d4fbd11bf8631728063fcdc332f30dbd170fb387d22334f0ce7f3d47cdb8979d9831cdf7e61bb41f3863a381f8073e1c3bb4176431df6ec86bfc5f176830f41535f3d403a0c3d05da0145d318c149fe324d0701af1f30fcc20f7fe6c360e5ce44669c84fe320c634a08c6c2f390934958db71e5841af3f9c2e0bceba9c82e231a3fc6c83fe1f0b9a4ce424d2603586bcfe79236bcee1cc31d1c2f3c3c9af3ad158431ca4ff94173fb9664361b470fc11abb4187a0a9ac321863a2efb1283341ff23f4f34cacc3e362782378767fc785f9b4775b634ff8be8bf60722fd8764777628f5b547f30e8e7f2e8beddf8ba0aea9098bd059fdd9beddfd9fceeffbdd4d68a9aef9ad037a5ce5dfddfddfbb3bb147adaa30964c62a75aca0b9b6eda9fdf8f890f320eaf6a5757c0d3fff728bd33ab4e8c9c3e6ef1a9b0cb20f34e83dc9ae44a83f1a84b3ecd76254c6a129a70028ff2d5c9ae4494826a8d424b9aa35094d386d9cd51a84bc1bc03e53186fec5cb63e4808cd087d7b71500683cba74f5c534e065045195c25b6ee29a79f9ef8f611b05e42be0340b163e498654e720eefa807f7a6bcf4c038)))) (branch 15 (branch 12 (branch 11 0xdc81e436147a041baa0bbe80d07c925b77d0391ace63ea92635338be63cffac1f5ab945ed4c6984007a287283401907205da0d320c7a406b06a9140a18906c570c483a6212a24ce189074c4217ad7cf5c50063583e26b9073907058d3f1f69f5e54a80a812e24cfcf7e613a540540971267e7b77b63d27796932b2f3c36b6d8b599ab0749de42ac031809497009f13ce3d8930e9af3f98ee92b7f56d5ceee96b7de93bcbc4fe8083181117ffe086a903d03791ea0a43d9f63d4c3d22a8a7249c8f28cc490f2e2487a69e71243de25e8aef0c6047524a407a0250372294c24436b1545224415c488322e71220f8f78960096bc21b4a8a28cae69e7e8bf376f0e95145195cd3cfd145e18c50ff19386506722cd3c3c9af3f9f21af3c052ea70390ce8c9146f245aef1698c50b83c8f3383e8f37ff20ff9c8b03401841af3f9cdb92446bccc170c31f5c8b3a014530c7239ff837628e5c11c0e51fc78fb52747c1f3fff3f3550dd1fbdb4f384e13f418e1f8b698026d120a8052181a008d2e068023536a29cfd440d0046bc6dfe9eed5e61e8fd4065d336941947d70067e6bdb574187a3f501974cda50651f5c019f9af6d1fcc4fd452afca0cb9b59eef2379a7709d2afca0cb9b59f9a3947a8d739675c93947f7e3b63329d1f1d8d5a0fea280dcac507e585d32c400a3ea40b9621b67ea2352c7b6bc03ef4e51fdd8a747c7e35b 0x1e80d41f5d30028fa902e1b67ea2588d7b6bc038f7c5da957e5065cdacfcd7d7e89d2a0ca3eb8033f6d71f78e950651f5c019fb6850607356139fb50fa7ea179d9c4fd455ae20ce51fe45b36b8064e51fc7cf8c274680406d0070fea36803d14e841921a61b120aa952180335c01a0212a29cfd4401a0210b6803f8c78dae530728747f7d143d082842ba762e5a295215225cdbe7ea200f1b794bb89ca3f9014e8f6f0f452a10ae98a5485489736f9fa886dedfe52ea94963ffba814a90290ae29cfc6db559914281cd5037a2e7ed5e0c3e9fa2ec5bc179e1d35e75dfa8bc2d8b787a2f0a40e3dc42bf07e0d471331607b17fd3492052188b032e22c0d14e7e7b3540de36bb871ebc15a80a547147970367e7b357915dd89c7bfc54a6f6951c51e5c0d9f9ecd5e4577ee1d2a2aa38b88b9fb57ddaf0e951551c5c45cfdabef0e3dfe2a7c9137b600a9238a3d352e6a81b3f3d9aa24f22e1e48147b4a8aa8e2e22e7e7bed577dc22b1ed2a38a3cb81b3f3df2291c5e6667fe45a62d7a1e38bca25cc43ef1a01f41ef197c69ed610a418885b888e047f7979f040bc707d07b87ccbf3986d9f97f51eb900453fc393945c3e70fececbcfb4356a8e980144148170db3801dd8003da1f23553cbef4e80ea20a3eb8033f6868999b9d01d2a20a3eb8033f681bb0717d5aa3a7cba862882e6867f3d4796d44bbbab2a295de0e956e57) (branch 13 0x45c133f2c3a3717450cc882ceba116e67559e12cf4e2feb4f984cf6d2e2f5a5f1773e5947caef3e627e5d79e184b74dde5d79fdc27374b7e5d79bbf7b6ccb2ee549bd5792f94e5c759e4bd2ad8ae8bf39826733cadd67074ab62ba2e099f95dda8e956c5745c133f2b3fb0728c1b3c52ae8af0b96738afc2571dfa46bccb3af333be760649d664e2f28973e36423b4f975745785f9ccb39f97f5115f84fad9a717944b94aba2bc2fce659cfcbfa8f09c63a0d45238bca25ca35174578cbe2cd3735b7e732ce669ae9d1507cbfa8f09c3577c7ffcaf3befd8dbef22db17944b94742f0af990c59d56cb799a6ba74544f2fea3d66fc9235e77c7dc4c7952bcf8c3ab18bffef16e5e7c7de35e77db3b387f557f5d138bca25c11e38ed2af8a18bf399662dcfcbfa8f5cf5be1e34e2f2897315a55f1431716e7e5fd47ae7addef9df1af3e3139115e7e88ffc26bceb90e17fde381cbcfc1d7b3a717944b9b400f5701d3e5f5701a866dc91651001cafce66867e5fd47ae6d003d5c07e5b706038bca295105165c0ecfcbfa8f683bdd4f245aad01f5b3c59f66ea4038bca25ca5441459703b3f2fea3d73da1f7138bca25cf6d52a0ca20b9a19f97f51eb9edadbea6fb92c63e8f75dd79ffda58d79bce1f17c1cbd1ecdf8369f9f8f753460c3ff8e340bf39cfd7bcf7dbe5f9b5770e5e8f7fb6818305e7ebd2fcda75b6c4e5e8f579f (branch 14 0xaf7dfb9aed00c6a88ef9d15501ab678f23d82cbee593bc397a3d9bd7e739faf79efdd89cbd1ecdebcfd7bcf75a83efbf70d79f1b5e1af3e3872f47b37e0d67e7ffdc86b98375e7ebde7bedf1dc1af9397979faf5db1d51599b6fc7cdcdbc9cbd1eaf3f5ef3d77ee1cbd1eaf3f5ef3dac03944b878aff66d3e341f7d07cf51b5e44b49a830f4176ed170e5fbe762a8c76a137628ffc7aa7ce0eff8c3e2ecbc77d6bbe82ef5b7cfdf8be6effc4eb81b39cbb17944b9033ae87ffff3e0289f9ffcff0d3ddf8513b0992da2d434d74ee261aa267e5fd47ae783413fd38beedef3d08a3db451acf3dd128cfe46c67945dd7107b68a35e77776b5452381bc1a06fb07b02f3db451af3ac677baf2a2959e9fad3e61db4b8bd68659b33f8e29ca06e7f306bb20dc333b3ed63746b0345a8d72b672b41308d20f2e3a5ce5d5e65d25d5e6728760e5df6b5e6e70cbbcbbedded66e3c05e6697bab67775cd2cf1072e8fff6b1bc3580bce59a8afbdd3b514b44a853660dd9f6b1d31ff87de3f6b769cbb17059991be7aaf44fc71857ebb2067237d8d883cbe74d799669762ebccdc8fb6fe59839762fe8973a72efda72ec5e51c38f8f986ffd79f9791b08397579dd89cbb175e6e74e5d8baf3bb12e32ec5d799ca3877d39762f2881979f97f06f989c0cbcfc1afc766a291cbb17942f334d7f2fc46d2f22d12ec5e50bccd35fcbb91660e2f 0x28f9874e3500fe74ffc45f8a72ec5e512e2fd77d733f2fea30839765c5e776272eaf3d8c803bfa72ec5e512e2fd773f2fea1c6f4e5d8bca25c81b6effd7ebbb77ff9f97f51eb9e0ceb8839762f285e7e5fe74e065e787cc6bce2ff7ba73245a2901b014d037d66072ec5e512e2fd773f2fea3e74c7ecd79e1f31af38bf189cbb17944b8bf5dcfcbfa8d95305bbe2cd38bca25c334e833063083bffbf40717e1a3a0bf4187a0bbd05fa01c6193d864f5fa02ef7fe3ba4d4777c3beb5de71f1e8b6789d0986762fce39ad3767bf380db87a4bbe8492d1134bb17944b930b7dd979c6e9df1bb4fb154a9b74d2d3d3c1e237bcda1f6282f8c713f78bbd663eec05bbefaad71babd22b9e9f49a731f52d460feefbec5f0e7ff39f39c7ff7177ed7df887ce4fce5fb43e2f8e3fbb1c5f18eefdabfd671bf87b03fbbb795fb03f63dd8c8bc6fe1ed762eed78e7bf916efb57ed0ee7dad260bfbef9cff8ffee37edff667e72fd80adcf7fa4d471cfdd3e2f807f7328f17c7ce69351ddf69df7df7df62f886befff678ff8980717c7fa0feee514a80ffbbaf3e3ed0b8bbefbeed9d0d62f8f9c07f9b2efb5f7745b8f7d22dfb306efbee36cef9c9178d907fd5694bfed3befb8f7d22c71f7edf1fe3f1bbdcefbed14a3fbefb1e45f9cbf6ffd8aa3e377ba4573d3fdfb7b4a8ef6cb7fe78ffeffbf7edfdddeec7dd80bb33bb017aaef3e48f))) (branch 18 (branch 16 0xfd3e5b68e60af9c778ef2fda1aeffe705fb71977ed5f8bb8e2f83c7d151a7b1634e3f1cca889961b84c9fb3c6d236ce843ca946fa39674ca91cab97256aeb15ae2b83ce548ac0a407239375a6361b3bf007a37d1cb3a639572e4ad5d62b5c57079ca91581480e47acd0348b6c36079528d346f5d32956f5725c571ce60540293fbe31c75cdec7728bbc369a9e4d036206f0f472a3aae9835755775c159c572901c803e930f46ca37ae994ab7ab92e39cff257f952e361340debce526bced85164d073aab7373f7f7a78db03c5746ca37ae994ab7ab92e39cc0560523f402e278f98e7ef4c3d1b28deba652adeae4b8e730158148b89e78e2f9077f8b4d0360dbfb3b1ced858ae53f7dc3d7f639fd96c1b7f66bced85948e6ee9af3b61446ffd9e3721baf43d1dde698e4b92bcc14b82a6ece0e0a01c8e4c5727160b0ebd3d2f3d1dde692f2af5052e0a86b38e60e0a0370f59a072c5698e55c95d5707980e5dfa66834ab92baae0f301cd9c933417be78f8fd2ec9e3e38e83b863b85c716a0a072fbaaa6fc5d305afd7517a79bbb421af31c8bd3cddda10d798fc1af3b6178efecf1bb8de7b3a60a57757a5c359cdc00a1c9dd6c3bf4d2af2af4b86b38280dc3e9bbf7b179b0eebce0ac740ee3f41fbfdfdc75246b5dbb1c6bcc73f71dd554daedd8e35e6f4f3fb394e27a6520f07a378fc1579814c351a1c9c3794e27a6520f (branch 17 0x2e7e3534bcc0a61a8d747a3c6fc6bce3576e1af3bf1b3278e3b7ee5ff76fc47ace545e6efd33415e7f724f5b2af79e3e2b0d62af7efddd9bf2971d06b48f508f470de534abf2bfae10cc06afba9cb43edfdfd9ca707e23c8be9795e60531a1c9c3794f47e795e60531ae935e776e1af31f4e5383f1e979ce358e823c7f786135e7c63b7e35836dfd9c3794cdcebf11f9bbc8f6730290374687270de53373afc6ef3981481ba3478f299bba3f0fce76c281ba346e7cf3738fd1ced858d3994b8e835dc37ea8e1baf3b615eaefa235e67c5fd9c3794af31c9c3794af3ab57f8fd9c3794af31c9c3794af372ec02d7103d37eeecaefde1a61f7f7f7a70de52bcf8d459a1bca5798e7ef760541de351c3794af31e5171f06bcd13344c91f7a4f1bf70fe8bc078263547e540ab41e10a20d10d2afd1200d70e36bea80b84006a6bcc06627bdf93b9fe9fffaaa204216bea82b842339cd777b80a3bc62747fb5f5405cd79c2065fffc38806ff3aa806b3aeb9af3b6166b15013c7e2838024112bbfc83cce33520e776b7fecf4f8a14cf1eff5d1a9afa5ca6b3ced85bf135e76c298ae69f1427e330797f9efc9cced858d39dd13ff67a7c50a672b74bd4c6e7d0ae56cce8e76beae997e59d5a82676c2cad7ee1af3bbe0cfa3998735e76c2df439e6777b80a1cc7e87feff958473493c6e82de8fdf5fcd530b688104842d7d5d1708413 0x38d4d757ff7d8fcff63f43d23deff75f82ae3562f97ee292ed3e287a3a51f92afd1fe356beafcb8d660090859e9e3bb4f8ea49e374a3f412d7d5d1704ce3557ff7d981d76dde81e47e83f6927fe1e9d124cfa3f3c8dfe5e7fd8bc85b900fff2f216a4179c6a6babffbed57d2637e47e8579c6aedc31d5e7664c747bd7fddbf17be63a3f438a9fd931d1ef0f7aeb7e528efec778d55aced493bed1fad7d5fd708671a3a3f5afabfe501675d708676c2c68e8fd6beaff94059d75c219db0b1a3fdfdfba3bfbd7cb57dd5a5abfa63b632b747e1fb3fdbcfe742f3b616343f409216ef41fbec5e31d76358f15b3261b5a47e3b17704ad0475fc8fcfff37c8fd9f7e8f3004842affefb07f498ecac0dccc7e73b616edc31dce56b3263b04be5cdc004821b9f3c11c7f88fbfe836f979ced85841cca51dfd8ed8d4449769b947b780099798fbf7ba1663ecf4f1c04c6ed79797698341a0265e76c2fdee9185ffd8ebb5cbb18b43efefb694c1b1a2e3134ad1d44fd2ec4dd1f429e37fc7c70d0210b6051052afd10a108cdafaa0ae339c2135c3ff94f1f1c74340b6051052afd10a336bea82b8ce735c3fabe2a069e3e1b546667358f4c7fd026ff43419aed814404abf4429aed7d501735e71987f76c8f55d27fd026fe82eeb76eb2ed0d066bffb07cdb02880957e88535dafaa02e6bce330fee40ac29e386836c0a21255fa21c3fb5f)) (branch 19 0x5425c3fce330e23a2de88224f1a104862d0911045a3d1d1161fdafaa12e1c60587f9c62a9bfd30908343b6051112afd11605b5f5445c3f81738718c7cd47442b5f5435c38e70fecd3c7413491278d0828b68876bea88b87f02e70e26624ee42ac4433c6898f445816d7d511702e718d7f7a25ef9e38533337bd10c1f3f31bf07681840589a33d27b039dae41fb02fd338cdf4fb40731898cf8a6f67d27fedf4fe39471eefa37e0e9c5b21716cfef0d58b64f6073b5fe55c8be8e1aba7a71ee47f47a70d5fbbf061ab1ffdea631ffde9bf0599cf5f1ce39e3ddf47a512445de248934a5aa63d9aa256b45bb5f54b5c0fce28fe949a52d531ecd06976c0a26255fa26c39b5f54c5c39ce07cd2fcf061a5db02898957e89b0e6d7d53170e7381f34a3d31a52d531a25fff7d6bea98b8739c0fd6a0faaa0d296a98f66aad74f6863d4ec9a52d531ffb5686956c0a25a55fa267f4defb74aeb81f6bea96b81f9c510e6edcd448c9ffe8b4ccb70894eeb3ecd512ed7d53170e7381f77d3db11acf1d9ea6225ffbfa9838c5579c0f87352ffa7f31b1f9f768976bea98b8739c0fd68b5f351af3c3e96ac8ebb34ff763b031bffa7b031b6c03d818db605b03153681ff78dea623724e1a9679db0b1624d9a78646db0076fa93f93e938646f4f641ea78adb0315ffbc3bf3d4badd5bd4c4af3d7f7777d3d06358ff625ea5a8ffdc7e9ed03 (branch 20 0xfa5fa23bd3f34586e5d03b86e5d10a6f674b1131c4d83bad683deff6ecb1d686c2e3f3177e8bcd5ac7791747f31c355db3d50258ff7377976831de71a77cc387d2bbdd7cc39eecdfe3ddf49de639bcf4fcc7fdfc5ac353b81cc0f13bfdf98e1a85d1e2d586a72316cd99ea7dc4f749983bad388c45d1ffb86a307cd9b8ffeffb8faf8e760169128ca21bc4c1321ea71f247db1e91f137ffc6e5bba9f33452367ed7d54f2a9d9344cb3aa6a9d89a18ced85eeb5135b026faa779ed6b1a1eafb27a9cfba9f3347db5f5505cb5ce268d3bb9a4a337ffa2d3d2dde6bebed66bced8577e9edb8d609f039ea71f764e9143fc3d7e6540f2b07e85dc97cfbad6a7be65ad4dffd3d4e7de9d4f995e7a9cb4ed3d4e7dd4f995e7dd6ad7ecd3ec9d27a753e67e74f53e66d7f0e9ea7ccdafdafea7cca4500e7a9cfa381fa1cfbad59a638d4f99c3b6bfa9f33da01bcf6821f09769af3dd90441271ea71f76812df75aaa7493d4e7d96bdd6a3e7ad5efa739944a12e4a6568cc288de1cf5a1f766ce8e16b667ad97ccb9fdc13d68fbad66579fcf07ad8395e7a9e6eb5396b53c159eb47decd9ad66579db0aed3d68fbad66579ec02d7da3f655b87f69eb47decd9ad66579c6b0e9af3bb51af3e3c6b599ab674873ecd99eb65f3f29f66c5e757cf89fbbc1cfb3667ad97cf1217b5544fd863d5c49eb47dd6b32bce272e0bced85fbb9a8b1a3 0xafd427ffe8b5165bb5fab9dc4edc855f27d739944c6069ba092c43744c9325f8ecb7292cf2d642f66c45932340b019b2622629d94dca673f89cfe2e52867c6d05a9235badaa16fc2b9c71c20074d86ac210b88ae7061ab307ae63f5d1adf71d750f0d576feb7085d81c72f1851782bce61aaa3c347674c85f32838b95dd840b78796a20a89b89276a17bd3ac50f2a4e29aef7ef6fd8fdef7ec70df358ac0f45546a61defdefded69e3a87c5e3b51a1df5ca2706f7eaae5dce3958766d9a2f2cd42ab7ab20e0095ea209aeecac7dae2cf02f8ad083c5b9678156b8b2b76f3c5e2a8396ef0ef8fc0ad3d977b32ef816a0f0b9c62b778e1778d791ac9ba816e43ed0dfef179d5fdb7900ac37e187e51b63567aefaef2cd2e3be106c00bbdef027bed63040756e07fa09a74dbdbef50e205e6de2833b75006e79b81cea483e772f81027ee72114eff3580977bd7ff3ff84bd9b7b13f81881552207042d3d228cd894059a422b0df8755c355fb78a4338bbb0f5bb250b6ec0adfa4b376320384ed6e981a06d61fdbbcf7c5df0bbc5db07adb12855bb7e62ecdf79e6fa4393877ddb676db727d5da0397cb1b7a645ba6f487bcf13be33edfc5df0baf924c9264536f6042df98423c8975fc8909e3f4cce7411fb78bd7f226999ebf631dececd07f8421af7b1f44776f28adfd053ef4415d03d8ae801c8b55113d00449d7519aebef61a))))) (branch 32 (branch 26 (branch 23 (branch 22 0x329a0bf203c5d74f5aeca16aa3d5f6fbae9db5d93e7348283ef013ca7a938aa29c9ed4fafbae9db5d93e733101aa5ef3ab95cbae9cb5d93a03918aa585e8276fc8c89e47d91aebfd06e25bfc89d74c419d8c9613d9dd76203b1f2cb8e7f85e1e3bd4eec4a59b908ac2090363953d3789d1e5be9eef79f5e9b1fe1a772775d4a6a4ff01c25bd09b2fcfd00b93baea4357ff57601c20b02d8111b7d1f3bbf34ed858ef677c4bd162eff0df393baea53969040bd5bb2a0672775d486a200b93cadb038ab7bb6905c7b6244b5ec8b26babb72775d4672d255681c4010154d267a04059898ef677d0fc7de898f68abc9dd7521b77fdabf8940393baea3376bfdc97ac30f1decefaabd1bc93d61ff47100f001c03cb7d31decef88fb57b6796faec8cff57101c006669171decef9bfb43c97eb7e872337e6e29f53a81af60e21fef1d9d7cdb794ef3687bbea77d7796695575632c2dbbdefbdf6b042580395db7fde536f6e57bc8c3dcb87bf8ee5f02be900a77a2ec00ba05bd7ff3ff81bd95fc244030382089ec1466dd4059a403c854f06b5f6f1482f16fdd50dd90317e90fd4374ded167edde7be2ef85de29a685f988337de79be9074d0be981c842705ba6f1424f8bbe1753a13837d737543eefd306f3a81c853cdbec05dbc20ce547dff21a278fd35b40ce4933be5cfbd9024d6f5fb1da711177f84dfaf3b1f42f740a8adfd03 0x3ef440ed7bd8ad20721f5249d2086aee506a08ca6821c9ef16fdfb26737cea1d5b519eafb7d737ec99cd20ab9bc00f29844d6a8672795d0be9b998add526f3ab95ca2efd9301c88d5205e8056fc8909e5a1913ebfd052247f902aa20825b0d2c257db4165573fc2f0fbbdbdb752cdca9552c4c75ca9a23c0002aadf4f77bcf80cbaff0c0359366b8ff01c241d55b2fcfd17f4a6cd3dfeadd0384920448066df404eefcd33c174ee23d4796c2bfc349dac6ce514454db4d951676c9b34900b9335281c578dd75287bb5225af245933aad7a14d9ca2d680388820239173d7a02cc4e98c4790f687b7c66883b70d9bb3fda77c4ae1a3366b7ff723b5643eeec4788fa1f9c79d7fd1ac06d02f0166df4e8988f41f04f5df51eb91d7fab5816c05e455edfc47ac7a9f24f17ccc75bf0d60f06d362e547ecd06b7f7f4c3bfe8df6fa65f94bfd5bd1efc822e5fb194b7fadb13410effa37dbe994bfd5bd7296e2fcc682dc5e9e1283bfa6deec4d6def6f078381b147ecceb737f4fa3a3fe97fabac1172e4120dbd5ddfc2e1c2268fd9ef5eefe9d2ff5745c11bef5338e80e3b29c59a53bd3cf2ff5b7ad3bf857e272fcb986cf4bfd6df7a9856d078381fbbd1d94c11dd9c376c77a75bd44e3a5d7098eca56dcbb2dbdf84e3b295b7dfc2b0f0691e50d0cf9be7d1fb34147ecfedfa82f39df753889bcf09d6d85b7fc491f1385634b7cf) (branch 24 0x60d2adb0b374b7363fc34e114a8a7c8b5d80715274ea153dea895300711533cc4cb70ed15396ee56f77f8955796ee56f96fa9d0f374b7e0affa2246402dbe99ba5b8cf8c7a1c0aff5445cdd2dc67db3c76056e6f2ff0de4a0bd8d11ec5bd92dc0e124f7a73bd07f9fa291534c2b70384a99557161de7116ef85116ef36f5fb7d1672b4e5eefcada7053a02583ac30f6fa52be99b014e36f5adbc3aff0d50ac896e22e77aeb677c5178afd50121dbf22d4e81ca4cd89a354e2b55789b7ab70388b79001405c571013adcd59034d2640937a24eb7698dab5c6f1e516caed48bd8c01ec9fc2751f8940481d5252fdd4eef2475781cd3309a0dfdbfdb1ff44eca97683d7c02dbe92929b29b84c8d77b7f6ef37f3d9b1feaf36c659a7426db5dde3be793737c1e41f341fa3ca307e60b197f869c229514c0e5513deab207116b3cc4c428b5bbfc4ab7cb7d500fea1ff45200edbe98cf8c79e4deff5525c67db3c84dedef41c3dfe3a5fea9cb9b1b99c678414d0a77c5220e83ea9af151ce60b3d460b55fcdb26bbc3c3b107fd16edf4cd937c3b108f1feaa8b9b26f875bf3e1fd4e77646d877fd14adf4cd9859bdfea9cb9b1bfd4ec3da604c3bfe8a56fa66f7faa92e6f6e0c1a1bcf7e62a4f2def544d0ad24f35bfa3ca3c172b0bf1773e6d92757954745ea6238ddfeabcb8847911c6edc2e1e3e7d0e7c2b5f57941410effa2fdbe (branch 25 0x98e1feabeb8de386f5677edf85ec3c17eba6387faafae386ff339d2ff55f5c70df7a98d0fa81e3dcd2bfbee6955fefcdb1975cf4082dcd0fa81fb6cff86b0b1c38be9fd9e601f1007c8d71eb7c3c09f7b34ea777ecc15c06874db1bbf36c624101a5b9b7c59ccd0fa81e7f9c460ae27dfce782330ec71dfda7bfbb1b14e66e605840fbf90ec70df8f2411b9058cc3adef0607f26a92330eb7e7e4e32df17083b810084fc987638a5bfce1fdd8425be2e1fc99b23733f93f73f19ce6c33e69df41fb7ed4794683f6c661d88fa2f1a15f13b66f34916a40a739c51683c45b017eb627e4d6370f8efbb85ef3c20f77a784c7117a06286d56879552dbfe81d6fa6388bf89408ff50d5c712aa2f2df96c24deb67abdef89a15f49e2f0148bc142f51fdef99056730419706d62f7175767352bde2ac35d316c24ff50c5c712aa2f0945adf9f35055f0b587aec08d2ff55f5c70dfe673a5feabeb8e1b982be0d0c2f1ee7bf36c65d1a1f50215b90a0adf1673e3dc9e13c50b1c38be9f12869033e069ac6b83ab35e1afafae2d84a046e74bfd432d8cb3aad8b5bd6defd99adb82180f8949a6d8d7fb9e3dc9b73e3dcb736e749a1f50363c51367f8b450c4f8949e2efca03c0a86ffefd05fff3d7bf6e0f5b99a3ee1214d1d5b7ab8dfafb30687c507a6608727dfdefff8b84cb71c503fcbdb185ff0d7571c6bade21668fb84cb68efcb8 0x71bf3e10fb1c2c7186b6e763dffcb71c37704011149f93aca5e5b8e38d6df0e1a2f1adb99f14e21499a2a4e132dc5b0204b457d0896b7bcdc132eed9288512526a97cc4fe8fd9d62d815475cbbf2170b147ffcf660fee8b9ad90730231fa870788912e0743e7fd04a1f5be991625c0e87d111fea25352e459aa1f4446e449209fd14386f3b798aff76d9242ada0dc41cdbbfe82f919ebf6fa48d552ebaabb6ae9b7897354db43e7fa8adb19675db5754db4d4dee564d20aa1ea34cf317fa3ca3d49193ba901e461e6a87dbaa149ff402b7d3bb53bd0fb76aea891fea04bd899ded89baa246e8e1d028908782badbb00effa2edbe99ab76b211b5feabab8dadc15d0692e577d9f91f7e6efcdb1975af41c7cff77d9d267e471b7eae0202837031da0e41e6d3fe8b36fa66d4a1feab2b9437c1670c3bfe80d6fa66d3fd4197369bddf7083077fd056df4cd4ff5155cd4dcc515c22e8374b71465236868a93cff47f6fe4e98ca00ddbdd054feeb5b704713efef7ff70e9efe61f1dfd23c8a68fadf01f06ed6e481b884268489276cde62cf1e45235de71cb3c771e649f476eb5d10b79ce2b6097a136fbaac13fc8e850ffc25d2935b3e0ed42dc1459e738154d64af70f9bbcb32ced9154a54cdbcd1c8f44a1129bfd48a47d734534723f12840e9b76e6905b89c08af7dbcc8ffb5f1c855f41b883bfe849927ebf6fa4eb1e6f346f))) (branch 29 (branch 27 0xf524b632cea1d5d156bd74703a68a579a36f542ea6855f6cde6908d21222a227e651fac79d273edb05f9f850f23cffa15c8fdbe995e47e2527faabae68e47e47a576eef4f9abfc3bfe8496fa6579a37faabae576e7cd5fff760850effa12649fafdbe93ad7ac79bcaf346ff557b632ceb5e576e7bf85c43b89e2d9a5feaaeb95dbef0299f3fc5a145aeaba62921424fa113bcca3e8eec7d01ba340782079a3dd1c293fe8496fa647a47f63f09db1e84e9a37fa922f74277b742ee9a36f56451007848399bf3e924d0742b6f67a7a002d660c5916f824d0317bd5f80e07cc7ffbf1b62ffc44ff528a60091e7fa8fae47e006f870e97fa8fae006fbd4c7bef6047d3149d49f92758f7793ef3fbc758f12736fcf9b795758f6106922c37d3691f336f8b87f03c9d6f7cce7626883d2709169f3fc5bbf65848b77eeba7efe2d3adea84801e83cd08fa4dc40a4c4229c5629e851e8eefbb9e5ff4f3bf498d5bf9286a9b617007b6deaf23adc8fc439fef2ffa5fea4d6c659d63b23adeaa6ea6849a20f2ffa5fea52b91df6da2506e8e125dbbf857c6f791830693f3fa79e3b69502efe9fcfdbeaa2d6ef073b4d0a924c4229c017e253534cdfe532d1fea0ab9bfdb6f57968dea777f08d0fa818852dfabdf0711c09d2ff5fb6cdf0e1f3c8e5b7dea6df7b1e13d20a92714f4f7f78fbddfdd8d7273e69155fdf2553c91bbb0784f1adb (branch 28 0xd6ced53c8dbe2e1c8e48ffcce7e527107934d07f9ed906cde1a91a4a2f1515162114cbceab9df8ad88e4b50b501b7779fb6de9477a6df7dc8dc814bdcc0fe15ff87c3b3f2e1978841741b8af9d36bcd708b7ade769a48206f96ae116fbf8408183894657e7d2aedccfcb611e29ea2a7e2114f9157e43ca5ba3031f3bba3922bfba379175f22b7eaf669a2a4c520d38a4d41cd0d276f5e72cc6f108a65eef0a7e66ac6e3e677ae4b9269d94d4a77ab547108a65e6f70526872cc43e7f58d4f996e8e2fe9b773a71bb7e0306997962e5e220d0e598dfccb7aadc5c3720d0e596f53278a1dbc71db7f0e6c77ae271f32ed343966378a7becd9eb6def411a05e453bd6db909ef9967d6dbb906872cc6edeac9f14ce59887b4dba38f9ddaf244714b7c20d0e21ed36e5f1b941965b9cdb5f7141ddc7774b9ccd8a2ee5f4d0e598de2114b7c20d0e20dcdbeb280ad53b06872cc532f37c506e6272ec380bf78e3c729a14149966378a65ed6500dd1c7cee8e489d8282872cc532f37d02a617138f21239ba238129d8c1df6a2f287d40edebcf54de72cc6f108a66f8a9135768d8f1ddd7c2c6d729dd6b3d51c2c6df04d50b3d4dc2c6e32fea659e36d9679ba6d8985b786f023ed103f3e52934caaff9f116b3cc4c428b5a9bc4ab7c935500e057b7d1f7f25095f44a03580f226b7b02b02c808450df0930b6f0de047da207e7ca52699 0x55ff3e22d6798988516b5378956f926aa01c0af6fa3efe4a12be89406b01e44d6f60560590108a1b88f062da3ed10226b7b02b9adbf1b8747db7b02b899b99bd3ee1f3dfe5ed1ebb66266e72cb9e2c4d156df0935b73477e5c3e5b0f093c3ea8b872c203d4d1a5078aff568d445c512bc41bf3e09457be8f4c744ab7b02bb66286f7f4de56df0c4c14a4d27bf96cf3c74f4939b7c5899a089d98cb8a1e928abbcaed96e24ad516d2bd815a5663c6f7f4d6df05b2f5346b81711b713cf88f4d7f4d6dcd1c73f26f5e7cc3f12f7c15c4e9606d9c589e2b11bd2e2cde5e7ecdb28f734ec7edf2f6c13dd8e3c5b8692f2a9c6f34b036cdf26df16e19a38d559d12f588ec2a0734906f1a3e7b216de0ddf7237e7c35b747a645aebf734549e7b20d0d70d16280a0ddf785bdbbd001adbbfeaa3df090e7cf641adeaf3dcc2dfb81cdb9870a68bf9a99af9fa16ff770db83273599aa5589a38e7e7bea4cd7df78d1db212d9fe6a7bedb224d1c4d7cfd0db2170ffe69eaf11fc1db2735bd7e79b64e6b6f62e5d64b5f3a2ea34972e81ff9e83a72830ec518d6e378274040a690251056019229206b95c0e43c036fa04a57d046554036f60572aa12865bdd4c5a68ba47aadc1a692e79349f9a76f874dbcbe1439a4b77301a4adb87069a4b95614d0dc8169fe6dfa0187330a8f05d4c2df28fc835bf3e3d515efa3d32290935b7b34d141a)) (branch 30 0x83b7cb55be9f0e429242adbd9a60d349b7df2f7c38079434cd0d26c0885e90bde2ad30ced6c0db2686deea7b7c2edfa6fe9eeaa94fb7c2edcdbf17a4f41d39733db483ded7e1e846120813182c71018f39f4fba1c8f0235f08c4600f6fa0aa57d05b76fa18e2199aadec0ae1981cdd1ea316a087b7d17d2be8231c5bd815c32df7c21a4e1e8cd0aff754bcd04638b7b02bb6638865baaf9a1f6bfd9e58bd7e60efbdf70d1db24450f9f9b1e7e7beb7ba9a1fcf3b7c2edf174cdda687dafbd70f2dfe75ce9a1b73ed7fa5eba0e9cd0fbaa7b5f8e31afc447a9aed96fbd4c678c566da3ce7db1ed127615bb36f3de302f9edf454db7d5638d763d80f3e9a3c08e03dbe80295f4088f6dec0ae44b747a8c5a821edf4014afa0447b6f6057225b9e3ca39f70dcdda88a317731acc3e80987c603349018f0fb5fb818e30886202f7cfb5fc788b1e2ce9595343ea78df09769f53c6f8c5a29f3b0f736bd105cfba97d8f2318828336f6057ddbfbab0322334dbd4f589f752fb1ea0cdbd815f76feeac0cd36fdbd993ec793fc49f63d419b7b02b9a6df0dc3a0cdbd815cd36fbe22b7f08c4bbe0e8336f605734dbd503312745ab7b02bb6620deae0d1ea127d8f51a2dec0ae4b74ff127d8f51a2dec0ae4b7de0e11a039f75e43dd2004b7f4fc86e8b575da70f60b502e20dfe77796815ad333887176c4dd59a73569efdebcfd873eebc (branch 31 0x879bef533b4d6dc1e99c3dd3db42b7d3ef7bb1eb81576bfd9e763d24cfb1e769eb880eec7a4fceebc406f2d0b75e428e35a97bd4cd70f474b7f75e3c9a3c1ce39e06f6f5b7c68137fa343b08c99486d07af33310ec1cde21d2687dd6edc2f61e3718aa2884a1e925a2074431e6e8ccad0f4b12528682e689d7d89798fc4a076177903cf13ab68c7ef89c6837cee0705ebbe1fcfda7bb1ff683d3d4cf5587f103b59bfbfcb31f14fefa77038fe7ed3b08907afe34a7639d41e779dbaa052babb1cedd71aa73bf56a28375d504a157b317c63f3b7c71877f035412b9d41779cef138fcea0a0ea1fe41e75de73aef39dbe7790905c8bafe5f9dc74141fcbb895ee20e39a0f3b8fc4f1be31f5412aebf71b094751fedfe35a9c79c4fedff6e2f90edca7f6ff1e7040cef32dbdb1b1bc1bfdfc101ff4313e39dfa5e7ecc7fefd2f3fb68f7ec8c7ff3f663fdfc0390d845b01037f69f1cefd2e8d19b9e6a0710fa8fa6dc0a9aa6fc522151a647467a0300cfd8a07bb8934d527c7228aeee24d355bf4ad9fb519a843a8efbbe1653080601cc2a7c72a3677ddf0b29840300e6177e947ff7dd642c3fcfa0e6477b33fa40ff1c6fd2f5e75f8cdbedcc90a66dd7fa101d47566a70130714393aa8e56e07838c843a00fbe6ded8de0e33115fefe063848aa3ab2f36ffdbfc71bf4bcc92ece27a34d9bc9274f47565bf21f2640e70e151b751 0xd24951d5489fc61390f928033174eaa755241e0d6487b32e5de71ebf19b7d3925eccb97bbde4eacd548783b7d295f42183b7b78cc847f863449aace7f85ffa50ff1c6fd2d8e85dfa384d9ab2df90c0e12277ddfe6fcfd0a495559ac7334e3edf90eb08070897f4a1fe38dfa5b1d87bf47156628b7d157372f77e4ad38fa70ff5542c1fb4e471fefe506790f928e415fc038bd3aa86c3a8ea9493d31201186d6e669f1c85f692471fefe500f928e415fc038bd3aa86c3aa524c889035436b733dfa577f080dfe6eec858cbfc5ff7a7748fd2c0185883fdfca0abf80717a7541b0d3d426dccf60efd1cf77370a387e15fefe520736c581c4db99e0b15857f04c83d28e70f6615fceef91c0961fcbe45e0917075e04b506ffe414e41ac7232ea210afe189dd141f548ec1fe3b215ffc99347fefc56a1f4816ac8888751a7793d1d61d30721b63641f8278e121bf8ab056aa34f42b0e96cfc4bc87ca1bf81cea3ab29edd34a3586de0e33e45f25090dff449c81f651da1f5f0094876fa7f69fea23a85bfd50f63b6feadb7fa875660e33e55e8490fd0615fed8d8deafd4144cbdab76ffad52b74deb09f35aa71e4f53696216f6c6c6fc6266e4ef12b63715253e7ea07b216de77f9079cf6ad079df938df7886cf4f8a1772aab9c830aea497a9efd8b637de5abfa6d8dccdd5827ce8e37ec41a6d8dcef90e0d3dfb1906f5a3fb95a7)))) (branch 37 (branch 34 (branch 33 0xd38f09ef9a1f503f64cf701dc6fffdcad3ee637f72b19fea1cad3a65d3f5bbd5dbb593bbe063df731278aeace11f503fa852b4e9c1d58b70eed306800b637df0306003ee60d3fdbe8406210fff5ba56ae689877a49b13431f936c6c6f8fdab2789d7c24ff0fd216c6f6f345ee712dd1759ceee708abd36f6c6c6f7f4d151c6a8cef15b1be18d8ed68d6b389ef88ab13a5b1b1bd6bd89a38d519ddcbf9b2b5ec2b87341dcc50351f37dc8dd1d3dcd83637d5707752fb9a0ee6c31fb564f13478487385dceb37474f7044d8dea5f731b670f5347b28ad8defd67ceb637dfc27b7ecc9efe537e7bc9dd7ad9d468f6506cc1d85859f7d471cf4b0ba3c0b66c79e470adfd868e35467772d812b385d1e05b11d36e7b96c2a51e8f02d9a57962e9da1567dcc6c34489ace779d1c4aed9fab92b5727f03d841b56f49f76c6d8b48474b72d581805bd9fa6092edbdb1b1ba7de9d0db1bdfb86d8dcc80776c06ec0d6c6e72c6fbdba744c3a7deb7ee1b73e8e9b770e9f0ef6f999f4c13a3a093430a2ddcbb29b7b63637d59c2ba8f6214f8d3d2d8d8dccdb13c1c88ec74dbdb1b1beac406e168498f66edfe3dff4b63637d508031268b76ff16b66ac401869478c01eeee6030b506df5bb7802101a2bddcc1a75badc7ba33d3bee46fd0007c7ad8bdf6e8bbef6e7a67ad8a2d79dd2f51f37dedcf4d5e8bd3b59e49fd0617cfb9db85be8fc 0x3d4db1ba3dcdad1fa41f8f45b5a59ecea7aeaa3d9efbf9bf16ede7279ef27deef507a039d8db815617bec05169b61b63637aac4f049db9b9826c6e6f5a88d8dcfb98d8672ef5e75fecb0d1759ce8e30b048a1b1bf3b8fa2d0a8a8baf82d175f05d7a7f42fcb1f7792accfebdcad3c05e353d4c779de9c577ef9b1b94442a43b4cdf6f6c6c6f75344a5ce8f651da66fb7b636377682a49a0e8c38d9b9a7c589d9a68763befe6c3aefdfa36e8ef3de7a52312d8dddbb5a2281a74c469f34779ef3c553ecb3a69b54b63637aa35003dc594dfa3c09b7769b7f6446f53ecb1b1beec18bc99c59d79d7fb236c6f54711a7dea7d78d8f6f0fafb778eb75449cf77e753f6671ede803115eef8abfd06eaff7b4ffd0d95ab93f90820dd3449f77723c189e56ca6ded8d8dec7b564f39fb74f0f7dec656b50f4536f6c6c6fcf5093a6ded8d8dec7b56afb3e0d1e0411267d79d7fb2cec8dbbab51e3e5414dfc7d59cafc5609c5808720f1f289c7fb3fa1f2b5727f1c61603041b569f6248bace77ba2db1befbd8f0436ef95b1b9bda8bee8b6c6fcf51e8b23b637af3ee8b293d85893a79e0a5bd910349f52cea23dc17504f9dafea59dd59f755fe41c1a8c82f5771bfc9fe81cad5c9fc7f2bc5101345e4b21297bf50a56ae483154870a5ce0b978e7985271d179dbabdf7bba2f3af7745e75eefb64d708c5911c1709422d8dd13c7e2cdb) (branch 35 0xff12fe3a1f8a1f88f9234a1252251552ae878f8e85612b215e43f5f5f14207b7db96ca10f4af4aca1154af4ac85b35bb4b6374ebf4bfdfc2ae1faf879abab53751903310d6bc1b907aa0dbe9eef79907b419a47fbf34587e40e10ddbed9c8e75c858abb2a9a47fbf8fc907ade7ef5515a440f0212dcb644fb4e5e7f1f90f3576d5eafe83e54ff69696c6f3f4573b0b1e943e25fce60efe7ff7fbfe1ffdfa93132f3f8fc87907af22a7fb4b4b637ea9ba0dfcbfffdff5803f911c5f44bf8fc87905fed2d2d8df66f6b3c3de0e7fa386eff71613b1437f2fd94777def76b6c6fa148b7f0ec5a5b1bd9ce686d28f7d060d0dfc696c47cbb39b7c59ccec789d9076e1ff79fdb1bdd1c42384702a2276286fe7fff7ea76714150fafbfd60f767e7bfe6dc83bf9b3b03696c6fb3afac1dfafb30763c507ad28f86dda41a7fb905a5b0f656ed8df734e6d26fe1b7df7f40ad8dffac3ce2e0f77f191ddfc01f37f011dd9cb8f9bee2e2b9851ddf792571e0a9d8b96f906ee0677867f467f3fceff1afdf47ecf9efe4a77dff3ffe61ed2dbef2d9bc83cd3908ff69696c6fd535afd5dd190763fbfcffffdcfffc0fe40eff69696c6fcf87fc69d847b877fb4b4b637146b0ec41c0ffdfdd6e687d50da5bb4d9e1a1ef073fd1c484dc43b77fb94ef9beb637d9d9ffe1a31a761166d2d8df7bcafe1b4b637d9535983b1d9076f3fa3e1b7fe34 (branch 36 0x2f8e7e11c6f6891bb13696fddfb38a2381d2e0ee6a24234b6373fdfe7f72fedf7f4456ffef3846b0efe023bbf81dd91f11ddf716c9179c59fd1ddf7104344710dffb24fdaf79e31dee7b1fbc728b20c8381ca8f6960c81d9c5f377e60f0e10d9fed2d2d8dc8ee320e7764bfcef7f0121833fc19d362bea9df8736eff69696c6f5d5d5c5204ec7ddcbb2e37f36714df675fa048bff9ba459ef7934821291bb1c717676704057692438fb3a8dcd43731788effad2f4447888cec91ec5f9dfc0e77f3f667f927f7ea4eba2ae8db897f1b1b923fdfe7c4f3ff648f7cb4b6374648ecf0b648fd53d597c1a1bf26d2d8df9f0ffffb37234b637d9536e62772f6b3c34369343ea87f6e29696c6e7f833b97f6fbf9b1bf3251fed9ff8ff7dc55d19240498a1bfdf93d92187437fbf3ddfc6f8b143193cb74304a1c7ee7ee4d8fe59c4df3bd25b1d0c23deb1777c3b9b8e0653239c66739f94b9cb147cfca77fcd2e66ddd90b23b23eff7f3bf9b38ae7f8591d91f7fbf9b38ad84c9685ccec25a81928377562763b89d9b937dc887b0eeaebfe0be02d2d8dd65112f26a90936ed2d84266dda5b1ba3bb3c2be09525e4dbb7dc796c8ec95cd5211a5bf0589a5e4d5211b1b8cb41cdbb637bbbba392225c978d8de6dfab0d2f269b491943ea86ffd8ede7bb7bcd2fcaf3548491c6c6fcd55fdd8ea6c7b9f6b17c57460bee6cf4eff7dddfbb3 0xa7dcffa9d606b8cfb05fdb79f5dce3583c67fd0f1929ebeed4a7d89b39fee7d5bd3fdec736ddcffbd84db599b1d924d6055f48cb2bd667e90a6899b7057f9c76c43c81b1d83cb7b4b4b637169818f6b8f6b8dc1a7b82bc7692cdb877b16e9ced42d0559a2f725a5cc07dc96e2d59f724369e93dc15d8bda64ed50dd39ba4f713adf67d077d3dce16ab2d7b0ec7a6c7a5668bd79df7beb4b66867923a6dcdbe2e9dbfaf11c349c931e26bd300edcbf57fe4d17b98d9b25a7370d17b99d1b0f70572a361ee27765e26d8f7dede3dbfb25948a735566778aef53c5204896c6fb3c2474da5b1bec91fd26d2d8dced9d9b49b1becda49ef7abdb936f6bef53025b1beca0366d233d9b49e5668bd7827beb4b623a7d78defe9b7d91dbb770b48f2a79edabec3b7f5e34d5f4eebd567d78d9b6e228faf0fb985f009ecfa2ec3cebdddb1bfe2309492004459e3ef41863bb1f16fedb1bfa7d9ff09ecdc8d2d8dc1a60634b662c4ced9fc0277dfcd8df9ef3bbc18a9ec7c5a0deb906ea5094106837542637ef2d50df553c91d3d9f96cb187e5b1becf0aab5dbba32d7a6cd3d7f28d3b3a36ed2b345ebcecfd8b4b66a9791b49ec7c5bd7fb189a9b1bbb7537aadfb050553091f61c1e960d103bea9b1b9b637069b4b662c4ced9fc065b030737a0c026c0d3d5ec25f847d6daa1beca9ab07d3ee6b3ebcdc5934b67b3174da4e2a6c4fa4c3))) (branch 40 (branch 38 0x69e3e1f6a862f6e5a4f5f4fad2254d247dea63bba93e76ca4588a4dba4078f83bfc7bc928bcea2f3af774fa2edecea2eeccef3bff0248f7b9daf45d86357bba44e9b7accf2bcdeb7a5731debcedbc4a7bc8534a7876cf7308673f225ead2dd1d3ebc6fb3c2d91dbd079a2f6dedd3cfa2b1e77f604bdaefafee7b23441c1b25a4837347599e549bd65a64f5e4dfc0e3a950b5afc457b08ec99bc8f77134d9db7b62bea420816b31f8626f95e54e77f763fbfb8fecb4cc768bea66c6fda6f94989463f0c6e3cb64769112018ff68316a4c4a5598625eddf8649894e3f117ab6278733f07c7e1869499a7599e2b96e6f8191367e30edf6cfe29bf1d5cb7f21a50eb61f0d0a73f8f3f97fcb362f95cbb9ffd9ff83475e7f29dff379f97f2e048f6217beecde38f696cce79e3577ca8bb98fd9f9bc58fcb2cd45dcc7f787a69d74f6059b257ed5fb6c7fbf8fcbe510526cead96e5b2266c95fb57edb2457f1f962b4b637933304e4d0abf13c4f7ddafd70b2bed73d3fdfc7e5f288296e5b22657dae76915fc7e58ad2d8df66f6dcbdb85704510df97317e5fe8ac5696c6fbd4dd7ef190686fe6ff1b4b637ad7dfc23238ff95e69b77f843c485e117a5c9dc0aa2d76efe0bb3cee1fee6c7e7b3e7ba1695c62b4b637d44dfff124dfc4445b995ddbf3d8ad2d8ddc2206d8dccfec1247f05fd8ad2d8ddfe0d24af294969db4ff824cd2d (branch 39 0xf4ba7475cb85d6eaa1178de145767a2216dc45ee61d63ffb79c063fb3b1dcd8ee6545a2dd0d91dd99169696c6fd53fe9ee6458ad2d8df70962c1a0b7dc25ef2d543757e0a01e2ff760b5a5b1bff29c3696c6ff38687b9fc696c6fb8a6aa50df13a6f278f5d8f38ffff696c6e68bdcceecfede772fe6c7a293c45447bdb8f0f6edfc06cc77f3149d528b625944e2ad9b991f445b1bee8b7e3a6f296562b4b637db1c2060f7164c569d92d5fd36fb35536adfab834f14a1e3b4b66ce9f4c934db9b49a2f726ccfef4abc62b63762abb1f7cecf00f65869729791bc4a0d2d86972978d2d8dc6f29a5ca5e46ed2dc88a5cc6eddc834b94bc6f533fe9a5e46f1283738ddbd776e0efa8bd53d58697923ed25e4de6bb3dfd3a96a06c6e97897e068ddb1ba211eb9d3bb4d2ec3e4b98f17fef03717c73a9cbcbc8e106b7eab1136f6d9db3b4f0dc6c2748be93303b703ef638d53d1b14ebd8579a7313597899303db6dbd5601ec0a44593313589a581f5cde013758138a667b67b1ea69486a4db82d416c6fec069818d2d9b3a7c5899812d8b343dc16f5cf5e77defad2d9abbc869c9f5e7cf28e1bb9d3f9e5bffa68a8e1becf0abb370767b7eee693dc16f5e3663f644996336e669b8fa9c6c2fcd1ccf669a2d4bfa76d25d87a91c99e2ead188e6c6474fb92dfc545d336881d0ff06c58548de4ccf574f344c9957ebc027b2c6ff8a16 0x16a25093322cec22ba3d4e17af3aadfece15a7b627549ce9785e2fa7f1d561f25893322c822ba1ccebf0ec40fafb74ca9ce1d3990eece706ed7915cd42fa94d07ba5cd42ef5f8f17ff506c66e9333d162c95e08379bc8bf2505cebdd3b6c17b7c2dcef17e4d651505e7ff7e4fc9ffdc5f4507678359feaf021e136ca53347d292d1f734699d1d156ac7f0d0a1a9cfc5ad06309b1c5b9848e83184db3f86850fe529654b944b5f899b679427661122fe266d9e413b55fe1b143ff0d0a1e94229470968af630ab669cf1df943491610fb8362b6377c7f02d218c36c07bd03939d8f40c7cedc24bf3d375e943e9babf37e64e6e1426c36c7e6f9437cb8bc1fbfb3c5618522b5aac7417b0945696c3aa0882bb92d2d9d26c36c4ca7f287f67a5869060219e936e8fbdcfb380d44e9fbfb3d3e2f8aff7ca0d3aa0c56fa5f9b9c0ba5cae970fb3787e5f7fcf1c2ea1cbfcbfe5297f4b934e71cd0401b4b625f4b28b3ba621de9330bd29ca58d2e6c7d73c37e7d9e9d5ef349cc7ce9ebcc519e7d3a2a4dd86d2d9d1c1343d9e2f86ff7f1f2be3ee709dcea856e315a5be8fc68bd7fae7acbb3fcac5fcbfe53f91586c5696c6f56aaf2a8eafd6fa265ed57dbf69ec5bdb4f4709573fa4f90c0edc0ffdfaf6d5c12f4cab039b177b14f90dc5b3d32ae4ce7a51301db81eb7d3bfbc1c6c56fa4f7e7bc2da1fc2073e2d57473a994cd87b10)) (branch 41 0xdfe9cdd8236f44695751c9993fae69f65c39c185066d2f555371ddabe103d383d2d4d336cf659a60675551c1f597af31fb55eb5c2ede4a63164d1c20b7e995667a55731531a729e70e04bf41e3f4a7dec3b4b637d1ded1fe89f2aea39333d25720f1f623cbd2e4df1f731b3a655d470b2664fe79d9dd072e5ae16d1b4b7fc743a2dcab859332797fb02ad472617ae6d1f6be8eed5f0b463bd38c7e8e873eb9ea88b7d4ab501b7385ecd381ece4c2f595b3a21caba8e164cc8ec0744cbfe360e7990b07d1a9342a303002803d0f50db9696d1bda0f9a2e0d647bdcef3ba2a1b39d1ef3dddee97b8a07a82dd86c56c6e13517445b7db369793bc87ca7b6960d8ad2deaffe7b92939a4294fa4494cd224a4b489286b79311d9f610a3bff486d2d1fc7fdbaa1eb00cb670eef065483b7dfd3e2a27ff31b3974bcad84896ffc69a97f4b974b2ee7bf1d2fe972f8d6bb9f4b97fc163b85ee300c574bbd16987a6413b0c5696c6f0b26775d932ff8ec5c7ee73d21df62b4b637d2dedbef6712c14d84125feff6c6ff3a5ff58b85fec5696c6fbde5bd4d642b4f668dbfd8bac3cb46f26ec5142c183e3e68b58113fd8adf582d543f7f08f584a34b769297a50b3fd8addfef4206209629f9db6517cc551125ffa358e28077314ec9a77f41986c6fa037fd53d4c614c412d4437b30c5696c6fbf85f04b74874f787f64b4ffea62f83497fe (branch 42 0x8e4b505fed2d8df66f6d62f6b34f58bf8fae598629eb1a46618adf58d1e8f46dd8a1bf9897d89a15b00cee19758e224bfc094b619862b7ea9ea2f5318531292c56c6fbf840c1e8d65b2b247dae8757b34f477f03296c34eb1a3d1e8f6746dda48a09956fb1343bb296c25952f19862b7ec2553d45d4c55f44cbdac76fd8ae3b1799a59fd27d65661bb31ff7b5120977c1f6f60bccaa3025bb15e3dc5e1674ec07f31ef669f5b0dda598788f03e153b07d6562b7663ace5e66855885933fac6d39578ed0855885933f85f6a4b7c9eb2bcc8b562164cfeab94fe3ba3094378538de3b8de52fe972be1a5b1fb4bfe436f657c34b1a5bb5dc9ee677b3762b4b6378972ecb49febca718c6f7dcfe1e8bf1b3ac5696c6fae2f6d6dbdb7dec2c17b8c6ba22d6044ceb30df0e97fd6128cc34b637def26966039478c475ebe1fa52dd4b619861b7d49bfea9ea76e484e3096c30da5b1bec4f0b7f0b04bdd21d7de237ff53ad2b2ff16a5b09636759869d03bfea63e2627026840fb3ad2ddd829b187f1a5bebbc22a6963661bb0ead953d5df55957d132f6dddbf6db76d82c84dd05ca2761ff79bda1f04bbe0f9a7adc86e413dcababb0b1ecfe58b3930b188eb3acc798f9774bc2d810778fd93eeee176fdb69375375394f1a559826e8421a8a26472c30b0c4c61a4f639ece7b2a4d84c2c1a50f224e0e6a94febd25ff53b07229634e94 (0xcd353db530da5b1bc27072664fc3d270729c53b344f7d136c4ba598696c6fad5eda3bdb66f6dcbdb7decafc707294b612c6cc34b6754f554ea1f531d54bb4e0e52df6785b9c2c507294b612c6d3a5bdb477b6b17b3ded27071894a58da9661b3a98ea770a7071894a58d986cdce16fe11c612c756babd6d6a1d52553b5bf57d17b1aedfb6769ec3ed704658d5699108393336b6344ca911c1c9993f6ac5a6160e3b296dcd4b3ac362b4b6374a1b439c2c61aa36e6a59d6618ade0b8ec62164cc9def9c2c61aa36e6a59869ea9ea1f531d4ef5546ed3537aeba91ae92af2b62ae6b51ef9cf0adb9a96759862a75137536131a72de4a50c8b39925aa36e6a59d66186d2d92a4dd164620e1b4998731aa36e6a59d661a6b1aa7f54d5b7538d6055fad4398db9a96759861b61659d8ddafb6e6a59d66186c56ced0a94515fefcbe57c7f86250fe42b919e50f932cfd616b66aaeb5ea0d5dad35a95bf57c0 <<< 1312)))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x7c7b7667120f0c0b0703780e0ace7acd65cccb0804ca19c975c874c7c6c5c479c3c26dc1c0bf77706bbe5b7dbdbc2f4bbbba7173b9b864b74fb62bb5726ab4576fb31eb2231fb169b0531c684e282a52af54ae501b4c4d51adacabaaa924a820252163a762a6222661a5a4a327565855296ea26ca1a05c9f9e9d17599c9b9a991d98979695943093929190185a8f8e8d8c8b8a6089885d87868584838281, 0x60342b59562d215be24457e1614e2e43254846e001583b2f51635a5020552adf025e29543017de2c1e53dddc0b4d3e0e1adb16143511da07620f52d933d836043f39103d3cd74a0c0a455f28261bd6403ad5d44232d3d2184f31244b411d1915d15c224c475dd0cfcecdcccbcac9c8c70d37c6c5c4c303c209c1c01c1f2349bfbebdbcbbba38b9b8b7b6b5b4b312b2b108b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e279d139c9b9a9905989706969594939291908f8e008d8c8b8a898887868584838281, 0x30b048705860a850684830907828108, 0x2b262524a2a10c23a0109f22179e9d9c13211a0e9b042006149a1c990b0998971f960f11150a08951d949392191b911e0d908f8e05078d8c8b8a898887860203858401838281, 0x20103850484830582060081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 19).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P19

namespace W402.LongestPath.Fixed.P20

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 49 (branch 24 (branch 12 (branch 6 (branch 3 (branch 1 0x7d37d203801e504570151c1b7d03c0e840ea13020ab1142f42c1e8336b202c03e01f0580de3ef06f838759e7c305e18c8f06f99be33603a41621a83f8c7c8e21ad9aa116ff3eb7dc4955ebd1826d64ddfa3fac07ebc286719a15085b7c8b843064dd0b832a19cb7af311a0ba6e9bb59de23754e1c71c888d3c8eef5f7c71ed5fd956660843e4ea80436830a48467ca1837c0bd7ddd111f5245ffaf58a305daab051d7b664d033c31caeddeb97c8d3aa3ef7485736fd060ae506548b5cb31247af5494f5c814687cf158d9b6cc5fa5d7507af75263d4febd70f195813f02086609fd3ea4d6750fb585ea8fdcbb6e8ced5273188b23d982ce85279abd07f78dea7f2d059059dbb29cc5404289ea42bb77b037d760c530f6c6f8aa300595d6aa877b2cec37f541ebd595d6a8b3b0c8bb1548be2140f56707d990ed6f1e905526b19fdeeaee6d7a0517a906a2e1c58794f4f99c563343661c6b713fd6085c08591fa1ad645b3564ef5cb7eb60f4681086a1da8e664fdd55cd4e83ffadb08af5cd3c61f4fa2cf3d21ebc8c466db37342155de32873e8bcb6c99b26722cc9c428b564f5cb0d585868a076164d5d654042e45d34a39587213adccf59d18bce27f3878bea5fad80c53277ae0e0d9150cb63299c15d732ba916bb40f3716b360d0a4df8d80bffea0d6eb92c7114c9361d9b5c48c12c40195967870b72e7ef7109c929f1f1 (branch 2 0xf416172ccbc3ab26f578829c94d80ec13fe2fea3376c0db29fc79018cdc1bdb9720c1700312c16716ee18e6561c8432ed9f182ec140344c869f7d1f33032b07624c1154ff5737e03d03ee6ad272e167d5d866cc821828572badcdf7ccb68d03093b4c506f22e24d87c918cdf52f6571511f09c81c3b2ced841790b0e61675419cd5633756bcedf6b73f08cbec3b2f312c80c53e1475e8e1e766de2dc381d8ff04e337dbdf237935f2af226a881b2261d91e25958b1039ca876862816e9d793dee2ba7dd1336ef06ebf75dbd8bdcae6e26905f5b00cc41d040e13ad9aa0afcfada0be30fdef5e0c0c6b23bf47ebc1a61a0e083f7c88042264dd0b832a12c46bcc44c2e9ba6ed64dc45071570a34f22dbd7df42e6c62143f3f65399cd0c99f2340df02f5f771b50e7fd7ac47421edaa7051d7a06fb30c3157ae6a91a751fdee80a41cb1d062b72830715aeacc421ebd521bd72f91a1f3c5650c8ffa20f5eea4557a9f81233399fd3ea476611f7d51fb829ba3302921954673668925eb9b54687f54fa2f7ae1dfbaa0b9211a336d251ab3b56282227c3d81bebb1e4bb0f9778a630b31f2d4d0ef659bbfa630bd367c0b2f34799bb641629936a2104f4e7152cc859e9054f6a91fdeea0e40f40a2f50c5410e2c3c97a7cce2a395661c4f72dfac108010a43f4353c1f66aaebd711eb62a234082750b564995dee9ae42e83ffaa301e 0xf5cd0f187d3e8b3cf435af0e91943378826b7ae32873e8bcb7619d8645d95d103cd523d56c356105a1a1d86c355991c21565e8d0f64061c832b787a968c5772df387886a58ac10c3724dd7070760a60962b61c2d438cde259ac61e0916b304d069d0dc6c01ffd41adf5241e21b9230ec81c48c0bcdbe1c2dcbcf7b88c6654f8f8f8de6af0eac8f578a01d972ec3b0b7f10f51825b036cdbe3bd9dd1356184e2fe258018b7710716e1c87f0533e310180e0d1334cfbe87925893081aeafd5c13c07a18dc13d42e4567d5bb66cc91715b16ae9eb704ef98b51a063876860e6f07e24d87bc2bec5ee715be3597d87659db08472770e61675d099ba75e4d7dbdc57c4b3558762e62596f14f851c9e72a1d02d82241bbfef62e2f7917d37be9aa206c3876258964062c4107443aa0e2df7baede4f7d5df430b77cefb5bdeaf06e8bc9ae25e06c5b00e67e11f092ff1041241459aa6e6773740f34533f07f8417f84820824b10ddf3b93c1f16c0431b188b10911fc82882cb24370c45f55512f48822c04b1b10a33f0bf8617f90041841a5905b889aabc8bc03d345b012c7f90510596486e22faa1fc2209b015f9059061640373557902f160999ba15c395bbe73555ccffafe4144165921bbea8f910541333741b87fc82c830b201bbe704de4790656907b6c6c470bda72f60f5829f142cbce0655c436661fff51c73390430d41c607)) (branch 4 0x8621f116101589eaa0c66d90956fbadcdd1a0626db61e672be26c33cb76c214619b0b75a3333bc9be219be29f0e3a00bfcce48bdf5ec4dc830838b33bc4bd4ddb922f06f6ef00e85e2d2196bdb78e40061a838c0f0c43e23eaa1266d909f5b9ba340c51b6c3cb1f14cb76c215616eb60cdebe219be29f0e3a4c5fe405efae9d3720c20e2de25ec4ddbbc1bdbbc01e1952b9ef0e3f906907166edde0aac807833d5c0d91670683859c3a1f7e8744399730d17582666f2dfc47e245fe419bcb724c41a41c59bb72ddefaf069d4a386e580e33f10f8897f9066f2f8834838b376ef6ef0470da95c0e933f10f8897f97c42242459266ef6ef7ddf8a6bfa10744799e3bc0073f21dc9c1f9730d17c61892d6fbfa7d5162789cbd0efa2dcc3b1d3e64cfff95eda67ffcbfad6fab26ad372fa49a510a215ad10b345cab5beaa7cbe8a8dad6994e957b0b489db626a18a0fb6b205cdef8515977d167c3d9fd4ad9fb7f297f2b655ad8aa74b1139b5aa744eee2beae65edb2025f4b06f03dbc51bc0eed7b78a42ce5900dd22f529b9c4be961b7bdf56dee2c806faea3c6315ccd53e404be6ef7d4fbeadf5d4a2f165f4b0f7996ef7dd752b999065f2b93851e70f4e16415a436db11f9623f64049344e0845562257cdc149785f4fc1df03b90f24df1921aace9989ff1bf8e17f926be862b10d10e1649af3b159b89f7dbdf43513e7e84b8 (branch 5 0xc31743260d0637f1cf550eb3b721eeb72751a063edb61e2df8fe6ded8480c36f55a66f7af8de4ee29f1938797fbab5f57274864870b7d0dd6c566ee9f7dbde74f17c570667d4bdf90d10d964ecdbb77d0aac4f3c5fd5ee7119727067d4afe46b9977d5eef99fe4ecd090d10d964ecdbb77d0d3a9704e1c67e33f1a2ff34243443659b76ef3b7d0bc3352ba353f90d90e162b377dbb9385fc86c870b159bbedfb8de2bdbed9b979ef32adf59c2bdbedabb97b9c736e86fc8e7322e45cbbe65c9c7c762b21e21f6a0120ad55abab8ad16b6b51f7bd771df537b5dcc4f8adfb47bd6daed6b7a43ce6627b9e65ba752b1bb62b367f158e27b7d7528bc573313e2b3de65bea3952bb993aaaf4e1627c1ef0faae2022f3bce2c20804211178669f11610fca24848b3513eb6d6ccccd32ce0afa33085f47908bfcd5c8534cb382a651201239642994dc8534c1578b7d5f940f50084b4f88a50ed357116d35ba7199a60afa2fd18bfcd39027291491891cb214ca6e429a6e2af14242345a50edba719fa2fd18bfcd39031a91486090cb34b7715781efc501a76dd3bf1c571400c79439c89c2199a7e1ff452ff2066982890c914b0537206f12fa5d0fa9440c19fa1fd14bfc1448a48c5915b9037d3715e7d20a2267e31f432ff34921922960a6ef037d3dfea2f05e9afe028617ce4d5cf3217abc5dadbbc56cf4357d22e3962da51adcda 0xe33514c50447d71cd5c516f66a123d5513ebb4e5d97be9122ff22cdac1532c920924b75b22c15351b9166d6f9755be517d7d23645b4a45b58ae235b5b90590b26645fa4b0cbfa54cb2ff32e431251259665c8b016e65df52f0c148b16d28d699fa47d24bfc8b350924928b219b916f977d458b6946b47f7bbf33f48492dfd29a96329263e5cbf5ac5a82dc8b21892925d62d6ec931a9a55ac94bb6d6b159d4641916f977860b8b16d28d6fae53933f486117e932297f9166a124925164590cdc8b7cbbea3dc0a68bd7c3fe48c4905996dde28f2a246fc920924b351bbe5ad3b42df242cf18491eb16d2936f14acd5ebdc52ce56b8f3301f8e7c74bfcd490d0183c87492cb75b016e6a486bab5c7d601efa1c8b691db6c58d8a4e2dc4ccfd2980ffa5c1e5fe0f8092592616eb60f976dc1f352f0d705de2c5a67e3bf492ff350924928b219bb8fbea2c5af0ee2c4ea526db163ea956ff3524312512596f1202dcd4bc33ba96277e492494590cddf53cfbeb13a9dbf9249251643377d451f524989d4a55b63f92592616f125db721ae0f70ff5f5c8b5cc9bc14ef146f02a4a8b6eb5ba752b1ff62dbbc56d5beba95ccaaafae2c5b4edb1a8ae3f5d91050f562d9a44259abb90d32f9df28b7d5df2e5db77d301ae9f3f58b7f2072472df57329bbe617103c5bf92392616fab976ddf28fe05f7b577e2fe7c8ad85f58b669751ed67))) (branch 9 (branch 7 0x4ff7d332891c930b7d5df2e5db77caadb1f8b16cd3f92392616fabbe5cbb6ef95df8bfd33456cffa478b6691099f92692716fabbe5c49bbe9977792ee91eb34889bc06f02ad3a9669773784dabb9116faea59b580b9385be958b665f741560997d16cd3227f7b17b368a66f896687165644b3a6b63c877ac1316b9b6b72fef00dbc298b04cbe172df5d478d62c132faf00dd6c75d4a2f16096eba1ebc0bef6a0be7ea0a68b208b9bc00b2a2c8378050beb04cbe9a7f3a76e9eddefafa5ce1e198b04cbe6ef7c836096c5e2c132f9bac03df58262d6dce2b6ef162d6d66afaf0ffac132fa2d9a5bbe9778b16b75dc2e2c1334c88df5e2ca17eb04cbe9a644fdbbdf5f4b9c0b8b04c88de41ef3af164889d07aac90b139ed4b2444e58265f45b34cdaf4032f285ba18b1870afae3b7bf3bf1886c902038f0f508bd221316f71450a8bd42e1c5878674f99c46871dd090008411fa1a15742f5cbe468108ea446743dd21c91d03dabe96f5c91c61f4fb923881679e9335e919be676a4235056b20fa2f19045b92384eb71391a3dd67568578c4209a8a9a0fc07a758d4f0ec016a8329084e9b53482946b247a6e8c527357ce1e81a94eab81a78706402094c5461205aacc9255aaf8716b2b8693f8d84effea0d62e7119c4fc48c1761205b925ef714d3e3e9ec24553fd5e2a07270761abf8afa86a0329dc7245efa2f862396312cbc (branch 8 0xc5bb8a2a60ab090c120d43ea4c24665e24c24aa9deafa48d5ac1657d26d645756cde068075dc4bf6178d87922e0dc74d5fd01848c5fb6125b090c17ebab33245f62eb9792fa66562596314f899d66765b60c1fe48bc2ba7def2e0ca20dc898962ee2c41e70f891648be86e2f74ebeae446efbdf6b79dbdf5eeef07b05ab603588720f1c475b35427f9f5b429c61fbdebc182ad6c77e8fd785cc343210d6f91d0900c9ba1706548397daf31420ba6e9bb5daf1441d21c888d3ca5ef5f7d261b4d850fcfd9cb67749c67ca7837c0bd7ddd414a3ff5eb152094f6b961475e81becc30d21eb948d3aaa6f75552b659f418bbca0c5156a38c571ebd52c3d73568d0f9e2b37ccde7d647af752d2bd4fc096d9dcfe9f52e32007df547ee645ba33249759059dd9844bcf5c8d1a1fd53e8bdeb877eeaace58468c8f4be6acc6c55844f87b037d763cc0b0f9778b0585cc7cb5841decb375fb0580bb67c0b2f354d9bab37462c19188563d86e0366496f482b11adacfef762b925d028bd49b5ba07161e6069f338b1b21598742dc1feb043a0431c7e86c8cbcb3565bd72fbd6c051a0423a92eb7b665f7613801d07ff64b0bc7ae2e7187d3e8b3cf49faf29119be66d4846a2fc650e7d1796aab2aaca966588536b1cf65586ac13da2e1d82ab596ce4886541734a789d87215ada8f63e8c66383f9c3c775336a9e18be6d7ae0e0aa94c41c 0x5dc385a9459b526756503c822d653cd0b9d7171b0ba7fea0d6e2cc4fe22f9630ec92c48c14c5fc385b96af7b8a6e284f8f8fa860ec3ab63d5e2aa76d25d43b01ff1df51905b036c8fe3bdcef7d0706239b6c4b15f16ee3ae6c61c953322cf8c5561921ace49e7df58cbde24c24aa3bd5c83c07a4ddc83d42e5933eadd59b992d62ee2d593f5b9077ccd84681a89cb9325bcbcc49b0f700baadf5c5dfa7e6af0ecb9db090312c3985ceab866f977dadd7ef91fa0e561d82dc4b07e29f133aece04e926c1820dd7fbd9dd4dec5e4f7d5ca20dc898765af12c4ec5883ced09d0a6496f3b79771ae3aeb922377def1dc5ee9f7bebed6f05e0df41ce87b6044cc89f13f8a17f960850854b139b9125f5eaf6070f8a1133f13f8a17f960850854b139bbd5ec3be9a0a9e27e853d7b5815636311622e23f90c90d16685b89d13ef3b582f750abb6c0bb1b11933f1af8e97f83c874900b356dc4f93b7d0dc7bd8abb6c0bb119fc868874b07b713efa1745fa687a17fcee0d0f479b21ab03bf920120966d5b83efab17e8764194ea0522b77a9abad1fd48120ca743697e4824845909bbd4837daa0dfa0a422446a4156b972cdb5aed6f0bca12aea234db0906a7ce38a5f74c38ec9bc453e207d3ec9d6d3b7bfa09e9569df278e65c4834f4a062886a5f53aaefaa9519bc4aac8b86acdb61e65c4a47f56cbcb612bb0bcac66659dc77d4b1)) (branch 10 0x7f14fa81db05fe65c4ae2f7008be4a04a6599775dbc705db96712bae5ef2ebeea262f6481d938d38c34f4a062886a5f53f552a33784abd6e2fa340d59b6c3c8fead9796c257617958ccc4ae3bea58bf8a7d40ed82ff717b8045f2502532dd76f1c176e65c4aeb97bcbaf8cd4b4dedefd3afbf3b7a832e4244e7648e38fdc66ec9ddfa53c9ea6cf4e066f507a87abaa3ccad577ea5fc5d9784a44a658bb05dbbde25233f534a82647d55aac3295f2e5f575ac6dc1c4aa75c64acd582ad64f236d59d8a805c5ee3929d899faa2551323eacd57194af972fac2d401b9192b1d7192bb564ab5b9c006d591d593df62f1bca952baabccff0712a92b1646ddc72bdbedfe5255372f3de65b577ccf1c1c2aafad34756da55fc358bae964724edc004a3615beae960965ab455ac75c8c8e5cdb5a805e4eefba7d7b5ad57cfe256a6d2afff92c12c965cdb801793f757c5372f1fbedbdbedbb3856face1556005334ede229d7dbdbbabfad36c62fc1dfb66f03bb5ede292c58c1cd9fc5b18bedf6d4adf5d4a2f16c62fc1cf7996faea59b0af4e157b458aac5f801dbd97b2a653f3fd50efc7e7a98f4b0336d3f77e12aab4abb591e79d966da76b1bdda77c9796b7b67b7a08fc14fb9ccf96a001adcb987973965f5b25cad919801323f5dfaf17f973ba84164970978b2e77b282cb7002646fb4ba85617957f4b5d96c7186b8974c5e0d7f (branch 11 0xec0f553059b88985d6e6d11a06c36db0f2d7f61e5c56c26230b8ab6b332caf7bfafe6d314fae9d752ff7ba5c5b3684ba4c02dc59bdae5d1b965750bdc57da0ce2d36fb19b072bec795bc57571ecbb6d3b8b3d978d03cda7d7497ccc5082cfd81f6097fbdc52ea4be4c12df692eadc5082cdee97b89dd57485d4bd938765cef95b8945019efad33aa7d19db7b8ede3a99d0cd4b4dedefd3ad7b2771cbd973bf4ae91dcbb9a801ebdeaeafcbdce2c033ea57f2c1e65df335b8bf97497525f260965d25d5bbdc497f2161c67ec04c11323ec26b0c652be5cbec45adadb97b2611d71930dac52ad76d2d6dab375a8b6f74bdefb6a57b8c667ec0fb04bfcba9304984597b6ef74bdd5ed4aeb027f2609308b2f6ddeebdd838af6fb66e5e7bccab7d670af6fb6aee5ee71cbaaf660e53f77fe585cc87b8b2ef99172ece0561cf66276a75bbafec597b4c6263b5904c95adeeaa65ee5a9b5add6a2daeda5d60b6f2d305d624bdc96bede65ee41665eff52b5844c3f5b6aab5bdb6bda18b0bb6da7716560b32d6bd987da9d7d98b94fcfd62faa066da7eefea003ababcac676f6638ebe044322f73f2b32eeda70f45d993d3a7f6aaa664b96a973fb27eca2ff2e73249944cb2c9714c946e5aa5ceeab7c9a8e0be967b3183b43fd8e4c83325fd93f6517fba99924c826516f6a992dc97755ba9178b7db15bcdb478648b9b63b66db66cdb 0x1d96fb6cdb1dafb617ebcbecc6c77e56e4b4c6fb1d320992d65156b93155b5adaaea7b6a5fc98e4c82c52dded4338bdbdbb788a669dbda9d6eeb5e5bb57b7b75f33db8eb1ffcfb53fa7fde70a16459c1ec8579592edf4cadb1e58538b11983ecb62cce584cd9ac21d9d351debaecbdebb51bf92915e0d35932c99c58ab3262bc1a6b6e2bde53cb27d79595c597c59867ecefb3cbfc948a24cf2681664c948af00b77d77514ca33f65a660991f0b6b38652be5cbecf5aeb6e4820b3ae326735a055a819adb5655eaa3794bc87b814d178ff20b265964a377903fa517f20b265964a37790a1678c20bf5e565fa666bdb5955ecceb69dbc59e70b6e2d33f6830d7f68cd65fe2bcd71464f266133cb2526b8a2dcd77037571d9668bdb6dc5bf931099858aeddc5af31316c333ab3adfe2bcd64ce267962bc516efaddd4be7529a667f15c9984ce2cd6ddd5c2f4829afe4cc267166b6eeaeaacaaf7c9bc1fa9330de05b16d796edb15aaaf1faec571592af2fb3303b62910ceaec1ad543b7beee4354bdddc62de44d7361b8af35d54f94cf5e5d2a8d2b9ff933099a58337362285d5d2a765c0a7e7ecc4cd267359e55aa8cd6dad55ee305c5a598e2bb1dfc99a4ce2cd6dc57a75dc64ccfb3533899ed68156a0628b6b51afacfe05f7b57695542faf2e29759b68f9feea60c4cd26716f226b6ee3557c791629fc94099a5bc8833775f)))) (branch 18 (branch 15 (branch 13 0x58a7ea099a4ce6b3caacc8aa8de44d6dad57ee30fcccd3f9fcefc5e5fe383faf2e2975427246c41b37fba983133499c5bc88bf35b771a9e2baa10e13fc5f250266960cddd7ea2c9ff4a1d99a2295759d508fe4cf26816f22016e0d35dd469e2fe4cd267166b6ee3562790fc5fc99a4ce2cd6ddc6c57ef0648b4e1664e9f711123b7bca476dede9c2cc9a6608f5eb39d73fcad9039fe67cfabdef32efabef28daf2c66629599af6f6775f6e53f7b6f9f677ef4e3af07957b83ab2141d002298abfdc16f2e98b1beabb2f0f805c0b2141d003fed2ad32ab7700092fd64283a291734edb8b2ddc71ec0c590a0e800ddc7265c006c5e2c8507375ba2604bddc593feb2141d14b697a426fcf16296ea0f59a2c91d78a2fd64283a00453157f6ee39659cb282dfd57b42a0b90a0e80114ccfb71595c6768efc2f4377caf60703f800a7136cf6f61d655f5e9d96a792e5db4dea9e55199eeabd8dc5640c0b9a6bb558adaf2aeb8c238e7c1d88d6f63b09179cfcd9be3d2f73628b1b0c7351ef5d46d9103d2f38c903dedeb29b61700c9b77c1ce60f46601e8f6bb6e39b49b68aa1b3582aa6718cf0da1f68b055aa8faa9a4c81269d67f5b9ad1a06d48aadb61e6da2acc87da8c368c36d806d84d561b461b66006b903336936d758fda19af14fb38e9c2ff36936d156f3eebd3593389a259b49b6ba8df2127b7156e35c0df5f6aa6bc57 (branch 14 0x4c648b78b34f8fb3bd5e2cf0ff687a86d903c7144367a6818d10da5f69b01ab3fd54cd66709a9558f5b8051a06d56db0f17bed5c9cb6135984e5578cdf5df21f67601c53ed03862ff755bac6fa08049924cd2de7dd7a0cddf69751bebbaaf3aefdee0f3e3f8f62eff29ce73c578c3134ba6324366fd9deaa67b231343adcda2340da2db61e4ffb4706b6134980d59e66e07ecdcda629f5d3944bfdf5de726d097499c5baade7cd6ddeae35f687fb2fe4264ba59b46ef4f7a797f21325d2cda377a5144ef3ee7b9e894f83f0d0bf94a55ad4a6d6b528513f50d74b368de6df1ceebbaa6e523f7d537292ab7d66cab369dd77d4df251bc0f7af8de057bd7cb29b17aa3d94f7936d7f559b4e626ad85d1ef7f7e964cd8d89af16698ce16f1679f1f687abc5a21fed2f50db339c73691564f0da29a4634c36a7daac146ab1f5533d9c8135aabdd6e4e2340daedb61e68fdaec369990b6136186d18642ba2666d22adc0df41f6864e629f691ca25fe6d22adf5dd7ae9a4e133899e59b4bac6fa3145bb8d79f7037d62aefab8cde4c767522c1a6b6f25e38e603ebbf77cb77eafee4d95beff537326d3f17aae7939b46e9c5d5df5e6c61925c83d97134e29ff1c961b35338c6786d0fb47d54d2640934fadcd68d036a36d8792e643ed4c036c26ab0035c819925758fda19af14fb38e9c2ff25de7dd7a6b2631338b751be426b6e495c 0x6b81bcb7937179b1873f14e3364cc1becefb3cbfc9714499e4d02c02ddf5dd45cf422f6677f6f47199afecefb3cbfc512679340b00b77d7751e6cebd61bf0e7b3f15cdc6bfc9a04d12c9eddc0d649e939cd14cfda1f6897f93c9a24d22c9c6ee06f3efad46714f9c3d649451a645e7e2a4973deb05679a2f3f15cf7acf5345e7e2b9ef595517279dfe7c8bdb5c923fd0c2ef1dcd9fc50be01c8ed21f38ccd2552d0ded2390e43dc79a2a8ad291da68c99558b8d302f1ccd34d3505e3be21d6adae6f93558999908bdf6b7dae5fe4e458cc845e9a24d326a164e4c83717afa0bac79b4bd4769bdbf61a9db599fb57ed62ff1633213404d326a16641bbaf5d622f14ad8ed3c571a81cc99fb57ed62ff3404d626b9668b775ebe81c6af447a6b1c77fa8f7b7cd7fe5f3e29ad3e65b71ae702f39f88ace1ed8555df104d975b56f6955c6de7aefaebb9fb73f8b097026e1374b3678b0821bbdc39b67d6c4cfdb9f6e97f8209ba4de2c956ef70b88cb8906769a2fe4be4dc2cb8377b8ab3defa5f33f6e7dba5fe0826e9378b255bbdc2e239b7316c4cfdbbf6f17f92a4de26f9643b771179571bb8bcf0f4d7d133f6f7dbe5fe43937c9c0597edde56f0f5b85f45e6e62badeb7f92a4de26f9643b7795e6dea97f26f9380b2fdbbc3b8dfa969f70fbb7e4e0270960b0ddefeb2a3eabaf28ede797cf6bde67f28fe67f2701bc14ef14f)) (branch 16 0x6de58ff6d7963d776f1cbf15c0a8f7af5386c38bb38fc37239cbac0b2d22cdb8b2edf51db4b8e238fc9c64e42c59b71612d2eb2cdba0c7645fc9b44e22cb46eeb03f0cf8bf93689c45968ddd61df8b4fc7df24f915baa63fe9b54b89fc9c64e42c59b72d2eb2738b4dedaff271138cb164dded3bb8bd7966f01fe65ef32adab6bfaf2c7b623d5968e7a197b6b7271cfc40f5c9c75e73dae4e3bb895e6e3163626f9cf7f893e2697e6fbf9bebb95ece4f5b1eba87b50327c4cde4320c49513362f16c5bac373faac4d2fdbc574187f16266d2537559bdf5e7127b69992fdbebc97e7b43d6c3939fcdf24f899bba6e7c56faf3b6a17ea2fd6c62697ffb774d4f179caad8f3456d53947b55190f1632e1faad869ac9c9b399190b3464f89a5a38d23856740aef1c6b4f6fbb1cfdb9ce5d8a60f9639ce69b99f73cfd87aec77e8ccbb1cfd8dc53466467e9bdbe3d370ec1b85a5ae39ce7aea10d85e56cbd79f9b37cf53871b82fb6cb23675ce4a80726f07a9b3cde79cd9cc07f79fac95b36dfc736079b3cb8487fb7c9cd58733257ee7fba0bfcd9e5c2f3326c9cc4e82cd9e5c2f0f26db92b79abccf66cabe5bc1dcf3f67267186df4e631ce1ba3ee9f553a999b275f5b9328d037636d87817f7664ddb09dac26ea16664adc2bee8c99c53ee63824bfdc22e192649cc4e92de6ae17021b92b787bcdde679ff3228305eabab5256e (branch 17 0x6479df3f7787f1e9f0bc3f173f972763e7fdd6bd5eae4c36de83d695657cf55b3f156d7cc7eab323cd69562de7abd5d961c6f8a73c72564386e64e731d01ba7eea610feaa75b2104eceb72691a06ed6db0f256067ddb8116c2773008a8619b85fdd39358a7dce70517f92b21ee1370d9344e7275164ac87bcddc3204b7799b845e69cfe499060bd42456fcef087b7bd78b7dcf54ff21c9be4e62c996ef0f99201ce5e639dd4b55e655f57d793ae4ab7d66caf6faab2f3ba97abd64a9b6541eb4ab92994dab67f55cf27255b5fd55eaaf519992b2f3cd5e30d49378c6f86e6fb9fd54e866649d3d6e4aa340dd4db61e04fdd59336c275b099a8499b847dcd92b8a7dbc74d97fbcd5c2a4a93789ce5bc3dc264d377bcbccde55e52f5722fa0e6deec664afdbff7317f9324e6273964d37256f0f79973cb2df41d9bff9a0f68cc87fb7fee62ff2649cc4e72c9a6ef0f799cd01c8f6ffab8e61dbee6e20f3f716767f27393a0b2664db779ae7d5cb2cd8cfdcdf7397f9344e7274164db7799bcd769797f273139cb269bbccd6f1eedef15539afa097921f34072be83cb9fd5c740ede36974fbb3816701e4dfdd04ea33023eebfbb0bfdc260593a89d85bcdc0b6e045c2ae12ef179ba3b0b38c9b49a1fee9275199374ebfbafeec2ff7098164ea27616e1102db9374ebb855c279ba2f789d3751ecea27675fe289b8cc09815f757dd 0x65fe0513ac9d85816ddc26e157513dd58a9d66e3f27613b4b031bb85f391735d98cfd9df7617f8164ec2769606377d770b77d08bcfdbf26713b0b02dbbeb737844cefc9d84ed2c0c6ee16a2f17abb39873cc15b8175093e47268bda4fc9d84ed2c0c6ee17ce545fc9d84ed2c0c6ee16aae3b21ac3aee3375f542c0b737d6efb910aaece059c409737d63fdbb4eb9ef58ef29766f3f14e6733494e798ed277f14e78a763b49da476059c7af14e798ed273f14e65cf30ec73f15ebc073f14ec73f14e7981922f3f14e7983ddaabcee7d77cbbf88e5fae3938e2f06332dfaebb2f79cf69cfde3fc0f98027893c8b03607cc0b77c073777ae5961c67ef0fbc4bfcc013c49e459816ee1f7c060ba0c5714fd5eaa67ef0fbc4bfcc013c49e459816ee1f7c073e299fbc3ef12ff3004f127916605bb87df01ce45cb43719fbc3ef12ff3004f127916605bb87df01db7944f0fc9e24f22cc0b77c05435e7762f578f7ff27913ccb304ddf02e6a5c5ef6bf26a93c8b302ddd795e6abcbe7b5e79733f949e6b55eae05b519578e609357abca57cf88e731df1aad79f57a542bd42d7021ea189e5d79db5f79c53f6bda8b5fdef3089f04f96be8ab5c25713309310dad70745aeb86982985be1fbb0d571e618dd8ae0a064c27ed9beb92f2af679fab1c0c736b79028310c369e9cf2f563ae09e79bcf3032611b71edeaf59846eb833feac703))) (branch 21 (branch 19 0x1bcc9699d78a2fd4de6064c27edf6e2c0c6d5e653d7b037f554ee63bda3d60bac0c96b4a6e780f3c17d0de78f3d15165872694c4c0cc0c17a6f6f9fce7ece4e3340be4dc76fe4d2f9acd1fca6f98aecfea71dbee4ca6f3f672676fb9edea71d7d8f53ca6b9ed5d9f072f91671df9dbe69e4a9ebcaf8ecf90020362ebe85ee1db796170626341bc1e5f61dcf6de59dc0e4db257ac53ed7126662262662bede6188fbf2620ac311fcc44c54c593f186209fb310598798898998c6e62262af2b7c5f36f2a21f1e658f32c3bef2514bedccfb9cd07721e61fefc27e9998afbfbeff2ff7c64c713f49fe5987be2e639b98abe36f8c73f9734182acfa807c589f437d96629b987cd800e42eafe4a84f82cc3b77d8c5dc73ba8ea9b948fdf55cc55beb365558bb4fa19699c00bb7140179eea3ea7da6cb9fed54f5a55b9d76315c0390baad8bd573c9cb9b9864f6fae2b4d55573c99f562ead3383ff83a3c128abd9500087facb0d825c61b0666c7d98c363ef89b0561b1fcd8ba84c392e30d827c4d82cd8bdce61db9b1757ba81ea9eaec7a9c7e4b24b858a0ddee782298ef965a6fe4b24b858a0ddee6e6f6d9ac2bc73aa56d52cdf079833b0ab92e697e52f3f2798612214fd2cda86b255aa84506d46e0e84aaa19838f660f668a0b7c1cd8cc19daf830907d5d4e1831b3b6e268b4cc4be9df5c2ff14097099858aeddd2ba8794ec5 (branch 20 0x157331412899fae7d985fe2b933099a58337750babb8b97bc4cced276f99fb37ece2ff3593389ba5821bb8d7d7cf72f14cfd9bf6717f9ac99c4dd2c10ddc6bebb858bc5f2cd1da42b7067245ed2769d7e4cd267166b6ee3739a266fe4ce26e96086efad55c6777818ebb801d5bbd0cb35b9b89ddf78e5f30abb32e33ba83b494f5df314f5df31ea70ef9877cc73f15e61dc8bc823b49cfc573f14ef98aa4ef98f302d53ef3e004eb1ed013743b33b7e9bd725893712821c4ef5f3b7f26e9398b265bb88e7cc5e698efd69bcfc47e4dd273164cb7710e717f26e9398b265bb887245a6f3f11f93749cc5932ddc4739a60ce16a929e9cf5cf5e2d52ebec99b54baa762d3d83266d3f77c0779c53dedf54dd3ea732ece1b690a5eef6f9f6bb573d9d98ecc3ed76be72b12edfe7edcf999f739a0ee5cf0817dd981479ff94e95179ea7159915cd8339de714d18f8cf538a6bafb305e667dcc19c943ce4fb4d0a1c99e734daa5c5396607b33477f15cdf83b6714c6b2c8c151bcb2073cf79b5f13eb004fa1e73ea6dd66ddf055499bcacc5c53313f7eb019862fefe834c59580cc317fc1a62e2998998d27f3019862c9ff0698b2c1a62e639b834c5cc4df197c6f6aa01f42db0fde6fe15c65f4f3f6727267efdfbfcbfcc6e0a314c713fc8802cc6cc7b73137c65f1cefd6604cde57efafbf4bfcc613f49fc598d6ef89be33bf57fe7 0x8ad87d19be977d2e67efdfbf8bfcc4e0a854c692293e8b312ddf19715e7d94cfd17efa2ff3124fa27e96631bb8abe27ba2faf38be9e7ec6f01bc1cf4979c37e7aadf5c55579c0b6fa60af28aacc0f67d0cd321e6860d6b8971fb26a74c574ded0cde566998cfb7bee56ff9a7009ca4c139586249fb312598998c6e62669bcade6026f6af6728e6fd1598bda19fbfbeff6ffc031a98e27fb09822024c164c4c7b7262632f8dbe38772f3cbce0cfdfbf7f17f98d27f13fcb31cddf197c6ded027ec579bf8600ce0cfdfff200bfcc6e018d4c7910044096301bbe3af8f1e5e5e7067efff9005fe63c8802204b180ddf1d7c7ded39bfef2ce645facc25ed0add3d5bda7f806344d027a96611bb81ef8af3f70cc9d7183fc0e51efd5ffbfd66045bce2f69fd2d0d5bda36e63dbaadd408bda7156c7abd9a03d60c03ca19fbd580176fc80806c4ac00bb1fc03805364c79100c00bb4881806c4b00e014d1180dc03805305f097c7baf5f5ec40033f207e4137fc609104c31e441cc79663e309b98fbb02ec1f38af620019f903f209bfe304882618f220e63cb31f184dcc7dd81760f9203a597b47690cfc81f9045fe304882220cb184ddd81760aa206f3993278f9048832211a42956ac48c36d46e2a8cbab0731520cc3ed17612de7331478bce0e91ebd9f0007d1053f20ccc60fc826187f90930e56187fe61e30a30c883618722126)) (branch 22 0x1cb30f186dcc3dd837613af8c5ec410a7267e41fc842ff186442110a58c46e306ec2bb0fcfbabd882067e41fc842ff186442110a58c46e306ec2bb0fccb8bda0cfc82f9065fe3088832210b186ddd8376105bde2f6833f20be4197f8c2220c8842c61b7760dd841717b1040cfc8360c1f909182560c1fe30630c88460c12216304b183188dc60dd85761b922208cfc83f9085fe30c8842214b188ddd85761bb2e220ccfc84f90a5fe3108852218b18addd877623a425ef110b7d79acedf910c44396319bbb15cdcbc5fc886221cb18cddd8ae7bab7d79acec56efafd10d94f7cf98eb38e7e29cf507721d5ed02d3793537dffb7d7cc7ede5e90639f56d5b363c05bdf6f3f6eb38725016f6fd345bd6701910b1344b99123b66e365aa3d9645c65262c7bdec45e9c7abfb9f098439e5ccb99ba9c48c0b56456d55bdfd9a7646323fbe463225aa5ee0c99b56456d44451d848c896a2dd28c896a97b8c96ee94644b55c6ed562597b3cdd699fb37e4497f8c8222488a2ac64b774ae35d91cff97120c0ba97ccfd9bf224bfc64111244516325bb8d7642bacdf589b9c19f913f228bfdf23192445111658ca6eec8bb27bf55cc3f6bdad5bf3f589aeb4cfc89f9145fef918c9222888b2c65377645d93519dee5b0231dd6a67e21f6697f8313348892c64377b77194c10fb34e13f225a450ca57cb97c8b5ab25b8c82224eb8c88a691 (branch 23 0x855ab2e325b5adbab2ae35d91dc4356eb4db34a5ebc0d4656ded6adf5d8aefbc98acb6f087bbce7579df3ce78af566d2badfc8892228b192ddd90e7b2227f222888b2c653776485ecb75bf911444596329bbb27ccbd915c8aaf38199bade75626a47e6b6e0d81c79a4426fa0653048c29c99ba6917ecdfbbcbfdf2316c8b0389de445165b916325b8b6e35c3bc887ac4ce0fc99ba68b7e8df6697fbe460c4cd277962d81cdde2dc6776299f8ffd18bfc8a48c4cd2c19bbadbc5efd5770fda17d62633f1ffa317fbe4645246266960cddd6de2d6df99497f21021f2c5addeda10f8fa46266b5de55a87419b5aadbc5efd5fdcd6ad8cfac4d12a72175626895d2ef562574b17239e47d589a25cd18769c859e3652713e428be90a2b14cc5cfa1b08bf66c8a5fef919160c4cd27796458b9039bba522df4dc6090f5625cd1832919fa7fd9a5fe458313349de581cddd2916eb97187c708118b12e6101948c46fa79c27ecd6bbc652be5cbe452d4d439b860c4cd3ae3277b48b2ad595039b5652a9ac5ab26e94375cb8c38473cbce3f24624f2c5c6ef15ea17f1590621c897146e70ca5ea989ff669c27eef69143295f2e5f055ab25b81c4ef3ae32229a45956aca8c96d594ab16ab95b95d2916e35c39e05e9248dcd3c5327e4cd277960737719e66f858ab99fc9de44516325bb870fed8c8f7fb4bc9dff911244516325bbb22f8e 0x1e5e5fc8892228b192ddd90f55897380bc9b990a02225589a25608abe26a30ce73ff6d5c60760b8b37056bdea8fd3b0bc5e7823b63b26f6b3374d305f65301bedd8337fdf231930698282096b255ed1374ec216e941a086ee9464c1af937c88eb5ab12f4ca79c76cf5e7a6ebd797b599fbcfef66ff98527b64a80c24fa3b085ba5312ddd2993045f057c2bccae795c8fc9ba4f32cc1377103b762ae3cc5ed7f93d89f459896ef85edecbf93d89f459896ef85adb57a5e5723f21027b16615bbdb7aac4b9880ed9b163b81652c4b1333f6830b7f7b4b6d7d036ff96e6153dab6eb8927d1d8496d8cb74a5bc4b139896ee94b7896277037c2ba21eb12bde8cfda1f7b17f98527b13e8b312ddd2b81be17cf7139a6669e51624c74fbda073f019a321f22beb12090f4cfda1f7b37fcc293db25406127d1d842dd29896ee94d37037c2858ac4b9b4076cb2919fbdbefa6ff98927d64a80c24de3b085ba5255bba500df0b7c4e2b77817a597acb7f90e1340b00b7756edbcb2fe4384d02c02ddd596257bd3c39eb32ec3418f9c059eade9a70e67fc0325537aa049ec7612012df0f00cc2b77cb806f2aef1665fe4d026f164ab77cbb81f2d0eeaccbfc9bc4f62cc2b77cbbca852e620493cab23cc99a801e57223c8be78b32cd04d74ff1048649259a8ddf2e22fa42f75665f3091db3f921924966a377cb88be9cc625c0a5c5e71f90))))) (branch 36 (branch 30 (branch 27 (branch 25 0x492196696ee81f7bc5e71f90492196696ee81f8b32f9848b1fd219249d84882df0f11351bbe5c45f4b81245bb17f2432492cd46efa5df7734215e6016434e188bb7ac9d1a22ccbfc90c924b351bbe5df4f9971665fe48649259a8ddf2efa6ab6ec5ee86ac4b9c1bcb291bcb906fbd9260e782ba86fbdb053b5d979ecfacbb39ec93ebd73f9d8fba4dbbc5a77c96f2071cc54419cc5bd5e9b3db6c5b0b8b12b16f21b1ccbaa0caea44969c39c73f0edab7d78b12e70ca4c6acae73d4ac77b944969c2c9076dce95892d8dd8d55beab294545e3b804d367055965303128c7102d716df106861e9c5605d8ed90c62f017db5ef65bd5c55d9115240b77c0dd2bb1e2a760c56606259b3f73f90c10f962d6ef81ebfbc0f3fe2f20c19d57650f231eb12fc87c90cb34b775aef736e046771bd537293b87ed3f5ab7d762acdbae6cfdcfe86c87da8655ae98b5b0b3581f3a47f2fb73c63dde73a17e607ce396624c679e73a3ff9d0b17b99b402339d5965128c70c6eeab48fb581ccfb9fef65763cdb90c12196f536f34b774a2dbc0b9fc5820c1fa86225f90d90f962d6efb7437f1f486488d492ad75259b6b55b7d233ab12a6dd28979facb28c70c7ffbd912192216f516cb36efa4fe77eafe7eb56d0fcb20d0dccbb9fa25eca69486492d4a2ab35586bd4d46d6b677d23fd6594c09e863f2442492dea6a3734deceab42ee4604666d (branch 26 0xc061eff589537f589367f5624de5d36cc0631e6acb2981891e3e0299f92192216f57152cdbbe062dbe90bf8be8339f50ffe4864885966ddf4a43981897d1124925352cab5064336ace06b677c0df50ff855ee77facb2733f9fd56fb79f7334ef0fce63990aacb298189463ba8923c5c6658ffdecaec79664884925bd5c55d91351bbe06e95ecdcfacb28c7fc910924b7a9a8ddecddc57f2442492cd46ef667f56607f2442492cd46ef81bd9bb8a44981fa4a4a24b6a7956ab9016d59c0d752f81bc32cb21d27566062518ff92512596ec880b77c0dd2bc373c57f24a24b2c05bbc33d8e6a808c598189463fc2925125b53caacb22ab9764405b56702ca55d55f0374af0c3ff3290620a98189463fd1d25125b53cab55c80b6ace0594ab957c0dd2bc31ffeff5965fe0b201cf3eabbe4db51d1d5965303128c7eb5d8752bdcd41a5dd65fdecaec78092592796f57644868b8ddf0374aec7b82e7d659764a33f24b24f2dea4345c6ee0bb8afe426494590cddeb2cf94efd5981ff2500397bab303128c7eb7f2132442cb36ef81ba5763de8f13566062518f981c3ff48849470a39905b8abb2243377c0dd2bb1f30387decfca27acc0c4bf24a24b2c05bbe06e95e1b9f56254a5727f925927962e3721ae0b936511fc92892cb016ef0c33159817265f03302177356d3335394cd3de0ceacc0b9315cf0022e4c1135e7e3444240f5 0x98189463fe48649259a8ddf0374aec7be9e7d5897e48649259a8ddf4b9365fc90c924b351bbe951f1598189463fe48649259a8ddf0374aec7be9cd5778b30312ee14acc0c4a31fad672bfbb1dbcc6b3ecc13423f69beabb2af9957ccaaf6d7655e7f58c7eb7f3b197c637e78b30318eeed6f24e832605cfacc0f5be76bd2adc43712576045bebc598898b96a8a8ae6a5bb1d66062518eaca5354f4e02dc40edafcebf38660cc1f70e78057771002dc401fc075fd3fc9c4f95a3e3b7decd3733ee5ecd369b939dcf3f6773e66536f9d37b7fbf2b00f054f5b4da6d600831609965134c0c4a31e5cbfbedaf70ba9689e64312cc062dea0dd5732ee5e98acd95687cf398e4c66cab4b04c4a31e5c9bba5763f3ab04cb28c79723769cb7763f913f5826594b95396dcff5e1f885f5827f6eb42f56096fcce8ffaa1382631e5c9b17eb04cb9375a0bab04d396cfd63f5609a72df913560996512733fb36579eddd2785bd609965131bad85febced8ac126eb67a1fac132ca26bcf6f9f5609964da49825baaa75e76c42fa8bf5826594c0b77c0d74a16826607f6fafdee057d4d82a7f00e9e162b162e66f3ef81150fb2c58de7afaf658bb7c0d74df1cb2d2f3e6042ab04cb289a31c543170c6ee9aec773eb04c4d303128c7fdb3d2bd609965134c0b774ddbab2c9b49704b6b04cb26c5fac132ca266eb0c3e2b165036e1974bd7b2c)) (branch 28 0x59acb5c49eab04cb298189377c0dd273eb04cc0cb9367f56096ddfac13303129726fb755bf3f3fbcf02c15e7eb04c4a31e5c9bc54ef16323affb7165c8fab04cb289a2518eddd2bb1ddfac13126fb755bc0406417bcf079fd6960989a2518ed85f582659463cb937cfab04cb26f3500645995d7fdb82d597e2d58265944d30318f2e5fdc586ee9aec773eb04cc0cb93d96c2eac132e4dac1318edac132ca5c9bebf59b493536b32e2b2b32d90a59b4935792f3c59b4b849f22cda052e2cda4d2b36ab36b32e2b3dc59b4996aa84e5c72ca2698189463c8042de77e87b70edd1cebc0b0d302f8dd56cbd776ca8b216ceb658a38e5c5e3f787cc3632e62f73be5d96bcf9e7a5a9a216e0b74f341dc8be1f307d874f1514965e97ce05f72ecb4f67b5ef95150474f150179191923b9790e21739f0fdef1cc4fdef2483f7bc165ae99fe3336a79c99ee7a6df3e41d82fdce5de3216f9cf6e2f398fa96cfde1f315dcf7c9f97664bd7598f4ffb597a774b9f31517cf6ae62e05c4f9fe693cf6bcf9daf3e62a02f3591cf87cfe60dedf9fa78a9dce6abb9cc1e339a0c6733c672f5dc4bd750a31cc79f3a6ecb4f4c3e5b765af3e7ba790b19e7c7a63be31df19e7d45d30a7fea7ef4ccbd2a83e5acd15f3d3e7c731ccf197a0fd2e9e2a292cd51e7b53f4bbe4fd2cd51e64e70079719a04e5af485748580160133355247c2be165fe48 (branch 29 0x20b21e2cbd3676a8e914c28c0a0666abe15f0b2ff2410590f165e9b3b54748a76a80800a33f0bf8f17f97a21e2412cdab73547483af414a8bfa95b20a3769fb6abd39aaa42ac115181603fc78904cc91f0bfa117f3b6b2112092114ebd484d9d20edab1aba17cf07f8f12099fa17d0cbf81db59a490490ca075ea696c0e84076d4f1e0bf92092116426cedaa41fd21121b514ab51534b746cc7421614add6f47eef2c2ead3a0cfc7be845fe422422432cd2d9d7a3a153e005c54add301757cf8333f1efa117f90890890cb34b675e8e842e2a56d7962d5e9d34ad85e603a1efd21121b514ab51534b746cc74277abf92112196696ce854e8a605aaee256c2f301ddeafe48448659a5b3a13b2ef9f075d553b45aa0109ca56e4277abf92112196696ce84eef13e7c18b54286e9be640a1df3dcb7710a38a172d7a7d2860201145477d5a52381ae5199a7e8ff496ff9a66a121b0cb2499965997351b9967651da69851e4b086c667e8ff486ff996490c34924cd259a66a37349d94765d3b5407d5b086c667e8ff482ff32c920924b351b9a4eca3b2fcca6a020267e87f472ff32891c920b32db3b49d95dfd26a02e7b911a585bea77f49921ad384374dda7ead850adafeaa3c9d39a6b718f7309b672a18bd52b7e77845fc91c920b32db3b2a9817aa56fcef08bf9239241665b676553ad7f48e490d492ad75265b746cc7650fde 0x5a99fa3fd20bfccb2482492cd46ceca3b2e98533f47fa417f99649049259a8d9d94765d3d5008ff924124966a37328ecb5a7c072f961638c15f8eee472fe48e4905996d9d954c058e30817c7772397f2472482ccb6cecaa6af9d276510d1f96a0123a790a754a4f03e7458b14a11fe65a4b24c90c599721a5db7352431c0d29016c24b1b188b14a11fd259264862c86976dcd490c702c6ae248fc92892cb016e6a1d0ceeeafe492494590cd9da8bdd242d295797f584ac33dbbd662d3be6acd4a76af5ae248fc92892cb35202d9d0de6535010926e0afe494496580b674305e93c0f08f55c4a0c74fa63f29259bb4fdb90cbd35722b9701ac2a767148590ac2519fa5fd30bfcbb24c24d2c926ce85218e04ebb752ae3b80f9f7b9c7ae276d94f5eef2d6915e4ff24b24c2cbb6e271c0d30b60558ff24b24c2cbb6e271c0b1afe42a496580b67273bbabf90a9259602d9c9d4f5642b02ac656e272d38f2dcf65fc85492cb016ce4e1f1cd0afcb38af2d7a7971cea42994e8d0a6411352cd0b67423b2a68698577f214ca746816685b3a11d9534286a42994556e8d98eca115e9cca792d2b701ae87cc649b115ee2417a74ef2eab24d66d7a7329554f92b954895818d280cb8e42995f925926165db6742381e3572fe4964985976d81c0b1afe4964985976d81c0850b32bf24b24c2cbb6ce05e8c8b89868de7c1280c85f925926))) (branch 33 (branch 31 0x165db6703dfd04a17b9115400bbb8ef58a3de5ac85329d461f9259261645976d9d08eca381a61642994ea30fc92c930b22cbb6ce847651c0d64cf6be5ac85329d8fc848918b22b67423b28e93530b214ca763f2122462c8ad9d08eca3a4c7dcd5ed83fe99f72ddf5772dc9f53de585d590a657e42448059ab6ce847651d261f621290a657e48048c5915b3a11d9476ae980bb926015c7d8b214cafc848900b356d9d08eca3a4d4fa88798bf909120166adb3a4d4893d6b947d275029f5d2010bcd8f279917a7d3ef20fe07d781aa774fccefbc9d3f33bef274c042f1fe6763207c39df2c04296b823413d096c6bd29963ca9b63c72ee49069e940c510d4feab55de4f34acc8b92bd4775b8be8d03586db0f24ff58612582f6c25a6124c05eb2733248e00fa9e2fe29f5003a3e467f5692470e3b2317e8cc940b248e5d3a4f17db97672e1c2f2379315349a2e999925f4ffa87233fa8c928bf46649a5924d9cb9175df306b66c7c54cfd37e9fc8cfea11728cc93cb171b3a4a2ff7ea9afe7a6abc53fea11728cc944b1722eb717eb76f772e2c4dec57e9f4664a058bedc5c1e6cbff791b153d5eca1fcb1d44858badc5fac91fdc81c3fbf5797fab7deacbb925170df1eeacbb6fae27f565dc926ce92eb88bd5925171b3a498cf18578a67d356b77b9cbba3324f6a8156b7755f977171ba366924f62bf4ca3324d6a7956ab9249 (branch 32 0xba366976af7a83fef2362a62b623a690ab592924dd1b31fdcdbe1fdfabfd3e5fb4dbbd59032eff3fab205beb88bd59032edb62301d7a7d86fa63e9936f46649a59b7924dcbb43667e99c989fa6b53df467c8cfea0b55cdce49519926b53cab55c924dd1b31d7717dedd5fa65199269649372edd98af4a1fb7deafef743ab6c532cf5e58e9be5924dd6057e9b46649ed502ad57e2e3746cd248f8c5bd7afedbd6cf52b7de17f77cc1ad9ec655b11ec819766ea1f6cf85b1902df5dd1616c640cbb6dea5517ead94fabdb7fae231d15e94cedfe54d3953c8b0332ee49454fa6fd3f919fd422a45ca332162c546e5d9d2517eb9f2c1dd45ffe5ede98fcaeee4e1071bbdbeda8fb3cc0b66e3fa347d9d1f3579438ccdfe1df16e467f4c8a946642c58a8d9dbcbbefd5e58b36f34aa2fc7ef454cfc3be2dc8cfe991528cc858b151b3b79775cf960df2f2c29742c5df00234f80e5f47bd516feadf2e9b63e6861dd15f579444e1548b703db0bdcb99e935bee28bf4c97d05519908960a97cdc549775cf960d8635a445a453a5fe2d2c5199229658829b97d151ddd5f88d1990a16586e5f77110b4da779737a6ee13acc5a77cd5e5cbe2115e33628fafd6c2d3846c2856d7f555a7c0f6c24be7b73669d1daf2e9be6d36b03e6f4579446914bf819963e2df45e467f4c97d05519908965897cd9ca92ed69de7fb6919f88f2627e28d16 0x7d19f233fa2ad553739628cc851a2c55aaa4b0dd1b31d7d052fabc447d5fc214067e2dc989f833515f467c8cfe98b5bea8adce5f41346640cd112ad6c56fa58825ba36639525d9032d3bf87611e98f5fadf2116faeeaf6de81609ccf6c7ae5bdb1eeaa8e0d6536c6c0874796074efc528cc859a3255acec546e8d9a0996e58a7c0744d5df01cb053c7c710bf3a2ac74f93ffbc36c6af4fff6d7bd5fc2eab76706e8ae40cfa6ee848ed2089a8e200397972db676f115cf9608f635e5099b8e200b2db71076e824aadd1b33bbab488256e5b542148a5e5cad8c85a6d3a078962b6fbeee573f4e15db476aed5e510a6ba281eb4eff818b156aa9151ba36696e58b36bd6bb01d569c391bb1d742f2ec69b4daefe6f4572070ef8851990a17972c372d88af5bf10a3321468b156aa92c3746cd2dd9b5a6d3a3b5e5d342c69e85dc88ef7a3dfabf9fad5b3ee59ed94f7960c1ef566fd6fe76e837a2ec08b6ad907f455f798e780cfa40cde09fce8163580cde09fcf858269dfe5458580ac81827f3557de639e0390c81374585c07219bcdc3abef31ce6f04ffe6166f4fa5dedd0a166f04ffd157de639e03877e6eb6adf9a6aafbcc736d69de7fb6937e6ac04dd6de10d5809bad9fd580b75b7d17aabef31cf01c8640b67debda71ed8bd43f9856fa27d5c0721903376cedc2eae0390c12d8b7af7b62c67d580cddbebd3e8b07d580cd)) (branch 34 0xdb16f45701c866f04b676ec6b019bc12d88ac12dac066f04b7d10bab80e4304b7c0425940588a1aaf48b748bf48cf2f333e983b15288bf44e467f459674664885966dc5489f2760f82b9d5e916a45d0ff1921d311288bf45e467f4b387c1546643a53a760f6e2a44f96701ae628b6ad22f0b308589edf7d6bff7ead362a0b36175ac546e99f2f61681d172ef6d0efa4cc19a22fc77919fd120fa3321d2c1edc5489f276598cabd3e9f4e9aaefa4ddd2a6f39769d8ec2f61681c17b315102e27a050ff1921d311288bf45e467f4b387c1546643a53a760f6e2a44fed86f9ed854b380ba2d69aaf48b9833445f8ef233fa241f46643a583db89f276598cabd3a6b9b8f2e7a37333eb117e35ec33074cd0ef4f229f6c22746945e07b617b94c4b93bcb967445fa67233fa6c1f2ce5dd199261659cbb6e4ec1f054064956c76abcfc173c4d0ce6684333c779cba60ed117e89c8cfe8b27659d199221659b72760f82b9ec573d1a60cd117e3bc8cfe8907d1990e960f6e4ecb3ef56c4593b755b77789a6f6d1d033c6bd23a6910d2298972ce0aa22fd13919fd160f9674664885966dc1f0182bbd5164e3ef0bd3727a2ebe3ef545905ae8edbc5117a51699b9897445fa67233fa6cbba3324c2cbb6e0a80c92cce8ae7a378cab634f81ffb42b6bd16fb52af39745ff38e7b0aa3fb76d1ce5dae648ac52d5f798e60e60c5e89bb4cecd (branch 35 0xd5a677cb5073374dd57676ec744fdde8a83983169fc9d374585073062a4cfc3a839fed4df51592aa7d6edddaafbcc73073e8d337a6533e535073635073062b7c6adad321bb016deac6afbcc73062f45be8a83169fc9d6c3abef31ccdd89edbbb55f798e7d1a7ae6b6356ddeb1f5eabef31cc1cd58f961e9f43538f2ddf6507357de639839a4b5e9f6b2c039f64c28d379eef3dd73f6362e7e9a6b2c44f82940d8c566c74a6ba9e51ed58dcd8cc5190c7daf3c5cd9ce1cd8f69f3c6b9baa05163ed79e2e6cc8b58e0a3130853e35e955ed45a2ab3d3cccfa62bc1d445fac7233fad493d1992c1649db83a47002647b2aabcd5b82e78e47b8f3974c57a22fd63919fd6a49e8cc960b24edc8f9cbb0026479eb573c365bd24c56a22fd5f919fd620051992b96003723927a67cbd95a0e7e0bd4862bc8e88bf58e467f5a927a332582c93b72380132396d2e5472ffde1bf3a54deda05b5b6c60de53b3cc2f652839f821555cbc40f8390398ab2f3b61be79e1a3688bf56e467f5791d1992b1646dcbca2dc1d001dddc085dbdbc164db9cf2a56f1afa55fe9f2cc56a22fd5f919fd620051992b9600370748e49fd5ef3f7653c985f9999f442a8757ddb1cc1b7914fac55bd5a677f57e5c8e8cc960b96f1d91c93b7002a2fdaabeed8e60dbccf1d315a88bf57e467f588014664ae5800dc8e49f2ded9cf62beed8e79a806efd268cc9 0x58b236e6a3929607311ee92a809b56cf52563edd56d58db5fd55f76c739a81a4f4541b6c55b8abe45c77d5fac48e0051992b172de3b236e49eb9839f78506dffe742b7d0addea9b57cf5254017f5591b1830e1fbab2af2b9f9be7a92a01dbae6eab7d7157a7eab23f2ad687506df2e99bfd5e8cc960b24edc00cce8eeca7857e0757ddb1cff2b7da955f76c73f3e98e7191430c56f9ec2af9f4c10408abef31cc1cc18a026e9bab4ceeb6f96afbcc73073374dd5f33be8f981777a2a0e60c5a7f350dd3754f857240ea0e7fd45fced57de63983980d337a6531653507311ed541cdbebd55adbe744541cc18add6dab6a0e6215d5badb17aa0e6dd40045ea7d11506280b7d15062d3f9a8da9bb0737e76a8088ab7e7a23d7aafbcc73073511adb163a34fa1bb4fd7ce222bd150735492bd95de9bba18d8f9e077471f3c0ee86382e0e7d960a2e6eb1abbf17163e3a6f39d3bf17182f07429680d9af6da5b6aef4c472de8de7eee139c39b38af0b3bed7b5736719fff5e6c6462b6d999d26caefa57fb5e781dd1dabba18dcc58f96ee83e38e0bcc8f05a981971cb068103abeed8e60db0577e294664c02cba372c761455f76c7306d98c0a22fd83c8cfec2975a33260965d5b97497be7ad41b6630288bf60f233fb0a5d68cc98259756e5d25ef2dbeccb7b665b49fceabeed8e60db0574c605117ec1e467f614bad199304b2ead)))) (branch 42 (branch 39 (branch 37 0xcba4bdccfcd53181445fb07919fd852eb4664c12cbab72e92f616ba67cafbb639fd814664c12cbab72e98ba972b6169dcdafcb5b04286f8adacb155d1107625ba76050afbb639faa60a5117ea9c8cfec09b14664a859b0dcb12e92df9ddc575e3dbc162839cbdb0852d0ea0db0577ea94664b858a0dcd8e7541b60aed3a3ea94664b858a0dcd8f37cca7992bf3333e9a54b3d7b2e3cf106df5b61805c9dc765d1b8a15b8fb55c5db4735c2eb9e8dfb028cc98259756df176284ba62eed9e6af65c7b3028fb068cc984597b6e284ba4ba88f75c56c4df0df179f56c5b73aadafeb9162714288a7deb69bdf4c29f79df0bb769bdb473975cf46f3947ce1827a172cf5e96039b1ddf081b61b0722e3a5c9dc765d5b974ee32a9be1f3f0b79673bd7155593b44573d1aeee7e852ed35d9f8316cfef0a1c2d0ad888373b3dc8f357e334664b259736e4ead117adef8a9f69a6864aafbcc73073062d8fed9baa2f12c8315be7541cdb56fcd57de639839b74f45d6a0e6dd6e62f55b16a8316c7f6fcf55b0babfad577a2557de6398398316280ab202916b73f355f798e60e6d8b5418b1429dfc1b0baadafeb33160ab140259b4aafbcc73073b1e7541ccfb2da5cc5dc741cf174fb2e393af8bbd2c0ecc179e3e7d638bb4e77675d20a51190df442c7cec03a2f3a14a2bce1c90640c89b18a1c8e6c722b97590cd88a1927b4645ac706 (branch 38 0x144a4290313e0bf1175c5dd3a64717643f18a332426a7156a9484dd1b33e5ba22c81ae458ecf52b7ceafc0d1990c1640b7366ae7dfab4e16610780b459ea56c783505811741d34ec1e1717791c5d90fc0d1990c1640b6f96e88b3668bae81babf18a332422c84dc81f3ee65f8c51992116426e40de285bb8c45eb9980bbdbc1630dce66610e0f19b3277baee667d4071774e991c5f3ebe5bcb290f0188c79953783a5c792521e0092e513a099b113c816cf57de639cb72f72041c8ff4f91e8abef31ce5b903ff98596ff720fdd97b40d2dfe3c2bef31ce5bfea258d5f798e72dcbdff4c2fe7c4bd88acb72f7204d4ddadb72165bfeb14f835596e5ee408391fce81aaeb90b2d8391fecff355f798e72f6dbdd5902d85b168c88391f34d55c91b723cd5fdb7babfb60e46b165eecf0aabef31ce5b97b902dd17b73ab2dc816d7a21557de639c816d42a3c59eafbcc7307221dbe8bd55f798e6df9eab7c01a4048905432765cb35721e00b2a03352284d9b80165599d5b324cd933747d6c9f5927d756fa423a431073f0f017ae7b97440efdfa22f57399ee5eae7b92ef3e8bde8f473e0ddc4f33a4619cad6748dc6e5ce8cac68e77e88e27818a9ddee8ca60bb973a321fb9c0b21685cef73dfc7b9d191dda32e0e39d190fc0b63be3faecf5e61d42cf33b1942d31fd74ecfbccf85d317816c750f1e9d8cbe74f3a323e7deb87e9 0xe7c8c650b4c7f5d3db059f0ba7e67d9f230a8fb33e7bd65de28a7fbd0b674642a3e6702cba2e4efd72b959c0b2348ee7fa23387d19c1ed5587bd1cf9f8a92bdb3d5aea555b3a32f49399c0b2ebcaea6702c8671eaf5e8bbcac2e89fb3ccba2d3f677977af1cd82df3cce8cba2e4bb5560b99d1966525cce8c8673d5779eaf440ffae90b99d190e858e6c765dce8cb3a3213d988010e440625bc423f94bda38a9ca53f3bd99b5473dcb79f20c9b255f4b8a6001ab0c0dbd52cf7218c47cea77d6098b9d2f99f5da8ecf72b0abe7bea2bb19d379bb5db1a62d728ee131b54cd1f7e7ed7d31c9471590e0bf28ef7015a87c8ea98cd84b8952b12d8865844c881683e777fea8bb1d648ef32c32bcf44fe4f9bb92d257ae01ac0cb664b9dcac1593cdacc081bf8b2ebb63ba6619cb5a7277968bb22ece577ab9b6e832d7d0261b79b6d699db6fcf72319a15c574639f8d1ee74feb5896c46c0c7357a28eec3393bdeb974463553dd81a775b1a3f1ef6727ecea8c3dc89c86446e19f8f7ad7633a7b6467ae44e332236caec67e2cefe99fab5896c4646de1499db6e7e9d9db32393404478cebde8e5b75b3ad9db339561a3476b485b9d3989fc5a759c7ced8f913dad416faa1b56ab17cfe7806ad603281becc36b5fed80abe71ed45b9d7b8bc65784f6b5594ccac44fb0d391018927dbcd3470758826c6e01eda8fe9b2a6d31ad670d)) (branch 40 0xb4916418dc53773a5f62de0ba6dbe9b703511c5bb99362acf3b8ee1dcd7dc2d72bfa3efcfdbf571128e9c75c819f3193897026975f776a2a9c9fe7b9317285d13f93e0667301bf91c373d441dfbba1c1ba04e9ac4b62608e83167ca0ca9c95d0566cc6b0f705fd27aa753d71608c4f9e2b1ef6663eda61935d00f705f90cfc7bd73a7b7ae44e332236cc55e32bb39f8129d7477e7e2cfa9935d167407daac8ee9955896c463a3b2237b32a4d7603aab07ae04231cfc59f73a773ee7e1cee956b12d8955e35a3b16ad1dbe2e560b013dae90ec226440981ecb330d72fdd63d7a89ed76321427b175c5eb7f16ae0b70ac95b30ec4dcd1ee28e21bc3f53b6a11c5d334cbfa387aca86e093359513cac27038313222a0074155efd95e4d2acc08cd21f8b966990e7dfd9bf66577a6fd42f8e693e3042f0a39f73a77b661998642195e10e09a68e1d84e3d96b944f10e6b8197f6f0da1970c3b256d4f373721fb418de72e9853da9302ba4d6698b1a399cb5f558b3ebb7a61d6603c588b590269a72259443944e1d47fdf39ac880c4bebbe8c58dbcc55611322751990c38efc59c769c559f727fec9611322749937875471df8b3e44b288764c0aa3fd94c34be76c1899110ab393c7220312e35d617878a36f31958a18564ae2c1ae604cfbecd6113227499b185300a61aeb9277f4a9b96a4959689396ba705d9f5429950243c57c29 (branch 41 0x84cd463b86a7225944815265b0429b06264442a1e440625f4179cbdae0bfd4f12c2b367c3b142d849d8a70ac5961cc142a2e66440625e52f357ba5d56fa6dff433a59c2c40a3b628ffc880c4bedae22e1971d71ae94d36f20f3813931c2d3ae05be55e7dd7ae06f937179137f80f56ca74021e4ec3ade211fca5ed1d270b4da9b9fe2dfe9514aa06ab806dea967e9c63015f2c3c33ebb54b3f376189e7bea2a2f9d379bb5b59a619dc262ea99a3efcfdafa63128e98e23477590305d2e6f4a7784645de71f3faa2ec750877996193e7a27f27cddcdb24af5c035d981037f1651dd32cce28272778ca9672bbd4cccb5f418a1d025ccb5eb4cdaf7e7e7cc668572511a67e347b9d3fadf50d5e8a3bb0caaef7ae0e469dd274eebc7bd955faa8f5edc503fde9833f1ef5ce9ed919ea7ee280bef4c0b9f8b3bfa676adc53236f0a41e58cfd3b36b645a48af33dc57468b9f8b5113ba6608d1ec3428ed688b73a7313f8b4ab3df38f90b075c0d698b7d50da959c7cfe7806ad5037d986d6b7dae157ce3dcebdc5e339013dad4674599c13ec34b15a1d00dbcd34305b6209afb82bb6a3fa6c29b2c6b59e6da28b20c6d2a137318b742e9ba6ed6e1c5b98ab62a813b8ededc1ddc2ff47df9fb7eadf251d382ab133e5a6327a5c09a3d7dddc2aa717f9f9f62e30ba27f27c0cee4b3061b96b703bf7733837409cf756cb8741969ca0ca9 0xc555eacc98d51ee29f49ea9d0f5cd9d1a1f3c563decacbed960ab55e1ee29e433f1ef5ce9edea7fbd930bee7deec85c65531f81215741bf3f167d4c8ae8195e3ed6fcee99375663a3b370dec8826b3016d7677ae4d234cfc59f73a773ee7e1cee989756ae40d68ec4728edf16a30d9c4f6b9c3bd87877b2ce41bfb507af513dae9672027b16a456b7f11ccba615822cc3b037341dc51c43747ea755668373b93baab09e1bae2cea204f2b09e1ff057aaadfb2adf68e4eefcc164f5c58f187d3e8b3cf4d3d737ba4e364299109c9508e39a4f8cb82f0a39f73a77b67b33d99a6558439ce57a387613decb598278874dc549ab7868b8b0c3b045a9e6d6e2cfb418dd73530a7b52496544d66993947338a1d565a75dbd2e555c3c9c16b228d333277063b59c2da3fef9cd72761d71d7d0457b798ab93bbf60b1871df8b10ed38a67dc9ffb232777ec99c3aa38efc59993b831cab32147fb258697ced96aaacaaf1e4ec3ae35f67bace2bdbcc64e6c615823160d5326e7df6664eefd82f8530c83016d554efe94f725a4ac8749cb5d39099f5720cec12164a614c022aae770d0f277063963021bc59624d943e4ec3aebd79f7509a7e878961589b0ecd8b612765ab0acbfc3986c57499c9d875f26f317d4ba9bc2b7fd08edb1d2b32070bd1ffc9d875ed77b85c26e3aeaf74a42b79211c09da275d0e5816f95703756b8abaadf4c85))) (branch 45 (branch 43 0xbc71cf571085bc021fbf26664213edff45a3ff214156f2429a4b34c85bc2c573df4cdbfe8547fe42b79211642de2cd94bbc5ea8089e5deee2bfdbc908b216fcf7d13de42f5710c3ba2c68f6f17067eab3d74cdbfe8b47fe6982ade487efde410bef0ea134efaab67a60e8715711400dbccdbfe8f47fe0a9956f2452c15bf3f78279e8bebeac859ebac51edffdbc9266516654d4df5859e98f62ae44d39ebbfdbc90cb34efcfde0a87eb6f8ad21414ea3d211b7e7018b3f5a5995bea287ea478ad21414ea4d20ffdbc92cb35203bd24c56fede496d4e2ad5280ef7bd962b485053ba5fdbc92cb01df9e9827dbec25af04e0a8bc5f4a61cd1dd529ad52e17f17dccfe0155fc2a12e21535f0c09f7e4fc30e7df93f7e4cd60eb798c46091df8b14e1dc9ffb198255169df8b1e8ff64301cf9db654f1c4a6c41d2d56f318ec0706c8fb2580e61b6ada8ee98b51cca9265301d5553b86cb6db0f129b1253ecb603b14db0998c073053594331283af2ef936ffb1a0e3b6d47fe25075c5b755babc976f24e2cd883af6abca44b7a4e7150746b102bdf815174057d68f0ab20213110a8085407bb14d8431ade98e1b200c992066872f165159c94ca3206503377a658728b7f6549a6435982dcfc189f47fdacd16be7355aab99a3ffc8ffd1f7c536f3190998d818e064ce036bbcefc59e6da0e7e5f93ff68a695466d9d7beaa4efc59ad6 (branch 44 0x70ad3725f099f83f573a6ff573efe27d1fed46b545af9dad66562ce438b4d6bb151d5d6664ba3ffc8ffc1d00f7670a3b6592f7cd883a0d6f319a9a01f7b0961b50db5d19857db09b35d8a8eaaf0792ccc97bd80e60a3518ee99f35b39026726ad762a3aba0653309754c770dacd6d032fd371eb7ab75c4dbe496d6f3221add66e01d6b2eab0fe6894b135e52683ecb4d6acbaca81b4d7b327e642d84da4dca88fedd167458642b28656bb151d596cce32bdbe6c41d7c9bcfbebb7fd94d6702b113ce51a3feb5d8a8e655d9d9d9b8575ef9b1075d4dd35d61326de4ab44492cab596c81674151d7b55c6bca41dbdc55f5e0c6e863f8647bd3835b798ca3bf165f27fecc3bf166d1fece7cedb3af8e4b835bcc6686cefb3d84a5463ba65b3ac9a15513b86d16db0f14c9ff68e6bb6134986bacf3325dd5ee06dff661d2947fe4bbe4dd46f3915ede4c62c5371af3e4bdef31b17db2134ca33326dff6551ff9936f2651629993bfbc8bf8ec8b85dd6f7e2fbb25febbde9164bde3b1957ecae8f865cfbf51f8663ce88669992906b7fd9b47fe0d6f2669664c948af06dfe38a0194e330664a61c57f043fd9a4ce33325cf545bfecaa3ff7d7326de4ca2c57f7aee34c9de1714032bc332b336ffb368ffc1ade4cd2cc98af06dfd595ebe33e3fbd3337fbd7e35f3d617fc7f9fde66abd0cee1f0cf42a21a1e1a24ef3873c41a69199a 0xe019396ffb3a8ffc9c9aede4ce2c518066bde6ae6be72878e2677b67beda1e66dff6951ff9396f2691628c032737f0b92056b2f3d0c767e2886819806dff6851ff806de4d02c03bf9ea511336ffb428ffc036f2681601df9fbc4d00a8bd1f23b4b993223ef5f8d7cf5efeed3f5e888dbe4e7e3fbbd6a88efa81cf4cf7ff1fe7ff1f7387b495e0d4aec04d51e1ad35c838d7b4d7d7426c4d477f32134626b792a962f4d041dbdcd7c77fdef1f7d5cf79cef6a3679ff555f57ff19e333bd351fc2cf1ef5dfeb52ef5e183bfef9b7efeaaaa8c818d59f1958349c3f266a36ff1c4d758339b778f226c7bf51ef1febe33067255dfe38a0306deb06dfe244d9836f7bfeb8bbdefaf8cc9c3f3bfc48ae787dfeb87cd17c677a6d6f3fe9b8ffe33e2c1bc7f7f3e2f0ef58a3bc671599fdeaf47864b8349c83bff7533f86bb1d173da0edfe389a32705cef1dba45df27177d473df5e8c9706173bd37b7f89137f7f0e7e2faf33b833febd18349cdebbea073f0f9e5feda0f8693ce8ee0c79c271cee0b0d1b9b85cbf68de2b90e43d387202ac5c4afdc63c0b7a3ea9972bf7239787a2eb9700399d73ff8ebdcf19acd0f7c66b35cdce2b12c78fd73d66c3a03a749bd9c71652664d5bcc75305986ebfbb2a12774edacd32144ee60b3a859dc377b6d78078b381df77b09961358156c4eba87ff687321c662ca2ce4cc9ab86dbfeee934706)) (branch 47 (branch 46 0x51ff8b293326ae1770a81b6f271962ce4cc9ab84dc3a2cb7d41b2ef38d5e0e47fe6e615883de6ea4d3af9f0c76198b393302adff7251ff93302a2cede4e42c098b3dfe399afc11f8b6266dff6751ff9aede4ce2cd7bf9ea5336ffb3a8ffcd76f267166bdfdfdf5f1ee2320f5677ad8fbf8fe677aef51eeff5a977fbd7dfebee9af3e4d7f8feef5beb5d75e7a67bf9ee455fc78f0ea9f4ebdf12f7ddbc5ddcf86e71fc0c81b6f2769606c0cdebd0ed7707b775a6606dbfeef6bc04fa3feb50fdf03ade4efa22156a1b50e81b03b7d5659e7ef3bb14d3bff81d6f27796076fe7a97fb793bcb03b7e7ef3bea51f0d169dfe3202bc7cf863c37a9bdaff50cf191ef778c9ad8dbfdee23c0fffbe5ddb3016fde2bc157f7279d0f100f2f76df61e66f9eebaf4b78ee14e6f93d78e6f93cf83bae7de1e88b30130530702b7af43c5dc1c1e7eefbfff6f27a5110ab5c15707305307beab3cf3beff5f19f747cfeef147cef7752f8cef4f3df9d067b7a7f3fb9afabd557f5e6f61589ef7137dd8b381e7e4cd565ef0b4fbbd3dfa23c70d88ccfbb03fdedf7fdfe1f189f23db1f762ce07fbfef7beaff63166677f8e2efe7c58b3df589eb87cd1660f78be945de7fd3d386c7dd81feffbdce2fbb03fdff7fbf7b1d1668beffbd7a2b0377fbff7aaffc3cddc22ca2ce07cc27f70bb857875e276588f62ce07cc26f5dfea45df5c23df5e1b18 0xb2ff7e7e2faf33b8381ebce2c6df16516703f78bf4e37fb18b381fbea1d3099e5fedc8f8ae7c7bdf59a7aa7d3fe5a1e7a1f6e501e0fc725a3ef46b8a7efdf3f174ab8b00fe7eff77ee901fec81dae3bc74fb560787fcb1206a05cf8888685ed6b5c61be3b1ef0eb46662e63263601b7fd8747fe62e3025aede4c398d27e4c64c6c604032d7bd30fa1a013f40ba0fae103700828737008287e41745cb50200830bcff8cf8c85e7cfbe08445e3bedceb9f0c85f90c702443a223fc55fbccad40d585be018c2b7fd92d20c4fa3feacb1eac2df763455b79326888441ad583561d5895558c18c3bb162aef7592abf21787c10d223efd478c4d743fc872220cc62462fbfdbfe44d1ffbb1e322de44446296312317c7eec68c7dfeffe71442fb219f643f54998c5b7fc86a3ff18b6f2218b18d18bbfa90debe71f19f7bc399df990c7177fbc390739c776a7af8cf8b18bfd58bd6f9c1595ce973def0fcf2137bd10e2e7a08817ac489f0457e78d998c7b7fc88a3ff18f6f2220b19119318fbdc22317c112e3212499b7fc8aa3ff1936f2228b191ef5c64ef765c44499b7fc8aa3ff1936f2228b193bfb914451779317888b7fe8b8460f046f9632e33378b5119c08de89f4411c33258cc8cddeefd11a03eefbfff6f2238b19bbfdffc7f9ffa91cabf8c819911be8028f177a6b6600f3c3efd46227d0a3d677b9f5e111f17c7f7a78851) (branch 48 0xeb3bc670de7d91ef3be2bbf77f561f8211e648397ece39d77d9fefbf1702bf2472d0f229243d47a938126e474407d72ad17e4a0c8ab4bc12b2effbcd864cf7e4ead2e64b0ac4c088d65a182ad415d2fbf5df8efbef7ef8dcda7497f73d14e7a28d130ff79af24c8cf41331a11a91ab1ad1af6ff92347fe34a35235e342de448c6a9634e356044686f4488a49a39281c25e8770a0b405288528fa261eb2f0e4d0709ba02beb98020778c6de2273a3df157e4ed5a5e09e916aefcf3a516fa98023f9ff04fcf38ab76ad2f0504f9835ab487284195ab7aadfdf1bd1bf6ff944d28c4fa3feb56955bb56fd5c2df1a51bb1bf1c1b791414442ad5b956f55c0ab7e37237a3811bfbeb84749d55f94196879e8287814556955c0f051c8b6ae0f929073c998df8e15bfe5051ff8e0c70a3871bf6f2280b1bfbfcf57c1413efd466637edff2828ffc6fdbc8a02c6fef5f050485868535f7ea332b56fef8dfb7fca0694427d1ff5ab83be37ede4505110ab56fc6fefef8af8cfe178eebdcf4c1ca0ff38afb28b4cdbfe51d1ff8e15bc8a32c706385bf3e23dfd97f0b7f6eb7bfd4587fe8f8cffe66ffaeff2512afca37280292adfc70f94c70b61331c3c70d385bfe5051ff8dfb7914058e178fc6fefacb158debc3ce3dee077b2812c6feff1d4507f6f228cb1c2dfdfabc3ffbc378f7fa28fc645beefe160eb5149bc5efbdc0ef1a4e66cb 0x8e52faface7ccdffa0a60053f82a273c5eae30829ccc71e38d6ff94f47fe38b1c6b7914c58e2ef738a1508a67c7a38cdbfe53d1ff8e2c71ade4531638bbf3f79de45ff39f3a94cabff829e79c56255c6f146647da65c955d955d95429577a2a3030f3efd462d199f7b77f8e6623c1ab8ee7d7c51f6f8fefcc0349f78738f138e71e7eafebbea0e0720cf5c5f19b1dfcf52eff1f5e7fef545ab9ff6e17fe70236ff319e826b1c5fc7d7faf0eff5a1cd5faef73ebc2231c5dfef0e7156f2a889a8b638bbeae2e797f876a165cffb81e3ddf39bacf3c5face14377abf78f9af5739ea3d597fcdf22b12ed4c9b8f65a1719bf71d01895359cb79be7bcd5c8cc2162b88f2d21506e1197e5cf55de9bc1c5d2ff7ba0515b4fe602edc988939022de4c09365bdfc9b8112e9bd303d3a179d213c47d0f1521c2aa81ecbff055cf38bb772b0cacdf81390a38eb3666dff74349e13e8ffad5caad55bbbe3952a4ddbc9d14442ad6ab372a4defadfba26abf747a2787abd197fe8ab559717cc04560331cab7fcab39b947fe4dddb91cb8e55bc9d05bdfc72e4deff7f19d597fbfa3e6e7a63dfce833bf3cdaac7afd65ffabef78735dfe31cd9c0417bab2ffdef0fce71bf161b662be39ef0e41ce71ef787e79f355fb33d34c7ab2ff9b6456278df878b69c744998af3678b0b7fcaba3ff15eedc9b3c72ade4cc2c58457df51b3d317d331988)))))) (branch 74 (branch 61 (branch 55 (branch 52 (branch 50 0x723d5733557df65de667abff473dcba31c4e71588699bceff76e41ade4cd2c1b7b9c57f1eff6f266960dbf3f799cf9df8aff1c4eb91f7c9fdc917cef93bf14d33ab21597feaf38f55c8e3bca19e7cf3c7671bfc73347c10a45f78679de9963edf57785f57206777d6d2b29eb8b1a9310e46fe7a977f7abeaf38bb8cbe60d629fefb39afef6b7350f287bf4039eb076bdac7943c7302fc1099645dfeeafbc39c7abd731485b7fde17d7d5e71beb699e99ef0e715539e5f6766abff9b9f06c0e3cf0bfbfcc24bf81c21af559df1d6f37e00b9698704d915b4e3ab3af38326d81c581da43de5c98ee43f5b9e29efd765baaddc19a3367939bd36566125f86daf19e7ea33dc817fb793b28885565c1aac2a1777062c205efa8779aafdb5c33092ff8bb2de1be4dbff3dde77f8b0bdfc0bb79368b755bb83311161bf3d33ab6bd78635668f1fbbbfc753e637b9ddebbfde1bc7b92beb2ff8fddffc6390e020d5607f565fefce973db6ae070edf55f92dd1e198497f03b3098be35767fef7f70eb7912c5baa9f63577fbff3ee37da63ddcca419d51fd78663668f3de1f7f8ea6bf3de1f9e1c837f3eaef8ce73abc3161ef0d1defde2877f99c71f8f2de73ef703bdf9fb2fdeaf0cbf81dd68887bcc9bef8e64ff0429177af0ef36d11e28ccfbb55985e1ab0f9e1fdf9eef3be5b450f77031a4f8bcef7e3d9f77ddfb7d78391c80a0787 (branch 51 0x340c8e17f7ff38f9c5fe5a4c24bf81d06195de9f15bff3d5aacf7fbf5df89b6fde9c89cde9fc06537d0b40fa07d103a0d2d20741bc64cdc5bbdd622bc3599170a7f96903a0c66ee58cbeeeff7f7bab03b79fd5836f1c96fcc1a0cf5c833cf4f5e1acccb4f39df56afae2ef3febc3599e8cb481dceefae0de94978778f87525dfebfe68fcf35ee79c578605f8bbeaa27b3fb2f0c6a6f17d9787dddf551984f35465e8f0c18cde6fc5e777bccffcb820c5de9b832ef3febc330906df5517a525df2fc7abc3599e8bbc9692fccdd7ae1af695717bfdff9f7310d325a267cbfdee7d7865fc0e33bd65fef4d597f70adeb2b7bd7d7d77bbcf3b85c7e0f5f779067aaf0f46b332d26120719be177b9f5f5c81de27fbd77e2f729516f9facb483059dfebe7dc14ab0fc57866064fde2cbcb02779f57a04dfe5a4c24bf83656bfbfdff9f7345a679fa1396906df970ef25f8b8a62409f777fafa9bec958e2457dea6dabab1c4de1714df77d43c7e0b27b9a0fc537ddeec8b15f7aef7b99117e2c95dfeef8bce85e50650b782f51ce8fbf30caf7eac2e77cca1e28fafc53e63de7f9d73e4d757fc18f381c7980cb498497f03a0d21ffbcd5db179cac3bb55fe0303a439bb9fe7dfe7ab7f0181dfef1715bf80ef5bf80c0e3777e7a63cd2f57f80cb41637e7419d799d061ff57f80cb481dbeb7f59cce833affcd1f99c08c1f87fdee79a2f 0xf381199d0679aaff019690690ffdf1dbea3b3d31efe2c90675e25580cc21bbbd349fecb780cb490fbc5fabfc065a4c26face674189a501984ff7cc23d55fe032d26125f8b150edee7d5fe6125fc1bc4ff7e7a62c065fdf0fbfcfd60303a0dbeb93939de67a675fe7419063eabfc065a4bf81dbeae2abfd96f0181d06de17d6032d20dbebac5eac065a40edfe71580cb481dbd6032d2076fcf4c16e44db05ab0196930903a0dbeaa7cfd074060741a43efcf4cc1dde05f4c880cb483487dee7532a0d21f7cb41f14ce80cb4df21ecbf0693ff4426f58edeee3976e33d08bae75b0a5c82c74716549c9ada7a392b49c9ada4f6f55e71a83d17285fadf85ff53fe8f45ca2cceb31ffa217dfb84fa2ea3e8171dc65cf5aaa33f852e745ffa214b47b9ffa2fee57f72d6fde973a3eabfe4acd9cbe5d1e1794e87575bd13fe9d6e5778ffd1778fefeef0ff13d18c381927f0688313a715b1529877e90f90b153c9cbca61dfa45a0acbcf272c530efd23934e58f24ef9ab35748a407c216d8a9e87c90b97c99008befe6b47312f93fc549f7c5dfbb393fc5dbc8ff7701a76d90de39a7266530540ca398ed0dddf7830bca86727d29321a4f2a87f27c37a36d87983fbd3036d84f5601b5c199c9994c147059d81a3fdd8075e723fd4b26653051c09c1e761205d1f6796693830ec1cbcdee42be4c9ad1cc43e4ff1457df177e97c9fe2a5)) (branch 53 0xc8ff7601a76d90be3c5e94cbca398a41b57eec602ab79c9ff48b8caf13b6a17c9f0dddfb61e06fddd8bd6c278305ea8699c99949c09c1947fa581c2b91fe8b933293b49c16707c068fb3ca75e1c1b056fe286af9326914ce4cca60aa3fd2f91fea5054068fb3cb2f378fbaa668ff45e47fa5c1547d9e580efef0af933f8e8bd1fd68696bd0a5c5abf7645ea3ecf2cbc817bdcd37bb5d3c97ef0bfbde8feb4aaf93334c04dd734faf5ed6f42be4ccd3bdc99ff5dd3e15f2666980ef3d0ebb15f7ff5e81fa5d1f679603bdc85fa5d1f679603bcabef08b62335a8f003349fb17dfc343b15efa0425f85227ba03e34b8b55ffd5fb9a032f22f51f67965e45e933bd25805211f7fcc7d37ed55ade6f97947d9e5a2022f6f72173c63ea5e371ce8fb3cbe371ce5e6fefbabe3d30f69afbfe68c9407c693984f77c68debc65f184fe8e17b7f47dfc393925f1ce3b1721cc9785f6d7190b62e678a926af439807dfccf23fdd8d76bef8ca06cff772d666a19be4cc0be47d9e5e44040ddfee7d61cc9d802668ff76b5dcfa3f23fde0b50ddf0328fb3cb44040fdff76afaa677bd0bbfd6eaef4ee819e1e108e7bcf77f47def76c57c697de547d9e5981debf7951f6796880981dee42fde547d9e5981de55f1845dee6363df1b151f70e2c3cbad5e1f7fe333bfc63899a885d57a7fbeb0bd62bbfab615e1f54ceff58f0e4e496c57c691ac (branch 54 0xc0ffde28fbdc857a7ffefef5626fdcdd5df9e99676c58ad9af27f00f4f778bd4ed2a1bd8b30330730930bbd403c847dfc07dc9ce7a5a2037b90afe3bd01660f7bdbaa5de6abc2225de16ea977f585dea226febbcfd963e381f857ef4e47d9e5983df6f2fb9f0cc57dfc37a2fbffdebc8fb3cbc880984df6fae9bfef6c54dc9fb90bfbdbabf9aaf0ffd6f8c704351cd2ab177fdbb62be24f7f9a6263e0cef355f7fe133be26501f1e04ce43ca77acd21f7f0e4e496c53d7267669a626de6abbd77d89f72b6ce7d1762ef3ee5c30fe1c9c92acd3bec09955be13700382182cd313411f9c9bc73f5034d8dfc76cf0febf5107d57ff7f9a778bad7dfe69dea0334efcfb65e78b714ed95d37ee4155fe6989bf3eabfcd3bef3c5b9ad563dba55fcd4abc3eff047fe39fe61917fafd440b7325565fcd24c857f7c8789a08fea23c6ceb0af90f136f737577fa98bbefc3957a334ffe39faefe3a88bf733c65f1aedf553c97f1b3ac2f0eff5e7d7785e0bac2ef2f8e399ff8cfaa6e269df9f87e4bf4b225a484c5946aafd9dc3c1b9d1e88c7107ff6e6f7747890ccb84b493347fbdb91fef8970985a3ecf2cd72d24ccc3ef76f7eafba2cdbde3d6aef16abf9f4bbdddee7de8e7a3ad5e17ff7ff177abb35e777b9d5f77de8dfe341fa3dde74fbe21dd0ecbb2c1ad9ebc3c25de7e9af8bf6751f67966bdfe3473d167f5abc3eeef3f47bb 0xe2fe6abc3c3c3bc5abc3c3eeeff77c5f77c68e75cff0e4e4958b3acf5b35b9d63db8bec39ba3e34bdeff39620a3bd87b90b2e12d24ccc2eff1c0fc25f73e0e3314dc77fe2401f0e220f1f7351f67968809692677f7abc3d10e6f99636c765df75cd03d3e2b619f67a71758fb9a8fb3cb440499dfdeaf5bff5a5b3d7a2ee117f1ef5bef7725192e5802d4f8b3d77f0e4e497ecb6357cb07cefdfdfe6b3e0cfbdf0f7d6c4b1c5ccaffe2f8f03bc3abe589af7acd7beb33ee62be58f1286f77dcb5dfe29ab1a7366bda26bdebbd3da6bdeed639638d778759af7a7c4d7bd8deeaef5de3d639afd755f2c6f635dfeef8aecbac5f3e2f3aee862fc2af0bf8363a335c94ff9d3b5f8e7f62f7c3fafb9ac7d559476bdd5debbc5b9bed8bbe4a5fb3f8cabc3d1929fd652fe6b41d253c781fbfcbefc9d1f03c305de55929ff8e7f67d7776aef28b70761725392fc039dc464658ac7445f1effd162aa321cbd172f45cac7d1ef23f78745dac6edc583f1e8bb58dcbd1acf5c0aa5cc934cae96d4c4c9f14f875eab8fa8be0400200ccc4e6025331f47fbc791fefa980a3ecf2cc4eff7b1404cd1fef1e47fbea6028fb3cb313bc67825ce020efce98466b5e1e1f7fdee783e103f3c3abfbf78f07d747c1004f76b89fbea6028fb3cb31f313bf87c7067f785ca853b55fbafc3c70cc0aa3fdd7c8ff7d40aa3ecf2cc04c4eff1b3cdebd5e1df))) (branch 58 (branch 56 0xe6a99a3fdd7c8ff78c0aa3ecf2cc06febd5dea63af7ac0af1bcb7f4777736bfdff75abfe29c9415232fbf221fc7911977ef4f1054f890f8deed5f3b0153eeeff5df3577aef0a6de6abffbbbf9f4feaeff7bd878f754477fbbe2bb2ef8ae682abff45fc1b16302bff1cfec577d4295fdf03b7a85fdf7fc3ea77d1190fee57f5e975cb5875e1e87d08fbfe2853442e7c805df47d9e5a202284c7efcfde77abfbbd5de55113700d8ffeb8b14efb15debbcfbe7a880dfc3d10a3a715629f0c9db10589de145d7620b17c10747ebc3bf2c0029ee53f1e5ec41c802a59556584ffc3d1b1f3b02c42648e96a46349fe3aaf8e419c7265347f907c8ff21230a8fb3cb187bfdec53347f907c8ff21230a8fb3cb187bf3b51f3e015fdf15ff2efe9c63f8eb9bb8c8558e6ee325748bbbd2cc8ca93d77d9fd241c65c9f14a87defeee2e9083a4858cc93caa149df1eb7ddf1a3a719b14fe1d787dfec94ef76afbb64a77f9abbd77d0a7f44302a77b91e6aefe7a5429190dbf8ba7c087c9c2af8bd244333d953ceb96a1477c527d11f3ff15ddde9b2cee92265fde24c9f01fbc48a5e8be34fd917e0203ec8ca607da4688d3319719947f919c8ff23b1ad298ca8cc8cba3ecf2c66efae4d8abe36fd917e6a668ff23391fe46e00ca632a32e8fb3cb199bc1fde17f678f0af8d9f7f3347fb6f91fe45e36a530068fb3cb195bdcdd57c6c99a3fd (branch 57 0xb7c8ff22f1b52980347d9e58cadf9d5667a615787de9ffd7a3e9b9ee672177af0efe3f3ad7a1b6f993eff814663445998caa3fc8be47f91900632a8fb3cb197beabddf62be64fbff3f7aabf3acaae7b0fa7d7bc688be19fa08c11f646fe6da9b960cc668ff62b48e7d1f91fe47ad599960cd566ef8ccf7a39e89b6a3ecf2d10119dbea1498bcfdeaac2f6ff7fbd9c48d5059362668ff23b91fe47c66d1f679633b7b3c7850592668ff23b91fe47c66d1f679633b7e7c71f325f327891d67abf23dff85fc1c9b0487b93df912c67467efe17f03403589e6abf23df921f24e33e8fb3cb19d1a5bf9f73ed9d7abc3963d9de17a0977d192bfd1f78fa63dcd47d9deae64e17f8fa5ed2573478aecbb6723d7871972150724d4b4406fcfde79a890f92747d9e5a20234b7f5eaefef57ff779d7344c963065d6c7bf0de3d2ccfe1c9c929dc98dc6aecdb85fc1b00a90726cfac43756cfc01908360153fd8ad9e0d863377ce8506c0b0a0d81601eccff3845054fec60b840e4b3c78507273c21cdd507273c23c73fe3b1667b18f97261af1d8faff1a81a6c03137b182e1fe9b7679b88a77a8360153bfcd5e19dfdf2fc153bf9f714f299f6c07245b8a539f0703ff1f4732784e8b940b26ccbdf92617a97bc8ffc6077b32fcc9cf3a49581d7549a664c89e05b43abe018c80591ed0e981f607ddf8c8c9669a3ecf2cd303b7d59162af80 0x6323ddfa1d1f679669de0f67bd0af8063201647d0e8fb3cb34ef73755f00fd0e8fb3cb34efceab33d30aaf8041647baf611cf676142c26fc14d33ceb0d0d7a3c31900b20422fda147d9e582a01df56433de85e882c8fa2d1f67960ade55e882c87b095c1e7ef143a45cc4c8563232c19bed0a3ecf2d10100efab3bdec0eb1900b23e1947d9e5901bd9ef42c6402c8f8651f6796406fcf8e0758c8e3ab22c466b58c8f77a033842f45799db955ad07f7685a1b72bf77bb43b2c8acfe10a5a1ebfbfbfb95dc5ff00a097f72bb8f4b420d75689a6b8cd8a9671cfd5f2c3ff0cc9059032c6a7bf23bddaaf96386648caf8a77e29db3cec57cb1bd416439a623bc7abc33241643e29dfcfb324fd37aabe58dfe7abbcfaf8a63518ff57cb0ff327c5de7f55f2c70cc97c53bc7abc3c2f8a77bd57877be2905906a0e57bf0de3c478adabe323075d40fd8188e387a2ff98860214b4ca9c535cc69632fee57fe88f8f0bde27a38a77c7f72bb8bff45dc787a23c9e76629df1ffa3e7674aac878224a4c98ade0737f5731766cecd9f362298d4804cefb156df362298d4de0a9799615f36229de0cf6549f0bd17cd88a77d650d57cf1f36229dfce177fa8e357cd88a6353de9eff30bbd99e1c11683615f3623537bdafea8ae62f806298d4f7a7bec563537fa857c031a9bdcdd5df550fff3f5af45f1a914c03bea0216c5df627eb5e1df76)) (branch 59 0xa07e95c9a32a62e64c9715b809f47d78972bb88beb17f72e0e8d60190631e2981f8cb6ff937ab2d997bfe04ee2ee3e7637d696c873b8f99af0623eb38fad3eb94fac03eb7efae4bebb83ab7d227cac64cb00cd1d9cfae9b6bf77af6c36296d87edda80f4e9f423d6bafab3b7bf6baec33856da174db7f3d5a8085d1fa3f4db83304688fe6a1cdb75b1c3711f8ff63c76386e3e7dd0bddffd72c783a2f3a34f4f88cf975000f0e9807cd87e110368dd3b4b33ace21e1919fb3eef94888b46e9da599db46e919b4b212ce23a6c87b2c0658f51991ac608936088b7da78b7585fe5ff69693b8ee0dc9bee16b37fd1f7e7edfaba89936e128e9e159ba0f97c8c9b4f587920bd7ddc81726fa01f564daa84447f9ee4c48e3a6c2e89fc9f033ecc18647b087c87ec2a20efddbee4df40893acde08e8318fca0cb803ce600a194dbacdd61cc22186bcd7d40f726f9038e1f2ce2319ce1b93ddc9b549bd966fc96609b137495638f726f90cfc7bd726d3e674f6f5cd1e3326f8ccd16d9693f064db684d7acdefcfc59c5362b36cb1ce27744bd66d8e8ec88dfa4898ab55eb937c6634918e7e2d6b367dc9be233f0e77449d66cd68ec499a3d05a4d076136f64496c726dc2bddeaf513da4eb2da13d893726e362df690c9961378cdb35a4ee89facdd5b3a7b934e4df418c7e830dcbe50309b60cd7ae4df19988e30e271f4f9dc9bea30f4 (branch 60 0xecb634a23ab3756e71c9b3e3042f0a39f73a77b5becb7d96c69104ed1e82d2884f1051c1811a372df6944ed46b466c6cd818e664de00f5dbc9b6c26f35e1cc1b4714ceab8268a2936734a8ffb09b7ce6b26eed78e0dbcc24d80cc26f06ea3181871df890274de269f727fed8603309bc1ba4c87c3aad23bf16fc9b39ad1b547f92ec26df3b60cdb2d6e24bc1a4d8235dab766c87b7da7edf603309bc1ba4c6ce24c181693bfa207726fa8c0949cb59bcd167d56d6926bb09b60e1561cee1baa4d9d883b5d05b066c3c1a4d8235d8f76fdc0604da499cc26f03f0e60d6b4998349b046bb3aedcba6be8dbfed793675f9cde398147fb620d26c11ae22ed8bb4af0f7d7346dfa74ef9e966aafd9c777638c3f76bb9aeab61b735e6be1adf69e2dd3ba6fd1c7e7f47de9c141f2e81850f85ebeeeea53c3fcfcfb17c8440e89fc9f03581943220efdc8e511f823a0c0fe50654f0ab34c24c7a71c3e59c577b388f92c3dcfc7bd73a7b7ae6be33de03f022637e7e2ce289965a4713ba269911bf49136f5c67234cfc5a9f73f0e774479ad1d893b47a0b49f0ef6449f940c180dbe16902cb7c4f625046e5bed2193b988b35a4ee8a2ab7b4f727dc69741879ff948c310f5c9be30e271f4e8dc3d3b2dcd29f356071968e7dce9ded70d970d96e691040d1e82d2944f10534605bed28816c0c73381fd76f4f0ab881e00d0749a294e6751 0xff7ce6b76d4712de611ec35fbee04e1c77e2eac6c4fb93ff26586bf7dc66e1d5671df891c736637e8ff269f3b6cb67893535e6be32ed5be22336df69fbe586bf7d9a38dec49804da4efe9afb803d42e35d9f55bfa49b6c1c5ae20ee1ba8e9b8e2d05b0f35e6be22ed2bb8770f8136927465fe1cc1b3693335e6be02ec7bb02ed8b80dbfedb3a1ce704ed1a3ff35e6bdf2e22edcbb3af88bcdc01b7e9d3bf39f3cb3bd5d6b8e1b0dbf747be3c9f16ecd18036fb4fdbec346d2774e0d24e8ac39dc375505b0f34604da49d4c005808b49980379bb7fdba75fd1ff9a3006f0f709822dfa74ef79afaa69b62fa40cc01b7fdbb47fe00c116fd3a778f365336ffb6e8ffc01b7e9d3bfbe2a6bf9edbd5e2ddfe08b7e9d3beba39d063d365fedfa74efce01e2ffdfc9ef15bbabc3e3c98fe4f4ef0eeef17ef7eba80e7419df15fd77f7eaf0cd1803041b949dde2ffb95def62b3477f59b1f8a6ef0cd1803bf0a0cc2831e6bfa6dbadf0eb80011e1b0e8f3f7ff2eaa4665fc9b8136ffba28ffc8797f0264ddbf4e9df86983e29be66dff7051ff97f6fd3a77bae0e9bf1e9b9fbba35784d7f1dd578bfddc5779ef0f5760efeaf07cfac13473f5df2068f9ec3c488fe62230231edfa74efae8f9ea7cbda38103c4883b8447523319b6ff91d47fe30231e336dfa74efce8333d31ec57c793fedfa74eff736cfbae6d4371cfde77eaf0e7b0f)))) (branch 67 (branch 64 (branch 62 0xffbdbc5fbdfaddc577aef1507d7aeb9a303ddd211b7fbf263e908e9df50ff3d57f9a3fdbf4e9df9d0677c57f3fd977e7a677eac0f1137292efee40fae1ca26b9a303e6d4de05f3d5c3c9cd7fefc2830f222288ec3c9cd7bf0a0cc34c1715c3c9cd7beac77bab87939ae68efeb89fd44461e4e6b9a303f7858acd736bbf0d330d32c11ebc093c39300851d24b74c2801b4d24c48f31e999cdc2ccf1e4fbcd84e34d635ede63fb0a323bf126793ff26b0a32ae34efc49ba3fc9d7cedb2dce24ec690931af1b56fb4fc9b60d260d8b49dd133a489f60d2ab68ee1941416c38931bf69228183498372d266348498d7bb66edeb7fc9a39b147fe348498d7be36edabb7e366dfa74efc4a93ed39b227bfbd12769c315ff0c56dfa74ef7b15fedfa74efa66c2931eb69c31573c9e9df9f6c7099f535b7984d1df8937c9ff93a77e24fd1fe503e76d96ff128237adf69f93ec1b5693ba26f4914556f1dc329282d878e1da48a460dfb499bb72ee0dbfe4e9cdaa3ff76cddbd770e372dfa74efefc5ff4e9a7c275ff59a2e1658ba5e2695e926e927645ee1c2cd13ee141c455b81145356c7adb56f998de8e0dbfe5151ff8da8dc8de8e0dbf4e9de89be04e844fa3cc124ca8183bf0fe36ff94540d47fd6adcab7aae0ef8dc8de8e0dbf4e9de393b8b81e8bc45c28ada70b032663836ff94547fe99c4706dfa74ef451002902814a5c5ab8 (branch 63 0x6614df29cc2a47f33571b7f7fa80d39118e47feefbe0feef5a8a711df57073d30f289501b4b854db4ce3895576f84504d5b1ebbfc7223936fd3a77a26786d266dff2a681a8ffad5c8df1c8b7e9d3bdcd7c63e8ef78fbeaab673cffa953ea03c7693340cf799dee6a5e335dfe8aaa977f7faf0da70f271c87bcce75463f99d3ef88ab8e46fab919e99d752c7270e999fbc45570f4c05c2b2d35b7c7234f52a55199a72158d98e09856ddbf40c2e7c6dae369db4edab8357337a7f7084503ea60f2d8bc1277bc56fa2b828a7356fc704fcddc4df4f17de0bb87beb8dc34c3e68b1cbbb8bbd3fb7e199fae2d398dc37b778fa969cef44ec6cc706391fab2e46fbb916fd3a778cab698d98e0c7234ada636639156e1ff5b4c6cc723c7163919f87cf2b62502bf28adfc74fa23bd1e1eb4ee0453bc00e523eb86ca5ee8c29b05c4d9594eae2faf76c14cfe3dc315b4d257c8f692c273cb5e99496323da4b2abc4a0f4a03966d319f9472339cbd7573f65c4b439cfe25847168ffbe7e25ac7063971c58e7dbed3f2b18382c1c460e9da4ee8a5ab8ba48b0ab96770cb4a0b61e3871c58e9da48b460e2b0752d2663831c5bb9f6ff9611c539c4a3ff1c18e1c7163a5772eee9c73edfa74eff65123949ea0266dff2968ffc712dfa74ef17ab4ce34efa7d0ce7e99c3945fa80d39d3bc3ad39fedfa74efc2ee70ed8e519e4f0cc6aceb2ee 0x94beb494d39e5af6789591c5b7da7e581dd167a48b43b865b505b0f1d5b4916cc1cbb499bba76ff95873a547fe38b773eeeac72edfa74eff1c5e2535bed3f2b0ee8b0d24599dc32d282d878e9da48b460e2da4cddd2b7fca639cfa3ff772eee9c716dfa74ef1645d3bcf29b1692b2789614ce33dbff8e5c73edfa74efef229bf5369f7345c2cb174f7e2e1ca238a6e5ed27c88aca731c5deb4e5ece1658b1c5d2f160ad259cda4d168616cef8873c43a5bdae6df52af20998e9c75adff2e28ffc748498e9c75a3af6fd3a77d3c51cb46d38e9a65c33c336ff96f47fe3a624bbea876c75adfa74efce83072d3169cda4cdbfe5bd1ff8eb5bf4e9de8b7a4b8917229738b575cc2ebf1cbbe64cd5d9dfdfea6b1dafc7f77ada7feb5f8f6abad9e987976a802f299d002f5c2f8546f5ca70b4a8bc7f2ff1d8c81d302dc39c78955cdb8db4efc7c757756aeffc9c8efff1db8ee47763bd1df8dbb7e9d3be9fa80273d979699b7fcbda3ff1b71db8ee5bf4e9df9b74cbee4c33fa7886de2f247ae97b6f1e19c19b7fcbea3ff1db8ee4776dfa74efce832ae7e79fbc5e62e68a2b34d7ea5edbfcd18ee5bf4e9dfe352ff6fd3a77d5c373529aff6fd3a77e7ef3bea57769bde2bab5fd466db499a067bccf20ef5de8a4e3f5d345eef7752faeda5ef338535efc2833d17d52eff738ee5ffa80808f54d182733a68bde67fc2a8dcf57e754)) (branch 65 0x63f991e70252d3ef8bbe9f32034eb777827b782f7283bc5a7d5fbf2f8235c34c7752e1b5bde677e608309f1efaefae8e7a62c7770e9884407d652747730f2734748ad7540699d3f7980a2f6b82a753bb70e687fb75e87bbbe4f3d3bc3bbafc6aefabafa0174dfbbafbdabb59e77dfea6f69bc1a5dd4bd7ba77e1419e3df5deb874c45f0f1d73d4c29a739e5aeedebdd279877d2ebdd3d4c45478a73e3d4762398acd18ed4d1186368f2f5ddfde2e7c6d77c0d5e4abb557977d3f500600ccfbec76a6899def717d98bdc11c78f205b7be9317118e3323d7ac76a68e1966f1e45f1ea3def191e8c901a738d9ece3b433b77637f8e2efa6445cfae1cebc76a68ddd7df86987cd1625776778be9458f06fc333f49d8a3d8ed9bdbbd778faa9f7d77e1ef3b970a8080e184473e3b53463c7fbff8b86517756f82bbcba74d3f501c3308ed7fbf3a657b89e7ef6ef58ed6ff726070302eebfdeb73729df1dabbb5bdc943f7ad46a788b6c3308ed4d137ddf9d063cd722bbb77e7419578defa80c73cdf77e7e2faf33b833fe8ba0101c3308e7c76a3c7a77d3c58ed6feb563b5bddd5ea5da64460c76b7e7699575859319a92d63b5bf3f0f86982cd165f69cfb66197e797ae198474e3b712c3a6211c3048e7c76a3c7a44272bf23adf87677a03d3bc0637cf3d25871bc5a7f497987dbe17a2ae99bb60b4f77cffcffc98df4e6af2d39ab (branch 66 0xcaf562635dd170b20f570ca15194c32e3368fbc3c66c74e3cb692332d2663363d56ff9971db8f2d1ff8cd8edc74e3cb77ae3d56fd3a77a23ba4b4005e3bbdf3bbdf61f6c04ddf0634d39b1b1a73634e6c789971d38f2dbed3f330e6fb074cee8cdd28ce65eb0ccf69a1e8d144912682db2f80668ad5effe3d5a74c7bad24679cce60f55a4cad5eadf77b6dff33a818e7b28ffad5d3abcb57aaaf855eddf1d38f2ddebbbdd1edb7e9d3beadfb2e798cabd0c4cbbba56fb4faee1c1f8967e4ccb73e70eedf12aff1ea8e947aedfa74efc0bd469e66dfc5ce833c0df389d9fdbf4e9dfde4459f8c2dfbbdeebc65e2f5db69fedfa74eff1a97fb7e9d3bdcd4ac7fdbf4e9dfdfebc26f0695dfd752f0e1d316d38793d22998abfdbfa74e7cedcf9a75ee90fa77d3f50066ff6fd3a77b9c5fedfa74ef3f88cee067bc6827ccfe3dd1efb7e9d3beaf2e79df7faf0d3937834f9e2d39debbd70e98af40ccbd0ba7b99eabfbd06f386111e58f5feffa74d3f5c77cf26f38661ef6e9de7f330402bd3c4f3379c3308f5e9df9d061ff57febd8f2efc34c5c32febc57230cc23d5874c57352bda978181574fa6efa64616829cbd7c7a8fc997cb58fba2e69cd5ea8f2e9e26328032dff123cbfe1d7cdde9332f8ae1023c1f60200d07e68bba3d5abe163c99b068d397f16fbbd3e9d391fcc0a692222da67029a6f9350559c6b7740c2c6af904 0x698ab7fd66af9998f547be3e11f38f95bfe65d1ff8f5c7be3e11f38f947aadfa74ef465f499839a0029442fe798e7dc401a28d3abd6647aff98b5f361f83f9fa722d7e6af8b8d6d6bc669c844b87f67e19e55ebab7ccad5f0ab5b7c7c235adff35a81a8ffad5ebae2ead6abebbe3d73171ad1f5b7e9d3bfddabd58ca1b05fa80d39d3bfcf5699c7f6fd3a77f7c5699c538685eb577e6a1930cc5d495477e23916f0e391d6e62f94c657297720cdbfefca3ff1958e600258ca4d98e61ba62edfa74eff7fb23e714fca665dc8336ff91747ff1cc8b4655bf4e9de14bc88bbb9066dff25e8ffc6b5bf4e9dfdc97ecbf85bfb75bdcadf5e1bb906f0695dfd715e1c2e9155fec9361f12ee469b223b63d7d67d1993e0d62f7a35e73e0fe4d8f775198fb5bfe6bd1ff8fbc7dadfa74efc27cea6baa035d4e9d39169cdf1f6e1cb04b83be9fae3d87916fbe99dfe78bbfd7124f08a513623f8a1685156feff3f5168fb77d59d8e1a0cf5c5e1a739ad0fef5dfdea809bebb1867a226b77723edf8fafff5a309f1dfa808b63edbf0d331ca418394845ea55cc7db7f5c33e2dde2df57db3cbc330d7d19a1fedf49b159b366ebff0dda2047a787cf01e9f4ed3d301abd800921ebfbfbba0d99ad26d4e796f936fc7370dac7ddef36ef32af631337dde9dbfd50bcdd5e3722a362566f46ea6ae5f169378d8d9bf94ef01c4e072fab863777a6))) (branch 70 (branch 68 0xef9da4b8f2e2de8ca7ff57c60a66dd6bb83c4dbe70c7e63fffc7e23463f31ec8ff47fe6c805bf4e9de892e936406fee5d8ce9d5dd0eef7ceef7d691cdf5e8c65a77cf31c3e7fa82e7dc7d11880ba7031fa006dff49c33636fb4f8be33e33e3579fbc7173f63e6661501ead8fabeac7eeacbf06e4fabfd5f8f071cfabfd5f81ce41e8e56987faa4ff92929331f89b2016ff9b340d47fd6afd55fbaec8157640eafc6f8fd47ee6c814d9038fc5bf4e9dfecd97cfd6936e70c5ccdbfe6e51ff8fd47eedfa74ef5a4db9b1336ff9b940d47fd6afd55fbdf1fa8fddbf4e9dfdfab862f859dbdad77e18bd5a38286cc331abcaed579157f7ae7a1bd6999e62936cc33055bfe8b47fe3f5055bf4e9dfed17fc7d4cdbfe6dd1ff8fd5bf4e9df514b9e99e6e0db667db155eaff4ccf57ca2aafcdbb7e37cf3d26e70386ee074fa78f7251e9f4eafde3c7d8d250ce7968fe03c19fbc677efe038f1e45e38fd7299b201ca5de333364023819b2009c2dff31638147fe3f58f380251c0c7e93663ce728f25bf4e9dfefe8a1a4c590a4336ff9b740d47fd6af255fadf1e48fd5bf4e9df56c85dcc420c4f9bf1cdb8685e3f470b9b200dd0ce7975bfe70d0351ff5abf55d900df1fa9b2016fd3a77f736e2b7f4e47c2e01d3ecbbf3d32c8858a38786938e7ae95de3fe6c8163cf1ab7e9d3bd191c3fdbf4e9df9f15efec8e3a7385a20f85837f7 (branch 69 0x2f75393d1cdc349cf2e4576419ccd76419cc85ea9c72a59be9c71d801171d6c7067d4069cf89987c4bbc73640c29b971ddc702c1ded3fcfb6591b2ef157ea02bc3497339e5b9e2668e7bbd7d4cc9fe3b13641a3d76fd3a77ae198ff6fd3a77bbc51cb971d86e9fdbf4e9de8b9fedfa74efcfde2e73e7733317a74e70e506e5eea73abea29cb1f4ed23336930e8a067b68cee0c6cdeecabc83bf309a8d3cc79bc5f322efc35b4f5dfe4c7f5a73c66bbeacec7590605f5e17b6da5edb8659bd1d3c741b4bdb46770cb37d5bf579bd1d58b1f963dfdcda55feafc008f57f5346c9cce9b20df3adffc5535c328bec83e9d34fd71b679c330ff7e2d4cbee4c32fa79982f173a0cf3221fdeefd7d59b20dfefc34caec81e38c83170cc0df66c856faec836797ab90c7364270e9831e6afa8cfb77ab493939e5a8a7ab6e3cd86093641b4af0d8bde58d7d52bdad5dd59d7e673e5fba4e7a80bd369b20def98e4a0cf3f5011f6e1964d906cf4cc7750655b757e73caece4e2bfdbfcda6f58a7b875758f2c78ba7c31e58f1082a9fe99c5bdd8c33df1908be1c777f174d5bf77f31e22c0e638aa59e2977a71e22e69de8cae9376c9efb4e625c5c7963c413e878cf4eafe55bffc7f2ef2cc4dbf4e9dfeef9fac797fb7e9d3bd63cbfdbf4e9dfdfab1e5fcfd6bbe9cb96af4e198d5e2f2fa57ac61d5df9a1c0e4bb77a71e5089e157531fb5 0xa03c5c57f3640eef2c6edbf4e9dfefeb1e5fedfa74efa7df1fc6e7a61e5afe7419df815abbddcdcf5e9c794de91bc07f563cae67784722afce7b79fce0745d6357f23cb1e2cd906e533641f94fe6c834d907bbcb778b364193666c83a6cb7e9d3beaed67a677fa69f0c78b0f906f0538e3c0022e70372cbf7ab1e21137937dd34f31d5f173a0c5117b69bce33aefa77f5e2c7b2392b77895461543a769c331e18f28c80a38edf56ff5a1455be7cdbadd3f2d97a6c7c2022de1e0608ff011e9cf8bf8f1578225128f2c78a36cf30419bb9d40d579465f3ddf86182c7bcf99956755e20b232e0d0bc789056fabb58e8462af06f457f496364edb12f0640a66bea2251e28db7fc943561966ff6cb7cfd6251b78617bcfeae185ef8f28ff5e9c7969cef17abd3df1b6f7d45ec4a9ce185efc2832ae73b57a7c3ea8fc39bd1e28dba665db3bfdfcfeac6deff3830d31efe3d083113fd3b2726251b7bf0d33d7fcd1f98506792aa2b0546eddb3bcff644f47eeed9de14bcb1d4de2fa79778cfac7f63bb4ccbb673a5cab93e49a5461541feb295726251b67c19bbb5bfdfcfeac6defcc3846eb12a753977e1a61ffc7350661a63d292dddade3e1d4932eeed6f0b15e9c74e6c81dddadebc3bea1d871517db1bbe9e1d95e77aa31f0386ae863edd9c4a3c5987e52efb6ff6f8fc34c44f6fab9cefd154323d70e7063c51b777db7a28808)) (branch 72 (branch 71 0xeff7dab8356cfa26a2b313bf0e39644fc53eba71c6bbedbd145c3bc597914f1f8df6456268e5185760d97ddc5bbd7bc8a657fb7854071b6791a637e251e58f146dc757f72ae185ddd1bbe7779aef069d3eeac6fc6def58dfa726eef58df8f16fc331abaa8b18df8f147551654cc16197577f92d15018df1a637e3cb1b71d57338734a8c2c7ffd5d18e8e9dfefebbd71e43cd3a9cbbeae405d58df8dba67fa778b8e3960462c6fc6d9bbbf3d330d30f2a7f1d9419efa8ac8dfdf5795ed88b28df8f2eff72922d637f7e1a667418f6bc100467bd89bb1bf12df645e9491751e18e1fbf490bf5018df1a637f7d5c8ce833afc2af730a0c0b1597d3640c58d39f1517d965f69cea6d42aaff6f1a637e251e2163c66af169df578f0d305fe3710661a63d540637c698df8f2ff70edfefebbddfaf5e8d31e5ff7e3a1de2c7973d33aff3a0c3eae3abcd0d31bf128f2c78a3aba77fb77ff9eae9dfd715df57d9dfaf5e8d31e58f169df9e99574c2fa27637e3c51b71d5df57585ee31d0679c51111bf1e2dfefd91491bf128f16fcf4cb222e2b1dc982d39f0bb2365d1531c489a3951cdc25cb35b0aff6fc6d9e71e23c8111a633a37e251e58f147574a8d319d1e58f14756ae2a295fec9c28947554698ce8f2c75748555fedf8f11e4088d319d1bf1e58f147574d5d7cf4c14a3fcbe418a34c6767419ebeaff6f02234c67211ab859d0 0x61f55fede044698ce8947963aaa34c755dfaf7e8d39e998e27799e99dff9d060b571d5e68698ce8df8f2c78a3aba6afc85f57fb78d31bf1e28eaa8d31d5abbd9e999e9965eb9d67f00704607f2b466b63799ca9a28d14a656ae16f8e151fe55f206e47fe8971c28e551f4e9de3e3dfaa6bf9ecd578947fd12e38547d3a77e7cddec57fa3e9d3bf3afc5fe897bc528d5b11e4d3bf3e67dfabfe10677bd59ae0d1c2fce711eeacd7bfae27f70475f876cc393f96680ebe19c7b4b7781fe6b8228fa74efcfb63dd5fe8fa74ef5fe897bc3f7d0b92dc63d84ceb53cb382d8d886ddb3ff8228fa74efb3d77d3c0fdfbe5ba0ab63069af25c1e9e7f693ee31d565cdcbda0ab92e0f4f3f2221725c1c5d0bbeac778881cb8033e59d30ab653fcc64b83d3cffcd5df871c1f09cb90f3e18bf2e5ff2e4df7aa2dfddeaefe54481f3b2360ff343f9b988ec73a34bfc313ef57d5fddeaef0babbf23a61e3a0ab653f8f25c1debe7463f4947959b36b3b3af23f36cff35631ffa3e9d3bf3a34efd5fcfd6bbeffbd5967d6fe75985d5dfca83180c88658ec8f2ac9e6eef7aac9f18fbcfb8e1f5e17564f836fb9e51d8cea9c850d0d5ac570e6bc207f3a59c4f7fc318e2db01f57fc2a4a6b80347d3a77f4c169325905c85fe8fa74ef55e3a709fe9d3bd78f4e1a652975f1abe4bc7b90afb9b18cea3ee7fe0a6d735d1f4e9de3ed48be19c98db) (branch 73 0xa3ee7fcd70068fa74efc5ea6776705c973c66f3c295f0b8f052ace3cd7c4bdd5c340fe8fa74ef731b1c7617e77c5725c62c54078fd531177d41b15c39ae1a0415fd12e8fbea0d845b3d70e6a234c9effc6027463c07d3bfdd5c4da2ff47d3a77e5e92cd63bfef5478c979521e1e03b93fdebbfa60b5d92c97216cff71fd1f481ffa77d9fdf756967561d70f5af92dc93fa3e9d3bdedabfd1f4e9df9e99c97ef0b87adc966cd3d662ae967061fbec5e1f736f1ef04766d70f5a1471d1c3d9ee64b679de98b0d5fd54440f0c8c65df23828f8c38cefc71d067bab4c989b4582b78fd5a64debbf0e3372a0323dfc5b7fac14677fbab056f5dff6eac14677e46833d7577ff4c288cd6e4ef7bcdfbabbcfdd5f73b9af7d61ec37cab873537444dd91c1517b25c1fdd5c4da2c8e0adebbf0e6b55e3ee3736cfe9c7c6e176669df3ed973737fc655e4de291c01c9707f75647bea03fd3afc6f857e4db5f1699208c9707a88a75fe3f9d5df7e3ee95725c1fdd5de1cab87ad0191c1592e0feeac15bf0f5abbcab87adc9707c2046725e97056a6eac5e7241637f8745f0bf5f7fdef464a7667b2ecfbc17dfe897be982ae1eb408c065fdf9fba55023252ff3bece54b8dfa99ef3c1854a16b1ae3ab9cd89c3f8dfb2eb2325305a3d07e17c9fe4f3d24cbe4f86d1e41e40f0de8fdf3988c164fa0d03cc689d2947dcff7ecbc94c14e913072 0x7d1f4e9decf0c2d5d65c239e98fe4a51f4e9def6eaff47d3a77f785c966c7662efb3b2d5fc3e9deee99fdac8e4bf785c968a9d98bbc9a2aff24494c9707774faf70a933e31d1ebf923c91ce7c63c910d67877b7574efef0b92e29e3d44ecc5dec79290d67d9fc97ef0b92dd3f8f513b31778a175aef63c9f0dc918294f8c753afe48b10be357ecb3500d116fbd161e871a5f34bd781aca1840c94983a3ee7fc9493e60e6223028fa74efc6d20c76af565ab4c9c9b7c79fef4d1f0f4c16ef5b1a7485bbfd62bc9e7bfbd57f92992e28a03beb299e5ec9e3a614032dd7cc21840d1f73fe4a4c446051f4e9df876c35cbc419c5494054d71bc80e9c219df8239477bfabffbf4feff5babefd75bf8caa034e94bcc97074cbdf5bce4be00f294eea52cc1ae5debbecedb635c75739b1f14d4069d2c1f35f17c6ff23c56169df51fd3501b11e34ef0503c280e9decf5cf14d3bcaa045dc2695de7c75dd5022a1e81fa58e9e07b12f5d6ba739f3c4f83d8d9bafef887b17603d3cce7cf13eaf563c7b50633f2127d2a09f1253a592e79a4f8c72deff5dd55d34b76b0eafde99835a9fcc1bbe0e8fa74eff7bb816c97bc2763fe4b360fe0b36ee5fbec0f817c6f7ab83e7792f2ad286f7d38e68b55cefb3ae2ac6b634e971d8f8c3279fb869a59f510c5affabf9ac01b1a0c013e31d74f359144bdf9a88316c600ef76e1db15eb8e4ed8e))))) (branch 86 (branch 80 (branch 77 (branch 75 0xf573399efa8f64f1495c30cde1bb3f57f0180344bdf93da63d7d7577d645753ed1f7315ffc78ba25eff12faeff1bcfad12f7ff4c2fb9dc1144bdf876c3f75608df817e4aeff52a52f40ef9a5821ff79fbdd2ef7ae3656a13758be571d5ce449047d89c7c5387d0734584e00b096cdd80334725c1f4d47f4d6c6c600e4b838f0a0224e4b838b0a03eff854d892c967ba4085047bdf80392e0e7eeac01c9707e247afbfd066a64b838692b9a3d889208fe4de592200e4b83e91a7dc289392e0f9d42d647bddc74992d59dc977b75648c9757f7314499231341f3a0cc213659ea24823ec74d75392f4c2823c08e36e0fa4fdd5c6dc1c5dd5047811d39df631d3cfec7d7d41853477da7f50614d1debbfc4fbfb1b4d3c0ffd90f7c3e27df877c3eeae38ba2c01c1f2fdf9052cbdd635a64c1f2fdecfce83177d745dac6befc9d3a5bcfeb1aeff86a8926a0e22897bfdeee61192f245eac6a24d89c4dddec90f4c281173ac52577e7db2e6fd4d41604d1c25c62f55c75739047c913474b3c3ae68f632440bd3c97a767785c0bec605e797e7ef2cf57f7c7574f25e9d6557f92268e94ec7fd27c63b387e7e1f92e2ec4f9d39c03ce5206253c8421083af0e0fc740277b23e8a49327bfd59d4e9552fe251a547d3a77a4e02383eea611f47dcffa25c6751f4e9deed5f7e00c23e8fb9ff19d47d3a77f9bd48f56826773a25efc333f449 (branch 76 0xc577f7ab40f8cec966cd2898df5676797ac6961e4d5ff8e33b48647af1f1d824fce97f44b8d2a3e9d3bfcdc7015675abbe02cf0e557fe3c9707f70a03bd126e6137fbddc5ac9487d725c1f923c912f9eafbdef31341f3ed8209afd78df01e3e3a7dd33b9d12f7fbab4c94c9bdeea811a64deaf80eff3707ed973ebabc799ccf7f8c577b98e0f92541fd13602c6f80fbff8feff64eabbf08079e6af080efb980875e3a0efc0cd0443b5449041004fb1f1e426131b3fd12e37a8ce8fa74efa830167864faf1c8598e5b1bf037412d9ea24820e9c468356f725fcd5041dfd7aa2025449047820c851b3a59eba795dd1e5a99eec7923885d3d57effaf017c97ef4ec1119b202ba3d93f4eb8e30a098e8c7a3ee7fcc7463c6f46fd1f4e9df9cf9e362be32fde9d87ffb2229984663ffa4d1f73fe63a31e32e8fa74efafce997beb5f1bcfe4bb278f577e3f1403fc7c2bd4663ae9e1fffeff9fafcc75d0c2228fb9ff44b98ea018c7a3e9d3be9ed8838b64af8d9620b2ac416b325934f4aaff92e0fd7a3e9e1738ec2bfef1f4d77978bf0aaff4704163b3fc69e4b83e9a79fd8ad939de27dfd8f9aa0822c6fcbcdb3af42aa03a77c05cee63f6cebd563b3e8963e3999f31c85f9d32ad9e08392e0fa577aef5c25c07e6dae82c15404107485577ae1d7ec4173192b8519b24782ab1e4b83e9f3577f5eab1d12d5cdd5c374a75fea0834 0x3bf01d07cc252a01dfe767f9789df01d07306cfd2959eb9b20896ecca73033eac87f7cc109208f0581a7958b1e2a99ef672390a48a50b43a80447f7f7c96086f156387f5bfcb3c0d85c8e8fa74efb157f7c97fd1f4e9de0f6735630764001ecf2ad03f259b34f5ebda740f5c25c57fd39cf81d22008f85021b809abfc0d85d00d1f4e9df999f18c179d2b2797579857fa3e60ae8086e0fd53fa3e9d3bfc6c0eaf8f8021bef4ff7c1f47d3a77d8abe3e1fd1f4e9de0f67ad7f7d61d5f07821bef4f25e055c0d8abe0ff1b894ce6c60ec8105b03792fbd3dec7f7987532f80c0d058067581c744bde9e865f0181a0b00d465a25ef81ac60ec82d47b25934c2c0df73bc7d306df5c1e1db1f010e9fe04416071be0fdf80a0c64e4da0c0eed57c0606e0fca77e1db3cdf5dc2fb3cec5deb80ed8c9f343af082c0de9d1bd9216c0ebc3bd101bc3a2237bd730fb659af85c0dce049047820821b3045a781d8c1ecf5ce7cc0b4e7c61d43a22c49047821b304a24e0283321273512411e155c0d45024820cc167db14495c0dec260b948c8dba99ee341500642245b3d44981a0ed839c66d98d44981a0ed8d725cf2985c97571241ece6220ac6a083d9f67ac0ddf80ed8cf7ad9ea24ef9b673b9a9ca33cfb81db672a4c756a62f4d18d9982a59bbfa8103018c08cb33b9d12f7a81e83018c0dec6a07a0c60465fbd3de09047f1838964b)) (branch 78 0x27ed31f5afbd3dee7a49632fde9ef8cb3f5fdaaa040c0630232f7d8aeff50c6b197bf31a89fed7f3b1630232f7e63fbcb9fb6d3bc08180c606026adec69e718180c2778278c1707c6cfd630232e897bd63037f182e332592f7825de7f82fd63037d8aefe5634716a67bed643c1103262e0a835283ab0c066da32c1d4ce7c5860336c5175ac3018cbb277f02d39aaf2a2c4d3cc2444bc9879b57d213d0a4a9b06dbab1f22ba7c8aca93e193f16fd068ae0ec1b5d3135664574bb46d722b840fd01ed0cb45707a8da0bf95e374f904ce1f3b6b4b2998e080445bed36d7db0751c7d37770f4fb5a49f154c751c4ee9f5c621f947a0b5fc278820262edf694fc35a399984b2c26f44bd71a1e83a4d3fa8ffbe73598db7db5f7f30c26613a4b68efc49a3b1347a29afa135c721c187be1e366df69b6937ea17685d713b41bb0e1131f41a283c0c0432e9aed681769b68ccc20384be2ef8dbc3dbf6b6b4ef9d8b615fb76f47c72b7c78e5deac3b00e3cbe5f27f87b3b673cc5e99ea6de1ebd7dde6c3260f78e088196fb4db49f1511b41bea834507822064c4da6da330440bbe1edfb5b5a77d953addf5e5f27fb3b3fdfe99a71dbed36d13b4ee1be2834507987b4db46605dc32dfb5b5a77e51f3bf17dff6b4f59a2ed2e7c72dfeff9f6ad3bede7bb15e5db5ebaebb6dcace3915eba07ebaf76b6b4efc4b55793b16da5ebb76b4efef (branch 79 0xa97293ded7bf7fabe3d5fdddb6933b5b5bfdbeb1dd4bebb697bcced6ff4fca977f7fabfdb46b6d4c3ed69f7cf1c5b6b7e1a63ba97dfbd2bdb5b5bf2906570f9e98b317b4affcbcae4f0f27b5a457c2b62ffe2f27fddce7d776e54d3b61d443dc32dad3bd4780fc1daef871f3b5a77e54eea179e77dfeaffeee5727b5a7dbf31dd4b94a434efca419d752e7c715478eb9cae4f3f27a77fb7f7e7a53bf5ea402bcbca86618640b9873f3db6e54ff0def6b7a25ec134ff866930fa77e199fa273172a69866912cad437d3a970e59b5bf2803cc3de6d69ef5797c9f81730f31fb5a5dd7fdcfad18699b5dbd019dbdd71f952fc32fcf2f58946ded2f2f93f9e0902f6b4eff69ce73ebdc1ed4478ff6b9cccedf1fce6610dd5e0ece9272d3c0a013fc5e4fd88c85f3589439519b4f6cd3e4e9f27d8a2aa9940f941e28d763def95e3722bdef2de3709b39dbbf4dcdb3f6c19491c00f1c08e1da6da3302e37e3856fdadad3bf19b49aa6b2fe5d9eb608e3ca09ed9f650fe7a5078dfb4db4663363816fdadad3bfc717948ec66ab1f65038df4221ed36d198cd13e37fdebb7ed6d69de291d8b636f777c9ed38d3bd76b4ef513f4ef13fbf170e51eec66ed69c3cfaed2e7c72deba77dbcf23957a3a7c34c762827bccb4f1da7d69f9dbe255776e57b1c83b5a77e54ffb715e285b4e3809a70ce0cdbf6b6b4efce831e28717858ed3b5a77 0xe5779dca3f5e1dad3ef88a4debb433ebc395c9da70f27a57a7658bcaa655c2cf4c4fcb1eb9d39597aef0ca3ebd1634e19a5d9beff9e94be35d3edb5a77f7ab6373861119b1c2dad3dbeb638661bf290676e2e198470b7e7419952fc32f5c3308e06d228570c133c123374eff7739f7c7e9e33f399bc7fb5ce66f0477d3c3451a297814d773fcfa67d47494efca8023ef41f1c0a913fcdf146479be2b1f8befc455c5b4db4237707bf30c797c9443c672ac0e94d01f6ae2998e3c7223836fdadad3bd145d25358debb6bb6b2bd7f25434c33fc5f16c5f3e38bb4e38f490f1c5c7153c5a6da32b571e8c6ef8e385cf1ae9f6b7ed6d69df51165c57f2bd3b7bf811190ec5dbe14673569df953bcb86abdb998bf273a0c19f5e1cfc9af4ecb13bfb7faf3c6ba7d9dffbff5a9b833394b7797ef072f0e5a238619b5bd3e9fc2c1c38669a77e918502bcbca8267826d2299ff1b301ca9667966f5ca95eff64d39cfb8e3d25d2a1f1fce66a79e3f4f0fbe3f9ccd4f028f1f7fe58654afa8e1e9f68cfca3fdf140440a98c2fd5378bdb23f98f57d3ed508aa19518aa6e3ca8dd7143c5447ab8700da19816ae4ed69de8aaec55d7d3caf3fa6ffcbc4d51bd78cf6cfab9f2908ac1e339d30d5caf19e3331cab7ed6d69dfecab72a99966365955917913d57ae76b4eff1c5dad3bf2bbcc313c27cefc53936d752b55e9bf811ab95db2c63fa))) (branch 83 (branch 81 0x8fd5dab48ceefdadf9533c99d542faf6cda5edbb5bf36421a4d537a7362f6cefcaef3bd5535b6a399b5a7b7d7fb6b785c5df865eb87ccb6b6b7d5cccf2f5933b49ccaff572b2a098609b5a6ce572f02c2f4055d60dcafcbbd3d70e1d95e3f089fd63be8190b1c78e4082c6a95bfb769f7dd8ca9ee1ee028ca8a5535f14326d8e41616ae7d5d0d3a77a4eeafb1d3b7db595e5e56f7d25859395cb7f02364e15eb97c9ff16c6391e0ab90a2a99f0d3b8774e1fe7cf8dae283f8ce74c35c527dd5cadfb5a77fb2adcaa605fcc5a0caa6ce833bf56391b5a7aec553e34d5c8f2fc54f2c9e13cb35fc22d307c797c9fc74794c74b94c74f61dad3bfc7d7842e7699eeed69df9e99655d7e8b28e87699eeeff1d459d3cdfa7df9ff1bc3f699d6c742caac8d97ef54de5f648e6f39508dad3952f45a70889bce9de17d785edb9530d3bf2a9954d6471c3419d78a07fc74155ff97952bab951c8ca82678269dfeee73ef5a7c3b70ac3ce68ae2bc3effb5ce66f9488ab7f022054f455c21a63851c88e69f032e62e17bcced618661346d6f4fc1a63851cdf1933772e999dbcfe9dfeee5531efa2b39634c7374efc28330386cf2ef57971cded336b7f8fac7376b79fd5df8698162b1b38f7b44dadeb1b3bf0e2a3cbcb1bfbf0e2f1cd58e6ed0e4d2bca58e54d469c74394d3be92c7d4698e6e9deef71d26988b3f7e4c698e6e9dfefc9a2d (branch 82 0x639b95e26f8e6d91f45b7a8d32cf28c1bd77d3c5967bc79177e13e6d6922dd46d4111c28e44736387b5a7ddcaa622e208d3bdefac7234efc2833d756391bfceb5de7fd46d4111c88e6efca419850667418bbeae1f9aa36a39b1c3dadf9e998699954cebfca41985062c70a39bb5be3841551b50447236b4efae3c7eac11a77e14198699954c58e069b2ab2365d605cb38eaed2441b437c4d04470a391b5a77f07609f4c79afbe48f140be1d67c567f2c2fd8f8a17ec46472ec70eb2077b1f3730f49a5f002e0f8c66b3fc5e5817f0403cbb1a48e0cf02f8759023e0a1797e6d30abbc0be1d642e1ffe5817b1f3461461bf140bf8a05cfcfaff8a2fb77ab4c582dbc508b9cf140bf7fe3b1b563abb5471e62b4d62d73e80789ab53b19aad846e99c7dffc4f4cc8b864d47dadad3bc5aafb2329c7095b4efc38cf5ab4dc731ad9c7095b7a46b1c256dfa709599acd56d86bfaf0811de7e9a811d3bf48b7f5c256df84ad63e2f6d3e1e1c70345b38531a9fb3a6751c7dff3dd70c5078a64cfea69decd3ad80b667c6338e9df9574efbaa71b36b627102e3c15dcaae5f7f7bcd7ad7ad5361a666bdb2e7bd635e138e54236af4bd632ab1b5d6e54bd8d08e54c36b7e12b31677ebc2fe71359aaf7f9aacbc85efcd020cf754e34c998478b355a77bdd538e9df85062d8efd3fe3171cc307d3ff68502a9aadf95b61fbab355bf4b16b1 0x56c4dd3766aa6bdaf7572cf459aadef7577aefaebb9bf0e559aadaf7577f6d7fbe1a77c2ff16e82f6e9576bdd5de87f6b797923c972a8119aadabf7d77e8674115a9c43603af68b33e2ebff1d07b4f3b494fa5f2a31b5a77e361067baa0558eb68a668fb5b5a77e3ceef6f5d5baad072f32edadf9533c333f58aef4f5a2a08dad3bc655b17fe3dad35c26795b2ce0fc9577abb5a7b771d7483d715da1955f798d1ea34e7a607ed0af979e677c3d6ed69df9f6c66b2b6ccae53b40caaf979ee779554f3d2ad8f1ed074dd7709bf29a67bddc74d92e7699c91a7476d3fbd443ed7b472f8f8fb4ccbc85ed6fae6cb683ad999191ff8f7abfd8d8aefa7470e1d0569918d778823fcdc3b62b2dcb95e1c0b92e51837913222ad89a0733741cf3ddcdd984dad35cd9fe617841cfdfe26daa3875b3323250626dae4a944d039cc26d69502a023a7dd51358eb68bbf3d30fe88ad344d5326f67e5234ce832b84f34443af0efe4abdeee3a6c90dd5f7a3c61a32f57e22b47ed271cc26d33d76b2a069ea0e6b8e06d7136d69344df413b1c49e661d7b470e678ebff693dff6b4efbd5cf6f65dad3bfa94aabec8ce7103c3979976d6ff58aef58e26d69deafbcc67dad2bc3c8f818c7c2ff2df2f0ea5dfda40fe34d8fdff1c3d169f4bb1fbbd6e734673eed69dff76ad35ff2cfdf127dffc4ed8f2a83ef4b2f217b5bf312833d149aa24b1d1)) (branch 84 0x79bfb4e2cf03ccf6b4914abda04d03aec6066d69f7574efa8679abda2066f0b58566795b65cdff5ead1e387b4b9cf966d44d09e0e60ebdad3932832ae279aa27ed6f075deaff7f9bc2fa3e6b9a0c87ccfc502f470af8a2e9d75f439a3821bb578144c0e3d802f63d805b5ae0ed69debb5a77f528957d919c0f081e1b312677fac577ac7076b7d9ca25e0527b2962fe079594b696d712d70c3d15a77e577950cbd5ff7aab9508daf77c68fbb578149eca58d88936b896b879790bdf73ebabbf4a89acaf223830336b7f8bc34bb433fa331b3ccecfcb4d0792a1957ac6fa33b3cab666465134bbef5c91e4aac7cde1f17fe8714b84cc3af0811dadebbec46474372625584ceff1698e87d4cdf2e1a7a31bf3d9b0ebc205405f6af573c956fb369fc2680a9792adfc0a0c0b2abe8fe0a27b69bb7a3599af19f6df798eeed03df467e2d3a3b68e8f6d3e888f9293ddb4e867bb57c50f5704ed7d0514722b53c4d1b41ff57f1241d60b68c6c08d73c344aa6dade9b00b6b7fbaa0542482da11dad3bf2a999821b3cd5075f6d2debbc2d8a0b6b7a7982dadeba7e52a991272bcc05b4677e5779a593fe61741ed1f2a15f2f01d765af6b7e668334d5c4cadb032a6cda89a13c1cc16d6d22b44d039ed05544d09e0e7b5bfbf416d289adfcb51340e7bc1f91dd19a7a2cda89e0b6977e55d2f566f31ba0f0560b11f633ae83e68fa74c33 (branch 85 0xc0eaa63cde5f8b65adf473bd82d3cde585a02af5c2926cc4f416d1cdad4f3551b5f0ab3970afb7346a7f0304498e0882e6b9b39e1a26fab828ba7db9a3563fc02c0938ed816c3282ec5936b7b182e8b272f2303a938e86d999aacf7a5e3c88cb728aeca306fd3672c4abc2c1b426a3820b821fdd51351c1a64df8e0d32baa0aac70417077d735bd22c84d470417076b7b34c9679792a185c8efa75d53e6bc70eb962f6955b56fe1c74f697ccf35d63e15d052472ab53398a8da8e0c75d44d09f1b5bfc5a6397c3c3cbe117c4f07d8b28bde8ac75719e5f41575a99cd71c1b36ac26636b4ab099bd034f47439a397339af0a0cc013e7436e62e660dc2383e2f0e065c7a303ab519d1c15135d18d999cbc3505d4b27559294a19ae382054fac9b7e9e8128eb56a79a08d88da8e8706b78b8759a62c6cc48588f28faf13d66b625b7d989668ef8e9e33cadcf16c6cc4b345eb6c7cdb7f43b659d6a79848da8e44d570447d42e8efae81f5d53eaec3eb1b06d30ddf48758abf77887a9d407703ab1f2b8e632e26b5c2622e39571eef569ae73100660f833dfc47b3f537c03b9c8c41d4dde923e840c811dedf49336a38f2aa475708d395a570e569422bdbddde309a4440ee0752f0e5693bcd952f08da2b2d86438d60746c02d8043adf6d5a8e25640eb20ea3d154238e0746c02d8043a3976fb4db56a0326683450781c08746c5a6 0xdad46d69df2a171deabf264787b40e5607b453bc06362c26b1b18d8e42df6d5a8e258d1e8aa11c71b18d8e323a16fb4db56a032668345078d8b4db5a8dad3bf28f984f83933eaff6d5b56fe13f9a8dad3bf3f7833ab6fe113f789ef163ea3c3fda8b7f8bc26bdad3ebccf6dd46d69df56c67a677ea8f16a36a9c577e213a89fdcb4f5c39461cd63a1b5a563a1bd63a1bf114ceb8ae1e800ffda55c2c2116b6f8d88e869df8b8341a4f45bf4ed3dee1a71b2e1c45380711e7d06d203c99c466bc82e645994cfcfb9cf1cfc99f790751b5a77e5ae93d986af0be173369005df20e18fe3b5590f69b6b51b5a779e5dfada7870c7f6b4efefd5dac434cee5e7ae57902369c31ff776bdf72b6c08bdf45f72c06d3ce3dff0d2b51b5a778ce22ff3e396ff7fdf6fea602a7c72f0c336b7f6fab98e19a69df89b5dd232a6c5a4473c136bb183eb69cf2cdadf94b37d7173e49bf7fbb84fb8c1a4f620a215f1ff1f729f45e78fd5dce25eabfdb42c76d1a81979f3a4c2a11c2046af0db54fd93db476d1ce0d5ccbff3f27951fc0843ce3a6af1285991414543bc6e137ace527ca846a36b4efc7aa93daa889adb5c26b8636e5d46d69df875f17eae668ab6b85cce9df875fcfb65572cb8e61faf0db5c34fdcce54e79fa8f51b5a77f631316dae062e56198f22b9d46d69dfcf8beb3870cb7ea36b4efc3de55e3ceb0edfd4c45458a74653)))) (branch 92 (branch 89 (branch 87 0xea11b6b0c3351be9317d5cc6dac334d469df0e5265f5cedf46370e19a69df93333738b6d6a37e520cc2833d71786dadebbf11de69ef54de7119188be7b6b51b54fd47c16d6f1e68bdadb5bf1a49957b7d4477e520cca97d5e3cf2fed88ccf8fe1377bb84e1e3ee5f770d27c7dca1b995feda7a81df118b63b879e924fd7c46d45fb9ab879604801b4809abdff77111fca8fdb41465462a1d708c770c0bb5a77e39349a5d2abfdb4237aba39e4d72bdad46d69df954cebf5c479803cf3bf2b6c7bab6d6fc63becabb965fa910a88888123110cb4ea36b7e54cf301aeae2269b5bfd7177e5779dde2a9bcf4edad46d69a7eb8f21e6dadadf0e4a265ebc5ed9731df8897d58f9e5fd78bc3a8dac47799fbc1957a7cba84654136b4f6fab98e54b329066399aed7019e57f65af4ed36a38f2b4aed85654146a06d0d326751b5bd3c7a7641169e319195511a81b434c99d46d69df4ba551a81a64ce9def111f8f2a0cca41964729979ff51a64ce9df563f6abd3b48da933a8dadeb2676b7d4230e9f648b2ab23ebea236a06d0d3a8deba8dea36b7e51f36b493a55feda36440cab89ad58f88b88da1a63b926751b5a511036a3b926751bfb5537188a48d31dc933b5bd63b9bd5ccbfc7724cefab1eb29648b2ab2fd7ea368698f16a36bb714698f12c789546d0d3883e673e59a442bfdb581079c993c8d237c5c8ee499dad28aa1be2 (branch 88 0xe6d69df4d5e79022348df1723b9b5bcf2b7d4691be2e6d6fc420cce8305fa8d237c7737d5ccce83146fdea37c5cdf5081eae4cf3437c99dfcfe93c6f933be3b9648b2fbf815a24e4ad1330f3ca7e7e35771b64bdc17efb23ff8bdb43dceb4637837db476d07e3d9f1477fd653accf15ee738a7fdfe234fd69ff3801f5ec22071190fb23fc60e9df5b151fc05010e048356076362f43bbc155fc49c3a0ed695debbd76872082ae9b04cc7421647bc588535dad3bea3de30c59b5eded9ed277b21f9e8ba73ed94d5cf693befaba17fbea3d91f9fb33bd81d8e9ca8590e65d0cb9d32c3be3a929960b2f165cfd97d57f248f06942c2cc75a1962e43a81a3370e7fc207ec00f2dc93dff6b4efb9eb55f6467389c751bf2a67eb15dea756a36b7fc825e1e41e112838aefd46fcc320ca5eeaf08941c74ef3fabbfb55724d46fcaa6570d874f5dfa4abc3873f13423ef43927bfea36a97babc3a8df0e1419daae1cfdc936b7d4e5e92cd70d560df9c7a60dae1b18ed1e3c0abc3b5daaefb18edc2cde990a08785861c7761b9ccbdb0e32c0cddb18ef4b173be8f631df87fcc2e394d5128dfa716ed966ec626962e4e3607e3c0717209217870f6e045577f06c6398557d04ee222d19ff17d63d7601ea3219deb89463f81f0803db161d71dc950ddb0c9c911927b71af6c1959d89a357d15679bbb5a6abfd35e1caecdc90e3b5a61c3af 0x8b0b95d9fbfe9c3afb3c7857dd81a32bb3da560bfb547ff8dce651f309f39cfab58649d373836ad452f75544d7392cfdf0e1a664f419daab9259ee4823b5bf36e966b86c83b675eaed59a1bc6bc3959d8920afe9e9af0e57660afe91615f6ee0d1a59a64b3f11b5ad3572b3b057d6b85ba2fec0dc99950c5f0640617fa8c802409409a3906711dc6d6d6fc6b20cba2f5a797fa8889a391e3fbf11b65d17ad20965c466bfc62e821b46cda89272015f042b68ae7328f9ce7d5ae17d6b1c54194d5124e402be0856d6ff5d5057f7d4299f66f31b8e3eb1d873494950c5f923e16e75619426a054dbea2c9f7df947cc27c4cb86540a9b7b273f7f3d8b0c0a9b7dadf5ac3241349ef284d4dbed6f650cd39df50b0ca13502b51bf114ccaa66d65493efeb36b0ca1244f9b7e1b2a7382fe1ac81ee2e6d9bfa766d736405e589336fc2b66a7a20a11244f9b7d39fbcae1aff7b28bfd3d9efb4e8649c79c708080d9ba9cb86c22f89f535e1e7161b902254371f17e61648707749d2b0c0a9b7daaccb2867f58586056d622999e99947c29fad6113e054dbd42a9d8b0c0a59b7acc953da113e056d55719473d8b02a6deb5cd3c76ee2361e1a7400809407c5a741fa7e2f0f088d98fc38c8088bd8e21501fb2cc788d997f8bc34e8a7476ed3a3840405ec446b607a235b160868c79570e9064f98d83f806f8b92bac7a946cdd9beb28faf)) (branch 90 0x2b9338cf668e80f7b96324e0ef7d5cca0beb05f55c7d70cc236041927d2acc5fca6888b777fb7e54073780dfdeafb9b2397fc371ca48c3097e4a9dc5e1bbe549f3c9f81337676223389f191a46d0d40ddfa76933dbb86f6dd58fca2f6a2ddfd5038e1c1f69ff2a32349a81c4eae7eeb9b880447e1aa9c83a8e2ca7b2d8658fc719b1b113c14f05b00b36df69b6ad46efbbea36b4ef88950cee910abf23ade77195e8def133fd777814a0440aaad8c712cb8cdb2f1c66c7131c4e3319bc65bed36d5a8ddf77d46d69df883e651f339f1e23bd14aff6fb51d25370d5c5e5e1ccadab7b91c2cfd46d69dfdba8b0b6adfc2bbbea36b4ef14b18af0d3e534efefecbb5dcb48ad3e5377daf7ed8408ccfde772d7571031ed76c577eee796fe8bb78bc077ddf86aedda8cdf39e3cdfa8caea39978eefb5a77d59b9e99dcbdd57a3a7b5a69c55cc77e6e8333741988418bb4bc207d1a7b97deb9be51959461ca30e731d6dad3e3ab1d6de2e28bfdf9bf408c0cae823adbfb7570d863adbcfc563adbeaefe2299954c5c3d001ffb4b8724b7c66eefa77dbf891c8b7e0608121ff2a83cb38e55579769abc1637dedde83691bbbb9ca9ee79e8b7292039e4f9e1694f90751b5a77e3429365565bf32455b48ddf0c6f77d46d69df9e99d8c1dc73eb395b60cc56fbda6cb717e8b0b48ddf0c6f4ef461ed69dfdfabb5dcc4f5b4e18deefb5ecc (branch 91 0x5dc217ff8eaeefbeaf261db07fa317d67c78fb48ddf51b5a77e6e7cb7f5319535a28d68ab1b6b77d46fedf463f0db5bbe9df9bd31777cde6798ed87d71786dadf9bf7988ef34f7a9ff9bc23979bf9e377d46d2323379872f7f3fa8b1b5bdc931de00a72906654beaf2e797eee197eabd264d1e8aff8f378de546f6b7f032eef0e36ca382e5102205bfa8c42e773dcbabd1cbb4da8cdfcb3770ddd6af572e99c6d5b4ee7113dca9ee19ee79ee34d117ab85206d7799eaf22b77dad3bf1a349b24596fceaf0be55b5c79bce377d46d69df9e999a46cb51566d97790fd7872d451b6b37366d69df883e7353c5b6b37366d69df87bccfde6189b9c5cdcd9b5a77e57799fbc9ea2fdf8b9be516a36bb48bc3bf370baf9c894f37e837f563aa6b88867a8c3b96d00e2219bbea36b7e6f33ca99bbc5c44d377d46d6fc420cca41985062ea37f7ab9bc23a77dedf69b77c450737f3cd4d796f9bdb5bbea36b4d3f5cde61bbed6fce83256084cbd79880233dede5f3957b7d377379870e228386820440919be94ee39bcc0d6daddf51a77f3931df00973a0c85e9a2e6f05b6b7d96f884199bd339cd1786dad39bcbf112fc32f4495d1bbed6fadab3cbd4d7d470ea36931f37827a835bd61826d69b3938bd60e466f4a730a7fca2d5dbd9e95c3769638c5102a02ddf9279305102205588cdb96c902462336013903771a8e2e53ff9587f2d 0x93ce5013be2236277b4db5bbe9df8952694e54d13f563deae81a8c6f6eba8dad3bdcfa27f37e4c6a30e6ba8dad3bf1e2699954cc67d33a921e8a7c3e678f26351cf3a8df876c3fa8c0c2a52d3a77e609f66217e69eef3f5f1e4f37f2351b5567e56d87f56dadf9f6cc4507b55eb03771a8733c795ef6a36b4efcf4ca7aafe377dad3be50feca377dad3bf114caa5dfea3777334e16faf51b47f5270ddedadf577acbf72415e9dbed2fe04406d40d46efb5a73797e54bdde6347d5c420cca419850667418a351b432aae5410d46ef9504d469edf4493b8e54b351bf3a0cae0b108333795e32b61ab3f3caf7ea3e45af4eda35ca82c6df2df37350236a2e636c6a2ddc698dbd46d6fcc0527dde7f5e5c6defcde998dd468e3c7d4698dbd469de7f71df6998a28d32a9965be4a0d833e996eeb1a64c6a2967aa34c6dea34ef73eb88e4c698dbd469df9bd331141ece5546a0698dbdad3bf37a61ffc799066520ccde9981e832aa38bc3673aaee5e9946f6ef1b7b5beb319b036595591f5f5e9e22e56ee34ea37a8d3b5bd77e13e6d692545371954a5c76ecdb57dc6ee350368698ef6efa8dad3eef3fa8dde3bdb5bcfee24d333b4cca543954cc453330a3666f41a53951a81b51ded46d6f959bd3133c6d477b6b78ddfb35553703771b434c77b77d469df9e994f55fc6d477b77de2e382e9cc7f651b5bbefc29fe3bd0e38f4ccde))) (branch 95 (branch 93 0x987a9fe08419884199bd3330313ab373a0c58ef6fb239884182fd46d477b77df517ce830fd6bbea965697cea8d31deddf6b7e7a62c77b7d5786a2acab24595591b2ea368699a751b566a1a9ad58f7f7ac69f683771b4348df19bbbed6951bb8d237c66ed69df4a72a3771b434c66ed69959bd305fe5a9066210666f4cce83176946ee34ed69ed54691be33777dadf9e987a9fe345066520cce832ca85fa8d237c66eefbf10832a2f9d061fad46f8cddf9c08cb2a51bf77df54abb1648b2ab2fbf82709e2489460b140cc7ce325661614db7cdfc5720d7b7b1af8bdbdb9e818c70a04802205f77d469cdeef98abbe1d85f681edf647b7df1ef7816f5b7553506b9d6c7007058e0f068143c20188a47127bd1544ee26b6b4d3577a4bdfceaefa82bb4aa24e9ec97463c09058e3a0ac5911d3bd67f7d8e3a9deaed6ee7b5431c76a54e55cc69db6b4f66eab98d916f66b9d5cc6c8b7d442ed289277b2b7bbe9de77adb66de7c718e3b9299b6bb5a77ab0dec5f31ba58b763bb11299b6caf16e8bd66f03cf4c4decf9261c90eeb801a16f96f77d3bf2c8e9c4418abc75abbca867bd8c64c76cf59b9ccde99dbd04d790db13b9c6c9ada77d371bd4cebd538ea37e201175d46d6fb9ef576b50559be1cec4a04d518ddaa6acdc4a37cacde988504a04d518ddfceacde8c6ed6fcf4ccbe4b35b025071e982d0c06980f94cee2888638e (branch 94 0x7d779e665503c669c7b55dec71e2efa17698e3c72aea59be67766992388862291e4aef2a19f1998ae6876c38e6e7c99d1d88d4796bbca872ff6c24b6398eaef2a19e6636a98c51db33351b95b63164479ebbf6aa05befce8d2ba1e4bbea998b3e3bd5de225433dd7818990a3bf0f0ea322204a28dcced596376b7b3bb38364a89451b81236b7df70ea055658ddeceecd76a1d44a2cb1bb5bd99be4b75dadf53954ccd11b2f49ab3713424836f698b5e36e225433cb60c2fa159eb113739b625198cc0ce45927efaa8f2d66f46f64a3a8dece79ba5ce882e3036f1452e32ecb35a8f773014ccdf4f5a6d9eb10722c9a5a77e3a401e6a30d3311cb5ce39bc6e9b38b956204ee26a8b7658df7544ef45bdf9be97daa89dc4d516ecb1bbea71ae9672b4bac2bd7441c1036c12cc265d16699e5e4ab92ddf57618b8232abbc44a864490b24476cd0ffd619510268493b79a3d3594249dbcd15e5ac44d1d20dbb106501d16776582cd69e08564886fbdd17fbdf5c33165cd8aef112a19ee225b89e0c8742f50bc32a6f14777dadf883e651f339f321514b89f8aa9713f15adfb9b1619bc51ddea8ca92679270f8afbe4a7d925328c3b2e235ccdf54cb56a1d3e7d03de077cde96fa3be82fa1077c38ce2319c9f8ce672864b1179a6bbc44a9ef2b17a44921059a0fe17d1df42337c66b9d98fb31465c569d86de6909e43c7d62018b50 0x18c38187080c4d599f192ccc8c9666816377ae7c9c1b3340a3c9e53eec8627df18df6c618df6df18df698637d21a2291f8a55b1f6b6febde72977c0ff7f746efc152f1e4e944691b4363ac3728cde3b63fce8cedce26d7dc377c8eef9b9cf2339b33acec330dbbea36b4ef88953f91954f4a0777ea96fce2ff4b1eed83e0e396ab4e435a777d46d69df883e673e1e95e98eff6fe968f0ddc5acfc8f38b686c7b5a77f3ea68db4363ddf51b5a77e74199fbceed5d5c7d6afb5a7234199ba0c5da5d22b63d4f83bbf9f19b8bf6fddf4efc8f6cac367a62f0ed69deb91b04d469dfa8ee95eb91e5195945b18d8f77dad34b775723e832ba0ddf6b7e04d3323699d9bdab6c6363ddf78b8a8d8f77df51194caf9f5777df595caa661a62ed2e1c92dfbbe9df975180360af0e354a2051f2ef1db591f966ee1bb8d8ed3bbed69df974a4d955946e55b4eefa8dad3bf3d339b03727d773e5b95b60cc56d3651bdf51b1da76b4efca3e6467cef57378464708dad2b9bcc3239869df91cbf3797ae6f30da5cde0969d36768af58c8e94e68ce82b3d2b86ef40117fbc795450223631a8ddf4efc7a693648b28dcabe736a06a377d46d69df9e99d7eb91f996a377dfefba6d456eb65fbd5c8e11cbbc6363dad391cbf3797e54bd7697378264704d469dfa82a6ef1f6b6fddc6c635036addf77dad3651f6a9bc3631a81b5bbed6fcf4c959bd)) (branch 97 (branch 96 0x3323a62708d40dab77ddf4ef72a72bfdbeddf77df9e995162d8ecaac8a8dab77da4e17fb2cab7db56a3059a50d8c6d0d237eefa77f04713c4a31653cc7026982f285f15f7c7602461d9f37c7723c740befb28955dab02baeb9f00706741e0a0f0f0232d53de944c7b5a77a893a7b68cba241ce9733fb62317bbd5dad39be4fd715da5d2206626889d98967de3bfef576b4f5c574efd40b0b88cd0efbbefac466267eacee2321a219885ed5cd0a263135bbed6fbd5ce4703bc692b3e498724c93d3363ddf4efcf6f10a32eb58e2254f7898a91f7d600407c9f58e2254f79d0550b67165889189aa37ddfa6b46fb52366364de3ed6ce32b23135bbef64f25be553198ecfe756204d51beefbeb59e9988a665697d3e7568df7e5697c9464a6216208ac7112a799c54c088f9dbf48b085e9313cccedc1f10b09dbc4260432a20edf63ddf4efe88860c95ac7113cce4ed681e0d03b82a598d9a64f519098f0ca3b7d8f69651dbae467cca3e08644162b1c44a9ef0c08f7d64701d7d72a8f42288d84860b8c20277d2166ab20f00cbc1cde3f888fe2747c691a81bbb305f8ade0e223f78c6d56039637e3911fbc636301b7da8b636539980d83a8dad3be5ce3722c270831590780ade0811660e275b46c1d46d69df96b3e6640f99cf82fd254d889d9be69b074ef73a85641d83a8dad3bf3a0c5d46fd424fc3926c1df6ed2cf4a9c39b 0xd1c090ff78390e5101bbaf6fb4db1e6fe38ddf63d3bf367a4d95594175655e95db519b4e1763d46d69df8c4a667a638bbb89d61cf98ad94142b9bc1320c1351bf51fa618c802df2a9c3232bc139188a90d8c6a363dadf98ba4d947cd9cabad19b4e4fdf763d3bfcfd34737e4ed8f63d3bf20d32d8dca9a81ef18d46c7a77e1a6575e569fa6cdac823608da1a763dac726934b5559046c11b5b1ed6ff1dc5ca8dbfcfd27c83b1ed6fcde99cdb0a8da1a76b3d3320d31ca9b3208d3b1efcf4cf5fc4e41954d655bc1d35c8d726adaaafd73e00e0c003c15506f42c1a0c90d15e75ec2b466d120e74b8ba8dfa8591e1c932ee99bbef1365671e3495362b062230a7bc07eb11371318946c7bef1f3b93e999152cd11e9d8fa60dcf13a980f0586cc1660b34c941805040b7d46fd47c54d234b5cde5a432f566d618813424ec74dc5ca65eb7ec7cb34993210d9b588135b1efd8c12ce78b13e7441d60de81c4c8d98d901d366a7a509e19520ec1d8f6b966b3679973ccf6307c4037aef190506646833a2b0cad8f681e0a0183620af029c0e60ad67766b7c8df48ff1ac8e4192395206fc6746f1b31bbee3771b1b397b2360ec7a8dad3be004de54338e90ac8e41e5817c8e878e5fbe05b8147b2360ea36b4efcb07ccdcf9947cc27cce7cd8fe28b20c903608d8f63ddf51bf1cea4d939565bd9476577e6ac82360ec7a8df954cc34c) (branch 98 0xf5f59046c11b1ec7bf107ccdcf9919f349262c8e481b18ddf646c1d46d5947657572ac91b2351bf0d333d32d8d647b2360ea37d6c597ddeb7bab22a1b50aadbae7c01c1cb078241a07706f84c97110962b226866f2a1c1a2fc4465dc066f2a19c119f5d04ddf48a0759bc8e418b7a068691beeb72e28be4717cc245c6ee3631b0595bab760ec7bbed69df20c8e6f112a19de48566f238b46add83b1ed69df904f9919f3107cca3e613e673e77fa4b91c5a356ec7b591ed99076cc5bb67d3164720c5a360eadd8f77dadf8b3a4d95596f651d92d0aac8f56eefb5bf114ccaa661a6592df5f58b668756efca3e620f99b9f0ab379062d1b1eadd83bbed69b24596f651d941b25a1559b8d8f77dadf88a6655330d333d3360d6eecbac5a363d5bb486a6f238b46efb0763dad3581ab52bb6ab835dbd546abb5cf80383960f048340a018c183de03c0647112a1c5bcfe41e7f23e7c31897755b239bc44a8715a264369221889bc8f56ec1ddf51b5a6b0292e18891eefb5bd95acdd198d9dd9402accf4393791eadd46d069934320c8e6f112a7076afa46acf59bc8e48db1ab7646c7bbe9df21a4191c44a8672a4191c91b6356ec8ddf4d95596f651d90b36561648db1ab76424a9bc91b6356ec7a8d3bf515b8ea06acbabab5d1ac4adeab990259c1e6d6b624191c44a867d4320b2a8cc6ceecd750f085a6fb6356ec8d46583e6467 (0xccdcf9883e651f2ce3d21ab62404832388953c43e90cfd65446e876c6add91b0763d46d6f9622d91647378e1ca87d20ab2b743b6356ec8d83a8df960f98b4f9919f3373e620f9947cc27cdad351d5d4aeaab335bfaa756dd60780503b5048340de03b83182b41b027570be9102ac32b603743b6356ec8d83b1eefa8dad33399716c93c8e6f112a19fa83ab0cadd0ed8d5bb2360ec7a8dac543e6583e65a8f9919f3373e620f9947cce7ca89aa8565d64d5b85652a2f5beaedeb71d755c0101cc1e0d02807706306741560623e906b36bb6f6036c6add91b0763ddf6b4cd0cb117e4191cde2254fbeb72a8aa86558b54faa9aae56eeb7aadc73be9f0dbed36a2ddeccf488ec329824c1cc6016c27344d766a8b6b6750eac2a8fac8aadae86b01512 <<< 1784))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x1405d246d166130a090876d00ccfce650f0719cd7acc79740bcb037cca04c9c84b7d75c7c6c5c478776d5cc36bc2c170c0bfbe6458bd2fbcbbba4e504fb9b86ab771b6731b28221c2a1e29b51fb4564cb3524db253682c556f2b7254b151b0afaeadacab62aa1d63a925212061a8266ea75924a627a5572369a45aa3a2a16ca0179f9e9d5d9c9b9a9998979695941830939291908f5b8e8d8c8b8a60895e8887868584838281, 0x5701023d3c5f19431f3be6671e0818543852401c3f3e3703e55a41453610515842e4e3e2e132e02755df262548de5e0fdd302adcdbdad960223917505c49d82b5d28160a2e532f2d61d74a1a47144d3a151331d65935d5d44cd321d2d1d0cfcecdcc0ecbca124fc944c8c709240dc6200bc5c4c31dc2c1c046bfbe561b33bd23045b4ebc0cbbbab905b8b7b6b5b4b362b2b134b0afaeadacabaaa92ca84ba7a629a5a4a3a264a1a09f9e9d9c9b9a9907989763969594931192916665908f8e8d008c8b8a89880687868584838281, 0xb0304870586850a0684080709838281, 0x16002412a527a4a32625a2a1172213a023109f9e9d0c9c1506200a14219b9a1e1f99090f980497111a0e961d951994930d921b911c0b039005078f8e088d8c8b8a8988878602858401838281, 0x605020103850484078386820081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (packet.visit 20).isSome = true := by
  decide +kernel

end W402.LongestPath.Fixed.P20

namespace W402.LongestPath.Fixed.P21

private def page (i : Nat) : Nat :=
  let branch (cutoff left right : Nat) := if i < cutoff then left else right
  (branch 64 (branch 32 (branch 16 (branch 8 (branch 4 (branch 2 (branch 1 0x11911881ba0c0843e3ca14543650f8e2cd54461875ea893e6bcc08a0a2d1182a371ef0f9a1820476c8ff3ca43193758b15223f9496d4861eb4afbce6f62c7f2937c3b248a53bf3992b9a7cfb4cdd736694b77e61e6bcd7dcdd68973043057e531867cd693179e732675a53ac399343a6fa9cda2a74a787f53fe727083e65419509517aa3c5922fca907ed2a5a981bb3cf1314eca01f9e288bef11aa9714d994d5d6e50d94f9ae6541e6b9384754e555b2af1dd15595c0546da6077c03b27aa89cf453f98bdb98bd95a9d95c3f16f1f9afba63e6acfd854d88d754ce50cabccac33ae9f4a6d9f8127024a6a4ea1695d35a151f7506e9224e15cdcac66d53b943595949c3ac33efcf5861ed92cb270874c9ca18a91442e6d59fd01ed1e1c93092caab3c756b0c3c510193a83c5101cf3939cad0f1927549c33758b93dd24c4a9e6eb0f5a533f7c9df24494dd96a3adbab7d61f9f571ac3f3f2b94f5742f392f015de2bf5e181deb92f1d5e0bcc0bdc5143c31ac7fabeeafd4026e7af1e90c5c9ea92f1d5b49eb928b237d972e411d6a5778b60f5eab7ef55e900c5776b07b2b84ad2bee4f5795ed762c315c9d7a80861ea05531b84ca0aec760e9cc819041e78afeae85f90520d56c721c1e6f7de3c4106ab2dc3123a8454c1d9545e501d2aa13a85572ec3c535725092419956a17d0c21b865cc75e557f3d4d45d190e5ac70f9b 0x8a1357c40118f1075ebe50510411aea5a1d789695c4547990ec4f61b32bed75c076064483ae3e5004c7c96d25e5410659713daeb80a20ca7b1281821d75d3d89904ab7129248208255d89492781c51b3d75c0fa093b457e3f392612483279489e2f1ad2b0c3067e3938e4f149223ada61419e802671e20fa2abf22c1f611719c7236f46010e4f0ed45f587236f4524f093a0717778996d57068098a985d0a571e80ca671d28b415aed2d0c590cc74022c22c08466bd21aaf2dd35525763c264e4c0fac035579ba62400ead9e1530e50992a56f8a49240418a9e5a2d46c65e43a654f0208bcaf299bb2918a3249849e521f86d0dd806a75e280822e7bd92f64edc9204c12ec6b193e2c10008232f43e8a493f300ffdce75aa9eba4d20d4ce1aaf507854454c2f00812be52f5d8b002f401357e1eaf2de020b5d8f4f29ca640d065458b19f86e2f3ae9b0ab88c693dc54786d05b71724eb507ab77e3c36436e18ce85e7563e2b5d3304ffeffd1df94290a61d20d55c1eaed08b287aaf0f0bab096a983e029186c5596940aa569b03d861ceac2482aeaf7ff1e1947e008cf52a38658efc37eea77aede4f7c3ac13ffabfc7fbcbb2811b5c5d20d5d288a99c4c886abe0d54d0f147559fb35703dab28fa620d576098097a9ca52a72a881aaa4110cb762779d584953749652352bcd55e7cdc78b15d7f6ac7848ce89eaa706864fe3b) (branch 3 0x175611d4dd1d5eff28011d5edf8f0b2b9fee99a22ec1af784ff9efdeffa6fdf54555921aa990f533dd91175506aa8c1e18cf8f7b3a684ffb7fe87d93f30ff0151354c0d57ac3d5e811571440a86858e1a7c36d0dbbbaee86ab90f78f05fe3fe2ff6fec3fecffb3e2a21abac1aaa287aae11574826443c2c086630fa61bf4fe9bf91fc81f9d7e77ff79b0f752113ff87f20fef1ff77d99fcfb5fe2fa853e50db21ca22644e7ae6ebee6f734a283cd79afb9bad11651809afca371ed9ad22f3ce6476b4a66478e90ea4769490bea4fce461ca50f64ae3845f94b14bd346ecf3c70a764c0fcf1617de19f54bcc99ae9394364d66b993679ae4611d3994eec9ec7614fcd160eca0ab1cf5230949e62f317b2853b2887e3d03f35f74c0e6acc7cd0a675d7bdca1951995267530e94db24c649da294a9a99d695305a1d339ba4679185734a572a7d6187b45879e727a24649185551ac30c193dc1839e72700aa64f7494d91864b91341d5bf940c139aaa6a66f28022c5c96e28c9b25bf6530eaa0aaf5f7deb0fcf55607d568bce4950abb1d7d7ae6afaaf17981618b286b1f32c75f564ab39b9eb0c5c94e9257aaa93be4b2c956cac76f1d4c55d8e43d7aaafbd56005995a2f1650d56b995b25695f7253bcac2adcb0c5e13af55b861eab8abae13262adcec1d2395c95d0f3c75faad17e5765795c9c875ecdefbc3285794c970c576a 0xbea69d9565e501d12abfd402b80ec35c93d25be64f280f40881e2fb31d5f5d7e7a9a8ad3208b58e0b3713d3562c0bec32875647282ad101abdcb43a655a571aa3ca9cf1d58f16563aea62ec0c820755fca0098f93992fd57431931d5aea62a20ca831661821d3127b0dc12a1c59c96f0412a2c59c9d40e2673d7531fa09244ac87e723525be4f5107c4aeb4ac30c19ebe4af91964ae1d553040cf7c08ec3287dafc8487d8428657c943a16087253fb50ad61c943a11253e49d0e14e566555606808da6ae85138f7c3151d8c05032a456862c81627408b0848210daa606abd574d52d56e784c91997bac01d57f74c5183ae5e14d7284c892abc79c94640baea5a2d43c65f8757c9e0411795790591a93d444314037c506a53c501045cf7992f327124a34cbf859bac65b0b0408c0465e43eade466cc8cfd35ca6a9aaf60d55383c2a2e9abc02044f95855b96005f8022a8a1eaf55e02bbab73d3ca46b8ab00f2bda80d57b83c2fca975d717b22468a9f16c0ba85c94355bc3dd75063274bceb8bf15afec7ff2bb60aa2af01ea911165535d70f0bae2a5a9a7c05130f16992940aa8abc41ec7773ae2a482ad86cdd3c11928ab219c5efc55dc9661fe61faffcd7d70256bb422aa709915b5d30d55901e2a3c716a63ed595057583556e1301235c74a54a5580d579888635898e75c54955492ca26ac9e6aa9fe6e3c71698bdab14f)) (branch 6 (branch 5 0x92dc893af486aa04d8eb2eb8a8ea9079baba7ca0043437cd9bdd5f88bb07fd5fbcffdcf8aa86ae10d5370f55baec88caa206aa643c32dd8e2e7ff47e7bfeafb27ec2a46bde0d57787abdf11575c40a8a85810fae1e616bbaec0d57003de29ebfb3fd97fc4ff77fd6fb35fbc889ae90355650f5608abd84c88885990dd0d321a2a7f3bfd77e8dfa1f98ff8afa4efec3fb7fe57f4dfb1fe61fb77dad50c63f3543aa212b7d2222111296d77f61ff4934f6e6a87544256fa444422252daefec3fe936cd0a1cf9f288db9aa2551495bf7911488b4bf6edf49f6bfef638baca1b94466a89545256fde445222d2fdbb7d27daffbdacf35442a252b6d222511497ef77fe93ed4d288cd512a8a4adfbc88a445a5fb77f6bfef4d1609b61d9123d688a445a5fb77f616d7fdec308679aa2551495bf7911488b4bf6efed7fde0ca25b0ec8a1f9aa2d51895b66a23111a979dfd85fbdff6fb37943e7b22878e8b9bb230e646e7c511de78f7c1e11defdf28ff521ea475b9d85259498b0a50154ae2c6614b02a97cfb919c378fdf73b74c0258a5f2980265534327633ad8bb329493d089bc53574cfca004e77d82f1fbefb15395e8bb227467a31d99bc73bfcc3ec0546d3388152b0f592b73bfd8fd37f64b98224d12897effeeff63eb76e77fe1fd33f9fb1ca34f8477a8fd614965262c2940552b9852c0aa5f3ee4670dfbee9804b14be530 0x4caa68675b176652927a11378a6ae99f94009cefb05cedf62a72bd17644e8cf463b337effe61f602a3a99c40a9587ac95fec7e9bfb25cc11268944b9dfeeff63eb77fe1fd33feffec051c7ef847e6e76a8f549256f851248934bb1dfe77fe1498b49fb7ef8be2b0cdfbfdea8e3f51fea4bd49cc94cdf0beb2a4952a95b98225512c973b761d33b7d6ff0fe61ecf947f39925341549a253373b7c2a8f549257feb3e144922513fb0faddfe77fe19a7efd47e6a92549a56ec224d128973b7d6effc3fb0b3f7efbf7c7dcd28fe525324f54a0a95cfdf10d3cc3e52dac30fd4bf3e399e2c6299dbb0e98a98299c533b54d7537e689c8d90acf14cc303b74c74d44d14de2998ec44e753a93c70e2c619f164be1761b3bececf14c93d12301d33f77e9a0491f1e52fdcc98c62db3bb912e8994bf476eefb3f30f5869e252f9aa60a67b54d7537e689c8d90acf0c0edd351345378ec44e753a93c592fb3b393d12303f77e9b89d85307ca6737e854d2a6d2b7e86c044ca26d2d81dfe9bff42a64c3ca6bb74de67d9f66fd0b4a267bffa15327efdf33761f0f9e535dffadfb9d34a6bd4dcd37c3d9fb3e6ec77acf9f7acfdbb1cfbff5b30cfdbe107bfddecfbcc13ec13f7edd8f7d9bb1dffade7ef8a4f8bf7dd31f0bf42cf8f3ecdf0f78f4067c5fbee982fbfd3012937efba63e1eff4c58399ba63e1eff4cff0aca51fbee98f85fa3b) (branch 7 0xfd33d49730fa96e618e983d933ef94e6df7c277121d93c086fb1d9204f95065420512a8f0c5995248c88a5c74d7531e50029bbec17e876f5530ceca64bb229c6760c64c5bf37d8ec9fc2a8aa622055043e94adf63b27fd3ffb9cc51408a34bf43ecfb17edefa7dbb27f44fb27e63866ec9929cf53faf585419508b0a881551e615202aa5cfb92037447e90290a972a6029d550319316fcca8a4f722a70c6ba8e5002abbec172aaaa1944af75d9156328833dd895cdd13fd3ff755475020552c2c895ba27d8bec7fe5c22851449744fdbff2ad93bfcc7fe9ff4fec41501faa1e145aa8f36c4fa6aa1551a56d91f4d1468a44bf4f6d93ec5fe9a4c5a284fdeb731585447edcc7b0a80cf651ebf549aa978e6fa6e154caa74adf4dc3f7228d14e97e97eeedc7edffe9fb3e547ca933552aa992b76f453229d2fa6fd2fdddfe3f6fd67b73551aa912b7e945222952e3bff4ffe9e279aa8d54895bf4a29114a971dffa7ff4aa8cfdeaa4edfa4fb3ccfbf7ccdf4d6945277ff4fbe654854baa982a75546ca90430f9860f3043cdf755545578eef6aacefcd15b1b2102b96edefba94acf1576ea49e3ae9ed678abb7524f1d74f789886b6c6ea4a5694a4f165765ecf1dd939c595f77f2aecaaaa3e3aaafdb8cab3fddedf3f875155f1ecfd9f371cfb0cf652bb783db8ffbb304fb04fdfbf7d9f7ef9a4f8f17317dd72ab3e2e57bf67b5 0xf77bc4a867b5cc45f609ed7317ddecfb5839827c5cc5f77bff771d316547c5cc5f77b5952f17317dd72bdfbe60eaa63e14e2fd54e3ddcaabd8f9959fb766fdcea548aab52b72afae8ad45725f75cabb2f6fdceafdbbfd7da7ea47d5382aa945666aad557257fa9d951588ae4bb73f77fbaecbdffaffa879fbf5239aa9d55295beea2a5158976e7577ff77fbab3f7dfbe3eea9928992263fd4b71cd54eaa94adf751528ac4ba63abbffbbfdde67ea5bd53e6aa9556256ea45622b52e98fdcfafdffbbfab69e6a96553a56fdc8a7454a5f77bfd33fee2963f62fb3994fef6548ff63c2ac3155b95771e79faafc75fd5863afb2c7f2bee6cdfcaebd555fb27374e7d4e55564ab34add39cabef459a2d12ef9f53b23b7d774e72bfb3ff7e2dfb2a8fd568eafe39bebaac956695bebbbe7de8b345a25d91dbebbbefd9ffbc79faadcdf5d55eab24add9a2c916697dfdbebfefbf667eab66e678ebf6faeaaf2b2c75fb559f569e68b58d90acf16476fbd166569890516bd5b24f178720f678ebc9672590faffbeff78f3f55b9bebaabd56495bebbb345922cd2fbfb7d7fdf7ecf58f3cd55aaaf4addf22bd1649767dffaffbe9a55b9aabd56495bb345922cd2fbfbfdf7eccd69ec79faaff565eacf3766ab455aa56e4145aa2d92ef9f7bbc76ecff647e41c7bfeca3b5579591f3e567b2d2a60c0cdf7bb2152aab44adf7bb211688b54))) (branch 12 (branch 10 (branch 9 0xb907b7dff987ec8e674c4c2ce993c4952aaa14adb1228514496c9dfe61f62498b3ef54a9f199439b62550aa892b6c88a2459a5f7f7f62fb2733f79aa8554495b6445122cd2fbfbfb17d9369e6aa1551256d911448b34befefec5f6449ed9a5439aa8956695bef459a2d12ec8efec9fef2a2f7e62cf559e7379afd9f678ef7de569c2d45e7cc5cd16fbf17cfbc559ad389876e417dfef5598f9bff70be63c0a73cdd5c2d7121ae04a368fd53dc7fd41589aff2ae417c07d489e45b27f53bc77fa9c82fabfc0c55b278f8bab5588f996d9bea558d55d28ab786552bfcabbc3b645b22dd3fa9db77fabfd5fbc0f2b1e16ceacd56e1e6ab8aab4852ae61954aff2aed9b745ba2e53fa9b7eff57ebbf6c18fd6b37571d7d867d8f375056fac2b8cddb3ae55caae92bfcabb675e8ba45da5d17bfd4ed9d77dbfebf13b9a6ea0adf355c2ae52bfcabb66dd1728ba4bafeff53b6fd77dbacf9f7ecfb0adcae38bab85ce243e63aeb0cdce98fa3b375eaa8aabd995770caa57f956ddd7ba2a2a91749fd4ebfbfd4dbfd8ff2aaa837565541e573c7b72adbfb37567d9ed1fd9e66e9ce41eff20f13ecfaaae3edb1ad3edcaa2a3bfb1aaa0fcf99edf7cdf0bb9dbdd4fdde7b78fd9994847d93dffd1fbefdb3666c903f3e3c5dcfdc04971f3effe87c3acfdbb9dbfdf7ff466524ee1e1f672513fe804f84fbb9dcfdddffd18e1cc7eb1e18f3 0xe3efb0248fb167c7bc70bb78e923f3e27df10aa8fdbb7babdf6561d9826edfde255d5aaa8f85abb9dcea071577ff47efb89babec0ecf99ba9fbbbfdf666f81ded0f30cddcedefdde7dffd1fb6e66fddde1983cddddffd199f609f1773b7bab5f7ff471770f37777ff45539a4eaccfb76e730eff7c7d9b987734fa91ec5eb3efd839cde3b73349b66bb9dbdd4fdcd8d7fb270c7b4db35fb9b1aa56a62c6edcc079b66bf77bec59b66f66d9afdddf63ca55b35dc2fb0a64db35dc2fbd75d3d226b1f9826d9aeeef1563d0194cb66bbbb36cd29b6cd773b7aa747cdeff73b24336cd773b7ba85f7fab99bb7babdf7b4a75b35d5d82540d9aee76f753f777fa960e609b66bb9d4fdddfeefd5ff7619079b66bf777ff7627734db37b166d9aee753f777fbbf52ca8db35dcedeea7ee6c7dfeefd5ccddbdb1f619b66b63efd4c063ebdf0e66fbf8474de161b47f3dbcacf5ed9b4c2278972702e878be7b42bbe7b458abc2bde7357d8f4fabee63d21b65e60e73765e3af1d7e4003d7a80f7ac8176b07b4032098af3c57afc82e2653af584183d41e6081c248567dcdf321753e721c326f7d0dc79843b1e5d43ebd7ca03882f51135c9799252612513e8a115cc716ee617418d64656b1c6a6e2f3357007806c64f63881d48f2828e20e91ec57d711695202a3cea79604671c1c8f8c9ed619200ea9fca009211f24fc9db501c49d61922) (branch 11 0xc10eabd3d8a78248e494041249249071d2e755e92d75e4fa091b492e2bc7cd926c929276904313e1d3079401045822d6a3d5c7ca124e88262bf5c8c11c7a626013e3881f4a17e4a43ec254327e4b4f4ac1195e1c9f9ed4ab58725a7a4d27e64fc0e54d8330f12cc5abbec93e2d62d0a29b56862c8a63f008b0948212daed5d350ca9d3c260998bb592fc7e8256e8c0838fe82ef38fecc1a919e00f8aff1271fc5c9fc50f195e33b61d742781045e45aabd78117928d27f486e2d21a41045cf7992f327ea4fe4c35d26015eb19e2e830232f3dc9fa98c1cf3edea3432beafc3c4171690137931a9d2c00124cb1e206bcd8c0f8bca483627b5b650f3a9018d276d02ea943c33fa2c8cc9fad485d7c3c618cfc2f3d6ebff35d28410657d4c87a9b445903195f5481e175697c0442ab6940a8a0cafae087b13398461d7c3687f90464e94273a65f8aefc57c93a0dd7b9efcffe8ce9000232bead622a7013204d78c3c436bc9ed591819ff00e54b5294746578cfc8c9b8a4ce99525910aa3f371d567b563f3278d04c67ff1c15d32a3aa8dca005e3af87a21903baf01177e2bc175ee7bf27f79ff9b6555e553c3d5e3bb205574a1e19e3c32e6ebdcf7ef7fe2fb6fe8eabea910f55a84553a1028142d8ff30cdeea703de3f2b75ffe27ffdf99ff07f4f7228055eb0f57ec4557e2640086843da7ff4ffcbffe7dc7f49f657ebedd7fe 0x53ec1ff6ffc7f9ffcf7e4605d1f2bcd97c57f30067ae6ebee6f73480879af35f7375a0110304d7e4131239ad22f3ce605d694cc0c383f423690917d0af3927b2167b0662742fc8690eaf59bb3cf13a4ec1e3f3c53d7de389a874c21529ca1b08e6b9848f35c93c389e453615c51c8b4d160ec2f54fe7a927885662f317b0c276191f89a3f35f7539cd598f9a110d753fca191a32379d76ba536c9e127890708ed711695da5a1d710dd271249e5cd21991ed6187b45879e724d9240927947f58618323043073ce4e949048c191b249e92f28221d707940c139aa3b533ca008b17250207364e0ec3a390848b5f7deb0fcf5230fa482f3929424b8add7ae6afa4c2f3013e2d01ac7cc51afa52a55373d618b92d5252f4864fcc96892b36237c11c7492e3c81ebd48bbd49c0544ad78b406a59992d4ad2bee4b57927aa0b0c7f13af52e0c3d4beaf370983ea83b0708c981311e78ade920bf2644cebc8721cd26f7de1c82675205c31fed4d6bd6ecab47280e00a6da9bd74aec35c8e92706615538e9c93ac5a731c9aab79ea6a12193b5ac73c9b8749ab16035c39075fae5052b43da60ad0e9c9694f4a8f23c78b5e1f3251aebc1d8193b0e9c3940131f279247b531192062d7aebc1441917c7e03043aa44f63fe0918c7e24e0820919c7e24b583879cf5d787d048f04a47e727ae4e0c8e64fb14bad2b0c30677091c247293fc390)) (branch 14 (branch 13 0xcc7e32fc00b8720fb5f96003ec2c08c7091fbac1021c9a0ed581d61c8fdd3f934123f8ec0ba59886b8c34004af5dd08062fc314171c60a3074f0b43164e70fe08b0b0008584aa306a9cee9a86d50784c1131a6b030b4f774c68c3af23c2bd7ca1300122c6864d1a30556b5a2d58618f61d5a53c0822f24c4f24f5c8e6587c3f06d941a75f14041173e964d2c9a4934731b4333ac67f45820030466943e974933301fdb1baea235221aab5078502af5de010007927aa0b001b00fe9c43d4e7780995507a7908a655807934af186a9821e17e4735d32f6449eb23d8fe82eb05c8fda97432ceb0318febce997e2b5fe4fdf5ff423f5fc0f53c08b24155a1e174ca96af5be02010b2d4814a054669f03d896ce9952412487f0f4008c7552918cbdf8acee4fc07fed7dc3fa675a00cad108aad426424aed86abf41e235865af0f6ac8bd7986aa80980114f54a50baa786ab422219ebc78674ca92aac4964029b79aa9df9b8f0cb549ed58d0494102aaf4355e31363cd74ca8eafdf37576f9400bc86d2e67ba7b11760fed7fd2fd82d9557953a0d57fc3d542ec8075d01aa790f0ca1865cff37ee9f73fc81fa7a8454f86abf21eabf1155688140619c85da1f243ebeea8e1aae943de340bff13ee5fd27e5bfe7f9973e8015281aab407ab8c455222645fc3e586f30d1a1714ffc5fff7f47f7eff87d95ca77f9eff07f4bf6cfc9ff6bf 0x43febd57857d5dda466aa955fa56e5117e80097ebeffddfca4ca92bfab8c59a80280a56e7d0050092e47bffaff3fcc7d7b73b8516403901fddc816dcdcfa81a82256e7df1a00a0225f1f6e47f33f9fc32eb2bce40735025034adcca01a0225f1f6e7ff23f99d679a80a81256e4500900d2e67bfcffe479019a3f6cd9a40b35035044adf1a02202a5dff7f99ff1d7bdcee09457206fdb6041eb73280680a977fdffd9f1fe671ec19037edb020fcd4154192b7e24064074bf2f7ff67c7fbfff888266a0a41bb507e8479a63642a1278a1dbf2a03c3dc408e8524f14f743b393c589d7efffe5a61e16d90e7002cde41b9079a19ea11004fa150058bd6fcafcc21990d1610e0543f146cc2200a88e7dc8d81bbf7e27e57e6e6804088e448026a2832fc6713139990e928e82b86d5d36728005bbec17e27d0a2d547bb20b8ca3e3a3377efc4fcafcff79ff4aa0d4d82050f878895bbf7e5fd1bedbff077940540d4fe73fd0e8ddbf2bf3ff6bf37fe2fdff20a7ac20d9071610b05433308682a1d9f72710374600690ec878041444679e2f3990b926a0961b175c4e50009f7d82e8ea27536ec828326e28f9ffb5f9c50cae208143a1f34affe5fb67db5f1101d02d3fbcfe8efcfbff8bf46ff6bfe540631707b82b83521d9214b3166fc41063801c50b9bc8663cb303e2ff3c76b37da7e550d50e4adf69f1103903d2fcdde7b7da7e5f) (branch 15 0xd1bfc420fe85f3ccf1e7dbf350b21a26bd43ba1fe698d90a881e2f3dbe220743dc40fe88a4f0d8ef3d9c946c4dff9ff8842e0cde7c86e67da8710f135ea21d11f34c6c85448f0d9db9a8210f71047a2693c51db67678a34979c4e3a37f89f9ba869c19bc8766f88a1ea2095b9a82082296d9dbe27ef3f9a43850f3c88288e44b5e1b3b3c4e39c49c19ae717ad6737bc7116445ce76012383c89c1985317ffed079add1db6a06209a5d1fb6dbfed10ce44e6e6a284544d7a8b745fcd31b215183c7876fa105a1ee20bf465278901f8767274b8a4fb6ffa3987ac34e3c411422bc8b66a2ea3095be874882c8309749dffc3fd0a2c61ebc8b86118edf83a4e661ebef22e7da0c1f3d6fa0233debcf1201197d1de3a166fa3b59bf03cce0f3e45f5e1b5f43a451a38305f89ce006f3c78851c8389cc5ef7f6d77afc64739c03b35ce73ecc3382e701fde7bfb6c13ef304df87e6f609bf17e93bc879c1746e8876e6eb3ed040f9cd7e2738fb6bfdef7d9f35879eb59f7071db0cf9bf177d824539bf139ced60e609f22efc4e71f6ffd1dbf0fce63882e981af45643b9bf139c7dbed66e8cef266e8d99ba31f99fbe735f89ce3edb9bccfdbf13ed9c1c4d04fdf37e27db164379bf12487f37e27db1c40f912f7c8b021ebd85e018f7ef6edfd3f90ad46dd2078bdc5206e71f43a474f00f11fc900085488674625b3247252a1263c8ba 0x93ca0025efb05ce3a4768512aa5bb2128ca5c4e66e93f5aa4352440a3f0d6256fa1d27fc9fb439283e84497d1f96fce3f276e91d3fec1fd2fe4e18760a225a8b0b23c1847f240bc4b6b0906484584881523cc2480a92e7dc9680dc975a01f2499250132938cf262d1992292d28518b52eab7940053df60bfc294d5a6ec85432d38fc67facfdad48eab440a490f912b7d1fa5fdabff975a84284497d1fb47ff0fc9dfe5bf27f59fa541f383d203c4b198b59b93b0f9f241010fb0dcb3a5011123c92009549b324f25a10a17559ca0029efb05fe14a6ad17642a1968c7e33fdad496ab040a470da92b72dfb4fff2eb108108d3fadffe1d676e97fe4fda3f2dccc040707921808b9add2a10a11a5d677fa54213e91e78ac5999ba5421382e5ba4678ac04dcb766b3372ce9424670127be49715ba936de7b13f3c5a3376976a5285294add6bb4bfc214a1525fe7b76876976afdafff824b075d3086b9e67da93127135ea51d29f34c6c854a8f1f8eddad0a21ee214f4ad278fd3fc7674c2c292d58fcd30b0bf69fdae09ea4da93ec51b14e6a54a5695bb4bb5bfd21321425dafb76a7f8ffe7f69d498f6f24f9a94294a56ff085285497f9eddabf6bffe14a0f6f3c94f6ff04a452acf5f6792b317d9bb58a589c5a7b7fb25992d325da9786bafc8bb2544c3b098a991338d6101a6de7cc30d793526d9bfca9b938c3889af532e9cf9)))) (branch 24 (branch 20 (branch 18 (branch 17 0xa63642a7478ff61cf0f1dbff3736e285f0f710cba7293c3c371ecf1f991df0f2ff3f76fff897c065e7b7dedd7a9bf3c38bfee4e0fbffe54aba730fe852b5f3fdafee9879c7e7b3abc7d1c9fdc3be3f4ddbffd6eeff48b63f7c95629fcdd63ffb775f3fbc77d9ed587cd6192ee67cdd673ef1fe0cdd677d826eb1b876b07304fb758dcdbbfdd3bfb9e2d62ebd1af455324a39bac6e4ddfb5303e6ed2ddcf5866ed399f37693f24c7c98e29fb5d63757fa77837598bc02705d63fd0b382eb124ce0bac7fa98acf6341f07fe107917fd20ffde9e46d7d3505b9bf0536438c3ae6ef546d4e52b6e6fc3eeede10e10e52dcfeeade3b7e0dd3f7bf77c4d1c6c9a406befd86dd006c4e327203a53bcc9e48f287aba77e5001f77d82dd1bea9f53cdd90fc63ce1f73fbe29d53b8814e217b4adba7debefcddd0e10ed2dd3ef1f7d6f5dfdd7ef3f7701a9c06dcc2710735b756ee86c87096efdfdd50d8fa719e1dd6666dd50d8e0f36e9d38cf0ee038382dd3b3599b746ea0353e4e7f5a184933cd6b6f0eb50910e52de3bfd6924cd4e49d09af53be9e79a63642a7a787bedbd21dc3dc43ce9f24f0fadefb391e70f9f78fbd4130ea687b3cd4e54e92b6f287487696f5dfde3ef28727d3acf0f2b3336f08727d86dd3a759e1e4f9b74ee09eddbd827cdba76b3e67ccce03af31fef68f0dba37809d9c079cf93df79f27d066c3499d7e865 0xb1f8bd580fd20e318619981c4dcf1499b7c6fadfde814f463eab04df52b6f6df5bfbd0a3048c1a5beb7e7a2edbdb7d6fef41f7cfe8763c3d4f753e87830601df7fede6df54fd5804adbe37d7c16fe8c0230297a0edbe37d7c1fbf7dfc8ec1ff6f33ed4f49f09af53feb01e698d90ab02787fedbf21fc3dc4603ac124f1a16ffd9c8fb8d07df3efda9e8e7c7ae03fff6f356015814ade8118146092f43db7efbfff4134f5ffb79a9fab0095b7f46011814bd077f7efbfa4e0ffb6b1eb1cfcf96030f9a9ec3fffde336fedf14c15814ade8118146092dfde87b6fedf2bd19d7ffffd04d3e7fbc66a60ac0256dfd18046052f41dd7a249ffffdff54c9c19b9305e6ffeac02b0295bd023028c125e87b7fffbfff41cd27b769c1fd2e6a42a6095bffa18230096ffdfe97fff1e75e4a066a42a4495bf221121825fffbfd2ffc8487c9141173180b1f9e268bcb01ab026be78fff678d03d024fdf38387b9af402f1e8d6b2c173e7cfbda7dd481c4d8a55919ede83b0302703067af9e7cfdb7a8184f7ad39c0c2fbd586a7f170580ff87e926e26e7357f7b7a37a56fe8308c327ef4f46f4bdbd13d1b7ffd261eb61830b0107db7ace061bde6ac3ab1095fdede95e9d18646213f7a7a7edbfff4dfd296020b7a3cd5862c389af5623ac4f9a63642ac51c8f78d477f7b7a746221ee2313d62d2723d6355f7a7a8ece4d36353fd2ff4e3ce) (branch 19 0x619bd40c3d697449e6ac32b1095fdede99e9d18846253f7a7a67a8effa5fe9cb0cdea061f35e79ab10589135eac5758bf34c6c8558c3c69b1aaede99ea518787b88c5758b49e354f53d9c9a8c6affa7fe9831face0e63cf2c3c16f50311efd87ab121ccc57df39fddb37a77a953719a7562de9d2bfbdbd3bd523168c625e9deafb7a67a77a9fbb7f558f14d36f501bc1fb8e6a64ac3a56dd9e9918746212f4fdb76fb8ff4c6dea032d7937a76fa0cd4dcb0e26bd575d623cd31b215628f0e38d3f6dc5d7a2ea1ee2311d62d278d53d3f67871934d8d4b71fbb7ebe6d7574f86b3e7cfb9a6dea058fb0aebef19bea75ea64a6e95bea6ec86e8729fbd378edf53affb8fddbd9e6ab155d256ebd17486496e3dffabf5f8ac0ac4aea0b7a80cbde6a6f9a9c8c71561db8a57f7b6e2dd9e990dd0f13f7a6e2defb6e3f78fbb7b3cd4c94dd2b6ec86e87296f1dfdc7eed8eeeca936f54eac6cd4c94d92ba77f166ea86c86e96eddfdc7eeb5a56921918e6d9e1d5663cdb8a991f9879e4d8309bf6dd5bb13683b698435f7dece09e7b7b1e7dfb3ec79ed0f5f7861afc713666f47d9296f5937edb8a1c76dc578715acfb27387749f6ddfc9c1c1cdbd411cf30c3adb8b783aa389fdedd799c1dadc4f586dc71f849c182dc544ce039e6ff5cdfebdb9aff4de9e8007d87a1f23d0ac279e34187deff4ffdeffa9bebd1ecc21c0c37b735e 0x82061fdffc5dfe9ef4dab0e6e6bfd77fa7fef4338188735fe87f7fa7fef71a6cc7eb1e18ec39b707a8ff8bb04fb9a6ff3d8b3efccde920ffc5071a61c18fcfdbfd7ff9dfef6bf99d04a8dfebbfde92decc1380c5febbfdee3f334e0b79eff7a7d8b383d867e7cdcd7fa7a00157fffdfe9ffbdff513a7360cdff93b39183fa7ed38079cd7a0effd58f1667de609c16f7ffff609b9aff4debeeddfe9ffbd3725fa00b1cff2c1e7dfe9efa9028cdb0b9aff4de9e81d1d7fa1ff0fbef756a11767ce0cdd78a39086c2e6bd03a3afb83fd1d5631bb1c5cf9b61735bd0a360feb3bfcd77b8edcd3737f59dfe68b3737b3737bfcd9a469b0b9aff42f9feb3bfcd00d9b61735fe9bd77f9b87a0eac690f167edb0b9bde2f41a6dd216b9a1949bb4feb26143e6e6bfd3d07dd3bfcdffebfa0c7f859b9aff5dfe6846cfdb61735bd0bffe7be7b4dbd77541a46df8136c2e6b7a7a0ed60e609b61735fe9bd3d03a3fdc7bfcdfe8314bb4dbd3d07dc7b1e481cd7a0ec5d4c7a456540d85cd7fa6f4f40e8fdfe6fff5ccf69b7a747ec33735d1fbaa0d21e6df166efdc97e87d46485df92277ee4bead66efc3377efd079958bbf725fa3ccdb0b9aff4de9e81d1dd3f14f37fa7472996c2de9d1dd3e69b61735bd3d03a7e2f1acad9b0b9ae9f99b6117546d20e09b617fa6f4e8e6e8e6d8459b617fa6f4921ad85cd7fa6f4e8e66d876103887c3)) (branch 22 (branch 21 0x988f9cdc5667079f246b839f04d37dc5f306192e4822e6c542780abcf1275b92ed212b1969c980b09902a6b8ffe6137769054f33ee47b0dc97696ec03727993d01f29f8c9231c70f9993291f5185c3f2e9ef9400c3f7d82ed2f4cac3d3edd918918fb8d366e4bb4fdd3fa4535a7b1029e42e295b93ffffdfbfa86f68608649fbe7f4cdc7b725da7ffafbb7dd3fff8098e22be737ec73186a644d406fe4f007a03e09ff9614b0f9c8e28c48b562b562c35e7adea82c5e58c174ecf809b82ac6e3579858e0463e29ee7dc8f81bfd5333267ad01ed3d8989e658ead20980c2ab1e33f431db1adcc9bc9a4464067ff1ae5d3df2800c21d4f7d835c3937f50ffea615a4bb231233498ffe6ff552b937f4dfd67f5eac2d3d8814f2176ed6ff5fd5ff5dfd437b437a741321ac2fc9fbeff5bfffb74efee3fd57df3fa4fbb45e7ae6d332201ebae1880831f3af6fca89167f63d614964c0584c81535cc26e0a9e67dc8f61d33220dd809026f93c01ea9f0c71c3de64ca47c43fc3eae9db9400c2f7d82f48ac2d3e5d918718f98d26752b10fba7df95554ec2053585c52bffffefbfd33744304324fdeffa46e3dff87eccfcafffe1481e6a92555256e5515486097ffeffc3f95d679aa4955495b9545521825fffbff0fe54135a249154972bdff870cce218679aa4152495be144922a92e57bfb33fc20481fd8e2cc92c7b2df0a2a90c12f 0xffdbe1fcad7a454a9230f2aaedca9cd0fb3ccfb37c21492d2b4a7b7c2a9238ad9805567db953ecc13ecaabb49fd8db31f0af1c26d99dacaa1b31f0f67dc53fd3d521cd1253056a604c806be4dc07803d09f793f2c2e727fd18716ac4eac506bcf5bd4858acb162e9d1f01350558cc6ab30b1a08c7b53ccfb91ec3af0ca9b31eb002f4ec2626f93ca7e1300fd58d18e987bcc9ac8fc8c70ca7e358ba76e5000543a8efb069b72a6ccfe99d3d5214fd7640a18fd8666757b957f49fd5ff5aa294ec2051b85d3b5ff55fd67e9eef502a9c44c8370bea5f0fdf3ef7f663bdefffffea7fe1f6dfd3c0903f7c5689240a4ba7f7fe1aad15710f9f359fbef89f6b36ccecfb3e5207124aa74a4f42438bdeb7c210ac8a0b08b82a37984901530cfb93fe1be175a024193a26193201aa9b8cf0c38e645e47443cc3b2ebffca003d73aefb05ce9be29ed3a5d90f863a61f337c3fbdfbda8dd7fc40a610f876bfb6fddbefaffe828327482ee74973afb8fdf1f876f85cebf4ffd6fef7edbaa48e209802b814f45f8e6e74a36a4895bad4244304bf07ffedce9d3db6fef7f5bc4e00af700a41839a8ba8da56ef506d0912eb7b74f6dbff0fdefb83e67efdc58b9c4150788450e217830751b8893830c7866fc1dea8ba8da56ef506d0c92dc7b7ffff87ef71c3ae29fbf79a8ba8da56ef506d0c12fffdffc3f7a754fcf3f4f498b827dc5f3417) (branch 23 0x38bc436dabefb336dbdfdb78ac236715b6f7f6d59c5f667e67178be16dafc31e1c4db69eb6da9261062be16da7160f188520f1e3a991f26b11bf07987688f78cc7c7cf93fe387bcdba37b6fadf94d55854ade91185461d2df1e9bb6f6df1beb7efba7f4911a9cc780fa7b0793e9bc9f8185e587160ab128c566dedbeb7e53e562d2bfea5ea918a462d3fd43d576dedbe37e7a6fbeff5209f3e705687887a96f9dfdee63c314f783ec3e447bc3139ab14ac5a56f548c5a31897a87abedbeb7cfea7faaf338317dc5e311ef1c3f29f9c58a2fb8a7efdf7178f9624e6c19b35bf453f7edbf7be3362e1d2235e38d37a7fef8f19a161cc562bac5f96322ccc6c548be58ee18f8b8d4ccc56199ef3c6b737aa7ac7ad7a9562d5904adeb5ebd19046452f56f58f61dbd6bd4ff55fd7c53998ac36eb8749eb0bcb17cb198d4f2c6e6f52f54ac52b1695bd523168c725e91eb1eb7b7abfea7faaab4713413f7cf352556152b7a4461518a4bd4f7fb47f49871d494b0b5532fcc5e58acdea558a562d2b7aa462d18c4bd5f7fd4ff5513147eb17ef96305637963b1aafbf7bcdead58b56312b7ab46311904bd7f6f5bfd57f57c316704e0633ee907356395904adebd19046452f61dbd5d3a49bfadfebf1a93e7f74a74cf3ee9ab147c60ccc672c766f56f5aac62b2095bd7a3208c8a5ec3b7adfeaffaf898c3cfde707356395904adebd19 0x46452f61dff5bfd7f13839fac741cd59056452b7b046451924bd8f6f5bfd7ff618d5cd3a7ccfbef917b2c64cc72c5e199cc5c5f3d5903cf1ad8be7d9e35ef5e591e3366e2d0f5eb4a321dff5f1321e7ef3f7c40c919f59330b28beb2a6b7b27b3464d1944bd9f6f69fd9413cd59356512b7b346511954bda77fd97f675e9e26e679ab26aca256f668ca232a97b4effb2fecc33cd59356512b7b346511954bda77fd97f667d9e34c164cb29cb2b0737b456595974aded1ed9195465d2f6ddff6bfda713f79ff5f9ab2aacb256f6a8cb232e97b6effb4fed7faf5640c3cf2ca86165bb7b47b5e661c5ee09f7ccc3d595ee09f799f7c4fb3cb2c6f5e165d7fd7a53ad69e2b4a568cc678db76f6c7cb2e6f681e6f5ef6eaca9c4cc73e1999b8dbc5f6f4cf63e59a071b0eb37e7cf58317ace76f6ef71fb47f64f74f7703327966fcdec7cfb7bafeca9938982a23f6f63efbfecb3d67d827efdf786489447966e6bd33d8f3edeebfb2a75e260cde9b9f67d9e371a9b1e599cf8bd373edee3f682ccc5e6f4d079f6799f30433899be6f620ff5bdbdd7f6514fb0738221adcc137b6feb7b8a7d8266f4dfdaebefd9f17a6e3dcd3ef2c71f0c9c57a9eb2ddbd97ed0f6b13266f53d867df13ef1b29a67dc4c9f3f2cb6b0f965d19b3e59c0e26778f78de3717a67b17b45ff73d66a4db7678dc9c0cbf37a67b1ededbfa6c6d02cb9c4cd7))) (branch 28 (branch 26 (branch 25 0x3edb8bd377dbdcff4c0d76fa57d9f67dac1ccfd9827c8d3d33d8bda7f5fdbedff4dfd89f78d58ba607489f7ecfb827daa6c8d44c673e38d5b717a67b17b4effa6fed559038996e38dab7b7a97ad39365131c66f5267ace2b7b30ebc9af6733e2dedea4cffb2f33e488079c3159b717a67b17b47bac6eb59c57b18bc4fdbd8fb0cfdbd8bd3027cb24dc5e99ed0ded05d5e3a44d256dcb27c5b8bd33da4d6e3132dc45c13f737df1899ae3eb3d370cc9befcfbf3e7efdf1e70579c19be7ee6e199ae0cd5f7d67f8fbf7cc7680e06862874dd51acfccc38bd9860c4d154dcc39ebd7cf6f2d1c1dbdf0d244d2ebdbf93537343daad341c213cf3c20756962f10e0c515a7f2d4410b53d6ab087f30da01a05a0da240d40c4416a7080cb54310206ad5ac1881c22732d6e10122291ae1881c22d74804752239400d7b4375a7ec168368468e2d7e10cb469c62006204622b08ecda01a05a0fe8d56ac62029102056a5a02146256d00d02d07f45fd0cd108d3a3529680681fa27e8e688eda01a0da13e87fa2be8681a13e1a5ffeb6eb095e5a718841616a0156a4621330b540ab579f72228368468903545abcb5806b55ae1887c22f32d4488c46bf08d5d22b9400d877d82d08d1ead85232ec8d88c46611f9b427d11f472b5348a102b570a1d2b684fa1be8dfa41a291a5469d3f45fd1ed0ddfff5f44fd11f4245a9ce2604d682485697 0xfaeff39176f30f5821f1a90fefed5123d4af2d2f6ff4d09b4f8f619f67da4fb738bc4e2c95eb739d9123ee2694f669f9f3e3cf96a3dedda1d37467e8fada182d4e5aa1616ae14302ad66616b4156bb3ee44686d0cd0f5a3ca9a300c216b7086cb5c06bd5b0188ac23732d5e10d22391b1c23d74864752339400d977d835e2ca9a45418621a91d7646c86218623b1e2cda19a1fe8bfa415a81886a460815ac686851495b437d13f47fd22d168d523569686fa37fe268aeda1be88fe8fe87fa278d76713026b44e20325f8bbff66d0a70fd06d584e39bf13d1a832b4e95b43234e8d425a1fb7a3ff8be86ae0e86faf28a8836a0f9f6b37e549bf2af1e259067e5ec83f03bb796135e5a75f1ecf1c1c219f05a19266fb39fe8efb1a19644cfbc7978ac33dbedf671ec1a96d7aab23bc5f634376481f677ef669ce06a2ba39b4e2f4583a43aa3585a9cb542c2d582ad66616b4156bb3ee44685ae687a43f4d34601ad2d7e5b00362ad90c45611f996ae4482363848ae91dca006cfada75b505a48b67849ab685b6c25173a4e449e6d0f487e8efa2fe9056b291c2056be145256d0f487e8afa27e91fa55a391aa46ad2d0f487e86fa3fe9268aefe88fa33e8bfa2756a0e26a786ab088fee626af356b15ad4ada311ad46bd2d1ddb44d6e640d15f45fd19c3567fdcc0d656e5e15b9cdab7272cd5ad56bd2b68e46bd1b04b47f75b990) (branch 27 0x345d6e7fa3e8cfa3bccf8ff73eeb739b1d6e4e55b9cd82d61c4d6f0d7e119fdcc0d86ad8f0d945cda31a415b156cd2b68e69246cd1b44b49f6d1cd1ed23f487d2514ea6913fbdf7eeb7b9b66acf2b5e95b47235e8d825a3fba9aecfef7e8e8279ab3cad7a56d1c8d7a360968feffbdfa3b087d67487cf3e87498b8a7dd6e7364678b5f0626c38e11fc5a2fbeccb63dc4d91ebec13ef0900b625b38315a2fbfa2cb6907b59f1f667c4f8f96d4b6d17fb968768b7bd368bc6f75b45a4ffb968768badce6dfdcecdb9c4dc73043e1b98b070970374186d2ed3006ecb7996f40df2b7f9970244ea382ba4df2801c2efb05a61a855c2a4edd91c3189dc2873697fa815bea4d8815bc853e95b4bfd3df5134da3788dfa7e9cfa85a7bb698699fa6be9dfa6f96e4c2dd03499e690c0dd96f32de81be56ff32e0489d4705749be500385df60b50ab8549dbb2386313b850e7f502b7d49b102b790a7d2bfa7bea269b46f11bf4fd39f50b4f76d327f4d7d3bf4dc4dd16efedbeb79eb7b069b732055be46ff357015c14afe9e6a046fd1c14fd3ad41dd36c71a6da729b4ddf4ffd3c7f6d83169b732fb685bc389bdf62b7def3162b7f17de6d38ae02b8295b4e35023828e125a87b69d69efa7fea08a754fb87bf7cfde6adfab8095b4fa3808e0a5a83baa79bbe9efa7f99fadfc1f79e6ae02b8295b5023828e125a87b69efa7fea0e25bf8 0x3ee0e6ae02b8295b5023828e125a87bfa7fea0f70526b8a7de5c0ec0e09e7ef970b870f35b50a3848e225a8fbfa8709b0f89fbcd5c257112b6a347111c54b5277f50fd4714f357095c44ada8d1c447152d49dfd43f51fd3e6b34f5c247133c287b36a34708c30fdfb6a0efb3f66d41d8b3ecda83bfa80304f9b5077f501acfcce29b4f9b4db503509b4de1426609c569b175e8d26292e0c58ad3713882f8f1e20f10e2717d718383cc1078e131e6d47c373079f3e3045fbf3e3ec2e21eae3ed83ab91c7eedc7537822b939ece579e1db572f6d6d332179ece673e785466d4ed54d56ae48c532b9ad4c95b53353b5535623908e6a5a99aa5ab3b6a66ecd54d57f547d4f11b9eae3d4d0d7ae472e4e10def572b36a66a8571d5c94adaa11c9472d2d4ed52d55dd4d617d4df54579f1324fd8b82be27a85c1d9c717b391073cd5c957292b6a66a9471d1ca4b54f6fcda9fea8fa9a29ea17ab8f5e7a94694df639a85ab8e95b53238e8e425a9fbff9fd4d14fefdafdea175acf4cadd66507353f56352b7e6f588168c6a5eb3badd7357dfbfe70485fbcd4fd58d4adeb118d471d2d4ddfdfbfacc3b6a7e67963579e6ae3ab9095b53a3908e4a5aa3b7acfa9bea7e274f8f0839c1cd4f55c74ada991c747212d4fdfbfbe7d4d9ad4f4c571f6f3f79723b6a66a78a7efdf79f13f7efb2e38bcb91afb3ccf58bee29f7ccfbe7acf5727b)) (branch 30 (branch 29 0x6f88e52daa17db54eae48bcfdc18a2b95981cb3d5cc3efae6edce0eae771ce94e2e3c2b02e4735f5cdcd6d5ad4e8e4239c96ab6adedaadab3ea78275f967e6a54ae4256d4e8e4239896abefff9fa9f1d94cfc4dc4ccf3cd52ea9c4adf622710a92ff3dfd9ffd914a5f6e6a9c52a4adfe50a91c84b53f7fecffe70a30a709565c88be756f63e5cce5cd1284cd5ce573d2b6ab6ae47311cf4b53b5777f56fd57c3987ef673b3dbf54e6ae7aba095b56b57a39c8e825abfbfabbead8a5cedb9ab9eae8256d5e8e823a296b0efeaefabf973cf3cfea9cd5d057452b6b047451d24b58f7f57fd61c4fd74295fae97357415d14adac11d147492d63dfd5ff586115855fd52ad59e5ca0f5e5cc0c2e876d52d56d5f14fbda61f67d997283cf5f6679733b6ab2e66ae81e7dc1c7665d1eda282e92fe8a4a79ad3843eb4ad1d3ecfb6af6b13d5d03d5d23c763453592ba67aba82f87541e5d6c2d3db5501d7839e1462bb1ebb3af0b38385c615585b76d68d6bfec6b66b7827efdf754ce2604fdfbeca5bb32ea6d6aae7afeedef9f6722b3fd9c4cdaabbc2cc33cf8376aaf3fbe76ddbfd95e5f76cc41f0136b1fbe7609f9fbfac3df704fbc9b9c1f7d737b6acf67162f7acfbe27deba95d625c2ab9fae6f34744f9e10db3a5b3a9fdbf1e1988bd82d46d54d64be7f5b75d69159d9e16b03ac7decebb5535976d6d8f2d591c4c09b55767d 0x9b557714f607d61ebebafcf0b66a36aae7dbf2fd550483ebd6d46d55d9f67dd7e3898136a36aae7dfd541d2af647f9f785ae16412935f7b5a8fbecb98d462d7d83543a54fb5839fb30041f7d75b8b51b553597d15db5afd547de1f05d4c3a47d9f704fb8a7b7b54a93de34e2b76a36aa6b2efd9f7f562b567c75f36fcdd8e49533e3ac3aa5d7b27cf5b7e6edf95f242711bf317cf6ff79c70ec9e3acdab1a8daa9ac9ac203f33e2d46d642cda8ccf8edc2c0138b87e36a36b2333175e8e916a3494cf1feacda8dac8ccd0ffdf30ce4953e3acf855730fd6762f1db07f76b0f8f3dbcf5e12c183c79f3ef5f3e3cb97c60eddb045d6e59f0787379c5a51b3c18bcc5eba5678fe12d49667f33ecb9ad5133ac703b1141a6ea8ec1dbda627641a6e62ebb40c4ed834dec9c7df1c2e7876be81adfe59b345f42c51fdf2ee710c7fd07ec1835bfcc30b93c2efaeec1d9dee61f5df05addae5aedaf15dd18ba18b9478062e862e70bccdae9ae5af55de18b75785add2b6b76ba6b96bbfafdfc011e047852d6ed74d73f5e3f8076d6ed76d7df5efd7f13b063bb7b43dbcf9eddbc3bbb3bc1b5d35e01df4780bc397880f1abc99e5e53c2ea4f8123ccbaf8072801e1efb05ae9fc015e1af815d91e719f02c7c0336bcffc155e318baa5f8815e06ba87e0895b5d35e7fe07ff8335fa3ba8f025aebff01ffc01affb6bafafbff02faf38d39) (branch 31 0xf1300d0f876fdf0eee5df0c2f071e3cd6d74d78d7e8eea3c096ba6bfedafbebca7fd0de3cfde6ac02bb695b5d23b68eea5af3bfbffd755da15286187c72c006176fb6fed75c4fbcb007da3b67c5f682eeaf6e785e63b4b37daed66dfcf3f33f6fb4d7585d24df695803e1dde2077f315e0c39f1c2fbb6bc6be6bfadc686f1e7d827c333f5d76f719664faedf6d75b4fb476cf8f3e7ef8b736febfafbbece957a1bf0fe09f7c5b9b7fff6bb17564ebd1594ef16e6dffba49ebba3e23dee166430f8f36e6dfdae873438180ec1a7f5406dfe9ffa680cc97332ed81dd577f32f048bc478574abe5003c5df60b7fa7fe967f01578a97976478c62f31f01cfff00577695620573215fa55e06ff4ffd15f5f7fe04d568e623be96ff4ffd0df5d7fe02d7ddff71f5e7d561600f88822056679ff79c35317357315db4adae91db47752d79dbdc3447d57f5d56aaadccffbcf58b835bc7a66ad4ab9895b55a3988eda5aebb7aafa23eabe349ed625c4e9d1e1fde7b5a1aa31697aaefee8935f13eeb799d00d4e062f0b7e1a9104666b0b5bc73e6b7aa68868c46a51ad4bd534677f44713adf923dfbcd58b56a52b68846a51ad4b4677fd57d111695baeeb0fe1d71ebb7fbfa316707ad4e7844453ef89f66b337aa462ce0f10fdf16e9df6713527cdba762cfbe27de1101d4e6bb70091c1e2dd3bfba54b6bba359f9202d4f11047ff78dfd 0xba3d51c50dba63545ad6fe93fef1bffb2d87f795bcceab799d7f783b7e70399c39df4b81b88314581dbf3160b56b4babba8efe6af0abc495b55b56fd7cfe028e723be96abfaf1afbb6976baffc03eadd9b8303982e957cda0ab9c8ede6aeeabbe95fd74d7c8eda3be9fab5afbb6ab07ebcfaeb8730b9df5240edc0eefba5266d9abbeaf0a56fe008f0a3c497f01edae9af3ebeffc0229fd482bb74bad9c634a4cdb3576d5dd4adaf11dd477d2d7ddfd75f5e79976fea4f674a4cdbea403ba703bfc3c3f4e65bdcf6adaf9fc011e147892d7cfe03dffe01c4e93f74f7b73577d5e14adfc011e147892fe03dfd7dff80452efd27ee99ab80af0a56fe008f0a3c497f01efe9fffc011c0383d7873c7c0229f7c4fb3599b4fa3807078fbefbdb03c27dc53f5e2edfc071f0004d67e6609fb82d78d3f04f8b5e613e693f7efd9c58a5c0b96045f0f0fb83b79e12e0c18be71371ec1f369ff7cb81cbc408bf7040f1985e48b9faf2c5cf979b30bcfb73cd6b7f047f057f0647991e74bf81bf823f8376fe07ff82f0f21fbceb7e1ecf357955e64adfc151e6479d2fe0ddffe09ff82c5a67f76e6618679aa5d5e54adfc111e547992fe0bdfd9fff04e2794bd33ea55cd52eaf2a56fe088f2a3cc97f05efecfff82713faa03ce9619b66a9757252b6a847251e54bf8277f67faa22d2fbec71f0344b987efae4e78541fbf717b383c7be67))))) (branch 48 (branch 40 (branch 36 (branch 34 (branch 33 0xefbda7d9c10d667ec36ce8973ee2f0e4821fbe61bf8177d9c4ef9fbe5e47f02edfc0e09f37f02ec59f67dd68789859bf8177c4f6bf816dee2960b6bf81762cfb3ec59bf817785f01df3f6bedfc0bbaa3fbb1f31eb3f2267c3c9f58863ba5fdbf3e38f819e3e06fe04d9cd2713303feb6821bf81619cc14a4bae60fb30c331e65e4b7ef5e58bd79bdc0f383b79e1cfcdfc0ebdf67d6e59f4ac67f0e6822f147f2f47b820f1e7cbd3b6b72cf83078eaf519c5d9ebe79a3d83c0f6c589eefae3de3e147cbb23bd7f5cfbc7c2b31f9cced7e4fd77983ef67af9fb8278f8565ef5f5f0cdae5fc395ef57c52b7f0d6b87f1047c51f24bf85bf86b5c3f88f6fe18d72fe1fff877fe2103b47ff76cf6718a0abda8f7675c0c9953caf7a57ff86bf8723dc8f7a5fc2fff0c7f0eeeadb267f0bff03ff0de6604f0b896f13d80bb657b51eecd5ef57c12bffc35fc3d1ee47c12ed9fc2fff0c7f0fedf03ff0effc356717b896e7cf97b3357b55ee4adfc351ee47bd2fe16fe1ddffe19ff86ed3e3c3d9c3db9abdcaf7a56fe1c8f7a3e097f0b7f0c7f0fefff0dffc395ec31607b40f762dbb7f0c7f0d38a0f67b4e2f799f7e7178a4ffee8afe16bc7c2f69c5ed656fff7457f0beebbe51b29ce07b2b80278b9c49ef5edc2e71c0e13d33dd361d6ff75331c23fb405fc31f015ef47c33adb66caf8abe495bf867fe1efe228f823e497f0b7f0c7 0xadffc39fc47b7f0b7c0a6066dff887fe1e3cffba160aa7918eceb6d2057b15ed4affad7f0c46391ed4ff80fe19dd30241ff85ff5b3278fde6ac72bd895bf85a3d88f6a5fc33bfeb7ff0bf33feea9801efeea263b31dec3ad75122fac7e75b6902bdaaf7a56fe1c8f7a3e097ae7f0fee98120ffc33ff0e9a79ab1eaf6a56fe188f6a3de97f0eeffaeffc33ccffbaa6007bfbaf3383efdc18b031f14139bfdd415a3da8f7a5fc3bba60483ff0cf679aa6d5ed4adfc311ed47bd2fe1ddfd81ff862cfbc7c2e68ff3a6d900836acfb59c09b8b17df6d81ece2c5ef8c5e27ef8f660fb3eeb73e93178fa9b8a3e0f1e22e67b4e07bf97c2be1ca805fc3a972f757c51f2cd5f357d12bffc45fc4d1f247d12fe1d5ee7bffe20fe27dffe25ff88f2a73a4a30bfbad9ef055f147cb3adb51959757cd2bffc45fc491f247cd3ff883f8977fdb7fe23b4c582acba3e39abe4af9a57ff883f8923e28f9a7fb67f12efff11ffc43665ce0e6af8abe495bf88a3e48f9a5fc4bbffc43ff11a4a74a1ad3d81b53cf3cd68f8a3e497f11efff10f679abe2af9256fe228f923e697f12efff10ffc4789d5a2e95a8637bcd58957c52b7f1047c51f24bf88f7fd47fe218db52baac7b312b4f35a5197cf1a8ecded8e082b34f68c4f67d965c0e7f9ffe0ad28f515f07cfbff059989315f148af94515f3cf3cbe8b15f5f3ef37f1357d15f64adfc551f64) (branch 35 0x7dd2fe20fe28fe2ddbf897fe27ff8af3381f18a2ffe03be78f877af7e757b992be8afaa56fe288faa3ec97f107f127f0e7f15efff13ffc53698bf79abdeaf8a56fe208f8a3e697f12efff0effc4369d56d133abd8e28da92256eb50911ef4bf8777fbdfd68f3cd46d4912b75a8488f7a5fc3bbfdefeb7fe02c798a2f5e1ce39a8ba8da56ef506d0912eb7bff87ef78917e7ef351b5244add6a1223de97f0eeff7bfade646c5fbcd4915ef4adfc391ef47c52fe21dfeb7ff0ee490bdf9e7ef357c55f34adfc491f347d12fe27dffe21ff89713f5f1af886ce35cd5f157cd2b7f1247cd1f44bf89f7ff887fe25c4e9b491ed68f8a3e697f12efff102f8ffe015f00cebff00f2f098fcc5fb38b14cf33cbe7de3e002e08b5a7bf7cd5e13f3831768bf383dc13dbb7bae789bd83c4c11e3fb3e7e7d98b9a3fcaacf97d3ea81e78f89cd37f00827cf8bf8071f67cf99cd0459fb3bdacce4f707f70b162e2f3cc7edce2fbadcf8ffaf0f3e23c7c11f0798f1e2c7f1079d6e59f078ffe0bd7d3dc1060f1ebebee08b11fb28aaef30bec6d6afe1313ef0690520aac9254dc92b7f904c47f5c2d22f6ecd1c1d5d9ffabe83ffc2875eed5ccf58ff7073f3ce9df437e3d59fd6efe2ceb1ae1fc295f819f1657e5fc59233e2cb7f166b87f1847e467c591fa7f164ffe12fe2ceb1fc67bfad5fc59ae1fc2bff17ffc62023389d9e691deb8baf 0xf552e59f9bf852bf0afca56d70fe14fe308f5a3f2937f18edae2afb26ffc5fff0a8b5a4e261e5856b5cfeb757655eb4adfc291eb47e12fe2fdfd71ff8523b26b1e7df2f59b5abf84d2e59f9fd6eafc2bf295bf8c23f28fd262bf8cf7f5affe2fff8c2ce973e3fdeb3ef69b5ac4fc71cfeb757e55fa4adfc5dfc651f847e92fe33dfd6bff8c7fe2f8f8573a9de8c6e66d6b9fd6eaf5abf095bf8ba3f08fca5fc63bffc2bff1736b5cbd6722dfbfadd5f885babf3d7ebcd31b2157ecf1f19edfc611f987b88fd75fc49e3e36fe33d9e3e158f8d7fe2fff8c1f2f5e7d9e3e14fe145f87f0a15eb4f6fe15abd7ce2a66c5da2154536acfd59ab9aafca56fe308fca3f497f19eeafa21f567fe31c4abff566ae6abf295bf8c23f28fd25fc67bfab3ff181e79ab9aafca56fe308fca3f497f19efeacffc636d75fef4d69ed27faa973e3eb3ece973a6ffbaa749a2561b5af2ad4fbfe83d5863e155decfcfeb77d7aa4ca94615cd4adab11cd47692e9cd73dfd6afaffa4fab36569b5abf84f2b0e063de7f5bba72ac15cd4adab11cd47693ff84ba46b9efeb5fd3beace66d6b9fd6eab05184add220c239a96aceff4efd22cfdf63cdad5fc273fadd560a3095ba441847353ff84b5677f5afe9dfa4c75f69e6aad558256e9c8b04184ba4effd7fd38ab72b051885bab9bd76bcd31b2157acf0b9edab11cd87b88ed75f949e3e30d73d9e)) (branch 38 (branch 37 0x29d8f857e93eac3ecd1607fd073efb31e7efb5f19bcf6acc5f91836b5fe838ba7629c66d6bb2c0dad5fc2756062c585938514da9a989b8d070e68fc683fb4cfeb77a06c94eb9b2a895da4ade81ab1ae51da47ad3ff84bf8577f5abd03567d93eb91d446d6b139b062ff699fd6ed594eb2057695eb4adfc291eb47e52fe31db567d73ff854dae2e8c6feb4dad62430ac756b7e832c71c8b7c717bfaddf155cd85babb5d7afcd31b2157e4f1f0aedae51da87b88f5f5fa49e3e32fe15d9e38b8d6e3e30f8bf567d733218e263bfb4cd5cd57692b6b947691eb4bf8576f5bf567d73ac4369ee08fab3e262b2898ed62ffb4cb9a7dabb50b757afafcf9a63642afd1e3e31dbf8523d70f711f9ebf693c7c69fc63b3c6b70acc7c65eb7eb9ffc2b5638b9b13b59abd6afca56fe308fca3f497f19edae7ff0affc63fb4fb0354d886d077acf57e62f0fd63e31fda66fe314eb2057e55fb4adfc691fb47f12fe37dbf8cffe31ff8d4cfcd5f3de0957e6afd2bf695bf8d23f68fe25fc6fbffc67ff1af33febab5d9f7f5d34e2ff699d3a8794d958f4adeb918f47e92fe33dfdd7faed621b4cfdc149b5aff68bf67d9f63d639b1b5abf84f2c7e181ab2b54765428afac3913f79fd6ef5cf68ad5abf5dadfc651fa19ae47edeb93ff84bd73a3bf8d77f5abd73da54c33afa2bff19984ce263e0fd61ef356ad5faed6fe328fd0cd723f6f5c 0x97ae7f1aedebaa6124fa2bff19d5ab38b9abf4afda56fe348fda3f897f1befff19ffc6beb0f5fa8b34e27ee0fd61ef37f1a57ed5fc4adfc6d1fc47f52fe39dd4c249ff8d7fe3704f9fbcd52aafda56fe348fda3f897f1beff30ffc6b1d749f3d6717354aaab52b7d7456a3f697f1aeff30ff5feb0cd7ea5738b062eaad36b589fb83ceba3f0f3856b916faddfc6a96ef557f067c695fd7f1a48cf8d2dfc69fc711fd19f1a47f9fc692fe34fe3bdbf8d7fe37ff8e72fe1b5ad6f5859fd6f490f1256795b14ada411b147612d6fdff7bf486da65f76a645418aa25a76ad1799e193b36b56cbb288e25e41a96637d61ef3afc5294a559eed754294f7a810319519e6ca96caf7bdb65ffe3f4079c41107de6a52acf76b7bd467865046c5d04ba0d21dba1ffc7f7b566d21e712ca0fbcd4214a52b7f842946792f7bdbb3fd0ffe209d4b6812cd4214a52b7f842946792f7bdfe87ff152dd306b4f67ff8a55973cffc53508369e9883ff11c94af372cff0a40acf256f7a8cf23629690edfe3f2dfdef3369ecf35205294adfe10a519e4bdef7f96ffe36203cd4a559e4adef519e46c52d21dfff1fde8fae9364d961d76d316872c51e6a4d7ecfbda6d3c7f50e6a88550a56d8914285297f8effd27d8879fd439aa2154295b62450a14a5fe3bff49f62af85f3d0f3a5150335442a852b6c48a14294bfc77fe93ec534f35442a852b6c48) (branch 39 0xa14294bfc77fe93ec5f50e734f35442a852b6c48a14294bfc77fe93ec5c220f3550a94a56ff08528cf25ef7bfb17ff1cea4758954b7a49f2a13cd4094812b72c84085297f8eff23f96da79a81290256e590810a52ff1dfe47f2d8a71ffe255f12cfbff122059ad480dad5fc262299b362e59ee78a74dedfe1ef60293e59efabfcf86c79f9f6f7ad21ccdfc27baa60aaa9bc4cfe1314eb7e1a1e3fb3ecebfdc4d8fc1eb3ecc79b5a8bf3ee29b5af7b789b5af74a9e26ccdad624b4dedd3229f667dcdccc5f31e52cfe13ca693057b538a7245cd16e5b1d772cb4f7cdd350a46537b74dffe329aee0e293f70f8bef59c18befde2afdc2fbda559ee0d77b3e45a9cde73560599bdfb5abf8af0311690324a42ca2ad526a9b9256ff20a5ae39a93fd043e084a7f45faeffea9bdf13c522fe84fd39d23b53fc22eea8fc2c329117b0b23a44ffe2ae91fabbfeffff15748ff1fa2c137f15ab567f558cffdbf355daaf52be297ea45ea11a78bacefff15fd17fea8b5f9e26495dbf8aaf65e9bdfcc471735275294afe84758ff084685297f8eff6afd673af4e8c62a4c91f6b0dd624defdd62f1e959bacec79bdfe7fb7e6aa45274afe8476a4274294bfc77ff4fed58f56dafde8c65521c5caf7b7eaccfb49bdfbf4af1e959bf4f61f38a3cf6d5feca06db166c51fae999a31842df5efc8a2471bdfbf8af0a4a5ec90fef59ff7efd2aa6 0x55ea57f423f522f50152effbfeffff157e9fdbffeae35b3e269a548f7f9ff7eaa655ea57f423f522f50152effbfdbffea2a67bfcaf541616ea4fd29f34c6c854a8e44263f1dfd08ed484f0f710a7a5893c7edfe3b3c7ab1f9fdffed48bd3f7d05cf17eb3f7b4dfab69bdfb5ae7fdfa82a93a57f423b5213a14a5fe3bfefff7ffb506b37bfec33ec82bdfb5ad68e49927fefd4a616ea55d2cf34c6c854bce44263f7dfd08ff28550f710b3ac224f1a37fbece4dfe2d58ff7f7fffc7ff334defdad78fdeb35275294afe847f842942a4bfcf7fdffed5ffc62fc7d74ba31aadfa265454defdad5fc578f04fdffe2a7ef8f667d867f7a7d2ed37bf6b57f15c8a8f393e2aa539fd6afa5515af8af4a295434e4afe84fd39fe1fe50a50a93ff8abfcf7fdfffe2bfe97ff81c56abf89a295d3dfe6a52a5495fd08ff285485897fbefff8ffe494bdfbf8af0559e4b14be16ea77d613cd31b215650e44263f38d1f7f423fcb7a42a87b8877d611278d1b7aece4f8ae3f78d9ffe2bfff7ff218fd7f602951bdfbf8af11e3fbfefc33e3c7b36b5e3371d2bfc8e2a6f7ed6afe2a12aaa71bb5d6bbd9b8c5e316a9ddd1a960612ffed299d95f5967fdfbfcbfdbff2960cfca9dbfca57f427e9cff2de90ed1844bfcbd1f7fdfffe2aff2ffdffdfdeb89bdfb5ac0599bfda9629da57f4237a43b46112f47dff7fffdfdeb99e6a58a7695b7a43b4))) (branch 44 (branch 42 (branch 41 0x6112f47dfff7f7a0cf352c53b4adbd21da30897a3efffbfbd7325993b561216eac7f594f34c6c8559e3c6cfb7ae463e1ee2329d68927840bd9f6787ac6f7fa3feb8d69ee63b37bf7f150b0954e7671facb3fefd58f56512bfa11e8decd19446792f7bdffe2af47fd77f6714deff3561158f4afe847ae463d1944bd9f7fd1ff5dae9ad18dff8c9bdfbf8af0898baf2c2568fe832c27f7eac7c2dd594eb3de698d90ab44722130d637bdfd08da7b346521ee233dd68d278413def6727c570d6347840ffe2adafebbfb39b55dc4c512fe2a15c718a1fd65961158f85bab29d67bcd31b215688f1bdedecd19487b88cf75a349e104f7bd9c9f15c576347840ffe2aebbfaefecff300a544164b37bf6b5e7cfbfefe9e74379f71669bdfb5abf8aecb8c4c02755cb3becf9ff7ff5abae6f2aab5613b5fd08eb9e8d184aa3e80e463e1644ffe2af5ddff7fff8abae6f3fe7fa3e26f7ed6b06055e6f9555aae12bfa11d722e11844bd1f7fdfff9fd77337bfcd556ab84afe8475c8b846112f47dff9fd757ed50b37f15eebf9a1bfff157f15d5566fe2b95c2fecf9a96296f6b7fc42daa3e89946121644ffe2af47dffe2aebbffbfff3df1d6ab80961bdfbf8ad7c543f0eff3fefe900f125abaebe899daac2434e87a54d51f503573a82958ffa13f4eff4b48478bd1a2c2a8fa03ab9d0248ab8593b4ffe2b5f150fbe7bffc56be2a1ffff 0x3f4ed9566f7efe2b5aa6367fdfaac14b52bfa12a73c59ff10490b52ff9dffe2bfa77e7229bdfe6ab05124afe8473882485a97fceff4efce713cd560a2495b9c41242d4bfe77fa77e7116073096789c59cd374e1f533eed4f4a8afc3491606f7fd03cf13304fb31eb374e1d606fe2b301d32fb352b995f67cd52eabced74bea736545e551f44ca0942c89ffc55ce77ff8ab99fb3fd9629e6a9755e256d951788069733dfd9fecbc4f354baaf12b6ca8bc4034b99efecff6549cd9a6fe2bc25e2e6abc503ed6e6500ea8fa26504a1644ffe2ae73bffc55b3fd97f334d348e6afbfd355126f7ed6afe2bc25f6c5f3cf2bcdbe40e2844a08fe7dffe2ad9db2b9c8a6f7e14beda9a1acaf21f857fe15db676cb5f18376d3eebc7c4c7ff857136b5d92fdb6737f15ffc55fc5474b9edf3d7d9f67c4fba5371365786fe2ce93bffc5bf49ecdfbfdf33ef8123d84fb74741336b57f15ef8c536d2ffa0ffe7f33d03ab3d01d9fbe3ef1326d6afe2bc7b55941c5abbffc55d9c536b5c81bfdd6fc34da08e6bffc57b732fc706bcbeec7001e7db99afef13413767ff8af13a5a879b5b7b8b5a1f768a7d8f3ee29edffc576bf8a9f19adaef0d2ac8dfc69fedb5dffe35ffdc5206dafb03be2536daef99f66fe2a79bf7f166e71b2ace45cff5a564fe2bb737efbfde6e935e7c5b3e3f6da74728e7bf6b57f097f157de04be74f1c09f9bfdfff) (branch 43 0xbfcf6c55c6da22e75a5e77feffb58ebcceb4fcef3735c398650f8ede11a6bf7dcdce9c39de4dfecbccff35756ee7782b58798f8a3a457e61f1d7057559a3e22e74c1e775c9f15aa3ca4507f38b378ed93783c1e33571f688fece3e7efecd83ae0f7ad7544e77064dff3f382b916a3a317520f3bff4df9682bc33c507dd6e59f3788b0768326ff8cddbcfcfce0fbf7cfb59d29c5a7b758f33911b22fce4469e3cb5f0ff251fc429c33071d9275ce44349d127ece44348e726b81333910df437dcfff0cff5fffb6cefca89c36ddcd7bf6b57f097f157ded9d7f93f41fd77f67ee9f43d5ac1176722269f43c726e2b58229baca7db77bf7f157df56967f7ff8affbe29b6ee6b5abef6cff61efedffdfc6a99c4c52cdbf799b6fde2983ad4db7735ad5b3f7f6fb4db7ef6d591a31962cdb7efedc1af16b665f10e69b6ed6ad9fec3dfdbe2411f52068c615686dbf7f6e6dbf799b6fdfdbe2c831e6dddb3985686dbbeffb0f7f6fb4db7efedc79b6fdaf8e609b6ee6beffb0f7f6ffefc591b4db7735b2fd87bfb71f4d9b281831fac79b6eedddfdbcda9deca060eb61a318db77dfd943b6efbfbda6dbb9afe12fbdb3f51e2ad3ecebfb3fdc7bffc25cec7479b6ee6bdfbef17f71ee29b6efbfb166dbb9bf71ecdb7735efdad5f7f7dcd2b57bb6ecde4830fa7ce26222dbbdfb5af7d9127af6fc11336ddcd7bf7de2fbd751a31a09f6 0xbcebdb5b3026dbb9af7ff71ef1470ead7a31a09f6516dbbdfb67fb8f6b36ddcd0c78b1e0e74ccd18c620e23cdf91ffb8c8f7f71fad78cd0ded669bd9373e3f71fad459bd8fdc41ab1f7734deedcc3ee3acdeafee27f716b51d266dbb9af7efe2a2a5798307ea3efedffbfffc55cc0a95b77bf6b57f09fa8fbfeffff099b5dbe26226dbb5abf84f7d9167f0400c1b6ee6bdfb5abf8af7f6ffdfc137bfecdb7ec3aeb68c6827dc536dfb166dbb9af7fdfdbe2901ae268c6827dc53ee29b6fdae68620a337ba74afe19f51ffe12fe1334db77bf6b57dfff8177f6ffdffd6bfefe26dbbdfb5abf8abefefeb5e756deec09b6ed6afe2bdc136b5ef59b6ed6afe13dfd6bc4db76b5ef9870799b6efe12fe2bdffe2b99b6fd98b36ddefdad7bfb7fefe29b6fdf136dfbd66f44d66d63ff8ac537b77d7ffc54336b47f150cdb7735efdfc25fc557f67efedfff09ffc5799b6efe12fe2a2fbfb7ffc276d593eed88062ed1e2e92dad9b69b6efe12fe2afbfbfb7ffc54db7ec7d7ebddabd9a4b36eafa5ceacf53503531e2628b6dfbe26dbf6b826fe2b169eb5e5839f1e7c7304db7735efdad5fc55f7b67fb5dfdbff7fff8affbf89b6ed6af3be66dbf7ae69b6ed6bdacdb7ee09f7b234db77f157dff6bbfb7ffc54db7ec7d707dd879b6ee6bef76eefedffdf04fb8b57fb22da29b6ed6bdfdbf1af8bec8b69b4c7eec2eba7c4d14db7ef8)) (branch 46 (branch 45 0x9b6fdb9bccdb7edefd66dbb9af7ed6afe12fe2afbdb3f7fdffd6bff84ffe2bcca25b77f096cff71ff97b0ca51b7735b2fdc7bc654ed51b4a35fc35d91ff2e2c6c8f36ddfc55b3fd47ff2f614e9b6ef7eeddf51f609b6ff51f78b26a1514d8d21e6f68e61ff28b1e522dbbefffc0bfe5ee29b6fff8176094ab6fff8177547694d29d6f3ff2acdb31a59a79ea1d06ce724ea44ec89c919cdb31a59b3ff84db31a59a79b3fd366d2cd3cf51f5e6b36cc7a830ebab43919e66d98d2cd3cf50e81948367fb3ed2926cff67c58fb3f9499bee36ee6bdfb5abf84bf8abef7e57d86fb8e6bf8abef7e5d92e6dbb5abf84bf2bec8a3cdefdad5f6418bec7d2db89966f7ed6afe1304f5e66d6a540dbb66e66dbbdfb5ac5166fb3d8b37bf7d905f9526fe12ba4b68c61e2df63df8f37dc735fc25fc55f95f64d393e2534df71cd7d866e6eba5068c637dc37dc735fc266d7a3898df71cd7f09166fb8e6bec069cb463266f35b9b343066ac5bf84b5acd37dc6ddcd7bf7f157defb35ae491d66fb8e6bdf9c8dbc4df71cd7bfe61d7ff4631bee1bee39af7efe2baeaf1c4c518fb8f7efe2b99bee36ee698babce8c637dc4ebdab7bf7f09d5326fb8dbb9af7ed6afbc3e3c4db77bf6b536b50cdf71efdad57ccdf71efdad5fc55f7edc33befaf89c38137dc6ddcd6b57f097f157e5e26dbb5abf2f336b53da6fb8dbbf84bf8a8faed7bb54c5a 0x42ea8dc4c66fb86fb8937dc735efdad5fc25fc55f94a5dcd7e583eea9ba6fca81f71cd7bf7e539148546fb8e6bdfb5abf28b83162c5e334df71efc599b5ad335a4fe1215440adf75f0567d2a99faea9be3fc52bf7cd3ee950cfe3371e89baf5fa99aebf8fd4ae870a5533ea9be3fff8a6bf75d7f1faf8378fd2a99f54df1f8b9f1f7c7dc19954156d2a04fc2c75c5f7eeb50cfab84e3c1175bc13f37bcd754d67835f0767f0b26a8e23def075a03dd5c2774d06baf9feab617cf98fe56e3f6bde0f5f35ed171755e074a813835f0567f004415ea5d3420f5e878d5959ee9a183ec1aeacfdfc001aebe7f5f03e74e133cfb8baeb72cbaf2e7fac1aaee77a65cfea9ace0c1abfcfe950cfd79d6f99e0d5b67e0c51f9ed0561ba85c5dbcfdc57f131fad3578cfebd19fa43e293e3cfdbbb8eb069973faf467e1c18bb75fbade78fed0f6fbaf846cf46da1fb8a183eea473f06acf3f74dd61fb0c1f66e9ad8dfc1774c3ee4c99827ea6b6547b0c16c6aac456e2acdb1aaa155c95c3d7765456a2b930d4ecbdba6c2c70f5fd98e9ad950182d8d5588adc559b635542ab92b87aeeca8ad457261a9d97b74d858e1ebfb3e5340aaa11599aab555c95c353b2a2b115c9858dd97b74d87af0d46a9a3f61e551db63da7efdf609f798f04fb3ec79ed0dd356944d770d347fa9a1e618150559956815cab1ccaca4b2a2d9755728016fdf60b) (branch 47 0xb655bd596ec8b81965c5b670de155d55081558216695c3d50d73a91588b14c3d786d9f5770b1c36586ada618150559956815cab1ccaca4b2a2d96605bf7d82ed956f565bb22e0659716d9885e155d5508155826cd2b10ea10ae7522b1162910eb885b3eaec418c42ca215055079aab155a95beba2b515c9765ee1aa1eb95666aad11375577563e6911e90acf1d5dbb2a2b845dc458f56493c59beaef49787af0d94135a2b515c9765ee1ebe18c3823cfdfaa80555a8aecd562ab24ae1b2bb345722c930f5dd9f6d8e1ea86cbec135a2a115a97d7ee163f7ec79edd9500aab515d9aac556495c3657668ae459261ebbb3edb1c3d50d94135a2a115a97d7ee163e5502d23cd609fb5815a7eabb6588fcd67da2c845dc45b756e93c59716cecaef1de92f0d98f0e0fb815c79aac844dd56dd5bf9a447a42b3c5b76ef08b61177116fd5c24f15cedbbd25e1b386f1ef9c13cd564ab64adde116c8b74bb6ee1b386f1ecf35592ad92b77845b22dd2edbb86ce1bc7b3cd564ab64adde116c8b74bb6ee1b386f07e66937d733f7cf6faaddbcc7eab28262fd5b71f56fc2e39f0bce6002f63f376ce454094152b77e80a80e97e5edde1db36586461bff663ada68eb7e79e6ed956eabc4adb2a2f10092e47b77886da165f67c785b73cd56eabc4adb2a2f10092e47b77886da165da79aad956e95bb645ba2f12d97b86f10db2cfbf33e33 0x665b71e6ab73f6795e76d94fbd25c79fbf7d9f7ef8983dbb65a516fdc36c3fdf1c7a26d7b8fd029c13f6b45ba2f12d97b86db69e6ab755e256d951788049723dc36d0b2fb04f9ad16e8bc4b65ee1b6da79aadd57895b6545e20125c8f70db42cbecf355b889baaf3a05e6911e90acf123db6544288bb88bce8124f122d97bd25e1b686430fa20cd3f79e6a8555ba56ed916e8bc4b65ee190c36dec7d78791733cd50aab74addb22dd17896cbdc32186dbdfb9a7b45e6a8555ba56ed916e8bc4b65ee190c36c3eaf74e1733cd50aab74addb22dd17896cbdc32186db942ecb7f734f6e6abc5024adc8a01202a5dff70b2c3233526bda7dfbe3ce0f99fbf7efd99fbf7e67b769ed1e67ee0ecbccc78fe63e68bcc13e23f68f83c420504fdf117e82f1e6283f011cf3f4271e59833de6efdf69431437b5bbf74640d193a40e73a4b9d3e276efdf95cea1ed4346f663c5f20bb6607e79bf2a83a84f6b73a409197e818efd2efdf6bb77f0f9619d6a0bb4c5e6a0ea1295b9d204a0625f6bb87cb0ceb99f1cd41d4252b73a40940c4bed770f9619d24c59fa0f9f7a4bbf29bf28a0e9edf97d9f1cf907db304e6e74a12a1895bed206206a5d1bb7e586750f6b69f1e3c735075094adce90250312fb5dc3e586743ebcf545ea0fc769f012285e3cbef13af41f39bef8f7a4bbf29cd16fcafcab4ed407ee1f2cdf7c7167ef5073e7c7350)))) (branch 56 (branch 52 (branch 50 (branch 49 0x950c4adf690310352e8ddc33a87b5c79ea1273669f1e7a865321fbdc367ae09fbf545c736c8aa250d4add190350392f89dc2c90d1bd98fcd544a1a95ba3206a0725f13b85921a36d3cd544a1a95ba3206a0725f13b85921a3733cd544a1a95ba3206a0725f13b85921a37b35a2890352e8ddc2c934fdafbf70789e6aa250d4add190350392f89dc2c90d1a6d317917be7b7358b02860511fa1bc7d0eab3a1391e03fdec223f31eb7c421c82aef297467797d2f79c322ef30f13d9f3723b068fd79e63d643903dd192e8cef3dc322e8d0f139ed359f681a22ee207743d278bcbe277a4bc34631f9acfb40d11771109d0e49e388fb9de92f0d18d67dfb5e247d420434c7b91cd43943d2b77940f4154be97b86461e24379d67cf350e50f4adde503d0552fa5ec43882179da7c7350e50f4adde503d0552fa5ec438821791e7c7350e50f4adde503d0552fa5ee1e24379d74ac11f3da10eda7c07e6a2aa2e95bf04174184ba4edde61e961f059f7e669e3cf1c4e3cf1c4db3798f9b3609fa1ce4780fcd45545d2b7e082e83097c4749dc322ef30f4b0f87b3723b0766a1ea2a95be9505505d2fc3b8645f121bcc3d2e3b9ef8eb826e4445239aa114392b7c440e40f4bbcf70c8d76bb161ee43c4f66e4445239aa114392b7c440e40f4bbcf70c8d76bb161ee43c40ea9c7e9b078fbe7ee08f3723c2133558286256fb481881c97c4 0xee1917dc869d0f6a6942391e1619a86287256f8881c81e9779ee19174e87b50f13d8faee68919a6e472845e6ab050c4adf690310392f89dc322fb90d3a1ed7b9a79aa1156095ba722c10312fb5dc3dc869d0c89fbdb9b64f28431f35fa39edf737851737e8766e45b11b919a7afdf1722934bb3d704f9bf4362e7ecf9bf4362e667ed3ef9b9104dfa1d9b91f704f9edf63f8fb9bef683ee08f9beac200ce798b0f1679cdd61822c7834cbe6dd9b91e5783f8f11e43b90f9bb76bf43ee0456617e6fd1cf3079e7b768f1f36018dab1f366ebd8647f19bc0d7383b601be7af91ce3b768fd7375f1db37591dee0f3e7b5f714793c79ee3edbc441b4e021e7efd22cf5848f24a22b824c0a93e2d1984a0152911ebbb93f01ba57e476b014129c9500ad4b065a71f9115c49a4fd216e3f6bafc72800bbbec174affaa5d5fabb2178cfd63fb9bf2436a87f8a4f5f810294885a46ae5267e486d10fee1ff3fc69721125d2c3f987fafc9dc3590dae1b53b4ea42701140479a92a930d5ca4eed3a5c84c97e4758ed3dc36876ae735334e022cd48d4946ae526768d2e4254bf23b4770d63b4ace0f70608488f9c047312c1cdda149949c6ae52876ad2e4274bac76876aee1b4bb5e297521ad208f59e6a46a4a3572933b4697212a5da3b86b1da66acfdc1ee09f7a4bc1820233d495499da34b90952ed1dbb4e3c8125af487cfbd25d6704) (branch 51 0xdf91d6770d2c368d66fc9dc34b9866eb3b86d19827060bf241ee0fbe7079cdf7cf685487310e67da91089ba91f4963b5c3572931e2d1773acd2e423e92a4f14b8b43a5759de92f0f91da759e6a42226ea45d238ed70d5ca4a78acbb9f934b908ba4693c563f277a4bc34aed07de92e0213f48a0a919e3c9773f26972117495278b43f277a4bbac09155bc3e7de92eb37e974bde92f0f903374bde92f0f93304dfa7bd25f652067ea9b35215221ab948df934b90892edefc9dc34aeb0a9b33ed48444dd48ba471dae1ab9494f159773f2697211748d278ac7e4ef4978695da359e6a42a44357291bf269721125f93b8695d6733ef497586737b3ef497d619f7a4bec4209fbf7011291bf269721125f93b7598f49fbf70735221137523e92c76b86ae5263c5a2ee759a5c847d2549e2d0eb3bd25e1f23b4848aabd8e7de92fac1355d697211a5d676ebd67df39a0ed374bde92f0f9359f7a4bac337e9ef55245381743777b04721c4b66a44a46357292ba5759a5c846975ee95d6770f91da31741f13c605d66b839aaf85e2bfbd25dd7b9e3e63dd7a90a713c2e1afd2e16945d767dba53e63dcf3af8bb4e05d7abe0548508b35235251ab949a1f23b469721125d7b9e8695f93b86b1da567efb83076acfb9b14fd5d41db9aaf94846ae52274ba5c842975ee97b8679f931741f1288ba3157d9e27b69f6b3166ebf98ff7062acf9 0xc1ecfbd25e09ed17ee0cd83161960aea29c0be1bbb95fc0430d77bd971373728e95d72912918d5ca4ae51d669722fd2e79d7394edd2c3e4768c5d02e3c7ae1bb69c0bee57f9b9e728abe55f8d5ca00e534b917e9729dc33cfd7ccf355f2afc6ae500729a5c8bf4b94ee19e7eb55f1cdf57fdb94ccfb373c2af93ed7a5ddb9e55f1fbe7b605ffb1403129db947eb3f7de92e3cfbccf9c0bfedca6b373c2afd7a5c982b867a49e400ef3edca1fbc574d16e79faf1e9d97114fd5f40bfcdca2802908d5ca44e79d2e9722f92e7bb7290fadf90e05f4d817f3733c4f6253b73ce5157c226eabfe80476b86ae5213c7aeee729a5c8bfe8024f1eb729de92f0cf3a53f702fb55fea002f3cd799e3d7dbf5a90889ba91748e3b5c3572929e2b2ee7e4d2e422e91a4f158fc9de92ee79fae1a576855f1eb8003b7eb3ef497ccf5f69373c2f13cbaf6f07ab8fdaa2ebe367ed679aaf844dd403a431dae1ab9488f14b773f5e972007485278a57ebef4978679f93dc59bce0f89f9b5d279145383060f7a4b9f7a4b9f7a4b8bdbafde7062811114f95f557d18fd00834d883d405445cf41e6e7f4b917c973dd9bf5b6cc5d07c7bd0dc7ea2b6aaf8f1ef5dcfded2e4457401278f5bf7bbd25dcf1bafd6a8a392baee86bb4b917dd0049e3d6e7bbd25dfbc88a3e6ebc7f57dcf3c4f1f35f67d9baf5999bf7b15fb6298755e1a0f35452af86ae)) (branch 54 (branch 53 0x500821b9ed2e45f25cf77061f79fac79fbca2a0879bafcd57c226eab9e80476b86ae501392bb1ebbba1ae6df4b9171d5ca4f0ddd777a4bbf7a19e73e88a3f6ebe05c678ae59baf8219baf3f6fdef63ebbbfd714fbd25c28aae4fdee0f8e359bafcaa7bd25df74fbd25cfbd25e254acc5c1f6fd2ebdf49dc3ed0fbc707dbf4c1ef497d67edd7f70fb079fb8219fb7e97d2770fbc3cfb0738209c17e975f07b1e7dbaf83cf6fb9bb4df49de92f0fbcb0cdd7f704fb04fbd25d66fd2fa4ef4973ef4971e09f6b9a6fd2ebfb87d813ecf6cd3ec359fbf6ebdf49dc3ef1f7a4bebf7076acfdf7acfbd63d67efbd67dcd59f7a4b866fa4ef49787de04dd7f7a4bc48af7cf6b96db047c183b66c18eaeda3f9eb831d5dcf6f9ed838baaeac7bda1c1ab8adb43cfdf3f707745b9ae5b655cd38171eae6ae437abe05d7280200e3d7904d24a880d5ca230cfb9ba5c802eb92eba1f5b9fedd736ee79f1b6c8a7ec302e045272b902f940045710192790104524021df60b9aa2153d76411193d89b95f43c7a49504109f1ab94061f5c2d8f8f4b900130b7866bf5f70d739e73f8b81355c69722e52dbf6eb967d9f7a4bfb3817102e605f40000bae501404c8869254446ae520878db66972022619f7c7dbae6ddcf3f5b9ae591707d5c9e1b86b3599f3e7ef9baee7cfd5c73381734df874302f84527200001504115c44249f411114901077d 0x82dbc172ca4153f76421193f896c80c2d9a49511109a35728843c70d2b6cd2e4044c3eb8659f1f6dbc18679cfb9bcae669fb0557c801901d24a820d5ca210fadf1e972002619e7ebedcfb9a8be314033c7acc5acdcf4df33f75740cfdc5c571d30607b2e359f0be8003dfa03e8241c8839fd24a888d5ca40db34b90452fd6db3b73cfd6e7df1b9ae5b1cc13897d10002a02809910d24a888d5ca410f1b6cd2e4044c33ef8fb73cfd6e6b968a795f69254006ae5017ebd2e4004bf5f6e79cfaaf8e08bee09fbf7dc107ccfdf373c99a09f3e7078c5d67eafaa4c0f201a495011ab9411cfe97200a5cf7b73fdbf5be359fbef8f1d6b3f7deb55f18bf3ef49707ccc173c0c1f71795f6a007ef203a495041ab9441f1e9720225f1f6e7dcdaba9be67ef8f1d6b3f752607dc13ecfbd25e69f7a4bacf3a9303501da71c93bd60f89330271c71f910b92288f1d7cf9e26f757416a4c15f1b9adb20043f12621086ec88c5eea4c15b645e6188ebb9c538e49debee193d827dea2271c93bd78c5e3d9f7a4b867e24f1c90775260ae5b15d86ce67308fa41db6c72dec33ef3da7008c5e2786cef497d704f8f79c5da71c93bd7df1f7d9f7a4b9f7a4bed0ce39277af7b4fbd25f5ed3f126211e79fbedb6453864f619e4462f3f3f3ef4976d9ccf223db6cf7c769f7cf6edccfdc5efa23db6cf7cf59f619f7a5d04fb0cfbf7cf3d2e07df38) (branch 55 0x31761142038e5dbd7c5d15cff485cfd5d05ecf14b89f3ecfc5dcfb5d5b8fd0cface3976f5f17449173e78b7493fef99e75c3e447ce19f812293f174573eba96e27c4ff359f6ba9876702938bca49271cbb7ac575ddf667d9fb8bdebf705671cbb7ac53f7ef54a9c542016bec242938a291678f2453ed662eae64e26014a9f8b9cf8a449e7efb7e4e7ad3166a62f14eb9a8447e2e5c53ef5d2e04602349f8bba4b9e2d0bf78b72cfc5def1300ebd41fab93aa95f671cbb7ac575dcaf7b86b9fab16e0cf9f7eaf716ef7052baa383e19ff7cd79c33fc89a4e2b987b9abab27be219f35a2776253e66eb9cfb6ce7ee0f337cbe1374a6eb3da4df2e7db61aeba01edb0fccd34cd059fb83ee0f28cf7062f9ed8bb62c1e35757a04971db162c5cf6cdd7ee0c55ed8b8e1dc59efc721d67011fbf49a0d5c860138baba07cf251a495291ab94a9fe34b90a52ed2ff1dbac76976a82ed6ff30119c44d113d5a50711402a5285592bd24a960d5ca5b0fe5fef4b90a92ed4ed70fe1fe7b76976a8aed6ff4ff914ebd8b20a93213e4a3492a52357295436a7f8d2e4274c36976aef4f676b7f9f6701345809e2c051160298b92ad24a958d5ca58ff5a5c856976b7f87faedda5da9fe5feebdb9eb159b11a931c117dc13ef89fbf7dedf3304583cebda4aed20a4f4f6d89a0f3f7071edb7c21fded3809e2c05116ad5c4356be21054a50ab257 0xa4952c1ab94b61fcbfde97215261fc3fcf6ed4ed67a7b3fd3fe73a4d788c1a4cfe56c4face0fa51929d24a950d5ca56ff3a5c854976b7f9edfe1febccc5e9edcfdc1e75c0f22f707ccd35740fdc1e3ceb83031d3c19c05116029f7a9541f706a4c0fd2b822f259062e9254b46ae52e7f97fcd2e42d4bfc3fe76ed6ff305fe9fedff714b04ea97ddc5ea515771555c2b17929d24a950d5ca56ff3a5c85497f9eebda0aed7a7b3fc3fd57b1fa29f1c94e9254a86ae52b7f9d2e42a4bfcf6ff0ff5c6afbcdd55e62e0e4a7b7f880a4fb8a7efdf752748de3f062f3ef69bbe155e9eddf7317076855f14fd29d8a84576a57529c2995fbfcbfd69254b06ae52d7f87fbd2e42c4bfdf6ff0ff2ff4e51ff31778b8fbd25e25facf253dbfc1f71526e505e251754c07f8bb6f84586a9631795ff7a4bb9483c4fbccc5f7ee0a4dd3059f6ba615b8bf707643867aa5a0fabf83929d24a950d5ca56ff3a5c85497f9edd31ca3fc3fd55d51e7ee0f3ae2f9106b3f50d5260752607afb7c53a9303ef497827d94377a4bf13f7de38bae09f7a4bc559f7526063a19671c93bd60f893e52def85fed0f14cf3f296b93e4a7bbbbbaba0b5260ae51d31fe209c496e38a667de7179c53e3dc53e3c7dfbecfbd25cfbd25c33f1273d92dec18781dba61f7a4bedcce0f1efa96edd30f6e9777b433e3de9745f7071ed025967e24f102ffc94f77777526))) (branch 60 (branch 58 (branch 57 0xae51fe0c0bfcfb72917682b897eb3f127dc3272535edc4fdd4982bfc067e24fbecfb0d67d86b38e49debef8f3ee29fbf7dfb8b8a55867c14ed061e077a4bbfc7bdb9e971f9ec52b38e49debaf52aefdbfcc53f7efb04fbd619f3ef9fb04c5f7ee0a150f38e5dbd7c5de24f8f6ee0be2f4adf143aba0bd9e3f58f680acfc5dadd33a58e9957414f1fbf1276d5cc58a7e2ef127c7b3be728bf176df08eda71cbb7af8bbc7b06f81df67ec2bf3f1edc5609f8bb8fa599e3f789404fc5de24be02f1c0e27ec3aa287f69c72edebe2ef1edaf89fba93e45cea41f2287db1c51f04fc5ddf716a6740f0b3ec13f127b3dbe123b4fb3efd5aace3976f57c0ee1e07138e5dbd5f03b83b4159c72edebe24be077c4fbe2b3efc490c79f893e3dbbefb8a7e24f8f677defbf176df0923f1eddbe077ded3f1ec7cebc5f73cc79f893dedf093a927e5d4ecfdcc7479c72edebe2eaf615c3c5ee1e2ace3976f5f1770bbdb0fb3e298be3cf9f3da3fd838a2d487c94fc5c71cbb7af8b87ed3f171ed3f170f38e5dbd7c5cf8b0f171ed073a6669c23f7b73878be50a3ce0edf173e03e2bfce3da09ba63fcf893b7c254cdd2bfcede3160f3c7e4df011206e95f01fe4d75380fd666f809ae99f8e0fbda9062c5e3b6ab05f5ed31dbee2f3e7025bdd36f3a458b8bb8ede7b6aeaf475edb7dc5e7cf9fbf2a3e23eae2ceebb6b57e87ccc990ce39d1b 0xd4555fbf1d15740fdc5db95fe92540c6ae506733a5c80697cb99ec4774574414dca3f140ab38e746f5897fc7c744407c720da495121ab9451ce69720925ca399739d88ee8ae882bf136d8a7e3a2ba0b395fe92540c6ae506733a5c8069733dd74415ca3f157b681eaf63f57b7378f8a71ce8debc7c7470bfe7903d24a830d5ca24fc5a5c80c97e2ec4774574415ca399738eeda75740f2bfd24a818d5ca0ce674b900d2e67b728fc43fd5f9c73a37ae7b7207a495061ab9449f8b4b90192fc5d88ee8732e72ba39eb1c8f3aba07062e556b8317bd25df27b45be4555a7129dbe76e7079e78e81fe1fdfb43d1ec79c73a37a8aab817f16b9e1fcaaf492a06357283399d2e4034b99ec47743947cbf13f6db4adf158306957f95ff68357ea51d5619c73a37afb817f17207a495051ab9419dfe97202a5dff6e51ccbf14538e746f5f795fe92540c6ae505733a5c8069733db9477fb76f3cf6d22bc8bdc131be8d3a2bc703997e09c73db7af8f6f1d1ee2f0078939e7ed416af856e674b90192e65f8bbae882bbfc7a209c73db7af8f6ab857903d24a828d5ca0ceff4b90152effb732fc55d07ea6415ed3ca8b492a06357282b99d2e4034b99edb23bf35511f8e8db9e40fcc20b07b732efe29f7c4fbccfbe27d9f7c73edb2281a717e70b269727a0a80d9e2ffb7327b436c8fc5128813f1ede3a0207524569cd416af856e674b9) (branch 59 0x15e977ddd74415ccbbf5579f8e8f3cf207e61051fdb9977fc72067da029e6ef820c3f6e78f162f9754407acdcc9e66ef9dff8920acfc74763cfb1fe1d01e3b4f29fd24aabc6ae50377da5c8af4bbeedd11cc9853eb34f7ec7ad3957e289d9bbea9303993eb383c4382157f30fd03c82d740afbf20dd837776ef9dfbf140af3f3afd721579973b3ef4978a7c7b8a7efb3ef497da706bd85707bf609f78be04f8d7b0afb04e0ed8653df7b4fb1f99c10c3eabfb77dccfde977619f62f69f7b4fde977619f7a5d176e3a2257acf88014506c3262ffb77efc5b4ebdb89fb04e164ec79f67905efb77eee0567d8e0cb30c217dbf38a7efb0dfb7b83305a4e3976f5f177893e3a3b744e893a254db755d05ece37db1398a2413f1d15c7c7ddc5a60681ea94d54a714fc5dedd13b771f8bbb3ef69c72edebe2ef126bd857d827e24f8e8edd12194ef1e8da70ca77571f974d1f8fba9df44c34431d130f43a22cf0d49446d4344c74448949f8bbc49f1d0d91df76efaae82f678be04fc49f1d0d91df42c9dd5dd9cbaeb7671bbf59bbbc491fe354fd8747a4fc7403df667dc53ecf982b37ec0a4fc7473f6904fc7476e53b5998be63a51271cbb7af8bbc74189e83f177b8a1d49ef85d677c3f6db51e450f47946cd3da3c7f8bbc49f1ece51d11f9e3a229f8f66c8ef9b5e248ff0887ec3ccfc5de3d9fa1cedfb6da5d78a862c10578f33 0xf17394444fb3f125fa20d7bff940cd3f127c7b3a2453f1ecefbc491fe1187e3daa49f935313f73991e7efd8ff08fdb5b6d57c2e0c53bf63bf6f75d1318a77ed1789c773f0138ee52f776c9bf7062f9c51bba0d2979c38c18eba228facbb55d5e83ee931f8116b0b31d7445e75d1581fec1c7a26eea07f09766fd2eb9d2eaa204e39edbd5d17c7478a2e6aa4d2e452a6b84fee3bae882bf4c0a438e7b6f5745ca97492aaf1ab9564efb4b915e977ddb876714dd172a5d24aabc6ae5593bed2e457a5df76e1d9d74681eae83f574735f8a2c538e7b6f5745f1d1952e92555e3572ac9df69722bd35c27f77ddd74415c3b3c5ceeaf63f6d38e7b6f5ca97492aaf1ab9564efb4b915e9ae13fbbeedc3b3f7c567d9f7a4bed3ca97492aaf1ab9564efb4b915e977ddb8767524fc3fde3d2b3ec79f3ca93492aa51ab955ee34b914a971dbf4bbe7edc4f2a4d24aa946ae557b8d2e452a5c76fd2efb99e549a495528d5caaf71a5c8a54b8edfa5df4d359a7aa4452e78f4f66e8a3f3718a2ed04e39edbd5549a5c8a54fb71dbf4c538e7b6f5ca93492aa51ab955ee34b914a9f6e3b7e977d8b967dcd1e09c73db7aaa934b914a971dbf4cd9be128fa3c7ba1a2fb9a71cf6deb9e549a495528d5caa771a5c8a54b8edfa5fb9f472a43ca97492aa71ab955efdda5c8a74bf776e1df6d3ca97492aa71ab955efdda5c8a74bf776e1df7e48)) (branch 62 (branch 61 0xfaf8778cd5da24f4e88355bf95576a6a9b5e9e99ff478e831bf6d3dabb7032a4f1459bac5ed13450530d15669ab771f0b178641f8f69b1b45aa28ad3d8a91c320fc7b4d4f671b45c5b8f5c18b364e89b27446f45740afbd523e675452f78bbc49f1d0fd38f499d5154b1bd09a673f1d5154b1bd153be858de8c5160f99d5154b5d1037e9c7a534cfd9d1bd114dfa637a229d5154afd31bd137c6d9f478f69a754552f8e87e98de87d1eeae2a0faf8878ce3dbcf4f6ae881d30253ba3dfc55c8baf7c07e8297ae82f398f8a2d7b40e37daa9929dd32fbdb13e91ca3645440275ec5e7ede28bafbd27675eca57edde92fb4dfb77ecfbd25c373137ede28bde92fa4ee69d7b297c517bd2778e8e27efbcc13f145e3b7bd25f49ded9a7d9f8a2f7a4b823cebd94be28b5c329ef49df13af652d70ca7b9a7d9f7a4b826fdbc5175f7a4bc53ef497ae194d33653ba0bf7df75cfbe2ba23e9150c7524bce62e76fd11b76d3a92a5aba071b71e63cea4a96ae81c6dc66e7754903af7a53ba21f636c7f97e6fd354e94ee8e761f71da1c85e3b73677c5f50902179e50d19a28b8cf40b8cf40324ef6f9860c93b7efeb16716adba2f7bf7e2efa4ff84d31f45ef925478389dc67db7c92bd9b98b9dbf7f1efef9254e31e2eeb73139b1ce8dc5af7b9dbf7cf5c5dfbc37d117587be497731df24aef9254e6efd7ca1a6eb179efda3cdcec5f1 0x8bb77c92bac7be8df24ac9311f177ef92575f3e3b76f1da2f7c93b37eff1cf6c9278f30e2cdec317cc38eff6df24a9c63c5d821ef93c249324ee4f449d26be3cf79e6b073e7be493ba1a495924c9ed27a37c92b27b49d3925ddd1cf7f6e884b884ec4262214510e810f610b846237d489494a9338b3434820ed8b37987404a6c2451035f1a393b9e8424510018a2007cd39f1ca5f8f39b157127047c993d454729f168a1e2240a8b551af3cfaa402970c9b47ebf3a28e153f3dbafb1551881f368a18153b478747cf6555863da3c7cdd69e344fc557f60e3a7c2ca8e4ed7357895cc5598f9a0e56f8ef9bac58bc40f9a0af16daf1440f3c776818c963959bb1e2c4e4cb71d71a02ae8afc7f4068bf580f9902c82105882f15f45fbc880fda4468e7dcf3c48d17ed8487e789fa3a37bc366a238b6849850f3d0b2866e45f40518a94546daaeef80765fd4ff3d101ce34db98bd8853b118f12088e92536f3567be284970d9084ab3af3e94db3ca492925b21592cc589ec5362d2bcd687dd361ba46cb28bf642e6d7e7936851eba3a74fb11a3587a1b64acb03abfe4dc52202c21edd00ec92b14b71e7ae8508789fa3a664f30f13f42761325d56179563ed0f1627b1279d9368f9ba177236493885f8fe075fbe4d3a13a736114b0f1627b0742df630d0e988a6547488902678708d3bd624e9a0bcfa6a0361e3e2c8e5238f4c94de) (branch 63 0x6c69af1368f1b1723a893a6d23b48e424d8cdffe73530a9cb84c255fe676864dcc79e1c3a622fc9c139a39f473a9bdf787809cd565c31ff84d4eebf8cc3c5b2f42ca196a79a04f70e798e694e1cf5318a1f19ae8bf0e7f344822268d0580c3a06eb7416024c3f2467e647893fe4d47860e618798ec0d3873d495b23f58a4832b30e9aea514542843a3a643aa54f61d812bfc38d94274124387193400e1f210918fd091e2c91e498e1d75a449a01d1d333d6c95b23c49ff1ccb43b09b0cad12758204391d7b536d61893ac1c8ea241cd9b8ce04caa686a9e6e9a8853833343a753309ae68185a7eba61c610b0d8d0c8e28c1568168b560463f074e69e041164d339349648f24ff1a20df7834f1e29a00d1d2b3e824d049a491c6660dd81bb10fef401ad19d83efc58ab1c5e249aec78b1fff3d14e00b29dc3d4f378097d3f323c9c55f8683c828cb1561795fa0d0c7284f257aebbfb22c460c6390c7917523cd4a055a45c6a74ec0dd887fadcb4171a6b763c58fff3ee0de67325b4fa1e8409743df54b4a110a4231cb1fc84098bb037621ac6eba0a4633be34efc58ab1c5f25606ec78b1ff3fd6fdf9b84e642eb8c354ee2600242e4a4753e1aad088867f71e709901af0e6aa7be6e3c77d4a7b561d64e3459d7e4355fa1362b2100bf7606ec42e70c8f7e1d7b05d8f163ee9fd07f44e5157f55e1aa760f571dd91755481aa7c 0xf0ce3c4a6409d8f163f68fbffefff4bfef9c549c2db0bd43a5867f417f6cfbc7f49ffe7eb3f5eec4e224e1ae867219b0ff93fb6ffffee3ffdffcff28ec592a4cc6fb3959d59c527265b8eb8d0157457e3fa0343eac07cc82641485ec218afa177e4447ed31c4b3cf1c742bf6141f9e27e8e8def139a8962da126173cf42ca19b918d01486a5151b410765fd4ff3d101ce34db98bd88d3b120f12088eebc39ab3de3e68497139084ab3a9bd29b679492524b642b259fb3a9c5a54d5a1f75386e9272ca1679109b5f9e50a147ae8e9d3ec468d61e86d92b6c0ebcf94314a817087b7403b24ad52dc4dd742843c4fd1d3324d0f13f42761325c761fece49b64dd742ee49c91b50bf1fc0ebf7ca074274e6c212cfd9cdd0d965a1d301747488902638ffc69deb1274c85e6033ef0e11a0fdcd26ebe9aa9b4d8d35e1b28f1b17239093a6723ac8e024d8c5d9ce6ab2a6db84c295fe676864d89b8f3c7ffa602fc9c1cc7239d4defbc3c04e6ab6e18b384d4eebf8cc3c5b2f42ca196a79a04f70e398e655ffe7a9a86064f9742cc73f9a24111c458180a624861e2111435356874f0b4a7d54793ee219e1cf0c5934af4a435d4a3b032a40e9db940126e3ec91f9581195b873d7528a2a1421d1d321d5627b0ea095fe1d2ca13a0923c3a48e60e1f210920fd091e2c91e49ae1cb5a449a01d1d333e824d048f12598e67a1d858219a01)))))) (branch 96 (branch 80 (branch 72 (branch 68 (branch 66 (branch 65 0x275830439343dab05ac31275849342241d826e538133a6c0d53cdd3511a7466684c75c75f1030b4fd74c3942161b1a291c9183a735a2d58718fc1d38a781045e4cb8f3393484fe4d248f2588c68c37de0d3c78a6803474acfa6934d26924729984abe0943fbd00466983ef88926d4ac53ffe7a39c02aa9dc3d4f3780abeb4ec8f2595e61a0f2175444857e8354fa1e84f29fd75dfd916215d3b07863c8bae3e6a504ad22e352faee84a1feb70d05c69ae98e29ffe7dd1ffa732a8aff87a102a987beab29422148e9883d863840a86bdc1286b5e874154e33be34ed31a49ee0ea229f9bfd07f4ed8a732a1abf0d57ec4c052d7a694aa4a9f0d56884433bb86284ca9ea939aa9ef9b8f1df529ed58d0c908a9afc86aa8826c7a61009fae984a171878fba7e11760d32453ee7fd37ff4e88a9faaf0d53a87aa2ec8a2aa50d53e0786462899d70229fb47dfffe7facff767153d0f842f50e961f7682ff39f78fe93ec7ff4fd91f027113d0d742db0b6437c9fdb7ecfee5f95fb17e88f8164c9e39cd93fc4305d115428a2c3166e8938a9fd05fd91d127113e9fb13a2583ce7280482a9f450e738aa2d05fd89b24e22853fa2362b0135ce227d2e8964e013e63d7388a14b62b399e738aa1d05b629c450a5b1587e67382474429f1258760935509f0a2e752dd800e739ca8f78ea4df9e6d91fa671545a0b7d36c9388a24b64b31c0a2 0xad34e72804e738aa2d05b649c45125b259434a73ccc19cde242a21258760902a331747276739b2928b3cca5df9b89c552e82dfa5c4e22977a5fa77b8b30c5455b59e7c67339c552682dfa67114897e9b28694e0900a43e398ea5e6fa7c29f6ce663d7388a87ee4b87ee6c7663a734a97953be9f1ce71551a0b6c7388a84bf7363b0a9f39c554755224d059e3bb63639c454755293c775b1d9acdf4e7339c554682db1ce22a12d8eca2ac7c73e3b7ccaa271f01b13e9bf4cca939c7d3b0d2d8b5551ce3e03f4d86f80fa60579be03627d333b2bb5b6b9591eeb38a3e2e2c4ab78b170c58ef89703f5f618b45d0feafc39805d74e001065b0417c85d572c03c860cef195d09e4435d8444117271ea24fbddb682e34d6fbddb39c9cc894204504428be27210230edb4148234ee4960df7bb675ce927323032babcc4c00b52018db8a484c8a1e2da4f3421195d5344d8968400839fefb05db7db1cd501af3bb2080cf3c4fe6fbdd77fb5ff0fd2ce2acddb42dba0b76df9cfcb7e6bef9c459c37e976cebbfc7fa4fcfbefb0ace55b9cab8ae1caa28fe0047049c08290b943169944341366a234c44dd0984ba29e79af5f45fcc030480396b0e4bf8424325fa11924949564a8256b0735c94924e584483489160a74015c69474ac9fa92924bf98afa5812daf04f66a2f5f9472449a1d2e93c015d7e7a2867e7a2f27f0493169e3f602c) (branch 67 0x76ce7db68baa44b2f375c114ef410bddb39f7f90f1fbf3a9c4358ff5384adffb1fd0174a5e0a5fe4261e3f2993ff930263af425d832ba109936db08a3fde3c0148b5c9fdd45fa582e84a893417d2e171a6b3c7ef3d058d0bd0b1f84e645c96762344a6764204d3a6b42ac4429b137c7f7b91cacc784204bba67e38c538afe25a84ae74746e7424448f8f414e7a742e34e9dc8ef23c0678b6c57627f1c7872cdff3416342e1ad6e89d04bfe25ff2c76ceb9cffe71ff67322449316d89fc7182f8ec19fc01774ceb8d59e6a6a4e316d89fc71e1e7b05f1e6ff96556088639e272132464d31c678e393fa8724eb15d87a91d29c44d8748401974efc71f8fe64f16ba74473e37fc5f4f7c718c74e9f48f609e2db13f8e3c7f30f4b6e494b7476ce7fff9fb6b715142558b6c4fe38f1fcc3e4a65c6bfb764332778b6c4fe38f0fab9dc647119fdc36e678ae91c247691e6c75dffffdd7ef138ab8e9778e3a73100921a586b341678b6c4fc92d27ee47791eb1fdb1db39ffd27fc3ee9f7275d388b8d2c42d8ff880878b6c4fc9e78fe495b27e715ced9cffeffffafce7db5d759c2dcf75c4bdc165c59b3800b088f912c8a421d882e2d463520d05c69adcb4e64821024222148f12d0812477fa0a551a74ae4fc86eb9dfbad9cc9254e098024a54329715b099213c5fc9384b31fa93f202b8693bec177fff07fa517a9cbb20c0c9cc78 0x67f6dfd67ff738a24efe1a5d05bbffcb7ff3fa4739388250b625d73bfff9feb7fe0e72cd6739bae339c505d05bbf9c4054891d73bfb16624b26e7406448b39cdf61d9acec124e4cb83941650be0443cc15c505b628920a627339c51777fa0b77efcfedafc27102d2efdb67e71f9d92cc39cc82802d446108949e682908017efb05f828bd79dd9060679e3c33fb6ce285c339a0bfb67e91f9ce205a7f7fff07e760f39728282a168239ce289682ddffdb1ce4e202a7fe6efec9cc829f10e5869b0e2869b3cce5d92e2f99ef97429ddf9efde42e87f9efb25118bbf51239452217df28c451c8379832f37e138a42e93416e91cb3a59c4204b6d748e5ac9bc62ef96453718dc801521423ce71491d2396d05ba472dfac75b388469748e5bf4aeb2c3c57514f9a728c4b948739c523d05ba5759388469748e95d65914f718dc8739c523d05bac9c4234ba474aeb2ca1a5399183960cb4a6c394852e96ce269b090a6ce27be6ef4d848d360b3df2ecdf39e67bc196764b9b4d8785113f396e905efb26e7bcc7d98a4a2adbf1c7e672e58fa14ee91b61cba14f67131e72db66672f7d0a7b0db6592e2e25878480f72488a87e2d85ca571472c9c97c16c598ba5cb4e6eb5fe5ff271493416ff4ff6eb6710912ff2ff4ff6ffaeb6ce3afe2f7efd6b8abc4e514bccf8cbb092459bbf7a6ce27377ef4d9559ad8e29d82cf8cbb25c53e331)) (branch 70 (branch 69 0x18b97bc429379efc71d92e2efe23f25471716132e52b8ae5839a85878fd63f699b64b257bf8ee589b2692de29b37cc5c716284c3f7e97ffb259a6c34d92cd366b1676085feb3f372c0fdb25c54d92c82a6c1619cbb0ecde130262996e5a5a6c8a7bf7a6c167be5f9cbb0ec1f34e5efb259d939e66996e593429c996b4d0a7b099d0ff3df17582764b8bbf1fb8bc47a961ef9672e2b9c72cff22e5cb97671ce6ebd7bcec269bf7efb0ec964d5cb598fc93688dc7b96fd25819cb96e73f592ece39cb073c52509d7f9a2772fcf8ee318e3f33df2e8853ae738e59fe5fee504372cff6734f7d13472cff364b372c0923df40cac4eb16e7359efa268eb9feec3167b9c503275d4eff1b61b96cc9c6fa268eb9cb592ce819586eb9fedfeec94e623adfbc7d19b627f8f1debc4ff1dfc78eb066c5df100acdd26fd860f73b9b14f27929eefe7bf8ebe3bf0f5c1f6e7f370fd9a459860e79cd48bd73993f840b00221581c3f4205826f9a0ac1c69dc9a20dbd37c6faf433996080c1ab0831f063fe343099600f0f92689185c68e100c337c58cd1f60b7a6f8df5e95586ad15d918719a2c69736f4df7fa0fe92714edbe42ffa0b6f9f7efe8ffa66f53887696f8df7fa1fe95bd598b31b353b394f77f1dcfa583c9ff1cdbf4e29fb7dd05b7d6fd3887e96f8df5bf592e9b5af34f7ca29bf39c53dd05b6d6f93887a96dadf2c8a7b8a6e7b 0x9ce29f682dbece21f25b6b7c6fb62cec9cc8a1f3e32d29b09ecd077a6c27d366a6c167be5d939e67bc1de766f97154fcfcf7cb6da2f7d937317bf0db455b7cbe3e67bf7d0a76dadf8dbf1d0ff6fd99efdf429ec36fd66f97c65f10b0072b03c30421e1b8bcdc780b9bb8bc59983df2c56113330bbd186cde85e89e9271587d05bd03f07a69c46052f42fc1e89e91e82c3dc5cf7607760b33c6831a1b1e81e8671581eb0424d059e3c31a1b1f83d04e2303a5849e340f41661ea8a5eb3dfbb039ce2b05a0b7a19c46092f40f436453ce71581d05bd04e230297a0b28692ce72c124e658139b365d9cce6efde9b0b049b0b07366cd4d9ccd361a6c167365d9c4f7efb37cb8a72b0b8f0de628bf9efdfbcf7cbe366ec3f18bc66cbcc0c41ef9989cfce662a70f562f9eac645cd6f55388c5a5ea1ea5eadeaac3dfbb13178e6f5138ac4f58a12682cf1a9b1ea271189d2c24f1a87a8b30ff451cd5893b3cb147366f37a839714b17378eb2c64de7adea32c49ef3e3378bd3cd975a58f183c7fa33483616137efde6f4fbf78b4d92cb0dbe66377a5eb2cd672c0c6fdfa5a5eb2c9669b229a6cc581619cbb013b3784fcb1b52cc7e2f4fc5367137a79a9b0c13df2ec167be6cbb0ec3b26eb2c76f9ce32ec96764b2c7efdf606764e799cddef4e0d0a737a7d60d0a7b0b213414d0ff3b376462f15648f7f197e7be69bd837f7a77a8f2) (branch 71 0xc8efd7bec967bdea37d8760b3dfbecc6a3564cf8b7ffb6d942843ce8fb3106da3a67ccfeda19f9f17a7ff879d87fd25986d04f7d076df61efb284ee6f500172c28ba7f618b6ffbe5d98d01efa277bb03e72f8cb0fccf7d10a6f4dfde9dea1ec4b2944d1bd3d8d9acf7d1347a77b1b229b7f7a7317559d22dfc13dede9bfbd41cdcc91d1346fef4f64b3a06561bd89bd8d9bb2bc32d2e6c597165f18d38f397c634d7179cdd7332e59895990e266bacdeece45e3145e3732b35c71bb899da9490559e60690785fefdb9e7d878de6ccf62cc3179a33e0bdc3deab3233783250b40b9f7126e337bb7bc728f7b38ace394d05bdcbde394fefdeee7119a4bde3947bdfee1ee6c2cccacd1cace71dbc76cacf6d30b40f773996861a40345d68fcd5a42d2e3779d9085a691028d396a31bb91070806a7ad565ab5ab594834777222fad6488a03567844adeeda09297bb683688568e1b319bba40dd91a92d56116b9d055fee0719bb1881c20b33c6ee443d8f77f434e297f5a2f1bf124285d059e3738dde37b2212444e10363dcbddbdefd07f443ff4e217e961278dde37f84563fcf77f407d04ffd6725e72b355b936873996780d02b43085a2937e8d1c201a4efb05a0d5a4adfdd91a519bfc20f3fa0a715a08503a0b7b91ff407d08f7f388cd27fbdfa0dee6cdfb4b35bf7eecf02ad023439ce2b44f7ba0b7bdfa01a06711a14bdeff 0x7ed016659e30f7a76a6caad150b3de1efb092592eb5db26df15b39e67bf6d1a488cecdf176a921cbdef7a2f6efb31bdcf6e1d68e7adfe4d8e86d6f7bd75b4e22acc9951d5961bad75b66ec7c51e3b405a18a71345ce568e892ef055a418814694620736819c569b416d02d05f42342ce23469681fa0da0ace1a2395a3a417b0cad1d20b994156911a5ce715a6d05b416ffa11a16711a34fd06d056732d182ad2234b9ce2b4da0bfa11a16711a54fd06d0962b487bf7d9bf7825a597134dbb4eb6856869c46992d0b64e01a62d3cad46cd485aa1dabe3cd6d0ed11388d425a29a1ece65a8df9ce2b53a0b6889c46a52d1166f3cb5261e37f151ab89acda949f34ed9691fc6c2d6efdf1434d9c35c72f6edda9b0b5fb430d36799f3a14f64bdb177ef8bcfcb60713632f090db878a214d0ad105b1da744d2ce671689a594e5c4dbc13dfc5a2259b441e666d0b14da16c94cf969bef09dfbe2d125dbcff3fbe201e3ab6472c0d9f18a2f8eeda45c58e5b5e1b68b1739b8494adb8fc5261267c76e1e36398fde71567528dc0edce369bf9f3ad35d33030f2f09597e72f36936f0f4d38a72d2cd31a0b6967bc6986f13887296966976986f161cc73144031f178cac3e1e25676b872a1e0cada6de74498c0db2b6f0d9a3705ba5d76b81f33c3c637963787bc9c50ceb3be34de126247a6693d059e34d849c899c6f2c7a6693fa5df6a))) (branch 76 (branch 74 (branch 73 0x710334b093c69b093c2571da7a6693fa59f6acc6db99ca183b0fbfffb94b2682acea3699d3b66538a6fa0b7da7fbfa4dbb4e21ba5f69e99feffbc6ed66d31028c98150c42cce714df417ffdb769c42c4efdffed3fdd8600c52c86cd0dcb0eba9bc0f99d938a21d67449a0b3934d8de59f76736710434b093c76b137ffb736c59d043b07e745428a851569bb4f70cdc4339c52cd05bed3fdce20625cd7dab280eacf7efb07e7bf7acf78f9766dcf6e72c7e72f78f9bb864597b4117b081ca5916bf671054dd187ce7159d7fbdfa0b7fbdffd33de4e230e97fb1ff767a6b315c05c1f1dcb16ff73885897fbb2592cae15d6738a6fa0b6ed3886e96ed629b9ef1f6799d23464dd8d4dcb0fc4c5e2bac1f99d9bc1dfc4b3b436b7bae6ed66fe32e2f11e364c6e72e8bf44d708f9c776d22881846e7c36c7e5b7979e6d2738ada682da55a59a4e711b44b4ab4b349d9c4e56d376da5e738adbe82da4da55a5a711b74b49b4ab4b59434967651029ccb6867c36db76832e5ecdbef3c25532f6d85b6dfbe2f34d92eb4ad7c2578618eb6c1e4829b291dee67b41d9af3e1b8960cb4b4bd98b3ad17130b3972ec8a764e799ede32c1e3429f99d0a7b3134ec963f8e11ca2072f6fd15e72fcc1ded262e5f9cbb26e6760bdfc733b389cb69397619efe2d263fcecc24e89d9de83ccc0c0cbc680f7bd28fc6d2885349b9a5811e0af1b4a269 0x64b3e1831d86ad1793d697c9f1a03693da7be6d134736cc59d6bf89b33967bc7e36944d2c975bcf763de6e6d92f660e6f3a33cfed37f15e60efdd86ab1538bce890e6bc25a1a4dfc76c5e21640e56af98ad7f311f3bddb78b8b0204da1659f1c23a56e35efc25a26df162abe515b6c70e65d6f9a2b752d1bb91233666f36cbde2b7bb666fb7c5962cf368a69669b69d9c56af416d2ed32d15388d5b4b25a5da59a69a6da75a2ac2d5c4dbeb9b347e2c081c371368a8f39b2b7584b4addc5e784b4bae1caa56f22d19366784d58d3538addf5be12682cf09db1a6a711bbd2c24f099c26f09a69969b69ab3091e672b7513762e28b1dbcdfffce6d335fdcca714bb416ffb3885c969baffe64ffb66f42e3ffe45f6b3166ffb455b5d1c4db575ff8e61b043f2682269b0977ff2db3611394c356ea1266f258bfec656fb7e6d32d375b2cda71593d05bffb4ebd94e232697ff69baf0cd9a75ecacc4e5156c8b9cbdffd8d92cd364babfd0ef14d3662c53e0ab7f1941578f01b3517397540bbbd728464c3cf39c53dd05b7c9c43d4ba0ffedf2ce272f7e12f9ce284682dd09c4084ba1650d2a204b3979ce5876092732107171626cbb25d7e9ae3cd366c5672e5a6cc59d3ef130f3e69b31498fd0b38b8b1365d914ec962ce58b5efa277e4ac7e3683986bf27a2e2efde7be69cb17bf7d929f0ac979c55e280ff39993d7fd2efa23a2) (branch 75 0xd60618e59cd84dfcc40ce2bd7ecdd4e1d87decde7ebeb7d26adb6495afc7075d6290eca23ddcbcb3f2e2f0df6b97e7b57f6c75f388ba6994b4cb4dbdf3afb0aeb30b3fadebe56f38e7c656fc7f14c5d72eb872acda6da7a715c0eb8224d05708e46cc27b0a0b3ed8d3cd3f388e069612784de13ed36d3f6635fb38072b83162ef7afcb87fd466d41fd7b514e2b83a0bfb63504e23829a7ecd9a82ca2ad93f3ded3bc7fa8b2596f9a6eb86629b0ec337af56f07e3616799cbfea1bf34dd6a85599cd37afad78973febeb5e259c53fd05b7e9c43f4b7eb373f8b5fbf76d751c4d9529b4ced8b64b2589b229effebf7a6cf33febf7f13ad4b1b6a6cf33a349159bf0a1f2c49bd7eda1b4e0e2ed37afcecdf2e2e13c362b146f5fb670e46cb25d3a35c79d86f5f6799efe673769bd4911d66f527373da7375bd49bd4d6af89b2c51eec5c5e71319c65ebdbc71aa7b66917af7a53c6aa4db48914f10323bff29f4e1c8913c6aa448c9a5b0afe59bdb348cac583fddcbae1ca8149a7e917aab399eec5c5c587af3c6a82c5fe5a5c54bd559bf59a6c0cd364cc5d6b389b68b10963dfab1a72ded9ebe5a6cc6a85cd3aed66d66f8a767fb419c57b6fcb26cc6b359fe5ac9a766d17375884b0b109617b4f7b72f3df661cc336e5bec3b1df9effcb6fd814f7c5c587a50fee52f8a066bfe9e2e2c27fa57dab350ca70e263053612069107f 0xa74d819cb691e3bd3663b5acecde7378ff4fbe69c57b669140c77ff4427fb6fa45f6acdf1693beec669b389b48ca0a977f61b48a6c36914d8766b167673dad2220880c5f33691d672c7bdb348bd78017f3658f4fd22efec37b694147a5dfd9b4dedbf35363d78b0eba7d9c19b45cbb013b37867282ef7b66917af7a5abf39a7fb6fe96cdc162d7efddb60c37b67a5fcd4d952cd237affcdb1ebc13defff2ec1672fb7bf6ecfc3ce5f9d9c4f7ce4df3b0710ad6e8720669cbdf662682767339cb033b0defec9a6f7edd83e36733b08859aeac7916b3dc81efdbb3f0a96f6f945ebc39cece45cec3b1bb066ddac9cf33966d22f5ef4a0fd134428debe5d71b5f99efa2696579f131829a26961d92c209b47ff683fefa2f5ef8bcf8cddbad42cf7f9f9cb8b176f105ed9a45ebde95ea45e34bc47e2935ef1f8d3f1d7e72f8ef97dd98d4f33dfe7bde97f38766d310040a326b013102c3102ca2adace5bdb3d2efb28e26ce8e263dff9cb36e7368d18dae8d18d4713084e507e0f39b4681ecf582f6db4f7129a789c7a9fbf9d98fcd156d75a4e261f9883f912fbfd84825ef7b66917a93b013def6df7fb312d47131fdfecf336987b0fbfef33fbfd8d23acf7bdb3d7fd276713def6cf5f651563b0debeca2ad9d1c4c209337b6fa4c339715ed9a45e97ef92e2d98499cb6917a93b079bdb3d4fff5661b41396f6cd232ecda763489)) (branch 78 (branch 77 0xbdb348d945581ab07e7a904c514ee5bdb348bd7d369becc50d820debdea6ca2ad538d26911c48ded9ea6ce26f6d61cd37b6b1ebc8a3db6f1b0904bf3dfe7b9571e7e77f9912326bfc951cbad2e7f5afcfe3c766e91ed9a45ebde95ea5f992b8f1d2348bd7bd2bf3b0e3c748f5ef52fcecda72eb4b9fbb37b67a57a97e64b1d9bd2bf304e5bb37b67e7c4e5acdd99303766f6cfcc98cb1be17e734e5c78ecdd23d7bd4d9bc1aace262928f1d259b4dd992376799cb766e90c99bb349ba41756da319a4759cb8f1d23db3d2bf3b37e671e5875a5cfcade58dc8bd7bd2bf3da71e594e0d2174efc4c71e59c4813db3f337af04e5d27f3f766e91ed9a45ebdea779f1396f6cd22f5263ebfbeed56ca8da72e93f9fbb37af7a93766e92bfed29a6ece9c9a599c78ecdd23db3d7bd2d9bade2d36fbb6d2291e3d7bd2d9ae9c7dd9ebebf6d23766f6cfcdf9d929744602054b0beb8c5f5b117d6885f48517d6d05f4f22fd8103c24417b21e6e5b0f43d3bc338a206f6f4f6911073e0c47cde3bf7e1c389ef31007310190ba29a133047ee69368e5aef737e7ac9c451038d9e629d024eea58f8e7f70188f6bff53c74c400e6f3e7b78cd8bb1807c427dcc7d05ea2a88c077c71c79ab07bf1e7bf88f0f38c9bb0be2c7a937c0a6f569be67458e12c8e983ea79b15376fd5aaade7aa84e5d16384c5892c591d707d5cbe9d5a9bf5cd5bcca 0x8e8b1c2591d78fd1c7e9ae5be70957b0f8ebb7e549edb1c96246293a7278e13dbeec9e384f6e5613dbbeb2a9d977a937672a8799c4a39ba005408b49e5539550883b11562d55faac868588f1add9e865642202351c36ea8de2cc4404746851e11e3a4f230437d37c1d0c8ed7744c054a8f0cede3822208d49dd2c462d5230404e217ddf60c3cbb52aaebbb764578ceee39ce19586f61d3e82aa443b6342aa9f4e1b385830df3eee85e912fa70b1c3c187972b67139ba005188b49e5519548883b11542d557aabc68588f1addf68655e2202b28e1b7546b17c2202363428e88f1d1e93821bbdd0c8dd318980a851d19678bd110565231927c3064e08078439efb061956c1555531dd9156318f12b9c3dd87b70dab415502166342aa61be87830f2d8f42f48987a70dec32afbb66aa33dd519e82aa4685553eee85e912d8dcad934f75467a0aa91a1554fbba17a44b6372b62cf7d9373dfbc2a83dd53c2aa2e6e5741554342aadcae85e912fbaf9b38ebc74e30167becd79efde7bdb1efb378547ccf55466d8f41550342aa5b1e85e912fbb6713cf41550342aa5b1e85e912fbb62cece69317ad7cd2715f4d619be9d8151f33de3aa22548f95559beee82aac68557b637ce85e912d8df75cabbeb0aa2254e676682aabaab8ec0d0aaf3c736395d0bd2274b73eebbeb389eea995559e82aac68557be742f4897dd72aefac3b0e25) (branch 79 0x4caaacd2fbb61c51e3e598aa9f3b3ccf7c596e55f74f5e7522bb97af9f1e2bde6be7c755495566760d0aabeabe386e58ee45591e2fac7c8d17a448d5b9d9d9bf99559caaf8b99e2fac77da0aafeaca3b0342811e2cec77da17a44e96e7236157a6c2b2b35f33cf414086851a723a17a44bedd879e8281746a3b03428d9e3b76391d0bd2274b73bdb389e7a0a043428d391d0bd225f6ec3b38f35f33b39e67be2cbb25d7f3dec79ef4d98621672ecccc5d82cf999d9c4ec3b0005ccf71a97162e728dea3aa3cfb6f83a17a44bbd6c1b08d6fdf494abf036a3a76685e913a5b9debe0d9c4e31371d11e51b97a17a44bbdb359a8de85e912ef6cd09a7b8da8ebbdd0bd225f06c1e6a37a17a44bbdb333df607be59f1946fcf8cbb3ccf7c64cdded9be9ce5b2e2f3961ef8e3c6e4311e78cc6851b8ee451d77a345e912f8364e2f7a4d611b3df98d0a3bd1e8e1b963b9149cf0c1b1f0468bd2246adced564e63a7f167bf3cec974e9ef75d3ece3b323bcccd2e4521830f4ec9878e2ef9761eb3defa764de3170c1de72ec167145d87163259bea7e5bcc8f459715364d34d819c54d849ec97178875da3f45e609d82cf7d4fcb5f4c3f3b0ecd75e1e45cc33b143399c57d3722f8367137d372366b3b269ef7d37c1b3ccdc8d8e448befa7f96b917c1b0338bbdf4ece3ae731e1180f83be9fe5b2cecc704e2efa7f96b91b01a9c3f63a 0x7289667bdf4df06c166f8360fccecf9e8bba46c5b0c4d3dcb65ca681c46a16200c5bfe373d2c21a69a4cdba682b1aff8342b1cff90b9bd6685e912ff8dd1ea9eb6ce67600b4f734abfb8e4d6ac73a2b17a17a44b736e8f5561e4d0e286761c58b15367130d3619c57fc6e6ec4c5a09cb94d14d742f4896e6dd2c0cf3d05341a14d5b9e85e912dd2c301a667619b73c9a4d38a7602757f71b0ce69cb8dd5bfe37336e67b02827b96cb9711a4d98d77e72f7e58b975622aac63fe685e912dcdba3d53d5d92c3deb1ab1bf786925b2e2cbad4cc73d0534e9ac76068562cf0e96373d0bd2274b73d558a687bf887e765583f799c5e3adb99b7338a78b1200934cf26ba0beb172e3b0342b1872b1b8d558dd342f489d2dcf57629a9efe76799e79b74cd4d413e72e5d8764d3ccec0c13b01f338badba1b7439a7935da698b377a317ac1c6a927662c3b1ab167bd36067165cdb0b1916cc6ab79c5b399cbb3cce324d04eb8783ec97cf69491cbe32b160a5eaac0cd361d858b4a6ce7b5d8d669b0334d858e4d9be9da5bb759c54d9b4334d9acec7626edda2cc10fcecda767999a65c5d693537da7e2c71deefdba79cb9bcec90d67bc5d867e2c07c779b74b0fc5877fe72e6d9bea7e5b2f6e7cf5862f8cd8a16473e799d99838d861d36f3d6761d9bb231799d9ccec06a81fa208a0fdb3247654e74a9cd3e3bfe6c25e67bf8cb8aefd)))) (branch 88 (branch 84 (branch 82 (branch 81 0xba376377eddb999826dd0f7bbf76359ef6e8ddaac2a0c1f33748efdbb4d3230dd8fcce5c6ea5ba37633f304cdba6755813988fd64dedde91f84aca9f18ddf71dd97e206634b08ce0cdb66f6da0ad00d0ad33db43bb7bfd0bd225ed9edda16cde7140cbe961198cf4159c1a15a0876ef77a17a44bdb3dfd88cb9f7a5b8c5ace8d0eef6d651cfe8cb9efdfde96e316b3dfbdedace3cf7ef8a198f9597dfc6566226722683669b1605e6f6cf7ed0ba0acb8d0ad53dbbdb685e912f6ef76f7ed0ad1366f9695ed97e7479158760fc6d399ef8995cf415971a15987b6d0bd225ed1edec97b7338b66d3dd959597cf415981a159c7b47b67b7d0bd225ed1ed9eeecccf7d999d3f5a6adad32ecda7bf7a6c167a692c9714e5d5890e962cdb2e88ee56e71be1b7c78279a78d14a0f8cb4d84fe5cb8b2c1975a5989a6ce67e3c1360bda761d87b4e37c38ef4d914334d862cf7f1d3496713ad24574d258761d6922ba692cd0f33dfc76cba215560fdb4e5d134b0ec97c77ef1eaca9f1e3bc376ced858fdf64bcf99d98b6e5973dbbec967becce8d03db4f7bb6af019efb2282767c97c71b60f3f33172c49e2c78f076cf6856e24f1e0f696733de24b333de24b33a6d3f578746bda59c65efdfb63ba6ddf2e5edf451ee02ca9efdf132f99d9a0acc759c8ec0d0ad01e37763dbe85e913a5b9ed9efeca1a4b33b399d8acb9efe3be9c8aa2f 0xcecc9996637d9ccece67b6cab56b5f0f6927b3ccf7bda3db7acabff3f094bf9f8dcacece7e37b2b2e7bc5d99668ebc3445ef97cfc56f8f093fd26db7cbe7e1d64dcf8f097b6b455bdfbf9886b8724f4bda01e9259f101b6961183cf4158f1a15978744f5da17a44b757b6b37980db4b08c1e7a0ac78d0acbc3a27aed0bd225babdb5867becda72e5c5b38c5ab061f6d032f8d20bb3b8d20fc377cb07d366847a43972e2d92eba8d1a0058fac1b433d23f0563ce5cb9764bcf69efaf019d9143da766f972f9f99ef1278f07aee67bec97c71b4e58ff5976877a459d9be59facd3443f0cb3819cbdf15367339766d3b0ec3ccb3c9b38ed38df00d3619d9be5c5e3e66949682587cfd685a3de91f8799ef7d4f7679d7ed77e67e3c0f8ef7d493f1e07e67e3c33afd84ecdd635fdc66139ed8b0d8e7c76fa58d23fe03ac953dab387bd91a96e5a2ce92f31d0568c685691a05a0b42f489683b3159ccf7c4d16ed1edcf415a41a15a5681683d0bd225a09a12cf02cec909a7be352d9d25e63a0ad10d0ad1b40e85e912d056713cf415a21a15a3681d0bd225a0aca3b3a8ab18df86fd3c2cdf09b75688f7e7a0ad18d0ad2341685e912d0762cf78df859373d3c37d719571ddd6b3b35968f7ef89a4ccecd05697ad3476068569cf083c216c683684d0bd2274b73435986d2d20df869e166fae32aeed2ead31f8dde7a0ad38d0ad4343) (branch 83 0x685e912d0f6484d3cf415a71a15a8686d0bd225a1eca0555c655f33a343bd9473ff99ef33b37f1dbce2c77944e798f8d4208fe93569413dda7972e2c6d678accd5a8686d0bd225a1ecdf2fcec9bc79e38071b599e82b4fd6a23b0342b527843d8d0da17a44e96e688b26d7bb40f6f96aa738e786e99761f8accfcdfb80a73df134f344447791b59e2b2ac1a15a83b342f489d2dcd0f650d2da79e82b51d6a63b0342b54784458d0fa17a44e96e689b333b15a838e786e9f33b3ccda1dd66df15d8b05700c81ef56a359c6d806bc0678e078b1e2b39c64dfe7e72ec38db07e2c799d9cce5f8b1161b166d38ef2c38ef2cf049a4da766df1a6317e72134e36c45f1596713b34259f8acdf666766f3f1583f58366d38db19f1df9d916b62a8a0fdafcce8f2ab3cf7cb06a874af9f72e2ef97a84799cb9624f1e0d0e624f1e0d0f6733de24b059ef49cd3af03f598acf33de247ee68706c759b7c6f24ae910fe657166ec3cb8a6d0f6477955896ab08ae3379c66873d0e63f9ed8a3c1f3e35c4afcba7d094774975ff334461c4197dc5e39ac5e72e9f0cde9ebd7fdbbe9bac7c0954615c9ee7d1af0ff713218d266f5fa0ac80d0ac937d7afd0bd2261fdbd8d98fdf338d78cf414f8685641bee85e912f5f67824359ef8d78cf414f8685641bee85e912f5f67138d78cf414e46853e6f1a17a44b7db28ecea2acb3dfbc6ec5876696 0x37c26d0cf7398dac7fbafde559e829f0d0ac83786fba17a44c3fb7afb31fb90d671b599e829c8d0a7cde342f4896fb62cf7d98bda1a49358f59d81939dcfa90d298dac7fbcf41590eb251d81a159d3c3ee363637d7afd0bd2274b73de598f76fae32aef0cdfefc37cf41522342a9ddbb42f4897eeb24359e7a0a911a154eedda17a44bf75940aaab0df1b586b4d91b59e5227bd95fb25093c58f15819ef12598fded0cebf7c8de2c63f661ebde7e2b0ebf7d5b560fcff766ea797cae4784f8588e22f18a7649a48ef233595d2d7e515a7a3345a902bfce5d3c99a28f974ee128bcc7c774aac257a32f4bff1b9177ed08fa6002cce37c25bac6f9365c3a73b399c6f84b7592d365781fb69efb369c6f84be0165a5dfd916ac1fbccf7cd37589b2299eb3969969b369a6c0fccded2ab027560274428f69d134b2c961f16f9b02e671be0eb1be71b0338df0758df217c4d934eab38bd366b34d9e66f68737c41529cbdf1788073ccc48df3c7878acf1fb3f1e06df3c564d31278f0b229f8fdd987cf331237cf1e134c49659e66df3c563bf339be351e3c248f3db34fc7878fd9caa5a969f282e69df4fa2fae944fbe2863f8f193491de71e75ffbed7ff8afd157a97c16e8eb1c8ca046fc1fef78fd7be9b806cd799bf07fbdf67337e161d9872ccf7d71956cf572fcdf69bb3ac687722a167bc6565581d37c7203e95f4bb4f7d585)) (branch 86 (branch 85 0x8be97c787982756162756162df0cdbe7a18ff3ff4b9c758e83b73f1bf395235c73eabf17f1db363b8d26ea48ebfb1d5ba3a88ebdd1d69a3aacf14e118a58010844a173e731fc788808259f131fc443351c1e2f1e31fb75c22c117b7df100e719f04010ce747276dc4e662fbf7912dbcf6880bac09a791de3b440e39d00be951de199f3f4c38edd4ce34e3d351264df8f4e38ee75fecd939c7dfbf72766a77432df8e772f723d7038204ee9ee4f1f039ae776f727649e39ddf1ff93cf94e3f36f3e3ce727cd4727c8498ccf3d0b2866e4d7409bedac534dd0d8e2b14d613bc3ce631e634db98bd8f93b30c3c48223ba797cd397356587df2c7cd0b1033cebcd918f1c26589a795e162b1e73f9c75acdb4760964247749e1e6bc6b4ad66b5b2c6e3ce7f3eebc66e93c76517ecb2433cebcd7936b53c9b428f5d1d3a7879ec468d61e86d934b643909e7597edb4f3d85597e311acb0b141d92695595c6c756769e54542843c3d51d3326c43a794f61ea84ec265a5a795e1e3cf0f33f9c9b1b26d1f3742ee4f1de23518da16a70f326f24f1de4390859dc3ccdd0d9aad0d33ad605b0d618c791618c798d331201b218f3845c683f76d25cdd7d6d55b79b1a6b1aca3c6eb3c6e448893ad94896911e24d9b06f2d13393e05aa18f35a5b84f909ab6f5b4661e116bd0b2865ab71a05b9c22f4c1dacac534cdd237866ba2fdd6f456f87 0x6fe6d65f80e00c79c22610b838790de99233512227ce9e560587c24f0a0cb6831e75d3bbb21cac70c38623596489c570863c8cd2e127ae9dd4542843a3a643a794f53ea7a7c049c61296509d8709f6129224e1c842c361e47e84889b2f11b519d9850874a0e4da13a0d1d2a0d099842e1e1e7091d7a03b65a1a675c40463c86273b571637031275c69148241dc57e7e3cda46727c2d961460713c3c8d60900e3b7969d1ac122462641f0f349e390d626f15ba18f231381d22d3d0e43996b2bcd794f2bcaf3fb4ac5dc8a6bc2dee3ce7f3c294387529f1d9a00d1d2b3a6644cc8a3bc998a6f30ef3434ceb3be1e449337cde7e877a99c9f0b158799111adf6347e866fcc6fceb58c2ad331ac2c3e1e71bc05a3f4cbcd58d7e6de46fce14242a2d05c69adf9b79f1e7fda7d28f5939963463cd26c3d0816561eca7da508853e18f34a00f6359081675f9b791bf3874ad49a0ac30cec8d135afe16189dc696340b0cfcdbcf8f3fec7ea1fa71ef2727c564063cd3d068629066d27c84c9dd3a735525f9b8f1d94efed58525e2270679d79ad2b501a189dc6be1006afcdbc8df9c28b69dd33bf0f20387e6de7c79fd27f4cff4cdd27c435a760d52603c334b3e66fcdbcf8f3fe9fe9ffea7efbfec9c54e42e50a59a9217ad05b79ff8fe89fa47facfebfee8fb272f2f2c67a9c3942c239082999e4d6bcebfc9bbf3af34c4e4f9a9d42) (branch 87 0x4c7679e859433727da05879ba1b31159c7b6162738d3317b3149d98d1e24111dd3d73567bc2c842164b4c934f7892cad3cad2b63d2859da793748f3650b3cb4b36b63ca1428f5d1d3a7ac3d0db26b2c87210c3b24d62b51ae85087474cc8840e84ec265a93c79ef910964dd742ee479bc46a82d656d3940e84ec39085959ba1b361a1a605b2d3234d7357d6d05e606d70918d07eedbf5b856e66c69ae8f1bacf1b912824eb6b226244889366c9a3e727c0b615acb84f909ab73487661af42ca196add6816f3093d3076d2b38e66a37a65be5d0b31dbf9a241102c0e0611f088e0d21168748f5a527551e65bec25b0a0cb6faeb4eec872b1c30e188d65922795c219acc25b5d69d4542843a3a643ad4a7a7c04b1184bd942761c2c5612f225a1c842c68fd0911f65e16e3094d69126807474ccea19143223ef076d7434ceb86086273b571237031275c59146241dc46949c9f00dad27ae93e42171b0a2bc470e92cb4ac59ab8e313c1d24d3d0e4385b4ce44a59785bfc29036ec0d23fc53401a3a5675348a6912979338b0ed3434ceb2a2499c8fa25a92727c2d5488bcfc244499d6f18549d635859dc6d01691d32f35655f9ef8510d23a0b8d35bf3af3517d0ff4bbda4e6595a4e07a102d442ed5a9a5088562a9401ec6d2102d4bf3ddacf1e38758d47a0a3831da34efc79c88b93c611c7e75e69efa13ea1fa79a22727c5636 0xb501aa51088621e7c84cb134fbcd5499e6e3c3b569fdab0a3bc437ad8868629f1ac8401f3f3dfe1d30e50a4da9f4cec17e75e69afa5bea6fef1becf88675a60d526c3c33c73e66fcebcd25fd7fd3ff44ff53f769c50b85ea14c42a58751a0bfbcfd1ff4a7f69fd67dc9f9ce5e5e59440b60b394739ee6739adb94e64d61026e2214eb0e90813b6e5a0a7d1a7723e84f9f8db9091bd4e4f8a7631da7c8426f788c3e1ea100c4699d82dc848f4f3e231031f67ccdf8db97de7fa69c51c85db417f74fbd7f4efc739797966a3873824ce714cf416dca72f2f2c9a7429b39c533d05b729cbcbcb1674036cbca01a1333124c6b3e66dd2714d7416dd272f2f2cc78e8e26d679ce28e682df8e72f2f2ca34391d00dbcb28068070e5ea6ab6e9397979607cf7e1ca8e263b1672e7048dc9f8ece79ff0ecd672db9599866fc7656713567135e09351c26729af39c1cdf1e79b749c535d05b766e939797965655a6935a01b9ce29be82dbb4e5e5e59c9bcb629d1cb125931de7ccecbc1204f8e5ce6ec38864e4ac4634db3133737a67a77a89c561f416f4d397979663c7b30e5889589cdea271589d05bd44e5e5e5947135156d672f39c5627416f5139797966fa10f556bcfa1a46624bcb0480561cb9ccdbed16bd58996bfe99ea272f2f2cc3eed397bdbee738ac4e82ffa67a89cbcbcb28e2659b7db033b28ab2cdbed16bb0ec561ce5f))) (branch 92 (branch 90 (branch 89 0x3dfe738fc6df5d566d397be72f2cace262c4d809cbdf66350fc7ace5ef6fb66619bf1baac1e765655ab2ad7939c8e1cac487c44327cf58ae3346b26636727c2c86bd0cdea2c2c903a65e6aca88b34171a6b138f69399656102ce88856971b4840b51a0ad4c69dc8880b52f50271ea5a1e727c56a066f27c842cede235433503359843c201ac7acd33b05ea1ea7fb168b9f118d18889f337a8139fd7fd09f44ce2b130ef3416f53fda7d0ffd63d44e5e5e595df53dd6637819627862b39c5637416f52f5939797966b3ce7158ad05bd4ce5e5e59ec12c57be2b9cbcbcb283f70c69cac807964b7657dcccece4f85a5cec46a21c56a756ab4171a6b6899ccb550816b0442b61844c205b2d056d234ee44985b47af7b46919c9f15b2188b9f210b59788da8cde6123080676144699d82f5ef69f43bde4f88ce8c49cf99bd7fd09f47fd2938ac8428bd05bda7d13f48ff78f5f39797962b207bf39767bcf33b1272f7bd7ae862e35fed79d0a8ce859eac81fbf5951d9de3334b9b424e2b4ba0b7b47bc6849cbcbcb0b2bbb3bbb4a0cf88d416a44f7d5a34fbe6764e2acf4ecd059e3798424888c77d8f78d09f43bef9cbcbcb265998f949739c5677416ed0f7939797966494fdf106c2cefb9a2ef2cde3798de713df377de582cef2ce32ceb14eed17964df61694f8fad46f1da9e339c3543b598d666d12d1738ac6e82da1da21eb2 0x72f2f2c2c6cb1ba199d938ad469d9a0b3c21ec6879cbcbcb38eb9abd6bc6be8a5e672f8fbb389cddfbef2c167c6f2cf7c4f8ebf3ac53ead467394763de585a9e23da1c5a6cf7c72d41f19f38b424d065fd13616aa58dd09f37b426fbcb3596c38b4271bcb3d9de59844d6558339761d9593f1673e4dbcb269d6192f2ce32e6ef97ed5b239759127af684687cfe8bb38e7ac5cdccecf60e7843eb396d080d9ecda12ca1439d1f6619d64f1ebc1bcb3168a13ad0f44ecdf7d97893f6f5ed08d22b2b38ce348d9848866f5ed082ec9676509da26fc65cdde3eb336f7be6ef94947697d6a3d6b25efd9b43ddb5f7c78cdf7c656dc432339c78f0dc46731d9c37319ce1bac25256f242b2cfee683c7d6f689af3972f7e12dada59a72732df4205bf110ae0613b081705a5b415c28d3b91421709a51a59a6da71a82727c57046250626c6270627a7c842dfde23878504201c4d33b05a59a6da8e7c471062867ccda51a59a73e9ffa8a715b7853da0b69469b69cfa77ea0fa8da5a72f2f2cdf336a60cf88dbcf99ce2b79a0bfa59a6e72f2f2c036e79ae72f2f2c33696036e7eb799ada6e72f2f2c0cfde738ade682da6e72f2f2cacfe7ac3f799fb3694696c78c6ce5bc3ad371feedf5154d73996fe102e00885706102e1682b871a7722882e1cb6a19c9f15c2189f9f210b81788e261430807174cec169d6a49f11be18a29f3397f50) (branch 91 0x7d4738ae0c29fd05fd3df50fd3ad4139797964b3d73996fa102df8885702102e0e82b851a7722842e13504e4f8ae08c4f4f9085bfbc470f0a0840389a6760b51cf88e20c50cf99fd3ff514e2b810a7b417f4efd41f51b4fce5e5e5809ae72f2f2c0b7c72f8efe1bfcda7a715bfd05b4f4e5e5e585bfcb80bb1272da7c5e13d47132b7e72f7e76067c6c3b0cda75a79690e72cd5be397c5779337fcfd702881cce0e6d3cd4138adfe82da7da7a72f2f2cf67cb7fbb8149ee83a4fb6c19f11c1cda7b9ce2b7fa0b69fdff5034f4e5e5e5947134d3e7c37fbf39c5703416d3cd3f397979616fe681c0df2fdde58b39736b14ed3f64d3b309ea2ad793381c7785c13ddc2f72b87eb89c38b59dbf338dbfdcf88e3e62b9159c27cb932f57285e6d4ad5338ae3682da85a89a8da91aa5a9672f2f2cf67bf39c570b416d43397979655bfa0ceb297eca9b970b7f39bbf39c570f416d42d45397979651c4d84ed14bd5c23f733879b514e2b87a0b6a29cbcbcb259e738ae1e82da8a72f2f2cc25389cdce715b5d05b4a4e5e5e5943496736c2dacdd7be5fbbcb0b87bd67efccfcf5d629d5c4ce68928545e587bfdf0e2cdf7ce71a8c5ae730a1b35aef3e9f97ec0e01eff7c78c24d9cd5c2f72fea899c4c26d6d42d47397979607ce5ab8599b50ae72cf9cd785051475708f8879cdb0f3b0ec3dfec6d4937b6a15a672ccb847ef77165e1 0x492da7e6d65441fa9ecf5c530da7c3bcb359eee3529744ade59ecb8dbf7b4febdf7964d3aca7de59acb91be5cbbcb259de59ecb93bf7de5959560ce5d809d9593f1672c3bcb259d6192f2cc258ec9bececac694adbfbdf8521717cb95bfd9f9fba26bcfdeb9b44d6b224d40d3ed43e65c2c2a64535979624e5b4eb5034fb50afea3397c6cc2903396d3ad402eca13aba3ebcb7cd40d3f65137ddc2a2075b5675648fdf1acaafb97c6891fb3696a2463b2c72b6f381fb175e3cfe57104303e3c7cb8f1ccc3f972a5d38d33d3297c3978ec97b399985cd6966a36a96aa9c9f15ce9f210b9f854de23a0312d856c201d1d33b05a8da99ac27c471062a462b27ccda59aa5aabeaf9c56ddaa6157682daa5aabeadfa8da5a72f2f2c2dbcae271d7c4395c7e3487ce38edd73996a0b952b9b64205ceeb9f42ac442ba05d1915964205cdeba42ba742573a3a373a12224d0575235371a75bc916522cc2e99e14785361639e82c685b57239fa179796351b533564e4f8ae2429318ad9f210b9ad5d788e7173f0a6c26e451e1470806f3ae965d41382734cee45981d43c2c56d657978d373e23790f8c62ca7ccba4785348b0915d63537d5ff56ce2b9da7642acd059e14d22a70b2c2cf0adb1a9be87fa8fe9b6ad9cbcbcb30931b02d41eade71dbaeb28db38939b7571e5f1cda6da8da9a715bcd05b51b5334dce5e5e595c987dd5bdb74)) (branch 94 (branch 93 0x7134aa62abdf9ce2b79a0b69b9cbcbcb1672ecd7acfdefdb9ce2b79a0b69b9cbcbcb2596f339c5713416d473979796713ce715c4d05b51ce5e5e58ae21fbac53e761ebb333b2f1272f5b51acec3b30a3a2adbe8aa01c73e3c3958ecd5cde3b39d411b9cb5b54b56356ce5e5e59ecf872b7ece6d0c4ce715ced05b54b56356ce5e5e59c4f39c572b416d533979796065ca3e1cdd79ce2b9da76682cf0acc2b6c6ac6ad9cbcbcb3087a28e61e79736c36ac5a65ce58ae69cb9cdbc75d6449a9bcecb3d9edac9e3536fc2c6f2c0e949a247d9d64f1a9af2ca389833dad4d9d9595604f6d9593b3e3aecbc4738e5eb97af8f16876a66ac5973e57406e84bdf857f1dad0f67b3dad4c2eca389b0ac0cfbdad0e2eca13aba3ebc12e6f16876a6b30a3a13344dfd6a3787b65d103d5c4395c79cac39f1f7c3a1effbaac769f0cdc6704325fae88937e14c3f1bae1c73da3ba52ba7850f2ea4ceafd399b57bdd35a4e2b36d63a0b6b06a66b17ba9cbcbcb0b372b8fc41e3cfd7439edc29b871e5ed99d103a53e23ab0f8f33b2715d6d3b34167857e14d858616385ad8d5ed4cd61f5a35ace5e5e59bf1baa416ee03467efdae72f2f2cda79ce2b8fa0b6a69cbcbcb0ecf33f67efdcd682e5a33f5c7f5d0a532a295e6d067c474736a6a537474e2b8fa0b6af9bf583534e5e5e59bc6f36971f774377477e6d5f38ae8682dac1abe72f2f2c 0x1e5d0df9ce2ba3a0b6b09cbcbcb15d13df60fcd5d23df58e2f79d9b73163f33b2f0babbdac5699cb2917281bc99ac3e32f8f0eb0b1f2f875f7d07c979ce2bb1a0b6b56b66b79cbcbcb2b2059758f8e105c7def48fb3d9efbcb369efbcb05975f883bf7de59b4f7fb9beef2cc78e929c4c2cef2c3b3ce6ef59f9d9eff9b6b224d6b64dcc5d6408f7d62a1ad6cc2d689dde4cdaf1ac592e7c17eeb32a0bac72bb1393e0fd7586fadae7f5e3cffd7645faed7d24bddb3cf8caed88646739f110ccf6f110058aee71c24b67771e31fe7cfd77a89ae1742bbfceb33a399e0df843fdc7eb39f3632a293ac58aea564a367868a4f9eaf14b90fa73eaa5e6d6ed74d7ad7efe0338adee82dae5af1af5af9fc05a7272f2f2c2deeaec7ba273420e85b4aed71c76080219ce8d01bcbb62d3cbbba021919ce3cf88fd5e09bc79e6b179d620f0b7f5e2e3cf0b995e3f7ce730bc90f67cbba3e7ce23c77935ce4be3abcb5922ccf0b9c7c0ec6b97f039c576b4ecd059e16f8f80e3e0585e63e078f826173635bbf80bf8135e3f81bf8235cce5e5e59bbb5b4f877736bc9c5777416d7939797961e6764e2bbba76682cf0bcb1af272f2f2c3b309ca78ddc7eecac9ce147ccf5d14ff4e57bb7baf5d14f9bef68eeee6d7938af1682dbc35e3f80ce5e5e59b9ccb3d9ddcdaf2715e2d05b5e3f80ce5e5e59878498ba2adb6bb0fd41f927bfdf72ce) (branch 95 0xc3b29102ad8e4f76a695bcdbec773b8faeed13597be910a8a569c736bc9c578b416d10d5ad79488e8a96fe0339797966f2d4e6764e2b9da76682cf0adb1ab672f2f2cc6bc7d69f898b113321af33c6bec7af9c56434ecd059e35f63d7ce5e5e58590b28ab0de0f2e77bce715ddd05b5e4e5e5e585dddf9ce2bc5a76682cf1f01b1fc0672f2f2ca0425e2b333f7becf74a8d0f749e156faca617277acecdf594c1bc1b3578ce5ce7bfa368bf4ad708667c3c9581399e5cda35fc12715aed05b46ce5e5e592cc6e86738ad7682da3672f2f2c670d7526f439733ce715bcd05b4dce5e5e598469f33ddaea46fd06738ad7682da3672f2f2c2d76738ade69d9a0b3c26ec69b9cbcbcb286924d7b574409672f7cb9b665bc3972bcbef1f049bef8d94c130fba52b6f69de59596996637a5b079d9b0f1fb972ef2cc78e93dc4c3cfdfbf77961de59849e1822cfdcdbcb25fbe3beb346191ef3f67e67ee59fba26a6bac9df99d644b2c32fdecdfcd12739b3979619cbc2e65f7c77e17334da7acdf38f4ab4cd9cb17e7b63725f1accd25f3fda36c86137780618e5ce4f9bfe8ee3ece5de35af0d7d647b1d94ab9456d72099bcc21febe9cd5bfdfececffc02671b1b5a23cbfbc34734f352ce5e5e585bff5cc1b5bd21beee89ce5d839b2e9295b6b5e1df9721855e3b267865c8079b55fd6afe0138af2e9d9a0b3c2fb1f00c7c12c6be7 0xf007f049cbcbcb37ed3f7efd77f39c5787416d7cfe0139797961fbce715dfd3b3416785f58d7d39797962bbe759ec760676799fbf6d7d84f1f1dbee6d95939c2d769cb9cdddffa6bdf1e2d6bab773933c39b5f7d6ad3538addc2f1a0bfbc3f8034d4e5e5e59bcdad739c56ef4ecd059e135634d4e5e5e587c68ab0747132c7e144b3972dad78eb9cb033a506813b076ecf770f0ab6b5a5a886944a8cda8beb50e945d1d38ae1e82fef1c71d8d4539797966141455964e6b1c536c3b2f37cbf6362b827e6d6b9ed0e5e7c66d9ee948dba3898dad768fd7e76666d7ad1d61d934f6d85afe1c3ef68fece6f7eda8169eda8a72ccb8272f8d2d73f97c478b4c6726ef16d46d6af4b377d60aeb22c0eee1fb978517d676170e5d6d6b7c47cbefdfb16d46d6b2e6d6500397efcd277966ee66d36a3bcb033bcb0e69b51bd2fbbcb013f7796799b51fbd67efdde5959c4d851733972ba9e6f4bef0b33bcb378677966dacab6ba53f131bd2fd057965655be8217b66d67136ce41cbf7bec0cba9bec3b126d37be8e7ac29f69cb97c5319c9bbc1df2f0abbcb37866d4779656b75449f11ed47796711f59560e91fc4d59563b079cb96d2872ec2c74b694df66149582106966edac3aead81f96d77b51b5ad250ef7966edad6558fd9de5985116f3db519de583785c83b06f059cbe2d16fe05e77964b31ba0fe0559945e59ccec1dcc3b269))))) (branch 112 (branch 104 (branch 100 (branch 98 (branch 97 0xd6651796615759a1c8e58dbbd66517964d368bacca2f2cac815640a6f9938f7bfdcbaccaab32cc23cb61bb99b7cf8f104fdf1f3f6369f95c0a49c1c432339e65d4b358fc24f8edd60e173c685b79d2cb95f7cdcf3f3ac03e1571f8f6ad46d6af4ad41e65cca59a12471532f61e13f1a174f6e3be85e5965e588b3397394a0cfe96b9fc7e349bdab51b5abd2b55afeaafa94e3f1ed5ad5e965f676611fccdad5e95b8ae72c966d26f6ad6af4abb28ab066d26d6a2eca3898b8cd26d6bdd86dc6ad112da72e729419fc7e349bd2b597743fecc24479fc8fc6937a55d9849d1c4c2cfe47e349bd2d9468c63f91f8d26f4bdd9455824b4ace26a3899747130272e723f1a4ded6cc2d7168a389963f5d1a31b5826d2747130f397391f8d26f6abfa6acc2928ab009693bc4c6f6b651c4c2cfb8fc6937b5b0d7662d147133518672e723f1a4ded5a8dad5764b31ba02ec59d87ccfb8fc6a36b55d9455a94ad2a2acba3898136937b56b57a5b30c1210d26f4b651561b261ef3f624df9c6436876efb71e36a116b8e661f1ccc3f1b510cd4941f7b70b5076fbe7ef7ef3f7bfc990fe3849afdef972c3178b46f17af5e7c6583ce39988564c10941dfbe5f11fec491937cbe319cc24f176349ba63c767820387e7b759e676682858d760d0bd38df9e85e5e59356736cbc9a10b39985d3333c692c7a4d056146bb0685e9c6f49a17979650 0x49d679e82b0a35d8342f4e37a4d0bcbcb28f2239b7964bf60614e56a3daf4e3687d0bcbcb28229d86fcde92f2ca209b058672b0b9bd2682b0a342de9342f2f2ca0fdacf3d05614685bd2685e5e587606b39b66ba3be36614e8b3fad403a19e82b6435d8342f4e3687691d0bcbcb0ec56a369fb96f4966ad91cbb02dd9cb7e76612209cbb309a974c18c7b3b25f3dbb43a47f677f03a47e96efe6ad9416e4caf5d596709cecf79ed3b2f212b055360b746564860b7682de4ef2cda2fcf9cba60e3b0bbc000df59279d4f38c3d97d5a762d1ca1f2b23a7cef2ca2094c356085ace5c26db35de6dad7f36c24066ea649a4a617183b4f2879d85faf3d05438d760d0bd38e19e6c3a17979651ca0b37ebb033b3e2cdfaf3b079d909021de9a443c89193cd67e5393f6348d9acfca727ec7ebb03a47b1c79d9fcbcaf7b328138fc78ca62898559ccf75f32b087285d648b23959d64fcf42ee5b9e7e3d0bcbcb3df8d4499231f139551bf2be6c7a1772dcf685e5e5893ae3e3e31feaa33b0f7b63169debb2b2adeaa359eebea9ee19cafb42ee5b9ed0bcbcb2695f642f42ee5bf3d0bcbcb2a56acaaa3b24eecaa9d753dd9daea5537acc7e555a1772f4e372ba17979671e748df2259d9ccf7d6526f2cc31f33e36618c0aae67eeb087591ed57cb73da1797967bf1a99324edf135e85e5e58b3df61fb5d81efa7196efe6795f685dcb73) (branch 99 0xda179796713cafb42ee5b9ed0bcbcb1275c70da60956acbcef5843c55eab8339795f685dcb73da1797966b3cafb42ee5b9ed0bcbcb28ab4602af8f7ebb333b126e7ab8e8989ea2ad25e86b3df67ce67becc5977d3065bcafb33ac21cb72b305d6458f1e765257898dcade59fc3ac21cd1766a1799baacde77960b375595374e16440e6836555c4c2cec97ef3f6719c6c766aa83b0338ce59863e29ef9542cf7f196ea72ae7acde7c5d561d8789e3dee56cfe7cd67bec234e6d93566fcecde762ce5f173d66f0cf8d918067610b97bf88fb3dacf7d9f0ec806da4f18cfbbf862f543b4e93e47dfae51caf1847432382202651c36ea9a88809b8d0a7023c7723b8729c53b845bb68698a6e31c74c11022baf10cb0ec22007035835d803a6efa669d993894fa9f4230ba42e3a1772e1f1c2ecde5bbe85e5e592011c3dfbf265a1772db8e85e5e59acf7e4cb42ee5b71d0bcbcb0ec0191efe4d56dd342f2f2ce61e3c71807629a9ef96dc6ce79d675b8748f63c6191865102db5e389c807acd7a71e85e5e58766da7189c803180760071672ec0f6d3a44ebc61158748f63c619b0e6b3a4f91fd32f4d726edc742ee5b746eda17979656d389b9a4f7d71f9d4b3b326472c1b09af3e7796137e77960b3bcb39ace93e47f759126e36138ac9e59871a277792e6d6655ce4cd7ecf7e4cb42ee5b71d0bcbcb2b0fc75dde26d5527beb8ea 0xfee6de5953551cf33df60b3b359fb9b6576d51ec883eed999beed959b25780a9da7e749f23eb986b0c4b7dbd0bcbcb31d9ecf5af42f2f2cf04d35e85e5e5921ccf7fb5e85e5e592cd7a179796500049d71b028ec539b61cdf7cd7a71e859b7d87cd46b34e3b6205102961f34e0587cf987ee8814bc1ed3b6953c4d214c5d3646b3b10c8df6eb8e1b8edc607a3419ee754f3c3b93ad0bb96de742f2f2cdf5cfa6acaaec9b56ffc55875ca7d54c679e79d87343cecf74a4f7fa340f66766d39a1bb786bd05e9c7a164863b7b29b33a4f91e5cdde0efb296dc4dbcfdfbaec8ade5932acebb04f7966b3f75d915bcb31cd6875b3522fa5f9d61f927bf5d26cfdcc59d27c8e1de592ceb328bcb39d679173df371d9266aab3e6fbb7960799ef7ddb29d3ddb58b3bcb35e3c78e733f76667ee338fb767aabe6779606766ba4df7c4be60935376f39be60edf6273ccf9e859e67ce1ec7dd76f35f9edf7b6cbcb363a49d27c8fce9d3cbdf75ba571c37daf98618d939440a91dc4d87406a81fbdae83f7c900cdf8dba0b5e863b764601d809bf1af4e3d0b2303d083dfcdf8ec3b25fb8ce739b862ac13efdf5865f7b66d5bfa2f8f38ce7bda0c034f6ac6c43a84e5c6a8253ee31de73cb04787db1bee85dcbd38de8742f2f2c0b0472f2c29d9a1772f4e37a4d0bcbcb36d223b3b339763bd900ce339aef2c2c2d91862cecdf4c1968ec3e)) (branch 102 (branch 101 0x67c76fac44bd78d3d9bcfdfbbcb359de59ccf7de59bcef2cabd3f6daec3f7f059ed0ec967671aec9662f732c471d58997c434d9bb147796566872da590bcb3f8ef42cae67b77d9b4ef2cfe1d957c51df2f7d3065a3abcf69c6deefa47cb6800bd31f9f76598bd77b201ace31cdcb1b7bbf9d9bce98255b31b4da767cab3289e7673df4c196c76075924e589cf17bc5df571c37daf68dded1022cacb1392f8d98bee676066273c5ef1f764b3e367331396507ef92009b625e9c7a165389463020326a3c633e917e3d473d9eecb7395a8c11bc7bb5396b1a1da2342ee5bdab45e85e5e59440a59f38d5be596d0bb96f6ba17979660f33a343dd94741ab2c71b7b2eaf46fa71d92f311d7b79e67c78ef7b5e271cedeefb36f3ac069eecb56d4019658f8d9a1772f4e37b5d0bcbcb3d65b9f85349893ae3e8597cfc2bf9f858499267b59c6f1efb339b59f94762f56a167be36f44e739a0e3c767bcf99d836a2979f3da7be36f6ca9a7ecc79ef8dbd1397963bde356a3f6671b7bcf6d936ae81523fc8af3d1059efde0d87bec1e7bef2ce2765e782906000567bc4e583cc4e5e5999d9795873e7e163267a4e762e4c99a459c6def3a22566d3b0ece3eb52b3df656003d9de59b4ecae7daf5559f1ec1f1db9ad0ebd38f42cf693dee6d71c3799d83cecf936bb3424027357a1624884b8dd2f8edd71c3565acb369d8ad71d9cfc2d3c 0x5ec9b592d5e3b734fc76da0d7a71e859c6910fc5273f1dbb2300765b9ead279ef10416d9f35edd637d9a66cd1f1df2f7fb81a96b5c633feb753627e3f54219ed955982378f7009b96bdd4fd7a1772da3b42f2f2ce672e378f2acd0bb96ead0bcbcb3c125c93df5c7d0b4e3a42f6f856f824155871bc7cf3b33d7e799efb389d86ea5e9c7a1651020cab0f201a1772f4e37ebd0bcbcb2ae816df0bc4003ae386f33b0b5fbb6472b69486fd7d0a4980292200cb4fa1772f4e3686d0bcbcb25867be357fbf2d3d2fcb3a1772da1b42f2f2ce671abfcb4fa1772da1b42f2f2cf0481d5d0eb3046b8ac33971b7b1ae36611dcce5c6ded925db7c7c0479d9791ae3969ce5c6ad637b7be58fac148bd33ccec0ce5c6f6eaf41f1ae379655ef134995d9c4c1f338dedd38dbbdc6b8de59587eda2eb340f6cd79d8938d71c23aaf4fd266d0ce5de587796498766ba4a1fa35c51af33ec4e787131f192b8e1abf61edf0486be7440aaf7a57587b7c2a033962735d5ecdece65b2962725fbabd9bd925d57bc4d4c5d2a72e356b6189cf0e361d8ada79f31fb65d65547cd4e69abd308bc21a37b7e72f38eee5655606d5e9718cfb93957dd6c4054acfce36f44e78440f8c961c6ded9acf8c6ded9c6af5501de3442cf7d71d5e36f6c0e91fd9cb1fe1e317be0f088abd3f5e484caadab8dedf1bc93b03df5827f3e3be3aed9eff72e120046a0) (branch 103 0xc639e76f7a6686ca98f78c440cedc6deb4a79832222cf67bda52c0cec3b236f7699c6ded9e33c766bf0a79324c817cd1f8c67d85b1b7477cd0efbaedfea1ce337afb6d11bf3d002a33b28811821eff0c761d92fdefe3ccd7be33958653de1cf9cf6d304fad11e7dc0a87dec6f2ecdf2d1cd87654aaae6e3b718f1edf8e66e0d7ccc137d9ac1df18e6d88e66e50f0e3ac1df8e38c7b7b120c8c1c648497493dc66c73b372c72f772c733704738f707b4cde619be3cf3077e99222231446c405318deec4ee0c8e322238efd0bcc766b1ebc71c63dbd89341bcc5ec753cfb718e6d3df1d3074c8e91032f73d7bf434c8e9111d38b0c7c639b7df6e6f1df2e31e3dbfbe3ab46982c39b1ccdc11ccdcb2e0cf9e718f3b1231ecd89cf39bac10cc3078f9c63cec41fbf423a9e8c736cc738f700f0d6ef4462ae2579594ab39c1f581ae61cd4f3ace6ae7ee6e6612548ff60e2d10e679259b0e266fa67fffcf1cc530a820e78ff8709bc47e20ef108053be3e33a01723949dfb18372f0e5393e4f003519df5dec49e2110e49d61ca772a8e79a8bf79d77ac2bbf8dcb0d878cb0e33bebbd790c4386235965c2b4f8d36ba1430c4310e4216a30e53b90fd0b8b2f11afc2183a79e4da13b0c431084eb0e53b96bd01db0d0d3348ed5b68dc0c49d6ee44a8907beff1ded1f393e4f0ad80c72a725c0cffc310e16da6dc59788de0cffe11f0c 0x439085bec268399bbd0d33ae00926705f7f8ef69a9c9f0b778ef9fbf5bffe866fbc6fbeb4ac6b0b0d8ef9fbf09f05fff4cbcd5c06e436e50bce82e34d6dcbc397d1cd3f393c29d0c72a725c53c07a788409cb721b72850f0a77434848c506911a06fbdb97872f1dff437d36de2727c9e10e4677d77ad062827884034edc86dca14ab50699a402fbdb97872f1dffd37d1ffd2b434f93c65867dedcbc3978effba7d35f79fbc4e5c5c5e58cd9667019cbe70c4b0f39f2035a2721d19b275b726e9393c29ccf10813ad0d23b1301b72138dd1bcce4f93c21d4f108061f4cd201138f4d3e4f19b72138dd3ef1f799cb8b8bcb06e39333d7393c29ac204e74348ec4c06de2727c9e10e6788401d699a402de67c9e33fba7de272e2e2f2ca88129a9e77171666751eb161b74b8bcb0ee2f026a73c0ba02f5817e4e6a09435131d61cb3162eb191878cdbc3799cb8b8bcb2a297a9d1cf137961f37a69cb8b8bcb1673c4da8e9db37e673c4d9f2cdfccef2c1673c4db0b0fcfce78d5a7ce706a2c49cf136b14ed0d70736ca8ab169e6d629ee2cc69a8ab0187383360cd9c4f3a823545026e1cbef01e79fbac09dc5e584ce5cc73091b13431399ce5c5c5e595147c3a514756a0c39f33a8e8db8b8b37f330f5dc5951c4d96bcec9a751cb9623607cea14f3c343dc5e16daca48fb496caa14ed0f796610f45596751d60d1d707434bcce5c))) (branch 108 (branch 106 (branch 105 0x1cea14f717865a89b70736a14f71847d156cb5e7067c82f4c8d85602f5d453f08f4eba01761cf8f4dcf5de59593f397066876799c17a6a8539ab607cea22551126e8f4cd1de75007b2e2ce79ff0ec8347d5e11d513bac9dd13bcce5d44f1bcd4182cf67503a6f36413a81d379b2a1a543489d3747a668fb8bcb0b613e3747a668eb8bc1cd4e56eff15038820cf1037944e7d6fa5cb0709da336e5bed7599d34deba33a83ef5d667584d86d34261a6da76727c9e11be9e2100e0699a402d34261a6da7e7c9e3369a69bfa7672e2e2f2ca4b54f1de366cdb9f2dd85be04369a69d9c9f27846fa100e0699a402d3f3e4f19b4d7d3b3971717964b30e727c9e11bb84037da66900b4ecf93c67f4d4e5c5c5e5806ecea0f5ce0fba2f3717962b7c7ce7ccee2e2cdf2ceccb807624e7869db8bcc2768e2659b4fdc51a1c8ee2f15be3960dc5958b72e0547ac589397583669a69db8bca19b84ed42ce8599b4fdc1b4d5c5e05bb39e206fa89ccf9ab802f3d9c197cc6b3369f6a09cb8b8bcb2a29704f57027ca4ff43d651339cb8b8bcb28e26d5c03db3e6739717179654348b833c65c2d635161b50dc580708e5c19e35ed9e367125f3a8775650338371796412e2ed9e339cb8b8bcb2b28f04b8d2f6cf1b76cbaca06739717179651c4d84d5147571cfce7ccee2e2cde3705c80f3b8b32e49d88e51cb9e1a9ae2f0e5c1b30a6a2acb3 0x6a8b8a1a5e672e0d429ee2f0b8f2e0e15345595c93d70689cd4449a873fa8ee2e2c827b6a3cfaa278d4371654713412e24bd6d43b6ca389aa277593b2e554182c472ce78ac8734d350b545c5e6d5effc735fe30a80cda6ae2ce67716509da8ab544de89baceb270d3ed5371eceb06cd3fae8d0e5434bcce5c1ac8534d350dc5e1c661a68da870aa04e5d64d1a6ae0e09cba13344ce66ecb812b85381f3ddca0d340b39733d875898cfdfb0f67365cf094f2e77d374e998072f67425d45baa2bc1d667c2d3d82d56d58d5b3e4f19b50b54b55b57ce5c5c5e585c2e5caaffe63f29527b098354d2a7a6a727c9e0b99700737ae7098139a669009e15b7178d593e4f199e3ff67d5739717179661d06c0181f3cf9733e9d9f33e7719d604ee2f2ca8a3d7f0cb0694adfa38992706a14f717877962cee0e58dd9de64b4b7dcfdfb382693079a6c2e36ff618b0ef2c39637668e69f397df3a88756439ffee2f0b9dbfdd64e1ffef2c81d02e8d64e2f2ca389aa26e7bf0a9a89c5c172b9748ef0ea214ffeff978174ce5ce0f9b506fe7bf698fe5d497be5faeac64108e733ac915d795d8f7599d0b83467d599f6aed7d362c76f31de2e677bde1d33822d1df962f09bcdacdad1ae5af672e2e2f2c2ea40eacbe7ee5f310c1081f2ea0df2bb55679909333c2d30b9b1ad1ae672e2e2f2cddd5a8ab555bb86e06f35561f3df03b43e6e5de) (branch 107 0xa0279b5cb5ece5c5c5e592cf39cb8b8bcb2a1a5591dac812cfdc19b0ba599768d3ef9cd9f2ca89fd70994ef2c16736ca8692a48f7c6625f3f39e33e76412ef6b9e35d83cecac9d8f3973c6765455b1df4a7e26f339785cd13b39e2c498bef98b9b0f7be1b82e46f8cc1d64e2ca89bed3ac9c5c592cbb55938b2923c4d8e1a26e0491cb9cf7f5c4e5439656cbe928cc7b8c8211ceb506d38189a273ac7d47d67747bcd42f266ce5d45276fd6d389db9c0ebd0f4a33cb89b9cbf7467171874a23df4dd2cb24ce5d04e81bcd9d997599a5c5e587ebc107b9ca872cb81e1a870fe0e5fb5de4af141f740de578eacf3212799e6d7efe033971717966ef0545587d29389b1df47132b8a79d999d88f29fb6a4b8c2936ae8d18d513dc2cb6714c2f305e7a2972bd1f4e617f48e62d7c15515f065457c1d51f4766fe0b5f05e8e9cb8b8bcb2596f42f34183f476739717179651561b8cbce5e869b8307e8eb2596f1fc07e8ead2cc6f2cf33a578cbccba01d436be8e7f063a8eaca438aab39e86e06f06c56a0fcfcea0d41fd573e67eea26971716544ee0d28dbf471317136d999fbb3cfd9732a00f6502a1e7b43d77165455b1de3794a0e26cb826f5164d38351cb9623127eea21d3c343dc5e56d0cb06960dfa389b2ca9d9b4ea270d0f7964ba5cfbb0dc521b89b087a26e751386a0b8f2d39c1ce0d139f799d442ae2f0b832e9e20f8 0x5f87b65cf9513439a75134b8c6a2899e4e4b132d333a27ef9eff5dae6219341ac5d3593e199e04cbf61d2fa3d4b2c73577f7d40af0b00678ac8b617e785cc9c36585d19696b295da0e7c9bee9d33249c8b7ac05cbab3ccaf2cdf5156d65d86b2bcb2b389aa0c7b3c469dfefd79e5be1838f8341fe9af2c9675f05bebe1fe9af2c0cdf0de593c56558bcdbe08fb126d24d7ffd351cf58f82ccc39cad9d21bbdb769ebf8cda492a290ca8fff2f2cf4b4f7be1dbcef2ce749bf762d3d40eef2cf33e68d99cbf6d70d7f50de965bc6b9bcb20d3ce87fe6751d61619cb1bb3bc1bc3f4e8e6ba831750326f361f99be1a88529d1c197198e709491e898f869a6b27c2de0e33122cae2cb8b37d45587d2f789b1df471302706c3b359c106cace263b0f3f3b8b30f1b4e0c7c3e16f1068e9606e2ca2ad5956a8ab6751c4d59c4c5b27c3716799b5b35f52926771473d612209dc0f397063e1a69bc5c598474d3f96567135655aa2ad34e5b54bd3585afb2a04a3703783616c9d55192588e29c7c47e37469a6b27c2de6e2f0b951f0d34f85bcde59879da71f0f85bcdc59455aa2ac5d78f86e961c7c5c1be1b838f88fc6e8d34d65717964d38f88fc6e8d34f85bcde5985454558338f88fc6e8d65717967ae49765f0de58ce749bf7659d9b4b791f0d65652d9a46d6545586e06e06c59c7c34b3a9a46e0ce3e1a59a44e3e1d4d23440bca)) (branch 110 (branch 109 0xb0e5ce53c67f4b2cfe3e1f7b7469a6b27c2de2e2f0b651f0fbdac9f0b78b8c293699bf8134d3e16f171455ab2ac5b739738d34de0ee0e3e1f7b595c5e4d397391f0fbdba3593e16f179ecdac9f09e155455ab2ad9d23f898e8e262d81b590274f0ae8f87ded34d64de2e3d72ce5b4d5c51563da5da4c7c378a2ac5de9637a57df49669161a58dd9b4d378b8a2ac37836624e2e8930fbf10cd96534eb08fcacf91f074cd233aceb67dee4e85c5c5e580599d611ae2f2c3c8f9d611e90ff134a8b487a5f585a8e779619d2d1b4fbdc9922a9a7e993599d63174beb033bcb0c1ccec33ac62ba68135b4eb08fbf2b33b8ac8f67599a5c5e5924733cee2f2ca8002cf5d87198b8bcb0eb18baf3bcacab5594fdfc3b8b3ccf9e99510ab8da55d5134da771b0fe675847dfce18483a4697d6523389b79fba88ade59acef2caa5d6cc7cc31761d442b3ade8aab2227515ece09efe76541f833b3ccea2bdb10acf9f9efa002e9ae4dc59bcfdd5455b8b359d876624ff3e06b317a459bcf48b20e71b9ef3ad21475acf9e9166f3b2061733dee4d95b7ab4619ef2cc1efb230c0cec5c619180b38cc5c59f3667bcceb08e261d35c9b8a6ce2606b4a7e8291307fc920dd3413130ecdd363e0cacae3cc1a4786ce30c8845ba621838f867cf9f3cf42e2e2f2cad67136f3a87a67a1717179652f3faff07cef2c26bbeafaaf961b4bed0b127cde 0x96e30e944de4d087184135dfb75d8936e971455838279e85c5c5e5941fa48a83f542a20a4ee36ac338cc6bb8b2a151bcecda76067716547bb6fa51fa6d1eed18607e67ee33170679351d823a825fbd7bea22c0efb31749a70cf4cb0ecf33dfacf78ec31fbbcb24d7eb1d883f779662ea8318ec6edac3f24e4d4ff0f9eb175140b0b15cf407ed5efa524b6800c661ba1ddf5960e6a93f176ec85001dbcf1af7a9b8a8ab63521d26cfdce83f7c900527bdc9b8c6a57068f22f9bebe08d3c498c0819059ed7a9b291756df4abf4da342450d24874b60fd09d8c08271988ce507e99ac89ad69f63b82d81d3c13e56df96f397005f31fb6a2939b4b34db4fe85c5c5e59f8fe413a9961d4c87f3d0b8b8bcb33311d823b2c1676103860b6f77d65893a7827fbafe58695561696b8a89bed3b313344dc00672f0679cbdf40076c1a08d717965397136f38cc67a171717965455b08fdb49c3f7e14cce0e9957c3cb8b2a27796dcec46f0f486e57179b4db959872a26eb3696b8a3c88e0c6df5c5e64cce9e09fef9f30cebe024fd2faca52f131d9e67b6a21465b7831b7d077d00197ef7ed3db51490f6f9b72037b9d445742e2ae13e11f49bbedc588d81898139e2ef0d9cc78f69cb8bca53f13612db4c4c5c587f8f86263c3634e5c799d3c13fc5de1b1ccb72b8bca50713611e3cc1a5c9fa83f7f3e61b22b50840cfd339dcb3d2f9b90) (branch 111 0xdb9685c5c5e5879e85c5c5e599988ec11d960b3b0f48b0066616dc47405bc9d373a5b33bcaccd2e2f2ca8696267f1f167716799dc65b73f5bc9d37ef9829dfa4697d67f0598761d4428f96f07889e4444e9b696b8b3ccdccb72696b80697bf77fc90880dffd8ee01853994630849d458ae2f167707780acf7e77160f3df63bbf118646100f99f86c0ee2acbeed184655d15a75dc19cb1126b4beb079e97d63bbccfc5c18f3f174466d4a729a539f28539b3ef2c38aee33f757d5f8ad58c48672fdc672e2f3f1fc8c20ee124d1ffef2cdf5b4f4c8c237d23fa3c984591632e35e39e84661ccbb2de4406d65886392d1611fccfdc6a2fc22f99c6a2f4beb09cc6a2e5f38dbaf2cde71a8bf08b8d6cbcb2a2ad50633bcb0e3517e1179654b611a8bf08b17a5f5950d2f338d45f845c999d6a8a30733f7cf4beb2b6fc4c78da541f82caa4c4e78bbc22c78b9b7178598f177845cb9b60f3139e2ee77962ce6989cdb636ca83f1f8bb5dc413f175c5e59e3c95eb00491ad263ee2f079f3bcb1663ee39d4002ad47e4d39944804b8de1d09a19898f0d9e116e4de443ef8710c74d68bca4809a3a99949c6a2dcccda99cca6d4c845366264914b8d5aeff71a8b7334d860b36f8f83c99e67be627afe1faaeece3fe12d84b0dccd44280dbace5e0130e67c22f3b8cee2cde719873371654cd5b1c23cfc22f9d98ba69d9f856ecf3130e67 0xc22ee2ca8696384fc22ecfc7c9224c905c611e5bc04ea648c263c22fc4cdc413a996218987c371b7c2bfc126481898f132f86e0cc4c3e1fe6525137af5188773d0b45b9974d49898138d16e67c49d2f8c4c583cc4c09c68bb1dc1d2e0fd48becefc7e209b45e97c66e67c4cf8930624d621dcf4ae64dccd9e235c4af6b7773d3d67135418e2b583bbc39399f3266e67c4cc57f01c43d6399da93130273e0f31316457a6773b54df0923f13379261279582383a44749c9a1b990c5f9d466f50327a1b0b042368b68b726331130cde710c74af52d16d2c485c098732f87c70c474d4988637468b7b47c311aba98f7ad16fd6d36f85d288c5672007290cf861e86997964d0eb9be87ac5a30e3e1e47d00b4c3cc38bae793a5622bf31b8f88fe608fd6706a2bfdd66741a64d3c94b3153a5f14b393e4fc96241d32f35629d28dd2e869ceb74be295ea672789f90b15a1a469c86e95e9fc69fc52bd4ce4f93c4fc8085fe74cd2017a7f1a7fea1d2cf93c5f3717963879c109ca55060ccc44e4f93f2589074cbcd58ad0d39d6f53393c4fc858ad0d234e437f97a99c9f2789f90314f4fa66900bfcff50f533e4f17cdc5e595102ac814c5472b11392b130417a77a89f278be6e2f2ca1a493972ee2f0ee0e737892f2c126ac41ce4b9226d177be6e2f2cc7e68ab2cc497167b3125e595cf49de799ef125c58245624e72a0877cdc592c)))) (branch 120 (branch 116 (branch 114 (branch 113 0xe72a08771796067397961d87657356cce72a1d77cd8761d971788c51d7236ac21bd3df3717875843bcb31a89b4738d156311f2f9b8f2c69d40ca71fe5e9ee2f31a99b04e728e267a73a853bfcd156b2726654b3c1d6552b9aa7ad9c59f20c5139c786deb283145cb8a3580b4934b4f93c5f37179656e2a703327c367492b187393e4f13f206cf4cd2016929f278be6e2f2c0b667c6f9b8bcb0ec31f60f2dbcb067c83beb2a91419f278be6e2f2c46f0b7d5c8db7dc5e1dc79700ea06540aa737de50cbc26e857d93996f0c7fb9f9a88b265df36413973f35140977179653c1b7ccc7fbb8b2e124e62efb8bc3b0ee0b833e411fbe8855f3796411f2eb332df2e8830f0e27087d15adf1b83f7d65535710e5d2671583515f9e20c5e226386eaa2835bee388b046a07e29609e1337cdc5e595baa9c131fc66fb067c9e2f9b8bcb2903bb813e3c6e2f2cac39d07ec6d06c999b39e20cbe3160efbe6e2f2c819f3dda2a40f6dcad152078cef9b8bcb229fbac0e4e6fdf7cdc5e5958d2c6fa8ee9f33a05539bcec9ccb3e72e78a88b1df361de5904b453c54502e2f2cabe9ff12afa8a04dbe6e2f2ca8e26ace261675140bcb0ecae5a57cf99cba8a05429ee0b8b2e09d970b3833f359127beb8b0eb2797964139f9ac9e3df5c5e5951c4d513bc6fa89dde799cb83065d642a8855f371ece89a58f389cb33b8ac99d9033f2eb3329238 0xfbde7792e2d61ceb332f7c6890efa50e8c30b8472e7cd620247d00bada67f06781f2c78f8cc7b8bfe67e60f9f9cda893cf82c7d7322c52fd332e6c0dd45c266b2c507b177cdc5e594b3a9fb39f9a890df3717965455b2dd1c5b2a0fdacea3afaf2ca8d3c38518d99718c78ba8420b97367ca88b59513fa7e36f1abe73d471356713547ad8b31f36f2ca8695c2abce5d430a2c31e71ccc0eb9894f15912be6cf67c6b99e5f363ca8e83ce09cf1593cbcb3099a8e26ae677852d13b39e2cbc498ff9065c59f99f9be6e209cb9f9b2a389ab6e6dc5f513782be3852de7117ec7c7f3511dcabcd33653fa5de2b1988cf30535889f71fcc7c073532ea28d062d463c0a5354b15a8cd2f9b0e5a3315063a8a2c54d43763f98f80d33e5f3717967add1c5e31fcc7c45a8e8bbe6e2f2cd5c6a40f1356f34618de547adcb8a198f8f8b8bcb30a5827c78c7c71b8bcb0ef2cc266b0c637c8dc0de0b2cef9c7c552906f2c8272e3e2f9b8bcb0eca8e2638a1d95102f338f87bcbe6f2cbe7cce0cf11fcc7c5442ae2ad8da71fcd44d0ee2cb2e156e707cea3c9e9fba263e23f1a85df5f37161c7e5c5e586d437cd98be1be46e06c38f88fcbe6e2cbc4674fbae6a671fcc7e351b50df371785a28fc6a1be6e2f2cf671f8d437960671fcc7e5e59495d18747131b50d86d43662da69c7f37cd914b6d1fcb51b50df366b3b0da846f91b1671f8f) (branch 115 0x757cdc1bdd5f3440bcb3663fe7f23e23c7b46a36a1be6e2f0b751f11e350df3717964138f1a8da86e2cae6ac0718e3c6a3b0c59c78d46d4365293461e14b59c4d8de4d3973e47c478d437cd9038a6d46d42714e3c6a1b30a4a2ad595649c5d759c4cd465c58f88f1ed1a86e2c1bc1b2c81959719c9202e36faca9efe319ca8b7c648a273def2e4595955e3177fb0b920cae5c4e609c1f51731038d65bc5c91c7587c47881bb9bbba02704c5654f88f1023385d2a551f3774c4e098aca9d454eb7dc472e2e7512facaac673867c3de263d83bba98b18ecdd27e297c6788e538ff3f89884e12f9bcb262a49cb13cd6146f9b8f675851b314bf2139755e9de49d9ab1077cdc598ecd5d639b7cdc5e598ec93b2865eaebf99cba2e637d94536e2f30b5a527677c93b2865f29c7a870f24a5934f5e2ab7242f52e24fcc8b5af13be8ab720cf5922da4a584a66e7d31572c43debc763f819d613e5e9cc383f8df3717967f33311d9598d59513f16623b2f2cb838621cacc6af2cacc6b2c49d613e5c6604f30e26bd715be6cad1f137ac21de5819de5904eb09f0e56502e2f2ca8ab63475863167584f872f2c8270e5f3717965440af9f33830e5442ae0cecb859fb9320c39c77bd45c59ecf7c397963cace263df66351f2f3cceb09f0e5f3715a0e268270e5c598cfe594fe02f580f1b879cda4833b0c7d92368e29cb02d2cf3f95e53 0xf799d63361ca64d18d65329c1d84517369d763f90e1dc72bc69f763f953ae9dd0e41da6de675aa157b30ef2cf334d9715a43f279096f0ec7f0c9cd9c567bec82760b59d8771cb08d40f1d8fe07e670e46438ee967f30dbe755c2a8c32c8725fb9337d41477c76c84831788f92c4f91ccc5f0ff506c1fc45d41463998befada4b795c351b879f5a4995e38f96033de359147c303ef9bcb1185d67eea09a279dd89a800cb1f258c6a2f9b8f67bc4f3bef9b804f7dc49364c90e27bc4f319cbe479df3af8af7ce5440a2af7ce623df15ef9c911becf7c51f603ace2d87661feb5e7ef91d6d79106a170f1fe7c78f23819d72498a2791f2ef9b209d72c7977cd9e357223e48af5c9ab9ab7f9fc79989e47c7770eb7e6d0b1293f75c9244f2273c7e47dc5e2f8d440a2e237c7514ade26f67bc4e78fcde582cec3139718ae904d398a8269e67c631cdbd5c9244c78fcf8aebe6f0dd75f27e2bb1a8d67a7e6ac7677f3e413ae58f7cf8893992240c4c0dfe79629df3878ff2fc7957f1371047b9a36fd7cd95102ac811b8736c3736f9b04c11c712c46fd6261cdb8b24e648e26e2f9b2a258262e32009370f913c89c736f9de371c4197c717d3692a7ee26e1cdbe759b8f69370279139bf59d8927ef913c89c736f9af5744e3c7f0e4e6a413f24dc09e4ad5c3e44c5c5e7238ed9c3cff63fcb7f77dc27156e6f04f2eb9cdbe6e2cc6a6)) (branch 118 (branch 117 0x4e6433378ebaf9b2b9ab5156b8a8812cde3aeb31a959bc75ce6d95eae899398ab313cbaebe6e2cc6a6433375d7cd9718855ef99bc7026048e6df3bf883c4f1d934dc098125f366b3b283f7ec6ba521faa6f673fcd58ecefe598d49892c7a990a68fd79065f089d7bf588ec8ce458ed9c47e3218e5807bc71fa57a47a87eb7d9c002109bae736f9b8c78cdcdb24166ebaf9b8afc8aa8ab0693123aec78e422d0d2051853736f9a9b02c4d3736e229b9b71065f0c4d2115a1fb8ee92471dfdf7c3172e95076e58c7ba79ff13fcb73720bf53f5cab5df1db2a04f160fbab0328ce41897b5955c67183e7394acec6f41a2efd223ad5c75a88e9a1883198cc4699ca26452c9125749eadf1d2cb4c190c957b18e6dc9220ef8e963ce453c619be3a55c75ab8eb552647237e73915526aa4d5c58c7d5b1f11a640bde722be48df1d2cf582b5ef8e95fce4594992588e20b71458c5ad8fa66f8eb7da4463ead8e2311257b29a6d9324396268006ba37387ab175cee7998dfe7eaf3fd40f18d26ff94d5554aaaa62d30321c63798d2665bce379e75565d171a8f9fcff31b55667919aa727c9f99ead999adae7f3f326484246c039d07c0f3cb2c99a2d21cda04d1a466a033734439f3f7076d6bf3fa0375c86c1db261d6eb3fadae7f0d41aeaabea32134ef9103cecee0e70926c2687595430f98873402f6d6b33f932b5f9fd5549f590db 0x3936335686dad567f3435f9cdb20cd8d3762eb98fd447e3f23e23f9f737f1fe76873c4d04e6c5f9fe7d646713ef6ce731a13ddc635f1321ee488fe63ea063eacb2c59bdb363f9be578dd54122b091faa7e67abd833d50c66215491555901cfd66f6d72e5aca4c7d51fc835b5a05402fdedaa9c30d51f547f2215491516389969b4e728d59df746e7ae773859e1a8d0d39f9f8ff27873adec4f667a7e71bcab5e79ac6b34348d39adec4e3c8faa684a2b838f4f15844e7fe67c9e35d3ec9f9fe046eafc7f93cf7c1e7fe6789f9c39dc731bd57e3fccfca7bdb0f3cc6f55f85f7b65c1a16fc0ecdad7ca2b55289cf9fcff3fabc9f56bd615aa5847e7eaae6675933a26766bd0d39a7d8bc7e479faa3ea0cf1aac6bf1b58c8f6b7cde595aa9156be45168e98db26e3ce6cf9f28cfab33eae73eba819b39fe6b6a1b8b065ed9e20ed9e28cfab9cfa680faaa244f0baaa151f57f3f503e7faaaa78266edf95aa05c583076c7c187b6f9a33e4f75567d5079aa9812e0ef8f8ac242e6fb9c9eac6d66667ccee2ca897d65ce391bfe399bfe386ffb2aabb9e1cf1c1baaf2c10043042042a2ceef1209c1315070ad833f0e756977dd566b3c39e3558dae3837cdc58dcdea9ed5f0672789f909377e1cfc707c6e04f226048dcdf05ee34348d39da1b737aa7af7b57c17699c9f2789f9baa4e64893243967836e6f6aed3393e4f13f375573) (branch 119 0x45a8a2d1457c1a2f745ef1c17b898745efaa98f4ba3dd54c88b4143dc583cc2cfb737b59e2728ce2b338be6b2455cc8aaa91637aed3556702b415aaa1d19c5f22b475afa1d66718b4ccd2035f003df1a8e8fc6fab9895443b1bd769adfe49373adb9ed35063e351d1f55651715916ae62d4828f520b1c6837c1c6e2eabe6e2f2cc7b63c317b8bb163745f8f5783c478e7549ec987ea67e0c46f212f9bcb0ef9b8b212017af572eed7ea05277046eca1efb0ebf52cee2cbcf3dafd4c3b8fc555cef672cc6d8fa7d104abc2a3dc1973815b6d7ea70c5988dc098a828df37161d87666623717cd92cec215aef9b8bcb3cceaa250dd8d2d3717941fb14ff98b1258a055b053f53892c1e917cde5893d7ddf37106bd5a1ff14fa389aead829fa9f2e24b125e17fe7f155436f2bf1563199583638e55b62c778be6e2f2cd926fd4f964978aeb3cfcff57cb212a999e6a94d899fab153878cfdd5bb91827584ddf5b550d45e74e66e74542e2f2cf75eaab6676573a56cecfe2cee2cf33879ae615706770b307d8d1bebbf3f1310e4db8b3d98b872f2c7155558cec39a262cbcf33ac2689aa1cb8a487131c53ac26c397160270e59654f80bd4c78f557855bc0e24a80b3dafd58a98fd9671cde6e9b209d9b5fa96766d7ea71fbd93be4aa48932659ec02fd58a9c3c65214435463f799d632c4d50e55134631d95c436555027ede653eee 0xa819685d5ef64c3f5595b7c6b60d7eac54e1e5799fb60b7eac54e1e33fc15fbaf536cecbcf21c7a5558cb872339192f9b88c2af7b0bbf530138c966c36fd5255b5e3f68c32c987656738c768e7164338ef23bb9cf6e08e18ec7331d8e463b5068df5b0abc7336e88dfb08dd423fb7aaaf3186df6645fab153e5c3c67ef1e3814c5230a7b33a8248b8621817a39d9489e26df5eaab453adaa7618a8795c5e59faab5bfd304f7c31717966329db9dea0c7f8b892a9224cce30aae33386348b3f51d81a4dd55049f1d6d1cee166f1c599f38eb9df556caf9a577137b37578eb68e7638a8e26166eab2bdaac6eab8b126eaf1d6b85fbe7440bc07e3ad649121540fc93b23a49ecb67ea7cb878c7d6f0c5950826eaf75bab8e954df637aabaacc6c0ea0de37b0b22f8f578eb56c39ea4f24906ea3bcb3d826ead2aae5dd796521b4391d655813fe57f13e755428010b313ce9b0f1b0d70f37166f313cd948efe5313cd9862fc1f8d85c59226a48905c6111854022f337509e46f55709e75cc0a8812cde573563b88be3d5e2924e643ce30e4f6187eac54f970f1f01b155f48d13d9509b87c898138ef037afbe7d9b8138ef02ea3424413702606f61e3adcfc7abc5e24aa47e92399b87cc956f1be6aaf9771fabfcd4c0fd5540bca573370f913837aff66e04e5e78e629b81bbc78c92a932e2aaab1be6f31c0fd5f364f3f562a7cb87))) (branch 124 (branch 122 (branch 121 0x8cfd3df59d0f17c55ef1c0987b0778b8b1423ccde387cba84e091de2eabe4de087b3d81b837114dc092cae6ac78befd5fe7f966290dc4537024b39f99b8bc392a939932429987ebcf33df1d88ed91da2aa13d75aad243d85c5e087b08e811d91df558890d829fab153e5c31fb3d8362378247b0778b80c5fb8ec6919f38bbe3bc060c70c2b7e381076bf53e58fd9ec24bc4b9b1df1341f0788f17837b0778b36bf53e58fd8f7cb5c5d942fd4e1fb3d8715f3acaae23c55e36072f7d609dde2cdafd58a99e3f0f6127b1891de2e2c97beb04f267b82efa4e64890557ec52fd58a9f2c7ec6f1ec2e047c378e1ec0de3eb3a4ae605440b62d7eac54f978cfd87d67e4730741b32549fb8ec6faa84f5ec32df55711efa813e08e185541d0f7cd8ef264a95e871d3337e991d3306647237149d6079c9b08c736c4631b641dfa1c7dc626e58c636cc631b618ea7bbbaae2f2cc7b08a418e53371c70dc91ccdc91c8dc91cab7208b822302071d3d48a76a0ce072d344dfe7f3f55b5b9a56a2a15cc8e3f23e23f98f6bbfd4624c7920379cab5edc3c39c59771792e3f30e64a30e73b9db523b48e72792dabaaf9b8bcb1f2e19b11184d2128dc7757a6f380d457162114ed73a73b9db5755f37179657302a20413426fbe2c64ac224f1394d12ef9b8bcb2293fdf3c4e5344bb6aeabe6e2f2ca389a8692b12751b8edabaaf9b29ae26aab8 0x98edab2f0b174d7975f37165d40638c384bab7fba688d3f35512edabaae2f2ca68fd873a2aca6876d5d57cdc594d713555c4d51c4d99d95ce8724640f7dd57cdc5e535c4d5571361ce8e263be6e3cce9af2aa698971794d713635f471329a187efceb91d4e5f37167ac81ce5e594f556a6bdda03b3e33979602596b31afa8f578a7eef9b30f55156acab6661fb9cbe6ca6bc8a59ce5c594d68d98a765c5e21d9d3436a81b5351fac25db57cdc5e1db561db5661ceb9ab5455a8ab1d34b4a85a5f371e5903ac194e5b5755c5e7b3b6aeab8a3898eeac3d57356a2ad64e05983973f22e0cba8a6c19e22d612172cf6fdad327c8faadabe6e2f2ca4554c6e06dae272e7c8faadabaaf9b8bcb28ab44cdd3f59e81dd41f9277036d4f1ace5cfcf3fec670ec9f23eabe6e2f2ca88153502b69672f9ce5b5755f36413b6aeabcb22d6d742cd1c4d4d55aaaf57a6a77554ece5ebb6acbc3a6a1d175cba6a6f7cdc597500fcf7c670e5d263158ce419e23da9e2dabaae2f2ca4f54c6f91b6b89eff73c5b5755f3717965156cce9a735b57559bcfcceb96d5d57cd35d57587ec6dc6c5648f3b8b6aeabe6e2ca6a77554eea27677cd893a6a1d2e379baaf9b8bc82596a6a71755c59471338a6a6f554df1b1a26e72f5df370592aaa154d42a3dab8bc5670b3baff56b8ce6dfe47f33d51f97cdc5836d1c7e5e5859ed59f311baa3623f2e2f) (branch 123 0x2ce25a0dbbf6df365156c6f4b3d5cb6aa1b437037999eb833b51f97cd94d408e3f2e2c3b2e2f11a333d1ab6a3da8fe63e276adabe6e2f06da81a4338f6a3f98f8b6af9b28ab38a6aac7ac5db56453ee3e276adab8bcb28ab035b5e26a8e26a3898e76acc20f1bb1be46e06c59c7b51f13b57cdc1c7b53b570671f1440bcb2c72e727e676a32d47b51f11f91e5b5755c5e16723da8f88fc8f2dab8bcb37f13baaf0e9aab63774d53609c7c47e5b5755c5156175b1e26a5368c3a3898e3f2dabab89c7b51e5d564538f6a3cbaacaaaac2ce3da8f88f2ca6b89a3e30821be46cb3764a39c5dca262b2915144ece33546731bb8daa373cf5d61e71e4102b0eb1c37dd9196b1d18ede1b31edba1bc793c1e390a2c7b7667e1674d12a5d344a84be6c8276111b389df3661b333a68952eca6a04765e1896af9b8b2120d6eb9768e7aa1ea3dea1676d5f3655439ccedab2f07bd531277cdc53435a06b750e22f5af9649ec0fdaf8b3b6aeabe6e2ccd27755f37179550d681aacef9b8a3c88ee2f002c93195096b46aa0a37179f68ec3b0ee31ed27b50c300d1db5755e50c31c89b9be64f65c1e2767e3f94d436f3ed0e68de9f2c93da4e893c89ff3f8f94d4268ab0e2cf5ef9649db91cfcffcfcb2129819c0e34f6f869f2e19ff6ae9c9fca2cdb425a1310e5d504c4c5d461989684c5d55667eb23af70ea76fd869f2e19f6cf1d30566 0xda13cc3037c1b3ed413862f2ca77e778a6da8606f837966228ab57356a82fde7b5989e6c3b0e46a4c3b23a955518eaa7bcc34f970c7c57eeab693f99bc70f91302721aa16b7989ca2ace389be61aacaaaac2cc4c435594d7bb098fd5fe6c86af5643addefd8f8be662621aa16ac86af03e4c7c9beb07bdebe488bcd6706b8360ae4c12649c59e1fbae2f2c23af21aaf2c91a9224cccde43c5d63c4c09c938b7cd8761bcb8b29a815440a3aebc75d43ab5a0b0d3e5c33ee7e3b3ed42d0e9c7b5c34f967fa1fb3e9c8d6fd7ee5d347f07ce4e2c7791d884ae2d5a045f19782318db918b5b717bc66671ccdcb189b677e8d0c6a3e230cd22313638f936386a4f749d92ac79ed8c6363c70dfd21ae7a838e66e3c118b5b723e230ccd23e4231cdb1398ea1698b189b76737c75b1d08c4db13e45c44626dd1f26c64398f93b24238d635189b7228b5588855bf43468664639b9a3136c88fd9032a8c73724626e64c63d5b467231cdb32ac79ed8e1bfa433f7a1823136e72b4db18c6c78e1bfa4231b2368c63d5b4648dd631d6c7434819d832a199be3ad8e868d0c686433df69c70631eada3189b631d91864e684626dd10aa3088e55bb0462c669cab49c9f27e67a01169e843543cc39542e5555f6b9bedd40e3a3385aefa2c24dc77f4299e4f1f91f11ed63a204bfe84e4f93d53d04d720b108aa19bf75803aab37a6b37945847e8)) (branch 126 (branch 125 0x466233cc6687a451e55a24ffa11fcc7b58e893c9233c9c192c8baaf9b8bcb1e9da31ec983a5cc0b484a36fee3bfa157978c663164401f3e4f425d5e6ef5c1bbd59177baaf9b8bcb2b4102aff40a88102569be5c95466aaa046a688d3c5d0b8bcb3890f9e2e85d57cdc5e5947134fca0e9d35e5d5f03b0dd0b8bcaa1c4d4d713555c4c77074d7955e2111d501b53436ae46d5036b8bc96496f2c3b0eb95a5951563aa0b4b8f25e7550caa06558329cbaaf209d54b0ac585d54713535eed8f257356a2ad64e024d330e5d73518cd0f7192b9a8fe8465a8fa11ed4f9755c5e5955f531b81ba1cae8e7cbaaf9b8bcb2b6d56a2adc1bd5e6d740fd27fa1712cec1ba13c2079d350eaa10e8fa171784e29a9c595426f4d4deaa9b9d3538b83aaa154d42af3276687f4d55376069ef158cc465ac3f4baaaa3fa1198c68135889ae6c11ed47d53f3742f9b2961531b6a23c3e4fe9f91f742e2f2cda4fe3daba171796550ab1dc713df3f37cde595956c3dd418fccea84283df1ed5c53533aaa6765c21e1607ba67c7a3e847b51fcc7c4f55c5e5206a7eb1073d57964bab456eac9eceda53b1ed5e595555a2252c4f38f6a3e2f2ca2ad542adc4e7aaf2ca2ac2e9df89b1681b838fa11f171e494e5ce4f93f33d53d0a7bcfe9eb3f8cd08fa11f547f31f11f9742eabe6f06da1ba1ece2c7d08fe63e2e85f366d39f9be69aab57855a29f38 0xfaa3e23f2eaa2ac73e5d54d558eeae663e3f9ba165655b89dd0b2729aab4f430f637c8de0d965d0c517159845e3f38e2ee86f0cfe0f15be1b40979976ec86eac49b684d012d5c1d8765d081694edcbb473d550624c28f82c3b8bcb0e1e6f26bf2364648ce9fc55084d51ead325dff9b2b2a8ef5f3ff3f2cba0258004dcca26e78a0f97a267e8b99ba9b4e809684d5a73742dab3ed45a7eab521f9dfccee0ee2ca7055799ba9b4279131742b67c4decdb4279ba166d36d55ed58c4c5952c02f7e2beac8ab783c6ba4a157f9649424893265a3bce283e59f6d2ba8cb519aaf265db7a7e57657b96c0cab926e1f2ea6d09e44c6955b5eeac9ab7e2b9814149be44c57302a831f94ee66e1f2da13027209be44e5e78ca8319b891a91cbed7e862cbf115d32f1e83141ce9f2c7c5745aa592dd0826f2e85b5796781f3e180779166057a8c5063e2d69047e0f1cf8a1cfc69fc517c717c3c49549041dc3a1742e2609768c507a37ff68067d9db01d93e3d71d587404624f59ba0faa54bffaaa724bf6a3e24ea893b5aca47fa27c9e29f76c4fd5ec43aaaa92d556492c9919efaae85f3717963b4ba9c3c64c973741f54a9dff57da8cc49d5564dee3faafaaf9b8bcb2a7e055540aa2055902a205e653b4d0caa0651fd5743d900a8585d0b28e263a696165d0c809bea943e92f8afda93a8f179be63daba16d5f36528aa6374d1ba86da) (branch 127 0x1beada6faa3dab6af9b8bcb2a2ad59561675d5945b579657302aaa054d40af9f33a6a15542151ed5b571542674d4ceaa999d970a9a37d5e750d7a8ae591fd51f55d0b6ae2c1b686e8713db3e511fb6af2cacab51563a86d1c7f54f55c5989f1b2f3c879ba0faa3da8fe63e2faadabe6e2933531b686faa09bea8fe63e2dabe6e2ca2ade8957aebf40ceae19d55561bea38f6afaaf9da6e83ea8fe6dab8b2b2adccdd0b81bcb3c7ab131c7ef0e38aec75b1c5dd0de19fc1e33c478abc77f94a6b764ba23a996d1d34b0bab6d4e736d1cf5609a66a9673f8ea74675387956f90ea9774d7e6ea70f19e2dea98f3378e1d4fa84c5f57daff571378eabeaacab550ab1beafe799ba9f51989891a92354d3bce3a9f11d4f19feb3ba3a905b42312819b69d07d4ec458fc8f2ad721a6a435a690c7b51f423faaec5f55d0b6af9b8bcb1d06d3a9f2e1e3354c1b69d07d5762faae85f3717965508153502ae6055102ac815102594eb69d07d57d5742dab29a3f5503f5583f5e5b594f9b69f53b11fd57d56d5d5654a54c6e06ea1b686ec0f37d51fd5755c5e595cd5aa2ad59561bb02cdb51fd57d57965440ab98155502b85501ba0fa9d88fa1762e85b5755f360df23750db437406ec0f3741f55b57cd95cd5aa2ad5956a2ade66e83ea3c5106c37d51f42dab2f114c6da7d4ec47b57d56d5f3714a9a98db10dd01bbfe5426da7d4ec47 (branch 128 0xb57d57cd95156a2adb4db4ec5b571657356a8ab5156c316262365d589de1f3088c4ce26e3618ede38bba1bc5de0f19e23c73e1af14161bb25b4f970f2ac2dea82de9a5bde09668518e898b0da753e5c3ca918eaa3ca61e387cba9d0bb17d5742eabe6cc334a75c3e6faae85f36496246c91a92a939f123206e1d0beab2f029f76f741b4ea7cb8678617508c43826ea6d3a0fa9f5afad7d5742dabaae2f2c6c8e8369f2e1e316540e83ea7d6beb5b5755c583703750db4376c37d637d6beb58542e83ea7d6beb5b5755c5e59e5446ea6d3ea7d6beb5f55d0b8bca48d4c6da1ba037d4376369ba9f55f5ae85c57356acab51563755c61886cc7a312061298938bc63dd860638aa860265cc71d6741b4f970f19e66e1f2e85f5afaae87daff57ec1df5ae84964c967235255241ba17d6be6c026db163acec8741b4f970c0275b23af741b4f978c7c5118a0ccdf2ea6d5b0df5aec5f55b5755f363eb3b0fa9b4ea69c70f0a85d56c37d6bb16d5f371679511be5b56c37d6bb17d5755c57eaa63750db437406fa86ec1db0dc5965c63a5c71e3871a9c52628b8a6619bba33c3178cf11e2d5e2af0d78b1e3ad9493626d3a9f37027deca29b23b0fa9b4ea7a179fe18eadce04624566e1f3731b61beb5d8beaba1755f37163f43b9d872ada753e5c3c61b8b61beb5d8beabe6e2cbcc4be1be27b1a5c78f1c0c74f0cf89de38b8669411 (0x34e717d6bb17d5742e2a9d61b1e08c4324de38bb75b0df5aec5f55d0b6af9b8bc6c2facd95d074f753e5c315186f1c5b0df5aec5f55d0be6e2986055d502aa102afc40aaa8157302a2058e930c7879c3fe1998ebe2cb8a26181897dd07c337c1e39f1578bef143c797c3088c44799df16edd731b61beb5d8beaba16d5d57cdc5e398b61761f53a0da753e5e33c4871efe3b5874c6af1fcc7662758a6e2c9c7bd897608cef8ee2433e4f13d518fab63cf4066c466e066d0630467f6fa4c7731e9c7771e2c4c31ed8eac58c75b131c5bb1d200 <<< 2416)))))))))

def packet : W402.LongestPath.Fixed.Packet :=
  ⟨page, 0x656776b47ab3757c7978b27db174b002af6b196daeadac2f73abaa776fa971a86a64a7701469a6a5a46872a305a20908030a0d63620c0461a1076e060ba0109f6c9e159d9c9b11179a99989796950e0f949392911830908f12138e8d8c8b8a8960881687868584838281, 0xc0853061b323357e6253e3b221745605a442702584a2b1221e5044c5b1c4d34240f2ce4482e1814514b391d0d471e1303e30a0e5c19e209e1e049dfde5531dddc1adb2fda5442d910d8432d59d7d63530d53836d4d35f56d2d13f3cd05041cf015e283d40ce524f15cd3a20261f05cccbcac9c8c7c6c5c4c3c2c1c0bf62be11bd61bcbbba46b9b84eb7b6b55db437b3b2b1b0af6367aeadacab29aaa916a8a7a62aa5a4a3a2a1a09f079e9d9c9b9a999897969594939291908f650b8e8d8c23648b8a8988878666858483008281, 0xb0304870586850a8406098382078108, 0x0, 0x201038604850584078382060081⟩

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
